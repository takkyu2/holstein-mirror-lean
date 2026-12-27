"""Observe only descendants of a verification phase on Linux, using /proc.

The RSS sum can count shared mappings in multiple processes. It is sampled
and is distinct from GNU time's single-process high-water mark.
"""
import os
from pathlib import Path
import subprocess
import sys
from time import monotonic


def read(path):
    # A thread or child may disappear between the directory and file reads.
    try:
        return path.read_text()
    except OSError:
        return ""


def snapshot(root):
    stack, seen = [root], set()
    rss = procs = threads = leans = 0
    while stack:
        pid = stack.pop()
        if pid in seen:
            continue
        seen.add(pid)
        node = Path(f"/proc/{pid}")
        status = read(node / "status")
        if not status:
            continue
        procs += 1
        for line in status.splitlines():
            if line.startswith("Threads:"):
                threads += int(line.split()[1])
            elif line.startswith("VmRSS:"):
                rss += int(line.split()[1])
            elif line.startswith("Name:"):
                leans += int(line.split()[1] == "lean")
        try:
            for tid in (node / "task").iterdir():
                stack.extend(map(int, read(tid / "children").split()))
        except OSError:
            pass
    return rss, procs, threads, leans


def phase(name, argv):
    started = monotonic()
    peak = (0, 0, 0, 0)
    samples = 0
    last = 0
    available = []
    timing = (f"{name} elapsed_s=%e user_s=%U system_s=%S "
              "max_process_rss_KiB=%M exit=%x")
    with subprocess.Popen(["/usr/bin/time", "-f", timing, *argv]) as job:
        while job.poll() is None:
            current = snapshot(job.pid)
            peak = tuple(map(max, peak, current))
            samples += 1
            available.extend(int(line.split()[1])
                             for line in read(Path("/proc/meminfo")).splitlines()
                             if line.startswith("MemAvailable:"))
            elapsed = monotonic() - started
            if elapsed - last >= 60:
                print(f"sample {name} t={elapsed:.0f}s rss_sum_KiB={current[0]} "
                      f"processes={current[1]} lean={current[3]} "
                      f"load1={os.getloadavg()[0]:.2f}", flush=True)
                last = elapsed
            try:
                job.wait(timeout=1.0)
            except subprocess.TimeoutExpired:
                pass
    print(f"{name} samples={samples} sampled_peak_rss_sum_KiB={peak[0]} "
          f"peak_processes={peak[1]} peak_threads={peak[2]} peak_lean={peak[3]} "
          f"min_host_available_KiB={min(available, default=0)}", flush=True)
    if job.returncode:
        raise SystemExit(job.returncode)


if __name__ == "__main__":
    if len(sys.argv) != 2 or sys.argv[1] not in {"1", "2", "3", "4"}:
        raise SystemExit("Expected a job count in 1..4")
    phase("build_and_audit", [sys.executable, "-B", "scripts/verify.py", "build", sys.argv[1]])
    phase("export_and_compare", ["scripts/compare.sh"])
