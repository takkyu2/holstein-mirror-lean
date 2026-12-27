# Shared by verify.sh and compare.sh after changing to the project root.
[[ $(uname -s) == Linux ]] || { echo 'Use the Linux verification host.' >&2; exit 2; }
export PATH="$HOME/.elan/bin:/opt/palomar/bin:/usr/local/bin:$PATH"
export COMPARATOR_BWRAP=/opt/palomar/bin/bwrap
unset LEAN_PATH LEAN_SRC_PATH PYTHONPATH PYTHONHOME
export LEAN_NUM_THREADS=1 LEAN_IMPORT_WORKERS=1
export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=1
export NUMEXPR_NUM_THREADS=1 BLIS_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1
export PYTHONHASHSEED=0 PYTHONDONTWRITEBYTECODE=1 PYTHONUTF8=1 LC_ALL=C.UTF-8
export PYTHONUNBUFFERED=1 PYTHONNOUSERSITE=1
