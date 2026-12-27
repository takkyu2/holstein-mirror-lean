module

public import Mirror.Examples

/-! The declared target uses the mathematical definitions in Mirror.Specification. -/
@[expose] public section
noncomputable section
open Filter
namespace Mirror

/-- Fixed periodic Euclidean crystals. At all fixed positive temperatures
with βJ ≥ 100, the cubic boxes have a macroscopic uniform bare-pair mode
and volume-independent positive winding and transverse stiffness. In two
and three dimensions every joint cold local limit has pointwise pair order
and positive static transverse response. Both spin gaps hold in every box.
The last three conjuncts concern the unit-frequency extension. -/
theorem mirror_lattice :
    Oscillators ∧ CAR ∧ Joint atTop (fun i : ℕ => 2*(i+1)) (fun i => (i:ℝ)+1) ∧
    Warm 3 1024 (1/32) (31/10) 0.0038 ∧
    Crystal 3 3 1024 (1/32) (31/10) ∧ Crystal 2 4 1024 (1/32) 4 ∧
    Warm 32 1 1 6 0.00003 ∧
    Crystal 3 32 1 1 6 ∧ Crystal 2 32 1 1 4 :=
  ⟨oscillators,car_law,initial,warm_three,three,four,warm_unit,unit_cube,unit_square⟩

end Mirror
