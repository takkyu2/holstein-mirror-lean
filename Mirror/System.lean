module

public import Mirror.Exchange
public import Mirror.Network
public import Plaquette.Lie
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Local generator for the displaced finite-cut Hamiltonian. -/
@[expose] public section
noncomputable section
open Matrix Finset Plaquette Plaquette.Tensor Plaquette.Lattice
open scoped Matrix.Norms.L2Operator

namespace HHM
structure System (I E : Type) [DecidableEq I] [Fintype E] (_K : ℕ)
    extends Net I E where
  ω : ℝ
  r : ℝ
  freq : 0 ≤ ω
end HHM

namespace HHM.System
open Atom
variable {I E : Type} [Fintype I] [DecidableEq I] [Fintype E]
    {K : ℕ} (G : System I E K)

def P (e : E) := bed (G.left e) (G.right e) K
def T (e : E) := G.toNet.T K G.r e
def A (e : E) := siteHam K G.ω (G.left e) + siteHam K G.ω (G.right e)
def X (e : E) := resolvent (G.left e) (G.right e) K G.ω * G.T e * G.P e
def W (e : E) := G.P e * G.T e * G.X e
def S (e : E) := G.X e - (G.X e)ᵀ
def O (e : E) := G.T e * G.P e + G.P e * G.T e
def R (e : E) := G.T e - G.O e
def Y (e : E) := G.T e - (1/2:ℝ) • G.O e
def rotation := ∑ e, G.S e
def V (e : E) := lie G.rotation (G.Y e)


variable (e : E)

theorem P_proj : Projection (G.P e) := bed_proj K (G.diff e)
theorem T_sym : (G.T e).IsSymm := G.toNet.T_eq K G.r e
theorem A_sym : (G.A e).IsSymm := (site_symm ..).add (site_symm ..)
theorem T_norm : ‖G.T e‖ ≤ 16 := G.toNet.T_norm K G.r e

theorem X_norm : ‖G.X e‖ ≤ 16 :=
  (product_le (product_le (res_norm _ _ K G.freq) (G.T_norm e))
    (short (G.P_proj e))).trans (by norm_num)

theorem W_sym : (G.W e).IsSymm := by
  simp only [IsSymm,W,X,transpose_mul,(G.P_proj e).symm.eq,(G.T_sym e).eq,res_tr,Matrix.mul_assoc]

theorem AX : G.A e * G.X e = G.T e * G.P e := by
  rw [A,X,T,Net.T,P,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_smul,
    lift_link (G.diff e) G.ω G.r K G.freq,Matrix.smul_mul]

theorem AP : G.A e * G.P e = 0 := by
  rw [A,add_mul,P,← bed_left (G.left e) (G.right e) K,← Matrix.mul_assoc,annihilates,
    zero_mul,zero_add,bed_left,← bed_right K (G.diff e),← Matrix.mul_assoc,annihilates,zero_mul]

theorem PA : G.P e * G.A e = 0 := by
  have ha := congrArg Matrix.transpose (G.AP e)
  rwa [transpose_mul,(G.A_sym e).eq,(G.P_proj e).symm.eq,transpose_zero] at ha

theorem XA : G.X e * G.A e = 0 := by
  rw [X,Matrix.mul_assoc,G.PA,mul_zero]

theorem XP : G.X e * G.P e = G.X e := by
  rw [X,Matrix.mul_assoc,(G.P_proj e).idem]

theorem X_left : Atom.P (G.left e) K * G.X e = 0 := by
  rw [X,P,T,Net.T,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_smul,
    no_return (G.diff e) G.ω G.r,smul_zero]

theorem X_right : Atom.P (G.right e) K * G.X e = 0 := by
  rw [X,P,T,Net.T,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_smul,
    bond_swap,← bed_rev K (G.diff e),← res_swap (G.diff e) G.ω K,
    no_return (G.diff e).symm G.ω G.r,smul_zero]

theorem PX : G.P e * G.X e = 0 := by
  rw [P,bed,Matrix.mul_assoc,G.X_right,mul_zero]

theorem PTP : G.P e * G.T e * G.P e = 0 := by
  have hp : G.P e * Atom.P (G.left e) K = G.P e := by
    rw [P,← bed_rev K (G.diff e),bed,Matrix.mul_assoc,(Atom.P_proj ..).idem]
  rw [Matrix.mul_assoc,← hp,Matrix.mul_assoc,hp,T,Net.T,Matrix.smul_mul,Matrix.mul_smul,P,
    no_direct (G.diff e) G.r,smul_zero,mul_zero]

theorem PTX : G.P e * G.T e * G.X e = G.W e := rfl

def B := boxCoeff G.ω G.r G.r K
def C := boxCoeff G.ω G.r (-G.r) K
def eff (e : E) := (G.weight e)^2 • spin K (G.left e) (G.right e) G.B G.C

theorem W_eff : G.eff e * G.P e = -G.W e := by
  rw [eff,B,C,Matrix.smul_mul,P,spin_low K (G.diff e)]
  simp only [W,X,T,Net.T,P,Matrix.smul_mul,Matrix.mul_smul,smul_smul,smul_neg,
    neg_sq,← sq,Matrix.mul_assoc]

end HHM.System
