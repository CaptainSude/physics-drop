import Laughlin.DriveConservation

/-! # Existence and uniqueness of the Schrödinger vector on the entire path -/
noncomputable section
namespace Laughlin.Dynamics.Motion
open Set
open scoped RealInnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (A : Motion E)
  {T t : ℝ}

def drive (T : ℝ) (t : ℝ) := -(T • (A.J * A.H t))

theorem drive_skew (T t : ℝ) (w : E) : ⟪w,A.drive T t w⟫ = 0 := by
  rw [drive,ContinuousLinearMap.neg_apply,ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.mul_apply,inner_neg_right,real_inner_smul_right,A.skew,mul_zero,neg_zero]

theorem drive_continuous (T : ℝ) : Continuous (A.drive T) := by
  have hc : Continuous A.H := continuous_iff_continuousAt.mpr fun t ↦ (A.d₁ t).continuousAt
  exact ((continuous_const.mul hc).const_smul T).neg

def evolution [CompleteSpace E] (h : 0 < T) : A.Evolution T :=
  let sol := Unitary.solve (A.drive_skew T) (A.drive_continuous T) (A.unit 0)
  ⟨h,sol.choose,sol.choose_spec.1,sol.choose_spec.2⟩

theorem solution_unique (u v : A.Evolution T) (ht : t ∈ Icc (0:ℝ) 1) : u.u t = v.u t :=
  Unitary.unique (A.drive_skew T) (u:=u.u) (v:=v.u)
    u.schrodinger v.schrodinger (u.init.trans v.init.symm) ht

end Laughlin.Dynamics.Motion
