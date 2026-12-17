import Laughlin.TamePole

/-! # Quadratic tests of a local observable -/
noncomputable section
namespace Laughlin.Split
open Transport Real Finset
open scoped RealInnerProductSpace
variable {E α : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Fintype α] [Zero α]
  {H : E → ℝ} {F : Submodule ℝ E} {S : Resolution α H F}
  {U : Flow S} {r v g a : ℝ} {A B W : Op E} {w z : E}
variable {I X Y : Type*} {C d b : ℝ} {O : Orbitals U I X C} {p : I → Prop}
  [MeasurableSpace Y] {ν : MeasureTheory.Measure Y}
open ContinuousLinearMap

def gram (A : Op E) := adjoint A * A

theorem gram_apply (A : Op E) (x y) :
    ⟪x,gram A y⟫ = ⟪A x,A y⟫ := by rw [gram,mul_apply,adjoint_inner_right]

theorem gram_square (A : Op E) (x) :
    ⟪x,gram A x⟫ = ‖A x‖^2 := by rw [gram_apply,real_inner_self_eq_norm_sq]

theorem gram_herm (A : Op E) : Herm (gram A) := by
  intro x y
  rw [gram_apply,gram,mul_apply,adjoint_inner_left]

theorem evolved (U : Flow S) (h : Herm B) (t : ℝ) : Herm (U.τ t B) := by
  intro x y
  have he (z : E) : ⟪x,U.Q t z⟫ = ⟪U.Q (-t) x,z⟫ := by rw [U.adj,neg_neg]
  rw [U.action,he,h,U.action,U.adj]

theorem conjugate (h : ∀ x y, ⟪x,B y⟫ = ⟪W x,y⟫) : adjoint B = W := by
  ext x
  apply ext_inner_right ℝ
  intro y
  rw [adjoint_inner_left,h]

theorem reverse_comm (A : Op E) (h : ∀ x y, ⟪x,B y⟫ = ⟪W x,y⟫) :
    ‖minus (adjoint A) W‖ = ‖minus A B‖ := by
  rw [swap,← (adjoint (𝕜 := ℝ) (E := E) (F := E)).norm_map (minus A B),minus,minus,
    map_sub,mul_def A B,mul_def B A,adjoint_comp,adjoint_comp,conjugate h]
  rfl

theorem comm_gram (ha : ‖A‖ ≤ a) (h : ∀ x y, ⟪x,B y⟫ = ⟪W x,y⟫)
    (hb : ‖minus A B‖ ≤ a*b) (hw : ‖minus A W‖ ≤ a*b) :
    ‖minus (gram A) W‖ ≤ (2*a*a)*b := by
  have he : ‖adjoint A‖ ≤ a := by rwa [adjoint.norm_map]
  exact (comm_bound he ha ((reverse_comm A h).le.trans hb) hw).trans_eq (by ring)

theorem Tame.norm_gram (h : Tame O p a A) : ‖gram A‖ ≤ a^2 := by
  rw [sq]
  exact product_bound (by rw [adjoint.norm_map]; exact h.norm) h.norm

theorem Tame.commutes (h : Tame O p a A) (x) : U.J (A x) = A (U.J x) :=
  DFunLike.congr_fun h.complex _

theorem Tame.gram_i (h : Tame O p a A) (w x) :
    ⟪U.J w,gram A x⟫ = ⟪U.J (gram A w),x⟫ := by
  rw [gram_apply,← h.commutes,U.skew,h.commutes,← gram_apply,U.skew,gram_herm]

end Laughlin.Split
