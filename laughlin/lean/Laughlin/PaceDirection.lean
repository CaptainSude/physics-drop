import Laughlin.PaceBudget

/-! # Reversing a closed path conjugates the geometric amplitude -/
noncomputable section
namespace Laughlin.Dynamics
open Set Real
open scoped RealInnerProductSpace
variable {f g : ℝ → ℝ} {D B A T t : ℝ}
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
open scoped ComplexConjugate
open Braid

inductive Direction where
  | positive
  | negative

namespace Direction

def endpoints : Direction → (ℝ → ℝ) → Prop
  | positive, f => f 0 = 0 ∧ f 1 = 1
  | negative, f => f 0 = 1 ∧ f 1 = 0

def correct : Direction → ℂ → ℂ
  | positive, z => z
  | negative, z => conj z

def target : Direction → ℂ
  | positive => phase (π/3)
  | negative => phase (-(π/3))

variable (d : Direction)

@[simp]
theorem norm (z : ℂ) : ‖d.correct z‖ = ‖z‖ := by
  cases d <;> simp [correct]

theorem distance (z w : ℂ) : ‖d.correct z - d.correct w‖ = ‖z-w‖ := by
  cases d <;> simp [correct,← map_sub]

theorem quotient (z w : ℂ) :
    ‖d.correct z / d.correct w - phase (π/3)‖ = ‖z/w - d.target‖ := by
  have h : d.correct (d.target) = phase (π/3) := by
    cases d
    · rfl
    simp only [correct,target,phase,← Complex.exp_conj,map_mul,map_neg,Complex.conj_ofReal,
      Complex.conj_I,Complex.ofReal_neg,neg_mul_neg]
  have he : d.correct z / d.correct w = d.correct (z/w) := by
    cases d <;> simp [correct]
  exact (by rw [he,← h,distance])

theorem overlap_flip {U : Motion E} (F : Frame U) (x y : E) :
    conj (overlap x (U.J x) y) = overlap y (U.J y) x := by
  rw [overlap,overlap,map_add,map_mul,Complex.conj_ofReal,Complex.conj_ofReal,
    Complex.conj_I,real_inner_comm x y,F.skewJ,real_inner_comm x (U.J y),
    Complex.ofReal_neg,neg_mul_neg]

theorem finish {U : Motion E} (F : Frame U) (h : d.endpoints f) :
    d.correct (overlap (U.w (f 0)) (U.J (U.w (f 0))) (U.w (f 1))) =
      overlap (U.w 0) (U.J (U.w 0)) (U.w 1) := by
  cases d <;> rcases h with ⟨h₀,h₁⟩ <;> rw [h₀,h₁]
  · rfl
  exact overlap_flip F _ _

end Direction
end Laughlin.Dynamics
