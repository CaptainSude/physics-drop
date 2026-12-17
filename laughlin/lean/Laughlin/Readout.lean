import Laughlin.Observations

/-! # Pauli bounds and the list of separated correlation tests -/
noncomputable section
namespace Laughlin.Transport
open MeasureTheory Tracer Tracer.Plasma Real
open scoped RealInnerProductSpace
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {d : X → X → ℝ} {m n : ℕ}
   {E α β I : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
   [FiniteDimensional ℝ E] [Fintype α] [Zero α] [Fintype β] [Zero β]
   {A : Fin m → X} {K : ℝ}

def readout (μ : Measure X) (d : X → X → ℝ) (A : Fin m → X) (n : ℕ) (o : Spot X) :=
  match o with
  | .one x => rho μ d A (n+1) x
  | .pair x y => second μ d A n x y

namespace Evaluation
variable [IsProbabilityMeasure μ] {P : Apparatus E α β I μ d A (n+2) K} (h : Evaluation P)
include h

theorem measured (o : Spot X) :
    readout μ d A n o = ⟪P.sector.w,P.observe o P.sector.w⟫ := by
  rw [Apparatus.observe,ContinuousLinearMap.smul_apply,real_inner_smul_right]
  cases o with
  | one x => exact (h.probabilities x x).1.symm
  | pair x y => exact (h.probabilities x y).2.symm

theorem pauli (x y : X) : |rho μ d A (n+1) x| ≤ 4 ∧ |second μ d A n x y| ≤ 16 := by
  have he := h.probabilities x y
  rw [P.occupation_form,P.ordered_form,real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq] at he
  have ht (z : X) (w : E) (hw : ‖w‖ ≤ 1) : ‖P.down z w‖ ≤ 1 :=
    ((P.down z).le_opNorm w).trans (mul_le_one₀ (P.total.norm _) (norm_nonneg _) hw)
  have hx := ht x _ P.sector.unit.le
  have hy := ht y _ hx
  rw [← he.1,← he.2,abs_mul,abs_mul,abs_pow (factor (n+2) m),abs_of_nonneg (sq_nonneg ‖P.down x P.sector.w‖),
    abs_of_nonneg (sq_nonneg ‖P.down y (P.down x P.sector.w)‖)]
  exact ⟨(mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (norm_nonneg _) hx)).trans P.factor_le,
    (mul_le_of_le_one_right (sq_nonneg _) (pow_le_one₀ (norm_nonneg _) hy)).trans
      ((pow_le_pow_left₀ (abs_nonneg _) P.factor_le 2).trans (by norm_num))⟩

theorem factorial {x y : X} {l : ℝ} (he : l ≤ √(n+2:ℕ)*d y x) :
    Factorial P.fields P.sector.w l (P.observe (.one x)) (P.observe (.one y))
      (second μ d A n x y) := by
  have ha : |factor (n+2) m| ≤ common m := P.amount_le (.one x)
  refine ⟨P.herm _,P.herm _,P.b x,P.c x,P.b y,P.c y,_,_,ha,ha,rfl,rfl,?_,P.car _ _,?_,?_⟩
  · rw [← sq]; exact (h.probabilities x y).2.symm
  · rintro i (rfl|rfl) <;>
      change l ≤ √(n+2:ℕ) * d (P.total.center (P.b y)) _ <;>
      simp only [Apparatus.fields,CoherentSystem.orbitals,P.centerB,P.centerC] <;> exact he
  · rintro i (rfl|rfl) <;>
      change l ≤ √(n+2:ℕ) * d (P.total.center (P.c y)) _ <;>
      simp only [Apparatus.fields,CoherentSystem.orbitals,P.centerB,P.centerC] <;> exact he

theorem correlation {x y : X} {l D : ℝ} (hl : D ≤ l) (he : l ≤ √(n+2:ℕ)*d y x) :
    (P.lab D).tests.correlation l (second μ d A n x y - rho μ d A (n+1) x * rho μ d A (n+1) y) := by
  refine ⟨(P.observe (.one x)).toLinearMap,(P.observe (.one y)).toLinearMap,
    second μ d A n x y,⟨hl,h.factorial he,P.preserves _,P.orthogonal _⟩,?_⟩
  exact congrArg (_ - ·) (congrArg₂ (· * ·) (h.measured (.one x)) (h.measured (.one y)))

end Evaluation
end Laughlin.Transport
