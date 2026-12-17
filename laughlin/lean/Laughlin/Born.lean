import Laughlin.Evaluation

/-! # Normalization of the coherent densities -/
noncomputable section
namespace Laughlin.Transport
open MeasureTheory Tracer Tracer.Plasma
open scoped RealInnerProductSpace

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {d : X → X → ℝ} {m n : ℕ}
   {E α β I : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
   [FiniteDimensional ℝ E] [Fintype α] [Zero α] [Fintype β] [Zero β]
   {A : Fin m → X} {K : ℝ}

namespace Apparatus
variable (P : Apparatus E α β I μ d A n K)

include P in
theorem factor_le : |factor n m| ≤ 4 := by
  have h := P.large
  have ht := P.count
  have hp : (0:ℝ) < n := by exact_mod_cast show 0 < n by omega
  rw [factor,multiplicityOne,abs_of_nonneg (by positivity),div_le_iff₀ hp]
  exact_mod_cast (show Chart.flux n m + 1 ≤ 4*n by unfold Chart.flux; omega)

theorem occupation_form (x : X) (u v : E) :
    ⟪u,P.occupation x v⟫ = ⟪P.down x u,P.down x v⟫ := by
  rw [occupation,ContinuousLinearMap.mul_apply,← P.adj]

theorem ordered_form (x y : X) (u v : E) :
    ⟪u,P.ordered x y v⟫ = ⟪P.down y (P.down x u),P.down y (P.down x v)⟫ := by
  simp only [ordered,ContinuousLinearMap.mul_apply,← P.adj,down]

end Apparatus

variable {P : Apparatus E α β I μ d A (n+2) K} [IsProbabilityMeasure μ]

theorem Evaluation.probabilities (h : Evaluation P) (x z : X) :
    factor (n+2) m * ⟪P.sector.w,P.occupation x P.sector.w⟫ = rho μ d A (n+1) x ∧
    factor (n+2) m ^2 * ⟪P.sector.w,P.ordered x z P.sector.w⟫ = second μ d A n x z := by
  obtain ⟨C,a,b,e,c,ha,hx,hz,h₀,h₁,h₂⟩ := h x z
  rw [density_integral,ha,← mul_assoc] at h₀
  rw [slice_one,ha,hx] at h₁
  rw [slice_two,ha,hx,hz] at h₂
  have hp := (Z_pos P.sphere (n+2) A).ne'
  have ht : c * Chart.metricProd a (n+2) = 1 / Z μ d (n+2) A := (eq_div_iff hp).mpr h₀
  have hn : ((n+2:ℕ):ℝ) ≠ 0 := by positivity
  rw [P.occupation_form,P.ordered_form,real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq,
    factor,div_pow,div_mul_eq_mul_div,div_mul_eq_mul_div,h₁,h₂,rho,second]
  constructor
  · rw [mul_assoc,← mul_assoc c,ht]
    field_simp
  · rw [mul_assoc,mul_assoc,← mul_assoc c,ht]
    field_simp

end Laughlin.Transport
