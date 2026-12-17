import Laughlin.Sobolev

/-! # Dual estimates for the moving kinetic energy -/
noncomputable section
namespace Laughlin.Weighted
open MeasureTheory Filter Real Finset Motion
open scoped Topology RealInnerProductSpace

variable {Y : Type*} [MeasurableSpace Y] {ν : Measure Y} {m p : ℕ}
  {ρ : Y → Y → ℝ} {S : Sobolev ν m} {W b g : Y → ℝ} {w : ℕ → Y → ℝ}
  {u v : Y → ℂ} {c D K M : ℝ}

theorem pair_dual (v u : Fin m → ℂ) {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b) :
    2 * (b * pairing v u) ≤ a * norms u + b^2 / a * norms v := by
  simp_rw [pairing,norms,mul_sum,← sum_add_distrib]
  apply sum_le_sum
  intro i _
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (real_inner_le_norm _ _) hb) (by norm_num : (0:ℝ) ≤ 2)).trans
  field_simp
  linarith only [sq_nonneg (a*‖u i‖ - b*‖v i‖)]

theorem pair_size (v u : Fin m → ℂ) : |pairing v u| ≤ norms v + norms u := by
  rw [pairing,norms,norms,← sum_add_distrib]
  apply (Finset.abs_sum_le_sum_abs ..).trans
  apply sum_le_sum
  intro i _
  apply (abs_real_inner_le_norm _ _).trans
  nlinarith [sq_nonneg (‖v i‖ - ‖u i‖)]

theorem pair_int (hu : S.h1 u) (hv : S.h1 v) (hm : Measurable b) (hb : ∀ x, |b x| ≤ M) :
    Integrable (fun x ↦ b x * pairing (S.d v x) (S.d u x)) ν := by
  apply weighted_integrable _ hm ⟨M,hb⟩
  have hp : Measurable (fun x ↦ pairing (S.d v x) (S.d u x)) :=
    Finset.measurable_sum _ fun i _ ↦ (continuous_inner (𝕜 := ℝ) (E := ℂ)).measurable.comp
      ((S.dmeas hv i).prodMk (S.dmeas hu i))
  apply ((S.grad hv).add (S.grad hu)).mono' hp.aestronglyMeasurable
  exact Eventually.of_forall fun _ ↦ by rw [Real.norm_eq_abs]; exact pair_size ..

/-- Uniform integrability and convergence of the reciprocal factors in
the dual test. The bound uses only the fixed positive floor. -/
theorem Chain.reciprocal (H : Chain ν ρ p W c D K w)
    (hm : Measurable b) (hb : ∀ x, |b x| ≤ M) (hi : Integrable g ν) (hn : ∀ x, 0 ≤ g x) :
    (∀ j, Integrable (fun x ↦ b x^2 / w j x * g x) ν) ∧
    Integrable (fun x ↦ b x^2 / W x * g x) ν ∧
    Tendsto (fun j ↦ ∫ x, b x^2 / w j x * g x ∂ν) atTop (𝓝 (∫ x, b x^2 / W x * g x ∂ν)) := by
  have hg := hi.const_mul (M^2 / c)
  have h₁ {a} (h : Window ν ρ p W c D K a) :
      AEStronglyMeasurable (fun x ↦ b x^2 / a x * g x) ν :=
    (((hm.pow_const 2).div h.meas).aestronglyMeasurable).mul hi.aestronglyMeasurable
  have h₂ {a} (h : Window ν ρ p W c D K a) :
      ∀ᵐ x ∂ν, ‖b x^2 / a x * g x‖ ≤ M^2 / c * g x := by
    filter_upwards [h.low] with x hx
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg
      (div_nonneg (sq_nonneg _) (h.positive _).le) (hn _))]
    apply mul_le_mul_of_nonneg_right _ (hn x)
    exact div_le_div₀ (sq_nonneg _) (by simpa using pow_le_pow_left₀ (abs_nonneg _) (hb x) 2)
      h.cpos hx
  refine ⟨fun j ↦ hg.mono' (h₁ (H.terms j)) (h₂ (H.terms j)),
    hg.mono' (h₁ H.reference) (h₂ H.reference),
    tendsto_integral_of_dominated_convergence _ (fun j ↦ h₁ (H.terms j)) hg
      (fun j ↦ h₂ (H.terms j)) ?_⟩
  filter_upwards [H.conv] with x hx
  exact (tendsto_const_nhds.div hx (H.reference.positive x).ne').mul_const _

end Laughlin.Weighted
