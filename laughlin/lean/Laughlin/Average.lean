import Laughlin.Tight

/-! # Local averages on the product space -/
noncomputable section
namespace Laughlin.Weighted
open MeasureTheory Filter Set Function

variable {Y : Type*} [MeasurableSpace Y] {ν : Measure Y} [IsFiniteMeasure ν]
  {ρ : Y → Y → ℝ} {p : ℕ} {W w f g : Y → ℝ} {c D K C r M : ℝ}

def average (ν : Measure Y) (ρ : Y → Y → ℝ) (p : ℕ) (r : ℝ) (g : Y → ℝ) (x : Y) :=
  (∫ y in {y | ρ x y ≤ r}, g y ∂ν) / r^p

variable (G : Space ν ρ p) (H : Window ν ρ p W c D K w)

include G H in
theorem average_bound (hr : 0 < r) (hm : Measurable g) (hn : ∀ x, 0 ≤ g x)
    (hi : Integrable (fun x ↦ w x*g x) ν) :
    Integrable (fun x ↦ w x * average ν ρ p r g x) ν ∧
    (∫ x, w x * average ν ρ p r g x ∂ν) ≤ K * ∫ y, w y * g y ∂ν := by
  let T := {z : Y × Y | ρ z.1 z.2 ≤ r}
  let F := fun y x ↦ T.indicator (fun z ↦ w z.2 * g z.1 / r^p) (y,x)
  have hm' : MeasurableSet T := measurableSet_le G.meas measurable_const
  have fm : Measurable (uncurry F) :=
    (((H.meas.comp measurable_snd).mul (hm.comp measurable_fst)).div_const _).indicator hm'
  have hp : 0 < r^p := pow_pos hr _
  have fn (y x) : 0 ≤ F y x := indicator_nonneg
    (fun z _ ↦ div_nonneg (mul_nonneg (H.positive _).le (hn _)) hp.le) _
  have fe : ∀ᵐ y ∂ν, Integrable (F y) ν ∧ (∫ x, F y x ∂ν) ≤ K * (w y * g y) := by
    filter_upwards [H.box] with y hy
    have hB : MeasurableSet {x | ρ y x ≤ r} := measurableSet_le (G.at_point y) measurable_const
    have he : F y = {x | ρ y x ≤ r}.indicator (fun x ↦ w x * g y / r^p) := rfl
    rw [he,integral_indicator hB,integral_div,integral_mul_const]
    refine ⟨((H.int.mul_const (g y)).div_const _).indicator hB,?_⟩
    rw [div_le_iff₀ hp]
    exact (mul_le_mul_of_nonneg_right (hy _ hr) (hn _)).trans_eq (by ring)
  obtain ⟨fi,fb⟩ := columns fm fn (hi.const_mul K) fe
  have he : (fun x ↦ ∫ y, F y x ∂ν) = fun x ↦ w x * average ν ρ p r g x := by
    funext x
    have hB : MeasurableSet {y | ρ x y ≤ r} := measurableSet_le (G.at_point x) measurable_const
    have h : (fun y ↦ F y x) = {y | ρ x y ≤ r}.indicator (fun y ↦ w x*g y/r^p) := by
      funext y
      simp only [F,T,indicator,mem_setOf_eq,G.symm y x]
    rw [h,integral_indicator hB,integral_div,integral_const_mul,average,mul_div_assoc]
  rw [← he,← integral_const_mul]
  exact ⟨fi.integral_prod_right,fb⟩

include G in
theorem clip (hr : 0 < r) (hM : 0 ≤ M) (hm : Measurable g) (hi : Integrable g ν) (x) :
    average ν ρ p r g x ≤ M + average ν ρ p r ({y | M < g y}.indicator g) x := by
  let V := {y | M < g y}
  let B := {y | ρ x y ≤ r}
  have hv := hi.indicator (show MeasurableSet V from measurableSet_lt measurable_const hm)
  have hb : (∫ y in B, g y ∂ν) ≤ ∫ y in B, M + V.indicator g y ∂ν := by
    apply integral_mono hi.integrableOn ((integrable_const M).add hv.integrableOn)
    intro y
    simp only [Pi.add_apply]
    by_cases hy : y ∈ V
    · rw [indicator_of_mem hy]; exact le_add_of_nonneg_left hM
    rw [indicator_of_notMem hy,add_zero]; exact le_of_not_gt hy
  rw [integral_add (integrable_const M) hv.integrableOn,setIntegral_const,smul_eq_mul] at hb
  unfold average
  rw [div_le_iff₀ (pow_pos hr _),add_mul,div_mul_cancel₀ _ (pow_pos hr _).ne']
  apply hb.trans
  rw [mul_comm M]
  exact add_le_add (mul_le_mul_of_nonneg_right (G.volume x _ hr) hM) le_rfl

end Laughlin.Weighted
