import Laughlin.GreenTail

/-! # No collision concentration for bounded graph energy -/
noncomputable section
namespace Laughlin.Weighted
open MeasureTheory Filter Set Real
open scoped Topology
variable {Y : Type*} [MeasurableSpace Y] {ν : Measure Y} {m p : ℕ}
  {ρ : Y → Y → ℝ} {S : Sobolev ν m} {W w q : Y → ℝ}
  {c D K A ε : ℝ} {u : Y → ℂ}

theorem tail_zero (h : Measurable W) (hi : Integrable q ν) :
    Tendsto (fun j : ℕ ↦ ∫ x in {x | (j:ℝ) < W x}, q x ∂ν) atTop (𝓝 0) := by
  let T (j : ℕ) := {x | (j : ℝ) < W x}
  have hm (j) : MeasurableSet (T j) := measurableSet_lt measurable_const h
  have ht : Tendsto (fun j ↦ ∫ x, (T j).indicator q x ∂ν) atTop (𝓝 (∫ _ : Y, (0:ℝ) ∂ν)) := by
    apply tendsto_integral_of_dominated_convergence _ (fun j ↦
      (hi.indicator (hm j)).aestronglyMeasurable) hi.norm
    · intro j
      exact Eventually.of_forall fun x ↦ norm_indicator_le_norm_self ..
    apply Eventually.of_forall
    intro x
    apply tendsto_const_nhds.congr'
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (W x))] with j hj
    exact (indicator_of_notMem (show x ∉ T j from not_lt.mpr hj) q).symm
  simpa only [integral_indicator (hm _),integral_zero,T] using ht

theorem small_price (p : ℕ) (W : Y → ℝ) (h : Measurable W) (hi : Integrable W ν)
    (c D K A : ℝ) (he : 0 < ε) :
    ∃ j : ℕ, ∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧
      A * price p c D K r (∫ x in {x | (j:ℝ) < W x}, W x ∂ν) < ε := by
  have hid : Tendsto (fun r : ℝ ↦ r) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have h₁ : Tendsto (fun r : ℝ ↦ A * (kernelCost p * K * r)) (𝓝[>] 0) (𝓝 0) := by
    simpa only [mul_zero] using (hid.const_mul (kernelCost p * K)).const_mul A
  have hp : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r := self_mem_nhdsWithin
  obtain ⟨r,hr,hr',hε⟩ := (hp.and ((hid.eventually_le_const zero_lt_one).and
    (h₁.eventually_lt_const he))).exists
  have h₂ : Tendsto (fun j : ℕ ↦ A * price p c D K r
      (∫ x in {x | (j:ℝ) < W x}, W x ∂ν)) atTop (𝓝 (A * (kernelCost p * K * r))) := by
    unfold price
    simpa only [mul_zero,zero_div,add_zero] using
      (((((tail_zero h hi).const_mul (Tracer.singular (order p) r * D)).div_const c).const_add
        (kernelCost p*K*r)).const_mul A)
  obtain ⟨j,hj⟩ := (h₂.eventually_lt_const hε).exists
  exact ⟨j,r,hr,hr',hj⟩

theorem Window.unweighted (H : Window ν ρ p W c D K w) (hu : S.Domain w u)
    (h : S.total w u ≤ A) : ∫ x, S.density u x ∂ν ≤ A / c := by
  rw [le_div_iff₀ H.cpos,mul_comm,← integral_const_mul]
  refine le_trans (integral_mono_ae ((S.integrable hu.regular).const_mul c) hu.int ?_) h
  filter_upwards [H.low] with x hx
  exact mul_le_mul_of_nonneg_right hx (full_nn ..)

theorem uniform_tail [IsFiniteMeasure ν] (P : S.Green ρ p) (G : Space ν ρ p)
    (H : Window ν ρ p W c D K W) (A : ℝ) (he : 0 < ε) :
    ∃ j : ℕ, ∀ w, Window ν ρ p W c D K w → ∀ u, S.Domain w u → S.total w u ≤ A →
    (∫ x in {x | (j:ℝ) < W x}, w x * ‖u x‖^2 ∂ν) < ε := by
  obtain ⟨j,r,hr,hr',hε⟩ := small_price p W H.meas H.int c D K (A*P.gain) he
  refine ⟨j,fun w hw u hu h ↦ ?_⟩
  let U := {x | (j:ℝ) < W x}
  have hn : 0 ≤ ∫ x in U, W x ∂ν := integral_nonneg fun x ↦ (H.positive x).le
  apply (P.tail G hw H.int hu hr hr' U).trans_lt
  apply lt_of_le_of_lt _ hε
  rw [mul_assoc A, mul_comm A]
  exact mul_le_mul_of_nonneg_left h
    (mul_nonneg P.gain_nn (price_nn H.cpos H.factor H.k_nn hr hn _))

end Laughlin.Weighted
