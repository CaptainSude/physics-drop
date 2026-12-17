import Laughlin.FiniteReduction

/-! # Strong-coupling reduction for any fixed number of tracers -/
noncomputable section
namespace Laughlin.Motion
open MeasureTheory Forms Filter Real Tracer
open scoped Topology

def scale (m : ℕ) (N g : ℝ) := (N/g) ^ (((Jets.loss m + 2 : ℕ) : ℝ)⁻¹)

theorem scale_eq {m : ℕ} (hm : 1 ≤ m) (N g : ℝ) :
    scale m N g = (N/g) ^ (1/(2*(m:ℝ))) := by
  rw [scale,show Jets.loss m+2 = 2*m by unfold Jets.loss; omega]
  push_cast; rw [one_div]

variable {N : ℕ → ℕ} {m : ℕ} {g : ℕ → ℝ}

theorem scale_zero (h : Tendsto (fun k ↦ g k / (N k:ℝ)) atTop atTop) (m : ℕ) :
    Tendsto (fun k ↦ scale m (N k) (g k)) atTop (𝓝 0) := by
  have h₁ := tendsto_inv_atTop_zero.comp h
  have hp : 0 < (((Jets.loss m + 2 : ℕ) : ℝ)⁻¹) := by positivity
  simpa only [scale,Function.comp_apply,inv_div,Real.zero_rpow hp.ne'] using
    h₁.rpow_const (Or.inr hp.le)

theorem eventual_regime (hN : ∀ k, 1 ≤ N k) (hg : ∀ k, 0 < g k)
    (h : Tendsto (fun k ↦ g k / (N k:ℝ)) atTop atTop) (m D) :
    ∀ᶠ k in atTop, Regime m D (N k) (g k) (scale m (N k) (g k)) := by
  have hz := scale_zero h m
  have hz' := (hz.pow 2).const_mul (threshold m D)
  rw [zero_pow (by decide : 2 ≠ 0),mul_zero] at hz'
  filter_upwards [hz.eventually_le_const zero_lt_one,
    hz'.eventually_le_const (by norm_num : (0:ℝ) < 1/4)] with k h₁ h₂
  have hp : 0 < (N k:ℝ) / g k :=
    div_pos (by exact_mod_cast (hN k : 0 < N k)) (hg k)
  refine ⟨rpow_pos_of_pos hp _,h₁,h₂,?_⟩
  rw [scale,rpow_inv_natCast_pow hp.le (by omega),mul_div_cancel₀ _ (hg k).ne']

variable {X L β : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
  {d : X → X → ℝ} [NormedAddCommGroup L] [InnerProductSpace ℝ L]
  {H : ℕ → Type*} {α : ℕ → Type*}
  [∀ k, NormedAddCommGroup (H k)] [∀ k, InnerProductSpace ℝ (H k)]
  {K R : ℝ} {Q : ℕ → Form L β} {P : ∀ k, Form (H k) (α k)}
  {J : ∀ k, Identification L (H k)} {df : β → Config X m → Fin m → ℂ}

theorem eliminate (F : Plasma.Family μ d N m) (hm : 1 ≤ m) (hg : ∀ k, 0 < g k)
    (h : Tendsto (fun k ↦ g k / (N k:ℝ)) atTop atTop)
    (b : ∀ k, Split μ d (N k) (exp (-F.L k)) K R (g k) (F.W k) (P k) (Q k) (J k) df)
    (e : ∀ k a, (Q k).good a → (Q k).energy a = lineForm μ (F.W k) (df a)) :
    Tendsto (fun k ↦ ‖(P k).R - (J k).push (Q k).R‖) atTop (𝓝 0) := by
  have hz := (scale_zero h m).const_mul (reductionCost m K R F.constant)
  rw [mul_zero] at hz
  apply squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) _ hz
  filter_upwards [eventual_regime (fun k ↦ (from_family F k).electrons) hg h m F.constant] with k hk
  exact (b k).norm (from_family F k) (e k) (F.system k).geo hm (hg k) hk

end Laughlin.Motion

