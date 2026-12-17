import Laughlin.GreenMass

/-! # Column bounds for the Green majorant under A₁ -/
noncomputable section
namespace Laughlin.Weighted
open MeasureTheory Filter Real Set
open Tracer

variable {Y : Type*} [MeasurableSpace Y] {ν : Measure Y} {ρ : Y → Y → ℝ}
  {p : ℕ} {w W : Y → ℝ} {c D K r : ℝ}

def ray (ρ : Y → Y → ℝ) (p : ℕ) (y x : Y) := singular (order p) (ρ y x)

omit [MeasurableSpace Y] in
theorem ray_pos (ρ : Y → Y → ℝ) (p y x) : 0 < ray ρ p y x := singular_pos .. 

theorem Space.meas_ray (G : Space ν ρ p) : Measurable (Function.uncurry (ray ρ p)) :=
  measurable_singular G.meas _

theorem Space.ray_one (G : Space ν ρ p) (y x) : 1 ≤ ray ρ p y x := by
  rcases (G.nn y x).eq_or_lt with he | he
  · simp [ray,singular,← he]
  have ho : 0 ≤ order p := sub_nonneg.mpr (by exact_mod_cast G.dim)
  rw [← singular_one (order p)]
  exact singular_anti ho he (G.unit y x)

theorem Space.ray_total [IsFiniteMeasure ν] (G : Space ν ρ p) (y) :
    Integrable (ray ρ p y) ν ∧ ∫ x, ray ρ p y x ∂ν ≤ kernelCost p := by
  have h := ball_mass (C := 1) G.dim (G.at_point y) (G.nn y)
    (fun t ht ↦ (G.volume y t ht).trans_eq (one_mul _).symm) one_pos le_rfl
  have he : {x | ρ y x ≤ 1} = univ := eq_univ_of_forall (G.unit y)
  simpa only [he,integrableOn_univ,setIntegral_univ,mul_one] using h

theorem weighted_ball {y : Y} (G : Space ν ρ p)
    (hm : Measurable w) (hi : Integrable w ν) (hw : ∀ x, 0 ≤ w x)
    (h : ∀ r, 0 < r → ∫ x in {x | ρ y x ≤ r}, w x ∂ν ≤ K*w y*r^p)
    (hr : 0 < r) (hr' : r ≤ 1) :
    IntegrableOn (fun x ↦ w x * ray ρ p y x) {x | ρ y x ≤ r} ν ∧
    (∫ x in {x | ρ y x ≤ r}, w x * ray ρ p y x ∂ν) ≤ kernelCost p * (K*w y)*r := by
  let ω := fun x ↦ ENNReal.ofReal (w x)
  let σ := ν.withDensity ω
  haveI : IsFiniteMeasure σ := isFiniteMeasure_withDensity_ofReal hi.hasFiniteIntegral
  have hω : Measurable ω := hm.ennreal_ofReal
  have hω' (x) : (ω x).toReal = w x := ENNReal.toReal_ofReal (hw x)
  have hrho (t) : MeasurableSet {x | ρ y x ≤ t} := measurableSet_le (G.at_point y) measurable_const
  have hg (t : ℝ) (ht : 0 < t) : σ.real {x | ρ y x ≤ t} ≤ K*w y*t^p := by
    have h₁ := setIntegral_withDensity_eq_setIntegral_toReal_smul (μ := ν) hω
      (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top) (fun _ ↦ (1:ℝ)) (hrho t)
    simp only [hω',setIntegral_const,smul_eq_mul,mul_one] at h₁
    exact h₁.trans_le (h _ ht)
  let B := {x | ρ y x ≤ r}
  have h₁ := ball_mass G.dim (G.at_point y) (G.nn y) hg hr hr'
  have hI : Integrable (B.indicator (ray ρ p y)) σ := (integrable_indicator_iff (hrho _)).mpr h₁.1
  have hI' := (integrable_withDensity_iff_integrable_smul' hω
    (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)).mp hI
  have he := setIntegral_withDensity_eq_setIntegral_toReal_smul (μ := ν) hω
    (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top) (ray ρ p y) (hrho r)
  simp only [hω',smul_eq_mul] at hI' he
  rw [← integrable_indicator_iff (hrho _)]
  have hind : B.indicator (fun x ↦ w x * ray ρ p y x) =
      (fun x ↦ w x * B.indicator (ray ρ p y) x) := funext fun _ ↦ Set.indicator_mul_right ..
  rw [hind]
  exact ⟨hI',he.symm.trans_le h₁.2⟩



/-- Separate the part of the kernel near its pole from the bounded part. -/
def price (p : ℕ) (c D K r u : ℝ) := kernelCost p * K * r + singular (order p) r * D * u / c

theorem price_nn (hp : 0 < c) (hd : 1 ≤ D) (hk : 0 ≤ K) (hr : 0 < r)
    {u : ℝ} (hu : 0 ≤ u) (p : ℕ) : 0 ≤ price p c D K r u := by
  have h := kernelCost_nn p
  have h' := singular_pos (order p) r
  unfold price; positivity

variable (G : Space ν ρ p) (H : Window ν ρ p W c D K w)
include G H

theorem localized (hi : Integrable W ν) (hr : 0 < r) (hr' : r ≤ 1) (U : Set Y) :
    ∀ᵐ y ∂ν, IntegrableOn (fun x ↦ w x * ray ρ p y x) U ν ∧
      (∫ x in U, w x * ray ρ p y x ∂ν) ≤
        price p c D K r (∫ x in U, W x ∂ν) * w y := by
  filter_upwards [H.box,H.low] with y hy hc
  let B := {x | ρ y x ≤ r}
  let z := fun x ↦ w x * ray ρ p y x
  have hn : ∀ x, 0 ≤ z x := fun x ↦ mul_nonneg (H.positive _).le (ray_pos ..).le
  have h₁ {s : ℝ} := weighted_ball (r := s) G H.meas H.int (fun _ ↦ (H.positive _).le) hy
  have he : {x | ρ y x ≤ 1} = univ := eq_univ_of_forall (G.unit y)
  have hz : Integrable z ν := by
    simpa only [he,integrableOn_univ] using (h₁ one_pos le_rfl).1
  have hm : MeasurableSet B := measurableSet_le (G.at_point _) measurable_const
  have h₀ : 0 ≤ order p := sub_nonneg.mpr (by exact_mod_cast G.dim)
  have hb : ∫ x in U, w x ∂ν ≤ D * ∫ x in U, W x ∂ν := by
    rw [← integral_const_mul]
    exact integral_mono_ae H.int.integrableOn ((hi.const_mul _).integrableOn) (ae_restrict_of_ae H.high)
  have hnn : 0 ≤ ∫ x in U, w x ∂ν := integral_nonneg (μ := ν.restrict U) (fun x ↦ (H.positive x).le)
  let a := singular (order p) r
  have ha : 0 < a := singular_pos ..
  have h₂ : ∫ x in U, a * w x ∂ν ≤ a * D * (∫ x in U, W x ∂ν) / c * w y := by
    rw [integral_const_mul]
    apply (mul_le_mul_of_nonneg_left hb ha.le).trans
    rw [← mul_assoc]
    have hf := H.cpos
    exact le_trans (le_of_eq (div_mul_cancel₀ _ hf.ne').symm)
      (mul_le_mul_of_nonneg_left hc (div_nonneg (by rw [mul_assoc]; exact mul_nonneg ha.le (hnn.trans hb)) hf.le))
  refine ⟨hz.integrableOn,?_⟩
  have h₃ : ∫ x in U, z x ∂ν ≤ ∫ x in U, B.indicator z x + a*w x ∂ν := by
    apply integral_mono hz.integrableOn
      ((hz.indicator hm).integrableOn.add (H.int.const_mul a).integrableOn)
    intro x
    change z x ≤ B.indicator z x + a*w x
    by_cases h : x ∈ B
    · simp only [indicator_of_mem h]
      exact le_add_of_nonneg_right (mul_nonneg ha.le (H.positive _).le)
    simp only [indicator_of_notMem h,zero_add]
    rw [mul_comm a]
    exact mul_le_mul_of_nonneg_left (singular_anti h₀ hr (le_of_not_ge h)) (H.positive x).le
  rw [integral_add (hz.indicator hm).integrableOn (H.int.const_mul a).integrableOn] at h₃
  have h₄ := setIntegral_le_integral (s := U) (hz.indicator hm)
    (Eventually.of_forall (fun x ↦ Set.indicator_nonneg (fun _ _ ↦ hn _) x))
  rw [integral_indicator (μ := ν) hm] at h₄
  apply h₃.trans
  apply (add_le_add (h₄.trans (h₁ hr hr').2) h₂).trans
  unfold price a
  exact le_of_eq (by ring)

end Laughlin.Weighted

