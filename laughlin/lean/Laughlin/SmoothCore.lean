import Laughlin.ApproximateIdentity
import Laughlin.Effective

/-! # A smooth core for the weighted domain -/
noncomputable section
namespace Laughlin.Weighted.Sobolev
open MeasureTheory Filter Set Motion Finset Forms
open scoped Topology RealInnerProductSpace

variable {Y : Type*} [MeasurableSpace Y] {ν : Measure Y} {m p : ℕ} {W w : Y → ℝ}
  {ρ : Y → Y → ℝ} {S : Sobolev ν m} {c D K : ℝ}
  {u v : Y → ℂ}

theorem Rules.record_sub (L : S.Rules) {z z' : Packed ν m}
    (hu : S.Record w u z) (hv : S.Record w v z') : S.Record w (u-v) (z-z') := by
  simpa only [neg_one_smul,sub_eq_add_neg] using L.record_add hu (L.record_smul (-1) hv)

theorem Rules.dom_sub (L : S.Rules) (hm : Measurable w) (hp : ∀ x, 0 < w x)
    (hu : S.Domain w u) (hv : S.Domain w v) : S.Domain w (u-v) :=
  (L.record_sub (pack_record hm hp hu) (pack_record hm hp hv)).domain hp

theorem Rules.density_sub (L : S.Rules) (hu : S.h1 u) (hv : S.h1 v) :
    ∀ᵐ x ∂ν, S.density (u-v) x ≤ 2 * (S.density u x + S.density v x) := by
  have hd : S.d (u-v) =ᵐ[ν] S.d u - S.d v := by
    have hi := L.d_add hu (L.smul (-1) hv)
    have hj := L.d_smul (-1) hv
    simp only [neg_one_smul,← sub_eq_add_neg] at hi hj
    filter_upwards [hi,hj] with x hx hy
    rw [hx,Pi.add_apply,hy,Pi.neg_apply,Pi.sub_apply,sub_eq_add_neg]
  filter_upwards [hd] with x hx
  simp only [density,full,hx,Pi.sub_apply]
  have hk : norms (S.d u x - S.d v x) ≤ 2 * (norms (S.d u x) + norms (S.d v x)) := by
    simp only [norms,Pi.sub_apply,← sum_add_distrib,mul_sum]
    exact sum_le_sum fun _ _ ↦ diff_estimate ..
  linarith only [hk,diff_estimate (u x) (v x)]

/-- The ordinary (unweighted) mollifier input. Convolution by independent
small rotations acts isometrically on the derivative fibers. The density
of a rotated point is bounded by a constant times the normalized cap
indicator. This gives the last, unweighted, local bound by Jensen. -/
structure Smooth (S : Sobolev ν m) (ρ : Y → Y → ℝ) (p : ℕ) where
  test : (Y → ℂ) → Prop
  regular : ∀ {u}, test u → S.h1 u
  bounded : ∀ {u}, test u → ∃ B, ∀ x, S.density u x ≤ B
  mollify : ∀ u, S.h1 u → ∃ (a : ℕ → Y → ℂ) (C : ℝ), 0 ≤ C ∧ (∀ j, test (a j)) ∧
    Tendsto (fun j ↦ ∫ x, S.density (a j - u) x ∂ν) atTop (𝓝 0) ∧
    ∀ j, ∃ r, 0 < r ∧ ∀ᵐ x ∂ν,
      S.density (a j) x ≤ C * average ν ρ p r (S.density u) x

def Core (S : Sobolev ν m) (w : Y → ℝ) (test : (Y → ℂ) → Prop) :=
  (∀ u, test u → S.Domain w u) ∧ ∀ u, S.Domain w u →
    ∃ a : ℕ → Y → ℂ, (∀ j, test (a j)) ∧
      Tendsto (fun j ↦ S.pack w (a j)) atTop (𝓝 (S.pack w u))

variable (T : S.Smooth ρ p)
include T

theorem Smooth.admissible (H : Window ν ρ p W c D K w) (ht : T.test u) :
    S.Domain w u := by
  have hu := T.regular ht
  obtain ⟨B,hB⟩ := T.bounded ht
  have hi := H.int.mul_const B
  refine ⟨hu,hi.mono' (H.meas.mul ((S.meas hu).norm.pow_const 2)).aestronglyMeasurable ?_,
    hi.mono' (H.meas.mul (S.dmeas' hu)).aestronglyMeasurable ?_⟩
  · apply Eventually.of_forall
    intro x
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (H.positive _).le (sq_nonneg _))]
    exact mul_le_mul_of_nonneg_left
      ((le_add_of_nonneg_right (norms_nn _)).trans (hB x)) (H.positive _).le
  apply Eventually.of_forall
  intro x
  rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (H.positive _).le (norms_nn _))]
  exact mul_le_mul_of_nonneg_left
    ((le_add_of_nonneg_left (sq_nonneg _)).trans (hB x)) (H.positive _).le

theorem Smooth.core [IsFiniteMeasure ν] (L : S.Rules) (G : Space ν ρ p)
    (H : Window ν ρ p W c D K w) : S.Core w T.test := by
  refine ⟨fun _ ↦ T.admissible H,?_⟩
  intro u hu
  obtain ⟨a,C,hC,ha,ht,hb⟩ := T.mollify u hu.regular
  have had j := T.admissible H (ha j)
  have hz j := L.record_sub (pack_record H.meas H.positive (had j)) (pack_record H.meas H.positive hu)
  have hd j := (hz j).domain H.positive
  have he (j) : ∃ r, 0 < r ∧ ∀ᵐ x ∂ν, S.density (a j-u) x ≤
      2*(1+C) * (S.density u x + average ν ρ p r (S.density u) x) := by
    obtain ⟨r,hr,hr'⟩ := hb j
    refine ⟨r,hr,?_⟩
    filter_upwards [L.density_sub (had j).regular hu.regular,hr'] with x hx hy
    have hn : 0 ≤ S.density u x := full_nn ..
    have hp : 0 ≤ average ν ρ p r (S.density u) x :=
      div_nonneg (integral_nonneg fun _ ↦ full_nn ..) (pow_pos hr _).le
    linarith only [hx,hy,hp,mul_nonneg hC hn]
  have hf := transfer_limit G H (by positivity) (S.measurable hu.regular)
    (S.integrable hu.regular) (fun _ ↦ full_nn ..) hu.int
    (fun j ↦ S.integrable (hd j).regular) (fun j ↦ (hd j).int) (fun _ _ ↦ full_nn ..) he ht
  refine ⟨a,ha,tendsto_iff_norm_sub_tendsto_zero.mpr ?_⟩
  change Tendsto (fun j ↦ S.total w (a j-u)) _ _ at hf
  simp_rw [← fun j ↦ (hz j).norm H.positive] at hf
  simpa only [Real.sqrt_sq (norm_nonneg _),Real.sqrt_zero] using hf.sqrt

end Laughlin.Weighted.Sobolev
