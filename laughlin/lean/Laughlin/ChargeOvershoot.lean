import Laughlin.ChargeIdentity

/-! # The missing charge crosses its asymptote, even at k=2 -/
noncomputable section
namespace Laughlin.Guest
open MeasureTheory Real Filter Set
open scoped Topology

variable {k q u v b c M : ℝ} {N n : ℕ} {f : ℝ → ℝ}

namespace Laws
variable (L : Laws k q N f)
include L

theorem below_line (hu : u ∈ Ioc (0:ℝ) ↑N) (b : ℝ) :
    deficit b f u < b*u := by
  refine sub_lt_self _ (intervalIntegral.integral_pos hu.1 L.regular.continuousOn ?_ ?_)
  · exact fun v hv ↦ (L.pos v ⟨hv.1,hv.2.trans hu.2⟩).le
  exact ⟨u,⟨hu.1.le,le_rfl⟩,L.pos _ hu⟩

theorem overshoot : ∃ u ∈ Ioo (q/k/background k q N) (N:ℝ),
    q/k < deficit (background k q N) f u := by
  let b := background k q N
  let c := q/k
  let e := excess b c f
  have hc : c/b ∈ Ioo (0:ℝ) N := L.cut
  by_contra! h
  have hn : ∀ u ∈ Ioc (0:ℝ) N, 0 ≤ -e u := by
    intro u hu
    apply neg_nonneg.mpr
    apply sub_nonpos.mpr
    have hh := L.below_line hu b
    refine le_min hh.le ?_
    rcases le_or_gt u (c/b) with he|he
    · exact hh.le.trans ((le_div_iff₀' L.bg).mp he)
    rcases hu.2.eq_or_lt with hv|hv
    · exact hv ▸ L.endpoint.le
    exact h u ⟨he,hv⟩
  have hs : 0 < -e (c/b) := by
    refine neg_pos.mpr (sub_neg.mpr ?_)
    have he : b*(c/b) = c := mul_div_cancel₀ _ L.bg.ne'
    rw [he,min_self]
    exact (L.below_line ⟨hc.1,hc.2.le⟩ b).trans_eq he
  have hp := intervalIntegral.integral_pos L.N_pos
    (excess_cont L.regular b c).neg.continuousOn hn ⟨c/b,⟨hc.1.le,hc.2.le⟩,hs⟩
  rw [intervalIntegral.integral_neg] at hp
  exact (not_lt.mpr L.nonnegative) (neg_pos.mp hp)

end Laws

section
variable {X : Type*} {Θ : Type} [MeasurableSpace X] [MeasurableSpace Θ]
  {μ : Measure X} {d : X → X → ℝ} {ν : Measure Θ} {R : Sphere.Angle ν}
  {B : Sphere.Axes μ d R} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

/-- Exact finite-size identity and overscreening, for the actual density. -/
theorem finite (D : Sphere.Regular B) (hk : 2 ≤ k) (hq : 0 < q) (a : X) (n : ℕ) :
    let N := n+1
    let b := background k q N
    let g := profile B k q a n
    deficit b g N = q/k ∧
    (∫ u in 0..↑N, excess b (q/k) g u) =
      (N:ℝ)^2*q*(k-2)/(2*(k*N+q)*(k*N+q+2-k)) ∧
    ∃ u ∈ Ioo (q/k/b) (N:ℝ), q/k < deficit b g u :=
  let L := laws D hk hq a n
  ⟨L.endpoint,L.identity,L.overshoot⟩

end
end Laughlin.Guest
