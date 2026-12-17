import Laughlin.TiltScale

/-! # Exponential stability under insertion -/
noncomputable section
namespace Laughlin.Swap
open MeasureTheory Real Finset Filter
open scoped Topology
variable {Ω : Type*} [MeasurableSpace Ω] {μ ν : Measure Ω}
  [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  {a b c d r s t u v K M ε δ : ℝ} {n m j k : ℕ}
  {f g h : Ω → ℝ} {F G : Ω × Ω → ℝ}
  {L R : Ω → Ω → Prop}

open Bulk
variable {C g η D A : ℝ}

structure Ready (C g η δ : ℝ) (k : ℕ) : Prop where
  positive : 1 ≤ k
  three : 3 ≤ gate (pace C g η δ) k
  count : (k+1:ℕ) ≤ gate (pace C g η δ) k
  amplitude : amp C g η ≤ gate (pace C g η δ) k

theorem ready (hc : 1 ≤ C) (hg : 0 < g) (hs : 0 < η) (hd : 0 < δ) :
    ∀ᶠ k in atTop, Ready C g η δ k := by
  have hu := pace_positive hc hg hs hd
  filter_upwards [eventually_ge_atTop 1,eventual_gate hu 3 0,eventual_gate hu 2 1,
    eventual_gate hu (amp C g η) 0] with k hk h₁ h₂ h₃
  simp only [pow_zero,pow_one,mul_one] at h₁ h₂ h₃
  refine ⟨hk,h₁,?_,h₃⟩
  push_cast
  linarith only [h₂,show 1 ≤ (k:ℝ) by exact_mod_cast hk]

structure Control (C g η δ D M a A : ℝ) (n m k : ℕ) : Prop where
  large : 1 ≤ C
  gap : 0 < g
  margin : 0 < η
  radius : 0 < δ
  count : Ready C g η δ k
  fits₁ : 1 ≤ n
  fits₂ : 1 ≤ m
  inside₁ : D ≤ √n
  inside₂ : D ≤ √m
  strips : δ*(k:ℝ)^2 ≤ D
  moments : M ≤ gate (pace C g η δ) k
  factors : a ≤ gate (pace C g η δ) k
  area : A ≤ gate (pace C g η δ) k
  area_pos : 1 ≤ A

namespace Insertion
variable {g' : Ω → ℝ} {P : Insertion μ M} {Q : Insertion ν M} {p q : Fin k → Ω → Ω → Prop}

theorem Shells.exchange (T : P.Shells Q p q a) (H : Control C g η δ D M a A n m k)
    (W : ∀ i, Charts C g η D A μ ν n m (p i) (q i))
    (hf : ∀ i, Test (p i) 1 f) (hg : ∀ i, Test (q i) 1 g') :
    |P.read (fun x ↦ f x*g' x) - P.read g' * Q.read f| ≤ exp (-pace C g η δ*k) := by
  have hd := (mul_nonneg H.radius.le (sq_nonneg _)).trans H.strips
  have he := amp_pos H.large H.gap H.margin
  have hh (i) := (W i).window H.large H.gap H.margin H.area_pos hd H.fits₁ H.fits₂
    H.inside₁ H.inside₂
  have hp : 0 ≤ allowance C g η A D :=
    mul_nonneg (mul_nonneg he.le (zero_le_one.trans H.area_pos)) (exp_pos _).le
  have hw := pay_distance H.large H.gap H.margin H.strips H.area_pos H.count.amplitude H.area
  apply (T.estimate hh H.count.positive hp hf hg).trans
  rw [neg_mul,exp_neg]
  exact shell_cost H.count.positive H.count.three H.count.count T.large H.factors
    P.large H.moments hp hw (small_gate ..)

end Insertion
end Laughlin.Swap

