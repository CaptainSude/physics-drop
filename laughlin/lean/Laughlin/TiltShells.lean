import Laughlin.TiltRings

/-! # Assembling the matched inner region in two configurations -/
noncomputable section
namespace Laughlin.Swap
open MeasureTheory Real Finset Filter
open scoped Topology
variable {Ω : Type*} [MeasurableSpace Ω] {μ ν : Measure Ω}
  [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  {a b c d r s t u v K M ε δ : ℝ} {n m j k : ℕ}
  {f g h : Ω → ℝ} {F G : Ω × Ω → ℝ}
  {L R : Ω → Ω → Prop}

namespace Insertion
variable (P : Insertion μ M) (Q : Insertion ν M)

variable {p q : Fin k → Ω → Ω → Prop}

structure Shells (P : Insertion μ M) (Q : Insertion ν M)
    (p q : Fin k → Ω → Ω → Prop) (a : ℝ) where
  large : 1 ≤ a
  cut : ∀ i, Cutoff P Q (p i) (q i) a
  layer : Fin k → Ω → ℝ
  meas : ∀ i, Measurable (layer i)
  size : ∀ i x, |layer i x| ≤ a
  inside : ∀ i j, j < i → Reads (p i) (layer j)
  outside : ∀ i j, i < j → Reads (q i) (layer j)
  first : ∀ i, Reads (q i) (fun x ↦ P.smooth x - ∑ j, layer j x)
  second : ∀ i, Reads (q i) (fun x ↦ Q.smooth x - ∑ j, layer j x)

variable {P Q}

def Shells.pair (T : Shells P Q p q a) (hf : ∀ i, Test (p i) 1 f) (hg : ∀ i, Test (q i) 1 g) :
    Partition p q (difference P Q f g) (logs P Q) (2*a^2) where
  large := one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ T.large)
  base i := (T.cut i).product P Q T.large (hf i) (hg i)
  inner j z := T.layer j z.1 + T.layer j z.2
  far z := (P.smooth z.1 - ∑ j, T.layer j z.1) + (Q.smooth z.2 - ∑ j, T.layer j z.2)
  logSum z := by rw [sum_add_distrib,logs]; ring
  inner_meas i := ((T.meas i).comp measurable_fst).add ((T.meas i).comp measurable_snd)
  inner_bound i x := (abs_add_le ..).trans ((add_le_add (T.size i _) (T.size i _)).trans
    (by nlinarith only [T.large]))
  paired i x := add_comm ..
  outer_meas := by
    have hh : Measurable (fun x ↦ ∑ j, T.layer j x) := Finset.measurable_sum _ (fun i _ ↦ T.meas i)
    exact ((P.smooth_moment.1.sub hh).comp measurable_fst).add
      ((Q.smooth_moment.1.sub hh).comp measurable_snd)
  inside i j h x y he := by simp only [T.inside i j h _ _ he.1,T.inside i j h _ _ he.2]
  outside i j h x y he := by simp only [T.outside i j h _ _ he.1,T.outside i j h _ _ he.2]
  remote i x y he := congrArg₂ (·+·) (T.first i _ _ he.1) (T.second i _ _ he.2)

theorem Shells.estimate (T : Shells P Q p q a) (W : ∀ i, Window μ ν (p i) (q i) ε)
    (hk : 1 ≤ k) (he : 0 ≤ ε) (hf : ∀ i, Test (p i) 1 f) (hg : ∀ i, Test (q i) 1 g) :
    |P.read (fun x ↦ f x*g x) - P.read g * Q.read f| ≤
      M^4 * price k (2*a^2) ε (M^2) :=
  P.transfer Q (T.pair hf hg) W hk he (hf ⟨0,hk⟩) (hg ⟨0,hk⟩)

end Insertion
end Laughlin.Swap

