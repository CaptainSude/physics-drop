import Laughlin.TiltBlocks

/-! # Comparison of local insertions in the reference chart -/
noncomputable section
namespace Laughlin.Swap
open MeasureTheory Real Finset Filter
open scoped Topology
variable {Ω : Type*} [MeasurableSpace Ω] {μ ν : Measure Ω}
  [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  {a b c d r s t u v K M ε δ : ℝ} {n m j k : ℕ}
  {f g h : Ω → ℝ} {F G : Ω × Ω → ℝ}
  {L R : Ω → Ω → Prop}

variable {u₀ u₁ : Fin m → ℝ} {p q : ℝ → Ω → Ω → Prop}

namespace Insertion
variable {P : Insertion μ M} {Q : Insertion ν M}

variable {C G η δ D A : ℝ} {l : ℕ}

/-- The inner test has support below level d. The exterior test, if any,
is beyond the last wall. All windows use the same gap and area bounds. -/
structure Trial (P : Insertion μ M) (Q : Insertion ν M) (f g : Ω → ℝ)
    (m n l k : ℕ) (C G η δ D A a d : ℝ) where
  inside : ℝ → Ω → Ω → Prop
  outside : ℝ → Ω → Ω → Prop
  region : Domain P Q inside outside m k a d
  control : Control C G η δ D M (load m a) A n l k
  charts : ∀ r, d ≤ r → r+d ≤ wall m d k →
    Charts C G η D A μ ν n l (inside r) (outside (r+d))
  localTest : ∀ r, d ≤ r → Test (inside r) 1 f
  outerTest : ∀ r, r ≤ wall m d k → Test (outside r) 1 g

theorem Trial.compare (T : Trial P Q f g m n l k C G η δ D A a d) :
    |P.read (fun x ↦ f x*g x) - P.read g * Q.read f| ≤ exp (-pace C G η δ*k) := by
  obtain ⟨r,hr,⟨S⟩⟩ := T.region.blocks
  exact S.exchange T.control (fun i ↦ T.charts _ (hr i).1 (hr i).2)
    (fun i ↦ T.localTest _ (hr i).1) (fun i ↦ T.outerTest _ (hr i).2)

theorem Trial.change (T : Trial P Q f (fun _ ↦ 1) m n l k C G η δ D A a d) :
    |P.read f - Q.read f| ≤ exp (-pace C G η δ*k) := by
  simpa only [mul_one,read_unit,one_mul] using T.compare

theorem Trial.covariance (T : Trial P P f g m n n k C G η δ D A a d) :
    |P.read (fun x ↦ f x*g x) - P.read f * P.read g| ≤ exp (-pace C G η δ*k) := by
  rw [mul_comm (P.read f)]
  exact T.compare

end Insertion
end Laughlin.Swap

