import Laughlin.TiltCopies

/-! # Matched logarithmic cores and shell functions -/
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

/-- No core crosses this gap. The inner core functions agree in the two
coordinate systems, while the outer core functions can differ. -/
structure Cutoff (P : Insertion μ M) (Q : Insertion ν M)
    (L R : Ω → Ω → Prop) (a : ℝ) where
  U : Ω → ℝ
  V : Ω → ℝ
  W : Ω → ℝ
  small : Test L a U
  left : Test R a V
  right : Test R a W
  first : ∀ x, P.core x = U x * V x
  second : ∀ x, Q.core x = U x * W x

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] in
theorem Cutoff.product (T : Cutoff P Q L R a) (ha : 1 ≤ a)
    (hf : Test L 1 f) (hg : Test R 1 g) :
    ∃ H J, Test (twice L) (2*a^2) H ∧ (∀ x, H x.swap = -H x) ∧
    Test (twice R) (2*a^2) J ∧ ∀ x, P.difference Q f g x = H x*J x := by
  let H (x : Ω × Ω) := (f x.1-f x.2)*(T.U x.1*T.U x.2)
  let J (x : Ω × Ω) := g x.1*(T.V x.1*T.W x.2)
  have he := zero_le_one.trans ha
  refine ⟨H,J,⟨?_,by positivity,?_,?_⟩,?_,⟨?_,by positivity,?_,?_⟩,?_⟩
  · exact ((hf.meas.comp measurable_fst).sub (hf.meas.comp measurable_snd)).mul
      ((T.small.meas.comp measurable_fst).mul (T.small.meas.comp measurable_snd))
  · intro x
    unfold H
    rw [abs_mul,abs_mul,sq]
    exact mul_le_mul ((abs_sub ..).trans
      ((add_le_add (hf.bound x.1) (hf.bound x.2)).trans_eq (by norm_num)))
      (mul_le_mul (T.small.bound _) (T.small.bound _) (abs_nonneg _) he)
      (by positivity) (by norm_num)
  · intro x y h
    unfold H
    rw [hf.localize _ _ h.1,hf.localize _ _ h.2,T.small.localize _ _ h.1,
      T.small.localize _ _ h.2]
  · intro x
    simp only [H,Prod.fst_swap,Prod.snd_swap]
    ring
  · exact (hg.meas.comp measurable_fst).mul
      ((T.left.meas.comp measurable_fst).mul (T.right.meas.comp measurable_snd))
  · intro x
    unfold J
    rw [abs_mul,abs_mul,sq]
    exact mul_le_mul ((hg.bound x.1).trans (by norm_num))
      (mul_le_mul (T.left.bound _) (T.right.bound _) (abs_nonneg _) he)
      (by positivity) (by norm_num)
  · intro x y h
    unfold J
    rw [hg.localize _ _ h.1,T.left.localize _ _ h.1,T.right.localize _ _ h.2]
  intro x
  unfold H J difference
  rw [T.first,T.second]
  ring

end Insertion
end Laughlin.Swap

