import Laughlin.TiltDomain

/-! # Forming matched layers from cumulative sums -/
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

namespace Domain
variable (D : Domain P Q p q m k a d)

def stripe (i : Fin k) (x) := D.part (i.val+1) x - D.part i x

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

theorem all (x) : ∑ i, D.stripe i x = D.part k x := by
  unfold stripe
  rw [Fin.sum_univ_eq_sum_range (fun j ↦ D.part (j+1) x-D.part j x),
    sum_range_sub (fun j ↦ D.part j x),D.zero,sub_zero]

theorem before (i : Fin k) (h : wall m d (i.val+1) ≤ s) :
    Reads (p s) (D.stripe i) := by
  intro x y he
  unfold stripe
  have hu := (wall_mono m D.width (Nat.le_succ i.val)).trans h
  rw [D.inside _ i.isLt _ h x y he,D.inside _ i.isLt.le _ hu x y he]

theorem after (i : Fin k) (h : s ≤ wall m d i) : Reads (q s) (D.stripe i) := by
  intro x y he
  have hu := h.trans (wall_mono m D.width (Nat.le_succ i.val))
  have h₁ := (D.exterior i i.isLt.le s h).1 x y he
  have h₂ := (D.exterior (i.val+1) i.isLt s hu).1 x y he
  unfold stripe
  linarith only [h₁,h₂]

include D
theorem blocks :
    ∃ r : Fin k → ℝ, (∀ i, d ≤ r i ∧ r i+d ≤ wall m d k) ∧
      Nonempty (Shells P Q (fun i ↦ p (r i)) (fun i ↦ q (r i+d)) (load m a)) := by
  choose r h₁ h₂ h₃ using fun i : Fin k ↦ gap_exists D.width D.holes i
  have hd := D.width
  have ha := D.large
  have ht := wall_mono m hd
  have h₄ (i) := (h₂ i).trans (ht (show i.val+1 ≤ k from i.isLt))
  have h₅ (i) : d ≤ r i := by
    have h : 0 ≤ wall m d i := by unfold wall; positivity
    exact (le_add_of_nonneg_left h).trans (h₁ i)
  have hv : 2*a ≤ load m a := le_add_of_nonneg_left (pow_nonneg (zero_le_one.trans ha) _)
  refine ⟨r,fun i ↦ ⟨h₅ i,h₄ i⟩,⟨⟨by linarith,fun i ↦ (D.cores (h₃ i)).some,D.stripe,
    fun i ↦ (D.measurable _ i.isLt).sub (D.measurable _ i.isLt.le),?_,?_,?_,?_,?_⟩⟩⟩
  · intro i x
    exact (abs_sub ..).trans ((add_le_add (D.size _ i.isLt x) (D.size _ i.isLt.le x)).trans
      (by linarith only [hv]))
  · intro i j h
    exact D.before j ((ht h).trans ((le_add_of_nonneg_right hd.le).trans (h₁ i)))
  · intro i j h
    exact D.after j ((h₂ i).trans (ht h))
  · intro i
    simp only [D.all]
    exact (D.exterior _ le_rfl _ (h₄ i)).1
  intro i
  simp only [D.all]
  exact (D.exterior _ le_rfl _ (h₄ i)).2

end Domain
end Insertion
end Laughlin.Swap

