import Laughlin.TiltBall

/-! # Choosing strips that avoid all compact cores -/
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

def wall (m : ℕ) (d : ℝ) (i : ℕ) := 4*d*(m+1:ℕ)*i
def slot (m : ℕ) (d : ℝ) (i j : ℕ) := wall m d i + (4*j+1)*d

theorem wall_mono (m : ℕ) (hd : 0 < d) : Monotone (wall m d) := by
  intro i j h
  unfold wall
  gcongr

theorem fits (hd : 0 < d) (i j : ℕ) (h : j ≤ m) :
    wall m d i+d ≤ slot m d i j ∧ slot m d i j+d ≤ wall m d (i+1) := by
  unfold slot wall
  push_cast
  have he := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h : (j:ℝ) ≤ m) hd.le
  constructor <;> linarith only [hd,he,mul_nonneg (Nat.cast_nonneg j) hd.le]

theorem disjoint_slots (hd : 0 < d) (i : ℕ) (h : j < k) :
    slot m d i j + 2*d ≤ slot m d i k - d := by
  have he : (j:ℝ)+1 ≤ k := by exact_mod_cast h
  unfold slot
  linarith only [hd,mul_le_mul_of_nonneg_right he hd.le]

/-- Among m+1 subintervals at least one can be used as a gap of width d.
A core centered at radial distance z has radius at most d. -/
theorem gap_exists (hd : 0 < d) (u : Fin m → ℝ) (i : ℕ) :
    ∃ s, wall m d i+d ≤ s ∧ s+d ≤ wall m d (i+1) ∧
      ∀ j, u j+d ≤ s ∨ s+d ≤ u j-d := by
  by_contra h
  have bad (j : Fin (m+1)) : ∃ l, slot m d i j < u l+d ∧ u l-d < slot m d i j+d := by
    have hf := fits (m := m) hd i j (Nat.le_of_lt_succ j.isLt)
    by_contra! he
    apply h
    refine ⟨slot m d i j,hf.1,hf.2,fun l ↦ ?_⟩
    exact or_iff_not_imp_left.mpr (fun hh ↦ he l (lt_of_not_ge hh))
  choose f hf using bad
  have hn (j k : Fin (m+1)) (he : f j = f k) (hj : j < k) : False := by
    have ha := (hf j).2
    rw [he] at ha
    linarith only [ha,(hf k).1,disjoint_slots (m := m) hd i (show j.val < k.val from hj)]
  have inj : Function.Injective f := by
    intro j k he
    exact le_antisymm (le_of_not_gt (hn _ _ he.symm)) (le_of_not_gt (hn _ _ he))
  have hh := Fintype.card_le_of_injective f inj
  simp at hh

end Laughlin.Swap

