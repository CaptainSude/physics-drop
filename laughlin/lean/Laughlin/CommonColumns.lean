import Laughlin.ColumnBounds

/-! # A common coefficient limit for spin and Bargmann norms -/
noncomputable section
namespace Laughlin.Split
open Rim Finset Real Chart Filter
open scoped Topology
variable {n k i j q N : ℕ} {s t R u : ℝ}
open MeasureTheory Transport
variable {C K r L : ℝ}

theorem moving_diagonal {d y : ℕ → ℝ} {v : ℕ → ℕ → ℝ}
    (ht : ∀ i, Tendsto (v i) atTop (𝓝 (y i)))
    (h : ∀ ε > 0, ∀ᶠ i in atTop, ∀ᶠ n in atTop, |d n - v i n| ≤ ε) :
    ∃ p, Tendsto d atTop (𝓝 p) ∧ Tendsto y atTop (𝓝 p) := by
  have hc : CauchySeq d := by
    apply Metric.cauchySeq_iff.mpr
    intro ε hε
    have hp : 0 < ε/4 := by positivity
    obtain ⟨i,hi⟩ := (h _ hp).exists
    obtain ⟨n,hn⟩ := eventually_atTop.1 (hi.and (Metric.tendsto_nhds.1 (ht i) _ hp))
    refine ⟨n,fun a ha b hb ↦ ?_⟩
    obtain ⟨h₁,h₂⟩ := hn a ha
    obtain ⟨h₃,h₄⟩ := hn b hb
    rw [Real.dist_eq] at h₂ h₄ ⊢
    apply abs_sub_lt_iff.mpr
    constructor <;> linarith only [h₁,h₂,h₃,h₄,le_abs_self (d a - v i a),
      neg_le_abs (d a - v i a),le_abs_self (d b - v i b),neg_le_abs (d b - v i b),
      le_abs_self (v i a-y i),neg_le_abs (v i a-y i),le_abs_self (v i b-y i),neg_le_abs (v i b-y i)]
  obtain ⟨p,hp⟩ := cauchySeq_tendsto_of_complete hc
  refine ⟨p,hp,Metric.tendsto_nhds.2 ?_⟩
  intro ε hε
  filter_upwards [h _ (half_pos hε)] with i hi
  rw [Real.dist_eq,abs_sub_comm]
  exact (le_of_tendsto (hp.sub (ht i)).abs hi).trans_lt (half_lt_self hε)

def common (k : ℕ) := limUnder atTop (fun n ↦ gaussian n k)
def round (n k : ℕ) := spin n n k

namespace Bounds
variable (P : Bounds L)
include P

theorem both (k) :
    Tendsto (fun n ↦ round n k) atTop (𝓝 (common k)) ∧
    Tendsto (fun n ↦ gaussian n k) atTop (𝓝 (common k)) := by
  obtain ⟨p,hp,hg⟩ := moving_diagonal
    (v := fun i n ↦ √(spin i n k)) (y := fun i ↦ √(gaussian i k))
    (d := fun n ↦ √(spin n n k)) (fun i ↦ (fixed i k).sqrt) (P.close k)
  have h₁ : Tendsto (fun n ↦ gaussian n k) atTop (𝓝 (p^2)) := by
    simpa only [sq_sqrt (gaussian_nn _ _)] using hg.pow 2
  rw [common,h₁.limUnder_eq]
  exact ⟨by simpa only [round,sq_sqrt (spin_nn _ _ _)] using hp.pow 2,h₁⟩

theorem start : common 0 = 1 :=
  tendsto_nhds_unique (P.both 0).1 (tendsto_const_nhds.congr' (P.unit.mono fun _ h ↦ h.symm))

theorem positive : 0 < common 1 := by
  obtain ⟨δ,hδ,h⟩ := P.response
  exact hδ.trans_le (ge_of_tendsto (P.both 1).1 h)

theorem nonnegative (k) : 0 ≤ common k :=
  ge_of_tendsto (P.both k).2 (Eventually.of_forall fun _ ↦ gaussian_nn _ _)

end Bounds
end Laughlin.Split
