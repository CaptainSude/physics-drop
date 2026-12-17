import Laughlin.FlatWeights

/-!
# Interchanging the droplet and flux limits

This use of completeness requires uniformity in the outer size, but no
rate at all in the fixed-particle limit.
-/
noncomputable section
namespace Laughlin.Rim
open Chart Finset
variable {n m q : ℕ}
open Filter Real
open scoped Topology

variable {j : ℕ} {pair : Bool}

theorem diagonal {d y r : ℕ → ℝ} {u : ℕ → ℕ → ℝ} {k : ℕ}
    (lim : ∀ i, Tendsto (u i) atTop (𝓝 (y i)))
    (zero : Tendsto r atTop (𝓝 0))
    (bound : ∀ i, k ≤ i → ∀ᶠ n in atTop, |d n - u i n| ≤ r i) :
    ∃ p, Tendsto d atTop (𝓝 p) ∧ Tendsto y atTop (𝓝 p) ∧
      ∀ i, k ≤ i → |p-y i| ≤ r i := by
  have hc : CauchySeq d := by
    apply Metric.cauchySeq_iff.mpr
    intro ε hε
    have hp : 0 < ε/4 := by positivity
    obtain ⟨i,hi,he⟩ := ((eventually_ge_atTop k).and (zero.eventually_lt_const hp)).exists
    obtain ⟨n,hn⟩ := eventually_atTop.1 ((bound _ hi).and (Metric.tendsto_nhds.1 (lim i) _ hp))
    refine ⟨n,fun a ha b hb ↦ ?_⟩
    obtain ⟨h₁,h₂⟩ := hn a ha
    obtain ⟨h₃,h₄⟩ := hn b hb
    rw [Real.dist_eq] at h₂ h₄ ⊢
    apply abs_sub_lt_iff.mpr
    constructor <;> linarith only [he,h₁,h₂,h₃,h₄,le_abs_self (d a - u i a),
      neg_le_abs (d a - u i a),le_abs_self (d b - u i b),neg_le_abs (d b - u i b),
      le_abs_self (u i a-y i),neg_le_abs (u i a-y i),le_abs_self (u i b-y i),neg_le_abs (u i b-y i)]
  obtain ⟨p,hp⟩ := cauchySeq_tendsto_of_complete hc
  have he i hi := le_of_tendsto (hp.sub (lim i)).abs (bound i hi)
  refine ⟨p,hp,?_,he⟩
  apply Metric.tendsto_nhds.2
  intro ε hε
  filter_upwards [eventually_ge_atTop k,zero.eventually_lt_const hε] with i hi ht
  rw [Real.dist_eq,abs_sub_comm]
  exact (he i hi).trans_lt ht

def occupation (m : ℕ) (pair : Bool) (n q j : ℕ) :=
  (table m (n+2)).fraction pair j (sphere q)
def planar (m : ℕ) (pair : Bool) (n j : ℕ) := (table m (n+2)).fraction pair j flat
def filled (m : ℕ) (pair : Bool) (n j : ℕ) := occupation m pair n (flux (n+2) m) j

theorem flux_grows (m : ℕ) : Tendsto (fun n ↦ flux (n+2) m) atTop atTop :=
  tendsto_atTop_mono (fun n ↦ show n ≤ flux (n+2) m by unfold flux; omega) tendsto_id

theorem fixed (m : ℕ) (pair : Bool) (i j : ℕ) : Tendsto
    (fun n ↦ occupation m pair i (flux (n+2) m) j) atTop (𝓝 (planar m pair i j)) :=
  (Table.fraction_limit _ _ _).comp (flux_grows m)

def losses (C g : ℝ) (j k : ℕ) := 4*((j:ℝ)+1)*remainder C g (k+2)

theorem losses_zero {C g : ℝ} (hC : 1 ≤ C) (hg : 0 < g) (j : ℕ) :
    Tendsto (losses C g j) atTop (𝓝 0) := by
  simpa only [losses,Function.comp_apply,mul_zero] using
    ((remainder_zero hC hg).comp (tendsto_add_atTop_nat 2)).const_mul (4*((j:ℝ)+1))

end Laughlin.Rim
