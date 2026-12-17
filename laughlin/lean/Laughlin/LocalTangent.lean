import Laughlin.WeightedTail

/-! # The horizontal angular velocity is approximable in both sectors -/
noncomputable section
namespace Laughlin.Droplet
open Rim Split Transport MeasureTheory Filter Real Chart Finset
open scoped Topology RealInnerProductSpace
attribute [local instance] Split.Lab.meas Split.Lab.normV Split.Lab.innerV Split.Lab.finV
  Split.Lab.normY Split.Lab.spaceY Split.Lab.normZ Split.Lab.spaceZ
  Split.Lab.normE Split.Lab.innerE Split.Lab.finE Split.Lab.finA
  Split.Lab.zeroA Split.Lab.obs Split.Lab.prob
variable {P : Pool} {x y f g : Vector P} {a b s t δ ε : ℝ} {i : Site P} {n N k j : ℕ}

def center (N : ℕ) (s : ℝ) := correction (curves round N) s
def cushion (s : ℝ) := |correction G s|+1

theorem center_limit (P : Pool) (s : ℝ) :
    Tendsto (fun N ↦ center N s) atTop (𝓝 (correction G s)) :=
  ((P.bounds.sphere.first P.bounds s).const_mul s).div
    (P.bounds.sphere.value P.bounds s) (P.bounds.pos s).ne'

theorem center_le (P : Pool) (s : ℝ) :
    ∀ᶠ i in large P, |center i.N s| ≤ cushion s :=
  (((center_limit P s).abs).comp (fills P)).eventually_le_const (by unfold cushion; linarith)

section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {u : ℕ → E} {L : ℝ} {c : ℕ → ℝ}

def angular (n : ℕ) (u : ℕ → E) (s a : ℝ) :=
  ∑ j ∈ range n, (frequency a j * s^j) • u j

theorem angular_tail (h : controlled L c) (hu : ∀ k, ‖u k‖^2 = c k) (hs : 0 ≤ s)
    (ha : |a| ≤ b) (hn : k ≤ n) :
    ‖angular k u s a - angular n u s a‖ ≤ ∑ j ∈ Ico k n, series L s b j := by
  rw [norm_sub_rev,angular,angular,← sum_Ico_eq_sub _ hn]
  apply (norm_sum_le ..).trans
  apply sum_le_sum
  intro j _
  rw [norm_smul,Real.norm_eq_abs,abs_mul,abs_of_nonneg (pow_nonneg hs j),mul_assoc]
  simpa only [pow_one] using angular_bound h hu hs ha (by decide : 1 ≤ 2) j

end

def tangent (i : Site P) (s : ℝ) := angular (i.N+1) i.top s (center i.N s)
def companion (i : Site P) (s : ℝ) := angular (i.n+1) i.base s (center i.N s)

theorem local_angular (P : Pool) (s) (k) :
    Local (P := P) (fun i ↦ angular k i.top s (center i.N s))
      (fun i ↦ angular k i.base s (center i.N s)) := by
  apply Local.sum (range k) (u := fun j (i : Site P) ↦
    (frequency (center i.N s) j*s^j) • i.top j) (v := fun j (i : Site P) ↦
    (frequency (center i.N s) j*s^j) • i.base j)
  intro j _
  apply (columns P j).scale (b := ((2 + cushion s)*2^j)*|s^j|)
  filter_upwards [center_le P s] with i hi
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_right (frequency_le hi j) (abs_nonneg _)

theorem local_tangent (P : Pool) (hs : 0 ≤ s) :
    Local (P := P) (fun i ↦ tangent i s) (fun i ↦ companion i s) := by
  apply Local.approx
  intro ε he
  obtain ⟨k,hk⟩ := tail_index P.L s (cushion s) he
  refine ⟨_,_,local_angular P s k,?_⟩
  filter_upwards [center_le P s,(growing P).eventually (eventually_ge_atTop k)] with i hi hn
  exact ⟨(angular_tail i.top_control i.top_sq hs hi (Nat.le_succ_of_le (hn.trans i.below))).trans
    (hk _ (Nat.le_succ_of_le (hn.trans i.below))),
    (angular_tail i.base_control i.base_sq hs hi (Nat.le_succ_of_le hn)).trans
    (hk _ (Nat.le_succ_of_le hn))⟩

end Laughlin.Droplet
