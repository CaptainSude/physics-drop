import Laughlin.SwapRemainder

/-! # Clipping the far exterior, leaving all matched cells unchanged -/
noncomputable section
namespace Laughlin.Swap
open MeasureTheory Real Finset Filter
open scoped Topology
variable {Ω : Type*} [MeasurableSpace Ω] {μ ν : Measure Ω}
  [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  {a b c d r s t u v K M ε δ : ℝ} {n m j k : ℕ}
  {f g h : Ω → ℝ} {F G : Ω × Ω → ℝ}
  {L R : Ω → Ω → Prop}

variable {Z : Fin (k+1) → Ω × Ω → ℝ} {V : Ω × Ω → ℝ}
  {p : Fin k → Ω → Ω → Prop} {q : Fin k → Ω → Ω → Prop}

theorem clip_test (h : Measurable f) (hh : Reads L f) (hr : 0 ≤ r) :
    Test L r (fun x ↦ clip r (f x)) := by
  refine ⟨measurable_const.max (h.min measurable_const),hr,fun x ↦ ?_,
    fun x y hxy ↦ by rw [hh x y hxy]⟩
  exact abs_le.mpr ⟨le_max_left ..,max_le (by linarith) (min_le_right ..)⟩

def clipSize (k : ℕ) (a : ℝ) := (k+1:ℕ)*(a+1)

structure Partition (p q : Fin k → Ω → Ω → Prop) (F V : Ω × Ω → ℝ) (a : ℝ) where
  large : 1 ≤ a
  base : ∀ i, ∃ H J, Test (twice (p i)) a H ∧ (∀ x, H x.swap = -H x) ∧
    Test (twice (q i)) a J ∧ ∀ x, F x = H x*J x
  inner : Fin k → Ω × Ω → ℝ
  far : Ω × Ω → ℝ
  logSum : ∀ x, V x = ∑ i, inner i x + far x
  inner_meas : ∀ i, Measurable (inner i)
  inner_bound : ∀ i x, |inner i x| ≤ a
  paired : ∀ i x, inner i x.swap = inner i x
  outer_meas : Measurable far
  inside : ∀ i j, j < i → Reads (twice (p i)) (inner j)
  outside : ∀ i j, i < j → Reads (twice (q i)) (inner j)
  remote : ∀ i, Reads (twice (q i)) far

namespace Partition
variable (P : Partition p q F V a)

def layers (i : Fin (k+1)) : Ω × Ω → ℝ :=
  Fin.lastCases (fun x ↦ clip (clipSize k a) (P.far x)) P.inner i

include P in
theorem margin : 1 ≤ clipSize k a ∧ a ≤ clipSize k a := by
  have h := P.large
  have hi : 1 ≤ (k+1:ℕ) := by omega
  have hh : a+1 ≤ clipSize k a :=
    le_mul_of_one_le_left (by linarith) (by exact_mod_cast hi)
  constructor <;> linarith

theorem strips : Strips p q F P.layers a (clipSize k a) := by
  have ha := zero_le_one.trans P.margin.1
  refine ⟨P.large,P.margin.1,P.base,?_,?_⟩
  · intro i j
    induction j using Fin.lastCases with
    | last => exact fun h ↦ (not_lt_of_ge (Fin.le_last _) h).elim
    | cast j =>
      intro h
      rw [layers,Fin.lastCases_castSucc]
      exact ⟨⟨P.inner_meas j,ha,fun x ↦ (P.inner_bound j x).trans P.margin.2,
        P.inside i j (Fin.castSucc_lt_castSucc_iff.mp h)⟩,P.paired j⟩
  intro i j
  induction j using Fin.lastCases with
  | last =>
    intro _
    rw [layers,Fin.lastCases_last]
    exact clip_test P.outer_meas (P.remote i) ha
  | cast j =>
    intro h
    rw [layers,Fin.lastCases_castSucc]
    exact ⟨P.inner_meas j,ha,fun x ↦ (P.inner_bound j x).trans P.margin.2,
      P.outside i j (Fin.castSucc_lt_castSucc_iff.mp h)⟩

theorem approximation (x) :
    |exp (V x) - Strips.approx k (∑ i, P.layers i x)| ≤ 3 * exp (2*|V x|)/2^k := by
  have h : |∑ i, P.inner i x| + k ≤ clipSize k a := by
    have hh := (abs_sum_le_sum_abs _ univ).trans (sum_le_sum (fun i _ ↦ P.inner_bound i x))
    rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at hh
    unfold clipSize; push_cast; linarith only [hh,P.large]
  rw [Fin.sum_univ_castSucc,P.logSum]
  simp only [layers,Fin.lastCases_castSucc,Fin.lastCases_last]
  exact replace (clipped h _).1 (clipped h _).2

end Partition
end Laughlin.Swap

