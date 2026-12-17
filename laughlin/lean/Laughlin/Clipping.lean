import Laughlin.Singular

/-! # Clipping the middle of a singular spectrum -/

noncomputable section
open Finset
namespace Laughlin.Jets

variable {n q k : ℕ} {S U : ℝ} {a b : ℂ}

/-- Keep only the first and last k singular values. -/
def ends (n k : ℕ) : Finset (Fin n) :=
  univ.filter (fun i ↦ i.val < k) ∪ univ.filter (fun i ↦ i.rev.val < k)

theorem ends_card (n k : ℕ) : #(ends n k) ≤ 2*k := by
  have h (f : Fin n → Fin n) (hf : Function.Injective f) :
      #(univ.filter (fun i ↦ (f i).val < k)) ≤ k := by
    conv_rhs => rw [← card_range k]
    apply card_le_card_of_injOn (fun i ↦ (f i).val)
    · exact fun _ hi ↦ mem_range.mpr (mem_filter.mp hi).2
    exact fun _ _ _ _ h ↦ hf (Fin.ext h)
  rw [two_mul]
  exact (card_union_le _ _).trans (add_le_add (h id Function.injective_id)
    (h Fin.rev Fin.revPerm.injective))

def clip (s : Fin n → ℝ) (k : ℕ) (i : Fin n) := if i ∈ ends n k then s i else 1

theorem clip_pos {s : Fin n → ℝ} (hs : ∀ i, 0 < s i) (k i) : 0 < clip s k i := by
  unfold clip; split <;> [exact hs _; exact one_pos]

def major (U : ℝ) (k j : ℕ) := cost U ^ 2 / ((max k j:ℕ):ℝ)
def increment (U : ℝ) (k j : ℕ) := major U k j - major U k (j+1)

theorem inc_nn (U) (hk : 0 < k) (j) : 0 ≤ increment U k j := by
  unfold increment major
  apply sub_nonneg.mpr
  apply div_le_div_of_nonneg_left (sq_nonneg _) _ _
  · exact_mod_cast (show 0 < max k j by omega)
  exact_mod_cast (show max k j ≤ max k (j+1) by omega)

theorem inc_le (U) (k n : ℕ) : ∑ i : Fin n, increment U k i.val ≤ cost U ^ 2 / k := by
  rw [Fin.sum_univ_eq_sum_range (increment U k)]
  have h := sum_range_sub (major U k) n
  have h' : ∑ j ∈ range n, increment U k j = major U k 0 - major U k n := by
    rw [← neg_sub (major U k n),← h,← Finset.sum_neg_distrib]
    simp only [neg_sub,increment]
  rw [h',major,Nat.max_zero]
  exact sub_le_self _ (by unfold major; positivity)

theorem inc_bound {j : ℕ} {x : ℝ} (hk : 0 < k) (hj : k ≤ j)
    (hp : 0 ≤ x) (h : ((j:ℝ)+1)*x ≤ cost U) : x^2 ≤ increment U k j := by
  unfold increment major
  rw [max_eq_right hj,max_eq_right (by omega : k ≤ j+1),Nat.cast_succ]
  have hj' : 0 < (j:ℝ) := by exact_mod_cast (hk.trans_le hj)
  have h₁ := pow_le_pow_left₀ (by positivity) h 2
  rw [mul_pow] at h₁
  field_simp
  nlinarith only [h₁,mul_nonneg (show 0 ≤ (j:ℝ)+1 by positivity) (sq_nonneg x)]

def distanceSq (s t : Fin n → ℝ) := ∑ i, (s i - t i)^2

namespace Frame
variable (F : Frame n q S a b)

theorem summable_error (ha : ‖a‖ ≤ U) (hb : ‖b‖ ≤ U) (hk : 0 < k) :
    distanceSq F.s (clip F.s k) ≤ 2 * (cost U ^ 2 / k) := by
  calc
    _ ≤ ∑ i : Fin n, (increment U k i.val + increment U k i.rev.val) := by
      apply sum_le_sum
      intro i _
      unfold clip
      split
      · simpa using add_nonneg (inc_nn U hk i.val) (inc_nn U hk i.rev.val)
      next h =>
        simp only [ends,mem_union,mem_filter,mem_univ,true_and,not_or,not_lt] at h
        rcases le_total 1 (F.s i) with hi | hi
        · exact (inc_bound hk h.1 (sub_nonneg.mpr hi) (F.top ha hb i)).trans
            (le_add_of_nonneg_right (inc_nn U hk _))
        rw [← neg_sub 1,neg_sq]
        exact (inc_bound hk h.2 (sub_nonneg.mpr hi) (F.bottom ha hb i)).trans
          (le_add_of_nonneg_left (inc_nn U hk _))
    _ ≤ _ := by
      rw [sum_add_distrib,show (∑ i : Fin n, increment U k i.rev.val) =
        ∑ i : Fin n, increment U k i.val from
          Equiv.sum_comp Fin.revPerm (fun i : Fin n ↦ increment U k i.val),two_mul]
      exact add_le_add (inc_le ..) (inc_le ..)


theorem clip_le (ha : ‖a‖ ≤ U) (hb : ‖b‖ ≤ U) (k i) : clip F.s k i ≤ stretch U := by
  unfold clip
  split
  · exact (F.bounded ha hb i).1
  exact stretch_ge U

theorem product_bounds (ha : ‖a‖ ≤ U) (hb : ‖b‖ ≤ U) (k : ℕ) (I : Finset (Fin n)) :
    (∏ i ∈ I, clip F.s k i) ≤ stretch U ^ (2*k) ∧
      1 ≤ stretch U ^ (2*k) * ∏ i ∈ I, clip F.s k i := by
  let J := I.filter (fun i ↦ i ∈ ends n k)
  have hc : #J ≤ 2*k := (card_le_card (show J ⊆ ends n k from
    fun _ hi ↦ (mem_filter.mp hi).2)).trans (ends_card n k)
  have hp := pow_le_pow_right₀ (stretch_ge U) hc
  have he : ∏ i ∈ I, clip F.s k i = ∏ i ∈ J, F.s i :=
    (prod_filter _ _).symm
  rw [he]
  constructor
  · apply le_trans _ hp
    rw [← prod_const]
    exact prod_le_prod (fun _ _ ↦ (F.pos _).le) (fun i _ ↦ (F.bounded ha hb i).1)
  apply le_trans _ (mul_le_mul_of_nonneg_right hp (prod_nonneg fun i _ ↦ (F.pos i).le))
  rw [← prod_const,← prod_mul_distrib]
  simpa using prod_le_prod (s := J) (f := fun _ ↦ (1:ℝ)) (fun _ _ ↦ zero_le_one) (g := fun i ↦ stretch U * F.s i) (fun i _ ↦ (F.bounded ha hb i).2)

end Frame
end Laughlin.Jets

