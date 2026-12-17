import Laughlin.ShiftedPair

/-! # The norm cost of changing all rows, uniformly in flux -/
noncomputable section
namespace Laughlin.Deletion
open Real Finset
variable {q b i j k : ℕ} {B : ℝ}

def rowError (q : ℕ) (B : ℝ) (b : ℕ) :=
  ∑ i ∈ cells q b, |old q b i - new q B b i|

theorem squared (h : b ∈ rows q) (hp : 0 < B) :
    rowError q B b ^ 2 ≤ 36*toll/((b+2*B)*√(b+2*B)) := by
  obtain ⟨hq,hb,ht⟩ := row_indices h
  have he : rowError q B b ≤ 6/(b+2*B)^2 * size q b := by
    rw [rowError,size,mul_sum]
    exact sum_le_sum fun i hi ↦ entry_cost h hi hp
  apply (pow_le_pow_left₀ (sum_nonneg fun _ _ ↦ abs_nonneg _) he 2).trans
  rw [mul_pow]
  apply (mul_le_mul_of_nonneg_left (size_bound (by omega : 1 ≤ q)
    (by omega : 1 ≤ b) ht (show (b:ℝ) ≤ b+2*B by linarith only [hp])) (sq_nonneg _)).trans_eq
  field_simp
  ring

theorem inverse_telescope {a : ℝ} (ha : 1 ≤ a) :
    1/(a*√a) ≤ 4/√a-4/√(a+1) := by
  have h : 0 < a := zero_lt_one.trans_le ha
  have hh : √(a+1)*(√a+√(a+1)) ≤ 4*a := by
    have ht := mul_le_mul_of_nonneg_left
      (sqrt_le_sqrt (le_add_of_nonneg_right zero_le_one : a ≤ a+1)) (sqrt_nonneg (a+1))
    rw [← sq,sq_sqrt (by positivity)] at ht
    rw [mul_add,← sq,sq_sqrt (by positivity)]
    linarith only [ha,ht]
  have he : (√(a+1)-√a)*(√a+√(a+1)) = 1 := by
    rw [mul_comm,add_comm (√a),← sq_sub_sq,sq_sqrt (by positivity),sq_sqrt h.le,add_sub_cancel_left]
  field_simp
  apply (mul_le_mul_iff_left₀ (by positivity : 0 < √a+√(a+1))).mp
  linear_combination hh - 4*a * he

theorem inverse_sum (hB : 1 ≤ B) (q : ℕ) :
    ∑ b ∈ rows q, 1/((b+2*B)*√(b+2*B)) ≤ 4/√(2*B) := by
  have hp := zero_lt_one.trans_le hB
  have he : rows q ⊆ range (2*q) := fun _ h ↦ mem_range.mpr (mem_Ico.mp h).2
  apply (sum_le_sum_of_subset_of_nonneg (f := fun b : ℕ ↦ 1/((b+2*B)*√(b+2*B)))
    he (fun _ _ _ ↦ by positivity)).trans
  let f := fun b : ℕ ↦ 4/√(b+2*B)
  have hi (b : ℕ) : 1/((b+2*B)*√(b+2*B)) ≤ f b - f (b+1) := by
    unfold f
    rw [Nat.cast_succ,add_right_comm (b:ℝ) 1]
    exact inverse_telescope (by linarith only [hB,Nat.cast_nonneg (α := ℝ) b])
  apply (sum_le_sum fun i _ ↦ hi i).trans
  rw [sum_range_sub']
  unfold f
  rw [Nat.cast_zero,zero_add]
  exact sub_le_self _ (by positivity)

def charge (B : ℝ) := 36*toll*(4/√(2*B))

theorem total (hB : 1 ≤ B) (q) :
    ∑ b ∈ rows q, rowError q B b ^ 2 ≤ charge B := by
  have hp := zero_lt_one.trans_le hB
  apply le_trans _ (mul_le_mul_of_nonneg_left (inverse_sum hB q)
    (by exact mul_pos (by norm_num) toll_pos |>.le : 0 ≤ 36*toll))
  rw [mul_sum]
  apply sum_le_sum
  intro b hb
  rw [← mul_div_assoc,mul_one]
  exact squared hb hp

end Laughlin.Deletion
