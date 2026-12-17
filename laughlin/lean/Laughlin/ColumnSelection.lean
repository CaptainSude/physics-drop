import Laughlin.SplitDegrees

/-! # Recovering real polynomial coefficients in any real module -/
noncomputable section
namespace Laughlin.Split
open Finset Real Chart
variable {n k i j q N : ℕ} {s t R u : ℝ}
open Polynomial

def select (n k i : ℕ) : ℝ :=
  (Lagrange.basis (range (n+1)) (fun j : ℕ ↦ (j:ℝ)) i).coeff k

theorem select_power (hj : j ≤ n) (k) :
    ∑ i ∈ range (n+1), select n k i * (i:ℝ)^j = if k = j then 1 else 0 := by
  have h : Set.InjOn (fun i : ℕ ↦ (i:ℝ)) ↑(range (n+1)) :=
    fun _ _ _ _ he ↦ Nat.cast_injective he
  have he := congrArg (fun p : ℝ[X] ↦ p.coeff k)
    (Lagrange.eq_interpolate (f := X^j) h (by rw [degree_X_pow,card_range]; exact_mod_cast Nat.lt_succ_of_le hj))
  rw [Lagrange.interpolate_apply] at he
  simp only [coeff_X_pow,finset_sum_coeff,coeff_C_mul,eval_pow,eval_X] at he
  exact (sum_congr rfl fun _ _ ↦ mul_comm ..).trans he.symm

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

def pick (n k : ℕ) (f : ℝ → V) := ∑ i ∈ range (n+1), select n k i • f i

theorem pick_sum (x : ℕ → V) (hk : k ≤ n) :
    pick n k (fun s ↦ ∑ j ∈ range (n+1), s^j • x j) = x k := by
  simp only [pick,smul_sum,smul_smul]
  rw [sum_comm]
  simp_rw [← sum_smul]
  rw [sum_eq_single_of_mem k (mem_range.mpr (by omega))]
  · rw [select_power hk,if_pos rfl,one_smul]
  intro j hj h
  rw [select_power (Nat.le_of_lt_succ (mem_range.mp hj)),if_neg (Ne.symm h),zero_smul]

theorem pick_product {W : Type*} [AddCommGroup W] [Module ℝ W]
    (A : ℕ → V →ₗ[ℝ] W) (x : ℕ → V) (hx : ∀ j, n < j → x j = 0)
    (ha : ∀ i, q < i → A i = 0) :
    pick (n+q) k (fun s ↦ ∑ i ∈ range (q+1), s^i • A i
      (∑ j ∈ range (n+1), s^j • x j)) =
    ∑ j ∈ range (k+1), A (k-j) (x j) := by
  simp only [pick,map_sum,map_smul,smul_sum,smul_smul,← pow_add]
  rw [sum_comm]
  have he i (hi : i ∈ range (q+1)) :
      ∑ t ∈ range (n+q+1), ∑ j ∈ range (n+1),
        (select (n+q) k t * (t:ℝ)^(i+j)) • A i (x j) =
      ∑ j ∈ range (n+1), if k = i+j then A i (x j) else 0 := by
    rw [sum_comm]
    apply sum_congr rfl
    intro j hj
    rw [← sum_smul,select_power (by rw [mem_range] at hi hj; omega)]
    split <;> simp
  rw [sum_congr rfl he,sum_comm]
  apply sum_congr_of_eq_on_inter
  · intro j hj hj'
    rw [mem_range] at hj'
    exact sum_eq_zero fun i _ ↦ if_neg (by omega)
  · intro j hj hj'
    rw [mem_range] at hj'
    rw [hx j (by omega),map_zero]
  · intro j hj hj'
    have hn := mem_range.mp hj'
    by_cases hq : k-j ≤ q
    · rw [sum_eq_single_of_mem (k-j) (mem_range.mpr (by omega)),if_pos (by omega)]
      intro i _ h
      rw [if_neg (by omega)]
    rw [ha _ (by omega),LinearMap.zero_apply]
    exact sum_eq_zero fun i hi ↦ if_neg (by rw [mem_range] at hi; omega)

end Laughlin.Split
