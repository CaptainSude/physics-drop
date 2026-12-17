import Laughlin.RowVariance

/-!
# The finite differences used to control every moment

Subtract a linear polynomial to make the difference vanish at zero.
All other possible jumps are at least one in absolute value.
-/
noncomputable section
namespace Laughlin.Deletion
open Real Finset
variable {q b i j k : ℕ} {B : ℝ}

def test (k : ℕ) (x : ℝ) := x^(2*k+2+1) - 2^(2*k+2)*x
def price (k : ℕ) : ℝ := 2*(↑(2*k+2+1:ℕ):ℝ)*3^(2*k+2)

theorem price_pos (k : ℕ) : 0 < price k := by unfold price; positivity

theorem even_pow (k : ℕ) : Even (2*k+2) := ⟨k+1,by omega⟩

theorem discrete (b i) : jump b i = 0 ∨ 1 ≤ |jump b i| := by
  rcases lt_trichotomy b (2*i) with h|h|h
  · have ht : (b:ℝ)+1 ≤ 2*i := by exact_mod_cast h
    right
    refine le_trans ?_ (neg_le_abs _)
    unfold jump; linarith only [ht]
  · left; simp [jump,h]
  have ht : 2*(i:ℝ)+1 ≤ b := by exact_mod_cast h
  right
  exact le_trans (by unfold jump; linarith only [ht] : 1 ≤ jump b i) (le_abs_self _)

theorem difference_bound (k b i) :
    test k (jump b i) - test k (jump b i-2) ≤ price k * jump b i^(2*k+2) := by
  rcases discrete b i with hz|hx
  · rw [hz,zero_sub,test,test,zero_pow (by omega : 2*k+2+1 ≠ 0),mul_zero,
      pow_succ (-2:ℝ),(even_pow k).neg_pow,zero_pow (by omega : 2*k+2 ≠ 0)]
    ring_nf; exact le_rfl
  let x := jump b i
  obtain ⟨y,hy,he⟩ := exists_hasDerivAt_eq_slope (fun t ↦ t^(2*k+2+1))
    (fun t ↦ (↑(2*k+2+1:ℕ):ℝ)*t^(2*k+2)) (by linarith : x-2 < x)
    (by fun_prop) (fun t _ ↦ hasDerivAt_pow _ t)
  rw [sub_sub_cancel,eq_div_iff (by norm_num : (2:ℝ) ≠ 0)] at he
  have hh : |y| ≤ 3*|x| := by
    rw [abs_le]
    constructor <;> linarith only [hy.1,hy.2,show 1 ≤ |x| from hx,le_abs_self x,neg_le_abs x]
  have hl := pow_le_pow_left₀ (abs_nonneg y) hh (2*k+2)
  rw [(even_pow k).pow_abs,mul_pow,(even_pow k).pow_abs] at hl
  change test k x - test k (x-2) ≤ price k * x^(2*k+2)
  unfold test price
  linarith only [he,mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (2*k+2+1)),
    show 0 ≤ (2:ℝ)^(2*k+2) by positivity]

theorem compare_jumps (hq : 1 ≤ q) (hi : i ≤ b) (k : ℕ) :
    mass q b i * right q b i * (test k (jump b i)-test k (jump b i-2)) ≤
    q*b*price k * (mass q b i * jump b i^(2*k+2)) := by
  have h := traffic_bounds hq hi
  apply (mul_le_mul_of_nonneg_left (difference_bound k b i) h.1).trans
  apply (mul_le_mul_of_nonneg_right h.2 (mul_nonneg (price_pos k).le
    ((even_pow k).pow_nonneg _))).trans_eq
  ring

end Laughlin.Deletion
