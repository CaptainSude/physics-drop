import Laughlin.RowGrid

/-! # The weighted ℓ¹ estimate on coefficient errors -/
noncomputable section
namespace Laughlin.Deletion
open Real Finset
variable {q b i j k : ℕ} {B : ℝ}

def size (q b : ℕ) := ∑ i ∈ cells q b, |cg q b i| * jump b i^2

def toll := 4*(budget 2 + budget 3)

theorem toll_pos : 0 < toll :=
  mul_pos (by norm_num) (add_pos (budget_pos _) (budget_pos _))

theorem estimate (hq : 1 ≤ q) (hb : 1 ≤ b) (h : b < 2*q) {a : ℝ} (ha : b ≤ a) :
    ∑ i ∈ cells q b, ((√a+jump b i) * (|cg q b i| * jump b i^2))^2 ≤
      2*(budget 2 + budget 3) * a^3 := by
  have ha' : 0 ≤ a := (Nat.cast_nonneg b).trans ha
  have he (i : ℕ) : ((√a+jump b i) * (|cg q b i| * jump b i^2))^2 ≤
      2*a * (cg q b i^2*jump b i^(2*2)) + 2*(cg q b i^2*jump b i^(2*3)) := by
    have ht := mul_nonneg (sq_nonneg (√a-jump b i)) (sq_nonneg (cg q b i*jump b i^2))
    rw [mul_pow,mul_pow,sq_abs,add_sq,sq_sqrt ha']
    rw [sub_sq,sq_sqrt ha'] at ht
    linear_combination ht
  apply (sum_le_sum (s := cells q b) (fun i _ ↦ he i)).trans
  rw [sum_add_distrib,← mul_sum,← mul_sum]
  have hk k := (retained_moments hq hb h k).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) ha k) (budget_pos k).le)
  exact (add_le_add (mul_le_mul_of_nonneg_left (hk 2) (by positivity))
    (mul_le_mul_of_nonneg_left (hk 3) (by norm_num))).trans_eq (by ring)

theorem size_bound (hq : 1 ≤ q) (hb : 1 ≤ b) (h : b < 2*q) {a : ℝ} (ha : b ≤ a) :
    size q b ^ 2 ≤ toll*a^3/√a := by
  have h₁ : 1 ≤ √a := Real.one_le_sqrt.mpr ((by exact_mod_cast hb : (1:ℝ) ≤ b).trans ha)
  let f := fun i ↦ (√a+jump b i)⁻¹
  let g := fun i ↦ (√a+jump b i) * (|cg q b i| * jump b i^2)
  have he : size q b = ∑ i ∈ cells q b, f i * g i := by
    refine sum_congr rfl fun i hi ↦ ?_
    exact (inv_mul_cancel_left₀ (add_pos (zero_lt_one.trans_le h₁) (separation hi)).ne' _).symm
  rw [he]
  apply (sum_mul_sq_le_sq_mul_sq _ f g).trans
  apply (mul_le_mul (spaced_grid h₁ q b) (estimate hq hb h ha)
    (sum_nonneg (fun _ _ ↦ sq_nonneg _)) (by positivity)).trans_eq
  unfold toll; ring

end Laughlin.Deletion
