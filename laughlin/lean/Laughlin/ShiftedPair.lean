import Laughlin.DeletedRows

/-! # Entrywise comparison of the regularized and old Clebsch–Gordan arrays -/
noncomputable section
namespace Laughlin.Deletion
open Real Finset
variable {q b i j k : ℕ} {B : ℝ}

def old (q b i : ℕ) := cg (q-1) (b-2) (i-1)
def rowScale (q : ℕ) (B : ℝ) (b : ℕ) := center B b / root q b
def new (q : ℕ) (B : ℝ) (b i : ℕ) :=
  rowScale q B b * cg q b i * s B i * s B (b-i:ℕ)

theorem shift_mass (h : b ∈ rows q) (hi : i ∈ cells q b) :
    (q:ℝ)^2 * mass (q-1) (b-2) (i-1) = mass q b i * i * (b-i:ℕ) := by
  obtain ⟨h₁,h₂,h₃,_⟩ := read hi
  have hq := (row_indices h).1
  unfold mass
  rw [show b-2-(i-1) = b-i-1 by omega,sq,mul_mul_mul_comm,
    ← down (by omega : 1 ≤ q) h₁,← down (by omega : 1 ≤ q) (by omega : 1 ≤ b-i)]
  ring

theorem shift (h : b ∈ rows q) (hi : i ∈ cells q b) :
    root q b * old q b i = cg q b i * (√i * √(b-i:ℕ)) := by
  obtain ⟨h₁,h₂,_⟩ := read hi
  have hb := (row_indices h).2.1
  have hj : jump (b-2) (i-1) = jump b i := by
    rw [jump,jump,Nat.cast_sub h₁,Nat.cast_sub (by omega : 2 ≤ b)]
    push_cast; ring
  have hf := row_pos h
  rw [root,old,cg,hj,cg,mul_mul_mul_comm,mul_comm (q:ℝ),mul_assoc,mul_assoc]
  apply congrArg (jump b i * ·)
  rw [← sqrt_mul (div_pos hf.2 hf.1).le,← sqrt_mul (Nat.cast_nonneg i),
    ← sqrt_mul (div_nonneg (mass_nn ..) hf.1.le)]
  conv_lhs => lhs; rw [← sqrt_sq (Nat.cast_nonneg (α := ℝ) q)]
  rw [← sqrt_mul (sq_nonneg _)]
  apply congrArg Real.sqrt
  rw [div_mul_div_comm,mul_div_assoc,div_mul_eq_mul_div]
  have hp := hf.2.ne'
  have hp' := hf.1.ne'
  field_simp
  linear_combination shift_mass h hi

theorem entry_cost (h : b ∈ rows q) (hi : i ∈ cells q b) (hp : 0 < B) :
    |old q b i - new q B b i| ≤ 6/(b+2*B)^2 * (|cg q b i| * jump b i^2) := by
  obtain ⟨h₁,h₂,_,_⟩ := read hi
  have hx : (0:ℝ) < i := by positivity
  have hy : (0:ℝ) < ↑(b-i:ℕ) := Nat.cast_pos.mpr (by omega)
  have he := change_bound hp hx hy
  have hj : (i:ℝ) + ↑(b-i:ℕ) = b := by exact_mod_cast (by omega : i+(b-i)=b)
  have hd : (↑(b-i:ℕ):ℝ)-i = jump b i := by rw [Nat.cast_sub (by omega : i ≤ b),jump]; ring
  rw [loss,hj,hd] at he
  apply (mul_le_mul_iff_right₀ (root_pos h)).mp
  rw [abs_sub_comm,← abs_of_pos (root_pos h),← abs_mul,abs_of_pos (root_pos h),mul_sub,shift h hi]
  have hw : root q b * new q B b i =
      cg q b i * (center B b * s B i * s B (b-i:ℕ)) := by
    have := root_pos h
    unfold new rowScale; field_simp
  rw [hw,← mul_sub,abs_mul]
  apply (mul_le_mul_of_nonneg_left he (abs_nonneg _)).trans
  have hh := mul_le_mul_of_nonneg_right (root_bound h)
    (show 0 ≤ |cg q b i| *(jump b i^2/(b+2*B)^2) by positivity)
  linear_combination hh

end Laughlin.Deletion
