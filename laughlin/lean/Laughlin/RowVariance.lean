import Laughlin.RowBalance

/-! # Normalizing the squared pair coefficients -/
noncomputable section
namespace Laughlin.Deletion
open Real Finset
variable {q b i j k : ℕ} {B : ℝ}

theorem vandermonde (q b : ℕ) :
    (∑ i ∈ range (b+1), mass q b i) = bin (q+q) b := by
  dsimp only [mass,bin]
  rw [Nat.add_choose_eq,Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j ↦ q.choose i * q.choose j)]
  push_cast; rfl

theorem traffic (hq : 1 ≤ q) (hb : 1 ≤ b) :
    (∑ i ∈ range (b+1), mass q b i * right q b i) = q * flux q b := by
  rw [sum_range_succ,vanish,add_zero,sum_congr rfl
    (fun i hi ↦ conductance hq (mem_range.mp hi)),← mul_sum]
  have he := vandermonde (q-1) (b-1)
  rw [Nat.sub_add_cancel hb,show q-1+(q-1) = 2*q-2 by omega] at he
  rw [he,flux,sq,mul_assoc]

def moment (q b k : ℕ) := ∑ i ∈ range (b+1), mass q b i * jump b i ^ (2*k+2)

theorem jump_sq (q b i k) : 0 ≤ mass q b i * jump b i ^ (2*k+2) :=
  mul_nonneg (mass_nn ..) (Even.pow_nonneg (by exact ⟨k+1,by omega⟩) _)

theorem second (hq : 1 ≤ q) (hb : 1 ≤ b) : moment q b 0 = 2 * flux q b := by
  have he := integration hq b id
  simp only [id_eq,sub_sub_cancel,← sq,← sum_mul,traffic hq hb] at he
  apply mul_left_cancel₀ (show (q:ℝ) ≠ 0 by positivity)
  rw [moment,show 2*0+2=2 by rfl,he]
  ring

theorem nonzero (hq : 1 ≤ q) (hb : 1 ≤ b) (h : b < 2*q) : 0 < flux q b :=
  mul_pos (by positivity) (Nat.cast_pos.mpr (Nat.choose_pos (by omega)))

theorem traffic_bounds (hq : 1 ≤ q) (hi : i ≤ b) :
    0 ≤ mass q b i * right q b i ∧
    mass q b i * right q b i ≤ mass q b i * (q*b:ℝ) := by
  constructor
  · rcases hi.eq_or_lt with he|he
    · rw [he,vanish]
    rw [conductance hq he]
    exact mul_nonneg (sq_nonneg _) (mass_nn ..)
  apply mul_le_mul_of_nonneg_left _ (mass_nn ..)
  unfold right
  have h : (i:ℝ) ≤ b := by exact_mod_cast hi
  exact mul_le_mul (sub_le_self _ (Nat.cast_nonneg _)) (sub_le_self _ (Nat.cast_nonneg _))
    (sub_nonneg.mpr h) (Nat.cast_nonneg _)

end Laughlin.Deletion
