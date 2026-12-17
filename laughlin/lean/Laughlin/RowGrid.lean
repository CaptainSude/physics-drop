import Laughlin.RowMoments

/-! # Summing over distinct retained pairs -/
noncomputable section
namespace Laughlin.Deletion
open Real Finset
variable {q b i j k : ℕ} {B : ℝ}

def cells (q b : ℕ) := (range (b+1)).filter fun i ↦ 1 ≤ i ∧ 2*i < b ∧ b-i ≤ q

theorem read {i} (h : i ∈ cells q b) :
    1 ≤ i ∧ i < b-i ∧ b-i ≤ q ∧ 2*i < b := by
  obtain ⟨_,ha,hb,hc⟩ := mem_filter.mp h
  omega

theorem separation (h : i ∈ cells q b) : 0 < jump b i := by
  apply sub_pos.mpr
  exact_mod_cast (read h).2.2.2

theorem grid {t : ℝ} (ht : 1 ≤ t) (n : ℕ) :
    ∑ i ∈ range n, ((t+i)⁻¹)^2 ≤ 2/t := by
  have hp : 0 < t := zero_lt_one.trans_le ht
  calc
    _ ≤ ∑ i ∈ range n, (2/(t+i) - 2/(t+↑(i+1:ℕ))) := by
      apply sum_le_sum
      intro i _
      rw [Nat.cast_add,Nat.cast_one,← add_assoc]
      field_simp
      linarith only [ht,Nat.cast_nonneg (α := ℝ) i]
    _ = 2/(t+↑(0:ℕ)) - 2/(t+n) := sum_range_sub' (fun i ↦ 2/(t+i)) _
    _ ≤ 2/t := by
      rw [Nat.cast_zero,add_zero]
      exact sub_le_self _ (by positivity)

theorem spaced_grid {t : ℝ} (ht : 1 ≤ t) (q b : ℕ) :
    ∑ i ∈ cells q b, ((t+jump b i)⁻¹)^2 ≤ 2/t := by
  let a := fun i ↦ b-2*i
  have h : Set.InjOn a (cells q b) := by
    intro i hi j hj he
    have hi' := read hi
    have hj' := read hj
    unfold a at he
    omega
  have hs : (cells q b).image a ⊆ range (b+1) := by
    intro t ht
    obtain ⟨i,_,rfl⟩ := mem_image.mp ht
    rw [mem_range]; unfold a; omega
  have he := (sum_le_sum_of_subset_of_nonneg
    (f := fun i : ℕ ↦ ((t+i)⁻¹)^2) hs (fun _ _ _ ↦ sq_nonneg _)).trans (grid ht _)
  rw [sum_image h] at he
  refine le_trans (le_of_eq (sum_congr rfl fun i hi ↦ ?_)) he
  rw [show a i = b-2*i from rfl,Nat.cast_sub (read hi).2.2.2.le,Nat.cast_mul,Nat.cast_ofNat,jump]

theorem retained_moments (hq : 1 ≤ q) (hb : 1 ≤ b) (h : b < 2*q) (k : ℕ) :
    ∑ i ∈ cells q b, cg q b i ^ 2 * jump b i ^ (2*k) ≤ budget k * (b:ℝ)^k :=
  (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ ↦
    mul_nonneg (sq_nonneg _) ((even_two_mul k).pow_nonneg _))).trans (weighted hq hb h k)

end Laughlin.Deletion
