import Laughlin.PrintOrdered

/-! # Conversion of the normalized pair row to unnormalized monomials -/
noncomputable section
namespace Laughlin.Occupied.Print
open Finset Real Chart
open scoped ComplexConjugate InnerProductSpace
variable {n q k b i j : ℕ} {x y : Space (q+1)} {s t : ℝ}
  {ι κ : Type} {u : Finset ι} {v : Finset κ}
  {e : ι → Rim.Index n} {f : κ → Rim.Index n} {a : ι → ℂ} {c : κ → ℂ}

theorem row_norm (hq : 1 ≤ q) (hb : 1 ≤ b) :
    Droplet.rowNorm (wt q) b = 2*Deletion.flux q b / (q:ℝ)^b := by
  rw [← Deletion.second hq hb,Deletion.moment,Finset.sum_div]
  refine sum_congr rfl fun i hi ↦ ?_
  have hi' := Nat.le_of_lt_succ (mem_range.mp hi)
  have he : (↑(b-i:ℕ):ℝ) - i = Deletion.jump b i := by
    rw [Deletion.jump,Nat.cast_sub hi']; ring
  have hh : (q:ℝ)^b = (q:ℝ)^i * (q:ℝ)^(b-i) := by
    rw [← pow_add,Nat.add_sub_of_le hi']
  rw [he,weight_all,weight_all,hh,Deletion.mass,Deletion.bin,Deletion.bin]
  norm_num only [Nat.mul_zero,Nat.zero_add]
  simp only [div_eq_mul_inv,mul_inv,inv_inv]
  ring

def strength (q n b : ℕ) := (((n:ℝ)+2)*((n:ℝ)+1))*(q:ℝ)^b/Deletion.flux q b

theorem sq_factor (n : ℕ) (hi : i ≤ b) (hu : i ≤ q) (hv : b-i ≤ q) :
    (√(Deletion.mass q b i / Deletion.flux q b) *
      (factor q n (b-i)*factor q (n+1) i))^2 = strength q n b := by
  have h : 0 ≤ Deletion.flux q b := mul_nonneg (Nat.cast_nonneg _) (Deletion.bin_nn ..)
  have hu' := Nat.cast_pos (α := ℝ) |>.mpr (Nat.choose_pos hu)
  have hv' := Nat.cast_pos (α := ℝ) |>.mpr (Nat.choose_pos hv)
  have hh : (q:ℝ)^b = (q:ℝ)^i * (q:ℝ)^(b-i) := by
    rw [← pow_add,Nat.add_sub_of_le hi]
  rw [mul_pow,sq_sqrt (div_nonneg (Deletion.mass_nn ..) h),mul_pow,Print.square,Print.square,
    weight hu,weight hv,Deletion.mass,Deletion.bin,Deletion.bin,strength,hh,Nat.cast_succ]
  by_cases hz : Deletion.flux q b = 0
  · simp [hz]
  field_simp
  ring

theorem contraction_factor (n : ℕ) (hi : i ≤ b) (hu : i ≤ q) (hv : b-i ≤ q) :
    Deletion.cg q b i * (factor q n (b-i)*factor q (n+1) i) =
      Deletion.jump b i * √(strength q n b) := by
  rw [Deletion.cg,mul_assoc,← sq_factor n hi hu hv,sqrt_sq]
  unfold factor Rim.scale; positivity

end Laughlin.Occupied.Print
