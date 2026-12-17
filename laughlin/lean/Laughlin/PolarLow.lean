import Laughlin.PolarConstraints

/-! # The empty and one-electron sectors -/
noncomputable section
namespace Laughlin.Occupied.Cut
variable {n : ℕ}

theorem through (x : Space n) (i : ℕ) :
    Q n (cut n i x) = cut n i (Q n x) - cut n i x := by
  by_cases h : i < n
  · rw [cut,dif_pos h,down]
  simp [cut,h]

end Laughlin.Occupied.Cut

namespace Laughlin.Occupied.Polar
open MeasureTheory Real Finset Chart
open scoped InnerProductSpace ComplexConjugate ENNReal
variable {n m q k j : ℕ} {i l : Fin (q+1)} {w : Space (q+1)}
open Cut

theorem empty {x : Space q} (h : x ∈ sector _ 0) (i : Fin q) : erase i x = 0 := by
  rw [mem_sector,Nat.cast_zero,zero_smul] at h
  have hx := number x
  rw [h,inner_zero_right] at hx
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp
    ((sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)).mp hx.symm i (mem_univ i)))

theorem vacuum_lower {x : Space q} (h : x ∈ sector _ 0) (v) : lower v x = 0 := by
  simp [lower_apply,empty h]

theorem vacuum_cut {x : Space q} (h : x ∈ sector _ 0) (j) : cut q j x = 0 := by
  unfold cut
  split
  · exact empty h _
  rfl

theorem fewer {x : Space q} (h : x ∈ sector _ (n+1)) (j) :
    cut q j x ∈ sector _ n := by
  rw [mem_sector] at h ⊢
  rw [through,h,Nat.cast_succ,add_smul,one_smul,map_add,add_sub_cancel_right]
  exact (cut q j).map_smul_of_tower _ _

theorem no_pair (hn : n ≤ 1) (h : w ∈ sector _ n) : w ∈ Z q := by
  apply (mem_Z _).mpr
  intro b _
  rw [row_apply]
  cases n with
  | zero => simp [vacuum_cut h]
  | succ n =>
    obtain rfl : n = 0 := by omega
    exact sum_eq_zero fun i _ ↦ by rw [vacuum_cut (fewer h i),smul_zero]

end Laughlin.Occupied.Polar
