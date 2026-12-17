import Laughlin.PolarGenerator

/-! # Decomposing every number sector into its homogeneous subspaces -/
noncomputable section
namespace Laughlin.Occupied.Polar
open Finset Real
open Jets hiding sq
open scoped ComplexConjugate InnerProductSpace
variable {n q k m : ℕ} {i j : Fin n} {I : Occupation n}
open Chart Transport
variable {x y : Space n} {w : Space (q+1)} {r L : ℕ}

def part (r : ℕ) (x : Space n) := mult (fun I ↦ if total I = r then 1 else 0) x

theorem part_at (r : ℕ) (x : Space n) (I) :
    part r x I = if total I = r then x I else 0 := by
  rw [part,mult_at]
  split <;> simp

theorem total_le (I : Occupation n) : total I ≤ total (univ : Occupation n) :=
  sum_le_sum_of_subset (subset_univ _)

theorem assemble (x : Space n) : x = ∑ r ∈ range (total (univ : Occupation n)+1), part r x := by
  apply PiLp.ext
  intro I
  rw [sum_apply,sum_eq_single_of_mem (total I) (mem_range.mpr (Nat.lt_succ_of_le (total_le I))),
    part_at,if_pos rfl]
  exact fun j _ h ↦ (part_at j x I).trans (if_neg h.symm)

theorem spectral (hw : w ∈ sector _ n) :
    ∃ (s : ℕ) (y : ℕ → Space (q+1)), w = ∑ j ∈ range s, y j ∧
      ∀ j < s, y j ∈ sector _ n ∧ Split.Pure j (evaluation _ n (y j)) := by
  refine ⟨_,fun j ↦ part j w,assemble w,fun j _ ↦ ⟨mult_sector _ hw,
    fixed_pure (fun I hi ↦ ?_) n⟩⟩
  exact (part_at j w I).trans (if_neg hi)

theorem eigen_support (a : ℝ) (h : generator n a x = (a-r) • x) : Fixed r x := by
  intro I hi
  have he : weight n a x I = ((a-r) • x) I := by rw [← h]; rfl
  rw [weight,mult_at,PiLp.smul_apply,Complex.real_smul] at he
  by_contra hn
  have hl := Complex.ofReal_injective (mul_right_cancel₀ hn he)
  exact hi (Nat.cast_injective (R := ℝ) (by linarith only [hl]))

end Laughlin.Occupied.Polar
