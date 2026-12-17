import Laughlin.PolarFixed

/-! # The diagonal angular momentum and its commutators with the fields -/
noncomputable section
namespace Laughlin.Occupied.Polar
open Finset Real
open Jets hiding sq
open scoped ComplexConjugate InnerProductSpace
variable {n q k m : ℕ} {i j : Fin n} {I : Occupation n}
open Chart Transport
variable {x y : Space n} {w : Space (q+1)} {r L : ℕ}

def weight (n : ℕ) (r : ℝ) := mult (fun I : Occupation n ↦ (↑(r - total I:ℝ):ℂ))

def generator (n : ℕ) (r : ℝ) := (weight n r).restrictScalars ℝ

variable (a : ℝ)

theorem self : Herm (generator n a) := fun x y ↦ (mult_herm _ x y).symm

theorem gen_mem (hx : x ∈ sector _ r) : generator n a x ∈ sector _ r := mult_sector _ hx

theorem eigen (h : Fixed r x) : generator n a x = (a-r) • x := by
  apply PiLp.ext
  intro I
  change weight _ _ x I = _
  rw [weight,mult_at,PiLp.smul_apply,Complex.real_smul]
  by_cases hi : total I = r
  · rw [hi]
  rw [h _ hi,mul_zero,mul_zero]

theorem erase_weight (i : Fin n) (x : Space n) :
    weight n a (erase i x) = erase i (weight n a x) + (i.val:ℝ) • erase i x := by
  apply PiLp.ext
  intro I
  by_cases hi : i ∈ I
  · simp [weight,mult_at,erase_apply,hi]
  rw [weight,mult_at,erase_apply,if_neg hi,PiLp.add_apply,erase_apply,if_neg hi,
    PiLp.smul_apply,erase_apply,if_neg hi,mult_at,total_insert hi,Complex.real_smul]
  push_cast
  ring

theorem cut_weight (j : ℕ) (x : Space n) :
    weight n a (cut n j x) = cut n j (weight n a x) + (j:ℝ) • cut n j x := by
  unfold cut
  split
  · exact erase_weight _ _ _
  simp

end Laughlin.Occupied.Polar
