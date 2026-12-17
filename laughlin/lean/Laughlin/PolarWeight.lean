import Laughlin.PluralNumber
import Laughlin.AngularComponents

/-! # The number and angular labels of an occupation vector -/
noncomputable section
namespace Laughlin.Occupied.Polar
open Finset Real
open Jets hiding sq
open scoped ComplexConjugate InnerProductSpace
variable {n q k m : ℕ} {i j : Fin n} {I : Occupation n}
open Chart Transport
variable {x y : Space n} {w : Space (q+1)} {r L : ℕ}

def total (I : Occupation n) := ∑ i ∈ I, i.val

theorem total_insert (h : i ∉ I) : total (insert i I) = i.val + total I :=
  sum_insert h

def mult (a : Occupation n → ℂ) : End n :=
  LinearMap.toContinuousLinearMap {
    toFun x := WithLp.toLp 2 (fun I ↦ a I * x I)
    map_add' x y := by
      apply PiLp.ext
      intro I
      simp [mul_add]
    map_smul' z x := by
      apply PiLp.ext
      intro I
      simp [mul_left_comm]
  }

theorem mult_at (a : Occupation n → ℂ) (x : Space n) (I) :
    mult a x I = a I * x I := rfl

theorem mult_sector (a : Occupation n → ℂ) (hx : x ∈ sector _ r) :
    mult a x ∈ sector _ r := by
  rw [mem_sector] at hx ⊢
  have he : Q _ (mult a x) = mult a (Q _ x) := by
    apply PiLp.ext
    intro I
    rw [Q_apply,mult_at,mult_at,Q_apply,mul_left_comm]
  rw [he,hx]
  exact (mult a).map_smul_of_tower _ _

theorem mult_herm (a : Occupation n → ℝ) (x y : Space n) :
    inner ℝ (mult (fun I ↦ ↑(a I)) x) y = inner ℝ x (mult (fun I ↦ ↑(a I)) y) := by
  rw [real_inner,real_inner,PiLp.inner_apply,PiLp.inner_apply]
  apply congrArg Complex.re
  refine sum_congr rfl fun I _ ↦ ?_
  rw [mult_at,mult_at,RCLike.inner_apply,RCLike.inner_apply,map_mul,Complex.conj_ofReal]
  ring

def dilate (n : ℕ) (t : ℂ) := mult (fun I : Occupation n ↦ t ^ total I)

theorem erase_dilate (t : ℂ) (i : Fin n) (x : Space n) :
    erase i (dilate n t x) = t^i.val • dilate n t (erase i x) := by
  apply PiLp.ext
  intro I
  simp only [dilate,PiLp.smul_apply,mult_at,smul_eq_mul,erase_apply]
  by_cases h : i ∈ I
  · simp [h]
  rw [if_neg h,if_neg h,total_insert h,pow_add]
  ring

end Laughlin.Occupied.Polar
