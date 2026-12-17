import Laughlin.WindingPeriod

/-! # The ordered product of pair differences is a closed scalar path -/
noncomputable section
namespace Laughlin.Braid
open Chart Filter MeasureTheory Finset Real
open scoped Topology ComplexConjugate
variable {m n N : ℕ} {z w : ℝ → Config m} {t r : ℝ}
namespace Discriminant

def edge (x : Config m) (i j : Fin m) := if i = j then 1 else x i - x j
def value (x : Config m) := ∏ i, ∏ j, edge x i j
def rate (z : ℝ → Config m) (t : ℝ) (i j : Fin m) :=
  (speed z t i - speed z t j)/(z t i - z t j)
def score (z : ℝ → Config m) (t : ℝ) := ∑ i, ∑ j, rate z t i j

theorem permute (x : Config m) (e : Equiv.Perm (Fin m)) : value (x ∘ e) = value x := by
  have he (i j) : edge (x ∘ e) i j = edge x (e i) (e j) := by simp [edge]
  simp only [value,he]
  simp_rw [Equiv.prod_comp e (edge x _)]
  exact Equiv.prod_comp e (fun i ↦ ∏ j, edge x i j)

theorem imaginary (z : ℝ → Config m) (t : ℝ) : (score z t).im = 2*turn z t := by
  simp only [turn,winding_symmetric,score,Complex.im_sum,rate]

variable (P : Loop z)
include P

theorem nonzero (t : ℝ) : value (z t) ≠ 0 := by
  refine prod_ne_zero_iff.mpr fun i _ ↦ prod_ne_zero_iff.mpr fun j _ ↦ ?_
  rw [edge]
  split
  · exact one_ne_zero
  exact sub_ne_zero.mpr (fun h ↦ ‹i ≠ j› (P.distinct _ h))

theorem smooth : Continuous (score z) := by
  unfold score
  apply continuous_finset_sum
  intro i _
  apply continuous_finset_sum
  intro j _
  by_cases h : i = j
  · subst j; simp [rate]; exact continuous_const
  exact ((P.vector i).sub (P.vector j)).div ((P.point i).sub (P.point j))
    (fun t ↦ sub_ne_zero.mpr (fun he ↦ h (P.distinct t he)))

theorem differential (t : ℝ) :
    HasDerivAt (fun s ↦ value (z s)) (score z t * value (z t)) t := by
  refine derivative (f := fun i s ↦ ∏ j, edge (z s) i j)
    (g := fun i ↦ ∑ j, rate z t i j) univ fun i ↦ ?_
  refine derivative (f := fun j s ↦ edge (z s) i j) (g := rate z t i) univ fun j ↦ ?_
  by_cases h : i = j
  · subst j; simp [edge,rate]; exact hasDerivAt_const _ _
  simp only [edge,if_neg h,rate,div_mul_cancel₀ _
    (sub_ne_zero.mpr (fun he ↦ h (P.distinct t he)))]
  exact (P.velocity t i).sub (P.velocity t j)

end Discriminant
end Laughlin.Braid
