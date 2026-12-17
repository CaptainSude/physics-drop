import Laughlin.PolarMeridian

/-! # The real binomial expansion at the pole and on its meridian -/
noncomputable section
namespace Laughlin.Occupied.Polar
open Finset Real
open Jets hiding sq
open scoped ComplexConjugate InnerProductSpace
variable {n q k m : ℕ} {i j : Fin n} {I : Occupation n}
open Chart Transport
variable {x y : Space n} {w : Space (q+1)} {r L : ℕ}
open Transport.Orbital Sphere MeasureTheory
variable {X Θ : Type} [MeasurableSpace X] [MeasurableSpace Θ]
  {μ : Measure X} {ν : Measure Θ} {d : X → X → ℝ} {R : Angle ν}
  {B : Axes μ d R} {o : X} {s : ℝ} {c z : ℂ}
variable [IsProbabilityMeasure ν]

theorem meridian_field (Q : Meridian B) (o : X) (q : ℕ) (hs : s ∈ Set.Icc (0:ℝ) 1) :
    operator B o q (atPoint false false (Guest.along B o s)) =
      ∑ j ∈ range (q+1), √(Rim.bin q s j) • letter q false j 1 := by
  have he := sample q false hs 1 1
  rw [← Q _ _ hs,← value _ _ _ _ _ norm_one] at he
  rw [← show Rim.sample _ q s 1 1 = operator B o q (atPoint false false (Guest.along B o s))
    from he]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [one_pow,one_mul,← Complex.real_smul,map_smul]

omit [IsProbabilityMeasure ν] in
theorem north_field (B : Axes μ d R) (o : X) (q : ℕ) :
    operator B o q (atPoint false false o) = letter q false 0 1 := by
  rw [show letter q false 0 1 = _ from down (0 : Fin (q+1))]
  apply ContinuousLinearMap.ext
  intro w
  simp only [operator,atPoint,atom,one_smul,column_apply]
  change lower (pack (ground q (Transport.Orbital.ray B o o))) w = erase 0 w
  rw [lower_apply,sum_eq_single_of_mem 0 (mem_univ _)]
  · rw [coordinate,at_zero,one_smul]
  exact fun i _ hi ↦ by rw [coordinate,off_zero B o i hi,zero_smul]

end Laughlin.Occupied.Polar
