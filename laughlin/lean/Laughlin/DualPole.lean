import Laughlin.DualField
import Laughlin.LabOperator

/-! # Identifying the first two local orbitals at the pole -/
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
  (B : Axes μ d R) (o : X) {s : ℝ} {c z : ℂ}


theorem excited_mode (hq : 1 ≤ q) :
    pack (excited q (Orbital.ray B o o)) = unit (⟨1,by omega⟩ : Fin (q+1)) := by
  funext j
  rw [Cut.mode]
  by_cases h : j.val = 1
  · have hc : (↑(√q):ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
    simp [scale,h,unit,Fin.ext_iff,Cut.side,Cut.a,B.center_h,hc]
  rw [unit,if_neg (fun he ↦ h (congrArg Fin.val he.symm))]
  by_cases hz : j.val = 0
  · simp [Cut.side,Cut.a,hz,B.center_h]
  simp [Cut.side,Cut.a,B.center_h,zero_pow (by omega : j.val - 1 ≠ 0)]

theorem ground_mode (q : ℕ) :
    pack (ground q (Orbital.ray B o o)) = unit (0 : Fin (q+1)) := by
  funext j
  rw [coordinate,unit]
  by_cases h : j = 0
  · subst j; rw [at_zero,if_pos rfl]
  rw [off_zero _ _ j h,if_neg (Ne.symm h)]

theorem on_pole (b : Bool) (hq : 1 ≤ q) :
    operator B o q (atPoint b true o) = letter q b 1 1 := by
  let i : Fin (q+1) := ⟨1,Nat.lt_succ_of_le hq⟩
  rw [show letter q b 1 1 = _ from letter_at b i 1,one_smul]
  apply ContinuousLinearMap.ext
  intro x
  simp only [operator,atPoint,atom,one_smul,column_apply,mode,↓reduceIte,excited_mode B o hq]
  rfl

theorem at_pole (b : Bool) (q : ℕ) :
    operator B o q (atPoint b false o) = letter q b 0 1 := by
  rw [show letter q b 0 1 = _ from letter_at b (0 : Fin (q+1)) 1,one_smul]
  apply ContinuousLinearMap.ext
  intro x
  simp only [operator,atPoint,atom,one_smul,column_apply,mode,↓reduceIte,Bool.false_eq_true,ground_mode]
  rfl

end Laughlin.Occupied.Polar
