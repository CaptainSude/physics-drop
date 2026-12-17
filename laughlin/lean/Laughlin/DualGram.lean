import Laughlin.DualField

/-! # The orthogonal projection for arbitrary orthogonal test rows -/
noncomputable section
namespace Laughlin.Occupied.Polar
open Finset Real
open Jets hiding sq
open scoped ComplexConjugate InnerProductSpace
variable {n q k m : ℕ} {i j : Fin n} {I : Occupation n}
open Chart Transport
variable {x y : Space n} {w : Space (q+1)} {r L : ℕ}
open MeasureTheory
variable {a t s : ℝ} {l : ℕ}
open Cut Transport.Orbital
variable {A : Fin m → Pair} {P : Columns (q+1)}
  {U : Fin m → Fin (q+1) → ℂ} {D : Fin m → ℝ}

structure Rows (A : Fin m → Pair) (U : Fin m → Fin (q+1) → ℂ) (D : Fin m → ℝ) : Prop where
  outside : ∀ i, Excluded A (U i)
  positive : ∀ i, 0 < D i
  gram : ∀ i j, dot (U i) (U j) = if i = j then (D i:ℂ) else (0:ℂ)

namespace Rows
variable (C : Rows A U D)
include C

theorem independent : Function.Injective (combine U) := by
  intro u v e
  funext i
  have h := congrArg (dot (U i)) e
  change dot _ (∑ j, u j • U j) = dot _ (∑ j, v j • U j) at h
  have hi : (D i:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (C.positive i).ne'
  simpa [dot_right,C.gram,hi] using h

def component (U : Fin m → Fin (q+1) → ℂ) (D : Fin m → ℝ) (v : OneBody (q+1)) :=
  ∑ j, (probeAt v (U j) / (D j:ℂ)) • Cut.flip (U j)

theorem entry (i j : Fin m) :
    inner ℂ (Cut.flip (U i)) (Cut.flip (U j)) = if j = i then (D j:ℂ) else (0:ℂ) := by
  rw [inner_probe,← C.gram]
  exact sum_congr rfl fun _ _ ↦ mul_comm _ _

theorem reads (v : OneBody (q+1)) (i : Fin m) :
    probeAt (component U D v) (U i) = probeAt v (U i) := by
  have hi : (D i:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (C.positive i).ne'
  rw [← inner_probe,component, _root_.inner_sum,sum_eq_single_of_mem i (mem_univ _),
    inner_smul_right,C.entry,if_pos rfl,div_mul_cancel₀ _ hi]
  exact fun j _ hj ↦ by rw [inner_smul_right,C.entry,if_neg hj,mul_zero]

theorem projected (hm : m ≤ q) (ha : Adapted A P) (v : OneBody (q+1)) :
    v - (polynomials A q).starProjection v = component U D v := by
  suffices h : (polynomials A q).starProjection v = v - component U D v by rw [h,sub_sub_cancel]
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
  · intro u hu
    obtain ⟨x,rfl⟩ := fill hm ha C.outside C.independent hu
    rw [probe_sum]
    refine sum_eq_zero fun i _ ↦ ?_
    rw [← inner_probe,inner_sub_right,inner_probe,inner_probe,C.reads,sub_self,mul_zero]
  intro y hy
  rw [sub_sub_cancel,component,sum_inner]
  refine sum_eq_zero fun i _ ↦ ?_
  rw [inner_smul_left,inner_probe,hy _ (C.outside i),mul_zero]

end Rows
end Laughlin.Occupied.Polar
