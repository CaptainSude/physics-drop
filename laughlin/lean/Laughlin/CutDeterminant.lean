import Laughlin.CutNormalize

/-! # The resulting coefficients are precisely the two-orbital determinant -/
noncomputable section
namespace Laughlin.Occupied.Cut
open Finset Real
open Jets hiding sq
open scoped ComplexConjugate InnerProductSpace
variable {n q k m : ℕ} {i j : Fin n} {I : Occupation n}
open Transport.Orbital Sphere MeasureTheory
variable {X : Type*} {Θ : Type} [MeasurableSpace X] [MeasurableSpace Θ]
  {μ : Measure X} {ν : Measure Θ} {d : X → X → ℝ} {R : Angle ν} {B : Axes μ d R}
  {o x y : X}
variable (B : Axes μ d R) (o : X)
variable (u v : ℕ → ℂ)

theorem wedge (i j : Fin (q+1)) (x) :
    spin B o q false x i * spin B o q true x j -
      spin B o q false x j * spin B o q true x i =
    (scale i:ℂ) * scale j * (↑(√q):ℂ)⁻¹ * Split.field B o (2*q-2) (i.val+j.val-1) x *
      ((j.val:ℂ)-i.val) := by
  have he {b l : Fin (q+1)} (h : b < l) :
      spin B o q false x b * spin B o q true x l -
        spin B o q false x l * spin B o q true x b =
      (scale b:ℂ) * scale l * (↑(√q):ℂ)⁻¹ * Split.field B o (2*q-2) (b.val+l.val-1) x *
        ((l.val:ℂ)-b.val) := by
    change pack (ground _ _) _ * pack (excited _ _) _ -
      pack (ground _ _) _ * pack (excited _ _) _ = _
    rw [coefficient_identity _ h,← cg_complex h,cross_unit]
    change _ * Split.field B o (2*q-2) (b.val+l.val-1) x * _ = _
    ring
  rcases lt_trichotomy i j with h|h|h
  · exact he h
  · subst j; simp
  rw [← neg_sub,he h,Nat.add_comm j.val]
  ring

def dual (q : ℕ) (u : ℕ → ℂ) (i : Fin (q+1)) := conj (u i.val)

theorem det_row (hq : 1 ≤ q) (x) :
    Occupied.dot (dual q u) (spin B o q false x) *
      Occupied.dot (dual q v) (spin B o q true x) -
    Occupied.dot (dual q v) (spin B o q false x) *
      Occupied.dot (dual q u) (spin B o q true x) =
    ∑ l, ψ B o (2*q-2) l x * Axis.row q u v l.val := by
  rw [measure_row B o u v hq,mul_comm (Occupied.dot (dual q v) _)]
  simp only [Occupied.dot,dual,starRingEnd_self_apply,sum_mul]
  simp only [mul_sum,← sum_sub_distrib]
  refine sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ ?_
  unfold term
  have hw := wedge B o i j x
  unfold scale at hw
  linear_combination u i.val * v j.val * hw

end Laughlin.Occupied.Cut
