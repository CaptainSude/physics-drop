import Laughlin.CutSlots

/-! # Coherent test of a weighted rectangular column -/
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
variable (h : n ≤ q+1) (P : Columns (q+1)) (a : Rows q n)

def Measured := ∀ i j x,
  Occupied.dot (P.U (Fin.castLE h i)) (spin B o q false x) *
      Occupied.dot (P.U (Fin.castLE h j)) (spin B o q true x) -
  Occupied.dot (P.U (Fin.castLE h j)) (spin B o q false x) *
      Occupied.dot (P.U (Fin.castLE h i)) (spin B o q true x) =
    ∑ l, ψ B o (2*q-2) l x * a i j l

variable {B o h P a}

theorem coordinates (H : Measured B o h P a) (s : Fin n → ℝ) (w : Space n) (x : X) :
    Jets.pair (c B o h P) s w x = ∑ l, ψ B o (2*q-2) l x • D a s w l := by
  change lower (slot B o h P s true x) (lower (slot B o h P s false x) w) = _
  rw [wedge_sum]
  simp_rw [at_row,smul_sum,smul_smul]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun e _ ↦ ?_
  rw [← sum_smul]
  simp only [slot]
  congr 1
  calc
    _ = (∑ l, ψ B o (2*q-2) l x * a e.1 e.2 l) * s e.1 * s e.2 := by
      rw [← H]
      ring
    _ = _ := by simp only [sum_mul,mul_assoc]

theorem difference (H : Measured B o h P a) (s t : Fin n → ℝ) (w : Space n) (x : X) :
    Jets.pair (c B o h P) s w x - Jets.pair (c B o h P) t w x =
      ∑ l, ψ B o (2*q-2) l x • (D a s w - D a t w) l := by
  rw [coordinates H,coordinates H,← sum_sub_distrib]
  exact sum_congr rfl fun l _ ↦ by rw [PiLp.sub_apply,smul_sub]

end Laughlin.Occupied.Cut
