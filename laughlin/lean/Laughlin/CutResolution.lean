import Laughlin.CutPair

/-! # Coherent resolution for rectangular weighted rows -/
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
variable [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

omit [IsProbabilityMeasure ν] in
theorem finite {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G]
    (w : Fin (q+1) → G) :
    Integrable (fun x ↦ ‖∑ i, ψ B o q i x • w i‖^2) μ := by
  apply norm_int
  simp_rw [gram]
  exact integrable_finset_sum univ fun i _ ↦ integrable_finset_sum univ fun j _ ↦
    (ψ_finite B o i j).mul_const _

variable {B o h P a}

def coherent (hq : 2 ≤ q) (H : Measured B o h P a) : Coherent μ q (D a) where
  flux := by omega
  p := weight B o h P
  nn _ _ _ := sq_nonneg _
  bessel := bessel B o h P hq
  int _ _ := integrable ..
  schur r i := mean B o hq r ((P.axes _ _).trans (if_pos rfl))
  c := c B o h P
  zero := empty B o h P
  car := lip B o h P
  regular s t w := by
    simp_rw [difference H]
    exact finite B o fun i ↦ (D a s w - D a t w) i
  resolution s t w := by
    simp_rw [difference H]
    rw [parseval,PiLp.norm_sq_eq_of_L2]
    have he : (↑(2*q-2:ℕ):ℝ)+1 = 2*(q:ℝ)-1 := by
      rw [Nat.cast_sub (by omega)]
      push_cast
      ring
    have ht : (2:ℝ) ≤ q := by exact_mod_cast hq
    rw [he,mul_inv_cancel_left₀ (by linarith)]

end Laughlin.Occupied.Cut
