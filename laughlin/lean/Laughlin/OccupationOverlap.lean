import Laughlin.SymmetricRepresentation

/-! # Scalar orthogonality with the actual normalized coherent columns -/
noncomputable section
namespace Laughlin.Occupied
open Finset
open scoped ComplexConjugate InnerProductSpace
variable {n q k m : ℕ} {i j : Fin n}
open Transport.Orbital Real
variable {σ τ : Spin.Bits q} {p : Fin (q+1)} {r s : Pair}
  {z w : Block q} {a b : Fin (q+1) → ℂ}
open MeasureTheory Sphere
variable {X : Type*} {Θ : Type} [MeasurableSpace X] [MeasurableSpace Θ]
  {μ : Measure X} {ν : Measure Θ} {d : X → X → ℝ} {R : Angle ν} {B : Axes μ d R}
  {o x y : X}
variable (B : Axes μ d R) (o : X) (k : ℕ)
variable [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

def ψ (q : ℕ) (p : Fin (q+1)) (x : X) := (scale p:ℂ) * Split.field B o q p.val x

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] in
theorem coordinate (p : Fin (q+1)) (x : X) :
    pack (ground q (ray B o x)) p = ψ B o q p x := by rw [top]; rfl

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] in
theorem ψ_product (i j : Fin (q+1)) (x : X) :
    conj (ψ B o q i x) * ψ B o q j x =
      ((scale i:ℂ)*scale j) * (Split.field B o q j.val x * conj (Split.field B o q i.val x)) := by
  rw [ψ,ψ,map_mul,Complex.conj_ofReal]
  ring

omit [IsProbabilityMeasure ν] in
theorem ψ_finite (i j : Fin (q+1)) :
    Integrable (fun x ↦ conj (ψ B o q i x) * ψ B o q j x) μ := by
  simp_rw [ψ_product]
  exact (Split.finite_field B o q _ _).const_mul _

theorem ψ_orth (i j : Fin (q+1)) :
    (∫ x, conj (ψ B o q i x) * ψ B o q j x ∂μ) =
      if i = j then (↑(((q:ℝ)+1)⁻¹):ℂ) else 0 := by
  simp_rw [ψ_product]
  rw [integral_const_mul]
  by_cases hij : i = j
  · subst j
    have hi := Nat.le_of_lt_succ i.isLt
    have hn : (q.choose i.val:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hi).ne'
    rw [if_pos rfl,Split.diagonal_field B o hi,← sq,scale_sq,Rim.sphere,
      Complex.ofReal_mul,Complex.ofReal_inv,Complex.ofReal_inv,Complex.ofReal_natCast,mul_left_comm,
      mul_inv_cancel₀ hn,mul_one]
  rw [if_neg hij,Split.off_field B o (Nat.le_of_lt_succ j.isLt)
    (Nat.le_of_lt_succ i.isLt) (fun e ↦ hij (Fin.ext e.symm)),mul_zero]

end Laughlin.Occupied
