import Laughlin.SideProduct

/-! # Exact diagonal mass of the first excited column -/
noncomputable section
namespace Laughlin.Occupied.Cut
open Finset Real Jets
open scoped ComplexConjugate InnerProductSpace
variable {n q k m : ℕ} {i j : Fin n} {I : Occupation n}
open Transport.Orbital Sphere MeasureTheory
variable {X : Type*} {Θ : Type} [MeasurableSpace X] [MeasurableSpace Θ]
  {μ : Measure X} {ν : Measure Θ} {d : X → X → ℝ} {R : Angle ν} {B : Axes μ d R}
  {o x y : X}
variable (B : Axes μ d R) (o : X)
variable {u v : ℕ} [IsProbabilityMeasure μ]

def M (q u : ℕ) := ∫ x, diag B o q u u x ∂μ

theorem mass (hu : u ≤ q) :
    M B o q u * q.choose u = ((q:ℂ)+1)⁻¹ := by
  have hn : (q.choose u:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hu).ne'
  simp only [M,diag,Split.diagonal_field B o hu,Rim.sphere,Complex.ofReal_mul,
    Complex.ofReal_inv,Complex.ofReal_add,Complex.ofReal_natCast,Complex.ofReal_one]
  field_simp

theorem rec_mass (hu : u < q) :
    (↑(q-u:ℕ):ℂ) * M B o q (u+1) = (u+1:ℂ) * M B o q u := by
  apply mul_right_cancel₀ (show (↑(q.choose u):ℂ) ≠ 0 from
    Nat.cast_ne_zero.mpr (Nat.choose_pos hu.le).ne')
  have he := congrArg (Nat.cast : ℕ → ℂ) (Nat.choose_succ_right_eq q u)
  simp only [Nat.cast_mul,Nat.cast_add,Nat.cast_one] at he
  rw [mul_right_comm _ (M _ _ _ _) _, mul_comm _ (↑(q.choose u):ℂ),← he]
  linear_combination (u+1:ℂ) * (mass B o hu) - (u+1:ℂ) * (mass B o hu.le)

theorem side_mean (hu : u ≤ q) :
    (∫ x, side B o q u x * conj (side B o q u x) ∂μ) = q * M B o q u := by
  rw [expand_side B o hu hu]
  have ha : (u:ℂ)*u * M B o q (u-1) =
      (u:ℂ)*((↑(q-u:ℕ):ℂ)+1)*M B o q u := by
    cases u with
    | zero => simp
    | succ u =>
      have he := rec_mass B o (show u < q from hu)
      rw [show q-u = q-(u+1)+1 by omega,Nat.cast_add,Nat.cast_one] at he
      rw [Nat.add_sub_cancel,Nat.cast_succ]
      linear_combination -(u+1:ℂ)*he
  have hb : (↑(q-u:ℕ):ℂ)*(↑(q-u:ℕ):ℂ) * M B o q (u+1) =
      (↑(q-u:ℕ):ℂ)*(u+1:ℂ)*M B o q u := by
    rcases hu.eq_or_lt with rfl|ht
    · simp
    rw [mul_assoc,rec_mass B o ht,← mul_assoc]
  change _ * M B o q (u-1) + _ * M B o q (u+1) - _ * M B o q u = _
  rw [ha,hb,Nat.cast_sub hu]
  ring

end Laughlin.Occupied.Cut
