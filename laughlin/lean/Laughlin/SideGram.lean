import Laughlin.SideMass
import Laughlin.TurnPole

/-! # Both orbital families give the same scalar resolution -/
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
def spin (q : ℕ) (r : Bool) (x : X) :=
  pack (Transport.Orbital.mode q (ray B o x) r)

theorem spin_norm (hq : 2 ≤ q) (r : Bool) (x) :
    Occupied.dot (spin B o q r x) (spin B o q r x) = 1 := by
  unfold spin
  rw [pairing (fixed ..)]
  cases r
  · rw [Transport.Orbital.mode,if_neg (by decide),ground_read,Turn.ray_unit,one_pow]
  obtain ⟨k,rfl⟩ : ∃ k, q = k+2 := ⟨q-2,(Nat.sub_add_cancel hq).symm⟩
  rw [Transport.Orbital.mode,if_pos rfl,exact_read,← same,Turn.ray_unit,
    B.area.self,zero_pow (by decide),mul_zero,sub_zero,Complex.ofReal_one,one_pow,one_mul]

theorem excite (p : Fin (q+1)) (x) :
    spin B o q true x p = ((scale p:ℂ) * (↑(√q):ℂ)⁻¹) * side B o q p.val x :=
  mode B o p x

theorem side_diag (p l : Fin (q+1)) (x) :
    conj (spin B o q true x p) * spin B o q true x l =
    (scale l:ℂ) * (scale p:ℂ) * ((↑(√q):ℂ)⁻¹)^2 *
      (side B o q l.val x * conj (side B o q p.val x)) := by
  rw [excite,excite,map_mul,map_mul,map_inv₀,Complex.conj_ofReal,Complex.conj_ofReal]
  ring

variable [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
omit [IsProbabilityMeasure ν] in
theorem spin_int (r : Bool) (p l : Fin (q+1)) :
    Integrable (fun x ↦ conj (spin B o q r x p) * spin B o q r x l) μ := by
  cases r
  · simp only [spin,Transport.Orbital.mode,Bool.false_eq_true,↓reduceIte,coordinate]
    exact ψ_finite ..
  simp_rw [side_diag]
  exact (side_int B o (Nat.le_of_lt_succ l.isLt) (Nat.le_of_lt_succ p.isLt)).const_mul _

theorem spin_orth (hq : 2 ≤ q) (r : Bool) (p l : Fin (q+1)) :
    (∫ x, conj (spin B o q r x p) * spin B o q r x l ∂μ) =
      if p = l then (↑(((q:ℝ)+1)⁻¹):ℂ) else 0 := by
  cases r
  · simp only [spin,Transport.Orbital.mode,Bool.false_eq_true,↓reduceIte,coordinate]
    exact ψ_orth ..
  simp_rw [side_diag]
  rw [integral_const_mul]
  have hp := Nat.le_of_lt_succ p.isLt
  rcases eq_or_ne p l with rfl|h
  · have he : (↑(√q):ℂ)^2 = q := by exact_mod_cast sq_sqrt (Nat.cast_nonneg q)
    have hn : (q:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [if_pos rfl,side_mean B o hp,← sq,scale_sq,inv_pow,he,
      Complex.ofReal_inv,Complex.ofReal_add,Complex.ofReal_one,Complex.ofReal_natCast,
      ← mass B o hp]
    field_simp
  rw [if_neg h,side_off B o (Nat.le_of_lt_succ l.isLt) hp
    (fun e ↦ h (Fin.ext e.symm)),mul_zero]

end Laughlin.Occupied.Cut
