import Laughlin.TensorDiagonal

/-! # Exact overlaps of symmetric tensors with one excitation -/
noncomputable section
namespace Laughlin.Transport.Orbital
open MeasureTheory Sphere Finset Real
open scoped ComplexConjugate Topology
variable {k q : ℕ} {z w : ℂ}
  {X Θ : Type*} [MeasurableSpace X] [MeasurableSpace Θ] {μ : Measure X}
  {d : X → X → ℝ} {ν : Measure Θ} {R : Angle ν} {B : Axes μ d R} {a x y : X}

theorem right (x : Block q) (y : Pair) :
    read x (excited q y) =
    (↑(√q):ℂ)⁻¹ * ∑ j : Fin q, read x (word (slot y j)) := by
  unfold read excited
  simp_rw [mul_left_comm (conj (x _)) ((↑(√q):ℂ)⁻¹),mul_sum _ _ (conj (x _))]
  rw [← mul_sum,sum_comm]

theorem left (x : Pair) (y : Block q) :
    read (excited q x) y =
    (↑(√q):ℂ)⁻¹ * ∑ j : Fin q, read (word (slot x j)) y := by
  rw [hermitian,right,map_mul,map_inv₀,Complex.conj_ofReal,map_sum]
  exact congrArg (_ * ·) (sum_congr rfl fun _ _ ↦ (hermitian ..).symm)

theorem root_square (q : ℕ) : (↑(√q):ℂ)^2 = q := by
  rw [← Complex.ofReal_pow,sq_sqrt (Nat.cast_nonneg _),Complex.ofReal_natCast]

theorem mixed (hq : 0 < q) (x y : Pair) :
    read (ground q x) (excited q y) =
      (↑(√q):ℂ) * (inner x (mate y) * inner x y^(q-1)) := by
  rw [right,sum_congr rfl (fun j _ ↦ ground_slot x y j),sum_const,card_univ,
    Fintype.card_fin,nsmul_eq_mul,← mul_assoc,← root_square]
  have hh : (↑(√q):ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  rw [sq,inv_mul_cancel_left₀ hh]

theorem both (hq : 0 < q) (x y : Pair) :
    read (excited q x) (excited q y) =
      conj (inner x y) * inner x y^(q-1) +
      ↑(q-1:ℕ) * (inner (mate x) y * (inner x (mate y) * inner x y^(q-2))) := by
  rw [left]
  simp_rw [right,inner_sum]
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,← mul_assoc,← mul_assoc,
    ← root_square]
  have hh : (↑(√q):ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  rw [sq,inv_mul_cancel_left₀ hh,mul_inv_cancel₀ hh,one_mul]

end Laughlin.Transport.Orbital
