import Laughlin.ArcLengths

/-! # Square-root speed and linear acceleration in the flux -/
noncomputable section
namespace Laughlin.Spin.Arc
open Transport Transport.Orbital Finset Real
open scoped ComplexConjugate Topology
local notation "br" => Transport.Orbital.inner
variable {q k n : ℕ} {u v w : Pair} {x y z : Block q}

variable (hu : br u u = 1) (hv : br u v = 0) {B : ℝ}
include hu hv

theorem first_size (q : ℕ) :
    lengthSq q (tangent u v q) = (q:ℝ)*size v := by
  apply Complex.ofReal_injective
  rw [← Occupied.inner_sq,first_sq hu hv,self,Complex.ofReal_mul,Complex.ofReal_natCast]

theorem second_size (q : ℕ) :
    lengthSq q (bend u v w q) = (q:ℝ)*size w +
      q*(q-1:ℝ)*(2*size v^2 + ‖br u w‖^2) := by
  apply Complex.ofReal_injective
  rw [← Occupied.inner_sq,second_sq hu hv,self w,self v,flip u w,Complex.mul_conj,
    ← Complex.sq_norm]
  push_cast
  rfl

theorem first_bound (hB : 1 ≤ B) (ha : size v ≤ B) (q : ℕ) :
    lengthSq q (tangent u v q) ≤ (B*√q)^2 := by
  rw [first_size hu hv,mul_pow,sq_sqrt (Nat.cast_nonneg _),mul_comm]
  exact mul_le_mul_of_nonneg_right (ha.trans (by nlinarith only [hB])) (Nat.cast_nonneg _)

theorem second_bound (hB : 1 ≤ B) (ha : size v ≤ B) (hb : size w ≤ B)
    (hc : ‖br u w‖ ≤ B) (q : ℕ) : lengthSq q (bend u v w q) ≤ (2*B*q)^2 := by
  rw [second_size hu hv]
  have h₁ : 2*size v^2+‖br u w‖^2 ≤ 3*B^2 := by
    linarith only [pow_le_pow_left₀ (size_nn v) ha 2,pow_le_pow_left₀ (norm_nonneg _) hc 2]
  have h₂ : (q:ℝ) ≤ (q:ℝ)^2 := by
    cases q with
    | zero => simp
    | succ q => push_cast; nlinarith only [Nat.cast_nonneg (α := ℝ) q,sq_nonneg (q:ℝ)]
  have h₃ := mul_le_mul h₂ (hb.trans (by nlinarith only [hB] : B ≤ B^2))
    (size_nn w) (sq_nonneg _)
  have h₄ := mul_le_mul (by linarith only [Nat.cast_nonneg (α := ℝ) q] :
    (q:ℝ)*(q-1) ≤ (q:ℝ)^2) h₁ (by positivity) (sq_nonneg _)
  exact (add_le_add h₃ h₄).trans_eq (by ring)

end Laughlin.Spin.Arc
