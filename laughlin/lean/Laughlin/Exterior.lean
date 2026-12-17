import Laughlin.Tilt
import Mathlib.Analysis.Complex.Basic

/-!
# Pair removal on exterior powers

In orthonormal occupation bases, a pair annihilator removes i and j.
Its matrix element contains the fermionic sign, immaterial here.
The exterior map associated to t multiplies a coefficient by the product
over all occupied orbitals. We prove the intertwining identity, including
the case where some of the factors vanish.
-/
noncomputable section
namespace Laughlin.Jets

open Finset
abbrev Occupation (n : ℕ) := Finset (Fin n)

variable {n r : ℕ} {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

def extWeight (t : Fin n → ℝ) (I : Occupation n) := ∏ i ∈ I, t i

def scaleOcc (t : Fin n → ℝ) : (Occupation n → ℂ) →ₗ[ℝ] (Occupation n → ℂ) :=
  LinearMap.mulLeft ℝ (fun I ↦ (extWeight t I : ℂ))

theorem scaleOcc_apply (t : Fin n → ℝ) (x I) : scaleOcc t x I = extWeight t I * x I := rfl

def remove (h : Occupation n → Fin r → Fin n → Fin n → ℂ)
    (t : Fin n → ℝ) (x : Occupation n → ℂ) (I : Occupation n) (l : Fin r) :=
  ∑ i ∈ univ \ I, ∑ j ∈ univ \ insert i I,
    h I l i j * (t i : ℂ) * (t j : ℂ) * x (insert j (insert i I))

theorem intertwine (h : Occupation n → Fin r → Fin n → Fin n → ℂ)
    (t : Fin n → ℝ) (x I l) :
    remove h 1 (scaleOcc t x) I l = (extWeight t I : ℂ) * remove h t x I l := by
  unfold remove
  rw [mul_sum]
  apply sum_congr rfl
  intro i hi
  rw [mul_sum]
  apply sum_congr rfl
  intro j hj
  rw [scaleOcc_apply,extWeight,prod_insert (mem_sdiff.mp hj).2,prod_insert (mem_sdiff.mp hi).2]
  simp only [extWeight,Pi.one_apply,Complex.ofReal_one,Complex.ofReal_mul]
  ring

def rowEnergy (z : Occupation n → Fin r → ℂ) (I) := ∑ l, ‖z I l‖^2
theorem row_nn (z : Occupation n → Fin r → ℂ) (I) : 0 ≤ rowEnergy z I :=
  sum_nonneg fun _ _ ↦ sq_nonneg _

theorem intertwine_row (h : Occupation n → Fin r → Fin n → Fin n → ℂ)
    (t : Fin n → ℝ) (x I) :
    rowEnergy (remove h 1 (scaleOcc t x)) I =
      extWeight t I ^ 2 * rowEnergy (remove h t x) I := by
  unfold rowEnergy
  rw [mul_sum]
  apply sum_congr rfl
  intro l _
  rw [intertwine,norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs]

/-- The ordinary two-body matrix formula in orthonormal input and output
coordinates, with the coefficient h including any sign and normalization. -/
structure Occupations (n : ℕ) (D : (Fin n → ℝ) → E →ₗ[ℝ] Y) where
  r : ℕ
  basis : E ≃ₗ[ℝ] (Occupation n → ℂ)
  norm : ∀ x, ‖x‖^2 = ∑ I, ‖basis x I‖^2
  h : Occupation n → Fin r → Fin n → Fin n → ℂ
  coeff : Y → Occupation n → Fin r → ℂ
  faithful : Function.Injective coeff
  parseval : ∀ y, ‖y‖^2 = ∑ I, rowEnergy (coeff y) I
  matrix : ∀ t x, coeff (D t x) = remove h t (basis x)

namespace Occupations
variable {D : (Fin n → ℝ) → E →ₗ[ℝ] Y} (P : Occupations n D)
  {M : ℝ} {t : Fin n → ℝ}

theorem energy (s x) : ‖D s x‖^2 = ∑ I, rowEnergy (remove P.h s (P.basis x)) I := by
  rw [P.parseval,P.matrix]

def gamma (t : Fin n → ℝ) : E →ₗ[ℝ] E :=
  P.basis.symm.toLinearMap.comp ((scaleOcc t).comp P.basis.toLinearMap)

@[simp] theorem gamma_basis (t : Fin n → ℝ) (x) :
    P.basis (P.gamma t x) = scaleOcc t (P.basis x) := P.basis.apply_symm_apply _

theorem gamma_injective (ht : ∀ i, 0 < t i) : Function.Injective (P.gamma t) := by
  intro x y h
  have hh := congrArg P.basis h
  rw [gamma_basis,gamma_basis] at hh
  apply P.basis.injective
  funext I
  have hw : 0 < extWeight t I := prod_pos fun i _ ↦ ht i
  exact mul_left_cancel₀ (by exact_mod_cast hw.ne' : (extWeight t I : ℂ) ≠ 0)
    (congrFun hh I)

theorem gamma_norm (hm : 0 ≤ M) (ht : ∀ i, 0 ≤ t i) (hb : ∀ I, extWeight t I ≤ M) (x) :
    ‖P.gamma t x‖ ≤ M*‖x‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hm (norm_nonneg _))).mp
  rw [mul_pow,P.norm,P.norm x,gamma_basis,mul_sum]
  apply sum_le_sum
  intro I _
  rw [scaleOcc_apply,norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs]
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (prod_nonneg (fun i _ ↦ ht i)) (hb I) _) (sq_nonneg _)

theorem gamma_energy (t : Fin n → ℝ) (x) :
    ‖D 1 (P.gamma t x)‖^2 = ∑ I, extWeight t I ^ 2 * rowEnergy (remove P.h t (P.basis x)) I := by
  rw [P.energy,gamma_basis]
  exact sum_congr rfl fun _ _ ↦ intertwine_row .. 

theorem gamma_lower (hm : 0 ≤ M) (hb : ∀ I, 1 ≤ M * extWeight t I) (x) :
    ‖D t x‖ ≤ M * ‖D 1 (P.gamma t x)‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hm (norm_nonneg _))).mp
  rw [mul_pow,P.gamma_energy,P.energy t,mul_sum]
  apply sum_le_sum
  intro I _
  rw [← mul_assoc,← mul_pow]
  exact le_mul_of_one_le_left (row_nn ..) (one_le_pow₀ (hb I))

theorem gamma_zero (t : Fin n → ℝ) (x) (hx : D t x = 0) : D 1 (P.gamma t x) = 0 := by
  have hh := P.matrix t x
  rw [hx,← map_zero (D 1),P.matrix,map_zero] at hh
  apply P.faithful
  rw [P.matrix,gamma_basis,← map_zero (D 1),P.matrix,map_zero]
  funext I l
  rw [intertwine,← hh]
  simp [remove]

end Occupations
end Laughlin.Jets

