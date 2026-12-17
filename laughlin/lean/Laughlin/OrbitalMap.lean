import Laughlin.FockBasis
import Laughlin.OrderedAxes

/-! # Polynomial realizations of the two embeddings -/

noncomputable section
open Finset Polynomial Real
namespace Laughlin.Jets.Axis

variable {r q : ℕ} {S : ℝ} {P Q : ℂ[X]}

def small (r : ℕ) : (Fin (r+1) → ℂ) →ₗ[ℂ] ℂ[X] :=
  mix (fun i ↦ X^i.val) id

theorem small_apply (r : ℕ) (u : Fin (r+1) → ℂ) :
    small r u = ∑ i, C (u i) * X^i.val := rfl

theorem small_degree (u : Fin (r+1) → ℂ) : (small r u).natDegree ≤ r := by
  rw [small_apply]
  apply natDegree_sum_le_of_forall_le
  intro i _
  apply (natDegree_C_mul_le _ _).trans
  rw [natDegree_X_pow]
  exact Nat.le_of_lt_succ i.isLt

theorem small_injective (r) : Function.Injective (small r) := by
  have h (u : Fin (r+1) → ℂ) (j : Fin (r+1)) : (small r u).coeff j = u j := by
    simp [small_apply,finset_sum_coeff,Fin.val_inj]
  intro x y he
  funext j
  rw [← h x j,he,h]

def encode (q : ℕ) (S : ℝ) : ℂ[X] →ₗ[ℂ] EuclideanSpace ℂ (Fin (q+1)) where
  toFun P := WithLp.toLp 2 fun i ↦ orbital q S P i
  map_add' P Q := by
    ext i
    simp [orbital,mul_add]
  map_smul' z P := by
    ext i
    simp [orbital,Polynomial.smul_eq_C_mul]
    ring

theorem encode_apply (q : ℕ) (S : ℝ) (P : ℂ[X]) (i : Fin (q+1)) :
    encode q S P i = orbital q S P i := rfl

theorem encode_norm (q) (hS : 0 ≤ S) (P : ℂ[X]) :
    ‖encode q S P‖^2 = sq q S P := by
  rw [EuclideanSpace.norm_sq_eq,sq,← Fin.sum_univ_eq_sum_range]
  exact sum_congr rfl fun i _ ↦ orbital_sq hS _ (Nat.le_of_lt_succ i.isLt)

theorem encode_unique (hS : 0 < S) (hp : P.natDegree ≤ q) (hq : Q.natDegree ≤ q)
    (h : encode q S P = encode q S Q) : P = Q := by
  ext j
  by_cases hj : j ≤ q
  · have h' : orbital q S P j = orbital q S Q j :=
      congrArg (fun z : EuclideanSpace ℂ (Fin (q+1)) ↦ z ⟨j,by omega⟩) h
    have hu := orbital_eq hp S j
    rw [h',orbital_eq hq] at hu
    have hn : (√S : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (sqrt_pos.mpr hS).ne'
    exact mul_left_cancel₀ (pow_ne_zero _ hn) hu.symm
  rw [coeff_eq_zero_of_natDegree_lt (show P.natDegree < j by omega),
    coeff_eq_zero_of_natDegree_lt (show Q.natDegree < j by omega)]

/-- Multiplication by a common product of linear factors followed by
two additional prescribed zeros. -/
def residual (P : ℂ[X]) (r : ℕ) := (LinearMap.mulLeft ℂ P).comp (small r)
def embed (P : ℂ[X]) (a : ℂ) (q r : ℕ) (S : ℝ) :=
  (encode q S).comp ((LinearMap.mulLeft ℂ (quad a)).comp (residual P r))

theorem embed_apply (P a q r S u) :
    embed P a q r S u = encode q S (quad a * (P * small r u)) := rfl

theorem embed_degree (hp : P.natDegree + r + 2 ≤ q) (a : ℂ) (u : Fin (r+1) → ℂ) :
    (quad a * (P * small r u)).natDegree ≤ q := by
  apply natDegree_mul_le.trans
  rw [quad_degree]
  have hi := natDegree_mul_le (p := P) (q := small r u)
  have hd := small_degree u
  omega

theorem embed_injective (hS : 0 < S) (hp : P.natDegree + r + 2 ≤ q) (h : P ≠ 0)
    (a : ℂ) : Function.Injective (embed P a q r S) := by
  have ha : quad a ≠ 0 := fun he ↦ by have := quad_degree a; simp [he] at this
  intro x y he
  exact small_injective r (mul_left_cancel₀ h (mul_left_cancel₀ ha
    (encode_unique hS (embed_degree hp a x) (embed_degree hp a y) he)))

end Laughlin.Jets.Axis
