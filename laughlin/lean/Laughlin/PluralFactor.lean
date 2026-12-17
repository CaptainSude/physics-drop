import Laughlin.CutGaps
import Laughlin.BallSphere

/-! # Reading homogeneous divisibility on the affine chart -/
noncomputable section
namespace Laughlin.Occupied.Cut
open Finset Real
open Jets hiding sq
open scoped ComplexConjugate InnerProductSpace
variable {n q k m : ℕ} {i j : Fin n} {I : Occupation n}
open Transport.Orbital
variable {r s : Pair} {u v : Fin (q+1) → ℂ} {A : Fin m → Pair}
open Chart Polynomial
variable {p : Config m} {P : ℂ[X]}

def site (z : ℂ) := Turn.pair 1 z

def sites (p : Config m) (i) := site (p i)

theorem affine_product (p : Config m) (z : ℂ) :
    factors (sites p) (site z) = (holes p).eval z := by
  simp [factors,cross,site,sites,Turn.pair,holes,eval_prod]

theorem chart_form (h : P.natDegree ≤ q) (z : ℂ) :
    form (vector q 1 P) (site z) = P.eval z := by
  rw [scaled h _ (by simp [site,Turn.pair])]
  simp [coord,site,Turn.pair]

def poly (u : Fin (q+1) → ℂ) : ℂ[X] :=
  ∑ i, C (conj (u i) * (scale i:ℂ)) * X^i.val

theorem poly_eval (u : Fin (q+1) → ℂ) (z : ℂ) :
    (poly u).eval z = form u (site z) := by
  simp only [poly,eval_finset_sum,eval_mul,eval_C,eval_pow,eval_X,form,dot,curve_value,
    mono,site,Turn.pair,Bool.false_eq_true,↓reduceIte,one_pow,mul_one,mul_assoc]

theorem divisible (h : Allowed (sites p) u) (he : ∀ z, P.eval z = form u (site z)) :
    holes p ∣ P := by
  obtain ⟨w,hw⟩ := h
  refine ⟨poly w,Polynomial.funext fun z ↦ ?_⟩
  rw [he,hw,affine_product,eval_mul,poly_eval]

theorem site_eq (hr : r false ≠ 0) : r false • site (r true / r false) = r := by
  funext b
  cases b <;> simp [site,Turn.pair,mul_div_cancel₀ _ hr]

theorem factors_scale (A : Fin m → Pair) (z) (r : Pair) :
    factors A ((z:ℂ) • r) = z^m * factors A r := by
  have he (i) : cross (A i) (z • r) = z * cross (A i) r := by
    simp only [cross,Pi.smul_apply,smul_eq_mul]
    ring
  simp_rw [factors,he,prod_mul_distrib,prod_const,card_fin]

end Laughlin.Occupied.Cut
