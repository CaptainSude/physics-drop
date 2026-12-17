import Laughlin.Lagrange
import Laughlin.Annulus

/-! # From interpolation to a lower bound for ordinary coherent pins -/
noncomputable section
namespace Laughlin.Jets
open Finset Polynomial Real Tracer

variable {S V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  {d : S → S → ℝ} {q m : ℕ} {ε ℓ : ℝ} {A : Fin m → S}

def interpCost (m : ℕ) := (1+turnCost m)^(m-1)

theorem interp_pos (m) : 0 < interpCost m :=
  pow_pos (add_pos one_pos (turn_pos m)) _

/-- Centering the chart at i makes the other zero factors 1 − aᵢⱼ ζ.
The reciprocal coordinate aᵢⱼ vanishes at the antipode. Hence the strict
degree restriction in the zero test. -/
structure Evaluation (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (q : ℕ) (d : S → S → ℝ) (A : Fin m → S) where
  ev : V →ₗ[ℂ] (Fin m → ℂ)
  sectionAt : Fin m → ℂ[X] → V
  norm : ∀ i P, P.natDegree ≤ q → ‖sectionAt i P‖ = size q (2*q) P
  centre : ∀ i P, P.natDegree ≤ q → ev (sectionAt i P) i = P.coeff 0
  a : Fin m → Fin m → ℂ
  reciprocal : ∀ i j, i ≠ j → ‖a i j‖ * (√(2*(q:ℝ))*d (A i) (A j)) =
    √(1 - d (A i) (A j)^2)
  vanish : ∀ i j, i ≠ j → ∀ P, P.natDegree < q → factor 1 (a i j) ∣ P →
    ev (sectionAt i P) j = 0

namespace Evaluation
variable (F : Evaluation V q d A)

def coeffs (ε : ℝ) (i j) := (ε:ℂ) * F.a i j
def lagrange (ε : ℝ) (i) := interpolate ε (F.coeffs ε i) (univ.erase i)
def v (ε : ℝ) (i) := F.sectionAt i (F.lagrange ε i)
def pin (x : V) := ∑ i, ‖F.ev x i‖^2
def projection [FiniteDimensional ℂ V] (x : V) := ‖x - (LinearMap.ker F.ev).starProjection x‖^2

theorem deg (hq : 2*m ≤ q) (ε i) : (F.lagrange ε i).natDegree < q := by
  apply lt_of_le_of_lt (degree_bound ..)
  rw [card_erase_of_mem (mem_univ i),card_fin]; have := i.isLt; omega

theorem values (hq : 2*m ≤ q) (ε i j) :
    F.ev (F.v ε i) j = if j = i then (ε:ℂ)^(m-1) else 0 := by
  unfold v
  split
  next he =>
    subst j
    rw [F.centre _ _ (F.deg hq ..).le,lagrange,at_zero,card_erase_of_mem (mem_univ i),card_fin]
  next h =>
    apply F.vanish i j (Ne.symm h) _ (F.deg hq ..)
    apply dvd_trans _ (dvd_prod_of_mem (fun l ↦ factor ε (F.coeffs ε i l)) (mem_erase.mpr ⟨h,mem_univ _⟩))
    use C (ε:ℂ)
    simp only [factor,coeffs,Complex.ofReal_one,map_one,map_mul]; ring

theorem coeff_le (hs : 1 ≤ √(2*(q:ℝ))*ℓ) (he : 0 < ε)
    (h : Apart d (ε*ℓ) A) {i j} (hij : i ≠ j) : ‖F.coeffs ε i j‖ ≤ 1 := by
  have hd := (mul_le_mul_of_nonneg_left (h i j hij) (sqrt_nonneg (2*(q:ℝ))))
  have ht : ε ≤ √(2*(q:ℝ))*d (A i) (A j) := by
    apply le_trans _ hd
    rw [mul_left_comm]
    exact le_mul_of_one_le_right he.le hs
  rw [coeffs,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos he,mul_comm]
  apply (mul_le_mul_of_nonneg_left ht (norm_nonneg _)).trans
  rw [F.reciprocal i j hij]
  exact sqrt_le_iff.mpr ⟨zero_le_one,by nlinarith [sq_nonneg (d (A i) (A j))]⟩

theorem bounded (hq : 2*m ≤ q) (hs : 1 ≤ √(2*(q:ℝ))*ℓ)
    (he : 0 < ε) (he' : ε ≤ 1) (h : Apart d (ε*ℓ) A) (i) :
    ‖F.v ε i‖ ≤ interpCost m := by
  rw [v,F.norm _ _ (F.deg hq ..).le]
  have hh := interpolate_bound hq he.le he' (a := F.coeffs ε i)
    (I := univ.erase i) (fun _ hj ↦ F.coeff_le hs he h (Ne.symm (mem_erase.mp hj).1))
  rw [card_erase_of_mem (mem_univ _),card_fin] at hh
  exact hh

def right (ε : ℝ) (x : V) := ∑ i, F.ev x i • F.v ε i

theorem right_values (hq : 2*m ≤ q) (ε x) :
    F.ev (F.right ε x) = F.ev (((ε:ℂ)^(m-1)) • x) := by
  funext j
  simp [right,map_sum,Finset.sum_apply,F.values hq,mul_comm]

theorem right_bound (hq : 2*m ≤ q) (hs : 1 ≤ √(2*(q:ℝ))*ℓ)
    (he : 0 < ε) (he' : ε ≤ 1) (h : Apart d (ε*ℓ) A) (x) :
    ‖F.right ε x‖^2 ≤ (m:ℝ) * interpCost m ^ 2 * F.pin x := by
  have h₀ : ‖F.right ε x‖ ≤ ∑ i, ‖F.ev x i‖ * interpCost m := by
    apply (norm_sum_le _ _).trans
    exact sum_le_sum fun i _ ↦ by rw [norm_smul]; gcongr; exact F.bounded hq hs he he' h i
  apply (pow_le_pow_left₀ (norm_nonneg _) h₀ 2).trans
  apply (sum_mul_sq_le_sq_mul_sq _ _ _).trans
  rw [sum_const,card_fin,nsmul_eq_mul,pin,mul_comm]

theorem inequality [FiniteDimensional ℂ V] (hq : 2*m ≤ q) (hs : 1 ≤ √(2*(q:ℝ))*ℓ)
    (he : 0 < ε) (he' : ε ≤ 1) (h : Apart d (ε*ℓ) A) (x) :
    ε^(2*(m-1))*F.projection x ≤ (m:ℝ) * interpCost m ^ 2 * F.pin x := by
  let c := (ε:ℂ)^(m-1)
  let W := LinearMap.ker F.ev
  let w := c • x - F.right ε x
  have hw : w ∈ W := LinearMap.mem_ker.mpr (by unfold w c; rw [map_sub,F.right_values hq,sub_self])
  have hm : ‖c • x - W.starProjection (c • x)‖ ≤ ‖c • x - w‖ := by
    rw [Submodule.starProjection_minimal]
    exact ciInf_le ⟨0,by rintro _ ⟨y,rfl⟩; exact norm_nonneg _⟩ (⟨w,hw⟩ : W)
  unfold w at hm
  rw [sub_sub_cancel,map_smul,← smul_sub,norm_smul] at hm
  have hb := (pow_le_pow_left₀ (mul_nonneg (norm_nonneg _) (norm_nonneg _)) hm 2).trans
    (F.right_bound hq hs he he' h x)
  unfold c at hb
  rw [norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos he,mul_pow,← pow_mul,mul_comm (m-1)] at hb
  exact hb

end Evaluation
end Laughlin.Jets

