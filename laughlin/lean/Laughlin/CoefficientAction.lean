import Laughlin.PolarSector

/-! # Action of a normalized angular annihilator on the polar state -/
noncomputable section
namespace Laughlin.Rim
open Transport MeasureTheory Real Chart Finset
open scoped RealInnerProductSpace

variable {E α : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Fintype α] [Zero α]
  {H : E → ℝ} {F : Submodule ℝ E} {S : Resolution α H F}
  {U : Flow S} {μ : Measure ℂ} {n m q j : ℕ}

open Polynomial

def firstSlice (m : ℕ) (z : Config n) : ℂ[X] :=
  (∏ i, (X-C (z i))^3) * X^m * C (((-1:ℂ)^n) * polarWave m z)

theorem firstSlice_eval (m : ℕ) (t : ℂ) (z : Config n) :
    polarWave m (Fin.cons t z) = (firstSlice m z).eval t := by
  rw [detach m _ 0]
  have he : (Fin.cons t z : Config (n+1)) ∘ Fin.succAbove 0 = z := by
    funext; simp
  rw [he]
  simp [orientation,den,firstSlice,eval_prod,← prod_pow]
  ring

theorem firstSlice_coeff (m : ℕ) (z : Config n) :
    (firstSlice m z).coeff (3*n+m) = (-1:ℂ)^n * polarWave m z := by
  let P : ℂ[X] := (∏ i, (X-C (z i))^3) * X^m
  have hm : Monic (∏ i, (X-C (z i))^3) :=
    monic_prod_of_monic _ _ (fun i _ ↦ (monic_X_sub_C _).pow 3)
  have h : P.Monic := hm.mul (monic_X_pow _)
  have hd : P.natDegree = 3*n+m := by
    unfold P
    rw [natDegree_mul hm.ne_zero (monic_X_pow _).ne_zero,
      natDegree_prod_of_monic _ _ (fun _ _ ↦ (monic_X_sub_C _).pow _)]
    simp [natDegree_pow,mul_comm]
  rw [firstSlice,coeff_mul_C]
  change P.coeff (3*n+m) * _ = _
  rw [← hd,h.coeff_natDegree,one_mul]

def scale (q n j : ℕ) := √(((n:ℝ)+1)/(q.choose j : ℝ))

/-- Coefficients of the annihilation operator in a normalized monomial
basis, with the first electron used for contraction. -/
structure Action (D : Band U μ q m (n+1)) (L : Band U μ q m n) (c : Op E) (j : ℕ) : Prop where
  maps : ∀ x ∈ D.space, c x ∈ L.space
  formula : ∀ x ∈ D.space, ∀ (z : Config n) (P : ℂ[X]),
    (∀ t, D.eval x (Fin.cons t z) = P.eval t) → L.eval (c x) z = (scale q n j : ℂ) * P.coeff j

variable {D : Band U μ q m (n+1)} {L : Band U μ q m n} {c : Op E}

def amplitude (D : Band U μ q m (n+1)) (L : Band U μ q m n) :=
  scale q n (3*n+m) * (-1:ℝ)^n * L.R / D.R

theorem Action.top (h : Action D L c (3*n+m)) :
    c D.w = amplitude D L • L.w := by
  have hx := D.space.smul_mem D.R D.mem
  have he : c (D.R • D.w) =
      (scale q n (3*n+m)*(-1:ℝ)^n) • (L.R • L.w) := by
    apply L.faithful (h.maps _ hx)
      (L.space.smul_mem _ (L.space.smul_mem _ L.mem))
    funext z
    rw [h.formula _ hx z (firstSlice m z) (by intro t; rw [D.section_eq,firstSlice_eval]),
      firstSlice_coeff,map_smul,L.section_eq,Pi.smul_apply,Complex.real_smul]
    push_cast
    ring
  rw [map_smul,smul_smul] at he
  apply_fun (D.R⁻¹ • ·) at he
  rw [inv_smul_smul₀ D.pos.ne',smul_smul] at he
  rw [he,amplitude,div_eq_inv_mul]

end Laughlin.Rim
