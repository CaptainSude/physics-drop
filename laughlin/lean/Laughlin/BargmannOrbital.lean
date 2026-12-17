import Laughlin.BargmannVectors

/-! # The Gaussian overlap for unit coherent orbitals in the flat chart -/
noncomputable section
namespace Laughlin.Bargmann
open Finset Real Rim Droplet Chart Filter
open scoped ComplexConjugate Topology InnerProductSpace
variable {n k j q N : ℕ} {s t : ℝ}

def weight (z : ℂ) := exp (-(‖z‖^2)/2)
def component (z : ℂ) (i : ℕ) := (weight z : ℂ) * z^i / (√(flat i):ℂ)

theorem norm_component (z : ℂ) (i : ℕ) :
    ‖component z i‖^2 = weight z ^ 2 * ((‖z‖^2)^i / (i.factorial:ℝ)) := by
  have h : 0 ≤ weight z := (exp_pos _).le
  rw [component,norm_div,norm_mul,norm_pow,Complex.norm_of_nonneg h,
    Complex.norm_of_nonneg (sqrt_nonneg _),div_pow,mul_pow,sq_sqrt (flat_positive _).le,
    ← pow_mul,mul_comm i 2,pow_mul,mul_div_assoc]
  rfl

def orbital (z : ℂ) : L2 ℕ := by
  refine ⟨component z,memℓp_gen ?_⟩
  simp only [ENNReal.toReal_ofNat,rpow_two,norm_component]
  exact (NormedSpace.expSeries_div_hasSum_exp ℝ _).summable.mul_left _

theorem overlap (z w : ℂ) :
    inner ℂ (orbital z) (orbital w) =
      (weight w:ℂ) * (weight z:ℂ) * Complex.exp (w*conj z) := by
  rw [lp.inner_eq_tsum,Complex.exp_eq_exp_ℂ,← (NormedSpace.expSeries_div_hasSum_exp ℂ _).tsum_eq,
    ← tsum_mul_left]
  refine tsum_congr fun i ↦ ?_
  change inner ℂ (component z i) (component w i) = _
  have he : (√(flat i):ℂ)^2 = (i.factorial:ℂ) := by
    rw [← Complex.ofReal_pow,sq_sqrt (flat_positive _).le,flat,Complex.ofReal_natCast]
  rw [RCLike.inner_apply,component,component,map_div₀,map_mul,map_pow,Complex.conj_ofReal,
    Complex.conj_ofReal,div_mul_div_comm,← sq,he,mul_pow]
  ring

theorem gaussian (z w : ℂ) :
    ‖inner ℂ (orbital z) (orbital w)‖ = exp (-(‖z-w‖^2)/2) := by
  rw [overlap,weight,weight,norm_mul,norm_mul,Complex.norm_of_nonneg (exp_pos _).le,
    Complex.norm_of_nonneg (exp_pos _).le,Complex.norm_exp,← exp_add,← exp_add,norm_sub_rev,
    Complex.sq_norm (w-z),Complex.normSq_sub,← Complex.sq_norm,← Complex.sq_norm]
  congr 1
  ring

theorem orbital_norm (z : ℂ) : ‖orbital z‖ = 1 := by
  have he := gaussian z z
  rw [inner_self_eq_norm_sq_to_K,norm_pow,RCLike.norm_ofReal,abs_of_nonneg
    (norm_nonneg _),sub_self,norm_zero] at he
  norm_num at he
  exact he.resolve_right (by linarith only [norm_nonneg (orbital z)])

end Laughlin.Bargmann
