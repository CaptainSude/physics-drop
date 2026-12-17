import Laughlin.SpinMoments

/-! # Coordinates of the coherent vector in the full tensor power -/
noncomputable section
namespace Laughlin.Spin
open Chart Finset Braid Real

def prob (z : ℂ) := ‖z‖^2/metric z
def spinor (z : ℂ) (b : Bool) := if b then z*(first z:ℂ) else (first z:ℂ)
def tensor (q : ℕ) (z : ℂ) (σ : Bits q) := ∏ i, spinor z (σ i)
def orbit (z : ℂ) (ω t : ℝ) := z*phase (ω*t)
def centered (q : ℕ) (z : ℂ) (ω t : ℝ) (σ : Bits q) :=
  tensor q z σ * phase (freq (prob z) σ * ω * t)

variable {q : ℕ} (z : ℂ) (ω t : ℝ)

theorem prob_nn (z) : 0 ≤ prob z := div_nonneg (sq_nonneg _) (metric_pos _).le
theorem prob_le (z) : prob z ≤ 1 := by
  rw [prob,div_le_one (metric_pos _),Complex.sq_norm,metric]
  linarith only

theorem spinor_mass (b) : ‖spinor z b‖^2 = if b then prob z else 1-prob z := by
  have h : ‖(first z:ℂ)‖^2 = (metric z)⁻¹ := by
    rw [first,Complex.norm_real,Real.norm_eq_abs,sq_abs,inv_pow,liftRadius_sq]
  cases b
  · simp only [spinor,Bool.false_eq_true,↓reduceIte,h,prob,Complex.sq_norm]
    have he := metric_pos z
    field_simp
    unfold metric
    ring
  simp only [spinor,↓reduceIte,norm_mul,mul_pow,h,prob,div_eq_mul_inv]

theorem tensor_mass (σ : Bits q) : ‖centered q z ω t σ‖^2 = mass (prob z) σ := by
  simp only [centered,norm_mul,phase_norm,mul_one,tensor,norm_prod,← prod_pow,spinor_mass,mass]

theorem phase_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    phase (∑ i ∈ s, f i) = ∏ i ∈ s, phase (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi h => rw [sum_insert hi,prod_insert hi,phase_add,h]

theorem orbit_metric : metric (orbit z ω t) = metric z := by
  simp only [orbit,metric,← Complex.sq_norm,norm_mul,phase_norm,mul_one]

theorem spinor_rotate (b) : spinor z b * phase ((if b then 1-prob z else -prob z)*ω*t) =
    phase (-prob z*ω*t) * spinor (orbit z ω t) b := by
  have he : (1-prob z)*ω*t = -prob z*ω*t + ω*t := by ring
  unfold spinor first liftRadius
  rw [orbit_metric]
  cases b
  · simp [mul_comm]
  simp only [↓reduceIte,he,phase_add,orbit]
  ring

theorem remove_phase (σ : Bits q) :
    centered q z ω t σ = phase (-prob z*ω*t)^q * tensor q (orbit z ω t) σ := by
  rw [centered,freq,sum_mul,sum_mul,phase_sum,tensor,← prod_mul_distrib]
  simp_rw [spinor_rotate]
  rw [prod_mul_distrib,prod_const,card_univ,Fintype.card_fin]
  rfl

end Laughlin.Spin
