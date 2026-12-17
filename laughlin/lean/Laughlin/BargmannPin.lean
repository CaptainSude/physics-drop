import Laughlin.BargmannSensors

/-! # Point pin matrix elements with Gaussian decay -/
noncomputable section
namespace Laughlin.Bargmann
open Finset Real Rim Droplet Chart Filter
open scoped ComplexConjugate Topology InnerProductSpace
variable {n k j q N : ℕ} {s t : ℝ}
open Split ContinuousLinearMap

def pin (n) (z : ℂ) := (adjoint (probe n z)).comp (probe n z)

theorem pin_inner (z : ℂ) (x y : H (n+1)) :
    inner ℂ x (pin n z y) = inner ℂ (probe n z x) (probe n z y) := by
  rw [pin,comp_apply,adjoint_inner_right]

theorem check_pin (r : ℝ) (e f : Rim.Index (n+1)) :
    inner ℂ (row (orbital r) e) (row (orbital r) f) =
      (↑(weight r ^ 2 * contact flat r e f):ℂ) := by
  rw [row,row,inner_smul_left,inner_smul_right,atom_inner,coefficient,coefficient,
    Droplet.metric,Droplet.contact]
  split
  · have he : (√((n:ℝ)+1):ℂ) ^ 2 = (↑n:ℂ)+1 := by
      rw [← Complex.ofReal_pow,sq_sqrt (by positivity)]
      push_cast
      rfl
    simp only [map_mul,map_pow,Complex.conj_ofReal,pow_add]
    push_cast
    linear_combination ((weight r : ℂ) ^ 2 * (r:ℂ)^(e 0) * (r:ℂ)^(f 0) *
      (Rim.volume flat (Rim.tail e):ℂ)) * he
  simp

theorem pin_element (r : ℝ) {A B : Sheet (n+1)} (ha : A ∈ (core (n+1)).sheets)
    (hb : B ∈ (core (n+1)).sheets) :
    (inner ℂ (ket A) (pin n r (ket B))).re =
      A.matrix B (fun e f ↦ weight r ^ 2 * contact flat r e f) := by
  rw [pin_inner,action ha,action hb]
  exact real_form (check_pin r) A B

theorem decay (hs : 0 < s) : weight (flatRadius s) ^ 2 = sheetPlane.decay s := by
  rw [weight,Complex.norm_of_nonneg (show 0 ≤ flatRadius s from sqrt_nonneg _),
    flatRadius,sq_sqrt (by positivity),sq,← exp_add]
  change exp _ = exp _
  congr 1
  ring

theorem opposite (r : ℝ) : weight ↑(-r) = weight ↑r := by
  rw [weight,Complex.ofReal_neg,norm_neg]
  rfl

end Laughlin.Bargmann
