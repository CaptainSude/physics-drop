import Laughlin.BarePotential
import Laughlin.Orbitals

/-! # The exponential volume bound for bulk terms and finitely many pins -/
noncomputable section
namespace Laughlin.Transport
open Real MeasureTheory Set Filter Tracer Tracer.Six

def profile (N t : ℝ) := 1 / (1 + N/16*t)^2

theorem profile_bound {N : ℝ} (hN : 0 ≤ N) {x : ℝ} (hx : 0 ≤ x) :
    exp (-(√N*x)) ≤ profile N (x^2) := by
  let a := √N*x/4
  have ha : 0 ≤ a := by unfold a; positivity
  have h : 1 + a^2 ≤ exp (2*a) := by
    rw [two_mul,exp_add,← sq]
    exact (show 1+a^2 ≤ (a+1)^2 by linarith only [ha]).trans
      (pow_le_pow_left₀ (by positivity) (add_one_le_exp _) 2)
  have he : (1+N/16*x^2)^2 ≤ exp (√N*x) := by
    have hs : a^2 = N/16*x^2 := by unfold a; rw [div_pow,mul_pow,sq_sqrt hN]; ring
    rw [← hs]
    apply (pow_le_pow_left₀ (by positivity) h 2).trans_eq
    rw [sq,← exp_add,show 2*a+2*a = √N*x by unfold a; ring]
  rw [profile,one_div,exp_neg]
  exact inv_anti₀ (by positivity) he

theorem profile_int {N : ℝ} (hN : 0 ≤ N) :
    ∫ u in Ioo (0:ℝ) 1, profile N u = 1/(1 + N/16) := by
  have hn (x) (hx : x ∈ uIcc (0:ℝ) 1) : 0 < 1+N/16*x := by
    rw [uIcc_of_le zero_le_one] at hx
    have := hx.1
    positivity
  have hc : ContinuousOn (profile N) (uIcc (0:ℝ) 1) :=
    continuousOn_const.div ((continuousOn_const.add (continuousOn_const.mul continuousOn_id)).pow _)
      fun x hx ↦ (pow_pos (hn x hx) _).ne'
  have hd (x) (hx : x ∈ uIcc (0:ℝ) 1) :
      HasDerivAt (fun u ↦ u/(1+N/16*u)) (profile N x) x := by
    refine ((hasDerivAt_id' x).fun_div (((hasDerivAt_id' x).const_mul (N/16)).const_add 1)
      (hn x hx).ne').congr_deriv ?_
    unfold profile
    ring
  rw [setIntegral_congr_set Ioo_ae_eq_Ioc,← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc.intervalIntegrable]
  simp

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
  {d : X → X → ℝ} (G : SphereArea μ d) (N : ℝ) (hN : 0 ≤ N)
include G hN

theorem area_exp (z : X) :
    (∫ x, exp (-(√N*d x z)) ∂μ) ≤ 1/(1+N/16) := by
  have hm : Measurable (square d z) := (G.area z).meas.pow_const 2
  have hf : Measurable (profile N) := by unfold profile; fun_prop
  rw [← profile_int hN,← uniform_square G z,integral_map hm.aemeasurable hf.aestronglyMeasurable]
  have hg : Integrable (fun x ↦ profile N (square d z x)) μ := by
    apply Integrable.of_bound (hf.comp hm).aestronglyMeasurable 1
    apply Eventually.of_forall
    intro x
    rw [Function.comp_apply,profile,square,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    apply div_le_one_of_le₀ _ (by positivity)
    exact one_le_pow₀ (le_add_of_nonneg_right (by positivity))
  have he : Integrable (fun x ↦ exp (-(√N*d x z))) μ := by
    simp_rw [G.symm _ z]
    apply Integrable.of_bound (((measurable_const.mul (G.area z).meas).neg).exp).aestronglyMeasurable 1
    exact Eventually.of_forall fun x ↦ by
      have := (G.area z).nn x
      rw [Real.norm_eq_abs,abs_of_pos (exp_pos _),exp_le_one_iff]; exact neg_nonpos.mpr (by positivity)
  apply integral_mono he hg
  intro x
  dsimp only
  rw [G.symm x z]
  exact profile_bound hN ((G.area _).nn _)

/-- c is the weight of the coherent pair resolution, 2q−1.
The finite list also allows repetitions. -/
theorem area_total {m : ℕ} (p : Fin m → X) (z : X) {c : ℝ} (hc : 0 ≤ c) (hc' : c ≤ 8*N) :
    c * (∫ x, exp (-(√N*d x z)) ∂μ) + ∑ i, exp (-(√N*d (p i) z)) ≤ 128 + m := by
  apply add_le_add
  · apply (mul_le_mul_of_nonneg_left (area_exp G N hN z) hc).trans
    rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
    linarith only [hc']
  apply le_trans (b := ∑ _i : Fin m, (1:ℝ))
  · apply Finset.sum_le_sum
    intro i _
    exact exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg (sqrt_nonneg _) ((G.area _).nn _)))
  simp

end Laughlin.Transport
