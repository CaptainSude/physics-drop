import Laughlin.ElectronKernel

/-! # One-point marginals of a symmetric density -/
noncomputable section
open MeasureTheory Finset Real
namespace Laughlin.Tracer.Plasma
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
  {n N m : ℕ} {d : X → X → ℝ} {f : X → ℝ}

theorem integral_cons {g : (Fin (n+1) → X) → ℝ} (hg : Integrable g (configMeasure μ (n+1))) :
    ∫ x, g x ∂configMeasure μ (n+1) =
      ∫ z, ∫ x, g (Fin.cons z x) ∂configMeasure μ n ∂μ := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) ↦ X) 0
  have hp : MeasurePreserving (⇑e.symm) (μ.prod (configMeasure μ n))
      (configMeasure μ (n+1)) := (measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) ↦ μ) 0).symm
  have he (z : X) (x : Fin n → X) : e.symm (z,x) = Fin.cons z x := by
    simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply]; rfl
  rw [← hp.integral_comp' g, integral_prod (fun p ↦ g (e.symm p))
    (hp.integrable_comp_of_integrable hg)]
  simp_rw [he]

theorem swap_integral {g : (Fin N → X) → ℝ} (hs : Six.Symmetric g) (i j : Fin N)
    (f : X → ℝ) :
    ∫ x, g x * f (x i) ∂configMeasure μ N = ∫ x, g x * f (x j) ∂configMeasure μ N := by
  let e := Equiv.swap i j
  have hp := Six.equiv_reindex (ν := μ) e
  have he : Function.Involutive (fun x : Fin N → X ↦ x ∘ e) := by
    intro x; funext k
    simp only [Function.comp_apply,e,Equiv.swap_apply_self]
  let E := MeasurableEquiv.ofInvolutive _ he hp.measurable
  have h := hp.integral_comp E.measurableEmbedding (fun x ↦ g x * f (x i))
  rw [← h]
  simp only [hs _ e,Function.comp_apply,e,Equiv.swap_apply_left]

def marginalize (μ : Measure X) (g : (Fin (n+1) → X) → ℝ) (z : X) :=
  ∫ x, g (Fin.cons z x) ∂configMeasure μ n

theorem measurable_marginalize {g : (Fin (n+1) → X) → ℝ} (hg : Measurable g) :
    Measurable (marginalize μ g) :=
  ((hg.comp measurable_cons).stronglyMeasurable.integral_prod_right' (ν := configMeasure μ n)).measurable

theorem integrate_sum {g : (Fin (n+1) → X) → ℝ} (hs : Six.Symmetric g)
    (hm : Measurable g) (hb : ∀ x, ‖g x‖ ≤ 1) (hf : Integrable f μ) :
    ∫ x, g x * (∑ i, f (x i)) ∂configMeasure μ (n+1) =
    ∫ z, marginalize μ g z * f z ∂volumeN μ (n+1) := by
  have hi (i) : Integrable (fun x ↦ g x * f (x i)) (configMeasure μ (n+1)) := by
    apply Integrable.bdd_mul _ hm.aestronglyMeasurable ⟨1,hb⟩
    exact (measurePreserving_eval (fun _ : Fin (n+1) ↦ μ) i).integrable_comp_of_integrable hf
  simp only [Finset.mul_sum]
  rw [integral_finset_sum _ (fun i _ ↦ hi i),
    sum_congr rfl (fun i _ ↦ swap_integral (μ := μ) hs i 0 f),
    sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul, integral_cons (hi 0),
    volumeN,integral_smul_measure]
  simp only [Fin.cons_zero,ENNReal.toReal_natCast,smul_eq_mul,integral_mul_const,marginalize]

variable (G : SphereArea μ d)

def rho (μ : Measure X) (d : X → X → ℝ) (A : Fin m → X) (n : ℕ) (z : X) :=
  marginalize μ (kernel d A (N := n+1)) z / Z μ d (n+1) A

include G

theorem rho_meas (A : Fin m → X) (n : ℕ) : Measurable (rho μ d A n) :=
  (measurable_marginalize (measurable_kernel G (n+1) A)).div_const _

omit [IsProbabilityMeasure μ] in
theorem kernel_contraction (A : Fin m → X) (x : Fin N → X) : ‖kernel d A x‖ ≤ 1 := by
  rw [Real.norm_eq_abs,abs_of_nonneg (kernel_nn ..)]; exact kernel_le G _ _

theorem marginal_rho (A : Fin m → X) (n : ℕ) :
    Marginal μ d A (n+1) (rho μ d A n) := by
  intro f hf
  rw [integrate_sum (kernel_symm G _ A) (measurable_kernel G _ A) (kernel_contraction G A) hf]
  simp only [rho,div_mul_eq_mul_div,integral_div,mul_div_cancel₀ _ (Z_pos G _ A).ne']

theorem Marginal.total {A : Fin m → X} {ρ : X → ℝ} (h : Marginal μ d A N ρ) :
    (∫ x, ρ x ∂volumeN μ N) = N := by
  have he := h (fun _ ↦ 1) (integrable_const _)
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one,integral_mul_const] at he
  exact mul_left_cancel₀ (Z_pos G N A).ne' he.symm

end Laughlin.Tracer.Plasma
