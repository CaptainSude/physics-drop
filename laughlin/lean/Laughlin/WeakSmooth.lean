import Laughlin.SpinorMetric

/-! # Recovering differentiability from evaluation of polynomials -/
noncomputable section
namespace Laughlin.Chart
open Module Complex

variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {f : ℝ → E} {t : ℝ}

/-- No continuity of an interpolation rule is required as an input. -/
theorem from_components (L : ι → E →ₗ[ℝ] ℝ)
    (sep : ∀ x, (∀ i, L i x = 0) → x = 0)
    (hf : ∀ i, DifferentiableAt ℝ (fun u ↦ L i (f u)) t) :
    DifferentiableAt ℝ f t := by
  have hall (K : E →ₗ[ℝ] ℝ) : DifferentiableAt ℝ (fun u ↦ K (f u)) t := by
    have hk : K ∈ Submodule.span ℝ (Set.range L) := by
      apply FiniteDimensional.mem_span_of_iInf_ker_le_ker
      intro x hx
      have h : x = 0 := sep x (fun i ↦ LinearMap.mem_ker.mp ((Submodule.mem_iInf _).mp hx i))
      exact h.symm ▸ (LinearMap.ker K).zero_mem
    induction hk using Submodule.span_induction with
    | mem x hx => obtain ⟨i,rfl⟩ := hx; exact hf i
    | zero => exact differentiableAt_const _
    | add _ _ _ _ h₁ h₂ => exact h₁.add h₂
    | smul a _ _ h => exact h.const_smul a
  let b := finBasis ℝ E
  have h := DifferentiableAt.fun_sum (u := Finset.univ)
    (A := fun i u ↦ b.coord i (f u) • b i) (fun i _ ↦ (hall (b.coord i)).smul_const (b i))
  simpa only [Basis.coord_apply,b.sum_repr] using h

theorem from_complex (L : ι → E →ₗ[ℝ] ℂ)
    (sep : ∀ x, (∀ i, L i x = 0) → x = 0)
    (hf : ∀ i, DifferentiableAt ℝ (fun u ↦ L i (f u)) t) :
    DifferentiableAt ℝ f t := by
  let R : ι ⊕ ι → E →ₗ[ℝ] ℝ :=
    Sum.elim (fun i ↦ reLm.comp (L i)) (fun i ↦ imLm.comp (L i))
  apply from_components R
  · intro x h
    exact sep x (fun i ↦ Complex.ext (h (.inl i)) (h (.inr i)))
  rintro (i|i)
  · exact reCLM.differentiableAt.comp t (hf i)
  exact imCLM.differentiableAt.comp t (hf i)

end Laughlin.Chart
