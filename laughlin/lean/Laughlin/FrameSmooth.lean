import Laughlin.TrackBounds

/-! # Smoothness of the normalized polynomial chart along the tracks -/
noncomputable section
namespace Laughlin.Chart
open Complex Module Braid
open scoped RealInnerProductSpace
variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {f : ℝ → E} {j : WithTop ℕ∞}

theorem smooth_components (L : ι → E →ₗ[ℝ] ℝ)
    (sep : ∀ x, (∀ i, L i x = 0) → x = 0)
    (hf : ∀ i, ContDiff ℝ j (fun u ↦ L i (f u))) : ContDiff ℝ j f := by
  have hall (K : E →ₗ[ℝ] ℝ) : ContDiff ℝ j (fun u ↦ K (f u)) := by
    have hk : K ∈ Submodule.span ℝ (Set.range L) := by
      apply FiniteDimensional.mem_span_of_iInf_ker_le_ker
      intro x hx
      have h : x = 0 := sep x (fun i ↦ LinearMap.mem_ker.mp ((Submodule.mem_iInf _).mp hx i))
      exact h.symm ▸ (LinearMap.ker K).zero_mem
    induction hk using Submodule.span_induction with
    | mem x hx => obtain ⟨i,rfl⟩ := hx; exact hf i
    | zero => exact contDiff_const
    | add _ _ _ _ h₁ h₂ => exact h₁.add h₂
    | smul a _ _ h => exact h.const_smul a
  let b := finBasis ℝ E
  have h := ContDiff.sum (s := Finset.univ) (f := fun i u ↦ b.coord i (f u) • b i)
    (fun i _ ↦ (hall (b.coord i)).smul contDiff_const)
  simpa only [Basis.coord_apply,b.sum_repr] using h

theorem smooth_complex (L : ι → E →ₗ[ℝ] ℂ)
    (sep : ∀ x, (∀ i, L i x = 0) → x = 0)
    (hf : ∀ i, ContDiff ℝ j (fun u ↦ L i (f u))) : ContDiff ℝ j f := by
  let R : ι ⊕ ι → E →ₗ[ℝ] ℝ :=
    Sum.elim (fun i ↦ reLm.comp (L i)) (fun i ↦ imLm.comp (L i))
  apply smooth_components R
  · intro x h
    exact sep x (fun i ↦ Complex.ext (h (.inl i)) (h (.inr i)))
  rintro (i|i)
  · exact reCLM.contDiff.comp (hf i)
  exact imCLM.contDiff.comp (hf i)

theorem circle_smooth {z : ℝ → Config 2} (H : Spin.TensorFields.Circular z) (i) :
    ContDiff ℝ j (fun t ↦ z t i) := by
  obtain ⟨u,w,_,h⟩ := H i
  simp_rw [h,Spin.orbit,phase]
  have hc : ContDiff ℝ j (fun t ↦ ((w*t:ℝ):ℂ)) := ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_id)
  exact contDiff_const.mul (hc.mul contDiff_const).cexp

theorem wave_smooth {n} {z : ℝ → Config 2} (H : Spin.TensorFields.Circular z) (x : Config n) :
    ContDiff ℝ j (fun t ↦ wave (z t) x) := by
  simp only [wave,holes,Polynomial.eval_prod,Polynomial.eval_sub,Polynomial.eval_C,Polynomial.eval_X]
  exact contDiff_const.mul (contDiff_prod fun i _ ↦
    contDiff_prod fun j _ ↦ contDiff_const.sub (circle_smooth H j))

end Laughlin.Chart
