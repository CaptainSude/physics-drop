import Laughlin.TagNormalization

/-! # Thermodynamic limit of the Gaussian profiles with all derivatives -/
noncomputable section
namespace Laughlin.Rim
open Chart MeasureTheory Real Finset Filter
open scoped ComplexConjugate Topology ENNReal
variable {n m q i j : ℕ}

variable {p : Bool} {C g a : ℝ} {A : ℕ → ℝ}
  {x : ℕ → ℝ} {y : ℕ → ℕ → ℝ} {F : ℕ → ℝ → ℝ} {f : ℝ → ℝ}

theorem varying_entire {ι : Type*} {l : Filter ι} {r : ι → ℕ → ℝ} {u : ι → ℂ} {z : ℂ}
    (hr : ∀ i j, r i j ∈ Set.Icc (0:ℝ) 1)
    (hc : ∀ j, Tendsto (fun i ↦ r i j) l (𝓝 (x j))) (hz : Tendsto u l (𝓝 z)) :
    Tendsto (fun i ↦ entire (r i) (u i)) l (𝓝 (entire x z)) := by
  have h (j) : Tendsto (fun i ↦ term (flat j)⁻¹ (u i) (r i j) j) l
      (𝓝 (term (flat j)⁻¹ z (x j) j)) :=
    ((hz.pow j).const_mul _).mul (Complex.continuous_ofReal.continuousAt.tendsto.comp (hc j))
  refine tendsto_tsum_of_dominated_convergence (Real.summable_pow_div_factorial (‖z‖+1)) h ?_
  filter_upwards [hz.norm.eventually_le_const (show ‖z‖ < ‖z‖+1 by linarith)] with i hi
  exact fun j ↦ majorant (by unfold flat; positivity) le_rfl (hr i j) hi

theorem gaussian_normal (hy : ∀ n j, y n j ∈ Set.Icc (0:ℝ) 1)
    (hc : ∀ j, Tendsto (fun n ↦ y n j) atTop (𝓝 (x j))) (ha : Tendsto A atTop (𝓝 a)) :
    NormalLimit (fun n z ↦ (A n:ℂ) * poisson (y n) (3*z))
      (fun z ↦ (a:ℂ)*poisson x (3*z)) := by
  have hx (j) := isClosed_Icc.mem_of_tendsto (hc j) (Eventually.of_forall fun n ↦ hy n j)
  refine ⟨fun i ↦ ((poisson_entire (hy i)).comp
    (differentiable_id.const_mul 3)).const_mul (A i:ℂ),?_⟩
  rw [tendstoLocallyUniformlyOn_univ,tendstoLocallyUniformly_iff_forall_tendsto]
  intro z
  let l : Filter (ℕ × ℂ) := atTop ×ˢ 𝓝 z
  have h₁ : Tendsto Prod.fst l atTop := tendsto_fst
  have h₂ : Tendsto Prod.snd l (𝓝 z) := tendsto_snd
  have hu := h₂.const_mul 3
  have hd := varying_entire (r := y ∘ Prod.fst) (fun _ ↦ hy _) (fun j ↦ (hc j).comp h₁) hu
  have h := Complex.continuous_ofReal.continuousAt.tendsto.comp (ha.comp h₁)
  have he := Complex.continuous_exp.continuousAt.tendsto.comp hu.neg
  have ht := (poisson_entire hx).continuous.continuousAt.tendsto.comp hu
  exact ((ht.const_mul (a:ℂ)).prodMk_nhds (h.mul (he.mul hd))).mono_right (nhds_le_uniformity _)

theorem normal_real {G : ℕ → ℂ → ℂ} {h : ℂ → ℂ} (L : NormalLimit G h) (k : ℕ)
    (e : ∀ n u, 0 ≤ u → F (n+k) u = realPart (G n) u) :
    ProfileLimit F (realPart h) := by
  refine ⟨fun u ↦ (L.holomorphic (u:ℂ)).hasDerivAt.real_of_complex.differentiableAt,?_,?_⟩
  · intro M
    apply ignore_prefix k
    exact (L.compact (Set.Icc 0 M) isCompact_Icc).congr
      (Eventually.of_forall fun n u hu ↦ (e n u hu.1).symm)
  intro j u M hu
  apply ignore_prefix k
  rw [restrict_derivatives L.holomorphic]
  apply ((L.all j).compact (Set.Icc u M) isCompact_Icc).congr
  refine Eventually.of_forall fun n t ht ↦ ?_
  have he : realPart (G n) =ᶠ[𝓝 t] F (n+k) := by
    filter_upwards [le_mem_nhds (hu.trans_le ht.1)] with v hv
    exact (e n v hv).symm
  rw [← restrict_derivatives (L.each n),he.iteratedDeriv_eq]

end Laughlin.Rim
