import Laughlin.Covariant

/-! # Kinetic energy after pointwise projection -/
noncomputable section
namespace Laughlin.Motion
open Complex MeasureTheory
open scoped ComplexInnerProductSpace

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  {u w : V} {B : ℝ}

theorem vector_estimate (hb : 0 ≤ B) (h : ‖⟪u,w⟫‖ ≤ B * ‖u‖) :
    ‖w‖^2 ≤ ‖u+w‖^2 + B^2 ∧ ‖u‖ ≤ ‖u+w‖ + B := by
  constructor
  · have he := (abs_le.mp ((Complex.abs_re_le_norm _).trans h)).1
    rw [norm_add_sq (𝕜 := ℂ)]
    change ‖w‖^2 ≤ ‖u‖^2 + 2*(⟪u,w⟫).re + ‖w‖^2 + B^2
    linarith only [he,sq_nonneg (‖u‖-B)]
  by_cases hu : u = 0
  · simp only [hu,norm_zero,zero_add]; exact add_nonneg (norm_nonneg _) hb
  apply le_of_mul_le_mul_left _ (norm_pos_iff.mpr hu)
  have h₁ := norm_inner_le_norm (𝕜 := ℂ) u (u+w)
  have h₃ := norm_sub_le ⟪u,u+w⟫ ⟪u,w⟫
  have h₄ := h₃.trans (add_le_add h₁ h)
  rw [inner_add_right,add_sub_cancel_right,inner_self_eq_norm_sq_to_K,norm_pow,
    RCLike.norm_ofReal,abs_of_nonneg (norm_nonneg _)] at h₄
  linarith only [h₄]

variable {S : Type*} [MeasurableSpace S] {μ : Measure S} {d : S → S → ℝ}
  [NormedSpace ℝ V] [IsScalarTower ℝ ℂ V]
  {N m : ℕ} {ℓ D : ℝ} {W : (Fin m → S) → ℝ} {A : Fin m → S}

/-- The projected part is a local multiple of the holomorphic frame.
All derivatives here are taken on a smooth form core. -/
structure Decomposition (d : S → S → ℝ) (A : Fin m → S)
    (N : ℕ) (ℓ : ℝ) (W : (Fin m → S) → ℝ) (x u w : V) where
  v : ℕ → V
  chart : ChartAt d A N ℓ W v
  f : ℂ → ℂ
  χ : ℂ → V
  normal : χ 0 = x
  orthogonal : ∀ z, ⟪poly N v z, χ z⟫ = 0
  remainder : Plus ℓ χ w
  projected : Plus ℓ (fun z ↦ f z • poly N v z) u
  a : ℂ
  b : ℂ
  dx : HasDerivAt (fun t : ℝ ↦ f t) a 0
  dy : HasDerivAt (fun t : ℝ ↦ f ((t:ℂ)*I)) b 0

theorem kinetic (G : Tracer.SphereArea μ d) (H : Weight d m N ℓ D W)
    {x : V} (F : Decomposition d A N ℓ W x u w) :
    ‖w‖^2 ≤ ‖u+w‖^2 + (lineCost m D / ℓ * ‖x‖)^2 ∧
      ‖u‖ ≤ ‖u+w‖ + lineCost m D / ℓ * ‖x‖ := by
  have hl := H.positive
  have hc := lineCost_nn m D
  apply vector_estimate (by positivity)
  have he := orthogonal_derivative H.electrons F.remainder F.orthogonal
  rw [F.normal] at he
  have h₀ := F.chart.first H G
  have h := norm_inner_le_norm (𝕜 := ℂ) (F.v 1) x
  rw [← norm_neg,← he,norm_mul,norm_real,Real.norm_eq_abs,abs_of_pos hl] at h
  let z := (F.a+I*F.b)/(2*ℓ)
  have hu : u = z • F.v 0 := line_derivative H.electrons hl F.projected F.dx F.dy
  rw [hu,inner_smul_left,norm_mul,RCLike.norm_conj,norm_smul]
  apply le_of_mul_le_mul_left _ hl
  have hb := mul_le_mul_of_nonneg_left
    (h.trans (mul_le_mul_of_nonneg_right h₀ (norm_nonneg _))) (norm_nonneg z)
  rw [mul_left_comm ℓ]
  apply hb.trans
  exact le_of_eq (by field_simp)

end Laughlin.Motion

