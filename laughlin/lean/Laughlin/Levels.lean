import Laughlin.Variational

/-! # Ordered eigenvalues under a changing isometric identification -/
noncomputable section
namespace Laughlin.Forms
open Filter
open scoped Topology RealInnerProductSpace

variable {H L : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup L] [InnerProductSpace ℝ L]
  {R S : H →L[ℝ] H} {t u : ℝ} {k : ℕ}

/-- Two certificates for a decreasingly ordered spectral value with
zero-based index k. For a positive compact operator these are supplied
by its first k+1 real eigenvectors and projection onto the first k.
No separation of consecutive levels is required. -/
structure Level (R : H →L[ℝ] H) (k : ℕ) (t : ℝ) : Prop where
  nn : 0 ≤ t
  lower : ∃ A : (Fin (k+1) → ℝ) →ₗ[ℝ] H, Function.Injective A ∧
    ∀ v, t * ‖A v‖^2 ≤ ⟪A v,R (A v)⟫
  upper : ∃ B : H →ₗ[ℝ] (Fin k → ℝ), ∀ x, B x = 0 → ⟪x,R x⟫ ≤ t * ‖x‖^2

theorem Identification.cancel (J : Identification L H) (x : L) : J.down (J.up x) = x := by
  apply ext_inner_right ℝ
  intro y
  rw [← J.adj,J.up.inner_map_map]

theorem Level.push (J : Identification H L) (h : Level R k t) : Level (J.push R) k t := by
  obtain ⟨A,ha,hl⟩ := h.lower
  obtain ⟨B,hb⟩ := h.upper
  refine ⟨h.nn,⟨J.up.toLinearMap.comp A,J.up.injective.comp ha,?_⟩,
    ⟨B.comp J.down.toLinearMap,?_⟩⟩
  · intro v
    change t*‖J.up (A v)‖^2 ≤ ⟪J.up (A v), J.push R (J.up (A v))⟫
    rw [J.up.norm_map,J.push_apply,J.adj,J.cancel]
    exact hl _
  intro x hx
  rw [J.push_apply,J.adj]
  exact (hb _ hx).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) (J.bound x) 2) h.nn)

theorem Level.compare (h : Level R k t) (h' : Level S k u) : t-u ≤ ‖R-S‖ := by
  obtain ⟨A,ha,hl⟩ := h.lower
  obtain ⟨B,hb⟩ := h'.upper
  have hk : LinearMap.ker (B.comp A) ≠ ⊥ := LinearMap.ker_ne_bot_of_finrank_lt (by simp)
  obtain ⟨v,hv,hz⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hk
  have hp : 0 < ‖A v‖ := norm_pos_iff.mpr ((map_ne_zero_iff _ ha).mpr hz)
  have he := (real_inner_le_norm (A v) ((R-S) (A v))).trans
    (mul_le_mul_of_nonneg_left ((R-S).le_opNorm _) hp.le)
  rw [ContinuousLinearMap.sub_apply,inner_sub_right] at he
  apply le_of_mul_le_mul_right _ (pow_pos hp 2)
  linarith only [he,hl v,hb (A v) (LinearMap.mem_ker.mp hv)]

theorem Level.lipschitz (h : Level R k t) (h' : Level S k u) : |t-u| ≤ ‖R-S‖ := by
  rw [abs_le]
  refine ⟨?_,h.compare h'⟩
  have hh := h'.compare h
  rw [norm_sub_rev] at hh
  linarith

/-- Ordered nonnegative energy, using the resolvent at −1. For the
underlying real Hilbert space use k = 2j at complex index j. -/
def Eigenvalue (R : H →L[ℝ] H) (k : ℕ) (E : ℝ) := 0 ≤ E ∧ Level R k ((1+E)⁻¹)

theorem eigenvalue_limit {X : ℕ → Type*} [∀ j, NormedAddCommGroup (X j)]
    [∀ j, InnerProductSpace ℝ (X j)] (J : ∀ j, Identification H (X j))
    {Q : ∀ j, X j →L[ℝ] X j} {E : ℝ} {e : ℕ → ℝ}
    (h : Tendsto (fun j ↦ ‖Q j - (J j).push R‖) atTop (𝓝 0))
    (a : Eigenvalue R k E) (b : ∀ j, Eigenvalue (Q j) k (e j)) : Tendsto e atTop (𝓝 E) := by
  have h₁ : Tendsto (fun j ↦ (1+e j)⁻¹) atTop (𝓝 ((1+E)⁻¹)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    apply squeeze_zero (fun _ ↦ norm_nonneg _) _ h
    intro j
    rw [Real.norm_eq_abs]
    exact (b j).2.lipschitz (a.2.push (J j))
  have hp := a.1
  simpa only [inv_inv,add_sub_cancel_left] using (h₁.inv₀ (by positivity)).sub_const 1

end Laughlin.Forms
