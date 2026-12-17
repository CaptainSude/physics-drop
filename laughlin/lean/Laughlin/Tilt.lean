import Laughlin.Hilbert

/-!
# Perturbing a column with known nullity

A small perturbation alone would allow new tiny eigenvalues. Here an
injection carries the old kernel into the new one. Projection back is
automatically onto, giving the quantitative bound in the lemma.
-/
noncomputable section
namespace Laughlin.Jets

variable {E Y : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {D T : E →ₗ[ℝ] Y} {K R δ : ℝ}

def Lower (D : E →ₗ[ℝ] Y) (K : ℝ) :=
  ∀ x, defect (LinearMap.ker D) x ≤ K * ‖D x‖

theorem Lower.weaken (h : Lower D K) (hk : K ≤ R) : Lower D R :=
  fun x ↦ (h x).trans (mul_le_mul_of_nonneg_right hk (norm_nonneg _))

theorem Lower.compare (h : Lower D K) (hk : 0 ≤ K)
    (h₁ : ∀ x, ‖D x‖ ≤ R * ‖T x‖) (h₂ : ∀ x, ‖T x‖ ≤ R * ‖D x‖) :
    Lower T (K*R) := by
  have he : LinearMap.ker D = LinearMap.ker T := by
    ext x
    simp only [LinearMap.mem_ker]
    constructor
    · intro hx
      exact norm_le_zero_iff.mp (by simpa [hx] using h₂ x)
    · intro hx
      exact norm_le_zero_iff.mp (by simpa [hx] using h₁ x)
  intro x
  rw [← he,mul_assoc]
  exact (h x).trans (mul_le_mul_of_nonneg_left (h₁ x) hk)

theorem Lower.tilt (h : Lower D K) (hk : 0 ≤ K)
    (hd : ∀ x, ‖D x - T x‖ ≤ δ * ‖x‖) (hδ : K*δ ≤ 1/2)
    (G : E ≃ₗ[ℝ] E) (hg : ∀ x, D x = 0 → T (G x) = 0) :
    Lower T (2*K) := by
  let F := LinearMap.ker D
  have h₀ (v : E) (hv : F.starProjection v = 0) : ‖v‖ ≤ 2*K * ‖T v‖ := by
    have he : defect F v = ‖v‖ := by simp [defect,hv]
    have hu : ‖v‖ ≤ K*(δ*‖v‖ + ‖T v‖) :=
      he.ge.trans ((h v).trans (mul_le_mul_of_nonneg_left
        ((norm_le_norm_sub_add _ _).trans (add_le_add (hd v) le_rfl)) hk))
    linarith only [hu,mul_le_mul_of_nonneg_right hδ (norm_nonneg v)]
  let S : F →ₗ[ℝ] F :=
    LinearMap.codRestrict F ((F.starProjection.toLinearMap.comp G.toLinearMap).domRestrict F)
      (fun x ↦ F.starProjection_apply_mem _)
  have hs : Function.Injective S := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro w hw
    have hw' : F.starProjection (G w) = 0 := congrArg Subtype.val hw
    have hu := h₀ _ hw'
    rw [hg _ (LinearMap.mem_ker.mp w.2),norm_zero,mul_zero] at hu
    apply Subtype.ext
    apply G.injective
    rw [Submodule.coe_zero,map_zero]
    exact norm_le_zero_iff.mp hu
  intro x
  obtain ⟨w,hw⟩ := LinearMap.surjective_of_injective hs
    (⟨F.starProjection x,F.starProjection_apply_mem _⟩ : F)
  have hw' : F.starProjection (G w) = F.starProjection x := congrArg Subtype.val hw
  have hT := hg w (LinearMap.mem_ker.mp w.2)
  have hp := h₀ (x-G w) (by rw [map_sub,hw',sub_self])
  rw [map_sub,hT,sub_zero] at hp
  exact (defect_le (LinearMap.mem_ker.mpr hT) x).trans hp

theorem Lower.transport (h : Lower D K) (hk : 0 ≤ K) (hR : 0 < R)
    (G : E ≃ₗ[ℝ] E) (hx : ∀ x, ‖G x‖ ≤ R * ‖x‖)
    (hy : ∀ x, ‖D x‖ ≤ R * ‖T (G x)‖)
    (hz : ∀ x, D x = 0 → T (G x) = 0) :
    Lower T (R * K * R) := by
  intro u
  obtain ⟨x,rfl⟩ := G.surjective u
  let w := (LinearMap.ker D).starProjection x
  have hw := hz w (LinearMap.mem_ker.mp ((LinearMap.ker D).starProjection_apply_mem x))
  apply (defect_le (LinearMap.mem_ker.mpr hw) (G x)).trans
  rw [← map_sub,mul_assoc,mul_assoc]
  apply (hx _).trans
  exact mul_le_mul_of_nonneg_left ((h x).trans (mul_le_mul_of_nonneg_left (hy x) hk)) hR.le

end Laughlin.Jets

