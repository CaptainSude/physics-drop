import Laughlin.RemoteStars

/-!
# Above six particles

For m = n+1 > 6 the two tail exponents are 2n and 2−m/3. The constants
depend on m and on the uniform comparison constant, independently of k.
-/
noncomputable section
open MeasureTheory Real Filter Set
namespace Laughlin.Tracer.Concentration

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
  {d : X → X → ℝ} {n : ℕ} {L : ℕ → ℝ}
  {W : ℕ → (Fin (n+1) → X) → ℝ} {A : ℝ}

theorem largeCost_nn (n : ℕ) : 0 ≤ largeCost n := by
  unfold largeCost outerCost
  have h (a : ℝ) : 0 ≤ ∑' j : ℕ, exp (j*(2-a)) := tsum_nonneg (fun _ ↦ (exp_pos _).le)
  have h' := h (exponent (n+1))
  positivity

def tailCost (n : ℕ) (A : ℝ) :=
  A * largeCost n * singular (exponent (n+1)-2) (1/2) / lowerCost n A

theorem tailCost_nn (n : ℕ) (h : 1 ≤ A) : 0 ≤ tailCost n A :=
  div_nonneg (mul_nonneg (mul_nonneg (zero_le_one.trans h) (largeCost_nn n))
    (singular_pos _ _).le) (lowerCost_pos _ h).le

variable (G : SphereArea μ d) (H : Magnetic L (matrix d) W A) (hm : ∀ k, Measurable (W k))
  (hn : 6 < n+1)
include G H hm hn

theorem event_mass (k : ℕ) {R : ℝ} (hR : 0 < R) {E : Set (Fin (n+1) → X)}
    (he : MeasurableSet E)
    (h : ∀ x ∈ E, ∀ i, ∃ j : Fin n,
      R*exp (-L k) ≤ d (x i) (x (i.succAbove j)) + exp (-L k)) :
    (∫ x in E, W k x ∂configMeasure μ (n+1)) ≤
      A * (largeCost n * singular (exponent (n+1)-2) R * scale n (exp (-L k))) := by
  have ha := zero_le_one.trans H.constant
  have hcov := cover_integral G hn (exp_pos (-L k)) hR
  have hi := hcov.1.const_mul A
  have he' := setIntegral_mono_on (finite G H hm k).integrableOn hi.integrableOn he
    (fun x hx ↦ (H.upper k x).trans (mul_le_mul_of_nonneg_left
      (cover_bound G (exp_pos _) hR (h x hx)) ha))
  have hb := he'.trans (setIntegral_le_integral hi
    (Eventually.of_forall fun _ ↦ mul_nonneg ha (cover_nn _ _ _ _ _)))
  rw [integral_const_mul] at hb
  exact hb.trans (mul_le_mul_of_nonneg_left hcov.2 ha)

theorem mass_upper (k : ℕ) :
    (∫ x, W k x ∂configMeasure μ (n+1)) ≤ A * largeCost n * scale n (exp (-L k)) := by
  have h := event_mass G H hm hn k zero_lt_one MeasurableSet.univ
    (fun x _ i ↦ ⟨⟨0, by omega⟩, by rw [one_mul]; exact le_add_of_nonneg_left ((G.area _).nn _)⟩)
  simpa only [setIntegral_univ, singular_one, mul_one, mul_assoc] using h

theorem large_mass (k : ℕ) {M : ℝ} (hM : 0 < M) :
    (∫ x in {x | M*exp (-L k) < size d x}, W k x ∂configMeasure μ (n+1)) ≤
      A * largeCost n * singular (exponent (n+1)-2) (1/2) *
      M^((2:ℝ)-exponent (n+1)) * scale n (exp (-L k)) := by
  have h := event_mass G H hm hn k (show 0 < (1/2)*M by positivity)
    (measurableSet_lt (measurable_const (a := M*exp (-L k))) (G.meas_size n))
  have he : 0 ≤ 1/2 * M * exp (-L k) := by positivity
  rw [singular_mul _ (by norm_num) hM, singular_rpow _ hM, neg_sub] at h
  refine le_trans (h ?_) (le_of_eq (by ring))
  intro x hx i
  have hx' : 2 * (1/2 * M * exp (-L k)) < size d x := by
    rw [show 2 * (1/2 * M * exp (-L k)) = M * exp (-L k) by ring]
    exact hx
  obtain ⟨j,hj⟩ := G.remote he hx' i
  exact ⟨j,hj.le.trans (le_add_of_nonneg_right (exp_pos _).le)⟩

theorem large_probability (k : ℕ) {M : ℝ} (hM : 0 < M) :
    probability (configMeasure μ (n+1)) (W k) {x | M*exp (-L k) < size d x} ≤
      tailCost n A * M^((2:ℝ)-exponent (n+1)) := by
  rw [tailCost, div_mul_eq_mul_div]
  have ha := zero_le_one.trans H.constant
  exact fraction (mul_nonneg (mul_nonneg (mul_nonneg ha (largeCost_nn _))
    (singular_pos _ _).le) (Real.rpow_nonneg hM.le _))
    (lowerCost_pos _ H.constant) (scale_pos _ (exp_pos _))
    (large_mass G H hm hn k hM) (mass_lower G H hm k)

/-- Uniform two-sided bounds in magnetic units. -/
theorem concentrated :
    ∃ C : ℝ, 0 < C ∧ ∀ k,
      (∀ M : ℝ, 1 ≤ M →
        probability (configMeasure μ (n+1)) (W k) {x | M*exp (-L k) < size d x} ≤
          C * M^((2:ℝ)-↑(n+1)/3)) ∧
      (∀ b : ℝ, 0 < b → b ≤ 1 →
        probability (configMeasure μ (n+1)) (W k) {x | size d x < b*exp (-L k)} ≤
          C * b^(2*n)) := by
  have h₁ := lowerCost_pos n H.constant
  have h₂ := zero_lt_one.trans_le H.constant
  refine ⟨max (tailCost n A) (A/lowerCost n A),
    (div_pos h₂ h₁).trans_le (le_max_right _ _), fun k ↦ ⟨?_,?_⟩⟩
  · intro M hM
    have hM' := zero_lt_one.trans_le hM
    exact (large_probability G H hm hn k hM').trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hM'.le _))
  · intro b hb hb'
    exact (small_probability G H hm k hb hb').trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))

end Laughlin.Tracer.Concentration

