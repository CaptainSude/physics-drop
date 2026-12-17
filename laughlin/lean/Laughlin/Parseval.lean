import Laughlin.RadialMoments

/-! # Exact norm formula in the product of spin charts -/
noncomputable section
namespace Laughlin.Rim
open Chart Finset MeasureTheory
open scoped ComplexConjugate

variable {μ : Measure ℂ} {q i j n m : ℕ}

def weight (q : ℕ) (e : Index n) := ∏ i, (q.choose (e i) : ℝ)⁻¹

variable [IsProbabilityMeasure μ] {e f : Index n}

theorem Moments.mixed (M : Moments μ q) (he : ∀ i, e i ≤ q) (hf : ∀ i, f i ≤ q) :
    Integrable (fun z ↦ power e z * conj (power f z)) (Tracer.configMeasure μ n) ∧
      (∫ z, power e z * conj (power f z) ∂Tracer.configMeasure μ n) =
        ∏ i, ∫ x, cross (e i) (f i) x ∂μ := by
  have hp (z : Config n) : power e z * conj (power f z) = ∏ i, cross (e i) (f i) (z i) := by
    rw [power,power,map_prod,← prod_mul_distrib]; rfl
  simp_rw [hp]
  exact ⟨Integrable.fintype_prod (μ := fun _ ↦ μ) (f := fun i ↦ cross (e i) (f i))
    (fun i ↦ M.cross_int (he i) (hf i)),
    integral_fintype_prod_eq_prod (μ := fun _ ↦ μ) (fun i ↦ cross (e i) (f i))⟩

theorem Moments.diagonal (M : Moments μ q) (h : Radial μ)
    (he : ∀ i, e i ≤ q) (hf : ∀ i, f i ≤ q) :
    (∫ z, power e z * conj (power f z) ∂Tracer.configMeasure μ n) =
      if e = f then (weight q e : ℂ) else 0 := by
  rw [(M.mixed he hf).2]
  split
  · next h =>
      subst f
      rw [weight,Complex.ofReal_prod]
      refine prod_congr rfl fun i _ ↦ ?_
      simp_rw [cross_self,integral_complex_ofReal,M.moment _ (he i)]
  next hn =>
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hn
    exact prod_eq_zero (mem_univ i) (h.off (he _) (hf _) hi)

variable {ι : Type*} {s : Finset ι} {b : ι → Index n}

theorem parseval (M : Moments μ q) (h : Radial μ)
    (cap : ∀ i ∈ s, ∀ l, b i l ≤ q) (unique : Set.InjOn b s) (u : ι → ℂ) :
    (∫ z, ‖∑ i ∈ s, u i * power (b i) z‖^2 ∂Tracer.configMeasure μ n) =
      ∑ i ∈ s, ‖u i‖^2 * weight q (b i) := by
  classical
  let G := fun i j (z : Config n) ↦
    (u i * conj (u j)) * (power (b i) z * conj (power (b j) z))
  have he (z : Config n) : (↑(‖∑ i ∈ s, u i * power (b i) z‖^2):ℂ) =
      ∑ i ∈ s, ∑ j ∈ s, G i j z := by
    rw [Complex.sq_norm,← Complex.mul_conj,map_sum,sum_mul]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [mul_sum]
    exact sum_congr rfl fun j _ ↦ by rw [map_mul]; unfold G; ring
  have hi (i) (h' : i ∈ s) (j) (hj : j ∈ s) :
      Integrable (G i j) (Tracer.configMeasure μ n) :=
    ((M.mixed (cap _ h') (cap _ hj)).1).const_mul _
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal,Complex.ofReal_sum]
  simp_rw [he]
  rw [integral_finset_sum _ (fun i hi' ↦ integrable_finset_sum _ (hi i hi'))]
  refine sum_congr rfl fun i hi' ↦ ?_
  rw [integral_finset_sum _ (hi i hi'),sum_eq_single_of_mem i hi']
  · unfold G
    rw [integral_const_mul,M.diagonal h (cap _ hi') (cap _ hi'),if_pos rfl,
      Complex.mul_conj,Complex.sq_norm,Complex.ofReal_mul]
  intro j hj hn
  have hne : b i ≠ b j := fun he' ↦ hn (unique hj hi' he'.symm)
  simp only [G,integral_const_mul,M.diagonal h (cap _ hi') (cap _ hj),if_neg hne,mul_zero]

end Laughlin.Rim
