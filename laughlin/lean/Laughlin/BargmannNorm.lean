import Laughlin.Bargmann

/-! # Polarized Parseval identity with factorial weights -/
noncomputable section
namespace Laughlin.Rim
open Chart MeasureTheory Real Finset Filter
open scoped ComplexConjugate Topology ENNReal
variable {n m q i j : ℕ}

theorem plane_cross (i j : ℕ) : Integrable (cross i j) plane := by
  have hm : Continuous (cross i j) := by unfold cross; fun_prop
  refine ((plane_finite i).add (plane_finite j)).mono' hm.aestronglyMeasurable (ae_of_all _ ?_)
  intro z
  simp only [cross,norm_mul,norm_pow,RCLike.norm_conj,
    Pi.add_apply,Nat.mul_comm 2 i,Nat.mul_comm 2 j,pow_mul]
  nlinarith only [sq_nonneg (‖z‖^i-‖z‖^j),sq_nonneg (‖z‖^i),sq_nonneg (‖z‖^j)]

variable {e f : Index n}

theorem plane_mixed :
    Integrable (fun z ↦ power e z * conj (power f z)) (Tracer.configMeasure plane n) ∧
      (∫ z, power e z * conj (power f z) ∂Tracer.configMeasure plane n) =
        ∏ i, ∫ x, cross (e i) (f i) x ∂plane := by
  have hp (z : Config n) : power e z * conj (power f z) = ∏ i, cross (e i) (f i) (z i) := by
    rw [power,power,map_prod,← prod_mul_distrib]; rfl
  simp_rw [hp]
  exact ⟨Integrable.fintype_prod (μ := fun _ ↦ plane) (f := fun i ↦ cross (e i) (f i))
    (fun i ↦ plane_cross (e i) (f i)),
    integral_fintype_prod_eq_prod (μ := fun _ ↦ plane) (fun i ↦ cross (e i) (f i))⟩

theorem plane_diagonal
   :
    (∫ z, power e z * conj (power f z) ∂Tracer.configMeasure plane n) =
      if e = f then (volume flat e : ℂ) else 0 := by
  rw [(plane_mixed (e := e) (f := f)).2]
  split
  · next h =>
      subst f
      rw [volume,Complex.ofReal_prod]
      refine prod_congr rfl fun i _ ↦ ?_
      simp_rw [cross_self,integral_complex_ofReal,plane_moment]
  next hn =>
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hn
    exact prod_eq_zero (mem_univ i) (plane_radial.off (Nat.le_max_left _ _) (Nat.le_max_right _ _) hi)

variable {ι : Type*} {s : Finset ι} {b : ι → Index n}

theorem plane_parseval
    (unique : Set.InjOn b s) (u : ι → ℂ) :
    (∫ z, ‖∑ i ∈ s, u i * power (b i) z‖^2 ∂Tracer.configMeasure plane n) =
      ∑ i ∈ s, ‖u i‖^2 * volume flat (b i) := by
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
      Integrable (G i j) (Tracer.configMeasure plane n) :=
    ((plane_mixed (e := b i) (f := b j)).1).const_mul _
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal,Complex.ofReal_sum]
  simp_rw [he]
  rw [integral_finset_sum _ (fun i hi' ↦ integrable_finset_sum _ (hi i hi'))]
  refine sum_congr rfl fun i hi' ↦ ?_
  rw [integral_finset_sum _ (hi i hi'),sum_eq_single_of_mem i hi']
  · unfold G
    rw [integral_const_mul,plane_diagonal (e := b i) (f := b i),if_pos rfl,
      Complex.mul_conj,Complex.sq_norm,Complex.ofReal_mul]
  intro j hj hn
  have hne : b i ≠ b j := fun he' ↦ hn (unique hj hi' he'.symm)
  simp only [G,integral_const_mul,plane_diagonal (e := b i) (f := b j),if_neg hne,mul_zero]

end Laughlin.Rim

