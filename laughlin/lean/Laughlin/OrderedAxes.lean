import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Tactic.LinearCombination

/-!
# Simultaneously normalizing two embeddings

Both maps start on the same vector space. We take the eigenbasis of
T* T on the range of the first embedding, where T sends the first image
of a vector to its second image. Only the individual maps need be injective.
-/
noncomputable section
open Real Finset Module
open scoped ComplexConjugate InnerProductSpace
namespace Laughlin.Jets

variable {V E : Type*} [AddCommGroup V] [Module ℂ V]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] {n k : ℕ}

theorem diagonal_self (x : E) : ⟪x,x⟫_ℂ = (‖x‖:ℂ)^2 := inner_self_eq_norm_sq_to_K x

theorem diagonal_norm {w : Fin n → E} {a : Fin n → ℝ}
    (h : ∀ i j, ⟪w i,w j⟫_ℂ = if i = j then (a j : ℂ) else 0)
    (J : Fin k → Fin n) (hj : Function.Injective J) (x : Fin k → ℂ) :
    ‖∑ i, x i • w (J i)‖^2 = ∑ i, a (J i) * ‖x i‖^2 := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_pow,← diagonal_self,sum_inner,Complex.ofReal_sum]
  apply sum_congr rfl
  intro i _
  rw [inner_sum,sum_eq_single_of_mem i (mem_univ _)]
  · rw [inner_smul_left,inner_smul_right,h,if_pos rfl,Complex.ofReal_mul,Complex.ofReal_pow,
      ← diagonal_self,RCLike.inner_apply]
    ring
  intro j _ hji
  rw [inner_smul_left,inner_smul_right,h,if_neg (hj.ne hji.symm),mul_zero,mul_zero]

variable [FiniteDimensional ℂ E]

theorem normalize {f g : V →ₗ[ℂ] E} (hf : Function.Injective f) (hg : Function.Injective g)
    (hn : finrank ℂ V = n) :
    ∃ (v : Fin n → V) (s : Fin n → ℝ), (∀ i, 0 < s i) ∧ Antitone s ∧
    (∀ i j, ⟪f (v i), f (v j)⟫_ℂ = if i = j then 1 else 0) ∧
    (∀ i j, ⟪g (v i), g (v j)⟫_ℂ = if i = j then (((s j)^2 : ℝ) : ℂ) else 0) := by
  let U := LinearMap.range f
  let F := LinearEquiv.ofInjective f hf
  let T : U →ₗ[ℂ] E := g.comp F.symm.toLinearMap
  have ht : Function.Injective T := hg.comp F.symm.injective
  let Q := T.adjoint.comp T
  have hQ : Q.IsSymmetric := by
    intro x y
    rw [show Q x = T.adjoint (T x) by rfl,show Q y = T.adjoint (T y) by rfl,
      LinearMap.adjoint_inner_left,LinearMap.adjoint_inner_right]
  have hr : finrank ℂ U = n := (LinearMap.finrank_range_of_inj hf).trans hn
  let A := hQ.eigenvectorBasis hr
  let d := hQ.eigenvalues hr
  have ho : ∀ i j, ⟪A i,A j⟫_ℂ = if i = j then 1 else 0 :=
    orthonormal_iff_ite.mp A.orthonormal
  have he (i j) : ⟪T (A i),T (A j)⟫_ℂ = if i = j then (d j:ℂ) else 0 := by
    rw [← LinearMap.adjoint_inner_right]
    change ⟪A i,Q (A j)⟫_ℂ = _
    rw [show Q (A j) = (d j:ℂ) • A j from hQ.apply_eigenvectorBasis hr j,
      inner_smul_right,ho]
    split <;> simp
  have hd (i) : 0 < d i := by
    have hne : T (A i) ≠ 0 := fun h ↦ A.orthonormal.ne_zero i (ht (h.trans T.map_zero.symm))
    have he' := he i i
    rw [if_pos rfl,diagonal_self,← Complex.ofReal_pow] at he'
    rw [← Complex.ofReal_injective he']
    exact pow_pos (norm_pos_iff.mpr hne) _
  refine ⟨fun i ↦ F.symm (A i),fun i ↦ √(d i),fun i ↦ sqrt_pos.mpr (hd i),
    fun _ _ h ↦ sqrt_le_sqrt (hQ.eigenvalues_antitone hr h),?_,?_⟩
  · intro i j
    have e (l) : f (F.symm (A l)) = (A l : E) := congrArg Subtype.val (F.apply_symm_apply (A l))
    rw [e,e]
    exact ho i j
  intro i j
  rw [sq_sqrt (hd j).le]
  exact he i j

end Laughlin.Jets
