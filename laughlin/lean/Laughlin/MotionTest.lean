import Laughlin.PinGerm

/-!
# From differentiating an experiment to a sum of local tests

The Hamiltonian is a fixed operator plus the sum of individual pin
occupations. All state and measurement identities are needed only
near the time under consideration.
-/
noncomputable section
namespace Laughlin.Lab
open Dynamics Transport Finset Filter
open scoped Topology RealInnerProductSpace
variable {E α β : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Fintype α] [Zero α] [Fintype β] [Zero β]
  {n m : ℕ} {K r t : ℝ} {s : Scale} {L : Lab E α β n m K}
  {f : ℝ → ℝ}

structure MotionTest (L : Lab E α β n m K) (s : Scale) (r : ℝ) (f : ℝ → ℝ) (t : ℝ) where
  H : Transport.Op E
  pin : Fin m → ℝ → Transport.Op E
  W : Fin m → Transport.Op E
  w : ℝ → E
  O : Transport.Op E
  observable : L.Observable O.toLinearMap
  initial : w t = L.sector.w
  origin : H + ∑ i, pin i t = hamiltonian L.pinned
  regular : DifferentiableAt ℝ w t
  unit : ∀ᶠ u in 𝓝 t, ‖w u‖ = 1
  ground : ∀ᶠ u in 𝓝 t, (H + ∑ i, pin i u) (w u) = 0
  measure : ∀ᶠ u in 𝓝 t, f u = ⟪w u,O (w u)⟫
  pins : ∀ i, PinGerm (L.M.survivors univ) (pin i) (W i) t
  support : ∀ i, W i = 0 ∨ ∃ d v, 1 ≤ d ∧ r ≤ s.B*d ∧ v ≤ s.B^2*d^2 ∧
    L.moving d v O.toLinearMap (W i).toLinearMap

namespace MotionTest
variable (P : L.MotionTest s r f t)

theorem equation :
    L.pinned.generator (deriv P.w t) + ∑ i, (P.W i).toLinearMap L.sector.w = 0 := by
  have h := ((HasDerivAt.fun_sum (u := univ) (fun i _ ↦ (P.pins i).diff)).const_add P.H).clm_apply
    P.regular.hasDerivAt
  have he := h.unique ((hasDerivAt_const t 0).congr_of_eventuallyEq P.ground)
  rw [P.initial,ContinuousLinearMap.sum_apply,P.origin,ham_apply,add_comm] at he
  exact he

theorem normalized : ⟪L.sector.w,deriv P.w t⟫ = 0 := by
  have he : (fun u ↦ ⟪P.w u,P.w u⟫) =ᶠ[𝓝 t] fun _ ↦ 1 := by
    filter_upwards [P.unit] with u h
    rw [real_inner_self_eq_norm_sq,h,one_pow]
  have h := (inner_deriv P.regular.hasDerivAt P.regular.hasDerivAt).unique
    ((hasDerivAt_const t 1).congr_of_eventuallyEq he)
  rw [P.initial,real_inner_comm L.sector.w] at h
  linarith only [h]

theorem derivative :
    HasDerivAt f (change P.O.toLinearMap L.sector.w (deriv P.w t)) t := by
  have hd := P.regular.hasDerivAt
  have h := inner_deriv hd (P.O.hasFDerivAt.comp_hasDerivAt t hd)
  apply HasDerivAt.congr_of_eventuallyEq _ P.measure
  apply h.congr_deriv
  simp only [Function.comp_apply,P.initial,change,ContinuousLinearMap.coe_coe,add_comm]

variable (hg : L.pinned.band (Electronic.threshold K m))
include P hg

theorem driven : Driven L.tests s m r (deriv f t) := by
  let g i := -L.pinned.reduced (P.W i L.sector.w)
  refine ⟨fun i ↦ change P.O.toLinearMap L.sector.w (g i),?_,?_⟩
  · exact P.derivative.deriv.trans (P.observable.split (W := fun i ↦ (P.W i).toLinearMap)
      hg P.normalized P.equation)
  intro i
  rcases P.support i with h|⟨d,v,hd,hr,hv,hm⟩
  · left
    have h0 : L.pinned.reduced 0 = 0 := by simp [Resolution.reduced]
    simp [g,h,h0,change]
  refine Or.inr ⟨d,v,hd,hr,hv,P.O.toLinearMap,(P.W i).toLinearMap,g i,hm,?_,rfl⟩
  exact L.pinned.solve hg (Electronic.threshold_pos L.M.one_le)
    ((P.pins i).orthogonal L.sector.ground)

theorem measured : HasDerivAt f (deriv f t) t ∧ Driven L.tests s m r (deriv f t) :=
  ⟨P.derivative.differentiableAt.hasDerivAt,P.driven hg⟩

end MotionTest
end Laughlin.Lab
