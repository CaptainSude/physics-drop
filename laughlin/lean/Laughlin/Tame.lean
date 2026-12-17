import Laughlin.SeriesError

/-!
# Locality measured by remote field commutators

This class allows arbitrary products and is stable under the resolvent
of the Heisenberg generator. An operator need not be self-adjoint.
-/
noncomputable section
namespace Laughlin.Split
open Transport Real Finset
open scoped RealInnerProductSpace
variable {E α : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Fintype α] [Zero α]
  {H : E → ℝ} {F : Submodule ℝ E} {S : Resolution α H F}
  {U : Flow S} {r v g a : ℝ} {A B W : Op E} {w z : E}
variable {I X Y : Type*} {C d b : ℝ} {O : Orbitals U I X C} {p : I → Prop}
  [MeasurableSpace Y] {ν : MeasureTheory.Measure Y}

def spread (C d t : ℝ) := 4 * cone C d t

structure Tame (O : Orbitals U I X C) (p : I → Prop) (a : ℝ) (A : Op E) : Prop where
  norm : ‖A‖ ≤ a
  complex : U.J * A = A * U.J
  comm : ∀ d j, remote O p d j → ∀ t, ‖minus A (U.τ t (O.f j))‖ ≤ a * spread C d t

namespace Tame
variable (h : Tame O p a A) (k : Tame O p b B)

theorem spread_nn (hc : 0 ≤ C) (d t) : 0 ≤ spread C d t :=
  mul_nonneg (by norm_num) (cone_nn hc d t)

theorem blend (T : Interaction O ν) (h : Blend O p A) : Tame O p 1 A := by
  refine ⟨h.norm,h.complex,fun d j hj t ↦ ?_⟩
  rw [one_mul]
  exact h.linear (fun B hb ↦ T.even_odd hb j hj t)

theorem zero (O : Orbitals U I X C) (p) : Tame O p 0 0 := by
  constructor <;> simp [minus]

theorem unit (O : Orbitals U I X C) (p) : Tame O p 1 1 := by
  refine ⟨ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun x ↦ by simp),by simp,fun d _ _ t ↦ ?_⟩
  simpa [minus] using spread_nn O.pos.le d t

theorem rotation (O : Orbitals U I X C) (p) : Tame O p 1 U.J := by
  refine ⟨?_,rfl,fun d j _ t ↦ ?_⟩
  · apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro x; rw [U.norm_J,one_mul]
  simpa [minus,U.commutes (O.complex j)] using spread_nn O.pos.le d t

include h

theorem nn : 0 ≤ a := (norm_nonneg _).trans h.norm

theorem enlarge (e : a ≤ b) : Tame O p b A :=
  ⟨h.norm.trans e,h.complex,fun d j hj t ↦ (h.comm d j hj t).trans
    (mul_le_mul_of_nonneg_right e (spread_nn O.pos.le d t))⟩

theorem scale (r : ℝ) : Tame O p (|r| *a) (r • A) := by
  refine ⟨?_,?_,fun d j hj t ↦ ?_⟩
  · rw [norm_smul,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left h.norm (abs_nonneg _)
  · apply sub_eq_zero.mp
    rw [show U.J * _ - _ * U.J = _ from smul_right r U.J A,minus,h.complex,sub_self,smul_zero]
  rw [smul_left,norm_smul,Real.norm_eq_abs,mul_assoc]
  exact mul_le_mul_of_nonneg_left (h.comm d j hj t) (abs_nonneg _)

include k

theorem add : Tame O p (a+b) (A+B) := by
  refine ⟨(norm_add_le ..).trans (add_le_add h.norm k.norm),
    by rw [mul_add,add_mul,h.complex,k.complex],fun d j hj t ↦ ?_⟩
  rw [show ∀ D, minus (A+B) D = minus A D + minus B D from
    fun D ↦ by unfold minus; noncomm_ring,add_mul]
  exact (norm_add_le ..).trans (add_le_add (h.comm d j hj t) (k.comm d j hj t))

theorem mul : Tame O p (2*a*b) (A*B) := by
  refine ⟨(product_bound h.norm k.norm).trans ?_,
    by rw [← mul_assoc,h.complex,mul_assoc,k.complex,mul_assoc],
    fun d j hj t ↦ (comm_bound h.norm k.norm (h.comm d j hj t) (k.comm d j hj t)).trans_eq ?_⟩
  · linarith only [mul_nonneg h.nn k.nn]
  ring

end Tame
end Laughlin.Split
