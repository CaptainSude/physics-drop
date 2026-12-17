import Laughlin.AreaSlope

/-! # A field cone for arbitrary bounded local measurements -/
noncomputable section
namespace Laughlin.Bulk
open Transport MeasureTheory Real Finset
open scoped RealInnerProductSpace
variable {E α I X Y : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Fintype α] [Zero α]
  {H : E → ℝ} {F : Submodule ℝ E} {S : Resolution α H F}
  {C c d g r t s v a b : ℝ} {U : Flow S} {O : Orbitals U I X C}
  [MeasurableSpace Y] {ν : Measure Y} {J K A B W : Op E}

variable {L P : Reach O} (D : FieldEquation O ν) (h : Local L A)

namespace Local
include h D

theorem growth {b : ℝ} (hb : |b| = 1) :
    Growth (fun i t ↦ attack O A i (b*t)) (fun i t ↦ b • rate O A i (b*t))
      (fun i ↦ exp (-L.d (O.center i))) (12*C^2) C := by
  have hc := O.pos
  refine ⟨fun _ ↦ exp_pos _,by positivity,hc.le,?_,?_,?_,?_⟩
  · intro i
    rw [mul_zero,attack,U.start]; exact h.comm i
  · obtain ⟨R,hR⟩ := L.finite
    refine ⟨2*exp R,by positivity,fun i t _ ↦ (h.crude i _).trans ?_⟩
    rw [mul_assoc,← exp_add]
    apply le_mul_of_one_le_right (by norm_num)
    exact one_le_exp (by linarith only [hR (O.center i)])
  · intro i t
    have he : HasDerivAt (fun x ↦ b*x) b t := by simpa using (hasDerivAt_id' t).const_mul b
    have hf := U.evolve (O.complex i) (b*t)
    exact ((hf.mul_const A).fun_sub (hf.const_mul A)).scomp t he
  intro t _ a ha h₀ i
  rw [norm_smul,Real.norm_eq_abs,hb,one_mul]
  exact h.slope D _ ha h₀ i

theorem propagate (i : I) (t : ℝ) :
    ‖minus (U.τ t (O.f i)) A‖ ≤ cone C (L.d (O.center i)) t := by
  unfold cone speed
  rcases le_total 0 t with ht|ht
  · simpa only [one_mul,abs_of_nonneg ht,attack] using
      (h.growth D (b:=1) (by norm_num)).propagate i t ht
  simpa only [neg_one_mul,neg_neg,show |t| = -t from abs_of_nonpos ht,attack] using
    (h.growth D (b:=-1) (by norm_num)).propagate i (-t) (neg_nonneg.mpr ht)

end Local
end Laughlin.Bulk

