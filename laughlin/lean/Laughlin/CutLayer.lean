import Laughlin.CutMotion

/-! # Local parts of a number-conserving Hamiltonian -/
noncomputable section
namespace Laughlin.Bulk
open Transport MeasureTheory Real Finset
open scoped RealInnerProductSpace
variable {E α I X Y : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Fintype α] [Zero α]
  {H : E → ℝ} {F : Submodule ℝ E} {S : Resolution α H F}
  {C c d g r t s v a b : ℝ} {U : Flow S} {O : Orbitals U I X C}
  [MeasurableSpace Y] {ν : Measure Y} {J K A B W : Op E}

open Split
variable {L R : Reach O} {Z : Type*} [MeasurableSpace Z]
  {ρ : Measure Z} {M : ℝ} (D : FieldEquation O ν)

theorem Local.backward (h : Local L A) (D : FieldEquation O ν) (i : I) (t : ℝ) :
    ‖minus (O.f i) (U.τ t A)‖ ≤ cone C (L.d (O.center i)) t := by
  have he := double_time U A (O.f i) t 0
  rw [U.start,zero_sub,swap,swap A (U.τ (-t) (O.f i))] at he
  exact he.trans ((h.propagate D i (-t)).trans_eq (by unfold cone; rw [abs_neg]))

theorem even_word {f : I → Prop} (h : Word O.f f B) (ha : 0 ≤ a)
    (he : ∀ i, f i → ‖minus (O.f i) A‖ ≤ a) : ‖minus B A‖ ≤ 4*a := by
  have hh i j hi hj : ‖minus (O.f i * O.f j) A‖ ≤ 2*a :=
    (comm_bound (O.norm i) (O.norm j) (he i hi) (he j hj)).trans_eq (by ring)
  have hn i j : ‖O.f i * O.f j‖ ≤ 1 :=
    (product_bound (O.norm i) (O.norm j)).trans_eq (one_mul _)
  cases h with
  | @two i j hi hj => linarith only [ha,hh i j hi hj]
  | @four i j k l hi hj hk hl =>
    exact (comm_bound (hn i j) (hn k l) (hh i j hi hj) (hh k l hk hl)).trans_eq (by ring)

/-- One region of the sphere with the terms based there, including the
negative lowest-Landau-level number operator. The area weight is always
measured from the smaller support L. -/
structure Layer (L : Reach O) (ρ : Measure Z) (M : ℝ) where
  site : Z → X
  term : Z → Op E
  word : ∀ z, Word O.f (fun i ↦ O.center i = site z) (term z)
  total : Integrable term ρ
  meas : Integrable (fun z ↦ exp (-L.d (site z)/2)) ρ
  area : (∫ z, exp (-L.d (site z)/2) ∂ρ) ≤ M

namespace Layer
variable (P : Layer L ρ M)

def gen : Op E := U.J * (∫ z, P.term z ∂ρ)

theorem commutator (hb : U.J * B = B * U.J) {a : ℝ} (ha : 0 ≤ a)
    (h : ∀ z, ‖minus (P.term z) B‖ ≤ a*exp (-L.d (P.site z)/2)) :
    ‖minus P.gen B‖ ≤ a*M := by
  have hJ : ‖U.J‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro x; rw [U.norm_J,one_mul]
  rw [gen,even_rule,show minus U.J B = 0 from sub_eq_zero.mpr hb,zero_mul,add_zero]
  apply (product_bound hJ (le_refl _)).trans
  rw [one_mul]
  change ‖minusRight B (∫ z, P.term z ∂ρ)‖ ≤ _
  rw [← (minusRight B).integral_comp_comm P.total]
  apply (norm_integral_le_of_norm_le (P.meas.const_mul a) (Filter.Eventually.of_forall h)).trans
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left P.area ha

end Layer
end Laughlin.Bulk

