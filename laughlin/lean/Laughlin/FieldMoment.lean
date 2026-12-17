import Laughlin.AreaLight
import Laughlin.SquareRemoval

/-! # The first moment bound also holds after adding auxiliary orbitals -/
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

variable {p : I → Prop}
namespace FieldEquation
include D

theorem local_bound (L : Op (Op E)) (x : X) {M : ℝ} (hm : 0 ≤ M)
    (h : ∀ y, ‖L (D.term y)‖ ≤ M * exp (-O.d (D.site y) x)) :
    ‖L (∫ y, D.term y ∂ν)‖ ≤ M*C := by
  rw [← L.integral_comp_comm D.total]
  apply (norm_integral_le_of_norm_le ((D.kernel x).const_mul M) (Filter.Eventually.of_forall h)).trans
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left (D.area x) hm

theorem derivative (i : I) : ‖minus (hamiltonian S) (O.f i)‖ ≤ 4*C*C := by
  have h := O.pos
  rw [D.identity]
  apply D.local_bound (minusRight (O.f i)) (O.center i) (by positivity : 0 ≤ 4*C)
  intro y
  have he (k) (hk : O.center k = D.site y) :
      ‖plus (O.f k) (O.f i)‖ ≤ C*exp (-O.d (D.site y) (O.center i)) := by
    rw [← hk]
    apply (O.overlap k i).trans
    exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith [O.nn (O.center k) (O.center i)])) h.le
  rw [mul_assoc]
  exact (D.localTerm y).comm (by positivity) (fun k _ ↦ O.norm k) he

theorem first_moment (j k : I) :
    ‖minus (hamiltonian S) (O.f j * O.f k)‖ ≤ 8*C^2 := by
  rw [swap]
  apply (comm_bound (O.norm j) (O.norm k)
    ((swap ..).trans_le (D.derivative j)) ((swap ..).trans_le (D.derivative k))).trans_eq
  ring

theorem moment (h : Packet O p d r B) {w : E} (hw : w ∈ F) (hu : ‖w‖ = 1) :
    ‖S.generator (B w)‖ ≤ r * (8*C^2) := by
  have he : S.generator (B w) = minus (hamiltonian S) B w := by
    rw [minus,ContinuousLinearMap.sub_apply,ContinuousLinearMap.mul_apply,
      ContinuousLinearMap.mul_apply,ham_apply,ham_apply,S.generator_ground hw,map_zero,sub_zero]
  rw [he]
  clear he
  apply ((minus _ B).le_opNorm w).trans
  rw [hu,mul_one]
  induction h with
  | one j k a _ _ =>
    rw [smul_right,norm_smul,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (D.first_moment j k) (abs_nonneg _)
  | add _ _ hb hc =>
    rw [add_right,add_mul]
    exact (norm_add_le ..).trans (add_le_add hb hc)

end FieldEquation

def Protects (L : Reach O) (p : I → Prop) :=
  ∀ d j, remote O p d j → d ≤ L.d (O.center j)

include D h in
theorem Local.tame (hp : Protects L p) : Split.Tame O p 1 A := by
  refine ⟨h.contraction,h.linear,?_⟩
  intro d j hj t
  rw [one_mul,swap]
  apply (h.propagate D j t).trans
  have hc := O.pos
  unfold Split.spread cone
  apply le_trans _ (le_mul_of_one_le_left (by positivity) (show (1:ℝ) ≤ 4 by norm_num))
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (neg_le_neg (hp _ _ hj))) (by positivity)

end Laughlin.Bulk

