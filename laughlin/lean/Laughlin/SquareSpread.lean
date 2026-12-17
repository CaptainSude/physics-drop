import Laughlin.ProbeSquare

/-! # Bounds for the two commutators in a removal comparison -/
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

namespace Tame
variable (ha : Tame O p a A)
include ha

theorem ring_bound {c : Op E} (hb : Annulus O p d r c) :
    ‖minus A c‖ ≤ r * (a * (8*C*exp (-d))) := by
  induction hb with
  | one j t hj =>
    rw [smul_right,norm_smul,Real.norm_eq_abs]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    have he := ha.comm d j hj 0
    rw [U.start,spread,cone,abs_zero,mul_zero,exp_zero] at he
    exact he.trans_eq (by ring)
  | add _ _ hb hc =>
    rw [add_right,add_mul]
    exact (norm_add_le ..).trans (add_le_add hb hc)

theorem square_bound (hb : Annulus O p d 1 B) (hc : Annulus O p d 1 W)
    (hs : ∀ x y, ⟪x,B y⟫ = ⟪W x,y⟫) :
    ‖minus (gram A) B‖ ≤ (2*a*a) * (8*C*exp (-d)) := by
  have he : ∀ x y, ⟪x,W y⟫ = ⟪B x,y⟫ := by
    intro x y
    rw [real_inner_comm,← hs,real_inner_comm y]
  apply comm_gram ha.norm he
  · simpa using ha.ring_bound hc
  simpa using ha.ring_bound hb

theorem packet (hb : Packet O p d r B) (t : ℝ) :
    ‖minus A (U.τ t B)‖ ≤ r * (a * (8 * cone C d t)) := by
  induction hb with
  | one i j x hi hj =>
    rw [U.smul,smul_right,norm_smul,Real.norm_eq_abs,U.multiply,swap]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    have he (k) (hk : remote O p d k) : ‖minus (U.τ t (O.f k)) A‖ ≤ a * spread C d t :=
      (swap ..).le.trans (ha.comm _ _ hk _)
    apply (comm_bound ((U.contraction _ _).trans (O.norm i))
      ((U.contraction _ _).trans (O.norm j)) (he i hi) (he j hj)).trans_eq
    unfold spread; ring
  | add _ _ hb hc =>
    rw [U.add,add_right,add_mul]
    exact (norm_add_le ..).trans (add_le_add hb hc)

theorem propagate (hb : Packet O p d 1 B) (hs : Herm B) (t : ℝ) :
    ‖minus (gram A) (U.τ t B)‖ ≤
    ((envelope O.large).C*(2*a*a))*exp (-(envelope O.large).κ*d)*exp ((envelope O.large).v*|t|) := by
  have he := ha.packet hb t
  rw [one_mul] at he
  apply (comm_gram ha.norm (evolved U hs t) he he).trans
  have ht := signal_cost O.large (by nlinarith only [sq_nonneg a] : 0 ≤ 2*a*a) d t
  have nn := (norm_nonneg _).trans (comm_gram ha.norm (evolved U hs t) he he)
  apply le_trans _ ht
  apply le_trans (le_mul_of_one_le_left nn O.large)
  apply mul_le_mul_of_nonneg_left _ O.pos.le
  exact mul_le_mul_of_nonneg_right
    (le_mul_of_one_le_left (by nlinarith only [sq_nonneg a] : 0 ≤ 2*a*a) O.large)
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 8) (cone_nn O.pos.le d t))

end Tame
end Laughlin.Split
