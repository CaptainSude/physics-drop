import Laughlin.LiebRobinson

/-!
# The local measurements

A probe contains up to four fields. The second observable is a
linear combination of occupations or transition operators, including
a differentiated pin. Its budget is the sum of absolute coefficients.
-/
noncomputable section
namespace Laughlin.Transport
open MeasureTheory Real
open scoped RealInnerProductSpace

variable {E α I X Y : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Fintype α] [Zero α]
  {H : E → ℝ} {F : Submodule ℝ E} {S : Resolution α H F}
  {C d r s : ℝ} {U : Flow S} {O : Orbitals U I X C} [MeasurableSpace Y] {ν : Measure Y}
  {p : I → Prop} {A B : Op E}

omit [FiniteDimensional ℝ E] in
theorem smul_left (a : ℝ) (A B : Op E) : minus (a • A) B = a • minus A B := by
  ext x
  simp only [minus,ContinuousLinearMap.mul_apply,ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.smul_apply,map_smul,smul_sub]

omit [FiniteDimensional ℝ E] in
theorem smul_right (a : ℝ) (A B : Op E) : minus A (a • B) = a • minus A B := by
  ext x
  simp only [minus,ContinuousLinearMap.mul_apply,ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.smul_apply,map_smul,smul_sub]

omit [FiniteDimensional ℝ E] in
theorem add_right (A B D : Op E) : minus A (B+D) = minus A B + minus A D := by
  unfold minus
  rw [mul_add,add_mul]; abel

theorem word_complex (h : Word O.f p A) : U.J * A = A * U.J := by
  have hh (i j) : U.J * (O.f i * O.f j) = (O.f i * O.f j) * U.J := by
    rw [← mul_assoc,O.complex,mul_assoc,O.complex,mul_assoc]
  cases h with
  | two _ _ => exact hh ..
  | four _ _ _ _ => rw [← mul_assoc,hh,mul_assoc,hh]; simp only [mul_assoc]

def remote (O : Orbitals U I X C) (p : I → Prop) (d : ℝ) (j : I) :=
  ∀ i, p i → d ≤ O.d (O.center j) (O.center i)

inductive Packet (O : Orbitals U I X C) (p : I → Prop) (d : ℝ) : ℝ → Op E → Prop
  | one (j k : I) (a : ℝ) : remote O p d j → remote O p d k →
      Packet O p d |a| (a • (O.f j * O.f k))
  | add {r s : ℝ} {B D : Op E} : Packet O p d r B → Packet O p d s D →
      Packet O p d (r+s) (B+D)

namespace Packet

theorem complex (h : Packet O p d r B) : U.J * B = B * U.J := by
  induction h with
  | one j k a _ _ =>
    apply sub_eq_zero.mp
    rw [show U.J * _ - _ * U.J = _ from smul_right a U.J (O.f j * O.f k),
      minus,word_complex (O := O) (Word.two (p := fun _ ↦ True) (i := j) (j := k) trivial trivial),
      sub_self,smul_zero]
  | add _ _ hb hc => rw [mul_add,add_mul,hb,hc]

theorem norm (h : Packet O p d r B) : ‖B‖ ≤ r := by
  induction h with
  | one j k a _ _ =>
    rw [norm_smul,Real.norm_eq_abs]
    exact mul_le_of_le_one_right (abs_nonneg _)
      ((product_bound (O.norm j) (O.norm k)).trans_eq (one_mul _))
  | add _ _ hb hc => exact (norm_add_le ..).trans (add_le_add hb hc)

variable (T : Interaction O ν)
include T

theorem comm (h : Packet O p d r B) (ha : Word O.f p A) (t : ℝ) :
    ‖minus A (U.τ t B)‖ ≤ r * (8 * cone C d t) := by
  induction h with
  | one j k a hj hk =>
    rw [U.smul,smul_right,norm_smul,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (T.even_pair ha j k hj hk t) (abs_nonneg _)
  | add _ _ hb hc =>
    rw [U.add,add_right,add_mul]
    exact (norm_add_le ..).trans (add_le_add hb hc)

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
    exact mul_le_mul_of_nonneg_left (T.first_moment j k) (abs_nonneg _)
  | add _ _ hb hc =>
    rw [add_right,add_mul]
    exact (norm_add_le ..).trans (add_le_add hb hc)

end Packet
end Laughlin.Transport
