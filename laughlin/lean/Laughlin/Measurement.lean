import Laughlin.Probes

/-!
# A uniform propagation cone for the matrix elements

All measures, prefactors and coefficients may vary with particle number.
Only the common upper bound C is kept in the speed and amplitude.
-/
noncomputable section
namespace Laughlin.Transport
open MeasureTheory Real Resolution
open scoped RealInnerProductSpace

def envelope {C : ℝ} (hc : 1 ≤ C) : Cone where
  v := speed C
  κ := 1
  C := 16*C^4
  velocity := by have := zero_lt_one.trans_le hc; unfold speed; positivity
  decay := zero_lt_one
  amplitude := by linarith only [show 1 ≤ C^4 from one_le_pow₀ hc]

theorem envelope_bound {C a : ℝ} (hc : 1 ≤ C) (ha : a ≤ 16) {j : ℕ} (hj : j ≤ 4) :
    a * C^j ≤ (envelope hc).C :=
  mul_le_mul ha (pow_le_pow_right₀ hc hj) (pow_nonneg (zero_le_one.trans hc) j) (by norm_num)

theorem signal_cost {C u : ℝ} (hc : 1 ≤ C) (hu : 0 ≤ u) (d t : ℝ) :
    C * (C*u * (8 * cone C d t)) ≤
      ((envelope hc).C*u)*exp (-(envelope hc).κ*d)*exp ((envelope hc).v*|t|) := by
  have h := mul_le_mul_of_nonneg_right (envelope_bound hc (le_refl 16) (by decide : 3 ≤ 4))
    (show 0 ≤ u * exp (-d) * exp (speed C * |t|) by positivity)
  unfold cone envelope at *
  simp only [neg_one_mul] at *
  linarith only [h]

variable {E α I X Y : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Fintype α] [Zero α]
  {H : E → ℝ} {F : Submodule ℝ E} {S : Resolution α H F}
  {C d u : ℝ} {U : Flow S} {O : Orbitals U I X C} [MeasurableSpace Y] {ν : Measure Y}
  {A B : Op E} {w : E}

def Herm (A : Op E) := ∀ x y, ⟪x,A y⟫ = ⟪A x,y⟫

structure Measurement (O : Orbitals U I X C) (d u : ℝ) (A B : Op E) : Prop where
  left : Herm A
  right : Herm B
  fields : ∃ (p : I → Prop) (a r : ℝ) (Q : Op E), A = a • Q ∧ |a| ≤ C ∧
    Word O.f p Q ∧ Packet O p d r B ∧ r ≤ C*u

namespace Measurement
variable (T : Interaction O ν) (h : Measurement O d u A B) (hu : ‖w‖ = 1)
include h

theorem sizes : ‖A‖ ≤ C ∧ ‖B‖ ≤ C*u := by
  obtain ⟨p,a,r,Q,rfl,ha,hQ,hB,hr⟩ := h.fields
  rw [norm_smul,Real.norm_eq_abs]
  exact ⟨(mul_le_of_le_one_right (abs_nonneg _) (hQ.norm fun i _ ↦ O.norm i)).trans ha,
    hB.norm.trans hr⟩

theorem phase (x y : E) :
    ⟪U.J x,A y⟫ = ⟪U.J (A x),y⟫ ∧ ⟪U.J x,B y⟫ = ⟪U.J (B x),y⟫ := by
  rw [h.left,h.right]
  obtain ⟨p,a,r,Q,rfl,_,hQ,hB,_⟩ := h.fields
  have ha : U.J (Q x) = Q (U.J x) := DFunLike.congr_fun (word_complex hQ) x
  have hb : U.J (B x) = B (U.J x) := DFunLike.congr_fun hB.complex x
  simp only [ContinuousLinearMap.smul_apply,map_smul,ha,hb,and_self]

include hu in
theorem mass (hn : 0 ≤ u) : ‖A w‖ * ‖B w‖ ≤ (envelope O.large).C*u := by
  have h₁ := (A.le_opNorm w).trans (by rw [hu,mul_one]; exact h.sizes.1 : _ ≤ C)
  have h₂ := (B.le_opNorm w).trans (by rw [hu,mul_one]; exact h.sizes.2 : _ ≤ C*u)
  apply (mul_le_mul h₁ h₂ (norm_nonneg _) O.pos.le).trans
  rw [← mul_assoc,← sq]
  have he := envelope_bound O.large (by norm_num : (1:ℝ) ≤ 16) (by decide : 2 ≤ 4)
  rw [one_mul] at he
  exact mul_le_mul_of_nonneg_right he hn

include T

theorem commutator (hn : 0 ≤ u) (t : ℝ) : ‖minus A (U.τ t B)‖ ≤
    ((envelope O.large).C*u)*exp (-(envelope O.large).κ*d)*exp ((envelope O.large).v*|t|) := by
  obtain ⟨p,a,r,Q,rfl,ha,hQ,hB,hr⟩ := h.fields
  rw [smul_left,norm_smul,Real.norm_eq_abs]
  apply le_trans _ (signal_cost O.large hn d t)
  exact mul_le_mul ha ((hB.comm T hQ t).trans (mul_le_mul_of_nonneg_right hr
    (mul_nonneg (by norm_num) (cone_nn O.pos.le d t)))) (norm_nonneg _) O.pos.le

include hu in
theorem first (hw : w ∈ F) : ‖A w‖ * ‖S.generator (B w)‖ ≤ (envelope O.large).C*u := by
  have h₁ := (A.le_opNorm w).trans (by rw [hu,mul_one]; exact h.sizes.1 : _ ≤ C)
  obtain ⟨_,_,_,_,_,_,_,hB,hr⟩ := h.fields
  apply (mul_le_mul h₁ ((hB.moment T hw hu).trans (mul_le_mul_of_nonneg_right hr
    (by positivity))) (norm_nonneg _) O.pos.le).trans
  have hn := nonneg_of_mul_nonneg_right ((norm_nonneg _).trans h.sizes.2) O.pos
  apply le_trans _ (mul_le_mul_of_nonneg_right (envelope_bound O.large
    (by norm_num : (8:ℝ) ≤ 16) (le_refl 4)) hn)
  exact le_of_eq (by ring)

include hu in
theorem signal (hw : w ∈ F) (hn : 0 ≤ u) :
    Pole.LR (envelope O.large).v (envelope O.large).κ d ((envelope O.large).C*u)
      (Pole.sine (excited α) S.ω (S.atom (A w) (B w))) := by
  intro t ht
  have h₁ := h.commutator T hn t
  have h₂ := h.commutator T hn (-t)
  rw [abs_neg] at h₂
  simpa only [abs_of_nonneg ht] using U.sine_bound t hw hu (fun z ↦ (h.phase w z).1)
    (fun z ↦ (h.phase w z).2) h₁ h₂

end Measurement
end Laughlin.Transport
