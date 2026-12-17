import Laughlin.Variational
import Laughlin.Realization

/-! # Operator convergence via unit-source comparisons -/
noncomputable section
namespace Laughlin.Forms
open Filter
open scoped Topology RealInnerProductSpace

variable {H L α β : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup L] [InnerProductSpace ℝ L]
  {P : Form H α} {Q : Form H β} {ε : ℝ}

def Wins (P : Form H α) (Q : Form H β) (ε : ℝ) (h : H) (a : α) :=
  ‖h‖ = 1 ∧ P.good a ∧ ⟪h,Q.R h⟫ + ε < score h (P.state a) (P.energy a)

theorem Wins.bound {a : α} {h : H} (he : 0 ≤ ε) (hw : Wins P Q ε h a) :
    ‖P.state a‖^2 + P.energy a ≤ 5 := by
  obtain ⟨h₁,h₂⟩ := useful (P.nonnegative _ hw.2.1)
    ((add_nonneg (Q.positive _) he).trans hw.2.2.le)
  rw [hw.1] at h₁ h₂
  linarith only [h₁,pow_le_pow_left₀ (norm_nonneg _) h₂ 2]

theorem no_advantage (h : ¬ ∃ u a, Wins P Q ε u a) (x : H) :
    ⟪x,P.R x⟫ ≤ ⟪x,Q.R x⟫ + ε * ‖x‖^2 := by
  by_cases hx : x = 0
  · simp [hx]
  let u := ‖x‖⁻¹ • x
  have hp := norm_pos_iff.mpr hx
  have hu : ‖u‖ = 1 := by
    rw [show u = _ from rfl,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hp),
      inv_mul_cancel₀ hp.ne']
  have he : ‖x‖ • u = x := smul_inv_smul₀ hp.ne' x
  have hs : ⟪u,P.R u⟫ ≤ ⟪u,Q.R u⟫ + ε := by
    apply P.supremum
    intro a ha
    exact le_of_not_gt fun h' ↦ h ⟨u,a,hu,ha,h'⟩
  have heq (R : H →L[ℝ] H) : ⟪x,R x⟫ = ‖x‖^2 * ⟪u,R u⟫ := by
    calc
      _ = ⟪‖x‖ • u,R (‖x‖ • u)⟫ := by rw [he]
      _ = _ := by rw [map_smul,real_inner_smul_left,real_inner_smul_right]; ring
  rw [heq,heq Q.R]
  linarith only [mul_le_mul_of_nonneg_left hs (sq_nonneg ‖x‖)]

theorem two_sided (he : 0 ≤ ε) (hp : ¬ ∃ u a, Wins P Q ε u a)
    (hq : ¬ ∃ u a, Wins Q P ε u a) : ‖P.R-Q.R‖ ≤ ε := by
  apply norm_by_quadratic (sym_sub P.sym Q.sym) he
  intro x
  rw [ContinuousLinearMap.sub_apply,inner_sub_right,abs_le]
  constructor <;> linarith only [no_advantage hp x,no_advantage hq x]

/-- The source h can vary with the index. The two state sequences
must converge to the same vector under an isometry. -/
theorem common_limit (J : H →ₗᵢ[ℝ] L) {x y h : ℕ → H} {e a : ℕ → ℝ}
    {v : L} {E A : ℝ} (he : 0 < ε)
    (hn : ∀ k, ‖h k‖ = 1)
    (hs : ∀ k, score (h k) (y k) (a k) + ε ≤ score (h k) (x k) (e k))
    (hx : Tendsto (fun k ↦ J (x k)) atTop (𝓝 v))
    (hy : Tendsto (fun k ↦ J (y k)) atTop (𝓝 v))
    (hl : Tendsto e atTop (𝓝 E)) (ha : Tendsto a atTop (𝓝 A)) (hle : A ≤ E) :
    False := by
  have hbd := (((((hx.sub hy).norm.const_mul 2).add (hy.norm.pow 2)).sub
    (hx.norm.pow 2)).add ha).sub hl
  have hε : ε ≤ 2 * ‖v-v‖ + ‖v‖^2 - ‖v‖^2 + A - E := by
    apply ge_of_tendsto hbd
    apply Eventually.of_forall
    intro k
    have h' := real_inner_le_norm (h k) (x k-y k)
    rw [inner_sub_right,hn] at h'
    rw [← map_sub,J.norm_map,J.norm_map,J.norm_map]
    have hh := hs k
    unfold score at hh
    linarith only [h',hh]
  rw [sub_self,norm_zero] at hε
  linarith

end Laughlin.Forms
