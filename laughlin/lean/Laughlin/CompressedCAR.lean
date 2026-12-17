import Laughlin.SpectralMass

/-!
# From real-time graded propagation to the mixed compressed CAR

The scalar cosine sum is the real part of a matrix element of the
anticommutator. Only the ket must be a zero mode. The bra is arbitrary.
-/
noncomputable section
namespace Laughlin
open Finset Real Resolution
open scoped RealInnerProductSpace Classical

/-- A common propagation velocity, decay exponent and norm bound.
The amplitude may be enlarged to dominate fixed local prefactors. -/
structure Cone where
  v : ℝ
  κ : ℝ
  C : ℝ
  velocity : 0 < v
  decay : 0 < κ
  amplitude : 2 ≤ C

theorem Cone.pos (b : Cone) : 0 < b.C := by linarith [b.amplitude]

namespace Electronic
variable {E ι α : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Fintype α] [Zero α] {K : ℝ}
  (M : Electronic E ι K) (S : Resolution α M.H M.Z)

theorem creator (i : ι) (x) : ‖M.create i x‖ ≤ ‖x‖ := by
  by_cases h : M.create i x = 0
  · simp [h]
  apply le_of_mul_le_mul_left _ (norm_pos_iff.mpr h)
  rw [← real_inner_self_eq_norm_mul_norm,← M.adj]
  exact (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (M.contraction ..) (norm_nonneg _))

def gradedAtom (i j : ι) (x y : E) (l : α) :=
  S.atom (M.create i x) (M.create j y) l + S.atom x (M.create j (M.C i y)) l

theorem graded_mass (b : Cone) (i j : ι) (x y : E) :
    ∑ l, |M.gradedAtom S i j x y l| ≤ b.C * (‖x‖*‖y‖) := by
  unfold gradedAtom
  apply (sum_le_sum fun l _ ↦ abs_add_le _ _).trans
  rw [sum_add_distrib]
  apply (add_le_add (S.mass _ _) (S.mass _ _)).trans
  apply le_trans _ (mul_le_mul_of_nonneg_right b.amplitude (by positivity))
  rw [two_mul]
  exact add_le_add (mul_le_mul (M.creator ..) (M.creator ..) (norm_nonneg _) (norm_nonneg _))
    (mul_le_mul_of_nonneg_left ((M.creator ..).trans (M.contraction ..)) (norm_nonneg _))

theorem ground_atom (i j : ι) (x y : E) :
    M.gradedAtom S i j x y 0 = ⟪x, M.C i (M.D j y) + M.D j (M.C i y)⟫ := by
  simp only [gradedAtom,atom,S.ground,inner_add_right,D,LinearMap.comp_apply,
    ContinuousLinearMap.coe_coe]
  congr 1
  rw [real_inner_comm,← M.adj,real_inner_comm]

/-- The propagation input below is a matrix element of the original
evolution. There is no frequency filter in this hypothesis. -/
def Graded (b : Cone) (D : ℝ) :=
  ∀ i j, i ≠ j → ∀ x y, y ∈ M.Z →
    Pole.LR b.v b.κ D (b.C * (‖x‖*‖y‖))
      (Pole.cosine univ S.ω (M.gradedAtom S i j x y))

variable {M S} {b : Cone} {D : ℝ}
def mixing (b : Cone) (D : ℝ) := Pole.attenuation b.v (25:ℝ)⁻¹ b.κ D * b.C

theorem Graded.bound (h : M.Graded S b D) (hd : 0 ≤ D)
    (i j : ι) (hn : i ≠ j) (y : E) (hy : y ∈ M.Z) :
    ‖M.C i (M.D j y) + M.D j (M.C i y)‖ ≤ mixing b D * ‖y‖ := by
  let x := M.C i (M.D j y) + M.D j (M.C i y)
  have hp := b.pos
  have gap := S.gap (by norm_num : 0 < (25:ℝ)) M.bulk
  have hb := Pole.zero_frequency b.velocity (by norm_num : 0 < (25:ℝ)⁻¹) b.decay hd
    (by positivity) (M.graded_mass S b i j x y) (mem_univ 0) S.atZero
    (fun l _ hl ↦ gap l hl) (h i j hn x y hy)
  rw [M.ground_atom] at hb
  change |⟪x,x⟫| ≤ _ at hb
  rw [real_inner_self_eq_norm_mul_norm,abs_of_nonneg (by positivity)] at hb
  change ‖x‖ ≤ _
  by_cases hx : x = 0
  · rw [hx,norm_zero]
    have hf := Pole.cost_pos b.velocity (by norm_num : 0 < (25:ℝ)⁻¹)
    unfold mixing Pole.attenuation
    positivity
  apply le_of_mul_le_mul_left _ (norm_pos_iff.mpr hx)
  exact hb.trans_eq (by unfold mixing; ring)

theorem Graded.filter (h : M.Graded S b D) (hd : 0 ≤ D)
    {δ} (small : mixing b D ≤ δ)
    {f : ℝ → ℝ} (h₀ : f 0 = 1) (hf : ∀ t, (25:ℝ)⁻¹ ≤ t → f t = 0)
    (i j : ι) (hn : i ≠ j) (y : E) (hy : y ∈ M.Z) :
    ‖M.C i (S.transfer f (M.create j) y) + S.transfer f (M.create j) (M.C i y)‖ ≤ δ * ‖y‖ := by
  have gap := S.gap (by norm_num : 0 < (25:ℝ)) M.bulk
  rw [S.low gap h₀ hf _ hy,S.low gap h₀ hf _ (M.preserve _ _ hy)]
  exact (h.bound hd i j hn y hy).trans (mul_le_mul_of_nonneg_right small (norm_nonneg _))

end Electronic
end Laughlin
