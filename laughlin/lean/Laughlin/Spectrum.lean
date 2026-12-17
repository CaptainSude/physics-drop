import Laughlin.Pins

/-!
# Energy differences and time filters

An orthogonal spectral resolution is standard finite-dimensional input. Specifying
it explicitly lets us check which gap is used in every multiplier identity. We
use real matrix elements, i.e. real parts of complex matrix elements. A real
frequency multiplier on energy differences has this same spectral formula on
the realification, even when the corresponding time kernel is complex.
-/

noncomputable section
open scoped RealInnerProductSpace
namespace Laughlin

variable {E α : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Fintype α] [Zero α]

/-- Abstract orthogonal resolution for a self-adjoint Hamiltonian with energy
form H. The label 0 represents the whole ground space F, including degeneracies. -/
structure Resolution (α : Type*) [Fintype α] [Zero α] (H : E → ℝ) (F : Submodule ℝ E) where
  P : α → E →ₗ[ℝ] E
  ω : α → ℝ
  atZero : ω 0 = 0
  ground : ∀ x, P 0 x = F.starProjection x
  off : ∀ i, i ≠ 0 → ∀ x, P i x ∈ Fᗮ
  sym : ∀ i x y, ⟪P i x, y⟫ = ⟪x, P i y⟫
  complete : ∀ x, ∑ i, P i x = x
  active : ∀ i, i ≠ 0 → ∃ x, P i x ≠ 0
  eigen : ∀ i x, H (P i x) = ω i * ‖P i x‖ ^ 2
  compose : ∀ i j x, P i (P j x) = @ite E (i = j) (Classical.propDecidable _) (P j x) 0

namespace Resolution
variable {H : E → ℝ} {F : Submodule ℝ E} (S : Resolution α H F)

def band (g : ℝ) : Prop := ∀ i, i ≠ 0 → g ≤ S.ω i

theorem gap {L : ℝ} (hL : 0 < L) (lower : ∀ x, defect F x ^ 2 ≤ L * H x) :
    S.band L⁻¹ := by
  intro i hi
  obtain ⟨x, hx⟩ := S.active i hi
  have hp := lower (S.P i x)
  rw [defect, F.starProjection_apply_eq_zero_iff.mpr (S.off i hi x), sub_zero,
    S.eigen, ← mul_assoc] at hp
  apply (inv_le_iff_one_le_mul₀' hL).mpr
  apply le_of_mul_le_mul_right _ (pow_pos (norm_pos_iff.mpr hx) 2)
  simpa using hp

/-- Time filtering in the spectral representation, with frequency convention
ω(output) − ω(input). -/
def transfer (f : ℝ → ℝ) (B : E →ₗ[ℝ] E) (x : E) :=
  ∑ i, ∑ j, f (S.ω i - S.ω j) • S.P i (B (S.P j x))

/-- Reduced resolvent, using Lean's convention that the inverse of zero is zero. -/
def reduced (x : E) := ∑ i, (S.ω i)⁻¹ • S.P i x

/-- The generator reconstructed from its resolution. -/
def generator (x : E) := ∑ i, S.ω i • S.P i x

theorem zero_on_ground {x : E} (hx : x ∈ F) {i : α} (hi : i ≠ 0) :
    S.P i x = 0 := by
  have he := S.compose i 0 x
  rw [S.ground, Submodule.starProjection_eq_self_iff.mpr hx, if_neg hi] at he
  exact he

theorem generator_ground {x : E} (hx : x ∈ F) : S.generator x = 0 := by
  apply Finset.sum_eq_zero
  intro i _
  by_cases hi : i = 0
  · simp [hi, S.atZero]
  · simp [S.zero_on_ground hx hi]

theorem generator_project (i : α) (x : E) :
    S.P i (S.generator x) = S.ω i • S.P i x := by
  unfold generator
  rw [map_sum, Finset.sum_eq_single i]
  · simp [S.compose]
  · intro j _ hj; simp [S.compose, Ne.symm hj]
  · simp

theorem generator_eigen (i : α) (x : E) :
    S.generator (S.P i x) = S.ω i • S.P i x := by
  unfold generator
  rw [Finset.sum_eq_single i]
  · simp [S.compose]
  · intro j _ hj; simp [S.compose, hj]
  · simp

theorem column (f : ℝ → ℝ) (B : E →ₗ[ℝ] E) {x : E} (hx : x ∈ F) :
    S.transfer f B x = ∑ i, f (S.ω i) • S.P i (B x) := by
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_eq_single (0 : α)]
  · rw [S.atZero, sub_zero, S.ground, Submodule.starProjection_eq_self_iff.mpr hx]
  · intro j _ hj; simp [S.zero_on_ground hx hj]
  · simp

theorem row (f : ℝ → ℝ) (B : E →ₗ[ℝ] E) {x : E} (hx : x ∈ F) (y : E) :
    ⟪x, S.transfer f B y⟫ = ∑ i, f (-S.ω i) * ⟪x, B (S.P i y)⟫ := by
  unfold transfer
  rw [inner_sum, Finset.sum_eq_single (0 : α)]
  · rw [inner_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [real_inner_smul_right, ← S.sym, S.ground,
      Submodule.starProjection_eq_self_iff.mpr hx, S.atZero, zero_sub]
  · intro i _ hi
    rw [inner_sum]
    apply Finset.sum_eq_zero
    intro j _
    rw [real_inner_smul_right, ← S.sym, S.zero_on_ground hx hi, inner_zero_left, mul_zero]
  · simp

/-- A smooth low-frequency filter retains precisely the ground component on
input from the ground space. No restrictions at excited-excited frequencies. -/
theorem low {g : ℝ} (hg : S.band g) {f : ℝ → ℝ}
    (hzero : f 0 = 1) (hhigh : ∀ t, g ≤ t → f t = 0)
    (B : E →ₗ[ℝ] E) {x : E} (hx : x ∈ F) :
    S.transfer f B x = F.starProjection (B x) := by
  rw [S.column f B hx, Finset.sum_eq_single (0 : α)]
  · rw [S.atZero, hzero, one_smul, S.ground]
  · intro i _ hi; rw [hhigh _ (hg i hi), zero_smul]
  · simp

end Resolution

namespace Electronic
variable {ι : Type*} {K : ℝ} (M : Electronic E ι K)

/-- A rapid locality estimate for the *uncompressed* low-pass filter suffices.
We never ask for locality of the ground space projection. -/
theorem mixed_of_filter (S : Resolution α M.H M.Z)
    {f : ℝ → ℝ} (hzero : f 0 = 1) (hhigh : ∀ t, (25:ℝ)⁻¹ ≤ t → f t = 0)
    {I : Finset ι} {δ : ℝ}
    (locality : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → ∀ y ∈ M.Z,
      ‖M.C i (S.transfer f (M.create j) y) + S.transfer f (M.create j) (M.C i y)‖ ≤
        δ * ‖y‖) : M.Mixed I δ := by
  have hg := S.gap (by norm_num : 0 < (25:ℝ)) M.bulk
  intro i hi j hj hn y hy
  have h := locality i hi j hj hn y hy
  rw [S.low hg hzero hhigh _ hy, S.low hg hzero hhigh _ (M.preserve i _ hy)] at h
  exact h

/-- Positive excitation threshold for all many-body frequency filters. -/
def threshold (K : ℝ) (m : ℕ) : ℝ := (25 * cost K m ^ 2)⁻¹

theorem threshold_pos {m : ℕ} (h : 1 ≤ K) : 0 < threshold K m := by
  have hc := cost_one (m := m) h
  unfold threshold
  positivity

theorem pinned_band {I : Finset ι} (S : Resolution α (M.energy I) (M.survivors I))
    (hm : M.Mixed I (tolerance K I.card)) : S.band (threshold K I.card) := by
  have hc := cost_one (m := I.card) M.one_le
  exact S.gap (by positivity : 0 < 25 * cost K I.card ^ 2) (M.gap hm)

end Electronic
end Laughlin
