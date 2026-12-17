import Laughlin.Exterior
import Laughlin.Coherent

/-!
# Gap comparison under a single balanced pair move

Source and target are written in independent orthonormal coordinates on
Fock spaces of equal dimension. The hypotheses are representation
identities, independent of any singular value bound on the pair column.
-/
noncomputable section
open MeasureTheory Finset Real
namespace Laughlin.Jets

variable {X E Y : Type*} [MeasurableSpace X] {μ : Measure X}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {U K : ℝ} {B A : E →ₗ[ℝ] Y}

/-- Standard coordinate data for moving ±b to ±a.

F is the SVD of the one-particle multiplier. D is the family of columns
from the left singular basis, with real diagonal weights. The two
Clebsch–Gordan formulas use the same input coordinates, hence the same
coefficient array. The first transvectant of two degree q forms is their
affine Wronskian up to a common constant included in coeff. -/
structure PairChart (μ : Measure X) (B A : E →ₗ[ℝ] Y) where
  n : ℕ
  q : ℕ
  S : ℝ
  a : ℂ
  b : ℂ
  F : Frame n q S a b
  D : (Fin n → ℝ) → E →ₗ[ℝ] Y
  coh : Coherent μ q D
  occ : Occupations n D
  r : ℕ
  coeff : E → Fin r → Fin n → Fin n → ℂ
  reference : ∀ u, ‖B u‖^2 = column q S (fun i ↦ quad b * F.p i) (coeff u)
  moved : ∀ u, ‖D F.s u‖^2 = column q S (fun i ↦ quad a * F.p i) (coeff u)
  rotate : E ≃ₗᵢ[ℝ] E
  target : ∀ u, ‖A (rotate u)‖ = ‖D 1 u‖

def cutoff (U K : ℝ) (k : ℕ) :=
  0 < k ∧ (K*stretch U^2)*(3*stretch U*√(2*(cost U^2/k))) ≤ 1/2

theorem pick_cutoff (U K : ℝ) : ∃ k : ℕ, cutoff U K k := by
  let R := K * stretch U ^ 2 * (3 * stretch U)
  obtain ⟨k,hk⟩ := exists_nat_gt (8*R^2*cost U^2)
  have hp : 0 < (k:ℝ) := lt_of_le_of_lt (by positivity) hk
  refine ⟨k,by exact_mod_cast hp,?_⟩
  rw [← mul_assoc]
  apply le_trans (le_abs_self _)
  apply (sq_le_sq₀ (abs_nonneg _) (by norm_num)).mp
  rw [sq_abs,mul_pow,sq_sqrt (by positivity)]
  change R^2 * (2 * (cost U^2/k)) ≤ _
  field_simp
  linarith

namespace PairChart
variable (P : PairChart μ B A) {k : ℕ}

theorem comparison (ha : ‖P.a‖ ≤ U) (hb : ‖P.b‖ ≤ U) (hk : 0 ≤ K) (h : Lower B K) : Lower (P.D P.F.s) (K*stretch U^2) := by
  apply h.compare hk
  · intro x
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    rw [mul_pow,P.moved,P.reference]
    exact compare_column P.F.flux P.F.scale P.F.deg hb ha (P.coeff x)
  intro x
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [mul_pow,P.moved,P.reference]
  exact compare_column P.F.flux P.F.scale P.F.deg ha hb (P.coeff x)

theorem clipped (ha : ‖P.a‖ ≤ U) (hb : ‖P.b‖ ≤ U) (hk : 0 ≤ K) (h : Lower B K) (hc : cutoff U K k) :
    Lower (P.D (clip P.F.s k)) (2*(K*stretch U^2)) := by
  let t := clip P.F.s k
  let G (v : Fin P.n → ℝ) (hv : ∀ i, 0 < v i) :=
    LinearEquiv.ofInjectiveEndo (P.occ.gamma v) (P.occ.gamma_injective hv)
  let T := G t (clip_pos P.F.pos k)
  let V := G P.F.s P.F.pos
  apply (P.comparison ha hb hk h).tilt (by positivity)
    (δ := 3*stretch U*√(2*(cost U^2/k))) _ hc.2 (V.trans T.symm)
  · intro x hx
    have hz : P.D 1 (V x) = 0 := P.occ.gamma_zero _ _ hx
    have hR := pow_pos (stretch_pos U) (2*k)
    have hu := P.occ.gamma_lower hR.le (t := t)
      (fun I ↦ (P.F.product_bounds ha hb k I).2) (T.symm (V x))
    change _ ≤ _ * ‖P.D 1 (T (T.symm (V x)))‖ at hu
    rw [T.apply_symm_apply,hz,norm_zero,mul_zero] at hu
    exact norm_le_zero_iff.mp hu
  intro x
  apply (P.coh.estimate (stretch_pos U).le
    (fun i ↦ ⟨(P.F.pos i).le,(P.F.bounded ha hb i).1⟩)
    (fun i ↦ ⟨(clip_pos P.F.pos k i).le,P.F.clip_le ha hb k i⟩) x).trans
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (sqrt_le_sqrt (P.F.summable_error ha hb hc.1))
    (mul_nonneg (by norm_num) (stretch_pos U).le)) (norm_nonneg _)

def nextCost (U K : ℝ) (k : ℕ) :=
  stretch U^(2*k) * (2*(K*stretch U^2)) * stretch U^(2*k)

theorem next_ge (hk : 0 ≤ K) (U k) : K ≤ nextCost U K k := by
  have h₁ := stretch_ge U
  have h₂ := one_le_pow₀ (n := 2*k) h₁
  have h₃ := one_le_pow₀ (n := 2) h₁
  unfold nextCost
  calc
    K = 1 * (1 * (K*1)) * 1 := by ring
    _ ≤ _ := by gcongr; norm_num

include P in
theorem transfer (ha : ‖P.a‖ ≤ U) (hb : ‖P.b‖ ≤ U) (hk : 0 ≤ K) (h : Lower B K) (hc : cutoff U K k) :
    Lower A (nextCost U K k) := by
  let t := clip P.F.s k
  let T := LinearEquiv.ofInjectiveEndo (P.occ.gamma t)
    (P.occ.gamma_injective (clip_pos P.F.pos k))
  have hR := pow_pos (stretch_pos U) (2*k)
  apply (P.clipped ha hb hk h hc).transport (by positivity) hR (T.trans P.rotate.toLinearEquiv)
  · intro x
    change ‖P.rotate (T x)‖ ≤ _
    rw [P.rotate.norm_map]
    exact P.occ.gamma_norm hR.le (fun i ↦ (clip_pos P.F.pos k i).le)
      (fun I ↦ (P.F.product_bounds ha hb k I).1) x
  · intro x
    change _ ≤ _ * ‖A (P.rotate (T x))‖
    rw [P.target]
    exact P.occ.gamma_lower hR.le (fun I ↦ (P.F.product_bounds ha hb k I).2) x
  intro x hx
  apply norm_eq_zero.mp
  change ‖A (P.rotate (T x))‖ = 0
  rw [P.target]
  exact norm_eq_zero.mpr (P.occ.gamma_zero _ _ hx)

end PairChart
end Laughlin.Jets

