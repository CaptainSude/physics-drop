import Laughlin.Spectrum

/-!
# Clustering and the response to a moving pin

This is a rapid-decay version of the filtering argument. It uses only smooth
filters of the types covered by the time-filter lemma in the stability paper:
a one-sided inverse for the commutator with the Hamiltonian, and a two-sided
odd inverse for the response. Both can be cut off smoothly inside the gap.
-/

noncomputable section
open scoped RealInnerProductSpace
namespace Laughlin.Resolution
variable {E α : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Fintype α] [Zero α]
  {H : E → ℝ} {F : Submodule ℝ E} (S : Resolution α H F)
  {g : ℝ} {w : E}

/-- Linear form of the reconstructed Hamiltonian. -/
def op : E →ₗ[ℝ] E where
  toFun := S.generator
  map_add' := by intro x y; simp [generator, smul_add, Finset.sum_add_distrib]
  map_smul' := by
    intro r x
    simp only [generator, map_smul, RingHom.id_apply, Finset.smul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ smul_comm _ _ _

/-- Commutator with the Hamiltonian. -/
def deriv (B : E →ₗ[ℝ] E) := S.op.comp B - B.comp S.op

theorem project_deriv (B : E →ₗ[ℝ] E) (i j : α) (x : E) :
    S.P i (S.deriv B (S.P j x)) = (S.ω i - S.ω j) • S.P i (B (S.P j x)) := by
  change S.P i (S.generator _ - B (S.generator _)) = _
  rw [map_sub, S.generator_project, S.generator_eigen, map_smul, map_smul, sub_smul]

theorem transfer_deriv (f : ℝ → ℝ) (B : E →ₗ[ℝ] E) (x : E) :
    S.transfer f (S.deriv B) x = S.transfer (fun t ↦ f t * t) B x := by
  simp only [transfer, S.project_deriv, smul_smul]

/-- The commutator of a local probe with a filtered derivative recovers the
connected correlation. The line assumption is needed only on B applied to w.
For realification of a complex Hilbert space it follows from self-adjointness of
B and uniqueness of the complex ground line in the particle sector. -/
theorem connected (hg : S.band g) (hw : w ∈ F)
    (A B : E →ₗ[ℝ] E) (line : F.starProjection (B w) = ⟪w, B w⟫ • w)
    {f : ℝ → ℝ} (pos : ∀ t, g ≤ t → f t * t = 1)
    (neg : ∀ t, g ≤ t → f (-t) = 0) :
    ⟪w, A (S.transfer f (S.deriv B) w) - S.transfer f (S.deriv B) (A w)⟫ =
    ⟪w, A (B w)⟫ - ⟪w, A w⟫ * ⟪w, B w⟫ := by
  let h := fun t ↦ f t * t
  have hcol : S.transfer h B w = B w - ⟪w, B w⟫ • w := by
    rw [S.column h B hw, ← line, ← S.ground]
    have hsplit : (∑ i, h (S.ω i) • S.P i (B w)) + S.P 0 (B w) = B w := by
      classical
      calc
        _ = (∑ i, h (S.ω i) • S.P i (B w)) +
            ∑ i, if i = (0 : α) then S.P i (B w) else 0 := by simp
        _ = ∑ i, S.P i (B w) := by
          rw [← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl
          intro i _
          by_cases hi : i = 0
          · simp [hi, h, S.atZero]
          · simp [hi, h, pos _ (hg _ hi)]
        _ = B w := S.complete _
    exact eq_sub_of_add_eq hsplit
  have hrow : ⟪w, S.transfer h B (A w)⟫ = 0 := by
    rw [S.row h B hw]
    apply Finset.sum_eq_zero
    intro i _
    by_cases hi : i = 0
    · simp [hi, h, S.atZero]
    · simp [h, neg _ (hg _ hi)]
  rw [inner_sub_right, S.transfer_deriv, S.transfer_deriv, hcol, hrow,
    sub_zero, map_sub, map_smul, inner_sub_right, real_inner_smul_right, mul_comm]

/-- First order perturbation of a zero mode in parallel gauge, written without
differentiating a choice of eigenbasis. -/
structure Variation (w : E) (W : E →ₗ[ℝ] E) (u : E) : Prop where
  gauge : F.starProjection u = 0
  equation : S.generator u + W w = 0

theorem tangent (hg : S.band g) (gp : 0 < g) {W : E →ₗ[ℝ] E} {u : E}
    (du : S.Variation (w := w) W u) : u = -S.reduced (W w) := by
  suffices h : ∀ i, S.P i u = -((S.ω i)⁻¹ • S.P i (W w)) by
    calc
      _ = ∑ i, S.P i u := (S.complete _).symm
      _ = _ := by simp only [h, Finset.sum_neg_distrib, reduced]
  intro i
  by_cases hi : i = 0
  · simp [hi, S.atZero, S.ground, du.gauge]
  have hω := (gp.trans_le (hg i hi)).ne'
  have h := congrArg (S.P i) du.equation
  rw [map_add, S.generator_project, map_zero, add_eq_zero_iff_eq_neg] at h
  have h' := congrArg (fun x ↦ (S.ω i)⁻¹ • x) h
  simpa only [inv_smul_smul₀ hω, smul_neg] using h'

/-- Kubo response as a commutator with a local odd filter. Here u is the
derivative of the normalized state, W the derivative of the Hamiltonian. -/
theorem response (hg : S.band g) (gp : 0 < g) (hw : w ∈ F)
    (O W : E →ₗ[ℝ] E) (sym : ∀ x, ⟪w, W x⟫ = ⟪W w, x⟫)
    {u : E} (du : S.Variation (w := w) W u)
    {f : ℝ → ℝ} (hz : f 0 = 0) (pos : ∀ t, g ≤ t → f t = t⁻¹)
    (neg : ∀ t, g ≤ t → f (-t) = -t⁻¹) :
    ⟪u, O w⟫ + ⟪w, O u⟫ =
    -⟪w, O (S.transfer f W w) - S.transfer f W (O w)⟫ := by
  have col : S.transfer f W w = S.reduced (W w) := by
    rw [S.column f W hw]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : i = 0
    · simp [hi, hz, S.atZero]
    · rw [pos _ (hg _ hi)]
  have row' : ⟪w, S.transfer f W (O w)⟫ = -⟪S.reduced (W w), O w⟫ := by
    rw [S.row f W hw, reduced, sum_inner, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [real_inner_smul_left, S.sym, sym]
    by_cases hi : i = 0
    · simp [hi, hz, S.atZero]
    · rw [neg _ (hg _ hi), neg_mul]
  rw [S.tangent hg gp du, inner_neg_left, map_neg, inner_neg_right, inner_sub_right,
    col, row']
  ring

/-- Normal ordering of two occupation observables costs only the coherent
overlap. The CAR correction and the connected commutator are separate errors. -/
theorem factorial_bound
    (hg : S.band g) (hw : w ∈ F)
    (A B : E →ₗ[ℝ] E) (line : F.starProjection (B w) = ⟪w, B w⟫ • w)
    {f : ℝ → ℝ} (pos : ∀ t, g ≤ t → f t * t = 1)
    (neg : ∀ t, g ≤ t → f (-t) = 0)
    {pair lr overlap : ℝ}
    (car : |pair - ⟪w, A (B w)⟫| ≤ overlap)
    (locality : |⟪w, A (S.transfer f (S.deriv B) w) -
      S.transfer f (S.deriv B) (A w)⟫| ≤ lr) :
    |pair - ⟪w, A w⟫ * ⟪w, B w⟫| ≤ overlap + lr := by
  rw [S.connected hg hw A B line pos neg] at locality
  exact (abs_sub_le _ _ _).trans (add_le_add car locality)

end Laughlin.Resolution
