import Laughlin.Threshold

/-!
# The actual spherical insertion integral

The electron reservoir is the Laughlin gas with the sixth power of each
electron half-chord. A hole contributes a squared half-chord for each
electron. Z is unnormalized, with the area of the unit sphere set to one.
-/
noncomputable section
open MeasureTheory Real Filter Finset
namespace Laughlin.Tracer.Plasma

variable {S : Type*} {N m : ℕ} {δ : S → S → ℝ}

def reservoir (δ : S → S → ℝ) (x : Fin N → S) :=
  ∏ i, ∏ j, if i < j then δ (x i) (x j) ^ 6 else 1

def insertion (δ : S → S → ℝ) (u : S) (x : Fin N → S) :=
  ∏ k, δ u (x k) ^ 2

def kernel (δ : S → S → ℝ) (A : Fin m → S) (x : Fin N → S) :=
  reservoir δ x * ∏ i, insertion δ (A i) x

theorem reservoir_nn (δ : S → S → ℝ) (x : Fin N → S) : 0 ≤ reservoir δ x :=
  prod_nonneg fun _ _ ↦ prod_nonneg fun _ _ ↦ by split <;> positivity

theorem insertion_nn (δ : S → S → ℝ) (u : S) (x : Fin N → S) : 0 ≤ insertion δ u x :=
  prod_nonneg fun _ _ ↦ sq_nonneg _

theorem kernel_nn (δ : S → S → ℝ) (A : Fin m → S) (x : Fin N → S) : 0 ≤ kernel δ A x :=
  mul_nonneg (reservoir_nn _ _) (prod_nonneg fun _ _ ↦ insertion_nn _ _ _)

theorem kernel_change (δ : S → S → ℝ) (A : Fin m → S) (x : Fin N → S)
    (i : Fin m) (u : S) :
    kernel δ (Function.update A i u) x =
      (reservoir δ x * ∏ j ∈ univ.erase i, insertion δ (A j) x) * insertion δ u x := by
  unfold kernel
  rw [← mul_prod_erase _ _ (mem_univ i), Function.update_self]
  have h : (∏ j ∈ univ.erase i, insertion δ ((Function.update A i u) j) x) =
      ∏ j ∈ univ.erase i, insertion δ (A j) x := prod_congr rfl fun j hj ↦ by
    rw [Function.update_of_ne (mem_erase.mp hj).1]
  rw [h]; ring

theorem kernel_bare (δ : S → S → ℝ) (A : Fin m → S) (x : Fin N → S) (i : Fin m) :
    kernel δ A x =
      (reservoir δ x * ∏ j ∈ univ.erase i, insertion δ (A j) x) * insertion δ (A i) x := by
  simpa using kernel_change δ A x i (A i)

variable [MeasurableSpace S] {ν : Measure S}

def Z (ν : Measure S) (δ : S → S → ℝ) (N : ℕ) (A : Fin m → S) :=
  ∫ x, kernel δ A x ∂configMeasure ν N

/-- The reference value is the only choice of normalization. -/
def anchoredZ (ν : Measure S) (δ : S → S → ℝ) (N : ℕ) (ref A : Fin m → S) :=
  weight (matrix δ ref) / Z ν δ N ref * Z ν δ N A

variable (G : SphereArea ν δ)
include G

theorem kernel_meas (m N : ℕ) :
    Measurable (fun p : (Fin m → S) × (Fin N → S) ↦ kernel δ p.1 p.2) := by
  have hx (i : Fin N) : Measurable (fun p : (Fin m → S) × (Fin N → S) ↦ p.2 i) :=
    (measurable_pi_apply i).comp measurable_snd
  have hy (i : Fin m) : Measurable (fun p : (Fin m → S) × (Fin N → S) ↦ p.1 i) :=
    (measurable_pi_apply i).comp measurable_fst
  apply Measurable.mul
  · refine Finset.measurable_prod _ fun i _ ↦ Finset.measurable_prod _ fun j _ ↦ ?_
    by_cases hij : i < j
    · simp only [if_pos hij]
      exact (G.meas.comp ((hx i).prodMk (hx j))).pow_const 6
    · simp [hij]
  · refine Finset.measurable_prod _ fun i _ ↦ Finset.measurable_prod _ fun j _ ↦ ?_
    exact (G.meas.comp ((hy i).prodMk (hx j))).pow_const 2

theorem kernel_le (A : Fin m → S) (x : Fin N → S) : kernel δ A x ≤ 1 := by
  have h : reservoir δ x ≤ 1 := by
    refine prod_le_one (fun _ _ ↦ prod_nonneg fun _ _ ↦ by split <;> positivity)
      fun i _ ↦ prod_le_one (fun _ _ ↦ by split <;> positivity) fun j _ ↦ ?_
    split
    · exact pow_le_one₀ ((G.area _).nn _) (G.unit _ _)
    · exact le_rfl
  apply mul_le_one₀ h (prod_nonneg fun _ _ ↦ insertion_nn _ _ _)
  exact prod_le_one (fun _ _ ↦ insertion_nn _ _ _) fun _ _ ↦
    prod_le_one (fun _ _ ↦ sq_nonneg _) fun _ _ ↦ pow_le_one₀ ((G.area _).nn _) (G.unit _ _)

variable [IsProbabilityMeasure ν]

theorem kernel_int (N : ℕ) (A : Fin m → S) :
    Integrable (kernel δ A) (configMeasure ν N) := by
  have h : Measurable (kernel δ A : (Fin N → S) → ℝ) :=
    by
      let g := fun x : Fin N → S ↦ (A,x)
      have hg : Measurable g := measurable_const.prodMk measurable_id
      have he := (kernel_meas G m N).comp hg
      simp only [Function.comp_def, g] at he
      exact he
  exact Integrable.of_bound h.aestronglyMeasurable 1 (Eventually.of_forall fun x ↦ by
    rw [Real.norm_eq_abs, abs_of_nonneg (kernel_nn _ _ _)]; exact kernel_le G _ _)

theorem no_hole_collision (N : ℕ) (A : Fin m → S) :
    ∀ᵐ x ∂configMeasure ν N, ∀ i k, 0 < δ (A i) (x k) :=
  ae_all_iff.mpr fun i ↦ G.toGeometry.ae_anchor (A i) N

theorem kernel_ae (N : ℕ) (A : Fin m → S) :
    ∀ᵐ x ∂configMeasure ν N, 0 < kernel δ A x := by
  have hpair : ∀ᵐ x ∂configMeasure ν N, Positive (matrix δ x) := by
    cases N with
    | zero => exact Eventually.of_forall fun _ i ↦ Fin.elim0 i
    | succ n => exact G.toGeometry.ae_regular n
  filter_upwards [hpair,no_hole_collision G N A] with x hx ha
  apply mul_pos
  · refine prod_pos fun i _ ↦ prod_pos fun j _ ↦ ?_
    split
    · next hij =>
      have h : 0 < δ (x i) (x j) := by simpa [matrix,hij.ne] using hx i j hij.ne
      exact pow_pos h _
    · exact one_pos
  · exact prod_pos fun i _ ↦ prod_pos fun k _ ↦ pow_pos (ha i k) _

theorem Z_pos (N : ℕ) (A : Fin m → S) : 0 < Z ν δ N A := by
  apply (integral_pos_iff_support_of_nonneg (kernel_nn δ A) (kernel_int G N A)).mpr
  have he : Function.support (kernel δ A) =ᵐ[configMeasure ν N] Set.univ := by
    filter_upwards [kernel_ae G N A] with x hx
    exact propext (iff_of_true hx.ne' (Set.mem_univ x))
  rw [measure_congr he,measure_univ]; exact one_pos

theorem Z_meas (m N : ℕ) : Measurable (Z ν δ (m := m) N) :=
  (kernel_meas G m N).stronglyMeasurable.integral_prod_right'.measurable

theorem anchoredZ_meas (N : ℕ) (ref : Fin m → S) : Measurable (anchoredZ ν δ N ref) :=
  measurable_const.mul (Z_meas G m N)

theorem anchoredZ_pos (N : ℕ) (ref A : Fin m → S) : 0 < anchoredZ ν δ N ref A :=
  mul_pos (div_pos (weight_pos _) (Z_pos G _ _)) (Z_pos G _ _)

theorem anchoredZ_ref (N : ℕ) (ref : Fin m → S) :
    anchoredZ ν δ N ref ref = weight (matrix δ ref) :=
  div_mul_cancel₀ _ (Z_pos G _ _).ne'

omit G [IsProbabilityMeasure ν] in
theorem symmetry (ν : Measure S) (N : ℕ) (ref : Fin m → S) :
    Six.Symmetric (anchoredZ ν δ N ref) := by
  intro x e
  have h : (kernel δ (x ∘ e) : (Fin N → S) → ℝ) = kernel δ x := by
    funext y
    exact congrArg (reservoir δ y * ·) (Equiv.prod_comp e (fun i ↦ insertion δ (x i) y))
  simp only [anchoredZ,Z,h]

end Laughlin.Tracer.Plasma

