import Laughlin.Divisor
import Laughlin.Cluster

/-!
# Constructing the pair comparison from individual configurations

The Fock input is the matrix in each *single* orthonormal basis of
the polynomials vanishing at the prescribed list, counted with
multiplicity. No singular vectors or changes of measure are supplied.
-/
noncomputable section
open Real MeasureTheory Polynomial
namespace Laughlin.Jets
open Axis Sphere

variable {X E Y : Type*} [MeasurableSpace X]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {m N : ℕ} {μ : Measure X} {d : X → X → ℝ} {D : (Fin m → X) → E →ₗ[ℝ] Y}

structure Atlas (μ : Measure X) (d : X → X → ℝ) (N : ℕ)
    (D : (Fin m → X) → E →ₗ[ℝ] Y) where
  Θ : Type
  [meas : MeasurableSpace Θ]
  ν : Measure Θ
  R : Angle ν
  B : Axes μ d R
  large : 3 ≤ Chart.flux N m
  count : m ≤ Chart.flux N m
  table : ∀ c A (p : Fin (Chart.flux N m - m + 1) → ℂ[X]),
    (∀ i, B.Fits (Chart.flux N m) (2*Chart.flux N m) c A (p i)) →
    Ortho (Chart.flux N m) (2*Chart.flux N m) p →
    Nonempty (Table μ (Chart.flux N m) (2*Chart.flux N m) p (D A))

attribute [local instance] Atlas.meas

theorem Atlas.charts (M : Atlas μ d N D) : Charts μ d N D := by
  intro A A' i j hij hu c s t ha hb hs ht
  let q := Chart.flux N m
  let S := 2*(q:ℝ)
  let a := M.B.root S c (A i)
  let b := M.B.root S c (A' i)
  let P := M.B.residual S c A i j
  have hq : m ≤ q := M.count
  have hm : 2 ≤ m := by
    have := i.isLt
    have := j.isLt
    have := Fin.val_ne_of_ne hij
    omega
  have hP : P.natDegree + (q-m) + 2 ≤ q := by
    have : P.natDegree ≤ m-2 := M.B.residual_degree S c A hij
    omega
  have hS : ((2*q-2:ℕ):ℝ) ≤ S := by
    unfold S
    exact_mod_cast (show 2*q-2 ≤ 2*q by omega)
  obtain ⟨F,hF⟩ := frame hS M.large hP (M.B.residual_ne S c A i j) a b
  have he : M.B.divisor S c A' = quad b * P := by
    rw [M.B.balance S hij hb ht,← M.B.unchanged S c hu]
  have he' : M.B.divisor S c A = quad a * P := M.B.balance S hij ha hs
  have h₁ (l) : M.B.Fits q S c A' (F.source l) := by
    obtain ⟨z,hz,hz'⟩ := hF l
    exact ⟨z,hz,by rw [he,Frame.source,hz',mul_assoc]⟩
  have h₂ (l) : M.B.Fits q S c A (F.target l) := by
    obtain ⟨z,hz,hz'⟩ := hF l
    refine ⟨C ((F.s l : ℂ)⁻¹) * z,(natDegree_C_mul_le ..).trans hz,?_⟩
    rw [he',Frame.target,hz']
    ring
  obtain ⟨U⟩ := M.table c A' F.source h₁ F.source_ortho
  obtain ⟨V⟩ := M.table c A F.target h₂ F.target_ortho
  exact ⟨F.comparisonData U V,rfl,rfl,
    M.B.root_norm S ha.2.1 (by linarith),M.B.root_norm S hb.2.1 (by linarith)⟩

end Laughlin.Jets
