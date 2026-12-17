import Laughlin.SphereStokes

/-! # The off-contact energy and its strict lower bound -/
noncomputable section
namespace Laughlin.Contact
open MeasureTheory Filter Finset Motion Weighted Tracer Real
open scoped ComplexConjugate

variable {X L : Type*} {d : X → X → ℝ} {n : ℕ}
  [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
  [NormedAddCommGroup L] [InnerProductSpace ℝ L]
  {M : Calculus μ d (n+1) L} {P : Charts M} {u : Config X (n+1) → ℂ}

def shift (m : ℕ) := (m:ℝ) * ((m:ℝ)-1) / 3

namespace Charts

def complement (P : Charts M) (u : Config X (n+1) → ℂ) (A : Config X (n+1)) :=
  Weighted.limit d _ A * ∑ i, let p := P.axes A i
    ‖opposite (u A) (p.a u) (p.b u) (p.gx (field d _)) (p.gy (field d _))‖^2

def kinetic (P : Charts M) (u : Config X (n+1) → ℂ) (A : Config X (n+1)) :=
  Weighted.limit d _ A * ∑ i, let p := P.axes A i
    magnetic (u A) (p.a u) (p.b u) (p.gx (field d _)) (p.gy (field d _))

def boundary (P : Charts M) (u : Config X (n+1) → ℂ) (A : Config X (n+1)) :=
  ∑ i, Weighted.limit d _ A * (P.axes A i).skew u (field d _) -
    ∑ i, Weighted.limit d _ A * (P.axes A i).divergence u (field d _)

omit [IsProbabilityMeasure μ] in
theorem complement_nn (P : Charts M) (u : Config X (n+1) → ℂ) (A) :
    0 ≤ P.complement u A :=
  mul_nonneg (weight_pos _).le (sum_nonneg fun _ _ ↦ sq_nonneg _)

end Charts

namespace Stokes

variable (S : Stokes P) (hn : n+1 < 6) (hu : Off d M.smooth.test u)
local notation "σ" => configMeasure μ (n+1)
local notation "W" => Weighted.limit d (n+1)
local notation "B" => shift (n+1)

include S hu

omit [IsProbabilityMeasure μ] in
theorem cancel : ZeroIntegral σ (P.boundary u) := by
  have h₁ := S.exterior u hu _ S.valid
  have h₂ := S.divergence u hu _ S.valid
  simp only [exp_field] at h₁ h₂
  have hi := integrable_finset_sum univ fun i _ ↦ (h₁ i).1
  have hj := integrable_finset_sum univ fun i _ ↦ (h₂ i).1
  refine ⟨hi.sub hj,?_⟩
  unfold Charts.boundary
  rw [integral_sub hi hj,integral_finset_sum _ (fun i _ ↦ (h₁ i).1),
    integral_finset_sum _ (fun i _ ↦ (h₂ i).1)]
  simp only [fun i ↦ (h₁ i).2,fun i ↦ (h₂ i).2,sum_const_zero,sub_zero]

theorem split :
    ∀ᵐ A ∂σ, W A * norms (M.S.d u A) - P.complement u A =
      P.boundary u A + B * (W A * ‖u A‖^2) := by
  filter_upwards [P.reads u hu.1,M.geometry.toGeometry.ae_regular n] with A h₁ h₂
  have h (i : Fin (n+1)) : let p := P.axes A i
      ‖M.S.d u A i‖^2 - ‖opposite (u A) (p.a u) (p.b u)
        (p.gx (field d _)) (p.gy (field d _))‖^2 =
      p.skew u (field d _) - p.divergence u (field d _) + (((n+1:ℕ):ℝ)-1)/3 * ‖u A‖^2 := by
    dsimp only
    rw [(P.axes A i).sum (h₁ i),Axes.skew,Axes.divergence,S.curvature h₂ i,pointwise]
  unfold norms Charts.complement Charts.boundary shift
  rw [← mul_sub,← sum_sub_distrib,sum_congr rfl (fun i _ ↦ h i),sum_add_distrib,
    sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
    ← Finset.mul_sum,← Finset.mul_sum]
  ring

include hn

theorem excess :
    Integrable (P.complement u) σ ∧
    (∫ A, P.complement u A ∂σ) = M.S.energy W u - B * Sobolev.mass (ν := σ) W u := by
  have hd := (M.core hn).1 u hu.1
  have h := S.cancel hu
  have hj := hd.state.const_mul B
  have he : P.complement u =ᵐ[σ] fun A ↦ W A * norms (M.S.d u A) -
      (P.boundary u A + B * (W A * ‖u A‖^2)) := by
    filter_upwards [S.split hu] with A ha
    linarith only [ha]
  refine ⟨(hd.grad.sub (h.1.add hj)).congr he.symm,?_⟩
  rw [integral_congr_ae he,integral_sub (g := fun A ↦ P.boundary u A + B * (W A * ‖u A‖^2))
    hd.grad (h.1.add hj),integral_add h.1 hj,
    integral_const_mul,h.2,zero_add]
  rfl

theorem strict_bound :
    B * Sobolev.mass (ν := σ) W u ≤ M.S.energy W u := by
  have hc : 0 ≤ ∫ A, P.complement u A ∂σ := integral_nonneg (P.complement_nn u)
  rw [(S.excess hn hu).2] at hc
  exact sub_nonneg.mp hc

/-- The kinetic density includes both components of the covariant derivative.
The shift is half the coefficient in the stronger one-sided estimate. -/
theorem magnetic_identity :
    Integrable (P.kinetic u) σ ∧
    M.S.energy W u = (∫ A, P.kinetic u A ∂σ) + B/2 * Sobolev.mass (ν := σ) W u := by
  have hd := (M.core hn).1 u hu.1
  have h := S.excess hn hu
  have he : P.kinetic u =ᵐ[σ] fun A ↦ (W A * norms (M.S.d u A) + P.complement u A)/2 := by
    filter_upwards [P.reads u hu.1] with A ha
    rw [eq_div_iff (by norm_num : (2:ℝ) ≠ 0),mul_comm,Charts.kinetic,Charts.complement,norms,
      mul_left_comm,← mul_add,Finset.mul_sum,← sum_add_distrib]
    apply congrArg (W A * ·)
    apply sum_congr rfl
    intro i _
    rw [(P.axes A i).sum (ha i)]
    exact paired ..
  refine ⟨((hd.grad.add h.1).div_const 2).congr he.symm,?_⟩
  rw [integral_congr_ae he,integral_div,integral_add hd.grad h.1,h.2]
  unfold Sobolev.energy
  ring

end Stokes
end Laughlin.Contact
