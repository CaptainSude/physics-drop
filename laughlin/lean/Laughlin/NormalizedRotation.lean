import Laughlin.PairSection
import Laughlin.PeriodicFrame

/-! # The normalized vector and its Berry connection on a closed braid -/
noncomputable section
namespace Laughlin.Split
open Rim Finset Real Chart Filter MeasureTheory Sphere
open scoped Topology ComplexConjugate
variable {n k i j q N : ℕ} {s t u : ℝ}
  {X : Type*} {Θ : Type} [MeasurableSpace X] [MeasurableSpace Θ]
  {μ : Measure X} {d : X → X → ℝ} {ν : Measure Θ} {R : Angle ν}
  {B : Axes μ d R} {a : X} {z w : ℂ}
variable {c : ℝ} {wgt : ℕ → ℝ} {F : Index n → (Fin n → X) → ℂ}
  {e f : Index n}
variable {C : Affine μ d}
open Tracer Tracer.Plasma
open Chart.Group
open scoped RealInnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {V : Submodule ℝ E} {J : E →L[ℝ] E} {S : Section V J n 2}
  {f : ℝ → ℝ}
variable {r b : ℝ} {p v : ℝ → Config 2}

def line (S : Section V J n 2) (z : Config 2) := ‖S.vector z‖⁻¹ • S.vector z
def rate (S : Section V J n 2) (p : ℝ → Config 2) (t : ℝ) :=
  -⟪J (line S (p t)),deriv (line S ∘ p) t⟫
def rotation (S : Section V J n 2) (p : ℝ → Config 2) :=
  ∫ t in (0:ℝ)..1, rate S p t

theorem normalized (S : Section V J n 2) (z) : ‖line S z‖ = 1 := by
  have h := section_ne S z
  rw [line,norm_smul,norm_inv,Real.norm_of_nonneg h.le,inv_mul_cancel₀ h.ne']

theorem periodic (S : Section V J n 2) (h : Braid.Track r b p v) :
    line S (p 1) = line S (p 0) := by
  obtain ⟨e,he⟩ := h.closes
  rw [line,he,S.symmetric,line]

variable [FiniteDimensional ℝ E]

theorem smooth (S : Section V J n 2) (h : Braid.Track r b p v) :
    ContDiff ℝ 1 (line S ∘ p) := by
  apply Chart.unit_vector _ (fun _ ↦ section_ne S _)
  apply V.subtypeL.contDiff.comp (f := S.f ∘ p)
  apply smooth_complex S.read
  · intro x hx
    exact S.faithful _ _ fun i ↦ by rw [hx,map_zero]
  intro x
  simp only [Function.comp_apply,S.section_eq]
  exact wave_smooth h.circular x

theorem rate_continuous (S : Section V J n 2) (h : Braid.Track r b p v) :
    Continuous (rate S p) :=
  ((J.continuous.comp (smooth S h).continuous).inner
    ((smooth S h).continuous_deriv le_rfl)).neg

theorem rate_eq (S : Section V J n 2) (skew : ∀ x y, ⟪J x,y⟫ = -⟪x,J y⟫)
    {v : Config 2} (hv : Chart.velocity p v t) :
    rate S p t = S.connection (p t) v := by
  have he := S.differentiate hv
  have hp := section_ne S (p t)
  have hi : DifferentiableAt ℝ (fun u ↦ ‖S.vector (p u)‖⁻¹) t := (he.differentiableAt.norm ℝ (norm_pos_iff.mp hp)).inv hp.ne'
  have hd := hi.hasDerivAt.fun_smul he
  have ho : ⟪J (S.vector (p t)),S.vector (p t)⟫ = 0 := by
    have h := skew (S.vector (p t)) (S.vector (p t))
    rw [real_inner_comm (J _)] at h
    linarith only [h]
  unfold rate line
  rw [Function.comp_def,hd.deriv,map_smul,real_inner_smul_left,inner_add_right,
    real_inner_smul_right,real_inner_smul_right,ho,mul_zero,add_zero,Section.connection,
    S.rate_eq hv]
  ring

end Laughlin.Split
