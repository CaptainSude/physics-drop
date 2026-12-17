import Laughlin.ProjectionRatio

/-!
# The holomorphic and covariant frames in the same chart

Rotating the i-th spinor to (1,ℓz) and restoring its norm gives
a vector polynomial of degree at most N times the metric factor.
The radius estimate needed for the derivative is a consequence.
-/
noncomputable section
namespace Laughlin.Motion
open Complex MeasureTheory Tracer
open scoped ComplexInnerProductSpace

variable {X : Type*} {d : X → X → ℝ} {m N : ℕ} {ℓ : ℝ}
  {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  {A : Config X m} {i : Fin m} {W : Config X m → ℝ}
  {Ω Ψ : Config X m → V} {f : Config X m → ℂ}
variable {C : Panel d A i ℓ}

theorem metric_positive (N ℓ r) : 0 < metric N ℓ r := by
  unfold metric
  positivity

theorem metric_abs (N ℓ t) : metric N ℓ |t| = metric N ℓ t := by
  simp only [metric,mul_pow,sq_abs]

theorem metric_square (N ℓ) : metric N ℓ 1 ^ 2 * (1+ℓ^2)^N = 1 := by
  unfold metric
  rw [mul_one,← pow_mul,mul_comm N,pow_mul,inv_pow,Real.sq_sqrt (by positivity)]
  rw [inv_pow,inv_mul_cancel₀ (by positivity)]

/-- A degree N homogeneous section in this one tracer spinor. -/
structure PolynomialFrame (C : Panel d A i ℓ) (N : ℕ) (Ω : Config X m → V) where
  v : ℕ → V
  expression : ∀ z, C.read Ω z = (metric N ℓ ‖z‖ : ℂ) • poly N v z

namespace PolynomialFrame
variable (L : PolynomialFrame C N Ω)

theorem first : L.v 0 = Ω A := by
  have h := L.expression 0
  rw [C.center,norm_zero,metric_unit,ofReal_one,one_smul,centre] at h
  exact h.symm

def chart (hl : 0 < ℓ) (hw : ∀ x, ‖Ω x‖^2 = W x) : ChartAt d A N ℓ W L.v where
  ring := C.point
  displacement := fun _ ↦ C.nearby hl
  center := by rw [L.first,hw]
  radius z hz := by
    have he := congrArg (fun x ↦ ‖x‖^2) (L.expression z)
    simp only [Panel.read,norm_smul,C.unit,one_mul,hw,hz,Complex.norm_real,Real.norm_eq_abs,
      mul_pow,sq_abs] at he
    rw [he,← mul_assoc,mul_comm _ (metric _ _ _ ^ 2),metric_square,one_mul]

theorem orthogonal (hΩ : ∀ x, Ω x ≠ 0) (Ψ : Config X m → V) (z) :
    ⟪poly N L.v z,C.read (residual Ω Ψ) z⟫ = 0 := by
  have h := C.read_orthogonal hΩ Ψ z
  rw [L.expression,inner_smul_left,conj_ofReal] at h
  exact (mul_eq_zero.mp h).resolve_left (ofReal_ne_zero.mpr (metric_positive ..).ne')

end PolynomialFrame

def coefficient (C : Panel d A i ℓ) (N : ℕ) (f : Config X m → ℂ) (z) :=
  (metric N ℓ ‖z‖ : ℂ) * f (C.point z)

/-- A scalar gradient in the two chart directions. -/
def Simple (C : Panel d A i ℓ) (f : Config X m → ℂ) (z : ℂ) :=
  ∃ a b : ℂ, HasDerivAt (fun t : ℝ ↦ f (C.point t)) a 0 ∧
    HasDerivAt (fun t : ℝ ↦ f (C.point ((t:ℂ)*I))) b 0 ∧ z = (a+I*b)/(2*ℓ)

theorem scalar_coefficient (N) {z} (h : Simple C f z) :
    Nonempty (ScalarJet N ℓ (coefficient C N f) z) := by
  obtain ⟨a,b,hx,hy,rfl⟩ := h
  exact ⟨⟨_,_,a,b,hx,hy,
    fun t ↦ by simp [coefficient,Real.norm_eq_abs,metric_abs],
    fun t ↦ by simp [coefficient,Real.norm_eq_abs,metric_abs],rfl⟩⟩

variable [NormedSpace ℝ V] [IsScalarTower ℝ ℂ V]
  {u w : V} {z : ℂ}

def PolynomialFrame.split (L : PolynomialFrame C N Ω)
    (hl : 0 < ℓ) (hw : ∀ x, ‖Ω x‖^2 = W x) (hΩ : ∀ x, Ω x ≠ 0)
    (hp : Plus ℓ (C.read (line Ω (ratio Ω Ψ))) u)
    (hχ : Plus ℓ (C.read (residual Ω Ψ)) w)
    (hs : ScalarJet N ℓ (coefficient C N (ratio Ω Ψ)) z) :
    Decomposition d A N ℓ W (residual Ω Ψ A) u w where
  v := L.v
  chart := L.chart hl hw
  f := coefficient C N (ratio Ω Ψ)
  χ := C.read (residual Ω Ψ)
  normal := C.center _
  orthogonal := L.orthogonal hΩ Ψ
  remainder := hχ
  projected := by
    have he : C.read (line Ω (ratio Ω Ψ)) =
        fun z ↦ coefficient C N (ratio Ω Ψ) z • poly N L.v z := by
      funext z
      rw [C.read_line,L.expression,coefficient,mul_smul,smul_comm]
    rw [← he]
    exact hp
  a := hs.a
  b := hs.b
  dx := hs.derivatives.1
  dy := hs.derivatives.2

end Laughlin.Motion
