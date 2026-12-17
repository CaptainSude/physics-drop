import Laughlin.Restriction

/-!
# Orthogonal projection onto an unnormalized ground section

In a unitary frame the scalar coefficient is ⟨Ω,Ψ⟩/‖Ω‖². A change
of frame multiplies both vectors by a common phase. No global smooth
unitary frame for the monopole bundle is needed.
-/
noncomputable section
namespace Laughlin.Motion
open Complex MeasureTheory Tracer
open scoped ComplexInnerProductSpace

variable {X : Type*} {d : X → X → ℝ} {m N : ℕ} {ℓ : ℝ}
  {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  {A : Config X m} {i : Fin m} {W : Config X m → ℝ}
  {Ω Ψ : Config X m → V} {f : Config X m → ℂ}

def ratio (Ω Ψ : Config X m → V) (A) := ⟪Ω A,Ψ A⟫ / (‖Ω A‖^2 : ℝ)
def line (Ω : Config X m → V) (f : Config X m → ℂ) (A) := f A • Ω A
def residual (Ω Ψ : Config X m → V) := Ψ - line Ω (ratio Ω Ψ)

theorem ratio_line (hΩ : ∀ A, Ω A ≠ 0) (f : Config X m → ℂ) :
    ratio Ω (line Ω f) = f := by
  funext x
  have hn : ((‖Ω x‖^2:ℝ):ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr
    (pow_ne_zero _ (norm_ne_zero_iff.mpr (hΩ x)))
  have hu : ⟪Ω x,Ω x⟫ = ((‖Ω x‖^2:ℝ):ℂ) := by
    rw [Complex.ofReal_pow]; exact inner_self_eq_norm_sq_to_K _
  rw [ratio,line,inner_smul_right,hu,mul_div_cancel_right₀ _ hn]

theorem orthogonal_ratio (hΩ : Ω A ≠ 0) (Ψ : Config X m → V) :
    ⟪Ω A,residual Ω Ψ A⟫ = 0 := by
  have hn := Complex.ofReal_ne_zero.mpr (pow_ne_zero 2 (norm_ne_zero_iff.mpr hΩ))
  have hu : ⟪Ω A,Ω A⟫ = ((‖Ω A‖^2:ℝ):ℂ) := by
    rw [Complex.ofReal_pow]; exact inner_self_eq_norm_sq_to_K _
  rw [residual,Pi.sub_apply,inner_sub_right,line,inner_smul_right,ratio,hu,
    div_mul_cancel₀ _ hn,sub_self]

/-- The z-plane is centered at a tracer, with stereographic
coordinate ℓ z. The phase compares the chosen unitary frames. -/
structure Panel (d : X → X → ℝ) (A : Config X m) (i : Fin m) (ℓ : ℝ) where
  point : ℂ → Config X m
  origin : point 0 = A
  phase : ℂ → ℂ
  unit : ∀ z, ‖phase z‖ = 1
  first : phase 0 = 1
  chord : ∀ z j, d (A j) (point z j) =
    if j = i then ℓ*‖z‖ / Real.sqrt (1+(ℓ*‖z‖)^2) else 0

namespace Panel
variable (C : Panel d A i ℓ)

def read (Ψ : Config X m → V) (z) := C.phase z • Ψ (C.point z)

theorem center (Ψ : Config X m → V) : C.read Ψ 0 = Ψ A := by
  rw [read,C.first,C.origin,one_smul]

theorem read_line (Ω : Config X m → V) (f : Config X m → ℂ) (z) :
    C.read (line Ω f) z = f (C.point z) • C.read Ω z := by
  rw [read,line,read,smul_comm]

theorem read_sub (Ω Ψ : Config X m → V) (z) :
    C.read (Ψ-Ω) z = C.read Ψ z - C.read Ω z := by simp [read,smul_sub]

theorem read_orthogonal (hΩ : ∀ x, Ω x ≠ 0) (Ψ : Config X m → V) (z) :
    ⟪C.read Ω z,C.read (residual Ω Ψ) z⟫ = 0 := by
  rw [read,read,inner_smul_left,inner_smul_right,orthogonal_ratio (hΩ _)]
  simp

theorem nearby (hl : 0 < ℓ) {z} (hz : ‖z‖ = 1) : Nearby d ℓ A (C.point z) := by
  intro j
  rw [C.chord,hz,mul_one]
  split
  · exact div_le_self hl.le (Real.one_le_sqrt.mpr (le_add_of_nonneg_right (sq_nonneg _)))
  exact hl.le

end Panel
end Laughlin.Motion
