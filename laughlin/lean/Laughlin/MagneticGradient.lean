import Laughlin.MagneticPanel

/-!
# The two magnetic derivatives and the radial test

Coordinates in a unit tangent frame differ by 2ℓ from the real
directions in a rescaled centered stereographic chart. We remove the
common phase −i of the two magnetic momenta.
-/

noncomputable section
namespace Laughlin.Motion
open MeasureTheory Tracer Complex Finset
open scoped ComplexInnerProductSpace

variable {X : Type*} {d : X → X → ℝ} {m N : ℕ} {ℓ : ℝ}
  {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  {A : Config X m} {i : Fin m} {W : Config X m → ℝ}
  {Ω Ψ : Config X m → V} {f : Config X m → ℂ}
variable {C : Panel d A i ℓ}

structure Gradient (V : Type) (m : ℕ) where
  x : Fin m → V
  y : Fin m → V

namespace Gradient
variable (G : Gradient V m)

def plus (i) := G.x i + I • G.y i
def length := ∑ i, (‖G.x i‖^2 + ‖G.y i‖^2)
def curl := ∑ i, 2 * ⟪G.x i, G.y i⟫.im

omit [InnerProductSpace ℂ V] in
theorem length_nn : 0 ≤ G.length := sum_nonneg fun _ _ ↦ add_nonneg (sq_nonneg _) (sq_nonneg _)

theorem difference : G.length = norms G.plus + G.curl := by
  rw [length,norms,curl,← sum_add_distrib]
  apply sum_congr rfl
  intro j _
  rw [plus,norm_add_sq (𝕜 := ℂ),norm_smul,norm_I,one_mul,inner_smul_right]
  change _ = ‖_‖^2 + 2 * (I * ⟪G.x j,G.y j⟫).re + ‖_‖^2 + _
  rw [I_mul_re]; ring

variable [NormedSpace ℝ V] [IsScalarTower ℝ ℂ V]

def Reads (C : Panel d A i ℓ) (Ψ : Config X m → V) :=
  HasDerivAt (fun t : ℝ ↦ C.read Ψ t) (((2:ℂ)*ℓ) • G.x i) 0 ∧
  HasDerivAt (fun t : ℝ ↦ C.read Ψ ((t:ℂ)*I)) (((2:ℂ)*ℓ) • G.y i) 0

def jet (h : G.Reads C Ψ) : Plus ℓ (C.read Ψ) (G.plus i) where
  a := ((2:ℂ)*ℓ) • G.x i
  b := ((2:ℂ)*ℓ) • G.y i
  x := h.1
  y := h.2
  metric := by rw [plus,smul_add,smul_comm I]

variable {G} {H B : Gradient V m}

omit [IsScalarTower ℝ ℂ V] in
theorem subtract (hl : 0 < ℓ) (h : G.Reads C Ψ) (h' : H.Reads C Ω)
    (h₁ : B.Reads C (Ψ-Ω)) : G.plus i = H.plus i + B.plus i := by
  have hx := h₁.1
  have hy := h₁.2
  simp only [Panel.read_sub] at hx hy
  have hn : (2:ℂ)*ℓ ≠ 0 := mul_ne_zero (by norm_num) (ofReal_ne_zero.mpr hl.ne')
  have dx : B.x i = G.x i - H.x i := smul_right_injective _ hn
    (by dsimp only; rw [smul_sub]; exact hx.unique (h.1.sub h'.1))
  have dy : B.y i = G.y i - H.y i := smul_right_injective _ hn
    (by dsimp only; rw [smul_sub]; exact hy.unique (h.2.sub h'.2))
  simp only [plus,dx,dy,smul_sub]
  abel

def radial (G : Gradient V m) (i : Fin m) (v : V) (a b : ℝ) :=
  2 * ⟪v, a • G.x i + b • G.y i⟫.re

omit [IsScalarTower ℝ ℂ V] in
theorem radial_bound (G : Gradient V m) (i) (v : V) {a b t : ℝ}
    (h : a^2+b^2 = t*(1-t)) :
    G.radial i v a b ^ 2 ≤ 4*t*‖v‖^2 * G.length := by
  have hu : ‖a • G.x i + b • G.y i‖^2 ≤ t * G.length := by
    apply (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2).trans
    rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs]
    have hx := single_le_sum (s := univ) (f := fun j ↦ ‖G.x j‖^2+‖G.y j‖^2)
      (fun _ _ ↦ add_nonneg (sq_nonneg _) (sq_nonneg _)) (mem_univ i)
    have ht : |a|^2+|b|^2 ≤ t := by rw [sq_abs,sq_abs,h]; linarith only [sq_nonneg t]
    apply le_trans _ (mul_le_mul ht hx (add_nonneg (sq_nonneg _) (sq_nonneg _))
      (le_trans (by positivity) ht))
    linarith only [sq_nonneg (|a| * ‖G.y i‖ - |b| * ‖G.x i‖)]
  have hh := pow_le_pow_left₀ (abs_nonneg _) ((abs_re_le_norm _).trans
    (norm_inner_le_norm (𝕜 := ℂ) v (a • G.x i + b • G.y i))) 2
  rw [sq_abs,mul_pow] at hh
  rw [radial,mul_pow]
  linarith only [hh,mul_le_mul_of_nonneg_left hu (sq_nonneg ‖v‖)]

end Gradient
end Laughlin.Motion
