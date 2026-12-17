import Laughlin.ChangeScale

/-!
# The sphere model with mobile tracers

The physical input is independent of the reference configuration,
of any separated comparison and of the choice of trial vector.
b is the electron number. The two constants K and r are respectively
the one-pin constant and the numerical onset for the jet argument.
-/
noncomputable section
namespace Laughlin.Motion
open MeasureTheory Tracer Sphere Forms Real

variable {X L H : Type*} {Θ : Type} [MeasurableSpace X] [MeasurableSpace Θ]
  {μ : Measure X} [IsProbabilityMeasure μ] {d : X → X → ℝ}
  {ν : Measure Θ} {R : Angle ν} {B : Axes μ d R}
  [NormedAddCommGroup L] [InnerProductSpace ℝ L]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [NormedSpace ℝ V] [IsScalarTower ℝ ℂ V]
  {n k b : ℕ} {N : ℕ → ℕ} {K r g : ℝ}
  {A : Calculus μ d (n+1) L}
  {P : Form H (Config X (n+1) → V)} {J : Identification L H}

structure Device (B : Axes μ d R) (A : Calculus μ d (n+1) L)
    (b : ℕ) (K r g : ℝ) (P : Form H (Config X (n+1) → V))
    (J : Identification L H) where
  o : X
  M : Monopole μ d b (1/√b) P.good
  panels : ∀ x i, Centered B o b (M.C x i)
  smooth : SmoothOperations A P.good
  scalar : ∀ {f}, A.smooth.test f → ∀ x i, Simple (M.C x i) f (A.S.d f x i)
  sections : ∀ w, (∀ x e, w (x ∘ (e : Equiv.Perm (Fin (n+1)))) = w x) →
    (∀ x i, Nonempty (PolynomialFrame (M.C x i) b w)) → smooth.symmetric w
  Ω : Config X (n+1) → V
  evaluation : Homogeneous B o b Ω
  coordinates : Coordinates A Ω P J
  p : Config X (n+1) → V → ℝ
  interaction : Interaction μ d b K r (1/√b) Ω p
  integrable : ∀ {u}, P.good u → Integrable (fun x ↦ p x (u x)) (configMeasure μ (n+1))
  energy : ∀ {u}, P.good u → P.energy u =
    M.cost u + g * ∫ x, p x (u x) ∂configMeasure μ (n+1)

namespace Device
variable (D : Device B A b K r g P J)

omit [IsScalarTower ℝ ℂ V] [IsProbabilityMeasure μ] in
theorem polynomial (a : ℝ) (x i) :
    Nonempty (PolynomialFrame (D.M.C x i) b (scaled a D.Ω)) :=
  (D.evaluation.polynomial (D.panels x i)).some.scale _

def normalize (ref : Config X (n+1)) :
    Microscopic A b (1/√b) K r g (Plasma.anchoredZ μ d b ref) P J := by
  let c := weight (matrix d ref) / Plasma.Z μ d b ref
  have hc : 0 < c := div_pos (weight_pos _) (Plasma.Z_pos B.area _ _)
  have hp := sqrt_pos.mpr hc
  exact {
    M := D.M
    smooth := D.smooth
    scalar := D.scalar
    Ω := scaled (√c) D.Ω
    wave := D.sections _ (fun x e ↦ by rw [scaled,scaled,D.evaluation.symmetry])
      (D.polynomial _)
    holomorphic := fun x i ↦ (D.polynomial _ x i).some
    scale := fun x ↦ by
      rw [scaled_norm hp,mul_pow,sq_sqrt hc.le,D.evaluation.weight]
      rfl
    coordinates := D.coordinates.rescale hp
    p := D.p
    interaction := D.interaction.rescale hp
    integrable := D.integrable
    energy := D.energy }

variable (D' : Device B A (N k) K r g P J) (F : Plasma.Family μ d N (n+1))

def calibrated (k : ℕ) (D : Device B A (N k) K r g P J) :
    Microscopic A (N k) (exp (-F.L k)) K r g (F.W k) P J := by
  rw [F.length]
  exact D.normalize F.ref

include D' F in
theorem splitAt : A.AtSize (H := fun _ ↦ H) (α := fun _ ↦ Config X (n+1) → V)
    F k K r g P J := (calibrated F k D').splitAt

include D' F in
theorem distribution {x} (hg : 0 < g) (hx : P.R x = x) (h : ‖x‖ = 1) :
    ∀ᵐ y ∂configMeasure μ (n+1), ‖D'.coordinates.read x y‖^2 =
      normalized (configMeasure μ (n+1)) (Plasma.Z μ d (N k)) y := by
  have he := (D'.splitAt F).kernel hg hx
  have hc := D'.coordinates.up (J.down x)
  rw [← he.1] at hc
  filter_upwards [hc,(D'.splitAt F).distribution hg hx h] with y hy hy'
  have hp : 0 < ‖D'.Ω y‖ := by
    have ht := Plasma.Z_pos B.area (N k) y
    rw [← D'.evaluation.weight] at ht
    exact pos_of_mul_pos_left ((sq (‖D'.Ω y‖)) ▸ ht) (norm_nonneg _)
  rw [hy,unitVector,norm_smul,norm_smul,norm_inv,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos hp,inv_mul_cancel₀ hp.ne',mul_one,hy']

end Device
end Laughlin.Motion
