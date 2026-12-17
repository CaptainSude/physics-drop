import Laughlin.MagneticGradient

/-!
# Smooth calculus for the degree N monopole on a product of unit spheres

The two integration identities are Stokes for the monopole connection
(curvature N/2 in a positive unit frame) and the divergence theorem
in one variable for a radial vector field. They apply to arbitrary
smooth sections, independently of holes or of the interaction.
-/
noncomputable section
namespace Laughlin.Motion
open MeasureTheory Tracer Set

variable {X : Type*} {d : X → X → ℝ} {m N : ℕ} {ℓ : ℝ}
  {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  {A : Config X m} {i : Fin m} {W : Config X m → ℝ}
  {Ω Ψ : Config X m → V} {f : Config X m → ℂ}
variable [MeasurableSpace X] {μ : Measure X} [NormedSpace ℝ V] [IsScalarTower ℝ ℂ V]
  {test : (Config X m → V) → Prop}

def density (Ψ : Config X m → V) (x) := ‖Ψ x‖^2
def current (Ψ : Config X m → V) (G : Config X m → Gradient V m)
    (a b : Fin m → Fin m → Config X m → ℝ) (i j) (x) :=
  (G x).radial i (Ψ x) (a i j x) (b i j x)

local notation "σ" => configMeasure μ m

structure Monopole (μ : Measure X) (d : X → X → ℝ) (N : ℕ) (ℓ : ℝ)
    (test : (Config X m → V) → Prop) where
  C : ∀ A i, Panel d (m := m) A i ℓ
  G : (Config X m → V) → Config X m → Gradient V m
  read : ∀ {u}, test u → ∀ x i, (G u x).Reads (C x i) u
  sub : ∀ {u v}, test u → test v → test (u-v)
  mass : ∀ {u}, test u → Integrable (density u) (configMeasure μ m)
  kinetic : ∀ {u}, test u → Integrable (fun x ↦ (G u x).length) (configMeasure μ m)
  plus : ∀ {u}, test u → Integrable (fun x ↦ norms (G u x).plus) (configMeasure μ m)
  curvature : ∀ {u}, test u → ∫ x, (G u x).curl ∂(configMeasure μ m) =
    m*N/2 * ∫ x, density u x ∂(configMeasure μ m)
  a : Fin m → Fin m → Config X m → ℝ
  b : Fin m → Fin m → Config X m → ℝ
  length : ∀ i j, i ≠ j → ∀ x, (a i j x)^2 + (b i j x)^2 =
    angleSq d i j x * (1-angleSq d i j x)
  stokes : ∀ {u}, test u → ∀ i j, i ≠ j →
    ∀ q q' : ℝ → ℝ, (∀ s, 0 ≤ s → HasDerivAt q (q' s) s) → ContinuousOn q' (Ici 0) →
    let f := fun x ↦ divTest q q' (angleSq d i j x) (density u x) (current u (G u) a b i j x)
    Integrable f (configMeasure μ m) ∧ ∫ x, f x ∂(configMeasure μ m) = 0

namespace Monopole
variable (M : Monopole μ d N ℓ test)

def dir (u) (x) := (M.G u x).plus
def sqgrad (u) (x) := (M.G u x).length
def cost (u) := (∫ x, M.sqgrad u x ∂σ) - m*N/2 * ∫ x, density u x ∂σ

omit [IsScalarTower ℝ ℂ V] in
theorem plus_sub (hl : 0 < ℓ) (h : test Ψ) (h' : test Ω) (x) :
    M.dir Ψ x = M.dir Ω x + M.dir (Ψ-Ω) x := by
  funext i
  exact Gradient.subtract hl (M.read h x i) (M.read h' x i) (M.read (M.sub h h') x i)

omit [IsScalarTower ℝ ℂ V] in
theorem identity (h : test Ψ) :
    ∫ x, M.sqgrad Ψ x ∂σ = (∫ x, norms (M.dir Ψ x) ∂σ) + m*N/2 * ∫ x, density Ψ x ∂σ := by
  have he : (fun x ↦ (M.G Ψ x).curl) = fun x ↦ M.sqgrad Ψ x - norms (M.dir Ψ x) := by
    funext x
    exact eq_sub_of_add_eq' (M.G Ψ x).difference.symm
  have ht := M.curvature h
  rw [he] at ht
  simp only [sqgrad,dir] at ht
  rw [integral_sub (M.kinetic h) (M.plus h)] at ht
  exact (sub_eq_iff_eq_add'.mp ht)

omit [IsScalarTower ℝ ℂ V] in
theorem shifted (h : test Ψ) : M.cost Ψ = ∫ x, norms (M.dir Ψ x) ∂σ := by
  rw [cost,M.identity h,add_sub_cancel_right]

omit [IsScalarTower ℝ ℂ V] in
theorem tubes (h : test Ψ) :
    Tubes μ d (density Ψ) (M.sqgrad Ψ) (current Ψ (M.G Ψ) M.a M.b) :=
  fun i j hij ↦ ⟨fun x ↦ (M.G Ψ x).radial_bound i (Ψ x) (M.length i j hij x),
    M.stokes h i j hij⟩

end Monopole
end Laughlin.Motion
