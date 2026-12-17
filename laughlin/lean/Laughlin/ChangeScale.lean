import Laughlin.SpinPolynomial
import Laughlin.GroundDensity

/-!
# Independence of the normalization used in the comparison

Rescaling a section by any positive constant leaves the physical
identification with the scalar Hilbert space unchanged. This permits
normalizing the partition function at the reference configuration
only after it has been chosen.
-/
noncomputable section
namespace Laughlin.Motion
open MeasureTheory Tracer Jets Forms
open scoped InnerProductSpace

variable {X : Type*} {d : X → X → ℝ} {m N : ℕ} {ℓ : ℝ}
  {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  {A : Config X m} {i : Fin m} {W : Config X m → ℝ}
  {Ω Ψ : Config X m → V} {f : Config X m → ℂ}
variable [NormedSpace ℝ V] [IsScalarTower ℝ ℂ V] {r : ℝ}

omit [InnerProductSpace ℂ V] [IsScalarTower ℝ ℂ V] [NormedSpace ℝ V] in
theorem norm_multiplier (hr : 0 < r) (u : V) [NormedSpace ℂ V] :
    ‖(r : ℂ) • u‖ = r*‖u‖ := by
  rw [norm_smul,Complex.norm_of_nonneg hr.le]

variable {E Y H : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
  {F : Submodule ℝ H} {S : NumberSector F N m} {T : E →ₗ[ℝ] Y} {ω : V}

def NumberMap.rescale (B : NumberMap S ω) (hr : 0 < r) : NumberMap S ((r:ℂ) • ω) where
  U := B.U
  sector := B.sector
  inner := B.inner
  normalized := by
    rw [norm_multiplier hr,show (r:ℂ) • ω = r • ω from IsScalarTower.algebraMap_smul ℂ r ω,
      map_smul,B.normalized,mul_smul]
  imaginary := by
    rw [norm_multiplier hr,smul_comm Complex.I,
      show (r:ℂ) • (Complex.I • ω) = r • (Complex.I • ω) from
        IsScalarTower.algebraMap_smul ℂ r (Complex.I • ω),map_smul,B.imaginary,mul_smul]

variable [MeasurableSpace X] {μ : Measure X} {K R : ℝ} {p : Config X m → V → ℝ}

attribute [local instance] Insertion.normed Insertion.inner Insertion.finite
  Insertion.out Insertion.outSpace Interaction.normed Interaction.inner Interaction.finite
  Interaction.out Interaction.outSpace

def Insertion.rescale {f : V → ℝ} (B : Insertion μ d N A T ω f) (hr : 0 < r) :
    Insertion μ d N A T ((r:ℂ) • ω) f where
  H := B.H
  Z := B.Z
  L := B.L
  ordinary := B.ordinary
  sector := B.sector
  map := B.map.rescale hr
  energy := B.energy

def Interaction.rescale (B : Interaction μ d N K R ℓ Ω p) (hr : 0 < r) :
    Interaction μ d N K R ℓ (scaled r Ω) p where
  E := B.E
  Y := B.Y
  D := B.D
  bundle := B.bundle
  large := B.large
  flux := B.flux
  nn := B.nn
  point A ha := ⟨(B.point A ha).some.rescale hr⟩

variable {L U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
   [NormedAddCommGroup L] [InnerProductSpace ℝ L] {n : ℕ}
   {A' : Calculus μ d (n+1) L}
   {P : Form U (Config X (n+1) → V)} {J : Identification L U}
   {Ω' : Config X (n+1) → V}

omit [MeasurableSpace X] [IsScalarTower ℝ ℂ V] [NormedSpace ℝ V] in
theorem unit_scale (hr : 0 < r) (x) : unitVector (scaled r Ω') x = unitVector Ω' x := by
  have hp := Complex.ofReal_ne_zero.mpr hr.ne'
  rw [unitVector,scaled_norm hr,Complex.ofReal_mul,scaled,← mul_smul,mul_inv_rev,
    mul_assoc,inv_mul_cancel₀ hp,mul_one,unitVector]

def Coordinates.rescale (B : Coordinates A' Ω' P J) (hr : 0 < r) :
    Coordinates A' (scaled r Ω') P J where
  read := B.read
  inner := B.inner
  sub := B.sub
  test := B.test
  up u := by
    filter_upwards [B.up u] with x hx
    rw [hx,unit_scale hr]

end Laughlin.Motion
