import Laughlin.NormalizedPins
import Laughlin.Release

/-!
# Uniform spectral control through contact

The jet atlas here is the same one used for the mobile tracers.
The new input records only the coordinates of its orthogonal projector
in the two parity orbitals.
-/
noncomputable section
namespace Laughlin.Split
open Transport Real Finset
open scoped RealInnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {M : Op E} {V W : Submodule ℝ E}
  {F : ℝ → Submodule ℝ E} {L R s t d : ℝ} {x y : E}
variable {q i j k : ℕ} {c : ℕ → Op E} {u : ℝ}
variable {B : Op E} {v : ℝ}
open Jets MeasureTheory
variable {X X₀ Z Y : Type*} [MeasurableSpace X]
  {μ : Measure X} {ρ : X → X → ℝ} {N : ℕ} {K r ℓ : ℝ}
  [NormedAddCommGroup X₀] [InnerProductSpace ℝ X₀] [FiniteDimensional ℝ X₀]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {D : (Fin 2 → X) → X₀ →ₗ[ℝ] Y}

def inverseCost (K r : ℝ) := releaseCost 2 (uniformCost 2 K r)

theorem inverseCost_ge (hK : 1 ≤ K) (r) : 1 ≤ inverseCost K r :=
  le_add_of_nonneg_right (mul_nonneg (zero_le_one.trans (uniform_ge 2 r hK)) (by positivity))

/-- A lift for a single value of the radial variable. The expression
for the test energy uses one normalized even and one normalized odd
annihilator. Their wavefunctions have disjoint monomial support. -/
structure Match (μ : Measure X) (D : (Fin 2 → X) → X₀ →ₗ[ℝ] Y)
    (Z : Type*) [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (B : Op E) (q : ℕ) (t : ℝ) (c : ℕ → Op E) (s : ℝ) where
  A : Fin 2 → X
  lift : Lift μ 2 (D A) E Z
  bulk : ∀ x, ‖lift.D 1 x‖^2 = ⟪x,B x⟫
  zero : ∀ x, ⟪x,B x⟫ = 0 ↔ B x = 0
  penalty : ∀ x, lift.occ.jet lift.p x = testEnergy q t c s x

theorem matched (h : Bundle μ ρ N K r ℓ D) (hq : 1 ≤ q)
    (P : Match μ D Z B q t c s) (x) :
    defect (kernel B q t c s) x ^ 2 ≤ inverseCost K r ^ 2 * form B q t c s x := by
  have he (z) : P.lift.jetEnergy z = form B q t c s z := by
    rw [Lift.jetEnergy,P.bulk,P.penalty,form]
  have hn z : 0 ≤ ⟪z,B z⟫ := by rw [← P.bulk]; positivity
  have hx : kernel B q t c s = P.lift.zeroSpace := by
    ext z
    rw [← P.lift.kernel,he,form_kernel hq hn P.zero]
  rw [hx,← he]
  exact uniform_jet_gap h _ P.lift x

theorem through_contact (h : Bundle μ ρ N K r ℓ D) (hq : 1 ≤ q)
    (P : ∀ s, Nonempty (Match μ D Z B q t c s)) :
    Gap B q t c (inverseCost K r) := fun s ↦ matched h hq (P s).some

end Laughlin.Split
