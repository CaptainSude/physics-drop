import Laughlin.NormalRay

/-!
# The radial pressure identity as a measured derivative

At a point on a testing circle the two expressions for the derivative
come from independent calculations. One differentiates the electronic
state and the other differentiates the conditioned plasma integral.
-/
noncomputable section
namespace Laughlin.Transport
open MeasureTheory Sphere Real Tracer.Plasma Filter
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {d : X → X → ℝ} {m n : ℕ}
   {E α β I : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
   [FiniteDimensional ℝ E] [Fintype α] [Zero α] [Fintype β] [Zero β]
   {A : Fin m → X} {K : ℝ}
variable {Θ : Type*} [MeasurableSpace Θ] {ν : Measure Θ} {R : Angle ν}
  {B : Axes μ d R} {s : Scale} {r ℓ D : ℝ}

variable {P : Apparatus E α β I μ d A (n+2) K} (F : Setup P B ℓ r D s)
  [NeZero m] [IsProbabilityMeasure μ]

def pressure (d : X → X → ℝ) (μ : Measure X) (A : Fin m → X) (n : ℕ) (z : X) (k : X → ℝ) :=
  rho μ d A (n+1) z * (∑ i, k (A i)) +
    3*(∫ x, second μ d A n z x * k x ∂volumeN μ (n+2))

namespace Setup
include F

omit [NeZero m] in
theorem responds {a z : X} {θ : ℝ → ℝ} {p : ℂ} {γ : ℝ → X}
    (hp : ‖p‖ = 1) (hg : ∀ t, ray B a p (θ t) (γ t)) (ht : HasDerivAt θ ℓ 0)
    (hz : γ 0 = z) (hc : ∀ i, r ≤ d (A i) z) {q : ℝ → X → ℝ} {D' : ℝ}
    (H : Variation d γ q D') (hk : Field B ℓ z (q 0)) :
    Driven (P.lab D).tests s m 1 (pressure d μ A n z (q 0)) := by
  obtain ⟨G⟩ := F.covariant a 0 (meridian hp ht)
  let T := G.one (z := γ) (Eventually.of_forall (meridian_motion hp ht hg))
  have he : T.clear s D 1 := by
    intro i
    have hu := F.marked.units
    have hl : 1 ≤ r/ℓ := (one_le_div hu.pos).mpr F.marked.wide
    have hs : 1 ≤ s.B*(r/ℓ) := one_le_mul_of_one_le_of_one_le s.one hl
    refine Or.inr ⟨_,hl,F.room.short,hs,?_,?_⟩
    · have hv : T.v i ≤ ℓ :=
        (meridian_speed hp ht B a _).trans (abs_of_pos hu.pos).le
      rw [← mul_pow,← hu.scaled]
      exact ((div_le_one hu.pos).mpr hv).trans (one_le_pow₀ hs)
    intro y hy
    change γ 0 = y at hy
    rw [← hy,hz,← hu.scaled]
    exact div_le_div_of_nonneg_right (hc _) hu.pos.le
  obtain ⟨ha,hb⟩ := T.measured F.evaluate F.locality.gap he
  have heq := ha.unique (ybg B.area H A n 0 hk.meas hk.integrable)
  rw [heq,hz] at hb
  exact hb

theorem driven (i : Fin m) (t : Θ) :
    Driven (P.lab D).tests s m 1
      (pressure d μ A n (testPoint B A r i t) (radial B (A i) (4*r) ℓ t)) := by
  have hr : 0 < 4*r := by linarith only [F.marked.pos]
  have hl := F.marked.units.pos
  have hu := F.marked.testing
  obtain ⟨γ,hγ,hg⟩ := F.full.ray (θ := incline (4*r) ℓ)
    (R.unit t) (incline_point B (A i) hr hu (R.unit t) ℓ)
  rw [← normal_kernel hg hl hr hu]
  refine F.responds (R.unit t) hg (incline_diff _ _ _) hγ
    (fun j ↦ (F.marked.clear_test i t j).le) (normalRay hg hl).variation ?_
  rw [normal_kernel hg hl hr hu]
  exact radial_field B _ hl.le _ _

end Setup
end Laughlin.Transport
