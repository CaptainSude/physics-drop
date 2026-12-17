import Laughlin.Onset

/-!
# One choice of constants for every separated configuration

The onset and all transport estimates below are independent of particle
number and pin position. The upper bound on the cluster radius is separate.
-/
noncomputable section
namespace Laughlin.Transport
open MeasureTheory Filter Tracer.Plasma Real
open scoped Topology

structure Cutoff (K a A : ℝ) (m : ℕ) where
  R : ℝ
  onset : 1 ≤ R
  small : A^9*residual K a m 48/R^30 ≤ 1/16
  activated : ∀ u ≥ R, active K a m u

variable {K a A u : ℝ} {m : ℕ} (hK : 1 ≤ K) (ha : 0 < a) (hA : 8 ≤ A)

include hK ha in
theorem exists_cutoff (A : ℝ) (m : ℕ) : Nonempty (Cutoff K a A m) := by
  obtain ⟨D,hD⟩ := eventually_atTop.1 (activation hK ha m)
  have h := (tendsto_pow_atTop (by decide : 30 ≠ 0) (α := ℝ)).const_div_atTop
    (A^9*residual K a m 48)
  have he := ((eventually_ge_atTop D).and ((eventually_ge_atTop 1).and
    (h.eventually_le_const (by norm_num : (0:ℝ)<1/16)))).exists
  obtain ⟨R,hr,h₁,h₂⟩ := he
  exact ⟨R,h₁,h₂,fun u hu ↦ hD u (hr.trans hu)⟩

namespace Cutoff
variable (W : Cutoff K a A m)

def budget (hk : 1 ≤ K) (hp : 0 < a) (hl : 8 ≤ A) : DecayBudget W.R where
  B := A
  C := residual K a m 48
  positive := by linarith only [hl]
  nonnegative := (residual_pos hk hp m 48).le
  onset := W.onset
  small := W.small

theorem controlled (hu : W.R ≤ u) :
    Controlled (scale hK a A m u) (W.budget hK ha hA) u :=
  ⟨hu,(geometry hK hA (W.onset.trans hu)).le,
    rapid hK ha (zero_lt_one.trans_le (W.onset.trans hu)) m 48⟩

end Cutoff

variable {E α β I X : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Fintype α] [Zero α] [Fintype β] [Zero β] [MeasurableSpace X]
  {σ : Measure X} [IsProbabilityMeasure σ] {d : X → X → ℝ} {n : ℕ} {p : Fin m → X}
  {L : Lab E α β n m K}

def SpinModel.estimate (M : SpinModel L I σ d p (a*u)) (h : active K a m u) :
    L.Locality (scale hK a A m u) := M.locality h.1 h.2 le_rfl

end Laughlin.Transport
