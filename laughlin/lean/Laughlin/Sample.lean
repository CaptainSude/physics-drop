import Laughlin.NormalOrder
import Laughlin.OddSignal

/-!
# From coherent Fock data to a microscopic locality theorem

There is no dynamics or filter estimate among the hypotheses here.
The two interactions use the same field labels and the same bound C,
but the second measure includes the pin terms.
-/
noncomputable section
namespace Laughlin.Transport
open MeasureTheory Real
open scoped RealInnerProductSpace
variable {E α β I X Y : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Fintype α] [Zero α] [Fintype β] [Zero β]
  {n m : ℕ} {K C D : ℝ} {s : Scale} {L : Lab E α β n m K}

structure Sample (L : Lab E α β n m K) (C D : ℝ)
    (I X Y : Type*) [MeasurableSpace Y] where
  U : Flow L.free
  V : Flow L.pinned
  O : Orbitals U I X C
  P : Orbitals V I X C
  μ : Measure Y
  ν : Measure Y
  bulk : Interaction O μ
  total : Interaction P ν
  far : 1 ≤ D
  free : ∀ i j, i ≠ j → ∃ a b, lower L.M i = O.f a ∧ raise L.M j = O.f b ∧
    D ≤ O.d (O.center b) (O.center a)
  pin : ∀ d u A B, L.moving d u A B →
    D ≤ d ∧ 0 ≤ u ∧ Measurement P d u A.toContinuousLinearMap B.toContinuousLinearMap
  pair : ∀ d A B z, L.pairs d A B z →
    D ≤ d ∧ Factorial P L.sector.w d A.toContinuousLinearMap B.toContinuousLinearMap z

namespace Sample
variable [MeasurableSpace Y] (M : Sample L C D I X Y)

theorem free_signal : L.M.Graded L.free (envelope M.O.large) D := by
  apply M.U.graded
  intro i j hn t
  obtain ⟨a,l,ha,hl,hd⟩ := M.free i j hn
  rw [ha,hl]
  apply (M.bulk.graded l a hd t).trans
  have hc : 2*C ≤ (envelope M.O.large).C := by
    simpa only [pow_one] using envelope_bound M.O.large (by norm_num : (2:ℝ) ≤ 16) (by decide : 1 ≤ 4)
  have h := mul_le_mul_of_nonneg_right hc (show 0 ≤ exp (-D)*exp (speed C*|t|) by positivity)
  change _ ≤ (envelope M.O.large).C * exp (-1*D)*exp (speed C*|t|)
  rw [neg_one_mul,cone]
  linarith only [h]

theorem propagation : L.Propagation (envelope M.O.large) D := by
  refine ⟨M.far,M.free_signal,?_,?_⟩
  · intro d u A B h
    obtain ⟨hd,hu,H⟩ := M.pin _ _ _ _ h
    exact ⟨hd,hu,H.left L.sector.w,H.mass L.sector.unit hu,
      H.signal M.total L.sector.unit L.sector.ground hu⟩
  intro d A B z h
  obtain ⟨hd,H⟩ := M.pair _ _ _ _ h
  have J := H.measurement
  have h₁ := J.mass L.sector.unit zero_le_one
  have h₂ := J.first M.total L.sector.unit L.sector.ground
  have h₃ := J.signal M.total L.sector.unit L.sector.ground zero_le_one
  rw [mul_one] at h₁ h₂ h₃
  exact ⟨hd,H.left L.sector.w,h₁,h₂,H.order L.sector.unit,h₃⟩

variable (mix : Electronic.mixing (envelope M.O.large) D ≤ Electronic.tolerance K m)
  (budget : (envelope M.O.large).error (Electronic.threshold K m) D ≤ s.δ)

def locality : L.Locality s := M.propagation.locality mix budget

include mix in
theorem gap : L.pinned.band (Electronic.threshold K m) := M.propagation.gap mix

include mix budget in
theorem decay : L.tests.Decay s := (M.locality mix budget).decay

end Sample
end Laughlin.Transport
