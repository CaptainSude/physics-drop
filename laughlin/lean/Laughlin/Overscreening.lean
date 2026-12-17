import Laughlin.ChargeSequence
import Laughlin.StatisticalAngles

/-!
# Overscreening and an overshoot of the lifted Berry angle

For n+1 particles the radial observables are evaluated in the gas
with one guest. For n particles the Berry angle uses the state given
by making one electron into a triple insertion.
-/
noncomputable section
namespace Laughlin.Guest
open MeasureTheory Real Filter Sphere Tracer Tracer.Plasma Tracer.Six
open scoped Topology ENNReal

variable {X : Type*} {Θ : Type} [MeasurableSpace X] [MeasurableSpace Θ]
  {μ : Measure X} {d : X → X → ℝ} {ν : Measure Θ} {R : Angle ν}
  {B : Axes μ d R} {x y a : X} {n N m : ℕ} {q k t : ℝ}
open Set
variable [IsProbabilityMeasure ν] {s u : ℝ}
variable [IsProbabilityMeasure μ]
open Transport
open Chart.Group
open scoped RealInnerProductSpace

theorem sequence (D : Regular B) (a : X) {m : ℕ}
    (hm : (0:ℝ) < m) (H : MagneticTail m (profile B 3 m a)) :
    ∃ ε M : ℝ, 0 < ε ∧ 0 < M ∧ ∀ᶠ n in atTop,
      ∃ u v w, Features m (n+1) (profile B 3 m a n) ε M u v w :=
  (ordered H (laws D (by norm_num) hm a) (fun n _ ↦ differentiable B a n m)).features hm

theorem full_turn (D : Regular B) (a : X) {m : ℕ}
    (hm : (0:ℝ) < m) (H : MagneticTail m (profile B 3 m a)) :
    ∃ ε M : ℝ, 0 < ε ∧ 0 < M ∧ ∀ᶠ n in atTop,
      ∃ u v w, Features m (n+1) (profile B 3 m a n) ε M u v w ∧
      ∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
      {V : Submodule ℝ E} {J : E →L[ℝ] E} {C : Chart.Affine μ d}
      (S : Chart.Section V J n (m+3)), Chart.Isometry C S →
        (∀ x y, ⟪J x,y⟫ = -⟪x,J y⟫) → m+ε < axialAngle S w := by
  obtain ⟨ε,M,he,hM,h⟩ := sequence D a hm H
  refine ⟨ε,M,he,hM,?_⟩
  filter_upwards [h] with n hn
  obtain ⟨u,v,w,hf⟩ := hn
  refine ⟨u,v,w,hf,?_⟩
  intro E _ _ _ V J C S U sk
  obtain ⟨h₁,h₂,h₃,h₄,h₅,_,_,h,_⟩ := hf
  have hw : w ∈ Ioo (0:ℝ) ↑(n+1:ℕ) :=
    ⟨by linarith only [hm,h₁,h₂,h₃],by linarith only [h₄,h₅,hM]⟩
  rwa [winding_formula S U sk B a hw]

theorem one (D : Regular B) (H : Systems B 1) (a : X) :
    ∃ ε M : ℝ, 0 < ε ∧ 0 < M ∧ ∀ᶠ n in atTop,
      ∃ u v w, Features 1 (n+1) (profile B 3 1 a n) ε M u v w ∧
      ∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
      {V : Submodule ℝ E} {J : E →L[ℝ] E} {C : Chart.Affine μ d}
      (S : Chart.Section V J n (1+3)), Chart.Isometry C S →
        (∀ x y, ⟪J x,y⟫ = -⟪x,J y⟫) → 1+ε < axialAngle S w := by
  simpa only [Nat.cast_one] using full_turn D a (m := 1) (by norm_num)
    (by simpa only [Nat.cast_one] using one_tail H a)

theorem three (D : Regular B) (H : Systems B 0) (a : X) :
    ∃ ε M : ℝ, 0 < ε ∧ 0 < M ∧ ∀ᶠ n in atTop,
      ∃ u v w, Features 3 (n+1) (profile B 3 3 a n) ε M u v w ∧
      ∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
      {V : Submodule ℝ E} {J : E →L[ℝ] E} {C : Chart.Affine μ d}
      (S : Chart.Section V J n (3+3)), Chart.Isometry C S →
        (∀ x y, ⟪J x,y⟫ = -⟪x,J y⟫) →
          3+ε < axialAngle S w ∧ 3+ε < exchangeAngle S w := by
  have hr := full_turn D a (m := 3) (by norm_num)
    (by simpa only [Nat.cast_ofNat] using three_tail H a)
  simp only [Nat.cast_ofNat] at hr
  obtain ⟨ε,M,he,hM,h⟩ := hr
  refine ⟨ε,M,he,hM,?_⟩
  filter_upwards [h] with n hn
  obtain ⟨u,v,w,hf,hw⟩ := hn
  refine ⟨u,v,w,hf,?_⟩
  intro E _ _ _ V J C S U sk
  obtain ⟨h₁,h₂,h₃,h₄,h₅,_,_,_,h⟩ := hf
  have hi : w ∈ Ioo (0:ℝ) ↑(n+1:ℕ) :=
    ⟨by linarith only [h₁,h₂,h₃],by linarith only [h₄,h₅,hM]⟩
  exact ⟨hw S U sk,(exchange_formula sk B a S U hi).symm ▸ h⟩

end Laughlin.Guest
