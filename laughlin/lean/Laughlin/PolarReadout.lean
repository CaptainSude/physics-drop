import Laughlin.PolarLab

/-! # The exact Bernstein polynomial seen by a polar observer -/
noncomputable section
namespace Laughlin.Rim
open Transport MeasureTheory Real Filter Sphere Finset
open scoped RealInnerProductSpace Topology

variable {X : Type*} {Θ : Type} [MeasurableSpace X] [MeasurableSpace Θ]
  {μ : Measure X} {d : X → X → ℝ} {ν : Measure Θ} {R : Angle ν}
  {B : Axes μ d R} {a : X} {n k m j : ℕ} {K : ℝ}
  [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

attribute [local instance] Specimen.normed Specimen.inner Specimen.finite
  Specimen.finA Specimen.finB Specimen.zeroA Specimen.zeroB

def polynomial (q : ℕ) (c : ℕ → ℝ) (x : ℝ) := ∑ j ∈ range (q+1), bin q x j*c j

namespace PolarLab
variable (L : PolarLab B a m n K)

omit [IsProbabilityMeasure μ] in
theorem readout (p : Bool) {x : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) :
    let w := L.F.P.sector.w
    let v := if p then L.F.P.down a w else w
    ‖L.F.P.down (Guest.along B a x) v‖^2 =
      polynomial (Chart.flux (n+2) m) (filled m p n) x := by
  letI := L.prob
  let q := Chart.flux (n+2) m
  have h := L.layers.read_square (table m (n+2)) L.radial le_rfl (fun j ↦ √(bin q x j)) p
  rw [L.top,Stack.read,Modes.pre] at h
  dsimp only
  rw [L.meridian x hx,ContinuousLinearMap.sum_apply,L.pole]
  simpa only [ContinuousLinearMap.smul_apply] using h.trans
    (show (∑ j ∈ range (q+1), √(bin q x j)^2 * L.layers.occ p (n+2) j) =
      polynomial q (filled m p n) x from sum_congr rfl fun j hj ↦ by
        have ht : L.layers.occ p (n+2) j = filled m p n j :=
          L.layers.formula _ L.radial le_rfl (Nat.le_of_lt_succ (mem_range.mp hj)) _
        rw [sq_sqrt (bin_nn hx _ _),ht])

include L in
theorem one_body {x : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) :
    Tracer.Plasma.rho μ d (fun _ : Fin m ↦ a) (n+1) (Guest.along B a x) =
      Transport.factor (n+2) m * polynomial (Chart.flux (n+2) m) (filled m false n) x := by
  rw [← (L.F.body.evaluate.probabilities _ a).1,L.F.P.occupation_form,real_inner_self_eq_norm_sq]
  exact congrArg (_ * ·) (L.readout false hx)

include L in
theorem pair_body {x : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) :
    Tracer.Plasma.second μ d (fun _ : Fin m ↦ a) n a (Guest.along B a x) =
      Transport.factor (n+2) m ^ 2 * polynomial (Chart.flux (n+2) m) (filled m true n) x := by
  rw [← (L.F.body.evaluate.probabilities a _).2,L.F.P.ordered_form,real_inner_self_eq_norm_sq]
  exact congrArg (_ * ·) (L.readout true hx)

end PolarLab

def multiplier (m : ℕ) (pair : Bool) (n : ℕ) :=
  if pair then (((n+2:ℕ):ℝ)/(n+1:ℕ))*Transport.factor (n+2) m ^ 2
  else Transport.factor (n+2) m

def size (pair : Bool) (n : ℕ) := if pair then n+1 else n+2
def finiteCurve (m : ℕ) (p : Bool) (n : ℕ) (u : ℝ) :=
  multiplier m p n * polynomial (Chart.flux (n+2) m) (filled m p n) (u/size p n)

namespace PolarSystems

theorem one (H : PolarSystems B 1) (a : X) :
    ∀ᶠ n in atTop, ∀ u ∈ Set.Icc (0:ℝ) (size false n : ℝ),
      Guest.profile B 3 1 a (n+1) u = finiteCurve 1 false n u := by
  obtain ⟨K,_,h⟩ := H
  filter_upwards [h] with n hn
  obtain ⟨L⟩ := hn a
  intro u hu
  have hx : u / (size false n:ℝ) ∈ Set.Icc (0:ℝ) 1 :=
    ⟨div_nonneg hu.1 (Nat.cast_nonneg _),(div_le_one (by simp [size]; positivity)).mpr hu.2⟩
  have he := Guest.physical μ d a (n+1) 1
  rw [Nat.cast_one] at he
  rw [Guest.profile,Guest.radial,he]
  exact L.one_body hx

theorem three (H : PolarSystems B 0) (a : X) :
    ∀ᶠ n in atTop, ∀ u ∈ Set.Icc (0:ℝ) (size true n : ℝ),
      Guest.profile B 3 3 a n u = finiteCurve 0 true n u := by
  obtain ⟨K,_,h⟩ := H
  filter_upwards [h] with n hn
  obtain ⟨L⟩ := hn a
  intro u hu
  have hx : u / (size true n:ℝ) ∈ Set.Icc (0:ℝ) 1 :=
    ⟨div_nonneg hu.1 (Nat.cast_nonneg _),(div_le_one (by simp [size]; positivity)).mpr hu.2⟩
  rw [Guest.profile,Guest.radial,triple B (fun _ : Fin 0 ↦ a)]
  change _ * Tracer.Plasma.second _ _ _ n a (Guest.along B a (u/size true n)) = _
  rw [L.pair_body hx,← mul_assoc]
  rfl

end PolarSystems
end Laughlin.Rim
