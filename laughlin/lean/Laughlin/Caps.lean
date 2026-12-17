import Laughlin.Diameter

/-!
# Product volumes on the unit sphere

For a fixed center a the half-chord ball of radius r ≤ 1 occupies
a fraction r² of the area. A ball around a random root is treated by
Fubini. These volume identities are independent of the electronic state.
-/

noncomputable section
open MeasureTheory Real Set Filter
namespace Laughlin.Tracer

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}
  {n : ℕ} {d : X → X → ℝ} {r : ℝ}

structure SphereArea (μ : Measure X) (d : X → X → ℝ) : Prop extends Geometry μ d 1 where
  self : ∀ x, d x x = 0
  cap : ∀ x r, 0 < r → r ≤ 1 → μ.real {y | d x y ≤ r} = r^2
  unit : ∀ x y, d x y ≤ 1

def rooted (d : X → X → ℝ) (n : ℕ) (r : ℝ) :=
  {x : Fin (n+1) → X | ∀ j : Fin n, d (x 0) (x (Fin.succAbove 0 j)) ≤ r}

def size (d : X → X → ℝ) (x : Fin (n+1) → X) := diameter (matrix d x)

namespace SphereArea
variable (G : SphereArea μ d)
include G

theorem meas_pair (i j : Fin (n+1)) :
    Measurable (fun x : Fin (n+1) → X ↦ d (x i) (x j)) := by
  have h : Measurable (fun x : Fin (n+1) → X ↦ (x i, x j)) :=
    (measurable_pi_apply i).prodMk (measurable_pi_apply j)
  exact G.meas.comp h

theorem meas_size (n : ℕ) : Measurable (fun x : Fin (n+1) → X ↦ size d x) := by
  apply measurable_diameter
  intro i j
  by_cases hij : i = j
  · simp [matrix, hij]
  · simpa only [matrix, if_neg hij] using G.meas_pair i j

theorem meas_rooted (n : ℕ) (r : ℝ) : MeasurableSet (rooted d n r) := by
  rw [rooted, setOf_forall]
  exact MeasurableSet.iInter (fun _ ↦ measurableSet_le (G.meas_pair _ _) measurable_const)

theorem root_volume [IsProbabilityMeasure μ] (n : ℕ) (hr : 0 < r) (hr' : r ≤ 1) :
    (configMeasure μ (n+1)).real (rooted d n r) = (r^2)^n := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) ↦ X) 0
  let E := {p : X × (Fin n → X) | ∀ j, d p.1 (p.2 j) ≤ r}
  have he : rooted d n r = e ⁻¹' E := by rfl
  have hm : MeasurableSet E := by
    unfold E
    rw [setOf_forall]
    apply MeasurableSet.iInter
    intro j
    have h : Measurable (fun p : X × (Fin n → X) ↦ (p.1,p.2 j)) :=
      measurable_fst.prodMk ((measurable_pi_apply j).comp measurable_snd)
    exact measurableSet_le (G.meas.comp h) measurable_const
  have hp : MeasurePreserving (⇑e) (configMeasure μ (n+1)) (μ.prod (configMeasure μ n)) :=
    measurePreserving_piFinSuccAbove _ _
  have hx : ∀ x, (configMeasure μ n) (Prod.mk x ⁻¹' E) = ENNReal.ofReal ((r^2)^n) := by
    intro x
    have hv : Prod.mk x ⁻¹' E = Set.univ.pi (fun _ : Fin n ↦ {y | d x y ≤ r}) := by
      ext u; simp [E, Set.mem_pi]
    have hc := congrArg ENNReal.ofReal (G.cap x r hr hr')
    rw [ofReal_measureReal] at hc
    rw [hv, Measure.pi_pi]
    simp [hc, ENNReal.ofReal_pow (sq_nonneg r)]
  rw [measureReal_def, he, hp.measure_preimage hm.nullMeasurableSet, Measure.prod_apply hm]
  simp_rw [hx]
  simp [ENNReal.toReal_ofReal (by positivity : 0 ≤ (r^2)^n)]

theorem edge (x : Fin (n+1) → X) (i j) : d (x i) (x j) ≤ size d x := by
  by_cases hij : i = j
  · rw [hij, G.self]; exact diameter_nn _
  · simpa only [matrix, if_neg hij, size] using edge_le hij (matrix d x)

theorem within {x : Fin (n+1) → X} (hx : x ∈ rooted d n r)
    (hr : 0 ≤ r) (i : Fin (n+1)) : d (x 0) (x i) ≤ r := by
  by_cases h : i = 0
  · simpa [h, G.self] using hr
  obtain ⟨j,rfl⟩ := Fin.exists_succAbove_eq h
  exact hx j

theorem near {x : Fin (n+1) → X} (hx : x ∈ rooted d n r)
    (hr : 0 ≤ r) (i j : Fin (n+1)) : d (x i) (x j) ≤ 2*r := by
  have h := G.triangle (x i) (x 0) (x j)
  rw [G.symm (x i) (x 0)] at h
  linarith [G.within hx hr i, G.within hx hr j]

theorem small_volume [IsProbabilityMeasure μ] (n : ℕ) (hr : 0 < r) (hr' : r ≤ 1) :
    (configMeasure μ (n+1)).real {x | size d x < r} ≤ (r^2)^n := by
  rw [← G.root_volume n hr hr']
  exact measureReal_mono fun x hx j ↦ (G.edge x _ _).trans (le_of_lt hx)

theorem remote {x : Fin (n+1) → X} (hr : 0 ≤ r) (hx : 2*r < size d x)
    (i : Fin (n+1)) : ∃ j : Fin n, r < d (x i) (x (i.succAbove j)) := by
  by_contra! h
  have h' : ∀ k, d (x i) (x k) ≤ r := by
    intro k
    by_cases hi : k = i
    · simpa [hi, G.self] using hr
    obtain ⟨j,rfl⟩ := Fin.exists_succAbove_eq hi
    exact h j
  apply hx.not_ge
  refine diameter_le (by positivity) ?_
  intro j k hjk
  rw [matrix, if_neg hjk]
  have he := G.triangle (x j) (x i) (x k)
  rw [G.symm (x j) (x i)] at he
  linarith [h' j,h' k]

end SphereArea
end Laughlin.Tracer

