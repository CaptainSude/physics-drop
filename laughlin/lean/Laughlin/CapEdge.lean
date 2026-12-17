import Laughlin.StrongCoupling

/-!
# A rescaled edge on a cap

The moving anchor x need not coincide with the cap center b.
The mass of this edge is O(r²) uniformly in both of them.
-/
noncomputable section
namespace Laughlin.Weighted
open MeasureTheory Real Function
open Tracer

def edge (a r u : ℝ) := singular a (1/3) * (1+singular a (u/r))
def edgeCost (a : ℝ) := singular a (1/3) * (1+innerCost 1 a)

theorem edge_pos (a r u) : 0 < edge a r u :=
  mul_pos (singular_pos ..) (add_pos one_pos (singular_pos ..))

theorem edgeCost_nn (a) : 0 ≤ edgeCost a := by
  unfold edgeCost innerCost
  exact mul_nonneg (singular_pos ..).le
    (add_nonneg zero_le_one (mul_nonneg (by positivity) (tsum_nonneg fun _ ↦ (exp_pos _).le)))

variable {a r u v δ : ℝ}

theorem edge_le (ha : 0 ≤ a) (hr : 0 < r) (hu : 0 < u) (hv : 0 < v)
    (hd : 0 ≤ δ) (h : v ≤ u + 2*r) :
    singular a ((u+δ)/(v+δ)) ≤ edge a r u := by
  have hv' : 0 < v+δ := by positivity
  rcases le_total r u with h'|h'
  · apply (singular_anti ha (by norm_num : (0:ℝ)<1/3)
      ((le_div_iff₀ hv').mpr (by linarith))).trans
    exact le_mul_of_one_le_right (singular_pos ..).le (le_add_of_nonneg_right (singular_pos ..).le)
  have h₁ : 1/3 * (u/r) ≤ (u+δ)/(v+δ) := by
    apply (le_div_iff₀ hv').mpr
    field_simp
    nlinarith
  apply (singular_anti ha (by positivity) h₁).trans
  rw [singular_mul a (by norm_num : (0:ℝ)<1/3) (div_pos hu hr)]
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) (singular_pos ..).le

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {d : X → X → ℝ}

def cap (d : X → X → ℝ) (b : X) (r : ℝ) := {x | d b x ≤ r}

def capEdge (d : X → X → ℝ) (b : X) (a r : ℝ) (x : X) :=
  (cap d b r).indicator (fun z ↦ edge a r (d x z))

variable (G : SphereArea μ d)
include G

theorem cap_meas (b r) : MeasurableSet (cap d b r) :=
  measurableSet_le (G.area b).meas measurable_const

theorem cap_bound (b) (hr : 0 < r) : μ.real (cap d b r) ≤ r^2 := by
  simpa only [one_mul] using (G.area b).ball _ hr

variable [IsFiniteMeasure μ]

theorem local_growth (x b) (hr : 0 < r) :
    AreaGrowth (μ.restrict (cap d b r)) (fun z ↦ d x z / r) (r^2) where
  meas := (G.area x).meas.div_const _
  nn := fun z ↦ div_nonneg ((G.area x).nn z) hr.le
  total := by rw [measureReal_restrict_apply_univ]; exact cap_bound G b hr
  ball s hs := by
    rw [measureReal_restrict_apply (measurableSet_le ((G.area x).meas.div_const _) measurable_const)]
    apply le_trans _ (show μ.real (cap d x (s*r)) ≤ r^2*s^2 from
      (cap_bound G x (mul_pos hs hr)).trans_eq (by ring))
    exact measureReal_mono fun _ h ↦ (div_le_iff₀ hr).mp h.1

theorem cap_edge (b) (hr : 0 < r) (ha : 0 ≤ a) (ha' : a < 2) :
    RowBound μ (capEdge d b a r) (edgeCost a * r^2) := by
  have h x := (local_growth G x b hr).inner ha ha'
  have hi (x) : Integrable (capEdge d b a r x) μ := by
    apply (integrable_indicator_iff (cap_meas G _ _)).mpr
    exact ((integrable_const (1:ℝ)).add (h x).1).const_mul _
  refine ⟨?_,fun x y ↦ Set.indicator_nonneg (fun _ _ ↦ (edge_pos ..).le) y,hi,?_⟩
  · have he : uncurry (capEdge d b a r) =
        (Prod.snd ⁻¹' cap d b r).indicator (fun p : X × X ↦ edge a r (d p.1 p.2)) := by
      funext p
      change capEdge d b a r p.1 p.2 = _
      unfold capEdge
      by_cases hp : p.2 ∈ cap d b r
      · rw [Set.indicator_of_mem hp,Set.indicator_of_mem (show p ∈ Prod.snd ⁻¹' cap d b r from hp)]
      rw [Set.indicator_of_notMem hp,Set.indicator_of_notMem (show p ∉ Prod.snd ⁻¹' cap d b r from hp)]
    rw [he]
    exact (measurable_const.mul (measurable_const.add
      (measurable_singular (G.meas.div_const _) _))).indicator
      (measurable_snd (cap_meas G ..))
  intro x
  rw [capEdge,integral_indicator (cap_meas G ..)]
  unfold edge
  rw [integral_const_mul,integral_add (integrable_const _) (h x).1,setIntegral_const,
    smul_eq_mul,mul_one]
  apply (mul_le_mul_of_nonneg_left (add_le_add (cap_bound G b hr) (h x).2)
    (singular_pos a (1/3)).le).trans
  unfold edgeCost innerCost
  exact le_of_eq (by ring)

end Laughlin.Weighted

