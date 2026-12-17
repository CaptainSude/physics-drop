import Laughlin.ScaleLaw

/-!
# Reading off the physical diameter

We remove the artificial unit diagonal before taking the maximum.
The two fixed endpoints give a lower bound uniform over all shapes.
An upper bound depending only on the shape suffices.
-/
noncomputable section
open MeasureTheory Real Filter Finset
open scoped Topology
namespace Laughlin.Tracer

variable {m : ℕ} [NeZero m] {Y : Type*}

def diameter (D : Distances m) :=
  univ.sup' univ_nonempty (fun p : Fin m × Fin m ↦ if p.1 = p.2 then 0 else D p.1 p.2)

theorem edge_le {i j : Fin m} (hij : i ≠ j) (D : Distances m) :
    D i j ≤ diameter D := by
  simpa [hij, diameter] using le_sup' (s := univ)
    (fun p : Fin m × Fin m ↦ if p.1 = p.2 then (0:ℝ) else D p.1 p.2) (mem_univ (i,j))

theorem diameter_nn (D : Distances m) : 0 ≤ diameter D := by
  simpa [diameter] using le_sup' (s := univ)
    (fun p : Fin m × Fin m ↦ if p.1 = p.2 then (0:ℝ) else D p.1 p.2) (mem_univ (0,0))

theorem diameter_le {D : Distances m} {R : ℝ} (h : 0 ≤ R)
    (hd : ∀ i j, i ≠ j → D i j ≤ R) : diameter D ≤ R := by
  refine sup'_le _ _ fun p _ ↦ ?_
  by_cases e : p.1 = p.2
  · simpa [e] using h
  · simpa [e] using hd _ _ e

theorem measurable_diameter [MeasurableSpace Y] {D : Y → Distances m}
    (h : ∀ i j, Measurable (fun y ↦ D y i j)) : Measurable (fun y ↦ diameter (D y)) := by
  let f := fun p : Fin m × Fin m ↦ fun y ↦ if p.1 = p.2 then 0 else D y p.1 p.2
  have hm : ∀ p ∈ univ, Measurable (f p) := by
    intro p _
    by_cases e : p.1 = p.2
    · simp [f, e]
    · simpa [f, e] using h p.1 p.2
  have he : (fun y ↦ diameter (D y)) = univ.sup' univ_nonempty f := by
    ext y
    rw [Finset.sup'_apply]; rfl
  exact he.symm ▸ (Finset.measurable_sup' univ_nonempty hm)

theorem half_bound {r : ℝ} (hr : 0 < r) (u : Fin m → ℝ) (D : Distances m) :
    diameter (chord r u D) ≤ r * diameter D := by
  have h := mul_nonneg hr.le (diameter_nn D)
  apply diameter_le h
  intro i j hij
  have h₁ : ∀ v, 1 ≤ √(metricFactor r v) := fun v ↦
    by simpa only [sqrt_one] using sqrt_le_sqrt (metric_one r v)
  have h₂ := one_le_mul_of_one_le_of_one_le (h₁ (u i)) (h₁ (u j))
  rw [chord, if_neg hij, div_le_iff₀ (zero_lt_one.trans_le h₂)]
  exact (mul_le_mul_of_nonneg_left (edge_le hij D) hr.le).trans (le_mul_of_one_le_right h h₂)

namespace Six

variable {X : Type*} {d : X → X → ℝ} {a b : X} {L : ℕ → ℝ} {p : Chart X}

def theta (d : X → X → ℝ) (a b : X) (s : ℝ) (p : Chart X) :=
  diameter (distances d a b (point s p))

def logSize (d : X → X → ℝ) (a b : X) (s : ℝ) (p : Chart X) :=
  -log (theta d a b s p) / s

theorem extent (d : X → X → ℝ) (a b : X) (x : Disc X) :
    1 ≤ diameter (anchored d a b x) :=
  edge_le (by decide : (0:Fin 6) ≠ 1) (anchored d a b x)

theorem anchor_bound {s : ℝ} (hs : 0 < s) (ht : 0 < p.1) (d : X → X → ℝ) (a b : X) :
    radius s p.1 / 2 ≤ theta d a b s p := by
  let r := radius s p.1
  have hr : 0 < r := radius_pos _ _
  have h : r ≤ 1 := exp_le_one_iff.mpr (neg_nonpos.mpr (mul_pos hs ht).le)
  refine le_trans ?_ (edge_le (by decide : (0:Fin 6) ≠ 1) (distances d a b (point s p)))
  change r/2 ≤ chord r (radii d a p.2) (anchored d a b p.2) 0 1
  rw [chord, if_neg (by decide : (0:Fin 6) ≠ 1)]
  change r/2 ≤ r * 1 / (√(metricFactor r 1) * √(metricFactor r 0))
  simp only [metricFactor, one_pow, zero_pow (by decide : 2 ≠ 0), mul_one, mul_zero,
    add_zero, sqrt_one]
  exact div_le_div_of_nonneg_left hr.le (by positivity)
    (Real.sqrt_le_iff.mpr ⟨by norm_num, by nlinarith⟩)

theorem logSize_limit (start : ∀ n, 2 ≤ L n) (grows : Tendsto L atTop atTop)
    (ht : 0 < p.1) (d : X → X → ℝ) (a b : X) :
    Tendsto (fun n ↦ logSize d a b (L n) p) atTop (𝓝 p.1) := by
  let R := diameter (anchored d a b p.2)
  have hR : 0 < R := zero_lt_one.trans_le (extent _ _ _ _)
  have hs (n) : 0 < L n := by linarith [start n]
  have hl : Tendsto (fun n ↦ p.1 - log R / L n) atTop (𝓝 p.1) := by
    simpa using (grows.const_div_atTop (log R)).const_sub p.1
  have hu : Tendsto (fun n ↦ p.1 + log 2 / L n) atTop (𝓝 p.1) := by
    simpa using (grows.const_div_atTop (log 2)).const_add p.1
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le hl hu
  · intro n
    have hr := radius_pos (L n) p.1
    have hθ := (half_pos hr).trans_le (anchor_bound (hs n) ht d a b)
    have h : theta d a b (L n) p ≤ radius (L n) p.1 * R :=
      half_bound hr _ _
    have h' := log_le_log hθ h
    rw [log_mul hr.ne' hR.ne', radius, log_exp] at h'
    simp only [logSize]
    rw [sub_div' (hs n).ne', div_le_div_iff_of_pos_right (hs n)]
    linarith
  · intro n
    have hr := radius_pos (L n) p.1
    have h := log_le_log (half_pos hr) (anchor_bound (hs n) ht d a b)
    rw [log_div hr.ne' (by norm_num), radius, log_exp] at h
    simp only [logSize]
    rw [add_div' _ _ _ (hs n).ne', div_le_div_iff_of_pos_right (hs n)]
    linarith

end Six
end Laughlin.Tracer

