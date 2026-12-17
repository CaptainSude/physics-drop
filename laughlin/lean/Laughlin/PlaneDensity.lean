import Laughlin.BargmannRows

/-!
# The one-point density relative to d²z/(3π)

A tag at the origin in a gas with no holes creates an independent
three-hole density formula, with a nontrivial normalization.
-/
noncomputable section
namespace Laughlin.Rim
open Chart MeasureTheory Real Finset Filter
open scoped ComplexConjugate Topology ENNReal
variable {n m q i j : ℕ}

variable {p : Bool}

/-- n+1 electrons and m holes at the origin. -/
def planarDensity (m n : ℕ) (y : ℂ) :=
  3 * (((n:ℝ)+1) * exp (-‖y‖^2)*slice m n y/mass plane m (n+1))

theorem weighted_fibers {ι : Type*} (s : Finset ι) (j : ι → ℕ) (v : ι → ℝ)
    (a b z : ℝ) :
    gaussian (fun k ↦ a * (∑ i ∈ s with j i = k, v i) / b) z =
      a * exp (-z) * (∑ i ∈ s, (flat (j i))⁻¹ * z^(j i) * v i) / b := by
  rw [gaussian,tsum_eq_sum (s := s.image j)]
  · rw [← sum_fiberwise_of_maps_to (s := s) (t := s.image j) (g := j)
      (fun i hi ↦ mem_image_of_mem _ hi) (f := fun i ↦ (flat (j i))⁻¹ * z^(j i) * v i),
      mul_sum,mul_sum,sum_div]
    refine sum_congr rfl fun k _ ↦ ?_
    have he : (∑ i ∈ s with j i = k, (flat (j i))⁻¹ * z^(j i) * v i) =
        (flat k)⁻¹ * z^k * ∑ i ∈ s with j i = k, v i := by
      rw [mul_sum]
      exact sum_congr rfl fun i hi ↦ by rw [(mem_filter.mp hi).2]
    rw [he]; ring
  intro k hk
  have e : s.filter (fun i ↦ j i = k) = ∅ := eq_empty_iff_forall_notMem.mpr fun i hi ↦
    hk (mem_image.mpr ⟨i,mem_filter.mp hi⟩)
  rw [e,sum_empty,mul_zero,zero_div,mul_zero]

theorem planar_one (m n : ℕ) (y : ℂ) :
    planarDensity m (n+1) y = 3 * gaussian (planar m false n) (‖y‖^2) := by
  let T := table m (n+2)
  have h := planar_section (e := id) (s := T.rows) (m := m) (n := n+1) (Set.injOn_id _) (a := T.coeff)
    (fun i hi j hj ↦ (T.sum i hi).trans (T.sum j hj).symm) T.value y
  rw [planarDensity,T.plane,h,Nat.cast_succ,show (n:ℝ)+1+1 = n+2 by ring]
  apply congrArg (3 * ·)
  exact (weighted_fibers T.rows (fun e ↦ e 0) (fun e ↦ ‖T.coeff e‖^2 * volume flat e)
    (factor false n) (T.sumWeight T.rows flat) (‖y‖^2)).symm

theorem tag_volume (e : Index (n+2)) (he : e 0 = 0) :
    volume flat e = volume flat (tail e) := by
  have hv : volume flat e = flat (e 0)*volume flat (tail e) := Fin.prod_univ_succ _
  simpa [he,flat] using hv

theorem planar_tag (n : ℕ) (y : ℂ) :
    gaussian (planar 0 true n) (‖y‖^2) =
    factor true n * exp (-‖y‖^2) * slice 3 n y / mass plane 0 (n+2) := by
  let T := table 0 (n+2)
  have hs := planar_section (tail_unique T) (tail_same T) (conditional T) y
  have h := weighted_fibers (T.rows.filter fun e ↦ e 0 = 0) (fun e ↦ tail e 0)
    (fun e ↦ ‖T.coeff e‖^2 * volume flat e) (factor true n) (T.sumWeight T.rows flat) (‖y‖^2)
  apply h.trans
  rw [hs,T.plane]
  congr 2
  apply sum_congr rfl
  intro i hi
  rw [tag_volume i (mem_filter.mp hi).2]

end Laughlin.Rim
