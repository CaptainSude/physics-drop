import Laughlin.MonopoleSynthesis

/-! # Positivity and the exact kernel of the shifted kinetic form -/
noncomputable section
namespace Laughlin.Occupied.Mobile
open Chart Finset MeasureTheory Filter Tracer
open Transport.Orbital
open scoped ComplexConjugate Topology
variable {n m k q : ℕ}
open Globe
variable {A : Fin m → Point}

theorem band_eq : band n m 0 = LinearMap.range (synth (n := n) (m := m)) := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨l,hl,j,r,v,rfl⟩
    obtain rfl := level_pos _ hl
    have hr : r = 0 := funext fun i ↦ Fin.eq_zero (r i)
    subst r
    exact ⟨_,synth_single j v⟩
  rintro _ ⟨x,rfl⟩
  exact synth_mem _

theorem free_zero (x : SectionSpace n m) :
    Summable (residual x) ∧ kinetic x = 0 ↔ x ∈ band n m 0 := by
  constructor
  · rintro ⟨hs,h⟩
    have hr : residual x 0 ≤ 0 := (hs.le_tsum 0 (fun _ _ ↦ sq_nonneg _)).trans_eq h
    have hd : Metric.infDist x (band n m 0) = 0 := by
      simpa [residual] using (le_antisymm hr (sq_nonneg _))
    have hc : IsClosed (band n m 0 : Set (SectionSpace n m)) := by
      rw [band_eq]
      exact Submodule.closed_of_finiteDimensional _
    exact hc.closure_subset ((Metric.mem_closure_iff_infDist_zero
      ⟨_,(band n m 0).zero_mem⟩).mpr hd)
  intro hx
  have h : residual x = (0 : ℕ → ℝ) := by
    funext k
    rw [residual,Metric.infDist_zero_of_mem
      (show x ∈ (band n m k : Set (SectionSpace n m)) from increasing (Nat.zero_le _) hx)]
    simp
  rw [kinetic,h]
  exact ⟨summable_zero,tsum_zero⟩

end Laughlin.Occupied.Mobile
