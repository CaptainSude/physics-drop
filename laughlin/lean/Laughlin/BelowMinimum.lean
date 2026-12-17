import Laughlin.Successor

/-! # Angular momentum below the lowest admissible degree -/
noncomputable section
namespace Laughlin.Split
open Rim
open Transport MeasureTheory Real Chart Finset
open scoped RealInnerProductSpace

variable {E α : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Fintype α] [Zero α]
  {H : E → ℝ} {F : Submodule ℝ E} {S : Resolution α H F}
  {U : Flow S} {μ : Measure ℂ} {n m q j : ℕ}

variable {k i l : ℕ} {s t : ℝ} {D : Band U μ q 2 n} {B M : Op E}
  {b c : ℕ → Op E} {x : ℕ → E}
open Filter
open scoped Topology

theorem below {V : Config n → ℂ} (h : Extra (0 : Config m) q V)
    (hd : Pure j V) (hj : j < level m n) : V = 0 := by
  obtain ⟨c,hc⟩ := h.limit (𝓝[≠] (0:ℂ)) univ 0
  funext z
  by_cases hz : regular (0 : Config m) z
  · have ht : Tendsto (fun t : ℂ ↦ t • z) (𝓝[≠] 0) (𝓝 0) := by
      simpa using (tendsto_nhdsWithin_of_tendsto_nhds
        (s := ({0}:Set ℂ)ᶜ) ((continuous_id.smul (continuous_const (y := z))).tendsto 0))
    have hu : ∀ᶠ t : ℂ in 𝓝[≠] 0, t ≠ 0 := self_mem_nhdsWithin
    have hv := hc (fun t ↦ t • z) ht (hu.mono fun _ h' ↦ scaled_regular hz h') (by simp)
    have hp := (tendsto_nhdsWithin_of_tendsto_nhds (s := ({0}:Set ℂ)ᶜ)
      ((show Tendsto (fun t : ℂ ↦ t) (𝓝 0) (𝓝 0) from tendsto_id).pow (level m n-j))).mul hv
    rw [zero_pow (Nat.sub_ne_zero_of_lt hj),zero_mul] at hp
    have hh : Tendsto (fun _ : ℂ ↦ V z / polarWave m z) (𝓝[≠] 0) (𝓝 0) := by
      apply hp.congr'
      filter_upwards [hu] with t ht'
      change t^(level m n-j)*(V (t • z)/polarWave m (t • z)) = _
      rw [hd,wave_degree m n,← mul_div_assoc,← mul_assoc,← pow_add,
        Nat.sub_add_cancel hj.le,mul_div_mul_left _ _ (pow_ne_zero _ ht')]
    exact (div_eq_zero_iff.mp (tendsto_nhds_unique tendsto_const_nhds hh)).resolve_right
      (wave_ne hz)
  exact not_ne_iff.mp (mt (h.regular_of_ne (x := z)) hz)

theorem low {z : E} (h : Pure j (D.eval z)) (hv : z ∈ D.space) (hz : z ∈ F)
    (hj : j < level 2 n) : z = 0 := by
  apply D.faithful hv D.space.zero_mem
  rw [map_zero]
  exact below ((D.constraints z hv).mp hz) h hj

end Laughlin.Split
