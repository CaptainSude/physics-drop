import Laughlin.MonomialEnergy
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

/-! # The fixed-particle limit of the interaction and coherent evaluation -/
noncomputable section
namespace Laughlin.Droplet
open Rim Split Transport MeasureTheory Filter Real Chart Finset
open scoped Topology RealInnerProductSpace ComplexConjugate
variable {n k N j d : ℕ} {s t b ε δ : ℝ} {w : ℕ → ℝ}

theorem orbital_limit (j) : Tendsto (fun N ↦ (globe N).w j) atTop (𝓝 (flat j)) :=
  (weight_limit j).comp flux_limit

theorem flat_positive (j) : 0 < flat j := Nat.cast_pos.mpr (Nat.factorial_pos _)

theorem volume_limit (e : Index n) :
    Tendsto (fun N ↦ Rim.volume (globe N).w e) atTop (𝓝 (Rim.volume flat e)) :=
  tendsto_finset_prod _ fun _ _ ↦ orbital_limit _

theorem row_normalization (hd : 0 < d) : 0 < rowNorm flat d := by
  unfold rowNorm
  refine sum_pos' (fun i _ ↦ div_nonneg (sq_nonneg _) (mul_pos (flat_positive _) (flat_positive _)).le)
    ⟨0,by simp,?_⟩
  rw [Nat.sub_zero,Nat.cast_zero,sub_zero]
  exact div_pos (by positivity) (mul_pos (flat_positive _) (flat_positive _))

theorem row_limit (d) : Tendsto (fun N ↦ rowNorm (globe N).w d) atTop (𝓝 (rowNorm flat d)) := by
  unfold rowNorm
  exact tendsto_finset_sum _ fun i _ ↦ tendsto_const_nhds.div
    ((orbital_limit _).mul (orbital_limit _)) (mul_pos (flat_positive _) (flat_positive _)).ne'

theorem metric_limit (e f : Index n) :
    Tendsto (fun N ↦ metric (globe N).w e f) atTop (𝓝 (metric flat e f)) := by
  by_cases h : e = f
  · simp only [metric,if_pos h]
    exact volume_limit _
  simp [metric,h]

theorem bulk_limit (e f : Index n) :
    Tendsto (fun N ↦ pairEntry (globe N).w e f) atTop (𝓝 (pairEntry flat e f)) := by
  match n with
  | 0 | 1 => simp [pairEntry]
  | n+2 =>
    by_cases h : Rim.tail (Rim.tail e) = Rim.tail (Rim.tail f) ∧ grade e = grade f ∧ 0 < grade e
    · simp only [pairEntry,if_pos h]
      exact (tendsto_const_nhds.div (row_limit _) (row_normalization h.2.2).ne').mul (volume_limit _)
    simp [pairEntry,h]

theorem contact_limit {u : ℕ → ℝ} (h : Tendsto u atTop (𝓝 b)) (e f : Index n) :
    Tendsto (fun N ↦ contact (globe N).w (u N) e f) atTop (𝓝 (contact flat b e f)) := by
  cases n with
  | zero => simp [contact]
  | succ n =>
    by_cases he : Rim.tail e = Rim.tail f
    · simp only [contact,if_pos he]
      exact ((h.pow _).const_mul _).mul (volume_limit _)
    simp [contact,he]

theorem decay_limit (s) :
    Tendsto (fun N ↦ (globe N).decay s) atTop (𝓝 (sheetPlane.decay s)) := by
  let g (q : ℕ) := s*(3/4)/((q:ℝ)+1)
  have hg : Tendsto (fun q : ℕ ↦ (q:ℝ)*g q) atTop (𝓝 (s*(3/4))) := by
    have hz : Tendsto (fun q : ℕ ↦ (q:ℝ)+1) atTop atTop :=
      tendsto_atTop_mono (fun _ ↦ le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop
    have hv := (tendsto_const_nhds (x:=s*(3/4))).sub (hz.const_div_atTop (s*(3/4)))
    rw [sub_zero] at hv
    refine hv.congr fun q ↦ ?_
    dsimp [g]
    field_simp
    ring
  have he := (Real.tendsto_one_add_pow_exp_of_tendsto hg).comp flux_limit
  change Tendsto _ _ (𝓝 (exp (-(s*(3/4)))))
  rw [Real.exp_neg]
  apply (he.inv₀ (exp_pos _).ne').congr'
  filter_upwards [eventually_ge_atTop 1] with N hn
  have hf : (flux N 2:ℝ)+1 = 3*(N:ℝ) := by exact_mod_cast flux_two hn
  have hi : g (flux N 2) = s*length N := by
    unfold g length
    rw [hf]
    have : 0 < (N:ℝ) := by positivity
    field_simp
  simp only [Function.comp_apply,hi,globe]

end Laughlin.Droplet
