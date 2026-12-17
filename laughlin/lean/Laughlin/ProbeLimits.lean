import Laughlin.RowLimits

/-! # Passage to the plane in finite matrix elements -/
noncomputable section
namespace Laughlin.Droplet
open Rim Split Transport MeasureTheory Filter Real Chart Finset
open scoped Topology RealInnerProductSpace ComplexConjugate
variable {n k N j d : ℕ} {s t b ε δ : ℝ} {w : ℕ → ℝ}

theorem matrix_limit (A B : Sheet n) {F : ℕ → Index n → Index n → ℝ} {H : Index n → Index n → ℝ}
    (h : ∀ e f, Tendsto (fun N ↦ F N e f) atTop (𝓝 (H e f))) :
    Tendsto (fun N ↦ A.matrix B (F N)) atTop (𝓝 (A.matrix B H)) := by
  unfold Sheet.matrix
  exact tendsto_finset_sum _ fun e _ ↦ tendsto_finset_sum _ fun f _ ↦ (h e f).const_mul _

theorem mass_limit (A B : Sheet n) :
    Tendsto (fun N ↦ (globe N).mass A B) atTop (𝓝 (sheetPlane.mass A B)) :=
  matrix_limit A B (F := fun N ↦ metric (globe N).w) metric_limit

theorem energy_limit (A B : Sheet n) (s) :
    Tendsto (fun N ↦ (globe N).energy s A B) atTop (𝓝 (sheetPlane.energy s A B)) := by
  unfold Scale.energy
  apply matrix_limit
  intro e f
  have hp := (spin_scale.const_mul s).sqrt
  exact (bulk_limit e f).add ((decay_limit s).mul
    ((contact_limit hp e f).add (contact_limit hp.neg e f)))

theorem factor_limit (n k) :
    Tendsto (fun N ↦ (globe N).factor n k) atTop (𝓝 (sheetPlane.factor n k)) :=
  (spin_scale.pow _).div (((table 2 n).sum_limit _).comp flux_limit).sqrt
    (sqrt_pos.mpr (table 2 n).denominator).ne'

namespace Scale
variable (D : Scale)

def probe (A : Sheet n) (k) := D.factor n k * D.mass (slot n k) A
def kinetic (s : ℝ) (A : Sheet n) (k) := D.factor n k * D.energy s (slot n k) A

def tangentTest (A : Sheet n) (s a : ℝ) :=
  ∑ k ∈ range (n+1), (frequency a k * s^k) * D.probe A k

def groundTest (A : Sheet n) (s : ℝ) :=
  ∑ k ∈ range (n+1), s^k * D.kinetic s A k

end Scale

theorem probe_limit (A : Sheet n) (k) :
    Tendsto (fun N ↦ (globe N).probe A k) atTop (𝓝 (sheetPlane.probe A k)) :=
  (factor_limit n k).mul (mass_limit _ _)

theorem ground_limit (A : Sheet n) (s) :
    Tendsto (fun N ↦ (globe N).groundTest A s) atTop (𝓝 (sheetPlane.groundTest A s)) := by
  unfold Scale.groundTest Scale.kinetic
  exact tendsto_finset_sum _ fun k _ ↦
    ((factor_limit n k).mul (energy_limit _ _ _)).const_mul _

theorem tangent_limit (P : Pool) (A : Sheet n) (s) :
    Tendsto (fun N ↦ (globe N).tangentTest A s (center N s)) atTop
      (𝓝 (sheetPlane.tangentTest A s (correction G s))) := by
  unfold Scale.tangentTest frequency
  exact tendsto_finset_sum _ fun k _ ↦
    (((tendsto_const_nhds.sub (center_limit P s)).mul_const _).mul (probe_limit A k))

end Laughlin.Droplet
