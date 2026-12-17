import Laughlin.PluralSmooth
import Laughlin.PluralPhase

/-! # Agreement with the homogeneous section at every electron configuration -/
noncomputable section
namespace Laughlin.Occupied.Cut
open Finset Real
open Jets hiding sq
open scoped ComplexConjugate InnerProductSpace
variable {n q k m : ℕ} {i j : Fin n} {I : Occupation n}
open Transport.Orbital
variable {r s : Pair} {u v : Fin (q+1) → ℂ} {A : Fin m → Pair}
open Chart
variable {p : Config m} {w : Space (q+1)}
variable {y : Fin n → Pair} {C : Turn}

theorem extend_wave {a : ℂ} {x : Space (flux n m+1)}
    (h : ∀ y, a * chart _ n x y = wave p y) (r : Fin n → Pair) :
    a * sampleAt _ r x = exteriorWave (sites p) r := by
  apply extend_points (f := fun v ↦ a * sampleAt _ v x)
    (continuous_const.mul ((sample_continuous _ _).clm_apply continuous_const)) (wave_continuous _)
  intro y hy
  let z := fun i ↦ y i false
  let u := fun i ↦ y i true / y i false
  have he : y = fun i ↦ z i • sites u i := by
    funext i b
    cases b
    · exact (mul_one _).symm
    exact (mul_div_cancel₀ _ (hy i)).symm
  rw [he,scaled_sample,scaled_wave,affine_sample,affine_wave,mul_left_comm,h]

theorem reverse_move {z : Config m} (hz : ∀ i, z i ≠ 0)
    (hc : ∀ i, C.f (A i) = z i • sites p i) : Moves C.back (sites p) A := by
  intro i
  have he : sites p i = (z i)⁻¹ • C.f (A i) := by rw [hc,inv_smul_smul₀ (hz i)]
  exact ⟨(z i)⁻¹,by rw [he,map_smul,C.back_apply]⟩

theorem send_zero {A' : Fin m → Pair} (hq : 2 ≤ q) (h : Moves C A A') (hw : w ∈ zero A q) :
    C.Γ q w ∈ zero A' q := by
  refine ⟨(zero_energy _).mp ?_,retained_move C h w hw.2⟩
  exact (preserves C hq w).trans ((zero_energy _).mpr hw.1)

end Laughlin.Occupied.Cut
