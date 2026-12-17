import Laughlin.LoopLocal

/-! # Independence of the extension beyond the physical interval -/
noncomputable section
namespace Laughlin.Braid
open Chart Filter MeasureTheory Set Real
open scoped Topology ComplexConjugate
variable {m n N : ℕ} {z w : ℝ → Config m} {t r : ℝ}
open Occupied
variable {T : ℝ}

def Agree (z w : ℝ → Config m) := ∀ t ∈ Icc (0:ℝ) 1, z =ᶠ[𝓝 t] w

namespace Agree
variable (H : Agree z w)
include H

theorem at_time (ht : t ∈ Icc (0:ℝ) 1) : z t = w t := (H t ht).eq_of_nhds

theorem tangent (ht : t ∈ Icc (0:ℝ) 1) : speed z t = speed w t := by
  funext i
  have he : (fun t ↦ z t i) =ᶠ[𝓝 t] fun t ↦ w t i :=
    (H t ht).mono fun _ hi ↦ congrFun hi _
  exact he.deriv_eq

theorem geometry : angle (field z) = angle (field w) := by
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le zero_le_one]
  intro t ht
  rw [field,field,H.at_time ht,H.tangent ht]

theorem statistics : angle (turn z) = angle (turn w) := by
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le zero_le_one]
  intro t ht
  rw [turn,turn,H.at_time ht,H.tangent ht]

theorem angleAt (N : ℕ) : Braid.angleAt N z = Braid.angleAt N w := by
  rw [Braid.angleAt,Braid.angleAt,H.geometry,H.statistics]

theorem record (N : ℕ) (T : ℝ) : Lab.braid N z T = Lab.braid N w T := by
  funext c
  apply propext
  have he := H.at_time (left_mem_Icc.mpr zero_le_one)
  constructor
  · rintro ⟨u,hn,hc,hz,hd,ha⟩
    exact ⟨u,hn,hc,by rw [← he]; exact hz,fun t ht ↦ by rw [← H.at_time ht]; exact hd t ht,ha⟩
  rintro ⟨u,hn,hc,hz,hd,ha⟩
  exact ⟨u,hn,hc,by rw [he]; exact hz,fun t ht ↦ by rw [H.at_time ht]; exact hd t ht,ha⟩

theorem result (N : ℕ) (T : ℝ) : Lab.result N z T = Lab.result N w T := by
  classical
  let read (P : ℂ → Prop) := if h : ∃! x, P x then h.exists.choose else 0
  exact congrArg read (H.record N T)

end Agree
end Laughlin.Braid
