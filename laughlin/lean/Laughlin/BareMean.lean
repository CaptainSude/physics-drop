import Laughlin.BareStep

/-! # Local means deep inside a droplet -/
noncomputable section
namespace Laughlin.Bulk
open Transport MeasureTheory Real Finset
open scoped RealInnerProductSpace
variable {E α I X Y : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Fintype α] [Zero α]
  {H : E → ℝ} {F : Submodule ℝ E} {S : Resolution α H F}
  {C c d g r t s v a b : ℝ} {U : Flow S} {O : Orbitals U I X C}
  [MeasurableSpace Y] {ν : Measure Y} {J K A B W : Op E}

open Rim Split Chart
variable {μ : Measure ℂ} {n m q j k N : ℕ} {η : ℝ} {p : X}
  {L : Reach O} (D : FieldEquation O ν) (P : Stack O p μ 0 N)
  (sym : ∀ x y, O.d x y = O.d y x) (hg : 0 < g) (gap : S.band g)
  (hn : 1 ≤ n) (hk : n ≤ N) (hs : 0 < η) (hr : r + η*√n ≤ √n)

variable [IsProbabilityMeasure μ]

def edgeFee (C g η : ℝ) := loss C g * 8 * seriesCost (depth C g η) 6

theorem edgeFee_pos (hc : 1 ≤ C) (hg : 0 < g) (hs : 0 < η) : 0 < edgeFee C g η :=
  mul_pos (mul_pos (loss_pos hc hg) (by norm_num)) (seriesCost_pos (depth_pos hc hg hs) _)

include D sym hg gap hn hk hs hr

theorem expectation (h₀ : 0 ≤ r) (h : Tame O (near O p r) 1 A) :
    |P.mean A N - P.mean A n| ≤ edgeFee C g η * exp (-(depth C g η/2) * √n) := by
  let Z := edgeFee C g η * exp (-(depth C g η/2) * √n)
  have ht (B) (hb : Tame O (near O p r) 2 B) :
      |‖B (P.band N le_rfl).w‖^2 - ‖B (P.band n hk).w‖^2| ≤ Z := by
    unfold Z edgeFee
    convert squared D P sym hg gap hn hk hs hr h₀ hb using 1
    norm_num
  have he := ht (A+1) (by convert h.add (Tame.unit O _) using 1; norm_num)
  have ha := ht A (h.enlarge (by norm_num))
  simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.one_apply,
    norm_add_sq_real,(P.band n hk).norm,(P.band N le_rfl).norm] at he
  rw [P.mean_eq _ le_rfl,P.mean_eq _ hk,
    real_inner_comm _ (P.band _ le_rfl).w,real_inner_comm _ (P.band _ hk).w]
  apply abs_le.mpr
  constructor <;> linarith only [(abs_le.mp ha).1,(abs_le.mp ha).2,
    (abs_le.mp he).1,(abs_le.mp he).2]

end Laughlin.Bulk

