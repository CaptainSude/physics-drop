import Laughlin.EdgePosition

/-! # A comparison for any fixed fraction inside the edge -/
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

include D sym hg gap hn hs hr

theorem step (hi : n < N) (ha : Tame O (near O p r) a A) :
    |‖A (P.band (n+1) hi).w‖^2 - ‖A (P.band n hi.le).w‖^2| ≤
      loss C g * (2*a*a) * (exp (-depth C g η * √n) * (n:ℝ)^6) := by
  have hb : 3*n+0 ≤ flux N 0 := by unfold flux; omega
  obtain ⟨x,hx,he,hl⟩ := edge hn hb
  have hv := P.modes.removal sym hx ((le_of_eq (add_comm _ _)).trans
    (hr.trans hl)) hb (P.preserve _ hi _ hb) (P.lower _ hi _ hb)
  have hw := (P.band _ hi).ground (by simpa [flux] using hb)
  have hd := ha.compare_of hv (fun _ h ↦ D.moment h hw (P.band _ hi).norm)
    (by positivity) hg gap hw (P.band _ hi).norm (P.band _ hi.le).norm
  rw [abs_sub_comm,mul_right_comm (loss _ _)]
  apply le_trans _ (mul_le_mul_of_nonneg_right (one_step O.large hg hs hn)
    (by linarith only [sq_nonneg a]))
  rw [mul_assoc (16*((n:ℝ)+1)^6)]
  apply le_trans _ (mul_le_mul_of_nonneg_left hd (by positivity : 0 ≤ 16*((n:ℝ)+1)^6))
  rw [← mul_assoc]
  exact le_mul_of_one_le_left (abs_nonneg _)
    (price P.moments (by decide : 0 ≤ 3) hb hx he _ _)

include hk
theorem squared (h₀ : 0 ≤ r) (ha : Tame O (near O p r) a A) :
    |‖A (P.band N le_rfl).w‖^2 - ‖A (P.band n hk).w‖^2| ≤
      (loss C g * (2*a*a)) * seriesCost (depth C g η) 6 *
        exp (-(depth C g η/2) * √n) := by
  have he (i) (hi : i ≤ N) : ‖A (P.band i hi).w‖^2 = P.mean (gram A) i := by
    rw [P.mean_eq _ hi,gram_square]
  rw [he N le_rfl,he n hk]
  apply downward (depth_pos O.large hg hs) (mul_nonneg (loss_pos O.large hg).le
    (by linarith only [sq_nonneg a])) hn hk
  intro i hi hj
  rw [← he _ hj,← he _ hj.le]
  have hv := sqrt_le_sqrt (Nat.cast_le.mpr hi : (n:ℝ) ≤ i)
  have h₁ : η ≤ 1 := by
    apply le_of_mul_le_mul_right _ (show 0 < √n by positivity)
    linarith only [h₀,hr]
  exact step D P sym hg gap (hn.trans hi) hs
    (by linarith only [hr,mul_nonneg (sub_nonneg.mpr h₁) (sub_nonneg.mpr hv)]) hj ha

end Laughlin.Bulk

