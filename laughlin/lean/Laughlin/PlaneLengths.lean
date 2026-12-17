import Laughlin.PlaneDescent

/-! # Relating magnetic distance to the integer scale -/
noncomputable section
namespace Laughlin.Plane
open MeasureTheory Real Finset Filter
open scoped Topology

variable {A B C e b u a g h r s d t x y : ℝ} {i j k l m n N : ℕ} {P : Precision}

open scoped ComplexConjugate
variable {z w v u₀ u₁ : ℂ} {μ : Measure ℂ} {X : List ℂ}

variable {A J K : Fin m → ℂ} {o : ℂ}


variable {F : Probe m} {k' n' : ℕ}

variable {c : ℝ} (S : Range a b c i)

def short (a : ℝ) (k : ℕ) := length a k / 16

theorem short_mono (ha : 0 ≤ a) : Monotone (short a) :=
  fun _ _ h ↦ div_le_div_of_nonneg_right (length_mono ha h) (by norm_num)

theorem adjacent_length (ha : 0 ≤ a) (h : 16 ≤ k) :
    length a (k+1) ≤ 4*length a k := by
  have he : (16:ℝ) ≤ k := by exact_mod_cast h
  have hi : (k+1:ℕ) ≤ (17/16:ℝ) * k := by push_cast; linarith
  have hh := pow_le_pow_left₀ (Nat.cast_nonneg _) hi 16
  rw [mul_pow] at hh
  unfold length
  rw [mul_left_comm 4]
  apply mul_le_mul_of_nonneg_left (hh.trans _) ha
  exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)

theorem in_band (ha : 0 ≤ a) (hj : 16 ≤ j) (h : j ≤ k) (h₁ : short a j ≤ s)
    (h₂ : s ≤ short a k) :
    ∃ l, j ≤ l ∧ l ≤ k ∧ short a l ≤ s ∧ s ≤ length a l/4 := by
  induction h with
  | refl => exact ⟨j,le_rfl,le_rfl,h₁,h₂.trans (by
      unfold short length; linarith only [mul_nonneg ha (pow_nonneg (Nat.cast_nonneg j) 16)])⟩
  | @step k hk ih =>
    rcases le_total s (short a k) with hr|hr
    · obtain ⟨l,hj',hk',hl,he⟩ := ih hr
      exact ⟨l,hj',Nat.le_succ_of_le hk',hl,he⟩
    refine ⟨k,hk,Nat.le_succ k,hr,?_⟩
    unfold short at h₂
    linarith only [adjacent_length ha (hj.trans hk),h₂]

namespace Range
include S

theorem slow (hk : i ≤ k) : (zoom (128*c) k).e 1 = (zoom c k).e 128 := by
  have hs := S.base hk
  have h : 8 ≤ exp (128*c*k) := by
    apply S.active.trans
    apply exp_le_exp.mpr
    linarith only [mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hk) S.speed.le,
      mul_nonneg S.speed.le (Nat.cast_nonneg k)]
  rw [Precision.e,pow_one,show (zoom (128*c) k).B = _ from max_eq_right h,
    S.fee hk,neg_mul,exp_neg]
  norm_num

theorem antitone (hj : i ≤ j) (hk : j ≤ k) (l : ℕ) :
    (zoom c k).e l ≤ (zoom c j).e l := by
  rw [S.fee hj,S.fee (hj.trans hk)]
  exact exp_le_exp.mpr (mul_le_mul_of_nonpos_left (Nat.cast_le.mpr hk)
    (neg_nonpos.mpr (mul_nonneg (Nat.cast_nonneg _) S.speed.le)))

end Range
end Laughlin.Plane

