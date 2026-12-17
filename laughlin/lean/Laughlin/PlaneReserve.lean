import Laughlin.PlaneWindow

/-! # The accumulated error at any scale -/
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

namespace Range
include S

theorem base (hk : i ≤ k) : (zoom c k).B = exp (c*k) :=
  max_eq_right (S.active.trans
    (exp_le_exp.mpr (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hk) S.speed.le)))

theorem fee (hk : i ≤ k) (l : ℕ) : (zoom c k).e l = exp (-(l*c)*k) := by
  unfold Precision.e
  rw [S.base hk,← exp_nat_mul,← exp_neg,neg_mul,mul_assoc]

theorem budget (hk : i ≤ k) :
    (zoom c k).e 3 + (zoom c (k+1)).e 2 ≤ (zoom c k).e 2 := by
  have hu : exp (-(c*k)) + exp (-(2*c)) ≤ 1 :=
    (add_le_add (exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left
      (Nat.cast_le.mpr hk) S.speed.le))) le_rfl).trans S.reserve
  have he := mul_le_mul_of_nonneg_right hu (exp_pos (-(2*c)*k)).le
  rw [add_mul,← exp_add,← exp_add,one_mul] at he
  rw [S.fee hk,S.fee (Nat.le_succ_of_le hk),S.fee hk]
  push_cast
  convert he using 2 <;> congr 1 <;> ring

theorem room (hk : i ≤ k) : 0 < length a k :=
  mul_pos S.opening (pow_pos (by exact_mod_cast (show 0 < k from S.start.trans hk)) _)

theorem recenter (hk : i ≤ k) (A : Fin m → ℂ) :
    Fits (rim b (level k)) 0 1 (cropped (length a k) A) := by
  have hi := (S.room hk).le
  have hh : length a k ≤ length b k :=
    mul_le_mul_of_nonneg_right S.cap (by positivity)
  rw [rim_level]
  refine ⟨by rw [norm_zero]; exact hi.trans hh,norm_one,fun j ↦ ?_⟩
  simp only [marks,place,zero_add,one_mul,cropped]
  exact (norm_clamp hi _).trans hh

end Range

def Steps (a b c : ℝ) (j : ℕ) (F : Probe m) := ∀ k ≥ j, ∀ N,
  level k ≤ N → N ≤ level (k+1) →
    Shrink (zoom c k) F N (level k) (rim b N) (length a k)

def origin (F : Probe m) (a : ℝ) (k : ℕ) (A : Fin m → ℂ) :=
  F (level k) 0 1 (cropped (length a k) A)

end Laughlin.Plane

