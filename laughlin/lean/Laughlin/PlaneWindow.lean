import Laughlin.PlaneShrink

/-! # Integer scales for the expanding planar bulk -/
noncomputable section
namespace Laughlin.Plane
open MeasureTheory Real Finset Filter
open scoped Topology

variable {A B C e b u a g h r s d t x y : ℝ} {i j k l m n N : ℕ} {P : Precision}

open scoped ComplexConjugate
variable {z w v u₀ u₁ : ℂ} {μ : Measure ℂ} {X : List ℂ}

variable {A J K : Fin m → ℂ} {o : ℂ}


variable {F : Probe m} {k' n' : ℕ}

def level (k : ℕ) : ℕ := k^32
def rim (b : ℝ) (n : ℕ) := b * √n
def length (a : ℝ) (k : ℕ) := a * (k:ℝ)^16

theorem rim_level (b : ℝ) (k : ℕ) : rim b (level k) = length b k := by
  unfold rim level length
  rw [Nat.cast_pow,show (32:ℕ) = 16*2 by rfl,pow_mul,sqrt_sq (by positivity)]

theorem level_mono : Monotone level :=
  fun _ _ h ↦ Nat.pow_le_pow_left h _

theorem interval (h : level j ≤ n) : ∃ k ≥ j, level k ≤ n ∧ n ≤ level (k+1) := by
  have he : ∃ i, n < level i :=
    ⟨n+1,lt_of_lt_of_le (Nat.lt_succ_self n) (Nat.le_self_pow (by decide : 32 ≠ 0) _)⟩
  have hj := lt_of_not_ge (fun e ↦ (not_lt_of_ge ((level_mono e).trans h)) (Nat.find_spec he))
  let k := Nat.find he - 1
  have hk : k+1 = Nat.find he := by unfold k; omega
  refine ⟨k,by omega,?_,by rw [hk]; exact (Nat.find_spec he).le⟩
  exact not_lt.mp (Nat.find_min he (by omega))

theorem length_mono (ha : 0 ≤ a) : Monotone (length a) := by
  intro i j h
  unfold length
  gcongr

def zoom (c : ℝ) (k : ℕ) : Precision :=
  ⟨max 8 (exp (c*k)),le_max_left ..⟩

structure Range (a b c : ℝ) (i : ℕ) : Prop where
  opening : 0 < a
  cap : a ≤ b
  speed : 0 < c
  start : 1 ≤ i
  active : 8 ≤ exp (c*i)
  reserve : exp (-(c*i)) + exp (-(2*c)) ≤ 1

variable {c : ℝ}

theorem available (hc : 0 < c) : ∀ᶠ i : ℕ in atTop,
    8 ≤ exp (c*i) ∧ exp (-(c*i)) + exp (-(2*c)) ≤ 1 := by
  have ht := (tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop hc
  have hv := tendsto_exp_neg_atTop_nhds_zero.comp ht
  have he : 0 < 1-exp (-(2*c)) := sub_pos.mpr (exp_lt_one_iff.mpr (by linarith))
  filter_upwards [(tendsto_exp_atTop.comp ht).eventually (eventually_ge_atTop 8),
    hv.eventually_le_const he] with k hk hl
  exact ⟨hk,le_sub_iff_add_le.mp hl⟩

end Laughlin.Plane

