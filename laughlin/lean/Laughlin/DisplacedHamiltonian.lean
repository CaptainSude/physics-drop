import Laughlin.DisplacedField

/-! # The actual point Hamiltonian in the contact representation -/
noncomputable section
namespace Laughlin.Droplet
open Rim Split Transport MeasureTheory Filter Real Chart Finset
open scoped Topology RealInnerProductSpace
variable {q i j k n N : ℕ} {s t u b : ℝ}
variable {E α : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Fintype α] [Zero α]
  {H : E → ℝ} {F : Submodule ℝ E} {S : Resolution α H F}
  {U : Flow S} {x y : E} {B A V : Op E}
  {I X Y : Type*} {C : ℝ} {O : Orbitals U I X C} {p : X}
  [MeasurableSpace Y] {ν : Measure Y} {c : ℕ → Op E}

omit [FiniteDimensional ℝ E] in
theorem ray_square (c : ℕ → Op E) (hq : 1 ≤ q) (ht : 0 ≤ t) (hs : 0 ≤ s) (x) :
    ‖ray q t c s 1 x‖^2 + ‖ray q t c s (-1) x‖^2 =
    2*bin q (latitude (s*t)) 0 * ‖pin q t c 0 s x‖^2 +
      2*bin q (latitude (s*t)) 1 * ‖pin q t c 1 s x‖^2 := by
  have hm := bin_nn (latitude_range (mul_nonneg hs ht)) q
  rw [ray_parity c hq ht hs (by norm_num : (1:ℝ)^2 = 1),mul_one,
    ray_parity c hq ht hs (by norm_num : (-1:ℝ)^2 = 1),mul_neg_one,neg_smul,← sub_eq_add_neg,
    ContinuousLinearMap.add_apply,ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.smul_apply,ContinuousLinearMap.smul_apply,
    norm_add_sq_real,norm_sub_sq_real]
  rw [norm_smul,norm_smul,mul_pow,mul_pow (‖√(bin q (latitude (s*t)) 1)‖),
    Real.norm_of_nonneg (sqrt_nonneg _),Real.norm_of_nonneg (sqrt_nonneg _),
    sq_sqrt (hm 0),sq_sqrt (hm 1)]
  ring

def radiusCost (s : ℝ) := min 1 (min (exp (-s)) (s*exp (-s)))

theorem radius_pos (hs : 0 < s) : 0 < radiusCost s :=
  lt_min one_pos (lt_min (exp_pos _) (by positivity))

omit [FiniteDimensional ℝ E] in
theorem penalty (hn : 1 ≤ N) (hs : 0 < s) (c : ℕ → Op E) (x) :
    radiusCost s * testEnergy (flux N 2) (length N) c s x ≤
      ‖ray (flux N 2) (length N) c s 1 x‖^2 + ‖ray (flux N 2) (length N) c s (-1) x‖^2 := by
  have hf : 1 ≤ flux N 2 := by unfold flux; omega
  have h₀ : radiusCost s ≤ 2*bin (flux N 2) (latitude (s*length N)) 0 :=
    (min_le_of_right_le (min_le_left ..)).trans (by
      linarith only [first_weight hn hs.le,exp_pos (-s)])
  have h₁ : radiusCost s ≤ 2*bin (flux N 2) (latitude (s*length N)) 1 :=
    (min_le_of_right_le (min_le_right ..)).trans (second_weight hn hs.le)
  rw [ray_square c hf (length_pos hn).le hs.le,testEnergy,mul_add]
  apply add_le_add
  · exact (mul_le_mul_of_nonneg_left (div_le_self (sq_nonneg _) (baseline (Nat.zero_le _) _ _))
      (radius_pos hs).le).trans (mul_le_mul_of_nonneg_right h₀ (sq_nonneg _))
  exact (mul_le_mul_of_nonneg_left (div_le_self (sq_nonneg _) (baseline hf _ _))
    (radius_pos hs).le).trans (mul_le_mul_of_nonneg_right h₁ (sq_nonneg _))

theorem point_id (L : Modes O p N (flux N 2))
    (J : Contact S B (flux N 2) (length N) (output L) (input L)) (s) :
    hamiltonian S + move (flux N 2) (length N) (input L) s =
      B + gram (ray (flux N 2) (length N) (input L) s 1) +
        gram (ray (flux N 2) (length N) (input L) s (-1)) := by
  have hf : 1 ≤ flux N 2 := by unfold flux; omega
  rw [J.free,move]
  unfold gram
  rw [dual L (Nat.zero_le _),dual L hf]
  abel

end Laughlin.Droplet
