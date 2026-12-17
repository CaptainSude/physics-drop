import Laughlin.PolarLetter

/-! # Matching the binomial orbit and the coherent field labels -/
noncomputable section
namespace Laughlin.Occupied.Polar
open Finset Real
open Jets hiding sq
open scoped ComplexConjugate InnerProductSpace
variable {n q k m : ℕ} {i j : Fin n} {I : Occupation n}
open Chart Transport
variable {x y : Space n} {w : Space (q+1)} {r L : ℕ}
open Transport.Orbital Sphere MeasureTheory
variable {X Θ : Type} [MeasurableSpace X] [MeasurableSpace Θ]
  {μ : Measure X} {ν : Measure Θ} {d : X → X → ℝ} {R : Angle ν}
  {B : Axes μ d R} {o : X} {s : ℝ} {c z : ℂ}

def orbit (s : ℝ) (z : ℂ) := Turn.pair (√(1-s)) (z*(√s:ℂ))

theorem bin_sqrt (q i : ℕ) (hs : s ∈ Set.Icc (0:ℝ) 1) :
    √(Rim.bin q s i) = √(q.choose i:ℝ) * √s^i * √(1-s)^(q-i) := by
  have hu := sub_nonneg.mpr hs.2
  have hp := hs.1
  have sqrt_pow {x : ℝ} (hx : 0 ≤ x) (n : ℕ) : √(x^n) = √x^n := by
    rw [← sq_sqrt hx]
    rw [← pow_mul,Nat.mul_comm,pow_mul,sqrt_sq (by positivity),sqrt_sq (sqrt_nonneg _)]
  rw [Rim.bin,sqrt_mul (by positivity),sqrt_mul (by positivity),
    sqrt_pow hp,sqrt_pow hu]

theorem entry (i : Fin (q+1)) (hs : s ∈ Set.Icc (0:ℝ) 1) (z c : ℂ) :
    (c • curve q (orbit s z)) i =
      (√(Rim.bin q s i.val):ℂ) * (z^i.val*c) := by
  rw [bin_sqrt _ _ hs,Pi.smul_apply,curve_value,smul_eq_mul,scale,mono]
  simp only [orbit,Turn.pair,Bool.false_eq_true,↓reduceIte,Complex.ofReal_mul,
    Complex.ofReal_pow,mul_pow]
  ring

theorem sample (q : ℕ) (b : Bool) (hs : s ∈ Set.Icc (0:ℝ) 1) (z c : ℂ) :
    Rim.sample (letter q b) q s z c = mix b (c • curve q (orbit s z)) := by
  rw [Rim.sample,← Fin.sum_univ_eq_sum_range]
  simp_rw [letter_at]
  rw [← map_sum]
  apply congrArg (mix b)
  funext i
  rw [Finset.sum_apply,sum_eq_single_of_mem i (mem_univ _),Pi.smul_apply,
    unit,if_pos rfl,smul_eq_mul,mul_one,entry i hs]
  intro j _ hj
  rw [Pi.smul_apply,unit,if_neg hj,smul_zero]

theorem value (B : Axes μ d R) (o p : X) (q : ℕ) (b : Bool) (hc : ‖c‖ = 1) :
    operator B o q ⟨p,false,b,c,hc⟩ = mix b (c • curve q (Transport.Orbital.ray B o p)) := by
  apply ContinuousLinearMap.ext
  intro x
  rw [operator,atom,column_apply,pack_scale]
  rfl

end Laughlin.Occupied.Polar
