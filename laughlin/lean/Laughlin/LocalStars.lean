import Laughlin.ProductCap

/-! # A local star estimate for the ratio of two many-particle weights -/
noncomputable section
namespace Laughlin.Weighted
open MeasureTheory Real Finset
open Tracer Motion

variable {X : Type*} {d : X → X → ℝ} {n m : ℕ} {r δ : ℝ}

def regularized (d : X → X → ℝ) (δ : ℝ) (x : Config X m) :=
  weight (soften (matrix d x) δ)

theorem regularized_zero (d : X → X → ℝ) (x : Config X m) :
    regularized d 0 x = weight (matrix d x) := by
  unfold regularized
  congr 1; ext i j; by_cases e : i = j <;> simp [matrix,soften,e]

def ratios (d : X → X → ℝ) (δ : ℝ) (x y : Config X m) : Distances m :=
  fun i j ↦ soften (matrix d x) δ i j / soften (matrix d y) δ i j

theorem soft_pos {x : Config X m} (hx : Positive (matrix d x)) (hd : 0 ≤ δ) (i j) :
    0 < soften (matrix d x) δ i j := by
  rw [soften]
  split
  · exact one_pos
  next h => exact add_pos_of_pos_of_nonneg (hx i j h) hd

theorem ratio_eq {x y : Config X m} (hx : Positive (matrix d x)) (hy : Positive (matrix d y))
    (hd : 0 ≤ δ) : regularized d δ x = weight (ratios d δ x y) * regularized d δ y := by
  unfold regularized weight
  rw [← exp_add]
  simp only [ratios,log_div (soft_pos hx hd _ _).ne' (soft_pos hy hd _ _).ne',sum_sub_distrib]
  congr 1; ring

def localStar (d : X → X → ℝ) (r : ℝ) (y : Config X (n+1)) (i : Fin (n+1)) :=
  star i ((cap d (y i) r).indicator (fun _ ↦ (1:ℝ)))
    (fun j ↦ capEdge d (y (i.succAbove j)) (exponent (n+1)) r)

theorem localStar_nn (d : X → X → ℝ) (r : ℝ) (y : Config X (n+1)) (i x) :
    0 ≤ localStar d r y i x :=
  mul_nonneg (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)
    (prod_nonneg fun _ _ ↦ Set.indicator_nonneg (fun _ _ ↦ (edge_pos ..).le) _)

def starCost (n : ℕ) := edgeCost (exponent (n+1))^n
def localCost (n : ℕ) := ((n:ℝ)+1)*starCost n

theorem localCost_nn (n) : 0 ≤ localCost n :=
  mul_nonneg (by positivity) (pow_nonneg (edgeCost_nn _) _)

variable [MeasurableSpace X] {μ : Measure X} (G : SphereArea μ d)
include G

theorem local_row {x y : Config X (n+1)}
    (hx : Positive (matrix d x)) (hy : Positive (matrix d y))
    (hr : 0 < r) (hd : 0 ≤ δ) (near : Nearby d r y x) (i) :
    row (ratios d δ x y) i ≤ localStar d r y i x := by
  rw [row,Fin.prod_univ_succAbove _ i,localStar,Tracer.star,Set.indicator_of_mem
    (show x i ∈ cap d (y i) r from near i)]
  have he : ratios d δ x y i i = 1 := by simp [ratios,soften]
  rw [he,singular_one,one_mul,one_mul]
  apply prod_le_prod (fun _ _ ↦ (singular_pos ..).le)
  intro j _
  let k := i.succAbove j
  have hik : i ≠ k := Ne.symm (Fin.succAbove_ne i j)
  have hx' := hx i k hik
  have hy' := hy i k hik
  have ht := Plasma.distortion G (show Nearby d (1*r) y x by rwa [one_mul]) i k
  rw [matrix,if_neg hik] at hx' hy'
  change singular _ (ratios d δ x y i k) ≤ capEdge d (y k) _ _ (x i) (x k)
  rw [capEdge,Set.indicator_of_mem (show x k ∈ cap d (y k) r from near k),
    ratios,soften,if_neg hik,soften,if_neg hik,matrix,if_neg hik,matrix,if_neg hik]
  exact edge_le (by unfold exponent; positivity) hr hx' hy' hd (by linarith)

variable [IsFiniteMeasure μ]

theorem localStar_bound (y : Config X (n+1)) (i) (hn : n+1 < 6) (hr : 0 < r) :
    Integrable (localStar d r y i) (configMeasure μ (n+1)) ∧
    (∫ x, localStar d r y i x ∂configMeasure μ (n+1)) ≤ starCost n*r^(2*(n+1)) := by
  have hm := cap_meas G (y i) r
  have hi := star_integral i (measurable_const.indicator hm)
    (fun _ ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)
    ((integrable_const (1:ℝ)).indicator hm)
    (fun j ↦ cap_edge G (y (i.succAbove j)) hr (by unfold exponent; positivity)
      ((exponent_subcritical _).mpr hn))
  refine ⟨hi.1,hi.2.trans ?_⟩
  rw [integral_indicator hm,setIntegral_const,smul_eq_mul,mul_one,prod_const,card_fin]
  apply (mul_le_mul_of_nonneg_right (cap_bound G (y i) hr)
    (pow_nonneg (mul_nonneg (edgeCost_nn _) (sq_nonneg _)) _)).trans
  rw [mul_pow,pow_mul r 2,pow_succ,starCost]; exact le_of_eq (by ring)

end Laughlin.Weighted

