import Laughlin.DisplacedWeight

/-! # Splitting a coherent field into its even and odd parts -/
noncomputable section
namespace Laughlin.Droplet
open Rim Split Transport MeasureTheory Filter Real Chart Finset
open scoped Topology RealInnerProductSpace
variable {q i j k n N : ℕ} {s t u b : ℝ}

theorem split_range {G : Type*} [AddCommMonoid G] (f : ℕ → G) (n : ℕ) :
    (∑ i ∈ range (2*n), f i) =
      (∑ j ∈ range n, f (0+2*j)) + ∑ j ∈ range n, f (1+2*j) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ,sum_range_succ,sum_range_succ,ih,
      sum_range_succ (fun j ↦ f (0+2*j)),sum_range_succ (fun j ↦ f (1+2*j)),
      zero_add,add_comm 1 (2*n)]
    abel

theorem parity_sum {G : Type*} [AddCommMonoid G] (f : ℕ → G)
    (h : ∀ i > q, f i = 0) :
    (∑ i ∈ range (q+1), f i) =
      (∑ j ∈ range (q+1), f (0+2*j)) + ∑ j ∈ range (q+1), f (1+2*j) := by
  rw [← split_range]
  exact sum_subset (range_mono (by omega)) (fun i _ hi ↦ h i (by rw [mem_range] at hi; omega))

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def ray (q : ℕ) (t : ℝ) (c : ℕ → Op E) (s e : ℝ) :=
  ∑ j ∈ range (q+1), (√(bin q (latitude (s*t)) j) * e^j) • c j

theorem ray_eq (q t s e) (f : ℕ → ℂ →ₗ[ℝ] Op E) :
    ray q t (fun j ↦ f j 1) s e = sample f q (latitude (s*t)) e 1 := by
  apply sum_congr rfl
  intro j _
  rw [← map_smul,Complex.real_smul]
  simp

theorem ray_part (c : ℕ → Op E) (hi : i ≤ q) (ht : 0 ≤ t) (hs : 0 ≤ s) (j) {e : ℝ}
    (he : e^2 = 1) :
    (√(bin q (latitude (s*t)) (i+2*j)) * e^(i+2*j)) • c (i+2*j) =
    (√(bin q (latitude (s*t)) i) * e^i) • (s^j • entry q t c i j) := by
  rw [parity_weight hi ht hs,pow_add,pow_mul,he,one_pow,mul_one,entry]
  simp only [smul_smul]
  congr 1; ring

theorem ray_parity (c : ℕ → Op E) (hq : 1 ≤ q) (ht : 0 ≤ t) (hs : 0 ≤ s) {e : ℝ}
    (he : e^2 = 1) :
    ray q t c s e = √(bin q (latitude (s*t)) 0) • pin q t c 0 s +
      (√(bin q (latitude (s*t)) 1)*e) • pin q t c 1 s := by
  rw [ray,parity_sum _ (q:=q)]
  · simp_rw [ray_part c (Nat.zero_le q) ht hs _ he,ray_part c hq ht hs _ he,
      pow_zero,mul_one,pow_one,← smul_sum,pin]
  intro j hj
  simp [bin,Nat.choose_eq_zero_of_lt hj]

end Laughlin.Droplet
