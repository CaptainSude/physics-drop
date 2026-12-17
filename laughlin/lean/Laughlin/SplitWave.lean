import Laughlin.PairSource

/-! # Splitting a double zero in the chart -/
noncomputable section
namespace Laughlin.Split
open Finset Real Chart
variable {n k i j q N : ℕ} {s t R u : ℝ}
open Rim

def splitWave (u : ℂ) (z : Config n) :=
  polarWave 0 z * ∏ i, ((z i)^2-u)

def part (k : ℕ) (z : Config n) :=
  ∑ I ∈ powersetCard k (univ : Finset (Fin n)),
    polarWave 0 z * ((-1:ℂ)^k * ∏ i ∈ univ \ I, (z i)^2)

theorem physical (x : ℂ) (z : Config n) :
    wave ![x,-x] z = splitWave (x^2) z := by
  rw [splitWave,polar_eq,wave]
  simp only [pow_zero,prod_const_one,mul_one]
  congr 1
  apply prod_congr rfl
  intro i _
  simp [holes,Fin.prod_univ_two,sq_sub_sq,mul_comm]

theorem base (z : Config n) : part 0 z = polarWave 2 z := by
  simp [part,polar_eq]

theorem past (h : n < k) (z : Config n) : part k z = 0 := by
  have he : powersetCard k (univ : Finset (Fin n)) = ∅ := by
    rw [eq_empty_iff_forall_notMem]
    intro I hI
    have hi := (mem_powersetCard.mp hI).2
    have := card_le_univ I
    rw [Fintype.card_fin] at this
    omega
  rw [part,he,sum_empty]

theorem split_sum (u : ℂ) (z : Config n) :
    splitWave u z = ∑ k ∈ range (n+1), u^k * part k z := by
  have hv (i : Fin n) : (z i)^2-u = -u + (z i)^2 := by ring
  simp_rw [splitWave,hv]
  rw [prod_add (fun _ ↦ -u) (fun i ↦ z i^2),sum_powerset,card_univ,Fintype.card_fin,mul_sum]
  apply sum_congr rfl
  intro k _
  rw [part,mul_sum,mul_sum]
  apply sum_congr rfl
  intro I hI
  rw [prod_const,(mem_powersetCard.mp hI).2,show -u = (-1:ℂ)*u by ring,mul_pow]
  ring

theorem level_two (n) : level 2 n = level 0 n + 2*n := by
  induction n with
  | zero => simp [level]
  | succ n ih => simp only [level,ih]; omega

end Laughlin.Split
