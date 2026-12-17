import Laughlin.BargmannMetric

/-! # Flat relative-degree-one rows in the first two coordinates -/
noncomputable section
namespace Laughlin.Bargmann
open Finset Real Rim Droplet Chart Filter
open scoped ComplexConjugate Topology InnerProductSpace
variable {n k j q N : ℕ} {s t : ℝ}
namespace Pair

abbrev Key (n) := ℕ × Rim.Index n

def count (n : ℕ) := ((n:ℝ)+2)*((n:ℝ)+1)/2

theorem count_pos (n) : 0 < count n := by unfold count; positivity

def tag (e : Rim.Index (n+2)) : Key n := (grade e,Rim.tail (Rim.tail e))

theorem norm_nonneg (d : ℕ) : 0 ≤ rowNorm flat d :=
  sum_nonneg fun _ _ ↦ div_nonneg (sq_nonneg _)
    (mul_pos (flat_positive _) (flat_positive _)).le

def height (r : Key n) :=
  √(count n * Rim.volume flat r.2 / rowNorm flat r.1)

theorem height_sq (r : Key n) :
    height r ^ 2 = count n * Rim.volume flat r.2 / rowNorm flat r.1 :=
  sq_sqrt (div_nonneg (mul_pos (count_pos _) (volume_pos _)).le (norm_nonneg _))

def entry (e : Rim.Index (n+2)) := height (tag e) * Droplet.slope e

def basisRow (e : Rim.Index (n+2)) := (entry e:ℂ) • basis (tag e)

theorem entry_product {e f : Rim.Index (n+2)} (he : tag e = tag f) :
    entry e * entry f = pairEntry flat e f := by
  have h₁ : grade e = grade f := congrArg Prod.fst he
  have h₂ : Rim.tail (Rim.tail e) = Rim.tail (Rim.tail f) := congrArg Prod.snd he
  rw [entry,entry,← he,mul_mul_mul_comm,← sq,height_sq,pairEntry]
  rcases Nat.eq_zero_or_pos (grade e) with h|h
  · have hz : Droplet.slope e = 0 := by
      unfold grade at h
      simp [Droplet.slope,(Nat.add_eq_zero_iff.mp h).1,(Nat.add_eq_zero_iff.mp h).2]
    simp [h,hz]
  rw [if_pos ⟨h₂,h₁,h⟩]
  simp only [tag,count]
  ring

theorem gram (e f : Rim.Index (n+2)) :
    inner ℂ (basisRow e) (basisRow f) = (pairEntry flat e f:ℂ) := by
  rw [basisRow,basisRow,inner_smul_left,inner_smul_right,Complex.conj_ofReal,basis_inner]
  split
  · rename_i h
    rw [mul_one,← Complex.ofReal_mul,entry_product h]
  rename_i h
  rw [pairEntry,if_neg (fun h' ↦ h (Prod.ext h'.2.1 h'.1))]
  simp

end Pair
end Laughlin.Bargmann
