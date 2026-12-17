import Laughlin.BargmannPair

/-! # The normalization of each row survives truncation of the input -/
noncomputable section
namespace Laughlin.Bargmann
open Finset Real Rim Droplet Chart Filter
open scoped ComplexConjugate Topology InnerProductSpace
variable {n k j q N : ℕ} {s t : ℝ}
namespace Pair

def relative (d i : ℕ) :=
  ((↑(d-i:ℕ):ℝ) - i)^2 / (flat i * flat (d-i))

theorem split (e : Rim.Index (n+1)) :
    Rim.volume flat e = flat (e 0) * Rim.volume flat (Rim.tail e) := Fin.prod_univ_succ _

theorem ratio (e : Rim.Index (n+2)) :
    entry e ^ 2 / Rim.volume flat e =
      count n / rowNorm flat (grade e) * relative (grade e) (e 0) := by
  have h := volume_pos (Rim.tail (Rim.tail e))
  rw [entry,mul_pow,height_sq,split e,split (Rim.tail e)]
  simp only [tag,relative,grade,Nat.add_sub_cancel_left,Droplet.slope,div_eq_mul_inv,mul_inv]
  have hh : Rim.volume flat (Rim.tail (Rim.tail e)) *
      (Rim.volume flat (Rim.tail (Rim.tail e)))⁻¹ = 1 := mul_inv_cancel₀ h.ne'
  linear_combination (count n * (rowNorm flat (e 0+Rim.tail e 0))⁻¹ *
    ((Rim.tail e 0:ℝ) - (e 0:ℝ))^2 * (flat (e 0))⁻¹ * (flat (Rim.tail e 0))⁻¹) * hh

theorem determined {e f : Rim.Index (n+2)} (h : tag e = tag f) (hw : e 0 = f 0) : e = f := by
  have hu : grade e = grade f := congrArg Prod.fst h
  have hv : Rim.tail (Rim.tail e) = Rim.tail (Rim.tail f) := congrArg Prod.snd h
  funext i
  cases i using Fin.cases with
  | zero => exact hw
  | succ i =>
    cases i using Fin.cases with
    | zero =>
      change Rim.tail e 0 = Rim.tail f 0
      rw [grade,grade,hw] at hu
      exact Nat.add_left_cancel hu
    | succ i => exact congrFun hv i

theorem fiber {S : Finset (Rim.Index (n+2))} (r : Key n) (h : ∀ e ∈ S, tag e = r) :
    (∑ e ∈ S, entry e^2 / Rim.volume flat e) ≤ count n := by
  let j (e : Rim.Index (n+2)) := e 0
  have hd (e) (he : e ∈ S) : grade e = r.1 := congrArg Prod.fst (h e he)
  have hi : Set.InjOn j S := fun e he f hf ↦ determined ((h e he).trans (h f hf).symm)
  have hs : S.image j ⊆ range (r.1+1) := by
    intro i hh
    obtain ⟨e,he,rfl⟩ := mem_image.mp hh
    rw [mem_range,← hd e he]
    exact Nat.lt_succ_of_le (Nat.le_add_right _ _)
  have ht : (∑ i ∈ S.image j, relative r.1 i) ≤ rowNorm flat r.1 :=
    sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ ↦
      div_nonneg (sq_nonneg _) (mul_pos (flat_positive _) (flat_positive _)).le)
  have he : (∑ e ∈ S, entry e^2 / Rim.volume flat e) =
      count n / rowNorm flat r.1 * ∑ i ∈ S.image j, relative r.1 i := by
    rw [sum_image hi,mul_sum]
    exact sum_congr rfl fun e he ↦ by rw [ratio,hd _ he]
  rw [he]
  rcases (norm_nonneg r.1).eq_or_lt with hz|hp
  · simpa [← hz] using (count_pos n).le
  exact (mul_le_mul_of_nonneg_left ht
    (div_pos (count_pos n) hp).le).trans_eq (div_mul_cancel₀ _ hp.ne')

end Pair
end Laughlin.Bargmann
