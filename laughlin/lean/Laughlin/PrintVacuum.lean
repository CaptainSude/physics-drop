import Laughlin.PrintRemoval

/-! # The scalar vacuum and the particle number trace -/
noncomputable section
namespace Laughlin.Occupied.Print
open Finset Real Chart
open scoped ComplexConjugate InnerProductSpace
variable {n q k b i j : ℕ} {x y : Space (q+1)} {s t : ℝ}
  {ι κ : Type} {u : Finset ι} {v : Finset κ}
  {e : ι → Rim.Index n} {f : κ → Rim.Index n} {a : ι → ℂ} {c : κ → ℂ}

def bilinear (u : Finset ι) (v : Finset κ) (a : ι → ℂ) (c : κ → ℂ) (M : ι → κ → ℝ) :=
  ∑ i ∈ u, ∑ j ∈ v, (conj (a i) * c j).re * M i j

theorem vacuum (hx : x ∈ sector _ 0) :
    inner ℝ x y = (conj (x ∅) * y ∅).re := by
  rw [real_inner,PiLp.inner_apply,sum_eq_single_of_mem ∅ (mem_univ _)]
  · rw [RCLike.inner_apply,mul_comm]
  intro I _ hi
  rw [mem_sector,Nat.cast_zero,zero_smul] at hx
  have he := Q_apply x I
  rw [hx,PiLp.zero_apply] at he
  have hz := (mul_eq_zero.mp he.symm).resolve_left
    (Nat.cast_ne_zero.mpr (card_ne_zero.mpr (nonempty_iff_ne_empty.mpr hi)))
  rw [hz,inner_zero_left]

theorem Reads.value {e : ι → Rim.Index 0} (H : Reads q x u e a) :
    x ∅ = ∑ i ∈ u, a i := by
  have h := H.eval 0
  simpa [Polar.evaluated,Polar.count,power,Rim.power] using h

theorem origin {e : ι → Rim.Index 0} {f : κ → Rim.Index 0}
    (H : Reads q x u e a) (G : Reads q y v f c) :
    inner ℝ x y = bilinear u v a c (fun i j ↦ Droplet.metric (wt q) (e i) (f j)) := by
  rw [vacuum H.sector,H.value,G.value,map_sum,sum_mul,Complex.re_sum,bilinear]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [mul_sum,Complex.re_sum]
  refine sum_congr rfl fun j _ ↦ ?_
  simp [Droplet.metric,Subsingleton.elim (e i) (f j),Rim.volume]

theorem trace (hy : y ∈ sector _ n) (x : Space (q+1)) :
    (n:ℝ) * inner ℝ x y = ∑ i, inner ℝ (erase i x) (erase i y) := by
  rw [← real_inner_smul_right,← (mem_sector ..).mp hy,Q_sum,inner_sum]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [real_inner,real_inner,adj]

end Laughlin.Occupied.Print
