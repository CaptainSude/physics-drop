import Laughlin.PrintFactor

/-! # Two-electron annihilation acts on the first two exponents -/
noncomputable section
namespace Laughlin.Occupied.Print
open Finset Real Chart
open scoped ComplexConjugate InnerProductSpace
variable {n q k b i j : ℕ} {x y : Space (q+1)} {s t : ℝ}
  {ι κ : Type} {u : Finset ι} {v : Finset κ}
  {e : ι → Rim.Index (n+2)} {f : κ → Rim.Index (n+2)} {a : ι → ℂ} {c : κ → ℂ}

theorem Reads.delete {e : ι → Rim.Index (n+1)} (H : Reads q x u e a) (j : ℕ) :
    Reads q (Occupied.cut _ j x) u (tails e) (act (take q j ∘ e) a) := by
  rcases le_or_gt j q with hj|hj
  · exact H.cut hj
  rw [Occupied.cut,dif_neg (by omega),ContinuousLinearMap.zero_apply]
  refine ⟨(Occupied.sector _ _).zero_mem,H.cap.tail,fun z ↦ ?_⟩
  rw [map_zero,Pi.zero_apply]
  symm
  refine sum_eq_zero fun i hi ↦ ?_
  have h := H.cap i hi 0
  simp [act,take,show j ≠ e i 0 by omega]

def takePair (q b i : ℕ) (p : Rim.Index (n+2)) :=
  take q (b-i) (Rim.tail p) * take q i p

theorem Reads.two (H : Reads q x u e a) (b i : ℕ) :
    Reads q (Occupied.cut _ (b-i) (Occupied.cut _ i x)) u (tails (tails e))
      (act (takePair q b i ∘ e) a) := by
  have hh := (H.delete i).delete (b-i)
  rw [act_twice] at hh
  exact hh

def selector (q b : ℕ) (p : Rim.Index (n+2)) :=
  if b = Droplet.grade p then Droplet.slope p * √(strength q n b) else 0

theorem picked (p : Rim.Index (n+2)) (hp : ∀ j, p j ≤ q) (b : ℕ) :
    (∑ i ∈ range (b+1), Deletion.cg q b i * takePair q b i p) = selector q b p := by
  have he : Droplet.grade p = p 0 + Rim.tail p 0 := rfl
  unfold selector
  split
  · rename_i h
    rw [he] at h
    rw [sum_eq_single_of_mem (p 0) (mem_range.mpr (by omega)),takePair,take,
      if_pos (by omega),take,if_pos rfl]
    · have hv : b-p 0 ≤ q := (show b-p 0 = Rim.tail p 0 by omega).trans_le (hp (Fin.succ 0))
      rw [contraction_factor _ (by omega) (hp 0) hv,Deletion.jump,Droplet.slope,
        h,Nat.cast_add]
      ring
    exact fun i _ hi ↦ by simp [takePair,take,hi]
  rename_i h
  rw [he] at h
  refine sum_eq_zero fun i hi ↦ ?_
  have := mem_range.mp hi
  by_cases he' : i = p 0
  · simp [takePair,take,show b-i ≠ Rim.tail p 0 by omega]
  simp [takePair,take,he']

end Laughlin.Occupied.Print
