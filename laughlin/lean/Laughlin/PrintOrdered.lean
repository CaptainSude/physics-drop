import Laughlin.PrintSuperposition

/-! # From exterior pairs to the ordered row on a two-electron tensor -/
noncomputable section
namespace Laughlin.Occupied.Print
open Finset Real Chart
open scoped ComplexConjugate InnerProductSpace
variable {n q k b i j : ℕ} {x y : Space (q+1)} {s t : ℝ}
  {ι κ : Type} {u : Finset ι} {v : Finset κ}
  {e : ι → Rim.Index n} {f : κ → Rim.Index n} {a : ι → ℂ} {c : κ → ℂ}

theorem cut_anti (i j : ℕ) (x : Space n) :
    cut _ j (cut _ i x) = - cut _ i (cut _ j x) := by
  by_cases hi : i < n
  · by_cases hj : j < n
    · rw [cut,dif_pos hj,cut,dif_pos hi]
      exact eq_neg_of_add_eq_zero_left (erase_anti _ _ x)
    simp [cut,hj,hi]
  simp [cut,hi]

theorem swap (q : ℕ) (hi : i ≤ b) :
    Deletion.cg q b (b-i) = -Deletion.cg q b i := by
  rw [Deletion.cg,Deletion.cg,Deletion.mass,Deletion.mass,Nat.sub_sub_self hi,mul_comm
    (Deletion.bin q (b-i)),← neg_mul]
  congr 1
  rw [Deletion.jump,Deletion.jump,Nat.cast_sub hi]
  ring

def pair (b i : ℕ) (x : Space (q+1)) :=
  Deletion.cg q b i • cut _ (b-i) (cut _ i x)

theorem reflected (hi : i ≤ b) (x : Space (q+1)) :
    pair b (b-i) x = pair b i x := by
  rw [pair,pair,swap q hi,Nat.sub_sub_self hi,cut_anti _ i,neg_smul,smul_neg,neg_neg]

theorem ordered (b : ℕ) (x : Space (q+1)) :
    (2:ℝ) • row q b x = ∑ i ∈ range (b+1), pair b i x := by
  let F i := if 2*i < b ∧ b-i ≤ q then pair b i x else 0
  have hr : row q b x = ∑ i ∈ range (b+1), F i := by
    rw [row_apply,slots,sum_filter]
    rfl
  rw [hr,two_smul]
  conv_lhs => rhs; rw [← sum_range_reflect F]
  rw [← sum_add_distrib]
  refine sum_congr rfl fun i hi ↦ ?_
  have hi' : i ≤ b := Nat.le_of_lt_succ (mem_range.mp hi)
  simp only [F,Nat.add_sub_cancel,reflected hi',Nat.sub_sub_self hi']
  by_cases h : i ≤ q ∧ b-i ≤ q
  · rcases lt_trichotomy (2*i) b with he|he|he
    · rw [if_pos ⟨he,h.2⟩,if_neg (by omega),add_zero]
    · have hz : Deletion.cg q b i = 0 := by
        rw [Deletion.cg,Deletion.jump,← he,Nat.cast_mul,Nat.cast_ofNat,sub_self,zero_mul]
      simp [pair,hz]
    rw [if_neg (by omega),if_pos (by omega),zero_add]
  have hz : Deletion.mass q b i = 0 := by
    rcases le_or_gt i q with hi|hi
    · simp [Deletion.mass,Deletion.bin,Nat.choose_eq_zero_of_lt (by omega : q < b-i)]
    simp [Deletion.mass,Deletion.bin,Nat.choose_eq_zero_of_lt hi]
  simp [pair,Deletion.cg,hz]

end Laughlin.Occupied.Print
