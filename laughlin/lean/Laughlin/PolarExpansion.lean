import Laughlin.ExponentLists

/-! # A homogeneous expansion with the sharp coordinate caps -/
noncomputable section
namespace Laughlin.Rim
open Chart Finset
variable {n m q : ℕ}

def row (i : Fin n) (r : ℕ) : Index n := fun j ↦ if j = i then r else 0

namespace Form

theorem atom (i : Fin n) (r : ℕ) (a : ℂ) :
    Form (row i r) r (fun z ↦ a * (z i)^r) := by
  have ht : total (row i r) = r := by simp [total,row]
  have hp (z : Config n) : power (row i r) z = z i^r := by
    rw [power,prod_eq_single_of_mem i (mem_univ i)]
    · simp [row]
    intro j _ h; simp [row,h]
  simpa only [ht,hp] using pure (row i r) a

theorem prepend {f : Config n → ℂ} {b : Index n} {d : ℕ} (h : Form b d f) :
    Form (Fin.cons 0 b) d (fun z ↦ f (z ∘ Fin.succ)) := by
  obtain ⟨ι,u,a,e,H,H',he⟩ := h
  refine ⟨ι,u,a,fun i ↦ Fin.cons 0 (e i),?_,?_,?_⟩
  · intro i j
    cases j using Fin.cases with
    | zero => simp
    | succ j => simpa using H i j
  · intro i
    simpa [Fin.sum_univ_succ,total] using H' i
  intro z
  simpa [power,Fin.prod_univ_succ] using he (z ∘ Fin.succ)

def edgeCap (i : Fin n) : Index (n+1) := row 0 3 + row i.succ 3

theorem edge (i : Fin n) :
    Form (edgeCap i) 3 (fun z ↦ (z 0-z i.succ)^3) := by
  have h₁ := (atom (0 : Fin (n+1)) 1 1).weaken
    (le_add_of_nonneg_right (show (0 : Index (n+1)) ≤ row i.succ 1 by exact fun _ ↦ Nat.zero_le _))
  have h₂ := (atom i.succ 1 (-1)).weaken
    (le_add_of_nonneg_left (show (0 : Index (n+1)) ≤ row 0 1 by exact fun _ ↦ Nat.zero_le _))
  have he : (row 0 1 + row i.succ 1) + (row 0 1 + row i.succ 1) +
      (row 0 1 + row i.succ 1) = edgeCap i := by
    funext j
    simp only [edgeCap,Pi.add_apply,row]
    split_ifs <;> norm_num
  simpa only [he,pow_one,one_mul,neg_one_mul,← sub_eq_add_neg] using (h₁.add h₂).cube

end Form

theorem expansion (m n) : Form (fun _ ↦ flux n m) (level m n) (polarWave (k := n) m) := by
  induction n with
  | zero =>
    have h : (polarWave m : Config 0 → ℂ) = fun _ ↦ 1 := by funext z; simp [polar_eq]
    rw [h,level]
    exact (Form.const 1).weaken fun _ ↦ Nat.zero_le _
  | succ n ih =>
    have h := Form.product univ (Form.edgeCap (n := n)) (fun _ ↦ 3)
      (fun i z ↦ (z 0 - z i.succ)^3) Form.edge
    have hf := ((h.mul (Form.atom (0 : Fin (n+1)) m ((-1:ℂ)^n))).mul ih.prepend)
    have ht : (∑ _i : Fin n, (3:ℕ)) + m + level m n = level m (n+1) := by
      simp [level,mul_comm]
    have hv : (fun z : Config (n+1) ↦ (∏ i : Fin n, (z 0-z i.succ)^3) *
        ((-1:ℂ)^n * z 0^m) * polarWave m (z ∘ Fin.succ)) = polarWave m := by
      funext z
      rw [detach m z 0]
      simp [orientation,den,← prod_pow]; left; ring
    rw [ht,hv] at hf
    apply hf.weaken
    intro i
    cases i using Fin.cases with
    | zero =>
      simp [Form.edgeCap,Finset.sum_apply,row,flux,mul_comm,fun (x : Fin n) ↦ Ne.symm x.succ_ne_zero]
    | succ i =>
      simp [Form.edgeCap,Finset.sum_apply,row,flux]
      have := i.isLt
      omega

end Laughlin.Rim
