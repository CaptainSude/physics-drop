import Laughlin.PolarOrigin

/-! # Angular invariance of the full zero projection at a multiple pole -/
noncomputable section
namespace Laughlin.Occupied.Polar
open Finset Real
open Jets hiding sq
open scoped ComplexConjugate InnerProductSpace
variable {n q k m : ℕ} {i j : Fin n} {I : Occupation n}
open Chart Transport
variable {x y : Space n} {w : Space (q+1)} {r L : ℕ}
open Cut
variable {u v : Fin (q+1) → ℂ} {s t : Fin (q+1)}

theorem retained_iff (m q : ℕ) (w : Space (q+1)) :
    w ∈ retained (origin m) q ↔ ∀ i : Fin (q+1), i.val < m → erase i w = 0 := by
  constructor
  · intro h i hi
    rw [← unit_lower]
    exact h _ (excluded_low hi)
  intro h v hv
  rw [lower_apply]
  refine sum_eq_zero fun i _ ↦ ?_
  by_cases hi : i.val < m
  · rw [h _ hi,smul_zero]
  have he : v i = 0 := (axis_left i v).symm.trans (hv _ (high_allowed (le_of_not_gt hi)))
  rw [he,zero_smul]

def kernelAt (q m : ℕ) := Cut.zero (origin m) q

theorem in_kernel (w : Space (q+1)) :
    w ∈ kernelAt q m ↔ w ∈ Z q ∧ ∀ i : Fin (q+1), i.val < m → erase i w = 0 :=
  and_congr_right fun _ ↦ retained_iff m q w

theorem conserved (a : ℝ) (hw : w ∈ kernelAt q m) : generator _ a w ∈ kernelAt q m := by
  obtain ⟨hz,he⟩ := (in_kernel w).mp hw
  apply (in_kernel _).mpr
  change weight _ a w ∈ Z q ∧ _
  constructor
  · rw [mem_Z]
    intro b hb
    have h := row_weight a b w
    rw [(mem_Z w).mp hz b hb,map_zero,smul_zero,add_zero] at h
    exact h.symm
  intro i hi
  have h := erase_weight a i w
  rw [he _ hi,map_zero,smul_zero,add_zero] at h
  exact h.symm

theorem fixed_projection (hf : Fixed r w) (m : ℕ) :
    Fixed r ((kernelAt q m).starProjection w) := by
  apply eigen_support 0
  rw [intertwine (kernelAt q m) _ _ _ (self 0) (fun _ ↦ conserved _) (fun _ ↦ conserved _),
    eigen _ hf,map_smul]

theorem occupied (hw : w ∈ sector _ n) (hf : Fixed r w) (i : Fin (q+1)) :
    put i (erase i w) ∈ sector _ n ∧ Fixed r (put i (erase i w)) := by
  constructor
  · cases n with
    | zero => rw [empty hw,map_zero]; exact (sector _ _).zero_mem
    | succ n => exact put_sector (erase_sector hw _) _
  intro I hi
  simp only [projection,hf I hi,ite_self]

end Laughlin.Occupied.Polar
