import Laughlin.PluralUnique

/-! # Charge conservation for the spectral projection, including a multiple point -/
noncomputable section
namespace Laughlin.Occupied.Cut
open Finset Real
open Jets hiding sq
open scoped ComplexConjugate InnerProductSpace
variable {n q k m : ℕ} {i j : Fin n} {I : Occupation n}
open Transport.Orbital
variable {r s : Pair} {u v : Fin (q+1) → ℂ} {A : Fin m → Pair}
open Chart
variable {p : Config m} {w : Space (q+1)}

theorem symmetric (x y : Space n) : inner ℝ (Q n x) y = inner ℝ x (Q n y) := by
  rw [Q_sum,Q_sum,sum_inner,_root_.inner_sum]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [real_inner_comm,real_inner,real_inner,← adj,← adj,← real_inner,
    ← real_inner,real_inner_comm]

theorem shifted (x : Space (q+1)) (b : ℕ) :
    Q _ (row q b x) = row q b (Q _ x) - row q b x - row q b x := by
  simp only [row_apply,map_sum,← sum_sub_distrib]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [(Q _).map_smul_of_tower,through,through,map_sub,smul_sub,smul_sub]

theorem number_stable (h : w ∈ zero A q) : Q _ w ∈ zero A q := by
  constructor
  · apply (mem_Z _).mpr
    intro b hb
    have he := shifted w b
    rw [(mem_Z _).mp h.1 _ hb,map_zero,sub_zero,sub_zero] at he
    exact he.symm
  intro u hu
  have he := dec u w
  rw [h.2 _ hu,map_zero,sub_zero] at he
  exact he.symm

theorem number_projection (A : Fin m → Pair) (h : w ∈ sector _ n) :
    (zero A q).starProjection w ∈ sector _ n := by
  let F := zero A q
  have he : F.starProjection (Q _ w) = Q _ (F.starProjection w) := by
    apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero (number_stable (F.starProjection_apply_mem _))
    intro y hy
    rw [← map_sub,symmetric,real_inner_comm]
    exact (Submodule.sub_starProjection_mem_orthogonal (K := F) w) _ (number_stable hy)
  rw [mem_sector] at h ⊢
  rw [← he,h,map_smul]

end Laughlin.Occupied.Cut
