import Laughlin.PolarRotation

/-! # Intertwining orthogonal projections on adjacent number sectors -/
noncomputable section
namespace Laughlin.Occupied.Polar
open Finset Real Transport
open scoped InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {n q r : ℕ}

theorem intertwine (V W : Submodule ℝ E) (A B : Op E)
    (ht : ∀ x y, inner ℝ x (A y) = inner ℝ (B x) y)
    (h : ∀ x ∈ V, A x ∈ W) (h' : ∀ x ∈ W, B x ∈ V) (x : E) :
    A (V.starProjection x) = W.starProjection (A x) := by
  symm
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero (h _ (V.starProjection_apply_mem _))
  intro y hy
  rw [← map_sub,real_inner_comm,ht]
  exact (Submodule.sub_starProjection_mem_orthogonal (K := V) x) _ (h' y hy)

theorem erase_sector {x : Space q} (hx : x ∈ sector _ (n+1)) (i : Fin q) :
    erase i x ∈ sector _ n := by
  rw [← cut_val]
  exact fewer hx i.val

theorem put_sector {x : Space q} (hx : x ∈ sector _ n) (i : Fin q) :
    put i x ∈ sector _ (n+1) := by
  rw [mem_sector] at hx ⊢
  rw [up,hx,(put i).map_smul_of_tower,Nat.cast_add,Nat.cast_one,add_smul,one_smul]

theorem erase_project (i : Fin q) (x : Space q) :
    erase i ((sector _ (n+1)).starProjection x) =
      (sector _ n).starProjection (erase i x) := by
  refine intertwine _ _ ((erase i).restrictScalars ℝ) ((put i).restrictScalars ℝ)
    (fun u v ↦ ?_) (fun _ hx ↦ erase_sector hx _) (fun _ hx ↦ put_sector hx _) _
  change inner ℝ u (erase i v) = inner ℝ (put i u) v
  rw [real_inner_comm,real_inner_comm v (put i u),real_inner,real_inner,adj]

theorem interaction_sector {x : Space (q+1)} (hx : x ∈ sector _ n) :
    interaction q x ∈ sector _ n := by
  rw [mem_sector] at hx ⊢
  change Q _ (Source.operator q x) = _ • Source.operator q x
  rw [← count_commutes,hx,(Source.operator q).map_smul_of_tower]

theorem interaction_project (x : Space (q+1)) :
    interaction q ((sector _ n).starProjection x) =
      (sector _ n).starProjection (interaction q x) :=
  intertwine (sector _ n) (sector _ n) (interaction q) (interaction q)
    (fun u v ↦ Source.symmetric u v) (fun _ ↦ interaction_sector) (fun _ ↦ interaction_sector) x

end Laughlin.Occupied.Polar
