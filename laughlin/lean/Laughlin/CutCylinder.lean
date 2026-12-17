import Laughlin.CutPrefixErase

/-! # Characterizing the range of the compressed Fock inclusion -/
noncomputable section
namespace Laughlin.Occupied.Cut
open Finset Real
open Jets hiding sq
open scoped ComplexConjugate InnerProductSpace
variable {n q k m : ℕ} {i j : Fin n} {I : Occupation n}
variable (h : n ≤ m) {w : Space m}
variable (P : Columns m)

def J := P.Y.toLinearIsometry.comp (extend h)

theorem J_eq (x : Space n) : J h P x = P.Y (extend h x) := rfl

def restrict (v : Fin m → ℂ) (i : Fin n) := dot (P.U (Fin.castLE h i)) v

theorem intertwine (x : Space n) (v : Fin m → ℂ) :
    lower v (J h P x) = J h P (lower (restrict h P v) x) := by
  rw [J_eq,J_eq]
  conv_lhs => lhs; rw [← P.reconstruct v]
  rw [← P.Y_lower,lifted]
  rfl

theorem pullback (w : Space m) (hw : ∀ i, i ∉ initial h → erase i w = 0) :
    ∃ x, extend h x = w := by
  refine ⟨WithLp.toLp 2 (fun I ↦ w (push h I)),PiLp.ext fun I ↦ ?_⟩
  by_cases hi : I ⊆ initial h
  · obtain ⟨I,rfl⟩ := all_initial h hi
    exact at_push h _ _
  obtain ⟨i,hi',ho⟩ := not_subset.mp hi
  exact (outside h _ hi).trans ((vacant w).mp (hw i ho) _ hi').symm

theorem contained (w : Space m) : (∃ x, J h P x = w) ↔
    ∀ i, i ∉ initial h → lower (P.U i) w = 0 := by
  constructor
  · rintro ⟨x,rfl⟩ i hi
    rw [J_eq,← P.Y_delete,vanish h x i hi,map_zero]
  intro hw
  obtain ⟨x,hx⟩ := pullback h (P.Y.symm w) (fun i hi ↦ P.Y.injective (by
    rw [P.Y_delete,P.Y.apply_symm_apply,hw i hi,map_zero]))
  exact ⟨x,by rw [J_eq,hx,P.Y.apply_symm_apply]⟩

theorem physical (w : Space m) : (∃ x, J h P x = w) ↔
    ∀ v, (∀ i, dot (P.U (Fin.castLE h i)) v = 0) → lower v w = 0 := by
  constructor
  · rintro ⟨x,rfl⟩ v hv
    rw [intertwine]
    simp [lower_apply,restrict,hv]
  intro hw
  apply (contained h P w).mpr
  intro i hi
  exact hw _ (fun j ↦ (P.axes _ _).trans (if_neg (fun he ↦
    hi (mem_map.mpr ⟨j,mem_univ _,he⟩))))

end Laughlin.Occupied.Cut
