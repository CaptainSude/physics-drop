import Laughlin.CutCoherent

/-! # Extension of an occupation vector by vacancies -/
noncomputable section
namespace Laughlin.Occupied.Cut
open Finset Real
open Jets hiding sq
open scoped ComplexConjugate InnerProductSpace
variable {n q k m : ℕ} {i j : Fin n} {I : Occupation n}
variable (h : n ≤ m) {J : Occupation m} {w : Space m}

def initial := univ.map (Fin.castLEEmb h)

def push : Occupation n ↪ Occupation m :=
  ⟨Finset.map (Fin.castLEEmb h),map_injective _⟩

theorem inside (I : Occupation n) : push h I ⊆ initial h :=
  subset_map_iff.mpr ⟨I,subset_univ _,rfl⟩

theorem all_initial (hJ : J ⊆ initial h) : ∃ I, push h I = J := by
  obtain ⟨I,_,he⟩ := subset_map_iff.mp hJ
  exact ⟨I,he.symm⟩

def copy (x : Space n) : Space m :=
  WithLp.toLp 2 (Function.extend (push h) (fun I ↦ x I) 0)

theorem at_push (x : Space n) (I) : copy h x (push h I) = x I :=
  (push h).injective.extend_apply (fun I ↦ x I) 0 I

theorem outside (x : Space n) (hJ : ¬ J ⊆ initial h) : copy h x J = 0 :=
  Function.extend_apply' (f := push h) (fun I ↦ x I) 0 J
    (by rintro ⟨I,rfl⟩; exact hJ (inside ..))

theorem copied (x : Space n) : ‖copy h x‖ = ‖x‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [norm_sq,norm_sq]
  symm
  trans ∑ J ∈ univ.map (push h), ‖copy h x J‖^2
  · rw [sum_map]; simp_rw [at_push]
  refine sum_subset (subset_univ _) fun J _ hJ ↦ ?_
  have he : ¬ J ⊆ initial h := by
    intro h'
    obtain ⟨I,rfl⟩ := all_initial h h'
    exact hJ (mem_map.mpr ⟨I,mem_univ _,rfl⟩)
  simp [outside h x he]

def extend : Space n →ₗᵢ[ℂ] Space m where
  toFun := copy h
  map_add' x y := by
    refine PiLp.ext fun J ↦ ?_
    rw [PiLp.add_apply]
    by_cases hj : J ⊆ initial h
    · obtain ⟨I,rfl⟩ := all_initial h hj
      rw [at_push,at_push,at_push,PiLp.add_apply]
    simp [outside h _ hj]
  map_smul' z x := by
    refine PiLp.ext fun J ↦ ?_
    rw [PiLp.smul_apply,RingHom.id_apply]
    by_cases hj : J ⊆ initial h
    · obtain ⟨I,rfl⟩ := all_initial h hj
      rw [at_push,at_push,PiLp.smul_apply]
    simp [outside h _ hj]
  norm_map' := copied h

end Laughlin.Occupied.Cut
