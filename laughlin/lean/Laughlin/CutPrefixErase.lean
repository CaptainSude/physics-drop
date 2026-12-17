import Laughlin.CutPrefix

/-! # Extending by empty modes intertwines all annihilators -/
noncomputable section
namespace Laughlin.Occupied.Cut
open Finset Real
open Jets hiding sq
open scoped ComplexConjugate InnerProductSpace
variable {n q k m : ℕ} {i j : Fin n} {I : Occupation n}
variable (h : n ≤ m) {J : Occupation m} {w : Space m}

theorem vacant {i : Fin m} (w : Space m) :
    erase i w = 0 ↔ ∀ J, i ∈ J → w J = 0 := by
  constructor
  · intro he J hi
    have hz : erase i w (J.erase i) = 0 := by rw [he]; rfl
    rw [erase_apply,if_neg (notMem_erase _ _),insert_erase hi] at hz
    exact (mul_eq_zero.mp hz).resolve_left (norm_ne_zero_iff.mp (by rw [sgn_norm]; norm_num))
  intro hw
  refine PiLp.ext fun J ↦ ?_
  simp [erase_apply,hw _ (mem_insert_self ..)]

theorem vanish (x : Space n) (j : Fin m) (hj : j ∉ initial h) :
    erase j (extend h x) = 0 := by
  apply (vacant _).mpr
  intro J hJ
  exact outside h x (fun hs ↦ hj (hs hJ))

theorem push_sgn (i : Fin n) (I : Occupation n) :
    sgn (Fin.castLE h i) (push h I) = sgn i I := by
  change sgn _ (I.map (Fin.castLEEmb h)) = _
  rw [sgn,filter_map,card_map]
  rfl

theorem keep (x : Space n) (i : Fin n) :
    erase (Fin.castLE h i) (extend h x) = extend h (erase i x) := by
  refine PiLp.ext fun J ↦ ?_
  change erase _ (copy h x) J = copy h _ J
  rw [erase_apply]
  by_cases hj : J ⊆ initial h
  · obtain ⟨I,rfl⟩ := all_initial h hj
    have hm : Fin.castLE h i ∈ push h I ↔ i ∈ I := mem_map' (Fin.castLEEmb h)
    have he : insert (Fin.castLE h i) (push h I) = push h (insert i I) :=
      (map_insert (Fin.castLEEmb h) i I).symm
    rw [if_congr hm rfl rfl,he,push_sgn,at_push,at_push,erase_apply]
  rw [outside h _ hj,outside h x (fun hs ↦ hj (insert_subset_iff.mp hs).2)]
  simp

theorem lifted (x : Space n) (v : Fin m → ℂ) :
    lower v (extend h x) = extend h (lower (v ∘ Fin.castLE h) x) := by
  rw [lower_apply,lower_apply,map_sum]
  refine (sum_subset (subset_univ (initial h)) ?_).symm.trans ?_
  · intro j _ hj
    rw [vanish h x j hj,smul_zero]
  rw [initial,sum_map]
  exact sum_congr rfl fun i _ ↦ by rw [map_smul,← keep]; rfl

end Laughlin.Occupied.Cut
