import Laughlin.CutSubspace

/-! # The common null space and double annihilation in the finite orbital space -/
noncomputable section
namespace Laughlin.Occupied.Cut
open Finset Real
open Jets hiding sq
open scoped ComplexConjugate InnerProductSpace
variable {n q k m : ℕ} {i j : Fin n} {I : Occupation n}
open Transport.Orbital
variable {r s : Pair} {u v : Fin (q+1) → ℂ} {A : Fin m → Pair}
variable {P : Columns (q+1)}

theorem closed (U : Fin n → Fin (q+1) → ℂ) (he : ∀ i, Allowed A (U i)) (x) :
    Allowed A (combine U x) := by
  choose W hW using he
  refine ⟨combine W x,fun r ↦ ?_⟩
  rw [combined,combined,mul_sum]
  exact sum_congr rfl fun i _ ↦ by rw [hW,mul_left_comm]

theorem duality (ha : Adapted A P) (hu : ∀ v, Excluded A v → dot u v = 0) :
    Allowed A u := by
  let x := fun i ↦ dot (orbitals P m i) u
  have he : combine (orbitals P m) x = u := by
    refine Eq.trans ?_ (P.reconstruct u)
    change _ = ∑ i, dot (P.U i) u • P.U i
    refine Eq.trans ?_ (sum_subset (subset_univ (initial (kept q m))) ?_)
    · rw [initial,sum_map]; rfl
    intro i _ hi
    have hz := hu _ (tail_excluded ha i (mem_sdiff.mpr ⟨mem_univ _,hi⟩))
    rw [commute,hz,map_zero,zero_smul]
  exact he ▸ closed (orbitals P m) ha x

theorem penalty_zero (w : Space (q+1)) :
    penalty A q w = 0 ↔ w ∈ retained A q := by
  rw [penalty,sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)]
  simp only [mem_univ,forall_true_left,sq_eq_zero_iff,norm_eq_zero,sub_eq_zero]
  constructor
  · intro hz v hv
    refine PiLp.ext fun I ↦ ?_
    have he : reduced w I ∈ polynomials A q :=
      Submodule.starProjection_eq_self_iff.mp (hz I).symm
    rw [← row_probe]
    exact he v hv
  intro h I
  symm
  apply Submodule.starProjection_eq_self_iff.mpr
  intro v hv
  rw [row_probe,h _ hv,PiLp.zero_apply]

def zero (A : Fin m → Pair) (q : ℕ) := Z q ⊓ retained A q

def energyAt (A : Fin m → Pair) (q : ℕ) (x) := H q x + penalty A q x

theorem zero_iff (x) : energyAt A q x = 0 ↔ x ∈ zero A q := by
  rw [energyAt,add_eq_zero_iff_of_nonneg
    (show 0 ≤ H q x from sum_nonneg fun _ _ ↦ sq_nonneg _)
    (show 0 ≤ penalty A q x from sum_nonneg fun _ _ ↦ sq_nonneg _),
    zero_energy,penalty_zero]
  rfl

end Laughlin.Occupied.Cut
