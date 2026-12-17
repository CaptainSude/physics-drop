import Laughlin.CutBundle

/-! # The one-body test and penalty defined without an adapted basis -/
noncomputable section
namespace Laughlin.Occupied.Cut
open Finset Real
open Jets hiding sq
open scoped ComplexConjugate InnerProductSpace
variable {n q k m : ℕ} {i j : Fin n} {I : Occupation n}
open Transport.Orbital
variable {r s : Pair} {u v : Fin (q+1) → ℂ} {A : Fin m → Pair}
variable {P : Columns (q+1)}
open scoped InnerProductSpace

def polynomials (A : Fin m → Pair) (q : ℕ) : Submodule ℂ (OneBody (q+1)) where
  carrier := {w | ∀ v, Excluded A v → probeAt w v = 0}
  zero_mem' v _ := by simp [probeAt]
  add_mem' {x y} hx hy v hv := by
    rw [← inner_probe,inner_add_right,inner_probe,inner_probe,hx _ hv,hy _ hv,zero_add]
  smul_mem' c w hw v hv := by
    rw [← inner_probe,inner_smul_right,inner_probe,hw _ hv,mul_zero]

theorem member (hu : Allowed A u) : flip u ∈ polynomials A q := by
  intro v hv
  have he := hv u hu
  rw [← he]
  exact sum_congr rfl fun i _ ↦ mul_comm _ _

def penalty (A : Fin m → Pair) (q : ℕ) (w : Space (q+1)) :=
  ∑ I, ‖reduced w I - (polynomials A q).starProjection (reduced w I)‖^2

theorem loss_formula (ha : Adapted A P) (v : OneBody (q+1)) :
    ‖v - (polynomials A q).starProjection v‖^2 =
      ∑ j ∈ tail (kept q m), ‖probeAt v (P.U j)‖^2 := by
  let K := polynomials A q
  let w := K.starProjection v
  change ‖v - w‖^2 = _
  rw [← probe_norm P]
  symm
  refine Eq.trans (b := ∑ j ∈ tail (kept q m), ‖probeAt (v-w) (P.U j)‖^2)
    (sum_congr rfl ?_) (sum_subset (subset_univ _) ?_)
  · intro i hi
    have he : probeAt w (P.U i) = 0 := K.starProjection_apply_mem v _ (tail_excluded ha i hi)
    rw [← inner_probe] at he
    rw [← inner_probe,← inner_probe,inner_sub_right,he,sub_zero]
  intro i _ hi
  have hi' : i ∈ initial (kept q m) := by
    by_contra h
    exact hi (mem_sdiff.mpr ⟨mem_univ _,h⟩)
  obtain ⟨j,_,rfl⟩ := mem_map.mp hi'
  have hy : v - w ∈ Kᗮ := Submodule.sub_starProjection_mem_orthogonal _
  erw [← inner_probe,hy _ (member (ha j)),norm_zero,zero_pow (by decide : 2 ≠ 0)]

theorem penalty_eq (ha : Adapted A P) (w) : penalty A q w = cost (kept q m) P w := by
  simp_rw [penalty,loss_formula ha,row_probe,cost,norm_sq]
  rw [sum_comm]

end Laughlin.Occupied.Cut
