import Laughlin.OccupationParity

/-! # Creation and annihilation in exterior coordinates -/
noncomputable section
namespace Laughlin.Occupied
open Jets Finset
open scoped ComplexConjugate InnerProductSpace
variable {n q k m : ℕ} {i j : Fin n} {I : Occupation n}
variable {x y : Space n} {c : ℂ}

abbrev End (n : ℕ) := Space n →L[ℂ] Space n

def erase (i : Fin n) : End n :=
  LinearMap.toContinuousLinearMap {
    toFun x := WithLp.toLp 2 (fun I ↦ if i ∈ I then 0 else sgn i I * x (insert i I))
    map_add' x y := by
      apply PiLp.ext
      intro I
      by_cases hi : i ∈ I <;> simp [hi,mul_add]
    map_smul' z x := by
      apply PiLp.ext
      intro I
      by_cases hi : i ∈ I <;> simp [hi,mul_left_comm]
  }

def put (i : Fin n) : End n :=
  LinearMap.toContinuousLinearMap {
    toFun x := WithLp.toLp 2 (fun I ↦ if i ∈ I then sgn i I * x (I.erase i) else 0)
    map_add' x y := by
      apply PiLp.ext
      intro I
      by_cases hi : i ∈ I <;> simp [hi,mul_add]
    map_smul' z x := by
      apply PiLp.ext
      intro I
      by_cases hi : i ∈ I <;> simp [hi,mul_left_comm]
  }

theorem erase_apply (i : Fin n) (x : Space n) (I) :
    erase i x I = if i ∈ I then 0 else sgn i I * x (insert i I) := rfl

theorem put_apply (i : Fin n) (x : Space n) (I) :
    put i x I = if i ∈ I then sgn i I * x (I.erase i) else 0 := rfl

theorem sgn_mul (i : Fin n) (I) (z : ℂ) : sgn i I * (sgn i I * z) = z := by
  rw [← mul_assoc,sgn_sq,one_mul]

theorem norm_sq (x : Space n) : ‖x‖^2 = ∑ I, ‖x I‖^2 := PiLp.norm_sq_eq_of_L2 _ x

theorem sum_apply {ι : Type*} (s : Finset ι) (v : ι → Space n) (I : Occupation n) :
    (∑ i ∈ s, v i) I = ∑ i ∈ s, v i I := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha h => rw [sum_insert ha,sum_insert ha,PiLp.add_apply,h]

end Laughlin.Occupied
