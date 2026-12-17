import Laughlin.OccupationNumber

/-! # Exact number sectors, vacuum readout and the field commutators -/
noncomputable section
namespace Laughlin.Occupied
open Jets Finset
open scoped ComplexConjugate InnerProductSpace
variable {n q k m : ℕ} {i j : Fin n} {I : Occupation n}
variable {x y : Space n} {c : ℂ}
variable {u v w : Fin n → ℂ}

theorem dec (u : Fin n → ℂ) (x : Space n) :
    Q n (lower u x) = lower u (Q n x) - lower u x := by
  simp only [lower_apply,map_sum,map_smul,down,smul_sub,sum_sub_distrib]

theorem inc (u : Fin n → ℂ) (x : Space n) :
    Q n (raise u x) = raise u (Q n x) + raise u x := by
  simp only [raise_apply,map_sum,map_smul,up,smul_add,sum_add_distrib]

def ket (I : Occupation n) : Space n := EuclideanSpace.single I 1

theorem ket_at (I L : Occupation n) : ket I L = if L = I then 1 else 0 :=
  EuclideanSpace.single_apply ..

theorem nonzero (I : Occupation n) : ket I ≠ 0 := by
  intro h
  have he := ket_at I I
  rw [h,PiLp.zero_apply,if_pos rfl] at he
  exact zero_ne_one he

def sector (n N : ℕ) : Submodule ℝ (Space n) :=
  LinearMap.ker ((Q n).restrictScalars ℝ - (N:ℝ) • (1 : Space n →L[ℝ] Space n)).toLinearMap

theorem mem_sector (x : Space n) (N : ℕ) : x ∈ sector n N ↔ Q n x = (N:ℝ) • x :=
  sub_eq_zero

theorem exists_sector (h : m ≤ n) : sector n m ≠ ⊥ := by
  obtain ⟨I,_,hi⟩ := exists_subset_card_eq (s:= (univ : Occupation n)) (by simpa using h : m ≤ _)
  have hm : ket I ∈ sector n m := by
    rw [mem_sector]
    apply PiLp.ext
    intro K
    rw [Q_apply,PiLp.smul_apply,Complex.real_smul,ket_at,Complex.ofReal_natCast]
    split
    next e => rw [e,hi]
    simp
  intro hz
  rw [hz,Submodule.mem_bot] at hm
  exact nonzero I hm

def vacuum (n : ℕ) : Space n →L[ℝ] ℂ := (EuclideanSpace.proj (∅ : Occupation n)).restrictScalars ℝ

theorem vacuum_norm (x : Space n) (h : Q n x = 0) : ‖vacuum n x‖ = ‖x‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [norm_sq, sum_eq_single_of_mem ∅ (mem_univ _)]
  · rfl
  intro I _ hi
  have he := Q_apply x I
  rw [h,PiLp.zero_apply] at he
  have hz := (mul_eq_zero.mp he.symm).resolve_left (Nat.cast_ne_zero.mpr (card_ne_zero.mpr
    (nonempty_iff_ne_empty.mpr hi)))
  rw [hz,norm_zero,zero_pow (by decide : 2 ≠ 0)]

end Laughlin.Occupied
