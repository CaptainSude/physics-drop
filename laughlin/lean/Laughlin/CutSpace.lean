import Laughlin.CutSpanning

/-! # Fock space of a divisor, independent of a basis -/
noncomputable section
namespace Laughlin.Occupied.Cut
open Finset Real
open Jets hiding sq
open scoped ComplexConjugate InnerProductSpace
variable {n q k m : ℕ} {i j : Fin n} {I : Occupation n}
open Transport.Orbital
variable {r s : Pair} {u v : Fin (q+1) → ℂ} {A : Fin m → Pair}
variable {P : Columns (q+1)}

def orbitals (P : Columns (q+1)) (m : ℕ) (i : Fin (q-m+1)) :=
  P.U (Fin.castLE (kept q m) i)

theorem axes (P : Columns (q+1)) (m : ℕ) (i j : Fin (q-m+1)) :
    dot (orbitals P m i) (orbitals P m j) = if i = j then 1 else 0 := by
  simp only [orbitals,P.axes,(Fin.castLE_injective _).eq_iff]

def Excluded (A : Fin m → Pair) (v : Fin (q+1) → ℂ) :=
  ∀ u, Allowed A u → dot u v = 0

theorem excluded (ha : Adapted A P) (v : Fin (q+1) → ℂ) :
    Excluded A v ↔ ∀ i, dot (P.U (Fin.castLE (kept q m) i)) v = 0 := by
  refine ⟨fun h i ↦ h _ (ha i),fun h u hu ↦ ?_⟩
  obtain ⟨x,rfl⟩ := spanning (orbitals P m) (axes P m) ha hu
  change dot (∑ i, x i • orbitals P m i) v = _
  rw [dot_left]
  exact sum_eq_zero fun i _ ↦ by rw [orbitals,h,mul_zero]

def retained (A : Fin m → Pair) (q : ℕ) : Submodule ℝ (Space (q+1)) where
  carrier := {w | ∀ v, Excluded A v → lower v w = 0}
  zero_mem' _ _ := map_zero _
  add_mem' {x y} hx hy v hv := by rw [map_add,hx _ hv,hy _ hv,zero_add]
  smul_mem' z w hw v hv := by rw [(lower v).map_smul_of_tower z w,hw _ hv,smul_zero]

theorem image (ha : Adapted A P) (w : Space (q+1)) :
    (∃ x, J (kept q m) P x = w) ↔ w ∈ retained A q := by
  rw [physical]
  change _ ↔ ∀ v, Excluded A v → lower v w = 0
  simp only [excluded ha]

end Laughlin.Occupied.Cut
