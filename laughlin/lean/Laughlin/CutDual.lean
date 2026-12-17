import Laughlin.CutPoint

/-! # Independent constraints fill the whole discarded space -/
noncomputable section
namespace Laughlin.Occupied.Cut
open Finset Real
open Jets hiding sq
open scoped ComplexConjugate InnerProductSpace
variable {n q k m : ℕ} {i j : Fin n} {I : Occupation n}
open Transport.Orbital
variable {r s : Pair} {u v : Fin (q+1) → ℂ} {A : Fin m → Pair}
variable {P : Columns (q+1)}

theorem probe_sum (w : OneBody n) (U : Fin m → Fin n → ℂ) (x) :
    probeAt w (combine U x) = ∑ i, x i * probeAt w (U i) := by
  simp only [probeAt,combine,LinearMap.coe_mk,AddHom.coe_mk,Finset.sum_apply,Pi.smul_apply,
    smul_eq_mul,sum_mul,mul_sum,mul_assoc]
  rw [sum_comm]

theorem unique_probes {U : Fin m → Fin n → ℂ} {V : Fin m → OneBody n}
    (he : ∀ i j, probeAt (V i) (U j) = if j = i then 1 else 0) :
    Function.Injective (combine U) := by
  intro x y h
  funext i
  have ht := congrArg (probeAt (V i)) h
  simpa [probe_sum,he] using ht

theorem equal_complement (ha : Adapted A P) (hu : Excluded A u) (hv : Excluded A v)
    (he : ∀ i ∈ tail (kept q m), dot (P.U i) u = dot (P.U i) v) : u = v := by
  have H (i) : dot (P.U i) u = dot (P.U i) v := by
    by_cases hi : i ∈ initial (kept q m)
    · obtain ⟨j,_,rfl⟩ := mem_map.mp hi
      exact ((excluded ha _).mp hu j).trans ((excluded ha _).mp hv j).symm
    exact he i (mem_sdiff.mpr ⟨mem_univ _,hi⟩)
  exact (P.reconstruct u).symm.trans
    ((congrArg P.act (funext H)).trans (P.reconstruct v))

def readTail (P : Columns (q+1)) (m : ℕ) :
    (Fin (q+1) → ℂ) →ₗ[ℂ] (↥(tail (kept q m)) → ℂ) where
  toFun v i := dot (P.U i.val) v
  map_add' x y := by funext i; simp [dot,mul_add,sum_add_distrib]
  map_smul' c x := by funext i; simp [dot,mul_sum,mul_left_comm]

theorem dimension (hm : m ≤ q) :
    Module.finrank ℂ (Fin m → ℂ) = Module.finrank ℂ (↥(tail (kept q m)) → ℂ) := by
  rw [Module.finrank_pi,Module.finrank_pi,Fintype.card_coe,tail,card_sdiff_of_subset (subset_univ _)]
  simp only [initial,card_map,card_univ,Fintype.card_fin]
  omega

end Laughlin.Occupied.Cut
