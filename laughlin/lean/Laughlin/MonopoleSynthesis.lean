import Laughlin.MonopoleBands

/-! # Finite synthesis of the free zero eigenspace -/
noncomputable section
namespace Laughlin.Occupied.Mobile
open Chart Finset MeasureTheory Filter Tracer
open Transport.Orbital
open scoped ComplexConjugate Topology
variable {n m k q : ℕ}
open Globe
variable {A : Fin m → Point}

abbrev Table (n m : ℕ) := Nodes n m → Bath n m

def primary (j : Nodes n m) (v : Bath n m) :=
  part n (0 : Fin m → ℕ) j 0 v

theorem primary_apply (j : Nodes n m) (v : Bath n m) (z) :
    primary j v z = (∏ i, base (j i) (z i)) • v := by
  change (∏ i, base (j i) (z i) * conj (base (q := 0) 0 (z i))) • v = _
  simp [base_zero]

def polynomial : Table n m →ₗ[ℂ] C(Coordinates m,Bath n m) where
  toFun V := ∑ j, primary j (V j)
  map_add' V W := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun j _ ↦ ?_
    apply ContinuousMap.ext
    intro z
    simp only [ContinuousMap.add_apply,primary_apply,Pi.add_apply,smul_add]
  map_smul' c V := by
    rw [RingHom.id_apply,smul_sum]
    refine sum_congr rfl fun j _ ↦ ?_
    apply ContinuousMap.ext
    intro z
    rw [ContinuousMap.smul_apply,primary_apply,primary_apply,Pi.smul_apply,smul_comm]

def synth : Table n m →ₗ[ℂ] SectionSpace n m := embed.comp polynomial

theorem synth_apply (V : Table n m) :
    synth V = ∑ j, embed (primary j (V j)) :=
  map_sum embed (fun j ↦ primary j (V j)) univ

theorem synth_single (j : Nodes n m) (v : Bath n m) :
    synth (Pi.single j v) = embed (primary j v) := by
  rw [synth_apply,sum_eq_single_of_mem j (mem_univ j),Pi.single_eq_same]
  intro i _ h
  have he : primary i ((Pi.single j v : Table n m) i) = 0 := by
    apply ContinuousMap.ext
    intro z
    rw [primary_apply,Pi.single_eq_of_ne h,smul_zero]
    rfl
  rw [he,map_zero]

theorem synth_mem (V : Table n m) : synth V ∈ band n m 0 := by
  rw [synth_apply]
  exact (band ..).sum_mem fun j _ ↦ Submodule.subset_span
    (show embed (primary j (V j)) ∈ pool n m 0 from
      ⟨0,(level_zero _ _).le,j,0,V j,rfl⟩)

end Laughlin.Occupied.Mobile
