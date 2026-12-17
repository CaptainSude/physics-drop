import Laughlin.CutTable

/-! # Completing any orthonormal family, with the chosen locations kept fixed -/
noncomputable section
namespace Laughlin.Occupied.Cut
open Finset Real
open Jets hiding sq
open scoped ComplexConjugate InnerProductSpace
variable {n q k m : ℕ} {i j : Fin n} {I : Occupation n}
abbrev OneBody (m : ℕ) := EuclideanSpace ℂ (Fin m)

def one (v : Fin m → ℂ) : OneBody m := WithLp.toLp 2 v

theorem herm (u v : OneBody m) : inner ℂ u v = dot u v := by
  rw [PiLp.inner_apply,dot]
  exact sum_congr rfl fun i _ ↦ by rw [RCLike.inner_apply,mul_comm]

theorem complete (v : Fin n → Fin m → ℂ)
    (hv : ∀ i j, dot (v i) (v j) = if i = j then 1 else 0)
    (e : Fin n ↪ Fin m) :
    ∃ P : Columns m, ∀ i, P.U (e i) = v i := by
  let f := Function.extend e (one ∘ v) 0
  have he (i) : f (e i) = one (v i) := e.injective.extend_apply _ _ i
  let s := Set.range e
  have ho : Orthonormal ℂ (s.restrict f) := by
    apply orthonormal_iff_ite.mpr
    rintro ⟨_,i,rfl⟩ ⟨_,j,rfl⟩
    simp only [Set.restrict_apply,he,herm,Subtype.mk.injEq,EmbeddingLike.apply_eq_iff_eq]
    exact hv i j
  obtain ⟨b,hb⟩ := ho.exists_orthonormalBasis_extension_of_card_eq (by simp [OneBody])
  let P : Columns m := {
    U i := (b i).ofLp
    axes i j := (herm (b i) (b j)).symm.trans (orthonormal_iff_ite.mp b.orthonormal i j) }
  refine ⟨P,fun i ↦ ?_⟩
  change (b (e i)).ofLp = _
  rw [hb _ (Set.mem_range_self i),he]
  rfl

end Laughlin.Occupied.Cut
