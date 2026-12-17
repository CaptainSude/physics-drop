import Laughlin.BargmannVectors

/-! # Completion of the alternating polynomials with Gaussian weight -/
noncomputable section
namespace Laughlin.Bargmann
open Finset Real Rim Droplet Chart Filter
open scoped ComplexConjugate Topology InnerProductSpace
variable {n k j q N : ℕ} {s t : ℝ}
open UniformSpace

def present (n : ℕ) := (embed n).domRestrict (exterior n)
abbrev Closure (n : ℕ) := Completion (LinearMap.range (present n))
def H (n : ℕ) := Closure n

instance (n) : NormedAddCommGroup (H n) := inferInstanceAs (NormedAddCommGroup (Closure n))
instance (n) : InnerProductSpace ℂ (H n) := inferInstanceAs (InnerProductSpace ℂ (Closure n))
instance (n) : CompleteSpace (H n) := inferInstanceAs (CompleteSpace (Closure n))

def insert (n : ℕ) : exterior n →ₗ[ℂ] H n :=
  Completion.toComplₗᵢ.toLinearMap.comp (present n).rangeRestrict

theorem dense (n : ℕ) : DenseRange (insert n) := by
  have h : DenseRange (Completion.coe' (α := LinearMap.range (present n))) :=
    Completion.denseRange_coe
  refine Dense.mono ?_ h
  rintro _ ⟨⟨_,x,rfl⟩,rfl⟩
  exact ⟨x,rfl⟩

theorem inner_insert (x y : exterior n) :
    inner ℂ (insert n x) (insert n y) = inner ℂ (embed n x.val) (embed n y.val) :=
  Completion.inner_coe ((present n).rangeRestrict x) ((present n).rangeRestrict y)

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]

theorem extend (f : exterior n →ₗ[ℂ] F) (c : ℝ)
    (hf : ∀ x, ‖f x‖ ≤ c * ‖insert n x‖) :
    ∃ L : H n →L[ℂ] F, ∀ x, L (insert n x) = f x := by
  let W := LinearMap.range (present n)
  let j := (present n).rangeRestrict
  obtain ⟨i,hi⟩ := j.exists_rightInverse_of_surjective (present n).range_rangeRestrict
  have hr (y : W) : j (i y) = y := LinearMap.congr_fun hi y
  have he (x : exterior n) : ‖insert n x‖ = ‖j x‖ := Completion.norm_coe _
  let l := (f.comp i).mkContinuous c (fun y ↦ (hf _).trans_eq (by rw [he,hr]))
  let e : W →L[ℂ] H n := Completion.toComplL
  have hd : DenseRange e := Completion.denseRange_coe
  have hu : IsUniformInducing e := Completion.isUniformInducing_coe _
  refine ⟨l.extend e hd hu,fun x ↦ ?_⟩
  change l.extend e hd hu (e (j x)) = _
  rw [ContinuousLinearMap.extend_eq]
  change f (i (j x)) = f x
  rw [← sub_eq_zero,← map_sub]
  apply norm_le_zero_iff.mp
  exact (hf _).trans_eq (by rw [he,map_sub,hr,sub_self,norm_zero,mul_zero])

theorem ext {G : Type} [NormedAddCommGroup G] [NormedSpace ℂ G]
    {L M : H n →L[ℂ] G} (h : ∀ x, L (insert n x) = M (insert n x)) : L = M :=
  DFunLike.ext' ((dense n).equalizer L.continuous M.continuous (funext h))

end Laughlin.Bargmann
