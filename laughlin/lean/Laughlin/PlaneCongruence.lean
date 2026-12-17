import Laughlin.SphereMirror

/-!
# Matching planar vectors with equal real Gram matrices

A possibly degenerate family needs at most one common rotation and
one reflection. There is no spanning hypothesis.
-/
noncomputable section
namespace Laughlin.Sphere
open Complex
open scoped ComplexConjugate

def pairing (z w : ℂ) := (conj z*w).re

namespace Planar
variable {ι : Type*} {x y : ι → ℂ}
  (h : ∀ i j, pairing (x i) (x j) = pairing (y i) (y j))

theorem sign {a b : ι → ℝ} (e : ∀ i j, a i*a j = b i*b j) :
    (∀ i, a i = b i) ∨ ∀ i, a i = -b i := by
  by_cases he : ∀ i, a i = b i
  · exact Or.inl he
  obtain ⟨j,hj⟩ := not_forall.mp he
  have hn : a j = -b j := (sq_eq_sq_iff_eq_or_eq_neg.mp (by simpa [sq] using e j j)).resolve_left hj
  have hp : b j ≠ 0 := by intro hz; apply hj; simp [hz,hn]
  right
  intro i
  apply mul_right_cancel₀ hp
  have h' := e i j
  rw [hn,mul_neg] at h'
  rw [neg_mul]; linarith

include h

theorem norms (i) : ‖x i‖ = ‖y i‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [← normSq_eq_norm_sq,← normSq_eq_norm_sq]
  simpa [pairing,normSq_apply] using h i i

theorem horizontal (he : ∀ i, (x i).re = (y i).re) :
    (∀ i, y i = x i) ∨ ∀ i, y i = conj (x i) := by
  have hm (i j) : (y i).im*(y j).im = (x i).im*(x j).im := by
    have he' := h i j
    simp only [pairing,mul_re,conj_re,conj_im,he] at he'
    linarith
  rcases sign hm with e|e
  · exact Or.inl fun i ↦ Complex.ext (he i).symm (e i)
  exact Or.inr fun i ↦ Complex.ext (he i).symm (e i)

theorem mixed (k : ι) :
    (∀ i, conj (y k)*y i = conj (x k)*x i) ∨
    ∀ i, conj (y k)*y i = conj (conj (x k)*x i) := by
  have aux (a b c : ℂ) :
      pairing (conj a*b) (conj a*c) = normSq a * pairing b c := by
    simp only [pairing,mul_re,mul_im,conj_re,conj_im,normSq_apply]
    ring
  apply horizontal (x := fun i ↦ conj (x k)*x i) (y := fun i ↦ conj (y k)*y i)
  · intro i j
    rw [aux,aux,normSq_eq_norm_sq,normSq_eq_norm_sq,norms h,h i j]
  exact fun i ↦ h k i

theorem align : ∃ z : ℂ, ‖z‖ = 1 ∧
    ((∀ i, y i = z*x i) ∨ ∀ i, y i = z*conj (x i)) := by
  by_cases hz : ∀ i, x i = 0
  · refine ⟨1,norm_one,Or.inl fun i ↦ ?_⟩
    rw [one_mul,hz]
    exact norm_eq_zero.mp (by rw [← norms h,hz,norm_zero])
  obtain ⟨k,hk⟩ := not_forall.mp hz
  have hy : conj (y k) ≠ 0 := norm_ne_zero_iff.mp (by
    rw [norm_conj,← norms h]; exact norm_ne_zero_iff.mpr hk)
  rcases mixed h k with he|he
  · refine ⟨conj (x k)/conj (y k),?_,Or.inl fun i ↦ ?_⟩
    · rw [norm_div,norm_conj,norm_conj,norms h,div_self (by
        rw [← norms h]; exact norm_ne_zero_iff.mpr hk)]
    rw [div_mul_eq_mul_div,← he, mul_div_cancel_left₀ _ hy]
  refine ⟨x k/conj (y k),?_,Or.inr fun i ↦ ?_⟩
  · rw [norm_div,norm_conj,norms h,div_self (by
      rw [← norms h]; exact norm_ne_zero_iff.mpr hk)]
  have hi := he i
  rw [map_mul,starRingEnd_self_apply] at hi
  rw [div_mul_eq_mul_div,← hi,mul_div_cancel_left₀ _ hy]

end Planar
end Laughlin.Sphere
