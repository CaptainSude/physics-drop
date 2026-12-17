import Laughlin.AssemblyRotation

/-! # Affine evaluation columns in a fixed spin basis -/
noncomputable section
namespace Laughlin.Transport.Orbital
open MeasureTheory Sphere Finset Real
open scoped ComplexConjugate Topology
variable {k q : ℕ} {z w : ℂ}
  {X Θ : Type*} [MeasurableSpace X] [MeasurableSpace Θ] {μ : Measure X}
  {d : X → X → ℝ} {ν : Measure Θ} {R : Angle ν} {B : Axes μ d R} {a x y : X}
open Chart
variable {C : Affine μ d} {u v : Pair}

structure Columns (B : Axes μ d R) (a : X) (C : Affine μ d) where
  u : Pair
  v : Pair
  lift : ∀ z, ∃ s : ℂ, ‖s‖^2 = metric z ∧
    change u v z = s • ray B a (C.point z)

theorem affine_ratio {o : X}
    (j : represents B o x (first z) (z*first z)) : B.v o x = z * h d o x := by
  obtain ⟨s,hs,he,hg⟩ := j
  apply mul_left_cancel₀ (show s ≠ 0 by intro h0; simp [h0] at hs)
  rw [← hg,he,mul_left_comm]

theorem columns (a : X) (h : Pointed B C) : Nonempty (Columns B a C) := by
  obtain ⟨o,ho⟩ := h
  obtain ⟨p,_,hp⟩ := at_change B a o
  refine ⟨ray B a o,p • mate (ray B a o),fun z ↦ ?_⟩
  obtain ⟨t,ht,he⟩ := hp (C.point z) z (affine_ratio (ho z))
  have hs : ‖t * first z‖ = (liftRadius z)⁻¹ := by
    rw [norm_mul,ht,one_mul,Complex.norm_real,Real.norm_eq_abs,first,
      abs_of_pos (inv_pos.mpr (liftRadius_pos _))]
  have hn : t * first z ≠ 0 := norm_pos_iff.mp (hs ▸ inv_pos.mpr (liftRadius_pos _))
  refine ⟨(t * first z:ℂ)⁻¹,?_,?_⟩
  · rw [norm_inv,hs,inv_inv,liftRadius_sq]
  rw [he,inv_smul_smul₀ hn]

end Laughlin.Transport.Orbital
