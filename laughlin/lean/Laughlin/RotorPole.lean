import Laughlin.RotorColumn

/-! # A pin trajectory in the chart centered at its initial point -/
noncomputable section
namespace Laughlin.Transport.Column
open MeasureTheory Sphere Real Filter
open scoped ComplexConjugate Topology RealInnerProductSpace
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {d : X → X → ℝ} {m n : ℕ}
   {E α β I : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
   [FiniteDimensional ℝ E] [Fintype α] [Zero α] [Fintype β] [Zero β]
   {A : Fin m → X} {K : ℝ}
variable {Θ : Type*} [MeasurableSpace Θ] {ν : Measure Θ} {R : Angle ν}
  {B : Axes μ d R} {u t : ℝ} {a x : X} {Q : Rotor t} {P : Apparatus E α β I μ d A n K}

theorem recenter (B : Axes μ d R) (a x : X) :
    ∃ p : ℂ, ‖p‖ = 1 ∧ ∀ (y : X) (z : ℂ),
      wedge d B.v a y x = z * dot d B.v a x y →
      B.v x y = p*z*h d x y := by
  obtain ⟨f,hf,hw,hd⟩ := B.transition a x
  have hp (y : X) : f y ≠ 0 := norm_pos_iff.mp (by rw [hf]; norm_num)
  refine ⟨conj (f x)/f x,by rw [norm_div,RCLike.norm_conj,hf,div_one],?_⟩
  intro y z he
  rw [hw,hd] at he
  simp only [wedge,dot,B.center_h,B.center,mul_one,mul_zero,map_zero,
    sub_zero,zero_mul,add_zero,one_mul] at he
  apply mul_left_cancel₀ (mul_ne_zero (hp y) (hp x))
  rw [he]
  field_simp [hp x]

/-- No differentiability or gauge choice is required of the representative
of the inverse orbit. The affine coordinate itself is differentiable. -/
theorem motion (Q : Rotor t) (hB : Full B) (a x : X) :
    ∃ (z : ℝ → ℂ) (v : ℂ), z t = 0 ∧ HasDerivAt z v t ∧ ‖v‖ = Q.speed B a x ∧
      ∀ᶠ u in 𝓝 t, B.v x (Q.back hB a u x) = z u * h d x (Q.back hB a u x) := by
  obtain ⟨p,hp,he⟩ := recenter B a x
  refine ⟨fun u ↦ p * Q.ratio B a x u,p * -deriv (Q.cross B a x) t,
    by simp only [Q.zero,mul_zero],(Q.velocity B a x).const_mul _,?_,?_⟩
  · rw [norm_mul,hp,norm_neg,one_mul]
    rfl
  exact (Q.local_back hB a x).mono fun u hu ↦ he _ _ hu

/-- Creation and annihilation in the standard spin basis about x.
For each phase of the first orbital we have a field at that center.
The maps may be real-linear, so either conjugation convention works. -/
structure Frame (P : Apparatus E α β I μ d A n K) (B : Axes μ d R) (x : X) where
  b : ℕ → ℂ →L[ℝ] Op E
  c : ℕ → ℂ →L[ℝ] Op E
  zeroB : b 0 1 = P.up x
  zeroC : c 0 1 = P.down x
  oneB : ∀ p, ‖p‖ = 1 → ∃ j, P.total.center j = x ∧ b 1 p = P.total.f j
  oneC : ∀ p, ‖p‖ = 1 → ∃ j, P.total.center j = x ∧ c 1 p = P.total.f j
  pin : ∀ y z, B.v x y = z * h d x y →
    value (Chart.flux n m) b z * value (Chart.flux n m) c z = P.occupation y

end Laughlin.Transport.Column
