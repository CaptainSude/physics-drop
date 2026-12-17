import Laughlin.CapTurn

/-! # One and two-point probes rotating in a cap -/
noncomputable section
namespace Laughlin.Transport
open MeasureTheory Sphere Real Tracer.Plasma Filter
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {d : X → X → ℝ} {m n : ℕ}
   {E α β I : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
   [FiniteDimensional ℝ E] [Fintype α] [Zero α] [Fintype β] [Zero β]
   {A : Fin m → X} {K : ℝ}
variable {Θ : Type*} [MeasurableSpace Θ] {ν : Measure Θ} {R : Angle ν}
  {B : Axes μ d R} {s : Scale} {r ℓ D : ℝ}
variable [IsProbabilityMeasure μ] {P : Apparatus E α β I μ d A (n+2) K}

omit [IsProbabilityMeasure μ] in
theorem polar_speed (B : Axes μ d R) (a x : X) (t : Θ) (u : ℝ) :
    (axial (R.p t).arg u).speed B a x ≤ 4*d a x := by
  have hd := (B.area.area a).nn x
  rw [axial_speed]
  exact (mul_le_of_le_one_right (by positivity) (height_le _)).trans
    (mul_le_mul_of_nonneg_right ((Complex.abs_arg_le_pi _).trans Real.pi_le_four) hd)

theorem Evaluation.cap_arcs (h : Evaluation P) (C : Covariant P B)
    (M : Marked B (n+2) ℓ r A s) (hD : D ≤ r/ℓ)
    (hg : P.pinned.band (Electronic.threshold K m)) [NeZero m]
    {a x : X} (ha : ∀ i, a = A i ∨ 4*r ≤ d (A i) a) (hx : d a x ≤ r) (t : Θ) :
    Arc (P.lab D).tests s m 1 (rho μ d A (n+1) x) (rho μ d A (n+1) (B.rot a t x)) ∧
    Arc (P.lab D).tests s m 1 (second μ d A n a x) (second μ d A n a (B.rot a t x)) := by
  obtain ⟨f,h₀,h₁,hd,hv⟩ := B.spin_path t (hx.trans_lt (by linarith only [M.radius]))
  have hm (u) := Eventually.of_forall (axial_motion hd hv u) (f := nhds u)
  rw [← h₀,show B.rot a t (f 0) = f 1 by rw [h₀,h₁]]
  constructor
  · apply h.arc (o := fun u ↦ .one (f u)) hg
    intro u _
    obtain ⟨G⟩ := C a u (axial (R.p t).arg u)
    refine ⟨G.one (hm u),Turn.cap_clear _ M hD ha (fun i ↦ polar_speed B a _ t u) ?_⟩
    intro z hz
    change f u = z at hz
    rw [← hz,hd]
    exact hx
  apply h.arc (o := fun u ↦ .pair a (f u)) hg
  intro u _
  obtain ⟨G⟩ := C a u (axial (R.p t).arg u)
  have he := Eventually.of_forall (axial_stationary B a (R.p t).arg u) (f := nhds u)
  refine ⟨G.two (x := fun _ ↦ a) he (hm u),
    Turn.cap_clear _ M hD ha (fun i ↦ polar_speed B a _ t u) ?_⟩
  rintro z (he|he)
  · rw [← he,B.area.self]; exact M.pos.le
  · rw [← he,hd]; exact hx

end Laughlin.Transport
