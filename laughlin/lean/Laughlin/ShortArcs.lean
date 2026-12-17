import Laughlin.ProbeScale

/-! # Short paths with explicit spinor lifts -/
noncomputable section
namespace Laughlin.Sphere
open MeasureTheory Real
variable {X Θ : Type*} [MeasurableSpace X] [MeasurableSpace Θ]
  {μ : Measure X} {d : X → X → ℝ} {ν : Measure Θ} {R : Angle ν}
  {B : Axes μ d R} {r ℓ : ℝ} {n m : ℕ} {A : Fin m → X} {s : Scale}

def moving (B : Axes μ d R) (γ : ℝ → X) (D : ℝ) := ∃ a, Nonempty (Curve B a γ D)

theorem direction_exists (B : Axes μ d R) (a x : X) :
    ∃ p : ℂ, ‖p‖ = 1 ∧ ray B a p (arcsin (d a x)) x := by
  have hd := (B.area.area a).nn x
  have he (p : ℂ) (hp : (d a x:ℂ)*p = B.v a x) : ray B a p (arcsin (d a x)) x := by
    rw [ray,sin_arcsin (by linarith only [hd]) (B.area.unit a x),hp,cos_arcsin]
    exact represents.atPoint B _ _
  rcases hd.eq_or_lt with h|h
  · have hz := norm_eq_zero.mp ((B.norm a x).trans h.symm)
    exact ⟨1,norm_one,he 1 (by rw [hz,← h,Complex.ofReal_zero,zero_mul])⟩
  exact ⟨_,dir_norm B h,he _ (dir_cancel B h)⟩

theorem Full.shortest (H : Full B) (x y : X) :
    ∃ γ v, moving B γ v ∧ γ 0 = x ∧ γ 1 = y ∧ v ≤ 10*d x y := by
  obtain ⟨p,hp,he⟩ := direction_exists B x y
  let L := arcsin (d x y)
  have hd := (B.area.area x).nn y
  have hl := Real.arcsin_nonneg.mpr hd
  have hv (t) : HasDerivAt (fun u : ℝ ↦ L*u) L t := by
    simpa only [mul_one] using (hasDerivAt_id' t).const_mul L
  obtain ⟨γ,h₀,h₁,hg⟩ := H.path (a := x) (b := y) (θ := fun t ↦ L*t) hp (mul_zero _)
    (by dsimp only; rw [mul_one]; exact he)
  refine ⟨γ,2*L,⟨x,⟨meridianCurve (v := fun _ ↦ L) hp hg hv
    (fun _ ↦ (abs_of_nonneg hl).le)⟩⟩,h₀,h₁,?_⟩
  have hh := (mul_le_mul_of_nonneg_right
    (show 1/2 ≤ 2/π by rw [le_div_iff₀ Real.pi_pos]; linarith only [pi_le_four]) hl).trans
      (Real.mul_le_sin hl (arcsin_le_pi_div_two _))
  rw [sin_arcsin (by linarith only [hd]) (B.area.unit x y)] at hh
  unfold L; linarith only [hd,hh]

theorem phase_path (w t : ℝ) : HasDerivAt (fun u ↦ phase (w*u))
    (phase (w*t) * ((w:ℂ)*Complex.I)) t := by
  simpa only [phase,mul_one] using
    ((((hasDerivAt_id' t).const_mul w).ofReal_comp.mul_const Complex.I).cexp)

theorem latitude_path (B : Axes μ d R) {x y c : X} (hr : 0 < r) (hu : r < 1)
    (hx : d c x = r) (hy : d c y = r) :
    ∃ γ v, moving B γ v ∧ γ 0 = x ∧ γ 1 = y ∧ v ≤ 10*r ∧ ∀ t, d (γ t) c = r := by
  let p := B.v c y / B.v c x
  have hp : ‖p‖ = 1 := by rw [show p = _ from rfl,norm_div,B.norm,B.norm,hx,hy,div_self hr.ne']
  let w := p.arg
  let z (t) := phase (w*t)*B.v c x
  have hn (t) : ‖z t‖ = r := by rw [show z t = _ from rfl,norm_mul,phase_norm,one_mul,B.norm,hx]
  have ex (t : ℝ) : ∃ b, (t = 0 → b = x) ∧ (t = 1 → b = y) ∧
      d c b = r ∧ B.v c b = z t := by
    by_cases h₀ : t = 0
    · exact ⟨x,by simp [h₀,hx,z]⟩
    by_cases h₁ : t = 1
    · have he : B.v c x ≠ 0 := norm_pos_iff.mp (by rwa [B.norm,hx])
      refine ⟨y,fun h ↦ (h₀ h).elim,fun _ ↦ rfl,hy,?_⟩
      unfold z; rw [h₁,mul_one,show w = p.arg from rfl,phase_arg hp]
      exact (div_mul_cancel₀ _ he).symm
    have h : ‖z t / (r:ℂ)‖ = 1 := by
      rw [norm_div,hn,Complex.norm_real,norm_of_nonneg hr.le,div_self hr.ne']
    exact ⟨_,fun h ↦ (h₀ h).elim,fun h ↦ (h₁ h).elim,B.level c _ hr hu _ h,
      (B.param c _ hr hu _ h).trans (mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hr.ne'))⟩
  choose γ h₀ h₁ hd hv using ex
  refine ⟨γ,4*r,⟨c,⟨?_⟩⟩,h₀ 0 rfl,h₁ 1 rfl,by linarith only [hr],
    fun t ↦ (B.area.symm _ _).trans (hd _)⟩
  refine ⟨fun _ ↦ height r,z,fun _ ↦ 0,
    fun t ↦ phase (w*t) * ((w:ℂ)*Complex.I)*B.v c x,?_,
    fun t ↦ hasDerivAt_const _ _,fun t ↦ (phase_path _ _).mul_const _,?_⟩
  · intro t
    rw [← hv t,← hd t]
    exact represents.atPoint _ _ _
  intro t
  rw [norm_zero,zero_add,norm_mul,norm_mul,norm_mul,phase_norm,Complex.norm_I,
    one_mul,mul_one,Complex.norm_real,Real.norm_eq_abs,B.norm,hx]
  exact mul_le_mul_of_nonneg_right ((Complex.abs_arg_le_pi p).trans Real.pi_le_four) hr.le

end Laughlin.Sphere
