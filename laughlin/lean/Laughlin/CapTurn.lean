import Laughlin.Axial

/-! # Local rotations of caps, including a fixed pin on the axis -/
noncomputable section
namespace Laughlin.Sphere
open MeasureTheory Complex Filter
open scoped Topology
variable {X Θ : Type*} [MeasurableSpace X] [MeasurableSpace Θ]
  {μ : Measure X} {d : X → X → ℝ} {ν : Measure Θ} {R : Angle ν}
  {B : Axes μ d R} {r ℓ : ℝ} {n m : ℕ} {A : Fin m → X} {s : Scale}

theorem Axes.spin_path (B : Axes μ d R) (t : Θ) {a x : X} (hx : d a x < 1) :
    ∃ f : ℝ → X, f 0 = x ∧ f 1 = B.rot a t x ∧ (∀ u, d a (f u) = d a x) ∧
    (∀ u, B.v a (f u) = Sphere.phase ((R.p t).arg*u)*B.v a x) := by
  have he (u : ℝ) : ∃ y, (u = 0 → y = x) ∧ (u = 1 → y = B.rot a t x) ∧
      d a y = d a x ∧ B.v a y = Sphere.phase ((R.p t).arg*u)*B.v a x := by
    by_cases hz : u = 0
    · exact ⟨x,by simp [hz]⟩
    by_cases ho : u = 1
    · exact ⟨B.rot a t x,by simp [ho,B.dist,B.phase _ _ _ hx,phase_arg (R.unit t)]⟩
    obtain ⟨e,_,hp⟩ := R.spin (Sphere.phase ((R.p t).arg*u) / R.p t)
      (by rw [norm_div,phase_norm,R.unit,div_one])
    exact ⟨B.rot a (e t) x,by simp [hz,ho,B.dist,B.phase _ _ _ hx,hp,
      div_mul_cancel₀ _ (R.ne t)]⟩
  choose f h₀ h₁ hd hv using he
  exact ⟨f,h₀ 0 rfl,h₁ 1 rfl,hd,hv⟩

end Laughlin.Sphere

namespace Laughlin.Transport
open MeasureTheory Sphere Filter Real
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {d : X → X → ℝ} {m n : ℕ}
   {E α β I : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
   [FiniteDimensional ℝ E] [Fintype α] [Zero α] [Fintype β] [Zero β]
   {A : Fin m → X} {K : ℝ}
variable {Θ : Type*} [MeasurableSpace Θ] {ν : Measure Θ} {R : Angle ν}
  {B : Axes μ d R} {s : Scale} {r ℓ D : ℝ}
variable {P : Apparatus E α β I μ d A n K} {t : ℝ} {o : ℝ → Spot X} (T : Turn P o t)

theorem Turn.cap_clear (M : Marked B n ℓ r A s) (hD : D ≤ r/ℓ) {a : X}
    (h : ∀ i, a = A i ∨ 4*r ≤ d (A i) a)
    (hv : ∀ i, T.v i ≤ 4*d a (A i))
    (ho : ∀ z, (o t).site z → d a z ≤ r) :
    T.clear s D 1 := by
  have hl := M.units.pos
  have hn := Real.sqrt_nonneg (n:ℝ)
  have hr : 1 ≤ r/ℓ := (one_le_div hl).mpr M.wide
  intro i
  have hu := hv i
  rcases h i with h|h
  · rw [h,B.area.self,mul_zero] at hu
    exact Or.inl (le_antisymm hu (T.lift i).speed)
  rw [B.area.symm] at hu
  let l := √n*(d (A i) a-r)
  have hb : 3*(r/ℓ) ≤ l := by
    rw [M.units.scaled,mul_left_comm]
    exact mul_le_mul_of_nonneg_left (by linarith only [h]) hn
  have hl' : 1 ≤ l := by linarith only [hr,hb]
  have ha := one_le_mul_of_one_le_of_one_le s.one hl'
  refine Or.inr ⟨l,hl',hD.trans (by linarith only [hr,hb]),ha,?_,?_⟩
  · have he : √n*T.v i ≤ 6*l := by
      unfold l
      rw [mul_left_comm (6:ℝ)]
      exact mul_le_mul_of_nonneg_left (by linarith only [h,hu,M.pos]) hn
    have hl₀ := zero_le_one.trans hl'
    rw [← mul_pow]
    exact he.trans ((mul_le_mul_of_nonneg_right (by linarith only [s.large] : 6 ≤ s.B)
      hl₀).trans (le_self_pow₀ ha (by decide)))
  intro z hz
  apply mul_le_mul_of_nonneg_left _ hn
  linarith only [B.area.triangle (A i) z a,B.area.symm a z,ho z hz]

end Laughlin.Transport
