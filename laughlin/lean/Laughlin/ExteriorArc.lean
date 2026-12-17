import Laughlin.Outward

/-! # Tests on each arc to the common waypoint -/
noncomputable section
namespace Laughlin.Transport
open MeasureTheory Sphere Real Tracer.Plasma Filter Set
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {d : X → X → ℝ} {m n : ℕ}
   {E α β I : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
   [FiniteDimensional ℝ E] [Fintype α] [Zero α] [Fintype β] [Zero β]
   {A : Fin m → X} {K : ℝ}
variable {Θ : Type*} [MeasurableSpace Θ] {ν : Measure Θ} {R : Angle ν}
  {B : Axes μ d R} {s : Scale} {r ℓ D : ℝ}
variable [IsProbabilityMeasure μ] {P : Apparatus E α β I μ d A (n+2) K}

theorem Evaluation.ray_arc (h : Evaluation P) (C : Covariant P B) (H : Full B)
    (M : Marked B (n+2) ℓ r A s) (W : Room (compass m) s ℓ r D)
    (hg : P.pinned.band (Electronic.threshold K m)) {a b : X} {L : ℝ}
    (hL : r ≤ L) (ha : ∀ i, L/2 ≤ d (A i) a) (hb : good B (compass m) A a b) :
    Arc (P.lab D).tests s m (L/ℓ) (rho μ d A (n+1) a) (rho μ d A (n+1) b) := by
  let l := arcsin (d a b)
  let θ := clock ℓ l
  have hl := M.units.pos
  have hp := dir_norm B hb.1
  obtain ⟨f,h₀,h₁,hf⟩ := H.path (θ := θ) hp (clock_zero ..)
    (by change ray B a _ (clock ℓ l 1) b; rw [clock_one hl]; exact hb.travel)
  rw [← h₀,← h₁]
  apply h.arc (o := fun u ↦ .one (f u)) hg
  intro t ht
  have hi := clock_range hl hb.length.1 ht
  obtain ⟨v,hv,hv'⟩ := clock_rate hl hb.length.1 ht
  obtain ⟨G⟩ := C a t (meridian hp hv)
  refine ⟨G.one (z := f) (Eventually.of_forall (meridian_motion hp hv hf)),?_⟩
  intro i
  have hd : 0 < d (A i) a := by linarith only [M.pos,hL,ha i]
  have he := (mul_le_mul_of_nonneg_left (add_le_add_right (ha i) (θ t)) (compass m).pos.le).trans
    (hb.separated hi (hf t) i hd)
  obtain ⟨h₁,h₂,h₃,h₄⟩ := W.bounds hl M.wide hL hi.1 he
  refine Or.inr ⟨_,h₁,h₂,h₃,?_,?_⟩
  · change √(n+2:ℕ)*(meridian hp hv).speed B a (A i) ≤ _
    rw [← M.units.scaled,← mul_pow]
    refine (div_le_div_of_nonneg_right (meridian_speed hp hv B a _) hl.le).trans
      (hv'.trans (pow_le_pow_left₀ ?_ h₄ 2))
    exact add_nonneg zero_le_one (div_nonneg hi.1 hl.le)
  intro z hz
  change f t = z at hz
  rw [← hz,M.units.scaled]

end Laughlin.Transport
