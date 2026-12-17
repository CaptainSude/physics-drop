import Laughlin.TracerChart

/-! # Extension across a null set by iterated one-variable interpolation -/
noncomputable section
namespace Laughlin.Occupied.Mobile
open Chart Finset Function Polynomial
variable {n m : ℕ} {p : Config m} {x y : Config n}
  {U : Config m → Config n → ℂ}
open MeasureTheory Tracer Filter Sphere
variable {S Θ : Type} [MeasurableSpace S] [MeasurableSpace Θ]
  {μ : Measure S} {ν : Measure Θ} {d : S → S → ℝ} {R : Angle ν}
  {B : Axes μ d R} [IsProbabilityMeasure μ]
  (D : Regular B) (o : S)
variable {f g : Config m → ℂ}

theorem degree.product (hf : degree n f) (hg : degree n g) :
    degree (n+n) (fun p ↦ f p * g p) := by
  intro p i
  obtain ⟨P,hP,he⟩ := hf p i
  obtain ⟨Q,hQ,hr⟩ := hg p i
  exact ⟨P*Q,natDegree_mul_le.trans (add_le_add hP hQ),fun t ↦ by simp only [he,hr,eval_mul]⟩

theorem degree.fixed {F : Config (m+1) → ℂ} (h : degree n F) (b : ℂ) :
    degree n (fun y ↦ F (Fin.cons b y)) := by
  intro y i
  obtain ⟨P,hp,he⟩ := h (Fin.cons b y) i.succ
  exact ⟨P,hp,fun t ↦ by simp only [Fin.cons_update,he]⟩

theorem join_coord (x : S) (y : Fin m → S) :
    coords D o (Fin.cons x y) = Fin.cons (loc D o x) (coords D o y) := by
  funext i
  cases i using Fin.cases <;> simp [coords]

theorem everywhere (hf : degree n f) (hg : degree n g)
    (h : ∀ᵐ a ∂configMeasure μ m, f (coords D o a) = g (coords D o a)) : f = g := by
  induction m with
  | zero =>
    obtain ⟨a,ha⟩ := h.exists
    exact funext fun p ↦ by rwa [Subsingleton.elim p (coords D o a)]
  | succ m ih =>
    have hc := cons_ae h
    simp_rw [join_coord] at hc
    have he : ∀ᵐ x ∂μ, ∀ q : Config m,
        f (Fin.cons (loc D o x) q) = g (Fin.cons (loc D o x) q) := by
      filter_upwards [hc] with x hx
      exact congrFun (ih (hf.fixed (loc D o x)) (hg.fixed (loc D o x)) hx)
    funext p
    obtain ⟨P,_,hP⟩ := hf (Fin.cons (p 0) (Fin.tail p)) 0
    obtain ⟨Q,_,hQ⟩ := hg (Fin.cons (p 0) (Fin.tail p)) 0
    simp_rw [Fin.update_cons_zero] at hP hQ
    have hh : P = Q := by
      apply each D o
      filter_upwards [he] with x hx
      rw [← hP,← hQ,hx]
    simpa only [Fin.cons_self_tail] using ((hP (p 0)).trans
      ((congrArg (Polynomial.eval (p 0)) hh).trans (hQ (p 0)).symm))

theorem global_scalar (hu : Lowest U)
    (h : ∀ᵐ a ∂configMeasure μ m, ∃ c : ℂ, ∀ x, U (coords D o a) x = c * wave (coords D o a) x) :
    ∃! c : ℂ, ∀ p y, U p y = c * wave p y := by
  apply proportional hu
  intro p x y
  refine congrFun (everywhere D o ((hu x).product (wave_lowest y))
    ((hu y).product (wave_lowest x)) ?_) p
  filter_upwards [h] with a ha
  obtain ⟨c,hc⟩ := ha
  rw [hc,hc,mul_right_comm]

end Laughlin.Occupied.Mobile
