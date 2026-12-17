import Laughlin.ExteriorArc

/-! # A physical configuration and the choice of reference density -/
noncomputable section
namespace Laughlin.Sphere
open MeasureTheory Set Tracer
variable {X Θ : Type*} [MeasurableSpace X] [MeasurableSpace Θ]
  {μ : Measure X} {d : X → X → ℝ} {ν : Measure Θ} {R : Angle ν}
  {B : Axes μ d R} {r ℓ : ℝ} {n m : ℕ} {A : Fin m → X} {s : Scale}

theorem Room.short {D : ℝ} {C : Compass m} (H : Room C s ℓ r D) : D ≤ r/ℓ := by
  have hr : 0 < r/ℓ := pos_of_mul_pos_right ((zero_lt_one.trans_le H.onset).trans_le H.scale)
    (by have := C.pos; positivity)
  exact H.scale.trans (mul_le_of_le_one_left hr.le (by linarith only [C.small]))

theorem reference [NeZero m] (G : SphereArea μ d) (A : Fin m → X) :
    ∃ y, ∀ x i, closest d A x / 2 ≤ d (A i) y := by
  let F := Set.range (closest d A)
  have hn : F.Nonempty := ⟨_,A 0,rfl⟩
  have hb : BddAbove F := ⟨1,by
    rintro _ ⟨x,rfl⟩
    exact (closest_le 0 x).trans (G.unit _ _)⟩
  have hl (x : X) : closest d A x ≤ sSup F := le_csSup hb ⟨x,rfl⟩
  by_cases h : 0 < sSup F
  · obtain ⟨_,⟨y,rfl⟩,hy⟩ := exists_lt_of_lt_csSup hn (half_lt_self h)
    exact ⟨y,fun x i ↦ (show closest d A x / 2 ≤ closest d A y by
      linarith only [hl x,hy]).trans (closest_le _ _)⟩
  exact ⟨A 0,fun x i ↦ (show closest d A x/2 ≤ 0 by
    linarith only [hl x,le_of_not_gt h]).trans ((G.area (A i)).nn _)⟩

end Laughlin.Sphere

namespace Laughlin.Transport
open MeasureTheory Sphere Tracer Tracer.Plasma
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {d : X → X → ℝ} {m n : ℕ}
   {E α β I : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
   [FiniteDimensional ℝ E] [Fintype α] [Zero α] [Fintype β] [Zero β]
   {A : Fin m → X} {K : ℝ}
variable {Θ : Type*} [MeasurableSpace Θ] {ν : Measure Θ} {R : Angle ν}
  {B : Axes μ d R} {s : Scale} {r ℓ D : ℝ}

structure Setup (P : Apparatus E α β I μ d A (n+2) K) (B : Axes μ d R) (ℓ r D : ℝ)
    (s : Scale) where
  marked : Marked B (n+2) ℓ r A s
  room : Room (compass m) s ℓ r D
  full : Full B
  covariant : Covariant P B
  evaluate : Evaluation P
  locality : (P.lab D).Locality s

namespace Setup
variable {P : Apparatus E α β I μ d A (n+2) K} (F : Setup P B ℓ r D s)
  [NeZero m] [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

def gas : Gas F.marked.surface (P.lab D).tests where
  ρ := rho μ d A (n+1)
  pair := second μ d A n
  meas := rho_meas B.area A _
  meas₂ := second_meas B.area A _
  pauli x := (F.evaluate.pauli x x).1
  pauli₂ x y := (F.evaluate.pauli x y).2
  total := (marginal_rho B.area A (n+1)).total B.area
  ref := Classical.choose (reference B.area A)
  outward x hx := by
    let y := Classical.choose (reference B.area A)
    have hy := Classical.choose_spec (reference B.area A)
    have he := F.marked.exterior_iff.mp hx
    have hr : r ≤ closest d A x := by
      obtain ⟨i,hi⟩ := at_closest d A x
      rw [hi]; exact (he i).le
    have hl := (one_le_div F.marked.units.pos).mpr (F.marked.wide.trans hr)
    obtain ⟨b,hx',hy'⟩ := waypoint B (compass m) A x y
    have ht (i) : closest d A x / 2 ≤ d (A i) x :=
      (half_le_self (F.marked.pos.le.trans hr)).trans (closest_le i x)
    have hd : F.marked.surface.r x = closest d A x / ℓ := max_eq_right hl
    rw [hd]
    exact ⟨_,F.evaluate.ray_arc F.covariant F.full F.marked F.room F.locality.gap hr ht hx',
      F.evaluate.ray_arc F.covariant F.full F.marked F.room F.locality.gap hr (hy x) hy'⟩
  around i t x hx := by
    have h (j) : A i = A j ∨ 4*r ≤ d (A j) (A i) := by
      by_cases he : i = j
      · exact Or.inl (congrArg A he)
      exact Or.inr (F.marked.external i j he).le
    exact (F.evaluate.cap_arcs F.covariant F.marked F.room.short F.locality.gap h hx t).1

end Setup
end Laughlin.Transport
