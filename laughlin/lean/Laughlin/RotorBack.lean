import Laughlin.Rotor

/-! # The inverse projective motion for a unitary spinor curve -/
noncomputable section
namespace Laughlin.Sphere.Rotor
open MeasureTheory Complex Filter
open scoped ComplexConjugate Topology
variable {X Θ : Type*} [MeasurableSpace X] [MeasurableSpace Θ]
  {μ : Measure X} {d : X → X → ℝ} {ν : Measure Θ} {R : Angle ν}
  {B : Axes μ d R} {a x y : X} {u t : ℝ} {p z : ℂ} (Q : Rotor t)

def lin (u : ℝ) : (ℂ × ℂ) →ₗ[ℂ] (ℂ × ℂ) where
  toFun v := (Q.first u v.1 v.2,Q.last u v.1 v.2)
  map_add' v w := by
    ext1 <;> simp only [first,last,Prod.fst_add,Prod.snd_add] <;> ring
  map_smul' c v := by
    ext1 <;> simp only [first,last,RingHom.id_apply,Prod.smul_fst,Prod.smul_snd,
      smul_eq_mul] <;> ring

theorem onto (u : ℝ) : Function.Surjective (Q.lin u) := by
  apply LinearMap.injective_iff_surjective.mp
  apply (injective_iff_map_eq_zero _).mpr
  rintro ⟨v,w⟩ he
  have hh := Q.unitary u v w
  change (Q.first u v w,Q.last u v w) = (0,0) at he
  change ‖Q.first u v w‖^2 + ‖Q.last u v w‖^2 = _ at hh
  rw [(Prod.mk.inj he).1,(Prod.mk.inj he).2,norm_zero] at hh
  have hv : ‖v‖ = 0 := by nlinarith only [hh,sq_nonneg ‖w‖]
  have hw : ‖w‖ = 0 := by nlinarith only [hh,sq_nonneg ‖v‖]
  rw [norm_eq_zero.mp hv,norm_eq_zero.mp hw]
  rfl

theorem preimage (hB : Full B) (a : X) (u : ℝ) (x : X) :
    ∃ y, Q.carries B a u y x := by
  obtain ⟨⟨v,w⟩,he⟩ := Q.onto u (h d a x,B.v a x)
  change (Q.first u v w,Q.last u v w) = _ at he
  obtain ⟨h₁,h₂⟩ := Prod.mk.inj he
  have hu : ‖v‖^2 + ‖w‖^2 = 1 := by
    rw [← Q.unitary u v w]
    change ‖Q.first u v w‖^2 + ‖Q.last u v w‖^2 = _
    rw [h₁,h₂,B.unitSpin]
  obtain ⟨y,hy⟩ := hB a v w hu
  exact ⟨y,Q.move hy (represents.atPoint B a x) h₁ h₂⟩

def back (hB : Full B) (a : X) (u : ℝ) (x : X) :=
  if u = t then x else (Q.preimage hB a u x).choose

theorem start (hB : Full B) (a x : X) : Q.back hB a t x = x := if_pos rfl

theorem carries_back (hB : Full B) (a : X) (u : ℝ) (x : X) :
    Q.carries B a u (Q.back hB a u x) x := by
  by_cases hu : u = t
  · subst u
    rw [Q.start,carries,first,last,Q.id₁,Q.id₂,Q.id₃,Q.id₄]
    ring
  rw [back,if_neg hu]
  exact (Q.preimage hB a u x).choose_spec

end Laughlin.Sphere.Rotor
