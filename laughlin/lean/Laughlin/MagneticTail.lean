import Laughlin.TriplePin
import Laughlin.ChargeOvershoot

/-!
# Uniform exponential recovery of the background density

The parameter u is measured in units of particle number. The exponent
is proportional to its square root, hence to magnetic distance.
-/
noncomputable section
namespace Laughlin.Guest
open MeasureTheory Real Filter Sphere Tracer Tracer.Plasma Tracer.Six
open scoped Topology ENNReal

variable {X : Type*} {Θ : Type} [MeasurableSpace X] [MeasurableSpace Θ]
  {μ : Measure X} {d : X → X → ℝ} {ν : Measure Θ} {R : Angle ν}
  {B : Axes μ d R} {x y a : X} {n N m : ℕ} {q k t : ℝ}
open Set
variable [IsProbabilityMeasure ν] {s u : ℝ}
variable [IsProbabilityMeasure μ]
open Transport

def MagneticTail (q : ℝ) (f : ℕ → ℝ → ℝ) :=
    ∃ c C U : ℝ, 0 < c ∧ 0 < C ∧ 1 ≤ U ∧
    ∀ᶠ n in atTop, ∀ u ∈ Icc U (↑(n+1:ℕ):ℝ),
      |f n u-background 3 q (n+1)| ≤ C*exp (-c*√u)

omit [IsProbabilityMeasure μ] in
theorem magnetic_distance (B : Axes μ d R) (a : X) (n : ℕ)
    (hu : u ∈ Icc (0:ℝ) ↑(n+1:ℕ)) :
    √(n+1:ℕ) * d a (along B a (u/↑(n+1:ℕ))) = √u := by
  have hp : 0 < (↑(n+1:ℕ):ℝ) := by positivity
  rw [level B a,clip_eq (normalized n hu),← sqrt_mul hp.le,
    mul_div_cancel₀ _ hp.ne']

theorem three_tail (S : Systems B 0) (a : X) : MagneticTail 3 (profile B 3 3 a) := by
  obtain ⟨c,C,U,hc,hC,hU,h⟩ := S.pairs
  refine ⟨c,2*C,U^2,hc,by positivity,one_le_pow₀ hU,?_⟩
  filter_upwards [h] with n hn
  intro u hu
  have hu' : u ∈ Icc (0:ℝ) ↑(n+1:ℕ) := ⟨(sq_nonneg _).trans hu.1,hu.2⟩
  let x := along B a (u/↑(n+1:ℕ))
  let A : Fin 0 → X := fun _ ↦ a
  have hd : √u ≤ √(n+2:ℕ)*d x a := by
    rw [B.area.symm,← magnetic_distance B a n hu']
    exact mul_le_mul_of_nonneg_right (sqrt_le_sqrt (by gcongr; omega))
      ((B.area.area a).nn _)
  have hs : U ≤ √u := (le_sqrt (zero_le_one.trans hU) hu'.1).mpr hu.1
  have he := hn _ hs A (fun i ↦ Fin.elim0 i) a x hd
  rw [homogeneous B,homogeneous B,one_mul] at he
  have ht : background 3 3 (n+1) = (↑(n+2:ℕ):ℝ)/↑(n+1:ℕ) := by
    unfold background
    field_simp
    push_cast
    ring
  have hm : (↑(n+2:ℕ):ℝ)/↑(n+1:ℕ) ≤ 2 := by
    rw [div_le_iff₀ (by positivity)]
    push_cast
    linarith only [Nat.cast_nonneg (α := ℝ) n]
  rw [profile,radial,triple B A,ht,← mul_sub_one,abs_mul,abs_of_pos (by positivity),mul_assoc]
  exact mul_le_mul hm he (abs_nonneg _) (by norm_num)

theorem one_tail (S : Systems B 1) (a : X) : MagneticTail 1 (profile B 3 1 a) := by
  obtain ⟨F⟩ := S.uniform_screening
  refine ⟨F.c,F.C,F.U^2,F.rate,F.cost,one_le_pow₀ F.onset,?_⟩
  filter_upwards [(tendsto_add_atTop_nat 1).eventually F.observed] with n hn
  intro u hu
  have hu' : u ∈ Icc (0:ℝ) ↑(n+1:ℕ) := ⟨(sq_nonneg _).trans hu.1,hu.2⟩
  let x := along B a (u/↑(n+1:ℕ))
  let A := fun _ : Fin 1 ↦ a
  have hd : √(n+1:ℕ)*d a x = √u := magnetic_distance B a n hu'
  have hs : F.U ≤ √u := (le_sqrt (zero_le_one.trans F.onset) hu'.1).mpr hu.1
  have ht : F.U ≤ √(n+1:ℕ)*d a x := hd.symm ▸ hs
  have hx : 0 < d a x := pos_of_mul_pos_right
    ((zero_lt_one.trans_le F.onset).trans_le ht) (sqrt_nonneg _)
  have hb : F.β*d a x < d a x :=
    mul_lt_of_lt_one_left hx (by linarith only [F.small])
  have he := (hn _ ht (B.area.unit a x) A
    (fun i j hij ↦ (hij (Subsingleton.elim i j)).elim)).bulk x (fun _ ↦ hb)
  rw [hd] at he
  have hr := physical μ d a n 1
  rw [Nat.cast_one] at hr
  rw [profile,radial,hr]
  simpa only [electron,Transport.level,Nat.cast_one,background,Nat.add_sub_cancel] using he

end Laughlin.Guest
