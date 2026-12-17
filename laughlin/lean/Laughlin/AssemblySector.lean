import Laughlin.AssemblyRead

/-! # Selecting the sector evaluation along a normalized parallel line -/
noncomputable section
namespace Laughlin.Transport.Assembly
open MeasureTheory Sphere Chart Real Filter Dynamics
open scoped Topology ComplexConjugate RealInnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {A : Motion E} {V F : Submodule ℝ E}
  {n m : ℕ} {J : Op E} {S : Section V J n m} {x : Config m}
  {t : ℝ} {w : E}
variable {D : Section A.V A.J n m}

/-- Only the forward polynomial and zero conditions are needed.
The reverse direction follows by the uniqueness of the polynomial. -/
structure Line (D : Section A.V A.J n m) (x : Config m) (t : ℝ) (F : Submodule ℝ E) : Prop where
  distinct : Function.Injective x
  start : A.w 0 ∈ A.V
  ground : A.w t ∈ F
  imaginary : A.J (A.w t) ∈ F
  number : ∀ v ∈ A.V, F.starProjection v ∈ A.V
  zeros : ∀ v ∈ A.V, v ∈ F → Ordinary x (read D 1 v)

namespace Line
variable (L : Line D x t F)

theorem mem (L : Line D x t F) : A.w t ∈ A.V := transport L.start t

theorem imem (L : Line D x t F) : A.J (A.w t) ∈ A.V := D.stable ⟨_,L.mem⟩

def scale (L : Line D x t F) : ℂ :=
  (calibration L.mem (A.unit t) L.distinct (L.zeros _ L.mem L.ground)).choose

theorem nz : L.scale ≠ 0 :=
  (calibration L.mem (A.unit t) L.distinct (L.zeros _ L.mem L.ground)).choose_spec.1

theorem state : read D L.scale (A.w t) = wave x :=
  (calibration L.mem (A.unit t) L.distinct (L.zeros _ L.mem L.ground)).choose_spec.2

theorem phase (y) : read D L.scale (A.J (A.w t)) y = Complex.I * wave x y :=
  (complex D L.scale ⟨A.w t,L.mem⟩ y).trans (by rw [L.state])

theorem converse {v : E} (hv : v ∈ A.V) (h : Ordinary x (read D L.scale v)) : v ∈ F := by
  obtain ⟨c,hc,_⟩ := point_line L.distinct h.1 h.2
  have he : v = c.re • A.w t + c.im • A.J (A.w t) := by
    apply faithful D L.nz hv (A.V.add_mem (A.V.smul_mem _ L.mem) (A.V.smul_mem _ L.imem))
    funext y
    rw [map_add,map_smul,map_smul,Pi.add_apply,Pi.smul_apply,Pi.smul_apply,hc,L.state,L.phase,
      Complex.real_smul,Complex.real_smul,← mul_assoc,← add_mul,Complex.re_add_im]
  rw [he]
  exact F.add_mem (F.smul_mem _ L.ground) (F.smul_mem _ L.imaginary)

def sector (L : Line D x t F) : Sector F n m where
  space := A.V
  eval := read D L.scale
  faithful := faithful D L.nz
  a := x
  distinct := L.distinct
  constraints v hv := ⟨fun h ↦ scaled (L.zeros v hv h) _,L.converse hv⟩
  number := L.number
  w := A.w t
  iw := A.J (A.w t)
  mem := L.mem
  imem := L.imem
  eval_w := L.state
  eval_iw := L.phase
  unit := A.unit t
  iunit := (A.iso _).trans (A.unit t)
  ortho := by linarith only [Motion_skew A (A.w t) (A.w t),real_inner_comm (A.w t) (A.J (A.w t))]
  complex_closed _ := L.imaginary

end Line
end Laughlin.Transport.Assembly
