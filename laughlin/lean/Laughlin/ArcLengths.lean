import Laughlin.ArcJet

/-! # Orthogonality and lengths in the horizontal tensor frame -/
noncomputable section
namespace Laughlin.Spin.Arc
open Transport Transport.Orbital Finset Real
open scoped ComplexConjugate Topology
local notation "br" => Transport.Orbital.inner
variable {q k n : ℕ} {u v w : Pair} {x y z : Block q}

variable (hu : br u u = 1) (hv : br u v = 0)
include hu hv

omit hv in
theorem mass (q : ℕ) : read (ground q u) (ground q u) = 1 := by
  rw [ground_read,hu,one_pow]

theorem flat (q : ℕ) : read (ground q u) (tangent u v q) = 0 := by
  induction q with
  | zero => simp [tangent,Transport.Orbital.read]
  | succ q ih => rw [head,tangent,add_right,factor,factor,hu,hv,ih]; ring

theorem first_sq (q : ℕ) : read (tangent u v q) (tangent u v q) = q * br v v := by
  have hv' : br v u = 0 := by rw [flip u v,hv,map_zero]
  induction q with
  | zero => simp [tangent,Transport.Orbital.read]
  | succ q ih =>
    simp only [tangent,add_left,add_right,factor,hu,hv,hv',ih,mass hu,Nat.cast_add,Nat.cast_one]
    ring

theorem radial (q : ℕ) : read (ground q u) (bend u v w q) = q * br u w := by
  induction q with
  | zero => simp [bend,Transport.Orbital.read]
  | succ q ih =>
    rw [head,bend]
    simp only [add_right,factor,hu,hv,ih,mass hu,Nat.cast_add,Nat.cast_one]
    ring

theorem second_sq (q : ℕ) :
    read (bend u v w q) (bend u v w q) =
      q * br w w + (q:ℂ)*(q-1)*(2*br v v^2 + br u w * br w u) := by
  have hv' : br v u = 0 := by rw [flip u v,hv,map_zero]
  induction q with
  | zero => simp [bend,Transport.Orbital.read]
  | succ q ih =>
    have ha : read (tangent u v q) (ground q u) = 0 := by
      rw [hermitian,flat hu hv,map_zero]
    have hb : read (bend u v w q) (ground q u) = q * br w u := by
      rw [hermitian,radial hu hv,flip u w,map_mul,map_natCast]
    rw [bend]
    simp only [add_left,add_right,factor,hu,hv,hv',ih,mass hu,flat hu hv,ha,hb,
      first_sq hu hv,radial hu hv,Nat.cast_add,Nat.cast_one]
    ring

end Laughlin.Spin.Arc
