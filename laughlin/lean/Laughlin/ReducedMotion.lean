import Laughlin.ReducedPath
import Laughlin.DriveSolution

/-! # The motion data used in the adiabatic proof, constructed from the path -/
noncomputable section
namespace Laughlin.Transport.Reduced
open scoped RealInnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {V : Submodule ℝ E} {H : Op E} {u v w x y : E}
  {D : ℝ → Op E} {f g : ℝ → E} {t : ℝ}
variable {J : Op E}
open Dynamics
namespace Path

def motion (P : Path V J D f) : Motion E where
  V := V
  J := J
  iso := P.iso
  square := P.square
  H := D
  dH := deriv D
  ddH := deriv (deriv D)
  comm := P.comm
  skew := P.skew
  w := f
  dw := deriv f
  ddw := deriv (deriv f)
  h := vector V J D f
  dh := deriv (vector V J D f)
  d₁ t := (P.once t).hasDerivAt
  d₂ t := (P.twice t).hasDerivAt
  d₃ t := (P.first t).hasDerivAt
  d₄ t := (P.second t).hasDerivAt
  d₅ t := (P.diff t).hasDerivAt
  ground t := (P.plane t).zero
  reduced t := (P.solution t).2.2.2
  unit t := (P.plane t).norm
  parallel := P.real
  parallelI := P.imag
  perp t := (P.solution t).2.1
  perpI t := (P.solution t).2.2.1
  mem t := ⟨P.velocity t,mem_deriv P.velocity (P.second t),(P.solution t).1,
    mem_deriv (fun s ↦ (P.solution s).1) (P.diff t)⟩

end Path
end Laughlin.Transport.Reduced
