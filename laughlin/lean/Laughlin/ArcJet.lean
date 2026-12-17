import Laughlin.ArcSplit

/-! # The first and second tensor variations -/
noncomputable section
namespace Laughlin.Spin.Arc
open Transport Transport.Orbital Finset Real
open scoped ComplexConjugate Topology
local notation "br" => Transport.Orbital.inner
variable {q k n : ℕ} {u v w : Pair} {x y z : Block q}

def tangent (u v : Pair) : (q : ℕ) → Block q
  | 0 => 0
  | q+1 => extend v (ground q u) + extend u (tangent u v q)

def bend (u v w : Pair) : (q : ℕ) → Block q
  | 0 => 0
  | q+1 => (extend w (ground q u) + extend v (tangent u v q)) +
           (extend v (tangent u v q) + extend u (bend u v w q))

variable {f g : ℝ → Pair} {p : ℝ → Block q} {t : ℝ}

theorem product_rule (hf : HasDerivAt f v t) (hp : HasDerivAt p y t) :
    HasDerivAt (fun s ↦ extend (f s) (p s)) (extend v (p t)+extend (f t) y) t := by
  apply hasDerivAt_pi.mpr
  intro σ
  exact (hasDerivAt_pi.mp hf (σ 0)).mul (hasDerivAt_pi.mp hp (fun i ↦ σ i.succ))

theorem velocity (hf : HasDerivAt f v t) (q : ℕ) :
    HasDerivAt (fun s ↦ ground q (f s)) (tangent (f t) v q) t := by
  induction q with
  | zero =>
    have he : (fun s ↦ ground 0 (f s)) = fun _ ↦ (1:Block 0) := by
      ext σ; simp [ground,word]
    rw [he,tangent]
    exact hasDerivAt_const _ _
  | succ q ih =>
    simp_rw [head]
    exact product_rule hf ih

theorem acceleration (hf : HasDerivAt f (g t) t) (hg : HasDerivAt g w t) (q : ℕ) :
    HasDerivAt (fun s ↦ tangent (f s) (g s) q) (bend (f t) (g t) w q) t := by
  induction q with
  | zero => exact hasDerivAt_const _ _
  | succ q ih =>
    exact (product_rule hg (velocity hf q)).fun_add (product_rule hf ih)

end Laughlin.Spin.Arc
