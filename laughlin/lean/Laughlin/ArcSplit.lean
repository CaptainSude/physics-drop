import Laughlin.SymmetricMetric

/-! # Splitting off one tensor factor in a coherent column -/
noncomputable section
namespace Laughlin.Spin.Arc
open Transport Transport.Orbital Finset Real
open scoped ComplexConjugate Topology
local notation "br" => Transport.Orbital.inner
variable {q k n : ℕ} {u v w : Pair} {x y z : Block q}

def extend (u : Pair) (x : Block q) : Block (q+1) :=
  fun σ ↦ u (σ 0) * x (fun i ↦ σ i.succ)

theorem head (q : ℕ) (u : Pair) : ground (q+1) u = extend u (ground q u) := by
  funext σ
  exact Fin.prod_univ_succ _

theorem factor (u v : Pair) (x y : Block q) :
    read (extend u x) (extend v y) = br u v * read x y := by
  rw [Transport.Orbital.read,← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (q+1) ↦ Bool)),
    Fintype.sum_prod_type,Fintype.sum_bool,← sum_add_distrib,Transport.Orbital.read,mul_sum]
  apply sum_congr rfl
  intro σ _
  simp only [extend,Fin.consEquiv_apply,Fin.cons_zero,Fin.cons_succ,map_mul,
    Transport.Orbital.inner]
  ring

theorem add_left (x y z : Block q) : read (x+y) z = read x z + read y z := by
  simp only [Transport.Orbital.read,Pi.add_apply,map_add,add_mul,sum_add_distrib]

theorem add_right (x y z : Block q) : read x (y+z) = read x y + read x z := by
  simp only [Transport.Orbital.read,Pi.add_apply,mul_add,sum_add_distrib]

def size (u : Pair) := ‖u false‖^2+‖u true‖^2

theorem self (u : Pair) : br u u = (size u:ℂ) := by
  rw [Transport.Orbital.inner,size,Complex.ofReal_add,mul_comm (conj _),Complex.mul_conj,
    mul_comm (conj _),Complex.mul_conj,← Complex.sq_norm,← Complex.sq_norm]

theorem flip (u v : Pair) : br v u = conj (br u v) := by
  simp [Transport.Orbital.inner,mul_comm]

theorem size_nn (u : Pair) : 0 ≤ size u := by unfold size; positivity

end Laughlin.Spin.Arc
