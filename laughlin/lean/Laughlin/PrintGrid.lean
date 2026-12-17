import Laughlin.PrintWedge

/-! # Recovering alternating polynomials from first-coordinate samples -/
noncomputable section
namespace Laughlin.Occupied.Print
open Finset Real Chart
open scoped ComplexConjugate InnerProductSpace
variable {n q k b i j : ℕ} {x y : Space (q+1)} {s t : ℝ}
  {ι κ : Type} {u : Finset ι} {v : Finset κ}
  {e : ι → Rim.Index (n+1)} {f : κ → Rim.Index (n+1)} {a : ι → ℂ} {c : κ → ℂ}
open Polynomial Transport.Orbital.Interpolation
variable {g : Config (n+1) → ℂ}

def restrict (g : Config (n+1) → ℂ) (t : ℂ) (z : Config n) := g (Fin.cons t z)

theorem slice_identity (hg : ∀ z, g z = ∑ i ∈ u, a i * power q (e i) z)
    (z : Config n) (t : ℂ) :
    restrict g t z = (slice q u e a z).eval t := by
  rw [restrict,hg,slice,eval_finset_sum]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [first,eval_mul,eval_C,eval_pow,eval_X,tails]
  ring

theorem samples (h : Alternating g) (hc : Fits q u e)
    (hg : ∀ z, g z = ∑ i ∈ u, a i * power q (e i) z) (y : Config (n+1)) (i : Fin (n+1)) :
    (∑ j : Fin (q+1), (-1:ℂ)^i.val * (basis q j).eval (y i) *
      restrict g (node q j) (i.removeNth y)) = g y := by
  have hd : (slice q u e a (i.removeNth y)).natDegree ≤ q := by
    apply natDegree_sum_le_of_forall_le
    intro j hj
    exact (natDegree_C_mul_le _ _).trans (by rw [natDegree_X_pow]; exact hc j hj 0)
  refine Eq.trans ?_ (h.move y i)
  change _ = _ * restrict g (y i) (i.removeNth y)
  rw [slice_identity hg,interpolate hd,eval_finset_sum,mul_sum]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [eval_mul,eval_C,slice_identity hg]
  ring

theorem reconstruct (h : Alternating g) (hc : Fits q u e)
    (hg : ∀ z, g z = ∑ i ∈ u, a i * power q (e i) z) :
    (∑ j : Fin (q+1), insertElectron (restrict g (node q j))
      (fun t ↦ (basis q j).eval t)) = (↑(n+1:ℕ):ℂ) • g := by
  funext y
  simp only [insertElectron,Finset.sum_apply,LinearMap.coe_mk,AddHom.coe_mk,Pi.smul_apply,smul_eq_mul]
  rw [sum_comm]
  simp_rw [samples h hc hg y]
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]

end Laughlin.Occupied.Print
