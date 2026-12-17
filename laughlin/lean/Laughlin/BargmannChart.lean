import Laughlin.BargmannInteraction
import Laughlin.BargmannPin
import Laughlin.BargmannNorm

/-! # The planar Hamiltonian with two moving pins -/
noncomputable section
namespace Laughlin.Bargmann
open Finset Real Rim Droplet Chart Filter
open scoped ComplexConjugate Topology InnerProductSpace
variable {n k j q N : ℕ} {s t : ℝ}
open Split ContinuousLinearMap

def hamiltonian (n : ℕ) (s t : ℝ) : H (n+1) →L[ℂ] H (n+1) :=
  Pair.interaction n + pin n (position s t) + pin n (-position s t)

theorem initial (s : ℝ) : position s 0 = (flatRadius s:ℂ) := by
  simp [position,Braid.circle]

theorem energy (hs : 0 < s) {A B : Sheet (n+1)} (ha : A ∈ (core (n+1)).sheets)
    (hb : B ∈ (core (n+1)).sheets) :
    (inner ℂ (ket A) (hamiltonian n s 0 (ket B))).re = sheetPlane.energy s A B := by
  rw [hamiltonian,initial,← Complex.ofReal_neg,add_apply,add_apply,inner_add_right,
    inner_add_right,Complex.add_re,Complex.add_re,Pair.matrix ha hb,pin_element _ ha hb,
    pin_element _ ha hb,opposite,decay hs]
  change Occupied.Print.bilinear _ _ _ _ _ + Occupied.Print.bilinear _ _ _ _ _ +
    Occupied.Print.bilinear _ _ _ _ _ = Occupied.Print.bilinear _ _ _ _ _
  rw [Occupied.Print.bilinear.add,Occupied.Print.bilinear.add]
  apply Occupied.Print.bilinear.congr
  intro e _ f _
  rw [mul_add,add_assoc]
  rfl

def model (n) (hs : 0 < s) : ChartSpace (core (n+1)) s (H (n+1)) where
  ket := ket
  K := hamiltonian n s 0
  dense := dense_ket _
  metric _ h _ g := mass h g
  energy _ h _ g := energy hs h g

theorem norm_polynomial (x : exterior n) :
    ‖insert n x‖^2 = ∫ z, ‖poly n x.val z‖^2 ∂Tracer.configMeasure plane n := by
  have he : poly n x.val = (page x).eval := by rw [← eval,page_raw]
  rw [square,Scale.diagonal,he]
  exact (plane_parseval (b := id) (s := (page x).rows) (Set.injOn_id _) (page x).coeff).symm

theorem same {x y : exterior n} (h : poly n x.val = poly n y.val) :
    insert n x = insert n y := by
  rw [← sub_eq_zero,← map_sub,← norm_eq_zero]
  have he := norm_polynomial (x-y)
  rw [Submodule.coe_sub,map_sub,h,sub_self] at he
  simp at he
  exact norm_eq_zero.mpr he

end Laughlin.Bargmann
