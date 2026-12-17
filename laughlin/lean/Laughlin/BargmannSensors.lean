import Laughlin.BargmannRemoval
import Laughlin.BargmannOrbital

/-! # The entire family of coherent pins on each alternating Hilbert space -/
noncomputable section
namespace Laughlin.Bargmann
open Finset Real Rim Droplet Chart Filter
open scoped ComplexConjugate Topology InnerProductSpace
variable {n k j q N : ℕ} {s t : ℝ}

theorem remove_add (n : ℕ) (p r : L2 ℕ) :
    remove n (p+r) = remove n p + remove n r := by
  apply ext
  intro x
  rw [ContinuousLinearMap.add_apply,remove_insert,remove_insert,remove_insert]
  simp only [finite,LinearMap.domRestrict_apply,Finsupp.linearCombination_apply,Finsupp.sum,
    row,Occupied.Print.gain,lp.coeFn_add,Pi.add_apply,add_mul,add_smul,smul_add,
    sum_add_distrib]

theorem remove_scale (n : ℕ) (z : ℂ) (p : L2 ℕ) :
    remove n (z • p) = z • remove n p := by
  apply ext
  intro x
  rw [ContinuousLinearMap.smul_apply,remove_insert,remove_insert]
  simp only [finite,LinearMap.domRestrict_apply,Finsupp.linearCombination_apply,Finsupp.sum,
    row,Occupied.Print.gain,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul,smul_sum]
  refine sum_congr rfl fun e _ ↦ ?_
  simp only [smul_smul]
  congr 1
  ring

def sensors (n : ℕ) : Sensors (H (n+1)) where
  V := L2 ℕ
  Z := L2 (Rim.Index n)
  c := {
    toFun := remove n
    map_add' := remove_add n
    map_smul' := remove_scale n
  }
  contraction := contraction
  orbital := orbital
  unit := orbital_norm
  Gaussian := gaussian

def probe (n) (z : ℂ) := remove n (orbital z)

theorem action {A : Sheet (n+1)} (h : A ∈ (core (n+1)).sheets) (z : ℂ) :
    probe n z (ket A) = Finsupp.linearCombination ℂ (row (orbital z)) (raw A) :=
  remove_ket (orbital z) h

theorem coefficient (z : ℂ) (e : Rim.Index (n+1)) :
    Occupied.Print.gain flat (orbital z) e =
      (weight z : ℂ) * z^(e 0) * (√((n:ℝ)+1):ℂ) := by
  change component z (e 0) * _ = _
  have hh : (√(flat (e 0)):ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr
    (sqrt_pos.mpr (flat_positive _)).ne'
  rw [component,sqrt_mul (by positivity : 0 ≤ (n:ℝ)+1),Complex.ofReal_mul]
  field_simp

end Laughlin.Bargmann
