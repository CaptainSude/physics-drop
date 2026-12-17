import Laughlin.BargmannSign
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.InnerProductSpace.Completion

/-! # Alternating finite tensors and their coefficient norm -/
noncomputable section
namespace Laughlin.Bargmann
open Finset Real Rim Droplet Chart Filter
open scoped ComplexConjugate Topology InnerProductSpace
variable {n k j q N : ℕ} {s t : ℝ}
open Occupied.Print

abbrev L2 (α : Type) := lp (fun _ : α ↦ ℂ) 2
abbrev Raw (n : ℕ) := Rim.Index n →₀ ℂ

def basis {α : Type} [DecidableEq α] (i : α) : L2 α := lp.single 2 i 1

theorem basis_inner {α : Type} [DecidableEq α] (i j : α) :
    inner ℂ (basis i) (basis j) = if i = j then 1 else 0 := by
  rw [basis,basis,lp.inner_single_left,RCLike.inner_apply]
  by_cases h : i = j
  · subst i; simp
  simp [h]

theorem volume_pos (e : Rim.Index n) : 0 < Rim.volume flat e :=
  prod_pos fun _ _ ↦ flat_positive _

def atom (e : Rim.Index n) := (√(Rim.volume flat e):ℂ) • basis e

theorem atom_inner (e f : Rim.Index n) :
    inner ℂ (atom e) (atom f) = (Droplet.metric flat e f:ℂ) := by
  rw [atom,atom,inner_smul_left,inner_smul_right,basis_inner,Droplet.metric]
  split
  · subst f
    rw [mul_one,Complex.conj_ofReal,← sq,← Complex.ofReal_pow,
      sq_sqrt (volume_pos e).le]
  simp

def poly (n) : Raw n →ₗ[ℂ] (Config n → ℂ) := Finsupp.linearCombination ℂ Rim.power
def embed (n) : Raw n →ₗ[ℂ] L2 (Rim.Index n) := Finsupp.linearCombination ℂ atom

def exterior (n) : Submodule ℂ (Raw n) where
  carrier := {f | Alternating (poly n f)}
  zero_mem' := by intro z i j _; simp
  add_mem' := by
    intro x y hx hy z i j hij
    simp only [map_add,Pi.add_apply,hx z i j hij,hy z i j hij,neg_add]
  smul_mem' := by
    intro c x hx z i j hij
    simp only [map_smul,Pi.smul_apply,hx z i j hij,smul_neg]

def raw (A : Sheet n) : Raw n := ∑ e ∈ A.rows, Finsupp.single e (A.coeff e)

theorem display {F : Type} [AddCommMonoid F] [Module ℂ F] (v : Rim.Index n → F)
    (A : Sheet n) : Finsupp.linearCombination ℂ v (raw A) = ∑ e ∈ A.rows, A.coeff e • v e := by
  simp only [raw,map_sum,Finsupp.linearCombination_single]

theorem eval (A : Sheet n) : poly n (raw A) = A.eval := by
  funext z
  rw [poly,display,Finset.sum_apply]
  rfl

def repr (A : Sheet n) (h : A ∈ (core n).sheets) : exterior n :=
  ⟨raw A,show Alternating (poly n (raw A)) by rw [eval]; exact h⟩

def page (x : exterior n) : Sheet n := ⟨x.val.support,x.val⟩

theorem page_raw (x : exterior n) : raw (page x) = x.val :=
  Finsupp.sum_single x.val

theorem page_mem (x : exterior n) : page x ∈ (core n).sheets := by
  change Alternating (page x).eval
  rw [← eval,page_raw]
  exact x.property

theorem repr_page (x : exterior n) : repr (page x) (page_mem x) = x :=
  Subtype.ext (page_raw x)

end Laughlin.Bargmann
