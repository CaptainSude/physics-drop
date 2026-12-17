import Laughlin.RotorBody
import Laughlin.Bits

/-! # The top two orbitals as symmetric spinor tensors -/
noncomputable section
namespace Laughlin.Transport.Orbital
open MeasureTheory Sphere Finset Real
open scoped ComplexConjugate Topology
variable {k q : ℕ} {z w : ℂ}
  {X Θ : Type*} [MeasurableSpace X] [MeasurableSpace Θ] {μ : Measure X}
  {d : X → X → ℝ} {ν : Measure Θ} {R : Angle ν} {B : Axes μ d R} {a x y : X}

abbrev Pair := Bool → ℂ
abbrev Block (q : ℕ) := Laughlin.Spin.Bits q → ℂ

def inner (x y : Pair) := conj (x false)*y false + conj (x true)*y true

def mate (x : Pair) : Pair := fun b ↦ if b then conj (x false) else -conj (x true)
def ray (B : Axes μ d R) (a x : X) : Pair := fun b ↦ if b then B.v a x else h d a x

def word (x : Fin q → Pair) : Block q := fun σ ↦ ∏ i, x i (σ i)
def ground (q : ℕ) (x : Pair) := word (q:=q) (fun _ ↦ x)
def slot (x : Pair) (i : Fin q) : Fin q → Pair := fun j ↦ if j = i then mate x else x
def excited (q : ℕ) (x : Pair) : Block q :=
  fun σ ↦ (↑(√q):ℂ)⁻¹ * ∑ i : Fin q, word (slot x i) σ

def read (x y : Block q) := ∑ σ, conj (x σ) * y σ

theorem product (x y : Fin q → Pair) :
    read (word x) (word y) = ∏ i, inner (x i) (y i) := by
  unfold read word
  simp_rw [map_prod,← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (κ:=fun _ ↦ Bool) (fun i b ↦ conj (x i b) * y i b)]
  simp only [Fintype.sum_bool,inner,add_comm]

theorem ground_read (q : ℕ) (x y : Pair) :
    read (ground q x) (ground q y) = inner x y ^ q := by
  rw [ground,ground,product,prod_const,card_univ,Fintype.card_fin]

theorem hermitian (x y : Block q) : read x y = conj (read y x) := by
  simp only [read,map_sum,map_mul,starRingEnd_self_apply,mul_comm]

theorem ground_slot (x y : Pair) (i : Fin q) :
    read (ground q x) (word (slot y i)) =
      inner x (mate y) * inner x y ^ (q-1) := by
  rw [ground,product,← mul_prod_erase _ _ (mem_univ i)]
  have h (j) (hj : j ∈ univ.erase i) : slot y i j = y := if_neg (mem_erase.mp hj).1
  rw [prod_congr rfl (fun j hj ↦ congrArg (inner x) (h j hj)),prod_const,
    card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin]
  simp [slot]

end Laughlin.Transport.Orbital
