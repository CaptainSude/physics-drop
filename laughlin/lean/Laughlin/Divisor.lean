import Laughlin.HalfAngles
import Laughlin.AssemblePair

/-!
# The jet constraints as a product of linear factors

An antipodal label contributes a zero at infinity, and reduces the
degree budget without multiplying by a nonconstant affine factor.
Every copy of a coinciding label contributes its own factor.
-/
noncomputable section
open Real MeasureTheory Polynomial Finset
namespace Laughlin.Sphere
open Jets

variable {X Θ : Type*} [MeasurableSpace X] [MeasurableSpace Θ]
  {μ : Measure X} {d : X → X → ℝ} {ν : Measure Θ} {R : Angle ν}
  {s : ℝ} {x y c : X} {m : ℕ} {A A' : Fin m → X} {i j : Fin m}

namespace Axes
variable (B : Axes μ d R)

def root (S : ℝ) (c x : X) := (√S:ℂ)*B.v c x / h d c x

def factor (S : ℝ) (c x : X) : ℂ[X] :=
  if d c x = 1 then 1 else Polynomial.X - C (B.root S c x)

def divisor (S : ℝ) (c : X) (A : Fin m → X) := ∏ l, B.factor S c (A l)

def residual (S : ℝ) (c : X) (A : Fin m → X) (i j : Fin m) :=
  ∏ l ∈ (univ.erase i).erase j, B.factor S c (A l)

def Fits (q : ℕ) (S : ℝ) (c : X) (A : Fin m → X) (p : ℂ[X]) :=
  ∃ z : ℂ[X], z.natDegree ≤ q-m ∧ p = B.divisor S c A * z

theorem root_norm (S : ℝ) (hx : d c x = s) (hs : s < 1) :
    ‖B.root S c x‖ * √(1-s^2) = √S*s := by
  have hn : 0 ≤ s := hx ▸ (B.area.area c).nn x
  rw [root,norm_div,norm_mul,Complex.norm_of_nonneg (sqrt_nonneg _),B.norm,h_norm,hx]
  exact div_mul_cancel₀ _ (height_pos hn hs).ne'

theorem double (S : ℝ) (ho : Opposite d c x y s) (hs : s ≤ 1/2) :
    B.factor S c x * B.factor S c y = quad (B.root S c x) := by
  have he : s ≠ 1 := by linarith
  have hn : B.root S c y = -B.root S c x := by
    rw [root,root,B.opposite ho hs,h,h,ho.2.1,ho.2.2.1,mul_neg,neg_div]
  rw [factor,factor,ho.2.1,ho.2.2.1,if_neg he,if_neg he,hn,quad_factors]

theorem balance (S : ℝ) (hij : i ≠ j) (ho : Opposite d c (A i) (A j) s) (hs : s ≤ 1/2) :
    B.divisor S c A = quad (B.root S c (A i)) * B.residual S c A i j := by
  have hj : j ∈ (univ.erase i) := mem_erase.mpr ⟨hij.symm,mem_univ _⟩
  unfold divisor residual
  rw [← (univ.mul_prod_erase (fun l ↦ B.factor S c (A l)) (mem_univ i)),
    ← (univ.erase i).mul_prod_erase (fun l ↦ B.factor S c (A l)) hj,
    ← mul_assoc,B.double S ho hs]

theorem unchanged (S : ℝ) (c : X) (h : ∀ l, l ≠ i → l ≠ j → A l = A' l) :
    B.residual S c A i j = B.residual S c A' i j := by
  apply prod_congr rfl
  intro l hl
  simp only [mem_erase,mem_univ,and_true] at hl
  rw [h l hl.2 hl.1]

theorem residual_degree (S : ℝ) (c : X) (A : Fin m → X) (hij : i ≠ j) :
    (B.residual S c A i j).natDegree ≤ m-2 := by
  have hj : j ∈ (univ.erase i) := mem_erase.mpr ⟨hij.symm,mem_univ _⟩
  apply (natDegree_prod_le ..).trans
  apply le_trans (b := ∑ _l ∈ (univ.erase i).erase j, (1:ℕ))
  · apply sum_le_sum
    intro l _
    unfold factor
    split <;> simp
  simp [card_erase_of_mem hj,card_erase_of_mem (mem_univ i)]
  omega

theorem residual_ne (S : ℝ) (c : X) (A : Fin m → X) (i j) :
    B.residual S c A i j ≠ 0 := by
  apply prod_ne_zero_iff.mpr
  intro l _
  unfold factor
  split
  · exact one_ne_zero
  exact X_sub_C_ne_zero _

end Axes
end Laughlin.Sphere
