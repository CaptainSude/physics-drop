import Laughlin.PolynomialCoordinates

/-! # The coordinate Hilbert space and the holomorphic section -/
noncomputable section
namespace Laughlin.Coordinates
open Rim Chart Finset MeasureTheory
open scoped RealInnerProductSpace ComplexConjugate
variable {n q m k : ℕ}
open Real
variable {w : ℕ → ℝ}

def allowed (q : ℕ) (w : ℕ → ℝ) := ∀ i ≤ q, 0 < w i

theorem dim_pos (h : allowed q w) (i : Key n q) :
    0 < Rim.volume w (order i) := prod_pos fun _ _ ↦ h _ (cap i _)

def diag (w : ℕ → ℝ) (i : Key n q) := √(Rim.volume w (order i))

theorem dim_ne (h : allowed q w) (i : Key n q) : (diag w i : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (sqrt_pos.mpr (dim_pos h i)).ne'

def decode (w : ℕ → ℝ) (v : Space n q) (i : Key n q) := v i / diag w i

def encode (w : ℕ → ℝ) (b : Key n q → ℂ) : Space n q :=
  WithLp.toLp 2 fun i ↦ b i * diag w i

theorem decode_encode (h : allowed q w) (b : Key n q → ℂ) :
    decode w (encode w b) = b :=
  funext fun i ↦ mul_div_cancel_right₀ _ (dim_ne h i)

def read (w : ℕ → ℝ) (q) (z : Config n) : (⊤ : Submodule ℝ (Space n q)) →ₗ[ℝ] ℂ where
  toFun v := expand (decode w v.val) z
  map_add' x y := by
    simp only [expand,decode,Submodule.coe_add,PiLp.add_apply,add_div,add_mul,sum_add_distrib]
  map_smul' r v := by
    simp only [expand,decode,Submodule.coe_smul_of_tower,PiLp.smul_apply,RingHom.id_apply,
      Complex.real_smul,mul_div_assoc, mul_sum,mul_assoc]

theorem faithful (h : allowed q w) {x y : (⊤ : Submodule ℝ (Space n q))}
    (he : ∀ z, read w q z x = read w q z y) : x = y := by
  have hh : ∀ z, expand (decode w x.val - decode w y.val) z = 0 := by
    intro z
    simp only [expand,Pi.sub_apply,sub_mul,sum_sub_distrib,sub_eq_zero]
    exact he z
  apply Subtype.ext
  ext i
  exact (div_left_inj' (dim_ne h i)).mp (sub_eq_zero.mp (unique hh i))

def sectionOf (n m : ℕ) (h : allowed (flux n m) w) :
    Section (⊤ : Submodule ℝ (Space n (flux n m))) (complex n (flux n m)) n m where
  read := read w _
  faithful _ _ := faithful h
  stable _ := Submodule.mem_top
  imaginary z v := by
    change expand (decode w (complex _ _ v.val)) z = Complex.I * expand (decode w v.val) z
    simp only [complex_apply,expand,decode,PiLp.smul_apply,smul_eq_mul,mul_div_assoc,
      mul_sum,mul_assoc]
  f a := ⟨encode w (listOf n a), Submodule.mem_top⟩
  section_eq a z := by
    change expand (decode w (encode w (listOf n a))) z = _
    rw [decode_encode h,series]

end Laughlin.Coordinates
