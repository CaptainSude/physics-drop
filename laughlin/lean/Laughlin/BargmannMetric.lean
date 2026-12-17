import Laughlin.BargmannHilbert

/-! # Matrix elements and density of finite alternating probes -/
noncomputable section
namespace Laughlin.Bargmann
open Finset Real Rim Droplet Chart Filter
open scoped ComplexConjugate Topology InnerProductSpace
variable {n k j q N : ℕ} {s t : ℝ}
open Occupied.Print

theorem form {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    (v w : Rim.Index n → F) (A B : Sheet n) :
    inner ℂ (Finsupp.linearCombination ℂ v (raw A))
      (Finsupp.linearCombination ℂ w (raw B)) =
      ∑ e ∈ A.rows, ∑ f ∈ B.rows, conj (A.coeff e)*B.coeff f*inner ℂ (v e) (w f) := by
  rw [display,display,sum_inner]
  simp only [inner_sum,inner_smul_left,inner_smul_right,mul_assoc]
  exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ mul_left_comm ..

theorem real_form {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    {v : Rim.Index n → F} {M : Rim.Index n → Rim.Index n → ℝ}
    (h : ∀ e f, inner ℂ (v e) (v f) = (M e f:ℂ)) (A B : Sheet n) :
    (inner ℂ (Finsupp.linearCombination ℂ v (raw A))
      (Finsupp.linearCombination ℂ v (raw B))).re = A.matrix B M := by
  rw [form]
  simp only [h,Complex.re_sum,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,
    sub_zero,Sheet.matrix]

open scoped Classical in
def ket (A : Sheet n) : H n :=
  if h : A ∈ (core n).sheets then insert n (repr A h) else 0

theorem ket_eq {A : Sheet n} (ha : A ∈ (core n).sheets) :
    ket A = insert n (repr A ha) := dif_pos ha

theorem ket_page (x : exterior n) : ket (page x) = insert n x := by
  rw [ket_eq (page_mem x),repr_page]

theorem dense_ket (n) : DenseRange (fun A : (core n).sheets ↦ ket A.val) := by
  refine Dense.mono ?_ (dense n)
  rintro _ ⟨x,rfl⟩
  exact ⟨⟨page x,page_mem x⟩,ket_page x⟩

theorem mass {A B : Sheet n} (ha : A ∈ (core n).sheets) (hb : B ∈ (core n).sheets) :
    (inner ℂ (ket A) (ket B)).re = sheetPlane.mass A B := by
  rw [ket_eq ha,ket_eq hb,inner_insert]
  exact real_form atom_inner A B

theorem square (x : exterior n) :
    ‖insert n x‖^2 = sheetPlane.mass (page x) (page x) := by
  rw [← mass (page_mem x) (page_mem x),ket_page]
  exact (inner_self_eq_norm_sq (𝕜 := ℂ) _).symm

end Laughlin.Bargmann
