import Laughlin.Born

/-! # Single and ordered pair observations in the number sector -/
noncomputable section
namespace Laughlin.Transport
open MeasureTheory Tracer Tracer.Plasma Real
open scoped RealInnerProductSpace

inductive Spot (X : Type*)
  | one (x : X)
  | pair (x y : X)

def Spot.site {X : Type*} (s : Spot X) (z : X) : Prop :=
  match s with
  | one x => x = z
  | pair x y => x = z ∨ y = z

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {d : X → X → ℝ} {m n : ℕ}
   {E α β I : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
   [FiniteDimensional ℝ E] [Fintype α] [Zero α] [Fintype β] [Zero β]
   {A : Fin m → X} {K : ℝ}
namespace Apparatus
variable (P : Apparatus E α β I μ d A n K)

def amount (n m : ℕ) (o : Spot X) :=
  match o with
  | .one _ => factor n m
  | .pair _ _ => factor n m ^ 2

def product (o : Spot X) :=
  match o with
  | .one x => P.occupation x
  | .pair x y => P.ordered x y

def observe (o : Spot X) := amount n m o • P.product o

include P in
theorem amount_le (o : Spot X) : |amount n m o| ≤ common m := by
  have hm : 16 ≤ common m := by linarith only [common_area m,Nat.cast_nonneg (α := ℝ) m]
  cases o with
  | one x => exact P.factor_le.trans (by linarith)
  | pair x y =>
    simp only [amount,abs_pow]
    exact (pow_le_pow_left₀ (abs_nonneg _) P.factor_le 2).trans (by norm_num; exact hm)

theorem localProduct (o : Spot X) :
    Word P.fields.f (fun i ↦ o.site (P.fields.center i)) (P.product o) := by
  cases o with
  | one x => exact Word.two (P.centerB x).symm (P.centerC x).symm
  | pair x y =>
      exact Word.four (Or.inl (P.centerB x).symm) (Or.inr (P.centerB y).symm)
        (Or.inr (P.centerC y).symm) (Or.inl (P.centerC x).symm)

theorem herm (o : Spot X) : Herm (P.observe o) := by
  intro x y
  rw [observe,ContinuousLinearMap.smul_apply,ContinuousLinearMap.smul_apply,
    real_inner_smul_left,real_inner_smul_right,real_inner_comm y (P.product o x)]
  cases o <;> simp only [product,P.occupation_form,P.ordered_form] <;> rw [real_inner_comm]

theorem preserves (o : Spot X) : P.observe o P.sector.w ∈ P.sector.space := by
  apply P.sector.space.smul_mem
  cases o with
  | one x => exact P.number x x _ P.sector.mem
  | pair x y => exact P.number2 x y _ P.sector.mem

theorem orthogonal (o : Spot X) : ⟪P.sector.iw,P.observe o P.sector.w⟫ = 0 := by
  have ht : P.total.U.J (P.observe o P.sector.w) = P.observe o (P.total.U.J P.sector.w) := by
    rw [observe,ContinuousLinearMap.smul_apply,map_smul,ContinuousLinearMap.smul_apply]
    exact congrArg _ (DFunLike.congr_fun (word_complex (O := P.fields) (P.localProduct o)) P.sector.w)
  rw [P.imaginary]
  have he := P.total.U.skew P.sector.w (P.observe o P.sector.w)
  rw [ht,P.herm o P.sector.w,real_inner_comm (P.total.U.J P.sector.w)] at he
  linarith only [he]

theorem observable (D : ℝ) (o : Spot X) : (P.lab D).Observable (P.observe o).toLinearMap :=
  ⟨P.herm o P.sector.w,P.preserves o,P.orthogonal o⟩

end Apparatus
end Laughlin.Transport
