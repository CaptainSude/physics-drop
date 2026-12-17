import Laughlin.SymmetricModes

/-! # The continuous real tensor maps on the whole occupation space -/
noncomputable section
namespace Laughlin.Occupied
open Finset
open scoped ComplexConjugate InnerProductSpace
variable {n q k m : ℕ} {i j : Fin n}
open Transport.Orbital Real
variable {σ τ : Spin.Bits q} {p : Fin (q+1)} {r s : Pair}
  {z w : Block q} {a b : Fin (q+1) → ℂ}

theorem lower_scale (v : Fin n → ℂ) (c : ℂ) :
    lower (c • v) = c • lower v := by
  simp only [lower,Pi.smul_apply,smul_eq_mul,smul_sum,smul_smul]

theorem raise_scale (v : Fin n → ℂ) (c : ℂ) :
    raise (c • v) = conj c • raise v := by
  simp only [raise,Pi.smul_apply,smul_eq_mul,map_mul,smul_sum,smul_smul]

theorem field_add (b : Bool) (v w : Fin n → ℂ) : field b (v+w) = field b v + field b w := by
  apply ContinuousLinearMap.ext
  intro x
  cases b <;> simp only [field,Bool.false_eq_true,↓reduceIte,ContinuousLinearMap.add_apply,
    lower_apply,raise_apply,Pi.add_apply,map_add,add_smul,sum_add_distrib]

theorem field_real (b : Bool) (v : Fin n → ℂ) (c : ℝ) :
    field b ((c:ℂ) • v) = c • field b v := by
  cases b
  · change lower ((c:ℂ) • v) = c • lower v
    rw [lower_scale]
    exact ContinuousLinearMap.ext (fun x ↦ Complex.coe_smul c (lower v x))
  change raise ((c:ℂ) • v) = c • raise v
  rw [raise_scale,Complex.conj_ofReal]
  exact ContinuousLinearMap.ext (fun x ↦ Complex.coe_smul c (raise v x))

def column (q : ℕ) (b : Bool) : Spin.Fields q (Space (q+1)) :=
  LinearMap.toContinuousLinearMap {
    toFun z := (field b (pack z)).restrictScalars ℝ
    map_add' z w := by rw [pack_add,field_add,ContinuousLinearMap.restrictScalars_add]
    map_smul' c z := by
      rw [RingHom.id_apply,← Complex.coe_smul c z,pack_scale,field_real,
        ContinuousLinearMap.restrictScalars_smul]
  }

theorem column_apply (b : Bool) (z : Block q) (x) :
    column q b z x = field b (pack z) x := rfl

theorem column_scale (c : ℂ) (z : Block q) (x) :
    column q false (c • z) x = c.re • column q false z x + c.im • J (q+1) (column q false z x) := by
  change lower (pack (c • z)) x = _
  rw [pack_scale,lower_scale,ContinuousLinearMap.smul_apply,scalar]
  rfl

end Laughlin.Occupied
