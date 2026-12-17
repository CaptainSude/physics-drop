import Laughlin.SurvivingFock

/-! # Diagonal congruence on exterior powers -/
noncomputable section
namespace Laughlin.Deletion
open Real Finset
variable {q b i j k : ℕ} {B : ℝ}

open Jets
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
namespace Fock
variable (F : Fock q E) {t : ℕ → ℝ}

def gamma (t : ℕ → ℝ) : E →ₗ[ℝ] E :=
  F.basis.symm.toLinearMap.comp ((scaleOcc (liftWeight q t)).comp F.basis.toLinearMap)

theorem at_gamma (t x I) : F.basis (F.gamma t x) I =
    extWeight (liftWeight q t) I * F.basis x I := by
  have he : F.basis (F.gamma t x) = scaleOcc (liftWeight q t) (F.basis x) :=
    F.basis.apply_symm_apply _
  rw [he,scaleOcc_apply]

theorem injective (ht : Positive q t) : Function.Injective (F.gamma t) := by
  intro x y h
  apply F.basis.injective
  funext I
  have he := congrFun (congrArg F.basis h) I
  rw [at_gamma,at_gamma] at he
  have hw : 0 < extWeight (liftWeight q t) I := prod_pos fun i _ ↦ ht i
  exact mul_left_cancel₀ (by exact_mod_cast hw.ne' :
    (extWeight (liftWeight q t) I : ℂ) ≠ 0) he

def equiv [FiniteDimensional ℝ E] (ht : Positive q t) : E ≃ₗ[ℝ] E :=
  LinearEquiv.ofInjectiveEndo _ (F.injective ht)

theorem commute' {i j : Fin q} (h : i < j) (t x) :
    F.pair (i.val+1) (j.val+1) (F.gamma t x) =
    (t (i.val+1)*t (j.val+1)) • F.gamma t (F.pair (i.val+1) (j.val+1) x) := by
  apply F.basis.injective
  funext I
  obtain ⟨a,_,ha,he⟩ := F.remove i j h I
  rw [he,map_smul,Pi.smul_apply,at_gamma,at_gamma,he]
  by_cases hh : i ∈ I ∨ j ∈ I
  · simp [ha hh]
  push_neg at hh
  rw [extWeight,prod_insert (by simp [hh.2,h.ne']),prod_insert hh.1,
    Complex.real_smul,extWeight]
  simp only [Complex.ofReal_mul,liftWeight]; ring

theorem commute (hi : 1 ≤ i) (hij : i < j) (hj : j ≤ q) (t x) :
    F.pair i j (F.gamma t x) = (t i*t j) • F.gamma t (F.pair i j x) := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
  exact F.commute' (i := ⟨i,by omega⟩) (j := ⟨j,by omega⟩) (by simp; omega) t x

theorem upper (ht : Positive q t) (hu : ∀ I, extWeight (liftWeight q t) I ≤ 1) (x) :
    ‖F.gamma t x‖ ≤ ‖x‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [F.norm,F.norm x]
  apply sum_le_sum
  intro I _
  rw [at_gamma,norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs]
  exact mul_le_of_le_one_left (sq_nonneg _)
    (pow_le_one₀ (prod_nonneg fun i _ ↦ (ht i).le) (hu I))

theorem lower {M : ℝ} (hm : 0 ≤ M)
    (hu : ∀ I, 1 ≤ M * extWeight (liftWeight q t) I) (x) :
    ‖x‖ ≤ M * ‖F.gamma t x‖ := by
  apply le_of_sq_le_sq _ (mul_nonneg hm (norm_nonneg _))
  rw [F.norm,mul_pow,F.norm,mul_sum]
  apply sum_le_sum
  intro I _
  rw [at_gamma,norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs,← mul_assoc,← mul_pow]
  exact le_mul_of_one_le_left (sq_nonneg _) (one_le_pow₀ (hu I))

end Fock
end Laughlin.Deletion
