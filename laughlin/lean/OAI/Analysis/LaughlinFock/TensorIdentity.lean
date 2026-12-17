import OAI.Analysis.LaughlinFock.Compat

/-! # Tensoring a positive form with the identity -/
open scoped Matrix Kronecker ComplexOrder

theorem Matrix.PosSemidef.tensor_identity {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq κ] {M : Matrix ι ι ℂ} (h : M.PosSemidef) :
    (M ⊗ₖ (1 : Matrix κ κ ℂ)).PosSemidef := by
  refine ⟨?_,fun x => ?_⟩
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_kronecker,
      h.isHermitian.eq, Matrix.conjTranspose_one]
  have hv (i : ι) (j : κ) :
      ((M ⊗ₖ (1 : Matrix κ κ ℂ)) *ᵥ x) (i,j) =
        (M *ᵥ fun k => x (k,j)) i := by
    simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
      Matrix.one_apply, ite_mul, mul_ite]
  simp only [dotProduct, Fintype.sum_prod_type, Pi.star_apply, hv]
  rw [Finset.sum_comm]
  exact Finset.sum_nonneg fun j _ => h.2 (fun k => x (k,j))
