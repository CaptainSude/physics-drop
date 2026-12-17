import Laughlin.OuterMass

/-!
# The quotient at excess flux

We prove the zero-mode line in the sector of minimal degree even though
there is room for arbitrary extra zeros in the one-body orbitals. We
use univariate divisibility and interpolation, with no multivariate
divisibility assumption.
-/
noncomputable section
namespace Laughlin.Chart
open Polynomial Function Finset

variable {q n m : ℕ} {a : Config m} {V : Config n → ℂ}

def Extra (a : Config m) (q : ℕ) (V : Config n → ℂ) := ∀ (x : Config n) (i : Fin n),
  ∃ P : ℂ[X], P.natDegree ≤ q ∧ (∀ j, j ≠ i → (X - C (x j))^3 ∣ P) ∧
    holes a ∣ P ∧ ∀ t, V (update x i t) = P.eval t

theorem Extra.regular_of_ne {x : Config n} (hV : Extra a q V) (h : V x ≠ 0) : regular a x := by
  have hz i : ∃ P : ℂ[X], (∀ j, j ≠ i → (X - C (x j))^3 ∣ P) ∧
      holes a ∣ P ∧ P.eval (x i) ≠ 0 := by
    obtain ⟨P,_,hp,hh,he⟩ := hV x i
    refine ⟨P,hp,hh,?_⟩
    rwa [← he,update_eq_self]
  constructor
  · intro i j hij
    obtain ⟨P,hp,_,hne⟩ := hz i
    by_contra hn
    apply hne
    rw [hij]
    exact dvd_iff_isRoot.mp ((dvd_pow_self _ (by decide : 3 ≠ 0)).trans (hp _ (Ne.symm hn)))
  intro i b hi
  obtain ⟨P,_,hh,hne⟩ := hz i
  apply hne
  rw [hi]
  exact dvd_iff_isRoot.mp ((dvd_prod_of_mem _ (mem_univ b)).trans hh)

theorem Extra.divide (hV : Extra a q V) {x : Config n} (hx : regular a x) (i : Fin n) :
    ∃ P : ℂ[X], P.natDegree ≤ q ∧ ∀ t, regular a (update x i t) →
      V (update x i t) / wave a (update x i t) = P.eval t := by
  obtain ⟨P,hd,hp,hh,he⟩ := hV x i
  have hdv : factor a x i ∣ P := by
    have h₁ : others x i ∣ P :=
      prod_dvd_of_coprime (fun _ _ _ _ hij ↦ (pairwise_coprime_X_sub_C hx.1 hij).pow)
        (fun j hj ↦ hp j (mem_erase.mp hj).1)
    have hc : IsCoprime (others x i) (holes a) := by
      apply IsCoprime.prod_left
      intro j _
      apply IsCoprime.prod_right
      intro b _
      exact (pairwise_coprime_X_sub_C (s := id) injective_id (hx.2 j b)).pow_left
    exact hc.mul_dvd h₁ hh
  obtain ⟨Q,rfl⟩ := hdv
  obtain ⟨b,hb⟩ := wave_slice a x i
  refine ⟨Q*C b⁻¹,?_,?_⟩
  · refine natDegree_mul_le.trans ?_
    rw [natDegree_C,add_zero]
    by_cases hq : Q = 0
    · simp [hq]
    rw [natDegree_mul (factor_ne a x i) hq] at hd
    omega
  intro t ht
  have hn := wave_ne ht
  rw [hb] at hn
  rw [he,hb,eval_mul,eval_mul,eval_C]
  have ⟨ha,hb'⟩ := mul_ne_zero_iff.mp hn
  field_simp

theorem Extra.interpolate (hV : Extra a q V) {x : Config n} (hx : regular a x) (i : Fin n)
    (z : Config (q+1)) (hz : Injective z) (hf : ∀ j, regular a (update x i (z j))) :
    V x / wave a x = ∑ j, V (update x i (z j)) / wave a (update x i (z j)) *
      (Lagrange.basis univ z j).eval (x i) := by
  obtain ⟨P,hd,he⟩ := hV.divide hx i
  have hd' : P.degree < ((univ : Finset (Fin (q+1))).card : WithBot ℕ) := by
    apply degree_le_natDegree.trans_lt
    rw [card_univ,Fintype.card_fin]
    exact_mod_cast Nat.lt_succ_of_le hd
  have h := congrArg (Polynomial.eval (x i))
    (Lagrange.eq_interpolate (hz.injOn (s := (univ : Finset (Fin (q+1))))) hd')
  have h₀ := he (x i) (by rwa [update_eq_self])
  rw [update_eq_self] at h₀
  rw [h₀,h,Lagrange.interpolate_apply,eval_finset_sum]
  exact sum_congr rfl fun j _ ↦ by rw [eval_mul,eval_C,he _ (hf j)]

end Laughlin.Chart
