import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Complex.Basic
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic.Ring

/-!
# The quasihole line in an affine chart

The input from the two-body spin decomposition is just a cubic zero in each
electron pair. The point pins impose ordinary zeros. We prove degree exhaustion
one coordinate at a time. The stronger product condition also covers coincident
zeros imposed with their full multiplicities, as opposed to repeated point pins.
-/

noncomputable section
namespace Laughlin.Chart
open Finset Function Polynomial

variable {n m : ℕ}
abbrev Config (n : ℕ) := Fin n → ℂ

def flux (n m : ℕ) := 3 * (n - 1) + m

def holes (a : Config m) : ℂ[X] := ∏ b, (X - C (a b))

def others (x : Config n) (i : Fin n) : ℂ[X] :=
  ∏ j ∈ univ.erase i, (X - C (x j)) ^ 3

def factor (a : Config m) (x : Config n) (i : Fin n) := others x i * holes a

/-- The homogeneous section in the chart where the first spinor component is
one. Its sign is fixed by using x_j - x_i when i < j. -/
def wave (a : Config m) (x : Config n) :=
  (∏ i, ∏ j, if i < j then (x j - x i)^3 else 1) * ∏ i, (holes a).eval (x i)

def regular (a : Config m) (x : Config n) :=
  Injective x ∧ ∀ i b, x i ≠ a b

def Slice (a : Config m) (x : Config n) (i : Fin n) (P : ℂ[X]) : Prop :=
  P.natDegree ≤ flux n m ∧ (∀ j, j ≠ i → (X - C (x j))^3 ∣ P) ∧ holes a ∣ P

def Admissible (a : Config m) (V : Config n → ℂ) : Prop :=
  ∀ (x : Config n) (i : Fin n), ∃ P, Slice a x i P ∧ ∀ t, V (update x i t) = P.eval t

/-- Distinct ordinary point constraints give divisibility by the product. -/
theorem holes_dvd {a : Config m} (ha : Injective a) (P : ℂ[X])
    (h : ∀ b, P.eval (a b) = 0) : holes a ∣ P := by
  apply Finset.prod_dvd_of_coprime (fun i _ j _ hij ↦ pairwise_coprime_X_sub_C ha hij)
  intro b _
  exact Polynomial.dvd_iff_isRoot.mpr (h b)

theorem factor_ne (a : Config m) (x : Config n) (i : Fin n) : factor a x i ≠ 0 := by
  unfold factor others holes
  exact mul_ne_zero (prod_ne_zero_iff.mpr fun _ _ ↦ pow_ne_zero _ (X_sub_C_ne_zero _))
    (prod_ne_zero_iff.mpr fun _ _ ↦ X_sub_C_ne_zero _)

theorem factor_degree (a : Config m) (x : Config n) (i : Fin n) :
    (factor a x i).natDegree = flux n m := by
  have he : others x i ≠ 0 :=
    prod_ne_zero_iff.mpr fun _ _ ↦ pow_ne_zero _ (X_sub_C_ne_zero _)
  have hh : holes a ≠ 0 := prod_ne_zero_iff.mpr fun _ _ ↦ X_sub_C_ne_zero _
  rw [factor, natDegree_mul he hh, others, holes, natDegree_prod_of_monic _ _
    (fun _ _ ↦ (monic_X_sub_C _).pow 3), natDegree_prod_of_monic _ _ (fun _ _ ↦ monic_X_sub_C _)]
  simp [flux, natDegree_pow, Nat.mul_comm]

theorem factor_dvd {a : Config m} {x : Config n} {i : Fin n} {P : ℂ[X]}
    (hx : regular a x) (hP : Slice a x i P) : factor a x i ∣ P := by
  have h1 : others x i ∣ P :=
    Finset.prod_dvd_of_coprime (fun _ _ _ _ hij ↦ (pairwise_coprime_X_sub_C hx.1 hij).pow)
      (fun j hj ↦ hP.2.1 j (mem_erase.mp hj).1)
  have hc : IsCoprime (others x i) (holes a) := by
    apply IsCoprime.prod_left
    intro j _
    apply IsCoprime.prod_right
    intro b _
    exact (pairwise_coprime_X_sub_C (s := id) injective_id (hx.2 j b)).pow_left
  exact hc.mul_dvd h1 hP.2.2

theorem slice_scalar {a : Config m} {x : Config n} {i : Fin n} {P : ℂ[X]}
    (hx : regular a x) (hP : Slice a x i P) :
    ∃ c : ℂ, P = factor a x i * C c := by
  obtain ⟨Q, h⟩ := factor_dvd hx hP
  by_cases hz : Q = 0
  · exact ⟨0, by simp [h, hz]⟩
  have hd := hP.1
  rw [h, natDegree_mul (factor_ne _ _ _) hz, factor_degree] at hd
  have hQ : Q.natDegree = 0 := by omega
  exact ⟨Q.coeff 0, by rw [h, ← eq_C_of_natDegree_eq_zero hQ]⟩

theorem eval_factor (a : Config m) (x : Config n) (i : Fin n) (t : ℂ) :
    (factor a x i).eval t =
    (∏ j ∈ univ.erase i, (t - x j)^3) * (holes a).eval t := by
  simp [factor, others, eval_prod]

theorem wave_slice (a : Config m) (x : Config n) (i : Fin n) :
    ∃ c : ℂ, ∀ t, wave a (update x i t) = (factor a x i).eval t * c := by
  let J := univ.erase i
  let p := fun (y : Config n) (j k : Fin n) ↦ if j < k then (y k - y j)^3 else (1:ℂ)
  let bulk := ∏ j ∈ J, ∏ k ∈ J, p x j k
  let sign := ∏ j ∈ J, if i < j then (-1:ℂ) else 1
  let rest := ∏ j ∈ J, (holes a).eval (x j)
  refine ⟨sign * bulk * rest, ?_⟩
  intro t
  let y := update x i t
  have hx : ∀ j ∈ J, y j = x j := fun j hj ↦ update_of_ne (mem_erase.mp hj).1 _ _
  have hy : y i = t := update_self _ _ _
  have hh : (∏ j, (holes a).eval (y j)) = (holes a).eval t * rest := by
    rw [← mul_prod_erase _ _ (mem_univ i), hy]
    exact congrArg _ (prod_congr rfl fun j hj ↦ by rw [hx j hj])
  have hbulk : (∏ j ∈ J, ∏ k ∈ J, p y j k) = bulk := by
    refine prod_congr rfl fun j hj ↦ prod_congr rfl fun k hk ↦ ?_
    simp only [p, hx j hj, hx k hk]
  have hor : (∏ j ∈ J, p y i j) * (∏ j ∈ J, p y j i) =
      sign * ∏ j ∈ J, (t - x j)^3 := by
    unfold sign
    rw [← prod_mul_distrib, ← prod_mul_distrib]
    apply prod_congr rfl
    intro j hj
    have hji := (mem_erase.mp hj).1
    rcases lt_or_gt_of_ne hji with h | h
    · simp [p, hx j hj, hy, h, not_lt_of_ge h.le]
    · simp [p, hx j hj, hy, h, not_lt_of_ge h.le]; ring
  have hd : (∏ j, ∏ k, p y j k) = sign * (∏ j ∈ J, (t - x j)^3) * bulk := by
    rw [← mul_prod_erase _ _ (mem_univ i)]
    have each : ∀ j, (∏ k, p y j k) = p y j i * ∏ k ∈ J, p y j k :=
      fun j ↦ (mul_prod_erase _ _ (mem_univ i)).symm
    rw [each i, show p y i i = 1 by simp [p], one_mul]
    change _ * (∏ j ∈ J, ∏ k, p y j k) = _
    rw [prod_congr (s₁ := J) rfl (fun j _ ↦ each j), prod_mul_distrib,
      hbulk, ← mul_assoc, hor]
  change (∏ j, ∏ k, p y j k) * (∏ j, (holes a).eval (y j)) = _
  rw [hd, hh, eval_factor]
  unfold J
  ring

theorem wave_admissible (a : Config m) : Admissible a (wave a : Config n → ℂ) := by
  intro x i
  obtain ⟨c, h⟩ := wave_slice a x i
  refine ⟨factor a x i * C c, ⟨?_, ?_, ?_⟩, ?_⟩
  · exact natDegree_mul_le.trans (by simp [factor_degree])
  · intro j hj
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_prod_of_mem _ (mem_erase.mpr ⟨hj, mem_univ j⟩)) _) _
  · exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  · intro t; simp [h]

theorem Admissible.regular_of_ne {a : Config m} {V : Config n → ℂ}
    (hV : Admissible a V) {x : Config n} (h : V x ≠ 0) : regular a x := by
  have hz : ∀ i : Fin n, ∀ P : ℂ[X], (∀ t, V (update x i t) = P.eval t) →
      ¬ X - C (x i) ∣ P := by
    intro i P hp hd
    apply h
    simpa using (hp (x i)).trans (Polynomial.dvd_iff_isRoot.mp hd)
  constructor
  · intro i j hij
    by_contra hn
    obtain ⟨P, hP, hp⟩ := hV x i
    apply hz i P hp
    rw [hij]
    exact (dvd_pow_self _ (by decide : (3:ℕ) ≠ 0)).trans (hP.2.1 _ (Ne.symm hn))
  · intro i b hib
    obtain ⟨P, hP, hp⟩ := hV x i
    apply hz i P hp
    rw [hib]
    exact (dvd_prod_of_mem _ (mem_univ b)).trans hP.2.2

theorem wave_ne {a : Config m} {x : Config n} (hx : regular a x) : wave a x ≠ 0 := by
  unfold wave
  apply mul_ne_zero
  · refine prod_ne_zero_iff.mpr fun i _ ↦ prod_ne_zero_iff.mpr fun j _ ↦ ?_
    split
    · next h => exact pow_ne_zero _ (sub_ne_zero.mpr (hx.1.ne (ne_of_gt h)))
    · exact one_ne_zero
  · refine prod_ne_zero_iff.mpr fun i _ ↦ ?_
    simp only [holes, eval_prod, eval_sub, eval_X, eval_C]
    exact prod_ne_zero_iff.mpr fun b _ ↦ sub_ne_zero.mpr (hx.2 i b)

theorem exists_regular (a : Config m) : ∃ x : Config n, regular a x := by
  let T := (Set.range a)ᶜ
  have ht : T.Infinite := (Set.finite_range _).infinite_compl
  let f := Set.Infinite.natEmbedding T ht
  refine ⟨fun i ↦ (f i.val).val, ?_, ?_⟩
  · exact fun _ _ he ↦ Fin.ext (f.injective (Subtype.ext he))
  · exact fun i b he ↦ (f i.val).property ⟨b, he.symm⟩

theorem regular.update_fresh {a : Config m} {x : Config n} (hx : regular a x)
    (i : Fin n) {t : ℂ} (ht : t ∉ Set.range x) (ht' : t ∉ Set.range a) :
    regular a (update x i t) := by
  constructor
  · intro j k he
    by_cases hj : j = i
    · subst j
      rw [update_self] at he
      by_contra hk
      rw [update_of_ne (Ne.symm hk)] at he
      exact ht ⟨k, he.symm⟩
    rw [update_of_ne hj] at he
    by_cases hk : k = i
    · subst k; rw [update_self] at he
      exact (ht ⟨j, he⟩).elim
    rw [update_of_ne hk] at he
    exact hx.1 he
  · intro j b
    by_cases hj : j = i
    · subst j; rw [update_self]; exact fun h ↦ ht' ⟨b, h.symm⟩
    · rw [update_of_ne hj]; exact hx.2 _ _

theorem ratio_update {a : Config m} {x : Config n} {V : Config n → ℂ}
    (hV : Admissible a V) (hx : regular a x) (i : Fin n) (t : ℂ)
    (hy : regular a (update x i t)) :
    V x / wave a x = V (update x i t) / wave a (update x i t) := by
  obtain ⟨P, hP, he⟩ := hV x i
  obtain ⟨c, rfl⟩ := slice_scalar hx hP
  obtain ⟨b, hw⟩ := wave_slice a x i
  apply (div_eq_div_iff (wave_ne hx) (wave_ne hy)).mpr
  have he' := he (x i)
  have hw' := hw (x i)
  rw [update_eq_self] at he' hw'
  rw [hw t, he t, he', hw']
  simp only [eval_mul, eval_C]
  ring

theorem ratio_eq {a : Config m} {V : Config n → ℂ} (hV : Admissible a V)
    (s : Finset (Fin n)) (x y : Config n) (hx : regular a x) (hy : regular a y)
    (same : ∀ i ∉ s, x i = y i) : V x / wave a x = V y / wave a y := by
  induction s using Finset.induction_on generalizing x y with
  | empty =>
    have : x = y := funext fun i ↦ same i (by simp)
    rw [this]
  | @insert i s _ ih =>
    obtain ⟨t, ht⟩ := (((Set.finite_range x).union (Set.finite_range y)).union
      (Set.finite_range a)).exists_notMem
    simp only [Set.mem_union, not_or] at ht
    have hx' := hx.update_fresh i ht.1.1 ht.2
    have hy' := hy.update_fresh i ht.1.2 ht.2
    rw [ratio_update hV hx i t hx', ratio_update hV hy i t hy']
    refine ih _ _ hx' hy' (fun j hj ↦ ?_)
    by_cases hji : j = i
    · subst j; simp
    · rw [update_of_ne hji, update_of_ne hji]; exact same j (by simp [hji, hj])

/-- Exact one-dimensionality at flux 3(n-1)+m, including jet constraints. -/
theorem ground_line {a : Config m} {V : Config n → ℂ} (hV : Admissible a V) :
    ∃! c : ℂ, ∀ x : Config n, V x = c * wave a x := by
  obtain ⟨y, hy⟩ := exists_regular (n := n) a
  refine ⟨V y / wave a y, ?_, ?_⟩
  · intro x
    by_cases hx : regular a x
    · exact (div_eq_iff (wave_ne hx)).mp (ratio_eq hV univ x y hx hy (by simp))
    · have h0 := not_ne_iff.mp (mt (hV.regular_of_ne (x := x)) hx)
      have h1 := not_ne_iff.mp (mt ((wave_admissible a).regular_of_ne (x := x)) hx)
      rw [h0, h1, mul_zero]
  · intro c hc
    exact (eq_div_iff (wave_ne hy)).mpr (hc y).symm

/-- Point-pin version. The input conditions are on one electron at a time. -/
theorem point_line {a : Config m} (ha : Injective a) {V : Config n → ℂ}
    (lll : ∀ (x : Config n) (i : Fin n), ∃ P : ℂ[X],
      P.natDegree ≤ flux n m ∧ (∀ j, j ≠ i → (X - C (x j))^3 ∣ P) ∧
      ∀ t, V (update x i t) = P.eval t)
    (pin : ∀ x i b, V (update x i (a b)) = 0) :
    ∃! c : ℂ, ∀ x : Config n, V x = c * wave a x := by
  apply ground_line
  intro x i
  obtain ⟨P, h, h', he⟩ := lll x i
  exact ⟨P, ⟨h, h', holes_dvd ha _ (fun b ↦ (he _).symm.trans (pin x i b))⟩, he⟩

end Laughlin.Chart
