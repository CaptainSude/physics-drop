import Laughlin.BinomialSeries

/-! # Locally uniform binomial-to-Poisson transform -/
noncomputable section
namespace Laughlin.Rim
open Finset Filter
open scoped Topology
variable {n m q j : ℕ} {pair : Bool}
  {ι : Type*} {l : Filter ι} {Q : ι → ℕ} {c : ι → ℕ → ℝ} {p : ℕ → ℝ}
  {z : ι → ℂ} {u : ℂ}

def weighted (q : ℕ) (p : ℕ → ℝ) (z : ℂ) :=
  ∑ j ∈ range (q+1), term (ratio q j) z (p j) j * (1-z/q)^(q-j)

def poisson (p : ℕ → ℝ) (z : ℂ) := Complex.exp (-z) * entire p z

theorem entire_one (u : ℂ) : entire (fun _ ↦ 1) u = Complex.exp u := by
  rw [entire,Complex.exp_eq_exp_ℂ,← (NormedSpace.expSeries_div_hasSum_exp ℂ u).tsum_eq]
  apply tsum_congr
  intro j
  simp [term,flat,div_eq_inv_mul]

theorem pow_limit (hQ : Tendsto Q l atTop) (hz : Tendsto z l (𝓝 u)) :
    Tendsto (fun i ↦ (1-z i/(Q i:ℂ))^(Q i)) l (𝓝 (Complex.exp (-u))) := by
  have H := generator hQ (c := fun _ _ ↦ 1) (p := fun _ ↦ 1)
    (Eventually.of_forall fun _ _ _ ↦ ⟨zero_le_one,le_rfl⟩) (fun _ ↦ tendsto_const_nhds) hz.neg
  rw [entire_one] at H
  apply H.congr
  intro i
  rw [sub_eq_neg_add,← neg_div,add_pow]
  refine sum_congr rfl fun j _ ↦ ?_
  simp only [term,ratio,Complex.ofReal_div,Complex.ofReal_pow,Complex.ofReal_natCast,
    Complex.ofReal_one,mul_one,one_pow,div_pow]
  ring

theorem quotient (hQ : Tendsto Q l atTop) (hz : Tendsto z l (𝓝 u)) :
    Tendsto (fun i ↦ 1-z i/(Q i:ℂ)) l (𝓝 1) := by
  have hr := hz.norm.div_atTop ((tendsto_natCast_atTop_atTop (R := ℝ)).comp hQ)
  have ht : Tendsto (fun i ↦ z i / (Q i:ℂ)) l (𝓝 0) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    simpa [norm_div] using hr
  simpa only [sub_zero] using (tendsto_const_nhds (x := (1:ℂ))).sub ht

theorem weighted_limit (hQ : Tendsto Q l atTop)
    (hc : ∀ᶠ i in l, ∀ j ≤ Q i, c i j ∈ Set.Icc (0:ℝ) 1)
    (hp : ∀ j, Tendsto (fun i ↦ c i j) l (𝓝 (p j))) (hz : Tendsto z l (𝓝 u)) :
    Tendsto (fun i ↦ weighted (Q i) (c i) (z i)) l (𝓝 (poisson p u)) := by
  have hs := quotient hQ hz
  have ht := hz.div hs one_ne_zero
  rw [div_one] at ht
  apply ((pow_limit hQ hz).mul (generator hQ hc hp ht)).congr'
  filter_upwards [hs.eventually_ne one_ne_zero] with i hi
  rw [weighted,mul_sum]
  refine sum_congr rfl fun j hj ↦ ?_
  rw [pow_sub₀ _ hi (Nat.le_of_lt_succ (mem_range.mp hj)),term,term,Pi.div_apply,div_pow,div_eq_mul_inv (z i ^ j)]
  ring

end Laughlin.Rim
