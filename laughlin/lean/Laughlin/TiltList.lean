import Laughlin.TiltInputs

/-! # Combining the logarithms of any fixed list of holes -/
noncomputable section
namespace Laughlin.Swap
open MeasureTheory Real Finset Filter
open scoped Topology
variable {Ω : Type*} [MeasurableSpace Ω] {μ ν : Measure Ω}
  [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  {a b c d r s t u v K M ε δ : ℝ} {n m j k : ℕ}
  {f g h : Ω → ℝ} {F G : Ω × Ω → ℝ}
  {L R : Ω → Ω → Prop}

variable {Y A B : Fin m → Ω → ℝ}
omit [IsProbabilityMeasure μ]

theorem largest (hm : 1 ≤ m) (f : Fin m → ℝ) :
    ∃ i, 2*|∑ j, f j| ≤ 2*m*|f i| := by
  have hu : (univ : Finset (Fin m)).Nonempty := ⟨⟨0,hm⟩,mem_univ _⟩
  obtain ⟨i,_,hi⟩ := exists_max_image univ (fun j ↦ |f j|) hu
  refine ⟨i,?_⟩
  have hh := (abs_sum_le_sum_abs f univ).trans (sum_le_sum hi)
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at hh
  linarith only [hh]

theorem many (hm : 1 ≤ m) (hy : ∀ i, Measurable (Y i))
    (hh : ∀ i, Envelope μ M (fun x ↦ 2*m*|Y i x|)) :
    Moment μ (m*M) (fun x ↦ ∑ i, Y i x) := by
  let G i x := exp (2*m*|Y i x|)
  let H x := exp (2*|∑ i, Y i x|)
  have he (x) : H x ≤ ∑ i, G i x := by
    obtain ⟨i,hi⟩ := largest hm (fun i ↦ Y i x)
    apply (exp_le_exp.mpr hi).trans
    exact single_le_sum (f := fun j ↦ G j x) (fun j _ ↦ (exp_pos _).le) (mem_univ i)
  have hd : Measurable (fun x ↦ ∑ i, Y i x) := Finset.measurable_sum _ (fun _ _ ↦ hy _)
  have ht (i) (_ : i ∈ univ) : Integrable (G i) μ := (hh i).int
  have hi := integrable_finset_sum univ ht
  have hf : Integrable H μ := hi.mono'
    (measurable_const.mul (continuous_abs.measurable.comp hd)).exp.aestronglyMeasurable
    (Eventually.of_forall fun x ↦ by
      rw [Real.norm_eq_abs,abs_of_pos (show 0 < H x from exp_pos _)]; exact he x)
  refine ⟨hd,hf,(integral_mono hf hi he).trans ?_⟩
  rw [integral_finset_sum _ ht]
  apply (sum_le_sum (fun i _ ↦ (hh i).bound)).trans_eq
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]

/-- A_i is the regularized potential minus a fixed smooth background.
B_i restores that background. Multiplicities are included in the
statistics. The two fixed Laplace parameters are 4m and -4m. -/
theorem from_log_estimates (hm : 1 ≤ m)
    (h : ∀ i, TwoSided μ (2*(2*m)) M (A i))
    (l : ∀ i, TwoSided μ (2*(2*m)) M (B i)) :
    Moment μ (m*((M+M)+(M+M))) (fun x ↦ ∑ i, (A i x+B i x)) :=
  many (Y := fun i x ↦ A i x+B i x) hm (fun i ↦ (h i).meas.add (l i).meas)
    (fun i ↦ (h i).join (l i) (by positivity))

end Laughlin.Swap

