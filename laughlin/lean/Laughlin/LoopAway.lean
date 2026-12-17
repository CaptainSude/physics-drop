import Laughlin.Loop

/-! # A positive angular separation throughout a compact time interval -/
noncomputable section
namespace Laughlin.Braid
open Chart Filter MeasureTheory Finset Set Real
open scoped Topology ComplexConjugate
variable {m n N : ℕ} {z w : ℝ → Config m} {t r : ℝ}
namespace Loop
variable (P : Loop z)
include P

theorem minimum (i j : Fin m) : ∃ b : ℝ, 0 < b ∧ b ≤ 1 ∧
    ∀ t ∈ Icc (0:ℝ) 1, i ≠ j → b ≤ √(chord (z t i) (z t j)) := by
  by_cases he : i = j
  · exact ⟨1,zero_lt_one,le_rfl,fun _ _ h ↦ (h he).elim⟩
  let F (t : ℝ) := √(chord (z t i) (z t j))
  have hm k : Continuous (fun t ↦ metric (z t k)) :=
    continuous_const.add (Complex.continuous_normSq.comp (P.point k))
  have hc : Continuous F := ((Complex.continuous_normSq.comp
    ((P.point i).sub (P.point j))).div ((hm i).mul (hm j))
      (fun _ ↦ (mul_pos (metric_pos _) (metric_pos _)).ne')).sqrt
  obtain ⟨a,_,ha⟩ := isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.mpr zero_le_one)
    hc.continuousOn
  have hz := sub_ne_zero.mpr (fun h ↦ he (P.distinct a h))
  have hp : 0 < F a := sqrt_pos.mpr (div_pos (Complex.normSq_pos.mpr hz)
    (mul_pos (metric_pos _) (metric_pos _)))
  exact ⟨min (F a) 1,lt_min hp zero_lt_one,min_le_right ..,fun _ ht _ ↦
    (min_le_left ..).trans (ha ht)⟩

theorem spacing [NeZero m] : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧
    ∀ t ∈ Icc (0:ℝ) 1, ∀ i j, i ≠ j → δ ≤ √(chord (z t i) (z t j)) := by
  choose b hb using fun x : Fin m × Fin m ↦ P.minimum x.1 x.2
  obtain ⟨a,_,ha⟩ := exists_min_image univ b univ_nonempty
  exact ⟨b a,(hb a).1,(hb a).2.1,fun t ht i j hij ↦
    (ha (i,j) (mem_univ _)).trans ((hb _).2.2 t ht hij)⟩

end Loop
end Laughlin.Braid
