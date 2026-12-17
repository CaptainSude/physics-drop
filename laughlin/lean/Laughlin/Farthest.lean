import Laughlin.ProductChart

/-!
# Choosing the farthest tracer without making a tie-breaking convention

Strict sectors are disjoint, and weak sectors cover the space. Their
integrals agree because both open and closed cap formulas agree.
-/
noncomputable section
open MeasureTheory Finset
open scoped ENNReal
namespace Laughlin.Tracer.Six

variable {n : ℕ} {S : Type*}

def compareRadius (strict : Bool) (r s : ℝ) : Prop :=
  if strict then r < s else r ≤ s

def sector (strict : Bool) (h : S → ℝ) (i : Fin (n+1)) :=
  {y : Fin (n+1) → S | ∀ j, j ≠ i → compareRadius strict (h (y j)) (h (y i))}

def Symmetric {Y : Type*} (F : (Fin n → S) → Y) :=
  ∀ x (e : Equiv.Perm (Fin n)), F (x ∘ e) = F x

theorem sector_cons (strict : Bool) (h : S → ℝ) (v : S) (x : Fin n → S) :
    Fin.cons v x ∈ sector strict h 0 ↔ ∀ j, compareRadius strict (h (x j)) (h v) := by
  simp [sector, Fin.forall_fin_succ]

theorem sector_perm (strict : Bool) (h : S → ℝ) (e : Equiv.Perm (Fin (n+1)))
    (i : Fin (n+1)) (x : Fin (n+1) → S) :
    x ∘ e ∈ sector strict h i ↔ x ∈ sector strict h (e i) := by
  constructor
  · intro hx j hj
    obtain ⟨k,rfl⟩ := e.surjective j
    exact hx k (fun hk ↦ hj (congrArg e hk))
  · exact fun hx j hj ↦ hx (e j) (fun hji ↦ hj (e.injective hji))

theorem strict_sum (h : S → ℝ) (f : (Fin (n+1) → S) → ℝ≥0∞) (x : Fin (n+1) → S) :
    (∑ i, (sector true h i).indicator f x) ≤ f x := by
  by_cases hm : ∃ i, x ∈ sector true h i
  · obtain ⟨i,hi⟩ := hm
    rw [sum_eq_single_of_mem i (mem_univ i), Set.indicator_of_mem hi]
    intro j _ hj
    apply Set.indicator_of_notMem
    intro hx
    exact lt_asymm (show h (x j) < h (x i) from hi j hj)
      (show h (x i) < h (x j) from hx i hj.symm)
  · push Not at hm
    rw [sum_eq_zero fun i _ ↦ Set.indicator_of_notMem (hm i) _]
    exact zero_le _

theorem weak_sum (h : S → ℝ) (f : (Fin (n+1) → S) → ℝ≥0∞) (x : Fin (n+1) → S) :
    f x ≤ ∑ i, (sector false h i).indicator f x := by
  obtain ⟨i,hi,hm⟩ := exists_max_image univ (fun k ↦ h (x k)) univ_nonempty
  have he : x ∈ sector false h i := fun j _ ↦ hm j (mem_univ _)
  refine le_trans ?_ (single_le_sum (f := fun k ↦ (sector false h k).indicator f x)
    (fun _ _ ↦ zero_le _) hi)
  exact (Set.indicator_of_mem he _).ge

variable [MeasurableSpace S] {ν : Measure S} {h : S → ℝ}
  {f : (Fin (n+1) → S) → ℝ≥0∞}

theorem sector_meas (hh : Measurable h) (strict : Bool) (i : Fin (n+1)) :
    MeasurableSet (sector strict h i) := by
  rw [sector,Set.setOf_forall]
  apply MeasurableSet.iInter
  intro j
  by_cases hj : j = i
  · simp [hj]
  simp only [hj,ne_eq,not_false_eq_true,true_implies]
  cases strict
  · exact measurableSet_le (hh.comp (measurable_pi_apply _)) (hh.comp (measurable_pi_apply _))
  · exact measurableSet_lt (hh.comp (measurable_pi_apply _)) (hh.comp (measurable_pi_apply _))

variable [IsProbabilityMeasure ν]

theorem equiv_reindex (e : Equiv.Perm (Fin n)) :
    MeasurePreserving (fun y ↦ y ∘ e) (configMeasure ν n) (configMeasure ν n) := by
  have hp := measurePreserving_piCongrLeft (fun _ : Fin n ↦ ν) e.symm
  have he : (⇑(MeasurableEquiv.piCongrLeft (fun _ : Fin n ↦ S) e.symm)) =
      (fun y ↦ y ∘ e) := by
    ext y i
    have h := Equiv.piCongrLeft_apply_apply (fun _ ↦ S) e.symm y (e i)
    rw [Equiv.symm_apply_apply] at h
    exact h
  rw [he] at hp
  exact hp

theorem sector_total (hh : Measurable h) (hf : Measurable f) (hs : Symmetric f)
    (strict : Bool) :
    (∫⁻ x, ∑ i, (sector strict h i).indicator f x ∂configMeasure ν (n+1)) =
      (n+1 : ℝ≥0∞) * ∫⁻ x, (sector strict h 0).indicator f x ∂configMeasure ν (n+1) := by
  have hmeas := fun i : Fin (n+1) ↦ hf.indicator (sector_meas hh strict i)
  have hv (i : Fin (n+1)) :
      (∫⁻ x, (sector strict h i).indicator f x ∂configMeasure ν (n+1)) =
      ∫⁻ x, (sector strict h 0).indicator f x ∂configMeasure ν (n+1) := by
    let e := Equiv.swap (0:Fin (n+1)) i
    rw [← (equiv_reindex (ν := ν) e).lintegral_comp (hmeas 0)]
    apply lintegral_congr; intro x
    have he : x ∘ e ∈ sector strict h 0 ↔ x ∈ sector strict h i := by
      rw [sector_perm]; simp [e]
    by_cases hx : x ∈ sector strict h i
    · rw [Set.indicator_of_mem hx, Set.indicator_of_mem (he.mpr hx), hs x e]
    · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem (mt he.mp hx)]
  rw [lintegral_finset_sum _ (fun i _ ↦ hmeas i)]
  simp_rw [hv]
  simp [nsmul_eq_mul]

theorem farthest {B : ℝ≥0∞}
    (hh : Measurable h) (hf : Measurable f) (hs : Symmetric f)
    (hb : ∀ strict,
      (∫⁻ x, (sector strict h 0).indicator f x ∂configMeasure ν (n+1)) = B) :
    (∫⁻ x, f x ∂configMeasure ν (n+1)) = (n+1 : ℝ≥0∞)*B := by
  have hi (s) := sector_total (ν := ν) hh hf hs s
  apply le_antisymm
  · rw [← hb false, ← hi false]
    exact lintegral_mono (weak_sum _ _)
  · rw [← hb true, ← hi true]
    exact lintegral_mono (strict_sum _ _)

end Laughlin.Tracer.Six

