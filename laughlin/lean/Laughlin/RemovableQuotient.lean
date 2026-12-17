import Laughlin.ExcessFlux
import Mathlib.Topology.Algebra.Polynomial

/-!
# Removing collisions in the quotient by the Laughlin section

With all but one electron fixed we have a polynomial. At a multiple
collision use a fresh interpolation grid in one variable. Its nodes
avoid the limiting electron and tracer positions. Induct on the
number of moving variables.
-/
noncomputable section
namespace Laughlin.Chart
open Polynomial Function Finset Filter
open scoped Topology

variable {q n m : ℕ} {a : Config m} {V : Config n → ℂ}

theorem grid (q : ℕ) (x : Config n) (a : Config m) :
    ∃ z : Config (q+1), Injective z ∧ ∀ i, z i ∉ Set.range x ∧ z i ∉ Set.range a := by
  let T := (Set.range x ∪ Set.range a)ᶜ
  have ht : T.Infinite := ((Set.finite_range _).union (Set.finite_range _)).infinite_compl
  let f := Set.Infinite.natEmbedding T ht
  refine ⟨fun i ↦ (f i.val).val,fun _ _ he ↦ Fin.ext (f.injective (Subtype.ext he)),?_⟩
  intro i
  exact ⟨fun h ↦ (f i.val).property (Or.inl h),fun h ↦ (f i.val).property (Or.inr h)⟩

theorem Extra.limit (h : Extra a q V) {ι : Type*} (l : Filter ι)
    (s : Finset (Fin n)) (x : Config n) :
    ∃ c : ℂ, ∀ y : ι → Config n, Tendsto y l (𝓝 x) →
    (∀ᶠ t in l, regular a (y t)) →
    (∀ t i, i ∉ s → y t i = x i) →
    Tendsto (fun t ↦ V (y t) / wave a (y t)) l (𝓝 c) := by
  classical
  induction s using Finset.induction_on generalizing x with
  | empty =>
    refine ⟨V x / wave a x,?_⟩
    intro y _ _ hy
    have he : y = fun _ ↦ x := funext fun t ↦ funext fun i ↦ hy t i (by simp)
    rw [he]; exact tendsto_const_nhds
  | @insert i s _ ih =>
    obtain ⟨z,hz,hd⟩ := grid q x a
    choose c hc using fun j ↦ ih (update x i (z j))
    refine ⟨∑ j, c j * (Lagrange.basis univ z j).eval (x i),?_⟩
    intro y hy hu he
    have hs : ∀ᶠ t in l, ∀ j, regular a (update (y t) i (z j)) := by
      apply eventually_all.mpr
      intro j
      have hv : ∀ᶠ t in l, ∀ k, y t k ≠ z j := eventually_all.mpr fun k ↦
        (tendsto_pi_nhds.mp hy k).eventually_ne (fun e ↦ (hd j).1 ⟨k,e⟩)
      filter_upwards [hu,hv] with t ht hf
      exact ht.update_fresh _ (fun ⟨k,hk⟩ ↦ hf k hk) (hd j).2
    have H (j) : Tendsto (fun t ↦ V (update (y t) i (z j)) /
        wave a (update (y t) i (z j))) l (𝓝 (c j)) := by
      apply hc j (fun t ↦ update (y t) i (z j)) _ (hs.mono fun _ ht ↦ ht j)
      · intro t k hk
        by_cases hki : k = i
        · subst k; simp
        rw [update_of_ne hki,update_of_ne hki,he t k (by simp [hki,hk])]
      apply tendsto_pi_nhds.mpr
      intro k
      by_cases hki : k = i
      · subst k; simp; exact tendsto_const_nhds
      simp only [update_of_ne hki]
      exact tendsto_pi_nhds.mp hy k
    have ht := tendsto_finset_sum univ fun j _ ↦
      (H j).mul ((Lagrange.basis univ z j).continuousAt.tendsto.comp (tendsto_pi_nhds.mp hy i))
    apply ht.congr'
    filter_upwards [hu,hs] with t ht' hs'
    exact (h.interpolate ht' i z hz hs').symm

end Laughlin.Chart
