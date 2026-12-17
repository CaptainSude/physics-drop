import Laughlin.DampedIteration

/-! # Comparing two droplets at common flux -/
noncomputable section
namespace Laughlin.Droplet
open Rim Split Transport MeasureTheory Filter Real Chart Finset
open scoped Topology RealInnerProductSpace
attribute [local instance] Split.Lab.meas Split.Lab.normV Split.Lab.innerV Split.Lab.finV
  Split.Lab.normY Split.Lab.spaceY Split.Lab.normZ Split.Lab.spaceZ
  Split.Lab.normE Split.Lab.innerE Split.Lab.finE Split.Lab.finA
  Split.Lab.zeroA Split.Lab.obs Split.Lab.prob

structure Pool where
  C : ℝ
  K : ℝ
  r : ℝ
  labs : ∀ᶠ N in atTop, Nonempty (Split.Lab N C K r)

namespace Pool
variable (P : Pool)

def L := inverseCost P.K P.r
def g := gapSize P.L

theorem bounds : Split.Bounds P.L := Split.bounds P.labs
theorem large : 1 ≤ P.C := by
  obtain ⟨_,⟨D⟩⟩ := P.labs.exists
  exact D.O.large

theorem cost : 1 ≤ P.L := by
  obtain ⟨_,⟨D⟩⟩ := P.labs.exists
  exact D.cost

theorem positive : 0 < P.g := gapSize_pos P.cost

end Pool

theorem exists_pool (h : Split.Family) : Nonempty Pool := by
  obtain ⟨C,K,r,H⟩ := h
  exact ⟨⟨C,K,r,H⟩⟩

/-- The upper band fills at N. The lower band has n electrons.
The two bands live in the same Fock space. -/
structure Site (P : Pool) where
  N : ℕ
  n : ℕ
  nonempty : 1 ≤ n
  below : n ≤ N
  lab : Split.Lab N P.C P.K P.r

variable {P : Pool}

def large (P : Pool) : Filter (Site P) := comap Site.n atTop

theorem growing (P : Pool) : Tendsto Site.n (large P) atTop := tendsto_comap

theorem fills (P : Pool) : Tendsto Site.N (large P) atTop :=
  tendsto_atTop_mono (fun i ↦ i.below) (growing P)

theorem for_all_labs {p : Site P → Prop} (h : ∀ᶠ i in large P, p i) :
    ∀ᶠ n in atTop, ∀ hn : 1 ≤ n, ∀ᶠ N in atTop, ∀ hu : n ≤ N,
      ∀ D, p ⟨N,n,hn,hu,D⟩ := by
  obtain ⟨s,hs,he⟩ := h
  filter_upwards [hs] with n hn
  intro h'
  exact Eventually.of_forall (fun N hu D ↦ he (show (⟨N,n,h',hu,D⟩ : Site P) ∈ Site.n ⁻¹' s from hn))

namespace Site
variable (i : Site P)

def upper := i.lab.layers.band i.N le_rfl
def lower := i.lab.layers.band i.n i.below
def zone := near i.lab.O i.lab.p (√i.n/4)

theorem pos : 1 ≤ i.N := i.nonempty.trans i.below

theorem gap : i.lab.S.band P.g :=
  i.lab.sectors.generator.band (zero_lt_one.trans_le i.lab.cost) i.lab.gap

theorem full : i.upper.w ∈ i.lab.F := i.upper.ground le_rfl
theorem dilute : i.lower.w ∈ i.lab.F := i.lower.ground (cap_le i.below)

end Site

abbrev Vector (P : Pool) := ∀ i : Site P, i.lab.E
abbrev Field (P : Pool) := ∀ i : Site P, Op i.lab.E

def Local (x y : Vector P) :=
  ∀ ε > (0:ℝ), ∃ a : ℝ, ∀ᶠ i in large P, ∃ A : Op i.lab.E,
    Tame i.lab.O i.zone a A ∧ ‖A i.upper.w - x i‖ ≤ ε ∧ ‖A i.lower.w - y i‖ ≤ ε

end Laughlin.Droplet
