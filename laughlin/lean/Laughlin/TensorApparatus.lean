import Laughlin.TensorSpectrum

/-! # One Fock representation for the clean pin experiment -/
noncomputable section
namespace Laughlin.Transport.Orbital
open MeasureTheory Sphere Finset Real
open scoped ComplexConjugate Topology
variable {k q : ℕ} {z w : ℂ}
  {X Θ : Type*} [MeasurableSpace X] [MeasurableSpace Θ] {μ : Measure X}
  {d : X → X → ℝ} {ν : Measure Θ} {R : Angle ν} {B : Axes μ d R} {a x y : X}
open scoped RealInnerProductSpace
variable {E α I : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Fintype α] [Zero α] {H : E → ℝ} {F : Submodule ℝ E}
  {S : Resolution α H F} {U : Flow S} {A D : Op E}
variable {β : Type*} [Fintype β] [Zero β] {n m : ℕ} {p : Fin m → X} {K : ℝ}

/-- Finite spin representation, the electronic input, two ordinary
spectral decompositions, and a particle-number sector. The pair
resolution is needed only for the unpinned system. -/
structure Data (E α β : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Fintype α] [Zero α] [Fintype β] [Zero β]
    (B : Axes μ d R) (a : X) (p : Fin m → X) (n : ℕ) (K : ℝ) where
  large : 3 ≤ n
  count : m ≤ n+2
  T : Fields E B a (spinIndex n m)
  M : Electronic E (Fin m) K
  free : Resolution α M.H M.Z
  pinned : Resolution β (M.energy univ) (M.survivors univ)
  U : Flow free
  V : Flow pinned
  hu : U.J = T.J
  hv : V.J = T.J
  unpinned : hamiltonian free = T.interaction
  form : ∀ u, ⟪u,hamiltonian free u⟫ = M.H u
  total : ∀ u, ⟪u,hamiltonian pinned u⟫ = M.energy univ u
  identify : ∀ i, T.down (p i) = lower M i
  sector : Sector (M.survivors univ) n m
  stable : ∀ u ∈ sector.space, T.J u ∈ sector.space
  number : ∀ x y w, w ∈ sector.space → T.up x (T.down y w) ∈ sector.space
  imaginary : sector.iw = T.J sector.w

namespace Data
variable (G : Data E α β B a p n K)

theorem initial : hamiltonian G.free = G.T.withPins p 0 := by
  rw [Fields.withPins,zero_smul,add_zero,G.unpinned]

theorem final : hamiltonian G.pinned = G.T.withPins p 1 := by
  rw [Fields.withPins,one_smul,← G.unpinned]
  exact G.T.combined G.free G.pinned G.form G.total G.identify

theorem create (i : Fin m) : G.T.up (p i) = Transport.raise G.M i := by
  ext v
  apply ext_inner_left ℝ
  intro u
  rw [← G.T.conjugate,G.identify]
  exact G.M.adj i u v

def apparatus : Apparatus E α β (Label X) μ d p n K where
  large := G.large
  count := G.count
  sphere := B.area
  M := G.M
  free := G.free
  pinned := G.pinned
  sector := G.sector
  bulk := G.T.system G.U G.hu p 0 G.initial
  total := G.T.system G.V G.hv p 1 G.final
  c := atPoint false false
  b := atPoint true false
  centerC _ := rfl
  centerB _ := rfl
  adj := G.T.conjugate
  car := G.T.anti
  cPin := G.identify
  freeC := G.identify
  freeB := G.create
  freeLocC _ := rfl
  freeLocB _ := rfl
  number := G.number
  number2 := G.T.number G.stable G.number
  imaginary := G.imaginary.trans (congrArg (fun M : Op E ↦ M G.sector.w) G.hv.symm)
  pinTerm _ := rfl
  same _ := rfl

end Data
end Laughlin.Transport.Orbital
