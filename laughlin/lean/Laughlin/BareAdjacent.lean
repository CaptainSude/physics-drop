import Laughlin.VacantOrigin

/-! # The two unpinned gaps and a single adapted occupation basis -/
noncomputable section
namespace Laughlin.Transport.Assembly
open Chart MeasureTheory Sphere Orbital Finset Dynamics Braid Filter Real
open scoped RealInnerProductSpace Topology

attribute [local instance] Sample.normed Sample.inner Sample.finite
  Sample.measX Sample.measΘ Sample.probX Sample.probΘ

variable {N m : ℕ}

theorem Sample.single (U : Sample N m) (P : Vacancy.Rows U.T U.a) :
    Single U.T Vacancy.constant := by
  have L : Encoding U.T (spinIndex N m + 2) := U.L.degree.symm ▸ U.L
  exact Vacancy.from_origin U.T L U.medium.G P (U.rotate U.a 0)

/-- One occupation table at the spin origin for each size. In particular
no uniform estimate is required for the one-pin or two-pin operators. -/
structure Adjacent (m : ℕ) where
  start : ℕ
  system : ∀ N, start ≤ N → Sample N m
  rows : ∀ N h, Nonempty (Vacancy.Rows (system N h).T (system N h).a)

namespace Adjacent

def stock (U : Adjacent m) : Stock m Vacancy.constant where
  start := U.start
  system := U.system
  single N h := (U.system N h).single (U.rows N h).some

variable {r b : ℝ} {T : ℕ → ℝ}
  (U : Adjacent 2) (hr : 0 < r) (hb : r < b)
  (positive : ∀ᶠ N in atTop, 0 < T N)
  (clock : Tendsto (fun N : ℕ ↦ (N:ℝ)/T N) atTop (𝓝 0))

def x (U : Adjacent 2) (hr : 0 < r) (hb : r < b) := U.stock.exchanged hr hb
def y (U : Adjacent 2) (hr : 0 < r) (hb : r < b) := U.stock.controlled hr hb

include positive clock in
theorem accuracy :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ N : ℕ in atTop, 1/2 ≤ ‖U.y hr hb T N‖ ∧
      ‖U.x hr hb T N / U.y hr hb T N - Complex.exp (((π/3:ℝ):ℂ)*Complex.I)‖ ≤
        C * (N/T N + exp (-c * √N)) :=
  U.stock.accuracy hr hb positive clock

include positive clock in
theorem exchange :
    Tendsto (fun N ↦ U.x hr hb T N / U.y hr hb T N) atTop
      (𝓝 (Complex.exp (((π/3:ℝ):ℂ)*Complex.I))) :=
  U.stock.exchange hr hb positive clock

end Adjacent
end Laughlin.Transport.Assembly
