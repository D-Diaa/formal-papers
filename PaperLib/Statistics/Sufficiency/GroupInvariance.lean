module

public import PaperLib.Statistics.LinearModel.OrthogonalProjection
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Algebra.Group.Action.Defs

import Mathlib.MeasureTheory.Measure.Map
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Parametric Identifiability, Group Invariance, and Maximal Invariants

Foundational framework for parametric identifiability, generic (almost-everywhere) identifiability,
moment-based identifiability bridges, group-invariant statistics and maximal invariants, and the
subspace location-scale and location (shift) groups acting on linear-model sample spaces.

## Main declarations

- `Statistics.IsIdentifiedAt`, `Statistics.IsIdentifiedOn`, `Statistics.IsGenericallyIdentifiedOn`:
  pointwise, uniform, and almost-everywhere parametric identifiability on a parameter set `Θ_I`.
- `Statistics.IsIdentifiedFromMomentAt`, `Statistics.IsIdentifiedFromMomentOn`,
  `Statistics.IsGenericallyIdentifiedFromMomentOn`,
  `Statistics.IsIdentifiedAt.of_isIdentifiedFromMomentAt`,
  `Statistics.IsIdentifiedOn.of_isIdentifiedFromMomentOn`,
  `Statistics.IsGenericallyIdentifiedOn.of_isGenericallyIdentifiedFromMomentOn`:
  identifiability from a moment or functional mapping `m : Θ → M` and transfer to the full
  sampling family `P : Θ → Measure Y`.
- `Statistics.IsGroupInvariantStatistic`, `Statistics.IsMaximalInvariant`,
  `Statistics.IsMaximalInvariant.orbit_eq_iff`,
  `Statistics.IsMaximalInvariant.exists_factor_of_isGroupInvariantStatistic`,
  `Statistics.IsMaximalInvariant.exists_measurable_factor_of_section`:
  group-invariant statistics, maximal invariants, orbit equivalence, and factorization of every
  invariant statistic through a maximal invariant.
- `Statistics.IsGroupInvariantModel`, `Statistics.IsGroupInvariantExpectation`,
  `Statistics.not_isIdentifiedFrom_invariantStatistic_of_maximalInvariant_law_eq`,
  `Statistics.not_isIdentifiedFrom_invariantStatistic_of_section`:
  group invariance of parametric models and expectations, and non-identifiability from invariant
  statistics whenever two distinct parameters induce the same distribution of a maximal invariant.
- `Statistics.SubspaceLocationScale`, `Statistics.SubspaceShift`,
  `Statistics.toSubspaceLocationScale`, `Statistics.toSubspaceLocationScale_injective`,
  `Statistics.locationScaleAction`, `Statistics.shiftAction`, `Statistics.DesignSpace`,
  `Statistics.locationScaleMeasEquiv`, `Statistics.shiftMeasEquiv`,
  `Statistics.normalizedAnnihilator`, `Statistics.isMaximalInvariant_annihilator_shift`,
  `Statistics.isMaximalInvariant_normalized_annihilator_locationScale`,
  `Statistics.exists_maximalInvariant_annihilator_of_injective`:
  the subspace location-scale group $\mathcal{G}_X$ and location subgroup $\mathcal{G}_X^1$, their
  measurable actions on $\mathbb{R}^{\iota}$, and maximal invariants $C y$ and $\|C y\|_2^{-1} C y$
  for any annihilator matrix $C$ with $C X = 0$ and $\ker(C) \subseteq \mathrm{ran}(X)$.
- `Statistics.isMaximalInvariant_finThreeTwo_annihilator_shift`,
  `Statistics.isMaximalInvariant_finThreeTwo_normalizedAnnihilator`,
  `Statistics.finThreeTwo_invariantStatistic_not_identified_witness`:
  concrete non-degenerate $\mathrm{Fin}\,3 \times \mathrm{Fin}\,2$ linear-regression witnesses.
-/

public section

open MeasureTheory Set
open scoped Matrix

namespace Statistics

/-! ### 1. Parametric Identifiability and Moment-Identifiability Bridges -/

section Identifiability

/-- A parameter value `θ₀` is *identified* at `θ₀` within `Θ_I` by the parametric family
`P : Θ → Measure Y` if `θ₀ ∈ Θ_I` and no distinct parameter `θ₁ ∈ Θ_I` induces the same
sampling distribution `P θ₁ = P θ₀`. -/
def IsIdentifiedAt {Θ Y : Type*} [MeasurableSpace Y]
    (P : Θ → Measure Y) (Θ_I : Set Θ) (θ₀ : Θ) : Prop :=
  θ₀ ∈ Θ_I ∧ ∀ θ₁ ∈ Θ_I, P θ₁ = P θ₀ → θ₁ = θ₀

/-- Definitional unfolding of `IsIdentifiedAt`. -/
theorem isIdentifiedAt_def {Θ Y : Type*} [MeasurableSpace Y]
    (P : Θ → Measure Y) (Θ_I : Set Θ) (θ₀ : Θ) :
    IsIdentifiedAt P Θ_I θ₀ ↔ θ₀ ∈ Θ_I ∧ ∀ θ₁ ∈ Θ_I, P θ₁ = P θ₀ → θ₁ = θ₀ :=
  Iff.rfl

/-- Characterization of `IsIdentifiedAt`. -/
@[simp]
theorem isIdentifiedAt_iff {Θ Y : Type*} [MeasurableSpace Y]
    {P : Θ → Measure Y} {Θ_I : Set Θ} {θ₀ : Θ} :
    IsIdentifiedAt P Θ_I θ₀ ↔ θ₀ ∈ Θ_I ∧ ∀ θ₁ ∈ Θ_I, P θ₁ = P θ₀ → θ₁ = θ₀ :=
  Iff.rfl

/-- Membership in `Θ_I` extracted from `IsIdentifiedAt P Θ_I θ₀`. -/
theorem IsIdentifiedAt.mem {Θ Y : Type*} [MeasurableSpace Y]
    {P : Θ → Measure Y} {Θ_I : Set Θ} {θ₀ : Θ} (h : IsIdentifiedAt P Θ_I θ₀) :
    θ₀ ∈ Θ_I :=
  h.1

/-- Uniqueness of parameters in `Θ_I` inducing `P θ₀`. -/
theorem IsIdentifiedAt.eq_of_eq {Θ Y : Type*} [MeasurableSpace Y]
    {P : Θ → Measure Y} {Θ_I : Set Θ} {θ₀ θ₁ : Θ}
    (h : IsIdentifiedAt P Θ_I θ₀) (hθ₁ : θ₁ ∈ Θ_I) (hP : P θ₁ = P θ₀) :
    θ₁ = θ₀ :=
  h.2 θ₁ hθ₁ hP

/-- Pointwise identifiability restricts monotonically to any subset containing `θ₀`. -/
theorem IsIdentifiedAt.mono {Θ Y : Type*} [MeasurableSpace Y]
    {P : Θ → Measure Y} {Θ_I Θ_J : Set Θ} {θ₀ : Θ}
    (hsub : Θ_J ⊆ Θ_I) (hθ₀ : θ₀ ∈ Θ_J) (h : IsIdentifiedAt P Θ_I θ₀) :
    IsIdentifiedAt P Θ_J θ₀ :=
  ⟨hθ₀, fun θ₁ hθ₁ hP ↦ h.2 θ₁ (hsub hθ₁) hP⟩

/-- A parametric family `P : Θ → Measure Y` is *identified on* `Θ_I` if it is identified at
every `θ ∈ Θ_I`. -/
def IsIdentifiedOn {Θ Y : Type*} [MeasurableSpace Y]
    (P : Θ → Measure Y) (Θ_I : Set Θ) : Prop :=
  ∀ θ ∈ Θ_I, IsIdentifiedAt P Θ_I θ

/-- Definitional unfolding of `IsIdentifiedOn`. -/
theorem isIdentifiedOn_def {Θ Y : Type*} [MeasurableSpace Y]
    (P : Θ → Measure Y) (Θ_I : Set Θ) :
    IsIdentifiedOn P Θ_I ↔ ∀ θ ∈ Θ_I, IsIdentifiedAt P Θ_I θ :=
  Iff.rfl

/-- Characterization of `IsIdentifiedOn`. -/
@[simp]
theorem isIdentifiedOn_iff {Θ Y : Type*} [MeasurableSpace Y]
    {P : Θ → Measure Y} {Θ_I : Set Θ} :
    IsIdentifiedOn P Θ_I ↔ ∀ θ ∈ Θ_I, IsIdentifiedAt P Θ_I θ :=
  Iff.rfl

/-- Extract pointwise identifiability at `θ ∈ Θ_I` from `IsIdentifiedOn P Θ_I`. -/
theorem IsIdentifiedOn.isIdentifiedAt {Θ Y : Type*} [MeasurableSpace Y]
    {P : Θ → Measure Y} {Θ_I : Set Θ} (h : IsIdentifiedOn P Θ_I) {θ : Θ} (hθ : θ ∈ Θ_I) :
    IsIdentifiedAt P Θ_I θ :=
  h θ hθ

/-- Uniform identifiability on `Θ_I` is equivalent to injectivity of `P` on `Θ_I`. -/
theorem IsIdentifiedOn.injOn {Θ Y : Type*} [MeasurableSpace Y]
    {P : Θ → Measure Y} {Θ_I : Set Θ} (h : IsIdentifiedOn P Θ_I) :
    Set.InjOn P Θ_I :=
  fun _ hθ₁ θ₂ hθ₂ hP ↦ (h θ₂ hθ₂).2 _ hθ₁ hP

/-- Uniform identifiability on `Θ_I` restricts monotonically to any subset `Θ_J ⊆ Θ_I`. -/
theorem IsIdentifiedOn.mono {Θ Y : Type*} [MeasurableSpace Y]
    {P : Θ → Measure Y} {Θ_I Θ_J : Set Θ}
    (hsub : Θ_J ⊆ Θ_I) (h : IsIdentifiedOn P Θ_I) :
    IsIdentifiedOn P Θ_J :=
  fun θ hθ ↦ (h θ (hsub hθ)).mono hsub hθ

/-- A parametric family `P : Θ → Measure E` is *generically identified on* `Θ_I` with respect to
a prior or reference measure `μ : Measure Θ` if `IsIdentifiedAt P Θ_I θ` holds for
`μ.restrict Θ_I`-almost every `θ`. -/
def IsGenericallyIdentifiedOn {Θ E : Type*} [MeasurableSpace E] [MeasurableSpace Θ]
    (μ : Measure Θ) (P : Θ → Measure E) (Θ_I : Set Θ) : Prop :=
  ∀ᵐ θ ∂μ.restrict Θ_I, IsIdentifiedAt P Θ_I θ

/-- Definitional unfolding of `IsGenericallyIdentifiedOn`. -/
theorem isGenericallyIdentifiedOn_def {Θ E : Type*} [MeasurableSpace E] [MeasurableSpace Θ]
    (μ : Measure Θ) (P : Θ → Measure E) (Θ_I : Set Θ) :
    IsGenericallyIdentifiedOn μ P Θ_I ↔ ∀ᵐ θ ∂μ.restrict Θ_I, IsIdentifiedAt P Θ_I θ :=
  Iff.rfl

/-- Characterization of `IsGenericallyIdentifiedOn`. -/
@[simp]
theorem isGenericallyIdentifiedOn_iff {Θ E : Type*} [MeasurableSpace E] [MeasurableSpace Θ]
    {μ : Measure Θ} {P : Θ → Measure E} {Θ_I : Set Θ} :
    IsGenericallyIdentifiedOn μ P Θ_I ↔ ∀ᵐ θ ∂μ.restrict Θ_I, IsIdentifiedAt P Θ_I θ :=
  Iff.rfl

/-- Uniform identifiability on a measurable set `Θ_I` implies generic identifiability with respect
to any measure `μ`. -/
theorem isGenericallyIdentifiedOn_of_isIdentifiedOn {Θ E : Type*}
    [MeasurableSpace E] [MeasurableSpace Θ]
    {μ : Measure Θ} {P : Θ → Measure E} {Θ_I : Set Θ}
    (hΘ : MeasurableSet Θ_I) (h : IsIdentifiedOn P Θ_I) :
    IsGenericallyIdentifiedOn μ P Θ_I :=
  ae_restrict_of_forall_mem hΘ h

/-- A parameter value `θ₀` is *identified from a moment or functional mapping* `m : Θ → M` at
`θ₀` within `Θ_I` if `θ₀ ∈ Θ_I` and `m θ₁ = m θ₀` forces `θ₁ = θ₀` for all `θ₁ ∈ Θ_I`. -/
def IsIdentifiedFromMomentAt {Θ M : Type*}
    (m : Θ → M) (Θ_I : Set Θ) (θ₀ : Θ) : Prop :=
  θ₀ ∈ Θ_I ∧ ∀ θ₁ ∈ Θ_I, m θ₁ = m θ₀ → θ₁ = θ₀

/-- Definitional unfolding of `IsIdentifiedFromMomentAt`. -/
theorem isIdentifiedFromMomentAt_def {Θ M : Type*}
    (m : Θ → M) (Θ_I : Set Θ) (θ₀ : Θ) :
    IsIdentifiedFromMomentAt m Θ_I θ₀ ↔ θ₀ ∈ Θ_I ∧ ∀ θ₁ ∈ Θ_I, m θ₁ = m θ₀ → θ₁ = θ₀ :=
  Iff.rfl

/-- Characterization of `IsIdentifiedFromMomentAt`. -/
@[simp]
theorem isIdentifiedFromMomentAt_iff {Θ M : Type*}
    {m : Θ → M} {Θ_I : Set Θ} {θ₀ : Θ} :
    IsIdentifiedFromMomentAt m Θ_I θ₀ ↔ θ₀ ∈ Θ_I ∧ ∀ θ₁ ∈ Θ_I, m θ₁ = m θ₀ → θ₁ = θ₀ :=
  Iff.rfl

/-- A moment or functional mapping `m : Θ → M` *identifies* `Θ_I` if it is identified at every
`θ ∈ Θ_I`. -/
def IsIdentifiedFromMomentOn {Θ M : Type*}
    (m : Θ → M) (Θ_I : Set Θ) : Prop :=
  ∀ θ ∈ Θ_I, IsIdentifiedFromMomentAt m Θ_I θ

/-- Definitional unfolding of `IsIdentifiedFromMomentOn`. -/
theorem isIdentifiedFromMomentOn_def {Θ M : Type*}
    (m : Θ → M) (Θ_I : Set Θ) :
    IsIdentifiedFromMomentOn m Θ_I ↔ ∀ θ ∈ Θ_I, IsIdentifiedFromMomentAt m Θ_I θ :=
  Iff.rfl

/-- Characterization of `IsIdentifiedFromMomentOn`. -/
@[simp]
theorem isIdentifiedFromMomentOn_iff {Θ M : Type*}
    {m : Θ → M} {Θ_I : Set Θ} :
    IsIdentifiedFromMomentOn m Θ_I ↔ ∀ θ ∈ Θ_I, IsIdentifiedFromMomentAt m Θ_I θ :=
  Iff.rfl

/-- Moment identifiability on `Θ_I` restricts monotonically to any subset `Θ_J ⊆ Θ_I`. -/
theorem IsIdentifiedFromMomentOn.mono {Θ M : Type*}
    {m : Θ → M} {Θ_I Θ_J : Set Θ}
    (hsub : Θ_J ⊆ Θ_I) (h : IsIdentifiedFromMomentOn m Θ_I) :
    IsIdentifiedFromMomentOn m Θ_J :=
  fun θ hθ ↦ ⟨hθ, fun θ₁ hθ₁ hm ↦ (h θ (hsub hθ)).2 θ₁ (hsub hθ₁) hm⟩

/-- A moment mapping `m : Θ → M` *generically identifies* `Θ_I` with respect to `μ` if
`IsIdentifiedFromMomentAt m Θ_I θ` holds for `μ.restrict Θ_I`-almost every `θ`. -/
def IsGenericallyIdentifiedFromMomentOn {Θ M : Type*} [MeasurableSpace Θ]
    (μ : Measure Θ) (m : Θ → M) (Θ_I : Set Θ) : Prop :=
  ∀ᵐ θ ∂μ.restrict Θ_I, IsIdentifiedFromMomentAt m Θ_I θ

/-- Definitional unfolding of `IsGenericallyIdentifiedFromMomentOn`. -/
theorem isGenericallyIdentifiedFromMomentOn_def {Θ M : Type*} [MeasurableSpace Θ]
    (μ : Measure Θ) (m : Θ → M) (Θ_I : Set Θ) :
    IsGenericallyIdentifiedFromMomentOn μ m Θ_I ↔
      ∀ᵐ θ ∂μ.restrict Θ_I, IsIdentifiedFromMomentAt m Θ_I θ :=
  Iff.rfl

/-- Characterization of `IsGenericallyIdentifiedFromMomentOn`. -/
@[simp]
theorem isGenericallyIdentifiedFromMomentOn_iff {Θ M : Type*} [MeasurableSpace Θ]
    {μ : Measure Θ} {m : Θ → M} {Θ_I : Set Θ} :
    IsGenericallyIdentifiedFromMomentOn μ m Θ_I ↔
      ∀ᵐ θ ∂μ.restrict Θ_I, IsIdentifiedFromMomentAt m Θ_I θ :=
  Iff.rfl

/-- If `m θ = φ (P θ)` on `Θ_I` for a functional `φ : Measure Y → M`, pointwise identification
from `m` at `θ₀` implies pointwise identification from the distribution family `P` at `θ₀`. -/
theorem IsIdentifiedAt.of_isIdentifiedFromMomentAt {Θ Y M : Type*} [MeasurableSpace Y]
    {P : Θ → Measure Y} {m : Θ → M} {Θ_I : Set Θ} {θ₀ : Θ}
    (φ : Measure Y → M) (hφ : ∀ θ ∈ Θ_I, m θ = φ (P θ))
    (hm : IsIdentifiedFromMomentAt m Θ_I θ₀) :
    IsIdentifiedAt P Θ_I θ₀ :=
  ⟨hm.1, fun θ₁ hθ₁ hP ↦ hm.2 θ₁ hθ₁ (by rw [hφ θ₁ hθ₁, hφ θ₀ hm.1, hP])⟩

/-- If `m θ = φ (P θ)` on `Θ_I`, uniform identification from `m` implies uniform identification
from `P`. -/
theorem IsIdentifiedOn.of_isIdentifiedFromMomentOn {Θ Y M : Type*} [MeasurableSpace Y]
    {P : Θ → Measure Y} {m : Θ → M} {Θ_I : Set Θ}
    (φ : Measure Y → M) (hφ : ∀ θ ∈ Θ_I, m θ = φ (P θ))
    (hm : IsIdentifiedFromMomentOn m Θ_I) :
    IsIdentifiedOn P Θ_I :=
  fun θ hθ ↦ IsIdentifiedAt.of_isIdentifiedFromMomentAt φ hφ (hm θ hθ)

/-- If `m θ = φ (P θ)` on `Θ_I`, generic identification from `m` implies generic identification
from `P`. -/
theorem IsGenericallyIdentifiedOn.of_isGenericallyIdentifiedFromMomentOn
    {Θ E M : Type*} [MeasurableSpace E] [MeasurableSpace Θ]
    {μ : Measure Θ} {P : Θ → Measure E} {m : Θ → M} {Θ_I : Set Θ}
    (φ : Measure E → M) (hφ : ∀ θ ∈ Θ_I, m θ = φ (P θ))
    (hm : IsGenericallyIdentifiedFromMomentOn μ m Θ_I) :
    IsGenericallyIdentifiedOn μ P Θ_I :=
  hm.mono fun _ h ↦ IsIdentifiedAt.of_isIdentifiedFromMomentAt φ hφ h

end Identifiability

/-! ### 2. Group-Invariant Statistics, Maximal Invariants, and Non-Identifiability -/

section GroupInvariance

/-- A statistic `T : Y → Z` is *`G`-invariant* under a `MulAction G Y` if `T (g • y) = T y`
for all `g : G` and `y : Y`. -/
def IsGroupInvariantStatistic {G Y Z : Type*} [Monoid G] [MulAction G Y] (T : Y → Z) : Prop :=
  ∀ (g : G) (y : Y), T (g • y) = T y

/-- Definitional unfolding of `IsGroupInvariantStatistic`. -/
theorem isGroupInvariantStatistic_def {G Y Z : Type*} [Monoid G] [MulAction G Y] (T : Y → Z) :
    IsGroupInvariantStatistic (G := G) T ↔ ∀ (g : G) (y : Y), T (g • y) = T y :=
  Iff.rfl

/-- Characterization of `IsGroupInvariantStatistic`. -/
@[simp]
theorem isGroupInvariantStatistic_iff {G Y Z : Type*} [Monoid G] [MulAction G Y] {T : Y → Z} :
    IsGroupInvariantStatistic (G := G) T ↔ ∀ (g : G) (y : Y), T (g • y) = T y :=
  Iff.rfl

/-- Post-composing a `G`-invariant statistic with any map preserves `G`-invariance. -/
theorem IsGroupInvariantStatistic.comp {G Y Z W : Type*} [Monoid G] [MulAction G Y]
    {T : Y → Z} (hT : IsGroupInvariantStatistic (G := G) T) (f : Z → W) :
    IsGroupInvariantStatistic (G := G) (f ∘ T) :=
  fun g y ↦ congrArg f (hT g y)

/-- A statistic `T : Y → Z` is a *maximal invariant* under `MulAction G Y` if it is `G`-invariant
and separates `G`-orbits: `T y₁ = T y₂` implies `∃ g : G, g • y₁ = y₂`. -/
def IsMaximalInvariant {G Y Z : Type*} [Monoid G] [MulAction G Y] (T : Y → Z) : Prop :=
  IsGroupInvariantStatistic (G := G) T ∧
    ∀ y₁ y₂ : Y, T y₁ = T y₂ → ∃ g : G, g • y₁ = y₂

/-- Definitional unfolding of `IsMaximalInvariant`. -/
theorem isMaximalInvariant_def {G Y Z : Type*} [Monoid G] [MulAction G Y] (T : Y → Z) :
    IsMaximalInvariant (G := G) T ↔
      IsGroupInvariantStatistic (G := G) T ∧
        ∀ y₁ y₂ : Y, T y₁ = T y₂ → ∃ g : G, g • y₁ = y₂ :=
  Iff.rfl

/-- Characterization of `IsMaximalInvariant`. -/
@[simp]
theorem isMaximalInvariant_iff {G Y Z : Type*} [Monoid G] [MulAction G Y] {T : Y → Z} :
    IsMaximalInvariant (G := G) T ↔
      IsGroupInvariantStatistic (G := G) T ∧
        ∀ y₁ y₂ : Y, T y₁ = T y₂ → ∃ g : G, g • y₁ = y₂ :=
  Iff.rfl

/-- A maximal invariant assigns equal values to two sample points if and only if they lie in the
same `G`-orbit. -/
theorem IsMaximalInvariant.orbit_eq_iff {G Y Z : Type*} [Monoid G] [MulAction G Y]
    {T : Y → Z} (hT : IsMaximalInvariant (G := G) T) (y₁ y₂ : Y) :
    T y₁ = T y₂ ↔ ∃ g : G, g • y₁ = y₂ :=
  ⟨hT.2 y₁ y₂, fun ⟨g, hg⟩ ↦ hg ▸ (hT.1 g y₁).symm⟩

/-- Every `G`-invariant statistic `T : Y → W` factors through any maximal invariant `M : Y → Z`
as `T = h ∘ M`. -/
theorem IsMaximalInvariant.exists_factor_of_isGroupInvariantStatistic
    {G Y Z W : Type*} [Monoid G] [MulAction G Y] [Nonempty W]
    {M : Y → Z} (hM : IsMaximalInvariant (G := G) M)
    {T : Y → W} (hT : IsGroupInvariantStatistic (G := G) T) :
    ∃ h : Z → W, T = h ∘ M := by
  classical
  refine ⟨fun z ↦ if hz : ∃ y : Y, M y = z then T hz.choose else Classical.arbitrary W, ?_⟩
  ext y
  simp only [Function.comp_apply]
  split_ifs with hex
  · obtain ⟨g, hg⟩ := hM.2 y hex.choose hex.choose_spec.symm
    rw [← hg, hT g y]
  · exact False.elim (hex ⟨y, rfl⟩)

/-- If a maximal invariant `M : Y → Z` admits a measurable right inverse `s : Z → Y`, then every
measurable `G`-invariant statistic `T : Y → W` factors as `T = h ∘ M` with `h` measurable. -/
theorem IsMaximalInvariant.exists_measurable_factor_of_section
    {G Y Z W : Type*} [Monoid G] [MulAction G Y]
    [MeasurableSpace Y] [MeasurableSpace Z] [MeasurableSpace W]
    {M : Y → Z} (hM : IsMaximalInvariant (G := G) M)
    {T : Y → W} (hT : IsGroupInvariantStatistic (G := G) T) (hT_meas : Measurable T)
    {s : Z → Y} (hs_meas : Measurable s) (hs_sec : ∀ z : Z, M (s z) = z) :
    ∃ h : Z → W, Measurable h ∧ T = h ∘ M := by
  refine ⟨T ∘ s, hT_meas.comp hs_meas, ?_⟩
  ext y
  simp only [Function.comp_apply]
  obtain ⟨g, hg⟩ := hM.2 y (s (M y)) (hs_sec (M y)).symm
  rw [← hg, hT g y]

/-- A parametric family `P : Θ → Measure Y` on `Θ_I` is *`G`-invariant* under a family of
measurable equivalences `act : G → Y ≃ᵐ Y` if pushing forward `P θ` along `act g` stays within
`{P θ' : θ' ∈ Θ_I}`. -/
def IsGroupInvariantModel {G Θ Y : Type*} [MeasurableSpace Y]
    (act : G → Y ≃ᵐ Y) (P : Θ → Measure Y) (Θ_I : Set Θ) : Prop :=
  ∀ (g : G) (θ : Θ), θ ∈ Θ_I → ∃ θ' ∈ Θ_I, (P θ).map (act g) = P θ'

/-- Definitional unfolding of `IsGroupInvariantModel`. -/
theorem isGroupInvariantModel_def {G Θ Y : Type*} [MeasurableSpace Y]
    (act : G → Y ≃ᵐ Y) (P : Θ → Measure Y) (Θ_I : Set Θ) :
    IsGroupInvariantModel act P Θ_I ↔
      ∀ (g : G) (θ : Θ), θ ∈ Θ_I → ∃ θ' ∈ Θ_I, (P θ).map (act g) = P θ' :=
  Iff.rfl

/-- Characterization of `IsGroupInvariantModel`. -/
@[simp]
theorem isGroupInvariantModel_iff {G Θ Y : Type*} [MeasurableSpace Y]
    {act : G → Y ≃ᵐ Y} {P : Θ → Measure Y} {Θ_I : Set Θ} :
    IsGroupInvariantModel act P Θ_I ↔
      ∀ (g : G) (θ : Θ), θ ∈ Θ_I → ∃ θ' ∈ Θ_I, (P θ).map (act g) = P θ' :=
  Iff.rfl

/-- An expectation functional `μ : Θ → Y` is *`G`-invariant* on `Θ_I` if `g • μ θ` remains in
the image `μ '' Θ_I` for every `g : G` and `θ ∈ Θ_I`. -/
def IsGroupInvariantExpectation {G Θ Y : Type*} [Monoid G] [MulAction G Y]
    (μ : Θ → Y) (Θ_I : Set Θ) : Prop :=
  ∀ (g : G) (θ : Θ), θ ∈ Θ_I → ∃ θ' ∈ Θ_I, g • μ θ = μ θ'

/-- Definitional unfolding of `IsGroupInvariantExpectation`. -/
theorem isGroupInvariantExpectation_def {G Θ Y : Type*} [Monoid G] [MulAction G Y]
    (μ : Θ → Y) (Θ_I : Set Θ) :
    IsGroupInvariantExpectation (G := G) μ Θ_I ↔
      ∀ (g : G) (θ : Θ), θ ∈ Θ_I → ∃ θ' ∈ Θ_I, g • μ θ = μ θ' :=
  Iff.rfl

/-- Characterization of `IsGroupInvariantExpectation`. -/
@[simp]
theorem isGroupInvariantExpectation_iff {G Θ Y : Type*} [Monoid G] [MulAction G Y]
    {μ : Θ → Y} {Θ_I : Set Θ} :
    IsGroupInvariantExpectation (G := G) μ Θ_I ↔
      ∀ (g : G) (θ : Θ), θ ∈ Θ_I → ∃ θ' ∈ Θ_I, g • μ θ = μ θ' :=
  Iff.rfl

/-- **Fundamental non-identifiability from invariant statistics**: if `M : Y → Z` is a measurable
maximal invariant such that two distinct parameters `θ₁ ≠ θ₂` in `Θ_I` induce the same law
`(P θ₁).map M = (P θ₂).map M`, then every `G`-invariant statistic `T : Y → W` factoring
measurably through `M` induces identical laws `(P θ₁).map T = (P θ₂).map T` and therefore fails
to identify `θ₁` within `Θ_I`. -/
theorem not_isIdentifiedFrom_invariantStatistic_of_maximalInvariant_law_eq
    {Θ Y Z W : Type*}
    [MeasurableSpace Y] [MeasurableSpace Z] [MeasurableSpace W]
    {P : Θ → Measure Y} {Θ_I : Set Θ} {θ₁ θ₂ : Θ}
    {M : Y → Z} (hM_meas : Measurable M)
    (hθ₂ : θ₂ ∈ Θ_I) (hne : θ₁ ≠ θ₂)
    (hP : (P θ₁).map M = (P θ₂).map M)
    {T : Y → W} (hh : ∃ h : Z → W, Measurable h ∧ T = h ∘ M) :
    (P θ₁).map T = (P θ₂).map T ∧ ¬ IsIdentifiedAt (fun θ ↦ (P θ).map T) Θ_I θ₁ := by
  obtain ⟨h, hh_meas, rfl⟩ := hh
  have hmap : (P θ₁).map (h ∘ M) = (P θ₂).map (h ∘ M) := by
    rw [← Measure.map_map hh_meas hM_meas, hP, Measure.map_map hh_meas hM_meas]
  refine ⟨hmap, fun hid ↦ hne (hid.2 θ₂ hθ₂ hmap.symm).symm⟩

/-- Section-based specialization of
`not_isIdentifiedFrom_invariantStatistic_of_maximalInvariant_law_eq`: when a measurable maximal
invariant `M : Y → Z` has a measurable right inverse `s : Z → Y`, every measurable `G`-invariant
statistic `T : Y → W` fails to distinguish `θ₁` and `θ₂` whenever `(P θ₁).map M = (P θ₂).map M`. -/
theorem not_isIdentifiedFrom_invariantStatistic_of_section
    {G Θ Y Z W : Type*} [Monoid G] [MulAction G Y]
    [MeasurableSpace Y] [MeasurableSpace Z] [MeasurableSpace W]
    {P : Θ → Measure Y} {Θ_I : Set Θ} {θ₁ θ₂ : Θ}
    {M : Y → Z} (hM : IsMaximalInvariant (G := G) M) (hM_meas : Measurable M)
    {s : Z → Y} (hs_meas : Measurable s) (hs_sec : ∀ z : Z, M (s z) = z)
    (hθ₂ : θ₂ ∈ Θ_I) (hne : θ₁ ≠ θ₂)
    (hP : (P θ₁).map M = (P θ₂).map M)
    {T : Y → W} (hT : IsGroupInvariantStatistic (G := G) T) (hT_meas : Measurable T) :
    (P θ₁).map T = (P θ₂).map T ∧ ¬ IsIdentifiedAt (fun θ ↦ (P θ).map T) Θ_I θ₁ :=
  not_isIdentifiedFrom_invariantStatistic_of_maximalInvariant_law_eq hM_meas hθ₂ hne hP
    (hM.exists_measurable_factor_of_section hT hT_meas hs_meas hs_sec)

end GroupInvariance

/-! ### 3. Subspace Location-Scale Group $\mathcal{G}_X$ and Location Subgroup $\mathcal{G}_X^1$ -/

section SubspaceGroups

/-- Elements of the subspace location-scale group $\mathcal{G}_X$: a positive dilation factor
$\kappa > 0$ (`scale`) and a coefficient shift vector $\delta \in \mathbb{R}^{\kappa}$ (`shift`),
acting on $y \in \mathbb{R}^{\iota}$ via $y \mapsto \kappa y + X \delta$. -/
@[ext]
structure SubspaceLocationScale (κ : Type*) where
  /-- Positive scalar dilation parameter $\kappa > 0$. -/
  scale : ℝ
  /-- Strict positivity of the dilation parameter. -/
  scale_pos : 0 < scale
  /-- Coefficient shift vector $\delta \in \mathbb{R}^{\kappa}$. -/
  shift : κ → ℝ

noncomputable instance {κ : Type*} : Group (SubspaceLocationScale κ) where
  mul g₁ g₂ :=
    ⟨g₁.scale * g₂.scale, mul_pos g₁.scale_pos g₂.scale_pos, g₁.shift + g₁.scale • g₂.shift⟩
  mul_assoc g₁ g₂ g₃ := by
    ext i
    · change (g₁.scale * g₂.scale) * g₃.scale = g₁.scale * (g₂.scale * g₃.scale)
      ring
    · change (g₁.shift + g₁.scale • g₂.shift) i + (g₁.scale * g₂.scale) • g₃.shift i =
        g₁.shift i + g₁.scale • (g₂.shift + g₂.scale • g₃.shift) i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
  one := ⟨1, zero_lt_one, 0⟩
  one_mul g := by
    ext i
    · change 1 * g.scale = g.scale
      exact one_mul _
    · change (0 : κ → ℝ) i + (1 : ℝ) • g.shift i = g.shift i
      simp
  mul_one g := by
    ext i
    · change g.scale * 1 = g.scale
      exact mul_one _
    · change g.shift i + g.scale • (0 : κ → ℝ) i = g.shift i
      simp
  inv g := ⟨g.scale⁻¹, inv_pos.mpr g.scale_pos, (-g.scale⁻¹) • g.shift⟩
  inv_mul_cancel g := by
    ext i
    · change g.scale⁻¹ * g.scale = 1
      exact inv_mul_cancel₀ g.scale_pos.ne'
    · change ((-g.scale⁻¹) • g.shift + g.scale⁻¹ • g.shift) i = 0
      simp

@[simp]
theorem SubspaceLocationScale.one_scale {κ : Type*} :
    (1 : SubspaceLocationScale κ).scale = 1 :=
  rfl

@[simp]
theorem SubspaceLocationScale.one_shift {κ : Type*} :
    (1 : SubspaceLocationScale κ).shift = 0 :=
  rfl

@[simp]
theorem SubspaceLocationScale.mul_scale {κ : Type*} (g₁ g₂ : SubspaceLocationScale κ) :
    (g₁ * g₂).scale = g₁.scale * g₂.scale :=
  rfl

@[simp]
theorem SubspaceLocationScale.mul_shift {κ : Type*} (g₁ g₂ : SubspaceLocationScale κ) :
    (g₁ * g₂).shift = g₁.shift + g₁.scale • g₂.shift :=
  rfl

@[simp]
theorem SubspaceLocationScale.inv_scale {κ : Type*} (g : SubspaceLocationScale κ) :
    g⁻¹.scale = g.scale⁻¹ :=
  rfl

@[simp]
theorem SubspaceLocationScale.inv_shift {κ : Type*} (g : SubspaceLocationScale κ) :
    g⁻¹.shift = (-g.scale⁻¹) • g.shift :=
  rfl

/-- Elements of the subspace location (shift) subgroup $\mathcal{G}_X^1$: a coefficient shift
vector $\delta \in \mathbb{R}^{\kappa}$, acting on $y \in \mathbb{R}^{\iota}$ via
$y \mapsto y + X \delta$. -/
@[ext]
structure SubspaceShift (κ : Type*) where
  /-- Coefficient shift vector $\delta \in \mathbb{R}^{\kappa}$. -/
  shift : κ → ℝ

instance {κ : Type*} : Group (SubspaceShift κ) where
  mul δ₁ δ₂ := ⟨δ₁.shift + δ₂.shift⟩
  mul_assoc δ₁ δ₂ δ₃ := by ext i; exact add_assoc _ _ _
  one := ⟨0⟩
  one_mul δ := by ext i; exact zero_add _
  mul_one δ := by ext i; exact add_zero _
  inv δ := ⟨-δ.shift⟩
  div δ₁ δ₂ := ⟨δ₁.shift - δ₂.shift⟩
  div_eq_mul_inv δ₁ δ₂ := by ext i; exact sub_eq_add_neg _ _
  npow n δ := ⟨n • δ.shift⟩
  npow_zero δ := by ext i; change (0 • δ.shift) i = 0; simp
  npow_succ n δ := by
    ext i
    change ((n + 1) • δ.shift) i = (n • δ.shift + δ.shift) i
    simp [add_mul]
  zpow z δ := ⟨z • δ.shift⟩
  zpow_zero' δ := by ext i; change ((0 : ℤ) • δ.shift) i = 0; simp
  zpow_succ' n δ := by
    ext i
    change ((Int.ofNat (n + 1)) • δ.shift) i = ((Int.ofNat n) • δ.shift + δ.shift) i
    simp [Nat.cast_add, add_mul]
  zpow_neg' n δ := by
    ext i
    change ((Int.negSucc n) • δ.shift) i = (-((Int.ofNat (n + 1)) • δ.shift)) i
    simp [Nat.cast_add, add_mul]
  inv_mul_cancel δ := by ext i; exact neg_add_cancel _

@[simp]
theorem SubspaceShift.one_shift {κ : Type*} :
    (1 : SubspaceShift κ).shift = 0 :=
  rfl

@[simp]
theorem SubspaceShift.mul_shift {κ : Type*} (δ₁ δ₂ : SubspaceShift κ) :
    (δ₁ * δ₂).shift = δ₁.shift + δ₂.shift :=
  rfl

@[simp]
theorem SubspaceShift.inv_shift {κ : Type*} (δ : SubspaceShift κ) :
    δ⁻¹.shift = -δ.shift :=
  rfl

/-- Canonical embedding of the subspace location subgroup $\mathcal{G}_X^1$ into the subspace
location-scale group $\mathcal{G}_X$ via $\delta \mapsto (1, \delta)$. -/
@[expose]
def toSubspaceLocationScale {κ : Type*} :
    SubspaceShift κ →* SubspaceLocationScale κ where
  toFun δ := ⟨1, zero_lt_one, δ.shift⟩
  map_one' := rfl
  map_mul' δ₁ δ₂ := by ext <;> simp

@[simp]
theorem toSubspaceLocationScale_scale {κ : Type*} (δ : SubspaceShift κ) :
    (toSubspaceLocationScale δ).scale = 1 :=
  rfl

@[simp]
theorem toSubspaceLocationScale_shift {κ : Type*} (δ : SubspaceShift κ) :
    (toSubspaceLocationScale δ).shift = δ.shift :=
  rfl

/-- The canonical embedding `toSubspaceLocationScale` is injective. -/
theorem toSubspaceLocationScale_injective {κ : Type*} :
    Function.Injective (@toSubspaceLocationScale κ) :=
  fun _ _ h ↦ SubspaceShift.ext (congrArg SubspaceLocationScale.shift h)

/-- Action of `g : SubspaceLocationScale κ` on `y : ι → ℝ` relative to a design matrix
`X : Matrix ι κ ℝ`: `(g, y) ↦ g.scale • y + X *ᵥ g.shift`. -/
@[expose]
def locationScaleAction {ι κ : Type*} [Fintype κ]
    (X : Matrix ι κ ℝ) (g : SubspaceLocationScale κ) (y : ι → ℝ) : ι → ℝ :=
  g.scale • y + X *ᵥ g.shift

/-- Definitional unfolding of `locationScaleAction`. -/
theorem locationScaleAction_def {ι κ : Type*} [Fintype κ]
    (X : Matrix ι κ ℝ) (g : SubspaceLocationScale κ) (y : ι → ℝ) :
    locationScaleAction X g y = g.scale • y + X *ᵥ g.shift :=
  rfl

/-- Pointwise evaluation of `locationScaleAction`. -/
@[simp]
theorem locationScaleAction_apply {ι κ : Type*} [Fintype κ]
    (X : Matrix ι κ ℝ) (g : SubspaceLocationScale κ) (y : ι → ℝ) :
    locationScaleAction X g y = g.scale • y + X *ᵥ g.shift :=
  rfl

/-- Identity law for `locationScaleAction`. -/
theorem locationScaleAction_one {ι κ : Type*} [Fintype κ]
    (X : Matrix ι κ ℝ) (y : ι → ℝ) :
    locationScaleAction X 1 y = y := by
  simp

/-- Multiplicative compatibility for `locationScaleAction`. -/
theorem locationScaleAction_mul {ι κ : Type*} [Fintype κ]
    (X : Matrix ι κ ℝ) (g₁ g₂ : SubspaceLocationScale κ) (y : ι → ℝ) :
    locationScaleAction X (g₁ * g₂) y = locationScaleAction X g₁ (locationScaleAction X g₂ y) := by
  simp only [locationScaleAction_def, SubspaceLocationScale.mul_scale,
    SubspaceLocationScale.mul_shift, mul_smul, smul_add, Matrix.mulVec_add, Matrix.mulVec_smul]
  abel

/-- Action of `δ : SubspaceShift κ` on `y : ι → ℝ` relative to `X : Matrix ι κ ℝ`:
`(δ, y) ↦ y + X *ᵥ δ.shift`. -/
@[expose]
def shiftAction {ι κ : Type*} [Fintype κ]
    (X : Matrix ι κ ℝ) (δ : SubspaceShift κ) (y : ι → ℝ) : ι → ℝ :=
  y + X *ᵥ δ.shift

/-- Definitional unfolding of `shiftAction`. -/
theorem shiftAction_def {ι κ : Type*} [Fintype κ]
    (X : Matrix ι κ ℝ) (δ : SubspaceShift κ) (y : ι → ℝ) :
    shiftAction X δ y = y + X *ᵥ δ.shift :=
  rfl

/-- Pointwise evaluation of `shiftAction`. -/
@[simp]
theorem shiftAction_apply {ι κ : Type*} [Fintype κ]
    (X : Matrix ι κ ℝ) (δ : SubspaceShift κ) (y : ι → ℝ) :
    shiftAction X δ y = y + X *ᵥ δ.shift :=
  rfl

/-- Compatibility of `shiftAction` with `locationScaleAction` via `toSubspaceLocationScale`. -/
theorem shiftAction_eq_locationScaleAction {ι κ : Type*} [Fintype κ]
    (X : Matrix ι κ ℝ) (δ : SubspaceShift κ) (y : ι → ℝ) :
    shiftAction X δ y = locationScaleAction X (toSubspaceLocationScale δ) y := by
  simp

/-- Identity law for `shiftAction`. -/
theorem shiftAction_one {ι κ : Type*} [Fintype κ]
    (X : Matrix ι κ ℝ) (y : ι → ℝ) :
    shiftAction X 1 y = y := by
  simp

/-- Multiplicative compatibility for `shiftAction`. -/
theorem shiftAction_mul {ι κ : Type*} [Fintype κ]
    (X : Matrix ι κ ℝ) (δ₁ δ₂ : SubspaceShift κ) (y : ι → ℝ) :
    shiftAction X (δ₁ * δ₂) y = shiftAction X δ₁ (shiftAction X δ₂ y) := by
  simp only [shiftAction_def, SubspaceShift.mul_shift, Matrix.mulVec_add]
  abel

/-- Observation space $\mathbb{R}^{\iota}$ equipped with the canonical actions of the subspace
location-scale group $\mathcal{G}_X$ and location subgroup $\mathcal{G}_X^1$ associated to a
design matrix `X : Matrix ι κ ℝ`. -/
@[ext]
structure DesignSpace {ι κ : Type*} (X : Matrix ι κ ℝ) where
  /-- Underlying response vector in $\mathbb{R}^{\iota}$. -/
  val : ι → ℝ

instance {ι κ : Type*} [Fintype κ] (X : Matrix ι κ ℝ) :
    MulAction (SubspaceLocationScale κ) (DesignSpace X) where
  smul g y := ⟨locationScaleAction X g y.val⟩
  one_smul y := by ext i; exact congrFun (locationScaleAction_one X y.val) i
  mul_smul g₁ g₂ y := by ext i; exact congrFun (locationScaleAction_mul X g₁ g₂ y.val) i

instance {ι κ : Type*} [Fintype κ] (X : Matrix ι κ ℝ) :
    MulAction (SubspaceShift κ) (DesignSpace X) where
  smul δ y := ⟨shiftAction X δ y.val⟩
  one_smul y := by ext i; exact congrFun (shiftAction_one X y.val) i
  mul_smul δ₁ δ₂ y := by ext i; exact congrFun (shiftAction_mul X δ₁ δ₂ y.val) i

@[simp]
theorem DesignSpace.smul_locationScale_val {ι κ : Type*} [Fintype κ]
    (X : Matrix ι κ ℝ) (g : SubspaceLocationScale κ) (y : DesignSpace X) :
    (g • y).val = locationScaleAction X g y.val :=
  rfl

@[simp]
theorem DesignSpace.smul_shift_val {ι κ : Type*} [Fintype κ]
    (X : Matrix ι κ ℝ) (δ : SubspaceShift κ) (y : DesignSpace X) :
    (δ • y).val = shiftAction X δ y.val :=
  rfl

instance {ι κ : Type*} (X : Matrix ι κ ℝ) : MeasurableSpace (DesignSpace X) :=
  MeasurableSpace.comap DesignSpace.val inferInstance

instance {ι κ : Type*} [Countable ι] (X : Matrix ι κ ℝ) :
    MeasurableSingletonClass (DesignSpace X) where
  measurableSet_singleton x :=
    ⟨{x.val}, isClosed_singleton.measurableSet,
      Set.ext fun _z ↦ ⟨fun hz ↦ DesignSpace.ext hz, fun hz ↦ congrArg DesignSpace.val hz⟩⟩

/-- Measurable equivalence between `DesignSpace X` and `ι → ℝ`. -/
@[expose]
def designSpaceMeasEquiv {ι κ : Type*} (X : Matrix ι κ ℝ) :
    DesignSpace X ≃ᵐ (ι → ℝ) where
  toFun := DesignSpace.val
  invFun y := ⟨y⟩
  left_inv _ := rfl
  right_inv _ := rfl
  measurable_toFun := comap_measurable DesignSpace.val
  measurable_invFun := fun _ ⟨_, hu, h⟩ ↦ h ▸ hu

/-- Measurable equivalence on `ι → ℝ` induced by `g : SubspaceLocationScale κ`. -/
@[expose]
noncomputable def locationScaleMeasEquiv {ι κ : Type*} [Fintype ι] [Fintype κ]
    (X : Matrix ι κ ℝ) (g : SubspaceLocationScale κ) :
    (ι → ℝ) ≃ᵐ (ι → ℝ) where
  toFun := locationScaleAction X g
  invFun := locationScaleAction X g⁻¹
  left_inv y := by
    rw [← locationScaleAction_mul, inv_mul_cancel, locationScaleAction_one]
  right_inv y := by
    rw [← locationScaleAction_mul, mul_inv_cancel, locationScaleAction_one]
  measurable_toFun := by
    have hcont : Continuous (fun y : ι → ℝ ↦ g.scale • y + X *ᵥ g.shift) :=
      ((continuous_const (y := g.scale)).smul continuous_id).add
        (continuous_const (y := X *ᵥ g.shift))
    exact hcont.measurable
  measurable_invFun := by
    have hcont : Continuous (fun y : ι → ℝ ↦ g⁻¹.scale • y + X *ᵥ g⁻¹.shift) :=
      ((continuous_const (y := g⁻¹.scale)).smul continuous_id).add
        (continuous_const (y := X *ᵥ g⁻¹.shift))
    exact hcont.measurable

@[simp]
theorem locationScaleMeasEquiv_apply {ι κ : Type*} [Fintype ι] [Fintype κ]
    (X : Matrix ι κ ℝ) (g : SubspaceLocationScale κ) (y : ι → ℝ) :
    locationScaleMeasEquiv X g y = locationScaleAction X g y :=
  rfl

@[simp]
theorem locationScaleMeasEquiv_symm_apply {ι κ : Type*} [Fintype ι] [Fintype κ]
    (X : Matrix ι κ ℝ) (g : SubspaceLocationScale κ) (y : ι → ℝ) :
    (locationScaleMeasEquiv X g).symm y = locationScaleAction X g⁻¹ y :=
  rfl

/-- Measurable equivalence on `ι → ℝ` induced by `δ : SubspaceShift κ`. -/
@[expose]
noncomputable def shiftMeasEquiv {ι κ : Type*} [Fintype ι] [Fintype κ]
    (X : Matrix ι κ ℝ) (δ : SubspaceShift κ) :
    (ι → ℝ) ≃ᵐ (ι → ℝ) where
  toFun := shiftAction X δ
  invFun := shiftAction X δ⁻¹
  left_inv y := by
    rw [← shiftAction_mul, inv_mul_cancel, shiftAction_one]
  right_inv y := by
    rw [← shiftAction_mul, mul_inv_cancel, shiftAction_one]
  measurable_toFun := by
    have hcont : Continuous (fun y : ι → ℝ ↦ y + X *ᵥ δ.shift) :=
      continuous_id.add (continuous_const (y := X *ᵥ δ.shift))
    exact hcont.measurable
  measurable_invFun := by
    have hcont : Continuous (fun y : ι → ℝ ↦ y + X *ᵥ δ⁻¹.shift) :=
      continuous_id.add (continuous_const (y := X *ᵥ δ⁻¹.shift))
    exact hcont.measurable

@[simp]
theorem shiftMeasEquiv_apply {ι κ : Type*} [Fintype ι] [Fintype κ]
    (X : Matrix ι κ ℝ) (δ : SubspaceShift κ) (y : ι → ℝ) :
    shiftMeasEquiv X δ y = shiftAction X δ y :=
  rfl

@[simp]
theorem shiftMeasEquiv_symm_apply {ι κ : Type*} [Fintype ι] [Fintype κ]
    (X : Matrix ι κ ℝ) (δ : SubspaceShift κ) (y : ι → ℝ) :
    (shiftMeasEquiv X δ).symm y = shiftAction X δ⁻¹ y :=
  rfl

/-- Normalized residual-annihilator statistic $T(y) = \|C y\|_2^{-1} C y$ (taking the value $0$
when $C y = 0$ via $0^{-1} = 0$). -/
@[expose]
noncomputable def normalizedAnnihilator {r ι : Type*} [Fintype r] [Fintype ι]
    (C : Matrix r ι ℝ) (y : ι → ℝ) : r → ℝ :=
  (‖WithLp.toLp 2 (C *ᵥ y)‖)⁻¹ • (C *ᵥ y)

/-- Definitional unfolding of `normalizedAnnihilator`. -/
theorem normalizedAnnihilator_def {r ι : Type*} [Fintype r] [Fintype ι]
    (C : Matrix r ι ℝ) (y : ι → ℝ) :
    normalizedAnnihilator C y = (‖WithLp.toLp 2 (C *ᵥ y)‖)⁻¹ • (C *ᵥ y) :=
  rfl

/-- Pointwise evaluation of `normalizedAnnihilator`. -/
@[simp]
theorem normalizedAnnihilator_apply {r ι : Type*} [Fintype r] [Fintype ι]
    (C : Matrix r ι ℝ) (y : ι → ℝ) :
    normalizedAnnihilator C y = (‖WithLp.toLp 2 (C *ᵥ y)‖)⁻¹ • (C *ᵥ y) :=
  rfl

/-- `normalizedAnnihilator C y` vanishes if and only if `C *ᵥ y = 0`. -/
theorem normalizedAnnihilator_eq_zero_iff {r ι : Type*} [Fintype r] [Fintype ι]
    (C : Matrix r ι ℝ) (y : ι → ℝ) :
    normalizedAnnihilator C y = 0 ↔ C *ᵥ y = 0 := by
  rw [normalizedAnnihilator_def, smul_eq_zero, inv_eq_zero, norm_eq_zero]
  exact ⟨fun h ↦ h.elim (fun hlp ↦ congrArg WithLp.ofLp hlp) id, fun h ↦ Or.inr h⟩

/-- Measurability of `normalizedAnnihilator C`. -/
theorem measurable_normalizedAnnihilator {r ι : Type*} [Fintype r] [Fintype ι]
    (C : Matrix r ι ℝ) :
    Measurable (normalizedAnnihilator C) := by
  have hmul : Measurable (fun y : ι → ℝ ↦ C *ᵥ y) :=
    measurable_pi_iff.mpr fun i ↦ Finset.measurable_sum Finset.univ fun j _ ↦
      measurable_const.mul (measurable_pi_apply j)
  have htoLp : Continuous (fun v : r → ℝ ↦ WithLp.toLp 2 v) :=
    (WithLp.linearEquiv 2 ℝ (r → ℝ)).symm.toContinuousLinearMap.continuous
  have hnorm : Measurable (fun y : ι → ℝ ↦ (‖WithLp.toLp 2 (C *ᵥ y)‖)⁻¹) :=
    ((continuous_norm.comp htoLp).measurable.comp hmul).inv
  exact hnorm.smul hmul

/-- **Maximal invariance of `y ↦ C *ᵥ y` under the subspace location subgroup $\mathcal{G}_X^1$**:
if `C * X = 0` and `LinearMap.ker C.mulVecLin ≤ LinearMap.range X.mulVecLin`, then `y ↦ C *ᵥ y`
is a maximal invariant for the shift action `y ↦ y + X *ᵥ δ`. -/
theorem isMaximalInvariant_annihilator_shift
    {r ι κ : Type*} [Fintype ι] [Fintype κ]
    {X : Matrix ι κ ℝ} {C : Matrix r ι ℝ}
    (hCX : C * X = 0)
    (hker : LinearMap.ker C.mulVecLin ≤ LinearMap.range X.mulVecLin) :
    IsMaximalInvariant (G := SubspaceShift κ)
      (fun y : DesignSpace X ↦ C *ᵥ y.val) := by
  refine ⟨fun δ y ↦ ?_, fun y₁ y₂ hCy ↦ ?_⟩
  · change C *ᵥ (y.val + X *ᵥ δ.shift) = C *ᵥ y.val
    rw [Matrix.mulVec_add, Matrix.mulVec_mulVec, hCX, Matrix.zero_mulVec, add_zero]
  · dsimp only at hCy
    have hmem : y₂.val - y₁.val ∈ LinearMap.ker C.mulVecLin := by
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVec_sub, hCy, sub_self]
    obtain ⟨δ, hδ⟩ := hker hmem
    refine ⟨⟨δ⟩, ?_⟩
    ext i
    have hi := congrFun hδ i
    change y₁.val i + (X *ᵥ δ) i = y₂.val i
    simp only [Matrix.mulVecLin_apply, Pi.sub_apply] at hi
    linarith

/-- **Maximal invariance of `normalizedAnnihilator C` under the subspace location-scale group
$\mathcal{G}_X$**: if `C * X = 0` and `LinearMap.ker C.mulVecLin ≤ LinearMap.range X.mulVecLin`,
then `y ↦ ‖C y‖₂⁻¹ • (C y)` is a maximal invariant for `y ↦ κ • y + X *ᵥ δ` ($\kappa > 0$). -/
theorem isMaximalInvariant_normalized_annihilator_locationScale
    {r ι κ : Type*} [Fintype r] [Fintype ι] [Fintype κ]
    {X : Matrix ι κ ℝ} {C : Matrix r ι ℝ}
    (hCX : C * X = 0)
    (hker : LinearMap.ker C.mulVecLin ≤ LinearMap.range X.mulVecLin) :
    IsMaximalInvariant (G := SubspaceLocationScale κ)
      (fun y : DesignSpace X ↦ normalizedAnnihilator C y.val) := by
  refine ⟨fun g y ↦ ?_, fun y₁ y₂ hnorm_eq ↦ ?_⟩
  · dsimp only
    have hCgy : C *ᵥ (g • y).val = g.scale • (C *ᵥ y.val) := by
      change C *ᵥ (g.scale • y.val + X *ᵥ g.shift) = g.scale • (C *ᵥ y.val)
      rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_mulVec, hCX,
        Matrix.zero_mulVec, add_zero]
    rw [normalizedAnnihilator_def, normalizedAnnihilator_def, hCgy]
    have hlp : WithLp.toLp 2 (g.scale • (C *ᵥ y.val)) = g.scale • WithLp.toLp 2 (C *ᵥ y.val) :=
      rfl
    rw [hlp, norm_smul, Real.norm_eq_abs, abs_of_pos g.scale_pos, smul_smul]
    congr 1
    rw [mul_inv_rev, mul_assoc, inv_mul_cancel₀ g.scale_pos.ne', mul_one]
  · dsimp only at hnorm_eq
    set n₁ : ℝ := ‖WithLp.toLp 2 (C *ᵥ y₁.val)‖
    set n₂ : ℝ := ‖WithLp.toLp 2 (C *ᵥ y₂.val)‖
    by_cases hn₁ : n₁ = 0
    · have hCy₁ : C *ᵥ y₁.val = 0 := by
        have hlp : WithLp.toLp 2 (C *ᵥ y₁.val) = 0 := norm_eq_zero.mp hn₁
        exact congrArg WithLp.ofLp hlp
      have hnorm₁ : normalizedAnnihilator C y₁.val = 0 :=
        (normalizedAnnihilator_eq_zero_iff C y₁.val).mpr hCy₁
      have hCy₂ : C *ᵥ y₂.val = 0 :=
        (normalizedAnnihilator_eq_zero_iff C y₂.val).mp (hnorm_eq.symm.trans hnorm₁)
      have hmem : y₂.val - y₁.val ∈ LinearMap.ker C.mulVecLin := by
        rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVec_sub, hCy₁, hCy₂, sub_self]
      obtain ⟨δ, hδ⟩ := hker hmem
      refine ⟨⟨1, zero_lt_one, δ⟩, ?_⟩
      ext i
      have hi := congrFun hδ i
      change 1 * y₁.val i + (X *ᵥ δ) i = y₂.val i
      simp only [Matrix.mulVecLin_apply, Pi.sub_apply] at hi
      linarith
    · have hCy₁_ne : C *ᵥ y₁.val ≠ 0 := fun h ↦ hn₁ (by simp [n₁, h])
      have hnorm₁_ne : normalizedAnnihilator C y₁.val ≠ 0 :=
        fun h ↦ hCy₁_ne ((normalizedAnnihilator_eq_zero_iff C y₁.val).mp h)
      have hnorm₂_ne : normalizedAnnihilator C y₂.val ≠ 0 := by
        rwa [← hnorm_eq]
      have hCy₂_ne : C *ᵥ y₂.val ≠ 0 :=
        fun h ↦ hnorm₂_ne ((normalizedAnnihilator_eq_zero_iff C y₂.val).mpr h)
      have hn₂ : n₂ ≠ 0 := fun h ↦ hCy₂_ne (congrArg WithLp.ofLp (norm_eq_zero.mp h))
      have hn₁_pos : 0 < n₁ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hn₁)
      have hn₂_pos : 0 < n₂ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hn₂)
      set κ₀ : ℝ := n₂ / n₁
      have hκ₀_pos : 0 < κ₀ := div_pos hn₂_pos hn₁_pos
      have hscaled : n₁⁻¹ • (C *ᵥ y₁.val) = n₂⁻¹ • (C *ᵥ y₂.val) := hnorm_eq
      have hCy_eq : C *ᵥ y₂.val = κ₀ • (C *ᵥ y₁.val) := by
        have hmul : (n₂ * n₁⁻¹) • (C *ᵥ y₁.val) = (n₂ * n₂⁻¹) • (C *ᵥ y₂.val) := by
          simpa only [smul_smul] using congrArg (fun v : r → ℝ ↦ n₂ • v) hscaled
        rw [mul_inv_cancel₀ hn₂, one_smul] at hmul
        exact hmul.symm
      have hmem : y₂.val - κ₀ • y₁.val ∈ LinearMap.ker C.mulVecLin := by
        rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVec_sub,
          Matrix.mulVec_smul, hCy_eq, sub_self]
      obtain ⟨δ, hδ⟩ := hker hmem
      refine ⟨⟨κ₀, hκ₀_pos, δ⟩, ?_⟩
      ext i
      have hi := congrFun hδ i
      change κ₀ * y₁.val i + (X *ᵥ δ) i = y₂.val i
      simp only [Matrix.mulVecLin_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hi
      linarith

/-- For every full-column-rank design matrix `X : Matrix ι κ ℝ` (`Function.Injective X.mulVec`),
there exists an orthonormal-row annihilator matrix
`C : Matrix (Fin (Fintype.card ι - Fintype.card κ)) ι ℝ` (`C * Cᵀ = 1`) such that `y ↦ C *ᵥ y`
is a maximal invariant for $\mathcal{G}_X^1$ and `normalizedAnnihilator C` is a maximal
invariant for $\mathcal{G}_X$. -/
theorem exists_maximalInvariant_annihilator_of_injective
    {ι κ : Type*} [Fintype ι] [Fintype κ]
    {X : Matrix ι κ ℝ} (hX : Function.Injective X.mulVec) :
    ∃ C : Matrix (Fin (Fintype.card ι - Fintype.card κ)) ι ℝ,
      C * Cᵀ = 1 ∧
      IsMaximalInvariant (G := SubspaceShift κ)
        (fun y : DesignSpace X ↦ C *ᵥ y.val) ∧
      IsMaximalInvariant (G := SubspaceLocationScale κ)
        (fun y : DesignSpace X ↦ normalizedAnnihilator C y.val) := by
  classical
  obtain ⟨C, hCCT, _, hCX, hker⟩ := ProbabilityTheory.exists_orthonormal_annihilator hX
  exact ⟨C, hCCT,
    isMaximalInvariant_annihilator_shift hCX hker.le,
    isMaximalInvariant_normalized_annihilator_locationScale hCX hker.le⟩

end SubspaceGroups

/-! ### 4. Concrete Non-Degenerate `Fin 3 × Fin 2` Witnesses -/

section Witnesses

private def finThreeTwoDesignMatrix : Matrix (Fin 3) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if j = 0 then 1 else (i : ℝ)

private def finThreeTwoAnnihilator : Matrix (Fin 1) (Fin 3) ℝ :=
  Matrix.of fun _ j ↦ if j = 1 then -2 else 1

private theorem finThreeTwo_mul_eq_zero :
    finThreeTwoAnnihilator * finThreeTwoDesignMatrix = 0 := by
  ext i j
  fin_cases i
  fin_cases j <;>
    simp [finThreeTwoAnnihilator, finThreeTwoDesignMatrix, Matrix.mul_apply, Fin.sum_univ_three]
  norm_num

private theorem finThreeTwo_ker_le_range :
    LinearMap.ker finThreeTwoAnnihilator.mulVecLin ≤
      LinearMap.range finThreeTwoDesignMatrix.mulVecLin := by
  intro y hy
  rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hy
  have hy0 : y 0 - 2 * y 1 + y 2 = 0 := by
    have h0 := congrFun hy 0
    simp only [finThreeTwoAnnihilator, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
      Matrix.of_apply, Pi.zero_apply] at h0
    norm_num at h0
    linarith
  refine ⟨![y 0, y 1 - y 0], ?_⟩
  ext i
  fin_cases i <;>
    simp [finThreeTwoDesignMatrix, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two, Matrix.of_apply]
  linarith

/-- Concrete `Fin 3 × Fin 2` witness: `y ↦ C₀ *ᵥ y` with `C₀ = ![![1, -2, 1]]` is a maximal
invariant for the subspace shift group `SubspaceShift (Fin 2)` associated to the design matrix
with columns `(1, 1, 1)ᵀ` and `(0, 1, 2)ᵀ`. -/
theorem isMaximalInvariant_finThreeTwo_annihilator_shift :
    let X₀ : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of fun i j ↦ if j = 0 then 1 else (i : ℝ)
    let C₀ : Matrix (Fin 1) (Fin 3) ℝ := Matrix.of fun _ j ↦ if j = 1 then -2 else 1
    IsMaximalInvariant (G := SubspaceShift (Fin 2))
      (fun y : DesignSpace X₀ ↦ C₀ *ᵥ y.val) :=
  isMaximalInvariant_annihilator_shift finThreeTwo_mul_eq_zero finThreeTwo_ker_le_range

/-- Concrete `Fin 3 × Fin 2` witness: `normalizedAnnihilator C₀` is a maximal invariant for the
subspace location-scale group `SubspaceLocationScale (Fin 2)` associated to the design matrix
with columns `(1, 1, 1)ᵀ` and `(0, 1, 2)ᵀ`. -/
theorem isMaximalInvariant_finThreeTwo_normalizedAnnihilator :
    let X₀ : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of fun i j ↦ if j = 0 then 1 else (i : ℝ)
    let C₀ : Matrix (Fin 1) (Fin 3) ℝ := Matrix.of fun _ j ↦ if j = 1 then -2 else 1
    IsMaximalInvariant (G := SubspaceLocationScale (Fin 2))
      (fun y : DesignSpace X₀ ↦ normalizedAnnihilator C₀ y.val) :=
  isMaximalInvariant_normalized_annihilator_locationScale
    finThreeTwo_mul_eq_zero finThreeTwo_ker_le_range

/-- Concrete non-identifiability witness on `DesignSpace X₀` for the `Fin 3 × Fin 2` design matrix
`X₀` with columns `(1, 1, 1)ᵀ` and `(0, 1, 2)ᵀ`: for the Dirac location-scale orbit model
`P g := Measure.dirac (g • y₀)` with `y₀ = ⟨![1, 0, 1]⟩`, the full model `P` is globally
identified (`IsIdentifiedOn P Set.univ`), yet every `SubspaceLocationScale (Fin 2)`-invariant
statistic `T : DesignSpace X₀ → ℝ` assigns the same distribution to distinct parameters `1` and
`⟨2, _, ![1, -1]⟩`, failing to identify `1`. -/
theorem finThreeTwo_invariantStatistic_not_identified_witness :
    let X₀ : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of fun i j ↦ if j = 0 then 1 else (i : ℝ)
    let y₀ : DesignSpace X₀ := ⟨![1, 0, 1]⟩
    let P : SubspaceLocationScale (Fin 2) → Measure (DesignSpace X₀) :=
      fun g ↦ Measure.dirac (g • y₀)
    IsIdentifiedOn P Set.univ ∧
      ∀ (T : DesignSpace X₀ → ℝ),
        IsGroupInvariantStatistic (G := SubspaceLocationScale (Fin 2)) T →
        Measurable T →
        ¬ IsIdentifiedAt (fun g ↦ (P g).map T) Set.univ 1 := by
  intro X₀ y₀ P
  refine ⟨fun g₁ _ ↦ ⟨Set.mem_univ g₁, fun g₂ _ hP ↦ ?_⟩, fun T hT hT_meas hid ↦ ?_⟩
  · have hdirac : g₂ • y₀ = g₁ • y₀ := by
      by_contra hne
      have h1 : (Measure.dirac (g₂ • y₀)) {g₂ • y₀} = 1 :=
        Measure.dirac_apply_of_mem (Set.mem_singleton _)
      have h2 : (Measure.dirac (g₁ • y₀)) {g₂ • y₀} = 0 := by
        rw [Measure.dirac_apply' _ (measurableSet_singleton _),
          Set.indicator_of_notMem (Set.notMem_singleton_iff.mpr (Ne.symm hne))]
      rw [show Measure.dirac (g₂ • y₀) = Measure.dirac (g₁ • y₀) from hP, h2] at h1
      exact zero_ne_one h1
    have hCeq : finThreeTwoAnnihilator *ᵥ (g₂ • y₀).val =
        finThreeTwoAnnihilator *ᵥ (g₁ • y₀).val :=
      congrArg (fun y : DesignSpace X₀ ↦ finThreeTwoAnnihilator *ᵥ y.val) hdirac
    have hCg : ∀ g : SubspaceLocationScale (Fin 2),
        (finThreeTwoAnnihilator *ᵥ (g • y₀).val) 0 = g.scale * 2 := by
      intro g
      change (finThreeTwoAnnihilator *ᵥ (g.scale • y₀.val + finThreeTwoDesignMatrix *ᵥ g.shift)) 0 =
        g.scale * 2
      rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_mulVec,
        finThreeTwo_mul_eq_zero, Matrix.zero_mulVec, add_zero, Pi.smul_apply, smul_eq_mul]
      congr 1
      simp only [finThreeTwoAnnihilator, y₀, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      norm_num
    have hscale : g₂.scale = g₁.scale := by
      have h0 := congrFun hCeq 0
      rw [hCg g₂, hCg g₁] at h0
      linarith
    have hXshift : finThreeTwoDesignMatrix *ᵥ g₂.shift =
        finThreeTwoDesignMatrix *ᵥ g₁.shift := by
      have hv := congrArg DesignSpace.val hdirac
      change g₂.scale • y₀.val + finThreeTwoDesignMatrix *ᵥ g₂.shift =
        g₁.scale • y₀.val + finThreeTwoDesignMatrix *ᵥ g₁.shift at hv
      rw [hscale] at hv
      exact add_left_cancel hv
    have hshift : g₂.shift = g₁.shift := by
      ext j
      have h0 := congrFun hXshift 0
      have h1 := congrFun hXshift 1
      simp only [finThreeTwoDesignMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
        Matrix.of_apply] at h0 h1
      norm_num at h0 h1
      fin_cases j
      · change g₂.shift 0 = g₁.shift 0
        linarith
      · change g₂.shift 1 = g₁.shift 1
        linarith
    exact SubspaceLocationScale.ext hscale hshift
  · let g₂ : SubspaceLocationScale (Fin 2) := ⟨2, by norm_num, ![1, -1]⟩
    have hg₂_ne : g₂ ≠ 1 := by
      intro h
      have hs : g₂.scale = (1 : SubspaceLocationScale (Fin 2)).scale :=
        congrArg SubspaceLocationScale.scale h
      norm_num [g₂] at hs
    have hmap : (P g₂).map T = (P 1).map T := by
      simp only [P]
      rw [Measure.map_dirac (g₂ • y₀), Measure.map_dirac (1 • y₀), hT g₂ y₀, one_smul]
    exact hg₂_ne (hid.2 g₂ (Set.mem_univ g₂) hmap)

end Witnesses

end Statistics
