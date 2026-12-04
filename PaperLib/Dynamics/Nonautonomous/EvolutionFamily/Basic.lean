module

public import PaperLib.Dynamics.Nonautonomous.EvolutionFamily.GrowthRate
public import Mathlib.Analysis.Normed.Operator.NormedSpace
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.Normed.Operator.Banach

/-!
# Evolution Families and Generalized Dichotomies

This module develops evolution families $T(t, s) \in \mathcal{B}(X)$ on an open ray
$(a_0, \infty)$ over a nontrivially normed field $\mathbb{K}$, invertible evolution families and
their two-sided groupoid extensions, $h$-bounded growth and decay (including the uniform
step-bound criteria for exponential growth and decay), generalized $h$-dichotomies and exponential
dichotomies, the simplified two-sided characterization for invertible evolution families, and
non-vacuity positive and negative witnesses on $\mathbb{R}$.

## Main declarations

- `PaperLib.Dynamics.IsEvolutionFamily`: evolution family predicate on `openRay a₀` (identity,
  forward cocycle law, and forward strong continuity), with
  `PaperLib.Dynamics.isEvolutionFamily_def`, `PaperLib.Dynamics.isEvolutionFamily_iff`,
  `PaperLib.Dynamics.IsEvolutionFamily.id_of_mem`, `PaperLib.Dynamics.IsEvolutionFamily.comp_of_le`,
  `PaperLib.Dynamics.IsEvolutionFamily.comp_apply`,
  `PaperLib.Dynamics.IsEvolutionFamily.continuousOn`, and
  `PaperLib.Dynamics.IsEvolutionFamily.of_le`.
- `PaperLib.Dynamics.IsInvertibleEvolutionFamily`,
  `PaperLib.Dynamics.IsInvertibleEvolutionFamily.twoSided`,
  `PaperLib.Dynamics.IsTwoSidedEvolutionFamily`: invertible evolution families (including the
  Banach-space bijectivity criterion
  `PaperLib.Dynamics.IsEvolutionFamily.isInvertible_of_bijective`), two-sided extensions satisfying
  the full groupoid cocycle identities on `openRay a₀`
  (`PaperLib.Dynamics.IsInvertibleEvolutionFamily.isTwoSidedEvolutionFamily_twoSided`), strong
  continuity (`PaperLib.Dynamics.IsTwoSidedEvolutionFamily.continuousOn_apply`), compact interval
  norm bounds (`PaperLib.Dynamics.IsTwoSidedEvolutionFamily.bddAbove_norm_Icc`), and uniqueness
  (`PaperLib.Dynamics.IsInvertibleEvolutionFamily.twoSided_eq_of_isTwoSided`).
- `PaperLib.Dynamics.boundedOrbitSubspace`: forward bounded-orbit submodule $\{v \in X \mid \exists
  M,\, \forall t \ge s,\, \|T(t, s)v\| \le M\}$ with forward invariance
  (`PaperLib.Dynamics.IsTwoSidedEvolutionFamily.map_boundedOrbitSubspace`).
- `PaperLib.Dynamics.HasBoundedGrowthOn`, `PaperLib.Dynamics.HasBoundedDecayOn`,
  `PaperLib.Dynamics.HasExpBoundedGrowthOn`, `PaperLib.Dynamics.HasExpBoundedDecayOn`: $h$-bounded
  growth/decay and exponential specializations, with the uniform step-bound criteria
  `PaperLib.Dynamics.IsEvolutionFamily.hasExpBoundedGrowthOn_iff_step_bound` and
  `PaperLib.Dynamics.IsTwoSidedEvolutionFamily.hasExpBoundedDecayOn_iff_step_bound`.
- `PaperLib.Dynamics.HasDichotomyWith`, `PaperLib.Dynamics.HasExpDichotomyWith`,
  `PaperLib.Dynamics.HasHDichotomy`, `PaperLib.Dynamics.HasExpDichotomy`: generalized
  $h$-dichotomies and exponential dichotomies, uniform projection bounds
  (`PaperLib.Dynamics.HasDichotomyWith.norm_proj_le`,
  `PaperLib.Dynamics.HasDichotomyWith.norm_id_sub_proj_le`), backward unstable operator extraction
  (`PaperLib.Dynamics.HasDichotomyWith.exists_backwardUnstableOp`), and the simplified invertible
  characterization `PaperLib.Dynamics.IsTwoSidedEvolutionFamily.hasDichotomyWith_iff` and
  `PaperLib.Dynamics.IsTwoSidedEvolutionFamily.hasExpDichotomyWith_iff`.
- `PaperLib.Dynamics.isTwoSidedEvolutionFamily_id`, `PaperLib.Dynamics.hasExpBoundedGrowthOn_id`,
  `PaperLib.Dynamics.hasExpBoundedDecayOn_id`, `PaperLib.Dynamics.not_hasExpDichotomy_id`,
  `PaperLib.Dynamics.isTwoSidedEvolutionFamily_expNeg`, `PaperLib.Dynamics.hasExpDichotomy_expNeg`:
  non-vacuity positive and negative witnesses on $\mathbb{R}$.
-/

public section

namespace PaperLib.Dynamics

section EvolutionFamily

/-- An evolution family on a normed space `X` over `openRay a₀` is a two-parameter family
`T : ℝ → ℝ → X →L[𝕜] X` satisfying the identity law `T t t = id`, the forward cocycle law
`T t r = (T t s).comp (T s r)` for `a₀ < r ≤ s ≤ t`, and forward strong continuity of
`t ↦ T t s v` on `[s, ∞)` for every `s ∈ openRay a₀` and `v : X`. -/
def IsEvolutionFamily (𝕜 : Type*) {X : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    (a₀ : WithBot ℝ) (T : ℝ → ℝ → X →L[𝕜] X) : Prop :=
  (∀ ⦃t : ℝ⦄, t ∈ openRay a₀ → T t t = ContinuousLinearMap.id 𝕜 X) ∧
  (∀ ⦃t s r : ℝ⦄, r ∈ openRay a₀ → r ≤ s → s ≤ t → T t r = (T t s).comp (T s r)) ∧
  (∀ ⦃s : ℝ⦄, s ∈ openRay a₀ → ∀ v : X, ContinuousOn (fun t ↦ T t s v) (Set.Ici s))

/-- Definitional characterization of `IsEvolutionFamily`. -/
theorem isEvolutionFamily_def (𝕜 : Type*) {X : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    (a₀ : WithBot ℝ) (T : ℝ → ℝ → X →L[𝕜] X) :
    IsEvolutionFamily 𝕜 a₀ T ↔
      (∀ ⦃t : ℝ⦄, t ∈ openRay a₀ → T t t = ContinuousLinearMap.id 𝕜 X) ∧
      (∀ ⦃t s r : ℝ⦄, r ∈ openRay a₀ → r ≤ s → s ≤ t → T t r = (T t s).comp (T s r)) ∧
      (∀ ⦃s : ℝ⦄, s ∈ openRay a₀ → ∀ v : X, ContinuousOn (fun t ↦ T t s v) (Set.Ici s)) :=
  Iff.rfl

/-- An evolution family `T` on `openRay a₀` is *invertible* if `T t s` is a unit in `X →L[𝕜] X`
for all `s ∈ openRay a₀` and `s ≤ t`. -/
def IsInvertibleEvolutionFamily (𝕜 : Type*) {X : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    (a₀ : WithBot ℝ) (T : ℝ → ℝ → X →L[𝕜] X) : Prop :=
  IsEvolutionFamily 𝕜 a₀ T ∧ ∀ ⦃t s : ℝ⦄, s ∈ openRay a₀ → s ≤ t → IsUnit (T t s)

/-- Definitional characterization of `IsInvertibleEvolutionFamily`. -/
theorem isInvertibleEvolutionFamily_def (𝕜 : Type*) {X : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    (a₀ : WithBot ℝ) (T : ℝ → ℝ → X →L[𝕜] X) :
    IsInvertibleEvolutionFamily 𝕜 a₀ T ↔
      IsEvolutionFamily 𝕜 a₀ T ∧ ∀ ⦃t s : ℝ⦄, s ∈ openRay a₀ → s ≤ t → IsUnit (T t s) :=
  Iff.rfl

/-- A two-sided evolution family on `openRay a₀` is an evolution family satisfying the unrestricted
groupoid cocycle identity `T t r = (T t s).comp (T s r)` for all `t, s, r ∈ openRay a₀`. -/
def IsTwoSidedEvolutionFamily (𝕜 : Type*) {X : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    (a₀ : WithBot ℝ) (T : ℝ → ℝ → X →L[𝕜] X) : Prop :=
  IsEvolutionFamily 𝕜 a₀ T ∧
  ∀ ⦃t s r : ℝ⦄, t ∈ openRay a₀ → s ∈ openRay a₀ → r ∈ openRay a₀ →
    T t r = (T t s).comp (T s r)

/-- Definitional characterization of `IsTwoSidedEvolutionFamily`. -/
theorem isTwoSidedEvolutionFamily_def (𝕜 : Type*) {X : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    (a₀ : WithBot ℝ) (T : ℝ → ℝ → X →L[𝕜] X) :
    IsTwoSidedEvolutionFamily 𝕜 a₀ T ↔
      IsEvolutionFamily 𝕜 a₀ T ∧
      ∀ ⦃t s r : ℝ⦄, t ∈ openRay a₀ → s ∈ openRay a₀ → r ∈ openRay a₀ →
        T t r = (T t s).comp (T s r) :=
  Iff.rfl

variable {𝕜 : Type*} {X : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup X] [NormedSpace 𝕜 X]

@[grind =]
theorem isEvolutionFamily_iff {a₀ : WithBot ℝ} {T : ℝ → ℝ → X →L[𝕜] X} :
    IsEvolutionFamily 𝕜 a₀ T ↔
      (∀ ⦃t : ℝ⦄, t ∈ openRay a₀ → T t t = ContinuousLinearMap.id 𝕜 X) ∧
      (∀ ⦃t s r : ℝ⦄, r ∈ openRay a₀ → r ≤ s → s ≤ t → T t r = (T t s).comp (T s r)) ∧
      (∀ ⦃s : ℝ⦄, s ∈ openRay a₀ → ∀ v : X, ContinuousOn (fun t ↦ T t s v) (Set.Ici s)) :=
  Iff.rfl

namespace IsEvolutionFamily

variable {a₀ b₀ : WithBot ℝ} {T : ℝ → ℝ → X →L[𝕜] X}

/-- Identity law at equal times `t ∈ openRay a₀`. -/
theorem id_of_mem (hT : IsEvolutionFamily 𝕜 a₀ T) {t : ℝ} (ht : t ∈ openRay a₀) :
    T t t = ContinuousLinearMap.id 𝕜 X :=
  hT.1 ht

/-- Pointwise identity law `T t t v = v` at `t ∈ openRay a₀`. -/
theorem id_apply (hT : IsEvolutionFamily 𝕜 a₀ T) {t : ℝ} (ht : t ∈ openRay a₀) (v : X) :
    T t t v = v := by
  rw [hT.id_of_mem ht, ContinuousLinearMap.id_apply]

/-- Forward cocycle law `T t r = (T t s).comp (T s r)` for `r ∈ openRay a₀` and `r ≤ s ≤ t`. -/
theorem comp_of_le (hT : IsEvolutionFamily 𝕜 a₀ T) {t s r : ℝ} (hr : r ∈ openRay a₀)
    (hrs : r ≤ s) (hst : s ≤ t) : T t r = (T t s).comp (T s r) :=
  hT.2.1 hr hrs hst

/-- Pointwise forward cocycle law `T t r v = T t s (T s r v)` for `r ∈ openRay a₀` and
`r ≤ s ≤ t`. -/
theorem comp_apply (hT : IsEvolutionFamily 𝕜 a₀ T) {t s r : ℝ} (hr : r ∈ openRay a₀)
    (hrs : r ≤ s) (hst : s ≤ t) (v : X) : T t r v = T t s (T s r v) := by
  rw [hT.comp_of_le hr hrs hst, ContinuousLinearMap.comp_apply]

/-- Forward strong continuity of `t ↦ T t s v` on `[s, ∞)` for `s ∈ openRay a₀`. -/
theorem continuousOn (hT : IsEvolutionFamily 𝕜 a₀ T) {s : ℝ} (hs : s ∈ openRay a₀) (v : X) :
    ContinuousOn (fun t ↦ T t s v) (Set.Ici s) :=
  hT.2.2 hs v

/-- Restricting an evolution family from `openRay b₀` to a smaller ray `openRay a₀` (`b₀ ≤ a₀`). -/
theorem of_le (hT : IsEvolutionFamily 𝕜 b₀ T) (hba : b₀ ≤ a₀) :
    IsEvolutionFamily 𝕜 a₀ T :=
  ⟨fun _ ht ↦ hT.id_of_mem (openRay_subset_openRay_of_le hba ht),
   fun _ _ _ hr hrs hst ↦ hT.comp_of_le (openRay_subset_openRay_of_le hba hr) hrs hst,
   fun _ hs v ↦ hT.continuousOn (openRay_subset_openRay_of_le hba hs) v⟩

end IsEvolutionFamily

@[grind =]
theorem isInvertibleEvolutionFamily_iff {a₀ : WithBot ℝ} {T : ℝ → ℝ → X →L[𝕜] X} :
    IsInvertibleEvolutionFamily 𝕜 a₀ T ↔
      IsEvolutionFamily 𝕜 a₀ T ∧ ∀ ⦃t s : ℝ⦄, s ∈ openRay a₀ → s ≤ t → IsUnit (T t s) :=
  Iff.rfl

/-- Over a Banach space `X`, an evolution family is invertible whenever every forward propagator
`T t s` (`s ∈ openRay a₀`, `s ≤ t`) is bijective. -/
theorem IsEvolutionFamily.isInvertible_of_bijective [CompleteSpace X] {a₀ : WithBot ℝ}
    {T : ℝ → ℝ → X →L[𝕜] X} (hT : IsEvolutionFamily 𝕜 a₀ T)
    (hbij : ∀ ⦃t s : ℝ⦄, s ∈ openRay a₀ → s ≤ t → Function.Bijective (T t s)) :
    IsInvertibleEvolutionFamily 𝕜 a₀ T :=
  ⟨hT, fun _ _ hs hst ↦ (T _ _).isUnit_iff_bijective.mpr (hbij hs hst)⟩

namespace IsInvertibleEvolutionFamily

variable {a₀ b₀ : WithBot ℝ} {T : ℝ → ℝ → X →L[𝕜] X}

/-- Underlying evolution family of an invertible evolution family. -/
theorem isEvolutionFamily (hT : IsInvertibleEvolutionFamily 𝕜 a₀ T) :
    IsEvolutionFamily 𝕜 a₀ T :=
  hT.1

/-- Invertibility of `T t s` in `X →L[𝕜] X` for `s ∈ openRay a₀` and `s ≤ t`. -/
theorem isUnit_of_le (hT : IsInvertibleEvolutionFamily 𝕜 a₀ T) {t s : ℝ}
    (hs : s ∈ openRay a₀) (hst : s ≤ t) : IsUnit (T t s) :=
  hT.2 hs hst

/-- Restricting an invertible evolution family to a smaller ray `openRay a₀` (`b₀ ≤ a₀`). -/
theorem of_le (hT : IsInvertibleEvolutionFamily 𝕜 b₀ T) (hba : b₀ ≤ a₀) :
    IsInvertibleEvolutionFamily 𝕜 a₀ T :=
  ⟨hT.isEvolutionFamily.of_le hba,
   fun _ _ hs hst ↦ hT.isUnit_of_le (openRay_subset_openRay_of_le hba hs) hst⟩

/-- The two-sided extension of an invertible evolution family `T`, defined by `T t s` for `s ≤ t`
and `Ring.inverse (T s t)` for `t < s`. -/
noncomputable def twoSided (hT : IsInvertibleEvolutionFamily 𝕜 a₀ T) (t s : ℝ) : X →L[𝕜] X :=
  if h : s ≤ t then T t s
  else if ht : a₀ < (t : WithBot ℝ) then
    ((hT.isUnit_of_le (mem_openRay.mpr ht) (le_of_not_ge h)).unit⁻¹ : (X →L[𝕜] X)ˣ)
  else Ring.inverse (T s t)

/-- Definitional characterization of `IsInvertibleEvolutionFamily.twoSided`. -/
theorem twoSided_def (hT : IsInvertibleEvolutionFamily 𝕜 a₀ T) (t s : ℝ) :
    hT.twoSided t s = if s ≤ t then T t s else Ring.inverse (T s t) := by
  by_cases h : s ≤ t
  · simp [twoSided, h]
  · by_cases ht : a₀ < (t : WithBot ℝ)
    · have hu := hT.isUnit_of_le (mem_openRay.mpr ht) (le_of_not_ge h)
      simp only [twoSided, h, ↓reduceDIte, ht, ↓reduceIte]
      conv_rhs => rw [← hu.unit_spec]
      exact (Ring.inverse_unit _).symm
    · simp [twoSided, h, ht]

/-- On forward pairs `s ≤ t`, `hT.twoSided t s` equals `T t s`. -/
theorem twoSided_eq_self (hT : IsInvertibleEvolutionFamily 𝕜 a₀ T) {t s : ℝ} (hst : s ≤ t) :
    hT.twoSided t s = T t s := by
  simp [twoSided_def, hst]

/-- On strictly backward pairs `t < s`, `hT.twoSided t s` equals `Ring.inverse (T s t)`. -/
theorem twoSided_eq_inv (hT : IsInvertibleEvolutionFamily 𝕜 a₀ T) {t s : ℝ} (hts : t < s) :
    hT.twoSided t s = Ring.inverse (T s t) := by
  simp [twoSided_def, not_le_of_gt hts]

/-- On backward pairs `t ≤ s` with `t ∈ openRay a₀`, `hT.twoSided t s` equals
`Ring.inverse (T s t)`. -/
theorem twoSided_eq_inv_of_le (hT : IsInvertibleEvolutionFamily 𝕜 a₀ T) {t s : ℝ}
    (ht : t ∈ openRay a₀) (hts : t ≤ s) :
    hT.twoSided t s = Ring.inverse (T s t) := by
  rcases eq_or_lt_of_le hts with rfl | hlt
  · rw [hT.twoSided_eq_self le_rfl, hT.isEvolutionFamily.id_of_mem ht]
    exact (Ring.inverse_one (M₀ := X →L[𝕜] X)).symm
  · exact hT.twoSided_eq_inv hlt

end IsInvertibleEvolutionFamily

@[grind =]
theorem isTwoSidedEvolutionFamily_iff {a₀ : WithBot ℝ} {T : ℝ → ℝ → X →L[𝕜] X} :
    IsTwoSidedEvolutionFamily 𝕜 a₀ T ↔
      IsEvolutionFamily 𝕜 a₀ T ∧
      ∀ ⦃t s r : ℝ⦄, t ∈ openRay a₀ → s ∈ openRay a₀ → r ∈ openRay a₀ →
        T t r = (T t s).comp (T s r) :=
  Iff.rfl

namespace IsTwoSidedEvolutionFamily

variable {a₀ b₀ : WithBot ℝ} {T : ℝ → ℝ → X →L[𝕜] X}

/-- Underlying evolution family of a two-sided evolution family. -/
theorem isEvolutionFamily (hT : IsTwoSidedEvolutionFamily 𝕜 a₀ T) :
    IsEvolutionFamily 𝕜 a₀ T :=
  hT.1

/-- Identity law at equal times `t ∈ openRay a₀`. -/
theorem id_of_mem (hT : IsTwoSidedEvolutionFamily 𝕜 a₀ T) {t : ℝ} (ht : t ∈ openRay a₀) :
    T t t = ContinuousLinearMap.id 𝕜 X :=
  hT.isEvolutionFamily.id_of_mem ht

/-- Unrestricted groupoid cocycle law `T t r = (T t s).comp (T s r)` on `openRay a₀`. -/
theorem comp (hT : IsTwoSidedEvolutionFamily 𝕜 a₀ T) {t s r : ℝ}
    (ht : t ∈ openRay a₀) (hs : s ∈ openRay a₀) (hr : r ∈ openRay a₀) :
    T t r = (T t s).comp (T s r) :=
  hT.2 ht hs hr

/-- Pointwise unrestricted cocycle law `T t r v = T t s (T s r v)` on `openRay a₀`. -/
theorem comp_apply (hT : IsTwoSidedEvolutionFamily 𝕜 a₀ T) {t s r : ℝ}
    (ht : t ∈ openRay a₀) (hs : s ∈ openRay a₀) (hr : r ∈ openRay a₀) (v : X) :
    T t r v = T t s (T s r v) := by
  rw [hT.comp ht hs hr, ContinuousLinearMap.comp_apply]

/-- Inverse composition identity `(T t s).comp (T s t) = id` on `openRay a₀`. -/
theorem comp_inv (hT : IsTwoSidedEvolutionFamily 𝕜 a₀ T) {t s : ℝ}
    (ht : t ∈ openRay a₀) (hs : s ∈ openRay a₀) :
    (T t s).comp (T s t) = ContinuousLinearMap.id 𝕜 X := by
  rw [← hT.comp ht hs ht, hT.id_of_mem ht]

/-- Pointwise inverse identity `T t s (T s t v) = v` on `openRay a₀`. -/
theorem comp_inv_apply (hT : IsTwoSidedEvolutionFamily 𝕜 a₀ T) {t s : ℝ}
    (ht : t ∈ openRay a₀) (hs : s ∈ openRay a₀) (v : X) :
    T t s (T s t v) = v := by
  have h := congrArg (fun f : X →L[𝕜] X ↦ f v) (hT.comp_inv ht hs)
  simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] using h

/-- Every propagator `T t s` (`t, s ∈ openRay a₀`) of a two-sided evolution family is a unit in
`X →L[𝕜] X`. -/
theorem isUnit (hT : IsTwoSidedEvolutionFamily 𝕜 a₀ T) {t s : ℝ}
    (ht : t ∈ openRay a₀) (hs : s ∈ openRay a₀) : IsUnit (T t s) :=
  ⟨⟨T t s, T s t, hT.comp_inv ht hs, hT.comp_inv hs ht⟩, rfl⟩

/-- Every two-sided evolution family is an invertible evolution family. -/
theorem isInvertibleEvolutionFamily (hT : IsTwoSidedEvolutionFamily 𝕜 a₀ T) :
    IsInvertibleEvolutionFamily 𝕜 a₀ T :=
  ⟨hT.isEvolutionFamily, fun _ _ hs hst ↦ hT.isUnit (mem_openRay_of_le hs hst) hs⟩

/-- Every propagator `T t s` (`t, s ∈ openRay a₀`) is injective. -/
theorem injective (hT : IsTwoSidedEvolutionFamily 𝕜 a₀ T) {t s : ℝ}
    (ht : t ∈ openRay a₀) (hs : s ∈ openRay a₀) : Function.Injective (T t s) :=
  fun _ _ hxy ↦ by
    have h := congrArg (T s t) hxy
    simpa only [hT.comp_inv_apply hs ht] using h

/-- Every propagator `T t s` (`t, s ∈ openRay a₀`) is bijective. -/
theorem bijective (hT : IsTwoSidedEvolutionFamily 𝕜 a₀ T) {t s : ℝ}
    (ht : t ∈ openRay a₀) (hs : s ∈ openRay a₀) : Function.Bijective (T t s) :=
  ⟨hT.injective ht hs, fun y ↦ ⟨T s t y, hT.comp_inv_apply ht hs y⟩⟩

/-- For any `v : X` and `t, s ∈ openRay a₀`, either `0 < ‖T t s v‖` or `v = 0`. -/
theorem norm_pos_or_eq_zero (hT : IsTwoSidedEvolutionFamily 𝕜 a₀ T) {t s : ℝ}
    (ht : t ∈ openRay a₀) (hs : s ∈ openRay a₀) (v : X) :
    0 < ‖T t s v‖ ∨ v = 0 := by
  by_cases hv : v = 0
  · exact Or.inr hv
  · refine Or.inl (norm_pos_iff.mpr fun h0 ↦ hv ?_)
    exact hT.injective ht hs (by simpa only [map_zero] using h0)

/-- Restricting a two-sided evolution family to a smaller ray `openRay a₀` (`b₀ ≤ a₀`). -/
theorem of_le (hT : IsTwoSidedEvolutionFamily 𝕜 b₀ T) (hba : b₀ ≤ a₀) :
    IsTwoSidedEvolutionFamily 𝕜 a₀ T :=
  ⟨hT.isEvolutionFamily.of_le hba,
   fun _ _ _ ht hs hr ↦
     hT.comp (openRay_subset_openRay_of_le hba ht)
       (openRay_subset_openRay_of_le hba hs) (openRay_subset_openRay_of_le hba hr)⟩

/-- Strong continuity of `t ↦ T t s v` on the entire open ray `openRay a₀`. -/
theorem continuousOn_apply (hT : IsTwoSidedEvolutionFamily 𝕜 a₀ T) {s : ℝ}
    (hs : s ∈ openRay a₀) (v : X) :
    ContinuousOn (fun t ↦ T t s v) (openRay a₀) := by
  intro t₀ ht₀
  have hr_exists : ∃ r : ℝ, r ∈ openRay a₀ ∧ r < t₀ := by
    cases a₀ with
    | bot => exact ⟨t₀ - 1, by simp, by linarith⟩
    | coe a =>
      have ha : a < t₀ := by simpa using ht₀
      exact ⟨(a + t₀) / 2, by simp; linarith, by linarith⟩
  rcases hr_exists with ⟨r, hr, hrt₀⟩
  have hcont_r : ContinuousWithinAt (fun t ↦ T t r (T r s v)) (Set.Ioi r) t₀ :=
    ((hT.isEvolutionFamily.continuousOn hr (T r s v)).mono
      Set.Ioi_subset_Ici_self).continuousWithinAt hrt₀
  have hcont_nhds : ContinuousAt (fun t ↦ T t r (T r s v)) t₀ :=
    hcont_r.continuousAt (isOpen_Ioi.mem_nhds hrt₀)
  have hev : (fun t ↦ T t s v) =ᶠ[nhdsWithin t₀ (openRay a₀)] fun t ↦ T t r (T r s v) := by
    filter_upwards [nhdsWithin_le_nhds (isOpen_Ioi.mem_nhds hrt₀), self_mem_nhdsWithin] with
      t htr ht_ray
    exact hT.comp_apply ht_ray hr hs v
  exact hcont_nhds.continuousWithinAt.congr_of_eventuallyEq hev
    (hT.comp_apply ht₀ hr hs v)

/-- On any compact interval `[a, b] ⊆ openRay a₀`, the orbit norms `‖T t s v‖` are bounded
above. -/
theorem bddAbove_norm_Icc (hT : IsTwoSidedEvolutionFamily 𝕜 a₀ T) {s a b : ℝ}
    (hs : s ∈ openRay a₀) (ha : a ∈ openRay a₀) (v : X) :
    BddAbove ((fun t ↦ ‖T t s v‖) '' Set.Icc a b) := by
  have hsub : Set.Icc a b ⊆ openRay a₀ := fun _ ht ↦ mem_openRay_of_le ha ht.1
  exact isCompact_Icc.bddAbove_image ((hT.continuousOn_apply hs v).norm.mono hsub)

end IsTwoSidedEvolutionFamily

namespace IsInvertibleEvolutionFamily

variable {a₀ : WithBot ℝ} {T : ℝ → ℝ → X →L[𝕜] X}

/-- Helper reduction for `lem:ef-two-sided-cocycle`: when `x, y ∈ openRay a₀` satisfy
`x ≤ m` and `y ≤ m`, `hT.twoSided x y = (Ring.inverse (T m x)).comp (T m y)`. -/
private lemma twoSided_eq_inv_comp (hT : IsInvertibleEvolutionFamily 𝕜 a₀ T) {m x y : ℝ}
    (hx : x ∈ openRay a₀) (hy : y ∈ openRay a₀) (hxm : x ≤ m) (hym : y ≤ m) :
    hT.twoSided x y = (Ring.inverse (T m x)).comp (T m y) := by
  have hu_mx : IsUnit (T m x) := hT.isUnit_of_le hx hxm
  have hu_my : IsUnit (T m y) := hT.isUnit_of_le hy hym
  rcases le_total y x with hyx | hxy
  · rw [hT.twoSided_eq_self hyx]
    have hcomp : T m y = T m x * T x y := hT.isEvolutionFamily.comp_of_le hy hyx hxm
    calc
      T x y = (1 : X →L[𝕜] X) * T x y := (one_mul _).symm
      _ = (Ring.inverse (T m x) * T m x) * T x y := by rw [Ring.inverse_mul_cancel _ hu_mx]
      _ = Ring.inverse (T m x) * (T m x * T x y) := mul_assoc _ _ _
      _ = (Ring.inverse (T m x)).comp (T m y) := by rw [← hcomp]; rfl
  · rw [hT.twoSided_eq_inv_of_le hx hxy]
    have hcomp : T m x = T m y * T y x := hT.isEvolutionFamily.comp_of_le hx hxy hym
    have h_yx : T y x = Ring.inverse (T m y) * T m x := by
      calc
        T y x = (1 : X →L[𝕜] X) * T y x := (one_mul _).symm
        _ = (Ring.inverse (T m y) * T m y) * T y x := by rw [Ring.inverse_mul_cancel _ hu_my]
        _ = Ring.inverse (T m y) * (T m y * T y x) := mul_assoc _ _ _
        _ = Ring.inverse (T m y) * T m x := by rw [← hcomp]
    have hmul : T y x * (Ring.inverse (T m x) * T m y) = 1 := by
      calc
        T y x * (Ring.inverse (T m x) * T m y)
            = (Ring.inverse (T m y) * T m x) * (Ring.inverse (T m x) * T m y) := by rw [h_yx]
        _ = Ring.inverse (T m y) * ((T m x * Ring.inverse (T m x)) * T m y) := by
            simp only [mul_assoc]
        _ = Ring.inverse (T m y) * (1 * T m y) := by rw [Ring.mul_inverse_cancel _ hu_mx]
        _ = Ring.inverse (T m y) * T m y := by rw [one_mul]
        _ = 1 := Ring.inverse_mul_cancel _ hu_my
    have hmul' : (Ring.inverse (T m x) * T m y) * T y x = 1 := by
      calc
        (Ring.inverse (T m x) * T m y) * T y x
            = Ring.inverse (T m x) * (T m y * T y x) := mul_assoc _ _ _
        _ = Ring.inverse (T m x) * T m x := by rw [← hcomp]
        _ = 1 := Ring.inverse_mul_cancel _ hu_mx
    have hu_yx : IsUnit (T y x) := hT.isUnit_of_le hx hxy
    calc
      Ring.inverse (T y x) = Ring.inverse (T y x) * 1 := (mul_one _).symm
      _ = Ring.inverse (T y x) * (T y x * (Ring.inverse (T m x) * T m y)) := by rw [hmul]
      _ = (Ring.inverse (T y x) * T y x) * (Ring.inverse (T m x) * T m y) := (mul_assoc _ _ _).symm
      _ = (Ring.inverse (T m x)).comp (T m y) := by
          rw [Ring.inverse_mul_cancel _ hu_yx, one_mul]; rfl

/-- The two-sided extension `hT.twoSided` of an invertible evolution family is a two-sided
evolution family on `openRay a₀`. -/
theorem isTwoSidedEvolutionFamily_twoSided (hT : IsInvertibleEvolutionFamily 𝕜 a₀ T) :
    IsTwoSidedEvolutionFamily 𝕜 a₀ hT.twoSided := by
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · intro t ht
    rw [hT.twoSided_eq_self le_rfl, hT.isEvolutionFamily.id_of_mem ht]
  · intro t s r hr hrs hst
    rw [hT.twoSided_eq_self (hrs.trans hst), hT.twoSided_eq_self hst, hT.twoSided_eq_self hrs]
    exact hT.isEvolutionFamily.comp_of_le hr hrs hst
  · intro s hs v
    refine (hT.isEvolutionFamily.continuousOn hs v).congr fun t ht ↦ ?_
    rw [hT.twoSided_eq_self ht]
  · intro t s r ht hs hr
    let m : ℝ := max (max t s) r
    have htm : t ≤ m := le_trans (le_max_left t s) (le_max_left _ _)
    have hsm : s ≤ m := le_trans (le_max_right t s) (le_max_left _ _)
    have hrm : r ≤ m := le_max_right _ _
    have hm : m ∈ openRay a₀ := mem_openRay_of_le ht htm
    have hu_ms : IsUnit (T m s) := hT.isUnit_of_le hs hsm
    rw [hT.twoSided_eq_inv_comp ht hr htm hrm,
      hT.twoSided_eq_inv_comp ht hs htm hsm,
      hT.twoSided_eq_inv_comp hs hr hsm hrm]
    calc
      (Ring.inverse (T m t)).comp (T m r)
          = Ring.inverse (T m t) * (1 * T m r) := by rw [one_mul]; rfl
      _ = Ring.inverse (T m t) * ((T m s * Ring.inverse (T m s)) * T m r) := by
          rw [Ring.mul_inverse_cancel _ hu_ms]
      _ = (Ring.inverse (T m t) * T m s) * (Ring.inverse (T m s) * T m r) := by
          simp only [mul_assoc]
      _ = ((Ring.inverse (T m t)).comp (T m s)).comp
            ((Ring.inverse (T m s)).comp (T m r)) := rfl

/-- If `T` is already a two-sided evolution family on `openRay a₀`, then the two-sided extension of
its associated invertible evolution family agrees with `T` on `openRay a₀`. -/
theorem twoSided_eq_of_isTwoSided (hT : IsTwoSidedEvolutionFamily 𝕜 a₀ T) {t s : ℝ}
    (ht : t ∈ openRay a₀) (hs : s ∈ openRay a₀) :
    hT.isInvertibleEvolutionFamily.twoSided t s = T t s := by
  rcases le_total s t with hst | hts
  · exact hT.isInvertibleEvolutionFamily.twoSided_eq_self hst
  · rw [hT.isInvertibleEvolutionFamily.twoSided_eq_inv_of_le ht hts]
    have hcomp : T s t * T t s = 1 := by
      rw [ContinuousLinearMap.mul_def, hT.comp_inv hs ht]; rfl
    have hu : IsUnit (T s t) := hT.isUnit hs ht
    calc
      Ring.inverse (T s t) = Ring.inverse (T s t) * (T s t * T t s) := by rw [hcomp, mul_one]
      _ = (Ring.inverse (T s t) * T s t) * T t s := (mul_assoc _ _ _).symm
      _ = T t s := by rw [Ring.inverse_mul_cancel _ hu, one_mul]

end IsInvertibleEvolutionFamily

end EvolutionFamily

section BoundedOrbit

variable {𝕜 : Type*} {X : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- The forward bounded-orbit subspace `{v ∈ X | ∃ M, ∀ t ≥ s, ‖T t s v‖ ≤ M}` at time `s`. -/
def boundedOrbitSubspace (T : ℝ → ℝ → X →L[𝕜] X) (s : ℝ) : Submodule 𝕜 X where
  carrier := {v : X | ∃ M : ℝ, ∀ ⦃t : ℝ⦄, s ≤ t → ‖T t s v‖ ≤ M}
  add_mem' := by
    rintro v w ⟨M₁, hM₁⟩ ⟨M₂, hM₂⟩
    refine ⟨M₁ + M₂, fun t hst ↦ ?_⟩
    rw [map_add]
    exact (norm_add_le _ _).trans (add_le_add (hM₁ hst) (hM₂ hst))
  zero_mem' := ⟨0, fun _ _ ↦ by simp⟩
  smul_mem' := by
    rintro c v ⟨M, hM⟩
    refine ⟨‖c‖ * max M 0, fun t hst ↦ ?_⟩
    rw [map_smul, norm_smul]
    exact mul_le_mul_of_nonneg_left ((hM hst).trans (le_max_left M 0)) (norm_nonneg c)

@[grind =]
theorem mem_boundedOrbitSubspace_iff {T : ℝ → ℝ → X →L[𝕜] X} {s : ℝ} {v : X} :
    v ∈ boundedOrbitSubspace T s ↔ ∃ M : ℝ, ∀ ⦃t : ℝ⦄, s ≤ t → ‖T t s v‖ ≤ M :=
  Iff.rfl

/-- Characterization of `boundedOrbitSubspace` via `BddAbove` of the forward orbit norms. -/
theorem mem_boundedOrbitSubspace_iff_bddAbove {T : ℝ → ℝ → X →L[𝕜] X} {s : ℝ} {v : X} :
    v ∈ boundedOrbitSubspace T s ↔
      BddAbove (Set.range fun t : Set.Ici s ↦ ‖T t.1 s v‖) := by
  rw [mem_boundedOrbitSubspace_iff, bddAbove_def]
  constructor
  · rintro ⟨M, hM⟩
    refine ⟨M, ?_⟩
    rintro _ ⟨t, rfl⟩
    exact hM t.2
  · rintro ⟨M, hM⟩
    exact ⟨M, fun t hst ↦ hM _ ⟨⟨t, hst⟩, rfl⟩⟩

/-- Forward invariance of `boundedOrbitSubspace` under a two-sided evolution family: for
`r ≤ s` in `openRay a₀`, `T s r (S(r)) = S(s)`. -/
theorem IsTwoSidedEvolutionFamily.map_boundedOrbitSubspace {a₀ : WithBot ℝ}
    {T : ℝ → ℝ → X →L[𝕜] X} (hT : IsTwoSidedEvolutionFamily 𝕜 a₀ T)
    {r s : ℝ} (hr : r ∈ openRay a₀) (hrs : r ≤ s) :
    Submodule.map (T s r).toLinearMap (boundedOrbitSubspace T r) = boundedOrbitSubspace T s := by
  have hs : s ∈ openRay a₀ := mem_openRay_of_le hr hrs
  ext w
  constructor
  · rintro ⟨v, ⟨M, hM⟩, rfl⟩
    refine ⟨M, fun t hst ↦ ?_⟩
    have ht : t ∈ openRay a₀ := mem_openRay_of_le hs hst
    change ‖T t s (T s r v)‖ ≤ M
    rw [← hT.comp_apply ht hs hr v]
    exact hM (hrs.trans hst)
  · rintro ⟨M, hM⟩
    refine ⟨T r s w, ?_, ?_⟩
    · obtain ⟨M₀, hM₀⟩ := hT.bddAbove_norm_Icc hs hr w
      refine ⟨max M M₀, fun t hrt ↦ ?_⟩
      have ht : t ∈ openRay a₀ := mem_openRay_of_le hr hrt
      rw [← hT.comp_apply ht hr hs w]
      rcases le_or_gt s t with hst | hts
      · exact (hM hst).trans (le_max_left M M₀)
      · exact (hM₀ ⟨t, ⟨hrt, hts.le⟩, rfl⟩).trans (le_max_right M M₀)
    · change (T s r).comp (T r s) w = w
      rw [hT.comp_inv hs hr, ContinuousLinearMap.id_apply]

end BoundedOrbit

section BoundedGrowthDecay

variable {𝕜 : Type*} {X : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- A two-parameter operator family `T` exhibits `h`-bounded growth on `J` if there exist
`K > 0` and `μ > 0` such that `‖T t s‖ ≤ K * (h t / h s) ^ μ` for all `t, s ∈ J` with `s ≤ t`. -/
def HasBoundedGrowthOn (T : ℝ → ℝ → X →L[𝕜] X) (h : ℝ → ℝ) (J : Set ℝ) : Prop :=
  ∃ K > (0 : ℝ), ∃ μ > (0 : ℝ), ∀ ⦃t s : ℝ⦄, t ∈ J → s ∈ J → s ≤ t →
    ‖T t s‖ ≤ K * (h t / h s) ^ μ

/-- A two-parameter operator family `T` exhibits `h`-bounded decay on `J` if there exist
`K > 0` and `μ > 0` such that `‖T t s‖ ≤ K * (h s / h t) ^ μ` for all `t, s ∈ J` with `t ≤ s`. -/
def HasBoundedDecayOn (T : ℝ → ℝ → X →L[𝕜] X) (h : ℝ → ℝ) (J : Set ℝ) : Prop :=
  ∃ K > (0 : ℝ), ∃ μ > (0 : ℝ), ∀ ⦃t s : ℝ⦄, t ∈ J → s ∈ J → t ≤ s →
    ‖T t s‖ ≤ K * (h s / h t) ^ μ

/-- Exponential bounded growth on `J`, defined as `Real.exp`-bounded growth on `J`. -/
def HasExpBoundedGrowthOn (T : ℝ → ℝ → X →L[𝕜] X) (J : Set ℝ) : Prop :=
  HasBoundedGrowthOn T Real.exp J

/-- Exponential bounded decay on `J`, defined as `Real.exp`-bounded decay on `J`. -/
def HasExpBoundedDecayOn (T : ℝ → ℝ → X →L[𝕜] X) (J : Set ℝ) : Prop :=
  HasBoundedDecayOn T Real.exp J

/-- Definitional characterization of `HasBoundedGrowthOn`. -/
theorem hasBoundedGrowthOn_def (T : ℝ → ℝ → X →L[𝕜] X) (h : ℝ → ℝ) (J : Set ℝ) :
    HasBoundedGrowthOn T h J ↔
      ∃ K > (0 : ℝ), ∃ μ > (0 : ℝ), ∀ ⦃t s : ℝ⦄, t ∈ J → s ∈ J → s ≤ t →
        ‖T t s‖ ≤ K * (h t / h s) ^ μ :=
  Iff.rfl

@[grind =]
theorem hasBoundedGrowthOn_iff {T : ℝ → ℝ → X →L[𝕜] X} {h : ℝ → ℝ} {J : Set ℝ} :
    HasBoundedGrowthOn T h J ↔
      ∃ K > (0 : ℝ), ∃ μ > (0 : ℝ), ∀ ⦃t s : ℝ⦄, t ∈ J → s ∈ J → s ≤ t →
        ‖T t s‖ ≤ K * (h t / h s) ^ μ :=
  Iff.rfl

/-- Definitional characterization of `HasBoundedDecayOn`. -/
theorem hasBoundedDecayOn_def (T : ℝ → ℝ → X →L[𝕜] X) (h : ℝ → ℝ) (J : Set ℝ) :
    HasBoundedDecayOn T h J ↔
      ∃ K > (0 : ℝ), ∃ μ > (0 : ℝ), ∀ ⦃t s : ℝ⦄, t ∈ J → s ∈ J → t ≤ s →
        ‖T t s‖ ≤ K * (h s / h t) ^ μ :=
  Iff.rfl

@[grind =]
theorem hasBoundedDecayOn_iff {T : ℝ → ℝ → X →L[𝕜] X} {h : ℝ → ℝ} {J : Set ℝ} :
    HasBoundedDecayOn T h J ↔
      ∃ K > (0 : ℝ), ∃ μ > (0 : ℝ), ∀ ⦃t s : ℝ⦄, t ∈ J → s ∈ J → t ≤ s →
        ‖T t s‖ ≤ K * (h s / h t) ^ μ :=
  Iff.rfl

/-- Definitional characterization of `HasExpBoundedGrowthOn`. -/
theorem hasExpBoundedGrowthOn_def (T : ℝ → ℝ → X →L[𝕜] X) (J : Set ℝ) :
    HasExpBoundedGrowthOn T J ↔ HasBoundedGrowthOn T Real.exp J :=
  Iff.rfl

/-- Definitional characterization of `HasExpBoundedDecayOn`. -/
theorem hasExpBoundedDecayOn_def (T : ℝ → ℝ → X →L[𝕜] X) (J : Set ℝ) :
    HasExpBoundedDecayOn T J ↔ HasBoundedDecayOn T Real.exp J :=
  Iff.rfl

private lemma exp_div_rpow (a b c : ℝ) :
    (Real.exp a / Real.exp b) ^ c = Real.exp (c * (a - b)) := by
  rw [← Real.exp_sub, ← Real.exp_mul, mul_comm]

/-- Exponential bounded growth expressed directly in terms of `Real.exp (μ * (t - s))`. -/
theorem hasExpBoundedGrowthOn_iff {T : ℝ → ℝ → X →L[𝕜] X} {J : Set ℝ} :
    HasExpBoundedGrowthOn T J ↔
      ∃ K > (0 : ℝ), ∃ μ > (0 : ℝ), ∀ ⦃t s : ℝ⦄, t ∈ J → s ∈ J → s ≤ t →
        ‖T t s‖ ≤ K * Real.exp (μ * (t - s)) := by
  simp only [hasExpBoundedGrowthOn_def, hasBoundedGrowthOn_iff, exp_div_rpow]

/-- Exponential bounded decay expressed directly in terms of `Real.exp (μ * (s - t))`. -/
theorem hasExpBoundedDecayOn_iff {T : ℝ → ℝ → X →L[𝕜] X} {J : Set ℝ} :
    HasExpBoundedDecayOn T J ↔
      ∃ K > (0 : ℝ), ∃ μ > (0 : ℝ), ∀ ⦃t s : ℝ⦄, t ∈ J → s ∈ J → t ≤ s →
        ‖T t s‖ ≤ K * Real.exp (μ * (s - t)) := by
  simp only [hasExpBoundedDecayOn_def, hasBoundedDecayOn_iff, exp_div_rpow]

/-- Monotonicity of `HasBoundedGrowthOn` under subset inclusion. -/
theorem HasBoundedGrowthOn.mono {T : ℝ → ℝ → X →L[𝕜] X} {h : ℝ → ℝ} {J J' : Set ℝ}
    (hsub : J' ⊆ J) (hg : HasBoundedGrowthOn T h J) : HasBoundedGrowthOn T h J' := by
  rcases hg with ⟨K, hK, μ, hμ, hbound⟩
  exact ⟨K, hK, μ, hμ, fun _ _ ht hs hst ↦ hbound (hsub ht) (hsub hs) hst⟩

/-- Congruence of `HasBoundedGrowthOn` when two growth functions agree on `J`. -/
theorem HasBoundedGrowthOn.congr {T : ℝ → ℝ → X →L[𝕜] X} {h₁ h₂ : ℝ → ℝ} {J : Set ℝ}
    (heq : Set.EqOn h₁ h₂ J) :
    HasBoundedGrowthOn T h₁ J ↔ HasBoundedGrowthOn T h₂ J := by
  simp only [hasBoundedGrowthOn_iff]
  constructor <;>
    · rintro ⟨K, hK, μ, hμ, hbound⟩
      refine ⟨K, hK, μ, hμ, fun t s ht hs hst ↦ ?_⟩
      simpa only [heq ht, heq hs] using hbound ht hs hst

/-- Monotonicity of `HasBoundedDecayOn` under subset inclusion. -/
theorem HasBoundedDecayOn.mono {T : ℝ → ℝ → X →L[𝕜] X} {h : ℝ → ℝ} {J J' : Set ℝ}
    (hsub : J' ⊆ J) (hd : HasBoundedDecayOn T h J) : HasBoundedDecayOn T h J' := by
  rcases hd with ⟨K, hK, μ, hμ, hbound⟩
  exact ⟨K, hK, μ, hμ, fun _ _ ht hs hts ↦ hbound (hsub ht) (hsub hs) hts⟩

/-- Congruence of `HasBoundedDecayOn` when two growth functions agree on `J`. -/
theorem HasBoundedDecayOn.congr {T : ℝ → ℝ → X →L[𝕜] X} {h₁ h₂ : ℝ → ℝ} {J : Set ℝ}
    (heq : Set.EqOn h₁ h₂ J) :
    HasBoundedDecayOn T h₁ J ↔ HasBoundedDecayOn T h₂ J := by
  simp only [hasBoundedDecayOn_iff]
  constructor <;>
    · rintro ⟨K, hK, μ, hμ, hbound⟩
      refine ⟨K, hK, μ, hμ, fun t s ht hs hts ↦ ?_⟩
      simpa only [heq ht, heq hs] using hbound ht hs hts

/-- Monotonicity of `HasExpBoundedGrowthOn` under subset inclusion. -/
theorem HasExpBoundedGrowthOn.mono {T : ℝ → ℝ → X →L[𝕜] X} {J J' : Set ℝ}
    (hsub : J' ⊆ J) (hg : HasExpBoundedGrowthOn T J) : HasExpBoundedGrowthOn T J' :=
  HasBoundedGrowthOn.mono hsub hg

/-- Monotonicity of `HasExpBoundedDecayOn` under subset inclusion. -/
theorem HasExpBoundedDecayOn.mono {T : ℝ → ℝ → X →L[𝕜] X} {J J' : Set ℝ}
    (hsub : J' ⊆ J) (hd : HasExpBoundedDecayOn T J) : HasExpBoundedDecayOn T J' :=
  HasBoundedDecayOn.mono hsub hd

/-- Shared induction proving exponential bounded growth from a uniform step bound on an
order-connected set `J` for any submultiplicative family `F` with `‖F s s‖ ≤ 1`. -/
private lemma exp_bound_of_step_bound {F : ℝ → ℝ → X →L[𝕜] X} {J : Set ℝ}
    (hJ : J.OrdConnected)
    (hid : ∀ ⦃s : ℝ⦄, s ∈ J → ‖F s s‖ ≤ 1)
    (hsub : ∀ ⦃t s r : ℝ⦄, t ∈ J → s ∈ J → r ∈ J → r ≤ s → s ≤ t → ‖F t r‖ ≤ ‖F t s‖ * ‖F s r‖)
    (hstep : ∃ C > (0 : ℝ), ∃ τ > (0 : ℝ),
      ∀ ⦃t s : ℝ⦄, t ∈ J → s ∈ J → s ≤ t → t ≤ s + τ → ‖F t s‖ ≤ C) :
    ∃ K > (0 : ℝ), ∃ μ > (0 : ℝ), ∀ ⦃t s : ℝ⦄, t ∈ J → s ∈ J → s ≤ t →
      ‖F t s‖ ≤ K * Real.exp (μ * (t - s)) := by
  rcases hstep with ⟨C, _, τ, hτ, hC⟩
  let C₁ : ℝ := max C 2
  have hC₁_gt : 1 < C₁ := lt_of_lt_of_le (by norm_num) (le_max_right C 2)
  have hC₁_pos : 0 < C₁ := zero_lt_one.trans hC₁_gt
  have hlog : 0 < Real.log C₁ := Real.log_pos hC₁_gt
  have hC₁_step : ∀ ⦃t s : ℝ⦄, t ∈ J → s ∈ J → s ≤ t → t ≤ s + τ → ‖F t s‖ ≤ C₁ :=
    fun _ _ ht hs hst hle ↦ (hC ht hs hst hle).trans (le_max_left C 2)
  refine ⟨C₁, hC₁_pos, Real.log C₁ / τ, div_pos hlog hτ, ?_⟩
  intro t s ht hs hst
  let n : ℕ := Nat.floor ((t - s) / τ)
  have hdiv_nn : 0 ≤ (t - s) / τ := div_nonneg (sub_nonneg.mpr hst) hτ.le
  have hn_le : (n : ℝ) ≤ (t - s) / τ := Nat.floor_le hdiv_nn
  have h_lt_n1 : (t - s) / τ < (n : ℝ) + 1 := Nat.lt_floor_add_one _
  have hnτ_le : s + (n : ℝ) * τ ≤ t := by
    have h1 : (n : ℝ) * τ ≤ t - s := (le_div_iff₀ hτ).mp hn_le
    linarith
  have ht_le_n1 : t ≤ s + (n : ℝ) * τ + τ := by
    have h1 : t - s < ((n : ℝ) + 1) * τ := (div_lt_iff₀ hτ).mp h_lt_n1
    linarith
  have grid_mem : ∀ k : ℕ, k ≤ n → s + (k : ℝ) * τ ∈ J := by
    intro k hk
    have hk_le : (k : ℝ) ≤ n := Nat.cast_le.mpr hk
    have hlo : s ≤ s + (k : ℝ) * τ := by nlinarith [hτ.le]
    have hhi : s + (k : ℝ) * τ ≤ t := by nlinarith [hτ.le]
    exact hJ.out hs ht ⟨hlo, hhi⟩
  have h_ind : ∀ k : ℕ, k ≤ n → ‖F (s + (k : ℝ) * τ) s‖ ≤ C₁ ^ k := by
    intro k hk
    induction k with
    | zero =>
      simpa only [Nat.cast_zero, zero_mul, add_zero, pow_zero] using hid hs
    | succ k ih =>
      have hk_le : k ≤ n := Nat.le_of_succ_le hk
      have hmem_k := grid_mem k hk_le
      have hmem_k1 := grid_mem (k + 1) hk
      have hle_sk : s ≤ s + (k : ℝ) * τ := by nlinarith [hτ.le]
      have hle_kk1 : s + (k : ℝ) * τ ≤ s + ((k + 1 : ℕ) : ℝ) * τ := by
        push_cast
        linarith [hτ.le]
      have hstep_kk1 : s + ((k + 1 : ℕ) : ℝ) * τ ≤ s + (k : ℝ) * τ + τ := by
        push_cast
        linarith
      calc
        ‖F (s + ((k + 1 : ℕ) : ℝ) * τ) s‖
            ≤ ‖F (s + ((k + 1 : ℕ) : ℝ) * τ) (s + (k : ℝ) * τ)‖ *
              ‖F (s + (k : ℝ) * τ) s‖ :=
              hsub hmem_k1 hmem_k hs hle_sk hle_kk1
        _ ≤ C₁ * C₁ ^ k :=
            mul_le_mul (hC₁_step hmem_k1 hmem_k hle_kk1 hstep_kk1) (ih hk_le)
              (norm_nonneg _) hC₁_pos.le
        _ = C₁ ^ (k + 1) := by ring
  have hmem_n := grid_mem n le_rfl
  have hle_sn : s ≤ s + (n : ℝ) * τ := by nlinarith [hτ.le]
  have hfinal : ‖F t s‖ ≤ C₁ * C₁ ^ n := by
    calc
      ‖F t s‖ ≤ ‖F t (s + (n : ℝ) * τ)‖ * ‖F (s + (n : ℝ) * τ) s‖ :=
        hsub ht hmem_n hs hle_sn hnτ_le
      _ ≤ C₁ * C₁ ^ n :=
        mul_le_mul (hC₁_step ht hmem_n hnτ_le ht_le_n1) (h_ind n le_rfl)
          (norm_nonneg _) hC₁_pos.le
  have hexp_n : C₁ ^ n = Real.exp ((n : ℝ) * Real.log C₁) := by
    rw [mul_comm, Real.exp_mul, Real.exp_log hC₁_pos, Real.rpow_natCast]
  have harg : (n : ℝ) * Real.log C₁ ≤ (Real.log C₁ / τ) * (t - s) := by
    calc
      (n : ℝ) * Real.log C₁ ≤ ((t - s) / τ) * Real.log C₁ :=
        mul_le_mul_of_nonneg_right hn_le hlog.le
      _ = (Real.log C₁ / τ) * (t - s) := by ring
  calc
    ‖F t s‖ ≤ C₁ * C₁ ^ n := hfinal
    _ = C₁ * Real.exp ((n : ℝ) * Real.log C₁) := by rw [hexp_n]
    _ ≤ C₁ * Real.exp ((Real.log C₁ / τ) * (t - s)) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr harg) hC₁_pos.le

/-- Uniform step-bound criterion for exponential bounded growth: on an interval `J ⊆ openRay a₀`,
an evolution family `T` has exponential bounded growth iff `‖T t s‖` is uniformly bounded on
short forward intervals `s ≤ t ≤ s + τ`. -/
theorem IsEvolutionFamily.hasExpBoundedGrowthOn_iff_step_bound {a₀ : WithBot ℝ}
    {T : ℝ → ℝ → X →L[𝕜] X} (hT : IsEvolutionFamily 𝕜 a₀ T) {J : Set ℝ}
    (hJ : J.OrdConnected) (hJsub : J ⊆ openRay a₀) :
    HasExpBoundedGrowthOn T J ↔
      ∃ C > (0 : ℝ), ∃ τ > (0 : ℝ),
        ∀ ⦃t s : ℝ⦄, t ∈ J → s ∈ J → s ≤ t → t ≤ s + τ → ‖T t s‖ ≤ C := by
  rw [hasExpBoundedGrowthOn_iff]
  constructor
  · rintro ⟨K, hK, μ, hμ, hbound⟩
    refine ⟨K * Real.exp μ, mul_pos hK (Real.exp_pos μ), 1, zero_lt_one, ?_⟩
    intro t s ht hs hst hle
    have hexp : Real.exp (μ * (t - s)) ≤ Real.exp μ := by
      refine Real.exp_le_exp.mpr ?_
      nlinarith
    exact (hbound ht hs hst).trans (mul_le_mul_of_nonneg_left hexp hK.le)
  · intro hstep
    refine exp_bound_of_step_bound hJ ?_ ?_ hstep
    · intro s hs
      rw [hT.id_of_mem (hJsub hs)]
      exact ContinuousLinearMap.norm_id_le
    · intro t s r _ _ hr hrs hst
      rw [hT.comp_of_le (hJsub hr) hrs hst]
      exact ContinuousLinearMap.opNorm_comp_le _ _

/-- Uniform step-bound criterion for exponential bounded decay: on an interval `J ⊆ openRay a₀`,
a two-sided evolution family `T` has exponential bounded decay iff `‖T t s‖` is uniformly bounded
on short backward intervals `t ≤ s ≤ t + τ`. -/
theorem IsTwoSidedEvolutionFamily.hasExpBoundedDecayOn_iff_step_bound {a₀ : WithBot ℝ}
    {T : ℝ → ℝ → X →L[𝕜] X} (hT : IsTwoSidedEvolutionFamily 𝕜 a₀ T) {J : Set ℝ}
    (hJ : J.OrdConnected) (hJsub : J ⊆ openRay a₀) :
    HasExpBoundedDecayOn T J ↔
      ∃ C > (0 : ℝ), ∃ τ > (0 : ℝ),
        ∀ ⦃t s : ℝ⦄, t ∈ J → s ∈ J → t ≤ s → s ≤ t + τ → ‖T t s‖ ≤ C := by
  rw [hasExpBoundedDecayOn_iff]
  constructor
  · rintro ⟨K, hK, μ, hμ, hbound⟩
    refine ⟨K * Real.exp μ, mul_pos hK (Real.exp_pos μ), 1, zero_lt_one, ?_⟩
    intro t s ht hs hts hle
    have hexp : Real.exp (μ * (s - t)) ≤ Real.exp μ := by
      refine Real.exp_le_exp.mpr ?_
      nlinarith
    exact (hbound ht hs hts).trans (mul_le_mul_of_nonneg_left hexp hK.le)
  · intro hstep
    let J' : Set ℝ := Neg.neg ⁻¹' J
    have hJ' : J'.OrdConnected := by
      refine ⟨fun x hx y hy z hz ↦ ?_⟩
      exact hJ.out hy hx ⟨neg_le_neg hz.2, neg_le_neg hz.1⟩
    let F : ℝ → ℝ → X →L[𝕜] X := fun u v ↦ T (-u) (-v)
    have hstep' : ∃ C > (0 : ℝ), ∃ τ > (0 : ℝ),
        ∀ ⦃u v : ℝ⦄, u ∈ J' → v ∈ J' → v ≤ u → u ≤ v + τ → ‖F u v‖ ≤ C := by
      rcases hstep with ⟨C, hC, τ, hτ, hbound⟩
      refine ⟨C, hC, τ, hτ, fun u v hu hv hvu hle ↦ ?_⟩
      exact hbound hu hv (neg_le_neg hvu) (by linarith)
    have hres := exp_bound_of_step_bound (F := F) hJ'
      (fun s hs ↦ by
        change ‖T (-s) (-s)‖ ≤ 1
        rw [hT.id_of_mem (hJsub hs)]
        exact ContinuousLinearMap.norm_id_le)
      (fun u v w hu hv hw _ _ ↦ by
        change ‖T (-u) (-w)‖ ≤ ‖T (-u) (-v)‖ * ‖T (-v) (-w)‖
        rw [hT.comp (hJsub hu) (hJsub hv) (hJsub hw)]
        exact ContinuousLinearMap.opNorm_comp_le _ _)
      hstep'
    rcases hres with ⟨K, hK, μ, hμ, hbound⟩
    refine ⟨K, hK, μ, hμ, fun t s ht hs hts ↦ ?_⟩
    have ht' : -t ∈ J' := by simpa [J'] using ht
    have hs' : -s ∈ J' := by simpa [J'] using hs
    have hst' : -s ≤ -t := neg_le_neg hts
    simpa [F, sub_eq_add_neg, add_comm] using hbound ht' hs' hst'

end BoundedGrowthDecay

section Dichotomy

variable {𝕜 : Type*} {X : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- A two-parameter operator family `T` admits an `h`-dichotomy on `J` with projections `P` and
constants `D, lam > 0` if each `P t` (`t ∈ J`) is idempotent, `P` intertwines `T` on forward pairs
`s ≤ t` in `J`, the restriction of `T t s` (`s ≤ t` in `J`) from `ker (P s)` to `ker (P t)` is
a continuous linear equivalence, `‖(T t s).comp (P s)‖ ≤ D * (h t / h s) ^ (-lam)` for `s ≤ t`,
and the inverse restriction on `ker (P s)` satisfies the backward unstable bound
`‖(e.symm ⟨(1 - P s) v, _⟩ : X)‖ ≤ D * (h s / h t) ^ (-lam) * ‖v‖` for `t ≤ s` in `J`. -/
def HasDichotomyWith (T : ℝ → ℝ → X →L[𝕜] X) (h : ℝ → ℝ) (J : Set ℝ)
    (P : ℝ → X →L[𝕜] X) (D lam : ℝ) : Prop :=
  0 < D ∧ 0 < lam ∧
  (∀ ⦃t : ℝ⦄, t ∈ J → IsIdempotentElem (P t)) ∧
  (∀ ⦃t s : ℝ⦄, t ∈ J → s ∈ J → s ≤ t → (P t).comp (T t s) = (T t s).comp (P s)) ∧
  (∀ ⦃t s : ℝ⦄, t ∈ J → s ∈ J → s ≤ t →
    ∃ e : LinearMap.ker (P s : X →ₗ[𝕜] X) ≃L[𝕜] LinearMap.ker (P t : X →ₗ[𝕜] X),
      ∀ u : LinearMap.ker (P s : X →ₗ[𝕜] X), (e u : X) = T t s u) ∧
  (∀ ⦃t s : ℝ⦄, t ∈ J → s ∈ J → s ≤ t →
    ‖(T t s).comp (P s)‖ ≤ D * (h t / h s) ^ (-lam)) ∧
  (∀ ⦃t s : ℝ⦄, t ∈ J → s ∈ J → t ≤ s →
    ∀ (e : LinearMap.ker (P t : X →ₗ[𝕜] X) ≃L[𝕜] LinearMap.ker (P s : X →ₗ[𝕜] X)),
      (∀ u : LinearMap.ker (P t : X →ₗ[𝕜] X), (e u : X) = T s t u) →
      ∀ (v : X) (hv : (1 - P s) v ∈ LinearMap.ker (P s : X →ₗ[𝕜] X)),
        ‖(e.symm ⟨(1 - P s) v, hv⟩ : X)‖ ≤ D * (h s / h t) ^ (-lam) * ‖v‖)

/-- Exponential dichotomy with explicit projection family `P` and constants `D, lam`. -/
def HasExpDichotomyWith (T : ℝ → ℝ → X →L[𝕜] X) (J : Set ℝ)
    (P : ℝ → X →L[𝕜] X) (D lam : ℝ) : Prop :=
  HasDichotomyWith T Real.exp J P D lam

/-- Existence of an `h`-dichotomy for `T` on `J`. -/
def HasHDichotomy (T : ℝ → ℝ → X →L[𝕜] X) (h : ℝ → ℝ) (J : Set ℝ) : Prop :=
  ∃ P D lam, HasDichotomyWith T h J P D lam

/-- Existence of an exponential dichotomy for `T` on `J`. -/
def HasExpDichotomy (T : ℝ → ℝ → X →L[𝕜] X) (J : Set ℝ) : Prop :=
  HasHDichotomy T Real.exp J

/-- Definitional characterization of `HasDichotomyWith`. -/
theorem hasDichotomyWith_def (T : ℝ → ℝ → X →L[𝕜] X) (h : ℝ → ℝ) (J : Set ℝ)
    (P : ℝ → X →L[𝕜] X) (D lam : ℝ) :
    HasDichotomyWith T h J P D lam ↔
      0 < D ∧ 0 < lam ∧
      (∀ ⦃t : ℝ⦄, t ∈ J → IsIdempotentElem (P t)) ∧
      (∀ ⦃t s : ℝ⦄, t ∈ J → s ∈ J → s ≤ t → (P t).comp (T t s) = (T t s).comp (P s)) ∧
      (∀ ⦃t s : ℝ⦄, t ∈ J → s ∈ J → s ≤ t →
        ∃ e : LinearMap.ker (P s : X →ₗ[𝕜] X) ≃L[𝕜] LinearMap.ker (P t : X →ₗ[𝕜] X),
          ∀ u : LinearMap.ker (P s : X →ₗ[𝕜] X), (e u : X) = T t s u) ∧
      (∀ ⦃t s : ℝ⦄, t ∈ J → s ∈ J → s ≤ t →
        ‖(T t s).comp (P s)‖ ≤ D * (h t / h s) ^ (-lam)) ∧
      (∀ ⦃t s : ℝ⦄, t ∈ J → s ∈ J → t ≤ s →
        ∀ (e : LinearMap.ker (P t : X →ₗ[𝕜] X) ≃L[𝕜] LinearMap.ker (P s : X →ₗ[𝕜] X)),
          (∀ u : LinearMap.ker (P t : X →ₗ[𝕜] X), (e u : X) = T s t u) →
          ∀ (v : X) (hv : (1 - P s) v ∈ LinearMap.ker (P s : X →ₗ[𝕜] X)),
            ‖(e.symm ⟨(1 - P s) v, hv⟩ : X)‖ ≤ D * (h s / h t) ^ (-lam) * ‖v‖) :=
  Iff.rfl

@[grind =]
theorem hasDichotomyWith_iff {T : ℝ → ℝ → X →L[𝕜] X} {h : ℝ → ℝ} {J : Set ℝ}
    {P : ℝ → X →L[𝕜] X} {D lam : ℝ} :
    HasDichotomyWith T h J P D lam ↔
      0 < D ∧ 0 < lam ∧
      (∀ ⦃t : ℝ⦄, t ∈ J → IsIdempotentElem (P t)) ∧
      (∀ ⦃t s : ℝ⦄, t ∈ J → s ∈ J → s ≤ t → (P t).comp (T t s) = (T t s).comp (P s)) ∧
      (∀ ⦃t s : ℝ⦄, t ∈ J → s ∈ J → s ≤ t →
        ∃ e : LinearMap.ker (P s : X →ₗ[𝕜] X) ≃L[𝕜] LinearMap.ker (P t : X →ₗ[𝕜] X),
          ∀ u : LinearMap.ker (P s : X →ₗ[𝕜] X), (e u : X) = T t s u) ∧
      (∀ ⦃t s : ℝ⦄, t ∈ J → s ∈ J → s ≤ t →
        ‖(T t s).comp (P s)‖ ≤ D * (h t / h s) ^ (-lam)) ∧
      (∀ ⦃t s : ℝ⦄, t ∈ J → s ∈ J → t ≤ s →
        ∀ (e : LinearMap.ker (P t : X →ₗ[𝕜] X) ≃L[𝕜] LinearMap.ker (P s : X →ₗ[𝕜] X)),
          (∀ u : LinearMap.ker (P t : X →ₗ[𝕜] X), (e u : X) = T s t u) →
          ∀ (v : X) (hv : (1 - P s) v ∈ LinearMap.ker (P s : X →ₗ[𝕜] X)),
            ‖(e.symm ⟨(1 - P s) v, hv⟩ : X)‖ ≤ D * (h s / h t) ^ (-lam) * ‖v‖) :=
  Iff.rfl

/-- Definitional characterization of `HasExpDichotomyWith`. -/
theorem hasExpDichotomyWith_def (T : ℝ → ℝ → X →L[𝕜] X) (J : Set ℝ)
    (P : ℝ → X →L[𝕜] X) (D lam : ℝ) :
    HasExpDichotomyWith T J P D lam ↔ HasDichotomyWith T Real.exp J P D lam :=
  Iff.rfl

/-- Definitional characterization of `HasHDichotomy`. -/
theorem hasHDichotomy_def (T : ℝ → ℝ → X →L[𝕜] X) (h : ℝ → ℝ) (J : Set ℝ) :
    HasHDichotomy T h J ↔ ∃ P D lam, HasDichotomyWith T h J P D lam :=
  Iff.rfl

@[grind =]
theorem hasHDichotomy_iff {T : ℝ → ℝ → X →L[𝕜] X} {h : ℝ → ℝ} {J : Set ℝ} :
    HasHDichotomy T h J ↔ ∃ P D lam, HasDichotomyWith T h J P D lam :=
  Iff.rfl

/-- Definitional characterization of `HasExpDichotomy`. -/
theorem hasExpDichotomy_def (T : ℝ → ℝ → X →L[𝕜] X) (J : Set ℝ) :
    HasExpDichotomy T J ↔ HasHDichotomy T Real.exp J :=
  Iff.rfl

/-- Characterization of `HasDichotomyWith T Real.exp J P D lam` with exponential contraction
factors `Real.exp (-lam * (t - s))` and `Real.exp (-lam * (s - t))`. -/
theorem hasDichotomyWith_exp_iff {T : ℝ → ℝ → X →L[𝕜] X} {J : Set ℝ}
    {P : ℝ → X →L[𝕜] X} {D lam : ℝ} :
    HasDichotomyWith T Real.exp J P D lam ↔
      0 < D ∧ 0 < lam ∧
      (∀ ⦃t : ℝ⦄, t ∈ J → IsIdempotentElem (P t)) ∧
      (∀ ⦃t s : ℝ⦄, t ∈ J → s ∈ J → s ≤ t → (P t).comp (T t s) = (T t s).comp (P s)) ∧
      (∀ ⦃t s : ℝ⦄, t ∈ J → s ∈ J → s ≤ t →
        ∃ e : LinearMap.ker (P s : X →ₗ[𝕜] X) ≃L[𝕜] LinearMap.ker (P t : X →ₗ[𝕜] X),
          ∀ u : LinearMap.ker (P s : X →ₗ[𝕜] X), (e u : X) = T t s u) ∧
      (∀ ⦃t s : ℝ⦄, t ∈ J → s ∈ J → s ≤ t →
        ‖(T t s).comp (P s)‖ ≤ D * Real.exp (-lam * (t - s))) ∧
      (∀ ⦃t s : ℝ⦄, t ∈ J → s ∈ J → t ≤ s →
        ∀ (e : LinearMap.ker (P t : X →ₗ[𝕜] X) ≃L[𝕜] LinearMap.ker (P s : X →ₗ[𝕜] X)),
          (∀ u : LinearMap.ker (P t : X →ₗ[𝕜] X), (e u : X) = T s t u) →
          ∀ (v : X) (hv : (1 - P s) v ∈ LinearMap.ker (P s : X →ₗ[𝕜] X)),
            ‖(e.symm ⟨(1 - P s) v, hv⟩ : X)‖ ≤ D * Real.exp (-lam * (s - t)) * ‖v‖) := by
  simp only [hasDichotomyWith_iff, exp_div_rpow]

/-- Characterization of `HasExpDichotomyWith` with explicit exponential contraction factors. -/
theorem hasExpDichotomyWith_iff {T : ℝ → ℝ → X →L[𝕜] X} {J : Set ℝ}
    {P : ℝ → X →L[𝕜] X} {D lam : ℝ} :
    HasExpDichotomyWith T J P D lam ↔
      0 < D ∧ 0 < lam ∧
      (∀ ⦃t : ℝ⦄, t ∈ J → IsIdempotentElem (P t)) ∧
      (∀ ⦃t s : ℝ⦄, t ∈ J → s ∈ J → s ≤ t → (P t).comp (T t s) = (T t s).comp (P s)) ∧
      (∀ ⦃t s : ℝ⦄, t ∈ J → s ∈ J → s ≤ t →
        ∃ e : LinearMap.ker (P s : X →ₗ[𝕜] X) ≃L[𝕜] LinearMap.ker (P t : X →ₗ[𝕜] X),
          ∀ u : LinearMap.ker (P s : X →ₗ[𝕜] X), (e u : X) = T t s u) ∧
      (∀ ⦃t s : ℝ⦄, t ∈ J → s ∈ J → s ≤ t →
        ‖(T t s).comp (P s)‖ ≤ D * Real.exp (-lam * (t - s))) ∧
      (∀ ⦃t s : ℝ⦄, t ∈ J → s ∈ J → t ≤ s →
        ∀ (e : LinearMap.ker (P t : X →ₗ[𝕜] X) ≃L[𝕜] LinearMap.ker (P s : X →ₗ[𝕜] X)),
          (∀ u : LinearMap.ker (P t : X →ₗ[𝕜] X), (e u : X) = T s t u) →
          ∀ (v : X) (hv : (1 - P s) v ∈ LinearMap.ker (P s : X →ₗ[𝕜] X)),
            ‖(e.symm ⟨(1 - P s) v, hv⟩ : X)‖ ≤ D * Real.exp (-lam * (s - t)) * ‖v‖) :=
  hasDichotomyWith_exp_iff

namespace HasDichotomyWith

variable {T : ℝ → ℝ → X →L[𝕜] X} {h : ℝ → ℝ} {J J' : Set ℝ}
  {P : ℝ → X →L[𝕜] X} {D lam : ℝ}

/-- Positivity of the dichotomy constant `D`. -/
theorem pos_D (hd : HasDichotomyWith T h J P D lam) : 0 < D :=
  hd.1

/-- Positivity of the dichotomy exponent `lam`. -/
theorem pos_lam (hd : HasDichotomyWith T h J P D lam) : 0 < lam :=
  hd.2.1

/-- Idempotence of each dichotomy projection `P t` (`t ∈ J`). -/
theorem idempotent (hd : HasDichotomyWith T h J P D lam) {t : ℝ} (ht : t ∈ J) :
    IsIdempotentElem (P t) :=
  hd.2.2.1 ht

/-- Invariance of dichotomy projections: `(P t).comp (T t s) = (T t s).comp (P s)` for `s ≤ t`
in `J`. -/
theorem comm (hd : HasDichotomyWith T h J P D lam) {t s : ℝ} (ht : t ∈ J) (hs : s ∈ J)
    (hst : s ≤ t) : (P t).comp (T t s) = (T t s).comp (P s) :=
  hd.2.2.2.1 ht hs hst

/-- Existence of the continuous linear equivalence `ker (P s) ≃L[𝕜] ker (P t)` induced by `T t s`
for `s ≤ t` in `J`. -/
theorem unstable_equiv (hd : HasDichotomyWith T h J P D lam) {t s : ℝ} (ht : t ∈ J) (hs : s ∈ J)
    (hst : s ≤ t) :
    ∃ e : LinearMap.ker (P s : X →ₗ[𝕜] X) ≃L[𝕜] LinearMap.ker (P t : X →ₗ[𝕜] X),
      ∀ u : LinearMap.ker (P s : X →ₗ[𝕜] X), (e u : X) = T t s u :=
  hd.2.2.2.2.1 ht hs hst

/-- Forward stable contraction norm bound `‖(T t s).comp (P s)‖ ≤ D * (h t / h s) ^ (-lam)` for
`s ≤ t` in `J`. -/
theorem norm_stable_le (hd : HasDichotomyWith T h J P D lam) {t s : ℝ} (ht : t ∈ J) (hs : s ∈ J)
    (hst : s ≤ t) : ‖(T t s).comp (P s)‖ ≤ D * (h t / h s) ^ (-lam) :=
  hd.2.2.2.2.2.1 ht hs hst

/-- Pointwise forward stable contraction bound `‖T t s (P s v)‖ ≤ D * (h t / h s) ^ (-lam) * ‖v‖`
for `s ≤ t` in `J`. -/
theorem norm_stable_apply_le (hd : HasDichotomyWith T h J P D lam) {t s : ℝ} (ht : t ∈ J)
    (hs : s ∈ J) (hst : s ≤ t) (v : X) :
    ‖T t s (P s v)‖ ≤ D * (h t / h s) ^ (-lam) * ‖v‖ := by
  calc
    ‖T t s (P s v)‖ = ‖((T t s).comp (P s)) v‖ := rfl
    _ ≤ ‖(T t s).comp (P s)‖ * ‖v‖ := ContinuousLinearMap.le_opNorm _ _
    _ ≤ D * (h t / h s) ^ (-lam) * ‖v‖ :=
        mul_le_mul_of_nonneg_right (hd.norm_stable_le ht hs hst) (norm_nonneg v)

/-- For any `s ∈ J` and `v : X`, `(1 - P s) v` lies in `ker (P s)`. -/
theorem one_sub_mem_ker (hd : HasDichotomyWith T h J P D lam) {s : ℝ} (hs : s ∈ J) (v : X) :
    (1 - P s) v ∈ LinearMap.ker (P s : X →ₗ[𝕜] X) := by
  rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, ← ContinuousLinearMap.comp_apply,
    ← ContinuousLinearMap.mul_def, (hd.idempotent hs).mul_one_sub_self, zero_apply]

/-- Pointwise backward unstable contraction bound for `t ≤ s` in `J`. -/
theorem norm_unstable_apply_le (hd : HasDichotomyWith T h J P D lam) {t s : ℝ} (ht : t ∈ J)
    (hs : s ∈ J) (hts : t ≤ s)
    (e : LinearMap.ker (P t : X →ₗ[𝕜] X) ≃L[𝕜] LinearMap.ker (P s : X →ₗ[𝕜] X))
    (he : ∀ u : LinearMap.ker (P t : X →ₗ[𝕜] X), (e u : X) = T s t u) (v : X) :
    ‖(e.symm ⟨(1 - P s) v, hd.one_sub_mem_ker hs v⟩ : X)‖ ≤
      D * (h s / h t) ^ (-lam) * ‖v‖ :=
  hd.2.2.2.2.2.2 ht hs hts e he v (hd.one_sub_mem_ker hs v)

/-- Monotonicity of `HasDichotomyWith` under subset inclusion. -/
theorem mono (hsub : J' ⊆ J) (hd : HasDichotomyWith T h J P D lam) :
    HasDichotomyWith T h J' P D lam :=
  ⟨hd.pos_D, hd.pos_lam,
   fun _ ht ↦ hd.idempotent (hsub ht),
   fun _ _ ht hs hst ↦ hd.comm (hsub ht) (hsub hs) hst,
   fun _ _ ht hs hst ↦ hd.unstable_equiv (hsub ht) (hsub hs) hst,
   fun _ _ ht hs hst ↦ hd.norm_stable_le (hsub ht) (hsub hs) hst,
   fun _ _ ht hs hts e he v hv ↦ hd.2.2.2.2.2.2 (hsub ht) (hsub hs) hts e he v hv⟩

/-- Congruence of `HasDichotomyWith` when two growth functions agree on `J`. -/
theorem congr {h₁ h₂ : ℝ → ℝ} (heq : Set.EqOn h₁ h₂ J) :
    HasDichotomyWith T h₁ J P D lam ↔ HasDichotomyWith T h₂ J P D lam := by
  simp only [hasDichotomyWith_iff]
  constructor <;>
    · rintro ⟨hD, hlam, hP, hcomm, heqiv, hstab, hunstab⟩
      refine ⟨hD, hlam, hP, hcomm, heqiv, ?_, ?_⟩
      · intro t s ht hs hst
        simpa only [heq ht, heq hs] using hstab ht hs hst
      · intro t s ht hs hts e he v hv
        simpa only [heq ht, heq hs] using hunstab ht hs hts e he v hv

/-- Uniform stable projection bound `‖P s‖ ≤ D` when `T s s = id` and `h s ≠ 0`. -/
theorem norm_proj_le (hd : HasDichotomyWith T h J P D lam) {s : ℝ} (hs : s ∈ J)
    (hTss : T s s = ContinuousLinearMap.id 𝕜 X) (hhs : h s ≠ 0) :
    ‖P s‖ ≤ D := by
  have h1 := hd.norm_stable_le hs hs le_rfl
  rw [hTss, ContinuousLinearMap.id_comp, div_self hhs, Real.one_rpow, mul_one] at h1
  exact h1

/-- Uniform unstable projection bound `‖1 - P s‖ ≤ D` when `T s s = id` and `h s ≠ 0`. -/
theorem norm_id_sub_proj_le (hd : HasDichotomyWith T h J P D lam) {s : ℝ} (hs : s ∈ J)
    (hTss : T s s = ContinuousLinearMap.id 𝕜 X) (hhs : h s ≠ 0) :
    ‖1 - P s‖ ≤ D := by
  rcases hd.unstable_equiv hs hs le_rfl with ⟨e, he⟩
  refine ContinuousLinearMap.opNorm_le_bound _ hd.pos_D.le fun v ↦ ?_
  have hbound := hd.norm_unstable_apply_le hs hs le_rfl e he v
  have hsymm_eq : (e.symm ⟨(1 - P s) v, hd.one_sub_mem_ker hs v⟩ : X) =
      (1 - P s) v := by
    have h1 := he (e.symm ⟨(1 - P s) v, hd.one_sub_mem_ker hs v⟩)
    rw [e.apply_symm_apply, hTss, ContinuousLinearMap.id_apply] at h1
    exact h1.symm
  rw [hsymm_eq, div_self hhs, Real.one_rpow, mul_one] at hbound
  exact hbound

/-- For any `t ≤ s` in `J`, there exists a bounded linear operator `Tu : X →L[𝕜] X` realizing
`e.symm ∘ (1 - P s)` with `‖Tu‖ ≤ D * (h s / h t) ^ (-lam)` and `Tu (P s v) = 0`. -/
theorem exists_backwardUnstableOp (hd : HasDichotomyWith T h J P D lam) {t s : ℝ}
    (ht : t ∈ J) (hs : s ∈ J) (hts : t ≤ s) :
    ∃ Tu : X →L[𝕜] X, ‖Tu‖ ≤ D * (h s / h t) ^ (-lam) ∧
      (∀ v : X, Tu (P s v) = 0) ∧
      ∀ (e : LinearMap.ker (P t : X →ₗ[𝕜] X) ≃L[𝕜] LinearMap.ker (P s : X →ₗ[𝕜] X)),
        (∀ u : LinearMap.ker (P t : X →ₗ[𝕜] X), (e u : X) = T s t u) →
        ∀ (v : X) (hv : (1 - P s) v ∈ LinearMap.ker (P s : X →ₗ[𝕜] X)),
          Tu v = (e.symm ⟨(1 - P s) v, hv⟩ : X) := by
  rcases hd.unstable_equiv hs ht hts with ⟨e₀, he₀⟩
  let ker_t := LinearMap.ker (P t : X →ₗ[𝕜] X)
  let ker_s := LinearMap.ker (P s : X →ₗ[𝕜] X)
  let q : X →L[𝕜] ker_s :=
    (1 - P s).codRestrict ker_s fun v ↦ hd.one_sub_mem_ker hs v
  let Tu : X →L[𝕜] X := ker_t.subtypeL.comp (e₀.symm.toContinuousLinearMap.comp q)
  have hnonneg : 0 ≤ D * (h s / h t) ^ (-lam) :=
    (norm_nonneg _).trans (hd.norm_stable_le hs ht hts)
  refine ⟨Tu, ?_, ?_, ?_⟩
  · refine ContinuousLinearMap.opNorm_le_bound _ hnonneg fun v ↦ ?_
    exact hd.norm_unstable_apply_le ht hs hts e₀ he₀ v
  · intro v
    have hzero : (1 - P s) (P s v) = 0 := by
      rw [← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.mul_def,
        (hd.idempotent hs).one_sub_mul_self, zero_apply]
    have hq : q (P s v) = 0 := Subtype.ext hzero
    simp only [Tu, ContinuousLinearMap.comp_apply, hq, map_zero]
  · intro e he v hv
    have heq : e = e₀ := by
      ext u
      exact (he u).trans (he₀ u).symm
    subst heq
    rfl

/-- For a two-sided evolution family on `openRay a₀`, any equivalence
`e : ker (P t) ≃L[𝕜] ker (P s)` whose forward map acts as `T s t` has inverse acting as
`T t s`. -/
theorem backwardUnstable_eq_of_isTwoSided {a₀ : WithBot ℝ}
    (hT : IsTwoSidedEvolutionFamily 𝕜 a₀ T) {t s : ℝ}
    (ht : t ∈ openRay a₀) (hs : s ∈ openRay a₀)
    (e : LinearMap.ker (P t : X →ₗ[𝕜] X) ≃L[𝕜] LinearMap.ker (P s : X →ₗ[𝕜] X))
    (he : ∀ u : LinearMap.ker (P t : X →ₗ[𝕜] X), (e u : X) = T s t u)
    (w : LinearMap.ker (P s : X →ₗ[𝕜] X)) :
    (e.symm w : X) = T t s w := by
  have h1 : T s t (e.symm w : X) = (w : X) := by
    rw [← he (e.symm w), e.apply_symm_apply]
  have h2 := congrArg (T t s) h1
  simpa only [hT.comp_inv_apply ht hs] using h2

end HasDichotomyWith

/-- Monotonicity of `HasHDichotomy` under subset inclusion. -/
theorem HasHDichotomy.mono {T : ℝ → ℝ → X →L[𝕜] X} {h : ℝ → ℝ} {J J' : Set ℝ}
    (hsub : J' ⊆ J) (hd : HasHDichotomy T h J) : HasHDichotomy T h J' := by
  rcases hd with ⟨P, D, lam, hP⟩
  exact ⟨P, D, lam, hP.mono hsub⟩

/-- Monotonicity of `HasExpDichotomy` under subset inclusion. -/
theorem HasExpDichotomy.mono {T : ℝ → ℝ → X →L[𝕜] X} {J J' : Set ℝ}
    (hsub : J' ⊆ J) (hd : HasExpDichotomy T J) : HasExpDichotomy T J' :=
  HasHDichotomy.mono hsub hd

/-- For a two-sided invertible evolution family `T` on `openRay a₀` and `J ⊆ openRay a₀`,
`HasDichotomyWith T h J P D lam` reduces to idempotence, forward invariance, forward stable
contraction on `P s`, and backward unstable contraction on `1 - P s`. -/
theorem IsTwoSidedEvolutionFamily.hasDichotomyWith_iff {a₀ : WithBot ℝ}
    {T : ℝ → ℝ → X →L[𝕜] X} (hT : IsTwoSidedEvolutionFamily 𝕜 a₀ T)
    {h : ℝ → ℝ} {J : Set ℝ} (hJ : J ⊆ openRay a₀)
    {P : ℝ → X →L[𝕜] X} {D lam : ℝ} :
    HasDichotomyWith T h J P D lam ↔
      0 < D ∧ 0 < lam ∧
      (∀ ⦃t : ℝ⦄, t ∈ J → IsIdempotentElem (P t)) ∧
      (∀ ⦃t s : ℝ⦄, t ∈ J → s ∈ J → s ≤ t → (P t).comp (T t s) = (T t s).comp (P s)) ∧
      (∀ ⦃t s : ℝ⦄, t ∈ J → s ∈ J → s ≤ t →
        ‖(T t s).comp (P s)‖ ≤ D * (h t / h s) ^ (-lam)) ∧
      (∀ ⦃t s : ℝ⦄, t ∈ J → s ∈ J → t ≤ s →
        ‖(T t s).comp (1 - P s)‖ ≤ D * (h s / h t) ^ (-lam)) := by
  constructor
  · intro hd
    refine ⟨hd.pos_D, hd.pos_lam, fun _ ht ↦ hd.idempotent ht,
      fun _ _ ht hs hst ↦ hd.comm ht hs hst, fun _ _ ht hs hst ↦ hd.norm_stable_le ht hs hst, ?_⟩
    intro t s ht hs hts
    rcases hd.unstable_equiv hs ht hts with ⟨e, he⟩
    have hnonneg : 0 ≤ D * (h s / h t) ^ (-lam) :=
      (norm_nonneg _).trans (hd.norm_stable_le hs ht hts)
    refine ContinuousLinearMap.opNorm_le_bound _ hnonneg fun v ↦ ?_
    have hv := hd.one_sub_mem_ker hs v
    have heq := HasDichotomyWith.backwardUnstable_eq_of_isTwoSided hT (hJ ht) (hJ hs) e he
      ⟨(1 - P s) v, hv⟩
    have hle := hd.norm_unstable_apply_le ht hs hts e he v
    rw [heq] at hle
    exact hle
  · rintro ⟨hD, hlam, hP, hcomm, hstab, hunstab⟩
    refine ⟨hD, hlam, hP, hcomm, ?_, hstab, ?_⟩
    · intro t s ht hs hst
      have hcomm_inv : (P s).comp (T s t) = (T s t).comp (P t) :=
        calc
          (P s).comp (T s t)
              = ((T s t).comp (T t s)).comp ((P s).comp (T s t)) := by
                rw [hT.comp_inv (hJ hs) (hJ ht), ContinuousLinearMap.id_comp]
          _ = (T s t).comp (((T t s).comp (P s)).comp (T s t)) := by
              simp only [ContinuousLinearMap.comp_assoc]
          _ = (T s t).comp (((P t).comp (T t s)).comp (T s t)) := by
              rw [hcomm ht hs hst]
          _ = (T s t).comp ((P t).comp ((T t s).comp (T s t))) := by
              simp only [ContinuousLinearMap.comp_assoc]
          _ = (T s t).comp (P t) := by
              rw [hT.comp_inv (hJ ht) (hJ hs), ContinuousLinearMap.comp_id]
      have hmap_fwd : ∀ u : LinearMap.ker (P s : X →ₗ[𝕜] X),
          T t s u ∈ LinearMap.ker (P t : X →ₗ[𝕜] X) := by
        intro u
        rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, ← ContinuousLinearMap.comp_apply,
          hcomm ht hs hst, ContinuousLinearMap.comp_apply]
        have hu : P s u = 0 := by
          simpa only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe] using u.2
        rw [hu, map_zero]
      have hmap_bwd : ∀ w : LinearMap.ker (P t : X →ₗ[𝕜] X),
          T s t w ∈ LinearMap.ker (P s : X →ₗ[𝕜] X) := by
        intro w
        rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, ← ContinuousLinearMap.comp_apply,
          hcomm_inv, ContinuousLinearMap.comp_apply]
        have hw : P t w = 0 := by
          simpa only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe] using w.2
        rw [hw, map_zero]
      let fwd : LinearMap.ker (P s : X →ₗ[𝕜] X) →L[𝕜] LinearMap.ker (P t : X →ₗ[𝕜] X) :=
        ((T t s).comp (LinearMap.ker (P s : X →ₗ[𝕜] X)).subtypeL).codRestrict _ hmap_fwd
      let bwd : LinearMap.ker (P t : X →ₗ[𝕜] X) →L[𝕜] LinearMap.ker (P s : X →ₗ[𝕜] X) :=
        ((T s t).comp (LinearMap.ker (P t : X →ₗ[𝕜] X)).subtypeL).codRestrict _ hmap_bwd
      refine ⟨{
        toFun := fwd
        invFun := bwd
        map_add' := fwd.map_add
        map_smul' := fwd.map_smul
        left_inv := fun u ↦ Subtype.ext (hT.comp_inv_apply (hJ hs) (hJ ht) u)
        right_inv := fun w ↦ Subtype.ext (hT.comp_inv_apply (hJ ht) (hJ hs) w)
        continuous_toFun := fwd.continuous
        continuous_invFun := bwd.continuous }, fun _ ↦ rfl⟩
    · intro t s ht hs hts e he v hv
      have heq := HasDichotomyWith.backwardUnstable_eq_of_isTwoSided hT (hJ ht) (hJ hs) e he
        ⟨(1 - P s) v, hv⟩
      rw [heq]
      calc
        ‖T t s ((1 - P s) v)‖ = ‖((T t s).comp (1 - P s)) v‖ := rfl
        _ ≤ ‖(T t s).comp (1 - P s)‖ * ‖v‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ D * (h s / h t) ^ (-lam) * ‖v‖ :=
            mul_le_mul_of_nonneg_right (hunstab ht hs hts) (norm_nonneg v)

/-- Simplified characterization of `HasExpDichotomyWith` for a two-sided evolution family `T` on
`openRay a₀` and `J ⊆ openRay a₀`. -/
theorem IsTwoSidedEvolutionFamily.hasExpDichotomyWith_iff {a₀ : WithBot ℝ}
    {T : ℝ → ℝ → X →L[𝕜] X} (hT : IsTwoSidedEvolutionFamily 𝕜 a₀ T)
    {J : Set ℝ} (hJ : J ⊆ openRay a₀)
    {P : ℝ → X →L[𝕜] X} {D lam : ℝ} :
    HasExpDichotomyWith T J P D lam ↔
      0 < D ∧ 0 < lam ∧
      (∀ ⦃t : ℝ⦄, t ∈ J → IsIdempotentElem (P t)) ∧
      (∀ ⦃t s : ℝ⦄, t ∈ J → s ∈ J → s ≤ t → (P t).comp (T t s) = (T t s).comp (P s)) ∧
      (∀ ⦃t s : ℝ⦄, t ∈ J → s ∈ J → s ≤ t →
        ‖(T t s).comp (P s)‖ ≤ D * Real.exp (-lam * (t - s))) ∧
      (∀ ⦃t s : ℝ⦄, t ∈ J → s ∈ J → t ≤ s →
        ‖(T t s).comp (1 - P s)‖ ≤ D * Real.exp (-lam * (s - t))) := by
  rw [hasExpDichotomyWith_def, hT.hasDichotomyWith_iff hJ]
  simp only [exp_div_rpow]

end Dichotomy

section Witnesses

/-- The constant identity family on `ℝ` is a two-sided evolution family on
`openRay ⊥ = Set.univ`. -/
theorem isTwoSidedEvolutionFamily_id :
    IsTwoSidedEvolutionFamily ℝ ⊥ (fun _ _ ↦ ContinuousLinearMap.id ℝ ℝ) := by
  refine ⟨⟨fun _ _ ↦ rfl, fun _ _ _ _ _ _ ↦ rfl, fun _ _ _ ↦ continuousOn_const⟩,
    fun _ _ _ _ _ _ ↦ rfl⟩

/-- The constant identity family on `ℝ` has exponential bounded growth on every `J : Set ℝ`. -/
theorem hasExpBoundedGrowthOn_id (J : Set ℝ) :
    HasExpBoundedGrowthOn (fun _ _ ↦ ContinuousLinearMap.id ℝ ℝ) J := by
  rw [hasExpBoundedGrowthOn_iff]
  refine ⟨1, zero_lt_one, 1, zero_lt_one, fun t s _ _ hst ↦ ?_⟩
  rw [ContinuousLinearMap.norm_id, one_mul]
  exact Real.one_le_exp (by linarith)

/-- The constant identity family on `ℝ` has exponential bounded decay on every `J : Set ℝ`. -/
theorem hasExpBoundedDecayOn_id (J : Set ℝ) :
    HasExpBoundedDecayOn (fun _ _ ↦ ContinuousLinearMap.id ℝ ℝ) J := by
  rw [hasExpBoundedDecayOn_iff]
  refine ⟨1, zero_lt_one, 1, zero_lt_one, fun t s _ _ hts ↦ ?_⟩
  rw [ContinuousLinearMap.norm_id, one_mul]
  exact Real.one_le_exp (by linarith)

/-- Negative witness: the identity evolution family on `ℝ` does not admit an exponential dichotomy
on `[0, ∞)`. -/
theorem not_hasExpDichotomy_id :
    ¬ HasExpDichotomy (fun _ _ ↦ ContinuousLinearMap.id ℝ ℝ) (Set.Ici 0) := by
  rintro ⟨P, D, lam, hd⟩
  rw [← hasExpDichotomyWith_def,
    isTwoSidedEvolutionFamily_id.hasExpDichotomyWith_iff
      (by simp : Set.Ici (0 : ℝ) ⊆ openRay ⊥)] at hd
  rcases hd with ⟨hD, hlam, hP, hcomm, hstab, hunstab⟩
  have h0 : (0 : ℝ) ∈ Set.Ici (0 : ℝ) := Set.mem_Ici.mpr le_rfl
  have hidem : P 0 (P 0 1) = P 0 1 := by
    have h := congrArg (fun f : ℝ →L[ℝ] ℝ ↦ f 1) (hP h0).eq
    simpa only [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply] using h
  have hlin : ∀ x : ℝ, P 0 x = x * P 0 1 := fun x ↦ by
    simpa only [smul_eq_mul, mul_one] using (P 0).map_smul x 1
  have hsq : P 0 1 * P 0 1 = P 0 1 := by
    rw [hlin (P 0 1)] at hidem
    exact hidem
  have hc : P 0 1 = 0 ∨ P 0 1 = 1 := by
    have hfac : P 0 1 * (P 0 1 - 1) = 0 := by linarith
    rcases mul_eq_zero.mp hfac with h | h
    · exact Or.inl h
    · exact Or.inr (sub_eq_zero.mp h)
  let t : ℝ := max 0 ((Real.log (D + 1) + 1) / lam)
  have ht : t ∈ Set.Ici (0 : ℝ) := le_max_left _ _
  have h_small : D * Real.exp (-lam * t) < 1 := by
    have hge : (Real.log (D + 1) + 1) / lam ≤ t := le_max_right _ _
    have hlamt : Real.log (D + 1) + 1 ≤ lam * t := by
      have := mul_le_mul_of_nonneg_left hge hlam.le
      rwa [mul_div_cancel₀ _ hlam.ne'] at this
    have hexp : Real.exp (-lam * t) < (D + 1)⁻¹ := by
      rw [neg_mul, Real.exp_neg, inv_lt_inv₀ (Real.exp_pos _) (by linarith)]
      calc
        D + 1 = Real.exp (Real.log (D + 1)) := (Real.exp_log (by linarith)).symm
        _ < Real.exp (lam * t) := Real.exp_lt_exp.mpr (by linarith)
    calc
      D * Real.exp (-lam * t) < D * (D + 1)⁻¹ := mul_lt_mul_of_pos_left hexp hD
      _ = D / (D + 1) := by rw [div_eq_mul_inv]
      _ < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  rcases hc with hc0 | hc1
  · have hP0 : P 0 = 0 :=
      ContinuousLinearMap.ext fun x ↦ by simp only [hlin x, hc0, mul_zero, zero_apply]
    have hPt : P t = 0 := by
      have h := hcomm ht h0 ht
      simpa only [ContinuousLinearMap.comp_id, ContinuousLinearMap.id_comp, hP0] using h
    have hb := hunstab h0 ht ht
    rw [ContinuousLinearMap.id_comp, hPt, sub_zero, ContinuousLinearMap.one_def,
      ContinuousLinearMap.norm_id, sub_zero] at hb
    linarith
  · have hP0 : P 0 = ContinuousLinearMap.id ℝ ℝ :=
      ContinuousLinearMap.ext fun x ↦ by
        simp only [hlin x, hc1, mul_one, ContinuousLinearMap.id_apply]
    have hb := hstab ht h0 ht
    rw [ContinuousLinearMap.id_comp, hP0, ContinuousLinearMap.norm_id, sub_zero] at hb
    linarith

/-- Positive witness: the contracting scalar evolution family `t, s ↦ exp(-(t - s)) • id` on `ℝ`
is a two-sided evolution family on `openRay ⊥ = Set.univ`. -/
theorem isTwoSidedEvolutionFamily_expNeg :
    IsTwoSidedEvolutionFamily ℝ ⊥
      (fun t s ↦ Real.exp (-(t - s)) • ContinuousLinearMap.id ℝ ℝ) := by
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · intro t _
    simp only [sub_self, neg_zero, Real.exp_zero, one_smul]
  · intro t s r _ _ _
    ext
    simp only [ContinuousLinearMap.comp_apply, smul_apply,
      ContinuousLinearMap.id_apply, smul_eq_mul, ← mul_assoc, ← Real.exp_add]
    congr 2
    ring
  · intro s _ v
    have hcont : Continuous (fun t : ℝ ↦ Real.exp (-(t - s)) * v) :=
      (Real.continuous_exp.comp (continuous_id.sub continuous_const).neg).mul continuous_const
    simpa only [smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul] using
      hcont.continuousOn
  · intro t s r _ _ _
    ext
    simp only [ContinuousLinearMap.comp_apply, smul_apply,
      ContinuousLinearMap.id_apply, smul_eq_mul, ← mul_assoc, ← Real.exp_add]
    congr 2
    ring

/-- Positive witness: the contracting scalar evolution family `t, s ↦ exp(-(t - s)) • id` admits
an exponential dichotomy on `[0, ∞)` (with `P = id`, `D = 1`, `lam = 1`). -/
theorem hasExpDichotomy_expNeg :
    HasExpDichotomy (fun t s ↦ Real.exp (-(t - s)) • ContinuousLinearMap.id ℝ ℝ) (Set.Ici 0) := by
  refine ⟨fun _ ↦ ContinuousLinearMap.id ℝ ℝ, 1, 1, ?_⟩
  rw [← hasExpDichotomyWith_def,
    isTwoSidedEvolutionFamily_expNeg.hasExpDichotomyWith_iff
      (by simp : Set.Ici (0 : ℝ) ⊆ openRay ⊥)]
  refine ⟨zero_lt_one, zero_lt_one, ?_, ?_, ?_, ?_⟩
  · intro _ _
    rfl
  · intro _ _ _ _ _
    rfl
  · intro t s _ _ _
    rw [ContinuousLinearMap.comp_id, norm_smul, ContinuousLinearMap.norm_id, mul_one,
      Real.norm_of_nonneg (Real.exp_pos _).le, one_mul, neg_one_mul]
  · intro t s _ _ _
    rw [ContinuousLinearMap.one_def, sub_self, ContinuousLinearMap.comp_zero, norm_zero]
    positivity

end Witnesses

end PaperLib.Dynamics
