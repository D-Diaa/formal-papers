module

public import PaperLib.Dynamics.Ergodic.ErgodicBasin
public import PaperLib.Probability.StatisticalMechanics.LocalSpecification
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Dynamics.SymbolicDynamics.Basic
public import Mathlib.MeasureTheory.Constructions.Cylinders
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic

/-!
# `g`-Functions, `g`-Chains, and `g`-Measures on Two-Sided Full Shifts

This module develops the core ergodic and probabilistic definitions for normalized transition
functions (`g`-functions), adapted one-step conditional chains (`g`-chains), and shift-invariant
`g`-measures on two-sided sequence spaces `ℤ → S` (Keane 1972; Walters 1975; Berbee 1987).

## Main declarations

* `ProbabilityTheory.configAgreeOn`, `ProbabilityTheory.configRatioInf`,
  `ProbabilityTheory.configERatioInf`, `ProbabilityTheory.configERatioSup`,
  `ProbabilityTheory.configRatioSup`: coordinatewise agreement on subsets of an index set and
  multiplicative ratio variations of real-valued observables on configuration spaces.
* `ProbabilityTheory.tendsto_configRatioSup_Icc_neg_zero_one`: uniform-continuity convergence of
  finite-past ratio variations to `1` for positive continuous functions depending on nonpositive
  coordinates.
* `ProbabilityTheory.IsGFunction`, `ProbabilityTheory.IsGChain`, `ProbabilityTheory.IsGMeasure`:
  normalized past-measurable transition functions, one-step past-conditioned chains, and
  shift-invariant `g`-measures on `ℤ → S`.
* `ProbabilityTheory.tendsto_sum_Icc_ceil_zpow_iff`: base-invariance of vanishing lacunary block
  sums over geometric intervals `Finset.Icc ⌈λ ^ (n - 1)⌉₊ ⌈λ ^ n⌉₊`.
* `ProbabilityTheory.HulseGChainBernoulliHypothesis`,
  `ProbabilityTheory.BergerConacheJohanssonObergHypothesis`: canonical conditional hypotheses for
  lacunary square-logarithmic uniqueness/Bernoullicity of `g`-chains and square-root logarithmic
  uniqueness of `g`-measures.
-/

public section

universe u

open MeasureTheory hiding cylinder
open SymbolicDynamics.FullShift Set Filter Topology
open scoped ENNReal Topology

namespace ProbabilityTheory

/-! ### Coordinate agreement and multiplicative ratio variations -/

section ConfigRatio

/-- Two configurations `x, y : I → S` agree on a region `Λ : Set I` if `x i = y i` for every
coordinate `i ∈ Λ`. -/
def configAgreeOn {I S : Type*} (Λ : Set I) (x y : I → S) : Prop :=
  ∀ i ∈ Λ, x i = y i

theorem configAgreeOn_def {I S : Type*} (Λ : Set I) (x y : I → S) :
    configAgreeOn Λ x y = (∀ i ∈ Λ, x i = y i) := by
  rfl

@[simp, grind =]
theorem configAgreeOn_iff {I S : Type*} {Λ : Set I} {x y : I → S} :
    configAgreeOn Λ x y ↔ ∀ i ∈ Λ, x i = y i := by
  rfl

theorem configAgreeOn_refl {I S : Type*} (Λ : Set I) (x : I → S) :
    configAgreeOn Λ x x :=
  fun _ _ ↦ rfl

theorem configAgreeOn_symm {I S : Type*} {Λ : Set I} {x y : I → S}
    (h : configAgreeOn Λ x y) : configAgreeOn Λ y x :=
  fun i hi ↦ (h i hi).symm

theorem configAgreeOn_trans {I S : Type*} {Λ : Set I} {x y z : I → S}
    (hxy : configAgreeOn Λ x y) (hyz : configAgreeOn Λ y z) :
    configAgreeOn Λ x z :=
  fun i hi ↦ (hxy i hi).trans (hyz i hi)

theorem configAgreeOn_mono {I S : Type*} {Λ₁ Λ₂ : Set I} {x y : I → S}
    (hsub : Λ₁ ⊆ Λ₂) (h : configAgreeOn Λ₂ x y) :
    configAgreeOn Λ₁ x y :=
  fun i hi ↦ h i (hsub hi)

/-- Real-valued infimum of `f x / f y` over pairs of configurations agreeing on `Λ`. -/
noncomputable def configRatioInf {I S : Type*} (Λ : Set I) (f : (I → S) → ℝ) : ℝ :=
  sInf {r : ℝ | ∃ x y, configAgreeOn Λ x y ∧ r = f x / f y}

theorem configRatioInf_def {I S : Type*} (Λ : Set I) (f : (I → S) → ℝ) :
    configRatioInf Λ f = sInf {r : ℝ | ∃ x y, configAgreeOn Λ x y ∧ r = f x / f y} := by
  rfl

/-- Extended-nonnegative-real infimum of `ENNReal.ofReal (f x / f y)` over pairs of configurations
agreeing on `Λ`. -/
noncomputable def configERatioInf {I S : Type*} (Λ : Set I) (f : (I → S) → ℝ) : ℝ≥0∞ :=
  ⨅ (x : I → S) (y : I → S) (_ : configAgreeOn Λ x y), ENNReal.ofReal (f x / f y)

theorem configERatioInf_def {I S : Type*} (Λ : Set I) (f : (I → S) → ℝ) :
    configERatioInf Λ f =
      ⨅ (x : I → S) (y : I → S) (_ : configAgreeOn Λ x y), ENNReal.ofReal (f x / f y) := by
  rfl

/-- Extended-nonnegative-real supremum of `ENNReal.ofReal (f x / f y)` over pairs of configurations
agreeing on `Λ`. -/
noncomputable def configERatioSup {I S : Type*} (Λ : Set I) (f : (I → S) → ℝ) : ℝ≥0∞ :=
  ⨆ (x : I → S) (y : I → S) (_ : configAgreeOn Λ x y), ENNReal.ofReal (f x / f y)

theorem configERatioSup_def {I S : Type*} (Λ : Set I) (f : (I → S) → ℝ) :
    configERatioSup Λ f =
      ⨆ (x : I → S) (y : I → S) (_ : configAgreeOn Λ x y), ENNReal.ofReal (f x / f y) := by
  rfl

/-- Real-valued supremum ratio variation `(configERatioSup Λ f).toReal` over pairs of
configurations agreeing on `Λ`. -/
noncomputable def configRatioSup {I S : Type*} (Λ : Set I) (f : (I → S) → ℝ) : ℝ :=
  (configERatioSup Λ f).toReal

theorem configRatioSup_def {I S : Type*} (Λ : Set I) (f : (I → S) → ℝ) :
    configRatioSup Λ f = (configERatioSup Λ f).toReal := by
  rfl

/-- For a nonnegative observable `f`, `configRatioInf Λ f` is nonnegative. -/
theorem configRatioInf_nonneg {I S : Type*} (Λ : Set I) {f : (I → S) → ℝ}
    (hf : ∀ x, 0 ≤ f x) : 0 ≤ configRatioInf Λ f := by
  apply Real.sInf_nonneg
  rintro r ⟨x, y, -, rfl⟩
  exact div_nonneg (hf x) (hf y)

/-- If `f` is nonnegative and `x, y` agree on `Λ`, then `configRatioInf Λ f ≤ f x / f y`. -/
theorem configRatioInf_le_div {I S : Type*} {Λ : Set I} {f : (I → S) → ℝ}
    (hf : ∀ x, 0 ≤ f x) {x y : I → S} (hxy : configAgreeOn Λ x y) :
    configRatioInf Λ f ≤ f x / f y := by
  refine csInf_le ⟨0, ?_⟩ ⟨x, y, hxy, rfl⟩
  rintro r ⟨u, v, -, rfl⟩
  exact div_nonneg (hf u) (hf v)

/-- For a nonnegative observable on a nonempty alphabet, `configRatioInf Λ f ≤ 1`. -/
theorem configRatioInf_le_one {I S : Type*} [Nonempty S] (Λ : Set I) {f : (I → S) → ℝ}
    (hf : ∀ x, 0 ≤ f x) : configRatioInf Λ f ≤ 1 := by
  inhabit S
  let x₀ : I → S := fun _ ↦ default
  have hle := configRatioInf_le_div hf (configAgreeOn_refl Λ x₀)
  by_cases h0 : f x₀ = 0
  · rw [h0, zero_div] at hle
    exact hle.trans zero_le_one
  · rwa [div_self h0] at hle

/-- Greatest-lower-bound criterion for `configRatioInf Λ f` on a nonempty alphabet. -/
theorem le_configRatioInf {I S : Type*} [Nonempty S] {Λ : Set I} {f : (I → S) → ℝ} {c : ℝ}
    (hc : ∀ x y, configAgreeOn Λ x y → c ≤ f x / f y) :
    c ≤ configRatioInf Λ f := by
  inhabit S
  refine le_csInf ⟨f (fun _ ↦ default) / f (fun _ ↦ default), fun _ ↦ default, fun _ ↦ default,
    configAgreeOn_refl Λ _, rfl⟩ ?_
  rintro r ⟨x, y, hxy, rfl⟩
  exact hc x y hxy

/-- Enlarging the agreement region increases `configRatioInf`. -/
theorem configRatioInf_mono {I S : Type*} [Nonempty S] {Λ₁ Λ₂ : Set I} {f : (I → S) → ℝ}
    (hf : ∀ x, 0 ≤ f x) (hsub : Λ₁ ⊆ Λ₂) :
    configRatioInf Λ₁ f ≤ configRatioInf Λ₂ f :=
  le_configRatioInf fun _ _ hxy ↦ configRatioInf_le_div hf (configAgreeOn_mono hsub hxy)

/-- On a nonempty alphabet, `configERatioInf Λ f ≤ 1`. -/
theorem configERatioInf_le_one {I S : Type*} [Nonempty S] (Λ : Set I) (f : (I → S) → ℝ) :
    configERatioInf Λ f ≤ 1 := by
  inhabit S
  let x₀ : I → S := fun _ ↦ default
  calc configERatioInf Λ f
      ≤ ENNReal.ofReal (f x₀ / f x₀) :=
        iInf_le_of_le x₀ (iInf_le_of_le x₀ (iInf_le_of_le (configAgreeOn_refl Λ x₀) le_rfl))
    _ ≤ 1 := by
        by_cases h0 : f x₀ = 0 <;> simp [h0]

/-- Compatibility between `configERatioInf` and `ENNReal.ofReal (configRatioInf Λ f)` for
nonnegative observables on a nonempty alphabet. -/
theorem configERatioInf_eq_ofReal_configRatioInf {I S : Type*} [Nonempty S] (Λ : Set I)
    {f : (I → S) → ℝ} (hf : ∀ x, 0 ≤ f x) :
    configERatioInf Λ f = ENNReal.ofReal (configRatioInf Λ f) := by
  apply le_antisymm
  · have hne : configERatioInf Λ f ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.one_ne_top (configERatioInf_le_one Λ f)
    rw [← ENNReal.ofReal_toReal hne]
    refine ENNReal.ofReal_le_ofReal (le_configRatioInf fun x y hxy ↦ ?_)
    have hle : configERatioInf Λ f ≤ ENNReal.ofReal (f x / f y) :=
      iInf_le_of_le x (iInf_le_of_le y (iInf_le_of_le hxy le_rfl))
    exact ENNReal.toReal_le_of_le_ofReal (div_nonneg (hf x) (hf y)) hle
  · refine le_iInf fun x ↦ le_iInf fun y ↦ le_iInf fun hxy ↦ ?_
    exact ENNReal.ofReal_le_ofReal (configRatioInf_le_div hf hxy)

/-- For a positive observable on a nonempty alphabet, `1 ≤ configERatioSup Λ f`. -/
theorem one_le_configERatioSup {I S : Type*} [Nonempty S] (Λ : Set I) {f : (I → S) → ℝ}
    (hpos : ∀ x, 0 < f x) : 1 ≤ configERatioSup Λ f := by
  inhabit S
  let x₀ : I → S := fun _ ↦ default
  have h1 : (1 : ℝ≥0∞) = ENNReal.ofReal (f x₀ / f x₀) := by
    rw [div_self (hpos x₀).ne', ENNReal.ofReal_one]
  rw [h1]
  exact le_iSup_of_le x₀ (le_iSup_of_le x₀ (le_iSup_of_le (configAgreeOn_refl Λ x₀) le_rfl))

/-- Enlarging the agreement region decreases `configERatioSup`. -/
theorem configERatioSup_mono {I S : Type*} {Λ₁ Λ₂ : Set I} (f : (I → S) → ℝ)
    (hsub : Λ₁ ⊆ Λ₂) : configERatioSup Λ₂ f ≤ configERatioSup Λ₁ f := by
  refine iSup_le fun x ↦ iSup_le fun y ↦ iSup_le fun hxy ↦ ?_
  exact le_iSup_of_le x (le_iSup_of_le y (le_iSup_of_le (configAgreeOn_mono hsub hxy) le_rfl))

/-- For a positive observable, `configERatioSup Λ f` is the reciprocal of `configERatioInf Λ f`. -/
theorem configERatioSup_eq_inv_configERatioInf {I S : Type*} (Λ : Set I) {f : (I → S) → ℝ}
    (hpos : ∀ x, 0 < f x) : configERatioSup Λ f = (configERatioInf Λ f)⁻¹ := by
  rw [configERatioInf_def, configERatioSup_def, ENNReal.inv_iInf]
  simp only [ENNReal.inv_iInf]
  apply le_antisymm
  · refine iSup_le fun x ↦ iSup_le fun y ↦ iSup_le fun hxy ↦ ?_
    have hinv : ENNReal.ofReal (f x / f y) = (ENNReal.ofReal (f y / f x))⁻¹ := by
      rw [← ENNReal.ofReal_inv_of_pos (div_pos (hpos y) (hpos x)), inv_div]
    rw [hinv]
    exact le_iSup_of_le y (le_iSup_of_le x (le_iSup_of_le (configAgreeOn_symm hxy) le_rfl))
  · refine iSup_le fun x ↦ iSup_le fun y ↦ iSup_le fun hxy ↦ ?_
    have hinv : (ENNReal.ofReal (f x / f y))⁻¹ = ENNReal.ofReal (f y / f x) := by
      rw [← ENNReal.ofReal_inv_of_pos (div_pos (hpos x) (hpos y)), inv_div]
    rw [hinv]
    exact le_iSup_of_le y (le_iSup_of_le x (le_iSup_of_le (configAgreeOn_symm hxy) le_rfl))

/-- On a compact alphabet, a positive continuous observable has finite `configERatioSup`. -/
theorem configERatioSup_ne_top_of_continuous {I S : Type*} [TopologicalSpace S] [CompactSpace S]
    (Λ : Set I) {f : (I → S) → ℝ} (hpos : ∀ x, 0 < f x) (hcont : Continuous f) :
    configERatioSup Λ f ≠ ⊤ := by
  rcases isEmpty_or_nonempty (I → S) with hempty | hne
  · simp [configERatioSup_def]
  · obtain ⟨xmin, -, hmin⟩ := isCompact_univ.exists_isMinOn univ_nonempty hcont.continuousOn
    obtain ⟨xmax, -, hmax⟩ := isCompact_univ.exists_isMaxOn univ_nonempty hcont.continuousOn
    refine ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := f xmax / f xmin)) ?_
    refine iSup_le fun x ↦ iSup_le fun y ↦ iSup_le fun _ ↦ ENNReal.ofReal_le_ofReal ?_
    exact div_le_div₀ (hpos xmax).le (hmax (mem_univ x)) (hpos xmin) (hmin (mem_univ y))

/-- On a compact nonempty alphabet, a positive continuous observable satisfies
`1 ≤ configRatioSup Λ f`. -/
theorem one_le_configRatioSup_of_continuous {I S : Type*} [Nonempty S] [TopologicalSpace S]
    [CompactSpace S] (Λ : Set I) {f : (I → S) → ℝ} (hpos : ∀ x, 0 < f x)
    (hcont : Continuous f) : 1 ≤ configRatioSup Λ f := by
  rw [configRatioSup_def, ← ENNReal.toReal_one]
  exact ENNReal.toReal_mono (configERatioSup_ne_top_of_continuous Λ hpos hcont)
    (one_le_configERatioSup Λ hpos)

/-- On a compact nonempty alphabet, a positive continuous observable satisfies
`0 < configRatioSup Λ f`. -/
theorem configRatioSup_pos_of_continuous {I S : Type*} [Nonempty S] [TopologicalSpace S]
    [CompactSpace S] (Λ : Set I) {f : (I → S) → ℝ} (hpos : ∀ x, 0 < f x)
    (hcont : Continuous f) : 0 < configRatioSup Λ f :=
  zero_lt_one.trans_le (one_le_configRatioSup_of_continuous Λ hpos hcont)

/-- Enlarging the agreement region decreases `configRatioSup` for positive continuous observables
on a compact alphabet. -/
theorem configRatioSup_mono_of_continuous {I S : Type*} [TopologicalSpace S] [CompactSpace S]
    {Λ₁ Λ₂ : Set I} {f : (I → S) → ℝ} (hpos : ∀ x, 0 < f x) (hcont : Continuous f)
    (hsub : Λ₁ ⊆ Λ₂) : configRatioSup Λ₂ f ≤ configRatioSup Λ₁ f :=
  ENNReal.toReal_mono (configERatioSup_ne_top_of_continuous Λ₁ hpos hcont)
    (configERatioSup_mono f hsub)

/-- Submultiplicative lower bound for `configERatioInf` on intersections of agreement sets. -/
theorem configERatioInf_inter_ge {I S : Type*} (Λ₁ Λ₂ : Set I) {f : (I → S) → ℝ}
    (hpos : ∀ x, 0 < f x) :
    configERatioInf Λ₁ f * configERatioInf Λ₂ f ≤ configERatioInf (Λ₁ ∩ Λ₂) f := by
  classical
  refine le_iInf fun x ↦ le_iInf fun y ↦ le_iInf fun hxy ↦ ?_
  let z : I → S := fun i ↦ if i ∈ Λ₁ then x i else y i
  have hxz : configAgreeOn Λ₁ x z := fun i hi ↦ by simp [z, hi]
  have hzy : configAgreeOn Λ₂ z y := fun i hi ↦ by
    by_cases hi1 : i ∈ Λ₁
    · simp [z, hi1, hxy i ⟨hi1, hi⟩]
    · simp [z, hi1]
  have hmul : ENNReal.ofReal (f x / f y) =
      ENNReal.ofReal (f x / f z) * ENNReal.ofReal (f z / f y) := by
    rw [← ENNReal.ofReal_mul (div_nonneg (hpos x).le (hpos z).le),
      div_mul_div_cancel₀ (hpos z).ne']
  rw [hmul]
  exact mul_le_mul' (iInf_le_of_le x (iInf_le_of_le z (iInf_le_of_le hxz le_rfl)))
    (iInf_le_of_le z (iInf_le_of_le y (iInf_le_of_le hzy le_rfl)))

/-- Submultiplicative upper bound for `configERatioSup` on intersections of agreement sets. -/
theorem configERatioSup_inter_le {I S : Type*} (Λ₁ Λ₂ : Set I) {f : (I → S) → ℝ}
    (hpos : ∀ x, 0 < f x) :
    configERatioSup (Λ₁ ∩ Λ₂) f ≤ configERatioSup Λ₁ f * configERatioSup Λ₂ f := by
  classical
  refine iSup_le fun x ↦ iSup_le fun y ↦ iSup_le fun hxy ↦ ?_
  let z : I → S := fun i ↦ if i ∈ Λ₁ then x i else y i
  have hxz : configAgreeOn Λ₁ x z := fun i hi ↦ by simp [z, hi]
  have hzy : configAgreeOn Λ₂ z y := fun i hi ↦ by
    by_cases hi1 : i ∈ Λ₁
    · simp [z, hi1, hxy i ⟨hi1, hi⟩]
    · simp [z, hi1]
  have hmul : ENNReal.ofReal (f x / f y) =
      ENNReal.ofReal (f x / f z) * ENNReal.ofReal (f z / f y) := by
    rw [← ENNReal.ofReal_mul (div_nonneg (hpos x).le (hpos z).le),
      div_mul_div_cancel₀ (hpos z).ne']
  rw [hmul]
  exact mul_le_mul' (le_iSup_of_le x (le_iSup_of_le z (le_iSup_of_le hxz le_rfl)))
    (le_iSup_of_le z (le_iSup_of_le y (le_iSup_of_le hzy le_rfl)))

private lemma exists_finset_abs_sub_lt_of_continuous {S : Type*} [TopologicalSpace S]
    [CompactSpace S] [DiscreteTopology S] {f : (ℤ → S) → ℝ} (hcont : Continuous f)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ F : Finset ℤ, ∀ x y : ℤ → S, configAgreeOn (F : Set ℤ) x y → |f x - f y| < δ := by
  have hopen : ∀ z : ℤ → S, ∃ F : Finset ℤ,
      cylinder F z ⊆ {w : ℤ → S | |f w - f z| < δ / 2} := by
    intro z
    have hU : IsOpen {w : ℤ → S | |f w - f z| < δ / 2} :=
      isOpen_lt (hcont.sub continuous_const).norm continuous_const
    have hz : z ∈ {w : ℤ → S | |f w - f z| < δ / 2} := by simp [half_pos hδ]
    obtain ⟨F, u, hu, hsub⟩ := isOpen_pi_iff.mp hU z hz
    refine ⟨F, fun w hw ↦ hsub fun i hi ↦ ?_⟩
    rw [SymbolicDynamics.FullShift.mem_cylinder.mp hw i hi]
    exact (hu i hi).2
  choose F hF using hopen
  obtain ⟨T, hT⟩ := isCompact_univ.elim_finite_subcover (fun z ↦ cylinder (F z) z)
    (fun z ↦ SymbolicDynamics.FullShift.isOpen_cylinder (F z) z)
    (fun z _ ↦ mem_iUnion.mpr ⟨z, SymbolicDynamics.FullShift.mem_cylinder.mpr fun _ _ ↦ rfl⟩)
  refine ⟨T.biUnion F, fun x y hxy ↦ ?_⟩
  obtain ⟨z, hzT, hxz⟩ := mem_iUnion₂.mp (hT (mem_univ x))
  have hyz : y ∈ cylinder (F z) z := by
    rw [SymbolicDynamics.FullShift.mem_cylinder] at hxz ⊢
    intro i hi
    exact (hxy i (Finset.mem_biUnion.mpr ⟨z, hzT, hi⟩)).symm.trans (hxz i hi)
  have hx' : |f x - f z| < δ / 2 := hF z hxz
  have hy' : |f y - f z| < δ / 2 := hF z hyz
  calc |f x - f y|
      = |(f x - f z) - (f y - f z)| := by ring_nf
    _ ≤ |f x - f z| + |f y - f z| := abs_sub _ _
    _ < δ / 2 + δ / 2 := add_lt_add hx' hy'
    _ = δ := add_halves δ

/-- For a positive continuous observable `g : (ℤ → S) → ℝ` on a compact discrete nonempty alphabet
that depends only on nonpositive coordinates `Set.Iic 0`, the finite-past ratio variation
`configRatioSup (Set.Icc (-n) 0) g` converges to `1` as `n → ∞`. -/
theorem tendsto_configRatioSup_Icc_neg_zero_one {S : Type*} [Nonempty S] [TopologicalSpace S]
    [CompactSpace S] [DiscreteTopology S] {g : (ℤ → S) → ℝ}
    (hIic : ∀ x y, configAgreeOn (Set.Iic (0 : ℤ)) x y → g x = g y)
    (hpos : ∀ x, 0 < g x) (hcont : Continuous g) :
    Tendsto (fun n : ℕ ↦ configRatioSup (Set.Icc (-(n : ℤ)) 0) g) atTop (𝓝 1) := by
  classical
  obtain ⟨xmin, -, hmin⟩ := isCompact_univ.exists_isMinOn univ_nonempty hcont.continuousOn
  have hm_pos : 0 < g xmin := hpos xmin
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨F, hF⟩ := exists_finset_abs_sub_lt_of_continuous hcont
    (mul_pos (half_pos hε) hm_pos)
  let N : ℕ := (F.image Int.natAbs).sup id
  refine ⟨N, fun n hn ↦ ?_⟩
  have hge1 : 1 ≤ configRatioSup (Set.Icc (-(n : ℤ)) 0) g :=
    one_le_configRatioSup_of_continuous _ hpos hcont
  have hle : configRatioSup (Set.Icc (-(n : ℤ)) 0) g ≤ 1 + ε / 2 := by
    have hE : configERatioSup (Set.Icc (-(n : ℤ)) 0) g ≤ ENNReal.ofReal (1 + ε / 2) := by
      refine iSup_le fun x ↦ iSup_le fun y ↦ iSup_le fun hxy ↦ ENNReal.ofReal_le_ofReal ?_
      let y' : ℤ → S := fun i ↦ if i ≤ 0 then y i else x i
      have hy' : g y' = g y := hIic y' y fun i hi ↦ by simp [y', Set.mem_Iic.mp hi]
      have hxy' : configAgreeOn (F : Set ℤ) x y' := by
        intro i hi
        by_cases hi0 : i ≤ 0
        · have hiN : i.natAbs ≤ N := Finset.le_sup (f := id) (Finset.mem_image_of_mem _ hi)
          have hin : -(n : ℤ) ≤ i := by omega
          simpa [y', hi0] using hxy i ⟨hin, hi0⟩
        · simp [y', hi0]
      have hdiff : g x - g y ≤ ε / 2 * g xmin :=
        (le_abs_self _).trans (by simpa [hy'] using (hF x y' hxy').le)
      have hgy_pos : 0 < g y := hpos y
      have hgy_ge : g xmin ≤ g y := hmin (mem_univ y)
      rw [div_le_iff₀ hgy_pos]
      nlinarith
    calc configRatioSup (Set.Icc (-(n : ℤ)) 0) g
        ≤ (ENNReal.ofReal (1 + ε / 2)).toReal :=
          ENNReal.toReal_mono ENNReal.ofReal_ne_top hE
      _ = 1 + ε / 2 := ENNReal.toReal_ofReal (by linarith)
  rw [Real.dist_eq, abs_of_nonneg (by linarith)]
  linarith

end ConfigRatio

/-! ### `g`-Functions, `g`-chains, and `g`-measures -/

section GDefs

/-- A normalized transition function (`g`-function) on `ℤ → S` is a nonnegative function
measurable with respect to the nonpositive coordinate σ-algebra `cylinderEvents (Set.Iic 0)` whose
single-site conditional weights at coordinate `0` sum to `1` everywhere. -/
def IsGFunction {S : Type*} [Fintype S] [MeasurableSpace S] (g : (ℤ → S) → ℝ) : Prop :=
  Measurable[cylinderEvents (Set.Iic (0 : ℤ))] g ∧ (∀ x, 0 ≤ g x) ∧
    ∀ x, (∑ s : S, g (updateCoord x 0 s)) = 1

theorem isGFunction_def {S : Type*} [Fintype S] [MeasurableSpace S] (g : (ℤ → S) → ℝ) :
    IsGFunction g = (Measurable[cylinderEvents (Set.Iic (0 : ℤ))] g ∧ (∀ x, 0 ≤ g x) ∧
      ∀ x, (∑ s : S, g (updateCoord x 0 s)) = 1) := by
  rfl

@[simp, grind =]
theorem isGFunction_iff {S : Type*} [Fintype S] [MeasurableSpace S] {g : (ℤ → S) → ℝ} :
    IsGFunction g ↔ Measurable[cylinderEvents (Set.Iic (0 : ℤ))] g ∧ (∀ x, 0 ≤ g x) ∧
      ∀ x, (∑ s : S, g (updateCoord x 0 s)) = 1 := by
  rfl

theorem IsGFunction.nonneg {S : Type*} [Fintype S] [MeasurableSpace S] {g : (ℤ → S) → ℝ}
    (hg : IsGFunction g) (x : ℤ → S) : 0 ≤ g x :=
  hg.2.1 x

theorem IsGFunction.le_one {S : Type*} [Fintype S] [MeasurableSpace S] {g : (ℤ → S) → ℝ}
    (hg : IsGFunction g) (x : ℤ → S) : g x ≤ 1 := by
  calc g x
      = g (updateCoord x 0 (x 0)) := by rw [updateCoord_self]
    _ ≤ ∑ s : S, g (updateCoord x 0 s) :=
        Finset.single_le_sum (fun s _ ↦ hg.nonneg _) (Finset.mem_univ (x 0))
    _ = 1 := hg.2.2 x

theorem IsGFunction.measurable {S : Type*} [Fintype S] [MeasurableSpace S] {g : (ℤ → S) → ℝ}
    (hg : IsGFunction g) : Measurable g :=
  hg.1.mono cylinderEvents_le_pi le_rfl

/-- A `g`-function takes equal values on any two configurations agreeing on `Set.Iic 0`. -/
theorem IsGFunction.eq_of_configAgreeOn_Iic_zero {S : Type*} [Fintype S] [MeasurableSpace S]
    {g : (ℤ → S) → ℝ} (hg : IsGFunction g) {x y : ℤ → S}
    (hxy : configAgreeOn (Set.Iic (0 : ℤ)) x y) : g x = g y := by
  let mxy : MeasurableSpace (ℤ → S) :=
    { MeasurableSet' A := x ∈ A ↔ y ∈ A
      measurableSet_empty := Iff.rfl
      measurableSet_compl _ h := not_congr h
      measurableSet_iUnion f hf := by simp only [mem_iUnion]; exact exists_congr hf }
  have hle : cylinderEvents (X := fun _ : ℤ ↦ S) (Set.Iic (0 : ℤ)) ≤ mxy := by
    refine iSup₂_le fun i hi A hA ↦ ?_
    rcases hA with ⟨B, -, rfl⟩
    change x ∈ (fun z : ℤ → S ↦ z i) ⁻¹' B ↔ y ∈ (fun z : ℤ → S ↦ z i) ⁻¹' B
    simp only [mem_preimage, hxy i hi]
  have hpre : MeasurableSet[mxy] (g ⁻¹' {g y}) :=
    hle _ (hg.1 (measurableSet_singleton (g y)))
  exact hpre.mpr rfl

/-- Uniform-continuity convergence `configRatioSup (Set.Icc (-n) 0) g → 1` for positive continuous
`g`-functions on finite discrete nonempty alphabets. -/
theorem IsGFunction.tendsto_configRatioSup_Icc_neg_zero_one {S : Type*} [Fintype S] [Nonempty S]
    [TopologicalSpace S] [DiscreteTopology S] [MeasurableSpace S] {g : (ℤ → S) → ℝ}
    (hg : IsGFunction g) (hpos : ∀ x, 0 < g x) (hcont : Continuous g) :
    Tendsto (fun n : ℕ ↦ configRatioSup (Set.Icc (-(n : ℤ)) 0) g) atTop (𝓝 1) :=
  ProbabilityTheory.tendsto_configRatioSup_Icc_neg_zero_one
    (fun _ _ hxy ↦ hg.eq_of_configAgreeOn_Iic_zero hxy) hpos hcont

/-- For any `n : ℤ` and `s : S`, `x ↦ g (shift n (updateCoord x n s))` is measurable with respect
to the strict past `cylinderEvents (Set.Iic (n - 1))`. -/
theorem IsGFunction.measurable_shift_updateCoord {S : Type*} [Fintype S] [MeasurableSpace S]
    {g : (ℤ → S) → ℝ} (hg : IsGFunction g) (n : ℤ) (s : S) :
    Measurable[cylinderEvents (Set.Iic (n - 1))] (fun x ↦ g (shift n (updateCoord x n s))) := by
  refine hg.1.comp ?_
  rw [measurable_cylinderEvents_iff]
  intro i hi
  by_cases hi0 : i = 0
  · subst hi0
    have hconst : (fun x : ℤ → S ↦ shift n (updateCoord x n s) 0) = fun _ ↦ s := by
      ext x
      simp [SymbolicDynamics.FullShift.shift_apply]
    rw [hconst]
    exact measurable_const
  · have hni : n + i ≠ n := by omega
    have hmem : n + i ∈ Set.Iic (n - 1) := by
      have : i ≤ 0 := hi
      change n + i ≤ n - 1
      omega
    have heval : (fun x : ℤ → S ↦ shift n (updateCoord x n s) i) = fun x ↦ x (n + i) := by
      ext x
      simp [SymbolicDynamics.FullShift.shift_apply, updateCoord_of_ne hni]
    rw [heval]
    exact measurable_cylinderEvent_apply hmem

/-- A probability measure `μ` on `ℤ → S` is a `g`-chain if at every site `n : ℤ` and symbol
`s : S`, the conditional probability of `[s]_n` given the strict past `Set.Iic (n - 1)` agrees
`μ`-almost everywhere with `x ↦ g (shift n (updateCoord x n s))`. -/
def IsGChain {S : Type*} [MeasurableSpace S] (g : (ℤ → S) → ℝ) (μ : Measure (ℤ → S)) : Prop :=
  IsProbabilityMeasure μ ∧ ∀ (n : ℤ) (s : S),
    μ[(cylinder {n} (fun _ ↦ s)).indicator (1 : (ℤ → S) → ℝ) |
      cylinderEvents (Set.Iic (n - 1))] =ᵐ[μ] fun x ↦ g (shift n (updateCoord x n s))

theorem isGChain_def {S : Type*} [MeasurableSpace S] (g : (ℤ → S) → ℝ) (μ : Measure (ℤ → S)) :
    IsGChain g μ = (IsProbabilityMeasure μ ∧ ∀ (n : ℤ) (s : S),
      μ[(cylinder {n} (fun _ ↦ s)).indicator (1 : (ℤ → S) → ℝ) |
        cylinderEvents (Set.Iic (n - 1))] =ᵐ[μ] fun x ↦ g (shift n (updateCoord x n s))) := by
  rfl

@[simp, grind =]
theorem isGChain_iff {S : Type*} [MeasurableSpace S] {g : (ℤ → S) → ℝ} {μ : Measure (ℤ → S)} :
    IsGChain g μ ↔ IsProbabilityMeasure μ ∧ ∀ (n : ℤ) (s : S),
      μ[(cylinder {n} (fun _ ↦ s)).indicator (1 : (ℤ → S) → ℝ) |
        cylinderEvents (Set.Iic (n - 1))] =ᵐ[μ] fun x ↦ g (shift n (updateCoord x n s)) := by
  rfl

theorem IsGChain.isProbabilityMeasure {S : Type*} [MeasurableSpace S] {g : (ℤ → S) → ℝ}
    {μ : Measure (ℤ → S)} (hμ : IsGChain g μ) : IsProbabilityMeasure μ :=
  hμ.1

/-- Characterization of `IsGChain` in terms of single-site cylinders `cylinder {n} z` for arbitrary
reference configurations `z : ℤ → S`. -/
theorem isGChain_iff_cylinder {S : Type*} [MeasurableSpace S] {g : (ℤ → S) → ℝ}
    {μ : Measure (ℤ → S)} :
    IsGChain g μ ↔ IsProbabilityMeasure μ ∧ ∀ (n : ℤ) (z : ℤ → S),
      μ[(cylinder {n} z).indicator (1 : (ℤ → S) → ℝ) |
        cylinderEvents (Set.Iic (n - 1))] =ᵐ[μ]
          fun x ↦ g (shift n (updateCoord x n (z n))) := by
  have hcyl : ∀ (n : ℤ) (z : ℤ → S), cylinder {n} z = cylinder {n} (fun _ ↦ z n) := by
    intro n z
    ext y
    simp [SymbolicDynamics.FullShift.mem_cylinder]
  constructor
  · rintro ⟨hprob, h⟩
    refine ⟨hprob, fun n z ↦ ?_⟩
    rw [hcyl n z]
    exact h n (z n)
  · rintro ⟨hprob, h⟩
    exact ⟨hprob, fun n s ↦ h n (fun _ ↦ s)⟩

/-- A `g`-measure on `ℤ → S` is a shift-invariant `g`-chain. -/
def IsGMeasure {S : Type*} [MeasurableSpace S] (g : (ℤ → S) → ℝ) (μ : Measure (ℤ → S)) : Prop :=
  IsGChain g μ ∧ MeasurePreserving (shift (1 : ℤ)) μ μ

theorem isGMeasure_def {S : Type*} [MeasurableSpace S] (g : (ℤ → S) → ℝ) (μ : Measure (ℤ → S)) :
    IsGMeasure g μ = (IsGChain g μ ∧ MeasurePreserving (shift (1 : ℤ)) μ μ) := by
  rfl

@[simp, grind =]
theorem isGMeasure_iff {S : Type*} [MeasurableSpace S] {g : (ℤ → S) → ℝ} {μ : Measure (ℤ → S)} :
    IsGMeasure g μ ↔ IsGChain g μ ∧ MeasurePreserving (shift (1 : ℤ)) μ μ := by
  rfl

theorem IsGMeasure.isGChain {S : Type*} [MeasurableSpace S] {g : (ℤ → S) → ℝ}
    {μ : Measure (ℤ → S)} (hμ : IsGMeasure g μ) : IsGChain g μ :=
  hμ.1

theorem IsGMeasure.isProbabilityMeasure {S : Type*} [MeasurableSpace S] {g : (ℤ → S) → ℝ}
    {μ : Measure (ℤ → S)} (hμ : IsGMeasure g μ) : IsProbabilityMeasure μ :=
  hμ.1.1

private lemma measurable_int_shift {S : Type*} [MeasurableSpace S] (n : ℤ) :
    Measurable (shift n : (ℤ → S) → (ℤ → S)) :=
  measurable_pi_iff.mpr fun i ↦ measurable_pi_apply (n + i)

private lemma shift_nat_eq_iterate {S : Type*} (k : ℕ) :
    (shift (k : ℤ) : (ℤ → S) → (ℤ → S)) = (shift (1 : ℤ))^[k] := by
  induction k with
  | zero =>
      ext x i
      simp [SymbolicDynamics.FullShift.shift_apply]
  | succ k ih =>
      rw [Function.iterate_succ', ← ih]
      ext x i
      simp only [Function.comp_apply, SymbolicDynamics.FullShift.shift_apply]
      congr 1
      omega

private lemma shift_neg_nat_eq_iterate {S : Type*} (k : ℕ) :
    (shift (-(k : ℤ)) : (ℤ → S) → (ℤ → S)) = (shift (-1 : ℤ))^[k] := by
  induction k with
  | zero =>
      ext x i
      simp [SymbolicDynamics.FullShift.shift_apply]
  | succ k ih =>
      rw [Function.iterate_succ', ← ih]
      ext x i
      simp only [Function.comp_apply, SymbolicDynamics.FullShift.shift_apply]
      congr 1
      omega

/-- Every `g`-measure is invariant under `shift n` for all `n : ℤ`. -/
theorem IsGMeasure.measurePreserving_shift {S : Type*} [MeasurableSpace S] {g : (ℤ → S) → ℝ}
    {μ : Measure (ℤ → S)} (hμ : IsGMeasure g μ) (n : ℤ) :
    MeasurePreserving (shift n) μ μ := by
  rcases Int.eq_nat_or_neg n with ⟨k, rfl | rfl⟩
  · rw [shift_nat_eq_iterate]
    exact hμ.2.iterate k
  · have hneg1 : MeasurePreserving (shift (-1 : ℤ)) μ μ := by
      refine ⟨measurable_int_shift (-1), Measure.ext fun A hA ↦ ?_⟩
      rw [Measure.map_apply (measurable_int_shift (-1)) hA,
        ← hμ.2.measure_preimage (measurable_int_shift (-1) hA).nullMeasurableSet]
      congr 1
      ext x
      have hss : shift (-1 : ℤ) (shift (1 : ℤ) x) = x := by
        ext i
        simp only [SymbolicDynamics.FullShift.shift_apply]
        congr 1
        omega
      simp [hss]
    rw [shift_neg_nat_eq_iterate]
    exact hneg1.iterate k

end GDefs

/-! ### Lacunary geometric block equivalence -/

section Lacunary

private lemma finset_Icc_subset_biUnion_range {a : ℕ → ℕ} (K : ℕ) :
    Finset.Icc (a 0) (a (K + 1)) ⊆
      (Finset.range (K + 1)).biUnion fun j ↦ Finset.Icc (a j) (a (j + 1)) := by
  induction K with
  | zero => simp
  | succ K ih =>
      intro i hi
      simp only [Finset.mem_Icc] at hi
      by_cases hle : i ≤ a (K + 1)
      · have hmem := ih (Finset.mem_Icc.mpr ⟨hi.1, hle⟩)
        exact Finset.mem_biUnion.mpr <| by
          obtain ⟨j, hj, hij⟩ := Finset.mem_biUnion.mp hmem
          exact ⟨j, Finset.mem_range.mpr ((Finset.mem_range.mp hj).trans (Nat.lt_succ_self _)),
            hij⟩
      · refine Finset.mem_biUnion.mpr ⟨K + 1, Finset.mem_range.mpr (Nat.lt_succ_self _), ?_⟩
        exact Finset.mem_Icc.mpr ⟨by omega, hi.2⟩

private lemma sum_biUnion_le_of_nonneg {ι α : Type*} [DecidableEq α] (s : Finset ι)
    (t : ι → Finset α) {f : α → ℝ} (hf : ∀ a, 0 ≤ f a) :
    ∑ a ∈ s.biUnion t, f a ≤ ∑ i ∈ s, ∑ a ∈ t i, f a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih =>
      rw [Finset.biUnion_insert, Finset.sum_insert hj]
      have hinter : 0 ≤ ∑ a ∈ t j ∩ s.biUnion t, f a := Finset.sum_nonneg fun a _ ↦ hf a
      have hunion := Finset.sum_union_inter (s₁ := t j) (s₂ := s.biUnion t) (f := f)
      linarith

private lemma tendsto_finset_sum_zero {ι α : Type*} {L : Filter α} (s : Finset ι)
    {f : ι → α → ℝ} (hf : ∀ i ∈ s, Tendsto (f i) L (𝓝 0)) :
    Tendsto (fun x ↦ ∑ i ∈ s, f i x) L (𝓝 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | @insert j s hj ih =>
      have h1 : Tendsto (f j) L (𝓝 0) := hf j (Finset.mem_insert_self j s)
      have h2 : Tendsto (fun x ↦ ∑ i ∈ s, f i x) L (𝓝 0) :=
        ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
      have hadd : Tendsto (fun x ↦ f j x + ∑ i ∈ s, f i x) L (𝓝 (0 + 0)) := h1.add h2
      simpa [Finset.sum_insert hj] using hadd

private lemma tendsto_sum_Icc_ceil_zpow_of_tendsto {b : ℕ → ℝ} (hb : ∀ i, 0 ≤ b i)
    {lam₁ lam₂ : ℝ} (hlam₁ : 1 < lam₁) (hlam₂ : 1 < lam₂)
    (h₁ : Tendsto (fun m : ℕ ↦ ∑ i ∈ Finset.Icc ⌈lam₁ ^ ((m : ℤ) - 1)⌉₊ ⌈lam₁ ^ (m : ℤ)⌉₊, b i)
      atTop (𝓝 0)) :
    Tendsto (fun n : ℕ ↦ ∑ i ∈ Finset.Icc ⌈lam₂ ^ ((n : ℤ) - 1)⌉₊ ⌈lam₂ ^ (n : ℤ)⌉₊, b i)
      atTop (𝓝 0) := by
  have hlog₁ : 0 < Real.log lam₁ := Real.log_pos hlam₁
  have hlog₂ : 0 < Real.log lam₂ := Real.log_pos hlam₂
  have hlam₁_pos : 0 < lam₁ := zero_lt_one.trans hlam₁
  have hlam₂_pos : 0 < lam₂ := zero_lt_one.trans hlam₂
  obtain ⟨K, hK⟩ := exists_nat_gt (Real.log lam₂ / Real.log lam₁)
  have hlam₂_le : lam₂ ≤ lam₁ ^ (K : ℤ) := by
    have hlt : Real.log lam₂ < (K : ℝ) * Real.log lam₁ := (div_lt_iff₀ hlog₁).mp hK
    have hexp := Real.exp_le_exp.mpr hlt.le
    rwa [Real.exp_log hlam₂_pos, mul_comm, ← Real.rpow_def_of_pos hlam₁_pos,
      Real.rpow_natCast, ← zpow_natCast] at hexp
  let m₀ : ℕ → ℕ := fun n ↦ ⌊((n : ℝ) - 1) * Real.log lam₂ / Real.log lam₁⌋₊
  have hm₀_tendsto : Tendsto m₀ atTop atTop := by
    refine tendsto_nat_floor_atTop.comp ?_
    have hlin : Tendsto (fun n : ℕ ↦ ((n : ℝ) - 1) * (Real.log lam₂ / Real.log lam₁))
        atTop atTop := by
      refine Tendsto.atTop_mul_const (div_pos hlog₂ hlog₁) ?_
      exact tendsto_atTop_add_const_right atTop (-1 : ℝ) tendsto_natCast_atTop_atTop
    simpa [mul_div_assoc] using hlin
  let S₁ : ℕ → ℝ := fun m ↦ ∑ i ∈ Finset.Icc ⌈lam₁ ^ ((m : ℤ) - 1)⌉₊ ⌈lam₁ ^ (m : ℤ)⌉₊, b i
  have hsum_tendsto :
      Tendsto (fun n : ℕ ↦ ∑ j ∈ Finset.range (K + 1), S₁ (m₀ n + j + 1)) atTop (𝓝 0) := by
    refine tendsto_finset_sum_zero (Finset.range (K + 1)) fun j _ ↦ ?_
    exact h₁.comp (tendsto_atTop_mono (fun n ↦ by omega) hm₀_tendsto)
  refine squeeze_zero' (Eventually.of_forall fun n ↦ Finset.sum_nonneg fun i _ ↦ hb i) ?_
    hsum_tendsto
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hx_nonneg : 0 ≤ ((n : ℝ) - 1) * Real.log lam₂ / Real.log lam₁ := by
    refine div_nonneg (mul_nonneg ?_ hlog₂.le) hlog₁.le
    exact sub_nonneg.mpr (by exact_mod_cast hn)
  have hfl_le : (m₀ n : ℝ) * Real.log lam₁ ≤ ((n : ℝ) - 1) * Real.log lam₂ :=
    (le_div_iff₀ hlog₁).mp (Nat.floor_le hx_nonneg)
  have hlt_fl : ((n : ℝ) - 1) * Real.log lam₂ < ((m₀ n : ℝ) + 1) * Real.log lam₁ :=
    (div_lt_iff₀ hlog₁).mp (Nat.lt_floor_add_one _)
  have hpow_lo : lam₁ ^ (m₀ n : ℤ) ≤ lam₂ ^ ((n : ℤ) - 1) := by
    have hexp := Real.exp_le_exp.mpr hfl_le
    rw [mul_comm (m₀ n : ℝ), ← Real.rpow_def_of_pos hlam₁_pos, Real.rpow_natCast, ← zpow_natCast,
      mul_comm ((n : ℝ) - 1), ← Real.rpow_def_of_pos hlam₂_pos] at hexp
    have hrpow : lam₂ ^ ((n : ℝ) - 1) = lam₂ ^ ((n : ℤ) - 1) := by
      rw [← Real.rpow_intCast lam₂ ((n : ℤ) - 1)]
      push_cast
      rfl
    rwa [hrpow] at hexp
  have hpow_hi : lam₂ ^ (n : ℤ) ≤ lam₁ ^ ((m₀ n + (K + 1) : ℕ) : ℤ) := by
    have hexp := Real.exp_le_exp.mpr hlt_fl.le
    rw [mul_comm ((n : ℝ) - 1), ← Real.rpow_def_of_pos hlam₂_pos,
      mul_comm ((m₀ n : ℝ) + 1), ← Real.rpow_def_of_pos hlam₁_pos] at hexp
    have hrpow₂ : lam₂ ^ ((n : ℝ) - 1) = lam₂ ^ ((n : ℤ) - 1) := by
      rw [← Real.rpow_intCast lam₂ ((n : ℤ) - 1)]
      push_cast
      rfl
    have hrpow₁ : lam₁ ^ ((m₀ n : ℝ) + 1) = lam₁ ^ ((m₀ n + 1 : ℕ) : ℤ) := by
      rw [← Real.rpow_intCast lam₁ ((m₀ n + 1 : ℕ) : ℤ)]
      push_cast
      rfl
    rw [hrpow₂, hrpow₁] at hexp
    calc lam₂ ^ (n : ℤ)
        = lam₂ ^ ((n : ℤ) - 1) * lam₂ := by
          rw [← zpow_add_one₀ hlam₂_pos.ne']
          ring_nf
      _ ≤ lam₁ ^ ((m₀ n + 1 : ℕ) : ℤ) * lam₁ ^ (K : ℤ) :=
          mul_le_mul hexp hlam₂_le hlam₂_pos.le (zpow_nonneg hlam₁_pos.le _)
      _ = lam₁ ^ ((m₀ n + (K + 1) : ℕ) : ℤ) := by
          rw [← zpow_add₀ hlam₁_pos.ne']
          congr 1
          omega
  let a : ℕ → ℕ := fun j ↦ ⌈lam₁ ^ ((m₀ n + j : ℕ) : ℤ)⌉₊
  have hsub₁ : Finset.Icc ⌈lam₂ ^ ((n : ℤ) - 1)⌉₊ ⌈lam₂ ^ (n : ℤ)⌉₊ ⊆
      Finset.Icc (a 0) (a (K + 1)) := by
    intro i hi
    simp only [Finset.mem_Icc] at hi ⊢
    exact ⟨(Nat.ceil_mono (by simpa using hpow_lo)).trans hi.1,
      hi.2.trans (Nat.ceil_mono hpow_hi)⟩
  calc ∑ i ∈ Finset.Icc ⌈lam₂ ^ ((n : ℤ) - 1)⌉₊ ⌈lam₂ ^ (n : ℤ)⌉₊, b i
      ≤ ∑ i ∈ Finset.Icc (a 0) (a (K + 1)), b i :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub₁ fun i _ _ ↦ hb i
    _ ≤ ∑ i ∈ (Finset.range (K + 1)).biUnion (fun j ↦ Finset.Icc (a j) (a (j + 1))), b i :=
        Finset.sum_le_sum_of_subset_of_nonneg (finset_Icc_subset_biUnion_range K)
          fun i _ _ ↦ hb i
    _ ≤ ∑ j ∈ Finset.range (K + 1), ∑ i ∈ Finset.Icc (a j) (a (j + 1)), b i :=
        sum_biUnion_le_of_nonneg _ _ hb
    _ = ∑ j ∈ Finset.range (K + 1), S₁ (m₀ n + j + 1) := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hidx : (((m₀ n + (j + 1) : ℕ) : ℤ) - 1) = ((m₀ n + j : ℕ) : ℤ) := by omega
        simp only [S₁, a, Nat.add_assoc, hidx]

/-- For a nonnegative sequence `b : ℕ → ℝ`, vanishing of the lacunary geometric block sums
`∑ i ∈ Finset.Icc ⌈λ ^ (n - 1)⌉₊ ⌈λ ^ n⌉₊, b i` as `n → ∞` is independent of the choice of base
`λ > 1`. -/
theorem tendsto_sum_Icc_ceil_zpow_iff {b : ℕ → ℝ} (hb : ∀ i, 0 ≤ b i) {lam₁ lam₂ : ℝ}
    (hlam₁ : 1 < lam₁) (hlam₂ : 1 < lam₂) :
    Tendsto (fun n : ℕ ↦ ∑ i ∈ Finset.Icc ⌈lam₁ ^ ((n : ℤ) - 1)⌉₊ ⌈lam₁ ^ (n : ℤ)⌉₊, b i)
        atTop (𝓝 0) ↔
      Tendsto (fun n : ℕ ↦ ∑ i ∈ Finset.Icc ⌈lam₂ ^ ((n : ℤ) - 1)⌉₊ ⌈lam₂ ^ (n : ℤ)⌉₊, b i)
        atTop (𝓝 0) :=
  ⟨tendsto_sum_Icc_ceil_zpow_of_tendsto hb hlam₁ hlam₂,
    tendsto_sum_Icc_ceil_zpow_of_tendsto hb hlam₂ hlam₁⟩

end Lacunary

/-! ### Conditional uniqueness and Bernoullicity hypotheses -/

section Hypotheses

/-- Conditional hypothesis stating Paul Hulse's lacunary square-logarithmic criterion (2019
preprint *Some comments on 'Unique Bernoulli g-measures'*, refining Johansson, Öberg, and
Pollicott 2012): if a positive continuous `g`-function on a finite discrete alphabet satisfies
`∑ i ∈ [⌈λ ^ (n - 1)⌉₊, ⌈λ ^ n⌉₊], (log (configRatioSup [-i, 0] g)) ^ 2 → 0` for some `λ > 1`,
then `g` admits a unique `g`-chain `μ`, and `(shift 1, μ)` is shift-invariant and Bernoulli. -/
def HulseGChainBernoulliHypothesis : Prop :=
  ∀ (S : Type u) [Fintype S] [Nonempty S] [TopologicalSpace S] [DiscreteTopology S]
    [MeasurableSpace S] [BorelSpace S] (g : (ℤ → S) → ℝ),
    IsGFunction g → (∀ x, 0 < g x) → Continuous g →
    (∃ lam : ℝ, 1 < lam ∧ Tendsto
      (fun n : ℕ ↦ ∑ i ∈ Finset.Icc ⌈lam ^ ((n : ℤ) - 1)⌉₊ ⌈lam ^ (n : ℤ)⌉₊,
        (Real.log (configRatioSup (Set.Icc (-(i : ℤ)) 0) g)) ^ 2)
      atTop (𝓝 0)) →
    ∃ (μ : Measure (ℤ → S)) (_ : IsProbabilityMeasure μ),
      IsGChain g μ ∧ (∀ ν : Measure (ℤ → S), IsGChain g ν → ν = μ) ∧
      MeasurePreserving (shift (1 : ℤ)) μ μ ∧
      MeasureTheory.IsBernoulli (shift (1 : ℤ)) μ

theorem hulseGChainBernoulliHypothesis_def :
    HulseGChainBernoulliHypothesis.{u} =
      (∀ (S : Type u) [Fintype S] [Nonempty S] [TopologicalSpace S] [DiscreteTopology S]
        [MeasurableSpace S] [BorelSpace S] (g : (ℤ → S) → ℝ),
        IsGFunction g → (∀ x, 0 < g x) → Continuous g →
        (∃ lam : ℝ, 1 < lam ∧ Tendsto
          (fun n : ℕ ↦ ∑ i ∈ Finset.Icc ⌈lam ^ ((n : ℤ) - 1)⌉₊ ⌈lam ^ (n : ℤ)⌉₊,
            (Real.log (configRatioSup (Set.Icc (-(i : ℤ)) 0) g)) ^ 2)
          atTop (𝓝 0)) →
        ∃ (μ : Measure (ℤ → S)) (_ : IsProbabilityMeasure μ),
          IsGChain g μ ∧ (∀ ν : Measure (ℤ → S), IsGChain g ν → ν = μ) ∧
          MeasurePreserving (shift (1 : ℤ)) μ μ ∧
          MeasureTheory.IsBernoulli (shift (1 : ℤ)) μ) := by
  rfl

@[simp, grind =]
theorem hulseGChainBernoulliHypothesis_iff :
    HulseGChainBernoulliHypothesis.{u} ↔
      ∀ (S : Type u) [Fintype S] [Nonempty S] [TopologicalSpace S] [DiscreteTopology S]
        [MeasurableSpace S] [BorelSpace S] (g : (ℤ → S) → ℝ),
        IsGFunction g → (∀ x, 0 < g x) → Continuous g →
        (∃ lam : ℝ, 1 < lam ∧ Tendsto
          (fun n : ℕ ↦ ∑ i ∈ Finset.Icc ⌈lam ^ ((n : ℤ) - 1)⌉₊ ⌈lam ^ (n : ℤ)⌉₊,
            (Real.log (configRatioSup (Set.Icc (-(i : ℤ)) 0) g)) ^ 2)
          atTop (𝓝 0)) →
        ∃ (μ : Measure (ℤ → S)) (_ : IsProbabilityMeasure μ),
          IsGChain g μ ∧ (∀ ν : Measure (ℤ → S), IsGChain g ν → ν = μ) ∧
          MeasurePreserving (shift (1 : ℤ)) μ μ ∧
          MeasureTheory.IsBernoulli (shift (1 : ℤ)) μ := by
  rfl

/-- Conditional hypothesis stating the square-root logarithmic uniqueness criterion of Berger,
Conache, Johansson, and Öberg (2023 preprint *Doeblin measures: uniqueness and mixing properties*):
if a positive continuous `g`-function on a finite discrete alphabet satisfies
`limsup_{n → ∞} √n * log (configRatioSup [-n, 0] g) < 2`, then `g` admits a unique shift-invariant
`g`-measure. -/
def BergerConacheJohanssonObergHypothesis : Prop :=
  ∀ (S : Type u) [Fintype S] [Nonempty S] [TopologicalSpace S] [DiscreteTopology S]
    [MeasurableSpace S] [BorelSpace S] (g : (ℤ → S) → ℝ),
    IsGFunction g → (∀ x, 0 < g x) → Continuous g →
    Filter.limsup (fun n : ℕ ↦
      ((Real.sqrt (n : ℝ) * Real.log (configRatioSup (Set.Icc (-(n : ℤ)) 0) g) : ℝ) : EReal))
      atTop < (2 : EReal) →
    ∃ μ : Measure (ℤ → S), IsGMeasure g μ ∧ ∀ ν : Measure (ℤ → S), IsGMeasure g ν → ν = μ

theorem bergerConacheJohanssonObergHypothesis_def :
    BergerConacheJohanssonObergHypothesis.{u} =
      (∀ (S : Type u) [Fintype S] [Nonempty S] [TopologicalSpace S] [DiscreteTopology S]
        [MeasurableSpace S] [BorelSpace S] (g : (ℤ → S) → ℝ),
        IsGFunction g → (∀ x, 0 < g x) → Continuous g →
        Filter.limsup (fun n : ℕ ↦
          ((Real.sqrt (n : ℝ) * Real.log (configRatioSup (Set.Icc (-(n : ℤ)) 0) g) : ℝ) : EReal))
          atTop < (2 : EReal) →
        ∃ μ : Measure (ℤ → S), IsGMeasure g μ ∧
          ∀ ν : Measure (ℤ → S), IsGMeasure g ν → ν = μ) := by
  rfl

@[simp, grind =]
theorem bergerConacheJohanssonObergHypothesis_iff :
    BergerConacheJohanssonObergHypothesis.{u} ↔
      ∀ (S : Type u) [Fintype S] [Nonempty S] [TopologicalSpace S] [DiscreteTopology S]
        [MeasurableSpace S] [BorelSpace S] (g : (ℤ → S) → ℝ),
        IsGFunction g → (∀ x, 0 < g x) → Continuous g →
        Filter.limsup (fun n : ℕ ↦
          ((Real.sqrt (n : ℝ) * Real.log (configRatioSup (Set.Icc (-(n : ℤ)) 0) g) : ℝ) : EReal))
          atTop < (2 : EReal) →
        ∃ μ : Measure (ℤ → S), IsGMeasure g μ ∧
          ∀ ν : Measure (ℤ → S), IsGMeasure g ν → ν = μ := by
  rfl

end Hypotheses

end ProbabilityTheory
