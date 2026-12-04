/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Semigroups.Approximation
public import PaperLib.Analysis.Semigroups.C0Semigroup.Duhamel
public import PaperLib.Analysis.Semigroups.DysonPhillips
public import PaperLib.Analysis.Semigroups.Spectral
public import TauCeti.Analysis.Semigroups.CauchyProblem.Basic
public import TauCeti.Analysis.Semigroups.Dissipative.Basic

import TauCeti.Analysis.Normed.Algebra.Exponential
import TauCeti.Analysis.Normed.Operator.LinearPMap.Yosida

/-!
# Yosida Approximation, Lumer–Phillips Dissipativity, and Bounded Perturbations of `C₀`-Semigroups

This module develops structural equivalences, unshifted Yosida exponential approximations,
Lumer–Phillips dissipativity estimates, real and complex bounded generator perturbations, and
abstract Cauchy problem uniqueness for `RCLike`-parameterized strongly continuous semigroups
`OperatorSemigroup.C0Semigroup 𝕜 E` under standard Lean axioms:

1. **Zero-extended carrier equivalences and growth abscissa**: characterizes real `C₀`-semigroups
   acting as the identity for `t ≤ 0` (`IsZeroExtendedC0Semigroup`), constructs canonical
   equivalences with `[0, ∞)`-indexed strongly continuous and contraction semigroups, defines the
   extended-real growth abscissa `c0SemigroupGrowthBound`, and identifies generator domains and
   actions.
2. **Laplace-transform resolvents and unshifted Yosida approximations**: identifies the scalar
   restriction of `T.resolvent` at real `μ > ω` with the unbounded generator resolvent, derives
   pointwise formulas for the Yosida approximation `A_μ`, proves the sharp exponential norm bound
   `‖exp(t • A_μ)‖ ≤ M * exp(t * μ * ω / (μ - ω))`, and establishes compact-time uniform strong
   convergence `exp(t • A_μ) x → T.op t x` on `[0, τ]` as `μ → +∞`.
3. **Lumer–Phillips dissipativity and bounded perturbations**: proves dissipativity,
   `m`-dissipativity, and the right-half-plane resolvent lower bound
   `(Re λ) * ‖x‖ ≤ ‖λ • x - A x‖` for contraction semigroups, constructs bounded perturbations
   `B +ᵥ A₀` for both real and complex `C₀`-semigroups satisfying Duhamel's variation-of-constants
   formula and the Dyson–Phillips series expansion, and characterizes mild and classical solutions
   on `[0, ∞)`.

## Main definitions

- `PaperLib.Analysis.Semigroups.IsZeroExtendedC0Semigroup`: predicate that a real `C₀`-semigroup
  acts as the identity on all nonpositive times `t ≤ 0`.
- `PaperLib.Analysis.Semigroups.zeroExtendedC0SemigroupEquiv`,
  `PaperLib.Analysis.Semigroups.zeroExtendedContractionC0SemigroupEquiv`: canonical equivalences
  between zero-extended `C₀`-semigroups (and contractions) on `X` and `[0, ∞)`-indexed semigroups.
- `PaperLib.Analysis.Semigroups.c0SemigroupGrowthBound`: extended-real uniform growth abscissa of
  `T : OperatorSemigroup.C0Semigroup 𝕜 E`.

## Main results

- `PaperLib.Analysis.Semigroups.c0SemigroupGrowthBound_eq_growthBound`: equality of
  `c0SemigroupGrowthBound T` with the growth abscissa of the underlying real semigroup.
- `PaperLib.Analysis.Semigroups.resolvent_restrictScalars_eq`,
  `PaperLib.Analysis.Semigroups.yosidaApproximation_c0Semigroup_apply`,
  `PaperLib.Analysis.Semigroups.yosidaApproximation_c0Semigroup_genDomain_apply`,
  `PaperLib.Analysis.Semigroups.norm_exp_smul_yosidaApproximation_c0Semigroup_le`,
  `PaperLib.Analysis.Semigroups.tendstoUniformlyOn_exp_yosidaApproximation_c0Semigroup`:
  Laplace resolvent identification, Yosida formulas, exponential norm bound, and compact-time
  uniform strong Yosida convergence.
- `PaperLib.Analysis.Semigroups.isDissipative_generator_of_isContraction`,
  `PaperLib.Analysis.Semigroups.isMDissipative_generator_of_isContraction`,
  `PaperLib.Analysis.Semigroups.re_mul_norm_le_norm_smul_sub_generator_of_isContraction`:
  Lumer–Phillips dissipativity and right-half-plane resolvent lower bound.
- `PaperLib.Analysis.Semigroups.exists_real_c0Semigroup_boundedPerturbation`,
  `PaperLib.Analysis.Semigroups.exists_complex_c0Semigroup_boundedPerturbation`: bounded
  perturbation theorems for real and complex `C₀`-semigroups with Duhamel and Dyson–Phillips
  representations.
- `PaperLib.Analysis.Semigroups.isClassicalSolutionOn_zero_Ici_iff`,
  `PaperLib.Analysis.Semigroups.isClassicalSolutionOn_Ici_iff`,
  `PaperLib.Analysis.Semigroups.eqOn_and_eq_op_of_isMildSolution`,
  `PaperLib.Analysis.Semigroups.eqOn_and_eq_mildSolution_of_isInhomogeneousMildSolution`:
  classical and mild Cauchy problem characterizations and uniqueness on `[0, ∞)`.

## References

- K.-J. Engel and R. Nagel, *One-Parameter Semigroups for Linear Evolution Equations*, Graduate
  Texts in Mathematics 194, Springer, New York, 2000, Chapters II–III, doi:10.1007/b97696.
- A. Pazy, *Semigroups of Linear Operators and Applications to Partial Differential Equations*,
  Applied Mathematical Sciences 44, Springer, New York, 1983, Chapters 1, 3, and 4,
  doi:10.1007/978-1-4612-5561-1.
- J. M. Ball, *Strongly continuous semigroups, weak solutions, and the variation of constants
  formula*, Proc. Amer. Math. Soc. 63 (1977), no. 2, 370–373,
  doi:10.1090/s0002-9939-1977-0442748-6.

## Tags

C0-semigroup, infinitesimal generator, Yosida approximation, Lumer-Phillips, Dyson-Phillips,
Duhamel formula, abstract Cauchy problem
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped NNReal Topology

namespace PaperLib.Analysis.Semigroups

/-! ### 1. Zero-Extended Semigroup Equivalences -/

section CarrierEquivalence

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- A real `C₀`-semigroup `T : OperatorSemigroup.C0Semigroup ℝ X` is *zero-extended* if its
operator family is identically `ContinuousLinearMap.id ℝ X` for all nonpositive times `t ≤ 0`. -/
def IsZeroExtendedC0Semigroup (T : OperatorSemigroup.C0Semigroup ℝ X) : Prop :=
  ∀ t : ℝ, t ≤ 0 → T.op t = ContinuousLinearMap.id ℝ X

/-- Logical unfolding of `IsZeroExtendedC0Semigroup`. -/
theorem isZeroExtendedC0Semigroup_iff (T : OperatorSemigroup.C0Semigroup ℝ X) :
    IsZeroExtendedC0Semigroup T ↔ ∀ t : ℝ, t ≤ 0 → T.op t = ContinuousLinearMap.id ℝ X := by
  rw [IsZeroExtendedC0Semigroup]

/-- Every `C₀`-semigroup canonically extended from a `[0, ∞)`-indexed semigroup is
zero-extended. -/
theorem isZeroExtendedC0Semigroup_ofStronglyContinuousSemigroup
    (S : TauCeti.Semigroups.StronglyContinuousSemigroup X) :
    IsZeroExtendedC0Semigroup (OperatorSemigroup.C0Semigroup.ofStronglyContinuousSemigroup S) := by
  intro t ht
  rw [OperatorSemigroup.C0Semigroup.ofStronglyContinuousSemigroup_op,
    S.realOperator_of_nonpos ht]

/-- Restricting `T : OperatorSemigroup.C0Semigroup ℝ X` to `[0, ∞)` and extending by the identity
on `(-∞, 0]` agrees with `T.op` on `[0, ∞)`. -/
theorem ofStronglyContinuousSemigroup_toStronglyContinuousSemigroup_eqOn_nonneg
    (T : OperatorSemigroup.C0Semigroup ℝ X) :
    Set.EqOn (OperatorSemigroup.C0Semigroup.ofStronglyContinuousSemigroup
      T.toStronglyContinuousSemigroup).op T.op (Set.Ici 0) := by
  intro t ht
  ext x
  simp [T.toStronglyContinuousSemigroup_realOperator_apply ht x]

/-- Canonical equivalence between zero-extended `OperatorSemigroup.C0Semigroup ℝ X` objects and
`[0, ∞)`-indexed strongly continuous semigroups on `X`. -/
def zeroExtendedC0SemigroupEquiv :
    {T : OperatorSemigroup.C0Semigroup ℝ X // IsZeroExtendedC0Semigroup T} ≃
      TauCeti.Semigroups.StronglyContinuousSemigroup X where
  toFun T := T.1.toStronglyContinuousSemigroup
  invFun S := ⟨OperatorSemigroup.C0Semigroup.ofStronglyContinuousSemigroup S,
    isZeroExtendedC0Semigroup_ofStronglyContinuousSemigroup S⟩
  left_inv := by
    rintro ⟨T, hT⟩
    ext t x
    rcases le_total t 0 with ht | ht
    · rw [OperatorSemigroup.C0Semigroup.ofStronglyContinuousSemigroup_op,
        TauCeti.Semigroups.StronglyContinuousSemigroup.realOperator_of_nonpos _ ht,
        hT t ht]
    · exact DFunLike.congr_fun
        (ofStronglyContinuousSemigroup_toStronglyContinuousSemigroup_eqOn_nonneg T ht) x
  right_inv S :=
    OperatorSemigroup.C0Semigroup.ofStronglyContinuousSemigroup_toStronglyContinuousSemigroup S

@[simp]
theorem zeroExtendedC0SemigroupEquiv_apply
    (T : {T : OperatorSemigroup.C0Semigroup ℝ X // IsZeroExtendedC0Semigroup T}) :
    zeroExtendedC0SemigroupEquiv T = T.1.toStronglyContinuousSemigroup := by rfl

@[simp]
theorem zeroExtendedC0SemigroupEquiv_symm_apply
    (S : TauCeti.Semigroups.StronglyContinuousSemigroup X) :
    (zeroExtendedC0SemigroupEquiv.symm S).1 =
      OperatorSemigroup.C0Semigroup.ofStronglyContinuousSemigroup S := by rfl

/-- A `C0Semigroup 𝕜 E` is a contraction semigroup if and only if its `[0, ∞)`-indexed real
restriction has operator norm at most `1` at every `t : ℝ≥0`. -/
theorem isContraction_c0Semigroup_iff_forall_nnreal
    {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [NormedSpace ℝ E] [IsScalarTower ℝ 𝕜 E]
    (T : OperatorSemigroup.C0Semigroup 𝕜 E) :
    T.IsContraction ↔ ∀ t : ℝ≥0, ‖T.toStronglyContinuousSemigroup t‖ ≤ 1 := by
  rw [OperatorSemigroup.C0Semigroup.isContraction_iff]
  constructor
  · intro h t
    rw [T.norm_toStronglyContinuousSemigroup t]
    exact h t t.coe_nonneg
  · intro h t ht
    have hcoe : (t.toNNReal : ℝ) = t := Real.coe_toNNReal t ht
    have h1 := h t.toNNReal
    rwa [T.norm_toStronglyContinuousSemigroup t.toNNReal, hcoe] at h1

/-- Canonical equivalence between zero-extended contraction `C₀`-semigroups on `X` and
`[0, ∞)`-indexed contraction semigroups on `X`. -/
def zeroExtendedContractionC0SemigroupEquiv :
    {T : OperatorSemigroup.C0Semigroup ℝ X // IsZeroExtendedC0Semigroup T ∧ T.IsContraction} ≃
      TauCeti.Semigroups.ContractionSemigroup X where
  toFun T := T.1.toContractionSemigroup T.2.2
  invFun S := ⟨OperatorSemigroup.C0Semigroup.ofStronglyContinuousSemigroup
      S.toStronglyContinuousSemigroup,
    isZeroExtendedC0Semigroup_ofStronglyContinuousSemigroup S.toStronglyContinuousSemigroup,
    (OperatorSemigroup.C0Semigroup.isContraction_iff _).mpr fun t _ ↦ by
      rw [OperatorSemigroup.C0Semigroup.ofStronglyContinuousSemigroup_op]
      exact S.contracting_real t⟩
  left_inv := by
    rintro ⟨T, hT0, hTc⟩
    apply Subtype.ext
    have hS : (T.toContractionSemigroup hTc).toStronglyContinuousSemigroup =
        T.toStronglyContinuousSemigroup := by
      ext t x
      rw [TauCeti.Semigroups.ContractionSemigroup.toStronglyContinuousSemigroup_apply,
        T.toContractionSemigroup_apply, T.toStronglyContinuousSemigroup_apply]
    change OperatorSemigroup.C0Semigroup.ofStronglyContinuousSemigroup
        (T.toContractionSemigroup hTc).toStronglyContinuousSemigroup = T
    rw [hS]
    exact congrArg Subtype.val (zeroExtendedC0SemigroupEquiv.left_inv ⟨T, hT0⟩)
  right_inv S := by
    ext t x
    dsimp only
    rw [OperatorSemigroup.C0Semigroup.toContractionSemigroup_apply,
      OperatorSemigroup.C0Semigroup.ofStronglyContinuousSemigroup_op,
      TauCeti.Semigroups.StronglyContinuousSemigroup.realOperator_coe,
      TauCeti.Semigroups.ContractionSemigroup.toStronglyContinuousSemigroup_apply]

@[simp]
theorem zeroExtendedContractionC0SemigroupEquiv_apply
    (T : {T : OperatorSemigroup.C0Semigroup ℝ X //
      IsZeroExtendedC0Semigroup T ∧ T.IsContraction}) :
    zeroExtendedContractionC0SemigroupEquiv T = T.1.toContractionSemigroup T.2.2 := by rfl

@[simp]
theorem zeroExtendedContractionC0SemigroupEquiv_symm_apply
    (S : TauCeti.Semigroups.ContractionSemigroup X) :
    (zeroExtendedContractionC0SemigroupEquiv.symm S).1 =
      OperatorSemigroup.C0Semigroup.ofStronglyContinuousSemigroup
        S.toStronglyContinuousSemigroup := by rfl

end CarrierEquivalence

/-! ### 2. Exponential Growth Bounds and Growth Abscissa -/

section GrowthBound

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedSpace ℝ E] [IsScalarTower ℝ 𝕜 E]

/-- Bidirectional equivalence of exponential growth bounds (with `1 ≤ M`) between a `𝕜`-linear
`C₀`-semigroup `T` and its underlying real semigroup. -/
theorem hasGrowthBound_c0Semigroup_iff_toStronglyContinuousSemigroup
    (T : OperatorSemigroup.C0Semigroup 𝕜 E) {M ω : ℝ} (hM : 1 ≤ M) :
    T.HasGrowthBound M ω ↔ T.toStronglyContinuousSemigroup.HasGrowthBound ω M := by
  constructor
  · intro hb
    exact hb.toStronglyContinuousSemigroup hM
  · intro hb
    rw [OperatorSemigroup.C0Semigroup.hasGrowthBound_iff]
    intro t ht
    have h1 := hb.bound t ht
    rwa [T.toStronglyContinuousSemigroup_realOperator ht,
      ContinuousLinearMap.norm_restrictScalars] at h1

omit [NormedSpace ℝ E] [IsScalarTower ℝ 𝕜 E] in
/-- The extended-real uniform growth abscissa `ω₀(T) ∈ [-∞, +∞]` of a `𝕜`-linear `C₀`-semigroup
`T`, defined as the infimum of all real exponents `ω` admitting an exponential bound
`‖T.op t‖ ≤ M * exp(ω * t)` (`t ≥ 0`). -/
def c0SemigroupGrowthBound (T : OperatorSemigroup.C0Semigroup 𝕜 E) : EReal :=
  sInf ((fun ω : ℝ ↦ (ω : EReal)) '' {ω : ℝ | ∃ M : ℝ, T.HasGrowthBound M ω})

/-- Exact equality between `c0SemigroupGrowthBound T` and the growth abscissa of
`T.toStronglyContinuousSemigroup`. -/
theorem c0SemigroupGrowthBound_eq_growthBound (T : OperatorSemigroup.C0Semigroup 𝕜 E) :
    c0SemigroupGrowthBound T = T.toStronglyContinuousSemigroup.growthBound := by
  rw [c0SemigroupGrowthBound, TauCeti.Semigroups.StronglyContinuousSemigroup.growthBound_def]
  congr 1
  ext z
  simp only [Set.mem_image, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨ω, ⟨M, hb⟩, rfl⟩
    refine ⟨ω, ⟨max M 1, ?_⟩, rfl⟩
    exact (hasGrowthBound_c0Semigroup_iff_toStronglyContinuousSemigroup T
      (le_max_right M 1)).mp (hb.mono (le_max_left M 1) le_rfl)
  · rintro ⟨ω, ⟨M, hb⟩, rfl⟩
    exact ⟨ω, ⟨M,
      (hasGrowthBound_c0Semigroup_iff_toStronglyContinuousSemigroup T hb.one_le).mpr hb⟩, rfl⟩

end GrowthBound

/-! ### 3. Infinitesimal Generator Domain and Action Compatibility -/

section GeneratorCompatibility

/-- Set-level equality between `T.genDomain` and
`T.toStronglyContinuousSemigroup.generator.domain`. -/
theorem coe_genDomain_eq_generator_domain
    {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [NormedSpace ℝ E] [IsScalarTower ℝ 𝕜 E]
    (T : OperatorSemigroup.C0Semigroup 𝕜 E) :
    (T.genDomain : Set E) = (T.toStronglyContinuousSemigroup.generator.domain : Set E) := by
  ext x
  rw [SetLike.mem_coe, SetLike.mem_coe,
    TauCeti.Semigroups.StronglyContinuousSemigroup.generator_domain]
  exact T.mem_genDomain_iff_toStronglyContinuousSemigroup x

/-- `Submodule ℝ E` equality between `T.genDomain.restrictScalars ℝ` and
`T.toStronglyContinuousSemigroup.generator.domain`. -/
theorem genDomain_restrictScalars_eq_generator_domain
    {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [NormedSpace ℝ E] [IsScalarTower ℝ 𝕜 E]
    (T : OperatorSemigroup.C0Semigroup 𝕜 E) :
    T.genDomain.restrictScalars ℝ = T.toStronglyContinuousSemigroup.generator.domain := by
  ext x
  exact Set.ext_iff.mp (coe_genDomain_eq_generator_domain T) x

/-- Pointwise equality between `T.generator` and `T.toStronglyContinuousSemigroup.generator`. -/
theorem generator_c0Semigroup_apply_eq
    {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [NormedSpace ℝ E] [IsScalarTower ℝ 𝕜 E]
    (T : OperatorSemigroup.C0Semigroup 𝕜 E) (x : T.genDomain) :
    T.generator x =
      T.toStronglyContinuousSemigroup.generator
        ⟨(x : E), (Set.ext_iff.mp (coe_genDomain_eq_generator_domain T) x.1).mp x.2⟩ :=
  T.generator_eq_toStronglyContinuousSemigroup x

/-- Over `ℝ`, the unbounded partial linear map `T.generatorPMap` equals
`T.toStronglyContinuousSemigroup.generator`. -/
theorem generatorPMap_real_eq_generator
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (T : OperatorSemigroup.C0Semigroup ℝ X) :
    T.generatorPMap = T.toStronglyContinuousSemigroup.generator := by
  apply LinearPMap.ext
  · rw [OperatorSemigroup.C0Semigroup.generatorPMap_domain]
    exact genDomain_restrictScalars_eq_generator_domain T
  · intro x hx₁ _
    rw [OperatorSemigroup.C0Semigroup.generatorPMap_apply]
    exact T.generator_eq_toStronglyContinuousSemigroup
      ⟨x, OperatorSemigroup.C0Semigroup.generatorPMap_domain T ▸ hx₁⟩

/-- For a bounded operator `A : X →L[ℝ] X` on a real Banach space, the unbounded generator of
`OperatorSemigroup.C0Semigroup.ofBounded A` equals `(A : X →ₗ[ℝ] X).toPMap ⊤`. -/
theorem generatorPMap_ofBounded_real
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    (A : X →L[ℝ] X) :
    (OperatorSemigroup.C0Semigroup.ofBounded A).generatorPMap =
      (A : X →ₗ[ℝ] X).toPMap ⊤ := by
  rw [generatorPMap_real_eq_generator,
    OperatorSemigroup.C0Semigroup.ofBounded_toStronglyContinuousSemigroup,
    TauCeti.Semigroups.StronglyContinuousSemigroup.ofBounded_generator]

end GeneratorCompatibility

/-! ### 4. Laplace-Transform Resolvent and Unshifted Yosida Approximation -/

section ResolventAndYosida

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedSpace ℝ E] [IsScalarTower ℝ 𝕜 E] [CompleteSpace E]

/-- At real spectral parameters `mu > ω`, restricting the `𝕜`-linear Laplace-transform resolvent
`T.resolvent hb (mu : 𝕜) _` to `ℝ` coincides with `T.toStronglyContinuousSemigroup.resolvent`. -/
theorem resolvent_restrictScalars_eq
    (T : OperatorSemigroup.C0Semigroup 𝕜 E) {M ω mu : ℝ} (hM : 1 ≤ M)
    (hb : T.HasGrowthBound M ω) (hmu : ω < mu) :
    (T.resolvent hb (mu : 𝕜) (by simpa using hmu)).restrictScalars ℝ =
      T.toStronglyContinuousSemigroup.resolvent
        ((hasGrowthBound_c0Semigroup_iff_toStronglyContinuousSemigroup T hM).mp hb) mu hmu := by
  ext x
  change (T.resolvent hb (mu : 𝕜) (by simpa using hmu)) x =
    T.toStronglyContinuousSemigroup.resolvent
      ((hasGrowthBound_c0Semigroup_iff_toStronglyContinuousSemigroup T hM).mp hb) mu hmu x
  rw [OperatorSemigroup.C0Semigroup.resolvent_apply,
    TauCeti.Semigroups.StronglyContinuousSemigroup.resolvent_apply]
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
  have hexp : NormedSpace.exp (-((mu : 𝕜) * (t : 𝕜))) = (Real.exp (-(mu * t)) : 𝕜) := by
    rw [← RCLike.ofReal_mul, ← RCLike.ofReal_neg, RCLike.exp_ofReal]
  rw [hexp, ← RCLike.real_smul_eq_coe_smul (K := 𝕜),
    T.toStronglyContinuousSemigroup_realOperator_apply (le_of_lt ht) x]

/-- Pointwise Yosida action formula `A_mu x = mu • (mu • R(mu) x - x)` expressed via
`T.resolvent`. -/
theorem yosidaApproximation_c0Semigroup_apply
    (T : OperatorSemigroup.C0Semigroup 𝕜 E) {M ω mu : ℝ} (hM : 1 ≤ M)
    (hb : T.HasGrowthBound M ω) (hmu : ω < mu) (x : E) :
    LinearPMap.yosidaApproximation T.toStronglyContinuousSemigroup.generator mu x =
      mu • (mu • T.resolvent hb (mu : 𝕜) (by simpa using hmu) x - x) := by
  let hb' := (hasGrowthBound_c0Semigroup_iff_toStronglyContinuousSemigroup T hM).mp hb
  have hres : LinearPMap.resolvent T.toStronglyContinuousSemigroup.generator mu =
      (T.resolvent hb (mu : 𝕜) (by simpa using hmu)).restrictScalars ℝ := by
    rw [T.toStronglyContinuousSemigroup.generator_resolvent_eq hb' hmu,
      resolvent_restrictScalars_eq T hM hb hmu]
  rw [LinearPMap.yosidaApproximation_apply, hres]
  change mu ^ 2 • T.resolvent hb (mu : 𝕜) (by simpa using hmu) x - mu • x =
    mu • (mu • T.resolvent hb (mu : 𝕜) (by simpa using hmu) x - x)
  rw [sq, mul_smul, smul_sub]

/-- On `x : T.genDomain`, the Yosida approximation acts as
`A_mu x = mu • T.resolvent hb (mu : 𝕜) _ (T.generator x)`. -/
theorem yosidaApproximation_c0Semigroup_genDomain_apply
    (T : OperatorSemigroup.C0Semigroup 𝕜 E) {M ω mu : ℝ} (hM : 1 ≤ M)
    (hb : T.HasGrowthBound M ω) (hmu : ω < mu) (x : T.genDomain) :
    LinearPMap.yosidaApproximation T.toStronglyContinuousSemigroup.generator mu (x : E) =
      mu • T.resolvent hb (mu : 𝕜) (by simpa using hmu) (T.generator x) := by
  let hb' := (hasGrowthBound_c0Semigroup_iff_toStronglyContinuousSemigroup T hM).mp hb
  have hmem : mu ∈ LinearPMap.resolventSet T.toStronglyContinuousSemigroup.generator :=
    T.toStronglyContinuousSemigroup.mem_resolventSet_generator hb' hmu
  let x' : T.toStronglyContinuousSemigroup.generator.domain :=
    ⟨(x : E), (Set.ext_iff.mp (coe_genDomain_eq_generator_domain T) x.1).mp x.2⟩
  rw [LinearPMap.yosidaApproximation_apply_eq_smul_resolvent_apply hmem x',
    T.toStronglyContinuousSemigroup.generator_resolvent_eq hb' hmu,
    ← resolvent_restrictScalars_eq T hM hb hmu]
  change mu • T.resolvent hb (mu : 𝕜) (by simpa using hmu)
      (T.toStronglyContinuousSemigroup.generator x') =
    mu • T.resolvent hb (mu : 𝕜) (by simpa using hmu) (T.generator x)
  rw [← generator_c0Semigroup_apply_eq T x]

/-- Sharp operator-norm bound for the unshifted Yosida exponential semigroup `exp (t • A_mu)`
when `0 < mu`, `ω < mu`, and `0 ≤ t`. -/
theorem norm_exp_smul_yosidaApproximation_c0Semigroup_le
    (T : OperatorSemigroup.C0Semigroup 𝕜 E) {M ω mu t : ℝ} (hM : 1 ≤ M)
    (hb : T.HasGrowthBound M ω) (hmu0 : 0 < mu) (hmu : ω < mu) (ht : 0 ≤ t) :
    ‖NormedSpace.exp
      (t • LinearPMap.yosidaApproximation T.toStronglyContinuousSemigroup.generator mu)‖ ≤
      M * Real.exp (t * mu * ω / (mu - ω)) :=
  TauCeti.Semigroups.norm_exp_smul_yosidaApproximation_generator_le
    ((hasGrowthBound_c0Semigroup_iff_toStronglyContinuousSemigroup T hM).mp hb) hmu0 hmu ht

/-- Compact-time uniform strong convergence of the Yosida approximating semigroups
`exp (t • A_mu) x` to `T.op t x` on `[0, τ]` as `mu → +∞`. -/
theorem tendstoUniformlyOn_exp_yosidaApproximation_c0Semigroup
    (T : OperatorSemigroup.C0Semigroup 𝕜 E) (x : E) (τ : ℝ) :
    TendstoUniformlyOn
      (fun (mu : ℝ) (t : ℝ) ↦
        NormedSpace.exp
          (t • LinearPMap.yosidaApproximation T.toStronglyContinuousSemigroup.generator mu) x)
      (fun t : ℝ ↦ T.op t x) atTop (Set.Icc 0 τ) := by
  have h := T.toStronglyContinuousSemigroup.tendstoUniformlyOn_exp_yosidaApproximation_generator x τ
  exact h.congr_right fun t ht ↦ T.toStronglyContinuousSemigroup_realOperator_apply ht.1 x

end ResolventAndYosida

/-! ### 5. Lumer–Phillips Dissipativity and Right-Half-Plane Resolvent Lower Bound -/

section Dissipativity

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedSpace ℝ E] [IsScalarTower ℝ 𝕜 E]

/-- The real generator of a contraction `C₀`-semigroup on a normed space is dissipative. -/
theorem isDissipative_generator_of_isContraction
    (T : OperatorSemigroup.C0Semigroup 𝕜 E) (hT : T.IsContraction) :
    TauCeti.Semigroups.IsDissipative T.toStronglyContinuousSemigroup.generator := by
  let S : TauCeti.Semigroups.ContractionSemigroup E := T.toContractionSemigroup hT
  have hS_eq : S.toStronglyContinuousSemigroup = T.toStronglyContinuousSemigroup := by
    ext t x
    rw [TauCeti.Semigroups.ContractionSemigroup.toStronglyContinuousSemigroup_apply,
      T.toContractionSemigroup_apply, T.toStronglyContinuousSemigroup_apply]
  exact hS_eq ▸ S.isDissipative_generator

/-- The real generator of a contraction `C₀`-semigroup on a Banach space is `m`-dissipative. -/
theorem isMDissipative_generator_of_isContraction [CompleteSpace E]
    (T : OperatorSemigroup.C0Semigroup 𝕜 E) (hT : T.IsContraction) :
    TauCeti.Semigroups.IsMDissipative T.toStronglyContinuousSemigroup.generator := by
  let S : TauCeti.Semigroups.ContractionSemigroup E := T.toContractionSemigroup hT
  have hS_eq : S.toStronglyContinuousSemigroup = T.toStronglyContinuousSemigroup := by
    ext t x
    rw [TauCeti.Semigroups.ContractionSemigroup.toStronglyContinuousSemigroup_apply,
      T.toContractionSemigroup_apply, T.toStronglyContinuousSemigroup_apply]
  exact hS_eq ▸ S.isMDissipative_generator

/-- For a contraction `C₀`-semigroup `T` on a Banach space `E` over `𝕜`, `T.generator` satisfies
the right-half-plane resolvent lower bound
`RCLike.re lam * ‖(x : E)‖ ≤ ‖lam • (x : E) - T.generator x‖` whenever `0 < RCLike.re lam`. -/
theorem re_mul_norm_le_norm_smul_sub_generator_of_isContraction [CompleteSpace E]
    (T : OperatorSemigroup.C0Semigroup 𝕜 E) (hT : T.IsContraction)
    {lam : 𝕜} (hlam : 0 < RCLike.re lam) (x : T.genDomain) :
    RCLike.re lam * ‖(x : E)‖ ≤ ‖lam • (x : E) - T.generator x‖ := by
  have hlam' : (0 : ℝ) < RCLike.re lam := hlam
  have hleft := T.resolvent_left_inv hT.hasGrowthBound lam (by simpa using hlam') x
  have hnorm : ‖T.resolvent hT.hasGrowthBound lam (by simpa using hlam')‖ ≤
      1 / (RCLike.re lam - 0) :=
    T.norm_resolvent_le hT.hasGrowthBound lam (by simpa using hlam')
  rw [sub_zero, one_div] at hnorm
  have hbound : ‖(x : E)‖ ≤ (RCLike.re lam)⁻¹ * ‖lam • (x : E) - T.generator x‖ := by
    calc
      ‖(x : E)‖ =
          ‖T.resolvent hT.hasGrowthBound lam (by simpa using hlam')
            (lam • (x : E) - T.generator x)‖ := by rw [hleft]
      _ ≤ ‖T.resolvent hT.hasGrowthBound lam (by simpa using hlam')‖ *
            ‖lam • (x : E) - T.generator x‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ (RCLike.re lam)⁻¹ * ‖lam • (x : E) - T.generator x‖ :=
          mul_le_mul_of_nonneg_right hnorm (norm_nonneg _)
  calc
    RCLike.re lam * ‖(x : E)‖ ≤
        RCLike.re lam * ((RCLike.re lam)⁻¹ * ‖lam • (x : E) - T.generator x‖) :=
      mul_le_mul_of_nonneg_left hbound hlam'.le
    _ = ‖lam • (x : E) - T.generator x‖ := by
      rw [← mul_assoc, mul_inv_cancel₀ hlam'.ne', one_mul]

end Dissipativity

/-! ### 6. Real and Complex Bounded Perturbations, Dyson–Phillips, and Duhamel Formula -/

section BoundedPerturbation

/-- Bounded perturbation theorem for real `C₀`-semigroups: given `T₀` with growth bound `(M, ω)`
(`1 ≤ M`) and `B : X →L[ℝ] X`, there exists a zero-extended real `C₀`-semigroup `T_B` with
generator `(B : X →ₗ[ℝ] X) +ᵥ T₀.generatorPMap`, growth bound `(M, ω + M * ‖B‖)`, Duhamel's
variation-of-constants equation on `[0, ∞)`, and Dyson–Phillips series representation. -/
theorem exists_real_c0Semigroup_boundedPerturbation
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    (T₀ : OperatorSemigroup.C0Semigroup ℝ X) {M ω : ℝ} (hM : 1 ≤ M)
    (hb : T₀.HasGrowthBound M ω) (B : X →L[ℝ] X) :
    ∃ T_B : OperatorSemigroup.C0Semigroup ℝ X,
      IsZeroExtendedC0Semigroup T_B ∧
      T_B.generatorPMap = (B : X →ₗ[ℝ] X) +ᵥ T₀.generatorPMap ∧
      T_B.HasGrowthBound M (ω + M * ‖B‖) ∧
      (∀ (x : X) {t : ℝ}, 0 ≤ t →
        T_B.op t x = T₀.mildSolution x (fun s ↦ B (T_B.op s x)) t) ∧
      (∀ {t : ℝ}, 0 ≤ t →
        T_B.op t = ∑' n : ℕ, T₀.toStronglyContinuousSemigroup.dysonPhillipsTerm B n t) := by
  have hb₀ : T₀.toStronglyContinuousSemigroup.HasGrowthBound ω M :=
    (hasGrowthBound_c0Semigroup_iff_toStronglyContinuousSemigroup T₀ hM).mp hb
  obtain ⟨S_B, hSgen, hSb⟩ := T₀.toStronglyContinuousSemigroup.exists_generator_eq_vadd hb₀ B
  let T_B : OperatorSemigroup.C0Semigroup ℝ X :=
    OperatorSemigroup.C0Semigroup.ofStronglyContinuousSemigroup S_B
  have hTB_toS : T_B.toStronglyContinuousSemigroup = S_B :=
    OperatorSemigroup.C0Semigroup.ofStronglyContinuousSemigroup_toStronglyContinuousSemigroup S_B
  have hTB_gen : T_B.generatorPMap = (B : X →ₗ[ℝ] X) +ᵥ T₀.generatorPMap := by
    rw [generatorPMap_real_eq_generator T_B, hTB_toS, hSgen, generatorPMap_real_eq_generator T₀]
  have hTB_hb : T_B.HasGrowthBound M (ω + M * ‖B‖) := by
    rw [hasGrowthBound_c0Semigroup_iff_toStronglyContinuousSemigroup T_B hM, hTB_toS]
    exact hSb
  refine ⟨T_B, isZeroExtendedC0Semigroup_ofStronglyContinuousSemigroup S_B, hTB_gen, hTB_hb,
    fun x {t} ht ↦ ?_, fun {t} ht ↦ ?_⟩
  · have hdu :=
      TauCeti.Semigroups.StronglyContinuousSemigroup.realOperator_eq_duhamel_of_generator_eq_vadd
        hSgen x ht
    rw [T₀.mildSolution_eq_duhamel x (fun s ↦ B (T_B.op s x)) ht]
    simpa only [T_B, OperatorSemigroup.C0Semigroup.ofStronglyContinuousSemigroup_op] using hdu
  · have hdp :=
      TauCeti.Semigroups.StronglyContinuousSemigroup.realOperator_eq_tsum_dysonPhillipsTerm
        hSgen ht
    simpa only [T_B, OperatorSemigroup.C0Semigroup.ofStronglyContinuousSemigroup_op] using hdp

/-- Bounded perturbation theorem for complex `C₀`-semigroups: given `T₀ : C0Semigroup ℂ E` with
growth bound `(M, ω)` (`1 ≤ M`) and `B : E →L[ℂ] E`, there exists a complex `C₀`-semigroup `T_B`
with generator `(B : E →ₗ[ℂ] E) +ᵥ T₀.generatorPMap`, growth bound `(M, ω + M * ‖B‖)`, and
Duhamel's equation `T_B.op t x = T₀.mildSolution x (fun s ↦ B (T_B.op s x)) t` for all `t ≥ 0`. -/
theorem exists_complex_c0Semigroup_boundedPerturbation
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (T₀ : OperatorSemigroup.C0Semigroup ℂ E) {M ω : ℝ} (hM : 1 ≤ M)
    (hb : T₀.HasGrowthBound M ω) (B : E →L[ℂ] E) :
    ∃ T_B : OperatorSemigroup.C0Semigroup ℂ E,
      T_B.generatorPMap = (B : E →ₗ[ℂ] E) +ᵥ T₀.generatorPMap ∧
      T_B.HasGrowthBound M (ω + M * ‖B‖) ∧
      ∀ (x : E) {t : ℝ}, 0 ≤ t →
        T_B.op t x = T₀.mildSolution x (fun s ↦ B (T_B.op s x)) t := by
  have hb₀ : T₀.toStronglyContinuousSemigroup.HasGrowthBound ω M :=
    (hasGrowthBound_c0Semigroup_iff_toStronglyContinuousSemigroup T₀ hM).mp hb
  let B_real : E →L[ℝ] E := B.restrictScalars ℝ
  obtain ⟨S_B, hSgen, hSb⟩ := T₀.toStronglyContinuousSemigroup.exists_generator_eq_vadd hb₀ B_real
  have hgen_restr : S_B.generator = ((B : E →ₗ[ℂ] E) +ᵥ T₀.generatorPMap).restrictScalars ℝ := by
    rw [hSgen]
    apply LinearPMap.ext
    · ext x
      simp only [LinearPMap.vadd_domain, LinearPMap.restrictScalars_domain,
        OperatorSemigroup.C0Semigroup.generatorPMap_domain]
      change x ∈ T₀.toStronglyContinuousSemigroup.generator.domain ↔ x ∈ T₀.genDomain
      exact (Set.ext_iff.mp (coe_genDomain_eq_generator_domain T₀) x).symm
    · intro x hx₁ hx₂
      have hx_dom : x ∈ T₀.genDomain := by
        simpa [LinearPMap.vadd_domain, LinearPMap.restrictScalars_domain,
          OperatorSemigroup.C0Semigroup.generatorPMap_domain] using hx₂
      have h1 : ((B_real : E →ₗ[ℝ] E) +ᵥ T₀.toStronglyContinuousSemigroup.generator) ⟨x, hx₁⟩ =
          B x + T₀.toStronglyContinuousSemigroup.generator ⟨x, hx₁⟩ := rfl
      have h2 : (((B : E →ₗ[ℂ] E) +ᵥ T₀.generatorPMap).restrictScalars ℝ) ⟨x, hx₂⟩ =
          B x + T₀.generator ⟨x, hx_dom⟩ := by
        simp [LinearPMap.restrictScalars_apply, LinearPMap.vadd_apply,
          OperatorSemigroup.C0Semigroup.generatorPMap_apply]
      rw [h1, h2, generator_c0Semigroup_apply_eq T₀ ⟨x, hx_dom⟩]
  have hSB_complex : S_B.IsComplexLinear :=
    S_B.isComplexLinear_of_generator_eq_restrictScalars hgen_restr
  let T_B : OperatorSemigroup.C0Semigroup ℂ E :=
    OperatorSemigroup.C0Semigroup.ofComplexLinear S_B hSB_complex
  have hTB_toS : T_B.toStronglyContinuousSemigroup = S_B :=
    OperatorSemigroup.C0Semigroup.ofComplexLinear_toStronglyContinuousSemigroup S_B hSB_complex
  have hTB_gen : T_B.generatorPMap = (B : E →ₗ[ℂ] E) +ᵥ T₀.generatorPMap := by
    rw [OperatorSemigroup.C0Semigroup.generatorPMap_eq_complexGenerator T_B]
    have h := S_B.complexGenerator_eq_of_generator_eq_restrictScalars hSB_complex hgen_restr
    simpa only [hTB_toS] using h
  have hTB_hb : T_B.HasGrowthBound M (ω + M * ‖B‖) := by
    rw [hasGrowthBound_c0Semigroup_iff_toStronglyContinuousSemigroup T_B hM, hTB_toS]
    simpa only [B_real, ContinuousLinearMap.norm_restrictScalars] using hSb
  refine ⟨T_B, hTB_gen, hTB_hb, fun x {t} ht ↦ ?_⟩
  have hdu :=
    TauCeti.Semigroups.StronglyContinuousSemigroup.realOperator_eq_duhamel_of_generator_eq_vadd
      hSgen x ht
  rw [T₀.mildSolution_eq_duhamel x (fun s ↦ B (T_B.op s x)) ht]
  simpa only [T_B, B_real, OperatorSemigroup.C0Semigroup.ofComplexLinear_op_apply,
    ContinuousLinearMap.coe_restrictScalars'] using hdu

end BoundedPerturbation

/-! ### 7. Homogeneous and Inhomogeneous Cauchy Problem Characterizations on `[0, ∞)` -/

section CauchyProblem

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Equivalence between `T.IsClassicalSolutionOn u₀ 0 u (Set.Ici 0)` and the homogeneous classical
solution predicate `IsClassicalSolution T.toStronglyContinuousSemigroup.generator u₀ u`. -/
theorem isClassicalSolutionOn_zero_Ici_iff
    (T : OperatorSemigroup.C0Semigroup ℝ X) (u₀ : X) (u : ℝ → X) :
    T.IsClassicalSolutionOn u₀ 0 u (Set.Ici 0) ↔
      TauCeti.Semigroups.IsClassicalSolution T.toStronglyContinuousSemigroup.generator u₀ u := by
  rw [OperatorSemigroup.C0Semigroup.isClassicalSolutionOn_iff,
    TauCeti.Semigroups.isClassicalSolution_iff]
  simp only [Set.mem_Ici, Pi.zero_apply, add_zero]
  refine and_congr_right fun _ ↦ exists_congr fun _ ↦ and_congr_right fun _ ↦
    forall₂_congr fun t _ ↦ ?_
  constructor
  · rintro ⟨ht, hder, heq⟩
    have ht' : u t ∈ T.toStronglyContinuousSemigroup.generator.domain :=
      (Set.ext_iff.mp (coe_genDomain_eq_generator_domain T) (u t)).mp ht
    refine ⟨ht', hder, ?_⟩
    rw [heq, generator_c0Semigroup_apply_eq T ⟨u t, ht⟩]
  · rintro ⟨ht', hder, heq⟩
    have ht : u t ∈ T.genDomain :=
      (Set.ext_iff.mp (coe_genDomain_eq_generator_domain T) (u t)).mpr ht'
    refine ⟨ht, hder, ?_⟩
    rw [heq, generator_c0Semigroup_apply_eq T ⟨u t, ht⟩]

/-- Equivalence between `T.IsClassicalSolutionOn u₀ f u (Set.Ici 0)` and the inhomogeneous
classical solution predicate
`IsInhomogeneousClassicalSolution T.toStronglyContinuousSemigroup.generator f u₀ u`. -/
theorem isClassicalSolutionOn_Ici_iff
    (T : OperatorSemigroup.C0Semigroup ℝ X) (u₀ : X) (f u : ℝ → X) :
    T.IsClassicalSolutionOn u₀ f u (Set.Ici 0) ↔
      TauCeti.Semigroups.IsInhomogeneousClassicalSolution
        T.toStronglyContinuousSemigroup.generator f u₀ u := by
  rw [OperatorSemigroup.C0Semigroup.isClassicalSolutionOn_iff,
    TauCeti.Semigroups.isInhomogeneousClassicalSolution_iff]
  simp only [Set.mem_Ici]
  refine and_congr_right fun _ ↦ exists_congr fun _ ↦ and_congr_right fun _ ↦
    forall₂_congr fun t _ ↦ ?_
  constructor
  · rintro ⟨ht, hder, heq⟩
    have ht' : u t ∈ T.toStronglyContinuousSemigroup.generator.domain :=
      (Set.ext_iff.mp (coe_genDomain_eq_generator_domain T) (u t)).mp ht
    refine ⟨ht', hder, ?_⟩
    rw [heq, generator_c0Semigroup_apply_eq T ⟨u t, ht⟩]
  · rintro ⟨ht', hder, heq⟩
    have ht : u t ∈ T.genDomain :=
      (Set.ext_iff.mp (coe_genDomain_eq_generator_domain T) (u t)).mpr ht'
    refine ⟨ht, hder, ?_⟩
    rw [heq, generator_c0Semigroup_apply_eq T ⟨u t, ht⟩]

/-- Any two homogeneous mild solutions for `T.toStronglyContinuousSemigroup.generator` on a Banach
space agree on `[0, ∞)` and coincide with the orbit `t ↦ T.op t u₀`. -/
theorem eqOn_and_eq_op_of_isMildSolution [CompleteSpace X]
    (T : OperatorSemigroup.C0Semigroup ℝ X) {u₀ : X} {u v : ℝ → X}
    (hu : TauCeti.Semigroups.IsMildSolution T.toStronglyContinuousSemigroup.generator u₀ u)
    (hv : TauCeti.Semigroups.IsMildSolution T.toStronglyContinuousSemigroup.generator u₀ v) :
    Set.EqOn u v (Set.Ici 0) ∧ ∀ {t : ℝ}, 0 ≤ t → u t = T.op t u₀ := by
  refine ⟨hu.unique hv, fun {t} ht ↦ ?_⟩
  rw [hu.eq_realOperator ht, T.toStronglyContinuousSemigroup_realOperator_apply ht _]

/-- Any two inhomogeneous mild solutions for `T.toStronglyContinuousSemigroup.generator` on a
Banach space agree on `[0, ∞)` and coincide with `T.mildSolution u₀ f`. -/
theorem eqOn_and_eq_mildSolution_of_isInhomogeneousMildSolution [CompleteSpace X]
    (T : OperatorSemigroup.C0Semigroup ℝ X) {u₀ : X} {f u v : ℝ → X}
    (hu : TauCeti.Semigroups.IsInhomogeneousMildSolution
      T.toStronglyContinuousSemigroup.generator f u₀ u)
    (hv : TauCeti.Semigroups.IsInhomogeneousMildSolution
      T.toStronglyContinuousSemigroup.generator f u₀ v) :
    Set.EqOn u v (Set.Ici 0) ∧ ∀ {t : ℝ}, 0 ≤ t → u t = T.mildSolution u₀ f t := by
  refine ⟨hu.unique hv, fun {t} ht ↦ ?_⟩
  rw [hu.eq_duhamel ht, T.mildSolution_eq_duhamel _ _ ht]

end CauchyProblem

section NonVacuity

private theorem real_ofBounded_neg_two_hasGrowthBound :
    (OperatorSemigroup.C0Semigroup.ofStronglyContinuousSemigroup
      (TauCeti.Semigroups.StronglyContinuousSemigroup.ofBounded
        ((-2 : ℝ) • ContinuousLinearMap.id ℝ ℝ))).HasGrowthBound 1 (-2) := by
  rw [OperatorSemigroup.C0Semigroup.hasGrowthBound_iff]
  intro t ht
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦ ?_
  have h_op :
      (OperatorSemigroup.C0Semigroup.ofBounded ((-2 : ℝ) • ContinuousLinearMap.id ℝ ℝ)).op t =
        NormedSpace.exp (t • ((-2 : ℝ) • ContinuousLinearMap.id ℝ ℝ)) := by
    rw [OperatorSemigroup.C0Semigroup.ofBounded_op, RCLike.ofReal_real_eq_id, id_eq]
  rw [OperatorSemigroup.C0Semigroup.ofStronglyContinuousSemigroup_op,
    TauCeti.Semigroups.StronglyContinuousSemigroup.ofBounded_realOperator_of_nonneg _ ht,
    ← h_op, OperatorSemigroup.C0Semigroup.ofBounded_smul_id_op_apply (𝕜 := ℝ),
    RCLike.ofReal_real_eq_id, id_eq, ← Real.exp_eq_exp_ℝ, norm_mul,
    Real.norm_of_nonneg (Real.exp_nonneg _), one_mul, show t * (-2 : ℝ) = (-2 : ℝ) * t by ring]

private theorem witness_boundedPerturbation_decay :
    let T₀ := OperatorSemigroup.C0Semigroup.ofStronglyContinuousSemigroup
      (TauCeti.Semigroups.StronglyContinuousSemigroup.ofBounded
        ((-2 : ℝ) • ContinuousLinearMap.id ℝ ℝ))
    let B : ℝ →L[ℝ] ℝ := (1 : ℝ) • ContinuousLinearMap.id ℝ ℝ
    ∃ T_B : OperatorSemigroup.C0Semigroup ℝ ℝ,
      IsZeroExtendedC0Semigroup T_B ∧
      T_B.generatorPMap = (B : ℝ →ₗ[ℝ] ℝ) +ᵥ T₀.generatorPMap ∧
      T_B.HasGrowthBound 1 (-1) ∧
      T_B.toStronglyContinuousSemigroup.IsUniformlyExponentiallyStable ∧
      (∀ (x : ℝ) {t : ℝ}, 0 ≤ t → T_B.op t x = T₀.mildSolution x (fun s ↦ B (T_B.op s x)) t) := by
  let S₀ := TauCeti.Semigroups.StronglyContinuousSemigroup.ofBounded
    ((-2 : ℝ) • ContinuousLinearMap.id ℝ ℝ)
  let T₀ := OperatorSemigroup.C0Semigroup.ofStronglyContinuousSemigroup S₀
  let B : ℝ →L[ℝ] ℝ := (1 : ℝ) • ContinuousLinearMap.id ℝ ℝ
  have hBnorm : ‖B‖ = 1 := by simp [B]
  obtain ⟨T_B, hTB0, hTBgen, hTBhb, hTBdu, _⟩ :=
    exists_real_c0Semigroup_boundedPerturbation T₀ le_rfl real_ofBounded_neg_two_hasGrowthBound B
  have hTBhb' : T_B.HasGrowthBound 1 (-1) := by
    have heq : (-2 : ℝ) + 1 * ‖B‖ = -1 := by rw [hBnorm]; ring
    rwa [heq] at hTBhb
  have hTB_stable : T_B.toStronglyContinuousSemigroup.IsUniformlyExponentiallyStable := by
    rw [TauCeti.Semigroups.StronglyContinuousSemigroup.isUniformlyExponentiallyStable_iff]
    exact ⟨1, zero_lt_one, 1,
      (hasGrowthBound_c0Semigroup_iff_toStronglyContinuousSemigroup T_B le_rfl).mp hTBhb'⟩
  exact ⟨T_B, hTB0, hTBgen, hTBhb', hTB_stable, hTBdu⟩

end NonVacuity

end PaperLib.Analysis.Semigroups
