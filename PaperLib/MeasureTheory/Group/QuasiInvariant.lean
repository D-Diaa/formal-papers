module

public import Mathlib.MeasureTheory.Group.ModularCharacter
public import Mathlib.MeasureTheory.Measure.Decomposition.Lebesgue
public import TauCeti.MeasureTheory.Group.TypeTags

import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import TauCeti.MeasureTheory.Group.ModularCharacter

/-!
# Quasi-Invariant Group Actions and the Mackey--Zimmer Radon--Nikodym Cocycle

This module develops quasi-invariant actions on measurable spaces, permanence properties under
measure equivalence and positive weights, the Mackey--Zimmer Radon--Nikodym action cocycle calculus
on $\sigma$-finite measure spaces, cohomologous density transformations, Mackey's coboundary
invariance criterion, specialization of right Haar translation to the inverse modular character, and
concrete separation witnesses on $\mathbb{Z}$ and `Multiplicative ℤ`.

Given an action of `M` on a measurable space `X` equipped with a measure `μ`, the mixin class
`MeasureTheory.IsSMulQuasiInvariant M X μ` (additive counterpart
`MeasureTheory.IsVAddQuasiInvariant M X μ`) expresses that preimages of `μ`-null measurable sets
under each translation `(c • ·)` remain `μ`-null. When a group `G` acts measurably on a
$\sigma$-finite `G`-quasi-invariant space `(X, μ)`, the Radon--Nikodym action cocycle
$\omega_\mu(g, x) := \frac{d((g^{-1})_\# \mu)}{d\mu}(x)$
(`MeasureTheory.smulRNCocycle μ g`, additive `MeasureTheory.vaddRNCocycle μ g`) governs change of
variables for lower Lebesgue and Bochner integrals, satisfies the multiplicative $1$-cocycle law
$\omega_\mu(g h, x) = \omega_\mu(g, h \cdot x)\,\omega_\mu(h, x)$ almost everywhere, and detects
invariant measures in the measure class of `μ` via the coboundary equation
$w(g \cdot x)\,\omega_\mu(g, x) = w(x)$.

## Main declarations

- `MeasureTheory.IsSMulQuasiInvariant`, `MeasureTheory.IsVAddQuasiInvariant`: mixin classes for
  measures whose null measurable sets are preserved under scalar multiplication or vector addition.
- `MeasureTheory.smulRNCocycle`, `MeasureTheory.vaddRNCocycle`: the Radon--Nikodym action cocycle
  `((g⁻¹ • ·)_* μ).rnDeriv μ` valued in `ℝ≥0∞`.
- `MeasureTheory.smulNNRNCocycle`, `MeasureTheory.vaddNNRNCocycle`: the finite `ℝ≥0`-valued
  Radon--Nikodym action cocycle `(smulRNCocycle μ g x).toNNReal` for Bochner integration.
- `MeasureTheory.isSMulQuasiInvariant_tfae`,
  `MeasureTheory.isSMulQuasiInvariant_iff_forall_quasiMeasurePreserving`,
  `MeasureTheory.isSMulQuasiInvariant_iff_forall_map_smul_absolutelyContinuous`,
  `MeasureTheory.isSMulQuasiInvariant_iff_measure_smul_eq_zero`: equivalent characterizations of
  quasi-invariant group actions, including null-set preservation on arbitrary subsets.
- `MeasureTheory.IsSMulQuasiInvariant.of_absolutelyContinuous`,
  `MeasureTheory.IsSMulQuasiInvariant.withDensity₀`,
  `MeasureTheory.IsSMulQuasiInvariant.withDensity`,
  `MeasureTheory.instIsSMulQuasiInvariantOpOfRegular`: permanence across mutually absolutely
  continuous measures and positive weights, and right-translation quasi-invariance of regular left
  Haar measures.
- `MeasureTheory.withDensity_smulRNCocycle`, `MeasureTheory.lintegral_comp_smul`,
  `MeasureTheory.integral_comp_smul_eq_withDensity`,
  `MeasureTheory.integral_comp_smul_eq_nnreal_smul`, `MeasureTheory.smulRNCocycle_one`,
  `MeasureTheory.smulRNCocycle_mul`, `MeasureTheory.smulRNCocycle_inv_mul_ae`,
  `MeasureTheory.smulRNCocycle_pos_ae`: the Mackey--Zimmer Radon--Nikodym cocycle calculus.
- `MeasureTheory.smulRNCocycle_withDensity`, `MeasureTheory.smulInvariantMeasure_withDensity_iff`,
  `MeasureTheory.smulInvariantMeasure_iff_smulRNCocycle_ae_eq_one`,
  `MeasureTheory.smulRNCocycle_op_eq_modularCharacter_inv`: cohomologous density transformation,
  Mackey's coboundary criterion, and modular specialization on locally compact groups.
- `MeasureTheory.intGeomWeight`, `MeasureTheory.intGeomMeasure`,
  `MeasureTheory.isFiniteMeasure_intGeomMeasure`,
  `MeasureTheory.isVAddQuasiInvariant_intGeomMeasure`,
  `MeasureTheory.not_vaddInvariantMeasure_intGeomMeasure`,
  `MeasureTheory.not_isVAddQuasiInvariant_dirac_zero_int`,
  `MeasureTheory.not_isSMulQuasiInvariant_dirac_one_multiplicative_int`: separation witnesses on `ℤ`
  and `Multiplicative ℤ`.
-/

@[expose] public section

open scoped ENNReal NNReal Pointwise
open Set Filter

namespace MeasureTheory

/-! ### Quasi-invariant actions and the Radon--Nikodym action cocycle -/

section Defs

/-- A measure `μ : Measure X` is quasi-invariant under an additive action (or vector addition) of
`M` on `X` if for every `c : M` and every measurable set `s : Set X` with `μ s = 0`, the preimage
`(c +ᵥ ·) ⁻¹' s` also has `μ`-measure zero. -/
class IsVAddQuasiInvariant (M X : Type*) [VAdd M X] [MeasurableSpace X] (μ : Measure X) :
    Prop where
  /-- Preimages of `μ`-null measurable sets under vector addition `(c +ᵥ ·)` are `μ`-null. -/
  measure_preimage_vadd_of_null :
    ∀ (c : M) ⦃s : Set X⦄, MeasurableSet s → μ s = 0 → μ ((c +ᵥ ·) ⁻¹' s) = 0

/-- A measure `μ : Measure X` is quasi-invariant under a multiplicative action (or scalar
multiplication) of `M` on `X` if for every `c : M` and every measurable set `s : Set X` with
`μ s = 0`, the preimage `(c • ·) ⁻¹' s` also has `μ`-measure zero. -/
@[to_additive]
class IsSMulQuasiInvariant (M X : Type*) [SMul M X] [MeasurableSpace X] (μ : Measure X) :
    Prop where
  /-- Preimages of `μ`-null measurable sets under scalar multiplication `(c • ·)` are `μ`-null. -/
  measure_preimage_smul_of_null :
    ∀ (c : M) ⦃s : Set X⦄, MeasurableSet s → μ s = 0 → μ ((c • ·) ⁻¹' s) = 0

/-- Characterization of `MeasureTheory.IsSMulQuasiInvariant` via null preimages of measurable sets
under `(c • ·)`. -/
@[to_additive (attr := simp, grind =)
/-- Characterization of `MeasureTheory.IsVAddQuasiInvariant` via null preimages of measurable sets
under `(c +ᵥ ·)`. -/]
theorem isSMulQuasiInvariant_iff (M X : Type*) [SMul M X] [MeasurableSpace X] (μ : Measure X) :
    IsSMulQuasiInvariant M X μ ↔
      ∀ (c : M) ⦃s : Set X⦄, MeasurableSet s → μ s = 0 → μ ((c • ·) ⁻¹' s) = 0 :=
  ⟨fun h ↦ h.measure_preimage_smul_of_null, fun h ↦ ⟨h⟩⟩

/-- Definitional characterization of `MeasureTheory.IsSMulQuasiInvariant`. -/
@[to_additive /-- Definitional characterization of `MeasureTheory.IsVAddQuasiInvariant`. -/]
theorem isSMulQuasiInvariant_def (M X : Type*) [SMul M X] [MeasurableSpace X] (μ : Measure X) :
    IsSMulQuasiInvariant M X μ ↔
      ∀ (c : M) ⦃s : Set X⦄, MeasurableSet s → μ s = 0 → μ ((c • ·) ⁻¹' s) = 0 :=
  isSMulQuasiInvariant_iff M X μ

/-- The Radon--Nikodym action cocycle $\omega_\mu(g, x) = \frac{d((g^{-1})_\# \mu)}{d\mu}(x)$ of
`μ : Measure X` at `g : G`, defined as `(Measure.map (g⁻¹ • ·) μ).rnDeriv μ`. -/
@[to_additive /-- The additive Radon--Nikodym action cocycle `(Measure.map (-g +ᵥ ·) μ).rnDeriv μ`
of `μ : Measure X` at `g : G`. -/]
noncomputable def smulRNCocycle {G X : Type*} [Inv G] [SMul G X] [MeasurableSpace X]
    (μ : Measure X) (g : G) : X → ℝ≥0∞ :=
  (Measure.map (g⁻¹ • ·) μ).rnDeriv μ

/-- Definitional equation for `MeasureTheory.smulRNCocycle`. -/
@[to_additive /-- Definitional equation for `MeasureTheory.vaddRNCocycle`. -/]
theorem smulRNCocycle_def {G X : Type*} [Inv G] [SMul G X] [MeasurableSpace X]
    (μ : Measure X) (g : G) :
    smulRNCocycle μ g = (Measure.map (g⁻¹ • ·) μ).rnDeriv μ :=
  rfl

/-- Pointwise evaluation of `MeasureTheory.smulRNCocycle`. -/
@[to_additive (attr := grind =) /-- Pointwise evaluation of `MeasureTheory.vaddRNCocycle`. -/]
theorem smulRNCocycle_apply {G X : Type*} [Inv G] [SMul G X] [MeasurableSpace X]
    (μ : Measure X) (g : G) (x : X) :
    smulRNCocycle μ g x = (Measure.map (g⁻¹ • ·) μ).rnDeriv μ x :=
  rfl

/-- The Radon--Nikodym action cocycle `smulRNCocycle μ g` is measurable. -/
@[to_additive (attr := simp, fun_prop)
/-- The additive Radon--Nikodym action cocycle `vaddRNCocycle μ g` is measurable. -/]
theorem measurable_smulRNCocycle {G X : Type*} [Inv G] [SMul G X] [MeasurableSpace X]
    (μ : Measure X) (g : G) : Measurable (smulRNCocycle μ g) :=
  Measure.measurable_rnDeriv _ _

/-- The `ℝ≥0`-valued Radon--Nikodym action cocycle `(smulRNCocycle μ g x).toNNReal`, agreeing with
`smulRNCocycle μ g x` wherever finite and taking `0` at `⊤`. -/
@[to_additive /-- The `ℝ≥0`-valued additive Radon--Nikodym action cocycle
`(vaddRNCocycle μ g x).toNNReal`, agreeing with `vaddRNCocycle μ g x` wherever finite. -/]
noncomputable def smulNNRNCocycle {G X : Type*} [Inv G] [SMul G X] [MeasurableSpace X]
    (μ : Measure X) (g : G) (x : X) : ℝ≥0 :=
  (smulRNCocycle μ g x).toNNReal

/-- Definitional equation for `MeasureTheory.smulNNRNCocycle`. -/
@[to_additive /-- Definitional equation for `MeasureTheory.vaddNNRNCocycle`. -/]
theorem smulNNRNCocycle_def {G X : Type*} [Inv G] [SMul G X] [MeasurableSpace X]
    (μ : Measure X) (g : G) :
    smulNNRNCocycle μ g = fun x ↦ (smulRNCocycle μ g x).toNNReal :=
  rfl

/-- Pointwise evaluation of `MeasureTheory.smulNNRNCocycle`. -/
@[to_additive (attr := simp, grind =)
/-- Pointwise evaluation of `MeasureTheory.vaddNNRNCocycle`. -/]
theorem smulNNRNCocycle_apply {G X : Type*} [Inv G] [SMul G X] [MeasurableSpace X]
    (μ : Measure X) (g : G) (x : X) :
    smulNNRNCocycle μ g x = (smulRNCocycle μ g x).toNNReal :=
  rfl

/-- The `ℝ≥0`-valued Radon--Nikodym action cocycle `smulNNRNCocycle μ g` is measurable. -/
@[to_additive (attr := simp, fun_prop)
/-- The `ℝ≥0`-valued additive Radon--Nikodym action cocycle `vaddNNRNCocycle μ g` is measurable. -/]
theorem measurable_smulNNRNCocycle {G X : Type*} [Inv G] [SMul G X] [MeasurableSpace X]
    (μ : Measure X) (g : G) : Measurable (smulNNRNCocycle μ g) :=
  (measurable_smulRNCocycle μ g).ennreal_toNNReal

end Defs

/-! ### Basic instances, permanence, and characterizations -/

section BasicInstancesAndPermanence

variable {M X Y : Type*} [SMul M X] [MeasurableSpace X]

/-- Every `M`-invariant measure on `X` is `M`-quasi-invariant. -/
@[to_additive /-- Every `M`-invariant measure under an additive action on `X` is
`M`-quasi-invariant. -/]
instance instIsSMulQuasiInvariantOfSMulInvariantMeasure (μ : Measure X)
    [SMulInvariantMeasure M X μ] : IsSMulQuasiInvariant M X μ where
  measure_preimage_smul_of_null c _ hs hμ := by
    rw [SMulInvariantMeasure.measure_preimage_smul c hs, hμ]

/-- The zero measure on `X` is `M`-quasi-invariant. -/
@[to_additive /-- The zero measure on `X` is `M`-quasi-invariant under any additive action. -/]
instance instIsSMulQuasiInvariantZero : IsSMulQuasiInvariant M X (0 : Measure X) :=
  inferInstance

/-- Any `M`-quasi-invariant measure preserves `μ`-null sets under preimages along `(c • ·)` for
arbitrary (not necessarily measurable) subsets. -/
@[to_additive /-- Any `M`-quasi-invariant measure preserves `μ`-null sets under preimages along
`(c +ᵥ ·)` for arbitrary subsets. -/]
theorem IsSMulQuasiInvariant.measure_preimage_smul_null {μ : Measure X}
    [IsSMulQuasiInvariant M X μ] (c : M) {s : Set X} (hs : μ s = 0) :
    μ ((c • ·) ⁻¹' s) = 0 := by
  refine measure_mono_null (preimage_mono (subset_toMeasurable μ s)) ?_
  exact IsSMulQuasiInvariant.measure_preimage_smul_of_null c (measurableSet_toMeasurable μ s)
    (by rw [measure_toMeasurable, hs])

/-- Scalar multiplication by `c : M` sends `ae μ` into itself for `M`-quasi-invariant `μ`. -/
@[to_additive /-- Vector addition by `c : M` sends `ae μ` into itself for `M`-quasi-invariant
`μ`. -/]
theorem IsSMulQuasiInvariant.tendsto_smul_ae {μ : Measure X} [IsSMulQuasiInvariant M X μ] (c : M) :
    Tendsto (c • ·) (ae μ) (ae μ) := fun _ hs ↦
  IsSMulQuasiInvariant.measure_preimage_smul_null c hs

/-- Transfer of `IsSMulQuasiInvariant` across mutually absolutely continuous measures. -/
@[to_additive /-- Transfer of `IsVAddQuasiInvariant` across mutually absolutely continuous
measures. -/]
theorem IsSMulQuasiInvariant.of_absolutelyContinuous {μ ν : Measure X}
    [IsSMulQuasiInvariant M X μ] (hμν : μ ≪ ν) (hνμ : ν ≪ μ) :
    IsSMulQuasiInvariant M X ν where
  measure_preimage_smul_of_null c _ hs hνs :=
    hνμ (IsSMulQuasiInvariant.measure_preimage_smul_of_null c hs (hμν hνs))

/-- Sums of `M`-quasi-invariant measures are `M`-quasi-invariant. -/
@[to_additive /-- Sums of `M`-quasi-invariant measures are `M`-quasi-invariant. -/]
instance instIsSMulQuasiInvariantAdd {μ ν : Measure X} [IsSMulQuasiInvariant M X μ]
    [IsSMulQuasiInvariant M X ν] : IsSMulQuasiInvariant M X (μ + ν) where
  measure_preimage_smul_of_null c s hs hμν := by
    simp only [add_apply, add_eq_zero] at hμν ⊢
    exact ⟨IsSMulQuasiInvariant.measure_preimage_smul_of_null c hs hμν.1,
      IsSMulQuasiInvariant.measure_preimage_smul_of_null c hs hμν.2⟩

/-- Scaling an `M`-quasi-invariant measure by `a : ℝ≥0∞` preserves `M`-quasi-invariance. -/
@[to_additive /-- Scaling an `M`-quasi-invariant measure by `a : ℝ≥0∞` preserves
`M`-quasi-invariance. -/]
instance instIsSMulQuasiInvariantSMul {μ : Measure X} [IsSMulQuasiInvariant M X μ] (a : ℝ≥0∞) :
    IsSMulQuasiInvariant M X (a • μ) where
  measure_preimage_smul_of_null c s hs haμ := by
    simp only [smul_apply, smul_eq_mul, mul_eq_zero] at haμ ⊢
    exact haμ.imp_right (IsSMulQuasiInvariant.measure_preimage_smul_of_null c hs)

/-- Scaling an `M`-quasi-invariant measure by `a : ℝ≥0` preserves `M`-quasi-invariance. -/
@[to_additive /-- Scaling an `M`-quasi-invariant measure by `a : ℝ≥0` preserves
`M`-quasi-invariance. -/]
instance instIsSMulQuasiInvariantSMulNNReal {μ : Measure X} [IsSMulQuasiInvariant M X μ]
    (a : ℝ≥0) : IsSMulQuasiInvariant M X (a • μ) :=
  instIsSMulQuasiInvariantSMul (a : ℝ≥0∞)

/-- Weighting an `M`-quasi-invariant measure `μ` by an `AEMeasurable` a.e.-nonzero density `w`
preserves `M`-quasi-invariance. -/
@[to_additive /-- Weighting an `M`-quasi-invariant measure `μ` by an `AEMeasurable` a.e.-nonzero
density `w` preserves `M`-quasi-invariance. -/]
theorem IsSMulQuasiInvariant.withDensity₀ {μ : Measure X} [IsSMulQuasiInvariant M X μ]
    {w : X → ℝ≥0∞} (hw : AEMeasurable w μ) (hw0 : ∀ᵐ x ∂μ, w x ≠ 0) :
    IsSMulQuasiInvariant M X (μ.withDensity w) :=
  IsSMulQuasiInvariant.of_absolutelyContinuous (withDensity_absolutelyContinuous' hw hw0)
    (withDensity_absolutelyContinuous μ w)

/-- Weighting an `M`-quasi-invariant measure `μ` by a measurable a.e.-nonzero density `w` preserves
`M`-quasi-invariance. -/
@[to_additive /-- Weighting an `M`-quasi-invariant measure `μ` by a measurable a.e.-nonzero density
`w` preserves `M`-quasi-invariance. -/]
theorem IsSMulQuasiInvariant.withDensity {μ : Measure X} [IsSMulQuasiInvariant M X μ]
    {w : X → ℝ≥0∞} (hw : Measurable w) (hw0 : ∀ᵐ x ∂μ, w x ≠ 0) :
    IsSMulQuasiInvariant M X (μ.withDensity w) :=
  IsSMulQuasiInvariant.withDensity₀ hw.aemeasurable hw0

/-- For any measurable weight `w : X → ℝ≥0∞` satisfying `w x ≠ 0` and `w x < ⊤` `μ`-almost
everywhere on a $\sigma$-finite `M`-quasi-invariant space `(X, μ)`, `μ.withDensity w` is both
$\sigma$-finite and `M`-quasi-invariant. -/
@[to_additive /-- For any measurable weight `w : X → ℝ≥0∞` satisfying `w x ≠ 0` and `w x < ⊤`
`μ`-almost everywhere on a $\sigma$-finite `M`-quasi-invariant space `(X, μ)`, `μ.withDensity w`
is both $\sigma$-finite and `M`-quasi-invariant. -/]
theorem IsSMulQuasiInvariant.sigmaFinite_and_withDensity {μ : Measure X} [SigmaFinite μ]
    [IsSMulQuasiInvariant M X μ] {w : X → ℝ≥0∞} (hw : Measurable w)
    (hw0 : ∀ᵐ x ∂μ, w x ≠ 0) (hwt : ∀ᵐ x ∂μ, w x < ⊤) :
    SigmaFinite (μ.withDensity w) ∧ IsSMulQuasiInvariant M X (μ.withDensity w) :=
  ⟨SigmaFinite.withDensity_of_ne_top (hwt.mono fun _ hx ↦ hx.ne),
    IsSMulQuasiInvariant.withDensity hw hw0⟩

/-- Pushing forward an `M`-quasi-invariant measure along an `M`-equivariant `MeasurableEquiv`
preserves `M`-quasi-invariance. -/
@[to_additive /-- Pushing forward an `M`-quasi-invariant measure along an `M`-equivariant
`MeasurableEquiv` preserves `M`-quasi-invariance. -/]
theorem IsSMulQuasiInvariant.map_measurableEquiv [SMul M Y] [MeasurableSpace Y]
    {μ : Measure X} [IsSMulQuasiInvariant M X μ] (e : X ≃ᵐ Y)
    (he : ∀ (c : M) (x : X), e (c • x) = c • e x) :
    IsSMulQuasiInvariant M Y (Measure.map e μ) where
  measure_preimage_smul_of_null c s hs hmap := by
    have hs' : μ (e ⁻¹' s) = 0 := by rwa [Measure.map_apply e.measurable hs] at hmap
    rw [e.map_apply ((c • ·) ⁻¹' s)]
    have hpre : e ⁻¹' ((c • ·) ⁻¹' s) = (c • ·) ⁻¹' (e ⁻¹' s) := by
      ext x
      simp [he c x]
    rw [hpre]
    exact IsSMulQuasiInvariant.measure_preimage_smul_of_null c (hs.preimage e.measurable) hs'

/-- Equivalence of `IsSMulQuasiInvariant` along an `M`-equivariant `MeasurableEquiv`. -/
@[to_additive /-- Equivalence of `IsVAddQuasiInvariant` along an `M`-equivariant
`MeasurableEquiv`. -/]
theorem isSMulQuasiInvariant_map_measurableEquiv_iff [SMul M Y] [MeasurableSpace Y]
    {μ : Measure X} (e : X ≃ᵐ Y) (he : ∀ (c : M) (x : X), e (c • x) = c • e x) :
    IsSMulQuasiInvariant M Y (Measure.map e μ) ↔ IsSMulQuasiInvariant M X μ := by
  refine ⟨fun h ↦ ?_, fun _ ↦ IsSMulQuasiInvariant.map_measurableEquiv e he⟩
  have hsymm : ∀ (c : M) (y : Y), e.symm (c • y) = c • e.symm y := fun c y ↦
    e.injective (by simp [he c (e.symm y)])
  have hback : IsSMulQuasiInvariant M X (Measure.map e.symm (Measure.map e μ)) :=
    IsSMulQuasiInvariant.map_measurableEquiv e.symm hsymm
  simpa [MeasurableEquiv.map_symm_map] using hback

end BasicInstancesAndPermanence

section GroupCharacterizations

section PureGroupAction

variable {G X : Type*} [Group G] [MulAction G X] [MeasurableSpace X] (μ : Measure X)

/-- Under a `G`-quasi-invariant group action, scalar multiplication preserves null sets for **all**
(not necessarily measurable) subsets `s : Set X`. -/
@[to_additive /-- Under a `G`-quasi-invariant additive group action, vector addition preserves null
sets for **all** subsets `s : Set X`. -/]
theorem IsSMulQuasiInvariant.measure_smul_eq_zero_iff [IsSMulQuasiInvariant G X μ]
    (g : G) (s : Set X) :
    μ (g • s) = 0 ↔ μ s = 0 := by
  have haux : ∀ (h : G) (t : Set X), μ t = 0 → μ (h • t) = 0 := by
    intro h t ht
    rw [← preimage_smul_inv]
    exact IsSMulQuasiInvariant.measure_preimage_smul_null h⁻¹ ht
  refine ⟨fun h ↦ ?_, haux g s⟩
  simpa [inv_smul_smul] using haux g⁻¹ (g • s) h

/-- Preimages under `(g • ·)` preserve null sets for all subsets `s : Set X`. -/
@[to_additive /-- Preimages under `(g +ᵥ ·)` preserve null sets for all subsets `s : Set X`. -/]
theorem IsSMulQuasiInvariant.measure_preimage_smul_eq_zero_iff [IsSMulQuasiInvariant G X μ]
    (g : G) (s : Set X) :
    μ ((g • ·) ⁻¹' s) = 0 ↔ μ s = 0 := by
  rw [preimage_smul]
  exact IsSMulQuasiInvariant.measure_smul_eq_zero_iff μ g⁻¹ s

/-- Under a `G`-quasi-invariant group action, `Filter.map (g • ·) (ae μ) = ae μ`. -/
@[to_additive /-- Under a `G`-quasi-invariant additive group action,
`Filter.map (g +ᵥ ·) (ae μ) = ae μ`. -/]
theorem IsSMulQuasiInvariant.map_smul_ae [IsSMulQuasiInvariant G X μ] (g : G) :
    Filter.map (g • ·) (ae μ) = ae μ := by
  ext s
  simp only [mem_map, mem_ae_iff, ← preimage_compl]
  exact IsSMulQuasiInvariant.measure_preimage_smul_eq_zero_iff μ g sᶜ

/-- Characterization of `IsSMulQuasiInvariant G X μ` via `μ (g • s) = 0 ↔ μ s = 0` for all
subsets `s : Set X`. -/
@[to_additive /-- Characterization of `IsVAddQuasiInvariant G X μ` via `μ (g +ᵥ s) = 0 ↔ μ s = 0`
for all subsets `s : Set X`. -/]
theorem isSMulQuasiInvariant_iff_measure_smul_eq_zero :
    IsSMulQuasiInvariant G X μ ↔ ∀ (g : G) (s : Set X), μ (g • s) = 0 ↔ μ s = 0 := by
  refine ⟨fun _ ↦ IsSMulQuasiInvariant.measure_smul_eq_zero_iff μ, fun h ↦ ⟨fun c s _ hμs ↦ ?_⟩⟩
  rw [preimage_smul]
  exact (h c⁻¹ s).mpr hμs

end PureGroupAction

section MeasurableGroupAction

variable {G X : Type*} [Group G] [MulAction G X] [MeasurableSpace X] [MeasurableConstSMul G X]
  (μ : Measure X)

/-- Every translation `(g • ·)` is `QuasiMeasurePreserving` for a `G`-quasi-invariant `μ`. -/
@[to_additive (attr := fun_prop) /-- Every translation `(g +ᵥ ·)` is `QuasiMeasurePreserving` for a
`G`-quasi-invariant `μ`. -/]
theorem IsSMulQuasiInvariant.quasiMeasurePreserving_smul [IsSMulQuasiInvariant G X μ] (g : G) :
    QuasiMeasurePreserving (g • ·) μ μ := by
  refine ⟨(measurable_const_smul g).aemeasurable,
    Measure.AbsolutelyContinuous.mk fun s hs hμs ↦ ?_⟩
  rw [Measure.map_apply (measurable_const_smul g) hs]
  exact IsSMulQuasiInvariant.measure_preimage_smul_of_null g hs hμs

/-- Under a measurable `G`-quasi-invariant group action, `Measure.map (g • ·) μ ≪ μ`. -/
@[to_additive /-- Under a measurable `G`-quasi-invariant additive group action,
`Measure.map (g +ᵥ ·) μ ≪ μ`. -/]
theorem IsSMulQuasiInvariant.map_smul_absolutelyContinuous [IsSMulQuasiInvariant G X μ] (g : G) :
    Measure.map (g • ·) μ ≪ μ :=
  (IsSMulQuasiInvariant.quasiMeasurePreserving_smul μ g).absolutelyContinuous

/-- Under a measurable `G`-quasi-invariant group action, `μ ≪ Measure.map (g • ·) μ`. -/
@[to_additive /-- Under a measurable `G`-quasi-invariant additive group action,
`μ ≪ Measure.map (g +ᵥ ·) μ`. -/]
theorem IsSMulQuasiInvariant.absolutelyContinuous_map_smul [IsSMulQuasiInvariant G X μ] (g : G) :
    μ ≪ Measure.map (g • ·) μ := by
  refine Measure.AbsolutelyContinuous.mk fun s hs hmap ↦ ?_
  rw [Measure.map_apply (measurable_const_smul g) hs] at hmap
  exact (IsSMulQuasiInvariant.measure_preimage_smul_eq_zero_iff μ g s).mp hmap

/-- `IsSMulQuasiInvariant G X μ` iff `QuasiMeasurePreserving (g • ·) μ μ` for all `g : G`. -/
@[to_additive /-- `IsVAddQuasiInvariant G X μ` iff `QuasiMeasurePreserving (g +ᵥ ·) μ μ` for all
`g : G`. -/]
theorem isSMulQuasiInvariant_iff_forall_quasiMeasurePreserving :
    IsSMulQuasiInvariant G X μ ↔ ∀ g : G, QuasiMeasurePreserving (g • ·) μ μ := by
  refine ⟨fun _ ↦ IsSMulQuasiInvariant.quasiMeasurePreserving_smul μ, fun h ↦ ⟨fun c s _ hμs ↦ ?_⟩⟩
  exact (h c).preimage_null hμs

/-- `IsSMulQuasiInvariant G X μ` iff `Measure.map (g • ·) μ ≪ μ` for all `g : G`. -/
@[to_additive /-- `IsVAddQuasiInvariant G X μ` iff `Measure.map (g +ᵥ ·) μ ≪ μ` for all
`g : G`. -/]
theorem isSMulQuasiInvariant_iff_forall_map_smul_absolutelyContinuous :
    IsSMulQuasiInvariant G X μ ↔ ∀ g : G, Measure.map (g • ·) μ ≪ μ := by
  rw [isSMulQuasiInvariant_iff_forall_quasiMeasurePreserving]
  exact forall_congr' fun g ↦
    ⟨QuasiMeasurePreserving.absolutelyContinuous,
      fun h ↦ ⟨(measurable_const_smul g).aemeasurable, h⟩⟩

/-- Equivalent characterizations of `IsSMulQuasiInvariant G X μ` under a measurable group action:
null-preimage quasi-invariance, `QuasiMeasurePreserving (g • ·) μ μ`, `Measure.map (g • ·) μ ≪ μ`,
and `μ (g • s) = 0 ↔ μ s = 0` for all subsets `s : Set X`. -/
@[to_additive /-- Equivalent characterizations of `IsVAddQuasiInvariant G X μ` under a measurable
additive group action. -/]
theorem isSMulQuasiInvariant_tfae :
    List.TFAE
      [IsSMulQuasiInvariant G X μ,
        ∀ g : G, QuasiMeasurePreserving (g • ·) μ μ,
        ∀ g : G, Measure.map (g • ·) μ ≪ μ,
        ∀ (g : G) (s : Set X), μ (g • s) = 0 ↔ μ s = 0] := by
  tfae_have 1 ↔ 2 := isSMulQuasiInvariant_iff_forall_quasiMeasurePreserving μ
  tfae_have 1 ↔ 3 := isSMulQuasiInvariant_iff_forall_map_smul_absolutelyContinuous μ
  tfae_have 1 ↔ 4 := isSMulQuasiInvariant_iff_measure_smul_eq_zero μ
  tfae_finish

end MeasurableGroupAction

end GroupCharacterizations

section RightHaarQuasiInvariance

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
  [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure] [μ.Regular]

/-- On a locally compact Borel topological group `G`, any regular left Haar measure `μ` is
quasi-invariant under the right-multiplication action `gᵐᵒᵖ • x = x * g` of `Gᵐᵒᵖ`. -/
instance instIsSMulQuasiInvariantOpOfRegular : IsSMulQuasiInvariant Gᵐᵒᵖ G μ := by
  rw [isSMulQuasiInvariant_iff_forall_quasiMeasurePreserving]
  intro g
  exact Measure.quasiMeasurePreserving_mul_right_of_regular μ (MulOpposite.unop g)

end RightHaarQuasiInvariance

/-! ### Mackey--Zimmer Radon--Nikodym cocycle calculus -/

section RNCocycleCalculus

section SigmaFiniteOnly

variable {G X : Type*} [Group G] [MulAction G X] [MeasurableSpace X] (μ : Measure X)
  [SigmaFinite μ]

/-- Identity normalization: on any $\sigma$-finite space, `smulRNCocycle μ 1 =ᵐ[μ] 1`. -/
@[to_additive /-- Identity normalization: on any $\sigma$-finite space,
`vaddRNCocycle μ 0 =ᵐ[μ] 1`. -/]
theorem smulRNCocycle_one : smulRNCocycle μ (1 : G) =ᵐ[μ] 1 := by
  have hmap : Measure.map ((1 : G)⁻¹ • ·) μ = μ := by
    simp [one_smul]
  rw [smulRNCocycle_def, hmap]
  exact Measure.rnDeriv_self μ

section MeasurableActionSigmaFinite

variable [MeasurableConstSMul G X]

/-- Pushing forward a $\sigma$-finite `μ` along `(g • ·)` produces a $\sigma$-finite measure. -/
@[to_additive /-- Pushing forward a $\sigma$-finite `μ` along `(g +ᵥ ·)` produces a
$\sigma$-finite measure. -/]
theorem sigmaFinite_map_smul (g : G) : SigmaFinite (Measure.map (g • ·) μ) :=
  (MeasurableEquiv.smul g).sigmaFinite_map

/-- On a $\sigma$-finite space with a measurable `G`-action, `smulRNCocycle μ g x < ⊤` a.e. -/
@[to_additive /-- On a $\sigma$-finite space with a measurable additive `G`-action,
`vaddRNCocycle μ g x < ⊤` a.e. -/]
theorem smulRNCocycle_lt_top_ae (g : G) : ∀ᵐ x ∂μ, smulRNCocycle μ g x < ⊤ := by
  have : SigmaFinite (Measure.map (g⁻¹ • ·) μ) := sigmaFinite_map_smul μ g⁻¹
  exact Measure.rnDeriv_lt_top _ _

/-- On a $\sigma$-finite space with a measurable `G`-action, `smulRNCocycle μ g x ≠ ⊤` a.e. -/
@[to_additive /-- On a $\sigma$-finite space with a measurable additive `G`-action,
`vaddRNCocycle μ g x ≠ ⊤` a.e. -/]
theorem smulRNCocycle_ne_top_ae (g : G) : ∀ᵐ x ∂μ, smulRNCocycle μ g x ≠ ⊤ :=
  (smulRNCocycle_lt_top_ae μ g).mono fun _ hx ↦ hx.ne

/-- Coercing `smulNNRNCocycle μ g` to `ℝ≥0∞` recovers `smulRNCocycle μ g` a.e. -/
@[to_additive /-- Coercing `vaddNNRNCocycle μ g` to `ℝ≥0∞` recovers `vaddRNCocycle μ g` a.e. -/]
theorem coe_smulNNRNCocycle_ae_eq (g : G) :
    (fun x ↦ (smulNNRNCocycle μ g x : ℝ≥0∞)) =ᵐ[μ] smulRNCocycle μ g :=
  coe_toNNReal_ae_eq (smulRNCocycle_lt_top_ae μ g)

end MeasurableActionSigmaFinite

end SigmaFiniteOnly

section QuasiInvariantCocycle

variable {G X : Type*} [Group G] [MulAction G X] [MeasurableSpace X] [MeasurableConstSMul G X]
  (μ : Measure X) [SigmaFinite μ] [IsSMulQuasiInvariant G X μ]

/-- On a $\sigma$-finite `G`-quasi-invariant space, `μ.withDensity (smulRNCocycle μ g)` equals
`Measure.map (g⁻¹ • ·) μ`. -/
@[to_additive /-- On a $\sigma$-finite `G`-quasi-invariant space,
`μ.withDensity (vaddRNCocycle μ g) = Measure.map (-g +ᵥ ·) μ`. -/]
theorem withDensity_smulRNCocycle (g : G) :
    μ.withDensity (smulRNCocycle μ g) = Measure.map (g⁻¹ • ·) μ := by
  have : SigmaFinite (Measure.map (g⁻¹ • ·) μ) := (MeasurableEquiv.smul g⁻¹).sigmaFinite_map
  exact Measure.withDensity_rnDeriv_eq _ _
    (IsSMulQuasiInvariant.map_smul_absolutelyContinuous μ g⁻¹)

/-- On a $\sigma$-finite `G`-quasi-invariant space, `Measure.map (g • ·) μ` equals
`μ.withDensity (smulRNCocycle μ g⁻¹)`. -/
@[to_additive /-- On a $\sigma$-finite `G`-quasi-invariant space,
`Measure.map (g +ᵥ ·) μ = μ.withDensity (vaddRNCocycle μ (-g))`. -/]
theorem map_smul_eq_withDensity_smulRNCocycle (g : G) :
    Measure.map (g • ·) μ = μ.withDensity (smulRNCocycle μ g⁻¹) := by
  simpa using (withDensity_smulRNCocycle μ g⁻¹).symm

/-- Change of variables for lower Lebesgue integrals of `AEMeasurable` functions along `(g • ·)`. -/
@[to_additive lintegral_comp_vadd₀ /-- Change of variables for lower Lebesgue integrals of
`AEMeasurable` functions along `(g +ᵥ ·)`. -/]
theorem lintegral_comp_smul₀ {f : X → ℝ≥0∞} (hf : AEMeasurable f μ) (g : G) :
    ∫⁻ x, f (g • x) ∂μ = ∫⁻ x, smulRNCocycle μ g⁻¹ x * f x ∂μ := by
  have hmap := lintegral_map' (hf.mono_ac (IsSMulQuasiInvariant.map_smul_absolutelyContinuous μ g))
    (measurable_const_smul g).aemeasurable
  rw [← hmap, map_smul_eq_withDensity_smulRNCocycle μ g,
    lintegral_withDensity_eq_lintegral_mul₀ (measurable_smulRNCocycle μ g⁻¹).aemeasurable hf]
  simp only [Pi.mul_apply]

/-- Change of variables for lower Lebesgue integrals of measurable functions along `(g • ·)` on a
$\sigma$-finite `G`-quasi-invariant measure space. -/
@[to_additive /-- Change of variables for lower Lebesgue integrals of measurable functions along
`(g +ᵥ ·)` on a $\sigma$-finite `G`-quasi-invariant measure space. -/]
theorem lintegral_comp_smul {f : X → ℝ≥0∞} (hf : Measurable f) (g : G) :
    ∫⁻ x, f (g • x) ∂μ = ∫⁻ x, smulRNCocycle μ g⁻¹ x * f x ∂μ :=
  lintegral_comp_smul₀ μ hf.aemeasurable g

/-- Change of variables for lower Lebesgue integrals of `AEMeasurable` functions along
`(g⁻¹ • ·)`. -/
@[to_additive lintegral_comp_neg_vadd₀ /-- Change of variables for lower Lebesgue integrals of
`AEMeasurable` functions along `(-g +ᵥ ·)`. -/]
theorem lintegral_comp_inv_smul₀ {f : X → ℝ≥0∞} (hf : AEMeasurable f μ) (g : G) :
    ∫⁻ x, f (g⁻¹ • x) ∂μ = ∫⁻ x, smulRNCocycle μ g x * f x ∂μ := by
  simpa using lintegral_comp_smul₀ μ hf g⁻¹

/-- Change of variables for lower Lebesgue integrals of measurable functions along `(g⁻¹ • ·)` on a
$\sigma$-finite `G`-quasi-invariant measure space. -/
@[to_additive /-- Change of variables for lower Lebesgue integrals of measurable functions along
`(-g +ᵥ ·)` on a $\sigma$-finite `G`-quasi-invariant measure space. -/]
theorem lintegral_comp_inv_smul {f : X → ℝ≥0∞} (hf : Measurable f) (g : G) :
    ∫⁻ x, f (g⁻¹ • x) ∂μ = ∫⁻ x, smulRNCocycle μ g x * f x ∂μ :=
  lintegral_comp_inv_smul₀ μ hf.aemeasurable g

/-- Change of variables for Bochner integrals along `(g • ·)` into any real normed space `V`
against `μ.withDensity (smulRNCocycle μ g⁻¹)`. -/
@[to_additive /-- Change of variables for Bochner integrals along `(g +ᵥ ·)` into any real normed
space `V` against `μ.withDensity (vaddRNCocycle μ (-g))`. -/]
theorem integral_comp_smul_eq_withDensity {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (f : X → V) (g : G) :
    ∫ x, f (g • x) ∂μ = ∫ x, f x ∂(μ.withDensity (smulRNCocycle μ g⁻¹)) := by
  have hmap : ∫ x, f (g • x) ∂μ = ∫ x, f x ∂(Measure.map (g • ·) μ) :=
    (integral_map_equiv (MeasurableEquiv.smul g) f).symm
  rw [hmap, map_smul_eq_withDensity_smulRNCocycle μ g]

/-- Change of variables for Bochner integrals along `(g • ·)` into any real normed space `V` via
the finite `ℝ≥0`-valued cocycle `smulNNRNCocycle μ g⁻¹`. -/
@[to_additive integral_comp_vadd_eq_nnreal_smul /-- Change of variables for Bochner integrals along
`(g +ᵥ ·)` into any real normed space `V` via `vaddNNRNCocycle μ (-g)`. -/]
theorem integral_comp_smul_eq_nnreal_smul {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (f : X → V) (g : G) :
    ∫ x, f (g • x) ∂μ = ∫ x, (smulNNRNCocycle μ g⁻¹ x : ℝ) • f x ∂μ := by
  rw [integral_comp_smul_eq_withDensity μ f g,
    integral_withDensity_eq_integral_toReal_smul (measurable_smulRNCocycle μ g⁻¹)
      (smulRNCocycle_lt_top_ae μ g⁻¹) f]
  rfl

/-- **Mackey--Zimmer multiplicative $1$-cocycle law**:
`smulRNCocycle μ (g * h) =ᵐ[μ] fun x ↦ smulRNCocycle μ g (h • x) * smulRNCocycle μ h x`. -/
@[to_additive /-- **Mackey--Zimmer additive $1$-cocycle law**:
`vaddRNCocycle μ (g + h) =ᵐ[μ] fun x ↦ vaddRNCocycle μ g (h +ᵥ x) * vaddRNCocycle μ h x`. -/]
theorem smulRNCocycle_mul (g h : G) :
    smulRNCocycle μ (g * h) =ᵐ[μ] fun x ↦ smulRNCocycle μ g (h • x) * smulRNCocycle μ h x := by
  refine ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite (measurable_smulRNCocycle μ (g * h))
    (((measurable_smulRNCocycle μ g).comp (measurable_const_smul h)).mul
      (measurable_smulRNCocycle μ h)) fun s hs _ ↦ ?_
  rw [← withDensity_apply _ hs, withDensity_smulRNCocycle μ (g * h),
    Measure.map_apply (measurable_const_smul (g * h)⁻¹) hs,
    ← lintegral_indicator_one (hs.preimage (measurable_const_smul (g * h)⁻¹))]
  have hpre : ((g * h)⁻¹ • ·) ⁻¹' s = (g⁻¹ • ·) ⁻¹' ((h⁻¹ • ·) ⁻¹' s) := by
    ext z
    simp [mul_inv_rev, mul_smul]
  rw [hpre]
  let φ : X → ℝ≥0∞ := ((h⁻¹ • ·) ⁻¹' s).indicator 1
  have hφ : Measurable φ := measurable_const.indicator (hs.preimage (measurable_const_smul h⁻¹))
  change ∫⁻ z, φ (g⁻¹ • z) ∂μ = _
  rw [lintegral_comp_inv_smul μ hφ g]
  let ψ : X → ℝ≥0∞ := fun x ↦ s.indicator 1 x * smulRNCocycle μ g (h • x)
  have hψ : Measurable ψ := (measurable_const.indicator hs).mul
    ((measurable_smulRNCocycle μ g).comp (measurable_const_smul h))
  have heq : (fun y ↦ smulRNCocycle μ g y * φ y) = fun y ↦ ψ (h⁻¹ • y) := by
    ext y
    by_cases hy : h⁻¹ • y ∈ s <;> simp [φ, ψ, hy, smul_inv_smul]
  rw [heq, lintegral_comp_inv_smul μ hψ h, ← lintegral_indicator hs]
  congr 1 with x
  by_cases hx : x ∈ s <;> simp [ψ, hx, mul_comm]

/-- Inversion law: `(fun x ↦ smulRNCocycle μ g⁻¹ (g • x) * smulRNCocycle μ g x) =ᵐ[μ] 1`. -/
@[to_additive /-- Negation law:
`(fun x ↦ vaddRNCocycle μ (-g) (g +ᵥ x) * vaddRNCocycle μ g x) =ᵐ[μ] 1`. -/]
theorem smulRNCocycle_inv_mul_ae (g : G) :
    (fun x ↦ smulRNCocycle μ g⁻¹ (g • x) * smulRNCocycle μ g x) =ᵐ[μ] 1 := by
  refine (smulRNCocycle_mul μ g⁻¹ g).symm.trans ?_
  simpa [inv_mul_cancel] using smulRNCocycle_one (G := G) μ

/-- Strict positivity: `0 < smulRNCocycle μ g x` for `μ`-almost every `x : X`. -/
@[to_additive /-- Strict positivity: `0 < vaddRNCocycle μ g x` for `μ`-almost every `x : X`. -/]
theorem smulRNCocycle_pos_ae (g : G) : ∀ᵐ x ∂μ, 0 < smulRNCocycle μ g x := by
  filter_upwards [smulRNCocycle_inv_mul_ae μ g] with x hx
  refine pos_iff_ne_zero.mpr fun hzero ↦ ?_
  simp [hzero] at hx

/-- Almost-everywhere nonvanishing: `smulRNCocycle μ g x ≠ 0` for `μ`-almost every `x : X`. -/
@[to_additive /-- Almost-everywhere nonvanishing: `vaddRNCocycle μ g x ≠ 0` a.e. -/]
theorem smulRNCocycle_ne_zero_ae (g : G) : ∀ᵐ x ∂μ, smulRNCocycle μ g x ≠ 0 :=
  (smulRNCocycle_pos_ae μ g).mono fun _ hx ↦ hx.ne'

/-- Strict positivity and finiteness: `0 < smulRNCocycle μ g x ∧ smulRNCocycle μ g x < ⊤` a.e. -/
@[to_additive /-- Strict positivity and finiteness:
`0 < vaddRNCocycle μ g x ∧ vaddRNCocycle μ g x < ⊤` a.e. -/]
theorem smulRNCocycle_pos_and_lt_top_ae (g : G) :
    ∀ᵐ x ∂μ, 0 < smulRNCocycle μ g x ∧ smulRNCocycle μ g x < ⊤ :=
  (smulRNCocycle_pos_ae μ g).and (smulRNCocycle_lt_top_ae μ g)

end QuasiInvariantCocycle

end RNCocycleCalculus

/-! ### Cohomologous densities, Mackey's coboundary criterion, and modular specialization -/

section CoboundaryAndModular

section CohomologousAndCoboundary

variable {G X : Type*} [Group G] [MulAction G X] [MeasurableSpace X] [MeasurableConstSMul G X]
  (μ : Measure X) [SigmaFinite μ] [IsSMulQuasiInvariant G X μ]

/-- Pushing forward `μ.withDensity w` (for measurable `w`) along `(g⁻¹ • ·)` yields density
`fun x ↦ w (g • x) * smulRNCocycle μ g x` against `μ`. -/
@[to_additive /-- Pushing forward `μ.withDensity w` (for measurable `w`) along `(-g +ᵥ ·)` yields
density `fun x ↦ w (g +ᵥ x) * vaddRNCocycle μ g x` against `μ`. -/]
theorem map_inv_smul_withDensity {w : X → ℝ≥0∞} (hw : Measurable w) (g : G) :
    Measure.map (g⁻¹ • ·) (μ.withDensity w) =
      μ.withDensity (fun x ↦ w (g • x) * smulRNCocycle μ g x) := by
  ext s hs
  rw [Measure.map_apply (measurable_const_smul g⁻¹) hs,
    withDensity_apply _ (hs.preimage (measurable_const_smul g⁻¹)),
    withDensity_apply _ hs, ← lintegral_indicator (hs.preimage (measurable_const_smul g⁻¹)) w]
  let F : X → ℝ≥0∞ := s.indicator (fun y ↦ w (g • y))
  have hF : Measurable F := (hw.comp (measurable_const_smul g)).indicator hs
  have hind : ((g⁻¹ • ·) ⁻¹' s).indicator w = fun y ↦ F (g⁻¹ • y) := by
    ext y
    by_cases hy : g⁻¹ • y ∈ s <;> simp [F, hy, smul_inv_smul]
  rw [hind, lintegral_comp_inv_smul μ hF g, ← lintegral_indicator hs]
  congr 1 with x
  by_cases hx : x ∈ s <;> simp [F, hx, mul_comm]

/-- Cohomologous density transformation of the Radon--Nikodym action cocycle: for measurable `w`
with `w x ≠ 0` and `w x < ⊤` `μ`-almost everywhere, `ν := μ.withDensity w` satisfies
$w(x)\,\omega_\nu(g, x) = w(g \cdot x)\,\omega_\mu(g, x)$ `μ`-almost everywhere. -/
@[to_additive /-- Cohomologous density transformation of the additive Radon--Nikodym action
cocycle under an a.e.-positive a.e.-finite measurable weight `w`. -/]
theorem smulRNCocycle_withDensity {w : X → ℝ≥0∞} (hw : Measurable w)
    (hw0 : ∀ᵐ x ∂μ, w x ≠ 0) (hwt : ∀ᵐ x ∂μ, w x < ⊤) (g : G) :
    (fun x ↦ w x * smulRNCocycle (μ.withDensity w) g x) =ᵐ[μ]
      fun x ↦ w (g • x) * smulRNCocycle μ g x := by
  have hne_top : ∀ᵐ x ∂μ, w x ≠ ⊤ := hwt.mono fun _ hx ↦ hx.ne
  have : SigmaFinite (μ.withDensity w) := SigmaFinite.withDensity_of_ne_top hne_top
  have : IsSMulQuasiInvariant G X (μ.withDensity w) := IsSMulQuasiInvariant.withDensity hw hw0
  refine (withDensity_eq_iff_of_sigmaFinite (μ := μ)
    (hw.mul (measurable_smulRNCocycle (μ.withDensity w) g)).aemeasurable
    ((hw.comp (measurable_const_smul g)).mul (measurable_smulRNCocycle μ g)).aemeasurable).mp ?_
  calc
    μ.withDensity (w * smulRNCocycle (μ.withDensity w) g)
      = (μ.withDensity w).withDensity (smulRNCocycle (μ.withDensity w) g) :=
        withDensity_mul μ hw (measurable_smulRNCocycle (μ.withDensity w) g)
    _ = Measure.map (g⁻¹ • ·) (μ.withDensity w) := withDensity_smulRNCocycle (μ.withDensity w) g
    _ = μ.withDensity (fun x ↦ w (g • x) * smulRNCocycle μ g x) :=
        map_inv_smul_withDensity μ hw g

/-- **Mackey's coboundary invariance criterion**: for measurable `w : X → ℝ≥0∞` on a
$\sigma$-finite `G`-quasi-invariant space `(X, μ)`, `μ.withDensity w` is `G`-invariant if and only
if `(fun x ↦ w (g • x) * smulRNCocycle μ g x) =ᵐ[μ] w` for every `g : G`. -/
@[to_additive /-- **Mackey's coboundary invariance criterion** for measurable weights under an
additive group action. -/]
theorem smulInvariantMeasure_withDensity_iff {w : X → ℝ≥0∞} (hw : Measurable w) :
    SMulInvariantMeasure G X (μ.withDensity w) ↔
      ∀ g : G, (fun x ↦ w (g • x) * smulRNCocycle μ g x) =ᵐ[μ] w := by
  have hinv_iff : SMulInvariantMeasure G X (μ.withDensity w) ↔
      ∀ g : G, Measure.map (g⁻¹ • ·) (μ.withDensity w) = μ.withDensity w := by
    refine ⟨fun _ g ↦ MeasureTheory.map_smul g⁻¹ (μ.withDensity w), fun h ↦ ⟨fun c s hs ↦ ?_⟩⟩
    have hc := congrArg (fun ν : Measure X ↦ ν s) (h c⁻¹)
    simpa [Measure.map_apply (measurable_const_smul c) hs] using hc
  rw [hinv_iff]
  refine forall_congr' fun g ↦ ?_
  rw [map_inv_smul_withDensity μ hw g]
  exact withDensity_eq_iff_of_sigmaFinite (μ := μ)
    ((hw.comp (measurable_const_smul g)).mul (measurable_smulRNCocycle μ g)).aemeasurable
    hw.aemeasurable

/-- **Mackey's coboundary invariance criterion** for a.e.-finite measurable weights:
`μ.withDensity w` is $\sigma$-finite, and `G`-invariant iff
`(fun x ↦ w (g • x) * smulRNCocycle μ g x) =ᵐ[μ] w` for all `g : G`. -/
@[to_additive /-- **Mackey's coboundary invariance criterion** for a.e.-finite measurable weights
under an additive group action. -/]
theorem smulInvariantMeasure_withDensity_iff_of_lt_top {w : X → ℝ≥0∞} (hw : Measurable w)
    (hwt : ∀ᵐ x ∂μ, w x < ⊤) :
    SigmaFinite (μ.withDensity w) ∧
      (SMulInvariantMeasure G X (μ.withDensity w) ↔
        ∀ g : G, (fun x ↦ w (g • x) * smulRNCocycle μ g x) =ᵐ[μ] w) :=
  ⟨SigmaFinite.withDensity_of_ne_top (hwt.mono fun _ hx ↦ hx.ne),
    smulInvariantMeasure_withDensity_iff μ hw⟩

/-- A $\sigma$-finite `G`-quasi-invariant measure `μ` is `G`-invariant if and only if
`smulRNCocycle μ g =ᵐ[μ] 1` for every `g : G`. -/
@[to_additive /-- A $\sigma$-finite `G`-quasi-invariant measure `μ` is `G`-invariant if and only if
`vaddRNCocycle μ g =ᵐ[μ] 1` for every `g : G`. -/]
theorem smulInvariantMeasure_iff_smulRNCocycle_ae_eq_one :
    SMulInvariantMeasure G X μ ↔ ∀ g : G, smulRNCocycle μ g =ᵐ[μ] 1 := by
  have h := smulInvariantMeasure_withDensity_iff (G := G) μ (w := 1) measurable_const
  simpa [withDensity_one] using h

end CohomologousAndCoboundary

section ModularSpecialization

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
  [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure] [SigmaFinite μ] [μ.Regular]

/-- On a locally compact Borel topological group `G` equipped with a $\sigma$-finite regular left
Haar measure `μ`, the Radon--Nikodym action cocycle of the right-multiplication action
`MulOpposite.op g • x = x * g` of `Gᵐᵒᵖ` equals the constant `(Measure.modularCharacter g)⁻¹`
`μ`-almost everywhere. -/
theorem smulRNCocycle_op_eq_modularCharacter_inv (g : G) :
    smulRNCocycle μ (MulOpposite.op g) =ᵐ[μ]
      fun _ ↦ (((Measure.modularCharacter g)⁻¹ : ℝ≥0) : ℝ≥0∞) := by
  have hmap : Measure.map ((MulOpposite.op g)⁻¹ • ·) μ =
      μ.withDensity (fun _ ↦ (((Measure.modularCharacter g)⁻¹ : ℝ≥0) : ℝ≥0∞)) := by
    change Measure.map (· * g⁻¹) μ = _
    rw [Measure.map_right_mul_eq_modularCharacter_smul_of_regular μ g⁻¹, map_inv,
      ENNReal.smul_def, withDensity_const]
  rw [smulRNCocycle_def, hmap]
  exact Measure.rnDeriv_withDensity μ measurable_const

end ModularSpecialization

end CoboundaryAndModular

/-! ### Separation witnesses on `ℤ` -/

section IntWitnesses

/-- The strictly positive two-sided geometric weight $w(n) = 2^{-|n|}$ on `ℤ`. -/
noncomputable def intGeomWeight (n : ℤ) : ℝ≥0∞ :=
  (2 : ℝ≥0∞)⁻¹ ^ n.natAbs

/-- Definitional equation for `MeasureTheory.intGeomWeight`. -/
theorem intGeomWeight_def (n : ℤ) : intGeomWeight n = (2 : ℝ≥0∞)⁻¹ ^ n.natAbs :=
  rfl

/-- At `0 : ℤ`, `MeasureTheory.intGeomWeight` evaluates to `1`. -/
@[simp, grind =]
theorem intGeomWeight_zero : intGeomWeight 0 = 1 := by
  simp [intGeomWeight]

/-- At `1 : ℤ`, `MeasureTheory.intGeomWeight` evaluates to `2⁻¹`. -/
@[simp, grind =]
theorem intGeomWeight_one : intGeomWeight 1 = 2⁻¹ := by
  simp [intGeomWeight]

/-- `MeasureTheory.intGeomWeight` is an even function on `ℤ`. -/
@[simp]
theorem intGeomWeight_neg (n : ℤ) : intGeomWeight (-n) = intGeomWeight n := by
  simp [intGeomWeight]

/-- At every integer `n : ℤ`, the geometric weight `intGeomWeight n = 2 ^ (-|n|)` is strictly
positive. -/
theorem intGeomWeight_pos (n : ℤ) : 0 < intGeomWeight n :=
  ENNReal.pow_pos (by norm_num) _

/-- At every integer `n : ℤ`, `MeasureTheory.intGeomWeight n` is nonzero. -/
theorem intGeomWeight_ne_zero (n : ℤ) : intGeomWeight n ≠ 0 :=
  (intGeomWeight_pos n).ne'

/-- At every integer `n : ℤ`, the geometric weight `intGeomWeight n` is strictly less than `⊤`. -/
theorem intGeomWeight_lt_top (n : ℤ) : intGeomWeight n < ⊤ :=
  ENNReal.pow_lt_top (by norm_num)

/-- The weighted counting measure $\nu = \sum_{n \in \mathbb{Z}} 2^{-|n|} \delta_n$ on `ℤ`. -/
noncomputable def intGeomMeasure : Measure ℤ :=
  (Measure.count : Measure ℤ).withDensity intGeomWeight

/-- Definitional equation for `MeasureTheory.intGeomMeasure`. -/
theorem intGeomMeasure_def :
    intGeomMeasure = (Measure.count : Measure ℤ).withDensity intGeomWeight :=
  rfl

/-- Singleton evaluation of `MeasureTheory.intGeomMeasure` recovers
`MeasureTheory.intGeomWeight`. -/
@[simp, grind =]
theorem intGeomMeasure_singleton (n : ℤ) : intGeomMeasure {n} = intGeomWeight n := by
  rw [intGeomMeasure_def, withDensity_apply _ (measurableSet_singleton n),
    Measure.restrict_singleton, Measure.count_singleton, one_smul, lintegral_dirac]

private def boolProdNatEquivInt : Bool × ℕ ≃ ℤ where
  toFun p := if p.1 then Int.ofNat p.2 else Int.negSucc p.2
  invFun n := match n with
    | Int.ofNat k => (true, k)
    | Int.negSucc k => (false, k)
  left_inv := fun ⟨b, _⟩ ↦ by cases b <;> rfl
  right_inv := fun n ↦ by rcases n with _ | _ <;> rfl

/-- Total mass evaluation of `intGeomMeasure`: $\nu(\mathbb{Z}) = 1 + 2 \sum_{k=1}^\infty 2^{-k}
= 3$. -/
@[simp]
theorem intGeomMeasure_univ : intGeomMeasure univ = 3 := by
  rw [intGeomMeasure_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    lintegral_count, ← boolProdNatEquivInt.tsum_eq intGeomWeight, tsum_prod',
    tsum_fintype (L := .unconditional _)]
  simp only [Fintype.univ_bool, Finset.mem_singleton, Bool.true_eq_false, not_false_eq_true,
    Finset.sum_insert, Finset.sum_singleton]
  have htrue : (∑' k : ℕ, intGeomWeight (boolProdNatEquivInt (true, k))) = 2 := by
    change (∑' k : ℕ, (2 : ℝ≥0∞)⁻¹ ^ k) = 2
    rw [ENNReal.tsum_geometric, show (1 : ℝ≥0∞) - 2⁻¹ = 2⁻¹ by norm_num, inv_inv]
  have hfalse : (∑' k : ℕ, intGeomWeight (boolProdNatEquivInt (false, k))) = 1 := by
    have hterm : ∀ k : ℕ,
        intGeomWeight (boolProdNatEquivInt (false, k)) = (2 : ℝ≥0∞)⁻¹ * (2 : ℝ≥0∞)⁻¹ ^ k := by
      intro k
      simp [boolProdNatEquivInt, intGeomWeight, pow_succ']
    simp_rw [hterm, ENNReal.tsum_mul_left, ENNReal.tsum_geometric,
      show (1 : ℝ≥0∞) - 2⁻¹ = 2⁻¹ by norm_num, inv_inv]
    exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)
  rw [htrue, hfalse]
  norm_num

/-- The geometric weighted counting measure `intGeomMeasure` on `ℤ` is a finite measure. -/
instance isFiniteMeasure_intGeomMeasure : IsFiniteMeasure intGeomMeasure :=
  ⟨by rw [intGeomMeasure_univ]; norm_num⟩

/-- The geometric weighted counting measure `intGeomMeasure` on `ℤ` is quasi-invariant under the
additive translation action of `ℤ` on itself. -/
instance isVAddQuasiInvariant_intGeomMeasure : IsVAddQuasiInvariant ℤ ℤ intGeomMeasure :=
  IsVAddQuasiInvariant.withDensity (measurable_of_countable intGeomWeight)
    (ae_of_all _ intGeomWeight_ne_zero)

/-- The geometric weighted counting measure `intGeomMeasure` on `ℤ` is **not** invariant under the
additive translation action of `ℤ` on itself. -/
theorem not_vaddInvariantMeasure_intGeomMeasure : ¬ VAddInvariantMeasure ℤ ℤ intGeomMeasure := by
  intro hinv
  have hpre := VAddInvariantMeasure.measure_preimage_vadd (μ := intGeomMeasure) (1 : ℤ)
    (measurableSet_singleton (1 : ℤ))
  have hset : ((1 : ℤ) +ᵥ ·) ⁻¹' ({1} : Set ℤ) = {0} := by
    ext x
    simp [vadd_eq_add]
  rw [hset, intGeomMeasure_singleton, intGeomMeasure_singleton, intGeomWeight_zero,
    intGeomWeight_one] at hpre
  have h2 := congrArg (fun x : ℝ≥0∞ ↦ 2 * x) hpre
  rw [mul_one, ENNReal.mul_inv_cancel (by norm_num) (by norm_num)] at h2
  norm_num at h2

/-- Separation witness on the nontrivial carrier `ℤ`: there exists a finite `ℤ`-quasi-invariant
measure on `ℤ` that is not `ℤ`-invariant. -/
theorem exists_isVAddQuasiInvariant_and_not_vaddInvariantMeasure :
    ∃ μ : Measure ℤ,
      IsFiniteMeasure μ ∧ IsVAddQuasiInvariant ℤ ℤ μ ∧ ¬ VAddInvariantMeasure ℤ ℤ μ :=
  ⟨intGeomMeasure, inferInstance, inferInstance, not_vaddInvariantMeasure_intGeomMeasure⟩

/-- The Dirac point mass `Measure.dirac (0 : ℤ)` at `0 ∈ ℤ` is a probability measure. -/
theorem isProbabilityMeasure_dirac_zero_int : IsProbabilityMeasure (Measure.dirac (0 : ℤ)) :=
  inferInstance

/-- The Dirac point mass `Measure.dirac (0 : ℤ)` at `0 ∈ ℤ` is **not** quasi-invariant under the
additive translation action of `ℤ` on itself. -/
theorem not_isVAddQuasiInvariant_dirac_zero_int :
    ¬ IsVAddQuasiInvariant ℤ ℤ (Measure.dirac (0 : ℤ)) := by
  intro hq
  have hnull : (Measure.dirac (0 : ℤ)) ({1} : Set ℤ) = 0 := by simp
  have hpre := IsVAddQuasiInvariant.measure_preimage_vadd_of_null (μ := Measure.dirac (0 : ℤ))
    (1 : ℤ) (measurableSet_singleton (1 : ℤ)) hnull
  have hset : ((1 : ℤ) +ᵥ ·) ⁻¹' ({1} : Set ℤ) = {0} := by
    ext x
    simp [vadd_eq_add]
  rw [hset] at hpre
  simp at hpre

/-- Negative separation witness on the nontrivial carrier `ℤ`: there exists a probability measure
on `ℤ` that is not `ℤ`-quasi-invariant. -/
theorem exists_isProbabilityMeasure_and_not_isVAddQuasiInvariant :
    ∃ μ : Measure ℤ, IsProbabilityMeasure μ ∧ ¬ IsVAddQuasiInvariant ℤ ℤ μ :=
  ⟨Measure.dirac (0 : ℤ), inferInstance, not_isVAddQuasiInvariant_dirac_zero_int⟩

/-- The Dirac point mass `Measure.dirac (1 : Multiplicative ℤ)` at `1 ∈ Multiplicative ℤ` is
**not** quasi-invariant under the multiplicative translation action of `Multiplicative ℤ` on
itself. -/
theorem not_isSMulQuasiInvariant_dirac_one_multiplicative_int :
    ¬ IsSMulQuasiInvariant (Multiplicative ℤ) (Multiplicative ℤ)
      (Measure.dirac (1 : Multiplicative ℤ)) := by
  intro hq
  have h10 : Multiplicative.ofAdd (1 : ℤ) ≠ (1 : Multiplicative ℤ) := by simp
  have hm : MeasurableSet ({Multiplicative.ofAdd (1 : ℤ)} : Set (Multiplicative ℤ)) :=
    measurableSet_singleton (1 : ℤ)
  have hnull : (Measure.dirac (1 : Multiplicative ℤ)) {Multiplicative.ofAdd (1 : ℤ)} = 0 := by
    rw [Measure.dirac_apply' _ hm]
    simp [h10.symm]
  have hpre := IsSMulQuasiInvariant.measure_preimage_smul_of_null
    (μ := Measure.dirac (1 : Multiplicative ℤ)) (Multiplicative.ofAdd (1 : ℤ)) hm hnull
  have hset : ((Multiplicative.ofAdd (1 : ℤ)) • ·) ⁻¹'
      ({Multiplicative.ofAdd (1 : ℤ)} : Set (Multiplicative ℤ)) = {1} := by
    ext x
    simp [smul_eq_mul]
  have hm1 : MeasurableSet ({1} : Set (Multiplicative ℤ)) := measurableSet_singleton (0 : ℤ)
  rw [hset, Measure.dirac_apply' _ hm1] at hpre
  simp at hpre

/-- Negative separation witness on the nontrivial multiplicative carrier `Multiplicative ℤ`: there
exists a probability measure on `Multiplicative ℤ` that is not
`Multiplicative ℤ`-quasi-invariant. -/
theorem exists_isProbabilityMeasure_and_not_isSMulQuasiInvariant :
    ∃ μ : Measure (Multiplicative ℤ),
      IsProbabilityMeasure μ ∧ ¬ IsSMulQuasiInvariant (Multiplicative ℤ) (Multiplicative ℤ) μ :=
  ⟨Measure.dirac (1 : Multiplicative ℤ), inferInstance,
    not_isSMulQuasiInvariant_dirac_one_multiplicative_int⟩

end IntWitnesses

end MeasureTheory
