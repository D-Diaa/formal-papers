/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import Mathlib.MeasureTheory.Measure.WithDensity
public import PaperLib.NumberTheory.AdelicTheta.AdelicHarmonic
public import PaperLib.NumberTheory.AdelicTheta.OneParamSubgroup
public import TauCeti.MeasureTheory.Measure.Haar.MultHaar
public import TauCeti.NumberTheory.NumberField.Global.Ideles.LocallyCompact
public import TauCeti.NumberTheory.NumberField.Global.Ideles.Norm.Splitting

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Topology.Algebra.IsOpenUnits
import Mathlib.Topology.Maps.Proper.Basic
import TauCeti.NumberTheory.NumberField.Global.Ideles.Norm.Compact

/-!
# Modulated Locally Compact Abelian Groups and Hardy–Sobolev Weighted `L²` Spaces

This module formalizes **modulated locally compact abelian (LCA) groups**, i.e., second-countable
locally compact Hausdorff abelian groups `G` equipped with a continuous multiplicative norm
homomorphism `norm : G →ₜ* ℝ≥0ˣ` having compact kernel `ker norm` and a continuous homomorphic
section `sectionHom : ℝ≥0ˣ →ₜ* G`. Every modulated LCA group splits topologically as
`G ≃ₜ* ker norm × ℝ≥0ˣ` and admits a product decomposition of its Haar measure.

Using the norm modulus, we define the **Hardy–Sobolev weighted `L²` spaces** `W_{[-α,α]}^{s,2}(G)`
with respect to both the sharp weight
`max (‖g‖^{-2α}, ‖g‖^{2α}) * (1 + (log ‖g‖)^2)^{s/2}` and the smooth weight
`(‖g‖^{-2α} + ‖g‖^{2α}) * (1 + (log ‖g‖)^2)^{s/2}`, establish their continuous linear equivalence
and monotonicity embeddings, instantiate the framework on `IdeleClassGroup (𝓞 K) K` (and on
`ℝ≥0ˣ`), and prove that exponentially decaying functions belong to `W_{[-α,α]}^{s,2}(G)`.

## Main definitions

* `NumberField.AdelicTheta.Global.ModulatedLCAGroup`: a modulated LCA group structure on `G`.
* `NumberField.AdelicTheta.Global.ModulatedLCAGroup.kerProdEquiv`: topological group splitting
  `G ≃ₜ* M.normOneSubgroup × ℝ≥0ˣ`.
* `NumberField.AdelicTheta.Global.ideleClassModulated` and
  `NumberField.AdelicTheta.Global.ideleClassModulatedAtPlace`: canonical modulated LCA structures
  on `IdeleClassGroup (𝓞 K) K`.
* `NumberField.AdelicTheta.Global.posRealModulated`: the tautological modulated LCA structure on
  `ℝ≥0ˣ`.
* `NumberField.AdelicTheta.Global.hardySobolevWeight`,
  `NumberField.AdelicTheta.Global.hardySobolevSmoothWeight`,
  `NumberField.AdelicTheta.Global.hardySobolevMeasure`,
  `NumberField.AdelicTheta.Global.hardySobolevSmoothMeasure`.
* `NumberField.AdelicTheta.Global.HardySobolevSpace`,
  `NumberField.AdelicTheta.Global.HardySobolevSmoothSpace`,
  `NumberField.AdelicTheta.Global.hardySobolevSmoothEquiv`,
  `NumberField.AdelicTheta.Global.hardySobolevEmbedding`.
* `NumberField.AdelicTheta.Global.posRealHaar`: the multiplicative Haar measure on `ℝ≥0ˣ`, whose
  pushforward to `ℝ` equals `TauCeti.multHaar`.

## Main results

* `NumberField.AdelicTheta.Global.ModulatedLCAGroup.isOpenQuotientMap_norm`,
  `NumberField.AdelicTheta.Global.ModulatedLCAGroup.isProperMap_norm`: topological properties of
  `norm`.
* `NumberField.AdelicTheta.Global.map_coe_posRealHaar`,
  `NumberField.AdelicTheta.Global.exists_haar_eq_smul_map_kerProdEquiv`: pushforward bridge to
  `TauCeti.multHaar` and product decomposition of Haar measure on a modulated LCA group.
* `NumberField.AdelicTheta.Global.memLp_hardySobolev_of_exp_decay` and
  `NumberField.AdelicTheta.Global.memLp_hardySobolev_of_forall_exp_decay`: exponential-decay
  membership criterion for `W_{[-α,α]}^{s,2}(G)`.
-/

public section
noncomputable section

open Filter IsDedekindDomain MeasureTheory Measure NumberField NumberField.InfinitePlace Set
  TauCeti.GlobalNumberFields Topology
open scoped ENNReal NNReal NumberField.AdelicTheta.Global

namespace NumberField.AdelicTheta.Global

/-! ### 1. Modulated Locally Compact Abelian Groups -/

/-- A **modulated locally compact abelian group** structure on a second-countable locally compact
Hausdorff abelian group `G`: a continuous multiplicative norm homomorphism `norm : G →ₜ* ℝ≥0ˣ`
with compact kernel and a continuous homomorphic right inverse `sectionHom : ℝ≥0ˣ →ₜ* G`. -/
@[ext]
structure ModulatedLCAGroup (G : Type*) [CommGroup G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G]
    [SecondCountableTopology G] where
  /-- Continuous multiplicative norm homomorphism `G →ₜ* ℝ≥0ˣ`. -/
  norm : G →ₜ* ℝ≥0ˣ
  /-- Continuous homomorphic section `τ : ℝ≥0ˣ →ₜ* G`. -/
  sectionHom : ℝ≥0ˣ →ₜ* G
  /-- The section is right inverse to the norm: `norm (sectionHom t) = t`. -/
  norm_sectionHom : ∀ t : ℝ≥0ˣ, norm (sectionHom t) = t
  /-- The norm-one kernel `ker norm` is compact. -/
  isCompact_ker : IsCompact (norm.toMonoidHom.ker : Set G)

namespace ModulatedLCAGroup

section Basic

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
  (M : ModulatedLCAGroup G)

/-- The compact norm-one kernel subgroup `ker M.norm ≤ G`. -/
abbrev normOneSubgroup : Subgroup G := M.norm.toMonoidHom.ker

/-- The real-valued norm `g ↦ (M.norm g : ℝ)` on `G`. -/
def normReal (g : G) : ℝ := ((M.norm g : ℝ≥0) : ℝ)

/-- The real-valued norm `M.normReal g` is strictly positive for every `g : G`. -/
theorem normReal_pos (g : G) : 0 < M.normReal g :=
  NNReal.coe_pos.mpr (M.norm g).ne_zero.bot_lt

/-- The real-valued norm `M.normReal g` is nonzero for every `g : G`. -/
theorem normReal_ne_zero (g : G) : M.normReal g ≠ 0 :=
  (M.normReal_pos g).ne'

/-- The real-valued norm maps the identity element `1 : G` to `1`. -/
@[simp]
theorem normReal_one : M.normReal 1 = 1 := by
  simp [normReal]

/-- The real-valued norm is multiplicative on `G`. -/
theorem normReal_mul (g h : G) : M.normReal (g * h) = M.normReal g * M.normReal h := by
  simp [normReal]

/-- The real-valued norm commutes with group inversion on `G`. -/
theorem normReal_inv (g : G) : M.normReal g⁻¹ = (M.normReal g)⁻¹ := by
  simp [normReal]

/-- The real-valued norm `M.normReal : G → ℝ` is continuous. -/
@[continuity, fun_prop]
theorem continuous_normReal : Continuous M.normReal :=
  NNReal.continuous_coe.comp (Units.continuous_val.comp M.norm.continuous)

/-- The real-valued norm `M.normReal : G → ℝ` is Borel measurable. -/
@[fun_prop]
theorem measurable_normReal [MeasurableSpace G] [BorelSpace G] : Measurable M.normReal :=
  M.continuous_normReal.measurable

/-- The logarithmic norm `g ↦ log (M.norm g)` on `G`. -/
def logNorm (g : G) : ℝ := posRealLog (M.norm g)

/-- Definitional expansion of `M.logNorm` in terms of `posRealLog` and `M.norm`. -/
theorem logNorm_def (g : G) : M.logNorm g = posRealLog (M.norm g) := by
  rw [logNorm]

/-- `M.logNorm g` equals the real logarithm of `M.normReal g`. -/
theorem logNorm_eq_log_normReal (g : G) : M.logNorm g = Real.log (M.normReal g) := by
  have h1 : Real.exp (M.logNorm g) = M.normReal g := by
    rw [logNorm, normReal, ← coe_posRealExp, posRealExp_posRealLog]
  rw [← h1, Real.log_exp]

/-- The logarithmic norm vanishes at the identity element `1 : G`. -/
@[simp]
theorem logNorm_one : M.logNorm 1 = 0 := by
  rw [logNorm_eq_log_normReal, normReal_one, Real.log_one]

/-- The logarithmic norm converts multiplication in `G` to addition in `ℝ`. -/
theorem logNorm_mul (g h : G) : M.logNorm (g * h) = M.logNorm g + M.logNorm h := by
  rw [logNorm_eq_log_normReal, logNorm_eq_log_normReal, logNorm_eq_log_normReal, M.normReal_mul,
    Real.log_mul (M.normReal_ne_zero g) (M.normReal_ne_zero h)]

/-- The logarithmic norm converts inversion in `G` to negation in `ℝ`. -/
theorem logNorm_inv (g : G) : M.logNorm g⁻¹ = -M.logNorm g := by
  rw [logNorm_eq_log_normReal, logNorm_eq_log_normReal, M.normReal_inv, Real.log_inv]

/-- Evaluating `M.logNorm` along `M.sectionHom ∘ posRealExp` recovers the real parameter `u`. -/
@[simp]
theorem logNorm_sectionHom_posRealExp (u : ℝ) :
    M.logNorm (M.sectionHom (posRealExp u)) = u := by
  rw [logNorm, M.norm_sectionHom, posRealLog_posRealExp]

/-- The logarithmic norm `M.logNorm : G → ℝ` is continuous. -/
@[continuity, fun_prop]
theorem continuous_logNorm : Continuous M.logNorm :=
  continuous_posRealLog.comp M.norm.continuous

/-- The logarithmic norm `M.logNorm : G → ℝ` is Borel measurable. -/
@[fun_prop]
theorem measurable_logNorm [MeasurableSpace G] [BorelSpace G] : Measurable M.logNorm :=
  M.continuous_logNorm.measurable

/-- The norm homomorphism `M.norm : G → ℝ≥0ˣ` of a modulated LCA group is surjective. -/
theorem norm_surjective : Function.Surjective M.norm :=
  fun t ↦ ⟨M.sectionHom t, M.norm_sectionHom t⟩

/-- The norm homomorphism `M.norm : G → ℝ≥0ˣ` is an open quotient map. -/
theorem isOpenQuotientMap_norm : IsOpenQuotientMap M.norm :=
  MonoidHom.isOpenQuotientMap_of_isQuotientMap (φ := M.norm.toMonoidHom) <|
    IsQuotientMap.of_inverse M.sectionHom.continuous M.norm.continuous M.norm_sectionHom

/-- The norm-one kernel subgroup `M.normOneSubgroup` is a compact space. -/
scoped instance instCompactSpaceNormOneSubgroup : CompactSpace M.normOneSubgroup :=
  isCompact_iff_compactSpace.mp M.isCompact_ker

/-- The canonical topological group splitting `G ≃ₜ* M.normOneSubgroup × ℝ≥0ˣ` determined by
the norm homomorphism `M.norm` and its continuous section `M.sectionHom`. -/
def kerProdEquiv : G ≃ₜ* M.normOneSubgroup × ℝ≥0ˣ :=
  ContinuousMulEquiv.kerProdOfRightInverse M.norm M.sectionHom M.norm_sectionHom
    (fun _ ↦ MonoidHom.mem_ker)

/-- First component of `M.kerProdEquiv g` coerced back to `G`. -/
@[simp]
theorem coe_kerProdEquiv_fst (g : G) :
    ((M.kerProdEquiv g).1 : G) = g * (M.sectionHom (M.norm g))⁻¹ :=
  ContinuousMulEquiv.coe_kerProdOfRightInverse_apply_fst _ _ _ _ g

/-- Second component of `M.kerProdEquiv g` equals `M.norm g`. -/
@[simp]
theorem kerProdEquiv_snd (g : G) : (M.kerProdEquiv g).2 = M.norm g :=
  ContinuousMulEquiv.kerProdOfRightInverse_apply_snd _ _ _ _ g

/-- Inverse of `M.kerProdEquiv` multiplies the norm-one element by `M.sectionHom` of the radial
component. -/
@[simp]
theorem kerProdEquiv_symm_apply (p : M.normOneSubgroup × ℝ≥0ˣ) :
    M.kerProdEquiv.symm p = (p.1 : G) * M.sectionHom p.2 :=
  ContinuousMulEquiv.kerProdOfRightInverse_symm_apply _ _ _ _ p

/-- Applying `M.norm` after `M.kerProdEquiv.symm` projects onto the `ℝ≥0ˣ` factor. -/
theorem norm_kerProdEquiv_symm (p : M.normOneSubgroup × ℝ≥0ˣ) :
    M.norm (M.kerProdEquiv.symm p) = p.2 := by
  have hp1 : M.norm p.1 = 1 := p.1.2
  rw [kerProdEquiv_symm_apply, map_mul, hp1, one_mul, M.norm_sectionHom]

/-- Applying `M.logNorm` after `M.kerProdEquiv.symm` computes `posRealLog` of the `ℝ≥0ˣ` factor. -/
theorem logNorm_kerProdEquiv_symm (p : M.normOneSubgroup × ℝ≥0ˣ) :
    M.logNorm (M.kerProdEquiv.symm p) = posRealLog p.2 := by
  rw [logNorm, M.norm_kerProdEquiv_symm]

/-- The norm homomorphism of a modulated LCA group is a proper map. -/
theorem isProperMap_norm : IsProperMap M.norm := by
  have hcomp : (M.norm : G → ℝ≥0ˣ) = Prod.snd ∘ M.kerProdEquiv :=
    funext fun g ↦ (M.kerProdEquiv_snd g).symm
  rw [hcomp]
  exact isProperMap_snd_of_compactSpace.comp M.kerProdEquiv.toHomeomorph.isProperMap

end Basic

end ModulatedLCAGroup

/-! ### 2. Canonical Instances of Modulated LCA Groups -/

section Instances

/-- The tautological topological isomorphism `(ℝ, +) ≃ₜ ℝ≥0ˣ` given by `posRealExp` and
`posRealLog`. -/
def posRealExpHomeomorph : ℝ ≃ₜ ℝ≥0ˣ where
  toFun := posRealExp
  invFun := posRealLog
  left_inv := posRealLog_posRealExp
  right_inv := posRealExp_posRealLog
  continuous_toFun := continuous_posRealExp
  continuous_invFun := continuous_posRealLog

/-- Applying `posRealExpHomeomorph` evaluates `posRealExp`. -/
@[simp]
theorem posRealExpHomeomorph_apply (u : ℝ) : posRealExpHomeomorph u = posRealExp u := by
  rfl

/-- Applying `posRealExpHomeomorph.symm` evaluates `posRealLog`. -/
@[simp]
theorem posRealExpHomeomorph_symm_apply (t : ℝ≥0ˣ) :
    posRealExpHomeomorph.symm t = posRealLog t := by
  rfl

/-- `ℝ≥0ˣ` is locally compact, being homeomorphic to `ℝ`. -/
scoped instance instLocallyCompactSpacePosReal : LocallyCompactSpace ℝ≥0ˣ :=
  posRealExpHomeomorph.symm.isClosedEmbedding.locallyCompactSpace

/-- `ℝ≥0ˣ` is second countable, being homeomorphic to `ℝ`. -/
scoped instance instSecondCountableTopologyPosReal : SecondCountableTopology ℝ≥0ˣ :=
  posRealExpHomeomorph.symm.isEmbedding.secondCountableTopology

/-- The Borel space instance on `ℝ≥0ˣ` (compatible with `Units.instMeasurableSpace`). -/
scoped instance instBorelSpacePosReal : BorelSpace ℝ≥0ˣ :=
  ⟨by
    have h1 : (Units.instMeasurableSpace : MeasurableSpace ℝ≥0ˣ) =
        MeasurableSpace.comap (Units.val : ℝ≥0ˣ → ℝ≥0) inferInstance := rfl
    rw [h1, BorelSpace.measurable_eq (α := ℝ≥0), ← borel_comap,
      ← (Units.isEmbedding_val₀ (G₀ := ℝ≥0)).eq_induced]⟩

/-- The tautological modulated LCA group structure on `ℝ≥0ˣ` with `norm = id` and
`sectionHom = id`. -/
def posRealModulated : ModulatedLCAGroup ℝ≥0ˣ where
  norm := ContinuousMonoidHom.id ℝ≥0ˣ
  sectionHom := ContinuousMonoidHom.id ℝ≥0ˣ
  norm_sectionHom _ := rfl
  isCompact_ker := by
    have hker : ((ContinuousMonoidHom.id ℝ≥0ˣ).toMonoidHom.ker : Set ℝ≥0ˣ) = {1} := by
      ext t; simp
    rw [hker]
    exact isCompact_singleton

/-- The norm homomorphism of `posRealModulated` is the identity on `ℝ≥0ˣ`. -/
@[simp]
theorem posRealModulated_norm (t : ℝ≥0ˣ) : posRealModulated.norm t = t := by
  rfl

/-- The continuous section of `posRealModulated` is the identity on `ℝ≥0ˣ`. -/
@[simp]
theorem posRealModulated_sectionHom (t : ℝ≥0ˣ) : posRealModulated.sectionHom t = t := by
  rfl

variable (K : Type*) [Field K] [NumberField K]

private lemma ideleClassNorm_ker_eq :
    (ContinuousMonoidHom.mk (ideleClassNorm (K := K))
      continuous_ideleClassNorm).toMonoidHom.ker = IdeleClassGroup.normOne K := by
  ext c
  simp [IdeleClassGroup.mem_normOne_iff]

/-- The canonical modulated LCA group structure on `IdeleClassGroup (𝓞 K) K`, using the idele
class norm `ideleClassNorm` and the canonical radial section `radialIdeleClassSection K`. -/
def ideleClassModulated : ModulatedLCAGroup (IdeleClassGroup (𝓞 K) K) where
  norm := ContinuousMonoidHom.mk ideleClassNorm continuous_ideleClassNorm
  sectionHom := radialIdeleClassSection K
  norm_sectionHom := ideleClassNorm_radialIdeleClassSection K
  isCompact_ker := by
    rw [ideleClassNorm_ker_eq K]
    exact IdeleClassGroup.isCompact_normOne K

/-- The modulated LCA group structure on `IdeleClassGroup (𝓞 K) K` using the section
`ideleClassNormSection K w` concentrated at a chosen infinite place `w`. -/
def ideleClassModulatedAtPlace (w : InfinitePlace K) :
    ModulatedLCAGroup (IdeleClassGroup (𝓞 K) K) where
  norm := ContinuousMonoidHom.mk ideleClassNorm continuous_ideleClassNorm
  sectionHom := ideleClassNormSection K w
  norm_sectionHom := ideleClassNorm_ideleClassNormSection w
  isCompact_ker := by
    rw [ideleClassNorm_ker_eq K]
    exact IdeleClassGroup.isCompact_normOne K

/-- The norm of `ideleClassModulated K` agrees with `ideleClassNorm`. -/
@[simp]
theorem ideleClassModulated_norm (c : IdeleClassGroup (𝓞 K) K) :
    (ideleClassModulated K).norm c = ideleClassNorm c := by
  rfl

/-- The section of `ideleClassModulated K` agrees with `radialIdeleClassSection K`. -/
@[simp]
theorem ideleClassModulated_sectionHom (t : ℝ≥0ˣ) :
    (ideleClassModulated K).sectionHom t = radialIdeleClassSection K t := by
  rfl

/-- The norm-one subgroup of `ideleClassModulated K` is `IdeleClassGroup.normOne K`. -/
theorem ideleClassModulated_normOneSubgroup :
    (ideleClassModulated K).normOneSubgroup = IdeleClassGroup.normOne K :=
  ideleClassNorm_ker_eq K

/-- The norm of `ideleClassModulatedAtPlace K w` agrees with `ideleClassNorm`. -/
@[simp]
theorem ideleClassModulatedAtPlace_norm (w : InfinitePlace K) (c : IdeleClassGroup (𝓞 K) K) :
    (ideleClassModulatedAtPlace K w).norm c = ideleClassNorm c := by
  rfl

/-- The section of `ideleClassModulatedAtPlace K w` agrees with `ideleClassNormSection K w`. -/
@[simp]
theorem ideleClassModulatedAtPlace_sectionHom (w : InfinitePlace K) (t : ℝ≥0ˣ) :
    (ideleClassModulatedAtPlace K w).sectionHom t = ideleClassNormSection K w t := by
  rfl

/-- The norm-one subgroup of `ideleClassModulatedAtPlace K w` is `IdeleClassGroup.normOne K`. -/
theorem ideleClassModulatedAtPlace_normOneSubgroup (w : InfinitePlace K) :
    (ideleClassModulatedAtPlace K w).normOneSubgroup = IdeleClassGroup.normOne K :=
  ideleClassNorm_ker_eq K

end Instances

/-! ### 3. Hardy–Sobolev Weights and Weighted `L²` Spaces -/

section HardySobolev

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]

/-- The sharp Hardy–Sobolev weight
`max (‖g‖^{-2α}, ‖g‖^{2α}) * (1 + (log ‖g‖)^2)^{s/2}` on a modulated LCA group. -/
def hardySobolevWeight (M : ModulatedLCAGroup G) (α s : ℝ) (g : G) : ℝ :=
  max (M.normReal g ^ (-2 * α)) (M.normReal g ^ (2 * α)) *
    (1 + (Real.log (M.normReal g)) ^ 2) ^ (s / 2)

/-- Definitional expansion of `hardySobolevWeight`. -/
theorem hardySobolevWeight_def (M : ModulatedLCAGroup G) (α s : ℝ) (g : G) :
    hardySobolevWeight M α s g =
      max (M.normReal g ^ (-2 * α)) (M.normReal g ^ (2 * α)) *
        (1 + (Real.log (M.normReal g)) ^ 2) ^ (s / 2) := by
  rw [hardySobolevWeight]

/-- The smooth Hardy–Sobolev weight
`(‖g‖^{-2α} + ‖g‖^{2α}) * (1 + (log ‖g‖)^2)^{s/2}` on a modulated LCA group. -/
def hardySobolevSmoothWeight (M : ModulatedLCAGroup G) (α s : ℝ) (g : G) : ℝ :=
  (M.normReal g ^ (-2 * α) + M.normReal g ^ (2 * α)) *
    (1 + (Real.log (M.normReal g)) ^ 2) ^ (s / 2)

/-- Definitional expansion of `hardySobolevSmoothWeight`. -/
theorem hardySobolevSmoothWeight_def (M : ModulatedLCAGroup G) (α s : ℝ) (g : G) :
    hardySobolevSmoothWeight M α s g =
      (M.normReal g ^ (-2 * α) + M.normReal g ^ (2 * α)) *
        (1 + (Real.log (M.normReal g)) ^ 2) ^ (s / 2) := by
  rw [hardySobolevSmoothWeight]

/-- The sharp Hardy–Sobolev weight `hardySobolevWeight M α s g` is strictly positive everywhere. -/
theorem hardySobolevWeight_pos (M : ModulatedLCAGroup G) (α s : ℝ) (g : G) :
    0 < hardySobolevWeight M α s g := by
  rw [hardySobolevWeight_def]
  have h1 : 0 < M.normReal g ^ (-2 * α) := Real.rpow_pos_of_pos (M.normReal_pos g) _
  have h2 : 0 < (1 + (Real.log (M.normReal g)) ^ 2) ^ (s / 2) :=
    Real.rpow_pos_of_pos (by positivity) _
  exact mul_pos (lt_of_lt_of_le h1 (le_max_left _ _)) h2

/-- The smooth Hardy–Sobolev weight `hardySobolevSmoothWeight M α s g` is strictly positive
everywhere. -/
theorem hardySobolevSmoothWeight_pos (M : ModulatedLCAGroup G) (α s : ℝ) (g : G) :
    0 < hardySobolevSmoothWeight M α s g := by
  rw [hardySobolevSmoothWeight_def]
  have h1 : 0 < M.normReal g ^ (-2 * α) := Real.rpow_pos_of_pos (M.normReal_pos g) _
  have h2 : 0 < M.normReal g ^ (2 * α) := Real.rpow_pos_of_pos (M.normReal_pos g) _
  have h3 : 0 < (1 + (Real.log (M.normReal g)) ^ 2) ^ (s / 2) :=
    Real.rpow_pos_of_pos (by positivity) _
  exact mul_pos (add_pos h1 h2) h3

/-- For `α ≥ 0`, the sharp Hardy–Sobolev weight simplifies to
`exp (2 * α * |log ‖g‖|) * (1 + (log ‖g‖)^2)^{s/2}`. -/
theorem hardySobolevWeight_eq_exp_mul (M : ModulatedLCAGroup G) {α : ℝ} (hα : 0 ≤ α)
    (s : ℝ) (g : G) :
    hardySobolevWeight M α s g =
      Real.exp (2 * α * |M.logNorm g|) * (1 + (M.logNorm g) ^ 2) ^ (s / 2) := by
  rw [hardySobolevWeight_def]
  rw [M.logNorm_eq_log_normReal]
  congr 1
  have hpos : 0 < M.normReal g := M.normReal_pos g
  rw [Real.rpow_def_of_pos hpos, Real.rpow_def_of_pos hpos]
  rw [show Real.log (M.normReal g) * (-2 * α) = 2 * α * (-Real.log (M.normReal g)) by ring,
    show Real.log (M.normReal g) * (2 * α) = 2 * α * Real.log (M.normReal g) by ring]
  rcases le_total 0 (Real.log (M.normReal g)) with h | h
  · rw [abs_of_nonneg h, max_eq_right]
    exact Real.exp_le_exp.mpr (by nlinarith)
  · rw [abs_of_nonpos h, max_eq_left]
    exact Real.exp_le_exp.mpr (by nlinarith)

/-- The sharp Hardy–Sobolev weight `hardySobolevWeight M α s : G → ℝ` is continuous. -/
@[continuity, fun_prop]
theorem continuous_hardySobolevWeight (M : ModulatedLCAGroup G) (α s : ℝ) :
    Continuous (hardySobolevWeight M α s) := by
  have heq : hardySobolevWeight M α s = fun g : G ↦
      max (M.normReal g ^ (-2 * α)) (M.normReal g ^ (2 * α)) *
        (1 + (Real.log (M.normReal g)) ^ 2) ^ (s / 2) :=
    funext (hardySobolevWeight_def M α s)
  rw [heq]
  have h1 : Continuous fun g : G ↦ M.normReal g ^ (-2 * α) :=
    M.continuous_normReal.rpow continuous_const fun g ↦ Or.inl (M.normReal_ne_zero g)
  have h2 : Continuous fun g : G ↦ M.normReal g ^ (2 * α) :=
    M.continuous_normReal.rpow continuous_const fun g ↦ Or.inl (M.normReal_ne_zero g)
  have hlog : Continuous fun g : G ↦ Real.log (M.normReal g) := by
    simpa only [← M.logNorm_eq_log_normReal] using M.continuous_logNorm
  have h3 : Continuous fun g : G ↦ (1 + (Real.log (M.normReal g)) ^ 2) ^ (s / 2) :=
    (continuous_const.add (hlog.pow 2)).rpow continuous_const fun g ↦
      Or.inl (by positivity : (0 : ℝ) < 1 + (Real.log (M.normReal g)) ^ 2).ne'
  exact (h1.max h2).mul h3

/-- The smooth Hardy–Sobolev weight `hardySobolevSmoothWeight M α s : G → ℝ` is continuous. -/
@[continuity, fun_prop]
theorem continuous_hardySobolevSmoothWeight (M : ModulatedLCAGroup G) (α s : ℝ) :
    Continuous (hardySobolevSmoothWeight M α s) := by
  have heq : hardySobolevSmoothWeight M α s = fun g : G ↦
      (M.normReal g ^ (-2 * α) + M.normReal g ^ (2 * α)) *
        (1 + (Real.log (M.normReal g)) ^ 2) ^ (s / 2) :=
    funext (hardySobolevSmoothWeight_def M α s)
  rw [heq]
  have h1 : Continuous fun g : G ↦ M.normReal g ^ (-2 * α) :=
    M.continuous_normReal.rpow continuous_const fun g ↦ Or.inl (M.normReal_ne_zero g)
  have h2 : Continuous fun g : G ↦ M.normReal g ^ (2 * α) :=
    M.continuous_normReal.rpow continuous_const fun g ↦ Or.inl (M.normReal_ne_zero g)
  have hlog : Continuous fun g : G ↦ Real.log (M.normReal g) := by
    simpa only [← M.logNorm_eq_log_normReal] using M.continuous_logNorm
  have h3 : Continuous fun g : G ↦ (1 + (Real.log (M.normReal g)) ^ 2) ^ (s / 2) :=
    (continuous_const.add (hlog.pow 2)).rpow continuous_const fun g ↦
      Or.inl (by positivity : (0 : ℝ) < 1 + (Real.log (M.normReal g)) ^ 2).ne'
  exact (h1.add h2).mul h3

/-- The sharp Hardy–Sobolev weight `hardySobolevWeight M α s : G → ℝ` is Borel measurable. -/
@[fun_prop]
theorem measurable_hardySobolevWeight [MeasurableSpace G] [BorelSpace G]
    (M : ModulatedLCAGroup G) (α s : ℝ) :
    Measurable (hardySobolevWeight M α s) :=
  (continuous_hardySobolevWeight M α s).measurable

/-- The smooth Hardy–Sobolev weight `hardySobolevSmoothWeight M α s : G → ℝ` is Borel
measurable. -/
@[fun_prop]
theorem measurable_hardySobolevSmoothWeight [MeasurableSpace G] [BorelSpace G]
    (M : ModulatedLCAGroup G) (α s : ℝ) :
    Measurable (hardySobolevSmoothWeight M α s) :=
  (continuous_hardySobolevSmoothWeight M α s).measurable

/-- Pointwise lower bound comparing the sharp Hardy–Sobolev weight to the smooth weight. -/
theorem hardySobolevWeight_le_smooth (M : ModulatedLCAGroup G) (α s : ℝ) (g : G) :
    hardySobolevWeight M α s g ≤ hardySobolevSmoothWeight M α s g := by
  rw [hardySobolevWeight_def, hardySobolevSmoothWeight_def]
  have ha : 0 ≤ M.normReal g ^ (-2 * α) := (Real.rpow_pos_of_pos (M.normReal_pos g) _).le
  have hb : 0 ≤ M.normReal g ^ (2 * α) := (Real.rpow_pos_of_pos (M.normReal_pos g) _).le
  have hc : 0 ≤ (1 + (Real.log (M.normReal g)) ^ 2) ^ (s / 2) :=
    Real.rpow_nonneg (by positivity) _
  exact mul_le_mul_of_nonneg_right
    (max_le (le_add_of_nonneg_right hb) (le_add_of_nonneg_left ha)) hc

/-- Pointwise upper bound comparing the smooth Hardy–Sobolev weight to twice the sharp weight. -/
theorem hardySobolevSmoothWeight_le_two_mul (M : ModulatedLCAGroup G) (α s : ℝ) (g : G) :
    hardySobolevSmoothWeight M α s g ≤ 2 * hardySobolevWeight M α s g := by
  rw [hardySobolevWeight_def, hardySobolevSmoothWeight_def]
  have hc : 0 ≤ (1 + (Real.log (M.normReal g)) ^ 2) ^ (s / 2) :=
    Real.rpow_nonneg (by positivity) _
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ hc
  have h1 : M.normReal g ^ (-2 * α) ≤ max (M.normReal g ^ (-2 * α)) (M.normReal g ^ (2 * α)) :=
    le_max_left _ _
  have h2 : M.normReal g ^ (2 * α) ≤ max (M.normReal g ^ (-2 * α)) (M.normReal g ^ (2 * α)) :=
    le_max_right _ _
  linarith

/-- Pointwise monotonicity of `hardySobolevWeight M α s` in both parameters `0 ≤ α₁ ≤ α₂` and
`s₁ ≤ s₂`. -/
theorem hardySobolevWeight_mono (M : ModulatedLCAGroup G) {α₁ α₂ s₁ s₂ : ℝ}
    (hα₁ : 0 ≤ α₁) (hα : α₁ ≤ α₂) (hs : s₁ ≤ s₂) (g : G) :
    hardySobolevWeight M α₁ s₁ g ≤ hardySobolevWeight M α₂ s₂ g := by
  have hα₂ : 0 ≤ α₂ := hα₁.trans hα
  rw [hardySobolevWeight_eq_exp_mul M hα₁ s₁ g, hardySobolevWeight_eq_exp_mul M hα₂ s₂ g]
  have hexp : Real.exp (2 * α₁ * |M.logNorm g|) ≤ Real.exp (2 * α₂ * |M.logNorm g|) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _))
  have hbase : 1 ≤ 1 + (M.logNorm g) ^ 2 := by nlinarith [sq_nonneg (M.logNorm g)]
  have hpow : (1 + (M.logNorm g) ^ 2) ^ (s₁ / 2) ≤ (1 + (M.logNorm g) ^ 2) ^ (s₂ / 2) :=
    Real.rpow_le_rpow_of_exponent_le hbase (by linarith)
  exact mul_le_mul hexp hpow (Real.rpow_nonneg (by positivity) _) (Real.exp_pos _).le

section WeightedMeasure

variable [MeasurableSpace G]

/-- The weighted measure `hardySobolevWeight M α s · dμ` underlying `W_{[-α,α]}^{s,2}(G)`. -/
def hardySobolevMeasure (M : ModulatedLCAGroup G) (μ : Measure G) (α s : ℝ) : Measure G :=
  μ.withDensity (fun g ↦ ENNReal.ofReal (hardySobolevWeight M α s g))

/-- Definitional expansion of `hardySobolevMeasure`. -/
theorem hardySobolevMeasure_def (M : ModulatedLCAGroup G) (μ : Measure G) (α s : ℝ) :
    hardySobolevMeasure M μ α s =
      μ.withDensity (fun g ↦ ENNReal.ofReal (hardySobolevWeight M α s g)) := by
  rw [hardySobolevMeasure]

/-- The smooth weighted measure `hardySobolevSmoothWeight M α s · dμ`. -/
def hardySobolevSmoothMeasure (M : ModulatedLCAGroup G) (μ : Measure G) (α s : ℝ) : Measure G :=
  μ.withDensity (fun g ↦ ENNReal.ofReal (hardySobolevSmoothWeight M α s g))

/-- Definitional expansion of `hardySobolevSmoothMeasure`. -/
theorem hardySobolevSmoothMeasure_def (M : ModulatedLCAGroup G) (μ : Measure G) (α s : ℝ) :
    hardySobolevSmoothMeasure M μ α s =
      μ.withDensity (fun g ↦ ENNReal.ofReal (hardySobolevSmoothWeight M α s g)) := by
  rw [hardySobolevSmoothMeasure]

/-- The sharp Hardy–Sobolev measure is bounded above by the smooth Hardy–Sobolev measure. -/
theorem hardySobolevMeasure_le_smooth (M : ModulatedLCAGroup G) (μ : Measure G) (α s : ℝ) :
    hardySobolevMeasure M μ α s ≤ hardySobolevSmoothMeasure M μ α s :=
  withDensity_mono <| Eventually.of_forall fun g ↦
    ENNReal.ofReal_le_ofReal (hardySobolevWeight_le_smooth M α s g)

/-- The smooth Hardy–Sobolev measure is bounded above by twice the sharp Hardy–Sobolev measure. -/
theorem hardySobolevSmoothMeasure_le_two_smul (M : ModulatedLCAGroup G) (μ : Measure G)
    (α s : ℝ) :
    hardySobolevSmoothMeasure M μ α s ≤ (2 : ℝ≥0∞) • hardySobolevMeasure M μ α s := by
  rw [hardySobolevSmoothMeasure_def, hardySobolevMeasure_def,
    ← withDensity_smul' (2 : ℝ≥0∞) _ (by simp)]
  refine withDensity_mono <| Eventually.of_forall fun g ↦ ?_
  calc
    ENNReal.ofReal (hardySobolevSmoothWeight M α s g)
      ≤ ENNReal.ofReal (2 * hardySobolevWeight M α s g) :=
        ENNReal.ofReal_le_ofReal (hardySobolevSmoothWeight_le_two_mul M α s g)
    _ = ENNReal.ofReal 2 * ENNReal.ofReal (hardySobolevWeight M α s g) :=
        ENNReal.ofReal_mul (by norm_num)
    _ = (2 : ℝ≥0∞) • ENNReal.ofReal (hardySobolevWeight M α s g) := by
        simp [smul_eq_mul]

/-- Monotonicity of `hardySobolevMeasure M μ α s` in `0 ≤ α₁ ≤ α₂` and `s₁ ≤ s₂`. -/
theorem hardySobolevMeasure_mono (M : ModulatedLCAGroup G) (μ : Measure G)
    {α₁ α₂ s₁ s₂ : ℝ} (hα₁ : 0 ≤ α₁) (hα : α₁ ≤ α₂) (hs : s₁ ≤ s₂) :
    hardySobolevMeasure M μ α₁ s₁ ≤ hardySobolevMeasure M μ α₂ s₂ :=
  withDensity_mono <| Eventually.of_forall fun g ↦
    ENNReal.ofReal_le_ofReal (hardySobolevWeight_mono M hα₁ hα hs g)

/-- The Hardy–Sobolev weighted `L²` space `W_{[-α,α]}^{s,2}(G)` with respect to the sharp weight. -/
abbrev HardySobolevSpace (M : ModulatedLCAGroup G) (μ : Measure G) (α s : ℝ) :=
  MeasureTheory.Lp ℂ 2 (hardySobolevMeasure M μ α s)

/-- The Hardy–Sobolev weighted `L²` space with respect to the smooth weight. -/
abbrev HardySobolevSmoothSpace (M : ModulatedLCAGroup G) (μ : Measure G) (α s : ℝ) :=
  MeasureTheory.Lp ℂ 2 (hardySobolevSmoothMeasure M μ α s)

/-- Convert a `MemLp F 2 (hardySobolevMeasure M μ α s)` witness into an element of
`HardySobolevSpace M μ α s`. -/
def hardySobolevOfMemLp {M : ModulatedLCAGroup G} {μ : Measure G}
    {α s : ℝ} {F : G → ℂ} (hF : MemLp F 2 (hardySobolevMeasure M μ α s)) :
    HardySobolevSpace M μ α s :=
  hF.toLp F

/-- Almost-everywhere equality between `hardySobolevOfMemLp hF` and the underlying function `F`. -/
theorem coeFn_hardySobolevOfMemLp {M : ModulatedLCAGroup G} {μ : Measure G}
    {α s : ℝ} {F : G → ℂ} (hF : MemLp F 2 (hardySobolevMeasure M μ α s)) :
    (hardySobolevOfMemLp hF : G → ℂ) =ᵐ[hardySobolevMeasure M μ α s] F :=
  hF.coeFn_toLp

/-- Helper constructing a `ℂ`-linear continuous map `Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 μ` from a measure
domination `μ ≤ c • ν` (with `c ≠ ∞`). -/
private def lpComplexMapOfMeasureLeSMul {X : Type*} [MeasurableSpace X] {μ ν : Measure X}
    {c : ℝ≥0∞} (hc : c ≠ ∞) (h : μ ≤ c • ν) :
    MeasureTheory.Lp ℂ 2 ν →L[ℂ] MeasureTheory.Lp ℂ 2 μ :=
  let φℝ := MeasureTheory.Lp.LpToLpOfMeasureLeSMul (E := ℂ) (p := 2) hc h
  let φℂ : MeasureTheory.Lp ℂ 2 ν →ₗ[ℂ] MeasureTheory.Lp ℂ 2 μ :=
    { toFun := φℝ
      map_add' := φℝ.map_add
      map_smul' := fun a f ↦ by
        apply MeasureTheory.Lp.ext
        have h1 : (φℝ (a • f) : X → ℂ) =ᵐ[μ] (a • f : MeasureTheory.Lp ℂ 2 ν) :=
          MeasureTheory.Lp.coeFn_LpToLpOfMeasureLeSMul hc h (a • f)
        have h2 : (a • φℝ f : MeasureTheory.Lp ℂ 2 μ) =ᵐ[μ] fun g ↦ a • (φℝ f : X → ℂ) g :=
          MeasureTheory.Lp.coeFn_smul a (φℝ f)
        have h3 : (a • f : MeasureTheory.Lp ℂ 2 ν) =ᵐ[μ] fun g ↦ a • (f : X → ℂ) g :=
          (Measure.absolutelyContinuous_of_le_smul h).ae_eq (MeasureTheory.Lp.coeFn_smul a f)
        have h4 : (fun g ↦ a • (φℝ f : X → ℂ) g) =ᵐ[μ] fun g ↦ a • (f : X → ℂ) g :=
          (MeasureTheory.Lp.coeFn_LpToLpOfMeasureLeSMul hc h f).mono fun _ hx ↦
            congrArg (a • ·) hx
        exact h1.trans (h3.trans (h4.symm.trans h2.symm)) }
  { toLinearMap := φℂ
    cont := φℝ.continuous }

omit [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
  [T2Space G] [SecondCountableTopology G] in
private lemma coeFn_lpComplexMapOfMeasureLeSMul {μ ν : Measure G} {c : ℝ≥0∞}
    (hc : c ≠ ∞) (h : μ ≤ c • ν) (f : MeasureTheory.Lp ℂ 2 ν) :
    (lpComplexMapOfMeasureLeSMul hc h f : G → ℂ) =ᵐ[μ] f :=
  MeasureTheory.Lp.coeFn_LpToLpOfMeasureLeSMul hc h f

/-- The canonical continuous `ℂ`-linear equivalence between the sharp and smooth Hardy–Sobolev
spaces `W_{[-α,α]}^{s,2}(G)`. -/
def hardySobolevSmoothEquiv (M : ModulatedLCAGroup G) (μ : Measure G) (α s : ℝ) :
    HardySobolevSpace M μ α s ≃L[ℂ] HardySobolevSmoothSpace M μ α s :=
  let hle1 : hardySobolevSmoothMeasure M μ α s ≤ (2 : ℝ≥0∞) • hardySobolevMeasure M μ α s :=
    hardySobolevSmoothMeasure_le_two_smul M μ α s
  let hle2 :
      hardySobolevMeasure M μ α s ≤ (1 : ℝ≥0∞) • hardySobolevSmoothMeasure M μ α s := by
    rw [one_smul]
    exact hardySobolevMeasure_le_smooth M μ α s
  let fwd := lpComplexMapOfMeasureLeSMul (c := 2) (by simp) hle1
  let bwd := lpComplexMapOfMeasureLeSMul (c := 1) (by simp) hle2
  have hac1 : hardySobolevSmoothMeasure M μ α s ≪ hardySobolevMeasure M μ α s :=
    Measure.absolutelyContinuous_of_le_smul hle1
  have hac2 : hardySobolevMeasure M μ α s ≪ hardySobolevSmoothMeasure M μ α s :=
    Measure.absolutelyContinuous_of_le_smul hle2
  { toLinearEquiv :=
      { toFun := fwd
        invFun := bwd
        map_add' := fwd.map_add
        map_smul' := fwd.map_smul
        left_inv := fun f ↦ by
          apply MeasureTheory.Lp.ext
          exact (coeFn_lpComplexMapOfMeasureLeSMul (by simp) hle2 (fwd f)).trans
            (hac2.ae_eq (coeFn_lpComplexMapOfMeasureLeSMul (by simp) hle1 f))
        right_inv := fun f ↦ by
          apply MeasureTheory.Lp.ext
          exact (coeFn_lpComplexMapOfMeasureLeSMul (by simp) hle1 (bwd f)).trans
            (hac1.ae_eq (coeFn_lpComplexMapOfMeasureLeSMul (by simp) hle2 f)) }
    continuous_toFun := fwd.continuous
    continuous_invFun := bwd.continuous }

/-- `hardySobolevSmoothEquiv` preserves underlying functions almost everywhere with respect to the
smooth Hardy–Sobolev measure. -/
theorem coeFn_hardySobolevSmoothEquiv (M : ModulatedLCAGroup G) (μ : Measure G) (α s : ℝ)
    (f : HardySobolevSpace M μ α s) :
    (hardySobolevSmoothEquiv M μ α s f : G → ℂ) =ᵐ[hardySobolevSmoothMeasure M μ α s] f :=
  coeFn_lpComplexMapOfMeasureLeSMul (by simp) (hardySobolevSmoothMeasure_le_two_smul M μ α s) f

/-- `(hardySobolevSmoothEquiv).symm` preserves underlying functions almost everywhere with respect
to the sharp Hardy–Sobolev measure. -/
theorem coeFn_hardySobolevSmoothEquiv_symm (M : ModulatedLCAGroup G) (μ : Measure G) (α s : ℝ)
    (f : HardySobolevSmoothSpace M μ α s) :
    ((hardySobolevSmoothEquiv M μ α s).symm f : G → ℂ) =ᵐ[hardySobolevMeasure M μ α s] f :=
  coeFn_lpComplexMapOfMeasureLeSMul (c := 1) (by simp)
    (by rw [one_smul]; exact hardySobolevMeasure_le_smooth M μ α s) f

/-- Explicit formula for `hardySobolevSmoothEquiv M μ α s f` as the `Lp` class of `f` under the
smooth Hardy–Sobolev measure. -/
@[simp]
theorem hardySobolevSmoothEquiv_apply (M : ModulatedLCAGroup G) (μ : Measure G) (α s : ℝ)
    (f : HardySobolevSpace M μ α s) :
    hardySobolevSmoothEquiv M μ α s f =
      ((MeasureTheory.Lp.memLp f).of_measure_le_smul (c := 2) (by simp)
        (hardySobolevSmoothMeasure_le_two_smul M μ α s)).toLp f := by
  apply MeasureTheory.Lp.ext
  exact (coeFn_hardySobolevSmoothEquiv M μ α s f).trans
    ((MeasureTheory.Lp.memLp f).of_measure_le_smul (c := 2) (by simp)
      (hardySobolevSmoothMeasure_le_two_smul M μ α s)).coeFn_toLp.symm

/-- Explicit formula for `(hardySobolevSmoothEquiv M μ α s).symm f` as the `Lp` class of `f` under
the sharp Hardy–Sobolev measure. -/
@[simp]
theorem hardySobolevSmoothEquiv_symm_apply (M : ModulatedLCAGroup G) (μ : Measure G) (α s : ℝ)
    (f : HardySobolevSmoothSpace M μ α s) :
    (hardySobolevSmoothEquiv M μ α s).symm f =
      ((MeasureTheory.Lp.memLp f).mono_measure
        (hardySobolevMeasure_le_smooth M μ α s)).toLp f := by
  apply MeasureTheory.Lp.ext
  exact (coeFn_hardySobolevSmoothEquiv_symm M μ α s f).trans
    ((MeasureTheory.Lp.memLp f).mono_measure
      (hardySobolevMeasure_le_smooth M μ α s)).coeFn_toLp.symm

/-- Monotonicity continuous `ℂ`-linear embedding
`W_{[-α₂,α₂]}^{s₂,2}(G) →L[ℂ] W_{[-α₁,α₁]}^{s₁,2}(G)` for `0 ≤ α₁ ≤ α₂` and `s₁ ≤ s₂`. -/
def hardySobolevEmbedding (M : ModulatedLCAGroup G) (μ : Measure G)
    {α₁ α₂ s₁ s₂ : ℝ} (hα₁ : 0 ≤ α₁) (hα : α₁ ≤ α₂) (hs : s₁ ≤ s₂) :
    HardySobolevSpace M μ α₂ s₂ →L[ℂ] HardySobolevSpace M μ α₁ s₁ :=
  lpComplexMapOfMeasureLeSMul (c := 1) (by simp) (by
    rw [one_smul]
    exact hardySobolevMeasure_mono M μ hα₁ hα hs)

/-- `hardySobolevEmbedding` preserves underlying functions almost everywhere with respect to the
target Hardy–Sobolev measure. -/
theorem coeFn_hardySobolevEmbedding (M : ModulatedLCAGroup G) (μ : Measure G)
    {α₁ α₂ s₁ s₂ : ℝ} (hα₁ : 0 ≤ α₁) (hα : α₁ ≤ α₂) (hs : s₁ ≤ s₂)
    (f : HardySobolevSpace M μ α₂ s₂) :
    (hardySobolevEmbedding M μ hα₁ hα hs f : G → ℂ) =ᵐ[hardySobolevMeasure M μ α₁ s₁] f :=
  coeFn_lpComplexMapOfMeasureLeSMul (by simp) _ f

end WeightedMeasure

end HardySobolev

/-! ### 4. Haar Measure Product Decomposition and Exponential-Decay Membership -/

section HaarAndDecay

open scoped ModulatedLCAGroup

/-- The multiplicative Haar measure `dt / t` on `ℝ≥0ˣ`, defined as the pushforward of Lebesgue
measure on `ℝ` under `posRealExp`. -/
def posRealHaar : Measure ℝ≥0ˣ :=
  Measure.map posRealExp (volume : Measure ℝ)

/-- Definitional expansion of `posRealHaar` as the pushforward of Lebesgue measure under
`posRealExp`. -/
theorem posRealHaar_def : posRealHaar = Measure.map posRealExp (volume : Measure ℝ) := by
  rw [posRealHaar]

/-- Pushing `posRealHaar` forward from `ℝ≥0ˣ` to `ℝ` along the canonical coercion recovers
`TauCeti.multHaar`. -/
theorem map_coe_posRealHaar :
    Measure.map (fun t : ℝ≥0ˣ ↦ ((t : ℝ≥0) : ℝ)) posRealHaar = TauCeti.multHaar := by
  have hcoe_meas : Measurable (fun t : ℝ≥0ˣ ↦ ((t : ℝ≥0) : ℝ)) :=
    (NNReal.continuous_coe.comp Units.continuous_val).measurable
  have hcomp : (fun t : ℝ≥0ˣ ↦ ((t : ℝ≥0) : ℝ)) ∘ posRealExp = Real.exp :=
    funext coe_posRealExp
  rw [posRealHaar_def, Measure.map_map hcoe_meas continuous_posRealExp.measurable, hcomp,
    TauCeti.map_volume_exp]

/-- `posRealHaar` is a multiplicative Haar measure on `ℝ≥0ˣ`. -/
instance instIsHaarMeasurePosRealHaar : posRealHaar.IsHaarMeasure := by
  have hcont : Continuous posRealExp := continuous_posRealExp
  have hsurj : Function.Surjective posRealExp :=
    fun t ↦ ⟨posRealLog t, posRealExp_posRealLog t⟩
  have hinv : posRealHaar.IsMulLeftInvariant := by
    refine ⟨fun a ↦ ?_⟩
    have hmap : Measure.map (a * ·) posRealHaar =
        Measure.map ((a * ·) ∘ posRealExp) (volume : Measure ℝ) :=
      Measure.map_map (continuous_const.mul continuous_id).measurable hcont.measurable
    have hcomp : (a * ·) ∘ posRealExp = posRealExp ∘ (posRealLog a + ·) := by
      ext u
      simp only [Function.comp_apply, posRealExp_add, posRealExp_posRealLog]
    have hadd_meas : Measurable (posRealLog a + ·) :=
      (continuous_const.add continuous_id).measurable
    rw [hmap, hcomp, ← Measure.map_map hcont.measurable hadd_meas,
      map_add_left_eq_self]
    rfl
  have hfin : IsFiniteMeasureOnCompacts posRealHaar := by
    refine ⟨fun K hK ↦ ?_⟩
    rw [posRealHaar, Measure.map_apply hcont.measurable hK.isClosed.measurableSet]
    have hpre : IsCompact (posRealExp ⁻¹' K) :=
      posRealExpHomeomorph.isCompact_preimage.mpr hK
    exact hpre.measure_lt_top
  have hop : IsOpenPosMeasure posRealHaar :=
    hcont.isOpenPosMeasure_map hsurj
  exact ⟨⟩

/-- **Product decomposition of Haar measure on a modulated LCA group**: every Haar measure `μ` on
`G` is a positive finite scalar multiple of the pushforward along `M.kerProdEquiv.symm` of
`μ₁.prod posRealHaar`, where `μ₁` is a finite Haar measure on the compact kernel
`M.normOneSubgroup`. -/
theorem exists_haar_eq_smul_map_kerProdEquiv {G : Type*} [CommGroup G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (M : ModulatedLCAGroup G) (μ : Measure G) [μ.IsHaarMeasure] :
    ∃ (μ₁ : Measure M.normOneSubgroup) (_ : μ₁.IsHaarMeasure) (_ : IsFiniteMeasure μ₁)
      (c : ℝ≥0), c ≠ 0 ∧
      μ = (c : ℝ≥0∞) • Measure.map M.kerProdEquiv.symm (μ₁.prod posRealHaar) := by
  let μ₁ : Measure M.normOneSubgroup := Measure.haar
  have hμ₁ : μ₁.IsHaarMeasure := inferInstance
  have hμ₁_fin : IsFiniteMeasure μ₁ := inferInstance
  let ν : Measure G := Measure.map M.kerProdEquiv.symm (μ₁.prod posRealHaar)
  have hprod : (μ₁.prod posRealHaar).IsHaarMeasure := inferInstance
  have hν : ν.IsHaarMeasure := M.kerProdEquiv.symm.isHaarMeasure_map (μ₁.prod posRealHaar)
  set c : ℝ≥0 := Measure.haarScalarFactor μ ν
  have hc_pos : 0 < c := Measure.haarScalarFactor_pos_of_isHaarMeasure μ ν
  have hμ_eq : μ = (c : ℝ≥0∞) • ν := by
    rw [Measure.isMulLeftInvariant_eq_smul μ ν]
    rfl
  exact ⟨μ₁, hμ₁, hμ₁_fin, c, hc_pos.ne', hμ_eq⟩

/-- **1D exponential-times-polynomial integrability**: for every `ε > 0` and every `s : ℝ`, the
function `u ↦ exp (-ε * |u|) * (1 + u ^ 2) ^ (s / 2)` is Lebesgue integrable on `ℝ`. -/
theorem integrable_exp_neg_abs_mul_one_add_sq_rpow {ε : ℝ} (hε : 0 < ε) (s : ℝ) :
    Integrable (fun u : ℝ ↦ Real.exp (-ε * |u|) * (1 + u ^ 2) ^ (s / 2))
      (volume : Measure ℝ) := by
  have hcont : Continuous (fun u : ℝ ↦ Real.exp (-ε * |u|) * (1 + u ^ 2) ^ (s / 2)) := by
    have h1 : Continuous fun u : ℝ ↦ Real.exp (-ε * |u|) :=
      Real.continuous_exp.comp (continuous_const.mul continuous_abs)
    have h2 : Continuous fun u : ℝ ↦ (1 + u ^ 2) ^ (s / 2) :=
      (continuous_const.add (continuous_id.pow 2)).rpow continuous_const fun u ↦
        Or.inl (by positivity : (0 : ℝ) < 1 + u ^ 2).ne'
    exact h1.mul h2
  -- Majorize `(1 + u ^ 2) ^ (s / 2)` by `(1 + |u|) ^ (2 * k)` for `k = ⌈max s 0⌉₊`.
  set k : ℕ := ⌈max s 0⌉₊
  have hs_le : s / 2 ≤ (k : ℝ) := by
    have hk : max s 0 ≤ (k : ℝ) := Nat.le_ceil _
    have h0 : (0 : ℝ) ≤ max s 0 := le_max_right _ _
    linarith [le_max_left s 0]
  have hpoly_le (u : ℝ) : (1 + u ^ 2) ^ (s / 2) ≤ (1 + |u|) ^ (2 * k) := by
    have h1 : 1 ≤ 1 + u ^ 2 := by nlinarith [sq_nonneg u]
    have h2 : (1 + u ^ 2) ^ (s / 2) ≤ (1 + u ^ 2) ^ (k : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le h1 hs_le
    rw [Real.rpow_natCast] at h2
    have h3 : 1 + u ^ 2 ≤ (1 + |u|) ^ 2 := by
      rw [← sq_abs u]
      nlinarith [abs_nonneg u]
    calc
      (1 + u ^ 2) ^ (s / 2) ≤ (1 + u ^ 2) ^ k := h2
      _ ≤ ((1 + |u|) ^ 2) ^ k := pow_le_pow_left₀ (by positivity) h3 k
      _ = (1 + |u|) ^ (2 * k) := by rw [pow_mul]
  -- By `isLittleO_pow_exp_pos_mul_atTop`, `t ^ (2 * k) ≤ exp ((ε / 2) * t)` for large `t`.
  have hlo : (fun t : ℝ ↦ t ^ (2 * k)) =o[atTop] fun t : ℝ ↦ Real.exp ((ε / 2) * t) :=
    isLittleO_pow_exp_pos_mul_atTop (2 * k) (half_pos hε)
  have hev : ∀ᶠ t : ℝ in atTop, t ^ (2 * k) ≤ Real.exp ((ε / 2) * t) := by
    filter_upwards [hlo.bound (show (0 : ℝ) < 1 by norm_num), eventually_ge_atTop (0 : ℝ)]
      with t ht ht0
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg ht0 _),
      abs_of_pos (Real.exp_pos _), one_mul] at ht
    exact ht
  obtain ⟨R, hR⟩ := eventually_atTop.mp hev
  set M : ℝ := max 1 ((1 + max R 0) ^ (2 * k))
  have hbound (u : ℝ) :
      ‖Real.exp (-ε * |u|) * (1 + u ^ 2) ^ (s / 2)‖ ≤
        (M * Real.exp (ε / 2)) * Real.exp (-(ε / 2) * |u|) := by
    have hpos : 0 ≤ Real.exp (-ε * |u|) * (1 + u ^ 2) ^ (s / 2) :=
      mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg (by positivity) _)
    rw [Real.norm_eq_abs, abs_of_nonneg hpos]
    have h1 : (1 + u ^ 2) ^ (s / 2) ≤ (1 + |u|) ^ (2 * k) := hpoly_le u
    have h2 : (1 + |u|) ^ (2 * k) ≤ M * Real.exp ((ε / 2) * (1 + |u|)) := by
      by_cases hbig : R ≤ 1 + |u|
      · have hle : (1 + |u|) ^ (2 * k) ≤ Real.exp ((ε / 2) * (1 + |u|)) := hR (1 + |u|) hbig
        have hM1 : 1 ≤ M := le_max_left _ _
        calc
          (1 + |u|) ^ (2 * k) = 1 * (1 + |u|) ^ (2 * k) := (one_mul _).symm
          _ ≤ M * Real.exp ((ε / 2) * (1 + |u|)) :=
              mul_le_mul hM1 hle (pow_nonneg (by positivity) _) (by positivity)
      · push Not at hbig
        have hle1 : 1 + |u| ≤ 1 + max R 0 := by linarith [le_max_left R 0]
        have hle2 : (1 + |u|) ^ (2 * k) ≤ (1 + max R 0) ^ (2 * k) :=
          pow_le_pow_left₀ (by positivity) hle1 _
        have hle3 : (1 + max R 0) ^ (2 * k) ≤ M := le_max_right _ _
        have hexp1 : 1 ≤ Real.exp ((ε / 2) * (1 + |u|)) :=
          Real.one_le_exp (mul_nonneg (half_pos hε).le (by positivity))
        calc
          (1 + |u|) ^ (2 * k) ≤ M := hle2.trans hle3
          _ = M * 1 := (mul_one M).symm
          _ ≤ M * Real.exp ((ε / 2) * (1 + |u|)) :=
              mul_le_mul_of_nonneg_left hexp1 (by positivity)
    have hexp_eq :
        Real.exp (-ε * |u|) * (M * Real.exp ((ε / 2) * (1 + |u|))) =
          (M * Real.exp (ε / 2)) * Real.exp (-(ε / 2) * |u|) := by
      rw [show (ε / 2) * (1 + |u|) = ε / 2 + (ε / 2) * |u| by ring, Real.exp_add]
      have hmul :
          Real.exp (-ε * |u|) * Real.exp ((ε / 2) * |u|) = Real.exp (-(ε / 2) * |u|) := by
        rw [← Real.exp_add]
        congr 1
        ring
      calc
        Real.exp (-ε * |u|) * (M * (Real.exp (ε / 2) * Real.exp ((ε / 2) * |u|)))
          = (M * Real.exp (ε / 2)) * (Real.exp (-ε * |u|) * Real.exp ((ε / 2) * |u|)) := by ring
        _ = (M * Real.exp (ε / 2)) * Real.exp (-(ε / 2) * |u|) := by rw [hmul]
    calc
      Real.exp (-ε * |u|) * (1 + u ^ 2) ^ (s / 2)
        ≤ Real.exp (-ε * |u|) * (1 + |u|) ^ (2 * k) :=
          mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
      _ ≤ Real.exp (-ε * |u|) * (M * Real.exp ((ε / 2) * (1 + |u|))) :=
          mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le
      _ = (M * Real.exp (ε / 2)) * Real.exp (-(ε / 2) * |u|) := hexp_eq
  -- Integrability of `u ↦ exp (-(ε / 2) * |u|)` on `ℝ` by splitting at `0`.
  have hexp_int :
      Integrable (fun u : ℝ ↦ Real.exp (-(ε / 2) * |u|)) (volume : Measure ℝ) := by
    have hIic : IntegrableOn (fun u : ℝ ↦ Real.exp (-(ε / 2) * |u|)) (Iic 0) volume := by
      refine (integrableOn_exp_mul_Iic (half_pos hε) 0).congr_fun ?_ measurableSet_Iic
      intro u hu
      dsimp only
      rw [abs_of_nonpos hu]
      congr 1
      ring
    have hIoi : IntegrableOn (fun u : ℝ ↦ Real.exp (-(ε / 2) * |u|)) (Ioi 0) volume := by
      refine (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr (half_pos hε)) 0).congr_fun ?_
        measurableSet_Ioi
      intro u hu
      dsimp only
      rw [abs_of_pos hu]
    have hunion : IntegrableOn (fun u : ℝ ↦ Real.exp (-(ε / 2) * |u|)) (Iic 0 ∪ Ioi 0) volume :=
      hIic.union hIoi
    rwa [Set.Iic_union_Ioi, integrableOn_univ] at hunion
  exact (hexp_int.const_mul (M * Real.exp (ε / 2))).mono' hcont.aestronglyMeasurable
    (Eventually.of_forall hbound)

/-- **Exponential-Decay Membership Theorem**: if `F : G → ℂ` is a.e. strongly measurable with
respect to a Haar measure `μ` and satisfies `‖F g‖ ≤ C * exp (-N * |M.logNorm g|)` with
`0 ≤ α < N`, then `F` belongs to the Hardy–Sobolev space `W_{[-α,α]}^{s,2}(G)` for every `s : ℝ`. -/
theorem memLp_hardySobolev_of_exp_decay {G : Type*} [CommGroup G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (M : ModulatedLCAGroup G) (μ : Measure G) [μ.IsHaarMeasure]
    {α s N C : ℝ} (hα : 0 ≤ α) (hN : α < N) (hC : 0 ≤ C)
    {F : G → ℂ} (hFm : AEStronglyMeasurable F μ)
    (hbound : ∀ g : G, ‖F g‖ ≤ C * Real.exp (-N * |M.logNorm g|)) :
    MemLp F 2 (hardySobolevMeasure M μ α s) := by
  have hac : hardySobolevMeasure M μ α s ≪ μ := withDensity_absolutelyContinuous μ _
  have hFm' : AEStronglyMeasurable F (hardySobolevMeasure M μ α s) := hFm.mono_ac hac
  rw [memLp_iff, eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top (by norm_num) (by norm_num) hFm']
  have h2 : ((2 : ℝ≥0∞).toReal) = (2 : ℝ) := by norm_num
  rw [h2]
  have hdens_meas : Measurable (fun g : G ↦ ENNReal.ofReal (hardySobolevWeight M α s g)) :=
    (measurable_hardySobolevWeight M α s).ennreal_ofReal
  have hnorm_meas : AEMeasurable (fun g : G ↦ ‖F g‖ₑ ^ (2 : ℝ)) μ :=
    hFm.eNorm.pow_const 2
  rw [hardySobolevMeasure,
    lintegral_withDensity_eq_lintegral_mul₀ hdens_meas.aemeasurable hnorm_meas]
  -- Pointwise bound on the integrand in terms of `M.logNorm g`.
  set ε : ℝ := 2 * (N - α)
  have hε : 0 < ε := by linarith
  let Φ : ℝ → ℝ := fun u ↦ C ^ 2 * (Real.exp (-ε * |u|) * (1 + u ^ 2) ^ (s / 2))
  have hΦ_int : Integrable Φ (volume : Measure ℝ) :=
    (integrable_exp_neg_abs_mul_one_add_sq_rpow hε s).const_mul (C ^ 2)
  have hΦ_meas : Measurable (fun u : ℝ ↦ ENNReal.ofReal (Φ u)) := by
    have hcont : Continuous Φ := by
      have h1 : Continuous fun u : ℝ ↦ Real.exp (-ε * |u|) :=
        Real.continuous_exp.comp (continuous_const.mul continuous_abs)
      have h2' : Continuous fun u : ℝ ↦ (1 + u ^ 2) ^ (s / 2) :=
        (continuous_const.add (continuous_id.pow 2)).rpow continuous_const fun u ↦
          Or.inl (by positivity : (0 : ℝ) < 1 + u ^ 2).ne'
      exact continuous_const.mul (h1.mul h2')
    exact hcont.measurable.ennreal_ofReal
  have hpt (g : G) :
      ENNReal.ofReal (hardySobolevWeight M α s g) * ‖F g‖ₑ ^ (2 : ℝ) ≤
        ENNReal.ofReal (Φ (M.logNorm g)) := by
    have hnorm2 : ‖F g‖ₑ ^ (2 : ℝ) = ENNReal.ofReal (‖F g‖ ^ 2) := by
      rw [← ofReal_norm, ← Real.rpow_two (‖F g‖),
        ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 2)]
    rw [hnorm2, ← ENNReal.ofReal_mul (hardySobolevWeight_pos M α s g).le]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [hardySobolevWeight_eq_exp_mul M hα s g]
    have hFsq : ‖F g‖ ^ 2 ≤ C ^ 2 * Real.exp (-2 * N * |M.logNorm g|) := by
      have hb := hbound g
      have hsq : ‖F g‖ ^ 2 ≤ (C * Real.exp (-N * |M.logNorm g|)) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hb 2
      have hexp2 :
          (Real.exp (-N * |M.logNorm g|)) ^ 2 = Real.exp (-2 * N * |M.logNorm g|) := by
        rw [sq, ← Real.exp_add]
        congr 1
        ring
      calc
        ‖F g‖ ^ 2 ≤ (C * Real.exp (-N * |M.logNorm g|)) ^ 2 := hsq
        _ = C ^ 2 * (Real.exp (-N * |M.logNorm g|)) ^ 2 := by ring
        _ = C ^ 2 * Real.exp (-2 * N * |M.logNorm g|) := by rw [hexp2]
    have hexp_comb :
        Real.exp (2 * α * |M.logNorm g|) * Real.exp (-2 * N * |M.logNorm g|) =
          Real.exp (-ε * |M.logNorm g|) := by
      rw [← Real.exp_add]
      congr 1
      simp only [ε]
      ring
    calc
      Real.exp (2 * α * |M.logNorm g|) * (1 + (M.logNorm g) ^ 2) ^ (s / 2) * ‖F g‖ ^ 2
        ≤ Real.exp (2 * α * |M.logNorm g|) * (1 + (M.logNorm g) ^ 2) ^ (s / 2) *
            (C ^ 2 * Real.exp (-2 * N * |M.logNorm g|)) :=
          mul_le_mul_of_nonneg_left hFsq
            (mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg (by positivity) _))
      _ = C ^ 2 * ((Real.exp (2 * α * |M.logNorm g|) * Real.exp (-2 * N * |M.logNorm g|)) *
            (1 + (M.logNorm g) ^ 2) ^ (s / 2)) := by ring
      _ = Φ (M.logNorm g) := by rw [hexp_comb]
  calc
    ∫⁻ g, ENNReal.ofReal (hardySobolevWeight M α s g) * ‖F g‖ₑ ^ (2 : ℝ) ∂μ
      ≤ ∫⁻ g, ENNReal.ofReal (Φ (M.logNorm g)) ∂μ := lintegral_mono hpt
    _ < ∞ := by
      obtain ⟨μ₁, hμ₁, hμ₁_fin, c, _, hμ_eq⟩ := exists_haar_eq_smul_map_kerProdEquiv M μ
      rw [hμ_eq, lintegral_smul_measure]
      have hmap : ∫⁻ g, ENNReal.ofReal (Φ (M.logNorm g))
            ∂Measure.map M.kerProdEquiv.symm (μ₁.prod posRealHaar) =
          ∫⁻ p, ENNReal.ofReal (Φ (posRealLog p.2)) ∂(μ₁.prod posRealHaar) := by
        have hker_meas : Measurable (M.kerProdEquiv.symm : M.normOneSubgroup × ℝ≥0ˣ → G) :=
          M.kerProdEquiv.symm.continuous.measurable
        rw [lintegral_map (f := fun g ↦ ENNReal.ofReal (Φ (M.logNorm g)))
          (hΦ_meas.comp M.measurable_logNorm) hker_meas]
        refine lintegral_congr fun p ↦ ?_
        rw [M.logNorm_kerProdEquiv_symm]
      have hprod_meas :
          AEMeasurable (fun p : M.normOneSubgroup × ℝ≥0ˣ ↦ ENNReal.ofReal (Φ (posRealLog p.2)))
            (μ₁.prod posRealHaar) :=
        (hΦ_meas.comp (continuous_posRealLog.comp continuous_snd).measurable).aemeasurable
      rw [hmap, lintegral_prod _ hprod_meas]
      have hinner :
          ∫⁻ t, ENNReal.ofReal (Φ (posRealLog t)) ∂posRealHaar =
            ∫⁻ u, ENNReal.ofReal (Φ u) ∂(volume : Measure ℝ) := by
        rw [posRealHaar, lintegral_map (f := fun t ↦ ENNReal.ofReal (Φ (posRealLog t)))
          (hΦ_meas.comp continuous_posRealLog.measurable) continuous_posRealExp.measurable]
        refine lintegral_congr fun u ↦ ?_
        rw [posRealLog_posRealExp]
      rw [lintegral_congr fun _ ↦ hinner, lintegral_const]
      have hfin_int : ∫⁻ u, ENNReal.ofReal (Φ u) ∂(volume : Measure ℝ) < ∞ := by
        refine lt_of_le_of_lt ?_ hΦ_int.hasFiniteIntegral
        refine lintegral_mono fun u ↦ ?_
        have hΦ_nonneg : 0 ≤ Φ u :=
          mul_nonneg (pow_nonneg hC 2)
            (mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg (by positivity) _))
        rw [← ofReal_norm, Real.norm_eq_abs, abs_of_nonneg hΦ_nonneg]
      rw [smul_eq_mul]
      exact ENNReal.mul_lt_top ENNReal.coe_lt_top
        (ENNReal.mul_lt_top hfin_int (measure_lt_top μ₁ _))

/-- **Super-exponential decay implies membership in every Hardy–Sobolev space**
`W_{[-α,α]}^{s,2}(G)` for all `α ≥ 0` and all `s : ℝ`. -/
theorem memLp_hardySobolev_of_forall_exp_decay {G : Type*} [CommGroup G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (M : ModulatedLCAGroup G) (μ : Measure G) [μ.IsHaarMeasure]
    {F : G → ℂ} (hFm : AEStronglyMeasurable F μ)
    (hdecay : ∀ N : ℕ, ∃ C > 0, ∀ g : G, ‖F g‖ ≤ C * Real.exp (-(N : ℝ) * |M.logNorm g|))
    {α : ℝ} (hα : 0 ≤ α) (s : ℝ) :
    MemLp F 2 (hardySobolevMeasure M μ α s) := by
  obtain ⟨N, hN⟩ := exists_nat_gt α
  obtain ⟨C, hC, hbound⟩ := hdecay N
  exact memLp_hardySobolev_of_exp_decay M μ hα hN hC.le hFm hbound

/-- **Super-exponential decay implies membership in every smooth Hardy–Sobolev space**
for all `α ≥ 0` and all `s : ℝ`. -/
theorem memLp_hardySobolevSmooth_of_forall_exp_decay {G : Type*} [CommGroup G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (M : ModulatedLCAGroup G) (μ : Measure G) [μ.IsHaarMeasure]
    {F : G → ℂ} (hFm : AEStronglyMeasurable F μ)
    (hdecay : ∀ N : ℕ, ∃ C > 0, ∀ g : G, ‖F g‖ ≤ C * Real.exp (-(N : ℝ) * |M.logNorm g|))
    {α : ℝ} (hα : 0 ≤ α) (s : ℝ) :
    MemLp F 2 (hardySobolevSmoothMeasure M μ α s) :=
  (memLp_hardySobolev_of_forall_exp_decay M μ hFm hdecay hα s).of_measure_le_smul
    (c := 2) (by simp) (hardySobolevSmoothMeasure_le_two_smul M μ α s)

/-- Any nonzero continuous function in `HardySobolevSpace M μ α s` represents a nonzero `Lp`
element when `μ` is a Haar measure. -/
theorem hardySobolevOfMemLp_ne_zero_of_continuous {G : Type*} [CommGroup G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (M : ModulatedLCAGroup G) (μ : Measure G) [μ.IsHaarMeasure]
    {α s : ℝ} {F : G → ℂ} (hFc : Continuous F) (hFne : F ≠ 0)
    (hF : MemLp F 2 (hardySobolevMeasure M μ α s)) :
    hardySobolevOfMemLp hF ≠ 0 := by
  intro h0
  have hF0 : ∃ g₀ : G, F g₀ ≠ 0 := Function.ne_iff.mp hFne
  let U : Set G := {g : G | F g ≠ 0}
  have hU_open : IsOpen U := isClosed_singleton.isOpen_compl.preimage hFc
  have hU_pos : 0 < μ U := hU_open.measure_pos μ hF0
  have hae0 : (hardySobolevOfMemLp hF : G → ℂ) =ᵐ[hardySobolevMeasure M μ α s] 0 := by
    rw [h0]
    exact MeasureTheory.Lp.coeFn_zero ℂ 2 (hardySobolevMeasure M μ α s)
  have hFae : F =ᵐ[hardySobolevMeasure M μ α s] 0 :=
    (coeFn_hardySobolevOfMemLp hF).symm.trans hae0
  have hnull : hardySobolevMeasure M μ α s U = 0 := by
    have hFae' : ∀ᵐ g ∂(hardySobolevMeasure M μ α s), F g = 0 := hFae
    rw [ae_iff] at hFae'
    exact hFae'
  rw [hardySobolevMeasure_def, withDensity_apply _ hU_open.measurableSet] at hnull
  have hw_meas : Measurable (fun g : G ↦ ENNReal.ofReal (hardySobolevWeight M α s g)) :=
    (measurable_hardySobolevWeight M α s).ennreal_ofReal
  have hae_w : ∀ᵐ g ∂(μ.restrict U),
      ENNReal.ofReal (hardySobolevWeight M α s g) = 0 :=
    (lintegral_eq_zero_iff hw_meas).mp hnull
  have hpos_w : ∀ g : G, ENNReal.ofReal (hardySobolevWeight M α s g) ≠ 0 := fun g ↦
    (ENNReal.ofReal_pos.mpr (hardySobolevWeight_pos M α s g)).ne'
  have hzero_U : μ U = 0 := by
    have hrest : μ.restrict U Set.univ = 0 := by
      have hfalse : ∀ᵐ _g ∂(μ.restrict U), False :=
        hae_w.mono fun g hg ↦ hpos_w g hg
      simpa [ae_iff] using hfalse
    simpa using hrest
  exact hU_pos.ne' hzero_U

end HaarAndDecay

end NumberField.AdelicTheta.Global
