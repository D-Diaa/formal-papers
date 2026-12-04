/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Mathlib.Topology.Algebra.ContinuousMonoidHom
public import Mathlib.Topology.Maps.Proper.Basic
public import TauCeti.MeasureTheory.Measure.Haar.MultHaar
public import TauCeti.NumberTheory.NumberField.Global.Ideles.LocallyCompact
public import TauCeti.NumberTheory.NumberField.Global.Ideles.Norm.Basic
public import TauCeti.NumberTheory.NumberField.Global.Ideles.Norm.Compact
public import TauCeti.NumberTheory.NumberField.Global.Ideles.Norm.Splitting
public import TauCeti.RepresentationTheory.Compact.Haar
public import TauCeti.Topology.Algebra.ContinuousMonoidHom.KerProdEquiv

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Topology.Algebra.GroupWithZero

/-!
# Positive-Real Modulated Locally Compact Abelian Groups

This module formalizes $\mathbb{R}_{>0}$-modulated Hausdorff locally compact abelian groups:
a Hausdorff locally compact abelian topological group `G` equipped with a continuous, surjective,
proper group homomorphism `|·|_G : G → ℝ_{>0}` (`ModulatedGroup G`). Its kernel `G_1 = ker |·|_G`
is a compact subgroup, and the canonical Sobolev weight `w(g) = |log |g|_G|` is a continuous,
symmetric, subadditive weight on `G`.

When a continuous homomorphic section `τ : ℝ_{>0} → G` of `|·|_G` is given
(`ModulatedGroup.Section`), `G` splits as a topological group
`G ≃ₜ* ℝ_{>0} × G_1` (`ModulatedGroup.prodSplit`) and homeomorphically as `G ≃ₜ ℝ × G_1`
(`ModulatedGroup.realSplit`), under which the Sobolev weight becomes `|x|` on the real coordinate.

On any second-countable Borel modulated group with Haar measure `μ`, the unit band
`{g ∈ G | 1 ≤ |g|_G ≤ e}` has positive finite measure `M = fiberHaarMass`, and every section `τ`
pushes `μ` forward to `posRealHaar × μ_1` (equivalently `volume × μ_1` on `ℝ × G_1`), where
`μ_1 = M • haarProb G_1` (`ModulatedGroup.fiberHaarMeasure`) is the unique section-independent
Haar measure on `G_1` satisfying this decomposition.

## Main declarations

* `MeasureTheory.posRealExpEquiv`, `MeasureTheory.realToPosReal`: topological (group) equivalences
  between `Multiplicative ℝ`, `ℝ`, and `ℝ≥0ˣ`.
* `MeasureTheory.posRealHaar`: the canonical multiplicative Haar measure `dt / t` on `ℝ≥0ˣ`.
* `MeasureTheory.ModulatedGroup`: Hausdorff locally compact abelian group modulated by a proper
  surjective continuous homomorphism to `ℝ≥0ˣ`.
* `MeasureTheory.ModulatedGroup.normReal`, `MeasureTheory.ModulatedGroup.kernel`,
  `MeasureTheory.ModulatedGroup.sobolevWeight`: real-valued modulus, compact kernel, and Sobolev
  weight `w(g) = |log |g|_G|`.
* `MeasureTheory.ModulatedGroup.Section`, `MeasureTheory.ModulatedGroup.ofSection`: continuous
  homomorphic sections and construction of a modulated group from a section with compact kernel.
* `MeasureTheory.ModulatedGroup.prodSplit`, `MeasureTheory.ModulatedGroup.realSplit`: topological
  splittings `G ≃ₜ* ℝ≥0ˣ × G_1` and `G ≃ₜ ℝ × G_1`.
* `MeasureTheory.ModulatedGroup.unitBand`, `MeasureTheory.ModulatedGroup.fiberHaarMass`,
  `MeasureTheory.ModulatedGroup.fiberHaarMeasure`,
  `MeasureTheory.ModulatedGroup.map_prodSplit_eq`,
  `MeasureTheory.ModulatedGroup.map_realSplit_eq`,
  `MeasureTheory.ModulatedGroup.existsUnique_fiberHaarMeasure`: canonical Haar measure
  decomposition.
* `MeasureTheory.ModulatedGroup.posReal`, `MeasureTheory.ModulatedGroup.prodCompact`,
  `MeasureTheory.ModulatedGroup.ideleClass`: canonical instances for `ℝ≥0ˣ`, `ℝ≥0ˣ × K`
  (`K` compact abelian), and the idele class group `IdeleClassGroup (𝓞 K) K` of a number field.

## Source correspondence

* Modulated locally compact abelian groups, Sobolev weight `w(g) = |log |g|_G|`, section
  splittings, and Haar measure decomposition for Hardy–Sobolev spaces on modulated LCA groups.
-/

public section

open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal NumberField

namespace MeasureTheory

/-! ### Positive-real exponential equivalences and multiplicative Haar measure -/

section PosReal

/-- Topological group isomorphism `Multiplicative ℝ ≃ₜ* ℝ≥0ˣ` given by `x ↦ exp x` and
`t ↦ log t`. -/
noncomputable def posRealExpEquiv : Multiplicative ℝ ≃ₜ* ℝ≥0ˣ where
  toFun x := Units.mk0 ⟨Real.exp (Multiplicative.toAdd x), (Real.exp_pos _).le⟩
    (by
      intro h
      exact Real.exp_ne_zero (Multiplicative.toAdd x) (congrArg NNReal.toReal h))
  invFun t := Multiplicative.ofAdd (Real.log ((t : ℝ≥0) : ℝ))
  left_inv x := by
    change Multiplicative.ofAdd (Real.log (Real.exp (Multiplicative.toAdd x))) = x
    rw [Real.log_exp]
    rfl
  right_inv t := by
    apply Units.ext
    apply NNReal.eq
    change Real.exp (Real.log ((t : ℝ≥0) : ℝ)) = ((t : ℝ≥0) : ℝ)
    exact Real.exp_log (NNReal.coe_pos.mpr t.ne_zero.bot_lt)
  map_mul' x y := by
    apply Units.ext
    apply NNReal.eq
    change Real.exp (Multiplicative.toAdd (x * y)) =
      Real.exp (Multiplicative.toAdd x) * Real.exp (Multiplicative.toAdd y)
    rw [toAdd_mul, Real.exp_add]
  continuous_toFun := by
    have htoAdd : Continuous (Multiplicative.toAdd : Multiplicative ℝ → ℝ) := continuous_id
    have h1 : Continuous fun x : Multiplicative ℝ ↦
        (⟨Real.exp (Multiplicative.toAdd x), (Real.exp_pos _).le⟩ : ℝ≥0) :=
      (Real.continuous_exp.comp htoAdd).subtype_mk _
    have h2 : Continuous fun x : Multiplicative ℝ ↦
        (⟨Real.exp (-Multiplicative.toAdd x), (Real.exp_pos _).le⟩ : ℝ≥0) :=
      (Real.continuous_exp.comp htoAdd.neg).subtype_mk _
    refine Units.continuous_iff.mpr ⟨h1, ?_⟩
    refine h2.congr fun x ↦ ?_
    apply NNReal.eq
    rw [Units.val_inv_eq_inv_val, NNReal.coe_inv]
    change Real.exp (-Multiplicative.toAdd x) = (Real.exp (Multiplicative.toAdd x))⁻¹
    exact Real.exp_neg (Multiplicative.toAdd x)
  continuous_invFun := by
    have hofAdd : Continuous (Multiplicative.ofAdd : ℝ → Multiplicative ℝ) := continuous_id
    refine hofAdd.comp ?_
    refine (NNReal.continuous_coe.comp Units.continuous_val).log fun t ↦ ?_
    exact (NNReal.coe_pos.mpr t.ne_zero.bot_lt).ne'

/-- The real value of `posRealExpEquiv x` is `Real.exp (Multiplicative.toAdd x)`. -/
@[simp]
theorem coe_posRealExpEquiv_apply (x : Multiplicative ℝ) :
    ((posRealExpEquiv x : ℝ≥0) : ℝ) = Real.exp (Multiplicative.toAdd x) :=
  (rfl)

/-- The inverse of `posRealExpEquiv` sends `t` to `Multiplicative.ofAdd (Real.log t)`. -/
@[simp]
theorem posRealExpEquiv_symm_apply (t : ℝ≥0ˣ) :
    posRealExpEquiv.symm t = Multiplicative.ofAdd (Real.log ((t : ℝ≥0) : ℝ)) :=
  (rfl)

/-- Homeomorphism `ℝ ≃ₜ ℝ≥0ˣ` given by `x ↦ exp x` and `t ↦ log t`. -/
noncomputable def realToPosReal : ℝ ≃ₜ ℝ≥0ˣ where
  toFun x := posRealExpEquiv (Multiplicative.ofAdd x)
  invFun t := Real.log ((t : ℝ≥0) : ℝ)
  left_inv x := by
    change Real.log (((posRealExpEquiv (Multiplicative.ofAdd x) : ℝ≥0) : ℝ)) = x
    rw [coe_posRealExpEquiv_apply, toAdd_ofAdd, Real.log_exp]
  right_inv t := by
    have h := posRealExpEquiv.apply_symm_apply t
    simpa only [posRealExpEquiv_symm_apply] using h
  continuous_toFun :=
    posRealExpEquiv.continuous.comp
      (continuous_id : Continuous (Multiplicative.ofAdd : ℝ → Multiplicative ℝ))
  continuous_invFun :=
    (NNReal.continuous_coe.comp Units.continuous_val).log fun t ↦
      (NNReal.coe_pos.mpr t.ne_zero.bot_lt).ne'

/-- The real value of `realToPosReal x` is `Real.exp x`. -/
@[simp]
theorem coe_realToPosReal_apply (x : ℝ) :
    ((realToPosReal x : ℝ≥0) : ℝ) = Real.exp x :=
  (rfl)

/-- The inverse of `realToPosReal` is `Real.log`. -/
@[simp]
theorem realToPosReal_symm_apply (t : ℝ≥0ˣ) :
    realToPosReal.symm t = Real.log ((t : ℝ≥0) : ℝ) :=
  (rfl)

/-- `realToPosReal` converts addition in `ℝ` to multiplication in `ℝ≥0ˣ`. -/
@[simp]
theorem realToPosReal_add (x y : ℝ) :
    realToPosReal (x + y) = realToPosReal x * realToPosReal y := by
  change posRealExpEquiv (Multiplicative.ofAdd (x + y)) =
    posRealExpEquiv (Multiplicative.ofAdd x) * posRealExpEquiv (Multiplicative.ofAdd y)
  rw [ofAdd_add, map_mul]

/-- `realToPosReal` sends `0` to `1`. -/
@[simp]
theorem realToPosReal_zero : realToPosReal 0 = 1 := by
  change posRealExpEquiv (Multiplicative.ofAdd 0) = 1
  rw [ofAdd_zero, map_one]

/-- `realToPosReal` converts negation in `ℝ` to inversion in `ℝ≥0ˣ`. -/
@[simp]
theorem realToPosReal_neg (x : ℝ) : realToPosReal (-x) = (realToPosReal x)⁻¹ := by
  change posRealExpEquiv (Multiplicative.ofAdd (-x)) = (posRealExpEquiv (Multiplicative.ofAdd x))⁻¹
  rw [ofAdd_neg, map_inv]

/-- `ℝ≥0ˣ` is locally compact, being homeomorphic to `ℝ`. -/
instance instLocallyCompactSpacePosReal : LocallyCompactSpace ℝ≥0ˣ :=
  realToPosReal.symm.isClosedEmbedding.locallyCompactSpace

/-- `ℝ≥0ˣ` is second countable, being homeomorphic to `ℝ`. -/
instance instSecondCountableTopologyPosReal : SecondCountableTopology ℝ≥0ˣ :=
  realToPosReal.symm.isInducing.secondCountableTopology

/-- The measurable space on `ℝ≥0ˣ` induced from `ℝ≥0` is its Borel `σ`-algebra. -/
instance instBorelSpacePosReal : BorelSpace ℝ≥0ˣ := by
  constructor
  change MeasurableSpace.comap (Units.val : ℝ≥0ˣ → ℝ≥0) inferInstance = borel ℝ≥0ˣ
  rw [BorelSpace.measurable_eq (α := ℝ≥0), ← borel_comap, ← Units.isEmbedding_val₀.eq_induced]

/-- The canonical multiplicative Haar measure `dt / t` on `ℝ≥0ˣ`, defined as the pushforward of
Lebesgue measure on `ℝ` along `realToPosReal`. -/
noncomputable def posRealHaar : Measure ℝ≥0ˣ :=
  Measure.map realToPosReal volume

/-- Unfolding lemma for `posRealHaar`. -/
theorem posRealHaar_def : posRealHaar = Measure.map realToPosReal volume :=
  (rfl)

/-- `posRealHaar` is a Haar measure on `ℝ≥0ˣ`. -/
instance isHaarMeasure_posRealHaar : Measure.IsHaarMeasure posRealHaar where
  map_mul_left_eq_self a := by
    rw [posRealHaar_def, Measure.map_map (measurable_const_mul a)
      realToPosReal.continuous.measurable]
    have hcomp : (a * ·) ∘ realToPosReal = realToPosReal ∘ (realToPosReal.symm a + ·) := by
      ext x
      simp only [Function.comp_apply, realToPosReal_add, Homeomorph.apply_symm_apply]
    rw [hcomp, ← Measure.map_map realToPosReal.continuous.measurable
      (measurable_const_add _), map_add_left_eq_self]
  lt_top_of_isCompact K hK := by
    rw [posRealHaar_def, Measure.map_apply realToPosReal.continuous.measurable
      hK.isClosed.measurableSet]
    exact (realToPosReal.isCompact_preimage.mpr hK).measure_lt_top
  open_pos :=
    (realToPosReal.continuous.isOpenPosMeasure_map realToPosReal.surjective).open_pos

/-- `posRealHaar` is `σ`-finite. -/
instance sigmaFinite_posRealHaar : SigmaFinite posRealHaar :=
  inferInstance

/-- `realToPosReal` is measure-preserving from Lebesgue measure on `ℝ` to `posRealHaar`. -/
theorem measurePreserving_realToPosReal :
    MeasurePreserving realToPosReal volume posRealHaar :=
  ⟨realToPosReal.continuous.measurable, posRealHaar_def.symm⟩

/-- `realToPosReal.symm` is measure-preserving from `posRealHaar` to Lebesgue measure on `ℝ`. -/
theorem measurePreserving_realToPosReal_symm :
    MeasurePreserving realToPosReal.symm posRealHaar volume :=
  measurePreserving_realToPosReal.symm realToPosReal.toMeasurableEquiv

/-- Pushing `posRealHaar` forward along the inclusion `ℝ≥0ˣ → ℝ` recovers `TauCeti.multHaar`. -/
theorem map_val_posRealHaar :
    posRealHaar.map (fun t : ℝ≥0ˣ ↦ ((t : ℝ≥0) : ℝ)) = TauCeti.multHaar := by
  have hmeas : Measurable (fun t : ℝ≥0ˣ ↦ ((t : ℝ≥0) : ℝ)) :=
    (NNReal.continuous_coe.comp Units.continuous_val).measurable
  rw [posRealHaar_def, Measure.map_map hmeas realToPosReal.continuous.measurable]
  have hcomp : (fun t : ℝ≥0ˣ ↦ ((t : ℝ≥0) : ℝ)) ∘ realToPosReal = Real.exp := by
    ext x
    exact coe_realToPosReal_apply x
  rw [hcomp, TauCeti.map_volume_exp]

/-- The image of `[0, 1]` under `realToPosReal` has `posRealHaar`-measure `1`. -/
theorem posRealHaar_image_Icc_zero_one :
    posRealHaar (realToPosReal '' Set.Icc (0 : ℝ) 1) = 1 := by
  have hmeas : MeasurableSet (realToPosReal '' Set.Icc (0 : ℝ) 1) :=
    (isCompact_Icc.image realToPosReal.continuous).isClosed.measurableSet
  rw [posRealHaar_def, Measure.map_apply realToPosReal.continuous.measurable hmeas,
    realToPosReal.preimage_image, Real.volume_Icc]
  norm_num

end PosReal

/-! ### Modulated locally compact abelian groups -/

/-- A Hausdorff locally compact abelian group modulated by a continuous, surjective, proper
homomorphism `|·|_G : G → ℝ_{>0}`. -/
structure ModulatedGroup (G : Type*) [CommGroup G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] where
  /-- The continuous proper surjective modulus homomorphism `|·|_G : G → ℝ_{>0}`. -/
  normHom : G →ₜ* ℝ≥0ˣ
  /-- The modulus homomorphism is surjective onto `ℝ_{>0}`. -/
  surjective_normHom : Function.Surjective normHom
  /-- The modulus homomorphism is a proper map. -/
  isProperMap_normHom : IsProperMap normHom

namespace ModulatedGroup

section Basic

variable {G : Type*} [CommGroup G] [TopologicalSpace G]
  [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G]

/-- The real-valued modulus `|g|_G ∈ ℝ` of an element `g ∈ G`. -/
def normReal (M : ModulatedGroup G) (g : G) : ℝ :=
  ((M.normHom g : ℝ≥0) : ℝ)

/-- Unfolding lemma for `ModulatedGroup.normReal`. -/
theorem normReal_def (M : ModulatedGroup G) (g : G) :
    M.normReal g = ((M.normHom g : ℝ≥0) : ℝ) :=
  (rfl)

@[simp]
theorem normReal_one (M : ModulatedGroup G) : M.normReal 1 = 1 := by
  simp [normReal_def]

@[simp]
theorem normReal_mul (M : ModulatedGroup G) (g h : G) :
    M.normReal (g * h) = M.normReal g * M.normReal h := by
  simp [normReal_def]

@[simp]
theorem normReal_inv (M : ModulatedGroup G) (g : G) :
    M.normReal g⁻¹ = (M.normReal g)⁻¹ := by
  simp [normReal_def]

/-- The real-valued modulus `|g|_G` is strictly positive for every `g ∈ G`. -/
theorem normReal_pos (M : ModulatedGroup G) (g : G) : 0 < M.normReal g :=
  NNReal.coe_pos.mpr (M.normHom g).ne_zero.bot_lt

/-- The real-valued modulus `|·|_G : G → ℝ` is continuous. -/
theorem continuous_normReal (M : ModulatedGroup G) : Continuous M.normReal :=
  (NNReal.continuous_coe.comp Units.continuous_val).comp M.normHom.continuous

/-- The real-valued modulus `|·|_G : G → ℝ` is Borel measurable. -/
theorem measurable_normReal [MeasurableSpace G] [BorelSpace G] (M : ModulatedGroup G) :
    Measurable M.normReal :=
  M.continuous_normReal.measurable

/-- The norm-one kernel subgroup `G_1 = ker |·|_G` of a modulated group. -/
def kernel (M : ModulatedGroup G) : Subgroup G :=
  M.normHom.toMonoidHom.ker

/-- Unfolding lemma for `ModulatedGroup.kernel`. -/
theorem kernel_def (M : ModulatedGroup G) :
    M.kernel = M.normHom.toMonoidHom.ker :=
  (rfl)

@[simp]
theorem mem_kernel_iff (M : ModulatedGroup G) {g : G} :
    g ∈ M.kernel ↔ M.normHom g = 1 :=
  Iff.rfl

/-- An element belongs to the kernel `G_1` if and only if its real-valued modulus equals `1`. -/
theorem mem_kernel_iff_normReal (M : ModulatedGroup G) {g : G} :
    g ∈ M.kernel ↔ M.normReal g = 1 := by
  rw [mem_kernel_iff, normReal_def]
  constructor
  · intro h
    simp [h]
  · intro h
    apply Units.ext
    apply NNReal.eq
    simpa using h

/-- The kernel `G_1 = ker |·|_G` is a closed subgroup of `G`. -/
theorem isClosed_kernel (M : ModulatedGroup G) : IsClosed (M.kernel : Set G) :=
  isClosed_singleton.preimage M.normHom.continuous

/-- The kernel `G_1 = ker |·|_G` is compact in `G`, as the preimage of `{1}` under a proper map. -/
theorem isCompact_kernel (M : ModulatedGroup G) : IsCompact (M.kernel : Set G) :=
  M.isProperMap_normHom.isCompact_preimage isCompact_singleton

/-- The kernel `G_1 = ker |·|_G` is a compact topological group. -/
instance compactSpace_kernel (M : ModulatedGroup G) : CompactSpace M.kernel :=
  isCompact_iff_compactSpace.mp M.isCompact_kernel

/-- The canonical Sobolev weight `w(g) = |log |g|_G|` on a modulated group. -/
noncomputable def sobolevWeight (M : ModulatedGroup G) (g : G) : ℝ :=
  |Real.log (M.normReal g)|

/-- Unfolding lemma for `ModulatedGroup.sobolevWeight`. -/
theorem sobolevWeight_def (M : ModulatedGroup G) (g : G) :
    M.sobolevWeight g = |Real.log (M.normReal g)| :=
  (rfl)

/-- The Sobolev weight `w(g) = |log |g|_G|` is nonnegative. -/
theorem sobolevWeight_nonneg (M : ModulatedGroup G) (g : G) : 0 ≤ M.sobolevWeight g :=
  abs_nonneg _

@[simp]
theorem sobolevWeight_one (M : ModulatedGroup G) : M.sobolevWeight 1 = 0 := by
  simp [sobolevWeight_def]

@[simp]
theorem sobolevWeight_inv (M : ModulatedGroup G) (g : G) :
    M.sobolevWeight g⁻¹ = M.sobolevWeight g := by
  simp [sobolevWeight_def, Real.log_inv]

/-- The Sobolev weight is subadditive with constant `1`: `w(g h) ≤ w(g) + w(h)`. -/
theorem sobolevWeight_mul_le (M : ModulatedGroup G) (g h : G) :
    M.sobolevWeight (g * h) ≤ M.sobolevWeight g + M.sobolevWeight h := by
  rw [sobolevWeight_def, sobolevWeight_def, sobolevWeight_def, normReal_mul,
    Real.log_mul (M.normReal_pos g).ne' (M.normReal_pos h).ne']
  exact abs_add_le _ _

/-- The Sobolev weight `w : G → ℝ` is continuous. -/
theorem continuous_sobolevWeight (M : ModulatedGroup G) : Continuous M.sobolevWeight :=
  (M.continuous_normReal.log fun g ↦ (M.normReal_pos g).ne').abs

/-- The Sobolev weight `w : G → ℝ` is Borel measurable. -/
theorem measurable_sobolevWeight [MeasurableSpace G] [BorelSpace G] (M : ModulatedGroup G) :
    Measurable M.sobolevWeight :=
  M.continuous_sobolevWeight.measurable

/-! ### Sections and topological splittings -/

/-- A continuous homomorphic section `τ : ℝ_{>0} →ₜ* G` of the modulus `|·|_G`. -/
structure Section (M : ModulatedGroup G) where
  /-- The underlying continuous group homomorphism `ℝ_{>0} →ₜ* G`. -/
  toHom : ℝ≥0ˣ →ₜ* G
  /-- Right-inverse property `|τ(t)|_G = t`. -/
  rightInverse : Function.RightInverse toHom M.normHom

@[simp]
theorem normHom_section (M : ModulatedGroup G) (τ : M.Section) (t : ℝ≥0ˣ) :
    M.normHom (τ.toHom t) = t :=
  τ.rightInverse t

@[simp]
theorem normReal_section (M : ModulatedGroup G) (τ : M.Section) (t : ℝ≥0ˣ) :
    M.normReal (τ.toHom t) = ((t : ℝ≥0) : ℝ) := by
  rw [normReal_def, normHom_section]

/-- The logarithm of the modulus of `τ(t)` equals `log t`. -/
theorem log_normReal_section (M : ModulatedGroup G) (τ : M.Section) (t : ℝ≥0ˣ) :
    Real.log (M.normReal (τ.toHom t)) = Real.log ((t : ℝ≥0) : ℝ) := by
  rw [normReal_section]

/-- Construct a `ModulatedGroup G` from a continuous homomorphism `f : G →ₜ* ℝ≥0ˣ` admitting a
continuous homomorphic right inverse `s` and having compact kernel. -/
def ofSection (f : G →ₜ* ℝ≥0ˣ) (s : ℝ≥0ˣ →ₜ* G) (hs : Function.RightInverse s f)
    [CompactSpace f.toMonoidHom.ker] : ModulatedGroup G where
  normHom := f
  surjective_normHom := hs.surjective
  isProperMap_normHom := by
    let e : G ≃ₜ* f.toMonoidHom.ker × ℝ≥0ˣ :=
      ContinuousMulEquiv.kerProdOfRightInverse f s hs (fun _ ↦ MonoidHom.mem_ker)
    have hcomp : (f : G → ℝ≥0ˣ) = Prod.snd ∘ (e : G → f.toMonoidHom.ker × ℝ≥0ˣ) := by
      funext g
      exact (ContinuousMulEquiv.kerProdOfRightInverse_apply_snd f s hs
        (fun _ ↦ MonoidHom.mem_ker) g).symm
    rw [hcomp]
    exact isProperMap_snd_of_compactSpace.comp e.toHomeomorph.isProperMap

@[simp]
theorem ofSection_normHom (f : G →ₜ* ℝ≥0ˣ) (s : ℝ≥0ˣ →ₜ* G) (hs : Function.RightInverse s f)
    [CompactSpace f.toMonoidHom.ker] : (ofSection f s hs).normHom = f :=
  (rfl)

/-- The topological group splitting `G ≃ₜ* ℝ≥0ˣ × G_1` induced by a continuous section `τ`. -/
def prodSplit (M : ModulatedGroup G) (τ : M.Section) : G ≃ₜ* ℝ≥0ˣ × M.kernel :=
  let e : G ≃ₜ* M.kernel × ℝ≥0ˣ :=
    ContinuousMulEquiv.kerProdOfRightInverse M.normHom τ.toHom τ.rightInverse
      (fun _ ↦ M.mem_kernel_iff)
  let swap : M.kernel × ℝ≥0ˣ ≃ₜ* ℝ≥0ˣ × M.kernel :=
    { toMulEquiv := MulEquiv.prodComm
      continuous_toFun := continuous_swap
      continuous_invFun := continuous_swap }
  e.trans swap

@[simp]
theorem prodSplit_apply_fst (M : ModulatedGroup G) (τ : M.Section) (g : G) :
    (M.prodSplit τ g).1 = M.normHom g := by
  rw [prodSplit, ContinuousMulEquiv.trans_apply]
  exact ContinuousMulEquiv.kerProdOfRightInverse_apply_snd M.normHom τ.toHom τ.rightInverse
    (fun _ ↦ M.mem_kernel_iff) g

@[simp]
theorem coe_prodSplit_apply_snd (M : ModulatedGroup G) (τ : M.Section) (g : G) :
    ((M.prodSplit τ g).2 : G) = g * (τ.toHom (M.normHom g))⁻¹ := by
  rw [prodSplit, ContinuousMulEquiv.trans_apply]
  exact ContinuousMulEquiv.coe_kerProdOfRightInverse_apply_fst M.normHom τ.toHom τ.rightInverse
    (fun _ ↦ M.mem_kernel_iff) g

@[simp]
theorem prodSplit_symm_apply (M : ModulatedGroup G) (τ : M.Section) (p : ℝ≥0ˣ × M.kernel) :
    (M.prodSplit τ).symm p = τ.toHom p.1 * p.2 := by
  rw [prodSplit, ContinuousMulEquiv.symm_trans_apply]
  refine (ContinuousMulEquiv.kerProdOfRightInverse_symm_apply M.normHom τ.toHom τ.rightInverse
    (fun _ ↦ M.mem_kernel_iff) (p.2, p.1)).trans ?_
  exact mul_comm _ _

/-- The homeomorphic splitting `G ≃ₜ ℝ × G_1` induced by a continuous section `τ`, taking
`g ↦ (log |g|_G, g · τ(|g|_G)⁻¹)`. -/
noncomputable def realSplit (M : ModulatedGroup G) (τ : M.Section) : G ≃ₜ ℝ × M.kernel :=
  (M.prodSplit τ).toHomeomorph.trans (realToPosReal.symm.prodCongr (Homeomorph.refl M.kernel))

@[simp]
theorem realSplit_apply_fst (M : ModulatedGroup G) (τ : M.Section) (g : G) :
    (M.realSplit τ g).1 = Real.log (M.normReal g) := by
  rw [realSplit, Homeomorph.trans_apply]
  change realToPosReal.symm (M.prodSplit τ g).1 = Real.log (M.normReal g)
  rw [prodSplit_apply_fst, realToPosReal_symm_apply, normReal_def]

@[simp]
theorem coe_realSplit_apply_snd (M : ModulatedGroup G) (τ : M.Section) (g : G) :
    ((M.realSplit τ g).2 : G) = g * (τ.toHom (M.normHom g))⁻¹ := by
  rw [realSplit, Homeomorph.trans_apply]
  exact M.coe_prodSplit_apply_snd τ g

@[simp]
theorem realSplit_symm_apply (M : ModulatedGroup G) (τ : M.Section) (p : ℝ × M.kernel) :
    (M.realSplit τ).symm p = τ.toHom (realToPosReal p.1) * p.2 := by
  rw [realSplit, Homeomorph.symm_trans_apply]
  exact M.prodSplit_symm_apply τ (realToPosReal p.1, p.2)

/-- Under the inverse of `realSplit`, the real-valued modulus of `(x, k)` is `exp x`. -/
theorem normReal_realSplit_symm (M : ModulatedGroup G) (τ : M.Section) (p : ℝ × M.kernel) :
    M.normReal ((M.realSplit τ).symm p) = Real.exp p.1 := by
  rw [realSplit_symm_apply, normReal_mul, normReal_section, coe_realToPosReal_apply,
    M.mem_kernel_iff_normReal.mp p.2.2, mul_one]

/-- Under the inverse of `realSplit`, the Sobolev weight of `(x, k)` is `|x|`. -/
theorem sobolevWeight_realSplit_symm (M : ModulatedGroup G) (τ : M.Section) (p : ℝ × M.kernel) :
    M.sobolevWeight ((M.realSplit τ).symm p) = |p.1| := by
  rw [sobolevWeight_def, normReal_realSplit_symm, Real.log_exp]

/-! ### Unit band and canonical Haar measure decomposition -/

/-- The unit band `{g ∈ G | 1 ≤ |g|_G ≤ e}` in a modulated group, preimage of `[1, e]` under
`|·|_G`. -/
noncomputable def unitBand (M : ModulatedGroup G) : Set G :=
  M.normHom ⁻¹' (realToPosReal '' Set.Icc (0 : ℝ) 1)

/-- Unfolding lemma for `ModulatedGroup.unitBand`. -/
theorem unitBand_def (M : ModulatedGroup G) :
    M.unitBand = M.normHom ⁻¹' (realToPosReal '' Set.Icc (0 : ℝ) 1) :=
  (rfl)

/-- The unit band is compact in `G`. -/
theorem isCompact_unitBand (M : ModulatedGroup G) : IsCompact M.unitBand :=
  M.isProperMap_normHom.isCompact_preimage (isCompact_Icc.image realToPosReal.continuous)

/-- Explicit description of the unit band as `{g ∈ G | 1 ≤ |g|_G ≤ exp 1}`. -/
theorem unitBand_eq_setOf (M : ModulatedGroup G) :
    M.unitBand = {g : G | 1 ≤ M.normReal g ∧ M.normReal g ≤ Real.exp 1} := by
  ext g
  rw [unitBand_def, mem_preimage]
  constructor
  · rintro ⟨x, ⟨hx0, hx1⟩, hgx⟩
    have hnorm : M.normReal g = Real.exp x := by
      rw [normReal_def, ← hgx, coe_realToPosReal_apply]
    exact ⟨hnorm ▸ Real.one_le_exp hx0, hnorm ▸ Real.exp_le_exp.mpr hx1⟩
  · rintro ⟨h1, he⟩
    refine ⟨Real.log (M.normReal g),
      ⟨Real.log_nonneg h1, (Real.log_le_iff_le_exp (M.normReal_pos g)).mpr he⟩, ?_⟩
    apply Units.ext
    apply NNReal.eq
    rw [coe_realToPosReal_apply, Real.exp_log (M.normReal_pos g), normReal_def]

section FiberMassDef

variable [MeasurableSpace G]

/-- The canonical fiber Haar mass `μ(unitBand)` of a measure `μ` on a modulated group. -/
noncomputable def fiberHaarMass (M : ModulatedGroup G) (μ : Measure G) : ℝ≥0∞ :=
  μ M.unitBand

/-- Unfolding lemma for `ModulatedGroup.fiberHaarMass`. -/
theorem fiberHaarMass_def (M : ModulatedGroup G) (μ : Measure G) :
    M.fiberHaarMass μ = μ M.unitBand :=
  (rfl)

end FiberMassDef

section FiberMassHaar

variable [MeasurableSpace G] (M : ModulatedGroup G) (μ : Measure G) [μ.IsHaarMeasure]

/-- The fiber Haar mass is strictly positive. -/
theorem fiberHaarMass_pos : 0 < M.fiberHaarMass μ := by
  let U : Set G := M.normHom ⁻¹' (realToPosReal '' Set.Ioo (0 : ℝ) 1)
  have hU_open : IsOpen U :=
    (realToPosReal.isOpen_image.mpr isOpen_Ioo).preimage M.normHom.continuous
  have hU_nonempty : U.Nonempty := by
    obtain ⟨g, hg⟩ := M.surjective_normHom (realToPosReal (1 / 2))
    refine ⟨g, ?_⟩
    rw [mem_preimage, hg]
    exact mem_image_of_mem _ ⟨by norm_num, by norm_num⟩
  have hU_sub : U ⊆ M.unitBand :=
    preimage_mono (image_mono Ioo_subset_Icc_self)
  exact (hU_open.measure_pos μ hU_nonempty).trans_le (measure_mono hU_sub)

/-- The fiber Haar mass is nonzero. -/
theorem fiberHaarMass_ne_zero : M.fiberHaarMass μ ≠ 0 :=
  (M.fiberHaarMass_pos μ).ne'

/-- The fiber Haar mass is finite. -/
theorem fiberHaarMass_lt_top : M.fiberHaarMass μ < ⊤ :=
  M.isCompact_unitBand.measure_lt_top

/-- The fiber Haar mass is not `∞`. -/
theorem fiberHaarMass_ne_top : M.fiberHaarMass μ ≠ ⊤ :=
  (M.fiberHaarMass_lt_top μ).ne

/-- The real value of the fiber Haar mass is strictly positive. -/
theorem fiberHaarMass_toReal_pos : 0 < (M.fiberHaarMass μ).toReal :=
  ENNReal.toReal_pos (M.fiberHaarMass_ne_zero μ) (M.fiberHaarMass_ne_top μ)

end FiberMassHaar

section FiberMeasureDef

variable [MeasurableSpace G] [BorelSpace G]

/-- The canonical section-independent fiber Haar measure `μ_1 = M • haarProb G_1` on `G_1`. -/
noncomputable def fiberHaarMeasure (M : ModulatedGroup G) (μ : Measure G) : Measure M.kernel :=
  M.fiberHaarMass μ • TauCeti.haarProb M.kernel

/-- Unfolding lemma for `ModulatedGroup.fiberHaarMeasure`. -/
theorem fiberHaarMeasure_def (M : ModulatedGroup G) (μ : Measure G) :
    M.fiberHaarMeasure μ = M.fiberHaarMass μ • TauCeti.haarProb M.kernel :=
  (rfl)

/-- The total mass of the fiber Haar measure on `G_1` equals `fiberHaarMass`. -/
theorem fiberHaarMeasure_univ (M : ModulatedGroup G) (μ : Measure G) :
    M.fiberHaarMeasure μ Set.univ = M.fiberHaarMass μ := by
  simp [fiberHaarMeasure_def]

end FiberMeasureDef

section FiberMeasureHaar

variable [MeasurableSpace G] [BorelSpace G]
variable (M : ModulatedGroup G) (μ : Measure G) [μ.IsHaarMeasure]

/-- The fiber Haar measure is a Haar measure on the compact kernel `G_1`. -/
instance isHaarMeasure_fiberHaarMeasure : Measure.IsHaarMeasure (M.fiberHaarMeasure μ) := by
  rw [fiberHaarMeasure_def]
  exact Measure.IsHaarMeasure.smul _ (M.fiberHaarMass_ne_zero μ) (M.fiberHaarMass_ne_top μ)

/-- The fiber Haar measure is a finite measure on `G_1`. -/
instance isFiniteMeasure_fiberHaarMeasure : IsFiniteMeasure (M.fiberHaarMeasure μ) :=
  ⟨by rw [M.fiberHaarMeasure_univ μ]; exact M.fiberHaarMass_lt_top μ⟩

end FiberMeasureHaar

section HaarDecomposition

variable [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]
variable (M : ModulatedGroup G) (μ : Measure G) [μ.IsHaarMeasure]

/-- For any continuous section `τ`, the splitting `G ≃ₜ* ℝ≥0ˣ × G_1` pushes `μ` forward to the
product measure `posRealHaar.prod (M.fiberHaarMeasure μ)`. -/
theorem map_prodSplit_eq (τ : M.Section) :
    μ.map (M.prodSplit τ) = posRealHaar.prod (M.fiberHaarMeasure μ) := by
  have : SecondCountableTopology (ℝ≥0ˣ × M.kernel) :=
    (M.prodSplit τ).symm.toHomeomorph.isInducing.secondCountableTopology
  let ν : Measure (ℝ≥0ˣ × M.kernel) := posRealHaar.prod (TauCeti.haarProb M.kernel)
  have hmap_haar : (μ.map (M.prodSplit τ)).IsHaarMeasure :=
    (M.prodSplit τ).isHaarMeasure_map μ
  have hν_haar : ν.IsHaarMeasure := inferInstance
  have hsmul : μ.map (M.prodSplit τ) =
      Measure.haarScalarFactor (μ.map (M.prodSplit τ)) ν • ν :=
    Measure.isMulLeftInvariant_eq_smul (μ.map (M.prodSplit τ)) ν
  let I : Set ℝ≥0ˣ := realToPosReal '' Set.Icc (0 : ℝ) 1
  have hI_meas : MeasurableSet I :=
    (isCompact_Icc.image realToPosReal.continuous).isClosed.measurableSet
  have hpre : (M.prodSplit τ) ⁻¹' (I ×ˢ (Set.univ : Set M.kernel)) = M.unitBand := by
    ext g
    simp [I, unitBand_def]
  have hmeas_split : Measurable (M.prodSplit τ) := (map_continuous (M.prodSplit τ)).measurable
  have hfactor : (Measure.haarScalarFactor (μ.map (M.prodSplit τ)) ν : ℝ≥0∞) =
      M.fiberHaarMass μ := by
    have heval := congrArg (fun m : Measure (ℝ≥0ˣ × M.kernel) ↦ m (I ×ˢ Set.univ)) hsmul
    rw [Measure.map_apply hmeas_split (hI_meas.prod MeasurableSet.univ),
      hpre, smul_apply, ENNReal.smul_def, smul_eq_mul, Measure.prod_prod,
      posRealHaar_image_Icc_zero_one, measure_univ, mul_one, mul_one] at heval
    exact heval.symm
  rw [hsmul, ENNReal.smul_def, hfactor, fiberHaarMeasure_def]
  exact (Measure.prod_smul_right (M.fiberHaarMass μ)).symm

/-- For any continuous section `τ`, `M.prodSplit τ` is measure-preserving from `μ` to
`posRealHaar.prod (M.fiberHaarMeasure μ)`. -/
theorem measurePreserving_prodSplit (τ : M.Section) :
    MeasurePreserving (M.prodSplit τ) μ (posRealHaar.prod (M.fiberHaarMeasure μ)) :=
  ⟨(map_continuous (M.prodSplit τ)).measurable, M.map_prodSplit_eq μ τ⟩

/-- For any continuous section `τ`, `(M.prodSplit τ).symm` is measure-preserving from
`posRealHaar.prod (M.fiberHaarMeasure μ)` to `μ`. -/
theorem measurePreserving_prodSplit_symm (τ : M.Section) :
    MeasurePreserving (M.prodSplit τ).symm (posRealHaar.prod (M.fiberHaarMeasure μ)) μ :=
  (M.measurePreserving_prodSplit μ τ).symm (M.prodSplit τ).toHomeomorph.toMeasurableEquiv

/-- For any continuous section `τ`, the splitting `G ≃ₜ ℝ × G_1` pushes `μ` forward to the
product measure `volume.prod (M.fiberHaarMeasure μ)`. -/
theorem map_realSplit_eq (τ : M.Section) :
    μ.map (M.realSplit τ) = volume.prod (M.fiberHaarMeasure μ) := by
  have hcomp : (M.realSplit τ : G → ℝ × M.kernel) =
      Prod.map realToPosReal.symm id ∘ (M.prodSplit τ) :=
    rfl
  rw [hcomp, ← Measure.map_map (realToPosReal.symm.continuous.prodMap continuous_id).measurable
    (map_continuous (M.prodSplit τ)).measurable, M.map_prodSplit_eq μ τ,
    ← Measure.map_prod_map posRealHaar (M.fiberHaarMeasure μ)
      realToPosReal.symm.continuous.measurable measurable_id,
    measurePreserving_realToPosReal_symm.map_eq, Measure.map_id]

/-- For any continuous section `τ`, `M.realSplit τ` is measure-preserving from `μ` to
`volume.prod (M.fiberHaarMeasure μ)`. -/
theorem measurePreserving_realSplit (τ : M.Section) :
    MeasurePreserving (M.realSplit τ) μ (volume.prod (M.fiberHaarMeasure μ)) :=
  ⟨(M.realSplit τ).continuous.measurable, M.map_realSplit_eq μ τ⟩

/-- For any continuous section `τ`, `(M.realSplit τ).symm` is measure-preserving from
`volume.prod (M.fiberHaarMeasure μ)` to `μ`. -/
theorem measurePreserving_realSplit_symm (τ : M.Section) :
    MeasurePreserving (M.realSplit τ).symm (volume.prod (M.fiberHaarMeasure μ)) μ :=
  (M.measurePreserving_realSplit μ τ).symm (M.realSplit τ).toMeasurableEquiv

/-- The fiber Haar measure `M.fiberHaarMeasure μ` is the unique Haar measure `μ₁` on `G_1` such
that `M.prodSplit τ` pushes `μ` forward to `posRealHaar.prod μ₁`. -/
theorem existsUnique_fiberHaarMeasure (τ : M.Section) :
    ∃! μ₁ : Measure M.kernel, μ₁.IsHaarMeasure ∧
      μ.map (M.prodSplit τ) = posRealHaar.prod μ₁ := by
  refine ⟨M.fiberHaarMeasure μ, ⟨inferInstance, M.map_prodSplit_eq μ τ⟩, ?_⟩
  rintro μ₁ ⟨hμ₁_haar, hμ₁_eq⟩
  have heq : posRealHaar.prod μ₁ = posRealHaar.prod (M.fiberHaarMeasure μ) :=
    hμ₁_eq.symm.trans (M.map_prodSplit_eq μ τ)
  ext s hs
  have heval := congrArg
    (fun m : Measure (ℝ≥0ˣ × M.kernel) ↦ m ((realToPosReal '' Set.Icc (0 : ℝ) 1) ×ˢ s)) heq
  rw [Measure.prod_prod, Measure.prod_prod, posRealHaar_image_Icc_zero_one, one_mul, one_mul]
    at heval
  exact heval

end HaarDecomposition

end Basic

/-! ### Concrete canonical instances -/

/-- The multiplicative positive reals `ℝ≥0ˣ` as a modulated group with the identity modulus. -/
def posReal : ModulatedGroup ℝ≥0ˣ where
  normHom := ContinuousMonoidHom.id ℝ≥0ˣ
  surjective_normHom := Function.surjective_id
  isProperMap_normHom := isProperMap_id

@[simp]
theorem posReal_normHom : posReal.normHom = ContinuousMonoidHom.id ℝ≥0ˣ :=
  (rfl)

/-- The identity section of `ModulatedGroup.posReal`. -/
def posRealSection : posReal.Section where
  toHom := ContinuousMonoidHom.id ℝ≥0ˣ
  rightInverse _ := rfl

@[simp]
theorem posRealSection_toHom : posRealSection.toHom = ContinuousMonoidHom.id ℝ≥0ˣ :=
  (rfl)

section ProdCompact

variable (K : Type*) [CommGroup K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [T2Space K]

/-- The product `ℝ≥0ˣ × K` of `ℝ≥0ˣ` with a compact Hausdorff abelian group `K`, modulated by
projection onto the first factor. -/
def prodCompact : ModulatedGroup (ℝ≥0ˣ × K) where
  normHom := ContinuousMonoidHom.fst ℝ≥0ˣ K
  surjective_normHom t := ⟨(t, 1), rfl⟩
  isProperMap_normHom := isProperMap_fst_of_compactSpace

@[simp]
theorem prodCompact_normHom : (prodCompact K).normHom = ContinuousMonoidHom.fst ℝ≥0ˣ K :=
  (rfl)

/-- The canonical section `t ↦ (t, 1)` of `ModulatedGroup.prodCompact K`. -/
def prodCompactSection : (prodCompact K).Section where
  toHom := ContinuousMonoidHom.inl ℝ≥0ˣ K
  rightInverse _ := rfl

@[simp]
theorem prodCompactSection_toHom :
    (prodCompactSection K).toHom = ContinuousMonoidHom.inl ℝ≥0ˣ K :=
  (rfl)

end ProdCompact

section IdeleClass

variable {K : Type*} [Field K] [NumberField K]

variable (K) in
/-- The idele class group `IdeleClassGroup (𝓞 K) K` of a number field `K` as a modulated group,
with modulus given by the idele class norm `TauCeti.GlobalNumberFields.ideleClassNorm`. -/
noncomputable def ideleClass :
    ModulatedGroup (NumberField.IdeleClassGroup (NumberField.RingOfIntegers K) K) where
  normHom :=
    ⟨TauCeti.GlobalNumberFields.ideleClassNorm,
      TauCeti.GlobalNumberFields.continuous_ideleClassNorm⟩
  surjective_normHom := TauCeti.GlobalNumberFields.ideleClassNorm_surjective
  isProperMap_normHom := by
    obtain ⟨w⟩ := (inferInstance : Nonempty (NumberField.InfinitePlace K))
    let e := TauCeti.GlobalNumberFields.normOneProdEquiv w
    have hcomp : (TauCeti.GlobalNumberFields.ideleClassNorm (K := K) :
        NumberField.IdeleClassGroup (NumberField.RingOfIntegers K) K → ℝ≥0ˣ) =
        Prod.snd ∘ (e : NumberField.IdeleClassGroup (NumberField.RingOfIntegers K) K →
          TauCeti.GlobalNumberFields.IdeleClassGroup.normOne K × ℝ≥0ˣ) := by
      funext c
      exact (TauCeti.GlobalNumberFields.normOneProdEquiv_snd w c).symm
    change IsProperMap (TauCeti.GlobalNumberFields.ideleClassNorm (K := K))
    rw [hcomp]
    exact isProperMap_snd_of_compactSpace.comp e.toHomeomorph.isProperMap

variable (K) in
@[simp]
theorem ideleClass_normHom_apply
    (c : NumberField.IdeleClassGroup (NumberField.RingOfIntegers K) K) :
    (ideleClass K).normHom c = TauCeti.GlobalNumberFields.ideleClassNorm c :=
  (rfl)

/-- The continuous section of `ModulatedGroup.ideleClass K` concentrated at an infinite place `w`
of `K`. -/
noncomputable def ideleClassSection (w : NumberField.InfinitePlace K) :
    (ideleClass K).Section where
  toHom := TauCeti.GlobalNumberFields.ideleClassNormSection K w
  rightInverse := TauCeti.GlobalNumberFields.ideleClassNorm_ideleClassNormSection w

@[simp]
theorem ideleClassSection_toHom (w : NumberField.InfinitePlace K) :
    (ideleClassSection w).toHom = TauCeti.GlobalNumberFields.ideleClassNormSection K w :=
  (rfl)

end IdeleClass

end ModulatedGroup

end MeasureTheory
