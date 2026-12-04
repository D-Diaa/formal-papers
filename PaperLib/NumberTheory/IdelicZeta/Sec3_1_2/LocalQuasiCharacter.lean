module

public import PaperLib.NumberTheory.IdelicZeta.Sec3_1_2.DiscreteModulation
public import PaperLib.NumberTheory.IdelicZeta.Sec3_1_2.RealModulation
public import Mathlib.Topology.Instances.ZMod
public import TauCeti.NumberTheory.NumberField.Global.Ideles.Norm.Basic
public import TauCeti.RingTheory.DedekindDomain.AdicValuation.ValuativeRel

import TauCeti.NumberTheory.LocalField.Topology
import TauCeti.NumberTheory.NumberField.FinitePlace.Basic
import TauCeti.NumberTheory.NumberField.Global.Places.Connected
import TauCeti.RingTheory.RootsOfUnity.Basic

/-!
# Local Quasi-Characters at Finite and Archimedean Places of a Number Field

This module establishes the local modulation structures and complex 1-manifold descriptions of
the quasi-character groups `Ω(F_vˣ)` and `Ω(F_wˣ)` at every finite place `v` and Archimedean
place `w` of a number field `F`.

At a finite place `v : IsDedekindDomain.HeightOneSpectrum (𝓞 F)`, the normalized `v`-adic
absolute value `finitePlaceNorm v : (v.adicCompletion F)ˣ →ₜ* ℝ≥0ˣ` has value group `q_v ^ ℤ`
(`q_v = Ideal.absNorm v.asIdeal > 1`) and compact open kernel `𝒪_vˣ ≃ₜ* (finitePlaceNorm v).ker`,
giving a `DiscreteModulation` and hence a biholomorphism
`QuasiCharacter (v.adicCompletion F)ˣ ≃ₘ^ω (ℂ ⧸ (2πi / log q_v)ℤ) × PontryaginDual (𝒪_vˣ)`.

At an Archimedean place `w : NumberField.InfinitePlace F`, the normalized absolute value
`infinitePlaceNorm w : w.Completionˣ →ₜ* ℝ≥0ˣ` (`‖·‖` for real `w`, `‖·‖ ^ 2` for complex `w`)
admits the continuous section `NumberField.InfinitePlace.completionNormSection w` and has compact
kernel isomorphic to `Multiplicative (ZMod 2)` (equivalently `rootsOfUnity 2 ℝ`) when `w` is real
and to `Circle` when `w` is complex, giving a `RealModulation` and biholomorphisms onto
`ℂ × ZMod 2` (real `w`) and `ℂ × ℤ` (complex `w`).

## Main declarations

* `NumberField.IdelicZeta.QuasiCharSurface.finitePlaceBase`,
  `NumberField.IdelicZeta.QuasiCharSurface.finitePlaceNorm`,
  `NumberField.IdelicZeta.QuasiCharSurface.finitePlaceKerEquivIntegerUnits`,
  `NumberField.IdelicZeta.QuasiCharSurface.finitePlaceModulation`: discrete modulation at a finite
  place `v`.
* `NumberField.IdelicZeta.QuasiCharSurface.finitePlaceQuasiCharBiholomorphOfUniformizer`,
  `NumberField.IdelicZeta.QuasiCharSurface.finitePlaceQuasiCharBiholomorphOfSection`:
  biholomorphic descriptions of `QuasiCharacter (v.adicCompletion F)ˣ`.
* `NumberField.IdelicZeta.QuasiCharSurface.infinitePlaceNorm`,
  `NumberField.IdelicZeta.QuasiCharSurface.realPlaceKerEquiv`,
  `NumberField.IdelicZeta.QuasiCharSurface.realPlaceKerEquivRootsOfUnity`,
  `NumberField.IdelicZeta.QuasiCharSurface.complexPlaceKerEquiv`,
  `NumberField.IdelicZeta.QuasiCharSurface.infinitePlaceModulation`: `ℝ>0`-modulation at an
  infinite place `w`.
* `NumberField.IdelicZeta.QuasiCharSurface.infinitePlaceQuasiCharBiholomorph`,
  `NumberField.IdelicZeta.QuasiCharSurface.realPlaceQuasiCharBiholomorph`,
  `NumberField.IdelicZeta.QuasiCharSurface.complexPlaceQuasiCharBiholomorph`: biholomorphic
  descriptions of `QuasiCharacter w.Completionˣ`.
-/

public section
noncomputable section

open Complex Set Topology Filter IsDedekindDomain NumberField NumberField.InfinitePlace
open scoped Manifold ContDiff NNReal WithZero

namespace NumberField.IdelicZeta.QuasiCharSurface

/-! ### Part 1: Finite places -/

section FinitePlace

variable {F : Type*} [Field F] [NumberField F]

/-- The residue-field cardinality `q_v = Ideal.absNorm v.asIdeal` of a finite place `v`, as a unit
of `ℝ≥0`. -/
def finitePlaceBase (v : HeightOneSpectrum (𝓞 F)) : ℝ≥0ˣ :=
  Units.mk0 (v.asIdeal.absNorm : ℝ≥0) (NumberField.HeightOneSpectrum.absNorm_ne_zero v)

/-- Evaluating `finitePlaceBase v` in `ℝ` gives `v.asIdeal.absNorm`. -/
@[simp]
theorem coe_finitePlaceBase (v : HeightOneSpectrum (𝓞 F)) :
    ((finitePlaceBase v : ℝ≥0) : ℝ) = (v.asIdeal.absNorm : ℝ) := by
  rfl

/-- For every finite place `v`, the residue-field cardinality satisfies `1 < q_v`. -/
theorem one_lt_finitePlaceBase (v : HeightOneSpectrum (𝓞 F)) :
    (1 : ℝ) < ((finitePlaceBase v : ℝ≥0) : ℝ) := by
  rw [coe_finitePlaceBase]
  exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal v

/-- The normalized `v`-adic absolute value on `(v.adicCompletion F)ˣ`, taking values in `ℝ≥0ˣ`. -/
def finitePlaceNorm (v : HeightOneSpectrum (𝓞 F)) : (v.adicCompletion F)ˣ →ₜ* ℝ≥0ˣ where
  toFun u := Units.mk0 ‖(u : v.adicCompletion F)‖₊ (nnNorm_ne_zero_iff.mpr u.ne_zero)
  map_one' := Units.ext <| by simp
  map_mul' u₁ u₂ := Units.ext <| by simp [nnNorm_mul]
  continuous_toFun := Units.isEmbedding_val₀.continuous_iff.mpr <|
    continuous_nnNorm.comp Units.continuous_val

/-- Evaluating `finitePlaceNorm v u` in `ℝ` gives the `v`-adic norm `‖(u : v.adicCompletion F)‖`. -/
@[simp]
theorem coe_finitePlaceNorm_apply (v : HeightOneSpectrum (𝓞 F)) (u : (v.adicCompletion F)ˣ) :
    ((finitePlaceNorm v u : ℝ≥0) : ℝ) = ‖(u : v.adicCompletion F)‖ := by
  rfl

/-- `finitePlaceNorm v u` equals `q_v ^ WithZero.log (Valued.v u)`. -/
theorem finitePlaceNorm_eq_base_zpow (v : HeightOneSpectrum (𝓞 F)) (u : (v.adicCompletion F)ˣ) :
    finitePlaceNorm v u =
      finitePlaceBase v ^ WithZero.log (Valued.v (u : v.adicCompletion F)) := by
  apply Units.ext
  apply NNReal.eq
  rw [coe_finitePlaceNorm_apply, Units.val_zpow_eq_zpow_val, NNReal.coe_zpow, coe_finitePlaceBase]
  exact FinitePlace.norm_adicCompletion_eq_absNorm_zpow v u.ne_zero

/-- A uniformizer `π` (with `Valued.v π = WithZero.exp (-1)`) has norm `q_v⁻¹`. -/
theorem finitePlaceNorm_of_isUniformizer (v : HeightOneSpectrum (𝓞 F))
    {π : (v.adicCompletion F)ˣ} (hπ : Valued.v (π : v.adicCompletion F) = WithZero.exp (-1)) :
    finitePlaceNorm v π = (finitePlaceBase v)⁻¹ := by
  rw [finitePlaceNorm_eq_base_zpow, hπ, WithZero.log_exp, zpow_neg_one]

/-- The image of `finitePlaceNorm v` is the cyclic subgroup generated by `finitePlaceBase v`. -/
theorem range_finitePlaceNorm (v : HeightOneSpectrum (𝓞 F)) :
    (finitePlaceNorm v).toMonoidHom.range = Subgroup.zpowers (finitePlaceBase v) := by
  ext t
  simp only [MonoidHom.mem_range, ContinuousMonoidHom.coe_toMonoidHom, Subgroup.mem_zpowers_iff]
  constructor
  · rintro ⟨u, rfl⟩
    exact ⟨WithZero.log (Valued.v (u : v.adicCompletion F)),
      (finitePlaceNorm_eq_base_zpow v u).symm⟩
  · rintro ⟨n, rfl⟩
    obtain ⟨x, hx⟩ := v.valuedAdicCompletion_surjective F (WithZero.exp n)
    have hx0 : x ≠ 0 := (Valued.v : Valuation (v.adicCompletion F) ℤᵐ⁰).ne_zero_iff.mp (by
      rw [hx]
      exact WithZero.exp_ne_zero)
    refine ⟨Units.mk0 x hx0, ?_⟩
    change finitePlaceNorm v (Units.mk0 x hx0) = finitePlaceBase v ^ n
    rw [finitePlaceNorm_eq_base_zpow]
    simp [hx]

/-- A unit `u` of `F_v` lies in the kernel of `finitePlaceNorm v` iff `Valued.v u = 1`. -/
theorem mem_ker_finitePlaceNorm_iff (v : HeightOneSpectrum (𝓞 F)) {u : (v.adicCompletion F)ˣ} :
    u ∈ (finitePlaceNorm v).ker ↔ Valued.v (u : v.adicCompletion F) = 1 := by
  change finitePlaceNorm v u = 1 ↔ Valued.v (u : v.adicCompletion F) = 1
  rw [finitePlaceNorm_eq_base_zpow]
  have h1 : (1 : ℝ) < ((finitePlaceBase v : ℝ≥0) : ℝ) := one_lt_finitePlaceBase v
  have hv0 : Valued.v (u : v.adicCompletion F) ≠ 0 :=
    (Valued.v : Valuation (v.adicCompletion F) ℤᵐ⁰).ne_zero_iff.mpr u.ne_zero
  constructor
  · intro h
    have hr : (((finitePlaceBase v : ℝ≥0) : ℝ)) ^ WithZero.log (Valued.v (u : v.adicCompletion F)) =
        1 := by
      have := congrArg (fun x : ℝ≥0ˣ ↦ ((x : ℝ≥0) : ℝ)) h
      simpa [Units.val_zpow_eq_zpow_val, NNReal.coe_zpow] using this
    have hlog0 : WithZero.log (Valued.v (u : v.adicCompletion F)) = 0 := by
      have hlog := congrArg Real.log hr
      rw [Real.log_zpow, Real.log_one] at hlog
      have hpos : Real.log ((finitePlaceBase v : ℝ≥0) : ℝ) ≠ 0 := (Real.log_pos h1).ne'
      exact_mod_cast (mul_eq_zero.mp hlog).resolve_right hpos
    rw [← WithZero.exp_log hv0, hlog0, WithZero.exp_zero]
  · intro h
    rw [h, WithZero.log_one, zpow_zero]

/-- The norm-one kernel at a finite place `v` coincides with the depth-zero unit filtration
`U(F_v, 0)`. -/
theorem ker_finitePlaceNorm_eq_unitFiltration_zero (v : HeightOneSpectrum (𝓞 F)) :
    (finitePlaceNorm v).ker = TauCeti.unitFiltration (v.adicCompletion F) 0 := by
  ext u
  rw [mem_ker_finitePlaceNorm_iff, HeightOneSpectrum.mem_unitFiltration_zero_adicCompletion_iff]

/-- The norm-one kernel at a finite place `v` is open in `(v.adicCompletion F)ˣ`. -/
theorem isOpen_ker_finitePlaceNorm (v : HeightOneSpectrum (𝓞 F)) :
    IsOpen ((finitePlaceNorm v).ker : Set (v.adicCompletion F)ˣ) := by
  rw [ker_finitePlaceNorm_eq_unitFiltration_zero]
  exact TauCeti.isOpen_unitFiltration 0

/-- The norm-one kernel at a finite place `v` is compact. -/
theorem compactSpace_ker_finitePlaceNorm (v : HeightOneSpectrum (𝓞 F)) :
    CompactSpace (finitePlaceNorm v).ker :=
  isCompact_iff_compactSpace.mp <| by
    rw [ker_finitePlaceNorm_eq_unitFiltration_zero]
    exact TauCeti.isCompact_unitFiltration 0

/-- The topological group isomorphism identifying the norm-one kernel `(finitePlaceNorm v).ker`
with the unit group `(v.adicCompletionIntegers F)ˣ` of the local ring of integers. -/
def finitePlaceKerEquivIntegerUnits (v : HeightOneSpectrum (𝓞 F)) :
    (finitePlaceNorm v).ker ≃ₜ* (v.adicCompletionIntegers F)ˣ := by
  let _ : CompactSpace (finitePlaceNorm v).ker := compactSpace_ker_finitePlaceNorm v
  let incl : (v.adicCompletionIntegers F)ˣ →ₜ* (v.adicCompletion F)ˣ :=
    ⟨Units.map (v.adicCompletionIntegers F).subtype.toMonoidHom,
      Continuous.units_map _ continuous_subtype_val⟩
  have hmem (u : (v.adicCompletionIntegers F)ˣ) : incl u ∈ (finitePlaceNorm v).ker := by
    rw [mem_ker_finitePlaceNorm_iff]
    have h1 : Valued.v ((u : v.adicCompletionIntegers F) : v.adicCompletion F) ≤ 1 :=
      (HeightOneSpectrum.mem_adicCompletionIntegers (K := F) (v := v)).mp
        (u : v.adicCompletionIntegers F).2
    have h2 : Valued.v (((u⁻¹ : (v.adicCompletionIntegers F)ˣ) : v.adicCompletionIntegers F) :
        v.adicCompletion F) ≤ 1 :=
      (HeightOneSpectrum.mem_adicCompletionIntegers (K := F) (v := v)).mp
        ((u⁻¹ : (v.adicCompletionIntegers F)ˣ) : v.adicCompletionIntegers F).2
    have hmul : Valued.v ((u : v.adicCompletionIntegers F) : v.adicCompletion F) *
        Valued.v (((u⁻¹ : (v.adicCompletionIntegers F)ˣ) : v.adicCompletionIntegers F) :
          v.adicCompletion F) = 1 := by
      rw [← map_mul, ← Subring.coe_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one,
        OneMemClass.coe_one, map_one]
    apply le_antisymm h1
    by_contra hlt
    push Not at hlt
    have hprod_lt : Valued.v ((u : v.adicCompletionIntegers F) : v.adicCompletion F) *
        Valued.v (((u⁻¹ : (v.adicCompletionIntegers F)ˣ) : v.adicCompletionIntegers F) :
          v.adicCompletion F) < 1 :=
      calc Valued.v ((u : v.adicCompletionIntegers F) : v.adicCompletion F) *
            Valued.v (((u⁻¹ : (v.adicCompletionIntegers F)ˣ) : v.adicCompletionIntegers F) :
              v.adicCompletion F)
          ≤ Valued.v ((u : v.adicCompletionIntegers F) : v.adicCompletion F) * 1 :=
            mul_le_mul_of_nonneg_left h2 zero_le
        _ = Valued.v ((u : v.adicCompletionIntegers F) : v.adicCompletion F) := mul_one _
        _ < 1 := hlt
    exact hprod_lt.ne hmul
  let toInt : (finitePlaceNorm v).ker →* (v.adicCompletionIntegers F)ˣ :=
    { toFun := fun u ↦
        let hu1 : Valued.v ((u : (v.adicCompletion F)ˣ) : v.adicCompletion F) = 1 :=
          (mem_ker_finitePlaceNorm_iff v).mp u.2
        let huinv1 : Valued.v (((u : (v.adicCompletion F)ˣ)⁻¹ : (v.adicCompletion F)ˣ) :
            v.adicCompletion F) = 1 := by
          have : (u : (v.adicCompletion F)ˣ)⁻¹ ∈ (finitePlaceNorm v).ker :=
            (finitePlaceNorm v).ker.inv_mem u.2
          exact (mem_ker_finitePlaceNorm_iff v).mp this
        { val := ⟨(u : (v.adicCompletion F)ˣ),
            (HeightOneSpectrum.mem_adicCompletionIntegers (K := F) (v := v)).mpr hu1.le⟩
          inv := ⟨((u : (v.adicCompletion F)ˣ)⁻¹ : (v.adicCompletion F)ˣ),
            (HeightOneSpectrum.mem_adicCompletionIntegers (K := F) (v := v)).mpr huinv1.le⟩
          val_inv := Subtype.ext (Units.mul_inv (u : (v.adicCompletion F)ˣ))
          inv_val := Subtype.ext (Units.inv_mul (u : (v.adicCompletion F)ˣ)) }
      map_one' := Units.ext <| Subtype.ext rfl
      map_mul' := fun _ _ ↦ Units.ext <| Subtype.ext rfl }
  let fromInt : (v.adicCompletionIntegers F)ˣ →* (finitePlaceNorm v).ker :=
    { toFun := fun u ↦ ⟨incl u, hmem u⟩
      map_one' := Subtype.ext (map_one incl)
      map_mul' := fun x y ↦ Subtype.ext (map_mul incl x y) }
  let e : (finitePlaceNorm v).ker ≃* (v.adicCompletionIntegers F)ˣ :=
    { toFun := toInt
      invFun := fromInt
      left_inv := fun u ↦ Subtype.ext <| Units.ext rfl
      right_inv := fun u ↦ Units.ext <| Subtype.ext rfl
      map_mul' := toInt.map_mul }
  have hcont_to : Continuous e := by
    refine Units.continuous_iff.mpr ⟨?_, ?_⟩
    · refine continuous_induced_rng.mpr ?_
      exact Units.continuous_val.comp continuous_subtype_val
    · refine continuous_induced_rng.mpr ?_
      exact (Units.continuous_val.comp continuous_inv).comp continuous_subtype_val
  let hhomeo : (finitePlaceNorm v).ker ≃ₜ (v.adicCompletionIntegers F)ˣ :=
    Continuous.homeoOfEquivCompactToT2 (f := e.toEquiv) hcont_to
  exact ContinuousMulEquiv.mk' hhomeo e.map_mul'

/-- Evaluating `finitePlaceKerEquivIntegerUnits v` preserves the underlying element of
`v.adicCompletion F`. -/
theorem coe_finitePlaceKerEquivIntegerUnits_apply (v : HeightOneSpectrum (𝓞 F))
    (u : (finitePlaceNorm v).ker) :
    (((finitePlaceKerEquivIntegerUnits v u : (v.adicCompletionIntegers F)ˣ) :
      v.adicCompletionIntegers F) : v.adicCompletion F) = (u : (v.adicCompletion F)ˣ) := by
  rfl

/-- Evaluating `(finitePlaceKerEquivIntegerUnits v).symm` preserves the underlying element of
`v.adicCompletion F`. -/
theorem coe_finitePlaceKerEquivIntegerUnits_symm_apply (v : HeightOneSpectrum (𝓞 F))
    (u : (v.adicCompletionIntegers F)ˣ) :
    (((finitePlaceKerEquivIntegerUnits v).symm u : (v.adicCompletion F)ˣ) :
      v.adicCompletion F) = ((u : v.adicCompletionIntegers F) : v.adicCompletion F) := by
  rfl

/-- The local unit group `(v.adicCompletionIntegers F)ˣ` is compact. -/
theorem compactSpace_adicCompletionIntegers_units (v : HeightOneSpectrum (𝓞 F)) :
    CompactSpace (v.adicCompletionIntegers F)ˣ :=
  let _ : CompactSpace (finitePlaceNorm v).ker := compactSpace_ker_finitePlaceNorm v
  (finitePlaceKerEquivIntegerUnits v).toHomeomorph.compactSpace

/-- On an idele concentrated at a finite place `v`, the global idele norm agrees with
`finitePlaceNorm v`. -/
theorem ideleNorm_ofAdicCompletion_eq_finitePlaceNorm (v : HeightOneSpectrum (𝓞 F))
    (u : (v.adicCompletion F)ˣ) :
    TauCeti.GlobalNumberFields.ideleNorm (NumberField.IdeleGroup.ofAdicCompletion (𝓞 F) F v u) =
      finitePlaceNorm v u := by
  apply Units.ext
  apply NNReal.eq
  rw [TauCeti.GlobalNumberFields.coe_ideleNorm_ofAdicCompletion, coe_finitePlaceNorm_apply]

/-- The canonical discrete modulation on `(v.adicCompletion F)ˣ` at a finite place `v`. -/
def finitePlaceModulation (v : HeightOneSpectrum (𝓞 F)) :
    DiscreteModulation (v.adicCompletion F)ˣ where
  norm := finitePlaceNorm v
  base := finitePlaceBase v
  one_lt_base := one_lt_finitePlaceBase v
  range_norm := range_finitePlaceNorm v
  compact_ker := compactSpace_ker_finitePlaceNorm v
  isOpen_ker := isOpen_ker_finitePlaceNorm v

/-- The norm of `finitePlaceModulation v` is `finitePlaceNorm v`. -/
@[simp]
theorem finitePlaceModulation_norm (v : HeightOneSpectrum (𝓞 F)) :
    (finitePlaceModulation v).norm = finitePlaceNorm v := by
  rfl

/-- The base of `finitePlaceModulation v` is `finitePlaceBase v`. -/
@[simp]
theorem finitePlaceModulation_base (v : HeightOneSpectrum (𝓞 F)) :
    (finitePlaceModulation v).base = finitePlaceBase v := by
  rfl

/-- The unit group `(v.adicCompletion F)ˣ` of a `v`-adic completion is second-countable. -/
theorem secondCountableTopology_adicCompletion_units (v : HeightOneSpectrum (𝓞 F)) :
    SecondCountableTopology (v.adicCompletion F)ˣ :=
  Units.isEmbedding_val₀.secondCountableTopology

/-- The Pontryagin dual of the local unit group `(v.adicCompletionIntegers F)ˣ` is countable. -/
theorem countable_pontryaginDual_finitePlaceUnits (v : HeightOneSpectrum (𝓞 F)) :
    Countable (PontryaginDual (v.adicCompletionIntegers F)ˣ) := by
  let _ : CompactSpace (v.adicCompletionIntegers F)ˣ :=
    compactSpace_adicCompletionIntegers_units v
  let _ : SecondCountableTopology (v.adicCompletion F)ˣ :=
    secondCountableTopology_adicCompletion_units v
  let _ : SecondCountableTopology (finitePlaceNorm v).ker :=
    Topology.IsInducing.subtypeVal.secondCountableTopology
  let _ : SecondCountableTopology (v.adicCompletionIntegers F)ˣ :=
    (finitePlaceKerEquivIntegerUnits v).symm.toHomeomorph.isEmbedding.secondCountableTopology
  exact countable_pontryaginDual

/-- The Pontryagin dual isomorphism induced by `finitePlaceKerEquivIntegerUnits v`. -/
private def finitePlacePontryaginDualEquiv (v : HeightOneSpectrum (𝓞 F)) :
    PontryaginDual (finitePlaceNorm v).ker ≃ PontryaginDual (v.adicCompletionIntegers F)ˣ where
  toFun η := PontryaginDual.map
    (ContinuousMonoidHom.toContinuousMonoidHom (finitePlaceKerEquivIntegerUnits v).symm) η
  invFun η := PontryaginDual.map
    (ContinuousMonoidHom.toContinuousMonoidHom (finitePlaceKerEquivIntegerUnits v)) η
  left_inv η := PontryaginDual.ext fun u ↦ by
    change η ((finitePlaceKerEquivIntegerUnits v).symm (finitePlaceKerEquivIntegerUnits v u)) = η u
    rw [ContinuousMulEquiv.symm_apply_apply]
  right_inv η := PontryaginDual.ext fun u ↦ by
    change η (finitePlaceKerEquivIntegerUnits v ((finitePlaceKerEquivIntegerUnits v).symm u)) = η u
    rw [ContinuousMulEquiv.apply_symm_apply]

/-- Fixing a uniformizer `π` at a finite place `v` yields a biholomorphism between
`QuasiCharacter (v.adicCompletion F)ˣ` and
`(ℂ ⧸ periodSubgroup (one_lt_finitePlaceBase v)) × PontryaginDual (v.adicCompletionIntegers F)ˣ`. -/
def finitePlaceQuasiCharBiholomorphOfUniformizer (v : HeightOneSpectrum (𝓞 F))
    (π : (v.adicCompletion F)ˣ) (hπ : Valued.v (π : v.adicCompletion F) = WithZero.exp (-1)) :
    let _ := compactSpace_adicCompletionIntegers_units v
    let _ := (finitePlaceModulation v).chartedSpace
    (QuasiCharacter (v.adicCompletion F)ˣ) ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯
      ((ℂ ⧸ periodSubgroup (one_lt_finitePlaceBase v)) ×
        PontryaginDual (v.adicCompletionIntegers F)ˣ) :=
  let _ : CompactSpace (finitePlaceModulation v).norm.ker :=
    (finitePlaceModulation v).compact_ker
  let _ : CompactSpace (v.adicCompletionIntegers F)ˣ :=
    compactSpace_adicCompletionIntegers_units v
  let _ : ChartedSpace ℂ (QuasiCharacter (v.adicCompletion F)ˣ) :=
    (finitePlaceModulation v).chartedSpace
  ((finitePlaceModulation v).biholomorphPeriodQuotientOfInvGenerator π
    (finitePlaceNorm_of_isUniformizer v hπ)).trans
    (prodDiscreteCongrRight (finitePlacePontryaginDualEquiv v))

/-- The first coordinate of `finitePlaceQuasiCharBiholomorphOfUniformizer v π hπ χ` maps under
`periodQuotientBiholomorph` to `χ π⁻¹`. -/
theorem periodQuotientBiholomorph_finitePlaceQuasiCharBiholomorphOfUniformizer_fst
    (v : HeightOneSpectrum (𝓞 F)) (π : (v.adicCompletion F)ˣ)
    (hπ : Valued.v (π : v.adicCompletion F) = WithZero.exp (-1))
    (χ : QuasiCharacter (v.adicCompletion F)ˣ) :
    let _ := compactSpace_adicCompletionIntegers_units v
    let _ := (finitePlaceModulation v).chartedSpace
    periodQuotientBiholomorph (one_lt_finitePlaceBase v)
      (finitePlaceQuasiCharBiholomorphOfUniformizer v π hπ χ).1 = χ π⁻¹ := by
  let _ : CompactSpace (finitePlaceNorm v).ker := compactSpace_ker_finitePlaceNorm v
  let _ : CompactSpace (v.adicCompletionIntegers F)ˣ := compactSpace_adicCompletionIntegers_units v
  let _ : ChartedSpace ℂ (QuasiCharacter (v.adicCompletion F)ˣ) :=
    (finitePlaceModulation v).chartedSpace
  have h1 := (finitePlaceModulation v).biholomorphPeriodQuotientOfInvGenerator_apply π
    (finitePlaceNorm_of_isUniformizer v hπ) χ
  have h2 : finitePlaceQuasiCharBiholomorphOfUniformizer v π hπ χ =
      (((finitePlaceModulation v).biholomorphPeriodQuotientOfInvGenerator π
          (finitePlaceNorm_of_isUniformizer v hπ) χ).1,
        finitePlacePontryaginDualEquiv v
          ((finitePlaceModulation v).biholomorphPeriodQuotientOfInvGenerator π
            (finitePlaceNorm_of_isUniformizer v hπ) χ).2) :=
    prodDiscreteCongrRight_apply (M := ℂ ⧸ periodSubgroup (one_lt_finitePlaceBase v))
      (finitePlacePontryaginDualEquiv v)
      ((finitePlaceModulation v).biholomorphPeriodQuotientOfInvGenerator π
        (finitePlaceNorm_of_isUniformizer v hπ) χ)
  have hfst : (finitePlaceQuasiCharBiholomorphOfUniformizer v π hπ χ).1 =
      (periodQuotientBiholomorph (one_lt_finitePlaceBase v)).symm (χ π⁻¹) :=
    (congrArg Prod.fst h2).trans (congrArg Prod.fst h1)
  rw [hfst]
  exact (periodQuotientBiholomorph (one_lt_finitePlaceBase v)).apply_symm_apply (χ π⁻¹)

/-- Evaluating the `PontryaginDual 𝒪_vˣ` coordinate of
`finitePlaceQuasiCharBiholomorphOfUniformizer v π hπ χ` at `u : 𝒪_vˣ` recovers `χ u`. -/
theorem coe_finitePlaceQuasiCharBiholomorphOfUniformizer_apply_snd
    (v : HeightOneSpectrum (𝓞 F)) (π : (v.adicCompletion F)ˣ)
    (hπ : Valued.v (π : v.adicCompletion F) = WithZero.exp (-1))
    (χ : QuasiCharacter (v.adicCompletion F)ˣ) (u : (v.adicCompletionIntegers F)ˣ) :
    let _ := compactSpace_adicCompletionIntegers_units v
    let _ := (finitePlaceModulation v).chartedSpace
    (((finitePlaceQuasiCharBiholomorphOfUniformizer v π hπ χ).2 u : Circle) : ℂ) =
      χ ((finitePlaceKerEquivIntegerUnits v).symm u : (v.adicCompletion F)ˣ) := by
  let _ : CompactSpace (finitePlaceNorm v).ker := compactSpace_ker_finitePlaceNorm v
  let _ : CompactSpace (v.adicCompletionIntegers F)ˣ := compactSpace_adicCompletionIntegers_units v
  let _ : ChartedSpace ℂ (QuasiCharacter (v.adicCompletion F)ˣ) :=
    (finitePlaceModulation v).chartedSpace
  have h1 := (finitePlaceModulation v).biholomorphPeriodQuotientOfInvGenerator_apply π
    (finitePlaceNorm_of_isUniformizer v hπ) χ
  have h2 : finitePlaceQuasiCharBiholomorphOfUniformizer v π hπ χ =
      (((finitePlaceModulation v).biholomorphPeriodQuotientOfInvGenerator π
          (finitePlaceNorm_of_isUniformizer v hπ) χ).1,
        finitePlacePontryaginDualEquiv v
          ((finitePlaceModulation v).biholomorphPeriodQuotientOfInvGenerator π
            (finitePlaceNorm_of_isUniformizer v hπ) χ).2) :=
    prodDiscreteCongrRight_apply (M := ℂ ⧸ periodSubgroup (one_lt_finitePlaceBase v))
      (finitePlacePontryaginDualEquiv v)
      ((finitePlaceModulation v).biholomorphPeriodQuotientOfInvGenerator π
        (finitePlaceNorm_of_isUniformizer v hπ) χ)
  have hsnd : (finitePlaceQuasiCharBiholomorphOfUniformizer v π hπ χ).2 =
      finitePlacePontryaginDualEquiv v ((finitePlaceModulation v).restrictKer χ) :=
    (congrArg Prod.snd h2).trans (congrArg (fun p ↦ finitePlacePontryaginDualEquiv v p.2) h1)
  rw [hsnd]
  exact (finitePlaceModulation v).coe_restrictKer_apply χ
    ((finitePlaceKerEquivIntegerUnits v).symm u)

/-- Evaluating `(finitePlaceQuasiCharBiholomorphOfUniformizer v π hπ).symm` at `([s], 1)` gives
the unramified local norm-power character `(finitePlaceModulation v).normPow s`. -/
theorem finitePlaceQuasiCharBiholomorphOfUniformizer_symm_apply_one
    (v : HeightOneSpectrum (𝓞 F)) (π : (v.adicCompletion F)ˣ)
    (hπ : Valued.v (π : v.adicCompletion F) = WithZero.exp (-1)) (s : ℂ) :
    let _ := compactSpace_adicCompletionIntegers_units v
    let _ := (finitePlaceModulation v).chartedSpace
    (finitePlaceQuasiCharBiholomorphOfUniformizer v π hπ).symm (QuotientAddGroup.mk s, 1) =
      (finitePlaceModulation v).normPow s := by
  let _ : CompactSpace (finitePlaceModulation v).norm.ker := (finitePlaceModulation v).compact_ker
  let _ : CompactSpace (finitePlaceNorm v).ker := compactSpace_ker_finitePlaceNorm v
  let _ : CompactSpace (v.adicCompletionIntegers F)ˣ := compactSpace_adicCompletionIntegers_units v
  let _ : ChartedSpace ℂ (QuasiCharacter (v.adicCompletion F)ˣ) :=
    (finitePlaceModulation v).chartedSpace
  apply (finitePlaceQuasiCharBiholomorphOfUniformizer v π hπ).injective
  rw [Diffeomorph.coe_toEquiv]
  change finitePlaceQuasiCharBiholomorphOfUniformizer v π hπ
      ((finitePlaceQuasiCharBiholomorphOfUniformizer v π hπ).symm (QuotientAddGroup.mk s, 1)) = _
  rw [Diffeomorph.apply_symm_apply]
  have h1 : (finitePlaceModulation v).biholomorphPeriodQuotientOfInvGenerator π
      (finitePlaceNorm_of_isUniformizer v hπ) ((finitePlaceModulation v).normPow s) =
      (QuotientAddGroup.mk s, 1) := by
    have hsymm := (finitePlaceModulation v).biholomorphPeriodQuotientOfInvGenerator_symm_apply_one π
      (finitePlaceNorm_of_isUniformizer v hπ) s
    exact (congrArg ((finitePlaceModulation v).biholomorphPeriodQuotientOfInvGenerator π
        (finitePlaceNorm_of_isUniformizer v hπ)) hsymm.symm).trans
      (((finitePlaceModulation v).biholomorphPeriodQuotientOfInvGenerator π
        (finitePlaceNorm_of_isUniformizer v hπ)).apply_symm_apply (QuotientAddGroup.mk s, 1))
  have h2 : finitePlaceQuasiCharBiholomorphOfUniformizer v π hπ
        ((finitePlaceModulation v).normPow s) =
      (((finitePlaceModulation v).biholomorphPeriodQuotientOfInvGenerator π
          (finitePlaceNorm_of_isUniformizer v hπ) ((finitePlaceModulation v).normPow s)).1,
        finitePlacePontryaginDualEquiv v
          ((finitePlaceModulation v).biholomorphPeriodQuotientOfInvGenerator π
            (finitePlaceNorm_of_isUniformizer v hπ) ((finitePlaceModulation v).normPow s)).2) :=
    prodDiscreteCongrRight_apply (M := ℂ ⧸ periodSubgroup (one_lt_finitePlaceBase v))
      (finitePlacePontryaginDualEquiv v)
      ((finitePlaceModulation v).biholomorphPeriodQuotientOfInvGenerator π
        (finitePlaceNorm_of_isUniformizer v hπ) ((finitePlaceModulation v).normPow s))
  rw [h2, h1]
  exact Prod.ext rfl (PontryaginDual.ext fun _ ↦ rfl)

/-- Fixing a continuous homomorphic section `τ` of `finitePlaceNorm v` on its value group
`Subgroup.zpowers (finitePlaceBase v)` and a quasi-character `χ₀` of the value group yields a
biholomorphism between `QuasiCharacter (v.adicCompletion F)ˣ` and
`(ℂ ⧸ periodSubgroup (one_lt_finitePlaceBase v)) × PontryaginDual (v.adicCompletionIntegers F)ˣ`. -/
def finitePlaceQuasiCharBiholomorphOfSection (v : HeightOneSpectrum (𝓞 F))
    (τ : Subgroup.zpowers (finitePlaceBase v) →ₜ* (v.adicCompletion F)ˣ)
    (hτ : ∀ x : Subgroup.zpowers (finitePlaceBase v), finitePlaceNorm v (τ x) = x.1)
    (χ₀ : QuasiCharacter (Subgroup.zpowers (finitePlaceBase v))) :
    let _ := compactSpace_adicCompletionIntegers_units v
    let _ := (finitePlaceModulation v).chartedSpace
    (QuasiCharacter (v.adicCompletion F)ˣ) ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯
      ((ℂ ⧸ periodSubgroup (one_lt_finitePlaceBase v)) ×
        PontryaginDual (v.adicCompletionIntegers F)ˣ) :=
  let _ : CompactSpace (finitePlaceModulation v).norm.ker :=
    (finitePlaceModulation v).compact_ker
  let _ : CompactSpace (v.adicCompletionIntegers F)ˣ :=
    compactSpace_adicCompletionIntegers_units v
  let _ : ChartedSpace ℂ (QuasiCharacter (v.adicCompletion F)ˣ) :=
    (finitePlaceModulation v).chartedSpace
  ((finitePlaceModulation v).biholomorphPeriodQuotientOfSection τ hτ χ₀).trans
    (prodDiscreteCongrRight (finitePlacePontryaginDualEquiv v))

/-- The first coordinate of `finitePlaceQuasiCharBiholomorphOfSection v τ hτ χ₀ χ` maps under
`periodQuotientBiholomorph` to `(χ₀ q_v)⁻¹ * χ (τ q_v)`. -/
theorem periodQuotientBiholomorph_finitePlaceQuasiCharBiholomorphOfSection_fst
    (v : HeightOneSpectrum (𝓞 F))
    (τ : Subgroup.zpowers (finitePlaceBase v) →ₜ* (v.adicCompletion F)ˣ)
    (hτ : ∀ x : Subgroup.zpowers (finitePlaceBase v), finitePlaceNorm v (τ x) = x.1)
    (χ₀ : QuasiCharacter (Subgroup.zpowers (finitePlaceBase v)))
    (χ : QuasiCharacter (v.adicCompletion F)ˣ) :
    let _ := compactSpace_adicCompletionIntegers_units v
    let _ := (finitePlaceModulation v).chartedSpace
    periodQuotientBiholomorph (one_lt_finitePlaceBase v)
      (finitePlaceQuasiCharBiholomorphOfSection v τ hτ χ₀ χ).1 =
      (χ₀ ⟨finitePlaceBase v, Subgroup.mem_zpowers (finitePlaceBase v)⟩)⁻¹ *
        χ (τ ⟨finitePlaceBase v, Subgroup.mem_zpowers (finitePlaceBase v)⟩) := by
  let _ : CompactSpace (finitePlaceNorm v).ker := compactSpace_ker_finitePlaceNorm v
  let _ : CompactSpace (v.adicCompletionIntegers F)ˣ := compactSpace_adicCompletionIntegers_units v
  let _ : ChartedSpace ℂ (QuasiCharacter (v.adicCompletion F)ˣ) :=
    (finitePlaceModulation v).chartedSpace
  have h1 := (finitePlaceModulation v).biholomorphPeriodQuotientOfSection_apply τ hτ χ₀ χ
  have h2 : finitePlaceQuasiCharBiholomorphOfSection v τ hτ χ₀ χ =
      (((finitePlaceModulation v).biholomorphPeriodQuotientOfSection τ hτ χ₀ χ).1,
        finitePlacePontryaginDualEquiv v
          ((finitePlaceModulation v).biholomorphPeriodQuotientOfSection τ hτ χ₀ χ).2) :=
    prodDiscreteCongrRight_apply (M := ℂ ⧸ periodSubgroup (one_lt_finitePlaceBase v))
      (finitePlacePontryaginDualEquiv v)
      ((finitePlaceModulation v).biholomorphPeriodQuotientOfSection τ hτ χ₀ χ)
  have hfst : (finitePlaceQuasiCharBiholomorphOfSection v τ hτ χ₀ χ).1 =
      (periodQuotientBiholomorph (one_lt_finitePlaceBase v)).symm
        ((χ₀ ⟨finitePlaceBase v, Subgroup.mem_zpowers (finitePlaceBase v)⟩)⁻¹ *
          χ (τ ⟨finitePlaceBase v, Subgroup.mem_zpowers (finitePlaceBase v)⟩)) :=
    (congrArg Prod.fst h2).trans (congrArg Prod.fst h1)
  rw [hfst]
  exact (periodQuotientBiholomorph (one_lt_finitePlaceBase v)).apply_symm_apply _

/-- Evaluating the `PontryaginDual 𝒪_vˣ` coordinate of
`finitePlaceQuasiCharBiholomorphOfSection v τ hτ χ₀ χ` at `u : 𝒪_vˣ` recovers `χ u`. -/
theorem coe_finitePlaceQuasiCharBiholomorphOfSection_apply_snd
    (v : HeightOneSpectrum (𝓞 F))
    (τ : Subgroup.zpowers (finitePlaceBase v) →ₜ* (v.adicCompletion F)ˣ)
    (hτ : ∀ x : Subgroup.zpowers (finitePlaceBase v), finitePlaceNorm v (τ x) = x.1)
    (χ₀ : QuasiCharacter (Subgroup.zpowers (finitePlaceBase v)))
    (χ : QuasiCharacter (v.adicCompletion F)ˣ) (u : (v.adicCompletionIntegers F)ˣ) :
    let _ := compactSpace_adicCompletionIntegers_units v
    let _ := (finitePlaceModulation v).chartedSpace
    (((finitePlaceQuasiCharBiholomorphOfSection v τ hτ χ₀ χ).2 u : Circle) : ℂ) =
      χ ((finitePlaceKerEquivIntegerUnits v).symm u : (v.adicCompletion F)ˣ) := by
  let _ : CompactSpace (finitePlaceNorm v).ker := compactSpace_ker_finitePlaceNorm v
  let _ : CompactSpace (v.adicCompletionIntegers F)ˣ := compactSpace_adicCompletionIntegers_units v
  let _ : ChartedSpace ℂ (QuasiCharacter (v.adicCompletion F)ˣ) :=
    (finitePlaceModulation v).chartedSpace
  have h1 := (finitePlaceModulation v).biholomorphPeriodQuotientOfSection_apply τ hτ χ₀ χ
  have h2 : finitePlaceQuasiCharBiholomorphOfSection v τ hτ χ₀ χ =
      (((finitePlaceModulation v).biholomorphPeriodQuotientOfSection τ hτ χ₀ χ).1,
        finitePlacePontryaginDualEquiv v
          ((finitePlaceModulation v).biholomorphPeriodQuotientOfSection τ hτ χ₀ χ).2) :=
    prodDiscreteCongrRight_apply (M := ℂ ⧸ periodSubgroup (one_lt_finitePlaceBase v))
      (finitePlacePontryaginDualEquiv v)
      ((finitePlaceModulation v).biholomorphPeriodQuotientOfSection τ hτ χ₀ χ)
  have hsnd : (finitePlaceQuasiCharBiholomorphOfSection v τ hτ χ₀ χ).2 =
      finitePlacePontryaginDualEquiv v ((finitePlaceModulation v).restrictKer χ) :=
    (congrArg Prod.snd h2).trans (congrArg (fun p ↦ finitePlacePontryaginDualEquiv v p.2) h1)
  rw [hsnd]
  exact (finitePlaceModulation v).coe_restrictKer_apply χ
    ((finitePlaceKerEquivIntegerUnits v).symm u)

/-- Evaluating `(finitePlaceQuasiCharBiholomorphOfSection v τ hτ χ₀).symm` at `([s], 1)` gives
`(finitePlaceModulation v).zpowChar (χ₀ q_v) * (finitePlaceModulation v).normPow s`. -/
theorem finitePlaceQuasiCharBiholomorphOfSection_symm_apply_one
    (v : HeightOneSpectrum (𝓞 F))
    (τ : Subgroup.zpowers (finitePlaceBase v) →ₜ* (v.adicCompletion F)ˣ)
    (hτ : ∀ x : Subgroup.zpowers (finitePlaceBase v), finitePlaceNorm v (τ x) = x.1)
    (χ₀ : QuasiCharacter (Subgroup.zpowers (finitePlaceBase v))) (s : ℂ) :
    let _ := compactSpace_adicCompletionIntegers_units v
    let _ := (finitePlaceModulation v).chartedSpace
    (finitePlaceQuasiCharBiholomorphOfSection v τ hτ χ₀).symm (QuotientAddGroup.mk s, 1) =
      (finitePlaceModulation v).zpowChar
          (χ₀ ⟨finitePlaceBase v, Subgroup.mem_zpowers (finitePlaceBase v)⟩) *
        (finitePlaceModulation v).normPow s := by
  let _ : CompactSpace (finitePlaceModulation v).norm.ker := (finitePlaceModulation v).compact_ker
  let _ : CompactSpace (finitePlaceNorm v).ker := compactSpace_ker_finitePlaceNorm v
  let _ : CompactSpace (v.adicCompletionIntegers F)ˣ := compactSpace_adicCompletionIntegers_units v
  let _ : ChartedSpace ℂ (QuasiCharacter (v.adicCompletion F)ˣ) :=
    (finitePlaceModulation v).chartedSpace
  apply (finitePlaceQuasiCharBiholomorphOfSection v τ hτ χ₀).injective
  rw [Diffeomorph.coe_toEquiv]
  change finitePlaceQuasiCharBiholomorphOfSection v τ hτ χ₀
      ((finitePlaceQuasiCharBiholomorphOfSection v τ hτ χ₀).symm (QuotientAddGroup.mk s, 1)) = _
  rw [Diffeomorph.apply_symm_apply]
  let χs := (finitePlaceModulation v).zpowChar
      (χ₀ ⟨finitePlaceBase v, Subgroup.mem_zpowers (finitePlaceBase v)⟩) *
    (finitePlaceModulation v).normPow s
  have h1 : (finitePlaceModulation v).biholomorphPeriodQuotientOfSection τ hτ χ₀ χs =
      (QuotientAddGroup.mk s, 1) := by
    have hsymm := (finitePlaceModulation v).biholomorphPeriodQuotientOfSection_symm_apply_one τ
      hτ χ₀ s
    exact (congrArg ((finitePlaceModulation v).biholomorphPeriodQuotientOfSection τ hτ χ₀)
        hsymm.symm).trans
      (((finitePlaceModulation v).biholomorphPeriodQuotientOfSection τ hτ χ₀).apply_symm_apply
        (QuotientAddGroup.mk s, 1))
  have h2 : finitePlaceQuasiCharBiholomorphOfSection v τ hτ χ₀ χs =
      (((finitePlaceModulation v).biholomorphPeriodQuotientOfSection τ hτ χ₀ χs).1,
        finitePlacePontryaginDualEquiv v
          ((finitePlaceModulation v).biholomorphPeriodQuotientOfSection τ hτ χ₀ χs).2) :=
    prodDiscreteCongrRight_apply (M := ℂ ⧸ periodSubgroup (one_lt_finitePlaceBase v))
      (finitePlacePontryaginDualEquiv v)
      ((finitePlaceModulation v).biholomorphPeriodQuotientOfSection τ hτ χ₀ χs)
  change (QuotientAddGroup.mk s, 1) = finitePlaceQuasiCharBiholomorphOfSection v τ hτ χ₀ χs
  rw [h2, h1]
  exact Prod.ext rfl (PontryaginDual.ext fun _ ↦ rfl)

end FinitePlace

/-! ### Part 2: Archimedean (infinite) places -/

section InfinitePlace

variable {F : Type*} [Field F]

/-- The normalized absolute value on `w.Completionˣ` at an infinite place `w`: `‖u‖` for real `w`
and `‖u‖ ^ 2` for complex `w`, as a continuous homomorphism `w.Completionˣ →ₜ* ℝ≥0ˣ`. -/
def infinitePlaceNorm (w : NumberField.InfinitePlace F) : w.Completionˣ →ₜ* ℝ≥0ˣ where
  toFun u := Units.mk0 (‖(u : w.Completion)‖₊ ^ w.mult)
    (pow_ne_zero w.mult (nnNorm_ne_zero_iff.mpr u.ne_zero))
  map_one' := Units.ext <| by simp
  map_mul' u₁ u₂ := Units.ext <| by simp [nnNorm_mul, mul_pow]
  continuous_toFun := Units.isEmbedding_val₀.continuous_iff.mpr <|
    (continuous_nnNorm.comp Units.continuous_val).pow w.mult

/-- Evaluating `infinitePlaceNorm w u` in `ℝ` gives `completionNormalizedAbsValue w u`. -/
@[simp]
theorem coe_infinitePlaceNorm_apply (w : NumberField.InfinitePlace F) (u : w.Completionˣ) :
    ((infinitePlaceNorm w u : ℝ≥0) : ℝ) =
      NumberField.InfinitePlace.completionNormalizedAbsValue w u := by
  rw [completionNormalizedAbsValue_apply]
  change ((‖(u : w.Completion)‖₊ ^ w.mult : ℝ≥0) : ℝ) = ‖(u : w.Completion)‖ ^ w.mult
  simp

/-- At a real place `w`, `infinitePlaceNorm w u` is the ordinary absolute value `‖u‖`. -/
theorem coe_infinitePlaceNorm_of_isReal {w : NumberField.InfinitePlace F} (hw : w.IsReal)
    (u : w.Completionˣ) :
    ((infinitePlaceNorm w u : ℝ≥0) : ℝ) = ‖(u : w.Completion)‖ := by
  rw [coe_infinitePlaceNorm_apply, completionNormalizedAbsValue_of_isReal w hw]

/-- At a complex place `w`, `infinitePlaceNorm w u` is `‖u‖ ^ 2`. -/
theorem coe_infinitePlaceNorm_of_isComplex {w : NumberField.InfinitePlace F} (hw : w.IsComplex)
    (u : w.Completionˣ) :
    ((infinitePlaceNorm w u : ℝ≥0) : ℝ) = ‖(u : w.Completion)‖ ^ 2 := by
  rw [coe_infinitePlaceNorm_apply, completionNormalizedAbsValue_of_isComplex w hw]

/-- `completionNormSection w` is a right inverse to `infinitePlaceNorm w`. -/
@[simp]
theorem infinitePlaceNorm_completionNormSection (w : NumberField.InfinitePlace F) (t : ℝ≥0ˣ) :
    infinitePlaceNorm w (NumberField.InfinitePlace.completionNormSection w t) = t := by
  apply Units.ext
  apply NNReal.eq
  rw [coe_infinitePlaceNorm_apply, completionNormalizedAbsValue_completionNormSection]

/-- A unit `u` of `w.Completion` lies in the kernel of `infinitePlaceNorm w` iff `‖u‖ = 1`. -/
theorem mem_ker_infinitePlaceNorm_iff (w : NumberField.InfinitePlace F) {u : w.Completionˣ} :
    u ∈ (infinitePlaceNorm w).ker ↔ ‖(u : w.Completion)‖ = 1 := by
  change infinitePlaceNorm w u = 1 ↔ ‖(u : w.Completion)‖ = 1
  rw [Units.ext_iff, ← NNReal.coe_inj, Units.val_one, NNReal.coe_one,
    coe_infinitePlaceNorm_apply, completionNormalizedAbsValue_apply]
  exact pow_eq_one_iff_of_nonneg (norm_nonneg _) (InfinitePlace.mult_ne_zero (w := w))

/-- On an idele concentrated at an infinite place `w`, the global idele norm agrees with
`infinitePlaceNorm w`. -/
theorem ideleNorm_ofCompletion_eq_infinitePlaceNorm [NumberField F]
    (w : NumberField.InfinitePlace F) (u : w.Completionˣ) :
    TauCeti.GlobalNumberFields.ideleNorm (NumberField.IdeleGroup.ofCompletion (𝓞 F) F w u) =
      infinitePlaceNorm w u := by
  apply Units.ext
  apply NNReal.eq
  rw [TauCeti.GlobalNumberFields.coe_ideleNorm_ofCompletion, coe_infinitePlaceNorm_apply]

/-- At a real place `w`, the norm-one kernel `(infinitePlaceNorm w).ker` is topologically
isomorphic to `rootsOfUnity 2 ℝ`. -/
def realPlaceKerEquivRootsOfUnity {w : NumberField.InfinitePlace F} (hw : w.IsReal) :
    (infinitePlaceNorm w).ker ≃ₜ* rootsOfUnity 2 ℝ := by
  let f : w.Completion ≃ₜ* ℝ := Completion.continuousMulEquivRealOfIsReal hw
  let fu : w.Completionˣ ≃ₜ* ℝˣ := Units.mapContinuousMulEquiv f
  have hfu_coe (u : w.Completionˣ) : (fu u : ℝ) = Completion.extensionEmbeddingOfIsReal hw u := by
    change f (u : w.Completion) = _
    exact Completion.continuousMulEquivRealOfIsReal_apply hw (u : w.Completion)
  have hnorm_fu (u : w.Completionˣ) : |(fu u : ℝ)| = ‖(u : w.Completion)‖ := by
    rw [hfu_coe, ← Real.norm_eq_abs,
      (Completion.isometry_extensionEmbeddingOfIsReal hw).norm_map_of_map_zero (map_zero _)]
  have hmem_to (u : (infinitePlaceNorm w).ker) : fu u ∈ rootsOfUnity 2 ℝ := by
    rw [mem_rootsOfUnity']
    have habs : |(fu (u : w.Completionˣ) : ℝ)| = 1 :=
      (hnorm_fu u).trans ((mem_ker_infinitePlaceNorm_iff w).mp u.2)
    rw [← sq_abs, habs, one_pow]
  have hmem_inv (ζ : rootsOfUnity 2 ℝ) : fu.symm ζ ∈ (infinitePlaceNorm w).ker := by
    rw [mem_ker_infinitePlaceNorm_iff]
    have hsq : ((ζ : ℝˣ) : ℝ) ^ 2 = 1 := (mem_rootsOfUnity' 2 _).mp ζ.2
    have habs : |((ζ : ℝˣ) : ℝ)| = 1 := by
      have := sq_abs ((ζ : ℝˣ) : ℝ)
      nlinarith [abs_nonneg ((ζ : ℝˣ) : ℝ)]
    have hnorm := hnorm_fu (fu.symm ζ)
    rw [ContinuousMulEquiv.apply_symm_apply] at hnorm
    exact hnorm.symm.trans habs
  exact
    { toFun := fun u ↦ ⟨fu u, hmem_to u⟩
      invFun := fun ζ ↦ ⟨fu.symm ζ, hmem_inv ζ⟩
      left_inv := fun u ↦ Subtype.ext (fu.symm_apply_apply u)
      right_inv := fun ζ ↦ Subtype.ext (fu.apply_symm_apply ζ)
      map_mul' := fun _ _ ↦ Subtype.ext (fu.map_mul _ _)
      continuous_toFun := (fu.continuous.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (fu.symm.continuous.comp continuous_subtype_val).subtype_mk _ }

/-- Every element of `ZMod 2` is `0` or `1`. -/
private theorem zmod_two_eq_zero_or_one (a : ZMod 2) : a = 0 ∨ a = 1 := by
  fin_cases a
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- The topological group isomorphism `rootsOfUnity 2 ℝ ≃ₜ* Multiplicative (ZMod 2)`. -/
private def rootsOfUnityTwoRealEquivZModTwo : rootsOfUnity 2 ℝ ≃ₜ* Multiplicative (ZMod 2) := by
  let m1 : rootsOfUnity 2 ℝ := TauCeti.negOneRootsOfUnity
  have hm1_ne : m1 ≠ 1 := TauCeti.negOneRootsOfUnity_ne_one (by norm_num)
  have hm1_sq : m1 * m1 = 1 := Subtype.ext <| Units.ext <| by
    rw [Subgroup.coe_mul, Units.val_mul, TauCeti.coe_negOneRootsOfUnity, Units.val_neg,
      Units.val_one, OneMemClass.coe_one, Units.val_one]
    norm_num
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  let e : Multiplicative (ZMod 2) ≃* rootsOfUnity 2 ℝ :=
    { toFun := fun x ↦ if x.toAdd = 0 then 1 else m1
      invFun := fun ζ ↦ if ζ = 1 then .ofAdd (0 : ZMod 2) else .ofAdd (1 : ZMod 2)
      left_inv := fun x ↦ by
        rcases zmod_two_eq_zero_or_one x.toAdd with h0 | h1
        · dsimp only
          rw [ite_eq_left h0, ite_eq_left rfl]
          exact Multiplicative.toAdd.injective (by simp [h0])
        · have hne : x.toAdd ≠ 0 := by rw [h1]; exact h10
          dsimp only
          rw [ite_eq_right hne, ite_eq_right hm1_ne]
          exact Multiplicative.toAdd.injective (by simp [h1])
      right_inv := fun ζ ↦ by
        rcases rootsOfUnity.eq_one_or_eq_negOneRootsOfUnity ζ with rfl | rfl
        · simp
        · dsimp only
          rw [ite_eq_right hm1_ne, toAdd_ofAdd, ite_eq_right h10]
      map_mul' := fun x y ↦ by
        rcases zmod_two_eq_zero_or_one x.toAdd with hx | hx <;>
        rcases zmod_two_eq_zero_or_one y.toAdd with hy | hy
        · have hxy : (x * y).toAdd = 0 := by rw [toAdd_mul, hx, hy, add_zero]
          rw [ite_eq_left hxy, ite_eq_left hx, ite_eq_left hy, mul_one]
        · have hxy : (x * y).toAdd = 1 := by rw [toAdd_mul, hx, hy, zero_add]
          rw [ite_eq_right (hxy ▸ h10), ite_eq_left hx, ite_eq_right (hy ▸ h10), one_mul]
        · have hxy : (x * y).toAdd = 1 := by rw [toAdd_mul, hx, hy, add_zero]
          rw [ite_eq_right (hxy ▸ h10), ite_eq_right (hx ▸ h10), ite_eq_left hy, mul_one]
        · have hxy : (x * y).toAdd = 0 := by
            rw [toAdd_mul, hx, hy]
            decide
          rw [ite_eq_left hxy, ite_eq_right (hx ▸ h10), ite_eq_right (hy ▸ h10), hm1_sq] }
  exact
    { toMulEquiv := e.symm
      continuous_toFun := continuous_of_discreteTopology
      continuous_invFun := continuous_of_discreteTopology }

/-- At a real place `w`, the norm-one kernel `(infinitePlaceNorm w).ker` is topologically
isomorphic to `Multiplicative (ZMod 2)`. -/
def realPlaceKerEquiv {w : NumberField.InfinitePlace F} (hw : w.IsReal) :
    (infinitePlaceNorm w).ker ≃ₜ* Multiplicative (ZMod 2) :=
  (realPlaceKerEquivRootsOfUnity hw).trans rootsOfUnityTwoRealEquivZModTwo

/-- At a real place `w`, the norm-one kernel `(infinitePlaceNorm w).ker` has cardinality `2`. -/
theorem natCard_realPlaceKer {w : NumberField.InfinitePlace F} (hw : w.IsReal) :
    Nat.card (infinitePlaceNorm w).ker = 2 := by
  rw [Nat.card_congr (realPlaceKerEquiv hw).toEquiv, Nat.card_congr Multiplicative.toAdd,
    Nat.card_zmod]

/-- At a complex place `w`, the norm-one kernel `(infinitePlaceNorm w).ker` is topologically
isomorphic to `Circle`. -/
def complexPlaceKerEquiv {w : NumberField.InfinitePlace F} (hw : w.IsComplex) :
    (infinitePlaceNorm w).ker ≃ₜ* Circle := by
  let f : w.Completion ≃ₜ* ℂ := Completion.continuousMulEquivComplexOfIsComplex hw
  have hnorm_f (x : w.Completion) : ‖f x‖ = ‖x‖ := by
    rw [Completion.continuousMulEquivComplexOfIsComplex_apply hw]
    exact (Completion.isometry_extensionEmbedding w).norm_map_of_map_zero (map_zero _) x
  have hmem_to (u : (infinitePlaceNorm w).ker) :
      f (u : w.Completionˣ) ∈ Metric.sphere (0 : ℂ) 1 := by
    rw [mem_sphere_zero_iff_norm, hnorm_f]
    exact (mem_ker_infinitePlaceNorm_iff w).mp u.2
  have hinv_ne (z : Circle) : f.symm (z : ℂ) ≠ 0 := by
    intro h0
    have h1 := congrArg f h0
    rw [f.apply_symm_apply] at h1
    have hf0 : f 0 = 0 := by
      rw [Completion.continuousMulEquivComplexOfIsComplex_apply hw, map_zero]
    rw [hf0] at h1
    exact z.coe_ne_zero h1
  let invUnit : Circle → w.Completionˣ := fun z ↦ Units.mk0 (f.symm (z : ℂ)) (hinv_ne z)
  have hmem_inv (z : Circle) : invUnit z ∈ (infinitePlaceNorm w).ker := by
    rw [mem_ker_infinitePlaceNorm_iff]
    change ‖f.symm (z : ℂ)‖ = 1
    rw [Completion.norm_continuousMulEquivComplexOfIsComplex_symm hw, Circle.norm_coe]
  exact
    { toFun := fun u ↦ ⟨f (u : w.Completionˣ), hmem_to u⟩
      invFun := fun z ↦ ⟨invUnit z, hmem_inv z⟩
      left_inv := fun u ↦ Subtype.ext <| Units.ext <| by
        change f.symm (f (u : w.Completionˣ)) = (u : w.Completionˣ)
        exact f.symm_apply_apply _
      right_inv := fun z ↦ Subtype.ext <| by
        change f (f.symm (z : ℂ)) = (z : ℂ)
        exact f.apply_symm_apply _
      map_mul' := fun _ _ ↦ Subtype.ext (f.map_mul _ _)
      continuous_toFun :=
        (f.continuous.comp (Units.continuous_val.comp continuous_subtype_val)).subtype_mk _
      continuous_invFun := by
        refine Continuous.subtype_mk ?_ _
        refine Units.isEmbedding_val₀.continuous_iff.mpr ?_
        exact f.symm.continuous.comp continuous_subtype_val }

/-- The norm-one kernel `(infinitePlaceNorm w).ker` is compact at every infinite place `w`. -/
theorem compactSpace_ker_infinitePlaceNorm (w : NumberField.InfinitePlace F) :
    CompactSpace (infinitePlaceNorm w).ker := by
  rcases w.isReal_or_isComplex with hw | hw
  · exact (realPlaceKerEquiv hw).symm.toHomeomorph.compactSpace
  · exact (complexPlaceKerEquiv hw).symm.toHomeomorph.compactSpace

/-- The unit group `w.Completionˣ` of an archimedean completion is second-countable. -/
theorem secondCountableTopology_infinitePlace_completion_units (w : NumberField.InfinitePlace F) :
    SecondCountableTopology w.Completionˣ := by
  have hcomp : SecondCountableTopology w.Completion := by
    rcases w.isReal_or_isComplex with hw | hw
    · exact (Completion.isometryEquivRealOfIsReal
        hw).toHomeomorph.isEmbedding.secondCountableTopology
    · exact (Completion.isometryEquivComplexOfIsComplex
        hw).toHomeomorph.isEmbedding.secondCountableTopology
  exact Units.isEmbedding_val₀.secondCountableTopology

/-- The canonical `ℝ>0`-modulation on `w.Completionˣ` at an infinite place `w`. -/
def infinitePlaceModulation (w : NumberField.InfinitePlace F) :
    RealModulation w.Completionˣ where
  norm := infinitePlaceNorm w
  compact_ker := compactSpace_ker_infinitePlaceNorm w
  exists_section := ⟨completionNormSection w, infinitePlaceNorm_completionNormSection w⟩

/-- The norm of `infinitePlaceModulation w` is `infinitePlaceNorm w`. -/
@[simp]
theorem infinitePlaceModulation_norm (w : NumberField.InfinitePlace F) :
    (infinitePlaceModulation w).norm = infinitePlaceNorm w := by
  rfl

/-- The canonical biholomorphism `QuasiCharacter w.Completionˣ ≃ₘ^ω ℂ × PontryaginDual (ker |·|_w)`
induced by `completionNormSection w`. -/
def infinitePlaceQuasiCharBiholomorph (w : NumberField.InfinitePlace F) :
    let _ := compactSpace_ker_infinitePlaceNorm w
    let _ := (infinitePlaceModulation w).chartedSpace
    (QuasiCharacter w.Completionˣ) ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯
      (ℂ × PontryaginDual (infinitePlaceNorm w).ker) :=
  let _ : CompactSpace (infinitePlaceNorm w).ker := compactSpace_ker_infinitePlaceNorm w
  let _ : ChartedSpace ℂ (QuasiCharacter w.Completionˣ) := (infinitePlaceModulation w).chartedSpace
  (infinitePlaceModulation w).biholomorphOfSection
    (completionNormSection w) (infinitePlaceNorm_completionNormSection w)

/-- The bijection `PontryaginDual (Multiplicative (ZMod 2)) ≃ ZMod 2` sending a character to `0`
if it is trivial at `1` and to `1` if it sends `1` to `-1`. -/
private def pontryaginDualZModTwoEquiv : PontryaginDual (Multiplicative (ZMod 2)) ≃ ZMod 2 := by
  classical
  let negOne : Circle := ⟨-1, mem_sphere_zero_iff_norm.mpr (by simp)⟩
  have hnegOne_ne : negOne ≠ 1 := by
    intro h
    have hC : (-1 : ℂ) = 1 := congrArg (Subtype.val : Circle → ℂ) h
    norm_num at hC
  have hnegOne_sq : negOne * negOne = 1 := Subtype.ext <| by
    change (-1 : ℂ) * (-1 : ℂ) = 1
    norm_num
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  let sgnChar : PontryaginDual (Multiplicative (ZMod 2)) :=
    { toFun := fun x ↦ if x.toAdd = 0 then 1 else negOne
      map_one' := by simp
      map_mul' := fun x y ↦ by
        rcases zmod_two_eq_zero_or_one x.toAdd with hx | hx <;>
        rcases zmod_two_eq_zero_or_one y.toAdd with hy | hy
        · have hxy : (x * y).toAdd = 0 := by rw [toAdd_mul, hx, hy, add_zero]
          rw [ite_eq_left hxy, ite_eq_left hx, ite_eq_left hy, mul_one]
        · have hxy : (x * y).toAdd = 1 := by rw [toAdd_mul, hx, hy, zero_add]
          rw [ite_eq_right (hxy ▸ h10), ite_eq_left hx, ite_eq_right (hy ▸ h10), one_mul]
        · have hxy : (x * y).toAdd = 1 := by rw [toAdd_mul, hx, hy, add_zero]
          rw [ite_eq_right (hxy ▸ h10), ite_eq_right (hx ▸ h10), ite_eq_left hy, mul_one]
        · have hxy : (x * y).toAdd = 0 := by rw [toAdd_mul, hx, hy]; decide
          rw [ite_eq_left hxy, ite_eq_right (hx ▸ h10), ite_eq_right (hy ▸ h10), hnegOne_sq]
      continuous_toFun := continuous_of_discreteTopology }
  have hsgn_one : sgnChar (.ofAdd 1) = negOne := by
    change (if (Multiplicative.ofAdd (1 : ZMod 2)).toAdd = 0 then 1 else negOne) = negOne
    rw [toAdd_ofAdd, ite_eq_right h10]
  refine
    { toFun := fun η ↦ if η (.ofAdd 1) = 1 then 0 else 1
      invFun := fun a ↦ if a = 0 then 1 else sgnChar
      left_inv := fun η ↦ by
        have hsq : (η (.ofAdd 1)) ^ 2 = 1 := by
          rw [← map_pow]
          have h2 : (Multiplicative.ofAdd (1 : ZMod 2)) ^ 2 = 1 := by
            apply Multiplicative.toAdd.injective
            rw [toAdd_pow, toAdd_ofAdd, toAdd_one]
            decide
          rw [h2, map_one]
        have hsqC : ((η (.ofAdd 1) : Circle) : ℂ) ^ 2 = 1 := by
          have := congrArg (Subtype.val : Circle → ℂ) hsq
          simpa using this
        rcases sq_eq_one_iff.mp hsqC with h1 | hm1
        · have hη1 : η (.ofAdd 1) = 1 := Subtype.ext h1
          dsimp only
          rw [ite_eq_left hη1, ite_eq_left rfl]
          refine PontryaginDual.ext fun x ↦ ?_
          rcases zmod_two_eq_zero_or_one x.toAdd with hx | hx
          · have hx1 : x = 1 := Multiplicative.toAdd.injective (by simp [hx])
            rw [hx1, map_one, map_one]
          · have hx1 : x = .ofAdd 1 := Multiplicative.toAdd.injective (by simp [hx])
            rw [hx1, hη1, PontryaginDual.one_apply]
        · have hne : η (.ofAdd 1) ≠ 1 := by
            intro heq
            have h1 : ((η (.ofAdd 1) : Circle) : ℂ) = 1 := congrArg Subtype.val heq
            rw [hm1] at h1
            norm_num at h1
          dsimp only
          rw [ite_eq_right hne, ite_eq_right h10]
          refine PontryaginDual.ext fun x ↦ ?_
          rcases zmod_two_eq_zero_or_one x.toAdd with hx | hx
          · have hx1 : x = 1 := Multiplicative.toAdd.injective (by simp [hx])
            rw [hx1, map_one, map_one]
          · have hx1 : x = .ofAdd 1 := Multiplicative.toAdd.injective (by simp [hx])
            rw [hx1, hsgn_one]
            exact Subtype.ext hm1.symm
      right_inv := fun a ↦ by
        rcases zmod_two_eq_zero_or_one a with rfl | rfl
        · simp
        · dsimp only
          rw [ite_eq_right h10, hsgn_one, ite_eq_right hnegOne_ne] }

/-- At a real place `w`, `QuasiCharacter w.Completionˣ` is biholomorphic to `ℂ × ZMod 2`. -/
def realPlaceQuasiCharBiholomorph {w : NumberField.InfinitePlace F} (hw : w.IsReal) :
    let _ := (infinitePlaceModulation w).chartedSpace
    (QuasiCharacter w.Completionˣ) ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ (ℂ × ZMod 2) :=
  let _ : CompactSpace (infinitePlaceNorm w).ker := compactSpace_ker_infinitePlaceNorm w
  let _ : ChartedSpace ℂ (QuasiCharacter w.Completionˣ) := (infinitePlaceModulation w).chartedSpace
  let eKer : PontryaginDual (infinitePlaceNorm w).ker ≃ PontryaginDual (Multiplicative (ZMod 2)) :=
    { toFun := fun η ↦ PontryaginDual.map
        (ContinuousMonoidHom.toContinuousMonoidHom (realPlaceKerEquiv hw).symm) η
      invFun := fun η ↦ PontryaginDual.map
        (ContinuousMonoidHom.toContinuousMonoidHom (realPlaceKerEquiv hw)) η
      left_inv := fun η ↦ PontryaginDual.ext fun u ↦ by
        change η ((realPlaceKerEquiv hw).symm (realPlaceKerEquiv hw u)) = η u
        rw [ContinuousMulEquiv.symm_apply_apply]
      right_inv := fun η ↦ PontryaginDual.ext fun x ↦ by
        change η (realPlaceKerEquiv hw ((realPlaceKerEquiv hw).symm x)) = η x
        rw [ContinuousMulEquiv.apply_symm_apply] }
  (infinitePlaceQuasiCharBiholomorph w).trans
    (prodDiscreteCongrRight (eKer.trans pontryaginDualZModTwoEquiv))

/-- At a complex place `w`, `QuasiCharacter w.Completionˣ` is biholomorphic to `ℂ × ℤ`. -/
def complexPlaceQuasiCharBiholomorph {w : NumberField.InfinitePlace F} (hw : w.IsComplex) :
    let _ := (infinitePlaceModulation w).chartedSpace
    (QuasiCharacter w.Completionˣ) ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ (ℂ × ℤ) :=
  let _ : CompactSpace (infinitePlaceNorm w).ker := compactSpace_ker_infinitePlaceNorm w
  let _ : ChartedSpace ℂ (QuasiCharacter w.Completionˣ) := (infinitePlaceModulation w).chartedSpace
  let eKer : PontryaginDual (infinitePlaceNorm w).ker ≃ PontryaginDual Circle :=
    { toFun := fun η ↦ PontryaginDual.map
        (ContinuousMonoidHom.toContinuousMonoidHom (complexPlaceKerEquiv hw).symm) η
      invFun := fun η ↦ PontryaginDual.map
        (ContinuousMonoidHom.toContinuousMonoidHom (complexPlaceKerEquiv hw)) η
      left_inv := fun η ↦ PontryaginDual.ext fun u ↦ by
        change η ((complexPlaceKerEquiv hw).symm (complexPlaceKerEquiv hw u)) = η u
        rw [ContinuousMulEquiv.symm_apply_apply]
      right_inv := fun η ↦ PontryaginDual.ext fun z ↦ by
        change η (complexPlaceKerEquiv hw ((complexPlaceKerEquiv hw).symm z)) = η z
        rw [ContinuousMulEquiv.apply_symm_apply] }
  (infinitePlaceQuasiCharBiholomorph w).trans
    (prodDiscreteCongrRight
      ((eKer.trans pontryaginDualCircleEquiv.toEquiv).trans Multiplicative.toAdd))

/-- The Pontryagin dual of the norm-one kernel at every infinite place `w` is countable. -/
theorem countable_pontryaginDual_infinitePlaceKer (w : NumberField.InfinitePlace F) :
    Countable (PontryaginDual (infinitePlaceNorm w).ker) := by
  let _ : CompactSpace (infinitePlaceNorm w).ker := compactSpace_ker_infinitePlaceNorm w
  let _ : SecondCountableTopology w.Completionˣ :=
    secondCountableTopology_infinitePlace_completion_units w
  let _ : SecondCountableTopology (infinitePlaceNorm w).ker :=
    Topology.IsInducing.subtypeVal.secondCountableTopology
  exact countable_pontryaginDual

end InfinitePlace

end NumberField.IdelicZeta.QuasiCharSurface
