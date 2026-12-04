/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.AdelicAnalysis.SecA_2_2.RealPowers
public import Mathlib.NumberTheory.Padics.HeightOneSpectrum
public import TauCeti.NumberTheory.NumberField.Global.Ideles.Norm.One
public import TauCeti.NumberTheory.NumberField.Global.Places.Connected
public import TauCeti.Topology.Algebra.Group.Profinite.ZHat.Units

import Mathlib.Topology.Algebra.Group.OpenMapping
import Mathlib.Topology.Baire.LocallyCompactRegular
import TauCeti.NumberTheory.NumberField.Global.Ideles.LocallyCompact
import TauCeti.NumberTheory.NumberField.Global.Ideles.Norm.Compact
import TauCeti.NumberTheory.NumberField.Ideal.IntegersRat
import TauCeti.RingTheory.DedekindDomain.AdicValuation.ValuativeRel
import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.Topology
import TauCeti.RingTheory.DedekindDomain.SInteger.Unit
import TauCeti.Topology.Algebra.Group.Units.Real

/-!
# Explicit decomposition of the rational ideles and idele classes

This module develops the explicit topological-group decompositions of `𝕀_ℚ` and `C_ℚ`:
* `𝕀_ℚ ≃ₜ* ℝˣ × ℚ>0 × (Additive zHat)ˣ` (sending `(t, q, h)` to `t · q · h`), under which the
  idelic norm `‖·‖_ℚ` corresponds to `|t|_ℝ`.
* `C_ℚ ≃ₜ* ℝ>0 × (Additive zHat)ˣ` (sending `(t, h)` to the class of `t · h`), induced on the
  quotient by `ℚˣ` and identifying the idele class norm with projection onto `ℝ>0`.
* The canonical continuous homomorphic section `s_ℚ : ℝ>0 →ₜ* 𝕀_ℚ` defined by
  `s_ℚ(t) := θ(t, 1, 1)`, and its induced continuous section to `C_ℚ`.

## Main declarations

* `GlobalNumberFields.realUnitsEquivRatCompletionUnits` and
  `GlobalNumberFields.ratRealUnitsToIdele`: embedding of `ℝˣ` into `ℚ_∞ˣ` and `𝕀_ℚ`.
* `GlobalNumberFields.ratIntegralUnitsEquivZHatUnits`: `𝒪̂_ℚˣ ≃ₜ* (Additive zHat)ˣ`.
* `GlobalNumberFields.zHatUnitsToRatIdele`: embedding `(Additive zHat)ˣ →ₜ* 𝕀_ℚ`.
* `GlobalNumberFields.DiscreteRatPosUnits` and
  `GlobalNumberFields.ratPosUnitsToIdele`: discrete `ℚ>0` and its embedding into `𝕀_ℚ`.
* `GlobalNumberFields.ratIdeleGroupEquiv`: `ℝˣ × ℚ>0 × (Additive zHat)ˣ ≃ₜ* 𝕀_ℚ`.
* `GlobalNumberFields.ratIdeleClassGroupEquiv`: `ℝ>0 × (Additive zHat)ˣ ≃ₜ* C_ℚ`.
* `GlobalNumberFields.ratCanonicalIdeleNormSection` and
  `GlobalNumberFields.ratCanonicalIdeleClassNormSection`: `s_ℚ` on `𝕀_ℚ` and `C_ℚ`.
-/

public section
noncomputable section

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField NumberField.InfinitePlace
open TauCeti TauCeti.GlobalNumberFields
open scoped NNReal RestrictedProduct

namespace GlobalNumberFields

universe u

/-! ### Archimedean real-unit embedding into `𝕀_ℚ` -/

/-- The embedding of `ℝˣ` into the archimedean completion `ℚ_∞ˣ` at the unique infinite place of
`ℚ`, as an isomorphism of topological groups `ℝˣ ≃ₜ* (Rat.infinitePlace).Completionˣ`. -/
def realUnitsEquivRatCompletionUnits : ℝˣ ≃ₜ* Rat.infinitePlace.Completionˣ :=
  (Units.mapContinuousMulEquiv
    (Completion.continuousMulEquivRealOfIsReal Rat.isReal_infinitePlace)).symm

/-- Value of `realUnitsEquivRatCompletionUnits` in `Rat.infinitePlace.Completion`. -/
@[simp]
theorem coe_realUnitsEquivRatCompletionUnits (t : ℝˣ) :
    (realUnitsEquivRatCompletionUnits t : Rat.infinitePlace.Completion) =
      Completion.ofReal Rat.infinitePlace (t : ℝ) := by
  rw [Completion.eq_ofReal_iff]
  have h1 := Completion.extensionEmbeddingOfIsReal_continuousMulEquivRealOfIsReal_symm
    Rat.isReal_infinitePlace (t : ℝ)
  have h2 := Completion.extensionEmbeddingOfIsReal_apply Rat.isReal_infinitePlace
    ((Completion.continuousMulEquivRealOfIsReal Rat.isReal_infinitePlace).symm (t : ℝ))
  exact h2.symm.trans (congrArg Complex.ofReal h1)

/-- Normalized absolute value of `realUnitsEquivRatCompletionUnits t` is `|t|`. -/
theorem completionNormalizedAbsValue_realUnitsEquivRatCompletionUnits (t : ℝˣ) :
    completionNormalizedAbsValue Rat.infinitePlace (realUnitsEquivRatCompletionUnits t) =
      |(t : ℝ)| := by
  rw [coe_realUnitsEquivRatCompletionUnits, completionNormalizedAbsValue_ofReal,
    Rat.isReal_infinitePlace.mult_eq_one, pow_one]

/-- The embedding `ℝˣ →ₜ* 𝕀_ℚ` at the unique archimedean place of `ℚ`. -/
def ratRealUnitsToIdele : ℝˣ →ₜ* IdeleGroup (𝓞 ℚ) ℚ where
  toMonoidHom := (IdeleGroup.ofCompletion (𝓞 ℚ) ℚ Rat.infinitePlace).comp
    realUnitsEquivRatCompletionUnits.toMonoidHom
  continuous_toFun :=
    (IdeleGroup.continuous_ofCompletion (𝓞 ℚ) ℚ Rat.infinitePlace).comp
      realUnitsEquivRatCompletionUnits.continuous

/-- At `Rat.infinitePlace`, the infinite coordinate of `ratRealUnitsToIdele t` is
`realUnitsEquivRatCompletionUnits t`. -/
@[simp]
theorem ideleInfiniteCoord_ratRealUnitsToIdele_infinitePlace (t : ℝˣ) :
    Rat.infinitePlace.ideleInfiniteCoord (ratRealUnitsToIdele t) =
      realUnitsEquivRatCompletionUnits t :=
  InfinitePlace.ideleInfiniteCoord_ofCompletion_self Rat.infinitePlace _

/-- The underlying completion value of the infinite coordinate of `ratRealUnitsToIdele t` at any
infinite place `w` of `ℚ` is `Completion.ofReal w t`. -/
theorem coe_ideleInfiniteCoord_ratRealUnitsToIdele (w : InfinitePlace ℚ) (t : ℝˣ) :
    (w.ideleInfiniteCoord (ratRealUnitsToIdele t) : w.Completion) =
      Completion.ofReal w (t : ℝ) := by
  obtain rfl := Subsingleton.elim w Rat.infinitePlace
  rw [ideleInfiniteCoord_ratRealUnitsToIdele_infinitePlace, coe_realUnitsEquivRatCompletionUnits]

/-- Archimedean adele component of `ratRealUnitsToIdele t` at `w`. -/
@[simp]
theorem fst_apply_ratRealUnitsToIdele (w : InfinitePlace ℚ) (t : ℝˣ) :
    (ratRealUnitsToIdele t : AdeleRing (𝓞 ℚ) ℚ).1 w = Completion.ofReal w (t : ℝ) := by
  rw [← InfinitePlace.coe_ideleInfiniteCoord, coe_ideleInfiniteCoord_ratRealUnitsToIdele]

/-- The finite coordinates of `ratRealUnitsToIdele t` are all `1`. -/
@[simp]
theorem ideleFiniteCoord_ratRealUnitsToIdele (v : HeightOneSpectrum (𝓞 ℚ)) (t : ℝˣ) :
    v.ideleFiniteCoord (ratRealUnitsToIdele t) = 1 :=
  HeightOneSpectrum.ideleFiniteCoord_ofCompletion v Rat.infinitePlace _

/-- The finite idele component of `ratRealUnitsToIdele t` is `1`. -/
@[simp]
theorem toFiniteIdele_ratRealUnitsToIdele (t : ℝˣ) :
    IdeleGroup.toFiniteIdele (𝓞 ℚ) ℚ (ratRealUnitsToIdele t) = 1 :=
  IdeleGroup.toFiniteIdele_ofCompletion (𝓞 ℚ) ℚ Rat.infinitePlace _

/-- The idele norm of `ratRealUnitsToIdele t` is `|t|_ℝ`. -/
@[simp]
theorem ideleNorm_ratRealUnitsToIdele (t : ℝˣ) :
    ideleNorm (ratRealUnitsToIdele t) = realUnitsAbsHom t := by
  apply Units.ext
  apply NNReal.eq
  rw [coe_realUnitsAbsHom]
  change ((ideleNorm (IdeleGroup.ofCompletion (𝓞 ℚ) ℚ Rat.infinitePlace
    (realUnitsEquivRatCompletionUnits t)) : ℝ≥0) : ℝ) = |(t : ℝ)|
  rw [coe_ideleNorm_ofCompletion, completionNormalizedAbsValue_realUnitsEquivRatCompletionUnits]

/-! ### Identification of the everywhere-integral finite ideles of `ℚ` with `ℤ̂ˣ` -/

section RatIntegralUnits

/-- Coerce an element of `FiniteAdeleRing.integralUnits (𝓞 ℚ) ℚ` at `v` to a unit
of `v.adicCompletionIntegers ℚ`. -/
private def integralUnitLocal (x : FiniteAdeleRing.integralUnits (𝓞 ℚ) ℚ)
    (v : HeightOneSpectrum (𝓞 ℚ)) : (v.adicCompletionIntegers ℚ)ˣ :=
  (Submonoid.unitsEquivUnitsType (Submonoid.ofClass (v.adicCompletionIntegers ℚ)))
    ⟨FiniteAdeleRing.unitsContinuousMulEquiv (𝓞 ℚ) ℚ x.1 v,
      (adicCompletionIntegers.mem_units_iff_valued_eq_one).mpr (by
        rw [FiniteAdeleRing.coe_unitsContinuousMulEquiv_apply]
        exact FiniteAdeleRing.mem_integralUnits_iff.mp x.2 v)⟩

private theorem coe_coe_integralUnitLocal (x : FiniteAdeleRing.integralUnits (𝓞 ℚ) ℚ)
    (v : HeightOneSpectrum (𝓞 ℚ)) :
    ((integralUnitLocal x v : v.adicCompletionIntegers ℚ) : v.adicCompletion ℚ) =
      ((x.1 : FiniteAdeleRing (𝓞 ℚ) ℚ) v) := by
  change ((FiniteAdeleRing.unitsContinuousMulEquiv (𝓞 ℚ) ℚ x.1 v : (v.adicCompletion ℚ)ˣ) :
    v.adicCompletion ℚ) = _
  rw [FiniteAdeleRing.coe_unitsContinuousMulEquiv_apply]

/-- Embed a family of local integral units `(v.adicCompletionIntegers ℚ)ˣ` into
`FiniteAdeleRing.integralUnits (𝓞 ℚ) ℚ`. -/
private def integralUnitOfLocal
    (u : ∀ v : HeightOneSpectrum (𝓞 ℚ), (v.adicCompletionIntegers ℚ)ˣ) :
    FiniteAdeleRing.integralUnits (𝓞 ℚ) ℚ :=
  ⟨(FiniteAdeleRing.unitsContinuousMulEquiv (𝓞 ℚ) ℚ).symm
    (RestrictedProduct.mk
      (fun v ↦ ((Submonoid.unitsEquivUnitsType
        (Submonoid.ofClass (v.adicCompletionIntegers ℚ))).symm (u v)).1)
      (Filter.Eventually.of_forall fun v ↦
        ((Submonoid.unitsEquivUnitsType
          (Submonoid.ofClass (v.adicCompletionIntegers ℚ))).symm (u v)).2)),
    FiniteAdeleRing.mem_integralUnits_iff.mpr fun v ↦ by
      have hmem := ((Submonoid.unitsEquivUnitsType
        (Submonoid.ofClass (v.adicCompletionIntegers ℚ))).symm (u v)).2
      have hval := adicCompletionIntegers.mem_units_iff_valued_eq_one.mp hmem
      simpa [FiniteAdeleRing.unitsContinuousMulEquiv_symm_apply_apply] using hval⟩

private theorem coe_integralUnitOfLocal
    (u : ∀ v : HeightOneSpectrum (𝓞 ℚ), (v.adicCompletionIntegers ℚ)ˣ)
    (v : HeightOneSpectrum (𝓞 ℚ)) :
    (((integralUnitOfLocal u).1 : FiniteAdeleRing (𝓞 ℚ) ℚ) v) =
      ((u v : v.adicCompletionIntegers ℚ) : v.adicCompletion ℚ) := by
  have h := FiniteAdeleRing.unitsContinuousMulEquiv_symm_apply_apply
    (R := 𝓞 ℚ) (K := ℚ)
    (RestrictedProduct.mk
      (fun w ↦ ((Submonoid.unitsEquivUnitsType
        (Submonoid.ofClass (w.adicCompletionIntegers ℚ))).symm (u w)).1)
      (Filter.Eventually.of_forall fun w ↦
        ((Submonoid.unitsEquivUnitsType
          (Submonoid.ofClass (w.adicCompletionIntegers ℚ))).symm (u w)).2)) v
  simp [integralUnitOfLocal, RestrictedProduct.mk_apply,
    Submonoid.unitsEquivUnitsType]

/-- The topological group isomorphism between `FiniteAdeleRing.integralUnits (𝓞 ℚ) ℚ` and the
product of the local integral unit groups `∏_v (v.adicCompletionIntegers ℚ)ˣ`. -/
private def ratIntegralUnitsEquivPiLocalUnits :
    FiniteAdeleRing.integralUnits (𝓞 ℚ) ℚ ≃ₜ*
      ∀ v : HeightOneSpectrum (𝓞 ℚ), (v.adicCompletionIntegers ℚ)ˣ := by
  let toFun : FiniteAdeleRing.integralUnits (𝓞 ℚ) ℚ →*
      ∀ v : HeightOneSpectrum (𝓞 ℚ), (v.adicCompletionIntegers ℚ)ˣ :=
    { toFun := integralUnitLocal
      map_one' := by
        funext v
        apply Units.ext
        apply Subtype.ext
        rw [coe_coe_integralUnitLocal]
        simp
      map_mul' := fun x y ↦ by
        funext v
        apply Units.ext
        apply Subtype.ext
        change ((integralUnitLocal (x * y) v : v.adicCompletionIntegers ℚ) :
          v.adicCompletion ℚ) =
          (((integralUnitLocal x v * integralUnitLocal y v : v.adicCompletionIntegers ℚ) :
            v.adicCompletion ℚ))
        rw [Submonoid.coe_mul, coe_coe_integralUnitLocal, coe_coe_integralUnitLocal,
          coe_coe_integralUnitLocal, Subgroup.coe_mul, Units.val_mul,
          FiniteAdeleRing.mul_apply] }
  let invFun : (∀ v : HeightOneSpectrum (𝓞 ℚ), (v.adicCompletionIntegers ℚ)ˣ) →*
      FiniteAdeleRing.integralUnits (𝓞 ℚ) ℚ :=
    { toFun := integralUnitOfLocal
      map_one' := by
        apply Subtype.ext
        apply Units.ext
        refine FiniteAdeleRing.ext ℚ fun v ↦ ?_
        rw [coe_integralUnitOfLocal]
        simp
      map_mul' := fun u w ↦ by
        apply Subtype.ext
        apply Units.ext
        refine FiniteAdeleRing.ext ℚ fun v ↦ ?_
        rw [coe_integralUnitOfLocal]
        change ((u v * w v : v.adicCompletionIntegers ℚ) : v.adicCompletion ℚ) =
          (((integralUnitOfLocal u * integralUnitOfLocal w).1 : FiniteAdeleRing (𝓞 ℚ) ℚ) v)
        rw [Subgroup.coe_mul, Units.val_mul, FiniteAdeleRing.mul_apply,
          coe_integralUnitOfLocal, coe_integralUnitOfLocal]
        rfl }
  have hleft : Function.LeftInverse invFun toFun := by
    intro x
    apply Subtype.ext
    apply Units.ext
    refine FiniteAdeleRing.ext ℚ fun v ↦ ?_
    change ((integralUnitOfLocal (integralUnitLocal x)).1 : FiniteAdeleRing (𝓞 ℚ) ℚ) v =
      (x.1 : FiniteAdeleRing (𝓞 ℚ) ℚ) v
    rw [coe_integralUnitOfLocal, coe_coe_integralUnitLocal]
  have hright : Function.RightInverse invFun toFun := by
    intro u
    funext v
    apply Units.ext
    apply Subtype.ext
    change ((integralUnitLocal (integralUnitOfLocal u) v : v.adicCompletionIntegers ℚ) :
      v.adicCompletion ℚ) = ((u v : v.adicCompletionIntegers ℚ) : v.adicCompletion ℚ)
    rw [coe_coe_integralUnitLocal, coe_integralUnitOfLocal]
  have hcont_to : Continuous toFun := by
    apply continuous_pi
    intro v
    apply Units.continuous_iff.mpr
    constructor
    · refine Continuous.subtype_mk ?_ _
      exact Units.continuous_val.comp <| (continuous_apply v).comp <|
        (FiniteAdeleRing.isEmbedding_coe_sIntegralUnits (R := 𝓞 ℚ) (K := ℚ)
          Set.finite_empty).continuous.comp
          (Continuous.subtype_mk continuous_subtype_val fun x ↦ by
            simp [FiniteAdeleRing.sIntegralUnits_empty])
    · refine Continuous.subtype_mk ?_ _
      exact Units.continuous_coe_inv.comp <| (continuous_apply v).comp <|
        (FiniteAdeleRing.isEmbedding_coe_sIntegralUnits (R := 𝓞 ℚ) (K := ℚ)
          Set.finite_empty).continuous.comp
          (Continuous.subtype_mk continuous_subtype_val fun x ↦ by
            simp [FiniteAdeleRing.sIntegralUnits_empty])
  have instCpt : CompactSpace (FiniteAdeleRing.integralUnits (𝓞 ℚ) ℚ) :=
    isCompact_iff_compactSpace.mp (TauCeti.isCompact_integralUnits (𝓞 ℚ) ℚ)
  let e : FiniteAdeleRing.integralUnits (𝓞 ℚ) ℚ ≃*
      ∀ v : HeightOneSpectrum (𝓞 ℚ), (v.adicCompletionIntegers ℚ)ˣ :=
    { toFun := toFun
      invFun := invFun
      left_inv := hleft
      right_inv := hright
      map_mul' := toFun.map_mul }
  exact
    { toMulEquiv := e
      continuous_toFun := hcont_to
      continuous_invFun := (hcont_to.homeoOfEquivCompactToT2 (f := e.toEquiv)).symm.continuous }

/-- **Everywhere-integral finite ideles of `ℚ` are `ℤ̂ˣ`**: the topological group isomorphism
between `FiniteAdeleRing.integralUnits (𝓞 ℚ) ℚ` and `(Additive zHat.{u})ˣ`. -/
def ratIntegralUnitsEquivZHatUnits :
    FiniteAdeleRing.integralUnits (𝓞 ℚ) ℚ ≃ₜ* (Additive zHat.{u})ˣ := by
  let e_loc (p : Nat.Primes) :
      (((Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm p).adicCompletionIntegers ℚ)ˣ ≃ₜ*
        ℤ_[p]ˣ :=
    have instFact : Fact p.1.Prime := ⟨p.2⟩
    (Units.mapContinuousMulEquiv
      { toMulEquiv := (PadicInt.adicCompletionIntegersEquiv (𝓞 ℚ) p).toRingEquiv.toMulEquiv
        continuous_toFun := (PadicInt.adicCompletionIntegersEquiv (𝓞 ℚ) p).continuous
        continuous_invFun := (PadicInt.adicCompletionIntegersEquiv (𝓞 ℚ) p).symm.continuous }).symm
  let σ := (Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm
  let e_idx_eq :
      (∀ v : HeightOneSpectrum (𝓞 ℚ), (v.adicCompletionIntegers ℚ)ˣ) ≃*
        ∀ p : Nat.Primes, ((σ p).adicCompletionIntegers ℚ)ˣ :=
    { toEquiv := Equiv.piCongrLeft' (fun v : HeightOneSpectrum (𝓞 ℚ) ↦
          (v.adicCompletionIntegers ℚ)ˣ) Rat.HeightOneSpectrum.primesEquiv
      map_mul' := fun f g ↦ by
        funext p
        change (f (σ p) * g (σ p)) = (f (σ p) * g (σ p))
        rfl }
  have hcont_idx_to : Continuous e_idx_eq :=
    continuous_pi fun p ↦ continuous_apply (σ p)
  have instCptPi : CompactSpace (∀ v : HeightOneSpectrum (𝓞 ℚ), (v.adicCompletionIntegers ℚ)ˣ) := by
    have instCpt : CompactSpace (FiniteAdeleRing.integralUnits (𝓞 ℚ) ℚ) :=
      isCompact_iff_compactSpace.mp (TauCeti.isCompact_integralUnits (𝓞 ℚ) ℚ)
    exact ratIntegralUnitsEquivPiLocalUnits.toHomeomorph.compactSpace
  let e_idx : (∀ v : HeightOneSpectrum (𝓞 ℚ), (v.adicCompletionIntegers ℚ)ˣ) ≃ₜ*
      ∀ p : Nat.Primes, ((σ p).adicCompletionIntegers ℚ)ˣ :=
    { toMulEquiv := e_idx_eq
      continuous_toFun := hcont_idx_to
      continuous_invFun :=
        (hcont_idx_to.homeoOfEquivCompactToT2 (f := e_idx_eq.toEquiv)).symm.continuous }
  let e_padic : (∀ p : Nat.Primes, ((σ p).adicCompletionIntegers ℚ)ˣ) ≃ₜ*
      ∀ p : Nat.Primes, ℤ_[p]ˣ :=
    { toMulEquiv := MulEquiv.piCongrRight fun p ↦ (e_loc p).toMulEquiv
      continuous_toFun := continuous_pi fun p ↦ (e_loc p).continuous.comp (continuous_apply p)
      continuous_invFun :=
        continuous_pi fun p ↦ (e_loc p).symm.continuous.comp (continuous_apply p) }
  exact ratIntegralUnitsEquivPiLocalUnits.trans <| e_idx.trans <| e_padic.trans
    zHat.unitsEquivPiPadicInt.{u}.symm

/-- The `p`-adic component of `ratIntegralUnitsEquivZHatUnits x` corresponds under
`PadicInt.adicCompletionIntegersEquiv` to the local component of `x` at the prime `p`. -/
@[simp]
theorem component_ratIntegralUnitsEquivZHatUnits
    (x : FiniteAdeleRing.integralUnits (𝓞 ℚ) ℚ) (p : Nat.Primes) :
    have _instFact : Fact p.1.Prime := ⟨p.2⟩
    (PadicInt.adicCompletionIntegersEquiv (𝓞 ℚ) p
      (zHat.component (p : ℕ) (ratIntegralUnitsEquivZHatUnits.{u} x : Additive zHat.{u})) :
        ((Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm p).adicCompletion ℚ) =
      (x.1 : FiniteAdeleRing (𝓞 ℚ) ℚ)
        ((Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm p) := by
  have instFact : Fact p.1.Prime := ⟨p.2⟩
  rw [ratIntegralUnitsEquivZHatUnits]
  simp only [ContinuousMulEquiv.trans_apply, zHat.component_unitsEquivPiPadicInt_symm]
  change (((PadicInt.adicCompletionIntegersEquiv (𝓞 ℚ) p)
    ((PadicInt.adicCompletionIntegersEquiv (𝓞 ℚ) p).symm
      (integralUnitLocal x ((Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm p) :
        ((Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm p).adicCompletionIntegers ℚ)) :
      ((Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm p).adicCompletionIntegers ℚ) :
      ((Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm p).adicCompletion ℚ) = _
  rw [(PadicInt.adicCompletionIntegersEquiv (𝓞 ℚ) p).apply_symm_apply,
    coe_coe_integralUnitLocal]

/-- Continuity of `IdeleGroup.ofFiniteIdele`. -/
private theorem continuous_ofFiniteIdele (R : Type*) [CommRing R] [IsDedekindDomain R]
    (K : Type*) [Field K] [Algebra R K] [IsFractionRing R K] :
    Continuous (IdeleGroup.ofFiniteIdele R K) := by
  have h1 : Continuous fun a : (FiniteAdeleRing R K)ˣ ↦
      ((IdeleGroup.ofFiniteIdele R K a : IdeleGroup R K) : AdeleRing R K) := by
    simp only [IdeleGroup.coe_ofFiniteIdele]
    exact continuous_const.prodMk Units.continuous_val
  have h2 : Continuous fun a : (FiniteAdeleRing R K)ˣ ↦
      (((IdeleGroup.ofFiniteIdele R K a)⁻¹ : IdeleGroup R K) : AdeleRing R K) := by
    have heq : (fun a : (FiniteAdeleRing R K)ˣ ↦
          (((IdeleGroup.ofFiniteIdele R K a)⁻¹ : IdeleGroup R K) : AdeleRing R K)) =
        fun a ↦ ((IdeleGroup.ofFiniteIdele R K a⁻¹ : IdeleGroup R K) : AdeleRing R K) := by
      funext a
      rw [map_inv]
    rw [heq]
    exact h1.comp continuous_inv
  exact Units.continuous_iff.mpr ⟨h1, h2⟩

/-- Embedding `(Additive zHat.{u})ˣ →ₜ* 𝕀_ℚ` as everywhere-integral finite ideles (with infinite
component `1`). -/
def zHatUnitsToRatIdele : (Additive zHat.{u})ˣ →ₜ* IdeleGroup (𝓞 ℚ) ℚ where
  toMonoidHom := (IdeleGroup.ofFiniteIdele (𝓞 ℚ) ℚ).comp <|
    (FiniteAdeleRing.integralUnits (𝓞 ℚ) ℚ).subtype.comp
      ratIntegralUnitsEquivZHatUnits.{u}.symm.toMonoidHom
  continuous_toFun :=
    (continuous_ofFiniteIdele (𝓞 ℚ) ℚ).comp <|
      continuous_subtype_val.comp ratIntegralUnitsEquivZHatUnits.{u}.symm.continuous

/-- The finite part of `zHatUnitsToRatIdele h` is the image of `h` under
`ratIntegralUnitsEquivZHatUnits.symm`. -/
@[simp]
theorem toFiniteIdele_zHatUnitsToRatIdele (h : (Additive zHat.{u})ˣ) :
    IdeleGroup.toFiniteIdele (𝓞 ℚ) ℚ (zHatUnitsToRatIdele.{u} h) =
      (ratIntegralUnitsEquivZHatUnits.{u}.symm h).1 := by
  rw [zHatUnitsToRatIdele]
  exact IdeleGroup.toFiniteIdele_ofFiniteIdele (𝓞 ℚ) ℚ _

/-- The infinite coordinate of `zHatUnitsToRatIdele h` is `1`. -/
@[simp]
theorem ideleInfiniteCoord_zHatUnitsToRatIdele (w : InfinitePlace ℚ)
    (h : (Additive zHat.{u})ˣ) :
    w.ideleInfiniteCoord (zHatUnitsToRatIdele.{u} h) = 1 := by
  rw [zHatUnitsToRatIdele]
  exact InfinitePlace.ideleInfiniteCoord_ofFiniteIdele w _

/-- The finite part of `zHatUnitsToRatIdele h` is an everywhere-integral unit. -/
theorem toFiniteIdele_zHatUnitsToRatIdele_mem_integralUnits (h : (Additive zHat.{u})ˣ) :
    IdeleGroup.toFiniteIdele (𝓞 ℚ) ℚ (zHatUnitsToRatIdele.{u} h) ∈
      FiniteAdeleRing.integralUnits (𝓞 ℚ) ℚ := by
  rw [toFiniteIdele_zHatUnitsToRatIdele]
  exact (ratIntegralUnitsEquivZHatUnits.{u}.symm h).2

/-- The idele norm of `zHatUnitsToRatIdele h` is `1`. -/
@[simp]
theorem ideleNorm_zHatUnitsToRatIdele (h : (Additive zHat.{u})ˣ) :
    ideleNorm (zHatUnitsToRatIdele.{u} h) = 1 := by
  apply Units.ext
  apply NNReal.eq
  rw [coe_ideleNorm]
  have hfin (v : HeightOneSpectrum (𝓞 ℚ)) :
      ‖(v.ideleFiniteCoord (zHatUnitsToRatIdele.{u} h) : v.adicCompletion ℚ)‖ = 1 := by
    have hv := FiniteAdeleRing.mem_integralUnits_iff.mp
      (toFiniteIdele_zHatUnitsToRatIdele_mem_integralUnits h) v
    rw [IdeleGroup.coe_toFiniteIdele] at hv
    rw [HeightOneSpectrum.coe_ideleFiniteCoord, FinitePlace.norm_def, hv, map_one, NNReal.coe_one]
  rw [finprod_congr hfin, finprod_one, mul_one]
  simp

end RatIntegralUnits

/-! ### Explicit decomposition of `𝕀_ℚ` and `C_ℚ` -/

section RatDecomposition

/-- Positive rational numbers `ℚ>0` equipped with the discrete topology (`Units.posSubgroup ℚ`
inherits the non-discrete Euclidean topology from `ℚ`, and `WithDiscreteTopology` lacks topological
group and `SigmaCompactSpace` instances). -/
@[ext]
structure DiscreteRatPosUnits where
  /-- Underlying positive rational unit in `Units.posSubgroup ℚ`. -/
  toPosSubgroup : Units.posSubgroup ℚ

/-- Commutative group structure on `DiscreteRatPosUnits` transported from `Units.posSubgroup ℚ`. -/
instance instCommGroupDiscreteRatPosUnits : CommGroup DiscreteRatPosUnits where
  mul a b := ⟨a.toPosSubgroup * b.toPosSubgroup⟩
  one := ⟨1⟩
  inv a := ⟨a.toPosSubgroup⁻¹⟩
  mul_assoc a b c := by ext : 1; exact mul_assoc _ _ _
  one_mul a := by ext : 1; exact one_mul _
  mul_one a := by ext : 1; exact mul_one _
  inv_mul_cancel a := by ext : 1; exact inv_mul_cancel _
  mul_comm a b := by ext : 1; exact mul_comm _ _

/-- Underlying positive unit of `1 : DiscreteRatPosUnits`. -/
@[simp]
theorem toPosSubgroup_one : (1 : DiscreteRatPosUnits).toPosSubgroup = 1 :=
  rfl

/-- Underlying positive unit of `a * b` in `DiscreteRatPosUnits`. -/
@[simp]
theorem toPosSubgroup_mul (a b : DiscreteRatPosUnits) :
    (a * b).toPosSubgroup = a.toPosSubgroup * b.toPosSubgroup :=
  rfl

/-- Underlying positive unit of `a⁻¹` in `DiscreteRatPosUnits`. -/
@[simp]
theorem toPosSubgroup_inv (a : DiscreteRatPosUnits) :
    a⁻¹.toPosSubgroup = a.toPosSubgroup⁻¹ :=
  rfl

/-- Discrete topological space structure on `DiscreteRatPosUnits`. -/
instance instTopologicalSpaceDiscreteRatPosUnits : TopologicalSpace DiscreteRatPosUnits := ⊥

/-- `DiscreteRatPosUnits` carries the discrete topology. -/
instance instDiscreteTopologyDiscreteRatPosUnits : DiscreteTopology DiscreteRatPosUnits := ⟨rfl⟩

/-- Topological group structure on `DiscreteRatPosUnits`. -/
instance instIsTopologicalGroupDiscreteRatPosUnits : IsTopologicalGroup DiscreteRatPosUnits where
  continuous_mul := continuous_of_discreteTopology
  continuous_inv := continuous_of_discreteTopology

private theorem countable_posSubgroup_rat : Countable (Units.posSubgroup ℚ) :=
  Function.Injective.countable (f := fun u : Units.posSubgroup ℚ ↦ (u.1 : ℚ))
    fun _ _ h ↦ Subtype.ext (Units.ext h)

/-- `DiscreteRatPosUnits` is countable. -/
instance instCountableDiscreteRatPosUnits : Countable DiscreteRatPosUnits := by
  have instCnt : Countable (Units.posSubgroup ℚ) := countable_posSubgroup_rat
  exact Function.Injective.countable fun _ _ h ↦ DiscreteRatPosUnits.ext h

/-- `DiscreteRatPosUnits` is locally compact since it carries the discrete topology. -/
instance instLocallyCompactSpaceDiscreteRatPosUnits : LocallyCompactSpace DiscreteRatPosUnits where
  local_compact_nhds x _ hn := ⟨{x}, (isOpen_discrete {x}).mem_nhds (Set.mem_singleton x),
    Set.singleton_subset_iff.mpr (mem_of_mem_nhds hn), isCompact_singleton⟩

/-- `DiscreteRatPosUnits` is σ-compact, being countable and discrete. -/
instance instSigmaCompactSpaceDiscreteRatPosUnits : SigmaCompactSpace DiscreteRatPosUnits := by
  let enc : Encodable DiscreteRatPosUnits := Encodable.ofCountable DiscreteRatPosUnits
  let K : ℕ → Set DiscreteRatPosUnits :=
    fun n ↦ (@Encodable.decode DiscreteRatPosUnits enc n).elim ∅ (fun x ↦ {x})
  refine ⟨⟨K, fun n ↦ ?_, ?_⟩⟩
  · dsimp only [K]
    cases @Encodable.decode DiscreteRatPosUnits enc n
    · exact isCompact_empty
    · exact @isCompact_singleton DiscreteRatPosUnits _ _
  · ext x
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true, K]
    refine ⟨@Encodable.encode DiscreteRatPosUnits enc x, ?_⟩
    rw [@Encodable.encodek DiscreteRatPosUnits enc]
    exact Set.mem_singleton x

/-- Forget the discrete topology on `DiscreteRatPosUnits`. -/
def discreteRatPosUnitsEquiv : DiscreteRatPosUnits ≃* Units.posSubgroup ℚ where
  toFun := DiscreteRatPosUnits.toPosSubgroup
  invFun := DiscreteRatPosUnits.mk
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

/-- Evaluation of `discreteRatPosUnitsEquiv`. -/
@[simp]
theorem discreteRatPosUnitsEquiv_apply (q : DiscreteRatPosUnits) :
    discreteRatPosUnitsEquiv q = q.toPosSubgroup :=
  (rfl)

/-- Inverse evaluation of `discreteRatPosUnitsEquiv`. -/
@[simp]
theorem discreteRatPosUnitsEquiv_symm_apply (q : Units.posSubgroup ℚ) :
    discreteRatPosUnitsEquiv.symm q = ⟨q⟩ :=
  (rfl)

/-- Continuous homomorphism `ℚ>0 →ₜ* 𝕀_ℚ` given by the diagonal principal-idele embedding. -/
def ratPosUnitsToIdele : DiscreteRatPosUnits →ₜ* IdeleGroup (𝓞 ℚ) ℚ where
  toMonoidHom := (IdeleGroup.unitEmbedding (𝓞 ℚ) ℚ).comp
    ((Units.posSubgroup ℚ).subtype.comp discreteRatPosUnitsEquiv.toMonoidHom)
  continuous_toFun := continuous_of_discreteTopology

/-- Evaluation of `ratPosUnitsToIdele` via `IdeleGroup.unitEmbedding`. -/
@[simp]
theorem ratPosUnitsToIdele_apply (q : DiscreteRatPosUnits) :
    ratPosUnitsToIdele q = IdeleGroup.unitEmbedding (𝓞 ℚ) ℚ (discreteRatPosUnitsEquiv q).1 :=
  (rfl)

private theorem mk_unitEmbedding_rat (x : ℚˣ) :
    (IdeleGroup.unitEmbedding (𝓞 ℚ) ℚ x : IdeleClassGroup (𝓞 ℚ) ℚ) = 1 := by
  rw [QuotientGroup.eq_one_iff]
  exact ⟨x, rfl⟩

/-- Every diagonally embedded positive rational has idelic norm `1` by the product formula. -/
theorem ideleNorm_ratPosUnitsToIdele (q : DiscreteRatPosUnits) :
    ideleNorm (ratPosUnitsToIdele q) = 1 := by
  rw [ratPosUnitsToIdele_apply, ideleNorm_unitEmbedding]

/-- Every diagonally embedded positive rational represents `1` in the idele class group `C_ℚ`. -/
theorem mk_ratPosUnitsToIdele (q : DiscreteRatPosUnits) :
    (ratPosUnitsToIdele q : IdeleClassGroup (𝓞 ℚ) ℚ) = 1 := by
  rw [ratPosUnitsToIdele_apply, mk_unitEmbedding_rat]

/-- A positive rational unit whose principal finite idele is everywhere integral is `1`. -/
private theorem rat_pos_eq_one_of_unitEmbedding_mem_integralUnits {q : ℚˣ}
    (hq_pos : (0 : ℚ) < (q : ℚ))
    (hq_int : FiniteAdeleRing.unitEmbedding (𝓞 ℚ) ℚ q ∈ FiniteAdeleRing.integralUnits (𝓞 ℚ) ℚ) :
    q = 1 := by
  have hmem : q ∈ (∅ : Set (HeightOneSpectrum (𝓞 ℚ))).unit ℚ := by
    rw [← FiniteAdeleRing.forall_valued_unitEmbedding_eq_one_iff]
    intro v _
    exact FiniteAdeleRing.mem_integralUnits_iff.mp hq_int v
  obtain ⟨u, hu⟩ := (Set.mem_unit_empty_iff (R := 𝓞 ℚ) (K := ℚ)).mp hmem
  have hu_int : (Rat.ringOfIntegersEquiv (u : 𝓞 ℚ) : ℤ) = 1 ∨
      (Rat.ringOfIntegersEquiv (u : 𝓞 ℚ) : ℤ) = -1 :=
    Int.isUnit_iff.mp (u.isUnit.map Rat.ringOfIntegersEquiv)
  have hq_eq : (q : ℚ) = (Rat.ringOfIntegersEquiv (u : 𝓞 ℚ) : ℚ) := by
    rw [← hu, Rat.ringOfIntegersEquiv_apply_coe]
  rcases hu_int with h1 | hneg1
  · apply Units.ext
    rw [hq_eq, h1]
    simp
  · rw [hq_eq, hneg1] at hq_pos
    norm_num at hq_pos

/-- Uniqueness of the positive-rational times everywhere-integral-unit factorization of a finite
idele of `ℚ`. -/
private theorem rat_finiteIdele_decomp_unique
    {q₁ q₂ : DiscreteRatPosUnits} {u₁ u₂ : FiniteAdeleRing.integralUnits (𝓞 ℚ) ℚ}
    (h : FiniteAdeleRing.unitEmbedding (𝓞 ℚ) ℚ (discreteRatPosUnitsEquiv q₁).1 * u₁.1 =
      FiniteAdeleRing.unitEmbedding (𝓞 ℚ) ℚ (discreteRatPosUnitsEquiv q₂).1 * u₂.1) :
    q₁ = q₂ ∧ u₁ = u₂ := by
  have hdiv :
      FiniteAdeleRing.unitEmbedding (𝓞 ℚ) ℚ
          ((discreteRatPosUnitsEquiv q₂).1⁻¹ * (discreteRatPosUnitsEquiv q₁).1) ∈
        FiniteAdeleRing.integralUnits (𝓞 ℚ) ℚ := by
    have heq :
        FiniteAdeleRing.unitEmbedding (𝓞 ℚ) ℚ
            ((discreteRatPosUnitsEquiv q₂).1⁻¹ * (discreteRatPosUnitsEquiv q₁).1) =
          u₂.1 * u₁.1⁻¹ := by
      rw [map_mul, map_inv]
      apply eq_mul_inv_of_mul_eq
      rw [mul_assoc, h, inv_mul_cancel_left]
    rw [heq]
    exact mul_mem u₂.2 (inv_mem u₁.2)
  have hq2_pos : (0 : ℚ) < ((discreteRatPosUnitsEquiv q₂).1 : ℚ) :=
    (Units.mem_posSubgroup _).mp (discreteRatPosUnitsEquiv q₂).2
  have hq1_pos : (0 : ℚ) < ((discreteRatPosUnitsEquiv q₁).1 : ℚ) :=
    (Units.mem_posSubgroup _).mp (discreteRatPosUnitsEquiv q₁).2
  have hq_pos :
      (0 : ℚ) <
        (((discreteRatPosUnitsEquiv q₂).1⁻¹ * (discreteRatPosUnitsEquiv q₁).1 : ℚˣ) : ℚ) := by
    rw [Units.val_mul, Units.val_inv_eq_inv_val]
    exact mul_pos (inv_pos.mpr hq2_pos) hq1_pos
  have hq_eq1 := rat_pos_eq_one_of_unitEmbedding_mem_integralUnits hq_pos hdiv
  have hq_eq : discreteRatPosUnitsEquiv q₁ = discreteRatPosUnitsEquiv q₂ :=
    Subtype.ext (inv_mul_eq_one.mp hq_eq1).symm
  have hq : q₁ = q₂ := discreteRatPosUnitsEquiv.injective hq_eq
  subst hq
  exact ⟨rfl, Subtype.ext (mul_left_cancel h)⟩

/-- Every finite idele of `ℚ` decomposes uniquely as a positive rational times an
everywhere-integral unit. -/
private theorem rat_finiteIdele_existsUnique_decomp (y : (FiniteAdeleRing (𝓞 ℚ) ℚ)ˣ) :
    ∃! p : DiscreteRatPosUnits × FiniteAdeleRing.integralUnits (𝓞 ℚ) ℚ,
      FiniteAdeleRing.unitEmbedding (𝓞 ℚ) ℚ (discreteRatPosUnitsEquiv p.1).1 * p.2.1 = y := by
  have instPIR : IsPrincipalIdealRing (𝓞 ℚ) := inferInstance
  have hmem : y ∈ FiniteAdeleRing.integralUnits (𝓞 ℚ) ℚ ⊔
      (FiniteAdeleRing.unitEmbedding (𝓞 ℚ) ℚ).range := by
    rw [← FiniteAdeleRing.ker_toClassGroup, MonoidHom.mem_ker]
    exact Subsingleton.elim _ _
  obtain ⟨u, hu, _, ⟨q, rfl⟩, huq⟩ := Subgroup.mem_sup.mp hmem
  have hpos_exists :
      ∃ (q' : Units.posSubgroup ℚ) (u' : FiniteAdeleRing.integralUnits (𝓞 ℚ) ℚ),
        FiniteAdeleRing.unitEmbedding (𝓞 ℚ) ℚ q'.1 * u'.1 = y := by
    rcases lt_or_gt_of_ne q.ne_zero with hq | hq
    · let q' : Units.posSubgroup ℚ := ⟨-q, by
        rw [Units.mem_posSubgroup, Units.val_neg]
        linarith⟩
      have hneg1 : FiniteAdeleRing.unitEmbedding (𝓞 ℚ) ℚ (-1) ∈
          FiniteAdeleRing.integralUnits (𝓞 ℚ) ℚ := by
        simpa using FiniteAdeleRing.unitEmbedding_map_algebraMap_mem_integralUnits (R := 𝓞 ℚ)
          (K := ℚ) (-1 : (𝓞 ℚ)ˣ)
      refine ⟨q', ⟨FiniteAdeleRing.unitEmbedding (𝓞 ℚ) ℚ (-1) * u, mul_mem hneg1 hu⟩, ?_⟩
      change FiniteAdeleRing.unitEmbedding (𝓞 ℚ) ℚ (-q) *
        (FiniteAdeleRing.unitEmbedding (𝓞 ℚ) ℚ (-1) * u) = y
      rw [← mul_assoc, ← map_mul]
      have hqq : (-q) * (-1 : ℚˣ) = q := Units.ext (by simp)
      rw [hqq, mul_comm, huq]
    · exact ⟨⟨q, (Units.mem_posSubgroup q).mpr hq⟩, ⟨u, hu⟩, by rw [mul_comm, huq]⟩
  obtain ⟨q₀, u₀, hqu₀⟩ := hpos_exists
  have hqu₀' :
      FiniteAdeleRing.unitEmbedding (𝓞 ℚ) ℚ
          (discreteRatPosUnitsEquiv (discreteRatPosUnitsEquiv.symm q₀)).1 * u₀.1 = y := by
    simpa [discreteRatPosUnitsEquiv] using hqu₀
  refine ⟨(discreteRatPosUnitsEquiv.symm q₀, u₀), hqu₀', ?_⟩
  rintro ⟨q₁, u₁⟩ hqu₁
  have huniq := rat_finiteIdele_decomp_unique (hqu₁.trans hqu₀'.symm)
  exact Prod.ext huniq.1 huniq.2

/-- Helper homomorphism `(ℝˣ × ℚ>0 × (Additive zHat.{u})ˣ) →ₜ* 𝕀_ℚ`. -/
private def ratIdeleGroupHom :
    (ℝˣ × DiscreteRatPosUnits × (Additive zHat.{u})ˣ) →ₜ* IdeleGroup (𝓞 ℚ) ℚ where
  toMonoidHom :=
    { toFun := fun p ↦
        ratRealUnitsToIdele p.1 * ratPosUnitsToIdele p.2.1 * zHatUnitsToRatIdele.{u} p.2.2
      map_one' := by simp
      map_mul' := fun a b ↦ by
        simp only [Prod.fst_mul, Prod.snd_mul, map_mul]
        ac_rfl }
  continuous_toFun :=
    ((ratRealUnitsToIdele.continuous.comp continuous_fst).mul
      (ratPosUnitsToIdele.continuous.comp (continuous_fst.comp continuous_snd))).mul
      (zHatUnitsToRatIdele.{u}.continuous.comp (continuous_snd.comp continuous_snd))

private theorem ratIdeleGroupHom_apply (p : ℝˣ × DiscreteRatPosUnits × (Additive zHat.{u})ˣ) :
    ratIdeleGroupHom.{u} p =
      ratRealUnitsToIdele p.1 * ratPosUnitsToIdele p.2.1 * zHatUnitsToRatIdele.{u} p.2.2 :=
  rfl

private theorem ratIdeleGroupHom_bijective : Function.Bijective ratIdeleGroupHom.{u} := by
  constructor
  · intro a b hab
    have hfin := congrArg (IdeleGroup.toFiniteIdele (𝓞 ℚ) ℚ) hab
    simp only [ratIdeleGroupHom_apply, map_mul, toFiniteIdele_ratRealUnitsToIdele, one_mul,
      ratPosUnitsToIdele_apply, IdeleGroup.toFiniteIdele_unitEmbedding,
      toFiniteIdele_zHatUnitsToRatIdele] at hfin
    obtain ⟨hq, hu⟩ := rat_finiteIdele_decomp_unique hfin
    have hh : a.2.2 = b.2.2 := ratIntegralUnitsEquivZHatUnits.{u}.symm.injective hu
    have hinf := congrArg Rat.infinitePlace.ideleInfiniteCoord hab
    simp only [ratIdeleGroupHom_apply, map_mul,
      ideleInfiniteCoord_ratRealUnitsToIdele_infinitePlace,
      ideleInfiniteCoord_zHatUnitsToRatIdele, mul_one, hq] at hinf
    have ht : a.1 = b.1 :=
      realUnitsEquivRatCompletionUnits.injective (mul_right_cancel hinf)
    exact Prod.ext ht (Prod.ext hq hh)
  · intro x
    obtain ⟨⟨q, u⟩, hqu, -⟩ :=
      rat_finiteIdele_existsUnique_decomp (IdeleGroup.toFiniteIdele (𝓞 ℚ) ℚ x)
    let h : (Additive zHat.{u})ˣ := ratIntegralUnitsEquivZHatUnits.{u} u
    let t : ℝˣ := realUnitsEquivRatCompletionUnits.symm <|
      Rat.infinitePlace.ideleInfiniteCoord (x * (ratPosUnitsToIdele q)⁻¹)
    refine ⟨(t, q, h), ?_⟩
    refine IdeleGroup.ext (fun w ↦ ?_) (fun v ↦ ?_)
    · obtain rfl := Subsingleton.elim w Rat.infinitePlace
      simp only [ratIdeleGroupHom_apply, map_mul,
        ideleInfiniteCoord_ratRealUnitsToIdele_infinitePlace,
        ideleInfiniteCoord_zHatUnitsToRatIdele, mul_one, t, ContinuousMulEquiv.apply_symm_apply,
        map_inv, inv_mul_cancel_right]
    · have hfin : IdeleGroup.toFiniteIdele (𝓞 ℚ) ℚ (ratIdeleGroupHom.{u} (t, q, h)) =
          IdeleGroup.toFiniteIdele (𝓞 ℚ) ℚ x := by
        simp only [ratIdeleGroupHom_apply, map_mul, toFiniteIdele_ratRealUnitsToIdele, one_mul,
          ratPosUnitsToIdele_apply, IdeleGroup.toFiniteIdele_unitEmbedding,
          toFiniteIdele_zHatUnitsToRatIdele, h, ContinuousMulEquiv.symm_apply_apply]
        exact hqu
      apply Units.ext
      rw [HeightOneSpectrum.coe_ideleFiniteCoord, HeightOneSpectrum.coe_ideleFiniteCoord]
      have hval := congrArg
        (fun a : (FiniteAdeleRing (𝓞 ℚ) ℚ)ˣ ↦ (a : FiniteAdeleRing (𝓞 ℚ) ℚ) v) hfin
      simpa [IdeleGroup.coe_toFiniteIdele] using hval

/-- **Explicit decomposition of the rational idele group**:
`θ : ℝˣ × ℚ>0 × (Additive zHat.{u})ˣ ≃ₜ* 𝕀_ℚ`, given by `θ(t, q, h) = t · q · h`. -/
def ratIdeleGroupEquiv :
    ℝˣ × DiscreteRatPosUnits × (Additive zHat.{u})ˣ ≃ₜ* IdeleGroup (𝓞 ℚ) ℚ :=
  let hopen : IsOpenMap ratIdeleGroupHom.{u} :=
    ratIdeleGroupHom.{u}.toMonoidHom.isOpenMap_of_sigmaCompact ratIdeleGroupHom_bijective.{u}.2
      ratIdeleGroupHom.{u}.continuous
  let e : (ℝˣ × DiscreteRatPosUnits × (Additive zHat.{u})ˣ) ≃* IdeleGroup (𝓞 ℚ) ℚ :=
    MulEquiv.ofBijective ratIdeleGroupHom.{u}.toMonoidHom ratIdeleGroupHom_bijective.{u}
  let homeo := e.toEquiv.toHomeomorphOfContinuousOpen ratIdeleGroupHom.{u}.continuous hopen
  { toMulEquiv := e
    continuous_toFun := ratIdeleGroupHom.{u}.continuous
    continuous_invFun := homeo.symm.continuous }

/-- Explicit formula for `ratIdeleGroupEquiv (t, q, h) = t · q · h`. -/
@[simp]
theorem ratIdeleGroupEquiv_apply (t : ℝˣ) (q : DiscreteRatPosUnits) (h : (Additive zHat.{u})ˣ) :
    ratIdeleGroupEquiv.{u} (t, q, h) =
      ratRealUnitsToIdele t * ratPosUnitsToIdele q * zHatUnitsToRatIdele.{u} h :=
  (rfl)

/-- **The idelic norm on `𝕀_ℚ` corresponds to `|t|_ℝ`** under `ratIdeleGroupEquiv`:
`‖θ(t, q, h)‖_ℚ = |t|_ℝ`. -/
theorem ideleNorm_ratIdeleGroupEquiv (t : ℝˣ) (q : DiscreteRatPosUnits)
    (h : (Additive zHat.{u})ˣ) :
    ideleNorm (ratIdeleGroupEquiv.{u} (t, q, h)) = realUnitsAbsHom t := by
  rw [ratIdeleGroupEquiv_apply, map_mul, map_mul, ideleNorm_ratRealUnitsToIdele,
    ideleNorm_zHatUnitsToRatIdele, mul_one, ideleNorm_ratPosUnitsToIdele, mul_one]

/-- Under the inverse of `ratIdeleGroupEquiv`, the Euclidean norm of the `ℝˣ` coordinate equals
the idelic norm. -/
@[simp]
theorem realUnitsAbsHom_ratIdeleGroupEquiv_symm_fst (x : IdeleGroup (𝓞 ℚ) ℚ) :
    realUnitsAbsHom (ratIdeleGroupEquiv.{u}.symm x).1 = ideleNorm x := by
  obtain ⟨⟨t, q, h⟩, rfl⟩ := ratIdeleGroupEquiv.{u}.surjective x
  rw [ContinuousMulEquiv.symm_apply_apply, ideleNorm_ratIdeleGroupEquiv]

/-- Helper homomorphism `(ℝ≥0ˣ × (Additive zHat.{u})ˣ) →ₜ* C_ℚ`. -/
private def ratIdeleClassGroupHom :
    (ℝ≥0ˣ × (Additive zHat.{u})ˣ) →ₜ* IdeleClassGroup (𝓞 ℚ) ℚ where
  toMonoidHom :=
    { toFun := fun p ↦
        ((ratRealUnitsToIdele (nnrealUnitsToRealUnits p.1) *
          zHatUnitsToRatIdele.{u} p.2 : IdeleGroup (𝓞 ℚ) ℚ) : IdeleClassGroup (𝓞 ℚ) ℚ)
      map_one' := by simp
      map_mul' := fun a b ↦ by
        simp only [Prod.fst_mul, Prod.snd_mul, map_mul]
        rw [← QuotientGroup.mk_mul]
        congr 1
        ac_rfl }
  continuous_toFun :=
    continuous_quot_mk.comp <|
      (ratRealUnitsToIdele.continuous.comp
        (nnrealUnitsToRealUnits.continuous.comp continuous_fst)).mul
      (zHatUnitsToRatIdele.{u}.continuous.comp continuous_snd)

private theorem ratIdeleClassGroupHom_bijective :
    Function.Bijective ratIdeleClassGroupHom.{u} := by
  constructor
  · intro a b hab
    change ((ratRealUnitsToIdele (nnrealUnitsToRealUnits a.1) *
        zHatUnitsToRatIdele.{u} a.2 : IdeleGroup (𝓞 ℚ) ℚ) : IdeleClassGroup (𝓞 ℚ) ℚ) =
      ((ratRealUnitsToIdele (nnrealUnitsToRealUnits b.1) *
        zHatUnitsToRatIdele.{u} b.2 : IdeleGroup (𝓞 ℚ) ℚ) : IdeleClassGroup (𝓞 ℚ) ℚ) at hab
    rw [QuotientGroup.eq] at hab
    obtain ⟨q, hq⟩ := hab
    have hmul :
        ratRealUnitsToIdele (nnrealUnitsToRealUnits b.1) * zHatUnitsToRatIdele.{u} b.2 =
          ratRealUnitsToIdele (nnrealUnitsToRealUnits a.1) * zHatUnitsToRatIdele.{u} a.2 *
            IdeleGroup.unitEmbedding (𝓞 ℚ) ℚ q := by
      rw [hq, mul_inv_cancel_left]
    have hfin := congrArg (IdeleGroup.toFiniteIdele (𝓞 ℚ) ℚ) hmul
    simp only [map_mul, toFiniteIdele_ratRealUnitsToIdele, one_mul,
      IdeleGroup.toFiniteIdele_unitEmbedding, toFiniteIdele_zHatUnitsToRatIdele] at hfin
    have hq_int : FiniteAdeleRing.unitEmbedding (𝓞 ℚ) ℚ q ∈
        FiniteAdeleRing.integralUnits (𝓞 ℚ) ℚ := by
      have heq : FiniteAdeleRing.unitEmbedding (𝓞 ℚ) ℚ q =
          (ratIntegralUnitsEquivZHatUnits.{u}.symm a.2).1⁻¹ *
            (ratIntegralUnitsEquivZHatUnits.{u}.symm b.2).1 :=
        eq_inv_mul_of_mul_eq hfin.symm
      rw [heq]
      exact mul_mem (inv_mem (ratIntegralUnitsEquivZHatUnits.{u}.symm a.2).2)
        (ratIntegralUnitsEquivZHatUnits.{u}.symm b.2).2
    have hinf := congrArg Rat.infinitePlace.ideleInfiniteCoord hmul
    simp only [map_mul, ideleInfiniteCoord_ratRealUnitsToIdele_infinitePlace,
      ideleInfiniteCoord_zHatUnitsToRatIdele, mul_one,
      InfinitePlace.ideleInfiniteCoord_unitEmbedding] at hinf
    have hq_sign : (0 : ℝ) < (q : ℚ) := by
      have hreal := congrArg (fun w : Rat.infinitePlace.Completionˣ ↦
        Completion.extensionEmbeddingOfIsReal Rat.isReal_infinitePlace
          (w : Rat.infinitePlace.Completion)) hinf
      simp only [Units.val_mul, map_mul, coe_realUnitsEquivRatCompletionUnits,
        Completion.extensionEmbeddingOfIsReal_ofReal, coe_nnrealUnitsToRealUnits,
        Units.coe_map, MonoidHom.coe_ofClass, RingHom.toMonoidHom_eq_coe] at hreal
      have hq_real :
          Completion.extensionEmbeddingOfIsReal Rat.isReal_infinitePlace
            (algebraMap ℚ Rat.infinitePlace.Completion (q : ℚ)) = ((q : ℚ) : ℝ) := by
        rw [AbsoluteValue.Completion.algebraMap_def, Completion.extensionEmbeddingOfIsReal_coe]
        simp
      rw [hq_real] at hreal
      have ha_pos : (0 : ℝ) < ((a.1 : ℝ≥0) : ℝ) := NNReal.coe_pos.mpr a.1.ne_zero.bot_lt
      have hb_pos : (0 : ℝ) < ((b.1 : ℝ≥0) : ℝ) := NNReal.coe_pos.mpr b.1.ne_zero.bot_lt
      have hqR : (0 : ℝ) < ((q : ℚ) : ℝ) := by nlinarith
      exact_mod_cast hqR
    have hq_pos : (0 : ℚ) < (q : ℚ) := by exact_mod_cast hq_sign
    have hq1 : q = 1 := rat_pos_eq_one_of_unitEmbedding_mem_integralUnits hq_pos hq_int
    subst hq1
    simp only [map_one, mul_one] at hfin hinf
    have ha_eq : a.1 = b.1 :=
      nnrealUnitsToRealUnits_injective (realUnitsEquivRatCompletionUnits.injective hinf.symm)
    have hb_eq : a.2 = b.2 :=
      ratIntegralUnitsEquivZHatUnits.{u}.symm.injective (Subtype.ext hfin.symm)
    exact Prod.ext ha_eq hb_eq
  · intro c
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective c
    obtain ⟨⟨t, q, h⟩, rfl⟩ := ratIdeleGroupEquiv.{u}.surjective x
    rcases lt_or_gt_of_ne t.ne_zero with ht | ht
    · let t' : ℝ≥0ˣ := realUnitsAbsHom t
      have hneg1_int : FiniteAdeleRing.unitEmbedding (𝓞 ℚ) ℚ (-1) ∈
          FiniteAdeleRing.integralUnits (𝓞 ℚ) ℚ := by
        simpa using FiniteAdeleRing.unitEmbedding_map_algebraMap_mem_integralUnits (R := 𝓞 ℚ)
          (K := ℚ) (-1 : (𝓞 ℚ)ˣ)
      let h_neg1 : (Additive zHat.{u})ˣ :=
        ratIntegralUnitsEquivZHatUnits.{u}
          ⟨FiniteAdeleRing.unitEmbedding (𝓞 ℚ) ℚ (-1), hneg1_int⟩
      have hunit_neg1 :
          ratRealUnitsToIdele (-1) * zHatUnitsToRatIdele.{u} h_neg1 =
            IdeleGroup.unitEmbedding (𝓞 ℚ) ℚ (-1) := by
        refine IdeleGroup.ext (fun w ↦ ?_) (fun v ↦ ?_)
        · obtain rfl := Subsingleton.elim w Rat.infinitePlace
          apply Units.ext
          simp
        · rw [map_mul, ideleFiniteCoord_ratRealUnitsToIdele, one_mul]
          apply Units.ext
          rw [HeightOneSpectrum.coe_ideleFiniteCoord, HeightOneSpectrum.coe_ideleFiniteCoord]
          have hfin_neg1 : IdeleGroup.toFiniteIdele (𝓞 ℚ) ℚ (zHatUnitsToRatIdele.{u} h_neg1) =
              IdeleGroup.toFiniteIdele (𝓞 ℚ) ℚ (IdeleGroup.unitEmbedding (𝓞 ℚ) ℚ (-1)) := by
            simp [h_neg1]
          rw [← IdeleGroup.coe_toFiniteIdele, ← IdeleGroup.coe_toFiniteIdele, hfin_neg1]
      refine ⟨(t', h_neg1 * h), ?_⟩
      change ((ratRealUnitsToIdele (nnrealUnitsToRealUnits t') *
        zHatUnitsToRatIdele.{u} (h_neg1 * h) : IdeleGroup (𝓞 ℚ) ℚ) :
          IdeleClassGroup (𝓞 ℚ) ℚ) = _
      have hnt : nnrealUnitsToRealUnits t' = (-1 : ℝˣ) * t :=
        Units.ext (by simp [t', abs_of_neg ht])
      have hprod :
          ratRealUnitsToIdele (nnrealUnitsToRealUnits t') *
              zHatUnitsToRatIdele.{u} (h_neg1 * h) =
            (ratRealUnitsToIdele t * zHatUnitsToRatIdele.{u} h) *
              IdeleGroup.unitEmbedding (𝓞 ℚ) ℚ (-1) := by
        rw [hnt, map_mul, map_mul, ← hunit_neg1]
        ac_rfl
      have hmk_neg1 :
          (IdeleGroup.unitEmbedding (𝓞 ℚ) ℚ (-1) : IdeleClassGroup (𝓞 ℚ) ℚ) = 1 := by
        rw [QuotientGroup.eq_one_iff]
        exact ⟨-1, rfl⟩
      rw [hprod, QuotientGroup.mk_mul, hmk_neg1, mul_one]
      simp [ratIdeleGroupEquiv_apply, QuotientGroup.mk_mul]
    · refine ⟨(realUnitsAbsHom t, h), ?_⟩
      change ((ratRealUnitsToIdele (nnrealUnitsToRealUnits (realUnitsAbsHom t)) *
        zHatUnitsToRatIdele.{u} h : IdeleGroup (𝓞 ℚ) ℚ) : IdeleClassGroup (𝓞 ℚ) ℚ) = _
      have ht_eq : nnrealUnitsToRealUnits (realUnitsAbsHom t) = t :=
        Units.ext (by simp [abs_of_pos ht])
      simp [ht_eq, ratIdeleGroupEquiv_apply, QuotientGroup.mk_mul]

/-- **Explicit decomposition of the rational idele class group**:
`ℝ≥0ˣ × (Additive zHat.{u})ˣ ≃ₜ* C_ℚ`, sending `(t, h)` to the class of `t · h`. -/
def ratIdeleClassGroupEquiv :
    ℝ≥0ˣ × (Additive zHat.{u})ˣ ≃ₜ* IdeleClassGroup (𝓞 ℚ) ℚ :=
  let hopen : IsOpenMap ratIdeleClassGroupHom.{u} :=
    ratIdeleClassGroupHom.{u}.toMonoidHom.isOpenMap_of_sigmaCompact
      ratIdeleClassGroupHom_bijective.{u}.2 ratIdeleClassGroupHom.{u}.continuous
  let e : (ℝ≥0ˣ × (Additive zHat.{u})ˣ) ≃* IdeleClassGroup (𝓞 ℚ) ℚ :=
    MulEquiv.ofBijective ratIdeleClassGroupHom.{u}.toMonoidHom ratIdeleClassGroupHom_bijective.{u}
  let homeo := e.toEquiv.toHomeomorphOfContinuousOpen ratIdeleClassGroupHom.{u}.continuous hopen
  { toMulEquiv := e
    continuous_toFun := ratIdeleClassGroupHom.{u}.continuous
    continuous_invFun := homeo.symm.continuous }

/-- Explicit formula for `ratIdeleClassGroupEquiv (t, h)`. -/
@[simp]
theorem ratIdeleClassGroupEquiv_apply (t : ℝ≥0ˣ) (h : (Additive zHat.{u})ˣ) :
    ratIdeleClassGroupEquiv.{u} (t, h) =
      ((ratRealUnitsToIdele (nnrealUnitsToRealUnits t) * zHatUnitsToRatIdele.{u} h :
        IdeleGroup (𝓞 ℚ) ℚ) : IdeleClassGroup (𝓞 ℚ) ℚ) :=
  (rfl)

/-- Quotienting `ratIdeleGroupEquiv` by `ℚˣ` on positive real units induces
`ratIdeleClassGroupEquiv`, independent of the `ℚ>0` factor. -/
theorem mk_ratIdeleGroupEquiv_nnrealUnitsToRealUnits
    (t : ℝ≥0ˣ) (q : DiscreteRatPosUnits) (h : (Additive zHat.{u})ˣ) :
    (ratIdeleGroupEquiv.{u} (nnrealUnitsToRealUnits t, q, h) : IdeleClassGroup (𝓞 ℚ) ℚ) =
      ratIdeleClassGroupEquiv.{u} (t, h) := by
  simp [ratIdeleGroupEquiv_apply, ratIdeleClassGroupEquiv_apply, QuotientGroup.mk_mul]

/-- Under `ratIdeleClassGroupEquiv`, the idele class norm on `C_ℚ` is projection to `ℝ≥0ˣ`. -/
theorem ideleClassNorm_ratIdeleClassGroupEquiv (t : ℝ≥0ˣ) (h : (Additive zHat.{u})ˣ) :
    ideleClassNorm (ratIdeleClassGroupEquiv.{u} (t, h)) = t := by
  rw [ratIdeleClassGroupEquiv_apply, ideleClassNorm_mk, map_mul, ideleNorm_ratRealUnitsToIdele,
    ideleNorm_zHatUnitsToRatIdele, mul_one, realUnitsAbsHom_nnrealUnitsToRealUnits]

/-- Under the inverse of `ratIdeleClassGroupEquiv`, the first coordinate is `ideleClassNorm`. -/
@[simp]
theorem ratIdeleClassGroupEquiv_symm_fst (c : IdeleClassGroup (𝓞 ℚ) ℚ) :
    (ratIdeleClassGroupEquiv.{u}.symm c).1 = ideleClassNorm c := by
  obtain ⟨⟨t, h⟩, rfl⟩ := ratIdeleClassGroupEquiv.{u}.surjective c
  rw [ContinuousMulEquiv.symm_apply_apply, ideleClassNorm_ratIdeleClassGroupEquiv]

/-- **The canonical continuous section `s_ℚ : ℝ>0 →ₜ* 𝕀_ℚ` to the idelic norm on `𝕀_ℚ`**:
defined as `s_ℚ(t) := θ(t, 1, 1)`. -/
def ratCanonicalIdeleNormSection : ℝ≥0ˣ →ₜ* IdeleGroup (𝓞 ℚ) ℚ :=
  ratRealUnitsToIdele.comp nnrealUnitsToRealUnits

/-- Defining formula for `ratCanonicalIdeleNormSection`. -/
theorem ratCanonicalIdeleNormSection_apply (t : ℝ≥0ˣ) :
    ratCanonicalIdeleNormSection t = ratRealUnitsToIdele (nnrealUnitsToRealUnits t) :=
  (rfl)

/-- `ratCanonicalIdeleNormSection t` equals `ratIdeleGroupEquiv (t, 1, 1)`. -/
theorem ratCanonicalIdeleNormSection_eq_ratIdeleGroupEquiv (t : ℝ≥0ˣ) :
    ratCanonicalIdeleNormSection t =
      ratIdeleGroupEquiv.{u} (nnrealUnitsToRealUnits t, 1, 1) := by
  simp [ratCanonicalIdeleNormSection_apply]

/-- At any archimedean place `w` of `ℚ`, the `w`-coordinate of `s_ℚ(t)` is `t` inside `ℚ_w`. -/
theorem coe_ideleInfiniteCoord_ratCanonicalIdeleNormSection (w : InfinitePlace ℚ) (t : ℝ≥0ˣ) :
    (w.ideleInfiniteCoord (ratCanonicalIdeleNormSection t) : w.Completion) =
      Completion.ofReal w ((t : ℝ≥0) : ℝ) := by
  rw [ratCanonicalIdeleNormSection_apply, coe_ideleInfiniteCoord_ratRealUnitsToIdele,
    coe_nnrealUnitsToRealUnits]

/-- Archimedean adele component of `ratCanonicalIdeleNormSection t` at `w`. -/
@[simp]
theorem fst_apply_ratCanonicalIdeleNormSection (w : InfinitePlace ℚ) (t : ℝ≥0ˣ) :
    (ratCanonicalIdeleNormSection t : AdeleRing (𝓞 ℚ) ℚ).1 w =
      Completion.ofReal w ((t : ℝ≥0) : ℝ) := by
  rw [← InfinitePlace.coe_ideleInfiniteCoord,
    coe_ideleInfiniteCoord_ratCanonicalIdeleNormSection]

/-- Every non-archimedean coordinate of `s_ℚ(t)` is `1`. -/
@[simp]
theorem ideleFiniteCoord_ratCanonicalIdeleNormSection (v : HeightOneSpectrum (𝓞 ℚ)) (t : ℝ≥0ˣ) :
    v.ideleFiniteCoord (ratCanonicalIdeleNormSection t) = 1 := by
  rw [ratCanonicalIdeleNormSection_apply, ideleFiniteCoord_ratRealUnitsToIdele]

/-- **Canonical section on `𝕀_ℚ`**: `s_ℚ` is a continuous homomorphic section to `‖·‖_ℚ`
on `𝕀_ℚ`. -/
@[simp]
theorem ideleNorm_ratCanonicalIdeleNormSection (t : ℝ≥0ˣ) :
    ideleNorm (ratCanonicalIdeleNormSection t) = t := by
  simp [ratCanonicalIdeleNormSection_apply]

/-- The induced canonical continuous section `ℝ>0 →ₜ* C_ℚ` to the idelic norm on `C_ℚ`. -/
def ratCanonicalIdeleClassNormSection : ℝ≥0ˣ →ₜ* IdeleClassGroup (𝓞 ℚ) ℚ :=
  (Subgroup.quotientMkContinuousMonoidHom (IdeleGroup.principalSubgroup (𝓞 ℚ) ℚ)).comp
    ratCanonicalIdeleNormSection

/-- Defining formula for `ratCanonicalIdeleClassNormSection`. -/
theorem ratCanonicalIdeleClassNormSection_apply (t : ℝ≥0ˣ) :
    ratCanonicalIdeleClassNormSection t =
      (ratCanonicalIdeleNormSection t : IdeleClassGroup (𝓞 ℚ) ℚ) := by
  simp [ratCanonicalIdeleClassNormSection]

/-- `ratCanonicalIdeleClassNormSection t` equals `ratIdeleClassGroupEquiv (t, 1)`. -/
theorem ratCanonicalIdeleClassNormSection_eq_ratIdeleClassGroupEquiv (t : ℝ≥0ˣ) :
    ratCanonicalIdeleClassNormSection t = ratIdeleClassGroupEquiv.{u} (t, 1) := by
  simp [ratCanonicalIdeleClassNormSection_apply, ratCanonicalIdeleNormSection_apply]

/-- **Canonical section on `C_ℚ`**: `s_ℚ` induces a continuous homomorphic section to `‖·‖_ℚ`
on `C_ℚ`. -/
@[simp]
theorem ideleClassNorm_ratCanonicalIdeleClassNormSection (t : ℝ≥0ˣ) :
    ideleClassNorm (ratCanonicalIdeleClassNormSection t) = t := by
  rw [ratCanonicalIdeleClassNormSection_apply, ideleClassNorm_mk,
    ideleNorm_ratCanonicalIdeleNormSection]

end RatDecomposition

end GlobalNumberFields
