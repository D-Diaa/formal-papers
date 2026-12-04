/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.ShimuraVariety.HermitianGenusMass.RankOneGenus

import PaperLib.NumberTheory.ClassFieldHecke.HeckeIntegral
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Analysis.Meromorphic.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Index
import Mathlib.NumberTheory.NumberField.CMField
import Mathlib.NumberTheory.NumberField.ClassNumber
import Mathlib.NumberTheory.NumberField.DedekindZeta
import Mathlib.NumberTheory.NumberField.Units.Regulator
import Mathlib.Order.WellFoundedSet
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.RamificationInertia.Basic
import TauCeti.NumberTheory.ArithmeticDirichletSeries.EulerProduct.Analytic
import TauCeti.NumberTheory.NumberField.AutomorphismAction
import TauCeti.NumberTheory.NumberField.Units.Regulator.Basic
import TauCeti.NumberTheory.NumberField.Units.Torsion
import TauCeti.RingTheory.DedekindDomain.AdicValuation.Completion
import TauCeti.RingTheory.DedekindDomain.Factorization
import TauCeti.RingTheory.DedekindDomain.PrimesAbove
import TauCeti.RingTheory.FractionalIdeal.CoprimeRepresentative
import TauCeti.RingTheory.FractionalIdeal.Extended
import TauCeti.RingTheory.FractionalIdeal.Operations
import TauCeti.RingTheory.Norm.Quadratic

/-!
# Universal Rank-`1` CM Hermitian Genus Mass Formula

Let $E / F$ be a CM quadratic extension ($[E : F] = 2$, $\sigma \ne 1$, $F$ totally real, $E$
totally complex) and let $(V, H)$ be a totally positive-definite Hermitian space of dimension $1$
over $(E / F, \sigma)$ (`PaperLib.UnitaryShimura.CMHermitianSpace`). Combining `RankOneGenus`,
Hecke's analytic class number formula (`NumberField.Hecke.dedekindZetaMulSubOne`), and Hasse's CM
unit index (`NumberField.IsCMField.indexRealUnits`), following H. Braun (*Ann. of Math.* (2) **42**
(1941), 831–868), G. Shimura (*Euler Products and Eisenstein Series*, CBMS **93**, AMS, 1997, §17),
and W. T. Gan, J. P. Hanke, and J.-K. Yu (*Publ. Math. Inst. Hautes Études Sci.* **93** (2001),
149–196), this module proves under standard Lean axioms (`0` megatheorems):

1. **Universal rank-`1` CM Hermitian genus mass formula**: `cmHermitianGenusMass_rank_one_eq`
   establishes `(cmHermitianGenusMass H L : ℂ) = (2 / 2 ^ (ramifiedSupport F E).card) *
   cmVolFactorProd F E hσ H 1 0` for *every* full $\mathcal{O}_E$-lattice $L \subseteq V$ (with no
   self-duality or non-dyadic hypothesis).

## Main declarations

* `cmHermitianGenusMass_rank_one_eq`

-/

public section

noncomputable section

open PaperLib.NumberTheory.ShimuraVariety.HermitianGenusMass
open Complex Filter Finset IsDedekindDomain NumberField UnitaryShimura PaperLib.UnitaryShimura
  AdicLatticeGluing
  GenusInvariance AdicHermitianGenus RankOneGenus
open scoped Matrix NumberField Pointwise Real TensorProduct Topology WithZero nonZeroDivisors
  AdicLatticeGluing GenusInvariance AdicHermitianGenus RankOneGenus

namespace PaperLib.NumberTheory.ShimuraVariety.HermitianGenusMass.RankOneMass

section PrincipalAmbiguousIndex

variable {F E : Type*} [Field F] [NumberField F] [Field E] [NumberField E]
  [Algebra F E] [Algebra.IsQuadraticExtension F E]

private theorem apply_eq_complexConj_of_ne_one [IsTotallyReal F] [IsTotallyComplex E] [IsCMField E]
    {σ : E ≃ₐ[F] E} (hσ : σ ≠ 1) (x : E) : σ x = IsCMField.complexConj E x := by
  have : Algebra.IsAlgebraic F E := Algebra.IsAlgebraic.of_finite F E
  have : IsGalois F E := Algebra.IsQuadraticExtension.isGalois F E
  let τ : E ≃ₐ[F] E :=
    { IsCMField.complexConj E with
      commutes' := fun y ↦ by
        rw [← CMExtension.equivMaximalRealSubfield_apply F E y]
        exact IsCMField.complexConj_apply_eq_self E (CMExtension.equivMaximalRealSubfield F E y) }
  have hτ_ne : τ ≠ 1 := fun h1 ↦
    IsCMField.complexConj_ne_one E (AlgEquiv.ext fun z ↦ DFunLike.congr_fun h1 z)
  have hcard : Nat.card (E ≃ₐ[F] E) = 2 := by
    rw [IsGalois.card_aut_eq_finrank F E, Algebra.IsQuadraticExtension.finrank_eq_two F E]
  obtain ⟨_, -, huniq⟩ := (Nat.card_eq_two_iff' (1 : E ≃ₐ[F] E)).mp hcard
  change σ x = τ x
  rw [(huniq σ hσ).trans (huniq τ hτ_ne).symm]

/-- Relative index of extended principal `F`-ideals in principal ambiguous `E`-ideals. -/
theorem relIndex_principal_ambFracSubgroup [IsTotallyReal F] [IsTotallyComplex E]
    [IsCMField E] {σ : E ≃ₐ[F] E} (hσ : σ ≠ 1) :
    ((toPrincipalIdeal (𝓞 F) F).range.map (extUnitsHom F E)).relIndex
      ((toPrincipalIdeal (𝓞 E) E).range ⊓ ambFracSubgroup (cmInvolutive_of_ne_one hσ)) =
      (IsCMField.unitsMulComplexConjInv E).range.index := by
  let hinv := cmInvolutive_of_ne_one hσ
  have hσ_conj := apply_eq_complexConj_of_ne_one hσ
  let P₀ : Subgroup (FractionalIdeal (𝓞 E)⁰ E)ˣ :=
    (toPrincipalIdeal (𝓞 F) F).range.map (extUnitsHom F E)
  let PE_amb : Subgroup (FractionalIdeal (𝓞 E)⁰ E)ˣ :=
    (toPrincipalIdeal (𝓞 E) E).range ⊓ ambFracSubgroup hinv
  let Z : Subgroup Eˣ := PE_amb.comap (toPrincipalIdeal (𝓞 E) E)
  let πZ : Z →* PE_amb :=
    { toFun := fun z ↦ ⟨toPrincipalIdeal (𝓞 E) E z.1, z.2⟩
      map_one' := Subtype.ext (map_one _)
      map_mul' := fun a b ↦ Subtype.ext (map_mul _ a.1 b.1) }
  have hπZ_surj : Function.Surjective πZ := fun ⟨_, ⟨z, rfl⟩, hamb⟩ ↦
    ⟨⟨z, ⟨⟨z, rfl⟩, hamb⟩⟩, rfl⟩
  have hdiv_unit : ∀ z : Z, ∃ u : Units.torsion E,
      algebraMap (𝓞 E) E u.1 = (z.1 : E) / σ (z.1 : E) := fun z ↦ by
    have hamb : conjFracUnits hinv (toPrincipalIdeal (𝓞 E) E z.1) =
        toPrincipalIdeal (𝓞 E) E z.1 := z.2.2
    let σz : Eˣ := Units.mk0 (σ (z.1 : E)) ((map_ne_zero σ).mpr z.1.ne_zero)
    rw [conjFracUnits_toPrincipalIdeal] at hamb
    have h1 : toPrincipalIdeal (𝓞 E) E (z.1 * σz⁻¹) = 1 := by
      rw [map_mul, map_inv, hamb, mul_inv_cancel]
    obtain ⟨u, hu⟩ := (FractionalIdeal.toPrincipalIdeal_eq_one_iff (z.1 * σz⁻¹)).mp h1
    have hu_val : algebraMap (𝓞 E) E u = (z.1 : E) / σ (z.1 : E) := by
      simpa [σz, div_eq_mul_inv] using congrArg Units.val hu
    refine ⟨⟨u, ?_⟩, hu_val⟩
    rw [← (cmNormOneUnits_eq_torsion hσ).1, mem_cmNormOneUnits_iff, hu_val]
    have hz0 : (z.1 : E) ≠ 0 := z.1.ne_zero
    have hσz0 : σ (z.1 : E) ≠ 0 := (map_ne_zero σ).mpr hz0
    rw [map_div₀, hinv (z.1 : E)]
    field_simp [hz0, hσz0]
  let Qtor := Units.torsion E ⧸ (IsCMField.unitsMulComplexConjInv E).range
  let ΦZ : Z →* Qtor :=
    { toFun := fun z ↦ QuotientGroup.mk (hdiv_unit z).choose
      map_one' := by
        have h1 : (hdiv_unit 1).choose = 1 := Subtype.ext <| Units.ext <|
          FaithfulSMul.algebraMap_injective (𝓞 E) E <| by
            rw [(hdiv_unit 1).choose_spec]
            simp
        rw [h1, QuotientGroup.mk_one]
      map_mul' := fun z₁ z₂ ↦ by
        have hm : (hdiv_unit (z₁ * z₂)).choose =
            (hdiv_unit z₁).choose * (hdiv_unit z₂).choose :=
          Subtype.ext <| Units.ext <| FaithfulSMul.algebraMap_injective (𝓞 E) E <| by
            change algebraMap (𝓞 E) E ((hdiv_unit (z₁ * z₂)).choose).1 =
              algebraMap (𝓞 E) E (((hdiv_unit z₁).choose).1 * ((hdiv_unit z₂).choose).1)
            rw [map_mul, (hdiv_unit (z₁ * z₂)).choose_spec, (hdiv_unit z₁).choose_spec,
              (hdiv_unit z₂).choose_spec]
            change ((z₁.1 : E) * (z₂.1 : E)) / σ ((z₁.1 : E) * (z₂.1 : E)) = _
            rw [map_mul, mul_div_mul_comm]
        rw [hm, QuotientGroup.mk_mul] }
  have hΦZ_surj : Function.Surjective ΦZ := fun q ↦ by
    obtain ⟨ζ, rfl⟩ := QuotientGroup.mk_surjective q
    have hζ_cm : ζ.1 ∈ cmNormOneUnits F E σ := by
      rw [(cmNormOneUnits_eq_torsion hσ).1]
      exact ζ.2
    have hζ_ne : algebraMap (𝓞 E) E ζ.1 ≠ 0 :=
      (map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective (𝓞 E) E)).mpr ζ.1.ne_zero
    obtain ⟨y, hy⟩ := (norm_one_iff_exists_div_conj hσ (Units.mk0 _ hζ_ne)).mp
      (mem_cmNormOneUnits_iff.mp hζ_cm)
    rw [Units.val_mk0] at hy
    have hy_mem : y ∈ Z := ⟨⟨y, rfl⟩, by
      change conjFracUnits hinv (toPrincipalIdeal (𝓞 E) E y) = toPrincipalIdeal (𝓞 E) E y
      rw [conjFracUnits_toPrincipalIdeal]
      symm
      rw [← mul_inv_eq_one, ← map_inv, ← map_mul, FractionalIdeal.toPrincipalIdeal_eq_one_iff]
      exact ⟨ζ.1, Units.ext (by simp [hy, div_eq_mul_inv])⟩⟩
    refine ⟨⟨y, hy_mem⟩, ?_⟩
    have heq : (hdiv_unit ⟨y, hy_mem⟩).choose = ζ :=
      Subtype.ext <| Units.ext <| FaithfulSMul.algebraMap_injective (𝓞 E) E <|
        ((hdiv_unit ⟨y, hy_mem⟩).choose_spec).trans hy.symm
    change QuotientGroup.mk (hdiv_unit ⟨y, hy_mem⟩).choose = QuotientGroup.mk ζ
    rw [heq]
  have hcm_apply : ∀ v : (𝓞 E)ˣ,
      algebraMap (𝓞 E) E (IsCMField.unitsMulComplexConjInv E v).1 =
        algebraMap (𝓞 E) E v / σ (algebraMap (𝓞 E) E v) := fun v ↦ by
    have hv_ne : algebraMap (𝓞 E) E v ≠ 0 :=
      (map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective (𝓞 E) E)).mpr v.ne_zero
    have hσv_ne : σ (algebraMap (𝓞 E) E v) ≠ 0 := (map_ne_zero σ).mpr hv_ne
    have hconj_v : algebraMap (𝓞 E) E (IsCMField.unitsComplexConj E v) =
        σ (algebraMap (𝓞 E) E v) := by
          rw [hσ_conj]
          rfl
    have hinv_v : algebraMap (𝓞 E) E (↑(IsCMField.unitsComplexConj E v)⁻¹ : 𝓞 E) =
        (σ (algebraMap (𝓞 E) E v))⁻¹ := mul_left_cancel₀ hσv_ne <| by
      rw [← hconj_v, ← map_mul, Units.mul_inv, map_one, hconj_v, mul_inv_cancel₀ hσv_ne]
    rw [IsCMField.unitsMulComplexConjInv_apply, Units.val_mul, map_mul, hinv_v, div_eq_mul_inv]
  have hΦZ_ker : ΦZ.ker = (P₀.subgroupOf PE_amb).comap πZ := by
    ext z
    rw [MonoidHom.mem_ker, Subgroup.mem_comap, Subgroup.mem_subgroupOf]
    change QuotientGroup.mk (hdiv_unit z).choose = (1 : Qtor) ↔
      toPrincipalIdeal (𝓞 E) E z.1 ∈ P₀
    rw [QuotientGroup.eq_one_iff, MonoidHom.mem_range]
    constructor
    · rintro ⟨v, hv⟩
      have hdiv_eq : (z.1 : E) / σ (z.1 : E) =
          algebraMap (𝓞 E) E v / σ (algebraMap (𝓞 E) E v) := by
        rw [← (hdiv_unit z).choose_spec, ← hv, hcm_apply]
      have hv_ne : algebraMap (𝓞 E) E v ≠ 0 :=
        (map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective (𝓞 E) E)).mpr v.ne_zero
      have hσv_ne : σ (algebraMap (𝓞 E) E v) ≠ 0 := (map_ne_zero σ).mpr hv_ne
      have hσz_ne : σ (z.1 : E) ≠ 0 := (map_ne_zero σ).mpr z.1.ne_zero
      let w : E := (algebraMap (𝓞 E) E v)⁻¹ * (z.1 : E)
      have hw_fix : σ w = w := by
        dsimp only [w]
        rw [map_mul, map_inv₀]
        have hcross := (div_eq_div_iff hσz_ne hσv_ne).mp hdiv_eq
        field_simp [hv_ne, hσv_ne]
        linear_combination -hcross
      let x₀ : F := toBaseOfFixed hσ hw_fix
      have hx₀ : algebraMap F E x₀ = w := algebraMap_toBaseOfFixed hσ hw_fix
      have hx₀_ne : x₀ ≠ 0 := fun h0 ↦
        mul_ne_zero (inv_ne_zero hv_ne) z.1.ne_zero (hx₀.symm.trans (h0 ▸ map_zero _))
      let x : Fˣ := Units.mk0 x₀ hx₀_ne
      refine ⟨toPrincipalIdeal (𝓞 F) F x, ⟨x, rfl⟩, ?_⟩
      rw [extUnitsHom_toPrincipalIdeal]
      symm
      rw [← mul_inv_eq_one, ← map_inv, ← map_mul, FractionalIdeal.toPrincipalIdeal_eq_one_iff]
      refine ⟨v, Units.ext ?_⟩
      have hz_ne : (z.1 : E) ≠ 0 := z.1.ne_zero
      have hgoal : algebraMap (𝓞 E) E v = (z.1 : E) * w⁻¹ := by
        dsimp only [w]
        field_simp [hv_ne, hz_ne]
      simpa [x, hx₀] using hgoal
    · rintro ⟨_, ⟨x, rfl⟩, hx_eq⟩
      rw [extUnitsHom_toPrincipalIdeal] at hx_eq
      have h1 : toPrincipalIdeal (𝓞 E) E
          (z.1 * (Units.map (algebraMap F E).toMonoidHom x)⁻¹) = 1 := by
        rw [map_mul, map_inv, ← hx_eq, mul_inv_cancel]
      obtain ⟨v, hv⟩ := (FractionalIdeal.toPrincipalIdeal_eq_one_iff _).mp h1
      refine ⟨v, Subtype.ext <| Units.ext <| FaithfulSMul.algebraMap_injective (𝓞 E) E ?_⟩
      have hv_val : algebraMap (𝓞 E) E v = (z.1 : E) * (algebraMap F E (x : F))⁻¹ := by
        simpa using congrArg Units.val hv
      have hxE_ne : algebraMap F E (x : F) ≠ 0 :=
        (map_ne_zero_iff _ (algebraMap F E).injective).mpr x.ne_zero
      have hz_eq : (z.1 : E) = algebraMap (𝓞 E) E v * algebraMap F E (x : F) := by
        rw [hv_val, inv_mul_cancel_right₀ hxE_ne]
      rw [hcm_apply, (hdiv_unit z).choose_spec, hz_eq, map_mul, σ.commutes]
      field_simp [hxE_ne]
  rw [Subgroup.relIndex, ← Subgroup.index_comap_of_surjective _ hπZ_surj, ← hΦZ_ker,
    Subgroup.index, Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective ΦZ hΦZ_surj).toEquiv,
    ← Subgroup.index]

end PrincipalAmbiguousIndex

section RankOneGenusCard

variable {F E V : Type*} [Field F] [NumberField F] [Field E] [NumberField E]
  [Algebra F E] [Algebra.IsQuadraticExtension F E] {σ : E ≃ₐ[F] E}
  [AddCommGroup V] [Module E V] [Module (𝓞 E) V] [IsScalarTower (𝓞 E) E V]
  [Module F V] [IsScalarTower F E V]

/-! ### 3. Exact Genus Class Cardinality and Universal Rank-`1` Mass Formula -/

/-- **Exact Rank-`1` CM Hermitian Genus Cardinality Formula**: over any CM quadratic extension
`E / F` (`σ ≠ 1`), for *every* `CMHermitianSpace` of dimension `1` and *every* full
`𝓞 E`-lattice `L ⊆ V`, `Nat.card (CMHermitianGenusClass H L) * indexRealUnits E * classNumber F *
2 ^ (ramifiedSupport F E).card = 2 * classNumber E`. -/
theorem natCard_cmHermitianGenusClass_rank_one_mul_eq [IsTotallyReal F]
    [IsCMField E] [FiniteDimensional E V] (hσ : σ ≠ 1)
    (H : CMHermitianSpace F E σ V) (hrk : Module.finrank E V = 1)
    (L : Submodule (𝓞 E) V) (hfull : IsFullOELattice (E := E) L) :
    Nat.card (CMHermitianGenusClass H L) * IsCMField.indexRealUnits E * classNumber F *
        2 ^ (TauCeti.NumberField.ramifiedSupport F E).card =
      2 * classNumber E := by
  let hinv := cmInvolutive_of_ne_one hσ
  have : Unique (Fin (Module.finrank E V)) := hrk ▸ inferInstance
  let bV := Module.finBasis E V
  obtain ⟨𝔞L, h𝔞L⟩ := exists_fracUnits_latOfFracIdeal_eq bV hfull
  let PE : Subgroup (FractionalIdeal (𝓞 E)⁰ E)ˣ := (toPrincipalIdeal (𝓞 E) E).range
  let ambIE : Subgroup (FractionalIdeal (𝓞 E)⁰ E)ˣ := ambFracSubgroup hinv
  let 𝔪 : (FractionalIdeal (𝓞 E)⁰ E)ˣ → (FractionalIdeal (𝓞 E)⁰ E)ˣ := fun 𝔠 ↦
    𝔠 * (conjFracUnits hinv 𝔠)⁻¹ * 𝔞L
  have h𝔪_gen : ∀ 𝔠 : (FractionalIdeal (𝓞 E)⁰ E)ˣ,
      InSameCMHermitianGenus H L (fracIdealLattice bV (𝔪 𝔠 : FractionalIdeal (𝓞 E)⁰ E)) :=
        fun 𝔠 ↦ by
    rw [← h𝔞L]
    refine inSameCMHermitianGenus_of_mul_conjFracUnits_eq hσ H bV ?_
    dsimp only [𝔪]
    rw [map_mul, map_mul, map_inv, conjFracUnits_involutive hinv 𝔠]
    exact Additive.ofMul.injective (by simp only [ofMul_mul, ofMul_inv]
                                       abel)
  let toGenus : (FractionalIdeal (𝓞 E)⁰ E)ˣ → CMHermitianGenusClass H L := fun 𝔠 ↦
    Quotient.mk (cmHermitianGenusSetoid H L)
      ⟨fracIdealLattice bV (𝔪 𝔠 : FractionalIdeal (𝓞 E)⁰ E), h𝔪_gen 𝔠⟩
  have htoGenus_surj : Function.Surjective toGenus := fun q ↦ by
    obtain ⟨⟨M, hM_gen⟩, rfl⟩ := Quotient.exists_rep q
    obtain ⟨𝔞M, h𝔞M⟩ := exists_fracUnits_latOfFracIdeal_eq bV
      (isFullOELattice_of_inSameCMHermitianGenus hσ H hfull hM_gen)
    have hgen_lat : InSameCMHermitianGenus H
        (fracIdealLattice bV (𝔞L : FractionalIdeal (𝓞 E)⁰ E))
        (fracIdealLattice bV (𝔞M : FractionalIdeal (𝓞 E)⁰ E)) := by rwa [h𝔞L, h𝔞M]
    have hnorm_eq := mul_conjFracUnits_eq_of_inSameCMHermitianGenus hσ H bV hgen_lat
    obtain ⟨𝔠, h𝔠⟩ := exists_coboundary_of_mul_conjFracUnits_eq_one hinv
      (quot_mul_conj_eq_one hinv hnorm_eq)
    have h𝔪_eq : 𝔪 𝔠 = 𝔞M := by
      dsimp only [𝔪]
      rw [← h𝔠, inv_mul_cancel_right]
    refine ⟨𝔠, Quotient.sound ?_⟩
    change IsCMLatticeIsometric H (fracIdealLattice bV (𝔪 𝔠 : FractionalIdeal (𝓞 E)⁰ E)) M
    rw [h𝔪_eq, h𝔞M]
    exact IsCMLatticeIsometric.refl H M
  have htoGenus_iff : ∀ 𝔠₁ 𝔠₂ : (FractionalIdeal (𝓞 E)⁰ E)ˣ,
      toGenus 𝔠₁ = toGenus 𝔠₂ ↔ 𝔠₁⁻¹ * 𝔠₂ ∈ PE ⊔ ambIE := fun 𝔠₁ 𝔠₂ ↦ by
    dsimp only [toGenus]
    rw [Quotient.eq]
    change IsCMLatticeIsometric H (fracIdealLattice bV (𝔪 𝔠₁ : FractionalIdeal (𝓞 E)⁰ E))
      (fracIdealLattice bV (𝔪 𝔠₂ : FractionalIdeal (𝓞 E)⁰ E)) ↔ _
    rw [isCMLatticeIsometric_latOfFracIdeal_iff hσ H bV (𝔪 𝔠₁) (𝔪 𝔠₂), Subgroup.mem_sup]
    constructor
    · rintro ⟨y, hy⟩
      let py := toPrincipalIdeal (𝓞 E) E y
      have h1 : conjFracUnits hinv ((py * 𝔠₁)⁻¹ * 𝔠₂) = (py * 𝔠₁)⁻¹ * 𝔠₂ := by
        dsimp only [𝔪] at hy
        have hc : 𝔠₂ = py * (conjFracUnits hinv py)⁻¹ *
            (𝔠₁ * (conjFracUnits hinv 𝔠₁)⁻¹) * conjFracUnits hinv 𝔠₂ := by
          have h0 : 𝔠₂ * (conjFracUnits hinv 𝔠₂)⁻¹ =
              py * (conjFracUnits hinv py)⁻¹ * (𝔠₁ * (conjFracUnits hinv 𝔠₁)⁻¹) :=
            mul_right_cancel (b := 𝔞L) (hy.trans (mul_assoc _ _ _).symm)
          rw [← h0, inv_mul_cancel_right]
        rw [map_mul, map_inv, map_mul]
        conv_rhs => rw [hc]
        exact Additive.ofMul.injective (by simp only [ofMul_mul, ofMul_inv]
                                           abel)
      refine ⟨py, ⟨y, rfl⟩, (py * 𝔠₁)⁻¹ * 𝔠₂, h1, ?_⟩
      exact Additive.ofMul.injective (by simp only [ofMul_mul, ofMul_inv]
                                         abel)
    · rintro ⟨_, ⟨y, rfl⟩, 𝔞, h𝔞_amb, hmul_eq⟩
      let py := toPrincipalIdeal (𝓞 E) E y
      have hσ𝔞 : conjFracUnits hinv 𝔞 = 𝔞 := h𝔞_amb
      have h𝔠₂ : 𝔠₂ = 𝔠₁ * (py * 𝔞) := by rw [hmul_eq, mul_inv_cancel_left]
      refine ⟨y, ?_⟩
      dsimp only [𝔪]
      rw [h𝔠₂, map_mul, map_mul, hσ𝔞]
      exact Additive.ofMul.injective (by simp only [ofMul_mul, ofMul_inv]
                                         abel)
  let descMap : (FractionalIdeal (𝓞 E)⁰ E)ˣ ⧸ (PE ⊔ ambIE) → CMHermitianGenusClass H L :=
    Quotient.lift toGenus fun 𝔠₁ 𝔠₂ hrel ↦
      (htoGenus_iff 𝔠₁ 𝔠₂).mpr (QuotientGroup.leftRel_apply.mp hrel)
  have hbij : Function.Bijective descMap :=
    ⟨fun q₁ q₂ hq ↦ by
      obtain ⟨𝔠₁, rfl⟩ := QuotientGroup.mk_surjective q₁
      obtain ⟨𝔠₂, rfl⟩ := QuotientGroup.mk_surjective q₂
      exact Quotient.sound (QuotientGroup.leftRel_apply.mpr ((htoGenus_iff 𝔠₁ 𝔠₂).mp hq)),
     fun c ↦
         let ⟨𝔠, h𝔠⟩ := htoGenus_surj c
         ⟨QuotientGroup.mk 𝔠, h𝔠⟩⟩
  have hidx_genus : (PE ⊔ ambIE).index = Nat.card (CMHermitianGenusClass H L) :=
    Nat.card_congr (Equiv.ofBijective descMap hbij)
  let P₀ : Subgroup (FractionalIdeal (𝓞 E)⁰ E)ˣ :=
    (toPrincipalIdeal (𝓞 F) F).range.map (extUnitsHom F E)
  let I₀ : Subgroup (FractionalIdeal (𝓞 E)⁰ E)ˣ := (extUnitsHom F E).range
  have hP₀_I₀ : P₀ ≤ I₀ := by
    rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
    exact ⟨toPrincipalIdeal (𝓞 F) F x, rfl⟩
  have hI₀_amb : I₀ ≤ ambIE := extUnitsHom_range_le_ambFracSubgroup hinv
  have hP₀_PE : P₀ ≤ PE := by
    rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
    rw [extUnitsHom_toPrincipalIdeal]
    exact ⟨_, rfl⟩
  have hchain1 : classNumber F * 2 ^ (TauCeti.NumberField.ramifiedSupport F E).card =
      P₀.relIndex ambIE := by
    rw [← relIndex_principal_extUnitsHom (F := F) (E := E),
      ← relIndex_extUnitsHom_ambFracSubgroup hσ]
    exact Subgroup.relIndex_mul_relIndex P₀ I₀ ambIE hP₀_I₀ hI₀_amb
  have hchain2 : (IsCMField.unitsMulComplexConjInv E).range.index *
      (PE ⊓ ambIE).relIndex ambIE = P₀.relIndex ambIE := by
    rw [← relIndex_principal_ambFracSubgroup hσ]
    exact Subgroup.relIndex_mul_relIndex P₀ (PE ⊓ ambIE) ambIE
      (le_inf hP₀_PE (hP₀_I₀.trans hI₀_amb)) inf_le_right
  have hPE_idx : PE.index = classNumber E := by
    rw [Subgroup.index, ← Nat.card_congr (ClassGroup.equiv E (R := 𝓞 E)).toEquiv,
      Nat.card_eq_fintype_card, classNumber]
  have hdiam : (PE ⊓ ambIE).relIndex ambIE * Nat.card (CMHermitianGenusClass H L) =
      classNumber E := by
    rw [Subgroup.inf_relIndex_right, ← Subgroup.relIndex_sup_left ambIE PE, ← hidx_genus,
      Subgroup.relIndex_mul_index le_sup_left, hPE_idx]
  calc Nat.card (CMHermitianGenusClass H L) * IsCMField.indexRealUnits E * classNumber F *
        2 ^ (TauCeti.NumberField.ramifiedSupport F E).card
      = Nat.card (CMHermitianGenusClass H L) * IsCMField.indexRealUnits E *
          (classNumber F * 2 ^ (TauCeti.NumberField.ramifiedSupport F E).card) := by ring
    _ = Nat.card (CMHermitianGenusClass H L) * IsCMField.indexRealUnits E *
          ((IsCMField.unitsMulComplexConjInv E).range.index *
            (PE ⊓ ambIE).relIndex ambIE) := by rw [hchain1, ← hchain2]
    _ = (IsCMField.indexRealUnits E * (IsCMField.unitsMulComplexConjInv E).range.index) *
          ((PE ⊓ ambIE).relIndex ambIE * Nat.card (CMHermitianGenusClass H L)) := by ring
    _ = 2 * classNumber E := by rw [IsCMField.indexRealUnits_mul_eq E, hdiam]

end RankOneGenusCard


/-! ### 1. Regulator Transport and Closed-Form Analytic Volume Factor at Rank `1` -/

section AnalyticVolumeFactor

private theorem regulator_eq_of_ringEquiv {K L : Type*} [Field K] [NumberField K]
    [Field L] [NumberField L] (e : K ≃+* L) : Units.regulator K = Units.regulator L := by
  classical
  let eInf : InfinitePlace K ≃ InfinitePlace L :=
    { toFun := fun w ↦ w.comap e.symm.toRingHom, invFun := fun v ↦ v.comap e.toRingHom
      left_inv := fun w ↦ InfinitePlace.ext _ _ fun x ↦ by simp
      right_inv := fun v ↦ InfinitePlace.ext _ _ fun y ↦ by simp }
  have hrk : Units.rank K = Units.rank L := by rw [Units.rank, Units.rank, Fintype.card_congr eInf]
  let φU : (𝓞 K)ˣ ≃* (𝓞 L)ˣ := Units.mapEquiv (RingOfIntegers.mapRingEquiv e).toMulEquiv
  let uL : Fin (Units.rank L) → (𝓞 L)ˣ := fun i ↦ φU (Units.fundSystem K (finCongr hrk.symm i))
  have htor : Subgroup.map φU.toMonoidHom (Units.torsion K) = Units.torsion L := by
    ext v
    simp only [Subgroup.mem_map, MulEquiv.coe_toMonoidHom]
    change (∃ u : (𝓞 K)ˣ, IsOfFinOrder u ∧ φU u = v) ↔ IsOfFinOrder v
    exact ⟨fun ⟨_, hu, huv⟩ ↦ huv ▸ φU.toMonoidHom.isOfFinOrder hu,
      fun hv ↦ ⟨φU.symm v, φU.symm.toMonoidHom.isOfFinOrder hv, by simp⟩⟩
  have hrange : Set.range uL = ⇑φU.toMonoidHom '' Set.range (Units.fundSystem K) := by
    ext v
    simp only [Set.mem_range, Set.mem_image, MulEquiv.coe_toMonoidHom, uL]
    exact ⟨fun ⟨i, hi⟩ ↦ ⟨_, ⟨finCongr hrk.symm i, rfl⟩, hi⟩,
      fun ⟨_, ⟨j, rfl⟩, hv⟩ ↦ ⟨finCongr hrk j, by simpa using hv⟩⟩
  have htop : Subgroup.closure (Set.range uL) ⊔ Units.torsion L = ⊤ := by
    rw [hrange, ← MonoidHom.map_closure φU.toMonoidHom, ← htor, ← Subgroup.map_sup,
      Units.closure_fundSystem_sup_torsion_eq_top,
      Subgroup.map_top_of_surjective φU.toMonoidHom φU.surjective]
  rw [← TauCeti.NumberField.Units.regOfFamily_eq_regulator_iff.mpr htop]
  let w₀ : InfinitePlace K := NumberField.Units.dirichletUnitTheorem.w₀ (K := K)
  let eSub : {w : InfinitePlace K // w ≠ w₀} ≃ {v : InfinitePlace L // v ≠ eInf w₀} :=
    eInf.subtypeEquiv fun w ↦ not_congr eInf.apply_eq_iff_eq.symm
  let gK : {w : InfinitePlace K // w ≠ w₀} ≃ Fin (Units.rank K) := (Units.equivFinRank K).symm
  rw [Units.regulator_eq_det K w₀ gK,
    Units.regOfFamily_eq_det uL (eInf w₀) (eSub.symm.trans (gK.trans (finCongr hrk))),
    ← Matrix.det_reindex_self eSub]
  congr 1
  congr 1
  ext j v
  rw [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.of_apply, Matrix.of_apply]
  have hw_eq : (eSub.symm v).1 = v.1.comap (e : K →+* L) := rfl
  have hmult : (eSub.symm v).1.mult = v.1.mult := by
    rw [hw_eq, InfinitePlace.mult, InfinitePlace.mult, InfinitePlace.isReal_comap_iff e]
  have hval : (eSub.symm v).1 (Units.fundSystem K (gK (eSub.symm j)) : K) =
      v.1 (uL ((eSub.symm.trans (gK.trans (finCongr hrk))) j) : L) := by
    rw [hw_eq, InfinitePlace.comap_apply]
    congr 1
  rw [hmult, hval]

private theorem meromorphic_dedekindZetaMulSubOne (K : Type*) [Field K] [NumberField K] :
    Meromorphic (NumberField.Hecke.dedekindZetaMulSubOne K) := fun z ↦ by
  have hev : ∀ a : ℂ, ∀ᶠ w in 𝓝[≠] z, w ≠ a := fun a ↦
    if hza : z = a then hza ▸ self_mem_nhdsWithin else nhdsWithin_le_nhds (isOpen_ne.mem_nhds hza)
  have heq : NumberField.Hecke.dedekindZetaMulSubOne K =ᶠ[𝓝[≠] z]
      fun w ↦ (w - 1) * NumberField.Hecke.dedekindZetaCont K w := by
    filter_upwards [hev 0, hev 1] with w hw0 hw1
    exact NumberField.Hecke.dedekindZetaMulSubOne_eq_mul hw0 hw1
  rw [MeromorphicAt.meromorphicAt_congr heq]
  exact ((analyticAt_id.sub analyticAt_const).meromorphicAt).mul
    (NumberField.Hecke.meromorphic_dedekindZetaCont z)

/-- Value of `cmUnitaryLFunc F E 1 1` as the ratio of Dedekind zeta residues `κ_E / κ_F`. -/
@[scoped simp]
theorem cmUnitaryLFunc_one_one_eq_residue_div (F E : Type*) [Field F] [NumberField F]
    [Field E] [NumberField E] :
    cmUnitaryLFunc F E 1 1 = (dedekindZeta_residue E : ℂ) / (dedekindZeta_residue F : ℂ) := by
  rw [cmUnitaryLFunc_odd F E odd_one]
  let g : ℂ → ℂ := fun z ↦
    NumberField.Hecke.dedekindZetaMulSubOne E z / NumberField.Hecke.dedekindZetaMulSubOne F z
  have hg_mero : Meromorphic g := fun z ↦
    (meromorphic_dedekindZetaMulSubOne E z).div (meromorphic_dedekindZetaMulSubOne F z)
  have hg_eqOn : Set.EqOn g (fun z ↦ dedekindZeta E z / dedekindZeta F z) {s : ℂ | 1 < s.re} :=
    fun s hs ↦ by
      have hs0 : s ≠ 0 := fun h ↦ by linarith [show 1 < s.re from hs, show s.re = 0 by simp [h]]
      have hs1 : s ≠ 1 := fun h ↦ by linarith [show 1 < s.re from hs, show s.re = 1 by simp [h]]
      dsimp only [g]
      rw [NumberField.Hecke.dedekindZetaMulSubOne_eq_mul hs0 hs1,
        NumberField.Hecke.dedekindZetaMulSubOne_eq_mul hs0 hs1,
        mul_div_mul_left _ _ (sub_ne_zero.mpr hs1),
        NumberField.Hecke.dedekindZetaCont_eq_dedekindZeta_of_one_lt_re hs,
        NumberField.Hecke.dedekindZetaCont_eq_dedekindZeta_of_one_lt_re hs]
  have hg_ana_gt1 : AnalyticOnNhd ℂ g {s : ℂ | 1 < s.re} := fun s hs ↦ by
    have hs_pos : 0 < s.re := zero_lt_one.trans hs
    have hs0 : s ≠ 0 := fun h ↦ by linarith [show 1 < s.re from hs, show s.re = 0 by simp [h]]
    have hs1 : s ≠ 1 := fun h ↦ by linarith [show 1 < s.re from hs, show s.re = 1 by simp [h]]
    refine (NumberField.Hecke.analyticOnNhd_dedekindZetaMulSubOne s hs_pos).div
      (NumberField.Hecke.analyticOnNhd_dedekindZetaMulSubOne s hs_pos) ?_
    rw [NumberField.Hecke.dedekindZetaMulSubOne_eq_mul hs0 hs1,
      NumberField.Hecke.dedekindZetaCont_eq_dedekindZeta_of_one_lt_re hs]
    exact mul_ne_zero (sub_ne_zero.mpr hs1) (TauCeti.dedekindZeta_ne_zero_of_one_lt_re hs)
  have h1_pos : (0 : ℝ) < (1 : ℂ).re := by simp
  have hg_ana_1 : AnalyticAt ℂ g 1 :=
    (NumberField.Hecke.analyticOnNhd_dedekindZetaMulSubOne 1 h1_pos).div
      (NumberField.Hecke.analyticOnNhd_dedekindZetaMulSubOne 1 h1_pos) <| by
        rw [NumberField.Hecke.dedekindZetaMulSubOne_one]
        exact Complex.ofReal_ne_zero.mpr (dedekindZeta_residue_ne_zero F)
  rw [TauCeti.meromorphicContinuation_apply hg_mero hg_ana_gt1 hg_eqOn hg_ana_1]
  dsimp only [g]
  rw [NumberField.Hecke.dedekindZetaMulSubOne_one, NumberField.Hecke.dedekindZetaMulSubOne_one]

private theorem cmVolFactorProd_one_zero_eq_rat {F E V : Type*}
    [Field F] [NumberField F] [IsTotallyReal F] [Field E] [NumberField E] [IsCMField E]
    [Algebra F E] [Algebra.IsQuadraticExtension F E] {σ : E ≃ₐ[F] E} (hσ : σ ≠ 1)
    [AddCommGroup V] [Module E V] [FiniteDimensional E V] (H : CMHermitianSpace F E σ V) :
    cmVolFactorProd F E hσ H 1 0 = (classNumber E : ℂ) /
      ((IsCMField.indexRealUnits E : ℂ) * (Units.torsionOrder E : ℂ) * (classNumber F : ℂ)) := by
  let dF : ℕ := Module.finrank ℚ F
  have hdF_split : dF = (dF - 1) + 1 := (Nat.sub_add_cancel Module.finrank_pos).symm
  have hDF_pos : (0 : ℝ) < ((discr F).natAbs : ℝ) :=
    Nat.cast_pos.mpr (Int.natAbs_pos.mpr (discr_ne_zero F))
  have hDE_pos : (0 : ℝ) < ((discr E).natAbs : ℝ) :=
    Nat.cast_pos.mpr (Int.natAbs_pos.mpr (discr_ne_zero E))
  have habs_int : ∀ z : ℤ, (z.natAbs : ℝ) = |(z : ℝ)| := fun z ↦ by
    rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
  have hDF_pow : (((discr F).natAbs : ℂ) ^ (-(1 : ℂ) / 2)) =
      (((Real.sqrt |(discr F : ℝ)|)⁻¹ : ℝ) : ℂ) := by
    rw [← habs_int (discr F), Real.sqrt_eq_rpow, Complex.ofReal_inv, ← Complex.ofReal_natCast,
      Complex.ofReal_cpow hDF_pos.le, ← Complex.cpow_neg]
    congr 1
    push_cast
    ring
  have hDE_pow : (((discr E).natAbs : ℂ) ^ ((1 : ℂ) / 2)) =
      ((Real.sqrt |(discr E : ℝ)| : ℝ) : ℂ) := by
    rw [← habs_int (discr E), Real.sqrt_eq_rpow, ← Complex.ofReal_natCast,
      Complex.ofReal_cpow hDE_pos.le]
    congr 1
    push_cast
    ring
  have hnrE_comp : InfinitePlace.nrComplexPlaces E = dF := by
    have h1 := (IsTotallyComplex.finrank E).symm
    have h2 := Module.finrank_mul_finrank ℚ F E
    rw [Algebra.IsQuadraticExtension.finrank_eq_two F E] at h2
    omega
  have hwF : Units.torsionOrder F = 2 := TauCeti.NumberField.Units.torsionOrder_eq_two_of_isReal
    (IsTotallyReal.isReal (Classical.arbitrary (InfinitePlace F)))
  let e : F ≃+* maximalRealSubfield E := CMExtension.equivMaximalRealSubfield F E
  have hrk : Units.rank E = dF - 1 := by
    let eInf : InfinitePlace F ≃ InfinitePlace (maximalRealSubfield E) :=
      { toFun := fun w ↦ w.comap e.symm.toRingHom, invFun := fun v ↦ v.comap e.toRingHom
        left_inv := fun w ↦ InfinitePlace.ext _ _ fun x ↦ by simp
        right_inv := fun v ↦ InfinitePlace.ext _ _ fun y ↦ by simp }
    rw [← IsCMField.units_rank_eq_units_rank E, Units.rank, ← Fintype.card_congr eInf,
      InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces,
      IsTotallyReal.nrComplexPlaces_eq_zero F, add_zero, (IsTotallyReal.finrank F).symm]
  have hreg_div := IsCMField.regulator_div_regulator_eq_two_pow_mul_indexRealUnits_inv E
  rw [hrk, ← regulator_eq_of_ringEquiv e] at hreg_div
  have hRF_ne : Units.regulator F ≠ 0 := (Units.regulator_pos F).ne'
  have hRE_eq : Units.regulator E =
      (2 : ℝ) ^ (dF - 1) * (IsCMField.indexRealUnits E : ℝ)⁻¹ * Units.regulator F :=
    (div_eq_iff hRF_ne).mp hreg_div
  have hQ_pos : 0 < IsCMField.indexRealUnits E := by
    rcases IsCMField.indexRealUnits_eq_one_or_two E with h1 | h2
    · omega
    · omega
  rw [cmVolFactorProd_def, Finset.Icc_self, Finset.prod_singleton,
    ite_eq_right (Nat.not_even_iff_odd.mpr odd_one), mul_one, cmVolFactorA_def, Nat.cast_one,
    zero_add, mul_zero, zero_add, one_mul, one_mul, Complex.Gamma_one, one_pow, mul_one,
    Complex.cpow_natCast, hDF_pow, hDE_pow, cmUnitaryLFunc_one_one_eq_residue_div]
  have h2_split : (2 : ℝ) ^ dF = (2 : ℝ) ^ (dF - 1) * 2 := by
    conv_lhs => rw [hdF_split]
    rw [pow_add, pow_one]
  have hreal_id :
      ((Real.sqrt |(discr F : ℝ)|)⁻¹ * Real.sqrt |(discr E : ℝ)| *
          (dedekindZeta_residue E / dedekindZeta_residue F)) / ((2 : ℝ) ^ dF * Real.pi ^ dF) =
      (classNumber E : ℝ) /
        ((IsCMField.indexRealUnits E : ℝ) * (Units.torsionOrder E : ℝ) * (classNumber F : ℝ)) := by
    rw [dedekindZeta_residue_def E, dedekindZeta_residue_def F, (IsTotallyReal.finrank F).symm,
      IsTotallyReal.nrComplexPlaces_eq_zero F, IsTotallyComplex.nrRealPlaces_eq_zero E,
      hnrE_comp, hwF, pow_zero, one_mul, pow_zero, mul_one, mul_pow, h2_split, hRE_eq]
    have hhF_ne : (classNumber F : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (classNumber_pos F).ne'
    have hwE_ne : (Units.torsionOrder E : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Units.torsionOrder_pos E).ne'
    have hQ_ne : (IsCMField.indexRealUnits E : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hQ_pos.ne'
    have hπ_ne : Real.pi ^ dF ≠ 0 := pow_ne_zero dF Real.pi_ne_zero
    have h2_ne : (2 : ℝ) ^ (dF - 1) ≠ 0 := pow_ne_zero _ two_ne_zero
    have hsF_ne : Real.sqrt |(discr F : ℝ)| ≠ 0 :=
      (Real.sqrt_pos.mpr (habs_int (discr F) ▸ hDF_pos)).ne'
    have hsE_ne : Real.sqrt |(discr E : ℝ)| ≠ 0 :=
      (Real.sqrt_pos.mpr (habs_int (discr E) ▸ hDE_pos)).ne'
    field_simp [hRF_ne, hhF_ne, hwE_ne, hQ_ne, hπ_ne, h2_ne, hsF_ne, hsE_ne]
    push_cast
    ring
  simpa only [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_ofNat,
    Complex.ofReal_natCast] using congrArg (Complex.ofReal : ℝ → ℂ) hreal_id

private theorem cmHermitianGenusMass_rank_one_eq_card_div_torsionOrder {F E V : Type*}
    [Field F] [NumberField F] [IsTotallyReal F] [Field E] [NumberField E] [IsTotallyComplex E]
    [Algebra F E] [Algebra.IsQuadraticExtension F E] {σ : E ≃ₐ[F] E} (hσ : σ ≠ 1)
    [AddCommGroup V] [Module E V] [FiniteDimensional E V] [Module F V] [IsScalarTower F E V]
    [Module (𝓞 E) V] [IsScalarTower (𝓞 E) E V]
    (H : CMHermitianSpace F E σ V) (hpos : H.IsTotallyPosDef) (hrk : Module.finrank E V = 1)
    (L : Submodule (𝓞 E) V) (hfull : IsFullOELattice (E := E) L) :
    cmHermitianGenusMass H L =
      (Nat.card (CMHermitianGenusClass H L) : ℚ) / (Units.torsionOrder E : ℚ) := by
  have : Finite (CMHermitianGenusClass H L) :=
    finite_cmHermitianGenusClass_of_isTotallyPosDef hσ H hpos L hfull
  let _ : Fintype (CMHermitianGenusClass H L) := Fintype.ofFinite _
  rw [cmHermitianGenusMass_eq_sum_of_fintype]
  have hconst : ∀ c : CMHermitianGenusClass H L,
      (cmGenusClassAutCard H L c : ℚ)⁻¹ = (Units.torsionOrder E : ℚ)⁻¹ := fun c ↦ by
    obtain ⟨L', rfl⟩ := Quotient.exists_rep c
    rw [cmGenusClassAutCard_mk, natCard_cmLatticeAut_eq_torsionOrder_of_rank_one hσ H hrk L'.1
      (isFullOELattice_of_inSameCMHermitianGenus hσ H hfull L'.2)]
  simp_rw [hconst]
  rw [Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card, nsmul_eq_mul, div_eq_mul_inv]

end AnalyticVolumeFactor

/-- **Universal Rank-`1` CM Hermitian Genus Mass Formula**: over any CM quadratic extension `E / F`
(`σ ≠ 1`, `F` totally real, `E` totally complex), for *every* totally positive-definite
`CMHermitianSpace` `(V, H)` of dimension `1` over `E` and *every* full `𝓞 E`-lattice `L ⊆ V`, the
rational genus mass `cmHermitianGenusMass H L` equals
`(2 / 2 ^ (ramifiedSupport F E).card) * cmVolFactorProd F E hσ H 1 0`. -/
theorem cmHermitianGenusMass_rank_one_eq
    {F E : Type*} [Field F] [NumberField F] [IsTotallyReal F]
    [Field E] [NumberField E] [IsTotallyComplex E] [Algebra F E]
    [Algebra.IsQuadraticExtension F E] {σ : E ≃ₐ[F] E} (hσ : σ ≠ 1)
    {V : Type*} [AddCommGroup V] [Module E V] [FiniteDimensional E V]
    [Module F V] [IsScalarTower F E V] [Module (𝓞 E) V] [IsScalarTower (𝓞 E) E V]
    (H : CMHermitianSpace F E σ V) (hpos : H.IsTotallyPosDef)
    (hrk : Module.finrank E V = 1)
    (L : Submodule (𝓞 E) V) (hfull : IsFullOELattice (E := E) L) :
    (cmHermitianGenusMass H L : ℂ) =
      ((2 : ℂ) / (2 : ℂ) ^ (TauCeti.NumberField.ramifiedSupport F E).card) *
        cmVolFactorProd F E hσ H 1 0 := by
  have : IsCMField E := IsCMField.ofCMExtension F E
  rw [cmHermitianGenusMass_rank_one_eq_card_div_torsionOrder hσ H hpos hrk L hfull,
    cmVolFactorProd_one_zero_eq_rat hσ H, Rat.cast_div, Rat.cast_natCast, Rat.cast_natCast]
  have hcard_id : (Nat.card (CMHermitianGenusClass H L) : ℂ) * (IsCMField.indexRealUnits E : ℂ) *
      (classNumber F : ℂ) * (2 : ℂ) ^ (TauCeti.NumberField.ramifiedSupport F E).card =
      2 * (classNumber E : ℂ) := by
    exact_mod_cast natCard_cmHermitianGenusClass_rank_one_mul_eq hσ H hrk L hfull
  have hQ_pos : 0 < IsCMField.indexRealUnits E := by
    rcases IsCMField.indexRealUnits_eq_one_or_two E with h1 | h2
    · omega
    · omega
  have h2_ne : (2 : ℂ) ^ (TauCeti.NumberField.ramifiedSupport F E).card ≠ 0 :=
    pow_ne_zero _ two_ne_zero
  have hQ_ne : (IsCMField.indexRealUnits E : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hQ_pos.ne'
  have hwE_ne : (Units.torsionOrder E : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Units.torsionOrder_pos E).ne'
  have hhF_ne : (classNumber F : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (classNumber_pos F).ne'
  field_simp [h2_ne, hQ_ne, hwE_ne, hhF_ne]
  linear_combination hcard_id

end PaperLib.NumberTheory.ShimuraVariety.HermitianGenusMass.RankOneMass
