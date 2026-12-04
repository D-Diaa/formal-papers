module

public import PaperLib.NumberTheory.Iwasawa.TateTwistCohomology.UnramifiedFieldTransport

import PaperLib.NumberTheory.Iwasawa.SouleChernSurjectivity.BrauerTorsionKernel
import PaperLib.NumberTheory.Iwasawa.SouleChernSurjectivity.CoprimeGaloisDescent
import Mathlib.FieldTheory.Galois.Profinite
import Mathlib.FieldTheory.Normal.Closure
import Mathlib.FieldTheory.SeparableClosure
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Mathlib.NumberTheory.NumberField.ClassNumber
import Mathlib.RingTheory.DedekindDomain.AdicValuation.Completion
import Mathlib.RingTheory.DedekindDomain.AdicValuation.Ramification
import Mathlib.RingTheory.DedekindDomain.AdicValuation.Valuation
import Mathlib.RingTheory.Invariant.Basic
import Mathlib.Tactic.NormNum.Prime
import TauCeti.FieldTheory.Galois.Quotient
import TauCeti.FieldTheory.GaloisCohomology.Hilbert90
import TauCeti.NumberTheory.ClassFieldTheory.Brauer.BaseChange
import TauCeti.NumberTheory.ClassFieldTheory.Brauer.UnitsLayer
import TauCeti.NumberTheory.NumberField.LocalGlobal.AbsoluteGaloisGroup
import TauCeti.NumberTheory.NumberField.SplitsCompletely.GaloisClosure
import TauCeti.NumberTheory.RamificationInertia.Galois
import TauCeti.NumberTheory.RamificationInertia.Tower
import TauCeti.NumberTheory.RamificationInertia.Unramified
import TauCeti.RepresentationTheory.Homological.ContCohomology.CohomologyComparison
import TauCeti.RepresentationTheory.Homological.ContCohomology.FiniteQuotient.DegreeTwoDescent
import TauCeti.RepresentationTheory.Homological.ContCohomology.GroupCohomologyIso.CoeffMap
import TauCeti.RepresentationTheory.Homological.ContCohomology.H1.ZMod
import TauCeti.RepresentationTheory.Homological.ContCohomology.Inflation.Basic
import TauCeti.RingTheory.DedekindDomain.AdicValuation.RamificationIndex
import TauCeti.RingTheory.DedekindDomain.Different.Derivative
import TauCeti.RingTheory.DedekindDomain.SInteger.SelmerGroup.NumberField
import TauCeti.RingTheory.DedekindDomain.ValuationOfNeZero
import TauCeti.RingTheory.RootsOfUnity.AlgebraicallyClosed

/-!
# Hermite–Minkowski–Kummer $H^1$ Finiteness and the Unramified Kummer–Class–Brauer Sandwich

Building on `Iwasawa.UnramifiedFieldTransport`, this
module proves under standard Lean axioms alone (`propext`, `Classical.choice`, `Quot.sound`) the
finiteness of continuous Galois cohomology $H^1(G_{F, S}, (\mathbb{Z}/\ell^n\mathbb{Z})(r))$ and
the Kummer–Class–Brauer sandwich for $H^2(G_{F, S}, (\mathbb{Z}/\ell^n\mathbb{Z})(r))$ without
importing `SouleEtaleChern`.
-/

public section

noncomputable section

open Function IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField Polynomial
open TauCeti TauCeti.ContCohomology
open PaperLib.NumberTheory.Iwasawa.CyclotomicTwist PaperLib.Iwasawa.TateTwistTower
  PaperLib.Iwasawa.TateTwistCohomology
open PaperLib.NumberTheory.Iwasawa.UnramifiedFieldTransport
open scoped PaperLib.NumberTheory.Iwasawa.UnramifiedFieldTransport NumberField Topology

namespace PaperLib.NumberTheory.Iwasawa.UnramifiedBrauerSandwich

attribute [local instance]
  ModPowTateTwist.instAddCommGroup
  ModPowTateTwist.instTopologicalSpace
  ModPowTateTwist.instDiscreteTopology
  ModPowTateTwist.instIsTopologicalAddGroup
  ModPowTateTwist.instFinite
  ModPowTateTwist.instSubsingletonZero
  ModPowTateTwist.instSMulPadicInt
  ModPowTateTwist.instModulePadicInt
  ModPowTateTwist.instContinuousSMulPadicInt
  ModPowTateTwist.instSMulG
  ModPowTateTwist.instDistribMulActionG
  ModPowTateTwist.instSMulCommClassGPadicInt
  ModPowTateTwist.instContinuousSMulG

universe u

/-! ### 1. Hermite–Minkowski–Kummer Finiteness of Mod-`ℓⁿ` Degree-`1` Cohomology -/

section HermiteMinkowskiH1

/-- Mod-`ℓ` zpow invariance of `1` in `ZMod (ℓ ^ 1)`. -/
theorem toZModPow_one_zpow_eq_one_of_eq_one {ℓ : ℕ} [hℓ : Fact ℓ.Prime]
    {u : ℤ_[ℓ]ˣ} (hu : (u : ℤ_[ℓ]).toZModPow 1 = 1) (j : ℤ) :
    ((u ^ j : ℤ_[ℓ]ˣ) : ℤ_[ℓ]).toZModPow 1 = 1 := by
  have _ : NeZero (ℓ ^ 1) := ⟨pow_ne_zero 1 hℓ.out.ne_zero⟩
  cases j with
  | ofNat m =>
    change (((u ^ m : ℤ_[ℓ]ˣ) : ℤ_[ℓ])).toZModPow 1 = 1
    rw [Units.val_pow_eq_pow_val, map_pow, hu, one_pow]
  | negSucc m =>
    have hinv : ((u⁻¹ : ℤ_[ℓ]ˣ) : ℤ_[ℓ]).toZModPow 1 = 1 := by
      have hprod : (((u⁻¹ * u : ℤ_[ℓ]ˣ) : ℤ_[ℓ])).toZModPow 1 = 1 := by
        rw [inv_mul_cancel, Units.val_one, map_one]
      rw [Units.val_mul, map_mul, hu, mul_one] at hprod
      exact hprod
    change ((((u⁻¹) ^ (m + 1) : ℤ_[ℓ]ˣ) : ℤ_[ℓ])).toZModPow 1 = 1
    rw [Units.val_pow_eq_pow_val, map_pow, hinv, one_pow]

/-- Existence of the `ℓ`-th cyclotomic Galois subextension `F(ζ_ℓ)` inside
`sSup (unramifiedGenSet F S)` when `primeDivisorsSet F ℓ ⊆ S`. -/
theorem exists_cyclotomic_sSup_subextension (ℓ : ℕ) [hℓ : Fact ℓ.Prime]
    {F : Type u} [Field F] [NumberField F] {S : Set (HeightOneSpectrum (𝓞 F))}
    (hSℓ : primeDivisorsSet F ℓ ⊆ S) :
    ∃ (E₁ : IntermediateField F ↥(sSup (unramifiedGenSet F S))) (ζ₁ : E₁),
      FiniteDimensional F E₁ ∧ IsGalois F E₁ ∧ IsPrimitiveRoot ζ₁ ℓ ∧
      E₁.map (sSup (unramifiedGenSet F S)).val ∈ unramifiedGenSet F S ∧
      ∀ v : E₁.fixingSubgroup,
        (((sSupCyclotomicChar ℓ F S hSℓ v.1 : ℤ_[ℓ]ˣ) : ℤ_[ℓ]).toZModPow 1) = 1 := by
  let FS := sSup (unramifiedGenSet F S)
  have _ : Normal F ↥FS := normal_sSup_unramifiedGenSet F S
  have hl_ne : ℓ ≠ 0 := hℓ.out.ne_zero
  have _ : NeZero ℓ := ⟨hl_ne⟩
  have _ : NeZero (ℓ ^ 1) := ⟨pow_ne_zero 1 hl_ne⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot (AlgebraicClosure F) ℓ
  have hζ_mem : ζ ∈ FS :=
    kummer_unit_mem_sSup_unramifiedGenSet hSℓ 1 1 (by simpa using hζ.pow_eq_one)
  let ζFS : ↥FS := ⟨ζ, hζ_mem⟩
  let E₁ : IntermediateField F ↥FS := IntermediateField.adjoin F {ζFS}
  have hζFS : IsPrimitiveRoot ζFS ℓ :=
    ⟨Subtype.ext (by simpa [ζFS] using hζ.pow_eq_one), fun l hl ↦
      hζ.dvd_of_pow_eq_one l (by simpa [ζFS] using congrArg Subtype.val hl)⟩
  have hfinE₁ : FiniteDimensional F E₁ :=
    IntermediateField.adjoin.finiteDimensional ((hζFS.isIntegral hℓ.out.pos).tower_top)
  have hnorm_fix : E₁.fixingSubgroup.Normal :=
    ⟨fun σ hσ τ ⟨x, hx⟩ ↦ by
      have hmap : E₁.map τ⁻¹.toAlgHom ≤ E₁ := by
        rw [IntermediateField.adjoin_map, Set.image_singleton, IntermediateField.adjoin_le_iff,
          Set.singleton_subset_iff]
        have hpow : (τ⁻¹ ζFS) ^ ℓ = 1 := by rw [← map_pow, hζFS.pow_eq_one, map_one]
        obtain ⟨k, _, hk⟩ := (hζFS.isUnit_unit hl_ne).eq_pow_of_mem_rootsOfUnity
          (rootsOfUnity.mkOfPowEq (τ⁻¹ ζFS) hpow).2
        have hk' : τ⁻¹.toAlgHom ζFS = ζFS ^ k := by simpa using congrArg Units.val hk.symm
        rw [hk']
        exact pow_mem (IntermediateField.mem_adjoin_simple_self F ζFS) k
      have hτinv : τ⁻¹ x ∈ E₁ := hmap ⟨x, hx, rfl⟩
      have h1 : σ (τ⁻¹ x) = τ⁻¹ x := hσ ⟨τ⁻¹ x, hτinv⟩
      change τ (σ (τ⁻¹ x)) = x
      rw [h1]
      exact τ.apply_symm_apply x⟩
  have hgalE₁ : IsGalois F E₁ := (InfiniteGalois.normal_iff_isGalois E₁).mp hnorm_fix
  let ζ₁ : E₁ := ⟨ζFS, IntermediateField.mem_adjoin_simple_self F ζFS⟩
  have hζ₁ : IsPrimitiveRoot ζ₁ ℓ :=
    ⟨Subtype.ext (by simpa [ζ₁] using hζFS.pow_eq_one), fun l hl ↦
      hζFS.dvd_of_pow_eq_one l (by simpa [ζ₁] using congrArg Subtype.val hl)⟩
  let E₁bar : IntermediateField F (AlgebraicClosure F) := E₁.map FS.val
  have hE₁bar_eq : E₁bar = IntermediateField.adjoin F {ζ} := by
    dsimp only [E₁bar, E₁]
    rw [IntermediateField.adjoin_map, Set.image_singleton]
    rfl
  have hE₁bar_gen : E₁bar ∈ unramifiedGenSet F S := by
    rw [hE₁bar_eq]
    let K₁ := IntermediateField.adjoin F {ζ}
    have _ : FiniteDimensional F K₁ :=
      IntermediateField.adjoin.finiteDimensional ((hζ.isIntegral hℓ.out.pos).tower_top)
    have _ : NumberField K₁ := NumberField.of_module_finite F K₁
    have hgalK₁ : IsGalois F K₁ :=
      IsGalois.of_algEquiv ((E₁.equivMap FS.val).trans (IntermediateField.equivOfEq hE₁bar_eq))
    rw [mem_unramifiedGenSet_iff]
    refine ⟨inferInstance, hgalK₁, fun v hvS ↦ ?_⟩
    have hlv : (ℓ : 𝓞 F) ∉ v.asIdeal := fun hm ↦ hvS (hSℓ (mem_primeDivisorsSet_iff.mpr hm))
    let ζK₁ : K₁ := ⟨ζ, IntermediateField.mem_adjoin_simple_self F ζ⟩
    exact isUnramifiedIn_of_pow_unit hl_ne (u := 1)
      (Subtype.ext (by simpa [ζK₁] using hζ.pow_eq_one))
      (adjoin_coe_eq_top_of_simple ζ) hlv
  refine ⟨E₁, ζ₁, hfinE₁, hgalE₁, hζ₁, hE₁bar_gen, fun v ↦ ?_⟩
  obtain ⟨σG, hσ⟩ := AlgEquiv.restrictNormalHom_surjective (AlgebraicClosure F) v.1
  let σ : Field.absoluteGaloisGroup F := σG
  have hv_fix : v.1 ζFS = ζFS := v.2 ζ₁
  have hσ_fix : σG ζ = ζ := by
    have hcomm : ((AlgEquiv.restrictNormalHom ↥FS σG ζFS : ↥FS) : AlgebraicClosure F) = σG ζ :=
      σG.restrictNormal_commutes ↥FS ζFS
    rw [hσ] at hcomm
    exact hcomm.symm.trans (congrArg Subtype.val hv_fix)
  rw [← hσ, sSupCyclotomicChar_restrictNormal ℓ F S hSℓ σ, localCyclotomicCharacter_apply]
  have hζ_pow1 : ζ ^ ℓ ^ 1 = 1 := by
    rw [pow_one]
    exact hζ.pow_eq_one
  have hspec := cyclotomicCharacter.spec ℓ σ.toRingEquiv ζ hζ_pow1
  change σG ζ =
    ζ ^ (((cyclotomicCharacter (AlgebraicClosure F) ℓ σ.toRingEquiv : ℤ_[ℓ]ˣ) :
      ℤ_[ℓ]).toZModPow 1).val at hspec
  rw [hσ_fix] at hspec
  have hexp : ζ ^ (1 : ZMod (ℓ ^ 1)).val =
      ζ ^ (((cyclotomicCharacter (AlgebraicClosure F) ℓ σ.toRingEquiv : ℤ_[ℓ]ˣ) :
        ℤ_[ℓ]).toZModPow 1).val := by
    have h1lt : 1 < ℓ ^ 1 := by
      rw [pow_one]
      exact hℓ.out.one_lt
    rw [ZMod.val_one'' h1lt.ne', pow_one]
    exact hspec
  have hb1 : (1 : ZMod (ℓ ^ 1)).val < ℓ := (ZMod.val_lt (1 : ZMod (ℓ ^ 1))).trans_eq (pow_one ℓ)
  have hb2 : (((cyclotomicCharacter (AlgebraicClosure F) ℓ σ.toRingEquiv : ℤ_[ℓ]ˣ) :
      ℤ_[ℓ]).toZModPow 1).val < ℓ :=
    (ZMod.val_lt (((cyclotomicCharacter (AlgebraicClosure F) ℓ σ.toRingEquiv : ℤ_[ℓ]ˣ) :
      ℤ_[ℓ]).toZModPow 1)).trans_eq (pow_one ℓ)
  exact (ZMod.val_injective _ (hζ.pow_inj hb1 hb2 hexp)).symm

private lemma exists_cyclic_kummer_eigenvector {K M : Type u} [Field K] [Field M] [Algebra K M]
    [FiniteDimensional K M] [IsGalois K M] {ℓ : ℕ} [hℓ : Fact ℓ.Prime] {ζ : K}
    (hζ : IsPrimitiveRoot ζ ℓ) (χM : Gal(M/K) →* Multiplicative (ZMod ℓ))
    (hχM_surj : Function.Surjective χM) :
    ∃ (v : Mˣ) (a : Kˣ), (v : M) ^ ℓ = algebraMap K M (a : K) ∧
      ∀ γ : Gal(M/K),
        γ (v : M) = algebraMap K M (ζ ^ (Multiplicative.toAdd (χM γ)).val) * (v : M) := by
  have _ : NeZero ℓ := ⟨hℓ.out.ne_zero⟩
  let N : Subgroup Gal(M/K) := χM.ker
  let L : IntermediateField K M := IntermediateField.fixedField N
  have hfixL : L.fixingSubgroup = N := IntermediateField.fixingSubgroup_fixedField N
  have hnormL_fix : L.fixingSubgroup.Normal := by
    rw [hfixL]
    infer_instance
  have _ : IsGalois K L := (InfiniteGalois.normal_iff_isGalois L).mp hnormL_fix
  have _ : FiniteDimensional K L := Module.Finite.left K L M
  let eQuot : Gal(L/K) ≃* Gal(M/K) ⧸ N :=
    (quotientFixingSubgroupEquiv K M L).symm.toMulEquiv.trans
      (QuotientGroup.quotientMulEquivOfEq hfixL)
  let eGal : Gal(L/K) ≃* Multiplicative (ZMod ℓ) :=
    eQuot.trans (QuotientGroup.quotientKerEquivOfSurjective χM hχM_surj)
  have heGal_res : ∀ γ : Gal(M/K), eGal (AlgEquiv.restrictNormalHom L γ) = χM γ := fun γ ↦ by
    change (QuotientGroup.quotientKerEquivOfSurjective χM hχM_surj)
        ((QuotientGroup.quotientMulEquivOfEq hfixL)
          ((quotientFixingSubgroupEquiv K M L).symm (AlgEquiv.restrictNormalHom L γ))) = χM γ
    rw [quotientFixingSubgroupEquiv_symm_restrictNormalHom]
    rfl
  let σ₀ : Gal(L/K) := eGal.symm (Multiplicative.ofAdd (1 : ZMod ℓ))
  have hcard_gal : Nat.card Gal(L/K) = ℓ := by
    rw [Nat.card_congr (eGal.toEquiv.trans Multiplicative.toAdd), Nat.card_zmod]
  have hσ₀_gen : ∀ σ' : Gal(L/K), σ' ∈ Subgroup.zpowers σ₀ := fun σ' ↦ by
    refine ⟨((Multiplicative.toAdd (eGal σ')).val : ℤ), ?_⟩
    dsimp only
    apply eGal.injective
    rw [zpow_natCast, map_pow, MulEquiv.apply_symm_apply]
    apply Multiplicative.toAdd.injective
    rw [toAdd_pow, toAdd_ofAdd, nsmul_one, ZMod.natCast_zmod_val]
  have hord_σ₀ : orderOf σ₀ = ℓ := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hσ₀_gen, hcard_gal]
  have hroot : Polynomial.IsRoot (minpoly K σ₀.toLinearMap) ζ := by
    simpa [minpoly_algEquiv_toLinearMap σ₀ (isOfFinOrder_of_finite σ₀), hord_σ₀,
      sub_eq_zero] using hζ.pow_eq_one
  obtain ⟨vL, hvL⟩ := (Module.End.hasEigenvalue_of_isRoot hroot).exists_hasEigenvector
  have hvL_pow_apply : ∀ m : ℕ, (σ₀ ^ m) vL = (ζ ^ m) • vL := fun m ↦ by
    have hp := hvL.pow_apply m
    rwa [← AlgEquiv.pow_toLinearMap, AlgEquiv.toLinearMap_apply] at hp
  have hvL_ne : vL ≠ 0 := hvL.2
  have hvL_pow_bot : vL ^ ℓ ∈ (⊥ : IntermediateField K L) := by
    rw [← OrderIso.map_bot IsGalois.intermediateFieldEquivSubgroup.symm]
    intro ⟨σ', _⟩
    obtain ⟨m, rfl⟩ := mem_powers_iff_mem_zpowers.mpr (hσ₀_gen σ')
    change (σ₀ ^ m) (vL ^ ℓ) = vL ^ ℓ
    rw [map_pow, hvL_pow_apply m, smul_pow, ← pow_mul, mul_comm m ℓ, pow_mul,
      hζ.pow_eq_one, one_pow, one_smul]
  obtain ⟨a₀, ha₀⟩ := IntermediateField.mem_bot.mp hvL_pow_bot
  have ha₀_ne : a₀ ≠ 0 := fun h0 ↦ by
    rw [h0, map_zero] at ha₀
    exact pow_ne_zero ℓ hvL_ne ha₀.symm
  let a : Kˣ := Units.mk0 a₀ ha₀_ne
  have hvM_ne : (vL : M) ≠ 0 := fun h0 ↦ hvL_ne (Subtype.ext h0)
  let v : Mˣ := Units.mk0 (vL : M) hvM_ne
  refine ⟨v, a, congrArg Subtype.val ha₀.symm, fun γ ↦ ?_⟩
  let m : ℕ := (Multiplicative.toAdd (χM γ)).val
  have hresL : AlgEquiv.restrictNormalHom L γ = σ₀ ^ m := by
    apply eGal.injective
    rw [heGal_res, map_pow, MulEquiv.apply_symm_apply]
    apply Multiplicative.toAdd.injective
    rw [toAdd_pow, toAdd_ofAdd, nsmul_one, ZMod.natCast_zmod_val]
  have hcomm : ((AlgEquiv.restrictNormalHom L γ vL) : M) = γ (vL : M) :=
    γ.restrictNormal_commutes L vL
  change γ (vL : M) = algebraMap K M (ζ ^ m) * (vL : M)
  rw [← hcomm, hresL, hvL_pow_apply m, Algebra.smul_def]
  rfl

private lemma exists_kummer_eigenvector_of_character (ℓ : ℕ) [hℓ : Fact ℓ.Prime]
    {F FS : Type u} [Field F] [CharZero F] [Field FS] [Algebra F FS] [IsGalois F FS]
    {E₁ : IntermediateField F FS}
    {ζ₁ : E₁} [FiniteDimensional F E₁] (hζ₁ : IsPrimitiveRoot ζ₁ ℓ)
    (ψ : E₁.fixingSubgroup →ₜ* Multiplicative (ZMod ℓ)) :
    ∃ (v : FSˣ) (a : E₁ˣ),
      ((v : FS) ^ ℓ = ((a : E₁) : FS)) ∧
      ∀ τ : E₁.fixingSubgroup,
        (τ.1 : Gal(FS/F)) (v : FS) =
          ((ζ₁ : E₁) : FS) ^ (Multiplicative.toAdd (ψ τ)).val * (v : FS) := by
  have _ : NeZero ℓ := ⟨hℓ.out.ne_zero⟩
  by_cases htriv : ∀ τ : E₁.fixingSubgroup, ψ τ = 1
  · refine ⟨1, 1, by simp, fun τ ↦ ?_⟩
    rw [htriv τ, toAdd_one, ZMod.val_zero, pow_zero, one_mul]
    exact map_one τ.1
  · push Not at htriv
    obtain ⟨τ₀, hτ₀⟩ := htriv
    have hψ_surj : Function.Surjective ψ := fun y ↦ by
      let c₀ : ZMod ℓ := Multiplicative.toAdd (ψ τ₀)
      have hc₀ : c₀ ≠ 0 := fun h0 ↦ hτ₀ (Multiplicative.toAdd.injective (h0.trans toAdd_one.symm))
      let m : ℕ := (Multiplicative.toAdd y * c₀⁻¹).val
      refine ⟨τ₀ ^ m, Multiplicative.toAdd.injective ?_⟩
      rw [map_pow, toAdd_pow, nsmul_eq_mul, ZMod.natCast_zmod_val, inv_mul_cancel_right₀ hc₀]
    have hopen_V : IsOpen (E₁.fixingSubgroup : Set Gal(FS/F)) := E₁.fixingSubgroup_isOpen
    let W : Subgroup Gal(FS/F) := ψ.toMonoidHom.ker.map E₁.fixingSubgroup.subtype
    have hopen_ker : IsOpen (ψ.toMonoidHom.ker : Set E₁.fixingSubgroup) :=
      ψ.continuous.isOpen_preimage {1} (isOpen_discrete _)
    have hopen_W : IsOpen (W : Set Gal(FS/F)) := hopen_V.isOpenMap_subtype_val _ hopen_ker
    have hnhds : (W : Set Gal(FS/F)) ∈ 𝓝 1 := hopen_W.mem_nhds W.one_mem
    rw [krullTopology_mem_nhds_one_iff] at hnhds
    obtain ⟨L₀, hfinL₀, hL₀_le⟩ := hnhds
    have _ : FiniteDimensional F L₀ := hfinL₀
    let K₀ : IntermediateField F FS := E₁ ⊔ L₀
    let M : IntermediateField F FS := IntermediateField.normalClosure F K₀ FS
    have _ : FiniteDimensional F M := normalClosure.is_finiteDimensional F K₀ FS
    have _ : Normal F M := normalClosure.normal F K₀ FS
    have _ : IsGalois F M :=
      { to_isSeparable := Algebra.IsSeparable.of_integral F M
        to_normal := inferInstance }
    have hE₁_le_M : E₁ ≤ M := (le_sup_left : E₁ ≤ K₀).trans (IntermediateField.le_normalClosure K₀)
    have hL₀_le_M : L₀ ≤ M := (le_sup_right : L₀ ≤ K₀).trans (IntermediateField.le_normalClosure K₀)
    have hM_fix_le_W : M.fixingSubgroup ≤ W :=
      (IntermediateField.fixingSubgroup_antitone hL₀_le_M).trans hL₀_le
    let _ : Algebra E₁ M := (IntermediateField.inclusion hE₁_le_M).toRingHom.toAlgebra
    have _ : IsScalarTower F E₁ M := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
    have _ : IsGalois E₁ M := IsGalois.tower_top_of_isGalois F E₁ M
    have _ : FiniteDimensional E₁ M := Module.Finite.of_restrictScalars_finite F E₁ M
    let toGalME₁ : E₁.fixingSubgroup → Gal(M/E₁) := fun τ ↦
      { AlgEquiv.restrictNormalHom M τ.1 with
        commutes' := fun x ↦ Subtype.ext <|
          (τ.1.restrictNormal_commutes M ⟨x.1, hE₁_le_M x.2⟩).trans (τ.2 x) }
    have htoGal_val : ∀ (τ : E₁.fixingSubgroup) (y : M),
        ((toGalME₁ τ y) : FS) = τ.1 y.1 := fun τ y ↦ τ.1.restrictNormal_commutes M y
    let resME₁ : E₁.fixingSubgroup →* Gal(M/E₁) :=
      { toFun := toGalME₁
        map_one' := AlgEquiv.ext fun y ↦ Subtype.ext (htoGal_val 1 y)
        map_mul' := fun τ₁ τ₂ ↦ AlgEquiv.ext fun y ↦ Subtype.ext (by
          rw [AlgEquiv.mul_apply, htoGal_val, htoGal_val, htoGal_val]
          rfl) }
    have hres_surj : Function.Surjective resME₁ := fun γ ↦ by
      let γF : Gal(M/F) :=
        { γ.toRingEquiv with
          commutes' := fun c ↦ by
            rw [IsScalarTower.algebraMap_apply F E₁ M]
            exact γ.commutes (algebraMap F E₁ c) }
      obtain ⟨g, hg⟩ := AlgEquiv.restrictNormalHom_surjective FS γF
      have hg_E₁ : g ∈ E₁.fixingSubgroup := fun x ↦ by
        change g x.1 = x.1
        have hcomm : ((AlgEquiv.restrictNormalHom M g ⟨x.1, hE₁_le_M x.2⟩) : FS) = g x.1 :=
          g.restrictNormal_commutes M ⟨x.1, hE₁_le_M x.2⟩
        rw [← hcomm, hg]
        exact congrArg Subtype.val (γ.commutes x)
      refine ⟨⟨g, hg_E₁⟩, AlgEquiv.ext fun y ↦ Subtype.ext ?_⟩
      change ((toGalME₁ ⟨g, hg_E₁⟩ y) : FS) = (γ y : FS)
      rw [htoGal_val]
      have hcomm : ((AlgEquiv.restrictNormalHom M g y) : FS) = g y.1 :=
        g.restrictNormal_commutes M y
      rw [← hcomm, hg]
      rfl
    have hker_le : resME₁.ker ≤ ψ.toMonoidHom.ker := fun τ hτ ↦ by
      have hfixM : τ.1 ∈ M.fixingSubgroup := fun y ↦ by
        change τ.1 y.1 = y.1
        have hy : ((resME₁ τ y) : FS) = y.1 :=
          congrArg (fun φ : Gal(M/E₁) ↦ (φ y : FS)) hτ
        exact (htoGal_val τ y).symm.trans hy
      obtain ⟨τ', hτ'_ker, hτ'_eq⟩ := hM_fix_le_W hfixM
      exact (Subtype.ext hτ'_eq : τ' = τ) ▸ hτ'_ker
    let qMap : E₁.fixingSubgroup ⧸ resME₁.ker →* Multiplicative (ZMod ℓ) :=
      QuotientGroup.lift resME₁.ker ψ.toMonoidHom hker_le
    let χM : Gal(M/E₁) →* Multiplicative (ZMod ℓ) :=
      qMap.comp (QuotientGroup.quotientKerEquivOfSurjective resME₁ hres_surj).symm.toMonoidHom
    have hχM_res : ∀ τ : E₁.fixingSubgroup, χM (resME₁ τ) = ψ τ := fun τ ↦ by
      dsimp only [χM, qMap]
      rw [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
        QuotientGroup.quotientKerEquivOfSurjective_symm_apply]
      rfl
    have hχM_surj : Function.Surjective χM := fun y ↦ by
      obtain ⟨τ, rfl⟩ := hψ_surj y
      exact ⟨resME₁ τ, hχM_res τ⟩
    obtain ⟨vM, a, hvaM, hactM⟩ := exists_cyclic_kummer_eigenvector hζ₁ χM hχM_surj
    have hvFS_ne : ((vM : M) : FS) ≠ 0 := fun h0 ↦ Units.ne_zero vM (Subtype.ext h0)
    let v : FSˣ := Units.mk0 ((vM : M) : FS) hvFS_ne
    refine ⟨v, a, congrArg Subtype.val hvaM, fun τ ↦ ?_⟩
    have hk_eq : (Multiplicative.toAdd (χM (resME₁ τ))).val = (Multiplicative.toAdd (ψ τ)).val :=
      congrArg (fun z ↦ (Multiplicative.toAdd z).val) (hχM_res τ)
    have hval : ((resME₁ τ (vM : M)) : FS) =
        ((algebraMap E₁ M (ζ₁ ^ (Multiplicative.toAdd (χM (resME₁ τ))).val)) : FS) *
          (v : FS) :=
      congrArg Subtype.val (hactM (resME₁ τ))
    have halg_zeta : ((algebraMap E₁ M (ζ₁ ^ (Multiplicative.toAdd (χM (resME₁ τ))).val)) : FS) =
        ((ζ₁ : E₁) : FS) ^ (Multiplicative.toAdd (ψ τ)).val := by
      change ((ζ₁ ^ (Multiplicative.toAdd (χM (resME₁ τ))).val : E₁) : FS) = _
      rw [hk_eq]
      exact map_pow E₁.val ζ₁ (Multiplicative.toAdd (ψ τ)).val
    exact (htoGal_val τ (vM : M)).symm.trans (hval.trans (by rw [halg_zeta]))

private lemma mk_mem_selmerGroupAbove_of_root_in_sSup (ℓ : ℕ)
    {F : Type u} [Field F] [NumberField F] {S : Set (HeightOneSpectrum (𝓞 F))}
    {E₁ : IntermediateField F ↥(sSup (unramifiedGenSet F S))} [NumberField E₁]
    (hE₁_gen : E₁.map (sSup (unramifiedGenSet F S)).val ∈ unramifiedGenSet F S)
    {v : (↥(sSup (unramifiedGenSet F S)))ˣ} {a : E₁ˣ}
    (hva : (v : ↥(sSup (unramifiedGenSet F S))) ^ ℓ =
      ((a : E₁) : ↥(sSup (unramifiedGenSet F S)))) :
    (QuotientGroup.mk a : E₁ˣ ⧸ (powMonoidHom ℓ : E₁ˣ →* E₁ˣ).range) ∈
      selmerGroupAbove (𝓞 F) (𝓞 E₁) E₁ S ℓ := by
  let FS := sSup (unramifiedGenSet F S)
  obtain ⟨E', hE'_gen, hv_mem⟩ := exists_mem_unramifiedGenSet_of_mem_sSup (v : ↥FS).2
  let E₁bar : IntermediateField F (AlgebraicClosure F) := E₁.map FS.val
  let M : IntermediateField F (AlgebraicClosure F) := E₁bar ⊔ E'
  have hM_gen : M ∈ unramifiedGenSet F S := sup_mem_unramifiedGenSet hE₁_gen hE'_gen
  rcases mem_unramifiedGenSet_iff.mp hM_gen with ⟨hfinM, _, hurM⟩
  have _ : FiniteDimensional F M := hfinM
  have _ : NumberField M := NumberField.of_module_finite F M
  let ιE₁M : E₁ →ₐ[F] M :=
    (IntermediateField.inclusion (le_sup_left : E₁bar ≤ M)).comp (E₁.equivMap FS.val).toAlgHom
  let _ : Algebra E₁ M := ιE₁M.toRingHom.toAlgebra
  have _ : IsScalarTower F E₁ M := IsScalarTower.of_algebraMap_eq fun c ↦ (ιE₁M.commutes c).symm
  have _ : IsScalarTower (𝓞 F) (𝓞 E₁) (𝓞 M) := inferInstance
  have _ : Algebra.IsIntegral (𝓞 E₁) (𝓞 M) := Algebra.IsIntegral.of_finite (𝓞 E₁) (𝓞 M)
  have _ : FaithfulSMul (𝓞 E₁) (𝓞 M) := FaithfulSMul.of_field_isFractionRing (𝓞 E₁) (𝓞 M) E₁ M
  let vM_val : M := ⟨(v : ↥FS).1, (le_sup_right : E' ≤ M) hv_mem⟩
  have hvM_ne : vM_val ≠ 0 := fun h0 ↦
    Units.ne_zero v (Subtype.ext (by simpa [vM_val] using congrArg Subtype.val h0))
  let vM : Mˣ := Units.mk0 vM_val hvM_ne
  have hvM_pow : (vM : M) ^ ℓ = algebraMap E₁ M (a : E₁) :=
    Subtype.ext (by
      change (v : ↥FS).1 ^ ℓ = ((a : E₁) : ↥FS).1
      exact congrArg Subtype.val hva)
  rw [mem_selmerGroupAbove_iff]
  intro w hw
  rw [HeightOneSpectrum.valuationOfNeZeroMod_mk_eq_one_iff]
  have hv_notS : w.under (𝓞 F) ∉ S := fun hm ↦
    hw ((HeightOneSpectrum.mem_primesAbove_iff (𝓞 F) (𝓞 E₁) S w).mpr hm)
  obtain ⟨Q, hQ_under⟩ := HeightOneSpectrum.under_surjective (𝓞 E₁) (B := 𝓞 M) w
  have _ : Q.asIdeal.LiesOver w.asIdeal := (HeightOneSpectrum.under_eq_iff_liesOver).mp hQ_under
  have hQ_under_F : Q.under (𝓞 F) = w.under (𝓞 F) := by
    rw [← hQ_under]
    exact (HeightOneSpectrum.under_under (R := 𝓞 E₁) (A := 𝓞 F) (C := 𝓞 M) Q).symm
  have hQ_lies_F : Q.asIdeal.LiesOver (w.under (𝓞 F)).asIdeal :=
    (HeightOneSpectrum.under_eq_iff_liesOver).mp hQ_under_F
  have hram_F : Q.asIdeal.ramificationIdx (𝓞 F) = 1 :=
    (hurM (w.under (𝓞 F)) hv_notS).ramificationIdx_eq_one hQ_lies_F
  have hram_tower : Q.asIdeal.ramificationIdx (𝓞 F) =
      w.asIdeal.ramificationIdx (𝓞 F) * Q.asIdeal.ramificationIdx (𝓞 E₁) := by
    have _ : Q.asIdeal.LiesOver (w.under (𝓞 F)).asIdeal := hQ_lies_F
    exact Ideal.ramificationIdx_tower (R := 𝓞 F) w.asIdeal Q.asIdeal
  have hram_E₁ : Q.asIdeal.ramificationIdx (𝓞 E₁) = 1 := by
    rw [hram_F] at hram_tower
    have hp1 : 1 ≤ w.asIdeal.ramificationIdx (𝓞 F) :=
      Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hram_tower
    nlinarith
  have hval_over : w.valuation E₁ (a : E₁) ^ Q.asIdeal.ramificationIdx (𝓞 E₁) =
      Q.valuation M (algebraMap E₁ M (a : E₁)) :=
    HeightOneSpectrum.valuation_liesOver M w Q (a : E₁)
  rw [hram_E₁, pow_one, ← hvM_pow, map_pow] at hval_over
  have hval_units : w.valuationOfNeZero a = Q.valuationOfNeZero vM ^ ℓ := by
    apply WithZero.coe_inj.mp
    rw [HeightOneSpectrum.valuationOfNeZero_eq, WithZero.coe_pow,
      HeightOneSpectrum.valuationOfNeZero_eq]
    exact hval_over
  refine ⟨Multiplicative.toAdd (Q.valuationOfNeZero vM), ?_⟩
  rw [hval_units, toAdd_pow]
  ring

/-- Finiteness of the domain of an additive homomorphism from finiteness of its kernel and
codomain. -/
theorem finite_of_ker_and_codomain {B C : Type*} [AddCommGroup B] [AddCommGroup C]
    (g : B →+ C) [Finite g.ker] [Finite C] : Finite B := by
  have _ : Finite (B ⧸ g.ker) :=
    Finite.of_injective (QuotientAddGroup.kerLift g) (QuotientAddGroup.kerLift_injective g)
  let s : B ⧸ g.ker → B := Function.surjInv (QuotientAddGroup.mk'_surjective g.ker)
  have hs : ∀ q : B ⧸ g.ker, QuotientAddGroup.mk' g.ker (s q) = q :=
    Function.surjInv_eq (QuotientAddGroup.mk'_surjective g.ker)
  let emb : B → (B ⧸ g.ker) × g.ker := fun b ↦
    (QuotientAddGroup.mk' g.ker b,
      ⟨b - s (QuotientAddGroup.mk' g.ker b), by
        rw [← QuotientAddGroup.eq_zero_iff]
        change QuotientAddGroup.mk' g.ker (b - s (QuotientAddGroup.mk' g.ker b)) = 0
        rw [map_sub, hs, sub_self]⟩)
  refine Finite.of_injective emb fun b₁ b₂ h ↦ ?_
  have hq : QuotientAddGroup.mk' g.ker b₁ = QuotientAddGroup.mk' g.ker b₂ := congrArg Prod.fst h
  have hd : b₁ - s (QuotientAddGroup.mk' g.ker b₁) = b₂ - s (QuotientAddGroup.mk' g.ker b₂) :=
    congrArg (fun p : (B ⧸ g.ker) × g.ker ↦ (p.2 : B)) h
  rw [hq] at hd
  exact sub_left_inj.mp hd

/-- **Unconditional Hermite–Minkowski–Kummer finiteness of mod-`ℓ` Tate-twist `H¹`**:
for every prime `ℓ`, number field `F`, finite set of primes `S ⊇ primeDivisorsSet F ℓ`, and integer
weight `r`, `H1 Gal(↥(sSup (unramifiedGenSet F S))/F) (ModPowTateTwist χ r 1)` is finite. -/
theorem finite_h1_modPowTateTwist_one_sSup (ℓ : ℕ) [hℓ : Fact ℓ.Prime]
    {F : Type u} [Field F] [NumberField F]
    {S : Set (HeightOneSpectrum (𝓞 F))} (hSfin : S.Finite) (hSℓ : primeDivisorsSet F ℓ ⊆ S)
    (r : ℤ) :
    Finite (H1 Gal(↥(sSup (unramifiedGenSet F S))/F)
      (ModPowTateTwist (sSupCyclotomicChar ℓ F S hSℓ) r 1)) := by
  let FS := sSup (unramifiedGenSet F S)
  let G := Gal(↥FS/F)
  let χ := sSupCyclotomicChar ℓ F S hSℓ
  let M := ModPowTateTwist χ r 1
  have _ : NeZero ℓ := ⟨hℓ.out.ne_zero⟩
  have _ : NeZero (ℓ ^ 1) := ⟨pow_ne_zero 1 hℓ.out.ne_zero⟩
  obtain ⟨E₁, ζ₁, hfinE₁, hgalE₁, hζ₁, hE₁_gen, hχ_triv⟩ :=
    exists_cyclotomic_sSup_subextension ℓ hSℓ
  have _ : FiniteDimensional F E₁ := hfinE₁
  have _ : NumberField E₁ := NumberField.of_module_finite F E₁
  let V : Subgroup G := E₁.fixingSubgroup
  have _ : V.Normal := (InfiniteGalois.normal_iff_isGalois E₁).mpr hgalE₁
  have _ : Finite (G ⧸ V) :=
    Finite.of_equiv Gal(E₁/F) (quotientFixingSubgroupEquiv F _ E₁).symm.toEquiv
  have _ : V.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  have _ : Finite (FixedPoints.addSubgroup V M) := Subtype.finite
  have _ : Finite (explicitRes1 G M V).ker := finite_ker_explicitRes1 G M V
  have htriv_V : ∀ (v : V) (m : M), v • m = m := fun v m ↦ by
    apply ModPowTateTwist.ext
    change (v.1 • m).val = m.val
    rw [ModPowTateTwist.val_smul, charScalar_apply, charPow_apply,
      toZModPow_one_zpow_eq_one_of_eq_one (hχ_triv v) r, one_mul]
  let eZMod : M ≃+ ZMod ℓ :=
    (AddEquiv.mk ⟨ModPowTateTwist.val, ModPowTateTwist.mk, fun _ ↦ rfl, fun _ ↦ rfl⟩
      (fun _ _ ↦ rfl)).trans (ZMod.ringEquivCongr (pow_one ℓ)).toAddEquiv
  let toCMH : Multiplicative M →ₜ* Multiplicative (ZMod ℓ) :=
    ⟨eZMod.toMultiplicative.toMonoidHom, continuous_of_discreteTopology⟩
  let fromCMH : Multiplicative (ZMod ℓ) →ₜ* Multiplicative M :=
    ⟨eZMod.symm.toMultiplicative.toMonoidHom, continuous_of_discreteTopology⟩
  let homEquiv : (V →ₜ* Multiplicative M) ≃ (V →ₜ* Multiplicative (ZMod ℓ)) :=
    { toFun := fun f ↦ ContinuousMonoidHom.comp toCMH f
      invFun := fun g ↦ ContinuousMonoidHom.comp fromCMH g
      left_inv := fun f ↦
        ContinuousMonoidHom.ext fun v ↦ eZMod.toMultiplicative.symm_apply_apply (f v)
      right_inv := fun g ↦
        ContinuousMonoidHom.ext fun v ↦ eZMod.toMultiplicative.apply_symm_apply (g v) }
  have hS₁_fin : (HeightOneSpectrum.primesAbove (𝓞 F) (𝓞 E₁) S).Finite :=
    have _ : Algebra.IsIntegral (𝓞 F) (𝓞 E₁) := Algebra.IsIntegral.of_finite (𝓞 F) (𝓞 E₁)
    have _ : FaithfulSMul (𝓞 F) (𝓞 E₁) :=
      FaithfulSMul.of_field_isFractionRing (𝓞 F) (𝓞 E₁) F E₁
    HeightOneSpectrum.primesAbove_finite (𝓞 F) (𝓞 E₁) hSfin
  have _ : Finite (selmerGroupAbove (𝓞 F) (𝓞 E₁) E₁ S ℓ) := by
    rw [selmerGroupAbove_def]
    exact finite_selmerGroup_of_numberField E₁ _ ℓ hS₁_fin
  have hex_ev : ∀ ψ : V →ₜ* Multiplicative (ZMod ℓ),
      ∃ p : (↥FS)ˣ × E₁ˣ,
        ((p.1 : ↥FS) ^ ℓ = ((p.2 : E₁) : ↥FS)) ∧
        ∀ τ : V,
          (τ.1 : G) (p.1 : ↥FS) =
            ((ζ₁ : E₁) : ↥FS) ^ (Multiplicative.toAdd (ψ τ)).val * (p.1 : ↥FS) := fun ψ ↦ by
    obtain ⟨v, a, hva, hact⟩ := exists_kummer_eigenvector_of_character ℓ hζ₁ ψ
    exact ⟨(v, a), hva, hact⟩
  choose ev hev_pow hev_act using hex_ev
  let toSelmer : (V →ₜ* Multiplicative (ZMod ℓ)) → selmerGroupAbove (𝓞 F) (𝓞 E₁) E₁ S ℓ :=
    fun ψ ↦ ⟨QuotientGroup.mk (ev ψ).2,
      mk_mem_selmerGroupAbove_of_root_in_sSup ℓ hE₁_gen (hev_pow ψ)⟩
  have hinj_sel : Function.Injective toSelmer := fun ψ₁ ψ₂ heq ↦ by
    have hmk : (QuotientGroup.mk (ev ψ₁).2 : E₁ˣ ⧸ (powMonoidHom ℓ : E₁ˣ →* E₁ˣ).range) =
        QuotientGroup.mk (ev ψ₂).2 := congrArg Subtype.val heq
    obtain ⟨c, hc⟩ := QuotientGroup.eq.mp hmk
    change c ^ ℓ = ((ev ψ₁).2)⁻¹ * (ev ψ₂).2 at hc
    have ha₂ : (ev ψ₂).2 = (ev ψ₁).2 * c ^ ℓ := by rw [hc, mul_inv_cancel_left]
    let v₁ : ↥FS := (ev ψ₁).1
    let v₂ : ↥FS := (ev ψ₂).1
    let cFS : ↥FS := ((c : E₁) : ↥FS)
    let ζFS : ↥FS := ((ζ₁ : E₁) : ↥FS)
    have hζFS : IsPrimitiveRoot ζFS ℓ := hζ₁.map_of_injective E₁.val.injective
    have hv₁_ne : v₁ ≠ 0 := Units.ne_zero (ev ψ₁).1
    have hcFS_ne : cFS ≠ 0 := fun h0 ↦ Units.ne_zero c (Subtype.ext h0)
    have hprod_ne : v₁ * cFS ≠ 0 := mul_ne_zero hv₁_ne hcFS_ne
    have hratio : (v₂ / (v₁ * cFS)) ^ ℓ = 1 := by
      rw [div_pow, mul_pow, hev_pow ψ₂, hev_pow ψ₁, ha₂]
      have hval : (((((ev ψ₁).2 * c ^ ℓ : E₁ˣ) : E₁) : ↥FS)) =
          (((ev ψ₁).2 : E₁) : ↥FS) * cFS ^ ℓ := by simp [cFS]
      rw [hval, div_self (by
        rw [← hev_pow ψ₁, ← mul_pow]
        exact pow_ne_zero ℓ hprod_ne)]
    obtain ⟨k, _, hk⟩ := (hζFS.isUnit_unit hℓ.out.ne_zero).eq_pow_of_mem_rootsOfUnity
      (rootsOfUnity.mkOfPowEq (v₂ / (v₁ * cFS)) hratio).2
    have hdiv : v₂ / (v₁ * cFS) = ζFS ^ k := by simpa using congrArg Units.val hk.symm
    let uE₁ : E₁ := ζ₁ ^ k * (c : E₁)
    have hv₂_eq : v₂ = (uE₁ : ↥FS) * v₁ := by
      have hm := (div_eq_iff hprod_ne).mp hdiv
      calc v₂ = ζFS ^ k * (v₁ * cFS) := hm
        _ = (ζFS ^ k * cFS) * v₁ := by ring
        _ = (uE₁ : ↥FS) * v₁ := rfl
    have hu_ne : (uE₁ : ↥FS) ≠ 0 :=
      mul_ne_zero (pow_ne_zero k (hζFS.ne_zero hℓ.out.ne_zero)) hcFS_ne
    ext τ
    have hτ_u : (τ.1 : G) (uE₁ : ↥FS) = (uE₁ : ↥FS) := τ.2 uE₁
    have hact₂ := hev_act ψ₂ τ
    change (τ.1 : G) v₂ = ζFS ^ (Multiplicative.toAdd (ψ₂ τ)).val * v₂ at hact₂
    rw [hv₂_eq, map_mul, hτ_u, hev_act ψ₁ τ] at hact₂
    have hpow_eq : ζFS ^ (Multiplicative.toAdd (ψ₁ τ)).val =
        ζFS ^ (Multiplicative.toAdd (ψ₂ τ)).val := by
      apply mul_right_cancel₀ (mul_ne_zero hu_ne hv₁_ne)
      calc ζFS ^ (Multiplicative.toAdd (ψ₁ τ)).val * ((uE₁ : ↥FS) * v₁)
          = (uE₁ : ↥FS) * (ζFS ^ (Multiplicative.toAdd (ψ₁ τ)).val * v₁) := by ring
        _ = ζFS ^ (Multiplicative.toAdd (ψ₂ τ)).val * ((uE₁ : ↥FS) * v₁) := hact₂
    have hval_eq := hζFS.pow_inj (ZMod.val_lt _) (ZMod.val_lt _) hpow_eq
    exact Multiplicative.toAdd.injective (ZMod.val_injective _ hval_eq)
  have _ : Finite (V →ₜ* Multiplicative (ZMod ℓ)) := Finite.of_injective toSelmer hinj_sel
  have hfin_homM : Finite (V →ₜ* Multiplicative M) := Finite.of_equiv _ homEquiv.symm
  have _ : Finite (H1 V M) := by
    have _ : Finite (Additive (V →ₜ* Multiplicative M)) := hfin_homM
    exact Finite.of_equiv (Additive (V →ₜ* Multiplicative M)) (H1EquivOfSmulEqSelf htriv_V).symm
  exact finite_of_ker_and_codomain (explicitRes1 G M V)

private theorem finite_h1_modPowTateTwist_sSup_typeZero (ℓ : ℕ) [Fact ℓ.Prime]
    (F₀ : Type) [Field F₀] [NumberField F₀]
    {S₀ : Set (HeightOneSpectrum (𝓞 F₀))} (hSfin₀ : S₀.Finite)
    (hSℓ₀ : primeDivisorsSet F₀ ℓ ⊆ S₀) (r : ℤ) (n : ℕ) :
    Finite (H1 Gal(↥(sSup (unramifiedGenSet F₀ S₀))/F₀)
      (ModPowTateTwist (sSupCyclotomicChar ℓ F₀ S₀ hSℓ₀) r n)) := by
  classical
  let G₀ := Gal(↥(sSup (unramifiedGenSet F₀ S₀))/F₀)
  let χ₀ := sSupCyclotomicChar ℓ F₀ S₀ hSℓ₀
  have hfin1 : Finite (H1 G₀ (ModPowTateTwist χ₀ r 1)) :=
    finite_h1_modPowTateTwist_one_sSup ℓ hSfin₀ hSℓ₀ r
  induction n with
  | zero =>
    have _ : Subsingleton (H1 G₀ (ModPowTateTwist χ₀ r 0)) :=
      ⟨fun a b ↦ Quotient.inductionOn₂' a b fun _ _ ↦
        congrArg (QuotientAddGroup.mk' _) (Subtype.ext (funext fun _ ↦ Subsingleton.elim _ _))⟩
    exact Finite.of_subsingleton
  | succ k ih =>
    let e1 := explicitH1AddEquivContinuousCohomology G₀ (ModPowTateTwist χ₀ r 1)
    let ek := explicitH1AddEquivContinuousCohomology G₀ (ModPowTateTwist χ₀ r k)
    let ek1 := explicitH1AddEquivContinuousCohomology G₀ (ModPowTateTwist χ₀ r (k + 1))
    have _ : Fintype (continuousCohomology 1 (ofDiscreteModule ℤ G₀ (ModPowTateTwist χ₀ r 1))) :=
      @Fintype.ofFinite _ (@Finite.of_equiv _ _ hfin1 e1.toEquiv)
    have _ : Fintype (continuousCohomology 1 (ofDiscreteModule ℤ G₀ (ModPowTateTwist χ₀ r k))) :=
      @Fintype.ofFinite _ (@Finite.of_equiv _ _ ih ek.toEquiv)
    have hex := bockstein_longExact₂ χ₀ r 1 k 1
    let f := (TauCeti.ContinuousCohomology.coeffMap
      (ofDiscreteModuleMap (bocksteinShortExact χ₀ r 1 k).incl.toIntLinearMap
        (bocksteinShortExact χ₀ r 1 k).incl_equivariant) 1).hom.toLinearMap.toAddMonoidHom
    let g := (TauCeti.ContinuousCohomology.coeffMap
      (ofDiscreteModuleMap (bocksteinShortExact χ₀ r 1 k).proj.toIntLinearMap
        (bocksteinShortExact χ₀ r 1 k).proj_equivariant) 1).hom.toLinearMap.toAddMonoidHom
    have hFinCat : Finite
        (continuousCohomology 1 (ofDiscreteModule ℤ G₀ (ModPowTateTwist χ₀ r (k + 1)))) :=
      (AddGroup.fintypeOfKerLeRange f g fun x hx ↦ (hex x).mp hx).finite
    exact @Finite.of_equiv _ _ hFinCat ek1.symm.toEquiv

/-- **Unconditional Hermite–Minkowski–Kummer finiteness of `H¹` at all finite levels `n : ℕ`**
in arbitrary universe `Type u`: for every prime `ℓ`, number field `F : Type u`, finite set of
primes `S ⊇ primeDivisorsSet F ℓ`, weight `r : ℤ`, and level `n : ℕ`,
`H1 Gal(↥(sSup (unramifiedGenSet F S))/F) (ModPowTateTwist χ r n)` is finite. -/
theorem finite_h1_modPowTateTwist_sSup (ℓ : ℕ) [Fact ℓ.Prime]
    {F : Type u} [Field F] [NumberField F]
    {S : Set (HeightOneSpectrum (𝓞 F))} (hSfin : S.Finite) (hSℓ : primeDivisorsSet F ℓ ⊆ S)
    (r : ℤ) (n : ℕ) :
    Finite (H1 Gal(↥(sSup (unramifiedGenSet F S))/F)
      (ModPowTateTwist (sSupCyclotomicChar ℓ F S hSℓ) r n)) := by
  obtain ⟨F₀, _, _, ⟨e⟩⟩ := exists_small_numberField_equiv F
  let S₀ := heightOneSpectrumEquivOfFieldEquiv e.symm '' S
  have hSfin₀ : S₀.Finite := hSfin.image _
  have hSℓ₀ : primeDivisorsSet F₀ ℓ ⊆ S₀ := by
    rw [← image_primeDivisorsSet_heightOneSpectrumEquiv e.symm ℓ]
    exact Set.image_mono hSℓ
  have hfin₀ : Finite (H1 Gal(↥(sSup (unramifiedGenSet F₀ S₀))/F₀)
      (ModPowTateTwist (sSupCyclotomicChar ℓ F₀ S₀ hSℓ₀) r n)) :=
    finite_h1_modPowTateTwist_sSup_typeZero ℓ F₀ hSfin₀ hSℓ₀ r n
  exact @Finite.of_equiv _ _ hfin₀ (h1ModPowEquivOfFieldEquiv e.symm S hSℓ r n).symm.toEquiv

/-- Concrete rational cubic ground witness (`F = ℚ`, `ℓ = 3`, `r = 2`): `primeDivisorsSet ℚ 3` is
nonempty and finite, and every level-`n` cohomology group `H¹(G_{ℚ, S₃}, (ℤ/3ⁿℤ)(2))` is finite. -/
theorem rat_three_primeDivisors_and_finite_h1 :
    (primeDivisorsSet ℚ 3).Nonempty ∧ (primeDivisorsSet ℚ 3).Finite ∧
      ∀ n : ℕ, Finite (H1 Gal(↥(sSup (unramifiedGenSet ℚ (primeDivisorsSet ℚ 3)))/ℚ)
        (ModPowTateTwist (sSupCyclotomicChar 3 ℚ (primeDivisorsSet ℚ 3) Set.Subset.rfl) 2 n)) := by
  obtain ⟨hne, hfin⟩ := nonempty_and_finite_primeDivisorsSet ℚ 3
  exact ⟨hne, hfin, fun n ↦ finite_h1_modPowTateTwist_sSup 3 hfin Set.Subset.rfl 2 n⟩

end HermiteMinkowskiH1

/-! ### 2. Milnor Collapse and the Kummer–Class–Brauer Sandwich for Mod-`ℓⁿ` `H²` -/

section KummerBrauerSandwich

open TauCeti.ClassFieldTheory
open scoped nonZeroDivisors Pointwise

/-- **Unconditional Milnor `lim¹ = 0` projective-limit isomorphism on `S`-ramified `H²`** in
arbitrary universe `Type u`: for every prime `ℓ`, number field `F : Type u`, finite set of primes
`S ⊇ primeDivisorsSet F ℓ`, and weight `r : ℤ`, continuous cohomology `H²(G_{F, S}, ℤ_ℓ(r))` is
`ℤ_[ℓ]`-linearly isomorphic to the projective limit of `H²(G_{F, S}, (ℤ/ℓⁿℤ)(r))`. -/
@[expose]
def sSupPadicLineH2EquivLim (ℓ : ℕ) [Fact ℓ.Prime]
    {F : Type u} [Field F] [NumberField F]
    {S : Set (HeightOneSpectrum (𝓞 F))} (hSfin : S.Finite) (hSℓ : primeDivisorsSet F ℓ ⊆ S)
    (r : ℤ) :
    PadicCohomology (sSupCyclotomicChar ℓ F S hSℓ) r 2 ≃ₗ[ℤ_[ℓ]]
      (tateCohomologyTower (sSupCyclotomicChar ℓ F S hSℓ) r 2).lim :=
  padicH2LimEquivOfFiniteExplicitH1 (sSupCyclotomicChar ℓ F S hSℓ) r
    (finite_h1_modPowTateTwist_sSup ℓ hSfin hSℓ r)

/-- Levelwise separation of `PadicCohomology` classes by `sSupPadicLineH2EquivLim` across the
finite-level projections `limπ n`. -/
theorem eq_of_limπ_sSupPadicLineH2EquivLim_eq (ℓ : ℕ) [Fact ℓ.Prime]
    {F : Type u} [Field F] [NumberField F]
    {S : Set (HeightOneSpectrum (𝓞 F))} (hSfin : S.Finite) (hSℓ : primeDivisorsSet F ℓ ⊆ S)
    (r : ℤ) {x y : PadicCohomology (sSupCyclotomicChar ℓ F S hSℓ) r 2}
    (h : ∀ n : ℕ, (tateCohomologyTower (sSupCyclotomicChar ℓ F S hSℓ) r 2).limπ n
        (sSupPadicLineH2EquivLim ℓ hSfin hSℓ r x) =
      (tateCohomologyTower (sSupCyclotomicChar ℓ F S hSℓ) r 2).limπ n
        (sSupPadicLineH2EquivLim ℓ hSfin hSℓ r y)) :
    x = y := by
  exact (sSupPadicLineH2EquivLim ℓ hSfin hSℓ r).injective
    ((tateCohomologyTower (sSupCyclotomicChar ℓ F S hSℓ) r 2).lim_ext h)

private lemma exact_explicitCoeff2_of_discreteShortExact {G : Type u} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] {A B C : Type*}
    [AddCommGroup A] [TopologicalSpace A] [DiscreteTopology A] [DistribMulAction G A]
    [ContinuousSMul G A]
    [AddCommGroup B] [TopologicalSpace B] [DiscreteTopology B] [DistribMulAction G B]
    [ContinuousSMul G B]
    [AddCommGroup C] [TopologicalSpace C] [DiscreteTopology C] [DistribMulAction G C]
    [ContinuousSMul G C]
    (ι : A →+[G] B) (π : B →+[G] C) (hι_inj : Function.Injective ι)
    (hex : Function.Exact ι π) (hπ_surj : Function.Surjective π) :
    Function.Exact
      (explicitCoeff2 G A ι continuous_of_discreteTopology)
      (explicitCoeff2 G B π continuous_of_discreteTopology) := by
  intro x
  induction x using QuotientAddGroup.induction_on with
  | H w =>
    constructor
    · intro hy
      rw [explicitCoeff2_mk, QuotientAddGroup.eq_zero_iff] at hy
      obtain ⟨βC, hβC_cont, hβC⟩ := mem_B2_iff'.mp hy
      let sec : C → B := Function.surjInv hπ_surj
      let βB : G → B := fun g ↦ sec (βC g)
      have hsec_cont : Continuous sec := continuous_of_discreteTopology
      have hβB_cont : Continuous βB := hsec_cont.comp hβC_cont
      have hd1_mem : d1 G B βB ∈ Z2 G B :=
        mem_Z2_iff.mpr ⟨continuous_d1_apply hβB_cont, d2_apply_eq_zero_iff.mp (d2_comp_d1_apply βB)⟩
      let w' : Z2 G B := w - ⟨d1 G B βB, hd1_mem⟩
      have hw'_class : (w' : H2 G B) = (w : H2 G B) := by
        change ((w - ⟨d1 G B βB, hd1_mem⟩ : Z2 G B) : H2 G B) = (w : H2 G B)
        rw [QuotientAddGroup.mk_sub, sub_eq_self, QuotientAddGroup.eq_zero_iff]
        exact mem_B2_iff.mpr ⟨βB, hβB_cont, rfl⟩
      have hw'_ker : ∀ g h : G, π (w'.1 (g, h)) = 0 := fun g h ↦ by
        have hs : ∀ k : G, π (βB k) = βC k := fun k ↦ Function.surjInv_eq hπ_surj (βC k)
        have hd1_eq : π (d1 G B βB (g, h)) = g • βC h - βC (g * h) + βC g := by
          rw [d1_apply, map_add, map_sub, map_smul π g (βB h), hs h, hs (g * h), hs g]
        have hw_eq : π (w.1 (g, h)) = g • βC h - βC (g * h) + βC g := by
          have hc := cocyclesMap2_apply G B G C (ContinuousMonoidHom.id G) π
            continuous_of_discreteTopology (fun k b ↦ map_smul π k b) w g h
          exact hc.symm.trans (hβC g h).symm
        change π (w.1 (g, h) - d1 G B βB (g, h)) = 0
        rw [map_sub, hw_eq, hd1_eq, sub_self]
      let uFn : G × G → A := fun p ↦ Classical.choose ((hex (w'.1 p)).mp (hw'_ker p.1 p.2))
      have hu_spec : ∀ p : G × G, ι (uFn p) = w'.1 p :=
        fun p ↦ Classical.choose_spec ((hex (w'.1 p)).mp (hw'_ker p.1 p.2))
      have hu_cont : Continuous uFn := by
        rw [continuous_def]
        intro U _
        have hpre : uFn ⁻¹' U = w'.1 ⁻¹' (ι '' U) := by
          ext p
          simp only [Set.mem_preimage, Set.mem_image]
          exact ⟨fun hp ↦ ⟨uFn p, hp, hu_spec p⟩,
            fun ⟨a, ha, ha_eq⟩ ↦ hι_inj (ha_eq.trans (hu_spec p).symm) ▸ ha⟩
        rw [hpre]
        exact (isOpen_discrete (ι '' U)).preimage (mem_Z2_iff.mp w'.2).1
      have hu_Z2 : uFn ∈ Z2 G A := by
        rw [mem_Z2_iff]
        refine ⟨hu_cont, fun g h k ↦ hι_inj ?_⟩
        rw [map_add, map_add, map_smul ι, hu_spec, hu_spec, hu_spec, hu_spec]
        exact (mem_Z2_iff.mp w'.2).2 g h k
      refine ⟨(⟨uFn, hu_Z2⟩ : Z2 G A), ?_⟩
      rw [explicitCoeff2_mk, ← hw'_class]
      refine congrArg QuotientAddGroup.mk (Subtype.ext (funext fun p ↦ ?_))
      exact (cocyclesMap2_apply _ _ _ _ _ _ _ _ _ p.1 p.2).trans (hu_spec p)
    · rintro ⟨y, hy⟩
      rw [← hy]
      induction y using QuotientAddGroup.induction_on with
      | H a =>
        rw [explicitCoeff2_mk, explicitCoeff2_mk, QuotientAddGroup.eq_zero_iff]
        refine mem_B2_iff.mpr ⟨0, continuous_const, ?_⟩
        funext p
        have hc1 := cocyclesMap2_apply G B G C (ContinuousMonoidHom.id G) π
          continuous_of_discreteTopology (fun g m ↦ map_smul π g m)
          (cocyclesMap2 G A G B (ContinuousMonoidHom.id G) ι continuous_of_discreteTopology
            (fun g m ↦ map_smul ι g m) a) p.1 p.2
        have hc2 := cocyclesMap2_apply G A G B (ContinuousMonoidHom.id G) ι
          continuous_of_discreteTopology (fun g m ↦ map_smul ι g m) a p.1 p.2
        have hd0 : d1 G C 0 p = 0 := by
          rw [d1_apply, Pi.zero_apply, Pi.zero_apply, Pi.zero_apply, smul_zero, sub_self, zero_add]
        exact hd0.trans (((hex (ι (a.1 p))).mpr ⟨a.1 p, rfl⟩).symm.trans
          ((congrArg π hc2).symm.trans hc1.symm))

/-- **Bockstein level induction on degree-`2` mod-`ℓⁿ` cohomology**: if `H²(G, (ℤ/ℓℤ)(χʳ))` is
finite, then `H²(G, (ℤ/ℓⁿℤ)(χʳ))` is finite for every `n : ℕ`. -/
theorem finite_h2_modPowTateTwist_of_finite_modPrime {ℓ : ℕ} [Fact ℓ.Prime] {G : Type u}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (χ : G →ₜ* ℤ_[ℓ]ˣ) (r : ℤ)
    (hfin₁ : Finite (H2 G (ModPowTateTwist χ r 1))) (n : ℕ) :
    Finite (H2 G (ModPowTateTwist χ r n)) := by
  induction n with
  | zero =>
    have _ : Subsingleton (H2 G (ModPowTateTwist χ r 0)) :=
      ⟨fun a b ↦ Quotient.inductionOn₂' a b fun _ _ ↦
        congrArg (QuotientAddGroup.mk' _) (Subtype.ext (funext fun _ ↦ Subsingleton.elim _ _))⟩
    exact Finite.of_subsingleton
  | succ n ih =>
    let S := bocksteinShortExact χ r 1 n
    let ιH : ModPowTateTwist χ r 1 →+[G] ModPowTateTwist χ r (n + 1) :=
      { S.incl with map_smul' := S.incl_equivariant }
    let πH : ModPowTateTwist χ r (n + 1) →+[G] ModPowTateTwist χ r n :=
      { S.proj with map_smul' := S.proj_equivariant }
    let fIncl := explicitCoeff2 G _ ιH continuous_of_discreteTopology
    let fProj := explicitCoeff2 G _ πH continuous_of_discreteTopology
    have hex : Function.Exact fIncl fProj :=
      exact_explicitCoeff2_of_discreteShortExact ιH πH S.incl_injective S.exact S.proj_surjective
    have hker_eq : fProj.ker = fIncl.range := AddMonoidHom.exact_iff.mp hex
    have _ : Finite fProj.ker := by
      rw [hker_eq]
      exact Finite.of_surjective fIncl.rangeRestrict fIncl.rangeRestrict_surjective
    exact finite_of_ker_and_codomain fProj

private lemma isUnramifiedIn_of_algEquiv_local {F K L : Type*} [Field F] [NumberField F]
    [Field K] [NumberField K] [Algebra F K] [Field L] [NumberField L] [Algebra F L]
    (e : K ≃ₐ[F] L) {I : Ideal (𝓞 F)} (hK : Algebra.IsUnramifiedIn (𝓞 K) I) :
    Algebra.IsUnramifiedIn (𝓞 L) I := by
  let _ : Algebra L K := e.symm.toAlgHom.toRingHom.toAlgebra
  have _ : IsScalarTower F L K := IsScalarTower.of_algebraMap_eq fun x ↦ (e.symm.commutes x).symm
  have _ : IsScalarTower (𝓞 F) (𝓞 L) (𝓞 K) := inferInstance
  intro q hq hqI
  have _ : q.IsPrime := hq
  have _ : q.LiesOver I := hqI
  exact TauCeti.RamificationInertia.isUnramifiedAt_of_isUnramifiedIn (S := 𝓞 K) hK q

/-- Any `ℓ`-th root of a unit `b ∈ Mˣ` (`M ∈ unramifiedGenSet E S`) whose valuations outside `S`
are divisible by `ℓ` belongs to `sSup (unramifiedGenSet E S)` when `primeDivisorsSet E ℓ ⊆ S`. -/
theorem mem_sSup_of_dvd_valuation {ℓ : ℕ} [hℓ : Fact ℓ.Prime]
    {E : Type u} [Field E] [NumberField E] {S : Set (HeightOneSpectrum (𝓞 E))}
    (hSℓ : primeDivisorsSet E ℓ ⊆ S)
    {M : IntermediateField E (AlgebraicClosure E)} [NumberField M]
    (hM : M ∈ unramifiedGenSet E S) (b : Mˣ)
    (hb : ∀ w : HeightOneSpectrum (𝓞 M), w.under (𝓞 E) ∉ S →
      (ℓ : ℤ) ∣ Multiplicative.toAdd (w.valuationOfNeZero b))
    {β : AlgebraicClosure E} (hβ : β ^ ℓ = ((b : M) : AlgebraicClosure E)) :
    β ∈ sSup (unramifiedGenSet E S) := by
  rcases mem_unramifiedGenSet_iff.mp hM with ⟨hfinM, hgalM, hurM⟩
  have _ : FiniteDimensional E M := hfinM
  have _ : IsGalois E M := hgalM
  let E₁ : IntermediateField E (AlgebraicClosure E) := M ⊔ IntermediateField.adjoin E {β}
  have hβ_int : IsIntegral E β :=
    (IsIntegral.pow_iff hℓ.out.pos).mp
      (hβ ▸ Algebra.IsIntegral.isIntegral ((b : M) : AlgebraicClosure E))
  have _ : FiniteDimensional E (IntermediateField.adjoin E {β}) :=
    IntermediateField.adjoin.finiteDimensional hβ_int
  have _ : FiniteDimensional E E₁ := inferInstance
  have _ : NumberField E₁ := NumberField.of_module_finite E E₁
  let N : IntermediateField E (AlgebraicClosure E) :=
    IntermediateField.normalClosure E E₁ (AlgebraicClosure E)
  have hfin_N : FiniteDimensional E N := normalClosure.is_finiteDimensional E E₁ _
  have hgal_N : IsGalois E N :=
    { to_isSeparable := Algebra.IsSeparable.of_integral E N
      to_normal := normalClosure.normal E E₁ _ }
  have _ : NumberField N := NumberField.of_module_finite E N
  have hM_le_E₁ : M ≤ E₁ := le_sup_left
  have hβ_mem_E₁ : β ∈ E₁ :=
    (le_sup_right : IntermediateField.adjoin E {β} ≤ E₁)
      (IntermediateField.mem_adjoin_simple_self E β)
  have hE₁_le_N : E₁ ≤ N := IntermediateField.le_normalClosure E₁
  let incM : M →ₐ[E] E₁ := IntermediateField.inclusion hM_le_E₁
  let _ : Algebra M E₁ := incM.toRingHom.toAlgebra
  have _ : IsScalarTower E M E₁ := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let βE : E₁ := ⟨β, hβ_mem_E₁⟩
  have hE₁_gen : IntermediateField.adjoin M {βE} = (⊤ : IntermediateField M E₁) := by
    rw [eq_top_iff]
    intro x _
    let subE : IntermediateField E (AlgebraicClosure E) :=
      ((IntermediateField.adjoin M {βE}).restrictScalars E).map E₁.val
    have hle1 : M ≤ subE := fun m hm ↦
      ⟨⟨m, hM_le_E₁ hm⟩,
        IntermediateField.algebraMap_mem (IntermediateField.adjoin M {βE}) ⟨m, hm⟩, rfl⟩
    have hle2 : IntermediateField.adjoin E {β} ≤ subE := by
      rw [IntermediateField.adjoin_simple_le_iff]
      exact ⟨βE, IntermediateField.mem_adjoin_simple_self M βE, rfl⟩
    obtain ⟨y, hy, hyx⟩ := (sup_le hle1 hle2) x.2
    exact (Subtype.ext hyx : y = x) ▸ hy
  have hur_E₁ : ∀ v : HeightOneSpectrum (𝓞 E), v ∉ S →
      Algebra.IsUnramifiedIn (𝓞 E₁) v.asIdeal := by
    intro v hvS Q hQp hQl
    have _ : Q.IsPrime := hQp
    have _ : Q.LiesOver v.asIdeal := hQl
    let P₁ : Ideal (𝓞 M) := Q.under (𝓞 M)
    have hP₁p : P₁.IsPrime := Q.comap_isPrime _
    have _ : P₁.IsPrime := hP₁p
    have hP₁_lies : P₁.LiesOver v.asIdeal :=
      ⟨by rw [hQl.over, Ideal.under_def, Ideal.under_def,
        IsScalarTower.algebraMap_eq (𝓞 E) (𝓞 M) (𝓞 E₁), Ideal.comap_comap]⟩
    have _ : P₁.LiesOver v.asIdeal := hP₁_lies
    have hP₁_ne : P₁ ≠ ⊥ := Ideal.ne_bot_of_liesOver_of_ne_bot v.ne_bot P₁
    let w : HeightOneSpectrum (𝓞 M) := ⟨P₁, hP₁p, hP₁_ne⟩
    have hw_under : w.under (𝓞 E) = v := HeightOneSpectrum.ext hP₁_lies.over.symm
    have hlv : (ℓ : 𝓞 E) ∉ v.asIdeal := fun hm ↦ hvS (hSℓ (mem_primeDivisorsSet_iff.mpr hm))
    have hlw : ((ℓ ^ 1 : ℕ) : 𝓞 M) ∉ w.asIdeal := fun hm ↦ by
      rw [pow_one] at hm
      exact hlv (hP₁_lies.over ▸ Ideal.mem_comap.mpr (by simpa using hm))
    obtain ⟨m, hm⟩ := hb w (hw_under ▸ hvS)
    obtain ⟨π, hπ⟩ := w.valuation_exists_uniformizer M
    have hπ_ne : π ≠ 0 := fun h0 ↦ WithZero.coe_ne_zero (by
      rw [h0, map_zero] at hπ
      exact hπ.symm)
    let πu : Mˣ := Units.mk0 π hπ_ne
    let a_w : M := (b : M) * ((πu ^ ((ℓ : ℤ) * m) : Mˣ) : M)
    let α_w : E₁ := βE * algebraMap M E₁ ((πu ^ m : Mˣ) : M)
    have hα_pow : α_w ^ (ℓ ^ 1) = algebraMap M E₁ a_w := by
      rw [pow_one]
      simp only [α_w, a_w, mul_pow, map_mul]
      congr 1
      · exact Subtype.ext hβ
      · rw [← map_pow, Units.val_zpow_eq_zpow_val, Units.val_zpow_eq_zpow_val, ← zpow_natCast,
          ← zpow_mul, mul_comm m]
    have ha_val : w.valuation M a_w = 1 := by
      have hb_val : w.valuation M (b : M) = WithZero.exp ((ℓ : ℤ) * m) := by
        rw [← w.valuationOfNeZero_eq b]
        exact congrArg WithZero.coe (Multiplicative.toAdd.injective hm)
      have hπ_zpow : w.valuation M ((πu ^ ((ℓ : ℤ) * m) : Mˣ) : M) =
          WithZero.exp (-((ℓ : ℤ) * m)) := by
        rw [Units.val_zpow_eq_zpow_val, map_zpow₀, show (πu : M) = π from rfl, hπ,
          ← WithZero.exp_zsmul, zsmul_eq_mul, Int.cast_id, mul_neg, mul_one]
      rw [map_mul, hb_val, hπ_zpow, ← WithZero.exp_add, add_neg_cancel, WithZero.exp_zero]
    have hgen_w : IntermediateField.adjoin M {α_w} = (⊤ : IntermediateField M E₁) := by
      rw [eq_top_iff, ← hE₁_gen, IntermediateField.adjoin_simple_le_iff]
      have hβ_eq : βE = α_w * algebraMap M E₁ (((πu ^ m)⁻¹ : Mˣ) : M) := by
        simp only [α_w, mul_assoc, ← map_mul, Units.mul_inv, map_one, mul_one]
      rw [hβ_eq]
      exact mul_mem (IntermediateField.mem_adjoin_simple_self M α_w)
        (IntermediateField.algebraMap_mem _ _)
    have _ : Algebra.IsUnramifiedAt (𝓞 E) P₁ := hurM v hvS P₁ hP₁p hP₁_lies
    have _ : Algebra.IsUnramifiedAt (𝓞 M) Q := by
      have _ : Q.LiesOver w.asIdeal := ⟨rfl⟩
      obtain ⟨r₀, d₀, hrd₀⟩ := w.exists_primeCompl_mul_eq_of_integer a_w ha_val.le
      have hd₀_not : (d₀ : 𝓞 M) ∉ w.asIdeal := d₀.2
      have hd₀_val : w.valuation M (algebraMap (𝓞 M) M d₀) = 1 :=
        w.valuation_eq_one_iff_notMem.mpr hd₀_not
      have hr₀_val : w.valuation M (algebraMap (𝓞 M) M r₀) = 1 := by
        rw [← hrd₀, map_mul, ha_val, hd₀_val, mul_one]
      have hr₀_not : r₀ ∉ w.asIdeal := w.valuation_eq_one_iff_notMem.mp hr₀_val
      have hd₀_ne : algebraMap (𝓞 M) M d₀ ≠ 0 := fun h0 ↦ hd₀_not <| by
        have hzero : (d₀ : 𝓞 M) = 0 := (FaithfulSMul.algebraMap_injective (𝓞 M) M)
          (h0.trans (map_zero _).symm)
        rw [hzero]
        exact w.asIdeal.zero_mem
      let γ_w : E₁ := α_w * algebraMap M E₁ (algebraMap (𝓞 M) M d₀)
      let c_int : 𝓞 M := r₀ * (d₀ : 𝓞 M) ^ (ℓ - 1)
      have hc_not : c_int ∉ w.asIdeal :=
        w.isPrime.mul_notMem hr₀_not (mt (w.isPrime.mem_of_pow_mem (ℓ - 1)) hd₀_not)
      have hγ_pow : γ_w ^ ℓ = algebraMap M E₁ (algebraMap (𝓞 M) M c_int) := by
        dsimp only [γ_w, c_int]
        rw [mul_pow, ← pow_one ℓ, hα_pow, pow_one, ← map_pow, ← map_mul]
        congr 1
        have hl1 : (ℓ - 1) + 1 = ℓ := Nat.sub_add_cancel hℓ.out.pos
        conv_lhs => rw [← hl1, pow_succ', ← mul_assoc, hrd₀]
        rw [map_mul, map_pow]
      have hγ_int : IsIntegral ℤ γ_w :=
        (IsIntegral.pow_iff hℓ.out.pos).mp (hγ_pow ▸ c_int.isIntegral_coe.map (Algebra.ofId M E₁))
      let γO : 𝓞 E₁ := ⟨γ_w, hγ_int⟩
      have hγO_pow : γO ^ ℓ = algebraMap (𝓞 M) (𝓞 E₁) c_int := RingOfIntegers.ext hγ_pow
      have hgen_γ : IntermediateField.adjoin M {γ_w} = (⊤ : IntermediateField M E₁) := by
        rw [eq_top_iff, ← hgen_w, IntermediateField.adjoin_simple_le_iff]
        have hα_eq : α_w = γ_w * algebraMap M E₁ (algebraMap (𝓞 M) M d₀)⁻¹ := by
          dsimp only [γ_w]
          rw [mul_assoc, ← map_mul, mul_inv_cancel₀ hd₀_ne, map_one, mul_one]
        rw [hα_eq]
        exact mul_mem (IntermediateField.mem_adjoin_simple_self M γ_w)
          (IntermediateField.algebraMap_mem _ _)
      have hadj_γ : Algebra.adjoin M {algebraMap (𝓞 E₁) E₁ γO} = ⊤ :=
        (IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic
          (hγ_int.tower_top (A := M)).isAlgebraic).symm.trans
          (congrArg IntermediateField.toSubalgebra hgen_γ)
      have hdiff := natCast_mul_mem_differentIdeal_of_pow_eq (A := 𝓞 M) (K := M) (L := E₁)
        (B := 𝓞 E₁) (x := γO) hadj_γ hγO_pow
      by_contra hQram
      have hmemQ : (ℓ : 𝓞 E₁) * algebraMap (𝓞 M) (𝓞 E₁) c_int ∈ Q :=
        Ideal.le_of_dvd (dvd_differentIdeal_iff.mpr hQram) hdiff
      rcases hQp.mem_or_mem hmemQ with hlQ | hcQ
      · rw [pow_one] at hlw
        exact hlw (Ideal.mem_comap.mpr (by simpa using hlQ))
      · exact hc_not (Ideal.mem_comap.mpr hcQ)
    exact Algebra.IsUnramifiedAt.comp P₁ Q
  have hur_N : ∀ v : HeightOneSpectrum (𝓞 E), v ∉ S →
      Algebra.IsUnramifiedIn (𝓞 N) v.asIdeal := fun v hvS ↦ by
    let E₁N : IntermediateField E N := E₁.comap N.val
    let eE₁ : E₁N ≃ₐ[E] E₁ :=
      { toFun := fun x ↦ ⟨x.1.1, x.2⟩
        invFun := fun x ↦ ⟨⟨x.1, hE₁_le_N x.2⟩, x.2⟩
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
        map_mul' := fun _ _ ↦ rfl, map_add' := fun _ _ ↦ rfl, commutes' := fun _ ↦ rfl }
    have hur_nc : Algebra.IsUnramifiedIn (𝓞 ↥(IntermediateField.normalClosure E E₁N N))
        v.asIdeal :=
      (Ideal.isUnramifiedIn_normalClosure_iff v.asIdeal E₁N).mpr
        (isUnramifiedIn_of_algEquiv_local eE₁.symm (hur_E₁ v hvS))
    have hnc_top : IntermediateField.normalClosure E E₁N N = ⊤ := by
      rw [eq_top_iff]
      intro x _
      let subN : IntermediateField E (AlgebraicClosure E) :=
        (IntermediateField.normalClosure E E₁N N).map N.val
      have hE₁_sub : E₁ ≤ subN := fun y hy ↦
        ⟨⟨y, hE₁_le_N hy⟩, IntermediateField.le_normalClosure E₁N hy, rfl⟩
      have _ : Normal E subN := Normal.of_algEquiv
        (IntermediateField.equivMap (IntermediateField.normalClosure E E₁N N) N.val)
      have hN_le : N ≤ subN :=
        (IntermediateField.normalClosure_mono E₁ subN hE₁_sub).trans_eq
          (IntermediateField.normalClosure_of_normal subN)
      obtain ⟨z, hz, hzx⟩ := hN_le x.2
      exact (Subtype.ext hzx : z = x) ▸ hz
    exact isUnramifiedIn_of_algEquiv_local
      ((IntermediateField.equivOfEq hnc_top).trans IntermediateField.topEquiv) hur_nc
  exact le_sSup (mem_unramifiedGenSet_iff.mpr ⟨hfin_N, hgal_N, hur_N⟩) (hE₁_le_N hβ_mem_E₁)

/-- Hilbert's Theorem 90 Kummer root realization for locally constant homomorphisms on any Galois
extension containing a primitive `m`-th root of unity. -/
theorem exists_hilbert90_kummer_root {K L : Type*} [Field K] [Field L] [Algebra K L]
    [IsGalois K L] {m : ℕ} (hm : m ≠ 0) {ζK : K}
    (hζL : IsPrimitiveRoot (algebraMap K L ζK) m)
    {c : Gal(L/K) → ZMod m} (hc_lc : IsLocallyConstant c)
    (hadd : ∀ σ τ : Gal(L/K), c (σ * τ) = c σ + c τ) :
    ∃ (a : Kˣ) (β : Lˣ),
      Units.map (algebraMap K L).toMonoidHom a = β ^ m ∧
      ∀ σ : Gal(L/K), (σ (β : L)) / (β : L) = (algebraMap K L ζK) ^ (c σ).val := by
  let _ : NeZero m := ⟨hm⟩
  let ζUnit : Lˣ := (hζL.isUnit hm).unit
  have hζ_fix : ∀ σ : Gal(L/K), σ • ζUnit = ζUnit := fun σ ↦ Units.ext (σ.commutes ζK)
  have hζ_pow : ζUnit ^ m = 1 := Units.ext (by simpa [ζUnit] using hζL.pow_eq_one)
  let f : Gal(L/K) → Lˣ := fun σ ↦ ζUnit ^ (c σ).val
  have hf_coc : groupCohomology.IsMulCocycle₁ f := fun σ τ ↦ by
    dsimp only [f]
    have hfix_pow : σ • (ζUnit ^ (c τ).val) = ζUnit ^ (c τ).val := by rw [smul_pow', hζ_fix σ]
    rw [hfix_pow, ← pow_add, hadd σ τ,
      pow_eq_pow_mod (c σ + c τ).val hζ_pow, pow_eq_pow_mod ((c τ).val + (c σ).val) hζ_pow]
    congr 1
    rw [Nat.mod_eq_of_lt (ZMod.val_lt _)]
    have hcast : (((c τ).val + (c σ).val : ℕ) : ZMod m) = c σ + c τ := by
      rw [Nat.cast_add, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, add_comm]
    rw [← hcast, ZMod.val_natCast]
  obtain ⟨β, hβ⟩ := TauCeti.isMulCoboundary₁_of_isMulCocycle₁_of_isLocallyConstant hf_coc
    (hc_lc.comp fun r : ZMod m ↦ ζUnit ^ r.val)
  have hmem_bot : ((β ^ m : Lˣ) : L) ∈ (⊥ : IntermediateField K L) := by
    rw [← InfiniteGalois.fixedField_fixingSubgroup (⊥ : IntermediateField K L),
      IntermediateField.mem_fixedField_iff]
    intro σ _
    have h1 : (σ • β / β) ^ m = 1 := by
      rw [hβ σ]
      dsimp only [f]
      rw [← pow_mul, mul_comm _ m, pow_mul, hζ_pow, one_pow]
    rw [div_pow, div_eq_one, ← smul_pow'] at h1
    exact congrArg Units.val h1
  obtain ⟨a₀, ha₀⟩ := IntermediateField.mem_bot.mp hmem_bot
  have ha₀_ne : a₀ ≠ 0 := fun h0 ↦ Units.ne_zero (β ^ m) (by rw [← ha₀, h0, map_zero])
  refine ⟨Units.mk0 a₀ ha₀_ne, β, Units.ext ha₀, fun σ ↦ ?_⟩
  simpa [f, ζUnit, AlgEquiv.smul_units_def] using congrArg Units.val (hβ σ)

/-- Every open subgroup of `Gal(↥(sSup (unramifiedGenSet E S))/E)` contains the fixing subgroup of
a single finite Galois `S`-unramified subextension `M ∈ unramifiedGenSet E S`. -/
theorem exists_galois_sSup_fixing_le {E : Type u} [Field E] [NumberField E]
    {S : Set (HeightOneSpectrum (𝓞 E))}
    {U : Subgroup Gal(↥(sSup (unramifiedGenSet E S))/E)}
    (hU : IsOpen (U : Set Gal(↥(sSup (unramifiedGenSet E S))/E))) :
    ∃ M ∈ unramifiedGenSet E S,
      (M.comap (sSup (unramifiedGenSet E S)).val).fixingSubgroup ≤ U := by
  classical
  let ES := sSup (unramifiedGenSet E S)
  obtain ⟨L₀, hfinL₀, hL₀_le⟩ :=
    (krullTopology_mem_nhds_one_iff E ↥ES (U : Set Gal(↥ES/E))).mp (hU.mem_nhds U.one_mem)
  have _ : FiniteDimensional E L₀ := hfinL₀
  have hfg : Algebra.EssFiniteType E L₀ := inferInstance
  obtain ⟨s, hs⟩ := IntermediateField.essFiniteType_iff.mp hfg
  choose Kx hKx using fun x : s ↦ exists_mem_unramifiedGenSet_of_mem_sSup x.1.2
  have hfin_sup : ∀ t : Finset s, t.sup Kx ∈ unramifiedGenSet E S :=
    Finset.induction (by simpa using bot_mem_unramifiedGenSet E S) fun a t _ ih ↦ by
      rw [Finset.sup_insert]
      exact sup_mem_unramifiedGenSet (hKx a).1 ih
  let M : IntermediateField E (AlgebraicClosure E) := Finset.univ.sup Kx
  refine ⟨M, hfin_sup Finset.univ, ?_⟩
  have hL₀_sub : L₀ ≤ M.comap ES.val := by
    rw [← hs, IntermediateField.adjoin_le_iff]
    intro z hz
    exact Finset.le_sup (f := Kx) (Finset.mem_univ ⟨z, hz⟩) (hKx ⟨z, hz⟩).2
  exact (IntermediateField.fixingSubgroup_antitone hL₀_sub).trans hL₀_le

/-- Continuous quotient homomorphism from `AbsoluteGaloisGroup E` onto
`Gal(↥(sSup (unramifiedGenSet E S))/E)`. -/
@[expose]
def sepToSSupHom (E : Type u) [Field E] [NumberField E]
    (S : Set (HeightOneSpectrum (𝓞 E))) :
    AbsoluteGaloisGroup E →ₜ* Gal(↥(sSup (unramifiedGenSet E S))/E) := by
  let ES := sSup (unramifiedGenSet E S)
  have _ : ES.fixingSubgroup.Normal :=
    (InfiniteGalois.normal_iff_isGalois ES).mpr (isGalois_sSup_unramifiedGenSet E S)
  let qEquiv := quotientFixingSubgroupEquiv E (AlgebraicClosure E) ES
  let qHom : (Gal(AlgebraicClosure E/E) ⧸ ES.fixingSubgroup) →ₜ* Gal(↥ES/E) :=
    ⟨qEquiv.toMonoidHom, qEquiv.continuous⟩
  let toQuot : Field.absoluteGaloisGroup E →ₜ*
      Gal(AlgebraicClosure E/E) ⧸ ES.fixingSubgroup :=
    ⟨QuotientGroup.mk' ES.fixingSubgroup, QuotientGroup.continuous_mk⟩
  let rHom : AbsoluteGaloisGroup E →ₜ* Field.absoluteGaloisGroup E :=
    ⟨(TauCeti.absoluteGaloisGroupRestrictEquiv E).symm.toMonoidHom,
      (TauCeti.absoluteGaloisGroupRestrictEquiv E).symm.continuous⟩
  exact qHom.comp (toQuot.comp rHom)

/-- Evaluation of `sepToSSupHom` via `AlgEquiv.restrictNormalHom`. -/
theorem sepToSSupHom_apply (E : Type u) [Field E] [NumberField E]
    (S : Set (HeightOneSpectrum (𝓞 E))) (g : AbsoluteGaloisGroup E) :
    sepToSSupHom E S g =
      AlgEquiv.restrictNormalHom ↥(sSup (unramifiedGenSet E S))
        (((TauCeti.absoluteGaloisGroupRestrictEquiv E).symm g : Field.absoluteGaloisGroup E) :
          Gal(AlgebraicClosure E/E)) := by
  let ES := sSup (unramifiedGenSet E S)
  have _ : ES.fixingSubgroup.Normal :=
    (InfiniteGalois.normal_iff_isGalois ES).mpr (isGalois_sSup_unramifiedGenSet E S)
  let σ : Gal(AlgebraicClosure E/E) :=
    ((TauCeti.absoluteGaloisGroupRestrictEquiv E).symm g : Field.absoluteGaloisGroup E)
  exact quotientFixingSubgroupEquiv_mk (F := E) (E := AlgebraicClosure E) (M := ES) σ

/-- Surjectivity of `sepToSSupHom E S`. -/
theorem surjective_sepToSSupHom (E : Type u) [Field E] [NumberField E]
    (S : Set (HeightOneSpectrum (𝓞 E))) :
    Function.Surjective (sepToSSupHom E S) := fun γ ↦ by
  obtain ⟨σG, rfl⟩ := AlgEquiv.restrictNormalHom_surjective (AlgebraicClosure E) γ
  let σF : Field.absoluteGaloisGroup E := σG
  let g : AbsoluteGaloisGroup E := TauCeti.absoluteGaloisGroupRestrictEquiv E σF
  refine ⟨g, ?_⟩
  rw [sepToSSupHom_apply]
  exact congrArg (fun x : Field.absoluteGaloisGroup E ↦
    AlgEquiv.restrictNormalHom ↥(sSup (unramifiedGenSet E S)) (x : Gal(AlgebraicClosure E/E)))
    ((TauCeti.absoluteGaloisGroupRestrictEquiv E).symm_apply_apply σF)

/-- Closed normal kernel `ker(sepToSSupHom E S)` inside `AbsoluteGaloisGroup E`. -/
@[expose]
def sepSSupKer (E : Type u) [Field E] [NumberField E]
    (S : Set (HeightOneSpectrum (𝓞 E))) : Subgroup (AbsoluteGaloisGroup E) :=
  (sepToSSupHom E S).toMonoidHom.ker

/-- Membership characterization for `sepSSupKer E S`. -/
@[scoped simp]
theorem mem_sepSSupKer_iff (E : Type u) [Field E] [NumberField E]
    (S : Set (HeightOneSpectrum (𝓞 E))) (g : AbsoluteGaloisGroup E) :
    g ∈ sepSSupKer E S ↔ sepToSSupHom E S g = 1 := by
  rfl

/-- Normality of `sepSSupKer E S`. -/
theorem normal_sepSSupKer (E : Type u) [Field E] [NumberField E]
    (S : Set (HeightOneSpectrum (𝓞 E))) : (sepSSupKer E S).Normal :=
  (sepToSSupHom E S).toMonoidHom.normal_ker

/-- Scoped normality instance for `sepSSupKer E S`. -/
scoped instance instNormalSepSSupKer (E : Type u) [Field E] [NumberField E]
    (S : Set (HeightOneSpectrum (𝓞 E))) : (sepSSupKer E S).Normal :=
  normal_sepSSupKer E S

/-- Closedness of `sepSSupKer E S` in `AbsoluteGaloisGroup E`. -/
theorem isClosed_sepSSupKer (E : Type u) [Field E] [NumberField E]
    (S : Set (HeightOneSpectrum (𝓞 E))) :
    IsClosed (sepSSupKer E S : Set (AbsoluteGaloisGroup E)) := by
  have _ : T1Space Gal(↥(sSup (unramifiedGenSet E S))/E) :=
    @T2Space.t1Space _ _ krullTopology_t2
  change IsClosed ((sepToSSupHom E S) ⁻¹' {(1 : Gal(↥(sSup (unramifiedGenSet E S))/E))})
  exact isClosed_singleton.preimage (sepToSSupHom E S).continuous

/-- Topological quotient isomorphism
`(AbsoluteGaloisGroup E ⧸ sepSSupKer E S) ≃ₜ* Gal(↥(sSup (unramifiedGenSet E S))/E)`. -/
@[expose]
def sepQuotEquivSSup (E : Type u) [Field E] [NumberField E]
    (S : Set (HeightOneSpectrum (𝓞 E))) :
    (AbsoluteGaloisGroup E ⧸ sepSSupKer E S) ≃ₜ* Gal(↥(sSup (unramifiedGenSet E S))/E) := by
  have _ : T2Space Gal(↥(sSup (unramifiedGenSet E S))/E) := krullTopology_t2
  let e := QuotientGroup.quotientKerEquivOfSurjective
    (sepToSSupHom E S).toMonoidHom (surjective_sepToSSupHom E S)
  have hcont : Continuous e :=
    (QuotientGroup.isQuotientMap_mk (sepSSupKer E S)).continuous_iff.mpr
      (sepToSSupHom E S).continuous
  exact ContinuousMulEquiv.mk e hcont (hcont.continuous_symm_of_equiv_compact_to_t2)

/-- Evaluation of `sepQuotEquivSSup E S` on a quotient coset representative. -/
@[scoped simp]
theorem sepQuotEquivSSup_mk (E : Type u) [Field E] [NumberField E]
    (S : Set (HeightOneSpectrum (𝓞 E))) (g : AbsoluteGaloisGroup E) :
    sepQuotEquivSSup E S (g : AbsoluteGaloisGroup E ⧸ sepSSupKer E S) = sepToSSupHom E S g := by
  rfl

private lemma associates_count_pow_self {R : Type*} [CommRing R] [IsDedekindDomain R]
    (v : HeightOneSpectrum R) (k : ℕ) :
    (Associates.mk v.asIdeal).count (Associates.mk (v.asIdeal ^ k)).factors = k := by
  induction k with
  | zero =>
    rw [pow_zero, Associates.mk_one, Associates.factors_one,
      Associates.count_zero v.associates_irreducible]
  | succ k ih =>
    have hne1 : Associates.mk (v.asIdeal ^ k) ≠ 0 := by
      rw [Associates.mk_ne_zero, Ideal.zero_eq_bot]
      exact pow_ne_zero k v.ne_bot
    have hne2 : Associates.mk v.asIdeal ≠ 0 := by
      rw [Associates.mk_ne_zero, Ideal.zero_eq_bot]
      exact v.ne_bot
    rw [pow_succ, ← Associates.mk_mul_mk, Associates.count_mul hne1 hne2 v.associates_irreducible,
      ih, Associates.count_self v.associates_irreducible]

private lemma ideal_eq_of_associated {R : Type*} [CommRing R] {I J : Ideal R}
    (h : Associated I J) : I = J := by
  obtain ⟨u, rfl⟩ := h
  have hmul : ∀ A B : Ideal R, A * B ≤ A := fun A B ↦
    Submodule.mul_le.mpr fun _ ha b _ ↦ Ideal.mul_mem_right b A ha
  refine le_antisymm ?_ (hmul I u.1)
  have hu1 : (u.1 : Ideal R) * (u⁻¹).1 = 1 := u.val_inv
  have hid : I = (I * u.1) * (u⁻¹).1 := by
    rw [mul_assoc, hu1, mul_one]
  exact hid.trans_le (hmul (I * u.1) (u⁻¹).1)

/-- Multiplicity of `v.asIdeal` in a finite product of prime-ideal powers over a Dedekind domain. -/
theorem associates_count_finset_prod {R : Type*} [CommRing R] [IsDedekindDomain R]
    [DecidableEq (HeightOneSpectrum R)] (supp : Finset (HeightOneSpectrum R))
    (c : HeightOneSpectrum R → ℕ) (v : HeightOneSpectrum R) :
    (Associates.mk v.asIdeal).count
        (Associates.mk (∏ u ∈ supp, u.asIdeal ^ c u)).factors =
      if v ∈ supp then c v else 0 := by
  induction supp using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Associates.mk_one, Associates.factors_one,
      Associates.count_zero v.associates_irreducible]
    simp
  | @insert w s hw ih =>
    rw [Finset.prod_insert hw]
    have hne1 : Associates.mk (w.asIdeal ^ c w) ≠ 0 := by
      rw [Associates.mk_ne_zero, Ideal.zero_eq_bot]
      exact pow_ne_zero (c w) w.ne_bot
    have hne2 : Associates.mk (∏ u ∈ s, u.asIdeal ^ c u) ≠ 0 := by
      rw [Associates.mk_ne_zero, Ideal.zero_eq_bot]
      exact Finset.prod_ne_zero_iff.mpr fun u _ ↦ pow_ne_zero (c u) u.ne_bot
    rw [← Associates.mk_mul_mk, Associates.count_mul hne1 hne2 v.associates_irreducible, ih]
    by_cases hvw : v = w
    · subst hvw
      rw [associates_count_pow_self v (c v)]
      simp [hw]
    · have hcnt0 :
          (Associates.mk v.asIdeal).count (Associates.mk (w.asIdeal ^ c w)).factors = 0 := by
        induction c w with
        | zero =>
          rw [pow_zero, Associates.mk_one, Associates.factors_one,
            Associates.count_zero v.associates_irreducible]
        | succ k ihk =>
          have hne_k : Associates.mk (w.asIdeal ^ k) ≠ 0 := by
            rw [Associates.mk_ne_zero, Ideal.zero_eq_bot]
            exact pow_ne_zero k w.ne_bot
          have hne_w : Associates.mk w.asIdeal ≠ 0 := by
            rw [Associates.mk_ne_zero, Ideal.zero_eq_bot]
            exact w.ne_bot
          rw [pow_succ, ← Associates.mk_mul_mk,
            Associates.count_mul hne_k hne_w v.associates_irreducible, ihk, zero_add]
          exact Associates.count_eq_zero_of_ne v.associates_irreducible w.associates_irreducible
            fun h ↦ hvw (HeightOneSpectrum.ext
              (ideal_eq_of_associated (Associates.mk_eq_mk_iff_associated.mp h)))
      rw [hcnt0, zero_add]
      by_cases hvs : v ∈ s
      · simp [hvs]
      · simp [hvs, hvw]

/-- Additive `v`-adic valuation of a nonzero algebraic integer in terms of prime-factor count. -/
theorem toAdd_valuation_algebraMap_ne_zero {E : Type*} [Field E] [NumberField E]
    (v : HeightOneSpectrum (𝓞 E)) {a : 𝓞 E} (ha : a ≠ 0) :
    Multiplicative.toAdd (v.valuationOfNeZero
      (Units.mk0 (algebraMap (𝓞 E) E a)
        ((map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective (𝓞 E) E)).mpr ha))) =
      -(((Associates.mk v.asIdeal).count (Associates.mk (Ideal.span {a})).factors : ℕ) : ℤ) := by
  let au : Eˣ := Units.mk0 (algebraMap (𝓞 E) E a)
    ((map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective (𝓞 E) E)).mpr ha)
  have hval : WithZero.coe (v.valuationOfNeZero au) =
      WithZero.exp (-(((Associates.mk v.asIdeal).count
        (Associates.mk (Ideal.span {a})).factors : ℕ) : ℤ)) := by
    rw [v.valuationOfNeZero_eq au]
    change v.valuation E (algebraMap (𝓞 E) E a) = _
    rw [v.valuation_of_algebraMap, v.intValuation_if_neg ha]
  exact Multiplicative.toAdd.injective (WithZero.coe_inj.mp hval)

/-- Preservation of `valuationOfNeZero` along an unramified extension of number fields. -/
theorem valuation_eq_of_liesOver_unramified {E M₁ M₂ : Type*} [Field E] [NumberField E]
    [Field M₁] [NumberField M₁] [Algebra E M₁] [Field M₂] [NumberField M₂] [Algebra E M₂]
    [Algebra M₁ M₂] [IsScalarTower E M₁ M₂] {v : HeightOneSpectrum (𝓞 E)}
    (hur₂ : Algebra.IsUnramifiedIn (𝓞 M₂) v.asIdeal)
    {w₁ : HeightOneSpectrum (𝓞 M₁)} {w₂ : HeightOneSpectrum (𝓞 M₂)}
    (hw₁ : w₁.under (𝓞 E) = v) (hw₂ : w₂.asIdeal.LiesOver w₁.asIdeal) (x : M₁ˣ) :
    w₂.valuationOfNeZero (Units.map (algebraMap M₁ M₂).toMonoidHom x) =
      w₁.valuationOfNeZero x := by
  have _ : IsScalarTower (𝓞 E) (𝓞 M₁) (𝓞 M₂) := inferInstance
  have _ : Algebra.IsIntegral (𝓞 M₁) (𝓞 M₂) := Algebra.IsIntegral.of_finite (𝓞 M₁) (𝓞 M₂)
  have _ : FaithfulSMul (𝓞 M₁) (𝓞 M₂) := FaithfulSMul.of_field_isFractionRing (𝓞 M₁) (𝓞 M₂) M₁ M₂
  have _ : w₁.asIdeal.LiesOver v.asIdeal := HeightOneSpectrum.under_eq_iff_liesOver.mp hw₁
  have _ : w₂.asIdeal.LiesOver w₁.asIdeal := hw₂
  have hQv : w₂.asIdeal.LiesOver v.asIdeal := Ideal.LiesOver.trans w₂.asIdeal w₁.asIdeal v.asIdeal
  have hramE : w₂.asIdeal.ramificationIdx (𝓞 E) = 1 := hur₂.ramificationIdx_eq_one hQv
  have hramT := Ideal.ramificationIdx_tower (R := 𝓞 E) w₁.asIdeal w₂.asIdeal
  rw [hramE] at hramT
  have hram₁ : w₂.asIdeal.ramificationIdx (𝓞 M₁) = 1 := (mul_eq_one.mp hramT.symm).2
  have hv := HeightOneSpectrum.valuation_liesOver M₂ w₁ w₂ (x : M₁)
  rw [hram₁, pow_one] at hv
  apply WithZero.coe_inj.mp
  rw [HeightOneSpectrum.valuationOfNeZero_eq, HeightOneSpectrum.valuationOfNeZero_eq]
  exact hv.symm

/-- Restriction of an `S`-ramified compositum unit `x ∈ (↥(sSup (unramifiedGenSet E S)))ˣ` to a
unit of an intermediate subfield `M` containing `x`. -/
@[expose]
def sSupUnitRestrict {E : Type u} [Field E] {S : Set (HeightOneSpectrum (𝓞 E))}
    {M : IntermediateField E (AlgebraicClosure E)}
    (x : (↥(sSup (unramifiedGenSet E S)))ˣ)
    (hxM : ((x : ↥(sSup (unramifiedGenSet E S))) : AlgebraicClosure E) ∈ M) : Mˣ :=
  Units.mk0 ⟨_, hxM⟩ fun h0 ↦
    x.ne_zero (Subtype.ext (congrArg (Subtype.val : M → AlgebraicClosure E) h0))

/-- Galois invariance modulo `ℓ` of unramified valuations outside `S` for `G_E`-invariant Kummer
roots. -/
theorem modEll_ord_eq_across_primes {ℓ : ℕ} {E : Type} [Field E] [NumberField E]
    {S : Set (HeightOneSpectrum (𝓞 E))}
    {M : IntermediateField E (AlgebraicClosure E)} [NumberField M]
    (hM : M ∈ unramifiedGenSet E S) {x : (↥(sSup (unramifiedGenSet E S)))ˣ}
    (hxM : ((x : ↥(sSup (unramifiedGenSet E S))) : AlgebraicClosure E) ∈ M)
    (hgal_pow : ∀ τ : Gal(AlgebraicClosure E/E), ∃ u : (↥(sSup (unramifiedGenSet E S)))ˣ,
      τ ((x : ↥(sSup (unramifiedGenSet E S))) : AlgebraicClosure E) =
        ((x : ↥(sSup (unramifiedGenSet E S))) : AlgebraicClosure E) *
          ((u : ↥(sSup (unramifiedGenSet E S))) : AlgebraicClosure E) ^ ℓ)
    {v : HeightOneSpectrum (𝓞 E)} (hv : v ∉ S)
    {M' : IntermediateField E (AlgebraicClosure E)} [NumberField M']
    (hM' : M' ∈ unramifiedGenSet E S)
    (hle : M ≤ M') (w : HeightOneSpectrum (𝓞 M)) (Q : HeightOneSpectrum (𝓞 M'))
    (hw : w.under (𝓞 E) = v) (hQ : Q.under (𝓞 E) = v) :
    (-Multiplicative.toAdd (Q.valuationOfNeZero (sSupUnitRestrict x (hle hxM)))) % (ℓ : ℤ) =
      (-Multiplicative.toAdd (w.valuationOfNeZero (sSupUnitRestrict x hxM))) % (ℓ : ℤ) := by
  let xM : Mˣ := sSupUnitRestrict x hxM
  let xM' : M'ˣ := sSupUnitRestrict x (hle hxM)
  let ES := sSup (unramifiedGenSet E S)
  rcases mem_unramifiedGenSet_iff.mp hM with ⟨hfinM, _, _⟩
  rcases mem_unramifiedGenSet_iff.mp hM' with ⟨hfinM', hgalM', hurM'⟩
  have _ : FiniteDimensional E M := hfinM
  have _ : FiniteDimensional E M' := hfinM'
  have _ : IsGalois E M' := hgalM'
  let inc : M →ₐ[E] M' := IntermediateField.inclusion hle
  let _ : Algebra M M' := inc.toRingHom.toAlgebra
  have _ : IsScalarTower E M M' := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have _ : Algebra.IsIntegral (𝓞 M) (𝓞 M') := Algebra.IsIntegral.of_finite (𝓞 M) (𝓞 M')
  have _ : FaithfulSMul (𝓞 M) (𝓞 M') := FaithfulSMul.of_field_isFractionRing (𝓞 M) (𝓞 M') M M'
  obtain ⟨Q₀, hQ₀_under⟩ := HeightOneSpectrum.under_surjective (𝓞 M) (B := 𝓞 M') w
  have hQ₀_lies : Q₀.asIdeal.LiesOver w.asIdeal :=
    HeightOneSpectrum.under_eq_iff_liesOver.mp hQ₀_under
  have hQ₀_v : Q₀.under (𝓞 E) = v :=
    (HeightOneSpectrum.under_under (R := 𝓞 M) (A := 𝓞 E) (C := 𝓞 M') Q₀).trans
      ((congrArg (HeightOneSpectrum.under (𝓞 E)) hQ₀_under).trans hw)
  have hval_Q₀ : Q₀.valuationOfNeZero xM' = w.valuationOfNeZero xM :=
    valuation_eq_of_liesOver_unramified (hurM' v hv) hw hQ₀_lies xM
  have _ : IsGaloisGroup Gal(M'/E) (𝓞 E) (𝓞 M') :=
    IsGaloisGroup.of_isFractionRing Gal(M'/E) (𝓞 E) (𝓞 M') E M'
  obtain ⟨γ, hγ⟩ := Algebra.IsInvariant.exists_smul_of_under_eq (𝓞 E) (𝓞 M') Gal(M'/E)
    Q₀.asIdeal Q.asIdeal (congrArg HeightOneSpectrum.asIdeal (hQ₀_v.trans hQ.symm))
  let eInt : 𝓞 M' ≃+* 𝓞 M' := RingOfIntegers.mapRingEquiv γ.toRingEquiv
  have hring : (IsFractionRing.ringEquivOfRingEquiv eInt : M' ≃+* M') = γ.toRingEquiv := by
    apply RingEquiv.toRingHom_injective
    exact IsLocalization.ringHom_ext (𝓞 M')⁰ (RingHom.ext fun r ↦
      IsFractionRing.ringEquivOfRingEquiv_algebraMap eInt r)
  have hmap_id : Q.asIdeal = Ideal.map eInt Q₀.asIdeal := by
    rw [hγ]
    ext s
    rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem, Ideal.mem_map_iff_of_surjective eInt
      eInt.surjective]
    exact ⟨fun hs ↦ ⟨γ⁻¹ • s, hs, RingOfIntegers.ext (γ.apply_symm_apply s.1)⟩,
      fun ⟨r, hr, hrs⟩ ↦ hrs ▸ (show γ⁻¹ • eInt r = r from
        RingOfIntegers.ext (γ.symm_apply_apply r.1)).symm ▸ hr⟩
  have hv_γ : Q.valuationOfNeZero (Units.map γ.toRingHom.toMonoidHom xM') =
      Q₀.valuationOfNeZero xM' := by
    apply WithZero.coe_inj.mp
    rw [Q.valuationOfNeZero_eq, Q₀.valuationOfNeZero_eq]
    have hv1 := valuation_ringEquivOfRingEquiv (K := M') (K' := M') eInt hmap_id (xM' : M')
    rwa [hring] at hv1
  obtain ⟨τ, hτ⟩ := AlgEquiv.restrictNormalHom_surjective (AlgebraicClosure E) γ
  obtain ⟨u, hu⟩ := hgal_pow τ
  obtain ⟨Ku, hKu, hu_mem⟩ := exists_mem_unramifiedGenSet_of_mem_sSup (u : ↥ES).2
  let M'' : IntermediateField E (AlgebraicClosure E) := M' ⊔ Ku
  have hM'' : M'' ∈ unramifiedGenSet E S := sup_mem_unramifiedGenSet hM' hKu
  rcases mem_unramifiedGenSet_iff.mp hM'' with ⟨hfinM'', _, hurM''⟩
  have _ : FiniteDimensional E M'' := hfinM''
  have _ : NumberField M'' := NumberField.of_module_finite E M''
  let inc' : M' →ₐ[E] M'' := IntermediateField.inclusion le_sup_left
  let _ : Algebra M' M'' := inc'.toRingHom.toAlgebra
  have _ : IsScalarTower E M' M'' := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have _ : Algebra.IsIntegral (𝓞 M') (𝓞 M'') := Algebra.IsIntegral.of_finite (𝓞 M') (𝓞 M'')
  have _ : FaithfulSMul (𝓞 M') (𝓞 M'') := FaithfulSMul.of_field_isFractionRing (𝓞 M') (𝓞 M'') M' M''
  obtain ⟨P, hP_under⟩ := HeightOneSpectrum.under_surjective (𝓞 M') (B := 𝓞 M'') Q
  have hP_lies : P.asIdeal.LiesOver Q.asIdeal :=
    HeightOneSpectrum.under_eq_iff_liesOver.mp hP_under
  let uM'' : M''ˣ := Units.mk0 ⟨_, (le_sup_right : Ku ≤ M'') hu_mem⟩ fun h0 ↦
    u.ne_zero (Subtype.ext (congrArg (Subtype.val : M'' → AlgebraicClosure E) h0))
  have hγx : Units.map (algebraMap M' M'').toMonoidHom (Units.map γ.toRingHom.toMonoidHom xM') =
      Units.map (algebraMap M' M'').toMonoidHom xM' * uM'' ^ ℓ := by
    apply Units.ext
    rw [Units.val_mul, Units.val_pow_eq_pow_val]
    apply Subtype.ext
    have hc : ((AlgEquiv.restrictNormalHom ↥M' τ) (xM' : M') : AlgebraicClosure E) =
        τ ((x : ↥ES) : AlgebraicClosure E) :=
      τ.restrictNormal_commutes M' (xM' : M')
    rw [hτ] at hc
    exact hc.trans hu
  have hp1 := valuation_eq_of_liesOver_unramified (E := E) (M₁ := M') (M₂ := M'')
    (hurM'' v hv) hQ hP_lies (Units.map γ.toRingHom.toMonoidHom xM')
  have hp2 := valuation_eq_of_liesOver_unramified (E := E) (M₁ := M') (M₂ := M'')
    (hurM'' v hv) hQ hP_lies xM'
  rw [hγx, map_mul, map_pow, hp2] at hp1
  have hrel : Multiplicative.toAdd (Q₀.valuationOfNeZero xM') =
      Multiplicative.toAdd (Q.valuationOfNeZero xM') +
        (ℓ : ℤ) * Multiplicative.toAdd (P.valuationOfNeZero uM'') := by
    rw [← hv_γ, ← hp1, toAdd_mul, toAdd_pow]
    ring
  rw [← hval_Q₀, hrel]
  have hneg : -(Multiplicative.toAdd (Q.valuationOfNeZero xM') +
      (ℓ : ℤ) * Multiplicative.toAdd (P.valuationOfNeZero uM'')) =
      -Multiplicative.toAdd (Q.valuationOfNeZero xM') +
        (ℓ : ℤ) * (-Multiplicative.toAdd (P.valuationOfNeZero uM'')) := by ring
  rw [hneg, Int.add_mul_emod_self_left]

end KummerBrauerSandwich

end PaperLib.NumberTheory.Iwasawa.UnramifiedBrauerSandwich
