module

public import PaperLib.Algebra.KTheory.Devissage.Core
public import PaperLib.Algebra.KTheory.ReducedK0.Basic
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.ZMod.QuotientRing
public import Mathlib.RingTheory.Flat.Localization
public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import TauCeti.Algebra.Category.ModuleCat.CartanMap.RestrictScalars
public import TauCeti.Algebra.Category.ModuleCat.ChangeOfRings

import Mathlib.Algebra.Order.Field.Rat
import TauCeti.LinearAlgebra.FreeModule.PID

/-!
# Sharpness Counterexamples for Dévissage and Localization Exactness

This module establishes unconditional arithmetic counterexamples demonstrating the necessity of the
hypotheses in Quillen's dévissage theorem, Gabriel–Serre abelian localization, and base-change
functoriality on Grothendieck groups (Quillen 1973, §5; Srinivas 1996, Ch. 4; Weibel 2013, Ch. II,
§6 and Ch. V, §§4–6):

1. **Failure of dévissage without nilpotency (`ℤ`, `ℤ_(2)`, and `𝔪 = (2)`)**:
   * `maxIdealTwo` (`(2) ⊂ ℤ`) has separated `𝔪`-adic filtration (`iInf_maxIdealTwo_pow_eq_bot`),
     yet neither `maxIdealTwo` nor the maximal ideal of `Localization.AtPrime maxIdealTwo` is
     nilpotent (`maxIdealTwo_pow_ne_bot`, `not_isNilpotent_maxIdealTwo`,
     `localMaxIdealTwo_pow_ne_bot`).
   * Every module in `FGModuleCat ℤ` admitting a finite filtration by `2`-annihilated modules
     (`twoAnnihilatedProp`) is annihilated by `2 ^ N` for some `N : ℕ`
     (`exists_pow_two_smul_eq_zero_of_filtration`), so `ℤ` admits no finite filtration
     (`not_hasFiniteSubcatFiltration_int`).
   * While `pidG0EquivInt` identifies both `G₀(ZMod 2) ≃+ ℤ` and `G₀(ℤ) ≃+ ℤ`
     (`nontrivial_g0_zmodTwo`, `nontrivial_g0_int`), the class `[ZMod 2]` vanishes in `G₀(ℤ)`
     (`exactK0_fgModuleCat_zmodTwo_eq_zero`), making the dévissage pushforward
     `devissagePushforwardModTwo : G₀(ZMod 2) →+ G₀(ℤ)` identically zero
     (`devissagePushforwardModTwo_eq_zero`), hence neither injective nor surjective.
2. **Failure of Gabriel–Serre multiplicativity without extension closure (`ModuleCat ℤ`)**:
   * `twoKilledProp` (`∀ x, (2 : ℤ) • x = 0`) satisfies `ContainsZero`, `IsClosedUnderSubobjects`,
     and `IsClosedUnderQuotients`, but fails `IsClosedUnderExtensions` and `IsSerreClass`.
   * Under `isoModObjectProp` (definitionally equal to `ObjectProperty.isoModSerre` whenever
     `[IsSerreClass]` holds), both `modFourToModTwo : ZMod 4 ⟶ ZMod 2` and `modTwoToZero :
     ZMod 2 ⟶ 0` are isomorphisms modulo `twoKilledProp`, whereas their composite is not
     (`not_isoModObjectProp_comp`), refuting `IsStableUnderComposition` and `IsMultiplicative`.
3. **Failure of base-change exactness without flatness (`- ⊗[ℤ] ZMod 2` vs `- ⊗[ℤ] ℚ`)**:
   * Flat localization `- ⊗[ℤ] ℚ` preserves monomorphisms (`injective_rTensor_rat_of_injective`),
     makes `fgExtendScalarsFunctor (algebraMap ℤ ℚ)` conflation-exact on `FGModuleCat`, and induces
     `ratLocalizationG0Map : G₀(ℤ) →+ G₀(ℚ)`.
   * Non-flat reduction `- ⊗[ℤ] ZMod 2` annihilates the monomorphism `mulTwoIntLinearMap` on the
     nontrivial module `ℤ ⊗[ℤ] ZMod 2` (`rTensor_zmodTwo_mulTwo_eq_zero`,
     `not_injective_rTensor_zmodTwo_mulTwo`), refuting `Module.Flat ℤ (ZMod 2)`, breaking
     conflation-exactness of `fgExtendScalarsFunctor (Int.castRingHom (ZMod 2))`, and obstructing
     any group homomorphism `G₀(ℤ) →+ G₀(ZMod 2)` agreeing with scalar extension on object classes
     (`not_exists_g0_hom_fgExtendScalars_int_zmodTwo`).

## Main declarations

* `Algebra.KTheory.FailureExamples.maxIdealTwo`,
  `Algebra.KTheory.FailureExamples.twoAnnihilatedProp`,
  `Algebra.KTheory.FailureExamples.pidG0EquivInt`,
  `Algebra.KTheory.FailureExamples.devissagePushforwardModTwo`
* `Algebra.KTheory.FailureExamples.maxIdealTwo_pow_ne_bot`,
  `Algebra.KTheory.FailureExamples.not_isNilpotent_maxIdealTwo`,
  `Algebra.KTheory.FailureExamples.iInf_maxIdealTwo_pow_eq_bot`,
  `Algebra.KTheory.FailureExamples.localMaxIdealTwo_pow_ne_bot`,
  `Algebra.KTheory.FailureExamples.exists_pow_two_smul_eq_zero_of_filtration`,
  `Algebra.KTheory.FailureExamples.not_hasFiniteSubcatFiltration_int`,
  `Algebra.KTheory.FailureExamples.exactK0_fgModuleCat_zmodTwo_eq_zero`,
  `Algebra.KTheory.FailureExamples.devissagePushforwardModTwo_eq_zero`,
  `Algebra.KTheory.FailureExamples.not_injective_devissagePushforwardModTwo`,
  `Algebra.KTheory.FailureExamples.not_surjective_devissagePushforwardModTwo`
* `Algebra.KTheory.FailureExamples.isoModObjectProp`,
  `Algebra.KTheory.FailureExamples.twoKilledProp`,
  `Algebra.KTheory.FailureExamples.modFourToModTwo`,
  `Algebra.KTheory.FailureExamples.modTwoToZero`,
  `Algebra.KTheory.FailureExamples.not_isClosedUnderExtensions_twoKilledProp`,
  `Algebra.KTheory.FailureExamples.not_isoModObjectProp_comp`,
  `Algebra.KTheory.FailureExamples.not_isStableUnderComposition_twoKilledProp`,
  `Algebra.KTheory.FailureExamples.not_isMultiplicative_twoKilledProp`
* `Algebra.KTheory.FailureExamples.mulTwoIntLinearMap`,
  `Algebra.KTheory.FailureExamples.fgExtendScalarsFunctor`,
  `Algebra.KTheory.FailureExamples.ratLocalizationG0Map`,
  `Algebra.KTheory.FailureExamples.isConflationExact_fgExtendScalars_int_rat`,
  `Algebra.KTheory.FailureExamples.rTensor_zmodTwo_mulTwo_eq_zero`,
  `Algebra.KTheory.FailureExamples.not_injective_rTensor_zmodTwo_mulTwo`,
  `Algebra.KTheory.FailureExamples.not_flat_int_zmodTwo`,
  `Algebra.KTheory.FailureExamples.not_isConflationExact_fgExtendScalars_int_zmodTwo`,
  `Algebra.KTheory.FailureExamples.not_exists_g0_hom_fgExtendScalars_int_zmodTwo`
-/

public section

noncomputable section

open scoped TensorProduct

namespace PaperLib.Algebra.KTheory.FailureExamples

open CategoryTheory CategoryTheory.Limits Algebra.KTheory TauCeti

universe u v

/-! ### 1. Failure of Dévissage Without Nilpotency -/

section DevissageWithoutNilpotency

/-- The maximal ideal `𝔪 = (2)` of `ℤ`. -/
def maxIdealTwo : Ideal ℤ :=
  Ideal.span {(2 : ℤ)}

/-- Membership in `maxIdealTwo` is divisibility by `2`. -/
@[simp]
theorem mem_maxIdealTwo_iff (x : ℤ) : x ∈ maxIdealTwo ↔ (2 : ℤ) ∣ x :=
  Ideal.mem_span_singleton

/-- `maxIdealTwo` is a prime ideal of `ℤ`. -/
instance instIsPrimeMaxIdealTwo : maxIdealTwo.IsPrime := by
  have hp : Prime (2 : ℤ) := Int.prime_two
  exact (Ideal.span_singleton_prime (by decide : (2 : ℤ) ≠ 0)).mpr hp

/-- `maxIdealTwo` is a maximal ideal of `ℤ`, with residue field `ℤ ⧸ maxIdealTwo ≃+* ZMod 2`. -/
theorem isMaximal_maxIdealTwo : maxIdealTwo.IsMaximal :=
  PrincipalIdealRing.isMaximal_of_irreducible Int.prime_two.irreducible

/-- Canonical ring isomorphism `ℤ ⧸ maxIdealTwo ≃+* ZMod 2`. -/
def intQuotMaxIdealTwoRingEquiv : (ℤ ⧸ maxIdealTwo) ≃+* ZMod 2 :=
  Int.quotientSpanNatEquivZMod 2

/-- Every power `maxIdealTwo ^ n` of `𝔪 = (2) ⊂ ℤ` is nonzero, witnessed by `(2 : ℤ) ^ n ≠ 0`. -/
theorem maxIdealTwo_pow_ne_bot (n : ℕ) : maxIdealTwo ^ n ≠ ⊥ := by
  intro hbot
  have hmem : (2 : ℤ) ^ n ∈ maxIdealTwo ^ n :=
    Ideal.pow_mem_pow (Ideal.subset_span rfl) n
  rw [hbot, Ideal.mem_bot] at hmem
  exact pow_ne_zero n (by decide : (2 : ℤ) ≠ 0) hmem

/-- The maximal ideal `maxIdealTwo = (2) ⊂ ℤ` is not nilpotent. -/
theorem not_isNilpotent_maxIdealTwo : ¬ IsNilpotent maxIdealTwo := by
  rintro ⟨n, hn⟩
  exact maxIdealTwo_pow_ne_bot n hn

/-- Krull intersection for `maxIdealTwo`: the `(2)`-adic filtration on `ℤ` is separated
(`⨅ n : ℕ, maxIdealTwo ^ n = ⊥`), even though `maxIdealTwo` is not nilpotent. -/
theorem iInf_maxIdealTwo_pow_eq_bot : (⨅ n : ℕ, maxIdealTwo ^ n) = ⊥ := by
  rw [eq_bot_iff]
  intro x hx
  rw [Ideal.mem_bot]
  by_contra hx0
  have hmem : x ∈ maxIdealTwo ^ (x.natAbs + 1) := (Ideal.mem_iInf.mp hx) (x.natAbs + 1)
  rw [maxIdealTwo, Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hmem
  have hdvd_nat : 2 ^ (x.natAbs + 1) ∣ x.natAbs := by
    have hd := Int.natAbs_dvd_natAbs.mpr hmem
    simpa using hd
  have hpos : 0 < x.natAbs := Int.natAbs_pos.mpr hx0
  have hle : 2 ^ (x.natAbs + 1) ≤ x.natAbs := Nat.le_of_dvd hpos hdvd_nat
  have hlt : x.natAbs < 2 ^ (x.natAbs + 1) :=
    Nat.lt_trans (Nat.lt_succ_self x.natAbs) Nat.lt_two_pow_self
  exact Nat.lt_irrefl _ (Nat.lt_of_le_of_lt hle hlt)

/-- Over the discrete valuation localization `ℤ_(2) = Localization.AtPrime maxIdealTwo`, every
power of the maximal ideal is also nonzero. -/
theorem localMaxIdealTwo_pow_ne_bot (n : ℕ) :
    IsLocalRing.maximalIdeal (Localization.AtPrime maxIdealTwo) ^ n ≠ ⊥ := by
  intro hbot
  let R₂ := Localization.AtPrime maxIdealTwo
  have htwo_not_compl : (2 : ℤ) ∉ maxIdealTwo.primeCompl := by
    intro hmem
    exact hmem (Ideal.subset_span rfl)
  have htwo_max : algebraMap ℤ R₂ 2 ∈ IsLocalRing.maximalIdeal R₂ := by
    rw [IsLocalRing.mem_maximalIdeal]
    intro hunit
    exact htwo_not_compl ((IsLocalization.AtPrime.isUnit_to_map_iff R₂ maxIdealTwo 2).mp hunit)
  have hpow_mem : (algebraMap ℤ R₂ 2) ^ n ∈ IsLocalRing.maximalIdeal R₂ ^ n :=
    Ideal.pow_mem_pow htwo_max n
  rw [hbot, Ideal.mem_bot, ← map_pow] at hpow_mem
  have hinj : Function.Injective (algebraMap ℤ R₂) :=
    IsLocalization.injective R₂ maxIdealTwo.primeCompl_le_nonZeroDivisors
  have hzero : (2 : ℤ) ^ n = 0 := hinj (by simpa using hpow_mem)
  exact pow_ne_zero n (by decide : (2 : ℤ) ≠ 0) hzero

/-- Object property on `FGModuleCat ℤ` consisting of finitely generated `ℤ`-modules annihilated
by `2`. -/
def twoAnnihilatedProp : ObjectProperty (FGModuleCat.{0} ℤ) :=
  fun M ↦ ∀ x : M, (2 : ℤ) • x = 0

/-- Unfolding characterization of `twoAnnihilatedProp`. -/
theorem twoAnnihilatedProp_iff (M : FGModuleCat.{0} ℤ) :
    twoAnnihilatedProp M ↔ ∀ x : M, (2 : ℤ) • x = 0 := by
  rfl

/-- Positive producer witness: `FGModuleCat.of ℤ (ZMod 2)` satisfies `twoAnnihilatedProp`. -/
theorem twoAnnihilatedProp_zmodTwo :
    twoAnnihilatedProp (FGModuleCat.of ℤ (ZMod 2)) := by
  intro x
  revert x
  decide

/-- Every finitely generated `ℤ`-module `M` admitting a finite `twoAnnihilatedProp`-filtration is
annihilated by `(2 : ℤ) ^ N` for some `N : ℕ`. -/
theorem exists_pow_two_smul_eq_zero_of_filtration {M : FGModuleCat.{0} ℤ}
    (hM : HasFiniteSubcatFiltration twoAnnihilatedProp M) :
    ∃ N : ℕ, ∀ x : M, ((2 : ℤ) ^ N) • x = 0 := by
  induction hM with
  | of_isZero hz =>
    refine ⟨0, fun x ↦ ?_⟩
    rw [pow_zero, one_smul]
    have hid : (𝟙 _ : _ ⟶ _) = 0 := hz.eq_of_src (𝟙 _) 0
    exact congr($hid x)
  | of_prop hp =>
    refine ⟨1, fun x ↦ ?_⟩
    rw [pow_one]
    exact hp x
  | @of_iso X Y e _ ih =>
    obtain ⟨N, hN⟩ := ih
    refine ⟨N, fun y ↦ ?_⟩
    let fLin : X.obj →ₗ[ℤ] Y.obj := e.hom.hom.hom
    let gLin : Y.obj →ₗ[ℤ] X.obj := e.inv.hom.hom
    have hsmul : fLin (((2 : ℤ) ^ N) • gLin y) = ((2 : ℤ) ^ N) • fLin (gLin y) :=
      map_zsmul fLin ((2 : ℤ) ^ N) (gLin y)
    have hy : fLin (((2 : ℤ) ^ N) • gLin y) = 0 := by
      rw [hN (gLin y), map_zero]
    rw [hsmul] at hy
    have hcomp : fLin (gLin y) = y := congr($(e.inv_hom_id) y)
    rwa [hcomp] at hy
  | @of_shortExact S hS _ _ ih₁ ih₃ =>
    obtain ⟨N₁, hN₁⟩ := ih₁
    obtain ⟨N₃, hN₃⟩ := ih₃
    refine ⟨N₁ + N₃, fun x ↦ ?_⟩
    have hι : (ModuleCat.isFG.{0} ℤ).ι = forget₂ (FGModuleCat.{0} ℤ) (ModuleCat.{0} ℤ) := by rfl
    let _ : PreservesFiniteLimits (ModuleCat.isFG.{0} ℤ).ι :=
      hι.symm ▸ (inferInstance :
        PreservesFiniteLimits (forget₂ (FGModuleCat.{0} ℤ) (ModuleCat.{0} ℤ)))
    let _ : PreservesFiniteColimits (ModuleCat.isFG.{0} ℤ).ι :=
      hι.symm ▸ (inferInstance :
        PreservesFiniteColimits (forget₂ (FGModuleCat.{0} ℤ) (ModuleCat.{0} ℤ)))
    have hmap : (S.map (ModuleCat.isFG.{0} ℤ).ι).Exact :=
      hS.exact.map (ModuleCat.isFG.{0} ℤ).ι
    let fLin : S.X₁.obj →ₗ[ℤ] S.X₂.obj := S.f.hom.hom
    let gLin : S.X₂.obj →ₗ[ℤ] S.X₃.obj := S.g.hom.hom
    have hg_smul : gLin (((2 : ℤ) ^ N₃) • x) = ((2 : ℤ) ^ N₃) • gLin x :=
      map_zsmul gLin ((2 : ℤ) ^ N₃) x
    have hg0 : (S.map (ModuleCat.isFG.{0} ℤ).ι).g (((2 : ℤ) ^ N₃) • x) = 0 := by
      change gLin (((2 : ℤ) ^ N₃) • x) = 0
      rw [hg_smul, hN₃ (gLin x)]
    obtain ⟨y, hy⟩ :=
      (ShortComplex.moduleCat_exact_iff _).mp hmap (((2 : ℤ) ^ N₃) • x) hg0
    have hy' : fLin y = ((2 : ℤ) ^ N₃) • x := hy
    have hf_smul : fLin (((2 : ℤ) ^ N₁) • y) = ((2 : ℤ) ^ N₁) • fLin y :=
      map_zsmul fLin ((2 : ℤ) ^ N₁) y
    rw [pow_add, mul_smul]
    change ((2 : ℤ) ^ N₁) • (((2 : ℤ) ^ N₃) • x) = 0
    rw [← hy', ← hf_smul, hN₁ y, map_zero]

/-- Sharpness of nilpotency in dévissage: the regular module `ℤ` admits no finite filtration by
`2`-annihilated finitely generated `ℤ`-modules. -/
theorem not_hasFiniteSubcatFiltration_int :
    ¬ HasFiniteSubcatFiltration twoAnnihilatedProp (FGModuleCat.of ℤ ℤ) := by
  intro hfilt
  obtain ⟨N, hN⟩ := exists_pow_two_smul_eq_zero_of_filtration hfilt
  have h1 := hN (1 : ℤ)
  rw [smul_eq_mul, mul_one] at h1
  exact pow_ne_zero N (by decide : (2 : ℤ) ≠ 0) h1

/-- Over any principal ideal domain `R`, every finitely generated `R`-module admits a finite
resolution by finitely generated projective `R`-modules (of length at most `1`). -/
theorem finiteModules_le_admitsFiniteResolution_of_pid (R : Type u) [CommRing R] [IsDomain R]
    [IsPrincipalIdealRing R] :
    ModuleCat.isFG R ≤
      (ExactStructure.abelian (ModuleCat.{u} R)).admitsFiniteResolution
        (finiteProjectiveModules R) := by
  intro M hM
  have _ : Module.Finite R M := (ModuleCat.isFG_iff M).mp hM
  obtain ⟨d, f, hf⟩ := Module.Finite.exists_fin' R M
  let S := f.shortComplexKer
  have hS : S.ShortExact := f.shortExact_shortComplexKer hf
  have _ : Module.Free R f.ker := Submodule.free_of_isPrincipalIdealRing f.ker
  have hker_proj : finiteProjectiveModules R S.X₁ :=
    finiteProjectiveModules_iff.mpr ⟨inferInstanceAs (Module.Finite R f.ker),
      inferInstanceAs (Module.Projective R f.ker)⟩
  have hcov_proj : finiteProjectiveModules R S.X₂ :=
    finiteProjectiveModules_iff.mpr ⟨inferInstance, inferInstance⟩
  exact (ExactStructure.admitsFiniteResolution_iff _ _).mpr
    ⟨.step hcov_proj S.f S.g S.zero ((ExactStructure.abelian_conflation S).mpr hS)
      (.base hker_proj)⟩

/-- Over any principal ideal domain `R`, composing the inverse of the Cartan isomorphism
`K₀(R) ≃+ G₀(R)` with projective module rank `K₀(R) ≃+ ℤ` yields a canonical isomorphism
`G₀(R) ≃+ ℤ`. -/
def pidG0EquivInt (R : Type u) [CommRing R] [IsDomain R] [IsPrincipalIdealRing R] :
    ExactK0.{u} (finiteModulesExactStructure R) ≃+ ℤ :=
  (cartanEquiv R (finiteModules_le_admitsFiniteResolution_of_pid R)).symm.trans
    (projectiveFinrankEquiv R)

/-- `pidG0EquivInt R` sends the class `[R]` of the regular module to `1 : ℤ`. -/
@[simp]
theorem pidG0EquivInt_of_self (R : Type u) [CommRing R] [IsDomain R] [IsPrincipalIdealRing R] :
    pidG0EquivInt R (ExactK0.of (FGModuleCat.of R R)) = 1 := by
  have hcart :
      cartanEquiv R (finiteModules_le_admitsFiniteResolution_of_pid R)
          (ExactK0.of (freeUnitObj R)) =
        ExactK0.of (FGModuleCat.of R R) := by
    rw [cartanEquiv_apply, cartanMap_of]
    exact ExactK0.of_congr (ObjectProperty.isoMk _ (eqToIso (freeUnitObj_obj R)))
  rw [pidG0EquivInt, AddEquiv.trans_apply, ← hcart, AddEquiv.symm_apply_apply]
  exact projectiveFinrankEquiv_freeUnitObj R

/-- Every element of `G₀(R)` over a PID `R` is an integer multiple of `[R]`. -/
theorem eq_pidG0EquivInt_zsmul (R : Type u) [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
    (x : ExactK0.{u} (finiteModulesExactStructure R)) :
    x = pidG0EquivInt R x • ExactK0.of (FGModuleCat.of R R) := by
  apply (pidG0EquivInt R).injective
  rw [map_zsmul, pidG0EquivInt_of_self, smul_eq_mul, mul_one]

/-- `G₀(ZMod 2)` is nontrivial (`≃+ ℤ`). -/
theorem nontrivial_g0_zmodTwo :
    Nontrivial (ExactK0.{0} (finiteModulesExactStructure (ZMod 2))) :=
  (pidG0EquivInt (ZMod 2)).toEquiv.nontrivial

/-- `G₀(ℤ)` is nontrivial (`≃+ ℤ`). -/
theorem nontrivial_g0_int :
    Nontrivial (ExactK0.{0} (finiteModulesExactStructure ℤ)) :=
  (pidG0EquivInt ℤ).toEquiv.nontrivial

/-- From the exact sequence `0 → (2) → ℤ → ℤ/(2) → 0`, the class `[ZMod 2]` vanishes in `G₀(ℤ)`. -/
theorem exactK0_fgModuleCat_zmodTwo_eq_zero :
    (ExactK0.of (FGModuleCat.of ℤ (ZMod 2)) :
      ExactK0.{0} (finiteModulesExactStructure ℤ)) = 0 := by
  have hdecomp :
      (ExactK0.of (FGModuleCat.of ℤ ℤ) : ExactK0.{0} (finiteModulesExactStructure ℤ)) =
        ExactK0.of (FGModuleCat.of ℤ maxIdealTwo) +
          ExactK0.of (FGModuleCat.of ℤ (ℤ ⧸ maxIdealTwo)) :=
    exactK0_of_eq_submodule_add_quotient ℤ maxIdealTwo
  let mulTwoEquiv : ℤ ≃ₗ[ℤ] maxIdealTwo :=
    LinearEquiv.ofBijective
      { toFun := fun (n : ℤ) ↦ ⟨(2 : ℤ) * n, Ideal.mem_span_singleton.mpr ⟨n, rfl⟩⟩
        map_add' := fun a b ↦ Subtype.ext (mul_add (2 : ℤ) a b)
        map_smul' := fun r a ↦ Subtype.ext (by
          change (2 : ℤ) * (r * a) = r * ((2 : ℤ) * a)
          ring) }
      ⟨fun a b hab ↦ mul_left_cancel₀ (by decide : (2 : ℤ) ≠ 0) (congrArg Subtype.val hab),
        fun ⟨x, hx⟩ ↦ by
          obtain ⟨n, rfl⟩ := Ideal.mem_span_singleton.mp hx
          exact ⟨n, rfl⟩⟩
  let quotEquiv : (ℤ ⧸ maxIdealTwo) ≃ₗ[ℤ] ZMod 2 :=
    { intQuotMaxIdealTwoRingEquiv with
      map_smul' := fun r x ↦ by
        change intQuotMaxIdealTwoRingEquiv (r • x) = r • intQuotMaxIdealTwoRingEquiv x
        rw [zsmul_eq_mul, map_mul, map_intCast, zsmul_eq_mul] }
  have hiso_ideal :
      (ExactK0.of (FGModuleCat.of ℤ maxIdealTwo) :
        ExactK0.{0} (finiteModulesExactStructure ℤ)) =
      ExactK0.of (FGModuleCat.of ℤ ℤ) :=
    ExactK0.of_congr mulTwoEquiv.symm.toFGModuleCatIso
  have hiso_quot :
      (ExactK0.of (FGModuleCat.of ℤ (ℤ ⧸ maxIdealTwo)) :
        ExactK0.{0} (finiteModulesExactStructure ℤ)) =
      ExactK0.of (FGModuleCat.of ℤ (ZMod 2)) :=
    ExactK0.of_congr quotEquiv.toFGModuleCatIso
  rw [hiso_ideal, hiso_quot] at hdecomp
  exact add_left_cancel (hdecomp.symm.trans (add_zero _).symm)

/-- `ZMod 2` is finitely generated as a `ℤ`-module along `Int.castRingHom (ZMod 2)`. -/
theorem module_finite_zmodTwo_over_int :
    @Module.Finite ℤ (ZMod 2) _ _ (Int.castRingHom (ZMod 2)).toModule := by
  let _ : Module ℤ (ZMod 2) := (Int.castRingHom (ZMod 2)).toModule
  let q : ℤ →ₗ[ℤ] ZMod 2 :=
    { toFun := Int.castRingHom (ZMod 2)
      map_add' := map_add _
      map_smul' := fun r x ↦ by
        change (Int.castRingHom (ZMod 2)) (r * x) =
          (Int.castRingHom (ZMod 2) r) * (Int.castRingHom (ZMod 2) x)
        exact map_mul _ r x }
  exact Module.Finite.of_surjective q ZMod.intCast_surjective

/-- The dévissage pushforward homomorphism `G₀(ZMod 2) →+ G₀(ℤ)` induced by exact restriction of
scalars along `Int.castRingHom (ZMod 2) : ℤ →+* ZMod 2`. -/
def devissagePushforwardModTwo :
    ExactK0.{0} (finiteModulesExactStructure (ZMod 2)) →+
      ExactK0.{0} (finiteModulesExactStructure ℤ) :=
  (Int.castRingHom (ZMod 2)).finiteModulesK0Restrict module_finite_zmodTwo_over_int

/-- Sharpness of nilpotency in Quillen's dévissage theorem: without nilpotency of `(2) ⊂ ℤ`, the
pushforward `devissagePushforwardModTwo : G₀(ZMod 2) →+ G₀(ℤ)` vanishes identically (`= 0`). -/
theorem devissagePushforwardModTwo_eq_zero :
    devissagePushforwardModTwo = 0 := by
  refine ExactK0.hom_ext fun M ↦ ?_
  rw [eq_pidG0EquivInt_zsmul (ZMod 2) (ExactK0.of M), map_zsmul, AddMonoidHom.zero_apply]
  suffices hgen :
      devissagePushforwardModTwo (ExactK0.of (FGModuleCat.of (ZMod 2) (ZMod 2))) = 0 by
    rw [hgen, zsmul_zero]
  rw [devissagePushforwardModTwo, RingHom.finiteModulesK0Restrict_of]
  let f := Int.castRingHom (ZMod 2)
  let M₀ : FGModuleCat.{0} (ZMod 2) := FGModuleCat.of (ZMod 2) (ZMod 2)
  let R₀ : FGModuleCat.{0} ℤ :=
    (f.finiteModulesRestrictScalars module_finite_zmodTwo_over_int).obj M₀
  let e₁ : R₀.obj ≃ₗ[ℤ] (ModuleCat.restrictScalars f).obj M₀.obj :=
    ((f.finiteModulesRestrictScalarsCompιIso module_finite_zmodTwo_over_int).app M₀).toLinearEquiv
  let e₂ : (ModuleCat.restrictScalars f).obj M₀.obj ≃ₗ[ℤ] ZMod 2 :=
    { toFun := fun a ↦ a
      invFun := fun a ↦ a
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun r a ↦ by
        let a' : ZMod 2 := a
        change (r : ZMod 2) * a' = r • a'
        rw [zsmul_eq_mul] }
  have hcongr :
      (ExactK0.of R₀ : ExactK0.{0} (finiteModulesExactStructure ℤ)) =
        ExactK0.of (FGModuleCat.of ℤ (ZMod 2)) :=
    ExactK0.of_congr (e₁.trans e₂).toFGModuleCatIso
  exact hcongr.trans exactK0_fgModuleCat_zmodTwo_eq_zero

/-- `devissagePushforwardModTwo` is not injective. -/
theorem not_injective_devissagePushforwardModTwo :
    ¬ Function.Injective devissagePushforwardModTwo := by
  intro hinj
  have h10 :
      ExactK0.of (FGModuleCat.of (ZMod 2) (ZMod 2)) =
        (0 : ExactK0.{0} (finiteModulesExactStructure (ZMod 2))) := by
    apply hinj
    rw [devissagePushforwardModTwo_eq_zero, AddMonoidHom.zero_apply, map_zero]
  have hrk := congrArg (pidG0EquivInt (ZMod 2)) h10
  rw [pidG0EquivInt_of_self, map_zero] at hrk
  exact one_ne_zero hrk

/-- `devissagePushforwardModTwo` is not surjective. -/
theorem not_surjective_devissagePushforwardModTwo :
    ¬ Function.Surjective devissagePushforwardModTwo := by
  intro hsurj
  obtain ⟨x, hx⟩ := hsurj (ExactK0.of (FGModuleCat.of ℤ ℤ))
  rw [devissagePushforwardModTwo_eq_zero, AddMonoidHom.zero_apply] at hx
  have hrk := congrArg (pidG0EquivInt ℤ) hx.symm
  rw [pidG0EquivInt_of_self, map_zero] at hrk
  exact one_ne_zero hrk

end DevissageWithoutNilpotency

/-! ### 2. Failure of Gabriel–Serre Multiplicativity Without Extension Closure -/

section SerreWithoutExtensions

/-- Candidate class of morphisms in an abelian category `C` whose kernel and cokernel both satisfy
`P : ObjectProperty C`, defined without requiring `[P.IsSerreClass]`. -/
def isoModObjectProp {C : Type u} [Category.{v} C] [Abelian C] (P : ObjectProperty C) :
    MorphismProperty C :=
  fun _ _ f ↦ P (kernel f) ∧ P (cokernel f)

/-- Unfolding characterization of `isoModObjectProp`. -/
@[simp]
theorem isoModObjectProp_iff {C : Type u} [Category.{v} C] [Abelian C] (P : ObjectProperty C)
    {X Y : C} (f : X ⟶ Y) :
    isoModObjectProp P f ↔ P (kernel f) ∧ P (cokernel f) := by
  exact Iff.rfl

/-- Whenever `P` is a Serre class, `isoModObjectProp P` agrees definitionally with Mathlib's
`P.isoModSerre`. -/
@[simp]
theorem isoModObjectProp_eq_isoModSerre {C : Type u} [Category.{v} C] [Abelian C]
    (P : ObjectProperty C) [P.IsSerreClass] :
    isoModObjectProp P = P.isoModSerre := by
  rfl

/-- Object property on `ModuleCat ℤ` consisting of `ℤ`-modules annihilated by `2`. -/
def twoKilledProp : ObjectProperty (ModuleCat.{0} ℤ) :=
  fun M ↦ ∀ x : M, (2 : ℤ) • x = 0

/-- Unfolding characterization of `twoKilledProp`. -/
theorem twoKilledProp_iff (M : ModuleCat.{0} ℤ) :
    twoKilledProp M ↔ ∀ x : M, (2 : ℤ) • x = 0 := by
  rfl

/-- Positive producer witness: `ModuleCat.of ℤ (ZMod 2)` satisfies `twoKilledProp`. -/
theorem twoKilledProp_zmodTwo : twoKilledProp (ModuleCat.of ℤ (ZMod 2)) := by
  intro x
  revert x
  decide

/-- `ModuleCat.of ℤ (ZMod 4)` does not satisfy `twoKilledProp`. -/
theorem not_twoKilledProp_zmodFour : ¬ twoKilledProp (ModuleCat.of ℤ (ZMod 4)) := by
  intro h4
  have h1 : (2 : ℤ) • (1 : ZMod 4) = 0 := h4 (1 : ZMod 4)
  revert h1
  decide

/-- `twoKilledProp` contains zero objects. -/
theorem containsZero_twoKilledProp : twoKilledProp.ContainsZero where
  exists_zero :=
    ⟨ModuleCat.of ℤ PUnit, ModuleCat.isZero_of_subsingleton _, fun _ ↦ Subsingleton.elim _ _⟩

/-- `twoKilledProp` is closed under subobjects. -/
theorem isClosedUnderSubobjects_twoKilledProp : twoKilledProp.IsClosedUnderSubobjects where
  prop_of_mono {M N} i hi hN x := by
    let iLin : M →ₗ[ℤ] N := i.hom
    have hsmul : iLin ((2 : ℤ) • x) = (2 : ℤ) • iLin x := map_zsmul iLin (2 : ℤ) x
    apply (ModuleCat.mono_iff_injective i).mp hi
    change iLin ((2 : ℤ) • x) = iLin 0
    rw [hsmul, map_zero]
    exact hN (iLin x)

/-- `twoKilledProp` is closed under quotients. -/
theorem isClosedUnderQuotients_twoKilledProp : twoKilledProp.IsClosedUnderQuotients where
  prop_of_epi {M N} q hq hM y := by
    let qLin : M →ₗ[ℤ] N := q.hom
    obtain ⟨x, hx⟩ := (ModuleCat.epi_iff_surjective q).mp hq y
    have hx' : qLin x = y := hx
    have hsmul : qLin ((2 : ℤ) • x) = (2 : ℤ) • qLin x := map_zsmul qLin (2 : ℤ) x
    rw [← hx', ← hsmul, hM x, map_zero]

/-- Canonical reduction morphism `π : ZMod 4 ⟶ ZMod 2` in `ModuleCat ℤ`. -/
def modFourToModTwo : ModuleCat.of ℤ (ZMod 4) ⟶ ModuleCat.of ℤ (ZMod 2) :=
  ModuleCat.ofHom (ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2)).toAddMonoidHom.toIntLinearMap

/-- Canonical zero morphism `z : ZMod 2 ⟶ 0` in `ModuleCat ℤ`. -/
def modTwoToZero : ModuleCat.of ℤ (ZMod 2) ⟶ ModuleCat.of ℤ PUnit :=
  0

/-- `twoKilledProp` is NOT closed under extensions, witnessed by
`0 → ZMod 2 →[×2] ZMod 4 →[π] ZMod 2 → 0`. -/
theorem not_isClosedUnderExtensions_twoKilledProp :
    ¬ twoKilledProp.IsClosedUnderExtensions := by
  intro hext
  let incAdd : ZMod 2 →+ ZMod 4 :=
    { toFun := fun a ↦ 2 * (a.val : ZMod 4)
      map_zero' := by decide
      map_add' := by decide }
  let incLin : ZMod 2 →ₗ[ℤ] ZMod 4 := incAdd.toIntLinearMap
  let S : ShortComplex (ModuleCat.{0} ℤ) :=
    ShortComplex.mk (ModuleCat.ofHom incLin) modFourToModTwo
      (ModuleCat.hom_ext (LinearMap.ext fun (a : ZMod 2) ↦ by
        change (ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2)) (2 * (a.val : ZMod 4)) = 0
        revert a
        decide))
  have hexact : Function.Exact incLin modFourToModTwo.hom := by
    intro (b : ZMod 4)
    change (ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2)) b = 0 ↔
      ∃ a : ZMod 2, 2 * (a.val : ZMod 4) = b
    revert b
    decide
  have hinj : Function.Injective incLin := by
    intro (a₁ : ZMod 2) (a₂ : ZMod 2) h
    change 2 * (a₁.val : ZMod 4) = 2 * (a₂.val : ZMod 4) at h
    revert a₁ a₂ h
    decide
  have hsurj : Function.Surjective modFourToModTwo.hom := by
    intro (c : ZMod 2)
    change ∃ b : ZMod 4, (ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2)) b = c
    revert c
    decide
  have hSE : S.ShortExact := ModuleCat.shortComplex_shortExact S hexact hinj hsurj
  have hmid : twoKilledProp S.X₂ :=
    hext.prop_X₂_of_shortExact hSE twoKilledProp_zmodTwo twoKilledProp_zmodTwo
  exact not_twoKilledProp_zmodFour hmid

/-- `twoKilledProp` is not a Serre class in `ModuleCat ℤ`. -/
theorem not_isSerreClass_twoKilledProp : ¬ twoKilledProp.IsSerreClass := fun h ↦
  not_isClosedUnderExtensions_twoKilledProp h.toIsClosedUnderExtensions

/-- `modFourToModTwo` lies in `isoModObjectProp twoKilledProp`: both its kernel (`≅ ZMod 2`) and
its cokernel (`≅ 0`) are annihilated by `2`. -/
theorem isoModObjectProp_modFourToModTwo :
    isoModObjectProp twoKilledProp modFourToModTwo := by
  let _ : twoKilledProp.ContainsZero := containsZero_twoKilledProp
  let _ : twoKilledProp.IsClosedUnderSubobjects := isClosedUnderSubobjects_twoKilledProp
  let _ : twoKilledProp.IsClosedUnderQuotients := isClosedUnderQuotients_twoKilledProp
  refine ⟨?_, ?_⟩
  · intro k
    let K : ModuleCat.{0} ℤ := kernel modFourToModTwo
    let ι : K ⟶ ModuleCat.of ℤ (ZMod 4) := kernel.ι modFourToModTwo
    let ιLin : K →ₗ[ℤ] ZMod 4 := ι.hom
    have hsmul : ιLin ((2 : ℤ) • k) = (2 : ℤ) • ιLin k := map_zsmul ιLin (2 : ℤ) k
    apply (ModuleCat.mono_iff_injective ι).mp inferInstance
    change ιLin ((2 : ℤ) • k) = ιLin 0
    rw [hsmul, map_zero]
    have hk : modFourToModTwo.hom (ιLin k) = 0 :=
      congr($(kernel.condition modFourToModTwo) k)
    have hkill : ∀ a : ZMod 4,
        (ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2)) a = 0 → (2 : ℤ) • a = 0 := by
      decide
    exact hkill (ιLin k) hk
  · have _ : Epi modFourToModTwo := by
      rw [ModuleCat.epi_iff_surjective]
      intro (c : ZMod 2)
      change ∃ b : ZMod 4, (ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2)) b = c
      revert c
      decide
    exact twoKilledProp.prop_of_isZero (isZero_cokernel_of_epi modFourToModTwo)

/-- `modTwoToZero` lies in `isoModObjectProp twoKilledProp`: its kernel (`≅ ZMod 2`) and cokernel
(`≅ 0`) are both annihilated by `2`. -/
theorem isoModObjectProp_modTwoToZero :
    isoModObjectProp twoKilledProp modTwoToZero := by
  let _ : twoKilledProp.ContainsZero := containsZero_twoKilledProp
  let _ : twoKilledProp.IsClosedUnderSubobjects := isClosedUnderSubobjects_twoKilledProp
  let _ : twoKilledProp.IsClosedUnderQuotients := isClosedUnderQuotients_twoKilledProp
  rw [isoModObjectProp_iff, modTwoToZero]
  refine ⟨?_, ?_⟩
  · exact (twoKilledProp.prop_iff_of_iso kernelZeroIsoSource).mpr twoKilledProp_zmodTwo
  · exact (twoKilledProp.prop_iff_of_iso cokernelZeroIsoTarget).mpr
      (twoKilledProp.prop_of_isZero (ModuleCat.isZero_of_subsingleton _))

/-- Sharpness of extension closure in Gabriel–Serre localization: the composite
`modFourToModTwo ≫ modTwoToZero` does NOT lie in `isoModObjectProp twoKilledProp` because its
kernel (`≅ ZMod 4`) is not annihilated by `2`. -/
theorem not_isoModObjectProp_comp :
    ¬ isoModObjectProp twoKilledProp (modFourToModTwo ≫ modTwoToZero) := by
  let _ : twoKilledProp.IsClosedUnderSubobjects := isClosedUnderSubobjects_twoKilledProp
  let _ : twoKilledProp.IsClosedUnderQuotients := isClosedUnderQuotients_twoKilledProp
  rintro ⟨hker, _⟩
  have hcomp : modFourToModTwo ≫ modTwoToZero = 0 := by
    rw [modTwoToZero, Limits.comp_zero]
  rw [hcomp] at hker
  have h4 : twoKilledProp (ModuleCat.of ℤ (ZMod 4)) :=
    (twoKilledProp.prop_iff_of_iso kernelZeroIsoSource).mp hker
  exact not_twoKilledProp_zmodFour h4

/-- Without `IsClosedUnderExtensions`, `isoModObjectProp twoKilledProp` fails to be stable under
composition. -/
theorem not_isStableUnderComposition_twoKilledProp :
    ¬ (isoModObjectProp twoKilledProp).IsStableUnderComposition := by
  intro hcomp
  exact not_isoModObjectProp_comp
    (hcomp.comp_mem modFourToModTwo modTwoToZero
      isoModObjectProp_modFourToModTwo isoModObjectProp_modTwoToZero)

/-- Without `IsClosedUnderExtensions`, `isoModObjectProp twoKilledProp` fails to be a
multiplicative morphism system. -/
theorem not_isMultiplicative_twoKilledProp :
    ¬ (isoModObjectProp twoKilledProp).IsMultiplicative := fun hmul ↦
  not_isStableUnderComposition_twoKilledProp hmul.toIsStableUnderComposition

end SerreWithoutExtensions

/-! ### 3. Failure of Base-Change Exactness Without Flatness -/

section NonFlatBaseChange

/-- Multiplication by `2` as a `ℤ`-linear endomorphism of `ℤ`. -/
def mulTwoIntLinearMap : ℤ →ₗ[ℤ] ℤ :=
  (2 : ℤ) • LinearMap.id

/-- Evaluating `mulTwoIntLinearMap` multiplies by `2`. -/
@[simp]
theorem mulTwoIntLinearMap_apply (n : ℤ) : mulTwoIntLinearMap n = 2 * n := by
  simp [mulTwoIntLinearMap]

/-- `mulTwoIntLinearMap` is injective (`ℤ` is torsion-free). -/
theorem injective_mulTwoIntLinearMap : Function.Injective mulTwoIntLinearMap := by
  intro a b hab
  simp only [mulTwoIntLinearMap_apply] at hab
  exact mul_left_cancel₀ (by decide : (2 : ℤ) ≠ 0) hab

/-- Flat localization `- ⊗[ℤ] ℚ` preserves injectivity of arbitrary `ℤ`-linear maps. -/
theorem injective_rTensor_rat_of_injective {M N : Type*} [AddCommGroup M] [Module ℤ M]
    [AddCommGroup N] [Module ℤ N] {f : M →ₗ[ℤ] N} (hf : Function.Injective f) :
    Function.Injective (LinearMap.rTensor ℚ f) := by
  have _ : Module.Flat ℤ ℚ := IsLocalization.flat ℚ (nonZeroDivisors ℤ)
  exact Module.Flat.rTensor_preserves_injective_linearMap f hf

/-- Flat localization `- ⊗[ℤ] ℚ` carries `mulTwoIntLinearMap` to a bijection on `ℤ ⊗[ℤ] ℚ`. -/
theorem bijective_rTensor_rat_mulTwo :
    Function.Bijective (LinearMap.rTensor ℚ mulTwoIntLinearMap) := by
  refine ⟨injective_rTensor_rat_of_injective injective_mulTwoIntLinearMap, fun z ↦ ?_⟩
  let halfQ : ℚ →ₗ[ℤ] ℚ :=
    { toFun := fun q : ℚ ↦ (1 / 2 : ℚ) * q
      map_add' := fun a b ↦ mul_add (1 / 2 : ℚ) a b
      map_smul' := fun n q ↦ by
        simp only [RingHom.id_apply, zsmul_eq_mul]
        ring }
  refine ⟨LinearMap.lTensor ℤ halfQ z, ?_⟩
  refine TensorProduct.inductionOn z (fun n q ↦ ?_) fun u v hu hv ↦ ?_
  · rw [LinearMap.lTensor_tmul, LinearMap.rTensor_tmul, mulTwoIntLinearMap_apply]
    change (2 * n) ⊗ₜ[ℤ] ((1 / 2 : ℚ) * q) = n ⊗ₜ[ℤ] q
    rw [two_mul, TensorProduct.add_tmul, ← TensorProduct.tmul_add (R := ℤ)]
    congr 1
    ring
  · rw [map_add, map_add, hu, hv]

/-- Non-flat base change `- ⊗[ℤ] ZMod 2` annihilates the monomorphism `mulTwoIntLinearMap`. -/
theorem rTensor_zmodTwo_mulTwo_eq_zero :
    LinearMap.rTensor (ZMod 2) mulTwoIntLinearMap = 0 := by
  refine LinearMap.ext fun z ↦ TensorProduct.inductionOn z (fun n x ↦ ?_) fun u v hu hv ↦ ?_
  · rw [LinearMap.rTensor_tmul, mulTwoIntLinearMap_apply, LinearMap.zero_apply]
    rw [two_mul, TensorProduct.add_tmul, ← TensorProduct.tmul_add (R := ℤ)]
    have hx : x + x = 0 := by
      revert x
      decide
    rw [hx, TensorProduct.tmul_zero]
  · rw [map_add, map_add, hu, hv]

/-- `ℤ ⊗[ℤ] ZMod 2` is nontrivial, witnessed by `(1 : ℤ) ⊗ₜ (1 : ZMod 2) ≠ 0`. -/
theorem nontrivial_int_tensor_zmodTwo : Nontrivial (ℤ ⊗[ℤ] ZMod 2) := by
  refine ⟨⟨(1 : ℤ) ⊗ₜ[ℤ] (1 : ZMod 2), 0, fun h ↦ ?_⟩⟩
  have hlid := congrArg (TensorProduct.lid ℤ (ZMod 2)) h
  rw [TensorProduct.lid_tmul, one_smul, map_zero] at hlid
  exact one_ne_zero hlid

/-- Non-flat base change `- ⊗[ℤ] ZMod 2` fails to preserve injectivity of `mulTwoIntLinearMap`. -/
theorem not_injective_rTensor_zmodTwo_mulTwo :
    ¬ Function.Injective (LinearMap.rTensor (ZMod 2) mulTwoIntLinearMap) := by
  intro hinj
  have h10 : ((1 : ℤ) ⊗ₜ[ℤ] (1 : ZMod 2)) = 0 := by
    apply hinj
    rw [rTensor_zmodTwo_mulTwo_eq_zero, LinearMap.zero_apply, LinearMap.zero_apply]
  have hlid := congrArg (TensorProduct.lid ℤ (ZMod 2)) h10
  rw [TensorProduct.lid_tmul, one_smul, map_zero] at hlid
  exact one_ne_zero hlid

/-- `ZMod 2` is not a flat `ℤ`-module. -/
theorem not_flat_int_zmodTwo : ¬ Module.Flat ℤ (ZMod 2) := by
  intro hflat
  exact not_injective_rTensor_zmodTwo_mulTwo
    (Module.Flat.rTensor_preserves_injective_linearMap mulTwoIntLinearMap
      injective_mulTwoIntLinearMap)

/-- Extension of scalars `S ⊗_R -` on finitely generated left modules along a ring homomorphism
`f : R →+* S`, defined via `TauCeti.BalancedExtension.functor f`. -/
def fgExtendScalarsFunctor {R S : Type u} [Ring R] [Ring S] (f : R →+* S) :
    FGModuleCat.{u} R ⥤ FGModuleCat.{u} S :=
  (ModuleCat.isFG S).lift
    ((ModuleCat.isFG R).ι ⋙ BalancedExtension.functor.{u, u, u} f)
    fun M ↦ by
      have _ : Module.Finite R M.obj := (ModuleCat.isFG_iff M.obj).mp M.property
      exact (ModuleCat.isFG_iff _).mpr
        (inferInstanceAs (Module.Finite S (BalancedExtension f M.obj)))

/-- Underlying `ModuleCat S` object of `(fgExtendScalarsFunctor f).obj M`. -/
@[simp]
theorem fgExtendScalarsFunctor_obj_obj {R S : Type u} [Ring R] [Ring S] (f : R →+* S)
    (M : FGModuleCat.{u} R) :
    ((fgExtendScalarsFunctor f).obj M).obj = ModuleCat.of S (BalancedExtension f M.obj) := by
  rfl

/-- Underlying `ModuleCat S` morphism of `(fgExtendScalarsFunctor f).map g`. -/
@[simp]
theorem fgExtendScalarsFunctor_map_hom {R S : Type u} [Ring R] [Ring S] (f : R →+* S)
    {M N : FGModuleCat.{u} R} (g : M ⟶ N) :
    ((fgExtendScalarsFunctor f).map g).hom =
      eqToHom (fgExtendScalarsFunctor_obj_obj f M) ≫
        ModuleCat.ofHom (BalancedExtension.map f g.hom.hom) ≫
          eqToHom (fgExtendScalarsFunctor_obj_obj f N).symm := by
  rfl

/-- Additivity of `fgExtendScalarsFunctor f`. -/
instance instAdditiveFgExtendScalarsFunctor {R S : Type u} [Ring R] [Ring S] (f : R →+* S) :
    (fgExtendScalarsFunctor f).Additive := by
  have _ : (fgExtendScalarsFunctor f ⋙ (ModuleCat.isFG S).ι).Additive :=
    inferInstanceAs ((ModuleCat.isFG R).ι ⋙ BalancedExtension.functor.{u, u, u} f).Additive
  exact Functor.additive_of_comp_faithful _ (ModuleCat.isFG S).ι

/-- Flat localization `ℚ ⊗_ℤ -` defines a conflation-exact functor
`FGModuleCat ℤ ⥤ FGModuleCat ℚ` for the canonical abelian exact structures. -/
theorem isConflationExact_fgExtendScalars_int_rat :
    (ExactStructure.abelian (FGModuleCat.{0} ℤ)).IsConflationExact
      (ExactStructure.abelian (FGModuleCat.{0} ℚ))
      (fgExtendScalarsFunctor (algebraMap ℤ ℚ)) where
  map_conflation {T} hT := by
    rw [ExactStructure.abelian_conflation] at hT ⊢
    have hιZ : (ModuleCat.isFG.{0} ℤ).ι = forget₂ (FGModuleCat.{0} ℤ) (ModuleCat.{0} ℤ) := by rfl
    let _ : PreservesFiniteLimits (ModuleCat.isFG.{0} ℤ).ι :=
      hιZ.symm ▸ (inferInstance :
        PreservesFiniteLimits (forget₂ (FGModuleCat.{0} ℤ) (ModuleCat.{0} ℤ)))
    let _ : PreservesFiniteColimits (ModuleCat.isFG.{0} ℤ).ι :=
      hιZ.symm ▸ (inferInstance :
        PreservesFiniteColimits (forget₂ (FGModuleCat.{0} ℤ) (ModuleCat.{0} ℤ)))
    have hιQ : (ModuleCat.isFG.{0} ℚ).ι = forget₂ (FGModuleCat.{0} ℚ) (ModuleCat.{0} ℚ) := by rfl
    let _ : PreservesFiniteLimits (ModuleCat.isFG.{0} ℚ).ι :=
      hιQ.symm ▸ (inferInstance :
        PreservesFiniteLimits (forget₂ (FGModuleCat.{0} ℚ) (ModuleCat.{0} ℚ)))
    let _ : PreservesFiniteColimits (ModuleCat.isFG.{0} ℚ).ι :=
      hιQ.symm ▸ (inferInstance :
        PreservesFiniteColimits (forget₂ (FGModuleCat.{0} ℚ) (ModuleCat.{0} ℚ)))
    refine ShortExact.reflects_shortExact_of_faithful (ModuleCat.isFG.{0} ℚ).ι ?_
    rw [← ShortComplex.map_comp]
    have hTZ : (T.map (ModuleCat.isFG.{0} ℤ).ι).ShortExact := hT.map_of_exact _
    have _ : Module.Flat ℤ ℚ := IsLocalization.flat ℚ (nonZeroDivisors ℤ)
    let φ := algebraMap ℤ ℚ
    let natIso₀ :
        fgExtendScalarsFunctor φ ⋙ (ModuleCat.isFG.{0} ℚ).ι ≅
          (ModuleCat.isFG.{0} ℤ).ι ⋙ BalancedExtension.functor.{0, 0, 0} φ :=
      ObjectProperty.liftCompιIso _ _ _
    refine ShortComplex.shortExact_of_iso (T.mapNatIso natIso₀.symm) ?_
    rw [ShortComplex.map_comp]
    set S := T.map (ModuleCat.isFG.{0} ℤ).ι
    let e₁ : (BalancedExtension.functor.{0, 0, 0} φ).obj S.X₁ ≅
        ModuleCat.of ℚ (ℚ ⊗[ℤ] S.X₁) :=
      (BalancedExtension.extendScalarsIso φ).app S.X₁ ≪≫
        ModuleCat.extendScalarsAlgebraMapIso (R := ℤ) (S := ℚ) S.X₁
    let e₂ : (BalancedExtension.functor.{0, 0, 0} φ).obj S.X₂ ≅
        ModuleCat.of ℚ (ℚ ⊗[ℤ] S.X₂) :=
      (BalancedExtension.extendScalarsIso φ).app S.X₂ ≪≫
        ModuleCat.extendScalarsAlgebraMapIso (R := ℤ) (S := ℚ) S.X₂
    let e₃ : (BalancedExtension.functor.{0, 0, 0} φ).obj S.X₃ ≅
        ModuleCat.of ℚ (ℚ ⊗[ℤ] S.X₃) :=
      (BalancedExtension.extendScalarsIso φ).app S.X₃ ≪≫
        ModuleCat.extendScalarsAlgebraMapIso (R := ℤ) (S := ℚ) S.X₃
    let SQ : ShortComplex (ModuleCat.{0} ℚ) :=
      ShortComplex.mk
        (ModuleCat.ofHom (LinearMap.baseChange ℚ S.f.hom))
        (ModuleCat.ofHom (LinearMap.baseChange ℚ S.g.hom))
        (by
          apply ModuleCat.hom_ext
          rw [ModuleCat.hom_comp, ModuleCat.hom_ofHom, ModuleCat.hom_ofHom,
            ← LinearMap.baseChange_comp, ← ModuleCat.hom_comp, S.zero, ModuleCat.hom_zero,
            LinearMap.baseChange_zero, ModuleCat.hom_zero])
    have hcomm : ∀ {A B : ModuleCat.{0} ℤ} (h : A ⟶ B),
        ((BalancedExtension.extendScalarsIso φ).app A ≪≫
            ModuleCat.extendScalarsAlgebraMapIso (R := ℤ) (S := ℚ) A).hom ≫
          ModuleCat.ofHom (LinearMap.baseChange ℚ h.hom) =
        (BalancedExtension.functor.{0, 0, 0} φ).map h ≫
          ((BalancedExtension.extendScalarsIso φ).app B ≪≫
            ModuleCat.extendScalarsAlgebraMapIso (R := ℤ) (S := ℚ) B).hom := by
      intro A B h
      apply ModuleCat.hom_ext
      refine BalancedExtension.hom_ext fun m ↦ ?_
      change LinearMap.baseChange ℚ h.hom
          ((ModuleCat.extendScalarsAlgebraMapIso (R := ℤ) (S := ℚ) A).hom
            (((BalancedExtension.extendScalarsIso φ).hom.app A)
              (BalancedExtension.tmul φ 1 m))) =
        (ModuleCat.extendScalarsAlgebraMapIso (R := ℤ) (S := ℚ) B).hom
          (((BalancedExtension.extendScalarsIso φ).hom.app B)
            (BalancedExtension.map φ h.hom (BalancedExtension.tmul φ 1 m)))
      rw [BalancedExtension.extendScalarsIso_hom_app_tmul,
        ModuleCat.extendScalarsAlgebraMapIso_hom_tmul, LinearMap.baseChange_tmul,
        BalancedExtension.map_tmul, BalancedExtension.extendScalarsIso_hom_app_tmul,
        ModuleCat.extendScalarsAlgebraMapIso_hom_tmul]
    have hSQ_iso : S.map (BalancedExtension.functor.{0, 0, 0} φ) ≅ SQ :=
      ShortComplex.isoMk e₁ e₂ e₃ (hcomm S.f) (hcomm S.g)
    refine ShortComplex.shortExact_of_iso hSQ_iso.symm ?_
    have hexZ : Function.Exact S.f.hom S.g.hom :=
      (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact S).mp hTZ.exact
    have hbase_f : ⇑(LinearMap.baseChange ℚ S.f.hom) = ⇑(LinearMap.lTensor ℚ S.f.hom) := by rfl
    have hbase_g : ⇑(LinearMap.baseChange ℚ S.g.hom) = ⇑(LinearMap.lTensor ℚ S.g.hom) := by rfl
    apply ModuleCat.shortComplex_shortExact
    · change Function.Exact ⇑(LinearMap.baseChange ℚ S.f.hom) ⇑(LinearMap.baseChange ℚ S.g.hom)
      rw [hbase_f, hbase_g]
      exact Module.Flat.lTensor_exact ℚ hexZ
    · change Function.Injective ⇑(LinearMap.baseChange ℚ S.f.hom)
      rw [hbase_f]
      exact Module.Flat.lTensor_preserves_injective_linearMap S.f.hom hTZ.moduleCat_injective_f
    · change Function.Surjective ⇑(LinearMap.baseChange ℚ S.g.hom)
      rw [hbase_g]
      exact LinearMap.lTensor_surjective ℚ hTZ.moduleCat_surjective_g

/-- Induced flat-localization Grothendieck group homomorphism `G₀(ℤ) →+ G₀(ℚ)` along
`fgExtendScalarsFunctor (algebraMap ℤ ℚ)`. -/
def ratLocalizationG0Map :
    ExactK0.{0} (finiteModulesExactStructure ℤ) →+
      ExactK0.{0} (finiteModulesExactStructure ℚ) :=
  ExactK0.map (fgExtendScalarsFunctor (algebraMap ℤ ℚ))
    (by
      rw [finiteModulesExactStructure_eq_abelian ℤ, finiteModulesExactStructure_eq_abelian ℚ]
      exact isConflationExact_fgExtendScalars_int_rat)

/-- Evaluating `ratLocalizationG0Map` on an object class `[M]`. -/
@[simp]
theorem ratLocalizationG0Map_of (M : FGModuleCat.{0} ℤ) :
    ratLocalizationG0Map (ExactK0.of M) =
      ExactK0.of ((fgExtendScalarsFunctor (algebraMap ℤ ℚ)).obj M) :=
  ExactK0.map_of _ _ M

/-- `ratLocalizationG0Map` sends `[ℤ]` to `[ℚ]`. -/
theorem ratLocalizationG0Map_int_eq_rat :
    ratLocalizationG0Map (ExactK0.of (FGModuleCat.of ℤ ℤ)) =
      ExactK0.of (FGModuleCat.of ℚ ℚ) := by
  rw [ratLocalizationG0Map_of]
  exact ExactK0.of_congr
    (ObjectProperty.isoMk _ (BalancedExtension.ringRight (algebraMap ℤ ℚ)).toModuleIso)

/-- Sharpness of flatness for base-change exactness: `fgExtendScalarsFunctor (Int.castRingHom
(ZMod 2))` is NOT conflation-exact on `FGModuleCat ℤ` (`ExactStructure.abelian`). -/
theorem not_isConflationExact_fgExtendScalars_int_zmodTwo :
    ¬ (ExactStructure.abelian (FGModuleCat.{0} ℤ)).IsConflationExact
      (ExactStructure.abelian (FGModuleCat.{0} (ZMod 2)))
      (fgExtendScalarsFunctor (Int.castRingHom (ZMod 2))) := by
  intro hexact
  let Z₀ : FGModuleCat.{0} ℤ := FGModuleCat.of ℤ ℤ
  let qLin : ℤ →ₗ[ℤ] ZMod 2 := (Int.castAddHom (ZMod 2)).toIntLinearMap
  let T : ShortComplex (FGModuleCat.{0} ℤ) :=
    ShortComplex.mk
      (FGModuleCat.ofHom mulTwoIntLinearMap)
      (FGModuleCat.ofHom qLin)
      (ObjectProperty.hom_ext _ (ModuleCat.hom_ext (LinearMap.ext fun (n : ℤ) ↦ by
        change ((2 * n : ℤ) : ZMod 2) = 0
        have h2 : ((2 : ℤ) : ZMod 2) = 0 := by decide
        rw [Int.cast_mul, h2, zero_mul])))
  have hιZ : (ModuleCat.isFG.{0} ℤ).ι = forget₂ (FGModuleCat.{0} ℤ) (ModuleCat.{0} ℤ) := by rfl
  let _ : PreservesFiniteLimits (ModuleCat.isFG.{0} ℤ).ι :=
    hιZ.symm ▸ (inferInstance :
      PreservesFiniteLimits (forget₂ (FGModuleCat.{0} ℤ) (ModuleCat.{0} ℤ)))
  let _ : PreservesFiniteColimits (ModuleCat.isFG.{0} ℤ).ι :=
    hιZ.symm ▸ (inferInstance :
      PreservesFiniteColimits (forget₂ (FGModuleCat.{0} ℤ) (ModuleCat.{0} ℤ)))
  let S₀ : ShortComplex (ModuleCat.{0} ℤ) :=
    ShortComplex.mk
      (ModuleCat.ofHom mulTwoIntLinearMap)
      (ModuleCat.ofHom qLin)
      (ModuleCat.hom_ext (LinearMap.ext fun (n : ℤ) ↦ by
        change ((2 * n : ℤ) : ZMod 2) = 0
        have h2 : ((2 : ℤ) : ZMod 2) = 0 := by decide
        rw [Int.cast_mul, h2, zero_mul]))
  have hS₀ : S₀.ShortExact := by
    apply ModuleCat.shortComplex_shortExact
    · intro (a : ℤ)
      change (a : ZMod 2) = 0 ↔ ∃ b : ℤ, 2 * b = a
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
      exact ⟨fun ⟨b, hb⟩ ↦ ⟨b, hb.symm⟩, fun ⟨b, hb⟩ ↦ ⟨b, hb.symm⟩⟩
    · exact injective_mulTwoIntLinearMap
    · intro (c : ZMod 2)
      exact ZMod.intCast_surjective c
  have hT_mod : (T.map (ModuleCat.isFG.{0} ℤ).ι).ShortExact := hS₀
  have hT_conf : (ExactStructure.abelian (FGModuleCat.{0} ℤ)).Conflation T :=
    (ExactStructure.abelian_conflation T).mpr
      (ShortExact.reflects_shortExact_of_faithful (ModuleCat.isFG.{0} ℤ).ι hT_mod)
  have hmap_se :
      (T.map (fgExtendScalarsFunctor (Int.castRingHom (ZMod 2)))).ShortExact :=
    (ExactStructure.abelian_conflation _).mp (hexact.map_conflation hT_conf)
  have _ : Mono ((fgExtendScalarsFunctor (Int.castRingHom (ZMod 2))).map T.f) :=
    hmap_se.mono_f
  let π₂ := Int.castRingHom (ZMod 2)
  have hmap_zero : (fgExtendScalarsFunctor π₂).map T.f = 0 := by
    apply (ModuleCat.isFG (ZMod 2)).ι.map_injective
    rw [Functor.map_zero]
    apply ModuleCat.hom_ext
    refine BalancedExtension.hom_ext fun (n : ℤ) ↦ ?_
    change BalancedExtension.map π₂ mulTwoIntLinearMap (BalancedExtension.tmul π₂ 1 n) = 0
    rw [BalancedExtension.map_tmul, mulTwoIntLinearMap_apply]
    have hsmul :
        BalancedExtension.tmul π₂ (1 : ZMod 2) ((2 : ℤ) • n) =
          BalancedExtension.tmul π₂ ((1 : ZMod 2) * π₂ 2) n :=
      BalancedExtension.tmul_smul (f := π₂) (1 : ZMod 2) (2 : ℤ) n
    have h2 : π₂ 2 = 0 := by decide
    rw [← smul_eq_mul, hsmul, h2, mul_zero, BalancedExtension.zero_tmul]
  have hid_eq_zero :
      𝟙 ((fgExtendScalarsFunctor π₂).obj Z₀) = 0 :=
    (cancel_mono ((fgExtendScalarsFunctor π₂).map T.f)).mp
      (by rw [Category.id_comp, Limits.zero_comp, hmap_zero])
  let eRing := BalancedExtension.ringRight π₂
  have h10 : (1 : ZMod 2) = 0 := by
    have hid_mod := congrArg (ModuleCat.isFG (ZMod 2)).ι.map hid_eq_zero
    rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_zero] at hid_mod
    have hv0 : BalancedExtension.tmul π₂ (1 : ZMod 2) (1 : ℤ) = 0 :=
      congr($hid_mod (BalancedExtension.tmul π₂ (1 : ZMod 2) (1 : ℤ)))
    have hv1 := congrArg eRing hv0
    rw [BalancedExtension.ringRight_tmul, map_zero, map_one, mul_one] at hv1
    exact hv1
  exact one_ne_zero h10

/-- Sharpness of flatness for `G₀` base change: there exists NO group homomorphism
`φ : G₀(ℤ) →+ G₀(ZMod 2)` agreeing with `fgExtendScalarsFunctor (Int.castRingHom (ZMod 2))` on
object classes. -/
theorem not_exists_g0_hom_fgExtendScalars_int_zmodTwo :
    ¬ ∃ φ : ExactK0.{0} (finiteModulesExactStructure ℤ) →+
        ExactK0.{0} (finiteModulesExactStructure (ZMod 2)),
      ∀ M : FGModuleCat.{0} ℤ,
        φ (ExactK0.of M) =
          ExactK0.of ((fgExtendScalarsFunctor (Int.castRingHom (ZMod 2))).obj M) := by
  rintro ⟨φ, hφ⟩
  let π₂ := Int.castRingHom (ZMod 2)
  let M₂ : FGModuleCat.{0} ℤ := FGModuleCat.of ℤ (ZMod 2)
  have hzero : φ (ExactK0.of M₂) = 0 := by
    rw [exactK0_fgModuleCat_zmodTwo_eq_zero, map_zero]
  have hval : φ (ExactK0.of M₂) = ExactK0.of (FGModuleCat.of (ZMod 2) (ZMod 2)) := by
    rw [hφ M₂]
    let g : ZMod 2 →ₛₗ[π₂] ZMod 2 :=
      { toFun := fun x ↦ x
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun r x ↦ by
          change r • x = π₂ r * x
          rw [zsmul_eq_mul]
          rfl }
    let inv : ZMod 2 →ₗ[ZMod 2] BalancedExtension π₂ (ZMod 2) :=
      { toFun := fun s ↦ BalancedExtension.tmul π₂ s (1 : ZMod 2)
        map_add' := fun a b ↦ BalancedExtension.add_tmul a b 1
        map_smul' := fun r s ↦ (BalancedExtension.smul_tmul r s 1).symm }
    let eMod : BalancedExtension π₂ (ZMod 2) ≃ₗ[ZMod 2] ZMod 2 :=
      LinearEquiv.ofLinearMap (BalancedExtension.lift g) inv
        (LinearMap.ext fun s ↦ by simp [g, inv])
        (BalancedExtension.hom_ext fun (x : ZMod 2) ↦ by
          simp only [LinearMap.comp_apply, LinearMap.id_apply, BalancedExtension.lift_tmul,
            one_smul, g, inv]
          have hlhs : ((x.val : ℤ) • (1 : ZMod 2)) = x := by
            revert x
            decide
          have hrhs : (1 : ZMod 2) * π₂ (x.val : ℤ) = x := by
            change (1 : ZMod 2) * ((x.val : ℤ) : ZMod 2) = x
            revert x
            decide
          have hsmul :=
            BalancedExtension.tmul_smul (f := π₂) (1 : ZMod 2) (x.val : ℤ) (1 : ZMod 2)
          rw [hlhs, hrhs] at hsmul
          exact hsmul.symm)
    exact ExactK0.of_congr (ObjectProperty.isoMk _ eMod.toModuleIso)
  have heq :
      ExactK0.of (FGModuleCat.of (ZMod 2) (ZMod 2)) =
        (0 : ExactK0.{0} (finiteModulesExactStructure (ZMod 2))) :=
    hval.symm.trans hzero
  have hrk := congrArg (pidG0EquivInt (ZMod 2)) heq
  rw [pidG0EquivInt_of_self, map_zero] at hrk
  exact one_ne_zero hrk

end NonFlatBaseChange

end PaperLib.Algebra.KTheory.FailureExamples
