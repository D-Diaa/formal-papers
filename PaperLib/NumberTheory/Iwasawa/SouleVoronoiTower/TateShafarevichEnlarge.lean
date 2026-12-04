/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.Iwasawa.SouleChernSurjectivity.CoprimeGaloisDescent
public import PaperLib.NumberTheory.Iwasawa.TateTwistCohomology.CyclotomicTwist
public import PaperLib.NumberTheory.Iwasawa.UnramifiedTateTwist
public import Mathlib.NumberTheory.NumberField.ClassNumber
public import Mathlib.NumberTheory.NumberField.Cyclotomic.PID
public import TauCeti.NumberTheory.LocalField.FiniteExtension.IntermediateField
public import TauCeti.NumberTheory.LocalField.Unramified.Inertia.Cyclotomic
public import TauCeti.NumberTheory.NumberField.LocalGlobal.Semilocal.Basic
public import TauCeti.NumberTheory.Padics.UnitsDecomposition.Logarithm
public import TauCeti.RepresentationTheory.Homological.ContCohomology.Inflation.Basic
public import TauCeti.RepresentationTheory.Homological.ContCohomology.LongExact
public import TauCeti.RingTheory.DedekindDomain.AdicValuation.RamificationIndex

import Mathlib.FieldTheory.Galois.Profinite
import Mathlib.NumberTheory.RamificationInertia.Galois
import Mathlib.Topology.Compactness.Compact
import TauCeti.NumberTheory.Padics.PadicIntegers
import TauCeti.NumberTheory.Padics.RingHoms
import TauCeti.NumberTheory.RamificationInertia.Unramified
import TauCeti.RingTheory.RamificationInertia.Unramified
import TauCeti.RingTheory.RootsOfUnity.AlgebraicallyClosed
import TauCeti.Topology.Discrete

/-!
# $S$-Enlargement Invariance of $\Sha^1$ and Kummer–Bockstein Exponent Duality

Following J. Tate (*Invent. Math.* **36** (1976), 257–274, §2) and C. Soulé (*Invent. Math.* **55**
(1979), 251–295, §§I–II), this module establishes maximal $S$-ramified extensions and cyclotomic
characters, local unramified $H^1$ vanishing for $j \ne 0$ alongside weight-$0$ sharpness,
place-set enlargement invariance for locally trivial Shafarevich–Tate groups, and Kummer–Bockstein
finite-level $H^2$ and torsion-exponent finiteness criteria, with cubic and quintic cyclotomic
ground realizations. Paired 1-to-1
(`\label{sec:svt-tse-main}`).
-/

public noncomputable section

open Function IsDedekindDomain IsDedekindDomain.HeightOneSpectrum IntermediateField NumberField
open ValuativeRel TauCeti TauCeti.ContCohomology PaperLib.NumberTheory.Iwasawa
open PaperLib.NumberTheory.Iwasawa.CyclotomicTwist
open scoped AdicCompletionExtension NumberField TensorProduct Topology

namespace PaperLib.NumberTheory.Iwasawa.SouleVoronoiTower.TateShafarevichEnlarge

attribute [local instance]
  ModPowTateTwist.instAddCommGroup ModPowTateTwist.instTopologicalSpace
  ModPowTateTwist.instDiscreteTopology ModPowTateTwist.instIsTopologicalAddGroup
  ModPowTateTwist.instSubsingletonZero ModPowTateTwist.instSMulG
  ModPowTateTwist.instDistribMulActionG ModPowTateTwist.instContinuousSMulG
  DivisibleTateTwist.instAddCommGroup DivisibleTateTwist.instTopologicalSpace
  DivisibleTateTwist.instDiscreteTopology DivisibleTateTwist.instIsTopologicalAddGroup
  DivisibleTateTwist.instSMulG DivisibleTateTwist.instDistribMulActionG
  DivisibleTateTwist.instContinuousSMulG

universe u

/-! ### 1. Exposed Maximal $S$-Ramified Extensions and Cyclotomic Characters -/

section MaximalSRamified

/-- Generating family of finite Galois subextensions unramified outside `S`
(`\label{def:svt-tse-sramified-carriers}`). -/
@[expose]
def ramifiedGenSet (F : Type u) [Field F]
    (S : Set (HeightOneSpectrum (𝓞 F))) : Set (IntermediateField F (AlgebraicClosure F)) :=
  {E | FiniteDimensional F E ∧ IsGalois F E ∧
    ∀ v : HeightOneSpectrum (𝓞 F), v ∉ S → Algebra.IsUnramifiedIn (𝓞 E) v.asIdeal}

/-- Membership in `ramifiedGenSet F S` (`\label{def:svt-tse-sramified-carriers}`). -/
theorem mem_ramifiedGenSet_iff {F : Type u} [Field F] {S : Set (HeightOneSpectrum (𝓞 F))}
    {E : IntermediateField F (AlgebraicClosure F)} :
    E ∈ ramifiedGenSet F S ↔ FiniteDimensional F E ∧ IsGalois F E ∧
      ∀ v : HeightOneSpectrum (𝓞 F), v ∉ S → Algebra.IsUnramifiedIn (𝓞 E) v.asIdeal :=
  Iff.rfl

/-- Exposed maximal $S$-ramified subextension $F_S \subseteq \overline{F}$
(`\label{def:svt-tse-sramified-carriers}`). -/
@[expose]
def ramifiedMaxField (F : Type u) [Field F]
    (S : Set (HeightOneSpectrum (𝓞 F))) : IntermediateField F (AlgebraicClosure F) :=
  sSup (ramifiedGenSet F S)

/-- Defining equation of `ramifiedMaxField F S` (`\label{def:svt-tse-sramified-carriers}`). -/
theorem ramifiedMaxField_def (F : Type u) [Field F] (S : Set (HeightOneSpectrum (𝓞 F))) :
    ramifiedMaxField F S = sSup (ramifiedGenSet F S) := rfl

/-- Normality of `ramifiedMaxField F S` (`\label{prop:svt-tse-sramified-lattice}`). -/
@[expose]
scoped instance instNormalField (F : Type u) [Field F]
    (S : Set (HeightOneSpectrum (𝓞 F))) : Normal F (ramifiedMaxField F S) := by
  let genSet := ramifiedGenSet F S
  have instN (E : genSet) : Normal F E.1 := E.2.2.1.to_normal
  have heq : ramifiedMaxField F S = ⨆ E : genSet, E.1 := sSup_eq_iSup' genSet
  exact heq ▸ IntermediateField.normal_iSup F (AlgebraicClosure F) Subtype.val

/-- Galoisness of `ramifiedMaxField F S` (`\label{prop:svt-tse-sramified-lattice}`). -/
@[expose]
scoped instance instGaloisField (F : Type u) [Field F] [NumberField F]
    (S : Set (HeightOneSpectrum (𝓞 F))) : IsGalois F (ramifiedMaxField F S) where
  to_isSeparable := Algebra.IsSeparable.of_integral F _
  to_normal := inferInstance

/-- Normality of `(ramifiedMaxField F S).fixingSubgroup`
(`\label{prop:svt-tse-sramified-lattice}`). -/
@[expose]
scoped instance instNormalFixing (F : Type u) [Field F]
    [NumberField F] (S : Set (HeightOneSpectrum (𝓞 F))) :
    (ramifiedMaxField F S).fixingSubgroup.Normal :=
  (InfiniteGalois.normal_iff_isGalois (ramifiedMaxField F S)).mpr inferInstance

/-- Monotonicity of `ramifiedMaxField F S` (`\label{prop:svt-tse-sramified-lattice}`). -/
theorem ramifiedMaxField_mono {F : Type u} [Field F]
    {S₁ S₂ : Set (HeightOneSpectrum (𝓞 F))} (h₁₂ : S₁ ⊆ S₂) :
    ramifiedMaxField F S₁ ≤ ramifiedMaxField F S₂ :=
  sSup_le_sSup fun _ ⟨hfd, hgal, hur⟩ ↦ ⟨hfd, hgal, fun v hv₂ ↦ hur v (fun hv₁ ↦ hv₂ (h₁₂ hv₁))⟩

/-- Continuous surjective quotient homomorphism $G_F \toₜ* \mathrm{Gal}(F_S / F)$
(`\label{def:svt-tse-sramified-carriers}`). -/
@[expose]
def ramifiedMk (F : Type u) [Field F] (S : Set (HeightOneSpectrum (𝓞 F))) :
    Field.absoluteGaloisGroup F →ₜ* Gal(↥(ramifiedMaxField F S)/F) :=
  ⟨(AlgEquiv.restrictNormalHom (ramifiedMaxField F S)).comp
      (show Field.absoluteGaloisGroup F →* Gal(AlgebraicClosure F/F) from MonoidHom.id _),
    InfiniteGalois.restrictNormalHom_continuous (ramifiedMaxField F S)⟩

/-- Evaluation of `ramifiedMk F S` (`\label{def:svt-tse-sramified-carriers}`). -/
@[scoped simp]
theorem ramifiedMk_apply (F : Type u) [Field F] (S : Set (HeightOneSpectrum (𝓞 F)))
    (σ : Field.absoluteGaloisGroup F) :
    ramifiedMk F S σ =
      AlgEquiv.restrictNormalHom (ramifiedMaxField F S) (σ : Gal(AlgebraicClosure F/F)) := rfl

/-- Surjectivity of `ramifiedMk F S` (`\label{prop:svt-tse-sramified-lattice}`). -/
theorem surjective_ramifiedMk (F : Type u) [Field F] (S : Set (HeightOneSpectrum (𝓞 F))) :
    Surjective (ramifiedMk F S) := AlgEquiv.restrictNormalHom_surjective (AlgebraicClosure F)

private theorem isGalois_algClosure (F : Type*) [Field F] [CharZero F] :
    IsGalois F (AlgebraicClosure F) where
  to_isSeparable := Algebra.IsSeparable.of_integral F _
  to_normal := { splits' := fun _ ↦ IsAlgClosed.splits _ }

private theorem normal_adjoin_of_pow_eq_one {F : Type u} [Field F] [CharZero F] {m : ℕ} (hm : 0 < m)
    {ζ : AlgebraicClosure F} (hζ : ζ ^ m = 1) :
    IsGalois F ↥(IntermediateField.adjoin F ({ζ} : Set (AlgebraicClosure F))) := by
  have _ : NeZero m := ⟨hm.ne'⟩
  have _ : IsGalois F (AlgebraicClosure F) := isGalois_algClosure F
  obtain ⟨ξ, hξ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot (AlgebraicClosure F) m
  let Fζ : IntermediateField F (AlgebraicClosure F) := IntermediateField.adjoin F {ζ}
  refine (InfiniteGalois.normal_iff_isGalois Fζ).mp ⟨fun σ hσ τ ⟨x, hx⟩ ↦ ?_⟩
  obtain ⟨a, _, ha⟩ := (hξ.isUnit_unit hm.ne').eq_pow_of_mem_rootsOfUnity
    (rootsOfUnity.mkOfPowEq ζ hζ).2
  have hζ_eq : ζ = ξ ^ a := by simpa using (congrArg Units.val ha).symm
  have hpow : (τ⁻¹ ξ) ^ m = 1 := by rw [← map_pow, hξ.pow_eq_one, map_one]
  obtain ⟨b, _, hb⟩ := (hξ.isUnit_unit hm.ne').eq_pow_of_mem_rootsOfUnity
    (rootsOfUnity.mkOfPowEq (τ⁻¹ ξ) hpow).2
  have hτξ : τ⁻¹.toAlgHom ξ = ξ ^ b := by simpa using congrArg Units.val hb.symm
  have hτζ : τ⁻¹.toAlgHom ζ = ζ ^ b := by rw [hζ_eq, map_pow, hτξ, ← pow_mul, mul_comm, pow_mul]
  have hmap : Fζ.map τ⁻¹.toAlgHom ≤ Fζ := by
    rw [IntermediateField.adjoin_map, Set.image_singleton, IntermediateField.adjoin_le_iff,
      Set.singleton_subset_iff, hτζ]
    exact pow_mem (IntermediateField.mem_adjoin_simple_self F ζ) b
  have h1 : σ (τ⁻¹ x) = τ⁻¹ x := hσ ⟨τ⁻¹ x, hmap ⟨x, hx, rfl⟩⟩
  change τ (σ (τ⁻¹ x)) = x
  rw [h1]
  exact τ.apply_symm_apply x

private theorem kummer_mem_ramifiedMaxField {ℓ : ℕ} [hℓ : Fact ℓ.Prime]
    {F : Type u} [Field F] [NumberField F] {S : Set (HeightOneSpectrum (𝓞 F))}
    (hSℓ : primesAboveSet F ℓ ⊆ S) (n : ℕ) {ζ : AlgebraicClosure F} (hζ : ζ ^ ℓ ^ n = 1) :
    ζ ∈ ramifiedMaxField F S := by
  have hln_pos : 0 < ℓ ^ n := pow_pos hℓ.out.pos n
  let E : IntermediateField F (AlgebraicClosure F) := IntermediateField.adjoin F {ζ}
  have instFDE : FiniteDimensional F E :=
    IntermediateField.adjoin.finiteDimensional ((IsIntegral.pow_iff hln_pos).mp
      (hζ.symm ▸ isIntegral_one))
  have _ : NumberField E := NumberField.of_module_finite F E
  have instGalE : IsGalois F E := normal_adjoin_of_pow_eq_one hln_pos hζ
  have hur : ∀ v : HeightOneSpectrum (𝓞 F), v ∉ S → Algebra.IsUnramifiedIn (𝓞 E) v.asIdeal := by
    intro v hvS
    have hlv : (ℓ : 𝓞 F) ∉ v.asIdeal := fun hmem ↦ hvS (hSℓ (mem_primesAboveSet_iff.mpr hmem))
    have hln_v : ((ℓ ^ n : ℕ) : 𝓞 F) ∉ v.asIdeal := by
      rw [Nat.cast_pow]
      exact fun hpow ↦ hlv (v.isPrime.mem_of_pow_mem n hpow)
    exact isUnramifiedIn_of_radical_unit hln_pos.ne' (u := 1) (Subtype.ext (by simpa [E] using hζ))
      (adjoin_coe_eq_top_of_adjoin_simple ζ) hln_v
  exact le_sSup (mem_ramifiedGenSet_iff.mpr ⟨instFDE, instGalE, hur⟩)
    (IntermediateField.mem_adjoin_simple_self F ζ)

private theorem fixingSubgroup_sRamified_le_ker_cyclotomic {ℓ : ℕ} [Fact ℓ.Prime]
    {F : Type u} [Field F] [NumberField F] {S : Set (HeightOneSpectrum (𝓞 F))}
    (hSℓ : primesAboveSet F ℓ ⊆ S) {σ : Field.absoluteGaloisGroup F}
    (hσ : (σ : Gal(AlgebraicClosure F/F)) ∈ (ramifiedMaxField F S).fixingSubgroup) :
    localCyclotomicCharacter ℓ F σ = 1 := by
  rw [localCyclotomicCharacter_apply, cyclotomicCharacter_eq_one_iff]
  exact fun n t ht ↦ hσ ⟨t, kummer_mem_ramifiedMaxField hSℓ n ht⟩

/-- Continuous $\ell$-adic cyclotomic character on `Gal(↥(ramifiedMaxField F S)/F)` when
`primesAboveSet F ℓ ⊆ S` (`\label{def:svt-tse-sramified-carriers}`). -/
@[expose]
def ramifiedCycChar (ℓ : ℕ) [Fact ℓ.Prime] (F : Type u) [Field F] [NumberField F]
    (S : Set (HeightOneSpectrum (𝓞 F))) (hSℓ : primesAboveSet F ℓ ⊆ S) :
    Gal(↥(ramifiedMaxField F S)/F) →ₜ* ℤ_[ℓ]ˣ :=
  let M := ramifiedMaxField F S
  let χGal := (localCyclotomicCharacter ℓ F).comp
    (show Gal(AlgebraicClosure F/F) →* Field.absoluteGaloisGroup F from MonoidHom.id _)
  let qBar : Gal(AlgebraicClosure F/F) ⧸ M.fixingSubgroup →* ℤ_[ℓ]ˣ :=
    QuotientGroup.lift M.fixingSubgroup χGal
      (fun σ hσ ↦ by exact fixingSubgroup_sRamified_le_ker_cyclotomic hSℓ (σ := σ) hσ)
  have hcont : Continuous qBar :=
    (QuotientGroup.isQuotientMap_mk M.fixingSubgroup).continuous_iff.mpr
      (localCyclotomicCharacter_continuous ℓ F)
  let qEquiv := quotientFixingSubgroupEquiv F (AlgebraicClosure F) M
  ContinuousMonoidHom.comp ⟨qBar, hcont⟩ ⟨qEquiv.symm.toMonoidHom, qEquiv.continuous_invFun⟩

/-- Compatibility of `ramifiedCycChar` with `AlgEquiv.restrictNormalHom`
(`\label{prop:svt-tse-sramified-lattice}`). -/
@[scoped simp]
theorem ramifiedCycChar_mk (ℓ : ℕ) [Fact ℓ.Prime]
    (F : Type u) [Field F] [NumberField F] (S : Set (HeightOneSpectrum (𝓞 F)))
    (hSℓ : primesAboveSet F ℓ ⊆ S) (σ : Field.absoluteGaloisGroup F) :
    ramifiedCycChar ℓ F S hSℓ
        (AlgEquiv.restrictNormalHom (ramifiedMaxField F S) (σ : Gal(AlgebraicClosure F/F))) =
      localCyclotomicCharacter ℓ F σ := by
  let M := ramifiedMaxField F S
  let σG : Gal(AlgebraicClosure F/F) := σ
  let χGal := (localCyclotomicCharacter ℓ F).comp
    (show Gal(AlgebraicClosure F/F) →* Field.absoluteGaloisGroup F from MonoidHom.id _)
  change QuotientGroup.lift M.fixingSubgroup χGal
      (fun τ hτ ↦ by exact fixingSubgroup_sRamified_le_ker_cyclotomic hSℓ (σ := τ) hτ)
      ((quotientFixingSubgroupEquiv F (AlgebraicClosure F) M).symm
        (AlgEquiv.restrictNormalHom M σG)) = localCyclotomicCharacter ℓ F σ
  rw [quotientFixingSubgroupEquiv_symm_restrictNormalHom σG]
  rfl

end MaximalSRamified

/-! ### 2. Local Unramified $H^1$ Vanishing ($j \ne 0$), $j = 0$ Sharpness, and Local-Global Inertia
-/

section LocalUnramifiedAndInertia

/-- Away from `primesAboveSet F ℓ`, $\ell$ is coprime to the residue characteristic of $F_v$
(`\label{thm:svt-tse-local-unramified}`). -/
theorem coprime_ringChar_adicCompletion {ℓ : ℕ} [hℓ : Fact ℓ.Prime]
    {F : Type u} [Field F] [NumberField F] {v : HeightOneSpectrum (𝓞 F)}
    (hv : v ∉ primesAboveSet F ℓ) : ℓ.Coprime (ringChar 𝓀[v.adicCompletion F]) := by
  have hnot_mem : (ℓ : 𝓞 F) ∉ v.asIdeal := fun hm ↦ hv (mem_primesAboveSet_iff.mpr hm)
  have hne_quot : (ℓ : 𝓞 F ⧸ v.asIdeal) ≠ 0 := by
    change Ideal.Quotient.mk v.asIdeal (ℓ : 𝓞 F) ≠ 0
    rwa [ne_eq, Ideal.Quotient.eq_zero_iff_mem]
  have hne_res : (ℓ : 𝓀[v.adicCompletion F]) ≠ 0 := by
    have hmap : v.residueFieldEquivAdicCompletion (K := F) (ℓ : 𝓞 F ⧸ v.asIdeal) =
        (ℓ : 𝓀[v.adicCompletion F]) := map_natCast _ ℓ
    rw [← hmap]
    exact (v.residueFieldEquivAdicCompletion (K := F)).map_ne_zero_iff.mpr hne_quot
  have hnot_dvd : ¬ (ringChar 𝓀[v.adicCompletion F] ∣ ℓ) := by
    rw [← CharP.cast_eq_zero_iff 𝓀[v.adicCompletion F] (ringChar 𝓀[v.adicCompletion F]) ℓ]
    exact hne_res
  exact hℓ.out.coprime_iff_not_dvd.mpr fun hdvd ↦ by
    have hp_res : Nat.Prime (ringChar 𝓀[v.adicCompletion F]) :=
      CharP.prime_ringChar 𝓀[v.adicCompletion F]
    have heq : ℓ = ringChar 𝓀[v.adicCompletion F] :=
      (Nat.prime_dvd_prime_iff_eq hℓ.out hp_res).mp hdvd
    exact hnot_dvd (heq ▸ dvd_rfl)

/-- **Local unramified $H^1$ vanishing away from $S_\ell$ ($j \ne 0$)**
(`\label{thm:svt-tse-local-unramified}`): for $v \notin S_\ell$ and $j \ne 0$, every continuous
$1$-cocycle on $G_{F_v}$ in $(\mathbb{Q}_\ell / \mathbb{Z}_\ell)(j)$ vanishing on
`TauCeti.inertiaSubgroup (v.adicCompletion F)` is a coboundary. -/
theorem local_unramified_h1_eq_zero {ℓ : ℕ} [Fact ℓ.Prime]
    {F : Type u} [Field F] [NumberField F] {v : HeightOneSpectrum (𝓞 F)}
    (hv : v ∉ primesAboveSet F ℓ) {j : ℤ} (hj : j ≠ 0)
    (z : Z1 (Field.absoluteGaloisGroup (v.adicCompletion F))
      (DivisiblePadicTateTwist (continuousLocalCyclotomicCharacter ℓ (v.adicCompletion F)) j))
    (hinertia : ∀ τ ∈ TauCeti.inertiaSubgroup (v.adicCompletion F),
      (z : Field.absoluteGaloisGroup (v.adicCompletion F) →
        DivisiblePadicTateTwist (continuousLocalCyclotomicCharacter ℓ (v.adicCompletion F)) j) τ =
          0) :
    (z : H1 (Field.absoluteGaloisGroup (v.adicCompletion F))
      (DivisiblePadicTateTwist (continuousLocalCyclotomicCharacter ℓ (v.adicCompletion F)) j)) =
        0 := by
  let Kv := v.adicCompletion F
  let GK := Field.absoluteGaloisGroup Kv
  let DK := DivisiblePadicTateTwist (continuousLocalCyclotomicCharacter ℓ Kv) j
  have hcop : ℓ.Coprime (ringChar 𝓀[Kv]) := coprime_ringChar_adicCompletion hv
  obtain ⟨σ, hσ⟩ := TauCeti.exists_isArithFrobeniusLift Kv
  let u : ℤ_[ℓ]ˣ := continuousLocalCyclotomicCharacter ℓ Kv σ ^ j
  have hu_ne : u ≠ 1 := fun hu1 ↦ by
    have hfrob_val : (localCyclotomicCharacter ℓ Kv σ : ℤ_[ℓ]) = (Nat.card 𝓀[Kv] : ℤ_[ℓ]) :=
      hσ.coe_localCyclotomicCharacter ℓ hcop
    have hpow1 : continuousLocalCyclotomicCharacter ℓ Kv σ ^ (j.natAbs : ℤ) = 1 := by
      rcases Int.natAbs_eq j with hj_eq | hj_eq
      · exact hj_eq ▸ hu1
      · apply inv_eq_one.mp
        rw [← zpow_neg, ← hj_eq]
        exact hu1
    have hval1 : ((Nat.card 𝓀[Kv] : ℤ_[ℓ]) ^ j.natAbs) = 1 := by
      have hc := congrArg (fun x : ℤ_[ℓ]ˣ ↦ (x : ℤ_[ℓ])) hpow1
      rwa [zpow_natCast, Units.val_pow_eq_pow_val, continuousLocalCyclotomicCharacter_apply,
        hfrob_val, Units.val_one] at hc
    have hnat1 : Nat.card 𝓀[Kv] ^ j.natAbs = 1 := by exact_mod_cast hval1
    exact absurd hnat1 (one_lt_pow₀ Finite.one_lt_card (Int.natAbs_pos.mpr hj).ne').ne'
  let a : ℤ_[ℓ] := (u : ℤ_[ℓ]) - 1
  have haQ_ne : (a : ℚ_[ℓ]) ≠ 0 :=
    Subtype.coe_ne_coe.mpr (sub_ne_zero.mpr fun h ↦ hu_ne (Units.ext h))
  obtain ⟨q₀, hq₀⟩ := Submodule.Quotient.mk_surjective _ (z.1 σ).val
  let m : DK := ⟨Submodule.Quotient.mk (q₀ / (a : ℚ_[ℓ]))⟩
  have hm_sigma : d0 GK DK m σ = z.1 σ := by
    rw [d0_apply]
    apply DivisiblePadicTateTwist.ext
    change (u : ℤ_[ℓ]) • Submodule.Quotient.mk (q₀ / (a : ℚ_[ℓ])) -
      Submodule.Quotient.mk (q₀ / (a : ℚ_[ℓ])) = (z.1 σ).val
    rw [← hq₀, ← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_sub]
    refine congrArg Submodule.Quotient.mk ?_
    have hsub : ((u : ℤ_[ℓ]) : ℚ_[ℓ]) * (q₀ / (a : ℚ_[ℓ])) - q₀ / (a : ℚ_[ℓ]) =
        (((u : ℤ_[ℓ]) - 1 : ℤ_[ℓ]) : ℚ_[ℓ]) * (q₀ / (a : ℚ_[ℓ])) := by
      push_cast
      ring
    exact hsub.trans (mul_div_cancel₀ q₀ haQ_ne)
  have hm_inertia : ∀ τ ∈ TauCeti.inertiaSubgroup Kv, d0 GK DK m τ = 0 := fun τ hτ ↦ by
    rw [d0_apply]
    apply DivisiblePadicTateTwist.ext
    have hchar1 := TauCeti.localCyclotomicCharacter_eq_one_of_mem_inertiaSubgroup ℓ hcop hτ
    change ((continuousLocalCyclotomicCharacter ℓ Kv τ ^ j : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) • m.val - m.val = 0
    rw [continuousLocalCyclotomicCharacter_apply, hchar1, one_zpow, Units.val_one, one_smul,
      sub_self]
  let w : Z1 GK DK := z - ⟨d0 GK DK m, B1_le_Z1 GK DK (d0_mem_B1 m)⟩
  obtain ⟨hw_cont, hw_coc⟩ := mem_Z1_iff.mp w.2
  let ZSub : Subgroup GK :=
    { carrier := {g : GK | w.1 g = 0}
      one_mem' := map_one_of_mem_Z1 w.2
      mul_mem' := fun {g₁ g₂} hg₁ hg₂ ↦ by
        change w.1 (g₁ * g₂) = 0
        rw [hw_coc g₁ g₂, hg₁, hg₂, smul_zero, add_zero]
      inv_mem' := fun {g} hg ↦ by
        have h1 := hw_coc g⁻¹ g
        rw [inv_mul_cancel, map_one_of_mem_Z1 w.2, hg, smul_zero, zero_add] at h1
        exact h1.symm }
  have htop_le : (⊤ : Subgroup GK) ≤ ZSub := by
    rw [← hσ.topologicalClosure_zpowers_sup_inertiaSubgroup]
    exact Subgroup.topologicalClosure_minimal _
      (sup_le (Subgroup.zpowers_le.mpr (sub_eq_zero.mpr hm_sigma.symm))
        fun τ hτ ↦ sub_eq_zero.mpr ((hinertia τ hτ).trans (hm_inertia τ hτ).symm))
      ((isClosed_discrete ({(0 : DK)} : Set DK)).preimage hw_cont)
  rw [QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_addSubgroupOf, mem_B1_iff]
  exact ⟨m, fun g ↦ (d0_apply m g).symm ▸ (sub_eq_zero.mp (htop_le (Subgroup.mem_top g))).symm⟩

/-- Additive equivalence between `DivisiblePadicTateTwist χ r` and `DivisibleTateTwist χ r`
(`\label{thm:svt-tse-kummer-bockstein}`). -/
@[expose]
def divisibleTwistEquiv {ℓ : ℕ} [Fact ℓ.Prime] {G : Type*} [Group G] [TopologicalSpace G]
    (χ : G →ₜ* ℤ_[ℓ]ˣ) (r : ℤ) :
    DivisiblePadicTateTwist χ r ≃+ DivisibleTateTwist χ r :=
  let eqSub := Submodule.quotEquivOfEq (Submodule.span ℤ_[ℓ] {(1 : ℚ_[ℓ])})
    (1 : Submodule ℤ_[ℓ] ℚ_[ℓ]) (by
      ext q
      rw [Submodule.mem_span_singleton, Submodule.mem_one]
      exact ⟨fun ⟨z, hz⟩ ↦ ⟨z, by simpa [Algebra.smul_def] using hz⟩,
        fun ⟨z, hz⟩ ↦ ⟨z, by simpa [Algebra.smul_def] using hz⟩⟩)
  { toFun := fun x ↦ ⟨eqSub x.val⟩
    invFun := fun y ↦ ⟨eqSub.symm y.val⟩
    left_inv := fun x ↦ DivisiblePadicTateTwist.ext (eqSub.symm_apply_apply x.val)
    right_inv := fun y ↦ DivisibleTateTwist.ext (eqSub.apply_symm_apply y.val)
    map_add' := fun x y ↦ DivisibleTateTwist.ext (map_add eqSub x.val y.val) }

/-- Equivariance of `divisibleTwistEquiv` (`\label{thm:svt-tse-kummer-bockstein}`). -/
@[scoped simp]
theorem divisibleTwistEquiv_smul {ℓ : ℕ} [Fact ℓ.Prime] {G : Type*} [Group G]
    [TopologicalSpace G] (χ : G →ₜ* ℤ_[ℓ]ˣ) (r : ℤ) (g : G) (x : DivisiblePadicTateTwist χ r) :
    divisibleTwistEquiv χ r (g • x) = g • divisibleTwistEquiv χ r x := by
  obtain ⟨q, hq⟩ := Submodule.Quotient.mk_surjective _ x.val
  apply DivisibleTateTwist.ext
  rw [DivisibleTateTwist.smul_def, DivisibleTateTwist.val_padicSMul]
  change ((Submodule.span ℤ_[ℓ] {(1 : ℚ_[ℓ])}).quotEquivOfEq 1 _)
      (((χ g ^ r : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) • x.val) =
    ((charPow χ r g : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) •
      ((Submodule.span ℤ_[ℓ] {(1 : ℚ_[ℓ])}).quotEquivOfEq 1 _) x.val
  rw [← hq, charPow_apply, map_smul]

/-- Inverse equivariance of `(divisibleTwistEquiv χ r).symm`
(`\label{thm:svt-tse-kummer-bockstein}`). -/
@[scoped simp]
theorem divisibleTwistEquiv_symm {ℓ : ℕ} [Fact ℓ.Prime] {G : Type*} [Group G]
    [TopologicalSpace G] (χ : G →ₜ* ℤ_[ℓ]ˣ) (r : ℤ) (g : G) (y : DivisibleTateTwist χ r) :
    (divisibleTwistEquiv χ r).symm (g • y) =
      g • (divisibleTwistEquiv χ r).symm y := by
  apply (divisibleTwistEquiv χ r).injective
  rw [AddEquiv.apply_symm_apply, divisibleTwistEquiv_smul, AddEquiv.apply_symm_apply]

/-- Kummer–torsion short exact sequence on `DivisiblePadicTateTwist`
(`\label{thm:svt-tse-kummer-bockstein}`). -/
@[expose]
def divisibleTorsionExact {ℓ : ℕ} [Fact ℓ.Prime] {G : Type u} [Group G]
    [TopologicalSpace G] (χ : G →ₜ* ℤ_[ℓ]ˣ) (r : ℤ) (n : ℕ) :
    DiscreteShortExact G (ModPowTateTwist χ r n) (DivisiblePadicTateTwist χ r)
      (DivisiblePadicTateTwist χ r) :=
  let S := kummerTorsionShortExact χ r n
  let e := divisibleTwistEquiv χ r
  { incl := e.symm.toAddMonoidHom.comp S.incl
    proj := nsmulAddMonoidHom (ℓ ^ n)
    incl_equivariant := fun g x ↦ by
      simp only [AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom]
      rw [S.incl_equivariant, divisibleTwistEquiv_symm]
    proj_equivariant := fun g y ↦ by
      simp only [nsmulAddMonoidHom_apply]
      exact (map_nsmul (DistribSMul.toAddMonoidHom (DivisiblePadicTateTwist χ r) g)
        (ℓ ^ n) y).symm
    incl_injective := e.symm.injective.comp S.incl_injective
    proj_surjective := fun z ↦ by
      obtain ⟨y, hy⟩ := S.proj_surjective (e z)
      refine ⟨e.symm y, e.injective ?_⟩
      rwa [nsmulAddMonoidHom_apply, map_nsmul, e.apply_symm_apply]
    exact := fun y ↦ by
      rw [nsmulAddMonoidHom_apply]
      have hex := S.exact (e y)
      have hproj : S.proj (e y) = ℓ ^ n • e y := rfl
      rw [hproj, ← map_nsmul, e.map_eq_zero_iff] at hex
      exact hex.trans ⟨fun ⟨x, hx⟩ ↦ ⟨x, e.injective (by simpa using hx)⟩,
        fun ⟨x, hx⟩ ↦ ⟨x, by simpa using congrArg e hx⟩⟩ }

/-- Evaluation of `(divisibleTorsionExact χ r n).proj` as multiplication by `ℓ ^ n`
(`\label{thm:svt-tse-kummer-bockstein}`). -/
@[scoped simp]
theorem divisibleTorsionExact_proj {ℓ : ℕ} [Fact ℓ.Prime] {G : Type u} [Group G]
    [TopologicalSpace G] (χ : G →ₜ* ℤ_[ℓ]ˣ) (r : ℤ) (n : ℕ) (y : DivisiblePadicTateTwist χ r) :
    (divisibleTorsionExact χ r n).proj y = ℓ ^ n • y :=
  rfl

/-- **Sharpness at weight $j = 0$** (`\label{thm:svt-tse-local-unramified}`): for every prime
$\ell$, number field $F$, and finite place $v \notin S_\ell$, there exists a continuous unramified
$1$-cocycle on $G_{F_v}$ in $(\mathbb{Q}_\ell / \mathbb{Z}_\ell)(0)$ vanishing on
`TauCeti.inertiaSubgroup (v.adicCompletion F)` whose cohomology class in $H^1$ is nonzero. -/
theorem exists_local_unramified_h1_ne (ℓ : ℕ) [hℓ : Fact ℓ.Prime]
    {F : Type u} [Field F] [NumberField F] {v : HeightOneSpectrum (𝓞 F)}
    (hv : v ∉ primesAboveSet F ℓ) :
    ∃ z : Z1 (Field.absoluteGaloisGroup (v.adicCompletion F))
        (DivisiblePadicTateTwist (continuousLocalCyclotomicCharacter ℓ (v.adicCompletion F)) 0),
      (∀ τ ∈ TauCeti.inertiaSubgroup (v.adicCompletion F),
        (z : Field.absoluteGaloisGroup (v.adicCompletion F) →
          DivisiblePadicTateTwist
            (continuousLocalCyclotomicCharacter ℓ (v.adicCompletion F)) 0) τ = 0) ∧
      (z : H1 (Field.absoluteGaloisGroup (v.adicCompletion F))
        (DivisiblePadicTateTwist
          (continuousLocalCyclotomicCharacter ℓ (v.adicCompletion F)) 0)) ≠ 0 := by
  let Kv := v.adicCompletion F
  let GK := Field.absoluteGaloisGroup Kv
  let χ := continuousLocalCyclotomicCharacter ℓ Kv
  have hcop : ℓ.Coprime (ringChar 𝓀[Kv]) := coprime_ringChar_adicCompletion hv
  obtain ⟨σ, hσ⟩ := TauCeti.exists_isArithFrobeniusLift Kv
  have hfrob : (localCyclotomicCharacter ℓ Kv σ : ℤ_[ℓ]) = (Nat.card 𝓀[Kv] : ℤ_[ℓ]) :=
    hσ.coe_localCyclotomicCharacter ℓ hcop
  let decomp := TauCeti.padicIntUnitsEquivZModUnitsProd ℓ
  let logMap : GK → ℤ_[ℓ] := fun g ↦ Multiplicative.toAdd (decomp (χ g)).2
  have hlog_mul : ∀ g₁ g₂ : GK, logMap (g₁ * g₂) = logMap g₁ + logMap g₂ := fun g₁ g₂ ↦ by
    dsimp only [logMap]
    rw [map_mul, map_mul, Prod.snd_mul, toAdd_mul]
  have hlog_cont : Continuous logMap :=
    Continuous.comp continuous_id (continuous_snd.comp (decomp.continuous.comp χ.continuous))
  have hlog_σ_ne : logMap σ ≠ 0 := fun h0 ↦ by
    have _ : NeZero (ℓ ^ TauCeti.padicUnitsDepth ℓ) := ⟨pow_ne_zero _ hℓ.out.ne_zero⟩
    let m : ℕ := Fintype.card (ZMod (ℓ ^ TauCeti.padicUnitsDepth ℓ))ˣ
    have hsnd1 : (decomp (χ σ)).2 = 1 := Multiplicative.toAdd.injective h0
    have hprod_pow : decomp (χ σ ^ m) = 1 := by
      rw [map_pow]
      exact Prod.ext pow_card_eq_one ((Prod.pow_snd _ m).trans ((congrArg (· ^ m) hsnd1).trans
        (one_pow m)))
    have hχ_pow : χ σ ^ m = 1 := decomp.injective (hprod_pow.trans (map_one decomp).symm)
    have hval1 : ((Nat.card 𝓀[Kv] : ℤ_[ℓ]) ^ m) = 1 := by
      have hc := congrArg (fun x : ℤ_[ℓ]ˣ ↦ (x : ℤ_[ℓ])) hχ_pow
      rwa [Units.val_pow_eq_pow_val, continuousLocalCyclotomicCharacter_apply, hfrob,
        Units.val_one] at hc
    have hnat1 : Nat.card 𝓀[Kv] ^ m = 1 := by exact_mod_cast hval1
    exact absurd hnat1 (one_lt_pow₀ Finite.one_lt_card Fintype.card_pos.ne').ne'
  obtain ⟨n, hn_ne⟩ : ∃ n : ℕ, PadicInt.toZModPow n (logMap σ) ≠ 0 := by
    by_contra! hall
    exact hlog_σ_ne (PadicInt.ext_of_toZModPow.mp fun n ↦ by simpa using hall n)
  let S := divisibleTorsionExact χ 0 n
  let modFn : GK → ModPowTateTwist χ 0 n := fun g ↦ ⟨PadicInt.toZModPow n (logMap g)⟩
  have hmod_cont : Continuous modFn := by
    let mkC : ZMod (ℓ ^ n) → ModPowTateTwist χ 0 n := ModPowTateTwist.mk
    exact continuous_of_discreteTopology (f := mkC) |>.comp
      ((PadicInt.continuous_toZModPow n).comp hlog_cont)
  let fn : GK → DivisiblePadicTateTwist χ 0 := fun g ↦ S.incl (modFn g)
  have hfn_coc : groupCohomology.IsCocycle₁ fn := fun g₁ g₂ ↦ by
    have htriv : g₁ • fn g₂ = fn g₂ := DivisiblePadicTateTwist.ext <| by
      change ((χ g₁ ^ (0 : ℤ) : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) • (fn g₂).val = (fn g₂).val
      rw [zpow_zero, Units.val_one, one_smul]
    rw [htriv]
    have hadd : modFn (g₁ * g₂) = modFn g₂ + modFn g₁ := ModPowTateTwist.ext <| by
      change PadicInt.toZModPow n (logMap (g₁ * g₂)) =
        PadicInt.toZModPow n (logMap g₂) + PadicInt.toZModPow n (logMap g₁)
      rw [hlog_mul, map_add, add_comm]
    dsimp only [fn]
    rw [hadd, map_add]
  let z : Z1 GK (DivisiblePadicTateTwist χ 0) :=
    ⟨fn, mem_Z1_iff.mpr ⟨continuous_of_discreteTopology.comp hmod_cont, hfn_coc⟩⟩
  refine ⟨z, fun τ hτ ↦ ?_, fun hz0 ↦ ?_⟩
  · have hchar1 := TauCeti.localCyclotomicCharacter_eq_one_of_mem_inertiaSubgroup ℓ hcop hτ
    have hlog0 : logMap τ = 0 := by
      dsimp only [logMap]
      rw [continuousLocalCyclotomicCharacter_apply, hchar1, map_one, Prod.snd_one, toAdd_one]
    have hmod0 : modFn τ = 0 := ModPowTateTwist.ext (by simp [modFn, hlog0])
    exact (congrArg S.incl hmod0).trans (map_zero S.incl)
  · rw [QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_addSubgroupOf, mem_B1_iff] at hz0
    rcases hz0 with ⟨m, hm⟩
    have hm_σ : fn σ = σ • m - m := (hm σ).symm
    have htriv : σ • m - m = 0 := DivisiblePadicTateTwist.ext <| by
      change ((χ σ ^ (0 : ℤ) : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) • m.val - m.val = 0
      rw [zpow_zero, Units.val_one, one_smul, sub_self]
    have hmod0 : modFn σ = 0 :=
      S.incl_injective ((hm_σ.trans htriv).trans (map_zero S.incl).symm)
    exact hn_ne (congrArg ModPowTateTwist.val hmod0)

private theorem restrictNormalHom_eq_one_iff {F E : Type*} [Field F] [Field E] [Algebra F E]
    (M : IntermediateField F E) [Normal F M] (σ : Gal(E/F)) :
    AlgEquiv.restrictNormalHom M σ = 1 ↔ σ ∈ M.fixingSubgroup := by
  refine ⟨fun h ⟨x, hx⟩ ↦ ?_, fun h ↦ AlgEquiv.ext fun x ↦ Subtype.ext ?_⟩
  · have hc := AlgEquiv.restrictNormal_commutes σ M ⟨x, hx⟩
    rw [show σ.restrictNormal M = 1 from h] at hc
    exact hc.symm
  · exact (AlgEquiv.restrictNormal_commutes σ M x).trans (h x)

private theorem isQuotientMap_of_surjective_continuous {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [CompactSpace X] [T2Space Y] {f : X → Y}
    (hsurj : Surjective f) (hf : Continuous f) : Topology.IsQuotientMap f := by
  rw [Topology.isQuotientMap_iff, Topology.isCoinducing_iff]
  refine ⟨fun s ↦ ⟨fun hpre ↦ ?_, fun hs ↦ hs.preimage hf⟩, hsurj⟩
  rw [← isClosed_compl_iff] at hpre ⊢
  have himg : f '' (f ⁻¹' sᶜ) = sᶜ := Set.image_preimage_eq sᶜ hsurj
  rw [← himg]
  exact (hpre.isCompact.image hf).isClosed

private theorem exists_algLift_map {K L : Type*} [Field K] [Field L] (f : K →+* L) :
    ∃ g : AlgebraicClosure K →+* AlgebraicClosure L,
      g.comp (algebraMap K (AlgebraicClosure K)) = (algebraMap L (AlgebraicClosure L)).comp f ∧
      ∀ (σ : Field.absoluteGaloisGroup L) (x : AlgebraicClosure K),
        DFunLike.coe (F := Gal(AlgebraicClosure L/L)) σ (g x) =
          g (DFunLike.coe (F := Gal(AlgebraicClosure K/K))
            (Field.absoluteGaloisGroup.map f σ) x) := by
  let _ : Algebra K L := f.toAlgebra
  let g : AlgebraicClosure K →ₐ[K] AlgebraicClosure L := IsAlgClosed.lift
  let _ : Algebra (AlgebraicClosure K) (AlgebraicClosure L) := g.toAlgebra
  have _ : IsScalarTower K (AlgebraicClosure K) (AlgebraicClosure L) :=
    IsScalarTower.of_algebraMap_eq fun x ↦ (g.commutes x).symm
  exact ⟨g.toRingHom, RingHom.ext g.commutes, fun σ x ↦
    (((σ : Gal(AlgebraicClosure L/L)).restrictScalarsHom K).restrictNormal_commutes
      (AlgebraicClosure K) x).symm⟩

/-- **Local-global inertia criterion for finite Galois subextensions of `AlgebraicClosure F`**
(`\label{prop:svt-tse-inertia-criterion}`): `Algebra.IsUnramifiedIn (𝓞 E) v.asIdeal` holds iff
local inertia at $v$ maps into `E.fixingSubgroup`. -/
theorem isUnramifiedIn_iff_inertia_le {F : Type u} [Field F] [NumberField F]
    (E : IntermediateField F (AlgebraicClosure F)) [FiniteDimensional F E] [IsGalois F E]
    (v : HeightOneSpectrum (𝓞 F)) :
    Algebra.IsUnramifiedIn (𝓞 E) v.asIdeal ↔
      ∀ σ ∈ TauCeti.inertiaSubgroup (v.adicCompletion F),
        (Field.absoluteGaloisGroup.map (algebraMap F (v.adicCompletion F)) σ :
          Gal(AlgebraicClosure F/F)) ∈ E.fixingSubgroup := by
  classical
  let _ : NumberField E := NumberField.of_module_finite F E
  let Kv := v.adicCompletion F
  obtain ⟨gRing, hg_comm, hg_gal⟩ := exists_algLift_map (algebraMap F Kv)
  let algLift : AlgebraicClosure F →ₐ[F] AlgebraicClosure Kv :=
    { gRing with
      commutes' := fun c ↦ (RingHom.congr_fun hg_comm c).trans
        (IsScalarTower.algebraMap_apply F Kv (AlgebraicClosure Kv) c).symm }
  let φ : E →ₐ[F] AlgebraicClosure Kv := algLift.comp E.val
  obtain ⟨w, hw_lies, ψ, hψ_eq⟩ := TauCeti.exists_algHom_adicCompletion_eq E v φ
  let _ : w.asIdeal.LiesOver v.asIdeal := hw_lies
  let Ew := w.adicCompletion E
  let Lloc : IntermediateField Kv (AlgebraicClosure Kv) := ψ.fieldRange
  have _ : Module.Finite Kv Lloc := Module.Finite.equiv ψ.equivFieldRange.toLinearEquiv
  let Acl := AlgebraicClosure Kv
  let _ : NormedField Lloc := TauCeti.finiteIntermediateFieldNormedField Kv Acl Lloc
  let _ : ValuativeRel Lloc := TauCeti.finiteIntermediateFieldValuativeRel Kv Acl Lloc
  let _ : TopologicalSpace Lloc := TauCeti.finiteIntermediateFieldTopology Kv Acl Lloc
  have _ : IsNonarchimedeanLocalField Lloc :=
    TauCeti.finiteIntermediateField_isNonarchimedeanLocalField Kv Acl Lloc
  have _ : ValuativeExtension Kv Lloc :=
    TauCeti.finiteIntermediateField_valuativeExtension Kv Acl Lloc
  have _ : CharZero Kv :=
    ⟨fun a b h ↦ Nat.cast_injective (R := F) ((algebraMap F Kv).injective <| by
      rwa [map_natCast, map_natCast])⟩
  have _ : Algebra.IsSeparable Kv Lloc := inferInstance
  have hfix_iff : ∀ σ : Field.absoluteGaloisGroup Kv,
      (Field.absoluteGaloisGroup.map (algebraMap F Kv) σ : Gal(AlgebraicClosure F/F)) ∈
        E.fixingSubgroup ↔ σ ∈ Lloc.fixingSubgroup := fun σ ↦ by
    let σK : Gal(AlgebraicClosure Kv/Kv) := σ
    refine ⟨fun hσE y ↦ ?_, fun hσL x ↦ ?_⟩
    · obtain ⟨z, hz⟩ := y.2
      change σK y.1 = y.1
      rw [← hz]
      let ψ' : Ew →ₐ[Kv] AlgebraicClosure Kv := σK.toAlgHom.comp ψ
      let wSub : {w' : HeightOneSpectrum (𝓞 E) // w'.asIdeal.LiesOver v.asIdeal} := ⟨w, hw_lies⟩
      let evW : (Kv ⊗[F] E) →ₐ[Kv] Ew :=
        (Pi.evalAlgHom _ (fun w' : {w' : HeightOneSpectrum (𝓞 E) //
          w'.asIdeal.LiesOver v.asIdeal} ↦ w'.1.adicCompletion E) wSub).comp
          (v.adicCompletionSemilocalEquiv F (𝓞 E) E).toAlgHom
      obtain ⟨uTen, huTen⟩ := (v.adicCompletionSemilocalEquiv F (𝓞 E) E).surjective
        (Function.update (0 : ∀ w' : {w' : HeightOneSpectrum (𝓞 E) //
          w'.asIdeal.LiesOver v.asIdeal}, w'.1.adicCompletion E) wSub z)
      have hev_u : evW uTen = z := by
        change v.adicCompletionSemilocalEquiv F (𝓞 E) E uTen wSub = z
        rw [huTen, Function.update_self]
      have hcomp_eq : ψ.comp evW = ψ'.comp evW := by
        apply Algebra.TensorProduct.ext
        · ext
        · ext e
          change ψ (v.adicCompletionSemilocalEquiv F (𝓞 E) E (1 ⊗ₜ[F] e) wSub) =
            σK (ψ (v.adicCompletionSemilocalEquiv F (𝓞 E) E (1 ⊗ₜ[F] e) wSub))
          rw [v.adicCompletionSemilocalEquiv_tmul, map_one, one_mul, (hψ_eq e).symm]
          exact ((hg_gal σ e.1).trans (congrArg gRing (hσE e))).symm
      have hz_eq := AlgHom.congr_fun hcomp_eq uTen
      change ψ (evW uTen) = σK (ψ (evW uTen)) at hz_eq
      rw [hev_u] at hz_eq
      exact hz_eq.symm
    · have hψx : ψ (algebraMap E Ew x) = algLift x.1 := (hψ_eq x).symm
      have hfix_ψ : σK (ψ (algebraMap E Ew x)) = ψ (algebraMap E Ew x) :=
        hσL ⟨ψ (algebraMap E Ew x), ⟨algebraMap E Ew x, rfl⟩⟩
      rw [hψx] at hfix_ψ
      exact algLift.injective ((hg_gal σ x.1).symm.trans hfix_ψ)
  have hur_ew_iff : IsUnramified Kv Ew ↔ IsUnramified Kv Lloc := by
    let eqvL : Ew ≃ₐ[Kv] Lloc := ψ.equivFieldRange
    rw [TauCeti.isUnramified_iff_inertiaDegree_eq_finrank,
      TauCeti.isUnramified_iff_inertiaDegree_eq_finrank,
      TauCeti.inertiaDegree_eq_of_algEquiv Kv Ew Lloc eqvL, eqvL.toLinearEquiv.finrank_eq]
  have _ : Module.Finite (𝓞 F) (𝓞 E) := IsIntegralClosure.finite (𝓞 F) F E (𝓞 E)
  have hur_prime_iff : ∀ (Q : Ideal (𝓞 E)) [Q.IsPrime] [Q.LiesOver v.asIdeal],
      Algebra.IsUnramifiedAt (𝓞 F) Q ↔ Q.ramificationIdx (𝓞 F) = 1 := by
    intro Q hQp hQl
    have _ : v.asIdeal.IsMaximal := v.isMaximal
    have _ : Q.IsMaximal := Ideal.IsMaximal.of_liesOver_isMaximal Q v.asIdeal
    let _ : Field (𝓞 F ⧸ v.asIdeal) := Ideal.Quotient.field v.asIdeal
    let _ : Field (𝓞 E ⧸ Q) := Ideal.Quotient.field Q
    let _ : Algebra (𝓞 F ⧸ v.asIdeal) (𝓞 E ⧸ Q) :=
      Ideal.Quotient.algebraQuotientOfLEComap (le_of_eq hQl.over)
    have _ : IsScalarTower (𝓞 F) (𝓞 F ⧸ v.asIdeal) (𝓞 E ⧸ Q) :=
      IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
    have _ : Algebra.IsIntegral (𝓞 F) (𝓞 E ⧸ Q) := ⟨fun y ↦ by
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
      exact (Algebra.IsIntegral.isIntegral (R := 𝓞 F) x).map
        (IsScalarTower.toAlgHom (𝓞 F) (𝓞 E) (𝓞 E ⧸ Q))⟩
    have _ : Algebra.IsIntegral (𝓞 F ⧸ v.asIdeal) (𝓞 E ⧸ Q) := Algebra.IsIntegral.tower_top (𝓞 F)
    rw [Ideal.isUnramifiedAt_iff_ramificationIdx_eq_one_and_isSeparable_quotient v.asIdeal Q]
    exact and_iff_left inferInstance
  have hur_at_w : Algebra.IsUnramifiedAt (𝓞 F) w.asIdeal ↔ IsUnramified Kv Ew := by
    rw [hur_prime_iff w.asIdeal, TauCeti.isUnramified_iff_ramificationIndex_eq_one,
      ramificationIndex_adicCompletion v w]
  have hgoal_rhs : (∀ σ ∈ TauCeti.inertiaSubgroup Kv,
      (Field.absoluteGaloisGroup.map (algebraMap F Kv) σ : Gal(AlgebraicClosure F/F)) ∈
        E.fixingSubgroup) ↔ TauCeti.inertiaSubgroup Kv ≤ Lloc.fixingSubgroup :=
    forall_congr' fun σ ↦ imp_congr_right fun _ ↦ hfix_iff σ
  rw [hgoal_rhs, TauCeti.inertiaSubgroup_le_fixingSubgroup_iff Lloc, ← hur_ew_iff, ← hur_at_w]
  refine ⟨fun hIn ↦ hIn w.asIdeal w.isPrime hw_lies, fun hw_ur Q hQ_prime hQ_lies ↦ ?_⟩
  have _ : Q.IsPrime := hQ_prime
  have _ : Q.LiesOver v.asIdeal := hQ_lies
  let _ : MulSemiringAction Gal(E/F) (𝓞 E) := IsIntegralClosure.MulSemiringAction (𝓞 F) F E (𝓞 E)
  have _ : IsGaloisGroup Gal(E/F) (𝓞 F) (𝓞 E) :=
    IsGaloisGroup.of_isFractionRing Gal(E/F) (𝓞 F) (𝓞 E) F E
  rwa [hur_prime_iff Q, ← Ideal.ramificationIdx_eq_of_isGaloisGroup v.asIdeal w.asIdeal Q Gal(E/F),
    ← hur_prime_iff w.asIdeal]

private theorem restrictNormalHom_map_inertia_eq_one_of_eq_sSup
    {F : Type u} [Field F] [NumberField F] {S : Set (HeightOneSpectrum (𝓞 F))}
    {M : IntermediateField F (AlgebraicClosure F)} [Normal F M]
    (hM : M = ramifiedMaxField F S) {v : HeightOneSpectrum (𝓞 F)} (hv : v ∉ S)
    {σ : Field.absoluteGaloisGroup (v.adicCompletion F)}
    (hσ : σ ∈ TauCeti.inertiaSubgroup (v.adicCompletion F)) :
    AlgEquiv.restrictNormalHom M
      (Field.absoluteGaloisGroup.map (algebraMap F (v.adicCompletion F)) σ :
        Gal(AlgebraicClosure F/F)) = 1 := by
  let σF : Gal(AlgebraicClosure F/F) :=
    Field.absoluteGaloisGroup.map (algebraMap F (v.adicCompletion F)) σ
  refine (restrictNormalHom_eq_one_iff M σF).mpr ?_
  have heq : M = ⨆ E : ramifiedGenSet F S, E.1 := hM.trans (sSup_eq_iSup' _)
  rw [heq, IntermediateField.fixingSubgroup_iSup, Subgroup.mem_iInf]
  rintro ⟨E, hE⟩
  rcases hE with ⟨_, _, hEur⟩
  exact (isUnramifiedIn_iff_inertia_le E v).mp (hEur v hv) σ hσ

/-- **Finite Galois subextension criterion for `ramifiedMaxField F S`**
(`\label{prop:svt-tse-sramified-lattice}`): a finite Galois subextension $E \subseteq \overline{F}$
lies in `ramifiedMaxField F S` if and only if $E / F$ is unramified outside $S$. -/
theorem le_ramifiedField_iff_unram {F : Type u} [Field F]
    [NumberField F] {S : Set (HeightOneSpectrum (𝓞 F))}
    (E : IntermediateField F (AlgebraicClosure F)) [FiniteDimensional F E] [IsGalois F E] :
    E ≤ ramifiedMaxField F S ↔
      ∀ v : HeightOneSpectrum (𝓞 F), v ∉ S → Algebra.IsUnramifiedIn (𝓞 E) v.asIdeal := by
  refine ⟨fun hle v hv ↦ ?_, fun hur ↦
    le_sSup (mem_ramifiedGenSet_iff.mpr ⟨inferInstance, inferInstance, hur⟩)⟩
  rw [isUnramifiedIn_iff_inertia_le E v]
  intro σ hσ
  have h1 := restrictNormalHom_map_inertia_eq_one_of_eq_sSup (M := ramifiedMaxField F S)
    rfl hv hσ
  exact IntermediateField.fixingSubgroup_antitone hle
    ((restrictNormalHom_eq_one_iff (ramifiedMaxField F S) _).mp h1)

/-- Continuous restriction homomorphism `Gal(↥M₂/F) →ₜ* Gal(↥M₁/F)` between normal subextensions
`M₁ ≤ M₂` inside `AlgebraicClosure F` (`\label{prop:svt-tse-inertia-criterion}`). -/
@[expose]
def subextResHom {F : Type u} [Field F]
    {M₁ M₂ : IntermediateField F (AlgebraicClosure F)} [Normal F M₁]
    (hle : M₁ ≤ M₂) : Gal(↥M₂/F) →ₜ* Gal(↥M₁/F) :=
  let inc : M₁ →ₐ[F] M₂ := IntermediateField.inclusion hle
  let _ : Algebra M₁ M₂ := inc.toRingHom.toAlgebra
  have _ : IsScalarTower F M₁ M₂ := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  { toMonoidHom := AlgEquiv.restrictNormalHom M₁
    continuous_toFun := by
      refine continuous_of_continuousAt_one (AlgEquiv.restrictNormalHom M₁)
        (continuousAt_def.mpr fun N hN ↦ ?_)
      rw [map_one, krullTopology_mem_nhds_one_iff] at hN
      obtain ⟨K, _, hKN⟩ := hN
      rw [krullTopology_mem_nhds_one_iff]
      refine ⟨K.map inc, Module.Finite.equiv (K.equivMap inc).toLinearEquiv, fun g hg ↦ hKN ?_⟩
      intro ⟨y, hyK⟩
      apply inc.injective
      exact (AlgEquiv.restrictNormal_commutes g M₁ y).trans
        (hg ⟨inc y, (IntermediateField.mem_map _).mpr ⟨y, hyK, rfl⟩⟩) }

/-- Compatibility of `subextResHom hle` with `AlgEquiv.restrictNormalHom`
(`\label{prop:svt-tse-inertia-criterion}`). -/
@[scoped simp]
theorem subextResHom_restrictNormal {F : Type u} [Field F]
    {M₁ M₂ : IntermediateField F (AlgebraicClosure F)} [Normal F M₁] [Normal F M₂]
    (hle : M₁ ≤ M₂) (σ : Gal(AlgebraicClosure F/F)) :
    subextResHom hle (AlgEquiv.restrictNormalHom M₂ σ) = AlgEquiv.restrictNormalHom M₁ σ := by
  let inc : M₁ →ₐ[F] M₂ := IntermediateField.inclusion hle
  let _ : Algebra M₁ M₂ := inc.toRingHom.toAlgebra
  have _ : IsScalarTower F M₁ M₂ := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  ext ⟨x, hx⟩
  have h1 := congrArg Subtype.val
    (AlgEquiv.restrictNormal_commutes (AlgEquiv.restrictNormalHom M₂ σ) M₁ ⟨x, hx⟩)
  have h2 := AlgEquiv.restrictNormal_commutes σ M₂ ⟨x, hle hx⟩
  have h3 := AlgEquiv.restrictNormal_commutes σ M₁ ⟨x, hx⟩
  exact h1.trans (h2.trans h3.symm)

private theorem subextInflHom_smul {ℓ : ℕ} [Fact ℓ.Prime] {F : Type u} [Field F] [NumberField F]
    {M₁ M₂ : IntermediateField F (AlgebraicClosure F)} [Normal F M₁] [Normal F M₂]
    (hle : M₁ ≤ M₂) (χ₁ : Gal(↥M₁/F) →ₜ* ℤ_[ℓ]ˣ)
    (hχ₁ : ∀ σ : Field.absoluteGaloisGroup F,
      χ₁ (AlgEquiv.restrictNormalHom M₁ (σ : Gal(AlgebraicClosure F/F))) =
        localCyclotomicCharacter ℓ F σ)
    (χ₂ : Gal(↥M₂/F) →ₜ* ℤ_[ℓ]ˣ)
    (hχ₂ : ∀ σ : Field.absoluteGaloisGroup F,
      χ₂ (AlgEquiv.restrictNormalHom M₂ (σ : Gal(AlgebraicClosure F/F))) =
        localCyclotomicCharacter ℓ F σ)
    (j : ℤ) (g : Gal(↥M₂/F)) (x : DivisiblePadicTateTwist χ₁ j) :
    (⟨(subextResHom hle g • x).val⟩ : DivisiblePadicTateTwist χ₂ j) =
      g • (⟨x.val⟩ : DivisiblePadicTateTwist χ₂ j) := by
  obtain ⟨σ, rfl⟩ := AlgEquiv.restrictNormalHom_surjective (AlgebraicClosure F) g
  apply DivisiblePadicTateTwist.ext
  have hc : χ₁ (subextResHom hle (AlgEquiv.restrictNormalHom M₂ σ)) =
      χ₂ (AlgEquiv.restrictNormalHom M₂ σ) :=
    (congrArg χ₁ (subextResHom_restrictNormal hle σ)).trans ((hχ₁ σ).trans (hχ₂ σ).symm)
  change ((χ₁ (subextResHom hle _) ^ j : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) • x.val =
    ((χ₂ _ ^ j : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) • x.val
  rw [hc]

/-- Degree-$1$ divisible Tate-twist inflation homomorphism along `M₁ ≤ M₂`
(`\label{prop:svt-tse-inertia-criterion}`). -/
@[expose]
def subextInflHom {ℓ : ℕ} [Fact ℓ.Prime] {F : Type u} [Field F] [NumberField F]
    {M₁ M₂ : IntermediateField F (AlgebraicClosure F)} [Normal F M₁] [Normal F M₂]
    (hle : M₁ ≤ M₂) (χ₁ : Gal(↥M₁/F) →ₜ* ℤ_[ℓ]ˣ)
    (hχ₁ : ∀ σ : Field.absoluteGaloisGroup F,
      χ₁ (AlgEquiv.restrictNormalHom M₁ (σ : Gal(AlgebraicClosure F/F))) =
        localCyclotomicCharacter ℓ F σ)
    (χ₂ : Gal(↥M₂/F) →ₜ* ℤ_[ℓ]ˣ)
    (hχ₂ : ∀ σ : Field.absoluteGaloisGroup F,
      χ₂ (AlgEquiv.restrictNormalHom M₂ (σ : Gal(AlgebraicClosure F/F))) =
        localCyclotomicCharacter ℓ F σ)
    (j : ℤ) :
    H1 Gal(↥M₁/F) (DivisiblePadicTateTwist χ₁ j) →+
      H1 Gal(↥M₂/F) (DivisiblePadicTateTwist χ₂ j) :=
  explicitMap1 Gal(↥M₁/F) (DivisiblePadicTateTwist χ₁ j)
    Gal(↥M₂/F) (DivisiblePadicTateTwist χ₂ j) (subextResHom hle)
    { toFun := fun x ↦ ⟨x.val⟩, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
    continuous_of_discreteTopology (by exact subextInflHom_smul hle χ₁ hχ₁ χ₂ hχ₂ j)

/-- Injectivity of `subextInflHom` along `M₁ ≤ M₂` (`\label{prop:svt-tse-inertia-criterion}`). -/
theorem subextInflHom_injective {ℓ : ℕ} [Fact ℓ.Prime] {F : Type u} [Field F] [NumberField F]
    {M₁ M₂ : IntermediateField F (AlgebraicClosure F)} [Normal F M₁] [Normal F M₂]
    (hle : M₁ ≤ M₂) (χ₁ : Gal(↥M₁/F) →ₜ* ℤ_[ℓ]ˣ)
    (hχ₁ : ∀ σ : Field.absoluteGaloisGroup F,
      χ₁ (AlgEquiv.restrictNormalHom M₁ (σ : Gal(AlgebraicClosure F/F))) =
        localCyclotomicCharacter ℓ F σ)
    (χ₂ : Gal(↥M₂/F) →ₜ* ℤ_[ℓ]ˣ)
    (hχ₂ : ∀ σ : Field.absoluteGaloisGroup F,
      χ₂ (AlgEquiv.restrictNormalHom M₂ (σ : Gal(AlgebraicClosure F/F))) =
        localCyclotomicCharacter ℓ F σ)
    (j : ℤ) : Injective (subextInflHom hle χ₁ hχ₁ χ₂ hχ₂ j) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  induction x using QuotientAddGroup.induction_on with
  | H c =>
    dsimp only [subextInflHom] at hx
    rw [explicitMap1_mk, H1pi_eq_zero_iff, mem_B1_iff] at hx
    obtain ⟨m, hm⟩ := hx
    rw [H1pi_eq_zero_iff, mem_B1_iff]
    refine ⟨⟨m.val⟩, fun g₁ ↦ ?_⟩
    obtain ⟨σ, rfl⟩ := AlgEquiv.restrictNormalHom_surjective (AlgebraicClosure F) g₁
    have h2 := hm (AlgEquiv.restrictNormalHom M₂ σ)
    rw [cocyclesMap1_apply, subextResHom_restrictNormal hle σ] at h2
    have h2_val := congrArg DivisiblePadicTateTwist.val h2
    change ((χ₂ (AlgEquiv.restrictNormalHom M₂ σ) ^ j : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) • m.val - m.val =
      (c.1 (AlgEquiv.restrictNormalHom M₁ σ)).val at h2_val
    apply DivisiblePadicTateTwist.ext
    change ((χ₁ (AlgEquiv.restrictNormalHom M₁ σ) ^ j : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) • m.val - m.val =
      (c.1 (AlgEquiv.restrictNormalHom M₁ σ)).val
    rwa [(hχ₁ σ).trans (hχ₂ σ).symm]

end LocalUnramifiedAndInertia

/-! ### 3. Unconditional $S$-Enlargement Isomorphism of $\Sha^1$ ($j \ne 0$) -/

section ShafarevichEnlargement

/-- Local degree-$1$ restriction map from a normal subextension `M` with compatible cyclotomic
character `χ` to `Field.absoluteGaloisGroup (v.adicCompletion F)`
(`\label{def:svt-tse-sramified-carriers}`). -/
@[expose]
def ramifiedLocalRes {ℓ : ℕ} [Fact ℓ.Prime] {F : Type u} [Field F] [NumberField F]
    {M : IntermediateField F (AlgebraicClosure F)} [Normal F M] (χ : Gal(↥M/F) →ₜ* ℤ_[ℓ]ˣ)
    (hχ : ∀ σ : Field.absoluteGaloisGroup F,
      χ (AlgEquiv.restrictNormalHom M (σ : Gal(AlgebraicClosure F/F))) =
        localCyclotomicCharacter ℓ F σ)
    (j : ℤ) (v : HeightOneSpectrum (𝓞 F)) :
    H1 Gal(↥M/F) (DivisiblePadicTateTwist χ j) →+
      H1 (Field.absoluteGaloisGroup (v.adicCompletion F))
        (DivisiblePadicTateTwist (continuousLocalCyclotomicCharacter ℓ (v.adicCompletion F)) j) :=
  let mkM : Field.absoluteGaloisGroup F →ₜ* Gal(↥M/F) :=
    ⟨(AlgEquiv.restrictNormalHom M).comp
      (show Field.absoluteGaloisGroup F →* Gal(AlgebraicClosure F/F) from MonoidHom.id _),
      InfiniteGalois.restrictNormalHom_continuous M⟩
  explicitMap1 Gal(↥M/F) (DivisiblePadicTateTwist χ j)
    (Field.absoluteGaloisGroup (v.adicCompletion F))
    (DivisiblePadicTateTwist (continuousLocalCyclotomicCharacter ℓ (v.adicCompletion F)) j)
    (mkM.comp (Field.absoluteGaloisGroup.map (algebraMap F (v.adicCompletion F))))
    { toFun := fun x ↦ ⟨x.val⟩, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
    continuous_of_discreteTopology
    (fun h x ↦ DivisiblePadicTateTwist.ext <| by
      change ((χ (AlgEquiv.restrictNormalHom M
        (Field.absoluteGaloisGroup.map (algebraMap F (v.adicCompletion F)) h :
          Gal(AlgebraicClosure F/F))) ^ j : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) • x.val =
        ((continuousLocalCyclotomicCharacter ℓ (v.adicCompletion F) h ^ j : ℤ_[ℓ]ˣ) :
          ℤ_[ℓ]) • x.val
      rw [hχ, localCyclotomicCharacter_map, continuousLocalCyclotomicCharacter_apply])

/-- Exposed locally trivial Shafarevich–Tate subgroup
$\Sha^1(\mathcal{O}_{F, S}, \mathbb{Q}_\ell / \mathbb{Z}_\ell(j))$
(`\label{def:svt-tse-sramified-carriers}`). -/
@[expose]
def ramifiedShaGroup (ℓ : ℕ) [Fact ℓ.Prime]
    (F : Type u) [Field F] [NumberField F] (S : Set (HeightOneSpectrum (𝓞 F)))
    (hSℓ : primesAboveSet F ℓ ⊆ S) (j : ℤ) :
    AddSubgroup (H1 Gal(↥(ramifiedMaxField F S)/F)
      (DivisiblePadicTateTwist (ramifiedCycChar ℓ F S hSℓ) j)) :=
  ⨅ v : S, (ramifiedLocalRes (ramifiedCycChar ℓ F S hSℓ)
    (ramifiedCycChar_mk ℓ F S hSℓ) j v.1).ker

/-- Membership characterization for `ramifiedShaGroup`
(`\label{def:svt-tse-sramified-carriers}`). -/
theorem mem_ramifiedShaGroup_iff (ℓ : ℕ) [Fact ℓ.Prime]
    {F : Type u} [Field F] [NumberField F] {S : Set (HeightOneSpectrum (𝓞 F))}
    (hSℓ : primesAboveSet F ℓ ⊆ S) {j : ℤ}
    {x : H1 Gal(↥(ramifiedMaxField F S)/F)
      (DivisiblePadicTateTwist (ramifiedCycChar ℓ F S hSℓ) j)} :
    x ∈ ramifiedShaGroup ℓ F S hSℓ j ↔
      ∀ v : S, ramifiedLocalRes (ramifiedCycChar ℓ F S hSℓ)
        (ramifiedCycChar_mk ℓ F S hSℓ) j v.1 x = 0 :=
  AddSubgroup.mem_iInf

/-- Compatibility of `ramifiedLocalRes` with `subextInflHom` along `M₁ ≤ M₂`
(`\label{thm:svt-tse-enlargement}`). -/
@[scoped simp]
theorem ramifiedLocalRes_subextInflHom {ℓ : ℕ} [Fact ℓ.Prime] {F : Type u} [Field F]
    [NumberField F] {M₁ M₂ : IntermediateField F (AlgebraicClosure F)} [Normal F M₁] [Normal F M₂]
    (hle : M₁ ≤ M₂) (χ₁ : Gal(↥M₁/F) →ₜ* ℤ_[ℓ]ˣ)
    (hχ₁ : ∀ σ : Field.absoluteGaloisGroup F,
      χ₁ (AlgEquiv.restrictNormalHom M₁ (σ : Gal(AlgebraicClosure F/F))) =
        localCyclotomicCharacter ℓ F σ)
    (χ₂ : Gal(↥M₂/F) →ₜ* ℤ_[ℓ]ˣ)
    (hχ₂ : ∀ σ : Field.absoluteGaloisGroup F,
      χ₂ (AlgEquiv.restrictNormalHom M₂ (σ : Gal(AlgebraicClosure F/F))) =
        localCyclotomicCharacter ℓ F σ)
    (j : ℤ) (v : HeightOneSpectrum (𝓞 F))
    (x : H1 Gal(↥M₁/F) (DivisiblePadicTateTwist χ₁ j)) :
    ramifiedLocalRes χ₂ hχ₂ j v (subextInflHom hle χ₁ hχ₁ χ₂ hχ₂ j x) =
      ramifiedLocalRes χ₁ hχ₁ j v x := by
  induction x using QuotientAddGroup.induction_on with
  | H z =>
    dsimp only [ramifiedLocalRes, subextInflHom]
    rw [explicitMap1_mk, explicitMap1_mk, explicitMap1_mk]
    refine congrArg (QuotientAddGroup.mk' _) (Subtype.ext <| funext fun σ ↦ ?_)
    rw [cocyclesMap1_apply, cocyclesMap1_apply, cocyclesMap1_apply]
    exact DivisiblePadicTateTwist.ext (congrArg (fun g ↦ (z.1 g).val)
      (subextResHom_restrictNormal hle
        (Field.absoluteGaloisGroup.map (algebraMap F (v.adicCompletion F)) σ)))

private theorem exists_pow_nsmul_eq_zero_Z1_divisiblePadic {ℓ : ℕ} [Fact ℓ.Prime]
    {G : Type u} [Group G] [TopologicalSpace G] [CompactSpace G]
    (χ : G →ₜ* ℤ_[ℓ]ˣ) (j : ℤ) (c : Z1 G (DivisiblePadicTateTwist χ j)) :
    ∃ n : ℕ, ∀ g : G, ℓ ^ n • c.1 g = 0 := by
  classical
  have hfin_rng : (Set.range c.1).Finite :=
    (isCompact_range (mem_Z1_iff.mp c.2).1).finite_of_discrete
  choose nFn hnFn using fun y : Set.range c.1 ↦
    let ⟨k, x, hx⟩ := exists_torsionIncl_eq χ j (divisibleTwistEquiv χ j y.1)
    (⟨k, (divisibleTwistEquiv χ j).injective <| by
      rw [map_nsmul, map_zero, ← hx, ← map_nsmul, ModPowTateTwist.pow_nsmul_eq_zero,
        map_zero]⟩ : ∃ k : ℕ, ℓ ^ k • y.1 = 0)
  let _ : Fintype (Set.range c.1) := hfin_rng.fintype
  refine ⟨Finset.univ.sup nFn, fun g ↦ ?_⟩
  let yg : Set.range c.1 := ⟨c.1 g, ⟨g, rfl⟩⟩
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (Finset.le_sup (Finset.mem_univ yg))
  have hy0 : ℓ ^ nFn yg • c.1 g = 0 := hnFn yg
  rw [hd, pow_add, mul_nsmul, hy0, smul_zero]

private theorem local_inertia_cocycle_eq_zero {ℓ : ℕ} [Fact ℓ.Prime]
    {F : Type u} [Field F] [NumberField F]
    {M₂ : IntermediateField F (AlgebraicClosure F)} [Normal F M₂]
    (χ₂ : Gal(↥M₂/F) →ₜ* ℤ_[ℓ]ˣ)
    (hχ₂ : ∀ σ : Field.absoluteGaloisGroup F,
      χ₂ (AlgEquiv.restrictNormalHom M₂ (σ : Gal(AlgebraicClosure F/F))) =
        localCyclotomicCharacter ℓ F σ)
    (j : ℤ) {v : HeightOneSpectrum (𝓞 F)} (hvℓ : v ∉ primesAboveSet F ℓ)
    (z' : Z1 Gal(↥M₂/F) (DivisiblePadicTateTwist χ₂ j))
    (hy_v : ramifiedLocalRes χ₂ hχ₂ j v (z' : H1 _ _) = 0)
    {σv : Field.absoluteGaloisGroup (v.adicCompletion F)}
    (hσv : σv ∈ TauCeti.inertiaSubgroup (v.adicCompletion F)) :
    z'.1 (AlgEquiv.restrictNormalHom M₂
      (Field.absoluteGaloisGroup.map (algebraMap F (v.adicCompletion F)) σv :
        Gal(AlgebraicClosure F/F))) = 0 := by
  dsimp only [ramifiedLocalRes] at hy_v
  rw [explicitMap1_mk, QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_addSubgroupOf,
    mem_B1_iff] at hy_v
  obtain ⟨mv, hmv⟩ := hy_v
  have hchar1 := TauCeti.localCyclotomicCharacter_eq_one_of_mem_inertiaSubgroup ℓ
    (coprime_ringChar_adicCompletion hvℓ) hσv
  have hd0_zero : d0 (Field.absoluteGaloisGroup (v.adicCompletion F)) _ mv σv = 0 := by
    rw [d0_apply]
    apply DivisiblePadicTateTwist.ext
    change ((continuousLocalCyclotomicCharacter ℓ (v.adicCompletion F) σv ^ j :
      ℤ_[ℓ]ˣ) : ℤ_[ℓ]) • mv.val - mv.val = 0
    rw [continuousLocalCyclotomicCharacter_apply, hchar1, one_zpow, Units.val_one, one_smul,
      sub_self]
  have h := hmv σv
  rw [← d0_apply mv σv, hd0_zero, cocyclesMap1_apply] at h
  exact DivisiblePadicTateTwist.ext (congrArg DivisiblePadicTateTwist.val h).symm

private theorem cocycle_eq_zero_of_res_eq_one {ℓ : ℕ} [Fact ℓ.Prime]
    {F : Type u} [Field F] [NumberField F]
    {M₁ M₂ : IntermediateField F (AlgebraicClosure F)} [Normal F M₁] [Normal F M₂]
    (hle : M₁ ≤ M₂) (χ₂ : Gal(↥M₂/F) →ₜ* ℤ_[ℓ]ˣ)
    (hχ₂ : ∀ σ : Field.absoluteGaloisGroup F,
      χ₂ (AlgEquiv.restrictNormalHom M₂ (σ : Gal(AlgebraicClosure F/F))) =
        localCyclotomicCharacter ℓ F σ)
    {S₁ S₂ : Set (HeightOneSpectrum (𝓞 F))} (hS₁ℓ : primesAboveSet F ℓ ⊆ S₁)
    (hM₁ : M₁ = ramifiedMaxField F S₁) (hM₂ : M₂ = ramifiedMaxField F S₂)
    {j : ℤ} (z' : Z1 Gal(↥M₂/F) (DivisiblePadicTateTwist χ₂ j))
    (hloc0 : ∀ v : S₂, ramifiedLocalRes χ₂ hχ₂ j v.1 (z' : H1 _ _) = 0)
    {g : Gal(↥M₂/F)} (hg_res1 : subextResHom hle g = 1) : z'.1 g = 0 := by
  classical
  have _ : IsGalois F (AlgebraicClosure F) := isGalois_algClosure F
  have _ : IsGalois F M₂ :=
    { to_isSeparable := Algebra.IsSeparable.of_integral F M₂, to_normal := inferInstance }
  have _ : CompactSpace Gal(↥M₂/F) := inferInstanceAs (CompactSpace Gal(_/F))
  obtain ⟨hz'_cont, hz'_coc⟩ := mem_Z1_iff.mp z'.2
  obtain ⟨n, hann⟩ := exists_pow_nsmul_eq_zero_Z1_divisiblePadic χ₂ j z'
  let modHom : Gal(↥M₂/F) →ₜ* (ZMod (ℓ ^ n))ˣ :=
    (PadicInt.unitsToZModPow (p := ℓ) n).comp (charPow χ₂ j)
  have htriv_im : ∀ {h : Gal(↥M₂/F)}, h ∈ modHom.toMonoidHom.ker → ∀ u : Gal(↥M₂/F),
      h • z'.1 u = z'.1 u := fun {h} hh u ↦ by
    obtain ⟨x_mod, hx_mod⟩ :=
      ((divisibleTorsionExact χ₂ j n).exact (z'.1 u)).mp (hann u)
    rw [← hx_mod, ← (divisibleTorsionExact χ₂ j n).incl_equivariant h x_mod]
    congr 1
    apply ModPowTateTwist.ext
    rw [ModPowTateTwist.smul_def, ModPowTateTwist.val_padicSMul]
    have hh1 : ((modHom h : (ZMod (ℓ ^ n))ˣ) : ZMod (ℓ ^ n)) = 1 :=
      congrArg Units.val (MonoidHom.mem_ker.mp hh)
    rw [← PadicInt.coe_unitsToZModPow_apply]
    exact (congrArg (· * x_mod.val) hh1).trans (one_mul x_mod.val)
  let H : Subgroup Gal(↥M₂/F) :=
    { carrier := {h | h ∈ modHom.toMonoidHom.ker ∧ z'.1 h = 0}
      one_mem' := ⟨modHom.toMonoidHom.ker.one_mem, map_one_of_mem_Z1 z'.2⟩
      mul_mem' := fun {a b} ⟨ha1, ha0⟩ ⟨hb1, hb0⟩ ↦
        ⟨modHom.toMonoidHom.ker.mul_mem ha1 hb1,
          by rw [hz'_coc a b, hb0, ha0, smul_zero, add_zero]⟩
      inv_mem' := fun {a} ⟨ha1, ha0⟩ ↦ ⟨modHom.toMonoidHom.ker.inv_mem ha1, by
        have hm := hz'_coc a⁻¹ a
        rw [inv_mul_cancel, map_one_of_mem_Z1 z'.2, ha0, smul_zero, zero_add] at hm
        exact hm.symm⟩ }
  have hH_open : IsOpen (H : Set Gal(↥M₂/F)) :=
    ((isOpen_discrete ({1} : Set (ZMod (ℓ ^ n))ˣ)).preimage modHom.continuous).inter
      ((isOpen_discrete ({0} : Set (DivisiblePadicTateTwist χ₂ j))).preimage hz'_cont)
  have hH_norm : H.Normal := ⟨fun h ⟨hh1, hh0⟩ u ↦ by
    refine ⟨(MonoidHom.normal_ker modHom.toMonoidHom).conj_mem h hh1 u, ?_⟩
    have h1 : z'.1 (u * u⁻¹) = 0 := by
      rw [mul_inv_cancel]
      exact map_one_of_mem_Z1 z'.2
    rw [hz'_coc u u⁻¹] at h1
    rw [mul_assoc, hz'_coc u (h * u⁻¹), hz'_coc h u⁻¹, htriv_im hh1 u⁻¹, hh0, add_zero, h1]⟩
  let q₂ : Gal(AlgebraicClosure F/F) →* Gal(↥M₂/F) := AlgEquiv.restrictNormalHom M₂
  let HF : Subgroup Gal(AlgebraicClosure F/F) := H.comap q₂
  have hHF_open : IsOpen (HF : Set Gal(AlgebraicClosure F/F)) :=
    hH_open.preimage (InfiniteGalois.restrictNormalHom_continuous M₂)
  have hHF_norm : HF.Normal := ⟨fun _ hσ _ ↦ by
    rw [Subgroup.mem_comap, map_mul, map_mul, map_inv]
    exact hH_norm.conj_mem _ hσ _⟩
  let L : IntermediateField F (AlgebraicClosure F) := IntermediateField.fixedField HF
  have hfix_L : L.fixingSubgroup = HF :=
    InfiniteGalois.fixingSubgroup_fixedField ⟨HF, HF.isClosed_of_isOpen hHF_open⟩
  have _ : FiniteDimensional F L := (InfiniteGalois.isOpen_iff_finite L).mp (hfix_L ▸ hHF_open)
  have _ : IsGalois F L := (InfiniteGalois.normal_iff_isGalois L).mp (hfix_L.symm ▸ hHF_norm)
  have hur_L : ∀ v : HeightOneSpectrum (𝓞 F), v ∉ S₁ → Algebra.IsUnramifiedIn (𝓞 L) v.asIdeal :=
    fun v hv₁ ↦ (isUnramifiedIn_iff_inertia_le L v).mpr fun σv hσv ↦ by
      rw [hfix_L]
      let σF : Gal(AlgebraicClosure F/F) :=
        Field.absoluteGaloisGroup.map (algebraMap F (v.adicCompletion F)) σv
      change q₂ σF ∈ H
      by_cases hv₂ : v ∈ S₂
      · have hvℓ : v ∉ primesAboveSet F ℓ := fun hm ↦ hv₁ (hS₁ℓ hm)
        have hchar1 : χ₂ (q₂ σF) = 1 :=
          (hχ₂ _).trans ((localCyclotomicCharacter_map ℓ _ σv).trans
            (TauCeti.localCyclotomicCharacter_eq_one_of_mem_inertiaSubgroup ℓ
              (coprime_ringChar_adicCompletion hvℓ) hσv))
        refine ⟨?_, local_inertia_cocycle_eq_zero χ₂ hχ₂ j hvℓ z' (hloc0 ⟨v, hv₂⟩) hσv⟩
        change PadicInt.unitsToZModPow n (charPow χ₂ j (q₂ σF)) = 1
        rw [charPow_apply, hchar1, one_zpow, map_one]
      · rw [show q₂ σF = 1 from restrictNormalHom_map_inertia_eq_one_of_eq_sSup hM₂ hv₂ hσv]
        exact H.one_mem
  have hL_le_M₁ : L ≤ M₁ :=
    hM₁.symm ▸ le_sSup (mem_ramifiedGenSet_iff.mpr ⟨inferInstance, inferInstance, hur_L⟩)
  obtain ⟨σ, rfl⟩ := AlgEquiv.restrictNormalHom_surjective (AlgebraicClosure F) g
  have hσ_fix : σ ∈ M₁.fixingSubgroup :=
    (restrictNormalHom_eq_one_iff M₁ σ).mp ((subextResHom_restrictNormal hle σ).symm.trans hg_res1)
  have hσ_HF : σ ∈ HF := hfix_L ▸ IntermediateField.fixingSubgroup_antitone hL_le_M₁ hσ_fix
  exact hσ_HF.2

private theorem sha_enlarge_mem_and_bijective {ℓ : ℕ} [Fact ℓ.Prime]
    {F : Type u} [Field F] [NumberField F]
    {M₁ M₂ : IntermediateField F (AlgebraicClosure F)} [Normal F M₁] [Normal F M₂]
    (hle : M₁ ≤ M₂) (χ₁ : Gal(↥M₁/F) →ₜ* ℤ_[ℓ]ˣ)
    (hχ₁ : ∀ σ : Field.absoluteGaloisGroup F,
      χ₁ (AlgEquiv.restrictNormalHom M₁ (σ : Gal(AlgebraicClosure F/F))) =
        localCyclotomicCharacter ℓ F σ)
    (χ₂ : Gal(↥M₂/F) →ₜ* ℤ_[ℓ]ˣ)
    (hχ₂ : ∀ σ : Field.absoluteGaloisGroup F,
      χ₂ (AlgEquiv.restrictNormalHom M₂ (σ : Gal(AlgebraicClosure F/F))) =
        localCyclotomicCharacter ℓ F σ)
    {S₁ S₂ : Set (HeightOneSpectrum (𝓞 F))} (hS₁ℓ : primesAboveSet F ℓ ⊆ S₁) (hS : S₁ ⊆ S₂)
    (hM₁ : M₁ = ramifiedMaxField F S₁) (hM₂ : M₂ = ramifiedMaxField F S₂)
    {j : ℤ} (hj : j ≠ 0) (Sha₁ : AddSubgroup (H1 Gal(↥M₁/F) (DivisiblePadicTateTwist χ₁ j)))
    (hSha₁ : ∀ x, x ∈ Sha₁ ↔ ∀ v : S₁, ramifiedLocalRes χ₁ hχ₁ j v.1 x = 0)
    (Sha₂ : AddSubgroup (H1 Gal(↥M₂/F) (DivisiblePadicTateTwist χ₂ j)))
    (hSha₂ : ∀ y, y ∈ Sha₂ ↔ ∀ v : S₂, ramifiedLocalRes χ₂ hχ₂ j v.1 y = 0) :
    (∀ x ∈ Sha₁, subextInflHom hle χ₁ hχ₁ χ₂ hχ₂ j x ∈ Sha₂) ∧
      Injective (subextInflHom hle χ₁ hχ₁ χ₂ hχ₂ j) ∧
      ∀ y ∈ Sha₂, ∃ x ∈ Sha₁, subextInflHom hle χ₁ hχ₁ χ₂ hχ₂ j x = y := by
  classical
  let res : Gal(↥M₂/F) →ₜ* Gal(↥M₁/F) := subextResHom hle
  have hres_mk : ∀ σ : Gal(AlgebraicClosure F/F),
      res (AlgEquiv.restrictNormalHom M₂ σ) = AlgEquiv.restrictNormalHom M₁ σ :=
    subextResHom_restrictNormal hle
  have hres_surj : Surjective res := fun g₁ ↦ by
    obtain ⟨σ, rfl⟩ := AlgEquiv.restrictNormalHom_surjective (AlgebraicClosure F) g₁
    exact ⟨AlgEquiv.restrictNormalHom M₂ σ, hres_mk σ⟩
  have hχ_res : ∀ g : Gal(↥M₂/F), χ₁ (res g) = χ₂ g := fun g ↦ by
    obtain ⟨σ, rfl⟩ := AlgEquiv.restrictNormalHom_surjective (AlgebraicClosure F) g
    exact (congrArg χ₁ (hres_mk σ)).trans ((hχ₁ σ).trans (hχ₂ σ).symm)
  let infl := subextInflHom hle χ₁ hχ₁ χ₂ hχ₂ j
  have hinfl_mem : ∀ x ∈ Sha₁, infl x ∈ Sha₂ := fun x hx ↦ by
    rw [hSha₁] at hx
    rw [hSha₂]
    intro ⟨v, hv₂⟩
    by_cases hv₁ : v ∈ S₁
    · rw [ramifiedLocalRes_subextInflHom]
      exact hx ⟨v, hv₁⟩
    · induction x using QuotientAddGroup.induction_on with
      | H z =>
        dsimp only [ramifiedLocalRes, infl, subextInflHom]
        rw [explicitMap1_mk, explicitMap1_mk]
        refine local_unramified_h1_eq_zero (fun hm ↦ hv₁ (hS₁ℓ hm)) hj _ fun τ hτ ↦ ?_
        rw [cocyclesMap1_apply, cocyclesMap1_apply]
        have h1 : res (AlgEquiv.restrictNormalHom M₂
            (Field.absoluteGaloisGroup.map (algebraMap F (v.adicCompletion F)) τ :
              Gal(AlgebraicClosure F/F))) = 1 :=
          (hres_mk (Field.absoluteGaloisGroup.map (algebraMap F (v.adicCompletion F)) τ)).trans
            (restrictNormalHom_map_inertia_eq_one_of_eq_sSup hM₁ hv₁ hτ)
        exact DivisiblePadicTateTwist.ext
          ((congrArg (fun g ↦ (z.1 g).val) h1).trans (congrArg _ (map_one_of_mem_Z1 z.2)))
  refine ⟨hinfl_mem, subextInflHom_injective hle χ₁ hχ₁ χ₂ hχ₂ j, fun y hy ↦ ?_⟩
  induction y using QuotientAddGroup.induction_on with
  | H z' =>
    have _ : IsGalois F M₂ :=
      { to_isSeparable := Algebra.IsSeparable.of_integral F M₂, to_normal := inferInstance }
    obtain ⟨hz'_cont, hz'_coc⟩ := mem_Z1_iff.mp z'.2
    have hconst_fib : ∀ g₁ g₂ : Gal(↥M₂/F), res g₁ = res g₂ → z'.1 g₁ = z'.1 g₂ :=
      fun g₁ g₂ hres ↦ by
        have hz0 := cocycle_eq_zero_of_res_eq_one hle χ₂ hχ₂ hS₁ℓ hM₁ hM₂ z' ((hSha₂ _).mp hy)
          (g := g₁⁻¹ * g₂) (by rw [map_mul, map_inv, hres, inv_mul_cancel])
        exact (calc z'.1 g₂ = z'.1 (g₁ * (g₁⁻¹ * g₂)) := by rw [mul_inv_cancel_left]
          _ = g₁ • z'.1 (g₁⁻¹ * g₂) + z'.1 g₁ := hz'_coc g₁ (g₁⁻¹ * g₂)
          _ = z'.1 g₁ := by rw [hz0, smul_zero, zero_add]).symm
    choose secFn hsecFn using (show Surjective res from hres_surj)
    let z₁Fn : Gal(↥M₁/F) → DivisiblePadicTateTwist χ₁ j := fun g₁ ↦ ⟨(z'.1 (secFn g₁)).val⟩
    have hz₁_comp : ∀ g₂ : Gal(↥M₂/F), (z₁Fn (res g₂)).val = (z'.1 g₂).val := fun g₂ ↦
      congrArg DivisiblePadicTateTwist.val (hconst_fib (secFn (res g₂)) g₂ (hsecFn (res g₂)))
    have _ : CompactSpace Gal(↥M₂/F) := inferInstanceAs (CompactSpace Gal(_/F))
    have _ : T2Space Gal(↥M₁/F) := krullTopology_t2
    have hquot_res := isQuotientMap_of_surjective_continuous hres_surj res.continuous
    have hz₁_cont : Continuous z₁Fn := by
      rw [hquot_res.continuous_iff]
      have heq : z₁Fn ∘ res = (fun d ↦ (⟨d.val⟩ : DivisiblePadicTateTwist χ₁ j)) ∘ z'.1 :=
        funext fun g₂ ↦ DivisiblePadicTateTwist.ext (hz₁_comp g₂)
      exact heq ▸ continuous_of_discreteTopology.comp hz'_cont
    have hz₁_coc : z₁Fn ∈ Z1 Gal(↥M₁/F) (DivisiblePadicTateTwist χ₁ j) := by
      refine mem_Z1_iff.mpr ⟨hz₁_cont, fun g₁ h₁ ↦ ?_⟩
      obtain ⟨g₂, rfl⟩ := hres_surj g₁
      obtain ⟨h₂, rfl⟩ := hres_surj h₁
      apply DivisiblePadicTateTwist.ext
      rw [← map_mul, hz₁_comp (g₂ * h₂), DivisiblePadicTateTwist.val_add,
        DivisiblePadicTateTwist.val_smul, hz₁_comp g₂, hz₁_comp h₂, hχ_res g₂]
      exact congrArg DivisiblePadicTateTwist.val (hz'_coc g₂ h₂)
    let x₁ : H1 Gal(↥M₁/F) (DivisiblePadicTateTwist χ₁ j) := (⟨z₁Fn, hz₁_coc⟩ : Z1 _ _)
    have hinfl_x₁ : infl x₁ = (z' : H1 _ _) := by
      dsimp only [infl, subextInflHom, x₁]
      rw [explicitMap1_mk]
      refine congrArg (QuotientAddGroup.mk' _) (Subtype.ext <| funext fun g₂ ↦ ?_)
      rw [cocyclesMap1_apply]
      exact DivisiblePadicTateTwist.ext (hz₁_comp g₂)
    refine ⟨x₁, (hSha₁ x₁).mpr fun ⟨v, hv₁⟩ ↦ ?_, hinfl_x₁⟩
    rw [← ramifiedLocalRes_subextInflHom hle χ₁ hχ₁ χ₂ hχ₂ j v x₁, hinfl_x₁]
    exact (hSha₂ _).mp hy ⟨v, hS hv₁⟩

/-- Nonemptiness of the parametric $S$-enlargement additive isomorphism
(`\label{thm:svt-tse-enlargement}`). -/
theorem nonempty_subext_equiv (ℓ : ℕ) [Fact ℓ.Prime] {F : Type u} [Field F]
    [NumberField F] {S₁ S₂ : Set (HeightOneSpectrum (𝓞 F))} (hS₁ℓ : primesAboveSet F ℓ ⊆ S₁)
    (hS : S₁ ⊆ S₂) {M₁ M₂ : IntermediateField F (AlgebraicClosure F)} [Normal F M₁] [Normal F M₂]
    (hM₁ : M₁ = ramifiedMaxField F S₁) (hM₂ : M₂ = ramifiedMaxField F S₂)
    (χ₁ : Gal(↥M₁/F) →ₜ* ℤ_[ℓ]ˣ)
    (hχ₁ : ∀ σ : Field.absoluteGaloisGroup F,
      χ₁ (AlgEquiv.restrictNormalHom M₁ (σ : Gal(AlgebraicClosure F/F))) =
        localCyclotomicCharacter ℓ F σ)
    (χ₂ : Gal(↥M₂/F) →ₜ* ℤ_[ℓ]ˣ)
    (hχ₂ : ∀ σ : Field.absoluteGaloisGroup F,
      χ₂ (AlgEquiv.restrictNormalHom M₂ (σ : Gal(AlgebraicClosure F/F))) =
        localCyclotomicCharacter ℓ F σ)
    {j : ℤ} (hj : j ≠ 0)
    (Sha₁ : AddSubgroup (H1 Gal(↥M₁/F) (DivisiblePadicTateTwist χ₁ j)))
    (hSha₁ : ∀ x, x ∈ Sha₁ ↔ ∀ v : S₁, ramifiedLocalRes χ₁ hχ₁ j v.1 x = 0)
    (Sha₂ : AddSubgroup (H1 Gal(↥M₂/F) (DivisiblePadicTateTwist χ₂ j)))
    (hSha₂ : ∀ y, y ∈ Sha₂ ↔ ∀ v : S₂, ramifiedLocalRes χ₂ hχ₂ j v.1 y = 0) :
    Nonempty (Sha₁ ≃+ Sha₂) := by
  let hle := le_of_eq_of_le hM₁ ((ramifiedMaxField_mono hS).trans_eq hM₂.symm)
  obtain ⟨hmem, hinj, hsurj⟩ :=
    sha_enlarge_mem_and_bijective hle χ₁ hχ₁ χ₂ hχ₂ hS₁ℓ hS hM₁ hM₂ hj Sha₁ hSha₁ Sha₂ hSha₂
  refine ⟨{ Equiv.ofBijective (fun x : Sha₁ ↦ (⟨subextInflHom hle χ₁ hχ₁ χ₂ hχ₂ j x.1,
        hmem x.1 x.2⟩ : Sha₂)) ⟨fun _ _ hab ↦ Subtype.ext (hinj (congrArg Subtype.val hab)),
          fun y ↦ ?_⟩ with
      map_add' := fun a b ↦ Subtype.ext (map_add (subextInflHom hle χ₁ hχ₁ χ₂ hχ₂ j) a.1 b.1) }⟩
  obtain ⟨x, hx, hxy⟩ := hsurj y.1 y.2
  exact ⟨⟨x, hx⟩, Subtype.ext hxy⟩

/-- **Unconditional $S$-enlargement invariance of `ramifiedShaGroup` ($j \ne 0$)**
(`\label{thm:svt-tse-enlargement}`): inflation induces a canonical additive isomorphism
`ramifiedShaGroup ℓ F S₁ hS₁ℓ j ≃+ ramifiedShaGroup ℓ F S₂ (hS₁ℓ.trans hS) j`. -/
@[expose]
def ramifiedEnlargeEquiv (ℓ : ℕ) [Fact ℓ.Prime]
    (F : Type u) [Field F] [NumberField F]
    {S₁ S₂ : Set (HeightOneSpectrum (𝓞 F))} (hS₁ℓ : primesAboveSet F ℓ ⊆ S₁)
    (hS : S₁ ⊆ S₂) {j : ℤ} (hj : j ≠ 0) :
    ramifiedShaGroup ℓ F S₁ hS₁ℓ j ≃+
      ramifiedShaGroup ℓ F S₂ (hS₁ℓ.trans hS) j :=
  Classical.choice (nonempty_subext_equiv ℓ hS₁ℓ hS rfl rfl
    (ramifiedCycChar ℓ F S₁ hS₁ℓ) (ramifiedCycChar_mk ℓ F S₁ hS₁ℓ)
    (ramifiedCycChar ℓ F S₂ (hS₁ℓ.trans hS))
    (ramifiedCycChar_mk ℓ F S₂ (hS₁ℓ.trans hS)) hj
    (ramifiedShaGroup ℓ F S₁ hS₁ℓ j)
    (fun _ ↦ mem_ramifiedShaGroup_iff ℓ hS₁ℓ)
    (ramifiedShaGroup ℓ F S₂ (hS₁ℓ.trans hS) j)
    (fun _ ↦ mem_ramifiedShaGroup_iff ℓ (hS₁ℓ.trans hS)))

/-- Finiteness, cardinality, and zero-preservation of `ramifiedShaGroup` under place-set
enlargement for $j \ne 0$ (`\label{thm:svt-tse-enlargement}`). -/
theorem finite_natCard_ramifiedSha (ℓ : ℕ) [Fact ℓ.Prime]
    (F : Type u) [Field F] [NumberField F]
    {S₁ S₂ : Set (HeightOneSpectrum (𝓞 F))} (hS₁ℓ : primesAboveSet F ℓ ⊆ S₁)
    (hS : S₁ ⊆ S₂) {j : ℤ} (hj : j ≠ 0) :
    (Finite (ramifiedShaGroup ℓ F S₁ hS₁ℓ j) ↔
        Finite (ramifiedShaGroup ℓ F S₂ (hS₁ℓ.trans hS) j)) ∧
      Nat.card (ramifiedShaGroup ℓ F S₁ hS₁ℓ j) =
        Nat.card (ramifiedShaGroup ℓ F S₂ (hS₁ℓ.trans hS) j) ∧
      ramifiedEnlargeEquiv ℓ F hS₁ℓ hS hj 0 = 0 :=
  ⟨(ramifiedEnlargeEquiv ℓ F hS₁ℓ hS hj).toEquiv.finite_iff,
    Nat.card_congr (ramifiedEnlargeEquiv ℓ F hS₁ℓ hS hj).toEquiv,
    (ramifiedEnlargeEquiv ℓ F hS₁ℓ hS hj).map_zero⟩

/-- Compatibility of `unramifiedOutsideCyclotomicChar` with `AlgEquiv.restrictNormalHom`
(`\label{thm:svt-tse-enlargement}`). -/
theorem unramifiedOutsideChar_mk (ℓ : ℕ) [Fact ℓ.Prime]
    (F : Type u) [Field F] [NumberField F] (S : Set (HeightOneSpectrum (𝓞 F)))
    (hSℓ : primesAboveSet F ℓ ⊆ S) (σ : Field.absoluteGaloisGroup F) :
    unramifiedOutsideCyclotomicChar ℓ F S hSℓ
        (AlgEquiv.restrictNormalHom (unramifiedOutsideMaximalField F S)
          (σ : Gal(AlgebraicClosure F/F))) =
      localCyclotomicCharacter ℓ F σ := by
  rw [← unramifiedOutsideMk_apply]
  exact unramifiedOutsideCyclotomicChar_mk ℓ F S hSℓ σ

/-- Comparison isomorphism between `Iwasawa.unramifiedOutsideTateShafarevich` and
`ramifiedShaGroup` from the defining characterizations (`\label{thm:svt-tse-enlargement}`).
-/
@[expose]
def outsideShaEquiv (ℓ : ℕ) [Fact ℓ.Prime]
    (F : Type u) [Field F] [NumberField F]
    {S : Set (HeightOneSpectrum (𝓞 F))} (hSℓ : primesAboveSet F ℓ ⊆ S) {j : ℤ} (hj : j ≠ 0)
    (hM : unramifiedOutsideMaximalField F S = ramifiedMaxField F S)
    (hSha : ∀ x, x ∈ unramifiedOutsideTateShafarevich ℓ F S hSℓ j ↔
      ∀ v : S, ramifiedLocalRes (unramifiedOutsideCyclotomicChar ℓ F S hSℓ)
        (unramifiedOutsideChar_mk ℓ F S hSℓ) j v.1 x = 0) :
    unramifiedOutsideTateShafarevich ℓ F S hSℓ j ≃+ ramifiedShaGroup ℓ F S hSℓ j :=
  Classical.choice (nonempty_subext_equiv ℓ hSℓ Set.Subset.rfl hM rfl
    (unramifiedOutsideCyclotomicChar ℓ F S hSℓ)
    (unramifiedOutsideChar_mk ℓ F S hSℓ)
    (ramifiedCycChar ℓ F S hSℓ)
    (ramifiedCycChar_mk ℓ F S hSℓ) hj
    (unramifiedOutsideTateShafarevich ℓ F S hSℓ j) hSha
    (ramifiedShaGroup ℓ F S hSℓ j) (fun _ ↦ mem_ramifiedShaGroup_iff ℓ hSℓ))

/-- Parametric $S$-enlargement equivalence directly on `Iwasawa.unramifiedOutsideTateShafarevich`
for $j \ne 0$ (`\label{thm:svt-tse-enlargement}`). -/
@[expose]
def outsideEnlargeEquiv (ℓ : ℕ) [Fact ℓ.Prime]
    (F : Type u) [Field F] [NumberField F]
    {S₁ S₂ : Set (HeightOneSpectrum (𝓞 F))} (hS₁ℓ : primesAboveSet F ℓ ⊆ S₁)
    (hS : S₁ ⊆ S₂) {j : ℤ} (hj : j ≠ 0)
    (hM₁ : unramifiedOutsideMaximalField F S₁ = ramifiedMaxField F S₁)
    (hM₂ : unramifiedOutsideMaximalField F S₂ = ramifiedMaxField F S₂)
    (hSha₁ : ∀ x, x ∈ unramifiedOutsideTateShafarevich ℓ F S₁ hS₁ℓ j ↔
      ∀ v : S₁, ramifiedLocalRes (unramifiedOutsideCyclotomicChar ℓ F S₁ hS₁ℓ)
        (unramifiedOutsideChar_mk ℓ F S₁ hS₁ℓ) j v.1 x = 0)
    (hSha₂ : ∀ y, y ∈ unramifiedOutsideTateShafarevich ℓ F S₂ (hS₁ℓ.trans hS) j ↔
      ∀ v : S₂, ramifiedLocalRes (unramifiedOutsideCyclotomicChar ℓ F S₂ (hS₁ℓ.trans hS))
        (unramifiedOutsideChar_mk ℓ F S₂ (hS₁ℓ.trans hS)) j v.1 y = 0) :
    unramifiedOutsideTateShafarevich ℓ F S₁ hS₁ℓ j ≃+
      unramifiedOutsideTateShafarevich ℓ F S₂ (hS₁ℓ.trans hS) j :=
  (outsideShaEquiv ℓ F hS₁ℓ hj hM₁ hSha₁).trans
    ((ramifiedEnlargeEquiv ℓ F hS₁ℓ hS hj).trans
      (outsideShaEquiv ℓ F (hS₁ℓ.trans hS) hj hM₂ hSha₂).symm)

/-- Finiteness, cardinality invariance, and zero-preservation on
`Iwasawa.unramifiedOutsideTateShafarevich` under enlargement ($j \ne 0$)
(`\label{thm:svt-tse-enlargement}`). -/
theorem finite_natCard_outsideEnlarge (ℓ : ℕ) [Fact ℓ.Prime]
    (F : Type u) [Field F] [NumberField F]
    {S₁ S₂ : Set (HeightOneSpectrum (𝓞 F))} (hS₁ℓ : primesAboveSet F ℓ ⊆ S₁)
    (hS : S₁ ⊆ S₂) {j : ℤ} (hj : j ≠ 0)
    (hM₁ : unramifiedOutsideMaximalField F S₁ = ramifiedMaxField F S₁)
    (hM₂ : unramifiedOutsideMaximalField F S₂ = ramifiedMaxField F S₂)
    (hSha₁ : ∀ x, x ∈ unramifiedOutsideTateShafarevich ℓ F S₁ hS₁ℓ j ↔
      ∀ v : S₁, ramifiedLocalRes (unramifiedOutsideCyclotomicChar ℓ F S₁ hS₁ℓ)
        (unramifiedOutsideChar_mk ℓ F S₁ hS₁ℓ) j v.1 x = 0)
    (hSha₂ : ∀ y, y ∈ unramifiedOutsideTateShafarevich ℓ F S₂ (hS₁ℓ.trans hS) j ↔
      ∀ v : S₂, ramifiedLocalRes (unramifiedOutsideCyclotomicChar ℓ F S₂ (hS₁ℓ.trans hS))
        (unramifiedOutsideChar_mk ℓ F S₂ (hS₁ℓ.trans hS)) j v.1 y = 0) :
    (Finite (unramifiedOutsideTateShafarevich ℓ F S₁ hS₁ℓ j) ↔
        Finite (unramifiedOutsideTateShafarevich ℓ F S₂ (hS₁ℓ.trans hS) j)) ∧
      Nat.card (unramifiedOutsideTateShafarevich ℓ F S₁ hS₁ℓ j) =
        Nat.card (unramifiedOutsideTateShafarevich ℓ F S₂ (hS₁ℓ.trans hS) j) ∧
      outsideShaEquiv ℓ F hS₁ℓ hj hM₁ hSha₁ 0 = 0 ∧
      outsideEnlargeEquiv ℓ F hS₁ℓ hS hj hM₁ hM₂ hSha₁ hSha₂ 0 = 0 :=
  ⟨(outsideEnlargeEquiv ℓ F hS₁ℓ hS hj hM₁ hM₂ hSha₁ hSha₂).toEquiv.finite_iff,
    Nat.card_congr (outsideEnlargeEquiv ℓ F hS₁ℓ hS hj hM₁ hM₂ hSha₁ hSha₂).toEquiv,
    (outsideShaEquiv ℓ F hS₁ℓ hj hM₁ hSha₁).map_zero,
    (outsideEnlargeEquiv ℓ F hS₁ℓ hS hj hM₁ hM₂ hSha₁ hSha₂).map_zero⟩

end ShafarevichEnlargement

/-! ### 4. Kummer–Bockstein Exponent Duality and Ground Realizations -/

section MilnorBocksteinAndRealizations

/-- **Bockstein finite-level $H^2$ vanishing** (`\label{thm:svt-tse-kummer-bockstein}`): if
$H^2(G, (\mathbb{Z}/\ell)(\chi^r)) = 0$, then $H^2(G, (\mathbb{Z}/\ell^n)(\chi^r)) = 0$ for all
$n \in \mathbb{N}$. -/
theorem subsingleton_modPow_of_one {ℓ : ℕ} [Fact ℓ.Prime] {G : Type u}
    [Group G] [TopologicalSpace G] [ContinuousMul G] (χ : G →ₜ* ℤ_[ℓ]ˣ) (r : ℤ)
    (h1 : Subsingleton (H2 G (ModPowTateTwist χ r 1))) (n : ℕ) :
    Subsingleton (H2 G (ModPowTateTwist χ r n)) := by
  induction n with
  | zero => exact subsingleton_H2_of_subsingleton_coefficients G (ModPowTateTwist χ r 0)
  | succ m ih =>
    refine subsingleton_of_forall_eq 0 fun x ↦ ?_
    let S := bocksteinShortExact χ r 1 m
    have hx_ker : x ∈ (explicitCoeff2 G _ S.projDistribMulActionHom
        continuous_of_discreteTopology).ker := ih.elim _ 0
    rw [← S.explicitLongExact_H2B] at hx_ker
    obtain ⟨y, rfl⟩ := hx_ker
    rw [h1.elim y 0, map_zero]

/-- Every cohomology class in $H^1(G, \mathbb{Q}_\ell / \mathbb{Z}_\ell(\chi^j))$ over a compact
group $G$ is annihilated by a power of $\ell$ (`\label{thm:svt-tse-kummer-bockstein}`). -/
theorem exists_pow_nsmul_divisibleH1 {ℓ : ℕ} [Fact ℓ.Prime]
    {G : Type u} [Group G] [TopologicalSpace G] [CompactSpace G]
    (χ : G →ₜ* ℤ_[ℓ]ˣ) (j : ℤ) (y : H1 G (DivisiblePadicTateTwist χ j)) :
    ∃ k : ℕ, ℓ ^ k • y = 0 := by
  induction y using QuotientAddGroup.induction_on with
  | H c =>
    obtain ⟨k, hk⟩ := exists_pow_nsmul_eq_zero_Z1_divisiblePadic χ j c
    refine ⟨k, ?_⟩
    rw [← QuotientAddGroup.mk_nsmul, H1pi_eq_zero_iff]
    rw [show ℓ ^ k • c = 0 from Subtype.ext (funext hk)]
    exact zero_mem _

/-- **Prime-torsion vanishing criterion** (`\label{thm:svt-tse-kummer-bockstein}`): over a compact
topological group $G$, an additive subgroup $W \le H^1(G, \mathbb{Q}_\ell / \mathbb{Z}_\ell(j))$
vanishes if and only if its $\ell$-torsion $W[\ell]$ vanishes. -/
theorem subsingleton_divisibleH1_iff {ℓ : ℕ} [Fact ℓ.Prime]
    {G : Type u} [Group G] [TopologicalSpace G] [CompactSpace G]
    {χ : G →ₜ* ℤ_[ℓ]ˣ} {j : ℤ}
    (W : AddSubgroup (H1 G (DivisiblePadicTateTwist χ j))) :
    Subsingleton W ↔ ∀ w ∈ W, ℓ • w = 0 → w = 0 := by
  refine ⟨fun hSub w hw _ ↦ congrArg Subtype.val (hSub.elim (⟨w, hw⟩ : W) 0),
    fun htriv ↦ subsingleton_of_forall_eq 0 fun w ↦ Subtype.ext ?_⟩
  obtain ⟨k, hk⟩ := exists_pow_nsmul_divisibleH1 χ j w.1
  have hind : ∀ m : ℕ, ∀ v ∈ W, ℓ ^ m • v = 0 → v = 0 := by
    intro m
    induction m with
    | zero =>
      intro v _ hv
      simpa using hv
    | succ m ih =>
      intro v hv hpow
      exact ih v hv (htriv (ℓ ^ m • v) (W.nsmul_mem hv (ℓ ^ m)) (by rwa [← mul_nsmul, ← pow_succ]))
  exact hind k w.1 w.2 hk

/-- **Bounded-exponent finiteness equivalence and mod-$\ell^N$ torsion embedding**
(`\label{thm:svt-tse-kummer-bockstein}`): over a compact group $G$ with finite mod-$\ell^n$ $H^1$,
$W \le H^1(G, \mathbb{Q}_\ell / \mathbb{Z}_\ell(j))$ is finite iff $\ell^N W = 0$ for some $N$. -/
theorem finite_divisibleH1_iff_torsion
    {ℓ : ℕ} [hℓ : Fact ℓ.Prime] {G : Type u} [Group G] [TopologicalSpace G] [CompactSpace G]
    {χ : G →ₜ* ℤ_[ℓ]ˣ} {j : ℤ}
    (hH1 : ∀ n : ℕ, Finite (H1 G (ModPowTateTwist χ j n)))
    (W : AddSubgroup (H1 G (DivisiblePadicTateTwist χ j))) :
    Finite W ↔ ∃ N : ℕ, ∀ w ∈ W, ℓ ^ N • w = 0 := by
  refine ⟨fun hFin ↦ ?_, fun ⟨N, hN⟩ ↦ ?_⟩
  · let _ : Fintype W := @Fintype.ofFinite W hFin
    let m : ℕ := Fintype.card W
    let N : ℕ := m.factorization ℓ
    have hdvd : ℓ ^ N * (m / ℓ ^ N) = m := Nat.ordProj_mul_ordCompl_eq_self m ℓ
    have hcop : Nat.Coprime (m / ℓ ^ N) ℓ :=
      (hℓ.out.coprime_iff_not_dvd.mpr (Nat.not_dvd_ordCompl hℓ.out Fintype.card_pos.ne')).symm
    refine ⟨N, fun w hw ↦ ?_⟩
    obtain ⟨k, hk⟩ := exists_pow_nsmul_divisibleH1 χ j (ℓ ^ N • w)
    let L := SouleChernSurjectivity.coprimeModularInverse
      (m / ℓ ^ N) (ℓ ^ k) (hcop.pow_right k)
    have hmod := SouleChernSurjectivity.coprimeModularInverse_mul_modEq_one
      (m / ℓ ^ N) (ℓ ^ k) (hcop.pow_right k)
    have hm_w : m • w = 0 := congrArg Subtype.val (card_nsmul_eq_zero (x := (⟨w, hw⟩ : W)))
    have hmul_w : (m / ℓ ^ N) • (ℓ ^ N • w) = 0 := by rwa [← mul_nsmul, hdvd]
    have hL0 : (L * (m / ℓ ^ N)) • (ℓ ^ N • w) = 0 := by rw [mul_nsmul', hmul_w, smul_zero]
    have hdiv_mod : ∀ a : ℕ, a • (ℓ ^ N • w) = (a % ℓ ^ k) • (ℓ ^ N • w) := fun a ↦ by
      conv_lhs => rw [← Nat.div_add_mod a (ℓ ^ k)]
      rw [add_nsmul, mul_nsmul, hk, smul_zero, zero_add]
    rw [hdiv_mod, (hmod : (L * (m / ℓ ^ N)) % ℓ ^ k = 1 % ℓ ^ k), ← hdiv_mod 1, one_nsmul] at hL0
    exact hL0
  · let S := divisibleTorsionExact χ j N
    let ι := explicitCoeff1 G _ S.inclDistribMulActionHom continuous_of_discreteTopology
    have hproj_eq : ∀ y : H1 G (DivisiblePadicTateTwist χ j),
        explicitCoeff1 G _ S.projDistribMulActionHom continuous_of_discreteTopology y =
          ℓ ^ N • y :=
      explicitCoeff1_eq_nsmul G _ S.projDistribMulActionHom continuous_of_discreteTopology
        fun x ↦ S.projDistribMulActionHom_apply x
    have hrange : ∀ w : W, w.1 ∈ ι.range := fun w ↦ by
      rw [S.explicitLongExact_H1B, AddMonoidHom.mem_ker, hproj_eq]
      exact hN w.1 w.2
    choose pre hpre using hrange
    have _ : Finite (H1 G (ModPowTateTwist χ j N)) := hH1 N
    refine Finite.of_injective pre fun w₁ w₂ heq ↦ Subtype.ext ?_
    rw [← hpre w₁, ← hpre w₂, heq]

/-- Admissibility predicate for an odd regular cyclotomic twist $(\ell, E, j)$:
$3 \le \ell$, $2 \le [E : \mathbb{Q}]$, $\gcd(\ell, h(E)) = 1$, and $j \ne 0$
(`\label{def:svt-tse-regular-config}`). -/
@[expose]
def IsRegularTwist (ℓ : ℕ) (E : Type*) [Field E] [NumberField E] (j : ℤ) : Prop :=
  3 ≤ ℓ ∧ 2 ≤ Module.finrank ℚ E ∧ Nat.Coprime ℓ (classNumber E) ∧ j ≠ 0

/-- Primality instance for $\ell = 3$ (`\label{thm:svt-tse-ground-realizations}`). -/
@[expose]
scoped instance instPrimeThree : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩

/-- Primality instance for $\ell = 5$ (`\label{thm:svt-tse-ground-realizations}`). -/
@[expose]
scoped instance instPrimeFive : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩

/-- Cyclotomic instance on `CyclotomicField 3 ℚ` (`\label{thm:svt-tse-ground-realizations}`). -/
@[expose]
scoped instance instCubicExt : IsCyclotomicExtension {3} ℚ (CyclotomicField 3 ℚ) :=
  CyclotomicField.isCyclotomicExtension 3 ℚ

/-- Number field instance on `CyclotomicField 3 ℚ` (`\label{thm:svt-tse-ground-realizations}`). -/
@[expose]
scoped instance instCubicField : NumberField (CyclotomicField 3 ℚ) :=
  IsCyclotomicExtension.numberField {3} ℚ (CyclotomicField 3 ℚ)

/-- Cyclotomic instance on `CyclotomicField 5 ℚ` (`\label{thm:svt-tse-ground-realizations}`). -/
@[expose]
scoped instance instQuinticExt : IsCyclotomicExtension {5} ℚ (CyclotomicField 5 ℚ) :=
  CyclotomicField.isCyclotomicExtension 5 ℚ

/-- Number field instance on `CyclotomicField 5 ℚ` (`\label{thm:svt-tse-ground-realizations}`). -/
@[expose]
scoped instance instQuinticField : NumberField (CyclotomicField 5 ℚ) :=
  IsCyclotomicExtension.numberField {5} ℚ (CyclotomicField 5 ℚ)

/-- **Closed positive regular-twist realizations over $\mathbb{Q}(\zeta_3)$ and
$\mathbb{Q}(\zeta_5)$** (`\label{thm:svt-tse-ground-realizations}`). -/
theorem isRegularTwist_three_and_five :
    IsRegularTwist 3 (CyclotomicField 3 ℚ) (-1) ∧
      IsRegularTwist 5 (CyclotomicField 5 ℚ) (-1) := by
  have hcls3 : classNumber (CyclotomicField 3 ℚ) = 1 :=
    classNumber_eq_one_iff.mpr (IsCyclotomicExtension.Rat.three_pid (CyclotomicField 3 ℚ))
  have hcls5 : classNumber (CyclotomicField 5 ℚ) = 1 :=
    classNumber_eq_one_iff.mpr (IsCyclotomicExtension.Rat.five_pid (CyclotomicField 5 ℚ))
  have hdeg3 : Module.finrank ℚ (CyclotomicField 3 ℚ) = 2 :=
    (IsCyclotomicExtension.finrank (CyclotomicField 3 ℚ)
      (Polynomial.cyclotomic.irreducible_rat (by decide : 0 < 3))).trans
      (Nat.totient_prime Nat.prime_three)
  have hdeg5 : Module.finrank ℚ (CyclotomicField 5 ℚ) = 4 :=
    (IsCyclotomicExtension.finrank (CyclotomicField 5 ℚ)
      (Polynomial.cyclotomic.irreducible_rat (by decide : 0 < 5))).trans
      (Nat.totient_prime Nat.prime_five)
  exact ⟨⟨by decide, by omega, hcls3 ▸ Nat.coprime_one_right 3, by decide⟩,
    ⟨by decide, by omega, hcls5 ▸ Nat.coprime_one_right 5, by decide⟩⟩

/-- **Closed negative witnesses refuting weight $j = 0$ and dyadic $\ell = 2$**
(`\label{thm:svt-tse-ground-realizations}`). -/
theorem not_isRegularTwist_zero :
    ¬ IsRegularTwist 3 (CyclotomicField 3 ℚ) 0 ∧
      ¬ IsRegularTwist 2 (CyclotomicField 3 ℚ) (-1) :=
  ⟨fun h0 ↦ h0.2.2.2 rfl, fun h2 ↦ absurd h2.1 (by decide)⟩

/-- **Cubic and quintic cyclotomic $\Sha^1$ enlargement realizations**
(`\label{thm:svt-tse-ground-realizations}`). -/
theorem cyclotomic_enlargement_zero :
    ramifiedEnlargeEquiv 3 (CyclotomicField 3 ℚ) Set.Subset.rfl
        (Set.subset_univ _) (by decide : (-1 : ℤ) ≠ 0) 0 = 0 ∧
      ramifiedEnlargeEquiv 5 (CyclotomicField 5 ℚ) Set.Subset.rfl
        (Set.subset_univ _) (by decide : (-1 : ℤ) ≠ 0) 0 = 0 :=
  ⟨(ramifiedEnlargeEquiv 3 (CyclotomicField 3 ℚ) Set.Subset.rfl (Set.subset_univ _)
      (by decide : (-1 : ℤ) ≠ 0)).map_zero,
    (ramifiedEnlargeEquiv 5 (CyclotomicField 5 ℚ) Set.Subset.rfl (Set.subset_univ _)
      (by decide : (-1 : ℤ) ≠ 0)).map_zero⟩

end MilnorBocksteinAndRealizations

end PaperLib.NumberTheory.Iwasawa.SouleVoronoiTower.TateShafarevichEnlarge
