module

public import PaperLib.Algebra.KTheory.MatsumotoPresentation
public import PaperLib.NumberTheory.Iwasawa.TateTwistCohomology
public import TauCeti.RingTheory.DedekindDomain.PrimesAbove

import Mathlib.FieldTheory.Galois.Profinite
import Mathlib.FieldTheory.Normal.Closure
import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.RingTheory.AdjoinRoot
import TauCeti.FieldTheory.Galois.Quotient
import TauCeti.NumberTheory.NumberField.SplitsCompletely.GaloisClosure
import TauCeti.NumberTheory.RamificationInertia.Galois
import TauCeti.NumberTheory.RamificationInertia.Tower
import TauCeti.NumberTheory.RamificationInertia.Unramified
import TauCeti.RepresentationTheory.Homological.ContCohomology.ContinuousMulEquiv
import TauCeti.RingTheory.DedekindDomain.Different.Derivative
import TauCeti.RingTheory.RootsOfUnity.AlgebraicallyClosed

/-!
# Universe Reduction, $S$-Ramified Composita, and Field-Isomorphism Cohomology Transport

Let $F$ be an algebraic number field and $\ell$ a rational prime. Under standard Lean axioms alone
(`propext`, `Classical.choice`, `Quot.sound`), this module develops $S$-ramified compositum closure,
canonical $\ell$-adic cyclotomic characters on maximal $S$-ramified Galois groups, small `Type 0`
number-field models, and universe-polymorphic field-isomorphism transport for algebraic $K_2$ and
continuous Galois cohomology of $\ell$-adic Tate twists without importing `SouleEtaleChern`.
-/

public section

open PaperLib.Algebra.KTheory

noncomputable section

open Function IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField Polynomial
open TauCeti TauCeti.ContCohomology
open PaperLib.NumberTheory.Iwasawa.CyclotomicTwist PaperLib.Iwasawa.TateTwistTower
  PaperLib.Iwasawa.TateTwistCohomology
open scoped NumberField Topology

namespace PaperLib.NumberTheory.Iwasawa.UnramifiedFieldTransport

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
  DivisibleTateTwist.instAddCommGroup
  DivisibleTateTwist.instSMulPadicInt
  DivisibleTateTwist.instModulePadicInt
  DivisibleTateTwist.instTopologicalSpace
  DivisibleTateTwist.instDiscreteTopology
  DivisibleTateTwist.instIsTopologicalAddGroup
  DivisibleTateTwist.instContinuousSMulPadicInt
  DivisibleTateTwist.instSMulG
  DivisibleTateTwist.instDistribMulActionG
  DivisibleTateTwist.instSMulCommClassGPadicInt
  DivisibleTateTwist.instContinuousSMulG
  DivisibleTateTwist.instDivisibleByNat
  PadicTateLine.instAddCommGroup
  PadicTateLine.instSMulPadicInt
  PadicTateLine.instModulePadicInt
  PadicTateLine.instTopologicalSpace
  PadicTateLine.instT2Space
  PadicTateLine.instCompactSpace
  PadicTateLine.instIsTopologicalAddGroup
  PadicTateLine.instContinuousSMulPadicInt
  PadicTateLine.instSMulG
  PadicTateLine.instDistribMulActionG
  PadicTateLine.instSMulCommClassGPadicInt
  PadicTateLine.instContinuousSMulG

universe u v

/-! ### 1. Prime Divisors, Unramified Generating Sets, and `sSup` Cyclotomic Characters -/

section UnramifiedGenSet

/-- Scoped primality instance for `ℓ = 3`. -/
scoped instance instFactPrimeThree : Fact (Nat.Prime 3) :=
  ⟨by decide⟩

/-- The set of height-one prime ideals of `𝓞 F` dividing a natural number `ℓ`. -/
@[expose]
def primeDivisorsSet (F : Type u) [Field F] (ℓ : ℕ) : Set (HeightOneSpectrum (𝓞 F)) :=
  {v : HeightOneSpectrum (𝓞 F) | (ℓ : 𝓞 F) ∈ v.asIdeal}

/-- Membership characterization for `primeDivisorsSet F ℓ`. -/
@[scoped simp]
theorem mem_primeDivisorsSet_iff {F : Type u} [Field F] {ℓ : ℕ} {v : HeightOneSpectrum (𝓞 F)} :
    v ∈ primeDivisorsSet F ℓ ↔ (ℓ : 𝓞 F) ∈ v.asIdeal :=
  Iff.rfl

/-- For every prime `ℓ` and number field `F`, `primeDivisorsSet F ℓ` is nonempty and finite. -/
theorem nonempty_and_finite_primeDivisorsSet (F : Type u) [Field F] [NumberField F]
    (ℓ : ℕ) [hℓ : Fact ℓ.Prime] :
    (primeDivisorsSet F ℓ).Nonempty ∧ (primeDivisorsSet F ℓ).Finite := by
  have hfin : (primeDivisorsSet F ℓ).Finite := by
    refine (Ideal.finite_factors (I := Ideal.span {(ℓ : 𝓞 F)}) ?_).subset fun v hv ↦ ?_
    · simpa [Ideal.span_singleton_eq_bot] using hℓ.out.ne_zero
    · exact Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem v.asIdeal).mpr hv)
  let pZ : HeightOneSpectrum ℤ :=
    { asIdeal := Ideal.span {(ℓ : ℤ)}
      isPrime := (Ideal.span_singleton_prime (Nat.cast_ne_zero.mpr hℓ.out.ne_zero)).mpr
        (Nat.prime_iff_prime_int.mp hℓ.out)
      ne_bot := by
        rw [ne_eq, Ideal.span_singleton_eq_bot]
        exact Nat.cast_ne_zero.mpr hℓ.out.ne_zero }
  obtain ⟨v, hv⟩ := HeightOneSpectrum.under_surjective ℤ (𝓞 F) pZ
  refine ⟨⟨v, mem_primeDivisorsSet_iff.mpr ?_⟩, hfin⟩
  have hmemZ : (ℓ : ℤ) ∈ pZ.asIdeal := Ideal.subset_span rfl
  rw [← hv] at hmemZ
  simpa using Ideal.mem_comap.mp hmemZ

/-- The family of finite Galois subextensions of `AlgebraicClosure F` unramified outside `S`. -/
@[expose]
def unramifiedGenSet (F : Type u) [Field F]
    (S : Set (HeightOneSpectrum (𝓞 F))) : Set (IntermediateField F (AlgebraicClosure F)) :=
  {E : IntermediateField F (AlgebraicClosure F) |
    FiniteDimensional F E ∧ IsGalois F E ∧
      ∀ v : HeightOneSpectrum (𝓞 F), v ∉ S → Algebra.IsUnramifiedIn (𝓞 E) v.asIdeal}

/-- Membership in `unramifiedGenSet F S`. -/
theorem mem_unramifiedGenSet_iff {F : Type u} [Field F] {S : Set (HeightOneSpectrum (𝓞 F))}
    {E : IntermediateField F (AlgebraicClosure F)} :
    E ∈ unramifiedGenSet F S ↔
      FiniteDimensional F E ∧ IsGalois F E ∧
        ∀ v : HeightOneSpectrum (𝓞 F), v ∉ S → Algebra.IsUnramifiedIn (𝓞 E) v.asIdeal :=
  Iff.rfl

/-- Normality of `sSup (unramifiedGenSet F S)` over `F`. -/
theorem normal_sSup_unramifiedGenSet (F : Type u) [Field F]
    (S : Set (HeightOneSpectrum (𝓞 F))) :
    Normal F ↥(sSup (unramifiedGenSet F S)) := by
  have heq : sSup (unramifiedGenSet F S) = ⨆ E : unramifiedGenSet F S, E.1 :=
    sSup_eq_iSup' (unramifiedGenSet F S)
  have _ (E : unramifiedGenSet F S) : Normal F E.1 := E.2.2.1.to_normal
  rw [heq]
  exact IntermediateField.normal_iSup F (AlgebraicClosure F) (fun E : unramifiedGenSet F S ↦ E.1)

/-- Scoped normality instance for `sSup (unramifiedGenSet F S)` over `F`. -/
scoped instance instNormalSSupUnramifiedGenSet {F : Type u} [Field F]
    (S : Set (HeightOneSpectrum (𝓞 F))) :
    Normal F ↥(sSup (unramifiedGenSet F S)) :=
  normal_sSup_unramifiedGenSet F S

/-- Galois property of `sSup (unramifiedGenSet F S)` over a number field `F`. -/
theorem isGalois_sSup_unramifiedGenSet (F : Type u) [Field F] [NumberField F]
    (S : Set (HeightOneSpectrum (𝓞 F))) :
    IsGalois F ↥(sSup (unramifiedGenSet F S)) :=
  { to_isSeparable := Algebra.IsSeparable.of_integral F _
    to_normal := normal_sSup_unramifiedGenSet F S }

/-- Scoped Galois instance for `sSup (unramifiedGenSet F S)` over a number field `F`. -/
scoped instance instIsGaloisSSupUnramifiedGenSet {F : Type u} [Field F] [NumberField F]
    (S : Set (HeightOneSpectrum (𝓞 F))) :
    IsGalois F ↥(sSup (unramifiedGenSet F S)) :=
  isGalois_sSup_unramifiedGenSet F S

/-- Radical extensions of global units are unramified outside primes dividing the exponent. -/
theorem isUnramifiedIn_of_pow_unit {K L : Type*} [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L] {m : ℕ} (hm : m ≠ 0) {x : L} {u : (𝓞 K)ˣ}
    (hx : x ^ m = algebraMap K L (u : K)) (hadj : Algebra.adjoin K {x} = ⊤)
    {p : Ideal (𝓞 K)} (hpm : (m : 𝓞 K) ∉ p) :
    Algebra.IsUnramifiedIn (𝓞 L) p := by
  have hx_intL : IsIntegral ℤ x :=
    (IsIntegral.pow_iff (Nat.pos_of_ne_zero hm)).mp
      (hx ▸ (u : 𝓞 K).isIntegral_coe.map (Algebra.ofId K L))
  let xO : 𝓞 L := ⟨x, hx_intL⟩
  have hxO_pow : xO ^ m = algebraMap (𝓞 K) (𝓞 L) (u : 𝓞 K) :=
    RingOfIntegers.ext hx
  have hdiff_mul : (m : 𝓞 L) * algebraMap (𝓞 K) (𝓞 L) (u : 𝓞 K) ∈
      differentIdeal (𝓞 K) (𝓞 L) :=
    natCast_mul_mem_differentIdeal_of_pow_eq (A := 𝓞 K) (K := K) (L := L) (B := 𝓞 L)
      (x := xO) hadj hxO_pow
  have hdiff_m : (m : 𝓞 L) ∈ differentIdeal (𝓞 K) (𝓞 L) := by
    have hprod :=
      Ideal.mul_mem_right (algebraMap (𝓞 K) (𝓞 L) ((u⁻¹ : (𝓞 K)ˣ) : 𝓞 K)) _ hdiff_mul
    have hu_inv : (u : 𝓞 K) * ((u⁻¹ : (𝓞 K)ˣ) : 𝓞 K) = 1 := Units.mul_inv u
    rwa [mul_assoc, ← map_mul, hu_inv, map_one, mul_one] at hprod
  intro Q hQprime hQlies
  by_contra hQram
  have hdvd : Q ∣ differentIdeal (𝓞 K) (𝓞 L) := dvd_differentIdeal_iff.mpr hQram
  have hm_Q : (m : 𝓞 L) ∈ Q := Ideal.le_of_dvd hdvd hdiff_m
  have hm_p : (m : 𝓞 K) ∈ p := by
    rw [hQlies.over]
    exact Ideal.mem_comap.mpr (by simpa using hm_Q)
  exact hpm hm_p

/-- Simple intermediate-field adjoin equals `⊤` as a subalgebra when algebraic. -/
theorem adjoin_coe_eq_top_of_simple {K L : Type*} [Field K] [Field L]
    [Algebra K L] (z : L) [Algebra.IsAlgebraic K (IntermediateField.adjoin K {z})] :
    Algebra.adjoin K {(⟨z, IntermediateField.mem_adjoin_simple_self K z⟩ :
      IntermediateField.adjoin K {z})} = ⊤ := by
  let E := IntermediateField.adjoin K {z}
  let zE : E := ⟨z, IntermediateField.mem_adjoin_simple_self K z⟩
  have hfield : IntermediateField.adjoin K {zE} = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have hx : x.1 ∈ (IntermediateField.adjoin K {zE}).map E.val := by
      rw [IntermediateField.adjoin_map, Set.image_singleton]
      exact x.2
    rcases hx with ⟨m, hm, hmx⟩
    exact (Subtype.ext hmx : m = x) ▸ hm
  exact (IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic
    (Algebra.IsAlgebraic.isAlgebraic zE)).symm.trans
    (congrArg IntermediateField.toSubalgebra hfield)

/-- Every `(ℓ ^ n)`-th root in `AlgebraicClosure F` of a global unit `u : (𝓞 F)ˣ` belongs to
`sSup (unramifiedGenSet F S)` when `primeDivisorsSet F ℓ ⊆ S`. -/
theorem kummer_unit_mem_sSup_unramifiedGenSet {ℓ : ℕ} [hℓ : Fact ℓ.Prime]
    {F : Type u} [Field F] [NumberField F] {S : Set (HeightOneSpectrum (𝓞 F))}
    (hSℓ : primeDivisorsSet F ℓ ⊆ S) (n : ℕ) (u : (𝓞 F)ˣ)
    {α : AlgebraicClosure F} (hα : α ^ (ℓ ^ n) = algebraMap F (AlgebraicClosure F) (u : F)) :
    α ∈ sSup (unramifiedGenSet F S) := by
  have hln_pos : 0 < ℓ ^ n := pow_pos hℓ.out.pos n
  have hln_ne : ℓ ^ n ≠ 0 := hln_pos.ne'
  have _ : NeZero (ℓ ^ n) := ⟨hln_ne⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot (AlgebraicClosure F) (ℓ ^ n)
  let E₁ : IntermediateField F (AlgebraicClosure F) := IntermediateField.adjoin F {ζ}
  let Eα : IntermediateField F (AlgebraicClosure F) := IntermediateField.adjoin F {α}
  let E₂ : IntermediateField F (AlgebraicClosure F) := E₁ ⊔ Eα
  have _ : FiniteDimensional F E₁ :=
    IntermediateField.adjoin.finiteDimensional ((hζ.isIntegral hln_pos).tower_top)
  have _ : FiniteDimensional F Eα :=
    IntermediateField.adjoin.finiteDimensional
      ((IsIntegral.pow_iff hln_pos).mp (hα ▸ isIntegral_algebraMap))
  have hfin_E₂ : FiniteDimensional F E₂ := inferInstance
  have _ : NumberField E₁ := NumberField.of_module_finite F E₁
  have _ : NumberField E₂ := NumberField.of_module_finite F E₂
  have hE₁_le_E₂ : E₁ ≤ E₂ := le_sup_left
  have hEα_le_E₂ : Eα ≤ E₂ := le_sup_right
  let inc : E₁ →ₐ[F] E₂ := IntermediateField.inclusion hE₁_le_E₂
  let _ : Algebra E₁ E₂ := inc.toRingHom.toAlgebra
  have _ : IsScalarTower F E₁ E₂ := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let αE₂ : E₂ := ⟨α, hEα_le_E₂ (IntermediateField.mem_adjoin_simple_self F α)⟩
  have hE₂_adj_E₁ : IntermediateField.adjoin E₁ {αE₂} = ⊤ := by
    rw [eq_top_iff]
    intro x _
    let subF : IntermediateField F (AlgebraicClosure F) :=
      ((IntermediateField.adjoin E₁ {αE₂}).restrictScalars F).map E₂.val
    have hle₁ : E₁ ≤ subF := by
      rw [IntermediateField.adjoin_le_iff, Set.singleton_subset_iff]
      exact ⟨⟨ζ, hE₁_le_E₂ (IntermediateField.mem_adjoin_simple_self F ζ)⟩,
        IntermediateField.algebraMap_mem (IntermediateField.adjoin E₁ {αE₂})
          ⟨ζ, IntermediateField.mem_adjoin_simple_self F ζ⟩, rfl⟩
    have hleα : Eα ≤ subF := by
      rw [IntermediateField.adjoin_le_iff, Set.singleton_subset_iff]
      exact ⟨αE₂, IntermediateField.mem_adjoin_simple_self E₁ αE₂, rfl⟩
    rcases (sup_le hle₁ hleα) x.2 with ⟨m, hm, hmx⟩
    exact (Subtype.ext hmx : m = x) ▸ hm
  have hα_ne : α ≠ 0 := fun h0 ↦ by
    rw [h0, zero_pow hln_ne] at hα
    exact (Units.ne_zero u) (RingOfIntegers.ext <| (algebraMap F (AlgebraicClosure F)).injective
      (by simpa using hα.symm))
  have hmap_E₂ : ∀ τ : Gal(AlgebraicClosure F/F), E₂.map τ.toAlgHom ≤ E₂ := fun τ ↦ by
    change (E₁ ⊔ Eα).map τ.toAlgHom ≤ E₂
    rw [IntermediateField.map_sup]
    refine sup_le ?_ ?_
    · rw [IntermediateField.adjoin_map, Set.image_singleton, IntermediateField.adjoin_le_iff,
        Set.singleton_subset_iff]
      have hpow : (τ ζ) ^ (ℓ ^ n) = 1 := by rw [← map_pow, hζ.pow_eq_one, map_one]
      obtain ⟨i, _, hi⟩ := (hζ.isUnit_unit hln_ne).eq_pow_of_mem_rootsOfUnity
        (rootsOfUnity.mkOfPowEq (τ ζ) hpow).2
      rw [show τ.toAlgHom ζ = ζ ^ i by simpa using congrArg Units.val hi.symm]
      exact pow_mem (hE₁_le_E₂ (IntermediateField.mem_adjoin_simple_self F ζ)) i
    · rw [IntermediateField.adjoin_map, Set.image_singleton, IntermediateField.adjoin_le_iff,
        Set.singleton_subset_iff]
      have hτpow : (τ α) ^ (ℓ ^ n) = α ^ (ℓ ^ n) := by
        rw [← map_pow, hα, AlgEquiv.commutes]
      have hpow : (τ α / α) ^ (ℓ ^ n) = 1 := by
        rw [div_pow, hτpow, div_self (pow_ne_zero _ hα_ne)]
      obtain ⟨i, _, hi⟩ := (hζ.isUnit_unit hln_ne).eq_pow_of_mem_rootsOfUnity
        (rootsOfUnity.mkOfPowEq (τ α / α) hpow).2
      have hdiv : τ α / α = ζ ^ i := by simpa using congrArg Units.val hi.symm
      have hmul : τ.toAlgHom α = ζ ^ i * α := (div_eq_iff hα_ne).mp hdiv
      rw [hmul]
      exact mul_mem (pow_mem (hE₁_le_E₂ (IntermediateField.mem_adjoin_simple_self F ζ)) i)
        (hEα_le_E₂ (IntermediateField.mem_adjoin_simple_self F α))
  have hnorm_fix : E₂.fixingSubgroup.Normal :=
    ⟨fun σ hσ τ ⟨x, hx⟩ ↦ by
      have hτinv : τ⁻¹ x ∈ E₂ := hmap_E₂ τ⁻¹ ⟨x, hx, rfl⟩
      have h1 : σ (τ⁻¹ x) = τ⁻¹ x := hσ ⟨τ⁻¹ x, hτinv⟩
      change τ (σ (τ⁻¹ x)) = x
      rw [h1]
      exact τ.apply_symm_apply x⟩
  have hgal_E₂ : IsGalois F E₂ := (InfiniteGalois.normal_iff_isGalois E₂).mp hnorm_fix
  have hur_E₂ : ∀ v : HeightOneSpectrum (𝓞 F), v ∉ S →
      Algebra.IsUnramifiedIn (𝓞 E₂) v.asIdeal := fun v hvS ↦ by
    have hlv : (ℓ : 𝓞 F) ∉ v.asIdeal := fun hmem ↦ hvS (hSℓ hmem)
    have hln_v : ((ℓ ^ n : ℕ) : 𝓞 F) ∉ v.asIdeal := by
      rw [Nat.cast_pow]
      exact fun hpow ↦ hlv (v.isPrime.mem_of_pow_mem n hpow)
    let ζE₁ : E₁ := ⟨ζ, IntermediateField.mem_adjoin_simple_self F ζ⟩
    have hur1 : Algebra.IsUnramifiedIn (𝓞 E₁) v.asIdeal :=
      isUnramifiedIn_of_pow_unit hln_ne (u := 1)
        (Subtype.ext (by simpa [ζE₁] using hζ.pow_eq_one))
        (adjoin_coe_eq_top_of_simple ζ) hln_v
    have hadj_alg2 : Algebra.adjoin E₁ {αE₂} = ⊤ :=
      (IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic
        (Algebra.IsAlgebraic.isAlgebraic αE₂)).symm.trans
        (congrArg IntermediateField.toSubalgebra hE₂_adj_E₁)
    let uE₁ : (𝓞 E₁)ˣ := Units.map (algebraMap (𝓞 F) (𝓞 E₁)).toMonoidHom u
    have hαE₂_pow : αE₂ ^ (ℓ ^ n) = algebraMap E₁ E₂ (uE₁ : E₁) := Subtype.ext hα
    intro Q hQprime hQlies
    have _ : Q.IsPrime := hQprime
    have _ : Q.LiesOver v.asIdeal := hQlies
    let P₁ : Ideal (𝓞 E₁) := Q.under (𝓞 E₁)
    have _ : P₁.IsPrime := Q.comap_isPrime _
    have _ : Q.LiesOver P₁ := ⟨rfl⟩
    have hP₁_lies : P₁.LiesOver v.asIdeal :=
      ⟨by rw [hQlies.over, Ideal.under_def, Ideal.under_def,
        IsScalarTower.algebraMap_eq (𝓞 F) (𝓞 E₁) (𝓞 E₂), Ideal.comap_comap]⟩
    have _ : P₁.LiesOver v.asIdeal := hP₁_lies
    have hln_P₁ : ((ℓ ^ n : ℕ) : 𝓞 E₁) ∉ P₁ := fun hm1 ↦ hln_v (by
      rw [hP₁_lies.over]
      exact Ideal.mem_comap.mpr (by simpa using hm1))
    have _ : Algebra.IsUnramifiedAt (𝓞 F) P₁ := hur1 P₁ inferInstance hP₁_lies
    have _ : Algebra.IsUnramifiedAt (𝓞 E₁) Q :=
      isUnramifiedIn_of_pow_unit hln_ne hαE₂_pow hadj_alg2 hln_P₁ Q hQprime ⟨rfl⟩
    exact Algebra.IsUnramifiedAt.comp P₁ Q
  have hE₂_le : E₂ ≤ sSup (unramifiedGenSet F S) := le_sSup ⟨hfin_E₂, hgal_E₂, hur_E₂⟩
  exact hE₂_le (hEα_le_E₂ (IntermediateField.mem_adjoin_simple_self F α))

private theorem fixingSubgroup_sSup_le_ker_localCyclotomic {ℓ : ℕ} [Fact ℓ.Prime]
    {F : Type u} [Field F] [NumberField F] {S : Set (HeightOneSpectrum (𝓞 F))}
    (hSℓ : primeDivisorsSet F ℓ ⊆ S) {σ : Field.absoluteGaloisGroup F}
    (hσ : (σ : Gal(AlgebraicClosure F/F)) ∈ (sSup (unramifiedGenSet F S)).fixingSubgroup) :
    localCyclotomicCharacter ℓ F σ = 1 := by
  rw [localCyclotomicCharacter_apply, cyclotomicCharacter_eq_one_iff]
  intro n t ht
  exact hσ ⟨t, kummer_unit_mem_sSup_unramifiedGenSet hSℓ n 1 (by simpa using ht)⟩

/-- Canonical continuous `ℓ`-adic cyclotomic character on `Gal(↥(sSup (unramifiedGenSet F S))/F)`
when `primeDivisorsSet F ℓ ⊆ S`. -/
def sSupCyclotomicChar (ℓ : ℕ) [Fact ℓ.Prime] (F : Type u) [Field F] [NumberField F]
    (S : Set (HeightOneSpectrum (𝓞 F))) (hSℓ : primeDivisorsSet F ℓ ⊆ S) :
    Gal(↥(sSup (unramifiedGenSet F S))/F) →ₜ* ℤ_[ℓ]ˣ := by
  let M := sSup (unramifiedGenSet F S)
  have _ : M.fixingSubgroup.Normal := (InfiniteGalois.normal_iff_isGalois M).mpr inferInstance
  let χGal : Gal(AlgebraicClosure F/F) →* ℤ_[ℓ]ˣ :=
    { toFun := fun σ ↦ localCyclotomicCharacter ℓ F σ
      map_one' := map_one (localCyclotomicCharacter ℓ F)
      map_mul' := fun a b ↦ map_mul (localCyclotomicCharacter ℓ F) a b }
  let qBar : Gal(AlgebraicClosure F/F) ⧸ M.fixingSubgroup →* ℤ_[ℓ]ˣ :=
    QuotientGroup.lift M.fixingSubgroup χGal fun σ hσ ↦
      fixingSubgroup_sSup_le_ker_localCyclotomic hSℓ (σ := σ) hσ
  have hcont : Continuous qBar :=
    (QuotientGroup.isQuotientMap_mk M.fixingSubgroup).continuous_iff.mpr
      (localCyclotomicCharacter_continuous ℓ F)
  let qEquiv := quotientFixingSubgroupEquiv F (AlgebraicClosure F) M
  exact ContinuousMonoidHom.comp ⟨qBar, hcont⟩ ⟨qEquiv.symm.toMonoidHom, qEquiv.continuous_invFun⟩

/-- Compatibility of `sSupCyclotomicChar` with `AlgEquiv.restrictNormalHom`. -/
theorem sSupCyclotomicChar_restrictNormal (ℓ : ℕ) [Fact ℓ.Prime] (F : Type u) [Field F]
    [NumberField F] (S : Set (HeightOneSpectrum (𝓞 F))) (hSℓ : primeDivisorsSet F ℓ ⊆ S)
    (σ : Field.absoluteGaloisGroup F) :
    sSupCyclotomicChar ℓ F S hSℓ
        (AlgEquiv.restrictNormalHom ↥(sSup (unramifiedGenSet F S))
          (σ : Gal(AlgebraicClosure F/F))) =
      localCyclotomicCharacter ℓ F σ := by
  let M := sSup (unramifiedGenSet F S)
  have _ : M.fixingSubgroup.Normal := (InfiniteGalois.normal_iff_isGalois M).mpr inferInstance
  let σG : Gal(AlgebraicClosure F/F) := σ
  let χGal : Gal(AlgebraicClosure F/F) →* ℤ_[ℓ]ˣ :=
    { toFun := fun τ ↦ localCyclotomicCharacter ℓ F τ
      map_one' := map_one (localCyclotomicCharacter ℓ F)
      map_mul' := fun a b ↦ map_mul (localCyclotomicCharacter ℓ F) a b }
  have hsymm : (quotientFixingSubgroupEquiv F (AlgebraicClosure F) M).symm
      (AlgEquiv.restrictNormalHom M σG) = (σG : Gal(AlgebraicClosure F/F) ⧸ M.fixingSubgroup) :=
    quotientFixingSubgroupEquiv_symm_restrictNormalHom σG
  change QuotientGroup.lift M.fixingSubgroup χGal
      (fun τ hτ ↦ fixingSubgroup_sSup_le_ker_localCyclotomic hSℓ (σ := τ) hτ)
      ((quotientFixingSubgroupEquiv F (AlgebraicClosure F) M).symm
        (AlgEquiv.restrictNormalHom M σG)) =
    localCyclotomicCharacter ℓ F σ
  rw [hsymm]
  rfl

end UnramifiedGenSet

/-! ### 2. Small `Type 0` Number-Field Models and Universe Transport -/

section UniverseTransport

private noncomputable def primElemRat (F : Type u) [Field F] [NumberField F] : F :=
  (Field.exists_primitive_element ℚ F).choose

private theorem adjoin_primElemRat_eq_top (F : Type u) [Field F] [NumberField F] :
    IntermediateField.adjoin ℚ {primElemRat F} = ⊤ :=
  (Field.exists_primitive_element ℚ F).choose_spec

private theorem irreducible_minpoly_primElemRat (F : Type u) [Field F] [NumberField F] :
    Irreducible (minpoly ℚ (primElemRat F)) :=
  minpoly.irreducible (Algebra.IsIntegral.isIntegral (R := ℚ) (primElemRat F))

private noncomputable def smallFieldAlgEquiv (F : Type u) [Field F] [NumberField F] :
    AdjoinRoot (minpoly ℚ (primElemRat F)) ≃ₐ[ℚ] F := by
  have _ : Fact (Irreducible (minpoly ℚ (primElemRat F))) := ⟨irreducible_minpoly_primElemRat F⟩
  let eAdj : AdjoinRoot (minpoly ℚ (primElemRat F)) ≃ₐ[ℚ]
      ↥(IntermediateField.adjoin ℚ {primElemRat F}) :=
    IntermediateField.adjoinRootEquivAdjoin ℚ
      (Algebra.IsIntegral.isIntegral (R := ℚ) (primElemRat F))
  exact eAdj.trans
    ((IntermediateField.equivOfEq (adjoin_primElemRat_eq_top F)).trans IntermediateField.topEquiv)

/-- Every algebraic number field `F : Type u` is ring-isomorphic to a number field in `Type 0`. -/
theorem exists_small_numberField_equiv (F : Type u) [Field F] [NumberField F] :
    ∃ (F₀ : Type) (_ : Field F₀) (_ : NumberField F₀), Nonempty (F₀ ≃+* F) := by
  have _ : Fact (Irreducible (minpoly ℚ (primElemRat F))) := ⟨irreducible_minpoly_primElemRat F⟩
  let e := smallFieldAlgEquiv F
  have hnf : NumberField (AdjoinRoot (minpoly ℚ (primElemRat F))) :=
    { to_charZero := RingHom.charZero e.toRingEquiv.toRingHom
      to_finiteDimensional := e.symm.toLinearEquiv.finiteDimensional }
  exact ⟨AdjoinRoot (minpoly ℚ (primElemRat F)), inferInstance, hnf, ⟨e.toRingEquiv⟩⟩

/-- Ring-of-integers isomorphism `𝓞 F₁ ≃+* 𝓞 F₂` induced by `e : F₁ ≃+* F₂`. -/
@[expose]
def ringOfIntegersEquivOfFieldEquiv {F₁ : Type u} {F₂ : Type v} [Field F₁] [Field F₂]
    (e : F₁ ≃+* F₂) : 𝓞 F₁ ≃+* 𝓞 F₂ where
  toFun r := ⟨e r.1, r.2.map e.toRingHom.toIntAlgHom⟩
  invFun s := ⟨e.symm s.1, s.2.map e.symm.toRingHom.toIntAlgHom⟩
  left_inv r := RingOfIntegers.ext (e.symm_apply_apply r.1)
  right_inv s := RingOfIntegers.ext (e.apply_symm_apply s.1)
  map_mul' r₁ r₂ := RingOfIntegers.ext (e.map_mul r₁.1 r₂.1)
  map_add' r₁ r₂ := RingOfIntegers.ext (e.map_add r₁.1 r₂.1)

@[scoped simp]
theorem coe_ringOfIntegersEquivOfFieldEquiv {F₁ : Type u} {F₂ : Type v} [Field F₁] [Field F₂]
    (e : F₁ ≃+* F₂) (r : 𝓞 F₁) :
    ((ringOfIntegersEquivOfFieldEquiv e r : 𝓞 F₂) : F₂) = e (r : F₁) := by
  rfl

/-- Multiplicative isomorphism on `AlgebraicK2 (𝓞 F)` induced by `e : F₁ ≃+* F₂`. -/
@[expose]
def algebraicK2EquivOfFieldEquiv {F₁ : Type u} {F₂ : Type v} [Field F₁] [Field F₂]
    (e : F₁ ≃+* F₂) : AlgebraicK2 (𝓞 F₁) ≃* AlgebraicK2 (𝓞 F₂) :=
  PaperLib.Algebra.KTheory.algebraicK2EquivOfRingEquiv (ringOfIntegersEquivOfFieldEquiv e)

/-- `algebraicK2EquivOfFieldEquiv e` transports Steinberg symbols `milnorSym u w`. -/
@[scoped simp]
theorem algebraicK2EquivOfFieldEquiv_milnorSym {F₁ : Type u} {F₂ : Type v}
    [Field F₁] [Field F₂] (e : F₁ ≃+* F₂) (u w : (𝓞 F₁)ˣ) :
    algebraicK2EquivOfFieldEquiv e (PaperLib.Algebra.KTheory.milnorSym u w) =
      PaperLib.Algebra.KTheory.milnorSym
        (Units.map (ringOfIntegersEquivOfFieldEquiv e).toRingHom.toMonoidHom u)
        (Units.map (ringOfIntegersEquivOfFieldEquiv e).toRingHom.toMonoidHom w) :=
  Algebra.KTheory.algebraicK2EquivOfRingEquiv_milnorSym
    (ringOfIntegersEquivOfFieldEquiv e) u w

private def comapHeightOneOfRingEquiv {R₁ R₂ : Type*} [CommRing R₁] [CommRing R₂]
    (f : R₂ ≃+* R₁) (v : HeightOneSpectrum R₁) : HeightOneSpectrum R₂ where
  asIdeal := v.asIdeal.comap f.toRingHom
  isPrime := v.isPrime.comap _
  ne_bot := fun hbot ↦ v.ne_bot <| Ideal.ext fun r ↦
    ⟨fun hr ↦ f.symm.injective <| (Ideal.mem_bot.mp
      (hbot ▸ (show f.symm r ∈ v.asIdeal.comap f.toRingHom from by
        change f (f.symm r) ∈ v.asIdeal
        rwa [f.apply_symm_apply]))).trans (map_zero _).symm,
      fun hr ↦ (Ideal.mem_bot.mp hr).symm ▸ v.asIdeal.zero_mem⟩

/-- Height-one spectrum bijection induced by `e : F₁ ≃+* F₂`. -/
def heightOneSpectrumEquivOfFieldEquiv {F₁ : Type u} {F₂ : Type v} [Field F₁] [Field F₂]
    (e : F₁ ≃+* F₂) : HeightOneSpectrum (𝓞 F₁) ≃ HeightOneSpectrum (𝓞 F₂) where
  toFun := comapHeightOneOfRingEquiv (ringOfIntegersEquivOfFieldEquiv e).symm
  invFun := comapHeightOneOfRingEquiv (ringOfIntegersEquivOfFieldEquiv e)
  left_inv v := HeightOneSpectrum.ext <| Ideal.ext fun r ↦ by
    change (ringOfIntegersEquivOfFieldEquiv e).symm
      (ringOfIntegersEquivOfFieldEquiv e r) ∈ v.asIdeal ↔ r ∈ v.asIdeal
    rw [(ringOfIntegersEquivOfFieldEquiv e).symm_apply_apply]
  right_inv w := HeightOneSpectrum.ext <| Ideal.ext fun s ↦ by
    change ringOfIntegersEquivOfFieldEquiv e
      ((ringOfIntegersEquivOfFieldEquiv e).symm s) ∈ w.asIdeal ↔ s ∈ w.asIdeal
    rw [(ringOfIntegersEquivOfFieldEquiv e).apply_symm_apply]

/-- `heightOneSpectrumEquivOfFieldEquiv e` maps `primeDivisorsSet F₁ ℓ` onto
`primeDivisorsSet F₂ ℓ`. -/
theorem image_primeDivisorsSet_heightOneSpectrumEquiv {F₁ : Type u} {F₂ : Type v}
    [Field F₁] [Field F₂] (e : F₁ ≃+* F₂) (ℓ : ℕ) :
    heightOneSpectrumEquivOfFieldEquiv e '' primeDivisorsSet F₁ ℓ = primeDivisorsSet F₂ ℓ := by
  ext w
  constructor
  · rintro ⟨v, hv, rfl⟩
    change (ringOfIntegersEquivOfFieldEquiv e).symm (ℓ : 𝓞 F₂) ∈ v.asIdeal
    simpa [map_natCast] using hv
  · intro hw
    refine ⟨(heightOneSpectrumEquivOfFieldEquiv e).symm w, ?_,
      (heightOneSpectrumEquivOfFieldEquiv e).apply_symm_apply w⟩
    change ringOfIntegersEquivOfFieldEquiv e (ℓ : 𝓞 F₁) ∈ w.asIdeal
    simpa [map_natCast] using hw

/-- `heightOneSpectrumEquivOfFieldEquiv e '' S₁` contains `primeDivisorsSet F₂ ℓ` whenever
`primeDivisorsSet F₁ ℓ ⊆ S₁`. -/
theorem primeDivisorsSet_subset_image_of_subset {F₁ : Type u} {F₂ : Type v}
    [Field F₁] [Field F₂] (e : F₁ ≃+* F₂) {S₁ : Set (HeightOneSpectrum (𝓞 F₁))}
    {ℓ : ℕ} (hSℓ₁ : primeDivisorsSet F₁ ℓ ⊆ S₁) :
    primeDivisorsSet F₂ ℓ ⊆ heightOneSpectrumEquivOfFieldEquiv e '' S₁ :=
  image_primeDivisorsSet_heightOneSpectrumEquiv e ℓ ▸ Set.image_mono hSℓ₁

private def mapIntermediateFieldOfRingEquiv {F₁ : Type*} {F₂ : Type*} {K₁ : Type*} {K₂ : Type*}
    [Field F₁] [Field F₂] [Field K₁] [Field K₂] [Algebra F₁ K₁] [Algebra F₂ K₂]
    (eF : F₁ ≃+* F₂) (eK : K₁ ≃+* K₂)
    (hcomm : eK.toRingHom.comp (algebraMap F₁ K₁) = (algebraMap F₂ K₂).comp eF.toRingHom)
    (E : IntermediateField F₁ K₁) : IntermediateField F₂ K₂ where
  carrier := eK '' (E : Set K₁)
  mul_mem' := by
    rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
    exact ⟨a * b, E.mul_mem ha hb, eK.map_mul a b⟩
  one_mem' := ⟨1, E.one_mem, eK.map_one⟩
  add_mem' := by
    rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
    exact ⟨a + b, E.add_mem ha hb, eK.map_add a b⟩
  zero_mem' := ⟨0, E.zero_mem, eK.map_zero⟩
  inv_mem' := by
    rintro _ ⟨a, ha, rfl⟩
    exact ⟨a⁻¹, E.inv_mem ha, map_inv₀ eK a⟩
  algebraMap_mem' c := by
    refine ⟨algebraMap F₁ K₁ (eF.symm c), E.algebraMap_mem (eF.symm c), ?_⟩
    have hc := RingHom.congr_fun hcomm (eF.symm c)
    simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe] at hc
    rw [hc, eF.apply_symm_apply]

private def mapIntermediateFieldRingEquiv {F₁ : Type*} {F₂ : Type*} {K₁ : Type*} {K₂ : Type*}
    [Field F₁] [Field F₂] [Field K₁] [Field K₂] [Algebra F₁ K₁] [Algebra F₂ K₂]
    (eF : F₁ ≃+* F₂) (eK : K₁ ≃+* K₂)
    (hcomm : eK.toRingHom.comp (algebraMap F₁ K₁) = (algebraMap F₂ K₂).comp eF.toRingHom)
    (E : IntermediateField F₁ K₁) : E ≃+* mapIntermediateFieldOfRingEquiv eF eK hcomm E where
  toFun x := ⟨eK x.1, x.1, x.2, rfl⟩
  invFun y := ⟨eK.symm y.1, by
    obtain ⟨a, ha, hay⟩ := y.2
    have hsym : eK.symm y.1 = a := eK.injective (by rw [eK.apply_symm_apply, hay])
    rwa [hsym]⟩
  left_inv x := Subtype.ext (eK.symm_apply_apply x.1)
  right_inv y := Subtype.ext (eK.apply_symm_apply y.1)
  map_mul' x y := Subtype.ext (eK.map_mul x.1 y.1)
  map_add' x y := Subtype.ext (eK.map_add x.1 y.1)

private theorem finiteDimensional_mapIntermediateField {F₁ : Type*} {F₂ : Type*}
    {K₁ : Type*} {K₂ : Type*} [Field F₁] [Field F₂] [Field K₁] [Field K₂]
    [Algebra F₁ K₁] [Algebra F₂ K₂]
    (eF : F₁ ≃+* F₂) (eK : K₁ ≃+* K₂)
    (hcomm : eK.toRingHom.comp (algebraMap F₁ K₁) = (algebraMap F₂ K₂).comp eF.toRingHom)
    (E : IntermediateField F₁ K₁) [FiniteDimensional F₁ E] :
    FiniteDimensional F₂ ↥(mapIntermediateFieldOfRingEquiv eF eK hcomm E) := by
  let b := Module.finBasis F₁ E
  let eE := mapIntermediateFieldRingEquiv eF eK hcomm E
  let E₂ := mapIntermediateFieldOfRingEquiv eF eK hcomm E
  let φ : (Fin (Module.finrank F₁ E) → F₂) →ₗ[F₂] E₂ :=
    { toFun := fun g ↦ ∑ i, g i • eE (b i)
      map_add' := fun g₁ g₂ ↦ by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun c g ↦ by simp [Finset.smul_sum, mul_smul] }
  refine Module.Finite.of_surjective φ fun y ↦ ?_
  let x : E := eE.symm y
  refine ⟨fun i ↦ eF (b.repr x i), eE.symm.injective ?_⟩
  change eE.symm (∑ i, eF (b.repr x i) • eE (b i)) = x
  conv_rhs => rw [← b.sum_repr x]
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Algebra.smul_def, Algebra.smul_def, map_mul, eE.symm_apply_apply]
  apply Subtype.ext
  have hc := RingHom.congr_fun hcomm (b.repr x i)
  simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe] at hc
  have halg : eE.symm (algebraMap F₂ E₂ (eF (b.repr x i))) = algebraMap F₁ E (b.repr x i) := by
    apply Subtype.ext
    change eK.symm (algebraMap F₂ K₂ (eF (b.repr x i))) = algebraMap F₁ K₁ (b.repr x i)
    rw [← hc, eK.symm_apply_apply]
  rw [halg]

private theorem isGalois_mapIntermediateField {F₁ : Type u} {F₂ : Type v}
    [Field F₁] [Field F₂] [CharZero F₂]
    (eF : F₁ ≃+* F₂) (eK : AlgebraicClosure F₁ ≃+* AlgebraicClosure F₂)
    (hcomm : eK.toRingHom.comp (algebraMap F₁ (AlgebraicClosure F₁)) =
      (algebraMap F₂ (AlgebraicClosure F₂)).comp eF.toRingHom)
    (E : IntermediateField F₁ (AlgebraicClosure F₁)) [IsGalois F₁ E] :
    IsGalois F₂ ↥(mapIntermediateFieldOfRingEquiv eF eK hcomm E) := by
  let E₂ := mapIntermediateFieldOfRingEquiv eF eK hcomm E
  have hnorm_fix : E₂.fixingSubgroup.Normal := by
    refine ⟨fun σ hσ τ ⟨y, hy⟩ ↦ ?_⟩
    let τ₁ : Gal(AlgebraicClosure F₁/F₁) :=
      { toFun := fun z ↦ eK.symm (τ (eK z))
        invFun := fun z ↦ eK.symm (τ.symm (eK z))
        left_inv := fun z ↦ by simp
        right_inv := fun z ↦ by simp
        map_mul' := fun a b ↦ by simp
        map_add' := fun a b ↦ by simp
        commutes' := fun c ↦ by
          have hc := RingHom.congr_fun hcomm c
          simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe] at hc
          rw [hc, AlgEquiv.commutes, ← hc, eK.symm_apply_apply] }
    obtain ⟨x, hx, rfl⟩ := hy
    have hτ₁_inv : τ₁⁻¹ x ∈ E := by
      have h_normal : Normal F₁ E := inferInstance
      let rHom := AlgEquiv.restrictNormalHom E τ₁⁻¹
      have hcomm_r : (rHom ⟨x, hx⟩ : AlgebraicClosure F₁) = τ₁⁻¹ x :=
        τ₁⁻¹.restrictNormal_commutes E ⟨x, hx⟩
      rw [← hcomm_r]
      exact (rHom ⟨x, hx⟩).2
    have hτ_inv_mem : τ⁻¹ (eK x) ∈ E₂ := ⟨τ₁⁻¹ x, hτ₁_inv, by
      change eK (eK.symm (τ⁻¹ (eK x))) = τ⁻¹ (eK x)
      exact eK.apply_symm_apply _⟩
    have hσ_fix : σ (τ⁻¹ (eK x)) = τ⁻¹ (eK x) := hσ ⟨τ⁻¹ (eK x), hτ_inv_mem⟩
    change τ (σ (τ⁻¹ (eK x))) = eK x
    rw [hσ_fix]
    exact τ.apply_symm_apply (eK x)
  exact (InfiniteGalois.normal_iff_isGalois E₂).mp hnorm_fix

private theorem isUnramifiedIn_mapIntermediateField {F₁ : Type u} {F₂ : Type v}
    [Field F₁] [NumberField F₁] [Field F₂] [NumberField F₂]
    (eF : F₁ ≃+* F₂) (eK : AlgebraicClosure F₁ ≃+* AlgebraicClosure F₂)
    (hcomm : eK.toRingHom.comp (algebraMap F₁ (AlgebraicClosure F₁)) =
      (algebraMap F₂ (AlgebraicClosure F₂)).comp eF.toRingHom)
    (E : IntermediateField F₁ (AlgebraicClosure F₁)) [FiniteDimensional F₁ E]
    {v : HeightOneSpectrum (𝓞 F₁)}
    (hur : Algebra.IsUnramifiedIn (𝓞 E) v.asIdeal) :
    Algebra.IsUnramifiedIn (𝓞 ↥(mapIntermediateFieldOfRingEquiv eF eK hcomm E))
      (heightOneSpectrumEquivOfFieldEquiv eF v).asIdeal := by
  let E₂ := mapIntermediateFieldOfRingEquiv eF eK hcomm E
  have _ : FiniteDimensional F₂ E₂ := finiteDimensional_mapIntermediateField eF eK hcomm E
  have _ : NumberField E := NumberField.of_module_finite F₁ E
  have _ : NumberField E₂ := NumberField.of_module_finite F₂ E₂
  let eE : E ≃+* E₂ := mapIntermediateFieldRingEquiv eF eK hcomm E
  let eOE : 𝓞 E ≃+* 𝓞 E₂ := ringOfIntegersEquivOfFieldEquiv eE
  let eOF : 𝓞 F₁ ≃+* 𝓞 F₂ := ringOfIntegersEquivOfFieldEquiv eF
  intro Q hQp hQl
  have _ : Q.IsPrime := hQp
  have _ : Q.LiesOver (heightOneSpectrumEquivOfFieldEquiv eF v).asIdeal := hQl
  let P : Ideal (𝓞 E) := Ideal.comap eOE Q
  have _ : P.IsPrime := Q.comap_isPrime eOE
  have hcomm_int : ∀ r : 𝓞 F₁,
      eOE (algebraMap (𝓞 F₁) (𝓞 E) r) = algebraMap (𝓞 F₂) (𝓞 E₂) (eOF r) := fun r ↦ by
    apply RingOfIntegers.ext
    apply Subtype.ext
    change eK (algebraMap F₁ (AlgebraicClosure F₁) (r : F₁)) =
      algebraMap F₂ (AlgebraicClosure F₂) (eF (r : F₁))
    exact RingHom.congr_fun hcomm (r : F₁)
  have hP_lies : P.LiesOver v.asIdeal := ⟨by
    ext r
    change r ∈ v.asIdeal ↔ eOE (algebraMap (𝓞 F₁) (𝓞 E) r) ∈ Q
    rw [hcomm_int r, ← Ideal.mem_comap, ← Ideal.under_def, ← hQl.over]
    change r ∈ v.asIdeal ↔ eOF.symm (eOF r) ∈ v.asIdeal
    rw [eOF.symm_apply_apply]⟩
  have hUrP : Algebra.FormallyUnramified (𝓞 F₁) (Localization.AtPrime P) :=
    hur P inferInstance hP_lies
  have hmap_pc : P.primeCompl.map eOE.toMonoidHom = Q.primeCompl :=
    Ideal.map_primeCompl_comap_of_surjective eOE.toRingHom eOE.surjective Q
  let locEquiv : Localization.AtPrime P ≃+* Localization.AtPrime Q :=
    IsLocalization.ringEquivOfRingEquiv (Localization.AtPrime P) (Localization.AtPrime Q)
      eOE hmap_pc
  let algF₁Q : Algebra (𝓞 F₁) (Localization.AtPrime Q) :=
    ((algebraMap (𝓞 F₂) (Localization.AtPrime Q)).comp eOF.toRingHom).toAlgebra
  let _ : Algebra (𝓞 F₁) (Localization.AtPrime Q) := algF₁Q
  let algF₂F₁ : Algebra (𝓞 F₂) (𝓞 F₁) := eOF.symm.toRingHom.toAlgebra
  let _ : Algebra (𝓞 F₂) (𝓞 F₁) := algF₂F₁
  have _ : IsScalarTower (𝓞 F₂) (𝓞 F₁) (Localization.AtPrime Q) :=
    IsScalarTower.of_algebraMap_eq fun s ↦ by
      change algebraMap (𝓞 F₂) (Localization.AtPrime Q) s =
        algebraMap (𝓞 F₂) (Localization.AtPrime Q) (eOF (eOF.symm s))
      rw [eOF.apply_symm_apply]
  let algEqBase : 𝓞 F₂ ≃ₐ[𝓞 F₂] 𝓞 F₁ :=
    { eOF.symm with commutes' := fun _ ↦ rfl }
  have _ : Algebra.FormallyUnramified (𝓞 F₂) (𝓞 F₁) :=
    (Algebra.FormallyUnramified.iff_of_equiv algEqBase).mp inferInstance
  let algEqLoc : Localization.AtPrime P ≃ₐ[𝓞 F₁] Localization.AtPrime Q :=
    { locEquiv with
      commutes' := fun r ↦ by
        change locEquiv (algebraMap (𝓞 E) (Localization.AtPrime P) (algebraMap (𝓞 F₁) (𝓞 E) r)) =
          algebraMap (𝓞 E₂) (Localization.AtPrime Q) (algebraMap (𝓞 F₂) (𝓞 E₂) (eOF r))
        dsimp only [locEquiv]
        rw [IsLocalization.ringEquivOfRingEquiv_eq, hcomm_int r] }
  have _ : Algebra.FormallyUnramified (𝓞 F₁) (Localization.AtPrime Q) :=
    (Algebra.FormallyUnramified.iff_of_equiv algEqLoc).mp hUrP
  exact Algebra.FormallyUnramified.comp (𝓞 F₂) (𝓞 F₁) (Localization.AtPrime Q)

/-- Ring isomorphism between algebraic closures induced by `e : F₁ ≃+* F₂`. -/
@[expose]
def algClosureRingEquivOfFieldEquiv {F₁ : Type u} {F₂ : Type v} [Field F₁] [Field F₂]
    (e : F₁ ≃+* F₂) : AlgebraicClosure F₁ ≃+* AlgebraicClosure F₂ :=
  IsAlgClosure.equivOfEquiv (AlgebraicClosure F₁) (AlgebraicClosure F₂) e

theorem algClosureRingEquiv_comp_algebraMap {F₁ : Type u} {F₂ : Type v} [Field F₁] [Field F₂]
    (e : F₁ ≃+* F₂) :
    (algClosureRingEquivOfFieldEquiv e).toRingHom.comp (algebraMap F₁ (AlgebraicClosure F₁)) =
      (algebraMap F₂ (AlgebraicClosure F₂)).comp e.toRingHom :=
  IsAlgClosure.equivOfEquiv_comp_algebraMap (AlgebraicClosure F₁) (AlgebraicClosure F₂) e

private theorem mapIntermediateField_sSup_unramifiedGenSet {F₁ : Type u} {F₂ : Type v}
    [Field F₁] [NumberField F₁] [Field F₂] [NumberField F₂]
    (e : F₁ ≃+* F₂) (S₁ : Set (HeightOneSpectrum (𝓞 F₁))) :
    mapIntermediateFieldOfRingEquiv e (algClosureRingEquivOfFieldEquiv e)
        (algClosureRingEquiv_comp_algebraMap e) (sSup (unramifiedGenSet F₁ S₁)) =
      sSup (unramifiedGenSet F₂ (heightOneSpectrumEquivOfFieldEquiv e '' S₁)) := by
  let eK := algClosureRingEquivOfFieldEquiv e
  let hcomm := algClosureRingEquiv_comp_algebraMap e
  let S₂ := heightOneSpectrumEquivOfFieldEquiv e '' S₁
  have hcomm_symm : eK.symm.toRingHom.comp (algebraMap F₂ (AlgebraicClosure F₂)) =
      (algebraMap F₁ (AlgebraicClosure F₁)).comp e.symm.toRingHom := by
    ext c
    have hc := RingHom.congr_fun hcomm (e.symm c)
    simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe] at hc ⊢
    exact eK.injective (by rw [eK.apply_symm_apply, hc, e.apply_symm_apply])
  apply le_antisymm
  · rintro y ⟨x, hx, hy⟩
    subst hy
    let M₂ := sSup (unramifiedGenSet F₂ S₂)
    let M₁' := mapIntermediateFieldOfRingEquiv e.symm eK.symm hcomm_symm M₂
    suffices hle : sSup (unramifiedGenSet F₁ S₁) ≤ M₁' by
      obtain ⟨z, hz, hzx⟩ := hle hx
      have hzeK : z = eK x := eK.symm.injective (by rw [hzx, eK.symm_apply_apply])
      rwa [← hzeK]
    refine sSup_le fun E ⟨hfd, hgal, hur⟩ ↦ ?_
    have _ := hfd
    have _ := hgal
    let E₂ := mapIntermediateFieldOfRingEquiv e eK hcomm E
    have hE₂_mem : E₂ ∈ unramifiedGenSet F₂ S₂ := by
      refine ⟨finiteDimensional_mapIntermediateField e eK hcomm E,
        isGalois_mapIntermediateField e eK hcomm E, fun w hw ↦ ?_⟩
      let v := (heightOneSpectrumEquivOfFieldEquiv e).symm w
      have hv_not : v ∉ S₁ := fun hv ↦ hw ⟨v, hv,
        (heightOneSpectrumEquivOfFieldEquiv e).apply_symm_apply w⟩
      have hur_v := isUnramifiedIn_mapIntermediateField e eK hcomm E (hur v hv_not)
      rwa [(heightOneSpectrumEquivOfFieldEquiv e).apply_symm_apply w] at hur_v
    have hE₂_le : E₂ ≤ M₂ := le_sSup hE₂_mem
    intro a ha
    exact ⟨eK a, hE₂_le ⟨a, ha, rfl⟩, eK.symm_apply_apply a⟩
  · refine sSup_le fun E₂ ⟨hfd₂, hgal₂, hur₂⟩ ↦ ?_
    have _ := hfd₂
    have _ := hgal₂
    let E₁ := mapIntermediateFieldOfRingEquiv e.symm eK.symm hcomm_symm E₂
    have hE₁_mem : E₁ ∈ unramifiedGenSet F₁ S₁ := by
      refine ⟨finiteDimensional_mapIntermediateField e.symm eK.symm hcomm_symm E₂,
        isGalois_mapIntermediateField e.symm eK.symm hcomm_symm E₂, fun v hv ↦ ?_⟩
      let w := heightOneSpectrumEquivOfFieldEquiv e v
      have hw_not : w ∉ S₂ := fun ⟨v', hv', hvv'⟩ ↦
        hv ((heightOneSpectrumEquivOfFieldEquiv e).injective hvv' ▸ hv')
      have hur_w := isUnramifiedIn_mapIntermediateField e.symm eK.symm hcomm_symm E₂
        (hur₂ w hw_not)
      have heq_id : (heightOneSpectrumEquivOfFieldEquiv e.symm w).asIdeal = v.asIdeal := by
        ext r
        change (ringOfIntegersEquivOfFieldEquiv e).symm
          ((ringOfIntegersEquivOfFieldEquiv e.symm).symm r) ∈ v.asIdeal ↔ r ∈ v.asIdeal
        have hid : (ringOfIntegersEquivOfFieldEquiv e).symm
            ((ringOfIntegersEquivOfFieldEquiv e.symm).symm r) = r :=
          RingOfIntegers.ext (e.symm_apply_apply r.1)
        rw [hid]
      rwa [heq_id] at hur_w
    have hE₁_le : E₁ ≤ sSup (unramifiedGenSet F₁ S₁) := le_sSup hE₁_mem
    intro y hy
    exact ⟨eK.symm y, hE₁_le ⟨y, hy, rfl⟩, eK.apply_symm_apply y⟩

/-- Ring isomorphism between maximal `S`-ramified extensions induced by `e : F₁ ≃+* F₂`. -/
def sSupRingEquivOfFieldEquiv {F₁ : Type u} {F₂ : Type v}
    [Field F₁] [NumberField F₁] [Field F₂] [NumberField F₂]
    (e : F₁ ≃+* F₂) (S₁ : Set (HeightOneSpectrum (𝓞 F₁))) :
    ↥(sSup (unramifiedGenSet F₁ S₁)) ≃+*
      ↥(sSup (unramifiedGenSet F₂ (heightOneSpectrumEquivOfFieldEquiv e '' S₁))) :=
  (mapIntermediateFieldRingEquiv e (algClosureRingEquivOfFieldEquiv e)
    (algClosureRingEquiv_comp_algebraMap e) (sSup (unramifiedGenSet F₁ S₁))).trans
    (IntermediateField.equivOfEq (mapIntermediateField_sSup_unramifiedGenSet e S₁)).toRingEquiv

/-- Coercion to `AlgebraicClosure F₂` of `sSupRingEquivOfFieldEquiv e S₁ x`. -/
@[scoped simp]
theorem coe_sSupRingEquivOfFieldEquiv {F₁ : Type u} {F₂ : Type v}
    [Field F₁] [NumberField F₁] [Field F₂] [NumberField F₂]
    (e : F₁ ≃+* F₂) (S₁ : Set (HeightOneSpectrum (𝓞 F₁)))
    (x : ↥(sSup (unramifiedGenSet F₁ S₁))) :
    ((sSupRingEquivOfFieldEquiv e S₁ x :
        ↥(sSup (unramifiedGenSet F₂ (heightOneSpectrumEquivOfFieldEquiv e '' S₁)))) :
      AlgebraicClosure F₂) =
      algClosureRingEquivOfFieldEquiv e (x : AlgebraicClosure F₁) := by
  rfl

private lemma galConj_continuous {A₁ B₁ : Type*} {A₂ B₂ : Type*}
    [Field A₁] [Field A₂] [Field B₁] [Field B₂] [Algebra A₁ B₁] [Algebra A₂ B₂]
    (fA : A₁ ≃+* A₂) (fB : B₁ ≃+* B₂)
    (hc : ∀ c : A₁, fB (algebraMap A₁ B₁ c) = algebraMap A₂ B₂ (fA c))
    (φ : Gal(B₁/A₁) →* Gal(B₂/A₂))
    (hφ : ∀ σ y, φ σ y = fB (σ (fB.symm y))) : Continuous φ := by
  refine continuous_of_continuousAt_one φ (continuousAt_def.mpr ?_)
  rw [map_one]
  intro V hV
  obtain ⟨L₂, hfd₂, hL₂V⟩ := (krullTopology_mem_nhds_one_iff A₂ B₂ V).mp hV
  have _ := hfd₂
  have hc_sym : fB.symm.toRingHom.comp (algebraMap A₂ B₂) =
      (algebraMap A₁ B₁).comp fA.symm.toRingHom := RingHom.ext fun c ↦
    fB.injective (by
      simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
        fB.apply_symm_apply, hc, fA.apply_symm_apply])
  let L₁ := mapIntermediateFieldOfRingEquiv fA.symm fB.symm hc_sym L₂
  have _ : FiniteDimensional A₁ L₁ :=
    finiteDimensional_mapIntermediateField fA.symm fB.symm hc_sym L₂
  have hnhds₁ : (L₁.fixingSubgroup : Set Gal(B₁/A₁)) ∈ 𝓝 (1 : Gal(B₁/A₁)) :=
    (krullTopology_mem_nhds_one_iff A₁ B₁ _).mpr ⟨L₁, inferInstance, Set.Subset.rfl⟩
  refine Filter.mem_of_superset hnhds₁ fun σ hσ ↦ hL₂V fun ⟨y, hy⟩ ↦ ?_
  have hmem₁ : fB.symm y ∈ L₁ := ⟨y, hy, rfl⟩
  have hfix₁ : σ (fB.symm y) = fB.symm y := hσ ⟨fB.symm y, hmem₁⟩
  change φ σ y = y
  rw [hφ σ y, hfix₁, fB.apply_symm_apply]

private def conjAlgEquivOfRingEquivs {F₁ F₂ M₁ M₂ : Type*}
    [Field F₁] [Field F₂] [Field M₁] [Field M₂] [Algebra F₁ M₁] [Algebra F₂ M₂]
    (eF : F₁ ≃+* F₂) (eM : M₁ ≃+* M₂)
    (hcomm : ∀ c : F₁, eM (algebraMap F₁ M₁ c) = algebraMap F₂ M₂ (eF c))
    (hcomm_symm : ∀ c : F₂, eM.symm (algebraMap F₂ M₂ c) = algebraMap F₁ M₁ (eF.symm c))
    (σ : Gal(M₁/F₁)) : Gal(M₂/F₂) where
  toRingEquiv := eM.symm.trans (σ.toRingEquiv.trans eM)
  commutes' c := by
    change eM (σ (eM.symm (algebraMap F₂ M₂ c))) = algebraMap F₂ M₂ c
    rw [hcomm_symm, AlgEquiv.commutes, hcomm, eF.apply_symm_apply]

private def galConjOfRingEquivs {F₁ : Type u} {F₂ : Type v} {M₁ : Type u} {M₂ : Type v}
    [Field F₁] [Field F₂] [Field M₁] [Field M₂] [Algebra F₁ M₁] [Algebra F₂ M₂]
    (eF : F₁ ≃+* F₂) (eM : M₁ ≃+* M₂)
    (hcomm : ∀ c : F₁, eM (algebraMap F₁ M₁ c) = algebraMap F₂ M₂ (eF c)) :
    Gal(M₁/F₁) ≃ₜ* Gal(M₂/F₂) := by
  have hcomm_symm : ∀ c : F₂, eM.symm (algebraMap F₂ M₂ c) = algebraMap F₁ M₁ (eF.symm c) :=
    fun c ↦ eM.injective (by rw [eM.apply_symm_apply, hcomm, eF.apply_symm_apply])
  let mulEq : Gal(M₁/F₁) ≃* Gal(M₂/F₂) :=
    { toFun := conjAlgEquivOfRingEquivs eF eM hcomm hcomm_symm
      invFun := conjAlgEquivOfRingEquivs eF.symm eM.symm hcomm_symm hcomm
      left_inv := fun σ ↦ AlgEquiv.ext fun x ↦ by
        change eM.symm (eM (σ (eM.symm (eM x)))) = σ x
        simp
      right_inv := fun τ ↦ AlgEquiv.ext fun y ↦ by
        change eM (eM.symm (τ (eM (eM.symm y)))) = τ y
        simp
      map_mul' := fun σ₁ σ₂ ↦ AlgEquiv.ext fun y ↦ by
        change eM (σ₁ (σ₂ (eM.symm y))) = eM (σ₁ (eM.symm (eM (σ₂ (eM.symm y)))))
        rw [eM.symm_apply_apply] }
  exact
    { mulEq with
      continuous_toFun := galConj_continuous eF eM hcomm mulEq.toMonoidHom fun _ _ ↦ rfl
      continuous_invFun := galConj_continuous eF.symm eM.symm hcomm_symm mulEq.symm.toMonoidHom
        fun _ _ ↦ rfl }

/-- Topological Galois group isomorphism between maximal `S`-ramified Galois groups induced by
`e : F₁ ≃+* F₂`. -/
def unramifiedGalEquivOfFieldEquiv {F₁ : Type u} {F₂ : Type v}
    [Field F₁] [NumberField F₁] [Field F₂] [NumberField F₂]
    (e : F₁ ≃+* F₂) (S₁ : Set (HeightOneSpectrum (𝓞 F₁))) :
    Gal(↥(sSup (unramifiedGenSet F₁ S₁))/F₁) ≃ₜ*
      Gal(↥(sSup (unramifiedGenSet F₂ (heightOneSpectrumEquivOfFieldEquiv e '' S₁)))/F₂) :=
  galConjOfRingEquivs e (sSupRingEquivOfFieldEquiv e S₁) fun c ↦ Subtype.ext <|
    RingHom.congr_fun (algClosureRingEquiv_comp_algebraMap e) c

private lemma localCyclotomicCharacter_eq_of_ringConj {ℓ : ℕ} [hℓ : Fact ℓ.Prime]
    {K₁ : Type*} {K₂ : Type*} [Field K₁] [NumberField K₁] [Field K₂] [NumberField K₂]
    (eK : AlgebraicClosure K₁ ≃+* AlgebraicClosure K₂)
    (σ₁ : Field.absoluteGaloisGroup K₁) (σ₂ : Field.absoluteGaloisGroup K₂)
    (hconj : ∀ z : AlgebraicClosure K₂, σ₂.toRingEquiv z = eK (σ₁.toRingEquiv (eK.symm z))) :
    localCyclotomicCharacter ℓ K₂ σ₂ = localCyclotomicCharacter ℓ K₁ σ₁ := by
  ext1
  apply PadicInt.ext_of_toZModPow.mp
  intro n
  rcases eq_or_ne n 0 with rfl | hn0
  · have _ : Subsingleton (ZMod (ℓ ^ 0)) := by
      rw [pow_zero]
      infer_instance
    exact Subsingleton.elim _ _
  have _ : Fact (1 < ℓ ^ n) := ⟨one_lt_pow₀ hℓ.out.one_lt hn0⟩
  rw [localCyclotomicCharacter_apply, localCyclotomicCharacter_apply,
    cyclotomicCharacter.toZModPow, cyclotomicCharacter.toZModPow]
  symm
  apply modularCyclotomicCharacter.unique
  intro t ht
  have ht_pow : (t : AlgebraicClosure K₂) ^ (ℓ ^ n) = 1 := by
    simpa using congrArg Units.val ((mem_rootsOfUnity _ _).mp ht)
  let t₁ : rootsOfUnity (ℓ ^ n) (AlgebraicClosure K₁) :=
    rootsOfUnity.mkOfPowEq (eK.symm (t : AlgebraicClosure K₂)) (by rw [← map_pow, ht_pow, map_one])
  have hspec := modularCyclotomicCharacter.spec (AlgebraicClosure K₁)
    (HasEnoughRootsOfUnity.natCard_rootsOfUnity (AlgebraicClosure K₁) (ℓ ^ n))
    σ₁.toRingEquiv t₁.2
  rw [hconj (t : AlgebraicClosure K₂)]
  change eK (σ₁.toRingEquiv t₁.1) = _
  rw [hspec, map_pow]
  change (eK (eK.symm (t : AlgebraicClosure K₂))) ^ _ = _
  rw [eK.apply_symm_apply]

/-- `unramifiedGalEquivOfFieldEquiv` intertwines `sSupCyclotomicChar`. -/
theorem sSupCyclotomicChar_unramifiedGalEquiv {ℓ : ℕ} [Fact ℓ.Prime]
    {F₁ : Type u} {F₂ : Type v} [Field F₁] [NumberField F₁] [Field F₂] [NumberField F₂]
    (e : F₁ ≃+* F₂) (S₁ : Set (HeightOneSpectrum (𝓞 F₁)))
    (hSℓ₁ : primeDivisorsSet F₁ ℓ ⊆ S₁)
    (g : Gal(↥(sSup (unramifiedGenSet F₁ S₁))/F₁)) :
    sSupCyclotomicChar ℓ F₂ (heightOneSpectrumEquivOfFieldEquiv e '' S₁)
        (primeDivisorsSet_subset_image_of_subset e hSℓ₁)
        (unramifiedGalEquivOfFieldEquiv e S₁ g) =
      sSupCyclotomicChar ℓ F₁ S₁ hSℓ₁ g := by
  let hSℓ₂ := primeDivisorsSet_subset_image_of_subset e hSℓ₁
  obtain ⟨σ₁G, rfl⟩ := AlgEquiv.restrictNormalHom_surjective (AlgebraicClosure F₁) g
  let σ₁ : Field.absoluteGaloisGroup F₁ := σ₁G
  let eK := algClosureRingEquivOfFieldEquiv e
  let hcomm := algClosureRingEquiv_comp_algebraMap e
  let σ₂G : Gal(AlgebraicClosure F₂/F₂) :=
    galConjOfRingEquivs e eK (fun c ↦ RingHom.congr_fun hcomm c) σ₁G
  let σ₂ : Field.absoluteGaloisGroup F₂ := σ₂G
  have hres : unramifiedGalEquivOfFieldEquiv e S₁
      (AlgEquiv.restrictNormalHom ↥(sSup (unramifiedGenSet F₁ S₁)) σ₁G) =
      AlgEquiv.restrictNormalHom
        ↥(sSup (unramifiedGenSet F₂ (heightOneSpectrumEquivOfFieldEquiv e '' S₁))) σ₂G := by
    ext ⟨y, hy⟩
    have hval : ((unramifiedGalEquivOfFieldEquiv e S₁
        (AlgEquiv.restrictNormalHom ↥(sSup (unramifiedGenSet F₁ S₁)) σ₁G) ⟨y, hy⟩ :
          ↥(sSup (unramifiedGenSet F₂ _))) : AlgebraicClosure F₂) =
        eK ((AlgEquiv.restrictNormalHom ↥(sSup (unramifiedGenSet F₁ S₁)) σ₁G
          ((sSupRingEquivOfFieldEquiv e S₁).symm ⟨y, hy⟩) :
            ↥(sSup (unramifiedGenSet F₁ S₁))) : AlgebraicClosure F₁) := by
      unfold unramifiedGalEquivOfFieldEquiv sSupRingEquivOfFieldEquiv galConjOfRingEquivs
      rfl
    have hc₁ : ((AlgEquiv.restrictNormalHom ↥(sSup (unramifiedGenSet F₁ S₁)) σ₁G
        ((sSupRingEquivOfFieldEquiv e S₁).symm ⟨y, hy⟩) :
          ↥(sSup (unramifiedGenSet F₁ S₁))) : AlgebraicClosure F₁) =
        σ₁G (((sSupRingEquivOfFieldEquiv e S₁).symm ⟨y, hy⟩ :
          ↥(sSup (unramifiedGenSet F₁ S₁))) : AlgebraicClosure F₁) :=
      σ₁G.restrictNormal_commutes ↥(sSup (unramifiedGenSet F₁ S₁)) _
    have hc₂ : ((AlgEquiv.restrictNormalHom
        ↥(sSup (unramifiedGenSet F₂ (heightOneSpectrumEquivOfFieldEquiv e '' S₁))) σ₂G
        ⟨y, hy⟩ : ↥(sSup (unramifiedGenSet F₂ _))) : AlgebraicClosure F₂) = σ₂G y :=
      σ₂G.restrictNormal_commutes
        ↥(sSup (unramifiedGenSet F₂ (heightOneSpectrumEquivOfFieldEquiv e '' S₁))) ⟨y, hy⟩
    rw [hval, hc₁, hc₂]
    unfold sSupRingEquivOfFieldEquiv mapIntermediateFieldRingEquiv
    rfl
  rw [hres, sSupCyclotomicChar_restrictNormal ℓ F₂ _ hSℓ₂ σ₂,
    sSupCyclotomicChar_restrictNormal ℓ F₁ S₁ hSℓ₁ σ₁]
  exact localCyclotomicCharacter_eq_of_ringConj eK σ₁ σ₂ fun _ ↦ rfl

/-- Degree-`2` `PadicTateLine` cohomology equivalence across `e : F₁ ≃+* F₂`. -/
@[expose]
def h2PadicLineEquivOfFieldEquiv {ℓ : ℕ} [Fact ℓ.Prime] {F₁ : Type u} {F₂ : Type v}
    [Field F₁] [NumberField F₁] [Field F₂] [NumberField F₂]
    (e : F₁ ≃+* F₂) (S₁ : Set (HeightOneSpectrum (𝓞 F₁)))
    (hSℓ₁ : primeDivisorsSet F₁ ℓ ⊆ S₁) (r : ℤ) :
    H2 Gal(↥(sSup (unramifiedGenSet F₁ S₁))/F₁)
        (PadicTateLine (sSupCyclotomicChar ℓ F₁ S₁ hSℓ₁) r) ≃+
      H2 Gal(↥(sSup (unramifiedGenSet F₂ (heightOneSpectrumEquivOfFieldEquiv e '' S₁)))/F₂)
        (PadicTateLine
          (sSupCyclotomicChar ℓ F₂ (heightOneSpectrumEquivOfFieldEquiv e '' S₁)
            (primeDivisorsSet_subset_image_of_subset e hSℓ₁)) r) := by
  let hSℓ₂ := primeDivisorsSet_subset_image_of_subset e hSℓ₁
  refine explicitMap2Equiv _ _ _ _ (unramifiedGalEquivOfFieldEquiv e S₁).symm
    { toFun := fun x ↦ ⟨x.val⟩
      invFun := fun y ↦ ⟨y.val⟩
      left_inv := fun _ ↦ PadicTateLine.ext rfl
      right_inv := fun _ ↦ PadicTateLine.ext rfl
      map_add' := fun _ _ ↦ PadicTateLine.ext rfl }
    (continuous_induced_rng.mpr continuous_induced_dom)
    (continuous_induced_rng.mpr continuous_induced_dom) fun g₂ x ↦ ?_
  apply PadicTateLine.ext
  change ((charPow (sSupCyclotomicChar ℓ F₁ S₁ hSℓ₁) r
      ((unramifiedGalEquivOfFieldEquiv e S₁).symm g₂) : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) * x.val =
    ((charPow (sSupCyclotomicChar ℓ F₂ _ hSℓ₂) r g₂ : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) * x.val
  rw [charPow_apply, charPow_apply,
    ← sSupCyclotomicChar_unramifiedGalEquiv e S₁ hSℓ₁
      ((unramifiedGalEquivOfFieldEquiv e S₁).symm g₂),
    (unramifiedGalEquivOfFieldEquiv e S₁).apply_symm_apply]

/-- Cocycle-level evaluation of `h2PadicLineEquivOfFieldEquiv`. -/
theorem exists_rep_h2PadicLineEquivOfFieldEquiv_mk {ℓ : ℕ} [Fact ℓ.Prime]
    {F₁ : Type u} {F₂ : Type v} [Field F₁] [NumberField F₁] [Field F₂] [NumberField F₂]
    (e : F₁ ≃+* F₂) (S₁ : Set (HeightOneSpectrum (𝓞 F₁)))
    (hSℓ₁ : primeDivisorsSet F₁ ℓ ⊆ S₁) (r : ℤ)
    (c₁ : Z2 Gal(↥(sSup (unramifiedGenSet F₁ S₁))/F₁)
      (PadicTateLine (sSupCyclotomicChar ℓ F₁ S₁ hSℓ₁) r)) :
    ∃ c₂ : Z2 Gal(↥(sSup (unramifiedGenSet F₂ (heightOneSpectrumEquivOfFieldEquiv e '' S₁)))/F₂)
        (PadicTateLine (sSupCyclotomicChar ℓ F₂ (heightOneSpectrumEquivOfFieldEquiv e '' S₁)
          (primeDivisorsSet_subset_image_of_subset e hSℓ₁)) r),
      h2PadicLineEquivOfFieldEquiv e S₁ hSℓ₁ r (c₁ : H2 _ _) = (c₂ : H2 _ _) ∧
      ∀ g h, (c₂.1 (g, h)).val =
        (c₁.1 ((unramifiedGalEquivOfFieldEquiv e S₁).symm g,
          (unramifiedGalEquivOfFieldEquiv e S₁).symm h)).val := by
  refine ⟨_, (explicitMap2Equiv_apply _ _ _ _ _ _ _ _ _ _).trans
    (explicitMap2_mk _ _ _ _ _ _ _ _ _), fun g h ↦ ?_⟩
  exact congrArg PadicTateLine.val (cocyclesMap2_apply _ _ _
    (PadicTateLine (sSupCyclotomicChar ℓ F₂ (heightOneSpectrumEquivOfFieldEquiv e '' S₁)
      (primeDivisorsSet_subset_image_of_subset e hSℓ₁)) r)
    (unramifiedGalEquivOfFieldEquiv e S₁).symm _ _ _ c₁ g h)

/-- Degree-`2` `DivisibleTateTwist` cohomology equivalence across `e : F₁ ≃+* F₂`. -/
@[expose]
def h2DivisibleEquivOfFieldEquiv {ℓ : ℕ} [Fact ℓ.Prime] {F₁ : Type u} {F₂ : Type v}
    [Field F₁] [NumberField F₁] [Field F₂] [NumberField F₂]
    (e : F₁ ≃+* F₂) (S₁ : Set (HeightOneSpectrum (𝓞 F₁)))
    (hSℓ₁ : primeDivisorsSet F₁ ℓ ⊆ S₁) (r : ℤ) :
    H2 Gal(↥(sSup (unramifiedGenSet F₁ S₁))/F₁)
        (DivisibleTateTwist (sSupCyclotomicChar ℓ F₁ S₁ hSℓ₁) r) ≃+
      H2 Gal(↥(sSup (unramifiedGenSet F₂ (heightOneSpectrumEquivOfFieldEquiv e '' S₁)))/F₂)
        (DivisibleTateTwist
          (sSupCyclotomicChar ℓ F₂ (heightOneSpectrumEquivOfFieldEquiv e '' S₁)
            (primeDivisorsSet_subset_image_of_subset e hSℓ₁)) r) := by
  let hSℓ₂ := primeDivisorsSet_subset_image_of_subset e hSℓ₁
  refine explicitMap2Equiv _ _ _ _ (unramifiedGalEquivOfFieldEquiv e S₁).symm
    { toFun := fun x ↦ ⟨x.val⟩
      invFun := fun y ↦ ⟨y.val⟩
      left_inv := fun _ ↦ DivisibleTateTwist.ext rfl
      right_inv := fun _ ↦ DivisibleTateTwist.ext rfl
      map_add' := fun _ _ ↦ DivisibleTateTwist.ext rfl }
    continuous_of_discreteTopology continuous_of_discreteTopology fun g₂ x ↦ ?_
  apply DivisibleTateTwist.ext
  change ((charPow (sSupCyclotomicChar ℓ F₁ S₁ hSℓ₁) r
      ((unramifiedGalEquivOfFieldEquiv e S₁).symm g₂) : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) • x.val =
    ((charPow (sSupCyclotomicChar ℓ F₂ _ hSℓ₂) r g₂ : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) • x.val
  rw [charPow_apply, charPow_apply,
    ← sSupCyclotomicChar_unramifiedGalEquiv e S₁ hSℓ₁
      ((unramifiedGalEquivOfFieldEquiv e S₁).symm g₂),
    (unramifiedGalEquivOfFieldEquiv e S₁).apply_symm_apply]

/-- Cocycle-level evaluation of `h2DivisibleEquivOfFieldEquiv`. -/
theorem exists_rep_h2DivisibleEquivOfFieldEquiv_mk {ℓ : ℕ} [Fact ℓ.Prime]
    {F₁ : Type u} {F₂ : Type v} [Field F₁] [NumberField F₁] [Field F₂] [NumberField F₂]
    (e : F₁ ≃+* F₂) (S₁ : Set (HeightOneSpectrum (𝓞 F₁)))
    (hSℓ₁ : primeDivisorsSet F₁ ℓ ⊆ S₁) (r : ℤ)
    (c₁ : Z2 Gal(↥(sSup (unramifiedGenSet F₁ S₁))/F₁)
      (DivisibleTateTwist (sSupCyclotomicChar ℓ F₁ S₁ hSℓ₁) r)) :
    ∃ c₂ : Z2 Gal(↥(sSup (unramifiedGenSet F₂ (heightOneSpectrumEquivOfFieldEquiv e '' S₁)))/F₂)
        (DivisibleTateTwist (sSupCyclotomicChar ℓ F₂ (heightOneSpectrumEquivOfFieldEquiv e '' S₁)
          (primeDivisorsSet_subset_image_of_subset e hSℓ₁)) r),
      h2DivisibleEquivOfFieldEquiv e S₁ hSℓ₁ r (c₁ : H2 _ _) = (c₂ : H2 _ _) ∧
      ∀ g h, (c₂.1 (g, h)).val =
        (c₁.1 ((unramifiedGalEquivOfFieldEquiv e S₁).symm g,
          (unramifiedGalEquivOfFieldEquiv e S₁).symm h)).val := by
  refine ⟨_, (explicitMap2Equiv_apply _ _ _ _ _ _ _ _ _ _).trans
    (explicitMap2_mk _ _ _ _ _ _ _ _ _), fun g h ↦ ?_⟩
  exact congrArg DivisibleTateTwist.val (cocyclesMap2_apply _ _ _
    (DivisibleTateTwist (sSupCyclotomicChar ℓ F₂ (heightOneSpectrumEquivOfFieldEquiv e '' S₁)
      (primeDivisorsSet_subset_image_of_subset e hSℓ₁)) r)
    (unramifiedGalEquivOfFieldEquiv e S₁).symm _ _ _ c₁ g h)

private def modPowAddEquiv {ℓ : ℕ} [Fact ℓ.Prime] {G₁ : Type*} {G₂ : Type*}
    [Group G₁] [TopologicalSpace G₁] [Group G₂] [TopologicalSpace G₂]
    (χ₁ : G₁ →ₜ* ℤ_[ℓ]ˣ) (χ₂ : G₂ →ₜ* ℤ_[ℓ]ˣ) (r : ℤ) (n : ℕ) :
    ModPowTateTwist χ₁ r n ≃+ ModPowTateTwist χ₂ r n where
  toFun x := ⟨x.val⟩
  invFun y := ⟨y.val⟩
  left_inv _ := ModPowTateTwist.ext rfl
  right_inv _ := ModPowTateTwist.ext rfl
  map_add' _ _ := ModPowTateTwist.ext rfl

private lemma modPowAddEquiv_smul {ℓ : ℕ} [Fact ℓ.Prime] {G₁ : Type*} {G₂ : Type*}
    [Group G₁] [TopologicalSpace G₁] [Group G₂] [TopologicalSpace G₂]
    {χ₁ : G₁ →ₜ* ℤ_[ℓ]ˣ} {χ₂ : G₂ →ₜ* ℤ_[ℓ]ˣ} (φ : G₂ →* G₁)
    (hχ : ∀ g₂ : G₂, χ₁ (φ g₂) = χ₂ g₂) (r : ℤ) (n : ℕ) (g₂ : G₂)
    (x : ModPowTateTwist χ₁ r n) :
    modPowAddEquiv χ₁ χ₂ r n (φ g₂ • x) = g₂ • modPowAddEquiv χ₁ χ₂ r n x := by
  apply ModPowTateTwist.ext
  change (φ g₂ • x).val = (g₂ • modPowAddEquiv χ₁ χ₂ r n x).val
  rw [ModPowTateTwist.val_smul, ModPowTateTwist.val_smul, charScalar_apply, charScalar_apply,
    charPow_apply, charPow_apply, hχ g₂]
  rfl

/-- Degree-`2` `ModPowTateTwist` cohomology equivalence across `e : F₁ ≃+* F₂`. -/
def h2ModPowEquivOfFieldEquiv {ℓ : ℕ} [Fact ℓ.Prime] {F₁ : Type u} {F₂ : Type v}
    [Field F₁] [NumberField F₁] [Field F₂] [NumberField F₂]
    (e : F₁ ≃+* F₂) (S₁ : Set (HeightOneSpectrum (𝓞 F₁)))
    (hSℓ₁ : primeDivisorsSet F₁ ℓ ⊆ S₁) (r : ℤ) (n : ℕ) :
    H2 Gal(↥(sSup (unramifiedGenSet F₁ S₁))/F₁)
        (ModPowTateTwist (sSupCyclotomicChar ℓ F₁ S₁ hSℓ₁) r n) ≃+
      H2 Gal(↥(sSup (unramifiedGenSet F₂ (heightOneSpectrumEquivOfFieldEquiv e '' S₁)))/F₂)
        (ModPowTateTwist
          (sSupCyclotomicChar ℓ F₂ (heightOneSpectrumEquivOfFieldEquiv e '' S₁)
            (primeDivisorsSet_subset_image_of_subset e hSℓ₁)) r n) :=
  explicitMap2Equiv _ _ _ _ (unramifiedGalEquivOfFieldEquiv e S₁).symm
    (modPowAddEquiv _ _ r n) continuous_of_discreteTopology continuous_of_discreteTopology
    (modPowAddEquiv_smul (unramifiedGalEquivOfFieldEquiv e S₁).symm.toMonoidHom
      (fun g₂ ↦ (sSupCyclotomicChar_unramifiedGalEquiv e S₁ hSℓ₁
        ((unramifiedGalEquivOfFieldEquiv e S₁).symm g₂)).symm.trans
        (by rw [(unramifiedGalEquivOfFieldEquiv e S₁).apply_symm_apply])) r n)

/-- Cocycle-level evaluation of `h2ModPowEquivOfFieldEquiv`. -/
theorem exists_rep_h2ModPowEquivOfFieldEquiv_mk {ℓ : ℕ} [Fact ℓ.Prime]
    {F₁ : Type u} {F₂ : Type v} [Field F₁] [NumberField F₁] [Field F₂] [NumberField F₂]
    (e : F₁ ≃+* F₂) (S₁ : Set (HeightOneSpectrum (𝓞 F₁)))
    (hSℓ₁ : primeDivisorsSet F₁ ℓ ⊆ S₁) (r : ℤ) (n : ℕ)
    (c₁ : Z2 Gal(↥(sSup (unramifiedGenSet F₁ S₁))/F₁)
      (ModPowTateTwist (sSupCyclotomicChar ℓ F₁ S₁ hSℓ₁) r n)) :
    ∃ c₂ : Z2 Gal(↥(sSup (unramifiedGenSet F₂ (heightOneSpectrumEquivOfFieldEquiv e '' S₁)))/F₂)
        (ModPowTateTwist (sSupCyclotomicChar ℓ F₂ (heightOneSpectrumEquivOfFieldEquiv e '' S₁)
          (primeDivisorsSet_subset_image_of_subset e hSℓ₁)) r n),
      h2ModPowEquivOfFieldEquiv e S₁ hSℓ₁ r n (c₁ : H2 _ _) = (c₂ : H2 _ _) ∧
      ∀ g h, (c₂.1 (g, h)).val =
        (c₁.1 ((unramifiedGalEquivOfFieldEquiv e S₁).symm g,
          (unramifiedGalEquivOfFieldEquiv e S₁).symm h)).val := by
  refine ⟨_, (explicitMap2Equiv_apply _ _ _ _ _ _ _ _ _ _).trans
    (explicitMap2_mk _ _ _ _ _ _ _ _ _), fun g h ↦ ?_⟩
  exact congrArg ModPowTateTwist.val (cocyclesMap2_apply _ _ _
    (ModPowTateTwist (sSupCyclotomicChar ℓ F₂ (heightOneSpectrumEquivOfFieldEquiv e '' S₁)
      (primeDivisorsSet_subset_image_of_subset e hSℓ₁)) r n)
    (unramifiedGalEquivOfFieldEquiv e S₁).symm _ _ _ c₁ g h)

/-- Degree-`1` `ModPowTateTwist` cohomology equivalence across `e : F₁ ≃+* F₂`. -/
def h1ModPowEquivOfFieldEquiv {ℓ : ℕ} [Fact ℓ.Prime] {F₁ : Type u} {F₂ : Type v}
    [Field F₁] [NumberField F₁] [Field F₂] [NumberField F₂]
    (e : F₁ ≃+* F₂) (S₁ : Set (HeightOneSpectrum (𝓞 F₁)))
    (hSℓ₁ : primeDivisorsSet F₁ ℓ ⊆ S₁) (r : ℤ) (n : ℕ) :
    H1 Gal(↥(sSup (unramifiedGenSet F₁ S₁))/F₁)
        (ModPowTateTwist (sSupCyclotomicChar ℓ F₁ S₁ hSℓ₁) r n) ≃+
      H1 Gal(↥(sSup (unramifiedGenSet F₂ (heightOneSpectrumEquivOfFieldEquiv e '' S₁)))/F₂)
        (ModPowTateTwist
          (sSupCyclotomicChar ℓ F₂ (heightOneSpectrumEquivOfFieldEquiv e '' S₁)
            (primeDivisorsSet_subset_image_of_subset e hSℓ₁)) r n) :=
  explicitMap1Equiv _ _ _ _ (unramifiedGalEquivOfFieldEquiv e S₁).symm
    (modPowAddEquiv _ _ r n) continuous_of_discreteTopology continuous_of_discreteTopology
    (modPowAddEquiv_smul (unramifiedGalEquivOfFieldEquiv e S₁).symm.toMonoidHom
      (fun g₂ ↦ (sSupCyclotomicChar_unramifiedGalEquiv e S₁ hSℓ₁
        ((unramifiedGalEquivOfFieldEquiv e S₁).symm g₂)).symm.trans
        (by rw [(unramifiedGalEquivOfFieldEquiv e S₁).apply_symm_apply])) r n)

/-- Cocycle-level evaluation of `h1ModPowEquivOfFieldEquiv`. -/
theorem exists_rep_h1ModPowEquivOfFieldEquiv_mk {ℓ : ℕ} [Fact ℓ.Prime]
    {F₁ : Type u} {F₂ : Type v} [Field F₁] [NumberField F₁] [Field F₂] [NumberField F₂]
    (e : F₁ ≃+* F₂) (S₁ : Set (HeightOneSpectrum (𝓞 F₁)))
    (hSℓ₁ : primeDivisorsSet F₁ ℓ ⊆ S₁) (r : ℤ) (n : ℕ)
    (c₁ : Z1 Gal(↥(sSup (unramifiedGenSet F₁ S₁))/F₁)
      (ModPowTateTwist (sSupCyclotomicChar ℓ F₁ S₁ hSℓ₁) r n)) :
    ∃ c₂ : Z1 Gal(↥(sSup (unramifiedGenSet F₂ (heightOneSpectrumEquivOfFieldEquiv e '' S₁)))/F₂)
        (ModPowTateTwist (sSupCyclotomicChar ℓ F₂ (heightOneSpectrumEquivOfFieldEquiv e '' S₁)
          (primeDivisorsSet_subset_image_of_subset e hSℓ₁)) r n),
      h1ModPowEquivOfFieldEquiv e S₁ hSℓ₁ r n (c₁ : H1 _ _) = (c₂ : H1 _ _) ∧
      ∀ g, (c₂.1 g).val = (c₁.1 ((unramifiedGalEquivOfFieldEquiv e S₁).symm g)).val := by
  refine ⟨_, (explicitMap1Equiv_apply _ _ _ _ _ _ _ _ _ _).trans
    (explicitMap1_mk _ _ _ _ _ _ _ _ _), fun g ↦ ?_⟩
  exact congrArg ModPowTateTwist.val (cocyclesMap1_apply _ _ _
    (ModPowTateTwist (sSupCyclotomicChar ℓ F₂ (heightOneSpectrumEquivOfFieldEquiv e '' S₁)
      (primeDivisorsSet_subset_image_of_subset e hSℓ₁)) r n)
    (unramifiedGalEquivOfFieldEquiv e S₁).symm _ _ _ c₁ g)

end UniverseTransport

/-! ### 3. Directed `S`-Ramified Compositum Closure and Ground Witness -/

section CompositumClosure

/-- The trivial bottom intermediate field `⊥` belongs to `unramifiedGenSet F S`. -/
theorem bot_mem_unramifiedGenSet (F : Type u) [Field F] [NumberField F]
    (S : Set (HeightOneSpectrum (𝓞 F))) :
    (⊥ : IntermediateField F (AlgebraicClosure F)) ∈ unramifiedGenSet F S := by
  let B : IntermediateField F (AlgebraicClosure F) := ⊥
  have _ : NumberField B := NumberField.of_module_finite F B
  refine ⟨inferInstance, inferInstance, fun v _ ↦ ?_⟩
  rw [Ideal.isUnramifiedIn_iff_forall_inertia_eq_bot (G := B ≃ₐ[F] B)]
  intro P _
  have hcard : Nat.card (B ≃ₐ[F] B) = 1 := by
    rw [IsGalois.card_aut_eq_finrank]
    exact IntermediateField.finrank_bot
  have _ : Subsingleton (B ≃ₐ[F] B) := Finite.card_le_one_iff_subsingleton.mp hcard.le
  exact Subgroup.eq_bot_of_subsingleton _

private lemma isUnramifiedIn_of_algEquiv_aux {F K L : Type u} [Field F] [NumberField F]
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

/-- Compositum closure of `unramifiedGenSet F S` (Abhyankar's lemma / unramified compositum). -/
theorem sup_mem_unramifiedGenSet {F : Type u} [Field F] [NumberField F]
    {S : Set (HeightOneSpectrum (𝓞 F))}
    {E₁ E₂ : IntermediateField F (AlgebraicClosure F)}
    (h₁ : E₁ ∈ unramifiedGenSet F S) (h₂ : E₂ ∈ unramifiedGenSet F S) :
    E₁ ⊔ E₂ ∈ unramifiedGenSet F S := by
  rcases h₁ with ⟨_, hgal₁, hur₁⟩
  rcases h₂ with ⟨_, hgal₂, hur₂⟩
  let M : IntermediateField F (AlgebraicClosure F) := E₁ ⊔ E₂
  have hfinM : FiniteDimensional F M := inferInstance
  have _ : NumberField E₁ := NumberField.of_module_finite F E₁
  have _ : NumberField E₂ := NumberField.of_module_finite F E₂
  have _ : NumberField M := NumberField.of_module_finite F M
  have hsup_eq : M = ⨆ b : Bool, cond b E₁ E₂ := by
    refine le_antisymm (sup_le (le_iSup (fun b : Bool ↦ cond b E₁ E₂) true)
      (le_iSup (fun b : Bool ↦ cond b E₁ E₂) false)) (iSup_le fun b ↦ ?_)
    cases b with
    | false => exact le_sup_right
    | true => exact le_sup_left
  have _ : ∀ b : Bool, Normal F ↥(cond b E₁ E₂) := fun b ↦ by
    cases b with
    | false => exact hgal₂.to_normal
    | true => exact hgal₁.to_normal
  have hnormM : Normal F M := by
    rw [hsup_eq]
    exact IntermediateField.normal_iSup F (AlgebraicClosure F) (fun b : Bool ↦ cond b E₁ E₂)
  have hgalM : IsGalois F M :=
    { to_isSeparable := Algebra.IsSeparable.of_integral F M
      to_normal := hnormM }
  refine ⟨hfinM, hgalM, fun v hvS ↦ ?_⟩
  let ι₁ : E₁ →ₐ[F] M := IntermediateField.inclusion (le_sup_left : E₁ ≤ M)
  let ι₂ : E₂ →ₐ[F] M := IntermediateField.inclusion (le_sup_right : E₂ ≤ M)
  let L₁ : IntermediateField F M := ι₁.fieldRange
  let L₂ : IntermediateField F M := ι₂.fieldRange
  have hurL₁ : Algebra.IsUnramifiedIn (𝓞 L₁) v.asIdeal :=
    isUnramifiedIn_of_algEquiv_aux ι₁.equivFieldRange (hur₁ v hvS)
  have hurL₂ : Algebra.IsUnramifiedIn (𝓞 L₂) v.asIdeal :=
    isUnramifiedIn_of_algEquiv_aux ι₂.equivFieldRange (hur₂ v hvS)
  have hur_sup : Algebra.IsUnramifiedIn (𝓞 ↥(L₁ ⊔ L₂)) v.asIdeal :=
    (Ideal.isUnramifiedIn_sup_iff v.asIdeal L₁ L₂).mpr ⟨hurL₁, hurL₂⟩
  have htop : L₁ ⊔ L₂ = (⊤ : IntermediateField F M) := by
    rw [eq_top_iff]
    intro x _
    let subF : IntermediateField F (AlgebraicClosure F) := (L₁ ⊔ L₂).map M.val
    have hle₁ : E₁ ≤ subF := fun y hy ↦
      ⟨⟨y, (le_sup_left : E₁ ≤ M) hy⟩,
        (le_sup_left : L₁ ≤ L₁ ⊔ L₂) ⟨⟨y, hy⟩, rfl⟩, rfl⟩
    have hle₂ : E₂ ≤ subF := fun y hy ↦
      ⟨⟨y, (le_sup_right : E₂ ≤ M) hy⟩,
        (le_sup_right : L₂ ≤ L₁ ⊔ L₂) ⟨⟨y, hy⟩, rfl⟩, rfl⟩
    rcases (sup_le hle₁ hle₂) x.2 with ⟨m, hm, hmx⟩
    exact (Subtype.ext hmx : m = x) ▸ hm
  let eTop : ↥(L₁ ⊔ L₂) ≃ₐ[F] M :=
    (IntermediateField.equivOfEq htop).trans IntermediateField.topEquiv
  exact isUnramifiedIn_of_algEquiv_aux eTop hur_sup

/-- Every element of `sSup (unramifiedGenSet F S)` lies in a single finite Galois `S`-unramified
subextension `E ∈ unramifiedGenSet F S`. -/
theorem exists_mem_unramifiedGenSet_of_mem_sSup {F : Type u} [Field F] [NumberField F]
    {S : Set (HeightOneSpectrum (𝓞 F))} {x : AlgebraicClosure F}
    (hx : x ∈ sSup (unramifiedGenSet F S)) :
    ∃ E ∈ unramifiedGenSet F S, x ∈ E := by
  let U : IntermediateField F (AlgebraicClosure F) :=
    { toSubalgebra :=
        { carrier := {y : AlgebraicClosure F | ∃ E ∈ unramifiedGenSet F S, y ∈ E}
          mul_mem' := fun ⟨E₁, h₁, hy₁⟩ ⟨E₂, h₂, hy₂⟩ ↦
            ⟨E₁ ⊔ E₂, sup_mem_unramifiedGenSet h₁ h₂,
              mul_mem ((le_sup_left : E₁ ≤ E₁ ⊔ E₂) hy₁)
                ((le_sup_right : E₂ ≤ E₁ ⊔ E₂) hy₂)⟩
          one_mem' := ⟨⊥, bot_mem_unramifiedGenSet F S, one_mem ⊥⟩
          add_mem' := fun ⟨E₁, h₁, hy₁⟩ ⟨E₂, h₂, hy₂⟩ ↦
            ⟨E₁ ⊔ E₂, sup_mem_unramifiedGenSet h₁ h₂,
              add_mem ((le_sup_left : E₁ ≤ E₁ ⊔ E₂) hy₁)
                ((le_sup_right : E₂ ≤ E₁ ⊔ E₂) hy₂)⟩
          zero_mem' := ⟨⊥, bot_mem_unramifiedGenSet F S, zero_mem ⊥⟩
          algebraMap_mem' := fun r ↦
            ⟨⊥, bot_mem_unramifiedGenSet F S, IntermediateField.algebraMap_mem ⊥ r⟩ }
      inv_mem' := fun _ ⟨E₁, h₁, hy₁⟩ ↦ ⟨E₁, h₁, inv_mem hy₁⟩ }
  have hle : sSup (unramifiedGenSet F S) ≤ U :=
    sSup_le fun E hE y hy ↦ ⟨E, hE, hy⟩
  exact hle hx

/-- Every prime of `𝓞 E` dividing `ℓ` lies in `primesAbove (𝓞 F) (𝓞 E) S` whenever
`primeDivisorsSet F ℓ ⊆ S`. -/
theorem primeDivisorsSet_le_primesAbove {F E : Type*} [Field F] [NumberField F]
    [Field E] [NumberField E] [Algebra F E] {S : Set (HeightOneSpectrum (𝓞 F))}
    {ℓ : ℕ} (hSℓ : primeDivisorsSet F ℓ ⊆ S) :
    primeDivisorsSet E ℓ ⊆ HeightOneSpectrum.primesAbove (𝓞 F) (𝓞 E) S := by
  have _ : Algebra.IsIntegral (𝓞 F) (𝓞 E) := Algebra.IsIntegral.of_finite (𝓞 F) (𝓞 E)
  have _ : FaithfulSMul (𝓞 F) (𝓞 E) := FaithfulSMul.of_field_isFractionRing (𝓞 F) (𝓞 E) F E
  intro w hw
  rw [HeightOneSpectrum.mem_primesAbove_iff]
  apply hSℓ
  rw [mem_primeDivisorsSet_iff]
  have hmem : algebraMap (𝓞 F) (𝓞 E) (ℓ : 𝓞 F) ∈ w.asIdeal := by
    simpa using hw
  exact Ideal.mem_comap.mpr hmem

/-- Concrete rational cubic ground example (`F = ℚ`, `ℓ = 3`): `primeDivisorsSet ℚ 3` is nonempty
and finite, and `ℚ` admits a `Type 0` ring-isomorphic number-field copy. -/
theorem nonempty_and_finite_primeDivisorsSet_rat_three :
    (primeDivisorsSet ℚ 3).Nonempty ∧ (primeDivisorsSet ℚ 3).Finite ∧
      ∃ (F₀ : Type) (_ : Field F₀) (_ : NumberField F₀), Nonempty (F₀ ≃+* ℚ) := by
  obtain ⟨hne, hfin⟩ := nonempty_and_finite_primeDivisorsSet ℚ 3
  exact ⟨hne, hfin, exists_small_numberField_equiv ℚ⟩

end CompositumClosure

end PaperLib.NumberTheory.Iwasawa.UnramifiedFieldTransport
