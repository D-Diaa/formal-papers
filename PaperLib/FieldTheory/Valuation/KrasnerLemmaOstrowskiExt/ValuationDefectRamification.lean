module

public import PaperLib.RingTheory.Valuation.GaloisDefect
public import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
public import Mathlib.RingTheory.RamificationInertia.Inertia
public import Mathlib.RingTheory.RamificationInertia.Ramification

import Mathlib.Algebra.GroupWithZero.WithZero
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.IndexNSmul
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.DedekindDomain.AdicValuation.Ramification
import Mathlib.RingTheory.DedekindDomain.AdicValuation.Valuation
import Mathlib.RingTheory.DedekindDomain.IntegralClosure
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.Ideal.Over
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.RingTheory.RamificationInertia.Basic
import Mathlib.RingTheory.Valuation.LocalSubring
import TauCeti.RingTheory.Valuation.AlgebraicExtension

/-!
# Fundamental Inequality, Valuation Defect, and DVR Ramification–Inertia Equality

This module develops the valuation extension defect, the fundamental inequality in finite field
extensions, prime-degree Galois defect classification, and the Dedekind and discrete valuation
ring ramification–inertia sum identities under standard Lean axioms.

## Main definitions

* `PaperLib.FieldTheory.Valuation.valuationExtensionDefect`: the defect
  `δ(L / K, A) := [L : K] - ∑_{B | A} e_B f_B` for a finite field extension `L / K` and
  valuation subring `A` of `K`.
* `PaperLib.FieldTheory.Valuation.dvrPrimesOverEquivExtensions`: canonical bijection between
  primes of `integralClosure A L` over `IsLocalRing.maximalIdeal A` and `A.extensions L` for a
  discrete valuation subring `A` and finite separable `L / K`.

## Main results

* `PaperLib.FieldTheory.Valuation.valuationExtensionDefect_def`,
  `PaperLib.FieldTheory.Valuation.fundamentalInequality_sumEfLeDegree_defect`,
  `PaperLib.FieldTheory.Valuation.valuationExtensionDefect_eq_zero_iff`: defining formula,
  fundamental inequality `∑ e_B f_B ≤ [L : K]` with `∑ e_B f_B + δ = [L : K]`, and zero-defect
  characterization.
* `PaperLib.FieldTheory.Valuation.prime_galois_defect_classification`: 4-way classification of
  `(g, e, f, d)` in prime-degree Galois extensions.
* `PaperLib.FieldTheory.Valuation.dedekind_sum_ramification_inertia_eq_finrank`: Dedekind
  ramification–inertia identity `∑_{P | p} e(P / R) f(P / R) = [L : K]`.
* `PaperLib.FieldTheory.Valuation.mem_dvrPrimesOverEquivExtensions_apply_iff`,
  `PaperLib.FieldTheory.Valuation.mem_dvrPrimesOverEquivExtensions_symm_iff`: localization and
  valuation characterizations of the DVR primes-over bijection.
* `PaperLib.FieldTheory.Valuation.dvr_separable_sum_ramification_inertia_eq_finrank`,
  `PaperLib.FieldTheory.Valuation.dvr_valuationExtensionDefect_eq_zero`: equality
  `∑ e_B f_B = [L : K]` and vanishing of defect over a discrete valuation subring for any finite
  separable extension.

## References

* [J.-P. Serre, *Corps locaux*][serre1968] (1968), Publications de l'Université de Nancago VIII, Ch.
  I, §§4--7; Ch. II, §2.
* [N. Bourbaki, *Commutative Algebra. Chapters 1--7*][bourbaki1989b] (1989), Springer-Verlag,
  Berlin, Ch. VI, §8, nos. 1--5, ISBN 3-540-19371-5.
* [J. Neukirch, *Algebraic Number Theory*][Neukirch1992] (1999), Grundlehren der mathematischen
  Wissenschaften 322, Ch. I, §8; Ch. II, §§6--8, doi:10.1007/978-3-662-03983-0, ISBN 3-540-65399-6.
-/

public section

namespace PaperLib.FieldTheory.Valuation

/-! ### 1. Valuation Extension Defect and Prime-Degree Galois Classification -/

section FundamentalDefect

/-- The valuation extension defect `δ(L / K, A) := [L : K] - ∑_{B | A} e(B / A) f(B / A)` of a
valuation subring `A` of `K` in a finite extension `L / K`. -/
noncomputable def valuationExtensionDefect {K : Type*} [Field K] (A : ValuationSubring K)
    (L : Type*) [Field L] [Algebra K L] [FiniteDimensional K L] : ℕ :=
  Module.finrank K L -
    ∑ B ∈ (A.finite_extensions (L := L)).toFinset,
      B.ramificationIndexOver K * B.residueDegreeOver K

/-- Defining formula for `valuationExtensionDefect`. -/
theorem valuationExtensionDefect_def {K : Type*} [Field K] (A : ValuationSubring K)
    (L : Type*) [Field L] [Algebra K L] [FiniteDimensional K L] :
    valuationExtensionDefect A L =
      Module.finrank K L -
        ∑ B ∈ (A.finite_extensions (L := L)).toFinset,
          B.ramificationIndexOver K * B.residueDegreeOver K := by
  rfl

/-- **Fundamental inequality with defect**: for any valuation subring `A` of `K` and finite
extension `L / K`, `∑_{B | A} e_B f_B ≤ [L : K]` and `∑_{B | A} e_B f_B + δ = [L : K]`. -/
theorem fundamentalInequality_sumEfLeDegree_defect {K L : Type*} [Field K] [Field L]
    [Algebra K L] [FiniteDimensional K L] (A : ValuationSubring K) :
    (∑ B ∈ (A.finite_extensions (L := L)).toFinset,
      B.ramificationIndexOver K * B.residueDegreeOver K ≤ Module.finrank K L) ∧
    (∑ B ∈ (A.finite_extensions (L := L)).toFinset,
      B.ramificationIndexOver K * B.residueDegreeOver K +
        valuationExtensionDefect A L = Module.finrank K L) := by
  have hle :=
    ValuationSubring.toFinset_sum_ramificationIndex_mul_residueDegree_le_finrank A (L := L)
  exact ⟨hle, by rw [valuationExtensionDefect_def, Nat.add_sub_cancel' hle]⟩

/-- Vanishing of `valuationExtensionDefect A L` is equivalent to equality in the fundamental
inequality. -/
@[simp, grind =]
theorem valuationExtensionDefect_eq_zero_iff {K L : Type*} [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] (A : ValuationSubring K) :
    valuationExtensionDefect A L = 0 ↔
      ∑ B ∈ (A.finite_extensions (L := L)).toFinset,
        B.ramificationIndexOver K * B.residueDegreeOver K = Module.finrank K L := by
  have hle := (fundamentalInequality_sumEfLeDegree_defect A (L := L)).1
  rw [valuationExtensionDefect_def]
  omega

/-- **Prime-degree Galois defect classification**: for prime `[L : K] = p` in a Galois extension
`L / K`, `g * e * f * d = p` and one of `(g, e, f, d)` equals `p` while the others equal `1`. -/
theorem prime_galois_defect_classification {K L : Type*} [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L] {p : ℕ} (hp : p.Prime)
    (hfin : Module.finrank K L = p) (A : ValuationSubring K) (B : ValuationSubring L)
    [A.valuation.HasExtension B.valuation] :
    A.defect B * A.extensionCount L * A.ramificationIndex B * A.residueDegree B = p ∧
      ((A.extensionCount L = p ∧ A.ramificationIndex B = 1 ∧
          A.residueDegree B = 1 ∧ A.defect B = 1) ∨
        (A.extensionCount L = 1 ∧ A.ramificationIndex B = p ∧
          A.residueDegree B = 1 ∧ A.defect B = 1) ∨
        (A.extensionCount L = 1 ∧ A.ramificationIndex B = 1 ∧
          A.residueDegree B = p ∧ A.defect B = 1) ∨
        (A.extensionCount L = 1 ∧ A.ramificationIndex B = 1 ∧
          A.residueDegree B = 1 ∧ A.defect B = p)) :=
  ⟨A.defect_mul_extensionCount_mul_eq_prime hp hfin B,
    A.prime_galois_ramification_residue_defect_cases hp hfin B⟩

end FundamentalDefect

/-! ### 2. Dedekind and DVR Ramification–Inertia Sum Identities -/

section DedekindAndDVR

open IsLocalRing

/-- **Dedekind fundamental ramification–inertia identity**: over a Dedekind domain `R` with
fraction field `K`, for any finite `R`-algebra `S` that is a Dedekind domain with fraction field `L`
and any nonzero prime ideal `p` of `R`,
`∑ P ∈ IsDedekindDomain.primesOverFinset p S, P.ramificationIdx R * P.inertiaDeg R = [L : K]`. -/
theorem dedekind_sum_ramification_inertia_eq_finrank {R S K L : Type*} [CommRing R] [CommRing S]
    [IsDedekindDomain R] [IsDedekindDomain S] [Field K] [Field L] [Algebra R S] [Algebra R K]
    [IsFractionRing R K] [Algebra S L] [IsFractionRing S L] [Algebra K L] [Algebra R L]
    [IsScalarTower R S L] [IsScalarTower R K L] [Module.Finite R S] (p : Ideal R)
    [p.IsPrime] (hp0 : p ≠ ⊥) :
    ∑ P ∈ IsDedekindDomain.primesOverFinset p S, P.ramificationIdx R * P.inertiaDeg R =
      Module.finrank K L := by
  classical
  have : Module.IsTorsionFree R L := Module.IsTorsionFree.trans_faithfulSMul R K L
  have : Module.IsTorsionFree R S :=
    Function.Injective.moduleIsTorsionFree ((Algebra.linearMap S L).restrictScalars R)
      (IsFractionRing.injective S L) (map_smul _)
  have : p.IsMaximal := Ideal.IsPrime.isMaximal ‹p.IsPrime› hp0
  let : Fintype (p.primesOver S) :=
    Set.Finite.fintype (by
      rw [← IsDedekindDomain.coe_primesOverFinset hp0 S]
      exact Finset.finite_toSet _)
  have heq : ∑ P ∈ IsDedekindDomain.primesOverFinset p S, P.ramificationIdx R * P.inertiaDeg R =
      ∑ P : p.primesOver S, P.1.ramificationIdx R * P.1.inertiaDeg R := by
    rw [← Finset.sum_coe_sort (IsDedekindDomain.primesOverFinset p S)]
    exact Finset.sum_equiv (Set.equivOfEq (IsDedekindDomain.coe_primesOverFinset hp0 S))
      (fun _ ↦ by simp) fun _ _ ↦ rfl
  rw [heq, Ideal.sum_ramification_inertia_eq_finrank p S, IsFractionRing.finrank_eq R K S L]

private theorem integralClosure_le_of_mem_extensions {K L : Type*} [Field K] [Field L]
    [Algebra K L] {A : ValuationSubring K} {B : ValuationSubring L} (hB : B ∈ A.extensions L) :
    (integralClosure A L).toSubring ≤ B.toSubring := by
  have : IsIntegrallyClosedIn B.toSubring L := inferInstanceAs (IsIntegrallyClosedIn B L)
  exact Subring.integralClosure_le_iff.mpr fun a ↦
    ValuationSubring.mem_comap.mp ((ValuationSubring.mem_extensions_iff.mp hB) ▸ a.2)

private theorem primesOver_ne_bot {K L : Type*} [Field K] [Field L] [Algebra K L]
    (A : ValuationSubring K) [IsDiscreteValuationRing A]
    {P : Ideal (integralClosure A L)} (hP : P ∈ (maximalIdeal A).primesOver _) :
    P ≠ ⊥ := by
  have hinj : Function.Injective (algebraMap A (integralClosure A L)) :=
    fun a₁ a₂ h ↦ Subtype.ext ((algebraMap K L).injective (by
      have h' : algebraMap A L a₁ = algebraMap A L a₂ := by
        rw [IsScalarTower.algebraMap_apply A (integralClosure A L) L,
          IsScalarTower.algebraMap_apply A (integralClosure A L) L, h]
      exact h'))
  have : FaithfulSMul A (integralClosure A L) :=
    (faithfulSMul_iff_algebraMap_injective A (integralClosure A L)).mpr hinj
  exact Ideal.ne_bot_of_mem_primesOver (IsDiscreteValuationRing.not_a_field A) hP

private noncomputable def heightOneSpectrumOfPrimesOver {K L : Type*} [Field K] [Field L]
    [Algebra K L] (A : ValuationSubring K) [IsDiscreteValuationRing A]
    (P : (maximalIdeal A).primesOver (integralClosure A L)) :
    IsDedekindDomain.HeightOneSpectrum (integralClosure A L) :=
  ⟨P.1, P.2.1, primesOver_ne_bot A P.2⟩

private noncomputable def dvrPrimesOverToExtension {K L : Type*} [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] [Algebra.IsSeparable K L] (A : ValuationSubring K)
    [IsDiscreteValuationRing A]
    (P : (maximalIdeal A).primesOver (integralClosure A L)) : A.extensions L := by
  let S := integralClosure A L
  let m := maximalIdeal A
  have : IsDomain S := (IsIntegralClosure.algebraMap_injective S A L).isDomain
  have : IsDedekindDomain S := IsIntegralClosure.isDedekindDomain A K L S
  have : IsFractionRing S L := IsIntegralClosure.isFractionRing_of_finite_extension A K L S
  let vP := heightOneSpectrumOfPrimesOver A P
  let B : ValuationSubring L := IsDedekindDomain.HeightOneSpectrum.valuationSubringAtPrime L vP
  have hBeq : B = (vP.valuation L).valuationSubring :=
    IsDedekindDomain.HeightOneSpectrum.valuationSubringAtPrime_eq_valuationSubring vP
  refine ⟨B, ValuationSubring.mem_extensions_iff.mpr (A.eq_of_le_of_ne_top (fun k hk ↦ ?_)
    fun htop ↦ ?_).symm⟩
  · rw [ValuationSubring.mem_comap]
    change algebraMap S L (algebraMap A S ⟨k, hk⟩) ∈ B
    rw [hBeq, Valuation.mem_valuationSubring_iff,
      IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap]
    exact vP.intValuation_le_one _
  · obtain ⟨ϖ, hϖ_ne⟩ := Submodule.nonzero_mem_of_bot_lt
      (bot_lt_iff_ne_bot.mpr (IsDiscreteValuationRing.not_a_field A))
    have hinv_mem : ((ϖ : A) : K)⁻¹ ∈ B.comap (algebraMap K L) :=
      htop ▸ ValuationSubring.mem_top _
    rw [ValuationSubring.mem_comap, map_inv₀] at hinv_mem
    have hlt : vP.valuation L (algebraMap S L (algebraMap A S (ϖ : A))) < 1 := by
      rw [IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap,
        IsDedekindDomain.HeightOneSpectrum.intValuation_lt_one_iff_mem]
      have := P.2.2
      exact (Ideal.mem_of_liesOver P.1 m (ϖ : A)).mp ϖ.2
    have hϖ_L : algebraMap K L ((ϖ : A) : K) ≠ 0 := by
      simpa using Subtype.coe_ne_coe.mpr (Subtype.coe_ne_coe.mpr hϖ_ne)
    have hinv_le : (vP.valuation L) (algebraMap K L ((ϖ : A) : K))⁻¹ ≤ 1 := by
      rw [← Valuation.mem_valuationSubring_iff, ← hBeq]
      exact hinv_mem
    rw [map_inv₀,
      inv_le_one₀ (zero_lt_iff.mpr ((vP.valuation L).ne_zero_iff.mpr hϖ_L))] at hinv_le
    exact not_lt_of_ge hinv_le hlt

private noncomputable def dvrExtensionToPrimesOver {K L : Type*} [Field K] [Field L] [Algebra K L]
    (A : ValuationSubring K) (B : A.extensions L) :
    (maximalIdeal A).primesOver (integralClosure A L) := by
  let S := integralClosure A L
  let ιSB : S →+* B.1 := Subring.inclusion (integralClosure_le_of_mem_extensions B.2)
  let PB : Ideal S := (maximalIdeal B.1).comap ιSB
  refine ⟨PB, (maximalIdeal.isMaximal B.1).isPrime.comap ιSB, ⟨?_⟩⟩
  ext a
  rw [Ideal.under_def, Ideal.mem_comap, iff_comm]
  change (ιSB (algebraMap A S a) : B.1) ∈ maximalIdeal B.1 ↔ a ∈ maximalIdeal A
  rw [← ValuationSubring.coe_mem_nonunits_iff, ← ValuationSubring.coe_mem_nonunits_iff,
    ValuationSubring.mem_nonunits_iff, ValuationSubring.mem_nonunits_iff]
  change B.1.valuation (algebraMap K L (a : K)) < 1 ↔ A.valuation (a : K) < 1
  have := (A.hasExtension_valuation_iff B.1).mpr B.2
  rw [← ValuationSubring.ValueGroup.map_valuation A B.1]
  exact ⟨fun h ↦ (ValuationSubring.ValueGroup.map_strictMono A B.1).lt_iff_lt.mp
      (by rwa [map_one]),
    fun h ↦ (ValuationSubring.ValueGroup.map_strictMono A B.1 h).trans_eq (map_one _)⟩

private theorem mem_dvrPrimesOverToExtension_iff {K L : Type*} [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] [Algebra.IsSeparable K L] (A : ValuationSubring K)
    [IsDiscreteValuationRing A]
    (P : (maximalIdeal A).primesOver (integralClosure A L)) (x : L) :
    x ∈ (dvrPrimesOverToExtension A P).1 ↔
      ∃ a s : integralClosure A L, s ∉ P.1 ∧ x = (a : L) * (s : L)⁻¹ := by
  let S := integralClosure A L
  have : IsDomain S := (IsIntegralClosure.algebraMap_injective S A L).isDomain
  have : IsDedekindDomain S := IsIntegralClosure.isDedekindDomain A K L S
  have : IsFractionRing S L := IsIntegralClosure.isFractionRing_of_finite_extension A K L S
  let vP := heightOneSpectrumOfPrimesOver A P
  change x ∈ IsDedekindDomain.HeightOneSpectrum.valuationSubringAtPrime L vP ↔ _
  exact ⟨fun ⟨a, s, hs, hax⟩ ↦ ⟨a, s, hs, hax⟩, fun ⟨a, s, hs, hax⟩ ↦ ⟨a, s, hs, hax⟩⟩

/-- **DVR primes-over bijection**: for a discrete valuation subring `A` of `K` and finite separable
`L / K`, the prime ideals `(IsLocalRing.maximalIdeal A).primesOver (integralClosure A L)` are in
canonical bijection with `A.extensions L`. -/
noncomputable def dvrPrimesOverEquivExtensions {K L : Type*} [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] [Algebra.IsSeparable K L] (A : ValuationSubring K)
    [IsDiscreteValuationRing A] :
    ((maximalIdeal A).primesOver (integralClosure A L)) ≃ A.extensions L where
  toFun := dvrPrimesOverToExtension A
  invFun := dvrExtensionToPrimesOver A
  left_inv P := Subtype.ext <| by
    let S := integralClosure A L
    have : IsDomain S := (IsIntegralClosure.algebraMap_injective S A L).isDomain
    have : IsDedekindDomain S := IsIntegralClosure.isDedekindDomain A K L S
    have : IsFractionRing S L := IsIntegralClosure.isFractionRing_of_finite_extension A K L S
    let vP := heightOneSpectrumOfPrimesOver A P
    let B := (dvrPrimesOverToExtension A P).1
    have hBeq : B = (vP.valuation L).valuationSubring := by
      rw [show B = IsDedekindDomain.HeightOneSpectrum.valuationSubringAtPrime L vP from rfl,
        IsDedekindDomain.HeightOneSpectrum.valuationSubringAtPrime_eq_valuationSubring vP]
    ext x
    change Subring.inclusion (integralClosure_le_of_mem_extensions
      (dvrPrimesOverToExtension A P).2) x ∈ maximalIdeal B ↔ x ∈ P.1
    rw [← ValuationSubring.coe_mem_nonunits_iff, ValuationSubring.mem_nonunits_iff_or]
    change (algebraMap S L x = 0 ∨ (algebraMap S L x)⁻¹ ∉ B) ↔ x ∈ P.1
    rw [hBeq, Valuation.mem_valuationSubring_iff, map_inv₀]
    by_cases hx0 : x = 0
    · subst hx0
      simp [P.1.zero_mem]
    · have hxL : algebraMap S L x ≠ 0 :=
        (map_ne_zero_iff _ (IsFractionRing.injective S L)).mpr hx0
      rw [inv_le_one₀ (zero_lt_iff.mpr ((vP.valuation L).ne_zero_iff.mpr hxL)), not_le,
        or_iff_right hxL, IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap,
        IsDedekindDomain.HeightOneSpectrum.intValuation_lt_one_iff_mem]
      rfl
  right_inv B := Subtype.ext <| by
    let S := integralClosure A L
    have : IsDomain S := (IsIntegralClosure.algebraMap_injective S A L).isDomain
    have : IsDedekindDomain S := IsIntegralClosure.isDedekindDomain A K L S
    have : IsFractionRing S L := IsIntegralClosure.isFractionRing_of_finite_extension A K L S
    let vP := heightOneSpectrumOfPrimesOver A (dvrExtensionToPrimesOver A B)
    have hle : IsDedekindDomain.HeightOneSpectrum.valuationSubringAtPrime L vP ≤ B.1 := by
      rintro y ⟨a, s, hs, rfl⟩
      have haB : (a : L) ∈ B.1 := integralClosure_le_of_mem_extensions B.2 a.2
      let ιSB : S →+* B.1 := Subring.inclusion (integralClosure_le_of_mem_extensions B.2)
      obtain ⟨u, hu⟩ := notMem_maximalIdeal.mp (hs : ιSB s ∉ maximalIdeal B.1)
      have hs_ne : (s : L) ≠ 0 := fun h0 ↦
        hs (by have hs0 : s = 0 := Subtype.ext h0; rw [hs0]; exact Ideal.zero_mem _)
      have hinv : (s : L)⁻¹ ∈ B.1 := by
        have huL : ((u : B.1) : L) = (s : L) := congrArg Subtype.val hu
        have : ((u⁻¹ : B.1ˣ) : L) = (s : L)⁻¹ := by
          apply mul_left_cancel₀ hs_ne
          rw [mul_inv_cancel₀ hs_ne, ← huL, ← MulMemClass.coe_mul,
            Units.mul_inv, OneMemClass.coe_one]
        exact this ▸ (u⁻¹ : B.1ˣ).1.2
      change (a : L) * (s : L)⁻¹ ∈ B.1
      exact B.1.mul_mem _ _ haB hinv
    exact ValuationSubring.eq_of_le_of_comap_eq hle
      (((ValuationSubring.mem_extensions_iff).mp
        (dvrPrimesOverToExtension A (dvrExtensionToPrimesOver A B)).2).trans
        (ValuationSubring.mem_extensions_iff.mp B.2).symm)

/-- Forward characterization of `dvrPrimesOverEquivExtensions`: for each prime `P` over
`maximalIdeal A`, the extension `(dvrPrimesOverEquivExtensions A P).1` is the localization of
`integralClosure A L` at `P`, i.e., `{ (a : L) * (s : L)⁻¹ | a ∈ S, s ∈ S \ P }`. -/
theorem mem_dvrPrimesOverEquivExtensions_apply_iff {K L : Type*} [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] [Algebra.IsSeparable K L] (A : ValuationSubring K)
    [IsDiscreteValuationRing A]
    (P : (maximalIdeal A).primesOver (integralClosure A L)) (x : L) :
    x ∈ ((dvrPrimesOverEquivExtensions A P : A.extensions L) : ValuationSubring L) ↔
      ∃ a s : integralClosure A L, s ∉ P.1 ∧ x = (a : L) * (s : L)⁻¹ :=
  mem_dvrPrimesOverToExtension_iff A P x

/-- Inverse characterization of `dvrPrimesOverEquivExtensions`: for any `B ∈ A.extensions L`,
an element `x : integralClosure A L` lies in `((dvrPrimesOverEquivExtensions A).symm B).1` iff
`(x : L)` has valuation `< 1` for `B.1.valuation`. -/
theorem mem_dvrPrimesOverEquivExtensions_symm_iff {K L : Type*} [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] [Algebra.IsSeparable K L] (A : ValuationSubring K)
    [IsDiscreteValuationRing A] (B : A.extensions L) (x : integralClosure A L) :
    x ∈ ((dvrPrimesOverEquivExtensions A).symm B).1 ↔ B.1.valuation (x : L) < 1 := by
  have hx_mem : (x : L) ∈ B.1 := integralClosure_le_of_mem_extensions B.2 x.2
  change (⟨(x : L), hx_mem⟩ : B.1) ∈ maximalIdeal B.1 ↔ B.1.valuation (x : L) < 1
  rw [← ValuationSubring.coe_mem_nonunits_iff, ValuationSubring.mem_nonunits_iff]

private noncomputable def unitsMapOfValuation {L Γ₀ : Type*} [Field L]
    [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation L Γ₀) : Lˣ →* Γ₀ˣ where
  toFun x := Units.mk0 (v x) (v.ne_zero_iff.mpr x.ne_zero)
  map_one' := by ext; simp
  map_mul' _ _ := by ext; simp

private theorem unitsMapOfValuation_surjective {L Γ₀ : Type*} [Field L]
    [LinearOrderedCommGroupWithZero Γ₀] {v : Valuation L Γ₀} (hv : Function.Surjective v) :
    Function.Surjective (unitsMapOfValuation v) := fun g ↦ by
  obtain ⟨x, hx⟩ := hv (g : Γ₀)
  exact ⟨Units.mk0 x (by rintro rfl; exact g.ne_zero (by simpa using hx.symm)), Units.ext hx⟩

private theorem valuation_eq_one_iff_mem_and_inv_mem {L : Type*} [Field L]
    (B : ValuationSubring L) (x : Lˣ) :
    B.valuation (x : L) = 1 ↔ (x : L) ∈ B ∧ (x : L)⁻¹ ∈ B := by
  rw [le_antisymm_iff, B.valuation_le_one_iff,
    ← inv_le_one₀ (zero_lt_iff.mpr (B.valuation.ne_zero_iff.mpr x.ne_zero)), ← map_inv₀,
    B.valuation_le_one_iff]

private theorem heightOneSpectrum_ramificationIndexOver_eq {A : Type*} (K : Type*) {S : Type*}
    (L : Type*) [CommRing A] [IsDedekindDomain A] [CommRing S] [IsDedekindDomain S]
    [Field K] [Field L] [Algebra A S] [Algebra A K] [IsFractionRing A K] [Algebra S L]
    [IsFractionRing S L] [Algebra K L] [Algebra A L] [IsScalarTower A S L]
    [IsScalarTower A K L] [Module.IsTorsionFree A S] (vA : IsDedekindDomain.HeightOneSpectrum A)
    (vP : IsDedekindDomain.HeightOneSpectrum S) [vP.asIdeal.LiesOver vA.asIdeal] :
    (IsDedekindDomain.HeightOneSpectrum.valuationSubringAtPrime L vP).ramificationIndexOver K =
      vP.asIdeal.ramificationIdx A := by
  let B := IsDedekindDomain.HeightOneSpectrum.valuationSubringAtPrime L vP
  have hBeq : B = (vP.valuation L).valuationSubring :=
    IsDedekindDomain.HeightOneSpectrum.valuationSubringAtPrime_eq_valuationSubring vP
  -- Step 1: Build surjective maps from `Lˣ` to `B.ValueGroupˣ` and `Multiplicative ℤ`
  -- sharing kernel `Bˣ`.
  let uValB := unitsMapOfValuation B.valuation
  have huValB_surj : Function.Surjective uValB :=
    unitsMapOfValuation_surjective B.valuation_surjective
  let uValP := unitsMapOfValuation (vP.valuation L)
  let ψ : Lˣ →* Multiplicative ℤ := WithZero.unitsWithZeroEquiv.toMonoidHom.comp uValP
  have hψ_surj : Function.Surjective ψ :=
    WithZero.unitsWithZeroEquiv.surjective.comp
      (unitsMapOfValuation_surjective (vP.valuation_surjective L))
  have hker : uValB.ker = ψ.ker := by
    ext x
    rw [MonoidHom.mem_ker, MonoidHom.mem_ker, Units.ext_iff]
    change B.valuation (x : L) = 1 ↔ ψ x = 1
    rw [valuation_eq_one_iff_mem_and_inv_mem, hBeq, Valuation.mem_valuationSubring_iff,
      Valuation.mem_valuationSubring_iff, map_inv₀,
      inv_le_one₀ (zero_lt_iff.mpr ((vP.valuation L).ne_zero_iff.mpr x.ne_zero)),
      ← le_antisymm_iff]
    change vP.valuation L (x : L) = 1 ↔ WithZero.unitsWithZeroEquiv (uValP x) = 1
    rw [WithZero.unitsWithZeroEquiv.map_eq_one_iff, Units.ext_iff]
    rfl
  -- Step 2: Identify images of `Kˣ` under `uValB` and `ψ`.
  let U : Subgroup Lˣ := (Units.map (algebraMap K L).toMonoidHom).range
  have hU1 : U.map uValB = B.valueGroupSubgroup K := by
    ext g
    rw [Subgroup.mem_map, ValuationSubring.mem_valueGroupSubgroup_iff]
    constructor
    · rintro ⟨_, ⟨k, rfl⟩, hg⟩; exact ⟨k.1, k.ne_zero, by rw [← hg]; rfl⟩
    · rintro ⟨k, hk, heq⟩; exact ⟨_, ⟨Units.mk0 k hk, rfl⟩, Units.ext heq⟩
  let e := vP.asIdeal.ramificationIdx A
  have hU2 : U.map ψ = AddSubgroup.toSubgroup (nsmulAddMonoidHom (α := ℤ) e).range := by
    ext m
    rw [Subgroup.mem_map]
    constructor
    · rintro ⟨_, ⟨k, rfl⟩, rfl⟩
      have hlie := vA.valuation_liesOver L vP (k : K)
      have hu_eq : uValP (Units.map (algebraMap K L).toMonoidHom k) =
          (Units.mk0 (vA.valuation K k) ((vA.valuation K).ne_zero_iff.mpr k.ne_zero)) ^ e :=
        Units.ext (by simpa [uValP, unitsMapOfValuation] using hlie.symm)
      have hψk : ψ (Units.map (algebraMap K L).toMonoidHom k) =
          (WithZero.unitsWithZeroEquiv
            (Units.mk0 (vA.valuation K k) ((vA.valuation K).ne_zero_iff.mpr k.ne_zero))) ^ e :=
        (congrArg WithZero.unitsWithZeroEquiv hu_eq).trans (map_pow _ _ e)
      rw [hψk]
      change Multiplicative.toAdd (_ ^ e) ∈ (nsmulAddMonoidHom (α := ℤ) e).range
      rw [toAdd_pow]
      exact ⟨_, rfl⟩
    · intro hm
      obtain ⟨z, hz⟩ := (hm : Multiplicative.toAdd m ∈ (nsmulAddMonoidHom (α := ℤ) e).range)
      obtain ⟨k, hk⟩ := vA.valuation_surjective K
        ((WithZero.unitsWithZeroEquiv (α := Multiplicative ℤ)).symm (Multiplicative.ofAdd z) :
          WithZero (Multiplicative ℤ))
      have hk0 : k ≠ 0 := by
        intro h0
        rw [h0, map_zero] at hk
        exact Units.ne_zero _ hk.symm
      refine ⟨Units.map (algebraMap K L).toMonoidHom (Units.mk0 k hk0),
        ⟨Units.mk0 k hk0, rfl⟩, ?_⟩
      have hlie := vA.valuation_liesOver L vP k
      apply Multiplicative.toAdd.injective
      rw [← hz]
      change Multiplicative.toAdd (ψ _) = e • z
      have hu_eq : uValP (Units.map (algebraMap K L).toMonoidHom (Units.mk0 k hk0)) =
          ((WithZero.unitsWithZeroEquiv (α := Multiplicative ℤ)).symm
            (Multiplicative.ofAdd z)) ^ e := by
        ext
        simpa [uValP, unitsMapOfValuation, e, hk] using hlie.symm
      have hψk : ψ (Units.map (algebraMap K L).toMonoidHom (Units.mk0 k hk0)) =
          (Multiplicative.ofAdd z) ^ e := by
        change WithZero.unitsWithZeroEquiv (uValP _) = _
        rw [hu_eq, map_pow, WithZero.unitsWithZeroEquiv.apply_symm_apply]
      rw [hψk, toAdd_pow, toAdd_ofAdd]
  -- Step 3: Transport subgroup index from `B.ValueGroupˣ` to `ℤ / eℤ`.
  rw [ValuationSubring.ramificationIndexOver_def, ← hU1,
    Subgroup.index_map, MonoidHom.range_eq_top.mpr huValB_surj, Subgroup.index_top, mul_one,
    hker, ← mul_one (U ⊔ ψ.ker).index, ← Subgroup.index_top (G := Multiplicative ℤ),
    ← MonoidHom.range_eq_top.mpr hψ_surj, ← Subgroup.index_map, hU2,
    AddSubgroup.index_toSubgroup, AddSubgroup.index_range_nsmul, Module.finrank_self, pow_one]

private theorem heightOneSpectrum_residueDegreeOver_eq {K L : Type*} [Field K] [Field L]
    [Algebra K L] (A : ValuationSubring K)
    {S : Type*} [CommRing S] [IsDedekindDomain S] [Algebra A S]
    [Algebra S L] [IsFractionRing S L] [Algebra A L] [IsScalarTower A S L]
    [IsScalarTower A K L]
    (vP : IsDedekindDomain.HeightOneSpectrum S) [vP.asIdeal.LiesOver (maximalIdeal A)]
    (hB : IsDedekindDomain.HeightOneSpectrum.valuationSubringAtPrime L vP ∈ A.extensions L) :
    (IsDedekindDomain.HeightOneSpectrum.valuationSubringAtPrime L vP).residueDegreeOver K =
      vP.asIdeal.inertiaDeg A := by
  let m := maximalIdeal A
  let B := IsDedekindDomain.HeightOneSpectrum.valuationSubringAtPrime L vP
  have hm_max : m.IsMaximal := maximalIdeal.isMaximal A
  have hP_max : vP.asIdeal.IsMaximal := vP.isPrime.isMaximal vP.ne_bot
  have hExt : A.valuation.HasExtension B.valuation := (A.hasExtension_valuation_iff B).mpr hB
  have hLoc : IsLocalization.AtPrime B vP.asIdeal :=
    Localization.subalgebra.isLocalization_ofField L vP.asIdeal.primeCompl
      vP.asIdeal.primeCompl_le_nonZeroDivisors
  rw [← A.residueDegree_eq_residueDegreeOver B, A.residueDegree_def B,
    Ideal.inertiaDeg_eq_of_isMaximal m vP.asIdeal]
  let e₁ : (A ⧸ m) ≃+* ResidueField A := RingEquiv.refl (A ⧸ m)
  let e₂ : (S ⧸ vP.asIdeal) ≃+* ResidueField B :=
    (IsLocalization.AtPrime.equivQuotMaximalIdeal vP.asIdeal B).toRingEquiv
  refine (Algebra.finrank_eq_of_equiv_equiv e₁ e₂ (RingHom.ext fun r ↦ ?_)).symm
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective r
  change algebraMap (ResidueField A) (ResidueField B) (e₁ (Ideal.Quotient.mk m a)) =
    e₂ (algebraMap (A ⧸ m) (S ⧸ vP.asIdeal) (Ideal.Quotient.mk m a))
  rw [Ideal.Quotient.algebraMap_mk_of_liesOver]
  have he₂ : e₂ (Ideal.Quotient.mk vP.asIdeal (algebraMap A S a)) =
      residue B (algebraMap S B (algebraMap A S a)) :=
    IsLocalization.AtPrime.equivQuotMaximalIdeal_apply_mk vP.asIdeal B (algebraMap A S a)
  rw [he₂]
  have he₁ : e₁ (Ideal.Quotient.mk m a) = residue A a := rfl
  rw [he₁, ResidueField.algebraMap_residue]
  congr 1
  apply Subtype.ext
  have hLHS : ((algebraMap S B (algebraMap A S a) : B) : L) = algebraMap K L (a : K) := by
    change algebraMap S L (algebraMap A S a) = algebraMap K L (a : K)
    rw [← IsScalarTower.algebraMap_apply A S L, IsScalarTower.algebraMap_apply A K L]
    rfl
  exact (ValuationSubring.coe_algebraMap_of_hasExtension a).trans hLHS.symm

/-- **DVR separable ramification–inertia equality**: for a discrete valuation subring `A` of `K`
and a finite separable extension `L / K`, `∑_{B | A} e_B f_B = [L : K]`. -/
theorem dvr_separable_sum_ramification_inertia_eq_finrank {K L : Type*} [Field K] [Field L]
    [Algebra K L] [FiniteDimensional K L] [Algebra.IsSeparable K L] (A : ValuationSubring K)
    [IsDiscreteValuationRing A] :
    ∑ B ∈ (A.finite_extensions (L := L)).toFinset,
      B.ramificationIndexOver K * B.residueDegreeOver K = Module.finrank K L := by
  classical
  let S := integralClosure A L
  let m := maximalIdeal A
  have hS_dom : IsDomain S := (IsIntegralClosure.algebraMap_injective S A L).isDomain
  have hS : IsDedekindDomain S := IsIntegralClosure.isDedekindDomain A K L S
  have hS_fin : Module.Finite A S := IsIntegralClosure.finite A K L S
  have hS_frac : IsFractionRing S L := IsIntegralClosure.isFractionRing_of_finite_extension A K L S
  have hm_ne_bot : m ≠ ⊥ := IsDiscreteValuationRing.not_a_field A
  have hm_prime : m.IsPrime := (maximalIdeal.isMaximal A).isPrime
  have hS_tf : Module.IsTorsionFree A S :=
    Function.Injective.moduleIsTorsionFree ((Algebra.linearMap S L).restrictScalars A)
      (IsFractionRing.injective S L) (map_smul _)
  let vA : IsDedekindDomain.HeightOneSpectrum A := ⟨m, hm_prime, hm_ne_bot⟩
  let eqv := (Set.equivOfEq (IsDedekindDomain.coe_primesOverFinset hm_ne_bot S)).trans
    (dvrPrimesOverEquivExtensions (L := L) A)
  let finEqv : IsDedekindDomain.primesOverFinset m S ≃
      (A.finite_extensions (L := L)).toFinset :=
    eqv.trans ⟨fun B ↦ ⟨B.1, (A.finite_extensions (L := L)).mem_toFinset.mpr B.2⟩,
      fun B ↦ ⟨B.1, (A.finite_extensions (L := L)).mem_toFinset.mp B.2⟩,
      fun _ ↦ Subtype.ext rfl, fun _ ↦ Subtype.ext rfl⟩
  have hsum : ∑ B ∈ (A.finite_extensions (L := L)).toFinset,
        B.ramificationIndexOver K * B.residueDegreeOver K =
      ∑ P ∈ IsDedekindDomain.primesOverFinset m S, P.ramificationIdx A * P.inertiaDeg A := by
    rw [← Finset.sum_coe_sort (A.finite_extensions (L := L)).toFinset,
      ← Finset.sum_coe_sort (IsDedekindDomain.primesOverFinset m S)]
    refine (Finset.sum_equiv finEqv (fun _ ↦ by simp) fun P _ ↦ ?_).symm
    have hP_mem : P.1 ∈ m.primesOver S :=
      (IsDedekindDomain.mem_primesOverFinset_iff hm_ne_bot S).mp P.2
    let vP := heightOneSpectrumOfPrimesOver A ⟨P.1, hP_mem⟩
    have hP_over : vP.asIdeal.LiesOver vA.asIdeal := hP_mem.2
    have hB_eq : (finEqv P).1 =
        IsDedekindDomain.HeightOneSpectrum.valuationSubringAtPrime L vP := by
      ext x
      rw [show (finEqv P).1 = (dvrPrimesOverToExtension A ⟨P.1, hP_mem⟩).1 from rfl,
        mem_dvrPrimesOverToExtension_iff]
      exact ⟨fun ⟨a, s, hs, hax⟩ ↦ ⟨a, s, hs, hax⟩, fun ⟨a, s, hs, hax⟩ ↦ ⟨a, s, hs, hax⟩⟩
    have he := heightOneSpectrum_ramificationIndexOver_eq K L vA vP
    have hf := heightOneSpectrum_residueDegreeOver_eq A vP (eqv P).2
    rw [hB_eq, he, hf]
    rfl
  rw [hsum]
  exact dedekind_sum_ramification_inertia_eq_finrank (R := ↥A) (S := ↥S) (K := K) (L := L) m
    hm_ne_bot

/-- **Vanishing of defect for DVRs in finite separable extensions**: if `A` is a discrete
valuation subring of `K` and `L / K` is finite separable, then
`valuationExtensionDefect A L = 0`. -/
theorem dvr_valuationExtensionDefect_eq_zero {K L : Type*} [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] [Algebra.IsSeparable K L] (A : ValuationSubring K)
    [IsDiscreteValuationRing A] :
    valuationExtensionDefect A L = 0 :=
  (valuationExtensionDefect_eq_zero_iff A).mpr
    (dvr_separable_sum_ramification_inertia_eq_finrank A)

end DedekindAndDVR

/-! ### 3. Concrete Splitting vs. Inert Example over `ℚ` -/

section Witness

open Polynomial in
-- Concrete splitting vs. inert example over `ℚ`: for `L = AdjoinRoot (X ^ 2 - C 6 : ℚ[X])`,
-- `[L : ℚ] = 2`, the `5`-adic valuation subring `ratFiveValuationSubring` splits with
-- `(g, e, f) = (2, 1, 1)` and `∑ e_B f_B = 2` (so `δ = 0`), while the trivial valuation `⊤` stays
-- inert with `(g, e, f) = (1, 1, 2)` and `δ = 0`.
example :
    let L := AdjoinRoot (X ^ 2 - C 6 : ℚ[X])
    have : Fact (Irreducible (X ^ 2 - C 6 : ℚ[X])) :=
      ⟨ValuationSubring.irreducible_X_sq_sub_six_rat⟩
    have : FiniteDimensional ℚ L :=
      (AdjoinRoot.powerBasis ValuationSubring.irreducible_X_sq_sub_six_rat.ne_zero).finite
    Module.finrank ℚ L = 2 ∧
      (ValuationSubring.ratFiveValuationSubring.extensionCount L = 2 ∧
        ∀ B ∈ ValuationSubring.ratFiveValuationSubring.extensions L,
          B.ramificationIndexOver ℚ = 1 ∧ B.residueDegreeOver ℚ = 1) ∧
      ∑ B ∈ (ValuationSubring.ratFiveValuationSubring.finite_extensions (L := L)).toFinset,
        B.ramificationIndexOver ℚ * B.residueDegreeOver ℚ = 2 ∧
      valuationExtensionDefect ValuationSubring.ratFiveValuationSubring L = 0 ∧
      ((⊤ : ValuationSubring ℚ).extensionCount L = 1 ∧
        (⊤ : ValuationSubring ℚ).extensions L = {(⊤ : ValuationSubring L)} ∧
        (⊤ : ValuationSubring L).ramificationIndexOver ℚ = 1 ∧
        (⊤ : ValuationSubring L).residueDegreeOver ℚ = 2) ∧
      valuationExtensionDefect (⊤ : ValuationSubring ℚ) L = 0 := by
  classical
  intro L _ _
  have hfin : Module.finrank ℚ L = 2 := by
    rw [(AdjoinRoot.powerBasis ValuationSubring.irreducible_X_sq_sub_six_rat.ne_zero).finrank,
      AdjoinRoot.powerBasis_dim]
    compute_degree!
  obtain ⟨_, hsplit, htop⟩ := ValuationSubring.galois_adjoinRoot_six_witnesses
  have hg5 : ValuationSubring.ratFiveValuationSubring.extensionCount L = 2 :=
    ValuationSubring.extensionCount_ratFiveValuationSubring_eq_two
  have hef5 : ∀ B ∈ ValuationSubring.ratFiveValuationSubring.extensions L,
      B.ramificationIndexOver ℚ = 1 ∧ B.residueDegreeOver ℚ = 1 := by
    intro B hBext
    have : ValuationSubring.ratFiveValuationSubring.valuation.HasExtension B.valuation :=
      (ValuationSubring.ratFiveValuationSubring.hasExtension_valuation_iff B).mpr hBext
    obtain ⟨_, he1, hf1, _⟩ := hsplit B
    exact ⟨(ValuationSubring.ratFiveValuationSubring.ramificationIndex_eq_ramificationIndexOver
        B).symm.trans he1,
      (ValuationSubring.ratFiveValuationSubring.residueDegree_eq_residueDegreeOver
        B).symm.trans hf1⟩
  have hsum5 :
      ∑ B ∈ (ValuationSubring.ratFiveValuationSubring.finite_extensions (L := L)).toFinset,
        B.ramificationIndexOver ℚ * B.residueDegreeOver ℚ = 2 := by
    have hconst : ∀ B ∈ (ValuationSubring.ratFiveValuationSubring.finite_extensions
        (L := L)).toFinset,
        B.ramificationIndexOver ℚ * B.residueDegreeOver ℚ = 1 := by
      intro B hB
      obtain ⟨he1, hf1⟩ := hef5 B
        ((ValuationSubring.ratFiveValuationSubring.finite_extensions (L := L)).mem_toFinset.mp hB)
      rw [he1, hf1, mul_one]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul, mul_one]
    have hcard : (ValuationSubring.ratFiveValuationSubring.finite_extensions
        (L := L)).toFinset.card =
        ValuationSubring.ratFiveValuationSubring.extensionCount L := by
      rw [ValuationSubring.extensionCount_def, Nat.card_coe_set_eq,
        Set.ncard_eq_toFinset_card _
          (ValuationSubring.ratFiveValuationSubring.finite_extensions (L := L))]
    rw [hcard, hg5]
  have hdef5 : valuationExtensionDefect ValuationSubring.ratFiveValuationSubring L = 0 :=
    (valuationExtensionDefect_eq_zero_iff ValuationSubring.ratFiveValuationSubring).mpr
      (hsum5.trans hfin.symm)
  let T : ValuationSubring ℚ := ⊤
  have hT_ext : (⊤ : ValuationSubring L) ∈ T.extensions L :=
    ValuationSubring.mem_extensions_iff.mpr (by ext x; simp only [ValuationSubring.mem_comap,
      ValuationSubring.mem_top, T])
  have hT_mem : (⊤ : ValuationSubring L) ∈ (T.finite_extensions (L := L)).toFinset :=
    (T.finite_extensions (L := L)).mem_toFinset.mpr hT_ext
  have hT_card : (T.finite_extensions (L := L)).toFinset.card = 1 := by
    rw [← Set.ncard_eq_toFinset_card _ (T.finite_extensions (L := L)),
      ← Nat.card_coe_set_eq, ← ValuationSubring.extensionCount_def]
    exact htop.1
  have hT_set : (T.finite_extensions (L := L)).toFinset = {(⊤ : ValuationSubring L)} := by
    obtain ⟨B₀, hB₀⟩ := Finset.card_eq_one.mp hT_card
    rw [hB₀, Finset.mem_singleton] at hT_mem
    rw [hB₀, ← hT_mem]
  have hT_exts : T.extensions L = {(⊤ : ValuationSubring L)} := by
    ext B
    rw [← (T.finite_extensions (L := L)).mem_toFinset, hT_set, Finset.mem_singleton,
      Set.mem_singleton_iff]
  have : T.valuation.HasExtension (⊤ : ValuationSubring L).valuation :=
    (T.hasExtension_valuation_iff ⊤).mpr hT_ext
  have heTop : (⊤ : ValuationSubring L).ramificationIndexOver ℚ = 1 :=
    (T.ramificationIndex_eq_ramificationIndexOver (⊤ : ValuationSubring L)).symm.trans htop.2.1
  have hfTop : (⊤ : ValuationSubring L).residueDegreeOver ℚ = 2 :=
    (T.residueDegree_eq_residueDegreeOver (⊤ : ValuationSubring L)).symm.trans htop.2.2.1
  have hdefTop : valuationExtensionDefect T L = 0 := by
    rw [valuationExtensionDefect_eq_zero_iff, hT_set, Finset.sum_singleton, heTop, hfTop, one_mul,
      hfin]
  exact ⟨hfin, ⟨hg5, hef5⟩, hsum5, hdef5, ⟨htop.1, hT_exts, heTop, hfTop⟩, hdefTop⟩

end Witness

end PaperLib.FieldTheory.Valuation
