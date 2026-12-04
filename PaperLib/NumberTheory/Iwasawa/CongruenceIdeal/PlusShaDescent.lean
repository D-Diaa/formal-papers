/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.NumberTheory.Padics.HeightOneSpectrum
public import PaperLib.NumberTheory.Automorphic.CongruenceIdeal.EisensteinCongruence
public import PaperLib.NumberTheory.GaloisDeformation.ThornePatching.ShaSelmerCocycle
public import PaperLib.NumberTheory.Automorphic.CongruenceIdeal.EisensteinCongruenceRank
public import PaperLib.NumberTheory.Iwasawa.CongruenceIdeal.AdmissiblePrimeArithmetic
public import PaperLib.NumberTheory.Iwasawa.ShafarevichDuality
public import PaperLib.NumberTheory.Iwasawa.SouleVoronoiTower.TateShafarevichEnlarge

import Mathlib.Algebra.CharP.Algebra
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.FieldTheory.Galois.Profinite
import Mathlib.GroupTheory.PGroup
import Mathlib.NumberTheory.RamificationInertia.Unramified
import Mathlib.RingTheory.Artinian.Module
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Length
import Mathlib.RingTheory.RamificationInertia.Ramification
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Cyclotomic.Surjectivity
import TauCeti.NumberTheory.NumberField.RamifiedPrimes
import TauCeti.RingTheory.DedekindDomain.AdicValuation.RamificationIndex
import TauCeti.RingTheory.Polynomial.Cyclotomic.PrimePow

/-! # Abelian-CM Plus Shafarevich–Tate Descent, Character/Sylow Filtration & Polarized Embedding
Minimal-ramification reduction, finiteness criteria, abelian Galois character / $\ell$-Sylow length
descent, and concrete polarized $\mathrm{U}(3)$ adjoint Selmer embedding for
`plusTateShafarevich ℓ E (primesAboveSet E (2 * N * ℓ)) _ e`, under standard Lean axioms.
## References
* J. Bellaïche & G. Chenevier, *Astérisque* **324** (2009); J. Neukirch, A. Schmidt & K. Wingberg,
  *Cohomology of Number Fields*, Springer (2008); J. A. Thorne, *J. Inst. Math. Jussieu* **11**
  (2012), 855–920. -/
public section
noncomputable section
universe u
open IsDedekindDomain Module NumberField TauCeti _root_.ValuativeRel ContCohomology
open scoped AdicCompletionExtension BigOperators Matrix NumberField Polynomial Topology
open Field (absoluteGaloisGroup)
open PaperLib.NumberTheory PaperLib.NumberTheory.Automorphic.CongruenceIdeal
  PaperLib.NumberTheory.Iwasawa.CongruenceIdeal PaperLib.NumberTheory.Iwasawa.CyclotomicTwist
  PaperLib.NumberTheory.Iwasawa.SouleVoronoiTower.TateShafarevichEnlarge
  PaperLib.NumberTheory.GaloisDeformation.ThornePatching
  PaperLib.NumberTheory.GaloisDeformation.UnitaryCrystallineSelmer
  _root_.NumberTheory.CrystallineGMASelmerFitting PaperLib.GaloisDeformation
  _root_.GaloisDeformation _root_.NumberTheory
namespace PaperLib.NumberTheory.Iwasawa.CongruenceIdeal.PlusShaDescent
attribute [local instance] ModPowTateTwist.instAddCommGroup ModPowTateTwist.instTopologicalSpace
  ModPowTateTwist.instDiscreteTopology ModPowTateTwist.instIsTopologicalAddGroup
  ModPowTateTwist.instSubsingletonZero ModPowTateTwist.instSMulG
  ModPowTateTwist.instDistribMulActionG ModPowTateTwist.instContinuousSMulG
private abbrev Pl (E : Type*) [Field E] := HeightOneSpectrum (𝓞 E)
private abbrev GAbs := @Field.absoluteGaloisGroup
private abbrev urGal := @unramifiedOutsideGaloisGroup
private abbrev urChar := @unramifiedOutsideCyclotomicChar
private abbrev urMk := @unramifiedOutsideMk
private abbrev DivT := @DivisiblePadicTateTwist
private abbrev IDivT := @Iwasawa.DivisiblePadicTateTwist
private abbrev ModT := @ModPowTateTwist
private abbrev CZ1 := @ContCohomology.Z1
private abbrev LocCyc := @localCyclotomicCharacter
private abbrev CLocCyc := @continuousLocalCyclotomicCharacter
private abbrev divEx := @divisibleTorsionExact
private abbrev cmC := @cmConjGalContHom
private abbrev prS := @primesAboveSet
private abbrev pSha := @plusTateShafarevich
private abbrev u2Z := @PadicInt.unitsToZModPow
/-! ### Section 1: Radical Prime-Set Reduction and $S$-Enlargement Invariance -/
/-- **Radical Prime-Set Invariance**: `primesAboveSet E m = primesAboveSet E (natRadical m)`. -/
theorem primesAboveSet_eq_primesAboveSet_natRadical {E : Type*} [Field E]
    {m : ℕ} (hm : 1 ≤ m) : primesAboveSet E m = primesAboveSet E (natRadical m) := by
  have hm0 := Nat.pos_iff_ne_zero.mp hm; have hrad0 := Nat.pos_iff_ne_zero.mp (one_le_natRadical m)
  have hdvd : m ∣ natRadical m ^ m := (Nat.factorization_le_iff_dvd hm0 (pow_ne_zero m hrad0)).mp
    fun p ↦ by
      by_cases hpm : p ∣ m
      · by_cases hp : p.Prime
        · rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
          exact ((Nat.lt_pow_self hp.one_lt).le.trans (Nat.le_of_dvd (by omega)
            (Nat.ordProj_dvd m p))).trans (Nat.le_mul_of_pos_right m
              ((hp.dvd_iff_one_le_factorization hrad0).mp
                ((prime_dvd_natRadical_iff hp hm0).mpr hpm)))
        · simp [Nat.factorization_eq_zero_of_not_prime m hp]
      · simp [Nat.factorization_eq_zero_of_not_dvd hpm]
  ext v; simp only [mem_primesAboveSet_iff]
  exact ⟨fun hvm ↦ let ⟨_, hk⟩ := hdvd; v.isPrime.mem_of_pow_mem m (by
      simpa only [Nat.cast_pow] using (by rw [hk, Nat.cast_mul]; exact Ideal.mul_mem_right _ _ hvm :
        ((natRadical m ^ m : ℕ) : 𝓞 E) ∈ v.asIdeal)),
    fun hvrad ↦ let ⟨_, hk⟩ := (natRadical_def m ▸ Nat.prod_primeFactors_dvd m : natRadical m ∣ m)
      by rw [hk, Nat.cast_mul]; exact Ideal.mul_mem_right _ _ hvrad⟩
/-- **Level-Radical Prime-Set Identity** for `2 * N * ℓ`. -/
theorem primesAboveSet_two_mul_eq_natRadical {E : Type*} [Field E]
    {N ℓ : ℕ} (hN : 1 ≤ N) (hℓ : 1 ≤ ℓ) :
    primesAboveSet E (2 * N * ℓ) = primesAboveSet E (natRadical (2 * N) * ℓ) := by
  have hrad := natRadical_eq_of_prime_dvd_iff (m := 2 * N * ℓ) (n := natRadical (2 * N) * ℓ)
    (by positivity) (mul_ne_zero (Nat.pos_iff_ne_zero.mp (one_le_natRadical _)) (by omega))
    fun p hp ↦ by simp only [hp.dvd_mul, prime_dvd_natRadical_iff hp (by omega : 2 * N ≠ 0)]
  rw [primesAboveSet_eq_primesAboveSet_natRadical (by nlinarith : 1 ≤ 2 * N * ℓ), hrad,
    ← primesAboveSet_eq_primesAboveSet_natRadical (Nat.mul_pos (one_le_natRadical _) (by omega))]
/-- Identification between `CongruenceIdeal.primesAboveSet` and `Iwasawa.primesAboveSet`. -/
theorem primesAboveSet_eq_iwasawa (E : Type*) [Field E] (ℓ : ℕ) :
    primesAboveSet E ℓ = Iwasawa.primesAboveSet E ℓ :=
  Set.ext fun _ ↦ by rw [mem_primesAboveSet_iff, Iwasawa.mem_primesAboveSet_iff]
/-- Monotonicity of `unramifiedOutsideMaximalField` under place-set inclusion. -/
theorem unramifiedOutsideMaximalField_mono {E : Type*} [Field E]
    {S₁ S₂ : Set (HeightOneSpectrum (𝓞 E))} (hS : S₁ ⊆ S₂) :
    unramifiedOutsideMaximalField E S₁ ≤ unramifiedOutsideMaximalField E S₂ := by
  rw [unramifiedOutsideMaximalField_def, unramifiedOutsideMaximalField_def]
  exact sSup_le_sSup fun _ ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, fun v hv ↦ h3 v fun h ↦ hv (hS h)⟩
private lemma restrictNormal_eq_one_of_mem_fixing {E : Type*} [Field E]
    (M : IntermediateField E (AlgebraicClosure E)) [Normal E M] {σ : Gal(AlgebraicClosure E/E)}
    (h : σ ∈ M.fixingSubgroup) : AlgEquiv.restrictNormalHom M σ = 1 :=
  AlgEquiv.ext fun x ↦ Subtype.ext ((AlgEquiv.restrictNormal_commutes σ M x).trans (h x))
private lemma urMk_inertia_one {E : Type u} [Field E] [NumberField E] {S : Set (Pl E)} {v : Pl E}
    (hv : v ∉ S) {τ : GAbs (v.adicCompletion E)} (hτ : τ ∈ inertiaSubgroup (v.adicCompletion E)) :
    urMk E S (Field.absoluteGaloisGroup.map (algebraMap E (v.adicCompletion E)) τ) = 1 := by
  let σE : Gal(AlgebraicClosure E/E) := Field.absoluteGaloisGroup.map (algebraMap E _) τ
  rw [unramifiedOutsideMk_apply]; apply restrictNormal_eq_one_of_mem_fixing
  have heq := ((unramifiedOutsideMaximalField_def E S).trans (ramifiedMaxField_def E S).symm).trans
    (sSup_eq_iSup' (ramifiedGenSet E S))
  change σE ∈ (unramifiedOutsideMaximalField E S).fixingSubgroup
  rw [heq, IntermediateField.fixingSubgroup_iSup, Subgroup.mem_iInf]
  rintro ⟨L, _, _, hurL⟩; exact (isUnramifiedIn_iff_inertia_le L v).mp (hurL v hv) τ hτ
private lemma subextRes_urMk {E : Type*} [Field E] {S₁ S₂ : Set (Pl E)} (hS : S₁ ⊆ S₂)
    (σ : GAbs E) : subextResHom (unramifiedOutsideMaximalField_mono hS) (urMk E S₂ σ) =
    urMk E S₁ σ := by
  rw [unramifiedOutsideMk_apply, subextResHom_restrictNormal (unramifiedOutsideMaximalField_mono hS)
    (σ : Gal(AlgebraicClosure E/E)), ← unramifiedOutsideMk_apply]
/-- **Canonical Carrier Identification** between `tateShafarevichPadicMod` and `Iwasawa` Sha. -/
@[expose] def tateShafarevichPadicModEquivIwasawa (ℓ : ℕ) [Fact ℓ.Prime] (E : Type*) [Field E]
    [NumberField E] (S : Set (HeightOneSpectrum (𝓞 E))) (hSℓ : primesAboveSet E ℓ ⊆ S) (j : ℤ) :
    tateShafarevichPadicMod ℓ E S hSℓ j ≃+
      Iwasawa.unramifiedOutsideTateShafarevich ℓ E S ((primesAboveSet_eq_iwasawa E ℓ) ▸ hSℓ) j := by
  let hSℓ' : Iwasawa.primesAboveSet E ℓ ⊆ S := (primesAboveSet_eq_iwasawa E ℓ) ▸ hSℓ
  have hM := (unramifiedOutsideMaximalField_def E S).trans
    (Iwasawa.unramifiedOutsideMaximalField_def E S).symm
  let rF := subextResHom hM.le; let rB := subextResHom hM.symm.le
  have hr (σ) : rF (Iwasawa.unramifiedOutsideMk E S σ) = unramifiedOutsideMk E S σ := by
    rw [Iwasawa.unramifiedOutsideMk_apply, subextResHom_restrictNormal hM.le
      (σ : Gal(AlgebraicClosure E/E)), ← unramifiedOutsideMk_apply]
  have hrb (σ) : rB (unramifiedOutsideMk E S σ) = Iwasawa.unramifiedOutsideMk E S σ := by
    rw [unramifiedOutsideMk_apply, subextResHom_restrictNormal hM.symm.le
      (σ : Gal(AlgebraicClosure E/E)), ← Iwasawa.unramifiedOutsideMk_apply]
  let φG : Iwasawa.unramifiedOutsideGaloisGroup E S ≃ₜ* unramifiedOutsideGaloisGroup E S :=
    { toFun := rF, invFun := rB, map_mul' := rF.map_mul, continuous_toFun := rF.continuous
      continuous_invFun := rB.continuous
      left_inv := fun g ↦ let ⟨σ, h⟩ := Iwasawa.surjective_unramifiedOutsideMk E S g
        h ▸ (congrArg rB (hr σ)).trans (hrb σ)
      right_inv := fun g ↦ let ⟨σ, h⟩ := surjective_unramifiedOutsideMk E S g
        h ▸ (congrArg rF (hrb σ)).trans (hr σ) }
  let φH : Iwasawa.unramifiedOutsideGaloisGroup E S →ₜ* unramifiedOutsideGaloisGroup E S := φG
  let eC : DivisiblePadicTateTwist (unramifiedOutsideCyclotomicChar ℓ E S hSℓ) j ≃+
      Iwasawa.DivisiblePadicTateTwist (Iwasawa.unramifiedOutsideCyclotomicChar ℓ E S hSℓ') j :=
    { toFun := fun x ↦ ⟨x.val⟩, invFun := fun y ↦ ⟨y.val⟩, left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl, map_add' := fun _ _ ↦ rfl }
  have heq (g x) : eC (φH g • x) = g • eC x := by
    obtain ⟨σ, rfl⟩ := Iwasawa.surjective_unramifiedOutsideMk E S g
    ext1; change ((_ ^ j : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) • x.val = ((_ ^ j : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) • x.val
    rw [show φH _ = unramifiedOutsideMk E S σ from hr σ, unramifiedOutsideCyclotomicChar_mk,
      Iwasawa.unramifiedOutsideCyclotomicChar_mk]
  let eH1 := explicitMap1Equiv _ _ _ _ φG eC continuous_of_discreteTopology
    continuous_of_discreteTopology heq
  have hval (c g) : ((cocyclesMap1 _ _ _ _ φH eC.toAddMonoidHom continuous_of_discreteTopology
      heq c).1 g).val = (c.1 (φH g)).val :=
    congrArg Iwasawa.DivisiblePadicTateTwist.val (cocyclesMap1_apply _ _ _ _ _ _ _ _ c g)
  have hloc (x) : x ∈ unramifiedOutsideTateShafarevich ℓ E S hSℓ j ↔
      eH1 x ∈ Iwasawa.unramifiedOutsideTateShafarevich ℓ E S hSℓ' j := by
    induction x using QuotientAddGroup.induction_on with | _ c =>
    rw [mem_unramifiedOutsideTateShafarevich_iff, Iwasawa.mem_unramifiedOutsideTateShafarevich_iff]
    refine forall_congr' fun v ↦ ?_
    rw [show eH1 (QuotientAddGroup.mk c) = QuotientAddGroup.mk (cocyclesMap1 _ _ _ _ φH
        eC.toAddMonoidHom continuous_of_discreteTopology heq c) from
      (explicitMap1Equiv_apply _ _ _ _ φG eC _ _ heq _).trans (explicitMap1_mk _ _ _ _ _ _ _ _ c),
      explicitMap1_mk, explicitMap1_mk, H1pi_eq_zero_iff, H1pi_eq_zero_iff, mem_B1_iff, mem_B1_iff]
    refine ⟨fun ⟨m, hm⟩ ↦ ⟨⟨m.val⟩, fun h ↦ by
      have h1 := congrArg DivisiblePadicTateTwist.val (hm h); rw [cocyclesMap1_apply] at h1
      ext1; rw [cocyclesMap1_apply]
      exact h1.trans ((congrArg (fun u ↦ (c.1 u).val) (hr _).symm).trans (hval c _).symm)⟩,
      fun ⟨m, hm⟩ ↦ ⟨⟨m.val⟩, fun h ↦ by
        have h1 := congrArg Iwasawa.DivisiblePadicTateTwist.val (hm h)
        rw [cocyclesMap1_apply] at h1; ext1; rw [cocyclesMap1_apply]
        exact (h1.trans (hval c _)).trans (congrArg (fun u ↦ (c.1 u).val) (hr _))⟩⟩
  exact ⟨⟨fun x ↦ ⟨eH1 x.1, (hloc x.1).mp x.2⟩,
    fun y ↦ ⟨eH1.symm y.1, (hloc _).mpr (by rw [eH1.apply_symm_apply]; exact y.2)⟩,
    fun x ↦ Subtype.ext (eH1.symm_apply_apply x.1), fun y ↦ Subtype.ext (eH1.apply_symm_apply y.1)⟩,
    fun a b ↦ Subtype.ext (eH1.map_add a.1 b.1)⟩
section Enlarge
variable {ℓ : ℕ} [Fact ℓ.Prime] {E : Type*} [Field E] [NumberField E]
  {S₁ S₂ : Set (HeightOneSpectrum (𝓞 E))}
/-- **Unconditional $S$-Enlargement Additive Isomorphism on `tateShafarevichPadicMod`**. -/
@[expose] def tateShafarevichPadicModEnlargeAddEquiv (hS₁ℓ : primesAboveSet E ℓ ⊆ S₁)
    (hS : S₁ ⊆ S₂) {j : ℤ} (hj : j ≠ 0) :
    tateShafarevichPadicMod ℓ E S₁ hS₁ℓ j ≃+ tateShafarevichPadicMod ℓ E S₂ (hS₁ℓ.trans hS) j := by
  let hS₁ℓ' : Iwasawa.primesAboveSet E ℓ ⊆ S₁ := (primesAboveSet_eq_iwasawa E ℓ) ▸ hS₁ℓ
  have hM (S : Set (HeightOneSpectrum (𝓞 E))) :=
    (Iwasawa.unramifiedOutsideMaximalField_def E S).trans (ramifiedMaxField_def E S).symm
  have hSha (S : Set (HeightOneSpectrum (𝓞 E))) (hSℓ : Iwasawa.primesAboveSet E ℓ ⊆ S) (x) :
      x ∈ Iwasawa.unramifiedOutsideTateShafarevich ℓ E S hSℓ j ↔
        ∀ v : S, ramifiedLocalRes (Iwasawa.unramifiedOutsideCyclotomicChar ℓ E S hSℓ)
          (unramifiedOutsideChar_mk ℓ E S hSℓ) j v.1 x = 0 := by
    rw [Iwasawa.mem_unramifiedOutsideTateShafarevich_iff]; refine forall_congr' fun v ↦ ?_
    induction x using QuotientAddGroup.induction_on with | _ c =>
    rw [show ramifiedLocalRes _ _ j v.1 (QuotientAddGroup.mk c) = explicitMap1 _ _ _ _ _ _ _ _ _
      from rfl, explicitMap1_mk, explicitMap1_mk]
    exact Iff.of_eq (congrArg (· = 0) (congrArg QuotientAddGroup.mk (Subtype.ext (funext fun _ ↦ by
      rw [cocyclesMap1_apply, cocyclesMap1_apply]; exact Iwasawa.DivisiblePadicTateTwist.ext
        (congrArg (fun g ↦ (c.1 g).val) (Iwasawa.unramifiedOutsideMk_apply E S _))))))
  exact (tateShafarevichPadicModEquivIwasawa ℓ E S₁ hS₁ℓ j).trans
    ((outsideEnlargeEquiv ℓ E hS₁ℓ' hS hj (hM S₁) (hM S₂) (hSha S₁ hS₁ℓ')
      (hSha S₂ (hS₁ℓ'.trans hS))).trans (tateShafarevichPadicModEquivIwasawa ℓ E S₂ _ j).symm)
private lemma inflEnlarge_eq (hS₁ℓ : prS E ℓ ⊆ S₁) (hS : S₁ ⊆ S₂) (j : ℤ) (g : urGal E S₂)
    (x : DivT (urChar ℓ E S₁ hS₁ℓ) j) :
    (⟨(subextResHom (unramifiedOutsideMaximalField_mono hS) g • x).val⟩ :
      DivT (urChar ℓ E S₂ (hS₁ℓ.trans hS)) j) = g • ⟨x.val⟩ := by
  obtain ⟨σ, rfl⟩ := surjective_unramifiedOutsideMk E S₂ g
  ext1; change ((_ ^ j : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) • x.val = _
  rw [subextRes_urMk hS σ, unramifiedOutsideCyclotomicChar_mk, DivisiblePadicTateTwist.val_smul,
    unramifiedOutsideCyclotomicChar_mk]
private def inflEnlargeMap (hS₁ℓ : prS E ℓ ⊆ S₁) (hS : S₁ ⊆ S₂) (j : ℤ) :
    H1 (urGal E S₁) (DivT (urChar ℓ E S₁ hS₁ℓ) j) →+
      H1 (urGal E S₂) (DivT (urChar ℓ E S₂ (hS₁ℓ.trans hS)) j) :=
  explicitMap1 _ _ _ _ (subextResHom (unramifiedOutsideMaximalField_mono hS))
    ⟨⟨fun x ↦ ⟨x.val⟩, rfl⟩, fun _ _ ↦ rfl⟩ continuous_of_discreteTopology
    (inflEnlarge_eq hS₁ℓ hS j)
private lemma inflEnlargeMap_mem (hS₁ℓ : primesAboveSet E ℓ ⊆ S₁) (hS : S₁ ⊆ S₂) {j : ℤ}
    (hj : j ≠ 0) {x : H1 (urGal E S₁) (DivT (urChar ℓ E S₁ hS₁ℓ) j)}
    (hx : x ∈ unramifiedOutsideTateShafarevich ℓ E S₁ hS₁ℓ j) :
    inflEnlargeMap hS₁ℓ hS j x ∈ unramifiedOutsideTateShafarevich ℓ E S₂ (hS₁ℓ.trans hS) j := by
  induction x using QuotientAddGroup.induction_on with | _ c =>
  rw [mem_unramifiedOutsideTateShafarevich_iff] at hx ⊢; intro ⟨v, _⟩; by_cases hv₁ : v ∈ S₁
  · rw [← hx ⟨v, hv₁⟩]; dsimp only [inflEnlargeMap]
    rw [explicitMap1_mk, explicitMap1_mk, explicitMap1_mk]
    exact congrArg QuotientAddGroup.mk (Subtype.ext (funext fun _ ↦ by
      simp only [cocyclesMap1_apply]
      exact DivisiblePadicTateTwist.ext (congrArg (fun g ↦ (c.1 g).val) (subextRes_urMk hS _))))
  · dsimp only [inflEnlargeMap]; rw [explicitMap1_mk, explicitMap1_mk]
    let cLoc : CZ1 (GAbs (v.adicCompletion E)) (IDivT (CLocCyc ℓ (v.adicCompletion E)) j) :=
      cocyclesMap1 _ _ _ _ ((urMk E S₁).comp (Field.absoluteGaloisGroup.map (algebraMap E _)))
        ⟨⟨fun y ↦ ⟨y.val⟩, rfl⟩, fun _ _ ↦ rfl⟩ continuous_of_discreteTopology (fun h y ↦ by
          ext1; change ((unramifiedOutsideCyclotomicChar ℓ E S₁ hS₁ℓ (unramifiedOutsideMk E S₁
            (Field.absoluteGaloisGroup.map (algebraMap E _) h)) ^ j : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) • y.val =
            ((CLocCyc ℓ (v.adicCompletion E) h ^ j : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) • y.val
          rw [unramifiedOutsideCyclotomicChar_mk, localCyclotomicCharacter_map,
            continuousLocalCyclotomicCharacter_apply]) c
    obtain ⟨m, hm⟩ := mem_B1_iff.mp (H1pi_eq_zero_iff.mp (local_unramified_h1_eq_zero (F := E)
      (v := v) (fun hm ↦ hv₁ (hS₁ℓ ((primesAboveSet_eq_iwasawa E ℓ).symm ▸ hm))) hj cLoc
      (fun τ hτ ↦ by
        rw [cocyclesMap1_apply]
        exact Iwasawa.DivisiblePadicTateTwist.ext
          ((congrArg (fun g ↦ (c.1 g).val) (urMk_inertia_one hv₁ hτ)).trans
            (congrArg DivisiblePadicTateTwist.val (map_one_of_mem_Z1 c.2))))))
    rw [H1pi_eq_zero_iff, mem_B1_iff]; refine ⟨⟨m.val⟩, fun h ↦ DivisiblePadicTateTwist.ext ?_⟩
    have hm' := congrArg Iwasawa.DivisiblePadicTateTwist.val (hm h)
    rw [cocyclesMap1_apply] at hm'; rw [cocyclesMap1_apply, cocyclesMap1_apply]
    exact hm'.trans (congrArg (fun g ↦ (c.1 g).val) (subextRes_urMk hS _).symm)
/-- **$\mathbb{Z}_\ell$-Linear $S$-Enlargement on `plusTateShafarevich`**. -/
theorem plusTateShafarevich_enlarge_linearEquiv [IsCMField E] (hS₁ℓ : primesAboveSet E ℓ ⊆ S₁)
    (hS : S₁ ⊆ S₂) {e : ℕ} (he : 1 ≤ e) :
    (∃ ι : plusTateShafarevich ℓ E S₁ hS₁ℓ e →ₗ[ℤ_[ℓ]]
        plusTateShafarevich ℓ E S₂ (hS₁ℓ.trans hS) e, Function.Injective ι) ∧
      (Finite (tateShafarevichPadicMod ℓ E S₁ hS₁ℓ (-(e : ℤ))) →
        Nonempty (plusTateShafarevich ℓ E S₁ hS₁ℓ e ≃ₗ[ℤ_[ℓ]]
          plusTateShafarevich ℓ E S₂ (hS₁ℓ.trans hS) e)) := by
  let infl := inflEnlargeMap hS₁ℓ hS (-(e : ℤ)); have hj : (-(e : ℤ)) ≠ 0 := by omega
  let fAmb : tateShafarevichPadicMod ℓ E S₁ hS₁ℓ (-(e : ℤ)) →ₗ[ℤ_[ℓ]]
      tateShafarevichPadicMod ℓ E S₂ (hS₁ℓ.trans hS) (-(e : ℤ)) :=
    { toFun := fun x ↦ ⟨infl x.1, inflEnlargeMap_mem hS₁ℓ hS hj x.2⟩
      map_add' := fun a b ↦ Subtype.ext (map_add infl a.1 b.1)
      map_smul' := fun z x ↦ Subtype.ext <| by
        have hsm (S : Set (Pl E)) (hSℓ : prS E ℓ ⊆ S)
            (y : tateShafarevichPadicMod ℓ E S hSℓ (-(e : ℤ))) :
            (z • y).1 = explicitMap1 _ _ _ _ (ContinuousMonoidHom.id _)
              { toFun := fun m ↦ ⟨z • m.val⟩, map_zero' := DivisiblePadicTateTwist.ext (smul_zero z)
                map_add' := fun a b ↦ DivisiblePadicTateTwist.ext (smul_add z a.val b.val) }
              continuous_of_discreteTopology
              (fun _ _ ↦ DivisiblePadicTateTwist.ext (smul_comm _ _ _)) y.1 := rfl
        let y : tateShafarevichPadicMod ℓ E S₂ (hS₁ℓ.trans hS) (-(e : ℤ)) :=
          ⟨infl x.1, inflEnlargeMap_mem hS₁ℓ hS hj x.2⟩
        change infl (z • x).1 = (z • y).1; obtain ⟨c, hc⟩ := QuotientAddGroup.mk_surjective x.1
        rw [hsm S₁ hS₁ℓ x, hsm S₂ (hS₁ℓ.trans hS)]; dsimp only [y, infl, inflEnlargeMap]
        rw [← hc, explicitMap1_mk, explicitMap1_mk, explicitMap1_mk, explicitMap1_mk]
        exact congrArg QuotientAddGroup.mk (Subtype.ext (funext fun _ ↦ by
          simp only [cocyclesMap1_apply]; rfl)) }
  have hinj : Function.Injective fAmb := (injective_iff_map_eq_zero fAmb).mpr fun x hx ↦ by
    obtain ⟨c, hc⟩ := QuotientAddGroup.mk_surjective x.1
    have hx1 : infl (QuotientAddGroup.mk c) = 0 := hc ▸ congrArg Subtype.val hx
    dsimp only [infl, inflEnlargeMap] at hx1
    obtain ⟨m, hm⟩ := mem_B1_iff.mp (H1pi_eq_zero_iff.mp (by rwa [explicitMap1_mk] at hx1))
    apply Subtype.ext; change x.1 = 0; rw [← hc, H1pi_eq_zero_iff, mem_B1_iff]
    refine ⟨⟨m.val⟩, fun g₁ ↦ DivisiblePadicTateTwist.ext ?_⟩
    obtain ⟨σ, rfl⟩ := surjective_unramifiedOutsideMk E S₁ g₁
    have h1 := congrArg DivisiblePadicTateTwist.val (hm (urMk E S₂ σ))
    rw [cocyclesMap1_apply] at h1
    change ((urChar ℓ E S₁ hS₁ℓ (urMk E S₁ σ) ^ (-(e : ℤ)) : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) • m.val - m.val = _
    rw [unramifiedOutsideCyclotomicChar_mk, ← unramifiedOutsideCyclotomicChar_mk ℓ E S₂ _ σ]
    exact h1.trans (congrArg (fun g ↦ (c.1 g).val) (subextRes_urMk hS σ))
  have hplus (x) : x ∈ pSha ℓ E S₁ hS₁ℓ e ↔ fAmb x ∈ pSha ℓ E S₂ (hS₁ℓ.trans hS) e := by
    obtain ⟨c, hc⟩ := QuotientAddGroup.mk_surjective x.1
    let c₂ := cocyclesMap1 _ _ _ (DivT (urChar ℓ E S₂ (hS₁ℓ.trans hS)) (-(e : ℤ)))
      (subextResHom (unramifiedOutsideMaximalField_mono hS))
      ⟨⟨fun z ↦ ⟨z.val⟩, rfl⟩, fun _ _ ↦ rfl⟩ continuous_of_discreteTopology
      (inflEnlarge_eq hS₁ℓ hS (-(e : ℤ))) c
    rw [mem_plusTateShafarevich_mk_iff c hc.symm, mem_plusTateShafarevich_mk_iff c₂
      (by change infl x.1 = _; rw [← hc]; exact explicitMap1_mk _ _ _ _ _ _ _ _ c)]
    have hv (σ) : (c₂.1 (urMk E S₂ σ)).val = (c.1 (urMk E S₁ σ)).val := by
      dsimp only [c₂]; rw [cocyclesMap1_apply]
      exact congrArg (fun u ↦ (c.1 u).val) (subextRes_urMk hS σ)
    exact exists_congr fun _ ↦ forall_congr' fun g ↦ by rw [hv (cmC E g), hv g]
  let ι : pSha ℓ E S₁ hS₁ℓ e →ₗ[ℤ_[ℓ]] pSha ℓ E S₂ (hS₁ℓ.trans hS) e :=
    ⟨⟨fun x ↦ ⟨fAmb x.1, (hplus x.1).mp x.2⟩, fun a b ↦ Subtype.ext (map_add fAmb a.1 b.1)⟩,
      fun r a ↦ Subtype.ext (map_smul fAmb r a.1)⟩
  have hι : Function.Injective ι := fun _ _ h ↦ Subtype.ext (hinj (congrArg Subtype.val h))
  refine ⟨⟨ι, hι⟩, fun hFin ↦ ?_⟩; let eAdd := tateShafarevichPadicModEnlargeAddEquiv hS₁ℓ hS hj
  have _ : Finite (tateShafarevichPadicMod ℓ E S₁ hS₁ℓ (-(e : ℤ))) := hFin
  have hbij := Finite.injective_iff_bijective.mp (eAdd.symm.injective.comp hinj)
  exact ⟨LinearEquiv.ofBijective ι ⟨hι, fun y ↦ let ⟨x, hx⟩ := hbij.2 (eAdd.symm y.1)
    let hfx : fAmb x = y.1 := eAdd.symm.injective hx
    ⟨⟨x, (hplus x).mpr (hfx.symm ▸ y.2)⟩, Subtype.ext hfx⟩⟩⟩
end Enlarge
/-- **Minimal-$S_\ell$ and Radical-Level Reduction of `plusTateShafarevich`**. -/
theorem plusTateShafarevich_minimal_and_radical_reduction (ℓ : ℕ) [hℓ : Fact ℓ.Prime]
    (E : Type*) [Field E] [NumberField E] [IsCMField E] {N e : ℕ} (hN : 1 ≤ N) (he : 1 ≤ e) :
    let S_all := primesAboveSet E (2 * N * ℓ); let Sℓ := primesAboveSet E ℓ
    let hS := primesAboveSet_le_mul_left E (2 * N) ℓ
    S_all = primesAboveSet E (natRadical (2 * N) * ℓ) ∧
      (Finite (tateShafarevichPadicMod ℓ E S_all hS (-(e : ℤ))) ↔
        Finite (tateShafarevichPadicMod ℓ E Sℓ Set.Subset.rfl (-(e : ℤ)))) ∧
      Nat.card (tateShafarevichPadicMod ℓ E S_all hS (-(e : ℤ))) =
        Nat.card (tateShafarevichPadicMod ℓ E Sℓ Set.Subset.rfl (-(e : ℤ))) ∧
      Module.length ℤ_[ℓ] (plusTateShafarevich ℓ E Sℓ Set.Subset.rfl e) ≤
        Module.length ℤ_[ℓ] (plusTateShafarevich ℓ E S_all hS e) ∧
      (Finite (tateShafarevichPadicMod ℓ E Sℓ Set.Subset.rfl (-(e : ℤ))) →
        Nonempty (plusTateShafarevich ℓ E S_all hS e ≃ₗ[ℤ_[ℓ]]
          plusTateShafarevich ℓ E Sℓ Set.Subset.rfl e) ∧
        Module.length ℤ_[ℓ] (plusTateShafarevich ℓ E S_all hS e) =
          Module.length ℤ_[ℓ] (plusTateShafarevich ℓ E Sℓ Set.Subset.rfl e) ∧
        Nat.card (plusTateShafarevich ℓ E S_all hS e) =
          Nat.card (plusTateShafarevich ℓ E Sℓ Set.Subset.rfl e)) := by
  let hS := primesAboveSet_le_mul_left E (2 * N) ℓ
  let eAmb := (tateShafarevichPadicModEnlargeAddEquiv (ℓ := ℓ) (E := E) Set.Subset.rfl hS
    (by omega : (-(e : ℤ)) ≠ 0)).symm
  obtain ⟨⟨ιPlus, hι⟩, hEq⟩ :=
    plusTateShafarevich_enlarge_linearEquiv (ℓ := ℓ) (E := E) Set.Subset.rfl hS he
  refine ⟨primesAboveSet_two_mul_eq_natRadical hN hℓ.out.one_le, eAmb.toEquiv.finite_iff,
    Nat.card_congr eAmb.toEquiv, Module.length_le_of_injective ιPlus hι, fun hFin ↦
      let ⟨eMin⟩ := hEq hFin; ⟨⟨eMin.symm⟩, eMin.symm.length_eq, Nat.card_congr eMin.symm.toEquiv⟩⟩
/-! ### Section 2: Bounded-Exponent, Minimal-$S_\ell$ Poitou–Tate $H^2$, and `OddSha` Criteria -/
/-- **Bounded-Exponent Finiteness Criterion for `plusTateShafarevich`**. -/
theorem finite_plusTateShafarevich_iff_bounded_exponent (ℓ : ℕ) [hℓ : Fact ℓ.Prime]
    (E : Type*) [Field E] [NumberField E] [IsCMField E] {S : Set (HeightOneSpectrum (𝓞 E))}
    (hSfin : S.Finite) (hSℓ : primesAboveSet E ℓ ⊆ S) (e : ℕ) :
    (Finite (plusTateShafarevich ℓ E S hSℓ e) ↔
      ∃ N : ℕ, ∀ x : plusTateShafarevich ℓ E S hSℓ e, ℓ ^ N • x = 0) ∧
    (Finite (plusTateShafarevich ℓ E S hSℓ e) →
      Module.length ℤ_[ℓ] (plusTateShafarevich ℓ E S hSℓ e) ≠ ⊤) := by
  let hSℓ' : Iwasawa.primesAboveSet E ℓ ⊆ S := (primesAboveSet_eq_iwasawa E ℓ) ▸ hSℓ
  let eSha := tateShafarevichPadicModEquivIwasawa ℓ E S hSℓ (-(e : ℤ))
  let ιMap := ((Iwasawa.unramifiedOutsideTateShafarevich ℓ E S hSℓ' (-(e : ℤ))).subtype.comp
      eSha.toAddMonoidHom).comp (pSha ℓ E S hSℓ e).toAddSubgroup.subtype
  let W := ιMap.range
  let eW : pSha ℓ E S hSℓ e ≃+ W := AddEquiv.ofBijective
    ({ toFun := fun x ↦ ⟨ιMap x, ⟨x, rfl⟩⟩, map_zero' := Subtype.ext (map_zero ιMap)
       map_add' := fun a b ↦ Subtype.ext (map_add ιMap a b) } : pSha ℓ E S hSℓ e →+ W)
    ⟨fun _ _ h ↦ Subtype.ext (eSha.injective (Subtype.ext (congrArg (fun z : W ↦ z.1) h))),
     fun ⟨_, x, hx⟩ ↦ ⟨x, Subtype.ext hx⟩⟩
  have hH1fin (n : ℕ) : Finite (H1 (Iwasawa.unramifiedOutsideGaloisGroup E S)
      (ModT (Iwasawa.unramifiedOutsideCyclotomicChar ℓ E S hSℓ') (-(e : ℤ)) n)) := by
    have _ := Iwasawa.finite_H1_modPadicTateTwist ℓ hSfin hSℓ' n (-(e : ℤ))
    let G_S := Iwasawa.unramifiedOutsideGaloisGroup E S
    let χI := Iwasawa.unramifiedOutsideCyclotomicChar ℓ E S hSℓ'
    exact Finite.of_equiv _ (explicitMap1Equiv G_S (ModT χI (-(e : ℤ)) n) G_S
      (Iwasawa.ModPadicTateTwist χI n (-(e : ℤ))) (ContinuousMulEquiv.refl G_S)
      { toFun := fun x ↦ ⟨x.val⟩, invFun := fun y ↦ ⟨y.val⟩, left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl, map_add' := fun _ _ ↦ rfl }
      continuous_of_discreteTopology continuous_of_discreteTopology fun g x ↦ by
        ext1; change (g • x).val = (g • (⟨x.val⟩ : Iwasawa.ModPadicTateTwist χI n (-(e : ℤ)))).val
        rw [Iwasawa.ModPadicTateTwist.val_smul, ModPowTateTwist.val_smul, charScalar_apply,
          charPow_apply]).symm.toEquiv
  have _ : CompactSpace (Iwasawa.unramifiedOutsideGaloisGroup E S) :=
    inferInstanceAs (CompactSpace Gal(_/E))
  refine ⟨?_, fun hFin ↦ by
    have _ := hFin; have _ : IsArtinian ℤ_[ℓ] (pSha ℓ E S hSℓ e) := inferInstance
    have _ : IsNoetherian ℤ_[ℓ] (pSha ℓ E S hSℓ e) := isNoetherian_iff.mpr inferInstance
    exact Module.length_ne_top⟩
  rw [eW.toEquiv.finite_iff, finite_divisibleH1_iff_torsion hH1fin W]
  refine exists_congr fun N_exp ↦ ⟨fun hW x ↦ eW.injective <| by
    change eW.toAddMonoidHom (ℓ ^ N_exp • x) = eW.toAddMonoidHom 0
    rw [eW.toAddMonoidHom.map_nsmul, eW.toAddMonoidHom.map_zero]
    exact Subtype.ext (hW (eW x).1 (eW x).2), fun hP w hw ↦ by
    have h0 := congrArg (fun z : W ↦ z.1) ((eW.toAddMonoidHom.map_nsmul (ℓ ^ N_exp)
      (eW.symm ⟨w, hw⟩)).symm.trans (by rw [hP, eW.toAddMonoidHom.map_zero]))
    rwa [show eW.toAddMonoidHom (eW.symm ⟨w, hw⟩) = ⟨w, hw⟩ from eW.apply_symm_apply _] at h0⟩
/-- **Minimal-$S_\ell$ Poitou–Tate $H^2$ Finiteness Transfer to Arbitrary $S \supseteq S_\ell$**. -/
theorem finite_and_length_ne_top_plusTateShafarevich_of_minimal_h2 {ℓ : ℕ} [hℓ : Fact ℓ.Prime]
    (hℓ2 : ℓ ≠ 2) (E : Type*) [Field E] [NumberField E] [IsCMField E]
    {S : Set (HeightOneSpectrum (𝓞 E))} (hSℓ : primesAboveSet E ℓ ⊆ S) {e : ℕ} (he : 1 ≤ e)
    (hfin_h2 : Finite (ContCohomology.H2 (Iwasawa.unramifiedOutsideGaloisGroup E
      (Iwasawa.primesAboveSet E ℓ)) (Iwasawa.PadicTateTwist
      (Iwasawa.unramifiedOutsideCyclotomicChar ℓ E (Iwasawa.primesAboveSet E ℓ) Set.Subset.rfl)
      ((e : ℤ) + 1)))) :
    Finite (tateShafarevichPadicMod ℓ E S hSℓ (-(e : ℤ))) ∧
      Finite (plusTateShafarevich ℓ E S hSℓ e) ∧
      Module.length ℤ_[ℓ] (plusTateShafarevich ℓ E S hSℓ e) ≠ ⊤ ∧
      Module.length ℤ_[ℓ] (plusTateShafarevich ℓ E S hSℓ e) =
        Module.length ℤ_[ℓ] (plusTateShafarevich ℓ E (primesAboveSet E ℓ) Set.Subset.rfl e) ∧
      ℓ ^ ENat.toNat (Module.length ℤ_[ℓ] (plusTateShafarevich ℓ E S hSℓ e)) ≤
        Nat.card (plusTateShafarevich ℓ E (primesAboveSet E ℓ) Set.Subset.rfl e) := by
  have hsha_iwa : Finite (Iwasawa.unramifiedOutsideTateShafarevich ℓ E
      (Iwasawa.primesAboveSet E ℓ) Set.Subset.rfl (-(e : ℤ))) := by
    have h1 := Iwasawa.finite_unramifiedOutsideTateShafarevich_of_finite_h2 hℓ2
      (Iwasawa.finite_primesAboveSet E hℓ.out.ne_zero) Set.Subset.rfl (i := (e : ℤ) + 1)
      (by omega) hfin_h2
    rwa [show (1 : ℤ) - ((e : ℤ) + 1) = -(e : ℤ) by ring] at h1
  have hsha_min : Finite (tateShafarevichPadicMod ℓ E (prS E ℓ) Set.Subset.rfl (-(e : ℤ))) := by
    have _ : Finite (Iwasawa.unramifiedOutsideTateShafarevich ℓ E (prS E ℓ)
        ((primesAboveSet_eq_iwasawa E ℓ) ▸ Set.Subset.rfl) (-(e : ℤ))) :=
      (by rintro _ _ rfl; exact hsha_iwa : ∀ (T : Set (Pl E)) (hT : Iwasawa.primesAboveSet E ℓ ⊆ T),
      T = Iwasawa.primesAboveSet E ℓ → Finite (Iwasawa.unramifiedOutsideTateShafarevich ℓ E T hT _))
        _ _ (primesAboveSet_eq_iwasawa E ℓ)
    exact Finite.of_equiv _
      (tateShafarevichPadicModEquivIwasawa ℓ E _ Set.Subset.rfl _).symm.toEquiv
  have hsha_S : Finite (tateShafarevichPadicMod ℓ E S hSℓ (-(e : ℤ))) :=
    Finite.of_equiv _ (tateShafarevichPadicModEnlargeAddEquiv Set.Subset.rfl hSℓ
      (by omega : (-(e : ℤ)) ≠ 0)).toEquiv
  have _ : Finite (unramifiedOutsideTateShafarevich ℓ E S hSℓ (-(e : ℤ))) :=
    Finite.of_equiv _ (tateShafarevichPadicModAddEquiv ℓ E S hSℓ (-(e : ℤ))).toEquiv
  obtain ⟨ePlus⟩ := (plusTateShafarevich_enlarge_linearEquiv Set.Subset.rfl hSℓ he).2 hsha_min
  exact ⟨hsha_S, Subtype.finite, length_plusTateShafarevich_ne_top ℓ E hSℓ e, ePlus.length_eq.symm,
    (padicInt_pow_length_le_natCard ℓ _).trans_eq (Nat.card_congr ePlus.toEquiv).symm⟩
/-! ### Section 3: Finite Abelian `Gal(E/ℚ)` Character Decomposition and $\ell$-Sylow Filtration -/
/-- The $\ell$-primary (Sylow) subgroup of a commutative group `G`. -/
@[expose] def pPart (G : Type*) [CommGroup G] (ℓ : ℕ) : Subgroup G where
  carrier := {g : G | ∃ k : ℕ, g ^ (ℓ ^ k) = 1}; one_mem' := ⟨0, one_pow _⟩
  mul_mem' := fun ⟨k₁, h₁⟩ ⟨k₂, h₂⟩ ↦ ⟨k₁ + k₂, by rw [mul_pow, pow_add, pow_mul, h₁, one_pow,
    one_mul, mul_comm, pow_mul, h₂, one_pow]⟩
  inv_mem' := fun ⟨k, hk⟩ ↦ ⟨k, by rw [inv_pow, hk, inv_one]⟩
/-- The prime-to-$\ell$ Hall subgroup of a commutative group `G`. -/
@[expose] def coprimePart (G : Type*) [CommGroup G] (ℓ : ℕ) : Subgroup G where
  carrier := {g : G | ∃ m : ℕ, Nat.Coprime m ℓ ∧ g ^ m = 1}
  one_mem' := ⟨1, Nat.coprime_one_left ℓ, pow_one 1⟩
  mul_mem' := fun ⟨m₁, c₁, h₁⟩ ⟨m₂, c₂, h₂⟩ ↦ ⟨m₁ * m₂, c₁.mul_left c₂, by rw [mul_pow, pow_mul, h₁,
    one_pow, one_mul, mul_comm m₁ m₂, pow_mul, h₂, one_pow]⟩
  inv_mem' := fun ⟨m, hc, hm⟩ ↦ ⟨m, hc, by rw [inv_pow, hm, inv_one]⟩
/-- **Canonical Hall–Sylow Product Decomposition**: `G ≃* pPart G ℓ × coprimePart G ℓ`. -/
@[expose] def abelianPrimeHallEquiv (G : Type*) [CommGroup G] [Fintype G] (ℓ : ℕ)
    [hℓ : Fact ℓ.Prime] : G ≃* pPart G ℓ × coprimePart G ℓ := by
  let a := (Fintype.card G).factorization ℓ; let m := Fintype.card G / ℓ ^ a
  have hcard : Fintype.card G = ℓ ^ a * m := (Nat.ordProj_mul_ordCompl_eq_self _ ℓ).symm
  have hcop : Nat.Coprime m ℓ :=
    (hℓ.out.coprime_iff_not_dvd.mpr (Nat.not_dvd_ordCompl hℓ.out Fintype.card_pos.ne')).symm
  let u : ℤ := Nat.gcdA (ℓ ^ a) m; let v : ℤ := Nat.gcdB (ℓ ^ a) m
  have hbez : (ℓ ^ a : ℤ) * u + (m : ℤ) * v = 1 := by
    simpa [(hcop.pow_right a).symm.gcd_eq_one] using (Nat.gcd_eq_gcd_ab (ℓ ^ a) m).symm
  have hkz (g : G) (t : ℤ) : g ^ (((ℓ ^ a * m : ℕ) : ℤ) * t) = 1 := by
    rw [zpow_mul, zpow_natCast, ← hcard, pow_card_eq_one, one_zpow]
  have hrec (g : G) : g ^ ((m : ℤ) * v) * g ^ ((ℓ ^ a : ℤ) * u) = g := by
    rw [← zpow_add, add_comm, hbez, zpow_one]
  let mulHom : pPart G ℓ × coprimePart G ℓ →* G :=
    { toFun := fun pq ↦ pq.1.1 * pq.2.1, map_one' := mul_one 1
      map_mul' := fun _ _ ↦ mul_mul_mul_comm _ _ _ _ }
  have hmul_inj : Function.Injective mulHom := (injective_iff_map_eq_one mulHom).mpr
    fun ⟨⟨p, k, hkp⟩, ⟨c, n, hcn, hnc⟩⟩ hpq ↦ by
      have hpq' : p * c = 1 := hpq
      have hp1 : p = 1 := orderOf_eq_one_iff.mp <| Nat.dvd_one.mp <|
        ((hcn.pow_right k).symm.gcd_eq_one ▸ Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one hkp)
        (orderOf_dvd_of_pow_eq_one (by rw [eq_inv_of_mul_eq_one_left hpq', inv_pow, hnc, inv_one])))
      exact Prod.ext (Subtype.ext hp1) (Subtype.ext (by simpa [hp1] using hpq'))
  exact ⟨⟨fun g ↦ (⟨g ^ ((m : ℤ) * v), a, by
        rw [← zpow_natCast, ← zpow_mul,
          show (m : ℤ) * v * (ℓ ^ a : ℕ) = ((ℓ ^ a * m : ℕ) : ℤ) * v by push_cast; ring]
        exact hkz g v⟩, ⟨g ^ ((ℓ ^ a : ℤ) * u), m, hcop, by
        rw [← zpow_natCast, ← zpow_mul,
          show (ℓ ^ a : ℤ) * u * (m : ℕ) = ((ℓ ^ a * m : ℕ) : ℤ) * u by push_cast; ring]
        exact hkz g u⟩), mulHom, hrec, fun pq ↦ hmul_inj (hrec (mulHom pq))⟩,
    fun x y ↦ Prod.ext (Subtype.ext (mul_zpow x y _)) (Subtype.ext (mul_zpow x y _))⟩
/-- Cardinality characterization of `pPart G ℓ` and `coprimePart G ℓ`. -/
theorem card_pPart_and_coprimePart (G : Type*) [CommGroup G] [Fintype G] (ℓ : ℕ)
    [hℓ : Fact ℓ.Prime] [Fintype (pPart G ℓ)] [Fintype (coprimePart G ℓ)] :
    Fintype.card G = Fintype.card (pPart G ℓ) * Fintype.card (coprimePart G ℓ) ∧
      (∃ a : ℕ, Fintype.card (pPart G ℓ) = ℓ ^ a) ∧
      Nat.Coprime (Fintype.card (coprimePart G ℓ)) ℓ := by
  refine ⟨by rw [Fintype.card_congr (abelianPrimeHallEquiv G ℓ).toEquiv, Fintype.card_prod], ?_,
    (hℓ.out.coprime_iff_not_dvd.mpr fun hℓ_dvd ↦ by
      obtain ⟨g, hg⟩ := exists_prime_orderOf_dvd_card ℓ hℓ_dvd; obtain ⟨_, hcop, hm⟩ := g.2
      exact (hℓ.out.coprime_iff_not_dvd.mp hcop.symm)
        (hg ▸ orderOf_dvd_of_pow_eq_one (Subtype.ext hm))).symm⟩
  simpa [Nat.card_eq_fintype_card] using (IsPGroup.iff_card (p := ℓ) (G := pPart G ℓ)).mp
    fun g ↦ let ⟨k, hk⟩ := g.2; ⟨k, Subtype.ext (by simpa using hk)⟩
/-- The $\chi$-eigenspace `𝒪`-submodule of a `G`-module `M` for `χ : G →* 𝒪ˣ`. -/
@[expose] def charEigenspace (𝒪 : Type*) [CommRing 𝒪] (G : Type*) [Group G] (M : Type*)
    [AddCommGroup M] [Module 𝒪 M] [DistribMulAction G M] [SMulCommClass G 𝒪 M] (χ : G →* 𝒪ˣ) :
    Submodule 𝒪 M where
  carrier := {x : M | ∀ g : G, g • x = (χ g : 𝒪) • x}
  add_mem' ha hb g := by rw [smul_add, ha g, hb g, smul_add]
  zero_mem' g := by rw [smul_zero, smul_zero]
  smul_mem' _ _ hx g := by rw [smul_comm, hx g, smul_comm]
/-- **Coprime Character-Eigenspace Decomposition and Exact Length Additivity**. -/
theorem coprimeCharacterEigenspaceEquiv_and_length (𝒪 : Type*) [CommRing 𝒪] [IsDomain 𝒪]
    (H : Type*) [CommGroup H] [Fintype H] [DecidableEq H] (M : Type*) [AddCommGroup M]
    [Module 𝒪 M] [DistribMulAction H M] [SMulCommClass H 𝒪 M] [Fintype (H →* 𝒪ˣ)]
    (hunitH : IsUnit (Fintype.card H : 𝒪))
    (horth : ∀ h : H, (∑ χ : H →* 𝒪ˣ, (χ h : 𝒪)) = if h = 1 then (Fintype.card H : 𝒪) else 0) :
    Nonempty (M ≃ₗ[𝒪] ∀ χ : H →* 𝒪ˣ, charEigenspace 𝒪 H M χ) ∧
      Module.length 𝒪 M = ∑ χ : H →* 𝒪ˣ, Module.length 𝒪 (charEigenspace 𝒪 H M χ) := by
  classical
  obtain ⟨uH, huH⟩ := hunitH; let uI : 𝒪 := (uH⁻¹ : 𝒪ˣ)
  let cI (χ : H →* 𝒪ˣ) (h : H) : 𝒪 := ((χ h)⁻¹ : 𝒪ˣ)
  have hsum_char (χ : H →* 𝒪ˣ) :
      (∑ h : H, (χ h : 𝒪)) = if χ = 1 then (Fintype.card H : 𝒪) else 0 := by
    by_cases h1 : χ = 1
    · subst h1; simp
    · simp only [h1, ↓reduceIte]
      obtain ⟨h₀, hh₀⟩ : ∃ h₀ : H, χ h₀ ≠ 1 := by by_contra! hall; exact h1 (MonoidHom.ext hall)
      have hshift : (χ h₀ : 𝒪) * ∑ h : H, (χ h : 𝒪) = ∑ h : H, (χ h : 𝒪) :=
        (Finset.mul_sum ..).trans (Fintype.sum_equiv (Equiv.mulLeft h₀) _ _ fun _ ↦ by simp)
      exact (mul_eq_zero.mp (by rw [sub_mul, one_mul, hshift, sub_self] :
        ((χ h₀ : 𝒪) - 1) * ∑ h : H, (χ h : 𝒪) = 0)).resolve_left
        (sub_ne_zero.mpr fun h ↦ hh₀ (Units.ext h))
  let proj (χ : H →* 𝒪ˣ) : M →ₗ[𝒪] charEigenspace 𝒪 H M χ :=
    { toFun := fun x ↦ ⟨uI • ∑ h : H, cI χ h • (h • x), fun g ↦ by
        rw [smul_comm g uI, smul_comm (χ g : 𝒪) uI]; congr 1
        rw [Finset.smul_sum, Finset.smul_sum]; simp_rw [smul_comm g (cI χ _)]
        refine Fintype.sum_equiv (Equiv.mulLeft g) _ _ fun h ↦ ?_
        change cI χ h • (g • (h • x)) = (χ g : 𝒪) • (cI χ (g * h) • ((g * h) • x)); dsimp only [cI]
        rw [map_mul, mul_inv, smul_smul (χ g : 𝒪), ← Units.val_mul, mul_inv_cancel_left, mul_smul]⟩
      map_add' := fun a b ↦ Subtype.ext (by simp [smul_add, Finset.sum_add_distrib])
      map_smul' := fun r a ↦ Subtype.ext <| by
        change uI • ∑ h : H, cI χ h • (h • (r • a)) = r • (uI • ∑ h, _)
        rw [smul_comm r uI]; congr 1; rw [Finset.smul_sum]
        exact Finset.sum_congr rfl fun h _ ↦ by rw [smul_comm h r a, smul_comm (cI χ h) r] }
  have hcancel (x : M) : uI • ((Fintype.card H : 𝒪) • x) = x := by
    dsimp only [uI]; rw [← huH, smul_smul, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul]
  let e : M ≃ₗ[𝒪] (∀ χ : H →* 𝒪ˣ, charEigenspace 𝒪 H M χ) :=
    { toFun := LinearMap.pi proj, invFun := fun f ↦ ∑ χ, (f χ).1
      map_add' := (LinearMap.pi proj).map_add, map_smul' := (LinearMap.pi proj).map_smul
      left_inv := fun x ↦ by
        change ∑ χ : H →* 𝒪ˣ, uI • (∑ h : H, cI χ h • (h • x)) = x
        rw [← Finset.smul_sum, Finset.sum_comm]
        have hi (h : H) : (∑ χ : H →* 𝒪ˣ, cI χ h • (h • x)) =
            (if h = 1 then (Fintype.card H : 𝒪) else 0) • (h • x) := by
          rw [← Finset.sum_smul]; congr 1; simpa only [cI, map_inv, inv_eq_one] using horth h⁻¹
        simp_rw [hi, ite_smul, zero_smul]; simpa using hcancel x
      right_inv := fun f ↦ by
        ext χ; change uI • (∑ h : H, cI χ h • (h • ∑ ψ, (f ψ).1)) = (f χ).1
        have hstep (h : H) : h • ∑ ψ : H →* 𝒪ˣ, (f ψ).1 = ∑ ψ, (ψ h : 𝒪) • (f ψ).1 :=
          (Finset.smul_sum ..).trans (Finset.sum_congr rfl fun ψ _ ↦ (f ψ).2 h)
        rw [show (∑ h, cI χ h • (h • ∑ ψ, (f ψ).1)) = ∑ ψ, ∑ h, cI χ h • ((ψ h : 𝒪) • (f ψ).1) by
          simp_rw [hstep, Finset.smul_sum]; rw [Finset.sum_comm]]
        have hc (ψ : H →* 𝒪ˣ) : (∑ h : H, cI χ h • ((ψ h : 𝒪) • (f ψ).1)) =
            (if ψ = χ then (Fintype.card H : 𝒪) else 0) • (f ψ).1 := by
          simp_rw [smul_smul, ← Finset.sum_smul]; congr 1
          have hm (h : H) : cI χ h * (ψ h : 𝒪) = ((χ⁻¹ * ψ) h : 𝒪) := (Units.val_mul _ _).symm
          simp_rw [hm, hsum_char (χ⁻¹ * ψ), inv_mul_eq_one, eq_comm]
        simp_rw [hc, ite_smul, zero_smul]
        rw [Finset.sum_ite_eq' Finset.univ χ]; simpa using hcancel (f χ).1 }
  exact ⟨⟨e⟩, by rw [e.length_eq, Module.length_pi_of_fintype]⟩
private lemma pGroup_fix_zmod {ℓ : ℕ} [hℓ : Fact ℓ.Prime] {P : Type*} [CommGroup P] [Finite P]
    (hP : ∀ g : P, ∃ k : ℕ, g ^ (ℓ ^ k) = 1) {W : Type*} [AddCommGroup W] [Module (ZMod ℓ) W]
    [DistribMulAction P W] (hW_nt : ∃ y : W, y ≠ 0) : ∃ w : W, w ≠ 0 ∧ ∀ g : P, g • w = w := by
  classical
  have _ : NeZero ℓ := ⟨hℓ.out.ne_zero⟩; let _ : Fintype P := Fintype.ofFinite P
  have hsm (r : ZMod ℓ) (z : W) : r • z = r.val • z := by
    have h := Nat.cast_smul_eq_nsmul (ZMod ℓ) r.val z; rwa [ZMod.natCast_zmod_val] at h
  let actG (g : P) : Module.End (ZMod ℓ) W :=
    ⟨⟨(g • ·), smul_add g⟩, fun r w ↦ by rw [RingHom.id_apply, hsm, hsm, smul_comm]⟩
  have hpow (g : P) (m : ℕ) (z : W) : ((actG g) ^ m) z = g ^ m • z := by
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ', mul_apply_eq_comp, pow_succ', mul_smul, ← ih]; rfl
  have hsub (g : P) (k : ℕ) (w : W) : (((actG g - 1) ^ (ℓ ^ k))) w = g ^ (ℓ ^ k) • w - w := by
    have hev := congrArg (Polynomial.aeval (actG g)) (by rw [sub_pow_char_pow, one_pow] :
      ((Polynomial.X - 1 : (ZMod ℓ)[X]) ^ (ℓ ^ k)) = Polynomial.X ^ (ℓ ^ k) - 1)
    simp only [map_pow, map_sub, map_one, Polynomial.aeval_X] at hev
    simpa [LinearMap.sub_apply, hpow] using congrArg (fun f : Module.End _ W ↦ f w) hev
  have hind (S : Finset P) : ∃ w : W, w ≠ 0 ∧ ∀ h ∈ S, (actG h) w = w := by
    induction S using Finset.induction_on with
    | empty => obtain ⟨y, hy0⟩ := hW_nt; exact ⟨y, hy0, fun _ h ↦ absurd h (Finset.notMem_empty _)⟩
    | @insert g S _ ih =>
      obtain ⟨w, hw0, hwS⟩ := ih; obtain ⟨k, hk⟩ := hP g; let T := actG g - 1
      have hkillT : ∃ r : ℕ, (T ^ r) w = 0 := ⟨ℓ ^ k, by rw [hsub g k w, hk, one_smul, sub_self]⟩
      let r := Nat.find hkillT; have hr0 : (T ^ r) w = 0 := Nat.find_spec hkillT
      have hr_pos : 0 < r := Nat.pos_of_ne_zero fun h0 ↦ hw0 (by simpa [h0] using hr0)
      have hTc (h : P) : Commute (actG h) (T ^ (r - 1)) := (show Commute (actG h) T from
        LinearMap.ext fun z ↦ by
          change h • (g • z - z) = g • (h • z) - h • z
          rw [smul_sub, ← mul_smul, mul_comm h g, mul_smul]).pow_right _
      refine ⟨(T ^ (r - 1)) w, Nat.find_min hkillT (Nat.sub_lt hr_pos Nat.one_pos), fun h hh ↦ ?_⟩
      rcases Finset.mem_insert.mp hh with rfl | hhS
      · exact sub_eq_zero.mp (by
          change (T * T ^ (r - 1)) w = 0; rw [← pow_succ', Nat.sub_add_cancel hr_pos]; exact hr0)
      · rw [← mul_apply_eq_comp, (hTc h).eq, mul_apply_eq_comp, hwS h hhS]
  obtain ⟨w, hw0, hwAll⟩ := hind Finset.univ; exact ⟨w, hw0, fun g ↦ hwAll g (Finset.mem_univ g)⟩
private lemma pGroup_fix_dvr {𝒪 : Type*} [CommRing 𝒪] [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪]
    {ϖ : 𝒪} (hϖ : Irreducible ϖ) {ℓ : ℕ} [hℓ : Fact ℓ.Prime] (hℓ_mem : (ℓ : 𝒪) ∈ Ideal.span {ϖ})
    {P : Type*} [CommGroup P] [Finite P] (hP : ∀ g : P, ∃ k : ℕ, g ^ (ℓ ^ k) = 1) {M : Type*}
    [AddCommGroup M] [Module 𝒪 M] [DistribMulAction P M] [SMulCommClass P 𝒪 M]
    (hfin : Module.length 𝒪 M ≠ ⊤) (hnt : Nontrivial M) :
    ∃ x : M, x ≠ 0 ∧ (∀ g : P, g • x = x) ∧ ϖ • x = 0 := by
  classical
  obtain ⟨y₀, hy₀⟩ := exists_ne (0 : M)
  obtain ⟨_, _⟩ := isFiniteLength_iff_isNoetherian_isArtinian.mp (Module.length_ne_top_iff.mp hfin)
  have hkill : ∃ k : ℕ, ϖ ^ k • y₀ = 0 := by
    obtain ⟨k, hk⟩ := IsArtinian.range_smul_pow_stabilizes (R := 𝒪) (M := M) ϖ
    let N : Submodule 𝒪 M := LinearMap.range (ϖ ^ k • LinearMap.id : M →ₗ[𝒪] M)
    have hbot : N = ⊥ := Submodule.eq_bot_of_le_smul_of_le_jacobson (Ideal.span {ϖ}) N
      (IsNoetherian.noetherian N) (fun z hz ↦ by
        obtain ⟨u, rfl⟩ := (hk (k + 1) (Nat.le_succ k) ▸ hz :
          z ∈ LinearMap.range (ϖ ^ (k + 1) • LinearMap.id : M →ₗ[𝒪] M))
        change ϖ ^ (k + 1) • u ∈ Ideal.span {ϖ} • N; rw [pow_succ', mul_smul]
        exact Submodule.smul_mem_smul (Ideal.mem_span_singleton_self ϖ) ⟨u, rfl⟩)
      (by rw [IsLocalRing.ringJacobson_eq_maximalIdeal, hϖ.maximalIdeal_eq])
    exact ⟨k, (Submodule.mem_bot 𝒪).mp (hbot ▸ (⟨y₀, rfl⟩ : ϖ ^ k • y₀ ∈ N))⟩
  let k := Nat.find hkill; have hk0 : ϖ ^ k • y₀ = 0 := Nat.find_spec hkill
  have hk_pos : 0 < k := Nat.pos_of_ne_zero fun h0 ↦ hy₀ (by simpa [h0] using hk0)
  let W : Submodule 𝒪 M := Submodule.torsionBy 𝒪 M ϖ
  let instModZ : Module (ZMod ℓ) W := AddCommGroup.zmodModule fun w ↦ Subtype.ext <| by
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp hℓ_mem; change ℓ • w.1 = 0
    rw [← Nat.cast_smul_eq_nsmul 𝒪, hc, mul_comm, mul_smul, show ϖ • w.1 = 0 from w.2, smul_zero]
  let instActP : DistribMulAction P W :=
    { smul := fun g w ↦ ⟨g • w.1, by
        change ϖ • (g • w.1) = 0; rw [← smul_comm, show ϖ • w.1 = 0 from w.2, smul_zero]⟩
      one_smul := fun _ ↦ Subtype.ext (one_smul P _), smul_zero := fun _ ↦ Subtype.ext (smul_zero _)
      mul_smul := fun _ _ w ↦ Subtype.ext (mul_smul _ _ w.1)
      smul_add := fun g _ _ ↦ Subtype.ext (smul_add g _ _) }
  obtain ⟨w, hw0, hwAll⟩ := @pGroup_fix_zmod ℓ hℓ P _ inferInstance hP W _ instModZ instActP
    ⟨⟨ϖ ^ (k - 1) • y₀, by change ϖ • (ϖ ^ (k - 1) • y₀) = 0; rw [smul_smul, ← pow_succ',
        Nat.sub_add_cancel hk_pos]; exact hk0⟩,
     fun h ↦ Nat.find_min hkill (Nat.sub_lt hk_pos Nat.one_pos) (congrArg Subtype.val h)⟩
  exact ⟨w.1, fun h ↦ hw0 (Subtype.ext h), fun g ↦ congrArg Subtype.val (hwAll g), w.2⟩
/-- Ascending `P`-fixed-point filtration `F₀ = ⊥`, `F_{k+1} = {x | ∀ g, g • x - x ∈ F_k}`. -/
@[expose] def pGroupAscendingFilt (𝒪 P M : Type*) [CommRing 𝒪] [Group P] [AddCommGroup M]
    [Module 𝒪 M] [DistribMulAction P M] [SMulCommClass P 𝒪 M] : ℕ → Submodule 𝒪 M
  | 0 => ⊥
  | k + 1 => let F := pGroupAscendingFilt 𝒪 P M k
    { carrier := {x : M | ∀ g : P, g • x - x ∈ F}
      zero_mem' := fun g ↦ by rw [smul_zero, sub_zero]; exact F.zero_mem
      add_mem' := fun ha hb g ↦ by rw [smul_add, add_sub_add_comm]; exact F.add_mem (ha g) (hb g)
      smul_mem' := fun r _ hx g ↦ by rw [smul_comm, ← smul_sub]; exact F.smul_mem r (hx g) }
/-- **Finite Abelian $\ell$-Group Trivial-Graded Filtration & Fixed-Point Detection**. -/
theorem pGroup_trivial_graded_filtration_of_finiteLength {𝒪 : Type*} [CommRing 𝒪] [IsDomain 𝒪]
    [IsDiscreteValuationRing 𝒪] {ϖ : 𝒪} (hϖ : Irreducible ϖ) {ℓ : ℕ} [Fact ℓ.Prime]
    (hℓ_mem : (ℓ : 𝒪) ∈ Ideal.span {ϖ}) {P : Type*} [CommGroup P] [Finite P]
    (hP : ∀ g : P, ∃ k : ℕ, g ^ (ℓ ^ k) = 1) (M : Type*) [AddCommGroup M] [Module 𝒪 M]
    [DistribMulAction P M] [SMulCommClass P 𝒪 M] (hfin : Module.length 𝒪 M ≠ ⊤) :
    let F := pGroupAscendingFilt 𝒪 P M
    (Nontrivial M ↔ Nontrivial {x : M // ∀ g : P, g • x = x}) ∧
      F 0 = ⊥ ∧ F (ENat.toNat (Module.length 𝒪 M)) = ⊤ ∧ (∀ k, F k ≤ F (k + 1)) ∧
      (∀ (k : ℕ) (g : P) {x : M}, x ∈ F k → g • x ∈ F k) ∧
      (∀ (k : ℕ) (g : P) {x : M}, x ∈ F (k + 1) → g • x - x ∈ F k) := by
  have hmono {N : Type _} [AddCommGroup N] [Module 𝒪 N] [DistribMulAction P N]
      [SMulCommClass P 𝒪 N] (k : ℕ) :
      pGroupAscendingFilt 𝒪 P N k ≤ pGroupAscendingFilt 𝒪 P N (k + 1) := by
    induction k with | zero => exact bot_le | succ k ih => exact fun _ hx g ↦ ih (hx g)
  have hstab {N : Type _} [AddCommGroup N] [Module 𝒪 N] [DistribMulAction P N]
      [SMulCommClass P 𝒪 N] (k : ℕ) (g : P) {x : N} (hx : x ∈ pGroupAscendingFilt 𝒪 P N k) :
      g • x ∈ pGroupAscendingFilt 𝒪 P N k := by
    cases k with
    | zero => rw [(Submodule.mem_bot 𝒪).mp hx, smul_zero]; exact Submodule.zero_mem ⊥
    | succ k =>
      exact sub_add_cancel (g • x) x ▸ (pGroupAscendingFilt 𝒪 P N _).add_mem (hmono k (hx g)) hx
  have htop : ∀ (n : ℕ) (N : Type _) [AddCommGroup N] [Module 𝒪 N] [DistribMulAction P N]
      [SMulCommClass P 𝒪 N], Module.length 𝒪 N ≤ (n : ℕ∞) → pGroupAscendingFilt 𝒪 P N n = ⊤ := by
    intro n; induction n with
    | zero => intro N _ _ _ _ hle; have _ := Module.length_eq_zero_iff.mp (le_zero_iff.mp hle)
              exact Subsingleton.elim _ _
    | succ n ih =>
      intro N _ _ _ _ hle; by_cases hnt : Nontrivial N
      · obtain ⟨x₀, hx₀0, hx₀_fix, _⟩ :=
          pGroup_fix_dvr hϖ hℓ_mem hP (ne_top_of_le_ne_top (ENat.natCast_ne_top _) hle) hnt
        let L := pGroupAscendingFilt 𝒪 P N 1; let Q := N ⧸ L
        have hx₀L : x₀ ∈ L := fun g ↦ by rw [hx₀_fix g, sub_self]; exact Submodule.zero_mem ⊥
        have hL1 : (1 : ℕ∞) ≤ Module.length 𝒪 L := Order.one_le_iff_ne_zero.mpr fun h0 ↦
          hx₀0 (congrArg Subtype.val ((Module.length_eq_zero_iff.mp h0).elim ⟨x₀, hx₀L⟩ 0))
        let actN (g : P) : N →ₗ[𝒪] N :=
          { toFun := (g • ·), map_add' := smul_add g, map_smul' := fun r x ↦ by simp [smul_comm] }
        let actQ (g : P) : Q →ₗ[𝒪] Q := Submodule.mapQ L L (actN g) fun _ hy ↦ hstab 1 g hy
        let _ : DistribMulAction P Q :=
          { smul := fun g q ↦ actQ g q, smul_zero := fun g ↦ map_zero (actQ g)
            smul_add := fun g ↦ map_add (actQ g)
            one_smul := fun q ↦ Quotient.inductionOn' q fun y ↦
              (Submodule.mapQ_apply L L (actN 1) y).trans (congrArg L.mkQ (one_smul P y))
            mul_smul := fun g₁ g₂ q ↦ Quotient.inductionOn' q fun y ↦
              (Submodule.mapQ_apply L L (actN (g₁ * g₂)) y).trans <|
                (congrArg L.mkQ (mul_smul g₁ g₂ y)).trans
                  ((Submodule.mapQ_apply L L (actN g₁) (g₂ • y)).symm.trans
                    (congrArg (actQ g₁) (Submodule.mapQ_apply L L (actN g₂) y).symm)) }
        have _ : SMulCommClass P 𝒪 Q := ⟨fun g r q ↦ map_smul (actQ g) r q⟩
        have hlenQ : Module.length 𝒪 Q ≤ (n : ℕ∞) :=
          WithTop.le_of_add_le_add_left (ENat.natCast_ne_top 1) <|
            (add_le_add hL1 le_rfl).trans <| (Module.length_eq_add_of_exact L.subtype L.mkQ
              L.injective_subtype L.mkQ_surjective (LinearMap.exact_subtype_mkQ L)).symm.trans_le
              (hle.trans_eq (by simp only [Nat.cast_add, Nat.cast_one]; exact add_comm _ _))
        have hlift (k : ℕ) : ∀ x : N, L.mkQ x ∈ pGroupAscendingFilt 𝒪 P Q k →
            x ∈ pGroupAscendingFilt 𝒪 P N (k + 1) := by
          induction k with
          | zero => exact fun x hx ↦ (Submodule.Quotient.mk_eq_zero L).mp ((Submodule.mem_bot 𝒪).mp
              hx)
          | succ k ihk => exact fun x hx g ↦ ihk (g • x - x) (by
              rw [map_sub, ← show g • L.mkQ x = L.mkQ (g • x) from Submodule.mapQ_apply L L _ _]
              exact hx g)
        exact eq_top_iff.mpr fun x _ ↦ hlift n x ((ih Q hlenQ).symm ▸ Submodule.mem_top)
      · have _ := not_nontrivial_iff_subsingleton.mp hnt; exact Subsingleton.elim _ _
  refine ⟨⟨fun hnt ↦ let ⟨x, hx0, hxf, _⟩ := pGroup_fix_dvr hϖ hℓ_mem hP hfin hnt
      ⟨⟨x, hxf⟩, ⟨0, fun g ↦ smul_zero g⟩, fun h ↦ hx0 (congrArg Subtype.val h)⟩,
    fun ⟨⟨a, _⟩, ⟨b, _⟩, hab⟩ ↦ ⟨a, b, fun h ↦ hab (Subtype.ext h)⟩⟩,
    rfl, htop _ M (ENat.natCast_toNat hfin).ge, hmono, hstab, fun _ _ _ hx ↦ hx _⟩
/-- **Unified Two-Branch `Gal(E/ℚ)` Length Descent**. -/
theorem abelianGalois_two_branch_length_descent {E : Type*} [Field E] [NumberField E]
    [IsAbelianGalois ℚ E] {N e ℓ : ℕ} [hℓ : Fact ℓ.Prime] (he : 1 ≤ e)
    (hAdm : IsU3CongruenceAdmissiblePrime E N e ℓ)
    {𝒪 : Type*} [CommRing 𝒪] [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪] {ϖ : 𝒪}
    (hϖ : Irreducible ϖ) (hℓ_mem : (ℓ : 𝒪) ∈ Ideal.span {ϖ})
    (M : Type*) [AddCommGroup M] [Module 𝒪 M] [DistribMulAction (E ≃ₐ[ℚ] E) M]
    [SMulCommClass (E ≃ₐ[ℚ] E) 𝒪 M] (hfin : Module.length 𝒪 M ≠ ⊤) :
    let G := (E ≃ₐ[ℚ] E)
    let _ : CommGroup G := { (inferInstance : Group G) with
      mul_comm := IsMulCommutative.is_comm.comm }
    (5 ≤ ℓ ∧ ¬ (ℓ.totient ∣ 2 * e)) ∧ Nonempty (G ≃* pPart G ℓ × coprimePart G ℓ) ∧
      (¬ (ℓ ∣ Module.finrank ℚ E) → Subsingleton (pPart G ℓ) ∧ IsUnit (Nat.card G : 𝒪)) ∧
      (∀ [Fintype (coprimePart G ℓ)] [DecidableEq (coprimePart G ℓ)]
        [Fintype (coprimePart G ℓ →* 𝒪ˣ)],
        (∀ h : coprimePart G ℓ, (∑ χ : coprimePart G ℓ →* 𝒪ˣ, (χ h : 𝒪)) =
          if h = 1 then (Fintype.card (coprimePart G ℓ) : 𝒪) else 0) →
        Module.length 𝒪 M =
          ∑ χ : coprimePart G ℓ →* 𝒪ˣ,
            Module.length 𝒪 (charEigenspace 𝒪 (coprimePart G ℓ) M χ) ∧
        ∀ χ : coprimePart G ℓ →* 𝒪ˣ,
          (Nontrivial (charEigenspace 𝒪 (coprimePart G ℓ) M χ) ↔
            Nontrivial {x : charEigenspace 𝒪 (coprimePart G ℓ) M χ //
              ∀ g : pPart G ℓ, g.1 • x.1 = x.1})) := by
  classical
  let G := (E ≃ₐ[ℚ] E)
  let _ : CommGroup G := { (inferInstance : Group G) with
    mul_comm := IsMulCommutative.is_comm.comm }
  let P := pPart G ℓ; let C := coprimePart G ℓ
  let _ := Fintype.ofFinite G; let _ := Fintype.ofFinite P; let _ := Fintype.ofFinite C
  have hcardG : Fintype.card G = Module.finrank ℚ E :=
    (Nat.card_eq_fintype_card (α := G)).symm.trans (IsGalois.card_aut_eq_finrank ℚ E)
  obtain ⟨hprod, ⟨a, ha⟩, hcopC⟩ := card_pPart_and_coprimePart G ℓ
  have hunit_of_cop {n : ℕ} (hcop : Nat.Coprime n ℓ) : IsUnit (n : 𝒪) := by
    rw [← IsLocalRing.notMem_maximalIdeal, hϖ.maximalIdeal_eq]; intro hn
    have h1 : (1 : 𝒪) = (n : 𝒪) * (Nat.gcdA n ℓ : 𝒪) + (ℓ : 𝒪) * (Nat.gcdB n ℓ : 𝒪) := by
      simpa [hcop.gcd_eq_one] using congrArg (Int.cast (R := 𝒪)) (Nat.gcd_eq_gcd_ab n ℓ)
    exact hϖ.not_isUnit (Ideal.span_singleton_eq_top.mp (Ideal.eq_top_of_isUnit_mem _
      (h1 ▸ Ideal.add_mem _ (Ideal.mul_mem_right _ _ hn) (Ideal.mul_mem_right _ _ hℓ_mem))
      isUnit_one))
  have h5 := five_le_and_not_totient_dvd_of_isU3CongruenceAdmissiblePrime he hAdm
  refine ⟨⟨h5.1, h5.2.1⟩, ⟨abelianPrimeHallEquiv G ℓ⟩, fun hnd ↦ ?_, fun horth ↦ ?_⟩
  · have ha0 : a = 0 := by
      by_contra hne; exact hnd (hcardG ▸ hprod ▸ dvd_mul_of_dvd_left (ha ▸ dvd_pow_self ℓ hne) _)
    exact ⟨Fintype.card_le_one_iff_subsingleton.mp (by rw [ha, ha0, pow_zero]),
      Nat.card_eq_fintype_card (α := G) ▸ hunit_of_cop (hℓ.out.coprime_iff_not_dvd.mpr
        (hcardG ▸ hnd)).symm⟩
  · refine ⟨(coprimeCharacterEigenspaceEquiv_and_length 𝒪 C M
      (by convert hunit_of_cop hcopC) horth).2, fun χ ↦ ?_⟩
    let _ : DistribMulAction P (charEigenspace 𝒪 C M χ) :=
      { smul := fun p x ↦ ⟨p.1 • x.1, fun c ↦ by
          change c.1 • (p.1 • x.1) = (χ c : 𝒪) • (p.1 • x.1)
          rw [← mul_smul, mul_comm c.1 p.1, mul_smul,
            show c.1 • x.1 = (χ c : 𝒪) • x.1 from x.2 c, smul_comm]⟩
        one_smul := fun x ↦ Subtype.ext (one_smul G x.1)
        smul_zero := fun p ↦ Subtype.ext (smul_zero p.1)
        mul_smul := fun _ _ x ↦ Subtype.ext (mul_smul _ _ x.1)
        smul_add := fun p _ _ ↦ Subtype.ext (smul_add p.1 _ _) }
    have _ : SMulCommClass P 𝒪 (charEigenspace 𝒪 C M χ) :=
      ⟨fun p r x ↦ Subtype.ext (smul_comm p.1 r x.1)⟩
    exact (pGroup_trivial_graded_filtration_of_finiteLength hϖ hℓ_mem
      (fun (g : P) ↦ let ⟨k, hk⟩ := g.2; ⟨k, Subtype.ext (by simpa using hk)⟩)
      (charEigenspace 𝒪 C M χ) (ne_top_of_le_ne_top hfin (Module.length_le_of_injective _
        (Submodule.subtype_injective _)))).1.trans (Equiv.nontrivial_congr
      ⟨fun a ↦ ⟨a.1, fun g ↦ congrArg Subtype.val (a.2 g)⟩,
        fun a ↦ ⟨a.1, fun g ↦ Subtype.ext (a.2 g)⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩)
/-! ### Section 4: Unramified Cyclotomic Surjectivity and Concrete `ShaSelmerCocycle` Embedding -/
private lemma locCyc_surj_unram (ℓ : ℕ) [hℓ : Fact ℓ.Prime] {E : Type*} [Field E] [NumberField E]
    (hdisc : ¬ (ℓ ∣ (NumberField.discr E).natAbs)) {v : Pl E} (hv : v ∈ prS E ℓ) :
    Function.Surjective (LocCyc ℓ (v.adicCompletion E)) := by
  let Iℓ : Ideal ℤ := Ideal.span {(ℓ : ℤ)}; let Ev := v.adicCompletion E
  have hℓO : (ℓ : 𝓞 E) ≠ 0 := Nat.cast_ne_zero.mpr hℓ.out.ne_zero
  have hmax : Iℓ.IsMaximal := ((Ideal.span_singleton_prime
    (Nat.cast_ne_zero.mpr hℓ.out.ne_zero)).mpr (Nat.prime_iff_prime_int.mp hℓ.out)).isMaximal
      (by simp [hℓ.out.ne_zero])
  have _ : v.asIdeal.LiesOver Iℓ :=
    ⟨hmax.eq_of_le (Ideal.comap_isPrime _ v.asIdeal).ne_top ((Ideal.span_singleton_le_iff_mem _).mpr
      (by simpa using mem_primesAboveSet_iff.mp hv))⟩
  have hurE : Algebra.IsUnramifiedIn (𝓞 E) Iℓ :=
    (NumberField.coprime_natAbs_discr_iff_isUnramifiedIn hℓ.out).mp
      (hℓ.out.coprime_iff_not_dvd.mpr hdisc).symm
  have hmap : Iℓ.map (algebraMap ℤ (𝓞 E)) = Ideal.span {(ℓ : 𝓞 E)} := by simp [Iℓ, Ideal.map_span]
  have hmult : multiplicity v.asIdeal (Ideal.span {(ℓ : 𝓞 E)}) = 1 := by
    rw [← hmap, ← Ideal.IsDedekindDomain.ramificationIdx_eq_multiplicity Iℓ v.asIdeal
      (by rw [hmap]; exact mt Ideal.span_singleton_eq_bot.mp hℓO)]
    exact hurE.ramificationIdx_eq_one inferInstance
  have hval : Valued.v (ℓ : Ev) = WithZero.exp (-1) := by
    have h1 : Valued.v (algebraMap (𝓞 E) Ev (ℓ : 𝓞 E)) = v.valuation E (algebraMap (𝓞 E) E ℓ) :=
      v.valuedAdicCompletion_eq_valuation (K := E) (ℓ : 𝓞 E)
    rwa [v.valuation_of_algebraMap, map_natCast, v.intValuation_eq_exp_neg_multiplicity hℓO, hmult,
      Nat.cast_one] at h1
  let π : Evˣ := Units.mk0 (ℓ : Ev) (Nat.cast_ne_zero.mpr hℓ.out.ne_zero)
  obtain ⟨ϖ, hϖ, hϖeq⟩ := (TauCeti.isUniformizer_iff_exists_irreducible Ev π).mp
    ((v.isUniformizer_iff_valued_eq_exp_neg_one (K := E) (π := π)).mpr hval)
  have hprime : Prime (ℓ : 𝒪[Ev]) := UniqueFactorizationMonoid.irreducible_iff_prime.mp <| by
    rwa [show (ℓ : 𝒪[Ev]) = ϖ from Subtype.ext (by simpa [π] using hϖeq.symm)]
  refine localCyclotomicCharacter_surjective_of_irreducible fun n ↦ ?_
  have h := (Polynomial.monic_cyclotomic_comp_X_add_one (R := 𝒪[Ev]) (ℓ ^ n)).isPrimitive
    |>.irreducible_iff_irreducible_map_fraction_map (K := Ev) |>.mp
      (Polynomial.irreducible_cyclotomic_prime_pow_comp_X_add_one ℓ hprime n)
  rw [Polynomial.map_comp, Polynomial.map_cyclotomic] at h
  simpa [Polynomial.algEquivAevalXAddC, ← Polynomial.comp_eq_aeval, Polynomial.comp_assoc] using
    h.map (Polynomial.algEquivAevalXAddC (-(1 : Ev)))
/-- **Unramified Cyclotomic Surjectivity & $H^0 = 0$ Vanishing Under Prime Admissibility**. -/
theorem surjective_localCyclotomicCharacter_of_not_dvd_discr {E : Type u} [Field E] [NumberField E]
    {N e ℓ : ℕ} [hℓ : Fact ℓ.Prime] (he : 1 ≤ e) (hDisc : (NumberField.discr E).natAbs ∣ N)
    (hAdm : IsU3CongruenceAdmissiblePrime E N e ℓ) :
    (∀ v ∈ primesAboveSet E ℓ,
      Function.Surjective (localCyclotomicCharacter ℓ (v.adicCompletion E))) ∧
    Function.Surjective (localCyclotomicCharacter ℓ E) ∧
    (∀ v ∈ primesAboveSet E ℓ, ∀ m : DivisiblePadicTateTwist
        (continuousLocalCyclotomicCharacter ℓ (v.adicCompletion E)) (-(e : ℤ)),
      (∀ g : absoluteGaloisGroup (v.adicCompletion E), g • m = m) → m = 0) ∧
    (∀ m : DivisiblePadicTateTwist (continuousLocalCyclotomicCharacter ℓ E) (-(e : ℤ)),
      (∀ g : absoluteGaloisGroup E, g • m = m) → m = 0) ∧
    (∀ (S : Set (HeightOneSpectrum (𝓞 E))) (hSℓ : primesAboveSet E ℓ ⊆ S)
      (m : DivisiblePadicTateTwist (unramifiedOutsideCyclotomicChar ℓ E S hSℓ) (-(e : ℤ))),
      (∀ g : unramifiedOutsideGaloisGroup E S, g • m = m) → m = 0) := by
  have hloc : ∀ v ∈ prS E ℓ, Function.Surjective (LocCyc ℓ (v.adicCompletion E)) := fun _ hv ↦
    locCyc_surj_unram ℓ (fun hd ↦ hAdm.2.2 (dvd_trans hd (dvd_mul_of_dvd_right hDisc 2))) hv
  have hglob : Function.Surjective (LocCyc ℓ E) := fun u ↦ by
    obtain ⟨v, hv⟩ := (HeightOneSpectrum.ideal_ne_top_iff_exists (RingOfIntegers.not_isField E)
      (Ideal.span {(ℓ : 𝓞 E)})).mp fun htop ↦ by
        have hn := Int.isUnit_iff_natAbs_eq.mp ((Ideal.span_singleton_eq_top.mp htop).map
          (Algebra.norm ℤ))
        have h := RingOfIntegers.rank E ▸ Algebra.norm_algebraMap (R := ℤ) (S := 𝓞 E) (ℓ : ℤ)
        exact (one_lt_pow₀ hℓ.out.one_lt Module.finrank_pos.ne').ne' <|
          (by rw [show Algebra.norm ℤ (ℓ : 𝓞 E) = (ℓ : ℤ) ^ Module.finrank ℚ E by simpa using h]
              simp : (Algebra.norm ℤ (ℓ : 𝓞 E)).natAbs = ℓ ^ Module.finrank ℚ E).symm.trans hn
    obtain ⟨σv, hσv⟩ := hloc v (mem_primesAboveSet_iff.mpr ((Ideal.span_singleton_le_iff_mem _).mp
      hv)) u
    exact ⟨Field.absoluteGaloisGroup.map (algebraMap E _) σv,
      (localCyclotomicCharacter_map ℓ _ σv).trans hσv⟩
  obtain ⟨uMod, _, huMod_e, _⟩ := eisenstein_modEll_characters_pairwise_distinct he hAdm
  let e1 : ZMod ℓ ≃+* ZMod (ℓ ^ 1) := ZMod.ringEquivCongr (pow_one ℓ).symm
  obtain ⟨u, hu⟩ := PadicInt.unitsToZModPow_surjective (p := ℓ) 1 (Units.map e1.toMonoidHom uMod)
  have hu_unit : IsUnit ((((u ^ (-(e : ℤ)) : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) - 1)) := by
    rw [← IsLocalRing.notMem_maximalIdeal]; intro hmem
    have h0 : PadicInt.toZModPow 1 ((((u ^ (-(e : ℤ)) : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) - 1)) = 0 := by
      rw [← RingHom.mem_ker, PadicInt.ker_toZModPow (p := ℓ) 1, pow_one]
      exact PadicInt.maximalIdeal_eq_span_p (p := ℓ) ▸ hmem
    rw [map_sub, map_one, ← PadicInt.coe_unitsToZModPow_apply, map_zpow, hu, sub_eq_zero] at h0
    have h1' : uMod ^ (-(e : ℤ)) = 1 := Units.ext <| e1.injective <| by
      rw [Units.val_one, map_one]; exact congrArg Units.val (by rw [map_zpow]; exact Units.ext h0 :
        Units.map e1.toMonoidHom (uMod ^ (-(e : ℤ))) = 1)
    rw [zpow_neg, zpow_natCast, inv_eq_one] at h1'; exact huMod_e h1'
  have hkill {G : Type u} [Group G] [TopologicalSpace G] (χ : G →ₜ* ℤ_[ℓ]ˣ) (hg : ∃ g : G, χ g = u)
      (m : DivT χ (-(e : ℤ))) (hm : ∀ g : G, g • m = m) : m = 0 := by
    obtain ⟨g, hg⟩ := hg; obtain ⟨w, hw⟩ := hu_unit; apply DivisiblePadicTateTwist.ext
    have h1 := congrArg DivisiblePadicTateTwist.val (hm g)
    rw [DivisiblePadicTateTwist.val_smul, hg] at h1
    have h0 := congrArg (fun z : PadicQuotientZ ℓ ↦ ((w⁻¹ : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) • z)
      (by rw [hw, sub_smul, one_smul]; exact sub_eq_zero.mpr h1 : (w : ℤ_[ℓ]) • m.val = 0)
    rwa [smul_zero, smul_smul, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul] at h0
  exact ⟨hloc, hglob,
    fun v hv m hm ↦ let ⟨σv, hσv⟩ := hloc v hv u
      hkill _ ⟨σv, (continuousLocalCyclotomicCharacter_apply ℓ _ σv).trans hσv⟩ m hm,
    fun m hm ↦ let ⟨σ, hσ⟩ := hglob u
      hkill _ ⟨σ, (continuousLocalCyclotomicCharacter_apply ℓ E σ).trans hσ⟩ m hm,
    fun S hSℓ m hm ↦ let ⟨σ, hσ⟩ := hglob u
      hkill _ ⟨urMk E S σ, by rw [unramifiedOutsideCyclotomicChar_mk, hσ]⟩ m hm⟩
/-- **Concrete Index-2 Polarized Absolute Galois Group `G_E ⋊ ⟨c₀⟩`**. -/
@[ext] structure CMPolarizedGalGroup (E : Type*) [Field E] [NumberField E] [IsCMField E] where
  /-- Even component in `Field.absoluteGaloisGroup E`. -/
  gal : absoluteGaloisGroup E
  /-- Parity flag (`false` on `G_E`, `true` on `G_E · c₀`). -/
  odd : Bool
namespace CMPolarizedGalGroup
/-- Group structure on `CMPolarizedGalGroup E`. -/
instance instGroup {E : Type*} [Field E] [NumberField E] [IsCMField E] :
    Group (CMPolarizedGalGroup E) where
  one := ⟨1, false⟩
  mul x y := ⟨x.gal * (if x.odd then cmConjGalContHom E y.gal else y.gal), bne x.odd y.odd⟩
  inv x := ⟨if x.odd then cmConjGalContHom E x.gal⁻¹ else x.gal⁻¹, x.odd⟩
  mul_assoc := fun ⟨x, hx⟩ ⟨y, hy⟩ ⟨z, hz⟩ ↦ CMPolarizedGalGroup.ext (by
      change (x * if hx then cmC E y else y) * (if bne hx hy then cmC E z else z) =
        x * if hx then cmC E (y * if hy then cmC E z else z) else y * if hy then cmC E z else z
      cases hx <;> cases hy <;> simp [mul_assoc, map_mul, cmConjGalContHom_involutive E _])
    (by cases hx <;> cases hy <;> cases hz <;> rfl)
  one_mul := fun ⟨_, hx⟩ ↦ CMPolarizedGalGroup.ext (one_mul _) (by cases hx <;> rfl)
  mul_one := fun ⟨x, hx⟩ ↦ CMPolarizedGalGroup.ext (by
      change x * (if hx then cmC E 1 else 1) = x; cases hx <;> simp) (by cases hx <;> rfl)
  inv_mul_cancel := fun ⟨x, hx⟩ ↦ CMPolarizedGalGroup.ext (by
      change (if hx then cmC E x⁻¹ else x⁻¹) * (if hx then cmC E x else x) = 1
      cases hx <;> simp) (by cases hx <;> rfl)
/-- The canonical odd complex conjugation element `c₀ = (1, true)`. -/
@[expose] def c₀ (E : Type*) [Field E] [NumberField E] [IsCMField E] : CMPolarizedGalGroup E :=
  ⟨1, true⟩
/-- Canonical inclusion `Field.absoluteGaloisGroup E →* CMPolarizedGalGroup E`. -/
@[expose] def ofEven (E : Type*) [Field E] [NumberField E] [IsCMField E] :
    absoluteGaloisGroup E →* CMPolarizedGalGroup E := ⟨⟨(⟨·, false⟩), rfl⟩, fun _ _ ↦ rfl⟩
/-- Conjugating `ofEven E g` by `c₀ E` yields `ofEven E (cmConjGalContHom E g)`. -/
theorem conj_c₀_ofEven {E : Type*} [Field E] [NumberField E] [IsCMField E]
    (g : absoluteGaloisGroup E) : (c₀ E)⁻¹ * ofEven E g * c₀ E = ofEven E (cmConjGalContHom E g) :=
  CMPolarizedGalGroup.ext (by change (cmC E (1 : GAbs E)⁻¹ * cmC E g) * cmC E 1 = cmC E g; simp) rfl
end CMPolarizedGalGroup
/-- Auxiliary `2 × 2` swap matrix `J₂ = !![0, 1; 1, 0]` in `GL₂(R)`. -/
@[expose] def swapGL2 (R : Type*) [CommRing R] : GL (Fin 2) R :=
  ⟨!![0, 1; 1, 0], !![0, 1; 1, 0], by ext i j; fin_cases i <;> fin_cases j <;> simp,
    by ext i j; fin_cases i <;> fin_cases j <;> simp⟩
/-- Diagonal `2 × 2` block representation `ρ₁(g) = diag(1, χ(g)^{2e}) ∈ GL₂(ZMod (ℓ^n))`. -/
@[expose] def eisensteinBlockLeft (ℓ : ℕ) [Fact ℓ.Prime] (E : Type*) [Field E]
    (e n : ℕ) : absoluteGaloisGroup E →* GL (Fin 2) (ZMod (ℓ ^ n)) :=
  let χ := (PadicInt.unitsToZModPow n).toMonoidHom.comp (localCyclotomicCharacter ℓ E)
  ⟨⟨fun g ↦ ⟨Matrix.diagonal ![1, ((χ g ^ (2 * e) : (ZMod (ℓ ^ n))ˣ) : ZMod (ℓ ^ n))],
        Matrix.diagonal ![1, (((χ g ^ (2 * e))⁻¹ : (ZMod (ℓ ^ n))ˣ) : ZMod (ℓ ^ n))],
        by ext i j; fin_cases i <;> fin_cases j <;> simp [← mul_pow],
        by ext i j; fin_cases i <;> fin_cases j <;> simp [← mul_pow]⟩,
      Units.ext <| by ext i j; fin_cases i <;> fin_cases j <;> simp⟩,
    fun _ _ ↦ Units.ext <| by
      change Matrix.diagonal _ = Matrix.diagonal _ * Matrix.diagonal _
      rw [Matrix.diagonal_mul_diagonal]; ext i j; fin_cases i <;> fin_cases j <;> simp [mul_pow]⟩
/-- Diagonal `1 × 1` block representation `ρ₂(g) = (χ(g)^e) ∈ GL₁(ZMod (ℓ^n))`. -/
@[expose] def eisensteinBlockRight (ℓ : ℕ) [Fact ℓ.Prime] (E : Type*) [Field E]
    (e n : ℕ) : absoluteGaloisGroup E →* GL (Fin 1) (ZMod (ℓ ^ n)) :=
  let χ := (PadicInt.unitsToZModPow n).toMonoidHom.comp (localCyclotomicCharacter ℓ E)
  ⟨⟨fun g ↦ Matrix.GeneralLinearGroup.scalar (Fin 1) (χ g ^ e), by simp⟩,
    fun _ _ ↦ by simp [mul_pow]⟩
/-- **Concrete Polarized `U(3)` Eisenstein Representation into `CHTGroup (Fin 3) (ZMod (ℓ^n))`**. -/
@[expose] def eisensteinCHT3Rep (ℓ : ℕ) [Fact ℓ.Prime] (E : Type*) [Field E] [NumberField E]
    [IsCMField E] (e n : ℕ) : CMPolarizedGalGroup E →* CHTGroup (Fin 3) (ZMod (ℓ ^ n)) :=
  let R := ZMod (ℓ ^ n); let J₂ := swapGL2 R; let gC := cmConjGalContHom E
  let sc (k : ℕ) : Rˣ →* GL (Fin k) R := Matrix.GeneralLinearGroup.scalar (Fin k)
  let it (k : ℕ) : GL (Fin k) R →* GL (Fin k) R := glInvTranspose (Fin k) R
  let bd : GL (Fin 2) R × GL (Fin 1) R →* GL (Fin 3) R := u3BlockDiagGL
  let χ : absoluteGaloisGroup E →* Rˣ :=
    (PadicInt.unitsToZModPow n).toMonoidHom.comp (localCyclotomicCharacter ℓ E)
  let ρ₁ := eisensteinBlockLeft ℓ E e n; let ρ₂ := eisensteinBlockRight ℓ E e n
  have hχc (g) : χ (gC g) = χ g := by
    dsimp only [χ, MonoidHom.comp_apply, gC]; rw [localCyclotomicCharacter_cmConjGalContHom]
  have hρ₁c (g) : ρ₁ (gC g) = ρ₁ g := Units.ext <| by
    change Matrix.diagonal ![1, ((χ (gC g) ^ (2 * e) : Rˣ) : R)] = Matrix.diagonal ![1, _]; rw [hχc]
  have hρ₂c (g) : ρ₂ (gC g) = ρ₂ g := by change sc 1 (χ (gC g) ^ e) = sc 1 (χ g ^ e); rw [hχc]
  have hJ₂_conj (g) : J₂ * (sc 2 (χ g ^ (2 * e)) * it 2 (ρ₁ g)) = ρ₁ g * J₂ := Units.ext <| by
    change J₂.val * (Matrix.diagonal (fun _ : Fin 2 ↦ ((χ g ^ (2 * e) : Rˣ) : R)) *
        (Matrix.diagonal ![1, (((χ g ^ (2 * e))⁻¹ : Rˣ) : R)])ᵀ) =
      Matrix.diagonal ![1, ((χ g ^ (2 * e) : Rˣ) : R)] * J₂.val
    rw [Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [J₂, swapGL2, Matrix.mul_apply, Fin.sum_univ_two, ← mul_pow, ← Units.val_mul]
  have hJ₂_sq : J₂ * it 2 J₂ = 1 := Units.ext <| by
    change J₂.val * J₂.invᵀ = 1
    ext i j; fin_cases i <;> fin_cases j <;> simp [J₂, swapGL2, Matrix.mul_apply, Fin.sum_univ_two]
  have hBlock_sc (μ : Rˣ) : sc 3 μ = bd (sc 2 μ, sc 1 μ) := Units.ext <| by
    change Matrix.diagonal (fun _ : Fin 3 ↦ (μ : R)) = Matrix.reindexAlgEquiv R R _
      (Matrix.fromBlocks (Matrix.diagonal (fun _ : Fin 2 ↦ (μ : R))) 0 0
        (Matrix.diagonal (fun _ : Fin 1 ↦ (μ : R))))
    rw [show Matrix.fromBlocks (Matrix.diagonal (fun _ : Fin 2 ↦ (μ : R))) 0 0
        (Matrix.diagonal (fun _ : Fin 1 ↦ (μ : R))) =
        (μ : R) • (1 : Matrix (Fin 2 ⊕ Fin 1) (Fin 2 ⊕ Fin 1) R) by
      ext (i | i) (j | j) <;> simp [Matrix.diagonal, Matrix.one_apply], map_smul, map_one]
    ext i j; simp [Matrix.diagonal, Matrix.one_apply]
  have hBlock_it (A : GL (Fin 2) R) (B : GL (Fin 1) R) : it 3 (bd (A, B)) = bd (it 2 A, it 1 B) :=
    Units.ext <| by
      change (Matrix.reindexAlgEquiv R R _ (Matrix.fromBlocks A.inv 0 0 B.inv))ᵀ =
        Matrix.reindexAlgEquiv R R _ (Matrix.fromBlocks A.invᵀ 0 0 B.invᵀ)
      simp only [Matrix.coe_reindexAlgEquiv, Matrix.reindex_apply, Matrix.transpose_submatrix,
        Matrix.fromBlocks_transpose, Matrix.transpose_zero]
  have hρ₂_pol (g) : sc 1 (χ g ^ (2 * e)) * it 1 (ρ₂ g) = ρ₂ g := by
    have hit1 : it 1 (ρ₂ g) = sc 1 (χ g ^ e)⁻¹ := Units.ext <| by
      change ((sc 1 (χ g ^ e))⁻¹ : GL (Fin 1) R).valᵀ = (sc 1 (χ g ^ e)⁻¹).val
      rw [← map_inv]; exact Matrix.diagonal_transpose _
    change sc 1 (χ g ^ (2 * e)) * it 1 (ρ₂ g) = sc 1 (χ g ^ e)
    rw [hit1, ← map_mul, two_mul, pow_add, mul_assoc, mul_inv_cancel, mul_one]
  ⟨⟨fun x ↦ ⟨if x.odd then bd (ρ₁ x.gal * J₂, ρ₂ x.gal) else bd (ρ₁ x.gal, ρ₂ x.gal),
      χ x.gal ^ (2 * e), x.odd⟩,
    CHTGroup.ext (by change bd (ρ₁ 1, ρ₂ 1) = 1; rw [map_one, map_one]; exact map_one bd)
      (by change χ 1 ^ (2 * e) = 1; rw [map_one, one_pow]) rfl⟩,
    fun ⟨gx, hx⟩ ⟨gy, hy⟩ ↦ CHTGroup.ext (by
      cases hx <;> cases hy
      · change bd (ρ₁ (gx * gy), ρ₂ (gx * gy)) = bd (ρ₁ gx, ρ₂ gx) * bd (ρ₁ gy, ρ₂ gy)
        rw [← map_mul bd, Prod.mk_mul_mk, map_mul, map_mul]
      · change bd (ρ₁ (gx * gy) * J₂, ρ₂ (gx * gy)) = bd (ρ₁ gx, ρ₂ gx) * bd (ρ₁ gy * J₂, ρ₂ gy)
        rw [← map_mul bd, Prod.mk_mul_mk, map_mul, map_mul, mul_assoc]
      · change bd (ρ₁ (gx * gC gy) * J₂, ρ₂ (gx * gC gy)) =
          bd (ρ₁ gx * J₂, ρ₂ gx) * (sc 3 (χ gy ^ (2 * e)) * it 3 (bd (ρ₁ gy, ρ₂ gy)))
        simp only [map_mul, hρ₁c, hρ₂c, hBlock_sc, hBlock_it, ← map_mul bd, Prod.mk_mul_mk,
          mul_assoc, hJ₂_conj, hρ₂_pol]
      · change bd (ρ₁ (gx * gC gy), ρ₂ (gx * gC gy)) =
          bd (ρ₁ gx * J₂, ρ₂ gx) * (sc 3 (χ gy ^ (2 * e)) * it 3 (bd (ρ₁ gy * J₂, ρ₂ gy)))
        simp only [map_mul, hρ₁c, hρ₂c, hBlock_sc, hBlock_it, ← map_mul bd, Prod.mk_mul_mk]
        congr 1; refine Prod.ext ?_ (congrArg (ρ₂ gx * ·) (hρ₂_pol gy).symm)
        rw [← mul_assoc (sc 2 _), mul_assoc (ρ₁ gx), ← mul_assoc J₂, hJ₂_conj, mul_assoc (ρ₁ gy),
          hJ₂_sq, mul_one])
      (by
        cases hx
        · change χ (gx * gy) ^ (2 * e) = _; rw [map_mul, mul_pow]; rfl
        · change χ (gx * gC gy) ^ (2 * e) = _; rw [map_mul, hχc, mul_pow]; rfl) rfl⟩
private abbrev U3Rep := @eisensteinCHT3Rep
private abbrev U3L := @eisensteinBlockLeft
private abbrev U3R := @eisensteinBlockRight
section PolarizedCarrier
variable (ℓ : ℕ) [Fact ℓ.Prime] (E : Type u) [Field E] [NumberField E] [IsCMField E]
private abbrev EvGrp (e n : ℕ) := evenSubgroup (U3Rep ℓ E e n)
private def evToGal (e n : ℕ) : EvGrp ℓ E e n →* GAbs E :=
  ⟨⟨fun g ↦ g.1.gal, rfl⟩, fun g₁ g₂ ↦ by
    change g₁.1.gal * (if g₁.1.odd then _ else g₂.1.gal) = _
    rw [show g₁.1.odd = false from mem_evenSubgroup_iff.mp g₁.2]; rfl⟩
private abbrev BlkAdj (e n : ℕ) := BlockGMAAdjoint ((U3L ℓ E e n).comp (evToGal ℓ E e n))
  ((U3R ℓ E e n).comp (evToGal ℓ E e n)) (ZMod (ℓ ^ n))
private def row0Hom (e n : ℕ) : ZMod (ℓ ^ n) →+ BlkAdj ℓ E e n :=
  ⟨⟨fun x ↦ ⟨Matrix.of fun i _ ↦ if i = 0 then x else 0⟩, BlockGMAAdjoint.ext <| by
      rw [BlockGMAAdjoint.toMatrix_zero]; ext i j; fin_cases i <;> fin_cases j <;> simp⟩,
   fun _ _ ↦ BlockGMAAdjoint.ext <| by
     rw [BlockGMAAdjoint.toMatrix_add]; ext i j; fin_cases i <;> fin_cases j <;> simp⟩
end PolarizedCarrier
section PolarizedHelpers
section GeneralG
variable {ℓ : ℕ} [Fact ℓ.Prime] {G : Type u} [Group G] [TopologicalSpace G]
private lemma inclH1_inj_of_H0_zero (χ : G →ₜ* ℤ_[ℓ]ˣ) (j : ℤ) (n : ℕ)
    (hH0 : ∀ m : DivT χ j, (∀ g : G, g • m = m) → m = 0) :
    Function.Injective (explicitCoeff1 G _ (divEx χ j n).inclDistribMulActionHom
      continuous_of_discreteTopology) := (injective_iff_map_eq_zero _).mpr fun y hy ↦ by
  have hmem : y ∈ (explicitCoeff1 G _ (divEx χ j n).inclDistribMulActionHom
      continuous_of_discreteTopology).ker := hy
  rw [← (divEx χ j n).explicitLongExact_H1A] at hmem; obtain ⟨m, rfl⟩ := hmem
  rw [show m = 0 from Subtype.ext (Iwasawa.DivisiblePadicTateTwist.ext <|
    congrArg DivisiblePadicTateTwist.val <| hH0 ⟨m.1.val⟩ fun g ↦ DivisiblePadicTateTwist.ext
      (congrArg Iwasawa.DivisiblePadicTateTwist.val
        ((FixedPoints.mem_addSubgroup G _ m.1).mp m.2 g))), map_zero]
private lemma loc_coboundary_of_div (χ : G →ₜ* ℤ_[ℓ]ˣ) (j : ℤ) (n : ℕ)
    (hH0 : ∀ m : DivT χ j, (∀ g : G, g • m = m) → m = 0) (c : CZ1 G (ModT χ j n)) (mv : IDivT χ j)
    (hmv : ∀ g : G, (divEx χ j n).incl (c.1 g) = g • mv - mv) :
    ∃ mw : ModT χ j n, ∀ g : G, c.1 g = g • mw - mw := by
  let S_w := divEx χ j n
  have h1 : (QuotientAddGroup.mk c : H1 G (ModT χ j n)) = 0 := inclH1_inj_of_H0_zero χ j n hH0 <| by
    rw [AddMonoidHom.map_zero, explicitCoeff1_eq_explicitMap1]
    trans (explicitMap1 G (ModT χ j n) G (IDivT χ j) (ContinuousMonoidHom.id G) S_w.incl
      continuous_of_discreteTopology S_w.incl_equivariant) (QuotientAddGroup.mk c)
    · exact DFunLike.congr_fun (explicitMap1_congr_of_eq G _ G _ (ContinuousMonoidHom.id G)
        (ContinuousMonoidHom.id G) S_w.inclDistribMulActionHom.toAddMonoidHom S_w.incl rfl
        (AddMonoidHom.ext S_w.inclDistribMulActionHom_apply)) _
    · rw [explicitMap1_mk G (ModT χ j n) G (IDivT χ j) (ContinuousMonoidHom.id G) S_w.incl
        continuous_of_discreteTopology S_w.incl_equivariant c, H1pi_eq_zero_iff, mem_B1_iff]
      exact ⟨mv, fun g ↦ (hmv g).symm.trans (cocyclesMap1_apply G (ModT χ j n) G (IDivT χ j)
        (ContinuousMonoidHom.id G) S_w.incl continuous_of_discreteTopology S_w.incl_equivariant
        c g).symm⟩
  obtain ⟨mw, hmw⟩ := mem_B1_iff.mp (H1pi_eq_zero_iff.mp h1); exact ⟨mw, fun g ↦ (hmw g).symm⟩
private def ciToIwaH1 (χ : G →ₜ* ℤ_[ℓ]ˣ) (j : ℤ) : H1 G (DivT χ j) ≃+ H1 G (IDivT χ j) :=
  explicitMap1Equiv G (DivT χ j) G (IDivT χ j) (ContinuousMulEquiv.refl G)
    ⟨⟨fun z ↦ ⟨z.val⟩, fun z ↦ ⟨z.val⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
    continuous_of_discreteTopology continuous_of_discreteTopology (fun _ _ ↦ rfl)
private def cToDivMap (χ : G →ₜ* ℤ_[ℓ]ˣ) (j : ℤ) (n : ℕ) (c : CZ1 G (ModT χ j n)) :
    CZ1 G (DivT χ j) := cocyclesMap1 G (ModT χ j n) G (DivT χ j) (ContinuousMonoidHom.id G)
  ⟨⟨fun z ↦ ⟨((divEx χ j n).incl z).val⟩,
    DivisiblePadicTateTwist.ext (congrArg Iwasawa.DivisiblePadicTateTwist.val
      (divEx χ j n).incl.map_zero)⟩,
   fun a b ↦ DivisiblePadicTateTwist.ext (congrArg Iwasawa.DivisiblePadicTateTwist.val
      ((divEx χ j n).incl.map_add a b))⟩
  continuous_of_discreteTopology (fun g z ↦ DivisiblePadicTateTwist.ext
    (congrArg Iwasawa.DivisiblePadicTateTwist.val ((divEx χ j n).incl_equivariant g z))) c
private lemma ciToIwaH1_cToDiv (χ : G →ₜ* ℤ_[ℓ]ˣ) (j : ℤ) (n : ℕ) (c : CZ1 G (ModT χ j n)) :
    explicitCoeff1 G _ (divEx χ j n).inclDistribMulActionHom continuous_of_discreteTopology
      (QuotientAddGroup.mk c) = ciToIwaH1 χ j (QuotientAddGroup.mk (cToDivMap χ j n c)) := by
  let S_ex := divEx χ j n
  rw [show ciToIwaH1 χ j (QuotientAddGroup.mk (cToDivMap χ j n c)) = explicitMap1 G (DivT χ j) G
      (IDivT χ j) (ContinuousMulEquiv.refl G)
      (⟨⟨fun z ↦ ⟨z.val⟩, fun z ↦ ⟨z.val⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩, fun _ _ ↦ rfl⟩ :
        DivT χ j ≃+ IDivT χ j).toAddMonoidHom continuous_of_discreteTopology (fun _ _ ↦ rfl)
      (QuotientAddGroup.mk (cToDivMap χ j n c)) from explicitMap1Equiv_apply _ _ _ _ _ _ _ _ _ _]
  dsimp only [cToDivMap]
  rw [← explicitMap1_mk G (ModT χ j n) G (DivT χ j) (ContinuousMonoidHom.id G) _
      continuous_of_discreteTopology _ c, ← AddMonoidHom.comp_apply,
    ← explicitMap1_comp G (ModT χ j n) G (DivT χ j) (ContinuousMonoidHom.id G) _
      continuous_of_discreteTopology _ G (IDivT χ j) (ContinuousMulEquiv.refl G) _
      continuous_of_discreteTopology (fun _ _ ↦ rfl), explicitCoeff1_eq_explicitMap1]
  exact DFunLike.congr_fun (explicitMap1_congr_of_eq G _ G _ (ContinuousMonoidHom.id G) _
    S_ex.inclDistribMulActionHom.toAddMonoidHom _ rfl (AddMonoidHom.ext fun z ↦
      Iwasawa.DivisiblePadicTateTwist.ext (congrArg _ (S_ex.inclDistribMulActionHom_apply z)))) _
end GeneralG
variable {E : Type u} [Field E] [NumberField E] [IsCMField E] {ℓ : ℕ} [Fact ℓ.Prime]
private abbrev modCyc (e n : ℕ) (g : GAbs E) : ZMod (ℓ ^ n) :=
  ((u2Z n (LocCyc ℓ E g ^ (-(e : ℤ))) : (ZMod (ℓ ^ n))ˣ) : ZMod (ℓ ^ n))
private lemma plus_mod_coboundary {S : Set (Pl E)} (hSℓ : prS E ℓ ⊆ S) {e : ℕ} (n : ℕ)
    (hH0_E : ∀ m : DivT (CLocCyc ℓ E) (-(e : ℤ)), (∀ g : GAbs E, g • m = m) → m = 0)
    (c : CZ1 (urGal E S) (ModT (urChar ℓ E S hSℓ) (-(e : ℤ)) n)) (m : PadicQuotientZ ℓ)
    (hm : ∀ g : GAbs E, ((divEx (urChar ℓ E S hSℓ) (-(e : ℤ)) n).incl
        (c.1 (urMk E S (cmC E g)))).val - ((divEx (urChar ℓ E S hSℓ) (-(e : ℤ)) n).incl
        (c.1 (urMk E S g))).val = ((LocCyc ℓ E g ^ (-(e : ℤ)) : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) • m - m) :
    ∃ m_mod : ZMod (ℓ ^ n), ∀ g : GAbs E, (c.1 (urMk E S (cmC E g))).val =
      (c.1 (urMk E S g)).val + (modCyc (E := E) (ℓ := ℓ) e n g * m_mod - m_mod) := by
  let χS := urChar ℓ E S hSℓ; let S_ex := divEx χS (-(e : ℤ)) n
  have hz_kill (u) : (ℓ ^ n) • (S_ex.incl (c.1 u)).val = 0 :=
    congrArg Iwasawa.DivisiblePadicTateTwist.val (show (ℓ ^ n) • S_ex.incl (c.1 u) = 0 by
      rw [← S_ex.incl.map_nsmul, ModPowTateTwist.pow_nsmul_eq_zero, S_ex.incl.map_zero])
  have hkill_m : (ℓ ^ n) • m = 0 := congrArg DivisiblePadicTateTwist.val <|
    hH0_E ⟨(ℓ ^ n) • m⟩ fun g ↦ DivisiblePadicTateTwist.ext <| sub_eq_zero.mp <| by
      have h1 := congrArg (fun z : PadicQuotientZ ℓ ↦ (ℓ ^ n) • z) (hm g)
      rw [smul_sub, smul_sub, smul_comm, hz_kill, hz_kill, sub_self] at h1
      change ((CLocCyc ℓ E g ^ (-(e : ℤ)) : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) • ((ℓ ^ n) • m) - (ℓ ^ n) • m = 0
      rw [continuousLocalCyclotomicCharacter_apply]; exact h1.symm
  obtain ⟨mE, hmE⟩ := (S_ex.exact (⟨m⟩ : IDivT χS (-(e : ℤ)))).mp
    (Iwasawa.DivisiblePadicTateTwist.ext hkill_m)
  refine ⟨mE.val, fun g ↦ ?_⟩; let gBar := urMk E S g; let gcBar := urMk E S (cmC E g)
  have hEq_div : S_ex.incl (c.1 gcBar) = S_ex.incl (c.1 gBar + (gBar • mE - mE)) :=
    Iwasawa.DivisiblePadicTateTwist.ext <| by
      rw [S_ex.incl.map_add, S_ex.incl.map_sub, S_ex.incl_equivariant gBar mE, hmE]
      change (S_ex.incl (c.1 gcBar)).val =
        (S_ex.incl (c.1 gBar)).val + ((gBar • (⟨m⟩ : IDivT χS (-(e : ℤ)))).val - m)
      rw [Iwasawa.DivisiblePadicTateTwist.val_smul, unramifiedOutsideCyclotomicChar_mk, ← hm g,
        add_sub_cancel]
  have hval := congrArg ModPowTateTwist.val (S_ex.incl_injective hEq_div)
  change (c.1 gcBar).val = (c.1 gBar).val + ((gBar • mE).val - mE.val) at hval
  rw [hval, ModPowTateTwist.val_smul, charScalar_apply, charPow_apply,
    unramifiedOutsideCyclotomicChar_mk, ← PadicInt.coe_unitsToZModPow_apply]
private lemma lift_plusSha_mod {S : Set (Pl E)} (hSℓ : prS E ℓ ⊆ S) {e : ℕ} (n : ℕ)
    (hH0_E : ∀ m : DivT (CLocCyc ℓ E) (-(e : ℤ)), (∀ g : GAbs E, g • m = m) → m = 0)
    (hH0_S : ∀ m : DivT (urChar ℓ E S hSℓ) (-(e : ℤ)), (∀ g : urGal E S, g • m = m) → m = 0) :
    let GS := urGal E S; let χS := urChar ℓ E S hSℓ; let M_mod := ModT χS (-(e : ℤ)) n
    let S_ex := divEx χS (-(e : ℤ)) n
    ∃ liftMod : Submodule.torsionBy ℤ_[ℓ] (pSha ℓ E S hSℓ e) ((ℓ : ℤ_[ℓ]) ^ n) →+ H1 GS M_mod,
      Function.Injective liftMod ∧ (∀ x (c : CZ1 GS M_mod), liftMod x = (c : H1 GS M_mod) →
        (∀ v : S, ∃ mv : DivT (CLocCyc ℓ (v.1.adicCompletion E)) (-(e : ℤ)),
            ∀ h : GAbs (v.1.adicCompletion E), h • mv - mv = ⟨(S_ex.incl (c.1 (urMk E S
              (Field.absoluteGaloisGroup.map (algebraMap E (v.1.adicCompletion E)) h)))).val⟩)
        ∧ ∃ m_mod : ZMod (ℓ ^ n), ∀ g : GAbs E, (c.1 (urMk E S (cmC E g))).val =
            (c.1 (urMk E S g)).val + (modCyc (E := E) (ℓ := ℓ) e n g * m_mod - m_mod)) := by
  intro GS χS M_mod S_ex
  let inclH1 := explicitCoeff1 GS _ S_ex.inclDistribMulActionHom continuous_of_discreteTopology
  have hinclH1_inj := inclH1_inj_of_H0_zero χS (-(e : ℤ)) n hH0_S
  let eCI := ciToIwaH1 χS (-(e : ℤ))
  let toH1 : Submodule.torsionBy ℤ_[ℓ] (pSha ℓ E S hSℓ e) ((ℓ : ℤ_[ℓ]) ^ n) →+
      H1 GS (DivT χS (-(e : ℤ))) := ⟨⟨fun x ↦ x.1.1.1, rfl⟩, fun _ _ ↦ rfl⟩
  have hlift_ex (x) : ∃ y : H1 GS M_mod, inclH1 y = eCI (toH1 x) := by
    have hx0 : (ℓ ^ n) • toH1 x = 0 := by
      rw [← toH1.map_nsmul, show (ℓ ^ n) • x = 0 from Subtype.ext (by
        rw [← Nat.cast_smul_eq_nsmul ℤ_[ℓ], Nat.cast_pow]; exact x.2), toH1.map_zero]
    change eCI (toH1 x) ∈ inclH1.range; rw [S_ex.explicitLongExact_H1B, AddMonoidHom.mem_ker,
      explicitCoeff1_eq_nsmul GS _ S_ex.projDistribMulActionHom continuous_of_discreteTopology
        S_ex.projDistribMulActionHom_apply, show ℓ ^ n • eCI (toH1 x) = eCI (ℓ ^ n • toH1 x) from
          (eCI.toAddMonoidHom.map_nsmul (ℓ ^ n) (toH1 x)).symm, hx0, eCI.map_zero]
  choose liftFun hliftFun using hlift_ex
  let liftMod : Submodule.torsionBy ℤ_[ℓ] (pSha ℓ E S hSℓ e) ((ℓ : ℤ_[ℓ]) ^ n) →+ H1 GS M_mod :=
    { toFun := liftFun
      map_zero' := hinclH1_inj (by rw [hliftFun 0, inclH1.map_zero, toH1.map_zero, eCI.map_zero])
      map_add' := fun _ _ ↦ hinclH1_inj (by
        rw [inclH1.map_add, hliftFun, hliftFun, hliftFun, toH1.map_add, eCI.map_add]) }
  let cToDiv := cToDivMap χS (-(e : ℤ)) n
  have hcToDiv_eq (x) (c : CZ1 GS M_mod) (hc : liftMod x = (c : H1 GS M_mod)) :
      x.1.1.1 = (cToDiv c : H1 GS _) := eCI.injective <| by
    change eCI (toH1 x) = eCI (cToDiv c : H1 GS _)
    rw [← hliftFun x, show liftFun x = (c : H1 GS M_mod) from hc]; exact ciToIwaH1_cToDiv _ _ _ c
  have hsub (c : CZ1 GS M_mod) (u : GS) : ((cToDiv c).1 u).val = (S_ex.incl (c.1 u)).val :=
    congrArg DivisiblePadicTateTwist.val (cocyclesMap1_apply _ _ _ _ _ _ _ _ c u)
  refine ⟨liftMod, fun a b hab ↦ Subtype.ext (Subtype.ext (Subtype.ext (eCI.injective (by
      change eCI (toH1 a) = eCI (toH1 b)
      rw [← hliftFun a, ← hliftFun b]; exact congrArg inclH1 hab)))),
    fun x c hc ↦ ⟨fun v ↦ ?_, ?_⟩⟩
  · have hsha := (mem_unramifiedOutsideTateShafarevich_iff ℓ E S hSℓ _ x.1.1.1).mp x.1.1.2 v
    rw [hcToDiv_eq x c hc, explicitMap1_mk, H1pi_eq_zero_iff, mem_B1_iff] at hsha
    obtain ⟨mv, hmv⟩ := hsha; refine ⟨mv, fun h ↦ DivisiblePadicTateTwist.ext ?_⟩
    have h1 := congrArg DivisiblePadicTateTwist.val (hmv h); rw [cocyclesMap1_apply] at h1
    exact h1.trans (hsub c _)
  · obtain ⟨m, hm⟩ := (mem_plusTateShafarevich_mk_iff (cToDiv c) (hcToDiv_eq x c hc)).mp x.1.2
    exact plus_mod_coboundary hSℓ n hH0_E c m fun g ↦ by rw [← hsub c, ← hsub c]; exact (hm g).symm
private lemma row0Hom_smul {S : Set (Pl E)} (hSℓ : prS E ℓ ⊆ S) (e n : ℕ) (g : EvGrp ℓ E e n)
    (x : ModT (urChar ℓ E S hSℓ) (-(e : ℤ)) n) :
    row0Hom ℓ E e n ((urMk E S g.1.gal • x).val) = g • row0Hom ℓ E e n x.val := by
  apply BlockGMAAdjoint.ext; rw [BlockGMAAdjoint.toMatrix_smul_group]
  ext i j; rw [matMulRight_apply]; simp_rw [matMulLeft_apply]
  have h1 : (((U3L ℓ E e n).comp (evToGal ℓ E e n)) g).val = Matrix.diagonal
      ![1, (((u2Z n (LocCyc ℓ E g.1.gal) ^ (2 * e) : (ZMod (ℓ ^ n))ˣ) : ZMod (ℓ ^ n)))] := rfl
  have h2 : (((U3R ℓ E e n).comp (evToGal ℓ E e n)) g)⁻¹.val = Matrix.diagonal
      (fun _ : Fin 1 ↦ (((u2Z n (LocCyc ℓ E g.1.gal) ^ e)⁻¹ : (ZMod (ℓ ^ n))ˣ) : ZMod (ℓ ^ n))) :=
    by change (Matrix.GeneralLinearGroup.scalar (Fin 1) _ )⁻¹.val = _; rw [← map_inv]; rfl
  rw [h1, h2]; fin_cases j; fin_cases i
  · change ((urMk E S g.1.gal • x).val) = ∑ k : Fin 1, (Matrix.diagonal _) k 0 •
      ∑ m : Fin 2, (Matrix.diagonal _) 0 m • (row0Hom ℓ E e n x.val).toMatrix m k
    rw [ModPowTateTwist.val_smul, charScalar_apply, charPow_apply,
      unramifiedOutsideCyclotomicChar_mk, ← PadicInt.coe_unitsToZModPow_apply, map_zpow,
      zpow_neg, zpow_natCast]; simp [row0Hom, Matrix.diagonal_apply]
  · simp [row0Hom, Matrix.diagonal_apply]
private def cocToBlock {S : Set (Pl E)} (hSℓ : prS E ℓ ⊆ S) (e n : ℕ) :
    CZ1 (urGal E S) (ModT (urChar ℓ E S hSℓ) (-(e : ℤ)) n) →+
      oneCocycleSubmodule (ZMod (ℓ ^ n)) (EvGrp ℓ E e n) (BlkAdj ℓ E e n) :=
  ⟨⟨fun c ↦ ⟨fun g ↦ row0Hom ℓ E e n (c.1 (urMk E S g.1.gal)).val, fun g₁ g₂ ↦ by
      dsimp only; rw [show (g₁ * g₂).1.gal = g₁.1.gal * g₂.1.gal from
        (evToGal ℓ E e n).map_mul g₁ g₂, map_mul (urMk E S), (mem_Z1_iff.mp c.2).2,
        ModPowTateTwist.val_add, add_comm, map_add, row0Hom_smul]⟩,
    Subtype.ext <| funext fun _ ↦ map_zero (row0Hom ℓ E e n)⟩,
   fun _ _ ↦ Subtype.ext <| funext fun _ ↦ map_add (row0Hom ℓ E e n) _ _⟩
private def h1ToBlock {S : Set (Pl E)} (hSℓ : prS E ℓ ⊆ S) (e n : ℕ) :
    H1 (urGal E S) (ModT (urChar ℓ E S hSℓ) (-(e : ℤ)) n) →+
      FirstCohomology (EvGrp ℓ E e n) (BlkAdj ℓ E e n) :=
  QuotientAddGroup.lift _ ((firstCohomologyLinearMk (ZMod (ℓ ^ n)) (EvGrp ℓ E e n)
      _).toAddMonoidHom.comp (cocToBlock hSℓ e n)) fun c hc ↦ by
    obtain ⟨m, hm⟩ := mem_B1_iff.mp hc
    change firstCohomologyLinearMk (ZMod (ℓ ^ n)) _ _ (cocToBlock hSℓ e n c) = 0
    rw [firstCohomologyLinearMk_apply, firstCohomologyMk_eq_zero_iff_exists]
    refine ⟨row0Hom ℓ E e n m.val, fun g ↦ ?_⟩
    change row0Hom ℓ E e n (c.1 (urMk E S g.1.gal)).val =
      g • row0Hom ℓ E e n m.val - row0Hom ℓ E e n m.val
    rw [show c.1 (urMk E S g.1.gal) = urMk E S g.1.gal • m - m from (hm _).symm,
      ModPowTateTwist.val_sub, map_sub, row0Hom_smul]
private lemma u3Even_eq (e n : ℕ) (g : EvGrp ℓ E e n) : evenRep (U3Rep ℓ E e n) g =
    u3BlockDiagGL (((U3L ℓ E e n).comp (evToGal ℓ E e n)) g,
      ((U3R ℓ E e n).comp (evToGal ℓ E e n)) g) := by
  change (if g.1.odd then _ else u3BlockDiagGL _) = _
  rw [show g.1.odd = false from mem_evenSubgroup_iff.mp g.2]; rfl
private def h1ToPol {S : Set (Pl E)} (hSℓ : prS E ℓ ⊆ S) (e n : ℕ) :
    H1 (urGal E S) (ModT (urChar ℓ E S hSℓ) (-(e : ℤ)) n) →+
      FirstCohomology (CMPolarizedGalGroup E) (PolarizedAdjointModule (U3Rep ℓ E e n)) :=
  (u3BlockToPolarizedH1 (U3Rep ℓ E e n) ((U3L ℓ E e n).comp (evToGal ℓ E e n))
    ((U3R ℓ E e n).comp (evToGal ℓ E e n)) (u3Even_eq e n)
    (CMPolarizedGalGroup.c₀ E) rfl).toAddMonoidHom.comp (h1ToBlock hSℓ e n)
private lemma h1ToPol_props {S : Set (Pl E)} (hSℓ : prS E ℓ ⊆ S) (e n : ℕ) :
    let r₀ := U3Rep ℓ E e n; let GS := urGal E S; let M_mod := ModT (urChar ℓ E S hSℓ) (-(e : ℤ)) n
    Function.Injective (h1ToPol hSℓ e n) ∧
      (∀ (c : CZ1 GS M_mod) {D I : Type u} [Group D] [Group I] (φ : D →* GAbs E) (ι : I →* D),
          (∀ σ : I, (c.1 (urMk E S (φ (ι σ)))).val = 0) →
          (∀ σ : I, (c.1 (urMk E S (cmC E (φ (ι σ))))).val = 0) →
          cohomPullbackLinearMap (ZMod (ℓ ^ n)) ((CMPolarizedGalGroup.ofEven E).comp φ)
            (PolarizedAdjointModule r₀) (h1ToPol hSℓ e n (QuotientAddGroup.mk c)) ∈
              unramifiedH1 (ZMod (ℓ ^ n)) ι _) ∧
      (∀ (c : CZ1 GS M_mod) {D : Type u} [Group D] (φ : D →* GAbs E) (m₁ m₂ : ZMod (ℓ ^ n)),
          (∀ d : D, (c.1 (urMk E S (φ d))).val = modCyc (E := E) (ℓ := ℓ) e n (φ d) * m₁ - m₁) →
          (∀ d : D, (c.1 (urMk E S (cmC E (φ d)))).val =
            modCyc (E := E) (ℓ := ℓ) e n (φ d) * m₂ - m₂) →
          cohomPullbackLinearMap (ZMod (ℓ ^ n)) ((CMPolarizedGalGroup.ofEven E).comp φ)
            (PolarizedAdjointModule r₀) (h1ToPol hSℓ e n (QuotientAddGroup.mk c)) = 0) := by
  intro r₀ GS M_mod
  let ρ₁' := (U3L ℓ E e n).comp (evToGal ℓ E e n); let ρ₂' := (U3R ℓ E e n).comp (evToGal ℓ E e n)
  let ρ0 := row0Hom ℓ E e n; let c₀ := CMPolarizedGalGroup.c₀ E
  have hodd_mat : (r₀ c₀).mat = u3BlockDiagGL (swapGL2 (ZMod (ℓ ^ n)), 1) := by
    change u3BlockDiagGL (U3L ℓ E e n 1 * swapGL2 _, U3R ℓ E e n 1) = _; simp
  have hfH1_inj : Function.Injective (h1ToBlock hSℓ e n) :=
    (injective_iff_map_eq_zero (h1ToBlock hSℓ e n)).mpr fun y hy ↦ by
      induction y using QuotientAddGroup.induction_on with | _ c =>
      change firstCohomologyLinearMk (ZMod (ℓ ^ n)) _ _ (cocToBlock hSℓ e n c) = 0 at hy
      rw [firstCohomologyLinearMk_apply, firstCohomologyMk_eq_zero_iff_exists] at hy
      obtain ⟨M₀, hM₀⟩ := hy
      rw [H1pi_eq_zero_iff, mem_B1_iff]; refine ⟨⟨M₀.toMatrix 0 0⟩, fun gBar ↦ ?_⟩
      obtain ⟨g, rfl⟩ := surjective_unramifiedOutsideMk E S gBar
      let eg : EvGrp ℓ E e n := ⟨CMPolarizedGalGroup.ofEven E g, rfl⟩
      have h0 := congrArg (fun X : BlkAdj ℓ E e n ↦ X.toMatrix 0 0) (hM₀ eg)
      have h0' : (eg • ρ0 (M₀.toMatrix 0 0)).toMatrix 0 0 = (eg • M₀).toMatrix 0 0 := by
        rw [BlockGMAAdjoint.toMatrix_smul_group, BlockGMAAdjoint.toMatrix_smul_group,
          matMulRight_apply, matMulRight_apply]; simp_rw [matMulLeft_apply]
        have h1 : (ρ₁' eg).val = Matrix.diagonal
            ![1, (((u2Z n (LocCyc ℓ E g) ^ (2 * e) : (ZMod (ℓ ^ n))ˣ) : ZMod (ℓ ^ n)))] := rfl
        rw [h1]; simp [ρ0, row0Hom, Matrix.diagonal_apply]
      rw [BlockGMAAdjoint.toMatrix_sub, Matrix.sub_apply, ← h0',
        ← row0Hom_smul hSℓ e n eg ⟨M₀.toMatrix 0 0⟩] at h0; exact ModPowTateTwist.ext h0.symm
  have hpull_zero {D : Type u} [Group D] (ψ : D →* EvGrp ℓ E e n) (c : CZ1 GS M_mod)
      (m₀ : ZMod (ℓ ^ n)) (hcob : ∀ d : D, (c.1 (urMk E S (ψ d).1.gal)).val =
        modCyc (E := E) (ℓ := ℓ) e n (ψ d).1.gal * m₀ - m₀) :
      cohomPullbackLinearMap (ZMod (ℓ ^ n)) ψ (BlkAdj ℓ E e n)
        (h1ToBlock hSℓ e n (QuotientAddGroup.mk c)) = 0 := by
    change cohomPullbackLinearMap (ZMod (ℓ ^ n)) ψ _
      (firstCohomologyLinearMk (ZMod (ℓ ^ n)) _ _ (cocToBlock hSℓ e n c)) = 0
    rw [cohomPullbackLinearMap_apply_mk, firstCohomologyLinearMk_apply,
      firstCohomologyMk_eq_zero_iff_exists]
    refine ⟨PullbackAction.of (ρ0 m₀), fun d ↦ PullbackAction.ext ?_⟩
    rw [cocyclePullbackLinearMap_apply_val, PullbackAction.val_sub, PullbackAction.val_smul_group]
    change ρ0 (c.1 (urMk E S (ψ d).1.gal)).val = (ψ d) • ρ0 m₀ - ρ0 m₀
    rw [← row0Hom_smul hSℓ e n (ψ d) ⟨m₀⟩, ← map_sub]; congr 1
    change (c.1 (urMk E S (ψ d).1.gal)).val = ((urMk E S (ψ d).1.gal • (⟨m₀⟩ : M_mod)).val) - m₀
    rw [hcob d, ModPowTateTwist.val_smul, charScalar_apply, charPow_apply,
      unramifiedOutsideCyclotomicChar_mk, ← PadicInt.coe_unitsToZModPow_apply]
  let evOf {D : Type u} [Group D] (φ : D →* GAbs E) : D →* EvGrp ℓ E e n :=
    ⟨⟨fun d ↦ ⟨CMPolarizedGalGroup.ofEven E (φ d), rfl⟩, Subtype.ext (by simp)⟩,
      fun _ _ ↦ Subtype.ext (by simp)⟩
  refine ⟨(u3BlockToPolarizedH1_injective r₀ ρ₁' ρ₂' (u3Even_eq e n) c₀ rfl
      (swapGL2 _) 1 hodd_mat).comp hfH1_inj,
    fun c D I _ _ φ ι h1 h2 ↦ (mem_polarizedSelmerModule_iff _ _ _).mp
      (u3BlockToPolarizedH1_mem_unramifiedPolarizedSelmer r₀ ρ₁' ρ₂' (u3Even_eq e n) c₀ rfl
        (V := PUnit.{1}) (D_grp := fun _ ↦ D) (I_grp := fun _ ↦ I) (fun _ ↦ evOf φ) (fun _ ↦ ι)
        (cocToBlock hSℓ e n c) (fun _ σ ↦ by
          change ρ0 (c.1 (urMk E S (φ (ι σ)))).val = 0; rw [h1 σ]; exact map_zero _)
        (fun _ σ ↦ by
          have hgal : (c₀⁻¹ * (evOf φ (ι σ)).1 * c₀).gal = cmC E (φ (ι σ)) :=
            congrArg CMPolarizedGalGroup.gal (CMPolarizedGalGroup.conj_c₀_ofEven _)
          change ρ0 (c.1 (urMk E S _)).val = 0; rw [hgal, h2 σ, map_zero])) PUnit.unit,
    fun c D _ φ m₁ m₂ h1 h2 ↦ by
      let conjEv : D →* EvGrp ℓ E e n :=
        ⟨⟨fun d ↦ ⟨c₀⁻¹ * CMPolarizedGalGroup.ofEven E (φ d) * c₀,
            normal_conj_mem (EvGrp ℓ E e n) c₀ ⟨CMPolarizedGalGroup.ofEven E (φ d), rfl⟩⟩,
          Subtype.ext (by simp)⟩,
         fun _ _ ↦ Subtype.ext (by simp only [map_mul, Subgroup.coe_mul]; group)⟩
      have hconj := hpull_zero conjEv c m₂ fun d ↦ by
        rw [show (conjEv d).1.gal = cmC E (φ d) from
          congrArg CMPolarizedGalGroup.gal (CMPolarizedGalGroup.conj_c₀_ofEven _), h2 d]
        dsimp only [modCyc]; rw [localCyclotomicCharacter_cmConjGalContHom]
      exact (mem_tateShafarevichModule_iff).mp (u3BlockToPolarizedH1_mem_polarizedSha r₀ ρ₁' ρ₂'
        (u3Even_eq e n) c₀ rfl (V := PUnit.{1}) (D_grp := fun _ ↦ D) (fun _ ↦ evOf φ)
        (h1ToBlock hSℓ e n (QuotientAddGroup.mk c)) (fun _ ↦ hpull_zero (evOf φ) c m₁ h1)
        (fun _ ↦ hconj)) PUnit.unit⟩
end PolarizedHelpers
/-- **Main Seam S3a→S3b Bridge: Unconditional Concrete Injective Cocycle Embedding of
`plusTateShafarevich` Into `ShaSelmerCocycle.polarizedSelmerModule`**. -/
theorem plusTateShafarevich_to_polarizedSelmer_injective
    {E : Type u} [Field E] [NumberField E] [IsCMField E] {N e ℓ : ℕ} [hℓ : Fact ℓ.Prime]
    (he : 1 ≤ e) (hDisc : (NumberField.discr E).natAbs ∣ N)
    (hAdm : IsU3CongruenceAdmissiblePrime E N e ℓ) (n : ℕ) :
    let S_all := primesAboveSet E (2 * N * ℓ); let Sℓ := primesAboveSet E ℓ
    let V_ur := {v : HeightOneSpectrum (𝓞 E) // v ∉ Sℓ}
    let V_p := {v : HeightOneSpectrum (𝓞 E) // v ∈ Sℓ}
    let placeOf : V_ur ⊕ V_p → HeightOneSpectrum (𝓞 E) := Sum.elim Subtype.val Subtype.val
    let D_all : V_ur ⊕ V_p → Type _ := fun v ↦ absoluteGaloisGroup ((placeOf v).adicCompletion E)
    let δ_all : ∀ v : V_ur ⊕ V_p, D_all v →* CMPolarizedGalGroup E := fun v ↦
      (CMPolarizedGalGroup.ofEven E).comp
        (Field.absoluteGaloisGroup.map (algebraMap E ((placeOf v).adicCompletion E)))
    let I_ur : V_ur → Type _ := fun v ↦ inertiaSubgroup (v.1.adicCompletion E)
    let ι_ur : ∀ v : V_ur, I_ur v →* D_all (.inl v) := fun v ↦
      (inertiaSubgroup (v.1.adicCompletion E)).subtype
    let r₀ := eisensteinCHT3Rep ℓ E e n
    ∀ (L_cris : ∀ w : V_p, Submodule (ZMod (ℓ ^ n))
        (FirstCohomology (D_all (.inr w)) (PullbackAction (δ_all (.inr w))
          (PolarizedAdjointModule r₀)))),
      let H1_pol := polarizedSelmerModule (ZMod (ℓ ^ n)) r₀ δ_all
        (polarizedCrystallineSelmerStructure (ZMod (ℓ ^ n)) r₀ δ_all ι_ur L_cris)
      let _ : Module ℤ_[ℓ] H1_pol := Module.compHom _ (PadicInt.toZModPow n)
      (∃ Φ : Submodule.torsionBy ℤ_[ℓ]
          (plusTateShafarevich ℓ E S_all (primesAboveSet_le_mul_left E (2 * N) ℓ) e)
          ((ℓ : ℤ_[ℓ]) ^ n) →ₗ[ℤ_[ℓ]] H1_pol, Function.Injective Φ) ∧
      Module.length ℤ_[ℓ] (Submodule.torsionBy ℤ_[ℓ]
        (plusTateShafarevich ℓ E S_all (primesAboveSet_le_mul_left E (2 * N) ℓ) e)
        ((ℓ : ℤ_[ℓ]) ^ n)) ≤ Module.length ℤ_[ℓ] H1_pol := by
  classical
  intro S_all Sℓ V_ur V_p placeOf D_all δ_all I_ur ι_ur r₀ L_cris H1_pol _
  let hSℓ_all : Sℓ ⊆ S_all := primesAboveSet_le_mul_left E (2 * N) ℓ
  obtain ⟨_, _, hH0_loc, hH0_E, hH0_glob⟩ :=
    surjective_localCyclotomicCharacter_of_not_dvd_discr he hDisc hAdm
  let GS := urGal E S_all; let χS := urChar ℓ E S_all hSℓ_all; let M_mod := ModT χS (-(e : ℤ)) n
  let S_ex := divEx χS (-(e : ℤ)) n; let toPol := h1ToPol hSℓ_all e n
  obtain ⟨liftMod, hlift_inj, hlift_props⟩ := lift_plusSha_mod hSℓ_all n hH0_E (hH0_glob _ _)
  obtain ⟨htoPol_inj, htoPol_ur, htoPol_zero⟩ := h1ToPol_props hSℓ_all e n
  have hmem_pol : ∀ x, toPol (liftMod x) ∈ H1_pol := fun x ↦ by
    obtain ⟨c, hc⟩ := QuotientAddGroup.mk_surjective (liftMod x)
    obtain ⟨hloc_sha, m_mod, hm_mod⟩ := hlift_props x c hc.symm
    rw [mem_polarizedSelmerModule_iff]; rintro (w | w)
    · rw [← hc]
      let φw : D_all (.inl w) →* GAbs E :=
        (Field.absoluteGaloisGroup.map (algebraMap E (w.1.adicCompletion E))).toMonoidHom
      have hchar1 (σ : I_ur w) : LocCyc ℓ (w.1.adicCompletion E) σ.1 = 1 :=
        localCyclotomicCharacter_eq_one_of_mem_inertiaSubgroup ℓ
          (coprime_ringChar_adicCompletion (fun hm ↦ w.2
            ((Set.ext_iff.mp (primesAboveSet_eq_iwasawa E ℓ) w.1).mpr hm))) σ.2
      have hinertia_val (σ : I_ur w) : (c.1 (urMk E S_all (φw (ι_ur w σ)))).val = 0 := by
        by_cases hw_all : w.1 ∈ S_all
        · obtain ⟨mv, hmv⟩ := hloc_sha ⟨w.1, hw_all⟩
          have hd0 : (σ.1 • mv - mv).val = 0 := by
            change ((CLocCyc ℓ (w.1.adicCompletion E) σ.1 ^ (-(e : ℤ)) : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) •
              mv.val - mv.val = 0
            rw [continuousLocalCyclotomicCharacter_apply, hchar1 σ, one_zpow, Units.val_one,
              one_smul, sub_self]
          exact congrArg ModPowTateTwist.val <| S_ex.incl_injective <|
            (Iwasawa.DivisiblePadicTateTwist.ext ((congrArg DivisiblePadicTateTwist.val
              (hmv σ.1)).symm.trans hd0)).trans S_ex.incl.map_zero.symm
        · rw [show φw (ι_ur w σ) = Field.absoluteGaloisGroup.map (algebraMap E _) σ.1 from rfl,
            urMk_inertia_one hw_all σ.2, map_one_of_mem_Z1 c.2]; rfl
      exact htoPol_ur c φw (ι_ur w) hinertia_val fun σ ↦ by
        rw [hm_mod, hinertia_val σ]; dsimp only [modCyc]
        rw [show φw (ι_ur w σ) = Field.absoluteGaloisGroup.map (algebraMap E _) σ.1 from rfl,
          localCyclotomicCharacter_map, hchar1 σ, one_zpow, map_one, Units.val_one, one_mul,
          sub_self, add_zero]
    · suffices hzero : cohomPullbackLinearMap (ZMod (ℓ ^ n)) (δ_all (.inr w))
          (PolarizedAdjointModule r₀) (toPol (liftMod x)) = 0 by
        change cohomPullbackLinearMap _ _ _ _ ∈ L_cris w; rw [hzero]; exact Submodule.zero_mem _
      let Gw := GAbs (w.1.adicCompletion E); let χw := CLocCyc ℓ (w.1.adicCompletion E)
      let φwC := Field.absoluteGaloisGroup.map (algebraMap E (w.1.adicCompletion E))
      let φw := φwC.toMonoidHom
      let cw : CZ1 Gw (ModT χw (-(e : ℤ)) n) := cocyclesMap1 GS M_mod Gw (ModT χw (-(e : ℤ)) n)
        ((urMk E S_all).comp φwC) ⟨⟨fun z ↦ ⟨z.val⟩, rfl⟩, fun _ _ ↦ rfl⟩
        continuous_of_discreteTopology (fun h z ↦ by
          ext1; change ((urMk E S_all (φw h) • z).val) = (h • (⟨z.val⟩ : ModT χw (-(e : ℤ)) n)).val
          rw [ModPowTateTwist.val_smul, ModPowTateTwist.val_smul, charScalar_apply,
            charScalar_apply, charPow_apply, charPow_apply, unramifiedOutsideCyclotomicChar_mk,
            show φw h = φwC h from rfl, localCyclotomicCharacter_map,
            continuousLocalCyclotomicCharacter_apply]) c
      obtain ⟨mv, hmv⟩ := hloc_sha ⟨w.1, hSℓ_all w.2⟩
      obtain ⟨mw, hmw⟩ := loc_coboundary_of_div χw (-(e : ℤ)) n (hH0_loc w.1 w.2) cw ⟨mv.val⟩
        (fun h ↦ Iwasawa.DivisiblePadicTateTwist.ext <|
          (by dsimp only [cw]; rw [cocyclesMap1_apply]; rfl :
            ((divEx χw (-(e : ℤ)) n).incl (cw.1 h)).val =
              (S_ex.incl (c.1 (urMk E S_all (φw h)))).val).trans
            (congrArg DivisiblePadicTateTwist.val (hmv h)).symm)
      have hmw_val (d : Gw) : (c.1 (urMk E S_all (φw d))).val =
          modCyc (E := E) (ℓ := ℓ) e n (φw d) * mw.val - mw.val := by
        have hd := congrArg ModPowTateTwist.val (hmw d)
        dsimp only [cw] at hd; rw [cocyclesMap1_apply] at hd
        change (c.1 (urMk E S_all (φw d))).val = _ at hd
        rw [hd, ModPowTateTwist.val_sub, ModPowTateTwist.val_smul, charScalar_apply, charPow_apply,
          continuousLocalCyclotomicCharacter_apply, show φw d = φwC d from rfl,
          ← localCyclotomicCharacter_map ℓ (algebraMap E _) d, ← PadicInt.coe_unitsToZModPow_apply]
      rw [← hc]
      exact htoPol_zero c φw mw.val (mw.val + m_mod) hmw_val fun d ↦ by rw [hm_mod, hmw_val d]; ring
  let Φ : Submodule.torsionBy ℤ_[ℓ] (pSha ℓ E S_all hSℓ_all e) ((ℓ : ℤ_[ℓ]) ^ n) →ₗ[ℤ_[ℓ]] H1_pol :=
    ⟨⟨fun x ↦ ⟨toPol (liftMod x), hmem_pol x⟩, fun a b ↦ Subtype.ext ((toPol.comp liftMod).map_add
        a b)⟩, fun z x ↦ Subtype.ext <| by
      let a : ℕ := (z.toZModPow n).val; let y : H1_pol := ⟨toPol (liftMod x), hmem_pol x⟩
      obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp (PadicInt.ker_toZModPow (p := ℓ) n ▸
        (by rw [RingHom.mem_ker, map_sub, map_natCast]
            exact sub_eq_zero.mpr (ZMod.natCast_zmod_val _).symm : z - (a : ℤ_[ℓ]) ∈ RingHom.ker _))
      have hzx : z • x = a • x := Subtype.ext <| by
        change z • x.1 = a • x.1
        rw [show z = (a : ℤ_[ℓ]) + q * (ℓ : ℤ_[ℓ]) ^ n by linear_combination hq, add_smul,
          mul_smul, show ((ℓ : ℤ_[ℓ]) ^ n) • x.1 = 0 from x.2, smul_zero, add_zero,
          Nat.cast_smul_eq_nsmul]
      have hza : z • y = a • y := by
        rw [← Nat.cast_smul_eq_nsmul (ZMod (ℓ ^ n)) a]
        exact congrArg (fun r : ZMod (ℓ ^ n) ↦ r • y) (ZMod.natCast_zmod_val _).symm
      rw [hzx, RingHom.id_apply, hza]; exact (toPol.comp liftMod).map_nsmul a x⟩
  exact ⟨⟨Φ, fun _ _ h ↦ hlift_inj (htoPol_inj (congrArg Subtype.val h))⟩,
    Module.length_le_of_injective Φ fun _ _ h ↦ hlift_inj (htoPol_inj (congrArg Subtype.val h))⟩
/-! ### Section 5: Closed $0$-Binder Ground Realizations and Sharpness Witnesses -/
/-- **Sharpness Witnesses** verifying tightness of `e ≥ 1`, `ℓ ∣ |G|`, and `ℓ ≠ 2`. -/
theorem plusShaDescent_sharpness (ℓ : ℕ) [hℓ : Fact ℓ.Prime] :
    (∀ v : HeightOneSpectrum (𝓞 ℚ), v ∉ Iwasawa.primesAboveSet ℚ ℓ →
      ∃ z : ContCohomology.Z1 (absoluteGaloisGroup (v.adicCompletion ℚ))
          (Iwasawa.DivisiblePadicTateTwist
            (continuousLocalCyclotomicCharacter ℓ (v.adicCompletion ℚ)) 0),
        (∀ τ ∈ inertiaSubgroup (v.adicCompletion ℚ), z.1 τ = 0) ∧
        (QuotientAddGroup.mk z : H1 (absoluteGaloisGroup (v.adicCompletion ℚ)) _) ≠ 0) ∧
    (let act (k : ZMod ℓ) (v : Fin 2 → ZMod ℓ) : Fin 2 → ZMod ℓ := ![v 0 + k * v 1, v 1]
     let L : Submodule (ZMod ℓ) (Fin 2 → ZMod ℓ) := Submodule.span (ZMod ℓ) {![(1 : ZMod ℓ), 0]}
     ¬ ∃ W : Submodule (ZMod ℓ) (Fin 2 → ZMod ℓ),
       IsCompl L W ∧ ∀ (k : ZMod ℓ) (v : Fin 2 → ZMod ℓ), v ∈ W → act k v ∈ W) ∧
    (∃ (G : Type) (_ : Group G) (r₀ : G →* CHTGroup (Fin 1) (ZMod 2)),
      ¬ Function.Injective (cohomPullbackLinearMap (ZMod 2) (evenSubgroup r₀).subtype
        (PolarizedAdjointModule r₀))) := by
  refine ⟨fun _ hv ↦ exists_local_unramified_h1_ne ℓ hv, fun ⟨W, ⟨hdisj, hcodisj⟩, hWstab⟩ ↦ ?_,
    ⟨Multiplicative (ZMod 2), inferInstance, zmodTwoJRep (Fin 1) (ZMod 2),
      not_injective_polarized_res_charTwo⟩⟩
  obtain ⟨_, huL, w, hwW, huw⟩ := Submodule.mem_sup.mp
    (hcodisj.eq_top.symm ▸ Submodule.mem_top : (![(0 : ZMod ℓ), 1] : Fin 2 → ZMod ℓ) ∈ _)
  obtain ⟨_, rfl⟩ := Submodule.mem_span_singleton.mp huL
  have hdiff : ![(1 : ZMod ℓ), 0] ∈ W := by
    convert W.sub_mem (hWstab 1 w hwW) hwW using 1
    ext i; fin_cases i <;> simp [show w 1 = 1 by simpa using congrFun huw 1]
  exact one_ne_zero (congrFun ((Submodule.mem_bot (ZMod ℓ)).mp
    (hdisj.le_bot ⟨Submodule.mem_span_singleton_self _, hdiff⟩)) 0)
end PaperLib.NumberTheory.Iwasawa.CongruenceIdeal.PlusShaDescent
