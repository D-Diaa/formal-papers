/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.NumberTheory.Cyclotomic.Basic
public import Mathlib.NumberTheory.NumberField.Cyclotomic.Galois
public import Mathlib.NumberTheory.NumberField.Discriminant.Different
public import Mathlib.NumberTheory.RamificationInertia.Galois
public import Mathlib.NumberTheory.RamificationInertia.Unramified

import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.FieldTheory.SplittingField.IsSplittingField
import Mathlib.NumberTheory.NumberField.Cyclotomic.Basic
import Mathlib.NumberTheory.NumberField.Cyclotomic.Ideal
import Mathlib.NumberTheory.NumberField.Ideal.Basic
import Mathlib.Tactic.NormNum

/-!
# Prime-to-$\ell$ Cyclotomic Conductor Reduction

Formalizes prime-to-$\ell$ conductor extraction for abelian number fields embedded in cyclotomic
fields $\mathbb{Q}(\zeta_M)$:

1. Factors any $M \ge 1$ as $M = \ell^a M_0$ with $\ell \nmid M_0$ (`condCoprimePrimeExp`,
   `condCoprimePrimeToPart`, `condCoprime_factorization`).
2. Certifies that $\ell \nmid |\mathrm{disc}(E)|$ implies $\ell$ is unramified in $\mathcal{O}_E$
   with ramification index $1$ (`condCoprime_unramified_of_not_dvd_discr`).
3. Identifies the $\ell$-inertia subgroup of $\mathrm{Gal}(K/\mathbb{Q})$ for any $M$-th
   cyclotomic field $K / \mathbb{Q}$ under `IsCyclotomicExtension.Rat.galEquivZMod` with the exact
   kernel $\ker((\mathbb{Z}/M\mathbb{Z})^\times \to (\mathbb{Z}/M_0\mathbb{Z})^\times)$
   (`condCoprime_inertia_eq_ker_unitsMap`).
4. Deduces that every subgroup $H \le (\mathbb{Z}/M\mathbb{Z})^\times$ whose fixed field is
   unramified at $\ell$ contains $\ker((\mathbb{Z}/M\mathbb{Z})^\times \to
   (\mathbb{Z}/M_0\mathbb{Z})^\times)$, so every subfield $E \hookrightarrow K$ with
   $\ell \nmid |\mathrm{disc}(E)|$ embeds into every $M_0$-th cyclotomic field (in particular
   `CyclotomicField M₀ ℚ`) and all associated Dirichlet characters have conductor dividing $M_0$
   (`condCoprime_embed_primeToEll_cyclotomic`).
5. Verifies the 0-hypothesis ground realization $M = 11 \cdot 5 = 55 \to M_0 = 5$ on
   $\mathbb{Q}(\zeta_5) \hookrightarrow \mathbb{Q}(\zeta_{55})$
   (`condCoprime_ground_fiftyFive_to_five`).

## References

* L. C. Washington, *Introduction to Cyclotomic Fields*, 2nd ed., GTM **83**, Springer, 1997,
  Chapters 2–3.
* J. Neukirch, *Algebraic Number Theory*, Grundlehren **322**, Springer, 1999, Chapters I–II.
-/

public section

noncomputable section

open IsCyclotomicExtension NumberField
open scoped NumberField

namespace PaperLib.NumberTheory.Automorphic.SiegelThreefold

/-- Exact $\ell$-adic exponent $a = v_\ell(M)$ in the factorization $M = \ell^a M_0$. -/
@[expose]
def condCoprimePrimeExp (ℓ M : ℕ) : ℕ :=
  M.factorization ℓ

/-- Prime-to-$\ell$ part $M_0 = M / \ell^{v_\ell(M)} = \mathrm{ordCompl}_\ell(M)$ of $M$. -/
@[expose]
def condCoprimePrimeToPart (ℓ M : ℕ) : ℕ :=
  ordCompl[ℓ] M

/-- Exact $\ell$-adic exponent vanishes whenever $\ell \nmid M$. -/
@[simp]
theorem condCoprime_primeExp_of_not_dvd {ℓ M : ℕ} (h : ¬ (ℓ ∣ M)) :
    condCoprimePrimeExp ℓ M = 0 :=
  Nat.factorization_eq_zero_of_not_dvd h

/-- **Exact Factorization $M = \ell^a M_0$ with $\gcd(\ell, M_0) = 1$**:
for every prime $\ell$ and $M \ge 1$, the exponent $a = v_\ell(M)$ and prime-to-$\ell$ part $M_0$
satisfy $M = \ell^a M_0$, $1 \le M_0$, $M_0 \mid M$, $\ell \nmid M_0$, and $\gcd(\ell, M_0) = 1$.
-/
theorem condCoprime_factorization {ℓ M : ℕ} (hℓ : ℓ.Prime) (hM : 1 ≤ M) :
    M = ℓ ^ condCoprimePrimeExp ℓ M * condCoprimePrimeToPart ℓ M ∧
      1 ≤ condCoprimePrimeToPart ℓ M ∧
      condCoprimePrimeToPart ℓ M ∣ M ∧
      ¬ (ℓ ∣ condCoprimePrimeToPart ℓ M) ∧
      Nat.Coprime ℓ (condCoprimePrimeToPart ℓ M) := by
  have hM0 : M ≠ 0 := by omega
  have hnd : ¬ (ℓ ∣ condCoprimePrimeToPart ℓ M) := Nat.not_dvd_ordCompl hℓ hM0
  refine ⟨(Nat.ordProj_mul_ordCompl_eq_self M ℓ).symm, Nat.ordCompl_pos ℓ hM0,
    Nat.ordCompl_dvd M ℓ, hnd, hℓ.coprime_iff_not_dvd.mpr hnd⟩

/-- **Unramifiedness from Discriminant Coprimality**:
if $\ell$ is prime and $\ell \nmid |\mathrm{disc}(E)|$, then $\ell$ is unramified in
$\mathcal{O}_E$ and every prime ideal of $\mathcal{O}_E$ above $(\ell)$ has ramification index $1$.
-/
theorem condCoprime_unramified_of_not_dvd_discr {ℓ : ℕ} [hℓ : Fact ℓ.Prime]
    {E : Type*} [Field E] [NumberField E] (hnd : ¬ (ℓ ∣ (NumberField.discr E).natAbs)) :
    Algebra.IsUnramifiedIn (𝓞 E) (Ideal.span {(ℓ : ℤ)}) ∧
      ∀ (P : Ideal (𝓞 E)) [P.IsPrime], P.LiesOver (Ideal.span {(ℓ : ℤ)}) →
        P.ramificationIdx ℤ = 1 := by
  have hndZ : ¬ ((ℓ : ℤ) ∣ NumberField.discr E) := fun h ↦ hnd (Int.natCast_dvd.mp h)
  have hunr : Algebra.IsUnramifiedIn (𝓞 E) (Ideal.span {(ℓ : ℤ)}) :=
    (NumberField.not_dvd_discr_iff_isUnramifiedIn E (𝓞 E)
      (Nat.prime_iff_prime_int.mp hℓ.out)).mp hndZ
  exact ⟨hunr, Algebra.isUnramifiedIn_iff_forall_ramificationIdx_eq_one.mp hunr⟩

/-- Canonical `IsCyclotomicExtension {n} ℚ (CyclotomicField n ℚ)` reconciled with the default
`Algebra ℚ (CyclotomicField n ℚ)` structure. -/
theorem condCoprime_cyclotomicField_isCyclotomic (n : ℕ) :
    IsCyclotomicExtension {n} ℚ (CyclotomicField n ℚ) := by
  have halg : (inferInstance : Algebra ℚ (CyclotomicField n ℚ)) =
      CyclotomicField.algebra n ℚ :=
    Algebra.algebra_ext _ _ (RingHom.congr_fun (Subsingleton.elim _ _))
  exact @Eq.mpr
    (@IsCyclotomicExtension {n} ℚ (CyclotomicField n ℚ) _ _ inferInstance)
    (@IsCyclotomicExtension {n} ℚ (CyclotomicField n ℚ) _ _ (CyclotomicField.algebra n ℚ))
    (congrArg (fun inst ↦ @IsCyclotomicExtension {n} ℚ (CyclotomicField n ℚ) _ _ inst) halg)
    (@CyclotomicField.instIsCyclotomicExtensionSingletonNatSetOfCharZero n ℚ _ _)

/-- Prime-to-$\ell$ cyclotomic intermediate subfield
$\mathbb{Q}(\zeta_M^{\ell^a}) \subseteq K$ of level
$M_0 = \mathrm{condCoprimePrimeToPart}\ \ell\ M$ inside an $M$-th cyclotomic field $K$. -/
@[expose]
def condCoprimePrimeToSubfield (ℓ M : ℕ) [NeZero M] (K : Type*) [Field K] [CharZero K]
    [IsCyclotomicExtension {M} ℚ K] : IntermediateField ℚ K :=
  IntermediateField.adjoin ℚ {(zeta M ℚ K) ^ (ℓ ^ condCoprimePrimeExp ℓ M)}

/-- `condCoprimePrimeToSubfield ℓ M K` is an $M_0$-th cyclotomic extension of $\mathbb{Q}$. -/
theorem condCoprime_primeToSubfield_isCyclotomic {ℓ M : ℕ} [hℓ : Fact ℓ.Prime] [NeZero M]
    (K : Type*) [Field K] [CharZero K] [IsCyclotomicExtension {M} ℚ K] :
    IsCyclotomicExtension {condCoprimePrimeToPart ℓ M} ℚ
      (condCoprimePrimeToSubfield ℓ M K) := by
  have hM1 : 1 ≤ M := Nat.pos_of_ne_zero (NeZero.ne M)
  obtain ⟨hfac, hM₀_pos, _, _, _⟩ := condCoprime_factorization hℓ.out hM1
  let _ : NeZero (condCoprimePrimeToPart ℓ M) := ⟨by omega⟩
  have hζ := IsCyclotomicExtension.zeta_spec M ℚ K
  have hζ₀ : IsPrimitiveRoot ((zeta M ℚ K) ^ (ℓ ^ condCoprimePrimeExp ℓ M))
      (condCoprimePrimeToPart ℓ M) := hζ.pow hM1 hfac
  exact (IntermediateField.isCyclotomicExtension_singleton_iff_eq_adjoin
    (condCoprimePrimeToPart ℓ M) ℚ K (condCoprimePrimeToSubfield ℓ M K) hζ₀).mpr rfl

/-- Under `IsCyclotomicExtension.Rat.galEquivZMod`, the fixing subgroup of
`condCoprimePrimeToSubfield ℓ M K` equals the kernel of the unit reduction map
$(\mathbb{Z}/M\mathbb{Z})^\times \to (\mathbb{Z}/M_0\mathbb{Z})^\times$. -/
theorem condCoprime_primeToSubfield_fixingSubgroup {ℓ M : ℕ} [hℓ : Fact ℓ.Prime]
    [NeZero M] (K : Type*) [Field K] [NumberField K] [IsCyclotomicExtension {M} ℚ K] :
    (IsCyclotomicExtension.Rat.galEquivZMod M K).mapSubgroup
        (condCoprimePrimeToSubfield ℓ M K).fixingSubgroup =
      MonoidHom.ker (ZMod.unitsMap (Nat.ordCompl_dvd M ℓ)) := by
  have hM1 : 1 ≤ M := Nat.pos_of_ne_zero (NeZero.ne M)
  obtain ⟨_, hM₀_pos, hM₀_dvd, _, _⟩ := condCoprime_factorization hℓ.out hM1
  let _ : NeZero (condCoprimePrimeToPart ℓ M) := ⟨by omega⟩
  let K₀ := condCoprimePrimeToSubfield ℓ M K
  have _ : IsCyclotomicExtension {condCoprimePrimeToPart ℓ M} ℚ K₀ :=
    condCoprime_primeToSubfield_isCyclotomic K
  have _ : IsGalois ℚ K₀ :=
    IsCyclotomicExtension.isGalois {condCoprimePrimeToPart ℓ M} ℚ K₀
  ext u
  rw [MulEquiv.mapSubgroup_apply, Subgroup.mem_map, MonoidHom.mem_ker]
  constructor
  · rintro ⟨σ, hσ, rfl⟩
    change (ZMod.unitsMap hM₀_dvd) (IsCyclotomicExtension.Rat.galEquivZMod M K σ) = 1
    rw [← IsCyclotomicExtension.Rat.galEquivZMod_restrictNormal_apply M K K₀ hM₀_dvd σ]
    have hres : σ.restrictNormal K₀ = 1 :=
      AlgEquiv.ext fun x ↦ Subtype.ext <|
        (AlgEquiv.restrictNormal_commutes σ K₀ x).trans
          ((IntermediateField.mem_fixingSubgroup_iff K₀ σ).mp hσ x.1 x.2)
    rw [hres, map_one]
  · intro hu
    let e := IsCyclotomicExtension.Rat.galEquivZMod M K
    refine ⟨e.symm u, ?_, e.apply_symm_apply u⟩
    have hres : (e.symm u).restrictNormal K₀ = 1 := by
      apply (IsCyclotomicExtension.Rat.galEquivZMod (condCoprimePrimeToPart ℓ M) K₀).injective
      rw [map_one, IsCyclotomicExtension.Rat.galEquivZMod_restrictNormal_apply M K K₀ hM₀_dvd,
        e.apply_symm_apply u]
      exact hu
    rw [IntermediateField.mem_fixingSubgroup_iff]
    intro x hx
    have hcom := AlgEquiv.restrictNormal_commutes (e.symm u) K₀ ⟨x, hx⟩
    rw [hres, AlgEquiv.one_apply] at hcom
    exact hcom.symm

private theorem condCoprime_hasSeparableResidueFields {ℓ : ℕ} [hℓ : Fact ℓ.Prime]
    {F : Type*} [Field F] :
    Algebra.HasSeparableResidueFieldsAt ℤ (𝓞 F) (Ideal.span {(ℓ : ℤ)}) := by
  have _ : (Ideal.span {(ℓ : ℤ)}).IsMaximal := Int.ideal_span_isMaximal_of_prime ℓ
  have _ : Finite (ℤ ⧸ Ideal.span {(ℓ : ℤ)}) :=
    Finite.of_equiv (ZMod ℓ) (Int.quotientSpanNatEquivZMod ℓ).symm.toEquiv
  have hbij := Ideal.bijective_algebraMap_quotient_residueField (Ideal.span {(ℓ : ℤ)})
  have _ : Finite (Ideal.span {(ℓ : ℤ)}).ResidueField := Finite.of_surjective _ hbij.2
  have _ : PerfectField (Ideal.span {(ℓ : ℤ)}).ResidueField := inferInstance
  infer_instance

private theorem condCoprime_inertia_le_fixingSubgroup_of_unramified {ℓ M : ℕ}
    [hℓ : Fact ℓ.Prime] {K : Type*} [Field K] [NumberField K]
    [IsCyclotomicExtension {M} ℚ K] (F : IntermediateField ℚ K)
    (hunr : Algebra.IsUnramifiedIn (𝓞 F) (Ideal.span {(ℓ : ℤ)}))
    (P : Ideal (𝓞 K)) [P.IsPrime] [P.LiesOver (Ideal.span {(ℓ : ℤ)})] :
    P.inertia Gal(K/ℚ) ≤ F.fixingSubgroup := by
  have _ : IsAbelianGalois ℚ K := IsCyclotomicExtension.isAbelianGalois {M} ℚ K
  have _ : IsGalois ℚ F := inferInstance
  have _ : (Ideal.span {(ℓ : ℤ)}).IsMaximal := Int.ideal_span_isMaximal_of_prime ℓ
  let pF : Ideal (𝓞 F) := P.under (𝓞 F)
  have _ : pF.IsPrime := Ideal.IsPrime.under (𝓞 F) P
  have _ : pF.LiesOver (Ideal.span {(ℓ : ℤ)}) :=
    ⟨by rw [Ideal.under_under, ← P.over_def (Ideal.span {(ℓ : ℤ)})]⟩
  have _ : Algebra.HasSeparableResidueFieldsAt ℤ (𝓞 F) (Ideal.span {(ℓ : ℤ)}) :=
    condCoprime_hasSeparableResidueFields
  have hram1 : (Ideal.span {(ℓ : ℤ)}).ramificationIdxIn (𝓞 F) = 1 := by
    rw [Ideal.ramificationIdxIn_eq_ramificationIdx (Ideal.span {(ℓ : ℤ)}) pF Gal(F/ℚ)]
    exact hunr.ramificationIdx_eq_one inferInstance
  have hcard1 : Nat.card (pF.inertia Gal(F/ℚ)) = 1 := by
    rw [Ideal.card_inertia_eq_ramificationIdxIn (Ideal.span {(ℓ : ℤ)}) pF, hram1]
  have hsub : Subsingleton (pF.inertia Gal(F/ℚ)) := (Nat.card_eq_one_iff_unique.mp hcard1).1
  let _ : Subsingleton (pF.inertia Gal(F/ℚ)) := hsub
  intro σ hσ
  have hmem : σ.restrictNormal F ∈ pF.inertia Gal(F/ℚ) := by
    rw [Ideal.mem_inertia]
    intro x
    change algebraMap (𝓞 F) (𝓞 K) ((σ.restrictNormal F) • x - x) ∈ P
    rw [map_sub]
    have hcomm : algebraMap (𝓞 F) (𝓞 K) ((σ.restrictNormal F) • x) =
        σ • algebraMap (𝓞 F) (𝓞 K) x := by
      apply FaithfulSMul.algebraMap_injective (𝓞 K) K
      change algebraMap F K ((σ.restrictNormal F) (algebraMap (𝓞 F) F x)) =
        σ (algebraMap F K (algebraMap (𝓞 F) F x))
      exact AlgEquiv.restrictNormal_commutes σ F (algebraMap (𝓞 F) F x)
    rw [hcomm]
    exact Ideal.mem_inertia.mp hσ (algebraMap (𝓞 F) (𝓞 K) x)
  have hres : σ.restrictNormal F = 1 :=
    congrArg Subtype.val
      (Subsingleton.elim (⟨σ.restrictNormal F, hmem⟩ : pF.inertia Gal(F/ℚ)) 1)
  rw [IntermediateField.mem_fixingSubgroup_iff]
  intro x hx
  have hcom := AlgEquiv.restrictNormal_commutes σ F ⟨x, hx⟩
  rw [hres, AlgEquiv.one_apply] at hcom
  exact hcom.symm

/-- **Exact Cyclotomic $\ell$-Inertia Subgroup Identification**:
for every prime $\ell$, modulus $M \ge 1$, $M$-th cyclotomic field $K / \mathbb{Q}$, and prime
ideal $P$ of $\mathcal{O}_K$ above $(\ell)$, the inertia subgroup
$I_P \le \mathrm{Gal}(K/\mathbb{Q})$ equals the fixing subgroup of $\mathbb{Q}(\zeta_{M_0})$, and
its image under `galEquivZMod` is the exact wild+tame kernel
$\ker((\mathbb{Z}/M\mathbb{Z})^\times \to (\mathbb{Z}/M_0\mathbb{Z})^\times)$. -/
theorem condCoprime_inertia_eq_ker_unitsMap {ℓ M : ℕ} [hℓ : Fact ℓ.Prime] [NeZero M]
    (K : Type*) [Field K] [NumberField K] [IsCyclotomicExtension {M} ℚ K]
    (P : Ideal (𝓞 K)) [P.IsPrime] [P.LiesOver (Ideal.span {(ℓ : ℤ)})] :
    P.inertia Gal(K/ℚ) = (condCoprimePrimeToSubfield ℓ M K).fixingSubgroup ∧
      (IsCyclotomicExtension.Rat.galEquivZMod M K).mapSubgroup (P.inertia Gal(K/ℚ)) =
        MonoidHom.ker (ZMod.unitsMap (Nat.ordCompl_dvd M ℓ)) := by
  have hM1 : 1 ≤ M := Nat.pos_of_ne_zero (NeZero.ne M)
  obtain ⟨hfac, hM₀_pos, hM₀_dvd, hnd, hcop⟩ := condCoprime_factorization hℓ.out hM1
  let _ : NeZero (condCoprimePrimeToPart ℓ M) := ⟨by omega⟩
  let K₀ := condCoprimePrimeToSubfield ℓ M K
  have _ : IsCyclotomicExtension {condCoprimePrimeToPart ℓ M} ℚ K₀ :=
    condCoprime_primeToSubfield_isCyclotomic K
  have _ : IsGalois ℚ K := IsCyclotomicExtension.isGalois {M} ℚ K
  have _ : IsGalois ℚ K₀ :=
    IsCyclotomicExtension.isGalois {condCoprimePrimeToPart ℓ M} ℚ K₀
  have _ : (Ideal.span {(ℓ : ℤ)}).IsMaximal := Int.ideal_span_isMaximal_of_prime ℓ
  have _ : Algebra.HasSeparableResidueFieldsAt ℤ (𝓞 K) (Ideal.span {(ℓ : ℤ)}) :=
    condCoprime_hasSeparableResidueFields
  have hK₀_unr : Algebra.IsUnramifiedIn (𝓞 K₀) (Ideal.span {(ℓ : ℤ)}) := by
    rw [Algebra.isUnramifiedIn_iff_forall_ramificationIdx_eq_one]
    intro Q _ hQ
    rw [← Ideal.ramificationIdxIn_eq_ramificationIdx (Ideal.span {(ℓ : ℤ)}) Q Gal(K₀/ℚ)]
    exact IsCyclotomicExtension.Rat.ramificationIdxIn_eq_of_not_dvd ℓ K₀ hnd
  have hle : P.inertia Gal(K/ℚ) ≤ K₀.fixingSubgroup :=
    condCoprime_inertia_le_fixingSubgroup_of_unramified (M := M) K₀ hK₀_unr P
  have hcard_inertia :
      Nat.card (P.inertia Gal(K/ℚ)) = (ℓ ^ condCoprimePrimeExp ℓ M).totient := by
    rw [Ideal.card_inertia_eq_ramificationIdxIn (Ideal.span {(ℓ : ℤ)}) P]
    cases ha : condCoprimePrimeExp ℓ M with
    | zero =>
      rw [pow_zero, Nat.totient_one]
      have hndM : ¬ (ℓ ∣ M) := by rw [hfac, ha, pow_zero, one_mul]; exact hnd
      exact IsCyclotomicExtension.Rat.ramificationIdxIn_eq_of_not_dvd (m := M) ℓ K hndM
    | succ k =>
      rw [IsCyclotomicExtension.Rat.ramificationIdxIn_eq M K (ha ▸ hfac) hnd,
        Nat.totient_prime_pow_succ hℓ.out]
  have hcard_fix : Nat.card K₀.fixingSubgroup = (ℓ ^ condCoprimePrimeExp ℓ M).totient := by
    have hmap := condCoprime_primeToSubfield_fixingSubgroup (ℓ := ℓ) (M := M) K
    have heq_card : Nat.card K₀.fixingSubgroup =
        Nat.card (MonoidHom.ker (ZMod.unitsMap hM₀_dvd)) := by
      change Nat.card K₀.fixingSubgroup =
        Nat.card (MonoidHom.ker (ZMod.unitsMap (Nat.ordCompl_dvd M ℓ)))
      rw [← hmap, MulEquiv.mapSubgroup_apply]
      exact Nat.card_congr ((IsCyclotomicExtension.Rat.galEquivZMod M K).subgroupMap
        K₀.fixingSubgroup).toEquiv
    rw [heq_card]
    have hsurj := ZMod.unitsMap_surjective (m := M) hM₀_dvd
    have hlag := Subgroup.card_eq_card_quotient_mul_card_subgroup
      (MonoidHom.ker (ZMod.unitsMap hM₀_dvd))
    have hquot : Nat.card ((ZMod M)ˣ ⧸ MonoidHom.ker (ZMod.unitsMap hM₀_dvd)) =
        Nat.card (ZMod (condCoprimePrimeToPart ℓ M))ˣ :=
      Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective _ hsurj).toEquiv
    have htotM : M.totient =
        (ℓ ^ condCoprimePrimeExp ℓ M).totient * (condCoprimePrimeToPart ℓ M).totient := by
      conv_lhs => rw [hfac]
      exact Nat.totient_mul (hcop.pow_left _)
    rw [hquot, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ZMod.card_units_eq_totient,
      ZMod.card_units_eq_totient, htotM, mul_comm] at hlag
    exact mul_left_cancel₀ (Nat.totient_pos.mpr hM₀_pos).ne' hlag.symm
  have hEq : P.inertia Gal(K/ℚ) = K₀.fixingSubgroup := by
    classical
    apply SetLike.ext'
    refine Set.eq_of_subset_of_card_le hle ?_
    rw [Fintype.card_eq_nat_card, Fintype.card_eq_nat_card, SetLike.coe_sort_coe,
      SetLike.coe_sort_coe, hcard_inertia, hcard_fix]
  exact ⟨hEq, by rw [hEq]; exact condCoprime_primeToSubfield_fixingSubgroup K⟩

/-- **Unramified Subgroups Contain the $\ell$-Inertia Kernel**:
if $H \le (\mathbb{Z}/M\mathbb{Z})^\times$ has fixed field $F_H \subseteq K$ unramified at $\ell$,
then $\ker((\mathbb{Z}/M\mathbb{Z})^\times \to (\mathbb{Z}/M_0\mathbb{Z})^\times) \le H$ and
$F_H \le \mathbb{Q}(\zeta_{M_0})$. -/
theorem condCoprime_ker_unitsMap_le_of_unramified {ℓ M : ℕ} [hℓ : Fact ℓ.Prime] [NeZero M]
    (K : Type*) [Field K] [NumberField K] [IsCyclotomicExtension {M} ℚ K]
    (H : Subgroup (ZMod M)ˣ)
    (hunr : Algebra.IsUnramifiedIn
      (𝓞 (IntermediateField.fixedField
        ((IsCyclotomicExtension.Rat.galEquivZMod M K).mapSubgroup.symm H)))
      (Ideal.span {(ℓ : ℤ)})) :
    MonoidHom.ker (ZMod.unitsMap (Nat.ordCompl_dvd M ℓ)) ≤ H ∧
      IntermediateField.fixedField
          ((IsCyclotomicExtension.Rat.galEquivZMod M K).mapSubgroup.symm H) ≤
        condCoprimePrimeToSubfield ℓ M K := by
  have _ : IsGalois ℚ K := IsCyclotomicExtension.isGalois {M} ℚ K
  have _ : (Ideal.span {(ℓ : ℤ)}).IsMaximal := Int.ideal_span_isMaximal_of_prime ℓ
  obtain ⟨P, _, _⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral
    (Ideal.span {(ℓ : ℤ)}) (S := 𝓞 K)
  let e := IsCyclotomicExtension.Rat.galEquivZMod M K
  let F_H := IntermediateField.fixedField (e.mapSubgroup.symm H)
  have hle_gal : (condCoprimePrimeToSubfield ℓ M K).fixingSubgroup ≤ F_H.fixingSubgroup := by
    rw [← (condCoprime_inertia_eq_ker_unitsMap (ℓ := ℓ) (M := M) K P).1]
    exact condCoprime_inertia_le_fixingSubgroup_of_unramified (M := M) F_H hunr P
  have hfix : F_H.fixingSubgroup = e.mapSubgroup.symm H :=
    IntermediateField.fixingSubgroup_fixedField _
  have hker_le : MonoidHom.ker (ZMod.unitsMap (Nat.ordCompl_dvd M ℓ)) ≤ H := by
    rw [← condCoprime_primeToSubfield_fixingSubgroup (ℓ := ℓ) (M := M) K,
      ← e.mapSubgroup.apply_symm_apply H, ← hfix]
    exact e.mapSubgroup.monotone hle_gal
  have hfield_le : F_H ≤ condCoprimePrimeToSubfield ℓ M K := by
    rw [← IsGalois.fixedField_fixingSubgroup (condCoprimePrimeToSubfield ℓ M K),
      ← IsGalois.fixedField_fixingSubgroup F_H]
    exact IntermediateField.fixedField_antitone hle_gal
  exact ⟨hker_le, hfield_le⟩

/-- **Cyclotomic Prime-to-$\ell$ Subfield Extraction**:
let $\ell$ be prime, $M \ge 1$, $K / \mathbb{Q}$ any $M$-th cyclotomic field, and $E$ any number
field with an embedding $\iota : E \hookrightarrow K$ such that $\ell \nmid |\mathrm{disc}(E)|$.
Setting $M_0 = \mathrm{condCoprimePrimeToPart}\ \ell\ M$, we have:
1. $M_0 \mid M$, $1 \le M_0$, $\ell \nmid M_0$, and $\gcd(\ell, M_0) = 1$;
2. $\ker((\mathbb{Z}/M\mathbb{Z})^\times \to (\mathbb{Z}/M_0\mathbb{Z})^\times) \le
   \mathrm{galEquivZMod}(\mathrm{Gal}(K/\iota(E)))$;
3. $\iota(E) \le \mathbb{Q}(\zeta_{M_0}) \subseteq K$;
4. an explicit $\mathbb{Q}$-algebra embedding $E \hookrightarrow \mathbb{Q}(\zeta_{M_0})$
   (`CyclotomicField M₀ ℚ`);
5. every Dirichlet character $\chi$ of level $M$ trivial on
   $\mathrm{galEquivZMod}(\mathrm{Gal}(K/\iota(E)))$ has conductor dividing $M_0$ (hence coprime
   to $\ell$). -/
theorem condCoprime_embed_primeToEll_cyclotomic {ℓ M : ℕ} [hℓ : Fact ℓ.Prime] [NeZero M]
    {K E : Type*} [Field K] [NumberField K] [IsCyclotomicExtension {M} ℚ K]
    [Field E] [NumberField E] (ι : E →ₐ[ℚ] K)
    (hnd : ¬ (ℓ ∣ (NumberField.discr E).natAbs)) :
    let M₀ := condCoprimePrimeToPart ℓ M
    M₀ ∣ M ∧ 1 ≤ M₀ ∧ ¬ (ℓ ∣ M₀) ∧ Nat.Coprime ℓ M₀ ∧
      MonoidHom.ker (ZMod.unitsMap (Nat.ordCompl_dvd M ℓ)) ≤
        (IsCyclotomicExtension.Rat.galEquivZMod M K).mapSubgroup
          ι.fieldRange.fixingSubgroup ∧
      ι.fieldRange ≤ condCoprimePrimeToSubfield ℓ M K ∧
      Nonempty (E →ₐ[ℚ] CyclotomicField M₀ ℚ) ∧
      ∀ {R : Type*} [CommRing R] (χ : DirichletCharacter R M),
        (∀ u ∈ (IsCyclotomicExtension.Rat.galEquivZMod M K).mapSubgroup
            ι.fieldRange.fixingSubgroup, χ u = 1) →
          χ.conductor ∣ M₀ ∧ Nat.Coprime ℓ χ.conductor := by
  dsimp only
  have hM1 : 1 ≤ M := Nat.pos_of_ne_zero (NeZero.ne M)
  obtain ⟨_, hM₀_pos, hM₀_dvd, hM₀_nd, hcop⟩ := condCoprime_factorization hℓ.out hM1
  let M₀ := condCoprimePrimeToPart ℓ M
  let _ : NeZero M₀ := ⟨by omega⟩
  have _ : IsGalois ℚ K := IsCyclotomicExtension.isGalois {M} ℚ K
  let eE : E ≃ₐ[ℚ] ι.fieldRange := AlgEquiv.ofInjectiveField ι
  have hdiscr_eq : NumberField.discr ι.fieldRange = NumberField.discr E :=
    NumberField.discr_eq_discr_of_algEquiv ι.fieldRange eE.symm
  have hunr : Algebra.IsUnramifiedIn (𝓞 ι.fieldRange) (Ideal.span {(ℓ : ℤ)}) :=
    (condCoprime_unramified_of_not_dvd_discr (hdiscr_eq ▸ hnd)).1
  let e := IsCyclotomicExtension.Rat.galEquivZMod M K
  let H := e.mapSubgroup ι.fieldRange.fixingSubgroup
  have hFH : IntermediateField.fixedField (e.mapSubgroup.symm H) = ι.fieldRange := by
    rw [e.mapSubgroup.symm_apply_apply, IsGalois.fixedField_fixingSubgroup]
  have hunr' : Algebra.IsUnramifiedIn
      (𝓞 (IntermediateField.fixedField (e.mapSubgroup.symm H))) (Ideal.span {(ℓ : ℤ)}) := by
    rw [hFH]; exact hunr
  obtain ⟨hker_le, hfield_le⟩ :=
    condCoprime_ker_unitsMap_le_of_unramified (ℓ := ℓ) (M := M) K H hunr'
  rw [hFH] at hfield_le
  have _ : IsCyclotomicExtension {M₀} ℚ (condCoprimePrimeToSubfield ℓ M K) :=
    condCoprime_primeToSubfield_isCyclotomic K
  have _ : IsCyclotomicExtension {M₀} ℚ (CyclotomicField M₀ ℚ) :=
    condCoprime_cyclotomicField_isCyclotomic M₀
  have _ : Polynomial.IsSplittingField ℚ (condCoprimePrimeToSubfield ℓ M K)
      (Polynomial.X ^ M₀ - 1) :=
    IsCyclotomicExtension.isSplittingField_X_pow_sub_one M₀ ℚ _
  have _ : Polynomial.IsSplittingField ℚ (CyclotomicField M₀ ℚ) (Polynomial.X ^ M₀ - 1) :=
    IsCyclotomicExtension.isSplittingField_X_pow_sub_one M₀ ℚ _
  let iso : condCoprimePrimeToSubfield ℓ M K ≃ₐ[ℚ] CyclotomicField M₀ ℚ :=
    (Polynomial.IsSplittingField.algEquiv (condCoprimePrimeToSubfield ℓ M K)
      (Polynomial.X ^ M₀ - 1)).trans
      (Polynomial.IsSplittingField.algEquiv (CyclotomicField M₀ ℚ)
        (Polynomial.X ^ M₀ - 1)).symm
  let emb : E →ₐ[ℚ] CyclotomicField M₀ ℚ :=
    (iso.toAlgHom.comp (IntermediateField.inclusion hfield_le)).comp eE.toAlgHom
  refine ⟨hM₀_dvd, hM₀_pos, hM₀_nd, hcop, hker_le, hfield_le, ⟨emb⟩, ?_⟩
  intro R _ χ hχ
  have hfact : χ.FactorsThrough M₀ := by
    rw [DirichletCharacter.factorsThrough_iff_ker_unitsMap hM₀_dvd]
    intro u hu
    rw [MonoidHom.mem_ker, Units.ext_iff, MulChar.coe_toUnitHom, Units.val_one]
    exact hχ u (hker_le hu)
  have hdvd_cond : χ.conductor ∣ M₀ :=
    DirichletCharacter.conductor_dvd_of_mem_conductorSet χ hfact
  exact ⟨hdvd_cond, hcop.coprime_dvd_right hdvd_cond⟩

/-- **Ground Realization ($M = 11 \cdot 5 = 55 \to M_0 = 5$)**:
0-hypothesis verification that $55 = 11^1 \cdot 5$ with $\gcd(11, 5) = 1$,
$11 \nmid |\mathrm{disc}(\mathbb{Q}(\zeta_5))| = 125$, and `condCoprime_embed_primeToEll_cyclotomic`
extracts $M_0 = 5$ on the canonical embedding $\mathbb{Q}(\zeta_5) \hookrightarrow
\mathbb{Q}(\zeta_{55})$. -/
theorem condCoprime_ground_fiftyFive_to_five :
    let _ : Fact (Nat.Prime 11) := ⟨by decide⟩
    let _ : IsCyclotomicExtension {55} ℚ (CyclotomicField 55 ℚ) :=
      condCoprime_cyclotomicField_isCyclotomic 55
    condCoprimePrimeExp 11 55 = 1 ∧
      condCoprimePrimeToPart 11 55 = 5 ∧
      5 ∣ 55 ∧
      Nat.Coprime 11 5 ∧
      ¬ (11 ∣ (NumberField.discr (CyclotomicField 5 ℚ)).natAbs) ∧
      ∃ ι : CyclotomicField 5 ℚ →ₐ[ℚ] CyclotomicField 55 ℚ,
        ι.fieldRange ≤ condCoprimePrimeToSubfield 11 55 (CyclotomicField 55 ℚ) ∧
        MonoidHom.ker (ZMod.unitsMap (Nat.ordCompl_dvd 55 11)) ≤
          (IsCyclotomicExtension.Rat.galEquivZMod 55 (CyclotomicField 55 ℚ)).mapSubgroup
            ι.fieldRange.fixingSubgroup := by
  let _ : Fact (Nat.Prime 11) := ⟨by decide⟩
  let _ : IsCyclotomicExtension {55} ℚ (CyclotomicField 55 ℚ) :=
    condCoprime_cyclotomicField_isCyclotomic 55
  let _ : IsCyclotomicExtension {5} ℚ (CyclotomicField 5 ℚ) :=
    condCoprime_cyclotomicField_isCyclotomic 5
  have h11 : Nat.Prime 11 := by decide
  have hexp : condCoprimePrimeExp 11 55 = 1 := by
    dsimp only [condCoprimePrimeExp]
    rw [show (55 : ℕ) = 11 * 5 by norm_num, Nat.factorization_mul (by norm_num) (by norm_num),
      Finsupp.add_apply, h11.factorization_self,
      Nat.factorization_eq_zero_of_not_dvd (by norm_num : ¬ 11 ∣ 5)]
  have hpart : condCoprimePrimeToPart 11 55 = 5 := by
    change 55 / 11 ^ condCoprimePrimeExp 11 55 = 5
    rw [hexp]; norm_num
  have hdiscr5 : (NumberField.discr (CyclotomicField 5 ℚ)).natAbs = 125 := by
    rw [IsCyclotomicExtension.Rat.natAbs_discr 5 (CyclotomicField 5 ℚ)]
    have hpf : (5 : ℕ).primeFactors = {5} := Nat.Prime.primeFactors (by decide)
    rw [hpf, Finset.prod_singleton, Nat.totient_prime (by decide)]
    norm_num
  have hnd : ¬ (11 ∣ (NumberField.discr (CyclotomicField 5 ℚ)).natAbs) := by
    rw [hdiscr5]; norm_num
  have _ : IsCyclotomicExtension {5} ℚ
      (condCoprimePrimeToSubfield 11 55 (CyclotomicField 55 ℚ)) := by
    simpa only [hpart] using
      condCoprime_primeToSubfield_isCyclotomic (ℓ := 11) (M := 55) (CyclotomicField 55 ℚ)
  have _ : Polynomial.IsSplittingField ℚ (CyclotomicField 5 ℚ) (Polynomial.X ^ 5 - 1) :=
    IsCyclotomicExtension.isSplittingField_X_pow_sub_one 5 ℚ _
  have _ : Polynomial.IsSplittingField ℚ
      (condCoprimePrimeToSubfield 11 55 (CyclotomicField 55 ℚ)) (Polynomial.X ^ 5 - 1) :=
    IsCyclotomicExtension.isSplittingField_X_pow_sub_one 5 ℚ _
  let iso : CyclotomicField 5 ℚ ≃ₐ[ℚ]
      condCoprimePrimeToSubfield 11 55 (CyclotomicField 55 ℚ) :=
    (Polynomial.IsSplittingField.algEquiv (CyclotomicField 5 ℚ) (Polynomial.X ^ 5 - 1)).trans
      (Polynomial.IsSplittingField.algEquiv
        (condCoprimePrimeToSubfield 11 55 (CyclotomicField 55 ℚ))
        (Polynomial.X ^ 5 - 1)).symm
  let ι : CyclotomicField 5 ℚ →ₐ[ℚ] CyclotomicField 55 ℚ :=
    (condCoprimePrimeToSubfield 11 55 (CyclotomicField 55 ℚ)).val.comp iso.toAlgHom
  have hres := condCoprime_embed_primeToEll_cyclotomic.{0, 0, 0} (ℓ := 11) (M := 55) ι hnd
  exact ⟨hexp, hpart, by norm_num, by decide, hnd, ι, hres.2.2.2.2.2.1, hres.2.2.2.2.1⟩

end PaperLib.NumberTheory.Automorphic.SiegelThreefold

end
