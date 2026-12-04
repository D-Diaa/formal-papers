module

public import PaperLib.NumberTheory.Iwasawa.EtalePoitouTate.KummerDivisorValuation
public import PaperLib.NumberTheory.Iwasawa.TateTwistCohomology.KummerRamification
public import TauCeti.RepresentationTheory.Homological.ContCohomology.Transgression

import Mathlib.Data.ZMod.Basic
import TauCeti.NumberTheory.NumberField.SplitsCompletely.GaloisClosure

/-!
# Transgression--Brauer Exactness and $S$-Class-Group Kernel Isomorphism

This module establishes Neukirch--Schmidt--Wingberg Proposition 8.3.11 over an arbitrary algebraic
number field $E$:

1. **Transgression--Brauer kernel isomorphism (`transgressionClassEquiv`,
   `transgressionClassEquiv_mk`)**: for every number field $E$, prime $\ell$, and
   $S \supseteq S_\ell(E)$,
   $$\ker\!\bigl(\mathrm{explicitInfl}_2 : H^2(G_E / N_E, \mu_\ell^{N_E}) \to H^2(G_E,
     \mu_\ell)\bigr) \simeq_+ \mathrm{Cl}_S(\mathcal{O}_E) / \mathrm{Cl}_S(\mathcal{O}_E)^\ell.$$
2. **Unconditional finiteness, divisibility, and vanishing (`finite_h2_kummer_quotient`,
   `dvd_card_h2_kummer_quotient`, `subsingleton_h2_kummer_quot`)**: whenever $S$ is finite and
   contains $S_\ell(E)$, $H^2(G_E / N_E, \mu_\ell^{N_E})$ is finite with cardinality divisible by
   $|\mathrm{Cl}_S(\mathcal{O}_E) / \ell|$, and vanishes for odd $\ell \neq 2$ when $|S| \le 1$
   and $\ell \nmid |\mathrm{Cl}_S(\mathcal{O}_E)|$.

## Main declarations

* `transgressionClassEquiv`, `transgressionClassEquiv_mk`: canonical additive equivalence between
  `(explicitInfl2 (AbsoluteGaloisGroup E) (KummerCoeff E ℓ) N_E).ker` and
  `Additive (sClassGroup (𝓞 E) S ⧸ (powMonoidHom ℓ).range)`, together with its explicit evaluation
  on transgressed Kummer classes.
* `finite_h2_kummer_quotient`, `dvd_card_h2_kummer_quotient`, `subsingleton_h2_kummer_quot`,
  `finite_h2_kummer_quot_rat3`: finiteness, class-group divisibility, single-place odd-prime
  vanishing, and unconditional $\mathbb{Q}$ witness.
-/

public section

noncomputable section

open IsDedekindDomain PaperLib.Iwasawa PaperLib.NumberTheory.Iwasawa NumberField TauCeti
open PaperLib.NumberTheory.Iwasawa.EtalePoitouTate.UnramifiedBrauer
open PaperLib.NumberTheory.Iwasawa.EtalePoitouTate.KummerDivisorValuation
open scoped NumberField PaperLib.NumberTheory.Iwasawa.EtalePoitouTate.UnramifiedBrauer
  PaperLib.NumberTheory.Iwasawa.EtalePoitouTate.KummerDivisorValuation Pointwise Topology
  nonZeroDivisors

namespace PaperLib.NumberTheory.Iwasawa.EtalePoitouTate.TransgressionClassGroup

section TransgressionBrauer

private lemma count_finsetProd_unitOfPrime {E ι : Type*} [Field E] [NumberField E]
    [DecidableEq (HeightOneSpectrum (𝓞 E))]
    (p : ι → HeightOneSpectrum (𝓞 E)) (e : ι → ℤ) (s : Finset ι)
    (v : HeightOneSpectrum (𝓞 E)) :
    FractionalIdeal.count E v
      ((∏ i ∈ s, (p i).unitOfPrime E ^ e i : (FractionalIdeal (𝓞 E)⁰ E)ˣ) :
        FractionalIdeal (𝓞 E)⁰ E) =
      ∑ i ∈ s, if p i = v then e i else 0 := by
  induction s using Finset.cons_induction with
  | empty =>
    rw [Finset.prod_empty, Finset.sum_empty, Units.val_one, FractionalIdeal.count_one]
  | cons i s _ ih =>
    rw [Finset.prod_cons, Finset.sum_cons, Units.val_mul,
      FractionalIdeal.count_mul E v (Units.ne_zero _) (Units.ne_zero _), ih,
      Units.val_zpow_eq_zpow_val, FractionalIdeal.count_zpow, (p i).coe_unitOfPrime E]
    congr 1
    by_cases heq : p i = v
    · simp only [heq, ↓reduceIte, FractionalIdeal.count_maximal E v, mul_one]
    · simp only [heq, ↓reduceIte]
      have hzero : FractionalIdeal.count E v ((p i).asIdeal : FractionalIdeal (𝓞 E)⁰ E) = 0 := by
        rw [FractionalIdeal.count_coeIdeal E v (p i).ne_bot,
          Associates.count_eq_zero_of_ne v.associates_irreducible (p i).associates_irreducible]
        · rfl
        · intro hassoc
          have hle₁ : (p i).asIdeal ≤ v.asIdeal :=
            Ideal.dvd_iff_le.mp (Associates.mk_le_mk_iff_dvd.mp (le_of_eq hassoc))
          have hle₂ : v.asIdeal ≤ (p i).asIdeal :=
            Ideal.dvd_iff_le.mp (Associates.mk_le_mk_iff_dvd.mp (le_of_eq hassoc.symm))
          exact heq (HeightOneSpectrum.ext (le_antisymm hle₁ hle₂))
      rw [hzero, mul_zero]

private def divisorClassHom (E : Type*) [Field E] [NumberField E] (ℓ : ℕ)
    [hℓ : Fact ℓ.Prime] (S : Set (HeightOneSpectrum (𝓞 E))) :
    ({v : HeightOneSpectrum (𝓞 E) // v ∉ S} →₀ ZMod ℓ) →+
      Additive (KummerRamification.sClassGroup (𝓞 E) S ⧸
        (powMonoidHom ℓ : KummerRamification.sClassGroup (𝓞 E) S →*
          KummerRamification.sClassGroup (𝓞 E) S).range) :=
  Finsupp.liftAddHom fun v ↦
    { toFun := fun k ↦ Additive.ofMul
        (QuotientGroup.mk ((KummerRamification.sClassGroupMk (𝓞 E) S v.1.classGroupMk) ^ k.val))
      map_zero' := by
        rw [ZMod.val_zero, pow_zero, QuotientGroup.mk_one, ofMul_one]
      map_add' := fun a b ↦ by
        have : NeZero ℓ := ⟨hℓ.out.ne_zero⟩
        rw [← ofMul_mul, ← QuotientGroup.mk_mul, ← pow_add]
        congr 1
        rw [QuotientGroup.eq]
        let q := (a.val + b.val) / ℓ
        have hmod : a.val + b.val = ℓ * q + (a + b).val := by
          rw [ZMod.val_add]
          exact (Nat.div_add_mod (a.val + b.val) ℓ).symm
        let c := KummerRamification.sClassGroupMk (𝓞 E) S v.1.classGroupMk
        refine ⟨c ^ q, ?_⟩
        change (c ^ q) ^ ℓ = (c ^ (a + b).val)⁻¹ * c ^ (a.val + b.val)
        rw [hmod, pow_add, mul_comm (c ^ (ℓ * q)), ← mul_assoc, inv_mul_cancel, one_mul,
          ← pow_mul, mul_comm q ℓ] }

private lemma divisorClassHom_apply_eq {E : Type*} [Field E] [NumberField E] {ℓ : ℕ}
    [Fact ℓ.Prime] {S : Set (HeightOneSpectrum (𝓞 E))}
    (d : {v : HeightOneSpectrum (𝓞 E) // v ∉ S} →₀ ZMod ℓ) :
    divisorClassHom E ℓ S d =
      Additive.ofMul (QuotientGroup.mk (KummerRamification.sClassGroupMk (𝓞 E) S
        (ClassGroup.mk E (∏ v ∈ d.support, v.1.unitOfPrime E ^ ((d v).val : ℤ))))) := by
  dsimp only [divisorClassHom]
  rw [Finsupp.liftAddHom_apply, Finsupp.sum]
  have hprod_mk : ClassGroup.mk E (∏ v ∈ d.support, v.1.unitOfPrime E ^ ((d v).val : ℤ)) =
      ∏ v ∈ d.support, v.1.classGroupMk ^ (d v).val := by
    rw [map_prod]
    refine Finset.prod_congr rfl fun v _ ↦ ?_
    rw [zpow_natCast, map_pow]
    congr 1
    rw [v.1.classGroupMk_eq_mk E]
    exact congrArg _ (Units.ext (v.1.coe_unitOfPrime E))
  rw [hprod_mk, map_prod, QuotientGroup.mk_prod, ofMul_prod]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [map_pow]
  rfl

private lemma count_support_prod_unitOfPrime {E : Type*} [Field E] [NumberField E] {ℓ : ℕ}
    {S : Set (HeightOneSpectrum (𝓞 E))}
    (d : {v : HeightOneSpectrum (𝓞 E) // v ∉ S} →₀ ZMod ℓ)
    (v₀ : {v : HeightOneSpectrum (𝓞 E) // v ∉ S}) :
    FractionalIdeal.count E v₀.1
      ((∏ v ∈ d.support, v.1.unitOfPrime E ^ ((d v).val : ℤ) :
        (FractionalIdeal (𝓞 E)⁰ E)ˣ) : FractionalIdeal (𝓞 E)⁰ E) = (d v₀).val := by
  classical
  rw [count_finsetProd_unitOfPrime Subtype.val (fun v ↦ ((d v).val : ℤ)) d.support v₀.1]
  have hsum : (∑ v ∈ d.support, if v.1 = v₀.1 then ((d v).val : ℤ) else 0) =
      ∑ v ∈ d.support, if v = v₀ then ((d v).val : ℤ) else 0 :=
    Finset.sum_congr rfl fun v _ ↦ by simp only [Subtype.ext_iff]
  rw [hsum, Finset.sum_ite_eq']
  by_cases hmem : v₀ ∈ d.support
  · simp only [hmem, ↓reduceIte]
  · simp only [hmem, ↓reduceIte]
    have hd0 : d v₀ = 0 := Finsupp.notMem_support_iff.mp hmem
    rw [hd0, ZMod.val_zero, Nat.cast_zero]

private lemma classGroup_mk_surjective (E : Type*) [Field E] [NumberField E] :
    Function.Surjective (ClassGroup.mk (R := 𝓞 E) E) :=
  ClassGroup.induction E fun I ↦ ⟨I, rfl⟩

private lemma exists_toPrincipalIdeal_of_mk_eq_one {E : Type*} [Field E] [NumberField E]
    {I : (FractionalIdeal (𝓞 E)⁰ E)ˣ} (h : ClassGroup.mk (R := 𝓞 E) E I = 1) :
    ∃ a : Eˣ, toPrincipalIdeal (𝓞 E) E a = I := by
  have heq := congrArg (ClassGroup.equiv E) h
  simp only [ClassGroup.equiv_mk, FractionalIdeal.canonicalEquiv_self,
    RingEquiv.coe_mulEquiv_refl, QuotientGroup.mk'_apply, map_one, QuotientGroup.eq_one_iff,
    MonoidHom.mem_range] at heq
  exact heq

private lemma exists_unit_count_mod_eq_of_divMod_zero {E : Type*} [Field E] [NumberField E]
    {ℓ : ℕ} [Fact ℓ.Prime] {S : Set (HeightOneSpectrum (𝓞 E))}
    {d : {v : HeightOneSpectrum (𝓞 E) // v ∉ S} →₀ ZMod ℓ}
    (hy : divisorClassHom E ℓ S d = 0) :
    ∃ a : Eˣ, ∀ v : {v : HeightOneSpectrum (𝓞 E) // v ∉ S},
      ((FractionalIdeal.count E v.1 (FractionalIdeal.spanSingleton (𝓞 E)⁰ (a : E)) : ℤ) :
        ZMod ℓ) = d v := by
  let Junit : (FractionalIdeal (𝓞 E)⁰ E)ˣ :=
    ∏ v ∈ d.support, v.1.unitOfPrime E ^ ((d v).val : ℤ)
  rw [divisorClassHom_apply_eq, ofMul_eq_zero, QuotientGroup.eq_one_iff,
    MonoidHom.mem_range] at hy
  obtain ⟨cBar, hcBar⟩ := hy
  obtain ⟨cLift, rfl⟩ := QuotientGroup.mk_surjective cBar
  change QuotientGroup.mk (cLift ^ ℓ) = QuotientGroup.mk (ClassGroup.mk E Junit) at hcBar
  rw [QuotientGroup.eq] at hcBar
  obtain ⟨I_lift, hI_lift⟩ := classGroup_mk_surjective E cLift
  have hmem_S : ClassGroup.mk E ((I_lift ^ ℓ)⁻¹ * Junit) ∈
      KummerRamification.sPrimeClassSubgroup (𝓞 E) S := by
    rwa [map_mul, map_inv, map_pow, hI_lift]
  let H_S : Subgroup (FractionalIdeal (𝓞 E)⁰ E)ˣ :=
    Subgroup.closure ((fun v : HeightOneSpectrum (𝓞 E) ↦ v.unitOfPrime E) '' S)
  have hmap_HS : Subgroup.map (ClassGroup.mk E) H_S =
      KummerRamification.sPrimeClassSubgroup (𝓞 E) S := by
    change Subgroup.map (ClassGroup.mk E)
        (Subgroup.closure ((fun v : HeightOneSpectrum (𝓞 E) ↦ v.unitOfPrime E) '' S)) =
      Subgroup.closure (HeightOneSpectrum.classGroupMk '' S)
    rw [MonoidHom.map_closure, Set.image_image]
    refine congrArg (fun f ↦ Subgroup.closure (f '' S)) (funext fun v ↦ ?_)
    rw [v.classGroupMk_eq_mk E]
    exact congrArg _ (Units.ext (v.coe_unitOfPrime E))
  rw [← hmap_HS, Subgroup.mem_map] at hmem_S
  have hH_S_count : ∀ (u : (FractionalIdeal (𝓞 E)⁰ E)ˣ), u ∈ H_S →
      ∀ v : HeightOneSpectrum (𝓞 E), v ∉ S →
        FractionalIdeal.count E v (u : FractionalIdeal (𝓞 E)⁰ E) = 0 := by
    intro u hu v hvS
    induction hu using Subgroup.closure_induction with
    | mem _ hmem =>
      rcases hmem with ⟨q, hqS, rfl⟩
      have hne : v ≠ q := fun heq ↦ hvS (heq ▸ hqS)
      rw [q.coe_unitOfPrime E, FractionalIdeal.count_coeIdeal E v q.ne_bot,
        Associates.count_eq_zero_of_ne v.associates_irreducible q.associates_irreducible]
      · rfl
      · intro hassoc
        have hle₁ : q.asIdeal ≤ v.asIdeal :=
          Ideal.dvd_iff_le.mp (Associates.mk_le_mk_iff_dvd.mp (le_of_eq hassoc))
        have hle₂ : v.asIdeal ≤ q.asIdeal :=
          Ideal.dvd_iff_le.mp (Associates.mk_le_mk_iff_dvd.mp (le_of_eq hassoc.symm))
        exact hne (HeightOneSpectrum.ext (le_antisymm hle₂ hle₁))
    | one => rw [Units.val_one, FractionalIdeal.count_one]
    | mul u₁ u₂ _ _ hu₁ hu₂ =>
      rw [Units.val_mul, FractionalIdeal.count_mul E v (Units.ne_zero _) (Units.ne_zero _),
        hu₁, hu₂, add_zero]
    | inv u _ hu =>
      rw [Units.val_inv_eq_inv_val, FractionalIdeal.count_inv, hu, neg_zero]
  obtain ⟨K_S, hK_S_mem, hK_S_mk⟩ := hmem_S
  have hK_S_count : ∀ v : HeightOneSpectrum (𝓞 E), v ∉ S →
      FractionalIdeal.count E v (K_S : FractionalIdeal (𝓞 E)⁰ E) = 0 :=
    hH_S_count K_S hK_S_mem
  have hprin : ClassGroup.mk E (((I_lift ^ ℓ)⁻¹ * Junit) * K_S⁻¹) = 1 := by
    rw [map_mul, map_inv, hK_S_mk, mul_inv_cancel]
  obtain ⟨a, ha_prin⟩ := exists_toPrincipalIdeal_of_mk_eq_one hprin
  refine ⟨a, fun v ↦ ?_⟩
  have hcnt_a : FractionalIdeal.count E v.1
      (FractionalIdeal.spanSingleton (𝓞 E)⁰ (a : E)) =
      ((d v).val : ℤ) -
        ℓ * FractionalIdeal.count E v.1 (I_lift : FractionalIdeal (𝓞 E)⁰ E) := by
    have hcoe := congrArg (fun u : (FractionalIdeal (𝓞 E)⁰ E)ˣ ↦
      FractionalIdeal.count E v.1 (u : FractionalIdeal (𝓞 E)⁰ E)) ha_prin
    rw [coe_toPrincipalIdeal, Units.val_mul,
      FractionalIdeal.count_mul E v.1 (Units.ne_zero _) (Units.ne_zero _),
      Units.val_mul, FractionalIdeal.count_mul E v.1 (Units.ne_zero _) (Units.ne_zero _),
      Units.val_inv_eq_inv_val, Units.val_inv_eq_inv_val,
      FractionalIdeal.count_inv, FractionalIdeal.count_inv,
      Units.val_pow_eq_pow_val, FractionalIdeal.count_pow,
      count_support_prod_unitOfPrime d v, hK_S_count v.1 v.2, neg_zero, add_zero] at hcoe
    omega
  rw [hcnt_a, Int.cast_sub, Int.cast_natCast, ZMod.natCast_zmod_val, Int.cast_mul,
    Int.cast_natCast, CharP.cast_eq_zero, zero_mul, sub_zero]

private lemma divisorClassHom_eq_zero_of_count_eq {E : Type*} [Field E] [NumberField E]
    {ℓ : ℕ} [Fact ℓ.Prime] {S : Set (HeightOneSpectrum (𝓞 E))} (a : Eˣ)
    (d : {v : HeightOneSpectrum (𝓞 E) // v ∉ S} →₀ ZMod ℓ)
    (hd : ∀ v : {v : HeightOneSpectrum (𝓞 E) // v ∉ S},
      d v = ((FractionalIdeal.count E v.1
        (FractionalIdeal.spanSingleton (𝓞 E)⁰ (a : E)) : ℤ) : ZMod ℓ)) :
    divisorClassHom E ℓ S d = 0 := by
  classical
  let Junit : (FractionalIdeal (𝓞 E)⁰ E)ˣ :=
    ∏ v ∈ d.support, v.1.unitOfPrime E ^ ((d v).val : ℤ)
  rw [divisorClassHom_apply_eq, ofMul_eq_zero, QuotientGroup.eq_one_iff,
    MonoidHom.mem_range]
  let Ia := toPrincipalIdeal (𝓞 E) E a
  have hdvd_diff : ∀ v : HeightOneSpectrum (𝓞 E), v ∉ S →
      (ℓ : ℤ) ∣ FractionalIdeal.count E v ((Junit * Ia⁻¹ : (FractionalIdeal (𝓞 E)⁰ E)ˣ) :
        FractionalIdeal (𝓞 E)⁰ E) := by
    intro v hvS
    rw [Units.val_mul, FractionalIdeal.count_mul E v (Units.ne_zero _) (Units.ne_zero _),
      Units.val_inv_eq_inv_val, FractionalIdeal.count_inv, coe_toPrincipalIdeal,
      count_support_prod_unitOfPrime d ⟨v, hvS⟩, ← sub_eq_add_neg,
      ← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, Int.cast_natCast,
      ZMod.natCast_zmod_val, ← hd ⟨v, hvS⟩]
    exact sub_self (d ⟨v, hvS⟩)
  let suppDiff := {v : HeightOneSpectrum (𝓞 E) |
    FractionalIdeal.count E v ((Junit * Ia⁻¹ : (FractionalIdeal (𝓞 E)⁰ E)ˣ) :
      FractionalIdeal (𝓞 E)⁰ E) ≠ 0}
  have hfinDiff : suppDiff.Finite :=
    Filter.eventually_cofinite.mp (FractionalIdeal.finite_factors _)
  let fExp : HeightOneSpectrum (𝓞 E) → ℤ := fun q ↦
    FractionalIdeal.count E q ((Junit * Ia⁻¹ : (FractionalIdeal (𝓞 E)⁰ E)ˣ) :
      FractionalIdeal (𝓞 E)⁰ E) / (ℓ : ℤ)
  let Kroot : (FractionalIdeal (𝓞 E)⁰ E)ˣ :=
    ∏ v ∈ hfinDiff.toFinset.filter (fun v ↦ v ∉ S), v.unitOfPrime E ^ fExp v
  refine ⟨KummerRamification.sClassGroupMk (𝓞 E) S (ClassGroup.mk E Kroot), ?_⟩
  change (KummerRamification.sClassGroupMk (𝓞 E) S (ClassGroup.mk E Kroot)) ^ ℓ =
    KummerRamification.sClassGroupMk (𝓞 E) S (ClassGroup.mk E Junit)
  rw [← map_pow, ← map_pow]
  have hIa1 : ClassGroup.mk E Junit = ClassGroup.mk E (Junit * Ia⁻¹) := by
    rw [map_mul, map_inv, ClassGroup.mk_toPrincipalIdeal, inv_one, mul_one]
  rw [hIa1]
  apply QuotientGroup.eq.mpr
  rw [← map_inv, ← map_mul]
  refine ClassGroup.mk_mem_closure_of_count_eq_zero fun v hvS ↦ ?_
  rw [Units.val_mul, FractionalIdeal.count_mul E v (Units.ne_zero _) (Units.ne_zero _),
    Units.val_inv_eq_inv_val, FractionalIdeal.count_inv,
    Units.val_pow_eq_pow_val, FractionalIdeal.count_pow]
  have hcntK : FractionalIdeal.count E v (Kroot : FractionalIdeal (𝓞 E)⁰ E) = fExp v := by
    dsimp only [Kroot]
    rw [count_finsetProd_unitOfPrime (fun q ↦ q) fExp _ v, Finset.sum_ite_eq']
    by_cases hmem : v ∈ hfinDiff.toFinset.filter (fun q ↦ q ∉ S)
    · simp only [hmem, ↓reduceIte]
    · simp only [hmem, ↓reduceIte]
      have hv_zero : FractionalIdeal.count E v
          ((Junit * Ia⁻¹ : (FractionalIdeal (𝓞 E)⁰ E)ˣ) :
            FractionalIdeal (𝓞 E)⁰ E) = 0 := by
        by_contra hne0
        exact hmem (Finset.mem_filter.mpr ⟨hfinDiff.mem_toFinset.mpr hne0, hvS⟩)
      dsimp only [fExp]
      rw [hv_zero, Int.zero_ediv]
  rw [hcntK, Int.mul_ediv_cancel' (hdvd_diff v hvS), neg_add_cancel]

private lemma ker_divMod_le_range_explicitResConj1 (E : Type*) [Field E]
    [NumberField E] (ℓ : ℕ) [hℓ : Fact ℓ.Prime]
    {S : Set (HeightOneSpectrum (𝓞 E))} (hSℓ : primesAboveSet E ℓ ⊆ S) :
    ((divisorClassHom E ℓ S).comp (kummerDivisorHom E ℓ S)).ker ≤
      (ContCohomology.explicitResConj1 (AbsoluteGaloisGroup E) (KummerCoeff E ℓ)
        (maximalUnramifiedSep E S).fixingSubgroup).range := by
  intro y hy
  rw [AddMonoidHom.mem_ker, AddMonoidHom.comp_apply] at hy
  obtain ⟨a, ha⟩ := exists_unit_count_mod_eq_of_divMod_zero hy
  let xG := Multiplicative.toAdd (kummerMap E ℓ
    (IsUnit.mk0 (ℓ : E) (Nat.cast_ne_zero.mpr hℓ.out.ne_zero)) a)
  have hy_eq_res : y = ContCohomology.explicitResConj1 (AbsoluteGaloisGroup E) (KummerCoeff E ℓ)
      (maximalUnramifiedSep E S).fixingSubgroup xG :=
    kummerDivisorHom_injective E ℓ hSℓ (Finsupp.ext fun v ↦
      (ha v).symm.trans (kummerDivisorHom_resConj1 a v).symm)
  exact ⟨xG, hy_eq_res.symm⟩

private lemma range_explicitResConj1_le_ker_divMod (E : Type*) [Field E]
    [NumberField E] (ℓ : ℕ) [hℓ : Fact ℓ.Prime] (S : Set (HeightOneSpectrum (𝓞 E))) :
    (ContCohomology.explicitResConj1 (AbsoluteGaloisGroup E) (KummerCoeff E ℓ)
      (maximalUnramifiedSep E S).fixingSubgroup).range ≤
      ((divisorClassHom E ℓ S).comp (kummerDivisorHom E ℓ S)).ker := by
  intro y hy
  rw [AddMonoidHom.mem_ker]
  rcases hy with ⟨xG, rfl⟩
  have hℓ_unit : IsUnit (ℓ : E) := IsUnit.mk0 (ℓ : E) (Nat.cast_ne_zero.mpr hℓ.out.ne_zero)
  obtain ⟨a, ha⟩ := @kummerMap_surjective E _ ℓ hℓ_unit (Multiplicative.ofAdd.toFun xG)
  have hxG : Multiplicative.toAdd (kummerMap E ℓ
      (IsUnit.mk0 (ℓ : E) (Nat.cast_ne_zero.mpr hℓ.out.ne_zero)) a) = xG :=
    congrArg Multiplicative.toAdd.toFun ha
  have hzero : ((divisorClassHom E ℓ S).comp (kummerDivisorHom E ℓ S))
      (ContCohomology.explicitResConj1 (AbsoluteGaloisGroup E) (KummerCoeff E ℓ)
        (maximalUnramifiedSep E S).fixingSubgroup
        (Multiplicative.toAdd (kummerMap E ℓ
          (IsUnit.mk0 (ℓ : E) (Nat.cast_ne_zero.mpr hℓ.out.ne_zero)) a))) = 0 := by
    rw [AddMonoidHom.comp_apply]
    exact divisorClassHom_eq_zero_of_count_eq a _
      (kummerDivisorHom_resConj1 a)
  exact (congrArg (fun z ↦ ((divisorClassHom E ℓ S).comp (kummerDivisorHom E ℓ S))
    (ContCohomology.explicitResConj1 (AbsoluteGaloisGroup E) (KummerCoeff E ℓ)
      (maximalUnramifiedSep E S).fixingSubgroup z)) hxG.symm).trans hzero

private lemma ker_divisorClassHom_comp_kummerDivisorHom (E : Type*) [Field E]
    [NumberField E] (ℓ : ℕ) [Fact ℓ.Prime]
    {S : Set (HeightOneSpectrum (𝓞 E))} (hSℓ : primesAboveSet E ℓ ⊆ S) :
    ((divisorClassHom E ℓ S).comp (kummerDivisorHom E ℓ S)).ker =
      (ContCohomology.explicitResConj1 (AbsoluteGaloisGroup E) (KummerCoeff E ℓ)
        (maximalUnramifiedSep E S).fixingSubgroup).range :=
  le_antisymm (ker_divMod_le_range_explicitResConj1 E ℓ hSℓ)
    (range_explicitResConj1_le_ker_divMod E ℓ S)

private lemma exists_ideal_pow_of_sClassGroupModPow {E : Type*} [Field E] [NumberField E]
    {ℓ : ℕ} [hℓ : Fact ℓ.Prime] {S : Set (HeightOneSpectrum (𝓞 E))}
    (zTarget : Additive (KummerRamification.sClassGroup (𝓞 E) S ⧸
      (powMonoidHom ℓ : KummerRamification.sClassGroup (𝓞 E) S →*
        KummerRamification.sClassGroup (𝓞 E) S).range)) :
    ∃ (t : ℕ) (a : Eˣ) (J_rep : (FractionalIdeal (𝓞 E)⁰ E)ˣ),
      toPrincipalIdeal (𝓞 E) E a = J_rep ^ (ℓ ^ t) ∧
      ∀ dVec : {v : HeightOneSpectrum (𝓞 E) // v ∉ S} →₀ ZMod ℓ,
        (∀ v : {v : HeightOneSpectrum (𝓞 E) // v ∉ S},
          dVec v = ((FractionalIdeal.count E v.1
            (J_rep : FractionalIdeal (𝓞 E)⁰ E) : ℤ) : ZMod ℓ)) →
        divisorClassHom E ℓ S dVec = zTarget := by
  classical
  let zMul := Additive.toMul zTarget
  obtain ⟨sCls, hsCls⟩ := QuotientGroup.mk_surjective zMul
  obtain ⟨cCls, hcCls⟩ := QuotientGroup.mk_surjective sCls
  obtain ⟨I_rep, hI_rep⟩ := classGroup_mk_surjective E cCls
  let hOrd : ℕ := Fintype.card (ClassGroup (𝓞 E))
  have hhOrd_pos : 0 < hOrd := Fintype.card_pos
  let t : ℕ := hOrd.factorization ℓ
  let d : ℕ := hOrd / ℓ ^ t
  have hfac : ℓ ^ t * d = hOrd := Nat.ordProj_mul_ordCompl_eq_self hOrd ℓ
  have hcop : Nat.Coprime d ℓ := (Nat.coprime_ordCompl hℓ.out hhOrd_pos.ne').symm
  let uMod : ZMod ℓ := ((d : ZMod ℓ))⁻¹
  let u₀ : ℕ := uMod.val
  have hdu_mod : ((d * u₀ : ℕ) : ZMod ℓ) = 1 := by
    rw [Nat.cast_mul, ZMod.natCast_zmod_val]
    have hd_ne0 : (d : ZMod ℓ) ≠ 0 := by
      intro hd0
      have hdvd_d : ℓ ∣ d := (ZMod.natCast_eq_zero_iff d ℓ).mp hd0
      exact hℓ.out.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hdvd_d (dvd_refl ℓ))
    exact mul_inv_cancel₀ hd_ne0
  let J_rep : (FractionalIdeal (𝓞 E)⁰ E)ˣ := I_rep ^ (d * u₀)
  have hmul_ord : d * u₀ * ℓ ^ t = hOrd * u₀ := by
    rw [← hfac]
    ring
  have hJ_pow_one : ClassGroup.mk E (J_rep ^ (ℓ ^ t)) = 1 := by
    dsimp only [J_rep]
    rw [← pow_mul, hmul_ord, pow_mul, map_pow, map_pow, pow_card_eq_one, one_pow]
  obtain ⟨a, ha_J⟩ := exists_toPrincipalIdeal_of_mk_eq_one hJ_pow_one
  refine ⟨t, a, J_rep, ha_J, fun dVec hd_eq ↦ ?_⟩
  let Junit : (FractionalIdeal (𝓞 E)⁰ E)ˣ :=
    ∏ v ∈ dVec.support, v.1.unitOfPrime E ^ ((dVec v).val : ℤ)
  have hzTarget : zTarget = Additive.ofMul (QuotientGroup.mk
      (KummerRamification.sClassGroupMk (𝓞 E) S (ClassGroup.mk E I_rep))) := by
    rw [hI_rep]
    change zTarget = Additive.ofMul (QuotientGroup.mk (QuotientGroup.mk cCls))
    rw [hcCls, hsCls, ofMul_toMul]
  rw [divisorClassHom_apply_eq, hzTarget, Additive.ofMul.injective.eq_iff,
    QuotientGroup.eq, MonoidHom.mem_range]
  have hdvd_JI : ∀ v : HeightOneSpectrum (𝓞 E), v ∉ S →
      (ℓ : ℤ) ∣ FractionalIdeal.count E v ((Junit⁻¹ * I_rep : (FractionalIdeal (𝓞 E)⁰ E)ˣ) :
        FractionalIdeal (𝓞 E)⁰ E) := by
    intro v hvS
    rw [Units.val_mul, FractionalIdeal.count_mul E v (Units.ne_zero _) (Units.ne_zero _),
      Units.val_inv_eq_inv_val, FractionalIdeal.count_inv,
      count_support_prod_unitOfPrime dVec ⟨v, hvS⟩,
      ← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_add, Int.cast_neg, Int.cast_natCast,
      ZMod.natCast_zmod_val, hd_eq ⟨v, hvS⟩]
    dsimp only [J_rep]
    rw [Units.val_pow_eq_pow_val, FractionalIdeal.count_pow, Int.cast_mul, Int.cast_natCast,
      hdu_mod, one_mul, neg_add_cancel]
  let suppJI := {v : HeightOneSpectrum (𝓞 E) |
    FractionalIdeal.count E v ((Junit⁻¹ * I_rep : (FractionalIdeal (𝓞 E)⁰ E)ˣ) :
      FractionalIdeal (𝓞 E)⁰ E) ≠ 0}
  have hfinJI : suppJI.Finite := Filter.eventually_cofinite.mp (FractionalIdeal.finite_factors _)
  let fExp : HeightOneSpectrum (𝓞 E) → ℤ := fun q ↦
    FractionalIdeal.count E q ((Junit⁻¹ * I_rep : (FractionalIdeal (𝓞 E)⁰ E)ˣ) :
      FractionalIdeal (𝓞 E)⁰ E) / (ℓ : ℤ)
  let K_ji : (FractionalIdeal (𝓞 E)⁰ E)ˣ :=
    ∏ v ∈ hfinJI.toFinset.filter (fun v ↦ v ∉ S), v.unitOfPrime E ^ fExp v
  refine ⟨KummerRamification.sClassGroupMk (𝓞 E) S (ClassGroup.mk E K_ji), ?_⟩
  change (KummerRamification.sClassGroupMk (𝓞 E) S (ClassGroup.mk E K_ji)) ^ ℓ =
    (KummerRamification.sClassGroupMk (𝓞 E) S (ClassGroup.mk E Junit))⁻¹ *
      KummerRamification.sClassGroupMk (𝓞 E) S (ClassGroup.mk E I_rep)
  rw [← map_pow, ← map_pow, ← map_inv, ← map_mul, ← map_inv, ← map_mul]
  apply QuotientGroup.eq.mpr
  rw [← map_inv, ← map_mul]
  refine ClassGroup.mk_mem_closure_of_count_eq_zero fun v hvS ↦ ?_
  rw [Units.val_mul, FractionalIdeal.count_mul E v (Units.ne_zero _) (Units.ne_zero _),
    Units.val_inv_eq_inv_val, FractionalIdeal.count_inv,
    Units.val_pow_eq_pow_val, FractionalIdeal.count_pow]
  have hcntK : FractionalIdeal.count E v (K_ji : FractionalIdeal (𝓞 E)⁰ E) = fExp v := by
    dsimp only [K_ji]
    rw [count_finsetProd_unitOfPrime (fun q ↦ q) fExp _ v, Finset.sum_ite_eq']
    by_cases hmem : v ∈ hfinJI.toFinset.filter (fun q ↦ q ∉ S)
    · simp only [hmem, ↓reduceIte]
    · simp only [hmem, ↓reduceIte]
      have hv_zero : FractionalIdeal.count E v
          ((Junit⁻¹ * I_rep : (FractionalIdeal (𝓞 E)⁰ E)ˣ) :
            FractionalIdeal (𝓞 E)⁰ E) = 0 := by
        by_contra hne0
        exact hmem (Finset.mem_filter.mpr ⟨hfinJI.mem_toFinset.mpr hne0, hvS⟩)
      dsimp only [fExp]
      rw [hv_zero, Int.zero_ediv]
  rw [hcntK, Int.mul_ediv_cancel' (hdvd_JI v hvS), neg_add_cancel]

private lemma surjective_divisorClassHom_comp_kummerDivisorHom (E : Type*) [Field E]
    [NumberField E] (ℓ : ℕ) [hℓ : Fact ℓ.Prime]
    {S : Set (HeightOneSpectrum (𝓞 E))} (hSℓ : primesAboveSet E ℓ ⊆ S) :
    Function.Surjective ((divisorClassHom E ℓ S).comp (kummerDivisorHom E ℓ S)) := by
  intro zTarget
  let hex := exists_ideal_pow_of_sClassGroupModPow zTarget
  let t : ℕ := hex.choose
  let a : Eˣ := hex.choose_spec.choose
  let J_rep : (FractionalIdeal (𝓞 E)⁰ E)ˣ := hex.choose_spec.choose_spec.choose
  have ha_J : toPrincipalIdeal (𝓞 E) E a = J_rep ^ (ℓ ^ t) :=
    hex.choose_spec.choose_spec.choose_spec.1
  have hz_finish := hex.choose_spec.choose_spec.choose_spec.2
  have hlt_ne : ℓ ^ t ≠ 0 := pow_ne_zero t hℓ.out.ne_zero
  have hlt1_ne : ℓ ^ (t + 1) ≠ 0 := pow_ne_zero (t + 1) hℓ.out.ne_zero
  have : NeZero (ℓ ^ (t + 1)) := ⟨hlt1_ne⟩
  have hlt_unit : IsUnit ((ℓ ^ t : ℕ) : E) :=
    IsUnit.mk0 ((ℓ ^ t : ℕ) : E) (Nat.cast_ne_zero.mpr hlt_ne)
  let hex_η := exists_pow_eq_units_map hlt_unit a
  let ηsep : (SeparableClosure E)ˣ := hex_η.choose
  have hηsep : ηsep ^ (ℓ ^ t) = Units.map (algebraMap E (SeparableClosure E)).toMonoidHom a :=
    hex_η.choose_spec
  let hex_ζ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot (SeparableClosure E) (ℓ ^ (t + 1))
  let ζt1 : SeparableClosure E := hex_ζ.choose
  have hζt1 : IsPrimitiveRoot ζt1 (ℓ ^ (t + 1)) := hex_ζ.choose_spec
  let ME := maximalUnramifiedSep E S
  have hS_lt : ∀ v : HeightOneSpectrum (𝓞 E), v ∉ S → ((ℓ ^ t : ℕ) : 𝓞 E) ∉ v.asIdeal := by
    intro v hvS hmem
    rw [Nat.cast_pow] at hmem
    exact hvS (hSℓ (mem_primesAboveSet_iff.mpr (v.isPrime.mem_of_pow_mem t hmem)))
  have hS_lt1 : ∀ v : HeightOneSpectrum (𝓞 E), v ∉ S →
      ((ℓ ^ (t + 1) : ℕ) : 𝓞 E) ∉ v.asIdeal := by
    intro v hvS hmem
    rw [Nat.cast_pow] at hmem
    exact hvS (hSℓ (mem_primesAboveSet_iff.mpr (v.isPrime.mem_of_pow_mem (t + 1) hmem)))
  let botE : IntermediateField E (SeparableClosure E) := ⊥
  have hbot := bot_mem_unramifiedSepSet E S
  have : FiniteDimensional E ↥botE := (mem_unramifiedSepSet_iff.mp hbot).1
  have : NumberField ↥botE := NumberField.of_module_finite E ↥botE
  let uBot : (↥botE)ˣ :=
    Units.map (IntermediateField.botEquiv E (SeparableClosure E)).symm.toRingEquiv.toMonoidHom a
  have hbot_comm : botE.val (uBot : ↥botE) = algebraMap E (SeparableClosure E) (a : E) := by
    have hc₁ : (uBot : ↥botE) = algebraMap E ↥botE (a : E) :=
      (IntermediateField.botEquiv E (SeparableClosure E)).symm.commutes (a : E)
    rw [hc₁]
    exact botE.val.commutes (a : E)
  have hη_pow_val : (ηsep : SeparableClosure E) ^ (ℓ ^ t) = botE.val (uBot : ↥botE) :=
    (congrArg Units.val hηsep).trans hbot_comm.symm
  have hdvd_a : ∀ (v : HeightOneSpectrum (𝓞 E)), v ∉ S →
      ∀ (w : HeightOneSpectrum (𝓞 ↥botE)), w.asIdeal.LiesOver v.asIdeal →
        ((ℓ ^ t : ℕ) : ℤ) ∣ FractionalIdeal.count ↥botE w
          (FractionalIdeal.spanSingleton (𝓞 ↥botE)⁰ (uBot : ↥botE)) := by
    intro v hvS w hw
    have hunder : w.under (𝓞 E) = v := HeightOneSpectrum.ext hw.over.symm
    have hcnt := count_span_eq_of_unramified
      ((mem_unramifiedSepSet_iff.mp hbot).2.2 v hvS) w hw a
    rw [hunder] at hcnt
    have hval_eq : (uBot : ↥botE) = algebraMap E ↥botE (a : E) :=
      (IntermediateField.botEquiv E (SeparableClosure E)).symm.commutes (a : E)
    rw [hval_eq, hcnt]
    have ha_cnt := congrArg (fun u : (FractionalIdeal (𝓞 E)⁰ E)ˣ ↦
      FractionalIdeal.count E v (u : FractionalIdeal (𝓞 E)⁰ E)) ha_J
    rw [coe_toPrincipalIdeal, Units.val_pow_eq_pow_val, FractionalIdeal.count_pow] at ha_cnt
    exact ⟨FractionalIdeal.count E v (J_rep : FractionalIdeal (𝓞 E)⁰ E), ha_cnt⟩
  have hη_mem : (ηsep : SeparableClosure E) ∈ ME :=
    radical_mem_maximalSep hS_lt hbot hη_pow_val hdvd_a
  have hζ_mem : ζt1 ∈ ME :=
    rootOfUnity_mem_maximalSep hS_lt1 hζt1.pow_eq_one
  let ηME : (↥ME)ˣ :=
    { val := ⟨(ηsep : SeparableClosure E), hη_mem⟩
      inv := ⟨(ηsep : SeparableClosure E)⁻¹, inv_mem hη_mem⟩
      val_inv := Subtype.ext (mul_inv_cancel₀ ηsep.ne_zero)
      inv_val := Subtype.ext (inv_mul_cancel₀ ηsep.ne_zero) }
  have hζ_ne0 : ζt1 ≠ 0 := hζt1.ne_zero hlt1_ne
  let ζME : (↥ME)ˣ :=
    { val := ⟨ζt1, hζ_mem⟩
      inv := ⟨ζt1⁻¹, inv_mem hζ_mem⟩
      val_inv := Subtype.ext (mul_inv_cancel₀ hζ_ne0)
      inv_val := Subtype.ext (inv_mul_cancel₀ hζ_ne0) }
  have hinv_η : ∀ g : AbsoluteGaloisGroup E,
      powerClassMap ℓ
        (Units.map (AlgEquiv.restrictNormalHom ME g).toRingEquiv.toMonoidHom)
        (powerClassHom (↥ME)ˣ ℓ ηME) =
      powerClassHom (↥ME)ˣ ℓ ηME := by
    intro g
    rw [← MonoidHom.comp_apply, powerClassMap_comp_powerClassHom, MonoidHom.comp_apply,
      powerClassHom_apply, powerClassHom_apply, QuotientGroup.eq, mem_powerSubgroup_iff]
    let ratio : (SeparableClosure E)ˣ := (g • ηsep)⁻¹ * ηsep
    have hratio_pow : (ratio : SeparableClosure E) ^ (ℓ ^ t) = 1 := by
      dsimp only [ratio]
      rw [Units.val_mul, Units.val_inv_eq_inv_val, mul_pow, inv_pow]
      have hg_pow : ((g • ηsep : (SeparableClosure E)ˣ) : SeparableClosure E) ^ (ℓ ^ t) =
          (ηsep : SeparableClosure E) ^ (ℓ ^ t) := by
        change (g (ηsep : SeparableClosure E)) ^ (ℓ ^ t) = _
        rw [← map_pow, ← Units.val_pow_eq_pow_val, congrArg Units.val hηsep]
        exact g.commutes (a : E)
      rw [hg_pow, inv_mul_cancel₀ (pow_ne_zero _ ηsep.ne_zero)]
    have hζt : IsPrimitiveRoot (ζt1 ^ ℓ) (ℓ ^ t) :=
      hζt1.pow (pow_pos hℓ.out.pos (t + 1)) (pow_succ' ℓ t)
    let hex_k := (hζt.isUnit_unit hlt_ne).eq_pow_of_mem_rootsOfUnity
      (rootsOfUnity.mkOfPowEq (ratio : SeparableClosure E) hratio_pow).2
    let k : ℕ := hex_k.choose
    have hk := hex_k.choose_spec.2
    refine ⟨ζME ^ k, ?_⟩
    apply Units.ext
    apply Subtype.ext
    have hk_val : (ζt1 ^ ℓ) ^ k = (ratio : SeparableClosure E) := by
      simpa using congrArg Units.val hk
    rw [Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val, SubmonoidClass.coe_pow,
      SubmonoidClass.coe_pow, Units.val_mul, Units.val_inv_eq_inv_val, MulMemClass.coe_mul]
    have hg_comm : ((((Units.map (AlgEquiv.restrictNormalHom ME g).toRingEquiv.toMonoidHom
        ηME : (↥ME)ˣ) : ↥ME)⁻¹ : ↥ME) : SeparableClosure E) =
        (g (ηsep : SeparableClosure E))⁻¹ := by
      have hc : (((Units.map (AlgEquiv.restrictNormalHom ME g).toRingEquiv.toMonoidHom
          ηME : (↥ME)ˣ) : ↥ME) : SeparableClosure E) = g (ηsep : SeparableClosure E) :=
        g.restrictNormal_commutes ME ⟨(ηsep : SeparableClosure E), hη_mem⟩
      exact (map_inv₀ ME.val _).trans (congrArg Inv.inv hc)
    change (ζt1 ^ k) ^ ℓ = _
    rw [hg_comm, ← pow_mul, mul_comm k ℓ, pow_mul, hk_val]
    dsimp only [ratio]
    rw [Units.val_mul, Units.val_inv_eq_inv_val]
    rfl
  have hy_mem : unramifiedKummerEquiv E ℓ S
      (Additive.ofMul (powerClassHom (↥ME)ˣ ℓ ηME)) ∈
      ContCohomology.H1ConjInvariants (AbsoluteGaloisGroup E) (KummerCoeff E ℓ)
        ME.fixingSubgroup :=
    (kummerConjInv_iff_powerInv _).mpr hinv_η
  let y : ContCohomology.H1ConjInvariants (AbsoluteGaloisGroup E) (KummerCoeff E ℓ)
      ME.fixingSubgroup :=
    ⟨unramifiedKummerEquiv E ℓ S (Additive.ofMul (powerClassHom (↥ME)ˣ ℓ ηME)), hy_mem⟩
  refine ⟨y, ?_⟩
  rw [AddMonoidHom.comp_apply]
  refine hz_finish (kummerDivisorHom E ℓ S y) fun v ↦ ?_
  let L := IntermediateField.normalClosure E (IntermediateField.adjoin E
    {((ηME : ↥ME) : SeparableClosure E)}) (SeparableClosure E)
  have hL := normalClosure_mem_sepSet (S := S) ηME
  have : FiniteDimensional E L := (mem_unramifiedSepSet_iff.mp hL).1
  have : NumberField L := NumberField.of_module_finite E L
  have hz_mem : ((ηME : ↥ME) : SeparableClosure E) ∈ L :=
    IntermediateField.le_normalClosure (IntermediateField.adjoin E _)
      (IntermediateField.mem_adjoin_simple_self E _)
  have hηME_ne0 : ((ηME : ↥ME) : SeparableClosure E) ≠ 0 := ηsep.ne_zero
  let uL : Lˣ :=
    { val := ⟨((ηME : ↥ME) : SeparableClosure E), hz_mem⟩
      inv := ⟨(((ηME : ↥ME) : SeparableClosure E))⁻¹, inv_mem hz_mem⟩
      val_inv := Subtype.ext (mul_inv_cancel₀ hηME_ne0)
      inv_val := Subtype.ext (inv_mul_cancel₀ hηME_ne0) }
  let qOver : v.1.asIdeal.primesOver (𝓞 L) := Classical.arbitrary _
  let QL : Ideal (𝓞 L) := qOver.1
  have hQLp : QL.IsPrime := qOver.2.1
  have hQLo : QL.LiesOver v.1.asIdeal := qOver.2.2
  let wL : HeightOneSpectrum (𝓞 L) :=
    ⟨QL, hQLp, Ideal.ne_bot_of_liesOver_of_ne_bot v.1.ne_bot QL⟩
  rw [kummerDivisorHom_apply_mem ηME hy_mem v hL uL rfl wL hQLo]
  have hpow_uL : uL ^ (ℓ ^ t) = Units.map (algebraMap E L).toMonoidHom a := by
    apply Units.ext
    apply Subtype.ext
    rw [Units.val_pow_eq_pow_val, SubmonoidClass.coe_pow]
    exact (congrArg Units.val hηsep).trans (L.val.commutes (a : E)).symm
  have hcnt_pow := congrArg (fun u : Lˣ ↦
    FractionalIdeal.count L wL (FractionalIdeal.spanSingleton (𝓞 L)⁰ (u : L))) hpow_uL
  have hunder : wL.under (𝓞 E) = v.1 := HeightOneSpectrum.ext hQLo.over.symm
  have huL_map : (((Units.map (algebraMap E L).toMonoidHom a : Lˣ) : L)) =
      algebraMap E L (a : E) := rfl
  rw [Units.val_pow_eq_pow_val, map_pow, FractionalIdeal.count_pow, huL_map,
    count_span_eq_of_unramified
      ((mem_unramifiedSepSet_iff.mp hL).2.2 v.1 v.2) wL hQLo a, hunder] at hcnt_pow
  have ha_cnt := congrArg (fun u : (FractionalIdeal (𝓞 E)⁰ E)ˣ ↦
    FractionalIdeal.count E v.1 (u : FractionalIdeal (𝓞 E)⁰ E)) ha_J
  rw [coe_toPrincipalIdeal, Units.val_pow_eq_pow_val, FractionalIdeal.count_pow] at ha_cnt
  rw [ha_cnt] at hcnt_pow
  have hcnt_eq : FractionalIdeal.count L wL (FractionalIdeal.spanSingleton (𝓞 L)⁰ (uL : L)) =
      FractionalIdeal.count E v.1 (J_rep : FractionalIdeal (𝓞 E)⁰ E) :=
    mul_left_cancel₀ (Nat.cast_ne_zero.mpr hlt_ne) hcnt_pow
  rw [hcnt_eq]

/-- **Transgression--Brauer kernel isomorphism (Neukirch--Schmidt--Wingberg Prop. 8.3.11)**: for
every number field `E`, prime `ℓ`, and set of finite places `S ⊇ primesAboveSet E ℓ`, the kernel of
degree-`2` inflation `explicitInfl2 : H2 (G_E ⧸ N_E) (μ_ℓ^{N_E}) →+ H2 G_E μ_ℓ` is canonically
isomorphic to `Additive (sClassGroup (𝓞 E) S ⧸ (powMonoidHom ℓ).range)`. -/
@[expose]
def transgressionClassEquiv (E : Type*) [Field E] [NumberField E] (ℓ : ℕ)
    [hℓ : Fact ℓ.Prime] {S : Set (HeightOneSpectrum (𝓞 E))}
    (hSℓ : primesAboveSet E ℓ ⊆ S) :
    (ContCohomology.explicitInfl2 (AbsoluteGaloisGroup E) (KummerCoeff E ℓ)
      (maximalUnramifiedSep E S).fixingSubgroup).ker ≃+
      Additive (KummerRamification.sClassGroup (𝓞 E) S ⧸
        (powMonoidHom ℓ : KummerRamification.sClassGroup (𝓞 E) S →*
          KummerRamification.sClassGroup (𝓞 E) S).range) :=
  let NE := (maximalUnramifiedSep E S).fixingSubgroup
  let hclosed : IsClosed (NE : Set (AbsoluteGaloisGroup E)) :=
    isClosed_fixing_maximalSep E S
  let tg := ContCohomology.transgression (AbsoluteGaloisGroup E) (KummerCoeff E ℓ) NE hclosed
  let liftOne : {v : HeightOneSpectrum (𝓞 E) // v ∉ S} →
      ZMod ℓ →+ Additive (KummerRamification.sClassGroup (𝓞 E) S ⧸
        (powMonoidHom ℓ : KummerRamification.sClassGroup (𝓞 E) S →*
          KummerRamification.sClassGroup (𝓞 E) S).range) := fun v ↦
    { toFun := fun k ↦ Additive.ofMul
        (QuotientGroup.mk ((KummerRamification.sClassGroupMk (𝓞 E) S v.1.classGroupMk) ^ k.val))
      map_zero' := by
        rw [ZMod.val_zero, pow_zero, QuotientGroup.mk_one, ofMul_one]
      map_add' := fun a b ↦ by
        have : NeZero ℓ := ⟨hℓ.out.ne_zero⟩
        rw [← ofMul_mul, ← QuotientGroup.mk_mul, ← pow_add]
        congr 1
        rw [QuotientGroup.eq]
        let q := (a.val + b.val) / ℓ
        have hmod : a.val + b.val = ℓ * q + (a + b).val := by
          rw [ZMod.val_add]
          exact (Nat.div_add_mod (a.val + b.val) ℓ).symm
        let c := KummerRamification.sClassGroupMk (𝓞 E) S v.1.classGroupMk
        refine ⟨c ^ q, ?_⟩
        change (c ^ q) ^ ℓ = (c ^ (a + b).val)⁻¹ * c ^ (a.val + b.val)
        rw [hmod, pow_add, mul_comm (c ^ (ℓ * q)), ← mul_assoc, inv_mul_cancel, one_mul,
          ← pow_mul, mul_comm q ℓ] }
  let phi := (Finsupp.liftAddHom liftOne).comp (kummerDivisorHom E ℓ S)
  have hker_tg : tg.ker =
      (ContCohomology.explicitResConj1 (AbsoluteGaloisGroup E) (KummerCoeff E ℓ) NE).range :=
    (ContCohomology.fiveTerm_exact_H1N (AbsoluteGaloisGroup E) (KummerCoeff E ℓ) NE hclosed).symm
  have hker_phi : phi.ker =
      (ContCohomology.explicitResConj1 (AbsoluteGaloisGroup E) (KummerCoeff E ℓ) NE).range := by
    exact ker_divisorClassHom_comp_kummerDivisorHom E ℓ hSℓ
  have htg_range : tg.range =
      (ContCohomology.explicitInfl2 (AbsoluteGaloisGroup E) (KummerCoeff E ℓ) NE).ker :=
    ContCohomology.fiveTerm_exact_H2Q (AbsoluteGaloisGroup E) (KummerCoeff E ℓ) NE hclosed
  have hsurj_phi : Function.Surjective phi := by
    exact surjective_divisorClassHom_comp_kummerDivisorHom E ℓ hSℓ
  ((QuotientAddGroup.quotientKerEquivRange tg).trans
    (AddEquiv.addSubgroupCongr htg_range)).symm.trans
    ((QuotientAddGroup.quotientAddEquivOfEq (hker_tg.trans hker_phi.symm)).trans
      (QuotientAddGroup.quotientKerEquivOfSurjective phi hsurj_phi))

private lemma symm_quotientKer_trans_apply {A B C : Type*} [AddCommGroup A] [AddCommGroup B]
    [AddCommGroup C] (tg : A →+ B) (phi : A →+ C) {K : AddSubgroup B} (htg_range : tg.range = K)
    (hker : tg.ker = phi.ker) (hsurj : Function.Surjective phi) (y : A) (hy : tg y ∈ K) :
    (((QuotientAddGroup.quotientKerEquivRange tg).trans
      (AddEquiv.addSubgroupCongr htg_range)).symm.trans
      ((QuotientAddGroup.quotientAddEquivOfEq hker).trans
        (QuotientAddGroup.quotientKerEquivOfSurjective phi hsurj))) ⟨tg y, hy⟩ = phi y := by
  rw [AddEquiv.trans_apply, AddEquiv.trans_apply]
  have heTg :
      ((QuotientAddGroup.quotientKerEquivRange tg).trans
        (AddEquiv.addSubgroupCongr htg_range)).symm ⟨tg y, hy⟩ =
      QuotientAddGroup.mk y := by
    apply ((QuotientAddGroup.quotientKerEquivRange tg).trans
      (AddEquiv.addSubgroupCongr htg_range)).injective
    rw [AddEquiv.apply_symm_apply, AddEquiv.trans_apply]
    exact Subtype.ext rfl
  rw [heTg, QuotientAddGroup.quotientAddEquivOfEq_mk]
  exact QuotientAddGroup.kerLift_mk phi y

/-- Explicit evaluation of `transgressionClassEquiv` on transgressed conjugation-invariant Kummer
classes via `kummerDivisorHom`. -/
@[scoped simp]
theorem transgressionClassEquiv_mk (E : Type*) [Field E] [NumberField E] (ℓ : ℕ)
    [Fact ℓ.Prime] {S : Set (HeightOneSpectrum (𝓞 E))} (hSℓ : primesAboveSet E ℓ ⊆ S)
    (y : ContCohomology.H1ConjInvariants (AbsoluteGaloisGroup E) (KummerCoeff E ℓ)
      (maximalUnramifiedSep E S).fixingSubgroup)
    (hy : ContCohomology.transgression (AbsoluteGaloisGroup E) (KummerCoeff E ℓ)
      (maximalUnramifiedSep E S).fixingSubgroup (isClosed_fixing_maximalSep E S) y ∈
      (ContCohomology.explicitInfl2 (AbsoluteGaloisGroup E) (KummerCoeff E ℓ)
        (maximalUnramifiedSep E S).fixingSubgroup).ker) :
    transgressionClassEquiv E ℓ hSℓ
      ⟨ContCohomology.transgression (AbsoluteGaloisGroup E) (KummerCoeff E ℓ)
        (maximalUnramifiedSep E S).fixingSubgroup (isClosed_fixing_maximalSep E S) y, hy⟩ =
      Additive.ofMul (QuotientGroup.mk (KummerRamification.sClassGroupMk (𝓞 E) S
        (ClassGroup.mk E (∏ v ∈ (kummerDivisorHom E ℓ S y).support,
          v.1.unitOfPrime E ^ (((kummerDivisorHom E ℓ S y) v).val : ℤ))))) := by
  refine (symm_quotientKer_trans_apply _ _ _ _ _ y hy).trans ?_
  rw [AddMonoidHom.comp_apply]
  refine (DFunLike.congr_fun (congrArg Finsupp.liftAddHom
    (funext fun _ ↦ AddMonoidHom.ext fun _ ↦ rfl)) (kummerDivisorHom E ℓ S y)).trans ?_
  exact divisorClassHom_apply_eq (kummerDivisorHom E ℓ S y)

private lemma finite_of_finite_quotient_and_addSubgroup {A : Type*} [AddCommGroup A]
    (K : AddSubgroup A) [Finite K] [Finite (A ⧸ K)] : Finite A := by
  have hmem : ∀ a : A, a - Quotient.out (QuotientAddGroup.mk' K a) ∈ K := by
    intro a
    rw [← QuotientAddGroup.eq_zero_iff, ← QuotientAddGroup.mk'_apply, map_sub,
      QuotientAddGroup.mk'_apply, QuotientAddGroup.mk'_apply]
    have hout : (QuotientAddGroup.mk (Quotient.out (QuotientAddGroup.mk (s := K) a)) : A ⧸ K) =
        QuotientAddGroup.mk a :=
      Quotient.out_eq (QuotientAddGroup.mk a)
    rw [hout, sub_self]
  let toProd : A → (A ⧸ K) × K :=
    fun a ↦ (QuotientAddGroup.mk' K a, ⟨a - Quotient.out (QuotientAddGroup.mk' K a), hmem a⟩)
  refine Finite.of_injective toProd fun a₁ a₂ heq ↦ ?_
  have hq : QuotientAddGroup.mk' K a₁ = QuotientAddGroup.mk' K a₂ := congrArg Prod.fst heq
  have hk : a₁ - Quotient.out (QuotientAddGroup.mk' K a₁) =
      a₂ - Quotient.out (QuotientAddGroup.mk' K a₂) :=
    congrArg (fun p ↦ p.2.1) heq
  rw [hq] at hk
  exact sub_left_injective hk

/-- **Finiteness of $S$-ramified degree-$2$ Kummer cohomology**: for every number field `E : Type`,
prime `ℓ`, and finite `S ⊇ primesAboveSet E ℓ`,
`H2 (G_E ⧸ N_E) (FixedPoints.addSubgroup N_E (KummerCoeff E ℓ))` is finite. -/
theorem finite_h2_kummer_quotient (E : Type) [Field E] [NumberField E] (ℓ : ℕ)
    [hℓ : Fact ℓ.Prime] {S : Set (HeightOneSpectrum (𝓞 E))} (hS_fin : S.Finite)
    (hSℓ : primesAboveSet E ℓ ⊆ S) :
    Finite (ContCohomology.H2
      (AbsoluteGaloisGroup E ⧸ (maximalUnramifiedSep E S).fixingSubgroup)
      (FixedPoints.addSubgroup (maximalUnramifiedSep E S).fixingSubgroup
        (KummerCoeff E ℓ))) := by
  let NE := (maximalUnramifiedSep E S).fixingSubgroup
  let infl := ContCohomology.explicitInfl2 (AbsoluteGaloisGroup E) (KummerCoeff E ℓ) NE
  have : Finite infl.ker :=
    Finite.of_equiv _ (transgressionClassEquiv E ℓ hSℓ).symm.toEquiv
  have hℓ_unit : IsUnit (ℓ : E) := IsUnit.mk0 (ℓ : E) (Nat.cast_ne_zero.mpr hℓ.out.ne_zero)
  let toSBrauer : infl.range →
      GaloisCohomology.BrauerTorsion.sBrauerTorsion E hS_fin.toFinset ℓ :=
    fun y ↦
      ⟨ClassFieldTheory.h2MuToBr ℓ E (ClassFieldTheory.muNRepH2Equiv ℓ E y.1), by
        let z := y.2.choose
        have hz : infl z = y.1 := y.2.choose_spec
        rw [← hz]
        exact infl2_mem_sBrauerTorsion E ℓ hS_fin z⟩
  have hinj_br : Function.Injective toSBrauer := by
    intro y₁ y₂ heq
    apply Subtype.ext
    apply (ClassFieldTheory.muNRepH2Equiv ℓ E).injective
    apply ClassFieldTheory.h2MuToBr_injective ℓ E hℓ_unit
    exact congrArg Subtype.val heq
  have : NeZero ℓ := ⟨hℓ.out.ne_zero⟩
  have : Finite (GaloisCohomology.BrauerTorsion.sBrauerTorsion E hS_fin.toFinset ℓ) := by
    by_cases hne : hS_fin.toFinset.Nonempty
    · apply Nat.finite_of_card_ne_zero
      rw [GaloisCohomology.BrauerTorsion.natCard_sBrauerTorsion E ℓ hne]
      exact mul_ne_zero (pow_ne_zero _ hℓ.out.ne_zero)
        (pow_ne_zero _ (Nat.gcd_ne_zero_left hℓ.out.ne_zero))
    · let S' : Finset (HeightOneSpectrum (𝓞 E)) := {(Classical.arbitrary _)}
      have hsub : hS_fin.toFinset ⊆ S' := by
        rw [Finset.not_nonempty_iff_eq_empty.mp hne]
        exact Finset.empty_subset S'
      have : Finite (GaloisCohomology.BrauerTorsion.sBrauerTorsion E S' ℓ) := by
        apply Nat.finite_of_card_ne_zero
        rw [GaloisCohomology.BrauerTorsion.natCard_sBrauerTorsion E ℓ
          (Finset.singleton_nonempty _)]
        exact mul_ne_zero (pow_ne_zero _ hℓ.out.ne_zero)
          (pow_ne_zero _ (Nat.gcd_ne_zero_left hℓ.out.ne_zero))
      exact Finite.of_injective
        (AddSubgroup.inclusion (GaloisCohomology.BrauerTorsion.sBrauerTorsion_mono E hsub ℓ))
        (AddSubgroup.inclusion_injective _)
  have : Finite infl.range := Finite.of_injective toSBrauer hinj_br
  have : Finite (ContCohomology.H2 (AbsoluteGaloisGroup E ⧸ NE)
      (FixedPoints.addSubgroup NE (KummerCoeff E ℓ)) ⧸ infl.ker) :=
    Finite.of_equiv infl.range (QuotientAddGroup.quotientKerEquivRange infl).symm.toEquiv
  exact finite_of_finite_quotient_and_addSubgroup infl.ker

/-- **Exact lower divisibility bound on $S$-ramified degree-$2$ Kummer cohomology**: the order of
`sClassGroup (𝓞 E) S ⧸ (powMonoidHom ℓ).range` divides the order of
`H2 (G_E ⧸ N_E) (FixedPoints.addSubgroup N_E (KummerCoeff E ℓ))`. -/
theorem dvd_card_h2_kummer_quotient (E : Type) [Field E] [NumberField E] (ℓ : ℕ)
    [hℓ : Fact ℓ.Prime] {S : Set (HeightOneSpectrum (𝓞 E))} (hS_fin : S.Finite)
    (hSℓ : primesAboveSet E ℓ ⊆ S) :
    Nat.card (KummerRamification.sClassGroup (𝓞 E) S ⧸
        (powMonoidHom ℓ : KummerRamification.sClassGroup (𝓞 E) S →*
          KummerRamification.sClassGroup (𝓞 E) S).range) ∣
      Nat.card (ContCohomology.H2
        (AbsoluteGaloisGroup E ⧸ (maximalUnramifiedSep E S).fixingSubgroup)
        (FixedPoints.addSubgroup (maximalUnramifiedSep E S).fixingSubgroup
          (KummerCoeff E ℓ))) := by
  have : Finite (ContCohomology.H2
      (AbsoluteGaloisGroup E ⧸ (maximalUnramifiedSep E S).fixingSubgroup)
      (FixedPoints.addSubgroup (maximalUnramifiedSep E S).fixingSubgroup
        (KummerCoeff E ℓ))) :=
    finite_h2_kummer_quotient E ℓ hS_fin hSℓ
  let infl := ContCohomology.explicitInfl2 (AbsoluteGaloisGroup E) (KummerCoeff E ℓ)
    (maximalUnramifiedSep E S).fixingSubgroup
  have hcard_ker : Nat.card infl.ker =
      Nat.card (KummerRamification.sClassGroup (𝓞 E) S ⧸
        (powMonoidHom ℓ : KummerRamification.sClassGroup (𝓞 E) S →*
          KummerRamification.sClassGroup (𝓞 E) S).range) :=
    (Nat.card_congr (transgressionClassEquiv E ℓ hSℓ).toEquiv).trans
      (Nat.card_congr Additive.toMul)
  rw [← hcard_ker, AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup infl.ker]
  exact dvd_mul_left _ _

/-- **Vanishing criterion for $S$-ramified degree-$2$ Kummer cohomology**: for an odd prime
`ℓ ≠ 2`, if `S` has at most one finite place (`S.ncard ≤ 1`) and `ℓ` does not divide
`Nat.card (sClassGroup (𝓞 E) S)`, then
`H2 (G_E ⧸ N_E) (FixedPoints.addSubgroup N_E (KummerCoeff E ℓ))` is a subsingleton. -/
theorem subsingleton_h2_kummer_quot (E : Type) [Field E] [NumberField E] {ℓ : ℕ}
    [hℓ : Fact ℓ.Prime] (hℓ2 : ℓ ≠ 2) {S : Set (HeightOneSpectrum (𝓞 E))} (hS_fin : S.Finite)
    (hSℓ : primesAboveSet E ℓ ⊆ S) (hcardS : S.ncard ≤ 1)
    (hnot_dvd : ¬ ℓ ∣ Nat.card (KummerRamification.sClassGroup (𝓞 E) S)) :
    Subsingleton (ContCohomology.H2
      (AbsoluteGaloisGroup E ⧸ (maximalUnramifiedSep E S).fixingSubgroup)
      (FixedPoints.addSubgroup (maximalUnramifiedSep E S).fixingSubgroup
        (KummerCoeff E ℓ))) := by
  let NE := (maximalUnramifiedSep E S).fixingSubgroup
  let infl := ContCohomology.explicitInfl2 (AbsoluteGaloisGroup E) (KummerCoeff E ℓ) NE
  have hcop : Nat.Coprime (Nat.card (KummerRamification.sClassGroup (𝓞 E) S)) ℓ :=
    (hℓ.out.coprime_iff_not_dvd.mpr hnot_dvd).symm
  have hinj_pow : Function.Injective (powMonoidHom ℓ :
      KummerRamification.sClassGroup (𝓞 E) S →* KummerRamification.sClassGroup (𝓞 E) S) := by
    rw [← MonoidHom.ker_eq_bot_iff, Subgroup.eq_bot_iff_forall]
    intro c hc
    have hc_pow : c ^ ℓ = 1 := hc
    have hdvd1 : orderOf c ∣ ℓ := orderOf_dvd_of_pow_eq_one hc_pow
    have hdvd2 : orderOf c ∣ Nat.card (KummerRamification.sClassGroup (𝓞 E) S) :=
      orderOf_dvd_natCard c
    have hdvd_one : orderOf c ∣ 1 := hcop.gcd_eq_one ▸ Nat.dvd_gcd hdvd2 hdvd1
    exact orderOf_eq_one_iff.mp (Nat.dvd_one.mp hdvd_one)
  have hsurj_pow : Function.Surjective (powMonoidHom ℓ :
      KummerRamification.sClassGroup (𝓞 E) S →* KummerRamification.sClassGroup (𝓞 E) S) :=
    Finite.injective_iff_surjective.mp hinj_pow
  have hrange_top : (powMonoidHom ℓ :
      KummerRamification.sClassGroup (𝓞 E) S →* KummerRamification.sClassGroup (𝓞 E) S).range =
      ⊤ :=
    MonoidHom.range_eq_top.mpr hsurj_pow
  have hker_sub : Subsingleton infl.ker := by
    let e := transgressionClassEquiv E ℓ hSℓ
    have : Subsingleton (KummerRamification.sClassGroup (𝓞 E) S ⧸
        (powMonoidHom ℓ : KummerRamification.sClassGroup (𝓞 E) S →*
          KummerRamification.sClassGroup (𝓞 E) S).range) := by
      rw [hrange_top]
      exact QuotientGroup.subsingleton_quotient_top
    exact e.injective.subsingleton
  obtain ⟨v₀, hv₀_mem⟩ : S.Nonempty := by
    let pℤ : Ideal ℤ := Ideal.span {(ℓ : ℤ)}
    have hpℤ_ne_zero : (ℓ : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hℓ.out.ne_zero
    have : pℤ.IsPrime :=
      (Ideal.span_singleton_prime hpℤ_ne_zero).mpr (Nat.prime_iff_prime_int.mp hℓ.out)
    have hpℤ_ne_bot : pℤ ≠ ⊥ := Ideal.span_singleton_eq_bot.not.mpr hpℤ_ne_zero
    obtain ⟨⟨Q, hQp, hQl⟩⟩ := (inferInstance : Nonempty (pℤ.primesOver (𝓞 E)))
    have : Q.IsPrime := hQp
    have : Q.LiesOver pℤ := hQl
    let v₀ : HeightOneSpectrum (𝓞 E) :=
      ⟨Q, hQp, Ideal.ne_bot_of_liesOver_of_ne_bot hpℤ_ne_bot Q⟩
    refine ⟨v₀, hSℓ (mem_primesAboveSet_iff.mpr ?_)⟩
    have hmem_comap : (ℓ : ℤ) ∈ Q.under ℤ := hQl.over ▸ Ideal.mem_span_singleton_self (ℓ : ℤ)
    simpa using Ideal.mem_comap.mp hmem_comap
  have hfin_nonempty : hS_fin.toFinset.Nonempty := ⟨v₀, hS_fin.mem_toFinset.mpr hv₀_mem⟩
  have hfin_card_le : hS_fin.toFinset.card ≤ 1 := by
    rwa [← Set.ncard_coe_finset, hS_fin.coe_toFinset]
  have hgcd1 : Nat.gcd ℓ 2 = 1 :=
    (Nat.Prime.coprime_iff_not_dvd hℓ.out).mpr fun hdvd2 ↦
      hℓ2 ((Nat.Prime.dvd_iff_eq Nat.prime_two hℓ.out.ne_one).mp hdvd2).symm
  have : NeZero ℓ := ⟨hℓ.out.ne_zero⟩
  have hcard_sBr : Nat.card (GaloisCohomology.BrauerTorsion.sBrauerTorsion E hS_fin.toFinset ℓ) =
      1 := by
    rw [GaloisCohomology.BrauerTorsion.natCard_sBrauerTorsion E ℓ hfin_nonempty,
      Nat.sub_eq_zero_of_le hfin_card_le, pow_zero, hgcd1, one_pow, mul_one]
  have : Finite (GaloisCohomology.BrauerTorsion.sBrauerTorsion E hS_fin.toFinset ℓ) :=
    Nat.finite_of_card_ne_zero (hcard_sBr.trans_ne one_ne_zero)
  have hsBr_sub : Subsingleton
      (GaloisCohomology.BrauerTorsion.sBrauerTorsion E hS_fin.toFinset ℓ) :=
    Finite.card_le_one_iff_subsingleton.mp hcard_sBr.le
  have hℓ_unit : IsUnit (ℓ : E) := IsUnit.mk0 (ℓ : E) (Nat.cast_ne_zero.mpr hℓ.out.ne_zero)
  have hrange_sub : Subsingleton infl.range := by
    refine ⟨fun y₁ y₂ ↦ Subtype.ext ?_⟩
    apply (ClassFieldTheory.muNRepH2Equiv ℓ E).injective
    apply ClassFieldTheory.h2MuToBr_injective ℓ E hℓ_unit
    obtain ⟨z₁, hz₁⟩ := y₁.2
    obtain ⟨z₂, hz₂⟩ := y₂.2
    have hm₁ : ClassFieldTheory.h2MuToBr ℓ E (ClassFieldTheory.muNRepH2Equiv ℓ E y₁.1) ∈
        GaloisCohomology.BrauerTorsion.sBrauerTorsion E hS_fin.toFinset ℓ :=
      hz₁ ▸ infl2_mem_sBrauerTorsion E ℓ hS_fin z₁
    have hm₂ : ClassFieldTheory.h2MuToBr ℓ E (ClassFieldTheory.muNRepH2Equiv ℓ E y₂.1) ∈
        GaloisCohomology.BrauerTorsion.sBrauerTorsion E hS_fin.toFinset ℓ :=
      hz₂ ▸ infl2_mem_sBrauerTorsion E ℓ hS_fin z₂
    exact congrArg Subtype.val (hsBr_sub.elim ⟨_, hm₁⟩ ⟨_, hm₂⟩)
  refine ⟨fun a₁ a₂ ↦ ?_⟩
  have himg : (⟨infl a₁, ⟨a₁, rfl⟩⟩ : infl.range) = ⟨infl a₂, ⟨a₂, rfl⟩⟩ :=
    hrange_sub.elim _ _
  have hker_mem : a₁ - a₂ ∈ infl.ker := by
    rw [AddMonoidHom.mem_ker, map_sub, sub_eq_zero]
    exact congrArg Subtype.val himg
  have hker_eq : (⟨a₁ - a₂, hker_mem⟩ : infl.ker) = 0 := hker_sub.elim _ _
  exact sub_eq_zero.mp (congrArg Subtype.val hker_eq)

/-- Unconditional ground witness of `finite_h2_kummer_quotient` over `ℚ` at `ℓ = 3`. -/
theorem finite_h2_kummer_quot_rat3 :
    Finite (ContCohomology.H2
      (AbsoluteGaloisGroup ℚ ⧸
        (maximalUnramifiedSep ℚ (primesAboveSet ℚ 3)).fixingSubgroup)
      (FixedPoints.addSubgroup
        (maximalUnramifiedSep ℚ (primesAboveSet ℚ 3)).fixingSubgroup
        (KummerCoeff ℚ 3))) :=
  finite_h2_kummer_quotient ℚ 3 (finite_primesAboveSet ℚ (by decide)) subset_rfl

end TransgressionBrauer

end PaperLib.NumberTheory.Iwasawa.EtalePoitouTate.TransgressionClassGroup
