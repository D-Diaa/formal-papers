/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.ClassFieldHecke.ArtinLFunction
public import Mathlib.NumberTheory.NumberField.Discriminant.Basic
public import Mathlib.RingTheory.Ideal.Norm.AbsNorm
public import TauCeti.RingTheory.DedekindDomain.Discriminant.Basic

import PaperLib.NumberTheory.ClassFieldHecke.ArtinCharacter
import PaperLib.NumberTheory.ClassFieldTheory.CubicArtinClosure
import PaperLib.NumberTheory.ClassFieldTheory.CubicEulerFactors
import PaperLib.NumberTheory.NumberField.KummerDiscriminant
import PaperLib.RingTheory.DedekindDomain.RelativeIdealNorm
import Mathlib.GroupTheory.FiniteAbelian.Duality
import Mathlib.NumberTheory.NumberField.Discriminant.Different
import Mathlib.RingTheory.UniqueFactorizationDomain.Multiplicity
import TauCeti.NumberTheory.ClassFieldTheory.Global.AdmissibleModulus.ConductorDiscriminant
import TauCeti.NumberTheory.LocalField.UnitFiltration.RamificationGroup
import TauCeti.NumberTheory.NumberField.AutomorphismAction
import TauCeti.NumberTheory.NumberField.Discriminant.Relative
import TauCeti.NumberTheory.NumberField.FixedField
import TauCeti.NumberTheory.NumberField.Frobenius.FixedField.Inertia
import TauCeti.NumberTheory.NumberField.LocalGlobal.Different.Exponent
import TauCeti.NumberTheory.NumberField.LocalGlobal.Discriminant
import TauCeti.NumberTheory.NumberField.LocalGlobal.RamificationGroup
import TauCeti.NumberTheory.NumberField.PlacesOver.Galois
import TauCeti.NumberTheory.RamificationInertia.DoubleCoset.Invariant.Basic
import TauCeti.NumberTheory.RamificationInertia.Galois
import TauCeti.NumberTheory.RamificationInertia.Unramified
import TauCeti.RingTheory.DedekindDomain.Discriminant.Separable
import TauCeti.RingTheory.Ideal.Norm.AbsNorm
import TauCeti.RingTheory.Ideal.PrimesOver
import TauCeti.RingTheory.Ideal.RamificationGroup

/-!
# Discriminant, Conductor, and Hecke-Zeta Relations in Cubic `S₃` Closures

This module proves the arithmetic bridge connecting an `S₃` Galois closure `L / ℚ` of a
non-Galois cubic field `K₁ = L^H` (`[K₁ : ℚ] = 3`) and the quadratic subfield `F = L^{A₃}`
(`ψ₀ : Gal(L / F) →* ℂˣ`, `ψ = primitiveArtinCharacter F L ψ₀`) to the global relative
discriminant and conductor factorization required for weight-one dihedral modular form modularity.

## Main results

* `PaperLib.NumberField.absNorm_relDiscr_cubicClosure_eq_absNorm_discr`:
  `Ideal.absNorm (TauCeti.relDiscr (𝓞 K₁) (𝓞 L)) = (NumberField.discr F).natAbs`.
* `PaperLib.NumberField.absNorm_discr_cubic_eq_discrField_mul_absNorm_conductor`:
  `(NumberField.discr K₁).natAbs =`
  `  (NumberField.discr F).natAbs * Ideal.absNorm ψ.conductor.finitePart`.

## References

* E. Hecke (1927), *Zur Theorie der elliptischen Modulfunktionen*, Math. Ann. 97, 210–242.
* H. Hasse (1930), *Arithmetische Theorie der kubischen Zahlkörper auf klassenkörpertheoretischer
  Grundlage*, Math. Z. 31, 565–582.
* J.-P. Serre (1979), *Local Fields*, Springer GTM 67, Chapter IV (ramification and conductors).
-/

public section
noncomputable section

open IsDedekindDomain NumberField TauCeti
open scoped Pointwise nonZeroDivisors NumberField

namespace PaperLib.NumberField

section Perm3Helpers

private lemma subgroup_eq_bot_of_forall {G : Type*} [Group G] (K : Subgroup G)
    (h : ∀ g ∈ K, g = 1) : K = ⊥ :=
  le_bot_iff.mp fun g hg ↦ Subgroup.mem_bot.mpr (h g hg)

private lemma pow_natCard_eq_one {G : Type*} [Group G] [Finite G] (g : G) :
    g ^ Nat.card G = 1 := by
  classical
  let _ : Fintype G := Fintype.ofFinite G
  rw [Nat.card_eq_fintype_card]
  exact pow_card_eq_one

private lemma perm3_exists_other :
    ∀ x : Equiv.Perm (Fin 3), x ≠ 1 → x ^ 2 = 1 →
      ∃ y : Equiv.Perm (Fin 3), y ≠ 1 ∧ y ^ 2 = 1 ∧ y ≠ x := by decide

private lemma perm3_eq_of_conj_order_two (x g : Equiv.Perm (Fin 3)) (hx1 : x ≠ 1) (hx2 : x ^ 2 = 1)
    (hc : g * x * g⁻¹ = x) : g = 1 ∨ g = x := by
  have hall : ∀ x g : Equiv.Perm (Fin 3),
      (!(x != 1 && x ^ 2 == 1 && g * x * g⁻¹ == x) || (g == 1 || g == x)) = true := by decide
  simpa [hx1, hx2, hc] using hall x g

private lemma perm3_conj_order_two (a b : Equiv.Perm (Fin 3)) (ha1 : a ≠ 1) (ha2 : a ^ 2 = 1)
    (hb1 : b ≠ 1) (hb2 : b ^ 2 = 1) : ∃ g : Equiv.Perm (Fin 3), g * a * g⁻¹ = b := by
  revert a b ha1 ha2 hb1 hb2
  decide

private lemma perm3_not_normal_card_two (K : Subgroup (Equiv.Perm (Fin 3)))
    (hK : Nat.card K = 2) : ¬ K.Normal := by
  classical
  intro hN
  have hex : ∃ x ∈ K, x ≠ 1 := by
    by_contra h
    push Not at h
    have hKbot : K = ⊥ := subgroup_eq_bot_of_forall K h
    rw [hKbot, Subgroup.card_bot] at hK
    norm_num at hK
  obtain ⟨x, hxK, hx1⟩ := hex
  have hx2 : x ^ 2 = 1 := by
    have : (⟨x, hxK⟩ : K) ^ Nat.card K = 1 := pow_natCard_eq_one _
    rw [hK] at this
    exact congrArg Subtype.val this
  obtain ⟨y, hy1, hy2, hyx⟩ := perm3_exists_other x hx1 hx2
  obtain ⟨g, hg⟩ := perm3_conj_order_two x y hx1 hx2 hy1 hy2
  have hyK : y ∈ K := by
    rw [← hg]
    exact hN.conj_mem x hxK g
  have hall : ∀ z ∈ K, z = 1 ∨ z = x := by
    intro z hz
    by_contra hzx
    push Not at hzx
    have h3 : 3 ≤ Nat.card K := by
      let _ : Fintype K := Fintype.ofFinite K
      have hsub : ({(1 : K), ⟨x, hxK⟩, ⟨z, hz⟩} : Finset K).card = 3 := by
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
        · exact fun h ↦ hzx.2 (congrArg Subtype.val (Finset.mem_singleton.mp h)).symm
        · simp only [Finset.mem_insert, Finset.mem_singleton, Subtype.ext_iff]
          rintro (h | h)
          · exact hx1 h.symm
          · exact hzx.1 h.symm
      rw [Nat.card_eq_fintype_card]
      exact hsub.symm.trans_le (Finset.card_le_univ _)
    omega
  exact (hall y hyK).elim hy1 hyx

private lemma perm3_normalizer_card_two (K : Subgroup (Equiv.Perm (Fin 3)))
    (hK : Nat.card K = 2) (g : Equiv.Perm (Fin 3)) (hg : K.map (MulAut.conj g) = K) :
    g ∈ K := by
  classical
  have hex : ∃ x ∈ K, x ≠ 1 := by
    by_contra h
    push Not at h
    have hKbot : K = ⊥ := subgroup_eq_bot_of_forall K h
    rw [hKbot, Subgroup.card_bot] at hK
    norm_num at hK
  obtain ⟨x, hxK, hx1⟩ := hex
  have hx2 : x ^ 2 = 1 := by
    have : (⟨x, hxK⟩ : K) ^ Nat.card K = 1 := pow_natCard_eq_one _
    rw [hK] at this
    exact congrArg Subtype.val this
  have hconjK : g * x * g⁻¹ ∈ K := by
    rw [← hg]
    exact ⟨x, hxK, rfl⟩
  have hall : ∀ z ∈ K, z = 1 ∨ z = x := by
    intro z hz
    by_contra hzx
    push Not at hzx
    have h3 : 3 ≤ Nat.card K := by
      let _ : Fintype K := Fintype.ofFinite K
      have hsub : ({(1 : K), ⟨x, hxK⟩, ⟨z, hz⟩} : Finset K).card = 3 := by
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
        · exact fun h ↦ hzx.2 (congrArg Subtype.val (Finset.mem_singleton.mp h)).symm
        · simp only [Finset.mem_insert, Finset.mem_singleton, Subtype.ext_iff]
          rintro (h | h)
          · exact hx1 h.symm
          · exact hzx.1 h.symm
      rw [Nat.card_eq_fintype_card]
      exact hsub.symm.trans_le (Finset.card_le_univ _)
    omega
  have hconj_eq : g * x * g⁻¹ = x := by
    refine (hall _ hconjK).resolve_left ?_
    intro h0
    have : x = 1 := by
      calc x = g⁻¹ * (g * x * g⁻¹) * g := by group
        _ = g⁻¹ * 1 * g := by rw [h0]
        _ = 1 := by group
    exact hx1 this
  rcases perm3_eq_of_conj_order_two x g hx1 hx2 hconj_eq with rfl | rfl
  · exact K.one_mem
  · exact hxK

private lemma perm3_card_three_eq_alt (K A₃ : Subgroup (Equiv.Perm (Fin 3)))
    (hK : Nat.card K = 3) (hA₃ : ∀ g : Equiv.Perm (Fin 3), g ∈ A₃ ↔ Equiv.Perm.sign g = 1) :
    K = A₃ := by
  have hle : K ≤ A₃ := by
    intro g hg
    have hg3 : g ^ 3 = 1 := by
      have : (⟨g, hg⟩ : K) ^ Nat.card K = 1 := pow_natCard_eq_one _
      rw [hK] at this
      exact congrArg Subtype.val this
    rw [hA₃]
    clear hg
    revert g hg3
    decide
  have hcardA₃ : Nat.card A₃ = 3 := by
    have hsub : A₃ = Equiv.Perm.sign.ker := by
      ext g; exact (hA₃ g).trans MonoidHom.mem_ker.symm
    have hidx : A₃.index = 2 := by
      rw [hsub, Subgroup.index_ker]
      have : Function.Surjective (Equiv.Perm.sign : Equiv.Perm (Fin 3) →* ℤˣ) := by
        intro u
        rcases Int.units_eq_one_or u with rfl | rfl
        · exact ⟨1, map_one _⟩
        · exact ⟨Equiv.swap 0 1, Equiv.Perm.sign_swap (by decide)⟩
      rw [MonoidHom.range_eq_top.mpr this, Subgroup.card_top, Nat.card_eq_fintype_card]
      decide
    have hmul := Subgroup.card_mul_index A₃
    rw [hidx, show Nat.card (Equiv.Perm (Fin 3)) = 6 by
      rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]; decide] at hmul
    omega
  exact Subgroup.eq_of_le_of_card_ge hle (by omega)

private lemma perm3_not_abelian : ∃ a b : Equiv.Perm (Fin 3), a * b ≠ b * a := by decide

private lemma subgroup_card_dvd_of_le {G : Type*} [Group G] {A B : Subgroup G} (h : A ≤ B) :
    Nat.card A ∣ Nat.card B := by
  rw [← Nat.card_congr (Subgroup.subgroupOfEquivOfLe h).toEquiv]
  exact Subgroup.card_subgroup_dvd_card _

end Perm3Helpers

section IdealDiscrHelpers

private lemma absNorm_relDiscr_rat (M : Type*) [Field M] [NumberField M] :
    Ideal.absNorm (TauCeti.relDiscr (𝓞 ℚ) (𝓞 M)) = (NumberField.discr M).natAbs := by
  have hmap : algebraMap ℤ (𝓞 ℚ) = Rat.ringOfIntegersEquiv.symm.toRingHom :=
    Subsingleton.elim _ _
  rw [NumberField.relDiscr_rat_ringOfIntegers M, TauCeti.NumberField.relDiscr_int_ringOfIntegers]
  calc Ideal.absNorm (Ideal.map (algebraMap ℤ (𝓞 ℚ)) (Ideal.span {NumberField.discr M}))
      = Ideal.absNorm (Ideal.map Rat.ringOfIntegersEquiv.symm
          (Ideal.span {NumberField.discr M})) := by rw [hmap]; rfl
    _ = Ideal.absNorm (Ideal.span {NumberField.discr M}) :=
        Ideal.absNorm_map_of_ringEquiv Rat.ringOfIntegersEquiv.symm _
    _ = (NumberField.discr M).natAbs := Int.absNorm_span_singleton _

private lemma relDiscr_ne_bot (K M : Type*) [Field K] [NumberField K] [Field M] [NumberField M]
    [Algebra K M] : TauCeti.relDiscr (𝓞 K) (𝓞 M) ≠ ⊥ := by
  rw [ne_eq, TauCeti.relDiscr_eq_bot_iff]
  exact TauCeti.differentIdeal_ne_bot_of_isSeparable (K := K) (L := M)

private lemma absNorm_relDiscr_pos_local (K M : Type*) [Field K] [NumberField K]
    [Field M] [NumberField M] [Algebra K M] :
    0 < Ideal.absNorm (TauCeti.relDiscr (𝓞 K) (𝓞 M)) :=
  Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr (relDiscr_ne_bot K M))

private lemma absNorm_relDiscr_tower_local (K L M : Type*) [Field K] [NumberField K]
    [Field L] [NumberField L] [Field M] [NumberField M]
    [Algebra K L] [Algebra L M] [Algebra K M] [IsScalarTower K L M] :
    Ideal.absNorm (TauCeti.relDiscr (𝓞 K) (𝓞 M)) =
      Ideal.absNorm (TauCeti.relDiscr (𝓞 L) (𝓞 M)) *
        Ideal.absNorm (TauCeti.relDiscr (𝓞 K) (𝓞 L)) ^ Module.finrank L M := by
  rw [TauCeti.NumberField.relDiscr_tower K (L := L) (M := M), map_mul, map_pow Ideal.absNorm,
    Ideal.absNorm_relNorm, mul_comm]

private lemma multiplicity_prime_pow_eq_ite {R : Type*} [CommRing R] [IsDedekindDomain R]
    [DecidableEq (Ideal R)]
    {p q : Ideal R} (hp_prime : Prime p) (hq_max : q.IsMaximal) (_hq0 : q ≠ ⊥) (k : ℕ) :
    multiplicity p (q ^ k) = if q = p then k else 0 := by
  by_cases hqp : q = p
  · subst hqp
    simp [multiplicity_pow_self hp_prime.ne_zero hp_prime.not_isUnit]
  · simp only [hqp, ↓reduceIte]
    have hndvd : ¬ p ∣ q := by
      intro hd
      have hle : q ≤ p := Ideal.dvd_iff_le.mp hd
      have hp_top : p ≠ ⊤ := (Ideal.isPrime_of_prime hp_prime).ne_top
      exact hqp (hq_max.eq_of_le hp_top hle)
    have hndvd_pow : ¬ p ∣ q ^ k := fun hd ↦ hndvd (hp_prime.dvd_of_dvd_pow hd)
    exact multiplicity_eq_zero_of_not_dvd hndvd_pow

private lemma multiplicity_multiset_prod {R : Type*} [CommRing R] [IsDedekindDomain R]
    {p : Ideal R} (hp : Prime p) (s : Multiset (Ideal R)) (hs0 : ∀ x ∈ s, x ≠ ⊥) :
    multiplicity p s.prod = (s.map fun x ↦ multiplicity p x).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    have ha0 : a ≠ ⊥ := hs0 a (Multiset.mem_cons_self a s)
    have hs0' : ∀ x ∈ s, x ≠ ⊥ := fun x hx ↦ hs0 x (Multiset.mem_cons_of_mem hx)
    have hsprod0 : s.prod ≠ ⊥ := by
      have hz : (0 : Ideal R) = ⊥ := Ideal.zero_eq_bot
      rw [← hz]
      exact Multiset.prod_ne_zero fun h ↦ hs0' ⊥ (hz ▸ h) hz
    have hfin_a : FiniteMultiplicity p a :=
      FiniteMultiplicity.of_prime_left hp ha0
    have hfin_s : FiniteMultiplicity p s.prod :=
      FiniteMultiplicity.of_prime_left hp hsprod0
    rw [Multiset.prod_cons, Multiset.map_cons, Multiset.sum_cons,
      multiplicity_mul hp (hp.finiteMultiplicity_mul hfin_a hfin_s), ih hs0']

private lemma multiplicity_relNorm_rat {M : Type*} [Field M] [NumberField M]
    (v₀ : HeightOneSpectrum (𝓞 ℚ)) {I : Ideal (𝓞 M)} (hI : I ≠ ⊥) :
    multiplicity v₀.asIdeal (Ideal.relNorm (𝓞 ℚ) I) =
      ∑ P ∈ IsDedekindDomain.primesOverFinset v₀.asIdeal (𝓞 M),
        multiplicity P I * P.inertiaDeg (𝓞 ℚ) := by
  classical
  rw [Ideal.relNorm_eq_prod_normalizedFactors (D := 𝓞 ℚ) hI]
  have hv_prime : Prime v₀.asIdeal := Ideal.prime_of_isPrime v₀.ne_bot v₀.isPrime
  have hm0 : ∀ x ∈ (UniqueFactorizationMonoid.normalizedFactors I).map
      (fun P : Ideal (𝓞 M) ↦ (P.under (𝓞 ℚ)) ^ P.inertiaDeg (𝓞 ℚ)), x ≠ ⊥ := by
    intro x hx
    obtain ⟨P, hPmem, rfl⟩ := Multiset.mem_map.mp hx
    have hPprime : Prime P := UniqueFactorizationMonoid.prime_of_normalized_factor P hPmem
    let Pv : HeightOneSpectrum (𝓞 M) := ⟨P, Ideal.isPrime_of_prime hPprime, hPprime.ne_zero⟩
    exact pow_ne_zero _ (Pv.under (𝓞 ℚ)).ne_bot
  rw [multiplicity_multiset_prod hv_prime _ hm0, Multiset.map_map]
  have hmap_eq : (UniqueFactorizationMonoid.normalizedFactors I).map (Function.comp
      (multiplicity v₀.asIdeal) (fun P : Ideal (𝓞 M) ↦ (P.under (𝓞 ℚ)) ^ P.inertiaDeg (𝓞 ℚ))) =
      (UniqueFactorizationMonoid.normalizedFactors I).map
        (fun P : Ideal (𝓞 M) ↦ if P.under (𝓞 ℚ) = v₀.asIdeal then P.inertiaDeg (𝓞 ℚ) else 0) := by
    refine Multiset.map_congr rfl fun P hPmem ↦ ?_
    have hPprime : Prime P := UniqueFactorizationMonoid.prime_of_normalized_factor P hPmem
    let Pv : HeightOneSpectrum (𝓞 M) := ⟨P, Ideal.isPrime_of_prime hPprime, hPprime.ne_zero⟩
    let vP : HeightOneSpectrum (𝓞 ℚ) := Pv.under (𝓞 ℚ)
    have hPu_max : vP.asIdeal.IsMaximal :=
      Ring.DimensionLEOne.maximalOfPrime vP.ne_bot vP.isPrime
    exact multiplicity_prime_pow_eq_ite hv_prime hPu_max vP.ne_bot (P.inertiaDeg (𝓞 ℚ))
  rw [hmap_eq]
  have hsum : ((UniqueFactorizationMonoid.normalizedFactors I).map
      (fun P : Ideal (𝓞 M) ↦ if P.under (𝓞 ℚ) = v₀.asIdeal then P.inertiaDeg (𝓞 ℚ) else 0)).sum =
      ∑ P ∈ IsDedekindDomain.primesOverFinset v₀.asIdeal (𝓞 M),
        (UniqueFactorizationMonoid.normalizedFactors I).count P * P.inertiaDeg (𝓞 ℚ) := by
    rw [Finset.sum_multiset_map_count]
    simp_rw [smul_eq_mul]
    have hsub : (UniqueFactorizationMonoid.normalizedFactors I).toFinset.filter
        (fun P ↦ P.under (𝓞 ℚ) = v₀.asIdeal) ⊆
        IsDedekindDomain.primesOverFinset v₀.asIdeal (𝓞 M) := by
      intro P hP
      have hPmem := Multiset.mem_toFinset.mp (Finset.mem_filter.mp hP).1
      have hPu := (Finset.mem_filter.mp hP).2
      have hPprime : Prime P := UniqueFactorizationMonoid.prime_of_normalized_factor P hPmem
      exact (IsDedekindDomain.mem_primesOverFinset_iff v₀.ne_bot (𝓞 M)).mpr
        ⟨Ideal.isPrime_of_prime hPprime, ⟨hPu.symm⟩⟩
    calc ∑ P ∈ (UniqueFactorizationMonoid.normalizedFactors I).toFinset,
          (UniqueFactorizationMonoid.normalizedFactors I).count P *
            (if P.under (𝓞 ℚ) = v₀.asIdeal then P.inertiaDeg (𝓞 ℚ) else 0)
        = ∑ P ∈ (UniqueFactorizationMonoid.normalizedFactors I).toFinset.filter
            (fun P ↦ P.under (𝓞 ℚ) = v₀.asIdeal),
            (UniqueFactorizationMonoid.normalizedFactors I).count P * P.inertiaDeg (𝓞 ℚ) := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun P _ ↦ ?_
          split_ifs <;> simp
      _ = ∑ P ∈ IsDedekindDomain.primesOverFinset v₀.asIdeal (𝓞 M),
            (UniqueFactorizationMonoid.normalizedFactors I).count P * P.inertiaDeg (𝓞 ℚ) := by
          refine Finset.sum_subset hsub fun P hP hnot ↦ ?_
          have hPu : P.under (𝓞 ℚ) = v₀.asIdeal :=
            ((IsDedekindDomain.mem_primesOverFinset_iff v₀.ne_bot (𝓞 M)).mp hP).2.over.symm
          have hcnt : (UniqueFactorizationMonoid.normalizedFactors I).count P = 0 := by
            rw [Multiset.count_eq_zero]
            intro hmem
            exact hnot (Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr hmem, hPu⟩)
          simp [hcnt]
  rw [hsum]
  refine Finset.sum_congr rfl fun P hP ↦ ?_
  have hP_isPrime : P.IsPrime :=
    ((IsDedekindDomain.mem_primesOverFinset_iff v₀.ne_bot (𝓞 M)).mp hP).1
  have : P.LiesOver v₀.asIdeal :=
    ((IsDedekindDomain.mem_primesOverFinset_iff v₀.ne_bot (𝓞 M)).mp hP).2
  have hP0 : P ≠ ⊥ := Ideal.ne_bot_of_liesOver_of_ne_bot v₀.ne_bot P
  have hPirr : Irreducible P := (Ideal.prime_of_isPrime hP0 hP_isPrime).irreducible
  have hnorm : normalize P = P := normalize_eq P
  rw [UniqueFactorizationMonoid.multiplicity_eq_count_normalizedFactors hPirr, hnorm]

private lemma eq_of_forall_multiplicity_eq {R : Type*} [CommRing R] [IsDedekindDomain R]
    {I J : Ideal R} (hI : I ≠ ⊥) (hJ : J ≠ ⊥)
    (h : ∀ v : HeightOneSpectrum R, multiplicity v.asIdeal I = multiplicity v.asIdeal J) :
    I = J := by
  classical
  rw [← Ideal.prod_normalizedFactors_eq_self hI, ← Ideal.prod_normalizedFactors_eq_self hJ]
  congr 1
  ext P
  by_cases hP : P ∈ UniqueFactorizationMonoid.normalizedFactors I ∨
      P ∈ UniqueFactorizationMonoid.normalizedFactors J
  · have hPprime : Prime P := by
      rcases hP with hPI | hPJ
      · exact UniqueFactorizationMonoid.prime_of_normalized_factor P hPI
      · exact UniqueFactorizationMonoid.prime_of_normalized_factor P hPJ
    have hP_isPrime : P.IsPrime := Ideal.isPrime_of_prime hPprime
    have hP0 : P ≠ ⊥ := hPprime.ne_zero
    let v : HeightOneSpectrum R := ⟨P, hP_isPrime, hP0⟩
    have hv := h v
    have hPirr : Irreducible P := hPprime.irreducible
    rw [UniqueFactorizationMonoid.multiplicity_eq_count_normalizedFactors hPirr,
      UniqueFactorizationMonoid.multiplicity_eq_count_normalizedFactors hPirr,
      normalize_eq] at hv
    exact hv
  · push Not at hP
    rw [Multiset.count_eq_zero.mpr hP.1, Multiset.count_eq_zero.mpr hP.2]

private lemma multiplicity_relDiscr_galois (K M : Type*) [Field K] [NumberField K]
    [Field M] [NumberField M] [Algebra K M] [IsGalois K M]
    (v : HeightOneSpectrum (𝓞 K)) (w : HeightOneSpectrum (𝓞 M)) (hwv : w.under (𝓞 K) = v) :
    multiplicity v.asIdeal (TauCeti.relDiscr (𝓞 K) (𝓞 M)) =
      (MulAction.stabilizer (M ≃ₐ[K] M) w.asIdeal).index * w.asIdeal.inertiaDeg (𝓞 K) *
        ∑ᶠ i : ℕ, (Nat.card (w.asIdeal.ramificationGroup (M ≃ₐ[K] M) i) - 1) := by
  have : w.asIdeal.LiesOver v.asIdeal := (HeightOneSpectrum.under_eq_iff_liesOver).mp hwv
  rw [HeightOneSpectrum.multiplicity_relDiscr_eq_index_mul_discriminantExponent (v := v) (w := w),
    HeightOneSpectrum.discriminantExponent_adicCompletion (v := v) (w := w),
    HeightOneSpectrum.multiplicity_differentIdeal_eq_finsum_card_ramificationGroup_sub_one
      (K := K) (L := M) (w := w),
    mul_assoc]

private lemma card_ramificationGroup_fixedField_eq {L : Type*} [Field L] [NumberField L]
    (H : Subgroup (L ≃ₐ[ℚ] L)) (Q : Ideal (𝓞 L))
    (hsub : Q.inertia (L ≃ₐ[ℚ] L) ≤ H) (i : ℕ) :
    Nat.card (Q.ramificationGroup (L ≃ₐ[IntermediateField.fixedField H] L) i) =
      Nat.card (Q.ramificationGroup (L ≃ₐ[ℚ] L) i) := by
  rw [Ideal.ramificationGroup_def, Ideal.card_inertia_fixedField_eq_card_inf,
    ← Ideal.ramificationGroup_def,
    inf_of_le_left ((Q.ramificationGroup_le_inertia i).trans hsub)]

private lemma finsum_ramificationGroup_of_tame {K M : Type*} [Field K] [NumberField K]
    [Field M] [NumberField M] [Algebra K M] [IsGalois K M]
    (v : HeightOneSpectrum (𝓞 K)) (w : HeightOneSpectrum (𝓞 M)) (hwv : w.under (𝓞 K) = v)
    (htame : ((w.asIdeal.ramificationIdx (𝓞 K) : ℕ) : 𝓞 K ⧸ v.asIdeal) ≠ 0) :
    ∑ᶠ i : ℕ, (Nat.card (w.asIdeal.ramificationGroup (M ≃ₐ[K] M) i) - 1) =
      Nat.card (w.asIdeal.inertia (M ≃ₐ[K] M)) - 1 := by
  have : w.asIdeal.LiesOver v.asIdeal := (HeightOneSpectrum.under_eq_iff_liesOver).mp hwv
  have h1 : w.asIdeal.ramificationGroup (M ≃ₐ[K] M) 1 = ⊥ :=
    (HeightOneSpectrum.ramificationGroup_one_eq_bot_iff_natCast_ramificationIdx_ne_zero v w).mpr
      htame
  have hge1 : ∀ i : ℕ, 1 ≤ i → Nat.card (w.asIdeal.ramificationGroup (M ≃ₐ[K] M) i) - 1 = 0 := by
    intro i hi
    have hle : w.asIdeal.ramificationGroup (M ≃ₐ[K] M) i ≤
        w.asIdeal.ramificationGroup (M ≃ₐ[K] M) 1 :=
      Ideal.ramificationGroup_antitone (G := M ≃ₐ[K] M) w.asIdeal hi
    have hbot : w.asIdeal.ramificationGroup (M ≃ₐ[K] M) i = ⊥ := le_bot_iff.mp (h1 ▸ hle)
    rw [hbot, Subgroup.card_bot, Nat.sub_self]
  have hfin : (Function.support fun i : ℕ ↦
      Nat.card (w.asIdeal.ramificationGroup (M ≃ₐ[K] M) i) - 1) ⊆ ({0} : Finset ℕ) := by
    intro i hi
    rw [Finset.mem_coe, Finset.mem_singleton]
    by_contra hi0
    exact hi (hge1 i (Nat.one_le_iff_ne_zero.mpr hi0))
  rw [finsum_eq_sum_of_support_subset _ hfin, Finset.sum_singleton, Ideal.ramificationGroup_zero]

private lemma exists_prime_over_mem_primesOverFinset {K M : Type*} [Field K] [NumberField K]
    [Field M] [Algebra K M] (v₀ : HeightOneSpectrum (𝓞 ℚ))
    {P : Ideal (𝓞 K)} (hP : P ∈ IsDedekindDomain.primesOverFinset v₀.asIdeal (𝓞 K)) :
    ∃ Q : Ideal (𝓞 M), Q.IsMaximal ∧ Q.under (𝓞 K) = P ∧ P.IsPrime ∧ P.LiesOver v₀.asIdeal ∧
      P ≠ ⊥ := by
  have hPm := (IsDedekindDomain.mem_primesOverFinset_iff v₀.ne_bot (𝓞 K)).mp hP
  have : P.IsPrime := hPm.1
  have : P.LiesOver v₀.asIdeal := hPm.2
  have hPne0 : P ≠ ⊥ := Ideal.ne_bot_of_liesOver_of_ne_bot v₀.ne_bot P
  have : P.IsMaximal := Ring.DimensionLEOne.maximalOfPrime hPne0 hPm.1
  obtain ⟨Q, hQmax, hQu⟩ := Ideal.exists_ideal_over_maximal_of_isIntegral (S := 𝓞 M)
    P fun x hx ↦ by
      rw [RingHom.mem_ker] at hx
      rw [(FaithfulSMul.algebraMap_injective (𝓞 K) (𝓞 M)) (hx.trans (map_zero _).symm)]
      exact Submodule.zero_mem _
  exact ⟨Q, hQmax, hQu, hPm.1, hPm.2, hPne0⟩

private lemma multiplicity_eq_zero_of_galois_inertia_eq_bot (K M : Type*) [Field K] [NumberField K]
    [Field M] [NumberField M] [Algebra K M] [IsGalois K M]
    (v : HeightOneSpectrum (𝓞 K)) (w : HeightOneSpectrum (𝓞 M)) (hwv : w.under (𝓞 K) = v)
    (hI : w.asIdeal.inertia (M ≃ₐ[K] M) = ⊥) :
    multiplicity v.asIdeal (TauCeti.relDiscr (𝓞 K) (𝓞 M)) = 0 := by
  rw [multiplicity_relDiscr_galois K M v w hwv]
  have hf0 : ∑ᶠ i : ℕ, (Nat.card (w.asIdeal.ramificationGroup (M ≃ₐ[K] M) i) - 1) = 0 := by
    refine finsum_eq_zero_of_forall_eq_zero fun i ↦ ?_
    have hbot := le_bot_iff.mp (hI ▸ w.asIdeal.ramificationGroup_le_inertia (G := M ≃ₐ[K] M) i)
    rw [hbot, Subgroup.card_bot, Nat.sub_self]
  rw [hf0, mul_zero]

private lemma heightOneSpectrum_under_fixedField_rat {F L : Type*} [Field F]
    [Field L] [Algebra F L] [Algebra ℚ F] [Algebra ℚ L] [IsScalarTower ℚ F L]
    (v₀ : HeightOneSpectrum (𝓞 ℚ)) (Q₀ : HeightOneSpectrum (𝓞 L))
    (hQ₀v : Q₀.under (𝓞 ℚ) = v₀) :
    (Q₀.under (𝓞 F)).under (𝓞 ℚ) = v₀ := by
  refine HeightOneSpectrum.under_eq_iff_liesOver.mpr ⟨?_⟩
  change v₀.asIdeal =
    Ideal.comap (algebraMap (𝓞 ℚ) (𝓞 F)) (Ideal.comap (algebraMap (𝓞 F) (𝓞 L)) Q₀.asIdeal)
  have hcomp : (algebraMap (𝓞 F) (𝓞 L)).comp (algebraMap (𝓞 ℚ) (𝓞 F)) =
      algebraMap (𝓞 ℚ) (𝓞 L) :=
    RingHom.ext fun x ↦ Subtype.ext (IsScalarTower.algebraMap_apply ℚ F L (x : ℚ)).symm
  rw [Ideal.comap_comap, hcomp]
  exact ((HeightOneSpectrum.under_eq_iff_liesOver).mp hQ₀v).over

end IdealDiscrHelpers

section CaseSix

open ValuativeRel
open scoped AdicCompletionExtension

private lemma cubicClosure_local_case_six
    {L : Type*} [Field L] [NumberField L] [IsGalois ℚ L]
    (eG : (L ≃ₐ[ℚ] L) ≃* Equiv.Perm (Fin 3))
    (A₃ H : Subgroup (L ≃ₐ[ℚ] L))
    (hcardG : Nat.card (L ≃ₐ[ℚ] L) = 6)
    (hcardA₃ : Nat.card A₃ = 3)
    (hcardH : Nat.card H = 2)
    (hA₃_norm : A₃.Normal)
    (v₀ : HeightOneSpectrum (𝓞 ℚ))
    (Q₀ : HeightOneSpectrum (𝓞 L))
    (hQ₀v : Q₀.under (𝓞 ℚ) = v₀)
    (h6 : Nat.card (Q₀.asIdeal.inertia (L ≃ₐ[ℚ] L)) = 6) :
    let F := IntermediateField.fixedField A₃
    let K₁ := IntermediateField.fixedField H
    ∑ P ∈ IsDedekindDomain.primesOverFinset v₀.asIdeal (𝓞 K₁),
        multiplicity P (TauCeti.relDiscr (𝓞 K₁) (𝓞 L)) * P.inertiaDeg (𝓞 ℚ) =
      multiplicity v₀.asIdeal (TauCeti.relDiscr (𝓞 ℚ) (𝓞 F)) := by
  classical
  intro F K₁
  have hQ₀l : Q₀.asIdeal.LiesOver v₀.asIdeal := (HeightOneSpectrum.under_eq_iff_liesOver).mp hQ₀v
  have hQ₀m : Q₀.asIdeal.IsMaximal := Ring.DimensionLEOne.maximalOfPrime Q₀.ne_bot Q₀.isPrime
  have : A₃.Normal := hA₃_norm
  have hF_gal : IsGalois ℚ F := inferInstance
  have hdegF : Module.finrank ℚ F = 2 := by
    have hmul := Module.finrank_mul_finrank ℚ F L
    have hLF : Module.finrank F L = 3 := by
      rw [IntermediateField.finrank_fixedField_eq_card, hcardA₃]
    have hLQ : Module.finrank ℚ L = 6 := by
      rw [IsGalois.card_aut_eq_finrank] at hcardG; exact hcardG
    rw [hLF, hLQ] at hmul
    omega
  have hdegLK₁ : Module.finrank K₁ L = 2 := by
    rw [IntermediateField.finrank_fixedField_eq_card, hcardH]
  have hI_top : Q₀.asIdeal.inertia (L ≃ₐ[ℚ] L) = ⊤ :=
    Subgroup.eq_of_le_of_card_ge le_top (by rw [Subgroup.card_top, h6, hcardG])
  have hD_top : MulAction.stabilizer (L ≃ₐ[ℚ] L) Q₀.asIdeal = ⊤ :=
    top_le_iff.mp (hI_top ▸ Ideal.inertia_le_stabilizer Q₀.asIdeal)
  have hG_not_comm : ¬ IsCyclic (L ≃ₐ[ℚ] L) := by
    intro hcyc
    let _ : CommGroup (L ≃ₐ[ℚ] L) := IsCyclic.commGroup
    obtain ⟨a, b, hab⟩ := perm3_not_abelian
    have hc := congrArg eG (mul_comm (eG.symm a) (eG.symm b))
    rw [map_mul, map_mul, eG.apply_symm_apply, eG.apply_symm_apply] at hc
    exact hab hc
  have hG₁_ne_bot : Q₀.asIdeal.ramificationGroup (L ≃ₐ[ℚ] L) 1 ≠ ⊥ := by
    intro hG₁_bot
    have : Q₀.asIdeal.LiesOver v₀.asIdeal := hQ₀l
    have hl1_bot : TauCeti.LocalFieldsRamification.lowerRamificationGroup
        (v₀.adicCompletion ℚ) (Q₀.adicCompletion L) 1 = ⊥ := by
      have hc :=
        HeightOneSpectrum.card_ramificationGroup_eq_card_lowerRamificationGroup v₀ Q₀ 1
      rw [hG₁_bot, Subgroup.card_bot, Nat.cast_one] at hc
      exact Subgroup.card_eq_one.mp hc.symm
    have : IsGalois (v₀.adicCompletion ℚ) (Q₀.adicCompletion L) :=
      HeightOneSpectrum.isGalois_adicCompletion v₀ Q₀
    have hdef0 : TauCeti.LocalFieldsRamification.lowerRamificationGroup
        (v₀.adicCompletion ℚ) (Q₀.adicCompletion L) 0 =
        TauCeti.IsLocalRing.ramificationGroup
          (Q₀.adicCompletion L ≃ₐ[v₀.adicCompletion ℚ] Q₀.adicCompletion L)
          𝒪[Q₀.adicCompletion L] (0 : ℤ) :=
      TauCeti.LocalFieldsRamification.lowerRamificationGroup_def
        (K := v₀.adicCompletion ℚ) (L := Q₀.adicCompletion L) 0
    have hdef1 : TauCeti.LocalFieldsRamification.lowerRamificationGroup
        (v₀.adicCompletion ℚ) (Q₀.adicCompletion L) 1 =
        TauCeti.IsLocalRing.ramificationGroup
          (Q₀.adicCompletion L ≃ₐ[v₀.adicCompletion ℚ] Q₀.adicCompletion L)
          𝒪[Q₀.adicCompletion L] ((0 : ℤ) + 1) :=
      TauCeti.LocalFieldsRamification.lowerRamificationGroup_def
        (K := v₀.adicCompletion ℚ) (L := Q₀.adicCompletion L) 1
    let L_w := Q₀.adicCompletion L
    let K_v := v₀.adicCompletion ℚ
    let φ0 : (L ≃ₐ[ℚ] L) →*
        TauCeti.IsLocalRing.ramificationGroup (L_w ≃ₐ[K_v] L_w) 𝒪[L_w] (0 : ℤ) :=
      { toFun := fun σ ↦
          ⟨HeightOneSpectrum.decompositionHom v₀ Q₀ ⟨σ, hD_top ▸ Subgroup.mem_top σ⟩, by
            rw [← hdef0]
            have hmem : HeightOneSpectrum.decompositionHom v₀ Q₀
                ⟨σ, hD_top ▸ Subgroup.mem_top σ⟩ ∈
                TauCeti.LocalFieldsRamification.lowerRamificationGroup
                  (v₀.adicCompletion ℚ) (Q₀.adicCompletion L) (0 : ℕ) := by
              rw [← HeightOneSpectrum.map_ramificationGroup_decompositionHom v₀ Q₀ 0]
              exact ⟨⟨σ, hD_top ▸ Subgroup.mem_top σ⟩, by
                rw [Ideal.ramificationGroup_zero]
                change σ ∈ Q₀.asIdeal.inertia (L ≃ₐ[ℚ] L)
                rw [hI_top]; exact Subgroup.mem_top σ, rfl⟩
            simpa using hmem⟩
        map_one' := Subtype.ext (map_one (HeightOneSpectrum.decompositionHom v₀ Q₀))
        map_mul' := fun x y ↦ Subtype.ext
          (map_mul (HeightOneSpectrum.decompositionHom v₀ Q₀)
            ⟨x, hD_top ▸ Subgroup.mem_top x⟩ ⟨y, hD_top ▸ Subgroup.mem_top y⟩) }
    have hφ0_inj : Function.Injective φ0 := by
      intro a b hab
      have h1 := HeightOneSpectrum.decompositionHom_injective v₀ Q₀
        (congrArg Subtype.val hab)
      exact congrArg Subtype.val h1
    let qφ : (L ≃ₐ[ℚ] L) →*
        TauCeti.IsLocalRing.RamificationGroupGraded (L_w ≃ₐ[K_v] L_w) 𝒪[L_w] (0 : ℤ) :=
      (QuotientGroup.mk' _).comp φ0
    have hqφ_inj : Function.Injective qφ := by
      rw [← MonoidHom.ker_eq_bot_iff]
      refine le_bot_iff.mp fun σ hσ ↦ Subgroup.mem_bot.mpr ?_
      rw [MonoidHom.mem_ker, MonoidHom.comp_apply, QuotientGroup.coe_mk',
        QuotientGroup.eq_one_iff] at hσ
      have hmem1 : (φ0 σ : L_w ≃ₐ[K_v] L_w) ∈
          TauCeti.LocalFieldsRamification.lowerRamificationGroup K_v L_w 1 := by
        rw [hdef1]; exact hσ
      rw [hl1_bot, Subgroup.mem_bot] at hmem1
      have h1 : φ0 σ = 1 := Subtype.ext hmem1
      exact hφ0_inj (h1.trans (map_one φ0).symm)
    have : IsCyclic
        (TauCeti.IsLocalRing.RamificationGroupGraded (L_w ≃ₐ[K_v] L_w) 𝒪[L_w] (0 : ℤ)) :=
      TauCeti.isCyclic_ramificationGroupGraded_zero L_w (L_w ≃ₐ[K_v] L_w)
    exact hG_not_comm (isCyclic_of_injective qφ hqφ_inj)
  have hG₁_ne_bot' := hG₁_ne_bot
  have : Q₀.asIdeal.LiesOver v₀.asIdeal := hQ₀l
  have h6zero : ((Q₀.asIdeal.ramificationIdx (𝓞 ℚ) : ℕ) : 𝓞 ℚ ⧸ v₀.asIdeal) = 0 := by
    by_contra hne
    exact hG₁_ne_bot'
      ((HeightOneSpectrum.ramificationGroup_one_eq_bot_iff_natCast_ramificationIdx_ne_zero
        v₀ Q₀).mpr hne)
  have heQ : Q₀.asIdeal.ramificationIdx (𝓞 ℚ) = 6 := by
    rw [← Ideal.card_inertia_eq_ramificationIdx (𝓞 ℚ) (L ≃ₐ[ℚ] L) Q₀.asIdeal, h6]
  rw [heQ] at h6zero
  let p : ℕ := Ideal.absNorm v₀.asIdeal
  have hp_prime : p.Prime := (ratPrime_absNorm_eq v₀).2
  have hp_mem : (p : 𝓞 ℚ) ∈ v₀.asIdeal := Ideal.absNorm_mem v₀.asIdeal
  have hp_dvd_6 : p ∣ 6 := by
    have h6mem : ((6 : ℕ) : 𝓞 ℚ) ∈ v₀.asIdeal :=
      Ideal.Quotient.eq_zero_iff_mem.mp (by rw [map_natCast]; exact h6zero)
    have hrchar : ringChar 𝓀[v₀.adicCompletion ℚ] = p := by
      have hdvd : ringChar 𝓀[v₀.adicCompletion ℚ] ∣ p := by
        rw [HeightOneSpectrum.ringChar_residueField_adicCompletion_dvd_iff]
        exact hp_mem
      have hne1 : ringChar 𝓀[v₀.adicCompletion ℚ] ≠ 1 :=
        CharP.char_ne_one 𝓀[v₀.adicCompletion ℚ] (ringChar 𝓀[v₀.adicCompletion ℚ])
      exact (hp_prime.eq_one_or_self_of_dvd _ hdvd).resolve_left hne1
    rw [← hrchar, HeightOneSpectrum.ringChar_residueField_adicCompletion_dvd_iff]
    exact h6mem
  have hp_23 : p = 2 ∨ p = 3 := by
    have hle := Nat.le_of_dvd (by norm_num) hp_dvd_6
    rcases hp_prime.eq_two_or_odd with h2 | hodd
    · exact Or.inl h2
    · right
      have hp2 := hp_prime.two_le
      interval_cases p <;> omega
  have hp_ne_2 : p ≠ 2 := by
    intro hp2
    have h2mem : ((2 : ℕ) : 𝓞 ℚ) ∈ v₀.asIdeal := by simpa [hp2] using hp_mem
    have heq2 : ringChar 𝓀[v₀.adicCompletion ℚ] = 2 := by
      have hd : ringChar 𝓀[v₀.adicCompletion ℚ] ∣ 2 := by
        rw [HeightOneSpectrum.ringChar_residueField_adicCompletion_dvd_iff]
        exact h2mem
      have hne1 : ringChar 𝓀[v₀.adicCompletion ℚ] ≠ 1 :=
        CharP.char_ne_one 𝓀[v₀.adicCompletion ℚ] (ringChar 𝓀[v₀.adicCompletion ℚ])
      exact (Nat.prime_two.eq_one_or_self_of_dvd _ hd).resolve_left hne1
    have hcard1 : Nat.card (Q₀.asIdeal.ramificationGroup (L ≃ₐ[ℚ] L) 1) =
        2 ^ TauCeti.wildRamificationExponent (v₀.adicCompletion ℚ) (Q₀.adicCompletion L) := by
      rw [HeightOneSpectrum.card_ramificationGroup_eq_card_lowerRamificationGroup v₀ Q₀ 1]
      have : IsGalois (v₀.adicCompletion ℚ) (Q₀.adicCompletion L) :=
        HeightOneSpectrum.isGalois_adicCompletion v₀ Q₀
      simp only [Nat.cast_one]
      rw [TauCeti.LocalFieldsRamification.natCard_lowerRamificationGroup_one, heq2]
    have hdvd1 : Nat.card (Q₀.asIdeal.ramificationGroup (L ≃ₐ[ℚ] L) 1) ∣ 6 := by
      rw [← hcardG]; exact Subgroup.card_subgroup_dvd_card _
    have hne1 : Nat.card (Q₀.asIdeal.ramificationGroup (L ≃ₐ[ℚ] L) 1) ≠ 1 := by
      intro h1
      exact hG₁_ne_bot' (Subgroup.card_eq_one.mp h1)
    have hcard1_eq2 : Nat.card (Q₀.asIdeal.ramificationGroup (L ≃ₐ[ℚ] L) 1) = 2 := by
      rw [hcard1] at hdvd1 hne1 ⊢
      have hk0 : TauCeti.wildRamificationExponent (v₀.adicCompletion ℚ)
          (Q₀.adicCompletion L) ≠ 0 := by
        intro hk; simp [hk] at hne1
      have h2le : 2 ≤ 2 ^ TauCeti.wildRamificationExponent (v₀.adicCompletion ℚ)
          (Q₀.adicCompletion L) := Nat.le_self_pow hk0 2
      have h6le := Nat.le_of_dvd (by norm_num) hdvd1
      by_contra hne2
      have h4dvd : 4 ∣ 6 := by
        have hk2 : 2 ≤ TauCeti.wildRamificationExponent (v₀.adicCompletion ℚ)
            (Q₀.adicCompletion L) := by
          by_contra hlt
          have : TauCeti.wildRamificationExponent (v₀.adicCompletion ℚ)
              (Q₀.adicCompletion L) = 1 := by omega
          simp [this] at hne2
        exact dvd_trans (pow_dvd_pow 2 hk2) hdvd1
      omega
    have hnorm_eG :
        ((Q₀.asIdeal.ramificationGroup (L ≃ₐ[ℚ] L) 1).map eG.toMonoidHom).Normal :=
      ⟨fun y hy σ ↦ by
        obtain ⟨x, hx, rfl⟩ := Subgroup.mem_map.mp hy
        have hg : eG.symm σ • Q₀.asIdeal = Q₀.asIdeal := by
          change eG.symm σ ∈ MulAction.stabilizer (L ≃ₐ[ℚ] L) Q₀.asIdeal
          rw [hD_top]
          trivial
        have hm : eG.symm σ * x * (eG.symm σ)⁻¹ ∈
            (Q₀.asIdeal.ramificationGroup (L ≃ₐ[ℚ] L) 1).map (MulAut.conj (eG.symm σ)) :=
          ⟨x, hx, rfl⟩
        rw [← Ideal.ramificationGroup_smul, hg] at hm
        exact ⟨eG.symm σ * x * (eG.symm σ)⁻¹, hm, by simp⟩⟩
    have hmap2 : Nat.card ((Q₀.asIdeal.ramificationGroup (L ≃ₐ[ℚ] L) 1).map
        eG.toMonoidHom) = 2 := by
      rw [Subgroup.card_map_of_injective eG.injective, hcard1_eq2]
    exact perm3_not_normal_card_two _ hmap2 hnorm_eG
  have hp3 : p = 3 := hp_23.resolve_left hp_ne_2
  have h3mem : (3 : 𝓞 ℚ) ∈ v₀.asIdeal := by simpa [hp3] using hp_mem
  have h2ne0_Q : ((2 : ℕ) : 𝓞 ℚ ⧸ v₀.asIdeal) ≠ 0 := by
    intro h0
    rw [← map_natCast (Ideal.Quotient.mk v₀.asIdeal), Ideal.Quotient.eq_zero_iff_mem] at h0
    have h1mem : (1 : 𝓞 ℚ) ∈ v₀.asIdeal := by
      have h32 : (3 : 𝓞 ℚ) - (2 : 𝓞 ℚ) = 1 := by norm_num
      rw [← h32]
      exact v₀.asIdeal.sub_mem h3mem (by simpa using h0)
    exact v₀.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ h1mem isUnit_one)
  let 𝔭v : HeightOneSpectrum (𝓞 F) := Q₀.under (𝓞 F)
  have h𝔭v : 𝔭v.under (𝓞 ℚ) = v₀ := heightOneSpectrum_under_fixedField_rat v₀ Q₀ hQ₀v
  have he_𝔭 : 𝔭v.asIdeal.ramificationIdx (𝓞 ℚ) = 2 := by
    have hd := Ideal.ramificationIdx_under_fixedField_mul_card_inf Q₀.asIdeal A₃
    change 𝔭v.asIdeal.ramificationIdx (𝓞 ℚ) *
      Nat.card (Q₀.asIdeal.inertia (L ≃ₐ[ℚ] L) ⊓ A₃ : Subgroup (L ≃ₐ[ℚ] L)) =
      Q₀.asIdeal.ramificationIdx (𝓞 ℚ) at hd
    rw [hI_top, top_inf_eq, hcardA₃, heQ] at hd; omega
  have h𝔭_D : MulAction.stabilizer (F ≃ₐ[ℚ] F) 𝔭v.asIdeal = ⊤ := by
    have hstab_card : Nat.card (MulAction.stabilizer (F ≃ₐ[ℚ] F) 𝔭v.asIdeal) = 2 := by
      have hle := Subgroup.card_subgroup_dvd_card (MulAction.stabilizer (F ≃ₐ[ℚ] F) 𝔭v.asIdeal)
      have hcardF : Nat.card (F ≃ₐ[ℚ] F) = 2 := by
        rw [IsGalois.card_aut_eq_finrank]; exact hdegF
      have hm := Ideal.card_stabilizer_eq_ramificationIdx_mul_inertiaDeg (R := 𝓞 ℚ)
        (G := F ≃ₐ[ℚ] F) 𝔭v.asIdeal
      rw [he_𝔭] at hm
      have hle2 : Nat.card (MulAction.stabilizer (F ≃ₐ[ℚ] F) 𝔭v.asIdeal) ≤ 2 :=
        Nat.le_of_dvd (by norm_num) (hcardF ▸ hle)
      have : 𝔭v.asIdeal.IsPrime := 𝔭v.isPrime
      have hfpos : 0 < 𝔭v.asIdeal.inertiaDeg (𝓞 ℚ) := Ideal.inertiaDeg_pos 𝔭v.asIdeal (𝓞 ℚ)
      omega
    have hcardF : Nat.card (F ≃ₐ[ℚ] F) = 2 := by
      rw [IsGalois.card_aut_eq_finrank]; exact hdegF
    exact Subgroup.eq_of_le_of_card_ge le_top (by rw [Subgroup.card_top, hstab_card, hcardF])
  have hf_𝔭 : 𝔭v.asIdeal.inertiaDeg (𝓞 ℚ) = 1 := by
    have hm := Ideal.card_stabilizer_eq_ramificationIdx_mul_inertiaDeg (R := 𝓞 ℚ)
      (G := F ≃ₐ[ℚ] F) 𝔭v.asIdeal
    have hcardF : Nat.card (F ≃ₐ[ℚ] F) = 2 := by
      rw [IsGalois.card_aut_eq_finrank]; exact hdegF
    rw [h𝔭_D, Subgroup.card_top, hcardF, he_𝔭] at hm; omega
  have hRHS : multiplicity v₀.asIdeal (TauCeti.relDiscr (𝓞 ℚ) (𝓞 F)) = 1 := by
    rw [multiplicity_relDiscr_galois ℚ F v₀ 𝔭v h𝔭v, h𝔭_D, Subgroup.index_top, hf_𝔭,
      one_mul, one_mul,
      finsum_ramificationGroup_of_tame v₀ 𝔭v h𝔭v (by rw [he_𝔭]; exact h2ne0_Q),
      Ideal.card_inertia_eq_ramificationIdx (𝓞 ℚ) (F ≃ₐ[ℚ] F) 𝔭v.asIdeal, he_𝔭]
  let P : HeightOneSpectrum (𝓞 K₁) := Q₀.under (𝓞 K₁)
  let Pideal : Ideal (𝓞 K₁) := P.asIdeal
  have hQ₀P : Q₀.under (𝓞 K₁) = P := rfl
  have hsing : IsDedekindDomain.primesOverFinset v₀.asIdeal (𝓞 K₁) = {Pideal} := by
    rw [Finset.eq_singleton_iff_unique_mem]
    refine ⟨(IsDedekindDomain.mem_primesOverFinset_iff v₀.ne_bot (𝓞 K₁)).mpr
      ⟨P.isPrime, ⟨by
        change v₀.asIdeal = Q₀.asIdeal.under (𝓞 ℚ)
        exact ((HeightOneSpectrum.under_eq_iff_liesOver).mp hQ₀v).over⟩⟩, ?_⟩
    intro P' hP'
    obtain ⟨Q', hQ'max, hQ'u, hP'p, hP'l, _⟩ :=
      exists_prime_over_mem_primesOverFinset (M := L) v₀ hP'
    have : P'.IsPrime := hP'p
    have : Q'.IsPrime := hQ'max.isPrime
    have : Q'.LiesOver P' := ⟨hQ'u.symm⟩
    have : Q'.LiesOver v₀.asIdeal := Ideal.LiesOver.trans Q' P' v₀.asIdeal
    obtain ⟨τ, hτ⟩ :=
      Q₀.asIdeal.exists_smul_under_eq (G := L ≃ₐ[ℚ] L) v₀.asIdeal (𝓞 L) Q'
    have hQ'eq : Q' = τ • Q₀.asIdeal := by
      change Ideal.comap (algebraMap (𝓞 L) (𝓞 L)) (τ • Q₀.asIdeal) = Q' at hτ
      rw [Algebra.algebraMap_self, Ideal.comap_id] at hτ; exact hτ.symm
    have hτD : τ ∈ MulAction.stabilizer (L ≃ₐ[ℚ] L) Q₀.asIdeal := hD_top ▸ Subgroup.mem_top τ
    have hQ'Q₀ : Q' = Q₀.asIdeal := hQ'eq.trans hτD
    rw [← hQ'u, hQ'Q₀]
    rfl
  have hf_P : P.asIdeal.inertiaDeg (𝓞 ℚ) = 1 := by
    have hfQ₀ : Q₀.asIdeal.inertiaDeg (𝓞 ℚ) = 1 := by
      have hm₀ := Ideal.card_stabilizer_eq_ramificationIdx_mul_inertiaDeg (R := 𝓞 ℚ)
        (G := L ≃ₐ[ℚ] L) Q₀.asIdeal
      rw [hD_top, Subgroup.card_top, hcardG, heQ] at hm₀
      omega
    have : Q₀.asIdeal.LiesOver P.asIdeal := ⟨rfl⟩
    have htower := Ideal.inertiaDeg_tower (R := 𝓞 ℚ) (q := P.asIdeal) (r := Q₀.asIdeal)
    rw [hfQ₀] at htower
    exact Nat.eq_one_of_mul_eq_one_right htower.symm
  have he_Q₀P : Q₀.asIdeal.ramificationIdx (𝓞 K₁) = 2 := by
    rw [← Ideal.card_inertia_eq_ramificationIdx (𝓞 K₁) (L ≃ₐ[K₁] L) Q₀.asIdeal,
      Ideal.card_inertia_fixedField_eq_card_inf, hI_top, top_inf_eq, hcardH]
  have hQ₀_stab_K₁ : MulAction.stabilizer (L ≃ₐ[K₁] L) Q₀.asIdeal = ⊤ := by
    have hcard_K₁ : Nat.card (L ≃ₐ[K₁] L) = 2 := by
      rw [IsGalois.card_aut_eq_finrank]; exact hdegLK₁
    have hcs : Nat.card (MulAction.stabilizer (L ≃ₐ[K₁] L) Q₀.asIdeal) = 2 := by
      rw [Ideal.card_stabilizer_fixedField_eq_card_inf, hD_top, top_inf_eq, hcardH]
    exact Subgroup.eq_of_le_of_card_ge le_top (by rw [Subgroup.card_top, hcs, hcard_K₁])
  have hf_Q₀P : Q₀.asIdeal.inertiaDeg (𝓞 K₁) = 1 := by
    have hm := Ideal.card_stabilizer_eq_ramificationIdx_mul_inertiaDeg (R := 𝓞 K₁)
      (G := L ≃ₐ[K₁] L) Q₀.asIdeal
    have hcard_K₁ : Nat.card (L ≃ₐ[K₁] L) = 2 := by
      rw [IsGalois.card_aut_eq_finrank]; exact hdegLK₁
    rw [hQ₀_stab_K₁, Subgroup.card_top, hcard_K₁, he_Q₀P] at hm; omega
  have h2ne0_P : ((2 : ℕ) : 𝓞 K₁ ⧸ P.asIdeal) ≠ 0 := by
    intro h0
    rw [← map_natCast (Ideal.Quotient.mk P.asIdeal), Ideal.Quotient.eq_zero_iff_mem] at h0
    have h3memP : (3 : 𝓞 K₁) ∈ P.asIdeal := by
      have h3a : algebraMap (𝓞 ℚ) (𝓞 K₁) (3 : 𝓞 ℚ) ∈ P.asIdeal := by
        change (3 : 𝓞 ℚ) ∈ P.asIdeal.under (𝓞 ℚ)
        have hPu : P.asIdeal.under (𝓞 ℚ) = v₀.asIdeal := by
          rw [show P.asIdeal.under (𝓞 ℚ) = Q₀.asIdeal.under (𝓞 ℚ) from rfl]
          exact ((HeightOneSpectrum.under_eq_iff_liesOver).mp hQ₀v).over.symm
        rw [hPu]
        exact h3mem
      rwa [map_ofNat] at h3a
    have h1mem : (1 : 𝓞 K₁) ∈ P.asIdeal := by
      have h32 : (3 : 𝓞 K₁) - (2 : 𝓞 K₁) = 1 := by norm_num
      rw [← h32]
      exact P.asIdeal.sub_mem h3memP (by simpa using h0)
    exact P.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ h1mem isUnit_one)
  have hLHS : ∑ P' ∈ IsDedekindDomain.primesOverFinset v₀.asIdeal (𝓞 K₁),
      multiplicity P' (TauCeti.relDiscr (𝓞 K₁) (𝓞 L)) * P'.inertiaDeg (𝓞 ℚ) = 1 := by
    rw [hsing, Finset.sum_singleton, show Pideal = P.asIdeal from rfl,
      multiplicity_relDiscr_galois K₁ L P Q₀ hQ₀P, hQ₀_stab_K₁, Subgroup.index_top,
      hf_Q₀P, one_mul, one_mul, hf_P, mul_one,
      finsum_ramificationGroup_of_tame P Q₀ hQ₀P (by rw [he_Q₀P]; exact h2ne0_P),
      Ideal.card_inertia_eq_ramificationIdx (𝓞 K₁) (L ≃ₐ[K₁] L) Q₀.asIdeal, he_Q₀P]
  rw [hLHS, hRHS]

end CaseSix

section ClosureDiscriminant

/-- In an `S₃` Galois closure `L / ℚ` with quadratic subfield `F = L^{A₃}` and cubic subfield
`K₁ = L^H`, the norm of the relative discriminant of `L / K₁` equals `|discr F|`. -/
theorem absNorm_relDiscr_cubicClosure_eq_absNorm_discr
    {L : Type*} [Field L] [NumberField L] [IsGalois ℚ L]
    (eG : (L ≃ₐ[ℚ] L) ≃* Equiv.Perm (Fin 3))
    (A₃ H : Subgroup (L ≃ₐ[ℚ] L))
    (hcardG : Nat.card (L ≃ₐ[ℚ] L) = 6)
    (hcardA₃ : Nat.card A₃ = 3)
    (hcardH : Nat.card H = 2)
    (hA₃_mem : ∀ g : L ≃ₐ[ℚ] L, g ∈ A₃ ↔ Equiv.Perm.sign (eG g) = 1)
    (hA₃_norm : A₃.Normal) :
    let F := IntermediateField.fixedField A₃
    let K₁ := IntermediateField.fixedField H
    Ideal.absNorm (TauCeti.relDiscr (𝓞 K₁) (𝓞 L)) = (NumberField.discr F).natAbs := by
  classical
  intro F K₁
  have hK₁_rel : Ideal.relNorm (𝓞 ℚ) (TauCeti.relDiscr (𝓞 K₁) (𝓞 L)) ≠ ⊥ := by
    rw [ne_eq, ← Ideal.absNorm_eq_zero_iff, Ideal.absNorm_relNorm]
    exact (absNorm_relDiscr_pos_local K₁ L).ne'
  have hF_rel : TauCeti.relDiscr (𝓞 ℚ) (𝓞 F) ≠ ⊥ := relDiscr_ne_bot ℚ F
  have : A₃.Normal := hA₃_norm
  have hF_gal : IsGalois ℚ F := inferInstance
  have hdegLF : Module.finrank F L = 3 := by
    rw [IntermediateField.finrank_fixedField_eq_card, hcardA₃]
  have hdegLK₁ : Module.finrank K₁ L = 2 := by
    rw [IntermediateField.finrank_fixedField_eq_card, hcardH]
  have heq : Ideal.relNorm (𝓞 ℚ) (TauCeti.relDiscr (𝓞 K₁) (𝓞 L)) =
      TauCeti.relDiscr (𝓞 ℚ) (𝓞 F) := by
    refine eq_of_forall_multiplicity_eq hK₁_rel hF_rel fun v₀ ↦ ?_
    obtain ⟨Q₀max, hQ₀m, hQ₀u⟩ := Ideal.exists_ideal_over_maximal_of_isIntegral (S := 𝓞 L)
      v₀.asIdeal fun x hx ↦ by
        rw [RingHom.mem_ker] at hx
        rw [(FaithfulSMul.algebraMap_injective (𝓞 ℚ) (𝓞 L)) (hx.trans (map_zero _).symm)]
        exact Submodule.zero_mem _
    have hQ₀l : Q₀max.LiesOver v₀.asIdeal := ⟨hQ₀u.symm⟩
    let Q₀ : HeightOneSpectrum (𝓞 L) :=
      ⟨Q₀max, hQ₀m.isPrime, Ideal.ne_bot_of_liesOver_of_ne_bot v₀.ne_bot Q₀max⟩
    have hQ₀v : Q₀.under (𝓞 ℚ) = v₀ := HeightOneSpectrum.under_eq_iff_liesOver.mpr hQ₀l
    have hdvd : Nat.card (Q₀.asIdeal.inertia (L ≃ₐ[ℚ] L)) ∣ 6 := by
      rw [← hcardG]; exact Subgroup.card_subgroup_dvd_card _
    have hcases : Nat.card (Q₀.asIdeal.inertia (L ≃ₐ[ℚ] L)) = 1 ∨
        Nat.card (Q₀.asIdeal.inertia (L ≃ₐ[ℚ] L)) = 2 ∨
        Nat.card (Q₀.asIdeal.inertia (L ≃ₐ[ℚ] L)) = 3 ∨
        Nat.card (Q₀.asIdeal.inertia (L ≃ₐ[ℚ] L)) = 6 := by
      have hpos : 0 < Nat.card (Q₀.asIdeal.inertia (L ≃ₐ[ℚ] L)) := Nat.card_pos
      have hle := Nat.le_of_dvd (by norm_num) hdvd
      have h4 : Nat.card (Q₀.asIdeal.inertia (L ≃ₐ[ℚ] L)) ≠ 4 := fun h ↦ by
        rw [h] at hdvd; revert hdvd; decide
      have h5 : Nat.card (Q₀.asIdeal.inertia (L ≃ₐ[ℚ] L)) ≠ 5 := fun h ↦ by
        rw [h] at hdvd; revert hdvd; decide
      omega
    rw [multiplicity_relNorm_rat v₀ (relDiscr_ne_bot K₁ L)]
    rcases hcases with h1 | h2 | h3 | h6
    · -- Case |I| = 1: both L/K₁ and F/ℚ are unramified over v₀
      have hur_L : ∀ (Q : Ideal (𝓞 L)) [Q.IsPrime] [Q.LiesOver v₀.asIdeal],
          Algebra.IsUnramifiedAt (𝓞 ℚ) Q := by
        intro Q hQp hQl
        obtain ⟨τ, hτ⟩ :=
          Q₀.asIdeal.exists_smul_under_eq (G := L ≃ₐ[ℚ] L) v₀.asIdeal (𝓞 L) Q
        have hQeq : Q = τ • Q₀.asIdeal := by
          change Ideal.comap (algebraMap (𝓞 L) (𝓞 L)) (τ • Q₀.asIdeal) = Q at hτ
          rw [Algebra.algebraMap_self, Ideal.comap_id] at hτ; exact hτ.symm
        subst hQeq
        rw [Ideal.isUnramifiedAt_iff_inertia_eq_bot, ← Subgroup.card_eq_one,
          show Nat.card ((τ • Q₀.asIdeal).inertia (L ≃ₐ[ℚ] L)) =
              Nat.card (Q₀.asIdeal.inertia (L ≃ₐ[ℚ] L)) from
            Nat.card_congr
              { toFun := fun g ↦ ⟨τ⁻¹ * g.1 * τ, (Ideal.mem_inertia_pointwise_smul_iff).mp g.2⟩
                invFun := fun g ↦ ⟨τ * g.1 * τ⁻¹,
                  (Ideal.mem_inertia_pointwise_smul_iff).mpr (by simp [mul_assoc, g.2])⟩
                left_inv := fun g ↦ Subtype.ext (by group)
                right_inv := fun g ↦ Subtype.ext (by group) },
          h1]
      have hLHS : ∑ P ∈ IsDedekindDomain.primesOverFinset v₀.asIdeal (𝓞 K₁),
          multiplicity P (TauCeti.relDiscr (𝓞 K₁) (𝓞 L)) * P.inertiaDeg (𝓞 ℚ) = 0 := by
        refine Finset.sum_eq_zero fun P hP ↦ ?_
        obtain ⟨Q, hQmax, hQu, hPp, hPl, hPne0⟩ :=
          exists_prime_over_mem_primesOverFinset (M := L) v₀ hP
        have : Q.IsPrime := hQmax.isPrime
        have hQlP : Q.LiesOver P := ⟨hQu.symm⟩
        have hQlv₀ : Q.LiesOver v₀.asIdeal := Ideal.LiesOver.trans Q P v₀.asIdeal
        have hurQ : Algebra.IsUnramifiedAt (𝓞 ℚ) Q := hur_L Q
        have hurQ_K₁ : Algebra.IsUnramifiedAt (𝓞 K₁) Q := by
          rw [Ideal.isUnramifiedAt_fixedField_iff_inertia_inf_eq_bot,
            (Ideal.isUnramifiedAt_iff_inertia_eq_bot Q).mp hurQ, bot_inf_eq]
        let Pv : HeightOneSpectrum (𝓞 K₁) := ⟨P, hPp, hPne0⟩
        let Qv : HeightOneSpectrum (𝓞 L) :=
          ⟨Q, hQmax.isPrime, Ideal.ne_bot_of_liesOver_of_ne_bot hPne0 Q⟩
        have hQP : Qv.under (𝓞 K₁) = Pv := HeightOneSpectrum.under_eq_iff_liesOver.mpr hQlP
        have hIQ : Q.inertia (L ≃ₐ[K₁] L) = ⊥ :=
          (Ideal.isUnramifiedAt_iff_inertia_eq_bot Q).mp hurQ_K₁
        rw [multiplicity_eq_zero_of_galois_inertia_eq_bot K₁ L Pv Qv hQP hIQ, zero_mul]
      have hRHS : multiplicity v₀.asIdeal (TauCeti.relDiscr (𝓞 ℚ) (𝓞 F)) = 0 := by
        let 𝔭v : HeightOneSpectrum (𝓞 F) := Q₀.under (𝓞 F)
        have h𝔭v : 𝔭v.under (𝓞 ℚ) = v₀ := heightOneSpectrum_under_fixedField_rat v₀ Q₀ hQ₀v
        have he_Q : Q₀.asIdeal.ramificationIdx (𝓞 ℚ) = 1 := by
          rw [← Ideal.card_inertia_eq_ramificationIdx (𝓞 ℚ) (L ≃ₐ[ℚ] L) Q₀.asIdeal, h1]
        have he_𝔭 : 𝔭v.asIdeal.ramificationIdx (𝓞 ℚ) = 1 := by
          have hd : 𝔭v.asIdeal.ramificationIdx (𝓞 ℚ) ∣ Q₀.asIdeal.ramificationIdx (𝓞 ℚ) := by
            rw [← Ideal.ramificationIdx_under_fixedField_mul_card_inf Q₀.asIdeal A₃]
            exact dvd_mul_right _ _
          rw [he_Q, Nat.dvd_one] at hd
          exact hd
        have hI𝔭 : 𝔭v.asIdeal.inertia (F ≃ₐ[ℚ] F) = ⊥ := by
          rw [← Subgroup.card_eq_one,
            Ideal.card_inertia_eq_ramificationIdx (𝓞 ℚ) (F ≃ₐ[ℚ] F) 𝔭v.asIdeal, he_𝔭]
        exact multiplicity_eq_zero_of_galois_inertia_eq_bot ℚ F v₀ 𝔭v h𝔭v hI𝔭
      rw [hLHS, hRHS]
    · -- Case |I| = 2: conjugate Q₀ to Q₁ with inertia H, compute via relDiscr_tower on ℚ ⊆ F ⊆ L
      have hI2 : Nat.card ((Q₀.asIdeal.inertia (L ≃ₐ[ℚ] L)).map eG.toMonoidHom) = 2 := by
        rw [Subgroup.card_map_of_injective eG.injective, h2]
      have hH2 : Nat.card (H.map eG.toMonoidHom) = 2 := by
        rw [Subgroup.card_map_of_injective eG.injective, hcardH]
      have hconj_sub : ∃ g : L ≃ₐ[ℚ] L, (Q₀.asIdeal.inertia (L ≃ₐ[ℚ] L)).map (MulAut.conj g) =
        H := by
        have hexI : ∃ x ∈ (Q₀.asIdeal.inertia (L ≃ₐ[ℚ] L)).map eG.toMonoidHom, x ≠ 1 := by
          by_contra h; push Not at h
          have hbot : (Q₀.asIdeal.inertia (L ≃ₐ[ℚ] L)).map eG.toMonoidHom = ⊥ :=
            le_bot_iff.mp fun z hz ↦ Subgroup.mem_bot.mpr (h z hz)
          rw [hbot, Subgroup.card_bot] at hI2; norm_num at hI2
        have hexH : ∃ y ∈ H.map eG.toMonoidHom, y ≠ 1 := by
          by_contra h; push Not at h
          have hbot : H.map eG.toMonoidHom = ⊥ :=
            le_bot_iff.mp fun z hz ↦ Subgroup.mem_bot.mpr (h z hz)
          rw [hbot, Subgroup.card_bot] at hH2; norm_num at hH2
        obtain ⟨x, hxI, hx1⟩ := hexI
        obtain ⟨y, hyH, hy1⟩ := hexH
        have hx2 : x ^ 2 = 1 := by
          have : (⟨x, hxI⟩ : (Q₀.asIdeal.inertia (L ≃ₐ[ℚ] L)).map eG.toMonoidHom) ^
              Nat.card ((Q₀.asIdeal.inertia (L ≃ₐ[ℚ] L)).map eG.toMonoidHom) = 1 := by
            rw [Nat.card_eq_fintype_card]; exact pow_card_eq_one
          rw [hI2] at this; exact congrArg Subtype.val this
        have hy2 : y ^ 2 = 1 := by
          have : (⟨y, hyH⟩ : H.map eG.toMonoidHom) ^ Nat.card (H.map eG.toMonoidHom) = 1 := by
            rw [Nat.card_eq_fintype_card]; exact pow_card_eq_one
          rw [hH2] at this; exact congrArg Subtype.val this
        obtain ⟨σ, hσ⟩ := perm3_conj_order_two x y hx1 hx2 hy1 hy2
        refine ⟨eG.symm σ, ?_⟩
        apply Subgroup.map_injective (f := eG.toMonoidHom) eG.injective
        have hmap_l : ((Q₀.asIdeal.inertia (L ≃ₐ[ℚ] L)).map (MulAut.conj (eG.symm σ))).map
            eG.toMonoidHom =
            ((Q₀.asIdeal.inertia (L ≃ₐ[ℚ] L)).map eG.toMonoidHom).map (MulAut.conj σ) := by
          ext z; simp only [Subgroup.mem_map]
          constructor
          · rintro ⟨w, ⟨u, hu, rfl⟩, rfl⟩
            exact ⟨eG u, ⟨u, hu, rfl⟩, by simp [MulAut.conj_apply]⟩
          · rintro ⟨w, ⟨u, hu, rfl⟩, rfl⟩
            exact ⟨eG.symm σ * u * (eG.symm σ)⁻¹, ⟨u, hu, rfl⟩, by simp [MulAut.conj_apply]⟩
        rw [hmap_l]
        apply Subgroup.eq_of_le_of_card_ge
        · intro z hz
          obtain ⟨w, hw, rfl⟩ := Subgroup.mem_map.mp hz
          have hw_cases : w = 1 ∨ w = x := by
            by_contra hwx; push Not at hwx
            have h3 : 3 ≤ Nat.card ((Q₀.asIdeal.inertia (L ≃ₐ[ℚ] L)).map eG.toMonoidHom) := by
              let S := (Q₀.asIdeal.inertia (L ≃ₐ[ℚ] L)).map eG.toMonoidHom
              let _ : Fintype S := Fintype.ofFinite S
              have hc : ({(1 : S), (⟨x, hxI⟩ : S), (⟨w, hw⟩ : S)} : Finset S).card = 3 := by
                rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
                  Finset.card_singleton]
                · exact fun hm ↦ hwx.2 (congrArg Subtype.val (Finset.mem_singleton.mp hm)).symm
                · simp only [Finset.mem_insert, Finset.mem_singleton, Subtype.ext_iff]
                  rintro (hm | hm)
                  · exact hx1 hm.symm
                  · exact hwx.1 hm.symm
              rw [Nat.card_eq_fintype_card]
              exact hc.symm.trans_le (Finset.card_le_univ _)
            omega
          rcases hw_cases with rfl | rfl
          · simp
          · simpa [MulAut.conj_apply, hσ] using hyH
        · rw [hH2]
          exact ((Subgroup.card_map_of_injective (MulAut.conj σ).injective).trans hI2).ge
      obtain ⟨g, hg⟩ := hconj_sub
      let Q₁ : HeightOneSpectrum (𝓞 L) :=
        ⟨g • Q₀.asIdeal, (Ideal.IsPrime.smul_iff g).mpr Q₀.isPrime,
          fun h0 ↦ Q₀.ne_bot (by
            calc Q₀.asIdeal = g⁻¹ • (g • Q₀.asIdeal) := (inv_smul_smul g Q₀.asIdeal).symm
              _ = g⁻¹ • ⊥ := by rw [h0]
              _ = ⊥ := Ideal.smul_bot g⁻¹)⟩
      have hQ₁v : Q₁.under (𝓞 ℚ) = v₀ := by
        refine (HeightOneSpectrum.under_eq_iff_liesOver).mpr ?_
        change (g • Q₀.asIdeal).LiesOver v₀.asIdeal
        have : Q₀.asIdeal.LiesOver v₀.asIdeal := hQ₀l
        infer_instance
      have : Q₁.asIdeal.LiesOver v₀.asIdeal := (HeightOneSpectrum.under_eq_iff_liesOver).mp hQ₁v
      have hQ₁I : Q₁.asIdeal.inertia (L ≃ₐ[ℚ] L) = H := by
        change (g • Q₀.asIdeal).inertia (L ≃ₐ[ℚ] L) = H
        rw [← Ideal.ramificationGroup_zero (g • Q₀.asIdeal),
          Ideal.ramificationGroup_smul g Q₀.asIdeal 0,
          Ideal.ramificationGroup_zero Q₀.asIdeal]
        exact hg
      have hH_le_D : H ≤ MulAction.stabilizer (L ≃ₐ[ℚ] L) Q₁.asIdeal := by
        rw [← hQ₁I]; exact Ideal.inertia_le_stabilizer Q₁.asIdeal
      have hD_eq_H : MulAction.stabilizer (L ≃ₐ[ℚ] L) Q₁.asIdeal = H := by
        have hnorm_in_D : ∀ d ∈ MulAction.stabilizer (L ≃ₐ[ℚ] L) Q₁.asIdeal,
            H.map (MulAut.conj d) = H := by
          intro d hd
          have hdQ : d • Q₁.asIdeal = Q₁.asIdeal := hd
          calc H.map (MulAut.conj d)
              = (Q₁.asIdeal.inertia (L ≃ₐ[ℚ] L)).map (MulAut.conj d) := by rw [hQ₁I]
            _ = (Q₁.asIdeal.ramificationGroup (L ≃ₐ[ℚ] L) 0).map (MulAut.conj d) := by
                rw [Ideal.ramificationGroup_zero Q₁.asIdeal]
            _ = (d • Q₁.asIdeal).ramificationGroup (L ≃ₐ[ℚ] L) 0 :=
                (Ideal.ramificationGroup_smul d Q₁.asIdeal 0).symm
            _ = (d • Q₁.asIdeal).inertia (L ≃ₐ[ℚ] L) :=
                Ideal.ramificationGroup_zero (d • Q₁.asIdeal)
            _ = Q₁.asIdeal.inertia (L ≃ₐ[ℚ] L) := by rw [hdQ]
            _ = H := hQ₁I
        have hD_le_H : MulAction.stabilizer (L ≃ₐ[ℚ] L) Q₁.asIdeal ≤ H := by
          intro d hd
          have hmap := hnorm_in_D d hd
          have hmap_eG : (H.map eG.toMonoidHom).map (MulAut.conj (eG d)) =
              H.map eG.toMonoidHom := by
            ext z; simp only [Subgroup.mem_map]
            constructor
            · rintro ⟨w, ⟨u, hu, rfl⟩, rfl⟩
              have hu' : d * u * d⁻¹ ∈ H := by rw [← hmap]; exact ⟨u, hu, rfl⟩
              exact ⟨d * u * d⁻¹, hu', by simp [MulAut.conj_apply]⟩
            · rintro ⟨u, hu, rfl⟩
              have hu' : d⁻¹ * u * d ∈ H := by
                have hinv : H.map (MulAut.conj d⁻¹) = H := by
                  have h1 := hnorm_in_D d⁻¹ (inv_mem hd)
                  simpa using h1
                rw [← hinv]; exact ⟨u, hu, rfl⟩
              exact ⟨eG (d⁻¹ * u * d), ⟨d⁻¹ * u * d, hu', rfl⟩, by
                simp [MulAut.conj_apply]; group⟩
          have hmem := perm3_normalizer_card_two (H.map eG.toMonoidHom) hH2 (eG d) hmap_eG
          rw [Subgroup.mem_map_equiv] at hmem
          simpa using hmem
        exact le_antisymm hD_le_H hH_le_D
      have hQ₁_stab_card : Nat.card (MulAction.stabilizer (L ≃ₐ[ℚ] L) Q₁.asIdeal) = 2 := by
        rw [hD_eq_H, hcardH]
      have hQ₁_deg : Q₁.asIdeal.inertiaDeg (𝓞 ℚ) = 1 := by
        have hmul :=
          Ideal.card_stabilizer_eq_ramificationIdx_mul_inertiaDeg (R := 𝓞 ℚ) (G := L ≃ₐ[ℚ] L)
            Q₁.asIdeal
        have he := Ideal.card_inertia_eq_ramificationIdx (𝓞 ℚ) (L ≃ₐ[ℚ] L) Q₁.asIdeal
        rw [hQ₁I, hcardH] at he
        rw [hQ₁_stab_card, ← he] at hmul
        omega
      -- Step A: compute multiplicity v₀ (relDiscr (𝓞 ℚ) (𝓞 L))
      have hL_mult : multiplicity v₀.asIdeal (TauCeti.relDiscr (𝓞 ℚ) (𝓞 L)) =
          3 * ∑ᶠ i : ℕ, (Nat.card (Q₁.asIdeal.ramificationGroup (L ≃ₐ[ℚ] L) i) - 1) := by
        rw [multiplicity_relDiscr_galois ℚ L v₀ Q₁ hQ₁v, hQ₁_deg, mul_one]
        have hidx : (MulAction.stabilizer (L ≃ₐ[ℚ] L) Q₁.asIdeal).index = 3 := by
          have hm := Subgroup.card_mul_index (MulAction.stabilizer (L ≃ₐ[ℚ] L) Q₁.asIdeal)
          rw [hQ₁_stab_card, hcardG] at hm
          omega
        rw [hidx]
      -- Step B: L/F is unramified over v₀, so tower gives multiplicity_ℚ(F) * 3 = multiplicity_ℚ(L)
      have hur_LF : ∀ Q : Ideal (𝓞 L), Q.IsPrime → Q.LiesOver v₀.asIdeal →
          Q.inertia (L ≃ₐ[F] L) = ⊥ := by
        intro Q hQp hQl
        have : Q.IsPrime := hQp
        have : Q.LiesOver v₀.asIdeal := hQl
        obtain ⟨τ, hτ⟩ :=
          Q₁.asIdeal.exists_smul_under_eq (G := L ≃ₐ[ℚ] L) v₀.asIdeal (𝓞 L) Q
        have hQeq : Q = τ • Q₁.asIdeal := by
          change Ideal.comap (algebraMap (𝓞 L) (𝓞 L)) (τ • Q₁.asIdeal) = Q at hτ
          rw [Algebra.algebraMap_self, Ideal.comap_id] at hτ; exact hτ.symm
        subst hQeq
        rw [← Subgroup.card_eq_one]
        have hI_card2 : Nat.card ((τ • Q₁.asIdeal).inertia (L ≃ₐ[ℚ] L)) = 2 := by
          rw [show Nat.card ((τ • Q₁.asIdeal).inertia (L ≃ₐ[ℚ] L)) =
              Nat.card (Q₁.asIdeal.inertia (L ≃ₐ[ℚ] L)) from
              Nat.card_congr
                { toFun := fun g ↦ ⟨τ⁻¹ * g.1 * τ, (Ideal.mem_inertia_pointwise_smul_iff).mp g.2⟩
                  invFun := fun g ↦ ⟨τ * g.1 * τ⁻¹,
                    (Ideal.mem_inertia_pointwise_smul_iff).mpr (by simp [mul_assoc, g.2])⟩
                  left_inv := fun g ↦ Subtype.ext (by group)
                  right_inv := fun g ↦ Subtype.ext (by group) },
            hQ₁I, hcardH]
        have hinf : (τ • Q₁.asIdeal).inertia (L ≃ₐ[ℚ] L) ⊓ A₃ = ⊥ := by
          refine Subgroup.card_eq_one.mp ?_
          have hd1 : Nat.card (((τ • Q₁.asIdeal).inertia (L ≃ₐ[ℚ] L) ⊓ A₃ :
              Subgroup (L ≃ₐ[ℚ] L))) ∣ 2 := by
            rw [← hI_card2]
            exact subgroup_card_dvd_of_le inf_le_left
          have hd2 : Nat.card (((τ • Q₁.asIdeal).inertia (L ≃ₐ[ℚ] L) ⊓ A₃ :
              Subgroup (L ≃ₐ[ℚ] L))) ∣ 3 := by
            rw [← hcardA₃]
            exact subgroup_card_dvd_of_le inf_le_right
          exact Nat.dvd_one.mp (Nat.dvd_gcd hd1 hd2)
        have hcard_inf := Ideal.card_inertia_fixedField_eq_card_inf (τ • Q₁.asIdeal) A₃
        rw [hinf, Subgroup.card_bot] at hcard_inf
        exact hcard_inf
      have hLF_unram : ∀ 𝔭 ∈ IsDedekindDomain.primesOverFinset v₀.asIdeal (𝓞 F),
          multiplicity 𝔭 (TauCeti.relDiscr (𝓞 F) (𝓞 L)) = 0 := by
        intro 𝔭 h𝔭
        obtain ⟨Q, hQmax, hQu, h𝔭p, h𝔭lv₀, h𝔭ne0⟩ :=
          exists_prime_over_mem_primesOverFinset (M := L) v₀ h𝔭
        have hQl𝔭 : Q.LiesOver 𝔭 := ⟨hQu.symm⟩
        have hQlv₀ : Q.LiesOver v₀.asIdeal := Ideal.LiesOver.trans Q 𝔭 v₀.asIdeal
        let 𝔭v : HeightOneSpectrum (𝓞 F) := ⟨𝔭, h𝔭p, h𝔭ne0⟩
        let Qv : HeightOneSpectrum (𝓞 L) :=
          ⟨Q, hQmax.isPrime, Ideal.ne_bot_of_liesOver_of_ne_bot 𝔭v.ne_bot Q⟩
        have hQ𝔭 : Qv.under (𝓞 F) = 𝔭v := HeightOneSpectrum.under_eq_iff_liesOver.mpr hQl𝔭
        exact multiplicity_eq_zero_of_galois_inertia_eq_bot F L 𝔭v Qv hQ𝔭
          (hur_LF Q hQmax.isPrime hQlv₀)
      have hnorm_LF : multiplicity v₀.asIdeal
          (Ideal.relNorm (𝓞 ℚ) (TauCeti.relDiscr (𝓞 F) (𝓞 L))) = 0 := by
        rw [multiplicity_relNorm_rat v₀ (relDiscr_ne_bot F L)]
        exact Finset.sum_eq_zero fun 𝔭 h𝔭 ↦ by rw [hLF_unram 𝔭 h𝔭, zero_mul]
      have htower := TauCeti.NumberField.relDiscr_tower ℚ (L := F) (M := L)
      have hv_prime : Prime v₀.asIdeal := Ideal.prime_of_isPrime v₀.ne_bot v₀.isPrime
      have hF_disc0 : TauCeti.relDiscr (𝓞 ℚ) (𝓞 F) ^ 3 ≠ ⊥ :=
        pow_ne_zero _ (relDiscr_ne_bot ℚ F)
      have hLF_norm0 : Ideal.relNorm (𝓞 ℚ) (TauCeti.relDiscr (𝓞 F) (𝓞 L)) ≠ ⊥ := by
        rw [ne_eq, ← Ideal.absNorm_eq_zero_iff, Ideal.absNorm_relNorm]
        exact (absNorm_relDiscr_pos_local F L).ne'
      have htower_mult : multiplicity v₀.asIdeal (TauCeti.relDiscr (𝓞 ℚ) (𝓞 L)) =
          3 * multiplicity v₀.asIdeal (TauCeti.relDiscr (𝓞 ℚ) (𝓞 F)) := by
        rw [htower, hdegLF,
          multiplicity_mul hv_prime (hv_prime.finiteMultiplicity_iff_ne_zero.mpr
            (mul_ne_zero hF_disc0 hLF_norm0)),
          hnorm_LF, add_zero, multiplicity_pow hv_prime]
      have hRHS : multiplicity v₀.asIdeal (TauCeti.relDiscr (𝓞 ℚ) (𝓞 F)) =
          ∑ᶠ i : ℕ, (Nat.card (Q₁.asIdeal.ramificationGroup (L ≃ₐ[ℚ] L) i) - 1) := by
        omega
      -- Step C: compute LHS via P₁ = Q₁ ∩ 𝓞 K₁ and unramifiedness of P ≠ P₁
      let P₁ : HeightOneSpectrum (𝓞 K₁) := Q₁.under (𝓞 K₁)
      let P₁ideal : Ideal (𝓞 K₁) := P₁.asIdeal
      have hP₁mem : P₁ideal ∈ IsDedekindDomain.primesOverFinset v₀.asIdeal (𝓞 K₁) := by
        rw [IsDedekindDomain.mem_primesOverFinset_iff v₀.ne_bot (𝓞 K₁)]
        refine ⟨P₁.isPrime, ⟨?_⟩⟩
        change v₀.asIdeal = (Q₁.asIdeal.under (𝓞 K₁)).under (𝓞 ℚ)
        rw [show (Q₁.asIdeal.under (𝓞 K₁)).under (𝓞 ℚ) = Q₁.asIdeal.under (𝓞 ℚ) from rfl]
        exact ((HeightOneSpectrum.under_eq_iff_liesOver).mp hQ₁v).over
      have hP₁_deg : P₁.asIdeal.inertiaDeg (𝓞 ℚ) = 1 := by
        have hmul := Ideal.ramificationIdx_mul_inertiaDeg_under_fixedField_eq_relIndex
          Q₁.asIdeal H
        rw [hD_eq_H, Subgroup.relIndex_self] at hmul
        exact Nat.eq_one_of_mul_eq_one_left hmul
      have hQ₁P₁ : Q₁.under (𝓞 K₁) = P₁ := rfl
      have hQ₁_stab_K₁ : MulAction.stabilizer (L ≃ₐ[K₁] L) Q₁.asIdeal = ⊤ := by
        have hcard_K₁ : Nat.card (L ≃ₐ[K₁] L) = 2 := by
          rw [IsGalois.card_aut_eq_finrank]; exact hdegLK₁
        have hcard_stab : Nat.card (MulAction.stabilizer (L ≃ₐ[K₁] L) Q₁.asIdeal) = 2 := by
          rw [Ideal.card_stabilizer_fixedField_eq_card_inf, hD_eq_H, inf_idem, hcardH]
        exact Subgroup.eq_top_of_card_eq _ (hcard_stab.trans hcard_K₁.symm)
      have hQ₁_deg_K₁ : Q₁.asIdeal.inertiaDeg (𝓞 K₁) = 1 := by
        have hmul := Ideal.card_stabilizer_eq_ramificationIdx_mul_inertiaDeg (R := 𝓞 K₁)
          (G := L ≃ₐ[K₁] L) Q₁.asIdeal
        have he := Ideal.card_inertia_eq_ramificationIdx (𝓞 K₁) (L ≃ₐ[K₁] L) Q₁.asIdeal
        have hIe : Nat.card (Q₁.asIdeal.inertia (L ≃ₐ[K₁] L)) = 2 := by
          rw [Ideal.card_inertia_fixedField_eq_card_inf, hQ₁I, inf_idem, hcardH]
        rw [hIe] at he
        rw [hQ₁_stab_K₁, Subgroup.card_top, IsGalois.card_aut_eq_finrank, hdegLK₁, ← he] at hmul
        omega
      have hP₁_mult : multiplicity P₁.asIdeal (TauCeti.relDiscr (𝓞 K₁) (𝓞 L)) =
          ∑ᶠ i : ℕ, (Nat.card (Q₁.asIdeal.ramificationGroup (L ≃ₐ[ℚ] L) i) - 1) := by
        rw [multiplicity_relDiscr_galois K₁ L P₁ Q₁ hQ₁P₁, hQ₁_stab_K₁, Subgroup.index_top,
          hQ₁_deg_K₁, one_mul, one_mul]
        refine finsum_congr fun i ↦ ?_
        rw [card_ramificationGroup_fixedField_eq H Q₁.asIdeal (le_of_eq hQ₁I) i]
      have hother_mult : ∀ P ∈ IsDedekindDomain.primesOverFinset v₀.asIdeal (𝓞 K₁),
          P ≠ P₁ideal → multiplicity P (TauCeti.relDiscr (𝓞 K₁) (𝓞 L)) = 0 := by
        intro P hP hPne
        obtain ⟨Q, hQmax, hQu, hPp, hPlv₀, hPne0⟩ :=
          exists_prime_over_mem_primesOverFinset (M := L) v₀ hP
        have : P.IsPrime := hPp
        have hQlP : Q.LiesOver P := ⟨hQu.symm⟩
        have : Q.LiesOver v₀.asIdeal := Ideal.LiesOver.trans Q P v₀.asIdeal
        obtain ⟨σ, hσ⟩ :=
          Q₁.asIdeal.exists_smul_under_eq (G := L ≃ₐ[ℚ] L) v₀.asIdeal (𝓞 L) Q
        have hQeq : Q = σ • Q₁.asIdeal := by
          change Ideal.comap (algebraMap (𝓞 L) (𝓞 L)) (σ • Q₁.asIdeal) = Q at hσ
          rw [Algebra.algebraMap_self, Ideal.comap_id] at hσ; exact hσ.symm
        have hσH : σ ∉ H := by
          intro hσmem
          have hσD : σ ∈ MulAction.stabilizer (L ≃ₐ[ℚ] L) Q₁.asIdeal := hD_eq_H ▸ hσmem
          have hQ_eq : Q = Q₁.asIdeal := hQeq.trans hσD
          have hP_eq : P = P₁ideal := by
            change P = Q₁.asIdeal.under (𝓞 K₁)
            rw [← hQ_eq]
            exact hQu.symm
          exact hPne hP_eq
        have hI_conj_ne : H.map (MulAut.conj σ) ≠ H := fun hmap ↦ by
          have hmap_eG : (H.map eG.toMonoidHom).map (MulAut.conj (eG σ)) =
              H.map eG.toMonoidHom := by
            ext z; simp only [Subgroup.mem_map]
            constructor
            · rintro ⟨w, ⟨u, hu, rfl⟩, rfl⟩
              have hu' : σ * u * σ⁻¹ ∈ H := by rw [← hmap]; exact ⟨u, hu, rfl⟩
              exact ⟨σ * u * σ⁻¹, hu', by simp [MulAut.conj_apply]⟩
            · rintro ⟨u, hu, rfl⟩
              have hu' : σ⁻¹ * u * σ ∈ H := by
                have hinv : H.map (MulAut.conj σ⁻¹) = H := by
                  ext y; simp only [Subgroup.mem_map]
                  constructor
                  · rintro ⟨t, ht, rfl⟩
                    have : t ∈ H.map (MulAut.conj σ) := hmap.symm ▸ ht
                    obtain ⟨s, hs, hst⟩ := Subgroup.mem_map.mp this
                    rw [← hst]
                    convert hs using 1
                    simp [MulAut.conj_apply]; group
                  · intro hy
                    have : σ * y * σ⁻¹ ∈ H := by rw [← hmap]; exact ⟨y, hy, rfl⟩
                    exact ⟨σ * y * σ⁻¹, this, by simp; group⟩
                rw [← hinv]; exact ⟨u, hu, rfl⟩
              exact ⟨eG (σ⁻¹ * u * σ), ⟨σ⁻¹ * u * σ, hu', rfl⟩, by
                simp [MulAut.conj_apply]; group⟩
          have hmem := perm3_normalizer_card_two (H.map eG.toMonoidHom) hH2 (eG σ) hmap_eG
          rw [Subgroup.mem_map_equiv] at hmem
          exact hσH (by simpa using hmem)
        have hI_inf : Q.inertia (L ≃ₐ[ℚ] L) ⊓ H = ⊥ := by
          let M : Subgroup (L ≃ₐ[ℚ] L) :=
            H.map (MulAut.conj σ : (L ≃ₐ[ℚ] L) →* (L ≃ₐ[ℚ] L))
          have hQI : Q.inertia (L ≃ₐ[ℚ] L) = M := by
            rw [hQeq, ← Ideal.ramificationGroup_zero (σ • Q₁.asIdeal),
              Ideal.ramificationGroup_smul σ Q₁.asIdeal 0,
              Ideal.ramificationGroup_zero Q₁.asIdeal, hQ₁I]
          rw [hQI]
          have hcard_conj : Nat.card M = 2 := by
            rw [← hcardH]
            exact Nat.card_congr
              { toFun := fun ⟨x, hx⟩ ↦ ⟨σ⁻¹ * x * σ, by
                  obtain ⟨y, hy, rfl⟩ := Subgroup.mem_map.mp hx
                  convert hy using 1
                  simp [MulAut.conj_apply]
                  group⟩
                invFun := fun ⟨y, hy⟩ ↦ ⟨MulAut.conj σ y, ⟨y, hy, rfl⟩⟩
                left_inv := fun ⟨x, _⟩ ↦ Subtype.ext (by simp [MulAut.conj_apply]; group)
                right_inv := fun ⟨y, _⟩ ↦ Subtype.ext (by simp [MulAut.conj_apply]; group) }
          have hd1 : Nat.card ((M ⊓ H : Subgroup (L ≃ₐ[ℚ] L))) ∣ 2 := by
            rw [← hcard_conj]
            exact subgroup_card_dvd_of_le inf_le_left
          have hle1 : Nat.card ((M ⊓ H : Subgroup (L ≃ₐ[ℚ] L))) = 1 ∨
              Nat.card ((M ⊓ H : Subgroup (L ≃ₐ[ℚ] L))) = 2 := by
            have := Nat.le_of_dvd (by norm_num) hd1
            have := Nat.card_pos (α := (M ⊓ H : Subgroup (L ≃ₐ[ℚ] L)))
            omega
          rcases hle1 with h1' | h2'
          · exact Subgroup.card_eq_one.mp h1'
          · exfalso
            have hle_left : M ⊓ H ≤ M := inf_le_left
            have hle_right : M ⊓ H ≤ H := inf_le_right
            have he1 := Subgroup.eq_of_le_of_card_ge hle_left (by rw [hcard_conj]; exact h2'.ge)
            have he2 := Subgroup.eq_of_le_of_card_ge hle_right (by rw [hcardH]; exact h2'.ge)
            exact hI_conj_ne (by change M = H; exact he1.symm.trans he2)
        have hIK₁ : Q.inertia (L ≃ₐ[K₁] L) = ⊥ := by
          rw [← Subgroup.card_eq_one, Ideal.card_inertia_fixedField_eq_card_inf, hI_inf,
            Subgroup.card_bot]
        let Pv : HeightOneSpectrum (𝓞 K₁) := ⟨P, hPp, hPne0⟩
        let Qv : HeightOneSpectrum (𝓞 L) :=
          ⟨Q, hQmax.isPrime, Ideal.ne_bot_of_liesOver_of_ne_bot Pv.ne_bot Q⟩
        have hQP : Qv.under (𝓞 K₁) = Pv := HeightOneSpectrum.under_eq_iff_liesOver.mpr hQlP
        exact multiplicity_eq_zero_of_galois_inertia_eq_bot K₁ L Pv Qv hQP hIK₁
      rw [Finset.sum_eq_single P₁ideal
          (fun P hP hPne ↦ by rw [hother_mult P hP hPne, zero_mul])
          (fun hnot ↦ absurd hP₁mem hnot),
        show P₁ideal = P₁.asIdeal from rfl, hP₁_mult, hP₁_deg, mul_one, hRHS]
    · -- Case |I| = 3: I = A₃, so F/ℚ unramified AND L/K₁ unramified over v₀!
      have hI_eG : Nat.card ((Q₀.asIdeal.inertia (L ≃ₐ[ℚ] L)).map eG.toMonoidHom) = 3 := by
        rw [Subgroup.card_map_of_injective eG.injective, h3]
      have hA₃_map : ∀ σ : Equiv.Perm (Fin 3),
          σ ∈ A₃.map eG.toMonoidHom ↔ Equiv.Perm.sign σ = 1 := by
        intro σ
        rw [Subgroup.mem_map_equiv]
        simpa using hA₃_mem (eG.symm σ)
      have hIA₃ : Q₀.asIdeal.inertia (L ≃ₐ[ℚ] L) = A₃ := by
        apply Subgroup.map_injective (f := eG.toMonoidHom) eG.injective
        exact perm3_card_three_eq_alt _ _ hI_eG hA₃_map
      have hQ_inertia_all : ∀ Q : Ideal (𝓞 L), Q.IsPrime → Q.LiesOver v₀.asIdeal →
          Q.inertia (L ≃ₐ[ℚ] L) = A₃ := by
        intro Q hQp hQl
        have : Q.IsPrime := hQp
        have : Q.LiesOver v₀.asIdeal := hQl
        obtain ⟨τ, hτ⟩ :=
          Q₀.asIdeal.exists_smul_under_eq (G := L ≃ₐ[ℚ] L) v₀.asIdeal (𝓞 L) Q
        have hQeq : Q = τ • Q₀.asIdeal := by
          change Ideal.comap (algebraMap (𝓞 L) (𝓞 L)) (τ • Q₀.asIdeal) = Q at hτ
          rw [Algebra.algebraMap_self, Ideal.comap_id] at hτ; exact hτ.symm
        rw [hQeq, ← Ideal.ramificationGroup_zero (τ • Q₀.asIdeal),
          Ideal.ramificationGroup_smul τ Q₀.asIdeal 0,
          Ideal.ramificationGroup_zero Q₀.asIdeal, hIA₃]
        ext x
        simp only [Subgroup.mem_map]
        exact ⟨fun ⟨y, hy, heq⟩ ↦ heq ▸ hA₃_norm.conj_mem y hy τ,
          fun hx ↦ ⟨τ⁻¹ * x * τ, by simpa using hA₃_norm.conj_mem x hx τ⁻¹,
            by simp [MulAut.conj_apply]; group⟩⟩
      have hLHS : ∑ P ∈ IsDedekindDomain.primesOverFinset v₀.asIdeal (𝓞 K₁),
          multiplicity P (TauCeti.relDiscr (𝓞 K₁) (𝓞 L)) * P.inertiaDeg (𝓞 ℚ) = 0 := by
        refine Finset.sum_eq_zero fun P hP ↦ ?_
        obtain ⟨Q, hQmax, hQu, hPp, hPlv₀, hPne0⟩ :=
          exists_prime_over_mem_primesOverFinset (M := L) v₀ hP
        have : P.IsPrime := hPp
        have hQlP : Q.LiesOver P := ⟨hQu.symm⟩
        have hQlv₀ : Q.LiesOver v₀.asIdeal := Ideal.LiesOver.trans Q P v₀.asIdeal
        have hQIA₃ := hQ_inertia_all Q hQmax.isPrime hQlv₀
        have hIK₁ : Q.inertia (L ≃ₐ[K₁] L) = ⊥ := by
          rw [← Subgroup.card_eq_one, Ideal.card_inertia_fixedField_eq_card_inf, hQIA₃]
          have hd1 : Nat.card ((A₃ ⊓ H : Subgroup (L ≃ₐ[ℚ] L))) ∣ 3 := by
            rw [← hcardA₃]; exact subgroup_card_dvd_of_le inf_le_left
          have hd2 : Nat.card ((A₃ ⊓ H : Subgroup (L ≃ₐ[ℚ] L))) ∣ 2 := by
            rw [← hcardH]; exact subgroup_card_dvd_of_le inf_le_right
          exact Nat.dvd_one.mp (Nat.dvd_gcd hd1 hd2)
        let Pv : HeightOneSpectrum (𝓞 K₁) := ⟨P, hPp, hPne0⟩
        let Qv : HeightOneSpectrum (𝓞 L) :=
          ⟨Q, hQmax.isPrime, Ideal.ne_bot_of_liesOver_of_ne_bot Pv.ne_bot Q⟩
        have hQP : Qv.under (𝓞 K₁) = Pv := HeightOneSpectrum.under_eq_iff_liesOver.mpr hQlP
        have hmult0 : multiplicity P (TauCeti.relDiscr (𝓞 K₁) (𝓞 L)) = 0 :=
          multiplicity_eq_zero_of_galois_inertia_eq_bot K₁ L Pv Qv hQP hIK₁
        rw [hmult0, zero_mul]
      have hRHS : multiplicity v₀.asIdeal (TauCeti.relDiscr (𝓞 ℚ) (𝓞 F)) = 0 := by
        let 𝔭v : HeightOneSpectrum (𝓞 F) := Q₀.under (𝓞 F)
        have h𝔭v : 𝔭v.under (𝓞 ℚ) = v₀ := heightOneSpectrum_under_fixedField_rat v₀ Q₀ hQ₀v
        have he_𝔭 : 𝔭v.asIdeal.ramificationIdx (𝓞 ℚ) = 1 := by
          change (Q₀.asIdeal.under (𝓞 F)).ramificationIdx (𝓞 ℚ) = 1
          rw [Ideal.ramificationIdx_under_fixedField_eq_relIndex Q₀.asIdeal A₃, hIA₃,
            Subgroup.relIndex_self]
        have hI𝔭 : 𝔭v.asIdeal.inertia (F ≃ₐ[ℚ] F) = ⊥ := by
          rw [← Subgroup.card_eq_one,
            Ideal.card_inertia_eq_ramificationIdx (𝓞 ℚ) (F ≃ₐ[ℚ] F) 𝔭v.asIdeal, he_𝔭]
        exact multiplicity_eq_zero_of_galois_inertia_eq_bot ℚ F v₀ 𝔭v h𝔭v hI𝔭
      rw [hLHS, hRHS]
    · -- Case |I| = 6: forces p = 3, both F/ℚ and L/K₁ are tamely ramified of e = 2, f = 1
      exact cubicClosure_local_case_six eG A₃ H hcardG hcardA₃ hcardH hA₃_norm v₀ Q₀ hQ₀v h6
  calc Ideal.absNorm (TauCeti.relDiscr (𝓞 K₁) (𝓞 L))
      = Ideal.absNorm (Ideal.relNorm (𝓞 ℚ) (TauCeti.relDiscr (𝓞 K₁) (𝓞 L))) := by
        rw [Ideal.absNorm_relNorm]
    _ = Ideal.absNorm (TauCeti.relDiscr (𝓞 ℚ) (𝓞 F)) := by rw [heq]
    _ = (NumberField.discr F).natAbs := absNorm_relDiscr_rat F

/-- In an `S₃` Galois closure `L / ℚ` with quadratic subfield `F = L^{A₃}` and cubic subfield
`K₁ = L^H`, the global discriminant norm of `K₁` equals `|discr F| * N(𝔣)`, where
`ψ = primitiveArtinCharacter F L ψ₀` has conductor `𝔣`. -/
theorem absNorm_discr_cubic_eq_discrField_mul_absNorm_conductor
    {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
    (eG : (L ≃ₐ[ℚ] L) ≃* Equiv.Perm (Fin 3))
    (A₃ H : Subgroup (L ≃ₐ[ℚ] L))
    (hcardG : Nat.card (L ≃ₐ[ℚ] L) = 6)
    (hcardA₃ : Nat.card A₃ = 3)
    (hcardH : Nat.card H = 2)
    (hA₃_mem : ∀ g : L ≃ₐ[ℚ] L, g ∈ A₃ ↔ Equiv.Perm.sign (eG g) = 1)
    (hA₃_norm : A₃.Normal)
    [IsAbelianGalois (IntermediateField.fixedField A₃) L]
    (ψ₀ : (L ≃ₐ[IntermediateField.fixedField A₃] L) →* ℂˣ)
    (hψ₀_inj : Function.Injective ψ₀) (hψ₀_cube : ψ₀ ^ 3 = 1) :
    let F := IntermediateField.fixedField A₃
    let K₁ := IntermediateField.fixedField H
    let ψ := TauCeti.ClassFieldTheory.primitiveArtinCharacter F L ψ₀
    (NumberField.discr K₁).natAbs =
      (NumberField.discr F).natAbs * Ideal.absNorm ψ.conductor.finitePart := by
  classical
  intro F K₁ ψ
  have hLF_deg : Module.finrank F L = 3 := by
    rw [IntermediateField.finrank_fixedField_eq_card, hcardA₃]
  have hLK₁_deg : Module.finrank K₁ L = 2 := by
    rw [IntermediateField.finrank_fixedField_eq_card, hcardH]
  have hcard_GF : Nat.card (L ≃ₐ[F] L) = 3 := by
    rw [IsGalois.card_aut_eq_finrank]; exact hLF_deg
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have : IsCyclic (L ≃ₐ[F] L) := isCyclic_of_prime_card hcard_GF
  let _ : CommGroup (L ≃ₐ[F] L) := IsCyclic.commGroup
  have hexp : Monoid.exponent (L ≃ₐ[F] L) ∣ 3 := by
    rw [Monoid.exponent_dvd_iff_forall_pow_eq_one]
    intro g
    have := pow_natCard_eq_one g
    rwa [hcard_GF] at this
  have : NeZero (Monoid.exponent (L ≃ₐ[F] L)) :=
    ⟨fun h0 ↦ by rw [h0, zero_dvd_iff] at hexp; norm_num at hexp⟩
  have hnat_chars : Nat.card ((L ≃ₐ[F] L) →* ℂˣ) = 3 := by
    rw [CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity, hcard_GF]
  have hfin_chars : Finite ((L ≃ₐ[F] L) →* ℂˣ) :=
    Nat.finite_of_card_ne_zero (by omega)
  let _ : Fintype ((L ≃ₐ[F] L) →* ℂˣ) := Fintype.ofFinite _
  have hcard_chars : Fintype.card ((L ≃ₐ[F] L) →* ℂˣ) = 3 := by
    rwa [← Nat.card_eq_fintype_card]
  have hψ₀_ne1 : ψ₀ ≠ 1 := by
    intro h1
    have htriv : ∀ g : L ≃ₐ[F] L, g = 1 := fun g ↦ hψ₀_inj (by rw [h1]; simp)
    have hbot : (⊤ : Subgroup (L ≃ₐ[F] L)) = ⊥ :=
      le_bot_iff.mp fun g _ ↦ Subgroup.mem_bot.mpr (htriv g)
    have : Nat.card (L ≃ₐ[F] L) = 1 := by
      rw [← Subgroup.card_top, hbot, Subgroup.card_bot]
    omega
  have hψ₀_ne_inv : ψ₀ ≠ ψ₀⁻¹ := by
    intro hinv
    have hsq : ψ₀ ^ 2 = 1 := by
      ext g
      have h1 : (ψ₀ ^ 2) g = ψ₀ g * ψ₀ g := by simp [sq]
      have h2 : ψ₀ g * ψ₀ g = ψ₀ g * ψ₀⁻¹ g := by rw [← hinv]
      simp [h1.trans h2]
    have h1 : ψ₀ = 1 := by
      have hpow : ψ₀ ^ 3 = ψ₀ ^ 2 * ψ₀ := pow_succ _ 2
      rw [hψ₀_cube, hsq] at hpow
      ext g
      have hg := congrArg (fun φ : (L ≃ₐ[F] L) →* ℂˣ ↦ φ g) hpow
      simpa using hg.symm
    exact hψ₀_ne1 h1
  have hinv_ne1 : ψ₀⁻¹ ≠ 1 := fun h ↦ hψ₀_ne1 (by
    ext g
    have hg := congrArg (fun φ : (L ≃ₐ[F] L) →* ℂˣ ↦ φ g) h
    simpa using hg)
  have huniv : (Finset.univ : Finset ((L ≃ₐ[F] L) →* ℂˣ)) = {1, ψ₀, ψ₀⁻¹} := by
    refine (Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (le_of_eq ?_)).symm
    rw [Finset.card_univ, hcard_chars, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_singleton]
    · exact Finset.notMem_singleton.mpr hψ₀_ne_inv
    · simp only [Finset.mem_insert, Finset.mem_singleton]
      rintro (h | h)
      · exact hψ₀_ne1 h.symm
      · exact hinv_ne1 h.symm
  have hinv_inj : Function.Injective ψ₀⁻¹ := by
    intro a b hab
    exact hψ₀_inj (inv_injective hab)
  have hrelF : TauCeti.relDiscr (𝓞 F) (𝓞 L) = ψ.conductor.finitePart ^ 2 := by
    rw [TauCeti.ClassFieldTheory.relDiscr_eq_prod_finiteConductor_artinHeckeCharacter, huniv,
      Finset.prod_insert (by
        simp only [Finset.mem_insert, Finset.mem_singleton]
        rintro (h | h)
        · exact hψ₀_ne1 h.symm
        · exact hinv_ne1 h.symm),
      Finset.prod_pair hψ₀_ne_inv]
    have hc1 : (TauCeti.ClassFieldTheory.artinHeckeCharacter F L 1).finiteConductor = 1 := by
      rw [TauCeti.ClassFieldTheory.finiteConductor_artinHeckeCharacter, MonoidHom.ker_one,
        TauCeti.ClassFieldTheory.abelianConductor_fixedField_top,
        TauCeti.GlobalNumberFields.Modulus.one_finitePart, Ideal.one_eq_top]
    have hc2 : (TauCeti.ClassFieldTheory.artinHeckeCharacter F L ψ₀).finiteConductor =
        ψ.conductor.finitePart := by
      rw [TauCeti.ClassFieldTheory.finiteConductor_artinHeckeCharacter,
        (MonoidHom.ker_eq_bot_iff ψ₀).mpr hψ₀_inj,
        TauCeti.ClassFieldTheory.abelianConductor_fixedField_bot,
        TauCeti.ClassFieldTheory.conductor_primitiveArtinCharacter_of_injective hψ₀_inj]
    have hc3 : (TauCeti.ClassFieldTheory.artinHeckeCharacter F L ψ₀⁻¹).finiteConductor =
        ψ.conductor.finitePart := by
      rw [TauCeti.ClassFieldTheory.finiteConductor_artinHeckeCharacter,
        (MonoidHom.ker_eq_bot_iff ψ₀⁻¹).mpr hinv_inj,
        TauCeti.ClassFieldTheory.abelianConductor_fixedField_bot,
        TauCeti.ClassFieldTheory.conductor_primitiveArtinCharacter_of_injective hψ₀_inj]
    rw [hc1, one_mul, hc2, hc3, sq]
  have htwF := absNorm_relDiscr_tower_local ℚ F L
  have htwK := absNorm_relDiscr_tower_local ℚ K₁ L
  rw [absNorm_relDiscr_rat L, absNorm_relDiscr_rat F, hrelF, map_pow Ideal.absNorm,
    hLF_deg] at htwF
  rw [absNorm_relDiscr_rat L, absNorm_relDiscr_rat K₁,
    absNorm_relDiscr_cubicClosure_eq_absNorm_discr eG A₃ H hcardG hcardA₃ hcardH hA₃_mem hA₃_norm,
    hLK₁_deg] at htwK
  have hdiscrF_pos : 0 < (NumberField.discr F).natAbs :=
    Int.natAbs_pos.mpr (NumberField.discr_ne_zero F)
  have hsq : (NumberField.discr K₁).natAbs ^ 2 =
      ((NumberField.discr F).natAbs * Ideal.absNorm ψ.conductor.finitePart) ^ 2 := by
    have hmul : (NumberField.discr K₁).natAbs ^ 2 * (NumberField.discr F).natAbs =
        ((NumberField.discr F).natAbs * Ideal.absNorm ψ.conductor.finitePart) ^ 2 *
          (NumberField.discr F).natAbs := by
      calc (NumberField.discr K₁).natAbs ^ 2 * (NumberField.discr F).natAbs
          = (NumberField.discr L).natAbs := by rw [htwK, mul_comm]
        _ = (NumberField.discr F).natAbs ^ 3 * Ideal.absNorm ψ.conductor.finitePart ^ 2 := by
            rw [htwF, mul_comm]
        _ = ((NumberField.discr F).natAbs * Ideal.absNorm ψ.conductor.finitePart) ^ 2 *
              (NumberField.discr F).natAbs := by ring
    exact Nat.eq_of_mul_eq_mul_right hdiscrF_pos hmul
  exact Nat.pow_left_injective (by norm_num) hsq

end ClosureDiscriminant

end PaperLib.NumberField

