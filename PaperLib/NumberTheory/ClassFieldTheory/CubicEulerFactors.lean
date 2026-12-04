/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.ClassFieldHecke.ArtinLFunction
public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
public import TauCeti.FieldTheory.Galois.Abelian.Basic
public import TauCeti.NumberTheory.LFunctions.Hecke.Primitive
public import TauCeti.NumberTheory.NumberField.ResidueDegree

import TauCeti.NumberTheory.Chebotarev.RamifiedPrimes
import TauCeti.NumberTheory.ClassFieldTheory.Global.AdmissibleModulus.Ramification
import TauCeti.NumberTheory.ClassFieldTheory.Global.AdmissibleModulus.Reciprocity
import TauCeti.NumberTheory.NumberField.ArtinSymbol
import TauCeti.NumberTheory.NumberField.FixedField
import TauCeti.NumberTheory.NumberField.Frobenius
import TauCeti.NumberTheory.NumberField.Frobenius.DecompositionGroup
import TauCeti.NumberTheory.NumberField.Frobenius.FixedField.Inertia
import TauCeti.NumberTheory.NumberField.Frobenius.Restriction
import TauCeti.NumberTheory.NumberField.Frobenius.Tower
import TauCeti.NumberTheory.NumberField.Ideal.IntegersRat
import TauCeti.NumberTheory.NumberField.PlacesOver.Galois
import TauCeti.NumberTheory.NumberField.PlacesOver.Ramification
import TauCeti.NumberTheory.NumberField.PrimeIdeal
import TauCeti.NumberTheory.NumberField.RamifiedPrimes
import TauCeti.NumberTheory.RamificationInertia.DoubleCoset.Invariant.DecompositionOrbits
import TauCeti.NumberTheory.RamificationInertia.Unramified
import TauCeti.RingTheory.Ideal.PrimesOver

/-!
# Local Euler Factor and Ramification Match for S₃ Extensions

Given an `S₃` Galois extension `L / ℚ`, an index-`3` quadratic fixed field `F = L^{A₃}`, a
cubic fixed field `K₁ = L^H` (for an order-`2` subgroup `H`), and a faithful cubic character `ψ₀`
of `Gal(L / F)` inducing the primitive ray-class character `ψ`, this module proves the local Euler
factor identity `Z_{K₁, p}(s) = (1 - p^{-s})⁻¹ L_p(ψ, s)` together with the dichotomy at every
rational prime `p`: either all primes of `F` above `p` lie outside `ψ.conductor.support` and
`ψ.toMultiplicativeIdealWeight (p 𝓞_F) = 1`, or all primes of `F` above `p` divide
`ψ.conductor.finitePart`.

## Main results

* `PaperLib.NumberField.ratPrime_absNorm_eq`: absolute norm of a nonzero prime ideal of `𝓞 ℚ`.
* `PaperLib.NumberField.local_eulerFactor_and_ramification_at_ratPrime`: prime-by-prime local
  Euler-factor identity and conductor support dichotomy.

## References

* E. Hecke (1927), *Zur Theorie der elliptischen Modulfunktionen*, Math. Ann. 97, 210–242.
* T. Miyake (1989), *Modular Forms*, Springer, §4.8.
-/

public noncomputable section

open NumberField
open TauCeti.GlobalNumberFields (RayClassCharacter)
open scoped IntermediateField NumberField Pointwise

namespace PaperLib.NumberField

private lemma perm3_pow_cases (σ : Equiv.Perm (Fin 3)) :
    σ = 1 ∨ (σ ≠ 1 ∧ σ ^ 2 = 1) ∨ (σ ≠ 1 ∧ σ ^ 3 = 1) := by revert σ; decide

private lemma perm3_sign_eq_neg_one_of_sq_eq_one (σ : Equiv.Perm (Fin 3))
    (hne : σ ≠ 1) (h2 : σ ^ 2 = 1) : Equiv.Perm.sign σ = -1 := by revert σ hne h2; decide

private lemma perm3_sign_eq_one_of_cube_eq_one (σ : Equiv.Perm (Fin 3))
    (h3 : σ ^ 3 = 1) : Equiv.Perm.sign σ = 1 := by revert σ h3; decide

private lemma perm3_conj_eq_inv (σ τ : Equiv.Perm (Fin 3))
    (hσ : Equiv.Perm.sign σ = 1) (hτ : Equiv.Perm.sign τ = -1) :
    τ * σ * τ⁻¹ = σ⁻¹ := by revert σ τ hσ hτ; decide

private lemma perm3_eq_one_or_eq_of_conj_eq (i d : Equiv.Perm (Fin 3))
    (hi : i ≠ 1) (hi2 : i ^ 2 = 1) (hconj : d * i * d⁻¹ = i) : d = 1 ∨ d = i := by
  have hall : ∀ i d : Equiv.Perm (Fin 3),
      (!(i != 1 && i ^ 2 == 1 && d * i * d⁻¹ == i) || (d == 1 || d == i)) = true := by decide
  simpa [hi, hi2, hconj] using hall i d

private lemma perm3_exists_conj_involution (h σ : Equiv.Perm (Fin 3))
    (hh : h ≠ 1) (hh2 : h ^ 2 = 1) (hσ : σ ≠ 1) (hσ2 : σ ^ 2 = 1) :
    ∃ τ : Equiv.Perm (Fin 3), τ * h * τ⁻¹ = σ := by revert h σ hh hh2 hσ hσ2; decide

private lemma perm3_conj_involution_unique (h τ₁ τ₂ : Equiv.Perm (Fin 3))
    (hh : h ≠ 1) (hh2 : h ^ 2 = 1) (heq : τ₁ * h * τ₁⁻¹ = τ₂ * h * τ₂⁻¹) :
    τ₂⁻¹ * τ₁ = 1 ∨ τ₂⁻¹ * τ₁ = h := by
  have hall : ∀ h τ₁ τ₂ : Equiv.Perm (Fin 3),
      (!(h != 1 && h ^ 2 == 1 && τ₁ * h * τ₁⁻¹ == τ₂ * h * τ₂⁻¹) ||
        (τ₂⁻¹ * τ₁ == 1 || τ₂⁻¹ * τ₁ == h)) = true := by decide
  simpa [hh, hh2, heq] using hall h τ₁ τ₂

private lemma subgroup_card_eq_two_iff_mem {G : Type*} [Group G] (K : Subgroup G)
    (hcard : Nat.card K = 2) :
    ∃ x ∈ K, x ≠ 1 ∧ x ^ 2 = 1 ∧ ∀ y : G, y ∈ K ↔ y = 1 ∨ y = x := by
  classical
  have _ : Finite K := Nat.finite_of_card_ne_zero (by omega)
  let _ : Fintype K := Fintype.ofFinite K
  have hfc : Fintype.card K = 2 := by rw [← Nat.card_eq_fintype_card, hcard]
  obtain ⟨⟨x, hx⟩, hne⟩ := Fintype.exists_ne_of_one_lt_card (by omega : 1 < Fintype.card K) (1 : K)
  have hx2 : x ^ 2 = 1 := congrArg Subtype.val (hcard ▸ pow_card_eq_one' : (⟨x, hx⟩ : K) ^ 2 = 1)
  refine ⟨x, hx, fun h0 ↦ hne (Subtype.ext h0), hx2,
    fun y ↦ ⟨fun hy ↦ ?_, fun h ↦ h.elim (· ▸ K.one_mem) (· ▸ hx)⟩⟩
  have hset : (Finset.univ : Finset K) = {1, ⟨x, hx⟩} := (Finset.eq_of_subset_of_card_le
    (Finset.subset_univ _) (by rw [Finset.card_univ, hfc, Finset.card_pair hne.symm])).symm
  simpa [Subtype.ext_iff] using show (⟨y, hy⟩ : K) ∈ ({1, ⟨x, hx⟩} : Finset K) from
    hset ▸ Finset.mem_univ _

private lemma fintype_card_quotient_eq {G : Type*} [Group G] (H : Subgroup G)
    [Fintype (G ⧸ H)] {n m k : ℕ} (hn : Nat.card G = n) (hm : Nat.card H = m)
    (hkm : m * k = n) (hm_pos : 0 < m) : Fintype.card (G ⧸ H) = k := by
  have hmul := Subgroup.card_eq_card_quotient_mul_card_subgroup H
  rw [hn, hm, Nat.card_eq_fintype_card (α := G ⧸ H), mul_comm, ← hkm] at hmul
  exact Nat.eq_of_mul_eq_mul_left hm_pos hmul.symm

private lemma inf_eq_bot_of_card_three_two {G : Type*} [Group G] (A B : Subgroup G)
    (hA : Nat.card A = 3) (hB : Nat.card B = 2) : A ⊓ B = ⊥ := by
  have hd1 : Nat.card (A ⊓ B : Subgroup G) ∣ 3 := by
    rw [← Nat.card_congr (Subgroup.subgroupOfEquivOfLe (inf_le_left : A ⊓ B ≤ A)).toEquiv, ← hA]
    exact Subgroup.card_subgroup_dvd_card _
  have hd2 : Nat.card (A ⊓ B : Subgroup G) ∣ 2 := by
    rw [← Nat.card_congr (Subgroup.subgroupOfEquivOfLe (inf_le_right : A ⊓ B ≤ B)).toEquiv, ← hB]
    exact Subgroup.card_subgroup_dvd_card _
  exact Subgroup.eq_bot_of_card_eq _ (Nat.dvd_one.mp (Nat.dvd_gcd hd1 hd2))

private lemma sum_card_orbit_eq_card {G X : Type*} [Group G] [MulAction G X] [Fintype X]
    [Fintype (MulAction.orbitRel.Quotient G X)] :
    ∑ ω : MulAction.orbitRel.Quotient G X, Nat.card ω.orbit = Fintype.card X := by
  classical
  let e : (Σ ω : MulAction.orbitRel.Quotient G X, ω.orbit) ≃ X :=
    { toFun := fun p ↦ p.2.1
      invFun := fun x ↦ ⟨Quotient.mk'' x, x, by rw [MulAction.orbitRel.Quotient.mem_orbit]⟩
      left_inv := fun ⟨_, _, hx⟩ ↦ by
        obtain rfl := MulAction.orbitRel.Quotient.mem_orbit.mp hx; rfl
      right_inv := fun _ ↦ rfl }
  rw [← Fintype.card_congr e, Fintype.card_sigma]
  exact Finset.sum_congr rfl fun ω _ ↦ Nat.card_eq_fintype_card (α := ω.orbit)

private lemma multiset_eq_replicate_one_of_forall_eq_one {Ω : Type*} [Fintype Ω]
    {f : Ω → ℕ} (hf : ∀ ω, f ω = 1) {n : ℕ} (hn : Fintype.card Ω = n) :
    (Finset.univ : Finset Ω).val.map f = Multiset.replicate n 1 := by
  rw [Multiset.map_congr rfl fun ω _ ↦ hf ω, Multiset.map_const', Finset.card_val,
    Finset.card_univ, hn]

private lemma multiset_eq_one_two_of_unique_one {Ω : Type*} [Fintype Ω]
    {f : Ω → ℕ} (ω₁ : Ω) (h1 : f ω₁ = 1) (h2 : ∀ ω, ω ≠ ω₁ → f ω = 2)
    (hsum : ∑ ω : Ω, f ω = 3) : (Finset.univ : Finset Ω).val.map f = {1, 2} := by
  classical
  have hsum' : f ω₁ + ∑ ω ∈ Finset.univ.erase ω₁, f ω = 3 :=
    (Finset.add_sum_erase Finset.univ f (Finset.mem_univ ω₁)).trans hsum
  have herase_val : ∑ ω ∈ Finset.univ.erase ω₁, f ω = 2 * (Finset.univ.erase ω₁).card := by
    rw [Finset.sum_congr rfl fun ω hω ↦ h2 ω (Finset.ne_of_mem_erase hω),
      Finset.sum_const, smul_eq_mul, mul_comm]
  obtain ⟨ω₂, hω₂⟩ := Finset.card_eq_one.mp (by omega : (Finset.univ.erase ω₁).card = 1)
  have hne : ω₂ ≠ ω₁ := Finset.ne_of_mem_erase (hω₂ ▸ Finset.mem_singleton_self ω₂)
  have huniv : (Finset.univ : Finset Ω) = insert ω₁ {ω₂} := by
    rw [← hω₂, Finset.insert_erase (Finset.mem_univ ω₁)]
  rw [huniv, Finset.insert_val_of_notMem (by simp [hne.symm]), Finset.singleton_val,
    Multiset.map_cons, Multiset.map_singleton, h1, h2 ω₂ hne]; rfl

private lemma multiset_eq_singleton_of_card_eq_one {Ω : Type*} [Fintype Ω]
    {f : Ω → ℕ} (hcard : Fintype.card Ω = 1) (ω₀ : Ω) :
    (Finset.univ : Finset Ω).val.map f = {f ω₀} := by
  have huniv : (Finset.univ : Finset Ω) = {ω₀} := Finset.eq_singleton_iff_unique_mem.mpr
    ⟨Finset.mem_univ ω₀, fun x _ ↦
      @Subsingleton.elim Ω (Fintype.card_le_one_iff_subsingleton.mp hcard.le) x ω₀⟩
  rw [huniv, Finset.singleton_val, Multiset.map_singleton]

private lemma card_orbitQuotient_eq_one_of_orbit_eq {G X : Type*} [Group G] [MulAction G X]
    [Fintype X] [Fintype (MulAction.orbitRel.Quotient G X)] (x₀ : X)
    (horb : Nat.card (MulAction.orbit G x₀) = Fintype.card X) :
    Fintype.card (MulAction.orbitRel.Quotient G X) = 1 := by
  classical
  let ω₀ : MulAction.orbitRel.Quotient G X := Quotient.mk'' x₀
  have hs := sum_card_orbit_eq_card (G := G) (X := X)
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ ω₀),
    show Nat.card ω₀.orbit = Fintype.card X by
      rw [MulAction.orbitRel.Quotient.orbit_mk]; exact horb] at hs
  have hz : ∑ ω ∈ Finset.univ.erase ω₀, Nat.card ω.orbit = 0 := by omega
  rw [Finset.sum_eq_zero_iff] at hz
  have he : Finset.univ.erase ω₀ = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun ω hω ↦ by
    induction ω using Quotient.inductionOn' with | h x =>
    let ωx : MulAction.orbitRel.Quotient G X := Quotient.mk'' x
    have hpos : 0 < Nat.card ωx.orbit := by
      dsimp only [ωx]; rw [MulAction.orbitRel.Quotient.orbit_mk]
      have _ : Nonempty (MulAction.orbit G x) := ⟨⟨x, MulAction.mem_orbit_self _⟩⟩
      exact Nat.card_pos
    exact hpos.ne' (hz ωx hω)
  have huniv : (Finset.univ : Finset (MulAction.orbitRel.Quotient G X)) = {ω₀} := by
    rw [← Finset.insert_erase (Finset.mem_univ ω₀), he]; rfl
  rw [← Finset.card_univ, huniv, Finset.card_singleton]

private lemma primesOverFinset_card_eq (v₀ : IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ))
    (M : Type) [Field M] [NumberField M] :
    (IsDedekindDomain.primesOverFinset v₀.asIdeal (𝓞 M)).card =
      (Finset.univ : Finset (v₀.asIdeal.primesOver (𝓞 M))).card := by
  classical
  rw [← Fintype.card_coe (IsDedekindDomain.primesOverFinset v₀.asIdeal (𝓞 M)), Fintype.card_congr
    (Equiv.subtypeEquivRight fun P ↦ IsDedekindDomain.mem_primesOverFinset_iff v₀.ne_bot (𝓞 M)),
    Finset.card_univ]

private lemma prod_primesOverFinset_eq_multiset_prod
    (v₀ : IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ)) (M : Type) [Field M] [NumberField M] (s : ℂ) :
    ∏ P ∈ IsDedekindDomain.primesOverFinset v₀.asIdeal (𝓞 M),
        (1 - (Ideal.absNorm P : ℂ) ^ (-s))⁻¹ =
      (((Finset.univ : Finset (v₀.asIdeal.primesOver (𝓞 M))).val.map
        fun P ↦ P.1.inertiaDeg (𝓞 ℚ)).map
        (fun f ↦ (1 - ((Ideal.absNorm v₀.asIdeal : ℂ) ^ f) ^ (-s))⁻¹)).prod := by
  classical
  rw [← Finset.prod_coe_sort (IsDedekindDomain.primesOverFinset v₀.asIdeal (𝓞 M))
      (fun P ↦ (1 - (Ideal.absNorm P : ℂ) ^ (-s))⁻¹),
    Fintype.prod_equiv
      (Equiv.subtypeEquivRight fun P ↦ IsDedekindDomain.mem_primesOverFinset_iff v₀.ne_bot (𝓞 M))
      (fun i ↦ (1 - (Ideal.absNorm i.1 : ℂ) ^ (-s))⁻¹)
      (fun P ↦ (1 - (Ideal.absNorm P.1 : ℂ) ^ (-s))⁻¹) (fun _ ↦ rfl)]
  have h2 : ∏ P : v₀.asIdeal.primesOver (𝓞 M), (1 - (Ideal.absNorm P.1 : ℂ) ^ (-s))⁻¹ =
      ∏ P : v₀.asIdeal.primesOver (𝓞 M),
        (1 - ((Ideal.absNorm v₀.asIdeal : ℂ) ^ P.1.inertiaDeg (𝓞 ℚ)) ^ (-s))⁻¹ :=
    Finset.prod_congr rfl fun P _ ↦ by
      have : P.1.IsPrime := P.2.1; have : P.1.LiesOver v₀.asIdeal := P.2.2
      rw [← Ideal.absNorm_pow_inertiaDeg v₀.asIdeal P.1, Nat.cast_pow]
  rw [h2, ← Finset.prod_map_val, Multiset.map_map]; rfl

private lemma card_inertia_eq_card_conj {G : Type*} [Group G] {B : Type*} [CommRing B]
    [MulSemiringAction G B] (Q : Ideal B) (τ : G) :
    Nat.card ((τ • Q).inertia G) = Nat.card (Q.inertia G) :=
  Nat.card_congr
    { toFun := fun g ↦ ⟨τ⁻¹ * g.1 * τ, (Ideal.mem_inertia_pointwise_smul_iff).mp g.2⟩
      invFun := fun g ↦ ⟨τ * g.1 * τ⁻¹,
        (Ideal.mem_inertia_pointwise_smul_iff).mpr (by simp [mul_assoc, g.2])⟩
      left_inv := fun g ↦ Subtype.ext (by group)
      right_inv := fun g ↦ Subtype.ext (by group) }

private lemma card_stabilizer_eq_card_conj {G : Type*} [Group G] {X : Type*} [MulAction G X]
    (x : X) (τ : G) :
    Nat.card (MulAction.stabilizer G (τ • x)) = Nat.card (MulAction.stabilizer G x) :=
  Nat.card_congr
    { toFun := fun g ↦ ⟨τ⁻¹ * g.1 * τ, by
        have hg : g.1 • (τ • x) = τ • x := g.2
        change (τ⁻¹ * g.1 * τ) • x = x
        rw [mul_smul, mul_smul, hg, ← mul_smul, inv_mul_cancel, one_smul]⟩
      invFun := fun g ↦ ⟨τ * g.1 * τ⁻¹, by
        have hg : g.1 • x = x := g.2
        change (τ * g.1 * τ⁻¹) • (τ • x) = τ • x
        rw [mul_smul, mul_smul, ← mul_smul τ⁻¹ τ x, inv_mul_cancel, one_smul, hg]⟩
      left_inv := fun g ↦ Subtype.ext (by group)
      right_inv := fun g ↦ Subtype.ext (by group) }

/-- For a nonzero prime ideal `v₀` of `𝓞 ℚ`, `Ideal.absNorm v₀.asIdeal` equals
`TauCeti.rationalPrimeBelow v₀` and is prime. -/
theorem ratPrime_absNorm_eq (v₀ : IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ)) :
    Ideal.absNorm v₀.asIdeal = TauCeti.rationalPrimeBelow v₀ ∧
      (Ideal.absNorm v₀.asIdeal).Prime := by
  have heq : Ideal.absNorm v₀.asIdeal = TauCeti.rationalPrimeBelow v₀ := by
    rw [TauCeti.rationalPrimeBelow_def, ← Ideal.absNorm_under_ringOfIntegers_rat v₀.asIdeal]
    change Ideal.absNorm v₀.asIdeal = Ideal.absNorm (v₀.asIdeal.comap (algebraMap (𝓞 ℚ) (𝓞 ℚ)))
    rw [Algebra.algebraMap_self, Ideal.comap_id]
  exact ⟨heq, heq ▸ TauCeti.prime_rationalPrimeBelow v₀⟩

private lemma primesOverFinset_span_absNorm_eq (v₀ : IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ))
    (M : Type) [Field M] [NumberField M] :
    IsDedekindDomain.primesOverFinset
        (Ideal.span {((Ideal.absNorm v₀.asIdeal : ℕ) : ℤ)}) (𝓞 M) =
      IsDedekindDomain.primesOverFinset v₀.asIdeal (𝓞 M) := by
  have hp := (ratPrime_absNorm_eq v₀).2
  have : Fact (Ideal.absNorm v₀.asIdeal).Prime := ⟨hp⟩
  have _ : (Ideal.span {((Ideal.absNorm v₀.asIdeal : ℕ) : ℤ)} : Ideal ℤ).IsMaximal :=
    Int.ideal_span_isMaximal_of_prime _
  have hp_ne0 : (Ideal.span {((Ideal.absNorm v₀.asIdeal : ℕ) : ℤ)} : Ideal ℤ) ≠ ⊥ :=
    Ideal.span_singleton_eq_bot.not.mpr (by exact_mod_cast hp.ne_zero)
  have : v₀.asIdeal.LiesOver v₀.asIdeal := ⟨by
    change v₀.asIdeal = v₀.asIdeal.comap (algebraMap (𝓞 ℚ) (𝓞 ℚ))
    rw [Algebra.algebraMap_self, Ideal.comap_id]⟩
  have _ := Rat.HeightOneSpectrum.liesOver_span_absNorm v₀ v₀.asIdeal
  have hpeq := Ideal.primesOver_under_ringOfIntegers_rat_eq (S := 𝓞 M)
    (p := Ideal.span {((Ideal.absNorm v₀.asIdeal : ℕ) : ℤ)}) v₀.asIdeal
  have hself : v₀.asIdeal.under (𝓞 ℚ) = v₀.asIdeal := by
    change v₀.asIdeal.comap (algebraMap (𝓞 ℚ) (𝓞 ℚ)) = v₀.asIdeal
    rw [Algebra.algebraMap_self, Ideal.comap_id]
  rw [hself] at hpeq
  ext P
  rw [IsDedekindDomain.mem_primesOverFinset_iff hp_ne0,
    IsDedekindDomain.mem_primesOverFinset_iff v₀.ne_bot]
  change P ∈ (Ideal.span {((Ideal.absNorm v₀.asIdeal : ℕ) : ℤ)}).primesOver (𝓞 M) ↔
    P ∈ v₀.asIdeal.primesOver (𝓞 M)
  rw [← hpeq]

private lemma artinWeight_span_natCast_eq_one_of_primesOver
    {F : Type} [Field F] [NumberField F]
    {ψ : TauCeti.LFunctions.PrimitiveRayClassCharacter F}
    (v₀ : IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ))
    (hψ : ∀ 𝔭 ∈ IsDedekindDomain.primesOverFinset v₀.asIdeal (𝓞 F),
      ψ.character.toMultiplicativeIdealWeight 𝔭 = 1) :
    ψ.character.toMultiplicativeIdealWeight
      (Ideal.span {((Ideal.absNorm v₀.asIdeal : ℕ) : 𝓞 F)}) = 1 := by
  let p : ℕ := Ideal.absNorm v₀.asIdeal
  have hp : p.Prime := (ratPrime_absNorm_eq v₀).2
  have : Fact p.Prime := ⟨hp⟩
  have hp_Z_max : (Ideal.span {(p : ℤ)} : Ideal ℤ).IsMaximal := Int.ideal_span_isMaximal_of_prime p
  have hp_ne0_F : (Ideal.span {(p : 𝓞 F)} : Ideal (𝓞 F)) ≠ ⊥ :=
    Ideal.span_singleton_eq_bot.not.mpr (by exact_mod_cast hp.ne_zero)
  have hp_ne0_Z : (Ideal.span {(p : ℤ)} : Ideal ℤ) ≠ ⊥ :=
    Ideal.span_singleton_eq_bot.not.mpr (by exact_mod_cast hp.ne_zero)
  rw [← Ideal.prod_normalizedFactors_eq_self hp_ne0_F, map_multiset_prod]
  refine Multiset.prod_eq_one fun x hx ↦ ?_
  rw [Multiset.mem_map] at hx; obtain ⟨q, hq, rfl⟩ := hx
  have hq_isPrime : q.IsPrime := Ideal.isPrime_of_prime
    (UniqueFactorizationMonoid.prime_of_normalized_factor q hq)
  have hmem_p : (p : 𝓞 F) ∈ q := Ideal.le_of_dvd
    (UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors hq)
    (Ideal.subset_span (Set.mem_singleton (p : 𝓞 F)))
  have hcomap_prime : (q.comap (algebraMap ℤ (𝓞 F))).IsPrime := Ideal.IsPrime.comap _
  have hq_lies : q.LiesOver (Ideal.span {(p : ℤ)}) := ⟨hp_Z_max.eq_of_le hcomap_prime.ne_top (by
    rw [Ideal.span_le, Set.singleton_subset_iff]
    exact Ideal.mem_comap.mpr (by simpa using hmem_p))⟩
  exact hψ q (by
    rw [← primesOverFinset_span_absNorm_eq v₀ F]
    exact (IsDedekindDomain.mem_primesOverFinset_iff hp_ne0_Z (𝓞 F)).mpr ⟨hq_isPrime, hq_lies⟩)

private lemma artinWeight_span_natCast_eq_one_of_unramified_primes
    {F : Type} [Field F] [NumberField F]
    {ψ : TauCeti.LFunctions.PrimitiveRayClassCharacter F}
    (v₀ : IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ))
    (hunr : ∀ 𝔭 : Ideal (𝓞 F),
      ∀ [𝔭.IsPrime] [𝔭.LiesOver (Ideal.span {((Ideal.absNorm v₀.asIdeal : ℕ) : ℤ)})],
      Algebra.IsUnramifiedAt (𝓞 ℚ) 𝔭)
    (hprod : ∏ 𝔭 ∈ IsDedekindDomain.primesOverFinset v₀.asIdeal (𝓞 F),
      ψ.character.toMultiplicativeIdealWeight 𝔭 = 1) :
    ψ.character.toMultiplicativeIdealWeight
      (Ideal.span {((Ideal.absNorm v₀.asIdeal : ℕ) : 𝓞 F)}) = 1 := by
  have : Fact (Ideal.absNorm v₀.asIdeal).Prime := ⟨(ratPrime_absNorm_eq v₀).2⟩
  rw [TauCeti.NumberField.span_natCast_eq_prod_primesOverFinset (K := F) hunr, map_prod,
    primesOverFinset_span_absNorm_eq]
  exact hprod

private lemma abelian_artinWeight_eval_of_isArithFrobAt
    {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L]
    [Algebra F L] [IsAbelianGalois F L] (ψ₀ : (L ≃ₐ[F] L) →* ℂˣ) (𝔭 : Ideal (𝓞 F)) [𝔭.IsMaximal]
    (hur : ∀ (Q' : Ideal (𝓞 L)) [Q'.IsPrime] [Q'.LiesOver 𝔭], Algebra.IsUnramifiedAt (𝓞 F) Q')
    (Q' : Ideal (𝓞 L)) [Q'.LiesOver 𝔭] (φ : L ≃ₐ[F] L) (hφ : IsArithFrobAt (𝓞 F) φ Q') :
    (TauCeti.ClassFieldTheory.primitiveArtinCharacter F L ψ₀).character.toMultiplicativeIdealWeight
      𝔭 = (ψ₀ φ : ℂ) := by
  rw [TauCeti.ClassFieldTheory.primitiveArtinCharacter_weight_apply_of_unramified ψ₀ 𝔭 hur,
    NumberField.artinSymbol_eq_mk_of_isArithFrobAt 𝔭 hur Q' φ hφ]
  obtain ⟨c, hc⟩ := isConj_iff.mp
    (ConjClasses.mk_eq_mk_iff_isConj.mp (Quotient.out_eq (ConjClasses.mk φ)))
  have hout : Quotient.out (ConjClasses.mk φ : Quotient (IsConj.setoid (L ≃ₐ[F] L))) = φ := by
    calc Quotient.out (ConjClasses.mk φ : Quotient (IsConj.setoid (L ≃ₐ[F] L)))
        = c⁻¹ * (c * Quotient.out (ConjClasses.mk φ) * c⁻¹) * c := by group
      _ = c⁻¹ * φ * c := by rw [hc]
      _ = c⁻¹ * (c * φ) := by rw [mul_assoc, (TauCeti.algEquiv_commute_of_isAbelianGalois φ c).eq]
      _ = φ := by group
  rw [hout]

private lemma unramified_ramificationIdx_fixedField_eq_one {L : Type} [Field L] [NumberField L]
    [IsGalois ℚ L] (H : Subgroup (L ≃ₐ[ℚ] L)) (v₀ : IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ))
    (Q : IsDedekindDomain.HeightOneSpectrum (𝓞 L)) (hQv : Q.under (𝓞 ℚ) = v₀)
    (hI : Q.asIdeal.inertia (L ≃ₐ[ℚ] L) = ⊥)
    (P' : v₀.asIdeal.primesOver (𝓞 (IntermediateField.fixedField H))) :
    P'.1.ramificationIdx (𝓞 ℚ) = 1 := by
  have _ := IsDedekindDomain.HeightOneSpectrum.under_eq_iff_liesOver.mp hQv
  obtain ⟨x, hx⟩ := Ideal.primesOverOfCoset_surjective v₀.asIdeal Q.asIdeal H
    (𝓞 (IntermediateField.fixedField H)) P'
  induction x using QuotientGroup.induction_on with | H τ =>
  have hP' : P'.1 = (τ⁻¹ • Q.asIdeal).under (𝓞 (IntermediateField.fixedField H)) :=
    (congrArg Subtype.val hx).symm.trans (Ideal.coe_primesOverOfCoset_mk v₀.asIdeal Q.asIdeal H _ τ)
  have hIconj : (τ⁻¹ • Q.asIdeal).inertia (L ≃ₐ[ℚ] L) = ⊥ := by
    rw [← Subgroup.card_eq_one, card_inertia_eq_card_conj, hI, Nat.card_eq_one_iff_exists]
    exact ⟨1, fun a ↦ Subsingleton.elim a 1⟩
  have hmul := Ideal.ramificationIdx_under_fixedField_mul_card_inf (K := ℚ) (τ⁻¹ • Q.asIdeal) H
  have hram : (τ⁻¹ • Q.asIdeal).ramificationIdx (𝓞 ℚ) = 1 := by
    rw [← Ideal.card_inertia_eq_ramificationIdx (𝓞 ℚ) (L ≃ₐ[ℚ] L) (τ⁻¹ • Q.asIdeal), hIconj,
      Nat.card_eq_one_iff_exists]
    exact ⟨1, fun a ↦ Subsingleton.elim a 1⟩
  have hinf : Nat.card (((τ⁻¹ • Q.asIdeal).inertia (L ≃ₐ[ℚ] L) ⊓ H : Subgroup (L ≃ₐ[ℚ] L))) =
      1 := by
    rw [hIconj, bot_inf_eq, Nat.card_eq_one_iff_exists]; exact ⟨1, fun a ↦ Subsingleton.elim a 1⟩
  rw [hP']; rw [hinf, mul_one, hram] at hmul; exact hmul

private lemma not_mem_conductor_support_of_unramified {F L : Type} [Field F] [NumberField F]
    [Field L] [NumberField L] [Algebra F L] [IsAbelianGalois F L]
    (ψ₀ : (L ≃ₐ[F] L) →* ℂˣ) (v₀ : IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ))
    (hur_allF : ∀ (𝔭 : Ideal (𝓞 F)) [𝔭.IsPrime] [𝔭.LiesOver v₀.asIdeal]
      (Q' : Ideal (𝓞 L)) [Q'.IsPrime] [Q'.LiesOver 𝔭], Algebra.IsUnramifiedAt (𝓞 F) Q') :
    ∀ 𝔭 : IsDedekindDomain.HeightOneSpectrum (𝓞 F), 𝔭.under (𝓞 ℚ) = v₀ →
      𝔭 ∉ (TauCeti.ClassFieldTheory.primitiveArtinCharacter F L ψ₀).conductor.support :=
  fun 𝔭 h𝔭v hmem ↦ by
    have hmem' :=
      TauCeti.ClassFieldTheory.support_conductor_primitiveArtinCharacter_subset_ramifiedPrimes
        (K := F) (L := L) ψ₀ hmem
    rw [NumberField.Chebotarev.mem_ramifiedPrimes_iff] at hmem'
    exact hmem' fun Q' _ _ ↦
      have : 𝔭.asIdeal.LiesOver v₀.asIdeal :=
        IsDedekindDomain.HeightOneSpectrum.under_eq_iff_liesOver.mp h𝔭v
      hur_allF 𝔭.asIdeal Q'

private lemma primesOverFinset_K1_of_A3_le {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
    (A₃ H : Subgroup (L ≃ₐ[ℚ] L)) (hcardG : Nat.card (L ≃ₐ[ℚ] L) = 6)
    (hcardA₃ : Nat.card A₃ = 3) (hcardH : Nat.card H = 2)
    (v₀ : IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ)) (Q : IsDedekindDomain.HeightOneSpectrum (𝓞 L))
    (hQv : Q.under (𝓞 ℚ) = v₀) (hA₃_le_D : A₃ ≤ MulAction.stabilizer (L ≃ₐ[ℚ] L) Q.asIdeal) :
    let K₁ := IntermediateField.fixedField H; let P₀ := Q.asIdeal.under (𝓞 K₁)
    IsDedekindDomain.primesOverFinset v₀.asIdeal (𝓞 K₁) = {P₀} ∧
      P₀.ramificationIdx (𝓞 ℚ) * P₀.inertiaDeg (𝓞 ℚ) = 3 := by
  classical
  intro K₁ P₀; let G := L ≃ₐ[ℚ] L
  have _ := IsDedekindDomain.HeightOneSpectrum.under_eq_iff_liesOver.mp hQv
  have hinf_bot := inf_eq_bot_of_card_three_two A₃ H hcardA₃ hcardH
  let _ : Fintype (G ⧸ H) := Fintype.ofFinite _
  have hcardGH := fintype_card_quotient_eq H hcardG hcardH (by norm_num : 2 * 3 = 6) (by norm_num)
  have horb_K₁ : Nat.card (MulAction.orbit (MulAction.stabilizer G Q.asIdeal) ((1 : G) : G ⧸ H)) =
      3 := by
    have hinj_a : Function.Injective fun a : A₃ ↦
        (⟨a.1, hA₃_le_D a.2⟩ : MulAction.stabilizer G Q.asIdeal) • ((1 : G) : G ⧸ H) := by
      intro a₁ a₂ ha; dsimp only at ha
      rw [Subgroup.smul_def, Subgroup.smul_def, MulAction.Quotient.smul_mk,
        MulAction.Quotient.smul_mk, QuotientGroup.eq, smul_eq_mul, smul_eq_mul, mul_one,
          mul_one] at ha
      have hmem : a₁.1⁻¹ * a₂.1 ∈ A₃ ⊓ H := ⟨A₃.mul_mem (A₃.inv_mem a₁.2) a₂.2, ha⟩
      rw [hinf_bot, Subgroup.mem_bot] at hmem; exact Subtype.ext (eq_of_inv_mul_eq_one hmem)
    have hge : 3 ≤ Fintype.card (MulAction.orbit (MulAction.stabilizer G Q.asIdeal)
        ((1 : G) : G ⧸ H)) :=
      (by rw [← Nat.card_eq_fintype_card, hcardA₃] : 3 = Fintype.card A₃) ▸
        Fintype.card_le_of_injective (fun a ↦ ⟨_, MulAction.mem_orbit _ ⟨a.1, hA₃_le_D a.2⟩⟩)
          fun a₁ a₂ ha ↦ hinj_a (congrArg Subtype.val ha)
    have hle : Fintype.card (MulAction.orbit (MulAction.stabilizer G Q.asIdeal)
        ((1 : G) : G ⧸ H)) ≤ 3 :=
      hcardGH ▸ Fintype.card_le_of_injective _ Subtype.val_injective
    rw [Nat.card_eq_fintype_card]; omega
  let _ : Fintype (MulAction.orbitRel.Quotient (MulAction.stabilizer G Q.asIdeal) (G ⧸ H)) :=
    Fintype.ofFinite _
  have hcardQ := card_orbitQuotient_eq_one_of_orbit_eq ((1 : G) : G ⧸ H) (by rw [horb_K₁, hcardGH])
  have hK₁_m : (Finset.univ : Finset (v₀.asIdeal.primesOver (𝓞 K₁))).val.map
      (fun P' ↦ P'.1.ramificationIdx (𝓞 ℚ) * P'.1.inertiaDeg (𝓞 ℚ)) = {3} := by
    rw [← Ideal.map_card_orbit_stabilizer_eq_map_ramificationIdx_mul_inertiaDeg v₀.asIdeal
        Q.asIdeal H (𝓞 K₁),
      multiset_eq_singleton_of_card_eq_one hcardQ (Quotient.mk'' ((1 : G) : G ⧸ H)),
      MulAction.orbitRel.Quotient.orbit_mk, horb_K₁]
  have hP₀_mem : P₀ ∈ IsDedekindDomain.primesOverFinset v₀.asIdeal (𝓞 K₁) :=
    (IsDedekindDomain.mem_primesOverFinset_iff v₀.ne_bot (𝓞 K₁)).mpr ⟨inferInstance, inferInstance⟩
  have hK₁_card : (IsDedekindDomain.primesOverFinset v₀.asIdeal (𝓞 K₁)).card = 1 := by
    rw [primesOverFinset_card_eq]; simpa using congrArg Multiset.card hK₁_m
  refine ⟨(Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr hP₀_mem)
    (by rw [hK₁_card, Finset.card_singleton])).symm, ?_⟩
  simpa using show P₀.ramificationIdx (𝓞 ℚ) * P₀.inertiaDeg (𝓞 ℚ) ∈ ({3} : Multiset ℕ) from
    hK₁_m ▸ Multiset.mem_map.mpr ⟨⟨P₀, inferInstance, inferInstance⟩, Finset.mem_univ _, rfl⟩

private lemma stabilizer_card_two_orbits {L : Type} [Field L] [NumberField L]
    (eG : (L ≃ₐ[ℚ] L) ≃* Equiv.Perm (Fin 3)) (A₃ H : Subgroup (L ≃ₐ[ℚ] L))
    (hcardG : Nat.card (L ≃ₐ[ℚ] L) = 6) (hcardA₃ : Nat.card A₃ = 3) (hcardH : Nat.card H = 2)
    (hA₃_mem : ∀ g : L ≃ₐ[ℚ] L, g ∈ A₃ ↔ Equiv.Perm.sign (eG g) = 1)
    (Q : Ideal (𝓞 L)) (hcardD : Nat.card (MulAction.stabilizer (L ≃ₐ[ℚ] L) Q) = 2) :
    let D := MulAction.stabilizer (L ≃ₐ[ℚ] L) Q
    let _ : Fintype (MulAction.orbitRel.Quotient D ((L ≃ₐ[ℚ] L) ⧸ H)) := Fintype.ofFinite _
    let _ : Fintype (MulAction.orbitRel.Quotient D ((L ≃ₐ[ℚ] L) ⧸ A₃)) := Fintype.ofFinite _
    ((Finset.univ : Finset (MulAction.orbitRel.Quotient D
      ((L ≃ₐ[ℚ] L) ⧸ H))).val.map fun ω ↦ Nat.card ω.orbit) = {1, 2} ∧
    ((Finset.univ : Finset (MulAction.orbitRel.Quotient D
      ((L ≃ₐ[ℚ] L) ⧸ A₃))).val.map fun ω ↦ Nat.card ω.orbit) = {2} := by
  classical
  let G := L ≃ₐ[ℚ] L; let D := MulAction.stabilizer G Q
  let _ : Fintype (G ⧸ H) := Fintype.ofFinite _; let _ : Fintype (G ⧸ A₃) := Fintype.ofFinite _
  let _ : Fintype (MulAction.orbitRel.Quotient D (G ⧸ H)) := Fintype.ofFinite _
  let _ : Fintype (MulAction.orbitRel.Quotient D (G ⧸ A₃)) := Fintype.ofFinite _
  obtain ⟨h, hh, hh_ne, hh2, hH_mem⟩ := subgroup_card_eq_two_iff_mem H hcardH
  obtain ⟨d₀, hd₀, hd₀_ne, hd₀2, hD_mem⟩ := subgroup_card_eq_two_iff_mem D hcardD
  have hd₀_sign := perm3_sign_eq_neg_one_of_sq_eq_one (eG d₀)
    (fun h1 ↦ hd₀_ne (eG.injective (by simpa using h1))) (by rw [← map_pow, hd₀2, map_one])
  have hd₀_notA₃ : d₀ ∉ A₃ := by rw [hA₃_mem, hd₀_sign]; decide
  obtain ⟨t, ht⟩ := perm3_exists_conj_involution (eG h) (eG d₀)
    (fun h1 ↦ hh_ne (eG.injective (by simpa using h1))) (by rw [← map_pow, hh2, map_one])
    (fun h1 ↦ hd₀_ne (eG.injective (by simpa using h1))) (by rw [← map_pow, hd₀2, map_one])
  obtain ⟨τ, rfl⟩ := eG.surjective t
  have hτ_conj : τ * h * τ⁻¹ = d₀ := eG.injective (by simpa [map_mul, map_inv] using ht)
  let ω₁ : MulAction.orbitRel.Quotient D (G ⧸ H) := Quotient.mk'' (τ : G ⧸ H)
  have hω₁_card : Nat.card ω₁.orbit = 1 := by
    rw [MulAction.orbitRel.Quotient.orbit_mk]
    have horb : MulAction.orbit D (τ : G ⧸ H) = {(τ : G ⧸ H)} := by
      ext y; simp only [MulAction.mem_orbit_iff, Set.mem_singleton_iff, eq_comm]
      refine ⟨?_, fun hy ↦ hy ▸ ⟨1, (one_smul D _).symm⟩⟩
      rintro ⟨⟨d, hd⟩, rfl⟩
      rcases (hD_mem d).mp hd with rfl | rfl
      · rfl
      · rw [Subgroup.smul_def, MulAction.Quotient.smul_mk, QuotientGroup.eq, smul_eq_mul]
        have heq : (d * τ)⁻¹ * τ = h⁻¹ := by rw [← hτ_conj]; group
        change (d * τ)⁻¹ * τ ∈ H; rw [heq]; exact H.inv_mem hh
    rw [horb, Nat.card_eq_fintype_card]; simp
  have hω_other : ∀ ω : MulAction.orbitRel.Quotient D (G ⧸ H), ω ≠ ω₁ → Nat.card ω.orbit = 2 := by
    intro ω hne
    induction ω using Quotient.inductionOn' with | h y =>
    induction y using QuotientGroup.induction_on with | H τ' =>
    rw [MulAction.orbitRel.Quotient.orbit_mk]
    have hdvd : Nat.card (MulAction.orbit D (τ' : G ⧸ H)) ∣ 2 := by
      let _ : Fintype D := Fintype.ofFinite _
      let _ : Fintype (MulAction.orbit D (τ' : G ⧸ H)) := Fintype.ofFinite _
      let _ : Fintype (MulAction.stabilizer D (τ' : G ⧸ H)) := Fintype.ofFinite _
      have hm := MulAction.card_orbit_mul_card_stabilizer_eq_card_group D (τ' : G ⧸ H)
      rw [← Nat.card_eq_fintype_card (α := MulAction.orbit D (τ' : G ⧸ H)),
        ← Nat.card_eq_fintype_card (α := D), hcardD] at hm
      exact ⟨_, hm.symm⟩
    have _ : Nonempty (MulAction.orbit D (τ' : G ⧸ H)) := ⟨⟨_, MulAction.mem_orbit_self _⟩⟩
    have hpos : 0 < Nat.card (MulAction.orbit D (τ' : G ⧸ H)) := Nat.card_pos
    have hne1 : Nat.card (MulAction.orbit D (τ' : G ⧸ H)) ≠ 1 := fun h1 ↦ by
      obtain ⟨z, hz⟩ := Nat.card_eq_one_iff_exists.mp h1
      have hfix := congrArg Subtype.val
        ((hz ⟨_, MulAction.mem_orbit _ ⟨d₀, hd₀⟩⟩).trans (hz ⟨_, MulAction.mem_orbit_self _⟩).symm)
      change (⟨d₀, hd₀⟩ : D) • (τ' : G ⧸ H) = (τ' : G ⧸ H) at hfix
      rw [Subgroup.smul_def, MulAction.Quotient.smul_mk, QuotientGroup.eq, smul_eq_mul] at hfix
      have hd₀_inv : d₀⁻¹ = d₀ := inv_eq_iff_mul_eq_one.mpr (by rw [← sq, hd₀2])
      have heq_h : τ'⁻¹ * d₀ * τ' = h := ((hH_mem _).mp
        (by simpa [mul_assoc, hd₀_inv] using hfix)).resolve_left fun h0 ↦ hd₀_ne (by
          calc d₀ = τ' * (τ'⁻¹ * d₀ * τ') * τ'⁻¹ := by group
            _ = 1 := by rw [h0]; group)
      have hconj_eq : τ' * h * τ'⁻¹ = τ * h * τ⁻¹ := by
        nth_rw 1 [← heq_h]; rw [hτ_conj]; group
      have hperm := perm3_conj_involution_unique (eG h) (eG τ') (eG τ)
        (fun h0 ↦ hh_ne (eG.injective (by simpa using h0))) (by rw [← map_pow, hh2, map_one])
        (by simpa [map_mul, map_inv] using congrArg eG hconj_eq)
      have hττ' : τ⁻¹ * τ' ∈ H := by
        rw [hH_mem]
        rcases hperm with h1' | hh'
        · left; exact eG.injective (by simpa [map_mul, map_inv] using h1')
        · right; exact eG.injective (by simpa [map_mul, map_inv] using hh')
      exact hne (Quotient.sound' (MulAction.orbitRel_apply.mpr ⟨1, by
        dsimp only; rw [one_smul, QuotientGroup.eq]; exact hττ'⟩))
    have hle := Nat.le_of_dvd (by norm_num) hdvd; omega
  have hcardGH := fintype_card_quotient_eq H hcardG hcardH (by norm_num : 2 * 3 = 6) (by norm_num)
  have hcardGA₃ :=
    fintype_card_quotient_eq A₃ hcardG hcardA₃ (by norm_num : 3 * 2 = 6) (by norm_num)
  have hsum_K₁ : ∑ ω : MulAction.orbitRel.Quotient D (G ⧸ H), Nat.card ω.orbit = 3 := by
    rw [sum_card_orbit_eq_card, hcardGH]
  have hA₃_orb : Nat.card (MulAction.orbit D ((1 : G) : G ⧸ A₃)) = 2 := by
    have hne : (⟨d₀, hd₀⟩ : D) • ((1 : G) : G ⧸ A₃) ≠ ((1 : G) : G ⧸ A₃) := fun h1 ↦ by
      rw [Subgroup.smul_def, MulAction.Quotient.smul_mk, QuotientGroup.eq, smul_eq_mul] at h1
      exact hd₀_notA₃ (by simpa using h1)
    have hge : 2 ≤ Fintype.card (MulAction.orbit D ((1 : G) : G ⧸ A₃)) :=
      Fintype.one_lt_card_iff.mpr ⟨⟨_, MulAction.mem_orbit_self _⟩,
        ⟨_, MulAction.mem_orbit _ ⟨d₀, hd₀⟩⟩, fun heq ↦ hne (congrArg Subtype.val heq).symm⟩
    have hle : Fintype.card (MulAction.orbit D ((1 : G) : G ⧸ A₃)) ≤ 2 :=
      hcardGA₃ ▸ Fintype.card_le_of_injective _ Subtype.val_injective
    rw [Nat.card_eq_fintype_card]; omega
  have hcardQ_A₃ := card_orbitQuotient_eq_one_of_orbit_eq ((1 : G) : G ⧸ A₃)
    (by rw [hA₃_orb, hcardGA₃])
  refine ⟨multiset_eq_one_two_of_unique_one ω₁ hω₁_card hω_other hsum_K₁, ?_⟩
  rw [multiset_eq_singleton_of_card_eq_one hcardQ_A₃ (Quotient.mk'' ((1 : G) : G ⧸ A₃)),
    MulAction.orbitRel.Quotient.orbit_mk, hA₃_orb]

private lemma unramified_all_of_inertia_eq_bot {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
    (A₃ : Subgroup (L ≃ₐ[ℚ] L)) (v₀ : IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ))
    (Q : IsDedekindDomain.HeightOneSpectrum (𝓞 L)) (hQv : Q.under (𝓞 ℚ) = v₀)
    (hI : Q.asIdeal.inertia (L ≃ₐ[ℚ] L) = ⊥) :
    (∀ (Q' : Ideal (𝓞 L)) [Q'.IsPrime] [Q'.LiesOver v₀.asIdeal], Algebra.IsUnramifiedAt (𝓞 ℚ) Q') ∧
    (∀ (𝔭 : Ideal (𝓞 (IntermediateField.fixedField A₃))) [𝔭.IsPrime] [𝔭.LiesOver v₀.asIdeal]
      (Q' : Ideal (𝓞 L)) [Q'.IsPrime] [Q'.LiesOver 𝔭],
        Algebra.IsUnramifiedAt (𝓞 (IntermediateField.fixedField A₃)) Q') := by
  have _ := IsDedekindDomain.HeightOneSpectrum.under_eq_iff_liesOver.mp hQv
  have hurL : ∀ (Q' : Ideal (𝓞 L)) [Q'.IsPrime] [Q'.LiesOver v₀.asIdeal],
      Algebra.IsUnramifiedAt (𝓞 ℚ) Q' := fun Q' _ _ ↦ by
    obtain ⟨τ, hτ⟩ := Q.asIdeal.exists_smul_under_eq (G := L ≃ₐ[ℚ] L) v₀.asIdeal (𝓞 L) Q'
    have hQ' : Q' = τ • Q.asIdeal := by
      change Ideal.comap (algebraMap (𝓞 L) (𝓞 L)) (τ • Q.asIdeal) = Q' at hτ
      rw [Algebra.algebraMap_self, Ideal.comap_id] at hτ; exact hτ.symm
    subst hQ'
    rw [Ideal.isUnramifiedAt_iff_inertia_eq_bot, ← Subgroup.card_eq_one,
      card_inertia_eq_card_conj, hI, Nat.card_eq_one_iff_exists]
    exact ⟨1, fun x ↦ Subsingleton.elim x 1⟩
  refine ⟨hurL, fun 𝔭 _ _ Q' _ _ ↦ ?_⟩
  have : Q'.LiesOver v₀.asIdeal := Ideal.LiesOver.trans Q' 𝔭 v₀.asIdeal
  rw [Ideal.isUnramifiedAt_fixedField_iff_inertia_inf_eq_bot,
    (Ideal.isUnramifiedAt_iff_inertia_eq_bot Q').mp (hurL Q'), bot_inf_eq]

private lemma inertiaDeg_multiset_eq_orbits {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
    (v₀ : IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ)) (Q : IsDedekindDomain.HeightOneSpectrum (𝓞 L))
    (hQv : Q.under (𝓞 ℚ) = v₀) (hI : Q.asIdeal.inertia (L ≃ₐ[ℚ] L) = ⊥)
    (H' : Subgroup (L ≃ₐ[ℚ] L))
    [Fintype (MulAction.orbitRel.Quotient (MulAction.stabilizer (L ≃ₐ[ℚ] L) Q.asIdeal)
      ((L ≃ₐ[ℚ] L) ⧸ H'))] :
    (Finset.univ : Finset (v₀.asIdeal.primesOver (𝓞 (IntermediateField.fixedField H')))).val.map
        (fun P' ↦ P'.1.inertiaDeg (𝓞 ℚ)) =
      (Finset.univ : Finset (MulAction.orbitRel.Quotient
        (MulAction.stabilizer (L ≃ₐ[ℚ] L) Q.asIdeal) ((L ≃ₐ[ℚ] L) ⧸ H'))).val.map
        (fun ω ↦ Nat.card ω.orbit) := by
  have _ := IsDedekindDomain.HeightOneSpectrum.under_eq_iff_liesOver.mp hQv
  calc _ = (Finset.univ : Finset (v₀.asIdeal.primesOver
          (𝓞 (IntermediateField.fixedField H')))).val.map
          (fun P' ↦ P'.1.ramificationIdx (𝓞 ℚ) * P'.1.inertiaDeg (𝓞 ℚ)) :=
        Multiset.map_congr rfl fun P' _ ↦ by
          rw [unramified_ramificationIdx_fixedField_eq_one H' v₀ Q hQv hI P', one_mul]
    _ = _ := (Ideal.map_card_orbit_stabilizer_eq_map_ramificationIdx_mul_inertiaDeg
        v₀.asIdeal Q.asIdeal H' (𝓞 (IntermediateField.fixedField H'))).symm

private abbrev LocalEulerEq (F K₁ : Type) [Field F] [NumberField F] [Field K₁] [NumberField K₁]
    (ψ : TauCeti.LFunctions.PrimitiveRayClassCharacter F)
    (v₀ : IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ)) : Prop :=
  ∀ s : ℂ, ∏ P' ∈ IsDedekindDomain.primesOverFinset v₀.asIdeal (𝓞 K₁),
      (1 - (Ideal.absNorm P' : ℂ) ^ (-s))⁻¹ =
    (1 - (Ideal.absNorm v₀.asIdeal : ℂ) ^ (-s))⁻¹ *
      ∏ 𝔭 ∈ IsDedekindDomain.primesOverFinset v₀.asIdeal (𝓞 F),
        (1 - ψ.character.toMultiplicativeIdealWeight 𝔭 * (Ideal.absNorm 𝔭 : ℂ) ^ (-s))⁻¹

private abbrev LocalEulerUnramProps {L : Type} [Field L] [NumberField L]
    (A₃ H : Subgroup (L ≃ₐ[ℚ] L)) [IsAbelianGalois (IntermediateField.fixedField A₃) L]
    (ψ₀ : (L ≃ₐ[IntermediateField.fixedField A₃] L) →* ℂˣ)
    (v₀ : IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ)) : Prop :=
  LocalEulerEq (IntermediateField.fixedField A₃) (IntermediateField.fixedField H)
    (TauCeti.ClassFieldTheory.primitiveArtinCharacter (IntermediateField.fixedField A₃) L ψ₀)
    v₀ ∧
  (∀ 𝔭 : IsDedekindDomain.HeightOneSpectrum (𝓞 (IntermediateField.fixedField A₃)),
    𝔭.under (𝓞 ℚ) = v₀ →
      𝔭 ∉ (TauCeti.ClassFieldTheory.primitiveArtinCharacter
        (IntermediateField.fixedField A₃) L ψ₀).conductor.support) ∧
  (TauCeti.ClassFieldTheory.primitiveArtinCharacter
      (IntermediateField.fixedField A₃) L ψ₀).character.toMultiplicativeIdealWeight
    (Ideal.span {((Ideal.absNorm v₀.asIdeal : ℕ) : 𝓞 (IntermediateField.fixedField A₃))}) = 1

private lemma local_eulerFactor_unramified_split_or_inert {L : Type} [Field L] [NumberField L]
    [IsGalois ℚ L] (eG : (L ≃ₐ[ℚ] L) ≃* Equiv.Perm (Fin 3)) (A₃ H : Subgroup (L ≃ₐ[ℚ] L))
    (hcardG : Nat.card (L ≃ₐ[ℚ] L) = 6) (hcardA₃ : Nat.card A₃ = 3) (hcardH : Nat.card H = 2)
    (hA₃_mem : ∀ g : L ≃ₐ[ℚ] L, g ∈ A₃ ↔ Equiv.Perm.sign (eG g) = 1)
    [IsAbelianGalois (IntermediateField.fixedField A₃) L]
    (ψ₀ : (L ≃ₐ[IntermediateField.fixedField A₃] L) →* ℂˣ)
    (v₀ : IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ))
    (Q : IsDedekindDomain.HeightOneSpectrum (𝓞 L)) (hQv : Q.under (𝓞 ℚ) = v₀)
    (hI : Q.asIdeal.inertia (L ≃ₐ[ℚ] L) = ⊥) {σ : L ≃ₐ[ℚ] L}
    (hσ : IsArithFrobAt (𝓞 ℚ) σ Q.asIdeal) (h12 : eG σ = 1 ∨ (eG σ ≠ 1 ∧ (eG σ) ^ 2 = 1)) :
    LocalEulerUnramProps A₃ H ψ₀ v₀ := by
  classical
  let F := IntermediateField.fixedField A₃; let K₁ := IntermediateField.fixedField H
  let ψ := TauCeti.ClassFieldTheory.primitiveArtinCharacter F L ψ₀; let G := L ≃ₐ[ℚ] L
  have _ := IsDedekindDomain.HeightOneSpectrum.under_eq_iff_liesOver.mp hQv
  obtain ⟨hur_allL, hur_allF⟩ := unramified_all_of_inertia_eq_bot A₃ v₀ Q hQv hI
  have hnot_supp := not_mem_conductor_support_of_unramified ψ₀ v₀ hur_allF
  have hDQ : MulAction.stabilizer G Q.asIdeal = Subgroup.zpowers σ :=
    (Ideal.zpowers_eq_stabilizer_of_isArithFrobAt Q.asIdeal hσ).symm
  let _ : Fintype (G ⧸ H) := Fintype.ofFinite _; let _ : Fintype (G ⧸ A₃) := Fintype.ofFinite _
  have hcardGH := fintype_card_quotient_eq H hcardG hcardH (by norm_num : 2 * 3 = 6) (by norm_num)
  have hcardGA₃ :=
    fintype_card_quotient_eq A₃ hcardG hcardA₃ (by norm_num : 3 * 2 = 6) (by norm_num)
  let _ : Fintype (MulAction.orbitRel.Quotient (MulAction.stabilizer G Q.asIdeal) (G ⧸ H)) :=
    Fintype.ofFinite _
  let _ : Fintype (MulAction.orbitRel.Quotient (MulAction.stabilizer G Q.asIdeal) (G ⧸ A₃)) :=
    Fintype.ofFinite _
  rcases h12 with h1 | ⟨hne1, h2⟩
  · have hσ1 : σ = 1 := eG.injective (by simpa using h1)
    have hDQ_bot : MulAction.stabilizer G Q.asIdeal = ⊥ := by
      rw [hDQ, hσ1, Subgroup.zpowers_one_eq_bot]
    have horb_one : ∀ {X : Type} [Fintype X] [MulAction G X]
        (ω : MulAction.orbitRel.Quotient (MulAction.stabilizer G Q.asIdeal) X),
        Nat.card ω.orbit = 1 := fun {X} _ _ ω ↦ by
      induction ω using Quotient.inductionOn' with | h x =>
      rw [MulAction.orbitRel.Quotient.orbit_mk, hDQ_bot,
        show MulAction.orbit (⊥ : Subgroup G) x =
          {x} by ext y; simp [MulAction.mem_orbit_iff, eq_comm],
        Nat.card_eq_fintype_card]; simp
    have hcard_K₁ : Fintype.card (MulAction.orbitRel.Quotient
        (MulAction.stabilizer G Q.asIdeal) (G ⧸ H)) = 3 := by
      have hs := sum_card_orbit_eq_card (G := MulAction.stabilizer G Q.asIdeal) (X := G ⧸ H)
      simp_rw [horb_one] at hs
      simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one] at hs
      exact hs.trans hcardGH
    have hcard_F : Fintype.card (MulAction.orbitRel.Quotient
        (MulAction.stabilizer G Q.asIdeal) (G ⧸ A₃)) = 2 := by
      have hs := sum_card_orbit_eq_card (G := MulAction.stabilizer G Q.asIdeal) (X := G ⧸ A₃)
      simp_rw [horb_one] at hs
      simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one] at hs
      exact hs.trans hcardGA₃
    have hK₁_m := (inertiaDeg_multiset_eq_orbits v₀ Q hQv hI H).trans
      (multiset_eq_replicate_one_of_forall_eq_one horb_one hcard_K₁)
    have hF_m := (inertiaDeg_multiset_eq_orbits v₀ Q hQv hI A₃).trans
      (multiset_eq_replicate_one_of_forall_eq_one horb_one hcard_F)
    have hψ_one : ∀ 𝔭 ∈ IsDedekindDomain.primesOverFinset v₀.asIdeal (𝓞 F),
        ψ.character.toMultiplicativeIdealWeight 𝔭 = 1 := fun 𝔭 h𝔭 ↦ by
      have h𝔭m := (IsDedekindDomain.mem_primesOverFinset_iff v₀.ne_bot (𝓞 F)).mp h𝔭
      have : 𝔭.IsPrime := h𝔭m.1; have : 𝔭.LiesOver v₀.asIdeal := h𝔭m.2
      have : 𝔭.IsMaximal := Ring.DimensionLEOne.maximalOfPrime
        (Ideal.ne_bot_of_liesOver_of_ne_bot v₀.ne_bot 𝔭) inferInstance
      obtain ⟨x, hx⟩ := Ideal.primesOverOfCoset_surjective v₀.asIdeal Q.asIdeal A₃ (𝓞 F) ⟨𝔭, h𝔭m⟩
      induction x using QuotientGroup.induction_on with | H τ =>
      have h𝔭eq : 𝔭 = (τ⁻¹ • Q.asIdeal).under (𝓞 F) :=
        (congrArg Subtype.val hx).symm.trans
          (Ideal.coe_primesOverOfCoset_mk v₀.asIdeal Q.asIdeal A₃ _ τ)
      have : (τ⁻¹ • Q.asIdeal).IsPrime := inferInstance
      have : (τ⁻¹ • Q.asIdeal).LiesOver v₀.asIdeal := inferInstance
      have : (τ⁻¹ • Q.asIdeal).LiesOver 𝔭 := ⟨h𝔭eq⟩
      have : Algebra.IsUnramifiedAt (𝓞 ℚ) Q.asIdeal := hur_allL Q.asIdeal
      have hfrob : IsArithFrobAt (𝓞 ℚ) (1 : G) (τ⁻¹ • Q.asIdeal) := by
        simpa [hσ1] using
          (Ideal.isArithFrobAt_pointwise_smul_iff_eq_conj Q.asIdeal hσ τ⁻¹ _).mpr rfl
      have hdeg1' : ((τ⁻¹ • Q.asIdeal).under (𝓞 F)).inertiaDeg (𝓞 ℚ) = 1 := by
        rw [← h𝔭eq]
        have hmem : 𝔭.inertiaDeg (𝓞 ℚ) ∈ Multiset.replicate 2 1 := by
          rw [← hF_m]; exact Multiset.mem_map.mpr ⟨⟨𝔭, h𝔭m⟩, Finset.mem_univ _, rfl⟩
        exact (Multiset.mem_replicate.mp hmem).2
      obtain ⟨φ, hφ⟩ := NumberField.exists_isArithFrobAt F (τ⁻¹ • Q.asIdeal)
        (Ideal.ne_bot_of_liesOver_of_ne_bot v₀.ne_bot _)
      have hφ1 : φ = 1 := AlgEquiv.restrictScalars_injective ℚ
        (by rw [NumberField.restrictScalars_eq_of_inertiaDeg_eq_one hfrob hφ hdeg1']; rfl)
      rw [abelian_artinWeight_eval_of_isArithFrobAt ψ₀ 𝔭 (hur_allF 𝔭) (τ⁻¹ • Q.asIdeal) φ hφ,
        hφ1, map_one, Units.val_one]
    refine ⟨fun s ↦ ?_, hnot_supp, artinWeight_span_natCast_eq_one_of_primesOver v₀ hψ_one⟩
    rw [prod_primesOverFinset_eq_multiset_prod v₀ K₁ s, hK₁_m,
      Finset.prod_congr rfl fun 𝔭 h𝔭 ↦ by rw [hψ_one 𝔭 h𝔭, one_mul],
      prod_primesOverFinset_eq_multiset_prod v₀ F s, hF_m]
    simp [pow_one, Multiset.replicate_succ]
  · have hσ_ne : σ ≠ 1 := fun h0 ↦ hne1 (by simp [h0])
    have hσ2 : σ ^ 2 = 1 := eG.injective (by simpa [map_pow] using h2)
    have hcardD : Nat.card (MulAction.stabilizer G Q.asIdeal) = 2 := by
      rw [hDQ, Nat.card_zpowers]
      refine (orderOf_eq_iff (by norm_num)).mpr ⟨hσ2, fun m hm hm0 ↦ ?_⟩
      have : m = 1 := by omega
      subst this; simpa using hσ_ne
    obtain ⟨hmK₁, hmF⟩ := stabilizer_card_two_orbits eG A₃ H hcardG hcardA₃ hcardH hA₃_mem
      Q.asIdeal hcardD
    have hK₁_m := (inertiaDeg_multiset_eq_orbits v₀ Q hQv hI H).trans hmK₁
    have hF_m := (inertiaDeg_multiset_eq_orbits v₀ Q hQv hI A₃).trans hmF
    let 𝔭₀ := Q.asIdeal.under (𝓞 F)
    have h𝔭₀_mem : 𝔭₀ ∈ IsDedekindDomain.primesOverFinset v₀.asIdeal (𝓞 F) :=
      (IsDedekindDomain.mem_primesOverFinset_iff v₀.ne_bot (𝓞 F)).mpr ⟨inferInstance, inferInstance⟩
    have hF_card : (IsDedekindDomain.primesOverFinset v₀.asIdeal (𝓞 F)).card = 1 := by
      rw [primesOverFinset_card_eq]; simpa using congrArg Multiset.card hF_m
    have hF_sing : IsDedekindDomain.primesOverFinset v₀.asIdeal (𝓞 F) = {𝔭₀} :=
      (Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr h𝔭₀_mem)
        (by rw [hF_card, Finset.card_singleton])).symm
    have h𝔭₀_deg : 𝔭₀.inertiaDeg (𝓞 ℚ) = 2 := by
      simpa using show 𝔭₀.inertiaDeg (𝓞 ℚ) ∈ ({2} : Multiset ℕ) from
        hF_m ▸ Multiset.mem_map.mpr ⟨⟨𝔭₀, inferInstance, inferInstance⟩, Finset.mem_univ _, rfl⟩
    have h𝔭₀_max : 𝔭₀.IsMaximal := Ring.DimensionLEOne.maximalOfPrime
      (Ideal.ne_bot_of_liesOver_of_ne_bot v₀.ne_bot 𝔭₀) inferInstance
    have hcard_res : Nat.card (𝓞 F ⧸ 𝔭₀) = Ideal.absNorm v₀.asIdeal ^ 2 := by
      have h := Ideal.cardQuot_pow_inertiaDeg (R := 𝓞 ℚ) (S := 𝓞 F) v₀.asIdeal 𝔭₀
      rw [← Ideal.absNorm_apply v₀.asIdeal, h𝔭₀_deg] at h; exact h.symm
    have hψ_val : ψ.character.toMultiplicativeIdealWeight 𝔭₀ = 1 := by
      obtain ⟨φ, hφ⟩ := NumberField.exists_isArithFrobAt F Q.asIdeal Q.ne_bot
      have hσZ : IsArithFrobAt ℤ σ Q.asIdeal :=
        (Ideal.isArithFrobAt_ringOfIntegers_rat_iff σ Q.asIdeal).mp hσ
      have : Q.asIdeal.LiesOver (Ideal.span {((Ideal.absNorm v₀.asIdeal : ℕ) : ℤ)}) :=
        Rat.HeightOneSpectrum.liesOver_span_absNorm v₀ Q.asIdeal
      have : Algebra.IsUnramifiedAt (𝓞 F) Q.asIdeal := hur_allF 𝔭₀ Q.asIdeal
      have hφ1 := NumberField.isArithFrobAt_eq_one_of_pow_eq_one (M := F) hσZ hσ2 hcard_res hφ
      rw [abelian_artinWeight_eval_of_isArithFrobAt ψ₀ 𝔭₀ (hur_allF 𝔭₀) Q.asIdeal φ hφ,
        hφ1, map_one, Units.val_one]
    refine ⟨fun s ↦ ?_, hnot_supp, artinWeight_span_natCast_eq_one_of_primesOver v₀
      fun 𝔭 h𝔭 ↦ (Finset.mem_singleton.mp (hF_sing ▸ h𝔭)) ▸ hψ_val⟩
    rw [prod_primesOverFinset_eq_multiset_prod v₀ K₁ s, hK₁_m, hF_sing, Finset.prod_singleton,
      hψ_val, one_mul, ← Ideal.absNorm_pow_inertiaDeg v₀.asIdeal 𝔭₀, h𝔭₀_deg, Nat.cast_pow]
    simp [pow_one]

private lemma local_eulerFactor_unramified_cycle3 {L : Type} [Field L] [NumberField L]
    [IsGalois ℚ L] (eG : (L ≃ₐ[ℚ] L) ≃* Equiv.Perm (Fin 3)) (A₃ H : Subgroup (L ≃ₐ[ℚ] L))
    (hcardG : Nat.card (L ≃ₐ[ℚ] L) = 6) (hcardA₃ : Nat.card A₃ = 3) (hcardH : Nat.card H = 2)
    (hA₃_mem : ∀ g : L ≃ₐ[ℚ] L, g ∈ A₃ ↔ Equiv.Perm.sign (eG g) = 1) (hA₃_norm : A₃.Normal)
    [IsAbelianGalois (IntermediateField.fixedField A₃) L]
    (ψ₀ : (L ≃ₐ[IntermediateField.fixedField A₃] L) →* ℂˣ)
    (hψ₀_inj : Function.Injective ψ₀) (hψ₀_cube : ψ₀ ^ 3 = 1)
    (v₀ : IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ))
    (Q : IsDedekindDomain.HeightOneSpectrum (𝓞 L)) (hQv : Q.under (𝓞 ℚ) = v₀)
    (hI : Q.asIdeal.inertia (L ≃ₐ[ℚ] L) = ⊥) {σ : L ≃ₐ[ℚ] L}
    (hσ : IsArithFrobAt (𝓞 ℚ) σ Q.asIdeal) (hne1 : eG σ ≠ 1) (h3 : (eG σ) ^ 3 = 1) :
    LocalEulerUnramProps A₃ H ψ₀ v₀ := by
  classical
  let F := IntermediateField.fixedField A₃; let K₁ := IntermediateField.fixedField H
  let ψ := TauCeti.ClassFieldTheory.primitiveArtinCharacter F L ψ₀; let G := L ≃ₐ[ℚ] L
  let p := Ideal.absNorm v₀.asIdeal
  have hp : p.Prime := (ratPrime_absNorm_eq v₀).2
  have _ := IsDedekindDomain.HeightOneSpectrum.under_eq_iff_liesOver.mp hQv
  obtain ⟨hur_allL, hur_allF⟩ := unramified_all_of_inertia_eq_bot A₃ v₀ Q hQv hI
  have hnot_supp := not_mem_conductor_support_of_unramified ψ₀ v₀ hur_allF
  have hDQ : MulAction.stabilizer G Q.asIdeal = Subgroup.zpowers σ :=
    (Ideal.zpowers_eq_stabilizer_of_isArithFrobAt Q.asIdeal hσ).symm
  let _ : Fintype (G ⧸ A₃) := Fintype.ofFinite _
  have hcardGA₃ :=
    fintype_card_quotient_eq A₃ hcardG hcardA₃ (by norm_num : 3 * 2 = 6) (by norm_num)
  let _ : Fintype (MulAction.orbitRel.Quotient (MulAction.stabilizer G Q.asIdeal) (G ⧸ A₃)) :=
    Fintype.ofFinite _
  have hσ_ne : σ ≠ 1 := fun h0 ↦ hne1 (by simp [h0])
  have hσ3 : σ ^ 3 = 1 := eG.injective (by simpa [map_pow] using h3)
  have hcardD : Nat.card (MulAction.stabilizer G Q.asIdeal) = 3 := by
    rw [hDQ, Nat.card_zpowers]
    refine (orderOf_eq_iff (by norm_num)).mpr ⟨hσ3, fun m hm hm0 ↦ ?_⟩
    rcases (by omega : m = 1 ∨ m = 2) with rfl | rfl
    · simpa using hσ_ne
    · exact fun hsq ↦ hσ_ne (by calc σ = σ ^ 3 * (σ ^ 2)⁻¹ := by group
        _ = 1 := by rw [hσ3, hsq]; simp)
  have hDA₃ : MulAction.stabilizer G Q.asIdeal = A₃ := Subgroup.eq_of_le_of_card_ge
    (by
      rw [hDQ, Subgroup.zpowers_le]
      exact (hA₃_mem σ).mpr (perm3_sign_eq_one_of_cube_eq_one _ h3))
    (by rw [hcardD, hcardA₃])
  obtain ⟨hK₁_sing, hP₀_ef⟩ :=
    primesOverFinset_K1_of_A3_le A₃ H hcardG hcardA₃ hcardH v₀ Q hQv (by rw [hDA₃])
  let P₀ := Q.asIdeal.under (𝓞 K₁)
  have hP₀_deg : P₀.inertiaDeg (𝓞 ℚ) = 3 := by
    have h1 := unramified_ramificationIdx_fixedField_eq_one H v₀ Q hQv hI
      ⟨P₀, inferInstance, inferInstance⟩
    rw [h1, one_mul] at hP₀_ef; exact hP₀_ef
  have horb_F1 : ∀ ω : MulAction.orbitRel.Quotient (MulAction.stabilizer G Q.asIdeal) (G ⧸ A₃),
      Nat.card ω.orbit = 1 := fun ω ↦ by
    induction ω using Quotient.inductionOn' with | h y =>
    induction y using QuotientGroup.induction_on with | H τ =>
    rw [MulAction.orbitRel.Quotient.orbit_mk]
    have horb : MulAction.orbit (MulAction.stabilizer G Q.asIdeal) (τ : G ⧸ A₃) =
      {(τ : G ⧸ A₃)} := by
      ext z; simp only [MulAction.mem_orbit_iff, Set.mem_singleton_iff, eq_comm]
      refine ⟨?_, fun hz ↦ hz ▸ ⟨1, (one_smul _ _).symm⟩⟩
      rintro ⟨⟨d, hd⟩, rfl⟩; rw [hDA₃] at hd
      rw [Subgroup.smul_def, MulAction.Quotient.smul_mk, QuotientGroup.eq, smul_eq_mul,
        show (d * τ)⁻¹ * τ = τ⁻¹ * d⁻¹ * τ by group]
      exact hA₃_norm.conj_mem' d⁻¹ (A₃.inv_mem hd) τ
    rw [horb, Nat.card_eq_fintype_card]; simp
  have hcardQ_F : Fintype.card (MulAction.orbitRel.Quotient
      (MulAction.stabilizer G Q.asIdeal) (G ⧸ A₃)) = 2 := by
    have hs := sum_card_orbit_eq_card (G := MulAction.stabilizer G Q.asIdeal) (X := G ⧸ A₃)
    simp_rw [horb_F1] at hs
    simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one] at hs
    exact hs.trans hcardGA₃
  have hF_m := (inertiaDeg_multiset_eq_orbits v₀ Q hQv hI A₃).trans
    (multiset_eq_replicate_one_of_forall_eq_one horb_F1 hcardQ_F)
  have hinf_bot := inf_eq_bot_of_card_three_two A₃ H hcardA₃ hcardH
  obtain ⟨h, hh, hh_ne, hh2, _⟩ := subgroup_card_eq_two_iff_mem H hcardH
  have hh_notA₃ : h ∉ A₃ := fun ha ↦ hh_ne (by
    have : h ∈ A₃ ⊓ H := ⟨ha, hh⟩; rwa [hinf_bot, Subgroup.mem_bot] at this)
  let 𝔭₁ := Q.asIdeal.under (𝓞 F); let 𝔭₂ := (h⁻¹ • Q.asIdeal).under (𝓞 F)
  have : (h⁻¹ • Q.asIdeal).IsPrime := inferInstance
  have : (h⁻¹ • Q.asIdeal).LiesOver v₀.asIdeal := inferInstance
  have h𝔭₁_mem : 𝔭₁ ∈ IsDedekindDomain.primesOverFinset v₀.asIdeal (𝓞 F) :=
    (IsDedekindDomain.mem_primesOverFinset_iff v₀.ne_bot (𝓞 F)).mpr ⟨inferInstance, inferInstance⟩
  have h𝔭₂_mem : 𝔭₂ ∈ IsDedekindDomain.primesOverFinset v₀.asIdeal (𝓞 F) :=
    (IsDedekindDomain.mem_primesOverFinset_iff v₀.ne_bot (𝓞 F)).mpr ⟨inferInstance, inferInstance⟩
  have hne_𝔭 : 𝔭₁ ≠ 𝔭₂ := fun heq ↦ by
    have hcos := (Ideal.primesOverOfCoset_eq_iff v₀.asIdeal Q.asIdeal A₃ (𝓞 F)
      ((1 : G) : G ⧸ A₃) (h : G ⧸ A₃)).mp (Subtype.ext (by
        rw [Ideal.coe_primesOverOfCoset_mk, Ideal.coe_primesOverOfCoset_mk, inv_one, one_smul]
        exact heq))
    obtain ⟨⟨d, hd⟩, hd_eq⟩ := MulAction.mem_orbit_iff.mp hcos
    rw [hDA₃] at hd
    rw [Subgroup.smul_def, MulAction.Quotient.smul_mk, QuotientGroup.eq, smul_eq_mul, mul_one]
      at hd_eq
    exact hh_notA₃ (by simpa using A₃.mul_mem hd_eq hd)
  have hF_card2 : (IsDedekindDomain.primesOverFinset v₀.asIdeal (𝓞 F)).card = 2 := by
    rw [primesOverFinset_card_eq]; simpa using congrArg Multiset.card hF_m
  have hF_pair : IsDedekindDomain.primesOverFinset v₀.asIdeal (𝓞 F) = {𝔭₁, 𝔭₂} :=
    (Finset.eq_of_subset_of_card_le (Finset.insert_subset_iff.mpr ⟨h𝔭₁_mem,
      Finset.singleton_subset_iff.mpr h𝔭₂_mem⟩) (by rw [hF_card2, Finset.card_pair hne_𝔭])).symm
  have h𝔭₁_deg1 : 𝔭₁.inertiaDeg (𝓞 ℚ) = 1 := by
    have hmem : 𝔭₁.inertiaDeg (𝓞 ℚ) ∈ Multiset.replicate 2 1 := by
      rw [← hF_m]; exact Multiset.mem_map.mpr ⟨⟨𝔭₁, inferInstance, inferInstance⟩,
        Finset.mem_univ _, rfl⟩
    exact (Multiset.mem_replicate.mp hmem).2
  have h𝔭₂_deg1 : 𝔭₂.inertiaDeg (𝓞 ℚ) = 1 := by
    have hmem : 𝔭₂.inertiaDeg (𝓞 ℚ) ∈ Multiset.replicate 2 1 := by
      rw [← hF_m]; exact Multiset.mem_map.mpr ⟨⟨𝔭₂, inferInstance, inferInstance⟩,
        Finset.mem_univ _, rfl⟩
    exact (Multiset.mem_replicate.mp hmem).2
  have h𝔭₁_norm : Ideal.absNorm 𝔭₁ = p := by
    rw [← Ideal.absNorm_pow_inertiaDeg v₀.asIdeal 𝔭₁, h𝔭₁_deg1, pow_one]
  have h𝔭₂_norm : Ideal.absNorm 𝔭₂ = p := by
    rw [← Ideal.absNorm_pow_inertiaDeg v₀.asIdeal 𝔭₂, h𝔭₂_deg1, pow_one]
  have h𝔭₁_max : 𝔭₁.IsMaximal := Ring.DimensionLEOne.maximalOfPrime
    (Ideal.ne_bot_of_liesOver_of_ne_bot v₀.ne_bot 𝔭₁) inferInstance
  have h𝔭₂_max : 𝔭₂.IsMaximal := Ring.DimensionLEOne.maximalOfPrime
    (Ideal.ne_bot_of_liesOver_of_ne_bot v₀.ne_bot 𝔭₂) inferInstance
  obtain ⟨τ₁, hτ₁⟩ := NumberField.exists_isArithFrobAt F Q.asIdeal Q.ne_bot
  have hτ₁_res : AlgEquiv.restrictScalars ℚ τ₁ = σ :=
    NumberField.restrictScalars_eq_of_inertiaDeg_eq_one hσ hτ₁ h𝔭₁_deg1
  have hτ₁_ne : τ₁ ≠ 1 := fun h0 ↦ hσ_ne (by rw [← hτ₁_res, h0]; rfl)
  have : Algebra.IsUnramifiedAt (𝓞 ℚ) Q.asIdeal := hur_allL Q.asIdeal
  have hfrob2 : IsArithFrobAt (𝓞 ℚ) σ⁻¹ (h⁻¹ • Q.asIdeal) := by
    have hh_sign := perm3_sign_eq_neg_one_of_sq_eq_one (eG h)
      (fun h0 ↦ hh_ne (eG.injective (by simpa using h0))) (by rw [← map_pow, hh2, map_one])
    have hinv_h : h⁻¹ = h := inv_eq_iff_mul_eq_one.mpr (by rw [← sq, hh2])
    have hconj_inv : h⁻¹ * σ * (h⁻¹)⁻¹ = σ⁻¹ := by
      have hp3 := perm3_conj_eq_inv (eG σ) (eG h) (perm3_sign_eq_one_of_cube_eq_one _ h3) hh_sign
      rw [← map_inv, hinv_h] at hp3; rw [inv_inv, hinv_h]
      exact eG.injective (by simpa [map_mul] using hp3)
    exact hconj_inv ▸ (Ideal.isArithFrobAt_pointwise_smul_iff_eq_conj Q.asIdeal hσ h⁻¹ _).mpr rfl
  obtain ⟨τ₂, hτ₂⟩ := NumberField.exists_isArithFrobAt F (h⁻¹ • Q.asIdeal)
    (Ideal.ne_bot_of_liesOver_of_ne_bot v₀.ne_bot _)
  have hτ₂_eq : τ₂ = τ₁⁻¹ := AlgEquiv.restrictScalars_injective ℚ (by
    rw [NumberField.restrictScalars_eq_of_inertiaDeg_eq_one hfrob2 hτ₂ h𝔭₂_deg1, ← hτ₁_res]; rfl)
  let ζ : ℂ := (ψ₀ τ₁ : ℂ)
  have hψ₁ : ψ.character.toMultiplicativeIdealWeight 𝔭₁ = ζ :=
    abelian_artinWeight_eval_of_isArithFrobAt ψ₀ 𝔭₁ (hur_allF 𝔭₁) Q.asIdeal τ₁ hτ₁
  have hψ₂ : ψ.character.toMultiplicativeIdealWeight 𝔭₂ = ζ⁻¹ := by
    rw [abelian_artinWeight_eval_of_isArithFrobAt ψ₀ 𝔭₂ (hur_allF 𝔭₂) (h⁻¹ • Q.asIdeal) τ₂ hτ₂,
      hτ₂_eq, map_inv, Units.val_inv_eq_inv_val]
  have hζ_ne : ζ ≠ 1 := fun h0 ↦ hτ₁_ne (hψ₀_inj (Units.ext (by simpa [ζ] using h0)))
  have hζ3 : ζ ^ 3 = 1 := by
    have : (ψ₀ ^ 3) τ₁ = 1 := by rw [hψ₀_cube, MonoidHom.one_apply]
    simpa [ζ] using congrArg Units.val this
  have hζ_ne0 : ζ ≠ 0 := fun h0 ↦ by rw [h0, zero_pow (by norm_num)] at hζ3; exact zero_ne_one hζ3
  have hζ_cyc : ζ ^ 2 + ζ + 1 = 0 :=
    (mul_eq_zero.mp (by linear_combination hζ3 : (ζ - 1) * (ζ ^ 2 + ζ + 1) = 0)).resolve_left
      (sub_ne_zero.mpr hζ_ne)
  have hζ_inv : ζ⁻¹ = ζ ^ 2 := mul_left_cancel₀ hζ_ne0 (by
    rw [mul_inv_cancel₀ hζ_ne0, show ζ * ζ ^ 2 = ζ ^ 3 by ring, hζ3])
  refine ⟨fun s ↦ ?_, hnot_supp, artinWeight_span_natCast_eq_one_of_unramified_primes v₀
    (fun 𝔭 _ _ ↦ ?_) (by rw [hF_pair, Finset.prod_pair hne_𝔭, hψ₁, hψ₂, mul_inv_cancel₀ hζ_ne0])⟩
  · rw [hK₁_sing, Finset.prod_singleton, ← Ideal.absNorm_pow_inertiaDeg v₀.asIdeal P₀, hP₀_deg,
      Nat.cast_pow, hF_pair, Finset.prod_pair hne_𝔭, hψ₁, hψ₂, h𝔭₁_norm, h𝔭₂_norm]
    have hpow3 : ((p : ℂ) ^ 3) ^ (-s) = ((p : ℂ) ^ (-s)) ^ 3 := by
      have hp_nonneg : (0 : ℝ) ≤ p := Nat.cast_nonneg p
      have hp2_nonneg : (0 : ℝ) ≤ (p : ℝ) * p := mul_nonneg hp_nonneg hp_nonneg
      rw [show (p : ℂ) ^ 3 = ((p : ℝ) : ℂ) * (((p : ℝ) * p : ℝ) : ℂ) by push_cast; ring,
        Complex.mul_cpow_ofReal_nonneg hp_nonneg hp2_nonneg,
        show (((p : ℝ) * p : ℝ) : ℂ) = ((p : ℝ) : ℂ) * ((p : ℝ) : ℂ) by push_cast; rfl,
        Complex.mul_cpow_ofReal_nonneg hp_nonneg hp_nonneg, Complex.ofReal_natCast]
      ring
    rw [hpow3]
    let x : ℂ := (p : ℂ) ^ (-s)
    have hx : (1 - x ^ 3) = (1 - x) * ((1 - ζ * x) * (1 - ζ⁻¹ * x)) := by
      rw [hζ_inv, show (1 - ζ * x) * (1 - ζ ^ 2 * x) = 1 - (ζ + ζ ^ 2) * x + ζ ^ 3 * x ^ 2 by ring,
        hζ3, show ζ + ζ ^ 2 = -1 by linear_combination hζ_cyc]
      ring
    change (1 - x ^ 3)⁻¹ = (1 - x)⁻¹ * ((1 - ζ * x)⁻¹ * (1 - ζ⁻¹ * x)⁻¹)
    rw [hx, mul_inv, mul_inv]
  · have hp_ne0 : (Ideal.span {(p : ℤ)} : Ideal ℤ) ≠ ⊥ :=
      Ideal.span_singleton_eq_bot.not.mpr (by exact_mod_cast hp.ne_zero)
    have : Fact p.Prime := ⟨hp⟩
    have _ : (Ideal.span {(p : ℤ)} : Ideal ℤ).IsMaximal := Int.ideal_span_isMaximal_of_prime p
    have hmem : 𝔭 ∈ IsDedekindDomain.primesOverFinset v₀.asIdeal (𝓞 F) := by
      rw [← primesOverFinset_span_absNorm_eq v₀ F]
      exact (IsDedekindDomain.mem_primesOverFinset_iff hp_ne0 (𝓞 F)).mpr ⟨inferInstance,
        inferInstance⟩
    exact (Ideal.ramificationIdx_eq_one_iff (R :=
      𝓞 ℚ)).mp (unramified_ramificationIdx_fixedField_eq_one
      A₃ v₀ Q hQv hI ⟨𝔭, (IsDedekindDomain.mem_primesOverFinset_iff v₀.ne_bot (𝓞 F)).mp hmem⟩)

private lemma local_eulerFactor_two_inertia_case {L : Type} [Field L] [NumberField L]
    [IsGalois ℚ L] (eG : (L ≃ₐ[ℚ] L) ≃* Equiv.Perm (Fin 3)) (A₃ H : Subgroup (L ≃ₐ[ℚ] L))
    (hcardG : Nat.card (L ≃ₐ[ℚ] L) = 6) (hcardA₃ : Nat.card A₃ = 3) (hcardH : Nat.card H = 2)
    (hA₃_mem : ∀ g : L ≃ₐ[ℚ] L, g ∈ A₃ ↔ Equiv.Perm.sign (eG g) = 1)
    [IsAbelianGalois (IntermediateField.fixedField A₃) L]
    (ψ₀ : (L ≃ₐ[IntermediateField.fixedField A₃] L) →* ℂˣ)
    (v₀ : IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ))
    (Q : IsDedekindDomain.HeightOneSpectrum (𝓞 L)) (hQv : Q.under (𝓞 ℚ) = v₀)
    (hI2 : Nat.card (Q.asIdeal.inertia (L ≃ₐ[ℚ] L)) = 2) :
    LocalEulerUnramProps A₃ H ψ₀ v₀ := by
  classical
  let F := IntermediateField.fixedField A₃; let K₁ := IntermediateField.fixedField H
  let ψ := TauCeti.ClassFieldTheory.primitiveArtinCharacter F L ψ₀; let G := L ≃ₐ[ℚ] L
  have _ := IsDedekindDomain.HeightOneSpectrum.under_eq_iff_liesOver.mp hQv
  obtain ⟨i, hi, hi_ne, hi2, hI_mem⟩ := subgroup_card_eq_two_iff_mem (Q.asIdeal.inertia G) hI2
  have hD_le_I : MulAction.stabilizer G Q.asIdeal ≤ Q.asIdeal.inertia G := fun d hd ↦ by
    have hd_inv : d⁻¹ • Q.asIdeal = Q.asIdeal :=
      MulAction.mem_stabilizer_iff.mp ((MulAction.stabilizer G Q.asIdeal).inv_mem hd)
    have hmem : i ∈ (d⁻¹ • Q.asIdeal).inertia G := by rwa [hd_inv]
    have hconj : d * i * d⁻¹ ∈ Q.asIdeal.inertia G := by
      simpa using (Ideal.mem_inertia_pointwise_smul_iff).mp hmem
    have heq : d * i * d⁻¹ = i := ((hI_mem _).mp hconj).resolve_left fun h0 ↦ hi_ne (by
      calc i = d⁻¹ * (d * i * d⁻¹) * d := by group
        _ = 1 := by rw [h0]; group)
    rcases perm3_eq_one_or_eq_of_conj_eq (eG i) (eG d)
        (fun h0 ↦ hi_ne (eG.injective (by simpa using h0))) (by rw [← map_pow, hi2, map_one])
        (by simpa [map_mul, map_inv] using congrArg eG heq) with h1 | hi'
    · have hd1 : d = 1 := eG.injective (by simpa using h1)
      rw [hd1]; exact (Q.asIdeal.inertia G).one_mem
    · have hdi : d = i := eG.injective hi'
      rw [hdi]; exact hi
  have hDI : MulAction.stabilizer G Q.asIdeal = Q.asIdeal.inertia G :=
    le_antisymm hD_le_I (Ideal.inertia_le_stabilizer Q.asIdeal)
  have hcardD : Nat.card (MulAction.stabilizer G Q.asIdeal) = 2 := by rw [hDI, hI2]
  have hur_allF : ∀ (𝔭 : Ideal (𝓞 F)) [𝔭.IsPrime] [𝔭.LiesOver v₀.asIdeal]
      (Q' : Ideal (𝓞 L)) [Q'.IsPrime] [Q'.LiesOver 𝔭], Algebra.IsUnramifiedAt (𝓞 F) Q' := by
    intro 𝔭 _ _ Q' _ _
    have : Q'.LiesOver v₀.asIdeal := Ideal.LiesOver.trans Q' 𝔭 v₀.asIdeal
    obtain ⟨τ, hτ⟩ := Q.asIdeal.exists_smul_under_eq (G := G) v₀.asIdeal (𝓞 L) Q'
    have hQ' : Q' = τ • Q.asIdeal := by
      change Ideal.comap (algebraMap (𝓞 L) (𝓞 L)) (τ • Q.asIdeal) = Q' at hτ
      rw [Algebra.algebraMap_self, Ideal.comap_id] at hτ; exact hτ.symm
    subst hQ'
    have hIQ'_card : Nat.card ((τ • Q.asIdeal).inertia G) = 2 := by
      rw [card_inertia_eq_card_conj, hI2]
    obtain ⟨j, _, hj_ne, hj2, hj_mem⟩ := subgroup_card_eq_two_iff_mem _ hIQ'_card
    have hj_notA₃ : j ∉ A₃ := fun ha ↦ by
      have hs := perm3_sign_eq_neg_one_of_sq_eq_one (eG j)
        (fun h0 ↦ hj_ne (eG.injective (by simpa using h0))) (by rw [← map_pow, hj2, map_one])
      rw [hA₃_mem, hs] at ha; revert ha; decide
    have hinf_bot : (τ • Q.asIdeal).inertia G ⊓ A₃ = ⊥ :=
      (Subgroup.eq_bot_iff_forall _).mpr fun g ⟨hgI, hgA⟩ ↦
        (hj_mem g).mp hgI |>.elim id fun hgj ↦ absurd (hgj ▸ hgA) hj_notA₃
    rw [Ideal.isUnramifiedAt_fixedField_iff_inertia_inf_eq_bot, hinf_bot]
  have hnot_supp := not_mem_conductor_support_of_unramified ψ₀ v₀ hur_allF
  have hdeg1_of_H' : ∀ (H' : Subgroup (L ≃ₐ[ℚ] L))
      (P' : v₀.asIdeal.primesOver (𝓞 (IntermediateField.fixedField H'))),
      P'.1.inertiaDeg (𝓞 ℚ) = 1 := fun H' P' ↦ by
    obtain ⟨x, hx⟩ := Ideal.primesOverOfCoset_surjective v₀.asIdeal Q.asIdeal H'
      (𝓞 (IntermediateField.fixedField H')) P'
    induction x using QuotientGroup.induction_on with | H τ =>
    have hP' : P'.1 = (τ⁻¹ • Q.asIdeal).under (𝓞 (IntermediateField.fixedField H')) :=
      (congrArg Subtype.val hx).symm.trans
        (Ideal.coe_primesOverOfCoset_mk v₀.asIdeal Q.asIdeal H' _ τ)
    let Q' := τ⁻¹ • Q.asIdeal
    have : Q'.IsPrime := inferInstance
    have hDI' : MulAction.stabilizer (L ≃ₐ[ℚ] L) Q' = Q'.inertia (L ≃ₐ[ℚ] L) :=
      (Subgroup.eq_of_le_of_card_ge (Ideal.inertia_le_stabilizer Q') (by
        rw [card_inertia_eq_card_conj, card_stabilizer_eq_card_conj, hI2, hcardD])).symm
    have heQ' : Q'.ramificationIdx (𝓞 ℚ) = 2 := by
      rw [← Ideal.card_inertia_eq_ramificationIdx (𝓞 ℚ) (L ≃ₐ[ℚ] L) Q',
        card_inertia_eq_card_conj, hI2]
    have hDQ'_card : Nat.card (MulAction.stabilizer (L ≃ₐ[ℚ] L) Q') = 2 := by
      rw [card_stabilizer_eq_card_conj, hcardD]
    have hfQ' : Q'.inertiaDeg (𝓞 ℚ) = 1 := by
      have hm := Ideal.card_stabilizer_eq_ramificationIdx_mul_inertiaDeg (R := 𝓞 ℚ) (G :=
        L ≃ₐ[ℚ] L) Q'
      rw [hDQ'_card, heQ'] at hm; omega
    have h1 := Ideal.ramificationIdx_under_fixedField_mul_card_inf (K := ℚ) Q' H'
    have h2 := Ideal.ramificationIdx_mul_inertiaDeg_under_fixedField_mul_card_inf (K := ℚ) Q' H'
    rw [hDI'] at h2; rw [hP']
    have heq : (Q'.under (𝓞 (IntermediateField.fixedField H'))).ramificationIdx (𝓞 ℚ) *
        Nat.card ((Q'.inertia (L ≃ₐ[ℚ] L) ⊓ H' : Subgroup (L ≃ₐ[ℚ] L))) *
        (Q'.under (𝓞 (IntermediateField.fixedField H'))).inertiaDeg (𝓞 ℚ) = 2 * 1 := by
      calc _ = (Q'.under (𝓞 (IntermediateField.fixedField H'))).ramificationIdx (𝓞 ℚ) *
              (Q'.under (𝓞 (IntermediateField.fixedField H'))).inertiaDeg (𝓞 ℚ) *
              Nat.card ((Q'.inertia (L ≃ₐ[ℚ] L) ⊓ H' : Subgroup (L ≃ₐ[ℚ] L))) := by ring
        _ = Q'.ramificationIdx (𝓞 ℚ) * Q'.inertiaDeg (𝓞 ℚ) := h2
        _ = 2 * 1 := by rw [heQ', hfQ']
    rw [h1, heQ'] at heq; exact mul_left_cancel₀ (by norm_num : 2 ≠ 0) heq
  obtain ⟨hmK₁, hmF⟩ := stabilizer_card_two_orbits eG A₃ H hcardG hcardA₃ hcardH hA₃_mem
    Q.asIdeal hcardD
  have hcard_K₁ : (IsDedekindDomain.primesOverFinset v₀.asIdeal (𝓞 K₁)).card = 2 := by
    have h1 := congrArg Multiset.card hmK₁
    have h2 := congrArg Multiset.card
      (Ideal.map_card_orbit_stabilizer_eq_map_ramificationIdx_mul_inertiaDeg v₀.asIdeal Q.asIdeal H
        (𝓞 K₁))
    simp only [Multiset.card_map, Finset.card_val, Finset.card_univ] at h1 h2
    have hc : ({1, 2} : Multiset ℕ).card = 2 := by decide
    rw [primesOverFinset_card_eq, Finset.card_univ]; exact h2.symm.trans (by convert h1.trans hc)
  have hK₁_m : (Finset.univ : Finset (v₀.asIdeal.primesOver (𝓞 K₁))).val.map
      (fun P' ↦ P'.1.inertiaDeg (𝓞 ℚ)) = Multiset.replicate 2 1 :=
    multiset_eq_replicate_one_of_forall_eq_one (hdeg1_of_H' H)
      (by rw [← Finset.card_univ, ← primesOverFinset_card_eq, hcard_K₁])
  have hcard_F : (IsDedekindDomain.primesOverFinset v₀.asIdeal (𝓞 F)).card = 1 := by
    have h1 := congrArg Multiset.card hmF
    have h2 := congrArg Multiset.card
      (Ideal.map_card_orbit_stabilizer_eq_map_ramificationIdx_mul_inertiaDeg v₀.asIdeal Q.asIdeal A₃
        (𝓞 F))
    simp only [Multiset.card_map, Finset.card_val, Finset.card_univ] at h1 h2
    have hc : ({2} : Multiset ℕ).card = 1 := by decide
    rw [primesOverFinset_card_eq, Finset.card_univ]; exact h2.symm.trans (by convert h1.trans hc)
  let 𝔭₀ := Q.asIdeal.under (𝓞 F)
  have h𝔭₀_mem : 𝔭₀ ∈ IsDedekindDomain.primesOverFinset v₀.asIdeal (𝓞 F) :=
    (IsDedekindDomain.mem_primesOverFinset_iff v₀.ne_bot (𝓞 F)).mpr ⟨inferInstance, inferInstance⟩
  have hF_sing : IsDedekindDomain.primesOverFinset v₀.asIdeal (𝓞 F) = {𝔭₀} :=
    (Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr h𝔭₀_mem)
      (by rw [hcard_F, Finset.card_singleton])).symm
  have h𝔭₀_max : 𝔭₀.IsMaximal := Ring.DimensionLEOne.maximalOfPrime
    (Ideal.ne_bot_of_liesOver_of_ne_bot v₀.ne_bot 𝔭₀) inferInstance
  have hψ_val : ψ.character.toMultiplicativeIdealWeight 𝔭₀ = 1 := by
    obtain ⟨φ, hφ⟩ := NumberField.exists_isArithFrobAt F Q.asIdeal Q.ne_bot
    have hst1 : Nat.card (MulAction.stabilizer (L ≃ₐ[F] L) Q.asIdeal) = 1 := by
      rw [Ideal.card_stabilizer_fixedField_eq_card_inf, inf_comm,
        inf_eq_bot_of_card_three_two A₃ (MulAction.stabilizer G Q.asIdeal) hcardA₃ hcardD,
        Nat.card_eq_one_iff_exists]
      exact ⟨1, fun x ↦ Subsingleton.elim x 1⟩
    have hφ1 : φ = 1 := by
      obtain ⟨x, hx⟩ := Nat.card_eq_one_iff_exists.mp hst1
      exact congrArg Subtype.val ((hx ⟨φ, hφ.mem_stabilizer⟩).trans (hx 1).symm)
    rw [abelian_artinWeight_eval_of_isArithFrobAt ψ₀ 𝔭₀ (hur_allF 𝔭₀) Q.asIdeal φ hφ,
      hφ1, map_one, Units.val_one]
  refine ⟨fun s ↦ ?_, hnot_supp, artinWeight_span_natCast_eq_one_of_primesOver v₀
    fun 𝔭 h𝔭 ↦ (Finset.mem_singleton.mp (hF_sing ▸ h𝔭)) ▸ hψ_val⟩
  rw [prod_primesOverFinset_eq_multiset_prod v₀ K₁ s, hK₁_m, hF_sing, Finset.prod_singleton,
    hψ_val, one_mul, ← Ideal.absNorm_pow_inertiaDeg v₀.asIdeal 𝔭₀,
    hdeg1_of_H' A₃ ⟨𝔭₀, inferInstance, inferInstance⟩, pow_one]
  simp [pow_one, Multiset.replicate_succ]

private lemma local_eulerFactor_three_inertia_case {L : Type} [Field L] [NumberField L]
    [IsGalois ℚ L] (eG : (L ≃ₐ[ℚ] L) ≃* Equiv.Perm (Fin 3)) (A₃ H : Subgroup (L ≃ₐ[ℚ] L))
    (hcardG : Nat.card (L ≃ₐ[ℚ] L) = 6) (hcardA₃ : Nat.card A₃ = 3) (hcardH : Nat.card H = 2)
    (hA₃_mem : ∀ g : L ≃ₐ[ℚ] L, g ∈ A₃ ↔ Equiv.Perm.sign (eG g) = 1) (hA₃_norm : A₃.Normal)
    [IsAbelianGalois (IntermediateField.fixedField A₃) L]
    (ψ₀ : (L ≃ₐ[IntermediateField.fixedField A₃] L) →* ℂˣ) (hψ₀_inj : Function.Injective ψ₀)
    (v₀ : IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ))
    (Q : IsDedekindDomain.HeightOneSpectrum (𝓞 L)) (hQv : Q.under (𝓞 ℚ) = v₀)
    (hI36 : Nat.card (Q.asIdeal.inertia (L ≃ₐ[ℚ] L)) = 3 ∨
      Nat.card (Q.asIdeal.inertia (L ≃ₐ[ℚ] L)) = 6) :
    let F := IntermediateField.fixedField A₃; let K₁ := IntermediateField.fixedField H
    let ψ := TauCeti.ClassFieldTheory.primitiveArtinCharacter F L ψ₀
    LocalEulerEq F K₁ ψ v₀ ∧
    (∀ 𝔭 : IsDedekindDomain.HeightOneSpectrum (𝓞 F), 𝔭.under (𝓞 ℚ) = v₀ →
      𝔭.asIdeal ∣ ψ.conductor.finitePart) := by
  classical
  intro F K₁ ψ; let G := L ≃ₐ[ℚ] L
  have _ := IsDedekindDomain.HeightOneSpectrum.under_eq_iff_liesOver.mp hQv
  have hA₃_le_I : A₃ ≤ Q.asIdeal.inertia G := by
    rcases hI36 with h3 | h6
    · have hI_le : Q.asIdeal.inertia G ≤ A₃ := fun x hx ↦ (hA₃_mem x).mpr
        (perm3_sign_eq_one_of_cube_eq_one (eG x) (by
          have hx3 : x ^ 3 = 1 := congrArg Subtype.val
            (h3 ▸ pow_card_eq_one' : (⟨x, hx⟩ : Q.asIdeal.inertia G) ^ 3 = 1)
          rw [← map_pow, hx3, map_one]))
      exact (Subgroup.eq_of_le_of_card_ge hI_le (by rw [h3, hcardA₃])).ge
    · rw [Subgroup.eq_top_of_card_eq _ (h6.trans hcardG.symm)]; exact le_top
  obtain ⟨hK₁_sing, hP₀_ef⟩ := primesOverFinset_K1_of_A3_le A₃ H hcardG hcardA₃ hcardH v₀ Q hQv
    (hA₃_le_I.trans (Ideal.inertia_le_stabilizer Q.asIdeal))
  let P₀ := Q.asIdeal.under (𝓞 K₁)
  have hinf_bot := inf_eq_bot_of_card_three_two A₃ H hcardA₃ hcardH
  have hP₀_ram : P₀.ramificationIdx (𝓞 ℚ) = 3 := by
    dsimp only [P₀, K₁]
    have hmul := Ideal.ramificationIdx_under_fixedField_mul_card_inf (K := ℚ) Q.asIdeal H
    have hQ_ram : Q.asIdeal.ramificationIdx (𝓞 ℚ) = Nat.card (Q.asIdeal.inertia G) :=
      (Ideal.card_inertia_eq_ramificationIdx (𝓞 ℚ) G Q.asIdeal).symm
    rcases hI36 with h3 | h6
    · have hI_eq : Q.asIdeal.inertia G = A₃ :=
        (Subgroup.eq_of_le_of_card_ge hA₃_le_I (by rw [h3, hcardA₃])).symm
      rw [hI_eq, hinf_bot, show Nat.card (⊥ : Subgroup G) = 1 from by
          rw [Nat.card_eq_one_iff_exists]; exact ⟨1, fun a ↦ Subsingleton.elim a 1⟩,
        mul_one, hQ_ram, h3] at hmul; exact hmul
    · have hI_top : Q.asIdeal.inertia G = ⊤ := Subgroup.eq_top_of_card_eq _ (h6.trans hcardG.symm)
      rw [show Nat.card ((Q.asIdeal.inertia G ⊓ H : Subgroup G)) = 2 by
        rw [hI_top, top_inf_eq, hcardH], hQ_ram, h6] at hmul; omega
  have hP₀_deg : P₀.inertiaDeg (𝓞 ℚ) = 1 := mul_left_cancel₀ (by norm_num : 3 ≠ 0)
    (by simpa [P₀, K₁, hP₀_ram] using hP₀_ef)
  have hP₀_norm : Ideal.absNorm P₀ = Ideal.absNorm v₀.asIdeal := by
    rw [← Ideal.absNorm_pow_inertiaDeg v₀.asIdeal P₀, hP₀_deg, pow_one]
  have hdvd : ∀ 𝔭 : IsDedekindDomain.HeightOneSpectrum (𝓞 F), 𝔭.under (𝓞 ℚ) = v₀ →
      𝔭.asIdeal ∣ ψ.conductor.finitePart := fun 𝔭 h𝔭v ↦ by
    have _ := IsDedekindDomain.HeightOneSpectrum.under_eq_iff_liesOver.mp h𝔭v
    obtain ⟨x, hx⟩ := Ideal.primesOverOfCoset_surjective v₀.asIdeal Q.asIdeal A₃ (𝓞 F)
      ⟨𝔭.asIdeal, 𝔭.isPrime, inferInstance⟩
    induction x using QuotientGroup.induction_on with | H τ =>
    have h𝔭eq : 𝔭.asIdeal = (τ⁻¹ • Q.asIdeal).under (𝓞 F) :=
      (congrArg Subtype.val hx).symm.trans
        (Ideal.coe_primesOverOfCoset_mk v₀.asIdeal Q.asIdeal A₃ _ τ)
    let Q' := τ⁻¹ • Q.asIdeal
    have : Q'.IsPrime := inferInstance; have : Q'.LiesOver 𝔭.asIdeal := ⟨h𝔭eq⟩
    have hA₃_le' : A₃ ≤ Q'.inertia G := fun a ha ↦ by
      rw [Ideal.mem_inertia_pointwise_smul_iff, inv_inv]; exact hA₃_le_I (hA₃_norm.conj_mem a ha τ)
    have hram_F : ¬ Algebra.IsUnramifiedAt (𝓞 F) Q' := fun hur ↦ by
      rw [Ideal.isUnramifiedAt_fixedField_iff_inertia_inf_eq_bot, inf_eq_right.mpr hA₃_le'] at hur
      have : Nat.card A₃ = 1 := by
        rw [hur, Nat.card_eq_one_iff_exists]; exact ⟨1, fun x ↦ Subsingleton.elim x 1⟩
      omega
    have hsupp :=
      (TauCeti.ClassFieldTheory.isAdmissibleModulus_abelianConductor F L).mem_support_of_ramified
        𝔭 Q' hram_F
    rw [← TauCeti.ClassFieldTheory.conductor_primitiveArtinCharacter_of_injective (K := F) (L := L)
      hψ₀_inj] at hsupp
    exact (TauCeti.GlobalNumberFields.Modulus.mem_support_iff ψ.conductor 𝔭).mp hsupp
  refine ⟨fun s ↦ ?_, hdvd⟩
  rw [hK₁_sing, Finset.prod_singleton, hP₀_norm]
  have hF_prod : ∏ 𝔭 ∈ IsDedekindDomain.primesOverFinset v₀.asIdeal (𝓞 F),
      (1 - ψ.character.toMultiplicativeIdealWeight 𝔭 * (Ideal.absNorm 𝔭 : ℂ) ^ (-s))⁻¹ = 1 :=
    Finset.prod_eq_one fun 𝔭 h𝔭 ↦ by
      have h𝔭m := (IsDedekindDomain.mem_primesOverFinset_iff v₀.ne_bot (𝓞 F)).mp h𝔭
      have : 𝔭.LiesOver v₀.asIdeal := h𝔭m.2
      let vF : IsDedekindDomain.HeightOneSpectrum (𝓞 F) :=
        ⟨𝔭, h𝔭m.1, Ideal.ne_bot_of_liesOver_of_ne_bot v₀.ne_bot 𝔭⟩
      have hvF_supp : vF ∈ ψ.conductor.support :=
        (TauCeti.GlobalNumberFields.Modulus.mem_support_iff ψ.conductor vF).mpr
          (hdvd vF (IsDedekindDomain.HeightOneSpectrum.under_eq_iff_liesOver.mpr h𝔭m.2))
      have hnot_prime : ¬ Ideal.IsPrimeTo 𝔭 (ψ.conductor.support : Set _) := fun hp ↦
        (Ideal.isPrimeTo_iff.mp hp).2 vF hvF_supp dvd_rfl
      rw [RayClassCharacter.toMultiplicativeIdealWeight_apply_of_not_isPrimeTo
        ψ.character hnot_prime]
      simp
  rw [hF_prod, mul_one]

/-- Prime-by-prime local Euler factor match and conductor-support dichotomy in an `S₃` Galois
closure `L / ℚ` with quadratic subfield `F = L^{A₃}` and cubic subfield `K₁ = L^H`. -/
theorem local_eulerFactor_and_ramification_at_ratPrime {L : Type} [Field L] [NumberField L]
    [IsGalois ℚ L] (eG : (L ≃ₐ[ℚ] L) ≃* Equiv.Perm (Fin 3)) (A₃ H : Subgroup (L ≃ₐ[ℚ] L))
    (hcardG : Nat.card (L ≃ₐ[ℚ] L) = 6) (hcardA₃ : Nat.card A₃ = 3) (hcardH : Nat.card H = 2)
    (hA₃_mem : ∀ g : L ≃ₐ[ℚ] L, g ∈ A₃ ↔ Equiv.Perm.sign (eG g) = 1) (hA₃_norm : A₃.Normal)
    [IsAbelianGalois (IntermediateField.fixedField A₃) L]
    (ψ₀ : (L ≃ₐ[IntermediateField.fixedField A₃] L) →* ℂˣ)
    (hψ₀_inj : Function.Injective ψ₀) (hψ₀_cube : ψ₀ ^ 3 = 1)
    (v₀ : IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ)) :
    let F := IntermediateField.fixedField A₃; let K₁ := IntermediateField.fixedField H
    let ψ := TauCeti.ClassFieldTheory.primitiveArtinCharacter F L ψ₀
    (∀ s : ℂ, ∏ P' ∈ IsDedekindDomain.primesOverFinset v₀.asIdeal (𝓞 K₁),
        (1 - (Ideal.absNorm P' : ℂ) ^ (-s))⁻¹ =
      (1 - (Ideal.absNorm v₀.asIdeal : ℂ) ^ (-s))⁻¹ *
        ∏ 𝔭 ∈ IsDedekindDomain.primesOverFinset v₀.asIdeal (𝓞 F),
          (1 - ψ.character.toMultiplicativeIdealWeight 𝔭 * (Ideal.absNorm 𝔭 : ℂ) ^ (-s))⁻¹) ∧
    ((∀ 𝔭 : IsDedekindDomain.HeightOneSpectrum (𝓞 F), 𝔭.under (𝓞 ℚ) = v₀ →
        𝔭 ∉ ψ.conductor.support) ∧
      ψ.character.toMultiplicativeIdealWeight
        (Ideal.span {((Ideal.absNorm v₀.asIdeal : ℕ) : 𝓞 F)}) = 1 ∨
     (∀ 𝔭 : IsDedekindDomain.HeightOneSpectrum (𝓞 F), 𝔭.under (𝓞 ℚ) = v₀ →
        𝔭.asIdeal ∣ ψ.conductor.finitePart)) := by
  intro F K₁ ψ
  obtain ⟨Q₀, hQ₀max, hQ₀under⟩ := Ideal.exists_ideal_over_maximal_of_isIntegral (S := 𝓞 L)
    v₀.asIdeal fun x hx ↦ by
      rw [RingHom.mem_ker] at hx
      rw [(FaithfulSMul.algebraMap_injective (𝓞 ℚ) (𝓞 L)) (hx.trans (map_zero _).symm)]
      exact Submodule.zero_mem _
  have hQ₀l : Q₀.LiesOver v₀.asIdeal := ⟨hQ₀under.symm⟩
  let Q : IsDedekindDomain.HeightOneSpectrum (𝓞 L) :=
    ⟨Q₀, hQ₀max.isPrime, Ideal.ne_bot_of_liesOver_of_ne_bot v₀.ne_bot Q₀⟩
  have hQv : Q.under (𝓞 ℚ) = v₀ :=
    IsDedekindDomain.HeightOneSpectrum.under_eq_iff_liesOver.mpr hQ₀l
  have hdvd : Nat.card (Q.asIdeal.inertia (L ≃ₐ[ℚ] L)) ∣ 6 := by
    rw [← hcardG]; exact Subgroup.card_subgroup_dvd_card _
  have hpos : 0 < Nat.card (Q.asIdeal.inertia (L ≃ₐ[ℚ] L)) := Nat.card_pos
  have hcases : Nat.card (Q.asIdeal.inertia (L ≃ₐ[ℚ] L)) = 1 ∨
      Nat.card (Q.asIdeal.inertia (L ≃ₐ[ℚ] L)) = 2 ∨
      Nat.card (Q.asIdeal.inertia (L ≃ₐ[ℚ] L)) = 3 ∨
      Nat.card (Q.asIdeal.inertia (L ≃ₐ[ℚ] L)) = 6 := by
    have hle := Nat.le_of_dvd (by norm_num) hdvd
    have h4 : Nat.card (Q.asIdeal.inertia (L ≃ₐ[ℚ] L)) ≠ 4 := fun h ↦ by
      rw [h] at hdvd; revert hdvd; decide
    have h5 : Nat.card (Q.asIdeal.inertia (L ≃ₐ[ℚ] L)) ≠ 5 := fun h ↦ by
      rw [h] at hdvd; revert hdvd; decide
    omega
  rcases hcases with h1 | h2 | h36
  · have hI := Subgroup.eq_bot_of_card_eq _ h1
    obtain ⟨σ, hσ⟩ := NumberField.exists_isArithFrobAt ℚ Q.asIdeal Q.ne_bot
    rcases perm3_pow_cases (eG σ) with h1' | ⟨hne1, h2'⟩ | ⟨hne1, h3'⟩
    · obtain ⟨hE, hns, hsp⟩ := local_eulerFactor_unramified_split_or_inert eG A₃ H hcardG hcardA₃
        hcardH hA₃_mem ψ₀ v₀ Q hQv hI hσ (Or.inl h1')
      exact ⟨hE, Or.inl ⟨hns, hsp⟩⟩
    · obtain ⟨hE, hns, hsp⟩ := local_eulerFactor_unramified_split_or_inert eG A₃ H hcardG hcardA₃
        hcardH hA₃_mem ψ₀ v₀ Q hQv hI hσ (Or.inr ⟨hne1, h2'⟩)
      exact ⟨hE, Or.inl ⟨hns, hsp⟩⟩
    · obtain ⟨hE, hns, hsp⟩ := local_eulerFactor_unramified_cycle3 eG A₃ H hcardG hcardA₃ hcardH
        hA₃_mem hA₃_norm ψ₀ hψ₀_inj hψ₀_cube v₀ Q hQv hI hσ hne1 h3'
      exact ⟨hE, Or.inl ⟨hns, hsp⟩⟩
  · obtain ⟨hE, hns, hsp⟩ := local_eulerFactor_two_inertia_case eG A₃ H hcardG hcardA₃ hcardH
      hA₃_mem ψ₀ v₀ Q hQv h2
    exact ⟨hE, Or.inl ⟨hns, hsp⟩⟩
  · obtain ⟨hE, hd⟩ := local_eulerFactor_three_inertia_case eG A₃ H hcardG hcardA₃ hcardH
      hA₃_mem hA₃_norm ψ₀ hψ₀_inj v₀ Q hQv h36
    exact ⟨hE, Or.inr hd⟩

end PaperLib.NumberField
