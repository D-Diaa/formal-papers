/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
-/
module

public import PaperLib.Algebra.KTheory.BassMilnorSerre.MennickeRayChar

import PaperLib.Algebra.KTheory.BassMilnorSerre.WhiteheadMennicke
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.NumberTheory.NumberField.Units.Basic
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import TauCeti.FieldTheory.Galois.Abelian.Basic
import TauCeti.FieldTheory.Kummer.Cyclic
import TauCeti.NumberTheory.Chebotarev.Density.Chebotarev
import TauCeti.NumberTheory.ClassFieldTheory.ClassFields.RayClassField
import TauCeti.NumberTheory.NumberField.Frobenius
import TauCeti.NumberTheory.NumberField.Frobenius.Restriction
import TauCeti.RingTheory.Frobenius.PowerResidue

/-!
# Triviality of Full-Level `SK_1(𝓞 K)` over Number Fields via Chebotarev and Kummer Ramification

Proves under standard Lean axioms (`[propext, Classical.choice, Quot.sound]`, `0` megatheorems)
that `elemSubgroup N (𝓞 K) = ⊤` inside `Matrix.SpecialLinearGroup (Fin N) (𝓞 K)` (`4 ≤ N`) for
every number field `K : Type`:

1. **Unconditional Local Mennicke Character Vanishing (`localMennickeChar_eq_one_of_prime_hom` and
   general commutative-group target `φ : SL_N(𝓞 K) →* M`)**:
   for any commutative group `M` and homomorphism `φ : SL_N(𝓞 K) →* M` (`4 ≤ N`) killing
   `elemSubgroup N (𝓞 K)`, every local tame character `localMennickeChar hN φ hφ v₀` is trivial.
   Assuming `p ∣ orderOf (localMennickeChar hN φ hφ v₀ u₀)` for a prime `p`, let `e ≥ 0` be
   maximal with `μ_{p^e} ⊂ K`, and extract a surjective prime-order character `χ` on the finite
   image of `mennickeRayHom`:
   - **Case A (`e = 0`, `¬ ∃ ζ : K, IsPrimitiveRoot ζ p`)**: adjoins a primitive `p`-th root of
     unity `ζ_sep ∈ SeparableClosure K`, uses `Nat.Coprime p (Nat.card Gal(K⟮ζ_sep⟯ / K))` to find
     `γ ∈ Gal((rayClassField 𝔪_b ⊔ K⟮ζ_sep⟯) / K)` moving `ζ_sep` while mapping nontrivially under
     `χ ∘ mennickeRayHom`, and applies Chebotarev density to obtain a prime `v` where
     `p ∤ |(𝓞 K ⧸ v)ˣ|` yet `χ (localMennickeChar ... v (b mod v)) ≠ 1`.
   - **Case B (`e ≥ 1`, `μ_{p^e} ⊂ K`, `μ_{p^{e+1}} ⊄ K`)**: picks `v₁ ∣ p` (`v₁ ≠ v₀`) and a
     Chebotarev prime `v₂ ∤ p` (`v₂ ≠ v₀`) with `p^{e+1} ∤ |(𝓞 K ⧸ v₂)ˣ|`, lifts `u₀` via CRT to
     `b ∈ 𝓞 K` with `b ≡ u₀ mod v₀`, `b - 1 ∈ v₁ \ v₁^2`, and `b ≡ 1 mod v₂`. Wild ramification at
     `v₁` gives `K(b^{1/p}) ⊈ rayClassField 𝔪_b` and Frobenius splitting at `v₂` gives
     `K(ζ_{p^{e+1}}) ⊈ K(b^{1/p^e})`. By cyclic subgroup uniqueness and the two-subgroup union
     lemma, some `γ ∈ Gal((rayClassField 𝔪_b ⊔ K(ζ_{p^{e+1}}) ⊔ K(b^{1/p^e})) / K)` fixes
     `K(b^{1/p^e})`, moves `ζ_{p^{e+1}}`, and maps nontrivially under `χ ∘ mennickeRayHom`.
     Chebotarev produces `v ∤ p b` where `b mod v` is a `p^e`-th power while
     `p^{e+1} ∤ |(𝓞 K ⧸ v)ˣ|`, forcing `(b mod v)^m = 1` for the `p`-free part `m` of
     `|(𝓞 K ⧸ v)ˣ|`, a contradiction.
2. **Global Elementary Generation (`elemSubgroup_eq_top_of_finite_quot`,
   `elemSubgroup_eq_top`, `elemSubgroup_twelve_eq_top`)**:
   applies local vanishing directly to the abelian quotient `SL_N(𝓞 K) ⧸ elemSubgroup N (𝓞 K)`
   together with `hom_eq_one_of_forall_localMennickeChar_eq_one` to prove
   `elemSubgroup N (𝓞 K) = ⊤` for all `4 ≤ N` (and in particular `N = 12`).
-/

public noncomputable section

open IsDedekindDomain IntermediateField Matrix NumberField Polynomial UniqueFactorizationMonoid
open PaperLib.Algebra.KTheory.GarlandSiegel.SteinbergBarComplex
open PaperLib.Algebra.KTheory.BassMilnorSerre.MennickeRayChar
open TauCeti.ClassFieldTheory TauCeti.GlobalNumberFields
open scoped BigOperators commutatorElement NumberField

namespace PaperLib.Algebra.KTheory.BassMilnorSerre.SpecialK1Trivial

/-! ### 1. Finite Prime Avoidance, Tower Restriction, and Frobenius Matching -/

private theorem numberField_of_finiteDimensional (K : Type) [Field K] [NumberField K]
    (F : Type*) [Field F] [Algebra K F] [FiniteDimensional K F] : NumberField F :=
  have _ : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have _ : FiniteDimensional ℚ F := Module.Finite.trans K F
  ⟨⟩

private def restrictNormalOfLe {K : Type} [Field K]
    {E F : IntermediateField K (SeparableClosure K)} [Normal K E]
    (h : E ≤ F) : (F ≃ₐ[K] F) →* (E ≃ₐ[K] E) :=
  let _ : Algebra E F := (IntermediateField.inclusion h).toRingHom.toAlgebra
  have _ : IsScalarTower K E F := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  AlgEquiv.restrictNormalHom (F := K) (K₁ := F) E

private theorem restrictNormalOfLe_surjective {K : Type} [Field K]
    {E F : IntermediateField K (SeparableClosure K)} [Normal K E] [Normal K F]
    (h : E ≤ F) : Function.Surjective (restrictNormalOfLe h) := by
  let _ : Algebra E F := (IntermediateField.inclusion h).toRingHom.toAlgebra
  have _ : IsScalarTower K E F := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  exact AlgEquiv.restrictNormalHom_surjective F

private theorem restrictNormalOfLe_commutes {K : Type} [Field K]
    {E F : IntermediateField K (SeparableClosure K)} [Normal K E]
    (h : E ≤ F) (σ : F ≃ₐ[K] F) (x : E) :
    IntermediateField.inclusion h (restrictNormalOfLe h σ x) =
      σ (IntermediateField.inclusion h x) := by
  let _ : Algebra E F := (IntermediateField.inclusion h).toRingHom.toAlgebra
  have _ : IsScalarTower K E F := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  exact AlgEquiv.restrictNormal_commutes σ E x

private theorem isArithFrobAt_restrictNormalOfLe {K : Type} [Field K]
    {E F : IntermediateField K (SeparableClosure K)} [Normal K E]
    (h : E ≤ F) (v : Ideal (𝓞 K)) {Q : Ideal (𝓞 F)} [Q.IsPrime] [Q.LiesOver v]
    {σ : F ≃ₐ[K] F} (hσ : IsArithFrobAt (𝓞 K) σ Q) :
    ∃ (P : Ideal (𝓞 E)), P.IsPrime ∧ P.under (𝓞 K) = v ∧
      IsArithFrobAt (𝓞 K) (restrictNormalOfLe h σ) P := by
  let _ : Algebra E F := (IntermediateField.inclusion h).toRingHom.toAlgebra
  have _ : IsScalarTower K E F := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let P : Ideal (𝓞 E) := Q.under (𝓞 E)
  have hP_prime : P.IsPrime := Ideal.IsPrime.under (𝓞 E) Q
  have hP_over : P.under (𝓞 K) = v :=
    (Ideal.under_under (B := 𝓞 E) Q).trans (Ideal.LiesOver.over (P := Q) (p := v)).symm
  exact ⟨P, hP_prime, hP_over, hσ.restrictNormal⟩

private theorem finite_primes_containing {K : Type} [Field K] [NumberField K]
    {x : 𝓞 K} (hx0 : x ≠ 0) :
    {v : HeightOneSpectrum (𝓞 K) | x ∈ v.asIdeal}.Finite := by
  classical
  have hIa : Ideal.span {x} ≠ ⊥ := Ideal.span_singleton_eq_bot.not.mpr hx0
  let S := (normalizedFactors (Ideal.span {x})).toFinset
  let f : {v : HeightOneSpectrum (𝓞 K) // x ∈ v.asIdeal} → S := fun ⟨v, hv⟩ ↦
    ⟨v.asIdeal, by
      have hdvd : v.asIdeal ∣ Ideal.span {x} :=
        Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem v.asIdeal).mpr hv)
      have hirr := (Ideal.prime_of_isPrime v.ne_bot v.isPrime).irreducible
      obtain ⟨q, hq_mem, hassoc⟩ := exists_mem_normalizedFactors_of_dvd hIa hirr hdvd
      rw [← associated_iff_eq.mp hassoc] at hq_mem
      exact Multiset.mem_toFinset.mpr hq_mem⟩
  have _ : Finite {v : HeightOneSpectrum (𝓞 K) // x ∈ v.asIdeal} :=
    Finite.of_injective f fun ⟨v₁, _⟩ ⟨v₂, _⟩ h ↦
      Subtype.ext (HeightOneSpectrum.ext (congrArg Subtype.val h))
  exact Set.toFinite _

private theorem exists_frob_prime_avoiding {K : Type} [Field K] [NumberField K]
    {L : Type*} [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
    (γ : L ≃ₐ[K] L) {b : 𝓞 K} (hb0 : b ≠ 0) {p : ℕ} (hp : p.Prime) :
    ∃ (v : HeightOneSpectrum (𝓞 K)) (Q : v.asIdeal.primesOver (𝓞 L)),
      b ∉ v.asIdeal ∧ (p : 𝓞 K) ∉ v.asIdeal ∧ IsArithFrobAt (𝓞 K) γ Q.1 := by
  have hp0 : (p : 𝓞 K) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hBad : ({v : HeightOneSpectrum (𝓞 K) | b ∈ v.asIdeal} ∪
      {v : HeightOneSpectrum (𝓞 K) | (p : 𝓞 K) ∈ v.asIdeal}).Finite :=
    (finite_primes_containing hb0).union (finite_primes_containing hp0)
  have hInf := NumberField.Chebotarev.infinite_frobeniusPrimeSet K L (ConjClasses.mk γ)
  obtain ⟨v, hv_frob, hv_not_bad⟩ := (hInf.sdiff hBad).nonempty
  obtain ⟨Q, hQ⟩ := NumberField.Chebotarev.exists_isArithFrobAt_of_mem_frobeniusPrimeSet_mk hv_frob
  exact ⟨v, Q, fun h ↦ hv_not_bad (Or.inl h), fun h ↦ hv_not_bad (Or.inr h), hQ⟩

private theorem isCoprime_of_isMaximal_not_le {R : Type*} [CommRing R] {P J : Ideal R}
    (hP : P.IsMaximal) (hnot : ¬ (J ≤ P)) : IsCoprime P J := by
  refine Ideal.isCoprime_iff_sup_eq.mpr ?_
  by_contra hne_top
  exact hnot (le_sup_right.trans (hP.eq_of_le hne_top le_sup_left).symm.le)

private theorem exists_add_eq_one_of_isCoprime {R : Type*} [CommRing R] {I J : Ideal R}
    (hcop : IsCoprime I J) : ∃ x ∈ I, ∃ y ∈ J, x + y = 1 := by
  have h1 : (1 : R) ∈ I ⊔ J := (Ideal.isCoprime_iff_sup_eq.mp hcop) ▸ Submodule.mem_top
  obtain ⟨x, hx, y, hy, hxy⟩ := Submodule.mem_sup.mp h1
  exact ⟨x, hx, y, hy, hxy⟩

private theorem adjoin_val_eq_top {K : Type} [Field K] (s : SeparableClosure K) :
    let L : IntermediateField K (SeparableClosure K) := K⟮s⟯
    K⟮(⟨s, IntermediateField.mem_adjoin_simple_self K s⟩ : L)⟯ = (⊤ : IntermediateField K L) := by
  intro L
  let θ : L := ⟨s, IntermediateField.mem_adjoin_simple_self K s⟩
  have hle : L ≤ K⟮θ⟯.map L.val :=
    IntermediateField.adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr
      ⟨θ, IntermediateField.mem_adjoin_simple_self K θ, rfl⟩)
  rw [eq_top_iff]
  intro x _
  obtain ⟨y, hy, hyx⟩ := hle x.2
  exact L.val.injective hyx ▸ hy

private theorem surjective_of_prime_card_nontrivial {G : Type*} [Group G] {p : ℕ}
    (hp : p.Prime) (α : G →* Multiplicative (ZMod p)) (hne : ∃ g : G, α g ≠ 1) :
    Function.Surjective α := by
  have _ : Fact p.Prime := ⟨hp⟩
  obtain ⟨g₀, hg₀⟩ := hne
  have h1_lt : 1 < Nat.card α.range :=
    (Finite.one_lt_card_iff_nontrivial (α := α.range)).mpr
      ⟨⟨⟨α g₀, ⟨g₀, rfl⟩⟩, 1, fun h ↦ hg₀ (congrArg Subtype.val h)⟩⟩
  have hcard_M : Nat.card (Multiplicative (ZMod p)) = p := by
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  have hdvd' : Nat.card α.range ∣ Nat.card (Multiplicative (ZMod p)) :=
    Subgroup.card_subgroup_dvd_card α.range
  have hdvd : Nat.card α.range ∣ p := by
    obtain ⟨k, hk⟩ := hdvd'
    exact ⟨k, hcard_M.symm.trans hk⟩
  have hcard_eq : Nat.card α.range = Nat.card (Multiplicative (ZMod p)) := by
    rw [hcard_M]
    exact (hp.eq_one_or_self_of_dvd _ hdvd).resolve_left h1_lt.ne'
  have htop : α.range = ⊤ := Subgroup.eq_top_of_card_eq α.range hcard_eq
  exact fun y ↦ MonoidHom.mem_range.mp (htop ▸ Subgroup.mem_top y)

private theorem multZMod_pow_eq_one (p : ℕ) (m : Multiplicative (ZMod p)) : m ^ p = 1 := by
  apply Multiplicative.toAdd.injective
  rw [toAdd_pow, toAdd_one, nsmul_eq_mul, ZMod.natCast_self, zero_mul]

private theorem eq_one_of_pow_coprime {G : Type*} [Group G] {z : G} {a b : ℕ}
    (ha : z ^ a = 1) (hb : z ^ b = 1) (hcop : Nat.Coprime a b) : z = 1 := by
  obtain ⟨r, s, hrs⟩ := Nat.isCoprime_iff_coprime.mpr hcop
  calc z = z ^ (1 : ℤ) := (zpow_one z).symm
    _ = z ^ (r * (a : ℤ) + s * (b : ℤ)) := by rw [hrs]
    _ = (z ^ (a : ℤ)) ^ r * (z ^ (b : ℤ)) ^ s := by
        rw [_root_.zpow_add, mul_comm r, mul_comm s, _root_.zpow_mul, _root_.zpow_mul]
    _ = 1 := by simp [zpow_natCast, ha, hb]

private theorem exists_surj_prime_hom_of_dvd_card {R : Type*} [CommGroup R] [Finite R]
    {p : ℕ} (hp : p.Prime) (hdvd : p ∣ Nat.card R) :
    ∃ χ : R →* Multiplicative (ZMod p), Function.Surjective χ := by
  have _ : Fact p.Prime := ⟨hp⟩
  let powP : R →* R := powMonoidHom p
  let P : Subgroup R := powP.range
  have hP_ne_top : P ≠ ⊤ := fun htop ↦ by
    have hsurj : Function.Surjective powP := fun r ↦
      MonoidHom.mem_range.mp (show r ∈ P from htop ▸ Subgroup.mem_top r)
    have hinj : Function.Injective powP := Finite.injective_iff_surjective.mpr hsurj
    obtain ⟨x, hx_ord⟩ := exists_prime_orderOf_dvd_card' (G := R) p hdvd
    have hx_pow : powP x = powP 1 := by
      change x ^ p = (1 : R) ^ p
      rw [one_pow, ← hx_ord, pow_orderOf_eq_one]
    have hx1 : x = 1 := hinj hx_pow
    rw [hx1, orderOf_one] at hx_ord
    exact hp.ne_one hx_ord.symm
  let A := R ⧸ P
  have hA_nt : ∃ a : A, a ≠ 1 := by
    obtain ⟨r, hr⟩ : ∃ r : R, r ∉ P := by
      by_contra hall
      push Not at hall
      exact hP_ne_top (eq_top_iff.mpr fun r _ ↦ hall r)
    exact ⟨QuotientGroup.mk r, fun h1 ↦ hr ((QuotientGroup.eq_one_iff r).mp h1)⟩
  obtain ⟨q, hq, ψ, a₀, hψ_ne⟩ := exists_prime_hom_of_nontrivial (G := A) hA_nt
  have hpow_a₀ : a₀ ^ p = 1 := by
    obtain ⟨r, rfl⟩ := QuotientGroup.mk_surjective a₀
    change QuotientGroup.mk (r ^ p) = 1
    exact (QuotientGroup.eq_one_iff (r ^ p)).mpr ⟨r, rfl⟩
  have hψ_p : (ψ a₀) ^ p = 1 := by rw [← map_pow, hpow_a₀, map_one]
  have hψ_q : (ψ a₀) ^ q = 1 := multZMod_pow_eq_one q (ψ a₀)
  have hqp : q = p := by
    by_contra hne
    have hcop : Nat.Coprime p q := (hp.coprime_iff_not_dvd).mpr fun hd ↦
      hne ((hq.eq_one_or_self_of_dvd p hd).resolve_left hp.ne_one).symm
    exact hψ_ne (eq_one_of_pow_coprime hψ_p hψ_q hcop)
  subst hqp
  let χ : R →* Multiplicative (ZMod q) := ψ.comp (QuotientGroup.mk' P)
  obtain ⟨r₀, hr₀⟩ := QuotientGroup.mk_surjective a₀
  refine ⟨χ, surjective_of_prime_card_nontrivial hq χ ⟨r₀, ?_⟩⟩
  change ψ (QuotientGroup.mk r₀) ≠ 1
  rwa [hr₀]

private theorem not_mem_of_prime_dvd_orderOf {K : Type} [Field K] [NumberField K]
    {N : ℕ} (hN : 4 ≤ N) {M : Type*} [CommGroup M]
    (φ : Matrix.SpecialLinearGroup (Fin N) (𝓞 K) →* M)
    (hφ : ∀ g ∈ elemSubgroup N (𝓞 K), φ g = 1)
    {p : ℕ} (hp : p.Prime)
    (v₀ : HeightOneSpectrum (𝓞 K)) (u₀ : (𝓞 K ⧸ v₀.asIdeal)ˣ)
    (hp_dvd : p ∣ orderOf (localMennickeChar hN φ hφ v₀ u₀)) :
    (p : 𝓞 K) ∉ v₀.asIdeal := by
  classical
  let _ := Ideal.Quotient.field v₀.asIdeal
  have _ : Finite (𝓞 K ⧸ v₀.asIdeal) := Ideal.finiteQuotientOfFreeOfNeBot v₀.asIdeal v₀.ne_bot
  let _ : Fintype (𝓞 K ⧸ v₀.asIdeal) := Fintype.ofFinite (𝓞 K ⧸ v₀.asIdeal)
  have hcard_u : Fintype.card (𝓞 K ⧸ v₀.asIdeal)ˣ = Nat.card (𝓞 K ⧸ v₀.asIdeal) - 1 := by
    rw [Fintype.card_units, Nat.card_eq_fintype_card]
  have hy_pow : (localMennickeChar hN φ hφ v₀ u₀) ^ (Nat.card (𝓞 K ⧸ v₀.asIdeal) - 1) = 1 := by
    rw [← hcard_u, ← map_pow, pow_card_eq_one, map_one]
  have hp_sub1 : p ∣ Nat.card (𝓞 K ⧸ v₀.asIdeal) - 1 :=
    hp_dvd.trans (orderOf_dvd_of_pow_eq_one hy_pow)
  intro hpv₀
  have hp_zero : ((p : ℕ) : 𝓞 K ⧸ v₀.asIdeal) = 0 := by
    change Ideal.Quotient.mk v₀.asIdeal (p : 𝓞 K) = 0
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hpv₀
  have hnsmul : p • (1 : 𝓞 K ⧸ v₀.asIdeal) = 0 := by
    rw [nsmul_eq_mul, mul_one, hp_zero]
  have hord_dvd : addOrderOf (1 : 𝓞 K ⧸ v₀.asIdeal) ∣ p := addOrderOf_dvd_of_nsmul_eq_zero hnsmul
  have hord_ne1 : addOrderOf (1 : 𝓞 K ⧸ v₀.asIdeal) ≠ 1 := fun h1 ↦ by
    have h0 := addOrderOf_nsmul_eq_zero (1 : 𝓞 K ⧸ v₀.asIdeal)
    rw [h1, one_nsmul] at h0
    exact one_ne_zero h0
  have hord_eq : addOrderOf (1 : 𝓞 K ⧸ v₀.asIdeal) = p :=
    (hp.eq_one_or_self_of_dvd _ hord_dvd).resolve_left hord_ne1
  have hp_card : p ∣ Nat.card (𝓞 K ⧸ v₀.asIdeal) := by
    rw [← hord_eq, Nat.card_eq_fintype_card]
    exact addOrderOf_dvd_card
  have hpos : 1 ≤ Nat.card (𝓞 K ⧸ v₀.asIdeal) := Nat.card_pos
  obtain ⟨a, ha⟩ := hp_card
  obtain ⟨b, hb⟩ := hp_sub1
  have hp2 := hp.two_le
  refine hp.not_dvd_one ⟨a - b, ?_⟩
  rw [Nat.mul_sub]
  omega

private theorem exists_max_primRoot_prime_pow (K : Type) [Field K] [NumberField K]
    {p : ℕ} (hp : p.Prime) :
    ∃ e : ℕ, (∃ ζ : K, IsPrimitiveRoot ζ (p ^ e)) ∧
      ¬ ∃ ζ : K, IsPrimitiveRoot ζ (p ^ (e + 1)) := by
  classical
  let P : ℕ → Prop := fun k ↦ ∃ ζ : K, IsPrimitiveRoot ζ (p ^ k)
  have hP0 : P 0 := ⟨1, by simp⟩
  have hEx_not : ∃ k : ℕ, ¬ P k := by
    let B := NumberField.Units.torsionOrder K + 1
    refine ⟨B, fun ⟨ζ, hζ⟩ ↦ ?_⟩
    have hpow_pos : 0 < p ^ B := pow_pos hp.pos B
    have hζ_int : IsIntegral ℤ ζ := IsIntegral.of_pow hpow_pos (hζ.pow_eq_one ▸ isIntegral_one)
    let uO : 𝓞 K := ⟨ζ, hζ_int⟩
    let vO : 𝓞 K := ⟨ζ ^ (p ^ B - 1), hζ_int.pow _⟩
    have huv : uO * vO = 1 := Subtype.ext <| by
      change ζ * ζ ^ (p ^ B - 1) = 1
      rw [← pow_succ', Nat.sub_add_cancel hpow_pos, hζ.pow_eq_one]
    let u : (𝓞 K)ˣ := ⟨uO, vO, huv, mul_comm uO vO ▸ huv⟩
    have hu_tor : u ∈ NumberField.Units.torsion K :=
      isOfFinOrder_iff_pow_eq_one.mpr ⟨p ^ B, hpow_pos, Units.ext (Subtype.ext hζ.pow_eq_one)⟩
    have hζ_tor_pow : ζ ^ NumberField.Units.torsionOrder K = 1 := by
      have h1 : (u.val ^ NumberField.Units.torsionOrder K : 𝓞 K) = 1 := by
        rw [← Units.val_pow_eq_pow_val, NumberField.Units.pow_torsionOrder_eq_one K hu_tor,
          Units.val_one]
      have h2 := congrArg (algebraMap (𝓞 K) K) h1
      rw [map_pow, map_one] at h2
      exact h2
    have hle : p ^ B ≤ NumberField.Units.torsionOrder K :=
      Nat.le_of_dvd (NumberField.Units.torsionOrder_pos K) (hζ.dvd_of_pow_eq_one _ hζ_tor_pow)
    have hlt : B < p ^ B := Nat.lt_pow_self hp.one_lt
    omega
  let m₀ := Nat.find hEx_not
  have hm₀_not : ¬ P m₀ := Nat.find_spec hEx_not
  have hm₀_pos : 0 < m₀ := Nat.pos_of_ne_zero fun h0 ↦ hm₀_not (h0 ▸ hP0)
  refine ⟨m₀ - 1, ?_, ?_⟩
  · by_contra hno
    exact Nat.find_min hEx_not (Nat.sub_lt hm₀_pos Nat.one_pos) hno
  · rwa [Nat.sub_add_cancel hm₀_pos]

private theorem exists_mem_not_mem_not_mem {G : Type*} [Group G]
    {H K₁ K₂ : Subgroup G} (h₁ : ¬ (H ≤ K₁)) (h₂ : ¬ (H ≤ K₂)) :
    ∃ g ∈ H, g ∉ K₁ ∧ g ∉ K₂ := by
  obtain ⟨x, hxH, hxK₁⟩ := Set.not_subset.mp h₁
  obtain ⟨y, hyH, hyK₂⟩ := Set.not_subset.mp h₂
  by_cases hxK₂ : x ∈ K₂
  · by_cases hyK₁ : y ∈ K₁
    · refine ⟨x * y, H.mul_mem hxH hyH, fun hxy ↦ hxK₁ ?_, fun hxy ↦ hyK₂ ?_⟩
      · simpa using K₁.mul_mem hxy (K₁.inv_mem hyK₁)
      · simpa using K₂.mul_mem (K₂.inv_mem hxK₂) hxy
    · exact ⟨y, hyH, hyK₁, hyK₂⟩
  · exact ⟨x, hxH, hxK₁, hxK₂⟩

private theorem cyclic_subgroup_eq_of_index_prime {G : Type*} [Group G] [IsCyclic G]
    {p : ℕ} (hp : p.Prime) {U V : Subgroup G} (hU : U.index = p) (hV : V.index = p) :
    U = V := by
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := G)
  have hsub : ∀ {W : Subgroup G}, W.index = p → W = Subgroup.zpowers (g ^ p) := fun {W} hW ↦ by
    let _ : CommGroup G := IsCyclic.commGroup
    have _ : W.Normal := ⟨fun n hn x ↦ by
      rw [mul_comm, ← mul_assoc, inv_mul_cancel, one_mul]
      exact hn⟩
    have hcard_Q : Nat.card (G ⧸ W) = p := by rw [← Subgroup.index_eq_card, hW]
    have hgp : g ^ p ∈ W := by
      have h1 : (QuotientGroup.mk g : G ⧸ W) ^ p = 1 := by
        rw [← hcard_Q]
        exact pow_card_eq_one'
      exact (QuotientGroup.eq_one_iff (g ^ p)).mp h1
    have hg_not : g ∉ W := fun hgW ↦ by
      have htop : W = ⊤ := eq_top_iff.mpr fun x _ ↦ by
        obtain ⟨k, rfl⟩ := hg x
        exact W.zpow_mem hgW k
      rw [htop, Subgroup.index_top] at hW
      exact hp.ne_one hW.symm
    refine le_antisymm (fun x hx ↦ ?_) (Subgroup.zpowers_le.mpr hgp)
    obtain ⟨k, rfl⟩ := hg x
    have hdvd_k : (p : ℤ) ∣ k := by
      by_contra hndvd
      have hcop : Nat.Coprime p k.natAbs :=
        hp.coprime_iff_not_dvd.mpr fun hd ↦ hndvd (Int.natCast_dvd.mpr hd)
      obtain ⟨a, b, hab⟩ := Nat.isCoprime_iff_coprime.mpr hcop
      have hcop_int : ∃ a' b' : ℤ, a' * (p : ℤ) + b' * k = 1 := by
        rcases Int.natAbs_eq k with hk | hk
        · refine ⟨a, b, ?_⟩
          rw [hk]
          exact hab
        · refine ⟨a, -b, ?_⟩
          have h1 : (-b) * k = b * (k.natAbs : ℤ) := by
            conv_lhs => rw [hk]
            ring
          linarith
      obtain ⟨a', b', hab'⟩ := hcop_int
      have hg_eq : g = (g ^ p) ^ a' * (g ^ k) ^ b' := by
        rw [← zpow_natCast, ← _root_.zpow_mul, ← _root_.zpow_mul, ← _root_.zpow_add,
          mul_comm (p : ℤ), mul_comm k, hab', zpow_one]
      exact hg_not (hg_eq ▸ W.mul_mem (W.zpow_mem hgp a') (W.zpow_mem hx b'))
    obtain ⟨m, rfl⟩ := hdvd_k
    refine ⟨m, ?_⟩
    change (g ^ p) ^ m = g ^ ((p : ℤ) * m)
    rw [← zpow_natCast, ← _root_.zpow_mul]
  exact (hsub hU).trans (hsub hV).symm

private theorem le_of_restrict_ker_le {K : Type} [Field K]
    {E L F : IntermediateField K (SeparableClosure K)}
    [FiniteDimensional K F] [IsGalois K E] [IsGalois K L] [IsGalois K F]
    (hEF : E ≤ F) (hLF : L ≤ F)
    (hker : (restrictNormalOfLe hLF).ker ≤ (restrictNormalOfLe hEF).ker) :
    E ≤ L := by
  let eE : E →ₐ[K] F := IntermediateField.inclusion hEF
  let eL : L →ₐ[K] F := IntermediateField.inclusion hLF
  let M_L : IntermediateField K F := eL.fieldRange
  have _ : IsGalois M_L F := IsGalois.tower_top_of_isGalois K M_L F
  intro s hs
  let z_E : E := ⟨s, hs⟩
  have hfixed : ∀ σ : F ≃ₐ[M_L] F, σ (eE z_E) = eE z_E := fun σ ↦ by
    let σ_K : F ≃ₐ[K] F := σ.restrictScalars K
    have hσ_L : restrictNormalOfLe hLF σ_K = 1 := by
      refine AlgEquiv.ext fun w ↦ ?_
      have hcomm := restrictNormalOfLe_commutes hLF σ_K w
      have hfix_w : σ_K (eL w) = eL w := σ.commutes ⟨eL w, ⟨w, rfl⟩⟩
      exact eL.injective (hcomm.trans hfix_w)
    have hσ_E : restrictNormalOfLe hEF σ_K = 1 :=
      MonoidHom.mem_ker.mp (hker (MonoidHom.mem_ker.mpr hσ_L))
    have hcomm_E := restrictNormalOfLe_commutes hEF σ_K z_E
    rw [hσ_E, AlgEquiv.one_apply] at hcomm_E
    exact hcomm_E.symm
  obtain ⟨m, hm⟩ := (IsGalois.mem_range_algebraMap_iff_fixed (eE z_E)).mpr hfixed
  obtain ⟨w, hw⟩ := m.2
  have hval : (w : SeparableClosure K) = s := congrArg Subtype.val (hw.trans hm)
  exact hval ▸ w.2

private theorem ray_artin_restrict_eq_localMennickeChar {K : Type} [Field K] [NumberField K]
    {N : ℕ} (hN : 4 ≤ N) {M : Type*} [CommGroup M]
    (φ : Matrix.SpecialLinearGroup (Fin N) (𝓞 K) →* M)
    (hφ : ∀ g ∈ elemSubgroup N (𝓞 K), φ g = 1)
    {b : 𝓞 K} (hb0 : b ≠ 0)
    (F : IntermediateField K (SeparableClosure K)) [FiniteDimensional K F]
    (hE₁F : rayClassField (⟨Ideal.span {b}, Ideal.span_singleton_eq_bot.not.mpr hb0, ∅⟩ :
      Modulus K) ≤ F)
    (γ : F ≃ₐ[K] F) (v : HeightOneSpectrum (𝓞 K)) (hbv : b ∉ v.asIdeal)
    (Q : v.asIdeal.primesOver (𝓞 F)) (hγ : IsArithFrobAt (𝓞 K) γ Q.1) :
    let 𝔪_b : Modulus K := ⟨Ideal.span {b}, Ideal.span_singleton_eq_bot.not.mpr hb0, ∅⟩
    mennickeRayHom hN φ hφ hb0 ((rayClassArtinEquiv 𝔪_b).symm (restrictNormalOfLe hE₁F γ)) =
      localMennickeChar hN φ hφ v (residueUnitAt v b hbv) := by
  intro 𝔪_b
  let E₁ := rayClassField 𝔪_b
  have _ : NumberField F := numberField_of_finiteDimensional K F
  let _ : Q.1.IsPrime := Q.2.1
  let _ : Q.1.LiesOver v.asIdeal := Q.2.2
  have hv_mem : v.asIdeal ∈ integralIdealsPrimeTo 𝔪_b := by
    rw [Modulus.mem_integralIdealsPrimeTo, Modulus.isCoprimeTo_iff_sup_eq_top]
    exact ⟨v.ne_bot, Ideal.isCoprime_iff_sup_eq.mp
      (isCoprime_of_isMaximal_not_le v.isMaximal
        (fun hle ↦ hbv ((Ideal.span_singleton_le_iff_mem v.asIdeal).mp hle)))⟩
  obtain ⟨P₁, hP₁_prime, hP₁_over, hγ₁⟩ := isArithFrobAt_restrictNormalOfLe hE₁F v.asIdeal hγ
  let _ := hP₁_prime
  have _ : P₁.LiesOver v.asIdeal := ⟨hP₁_over.symm⟩
  have _ : v.asIdeal.IsMaximal := v.isMaximal
  have hadm := isAdmissibleModulus_rayClassField 𝔪_b
  let σ₁ := rayClassArtinEquiv 𝔪_b (idealClass 𝔪_b ⟨v.asIdeal, hv_mem⟩)
  have hσ₁ : IsArithFrobAt (𝓞 K) σ₁ P₁ := by
    dsimp only [σ₁]
    rw [rayClassArtinEquiv_apply]
    exact isArithFrobAt_rayClassArtinMap_idealClass hadm ⟨v.asIdeal, hv_mem⟩ P₁
  have hur : ∀ (R : Ideal (𝓞 E₁)) [R.IsPrime] [R.LiesOver v.asIdeal],
      Algebra.IsUnramifiedAt (𝓞 K) R :=
    fun R _ _ ↦ hadm.isUnramifiedAt_of_integralIdealsPrimeTo ⟨v.asIdeal, hv_mem⟩ R
  have hmk₁ := NumberField.artinSymbol_eq_mk_of_isArithFrobAt v.asIdeal hur P₁
    (restrictNormalOfLe hE₁F γ) hγ₁
  have hmk₂ := NumberField.artinSymbol_eq_mk_of_isArithFrobAt v.asIdeal hur P₁ σ₁ hσ₁
  obtain ⟨c, hc⟩ := ConjClasses.mk_eq_mk_iff_isConj.mp (hmk₁.symm.trans hmk₂)
  rw [SemiconjBy, (TauCeti.algEquiv_commute_of_isAbelianGalois (K := K) c
    (restrictNormalOfLe hE₁F γ)).eq] at hc
  rw [mul_right_cancel hc, MulEquiv.symm_apply_apply]
  exact mennickeRayHom_prime hN φ hφ hb0 v hbv

/-! ### 2. Case A: `K` Contains No Primitive `p`-th Root of Unity -/

private theorem prod_hom_surjective_of_coprime {G A B : Type*} [Group G] [Group A] [Group B]
    [Finite A] [Finite B] (π₁ : G →* A) (π₂ : G →* B)
    (h₁ : Function.Surjective π₁) (h₂ : Function.Surjective π₂)
    (hcop : Nat.Coprime (Nat.card A) (Nat.card B)) :
    Function.Surjective (π₁.prod π₂) := by
  let H := (π₁.prod π₂).range
  let fstH : H →* A := (MonoidHom.fst A B).comp H.subtype
  let sndH : H →* B := (MonoidHom.snd A B).comp H.subtype
  have hfst_surj : Function.Surjective fstH := fun a ↦ by
    obtain ⟨g, rfl⟩ := h₁ a
    exact ⟨⟨(π₁ g, π₂ g), ⟨g, rfl⟩⟩, rfl⟩
  have hsnd_surj : Function.Surjective sndH := fun b ↦ by
    obtain ⟨g, rfl⟩ := h₂ b
    exact ⟨⟨(π₁ g, π₂ g), ⟨g, rfl⟩⟩, rfl⟩
  have hdvd₁ : Nat.card A ∣ Nat.card H := by
    rw [← Subgroup.card_mul_index fstH.ker, Subgroup.index_eq_card,
      Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective fstH hfst_surj).toEquiv]
    exact dvd_mul_left _ _
  have hdvd₂ : Nat.card B ∣ Nat.card H := by
    rw [← Subgroup.card_mul_index sndH.ker, Subgroup.index_eq_card,
      Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective sndH hsnd_surj).toEquiv]
    exact dvd_mul_left _ _
  have hdvd_prod : Nat.card (A × B) ∣ Nat.card H := by
    rw [Nat.card_prod]
    exact hcop.mul_dvd_of_dvd_of_dvd hdvd₁ hdvd₂
  have hle : Nat.card H ≤ Nat.card (A × B) :=
    Nat.le_of_dvd Nat.card_pos (Subgroup.card_subgroup_dvd_card H)
  have hcard_eq : Nat.card H = Nat.card (A × B) :=
    Nat.le_antisymm hle (Nat.le_of_dvd Nat.card_pos hdvd_prod)
  have htop : H = ⊤ := Subgroup.eq_top_of_card_eq H hcard_eq
  intro ab
  have hmem : ab ∈ H := htop ▸ Subgroup.mem_top ab
  exact MonoidHom.mem_range.mp hmem

private theorem exists_cyclotomic_prime_pow {K : Type} [Field K] [NumberField K]
    {p : ℕ} (hp : p.Prime) (e : ℕ) (hno : ¬ ∃ ζ : K, IsPrimitiveRoot ζ (p ^ (e + 1))) :
    ∃ (E₂ : IntermediateField K (SeparableClosure K)) (ζ₂ : E₂)
      (_ : FiniteDimensional K E₂) (_ : IsGalois K E₂),
      IsPrimitiveRoot ζ₂ (p ^ (e + 1)) ∧ Algebra.adjoin K ({ζ₂} : Set E₂) = ⊤ ∧
        ∃ τ : E₂ ≃ₐ[K] E₂, τ ζ₂ ≠ ζ₂ := by
  classical
  let m := p ^ (e + 1)
  let q := p ^ e
  have hm_pos : 0 < m := pow_pos hp.pos (e + 1)
  have hq_pos : 0 < q := pow_pos hp.pos e
  have hq_lt_m : q < m := Nat.pow_lt_pow_right hp.one_lt (Nat.lt_succ_self e)
  let f_m : (SeparableClosure K)[X] := X ^ m - C (1 : SeparableClosure K)
  let f_q : (SeparableClosure K)[X] := X ^ q - C (1 : SeparableClosure K)
  have hsep_m : f_m.Separable :=
    separable_X_pow_sub_C_unit (1 : (SeparableClosure K)ˣ)
      (IsUnit.mk0 (m : SeparableClosure K) (Nat.cast_ne_zero.mpr hm_pos.ne'))
  have hsplits_m : f_m.Splits := IsAlgClosed.splits f_m
  have hcard_m : f_m.roots.toFinset.card = m := by
    rw [Multiset.toFinset_card_of_nodup (Polynomial.nodup_roots hsep_m),
      (Splits.natDegree_eq_card_roots hsplits_m).symm, natDegree_X_pow_sub_C]
  have hcard_q : f_q.roots.toFinset.card ≤ q :=
    (Multiset.toFinset_card_le _).trans
      ((Polynomial.card_roots' f_q).trans (by rw [natDegree_X_pow_sub_C]))
  have hsub_ne : (f_m.roots.toFinset \ f_q.roots.toFinset).Nonempty := by
    refine Finset.nonempty_of_ne_empty fun hemp ↦ ?_
    have hle := Finset.card_le_card (Finset.sdiff_eq_empty_iff_subset.mp hemp)
    omega
  obtain ⟨ζ_sep, hζ_mem⟩ := hsub_ne
  have hζ_pow_m : ζ_sep ^ m = 1 := by
    have hr := (Polynomial.mem_roots (X_pow_sub_C_ne_zero hm_pos 1)).mp
      (Multiset.mem_toFinset.mp (Finset.mem_sdiff.mp hζ_mem).1)
    simp only [IsRoot.def, eval_sub, eval_pow, eval_X, eval_C, sub_eq_zero] at hr
    exact hr
  have hζ_pow_q_ne : ζ_sep ^ q ≠ 1 := fun h1 ↦
    (Finset.mem_sdiff.mp hζ_mem).2 <| Multiset.mem_toFinset.mpr <|
      (Polynomial.mem_roots (X_pow_sub_C_ne_zero hq_pos 1)).mpr <| by
        simp only [IsRoot.def, eval_sub, eval_pow, eval_X, eval_C, sub_eq_zero]
        exact h1
  have hζ_prim : IsPrimitiveRoot ζ_sep m := by
    rw [IsPrimitiveRoot.iff_orderOf]
    obtain ⟨j, hj_le, hj_eq⟩ := (Nat.dvd_prime_pow hp).mp (orderOf_dvd_of_pow_eq_one hζ_pow_m)
    have hj_eq_succ : j = e + 1 := by
      by_contra hne
      have hj_le_e : j ≤ e := by omega
      have hdvd : orderOf ζ_sep ∣ q := hj_eq ▸ Nat.pow_dvd_pow p hj_le_e
      exact hζ_pow_q_ne (orderOf_dvd_iff_pow_eq_one.mp hdvd)
    rw [hj_eq, hj_eq_succ]
  let E₂ : IntermediateField K (SeparableClosure K) := K⟮ζ_sep⟯
  let ζ₂ : E₂ := ⟨ζ_sep, IntermediateField.mem_adjoin_simple_self K ζ_sep⟩
  have hζ₂ : IsPrimitiveRoot ζ₂ m :=
    (IsPrimitiveRoot.map_iff_of_injective E₂.val.injective).mp hζ_prim
  have hζ₂_alg : IsAlgebraic K ζ₂ :=
    (IsIntegral.of_pow hm_pos (hζ₂.pow_eq_one ▸ isIntegral_one)).isAlgebraic
  have hadj_top : Algebra.adjoin K ({ζ₂} : Set E₂) = ⊤ := by
    rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hζ₂_alg,
      adjoin_val_eq_top ζ_sep, IntermediateField.top_toSubalgebra]
  have hsplit_E₂ : IsSplittingField K E₂ (X ^ m - C (1 : K)) := by
    refine ⟨?_, ?_⟩
    · rw [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C, map_one]
      exact X_pow_sub_C_splits_of_isPrimitiveRoot hζ₂ hζ₂.pow_eq_one
    · rw [eq_top_iff, ← hadj_top]
      refine Algebra.adjoin_mono (Set.singleton_subset_iff.mpr ?_)
      rw [Polynomial.mem_rootSet_of_ne (X_pow_sub_C_ne_zero hm_pos (1 : K)),
        map_sub, map_pow, aeval_X, aeval_C, map_one, hζ₂.pow_eq_one, sub_self]
  let hFinE₂ : FiniteDimensional K E₂ := IsSplittingField.finiteDimensional E₂ (X ^ m - C (1 : K))
  let hGalE₂ : IsGalois K E₂ :=
    IsGalois.of_separable_splitting_field
      (separable_X_pow_sub_C_unit (1 : Kˣ) (IsUnit.mk0 (m : K) (Nat.cast_ne_zero.mpr hm_pos.ne')))
  obtain ⟨τ, hτ_ne⟩ : ∃ τ : E₂ ≃ₐ[K] E₂, τ ζ₂ ≠ ζ₂ := by
    by_contra hall
    push Not at hall
    obtain ⟨ζ_K, hζ_K_eq⟩ := (IsGalois.mem_range_algebraMap_iff_fixed ζ₂).mpr hall
    exact hno ⟨ζ_K, (IsPrimitiveRoot.map_iff_of_injective (algebraMap K E₂).injective).mp
      (hζ_K_eq.symm ▸ hζ₂)⟩
  exact ⟨E₂, ζ₂, hFinE₂, hGalE₂, hζ₂, hadj_top, τ, hτ_ne⟩

private theorem not_mem_prime_pow_over {K L : Type} [Field K]
    [Field L] [Algebra K L] {p e : ℕ} {v : HeightOneSpectrum (𝓞 K)}
    (hpv : (p : 𝓞 K) ∉ v.asIdeal) {Q : Ideal (𝓞 L)} [Q.IsPrime]
    (hQ_over : Q.under (𝓞 K) = v.asIdeal) :
    ((p ^ e : ℕ) : 𝓞 L) ∉ Q := fun hmem ↦ by
  have hpQ : (p : 𝓞 L) ∈ Q := Ideal.IsPrime.mem_of_pow_mem inferInstance e
    (by simpa only [Nat.cast_pow] using hmem)
  exact hpv (hQ_over ▸
    ((Ideal.mem_under (𝓞 K) Q).mpr ((map_natCast (algebraMap (𝓞 K) (𝓞 L)) p).symm ▸ hpQ)))

private theorem frob_not_dvd_of_move_root {K : Type} [Field K] [NumberField K]
    {E₂ : IntermediateField K (SeparableClosure K)} [FiniteDimensional K E₂]
    {p e : ℕ} (hp : p.Prime) {ζ₂ : E₂} (hζ₂ : IsPrimitiveRoot ζ₂ (p ^ (e + 1)))
    {τ : E₂ ≃ₐ[K] E₂} (hτ_ne : τ ζ₂ ≠ ζ₂)
    {v : HeightOneSpectrum (𝓞 K)} (hpv : (p : 𝓞 K) ∉ v.asIdeal)
    {P₂ : Ideal (𝓞 E₂)} [P₂.IsPrime] (hP₂_over : P₂.under (𝓞 K) = v.asIdeal)
    (hτ_frob : IsArithFrobAt (𝓞 K) τ P₂) :
    ¬ (p ^ (e + 1) ∣ Nat.card (𝓞 K ⧸ v.asIdeal) - 1) := by
  have _ : NumberField E₂ := numberField_of_finiteDimensional K E₂
  let m := p ^ (e + 1)
  have hm_pos : 0 < m := pow_pos hp.pos (e + 1)
  let ζ_O : 𝓞 E₂ := ⟨ζ₂, IsIntegral.of_pow hm_pos (hζ₂.pow_eq_one ▸ isIntegral_one)⟩
  have hfrob_ζ := AlgHom.IsArithFrobAt.apply_of_pow_eq_one hτ_frob
    (Subtype.ext hζ₂.pow_eq_one : ζ_O ^ m = 1) (not_mem_prime_pow_over hpv hP₂_over)
  have hτ_pow : τ ζ₂ = ζ₂ ^ Nat.card (𝓞 K ⧸ v.asIdeal) := by
    have hcoe := congrArg (algebraMap (𝓞 E₂) E₂) hfrob_ζ
    rw [MulSemiringAction.toAlgHom_apply, NumberField.algebraMap_smul_eq_apply,
      map_pow, hP₂_over] at hcoe
    exact hcoe
  intro ⟨k, hk⟩
  apply hτ_ne
  have hq_pos : 1 ≤ Nat.card (𝓞 K ⧸ v.asIdeal) :=
    have _ : Finite (𝓞 K ⧸ v.asIdeal) := Ideal.finiteQuotientOfFreeOfNeBot v.asIdeal v.ne_bot
    Nat.card_pos
  have hk' : Nat.card (𝓞 K ⧸ v.asIdeal) - 1 = m * k := hk
  have hq_eq : Nat.card (𝓞 K ⧸ v.asIdeal) = m * k + 1 := by omega
  rw [hτ_pow, hq_eq, pow_add, pow_mul, hζ₂.pow_eq_one, one_pow, one_mul, pow_one]

private theorem exists_surj_ray_char {K : Type} [Field K] [NumberField K]
    {N : ℕ} (hN : 4 ≤ N) {M : Type*} [CommGroup M]
    (φ : Matrix.SpecialLinearGroup (Fin N) (𝓞 K) →* M)
    (hφ : ∀ g ∈ elemSubgroup N (𝓞 K), φ g = 1)
    {p : ℕ} (hp : p.Prime) {b : 𝓞 K} (hb0 : b ≠ 0)
    (v₀ : HeightOneSpectrum (𝓞 K)) (hbv₀ : b ∉ v₀.asIdeal)
    (hp_dvd : p ∣ orderOf (localMennickeChar hN φ hφ v₀ (residueUnitAt v₀ b hbv₀))) :
    let 𝔪_b : Modulus K := ⟨Ideal.span {b}, Ideal.span_singleton_eq_bot.not.mpr hb0, ∅⟩
    let E₁ : IntermediateField K (SeparableClosure K) := rayClassField 𝔪_b
    let ψ_b : RayClassGroup 𝔪_b →* M := mennickeRayHom hN φ hφ hb0
    ∃ χ : ψ_b.range →* Multiplicative (ZMod p),
      Function.Surjective
        (χ.comp (ψ_b.rangeRestrict.comp (rayClassArtinEquiv 𝔪_b).symm.toMonoidHom)) ∧
      ∀ (F : IntermediateField K (SeparableClosure K)) [FiniteDimensional K F]
        (hE₁F : E₁ ≤ F) (γ : F ≃ₐ[K] F) (v : HeightOneSpectrum (𝓞 K)) (hbv : b ∉ v.asIdeal)
        (Q : v.asIdeal.primesOver (𝓞 F)), IsArithFrobAt (𝓞 K) γ Q.1 →
        ∃ hw : localMennickeChar hN φ hφ v (residueUnitAt v b hbv) ∈ ψ_b.range,
          χ ⟨localMennickeChar hN φ hφ v (residueUnitAt v b hbv), hw⟩ =
            χ (ψ_b.rangeRestrict ((rayClassArtinEquiv 𝔪_b).symm (restrictNormalOfLe hE₁F γ))) := by
  classical
  intro 𝔪_b E₁ ψ_b
  have _ : Finite (RayClassGroup 𝔪_b) := Finite.of_equiv _ (rayClassArtinEquiv 𝔪_b).symm.toEquiv
  have _ : Finite ψ_b.range := Set.finite_range ψ_b
  have hv₀_mem : v₀.asIdeal ∈ integralIdealsPrimeTo 𝔪_b := by
    rw [Modulus.mem_integralIdealsPrimeTo, Modulus.isCoprimeTo_iff_sup_eq_top]
    exact ⟨v₀.ne_bot, Ideal.isCoprime_iff_sup_eq.mp (isCoprime_of_isMaximal_not_le v₀.isMaximal
      (fun hle ↦ hbv₀ ((Ideal.span_singleton_le_iff_mem v₀.asIdeal).mp hle)))⟩
  let y_R : ψ_b.range := ⟨localMennickeChar hN φ hφ v₀ (residueUnitAt v₀ b hbv₀),
    idealClass 𝔪_b ⟨v₀.asIdeal, hv₀_mem⟩, mennickeRayHom_prime hN φ hφ hb0 v₀ hbv₀⟩
  have hp_card_R : p ∣ Nat.card ψ_b.range := by
    have hord_eq : orderOf y_R = orderOf (localMennickeChar hN φ hφ v₀ (residueUnitAt v₀ b hbv₀)) :=
      (orderOf_injective ψ_b.range.subtype Subtype.val_injective y_R).symm
    exact hp_dvd.trans (hord_eq ▸ orderOf_dvd_natCard y_R)
  obtain ⟨χ, hχ_surj⟩ := exists_surj_prime_hom_of_dvd_card hp hp_card_R
  refine ⟨χ, hχ_surj.comp
    (ψ_b.rangeRestrict_surjective.comp (rayClassArtinEquiv 𝔪_b).symm.surjective),
    fun F _ hE₁F γ v hbv Q hγ_frob ↦ ?_⟩
  have hw_eq := ray_artin_restrict_eq_localMennickeChar hN φ hφ hb0 F hE₁F γ v hbv Q hγ_frob
  exact ⟨⟨(rayClassArtinEquiv 𝔪_b).symm (restrictNormalOfLe hE₁F γ), hw_eq⟩,
    congrArg χ (Subtype.ext hw_eq.symm)⟩

private theorem false_of_no_primRoot {K : Type} [Field K] [NumberField K]
    {N : ℕ} (hN : 4 ≤ N) {M : Type*} [CommGroup M]
    (φ : Matrix.SpecialLinearGroup (Fin N) (𝓞 K) →* M)
    (hφ : ∀ g ∈ elemSubgroup N (𝓞 K), φ g = 1)
    {p : ℕ} (hp : p.Prime) (hno : ¬ ∃ ζ : K, IsPrimitiveRoot ζ p)
    (v₀ : HeightOneSpectrum (𝓞 K)) (u₀ : (𝓞 K ⧸ v₀.asIdeal)ˣ)
    (hp_dvd : p ∣ orderOf (localMennickeChar hN φ hφ v₀ u₀)) : False := by
  classical
  have _ : Fact p.Prime := ⟨hp⟩
  have _ : NeZero p := ⟨hp.ne_zero⟩
  obtain ⟨b, hb_mk⟩ := Ideal.Quotient.mk_surjective (u₀ : 𝓞 K ⧸ v₀.asIdeal)
  have hbv₀ : b ∉ v₀.asIdeal := fun hmem ↦
    u₀.ne_zero (hb_mk.symm.trans (Ideal.Quotient.eq_zero_iff_mem.mpr hmem))
  have hb0 : b ≠ 0 := fun h0 ↦ hbv₀ (h0 ▸ v₀.asIdeal.zero_mem)
  have hu₀_eq : residueUnitAt v₀ b hbv₀ = u₀ :=
    Units.ext ((coe_residueUnitAt v₀ b hbv₀).trans hb_mk)
  let 𝔪_b : Modulus K := ⟨Ideal.span {b}, Ideal.span_singleton_eq_bot.not.mpr hb0, ∅⟩
  let E₁ : IntermediateField K (SeparableClosure K) := rayClassField 𝔪_b
  let ψ_b : RayClassGroup 𝔪_b →* M := mennickeRayHom hN φ hφ hb0
  obtain ⟨χ, hα_surj, hχ_frob⟩ := exists_surj_ray_char hN φ hφ hp hb0 v₀ hbv₀ (hu₀_eq.symm ▸ hp_dvd)
  let α_b : (E₁ ≃ₐ[K] E₁) →* Multiplicative (ZMod p) :=
    χ.comp (ψ_b.rangeRestrict.comp (rayClassArtinEquiv 𝔪_b).symm.toMonoidHom)
  have hno1 : ¬ ∃ ζ : K, IsPrimitiveRoot ζ (p ^ (0 + 1)) := by
    simpa only [zero_add, pow_one] using hno
  obtain ⟨E₂, ζ₂, hFinE₂, hGalE₂, hζ₂', hadj_E₂, τ, hτ_ne⟩ := exists_cyclotomic_prime_pow hp 0 hno1
  let _ := hFinE₂
  let _ := hGalE₂
  have hζ₂ : IsPrimitiveRoot ζ₂ p := by simpa only [zero_add, pow_one] using hζ₂'
  have haut_inj : Function.Injective (hζ₂.autToPow K) := fun σ₁ σ₂ h12 ↦ by
    have hval : σ₁ ζ₂ = σ₂ ζ₂ := by
      rw [← hζ₂.autToPow_spec K σ₁, ← hζ₂.autToPow_spec K σ₂, h12]
    exact AlgEquiv.coe_toAlgHom_injective
      (AlgHom.ext_of_adjoin_eq_top hadj_E₂ (Set.eqOn_singleton.mpr hval))
  have hdvd_pm1 : Nat.card (E₂ ≃ₐ[K] E₂) ∣ p - 1 := by
    have h1 : Nat.card (E₂ ≃ₐ[K] E₂) = Nat.card (hζ₂.autToPow K).range :=
      Nat.card_congr (Equiv.ofBijective (hζ₂.autToPow K).rangeRestrict
        ⟨fun _ _ h ↦ haut_inj (congrArg Subtype.val h), (hζ₂.autToPow K).rangeRestrict_surjective⟩)
    have h2 : Nat.card (hζ₂.autToPow K).range ∣ Nat.card (ZMod p)ˣ :=
      Subgroup.card_subgroup_dvd_card (hζ₂.autToPow K).range
    rw [@Nat.card_eq_fintype_card (ZMod p)ˣ _, ZMod.card_units_eq_totient,
      Nat.totient_prime hp] at h2
    exact h1 ▸ h2
  have hcop_pd : Nat.Coprime p (Nat.card (E₂ ≃ₐ[K] E₂)) :=
    hp.coprime_iff_not_dvd.mpr fun hdvd ↦ by
      have hp2 := hp.two_le
      have hle : p ≤ p - 1 := Nat.le_of_dvd (by omega) (hdvd.trans hdvd_pm1)
      omega
  let F : IntermediateField K (SeparableClosure K) := E₁ ⊔ E₂
  have _ : FiniteDimensional K F := IntermediateField.finiteDimensional_sup E₁ E₂
  have _ : IsGalois K F := ⟨⟩
  have _ : NumberField F := numberField_of_finiteDimensional K F
  let π₁ : (F ≃ₐ[K] F) →* Multiplicative (ZMod p) :=
    α_b.comp (restrictNormalOfLe (le_sup_left : E₁ ≤ F))
  let π₂ : (F ≃ₐ[K] F) →* (E₂ ≃ₐ[K] E₂) := restrictNormalOfLe (le_sup_right : E₂ ≤ F)
  have hcard_M : Nat.card (Multiplicative (ZMod p)) = p := by
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  have hcop_AB : Nat.Coprime (Nat.card (Multiplicative (ZMod p))) (Nat.card (E₂ ≃ₐ[K] E₂)) := by
    rw [hcard_M]
    exact hcop_pd
  let x_nt : Multiplicative (ZMod p) := Multiplicative.ofAdd (1 : ZMod p)
  have hx_nt : x_nt ≠ 1 := fun h1 ↦
    (one_ne_zero : (1 : ZMod p) ≠ 0) (Multiplicative.toAdd.injective h1)
  obtain ⟨γ, hγ_pair⟩ := prod_hom_surjective_of_coprime π₁ π₂
    (hα_surj.comp (restrictNormalOfLe_surjective (le_sup_left : E₁ ≤ F)))
    (restrictNormalOfLe_surjective (le_sup_right : E₂ ≤ F)) hcop_AB (x_nt, τ)
  have hπ₁_γ : π₁ γ = x_nt := congrArg Prod.fst hγ_pair
  have hπ₂_γ : π₂ γ = τ := congrArg Prod.snd hγ_pair
  obtain ⟨v, Q, hbv, hpv, hγ_frob⟩ := exists_frob_prime_avoiding γ hb0 hp
  obtain ⟨hw, hχ_eq⟩ := hχ_frob F le_sup_left γ v hbv Q hγ_frob
  let w_R : ψ_b.range := ⟨localMennickeChar hN φ hφ v (residueUnitAt v b hbv), hw⟩
  have hχ_w_ne : χ w_R ≠ 1 := by
    rw [show χ w_R = π₁ γ from hχ_eq, hπ₁_γ]
    exact hx_nt
  let _ : Q.1.IsPrime := Q.2.1
  let _ : Q.1.LiesOver v.asIdeal := Q.2.2
  obtain ⟨P₂, hP₂_prime, hP₂_over, hτ_frob'⟩ :=
    isArithFrobAt_restrictNormalOfLe (le_sup_right : E₂ ≤ F) v.asIdeal hγ_frob
  let _ := hP₂_prime
  have hnot_dvd : ¬ (p ∣ Nat.card (𝓞 K ⧸ v.asIdeal) - 1) := by
    have h := frob_not_dvd_of_move_root hp hζ₂' hτ_ne hpv hP₂_over (hπ₂_γ ▸ hτ_frob')
    simpa only [zero_add, pow_one] using h
  let _ := Ideal.Quotient.field v.asIdeal
  have _ : Finite (𝓞 K ⧸ v.asIdeal) := Ideal.finiteQuotientOfFreeOfNeBot v.asIdeal v.ne_bot
  let _ : Fintype (𝓞 K ⧸ v.asIdeal) := Fintype.ofFinite (𝓞 K ⧸ v.asIdeal)
  have hcard_u : Fintype.card (𝓞 K ⧸ v.asIdeal)ˣ = Nat.card (𝓞 K ⧸ v.asIdeal) - 1 := by
    rw [Fintype.card_units, Nat.card_eq_fintype_card]
  have hw_pow : w_R ^ (Nat.card (𝓞 K ⧸ v.asIdeal) - 1) = 1 := by
    apply Subtype.ext
    rw [Subgroup.coe_pow, OneMemClass.coe_one, ← hcard_u]
    change (localMennickeChar hN φ hφ v (residueUnitAt v b hbv)) ^ Fintype.card _ = 1
    rw [← map_pow, pow_card_eq_one, map_one]
  exact hχ_w_ne (eq_one_of_pow_coprime (by rw [← map_pow, hw_pow, map_one])
    (multZMod_pow_eq_one p (χ w_R)) (Nat.coprime_comm.mpr (hp.coprime_iff_not_dvd.mpr hnot_dvd)))

/-! ### 3. Case B: `K` Contains a Primitive `p`-th Root of Unity -/

private theorem exists_prime_over_natPrime (K : Type) [Field K] [NumberField K]
    {p : ℕ} (hp : p.Prime) :
    ∃ v₁ : HeightOneSpectrum (𝓞 K), (p : 𝓞 K) ∈ v₁.asIdeal := by
  have hne_top : Ideal.span {(p : 𝓞 K)} ≠ ⊤ := fun htop ↦ by
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp ((Ideal.eq_top_iff_one _).mp htop)
    have hp_ne0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
    have hc_K : (p : K) * algebraMap (𝓞 K) K c = 1 := by
      simpa only [map_mul, map_natCast, map_one] using congrArg (algebraMap (𝓞 K) K) hc.symm
    have hc_eq : algebraMap (𝓞 K) K c = algebraMap ℚ K (p : ℚ)⁻¹ :=
      mul_left_cancel₀ (Nat.cast_ne_zero.mpr hp.ne_zero : (p : K) ≠ 0) <| by
        rw [hc_K, show (p : K) = algebraMap ℚ K (p : ℚ) by simp, ← map_mul,
          mul_inv_cancel₀ hp_ne0, map_one]
    have hint_c : IsIntegral ℤ (algebraMap (𝓞 K) K c) := RingOfIntegers.isIntegral_coe c
    rw [hc_eq, isIntegral_algebraMap_iff] at hint_c
    obtain ⟨m, hm⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint_c
    have hmp : m * (p : ℤ) = 1 := by
      have hq : (m : ℚ) * (p : ℚ) = 1 := by
        have h1 : (algebraMap ℤ ℚ m) * (p : ℚ) = (p : ℚ)⁻¹ * (p : ℚ) := by rw [hm]
        rwa [inv_mul_cancel₀ hp_ne0] at h1
      exact_mod_cast hq
    have habs := congrArg Int.natAbs hmp
    rw [Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_one, mul_comm] at habs
    exact hp.not_dvd_one ⟨m.natAbs, habs.symm⟩
  obtain ⟨M₁, hM₁_max, hle⟩ := Ideal.exists_le_maximal _ hne_top
  exact ⟨⟨M₁, hM₁_max.isPrime,
    Ring.ne_bot_of_isMaximal_of_not_isField hM₁_max (RingOfIntegers.not_isField K)⟩,
    hle (Ideal.subset_span (Set.mem_singleton _))⟩

private theorem not_mem_sq_of_unramified {K L : Type} [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L]
    (v₁ : HeightOneSpectrum (𝓞 K)) (Q₁ : Ideal (𝓞 L)) [Q₁.IsPrime] [Q₁.LiesOver v₁.asIdeal]
    [Algebra.IsUnramifiedAt (𝓞 K) Q₁]
    {x : 𝓞 K} (hx_mem : x ∈ v₁.asIdeal) (hx_not2 : x ∉ v₁.asIdeal ^ 2) :
    algebraMap (𝓞 K) (𝓞 L) x ∉ Q₁ ^ 2 := fun hxQ2 ↦ by
  classical
  obtain ⟨J₁, hspan_x⟩ :=
    Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem v₁.asIdeal).mpr hx_mem)
  have hnot_J₁ : ¬ (J₁ ≤ v₁.asIdeal) := fun hle ↦
    hx_not2 ((sq v₁.asIdeal ▸ Ideal.mul_mono_right hle)
      (hspan_x ▸ Ideal.subset_span (Set.mem_singleton x)))
  let f := algebraMap (𝓞 K) (𝓞 L)
  have hQ₁_ne_bot : Q₁ ≠ ⊥ := Ideal.ne_bot_of_liesOver_of_ne_bot v₁.ne_bot Q₁
  have hQ₁_max : Q₁.IsMaximal := Ring.DimensionLEOne.maximalOfPrime hQ₁_ne_bot inferInstance
  have hnot_mapJ : ¬ (Ideal.map f J₁ ≤ Q₁) := fun hle ↦
    hnot_J₁ ((Ideal.map_le_iff_le_comap.mp hle).trans
      (Ideal.LiesOver.over (P := Q₁) (p := v₁.asIdeal)).symm.le)
  have hcop_Q2 : IsCoprime (Q₁ ^ 2) (Ideal.map f J₁) :=
    (isCoprime_of_isMaximal_not_le hQ₁_max hnot_mapJ).pow_left
  have hprod_le : Ideal.map f v₁.asIdeal * Ideal.map f J₁ ≤ Q₁ ^ 2 := by
    rw [← Ideal.map_mul, ← hspan_x, Ideal.map_span, Set.image_singleton,
      Ideal.span_singleton_le_iff_mem]
    exact hxQ2
  obtain ⟨r, hr, s, hs, hrs⟩ := exists_add_eq_one_of_isCoprime hcop_Q2
  have hmap_le : Ideal.map f v₁.asIdeal ≤ Q₁ ^ 2 := fun m hm ↦ by
    have hm_eq : m = m * r + m * s := by linear_combination -m * hrs
    rw [hm_eq]
    exact (Q₁ ^ 2).add_mem ((Q₁ ^ 2).mul_mem_left m hr) (hprod_le (Ideal.mul_mem_mul hm hs))
  have hM_ne_bot : Ideal.map f v₁.asIdeal ≠ ⊥ := Ideal.map_ne_bot_of_ne_bot v₁.ne_bot
  have hram1 : Q₁.ramificationIdx (𝓞 K) = 1 := Ideal.ramificationIdx_eq_one Q₁ (𝓞 K)
  rw [Ideal.IsDedekindDomain.ramificationIdx_eq_normalizedFactors_count v₁.asIdeal Q₁ hM_ne_bot]
    at hram1
  obtain ⟨R₁, hR₁⟩ := Ideal.dvd_iff_le.mpr hmap_le
  have hR₁_ne : R₁ ≠ ⊥ := fun h0 ↦ hM_ne_bot (by rw [hR₁, h0, Submodule.mul_bot])
  have hQ2_ne : Q₁ ^ 2 ≠ ⊥ := pow_ne_zero 2 hQ₁_ne_bot
  have hirr : Irreducible Q₁ := (Ideal.prime_of_isPrime hQ₁_ne_bot inferInstance).irreducible
  rw [hR₁, normalizedFactors_mul hQ2_ne hR₁_ne, normalizedFactors_pow,
    normalizedFactors_irreducible hirr, normalize_eq, Multiset.count_add, Multiset.count_nsmul,
    Multiset.count_singleton_self, mul_one] at hram1
  omega

private theorem kummer_not_le_rayClassField {K : Type} [Field K] [NumberField K]
    {p : ℕ} (hp : p.Prime)
    {v₁ : HeightOneSpectrum (𝓞 K)} (hp_v₁ : (p : 𝓞 K) ∈ v₁.asIdeal)
    {b : 𝓞 K} (hb0 : b ≠ 0) (hbv₁ : b ∉ v₁.asIdeal)
    (hb_sub1_v₁ : b - 1 ∈ v₁.asIdeal) (hb_sub1_not2 : b - 1 ∉ v₁.asIdeal ^ 2)
    (L_b : IntermediateField K (SeparableClosure K))
    [FiniteDimensional K L_b] [IsAbelianGalois K L_b]
    (y_L : 𝓞 L_b) (hy_pow : y_L ^ p = algebraMap (𝓞 K) (𝓞 L_b) b) :
    ¬ (L_b ≤ rayClassField (⟨Ideal.span {b}, Ideal.span_singleton_eq_bot.not.mpr hb0, ∅⟩ :
      Modulus K)) := fun hle ↦ by
  classical
  have _ : NumberField L_b := numberField_of_finiteDimensional K L_b
  let 𝔪_b : Modulus K := ⟨Ideal.span {b}, Ideal.span_singleton_eq_bot.not.mpr hb0, ∅⟩
  have hrange : L_b.val.fieldRange ≤ rayClassField 𝔪_b := by
    rw [IntermediateField.fieldRange_val]
    exact hle
  have hadm_L : IsAdmissibleModulus K L_b 𝔪_b :=
    (isAdmissibleModulus_iff_le_rayClassField 𝔪_b L_b.val).mpr hrange
  have hv₁_mem : v₁.asIdeal ∈ integralIdealsPrimeTo 𝔪_b := by
    rw [Modulus.mem_integralIdealsPrimeTo, Modulus.isCoprimeTo_iff_sup_eq_top]
    exact ⟨v₁.ne_bot, Ideal.isCoprime_iff_sup_eq.mp
      (isCoprime_of_isMaximal_not_le v₁.isMaximal
        (fun hsub ↦ hbv₁ ((Ideal.span_singleton_le_iff_mem v₁.asIdeal).mp hsub)))⟩
  obtain ⟨Q₁, hQ₁_prime, hQ₁_over⟩ :=
    (inferInstance : Nonempty (v₁.asIdeal.primesOver (𝓞 L_b)))
  let _ := hQ₁_prime
  let _ := hQ₁_over
  have _ : Algebra.IsUnramifiedAt (𝓞 K) Q₁ :=
    hadm_L.isUnramifiedAt_of_integralIdealsPrimeTo ⟨v₁.asIdeal, hv₁_mem⟩ Q₁
  let z_L : 𝓞 L_b := y_L - 1
  have hzy : z_L + 1 = y_L := sub_add_cancel y_L 1
  have hp2_le := hp.two_le
  have hbinom : algebraMap (𝓞 K) (𝓞 L_b) (b - 1) =
      z_L ^ p + ∑ k ∈ Finset.Ico 1 p, (p.choose k : 𝓞 L_b) * z_L ^ k := by
    have hexp := add_pow z_L 1 p
    rw [hzy, hy_pow] at hexp
    have hsum : ∑ m ∈ Finset.range (p + 1), z_L ^ m * 1 ^ (p - m) * (p.choose m : 𝓞 L_b) =
        1 + (∑ k ∈ Finset.Ico 1 p, (p.choose k : 𝓞 L_b) * z_L ^ k) + z_L ^ p := by
      rw [Finset.sum_range_succ, Nat.choose_self, Nat.cast_one, Nat.sub_self, pow_zero,
        mul_one, mul_one]
      have hp_eq : Finset.range p = insert 0 (Finset.Ico 1 p) := by
        ext k
        simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
        omega
      rw [hp_eq, Finset.sum_insert (by simp), pow_zero, one_pow, Nat.choose_zero_right,
        Nat.cast_one, mul_one, mul_one]
      congr 2
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [one_pow, mul_one, mul_comm]
    rw [map_sub, map_one, hexp, hsum]
    ring
  have hp_Q₁ : (p : 𝓞 L_b) ∈ Q₁ := by
    have hp_under : (p : 𝓞 K) ∈ Q₁.under (𝓞 K) :=
      (Ideal.LiesOver.over (P := Q₁) (p := v₁.asIdeal)) ▸ hp_v₁
    rwa [Ideal.mem_under, map_natCast] at hp_under
  have hb_sub1_Q₁ : algebraMap (𝓞 K) (𝓞 L_b) (b - 1) ∈ Q₁ := by
    have hmem_u : b - 1 ∈ Q₁.under (𝓞 K) :=
      (Ideal.LiesOver.over (P := Q₁) (p := v₁.asIdeal)) ▸ hb_sub1_v₁
    rwa [Ideal.mem_under] at hmem_u
  have hchoose_Q₁ : ∀ k ∈ Finset.Ico 1 p, (p.choose k : 𝓞 L_b) ∈ Q₁ := fun k hk ↦ by
    obtain ⟨hk1, hkp⟩ := Finset.mem_Ico.mp hk
    obtain ⟨c, hc⟩ := Nat.Prime.dvd_choose_self hp (by omega : k ≠ 0) hkp
    rw [hc, Nat.cast_mul]
    exact Q₁.mul_mem_right _ hp_Q₁
  have hsum_Q₁ : (∑ k ∈ Finset.Ico 1 p, (p.choose k : 𝓞 L_b) * z_L ^ k) ∈ Q₁ :=
    Q₁.sum_mem fun k hk ↦ Q₁.mul_mem_right _ (hchoose_Q₁ k hk)
  have hz_Q₁ : z_L ∈ Q₁ := hQ₁_prime.mem_of_pow_mem p <|
    (show algebraMap (𝓞 K) (𝓞 L_b) (b - 1) -
        ∑ k ∈ Finset.Ico 1 p, (p.choose k : 𝓞 L_b) * z_L ^ k = z_L ^ p by
      linear_combination hbinom) ▸ Q₁.sub_mem hb_sub1_Q₁ hsum_Q₁
  have hb_sub1_Q₁2 : algebraMap (𝓞 K) (𝓞 L_b) (b - 1) ∈ Q₁ ^ 2 := by
    rw [hbinom]
    refine (Q₁ ^ 2).add_mem (Ideal.pow_le_pow_right hp.two_le (Ideal.pow_mem_pow hz_Q₁ p))
      ((Q₁ ^ 2).sum_mem fun k hk ↦ ?_)
    obtain ⟨hk1, _⟩ := Finset.mem_Ico.mp hk
    rw [sq]
    exact Ideal.mul_mem_mul (hchoose_Q₁ k hk)
      (Ideal.pow_le_self (by omega : k ≠ 0) (Ideal.pow_mem_pow hz_Q₁ k))
  exact not_mem_sq_of_unramified v₁ Q₁ hb_sub1_v₁ hb_sub1_not2 hb_sub1_Q₁2

private theorem exists_crt_kummer_base_triple {K : Type} [Field K] [NumberField K]
    {p : ℕ} (hp : p.Prime)
    (v₀ : HeightOneSpectrum (𝓞 K)) (hp_not_v₀ : (p : 𝓞 K) ∉ v₀.asIdeal)
    (u₀ : (𝓞 K ⧸ v₀.asIdeal)ˣ)
    (v₂ : HeightOneSpectrum (𝓞 K)) (hv₂_ne₀ : v₂.asIdeal ≠ v₀.asIdeal)
    (hp_not_v₂ : (p : 𝓞 K) ∉ v₂.asIdeal) :
    ∃ (v₁ : HeightOneSpectrum (𝓞 K)) (b : 𝓞 K) (hbv₀ : b ∉ v₀.asIdeal),
      (p : 𝓞 K) ∈ v₁.asIdeal ∧ b ≠ 0 ∧ residueUnitAt v₀ b hbv₀ = u₀ ∧
      b ∉ v₁.asIdeal ∧ b - 1 ∈ v₁.asIdeal ∧ b - 1 ∉ v₁.asIdeal ^ 2 ∧
      b ∉ v₂.asIdeal ∧ b - 1 ∈ v₂.asIdeal := by
  obtain ⟨v₁, hp_v₁⟩ := exists_prime_over_natPrime K hp
  have hv₀_ne_v₁ : v₀.asIdeal ≠ v₁.asIdeal := fun heq ↦ hp_not_v₀ (heq ▸ hp_v₁)
  have hv₂_ne₁ : v₂.asIdeal ≠ v₁.asIdeal := fun heq ↦ hp_not_v₂ (heq ▸ hp_v₁)
  have hlt_v₁ : v₁.asIdeal ^ 2 < v₁.asIdeal := by
    let _ := v₁.isPrime
    simpa only [pow_one] using Ideal.pow_succ_lt_pow v₁.ne_bot 1
  obtain ⟨π₁, hπ₁_mem, hπ₁_not2⟩ := IsConcreteLE.exists_of_lt hlt_v₁
  obtain ⟨b₀, hb₀_mk⟩ := Ideal.Quotient.mk_surjective (u₀ : 𝓞 K ⧸ v₀.asIdeal)
  have hcop₀₁ : IsCoprime v₀.asIdeal (v₁.asIdeal ^ 2) :=
    (Ideal.isCoprime_iff_sup_eq.mpr (v₀.isMaximal.coprime_of_ne v₁.isMaximal hv₀_ne_v₁)).pow_right
  obtain ⟨x, hx_v₀, y, hy_v₁2, hxy⟩ := exists_add_eq_one_of_isCoprime hcop₀₁
  let b' : 𝓞 K := y * b₀ + x * (1 + π₁)
  have hb'_sub_b₀ : b' - b₀ ∈ v₀.asIdeal :=
    (show x * (1 + π₁ - b₀) = b' - b₀ by
      dsimp only [b']
      linear_combination -b₀ * hxy) ▸ v₀.asIdeal.mul_mem_right _ hx_v₀
  have hb'_sub_π : b' - (1 + π₁) ∈ v₁.asIdeal ^ 2 :=
    (show y * (b₀ - 1 - π₁) = b' - (1 + π₁) by
      dsimp only [b']
      linear_combination -(1 + π₁) * hxy) ▸ (v₁.asIdeal ^ 2).mul_mem_right _ hy_v₁2
  have hcop₀₂ : IsCoprime v₀.asIdeal v₂.asIdeal :=
    Ideal.isCoprime_iff_sup_eq.mpr (v₀.isMaximal.coprime_of_ne v₂.isMaximal hv₂_ne₀.symm)
  have hcop₁₂ : IsCoprime (v₁.asIdeal ^ 2) v₂.asIdeal :=
    (Ideal.isCoprime_iff_sup_eq.mpr (v₁.isMaximal.coprime_of_ne v₂.isMaximal hv₂_ne₁.symm)).pow_left
  obtain ⟨r, hr, s, hs, hrs⟩ := exists_add_eq_one_of_isCoprime (hcop₀₂.mul_left hcop₁₂)
  let b : 𝓞 K := s * b' + r
  have hb_diff : b - b' ∈ v₀.asIdeal * v₁.asIdeal ^ 2 :=
    (show r * (1 - b') = b - b' by
      dsimp only [b']
      dsimp only [b]
      linear_combination -b' * hrs) ▸ (v₀.asIdeal * v₁.asIdeal ^ 2).mul_mem_right _ hr
  have hb_mk_v₀ : Ideal.Quotient.mk v₀.asIdeal b = u₀ :=
    (Ideal.Quotient.eq.mpr (Ideal.mul_le_left hb_diff)).trans
      ((Ideal.Quotient.eq.mpr hb'_sub_b₀).trans hb₀_mk)
  have hbv₀ : b ∉ v₀.asIdeal := fun hmem ↦
    u₀.ne_zero (hb_mk_v₀.symm.trans (Ideal.Quotient.eq_zero_iff_mem.mpr hmem))
  have hb0 : b ≠ 0 := fun h0 ↦ hbv₀ (h0 ▸ v₀.asIdeal.zero_mem)
  have hu₀_eq : residueUnitAt v₀ b hbv₀ = u₀ :=
    Units.ext ((coe_residueUnitAt v₀ b hbv₀).trans hb_mk_v₀)
  have hb_sub_π : b - (1 + π₁) ∈ v₁.asIdeal ^ 2 :=
    (show (b - b') + (b' - (1 + π₁)) = b - (1 + π₁) by ring) ▸
      (v₁.asIdeal ^ 2).add_mem (Ideal.mul_le_right hb_diff) hb'_sub_π
  have hb_sub1_v₁ : b - 1 ∈ v₁.asIdeal :=
    (show (b - (1 + π₁)) + π₁ = b - 1 by ring) ▸
      v₁.asIdeal.add_mem (Ideal.pow_le_self two_ne_zero hb_sub_π) hπ₁_mem
  have hnot_of_sub1 : ∀ {w : HeightOneSpectrum (𝓞 K)}, b - 1 ∈ w.asIdeal → b ∉ w.asIdeal :=
    fun {w} h1 hmem ↦ w.isPrime.ne_top ((Ideal.eq_top_iff_one w.asIdeal).mpr
      (by simpa only [sub_sub_self] using w.asIdeal.sub_mem hmem h1))
  have hb_sub1_not2 : b - 1 ∉ v₁.asIdeal ^ 2 := fun hmem2 ↦
    hπ₁_not2 (by simpa only [show (b - 1) - (b - (1 + π₁)) = π₁ by ring] using
      (v₁.asIdeal ^ 2).sub_mem hmem2 hb_sub_π)
  have hb_sub1_v₂ : b - 1 ∈ v₂.asIdeal :=
    (show s * (b' - 1) = b - 1 by
      dsimp only [b]
      linear_combination -hrs) ▸ v₂.asIdeal.mul_mem_right _ hs
  exact ⟨v₁, b, hbv₀, hp_v₁, hb0, hu₀_eq, hnot_of_sub1 hb_sub1_v₁, hb_sub1_v₁, hb_sub1_not2,
    hnot_of_sub1 hb_sub1_v₂, hb_sub1_v₂⟩

private theorem primRoot_ringOfIntegers {K L : Type} [Field K]
    [Field L] [NumberField L] [Algebra K L] {m : ℕ} (hm : 0 < m) {ζ : K}
    (hζ : IsPrimitiveRoot ζ m) :
    let ζ_O : 𝓞 K := ⟨ζ, IsIntegral.of_pow hm (hζ.pow_eq_one ▸ isIntegral_one)⟩
    IsPrimitiveRoot (algebraMap (𝓞 K) (𝓞 L) ζ_O) m := by
  intro ζ_O
  refine (IsPrimitiveRoot.map_iff_of_injective (IsFractionRing.injective (𝓞 L) L)).mp ?_
  have heq : algebraMap (𝓞 L) L (algebraMap (𝓞 K) (𝓞 L) ζ_O) = algebraMap K L ζ := rfl
  rw [heq]
  exact hζ.map_of_injective (algebraMap K L).injective

private theorem not_cyclotomic_le_kummer {K : Type} [Field K] [NumberField K]
    {p e : ℕ} (hp : p.Prime)
    {E₂ L_b : IntermediateField K (SeparableClosure K)}
    [FiniteDimensional K E₂] [IsGalois K E₂]
    [FiniteDimensional K L_b] [IsGalois K L_b]
    {ζ₀ : K} (hζ₀ : IsPrimitiveRoot ζ₀ (p ^ e))
    {ζ₂ : E₂} (hζ₂ : IsPrimitiveRoot ζ₂ (p ^ (e + 1)))
    {b : 𝓞 K} {θ : L_b} (hadj_L : Algebra.adjoin K ({θ} : Set L_b) = ⊤)
    (y_L : 𝓞 L_b) (hy_coe : (y_L : L_b) = θ)
    (hy_pow : y_L ^ (p ^ e) = algebraMap (𝓞 K) (𝓞 L_b) b)
    {v₂ : HeightOneSpectrum (𝓞 K)} (hp_not_v₂ : (p : 𝓞 K) ∉ v₂.asIdeal)
    (hbv₂ : b ∉ v₂.asIdeal) (hb_sub1_v₂ : b - 1 ∈ v₂.asIdeal)
    (hnot_dvd_v₂ : ¬ (p ^ (e + 1) ∣ Nat.card (𝓞 K ⧸ v₂.asIdeal) - 1)) :
    ¬ (E₂ ≤ L_b) := fun hE₂L ↦ by
  classical
  have _ : NumberField E₂ := numberField_of_finiteDimensional K E₂
  have _ : NumberField L_b := numberField_of_finiteDimensional K L_b
  obtain ⟨Q₂, hQ₂_prime, hQ₂_over⟩ :=
    (inferInstance : Nonempty (v₂.asIdeal.primesOver (𝓞 L_b)))
  let _ := hQ₂_prime
  let _ := hQ₂_over
  have hQ₂_ne_bot : Q₂ ≠ ⊥ := Ideal.ne_bot_of_liesOver_of_ne_bot v₂.ne_bot Q₂
  obtain ⟨σ, hσ_frob⟩ := NumberField.exists_isArithFrobAt K Q₂ hQ₂_ne_bot
  have hpe_pos : 0 < p ^ e := pow_pos hp.pos e
  have hQ₂_under : Q₂.under (𝓞 K) = v₂.asIdeal :=
    (Ideal.LiesOver.over (P := Q₂) (p := v₂.asIdeal)).symm
  have hb_not_Q₂ : algebraMap (𝓞 K) (𝓞 L_b) b ∉ Q₂ := fun hmem ↦
    hbv₂ (hQ₂_under ▸ (hmem : b ∈ Q₂.under (𝓞 K)))
  have hσ_y : σ • y_L = y_L := by
    refine (hσ_frob.smul_eq_self_iff (primRoot_ringOfIntegers hpe_pos hζ₀)
      (not_mem_prime_pow_over hp_not_v₂ hQ₂_under) hy_pow hb_not_Q₂).mpr ⟨1, ?_⟩
    rw [one_pow, ← map_one (Ideal.Quotient.mk (Q₂.under (𝓞 K)))]
    exact (Ideal.Quotient.eq.mpr (hQ₂_under.symm ▸ hb_sub1_v₂)).symm
  have hσ_θ : σ θ = θ := by
    have h1 := congrArg (algebraMap (𝓞 L_b) L_b) hσ_y
    rw [NumberField.algebraMap_smul_eq_apply] at h1
    simpa [hy_coe] using h1
  have hσ_eq1 : σ = 1 :=
    AlgEquiv.coe_toAlgHom_injective
      (AlgHom.ext_of_adjoin_eq_top hadj_L (Set.eqOn_singleton.mpr hσ_θ))
  obtain ⟨P₂, hP₂_prime, hP₂_over, h1_frob'⟩ :=
    isArithFrobAt_restrictNormalOfLe hE₂L v₂.asIdeal hσ_frob
  let _ := hP₂_prime
  have h1_frob : IsArithFrobAt (𝓞 K) (1 : E₂ ≃ₐ[K] E₂) P₂ := by
    rwa [hσ_eq1, map_one] at h1_frob'
  have hm_pos : 0 < p ^ (e + 1) := pow_pos hp.pos (e + 1)
  let ζ₂_O : 𝓞 E₂ := ⟨ζ₂, IsIntegral.of_pow hm_pos (hζ₂.pow_eq_one ▸ isIntegral_one)⟩
  have hfrob_ζ := AlgHom.IsArithFrobAt.apply_of_pow_eq_one h1_frob
    (Subtype.ext hζ₂.pow_eq_one : ζ₂_O ^ (p ^ (e + 1)) = 1)
    (not_mem_prime_pow_over hp_not_v₂ hP₂_over)
  have hζ₂_pow : ζ₂ = ζ₂ ^ Nat.card (𝓞 K ⧸ v₂.asIdeal) := by
    have hcoe := congrArg (algebraMap (𝓞 E₂) E₂) hfrob_ζ
    rw [MulSemiringAction.toAlgHom_apply, NumberField.algebraMap_smul_eq_apply,
      AlgEquiv.one_apply, map_pow, hP₂_over] at hcoe
    exact hcoe
  have hq_pos : 1 ≤ Nat.card (𝓞 K ⧸ v₂.asIdeal) :=
    have _ : Finite (𝓞 K ⧸ v₂.asIdeal) := Ideal.finiteQuotientOfFreeOfNeBot v₂.asIdeal v₂.ne_bot
    Nat.card_pos
  have hpow_sub1 : ζ₂ ^ (Nat.card (𝓞 K ⧸ v₂.asIdeal) - 1) = 1 := by
    apply mul_right_cancel₀ (hζ₂.ne_zero hm_pos.ne')
    rw [one_mul, ← pow_succ, Nat.sub_add_cancel hq_pos, ← hζ₂_pow]
  exact hnot_dvd_v₂ (hζ₂.dvd_of_pow_eq_one _ hpow_sub1)

private theorem exists_galois_elem_triple {K : Type} [Field K]
    {p : ℕ} (hp : p.Prime)
    (E₁ E₂ L_b L₁ : IntermediateField K (SeparableClosure K))
    [FiniteDimensional K E₁] [IsGalois K E₁]
    [FiniteDimensional K E₂] [IsGalois K E₂]
    [FiniteDimensional K L_b] [IsGalois K L_b] [IsCyclic (L_b ≃ₐ[K] L_b)]
    [FiniteDimensional K L₁] [IsGalois K L₁]
    (hL₁Lb : L₁ ≤ L_b)
    (hnot_L₁_E₁ : ¬ (L₁ ≤ E₁)) (hdvd_L₁ : Module.finrank K L₁ ∣ p)
    (hnot_E₂_Lb : ¬ (E₂ ≤ L_b))
    (α_b : (E₁ ≃ₐ[K] E₁) →* Multiplicative (ZMod p))
    (hα_surj : Function.Surjective α_b) :
    let F : IntermediateField K (SeparableClosure K) := (E₁ ⊔ E₂) ⊔ L_b
    let hE₁F : E₁ ≤ F := le_sup_left.trans le_sup_left
    let hE₂F : E₂ ≤ F := le_sup_right.trans le_sup_left
    let hLbF : L_b ≤ F := le_sup_right
    ∃ γ : F ≃ₐ[K] F,
      restrictNormalOfLe hLbF γ = 1 ∧
      α_b (restrictNormalOfLe hE₁F γ) ≠ 1 ∧
      restrictNormalOfLe hE₂F γ ≠ 1 := by
  intro F hE₁F hE₂F hLbF
  have _ : Fact p.Prime := ⟨hp⟩
  let E₁₂ : IntermediateField K (SeparableClosure K) := E₁ ⊔ E₂
  have _ : FiniteDimensional K E₁₂ := IntermediateField.finiteDimensional_sup E₁ E₂
  have _ : FiniteDimensional K F := IntermediateField.finiteDimensional_sup E₁₂ L_b
  have _ : IsGalois K E₁₂ := ⟨⟩
  have _ : IsGalois K F := ⟨⟩
  let π₁ : (F ≃ₐ[K] F) →* Multiplicative (ZMod p) := α_b.comp (restrictNormalOfLe hE₁F)
  let π₂ : (F ≃ₐ[K] F) →* (E₂ ≃ₐ[K] E₂) := restrictNormalOfLe hE₂F
  let π₃ : (F ≃ₐ[K] F) →* (L_b ≃ₐ[K] L_b) := restrictNormalOfLe hLbF
  have hπ₁_surj : Function.Surjective π₁ := hα_surj.comp (restrictNormalOfLe_surjective hE₁F)
  have hπ₃_surj : Function.Surjective π₃ := restrictNormalOfLe_surjective hLbF
  have hnot_ker₂ : ¬ (π₃.ker ≤ π₂.ker) := fun hle ↦
    hnot_E₂_Lb (le_of_restrict_ker_le hE₂F hLbF hle)
  have hnot_ker₁ : ¬ (π₃.ker ≤ π₁.ker) := fun hker_le ↦ hnot_L₁_E₁ <| by
    have hfinrank_L₁ : Module.finrank K L₁ = p :=
      (hp.eq_one_or_self_of_dvd _ hdvd_L₁).resolve_left fun h1 ↦ hnot_L₁_E₁ fun s hs ↦ by
        obtain ⟨c, hc⟩ := (Algebra.finrank_eq_one_iff_bijective_algebraMap.mp h1).2 ⟨s, hs⟩
        have hs_eq : s = algebraMap K (SeparableClosure K) c := congrArg Subtype.val hc.symm
        rw [hs_eq]
        exact E₁.algebraMap_mem c
    let ρ : (L_b ≃ₐ[K] L_b) →* (L₁ ≃ₐ[K] L₁) := restrictNormalOfLe hL₁Lb
    have hρ_idx : ρ.ker.index = p := by
      rw [Subgroup.index_eq_card,
        Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective ρ
          (restrictNormalOfLe_surjective hL₁Lb)).toEquiv,
        IsGalois.card_aut_eq_finrank K L₁, hfinrank_L₁]
    let U : Subgroup (L_b ≃ₐ[K] L_b) := π₁.ker.map π₃
    have hcomap : U.comap π₃ = π₁.ker := by
      ext σ
      refine ⟨fun ⟨σ', hσ', hEq⟩ ↦ ?_, fun hσ ↦ ⟨σ, hσ, rfl⟩⟩
      have hdiff : σ'⁻¹ * σ ∈ π₃.ker := by
        rw [MonoidHom.mem_ker, map_mul, map_inv, hEq, inv_mul_cancel]
      simpa [mul_assoc] using π₁.ker.mul_mem hσ' (hker_le hdiff)
    have hU_idx : U.index = p := by
      have hπ₁_idx : π₁.ker.index = p := by
        rw [Subgroup.index_eq_card,
          Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective π₁ hπ₁_surj).toEquiv,
          Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
      rw [← hπ₁_idx, ← hcomap]
      exact (Subgroup.index_comap_of_surjective U hπ₃_surj).symm
    have hU_eq : U = ρ.ker := cyclic_subgroup_eq_of_index_prime hp hU_idx hρ_idx
    have hL₁F : L₁ ≤ F := hL₁Lb.trans hLbF
    have hcomp_eq : ρ.comp π₃ = restrictNormalOfLe hL₁F := by
      refine MonoidHom.ext fun σ ↦ AlgEquiv.ext fun x ↦ ?_
      exact (IntermediateField.inclusion hL₁F).injective
        ((congrArg (IntermediateField.inclusion hLbF)
            (restrictNormalOfLe_commutes hL₁Lb (π₃ σ) x)).trans
          ((restrictNormalOfLe_commutes hLbF σ (IntermediateField.inclusion hL₁Lb x)).trans
            (restrictNormalOfLe_commutes hL₁F σ x).symm))
    refine le_of_restrict_ker_le hL₁F hE₁F fun σ hσ ↦ ?_
    have hσ₁ : σ ∈ π₁.ker := by
      rw [MonoidHom.mem_ker]
      change α_b (restrictNormalOfLe hE₁F σ) = 1
      rw [MonoidHom.mem_ker.mp hσ, map_one]
    have hσ_comap : σ ∈ ρ.ker.comap π₃ := hU_eq ▸ hcomap.symm ▸ hσ₁
    rw [MonoidHom.mem_ker, ← hcomp_eq]
    exact MonoidHom.mem_ker.mp (Subgroup.mem_comap.mp hσ_comap)
  obtain ⟨γ, hγ₃, hγ₁, hγ₂⟩ := exists_mem_not_mem_not_mem hnot_ker₁ hnot_ker₂
  exact ⟨γ, MonoidHom.mem_ker.mp hγ₃, fun h ↦ hγ₁ (MonoidHom.mem_ker.mpr h),
    fun h ↦ hγ₂ (MonoidHom.mem_ker.mpr h)⟩

private theorem false_of_has_primRoot_pow {K : Type} [Field K] [NumberField K]
    {N : ℕ} (hN : 4 ≤ N) {M : Type*} [CommGroup M]
    (φ : Matrix.SpecialLinearGroup (Fin N) (𝓞 K) →* M)
    (hφ : ∀ g ∈ elemSubgroup N (𝓞 K), φ g = 1)
    {p e : ℕ} (hp : p.Prime) (he : 1 ≤ e)
    (ζ₀ : K) (hζ₀ : IsPrimitiveRoot ζ₀ (p ^ e))
    (hno_succ : ¬ ∃ ζ : K, IsPrimitiveRoot ζ (p ^ (e + 1)))
    (v₀ : HeightOneSpectrum (𝓞 K)) (u₀ : (𝓞 K ⧸ v₀.asIdeal)ˣ)
    (hp_dvd : p ∣ orderOf (localMennickeChar hN φ hφ v₀ u₀)) : False := by
  classical
  have _ : Fact p.Prime := ⟨hp⟩
  have _ : NeZero p := ⟨hp.ne_zero⟩
  have hpe_pos : 0 < p ^ e := pow_pos hp.pos e
  have _ : NeZero (p ^ e) := ⟨hpe_pos.ne'⟩
  have hp_not_v₀ : (p : 𝓞 K) ∉ v₀.asIdeal :=
    not_mem_of_prime_dvd_orderOf hN φ hφ hp v₀ u₀ hp_dvd
  obtain ⟨E₂, ζ₂, hFinE₂, hGalE₂, hζ₂, hadj_E₂, τ, hτ_ne⟩ :=
    exists_cyclotomic_prime_pow hp e hno_succ
  let _ := hFinE₂
  let _ := hGalE₂
  have _ : NumberField E₂ := numberField_of_finiteDimensional K E₂
  obtain ⟨a₀, ha₀_mem, ha₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot v₀.ne_bot
  obtain ⟨v₂, Q₂, ha₀_not_v₂, hp_not_v₂, hτ_frob⟩ := exists_frob_prime_avoiding τ ha₀_ne hp
  have hv₂_ne₀ : v₂.asIdeal ≠ v₀.asIdeal := fun heq ↦ ha₀_not_v₂ (heq ▸ ha₀_mem)
  let _ : Q₂.1.IsPrime := Q₂.2.1
  have hQ₂_over : Q₂.1.under (𝓞 K) = v₂.asIdeal :=
    (Ideal.LiesOver.over (P := Q₂.1) (p := v₂.asIdeal)).symm
  have hnot_dvd_v₂ : ¬ (p ^ (e + 1) ∣ Nat.card (𝓞 K ⧸ v₂.asIdeal) - 1) :=
    frob_not_dvd_of_move_root hp hζ₂ hτ_ne hp_not_v₂ hQ₂_over hτ_frob
  obtain ⟨v₁, b, hbv₀, hp_v₁, hb0, hu₀_eq, hbv₁, hb_sub1_v₁, hb_sub1_not2, hbv₂, hb_sub1_v₂⟩ :=
    exists_crt_kummer_base_triple hp v₀ hp_not_v₀ u₀ v₂ hv₂_ne₀ hp_not_v₂
  let 𝔪_b : Modulus K := ⟨Ideal.span {b}, Ideal.span_singleton_eq_bot.not.mpr hb0, ∅⟩
  let E₁ : IntermediateField K (SeparableClosure K) := rayClassField 𝔪_b
  let ψ_b : RayClassGroup 𝔪_b →* M := mennickeRayHom hN φ hφ hb0
  obtain ⟨χ, hα_surj, hχ_frob⟩ := exists_surj_ray_char hN φ hφ hp hb0 v₀ hbv₀ (hu₀_eq.symm ▸ hp_dvd)
  let α_b : (E₁ ≃ₐ[K] E₁) →* Multiplicative (ZMod p) :=
    χ.comp (ψ_b.rangeRestrict.comp (rayClassArtinEquiv 𝔪_b).symm.toMonoidHom)
  let b_K : K := algebraMap (𝓞 K) K b
  obtain ⟨θ_sep, hθ_sep⟩ :=
    IsAlgClosed.exists_pow_nat_eq (algebraMap K (SeparableClosure K) b_K) hpe_pos
  let L_b : IntermediateField K (SeparableClosure K) := K⟮θ_sep⟯
  let θ : L_b := ⟨θ_sep, IntermediateField.mem_adjoin_simple_self K θ_sep⟩
  have hθ_pow : θ ^ (p ^ e) = algebraMap K L_b b_K := Subtype.ext hθ_sep
  have hgen_L : K⟮θ⟯ = (⊤ : IntermediateField K L_b) := adjoin_val_eq_top θ_sep
  have _ := TauCeti.isSplittingField_X_pow_sub_C_of_adjoin_eq_top hζ₀ hθ_pow hgen_L
  have _ : FiniteDimensional K L_b := IsSplittingField.finiteDimensional L_b (X ^ (p ^ e) - C b_K)
  have _ : IsGalois K L_b := TauCeti.isGalois_of_pow_eq_of_adjoin_eq_top hζ₀ hθ_pow hgen_L
  have _ : NumberField L_b := numberField_of_finiteDimensional K L_b
  obtain ⟨g_L, hg_L_gen, _, _⟩ :=
    TauCeti.exists_forall_mem_zpowers_apply_eq hζ₀ hθ_pow hgen_L
  have _ : IsCyclic (L_b ≃ₐ[K] L_b) := isCyclic_iff_exists_zpowers_eq_top.mpr
    ⟨g_L, eq_top_iff.mpr fun σ _ ↦ hg_L_gen σ⟩
  have hθ_int : IsIntegral ℤ θ :=
    IsIntegral.of_pow hpe_pos (hθ_pow ▸ IsIntegral.algebraMap (RingOfIntegers.isIntegral_coe b))
  have hadj_L : Algebra.adjoin K ({θ} : Set L_b) = ⊤ := by
    have hθ_alg : IsAlgebraic K θ :=
      (IsIntegral.of_pow hpe_pos (hθ_pow ▸ isIntegral_algebraMap)).isAlgebraic
    rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hθ_alg, hgen_L,
      IntermediateField.top_toSubalgebra]
  let y_L : 𝓞 L_b := ⟨θ, hθ_int⟩
  have hy_pow : y_L ^ (p ^ e) = algebraMap (𝓞 K) (𝓞 L_b) b := Subtype.ext hθ_pow
  have hnot_E₂_Lb : ¬ (E₂ ≤ L_b) :=
    not_cyclotomic_le_kummer hp hζ₀ hζ₂ hadj_L y_L rfl hy_pow hp_not_v₂ hbv₂ hb_sub1_v₂ hnot_dvd_v₂
  let θ₁_sep : SeparableClosure K := θ_sep ^ (p ^ (e - 1))
  have hθ₁_pow_sep : θ₁_sep ^ p = algebraMap K (SeparableClosure K) b_K := by
    dsimp only [θ₁_sep]
    rw [← pow_mul, ← pow_succ, Nat.sub_add_cancel he]
    exact hθ_sep
  let L₁ : IntermediateField K (SeparableClosure K) := K⟮θ₁_sep⟯
  have hL₁Lb : L₁ ≤ L_b :=
    IntermediateField.adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr
      (Submonoid.pow_mem L_b.toSubmonoid (IntermediateField.mem_adjoin_simple_self K θ_sep) _))
  let θ₁ : L₁ := ⟨θ₁_sep, IntermediateField.mem_adjoin_simple_self K θ₁_sep⟩
  have hθ₁_pow : θ₁ ^ p = algebraMap K L₁ b_K := Subtype.ext hθ₁_pow_sep
  have hgen_L₁ : K⟮θ₁⟯ = (⊤ : IntermediateField K L₁) := adjoin_val_eq_top θ₁_sep
  have hζ₁ : IsPrimitiveRoot (ζ₀ ^ (p ^ (e - 1))) p := by
    have hdiv : p ^ e / p ^ (e - 1) = p := by
      have hmul : p ^ (e - 1) * p = p ^ e := by rw [← pow_succ, Nat.sub_add_cancel he]
      exact Nat.div_eq_of_eq_mul_right (pow_pos hp.pos (e - 1)) hmul.symm
    have hζ₁' := hζ₀.pow_of_dvd (pow_pos hp.pos (e - 1)).ne' (Nat.pow_dvd_pow p (Nat.sub_le e 1))
    rwa [hdiv] at hζ₁'
  have _ := TauCeti.isSplittingField_X_pow_sub_C_of_adjoin_eq_top hζ₁ hθ₁_pow hgen_L₁
  have _ : FiniteDimensional K L₁ := IsSplittingField.finiteDimensional L₁ (X ^ p - C b_K)
  have _ : IsGalois K L₁ := TauCeti.isGalois_of_pow_eq_of_adjoin_eq_top hζ₁ hθ₁_pow hgen_L₁
  have _ : NumberField L₁ := numberField_of_finiteDimensional K L₁
  obtain ⟨g₁, hg₁_gen, hdvd_L₁, _⟩ :=
    TauCeti.exists_forall_mem_zpowers_apply_eq hζ₁ hθ₁_pow hgen_L₁
  have _ : IsCyclic (L₁ ≃ₐ[K] L₁) := isCyclic_iff_exists_zpowers_eq_top.mpr
    ⟨g₁, eq_top_iff.mpr fun σ _ ↦ hg₁_gen σ⟩
  have _ : IsAbelianGalois K L₁ := ⟨⟩
  let y₁ : 𝓞 L₁ := ⟨θ₁, IsIntegral.of_pow hp.pos
    (hθ₁_pow ▸ IsIntegral.algebraMap (RingOfIntegers.isIntegral_coe b))⟩
  have hy₁_pow : y₁ ^ p = algebraMap (𝓞 K) (𝓞 L₁) b := Subtype.ext hθ₁_pow
  have hnot_L₁_E₁ : ¬ (L₁ ≤ E₁) :=
    kummer_not_le_rayClassField hp hp_v₁ hb0 hbv₁ hb_sub1_v₁ hb_sub1_not2 L₁ y₁ hy₁_pow
  let E₁₂ : IntermediateField K (SeparableClosure K) := E₁ ⊔ E₂
  let F : IntermediateField K (SeparableClosure K) := E₁₂ ⊔ L_b
  let hE₁F : E₁ ≤ F := le_sup_left.trans le_sup_left
  let hE₂F : E₂ ≤ F := le_sup_right.trans le_sup_left
  let hLbF : L_b ≤ F := le_sup_right
  have _ : FiniteDimensional K E₁₂ := IntermediateField.finiteDimensional_sup E₁ E₂
  have _ : FiniteDimensional K F := IntermediateField.finiteDimensional_sup E₁₂ L_b
  have _ : IsGalois K E₁₂ := ⟨⟩
  have _ : IsGalois K F := ⟨⟩
  have _ : NumberField F := numberField_of_finiteDimensional K F
  obtain ⟨γ, hγ_L1, hγ_α_ne, hγ_E₂_ne⟩ :=
    exists_galois_elem_triple hp E₁ E₂ L_b L₁ hL₁Lb hnot_L₁_E₁ hdvd_L₁ hnot_E₂_Lb α_b hα_surj
  obtain ⟨v, Q, hbv, hpv, hγ_frob⟩ := exists_frob_prime_avoiding γ hb0 hp
  obtain ⟨hw, hχ_eq⟩ := hχ_frob F hE₁F γ v hbv Q hγ_frob
  let w_R : ψ_b.range := ⟨localMennickeChar hN φ hφ v (residueUnitAt v b hbv), hw⟩
  have hχ_w_ne : χ w_R ≠ 1 := by
    have hval : χ w_R = α_b (restrictNormalOfLe hE₁F γ) := hχ_eq
    rwa [hval]
  let _ : Q.1.IsPrime := Q.2.1
  let _ : Q.1.LiesOver v.asIdeal := Q.2.2
  obtain ⟨P₂, hP₂_prime, hP₂_over, hγ₂_frob⟩ :=
    isArithFrobAt_restrictNormalOfLe hE₂F v.asIdeal hγ_frob
  let _ := hP₂_prime
  have hγ₂_ζ_ne : restrictNormalOfLe hE₂F γ ζ₂ ≠ ζ₂ := fun heq ↦
    hγ_E₂_ne (AlgEquiv.coe_toAlgHom_injective
      (AlgHom.ext_of_adjoin_eq_top hadj_E₂ (Set.eqOn_singleton.mpr heq)))
  have hnot_dvd_v : ¬ (p ^ (e + 1) ∣ Nat.card (𝓞 K ⧸ v.asIdeal) - 1) :=
    frob_not_dvd_of_move_root hp hζ₂ hγ₂_ζ_ne hpv hP₂_over hγ₂_frob
  obtain ⟨P_L, hPL_prime, hPL_over, h1_frob'⟩ :=
    isArithFrobAt_restrictNormalOfLe hLbF v.asIdeal hγ_frob
  let _ := hPL_prime
  have h1_frob : IsArithFrobAt (𝓞 K) (1 : L_b ≃ₐ[K] L_b) P_L := hγ_L1 ▸ h1_frob'
  have hb_not_PL : algebraMap (𝓞 K) (𝓞 L_b) b ∉ P_L := fun hmem ↦
    hbv (hPL_over ▸ (hmem : b ∈ P_L.under (𝓞 K)))
  obtain ⟨c_res, hc_res⟩ :=
    (h1_frob.smul_eq_self_iff (primRoot_ringOfIntegers hpe_pos hζ₀)
      (not_mem_prime_pow_over hpv hPL_over) hy_pow hb_not_PL).mp (one_smul _ y_L)
  let e_quot : (𝓞 K ⧸ P_L.under (𝓞 K)) ≃+* (𝓞 K ⧸ v.asIdeal) := Ideal.quotEquivOfEq hPL_over
  let c_v : 𝓞 K ⧸ v.asIdeal := e_quot c_res
  have hc_pow : c_v ^ (p ^ e) = Ideal.Quotient.mk v.asIdeal b := by
    dsimp only [c_v]
    rw [← map_pow, hc_res]
    rfl
  let _ := Ideal.Quotient.field v.asIdeal
  have _ : Finite (𝓞 K ⧸ v.asIdeal) := Ideal.finiteQuotientOfFreeOfNeBot v.asIdeal v.ne_bot
  let _ : Fintype (𝓞 K ⧸ v.asIdeal) := Fintype.ofFinite (𝓞 K ⧸ v.asIdeal)
  have hc_ne0 : c_v ≠ 0 := fun h0 ↦ by
    rw [h0, zero_pow hpe_pos.ne'] at hc_pow
    exact hbv (Ideal.Quotient.eq_zero_iff_mem.mp hc_pow.symm)
  let u_c : (𝓞 K ⧸ v.asIdeal)ˣ := Units.mk0 c_v hc_ne0
  have huc_pow : u_c ^ (p ^ e) = residueUnitAt v b hbv := by
    apply Units.ext
    rw [Units.val_pow_eq_pow_val, Units.val_mk0, hc_pow, coe_residueUnitAt]
  let n := Fintype.card (𝓞 K ⧸ v.asIdeal)ˣ
  have hn_eq_card : n = Nat.card (𝓞 K ⧸ v.asIdeal) - 1 := by
    dsimp only [n]
    rw [Fintype.card_units, Nat.card_eq_fintype_card]
  have hn_pos : 0 < n := Fintype.card_pos
  let k := n.factorization p
  let m := n / p ^ k
  have hpk_dvd : p ^ k ∣ n := Nat.ordProj_dvd n p
  have hn_fac : p ^ k * m = n := Nat.mul_div_cancel' hpk_dvd
  have hk_le : k ≤ e := by
    by_contra hlt
    have hsucc_le : e + 1 ≤ k := by omega
    exact hnot_dvd_v (hn_eq_card ▸ (Nat.pow_dvd_pow p hsucc_le).trans hpk_dvd)
  have hn_dvd : n ∣ p ^ e * m := hn_fac ▸ mul_dvd_mul_right (Nat.pow_dvd_pow p hk_le) m
  have hcop_pm : Nat.Coprime p m := by
    refine hp.coprime_iff_not_dvd.mpr fun hpm ↦ ?_
    have hdvd_succ : p ^ (k + 1) ∣ n := by
      rw [pow_succ, ← hn_fac]
      exact mul_dvd_mul_left (p ^ k) hpm
    have hle_fac := (hp.pow_dvd_iff_le_factorization hn_pos.ne').mp hdvd_succ
    omega
  have hu_pow_m : (residueUnitAt v b hbv) ^ m = 1 := by
    obtain ⟨t, ht⟩ := hn_dvd
    rw [← huc_pow, ← pow_mul, ht, pow_mul, pow_card_eq_one, one_pow]
  have hw_pow_m : w_R ^ m = 1 := by
    apply Subtype.ext
    rw [Subgroup.coe_pow, OneMemClass.coe_one]
    change (localMennickeChar hN φ hφ v (residueUnitAt v b hbv)) ^ m = 1
    rw [← map_pow, hu_pow_m, map_one]
  exact hχ_w_ne (eq_one_of_pow_coprime (multZMod_pow_eq_one p (χ w_R))
    (by rw [← map_pow, hw_pow_m, map_one]) hcop_pm)

/-! ### 4. Global Triviality of `SL_N(𝓞 K) ⧸ elemSubgroup N (𝓞 K)` (`4 ≤ N`) -/

private theorem false_of_prime_dvd_orderOf {K : Type} [Field K] [NumberField K]
    {N : ℕ} (hN : 4 ≤ N) {M : Type*} [CommGroup M]
    (φ : Matrix.SpecialLinearGroup (Fin N) (𝓞 K) →* M)
    (hφ : ∀ g ∈ elemSubgroup N (𝓞 K), φ g = 1)
    {p : ℕ} (hp : p.Prime)
    (v₀ : HeightOneSpectrum (𝓞 K)) (u₀ : (𝓞 K ⧸ v₀.asIdeal)ˣ)
    (hp_dvd : p ∣ orderOf (localMennickeChar hN φ hφ v₀ u₀)) : False := by
  obtain ⟨e, ⟨ζ₀, hζ₀⟩, hno_succ⟩ := exists_max_primRoot_prime_pow K hp
  by_cases he0 : e = 0
  · subst he0
    exact false_of_no_primRoot hN φ hφ hp (by simpa only [zero_add, pow_one] using hno_succ)
      v₀ u₀ hp_dvd
  · exact false_of_has_primRoot_pow hN φ hφ hp (by omega : 1 ≤ e) ζ₀ hζ₀ hno_succ v₀ u₀ hp_dvd

private theorem localMennickeChar_eq_one_of_commGroup_hom {K : Type} [Field K] [NumberField K]
    {N : ℕ} (hN : 4 ≤ N) {M : Type*} [CommGroup M]
    (φ : Matrix.SpecialLinearGroup (Fin N) (𝓞 K) →* M)
    (hφ : ∀ g ∈ elemSubgroup N (𝓞 K), φ g = 1)
    (v₀ : HeightOneSpectrum (𝓞 K)) (u₀ : (𝓞 K ⧸ v₀.asIdeal)ˣ) :
    localMennickeChar hN φ hφ v₀ u₀ = 1 := by
  by_contra hne
  obtain ⟨p, hp, hp_dvd⟩ := Nat.exists_prime_and_dvd (orderOf_eq_one_iff.not.mpr hne)
  exact false_of_prime_dvd_orderOf hN φ hφ hp v₀ u₀ hp_dvd

/-- **Prime-Order Local Mennicke Vanishing**: for every number field `K : Type`, `4 ≤ N`, prime `p`,
and homomorphism `φ : SL_N(𝓞 K) →* Multiplicative (ZMod p)` killing `elemSubgroup N (𝓞 K)`, every
local tame character `localMennickeChar hN φ hφ v₀` is identically `1`
(`\label{thm:bms-skt-local-triv}`). -/
theorem localMennickeChar_eq_one_of_prime_hom {K : Type} [Field K] [NumberField K]
    {N : ℕ} (hN : 4 ≤ N) {p : ℕ} (hp : p.Prime)
    (φ : Matrix.SpecialLinearGroup (Fin N) (𝓞 K) →* Multiplicative (ZMod p))
    (hφ : ∀ g ∈ elemSubgroup N (𝓞 K), φ g = 1)
    (v₀ : HeightOneSpectrum (𝓞 K)) (u₀ : (𝓞 K ⧸ v₀.asIdeal)ˣ) :
    localMennickeChar hN φ hφ v₀ u₀ = 1 := by
  by_contra hne
  have hdvd : orderOf (localMennickeChar hN φ hφ v₀ u₀) ∣ p :=
    orderOf_dvd_of_pow_eq_one (multZMod_pow_eq_one p _)
  have hp_dvd : p ∣ orderOf (localMennickeChar hN φ hφ v₀ u₀) := by
    rw [(hp.eq_one_or_self_of_dvd _ hdvd).resolve_left (orderOf_eq_one_iff.not.mpr hne)]
  exact false_of_prime_dvd_orderOf hN φ hφ hp v₀ u₀ hp_dvd

private theorem elemSubgroup_quot_mul_comm (K : Type) [Field K] [NumberField K] {N : ℕ}
    (hN : 4 ≤ N) [hNorm : (elemSubgroup N (𝓞 K)).Normal]
    (q₁ q₂ : Matrix.SpecialLinearGroup (Fin N) (𝓞 K) ⧸ elemSubgroup N (𝓞 K)) :
    q₁ * q₂ = q₂ * q₁ := by
  let hBass := DedekindRowReduction.bass_stable_two (𝓞 K)
  have hComm := (WhiteheadMennicke.normal_pair_comm_of_hasBassStab (𝓞 K) hBass hN).2.2
  obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective (elemSubgroup N (𝓞 K)) q₁
  obtain ⟨y, rfl⟩ := QuotientGroup.mk'_surjective (elemSubgroup N (𝓞 K)) q₂
  have hc : QuotientGroup.mk' (elemSubgroup N (𝓞 K)) ⁅x, y⁆ = 1 := by
    rw [QuotientGroup.mk'_apply]
    exact (QuotientGroup.eq_one_iff ⁅x, y⁆).mpr (hComm x y)
  rwa [map_commutatorElement, commutatorElement_eq_one_iff_mul_comm] at hc

/-- **Full-Level `SK_1(𝓞 K) = 1` from Quotient Finiteness**: if `SL_N(𝓞 K) ⧸ elemSubgroup N (𝓞 K)`
(`4 ≤ N`) is finite, then `elemSubgroup N (𝓞 K) = ⊤` (`\label{thm:bms-skt-finite-quot}`). -/
theorem elemSubgroup_eq_top_of_finite_quot (K : Type) [Field K] [NumberField K]
    {N : ℕ} (hN : 4 ≤ N)
    (hfin : Finite (Matrix.SpecialLinearGroup (Fin N) (𝓞 K) ⧸ elemSubgroup N (𝓞 K))) :
    elemSubgroup N (𝓞 K) = ⊤ := by
  let hBass := DedekindRowReduction.bass_stable_two (𝓞 K)
  let _ : (elemSubgroup N (𝓞 K)).Normal :=
    (WhiteheadMennicke.normal_pair_comm_of_hasBassStab (𝓞 K) hBass hN).1
  let E := elemSubgroup N (𝓞 K)
  let Q := Matrix.SpecialLinearGroup (Fin N) (𝓞 K) ⧸ E
  let mkQ := QuotientGroup.mk' E
  let _ : CommGroup Q :=
    { (inferInstance : Group Q) with mul_comm := elemSubgroup_quot_mul_comm K hN }
  let _ : Finite Q := hfin
  rw [eq_top_iff]
  intro g _
  by_contra hg_not
  have hmk_ne : mkQ g ≠ 1 := fun h1 ↦ hg_not <| by
    dsimp only [mkQ] at h1
    rw [QuotientGroup.mk'_apply] at h1
    exact (QuotientGroup.eq_one_iff g).mp h1
  obtain ⟨p, hp, ψ, q₀, hψ_ne⟩ := exists_prime_hom_of_nontrivial (G := Q) ⟨mkQ g, hmk_ne⟩
  obtain ⟨g₀, rfl⟩ := QuotientGroup.mk'_surjective E q₀
  let φ : Matrix.SpecialLinearGroup (Fin N) (𝓞 K) →* Multiplicative (ZMod p) := ψ.comp mkQ
  have hφ_elem : ∀ x ∈ E, φ x = 1 := fun x hx ↦ by
    dsimp only [φ, mkQ]
    rw [MonoidHom.comp_apply, QuotientGroup.mk'_apply, (QuotientGroup.eq_one_iff x).mpr hx, map_one]
  exact hψ_ne (hom_eq_one_of_forall_localMennickeChar_eq_one hN φ hφ_elem
    (fun v u ↦ localMennickeChar_eq_one_of_prime_hom hN hp φ hφ_elem v u) g₀)

/-- **Bass–Milnor–Serre Full-Level `SK_1(𝓞 K) = 1` Theorem**: for every number field `K : Type`
and rank `4 ≤ N`, `elemSubgroup N (𝓞 K) = ⊤` inside `SL_N(𝓞 K)` (`\label{thm:bms-skt-top}`). -/
theorem elemSubgroup_eq_top
    (K : Type) [Field K] [NumberField K] {N : ℕ} (hN : 4 ≤ N) :
    elemSubgroup N (𝓞 K) = ⊤ := by
  let hBass := DedekindRowReduction.bass_stable_two (𝓞 K)
  let _ : (elemSubgroup N (𝓞 K)).Normal :=
    (WhiteheadMennicke.normal_pair_comm_of_hasBassStab (𝓞 K) hBass hN).1
  let E := elemSubgroup N (𝓞 K)
  let Q := Matrix.SpecialLinearGroup (Fin N) (𝓞 K) ⧸ E
  let mkQ := QuotientGroup.mk' E
  let _ : CommGroup Q :=
    { (inferInstance : Group Q) with mul_comm := elemSubgroup_quot_mul_comm K hN }
  have hmk_elem : ∀ x ∈ E, mkQ x = 1 := fun x hx ↦ by
    dsimp only [mkQ]
    rw [QuotientGroup.mk'_apply]
    exact (QuotientGroup.eq_one_iff x).mpr hx
  have hall_one := hom_eq_one_of_forall_localMennickeChar_eq_one hN mkQ hmk_elem
    (fun v u ↦ localMennickeChar_eq_one_of_commGroup_hom hN mkQ hmk_elem v u)
  rw [eq_top_iff]
  intro g _
  have h1 := hall_one g
  dsimp only [mkQ] at h1
  rw [QuotientGroup.mk'_apply] at h1
  exact (QuotientGroup.eq_one_iff g).mp h1

/-- **Rank-`12` Elementary Generation (`elemSubgroup 12 (𝓞 F₀) = ⊤`)** for every number field
`F₀ : Type` (`\label{cor:bms-skt-twelve}`). -/
theorem elemSubgroup_twelve_eq_top (F₀ : Type) [Field F₀] [NumberField F₀] :
    elemSubgroup 12 (𝓞 F₀) = ⊤ :=
  elemSubgroup_eq_top F₀ (by omega : 4 ≤ 12)

/-- Closed `0`-binder ground witness exercising `localMennickeChar_eq_one_of_prime_hom` over `ℚ`
(`\label{prop:bms-skt-ground}`). -/
theorem ground_special_k1_trivial :
    ∀ (v : HeightOneSpectrum (𝓞 ℚ)) (u : (𝓞 ℚ ⧸ v.asIdeal)ˣ),
      localMennickeChar (by omega : 4 ≤ 4)
        (1 : Matrix.SpecialLinearGroup (Fin 4) (𝓞 ℚ) →* Multiplicative (ZMod 2))
        (fun _ _ ↦ rfl) v u = 1 :=
  fun v u ↦ localMennickeChar_eq_one_of_prime_hom (by omega : 4 ≤ 4) Nat.prime_two 1
    (fun _ _ ↦ rfl) v u

end PaperLib.Algebra.KTheory.BassMilnorSerre.SpecialK1Trivial

end
