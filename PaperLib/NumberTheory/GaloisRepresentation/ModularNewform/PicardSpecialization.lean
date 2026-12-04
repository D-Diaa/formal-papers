/-
Copyright (c) 2026 Formal Papers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers
-/
module

public import PaperLib.NumberTheory.GaloisRepresentation.ModularNewform.ModularPicardReduction

import Mathlib.RingTheory.Noetherian.Basic
import TauCeti.Algebra.Category.ModuleCat.Sheaf.Invertible.FinitePresentation
import TauCeti.AlgebraicGeometry.Cohomology.FlatBaseChange
import TauCeti.AlgebraicGeometry.Cohomology.ProjectiveLine.Finite
import TauCeti.AlgebraicGeometry.Cohomology.ScalarQuotient
import TauCeti.AlgebraicGeometry.LineBundle.BaseChange
import TauCeti.AlgebraicGeometry.LineBundle.Power
import TauCeti.AlgebraicGeometry.Modules.AffineGlobalSections
import TauCeti.AlgebraicGeometry.Modules.Pullback.BaseChange
import TauCeti.AlgebraicGeometry.Modules.Tensor.Sections
import TauCeti.AlgebraicGeometry.WeilDivisor.Scheme.RiemannRoch.Space

/-!
# Prime-to-`ℓ` Torsion Injectivity of DVR Picard Specialization on `X₁(L)`

This module establishes two key injectivity results for the Picard group of the modular curve
`X₁(L)` (`L ≥ 4`, prime `ℓ ∤ L`):

1. **Base-field extension injectivity on `Pic⁰`** (`pullback_eq_one_of_eulerDegree_eq_zero`):
   for any field extension `K → Ω` over `ℤ_{(ℓ)}` with `X₁(L)_K` and `X₁(L)_Ω` integral, a
   degree-zero line-bundle class on `X₁(L)_K` that becomes trivial over `Ω` is already trivial
   over `K`.
2. **Prime-to-`ℓ` torsion injectivity of DVR Picard specialization**
   (`picardSpecializationHom_torsion_injective`): for any discrete valuation ring `V` flat over
   `ℤ_{(ℓ)}` with fraction field `K` and residue field `k` of characteristic `ℓ`, and any natural
   number `n` with `¬ ℓ ∣ n`, the specialization homomorphism
   `picardSpecializationHom : Pic(X₁(L)_K) →* Pic(X₁(L)_k)` is injective on `n`-torsion.

## Main Declarations

* `eq_one_of_eulerDegree_eq_zero_of_nontrivial_cohomology_zero`
* `pullback_eq_one_of_eulerDegree_eq_zero`
* `picardSpecializationHom_torsion_injective`
-/

public section

open CategoryTheory Limits AlgebraicGeometry IsLocalRing Order Opposite TopologicalSpace
open scoped MonoidalCategory TensorProduct
open TauCeti TauCeti.AlgebraicGeometry
open PaperLib.GaloisRepresentation.ModularNewform.ModularCurveReduction
open PaperLib.GaloisRepresentation.ModularNewform.ModularInfinitySmooth
open PaperLib.GaloisRepresentation.ModularNewform.ModularProperModel
open PaperLib.GaloisRepresentation.ModularNewform.ModularFiberIntegrality
open PaperLib.GaloisRepresentation.ModularNewform.ModularCurvePicard
open PaperLib.GaloisRepresentation.ModularNewform.ModularDivisorReduction
open PaperLib.GaloisRepresentation.ModularNewform.ModularDivisorDescent
open PaperLib.GaloisRepresentation.ModularNewform.ModularPicardReduction

namespace PaperLib.GaloisRepresentation.ModularNewform.PicardSpecialization

/-! ### 1. Pure Commutative Algebra: Newton `n`-th Root Lifting and Pushout Quotients -/

section CommutativeAlgebra

/-- First-order binomial remainder: `(1 - d)^n - (1 - n d) ∈ (d^2)`. -/
private lemma pow_one_sub_sub_linear_mem_span_sq {R : Type*} [CommRing R] (d : R) (n : ℕ) :
    (1 - d) ^ n - (1 - (n : R) * d) ∈ Ideal.span ({d ^ 2} : Set R) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hid : (1 - d) ^ (n + 1) - (1 - ((n + 1 : ℕ) : R) * d) =
        (1 - d) * ((1 - d) ^ n - (1 - (n : R) * d)) + (n : R) * d ^ 2 := by
      rw [pow_succ']
      push_cast
      ring
    rw [hid]
    exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ ih)
      (Ideal.mul_mem_left _ _ (Ideal.subset_span rfl))

/-- First-order Taylor remainder: `(a + δ)^n - a^n - n a^{n-1} δ ∈ (δ^2)` for `n ≥ 1`. -/
private lemma pow_add_sub_linear_mem_span_sq {R : Type*} [CommRing R] (a δ : R) :
    ∀ n : ℕ, 1 ≤ n →
      (a + δ) ^ n - a ^ n - (n : R) * a ^ (n - 1) * δ ∈ Ideal.span ({δ ^ 2} : Set R)
  | 0, h => by omega
  | 1, _ => by simp
  | n + 2, _ => by
    have ih := pow_add_sub_linear_mem_span_sq a δ (n + 1) (by omega)
    have hid : (a + δ) ^ (n + 2) - a ^ (n + 2) - ((n + 2 : ℕ) : R) * a ^ (n + 1) * δ =
        (a + δ) * ((a + δ) ^ (n + 1) - a ^ (n + 1) - ((n + 1 : ℕ) : R) * a ^ n * δ) +
          ((n + 1 : ℕ) : R) * a ^ n * δ ^ 2 := by
      rw [pow_succ']
      push_cast
      ring
    have h0 : n + 1 - 1 = n := by omega
    have h1 : n + 2 - 1 = n + 1 := by omega
    rw [h0] at ih
    rw [h1, hid]
    exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ ih)
      (Ideal.mul_mem_left _ _ (Ideal.subset_span rfl))

/-- If `x ∈ (π^m)` with `m ≥ 1`, then `x^2 ∈ (π^{m+1})`. -/
private lemma sq_mem_span_pow_succ {R : Type*} [CommRing R] {π x : R} {m : ℕ} (hm : 1 ≤ m)
    (hx : x ∈ Ideal.span ({π ^ m} : Set R)) :
    x ^ 2 ∈ Ideal.span ({π ^ (m + 1)} : Set R) := by
  rw [Ideal.mem_span_singleton] at hx ⊢
  obtain ⟨q, rfl⟩ := hx
  refine ⟨π ^ (m - 1) * q ^ 2, ?_⟩
  have h1 : m + 1 + (m - 1) = m + m := by omega
  calc (π ^ m * q) ^ 2 = π ^ (m + m) * q ^ 2 := by rw [mul_pow, ← pow_mul, mul_two]
    _ = π ^ (m + 1 + (m - 1)) * q ^ 2 := by rw [h1]
    _ = π ^ (m + 1) * (π ^ (m - 1) * q ^ 2) := by rw [pow_add, mul_assoc]

/-- One Newton step lifting a root of `r^n u ≡ 1 (mod π^m)` to `mod π^{m+1}`. -/
private lemma exists_newton_nth_root_step {R : Type*} [CommRing R] (π u : R) {n m : ℕ}
    (hn : IsUnit (n : R)) (hm : 1 ≤ m) (r : R)
    (hr : r ^ n * u - 1 ∈ Ideal.span ({π ^ m} : Set R)) :
    ∃ r' : R, r' - r ∈ Ideal.span ({π ^ m} : Set R) ∧
      r' ^ n * u - 1 ∈ Ideal.span ({π ^ (m + 1)} : Set R) := by
  let invN : R := ↑(hn.unit⁻¹)
  let c := r ^ n * u - 1
  let d := invN * c
  refine ⟨r * (1 - d), ?_, ?_⟩
  · have hsub : r * (1 - d) - r = (-r * invN) * c := by ring
    rw [hsub]
    exact Ideal.mul_mem_left _ _ hr
  · have hc2 : c ^ 2 ∈ Ideal.span ({π ^ (m + 1)} : Set R) := sq_mem_span_pow_succ hm hr
    have hd2 : d ^ 2 ∈ Ideal.span ({π ^ (m + 1)} : Set R) := by
      have : d ^ 2 = invN ^ 2 * c ^ 2 := by dsimp only [d]; ring
      rw [this]
      exact Ideal.mul_mem_left _ _ hc2
    have hnd : (n : R) * d = c := by
      dsimp only [d, invN]
      rw [← mul_assoc]
      have h1 : (n : R) * (↑(hn.unit⁻¹) : R) = 1 := by
        simp
      rw [h1, one_mul]
    have hrem := pow_one_sub_sub_linear_mem_span_sq d n
    have hrem' : (1 - d) ^ n - (1 - c) ∈ Ideal.span ({π ^ (m + 1)} : Set R) := by
      rw [← hnd]
      exact (Ideal.span_singleton_le_iff_mem _).mpr hd2 hrem
    have hid : (r * (1 - d)) ^ n * u - 1 =
        (1 + c) * ((1 - d) ^ n - (1 - c)) - c ^ 2 := by
      rw [mul_pow]
      have hru : r ^ n * u = 1 + c := by dsimp only [c]; ring
      calc r ^ n * (1 - d) ^ n * u - 1 = (r ^ n * u) * (1 - d) ^ n - 1 := by ring
        _ = (1 + c) * (1 - d) ^ n - 1 := by rw [hru]
        _ = (1 + c) * ((1 - d) ^ n - (1 - c)) - c ^ 2 := by ring
    rw [hid]
    exact Ideal.sub_mem _ (Ideal.mul_mem_left _ _ hrem') hc2

/-- Uniqueness of Newton lifts: two roots of `r^n u ≡ 1 (mod π^{m+1})` agreeing `mod π^m`
(`m ≥ 1`) already agree `mod π^{m+1}`. -/
private lemma newton_nth_root_unique_mod_pow {R : Type*} [CommRing R] (π u : R) {n m : ℕ}
    (hn0 : 1 ≤ n) (hn : IsUnit (n : R)) (hm : 1 ≤ m) {r₁ r₂ : R}
    (hdiff : r₁ - r₂ ∈ Ideal.span ({π ^ m} : Set R))
    (hr₁ : r₁ ^ n * u - 1 ∈ Ideal.span ({π ^ (m + 1)} : Set R))
    (hr₂ : r₂ ^ n * u - 1 ∈ Ideal.span ({π ^ (m + 1)} : Set R)) :
    r₁ - r₂ ∈ Ideal.span ({π ^ (m + 1)} : Set R) := by
  let invN : R := ↑(hn.unit⁻¹)
  let δ := r₁ - r₂
  have hδ2 : δ ^ 2 ∈ Ideal.span ({π ^ (m + 1)} : Set R) := sq_mem_span_pow_succ hm hdiff
  have hr1_eq : r₁ = r₂ + δ := by dsimp only [δ]; ring
  have hpow : (r₂ + δ) ^ n - r₂ ^ n - (n : R) * r₂ ^ (n - 1) * δ ∈
      Ideal.span ({π ^ (m + 1)} : Set R) :=
    (Ideal.span_singleton_le_iff_mem _).mpr hδ2 (pow_add_sub_linear_mem_span_sq r₂ δ n hn0)
  have hdiff_pow : ((r₂ + δ) ^ n - r₂ ^ n) * u ∈ Ideal.span ({π ^ (m + 1)} : Set R) := by
    have : ((r₂ + δ) ^ n - r₂ ^ n) * u = (r₁ ^ n * u - 1) - (r₂ ^ n * u - 1) := by
      rw [hr1_eq]; ring
    rw [this]
    exact Ideal.sub_mem _ hr₁ hr₂
  have hlin : (n : R) * r₂ ^ (n - 1) * δ * u ∈ Ideal.span ({π ^ (m + 1)} : Set R) := by
    have : (n : R) * r₂ ^ (n - 1) * δ * u =
        ((r₂ + δ) ^ n - r₂ ^ n) * u -
          ((r₂ + δ) ^ n - r₂ ^ n - (n : R) * r₂ ^ (n - 1) * δ) * u := by ring
    rw [this]
    exact Ideal.sub_mem _ hdiff_pow (Ideal.mul_mem_right _ _ hpow)
  have hru_δ : (r₂ ^ n * u) * δ ∈ Ideal.span ({π ^ (m + 1)} : Set R) := by
    have hmul := Ideal.mul_mem_left _ (invN * r₂) hlin
    have h1 : invN * (n : R) = 1 := by
      dsimp only [invN]
      simp
    have hpow_eq : r₂ * r₂ ^ (n - 1) = r₂ ^ n := by
      cases n with
      | zero => omega
      | succ k => simp [pow_succ']
    have heq : (invN * r₂) * ((n : R) * r₂ ^ (n - 1) * δ * u) = (r₂ ^ n * u) * δ := by
      calc (invN * r₂) * ((n : R) * r₂ ^ (n - 1) * δ * u)
          = (invN * (n : R)) * (r₂ * r₂ ^ (n - 1)) * u * δ := by ring
        _ = (r₂ ^ n * u) * δ := by rw [h1, hpow_eq, one_mul]
    rwa [heq] at hmul
  have hfinal : δ = (r₂ ^ n * u) * δ - (r₂ ^ n * u - 1) * δ := by ring
  rw [show r₁ - r₂ = δ from rfl, hfinal]
  exact Ideal.sub_mem _ hru_δ (Ideal.mul_mem_right _ _ hr₂)

/-- Construct an inductive sequence of Newton lifts `r : ℕ → R` starting from `r₁` at `m = 1`. -/
private lemma exists_newton_nth_root_seq {R : Type*} [CommRing R] (π u : R) {n : ℕ}
    (hn : IsUnit (n : R)) (r₁ : R)
    (hr₁ : r₁ ^ n * u - 1 ∈ Ideal.span ({π} : Set R)) :
    ∃ r : ℕ → R, r 1 = r₁ ∧
      (∀ m, 1 ≤ m → r m ^ n * u - 1 ∈ Ideal.span ({π ^ m} : Set R)) ∧
      (∀ m, 1 ≤ m → r (m + 1) - r m ∈ Ideal.span ({π ^ m} : Set R)) := by
  let step : ∀ (m : ℕ) (x : {a : R // a ^ n * u - 1 ∈ Ideal.span ({π ^ (m + 1)} : Set R)}),
      {b : R // b ^ n * u - 1 ∈ Ideal.span ({π ^ (m + 2)} : Set R)} := fun m x ↦
    let h := exists_newton_nth_root_step π u hn (Nat.succ_le_succ (Nat.zero_le m)) x.1 x.2
    ⟨h.choose, h.choose_spec.2⟩
  let seq : ∀ m : ℕ, {a : R // a ^ n * u - 1 ∈ Ideal.span ({π ^ (m + 1)} : Set R)} :=
    Nat.rec ⟨r₁, by simpa using hr₁⟩ step
  refine ⟨fun m ↦ match m with | 0 => 0 | k + 1 => (seq k).1, rfl, ?_, ?_⟩
  · intro m hm
    cases m with
    | zero => omega
    | succ k => exact (seq k).2
  · intro m hm
    cases m with
    | zero => omega
    | succ k =>
      dsimp only [seq, step]
      exact (exists_newton_nth_root_step π u hn (Nat.succ_le_succ (Nat.zero_le k))
        (seq k).1 (seq k).2).choose_spec.1

/-- Any two compatible Newton-lift sequences for the same `u` that agree `mod π` agree `mod π^m`
for all `m ≥ 1`. -/
private lemma newton_nth_root_seq_unique {R : Type*} [CommRing R] (π u : R) {n : ℕ}
    (hn0 : 1 ≤ n) (hn : IsUnit (n : R)) (a b : ℕ → R)
    (h1 : a 1 - b 1 ∈ Ideal.span ({π} : Set R))
    (ha : ∀ m, 1 ≤ m → a m ^ n * u - 1 ∈ Ideal.span ({π ^ m} : Set R))
    (hb : ∀ m, 1 ≤ m → b m ^ n * u - 1 ∈ Ideal.span ({π ^ m} : Set R))
    (ha_step : ∀ m, 1 ≤ m → a (m + 1) - a m ∈ Ideal.span ({π ^ m} : Set R))
    (hb_step : ∀ m, 1 ≤ m → b (m + 1) - b m ∈ Ideal.span ({π ^ m} : Set R)) :
    ∀ m, 1 ≤ m → a m - b m ∈ Ideal.span ({π ^ m} : Set R) := by
  intro m hm
  induction m, hm using Nat.le_induction with
  | base => simpa using h1
  | succ m hm ih =>
    have hdiff : a (m + 1) - b (m + 1) ∈ Ideal.span ({π ^ m} : Set R) := by
      have hid : a (m + 1) - b (m + 1) = (a (m + 1) - a m) + (a m - b m) - (b (m + 1) - b m) := by
        ring
      rw [hid]
      exact Ideal.sub_mem _ (Ideal.add_mem _ (ha_step m hm) ih) (hb_step m hm)
    exact newton_nth_root_unique_mod_pow π u hn0 hn hm hdiff
      (ha (m + 1) (by omega)) (hb (m + 1) (by omega))

/-- Pushout of a quotient ring map `q : V ↠ k` with kernel `(π)` along `f : V →+* A` is surjective
with kernel `(f π)`. -/
private lemma isPushout_quotient_span {V k A B : Type} [CommRing V] [CommRing k]
    [CommRing A] [CommRing B] (q : V →+* k) (f : V →+* A) (g : k →+* B) (p : A →+* B)
    (hq_surj : Function.Surjective q) {π : V} (hq_ker : RingHom.ker q = Ideal.span ({π} : Set V))
    (hpush : IsPushout (CommRingCat.ofHom q) (CommRingCat.ofHom f)
      (CommRingCat.ofHom g) (CommRingCat.ofHom p)) :
    Function.Surjective p ∧ RingHom.ker p = Ideal.span ({f π} : Set A) := by
  let I : Ideal A := Ideal.span {f π}
  let mkA : A →+* A ⧸ I := Ideal.Quotient.mk I
  have hker_le : ∀ x ∈ RingHom.ker q, (mkA.comp f) x = 0 := fun x hx ↦ by
    rw [hq_ker, Ideal.mem_span_singleton] at hx
    obtain ⟨c, rfl⟩ := hx
    rw [RingHom.comp_apply, map_mul, map_mul,
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl), zero_mul]
  let gA : k →+* A ⧸ I :=
    (Ideal.Quotient.lift (RingHom.ker q) (mkA.comp f) hker_le).comp
      (RingHom.quotientKerEquivOfSurjective hq_surj).symm.toRingHom
  have hgA_q : gA.comp q = mkA.comp f := by
    ext v
    change Ideal.Quotient.lift (RingHom.ker q) (mkA.comp f) hker_le
        ((RingHom.quotientKerEquivOfSurjective hq_surj).symm (q v)) = mkA (f v)
    have hq_eq : (RingHom.quotientKerEquivOfSurjective hq_surj).symm (q v) =
        Ideal.Quotient.mk (RingHom.ker q) v :=
      (RingHom.quotientKerEquivOfSurjective hq_surj).injective (by simp)
    rw [hq_eq, Ideal.Quotient.lift_mk]
    rfl
  let coconeQ : PushoutCocone (CommRingCat.ofHom q) (CommRingCat.ofHom f) :=
    PushoutCocone.mk (CommRingCat.ofHom gA) (CommRingCat.ofHom mkA)
      (CommRingCat.hom_ext hgA_q)
  have hLift : ∀ (s : PushoutCocone (CommRingCat.ofHom q) (CommRingCat.ofHom f)) (a : A),
      a ∈ I → s.inr.hom a = 0 := fun s a ha ↦ by
    rw [Ideal.mem_span_singleton] at ha
    obtain ⟨c, rfl⟩ := ha
    rw [map_mul]
    have hπ0 : s.inr.hom (f π) = 0 := by
      have hsq := congrArg (fun φ : CommRingCat.of V ⟶ s.pt ↦ φ.hom π) s.condition
      have hqπ : q π = 0 := hq_ker.ge (Ideal.subset_span rfl)
      simpa [hqπ] using hsq.symm
    rw [hπ0, zero_mul]
  have hcolimQ : IsColimit coconeQ :=
    PushoutCocone.IsColimit.mk _
      (fun s ↦ CommRingCat.ofHom (Ideal.Quotient.lift I s.inr.hom (hLift s)))
      (fun s ↦ by
        apply CommRingCat.hom_ext
        ext y
        obtain ⟨v, rfl⟩ := hq_surj y
        have hsq := congrArg (fun φ : CommRingCat.of V ⟶ s.pt ↦ φ.hom v) s.condition
        change Ideal.Quotient.lift I s.inr.hom (hLift s) (gA (q v)) = s.inl.hom (q v)
        rw [show gA (q v) = mkA (f v) from RingHom.congr_fun hgA_q v, Ideal.Quotient.lift_mk]
        exact hsq.symm)
      (fun s ↦ by
        apply CommRingCat.hom_ext
        ext a
        exact Ideal.Quotient.lift_mk I s.inr.hom (hLift s))
      (fun s m _ hmr ↦ by
        apply CommRingCat.hom_ext
        refine RingHom.ext fun x ↦ ?_
        obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective (I := I) x
        exact congrArg (fun φ : CommRingCat.of A ⟶ s.pt ↦ φ.hom a) hmr)
  let e : CommRingCat.of (A ⧸ I) ≅ CommRingCat.of B :=
    IsColimit.coconePointUniqueUpToIso hcolimQ hpush.isColimit
  have hp_eq : e.hom.hom.comp mkA = p := by
    have h := IsColimit.comp_coconePointUniqueUpToIso_hom hcolimQ hpush.isColimit .right
    exact congrArg CommRingCat.Hom.hom h
  have he_bij : Function.Bijective e.hom.hom :=
    (ConcreteCategory.isIso_iff_bijective e.hom).mp inferInstance
  refine ⟨?_, ?_⟩
  · rw [← hp_eq]
    exact he_bij.2.comp Ideal.Quotient.mk_surjective
  · ext a
    rw [RingHom.mem_ker, ← hp_eq, RingHom.comp_apply,
      map_eq_zero_iff e.hom.hom he_bij.1, Ideal.Quotient.eq_zero_iff_mem]

/-- Pushout of `V → Frac(V)` along an injective ring hom `V → A` into a domain `A` produces an
injective ring hom `A → B`. -/
private lemma injective_of_isPushout_isFractionRing {V K A B : Type} [CommRing V] [IsDomain V]
    [Field K] [Algebra V K] [IsFractionRing V K] [CommRing A] [IsDomain A] [CommRing B]
    (f : V →+* A) (hf_inj : Function.Injective f) (g : K →+* B) (p : A →+* B)
    (hpush : IsPushout (CommRingCat.ofHom (algebraMap V K)) (CommRingCat.ofHom f)
      (CommRingCat.ofHom g) (CommRingCat.ofHom p)) :
    Function.Injective p := by
  let FA := FractionRing A
  have hunit : ∀ s : nonZeroDivisors V, IsUnit ((algebraMap A FA).comp f s) := fun s ↦ by
    refine isUnit_iff_ne_zero.mpr ?_
    rw [RingHom.comp_apply]
    have hs0 : (s : V) ≠ 0 := nonZeroDivisors.ne_zero s.2
    have hfs0 : f s ≠ 0 := fun h ↦ hs0 (hf_inj (h.trans (map_zero f).symm))
    exact (map_ne_zero_iff (algebraMap A FA) (IsFractionRing.injective A FA)).mpr hfs0
  let liftK : K →+* FA := IsLocalization.lift (M := nonZeroDivisors V) hunit
  have hcomm : CommRingCat.ofHom (algebraMap V K) ≫ CommRingCat.ofHom liftK =
      CommRingCat.ofHom f ≫ CommRingCat.ofHom (algebraMap A FA) := by
    apply CommRingCat.hom_ext
    refine RingHom.ext fun v ↦ ?_
    change IsLocalization.lift (M := nonZeroDivisors V) hunit (algebraMap V K v) =
      (algebraMap A FA) (f v)
    exact IsLocalization.lift_eq (M := nonZeroDivisors V) hunit v
  let desc : CommRingCat.of B ⟶ CommRingCat.of FA :=
    hpush.isColimit.desc (PushoutCocone.mk (CommRingCat.ofHom liftK)
      (CommRingCat.ofHom (algebraMap A FA)) hcomm)
  have hfac : desc.hom.comp p = algebraMap A FA := by
    have h := hpush.isColimit.fac (PushoutCocone.mk (CommRingCat.ofHom liftK)
      (CommRingCat.ofHom (algebraMap A FA)) hcomm) .right
    exact congrArg CommRingCat.Hom.hom h
  have hinj : Function.Injective (desc.hom.comp p) := by
    rw [hfac]
    exact IsFractionRing.injective A FA
  exact Function.Injective.of_comp (f := desc.hom) hinj

/-- On a Noetherian `V`-module `M`, the `π`-power torsion is killed by a uniform power of `π`. -/
private lemma exists_pow_smul_eq_zero_of_moduleFinite {V M : Type*} [CommRing V]
    [IsNoetherianRing V] [AddCommGroup M] [Module V M] [Module.Finite V M] (π : V) :
    ∃ k : ℕ, ∀ (m : ℕ) (y : M), π ^ m • y = 0 → π ^ k • y = 0 := by
  let N : ℕ →o Submodule V M :=
    { toFun := fun m ↦ LinearMap.ker (LinearMap.lsmul V M (π ^ m))
      monotone' := fun m₁ m₂ h y hy ↦ by
        rw [LinearMap.mem_ker, LinearMap.lsmul_apply] at hy ⊢
        obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
        rw [pow_add, mul_comm, mul_smul, hy, smul_zero] }
  obtain ⟨k, hk⟩ := monotone_stabilizes_iff_noetherian.mpr (inferInstance : IsNoetherian V M) N
  refine ⟨k, fun m y hy ↦ ?_⟩
  rcases le_total m k with hmk | hkm
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmk
    rw [pow_add, mul_comm, mul_smul, hy, smul_zero]
  · have hyN : y ∈ N m := hy
    rw [← hk m hkm] at hyN
    exact hyN

end CommutativeAlgebra

/-! ### 2. Triviality of Degree-Zero Line Bundles with a Nonzero Section & Field Descent -/

section DegreeZeroDescent

variable (L ℓ : ℕ) [NeZero L] [Fact ℓ.Prime] (h4 : 4 ≤ L) (hℓL : ¬ ℓ ∣ L)
  [IsDomain (Y1CoordRing ℚ L)]

/-- On an integral fiber `X₁(L)_K` over a field `K`, a degree-zero line bundle with a nonzero
global section is trivial. -/
theorem eq_one_of_eulerDegree_eq_zero_of_nontrivial_cohomology_zero
    (K : Type) [Field K] [Algebra (ZLocAt ℓ) K] [IsIntegral (X1Fiber L ℓ h4 hℓL K)]
    (ℒ : InvertibleSheaf (X1Fiber L ℓ h4 hℓL K))
    (hdeg : LineBundleClass.eulerDegree K (LineBundleClass.mk ℒ) = 0)
    (hH0 : Nontrivial (Scheme.Modules.Cohomology ℒ.obj 0)) :
    LineBundleClass.mk ℒ = 1 := by
  let XK := X1Fiber L ℓ h4 hℓL K
  have : IsLocallyNoetherian XK := LocallyOfFiniteType.isLocallyNoetherian (XK ↘ Spec (.of K))
  have : CompactSpace XK := (quasiCompact_iff_compactSpace (XK ↘ Spec (.of K))).mp inferInstance
  have : IsNoetherian XK := {}
  have := isDiscreteValuationRing_stalk_x1Fiber L ℓ h4 hℓL K
  have : FiniteDimensional K (Scheme.Modules.Cohomology (InvertibleSheaf.trivial XK).obj 1) :=
    finiteDimensional_cohomology_one_trivial_x1Fiber L ℓ h4 hℓL K
  have hdim := coheight_le_one_x1Fiber L ℓ h4 hℓL K
  obtain ⟨D, ⟨e⟩⟩ := SchemeWeilDivisor.exists_nonempty_iso_sheaf hdim ℒ
  have hclass : SchemeWeilDivisor.toLineBundleClass hdim D = LineBundleClass.mk ℒ :=
    (SchemeWeilDivisor.toLineBundleClass_eq_mk_iff hdim).mpr
      ⟨eqToIso (SchemeWeilDivisor.toInvertibleSheaf_obj hdim D) ≪≫ e.symm⟩
  have hrel : SchemeWeilDivisor.relativeDegree (XK ↘ Spec (.of K)) D = 0 := by
    rw [← InvertibleSheaf.eulerDegree_eq_relativeDegree K hdim e, ← LineBundleClass.eulerDegree_mk]
    exact hdeg
  have hΓ : Nontrivial Γ(SchemeWeilDivisor.sheaf D, ⊤) := by
    obtain ⟨x, y, hxy⟩ := hH0.exists_pair_ne
    refine ⟨⟨Scheme.Modules.cohomologyZeroEquiv _
        (Scheme.Modules.cohomologyMapLinear e.hom 0 x),
      Scheme.Modules.cohomologyZeroEquiv _
        (Scheme.Modules.cohomologyMapLinear e.hom 0 y), fun heq ↦ hxy ?_⟩⟩
    have h1 := (Scheme.Modules.cohomologyZeroEquiv _).injective heq
    have h2 := congrArg (Scheme.Modules.cohomologyMapLinear e.inv 0) h1
    simpa only [← LinearMap.comp_apply, ← Scheme.Modules.cohomologyMapLinear_comp,
      e.hom_inv_id, Scheme.Modules.cohomologyMapLinear_id, LinearMap.id_apply] using h2
  obtain ⟨E, hE⟩ :=
    (SchemeWeilDivisor.nonempty_completeLinearSystem_iff_nontrivial_globalSections_sheaf D).mpr hΓ
  obtain ⟨hEeff, γ, rfl⟩ :=
    (WeilDivisor.OrderSystem.mem_completeLinearSystem_iff_exists_principalDivisor _).mp hE
  have hEdeg : SchemeWeilDivisor.relativeDegree (XK ↘ Spec (.of K))
      (D + (WeilDivisor.OrderSystem.ofScheme XK).principalDivisor γ) = 0 := by
    rw [map_add, hrel, zero_add]
    exact SchemeWeilDivisor.relativeDegree_principalDivisor K hdim γ
  have hEzero : D + (WeilDivisor.OrderSystem.ofScheme XK).principalDivisor γ = 0 := by
    let E' := D + (WeilDivisor.OrderSystem.ofScheme XK).principalDivisor γ
    rw [SchemeWeilDivisor.relativeDegree_apply] at hEdeg
    have hterm_nonneg : ∀ y ∈ E'.support,
        0 ≤ E' y * ((XK ↘ Spec (.of K)).residueDegree y : ℤ) := fun y _ ↦
      mul_nonneg (hEeff y) (Int.natCast_nonneg _)
    have hterm_zero : ∀ y ∈ E'.support,
        E' y * ((XK ↘ Spec (.of K)).residueDegree y : ℤ) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg hterm_nonneg).mp hEdeg
    ext y
    by_cases hy : y ∈ E'.support
    · have hy_closed : IsClosed ({(y : XK)} : Set XK) :=
        (isClosed_singleton_iff_coheight_eq_one L ℓ h4 hℓL K y).mpr y.2
      have hne : ((XK ↘ Spec (.of K)).residueDegree y : ℤ) ≠ 0 :=
        Int.natCast_ne_zero.mpr (Scheme.Hom.residueDegree_ne_zero_of_isClosed _ hy_closed)
      exact (mul_eq_zero.mp (hterm_zero y hy)).resolve_right hne
    · exact Finsupp.notMem_support_iff.mp hy
  have hDprin : D = (WeilDivisor.OrderSystem.ofScheme XK).principalDivisor (-γ) := by
    rw [WeilDivisor.OrderSystem.principalDivisor_neg]
    exact eq_neg_of_add_eq_zero_left hEzero
  rw [← hclass, hDprin, ← SchemeWeilDivisor.classGroupToLineBundleClass_divisorClass,
    WeilDivisor.OrderSystem.divisorClass_principalDivisor,
    SchemeWeilDivisor.classGroupToLineBundleClass_zero]

/-- **Injectivity of base-field extension on `Pic⁰(X₁(L))`**: for any field extension `K → Ω` over
`ℤ_{(ℓ)}` with `X₁(L)_K` and `X₁(L)_Ω` integral, a degree-zero line bundle class on `X₁(L)_K`
pulling back to `1` on `X₁(L)_Ω` is already `1`. -/
theorem pullback_eq_one_of_eulerDegree_eq_zero
    (K Ω : Type) [Field K] [Algebra (ZLocAt ℓ) K] [Field Ω] [Algebra (ZLocAt ℓ) Ω]
    [Algebra K Ω] [IsScalarTower (ZLocAt ℓ) K Ω]
    [IsIntegral (X1Fiber L ℓ h4 hℓL K)] [IsIntegral (X1Fiber L ℓ h4 hℓL Ω)]
    (a : LineBundleClass (X1Fiber L ℓ h4 hℓL K))
    (hdeg : LineBundleClass.eulerDegree K a = 0)
    (hΩ : LineBundleClass.pullback (x1FiberBaseChange L ℓ h4 hℓL K Ω) a = 1) :
    a = 1 := by
  let XK := X1Fiber L ℓ h4 hℓL K
  let XΩ := X1Fiber L ℓ h4 hℓL Ω
  have : CompactSpace XK := (quasiCompact_iff_compactSpace (XK ↘ Spec (.of K))).mp inferInstance
  have : QuasiSeparatedSpace XK := inferInstance
  obtain ⟨ℒ, rfl⟩ := LineBundleClass.mk_surjective a
  rw [LineBundleClass.pullback_mk, ← LineBundleClass.mk_trivial,
    LineBundleClass.mk_eq_mk_iff] at hΩ
  obtain ⟨eΩ⟩ := hΩ
  have hfin_eq : Module.finrank K (Scheme.Modules.Cohomology ℒ.obj 0) =
      Module.finrank Ω (Scheme.Modules.Cohomology (InvertibleSheaf.trivial XΩ).obj 0) := by
    rw [← finrank_cohomology_pullback_eq_of_isPullback
      (isPullback_x1FiberBaseChange L ℓ h4 hℓL K Ω) ℒ.obj 0]
    exact Scheme.Modules.finrank_cohomology_congr Ω eΩ 0
  have hfin_pos :
      0 < Module.finrank Ω (Scheme.Modules.Cohomology (InvertibleSheaf.trivial XΩ).obj 0) := by
    have := isDiscreteValuationRing_stalk_x1Fiber L ℓ h4 hℓL Ω
    have : FiniteDimensional Ω (Scheme.Modules.Cohomology (InvertibleSheaf.trivial XΩ).obj 0) :=
      InvertibleSheaf.finiteDimensional_cohomology_zero Ω
        (coheight_le_one_x1Fiber L ℓ h4 hℓL Ω) (InvertibleSheaf.trivial XΩ)
    have hnt : Nontrivial (Scheme.Modules.Cohomology (InvertibleSheaf.trivial XΩ).obj 0) := by
      let oneX : Γ(𝟙_ XΩ.Modules, ⊤) := (1 : Γ(XΩ, ⊤))
      let s1 : Γ((InvertibleSheaf.trivial XΩ).obj, ⊤) :=
        (InvertibleSheaf.trivialObjIsoUnit XΩ).inv.app ⊤ oneX
      have hs1 : s1 ≠ 0 := fun h0 ↦ (one_ne_zero : (1 : Γ(XΩ, ⊤)) ≠ 0) (by
        have h1 := congrArg ((InvertibleSheaf.trivialObjIsoUnit XΩ).hom.app ⊤) h0
        dsimp only [s1] at h1
        rw [map_zero, ← ConcreteCategory.comp_apply, ← Scheme.Modules.Hom.comp_app,
          Iso.inv_hom_id, Scheme.Modules.Hom.id_app] at h1
        exact h1)
      refine ⟨⟨(Scheme.Modules.cohomologyZeroEquiv _).symm s1, 0, fun h ↦ hs1 (by
        have := congrArg (Scheme.Modules.cohomologyZeroEquiv _) h
        simpa only [AddEquiv.apply_symm_apply, map_zero] using this)⟩⟩
    exact Module.finrank_pos
  have hntK : Nontrivial (Scheme.Modules.Cohomology ℒ.obj 0) := by
    rw [← hfin_eq] at hfin_pos
    exact Module.nontrivial_of_finrank_pos hfin_pos
  exact eq_one_of_eulerDegree_eq_zero_of_nontrivial_cohomology_zero L ℓ h4 hℓL K ℒ hdeg hntK

end DegreeZeroDescent

/-! ### 3. Invertible Sheaf Helpers and DVR Torsion Injectivity -/

section TorsionInjectivity

/-- Identification `(L.tensorPow n).obj ≅ TauCeti.tensorPow L.obj n` for any invertible sheaf. -/
private noncomputable def invertibleSheafTensorPowObjIso {X : Scheme.{0}}
    (L : InvertibleSheaf X) : (n : ℕ) → (L.tensorPow n).obj ≅ TauCeti.tensorPow L.obj n
  | 0 =>
    eqToIso (congrArg ObjectProperty.FullSubcategory.obj (InvertibleSheaf.tensorPow_zero L)) ≪≫
      InvertibleSheaf.trivialObjIsoUnit X
  | n + 1 =>
    eqToIso (congrArg ObjectProperty.FullSubcategory.obj (InvertibleSheaf.tensorPow_succ L n)) ≪≫
      InvertibleSheaf.tensorProductObjIso (L.tensorPow n) L ≪≫
      (invertibleSheafTensorPowObjIso L n ⊗ᵢ Iso.refl L.obj) ≪≫
      TauCeti.tensorPowSuccIso L.obj n

/-- On an integral scheme, multiplication by a nonzero global function on an invertible sheaf is
a monomorphism. -/
private lemma mono_globalSectionsSmul_of_isIntegral {X : Scheme.{0}} [IsIntegral X]
    (L : InvertibleSheaf X) {f : Γ(X, ⊤)} (hf : f ≠ 0) :
    Mono (L.obj.globalSectionsSmul f) := by
  apply (SheafOfModules.forget _).mono_of_mono_map
  apply _root_.PresheafOfModules.mono_of_injective
  intro U s₁ s₂ hs
  let s₁' : Γ(L.obj, U.unop) := s₁
  let s₂' : Γ(L.obj, U.unop) := s₂
  have hs' : (L.obj.globalSectionsSmul f).app U.unop s₁' =
      (L.obj.globalSectionsSmul f).app U.unop s₂' := hs
  have hs0 : (L.obj.globalSectionsSmul f).app U.unop (s₁' - s₂') = 0 := by
    rw [map_sub, sub_eq_zero]
    exact hs'
  suffices h0 : s₁' - s₂' = 0 from sub_eq_zero.mp h0
  let s : Γ(L.obj, U.unop) := s₁' - s₂'
  have hcover : ∀ x ∈ U.unop, ∃ (W : X.Opens) (_ : x ∈ W) (i : W ⟶ U.unop),
      L.obj.presheaf.map i.op s = 0 := by
    intro x hxU
    obtain ⟨V, t, hxV⟩ := Scheme.Modules.exists_mem_trivialization L.obj x
    let W := U.unop ⊓ V
    have hxW : x ∈ W := ⟨hxU, hxV⟩
    have : Nonempty W := ⟨⟨x, hxW⟩⟩
    have : IsDomain Γ(X, W) := IsIntegral.component_integral W
    have hfW : X.presheaf.map W.leTop.op f ≠ 0 := fun hfw0 ↦
      hf (map_injective_of_isIntegral X W.leTop (hfw0.trans (map_zero _).symm))
    have hsmulW : X.presheaf.map W.leTop.op f •
        L.obj.presheaf.map (homOfLE (inf_le_left : W ≤ U.unop)).op s = 0 := by
      have hnat := (L.obj.globalSectionsSmul f).mapPresheaf.naturality_apply
        (homOfLE (inf_le_left : W ≤ U.unop)).op s
      have hlhs : (L.obj.globalSectionsSmul f).app W
          (L.obj.presheaf.map (homOfLE (inf_le_left : W ≤ U.unop)).op s) = 0 := by
        change ((L.obj.globalSectionsSmul f).mapPresheaf.app (op W))
          (L.obj.presheaf.map (homOfLE (inf_le_left : W ≤ U.unop)).op s) = 0
        rw [hnat]
        change L.obj.presheaf.map (homOfLE (inf_le_left : W ≤ U.unop)).op
          ((L.obj.globalSectionsSmul f).app U.unop s) = 0
        rw [hs0, map_zero]
      simpa [Scheme.Modules.globalSectionsSmul_app] using hlhs
    have hcoord := congrArg
      (Scheme.Modules.trivializationCoordinate L.obj t (homOfLE (inf_le_right : W ≤ V))) hsmulW
    rw [LinearEquiv.map_smul, map_zero, smul_eq_mul] at hcoord
    have hcs0 : Scheme.Modules.trivializationCoordinate L.obj t (homOfLE (inf_le_right : W ≤ V))
        (L.obj.presheaf.map (homOfLE (inf_le_left : W ≤ U.unop)).op s) = 0 :=
      (mul_eq_zero.mp hcoord).resolve_left hfW
    exact ⟨W, hxW, homOfLE (inf_le_left : W ≤ U.unop),
      (Scheme.Modules.trivializationCoordinate L.obj t
        (homOfLE (inf_le_right : W ≤ V))).injective
        (hcs0.trans (map_zero _).symm)⟩
  choose W hxW i hi using hcover
  have hle : U.unop ≤ ⨆ x : U.unop, W x.1 x.2 := fun x hx ↦
    Opens.mem_iSup.mpr ⟨⟨x, hx⟩, hxW x hx⟩
  refine TopCat.Sheaf.eq_of_locally_eq' ⟨L.obj.presheaf, L.obj.isSheaf⟩
    (fun x : U.unop ↦ W x.1 x.2) U.unop (fun x ↦ i x.1 x.2) hle s 0 fun x ↦ ?_
  rw [map_zero]
  exact hi x.1 x.2

/-- Construct a compatible family of global sections of `ℒ / πX^m ℒ` with nonzero reduction
modulo `πX`, given `ℒ^{⊗ n} ≅ 𝒪_{XV}` and `ιk^* ℒ ≅ 𝒪_{Xk}` with `IsUnit (n : V)`. -/
private lemma exists_compatible_scalarPowerQuotient_sections
    {V k : Type} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V]
    [Field k] [Algebra V k]
    {XV Xk : Scheme.{0}} [XV.Over (Spec (.of V))] [Xk.Over (Spec (.of k))]
    [IsIntegral Xk] [IsSeparated (XV ↘ Spec (.of V))]
    (ιk : Xk ⟶ XV)
    (hpb : IsPullback ιk (Xk ↘ Spec (.of k)) (XV ↘ Spec (.of V))
      (Spec.map (CommRingCat.ofHom (algebraMap V k))))
    (hq_surj : Function.Surjective (algebraMap V k))
    {π : V} (hq_ker : RingHom.ker (algebraMap V k) = Ideal.span ({π} : Set V))
    (hΓk_bij : Function.Bijective (Scheme.Modules.baseRingToGlobalSections k Xk))
    (eRes : IsLocalRing.ResidueField V ≃+* k)
    (heRes : ∀ v : V, eRes (IsLocalRing.residue V v) = algebraMap V k v)
    (ℒ : InvertibleSheaf XV) {n : ℕ} (hn0 : 1 ≤ n) (hn_unitV : IsUnit (n : V))
    (φ : TauCeti.tensorPow ℒ.obj n ≅ 𝟙_ XV.Modules)
    (ψ₀ : (Scheme.Modules.pullback ιk).obj ℒ.obj ≅ 𝟙_ Xk.Modules) :
    let πX : Γ(XV, ⊤) := Scheme.Modules.baseRingToGlobalSections V XV π
    ∃ xFam : ∀ m : ℕ, Scheme.Modules.Cohomology (ℒ.obj.scalarPowerQuotient πX m) 0,
      (∀ m : ℕ,
        Scheme.Modules.cohomologyMapLinear (ℒ.obj.scalarPowerQuotientTransition πX m.le_succ) 0
          (xFam (m + 1)) = xFam m) ∧
      xFam 1 ≠ 0 := by
  intro πX
  have : IsAffineHom ιk := MorphismProperty.of_isPullback hpb.flip inferInstance
  have hsepV : IsAffineHom (pullback.diagonal (XV ↘ Spec (.of V))) := inferInstance
  have hιk_quot : ∀ (W : XV.Opens), IsAffineOpen W →
      Function.Surjective (ιk.app W).hom ∧
        RingHom.ker (ιk.app W).hom = Ideal.span ({XV.presheaf.map W.leTop.op πX} : Set Γ(XV, W)) :=
    fun W hW ↦ by
      have hpush := Scheme.isPushout_baseRingToStructurePresheaf_of_isAffineOpen hpb hW
      have hres := isPushout_quotient_span (algebraMap V k)
        ((XV.baseRingToStructurePresheaf V).app (op W)).hom
        ((Xk.baseRingToStructurePresheaf k).app (op (ιk ⁻¹ᵁ W))).hom
        (ιk.app W).hom hq_surj hq_ker hpush
      have hπW : ((XV.baseRingToStructurePresheaf V).app (op W)).hom π =
          XV.presheaf.map W.leTop.op πX := by
        rw [Scheme.baseRingToStructurePresheaf_app]
        rfl
      simpa only [hπW] using hres
  -- Affine trivializing open cover `{U x}` of `ℒ` on `XV` with basis sections `e x`.
  have htriv_aff : ∀ x : XV, ∃ (V₀ U : XV.Opens) (_ : IsAffineOpen U) (_ : x ∈ U)
      (_hUV : U ≤ V₀),
      Nonempty (SheafOfModules.free (R := XV.ringCatSheaf.over V₀) PUnit ≅ ℒ.obj.over V₀) :=
    fun x ↦ by
      obtain ⟨V₀, t, hxV₀⟩ := Scheme.Modules.exists_mem_trivialization ℒ.obj x
      obtain ⟨_, ⟨U, hU, rfl⟩, hxU, hUV⟩ :=
        XV.isBasis_affineOpens.exists_subset_of_mem_open hxV₀ V₀.2
      exact ⟨V₀, U, hU, hxU, hUV, ⟨t⟩⟩
  choose V₀ U hU hxU hUV ht using htriv_aff
  let t := fun x ↦ (ht x).some
  let e : ∀ x : XV, Γ(ℒ.obj, U x) := fun x ↦
    ℒ.obj.presheaf.map (homOfLE (hUV x)).op (Scheme.Modules.trivializationGenerator ℒ.obj (t x))
  have he_basis : ∀ (x : XV) (W : XV.Opens) (i : W ⟶ U x),
      Function.Bijective fun r : Γ(XV, W) ↦ r • ℒ.obj.presheaf.map i.op (e x) := fun x W i ↦ by
    have hcomp : ℒ.obj.presheaf.map i.op (e x) =
        ℒ.obj.presheaf.map (i ≫ homOfLE (hUV x)).op
          (Scheme.Modules.trivializationGenerator ℒ.obj (t x)) := by
      dsimp only [e]
      rw [op_comp, Functor.map_comp, ConcreteCategory.comp_apply]
    simp_rw [hcomp]
    refine ⟨fun r₁ r₂ h ↦ ?_, fun s ↦ ?_⟩
    · dsimp only at h
      obtain ⟨r, -, hr_uniq⟩ :=
        Scheme.Modules.existsUnique_eq_smul_map_trivializationGenerator ℒ.obj (t x)
          (i ≫ homOfLE (hUV x))
          (r₁ • ℒ.obj.presheaf.map (i ≫ homOfLE (hUV x)).op
            (Scheme.Modules.trivializationGenerator ℒ.obj (t x)))
      exact (hr_uniq r₁ rfl).trans (hr_uniq r₂ h).symm
    · obtain ⟨r, hr, -⟩ :=
        Scheme.Modules.existsUnique_eq_smul_map_trivializationGenerator ℒ.obj (t x)
          (i ≫ homOfLE (hUV x)) s
      exact ⟨r, hr.symm⟩
  -- Transition functions `g x y` with `e x|_{xy} = g x y • e y|_{xy}`.
  have hg_ex : ∀ x y : XV, ∃ g : Γ(XV, U x ⊓ U y),
      ℒ.obj.presheaf.map (homOfLE inf_le_left).op (e x) =
        g • ℒ.obj.presheaf.map (homOfLE inf_le_right).op (e y) := fun x y ↦ by
    obtain ⟨g, hg⟩ := (he_basis y (U x ⊓ U y) (homOfLE inf_le_right)).2
      (ℒ.obj.presheaf.map (homOfLE inf_le_left).op (e x))
    exact ⟨g, hg.symm⟩
  choose g hg using hg_ex
  -- Trivialization functions `u x = φ(e x^{⊗ n}) ∈ Γ(XV, U x)ˣ` with `u x = g x y ^ n * u y`.
  let u : ∀ x : XV, Γ(XV, U x) := fun x ↦
    φ.hom.app (U x) (Scheme.Modules.tensorPowSection (e x) n)
  have hu_unit : ∀ x : XV, IsUnit (u x) := fun x ↦ by
    have hpow_bij := Scheme.Modules.bijective_smul_tensorPowSection (e x) (he_basis x) n
      (U x) (𝟙 (U x))
    let oneU : Γ(𝟙_ XV.Modules, U x) := (1 : Γ(XV, U x))
    obtain ⟨w, hw⟩ := hpow_bij.2 (φ.inv.app (U x) oneU)
    dsimp only at hw
    rw [op_id, CategoryTheory.Functor.map_id, ConcreteCategory.id_apply] at hw
    have h1 := congrArg (φ.hom.app (U x)) hw
    rw [Scheme.Modules.Hom.app_smul, ← ConcreteCategory.comp_apply, ← Scheme.Modules.Hom.comp_app,
      Iso.inv_hom_id, Scheme.Modules.Hom.id_app] at h1
    exact ⟨⟨u x, w, by rw [mul_comm]; exact h1, h1⟩, rfl⟩
  have hu_trans : ∀ x y : XV,
      XV.presheaf.map (homOfLE inf_le_left).op (u x) =
        g x y ^ n * XV.presheaf.map (homOfLE inf_le_right).op (u y) := fun x y ↦ by
    have hnatL : XV.presheaf.map (homOfLE inf_le_left).op (u x) =
        φ.hom.app (U x ⊓ U y) ((TauCeti.tensorPow ℒ.obj n).presheaf.map
          (homOfLE inf_le_left).op (Scheme.Modules.tensorPowSection (e x) n)) :=
      (φ.hom.mapPresheaf.naturality_apply (homOfLE inf_le_left).op _).symm
    have hnatR : XV.presheaf.map (homOfLE inf_le_right).op (u y) =
        φ.hom.app (U x ⊓ U y) ((TauCeti.tensorPow ℒ.obj n).presheaf.map
          (homOfLE inf_le_right).op (Scheme.Modules.tensorPowSection (e y) n)) :=
      (φ.hom.mapPresheaf.naturality_apply (homOfLE inf_le_right).op _).symm
    rw [hnatL, hnatR, Scheme.Modules.map_tensorPowSection, Scheme.Modules.map_tensorPowSection,
      hg x y, Scheme.Modules.tensorPowSection_smul, Scheme.Modules.Hom.app_smul]
    rfl
  -- Special-fiber coordinates `w x = ψ₀(ιk^* e x)` and inverses `rbar x`.
  let w : ∀ x : XV, Γ(Xk, ιk ⁻¹ᵁ U x) := fun x ↦
    ψ₀.hom.app (ιk ⁻¹ᵁ U x) (ιk.pullbackSections ℒ.obj (U x) (e x))
  have hrbar_ex : ∀ x : XV, ∃ r : Γ(Xk, ιk ⁻¹ᵁ U x), r * w x = 1 := fun x ↦ by
    have hspan : Submodule.span Γ(XV, U x) {e x} = ⊤ := eq_top_iff.mpr fun s _ ↦ by
      obtain ⟨r, hr⟩ := (he_basis x (U x) (𝟙 (U x))).2 s
      dsimp only at hr
      rw [op_id, CategoryTheory.Functor.map_id, ConcreteCategory.id_apply] at hr
      exact Submodule.mem_span_singleton.mpr ⟨r, hr⟩
    have hV : IsAffineOpen (ιk ⁻¹ᵁ U x) := (hU x).preimage ιk
    have hspan_k := ιk.span_singleton_pullbackSections_eq_top ℒ.obj (hU x) hV hspan
    let oneK : Γ(𝟙_ Xk.Modules, ιk ⁻¹ᵁ U x) := (1 : Γ(Xk, ιk ⁻¹ᵁ U x))
    obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp
      (hspan_k.ge (Submodule.mem_top (x := ψ₀.inv.app (ιk ⁻¹ᵁ U x) oneK)))
    refine ⟨r, ?_⟩
    have h1 := congrArg (ψ₀.hom.app (ιk ⁻¹ᵁ U x)) hr
    rw [Scheme.Modules.Hom.app_smul] at h1
    have h2 : ψ₀.hom.app (ιk ⁻¹ᵁ U x) (ψ₀.inv.app (ιk ⁻¹ᵁ U x) oneK) = oneK := by
      rw [← ConcreteCategory.comp_apply, ← Scheme.Modules.Hom.comp_app,
        Iso.inv_hom_id, Scheme.Modules.Hom.id_app]
      rfl
    exact h1.trans h2
  choose rbar hrbar using hrbar_ex
  have hrbar_trans : ∀ x y : XV,
      Xk.presheaf.map ((Opens.map ιk.base).map (homOfLE inf_le_left)).op (rbar x) *
          (ιk.app (U x ⊓ U y)) (g x y) =
        Xk.presheaf.map ((Opens.map ιk.base).map (homOfLE inf_le_right)).op (rbar y) := by
    intro x y
    have hw_trans :
        Xk.presheaf.map ((Opens.map ιk.base).map (homOfLE inf_le_left)).op (w x) =
          (ιk.app (U x ⊓ U y)) (g x y) *
            Xk.presheaf.map ((Opens.map ιk.base).map (homOfLE inf_le_right)).op (w y) := by
      have hnatL : Xk.presheaf.map ((Opens.map ιk.base).map (homOfLE inf_le_left)).op (w x) =
          ψ₀.hom.app (ιk ⁻¹ᵁ (U x ⊓ U y))
            (((Scheme.Modules.pullback ιk).obj ℒ.obj).presheaf.map
              ((Opens.map ιk.base).map (homOfLE inf_le_left)).op
              (ιk.pullbackSections ℒ.obj (U x) (e x))) :=
        (ψ₀.hom.mapPresheaf.naturality_apply
          ((Opens.map ιk.base).map (homOfLE inf_le_left)).op _).symm
      have hnatR : Xk.presheaf.map ((Opens.map ιk.base).map (homOfLE inf_le_right)).op (w y) =
          ψ₀.hom.app (ιk ⁻¹ᵁ (U x ⊓ U y))
            (((Scheme.Modules.pullback ιk).obj ℒ.obj).presheaf.map
              ((Opens.map ιk.base).map (homOfLE inf_le_right)).op
              (ιk.pullbackSections ℒ.obj (U y) (e y))) :=
        (ψ₀.hom.mapPresheaf.naturality_apply
          ((Opens.map ιk.base).map (homOfLE inf_le_right)).op _).symm
      rw [hnatL, hnatR, ιk.pullbackSections_restrict, ιk.pullbackSections_restrict, hg x y,
        map_smulₛₗ, Scheme.Modules.Hom.app_smul]
      rfl
    have hrx : Xk.presheaf.map
          ((Opens.map ιk.base).map (homOfLE (inf_le_left : U x ⊓ U y ≤ U x))).op (rbar x) *
        Xk.presheaf.map
          ((Opens.map ιk.base).map (homOfLE (inf_le_left : U x ⊓ U y ≤ U x))).op (w x) = 1 := by
      rw [← map_mul, hrbar x, map_one]
    have hry : Xk.presheaf.map
          ((Opens.map ιk.base).map (homOfLE (inf_le_right : U x ⊓ U y ≤ U y))).op (rbar y) *
        Xk.presheaf.map
          ((Opens.map ιk.base).map (homOfLE (inf_le_right : U x ⊓ U y ≤ U y))).op (w y) = 1 := by
      rw [← map_mul, hrbar y, map_one]
    have hwy_unit : IsUnit (Xk.presheaf.map
        ((Opens.map ιk.base).map (homOfLE (inf_le_right : U x ⊓ U y ≤ U y))).op (w y)) :=
      ⟨⟨_, _, by rw [mul_comm]; exact hry, hry⟩, rfl⟩
    refine hwy_unit.mul_left_inj.mp ?_
    calc (Xk.presheaf.map ((Opens.map ιk.base).map (homOfLE inf_le_left)).op (rbar x) *
            (ιk.app (U x ⊓ U y)) (g x y)) *
          Xk.presheaf.map ((Opens.map ιk.base).map (homOfLE inf_le_right)).op (w y)
        = Xk.presheaf.map ((Opens.map ιk.base).map (homOfLE inf_le_left)).op (rbar x) *
            ((ιk.app (U x ⊓ U y)) (g x y) *
              Xk.presheaf.map ((Opens.map ιk.base).map (homOfLE inf_le_right)).op (w y)) := by
          rw [mul_assoc]
      _ = Xk.presheaf.map ((Opens.map ιk.base).map (homOfLE inf_le_left)).op (rbar x) *
            Xk.presheaf.map ((Opens.map ιk.base).map (homOfLE inf_le_left)).op (w x) := by
          rw [← hw_trans]
      _ = 1 := hrx
      _ = Xk.presheaf.map ((Opens.map ιk.base).map (homOfLE inf_le_right)).op (rbar y) *
            Xk.presheaf.map ((Opens.map ιk.base).map (homOfLE inf_le_right)).op (w y) :=
          hry.symm
  -- Glue `rbar x ^ n * ιk.app (u x)` to a global unit `c₀ ∈ Γ(Xk, ⊤)ˣ = kˣ` and rescale `u`.
  let cLoc : ∀ x : XV, Γ(Xk, ιk ⁻¹ᵁ U x) := fun x ↦ rbar x ^ n * (ιk.app (U x)) (u x)
  have hcLoc_compat : ∀ x y : XV,
      Xk.presheaf.map ((Opens.map ιk.base).map (homOfLE inf_le_left)).op (cLoc x) =
        Xk.presheaf.map ((Opens.map ιk.base).map (homOfLE inf_le_right)).op (cLoc y) := fun x y ↦ by
    have hnatL : Xk.presheaf.map ((Opens.map ιk.base).map (homOfLE inf_le_left)).op
          ((ιk.app (U x)) (u x)) =
        (ιk.app (U x ⊓ U y)) (XV.presheaf.map (homOfLE inf_le_left).op (u x)) :=
      (ConcreteCategory.congr_hom (ιk.naturality (homOfLE inf_le_left).op) (u x)).symm
    have hnatR : Xk.presheaf.map ((Opens.map ιk.base).map (homOfLE inf_le_right)).op
          ((ιk.app (U y)) (u y)) =
        (ιk.app (U x ⊓ U y)) (XV.presheaf.map (homOfLE inf_le_right).op (u y)) :=
      (ConcreteCategory.congr_hom (ιk.naturality (homOfLE inf_le_right).op) (u y)).symm
    dsimp only [cLoc]
    rw [map_mul, map_pow, map_mul, map_pow, hnatL, hnatR, hu_trans x y, map_mul, map_pow,
      ← mul_assoc, ← mul_pow, hrbar_trans x y]
  have hcover_V : (⊤ : XV.Opens) ≤ ⨆ x : XV, U x := fun x _ ↦ Opens.mem_iSup.mpr ⟨x, hxU x⟩
  have hcover_k : (⊤ : Xk.Opens) ≤ ⨆ x : XV, ιk ⁻¹ᵁ U x := fun z _ ↦
    Opens.mem_iSup.mpr ⟨ιk.base z, hxU (ιk.base z)⟩
  obtain ⟨c₀, hc₀', -⟩ := Xk.sheaf.existsUnique_gluing' (fun x : XV ↦ ιk ⁻¹ᵁ U x) ⊤
    (fun x ↦ (ιk ⁻¹ᵁ U x).leTop) hcover_k cLoc fun x y ↦ hcLoc_compat x y
  have hc₀ : ∀ x : XV, Xk.presheaf.map (ιk ⁻¹ᵁ U x).leTop.op c₀ = cLoc x := hc₀'
  obtain ⟨a₀, ha₀⟩ := hΓk_bij.2 c₀
  have ha₀_ne : a₀ ≠ 0 := by
    intro h0
    have hc₀0 : c₀ = 0 := by rw [← ha₀, h0, map_zero]
    obtain ⟨z⟩ := (inferInstance : Nonempty Xk)
    let x₀ := ιk.base z
    have : Nonempty (ιk ⁻¹ᵁ U x₀) := ⟨⟨z, hxU x₀⟩⟩
    have : IsDomain Γ(Xk, ιk ⁻¹ᵁ U x₀) := IsIntegral.component_integral (ιk ⁻¹ᵁ U x₀)
    have hc_zero : cLoc x₀ = 0 := by rw [← hc₀ x₀, hc₀0, map_zero]
    have hrbar_u : IsUnit (rbar x₀) :=
      ⟨⟨rbar x₀, w x₀, hrbar x₀, by rw [mul_comm]; exact hrbar x₀⟩, rfl⟩
    have hunit_c : IsUnit (cLoc x₀) :=
      (hrbar_u.pow n).mul ((hu_unit x₀).map (ιk.app (U x₀)).hom)
    exact hunit_c.ne_zero hc_zero
  obtain ⟨v₀, hv₀_eq⟩ := hq_surj a₀
  have hv₀_unit : IsUnit v₀ := by
    have h1 : IsUnit (eRes (IsLocalRing.residue V v₀)) := by
      rw [heRes, hv₀_eq]
      exact isUnit_iff_ne_zero.mpr ha₀_ne
    have h2 : IsUnit (IsLocalRing.residue V v₀) := by
      have := h1.map eRes.symm.toRingHom
      simpa using this
    exact isUnit_of_map_unit (IsLocalRing.residue V) v₀ h2
  let invV₀ : V := ↑(hv₀_unit.unit⁻¹)
  have hinvV₀_mul : invV₀ * v₀ = 1 := by
    dsimp only [invV₀]
    simp
  let u' : ∀ x : XV, Γ(XV, U x) := fun x ↦
    ((XV.baseRingToStructurePresheaf V).app (op (U x))) invV₀ * u x
  have hu'_trans : ∀ x y : XV,
      XV.presheaf.map (homOfLE inf_le_left).op (u' x) =
        g x y ^ n * XV.presheaf.map (homOfLE inf_le_right).op (u' y) := fun x y ↦ by
    dsimp only [u']
    rw [map_mul, map_mul, hu_trans x y]
    have hL : XV.presheaf.map (homOfLE inf_le_left).op
          (((XV.baseRingToStructurePresheaf V).app (op (U x))) invV₀) =
        ((XV.baseRingToStructurePresheaf V).app (op (U x ⊓ U y))) invV₀ := by
      simp only [Scheme.baseRingToStructurePresheaf_app, CommRingCat.hom_comp,
        RingHom.comp_apply, ← Functor.map_comp_apply]
      rfl
    have hR : XV.presheaf.map (homOfLE inf_le_right).op
          (((XV.baseRingToStructurePresheaf V).app (op (U y))) invV₀) =
        ((XV.baseRingToStructurePresheaf V).app (op (U x ⊓ U y))) invV₀ := by
      simp only [Scheme.baseRingToStructurePresheaf_app, CommRingCat.hom_comp,
        RingHom.comp_apply, ← Functor.map_comp_apply]
      rfl
    rw [hL, hR]
    ring
  have hu'_spec : ∀ x : XV, rbar x ^ n * (ιk.app (U x)) (u' x) = 1 := fun x ↦ by
    dsimp only [u']
    rw [map_mul]
    have hcomm_v : (ιk.app (U x)) (((XV.baseRingToStructurePresheaf V).app (op (U x))) invV₀) =
        Xk.presheaf.map (ιk ⁻¹ᵁ U x).leTop.op
          (Scheme.Modules.baseRingToGlobalSections k Xk (algebraMap V k invV₀)) := by
      let _ : Xk.Over (Spec (.of V)) :=
        ⟨(Xk ↘ Spec (.of k)) ≫ Spec.map (CommRingCat.ofHom (algebraMap V k))⟩
      have : ιk.IsOver (Spec (.of V)) := ⟨hpb.w⟩
      have h1 := Scheme.Modules.app_baseRingToStructurePresheaf V ιk (U x) invV₀
      have h2 := Xk.baseRingToStructurePresheaf_app_algebraMap (R := V) (S := k) rfl
        (ιk ⁻¹ᵁ U x) invV₀
      exact h1.trans (h2.symm.trans (by simp [Scheme.baseRingToStructurePresheaf_app]))
    rw [hcomm_v]
    calc rbar x ^ n * (Xk.presheaf.map (ιk ⁻¹ᵁ U x).leTop.op
            (Scheme.Modules.baseRingToGlobalSections k Xk (algebraMap V k invV₀)) *
              (ιk.app (U x)) (u x))
        = Xk.presheaf.map (ιk ⁻¹ᵁ U x).leTop.op
            (Scheme.Modules.baseRingToGlobalSections k Xk (algebraMap V k invV₀)) * cLoc x := by
            dsimp only [cLoc]; ring
      _ = Xk.presheaf.map (ιk ⁻¹ᵁ U x).leTop.op
            (Scheme.Modules.baseRingToGlobalSections k Xk (algebraMap V k invV₀)) *
            Xk.presheaf.map (ιk ⁻¹ᵁ U x).leTop.op c₀ := by rw [hc₀ x]
      _ = Xk.presheaf.map (ιk ⁻¹ᵁ U x).leTop.op
            (Scheme.Modules.baseRingToGlobalSections k Xk (algebraMap V k invV₀ * a₀)) := by
            rw [← ha₀, ← map_mul, ← map_mul]
      _ = 1 := by
            rw [← hv₀_eq, ← map_mul, hinvV₀_mul, map_one, map_one, map_one]
  -- Lift `rbar x` to `r₁ x ∈ Γ(XV, U x)` and run Newton iteration on every `U x`.
  have hr1_ex : ∀ x : XV, ∃ r1 : Γ(XV, U x), (ιk.app (U x)) r1 = rbar x := fun x ↦
    (hιk_quot (U x) (hU x)).1 (rbar x)
  choose r1 hr1 using hr1_ex
  have hn_unit_U : ∀ (W : XV.Opens), IsUnit (n : Γ(XV, W)) := fun W ↦ by
    have h1 := hn_unitV.map ((XV.baseRingToStructurePresheaf V).app (op W)).hom
    simpa only [map_natCast] using h1
  have hr_seq_ex : ∀ x : XV, ∃ r : ℕ → Γ(XV, U x), r 1 = r1 x ∧
      (∀ m, 1 ≤ m → r m ^ n * u' x - 1 ∈ Ideal.span ({XV.presheaf.map (U x).leTop.op πX ^ m})) ∧
      (∀ m, 1 ≤ m → r (m + 1) - r m ∈ Ideal.span ({XV.presheaf.map (U x).leTop.op πX ^ m})) :=
    fun x ↦ by
      have hker1 : r1 x ^ n * u' x - 1 ∈ Ideal.span ({XV.presheaf.map (U x).leTop.op πX}) := by
        rw [← (hιk_quot (U x) (hU x)).2, RingHom.mem_ker, map_sub, map_mul, map_pow, map_one,
          hr1 x, hu'_spec x, sub_self]
      exact exists_newton_nth_root_seq (XV.presheaf.map (U x).leTop.op πX) (u' x)
        (hn_unit_U (U x)) (r1 x) hker1
  choose r hr_one hr_root hr_step using hr_seq_ex
  -- Overlap compatibility of `r x m` for all `m ≥ 1` by uniqueness of Newton lifts.
  have hr_compat : ∀ (x y : XV) (m : ℕ), 1 ≤ m →
      XV.presheaf.map (homOfLE inf_le_left).op (r x m) * g x y -
        XV.presheaf.map (homOfLE inf_le_right).op (r y m) ∈
      Ideal.span ({XV.presheaf.map (U x ⊓ U y).leTop.op πX ^ m}) := by
    intro x y m hm
    let W := U x ⊓ U y
    have hW : IsAffineOpen W :=
      isAffineHom_diagonal_iff.mp hsepV ⊤ (isAffineOpen_top _) (U x) (by simp) (U y) (by simp)
        (hU x) (hU y)
    let πW := XV.presheaf.map W.leTop.op πX
    have hπL : XV.presheaf.map (homOfLE inf_le_left).op (XV.presheaf.map (U x).leTop.op πX) =
        πW := by
      rw [← Functor.map_comp_apply]; rfl
    have hπR : XV.presheaf.map (homOfLE inf_le_right).op (XV.presheaf.map (U y).leTop.op πX) =
        πW := by
      rw [← Functor.map_comp_apply]; rfl
    let aSeq : ℕ → Γ(XV, W) := fun j ↦ XV.presheaf.map (homOfLE inf_le_left).op (r x j) * g x y
    let bSeq : ℕ → Γ(XV, W) := fun j ↦ XV.presheaf.map (homOfLE inf_le_right).op (r y j)
    refine newton_nth_root_seq_unique πW (XV.presheaf.map (homOfLE inf_le_right).op (u' y))
      hn0 (hn_unit_U W) aSeq bSeq ?_ ?_ ?_ ?_ ?_ m hm
    · rw [← (hιk_quot W hW).2, RingHom.mem_ker, map_sub, map_mul]
      dsimp only [aSeq, bSeq]
      rw [hr_one x, hr_one y]
      have hL : (ιk.app W) (XV.presheaf.map (homOfLE inf_le_left).op (r1 x)) =
          Xk.presheaf.map ((Opens.map ιk.base).map (homOfLE inf_le_left)).op (rbar x) := by
        rw [← hr1 x]
        exact ConcreteCategory.congr_hom (ιk.naturality (homOfLE inf_le_left).op) (r1 x)
      have hR : (ιk.app W) (XV.presheaf.map (homOfLE inf_le_right).op (r1 y)) =
          Xk.presheaf.map ((Opens.map ιk.base).map (homOfLE inf_le_right)).op (rbar y) := by
        rw [← hr1 y]
        exact ConcreteCategory.congr_hom (ιk.naturality (homOfLE inf_le_right).op) (r1 y)
      rw [hL, hR, hrbar_trans x y, sub_self]
    · intro j hj
      dsimp only [aSeq]
      have h1 : (XV.presheaf.map (homOfLE inf_le_left).op (r x j) * g x y) ^ n *
            XV.presheaf.map (homOfLE inf_le_right).op (u' y) - 1 =
          XV.presheaf.map (homOfLE inf_le_left).op (r x j ^ n * u' x - 1) := by
        rw [mul_pow, mul_assoc, ← hu'_trans x y, ← map_pow, ← map_mul,
          ← map_one (XV.presheaf.map (homOfLE (inf_le_left : W ≤ U x)).op).hom, ← map_sub]
      rw [h1]
      obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp (hr_root x j hj)
      rw [Ideal.mem_span_singleton]
      refine ⟨XV.presheaf.map (homOfLE inf_le_left).op q, ?_⟩
      rw [hq, map_mul, map_pow]
      exact congrArg (· * _) (congrArg (· ^ j) hπL)
    · intro j hj
      dsimp only [bSeq]
      have h1 : XV.presheaf.map (homOfLE (inf_le_right : W ≤ U y)).op (r y j) ^ n *
            XV.presheaf.map (homOfLE (inf_le_right : W ≤ U y)).op (u' y) - 1 =
          XV.presheaf.map (homOfLE (inf_le_right : W ≤ U y)).op (r y j ^ n * u' y - 1) := by
        rw [← map_pow, ← map_mul,
          ← map_one (XV.presheaf.map (homOfLE (inf_le_right : W ≤ U y)).op).hom, ← map_sub]
      rw [h1]
      obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp (hr_root y j hj)
      rw [Ideal.mem_span_singleton]
      refine ⟨XV.presheaf.map (homOfLE inf_le_right).op q, ?_⟩
      rw [hq, map_mul, map_pow]
      exact congrArg (· * _) (congrArg (· ^ j) hπR)
    · intro j hj
      dsimp only [aSeq]
      rw [← sub_mul, ← map_sub]
      obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp (hr_step x j hj)
      rw [Ideal.mem_span_singleton]
      refine ⟨XV.presheaf.map (homOfLE inf_le_left).op q * g x y, ?_⟩
      rw [hq, map_mul, map_pow, hπL, mul_assoc]
    · intro j hj
      dsimp only [bSeq]
      rw [← map_sub]
      obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp (hr_step y j hj)
      rw [Ideal.mem_span_singleton]
      refine ⟨XV.presheaf.map (homOfLE inf_le_right).op q, ?_⟩
      rw [hq, map_mul, map_pow, hπR]
  -- Glue local sections `(r x m • e x) mod πX^m` to a compatible family in `H⁰(ℒ / π^m ℒ)`.
  let Qm : ℕ → XV.Modules := fun m ↦ ℒ.obj.scalarPowerQuotient πX m
  let πm : ∀ m : ℕ, ℒ.obj ⟶ Qm m := fun m ↦ cokernel.π (ℒ.obj.globalSectionsSmul (πX ^ m))
  have hπm_kill : ∀ (m : ℕ) (W : XV.Opens) (q : Γ(XV, W)) (s : Γ(ℒ.obj, W)),
      (πm m).app W ((XV.presheaf.map W.leTop.op πX ^ m * q) • s) = 0 := fun m W q s ↦ by
    have h1 : (XV.presheaf.map W.leTop.op πX ^ m * q) • s =
        (ℒ.obj.globalSectionsSmul (πX ^ m)).app W (q • s) := by
      rw [Scheme.Modules.globalSectionsSmul_app, map_pow]
      change (XV.presheaf.map W.leTop.op πX ^ m * q) • s =
        (XV.presheaf.map W.leTop.op πX ^ m) • (q • s)
      rw [mul_smul]
    rw [h1, ← ConcreteCategory.comp_apply, ← Scheme.Modules.Hom.comp_app,
      cokernel.condition, Scheme.Modules.Hom.zero_app]
    rfl
  have hs_glued : ∀ m : ℕ, 1 ≤ m → ∃ s : Γ(Qm m, ⊤), ∀ x : XV,
      (Qm m).presheaf.map (U x).leTop.op s = (πm m).app (U x) (r x m • e x) := fun m hm ↦ by
    obtain ⟨s, hs, -⟩ := TopCat.Sheaf.existsUnique_gluing' ⟨(Qm m).presheaf, (Qm m).isSheaf⟩
      U ⊤ (fun x ↦ (U x).leTop) hcover_V (fun x ↦ (πm m).app (U x) (r x m • e x)) fun x y ↦ by
        have hnatL : (Qm m).presheaf.map (homOfLE (inf_le_left : U x ⊓ U y ≤ U x)).op
              ((πm m).app (U x) (r x m • e x)) =
            (πm m).app (U x ⊓ U y) (ℒ.obj.presheaf.map (homOfLE inf_le_left).op (r x m • e x)) :=
          ((πm m).mapPresheaf.naturality_apply
            (homOfLE (inf_le_left : U x ⊓ U y ≤ U x)).op (r x m • e x)).symm
        have hnatR : (Qm m).presheaf.map (homOfLE (inf_le_right : U x ⊓ U y ≤ U y)).op
              ((πm m).app (U y) (r y m • e y)) =
            (πm m).app (U x ⊓ U y) (ℒ.obj.presheaf.map (homOfLE inf_le_right).op (r y m • e y)) :=
          ((πm m).mapPresheaf.naturality_apply
            (homOfLE (inf_le_right : U x ⊓ U y ≤ U y)).op (r y m • e y)).symm
        change (Qm m).presheaf.map (homOfLE inf_le_left).op _ =
          (Qm m).presheaf.map (homOfLE inf_le_right).op _
        rw [hnatL, hnatR]
        simp only [Scheme.Modules.map_smul, hg x y, smul_smul]
        rw [← sub_eq_zero, ← map_sub, ← sub_smul]
        obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp (hr_compat x y m hm)
        rw [hq]
        exact hπm_kill m (U x ⊓ U y) q _
    exact ⟨s, hs⟩
  let sFam : ∀ m : ℕ, Γ(Qm m, ⊤) := fun m ↦
    if hm : 1 ≤ m then (hs_glued m hm).choose else 0
  have hsFam_res : ∀ (m : ℕ) (_hm : 1 ≤ m) (x : XV),
      (Qm m).presheaf.map (U x).leTop.op (sFam m) = (πm m).app (U x) (r x m • e x) := by
    intro m hm x
    simp only [sFam, hm, ↓reduceDIte]
    exact (hs_glued m hm).choose_spec x
  let xFam : ∀ m : ℕ, Scheme.Modules.Cohomology (Qm m) 0 := fun m ↦
    (Scheme.Modules.cohomologyZeroLinearEquiv (Qm m)).symm (sFam m)
  refine ⟨xFam, ?_, ?_⟩
  · intro m
    apply (Scheme.Modules.cohomologyZeroLinearEquiv (Qm m)).injective
    rw [Scheme.Modules.cohomologyZeroLinearEquiv_apply, Scheme.Modules.cohomologyMapLinear_apply,
      Scheme.Modules.cohomologyZeroEquiv_naturality]
    dsimp only [xFam, Qm]
    rw [LinearEquiv.apply_symm_apply, ← Scheme.Modules.cohomologyZeroLinearEquiv_apply,
      LinearEquiv.apply_symm_apply]
    cases m with
    | zero =>
      have hid0 : 𝟙 (Qm 0) = 0 := by
        apply (cancel_epi (πm 0)).mp
        have hzero : ℒ.obj.globalSectionsSmul (πX ^ 0) = 𝟙 ℒ.obj := by
          rw [pow_zero, Scheme.Modules.globalSectionsSmul_one]
        have hπ0 : πm 0 = 0 := by
          have h1 : ℒ.obj.globalSectionsSmul (πX ^ 0) ≫ πm 0 = 0 :=
            cokernel.condition (ℒ.obj.globalSectionsSmul (πX ^ 0))
          have h2 : 𝟙 ℒ.obj ≫ πm 0 = 0 := by
            calc 𝟙 ℒ.obj ≫ πm 0 = ℒ.obj.globalSectionsSmul (πX ^ 0) ≫ πm 0 := by rw [hzero]
              _ = 0 := h1
          rwa [Category.id_comp] at h2
        rw [Category.comp_id, comp_zero, hπ0]
      have hsub : ∀ a b : Γ(Qm 0, ⊤), a = b := fun a b ↦ by
        have ha : a = 0 := by
          calc a = Scheme.Modules.Hom.app (𝟙 (Qm 0)) ⊤ a := rfl
            _ = Scheme.Modules.Hom.app (0 : Qm 0 ⟶ Qm 0) ⊤ a := by rw [hid0]
            _ = 0 := rfl
        have hb : b = 0 := by
          calc b = Scheme.Modules.Hom.app (𝟙 (Qm 0)) ⊤ b := rfl
            _ = Scheme.Modules.Hom.app (0 : Qm 0 ⟶ Qm 0) ⊤ b := by rw [hid0]
            _ = 0 := rfl
        exact ha.trans hb.symm
      exact hsub _ _
    | succ j =>
      have hj1 : 1 ≤ j + 1 := Nat.succ_le_succ (Nat.zero_le j)
      have hj2 : 1 ≤ j + 2 := Nat.le_add_left 1 (j + 1)
      refine TopCat.Sheaf.eq_of_locally_eq' ⟨(Qm (j + 1)).presheaf, (Qm (j + 1)).isSheaf⟩
        U ⊤ (fun x ↦ (U x).leTop) hcover_V _ _ fun x ↦ ?_
      have hnat : (Qm (j + 1)).presheaf.map (U x).leTop.op
            ((ℒ.obj.scalarPowerQuotientTransition πX (Nat.le_succ (j + 1))).app ⊤ (sFam (j + 2))) =
          (ℒ.obj.scalarPowerQuotientTransition πX (Nat.le_succ (j + 1))).app (U x)
            ((Qm (j + 2)).presheaf.map (U x).leTop.op (sFam (j + 2))) :=
        ((ℒ.obj.scalarPowerQuotientTransition πX
          (Nat.le_succ (j + 1))).mapPresheaf.naturality_apply (U x).leTop.op (sFam (j + 2))).symm
      rw [hnat, hsFam_res (j + 2) hj2 x, hsFam_res (j + 1) hj1 x, ← ConcreteCategory.comp_apply,
        ← Scheme.Modules.Hom.comp_app, Scheme.Modules.π_comp_scalarQuotientTransition]
      rw [← sub_eq_zero, ← map_sub, ← sub_smul]
      obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp (hr_step x (j + 1) hj1)
      rw [hq]
      exact hπm_kill (j + 1) (U x) q (e x)
  · intro h0
    have hs1_0 : sFam 1 = 0 := by
      have := congrArg (Scheme.Modules.cohomologyZeroLinearEquiv (Qm 1)) h0
      simpa only [xFam, LinearEquiv.apply_symm_apply, map_zero] using this
    obtain ⟨z⟩ := (inferInstance : Nonempty Xk)
    let x₀ := ιk.base z
    have hU₀_eq : (πm 1).app (U x₀) (r x₀ 1 • e x₀) = 0 := by
      rw [← hsFam_res 1 le_rfl x₀, hs1_0, map_zero]
    have hmem : r x₀ 1 • e x₀ ∈ LinearMap.range
        ((Scheme.Modules.sectionsFunctor (U x₀)).map
          (ℒ.obj.globalSectionsSmul (πX ^ 1))).hom := by
      have hq := congrArg (Scheme.Modules.sectionsCokernelEquiv
        (ℒ.obj.globalSectionsSmul (πX ^ 1)) (hU x₀)) hU₀_eq
      rw [map_zero] at hq
      have hq' := (Scheme.Modules.sectionsCokernelEquiv_π_app
        (ℒ.obj.globalSectionsSmul (πX ^ 1)) (hU x₀) (r x₀ 1 • e x₀)).symm.trans hq
      exact (Submodule.Quotient.mk_eq_zero _).mp hq'
    obtain ⟨s', hs'⟩ := hmem
    dsimp only [Scheme.Modules.sectionsFunctor_obj] at s'
    obtain ⟨q, hq_eq⟩ := (he_basis x₀ (U x₀) (𝟙 (U x₀))).2 s'
    dsimp only at hq_eq
    rw [op_id, CategoryTheory.Functor.map_id, ConcreteCategory.id_apply] at hq_eq
    have hsmul_eq : (XV.presheaf.map (U x₀).leTop.op πX * q) • e x₀ = r x₀ 1 • e x₀ := by
      have hs'' : (ℒ.obj.globalSectionsSmul (πX ^ 1)).app (U x₀) (q • e x₀) = r x₀ 1 • e x₀ := by
        rw [hq_eq]
        exact hs'
      rw [Scheme.Modules.globalSectionsSmul_app, pow_one] at hs''
      change (XV.presheaf.map (U x₀).leTop.op πX) • (q • e x₀) = r x₀ 1 • e x₀ at hs''
      rwa [← mul_smul] at hs''
    have hr1_eq : XV.presheaf.map (U x₀).leTop.op πX * q = r x₀ 1 := by
      have hbij := he_basis x₀ (U x₀) (𝟙 (U x₀))
      apply hbij.1
      dsimp only
      simpa only [op_id, CategoryTheory.Functor.map_id, ConcreteCategory.id_apply] using hsmul_eq
    have hrbar0 : rbar x₀ = 0 := by
      rw [← hr1 x₀, ← hr_one x₀, ← hr1_eq]
      exact (hιk_quot (U x₀) (hU x₀)).2.ge (Ideal.mem_span_singleton.mpr ⟨q, rfl⟩)
    have : Nonempty (ιk ⁻¹ᵁ U x₀) := ⟨⟨z, hxU x₀⟩⟩
    have : IsDomain Γ(Xk, ιk ⁻¹ᵁ U x₀) := IsIntegral.component_integral (ιk ⁻¹ᵁ U x₀)
    have h10 : (1 : Γ(Xk, ιk ⁻¹ᵁ U x₀)) ≠ 0 := one_ne_zero
    exact h10 (by rw [← hrbar x₀, hrbar0, zero_mul])

/-- **Prime-to-`ℓ` torsion injectivity of DVR Picard specialization**: for any DVR `V` flat over
`ℤ_{(ℓ)}` with fraction field `K` and residue field `k` of characteristic `ℓ`, and any natural
number `n` with `¬ ℓ ∣ n`, the specialization homomorphism
`picardSpecializationHom : Pic(X₁(L)_K) →* Pic(X₁(L)_k)` has trivial kernel on `n`-torsion. -/
theorem picardSpecializationHom_torsion_injective
    (L ℓ : ℕ) [NeZero L] [Fact ℓ.Prime] (h4 : 4 ≤ L) (hℓL : ¬ ℓ ∣ L)
    [IsDomain (Y1CoordRing ℚ L)]
    (V K k : Type) [CommRing V] [IsDomain V] [IsDiscreteValuationRing V]
    [Algebra (ZLocAt ℓ) V] [Module.Flat (ZLocAt ℓ) V]
    [Field K] [Algebra (ZLocAt ℓ) K] [Algebra V K] [IsScalarTower (ZLocAt ℓ) V K]
    [IsFractionRing V K]
    [Field k] [CharP k ℓ] [Algebra (ZLocAt ℓ) k] [Algebra V k] [IsScalarTower (ZLocAt ℓ) V k]
    (hAlgk : algebraMap (ZLocAt ℓ) k = zLocAtToCharP k ℓ)
    (eRes : IsLocalRing.ResidueField V ≃+* k)
    (heRes : ∀ v : V, eRes (IsLocalRing.residue V v) = algebraMap V k v)
    [IsIntegral (X1Fiber L ℓ h4 hℓL K)]
    {n : ℕ} (hℓn : ¬ ℓ ∣ n)
    (a : LineBundleClass (X1Fiber L ℓ h4 hℓL K))
    (han : a ^ n = 1)
    (hsp : picardSpecializationHom L ℓ h4 hℓL V K k hAlgk eRes heRes a = 1) :
    a = 1 := by
  let XV := X1Fiber L ℓ h4 hℓL V
  let XK := X1Fiber L ℓ h4 hℓL K
  let Xk := X1Fiber L ℓ h4 hℓL k
  let ιK : XK ⟶ XV := x1FiberBaseChange L ℓ h4 hℓL V K
  let ιk : Xk ⟶ XV := x1FiberBaseChange L ℓ h4 hℓL V k
  have : IsIntegral XV := isIntegral_x1Fiber_of_flat_local L ℓ h4 hℓL V
  have : IsIntegral Xk := isIntegral_x1Fiber_of_charP k h4 hℓL hAlgk
  have : IsAffineHom ιK :=
    MorphismProperty.of_isPullback (isPullback_x1FiberBaseChange L ℓ h4 hℓL V K).flip inferInstance
  -- Step 1: Descend `a` to an `n`-torsion invertible sheaf `ℒ` on `XV` with `ιk^* ℒ ≅ 𝒪_{Xk}`.
  let b := (picardGenericFiberMulEquiv L ℓ h4 hℓL V K k hAlgk eRes heRes).symm a
  have hb_pullK : LineBundleClass.pullback ιK b = a := by
    rw [← picardGenericFiberMulEquiv_apply L ℓ h4 hℓL V K k hAlgk eRes heRes]
    exact MulEquiv.apply_symm_apply _ a
  have hbn : b ^ n = 1 := by
    dsimp only [b]
    rw [← map_pow, han, map_one]
  have hb_pullk : LineBundleClass.pullback ιk b = 1 := by
    rw [← picardSpecializationHom_pullback L ℓ h4 hℓL V K k hAlgk eRes heRes b, hb_pullK]
    exact hsp
  obtain ⟨ℒ, hℒb⟩ := LineBundleClass.mk_surjective b
  rw [← hℒb] at hb_pullK hbn hb_pullk
  have hφ_ne : Nonempty (TauCeti.tensorPow ℒ.obj n ≅ 𝟙_ XV.Modules) := by
    rw [← LineBundleClass.mk_tensorPow, ← LineBundleClass.mk_trivial,
      LineBundleClass.mk_eq_mk_iff] at hbn
    obtain ⟨e⟩ := hbn
    exact ⟨(invertibleSheafTensorPowObjIso ℒ n).symm ≪≫ e ≪≫ InvertibleSheaf.trivialObjIsoUnit XV⟩
  have hψ₀_ne : Nonempty ((Scheme.Modules.pullback ιk).obj ℒ.obj ≅ 𝟙_ Xk.Modules) := by
    rw [LineBundleClass.pullback_mk, ← LineBundleClass.mk_trivial,
      LineBundleClass.mk_eq_mk_iff] at hb_pullk
    obtain ⟨e⟩ := hb_pullk
    exact ⟨e ≪≫ InvertibleSheaf.trivialObjIsoUnit Xk⟩
  obtain ⟨φ⟩ := hφ_ne
  obtain ⟨ψ₀⟩ := hψ₀_ne
  -- Step 2: Uniformizer `π`, unit `n ∈ Vˣ`, and `Γ(Xk, ⊤) ≃ k`.
  obtain ⟨π, hπ_irr⟩ := IsDiscreteValuationRing.exists_irreducible V
  have hπ_max : maximalIdeal V = Ideal.span {π} :=
    (IsDiscreteValuationRing.irreducible_iff_uniformizer π).mp hπ_irr
  have hq_surj : Function.Surjective (algebraMap V k) := fun y ↦ by
    obtain ⟨v, hv⟩ := IsLocalRing.residue_surjective (eRes.symm y)
    exact ⟨v, by rw [← heRes, hv, RingEquiv.apply_symm_apply]⟩
  have hq_ker : RingHom.ker (algebraMap V k) = Ideal.span {π} := by
    ext v
    rw [RingHom.mem_ker, ← heRes, map_eq_zero_iff eRes eRes.injective,
      IsLocalRing.residue_eq_zero_iff, hπ_max]
  have hn0 : 1 ≤ n := Nat.pos_of_ne_zero fun h0 ↦ hℓn (h0 ▸ dvd_zero ℓ)
  have hn_unitV : IsUnit (n : V) := by
    have hnk : (n : k) ≠ 0 := fun h0 ↦ hℓn ((CharP.cast_eq_zero_iff k ℓ n).mp h0)
    have h1 : IsUnit (eRes (IsLocalRing.residue V (n : V))) := by
      rw [heRes, map_natCast]
      exact isUnit_iff_ne_zero.mpr hnk
    have hres_unit : IsUnit (IsLocalRing.residue V (n : V)) := by
      have := h1.map eRes.symm.toRingHom
      simpa using this
    exact isUnit_of_map_unit (IsLocalRing.residue V) (n : V) hres_unit
  let πX : Γ(XV, ⊤) := Scheme.Modules.baseRingToGlobalSections V XV π
  have hΓV_bij : Function.Bijective (Scheme.Modules.baseRingToGlobalSections V XV) :=
    baseRingToGlobalSections_bijective_of_flat_baseChange (isPullback_x1Fiber L ℓ h4 hℓL V)
      (baseRingToGlobalSections_bijective_x1Model L ℓ h4 hℓL)
  have hπX_ne : πX ≠ 0 := fun h0 ↦ hπ_irr.ne_zero (hΓV_bij.1 (h0.trans (map_zero _).symm))
  have : Mono (ℒ.obj.globalSectionsSmul πX) := mono_globalSectionsSmul_of_isIntegral ℒ hπX_ne
  have hΓk_bij : Function.Bijective (Scheme.Modules.baseRingToGlobalSections k Xk) := by
    let _ : Algebra (ZLocAt ℓ) (ZMod ℓ) := (zLocAtToZMod ℓ).toAlgebra
    let _ : Algebra (ZMod ℓ) k := (ZMod.castHom (dvd_refl ℓ) k).toAlgebra
    have : IsScalarTower (ZLocAt ℓ) (ZMod ℓ) k := IsScalarTower.of_algebraMap_eq fun r ↦ by
      have h : (ZMod.castHom (dvd_refl ℓ) k).comp (zLocAtToZMod ℓ) = zLocAtToCharP k ℓ :=
        IsLocalization.ringHom_ext (intPrimeIdeal ℓ).primeCompl
          (RingHom.ext fun m ↦ by simp only [eq_intCast])
      rw [hAlgk, ← h]
      rfl
    exact baseRingToGlobalSections_bijective_of_flat_baseChange
      (isPullback_x1FiberBaseChange L ℓ h4 hℓL (ZMod ℓ) k)
      (baseRingToGlobalSections_bijective_x1Fiber_zmod L ℓ h4 hℓL rfl)
  -- Step 3: Compatible family in `H⁰(ℒ / π^m ℒ)` with nonzero mod-`π` reduction, lifted to `H⁰(ℒ)`.
  obtain ⟨xFam, hxFam_compat, hxFam1_ne⟩ := exists_compatible_scalarPowerQuotient_sections
    ιk (isPullback_x1FiberBaseChange L ℓ h4 hℓL V k) hq_surj hq_ker hΓk_bij eRes heRes
    ℒ hn0 hn_unitV φ ψ₀
  have : ℒ.obj.IsFiniteType := by
    let F : _root_.SheafOfModules XV.ringCatSheaf := ℒ.obj
    have : TauCeti.SheafOfModules.IsInvertible (R := XV.ringCatSheaf) F := ℒ.property
    exact inferInstanceAs F.IsFiniteType
  have : Module.Finite V (Scheme.Modules.Cohomology ℒ.obj 1) :=
    Scheme.Modules.finite_cohomology_of_isFinite_to_projectiveLine V
      (x1FiberToProjLine L ℓ h4 hℓL V) ℒ.obj 1
  obtain ⟨kTors, hkTors⟩ :=
    exists_pow_smul_eq_zero_of_moduleFinite (V := V) (M := Scheme.Modules.Cohomology ℒ.obj 1) π
  have hk_cohom : ∀ (m : ℕ) (y : Scheme.Modules.Cohomology ℒ.obj 1),
      πX ^ m • y = 0 → πX ^ kTors • y = 0 := fun m y hy ↦ by
    have hpow : ∀ j : ℕ, π ^ j • y = πX ^ j • y := fun j ↦ by
      rw [Scheme.Modules.base_smul_cohomology, map_pow]
    rw [← hpow kTors]
    exact hkTors m y (by rw [hpow m]; exact hy)
  obtain ⟨y₀, hy₀⟩ :=
    ℒ.obj.exists_cohomologyMapLinear_eq_of_scalarPowerQuotientTransition_of_pow_smul_eq_zero
      πX 0 xFam hxFam_compat hk_cohom 1
  have hy₀_ne : y₀ ≠ 0 := fun h0 ↦ hxFam1_ne (by rw [← hy₀, h0, map_zero])
  -- Step 4: Pull back `y₀` to a nonzero global section on `XK`, and conclude `a = 1`.
  let s₀ : Γ(ℒ.obj, ⊤) := Scheme.Modules.cohomologyZeroLinearEquiv ℒ.obj y₀
  have hs₀_ne : s₀ ≠ 0 := fun h0 ↦
    hy₀_ne ((Scheme.Modules.cohomologyZeroLinearEquiv ℒ.obj).injective
      (h0.trans (map_zero _).symm))
  have hx_nonvanish : ∃ (x : XV) (V₀ U : XV.Opens) (_ : IsAffineOpen U) (_ : x ∈ U)
      (_ : U ≤ V₀)
      (_ : Nonempty (SheafOfModules.free (R := XV.ringCatSheaf.over V₀) PUnit ≅ ℒ.obj.over V₀)),
      ℒ.obj.presheaf.map U.leTop.op s₀ ≠ 0 := by
    have htriv : ∀ x : XV, ∃ (V₀ U : XV.Opens) (_ : IsAffineOpen U) (_ : x ∈ U) (_hUV : U ≤ V₀),
        Nonempty (SheafOfModules.free (R := XV.ringCatSheaf.over V₀) PUnit ≅ ℒ.obj.over V₀) :=
      fun x ↦ by
        obtain ⟨V₀, t, hxV₀⟩ := Scheme.Modules.exists_mem_trivialization ℒ.obj x
        obtain ⟨_, ⟨U, hU, rfl⟩, hxU, hUV⟩ :=
          XV.isBasis_affineOpens.exists_subset_of_mem_open hxV₀ V₀.2
        exact ⟨V₀, U, hU, hxU, hUV, ⟨t⟩⟩
    choose V₀ U hU hxU hUV ht using htriv
    by_contra hall
    push Not at hall
    have hcover : (⊤ : XV.Opens) ≤ ⨆ x : XV, U x := fun x _ ↦ Opens.mem_iSup.mpr ⟨x, hxU x⟩
    exact hs₀_ne (TopCat.Sheaf.eq_of_locally_eq' ⟨ℒ.obj.presheaf, ℒ.obj.isSheaf⟩
      U ⊤ (fun x ↦ (U x).leTop) hcover s₀ 0 fun x ↦ by
        rw [map_zero]
        exact hall x (V₀ x) (U x) (hU x) (hxU x) (hUV x) (ht x))
  obtain ⟨x₁, V₁, U₁, hU₁, hx₁U, hUV₁, ⟨t₁⟩, hx₁_ne⟩ := hx_nonvanish
  let e₁ : Γ(ℒ.obj, U₁) :=
    ℒ.obj.presheaf.map (homOfLE hUV₁).op (Scheme.Modules.trivializationGenerator ℒ.obj t₁)
  obtain ⟨f₁, hf₁, -⟩ := Scheme.Modules.existsUnique_eq_smul_map_trivializationGenerator ℒ.obj t₁
    (homOfLE hUV₁) (ℒ.obj.presheaf.map U₁.leTop.op s₀)
  have hf₁_ne : f₁ ≠ 0 := fun h0 ↦ hx₁_ne (by rw [hf₁, h0, zero_smul])
  have hιK_inj : Function.Injective (ιK.app U₁).hom := by
    have : Nonempty U₁ := ⟨⟨x₁, hx₁U⟩⟩
    have : IsDomain Γ(XV, U₁) := IsIntegral.component_integral U₁
    let fV : V →+* Γ(XV, U₁) := ((XV.baseRingToStructurePresheaf V).app (op U₁)).hom
    let gK : K →+* Γ(XK, ιK ⁻¹ᵁ U₁) := ((XK.baseRingToStructurePresheaf K).app (op (ιK ⁻¹ᵁ U₁))).hom
    have hV_inj : Function.Injective fV := by
      have hfV : (fV : V → Γ(XV, U₁)) =
          (XV.presheaf.map U₁.leTop.op).hom ∘ Scheme.Modules.baseRingToGlobalSections V XV := by
        funext v
        change ((XV.baseRingToStructurePresheaf V).app (op U₁)).hom v = _
        rw [Scheme.baseRingToStructurePresheaf_app]
        rfl
      rw [hfV]
      exact (map_injective_of_isIntegral XV U₁.leTop).comp hΓV_bij.1
    exact injective_of_isPushout_isFractionRing fV hV_inj gK (ιK.app U₁).hom
      (Scheme.isPushout_baseRingToStructurePresheaf_of_isAffineOpen
        (isPullback_x1FiberBaseChange L ℓ h4 hℓL V K) hU₁)
  let sK : Γ((Scheme.Modules.pullback ιK).obj ℒ.obj, ⊤) := ιK.pullbackSections ℒ.obj ⊤ s₀
  have hsK_ne : sK ≠ 0 := by
    intro h0
    let sK' : Γ((Scheme.Modules.pullback ιK).obj ℒ.obj, (Opens.map ιK.base).obj ⊤) := sK
    have h0' : sK' = 0 := h0
    have hres0 : ((Scheme.Modules.pullback ιK).obj ℒ.obj).presheaf.map
        ((Opens.map ιK.base).map U₁.leTop).op sK' = 0 := by
      rw [h0', map_zero]
    change ((Scheme.Modules.pullback ιK).obj ℒ.obj).presheaf.map
        ((Opens.map ιK.base).map U₁.leTop).op (ιK.pullbackSections ℒ.obj ⊤ s₀) = 0 at hres0
    rw [ιK.pullbackSections_restrict, hf₁, map_smulₛₗ] at hres0
    have hVK : IsAffineOpen (ιK ⁻¹ᵁ U₁) := hU₁.preimage ιK
    let _ : Algebra Γ(XV, U₁) Γ(XK, ιK ⁻¹ᵁ U₁) := (ιK.app U₁).hom.toAlgebra
    let eCoord : Γ(ℒ.obj, U₁) ≃ₗ[Γ(XV, U₁)] Γ(XV, U₁) :=
      Scheme.Modules.trivializationCoordinate ℒ.obj t₁ (homOfLE hUV₁)
    have heCoord_e : eCoord e₁ = 1 :=
      Scheme.Modules.trivializationCoordinate_map_trivializationGenerator ℒ.obj t₁ (homOfLE hUV₁)
    let evalMap : Γ(XK, ιK ⁻¹ᵁ U₁) ⊗[Γ(XV, U₁)] Γ(ℒ.obj, U₁) →ₗ[Γ(XV, U₁)] Γ(XK, ιK ⁻¹ᵁ U₁) :=
      (TensorProduct.rid Γ(XV, U₁) Γ(XK, ιK ⁻¹ᵁ U₁)).toLinearMap ∘ₗ
        LinearMap.lTensor Γ(XK, ιK ⁻¹ᵁ U₁) eCoord.toLinearMap
    have hval := congrArg (ιK.pullbackSectionsEquiv ℒ.obj hU₁ hVK).symm hres0
    rw [map_zero] at hval
    have hsmul_pull : ((ιK.pullbackSectionsEquiv ℒ.obj hU₁ hVK).symm
          ((ιK.app U₁) f₁ • ιK.pullbackSections ℒ.obj U₁ e₁) :
          Γ(XK, ιK ⁻¹ᵁ U₁) ⊗[Γ(XV, U₁)] Γ(ℒ.obj, U₁)) =
        (ιK.app U₁) f₁ ⊗ₜ[Γ(XV, U₁)] e₁ := by
      rw [LinearEquiv.map_smul, ιK.pullbackSectionsEquiv_symm_pullbackSections ℒ.obj hU₁ hVK e₁]
      change ((ιK.app U₁) f₁ : Γ(XK, ιK ⁻¹ᵁ U₁)) •
          ((1 : Γ(XK, ιK ⁻¹ᵁ U₁)) ⊗ₜ[Γ(XV, U₁)] e₁) = _
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    have hval' : ((ιK.app U₁) f₁ ⊗ₜ[Γ(XV, U₁)] e₁ :
        Γ(XK, ιK ⁻¹ᵁ U₁) ⊗[Γ(XV, U₁)] Γ(ℒ.obj, U₁)) = 0 :=
      hsmul_pull.symm.trans hval
    have hval'' := congrArg evalMap hval'
    rw [map_zero] at hval''
    have heval : evalMap ((ιK.app U₁) f₁ ⊗ₜ[Γ(XV, U₁)] e₁) = (ιK.app U₁) f₁ := by
      dsimp only [evalMap]
      rw [LinearMap.comp_apply, LinearMap.lTensor_tmul]
      change TensorProduct.rid Γ(XV, U₁) Γ(XK, ιK ⁻¹ᵁ U₁)
          ((ιK.app U₁) f₁ ⊗ₜ[Γ(XV, U₁)] eCoord e₁) = (ιK.app U₁) f₁
      rw [heCoord_e, TensorProduct.rid_tmul, one_smul]
    rw [heval] at hval''
    exact hf₁_ne (hιK_inj (hval''.trans (map_zero _).symm))
  have hH0K : Nontrivial (Scheme.Modules.Cohomology ((Scheme.Modules.pullback ιK).obj ℒ.obj) 0) :=
    ⟨⟨(Scheme.Modules.cohomologyZeroLinearEquiv _).symm sK, 0, fun h ↦ hsK_ne (by
      have := congrArg (Scheme.Modules.cohomologyZeroLinearEquiv _) h
      simpa only [LinearEquiv.apply_symm_apply, map_zero] using this)⟩⟩
  have hdegK : LineBundleClass.eulerDegree K
      (LineBundleClass.mk ((InvertibleSheaf.pullback ιK).obj ℒ)) = 0 := by
    have := isDiscreteValuationRing_stalk_x1Fiber L ℓ h4 hℓL K
    have : Fact (∀ y : XK, Order.coheight y ≤ 1) := ⟨coheight_le_one_x1Fiber L ℓ h4 hℓL K⟩
    have : FiniteDimensional K (Scheme.Modules.Cohomology (InvertibleSheaf.trivial XK).obj 1) :=
      finiteDimensional_cohomology_one_trivial_x1Fiber L ℓ h4 hℓL K
    have h1 := LineBundleClass.eulerDegree_zpow (k := K) a (n : ℤ)
    rw [zpow_natCast, han, LineBundleClass.eulerDegree_one] at h1
    rw [← LineBundleClass.pullback_mk, hb_pullK]
    exact (mul_eq_zero.mp h1.symm).resolve_left (Int.natCast_ne_zero.mpr (by omega))
  rw [← hb_pullK, LineBundleClass.pullback_mk]
  exact eq_one_of_eulerDegree_eq_zero_of_nontrivial_cohomology_zero L ℓ h4 hℓL K
    ((InvertibleSheaf.pullback ιK).obj ℒ) hdegK hH0K

end TorsionInjectivity

end PaperLib.GaloisRepresentation.ModularNewform.PicardSpecialization
