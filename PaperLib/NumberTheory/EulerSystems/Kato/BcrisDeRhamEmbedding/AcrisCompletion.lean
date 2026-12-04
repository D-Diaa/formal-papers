/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.EulerSystems.Kato.BcrisDeRhamEmbedding.AcrisStructure
import all PaperLib.NumberTheory.EulerSystems.Kato.FontaineCrystalline

import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.RingTheory.AdicCompletion.LocalRing
import Mathlib.RingTheory.DividedPowers.RatAlgebra
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import TauCeti.RingTheory.AdicCompletion.AlgHom

/-!
# Crystalline-to-de Rham Embedding on $A_{\mathrm{cris}}$ and $B_{\mathrm{cris}}^+$

Constructs the $G_{\mathbb{Q}_p}$-equivariant injective $\mathbb{Z}_p$-algebra embeddings
$A_{\mathrm{cris}} \hookrightarrow B_{\mathrm{dR}}^+$ and
$B_{\mathrm{cris}}^+ \hookrightarrow B_{\mathrm{dR}}^+$.
-/

public section

noncomputable section

open DividedPowers Ideal Submodule TauCeti TauCeti.Huber TauCeti.Perfectoid PadicHodge
open scoped Nat nonZeroDivisors Pointwise Topology

namespace PaperLib.NumberTheory.EulerSystems.Kato.BcrisDeRhamEmbedding

section GenericAdic

private lemma ringHom_map_add_natCast_pow_mul {A B : Type*} [CommRing A] [CommRing B]
    (f : A →+* B) (a b : A) (n k : ℕ) :
    f (a + (n : A) ^ k * b) = f a + (n : B) ^ k * f b := by
  rw [map_add, map_mul, map_pow, map_natCast]

private lemma ringHom_map_add_natCast_mul {A B : Type*} [CommRing A] [CommRing B]
    (f : A →+* B) (a b : A) (n : ℕ) :
    f (a + (n : A) * b) = f a + (n : B) * f b := by
  rw [map_add, map_mul, map_natCast]

private lemma ringHom_map_natCast_pow_mul {A B : Type*} [CommRing A] [CommRing B]
    (f : A →+* B) (b : A) (n k : ℕ) :
    f ((n : A) ^ k * b) = (n : B) ^ k * f b := by
  rw [map_mul, map_pow, map_natCast]

private lemma ringHom_map_natCast_mul {A B : Type*} [CommRing A] [CommRing B]
    (f : A →+* B) (n : ℕ) (a : A) :
    f ((n : A) * a) = (n : B) * f a := by
  rw [map_mul, map_natCast]

private lemma ringHom_map_natCast_mul_eq_one {A B : Type*} [CommRing A] [CommRing B]
    (f : A →+* B) (n : ℕ) (a : A) (h : (n : A) * a = 1) :
    (n : B) * f a = 1 := by
  have h1 := congrArg f h
  rwa [map_mul, map_natCast, map_one] at h1

private lemma quotient_mk_natCast_mul_eq_one {A : Type*} [CommRing A] (I : Ideal A)
    (n : ℕ) (x : A) (h : (n : A) * x = 1) :
    (n : A ⧸ I) * Ideal.Quotient.mk I x = 1 := by
  have h1 := congrArg (Ideal.Quotient.mk I) h
  rwa [map_mul, map_natCast, map_one] at h1

private lemma quotient_mk_natCast_mul_map_mul {A B : Type*} [CommRing A] [CommRing B]
    (f : A →+* B) (I : Ideal B) (n : ℕ) (u a : A) (hu : (n : B) * f u = 1) :
    (n : B ⧸ I) * Ideal.Quotient.mk I (f (u * a)) = Ideal.Quotient.mk I (f a) := by
  rw [map_mul, map_mul, ← mul_assoc, ← map_natCast (Ideal.Quotient.mk I) n,
    ← map_mul, hu, map_one, one_mul]

private lemma ringHom_injective_of_ker_eq_zero {A B : Type*} [CommRing A] [CommRing B]
    (f : A →+* B) (h : ∀ x : A, f x = 0 → x = 0) : Function.Injective f := fun x1 x2 h12 ↦
  sub_eq_zero.mp (h (x1 - x2) (by rw [map_sub, h12, sub_self]))

private lemma pow_one_mul_add_eq {A : Type*} [CommRing A] {x a b w : A} (n : ℕ)
    (h1 : x = a + (n : A) ^ 1 * w) (h2 : a = (n : A) * b) : x = (n : A) * (b + w) := by
  rw [h1, h2, pow_one, mul_add]

private lemma sub_neg_mul_eq_zero {A : Type*} [CommRing A] {a b c : A} (h : a + b * c = 0) :
    a - b * (-c) = 0 := by
  rw [mul_neg, sub_neg_eq_add]; exact h

private def adicCompletionCompOfAlgHom {R A B C : Type*} [CommRing R] [CommRing A] [CommRing B]
    [CommRing C] [Algebra R A] [Algebra R B] [Algebra R C] (n₀ : ℕ)
    (e : A ≃ₐ[R] B) (f : AdicCompletion (Ideal.span {(n₀ : B)}) B →+* C)
    (hf : ∀ r : R, f (AdicCompletion.of (Ideal.span {(n₀ : B)}) B (algebraMap R B r)) =
      algebraMap R C r) : A →ₐ[R] C :=
  { f.comp ((algebraMap B (AdicCompletion (Ideal.span {(n₀ : B)}) B)).comp
      e.toRingEquiv.toRingHom) with
    commutes' := fun r ↦ by
      change f (AdicCompletion.of (Ideal.span {(n₀ : B)}) B (e (algebraMap R A r))) = _
      rw [e.commutes, hf r] }

private lemma adicCompletionNatMapAlgHom_of {R A : Type*} [CommRing R] [CommRing A]
    [Algebra R A] (n₀ : ℕ) (ψ : A →ₐ[R] A) (y : A) :
    _root_.Iwasawa.adicCompletionNatMapAlgHom n₀ ψ
        (AdicCompletion.of (Ideal.span {(n₀ : A)}) A y) =
      AdicCompletion.of (Ideal.span {(n₀ : A)}) A (ψ y) :=
  AdicCompletion.ext_evalₐ (I := Ideal.span {(n₀ : A)}) fun n ↦ by
    rw [AdicCompletion.evalₐ_of]; rfl

private lemma quotient_mk_sub_natCast_mul {A : Type*} [CommRing A] (I : Ideal A)
    (n : ℕ) (a b : A) :
    Ideal.Quotient.mk I (a - (n : A) * b) =
      Ideal.Quotient.mk I a - (n : A ⧸ I) * Ideal.Quotient.mk I b := by
  rw [map_sub, map_mul, map_natCast]

private def ringHomToAlgHom {R A B : Type*} [CommRing R] [CommRing A] [CommRing B]
    [Algebra R A] [Algebra R B] (f : A →+* B)
    (hf : ∀ r : R, f (algebraMap R A r) = algebraMap R B r) : A →ₐ[R] B :=
  { f with commutes' := hf }

private def localizationAwayLiftAlgHom {R A B : Type*} [CommRing R] [CommRing A] [CommRing B]
    [Algebra R A] [Algebra R B] (n₀ : ℕ) (f : A →ₐ[R] B) (hu : IsUnit (f (n₀ : A))) :
    Localization.Away (n₀ : A) →ₐ[R] B :=
  { IsLocalization.Away.lift (n₀ : A) (g := f.toRingHom) hu with
    commutes' := fun r ↦ by
      change IsLocalization.Away.lift (n₀ : A) hu
          (algebraMap R (Localization.Away (n₀ : A)) r) = algebraMap R B r
      rw [IsScalarTower.algebraMap_apply R A (Localization.Away (n₀ : A)),
        IsLocalization.Away.lift_eq]
      exact f.commutes r }

private lemma localizationAwayLiftAlgHom_algebraMap {R A B : Type*} [CommRing R] [CommRing A]
    [CommRing B] [Algebra R A] [Algebra R B] (n₀ : ℕ) (f : A →ₐ[R] B) (hu : IsUnit (f (n₀ : A)))
    (a : A) :
    localizationAwayLiftAlgHom n₀ f hu (algebraMap A (Localization.Away (n₀ : A)) a) = f a :=
  IsLocalization.Away.lift_eq (n₀ : A) hu a

private lemma localizationAwayLiftAlgHom_injective {R A B : Type*} [CommRing R] [CommRing A]
    [CommRing B] [Algebra R A] [Algebra R B] (n₀ : ℕ) (f : A →ₐ[R] B) (hu : IsUnit (f (n₀ : A)))
    (hf : Function.Injective f) :
    Function.Injective (localizationAwayLiftAlgHom n₀ f hu) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨k, a, ha⟩ := IsLocalization.Away.surj (n₀ : A) x
  have hfa : f a = 0 := by
    have h1 := congrArg (localizationAwayLiftAlgHom n₀ f hu) ha
    rw [map_mul, hx, zero_mul, localizationAwayLiftAlgHom_algebraMap] at h1
    exact h1.symm
  rw [hf (hfa.trans (map_zero f).symm), map_zero] at ha
  exact ((IsLocalization.Away.algebraMap_isUnit (n₀ : A)).pow k).mul_left_eq_zero.mp ha

private lemma localizationAwayLiftAlgHom_comp_map {R A B : Type*} [CommRing R] [CommRing A]
    [CommRing B] [Algebra R A] [Algebra R B] (n₀ : ℕ) (f : A →ₐ[R] B) (hu : IsUnit (f (n₀ : A)))
    (φA : A →ₐ[R] A) (φB : B →+* B) (h : ∀ a : A, f (φA a) = φB (f a))
    (x : Localization.Away (n₀ : A)) :
    localizationAwayLiftAlgHom n₀ f hu (_root_.Iwasawa.localizationAwayNatMapAlgHom n₀ φA x) =
      φB (localizationAwayLiftAlgHom n₀ f hu x) := by
  have hcomp :
      (localizationAwayLiftAlgHom n₀ f hu).toRingHom.comp
        (_root_.Iwasawa.localizationAwayNatMapAlgHom n₀ φA).toRingHom =
      φB.comp (localizationAwayLiftAlgHom n₀ f hu).toRingHom := by
    refine IsLocalization.ringHom_ext (Submonoid.powers (n₀ : A)) ?_
    ext a
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    have hmap : _root_.Iwasawa.localizationAwayNatMapAlgHom n₀ φA
        (algebraMap A (Localization.Away (n₀ : A)) a) =
        algebraMap A (Localization.Away (n₀ : A)) (φA a) :=
      IsLocalization.map_eq (M := Submonoid.powers (n₀ : A))
        (T := Submonoid.powers (n₀ : A))
        (Submonoid.powers_le.mpr (by
          rw [Submonoid.mem_comap, map_natCast]; exact Submonoid.mem_powers (n₀ : A))) a
    rw [hmap, localizationAwayLiftAlgHom_algebraMap, localizationAwayLiftAlgHom_algebraMap, h a]
  exact RingHom.congr_fun hcomp x

private def localizationAwayLiftAlgHom_pack {R A B : Type*} [CommRing R] [CommRing A]
    [CommRing B] [Algebra R A] [Algebra R B] (n₀ : ℕ) (f : A →ₐ[R] B)
    (hu : IsUnit (f (n₀ : A))) (hf : Function.Injective f) :
    { g : Localization.Away (n₀ : A) →ₐ[R] B //
        Function.Injective g ∧
          ∀ (φA : A →ₐ[R] A) (φB : B →+* B), (∀ a : A, f (φA a) = φB (f a)) →
            ∀ x, g (_root_.Iwasawa.localizationAwayNatMapAlgHom n₀ φA x) = φB (g x) } :=
  ⟨localizationAwayLiftAlgHom n₀ f hu,
    localizationAwayLiftAlgHom_injective n₀ f hu hf,
    fun φA φB h x ↦ localizationAwayLiftAlgHom_comp_map n₀ f hu φA φB h x⟩

private lemma adicCompletion_factorPow_evalₐ {R : Type*} [CommRing R] (I : Ideal R)
    {m n : ℕ} (hmn : m ≤ n) (z : AdicCompletion I R) :
    Ideal.Quotient.factorPow I hmn (AdicCompletion.evalₐ I n z) = AdicCompletion.evalₐ I m z := by
  apply AdicCompletion.induction_on I R z
  intro a
  rw [AdicCompletion.evalₐ_mk, AdicCompletion.evalₐ_mk, ← AdicCompletion.Ideal.mk_eq_mk I hmn a]
  rfl

private lemma exists_adicCompletion_approx {R : Type*} [CommRing R] (n : ℕ)
    (z : AdicCompletion (Ideal.span {(n : R)}) R) (k : ℕ) :
    ∃ (y : R) (w : AdicCompletion (Ideal.span {(n : R)}) R),
      z = AdicCompletion.of (Ideal.span {(n : R)}) R y +
        (n : AdicCompletion (Ideal.span {(n : R)}) R) ^ k * w := by
  let I := Ideal.span {(n : R)}
  obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ I k z)
  have hle : I ^ k ≤ I ^ k • (⊤ : Ideal R) := le_of_eq (by simp)
  have hker : AdicCompletion.eval I R k (z - AdicCompletion.of I R y) = 0 := by
    rw [← AdicCompletion.factor_evalₐ_eq_eval I (z - AdicCompletion.of I R y) hle, map_sub,
      AdicCompletion.evalₐ_of, hy, sub_self, map_zero]
  have h1 := AdicCompletion.pow_smul_top_eq_ker_eval (I := I) (M := R) (n := k)
    (Submodule.fg_span_singleton (n : R))
  have hmem : z - AdicCompletion.of I R y ∈ I ^ k • (⊤ : Submodule R (AdicCompletion I R)) := by
    rwa [h1]
  obtain ⟨w, hw⟩ := (mem_span_singleton_pow_smul_top_iff (n : R) k _).mp hmem
  exact ⟨y, w, eq_add_of_sub_eq' (by simpa [Algebra.smul_def] using hw.symm)⟩

private lemma exists_sub_eq_pow_mul_of_adicCompletion_eq {R : Type*} [CommRing R] {n k l : ℕ}
    {y1 y2 : R} {w1 w2 : AdicCompletion (Ideal.span {(n : R)}) R} (hkl : k ≤ l)
    (heq : AdicCompletion.of (Ideal.span {(n : R)}) R y1 +
        (n : AdicCompletion (Ideal.span {(n : R)}) R) ^ k * w1 =
      AdicCompletion.of (Ideal.span {(n : R)}) R y2 +
        (n : AdicCompletion (Ideal.span {(n : R)}) R) ^ l * w2) :
    ∃ d : R, y1 - y2 = (n : R) ^ k * d := by
  let I := Ideal.span {(n : R)}
  have hev := congrArg (AdicCompletion.evalₐ I k) heq
  have hpk0 : ∀ {r : ℕ}, k ≤ r →
      AdicCompletion.evalₐ I k ((n : AdicCompletion I R) ^ r) = 0 := fun {r} hkr ↦ by
    have hcast : (n : AdicCompletion I R) ^ r = AdicCompletion.of I R ((n : R) ^ r) := by
      change (n : AdicCompletion I R) ^ r = algebraMap R (AdicCompletion I R) ((n : R) ^ r)
      rw [map_pow, map_natCast]
    rw [hcast, AdicCompletion.evalₐ_of, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.pow_le_pow_right hkr (Ideal.span_singleton_pow (n : R) r ▸
      Ideal.mem_span_singleton_self _)
  simp only [map_add, map_mul, hpk0 (le_refl k), hpk0 hkl, zero_mul, add_zero] at hev
  change AdicCompletion.evalₐ I k (AdicCompletion.of I R y1) =
    AdicCompletion.evalₐ I k (AdicCompletion.of I R y2) at hev
  rw [AdicCompletion.evalₐ_of, AdicCompletion.evalₐ_of, Ideal.Quotient.eq,
    Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hev
  exact hev

private lemma adicCompletion_of_natCast_pow_mul {R : Type*} [CommRing R] (n k : ℕ) (y : R) :
    AdicCompletion.of (Ideal.span {(n : R)}) R ((n : R) ^ k * y) =
      (n : AdicCompletion (Ideal.span {(n : R)}) R) ^ k *
        AdicCompletion.of (Ideal.span {(n : R)}) R y := by
  change algebraMap R (AdicCompletion (Ideal.span {(n : R)}) R) ((n : R) ^ k * y) = _
  rw [map_mul, map_pow, map_natCast]; rfl

private lemma adicCompletion_of_natCast_mul {R : Type*} [CommRing R] (n : ℕ) (y : R) :
    AdicCompletion.of (Ideal.span {(n : R)}) R ((n : R) * y) =
      (n : AdicCompletion (Ideal.span {(n : R)}) R) *
        AdicCompletion.of (Ideal.span {(n : R)}) R y := by
  simpa [pow_one] using adicCompletion_of_natCast_pow_mul n 1 y

private lemma adicCompletion_evalₐ_natCast_pow_eq_zero {R : Type*} [CommRing R] (n k : ℕ) :
    AdicCompletion.evalₐ (Ideal.span {(n : R)}) k
        ((n : AdicCompletion (Ideal.span {(n : R)}) R)) ^ k = 0 := by
  rw [← map_pow]
  have hcast : (n : AdicCompletion (Ideal.span {(n : R)}) R) ^ k =
      AdicCompletion.of (Ideal.span {(n : R)}) R ((n : R) ^ k) := by
    change (n : AdicCompletion (Ideal.span {(n : R)}) R) ^ k =
      algebraMap R (AdicCompletion (Ideal.span {(n : R)}) R) ((n : R) ^ k)
    rw [map_pow, map_natCast]
  rw [hcast, AdicCompletion.evalₐ_of, Ideal.Quotient.eq_zero_iff_mem, Ideal.span_singleton_pow]
  exact Ideal.mem_span_singleton_self _

private lemma adicCompletion_evalₐ_natCast_pow_mul_eq_zero {R : Type*} [CommRing R] (n k : ℕ)
    (w : AdicCompletion (Ideal.span {(n : R)}) R) :
    AdicCompletion.evalₐ (Ideal.span {(n : R)}) k
      ((n : AdicCompletion (Ideal.span {(n : R)}) R) ^ k * w) = 0 := by
  rw [map_mul, map_pow, adicCompletion_evalₐ_natCast_pow_eq_zero, zero_mul]

private lemma adicCompletion_injective_of_dvd_step {A B : Type*} [CommRing A] [CommRing B]
    (n : ℕ) (f : AdicCompletion (Ideal.span {(n : A)}) A →+* B) (hu : IsUnit (n : B))
    (hstep : ∀ x, f x = 0 → ∃ x', x = (n : AdicCompletion (Ideal.span {(n : A)}) A) * x') :
    Function.Injective f := by
  have hzero : ∀ x, f x = 0 → x = 0 := fun x hx ↦ by
    have hpow : ∀ k : ℕ, ∃ xk, x = (n : AdicCompletion (Ideal.span {(n : A)}) A) ^ k * xk :=
      fun k ↦ by
        induction k with
        | zero => exact ⟨x, by rw [pow_zero, one_mul]⟩
        | succ k ih =>
          obtain ⟨xk, rfl⟩ := ih
          rw [map_mul, map_pow, map_natCast] at hx
          obtain ⟨xk', rfl⟩ := hstep xk ((hu.pow k).mul_right_eq_zero.mp hx)
          exact ⟨xk', by rw [pow_succ, mul_assoc]⟩
    refine AdicCompletion.ext_evalₐ (I := Ideal.span {(n : A)}) fun k ↦ ?_
    obtain ⟨xk, rfl⟩ := hpow k
    rw [map_zero]
    exact adicCompletion_evalₐ_natCast_pow_mul_eq_zero n k xk
  exact ringHom_injective_of_ker_eq_zero f hzero

private lemma adicCompletionMap_compat {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    {I : Ideal R} {J : Ideal S} (hf : I ≤ J.comap f) {m n : ℕ} (hmn : m ≤ n) :
    (Ideal.Quotient.factorPow J hmn).comp
      ((Ideal.quotientMap (J ^ n) f
        ((Ideal.pow_right_mono hf n).trans (Ideal.le_comap_pow _ n))).comp
        (AdicCompletion.evalₐ I n).toRingHom) =
      (Ideal.quotientMap (J ^ m) f
        ((Ideal.pow_right_mono hf m).trans (Ideal.le_comap_pow _ m))).comp
        (AdicCompletion.evalₐ I m).toRingHom := by
  refine RingHom.ext fun z ↦ ?_
  obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ I n z)
  have hm : AdicCompletion.evalₐ I m z = Ideal.Quotient.mk (I ^ m) r := by
    rw [← adicCompletion_factorPow_evalₐ I hmn z, ← hr]; rfl
  simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, ← hr, hm]
  rfl

private def adicCompletionMap {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    {I : Ideal R} {J : Ideal S} (hf : I ≤ J.comap f) :
    AdicCompletion I R →+* AdicCompletion J S :=
  AdicCompletion.liftRingHom J
    (fun k ↦ (Ideal.quotientMap (J ^ k) f
      ((Ideal.pow_right_mono hf k).trans (Ideal.le_comap_pow _ k))).comp
      (AdicCompletion.evalₐ I k).toRingHom)
    (fun hmn ↦ adicCompletionMap_compat f hf hmn)

private lemma adicCompletionMap_evalₐ {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    {I : Ideal R} {J : Ideal S} (hf : I ≤ J.comap f) (k : ℕ) (z : AdicCompletion I R) :
    AdicCompletion.evalₐ J k (adicCompletionMap f hf z) =
      Ideal.quotientMap (J ^ k) f
        ((Ideal.pow_right_mono hf k).trans (Ideal.le_comap_pow _ k))
        (AdicCompletion.evalₐ I k z) := by
  rw [adicCompletionMap, AdicCompletion.evalₐ_liftRingHom]; rfl

private lemma adicCompletionMap_of {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    {I : Ideal R} {J : Ideal S} (hf : I ≤ J.comap f) (r : R) :
    adicCompletionMap f hf (AdicCompletion.of I R r) = AdicCompletion.of J S (f r) :=
  AdicCompletion.ext_evalₐ fun k ↦ by
    rw [adicCompletionMap_evalₐ, AdicCompletion.evalₐ_of, AdicCompletion.evalₐ_of]; rfl

private def adicCompletionRingEquiv {R S : Type*} [CommRing R] [CommRing S] (e : R ≃+* S)
    {I : Ideal R} {J : Ideal S} (hIJ : I.map e.toRingHom = J) :
    AdicCompletion I R ≃+* AdicCompletion J S := by
  have hle1 : I ≤ J.comap e.toRingHom := hIJ ▸ Ideal.le_comap_map
  have hle2 : J ≤ I.comap e.symm.toRingHom := by
    rw [← hIJ, Ideal.map_le_iff_le_comap]
    intro x hx; simpa using hx
  refine RingEquiv.ofRingHom (adicCompletionMap e.toRingHom hle1)
    (adicCompletionMap e.symm.toRingHom hle2) ?_ ?_
  · refine RingHom.ext fun z ↦ AdicCompletion.ext_evalₐ fun k ↦ ?_
    simp only [RingHom.comp_apply, RingHom.id_apply, adicCompletionMap_evalₐ]
    obtain ⟨s, hs⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ J k z)
    rw [← hs]
    change Ideal.Quotient.mk (J ^ k) (e (e.symm s)) = Ideal.Quotient.mk (J ^ k) s
    rw [e.apply_symm_apply]
  · refine RingHom.ext fun z ↦ AdicCompletion.ext_evalₐ fun k ↦ ?_
    simp only [RingHom.comp_apply, RingHom.id_apply, adicCompletionMap_evalₐ]
    obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ I k z)
    rw [← hr]
    change Ideal.Quotient.mk (I ^ k) (e.symm (e r)) = Ideal.Quotient.mk (I ^ k) r
    rw [e.symm_apply_apply]

private lemma adicCompletionRingEquiv_of {R S : Type*} [CommRing R] [CommRing S] (e : R ≃+* S)
    {I : Ideal R} {J : Ideal S} (hIJ : I.map e.toRingHom = J) (r : R) :
    adicCompletionRingEquiv e hIJ (AdicCompletion.of I R r) = AdicCompletion.of J S (e r) :=
  adicCompletionMap_of e.toRingHom (hIJ ▸ Ideal.le_comap_map) r

private lemma adicCompletionMap_approx {B : Type*} [CommRing B] (n₀ : ℕ) (φB : B →+* B)
    (hB : Ideal.span {(n₀ : B)} ≤ (Ideal.span {(n₀ : B)}).comap φB)
    {z' w' : AdicCompletion (Ideal.span {(n₀ : B)}) B} {k : ℕ} {y' : B}
    (hzw' : z' = AdicCompletion.of (Ideal.span {(n₀ : B)}) B y' +
      (n₀ : AdicCompletion (Ideal.span {(n₀ : B)}) B) ^ k * w') :
    adicCompletionMap φB hB z' =
      AdicCompletion.of (Ideal.span {(n₀ : B)}) B (φB y') +
        (n₀ : AdicCompletion (Ideal.span {(n₀ : B)}) B) ^ k * adicCompletionMap φB hB w' := by
  rw [hzw', map_add, map_mul, map_pow, map_natCast, adicCompletionMap_of]

private lemma adicCompletionMap_natMap_conj {R A B : Type*} [CommRing R] [CommRing A]
    [CommRing B] [Algebra R A] [Algebra R B] (n₀ : ℕ) (e : A ≃ₐ[R] B) (ψ : A →ₐ[R] A)
    (hIJ : (Ideal.span {(n₀ : A)}).map e.toRingEquiv.toRingHom = Ideal.span {(n₀ : B)})
    (hB : Ideal.span {(n₀ : B)} ≤ (Ideal.span {(n₀ : B)}).comap
      ((e.toRingEquiv.toRingHom.comp ψ.toRingHom).comp e.symm.toRingEquiv.toRingHom))
    (z : AdicCompletion (Ideal.span {(n₀ : A)}) A) :
    adicCompletionRingEquiv e.toRingEquiv hIJ
        (_root_.Iwasawa.adicCompletionNatMapAlgHom n₀ ψ z) =
      adicCompletionMap
        ((e.toRingEquiv.toRingHom.comp ψ.toRingHom).comp e.symm.toRingEquiv.toRingHom)
        hB (adicCompletionRingEquiv e.toRingEquiv hIJ z) := by
  refine AdicCompletion.ext_evalₐ (I := Ideal.span {(n₀ : B)}) fun k ↦ ?_
  change AdicCompletion.evalₐ (Ideal.span {(n₀ : B)}) k
      (adicCompletionMap e.toRingEquiv.toRingHom (hIJ ▸ Ideal.le_comap_map)
        (_root_.Iwasawa.adicCompletionNatMapAlgHom n₀ ψ z)) = _
  rw [adicCompletionMap_evalₐ, adicCompletionMap_evalₐ]
  change Ideal.quotientMap _ _ _
      (AdicCompletion.evalₐ (Ideal.span {(n₀ : A)}) k
        (_root_.Iwasawa.adicCompletionNatMapAlgHom n₀ ψ z)) =
    Ideal.quotientMap _ _ _
      (AdicCompletion.evalₐ (Ideal.span {(n₀ : B)}) k
        (adicCompletionMap e.toRingEquiv.toRingHom (hIJ ▸ Ideal.le_comap_map) z))
  rw [adicCompletionMap_evalₐ]
  obtain ⟨r, hr⟩ :=
    Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ (Ideal.span {(n₀ : A)}) k z)
  have hnat : AdicCompletion.evalₐ (Ideal.span {(n₀ : A)}) k
      (_root_.Iwasawa.adicCompletionNatMapAlgHom n₀ ψ z) =
      Ideal.Quotient.mk (Ideal.span {(n₀ : A)} ^ k) (ψ r) := by
    have h1 : _root_.Iwasawa.adicCompletionNatMapAlgHom n₀ ψ z =
        adicCompletionMap ψ.toRingHom
          (by rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_comap, map_natCast]
              exact Ideal.mem_span_singleton_self _) z := by
      refine AdicCompletion.ext_evalₐ (I := Ideal.span {(n₀ : A)}) fun m ↦ ?_
      apply AdicCompletion.induction_on (Ideal.span {(n₀ : A)}) A z
      intro a
      rw [adicCompletionMap_evalₐ, AdicCompletion.evalₐ_mk]
      simp only [_root_.Iwasawa.adicCompletionNatMapAlgHom]
      rfl
    rw [h1, adicCompletionMap_evalₐ, ← hr]; rfl
  rw [hnat, ← hr]
  change Ideal.Quotient.mk _ (e (ψ r)) = Ideal.Quotient.mk _ (e (ψ (e.symm (e r))))
  rw [e.symm_apply_apply]

private def adicCompletionCompAlgHom {R A B C : Type*} [CommRing R] [CommRing A] [CommRing B]
    [CommRing C] [Algebra R A] [Algebra R B] [Algebra R C] (n₀ : ℕ)
    (e : A ≃ₐ[R] B) (f : AdicCompletion (Ideal.span {(n₀ : B)}) B →+* C)
    (hf : ∀ r : R, f (AdicCompletion.of (Ideal.span {(n₀ : B)}) B (algebraMap R B r)) =
      algebraMap R C r) :
    AdicCompletion (Ideal.span {(n₀ : A)}) A →ₐ[R] C :=
  let hIJ : (Ideal.span {(n₀ : A)}).map e.toRingEquiv.toRingHom = Ideal.span {(n₀ : B)} := by
    rw [Ideal.map_span, Set.image_singleton, map_natCast]
  { f.comp (adicCompletionRingEquiv e.toRingEquiv hIJ).toRingHom with
    commutes' := fun r ↦ by
      change f (adicCompletionRingEquiv e.toRingEquiv hIJ
        (AdicCompletion.of (Ideal.span {(n₀ : A)}) A (algebraMap R A r))) = algebraMap R C r
      rw [adicCompletionRingEquiv_of]
      have hc : e.toRingEquiv (algebraMap R A r) = algebraMap R B r := e.commutes r
      rw [hc, hf r] }

private lemma adicCompletionCompAlgHom_injective {R A B C : Type*} [CommRing R] [CommRing A]
    [CommRing B] [CommRing C] [Algebra R A] [Algebra R B] [Algebra R C] (n₀ : ℕ)
    (e : A ≃ₐ[R] B) (f : AdicCompletion (Ideal.span {(n₀ : B)}) B →+* C)
    (hf : ∀ r : R, f (AdicCompletion.of (Ideal.span {(n₀ : B)}) B (algebraMap R B r)) =
      algebraMap R C r)
    (hinj : Function.Injective f) :
    Function.Injective (adicCompletionCompAlgHom n₀ e f hf) :=
  let hIJ : (Ideal.span {(n₀ : A)}).map e.toRingEquiv.toRingHom = Ideal.span {(n₀ : B)} := by
    rw [Ideal.map_span, Set.image_singleton, map_natCast]
  hinj.comp (adicCompletionRingEquiv e.toRingEquiv hIJ).injective

private def adicCompletionCompAlgHom_pack {R A B C : Type*} [CommRing R] [CommRing A]
    [CommRing B] [CommRing C] [Algebra R A] [Algebra R B] [Algebra R C] (n₀ : ℕ)
    (e : A ≃ₐ[R] B) (f : AdicCompletion (Ideal.span {(n₀ : B)}) B →+* C)
    (hf : ∀ r : R, f (AdicCompletion.of (Ideal.span {(n₀ : B)}) B (algebraMap R B r)) =
      algebraMap R C r)
    (hinj : Function.Injective f) :
    { g : AdicCompletion (Ideal.span {(n₀ : A)}) A →ₐ[R] C //
        Function.Injective g ∧
          ∀ (ψ : A →ₐ[R] A) (φC : C →+* C)
            (hB : Ideal.span {(n₀ : B)} ≤ (Ideal.span {(n₀ : B)}).comap
              ((e.toRingEquiv.toRingHom.comp ψ.toRingHom).comp e.symm.toRingEquiv.toRingHom)),
            (∀ z' : AdicCompletion (Ideal.span {(n₀ : B)}) B,
              f (adicCompletionMap
                ((e.toRingEquiv.toRingHom.comp ψ.toRingHom).comp e.symm.toRingEquiv.toRingHom)
                hB z') = φC (f z')) →
            ∀ z, g (_root_.Iwasawa.adicCompletionNatMapAlgHom n₀ ψ z) = φC (g z) } :=
  ⟨adicCompletionCompAlgHom n₀ e f hf,
    adicCompletionCompAlgHom_injective n₀ e f hf hinj,
    fun ψ φC hB hfB z ↦ by
      let hIJ : (Ideal.span {(n₀ : A)}).map e.toRingEquiv.toRingHom = Ideal.span {(n₀ : B)} := by
        rw [Ideal.map_span, Set.image_singleton, map_natCast]
      change f (adicCompletionRingEquiv e.toRingEquiv hIJ
          (_root_.Iwasawa.adicCompletionNatMapAlgHom n₀ ψ z)) =
        φC (f (adicCompletionRingEquiv e.toRingEquiv hIJ z))
      rw [adicCompletionMap_natMap_conj n₀ e ψ hIJ hB z]
      exact hfB (adicCompletionRingEquiv e.toRingEquiv hIJ z)⟩

private def bcrisPlusCarrierFromZeroCompl_pack (p : ℕ) [Fact p.Prime] (R : Type*) [CommRing R]
    [Fact ¬IsUnit (p : R)] [IsAdicComplete (Ideal.span {(p : R)}) R]
    {G : Type*} [Group G] [MulSemiringAction G R] {A₀ Bplus : Type*} [CommRing A₀]
    [Algebra ℤ_[p] A₀] [CommRing Bplus] [Algebra ℤ_[p] Bplus] [MulSemiringAction G Bplus]
    (e : AcrisAlg p R ≃ₐ[ℤ_[p]] A₀)
    (f₀ : AdicCompletion (Ideal.span {(p : A₀)}) A₀ →+* Bplus)
    (hf₀_comm : ∀ r : ℤ_[p],
      f₀ (AdicCompletion.of (Ideal.span {(p : A₀)}) A₀ (algebraMap ℤ_[p] A₀ r)) =
        algebraMap ℤ_[p] Bplus r)
    (hf₀_inj : Function.Injective f₀)
    (hp_unit : IsUnit (p : Bplus))
    (hgal_le : ∀ g : G, Ideal.span {(p : A₀)} ≤ (Ideal.span {(p : A₀)}).comap
      ((e.toRingEquiv.toRingHom.comp
        (_root_.Iwasawa.liftAinfToAcrisAlg p R (_root_.Iwasawa.ainfGalAlgHom p R g)
          (_root_.Iwasawa.map_ainfThetaPlusPIdeal_gal p R g)).toRingHom).comp
        e.symm.toRingEquiv.toRingHom))
    (hf₀_gal : ∀ (g : G) (z' : AdicCompletion (Ideal.span {(p : A₀)}) A₀),
      f₀ (adicCompletionMap
        ((e.toRingEquiv.toRingHom.comp
          (_root_.Iwasawa.liftAinfToAcrisAlg p R (_root_.Iwasawa.ainfGalAlgHom p R g)
            (_root_.Iwasawa.map_ainfThetaPlusPIdeal_gal p R g)).toRingHom).comp
          e.symm.toRingEquiv.toRingHom)
        (hgal_le g) z') = g • f₀ z') :
    { g : _root_.Iwasawa.BcrisPlusCarrier p R →+* Bplus //
        Function.Injective g ∧
          (∀ z : ℤ_[p],
            g (algebraMap ℤ_[p] (_root_.Iwasawa.BcrisPlusCarrier p R) z) =
              algebraMap ℤ_[p] Bplus z) ∧
          (∀ (σ : G) (x : _root_.Iwasawa.BcrisPlusCarrier p R),
            g ((_root_.Iwasawa.bcrisPlusCarrierRingEquiv p R).symm
              (_root_.Iwasawa.bcrisPlusGal p R σ
                ((_root_.Iwasawa.bcrisPlusCarrierRingEquiv p R) x))) = σ • g x) } := by
  let fA : Acris p R →ₐ[ℤ_[p]] Bplus := adicCompletionCompAlgHom p e f₀ hf₀_comm
  have hfA_inj : Function.Injective fA := adicCompletionCompAlgHom_injective p e f₀ hf₀_comm hf₀_inj
  have hfA_p : IsUnit (fA (p : Acris p R)) := by rwa [map_natCast]
  let pack := localizationAwayLiftAlgHom_pack p fA hfA_p hfA_inj
  let g : _root_.Iwasawa.BcrisPlusCarrier p R →+* Bplus :=
    pack.1.toRingHom.comp (_root_.Iwasawa.bcrisPlusCarrierRingEquiv p R).toRingHom
  refine ⟨g, pack.2.1.comp (_root_.Iwasawa.bcrisPlusCarrierRingEquiv p R).injective,
    fun z ↦ ?_, fun σ x ↦ ?_⟩
  · change pack.1 (algebraMap ℤ_[p] (BcrisPlus p R) z) = algebraMap ℤ_[p] Bplus z
    exact pack.1.commutes z
  · change pack.1 ((_root_.Iwasawa.bcrisPlusCarrierRingEquiv p R)
        ((_root_.Iwasawa.bcrisPlusCarrierRingEquiv p R).symm
          (_root_.Iwasawa.bcrisPlusGal p R σ
            ((_root_.Iwasawa.bcrisPlusCarrierRingEquiv p R) x)))) = _
    rw [RingEquiv.apply_symm_apply]
    refine pack.2.2 _ (MulSemiringAction.toRingHom G Bplus σ) (fun z ↦ ?_) _
    let hIJ : (Ideal.span {(p : AcrisAlg p R)}).map e.toRingEquiv.toRingHom =
        Ideal.span {(p : A₀)} := by
      rw [Ideal.map_span, Set.image_singleton, map_natCast]
    change f₀ (adicCompletionRingEquiv e.toRingEquiv hIJ
        (_root_.Iwasawa.adicCompletionNatMapAlgHom p
          (_root_.Iwasawa.liftAinfToAcrisAlg p R (_root_.Iwasawa.ainfGalAlgHom p R σ)
            (_root_.Iwasawa.map_ainfThetaPlusPIdeal_gal p R σ)) z)) =
      σ • f₀ (adicCompletionRingEquiv e.toRingEquiv hIJ z)
    rw [adicCompletionMap_natMap_conj p e _ hIJ (hgal_le σ) z]
    exact hf₀_gal σ (adicCompletionRingEquiv e.toRingEquiv hIJ z)

private lemma algebraMap_padic_bcrisOf_eq (p : ℕ) [Fact p.Prime] (R : Type*) [CommRing R]
    [Fact ¬IsUnit (p : R)] [IsAdicComplete (Ideal.span {(p : R)}) R]
    [IsIntegralPerfectoid p R] {G : Type*} [Group G] [MulSemiringAction G R]
    (χ : G →* ℤ_[p]ˣ) :
    (algebraMap ℚ_[p] (_root_.Iwasawa.BcrisOf p R χ) : ℚ_[p] →+* _root_.Iwasawa.BcrisOf p R χ) =
      _root_.Iwasawa.padicToBcris p R χ := by
  with_unfolding_all rfl

private lemma smul_bcrisOf_eq (p : ℕ) [Fact p.Prime] (R : Type*) [CommRing R]
    [Fact ¬IsUnit (p : R)] [IsAdicComplete (Ideal.span {(p : R)}) R]
    [IsIntegralPerfectoid p R] {G : Type*} [Group G] [MulSemiringAction G R]
    (χ : G →* ℤ_[p]ˣ) (g : G) (b : _root_.Iwasawa.BcrisOf p R χ) :
    g • b = _root_.Iwasawa.bcrisGalHom p R χ g b := by
  with_unfolding_all rfl

private def jCrisOfPack (p : ℕ) [Fact p.Prime] (R : Type*) [CommRing R]
    [Fact ¬IsUnit (p : R)] [IsAdicComplete (Ideal.span {(p : R)}) R]
    [IsIntegralPerfectoid p R] {G : Type*} [Group G] [MulSemiringAction G R]
    (χ : G →* ℤ_[p]ˣ) {Bplus B : Type*} [CommRing Bplus] [MulSemiringAction G Bplus]
    [CommRing B] [Algebra ℚ_[p] B] [MulSemiringAction G B]
    (hB : IsField B) (ι : Bplus →+* B) (hι_inj : Function.Injective ι)
    (hι_gal : ∀ (g : G) (x : Bplus), ι (g • x) = g • ι x)
    (f : _root_.Iwasawa.BcrisPlusCarrier p R →+* Bplus) (hf_inj : Function.Injective f)
    (hf_padic : ∀ z : ℤ_[p],
      ι (f (algebraMap ℤ_[p] (_root_.Iwasawa.BcrisPlusCarrier p R) z)) =
        algebraMap ℚ_[p] B (algebraMap ℤ_[p] ℚ_[p] z))
    (hf_gal : ∀ (g : G) (r : _root_.Iwasawa.BcrisPlusCarrier p R),
      f ((_root_.Iwasawa.bcrisPlusCarrierRingEquiv p R).symm
        (_root_.Iwasawa.bcrisPlusGal p R g
          ((_root_.Iwasawa.bcrisPlusCarrierRingEquiv p R) r))) = g • f r) :
    { j : _root_.Iwasawa.BcrisOf p R χ →ₐ[ℚ_[p]] B //
        Function.Injective j ∧
          (∀ (g : G) (b : _root_.Iwasawa.BcrisOf p R χ), j (g • b) = g • j b) ∧
          IsDomain (_root_.Iwasawa.BcrisOf p R χ) } := by
  let S := _root_.Iwasawa.bcrisCyclotomicSubmonoid p R χ
  let e := _root_.Iwasawa.bcrisLocalizationRingEquiv p R χ
  let fCarrier : _root_.Iwasawa.BcrisPlusCarrier p R →+* B := ι.comp f
  have hfC_inj : Function.Injective fCarrier := hι_inj.comp hf_inj
  have hfC_unit : ∀ s : S, IsUnit (fCarrier s) := fun s ↦ by
    have hne : fCarrier s ≠ 0 := fun h0 ↦ by
      have hs0 : (s : _root_.Iwasawa.BcrisPlusCarrier p R) = 0 :=
        hfC_inj (h0.trans (map_zero _).symm)
      have hreg := _root_.Iwasawa.bcrisCyclotomicSubmonoid_le_nonZeroDivisors p R χ s.2
      have _ : Nontrivial B := hB.nontrivial
      have _ : Nontrivial (_root_.Iwasawa.BcrisPlusCarrier p R) :=
        ⟨0, 1, fun h01 ↦ zero_ne_one (by
          have h := congrArg fCarrier h01
          rwa [map_zero, map_one] at h)⟩
      exact nonZeroDivisors.ne_zero hreg hs0
    obtain ⟨u, hu⟩ := hB.mul_inv_cancel hne
    exact ⟨⟨fCarrier s, u, hu, (mul_comm _ _).trans hu⟩, rfl⟩
  let fLoc : Localization S →+* B := IsLocalization.lift (M := S) (g := fCarrier) hfC_unit
  let fBcris : _root_.Iwasawa.BcrisOf p R χ →+* B := fLoc.comp e.toRingHom
  let j : _root_.Iwasawa.BcrisOf p R χ →ₐ[ℚ_[p]] B :=
    { fBcris with
      commutes' := fun q ↦ by
        rw [RingHom.congr_fun (algebraMap_padic_bcrisOf_eq p R χ) q]
        have hcomp : fBcris.comp (_root_.Iwasawa.padicToBcris p R χ) = algebraMap ℚ_[p] B := by
          refine IsLocalization.ringHom_ext ℤ_[p]⁰ ?_
          ext z
          simp only [fBcris, fLoc, e, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe,
            RingHom.coe_coe, _root_.Iwasawa.padicToBcris, RingEquiv.apply_symm_apply,
            IsLocalization.lift_eq]
          rw [IsLocalization.lift_eq]
          exact hf_padic z
        exact RingHom.congr_fun hcomp q }
  have hj_inj : Function.Injective j := by
    rw [injective_iff_map_eq_zero]
    intro b hb
    obtain ⟨⟨a, s⟩, hab⟩ := IsLocalization.mk'_surjective S (e b)
    dsimp only at hab
    have hmul : e b * algebraMap _ (Localization S) (s : _root_.Iwasawa.BcrisPlusCarrier p R) =
        algebraMap _ (Localization S) a := by
      rw [← hab, mul_comm]; exact IsLocalization.mk'_spec' (Localization S) a s
    have hmap : fCarrier a = 0 := by
      have h1 := congrArg fLoc hmul
      rw [map_mul, IsLocalization.lift_eq, IsLocalization.lift_eq] at h1
      have hb' : fLoc (e b) = 0 := hb
      rw [hb', zero_mul] at h1
      exact h1.symm
    have ha0 : a = 0 := hfC_inj (hmap.trans (map_zero _).symm)
    apply e.injective
    rw [map_zero, ← hab, ha0, IsLocalization.mk'_zero]
  have hj_gal : ∀ (g : G) (b : _root_.Iwasawa.BcrisOf p R χ), j (g • b) = g • j b := fun g b ↦ by
    rw [smul_bcrisOf_eq p R χ g b]
    change fLoc (e (_root_.Iwasawa.bcrisGalHom p R χ g b)) = g • fLoc (e b)
    let gB : B →+* B := MulSemiringAction.toRingHom G B g
    have hcomp :
        fLoc.comp (e.toRingHom.comp ((_root_.Iwasawa.bcrisGalHom p R χ g).comp e.symm.toRingHom)) =
          gB.comp fLoc := by
      refine IsLocalization.ringHom_ext S ?_
      ext r
      simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
        _root_.Iwasawa.bcrisGalHom, e, RingEquiv.apply_symm_apply, IsLocalization.map_eq,
        fLoc]
      rw [IsLocalization.lift_eq, IsLocalization.lift_eq]
      change ι (f ((_root_.Iwasawa.bcrisPlusCarrierRingEquiv p R).symm
        (_root_.Iwasawa.bcrisPlusGal p R g
          ((_root_.Iwasawa.bcrisPlusCarrierRingEquiv p R) r)))) = g • ι (f r)
      rw [hf_gal g r, hι_gal g]
    exact RingHom.congr_fun hcomp (e b)
  have hdom : IsDomain (_root_.Iwasawa.BcrisOf p R χ) := by
    have _ : IsDomain B := hB.isDomain
    exact Function.Injective.isDomain j.toRingHom hj_inj
  exact ⟨j, hj_inj, hj_gal, hdom⟩

private def bcrisOfFromZeroCompl_pack (p : ℕ) [Fact p.Prime] (R : Type*) [CommRing R]
    [Fact ¬IsUnit (p : R)] [IsAdicComplete (Ideal.span {(p : R)}) R] [IsIntegralPerfectoid p R]
    {G : Type*} [Group G] [MulSemiringAction G R] (χ : G →* ℤ_[p]ˣ)
    {A₀ Bplus B : Type*} [CommRing A₀] [Algebra ℤ_[p] A₀] [CommRing Bplus] [Algebra ℤ_[p] Bplus]
    [MulSemiringAction G Bplus] [CommRing B] [Algebra ℚ_[p] B] [MulSemiringAction G B]
    (hB : IsField B) (ι : Bplus →+* B) (hι_inj : Function.Injective ι)
    (hι_gal : ∀ (g : G) (x : Bplus), ι (g • x) = g • ι x)
    (hι_padic : ∀ z : ℤ_[p], ι (algebraMap ℤ_[p] Bplus z) =
      algebraMap ℚ_[p] B (algebraMap ℤ_[p] ℚ_[p] z))
    (e : AcrisAlg p R ≃ₐ[ℤ_[p]] A₀)
    (f₀ : AdicCompletion (Ideal.span {(p : A₀)}) A₀ →+* Bplus)
    (hf₀_comm : ∀ r : ℤ_[p],
      f₀ (AdicCompletion.of (Ideal.span {(p : A₀)}) A₀ (algebraMap ℤ_[p] A₀ r)) =
        algebraMap ℤ_[p] Bplus r)
    (hf₀_inj : Function.Injective f₀)
    (hp_unit : IsUnit (p : Bplus))
    (hgal_le : ∀ g : G, Ideal.span {(p : A₀)} ≤ (Ideal.span {(p : A₀)}).comap
      ((e.toRingEquiv.toRingHom.comp
        (_root_.Iwasawa.liftAinfToAcrisAlg p R (_root_.Iwasawa.ainfGalAlgHom p R g)
          (_root_.Iwasawa.map_ainfThetaPlusPIdeal_gal p R g)).toRingHom).comp
        e.symm.toRingEquiv.toRingHom))
    (hf₀_gal : ∀ (g : G) (z' : AdicCompletion (Ideal.span {(p : A₀)}) A₀),
      f₀ (adicCompletionMap
        ((e.toRingEquiv.toRingHom.comp
          (_root_.Iwasawa.liftAinfToAcrisAlg p R (_root_.Iwasawa.ainfGalAlgHom p R g)
            (_root_.Iwasawa.map_ainfThetaPlusPIdeal_gal p R g)).toRingHom).comp
          e.symm.toRingEquiv.toRingHom)
        (hgal_le g) z') = g • f₀ z') :
    { j : _root_.Iwasawa.BcrisOf p R χ →ₐ[ℚ_[p]] B //
        Function.Injective j ∧
          (∀ (g : G) (b : _root_.Iwasawa.BcrisOf p R χ), j (g • b) = g • j b) ∧
          IsDomain (_root_.Iwasawa.BcrisOf p R χ) } :=
  let pack := bcrisPlusCarrierFromZeroCompl_pack p R e f₀ hf₀_comm hf₀_inj hp_unit hgal_le hf₀_gal
  jCrisOfPack p R χ hB ι hι_inj hι_gal pack.1 pack.2.1
    (fun z ↦ by rw [pack.2.2.1 z, hι_padic z]) pack.2.2.2


end GenericAdic

section AcrisCompletion

variable (p : ℕ) [hp : Fact p.Prime]

/-! #### Direct map `AdicCompletion (p) AcrisZero →+* BdRPlus p` via `Ainf / (ξ)^m` -/

private abbrev AinfQuot (p : ℕ) [Fact p.Prime] (m : ℕ) : Type :=
  Ainf p (OCp p) ⧸ Ideal.span {xiGen p} ^ m

private abbrev WInvPQuot (p : ℕ) [Fact p.Prime] (m : ℕ) : Type :=
  WInvP p ⧸ (kerThetaInvP p) ^ m

private def ainfQuotToWInvPQuot (m : ℕ) : AinfQuot p m →+* WInvPQuot p m :=
  Ideal.quotientMap ((kerThetaInvP p) ^ m) (algebraMap (Ainf p (OCp p)) (WInvP p)) (by
    rw [kerThetaInvP_eq_span_xiW p, Ideal.span_singleton_pow, Ideal.span_singleton_pow,
      Ideal.span_singleton_le_iff_mem, Ideal.mem_comap, map_pow, ← xiW_def p]
    exact Ideal.mem_span_singleton_self _)

private lemma ainfQuotToWInvPQuot_injective (m : ℕ) :
    Function.Injective (ainfQuotToWInvPQuot p m) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
  change Ideal.Quotient.mk ((kerThetaInvP p) ^ m) (algebraMap (Ainf p (OCp p)) (WInvP p) a) = 0
    at hx
  rw [Ideal.Quotient.eq_zero_iff_mem, kerThetaInvP_eq_span_xiW p] at hx
  exact Ideal.Quotient.eq_zero_iff_mem.mpr
    (mem_span_xiGen_pow_of_algebraMap_mem_span_xiW_pow p hx)

private lemma exists_ainfQuot_eq_fac_mul (m : ℕ) (x : AcrisZero p) :
    ∃ y : AinfQuot p m, ainfQuotToWInvPQuot p m y =
      (((m - 1)! : ℕ) : WInvPQuot p m) *
        Ideal.Quotient.mk ((kerThetaInvP p) ^ m) (x : WInvP p) := by
  obtain ⟨K, b, hx⟩ := acrisZero_eq_span_dpXi p x
  refine ⟨Ideal.Quotient.mk _ (∑ k ∈ Finset.range (min (K + 1) m),
      ((((m - 1)! / k ! : ℕ) : Ainf p (OCp p)) * b k * xiGen p ^ k)), ?_⟩
  change Ideal.Quotient.mk ((kerThetaInvP p) ^ m) (algebraMap (Ainf p (OCp p)) (WInvP p) _) = _
  have hxW : (x : WInvP p) = ∑ k ∈ Finset.range (K + 1),
      algebraMap (Ainf p (OCp p)) (WInvP p) (b k) * dpXi p k := by
    have h := congrArg (AcrisZero p).val hx
    rw [map_sum] at h
    exact h.trans (Finset.sum_congr rfl fun k _ ↦ by
      rw [map_mul]
      exact congrArg (_ * ·) (acrisZeroDpXi_val p k))
  rw [hxW, map_sum, map_sum, map_sum, Finset.mul_sum]
  have hvan : ∀ k ∈ Finset.range (K + 1), k ∉ Finset.range (min (K + 1) m) →
      (((m - 1)! : ℕ) : WInvPQuot p m) * Ideal.Quotient.mk ((kerThetaInvP p) ^ m)
        (algebraMap (Ainf p (OCp p)) (WInvP p) (b k) * dpXi p k) = 0 := fun k hk hnot ↦ by
    have hkm : m ≤ k := by simp only [Finset.mem_range] at hk hnot; omega
    have h0 : Ideal.Quotient.mk ((kerThetaInvP p) ^ m) (dpXi p k) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr
        (kerThetaInvP_eq_span_xiW p ▸ dpXi_mem_span_xiW_pow p hkm)
    rw [map_mul, h0, mul_zero, mul_zero]
  rw [← Finset.sum_subset (Finset.range_mono (min_le_left _ _)) hvan]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkm : k < m := (Finset.mem_range.mp hk).trans_le (min_le_right _ _)
  have hmul_div : ((m - 1)! / k !) * k ! = (m - 1)! :=
    Nat.div_mul_cancel (Nat.factorial_dvd_factorial (by omega))
  have hterm : algebraMap (Ainf p (OCp p)) (WInvP p)
      ((((m - 1)! / k ! : ℕ) : Ainf p (OCp p)) * b k * xiGen p ^ k) =
      (((m - 1)! : ℕ) : WInvP p) * (algebraMap (Ainf p (OCp p)) (WInvP p) (b k) * dpXi p k) := by
    rw [map_mul, map_mul, map_natCast, map_pow, ← xiW_def p, ← factorial_mul_dpXi p k]
    have hcast : ((((m - 1)! / k ! : ℕ) : WInvP p) * (k ! : WInvP p)) =
        (((m - 1)! : ℕ) : WInvP p) := by
      rw [← Nat.cast_mul, hmul_div]
    linear_combination algebraMap (Ainf p (OCp p)) (WInvP p) (b k) * dpXi p k * hcast
  rw [hterm, map_mul, map_natCast]

private def facMulAcrisZero (m : ℕ) (x : AcrisZero p) : AinfQuot p m :=
  (exists_ainfQuot_eq_fac_mul p m x).choose

private lemma ainfQuotToWInvPQuot_facMul (m : ℕ) (x : AcrisZero p) :
    ainfQuotToWInvPQuot p m (facMulAcrisZero p m x) =
      (((m - 1)! : ℕ) : WInvPQuot p m) *
        Ideal.Quotient.mk ((kerThetaInvP p) ^ m) (x : WInvP p) :=
  (exists_ainfQuot_eq_fac_mul p m x).choose_spec

private lemma facMulAcrisZero_add (m : ℕ) (x y : AcrisZero p) :
    facMulAcrisZero p m (x + y) = facMulAcrisZero p m x + facMulAcrisZero p m y :=
  ainfQuotToWInvPQuot_injective p m (by
    simp only [map_add, ainfQuotToWInvPQuot_facMul, Subalgebra.coe_add, mul_add])

private lemma facMulAcrisZero_sub (m : ℕ) (x y : AcrisZero p) :
    facMulAcrisZero p m (x - y) = facMulAcrisZero p m x - facMulAcrisZero p m y :=
  ainfQuotToWInvPQuot_injective p m (by
    simp only [map_sub, ainfQuotToWInvPQuot_facMul, Subalgebra.coe_sub, mul_sub])

private lemma facMulAcrisZero_pow_p_mul (m k : ℕ) (x : AcrisZero p) :
    facMulAcrisZero p m ((p : AcrisZero p) ^ k * x) =
      (p : Ainf p (OCp p)) ^ k • facMulAcrisZero p m x :=
  ainfQuotToWInvPQuot_injective p m (by
    have hsm : ainfQuotToWInvPQuot p m ((p : Ainf p (OCp p)) ^ k • facMulAcrisZero p m x) =
        (p : WInvPQuot p m) ^ k * ainfQuotToWInvPQuot p m (facMulAcrisZero p m x) := by
      rw [Algebra.smul_def, map_mul]
      have : ainfQuotToWInvPQuot p m (algebraMap (Ainf p (OCp p)) (AinfQuot p m)
          ((p : Ainf p (OCp p)) ^ k)) = (p : WInvPQuot p m) ^ k := by
        rw [map_pow, map_natCast, map_pow, map_natCast]
      rw [this]
    rw [hsm, ainfQuotToWInvPQuot_facMul, ainfQuotToWInvPQuot_facMul, Subalgebra.coe_mul,
      Subalgebra.coe_pow]
    have hcoe : ((p : AcrisZero p) : WInvP p) = (p : WInvP p) :=
      map_natCast (AcrisZero p).val p
    rw [hcoe, map_mul, map_pow, map_natCast]; ring)

private abbrev AcrisZeroCompl (p : ℕ) [Fact p.Prime] : Type :=
  AdicCompletion (Ideal.span {(p : AcrisZero p)}) (AcrisZero p)

private lemma exists_acrisZeroCompl_approx (z : AcrisZeroCompl p) (k : ℕ) :
    ∃ (y : AcrisZero p) (w : AcrisZeroCompl p),
      z = AdicCompletion.of (Ideal.span {(p : AcrisZero p)}) (AcrisZero p) y +
        (p : AcrisZeroCompl p) ^ k * w :=
  exists_adicCompletion_approx (R := AcrisZero p) p z k

private lemma exists_acrisZeroCompl_lim (m : ℕ) (z : AcrisZeroCompl p) :
    ∃ lim : AinfQuot p m, ∀ (k : ℕ) (y : AcrisZero p) (w : AcrisZeroCompl p),
      z = AdicCompletion.of (Ideal.span {(p : AcrisZero p)}) (AcrisZero p) y +
          (p : AcrisZeroCompl p) ^ k * w →
      lim ≡ facMulAcrisZero p m y
        [SMOD Ideal.span {(p : Ainf p (OCp p))} ^ k •
          (⊤ : Submodule (Ainf p (OCp p)) (AinfQuot p m))] := by
  have _ : IsAdicComplete (Ideal.span {(p : Ainf p (OCp p))}) (AinfQuot p m) :=
    isAdicComplete_ainf_quot_xiGen_pow p m
  choose yseq wseq hseq using fun k ↦ exists_acrisZeroCompl_approx p z k
  have hdiff_pk : ∀ {k l : ℕ} {y1 y2 : AcrisZero p} {w1 w2 : AcrisZeroCompl p}, k ≤ l →
      AdicCompletion.of (Ideal.span {(p : AcrisZero p)}) (AcrisZero p) y1 +
          (p : AcrisZeroCompl p) ^ k * w1 =
        AdicCompletion.of (Ideal.span {(p : AcrisZero p)}) (AcrisZero p) y2 +
          (p : AcrisZeroCompl p) ^ l * w2 →
      ∃ d : AcrisZero p, y1 - y2 = (p : AcrisZero p) ^ k * d :=
    fun hkl heq ↦ exists_sub_eq_pow_mul_of_adicCompletion_eq (R := AcrisZero p) hkl heq
  have hcauchy : ∀ {k l : ℕ}, k ≤ l →
      facMulAcrisZero p m (yseq k) ≡ facMulAcrisZero p m (yseq l)
        [SMOD Ideal.span {(p : Ainf p (OCp p))} ^ k •
          (⊤ : Submodule (Ainf p (OCp p)) (AinfQuot p m))] := fun {k l} hkl ↦ by
    obtain ⟨d, hd⟩ := hdiff_pk hkl ((hseq k).symm.trans (hseq l))
    rw [SModEq.sub_mem, ← facMulAcrisZero_sub, hd, facMulAcrisZero_pow_p_mul]
    exact (mem_span_singleton_pow_smul_top_iff (p : Ainf p (OCp p)) k _).mpr ⟨_, rfl⟩
  obtain ⟨lim, hlim⟩ := IsPrecomplete.prec' (I := Ideal.span {(p : Ainf p (OCp p))})
    (fun k ↦ facMulAcrisZero p m (yseq k)) hcauchy
  refine ⟨lim, fun k y w hzw ↦ ?_⟩
  obtain ⟨d, hd⟩ := hdiff_pk (le_refl k) ((hseq k).symm.trans hzw)
  have h1 : facMulAcrisZero p m (yseq k) ≡ facMulAcrisZero p m y
      [SMOD Ideal.span {(p : Ainf p (OCp p))} ^ k •
        (⊤ : Submodule (Ainf p (OCp p)) (AinfQuot p m))] := by
    rw [SModEq.sub_mem, ← facMulAcrisZero_sub, hd, facMulAcrisZero_pow_p_mul]
    exact (mem_span_singleton_pow_smul_top_iff (p : Ainf p (OCp p)) k _).mpr ⟨_, rfl⟩
  exact (hlim k).symm.trans h1

private def acrisZeroComplPhi (m : ℕ) (z : AcrisZeroCompl p) : AinfQuot p m :=
  (exists_acrisZeroCompl_lim p m z).choose

private lemma acrisZeroComplPhi_spec (m : ℕ) (z : AcrisZeroCompl p) {k : ℕ}
    {y : AcrisZero p} {w : AcrisZeroCompl p}
    (h : z = AdicCompletion.of (Ideal.span {(p : AcrisZero p)}) (AcrisZero p) y +
      (p : AcrisZeroCompl p) ^ k * w) :
    acrisZeroComplPhi p m z ≡ facMulAcrisZero p m y
      [SMOD Ideal.span {(p : Ainf p (OCp p))} ^ k •
        (⊤ : Submodule (Ainf p (OCp p)) (AinfQuot p m))] :=
  (exists_acrisZeroCompl_lim p m z).choose_spec k y w h

private lemma acrisZeroComplPhi_of (m : ℕ) (y : AcrisZero p) :
    acrisZeroComplPhi p m (AdicCompletion.of (Ideal.span {(p : AcrisZero p)}) (AcrisZero p) y) =
      facMulAcrisZero p m y := by
  have _ : IsAdicComplete (Ideal.span {(p : Ainf p (OCp p))}) (AinfQuot p m) :=
    isAdicComplete_ainf_quot_xiGen_pow p m
  exact sub_eq_zero.mp (IsHausdorff.haus' (I := Ideal.span {(p : Ainf p (OCp p))}) _ fun k ↦
    SModEq.zero.mpr (SModEq.sub_mem.mp (acrisZeroComplPhi_spec p m _ (w := 0) (by simp))))

private lemma acrisZeroComplPhi_add (m : ℕ) (z1 z2 : AcrisZeroCompl p) :
    acrisZeroComplPhi p m (z1 + z2) = acrisZeroComplPhi p m z1 + acrisZeroComplPhi p m z2 := by
  have _ : IsAdicComplete (Ideal.span {(p : Ainf p (OCp p))}) (AinfQuot p m) :=
    isAdicComplete_ainf_quot_xiGen_pow p m
  refine sub_eq_zero.mp (IsHausdorff.haus' (I := Ideal.span {(p : Ainf p (OCp p))}) _ fun k ↦ ?_)
  obtain ⟨y1, w1, h1⟩ := exists_acrisZeroCompl_approx p z1 k
  obtain ⟨y2, w2, h2⟩ := exists_acrisZeroCompl_approx p z2 k
  have h12 : z1 + z2 = AdicCompletion.of _ _ (y1 + y2) +
      (p : AcrisZeroCompl p) ^ k * (w1 + w2) := by
    rw [map_add, h1, h2]; ring
  have hc1 := acrisZeroComplPhi_spec p m z1 h1
  have hc2 := acrisZeroComplPhi_spec p m z2 h2
  have hc12 := acrisZeroComplPhi_spec p m (z1 + z2) h12
  rw [facMulAcrisZero_add] at hc12
  exact SModEq.zero.mpr (SModEq.sub_mem.mp (hc12.trans (hc1.add hc2).symm))

private lemma acrisZeroComplPhi_mul (m : ℕ) (z1 z2 : AcrisZeroCompl p) :
    (((m - 1)! : ℕ) : AinfQuot p m) * acrisZeroComplPhi p m (z1 * z2) =
      acrisZeroComplPhi p m z1 * acrisZeroComplPhi p m z2 := by
  have _ : IsAdicComplete (Ideal.span {(p : Ainf p (OCp p))}) (AinfQuot p m) :=
    isAdicComplete_ainf_quot_xiGen_pow p m
  refine sub_eq_zero.mp (IsHausdorff.haus' (I := Ideal.span {(p : Ainf p (OCp p))}) _ fun k ↦ ?_)
  obtain ⟨y1, w1, h1⟩ := exists_acrisZeroCompl_approx p z1 k
  obtain ⟨y2, w2, h2⟩ := exists_acrisZeroCompl_approx p z2 k
  have h12 : z1 * z2 = AdicCompletion.of _ _ (y1 * y2) + (p : AcrisZeroCompl p) ^ k *
      (AdicCompletion.of _ _ y1 * w2 + w1 * AdicCompletion.of _ _ y2 +
        (p : AcrisZeroCompl p) ^ k * (w1 * w2)) := by
    have hof : AdicCompletion.of (Ideal.span {(p : AcrisZero p)}) (AcrisZero p) (y1 * y2) =
        AdicCompletion.of _ _ y1 * AdicCompletion.of _ _ y2 :=
      map_mul (algebraMap (AcrisZero p) (AcrisZeroCompl p)) y1 y2
    rw [hof, h1, h2]; ring
  have hc1 := acrisZeroComplPhi_spec p m z1 h1
  have hc2 := acrisZeroComplPhi_spec p m z2 h2
  have hc12 := acrisZeroComplPhi_spec p m (z1 * z2) h12
  have hfac_mul : (((m - 1)! : ℕ) : AinfQuot p m) * facMulAcrisZero p m (y1 * y2) =
      facMulAcrisZero p m y1 * facMulAcrisZero p m y2 :=
    ainfQuotToWInvPQuot_injective p m (by
      simp only [map_mul, map_natCast, ainfQuotToWInvPQuot_facMul, Subalgebra.coe_mul]; ring)
  have hmul_mod : ∀ {a b c d : AinfQuot p m},
      a ≡ b [SMOD Ideal.span {(p : Ainf p (OCp p))} ^ k •
        (⊤ : Submodule (Ainf p (OCp p)) (AinfQuot p m))] →
      c ≡ d [SMOD Ideal.span {(p : Ainf p (OCp p))} ^ k •
        (⊤ : Submodule (Ainf p (OCp p)) (AinfQuot p m))] →
      a * c ≡ b * d [SMOD Ideal.span {(p : Ainf p (OCp p))} ^ k •
        (⊤ : Submodule (Ainf p (OCp p)) (AinfQuot p m))] := fun {a b c d} hab hcd ↦ by
    obtain ⟨u, hu⟩ := (mem_span_singleton_pow_smul_top_iff (p : Ainf p (OCp p)) k _).mp
      (SModEq.sub_mem.mp hab)
    obtain ⟨v, hv⟩ := (mem_span_singleton_pow_smul_top_iff (p : Ainf p (OCp p)) k _).mp
      (SModEq.sub_mem.mp hcd)
    rw [SModEq.sub_mem]
    refine (mem_span_singleton_pow_smul_top_iff (p : Ainf p (OCp p)) k _).mpr ⟨u * c + b * v, ?_⟩
    rw [smul_add, ← smul_mul_assoc, ← mul_smul_comm, hu, hv]; ring
  have hL := hmul_mod (SModEq.refl ((((m - 1)! : ℕ) : AinfQuot p m))) hc12
  rw [hfac_mul] at hL
  exact SModEq.zero.mpr (SModEq.sub_mem.mp (hL.trans (hmul_mod hc1 hc2).symm))

private lemma acrisZeroComplPhi_pow_p_mul (m k : ℕ) (z : AcrisZeroCompl p) :
    acrisZeroComplPhi p m ((p : AcrisZeroCompl p) ^ k * z) =
      (p : Ainf p (OCp p)) ^ k • acrisZeroComplPhi p m z := by
  have _ : IsAdicComplete (Ideal.span {(p : Ainf p (OCp p))}) (AinfQuot p m) :=
    isAdicComplete_ainf_quot_xiGen_pow p m
  refine sub_eq_zero.mp (IsHausdorff.haus' (I := Ideal.span {(p : Ainf p (OCp p))}) _ fun l ↦ ?_)
  obtain ⟨y, w, h⟩ := exists_acrisZeroCompl_approx p z l
  have h1 : (p : AcrisZeroCompl p) ^ k * z =
      AdicCompletion.of _ _ ((p : AcrisZero p) ^ k * y) +
        (p : AcrisZeroCompl p) ^ l * ((p : AcrisZeroCompl p) ^ k * w) := by
    rw [adicCompletion_of_natCast_pow_mul (R := AcrisZero p) p k y, h]; ring
  have hc1 := acrisZeroComplPhi_spec p m _ h1
  have hc := acrisZeroComplPhi_spec p m z h
  rw [facMulAcrisZero_pow_p_mul] at hc1
  exact SModEq.zero.mpr (SModEq.sub_mem.mp (hc1.trans (hc.smul ((p : Ainf p (OCp p)) ^ k)).symm))

private lemma isUnit_fac_wInvPQuot (m : ℕ) : IsUnit ((((m - 1)! : ℕ) : WInvPQuot p m)) := by
  have hne : (((m - 1)! : ℕ) : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (m - 1))
  have hu : IsUnit ((((m - 1)! : ℕ) : WInvP p)) := by
    simpa [padicToWInvP_natCast] using (IsUnit.mk0 _ hne).map (padicToWInvP p)
  simpa using hu.map (Ideal.Quotient.mk ((kerThetaInvP p) ^ m))

private def acrisZeroComplPsi (m : ℕ) : AcrisZeroCompl p →+* WInvPQuot p m where
  toFun z := ((isUnit_fac_wInvPQuot p m).unit⁻¹ : (WInvPQuot p m)ˣ) *
    ainfQuotToWInvPQuot p m (acrisZeroComplPhi p m z)
  map_one' := by
    have h1 : (1 : AcrisZeroCompl p) = AdicCompletion.of _ _ (1 : AcrisZero p) :=
      (map_one (algebraMap (AcrisZero p) (AcrisZeroCompl p))).symm
    rw [h1, acrisZeroComplPhi_of, ainfQuotToWInvPQuot_facMul]
    change ((isUnit_fac_wInvPQuot p m).unit⁻¹ : (WInvPQuot p m)ˣ) *
      ((((m - 1)! : ℕ) : WInvPQuot p m) * 1) = 1
    rw [mul_one, (isUnit_fac_wInvPQuot p m).val_inv_mul]
  map_zero' := by
    have h0 : (0 : AcrisZeroCompl p) = AdicCompletion.of _ _ (0 : AcrisZero p) :=
      (map_zero (algebraMap (AcrisZero p) (AcrisZeroCompl p))).symm
    rw [h0, acrisZeroComplPhi_of, ainfQuotToWInvPQuot_facMul]
    simp
  map_add' x y := by rw [acrisZeroComplPhi_add, map_add, mul_add]
  map_mul' x y := by
    have hu := isUnit_fac_wInvPQuot p m
    have hmul := congrArg (ainfQuotToWInvPQuot p m) (acrisZeroComplPhi_mul p m x y)
    rw [map_mul, map_natCast, map_mul] at hmul
    apply (hu.pow 2).mul_right_inj.mp
    have h1 : ((((m - 1)! : ℕ) : WInvPQuot p m) ^ 2) *
        (((hu.unit⁻¹ : (WInvPQuot p m)ˣ) : WInvPQuot p m) *
          ainfQuotToWInvPQuot p m (acrisZeroComplPhi p m (x * y))) =
        ((((m - 1)! : ℕ) : WInvPQuot p m) * (hu.unit⁻¹ : (WInvPQuot p m)ˣ)) *
          ((((m - 1)! : ℕ) : WInvPQuot p m) *
            ainfQuotToWInvPQuot p m (acrisZeroComplPhi p m (x * y))) := by ring
    have h2 : ((((m - 1)! : ℕ) : WInvPQuot p m) ^ 2) *
        ((((hu.unit⁻¹ : (WInvPQuot p m)ˣ) : WInvPQuot p m) *
            ainfQuotToWInvPQuot p m (acrisZeroComplPhi p m x)) *
          (((hu.unit⁻¹ : (WInvPQuot p m)ˣ) : WInvPQuot p m) *
            ainfQuotToWInvPQuot p m (acrisZeroComplPhi p m y))) =
        ((((m - 1)! : ℕ) : WInvPQuot p m) * (hu.unit⁻¹ : (WInvPQuot p m)ˣ)) ^ 2 *
          (ainfQuotToWInvPQuot p m (acrisZeroComplPhi p m x) *
            ainfQuotToWInvPQuot p m (acrisZeroComplPhi p m y)) := by ring
    rw [h1, h2, hu.mul_val_inv, one_mul, one_pow, one_mul, hmul]

private lemma acrisZeroComplPsi_of (m : ℕ) (x : AcrisZero p) :
    acrisZeroComplPsi p m (AdicCompletion.of (Ideal.span {(p : AcrisZero p)}) (AcrisZero p) x) =
      Ideal.Quotient.mk ((kerThetaInvP p) ^ m) (x : WInvP p) := by
  change ((isUnit_fac_wInvPQuot p m).unit⁻¹ : (WInvPQuot p m)ˣ) *
    ainfQuotToWInvPQuot p m (acrisZeroComplPhi p m _) = _
  rw [acrisZeroComplPhi_of, ainfQuotToWInvPQuot_facMul, ← mul_assoc,
    (isUnit_fac_wInvPQuot p m).val_inv_mul, one_mul]

private lemma acrisZeroComplPsi_compat {m n : ℕ} (hmn : m ≤ n) :
    (Ideal.Quotient.factorPow (kerThetaInvP p) hmn).comp (acrisZeroComplPsi p n) =
      acrisZeroComplPsi p m := by
  ext z
  have _ : IsAdicComplete (Ideal.span {(p : Ainf p (OCp p))}) (AinfQuot p m) :=
    isAdicComplete_ainf_quot_xiGen_pow p m
  let facA : AinfQuot p n →+* AinfQuot p m :=
    Ideal.Quotient.factorPow (Ideal.span {xiGen p}) hmn
  have hdvd : (m - 1)! ∣ (n - 1)! := Nat.factorial_dvd_factorial (Nat.sub_le_sub_right hmn 1)
  let qNat : ℕ := (n - 1)! / (m - 1)!
  have hq_eq : qNat * (m - 1)! = (n - 1)! := Nat.div_mul_cancel hdvd
  have hphi_eq : facA (acrisZeroComplPhi p n z) =
      (qNat : AinfQuot p m) * acrisZeroComplPhi p m z := by
    refine sub_eq_zero.mp
      (IsHausdorff.haus' (I := Ideal.span {(p : Ainf p (OCp p))}) _ fun k ↦ ?_)
    obtain ⟨y, w, h⟩ := exists_acrisZeroCompl_approx p z k
    have hcn := acrisZeroComplPhi_spec p n z h
    have hcm := acrisZeroComplPhi_spec p m z h
    have hfac_y : facA (facMulAcrisZero p n y) = (qNat : AinfQuot p m) * facMulAcrisZero p m y :=
      ainfQuotToWInvPQuot_injective p m (by
        have hcomm : ∀ t : AinfQuot p n, ainfQuotToWInvPQuot p m (facA t) =
            Ideal.Quotient.factorPow (kerThetaInvP p) hmn
              (ainfQuotToWInvPQuot p n t) := fun t ↦ by
          obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective t; rfl
        rw [hcomm, ainfQuotToWInvPQuot_facMul, map_mul, map_natCast, map_mul, map_natCast,
          ainfQuotToWInvPQuot_facMul, ← mul_assoc]
        have hcast : (qNat : WInvPQuot p m) * (((m - 1)! : ℕ) : WInvPQuot p m) =
            (((n - 1)! : ℕ) : WInvPQuot p m) := by rw [← Nat.cast_mul, hq_eq]
        rw [hcast]; rfl)
    have hfac_mod : facA (acrisZeroComplPhi p n z) ≡ facA (facMulAcrisZero p n y)
        [SMOD Ideal.span {(p : Ainf p (OCp p))} ^ k •
          (⊤ : Submodule (Ainf p (OCp p)) (AinfQuot p m))] := by
      obtain ⟨u, hu⟩ := (mem_span_singleton_pow_smul_top_iff (p : Ainf p (OCp p)) k _).mp
        (SModEq.sub_mem.mp hcn)
      rw [SModEq.sub_mem]
      refine (mem_span_singleton_pow_smul_top_iff (p : Ainf p (OCp p)) k _).mpr ⟨facA u, ?_⟩
      have hsm : (p : Ainf p (OCp p)) ^ k • facA u = facA ((p : Ainf p (OCp p)) ^ k • u) := by
        obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective u
        change Ideal.Quotient.mk _ ((p : Ainf p (OCp p)) ^ k * a) = _
        rw [map_mul, map_pow, map_natCast]; rfl
      rw [hsm, hu, map_sub]
    have hq_mod : (qNat : AinfQuot p m) * acrisZeroComplPhi p m z ≡
        (qNat : AinfQuot p m) * facMulAcrisZero p m y
        [SMOD Ideal.span {(p : Ainf p (OCp p))} ^ k •
          (⊤ : Submodule (Ainf p (OCp p)) (AinfQuot p m))] := by
      obtain ⟨u, hu⟩ := (mem_span_singleton_pow_smul_top_iff (p : Ainf p (OCp p)) k _).mp
        (SModEq.sub_mem.mp hcm)
      rw [SModEq.sub_mem]
      refine (mem_span_singleton_pow_smul_top_iff (p : Ainf p (OCp p)) k _).mpr
        ⟨(qNat : AinfQuot p m) * u, ?_⟩
      rw [← mul_smul_comm, hu, mul_sub]
    rw [hfac_y] at hfac_mod
    exact SModEq.zero.mpr (SModEq.sub_mem.mp (hfac_mod.trans hq_mod.symm))
  have hcomm : ∀ t : AinfQuot p n, ainfQuotToWInvPQuot p m (facA t) =
      Ideal.Quotient.factorPow (kerThetaInvP p) hmn (ainfQuotToWInvPQuot p n t) := fun t ↦ by
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective t; rfl
  have hu_n := isUnit_fac_wInvPQuot p n
  have hu_m := isUnit_fac_wInvPQuot p m
  have hu_fac : IsUnit ((((n - 1)! : ℕ) : WInvPQuot p m)) := by
    simpa using hu_n.map (Ideal.Quotient.factorPow (kerThetaInvP p) hmn)
  apply hu_fac.mul_right_inj.mp
  simp only [RingHom.comp_apply, acrisZeroComplPsi, RingHom.coe_mk, MonoidHom.coe_mk,
    OneHom.coe_mk, map_mul]
  have hL : ((((n - 1)! : ℕ) : WInvPQuot p m)) *
      (Ideal.Quotient.factorPow (kerThetaInvP p) hmn (hu_n.unit⁻¹ : (WInvPQuot p n)ˣ) *
        Ideal.Quotient.factorPow (kerThetaInvP p) hmn
          (ainfQuotToWInvPQuot p n (acrisZeroComplPhi p n z))) =
      Ideal.Quotient.factorPow (kerThetaInvP p) hmn
        (ainfQuotToWInvPQuot p n (acrisZeroComplPhi p n z)) := by
    rw [← mul_assoc]
    have h1 := congrArg (Ideal.Quotient.factorPow (kerThetaInvP p) hmn) hu_n.mul_val_inv
    rw [map_mul, map_natCast, map_one] at h1
    rw [h1, one_mul]
  rw [hL, ← hcomm, hphi_eq, map_mul, map_natCast]
  have hcast : ((((n - 1)! : ℕ) : WInvPQuot p m)) =
      (qNat : WInvPQuot p m) * ((((m - 1)! : ℕ) : WInvPQuot p m)) := by
    rw [← Nat.cast_mul, hq_eq]
  rw [hcast, mul_assoc, ← mul_assoc ((((m - 1)! : ℕ) : WInvPQuot p m)), hu_m.mul_val_inv, one_mul]

private def acrisZeroComplToBdRPlus : AcrisZeroCompl p →+* BdRPlus p :=
  AdicCompletion.liftRingHom (kerThetaInvP p) (acrisZeroComplPsi p)
    (fun hmn ↦ acrisZeroComplPsi_compat p hmn)

private lemma acrisZeroComplToBdRPlus_evalₐ (m : ℕ) (z : AcrisZeroCompl p) :
    AdicCompletion.evalₐ (kerThetaInvP p) m (acrisZeroComplToBdRPlus p z) =
      acrisZeroComplPsi p m z :=
  AdicCompletion.evalₐ_liftRingHom (kerThetaInvP p) (acrisZeroComplPsi p)
    (fun hmn ↦ acrisZeroComplPsi_compat p hmn) m z

private lemma acrisZeroComplToBdRPlus_of (x : AcrisZero p) :
    acrisZeroComplToBdRPlus p (AdicCompletion.of (Ideal.span {(p : AcrisZero p)}) (AcrisZero p) x) =
      AdicCompletion.of (kerThetaInvP p) (WInvP p) (x : WInvP p) :=
  AdicCompletion.ext_evalₐ (I := kerThetaInvP p) fun m ↦ by
    rw [acrisZeroComplToBdRPlus_evalₐ, AdicCompletion.evalₐ_of, acrisZeroComplPsi_of]

private lemma acrisZeroComplPsi_mem_range (m : ℕ) (w : AcrisZeroCompl p) :
    ∃ u : AcrisZero p, acrisZeroComplPsi p m w =
      Ideal.Quotient.mk ((kerThetaInvP p) ^ m) (u : WInvP p) := by
  let d : ℕ := (m - 1)!
  let N : ℕ := multiplicity p d
  have hfin : FiniteMultiplicity p d :=
    Nat.finiteMultiplicity_iff.mpr ⟨hp.out.ne_one, Nat.factorial_pos (m - 1)⟩
  rcases pow_multiplicity_dvd p d with ⟨uNat, huNat⟩
  have hu_ndvd : ¬ p ∣ uNat := fun ⟨v, hv⟩ ↦ by
    have hle := hfin.le_multiplicity_of_pow_dvd (k := N + 1) ⟨v, by rw [huNat, hv, pow_succ]; ring⟩
    omega
  obtain ⟨uUnit, huUnit⟩ := natCast_unit_in_ainf_of_not_dvd p hu_ndvd
  obtain ⟨y, w', hw⟩ := exists_acrisZeroCompl_approx p w N
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (acrisZeroComplPhi p m w')
  refine ⟨y + algebraMap (Ainf p (OCp p)) (AcrisZero p) ((uUnit⁻¹ : (Ainf p (OCp p))ˣ) * a), ?_⟩
  have hpsi : acrisZeroComplPsi p m w = Ideal.Quotient.mk ((kerThetaInvP p) ^ m) (y : WInvP p) +
      (p : WInvPQuot p m) ^ N * acrisZeroComplPsi p m w' := by
    rw [hw, ringHom_map_add_natCast_pow_mul (acrisZeroComplPsi p m), acrisZeroComplPsi_of]
  rw [hpsi]
  apply (isUnit_fac_wInvPQuot p m).mul_right_inj.mp
  rw [mul_add, ← mul_assoc, mul_comm ((((m - 1)! : ℕ) : WInvPQuot p m)) ((p : WInvPQuot p m) ^ N),
    mul_assoc]
  change _ + (p : WInvPQuot p m) ^ N *
    (((((m - 1)! : ℕ) : WInvPQuot p m)) *
      (((isUnit_fac_wInvPQuot p m).unit⁻¹ : (WInvPQuot p m)ˣ) *
        ainfQuotToWInvPQuot p m (acrisZeroComplPhi p m w'))) = _
  rw [← mul_assoc ((((m - 1)! : ℕ) : WInvPQuot p m)), (isUnit_fac_wInvPQuot p m).mul_val_inv,
    one_mul, ← ha]
  change _ + (p : WInvPQuot p m) ^ N *
      Ideal.Quotient.mk ((kerThetaInvP p) ^ m) (algebraMap (Ainf p (OCp p)) (WInvP p) a) =
    ((((m - 1)! : ℕ) : WInvPQuot p m)) *
      Ideal.Quotient.mk ((kerThetaInvP p) ^ m)
        ((y : WInvP p) + algebraMap (Ainf p (OCp p)) (WInvP p) ((uUnit⁻¹ : (Ainf p (OCp p))ˣ) * a))
  rw [map_add, mul_add]
  congr 1
  have hd_cast : ((((m - 1)! : ℕ) : WInvPQuot p m)) =
      (p : WInvPQuot p m) ^ N * (uNat : WInvPQuot p m) := by
    rw [← Nat.cast_pow, ← Nat.cast_mul]; exact congrArg Nat.cast huNat
  rw [hd_cast, mul_assoc]
  congr 1
  have hu_inv : (uNat : WInvP p) *
      algebraMap (Ainf p (OCp p)) (WInvP p) (uUnit⁻¹ : (Ainf p (OCp p))ˣ) = 1 := by
    rw [← map_natCast (algebraMap (Ainf p (OCp p)) (WInvP p)) uNat, ← huUnit, ← map_mul,
      Units.mul_inv, map_one]
  have hu_q : (uNat : WInvPQuot p m) *
      Ideal.Quotient.mk ((kerThetaInvP p) ^ m)
        (algebraMap (Ainf p (OCp p)) (WInvP p) ((uUnit⁻¹ : (Ainf p (OCp p))ˣ) * a)) =
      Ideal.Quotient.mk ((kerThetaInvP p) ^ m) (algebraMap (Ainf p (OCp p)) (WInvP p) a) :=
    quotient_mk_natCast_mul_map_mul (algebraMap (Ainf p (OCp p)) (WInvP p)) ((kerThetaInvP p) ^ m)
      uNat (uUnit⁻¹ : (Ainf p (OCp p))ˣ) a hu_inv
  exact hu_q.symm

private lemma acrisZeroComplToBdRPlus_ker_dvd_p (x : AcrisZeroCompl p)
    (hx : acrisZeroComplToBdRPlus p x = 0) :
    ∃ x' : AcrisZeroCompl p, x = (p : AcrisZeroCompl p) * x' := by
  obtain ⟨y, w, hxw⟩ := exists_acrisZeroCompl_approx p x 1
  have hy_cond : ∀ m : ℕ, ∃ u : AcrisZero p, (y : WInvP p) - (p : WInvP p) * (u : WInvP p) ∈
      Ideal.span {xiW p} ^ m := fun m ↦ by
    obtain ⟨u, hu⟩ := acrisZeroComplPsi_mem_range p m (-w)
    refine ⟨u, ?_⟩
    have h0 : acrisZeroComplPsi p m x = 0 := by
      rw [← acrisZeroComplToBdRPlus_evalₐ p m x, hx]
      exact map_zero (AdicCompletion.evalₐ (kerThetaInvP p) m)
    rw [hxw, ringHom_map_add_natCast_pow_mul (acrisZeroComplPsi p m), pow_one,
      acrisZeroComplPsi_of] at h0
    have hneg : acrisZeroComplPsi p m (-w) = -acrisZeroComplPsi p m w :=
      RingHom.map_neg (acrisZeroComplPsi p m) w
    have hq0 : Ideal.Quotient.mk ((kerThetaInvP p) ^ m)
        ((y : WInvP p) - (p : WInvP p) * (u : WInvP p)) = 0 := by
      rw [quotient_mk_sub_natCast_mul, ← hu, hneg]
      exact sub_neg_mul_eq_zero h0
    rwa [Ideal.Quotient.eq_zero_iff_mem, kerThetaInvP_eq_span_xiW p] at hq0
  obtain ⟨u, rfl⟩ := acrisZero_mem_p_of_forall_mod_xiPow p hy_cond
  refine ⟨AdicCompletion.of (Ideal.span {(p : AcrisZero p)}) (AcrisZero p) u + w, ?_⟩
  exact pow_one_mul_add_eq p hxw (adicCompletion_of_natCast_mul (R := AcrisZero p) p u)

private lemma acrisZeroComplToBdRPlus_injective :
    Function.Injective (acrisZeroComplToBdRPlus p) := by
  have hp_u : IsUnit (p : BdRPlus p) := by
    have h1 := (IsUnit.mk0 (p : ℚ_[p])
      (Nat.cast_ne_zero.mpr hp.out.ne_zero)).map (padicToBdRPlus p)
    rwa [map_natCast] at h1
  exact adicCompletion_injective_of_dvd_step p (acrisZeroComplToBdRPlus p) hp_u
    (acrisZeroComplToBdRPlus_ker_dvd_p p)

private lemma acrisToBdRPlus_comm (z : ℤ_[p]) :
    acrisZeroComplToBdRPlus p
        (AdicCompletion.of (Ideal.span {(p : AcrisZero p)}) (AcrisZero p)
          (algebraMap ℤ_[p] (AcrisZero p) z)) =
      algebraMap ℤ_[p] (BdRPlus p) z := by
  rw [acrisZeroComplToBdRPlus_of]
  change AdicCompletion.of (kerThetaInvP p) (WInvP p)
      (algebraMap (Ainf p (OCp p)) (WInvP p) (padicIntToAinf p (OCp p) z)) =
    padicToBdRPlus p (algebraMap ℤ_[p] ℚ_[p] z)
  rw [← padicToWInvP_padicInt p z, padicToBdRPlus_apply]

private def acrisToBdRPlusPack :=
  adicCompletionCompAlgHom_pack (R := ℤ_[p]) p
    ((acrisAlgEquivAcrisZero p).restrictScalars ℤ_[p])
    (acrisZeroComplToBdRPlus p) (acrisToBdRPlus_comm p) (acrisZeroComplToBdRPlus_injective p)

/-- Canonical $\mathbb{Z}_p$-algebra homomorphism `Acris p (OCp p) →ₐ[ℤ_[p]] BdRPlus p`. -/
def acrisToBdRPlus : Acris p (OCp p) →ₐ[ℤ_[p]] BdRPlus p :=
  (acrisToBdRPlusPack p).1

theorem acrisToBdRPlus_injective : Function.Injective (acrisToBdRPlus p) :=
  (acrisToBdRPlusPack p).2.1

private lemma bcrisPlusToBdRPlus_hp : IsUnit (acrisToBdRPlus p (p : Acris p (OCp p))) := by
  rw [map_natCast]
  have h1 := (IsUnit.mk0 (p : ℚ_[p])
    (Nat.cast_ne_zero.mpr hp.out.ne_zero)).map (padicToBdRPlus p)
  rwa [map_natCast] at h1

private def bcrisPlusToBdRPlusPack :=
  localizationAwayLiftAlgHom_pack p (acrisToBdRPlus p) (bcrisPlusToBdRPlus_hp p)
    (acrisToBdRPlus_injective p)

/-- Canonical $\mathbb{Z}_p$-algebra homomorphism `BcrisPlus p (OCp p) →ₐ[ℤ_[p]] BdRPlus p`. -/
def bcrisPlusToBdRPlus : BcrisPlus p (OCp p) →ₐ[ℤ_[p]] BdRPlus p :=
  (bcrisPlusToBdRPlusPack p).1

theorem bcrisPlusToBdRPlus_injective : Function.Injective (bcrisPlusToBdRPlus p) :=
  (bcrisPlusToBdRPlusPack p).2.1

private lemma acrisZero_gal_of (g : Field.absoluteGaloisGroup ℚ_[p]) (y : AcrisAlg p (OCp p)) :
    (AdicCompletion.of (kerThetaInvP p) (WInvP p)
        (((acrisAlgEquivAcrisZero p
          (_root_.Iwasawa.liftAinfToAcrisAlg p (OCp p) (_root_.Iwasawa.ainfGalAlgHom p (OCp p) g)
            (_root_.Iwasawa.map_ainfThetaPlusPIdeal_gal p (OCp p) g) y)) : AcrisZero p) :
          WInvP p) : BdRPlus p) =
      bdrPlusGalHom p g (AdicCompletion.of (kerThetaInvP p) (WInvP p)
        (((acrisAlgEquivAcrisZero p y) : AcrisZero p) : WInvP p)) := by
  classical
  let E := DPEnvelope (PadicInt.dividedPowers p) (ainfThetaPlusPIdeal p (OCp p))
  let gAinf : Ainf p (OCp p) →ₐ[ℤ_[p]] Ainf p (OCp p) := _root_.Iwasawa.ainfGalAlgHom p (OCp p) g
  let gAcrisAlg : E →ₐ[ℤ_[p]] E :=
    _root_.Iwasawa.liftAinfToAcrisAlg p (OCp p) gAinf
      (_root_.Iwasawa.map_ainfThetaPlusPIdeal_gal p (OCp p) g)
  let : Algebra ℚ (BdRPlus p) := ((padicToBdRPlus p).comp (algebraMap ℚ ℚ_[p])).toAlgebra
  let hTop := DividedPowers.RatAlgebra.dividedPowers (⊤ : Ideal (BdRPlus p))
  let fA : E →ₐ[ℤ_[p]] BdRPlus p :=
    adicCompletionCompOfAlgHom (R := ℤ_[p]) p
      ((acrisAlgEquivAcrisZero p).restrictScalars ℤ_[p])
      (acrisZeroComplToBdRPlus p) (acrisToBdRPlus_comm p)
  have hfA_eq : ∀ u : E,
      fA u = AdicCompletion.of (kerThetaInvP p) (WInvP p)
        (((acrisAlgEquivAcrisZero p u) : AcrisZero p) : WInvP p) := fun u ↦ by
    change acrisZeroComplToBdRPlus p
      (AdicCompletion.of (Ideal.span {(p : AcrisZero p)}) (AcrisZero p)
        (acrisAlgEquivAcrisZero p u)) = _
    exact acrisZeroComplToBdRPlus_of p _
  have hRatDP : ∀ {A₀ : Type} [CommRing A₀] {I₀ : Ideal A₀} (hI₀ : DividedPowers I₀)
      (f : A₀ →+* BdRPlus p), hI₀.IsDPMorphism hTop f := fun {A₀} _ {I₀} hI₀ f ↦ by
    rw [DividedPowers.isDPMorphism_iff]
    refine ⟨le_top, fun n _ a ha ↦ ?_⟩
    rw [DividedPowers.RatAlgebra.dpow_apply]
    simp only [Submodule.mem_top, ↓reduceIte]
    have hmap := congrArg f (hI₀.factorial_mul_dpow_eq_pow ha (n := n))
    rw [map_mul, map_natCast, map_pow] at hmap
    have hunit : IsUnit (n ! : BdRPlus p) := by
      simpa using (IsUnit.mk0 (n ! : ℚ_[p])
        (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))).map (padicToBdRPlus p)
    rw [Ring.inverse_of_isUnit hunit]
    exact hunit.mul_left_cancel (by rw [← mul_assoc, hunit.mul_val_inv, one_mul, hmap])
  let hg_alg : BdRPlus p →ₐ[ℤ_[p]] BdRPlus p :=
    { bdrPlusGalHom p g with
      commutes' := fun z ↦ by
        change g • algebraMap ℚ_[p] (BdRPlus p) (algebraMap ℤ_[p] ℚ_[p] z) = _
        have h := smul_comm g (algebraMap ℤ_[p] ℚ_[p] z) (1 : BdRPlus p)
        rw [Algebra.smul_def, mul_one, smul_one, Algebra.smul_def, mul_one] at h; exact h }
  let baseMap : Ainf p (OCp p) →ₐ[ℤ_[p]] BdRPlus p :=
    (hg_alg.comp fA).comp (IsScalarTower.toAlgHom ℤ_[p] (Ainf p (OCp p)) E)
  have h1 : fA.comp gAcrisAlg =
      DPEnvelope.lift (hI := PadicInt.dividedPowers p) (J := ainfThetaPlusPIdeal p (OCp p))
        hTop (hRatDP (PadicInt.dividedPowers p) _) baseMap le_top :=
    DPEnvelope.lift_unique (hI := PadicInt.dividedPowers p) (J := ainfThetaPlusPIdeal p (OCp p))
      hTop (hRatDP (PadicInt.dividedPowers p) _) baseMap le_top (f := fA.comp gAcrisAlg)
      (hRatDP _ _) fun a ↦ by
        simp only [AlgHom.comp_apply, baseMap, IsScalarTower.toAlgHom_apply]
        have hg_app : gAcrisAlg (algebraMap (Ainf p (OCp p)) E a) =
            algebraMap (Ainf p (OCp p)) E (gAinf a) :=
          DPEnvelope.lift_algebraMap (hI := PadicInt.dividedPowers p)
            (J := ainfThetaPlusPIdeal p (OCp p)) _ _ _ _ a
        rw [hg_app, hfA_eq, hfA_eq]
        have hc1 : acrisAlgEquivAcrisZero p (algebraMap (Ainf p (OCp p)) E (gAinf a)) =
            algebraMap (Ainf p (OCp p)) (AcrisZero p) (gAinf a) :=
          (acrisAlgEquivAcrisZero p).commutes (gAinf a)
        have hc2 : acrisAlgEquivAcrisZero p (algebraMap (Ainf p (OCp p)) E a) =
            algebraMap (Ainf p (OCp p)) (AcrisZero p) a :=
          (acrisAlgEquivAcrisZero p).commutes a
        rw [hc1, hc2]
        change AdicCompletion.of _ _ (algebraMap _ _ (gAinf a)) =
          bdrPlusGalHom p g (AdicCompletion.of _ _ (algebraMap _ _ a))
        rw [bdrPlusGalHom_of, wInvPGalHom_algebraMap]; rfl
  have h2 : hg_alg.comp fA =
      DPEnvelope.lift (hI := PadicInt.dividedPowers p) (J := ainfThetaPlusPIdeal p (OCp p))
        hTop (hRatDP (PadicInt.dividedPowers p) _) baseMap le_top :=
    DPEnvelope.lift_unique (hI := PadicInt.dividedPowers p) (J := ainfThetaPlusPIdeal p (OCp p))
      hTop (hRatDP (PadicInt.dividedPowers p) _) baseMap le_top (f := hg_alg.comp fA)
      (hRatDP _ _) fun _ ↦ rfl
  exact (hfA_eq (gAcrisAlg y)).symm.trans
    ((AlgHom.congr_fun (h1.trans h2.symm) y).trans (congrArg (bdrPlusGalHom p g) (hfA_eq y)))

private lemma acrisZero_gal_of_evalₐ (g : Field.absoluteGaloisGroup ℚ_[p]) (m : ℕ)
    (y : AcrisAlg p (OCp p)) :
    Ideal.Quotient.mk ((kerThetaInvP p) ^ m)
        (((acrisAlgEquivAcrisZero p
          (_root_.Iwasawa.liftAinfToAcrisAlg p (OCp p) (_root_.Iwasawa.ainfGalAlgHom p (OCp p) g)
            (_root_.Iwasawa.map_ainfThetaPlusPIdeal_gal p (OCp p) g) y)) : AcrisZero p) :
          WInvP p) =
      Ideal.quotientMap ((kerThetaInvP p) ^ m) (wInvPGalHom p g)
        ((Ideal.pow_right_mono (kerThetaInvP_le_comap_wInvPGalHom p g) m).trans
          (Ideal.le_comap_pow _ m))
        (Ideal.Quotient.mk ((kerThetaInvP p) ^ m)
          (((acrisAlgEquivAcrisZero p y) : AcrisZero p) : WInvP p)) := by
  have h1 := congrArg (AdicCompletion.evalₐ (kerThetaInvP p) m) (acrisZero_gal_of p g y)
  have h2 := congrArg (AdicCompletion.evalₐ (kerThetaInvP p) m)
    (bdrPlusGalHom_of p g (((acrisAlgEquivAcrisZero p y) : AcrisZero p) : WInvP p))
  have h3 := h1.trans h2
  rw [AdicCompletion.evalₐ_of, AdicCompletion.evalₐ_of] at h3
  exact h3

private def ainfQuotGalHom (g : Field.absoluteGaloisGroup ℚ_[p]) (m : ℕ) :
    AinfQuot p m →+* AinfQuot p m :=
  Ideal.quotientMap (Ideal.span {xiGen p} ^ m)
    (ainfGaloisEquiv p (Field.absoluteGaloisGroup ℚ_[p]) (OCp p) g :
      Ainf p (OCp p) →+* Ainf p (OCp p)) (by
      have hgxi : ainfGaloisEquiv p (Field.absoluteGaloisGroup ℚ_[p]) (OCp p) g (xiGen p) ∈
          Ideal.span {xiGen p} := by
        rw [← ker_fontaineTheta_eq_span_xiGen p, RingHom.mem_ker, fontaineTheta_ainfGaloisEquiv,
          RingHom.mem_ker.mp (ker_fontaineTheta_eq_span_xiGen p ▸ Ideal.mem_span_singleton_self _),
          smul_zero]
      rw [Ideal.span_singleton_pow, Ideal.span_singleton_le_iff_mem, Ideal.mem_comap, map_pow,
        ← Ideal.span_singleton_pow]
      exact Ideal.pow_mem_pow hgxi m)

private lemma ainfQuotToWInvPQuot_gal (g : Field.absoluteGaloisGroup ℚ_[p]) (m : ℕ)
    (t : AinfQuot p m) :
    ainfQuotToWInvPQuot p m (ainfQuotGalHom p g m t) =
      Ideal.quotientMap ((kerThetaInvP p) ^ m) (wInvPGalHom p g)
        ((Ideal.pow_right_mono (kerThetaInvP_le_comap_wInvPGalHom p g) m).trans
          (Ideal.le_comap_pow _ m)) (ainfQuotToWInvPQuot p m t) := by
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective t
  change Ideal.Quotient.mk _ (algebraMap _ _ _) = Ideal.Quotient.mk _ (wInvPGalHom p g _)
  rw [wInvPGalHom_algebraMap]; rfl

private def acrisZeroGalHom (g : Field.absoluteGaloisGroup ℚ_[p]) : AcrisZero p →+* AcrisZero p :=
  ((((acrisAlgEquivAcrisZero p).restrictScalars ℤ_[p]).toRingEquiv.toRingHom.comp
    (_root_.Iwasawa.liftAinfToAcrisAlg p (OCp p) (_root_.Iwasawa.ainfGalAlgHom p (OCp p) g)
      (_root_.Iwasawa.map_ainfThetaPlusPIdeal_gal p (OCp p) g)).toRingHom).comp
    ((acrisAlgEquivAcrisZero p).restrictScalars ℤ_[p]).symm.toRingEquiv.toRingHom)

private lemma acrisZeroGalHom_le (g : Field.absoluteGaloisGroup ℚ_[p]) :
    Ideal.span {(p : AcrisZero p)} ≤
      (Ideal.span {(p : AcrisZero p)}).comap (acrisZeroGalHom p g) := by
  rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_comap, map_natCast]
  exact Ideal.mem_span_singleton_self _

private lemma facMulAcrisZero_gal (g : Field.absoluteGaloisGroup ℚ_[p]) (m : ℕ)
    (y' : AcrisZero p) :
    facMulAcrisZero p m (acrisZeroGalHom p g y') =
      ainfQuotGalHom p g m (facMulAcrisZero p m y') := by
  let eZ := (acrisAlgEquivAcrisZero p).restrictScalars ℤ_[p]
  let y : AcrisAlg p (OCp p) := eZ.symm y'
  let gWInvPQuot : WInvPQuot p m →+* WInvPQuot p m :=
    Ideal.quotientMap ((kerThetaInvP p) ^ m) (wInvPGalHom p g)
      ((Ideal.pow_right_mono (kerThetaInvP_le_comap_wInvPGalHom p g) m).trans
        (Ideal.le_comap_pow _ m))
  apply ainfQuotToWInvPQuot_injective p m
  rw [ainfQuotToWInvPQuot_facMul, ainfQuotToWInvPQuot_gal, ainfQuotToWInvPQuot_facMul,
    ringHom_map_natCast_mul gWInvPQuot]
  congr 1
  have hgy := acrisZero_gal_of_evalₐ p g m y
  have hy_eq : (acrisAlgEquivAcrisZero p) y = y' := eZ.apply_symm_apply y'
  rw [hy_eq] at hgy
  exact hgy

private lemma acrisZeroComplPhi_gal (g : Field.absoluteGaloisGroup ℚ_[p]) (m : ℕ)
    (z' : AcrisZeroCompl p) :
    acrisZeroComplPhi p m
        (adicCompletionMap (acrisZeroGalHom p g) (acrisZeroGalHom_le p g) z') =
      ainfQuotGalHom p g m (acrisZeroComplPhi p m z') := by
  have _ : IsAdicComplete (Ideal.span {(p : Ainf p (OCp p))}) (AinfQuot p m) :=
    isAdicComplete_ainf_quot_xiGen_pow p m
  refine sub_eq_zero.mp
    (IsHausdorff.haus' (I := Ideal.span {(p : Ainf p (OCp p))}) _ fun k ↦ ?_)
  obtain ⟨y', w', hzw'⟩ := exists_acrisZeroCompl_approx p z' k
  have hgz_eq := adicCompletionMap_approx p (acrisZeroGalHom p g) (acrisZeroGalHom_le p g) hzw'
  have hc1 := acrisZeroComplPhi_spec p m _ hgz_eq
  have hc2 := acrisZeroComplPhi_spec p m z' hzw'
  have hg_mod : ainfQuotGalHom p g m (acrisZeroComplPhi p m z') ≡
      ainfQuotGalHom p g m (facMulAcrisZero p m y')
      [SMOD Ideal.span {(p : Ainf p (OCp p))} ^ k •
        (⊤ : Submodule (Ainf p (OCp p)) (AinfQuot p m))] := by
    obtain ⟨u, hu⟩ := (mem_span_singleton_pow_smul_top_iff (p : Ainf p (OCp p)) k _).mp
      (SModEq.sub_mem.mp hc2)
    rw [SModEq.sub_mem]
    refine (mem_span_singleton_pow_smul_top_iff (p : Ainf p (OCp p)) k _).mpr
      ⟨ainfQuotGalHom p g m u, ?_⟩
    have hsm : (p : Ainf p (OCp p)) ^ k • ainfQuotGalHom p g m u =
        ainfQuotGalHom p g m ((p : Ainf p (OCp p)) ^ k • u) := by
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective u
      change Ideal.Quotient.mk _ ((p : Ainf p (OCp p)) ^ k * _) =
        Ideal.Quotient.mk _ (ainfGaloisEquiv p _ _ g ((p : Ainf p (OCp p)) ^ k * a))
      rw [map_mul (ainfGaloisEquiv p _ _ g), map_pow, map_natCast]; rfl
    rw [hsm, hu, map_sub]
  rw [facMulAcrisZero_gal p g m y'] at hc1
  exact SModEq.zero.mpr (SModEq.sub_mem.mp (hc1.trans hg_mod.symm))

private lemma mul_eq_of_natCast_mul_unit_inv {A : Type*} [CommRing A] (f : A →+* A) (n : ℕ)
    (u : Aˣ) (hu : (n : A) * (u⁻¹ : Aˣ) = 1) (x y : A) (hxy : x = f y) :
    (n : A) * ((u⁻¹ : Aˣ) * x) = (n : A) * f ((u⁻¹ : Aˣ) * y) := by
  rw [← mul_assoc, hu, one_mul, map_mul, ← mul_assoc,
    ringHom_map_natCast_mul_eq_one f n (u⁻¹ : Aˣ) hu, one_mul, hxy]

private lemma acrisZeroComplToBdRPlus_gal (g : Field.absoluteGaloisGroup ℚ_[p])
    (z' : AcrisZeroCompl p) :
    acrisZeroComplToBdRPlus p
        (adicCompletionMap (acrisZeroGalHom p g) (acrisZeroGalHom_le p g) z') =
      bdrPlusGalHom p g (acrisZeroComplToBdRPlus p z') := by
  refine AdicCompletion.ext_evalₐ (I := kerThetaInvP p) fun m ↦ ?_
  let gWInvPQuot : WInvPQuot p m →+* WInvPQuot p m :=
    Ideal.quotientMap ((kerThetaInvP p) ^ m) (wInvPGalHom p g)
      ((Ideal.pow_right_mono (kerThetaInvP_le_comap_wInvPGalHom p g) m).trans
        (Ideal.le_comap_pow _ m))
  rw [acrisZeroComplToBdRPlus_evalₐ, evalₐ_bdrPlusGalHom, acrisZeroComplToBdRPlus_evalₐ]
  change acrisZeroComplPsi p m _ = gWInvPQuot (acrisZeroComplPsi p m z')
  apply (isUnit_fac_wInvPQuot p m).mul_right_inj.mp
  exact mul_eq_of_natCast_mul_unit_inv gWInvPQuot (m - 1)! (isUnit_fac_wInvPQuot p m).unit
    (isUnit_fac_wInvPQuot p m).mul_val_inv _ _
    (by rw [acrisZeroComplPhi_gal p g m z', ainfQuotToWInvPQuot_gal])

private lemma acrisToBdRPlus_gal (g : Field.absoluteGaloisGroup ℚ_[p]) (z : Acris p (OCp p)) :
    acrisToBdRPlus p (_root_.Iwasawa.adicCompletionNatMapAlgHom p
      (_root_.Iwasawa.liftAinfToAcrisAlg p (OCp p) (_root_.Iwasawa.ainfGalAlgHom p (OCp p) g)
        (_root_.Iwasawa.map_ainfThetaPlusPIdeal_gal p (OCp p) g)) z) =
      bdrPlusGalHom p g (acrisToBdRPlus p z) :=
  (acrisToBdRPlusPack p).2.2
    (_root_.Iwasawa.liftAinfToAcrisAlg p (OCp p) (_root_.Iwasawa.ainfGalAlgHom p (OCp p) g)
      (_root_.Iwasawa.map_ainfThetaPlusPIdeal_gal p (OCp p) g))
    (bdrPlusGalHom p g) (acrisZeroGalHom_le p g) (acrisZeroComplToBdRPlus_gal p g) z

theorem bcrisPlusToBdRPlus_gal (g : Field.absoluteGaloisGroup ℚ_[p])
    (x : BcrisPlus p (OCp p)) :
    bcrisPlusToBdRPlus p (_root_.Iwasawa.bcrisPlusGal p (OCp p) g x) =
      g • bcrisPlusToBdRPlus p x :=
  (bcrisPlusToBdRPlusPack p).2.2
    (_root_.Iwasawa.adicCompletionNatMapAlgHom p
      (_root_.Iwasawa.liftAinfToAcrisAlg p (OCp p) (_root_.Iwasawa.ainfGalAlgHom p (OCp p) g)
        (_root_.Iwasawa.map_ainfThetaPlusPIdeal_gal p (OCp p) g)))
    (bdrPlusGalHom p g) (acrisToBdRPlus_gal p g) x

private lemma isUnit_p_bdrPlus : IsUnit (p : BdRPlus p) := by
  have h1 := (IsUnit.mk0 (p : ℚ_[p])
    (Nat.cast_ne_zero.mpr hp.out.ne_zero)).map (padicToBdRPlus p)
  rwa [map_natCast] at h1

private def bcrisOfCast {p : ℕ} [Fact p.Prime] {R₁ R₂ : Type}
    [c₁ : CommRing R₁] [c₂ : CommRing R₂]
    [f₁ : Fact ¬IsUnit (p : R₁)] [f₂ : Fact ¬IsUnit (p : R₂)]
    [a₁ : IsAdicComplete (Ideal.span {(p : R₁)}) R₁]
    [a₂ : IsAdicComplete (Ideal.span {(p : R₂)}) R₂]
    [i₁ : IsIntegralPerfectoid p R₁] [i₂ : IsIntegralPerfectoid p R₂]
    {G : Type*} [Group G] [m₁ : MulSemiringAction G R₁] [m₂ : MulSemiringAction G R₂]
    (χ : G →* ℤ_[p]ˣ) {B : Type*} [CommRing B] [Algebra ℚ_[p] B] [MulSemiringAction G B]
    (hR : R₁ = R₂) (hc : HEq c₁ c₂) (hm : HEq m₁ m₂)
    (pack : { j : _root_.Iwasawa.BcrisOf p R₁ χ →ₐ[ℚ_[p]] B //
      Function.Injective j ∧
        (∀ (g : G) (b : _root_.Iwasawa.BcrisOf p R₁ χ), j (g • b) = g • j b) ∧
        IsDomain (_root_.Iwasawa.BcrisOf p R₁ χ) }) :
    { j : _root_.Iwasawa.BcrisOf p R₂ χ →ₐ[ℚ_[p]] B //
      Function.Injective j ∧
        (∀ (g : G) (b : _root_.Iwasawa.BcrisOf p R₂ χ), j (g • b) = g • j b) ∧
        IsDomain (_root_.Iwasawa.BcrisOf p R₂ χ) } := by
  subst hR
  obtain rfl := eq_of_heq hc
  obtain rfl := eq_of_heq hm
  rcases Subsingleton.elim f₁ f₂ with rfl
  rcases Subsingleton.elim a₁ a₂ with rfl
  rcases Subsingleton.elim i₁ i₂ with rfl
  exact pack

private def bcrisEmbeddingPack :
    { j : _root_.Iwasawa.Bcris p →ₐ[ℚ_[p]] BdR p //
        Function.Injective j ∧
          (∀ (g : Field.absoluteGaloisGroup ℚ_[p]) (b : _root_.Iwasawa.Bcris p),
            j (g • b) = g • j b) ∧
          IsDomain (_root_.Iwasawa.Bcris p) } :=
  bcrisOfCast (localCyclotomicCharacter p ℚ_[p]) rfl HEq.rfl HEq.rfl
    (bcrisOfFromZeroCompl_pack p (OCp p) (localCyclotomicCharacter p ℚ_[p])
      (IsPerfectoidField.isField_bDeRham_powerBoundedSubring (p := p) (K := ℂ_[p]))
      (algebraMap (BdRPlus p) (BdR p)) (IsFractionRing.injective (BdRPlus p) (BdR p))
      (fun g x ↦ (bdrGalHom_algebraMap p g x).symm) (fun _ ↦ rfl)
      ((acrisAlgEquivAcrisZero p).restrictScalars ℤ_[p])
      (acrisZeroComplToBdRPlus p) (acrisToBdRPlus_comm p) (acrisZeroComplToBdRPlus_injective p)
      (isUnit_p_bdrPlus p) (acrisZeroGalHom_le p) (acrisZeroComplToBdRPlus_gal p))

/-- Canonical $G_{\mathbb{Q}_p}$-equivariant $\mathbb{Q}_p$-algebra embedding
`Iwasawa.Bcris p →ₐ[ℚ_[p]] BdR p`. -/
def bcrisEmbedding : _root_.Iwasawa.Bcris p →ₐ[ℚ_[p]] BdR p :=
  (bcrisEmbeddingPack p).1

theorem bcrisEmbedding_injective : Function.Injective (bcrisEmbedding p) :=
  (bcrisEmbeddingPack p).2.1

theorem bcrisEmbedding_gal (g : Field.absoluteGaloisGroup ℚ_[p]) (b : _root_.Iwasawa.Bcris p) :
    bcrisEmbedding p (g • b) = g • bcrisEmbedding p b :=
  (bcrisEmbeddingPack p).2.2.1 g b

theorem isDomain_bcris_of_embedding : IsDomain (_root_.Iwasawa.Bcris p) :=
  (bcrisEmbeddingPack p).2.2.2

end AcrisCompletion

end PaperLib.NumberTheory.EulerSystems.Kato.BcrisDeRhamEmbedding
