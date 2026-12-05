/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.FieldTheory.Perfect
public import Mathlib.RingTheory.AdicCompletion.Algebra
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Mathlib.RingTheory.RingHom.Flat
public import Mathlib.RingTheory.Smooth.Basic

import Mathlib.RingTheory.AdicCompletion.Noetherian
import Mathlib.RingTheory.PowerSeries.Expand
import TauCeti.Algebra.CharP.Frobenius.Finite
import TauCeti.Algebra.CharP.Frobenius.Flat
import TauCeti.RingTheory.AdicCompletion.AlgHom
import TauCeti.RingTheory.AdicCompletion.LocalRing
import TauCeti.RingTheory.RegularLocalRing.Frobenius
import TauCeti.RingTheory.RegularLocalRing.Normal
import TauCeti.RingTheory.Smooth.Regular

/-!
# Frobenius Root-Closed Ring Homomorphisms and Splitting Descent

This module develops `p`-th-root-closed ring homomorphisms
(`PaperLib.RingHom.IsFrobeniusRootClosed`) and Zink's Frobenius-module splitting descent
(`PaperLib.Module.frobNilSubmodule`, `PaperLib.Module.frobBaseChange`), together with criteria
for flat Frobenius endomorphisms, adic completions of regular and smooth domains over perfect
fields, and explicit `(ZMod p)[X]` examples. All declarations live inside `namespace PaperLib` and
are proved under standard Lean axioms.

## Main definitions

* `PaperLib.RingHom.IsFrobeniusRootClosed`: predicate asserting that a ring homomorphism is
  injective and `p`-th root closed.
* `PaperLib.Module.frobNilSubmodule`: the `Φ`-nilpotent submodule `{ m : M | ∃ N : ℕ, Φ^[N] m = 0 }`
  of a semilinear endomorphism `Φ`.
* `PaperLib.Module.frobBaseChange`: the base-changed Frobenius-semilinear endomorphism on
  `B ⊗[A] M`.

## Main results

* `PaperLib.RingHom.IsFrobeniusRootClosed.localizationMap`,
  `PaperLib.RingHom.IsFrobeniusRootClosed.fractionRing_of_isIntegrallyClosed`:
  permanence under arbitrary localizations and `IsIntegrallyClosed` fraction rings.
* `PaperLib.RingHom.isFrobeniusRootClosed_of_flat_frobenius_of_reduced_tensor`,
  `PaperLib.RingHom.isRegularLocalRing_adicCompletion`,
  `PaperLib.RingHom.isFrobeniusRootClosed_adicCompletion_of_isRegularRing`,
  `PaperLib.RingHom.isFrobeniusRootClosed_adicCompletion_of_smooth`,
  `PaperLib.RingHom.isFrobeniusRootClosed_fractionRing_adicCompletion_of_smooth`:
  root-closure criteria for flat Frobenius, regular local completions, and smooth completions.
* `PaperLib.Module.sup_frobNilSubmodule_eq_top_of_baseChange`,
  `PaperLib.Module.sup_frobNilSubmodule_eq_top_iff_baseChange`,
  `PaperLib.Module.isCompl_frobNilSubmodule_of_baseChange`:
  Zink's Frobenius-module splitting descent across root-closed injections.
* `PaperLib.Polynomial.isFrobeniusRootClosed_coeToPowerSeries`,
  `PaperLib.Polynomial.not_isFrobeniusRootClosed_frobenius`:
  root-closure of `(ZMod p)[X] →+* (ZMod p)⟦X⟧` and failure for the Frobenius endomorphism.

## References

* Hideyuki Matsumura (trans. Miles Reid), *Commutative Ring Theory*, Cambridge University Press,
  Cambridge, 1987, `doi:10.1017/cbo9781139171762`.
* Winfried Bruns and H. Jürgen Herzog, *Cohen-Macaulay Rings*, Cambridge University Press,
  Cambridge, 1998, `doi:10.1017/cbo9780511608681`.
* Ernst Kunz, *Characterizations of Regular Local Rings of Characteristic $p$*, Amer. J. Math.
  **91** (1969), no. 3, 772–784, `doi:10.2307/2373351`.
* Thomas Zink, *On the slope filtration*, Duke Math. J. **109** (2001), no. 1, 79–95,
  `doi:10.1215/s0012-7094-01-10913-7`.

## Tags

Frobenius, root-closed, regular local ring, adic completion, splitting descent
-/

public section

open scoped TensorProduct nonZeroDivisors

namespace PaperLib

/-! ### 1. Frobenius root-closed ring homomorphisms and localization stability -/

namespace RingHom

/-- A ring homomorphism `f : A →+* B` is *Frobenius root-closed* at `p` if `f` is injective and
every `b : B` with `b ^ p ∈ f.range` already lies in `f.range`. -/
@[expose]
def IsFrobeniusRootClosed (p : ℕ) {A B : Type*} [CommRing A] [CommRing B] (f : A →+* B) : Prop :=
  Function.Injective f ∧ ∀ b : B, b ^ p ∈ f.range → b ∈ f.range

/-- The identity ring homomorphism is Frobenius root-closed at every `p`. -/
theorem IsFrobeniusRootClosed.id (p : ℕ) (A : Type*) [CommRing A] :
    IsFrobeniusRootClosed p (_root_.RingHom.id A) := ⟨Function.injective_id, fun b _ ↦ ⟨b, rfl⟩⟩

section Basic
variable {A B C : Type*} [CommRing A] [CommRing B] [CommRing C]

/-- Definitional characterization of `PaperLib.RingHom.IsFrobeniusRootClosed`. -/
theorem isFrobeniusRootClosed_def (p : ℕ) (f : A →+* B) : IsFrobeniusRootClosed p f ↔
    Function.Injective f ∧ ∀ b : B, b ^ p ∈ f.range → b ∈ f.range := Iff.rfl

/-- Characterization of `PaperLib.RingHom.IsFrobeniusRootClosed`. -/
theorem isFrobeniusRootClosed_iff (p : ℕ) (f : A →+* B) : IsFrobeniusRootClosed p f ↔
    Function.Injective f ∧ ∀ b : B, b ^ p ∈ f.range → b ∈ f.range := Iff.rfl

/-- A Frobenius root-closed ring homomorphism is injective. -/
theorem IsFrobeniusRootClosed.injective {p : ℕ} {f : A →+* B} (hf : IsFrobeniusRootClosed p f) :
    Function.Injective f := hf.1

/-- If `f` is Frobenius root-closed at `p`, then `b ^ p ∈ f.range` implies `b ∈ f.range`. -/
theorem IsFrobeniusRootClosed.mem_range_of_pow {p : ℕ} {f : A →+* B}
    (hf : IsFrobeniusRootClosed p f) {b : B} (hb : b ^ p ∈ f.range) : b ∈ f.range := hf.2 b hb

/-- Along a Frobenius root-closed map at `p`, `b ^ p ∈ f.range` iff `b ∈ f.range`. -/
theorem IsFrobeniusRootClosed.pow_mem_range_iff {p : ℕ} {f : A →+* B}
    (hf : IsFrobeniusRootClosed p f) (b : B) : b ^ p ∈ f.range ↔ b ∈ f.range :=
  ⟨hf.mem_range_of_pow, fun ⟨a, ha⟩ ↦ ⟨a ^ p, by rw [map_pow, ha]⟩⟩

/-- Composition of Frobenius root-closed ring homomorphisms is Frobenius root-closed. -/
theorem IsFrobeniusRootClosed.comp {p : ℕ} {f : A →+* B} {g : B →+* C}
    (hg : IsFrobeniusRootClosed p g) (hf : IsFrobeniusRootClosed p f) :
    IsFrobeniusRootClosed p (g.comp f) := by
  refine ⟨hg.1.comp hf.1, fun c ⟨a, ha⟩ ↦ ?_⟩
  obtain ⟨b, rfl⟩ := hg.2 _ ⟨f a, ha⟩
  obtain ⟨a', ha'⟩ := hf.2 _ ⟨a, hg.1 (by simpa [map_pow] using ha)⟩; exact ⟨a', by simp [ha']⟩

/-- Frobenius root-closedness is invariant under pre- and post-composition with equivalences. -/
theorem IsFrobeniusRootClosed.of_ringEquiv {A' B' : Type*} [CommRing A'] [CommRing B']
    (p : ℕ) (f : A →+* B) (eA : A' ≃+* A) (eB : B ≃+* B') :
    IsFrobeniusRootClosed p (eB.toRingHom.comp (f.comp eA.toRingHom)) ↔
      IsFrobeniusRootClosed p f := by
  refine ⟨fun h ↦ ⟨fun x y hxy ↦ eA.symm.injective (h.1 <| by simpa using congrArg eB hxy),
    fun b ⟨a, ha⟩ ↦ ?_⟩, fun h ↦ ⟨eB.injective.comp (h.1.comp eA.injective), fun b' ⟨a', ha'⟩ ↦ ?_⟩⟩
  · obtain ⟨a', ha'⟩ := h.2 (eB b) ⟨eA.symm a, by dsimp; simp [ha]⟩; exact ⟨eA a', eB.injective ha'⟩
  · obtain ⟨a, ha⟩ := h.2 (eB.symm b') ⟨eA a', eB.injective (by simpa [map_pow] using ha')⟩
    exact ⟨eA.symm a, by simpa using congrArg eB ha⟩

/-- If `f` is Frobenius root-closed at `p`, then `b ^ p ^ N ∈ f.range` implies `b ∈ f.range`. -/
theorem IsFrobeniusRootClosed.mem_range_of_pow_prime_pow {p : ℕ} {f : A →+* B}
    (hf : IsFrobeniusRootClosed p f) {N : ℕ} {b : B} (hb : b ^ p ^ N ∈ f.range) :
    b ∈ f.range := by
  induction N generalizing b with
  | zero => simpa using hb | succ N ih => rw [pow_succ, pow_mul] at hb; exact ih (hf.2 _ hb)

/-- Along a Frobenius root-closed map at `p`, `b ^ p ^ N ∈ f.range` iff `b ∈ f.range`. -/
theorem IsFrobeniusRootClosed.pow_prime_pow_mem_range_iff {p : ℕ} {f : A →+* B}
    (hf : IsFrobeniusRootClosed p f) (N : ℕ) (b : B) : b ^ p ^ N ∈ f.range ↔ b ∈ f.range :=
  ⟨hf.mem_range_of_pow_prime_pow, fun ⟨a, ha⟩ ↦ ⟨a ^ p ^ N, by rw [map_pow, ha]⟩⟩

end Basic

section Localization
variable {A B : Type*} [CommRing A] [CommRing B]

/-- Frobenius root-closedness at `p ≠ 0` is stable under localization at any `S : Submonoid A`. -/
theorem IsFrobeniusRootClosed.localizationMap {p : ℕ} (hp : p ≠ 0) {f : A →+* B}
    (hf : IsFrobeniusRootClosed p f) (S : Submonoid A)
    (Aₛ : Type*) [CommRing Aₛ] [Algebra A Aₛ] [IsLocalization S Aₛ]
    (Bₛ : Type*) [CommRing Bₛ] [Algebra B Bₛ] [IsLocalization (S.map f) Bₛ] :
    IsFrobeniusRootClosed p (IsLocalization.map Bₛ f S.le_comap_map : Aₛ →+* Bₛ) := by
  refine ⟨IsLocalization.map_injective_of_injective S Aₛ Bₛ hf.1, fun x ⟨y, hy⟩ ↦ ?_⟩
  obtain ⟨b, ⟨_, s, hs, rfl⟩, rfl⟩ := IsLocalization.exists_mk'_eq (S.map f) x
  obtain ⟨a, t, rfl⟩ := IsLocalization.exists_mk'_eq S y
  have hmk : IsLocalization.mk' Bₛ (b ^ p) ((⟨f s, s, hs, rfl⟩ : S.map f) ^ p) =
      IsLocalization.map Bₛ f S.le_comap_map (IsLocalization.mk' Aₛ a t) := by
    rw [hy, IsLocalization.mk'_pow]
  rw [IsLocalization.map_mk'] at hmk
  obtain ⟨⟨_, k, hk, hfk⟩, hrel⟩ :=
    (IsLocalization.eq_iff_exists (S.map f) Bₛ).mp (IsLocalization.mk'_eq_iff_eq.mp hmk)
  have hk_eq : f k * (b ^ p * f (t : A)) = f k * (f a * f s ^ p) := by
    simpa [hfk, SubmonoidClass.coe_pow, mul_comm] using hrel
  have heq : (b * f (k * (t : A))) ^ p = f ((k * (t : A)) ^ (p - 1) * k * a * s ^ p) := by
    have hp1 : p - 1 + 1 = p := Nat.sub_add_cancel (Nat.pos_of_ne_zero hp)
    calc (b * f (k * (t : A))) ^ p
        = f (k * (t : A)) ^ (p - 1) * f (k * (t : A)) * b ^ p := by
          rw [mul_pow]; conv_lhs => rhs; rw [← hp1, pow_succ']
          ring
      _ = f (k * (t : A)) ^ (p - 1) * (f k * (b ^ p * f (t : A))) := by rw [map_mul]; ring
      _ = f ((k * (t : A)) ^ (p - 1) * k * a * s ^ p) := by
          rw [hk_eq]; simp only [map_mul, map_pow]; ring
  obtain ⟨c, hc⟩ := hf.2 _ ⟨_, heq.symm⟩
  refine ⟨IsLocalization.mk' Aₛ c (⟨s, hs⟩ * (⟨k, hk⟩ * t)), ?_⟩
  rw [IsLocalization.map_mk']; symm; rw [IsLocalization.mk'_eq_iff_eq]
  simp only [Submonoid.coe_mul, map_mul, hc]; ring

/-- Frobenius root-closedness at `p ≠ 0` is stable under localization away from any `s : A`. -/
theorem IsFrobeniusRootClosed.away {p : ℕ} (hp : p ≠ 0) {f : A →+* B}
    (hf : IsFrobeniusRootClosed p f) (s : A)
    (Aₛ : Type*) [CommRing Aₛ] [Algebra A Aₛ] [IsLocalization.Away s Aₛ]
    (Bₛ : Type*) [CommRing Bₛ] [Algebra B Bₛ] [IsLocalization.Away (f s) Bₛ] :
    IsFrobeniusRootClosed p (IsLocalization.Away.map Aₛ Bₛ f s) := by
  have : IsLocalization ((Submonoid.powers s).map f) Bₛ := by
    simpa only [Submonoid.map_powers] using ‹IsLocalization.Away (f s) Bₛ›
  exact hf.localizationMap hp (Submonoid.powers s) Aₛ Bₛ

/-- If `A, B` are integral domains with `B` integrally closed and `f : A →+* B` is Frobenius
root-closed at `p ≠ 0`, then `K →+* L` on fraction rings is Frobenius root-closed at `p`. -/
theorem IsFrobeniusRootClosed.fractionRing_of_isIntegrallyClosed {p : ℕ} (hp : p ≠ 0)
    [IsDomain A] [IsDomain B] [IsIntegrallyClosed B] {f : A →+* B}
    (hf : IsFrobeniusRootClosed p f) (K : Type*) [CommRing K] [Algebra A K] [IsFractionRing A K]
    (L : Type*) [CommRing L] [Algebra B L] [IsFractionRing B L] :
    IsFrobeniusRootClosed p (IsFractionRing.map (K := K) (L := L) hf.injective) := by
  let S : Submonoid B := A⁰.map f
  have hS : S ≤ B⁰ := fun _ ⟨a, ha, h⟩ ↦ h ▸ mem_nonZeroDivisors_iff_ne_zero.mpr fun h0 ↦
    mem_nonZeroDivisors_iff_ne_zero.mp ha (hf.1 (h0.trans (map_zero f).symm))
  let R := Localization S; have hR_ic := isIntegrallyClosed_of_isLocalization R S hS
  let g₁ : K →+* R := IsLocalization.map R f A⁰.le_comap_map
  have hg₁ := hf.localizationMap hp A⁰ K R
  let g₂ : R →+* L := IsLocalization.map L (_root_.RingHom.id B)
    (show S ≤ B⁰.comap (_root_.RingHom.id B) from hS)
  let _ := g₂.toAlgebra
  have : IsScalarTower B R L :=
    IsScalarTower.of_algebraMap_eq' (by ext b; simp [_root_.RingHom.algebraMap_toAlgebra, g₂])
  have : IsFractionRing R L := IsFractionRing.isFractionRing_of_isDomain_of_isLocalization S R L
  have hcomp : g₂.comp g₁ = IsFractionRing.map (K := K) (L := L) hf.1 :=
    IsLocalization.ringHom_ext A⁰ (_root_.RingHom.ext fun a ↦ by
      simp [g₁, g₂, IsFractionRing.map, IsLocalization.map_eq])
  have hg₂_inj : Function.Injective g₂ := IsFractionRing.injective R L
  rw [← hcomp]; refine ⟨hg₂_inj.comp hg₁.1, fun z ⟨w, hw⟩ ↦ ?_⟩
  have hz_int : _root_.IsIntegral R z := ⟨_root_.Polynomial.X ^ p - _root_.Polynomial.C (g₁ w),
    _root_.Polynomial.monic_X_pow_sub_C _ hp, by simp [_root_.RingHom.algebraMap_toAlgebra, ← hw]⟩
  obtain ⟨r, hr⟩ := (isIntegrallyClosed_iff L).mp hR_ic hz_int; have hgr : g₂ r = z := hr
  obtain ⟨u, hu⟩ := hg₁.2 _ ⟨w, hg₂_inj (by rw [map_pow, hgr, ← hw]; rfl)⟩
  exact ⟨u, by rw [_root_.RingHom.comp_apply, hu, hgr]⟩

end Localization

/-! ### 2. Flat-Frobenius and completion criteria -/

section FlatCriterion
open _root_.Polynomial

private theorem eval₂_eq_zero_of_not_pow {A B K : Type*} [CommRing A] [CommRing B] [Field K]
    [IsDomain A] [Algebra A K] [IsFractionRing A K] {p : ℕ} (hp : p.Prime) {f : A →+* B}
    (hf : Function.Injective f) {a : A} {b : B} (hb : b ^ p = f a)
    (ha : ∀ x : K, x ^ p ≠ algebraMap A K a) {g : A[X]} (hg : g.eval₂ f b = 0) :
    X ^ p - C a ∣ g := by
  let P : A[X] := X ^ p - C a; have hP : P.Monic := monic_X_pow_sub_C a hp.ne_zero
  have hP1 : P ≠ 1 := fun h1 ↦ hp.ne_zero (by simpa [P] using congrArg natDegree h1)
  rw [← modByMonic_eq_zero_iff_dvd hP]; by_contra hr0; set r := g %ₘ P
  have hr_eval : r.eval₂ f b = 0 := by
    have hmul : (P * (g /ₘ P)).eval₂ f b = 0 := by simp [P, eval₂_mul, hb]
    simpa [eval₂_add, hmul, hg] using congrArg (eval₂ f b) (modByMonic_add_div g P)
  have hndvd : ¬ P.map (algebraMap A K) ∣ r.map (algebraMap A K) := fun hdvd ↦ by
    have hrK_ne : r.map (algebraMap A K) ≠ 0 := fun h0 ↦ hr0 (by
      ext n; apply IsFractionRing.injective A K; simpa [coeff_map] using congrArg (·.coeff n) h0)
    have := natDegree_le_of_dvd hdvd hrK_ne
    have : (P.map (algebraMap A K)).natDegree = p := by simp [P]
    have := (natDegree_map_le : (r.map (algebraMap A K)).natDegree ≤ r.natDegree)
    have : r.natDegree < p := by simpa [P] using natDegree_modByMonic_lt g hP hP1
    omega
  obtain ⟨u, v, huv⟩ := (by simpa [P] using irreducible_X_pow_sub_C_of_prime hp ha :
    Irreducible (P.map (algebraMap A K))).coprime_iff_not_dvd.mpr hndvd
  obtain ⟨d₁, hd₁, hu⟩ := IsLocalization.integerNormalization_spec A⁰ u
  obtain ⟨d₂, hd₂, hv⟩ := IsLocalization.integerNormalization_spec A⁰ v
  have hbez : C d₂ * IsLocalization.integerNormalization A⁰ u * P +
      C d₁ * IsLocalization.integerNormalization A⁰ v * r = C (d₁ * d₂) := by
    apply map_injective (algebraMap A K) (IsFractionRing.injective A K)
    simp only [_root_.Polynomial.map_add, _root_.Polynomial.map_mul, map_C, hu, hv]
    rw [← algebraMap_smul K d₁ u, ← algebraMap_smul K d₂ v, smul_eq_C_mul, smul_eq_C_mul,
      _root_.map_mul, C_mul]
    linear_combination C (algebraMap A K d₁) * C (algebraMap A K d₂) * huv
  exact mul_ne_zero (mem_nonZeroDivisors_iff_ne_zero.mp hd₁)
    (mem_nonZeroDivisors_iff_ne_zero.mp hd₂)
    (hf (by simpa [P, hb, eval₂_add, eval₂_mul, hr_eval] using (congrArg (eval₂ f b) hbez).symm))

/-- **General flat-Frobenius root-closure criterion (algebraic core)**:
if `A` is an integrally closed integral domain of prime characteristic `p` with flat Frobenius,
`B` is an `A`-algebra of characteristic `p` with injective structure map, and `B ⊗[A] A'` is
reduced (where `A'` is `A` via `frobenius A p`), then `algebraMap A B` is Frobenius root-closed. -/
theorem isFrobeniusRootClosed_of_flat_frobenius_of_reduced_tensor {A B A' : Type*}
    [CommRing A] [CommRing B] [CommRing A'] (p : ℕ) [hp : Fact p.Prime]
    [CharP A p] [CharP B p] [IsDomain A] [IsIntegrallyClosed A]
    [Algebra A B] [Algebra A A'] (e : A ≃+* A')
    (he : algebraMap A A' = e.toRingHom.comp (frobenius A p))
    (hflat : (frobenius A p).Flat) (hinj : Function.Injective (algebraMap A B))
    (hred : IsReduced (B ⊗[A] A')) : IsFrobeniusRootClosed p (algebraMap A B) := by
  refine ⟨hinj, fun b ⟨a, ha⟩ ↦ ?_⟩; by_contra hb_not
  -- Step 1: Faithfully flat descent shows `B` is reduced and `a` has no `p`-th root in `K`.
  have hA'_flat : Module.Flat A A' := by
    rw [← _root_.RingHom.flat_algebraMap_iff, he]
    exact hflat.comp (_root_.RingHom.Flat.of_bijective (f := e.toRingHom) e.bijective)
  have hcomap : Function.Surjective (PrimeSpectrum.comap (algebraMap A A')) := fun Q ↦ by
    have h1 : Function.Surjective (PrimeSpectrum.comap (frobenius A p)) := fun P ↦
      ⟨P, PrimeSpectrum.ext <| Ideal.ext fun x ↦ P.2.pow_mem_iff_mem p hp.out.pos⟩
    have h2 : Function.Surjective (PrimeSpectrum.comap e.toRingHom) := fun P ↦
      ⟨⟨P.1.comap e.symm.toRingHom, Ideal.comap_isPrime e.symm.toRingHom P.1⟩,
        PrimeSpectrum.ext <| Ideal.ext fun x ↦ by simp⟩
    rw [he, PrimeSpectrum.comap_comp]; exact (h1.comp h2) Q
  have hA'_ff := Module.FaithfullyFlat.of_comap_surjective hcomap
  have hB_red : IsReduced B := ⟨fun _ hx ↦
    Module.FaithfullyFlat.tensorProduct_mk_injective (A := A) (B := A') B
      ((TensorProduct.comm A A' B).injective (by
        rw [map_zero]; exact (hx.map Algebra.TensorProduct.includeLeftRingHom).eq_zero))⟩
  have ha_no_root : ∀ x : FractionRing A, x ^ p ≠ algebraMap A (FractionRing A) a := fun x hx ↦ by
    have hx_int : _root_.IsIntegral A x :=
      ⟨X ^ p - C a, monic_X_pow_sub_C a hp.out.ne_zero, by simp [hx]⟩
    obtain ⟨a₀, ha₀⟩ := (isIntegrallyClosed_iff (FractionRing A)).mp ‹IsIntegrallyClosed A› hx_int
    have ha₀_p : a₀ ^ p = a :=
      IsFractionRing.injective A (FractionRing A) (by rw [map_pow, ha₀, hx])
    exact hb_not ⟨a₀, (sub_eq_zero.mp ((isReduced_iff_pow_one_lt p hp.out.one_lt).mp hB_red
      (b - algebraMap A B a₀) (by rw [sub_pow_char, ← ha, ← map_pow, ha₀_p, sub_self]))).symm⟩
  -- Step 2: Embed `A[X] / (X^p - a)` into `B` and base-change along flat `A → A'`.
  let P : A[X] := X ^ p - C a; have hP_monic : P.Monic := monic_X_pow_sub_C a hp.out.ne_zero
  let ι : AdjoinRoot P →ₐ[A] B := AdjoinRoot.liftAlgHom P (Algebra.ofId A B) b (by simp [P, ha])
  have hι_inj : Function.Injective ι := (injective_iff_map_eq_zero ι).mpr fun z hz ↦ by
    obtain ⟨g, rfl⟩ := AdjoinRoot.mk_surjective z; rw [AdjoinRoot.mk_eq_zero]
    rw [show ι (AdjoinRoot.mk P g) = g.eval₂ (Algebra.ofId A B) b from
      AdjoinRoot.liftAlgHom_mk _ _ _ _ _] at hz
    exact eval₂_eq_zero_of_not_pow hp.out hinj ha.symm ha_no_root hz
  have hι_tens_inj : Function.Injective (Algebra.TensorProduct.map ι (AlgHom.id A A')) :=
    Module.Flat.rTensor_preserves_injective_linearMap ι.toLinearMap hι_inj
  -- Step 3: Exhibit a nonzero nilpotent in `AdjoinRoot P ⊗[A] A'`, contradicting `IsReduced`.
  let z : AdjoinRoot P ⊗[A] A' := AdjoinRoot.root P ⊗ₜ[A] 1 - 1 ⊗ₜ[A] e a
  have hz_ne : z ≠ 0 := by
    let pb := AdjoinRoot.powerBasis' hP_monic
    let b'' : Module.Basis (Fin p) A' (A' ⊗[A] AdjoinRoot P) :=
      (pb.basis.reindex (finCongr (by simp [pb, P]))).baseChange A'
    intro hz0
    have hcoeff : b''.repr (TensorProduct.comm A (AdjoinRoot P) A' z) ⟨1, hp.out.one_lt⟩ = 0 := by
      rw [hz0, map_zero, map_zero]; rfl
    rw [show TensorProduct.comm A (AdjoinRoot P) A' z =
        b'' ⟨1, hp.out.one_lt⟩ - e a • b'' ⟨0, hp.out.pos⟩ by
      simp [z, b'', pb, AdjoinRoot.powerBasis'_gen, TensorProduct.smul_tmul'],
      map_sub, map_smul, Module.Basis.repr_self, Module.Basis.repr_self] at hcoeff
    have : Nontrivial A' := e.injective.nontrivial; simp [Fin.ext_iff] at hcoeff
  have hz_pow : z ^ p = 0 := by
    have : Nontrivial (AdjoinRoot P ⊗[A] A') := ⟨⟨z, 0, hz_ne⟩⟩
    have : CharP (AdjoinRoot P ⊗[A] A') p := (CharP.charP_iff_prime_eq_zero hp.out).mpr (by
      rw [← map_natCast (algebraMap A (AdjoinRoot P ⊗[A] A')), CharP.cast_eq_zero, map_zero])
    have hroot : (AdjoinRoot.root P) ^ p = algebraMap A (AdjoinRoot P) a := by
      rw [AdjoinRoot.algebraMap_eq, ← sub_eq_zero, ← AdjoinRoot.eval₂_root P]; simp [P]
    rw [sub_pow_char, Algebra.TensorProduct.tmul_pow, Algebra.TensorProduct.tmul_pow, one_pow,
      one_pow, hroot, show (e a) ^ p = algebraMap A A' a by
        rw [he, _root_.RingHom.comp_apply, frobenius_def, map_pow]; rfl,
      Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul,
      sub_self]
  exact hz_ne (hι_tens_inj (by
    rw [map_zero]; exact IsNilpotent.eq_zero ⟨p, by rw [← map_pow, hz_pow, map_zero]⟩))

private theorem bijective_quotientMap_atPrime_pow {A : Type*} [CommRing A]
    (𝔪 : Ideal A) [𝔪.IsMaximal] (n : ℕ)
    {H : 𝔪 ^ n ≤ ((IsLocalRing.maximalIdeal (Localization.AtPrime 𝔪)) ^ n).comap
      (algebraMap A (Localization.AtPrime 𝔪))} :
    Function.Bijective (Ideal.quotientMap ((IsLocalRing.maximalIdeal (Localization.AtPrime 𝔪)) ^ n)
      (algebraMap A (Localization.AtPrime 𝔪)) H) := by
  let Aₘ := Localization.AtPrime 𝔪
  have hcop : ∀ s ∈ 𝔪.primeCompl, ∃ c y, y ∈ 𝔪 ^ n ∧ s * c + y = 1 := fun s hs ↦ by
    have htop : Ideal.span {s} ⊔ 𝔪 ^ n = ⊤ := by
      apply Ideal.sup_pow_eq_top'; by_contra hne
      exact hs ((‹𝔪.IsMaximal›.eq_of_le hne le_sup_right).symm ▸
        Ideal.mem_sup_left (Ideal.mem_span_singleton_self s))
    obtain ⟨_, ⟨c, rfl⟩, y, hy, hcy⟩ := by
      simpa [Submodule.mem_sup, Ideal.mem_span_singleton] using
        (htop.symm ▸ Submodule.mem_top : (1 : A) ∈ Ideal.span {s} ⊔ 𝔪 ^ n)
    exact ⟨c, y, hy, hcy⟩
  refine ⟨Ideal.quotientMap_injective' fun a ha ↦ ?_,
    Ideal.Quotient.mk_surjective.forall.2 fun t ↦ ?_⟩
  · rw [Ideal.mem_comap, ← Localization.AtPrime.map_eq_maximalIdeal, ← Ideal.map_pow,
      IsLocalization.algebraMap_mem_map_algebraMap_iff 𝔪.primeCompl] at ha
    obtain ⟨m, hm, hma⟩ := ha; obtain ⟨c, y, hy, hcy⟩ := hcop m hm
    rw [show a = c * (m * a) + y * a by linear_combination -a * hcy]
    exact Ideal.add_mem _ (Ideal.mul_mem_left _ c hma) (Ideal.mul_mem_right a _ hy)
  · obtain ⟨r, s, rfl⟩ := IsLocalization.exists_mk'_eq 𝔪.primeCompl t
    obtain ⟨c, y, hy, hcy⟩ := hcop s.1 s.2
    refine ⟨Ideal.Quotient.mk (𝔪 ^ n) (c * r), ?_⟩
    rw [Ideal.quotientMap_mk, Ideal.Quotient.eq, ← Localization.AtPrime.map_eq_maximalIdeal,
      ← Ideal.map_pow, show algebraMap A Aₘ (c * r) - IsLocalization.mk' Aₘ r s =
        -(algebraMap A Aₘ y * IsLocalization.mk' Aₘ r s) by
      rw [← (IsLocalization.map_units Aₘ s).mul_left_inj, sub_mul, IsLocalization.mk'_spec,
        neg_mul, mul_assoc, IsLocalization.mk'_spec, ← map_mul, ← map_mul, ← map_sub, ← map_neg]
      congr 1; linear_combination r * hcy]
    exact neg_mem (Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ hy))

private theorem exists_pow_le_map_frobenius {A : Type*} [CommRing A] (p : ℕ) [Fact p.Prime]
    [CharP A p] (I : Ideal A) (hI : I.FG) : ∃ K : ℕ, 1 ≤ K ∧ I ^ K ≤ I.map (frobenius A p) := by
  classical
  obtain ⟨s, rfl⟩ := hI; induction s using Finset.induction with
  | empty => exact ⟨1, le_rfl, by simp⟩
  | @insert a s _ ih =>
    obtain ⟨K, _, hK⟩ := ih; refine ⟨p + K, by omega, ?_⟩
    rw [Finset.coe_insert, Ideal.span_insert]
    refine Ideal.sup_pow_add_le_pow_sup_pow.trans
      (sup_le ?_ (hK.trans (Ideal.map_mono le_sup_right)))
    rw [Ideal.span_singleton_pow, Ideal.span_singleton_le_iff_mem]
    exact Ideal.mem_map_of_mem _ (Ideal.mem_sup_left (Ideal.mem_span_singleton_self a))

private structure FrobTarget (A : Type*) where val : A

private def frobTargetEquiv (A : Type*) : FrobTarget A ≃ A :=
  ⟨FrobTarget.val, FrobTarget.mk, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- The completion of a regular ring at a maximal ideal is a regular local ring. -/
theorem isRegularLocalRing_adicCompletion {A : Type*} [CommRing A] [IsRegularRing A]
    (𝔪 : Ideal A) [𝔪.IsMaximal] : IsRegularLocalRing (AdicCompletion 𝔪 A) := by
  let Aₘ := Localization.AtPrime 𝔪
  let eB : AdicCompletion 𝔪 A ≃+* AdicCompletion (IsLocalRing.maximalIdeal Aₘ) Aₘ :=
    RingEquiv.ofBijective (AdicCompletion.mapₐ (Algebra.ofId A Aₘ) (I := 𝔪)
      (I' := IsLocalRing.maximalIdeal Aₘ)
      (by rw [← Localization.AtPrime.map_eq_maximalIdeal]; exact Ideal.le_comap_map)).toRingHom
      (AdicCompletion.mapₐ_bijective (Algebra.ofId A Aₘ) _ fun n ↦
        bijective_quotientMap_atPrime_pow 𝔪 n)
  have hAₘ_reg : IsRegularLocalRing Aₘ := IsRegularRing.isRegularLocalRing_localization 𝔪
  exact IsRegularLocalRing.of_ringEquiv eB.symm

/-- **Completion criterion for regular domains**:
if `A` is a regular integral domain of prime characteristic `p` with finite Frobenius, and
`𝔪 : Ideal A` is maximal, then `algebraMap A (AdicCompletion 𝔪 A)` is Frobenius root-closed. -/
theorem isFrobeniusRootClosed_adicCompletion_of_isRegularRing {A : Type*} [CommRing A]
    (p : ℕ) [hp : Fact p.Prime] [CharP A p] [IsDomain A] [IsRegularRing A]
    (hfin : (frobenius A p).Finite) (𝔪 : Ideal A) [𝔪.IsMaximal] :
    IsFrobeniusRootClosed p (algebraMap A (AdicCompletion 𝔪 A)) := by
  -- Step 1: Establish domain/regularity properties of `B = AdicCompletion 𝔪 A` and set up `A'`.
  let B := AdicCompletion 𝔪 A
  have : IsHausdorff 𝔪 A := IsHausdorff.of_isDomain 𝔪 (Ideal.IsMaximal.ne_top ‹_›)
  have hinj : Function.Injective (algebraMap A B) := AdicCompletion.of_injective 𝔪 A
  have hB_reg : IsRegularLocalRing B := isRegularLocalRing_adicCompletion 𝔪
  have hB_dom : IsDomain B := TauCeti.IsRegularLocalRing.isDomain
  have : CharP B p := (CharP.charP_iff_prime_eq_zero hp.out).mpr (by
    rw [← map_natCast (algebraMap A B), CharP.cast_eq_zero, map_zero])
  let _ : CommRing (FrobTarget A) := (frobTargetEquiv A).commRing
  let eRing : A ≃+* FrobTarget A := (frobTargetEquiv A).symm.ringEquiv
  let _ : Algebra A (FrobTarget A) := (eRing.toRingHom.comp (frobenius A p)).toAlgebra
  have he_alg : algebraMap A (FrobTarget A) = eRing.toRingHom.comp (frobenius A p) := rfl
  have : Module.Finite A (FrobTarget A) := by
    rw [← _root_.RingHom.finite_algebraMap, he_alg]
    exact (_root_.RingHom.Finite.of_surjective eRing.toRingHom eRing.surjective).comp hfin
  have hsmul : ∀ (a : A) (y : FrobTarget A), eRing.symm (a • y) = a ^ p * eRing.symm y :=
    fun a y ↦ by rw [Algebra.smul_def, map_mul, he_alg]; simp [frobenius_def]
  -- Step 2: Construct the inverse-system map `α : AdicCompletion 𝔪 (FrobTarget A) →+ B`
  -- and prove injectivity via `𝔪^K ≤ 𝔪^{[p]}`.
  let αₙ (n : ℕ) : (FrobTarget A ⧸ (𝔪 ^ n • ⊤ : Submodule A (FrobTarget A))) →+
      (A ⧸ (𝔪 ^ n • ⊤ : Submodule A A)) :=
    QuotientAddGroup.lift (𝔪 ^ n • ⊤ : Submodule A (FrobTarget A)).toAddSubgroup
      ((Submodule.mkQ (𝔪 ^ n • ⊤ : Submodule A A)).toAddMonoidHom.comp eRing.symm.toAddMonoidHom)
      fun _ hx ↦ (Submodule.Quotient.mk_eq_zero _).mpr (Submodule.smul_induction_on hx
        (fun a ha y _ ↦ by
          change eRing.symm (a • y) ∈ (𝔪 ^ n • ⊤ : Submodule A A)
          rw [hsmul, ← smul_eq_mul]
          refine Submodule.smul_mem_smul ?_ trivial
          simpa using Ideal.pow_le_pow_right hp.out.pos (Ideal.pow_mem_pow ha p))
        fun _ _ ↦ Submodule.add_mem _)
  have hα_compat : ∀ {m n : ℕ} (hmn : m ≤ n)
      (y : FrobTarget A ⧸ (𝔪 ^ n • ⊤ : Submodule A (FrobTarget A))),
      AdicCompletion.transitionMap 𝔪 A hmn (αₙ n y) =
        αₙ m (AdicCompletion.transitionMap 𝔪 (FrobTarget A) hmn y) := fun {m n} hmn y ↦ by
    induction y using Submodule.Quotient.induction_on with | H _ => rfl
  let α : AdicCompletion 𝔪 (FrobTarget A) →+ B :=
    ⟨⟨fun y ↦ ⟨fun n ↦ αₙ n (y.val n), fun hmn ↦ by rw [hα_compat hmn, y.property hmn]⟩,
      by ext n; exact (αₙ n).map_zero⟩, fun _ _ ↦ by ext n; exact (αₙ n).map_add _ _⟩
  obtain ⟨K, hK1, hK⟩ := exists_pow_le_map_frobenius p 𝔪 (IsNoetherian.noetherian 𝔪)
  have hα_inj : Function.Injective α := (injective_iff_map_eq_zero α).mpr fun y hy ↦ by
    ext n; have hKn : n ≤ K * n := Nat.le_mul_of_pos_left n hK1
    obtain ⟨x, hx⟩ := Submodule.Quotient.mk_surjective _ (y.val (K * n))
    have hmem : αₙ (K * n) (Submodule.Quotient.mk x) = 0 :=
      hx ▸ congrArg (fun z : B ↦ z.val (K * n)) hy
    have hmpow : eRing.symm x ∈ (𝔪 ^ n).map (frobenius A p) :=
      (show 𝔪 ^ (K * n) ≤ (𝔪 ^ n).map (frobenius A p) by
        rw [pow_mul, Ideal.map_pow]; exact Ideal.pow_right_mono hK n)
        (by simpa [smul_eq_mul] using (Submodule.Quotient.mk_eq_zero _).mp hmem)
    have himg : ∀ z ∈ (𝔪 ^ n).map (frobenius A p),
        eRing z ∈ (𝔪 ^ n • ⊤ : Submodule A (FrobTarget A)) := fun z hz ↦ by
      rw [Ideal.map] at hz
      refine Submodule.span_induction (fun _ ⟨r, hr, hrz⟩ ↦ ?_) (by simp)
        (fun _ _ _ _ hu hv ↦ by rw [map_add]; exact Submodule.add_mem _ hu hv)
        (fun c u _ hu ↦ by
          rw [smul_eq_mul, map_mul]; exact Submodule.smul_induction_on hu
            (fun a ha v _ ↦ by rw [mul_smul_comm]; exact Submodule.smul_mem_smul ha trivial)
            (fun _ _ h₁ h₂ ↦ by rw [mul_add]; exact Submodule.add_mem _ h₁ h₂)) hz
      rw [← hrz, frobenius_def, show eRing (r ^ p) = r • (1 : FrobTarget A) by
        rw [Algebra.smul_def, he_alg]; simp [frobenius_def]]
      exact Submodule.smul_mem_smul hr trivial
    change y.val n = 0; rw [← y.property hKn, ← hx]
    exact (Submodule.Quotient.mk_eq_zero _).mpr (by simpa using himg _ hmpow)
  -- Step 3: Lift `α ∘ ofTensorProduct` to an injective ring map `ψ : B ⊗[A] FrobTarget A →+* B`.
  let ψ0 := α.comp (AdicCompletion.ofTensorProduct 𝔪 (FrobTarget A)).toAddMonoidHom
  have hψ_tmul : ∀ (b : B) (x : FrobTarget A),
      ψ0 (b ⊗ₜ[A] x) = b ^ p * algebraMap A B (eRing.symm x) := fun b x ↦ by
    ext n; obtain ⟨r, hr⟩ := Submodule.Quotient.mk_surjective _ (b.val n)
    change αₙ n ((b • AdicCompletion.of 𝔪 (FrobTarget A) x).val n) =
      (b.val n) ^ p * (algebraMap A B (eRing.symm x)).val n
    rw [AdicCompletion.smul_eval, ← hr, AdicCompletion.of_apply, Submodule.mkQ_apply]
    change Submodule.Quotient.mk (p := (𝔪 ^ n • ⊤ : Submodule A A)) (eRing.symm (r • x)) = _
    rw [hsmul]; rfl
  let ψ : B ⊗[A] FrobTarget A →+* B :=
    { toFun := ψ0, map_zero' := ψ0.map_zero, map_add' := ψ0.map_add
      map_one' := by change ψ0 (1 ⊗ₜ[A] 1) = 1; simp [hψ_tmul]
      map_mul' := fun u v ↦ by
        induction u using TensorProduct.inductionOn with
        | tmul _ _ => induction v using TensorProduct.inductionOn with
          | tmul _ _ =>
            rw [Algebra.TensorProduct.tmul_mul_tmul]; simp_rw [hψ_tmul, map_mul, mul_pow]; ring
          | add _ _ h₁ h₂ => rw [mul_add, map_add, map_add, h₁, h₂, mul_add]
        | add _ _ h₁ h₂ => rw [add_mul, map_add, map_add, h₁, h₂, add_mul] }
  -- Step 4: Conclude reducedness of `B ⊗[A] FrobTarget A` and apply the flat-Frobenius criterion.
  have hred : IsReduced (B ⊗[A] FrobTarget A) := ⟨fun u ⟨n, hn⟩ ↦
    (hα_inj.comp (AdicCompletion.ofTensorProduct_bijective_of_finite_of_isNoetherian 𝔪
      (FrobTarget A)).1) (by
        change ψ u = ψ 0
        rw [map_zero]
        exact IsNilpotent.eq_zero ⟨n, by rw [← map_pow, hn, map_zero]⟩)⟩
  exact isFrobeniusRootClosed_of_flat_frobenius_of_reduced_tensor p eRing he_alg
    (TauCeti.IsRegularRing.flat_frobenius p) hinj hred

/-- **Smooth completion criterion**: if `A` is a smooth integral
domain over a perfect field `k` of prime characteristic `p` and `𝔪 : Ideal A` is maximal,
then `algebraMap A (AdicCompletion 𝔪 A)` is Frobenius root-closed at `p`. -/
theorem isFrobeniusRootClosed_adicCompletion_of_smooth (k : Type*) {A : Type*} [Field k]
    [CommRing A] [Algebra k A] (p : ℕ) [Fact p.Prime] [CharP k p] [PerfectField k]
    [Algebra.Smooth k A] [IsDomain A] (𝔪 : Ideal A) [𝔪.IsMaximal] :
    IsFrobeniusRootClosed p (algebraMap A (AdicCompletion 𝔪 A)) := by
  have : CharP A p := charP_of_injective_algebraMap (_root_.RingHom.injective (algebraMap k A)) p
  have : IsRegularRing A := TauCeti.IsRegularRing.of_smooth (R := k) (S := A)
  have hfin : (frobenius A p).Finite := by
    rw [← TauCeti.powRingHom_eq_frobenius (CharP.cast_eq_zero A p)]
    exact TauCeti.powRingHom_finite (CharP.cast_eq_zero A p) (algebraMap k A)
      (_root_.RingHom.finiteType_algebraMap.mpr inferInstance)
  exact isFrobeniusRootClosed_adicCompletion_of_isRegularRing p hfin 𝔪

/-- **Smooth completion fraction-field criterion**: under the same
hypotheses, the induced map between fraction fields `K →+* L` is Frobenius root-closed at `p`. -/
theorem isFrobeniusRootClosed_fractionRing_adicCompletion_of_smooth (k : Type*) {A : Type*}
    [Field k] [CommRing A] [Algebra k A] (p : ℕ) [hp : Fact p.Prime] [CharP k p] [PerfectField k]
    [Algebra.Smooth k A] [IsDomain A] (𝔪 : Ideal A) [𝔪.IsMaximal]
    (K : Type*) [CommRing K] [Algebra A K] [IsFractionRing A K]
    (L : Type*) [CommRing L] [Algebra (AdicCompletion 𝔪 A) L]
    [IsDomain (AdicCompletion 𝔪 A)] [IsFractionRing (AdicCompletion 𝔪 A) L] :
    IsFrobeniusRootClosed p (IsFractionRing.map (K := K) (L := L)
      (isFrobeniusRootClosed_adicCompletion_of_smooth k p 𝔪).injective) := by
  have : IsRegularRing A := TauCeti.IsRegularRing.of_smooth (R := k) (S := A)
  let _ : IsRegularLocalRing (AdicCompletion 𝔪 A) := isRegularLocalRing_adicCompletion 𝔪
  let _ : IsRegularRing (AdicCompletion 𝔪 A) := TauCeti.isRegularRing_of_isRegularLocalRing
  have : IsIntegrallyClosed (AdicCompletion 𝔪 A) :=
    TauCeti.IsRegularRing.isIntegrallyClosed (AdicCompletion 𝔪 A)
  exact (isFrobeniusRootClosed_adicCompletion_of_smooth k p 𝔪).fractionRing_of_isIntegrallyClosed
    hp.out.ne_zero K L

end FlatCriterion
end RingHom

/-! ### 3. Zink's Frobenius-module splitting descent -/

namespace Module

open _root_.Module (Basis)

section Helpers
variable {A M : Type*} [Semiring A] [AddCommMonoid M] [Module A M] {σ : A →+* A} (Φ : M →ₛₗ[σ] M)

private theorem semilinear_iterate_zero (n : ℕ) : Φ^[n] 0 = 0 := by
  induction n with | zero => rfl | succ n ih => simp [Function.iterate_succ_apply', ih]

private theorem semilinear_iterate_add (n : ℕ) (x y : M) : Φ^[n] (x + y) = Φ^[n] x + Φ^[n] y := by
  induction n with | zero => rfl | succ n ih => simp [Function.iterate_succ_apply', ih]

private theorem semilinear_iterate_smul (n : ℕ) (c : A) (x : M) :
    Φ^[n] (c • x) = σ^[n] c • Φ^[n] x := by
  induction n with | zero => rfl | succ n ih => simp [Function.iterate_succ_apply', ih, map_smulₛₗ]

private theorem semilinear_iterate_sum {ι : Type*} (n : ℕ) (s : Finset ι) (g : ι → M) :
    Φ^[n] (∑ i ∈ s, g i) = ∑ i ∈ s, Φ^[n] (g i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert i s hi ih => simp [Finset.sum_insert hi, semilinear_iterate_add Φ, ih]

private def restrictInvariant {L : Submodule A M} (hinv : ∀ x ∈ L, Φ x ∈ L) : L →ₛₗ[σ] L :=
  ⟨⟨fun x ↦ ⟨Φ x, hinv x x.2⟩, fun x y ↦ Subtype.ext (map_add Φ x.1 y.1)⟩,
    fun a x ↦ Subtype.ext (map_smulₛₗ Φ a x.1)⟩

private theorem restrictInvariant_iterate {L : Submodule A M} (hinv : ∀ x ∈ L, Φ x ∈ L)
    (n : ℕ) (x : L) : ((restrictInvariant Φ hinv)^[n] x : M) = Φ^[n] (x : M) := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => simp [Function.iterate_succ_apply, ih]; rfl

end Helpers

section NilpotentSubmodule
variable {A : Type*} [Semiring A] {M : Type*} [AddCommMonoid M] [Module A M]

/-- The *Frobenius-nilpotent submodule* of a `σ`-semilinear endomorphism `Φ : M →ₛₗ[σ] M`:
`{ m : M | ∃ N : ℕ, Φ^[N] m = 0 }`. -/
@[expose]
def frobNilSubmodule {σ : A →+* A} (Φ : M →ₛₗ[σ] M) : Submodule A M where
  carrier := { m | ∃ N : ℕ, Φ^[N] m = 0 }
  zero_mem' := ⟨0, rfl⟩
  add_mem' {x y} := fun ⟨N₁, hN₁⟩ ⟨N₂, hN₂⟩ ↦ by
    have hiter : ∀ (k : ℕ) (z : M), Φ^[k] z = 0 → ∀ n, k ≤ n → Φ^[n] z = 0 := fun k z hz n hkn ↦ by
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkn
      rw [add_comm, Function.iterate_add_apply, hz, semilinear_iterate_zero]
    exact ⟨max N₁ N₂, by rw [semilinear_iterate_add, hiter N₁ x hN₁ _ (le_max_left _ _),
      hiter N₂ y hN₂ _ (le_max_right _ _), add_zero]⟩
  smul_mem' a x := fun ⟨N, hN⟩ ↦ ⟨N, by rw [semilinear_iterate_smul, hN, smul_zero]⟩

/-- Definitional carrier formula for `PaperLib.Module.frobNilSubmodule`. -/
theorem frobNilSubmodule_def {σ : A →+* A} (Φ : M →ₛₗ[σ] M) :
    (frobNilSubmodule Φ : Set M) = { m | ∃ N : ℕ, Φ^[N] m = 0 } := rfl

/-- Membership criterion for `PaperLib.Module.frobNilSubmodule`. -/
theorem mem_frobNilSubmodule_iff {σ : A →+* A} (Φ : M →ₛₗ[σ] M) {m : M} :
    m ∈ frobNilSubmodule Φ ↔ ∃ N : ℕ, Φ^[N] m = 0 := Iff.rfl

end NilpotentSubmodule

section BaseChange
variable {A : Type*} [CommRing A] {p : ℕ} [Fact p.Prime] [CharP A p] {s : ℕ}
variable {M : Type*} [AddCommGroup M] [Module A M]

/-- The base-changed `σ_B^s`-semilinear endomorphism `(iterateFrobenius B p s) ⊗ Φ` on `B ⊗[A] M`
induced by a `σ_A^s`-semilinear endomorphism `Φ : M →ₛₗ[iterateFrobenius A p s] M`. -/
noncomputable def frobBaseChange (B : Type*) [CommRing B] [CharP B p] [Algebra A B]
    (Φ : M →ₛₗ[iterateFrobenius A p s] M) :
    (B ⊗[A] M) →ₛₗ[iterateFrobenius B p s] (B ⊗[A] M) :=
  let g : B ⊗[A] M →+ B ⊗[A] M := TensorProduct.liftAddHom
    { toFun := fun b ↦
        { toFun := fun m ↦ iterateFrobenius B p s b ⊗ₜ[A] Φ m
          map_zero' := by simp, map_add' := fun _ _ ↦ by simp [TensorProduct.tmul_add] }
      map_zero' := by ext; simp, map_add' := fun _ _ ↦ by ext; simp [TensorProduct.add_tmul] }
    fun a b m ↦ by
      simp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk, Algebra.smul_def, map_mul, map_smulₛₗ]
      rw [show iterateFrobenius B p s (algebraMap A B a) =
        algebraMap A B (iterateFrobenius A p s a) by simp [iterateFrobenius_def],
        ← Algebra.smul_def, TensorProduct.smul_tmul]
  { toFun := g, map_add' := g.map_add, map_smul' := fun c x ↦ by
      induction x using TensorProduct.inductionOn with
      | tmul b m =>
        change g ((c * b) ⊗ₜ[A] m) = iterateFrobenius B p s c • g (b ⊗ₜ[A] m)
        simp [g, TensorProduct.smul_tmul']
      | add _ _ hx hy => rw [smul_add, g.map_add, hx, hy, g.map_add, smul_add] }

/-- Evaluation of `PaperLib.Module.frobBaseChange` on pure tensors. -/
@[simp, grind =]
theorem frobBaseChange_tmul (B : Type*) [CommRing B] [CharP B p] [Algebra A B]
    (Φ : M →ₛₗ[iterateFrobenius A p s] M) (b : B) (m : M) :
    frobBaseChange B Φ (b ⊗ₜ[A] m) = iterateFrobenius B p s b ⊗ₜ[A] Φ m := by simp [frobBaseChange]

/-- Iterates of `PaperLib.Module.frobBaseChange` on pure tensors. -/
@[simp]
theorem frobBaseChange_iterate_tmul (B : Type*) [CommRing B] [CharP B p] [Algebra A B]
    (Φ : M →ₛₗ[iterateFrobenius A p s] M) (n : ℕ) (b : B) (m : M) :
    (frobBaseChange B Φ)^[n] (b ⊗ₜ[A] m) = iterateFrobenius B p (s * n) b ⊗ₜ[A] Φ^[n] m := by
  induction n generalizing b m with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, frobBaseChange_tmul, ← Function.iterate_succ_apply' Φ n m,
      mul_add, mul_one, add_comm (s * n) s, ← _root_.RingHom.comp_apply (iterateFrobenius B p s),
      ← iterateFrobenius_add]

/-- Iterates of `PaperLib.Module.frobBaseChange` on `1 ⊗ₜ m`. -/
theorem frobBaseChange_iterate_one_tmul (B : Type*) [CommRing B] [CharP B p] [Algebra A B]
    (Φ : M →ₛₗ[iterateFrobenius A p s] M) (n : ℕ) (m : M) :
    (frobBaseChange B Φ)^[n] ((1 : B) ⊗ₜ[A] m) = (1 : B) ⊗ₜ[A] Φ^[n] m := by
  simp only [frobBaseChange_iterate_tmul, map_one]

end BaseChange

section SplittingDescent

/-- **Uniqueness of Frobenius splitting (injective form)**: if `L` is `Φ`-invariant and `Φ` is
injective on `L`, then `L ⊓ frobNilSubmodule Φ = ⊥`. -/
theorem inf_frobNilSubmodule_eq_bot_of_injective {A : Type*} [Semiring A]
    {M : Type*} [AddCommMonoid M] [Module A M] {σ : A →+* A} (Φ : M →ₛₗ[σ] M)
    {L : Submodule A M} (hinv : ∀ x ∈ L, Φ x ∈ L) (hinj : ∀ x ∈ L, Φ x = 0 → x = 0) :
    L ⊓ frobNilSubmodule Φ = ⊥ := by
  rw [eq_bot_iff]; rintro x ⟨hxL, n, hn⟩; revert x
  induction n with
  | zero => intro x _ hn; exact hn
  | succ n ih =>
    intro x hxL hn; rw [Function.iterate_succ_apply] at hn; exact hinj x hxL (ih (hinv x hxL) hn)

/-- **Uniqueness of Frobenius splitting (iterate form)**: if `L` is `Φ`-invariant and `Φ^[N]` is
injective on `L` for some `N ≠ 0`, then `L ⊓ frobNilSubmodule Φ = ⊥`. -/
theorem inf_frobNilSubmodule_eq_bot_of_iterate_injective {A : Type*} [Semiring A]
    {M : Type*} [AddCommMonoid M] [Module A M] {σ : A →+* A} (Φ : M →ₛₗ[σ] M)
    {L : Submodule A M} (hinv : ∀ x ∈ L, Φ x ∈ L) {N : ℕ} (hN : N ≠ 0)
    (hinj : ∀ x ∈ L, Φ^[N] x = 0 → x = 0) : L ⊓ frobNilSubmodule Φ = ⊥ := by
  refine inf_frobNilSubmodule_eq_bot_of_injective Φ hinv fun x hxL hx0 ↦ hinj x hxL ?_
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN
  rw [Function.iterate_succ_apply, hx0, semilinear_iterate_zero]

private theorem iterate_basis_of_basis {A : Type*} [CommRing A]
    {M : Type*} [AddCommGroup M] [Module A M] {σ : A →+* A} (Φ : M →ₛₗ[σ] M)
    {L : Submodule A M} (hinv : ∀ x ∈ L, Φ x ∈ L) {k : ℕ} (bL : Basis (Fin k) A L)
    {N : ℕ} (hN : N ≠ 0) (hbN : ∃ bL' : Basis (Fin k) A L, ∀ i, (bL' i : M) = Φ^[N] (bL i)) :
    ∀ K : ℕ, ∃ bLK : Basis (Fin k) A L, ∀ i, (bLK i : M) = Φ^[K] (bL i) := by
  classical
  let ΦL := restrictInvariant Φ hinv
  let C : Matrix (Fin k) (Fin k) A := fun i j ↦ bL.repr (ΦL (bL i)) j
  let mat : ℕ → Matrix (Fin k) (Fin k) A := Nat.rec 1 (fun _ Mn ↦ Mn.map σ * C)
  have hmat : ∀ n i, ΦL^[n] (bL i) = ∑ j, mat n i j • bL j := fun n ↦ by
    induction n with
    | zero => intro i; simp [mat, Matrix.one_apply]
    | succ n ih =>
      intro i; rw [Function.iterate_succ_apply', ih, map_sum]; simp only [map_smulₛₗ]
      have hΦL_b : ∀ j, ΦL (bL j) = ∑ l, C j l • bL l := fun j ↦ (bL.sum_repr (ΦL (bL j))).symm
      simp_rw [hΦL_b, Finset.smul_sum, smul_smul]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun l _ ↦ by rw [← Finset.sum_smul]; rfl
  obtain ⟨bL', hbL'⟩ := hbN
  let Q : Matrix (Fin k) (Fin k) A := fun i j ↦ bL'.repr (bL i) j
  have hMQ : mat N * Q = 1 := by
    ext i l; have hval := congrArg (fun x : L ↦ bL'.repr x l) (show bL' i = ∑ j, mat N i j • bL j
      by rw [← Subtype.ext ((restrictInvariant_iterate Φ hinv N (bL i)).trans (hbL' i).symm), hmat])
    rw [bL'.repr_self, map_sum] at hval
    have hval' : (Finsupp.single i (1 : A)) l = ∑ j, bL'.repr (mat N i j • bL j) l := by
      simpa using hval
    have hsum : (∑ j, bL'.repr (mat N i j • bL j) l) = ∑ j, mat N i j * Q j l :=
      Finset.sum_congr rfl fun j _ ↦ by simp [Q, map_smul, smul_eq_mul]
    rw [Matrix.mul_apply, ← hsum, ← hval']; simp [Matrix.one_apply, Finsupp.single_apply]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN
  have hdetC : IsUnit C.det := isUnit_of_mul_isUnit_right
    (by rw [← Matrix.det_mul]; exact Matrix.isUnit_det_of_right_inverse hMQ)
  have hdetK : ∀ K, IsUnit (mat K).det := fun K ↦ by
    induction K with
    | zero => simp [mat]
    | succ K ih =>
      change IsUnit ((mat K).map σ * C).det
      rw [Matrix.det_mul,
        show ((mat K).map σ).det = σ (mat K).det from (_root_.RingHom.map_det σ _).symm]
      exact (_root_.RingHom.isUnit_map σ ih).mul hdetC
  intro K; let M' := (mat K).transpose; have hM' := Matrix.isUnit_det_transpose (mat K) (hdetK K)
  let eL : L ≃ₗ[A] L := Matrix.toLinOfInv (v₁ := bL) (v₂ := bL)
    (Matrix.mul_nonsing_inv M' hM') (Matrix.nonsing_inv_mul M' hM')
  refine ⟨bL.map eL, fun i ↦ ?_⟩
  rw [← restrictInvariant_iterate Φ hinv K (bL i)]; congr 1
  change Matrix.toLin bL bL M' (bL i) = ΦL^[K] (bL i); rw [Matrix.toLin_self, hmat K]; simp [M']

/-- **Uniqueness of Frobenius splitting (basis form)**: if `L` is `Φ`-invariant, `σ` is
injective, and `Φ^[N]` (`N ≠ 0`) maps a finite basis of `L` to a basis of `L`, then
`L ⊓ frobNilSubmodule Φ = ⊥`. -/
theorem inf_frobNilSubmodule_eq_bot_of_basis {A : Type*} [CommRing A]
    {M : Type*} [AddCommGroup M] [Module A M] {σ : A →+* A} (hσ : Function.Injective σ)
    (Φ : M →ₛₗ[σ] M) {L : Submodule A M} (hinv : ∀ x ∈ L, Φ x ∈ L) {k : ℕ}
    (bL : Basis (Fin k) A L) {N : ℕ} (hN : N ≠ 0)
    (hbN : ∃ bL' : Basis (Fin k) A L, ∀ i, (bL' i : M) = Φ^[N] (bL i)) :
    L ⊓ frobNilSubmodule Φ = ⊥ := by
  obtain ⟨bL', hbL'⟩ := hbN
  refine inf_frobNilSubmodule_eq_bot_of_iterate_injective Φ hinv hN fun x hxL hxN ↦ ?_
  let ΦL := restrictInvariant Φ hinv
  have h0 : ∑ i, σ^[N] (bL.repr ⟨x, hxL⟩ i) • bL' i = 0 := by
    have := congrArg ΦL^[N] (bL.sum_repr ⟨x, hxL⟩).symm
    rw [show ΦL^[N] ⟨x, hxL⟩ = 0 from Subtype.ext (by
      dsimp only [ΦL]; rw [restrictInvariant_iterate]; exact hxN), semilinear_iterate_sum] at this
    simp_rw [semilinear_iterate_smul, show ∀ i, ΦL^[N] (bL i) = bL' i from
      fun i ↦ Subtype.ext ((restrictInvariant_iterate Φ hinv N (bL i)).trans (hbL' i).symm)] at this
    exact this.symm
  have hσ0 : ∀ n, σ^[n] 0 = 0 := fun n ↦ by
    induction n with | zero => rfl | succ n ih => rw [Function.iterate_succ_apply', ih, map_zero]
  have hcoeff : ∀ i, bL.repr ⟨x, hxL⟩ i = 0 := fun i ↦ hσ.iterate N (by
    have hrep := congrArg (fun y : L ↦ bL'.repr y i) h0
    rw [Basis.repr_sum_self, map_zero, Finsupp.zero_apply] at hrep; exact hrep.trans (hσ0 N).symm)
  exact congrArg Subtype.val (show (⟨x, hxL⟩ : L) = 0 by rw [← bL.sum_repr ⟨x, hxL⟩]; simp [hcoeff])

private theorem basis_replace_head {A : Type*} [CommRing A] {M : Type*} [AddCommGroup M]
    [Module A M] {L : Submodule A M} {t k : ℕ} (hk : k ≤ t) (e : Basis (Fin t) A M)
    (bL : Basis (Fin k) A L) (hbL : ∀ i : Fin k, (bL i : M) = e (Fin.castLE hk i))
    (bLK : Basis (Fin k) A L) :
    ∃ e' : Basis (Fin t) A M, (∀ i : Fin k, e' (Fin.castLE hk i) = (bLK i : M)) ∧
      (∀ j : Fin t, k ≤ j.1 → e' j = e j) := by
  classical
  let v : Fin t → M := fun j ↦ if hj : j.1 < k then (bLK ⟨j.1, hj⟩ : M) else e j
  have hv_lt : ∀ i : Fin k, v (Fin.castLE hk i) = (bLK i : M) := fun i ↦ by simp [v, i.isLt]
  have hv_ge : ∀ j : Fin t, k ≤ j.1 → v j = e j := fun j hj ↦ by simp [v, Nat.not_lt_of_ge hj]
  let s : Finset (Fin t) := Finset.univ.filter (fun j : Fin t ↦ j.1 < k)
  have hsplit : ∀ (g : Fin t → M),
      ∑ j : Fin t, g j = (∑ i : Fin k, g (Fin.castLE hk i)) + ∑ j ∈ sᶜ, g j := fun g ↦ by
    rw [← Finset.sum_add_sum_compl s g]; congr 1
    exact (Finset.sum_bij (fun (i : Fin k) _ ↦ Fin.castLE hk i)
      (fun i _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt⟩)
      (fun _ _ _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
      (fun j hj ↦ ⟨⟨j.1, (Finset.mem_filter.mp hj).2⟩, Finset.mem_univ _, rfl⟩)
      (fun _ _ ↦ rfl)).symm
  have hlin : LinearIndependent A v := (Fintype.linearIndependent_iff).mpr fun c hc ↦ by
    let l : L := ∑ i : Fin k, c (Fin.castLE hk i) • bLK i
    let d : Fin k → A := fun i ↦ bL.repr l i
    have hl_eq : (l : M) = ∑ i : Fin k, d i • e (Fin.castLE hk i) := by
      simpa only [d, Submodule.coe_sum, SetLike.val_smul, hbL] using
        congrArg Subtype.val (bL.sum_repr l).symm
    let c' : Fin t → A := fun j ↦ if hj : j.1 < k then d ⟨j.1, hj⟩ else c j
    have hce0 : ∑ j : Fin t, c' j • e j = 0 := by
      rw [hsplit]; simp only [c', Fin.val_castLE, Fin.is_lt, ↓reduceDIte, ← hl_eq]
      have h2 := hsplit (fun j ↦ c j • v j); simp only [hv_lt] at h2
      have htail : ∑ j ∈ sᶜ, c' j • e j = ∑ j ∈ sᶜ, c j • v j := Finset.sum_congr rfl fun j hj ↦ by
        simp only [s, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and] at hj
        simp only [c', hv_ge j (Nat.le_of_not_lt hj), hj, ↓reduceDIte]
      rw [htail]; simpa [l, Submodule.coe_sum, ← h2] using hc
    have hc'0 := (Fintype.linearIndependent_iff.mp e.linearIndependent) c' hce0
    have hl0 : l = 0 := by
      rw [← bL.sum_repr l]; exact Finset.sum_eq_zero fun i _ ↦ by
        simp [d, show d i = 0 by simpa [c', i.isLt] using hc'0 (Fin.castLE hk i)]
    have hc_lt := (Fintype.linearIndependent_iff.mp bLK.linearIndependent) _ hl0
    intro j
    by_cases hj : j.1 < k
    · exact hc_lt ⟨j.1, hj⟩
    · simpa [c', hj] using hc'0 j
  have hspan : ⊤ ≤ Submodule.span A (Set.range v) := by
    rw [← e.span_eq, Submodule.span_le]; rintro _ ⟨j, rfl⟩
    by_cases hj : j.1 < k
    · have hmemL : e j ∈ L := (hbL ⟨j.1, hj⟩) ▸ (bL ⟨j.1, hj⟩).2
      have hrep : e j = ∑ i, bLK.repr ⟨e j, hmemL⟩ i • (bLK i : M) := by
        have h1 := congrArg Subtype.val (bLK.sum_repr ⟨e j, hmemL⟩).symm
        simpa only [Submodule.coe_sum, SetLike.val_smul] using h1
      rw [hrep]; exact Submodule.sum_mem _ fun i _ ↦
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨Fin.castLE hk i, hv_lt i⟩)
    · rw [← hv_ge j (Nat.le_of_not_lt hj)]; exact Submodule.subset_span ⟨j, rfl⟩
  exact ⟨Basis.mk hlin hspan, fun i ↦ by simp [hv_lt], fun j hj ↦ by simp [hv_ge j hj]⟩

/-- **Zink's splitting descent (descent direction)**: if `A →+* B` is
Frobenius root-closed at `p`, `M` is finite free over `A` with basis `e : Fin t → M` whose first
`k ≤ t` vectors form a basis `bL` of a `Φ`-invariant submodule `L`, `Φ^[N]` sends `bL` to a basis
of `L` and `M` into `L`, then `L_B ⊔ (B ⊗ M)^{nil} = B ⊗ M` implies `L ⊔ M^{nil} = M`. -/
theorem sup_frobNilSubmodule_eq_top_of_baseChange {A B : Type*} [CommRing A] [CommRing B]
    {p : ℕ} [Fact p.Prime] [CharP A p] [CharP B p] [Algebra A B]
    (hf : RingHom.IsFrobeniusRootClosed p (algebraMap A B)) {s : ℕ}
    {M : Type*} [AddCommGroup M] [Module A M] (Φ : M →ₛₗ[iterateFrobenius A p s] M)
    {L : Submodule A M} (hinv : ∀ x ∈ L, Φ x ∈ L)
    {t k : ℕ} (hk : k ≤ t) (e : Basis (Fin t) A M) (bL : Basis (Fin k) A L)
    (hbL : ∀ i : Fin k, (bL i : M) = e (Fin.castLE hk i))
    {N : ℕ} (hbN : ∃ bL' : Basis (Fin k) A L, ∀ i : Fin k, (bL' i : M) = Φ^[N] (bL i))
    (hMN : ∀ m : M, Φ^[N] m ∈ L)
    (hB : L.baseChange B ⊔ frobNilSubmodule (frobBaseChange B Φ) = ⊤) :
    L ⊔ frobNilSubmodule Φ = ⊤ := by
  rw [eq_top_iff]; intro m _
  by_cases hN0 : N = 0; · subst hN0; exact Submodule.mem_sup_left (hMN m)
  -- Step 1: Decompose `1 ⊗ m = z_B + g` over `B` and choose `K = N + N₁` killing `g`.
  obtain ⟨_, ⟨z, rfl⟩, g, hg_nil, hsum⟩ := Submodule.mem_sup.mp (hB ▸ Submodule.mem_top :
    (1 : B) ⊗ₜ[A] m ∈ L.baseChange B ⊔ frobNilSubmodule (frobBaseChange B Φ))
  obtain ⟨N₁, hgN₁⟩ := (mem_frobNilSubmodule_iff (frobBaseChange B Φ)).mp hg_nil
  let bLB := bL.baseChange B; let b : Fin k → B := fun i ↦ bLB.repr z i
  have hlB_eq : L.subtype.baseChange B z = ∑ i : Fin k, b i ⊗ₜ[A] (bL i : M) := by
    conv_lhs => rw [← bLB.sum_repr z]
    rw [map_sum]; exact Finset.sum_congr rfl fun i _ ↦ by
      rw [map_smul, Basis.baseChange_apply, LinearMap.baseChange_tmul, Submodule.coe_subtype,
        TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  let K := N + N₁
  have hgK : (frobBaseChange B Φ)^[K] g = 0 := by
    rw [show K = N + N₁ from rfl, Function.iterate_add_apply, hgN₁, semilinear_iterate_zero]
  have hKmL : Φ^[K] m ∈ L := by
    rw [show K = N₁ + N from add_comm N N₁, Function.iterate_add_apply]
    have hmN := hMN m; clear hsum hgN₁ hgK
    induction N₁ with
    | zero => exact hmN
    | succ N₁ ih => rw [Function.iterate_succ_apply']; exact hinv _ ih
  -- Step 2: Apply `Φ_B^[K]` and compare coefficients in the basis `(Φ^[K](bL i))` of `L`.
  obtain ⟨bLK, hbLK⟩ := iterate_basis_of_basis Φ hinv bL hN0 hbN K
  let a : Fin k → A := fun i ↦ bLK.repr ⟨Φ^[K] m, hKmL⟩ i
  have hΦKm : Φ^[K] m = ∑ i : Fin k, a i • Φ^[K] (bL i : M) := by
    have h1 := congrArg Subtype.val (bLK.sum_repr ⟨Φ^[K] m, hKmL⟩).symm
    rw [Submodule.coe_sum] at h1; simpa [a, hbLK] using h1
  have hcomp_tens : ∑ i : Fin k, (algebraMap A B (a i)) ⊗ₜ[A] Φ^[K] (bL i : M) =
      ∑ i : Fin k, (iterateFrobenius B p (s * K) (b i)) ⊗ₜ[A] Φ^[K] (bL i : M) := by
    have h1 := congrArg (frobBaseChange B Φ)^[K] hsum
    rw [frobBaseChange_iterate_one_tmul, semilinear_iterate_add, hgK, add_zero, hlB_eq,
      semilinear_iterate_sum] at h1
    simp_rw [frobBaseChange_iterate_tmul] at h1; rw [hΦKm, TensorProduct.tmul_sum] at h1
    simp_rw [← TensorProduct.smul_tmul, Algebra.smul_def, mul_one] at h1; exact h1.symm
  obtain ⟨e', he'_lt, _⟩ := basis_replace_head hk e bL hbL bLK; let e'B := e'.baseChange B
  have ha_eq : ∀ i : Fin k, algebraMap A B (a i) = b i ^ p ^ (s * K) := fun i ↦ by
    have htmul : ∀ (c : Fin k → B), ∑ j : Fin k, c j ⊗ₜ[A] Φ^[K] (bL j : M) =
        ∑ j : Fin k, c j • e'B (Fin.castLE hk j) := fun c ↦ Finset.sum_congr rfl fun j _ ↦ by
      rw [← show (1 : B) ⊗ₜ[A] Φ^[K] (bL j : M) = e'B (Fin.castLE hk j) by
        simp [e'B, he'_lt j, hbLK j], TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    have h1 := congrArg (fun x ↦ e'B.repr x (Fin.castLE hk i)) hcomp_tens
    rw [htmul, htmul] at h1
    have hcsum : ∀ (c : Fin k → B),
        e'B.repr (∑ j : Fin k, c j • e'B (Fin.castLE hk j)) (Fin.castLE hk i) = c i := fun c ↦ by
      have hinj_c : Function.Injective (Fin.castLE hk) :=
        fun _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h)
      simp [map_sum, Basis.repr_self, Finsupp.single_apply, hinj_c.eq_iff]
    rw [hcsum, hcsum] at h1; simpa [iterateFrobenius_def] using h1
  -- Step 3: Descend `b i` to `a₀ i : A` via Frobenius root-closedness and lift `l₀ ∈ L`.
  choose a₀ ha₀ using fun i ↦ hf.mem_range_of_pow_prime_pow ⟨a i, ha_eq i⟩
  let l₀ : M := ∑ i : Fin k, a₀ i • (bL i : M)
  have hlB_l₀ : L.subtype.baseChange B z = (1 : B) ⊗ₜ[A] l₀ := by
    rw [hlB_eq, TensorProduct.tmul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by
      rw [← ha₀ i, ← mul_one (algebraMap A B (a₀ i)), ← Algebra.smul_def, TensorProduct.smul_tmul]
  have h1_nil : (1 : B) ⊗ₜ[A] Φ^[N₁] (m - l₀) = 0 := by
    rw [← frobBaseChange_iterate_one_tmul B Φ N₁ (m - l₀), ← show g = (1 : B) ⊗ₜ[A] (m - l₀) by
      rw [TensorProduct.tmul_sub, ← hlB_l₀]; exact eq_sub_of_add_eq' hsum, hgN₁]
  have hm_nil : m - l₀ ∈ frobNilSubmodule Φ := ⟨N₁, by
    let eB := e.baseChange B
    rw [← e.sum_repr (Φ^[N₁] (m - l₀))]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hrepr : (1 : B) ⊗ₜ[A] Φ^[N₁] (m - l₀) =
        ∑ i : Fin t, algebraMap A B (e.repr (Φ^[N₁] (m - l₀)) i) • eB i := by
      conv_lhs => rw [← e.sum_repr (Φ^[N₁] (m - l₀)), TensorProduct.tmul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by
        rw [← TensorProduct.smul_tmul, Algebra.smul_def, mul_one, Basis.baseChange_apply,
          TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    have hcoeff := congrArg (fun x ↦ eB.repr x j) (hrepr.symm.trans h1_nil)
    rw [Basis.repr_sum_self, map_zero, Finsupp.zero_apply] at hcoeff
    rw [hf.1 (hcoeff.trans (map_zero (algebraMap A B)).symm), zero_smul]⟩
  rw [show m = l₀ + (m - l₀) by abel]
  exact Submodule.add_mem_sup (Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (bL i).2) hm_nil

/-- **Base-change ascent of Frobenius splitting**: if `M = L ⊔ M^{nil}`, then
`B ⊗ M = L_B ⊔ (B ⊗ M)^{nil}` for every `A`-algebra `B`. -/
theorem sup_frobNilSubmodule_baseChange_eq_top {A B : Type*} [CommRing A] [CommRing B]
    {p : ℕ} [Fact p.Prime] [CharP A p] [CharP B p] [Algebra A B] {s : ℕ}
    {M : Type*} [AddCommGroup M] [Module A M] (Φ : M →ₛₗ[iterateFrobenius A p s] M)
    {L : Submodule A M} (hM : L ⊔ frobNilSubmodule Φ = ⊤) :
    L.baseChange B ⊔ frobNilSubmodule (frobBaseChange B Φ) = ⊤ := by
  have hle : (frobNilSubmodule Φ).baseChange B ≤ frobNilSubmodule (frobBaseChange B Φ) := by
    rw [Submodule.baseChange_le_iff_le_comap]; intro m ⟨N, hN⟩
    exact ⟨N, by change (frobBaseChange B Φ)^[N] ((1 : B) ⊗ₜ[A] m) = 0; simp [hN]⟩
  have hsup : L.baseChange B ⊔ (frobNilSubmodule Φ).baseChange B = ⊤ := by
    rw [← Submodule.baseChange_sup, hM, Submodule.baseChange_top]
  exact top_le_iff.mp (hsup ▸ sup_le_sup_left hle _)

/-- **Equivalence form of Zink's splitting descent**: under the
hypotheses of `sup_frobNilSubmodule_eq_top_of_baseChange`, `L ⊔ M^{nil} = M` iff
`L_B ⊔ (B ⊗ M)^{nil} = B ⊗ M`. -/
theorem sup_frobNilSubmodule_eq_top_iff_baseChange {A B : Type*} [CommRing A] [CommRing B]
    {p : ℕ} [Fact p.Prime] [CharP A p] [CharP B p] [Algebra A B]
    (hf : RingHom.IsFrobeniusRootClosed p (algebraMap A B)) {s : ℕ}
    {M : Type*} [AddCommGroup M] [Module A M] (Φ : M →ₛₗ[iterateFrobenius A p s] M)
    {L : Submodule A M} (hinv : ∀ x ∈ L, Φ x ∈ L)
    {t k : ℕ} (hk : k ≤ t) (e : Basis (Fin t) A M) (bL : Basis (Fin k) A L)
    (hbL : ∀ i : Fin k, (bL i : M) = e (Fin.castLE hk i))
    {N : ℕ} (hbN : ∃ bL' : Basis (Fin k) A L, ∀ i : Fin k, (bL' i : M) = Φ^[N] (bL i))
    (hMN : ∀ m : M, Φ^[N] m ∈ L) :
    L ⊔ frobNilSubmodule Φ = ⊤ ↔ L.baseChange B ⊔ frobNilSubmodule (frobBaseChange B Φ) = ⊤ :=
  ⟨sup_frobNilSubmodule_baseChange_eq_top Φ,
    sup_frobNilSubmodule_eq_top_of_baseChange hf Φ hinv hk e bL hbL hbN hMN⟩

/-- **Direct-sum splitting descent**: when `A` is reduced, `N ≠ 0`, and
`L_B ⊔ (B ⊗ M)^{nil} = B ⊗ M`, `L` and `frobNilSubmodule Φ` are complements (`M = L ⊕ M^{nil}`). -/
theorem isCompl_frobNilSubmodule_of_baseChange {A B : Type*} [CommRing A] [CommRing B]
    {p : ℕ} [hp : Fact p.Prime] [CharP A p] [CharP B p] [IsReduced A] [Algebra A B]
    (hf : RingHom.IsFrobeniusRootClosed p (algebraMap A B)) {s : ℕ}
    {M : Type*} [AddCommGroup M] [Module A M] (Φ : M →ₛₗ[iterateFrobenius A p s] M)
    {L : Submodule A M} (hinv : ∀ x ∈ L, Φ x ∈ L)
    {t k : ℕ} (hk : k ≤ t) (e : Basis (Fin t) A M) (bL : Basis (Fin k) A L)
    (hbL : ∀ i : Fin k, (bL i : M) = e (Fin.castLE hk i))
    {N : ℕ} (hN : N ≠ 0)
    (hbN : ∃ bL' : Basis (Fin k) A L, ∀ i : Fin k, (bL' i : M) = Φ^[N] (bL i))
    (hMN : ∀ m : M, Φ^[N] m ∈ L)
    (hB : L.baseChange B ⊔ frobNilSubmodule (frobBaseChange B Φ) = ⊤) :
    IsCompl L (frobNilSubmodule Φ) := by
  have hσ : Function.Injective (iterateFrobenius A p s) := (injective_iff_map_eq_zero _).mpr
    fun a ha ↦ by
      rw [iterateFrobenius_def] at ha; cases s with | zero => simpa using ha | succ s =>
        exact (isReduced_iff_pow_one_lt (p ^ (s + 1))
          (one_lt_pow₀ hp.out.one_lt (Nat.succ_ne_zero s))).mp ‹IsReduced A› a ha
  refine ⟨disjoint_iff.mpr (inf_frobNilSubmodule_eq_bot_of_basis hσ Φ hinv bL hN hbN),
    codisjoint_iff.mpr (sup_frobNilSubmodule_eq_top_of_baseChange hf Φ hinv hk e bL hbL hbN hMN hB)⟩

end SplittingDescent
end Module

/-! ### 4. Polynomial-to-power-series and Frobenius endomorphism examples -/

namespace Polynomial

open _root_.Polynomial

/-- For every prime `p`, the natural inclusion `(ZMod p)[X] →+* (ZMod p)⟦X⟧` is Frobenius
root-closed at `p`. -/
theorem isFrobeniusRootClosed_coeToPowerSeries (p : ℕ) [hp : Fact p.Prime] :
    RingHom.IsFrobeniusRootClosed p
      (coeToPowerSeries.ringHom : (ZMod p)[X] →+* PowerSeries (ZMod p)) := by
  refine ⟨coe_injective (ZMod p), fun b ⟨a, ha⟩ ↦ ?_⟩
  have _ : ExpChar (ZMod p) p := ExpChar.prime hp.out
  have hpow : b ^ p = b.expand p hp.out.ne_zero := by
    rw [← PowerSeries.map_frobenius_expand p hp.out.ne_zero (f := b),
      show frobenius (ZMod p) p = _root_.RingHom.id (ZMod p) from
        _root_.RingHom.ext fun x ↦ by simp,
      PowerSeries.map_id]; rfl
  refine ⟨b.trunc (a.natDegree + 1), ?_⟩; ext n; rw [coeToPowerSeries.ringHom_apply, coeff_coe]
  by_cases hn : n < a.natDegree + 1
  · simp [PowerSeries.coeff_trunc, hn]
  · rw [PowerSeries.coeff_trunc, ite_eq_right hn]
    have hpn : a.natDegree < p * n := by have hp2 : 2 ≤ p := hp.out.two_le; nlinarith
    rw [show b.coeff n = (b ^ p).coeff (p * n) by rw [hpow, PowerSeries.coeff_expand_mul],
      ← ha, coeToPowerSeries.ringHom_apply, coeff_coe, coeff_eq_zero_of_natDegree_lt hpn]

/-- For every prime `p`, the absolute Frobenius endomorphism of `(ZMod p)[X]` is not Frobenius
root-closed at `p`. -/
theorem not_isFrobeniusRootClosed_frobenius (p : ℕ) [hp : Fact p.Prime] :
    ¬ RingHom.IsFrobeniusRootClosed p (frobenius (ZMod p)[X] p) := by
  intro h; obtain ⟨q, hq⟩ := h.mem_range_of_pow (⟨X, by simp [frobenius_def]⟩ :
    (X : (ZMod p)[X]) ^ p ∈ (frobenius (ZMod p)[X] p).range)
  have hdeg := congrArg natDegree hq
  change (q ^ p).natDegree = (X : (ZMod p)[X]).natDegree at hdeg
  rw [natDegree_pow, natDegree_X] at hdeg
  have := Nat.eq_one_of_mul_eq_one_right hdeg; have := hp.out.two_le; omega

end Polynomial

end PaperLib
