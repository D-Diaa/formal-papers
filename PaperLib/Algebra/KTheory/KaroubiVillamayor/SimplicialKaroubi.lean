/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Data.Nat.Multiplicity
public import Mathlib.Data.Nat.PadicValNat
public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.RingTheory.Polynomial.Basic
public import PaperLib.Algebra.KTheory.KaroubiVillamayor.DeltaSimplicialGroup

import Mathlib.RingTheory.Nakayama
import Mathlib.Tactic.Ring
import TauCeti.NumberTheory.Padics.RingHoms

/-!
# Karoubi Simplex Functoriality, Origin Augmentation, and `ℤ_[r]`-Nakayama Descent

Develops under standard Lean axioms (`[propext, Classical.choice, Quot.sound]`, `0` megatheorems)
universe-polymorphic functoriality of Moore homotopy groups, covariant ring functoriality and
origin basepoint augmentation on the simplicial stable general linear group, unconditional
`ℤ_[r]`-Nakayama surjectivity from finite sources, prime-to-`r` cokernel rescaling, and modular
Adams–Lagrange eigenspace intertwining:

1. **Universe-Polymorphic Functoriality and Uniqueness of `mooreHomotopyMap`**:
   `map_mem_mooreCycles`, `mooreCyclesMap`, `map_mooreBdry_le`, `mooreRels_le_comap`,
   `mooreHomotopyMap`, `mooreHomotopyMap_mk`, and `mooreHomotopyMap_unique`.
2. **Simplicial `GL_∞(Δ^•(R))` Ring Functoriality and Origin Augmentation**:
   `map_comp_baryHom`, `karoubiCoface`, `karoubiCodegen`, `stableGLMap`, `karoubiDeltaGroup`,
   `karoubiDeltaMap`, `karoubiAugHom`, and `stableGLMap_aug_mooreCycle_eq_one`.
3. **Unconditional `ℤ_[r]`-Nakayama Surjectivity, Coprime Cokernel Rescaling, and Lagrange
   Intertwining**:
   `isUnit_padicInt_of_coprime`, `range_closed_padicSmul_of_finite`,
   `surjective_and_finite_of_mod_prime_fg`, `exists_rescaled_coker_of_coprime_multiple`, and
   `adams_lagrange_intertwine`.
-/

public noncomputable section

open Function Matrix
open PaperLib.Algebra.KTheory.KaroubiVillamayor.MooreHomotopy
open PaperLib.Algebra.KTheory.KaroubiVillamayor.DeltaSimplicialGroup
open scoped BigOperators

namespace PaperLib.Algebra.KTheory.KaroubiVillamayor.SimplicialKaroubi

universe u v

/-! ### 1. Universe-Polymorphic Functoriality and Uniqueness of `mooreHomotopyMap` -/

/-- Every `SimplicialGroupHom G H` maps `mooreCycles G n` into `mooreCycles H n`
(`\label{thm:kv-sk-moore}`). -/
theorem map_mem_mooreCycles {G : SimplicialGroup.{u}} {H : SimplicialGroup.{v}}
    (f : SimplicialGroupHom G H) (n : ℕ) {x : G.obj (n + 1)} (hx : x ∈ mooreCycles G n) :
    f.app (n + 1) x ∈ mooreCycles H n := by
  rw [mem_mooreCycles]
  intro j
  rw [← f.comm_face n j x, (mem_mooreCycles G n).mp hx j, map_one]

/-- Induced group homomorphism `mooreCycles G n →* mooreCycles H n` (`\label{thm:kv-sk-moore}`). -/
@[expose] def mooreCyclesMap {G : SimplicialGroup.{u}} {H : SimplicialGroup.{v}}
    (f : SimplicialGroupHom G H) (n : ℕ) :
    mooreCycles G n →* mooreCycles H n where
  toFun x := ⟨f.app (n + 1) x.1, map_mem_mooreCycles f n x.2⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' a b := Subtype.ext (map_mul _ a.1 b.1)

/-- `mooreCyclesMap f n` maps `mooreBdry G n` into `mooreBdry H n` (`\label{thm:kv-sk-moore}`). -/
theorem map_mooreBdry_le {G : SimplicialGroup.{u}} {H : SimplicialGroup.{v}}
    (f : SimplicialGroupHom G H) (n : ℕ) :
    (mooreBdry G n).map (mooreCyclesMap f n) ≤ mooreBdry H n := by
  rintro _ ⟨_, ⟨y, -, rfl⟩, rfl⟩
  have hyH : f.app (n + 2) y.1 ∈ mooreHorns H n := by
    refine ⟨fun j ↦ ?_, ?_⟩
    · rw [← f.comm_face (n + 1) j.succ y.1, y.2.1 j, map_one]
    · rw [← f.comm_face (n + 1) 0 y.1]
      exact map_mem_mooreCycles f n y.2.2
  refine ⟨⟨f.app (n + 2) y.1, hyH⟩, Subgroup.mem_top _, Subtype.ext ?_⟩
  exact (f.comm_face (n + 1) 0 y.1).symm

/-- `mooreCyclesMap f n` maps `mooreRels G n` into `mooreRels H n` (`\label{thm:kv-sk-moore}`). -/
theorem mooreRels_le_comap {G : SimplicialGroup.{u}} {H : SimplicialGroup.{v}}
    (f : SimplicialGroupHom G H) (n : ℕ) :
    mooreRels G n ≤ (mooreRels H n).comap (mooreCyclesMap f n) := by
  have _ : ((mooreRels H n).comap (mooreCyclesMap f n)).Normal :=
    ⟨fun c hc g ↦ by
      rw [Subgroup.mem_comap, map_mul, map_mul, map_inv]
      exact (instMooreNormal H n).conj_mem _ hc _⟩
  refine Subgroup.normalClosure_le_normal ?_
  rintro c (hc | ⟨x, y, rfl⟩)
  · exact Subgroup.subset_normalClosure (Or.inl (map_mooreBdry_le f n ⟨c, hc, rfl⟩))
  · refine Subgroup.subset_normalClosure
      (Or.inr ⟨mooreCyclesMap f n x, mooreCyclesMap f n y, ?_⟩)
    simp only [map_mul, map_inv]

/-- Canonical induced homomorphism `mooreHomotopy G n →+ mooreHomotopy H n`
(`\label{thm:kv-sk-moore}`). -/
@[expose] def mooreHomotopyMap {G : SimplicialGroup.{u}} {H : SimplicialGroup.{v}}
    (f : SimplicialGroupHom G H) (n : ℕ) :
    mooreHomotopy G n →+ mooreHomotopy H n :=
  MonoidHom.toAdditive
    (QuotientGroup.map (mooreRels G n) (mooreRels H n)
      (mooreCyclesMap f n) (mooreRels_le_comap f n))

/-- Evaluation of `mooreHomotopyMap f n` on a Moore cycle class (`\label{thm:kv-sk-moore}`). -/
@[simp]
theorem mooreHomotopyMap_mk {G : SimplicialGroup.{u}} {H : SimplicialGroup.{v}}
    (f : SimplicialGroupHom G H) (n : ℕ) (x : mooreCycles G n) :
    mooreHomotopyMap f n (Additive.ofMul (QuotientGroup.mk x)) =
      Additive.ofMul (QuotientGroup.mk (mooreCyclesMap f n x)) :=
  rfl

/-- Uniqueness of `mooreHomotopyMap f n`: any additive homomorphism acting by `f.app (n + 1)` on
Moore cycle representatives coincides with `mooreHomotopyMap f n` (`\label{thm:kv-sk-moore}`). -/
theorem mooreHomotopyMap_unique
    {G : SimplicialGroup.{u}} {H : SimplicialGroup.{v}} (f : SimplicialGroupHom G H) (n : ℕ)
    {φ : mooreHomotopy G n →+ mooreHomotopy H n}
    (hφ : ∀ x : mooreCycles G n,
      ∃ hx : f.app (n + 1) x.1 ∈ mooreCycles H n,
        φ (Additive.ofMul (QuotientGroup.mk x)) =
          Additive.ofMul (QuotientGroup.mk ⟨f.app (n + 1) x.1, hx⟩)) :
    φ = mooreHomotopyMap f n := by
  ext q
  obtain ⟨c, rfl⟩ : ∃ c : mooreCycles G n ⧸ mooreRels G n, Additive.ofMul c = q :=
    ⟨Additive.toMul q, rfl⟩
  induction c using QuotientGroup.induction_on with
  | H x =>
    obtain ⟨_, hval⟩ := hφ x
    rw [hval, mooreHomotopyMap_mk]
    rfl

/-! ### 2. Karoubi–Villamayor Simplicial `GL_∞(Δ^•(R))` and Origin Augmentation -/

/-- Naturality `(MvPolynomial.map φ).comp (baryHom A θ) = (baryHom B θ).comp (MvPolynomial.map φ)`
along any ring homomorphism `φ : A →+* B` (`\label{thm:kv-sk-karoubi}`). -/
theorem map_comp_baryHom {A B : Type u} [CommRing A] [CommRing B] (φ : A →+* B)
    {p q : ℕ} (θ : Fin (p + 1) →o Fin (q + 1)) :
    (MvPolynomial.map φ).comp (baryHom A θ) = (baryHom B θ).comp (MvPolynomial.map φ) := by
  apply MvPolynomial.ringHom_ext'
  · ext a
    simp
  · intro b
    rw [RingHom.comp_apply, baryHom_gen, RingHom.comp_apply, MvPolynomial.map_X, baryHom_gen,
      map_add, map_sum]
    congr 1
    · by_cases h0 : b.val < (θ 0).val
      · simp only [h0, ite_true, map_one]
      · simp only [h0, ite_false, map_zero]
    · refine Finset.sum_congr rfl fun c _ ↦ ?_
      by_cases hc : (θ c.castSucc).val ≤ b.val ∧ b.val < (θ c.succ).val
      · simp only [hc, and_self, ite_true, MvPolynomial.map_X]
      · simp only [hc, ite_false, map_zero]

/-- Monotone `j`-th coface order embedding `Fin (k + 1) →o Fin (k + 2)` skipping `j`
(`\label{thm:kv-sk-karoubi}`). -/
@[expose] def karoubiCoface (k : ℕ) (j : Fin (k + 2)) : Fin (k + 1) →o Fin (k + 2) :=
  cofaceOrder k j

/-- Monotone `j`-th codegeneracy order map `Fin (k + 2) →o Fin (k + 1)`
(`\label{thm:kv-sk-karoubi}`). -/
@[expose] def karoubiCodegen (k : ℕ) (j : Fin (k + 1)) : Fin (k + 2) →o Fin (k + 1) :=
  codegenOrder k j

/-- Functorial group homomorphism on `StableGeneralLinearGroup` induced by `φ : A →+* B`
(`\label{thm:kv-sk-karoubi}`). -/
@[expose] def stableGLMap {A B : Type u} [Ring A] [Ring B] (φ : A →+* B) :
    TauCeti.StableGeneralLinearGroup A →* TauCeti.StableGeneralLinearGroup B :=
  stableMap φ

/-- Identity law `stableGLMap (RingHom.id A) = MonoidHom.id _` (`\label{thm:kv-sk-karoubi}`). -/
@[simp]
theorem stableGLMap_id (A : Type u) [Ring A] :
    stableGLMap (RingHom.id A) = MonoidHom.id (TauCeti.StableGeneralLinearGroup A) :=
  stableMap_id A

/-- Composition law `(stableGLMap ψ).comp (stableGLMap φ) = stableGLMap (ψ.comp φ)`
(`\label{thm:kv-sk-karoubi}`). -/
theorem stableGLMap_comp {A B C : Type u} [Ring A] [Ring B] [Ring C]
    (ψ : B →+* C) (φ : A →+* B) :
    (stableGLMap ψ).comp (stableGLMap φ) = stableGLMap (ψ.comp φ) :=
  stableMap_comp ψ φ

/-- Simplicial stable general linear group `k ↦ GL_∞(Δ^k(R))` (`\label{thm:kv-sk-karoubi}`). -/
@[expose] def karoubiDeltaGroup (R : Type u) [CommRing R] : SimplicialGroup.{u} :=
  deltaGroup R

/-- Covariant `SimplicialGroupHom` on `karoubiDeltaGroup` induced by `φ : A →+* B`
(`\label{thm:kv-sk-karoubi}`). -/
@[expose] def karoubiDeltaMap {A B : Type u} [CommRing A] [CommRing B] (φ : A →+* B) :
    SimplicialGroupHom (karoubiDeltaGroup A) (karoubiDeltaGroup B) where
  app k := stableGLMap (MvPolynomial.map φ)
  comm_face k j x := by
    let xGL : TauCeti.StableGeneralLinearGroup (MvPolynomial (Fin (k + 1)) A) := x
    have h₁ := DFunLike.congr_fun
      (stableGLMap_comp (MvPolynomial.map φ) (baryHom A (karoubiCoface k j))) xGL
    have h₂ := DFunLike.congr_fun
      (stableGLMap_comp (baryHom B (karoubiCoface k j)) (MvPolynomial.map φ)) xGL
    dsimp only [MonoidHom.comp_apply] at h₁ h₂
    change (stableGLMap (MvPolynomial.map φ)) ((stableGLMap (baryHom A (karoubiCoface k j))) xGL) =
      (stableGLMap (baryHom B (karoubiCoface k j))) ((stableGLMap (MvPolynomial.map φ)) xGL)
    rw [h₁, h₂, map_comp_baryHom]

/-- Origin evaluation ring homomorphism `MvPolynomial (Fin k) R →+* R` sending every `X_b` to `0`
(`\label{thm:kv-sk-aug}`). -/
@[expose] def karoubiAugHom (R : Type u) [CommRing R] (k : ℕ) : MvPolynomial (Fin k) R →+* R :=
  MvPolynomial.eval 0

/-- Origin augmentation vanishes (`= 1`) on every Moore cycle
`x ∈ mooreCycles (karoubiDeltaGroup R) n` (`\label{thm:kv-sk-aug}`). -/
theorem stableGLMap_aug_mooreCycle_eq_one (R : Type u) [CommRing R] (n : ℕ)
    (x : mooreCycles (karoubiDeltaGroup R) n) :
    stableGLMap (karoubiAugHom R (n + 1)) x.1 = 1 := by
  have haug : (karoubiAugHom R n).comp (baryHom R (karoubiCoface n (Fin.last (n + 1)))) =
      karoubiAugHom R (n + 1) := by
    apply MvPolynomial.ringHom_ext'
    · ext r
      unfold karoubiAugHom
      simp
    · intro b
      rw [RingHom.comp_apply, baryHom_gen, karoubiAugHom, karoubiAugHom, MvPolynomial.eval_X,
        Pi.zero_apply, map_add, map_sum]
      have h0 : ((karoubiCoface n (Fin.last (n + 1))) 0).val = 0 := by
        change ((Fin.last (n + 1)).succAbove 0).val = 0
        rw [Fin.succAbove_of_castSucc_lt _ _ (Fin.castSucc_lt_last 0), Fin.val_castSucc,
          Fin.val_zero]
      have hnot0 : ¬ (b.val < ((karoubiCoface n (Fin.last (n + 1))) 0).val) := by
        rw [h0]
        exact Nat.not_lt_zero b.val
      simp only [hnot0, ite_false, map_zero, zero_add]
      refine Finset.sum_eq_zero fun c _ ↦ ?_
      by_cases hc : ((karoubiCoface n (Fin.last (n + 1))) c.castSucc).val ≤ b.val ∧
          b.val < ((karoubiCoface n (Fin.last (n + 1))) c.succ).val
      · simp only [hc, and_self, ite_true, MvPolynomial.eval_X, Pi.zero_apply]
      · simp only [hc, ite_false, map_zero]
  let xGL : TauCeti.StableGeneralLinearGroup (MvPolynomial (Fin (n + 1)) R) := x.1
  have hfaceGL : stableGLMap (baryHom R (karoubiCoface n (Fin.last (n + 1)))) xGL = 1 :=
    (mem_mooreCycles (karoubiDeltaGroup R) n).mp x.2 (Fin.last (n + 1))
  have hcomp := DFunLike.congr_fun
    (stableGLMap_comp (karoubiAugHom R n) (baryHom R (karoubiCoface n (Fin.last (n + 1))))) xGL
  dsimp only [MonoidHom.comp_apply] at hcomp
  change stableGLMap (karoubiAugHom R (n + 1)) xGL = 1
  rw [← haug, ← hcomp, hfaceGL, map_one]

/-! ### 3. `ℤ_[r]`-Nakayama Surjectivity, Coprime Rescaling, and Lagrange Intertwining -/

/-- Prime-coprime natural numbers cast to units in `ℤ_[r]` (`\label{thm:kv-sk-nakayama}`). -/
theorem isUnit_padicInt_of_coprime (r : ℕ) [Fact r.Prime] {q : ℕ} (hcop : Nat.Coprime q r) :
    IsUnit (q : ℤ_[r]) :=
  PadicInt.isUnit_iff.mpr (PadicInt.norm_natCast_eq_one_iff.mpr hcop.symm)

/-- The additive image `ch.range` of any homomorphism from a finite abelian group `K` into a
`ℤ_[r]`-module `H` is closed under `ℤ_[r]`-scalar multiplication (`\label{thm:kv-sk-nakayama}`). -/
theorem range_closed_padicSmul_of_finite (r : ℕ) [hr : Fact r.Prime]
    {K : Type*} {H : Type*} [AddCommGroup K] [Finite K] [AddCommGroup H] [Module ℤ_[r] H]
    (ch : K →+ H) (a : ℤ_[r]) (x : K) :
    a • ch x ∈ ch.range := by
  let _ : Fintype K := Fintype.ofFinite K
  let N : ℕ := Fintype.card K
  have hN_pos : 0 < N := Fintype.card_pos
  have hN_kill : N • ch x = 0 := by
    rw [← map_nsmul, card_nsmul_eq_zero, map_zero]
  let v : ℕ := padicValNat r N
  let q : ℕ := Nat.divMaxPow N r
  have hN_fac : q * r ^ v = N := Nat.divMaxPow_mul_pow_padicValNat r N
  have hcop : Nat.Coprime q r :=
    Nat.Coprime.symm
      (hr.out.coprime_iff_not_dvd.mpr (Nat.not_dvd_divMaxPow hr.out.one_lt hN_pos.ne'))
  obtain ⟨uq, huq⟩ := isUnit_padicInt_of_coprime r hcop
  have hrv_kill : ((r : ℤ_[r]) ^ v) • ch x = 0 := by
    have hq_zero : (q : ℤ_[r]) • (((r : ℤ_[r]) ^ v) • ch x) = 0 := by
      rw [← Nat.cast_pow, Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul, ← mul_nsmul', hN_fac]
      exact hN_kill
    calc ((r : ℤ_[r]) ^ v) • ch x
        = (((uq⁻¹ : ℤ_[r]ˣ) : ℤ_[r]) * (uq : ℤ_[r])) • (((r : ℤ_[r]) ^ v) • ch x) := by
            rw [Units.inv_mul, one_smul]
      _ = ((uq⁻¹ : ℤ_[r]ˣ) : ℤ_[r]) • ((q : ℤ_[r]) • (((r : ℤ_[r]) ^ v) • ch x)) := by
            rw [mul_smul, huq]
      _ = 0 := by rw [hq_zero, smul_zero]
  let k : ℕ := (PadicInt.toZModPow v a).val
  have hmod0 : PadicInt.toZModPow v (a - (k : ℤ_[r])) = 0 := by
    rw [map_sub, map_natCast, ZMod.natCast_zmod_val, sub_self]
  have hmem : a - (k : ℤ_[r]) ∈ Ideal.span {(r : ℤ_[r]) ^ v} := by
    rwa [← PadicInt.ker_toZModPow v, RingHom.mem_ker]
  obtain ⟨b, hb⟩ := Ideal.mem_span_singleton.mp hmem
  have ha_eq : a = (k : ℤ_[r]) + b * (r : ℤ_[r]) ^ v := by
    calc a = (k : ℤ_[r]) + (a - (k : ℤ_[r])) := by ring
      _ = (k : ℤ_[r]) + b * (r : ℤ_[r]) ^ v := by rw [hb, mul_comm]
  refine ⟨k • x, ?_⟩
  rw [ha_eq, add_smul, mul_smul, hrv_kill, smul_zero, add_zero, Nat.cast_smul_eq_nsmul, map_nsmul]

/-- **Unconditional `ℤ_[r]`-Nakayama Surjectivity from Finite Sources**:
if `K` is finite, `H` is a finitely generated `ℤ_[r]`-module, and `H = ch.range + r • H`, then
`ch : K →+ H` is surjective and `H` is finite (`\label{thm:kv-sk-nakayama}`). -/
theorem surjective_and_finite_of_mod_prime_fg (r : ℕ) [Fact r.Prime]
    {K : Type*} {H : Type*} [AddCommGroup K] [Finite K]
    [AddCommGroup H] [Module ℤ_[r] H] [Module.Finite ℤ_[r] H]
    (ch : K →+ H) (hmod : ∀ y : H, ∃ (x : K) (d : H), y = ch x + r • d) :
    Function.Surjective ch ∧ Finite H := by
  let S : Submodule ℤ_[r] H :=
    { carrier := (ch.range : Set H)
      add_mem' := fun ha hb ↦ ch.range.add_mem ha hb
      zero_mem' := ch.range.zero_mem
      smul_mem' := by
        rintro a _ ⟨x, rfl⟩
        exact range_closed_padicSmul_of_finite r ch a x }
  let Q := H ⧸ S
  have hfg : (⊤ : Submodule ℤ_[r] Q).FG := Module.Finite.fg_top
  have hle : (⊤ : Submodule ℤ_[r] Q) ≤ Ideal.span {(r : ℤ_[r])} • ⊤ := by
    intro q _
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective S q
    obtain ⟨x, d, hy⟩ := hmod y
    have hmk : (Submodule.Quotient.mk y : Q) = (r : ℤ_[r]) • (Submodule.Quotient.mk d : Q) := by
      have hx0 : (Submodule.Quotient.mk (ch x) : Q) = 0 :=
        (Submodule.Quotient.mk_eq_zero S).mpr ⟨x, rfl⟩
      rw [hy, Submodule.Quotient.mk_add, hx0, zero_add, ← Submodule.Quotient.mk_smul,
        Nat.cast_smul_eq_nsmul]
    rw [hmk]
    exact Submodule.smul_mem_smul (Ideal.mem_span_singleton_self (r : ℤ_[r])) Submodule.mem_top
  obtain ⟨u, hu_mem, hu_kill⟩ :=
    Submodule.exists_sub_one_mem_and_smul_eq_zero_of_fg_of_le_smul
      (Ideal.span {(r : ℤ_[r])}) (⊤ : Submodule ℤ_[r] Q) hfg hle
  have hmax : u - 1 ∈ IsLocalRing.maximalIdeal ℤ_[r] := by
    rwa [PadicInt.maximalIdeal_eq_span_p]
  have hu : IsUnit u := by
    by_contra hnu
    have hu_in : u ∈ IsLocalRing.maximalIdeal ℤ_[r] :=
      not_not.mp (IsLocalRing.notMem_maximalIdeal.mp.mt hnu)
    have h1_in : (1 : ℤ_[r]) ∈ IsLocalRing.maximalIdeal ℤ_[r] := by
      have h1 : (1 : ℤ_[r]) = u - (u - 1) := by ring
      rw [h1]
      exact (IsLocalRing.maximalIdeal ℤ_[r]).sub_mem hu_in hmax
    exact (Ideal.ne_top_iff_one _).mp (Ideal.IsMaximal.ne_top inferInstance) h1_in
  have hsurj : Function.Surjective ch := fun y ↦ by
    have hq0 : (Submodule.Quotient.mk y : Q) = 0 :=
      hu.smul_eq_zero.mp (hu_kill (Submodule.Quotient.mk y) Submodule.mem_top)
    exact (Submodule.Quotient.mk_eq_zero S).mp hq0
  exact ⟨hsurj, Finite.of_surjective ch hsurj⟩

/-- Target `ℤ_[r]`-unit rescaling: if `φ : K →+ H` into a `ℤ_[r]`-module `H` hits
`(q * M.factorial) • y` for all `y` with `Nat.Coprime q r` and `2 ≤ M`, dividing by `(q : ℤ_[r])`
produces `ch : K →+ H` satisfying `q • ch x = φ x` and `HasFactorialCoker M ch`
(`\label{thm:kv-sk-nakayama}`). -/
theorem exists_rescaled_coker_of_coprime_multiple (r : ℕ) [Fact r.Prime]
    {K H : Type*} [AddCommGroup K] [AddCommGroup H] [Module ℤ_[r] H]
    {q M : ℕ} (hcop : Nat.Coprime q r) (hM : 2 ≤ M) (φ : K →+ H)
    (hrange : ∀ y : H, (q * M.factorial) • y ∈ φ.range) :
    ∃ ch : K →+ H, (∀ x : K, q • ch x = φ x) ∧ HasFactorialCoker M ch := by
  obtain ⟨uq, huq⟩ := isUnit_padicInt_of_coprime r hcop
  let invScalar : ℤ_[r] := ((uq⁻¹ : ℤ_[r]ˣ) : ℤ_[r])
  let ch : K →+ H :=
    { toFun := fun x ↦ invScalar • φ x
      map_zero' := by rw [map_zero, smul_zero]
      map_add' := fun x y ↦ by rw [map_add, smul_add] }
  have hq_ch : ∀ x : K, q • ch x = φ x := fun x ↦ by
    change q • (invScalar • φ x) = φ x
    rw [← Nat.cast_smul_eq_nsmul ℤ_[r] q, ← mul_smul, ← huq,
      ← Units.val_mul, mul_inv_cancel, Units.val_one, one_smul]
  refine ⟨ch, hq_ch, ⟨hM, fun y ↦ ?_⟩⟩
  obtain ⟨x, hx⟩ := hrange y
  refine ⟨x, ?_⟩
  change invScalar • φ x = M.factorial • y
  rw [hx, mul_nsmul', ← Nat.cast_smul_eq_nsmul ℤ_[r] q, ← mul_smul, ← huq,
    ← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul]

/-- **Modular Adams–Lagrange Eigenspace Intertwining**: over `ZMod (r ^ m)`, when
`∏_{w=0}^W (ψ - k^w) = 0` on `A` and `f : A →ₗ[ZMod (r ^ m)] B` satisfies `f (ψ a) = (k ^ i) • f a`
for `i ≤ W`, the erased-weight Lagrange projector `P` lands in the `k^i`-eigenspace of `ψ` and
acts on `f`-images by `∏_{w ≠ i} (k^i - k^w)` (`\label{thm:kv-sk-nakayama}`). -/
theorem adams_lagrange_intertwine
    {r m : ℕ} {A B : Type}
    [AddCommGroup A] [Module (ZMod (r ^ m)) A]
    [AddCommGroup B] [Module (ZMod (r ^ m)) B]
    (ψ : A →ₗ[ZMod (r ^ m)] A) (k : ZMod (r ^ m)) (W i : ℕ) (hiW : i ≤ W)
    (hann : Polynomial.aeval ψ
      (∏ w ∈ Finset.range (W + 1), (Polynomial.X - Polynomial.C (k ^ w))) = 0)
    (f : A →ₗ[ZMod (r ^ m)] B)
    (hf : ∀ a : A, f (ψ a) = (k ^ i) • f a) :
    let P : A →ₗ[ZMod (r ^ m)] A :=
      Polynomial.aeval ψ
        (∏ w ∈ (Finset.range (W + 1)).erase i, (Polynomial.X - Polynomial.C (k ^ w)))
    (∀ a : A, ψ (P a) = (k ^ i) • P a) ∧
      (∀ a : A, f (P a) = (∏ w ∈ (Finset.range (W + 1)).erase i, (k ^ i - k ^ w)) • f a) := by
  intro P
  have hi_mem : i ∈ Finset.range (W + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hiW)
  have heig : ∀ a : A, ψ (P a) = (k ^ i) • P a := fun a ↦ by
    have hfac :
        (Polynomial.X - Polynomial.C (k ^ i)) *
            (∏ w ∈ (Finset.range (W + 1)).erase i, (Polynomial.X - Polynomial.C (k ^ w))) =
          ∏ w ∈ Finset.range (W + 1), (Polynomial.X - Polynomial.C (k ^ w)) :=
      Finset.mul_prod_erase (Finset.range (W + 1))
        (fun w ↦ Polynomial.X - Polynomial.C (k ^ w)) hi_mem
    have heval :
        (Polynomial.aeval ψ
          ((Polynomial.X - Polynomial.C (k ^ i)) *
            (∏ w ∈ (Finset.range (W + 1)).erase i, (Polynomial.X - Polynomial.C (k ^ w))))) a =
          0 := by
      rw [hfac, hann, LinearMap.zero_apply]
    rw [map_mul] at heval
    change (Polynomial.aeval ψ (Polynomial.X - Polynomial.C (k ^ i))) (P a) = 0 at heval
    rw [map_sub, Polynomial.aeval_X, Polynomial.aeval_C, LinearMap.sub_apply,
      Algebra.algebraMap_eq_smul_one] at heval
    exact sub_eq_zero.mp heval
  refine ⟨heig, ?_⟩
  have hpoly : ∀ p : Polynomial (ZMod (r ^ m)), ∀ a : A,
      f (Polynomial.aeval ψ p a) = Polynomial.eval (k ^ i) p • f a := by
    intro p
    induction p using Polynomial.induction_on' with
    | add p q ihp ihq =>
      intro a
      rw [map_add, LinearMap.add_apply, map_add, ihp a, ihq a, Polynomial.eval_add, add_smul]
    | monomial n c =>
      intro a
      rw [Polynomial.aeval_monomial, Polynomial.eval_monomial,
        Algebra.algebraMap_eq_smul_one, mul_smul]
      change f (c • ((ψ ^ n) a)) = c • ((k ^ i) ^ n • f a)
      rw [map_smul]
      congr 1
      induction n with
      | zero =>
        rw [pow_zero, pow_zero, one_smul]
        rfl
      | succ n ihn =>
        rw [pow_succ', pow_succ']
        change f (ψ ((ψ ^ n) a)) = ((k ^ i) * (k ^ i) ^ n) • f a
        rw [hf, ihn, smul_smul]
  intro a
  dsimp only [P]
  rw [hpoly]
  congr 1
  rw [Polynomial.eval_prod]
  refine Finset.prod_congr rfl fun w _ ↦ ?_
  rw [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]

/-! ### 4. Concrete Ground Producers over `ℤ` and `ZMod 7` -/

/-- Scoped primality instance for `7` (`\label{prop:kv-sk-ground}`). -/
scoped instance instPrimeSeven : Fact (Nat.Prime 7) := ⟨Nat.prime_seven⟩

/-- Concrete ground verification over `ℤ` and `ZMod 7` exercising `mooreHomotopyMap`,
`karoubiDeltaMap`, `karoubiCodegen`, `stableGLMap_aug_mooreCycle_eq_one`, and
`surjective_and_finite_of_mod_prime_fg` (`\label{prop:kv-sk-ground}`). -/
theorem ground_simplicial_karoubi :
    mooreHomotopyMap (karoubiDeltaMap (RingHom.id ℤ)) 2 0 = 0 ∧
      (karoubiCodegen 0 0).comp (karoubiCoface 0 0) = OrderHom.id ∧
      stableGLMap (karoubiAugHom ℤ 3) ((1 : mooreCycles (karoubiDeltaGroup ℤ) 2).1) = 1 ∧
      (Function.Surjective (AddMonoidHom.id (ZMod (7 ^ 1))) ∧ Finite (ZMod (7 ^ 1))) := by
  let modRing : ℤ_[7] →+* ZMod (7 ^ 1) := PadicInt.toZModPow 1
  let _ : Module ℤ_[7] (ZMod (7 ^ 1)) := Module.compHom (ZMod (7 ^ 1)) modRing
  have _ : Module.Finite ℤ_[7] (ZMod (7 ^ 1)) := by
    refine ⟨⟨{(1 : ZMod (7 ^ 1))}, eq_top_iff.mpr fun z _ ↦ ?_⟩⟩
    have hz : (z.val : ℤ_[7]) • (1 : ZMod (7 ^ 1)) = z := by
      change PadicInt.toZModPow 1 (z.val : ℤ_[7]) * 1 = z
      rw [mul_one, map_natCast, ZMod.natCast_zmod_val]
    rw [← hz]
    exact Submodule.smul_mem _ (z.val : ℤ_[7]) (Submodule.subset_span (Finset.mem_singleton_self 1))
  exact ⟨map_zero _,
    codegen_coface_cast 0 0,
    stableGLMap_aug_mooreCycle_eq_one ℤ 2 1,
    surjective_and_finite_of_mod_prime_fg 7 (AddMonoidHom.id (ZMod (7 ^ 1)))
      fun y ↦ ⟨y, 0, by rw [AddMonoidHom.id_apply, smul_zero, add_zero]⟩⟩

end PaperLib.Algebra.KTheory.KaroubiVillamayor.SimplicialKaroubi
