/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.RingTheory.Etale.Locus
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Mathlib.RingTheory.Smooth.Flat
public import TauCeti.RingTheory.AdicCompletion.LocalRing

import Mathlib.RingTheory.Etale.Basic
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.Regular.Flat
import TauCeti.AlgebraicGeometry.Modules.Tilde.Hartogs
import TauCeti.RingTheory.AdicCompletion.Finite
import TauCeti.RingTheory.AdicCompletion.Limit
import TauCeti.RingTheory.AdicCompletion.Principal
import TauCeti.RingTheory.CohenMacaulay.Normal
import TauCeti.RingTheory.Depth.WeaklyRegular
import TauCeti.RingTheory.Etale.Localization
import TauCeti.RingTheory.RegularLocalRing.CohenMacaulay

/-!
# Lifting Algebra Homomorphisms to Adic Completions

This module proves `PaperLib.AlgebraicGeometry.lift_algHom_to_completion`, lifting an `R`-algebra
homomorphism `C →ₐ[R] B ⧸ (f) B` to `C →ₐ[R] B` along the `(f)`-adic tower `B ⧸ (f)^(k+1) B`,
where `(R, 𝔪)` is a complete regular local ring of Krull dimension at least 3, `0 ≠ f ∈ 𝔪`, `C`
is étale over `R` away from `𝔪`, and `B` is finite flat over `R`.

## Main results

- `PaperLib.AlgebraicGeometry.lift_algHom_to_completion`: lifting `C →ₐ[R] B ⧸ (f) B` to
  `C →ₐ[R] B` for a finite flat `R`-algebra `B`.
- `AlgebraicGeometry.lift_algHom_to_completion`: specialization to a finite étale
  `R`-algebra `B`.
-/

open IsLocalRing
open scoped TensorProduct Pointwise

universe u

namespace PaperLib.AlgebraicGeometry

noncomputable section

/-- If `C` is étale over `R` away from `maximalIdeal R` and `g ∈ maximalIdeal R`, then
`Localization.Away (algebraMap R C g)` is formally étale over `R`. -/
private lemma formallyEtale_localizationAway_of_mem_maximalIdeal
    {R C : Type u} [CommRing R] [IsLocalRing R] [CommRing C] [Algebra R C]
    (het : ∀ (𝔮 : Ideal C) [𝔮.IsPrime],
      𝔮.under R ≠ maximalIdeal R → Algebra.IsEtaleAt R 𝔮)
    {g : R} (hg : g ∈ maximalIdeal R) :
    Algebra.FormallyEtale R (Localization.Away (algebraMap R C g)) := by
  rw [← Algebra.basicOpen_subset_etaleLocus_iff]
  intro p hp
  refine het p.asIdeal fun hunder ↦ hp ?_
  show algebraMap R C g ∈ p.asIdeal
  rw [← Ideal.mem_comap, ← Ideal.under_def, hunder]
  exact hg

private lemma liftAwayOfAlgHom_unit {R A B : Type u} [CommRing R] [CommRing A] [CommRing B]
    [Algebra R A] [Algebra R B] (φ : A →ₐ[R] B) (g : R) :
    IsUnit (algebraMap B (Localization.Away (algebraMap R B g)) (φ (algebraMap R A g))) := by
  rw [AlgHom.map_algebraMap]
  exact IsLocalization.map_units (Localization.Away (algebraMap R B g))
    (⟨algebraMap R B g, 1, pow_one _⟩ : Submonoid.powers (algebraMap R B g))

private def liftAwayOfAlgHom {R A B : Type u} [CommRing R] [CommRing A] [CommRing B]
    [Algebra R A] [Algebra R B] (φ : A →ₐ[R] B) (g : R) :
    Localization.Away (algebraMap R A g) →ₐ[R] Localization.Away (algebraMap R B g) :=
  { IsLocalization.Away.lift (algebraMap R A g)
      (S := Localization.Away (algebraMap R A g))
      (g := (algebraMap B (Localization.Away (algebraMap R B g))).comp φ.toRingHom)
      (liftAwayOfAlgHom_unit φ g) with
    commutes' := fun r ↦ by
      have h : IsLocalization.Away.lift (algebraMap R A g)
          (S := Localization.Away (algebraMap R A g))
          (g := (algebraMap B (Localization.Away (algebraMap R B g))).comp φ.toRingHom)
          (liftAwayOfAlgHom_unit φ g)
          (algebraMap A (Localization.Away (algebraMap R A g)) (algebraMap R A r)) =
          algebraMap B (Localization.Away (algebraMap R B g)) (φ (algebraMap R A r)) :=
        IsLocalization.Away.lift_eq (algebraMap R A g) (liftAwayOfAlgHom_unit φ g)
          (algebraMap R A r)
      rw [IsScalarTower.algebraMap_apply R A (Localization.Away (algebraMap R A g)) r]
      refine h.trans ?_
      rw [AlgHom.map_algebraMap]
      exact (IsScalarTower.algebraMap_apply R B (Localization.Away (algebraMap R B g)) r).symm }

private lemma liftAwayOfAlgHom_apply {R A B : Type u} [CommRing R] [CommRing A] [CommRing B]
    [Algebra R A] [Algebra R B] (φ : A →ₐ[R] B) (g : R) (a : A) :
    liftAwayOfAlgHom φ g (algebraMap A (Localization.Away (algebraMap R A g)) a) =
      algebraMap B (Localization.Away (algebraMap R B g)) (φ a) :=
  IsLocalization.Away.lift_eq (algebraMap R A g) (liftAwayOfAlgHom_unit φ g) a

/-- The quotient map `(B / I^(k+2) B)_g → (B / I^(k+1) B)_g` has a square-zero kernel when
`I = Ideal.span {f}`. -/
private lemma lift_algHom_away_step
    {R C B : Type u} [CommRing R] [CommRing C] [Algebra R C] [CommRing B] [Algebra R B]
    {f g : R} (hc_et : Algebra.FormallyEtale R (Localization.Away (algebraMap R C g)))
    (k : ℕ) :
    let J1 := (Ideal.span {f} ^ (k + 1)).map (algebraMap R B)
    let J2 := (Ideal.span {f} ^ (k + 2)).map (algebraMap R B)
    let B1 := B ⧸ J1
    let B2 := B ⧸ J2
    let hle : J2 ≤ J1 := Ideal.map_mono (Ideal.pow_le_pow_right (Nat.le_succ (k + 1)))
    let π : B2 →ₐ[R] B1 := Ideal.Quotient.factorₐ R hle
    let L1 := Localization.Away (algebraMap R B1 g)
    let L2 := Localization.Away (algebraMap R B2 g)
    let πg : L2 →ₐ[R] L1 := liftAwayOfAlgHom π g
    Function.Bijective
      (πg.comp : (Localization.Away (algebraMap R C g) →ₐ[R] L2) →
        (Localization.Away (algebraMap R C g) →ₐ[R] L1)) := by
  intro J1 J2 B1 B2 hle π L1 L2 πg
  let M1 := Submonoid.powers (algebraMap R B1 g)
  let M2 := Submonoid.powers (algebraMap R B2 g)
  have hπg_mk : ∀ b : B2,
      πg (algebraMap B2 L2 b) = algebraMap B1 L1 (π b) :=
    liftAwayOfAlgHom_apply π g
  have hsurj : Function.Surjective πg := by
    intro y
    obtain ⟨⟨b1, ⟨_, m, rfl⟩⟩, hy⟩ := IsLocalization.mk'_surjective M1 y
    obtain ⟨b2, rfl⟩ := Ideal.Quotient.mk_surjective b1
    refine ⟨IsLocalization.mk' L2 (Ideal.Quotient.mk J2 b2) (⟨_, m, rfl⟩ : M2), ?_⟩
    rw [← hy]
    apply (IsLocalization.map_units L1 (⟨_, m, rfl⟩ : M1)).mul_right_cancel
    have hmul1 :
        πg (IsLocalization.mk' L2 (Ideal.Quotient.mk J2 b2) (⟨_, m, rfl⟩ : M2)) *
          algebraMap B1 L1 ((algebraMap R B1 g) ^ m) =
        algebraMap B1 L1 (π (Ideal.Quotient.mk J2 b2)) := by
      have hg : algebraMap B1 L1 ((algebraMap R B1 g) ^ m) =
          πg (algebraMap B2 L2 ((algebraMap R B2 g) ^ m)) := by
        rw [hπg_mk]
        simp only [map_pow, AlgHom.map_algebraMap]
      rw [hg, ← map_mul, IsLocalization.mk'_spec L2 (Ideal.Quotient.mk J2 b2)
        (⟨_, m, rfl⟩ : M2), hπg_mk]
    have hmul2 :
        IsLocalization.mk' L1 (Ideal.Quotient.mk J1 b2) (⟨_, m, rfl⟩ : M1) *
          algebraMap B1 L1 ((algebraMap R B1 g) ^ m) =
        algebraMap B1 L1 (Ideal.Quotient.mk J1 b2) :=
      IsLocalization.mk'_spec L1 (Ideal.Quotient.mk J1 b2) (⟨_, m, rfl⟩ : M1)
    exact hmul1.trans (hmul2.symm)
  let K : Ideal L2 := RingHom.ker πg.toRingHom
  have hK2 : K ^ 2 = ⊥ := by
    rw [eq_bot_iff, sq, Ideal.mul_le]
    intro x hx y hy
    have mem_pow (z : L2) (hz : z ∈ K) :
        z ∈ Ideal.span
          {algebraMap B2 L2 (Ideal.Quotient.mk J2 (algebraMap R B (f ^ (k + 1))))} := by
      obtain ⟨⟨b2, ⟨_, m, rfl⟩⟩, rfl⟩ := IsLocalization.mk'_surjective M2 z
      obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b2
      have h0 :
          πg (IsLocalization.mk' L2 (Ideal.Quotient.mk J2 b) (⟨_, m, rfl⟩ : M2)) = 0 := hz
      have h0' : IsLocalization.mk' L1 (Ideal.Quotient.mk J1 b) (⟨_, m, rfl⟩ : M1) = 0 := by
        rw [← h0]
        apply (IsLocalization.map_units L1 (⟨_, m, rfl⟩ : M1)).mul_right_cancel
        have h1 : IsLocalization.mk' L1 (Ideal.Quotient.mk J1 b) (⟨_, m, rfl⟩ : M1) *
            algebraMap B1 L1 ((algebraMap R B1 g) ^ m) =
            algebraMap B1 L1 (Ideal.Quotient.mk J1 b) :=
          IsLocalization.mk'_spec L1 (Ideal.Quotient.mk J1 b) (⟨_, m, rfl⟩ : M1)
        have hg : algebraMap B1 L1 ((algebraMap R B1 g) ^ m) =
            πg (algebraMap B2 L2 ((algebraMap R B2 g) ^ m)) := by
          rw [hπg_mk]
          simp only [map_pow, AlgHom.map_algebraMap]
        rw [h1, hg, ← map_mul, IsLocalization.mk'_spec L2 (Ideal.Quotient.mk J2 b)
          (⟨_, m, rfl⟩ : M2), hπg_mk]
        rfl
      obtain ⟨⟨_, j, rfl⟩, hj⟩ :=
        (IsLocalization.mk'_eq_zero_iff (M := M1) (S := L1) _ _).mp h0'
      have hjB : algebraMap R B (g ^ j) * b ∈ J1 := by
        rw [← Ideal.Quotient.eq_zero_iff_mem, RingHom.map_mul]
        have hj' : ((algebraMap R B1 g) ^ j) * Ideal.Quotient.mk J1 b = 0 := hj
        rwa [← map_pow, IsScalarTower.algebraMap_apply R B B1 (g ^ j),
          Ideal.Quotient.algebraMap_eq] at hj'
      have hj_pow : algebraMap R B (g ^ j) * b ∈
          Ideal.span {algebraMap R B (f ^ (k + 1))} := by
        dsimp only [J1] at hjB
        rwa [Ideal.span_singleton_pow, Ideal.map_span, Set.image_singleton] at hjB
      obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp hj_pow
      rw [Ideal.mem_span_singleton]
      refine ⟨IsLocalization.mk' L2 (Ideal.Quotient.mk J2 c) (⟨_, j + m, rfl⟩ : M2), ?_⟩
      apply (IsLocalization.map_units L2 (⟨_, j + m, rfl⟩ : M2)).mul_right_cancel
      have hLHS : IsLocalization.mk' L2 (Ideal.Quotient.mk J2 b) (⟨_, m, rfl⟩ : M2) *
          algebraMap B2 L2 ((algebraMap R B2 g) ^ (j + m)) =
          algebraMap B2 L2 (algebraMap R B2 (g ^ j) * Ideal.Quotient.mk J2 b) := by
        rw [pow_add, map_mul]
        calc IsLocalization.mk' L2 (Ideal.Quotient.mk J2 b) (⟨_, m, rfl⟩ : M2) *
              (algebraMap B2 L2 ((algebraMap R B2 g) ^ j) *
                algebraMap B2 L2 ((algebraMap R B2 g) ^ m))
            = (IsLocalization.mk' L2 (Ideal.Quotient.mk J2 b) (⟨_, m, rfl⟩ : M2) *
                algebraMap B2 L2 ((algebraMap R B2 g) ^ m)) *
              algebraMap B2 L2 ((algebraMap R B2 g) ^ j) := by ring
          _ = algebraMap B2 L2 (Ideal.Quotient.mk J2 b) *
                algebraMap B2 L2 ((algebraMap R B2 g) ^ j) := by
              rw [IsLocalization.mk'_spec L2]
          _ = algebraMap B2 L2 (algebraMap R B2 (g ^ j) * Ideal.Quotient.mk J2 b) := by
              rw [← map_mul, mul_comm, map_pow]
      have hRHS : (algebraMap B2 L2 (Ideal.Quotient.mk J2 (algebraMap R B (f ^ (k + 1)))) *
            IsLocalization.mk' L2 (Ideal.Quotient.mk J2 c) (⟨_, j + m, rfl⟩ : M2)) *
            algebraMap B2 L2 ((algebraMap R B2 g) ^ (j + m)) =
          algebraMap B2 L2 (Ideal.Quotient.mk J2 (algebraMap R B (f ^ (k + 1)) * c)) := by
        rw [mul_assoc, IsLocalization.mk'_spec L2, ← map_mul, ← RingHom.map_mul]
      rw [hLHS, hRHS]
      congr 1
      have hbc : algebraMap R B (g ^ j) * b = algebraMap R B (f ^ (k + 1)) * c := by
        simpa [mul_comm] using hc
      have hmk := congrArg (Ideal.Quotient.mk J2) hbc
      rwa [RingHom.map_mul, ← Ideal.Quotient.algebraMap_eq,
        ← IsScalarTower.algebraMap_apply R B B2 (g ^ j), RingHom.map_mul] at hmk
    obtain ⟨ux, hux⟩ := Ideal.mem_span_singleton.mp (mem_pow x hx)
    obtain ⟨uy, huy⟩ := Ideal.mem_span_singleton.mp (mem_pow y hy)
    rw [hux, huy]
    have hzero :
        algebraMap B2 L2 (Ideal.Quotient.mk J2 (algebraMap R B (f ^ (k + 1)))) *
          algebraMap B2 L2 (Ideal.Quotient.mk J2 (algebraMap R B (f ^ (k + 1)))) = 0 := by
      rw [← map_mul, ← RingHom.map_mul, ← RingHom.map_mul, ← pow_add]
      have hmem : algebraMap R B (f ^ (k + 1 + (k + 1))) ∈ J2 := by
        dsimp only [J2]
        rw [Ideal.span_singleton_pow]
        have hdvd : f ^ (k + 2) ∣ f ^ (k + 1 + (k + 1)) := pow_dvd_pow f (by omega)
        exact Ideal.mem_map_of_mem _ (Ideal.mem_span_singleton.mpr hdvd)
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr hmem, map_zero]
    calc (algebraMap B2 L2 _ * ux) * (algebraMap B2 L2 _ * uy)
        = (algebraMap B2 L2 _ * algebraMap B2 L2 _) * (ux * uy) := by ring
      _ = 0 := by rw [hzero, zero_mul]
  let e : (L2 ⧸ K) ≃ₐ[R] L1 :=
    { RingHom.quotientKerEquivOfSurjective hsurj with
      commutes' := fun r ↦ by
        change (RingHom.quotientKerEquivOfSurjective hsurj)
          (Ideal.Quotient.mk K (algebraMap R L2 r)) = algebraMap R L1 r
        rw [RingHom.quotientKerEquivOfSurjective_apply_mk]
        exact πg.commutes r }
  have hfactor : (πg.comp : (Localization.Away (algebraMap R C g) →ₐ[R] L2) →
        (Localization.Away (algebraMap R C g) →ₐ[R] L1)) =
      (fun φ ↦ e.toAlgHom.comp φ) ∘ (Ideal.Quotient.mkₐ R K).comp := by
    ext φ a
    rfl
  rw [hfactor]
  have hcomp := Algebra.FormallyEtale.comp_bijective R (Localization.Away (algebraMap R C g)) K hK2
  have he_bij : Function.Bijective
      (fun φ : Localization.Away (algebraMap R C g) →ₐ[R] L2 ⧸ K ↦ e.toAlgHom.comp φ) :=
    (AlgEquiv.arrowCongr (AlgEquiv.refl : _ ≃ₐ[R] _) e).bijective
  exact he_bij.comp hcomp

private lemma away_unit_left {A : Type u} [CommRing A] (a b : A) :
    IsUnit (algebraMap A (Localization.Away (a * b)) a) :=
  isUnit_of_mul_isUnit_left (by
    rw [← map_mul]
    exact IsLocalization.map_units (Localization.Away (a * b))
      (⟨a * b, 1, pow_one _⟩ : Submonoid.powers (a * b)))

private lemma away_unit_right {A : Type u} [CommRing A] (a b : A) :
    IsUnit (algebraMap A (Localization.Away (a * b)) b) :=
  isUnit_of_mul_isUnit_right (by
    rw [← map_mul]
    exact IsLocalization.map_units (Localization.Away (a * b))
      (⟨a * b, 1, pow_one _⟩ : Submonoid.powers (a * b)))

/-- Algebraic Hartogs gluing on two weakly regular elements: sections on `A_a` and `A_b` that
agree on `A_{a*b}` glue uniquely to an element of `A`. -/
private lemma alg_hartogs_away_pair
    {A : Type u} [CommRing A] {a b : A} (hab : RingTheory.Sequence.IsWeaklyRegular A [a, b])
    (ua : Localization.Away a) (ub : Localization.Away b)
    (heq : IsLocalization.Away.lift a (S := Localization.Away a)
        (g := algebraMap A (Localization.Away (a * b))) (away_unit_left a b) ua =
      IsLocalization.Away.lift b (S := Localization.Away b)
        (g := algebraMap A (Localization.Away (a * b))) (away_unit_right a b) ub) :
    ∃! z : A, algebraMap A (Localization.Away a) z = ua ∧
      algebraMap A (Localization.Away b) z = ub := by
  have ha_reg : IsSMulRegular A a :=
    ((RingTheory.Sequence.isWeaklyRegular_cons_iff A a [b]).1 hab).1
  obtain ⟨⟨x, ⟨_, n, rfl⟩⟩, hx⟩ := IsLocalization.mk'_surjective (Submonoid.powers a) ua
  obtain ⟨⟨y, ⟨_, m, rfl⟩⟩, hy⟩ := IsLocalization.mk'_surjective (Submonoid.powers b) ub
  let La := Localization.Away a
  let Lb := Localization.Away b
  let Lab := Localization.Away (a * b)
  let Mab := Submonoid.powers (a * b)
  let fa : La →+* Lab := IsLocalization.Away.lift a (g := algebraMap A Lab) (away_unit_left a b)
  let fb : Lb →+* Lab := IsLocalization.Away.lift b (g := algebraMap A Lab) (away_unit_right a b)
  have hfa_mk : algebraMap A Lab x = fa ua * algebraMap A Lab (a ^ n) := by
    rw [← hx]
    have hspec :=
      congrArg fa (IsLocalization.mk'_spec La x (⟨a ^ n, n, rfl⟩ : Submonoid.powers a))
    simpa [fa, map_mul, IsLocalization.Away.lift_eq] using hspec.symm
  have hfb_mk : algebraMap A Lab y = fb ub * algebraMap A Lab (b ^ m) := by
    rw [← hy]
    have hspec :=
      congrArg fb (IsLocalization.mk'_spec Lb y (⟨b ^ m, m, rfl⟩ : Submonoid.powers b))
    simpa [fb, map_mul, IsLocalization.Away.lift_eq] using hspec.symm
  have heq_ab : algebraMap A Lab (b ^ m * x - a ^ n * y) = 0 := by
    rw [map_sub, map_mul, map_mul, hfa_mk, hfb_mk]
    have hheq : fa ua = fb ub := heq
    rw [hheq]
    ring
  obtain ⟨⟨_, k, rfl⟩, hk⟩ := (IsLocalization.map_eq_zero_iff Mab Lab _).mp heq_ab
  have hbk : b ^ k * (b ^ m * x - a ^ n * y) = 0 := by
    refine (ha_reg.pow k).right_eq_zero_of_smul ?_
    change a ^ k * (b ^ k * (b ^ m * x - a ^ n * y)) = 0
    rw [← mul_assoc, ← mul_pow]
    exact hk
  have hxn : ∃ z : A, x = a ^ n * z := by
    have hb_reg : IsSMulRegular (QuotSMulTop a A) b :=
      (RingTheory.Sequence.isWeaklyRegular_singleton_iff _ _).mp
        ((RingTheory.Sequence.isWeaklyRegular_cons_iff A a [b]).1 hab).2
    have hpow_reg : ∀ (N : ℕ) (x' y' : A), b ^ (k + m) * x' = a ^ N * y' →
        ∃ z : A, x' = a ^ N * z := by
      intro N
      induction N with
      | zero =>
        intro x' _ _
        exact ⟨x', by simp⟩
      | succ N ih =>
        intro x' y' hxy'
        have hmem_a : Submodule.Quotient.mk (p := a • (⊤ : Submodule A A)) x' = 0 := by
          refine (hb_reg.pow (k + m)).right_eq_zero_of_smul ?_
          change Submodule.Quotient.mk (p := a • (⊤ : Submodule A A)) (b ^ (k + m) * x') = 0
          rw [Submodule.Quotient.mk_eq_zero, hxy', pow_succ', mul_assoc]
          exact (Submodule.mem_smul_pointwise_iff_exists _ _ _).mpr
            ⟨a ^ N * y', trivial, by simp [smul_eq_mul]⟩
        rw [Submodule.Quotient.mk_eq_zero] at hmem_a
        obtain ⟨x'', -, hx''⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).1 hmem_a
        rw [smul_eq_mul] at hx''
        have hsub : b ^ (k + m) * x'' = a ^ N * y' := by
          refine ha_reg ?_
          change a * (b ^ (k + m) * x'') = a * (a ^ N * y')
          calc a * (b ^ (k + m) * x'') = b ^ (k + m) * (a * x'') := by ring
            _ = b ^ (k + m) * x' := by rw [hx'']
            _ = a ^ (N + 1) * y' := hxy'
            _ = a * (a ^ N * y') := by rw [pow_succ']; ring
        obtain ⟨z, hz⟩ := ih x'' y' hsub
        refine ⟨z, ?_⟩
        rw [← hx'', hz, pow_succ']
        ring
    have hbk' : b ^ (k + m) * x = a ^ n * (b ^ k * y) := by
      rw [pow_add]
      linear_combination hbk
    exact hpow_reg n x (b ^ k * y) hbk'
  obtain ⟨z, hz⟩ := hxn
  have hza : algebraMap A La z = ua := by
    rw [← hx]
    apply (IsLocalization.map_units La (⟨a ^ n, n, rfl⟩ : Submonoid.powers a)).mul_right_cancel
    change algebraMap A La z * algebraMap A La (a ^ n) =
      IsLocalization.mk' La x (⟨a ^ n, n, rfl⟩ : Submonoid.powers a) * algebraMap A La (a ^ n)
    rw [← map_mul, mul_comm z, ← hz,
      IsLocalization.mk'_spec La x (⟨a ^ n, n, rfl⟩ : Submonoid.powers a)]
  have hzb : algebraMap A Lb z = ub := by
    rw [← hy]
    have hbk' : b ^ k * (b ^ m * z) = b ^ k * y := by
      rw [← sub_eq_zero]
      refine (ha_reg.pow n).right_eq_zero_of_smul ?_
      change a ^ n * (b ^ k * (b ^ m * z) - b ^ k * y) = 0
      calc a ^ n * (b ^ k * (b ^ m * z) - b ^ k * y)
          = b ^ (k + m) * (a ^ n * z) - b ^ k * (a ^ n * y) := by rw [pow_add]; ring
        _ = b ^ k * (b ^ m * x - a ^ n * y) := by rw [← hz, pow_add]; ring
        _ = 0 := hbk
    apply (IsLocalization.map_units Lb
      (⟨b ^ (k + m), k + m, rfl⟩ : Submonoid.powers b)).mul_left_cancel
    change algebraMap A Lb (b ^ (k + m)) * algebraMap A Lb z =
      algebraMap A Lb (b ^ (k + m)) *
        IsLocalization.mk' Lb y (⟨b ^ m, m, rfl⟩ : Submonoid.powers b)
    calc algebraMap A Lb (b ^ (k + m)) * algebraMap A Lb z
        = algebraMap A Lb (b ^ k * (b ^ m * z)) := by rw [← map_mul, pow_add, mul_assoc]
      _ = algebraMap A Lb (b ^ k) * algebraMap A Lb y := by rw [hbk', map_mul]
      _ = algebraMap A Lb (b ^ k) *
            (IsLocalization.mk' Lb y (⟨b ^ m, m, rfl⟩ : Submonoid.powers b) *
              algebraMap A Lb (b ^ m)) := by
            rw [IsLocalization.mk'_spec Lb y (⟨b ^ m, m, rfl⟩ : Submonoid.powers b)]
      _ = algebraMap A Lb (b ^ (k + m)) *
            IsLocalization.mk' Lb y (⟨b ^ m, m, rfl⟩ : Submonoid.powers b) := by
            rw [pow_add, map_mul]; ring
  refine ⟨z, ⟨hza, hzb⟩, fun z' ⟨hz'a, _⟩ ↦ ?_⟩
  obtain ⟨⟨_, j, rfl⟩, hj⟩ :=
    (IsLocalization.eq_iff_exists (M := Submonoid.powers a) (S := La)).mp (hz'a.trans hza.symm)
  exact (ha_reg.pow j) hj

/-- Gluing two `R`-algebra maps `C →ₐ[R] A_a` and `C →ₐ[R] A_b` that agree in `A_{a*b}`
into an `R`-algebra map `C →ₐ[R] A` when `[a, b]` is weakly regular on `A`. -/
private lemma glue_algHom_away_pair
    {R C A : Type u} [CommRing R] [CommRing C] [Algebra R C] [CommRing A] [Algebra R A]
    {a b : R} (hab : RingTheory.Sequence.IsWeaklyRegular A [algebraMap R A a, algebraMap R A b])
    (φa : C →ₐ[R] Localization.Away (algebraMap R A a))
    (φb : C →ₐ[R] Localization.Away (algebraMap R A b))
    (heq : ∀ c : C,
      IsLocalization.Away.lift (algebraMap R A a)
          (S := Localization.Away (algebraMap R A a))
          (g := algebraMap A (Localization.Away (algebraMap R A a * algebraMap R A b)))
          (away_unit_left (algebraMap R A a) (algebraMap R A b)) (φa c) =
        IsLocalization.Away.lift (algebraMap R A b)
          (S := Localization.Away (algebraMap R A b))
          (g := algebraMap A (Localization.Away (algebraMap R A a * algebraMap R A b)))
          (away_unit_right (algebraMap R A a) (algebraMap R A b)) (φb c)) :
    ∃ ψ : C →ₐ[R] A,
      (∀ c : C, algebraMap A (Localization.Away (algebraMap R A a)) (ψ c) = φa c) ∧
      (∀ c : C, algebraMap A (Localization.Away (algebraMap R A b)) (ψ c) = φb c) := by
  let aa := algebraMap R A a
  let bb := algebraMap R A b
  let La := Localization.Away aa
  let Lb := Localization.Away bb
  have ha_reg : IsSMulRegular A aa :=
    ((RingTheory.Sequence.isWeaklyRegular_cons_iff A aa [bb]).1 hab).1
  have hinj : Function.Injective (algebraMap A La) := by
    intro x y hxy
    obtain ⟨⟨_, j, rfl⟩, hj⟩ :=
      (IsLocalization.eq_iff_exists (M := Submonoid.powers aa) (S := La)).mp hxy
    exact (ha_reg.pow j) hj
  have huniq : ∀ c : C, ∃! z : A, algebraMap A La z = φa c ∧ algebraMap A Lb z = φb c :=
    fun c ↦ alg_hartogs_away_pair hab (φa c) (φb c) (heq c)
  choose ψ hψa hψb using fun c ↦ (huniq c).exists
  refine ⟨{
    toFun := ψ
    map_one' := hinj (by rw [hψa 1, map_one, map_one])
    map_mul' := fun x y ↦ hinj (by rw [hψa (x * y), map_mul, map_mul, hψa x, hψa y])
    map_zero' := hinj (by rw [hψa 0, map_zero, map_zero])
    map_add' := fun x y ↦ hinj (by rw [hψa (x + y), map_add, map_add, hψa x, hψa y])
    commutes' := fun r ↦ hinj (by
      rw [hψa (algebraMap R C r), AlgHom.commutes, ← IsScalarTower.algebraMap_apply R A La]) },
    hψa, hψb⟩

/-- Inductive lifting step for `lift_algHom_to_completion`: lifting `C →ₐ[R] B / I^(k+1) B`
to `C →ₐ[R] B / I^(k+2) B` when `R` has dimension at least 3 and `B` is flat over `R`. -/
private lemma lift_algHom_step
    {R C B : Type u} [CommRing R] [IsRegularLocalRing R]
    (hdim : 3 ≤ ringKrullDim R)
    [CommRing C] [Algebra R C]
    (het : ∀ (𝔮 : Ideal C) [𝔮.IsPrime],
      𝔮.under R ≠ maximalIdeal R → Algebra.IsEtaleAt R 𝔮)
    [CommRing B] [Algebra R B] [Module.Flat R B]
    {f : R} (hf_mem : f ∈ maximalIdeal R) (hf0 : f ≠ 0)
    (k : ℕ)
    (ψk : C →ₐ[R] B ⧸ (Ideal.span {f} ^ (k + 1)).map (algebraMap R B)) :
    ∃ ψk1 : C →ₐ[R] B ⧸ (Ideal.span {f} ^ (k + 2)).map (algebraMap R B),
      ∀ c : C,
        Ideal.Quotient.factorₐ R
          (Ideal.map_mono (Ideal.pow_le_pow_right (Nat.le_succ (k + 1)))) (ψk1 c) = ψk c := by
  let I : Ideal R := Ideal.span {f}
  let J (m : ℕ) : Ideal B := (I ^ (m + 1)).map (algebraMap R B)
  let Bq (m : ℕ) : Type u := B ⧸ J m
  let hle (m : ℕ) : J (m + 1) ≤ J m :=
    Ideal.map_mono (Ideal.pow_le_pow_right (Nat.le_succ (m + 1)))
  let π (m : ℕ) : Bq (m + 1) →ₐ[R] Bq m := Ideal.Quotient.factorₐ R (hle m)
  have hdepth_R : (3 : ℕ∞) ≤ depth (ModuleCat.of R R) := by
    have h1 := TauCeti.IsRegularLocalRing.depth_eq_ringKrullDim (R := R)
    have h3 : ((3 : ℕ∞) : WithBot ℕ∞) ≤ depth (ModuleCat.of R R) := h1 ▸ hdim
    exact_mod_cast h3
  change ∃ ψk1 : C →ₐ[R] Bq (k + 1), ∀ c : C, π k (ψk1 c) = ψk c
  · let Rk := R ⧸ I ^ (k + 1)
    let Rk1 := R ⧸ I ^ (k + 2)
    have hreg_pow2 : IsSMulRegular R (f ^ (k + 2)) :=
      IsSMulRegular.of_ne_zero (pow_ne_zero _ hf0)
    have hfpow2_mem : f ^ (k + 2) ∈ maximalIdeal R :=
      Ideal.pow_le_self (by omega) (Ideal.pow_mem_pow hf_mem (k + 2))
    have hdepth_Rk1 : (2 : ℕ∞) ≤ depth (ModuleCat.of R Rk1) := by
      have hquot : depth (ModuleCat.of R (QuotSMulTop (f ^ (k + 2)) R)) + 1 =
          depth (ModuleCat.of R R) :=
        depth_quotSMulTop_succ_eq_depth hreg_pow2 hfpow2_mem
      have eR : QuotSMulTop (f ^ (k + 2)) R ≃ₗ[R] Rk1 :=
        (Ideal.quotientEquivAlgOfEq R (by
          dsimp only [I]
          rw [Ideal.span_singleton_pow, ← Ideal.mul_top (Ideal.span {f ^ (k + 2)}),
            ← smul_eq_mul, Submodule.ideal_span_singleton_smul])).symm.toLinearEquiv
      rw [depth_eq_of_linearEquiv eR] at hquot
      have hge3 : (3 : ℕ∞) ≤ depth (ModuleCat.of R Rk1) + 1 := hquot.symm ▸ hdepth_R
      exact (ENat.add_le_add_iff_right (by decide : (1 : ℕ∞) ≠ ⊤)).mp hge3
    obtain ⟨rs, hrs_len, hrs_mem, hrs_reg⟩ :=
      IsLocalRing.exists_isWeaklyRegular_of_le_depth (ModuleCat.of R Rk1) hdepth_Rk1
    obtain ⟨a, b, rfl⟩ := List.length_eq_two.mp hrs_len
    have ha_mem : a ∈ maximalIdeal R := hrs_mem a (by simp)
    have hb_mem : b ∈ maximalIdeal R := hrs_mem b (by simp)
    have hab_mem : a * b ∈ maximalIdeal R := Ideal.mul_mem_right b _ ha_mem
    have hflat_k1 : Module.Flat Rk1 (Bq (k + 1)) := by
      let eB1 : Bq (k + 1) ≃ₐ[Rk1] Rk1 ⊗[R] B :=
        Algebra.TensorProduct.quotIdealMapEquivQuotTensor B (I ^ (k + 2))
      exact Module.Flat.of_linearEquiv eB1.toLinearEquiv
    have hreg_Rk1 : RingTheory.Sequence.IsWeaklyRegular Rk1
        [algebraMap R Rk1 a, algebraMap R Rk1 b] := by
      have h := hrs_reg
      rw [← RingTheory.Sequence.isWeaklyRegular_map_algebraMap_iff Rk1] at h
      simpa using h
    have hreg_Bk1 : RingTheory.Sequence.IsWeaklyRegular (Bq (k + 1))
        [algebraMap R (Bq (k + 1)) a, algebraMap R (Bq (k + 1)) b] := by
      have hflat := hreg_Rk1.of_flat (S := Bq (k + 1))
      simpa [IsScalarTower.algebraMap_apply R Rk1 (Bq (k + 1))] using hflat
    have hflat_k : Module.Flat Rk (Bq k) := by
      let eB0 : Bq k ≃ₐ[Rk] Rk ⊗[R] B :=
        Algebra.TensorProduct.quotIdealMapEquivQuotTensor B (I ^ (k + 1))
      exact Module.Flat.of_linearEquiv eB0.toLinearEquiv
    have ha_reg_Rk1 : IsSMulRegular Rk1 (algebraMap R Rk1 a) :=
      ((RingTheory.Sequence.isWeaklyRegular_cons_iff Rk1 _ _).1 hreg_Rk1).1
    have ha_reg_Rk : IsSMulRegular Rk (algebraMap R Rk a) := by
      intro x y hxy
      obtain ⟨rx, rfl⟩ := Ideal.Quotient.mk_surjective x
      obtain ⟨ry, rfl⟩ := Ideal.Quotient.mk_surjective y
      dsimp only [Rk] at hxy ⊢
      rw [← sub_eq_zero] at hxy ⊢
      have h1 : algebraMap R Rk1 a * Ideal.Quotient.mk (I ^ (k + 2)) (f * (rx - ry)) = 0 := by
        have hmem : a * (rx - ry) ∈ I ^ (k + 1) := by
          rw [← Ideal.Quotient.eq_zero_iff_mem]
          simpa [map_sub, map_mul, Ideal.Quotient.algebraMap_eq, mul_sub] using hxy
        rw [Ideal.Quotient.algebraMap_eq, ← RingHom.map_mul, Ideal.Quotient.eq_zero_iff_mem]
        dsimp only [I] at hmem ⊢
        rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hmem ⊢
        obtain ⟨q, hq⟩ := hmem
        refine ⟨q, ?_⟩
        calc a * (f * (rx - ry)) = f * (a * (rx - ry)) := by ring
          _ = f * (f ^ (k + 1) * q) := by rw [hq]
          _ = f ^ (k + 2) * q := by rw [pow_succ']; ring
      have h2 : Ideal.Quotient.mk (I ^ (k + 2)) (f * (rx - ry)) = 0 :=
        ha_reg_Rk1.right_eq_zero_of_smul h1
      dsimp only [I] at h2 ⊢
      rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.span_singleton_pow,
        Ideal.mem_span_singleton] at h2
      rw [← RingHom.map_sub, Ideal.Quotient.eq_zero_iff_mem, Ideal.span_singleton_pow,
        Ideal.mem_span_singleton]
      obtain ⟨q, hq⟩ := h2
      refine ⟨q, ?_⟩
      apply mul_left_cancel₀ hf0
      calc f * (rx - ry) = f ^ (k + 2) * q := hq
        _ = f * (f ^ (k + 1) * q) := by rw [pow_succ']; ring
    have ha_reg_Bk : IsSMulRegular (Bq k) (algebraMap R (Bq k) a) := by
      have h1 : RingTheory.Sequence.IsWeaklyRegular Rk [algebraMap R Rk a] :=
        (RingTheory.Sequence.isWeaklyRegular_singleton_iff _ _).mpr ha_reg_Rk
      have h2 := h1.of_flat (S := Bq k)
      rw [List.map_singleton, RingTheory.Sequence.isWeaklyRegular_singleton_iff] at h2
      simpa [IsScalarTower.algebraMap_apply R Rk (Bq k)] using h2
    have het_a := formallyEtale_localizationAway_of_mem_maximalIdeal het ha_mem
    have het_b := formallyEtale_localizationAway_of_mem_maximalIdeal het hb_mem
    have het_ab := formallyEtale_localizationAway_of_mem_maximalIdeal het hab_mem
    have hbij_a := lift_algHom_away_step (B := B) (f := f) het_a k
    have hbij_b := lift_algHom_away_step (B := B) (f := f) het_b k
    have hbij_ab := lift_algHom_away_step (B := B) (f := f) het_ab k
    let mapLoc (g : R) : (Bq k →ₐ[R] Localization.Away (algebraMap R (Bq k) g)) :=
      { IsScalarTower.toAlgHom R (Bq k) (Localization.Away (algebraMap R (Bq k) g)) with }
    let toLoc_C (g : R) : C →ₐ[R] Localization.Away (algebraMap R C g) :=
      IsScalarTower.toAlgHom R C (Localization.Away (algebraMap R C g))
    let lift_C_unit (g : R) (φk : C →ₐ[R] Localization.Away (algebraMap R (Bq k) g)) :
        IsUnit (φk.toRingHom (algebraMap R C g)) := by
      rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, AlgHom.commutes]
      exact IsLocalization.map_units _
        (⟨algebraMap R (Bq k) g, 1, pow_one _⟩ : Submonoid.powers _)
    let lift_C (g : R) (φk : C →ₐ[R] Localization.Away (algebraMap R (Bq k) g)) :
        Localization.Away (algebraMap R C g) →ₐ[R] Localization.Away (algebraMap R (Bq k) g) :=
      { IsLocalization.Away.lift (algebraMap R C g) (g := φk.toRingHom)
          (lift_C_unit g φk) with
        commutes' := fun r ↦ by
          change IsLocalization.Away.lift (algebraMap R C g) _
            (algebraMap C _ (algebraMap R C r)) = _
          rw [IsLocalization.Away.lift_eq]
          exact φk.commutes r }
    have lift_C_apply (g : R) (φk : C →ₐ[R] Localization.Away (algebraMap R (Bq k) g)) (c : C) :
        lift_C g φk (algebraMap C (Localization.Away (algebraMap R C g)) c) = φk c := by
      change IsLocalization.Away.lift (algebraMap R C g) (lift_C_unit g φk)
        (algebraMap C _ c) = _
      exact IsLocalization.Away.lift_eq (algebraMap R C g) (lift_C_unit g φk) c
    have hsurj_a := hbij_a.2 (lift_C a ((mapLoc a).comp ψk))
    have hsurj_b := hbij_b.2 (lift_C b ((mapLoc b).comp ψk))
    obtain ⟨φa_loc, hφa_loc⟩ := hsurj_a
    obtain ⟨φb_loc, hφb_loc⟩ := hsurj_b
    let φa : C →ₐ[R] Localization.Away (algebraMap R (Bq (k + 1)) a) :=
      φa_loc.comp (toLoc_C a)
    let φb : C →ₐ[R] Localization.Away (algebraMap R (Bq (k + 1)) b) :=
      φb_loc.comp (toLoc_C b)
    have hcompat : ∀ c : C,
        IsLocalization.Away.lift (algebraMap R (Bq (k + 1)) a)
            (S := Localization.Away (algebraMap R (Bq (k + 1)) a))
            (g := algebraMap (Bq (k + 1)) (Localization.Away
              (algebraMap R (Bq (k + 1)) a * algebraMap R (Bq (k + 1)) b)))
            (away_unit_left _ _) (φa c) =
          IsLocalization.Away.lift (algebraMap R (Bq (k + 1)) b)
            (S := Localization.Away (algebraMap R (Bq (k + 1)) b))
            (g := algebraMap (Bq (k + 1)) (Localization.Away
              (algebraMap R (Bq (k + 1)) a * algebraMap R (Bq (k + 1)) b)))
            (away_unit_right _ _) (φb c) := by
      let Lab := Localization.Away
        (algebraMap R (Bq (k + 1)) a * algebraMap R (Bq (k + 1)) b)
      let Lab' := Localization.Away (algebraMap R (Bq (k + 1)) (a * b))
      let Lab1 := Localization.Away (algebraMap R (Bq k) (a * b))
      let La' := Localization.Away (algebraMap R (Bq (k + 1)) a)
      let Lb' := Localization.Away (algebraMap R (Bq (k + 1)) b)
      let La1 := Localization.Away (algebraMap R (Bq k) a)
      let Lb1 := Localization.Away (algebraMap R (Bq k) b)
      have heq_ab : algebraMap R (Bq (k + 1)) a * algebraMap R (Bq (k + 1)) b =
          algebraMap R (Bq (k + 1)) (a * b) := (map_mul _ a b).symm
      let toLab' : Lab →ₐ[R] Lab' :=
        { IsLocalization.Away.lift
            (algebraMap R (Bq (k + 1)) a * algebraMap R (Bq (k + 1)) b)
            (g := algebraMap (Bq (k + 1)) Lab') (by
              rw [heq_ab]
              exact IsLocalization.map_units Lab'
                (⟨_, 1, pow_one _⟩ : Submonoid.powers _)) with
          commutes' := fun r ↦ by
            change IsLocalization.Away.lift _ _ (algebraMap R Lab r) = algebraMap R Lab' r
            rw [IsScalarTower.algebraMap_apply R (Bq (k + 1)) Lab r,
              IsLocalization.Away.lift_eq]
            rfl }
      let fromLab' : Lab' →ₐ[R] Lab :=
        { IsLocalization.Away.lift (algebraMap R (Bq (k + 1)) (a * b))
            (g := algebraMap (Bq (k + 1)) Lab) (by
              rw [← heq_ab]
              exact IsLocalization.map_units Lab
                (⟨_, 1, pow_one _⟩ : Submonoid.powers _)) with
          commutes' := fun r ↦ by
            change IsLocalization.Away.lift _ _ (algebraMap R Lab' r) = algebraMap R Lab r
            rw [IsScalarTower.algebraMap_apply R (Bq (k + 1)) Lab' r,
              IsLocalization.Away.lift_eq]
            rfl }
      have htol_inj : Function.Injective toLab' := by
        have hcomp : fromLab'.toRingHom.comp toLab'.toRingHom = RingHom.id Lab := by
          apply IsLocalization.ringHom_ext
            (Submonoid.powers (algebraMap R (Bq (k + 1)) a * algebraMap R (Bq (k + 1)) b))
          ext x
          change fromLab' (toLab' (algebraMap (Bq (k + 1)) Lab x)) =
            algebraMap (Bq (k + 1)) Lab x
          simp only [toLab', fromLab', AlgHom.coe_mk, IsLocalization.Away.lift_eq]
        intro x y hxy
        have h1 := congrArg fromLab' hxy
        have hx := congrArg (fun f : Lab →+* Lab ↦ f x) hcomp
        have hy := congrArg (fun f : Lab →+* Lab ↦ f y) hcomp
        exact hx.symm.trans (h1.trans hy)
      let fa_unit : IsUnit (algebraMap (Bq (k + 1)) Lab' (algebraMap R (Bq (k + 1)) a)) := by
        refine isUnit_of_mul_isUnit_left (y := algebraMap (Bq (k + 1)) Lab'
          (algebraMap R (Bq (k + 1)) b)) ?_
        rw [← map_mul, ← map_mul]
        exact IsLocalization.map_units Lab'
          (⟨algebraMap R (Bq (k + 1)) (a * b), 1, pow_one _⟩ : Submonoid.powers _)
      let fa : La' →ₐ[R] Lab' :=
        { IsLocalization.Away.lift (algebraMap R (Bq (k + 1)) a)
            (g := algebraMap (Bq (k + 1)) Lab') fa_unit with
          commutes' := fun r ↦ by
            change IsLocalization.Away.lift _ _
              (algebraMap (Bq (k + 1)) La' (algebraMap R (Bq (k + 1)) r)) = _
            rw [IsLocalization.Away.lift_eq (algebraMap R (Bq (k + 1)) a) fa_unit]
            rfl }
      have fa_apply : ∀ x : Bq (k + 1),
          fa (algebraMap (Bq (k + 1)) La' x) = algebraMap (Bq (k + 1)) Lab' x := fun x ↦ by
        change IsLocalization.Away.lift (algebraMap R (Bq (k + 1)) a) fa_unit
          (algebraMap (Bq (k + 1)) La' x) = _
        exact IsLocalization.Away.lift_eq (algebraMap R (Bq (k + 1)) a) fa_unit x
      let fb_unit : IsUnit (algebraMap (Bq (k + 1)) Lab' (algebraMap R (Bq (k + 1)) b)) := by
        refine isUnit_of_mul_isUnit_right (x := algebraMap (Bq (k + 1)) Lab'
          (algebraMap R (Bq (k + 1)) a)) ?_
        rw [← map_mul, ← map_mul]
        exact IsLocalization.map_units Lab'
          (⟨algebraMap R (Bq (k + 1)) (a * b), 1, pow_one _⟩ : Submonoid.powers _)
      let fb : Lb' →ₐ[R] Lab' :=
        { IsLocalization.Away.lift (algebraMap R (Bq (k + 1)) b)
            (g := algebraMap (Bq (k + 1)) Lab') fb_unit with
          commutes' := fun r ↦ by
            change IsLocalization.Away.lift _ _
              (algebraMap (Bq (k + 1)) Lb' (algebraMap R (Bq (k + 1)) r)) = _
            rw [IsLocalization.Away.lift_eq (algebraMap R (Bq (k + 1)) b) fb_unit]
            rfl }
      have fb_apply : ∀ x : Bq (k + 1),
          fb (algebraMap (Bq (k + 1)) Lb' x) = algebraMap (Bq (k + 1)) Lab' x := fun x ↦ by
        change IsLocalization.Away.lift (algebraMap R (Bq (k + 1)) b) fb_unit
          (algebraMap (Bq (k + 1)) Lb' x) = _
        exact IsLocalization.Away.lift_eq (algebraMap R (Bq (k + 1)) b) fb_unit x
      let lift_C_ab (g_hom : C →ₐ[R] Lab')
          (hg : IsUnit (g_hom.toRingHom (algebraMap R C (a * b)))) :
          Localization.Away (algebraMap R C (a * b)) →ₐ[R] Lab' :=
        { IsLocalization.Away.lift (algebraMap R C (a * b)) (g := g_hom.toRingHom) hg with
          commutes' := fun r ↦ by
            change IsLocalization.Away.lift _ hg (algebraMap C _ (algebraMap R C r)) = _
            rw [IsLocalization.Away.lift_eq _ hg]
            exact g_hom.commutes r }
      have lift_C_ab_apply (g_hom : C →ₐ[R] Lab')
          (hg : IsUnit (g_hom.toRingHom (algebraMap R C (a * b)))) (c : C) :
          lift_C_ab g_hom hg (algebraMap C _ c) = g_hom c :=
        IsLocalization.Away.lift_eq (algebraMap R C (a * b)) hg c
      have hunit_hom (g_hom : C →ₐ[R] Lab') :
          IsUnit (g_hom.toRingHom (algebraMap R C (a * b))) := by
        rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, AlgHom.commutes]
        exact IsLocalization.map_units Lab'
          (⟨algebraMap R (Bq (k + 1)) (a * b), 1, pow_one _⟩ : Submonoid.powers _)
      let φab_a := lift_C_ab (fa.comp φa) (hunit_hom (fa.comp φa))
      let φab_b := lift_C_ab (fb.comp φb) (hunit_hom (fb.comp φb))
      let fa1_unit : IsUnit (algebraMap (Bq k) Lab1 (algebraMap R (Bq k) a)) := by
        refine isUnit_of_mul_isUnit_left (y := algebraMap (Bq k) Lab1
          (algebraMap R (Bq k) b)) ?_
        rw [← map_mul, ← map_mul]
        exact IsLocalization.map_units Lab1
          (⟨algebraMap R (Bq k) (a * b), 1, pow_one _⟩ : Submonoid.powers _)
      let fa1 : La1 →ₐ[R] Lab1 :=
        { IsLocalization.Away.lift (algebraMap R (Bq k) a)
            (g := algebraMap (Bq k) Lab1) fa1_unit with
          commutes' := fun r ↦ by
            change IsLocalization.Away.lift _ _
              (algebraMap (Bq k) La1 (algebraMap R (Bq k) r)) = _
            rw [IsLocalization.Away.lift_eq (algebraMap R (Bq k) a) fa1_unit]
            rfl }
      have fa1_apply : ∀ x : Bq k,
          fa1 (algebraMap (Bq k) La1 x) = algebraMap (Bq k) Lab1 x := fun x ↦ by
        change IsLocalization.Away.lift (algebraMap R (Bq k) a) fa1_unit
          (algebraMap (Bq k) La1 x) = _
        exact IsLocalization.Away.lift_eq (algebraMap R (Bq k) a) fa1_unit x
      let fb1_unit : IsUnit (algebraMap (Bq k) Lab1 (algebraMap R (Bq k) b)) := by
        refine isUnit_of_mul_isUnit_right (x := algebraMap (Bq k) Lab1
          (algebraMap R (Bq k) a)) ?_
        rw [← map_mul, ← map_mul]
        exact IsLocalization.map_units Lab1
          (⟨algebraMap R (Bq k) (a * b), 1, pow_one _⟩ : Submonoid.powers _)
      let fb1 : Lb1 →ₐ[R] Lab1 :=
        { IsLocalization.Away.lift (algebraMap R (Bq k) b)
            (g := algebraMap (Bq k) Lab1) fb1_unit with
          commutes' := fun r ↦ by
            change IsLocalization.Away.lift _ _
              (algebraMap (Bq k) Lb1 (algebraMap R (Bq k) r)) = _
            rw [IsLocalization.Away.lift_eq (algebraMap R (Bq k) b) fb1_unit]
            rfl }
      have fb1_apply : ∀ x : Bq k,
          fb1 (algebraMap (Bq k) Lb1 x) = algebraMap (Bq k) Lab1 x := fun x ↦ by
        change IsLocalization.Away.lift (algebraMap R (Bq k) b) fb1_unit
          (algebraMap (Bq k) Lb1 x) = _
        exact IsLocalization.Away.lift_eq (algebraMap R (Bq k) b) fb1_unit x
      let πg_ab : Lab' →ₐ[R] Lab1 := liftAwayOfAlgHom (π k) (a * b)
      let πg_a : La' →ₐ[R] La1 := liftAwayOfAlgHom (π k) a
      let πg_b : Lb' →ₐ[R] Lb1 := liftAwayOfAlgHom (π k) b
      have hcomm_a : πg_ab.toRingHom.comp fa.toRingHom = fa1.toRingHom.comp πg_a.toRingHom := by
        apply IsLocalization.ringHom_ext (Submonoid.powers (algebraMap R (Bq (k + 1)) a))
        ext x
        change πg_ab (fa (algebraMap (Bq (k + 1)) La' x)) =
          fa1 (πg_a (algebraMap (Bq (k + 1)) La' x))
        rw [fa_apply, liftAwayOfAlgHom_apply, liftAwayOfAlgHom_apply, fa1_apply]
      have hcomm_b : πg_ab.toRingHom.comp fb.toRingHom = fb1.toRingHom.comp πg_b.toRingHom := by
        apply IsLocalization.ringHom_ext (Submonoid.powers (algebraMap R (Bq (k + 1)) b))
        ext x
        change πg_ab (fb (algebraMap (Bq (k + 1)) Lb' x)) =
          fb1 (πg_b (algebraMap (Bq (k + 1)) Lb' x))
        rw [fb_apply, liftAwayOfAlgHom_apply, liftAwayOfAlgHom_apply, fb1_apply]
      have hproj : πg_ab.comp φab_a = πg_ab.comp φab_b := by
        apply AlgHom.toRingHom_injective
        apply IsLocalization.ringHom_ext (Submonoid.powers (algebraMap R C (a * b)))
        ext c
        change πg_ab (φab_a (algebraMap C _ c)) = πg_ab (φab_b (algebraMap C _ c))
        have hLHS : πg_ab (φab_a (algebraMap C _ c)) = algebraMap (Bq k) Lab1 (ψk c) := by
          have h0 : φab_a (algebraMap C _ c) = fa (φa c) :=
            lift_C_ab_apply (fa.comp φa) (hunit_hom (fa.comp φa)) c
          rw [h0]
          change πg_ab (fa (φa_loc (algebraMap C _ c))) = _
          have h1 : πg_ab (fa (φa_loc (algebraMap C _ c))) =
              fa1 (πg_a (φa_loc (algebraMap C _ c))) :=
            congrArg (fun f : La' →+* Lab1 ↦ f (φa_loc (algebraMap C _ c))) hcomm_a
          have h2 : πg_a (φa_loc (algebraMap C _ c)) = algebraMap (Bq k) La1 (ψk c) := by
            have h3 := congrArg
              (fun f : Localization.Away (algebraMap R C a) →ₐ[R] La1 ↦ f (algebraMap C _ c))
              hφa_loc
            simpa [lift_C, mapLoc, IsLocalization.Away.lift_eq] using h3
          rw [h1, h2, fa1_apply]
        have hRHS : πg_ab (φab_b (algebraMap C _ c)) = algebraMap (Bq k) Lab1 (ψk c) := by
          have h0 : φab_b (algebraMap C _ c) = fb (φb c) :=
            lift_C_ab_apply (fb.comp φb) (hunit_hom (fb.comp φb)) c
          rw [h0]
          change πg_ab (fb (φb_loc (algebraMap C _ c))) = _
          have h1 : πg_ab (fb (φb_loc (algebraMap C _ c))) =
              fb1 (πg_b (φb_loc (algebraMap C _ c))) :=
            congrArg (fun f : Lb' →+* Lab1 ↦ f (φb_loc (algebraMap C _ c))) hcomm_b
          have h2 : πg_b (φb_loc (algebraMap C _ c)) = algebraMap (Bq k) Lb1 (ψk c) := by
            have h3 := congrArg
              (fun f : Localization.Away (algebraMap R C b) →ₐ[R] Lb1 ↦ f (algebraMap C _ c))
              hφb_loc
            simpa [lift_C, mapLoc, IsLocalization.Away.lift_eq] using h3
          rw [h1, h2, fb1_apply]
        exact hLHS.trans hRHS.symm
      have hφ_eq : φab_a = φab_b := hbij_ab.1 hproj
      intro c
      apply htol_inj
      have hl : toLab' (IsLocalization.Away.lift (algebraMap R (Bq (k + 1)) a)
          (S := La')
          (g := algebraMap (Bq (k + 1)) Lab) (away_unit_left _ _) (φa c)) = fa (φa c) := by
        have hring : toLab'.toRingHom.comp (IsLocalization.Away.lift (algebraMap R (Bq (k + 1)) a)
            (S := La')
            (g := algebraMap (Bq (k + 1)) Lab) (away_unit_left _ _)) = fa.toRingHom := by
          apply IsLocalization.ringHom_ext (Submonoid.powers (algebraMap R (Bq (k + 1)) a))
          ext x
          change toLab' (IsLocalization.Away.lift _ _ (algebraMap (Bq (k + 1)) La' x)) =
            fa (algebraMap (Bq (k + 1)) La' x)
          rw [fa_apply]
          simp [toLab', IsLocalization.Away.lift_eq]
        exact congrArg (fun f : La' →+* Lab' ↦ f (φa c)) hring
      have hr : toLab' (IsLocalization.Away.lift (algebraMap R (Bq (k + 1)) b)
          (S := Lb')
          (g := algebraMap (Bq (k + 1)) Lab) (away_unit_right _ _) (φb c)) = fb (φb c) := by
        have hring : toLab'.toRingHom.comp (IsLocalization.Away.lift (algebraMap R (Bq (k + 1)) b)
            (S := Lb')
            (g := algebraMap (Bq (k + 1)) Lab) (away_unit_right _ _)) = fb.toRingHom := by
          apply IsLocalization.ringHom_ext (Submonoid.powers (algebraMap R (Bq (k + 1)) b))
          ext x
          change toLab' (IsLocalization.Away.lift _ _ (algebraMap (Bq (k + 1)) Lb' x)) =
            fb (algebraMap (Bq (k + 1)) Lb' x)
          rw [fb_apply]
          simp [toLab', IsLocalization.Away.lift_eq]
        exact congrArg (fun f : Lb' →+* Lab' ↦ f (φb c)) hring
      rw [hl, hr]
      have hc := congrArg (fun f : Localization.Away (algebraMap R C (a * b)) →ₐ[R] Lab' ↦
        f (algebraMap C _ c)) hφ_eq
      simpa [φab_a, φab_b, lift_C_ab, IsLocalization.Away.lift_eq] using hc
    obtain ⟨ψk1, hψk1_a, -⟩ := glue_algHom_away_pair hreg_Bk1 φa φb hcompat
    refine ⟨ψk1, fun c ↦ ?_⟩
    have hinj_k :
        Function.Injective (algebraMap (Bq k) (Localization.Away (algebraMap R (Bq k) a))) := by
      intro x y hxy
      obtain ⟨⟨_, j, rfl⟩, hj⟩ := (IsLocalization.eq_iff_exists
        (M := Submonoid.powers (algebraMap R (Bq k) a))
        (S := Localization.Away (algebraMap R (Bq k) a))).mp hxy
      exact (ha_reg_Bk.pow j) hj
    apply hinj_k
    let La1 := Localization.Away (algebraMap R (Bq k) a)
    let La' := Localization.Away (algebraMap R (Bq (k + 1)) a)
    have h1 : algebraMap (Bq k) La1 (π k (ψk1 c)) =
        liftAwayOfAlgHom (π k) a (algebraMap (Bq (k + 1)) La' (ψk1 c)) :=
      (liftAwayOfAlgHom_apply (π k) a (ψk1 c)).symm
    rw [h1, hψk1_a c]
    have h3 : liftAwayOfAlgHom (π k) a (φa_loc (algebraMap C _ c)) =
        lift_C a ((mapLoc a).comp ψk) (algebraMap C _ c) :=
      congrArg
        (fun f : Localization.Away (algebraMap R C a) →ₐ[R] La1 ↦ f (algebraMap C _ c))
        hφa_loc
    change liftAwayOfAlgHom (π k) a (φa_loc (algebraMap C _ c)) = _
    rw [h3, lift_C_apply]
    rfl

/-- Lifting an `R`-algebra map `C →ₐ[R] B / (f) B` to `C →ₐ[R] B` when `(R, 𝔪)` is a complete
regular local ring of dimension at least 3, `B` is finite flat over `R`, `f ∈ 𝔪 \ {0}`, and
`C` is étale over `R` away from `𝔪`. -/
public lemma lift_algHom_to_completion
    {R C B : Type u} [CommRing R] [IsRegularLocalRing R]
    [IsAdicComplete (maximalIdeal R) R]
    (hdim : 3 ≤ ringKrullDim R)
    [CommRing C] [Algebra R C]
    (het : ∀ (𝔮 : Ideal C) [𝔮.IsPrime],
      𝔮.under R ≠ maximalIdeal R → Algebra.IsEtaleAt R 𝔮)
    [CommRing B] [Algebra R B] [Module.Flat R B] [Module.Finite R B]
    {f : R} (hf_mem : f ∈ maximalIdeal R) (hf0 : f ≠ 0)
    (ψ₀ : C →ₐ[R] B ⧸ (Ideal.span {f}).map (algebraMap R B)) :
    ∃ ψ : C →ₐ[R] B, ∀ c : C,
      Ideal.Quotient.mk ((Ideal.span {f}).map (algebraMap R B)) (ψ c) = ψ₀ c := by
  let I : Ideal R := Ideal.span {f}
  let J (k : ℕ) : Ideal B := (I ^ (k + 1)).map (algebraMap R B)
  let Bq (k : ℕ) : Type u := B ⧸ J k
  let hle (k : ℕ) : J (k + 1) ≤ J k :=
    Ideal.map_mono (Ideal.pow_le_pow_right (Nat.le_succ (k + 1)))
  let π (k : ℕ) : Bq (k + 1) →ₐ[R] Bq k := Ideal.Quotient.factorₐ R (hle k)
  let step (k : ℕ) (ψk : C →ₐ[R] Bq k) : C →ₐ[R] Bq (k + 1) :=
    Classical.choose (lift_algHom_step hdim het hf_mem hf0 k ψk)
  have hstep_spec (k : ℕ) (ψk : C →ₐ[R] Bq k) (c : C) : π k (step k ψk c) = ψk c :=
    Classical.choose_spec (lift_algHom_step hdim het hf_mem hf0 k ψk) c
  let eJ0 : (B ⧸ (Ideal.span {f}).map (algebraMap R B)) ≃ₐ[R] Bq 0 :=
    Ideal.quotientEquivAlgOfEq R (by dsimp only [J, I]; simp)
  let ψseq : ∀ k : ℕ, C →ₐ[R] Bq k := Nat.rec (eJ0.toAlgHom.comp ψ₀) step
  have hψseq : ∀ k c, π k (ψseq (k + 1) c) = ψseq k c := fun k c ↦
    hstep_spec k (ψseq k) c
  let IB : Ideal B := I.map (algebraMap R B)
  have _ : IsAdicComplete I R := IsAdicComplete.span_singleton_of_mem hf_mem
  have _ : IsAdicComplete I B := IsAdicComplete.of_finite I B
  have _ : IsAdicComplete IB B :=
    (IsAdicComplete.map_algebraMap_iff (I := I) (S := B) (M := B)).mpr ‹_›
  let eB (k : ℕ) : Bq k ≃ₐ[R] B ⧸ IB ^ (k + 1) :=
    Ideal.quotientEquivAlgOfEq R (show J k = IB ^ (k + 1) by simp [J, IB, Ideal.map_pow])
  let φk (k : ℕ) : C →ₐ[R] B ⧸ IB ^ (k + 1) := (eB k).toAlgHom.comp (ψseq k)
  have hφ_compat : ∀ k : ℕ,
      (Ideal.Quotient.factorₐ R (Ideal.pow_le_pow_right (I := IB) (Nat.le_succ (k + 1)))).comp
        (φk (k + 1)) = φk k := by
    intro k
    ext c
    change Ideal.Quotient.factorₐ R
        (Ideal.pow_le_pow_right (I := IB) (Nat.le_succ (k + 1)))
        (eB (k + 1) (ψseq (k + 1) c)) = eB k (ψseq k c)
    obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective (ψseq (k + 1) c)
    rw [← hb]
    have hπ : π k (Ideal.Quotient.mk (J (k + 1)) b) = Ideal.Quotient.mk (J k) b := rfl
    have hseq : ψseq k c = Ideal.Quotient.mk (J k) b := by
      rw [← hψseq k c, ← hb, hπ]
    rw [hseq]
    rfl
  let ψn : (n : ℕ) → C →ₐ[R] B ⧸ IB ^ n
    | 0 => (Ideal.Quotient.factorₐ R (Ideal.pow_le_pow_right (Nat.zero_le 1))).comp (φk 0)
    | n + 1 => φk n
  have hψn_succ : ∀ n : ℕ,
      (Ideal.Quotient.factorₐ R (Ideal.pow_le_pow_right (Nat.le_succ n))).comp
        (ψn (n + 1)) = ψn n := by
    intro n
    cases n with
    | zero => rfl
    | succ k => exact hφ_compat k
  have hψn : ∀ {m n : ℕ} (hle : m ≤ n),
      (Ideal.Quotient.factorₐ R (Ideal.pow_le_pow_right hle)).comp (ψn n) = ψn m := by
    intro m n hle
    induction hle with
    | refl =>
      ext c
      obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective (ψn m c)
      change Ideal.Quotient.factorₐ R (Ideal.pow_le_pow_right (I := IB) le_rfl) (ψn m c) = ψn m c
      rw [← hb]
      rfl
    | @step n hle ih =>
      have hfac :
          (Ideal.Quotient.factorₐ R
              (Ideal.pow_le_pow_right (I := IB) (Nat.le_succ_of_le hle))) =
            (Ideal.Quotient.factorₐ R (Ideal.pow_le_pow_right (I := IB) hle)).comp
              (Ideal.Quotient.factorₐ R
                (Ideal.pow_le_pow_right (I := IB) (Nat.le_succ n))) := by
        ext x
        obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective x
        rfl
      rw [hfac, AlgHom.comp_assoc, hψn_succ n, ih]
  let ψ : C →ₐ[R] B := IsAdicComplete.liftAlgHom IB ψn hψn
  refine ⟨ψ, fun c ↦ ?_⟩
  apply (eB 0).injective.comp eJ0.injective |>.eq_iff.mp ?_
  have h0 : (Ideal.Quotient.mkₐ R (IB ^ 1)).comp ψ = ψn 1 :=
    IsAdicComplete.mkₐ_comp_liftAlgHom IB ψn hψn 1
  have h0c := congrArg (fun f : C →ₐ[R] B ⧸ IB ^ 1 ↦ f c) h0
  change eB 0 (eJ0 (Ideal.Quotient.mk ((Ideal.span {f}).map (algebraMap R B)) (ψ c))) =
    eB 0 (eJ0 (ψ₀ c))
  have hl : eJ0 (Ideal.Quotient.mk ((Ideal.span {f}).map (algebraMap R B)) (ψ c)) =
      Ideal.Quotient.mk (J 0) (ψ c) := rfl
  have hr : eJ0 (ψ₀ c) = ψseq 0 c := rfl
  rw [hl, hr]
  exact h0c

end

end PaperLib.AlgebraicGeometry

namespace AlgebraicGeometry

/-- Lifting an `R`-algebra map `C →ₐ[R] B / (f) B` to `C →ₐ[R] B` when `(R, 𝔪)` is a complete
regular local ring of dimension at least 3, `B` is finite étale over `R`, `f ∈ 𝔪 \ {0}`, and
`C` is étale over `R` away from `𝔪`.

This specializes `PaperLib.AlgebraicGeometry.lift_algHom_to_completion` to finite étale
`R`-algebras `B`. -/
public lemma lift_algHom_to_completion
    {R C B : Type u} [CommRing R] [IsRegularLocalRing R]
    [IsAdicComplete (maximalIdeal R) R]
    (hdim : 3 ≤ ringKrullDim R)
    [CommRing C] [Algebra R C]
    (het : ∀ (𝔮 : Ideal C) [𝔮.IsPrime],
      𝔮.under R ≠ maximalIdeal R → Algebra.IsEtaleAt R 𝔮)
    [CommRing B] [Algebra R B] [Algebra.Etale R B] [Module.Finite R B]
    {f : R} (hf_mem : f ∈ maximalIdeal R) (hf0 : f ≠ 0)
    (ψ₀ : C →ₐ[R] B ⧸ (Ideal.span {f}).map (algebraMap R B)) :
    ∃ ψ : C →ₐ[R] B, ∀ c : C,
      Ideal.Quotient.mk ((Ideal.span {f}).map (algebraMap R B)) (ψ c) = ψ₀ c :=
  PaperLib.AlgebraicGeometry.lift_algHom_to_completion hdim het hf_mem hf0 ψ₀

end AlgebraicGeometry
