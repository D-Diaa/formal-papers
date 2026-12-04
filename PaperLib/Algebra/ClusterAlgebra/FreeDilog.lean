/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.QuantumGroup.QuantumTorus.FreeSkewFrac
public import PaperLib.Algebra.ClusterAlgebra.QuantumSeed

import Mathlib.Tactic.Ring

/-!
# Arbitrary-Rank Quantum Dilogarithm Rational Conjugation

This module lifts the quantum dilogarithm rational conjugation construction from
`PaperLib.Algebra.ClusterAlgebra.QuantumSeed` (previously restricted to finite-rank free
lattices `[Module.Finite ℤ Λ]`) to arbitrary-rank free lattices `[Module.Free ℤ Λ]` in the Goldie
skew fraction division ring `QuantumTorus.LatticeTorus.FreeSkewFrac`.

## Main declarations

* `QuantumCluster.freePosTail_ne_zero`, `QuantumCluster.freeNegNumer_ne_zero`
* `QuantumCluster.freeDilogStepUnit`, `QuantumCluster.val_freeDilogStepUnit`,
  `QuantumCluster.freeMonUnitFrac`, `QuantumCluster.val_freeMonUnitFrac`,
  `QuantumCluster.freeDilogStepUnit_mul_freeMonUnitFrac`
* `QuantumCluster.freeDilogCocycle`, `QuantumCluster.freeDilogCocycle_zero`,
  `QuantumCluster.freeDilogCocycle_neg_one`, `QuantumCluster.freeDilogCocycle_one`,
  `QuantumCluster.freeDilogCocycle_sub_one`, `QuantumCluster.freeDilogCocycle_add_one`,
  `QuantumCluster.freeDilogCocycle_mul_freeMonUnitFrac`
* `QuantumCluster.freeDilogConjTorusHom`, `QuantumCluster.freeDilogConjTorusHom_monomial`,
  `QuantumCluster.freeDilogConjTorusHom_of_zero`,
  `QuantumCluster.freeDilogConjTorusHom_of_neg_one`,
  `QuantumCluster.freeDilogConjTorusHom_of_one`,
  `QuantumCluster.freeDilogConjTorusHom_injective`
* `QuantumCluster.freeDilogConjSkewFracAlgEquiv`,
  `QuantumCluster.freeDilogConjSkewFracAlgEquiv_ofFreeTorus`,
  `QuantumCluster.freeDilogConjSkewFracAlgEquiv_monomial`
-/

public section

open QuantumTorus

namespace QuantumCluster

section ArbitraryFreeDilog

variable {Λ R : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ] [CommRing R] [IsDomain R]
  [IsNoetherianRing R] {ω : Λ →ₗ[ℤ] Λ →ₗ[ℤ] ℤ}

omit [IsNoetherianRing R] in
/-- Ascending denominator product `posTail` is nonzero in `LatticeTorus ω v` on any free lattice
`Λ`. -/
theorem freePosTail_ne_zero (hω : IsAlternatingForm ω) (v : Rˣ) {u₀ : Λ} (hu₀ : u₀ ≠ 0) (s : ℤ)
    (start : ℕ) : ∀ n : ℕ, posTail ω v u₀ s start n ≠ 0
  | 0 => by
    have : IsDomain (LatticeTorus ω v) := LatticeTorus.isDomain_of_free hω v
    exact one_ne_zero
  | n + 1 => by
    have : IsDomain (LatticeTorus ω v) := LatticeTorus.isDomain_of_free hω v
    exact mul_ne_zero (freePosTail_ne_zero hω v hu₀ s start n)
      (dilogStepTorus_ne_zero ω v hu₀ s _)

omit [IsNoetherianRing R] in
/-- Ascending numerator product `negNumer` is nonzero in `LatticeTorus ω v` on any free lattice
`Λ`. -/
theorem freeNegNumer_ne_zero (hω : IsAlternatingForm ω) (v : Rˣ) {u₀ : Λ} (hu₀ : u₀ ≠ 0)
    (s : ℤ) : ∀ n : ℕ, negNumer ω v u₀ s n ≠ 0
  | 0 => dilogStepTorus_ne_zero ω v hu₀ s 0
  | n + 1 => by
    have : IsDomain (LatticeTorus ω v) := LatticeTorus.isDomain_of_free hω v
    exact mul_ne_zero (dilogStepTorus_ne_zero ω v hu₀ s _)
      (freeNegNumer_ne_zero hω v hu₀ s n)

/-- Unit in `(FreeSkewFrac hω v)ˣ` attached to `dilogStepTorus ω v u₀ s k`. -/
noncomputable def freeDilogStepUnit (hω : IsAlternatingForm ω) (v : Rˣ) {u₀ : Λ} (hu₀ : u₀ ≠ 0)
    (s k : ℤ) : (LatticeTorus.FreeSkewFrac hω v)ˣ :=
  Units.mk0 (LatticeTorus.ofFreeTorus hω v (dilogStepTorus ω v u₀ s k)) fun h0 ↦
    dilogStepTorus_ne_zero ω v hu₀ s k
      (LatticeTorus.ofFreeTorus_injective hω v (h0.trans (map_zero _).symm))

/-- Definitional unfolding of `freeDilogStepUnit`. -/
theorem freeDilogStepUnit_def (hω : IsAlternatingForm ω) (v : Rˣ) {u₀ : Λ} (hu₀ : u₀ ≠ 0)
    (s k : ℤ) :
    ((freeDilogStepUnit hω v hu₀ s k : (LatticeTorus.FreeSkewFrac hω v)ˣ) :
      LatticeTorus.FreeSkewFrac hω v) =
      LatticeTorus.ofFreeTorus hω v (dilogStepTorus ω v u₀ s k) := by
  with_unfolding_all rfl

/-- Underlying division-ring value of `freeDilogStepUnit`. -/
@[simp, grind =]
theorem val_freeDilogStepUnit (hω : IsAlternatingForm ω) (v : Rˣ) {u₀ : Λ} (hu₀ : u₀ ≠ 0)
    (s k : ℤ) :
    ((freeDilogStepUnit hω v hu₀ s k : (LatticeTorus.FreeSkewFrac hω v)ˣ) :
      LatticeTorus.FreeSkewFrac hω v) =
      LatticeTorus.ofFreeTorus hω v (dilogStepTorus ω v u₀ s k) := by
  with_unfolding_all rfl

/-- Monomial unit `ofFreeTorus (monomial a)` in `(FreeSkewFrac hω v)ˣ`. -/
noncomputable def freeMonUnitFrac (hω : IsAlternatingForm ω) (v : Rˣ) (a : Λ) :
    (LatticeTorus.FreeSkewFrac hω v)ˣ :=
  Units.map (LatticeTorus.ofFreeTorus hω v).toMonoidHom (LatticeTorus.monomialUnit hω a)

/-- Definitional unfolding of `freeMonUnitFrac`. -/
theorem freeMonUnitFrac_def (hω : IsAlternatingForm ω) (v : Rˣ) (a : Λ) :
    freeMonUnitFrac hω v a =
      Units.map (LatticeTorus.ofFreeTorus hω v).toMonoidHom (LatticeTorus.monomialUnit hω a) := by
  with_unfolding_all rfl

/-- Underlying division-ring value of `freeMonUnitFrac`. -/
@[simp, grind =]
theorem val_freeMonUnitFrac (hω : IsAlternatingForm ω) (v : Rˣ) (a : Λ) :
    ((freeMonUnitFrac hω v a : (LatticeTorus.FreeSkewFrac hω v)ˣ) :
      LatticeTorus.FreeSkewFrac hω v) =
      LatticeTorus.ofFreeTorus hω v (LatticeTorus.monomial a) := by
  with_unfolding_all rfl

/-- Shift commutation in `(FreeSkewFrac hω v)ˣ`:
`freeDilogStepUnit s k * freeMonUnitFrac b = freeMonUnitFrac b * freeDilogStepUnit s (k - β b)`. -/
theorem freeDilogStepUnit_mul_freeMonUnitFrac (hω : IsAlternatingForm ω) (v : Rˣ) {u₀ : Λ}
    (hu₀ : u₀ ≠ 0) (s : ℤ) (β : Λ →+ ℤ) (hωu : ∀ a : Λ, ω u₀ a = s * β a) (b : Λ) (k : ℤ) :
    freeDilogStepUnit hω v hu₀ s k * freeMonUnitFrac hω v b =
      freeMonUnitFrac hω v b * freeDilogStepUnit hω v hu₀ s (k - β b) := by
  ext
  simp only [Units.val_mul, val_freeDilogStepUnit, val_freeMonUnitFrac, ← map_mul]
  exact congrArg (LatticeTorus.ofFreeTorus hω v) (dilogStepTorus_mul_monomial hω v u₀ s β hωu b k)

/-- `ℤ`-indexed quantum dilogarithm Pochhammer unit cocycle in `(FreeSkewFrac hω v)ˣ`. -/
noncomputable def freeDilogCocycle (hω : IsAlternatingForm ω) (v : Rˣ) {u₀ : Λ} (hu₀ : u₀ ≠ 0)
    (s : ℤ) : ℤ → (LatticeTorus.FreeSkewFrac hω v)ˣ
  | Int.ofNat n =>
      (Units.mk0 (LatticeTorus.ofFreeTorus hω v (posTail ω v u₀ s 0 n)) fun h0 ↦
        freePosTail_ne_zero hω v hu₀ s 0 n
          (LatticeTorus.ofFreeTorus_injective hω v (h0.trans (map_zero _).symm)))⁻¹
  | Int.negSucc n =>
      Units.mk0 (LatticeTorus.ofFreeTorus hω v (negNumer ω v u₀ s n)) fun h0 ↦
        freeNegNumer_ne_zero hω v hu₀ s n
          (LatticeTorus.ofFreeTorus_injective hω v (h0.trans (map_zero _).symm))

/-- The cocycle at degree `0` equals `1`. -/
@[simp, grind =]
theorem freeDilogCocycle_zero (hω : IsAlternatingForm ω) (v : Rˣ) {u₀ : Λ} (hu₀ : u₀ ≠ 0)
    (s : ℤ) :
    freeDilogCocycle hω v hu₀ s 0 = 1 := by
  ext
  change ((Units.mk0 (LatticeTorus.ofFreeTorus hω v 1) _)⁻¹ :
    (LatticeTorus.FreeSkewFrac hω v)ˣ).val = 1
  simp

/-- The cocycle at degree `-1` equals `freeDilogStepUnit s 0`. -/
@[simp, grind =]
theorem freeDilogCocycle_neg_one (hω : IsAlternatingForm ω) (v : Rˣ) {u₀ : Λ} (hu₀ : u₀ ≠ 0)
    (s : ℤ) :
    freeDilogCocycle hω v hu₀ s (-1) = freeDilogStepUnit hω v hu₀ s 0 := by
  ext; with_unfolding_all rfl

/-- The cocycle at degree `1` equals `(freeDilogStepUnit s (-1))⁻¹`. -/
theorem freeDilogCocycle_one (hω : IsAlternatingForm ω) (v : Rˣ) {u₀ : Λ} (hu₀ : u₀ ≠ 0)
    (s : ℤ) :
    freeDilogCocycle hω v hu₀ s 1 = (freeDilogStepUnit hω v hu₀ s (-1))⁻¹ := by
  ext
  have h1 : posTail ω v u₀ s 0 1 = 1 * dilogStepTorus ω v u₀ s (-(↑(0 : ℕ) + (0 : ℤ) + 1)) := by
    with_unfolding_all rfl
  have h1' : posTail ω v u₀ s 0 1 = dilogStepTorus ω v u₀ s (-1) := by
    rw [h1, one_mul]
    congr 1
  dsimp only [freeDilogCocycle]
  simp_rw [h1']
  with_unfolding_all rfl

/-- Recurrence `freeDilogCocycle (z - 1) = freeDilogStepUnit (-z) * freeDilogCocycle z`. -/
theorem freeDilogCocycle_sub_one (hω : IsAlternatingForm ω) (v : Rˣ) {u₀ : Λ} (hu₀ : u₀ ≠ 0)
    (s z : ℤ) :
    freeDilogCocycle hω v hu₀ s (z - 1) =
      freeDilogStepUnit hω v hu₀ s (-z) * freeDilogCocycle hω v hu₀ s z := by
  cases z with
  | ofNat n =>
    cases n with
    | zero => simp
    | succ k =>
      have hsub : (Int.ofNat (k + 1)) - 1 = Int.ofNat k :=
        show ((k + 1 : ℕ) : ℤ) - 1 = (k : ℤ) by omega
      rw [hsub]
      apply mul_left_cancel (a := Units.mk0
        (LatticeTorus.ofFreeTorus hω v (posTail ω v u₀ s 0 k)) fun h0 ↦
          freePosTail_ne_zero hω v hu₀ s 0 k
            (LatticeTorus.ofFreeTorus_injective hω v (h0.trans (map_zero _).symm)))
      ext
      simp only [freeDilogCocycle, mul_inv_cancel, Units.val_one, Units.val_mul, Units.val_mk0,
        val_freeDilogStepUnit]
      have hstep : posTail ω v u₀ s k 1 = 1 * dilogStepTorus ω v u₀ s (-((k : ℤ) + 0 + 1)) := by
        with_unfolding_all rfl
      have hstep' : posTail ω v u₀ s k 1 = dilogStepTorus ω v u₀ s (-(Int.ofNat (k + 1))) := by
        rw [hstep, one_mul]
        congr 1
      have hsucc : posTail ω v u₀ s 0 (k + 1) =
          posTail ω v u₀ s 0 k * dilogStepTorus ω v u₀ s (-(Int.ofNat (k + 1))) := by
        rw [posTail_add ω v u₀ s k 1, hstep']
      have hu : LatticeTorus.ofFreeTorus hω v (posTail ω v u₀ s 0 k) *
          LatticeTorus.ofFreeTorus hω v (dilogStepTorus ω v u₀ s (-Int.ofNat (k + 1))) =
          LatticeTorus.ofFreeTorus hω v (posTail ω v u₀ s 0 (k + 1)) := by
        rw [← map_mul, hsucc]
      rw [← mul_assoc, hu]
      exact (mul_inv_cancel₀ (fun h0 ↦ freePosTail_ne_zero hω v hu₀ s 0 (k + 1)
        (LatticeTorus.ofFreeTorus_injective hω v (h0.trans (map_zero _).symm)))).symm
  | negSucc n =>
    have hsub : Int.negSucc n - 1 = Int.negSucc (n + 1) := rfl
    have hneg : -(Int.negSucc n) = (n + 1 : ℤ) := rfl
    rw [hsub, hneg]
    have hnum : negNumer ω v u₀ s (n + 1) =
        dilogStepTorus ω v u₀ s (n + 1 : ℤ) * negNumer ω v u₀ s n := rfl
    ext
    simp only [freeDilogCocycle, Units.val_mk0, Units.val_mul, val_freeDilogStepUnit]
    rw [hnum, map_mul]

/-- Forward recurrence `freeDilogCocycle (z + 1) = (freeDilogStepUnit (-(z + 1)))⁻¹ * ...`. -/
theorem freeDilogCocycle_add_one (hω : IsAlternatingForm ω) (v : Rˣ) {u₀ : Λ} (hu₀ : u₀ ≠ 0)
    (s z : ℤ) :
    freeDilogCocycle hω v hu₀ s (z + 1) =
      (freeDilogStepUnit hω v hu₀ s (-(z + 1)))⁻¹ * freeDilogCocycle hω v hu₀ s z := by
  have h := freeDilogCocycle_sub_one hω v hu₀ s (z + 1)
  rw [add_sub_cancel_right] at h
  rw [h, inv_mul_cancel_left]

/-- Shifted 1-cocycle identity `freeDilogCocycle m * Y_b * freeDilogCocycle (β b) =
Y_b * freeDilogCocycle (m + β b)` in `(FreeSkewFrac hω v)ˣ`. -/
theorem freeDilogCocycle_mul_freeMonUnitFrac (hω : IsAlternatingForm ω) (v : Rˣ) {u₀ : Λ}
    (hu₀ : u₀ ≠ 0) (s : ℤ) (β : Λ →+ ℤ) (hωu : ∀ a : Λ, ω u₀ a = s * β a) (b : Λ) (m : ℤ) :
    freeDilogCocycle hω v hu₀ s m * freeMonUnitFrac hω v b * freeDilogCocycle hω v hu₀ s (β b) =
      freeMonUnitFrac hω v b * freeDilogCocycle hω v hu₀ s (m + β b) := by
  induction m using Int.induction_on with
  | zero => simp
  | succ k ih =>
    have hinv : (freeDilogStepUnit hω v hu₀ s (-((k : ℤ) + 1)))⁻¹ * freeMonUnitFrac hω v b =
        freeMonUnitFrac hω v b *
          (freeDilogStepUnit hω v hu₀ s (-((k : ℤ) + 1) - β b))⁻¹ := by
      apply mul_left_cancel (a := freeDilogStepUnit hω v hu₀ s (-((k : ℤ) + 1)))
      rw [mul_inv_cancel_left, ← mul_assoc,
        freeDilogStepUnit_mul_freeMonUnitFrac hω v hu₀ s β hωu b, mul_assoc, mul_inv_cancel,
        mul_one]
    rw [freeDilogCocycle_add_one,
      mul_assoc ((freeDilogStepUnit hω v hu₀ s (-((k : ℤ) + 1)))⁻¹),
      mul_assoc ((freeDilogStepUnit hω v hu₀ s (-((k : ℤ) + 1)))⁻¹),
      ih, ← mul_assoc, hinv, mul_assoc,
      show -((k : ℤ) + 1) - β b = -((k : ℤ) + β b + 1) by omega,
      ← freeDilogCocycle_add_one, show (k : ℤ) + β b + 1 = (k : ℤ) + 1 + β b by omega]
  | pred k ih =>
    rw [freeDilogCocycle_sub_one, mul_assoc (freeDilogStepUnit hω v hu₀ s (- -(k : ℤ))),
      mul_assoc (freeDilogStepUnit hω v hu₀ s (- -(k : ℤ))), ih, ← mul_assoc,
      freeDilogStepUnit_mul_freeMonUnitFrac hω v hu₀ s β hωu b, mul_assoc,
      show - -(k : ℤ) - β b = -(-(k : ℤ) + β b) by omega,
      ← freeDilogCocycle_sub_one, show -(k : ℤ) + β b - 1 = -(k : ℤ) - 1 + β b by omega]

/-- Quantum dilogarithm rational conjugation `R`-algebra homomorphism
`LatticeTorus ω v →ₐ[R] FreeSkewFrac hω v` on an arbitrary free lattice `Λ`. -/
noncomputable def freeDilogConjTorusHom (hω : IsAlternatingForm ω) (v : Rˣ) {u₀ : Λ}
    (hu₀ : u₀ ≠ 0) (s : ℤ) (β : Λ →+ ℤ) (hωu : ∀ a : Λ, ω u₀ a = s * β a) :
    LatticeTorus ω v →ₐ[R] LatticeTorus.FreeSkewFrac hω v :=
  LatticeTorus.liftMonomialAlgHom
    (fun a ↦ ((freeMonUnitFrac hω v a * freeDilogCocycle hω v hu₀ s (β a) :
      (LatticeTorus.FreeSkewFrac hω v)ˣ) : LatticeTorus.FreeSkewFrac hω v))
    (by simp [freeMonUnitFrac, ← LatticeTorus.one_def])
    fun a b ↦ by
      rw [← Units.val_mul, mul_assoc (freeMonUnitFrac hω v a),
        ← mul_assoc (freeDilogCocycle hω v hu₀ s _),
        freeDilogCocycle_mul_freeMonUnitFrac hω v hu₀ s β hωu b (β a), ← mul_assoc,
        Units.val_mul, Units.val_mul, val_freeMonUnitFrac, val_freeMonUnitFrac, ← map_mul,
        LatticeTorus.monomial_mul_monomial, map_smul, Algebra.smul_mul_assoc, map_add]
      rfl

/-- Unapplied definitional equation for `freeDilogConjTorusHom`. -/
theorem freeDilogConjTorusHom_def (hω : IsAlternatingForm ω) (v : Rˣ) {u₀ : Λ} (hu₀ : u₀ ≠ 0)
    (s : ℤ) (β : Λ →+ ℤ) (hωu : ∀ a : Λ, ω u₀ a = s * β a) :
    freeDilogConjTorusHom hω v hu₀ s β hωu =
      LatticeTorus.liftMonomialAlgHom
        (fun a ↦ ((freeMonUnitFrac hω v a * freeDilogCocycle hω v hu₀ s (β a) :
          (LatticeTorus.FreeSkewFrac hω v)ˣ) : LatticeTorus.FreeSkewFrac hω v))
        (by simp [freeMonUnitFrac, ← LatticeTorus.one_def])
        (fun a b ↦ by
          rw [← Units.val_mul, mul_assoc (freeMonUnitFrac hω v a),
            ← mul_assoc (freeDilogCocycle hω v hu₀ s _),
            freeDilogCocycle_mul_freeMonUnitFrac hω v hu₀ s β hωu b (β a), ← mul_assoc,
            Units.val_mul, Units.val_mul, val_freeMonUnitFrac, val_freeMonUnitFrac, ← map_mul,
            LatticeTorus.monomial_mul_monomial, map_smul, Algebra.smul_mul_assoc, map_add]
          rfl) := by
  with_unfolding_all rfl

/-- Evaluation of `freeDilogConjTorusHom` on a monomial `monomial a`. -/
@[simp, grind =]
theorem freeDilogConjTorusHom_monomial (hω : IsAlternatingForm ω) (v : Rˣ) {u₀ : Λ}
    (hu₀ : u₀ ≠ 0) (s : ℤ) (β : Λ →+ ℤ) (hωu : ∀ a : Λ, ω u₀ a = s * β a) (a : Λ) :
    freeDilogConjTorusHom hω v hu₀ s β hωu (LatticeTorus.monomial a) =
      LatticeTorus.ofFreeTorus hω v (LatticeTorus.monomial a) *
        (freeDilogCocycle hω v hu₀ s (β a) : LatticeTorus.FreeSkewFrac hω v) := by
  with_unfolding_all exact LatticeTorus.liftMonomialAlgHom_monomial _ _ _ a

/-- Monomials in `ker β` are fixed by `freeDilogConjTorusHom`. -/
theorem freeDilogConjTorusHom_of_zero (hω : IsAlternatingForm ω) (v : Rˣ) {u₀ : Λ} (hu₀ : u₀ ≠ 0)
    (s : ℤ) (β : Λ →+ ℤ) (hωu : ∀ a : Λ, ω u₀ a = s * β a) {a : Λ} (ha : β a = 0) :
    freeDilogConjTorusHom hω v hu₀ s β hωu (LatticeTorus.monomial a) =
      LatticeTorus.ofFreeTorus hω v (LatticeTorus.monomial a) := by
  rw [freeDilogConjTorusHom_monomial, ha, freeDilogCocycle_zero, Units.val_one, mul_one]

/-- When `β a = -1`, `freeDilogConjTorusHom (monomial a)` expands to
`ofFreeTorus (monomial a + monomial (a + u₀))`. -/
theorem freeDilogConjTorusHom_of_neg_one (hω : IsAlternatingForm ω) (v : Rˣ) {u₀ : Λ}
    (hu₀ : u₀ ≠ 0) (s : ℤ) (β : Λ →+ ℤ) (hωu : ∀ a : Λ, ω u₀ a = s * β a) {a : Λ}
    (ha : β a = -1) :
    freeDilogConjTorusHom hω v hu₀ s β hωu (LatticeTorus.monomial a) =
      LatticeTorus.ofFreeTorus hω v
        (LatticeTorus.monomial a + LatticeTorus.monomial (a + u₀)) := by
  rw [freeDilogConjTorusHom_monomial, ha, freeDilogCocycle_neg_one, val_freeDilogStepUnit,
    ← map_mul]
  congr 1
  rw [dilogStepTorus_def, mul_add, mul_one, mul_smul_comm, LatticeTorus.monomial_mul_monomial,
    smul_smul, ← Units.val_mul, ← zpow_add]
  have hexp : (2 * (0 : ℤ) + 1) * s + -ω a u₀ = 0 := by
    rw [hω.neg_swap a u₀, neg_neg, hωu a, ha]; ring
  rw [hexp, zpow_zero, Units.val_one, one_smul]

/-- When `β u₀ = 0` and `β a = 1`, `freeDilogConjTorusHom` maps `monomial a + monomial (a + u₀)`
back to `ofFreeTorus (monomial a)`. -/
theorem freeDilogConjTorusHom_of_one (hω : IsAlternatingForm ω) (v : Rˣ) {u₀ : Λ} (hu₀ : u₀ ≠ 0)
    (s : ℤ) (β : Λ →+ ℤ) (hβ₀ : β u₀ = 0) (hωu : ∀ a : Λ, ω u₀ a = s * β a) {a : Λ}
    (ha : β a = 1) :
    freeDilogConjTorusHom hω v hu₀ s β hωu
        (LatticeTorus.monomial a + LatticeTorus.monomial (a + u₀)) =
      LatticeTorus.ofFreeTorus hω v (LatticeTorus.monomial a) := by
  have hau : β (a + u₀) = 1 := by rw [map_add, ha, hβ₀, add_zero]
  rw [map_add, freeDilogConjTorusHom_monomial, freeDilogConjTorusHom_monomial, ha, hau, ← add_mul,
    ← map_add, freeDilogCocycle_one, Units.val_inv_eq_inv_val, val_freeDilogStepUnit]
  have hprod : LatticeTorus.monomial a * dilogStepTorus ω v u₀ s (-1) =
      LatticeTorus.monomial a + LatticeTorus.monomial (a + u₀) := by
    rw [dilogStepTorus_def, mul_add, mul_one, mul_smul_comm, LatticeTorus.monomial_mul_monomial,
      smul_smul, ← Units.val_mul, ← zpow_add]
    have hexp : (2 * (-1 : ℤ) + 1) * s + -ω a u₀ = 0 := by
      rw [hω.neg_swap a u₀, neg_neg, hωu a, ha]; ring
    rw [hexp, zpow_zero, Units.val_one, one_smul]
  have hne : LatticeTorus.ofFreeTorus hω v (dilogStepTorus ω v u₀ s (-1)) ≠ 0 := by
    intro h0
    exact dilogStepTorus_ne_zero ω v hu₀ s (-1)
      (LatticeTorus.ofFreeTorus_injective hω v (h0.trans (map_zero _).symm))
  rw [← hprod, map_mul, mul_assoc, mul_inv_cancel₀ hne, mul_one]

private lemma freeDilogCocycle_mul_posTail_eq (hω : IsAlternatingForm ω) (v : Rˣ) {u₀ : Λ}
    (hu₀ : u₀ ≠ 0) (s : ℤ) (N : ℕ) {z : ℤ} (hz : z ≤ (N : ℤ)) :
    (freeDilogCocycle hω v hu₀ s z : LatticeTorus.FreeSkewFrac hω v) *
      LatticeTorus.ofFreeTorus hω v (posTail ω v u₀ s 0 N) =
      LatticeTorus.ofFreeTorus hω v (clearedDilogFactor ω v u₀ s N z) := by
  cases z with
  | ofNat n =>
    have hn : n ≤ N := Int.ofNat_le.mp hz
    have hsplit : posTail ω v u₀ s 0 N =
        posTail ω v u₀ s 0 n * posTail ω v u₀ s n (N - n) := by
      have h1 := posTail_add ω v u₀ s n (N - n)
      rwa [Nat.add_sub_of_le hn] at h1
    have hne : LatticeTorus.ofFreeTorus hω v (posTail ω v u₀ s 0 n) ≠ 0 := fun h0 ↦
      freePosTail_ne_zero hω v hu₀ s 0 n
        (LatticeTorus.ofFreeTorus_injective hω v (h0.trans (map_zero _).symm))
    change ((Units.mk0 (LatticeTorus.ofFreeTorus hω v (posTail ω v u₀ s 0 n)) _)⁻¹ :
      (LatticeTorus.FreeSkewFrac hω v)ˣ).val *
        LatticeTorus.ofFreeTorus hω v (posTail ω v u₀ s 0 N) =
      LatticeTorus.ofFreeTorus hω v (posTail ω v u₀ s n (N - n))
    rw [hsplit, map_mul, ← mul_assoc, Units.val_inv_eq_inv_val, Units.val_mk0,
      inv_mul_cancel₀ hne, one_mul]
  | negSucc n =>
    change LatticeTorus.ofFreeTorus hω v (negNumer ω v u₀ s n) *
      LatticeTorus.ofFreeTorus hω v (posTail ω v u₀ s 0 N) =
      LatticeTorus.ofFreeTorus hω v (negNumer ω v u₀ s n * posTail ω v u₀ s 0 N)
    exact (map_mul _ _ _).symm

/-- Injectivity of `freeDilogConjTorusHom` when `β u₀ = 0`, proved by clearing denominators
and projecting onto homogeneous `β`-degree strata. -/
theorem freeDilogConjTorusHom_injective (hω : IsAlternatingForm ω) (v : Rˣ) {u₀ : Λ}
    (hu₀ : u₀ ≠ 0) (s : ℤ) (β : Λ →+ ℤ) (hβ₀ : β u₀ = 0)
    (hωu : ∀ a : Λ, ω u₀ a = s * β a) :
    Function.Injective (freeDilogConjTorusHom hω v hu₀ s β hωu) := by
  classical
  have : IsDomain (LatticeTorus ω v) := LatticeTorus.isDomain_of_free hω v
  rw [injective_iff_map_eq_zero]
  intro f hf
  by_contra hf0
  obtain ⟨a₀, ha₀⟩ : f.toFinsupp.support.Nonempty :=
    Finsupp.support_nonempty_iff.mpr fun h ↦ hf0 (LatticeTorus.ext h)
  let N : ℕ := f.toFinsupp.support.sup fun a ↦ (β a).toNat
  let M : Finset ℤ := f.toFinsupp.support.image β
  have hf_sum : f = ∑ m ∈ M, degProj ω v β m f := by
    ext b
    rw [map_sum]
    by_cases hb : b ∈ f.toFinsupp.support
    · rw [Finset.sum_eq_single (β b)
        (fun m _ hmb ↦ by simp [hmb.symm])
        (fun hnot ↦ (hnot (Finset.mem_image_of_mem β hb)).elim)]
      simp
    · rw [LatticeTorus.coeff_def, Finsupp.notMem_support_iff.mp hb, Finset.sum_eq_zero]
      intro m _
      simp [LatticeTorus.coeff_def, Finsupp.notMem_support_iff.mp hb]
  have hhom_deg : ∀ m : ℤ,
      freeDilogConjTorusHom hω v hu₀ s β hωu (degProj ω v β m f) =
        LatticeTorus.ofFreeTorus hω v (degProj ω v β m f) *
          (freeDilogCocycle hω v hu₀ s m : LatticeTorus.FreeSkewFrac hω v) := by
    intro m
    rw [LatticeTorus.eq_sum_toFinsupp (degProj ω v β m f), Finsupp.sum, map_sum, map_sum,
      Finset.sum_mul]
    refine Finset.sum_congr rfl fun a ha ↦ ?_
    have ham : β a = m := by
      by_contra hne
      exact Finsupp.mem_support_iff.mp ha (by simp [hne])
    rw [map_smul, map_smul, freeDilogConjTorusHom_monomial, ham, Algebra.smul_mul_assoc]
  have hclear : ∑ m ∈ M, degProj ω v β m f * clearedDilogFactor ω v u₀ s N m = 0 := by
    apply LatticeTorus.ofFreeTorus_injective hω v
    rw [map_zero, map_sum]
    have hmul0 : freeDilogConjTorusHom hω v hu₀ s β hωu f *
        LatticeTorus.ofFreeTorus hω v (posTail ω v u₀ s 0 N) = 0 := by rw [hf, zero_mul]
    rw [← hmul0]
    conv_rhs => rw [hf_sum]
    rw [map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    rcases Finset.mem_image.mp hm with ⟨a, ha, rfl⟩
    have hle : β a ≤ (N : ℤ) :=
      (Int.self_le_toNat _).trans (Nat.cast_le.mpr
        (Finset.le_sup (f := fun b : Λ ↦ (β b).toNat) ha))
    rw [hhom_deg (β a), mul_assoc, freeDilogCocycle_mul_posTail_eq hω v hu₀ s N hle, map_mul]
  have hsupp_clear : ∀ m : ℤ,
      ∀ c ∈ (clearedDilogFactor ω v u₀ s N m).toFinsupp.support, β c = 0 := by
    intro m
    cases m with
    | ofNat n => exact support_posTail_ker_beta hβ₀ s n (N - n)
    | negSucc n =>
      exact support_mul_ker_beta (support_negNumer_ker_beta hβ₀ s n)
        (support_posTail_ker_beta hβ₀ s 0 N)
  have hsupp_prod : ∀ (m : ℤ) (d : Λ),
      d ∈ (degProj ω v β m f * clearedDilogFactor ω v u₀ s N m).toFinsupp.support →
        β d = m := by
    intro m d hd
    rw [LatticeTorus.mul_def] at hd
    rcases Finset.mem_biUnion.mp (Finsupp.support_sum hd) with ⟨a, ha, hda⟩
    rcases Finset.mem_biUnion.mp (Finsupp.support_sum hda) with ⟨c, hc, hdac⟩
    have hd_eq : d = a + c := Finset.mem_singleton.mp (Finsupp.support_single_subset hdac)
    have ham : β a = m := by
      by_contra hne
      exact Finsupp.mem_support_iff.mp ha (by simp [hne])
    rw [hd_eq, map_add, ham, hsupp_clear m c hc, add_zero]
  have hproj_m0 : degProj ω v β (β a₀) f * clearedDilogFactor ω v u₀ s N (β a₀) = 0 := by
    have hp := congrArg (degProj ω v β (β a₀)) hclear
    rw [map_zero, map_sum, Finset.sum_eq_single (β a₀)] at hp
    · have hid : ∀ g : LatticeTorus ω v, (∀ d ∈ g.toFinsupp.support, β d = β a₀) →
          degProj ω v β (β a₀) g = g := fun g hg ↦ by
        ext d
        by_cases hd : d ∈ g.toFinsupp.support
        · simp [hg d hd]
        · simp [LatticeTorus.coeff_def, Finsupp.notMem_support_iff.mp hd]
      rwa [hid _ (hsupp_prod (β a₀))] at hp
    · intro m _ hm0
      ext d
      by_cases hd : d ∈
          (degProj ω v β m f * clearedDilogFactor ω v u₀ s N m).toFinsupp.support
      · have hbm : β d = m := hsupp_prod m d hd
        simp [hbm, hm0]
      · simp [LatticeTorus.coeff_def, Finsupp.notMem_support_iff.mp hd]
    · intro hnot
      exact (hnot (Finset.mem_image_of_mem β ha₀)).elim
  have hcf_ne : clearedDilogFactor ω v u₀ s N (β a₀) ≠ 0 := by
    cases β a₀ with
    | ofNat n => exact freePosTail_ne_zero hω v hu₀ s n (N - n)
    | negSucc n =>
      exact mul_ne_zero (freeNegNumer_ne_zero hω v hu₀ s n)
        (freePosTail_ne_zero hω v hu₀ s 0 N)
  have hdeg0 : degProj ω v β (β a₀) f = 0 :=
    (mul_eq_zero.mp hproj_m0).resolve_right hcf_ne
  have ha₀_coeff :
      LatticeTorus.coeff a₀ (degProj ω v β (β a₀) f) = LatticeTorus.coeff a₀ f := by simp
  rw [hdeg0, map_zero] at ha₀_coeff
  exact Finsupp.mem_support_iff.mp ha₀ ha₀_coeff.symm

/-- Arbitrary-rank quantum dilogarithm rational conjugation `R`-algebra automorphism
`FreeSkewFrac hω v ≃ₐ[R] FreeSkewFrac hω v`. -/
noncomputable def freeDilogConjSkewFracAlgEquiv (hω : IsAlternatingForm ω) (v : Rˣ) {u₀ : Λ}
    (hu₀ : u₀ ≠ 0) (s : ℤ) (β : Λ →+ ℤ) (hβ₀ : β u₀ = 0)
    (hωu : ∀ a : Λ, ω u₀ a = s * β a) :
    LatticeTorus.FreeSkewFrac hω v ≃ₐ[R] LatticeTorus.FreeSkewFrac hω v := by
  let _ : DivisionRing (LatticeTorus.FreeSkewFrac hω v) :=
    LatticeTorus.instDivisionRingFreeSkewFrac hω v
  let Φ : LatticeTorus.FreeSkewFrac hω v →ₐ[R] LatticeTorus.FreeSkewFrac hω v :=
    LatticeTorus.liftFreeSkewFracAlgHom hω hω v (freeDilogConjTorusHom hω v hu₀ s β hωu)
      (freeDilogConjTorusHom_injective hω v hu₀ s β hβ₀ hωu)
  have hΦ_ker : ∀ g : LatticeTorus ω v, (∀ c ∈ g.toFinsupp.support, β c = 0) →
      Φ (LatticeTorus.ofFreeTorus hω v g) = LatticeTorus.ofFreeTorus hω v g := by
    intro g hg
    rw [LatticeTorus.eq_sum_toFinsupp g, Finsupp.sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun c hc ↦ ?_
    rw [map_smul, map_smul]
    congr 1
    change LatticeTorus.liftFreeSkewFracAlgHom hω hω v _ _
      (LatticeTorus.ofFreeTorus hω v (LatticeTorus.monomial c)) = _
    rw [LatticeTorus.liftFreeSkewFracAlgHom_ofFreeTorus,
      freeDilogConjTorusHom_of_zero hω v hu₀ s β hωu (hg c hc)]
  have hΦ_cocycle : ∀ z : ℤ,
      Φ (freeDilogCocycle hω v hu₀ s z : LatticeTorus.FreeSkewFrac hω v) =
        (freeDilogCocycle hω v hu₀ s z : LatticeTorus.FreeSkewFrac hω v) := by
    intro z
    cases z with
    | ofNat n =>
      change Φ ((LatticeTorus.ofFreeTorus hω v (posTail ω v u₀ s 0 n))⁻¹) =
        (LatticeTorus.ofFreeTorus hω v (posTail ω v u₀ s 0 n))⁻¹
      rw [map_inv₀, hΦ_ker _ (support_posTail_ker_beta hβ₀ s 0 n)]
    | negSucc n =>
      change Φ (LatticeTorus.ofFreeTorus hω v (negNumer ω v u₀ s n)) =
        LatticeTorus.ofFreeTorus hω v (negNumer ω v u₀ s n)
      exact hΦ_ker _ (support_negNumer_ker_beta hβ₀ s n)
  have hΦ_ofFreeTorus_surj :
      ∀ x : LatticeTorus ω v, LatticeTorus.ofFreeTorus hω v x ∈ Set.range Φ := by
    intro x
    induction x using LatticeTorus.induction_on with
    | zero => exact ⟨0, by simp⟩
    | add x₁ x₂ hx₁ hx₂ =>
      rcases hx₁ with ⟨y₁, hy₁⟩; rcases hx₂ with ⟨y₂, hy₂⟩
      exact ⟨y₁ + y₂, by rw [map_add, hy₁, hy₂, map_add]⟩
    | monomial_smul a r =>
      refine ⟨r • (LatticeTorus.ofFreeTorus hω v (LatticeTorus.monomial a) *
        (((freeDilogCocycle hω v hu₀ s (β a))⁻¹ : (LatticeTorus.FreeSkewFrac hω v)ˣ) :
          LatticeTorus.FreeSkewFrac hω v)), ?_⟩
      rw [map_smul, map_mul,
        show Φ (LatticeTorus.ofFreeTorus hω v (LatticeTorus.monomial a)) =
          freeDilogConjTorusHom hω v hu₀ s β hωu (LatticeTorus.monomial a) from
            LatticeTorus.liftFreeSkewFracAlgHom_ofFreeTorus _ _ _ _ _ _,
        freeDilogConjTorusHom_monomial, Units.val_inv_eq_inv_val, map_inv₀, hΦ_cocycle,
        mul_assoc, mul_inv_cancel₀ (Units.ne_zero _), mul_one, map_smul]
  refine AlgEquiv.ofBijective Φ ⟨Φ.toRingHom.injective, ?_⟩
  let _ := LatticeTorus.isDomain_of_free hω v
  let _ := LatticeTorus.oreSetOfFree hω v
  refine OreLocalization.ind fun x s_den ↦ ?_
  rcases hΦ_ofFreeTorus_surj x with ⟨yx, hyx⟩
  rcases hΦ_ofFreeTorus_surj s_den with ⟨ys, hys⟩
  refine ⟨ys⁻¹ * yx, ?_⟩
  have hcancel : LatticeTorus.ofFreeTorus hω v (s_den : LatticeTorus ω v) * (x /ₒ s_den) =
      LatticeTorus.ofFreeTorus hω v x := LatticeTorus.ofFreeTorus_mul_oreDiv hω v x s_den
  have hs_ne : LatticeTorus.ofFreeTorus hω v (s_den : LatticeTorus ω v) ≠ 0 := fun h0 ↦
    nonZeroDivisors.coe_ne_zero s_den
      (LatticeTorus.ofFreeTorus_injective hω v (h0.trans (map_zero _).symm))
  rw [map_mul, map_inv₀, hys, hyx, ← hcancel, inv_mul_cancel_left₀ hs_ne]

/-- Compatibility of `freeDilogConjSkewFracAlgEquiv` with `ofFreeTorus`. -/
@[simp, grind =]
theorem freeDilogConjSkewFracAlgEquiv_ofFreeTorus (hω : IsAlternatingForm ω) (v : Rˣ) {u₀ : Λ}
    (hu₀ : u₀ ≠ 0) (s : ℤ) (β : Λ →+ ℤ) (hβ₀ : β u₀ = 0)
    (hωu : ∀ a : Λ, ω u₀ a = s * β a) (x : LatticeTorus ω v) :
    freeDilogConjSkewFracAlgEquiv hω v hu₀ s β hβ₀ hωu (LatticeTorus.ofFreeTorus hω v x) =
      freeDilogConjTorusHom hω v hu₀ s β hωu x := by
  with_unfolding_all exact LatticeTorus.liftFreeSkewFracAlgHom_ofFreeTorus hω hω v _ _ x

/-- Evaluation of `freeDilogConjSkewFracAlgEquiv` on an embedded monomial
`ofFreeTorus (monomial a)`. -/
@[grind =]
theorem freeDilogConjSkewFracAlgEquiv_monomial (hω : IsAlternatingForm ω) (v : Rˣ) {u₀ : Λ}
    (hu₀ : u₀ ≠ 0) (s : ℤ) (β : Λ →+ ℤ) (hβ₀ : β u₀ = 0)
    (hωu : ∀ a : Λ, ω u₀ a = s * β a) (a : Λ) :
    freeDilogConjSkewFracAlgEquiv hω v hu₀ s β hβ₀ hωu
        (LatticeTorus.ofFreeTorus hω v (LatticeTorus.monomial a)) =
      LatticeTorus.ofFreeTorus hω v (LatticeTorus.monomial a) *
        (freeDilogCocycle hω v hu₀ s (β a) : LatticeTorus.FreeSkewFrac hω v) := by
  rw [freeDilogConjSkewFracAlgEquiv_ofFreeTorus, freeDilogConjTorusHom_monomial]

end ArbitraryFreeDilog

end QuantumCluster
