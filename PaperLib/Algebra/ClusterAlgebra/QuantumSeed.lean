/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.QuantumGroup.QuantumTorus.LatticeTorus
public import TauCeti.Algebra.Cluster.ExchangeMatrix.Mutation

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.RingTheory.Localization.Submodule
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Tactic.Ring

/-!
# Quantum Cluster Seeds, Rational Dilogarithm Conjugation, and Quantum Exchange Relations

This module develops Fock--Goncharov and Berenstein--Zelevinsky quantum cluster mutations in the
Goldie skew fraction division ring `QuantumTorus.LatticeTorus.SkewFrac` over any commutative
Noetherian domain `R`:

1. **Quantum dilogarithm rational conjugation**: Given a finite-rank free `ℤ`-lattice `Λ` with
   alternating form `ω`, a nonzero primitive/isotropic vector `u₀ : Λ`, step `s : ℤ`, and grading
   `β : Λ →+ ℤ` with `β u₀ = 0` and `∀ a, ω u₀ a = s * β a`, we construct the `ℤ`-indexed quantum
   dilogarithm Pochhammer cocycle `dilogCocycle` in `(SkewFrac hω v)ˣ`, prove its shifted 1-cocycle
   law against `monomial b`, lift it to an injective `R`-algebra homomorphism `dilogConjTorusHom`
   via `β`-grading support disjointness, and extend it to a division-algebra automorphism
   `dilogConjSkewFracAlgEquiv : SkewFrac hω v ≃ₐ[R] SkewFrac hω v`.
2. **Skew quivers, lattice seeds, and monomial basis mutations**: `SkewQuiver` and
   `SkewLatticeSeed` package skew-symmetric exchange matrices with frozen vertices alongside
   involutive positive and negative monomial basis mutations (`mutateBasisPosEquiv`,
   `mutateBasisNegEquiv`) and seed mutation `SkewLatticeSeed.mutate`.
3. **Berenstein--Zelevinsky compatible pairs, quantum `𝒜`-exchange, and universal Laurent rings**:
   `CompatiblePair` formalizes ensemble/compatible skew pairs `(b, ω_A)` satisfying
   `∑_r b_{rk} ω_A(f_r, f_j) = d δ_{j, row(k)}`, proves `aVec P k ≠ 0`, constructs the quantum
   `𝒜`-mutation automorphism `dilogAMutateAlgEquiv`, proves the quantum `𝒜`-exchange relation
   `clusterVar_mul_mutatedClusterVar`, and defines `universalLaurentSubalgebra` and
   `upperBoundSubalgebra`.

## Main declarations

* `QuantumCluster.dilogStepTorus`, `QuantumCluster.dilogStepUnit`, `QuantumCluster.dilogCocycle`,
  `QuantumCluster.dilogConjTorusHom`, `QuantumCluster.dilogConjTorusHom_injective`,
  `QuantumCluster.dilogConjSkewFracAlgEquiv`
* `QuantumCluster.SkewQuiver`, `QuantumCluster.SkewQuiver.mutate`,
  `QuantumCluster.SkewQuiver.mutate_mutate`, `QuantumCluster.SkewLatticeSeed`,
  `QuantumCluster.mutateBasisPosEquiv`, `QuantumCluster.mutateBasisNegEquiv`,
  `QuantumCluster.SkewLatticeSeed.mutate`
* `QuantumCluster.CompatiblePair`, `QuantumCluster.CompatiblePair.aVec`,
  `QuantumCluster.CompatiblePair.dilogAMutateAlgEquiv`,
  `QuantumCluster.CompatiblePair.clusterVar`, `QuantumCluster.CompatiblePair.mutatedClusterVar`,
  `QuantumCluster.CompatiblePair.clusterVar_mul_mutatedClusterVar`
* `QuantumCluster.universalLaurentSubalgebra`, `QuantumCluster.upperBoundSubalgebra`,
  `QuantumCluster.universalLaurent_le_upperBound`, `QuantumCluster.a1CompatiblePair`
-/

@[expose] public section

open Matrix QuantumTorus

namespace QuantumCluster

/-! ### 1. Quantum Dilogarithm Rational Conjugation in `SkewFrac` -/

section DilogConjugation

variable {Λ R : Type*} [AddCommGroup Λ] [CommRing R]

/-- Single linear factor `1 + v^((2k + 1)s) Y_{u₀}` of the rational quantum dilogarithm action. -/
noncomputable def dilogStepTorus (ω : Λ →ₗ[ℤ] Λ →ₗ[ℤ] ℤ) (v : Rˣ) (u₀ : Λ) (s k : ℤ) :
    LatticeTorus ω v :=
  1 + ((v ^ ((2 * k + 1) * s) : Rˣ) : R) • LatticeTorus.monomial u₀

/-- Unfolded linear factor expression for `dilogStepTorus`. -/
theorem dilogStepTorus_def (ω : Λ →ₗ[ℤ] Λ →ₗ[ℤ] ℤ) (v : Rˣ) (u₀ : Λ) (s k : ℤ) :
    dilogStepTorus ω v u₀ s k =
      1 + ((v ^ ((2 * k + 1) * s) : Rˣ) : R) • LatticeTorus.monomial u₀ := rfl

theorem dilogStepTorus_ne_zero [Nontrivial R] (ω : Λ →ₗ[ℤ] Λ →ₗ[ℤ] ℤ) (v : Rˣ) {u₀ : Λ}
    (hu₀ : u₀ ≠ 0) (s k : ℤ) :
    dilogStepTorus ω v u₀ s k ≠ 0 := by
  intro h0
  classical
  have hc := congrArg (LatticeTorus.coeff (0 : Λ)) h0
  simp only [dilogStepTorus, map_add, map_smul, LatticeTorus.coeff_one, ↓reduceIte,
    LatticeTorus.coeff_monomial, hu₀, smul_zero, add_zero, map_zero] at hc
  exact one_ne_zero hc

/-- Shift commutation law `(1 + v^((2k+1)s) Y_{u₀}) Y_b = Y_b (1 + v^((2(k - β b)+1)s) Y_{u₀})`
whenever `ω u₀ a = s * β a`. -/
theorem dilogStepTorus_mul_monomial {ω : Λ →ₗ[ℤ] Λ →ₗ[ℤ] ℤ} (hω : IsAlternatingForm ω) (v : Rˣ)
    (u₀ : Λ) (s : ℤ) (β : Λ →+ ℤ) (hωu : ∀ a : Λ, ω u₀ a = s * β a) (b : Λ) (k : ℤ) :
    dilogStepTorus ω v u₀ s k * LatticeTorus.monomial b =
      LatticeTorus.monomial b * dilogStepTorus ω v u₀ s (k - β b) := by
  dsimp only [dilogStepTorus]
  rw [add_mul, one_mul, mul_add, mul_one, smul_mul_assoc, mul_smul_comm,
    LatticeTorus.monomial_comm hω u₀ b, smul_smul, ← Units.val_mul, ← zpow_add]
  have hexp : (2 * k + 1) * s + -2 * ω u₀ b = (2 * (k - β b) + 1) * s := by
    rw [hωu b]; ring
  rw [hexp]

/-- Ascending denominator product `∏_{j=0}^{n-1} (1 + v^((-2(start + j) - 1)s) Y_{u₀})`. -/
noncomputable def posTail (ω : Λ →ₗ[ℤ] Λ →ₗ[ℤ] ℤ) (v : Rˣ) (u₀ : Λ) (s : ℤ) (start : ℕ) :
    ℕ → LatticeTorus ω v
  | 0 => 1
  | n + 1 => posTail ω v u₀ s start n * dilogStepTorus ω v u₀ s (-(start + n + 1 : ℤ))

/-- Ascending numerator product `(1 + v^((2n+1)s) Y_{u₀}) ⋯ (1 + v^s Y_{u₀})` for negative
degrees. -/
noncomputable def negNumer (ω : Λ →ₗ[ℤ] Λ →ₗ[ℤ] ℤ) (v : Rˣ) (u₀ : Λ) (s : ℤ) :
    ℕ → LatticeTorus ω v
  | 0 => dilogStepTorus ω v u₀ s 0
  | n + 1 => dilogStepTorus ω v u₀ s (n + 1 : ℤ) * negNumer ω v u₀ s n

theorem posTail_add (ω : Λ →ₗ[ℤ] Λ →ₗ[ℤ] ℤ) (v : Rˣ) (u₀ : Λ) (s : ℤ) (n : ℕ) :
    ∀ k : ℕ, posTail ω v u₀ s 0 (n + k) = posTail ω v u₀ s 0 n * posTail ω v u₀ s n k
  | 0 => by simp [posTail]
  | k + 1 => by
    rw [← Nat.add_assoc, posTail, posTail_add ω v u₀ s n k, posTail, mul_assoc]
    have hexp : -(↑(0 : ℕ) + ↑(n + k) + 1 : ℤ) = -((n : ℤ) + (k : ℤ) + 1) := by
      push_cast; ring
    rw [hexp]

theorem support_mul_ker_beta {ω : Λ →ₗ[ℤ] Λ →ₗ[ℤ] ℤ} {v : Rˣ} {β : Λ →+ ℤ}
    {f g : LatticeTorus ω v}
    (hf : ∀ a ∈ f.toFinsupp.support, β a = 0)
    (hg : ∀ b ∈ g.toFinsupp.support, β b = 0) :
    ∀ c ∈ (f * g).toFinsupp.support, β c = 0 := by
  classical
  intro c hc
  rw [LatticeTorus.mul_def] at hc
  rcases Finset.mem_biUnion.mp (Finsupp.support_sum hc) with ⟨a, ha, hca⟩
  rcases Finset.mem_biUnion.mp (Finsupp.support_sum hca) with ⟨b, hb, hcab⟩
  have h1 : c = a + b := Finset.mem_singleton.mp (Finsupp.support_single_subset hcab)
  rw [h1, map_add, hf a ha, hg b hb, add_zero]

theorem support_dilogStepTorus_ker_beta {ω : Λ →ₗ[ℤ] Λ →ₗ[ℤ] ℤ} {v : Rˣ} {u₀ : Λ}
    {β : Λ →+ ℤ} (hβ₀ : β u₀ = 0) (s k : ℤ) :
    ∀ c ∈ (dilogStepTorus ω v u₀ s k).toFinsupp.support, β c = 0 := by
  classical
  intro c hc
  dsimp only [dilogStepTorus] at hc
  rcases Finset.mem_union.mp (Finsupp.support_add hc) with hc1 | hc2
  · have hc0 : c = 0 := Finset.mem_singleton.mp
      (Finsupp.support_single_subset (by simpa [LatticeTorus.one_def, LatticeTorus.monomial_def]
        using hc1))
    rw [hc0, map_zero]
  · have hcu : c = u₀ := by
      by_contra hne
      exact Finsupp.mem_support_iff.mp hc2
        (by simp [LatticeTorus.monomial_def, Ne.symm hne])
    rw [hcu, hβ₀]

theorem support_posTail_ker_beta {ω : Λ →ₗ[ℤ] Λ →ₗ[ℤ] ℤ} {v : Rˣ} {u₀ : Λ}
    {β : Λ →+ ℤ} (hβ₀ : β u₀ = 0) (s : ℤ) (start : ℕ) :
    ∀ n : ℕ, ∀ c ∈ (posTail ω v u₀ s start n).toFinsupp.support, β c = 0
  | 0, c, hc => by
    classical
    have hc0 : c = 0 := Finset.mem_singleton.mp
      (Finsupp.support_single_subset (by simpa [posTail, LatticeTorus.one_def,
        LatticeTorus.monomial_def] using hc))
    rw [hc0, map_zero]
  | n + 1, c, hc =>
    support_mul_ker_beta (support_posTail_ker_beta hβ₀ s start n)
      (support_dilogStepTorus_ker_beta hβ₀ s _) c hc

theorem support_negNumer_ker_beta {ω : Λ →ₗ[ℤ] Λ →ₗ[ℤ] ℤ} {v : Rˣ} {u₀ : Λ}
    {β : Λ →+ ℤ} (hβ₀ : β u₀ = 0) (s : ℤ) :
    ∀ n : ℕ, ∀ c ∈ (negNumer ω v u₀ s n).toFinsupp.support, β c = 0
  | 0 => support_dilogStepTorus_ker_beta hβ₀ s 0
  | n + 1 => support_mul_ker_beta (support_dilogStepTorus_ker_beta hβ₀ s _)
      (support_negNumer_ker_beta hβ₀ s n)

section FreeFiniteSkewFrac

variable [Module.Free ℤ Λ] [Module.Finite ℤ Λ] [IsDomain R] [IsNoetherianRing R]
variable {ω : Λ →ₗ[ℤ] Λ →ₗ[ℤ] ℤ}

omit [IsNoetherianRing R] in
theorem posTail_ne_zero (hω : IsAlternatingForm ω) (v : Rˣ) {u₀ : Λ} (hu₀ : u₀ ≠ 0) (s : ℤ)
    (start : ℕ) : ∀ n : ℕ, posTail ω v u₀ s start n ≠ 0
  | 0 => by
    have : IsDomain (LatticeTorus ω v) := LatticeTorus.isDomain_of_free_finite hω v
    exact one_ne_zero
  | n + 1 => by
    have : IsDomain (LatticeTorus ω v) := LatticeTorus.isDomain_of_free_finite hω v
    exact mul_ne_zero (posTail_ne_zero hω v hu₀ s start n)
      (dilogStepTorus_ne_zero ω v hu₀ s _)

omit [IsNoetherianRing R] in
theorem negNumer_ne_zero (hω : IsAlternatingForm ω) (v : Rˣ) {u₀ : Λ} (hu₀ : u₀ ≠ 0) (s : ℤ) :
    ∀ n : ℕ, negNumer ω v u₀ s n ≠ 0
  | 0 => dilogStepTorus_ne_zero ω v hu₀ s 0
  | n + 1 => by
    have : IsDomain (LatticeTorus ω v) := LatticeTorus.isDomain_of_free_finite hω v
    exact mul_ne_zero (dilogStepTorus_ne_zero ω v hu₀ s _) (negNumer_ne_zero hω v hu₀ s n)

/-- Unit in `(SkewFrac hω v)ˣ` attached to `dilogStepTorus ω v u₀ s k`. -/
noncomputable def dilogStepUnit (hω : IsAlternatingForm ω) (v : Rˣ) {u₀ : Λ} (hu₀ : u₀ ≠ 0)
    (s k : ℤ) : (LatticeTorus.SkewFrac hω v)ˣ :=
  Units.mk0 (LatticeTorus.ofTorus hω v (dilogStepTorus ω v u₀ s k)) fun h0 ↦
    dilogStepTorus_ne_zero ω v hu₀ s k
      (LatticeTorus.ofTorus_injective hω v (h0.trans (map_zero _).symm))

@[simp, grind =]
theorem val_dilogStepUnit (hω : IsAlternatingForm ω) (v : Rˣ) {u₀ : Λ} (hu₀ : u₀ ≠ 0)
    (s k : ℤ) :
    ((dilogStepUnit hω v hu₀ s k : (LatticeTorus.SkewFrac hω v)ˣ) :
      LatticeTorus.SkewFrac hω v) =
      LatticeTorus.ofTorus hω v (dilogStepTorus ω v u₀ s k) := rfl

/-- Monomial unit `ofTorus (monomial a)` in `(SkewFrac hω v)ˣ`. -/
noncomputable def monUnitFrac (hω : IsAlternatingForm ω) (v : Rˣ) (a : Λ) :
    (LatticeTorus.SkewFrac hω v)ˣ :=
  Units.map (LatticeTorus.ofTorus hω v).toMonoidHom (LatticeTorus.monomialUnit hω a)

@[simp, grind =]
theorem val_monUnitFrac (hω : IsAlternatingForm ω) (v : Rˣ) (a : Λ) :
    ((monUnitFrac hω v a : (LatticeTorus.SkewFrac hω v)ˣ) : LatticeTorus.SkewFrac hω v) =
      LatticeTorus.ofTorus hω v (LatticeTorus.monomial a) := rfl

theorem dilogStepUnit_mul_monUnitFrac (hω : IsAlternatingForm ω) (v : Rˣ) {u₀ : Λ}
    (hu₀ : u₀ ≠ 0) (s : ℤ) (β : Λ →+ ℤ) (hωu : ∀ a : Λ, ω u₀ a = s * β a) (b : Λ) (k : ℤ) :
    dilogStepUnit hω v hu₀ s k * monUnitFrac hω v b =
      monUnitFrac hω v b * dilogStepUnit hω v hu₀ s (k - β b) := by
  ext
  simp only [Units.val_mul, val_dilogStepUnit, val_monUnitFrac, ← map_mul]
  exact congrArg (LatticeTorus.ofTorus hω v) (dilogStepTorus_mul_monomial hω v u₀ s β hωu b k)

/-- `ℤ`-indexed quantum dilogarithm Pochhammer unit cocycle in `(SkewFrac hω v)ˣ`. -/
noncomputable def dilogCocycle (hω : IsAlternatingForm ω) (v : Rˣ) {u₀ : Λ} (hu₀ : u₀ ≠ 0)
    (s : ℤ) : ℤ → (LatticeTorus.SkewFrac hω v)ˣ
  | Int.ofNat n =>
      (Units.mk0 (LatticeTorus.ofTorus hω v (posTail ω v u₀ s 0 n)) fun h0 ↦
        posTail_ne_zero hω v hu₀ s 0 n
          (LatticeTorus.ofTorus_injective hω v (h0.trans (map_zero _).symm)))⁻¹
  | Int.negSucc n =>
      Units.mk0 (LatticeTorus.ofTorus hω v (negNumer ω v u₀ s n)) fun h0 ↦
        negNumer_ne_zero hω v hu₀ s n
          (LatticeTorus.ofTorus_injective hω v (h0.trans (map_zero _).symm))

@[simp, grind =]
theorem dilogCocycle_zero (hω : IsAlternatingForm ω) (v : Rˣ) {u₀ : Λ} (hu₀ : u₀ ≠ 0) (s : ℤ) :
    dilogCocycle hω v hu₀ s 0 = 1 := by
  ext
  change ((Units.mk0 (LatticeTorus.ofTorus hω v 1) _)⁻¹ : (LatticeTorus.SkewFrac hω v)ˣ).val = 1
  simp

@[simp, grind =]
theorem dilogCocycle_neg_one (hω : IsAlternatingForm ω) (v : Rˣ) {u₀ : Λ} (hu₀ : u₀ ≠ 0)
    (s : ℤ) :
    dilogCocycle hω v hu₀ s (-1) = dilogStepUnit hω v hu₀ s 0 := by
  ext
  rfl

theorem dilogCocycle_sub_one (hω : IsAlternatingForm ω) (v : Rˣ) {u₀ : Λ} (hu₀ : u₀ ≠ 0)
    (s z : ℤ) :
    dilogCocycle hω v hu₀ s (z - 1) =
      dilogStepUnit hω v hu₀ s (-z) * dilogCocycle hω v hu₀ s z := by
  cases z with
  | ofNat n =>
    cases n with
    | zero => simp
    | succ k =>
      have hsub : (Int.ofNat (k + 1)) - 1 = Int.ofNat k :=
        show ((k + 1 : ℕ) : ℤ) - 1 = (k : ℤ) by omega
      rw [hsub]
      apply mul_left_cancel (a := Units.mk0 (LatticeTorus.ofTorus hω v (posTail ω v u₀ s 0 k))
        fun h0 ↦ posTail_ne_zero hω v hu₀ s 0 k
          (LatticeTorus.ofTorus_injective hω v (h0.trans (map_zero _).symm)))
      ext
      simp only [dilogCocycle, mul_inv_cancel, Units.val_one, Units.val_mul, Units.val_mk0,
        val_dilogStepUnit]
      have hsucc : posTail ω v u₀ s 0 (k + 1) =
          posTail ω v u₀ s 0 k * dilogStepTorus ω v u₀ s (-(Int.ofNat (k + 1))) := by
        simp [posTail, add_comm]
      have hu : LatticeTorus.ofTorus hω v (posTail ω v u₀ s 0 k) *
          LatticeTorus.ofTorus hω v (dilogStepTorus ω v u₀ s (-Int.ofNat (k + 1))) =
          LatticeTorus.ofTorus hω v (posTail ω v u₀ s 0 (k + 1)) := by
        rw [← map_mul, hsucc]
      rw [← mul_assoc, hu]
      exact (mul_inv_cancel₀ (fun h0 ↦ posTail_ne_zero hω v hu₀ s 0 (k + 1)
        (LatticeTorus.ofTorus_injective hω v (h0.trans (map_zero _).symm)))).symm
  | negSucc n =>
    have hsub : Int.negSucc n - 1 = Int.negSucc (n + 1) := rfl
    have hneg : -(Int.negSucc n) = (n + 1 : ℤ) := rfl
    rw [hsub, hneg]
    ext
    simp [dilogCocycle, negNumer, map_mul]

theorem dilogCocycle_add_one (hω : IsAlternatingForm ω) (v : Rˣ) {u₀ : Λ} (hu₀ : u₀ ≠ 0)
    (s z : ℤ) :
    dilogCocycle hω v hu₀ s (z + 1) =
      (dilogStepUnit hω v hu₀ s (-(z + 1)))⁻¹ * dilogCocycle hω v hu₀ s z := by
  have h := dilogCocycle_sub_one hω v hu₀ s (z + 1)
  rw [add_sub_cancel_right] at h
  rw [h, inv_mul_cancel_left]

/-- Shifted 1-cocycle identity `dilogCocycle m * Y_b * dilogCocycle (β b) =
Y_b * dilogCocycle (m + β b)` in `(SkewFrac hω v)ˣ`. -/
theorem dilogCocycle_mul_monUnitFrac (hω : IsAlternatingForm ω) (v : Rˣ) {u₀ : Λ}
    (hu₀ : u₀ ≠ 0) (s : ℤ) (β : Λ →+ ℤ) (hωu : ∀ a : Λ, ω u₀ a = s * β a) (b : Λ) (m : ℤ) :
    dilogCocycle hω v hu₀ s m * monUnitFrac hω v b * dilogCocycle hω v hu₀ s (β b) =
      monUnitFrac hω v b * dilogCocycle hω v hu₀ s (m + β b) := by
  induction m using Int.induction_on with
  | zero => simp
  | succ k ih =>
    have hinv : (dilogStepUnit hω v hu₀ s (-((k : ℤ) + 1)))⁻¹ * monUnitFrac hω v b =
        monUnitFrac hω v b * (dilogStepUnit hω v hu₀ s (-((k : ℤ) + 1) - β b))⁻¹ := by
      apply mul_left_cancel (a := dilogStepUnit hω v hu₀ s (-((k : ℤ) + 1)))
      rw [mul_inv_cancel_left, ← mul_assoc, dilogStepUnit_mul_monUnitFrac hω v hu₀ s β hωu b,
        mul_assoc, mul_inv_cancel, mul_one]
    rw [dilogCocycle_add_one, mul_assoc ((dilogStepUnit hω v hu₀ s (-((k : ℤ) + 1)))⁻¹),
      mul_assoc ((dilogStepUnit hω v hu₀ s (-((k : ℤ) + 1)))⁻¹),
      ih, ← mul_assoc, hinv, mul_assoc,
      show -((k : ℤ) + 1) - β b = -((k : ℤ) + β b + 1) by omega,
      ← dilogCocycle_add_one, show (k : ℤ) + β b + 1 = (k : ℤ) + 1 + β b by omega]
  | pred k ih =>
    rw [dilogCocycle_sub_one, mul_assoc (dilogStepUnit hω v hu₀ s (- -(k : ℤ))),
      mul_assoc (dilogStepUnit hω v hu₀ s (- -(k : ℤ))),
      ih, ← mul_assoc,
      dilogStepUnit_mul_monUnitFrac hω v hu₀ s β hωu b, mul_assoc,
      show - -(k : ℤ) - β b = -(-(k : ℤ) + β b) by omega,
      ← dilogCocycle_sub_one, show -(k : ℤ) + β b - 1 = -(k : ℤ) - 1 + β b by omega]

/-- Quantum dilogarithm rational conjugation `R`-algebra homomorphism
`LatticeTorus ω v →ₐ[R] SkewFrac hω v` sending `monomial a ↦ ofTorus (monomial a) * E (β a)`. -/
noncomputable def dilogConjTorusHom (hω : IsAlternatingForm ω) (v : Rˣ) {u₀ : Λ}
    (hu₀ : u₀ ≠ 0) (s : ℤ) (β : Λ →+ ℤ) (hωu : ∀ a : Λ, ω u₀ a = s * β a) :
    LatticeTorus ω v →ₐ[R] LatticeTorus.SkewFrac hω v :=
  LatticeTorus.liftMonomialAlgHom
    (fun a ↦ ((monUnitFrac hω v a * dilogCocycle hω v hu₀ s (β a) :
      (LatticeTorus.SkewFrac hω v)ˣ) : LatticeTorus.SkewFrac hω v))
    (by simp [monUnitFrac, ← LatticeTorus.one_def])
    fun a b ↦ by
      rw [← Units.val_mul, mul_assoc (monUnitFrac hω v a), ← mul_assoc (dilogCocycle hω v hu₀ s _),
        dilogCocycle_mul_monUnitFrac hω v hu₀ s β hωu b (β a), ← mul_assoc, Units.val_mul,
        Units.val_mul, val_monUnitFrac, val_monUnitFrac, ← map_mul,
        LatticeTorus.monomial_mul_monomial, map_smul, Algebra.smul_mul_assoc, map_add]
      rfl

@[simp, grind =]
theorem dilogConjTorusHom_monomial (hω : IsAlternatingForm ω) (v : Rˣ) {u₀ : Λ}
    (hu₀ : u₀ ≠ 0) (s : ℤ) (β : Λ →+ ℤ) (hωu : ∀ a : Λ, ω u₀ a = s * β a) (a : Λ) :
    dilogConjTorusHom hω v hu₀ s β hωu (LatticeTorus.monomial a) =
      LatticeTorus.ofTorus hω v (LatticeTorus.monomial a) *
        (dilogCocycle hω v hu₀ s (β a) : LatticeTorus.SkewFrac hω v) :=
  LatticeTorus.liftMonomialAlgHom_monomial _ _ _ a

/-- Monomials in `ker β` are fixed by `dilogConjTorusHom`. -/
theorem dilogConjTorusHom_of_zero (hω : IsAlternatingForm ω) (v : Rˣ) {u₀ : Λ}
    (hu₀ : u₀ ≠ 0) (s : ℤ) (β : Λ →+ ℤ) (hωu : ∀ a : Λ, ω u₀ a = s * β a) {a : Λ}
    (ha : β a = 0) :
    dilogConjTorusHom hω v hu₀ s β hωu (LatticeTorus.monomial a) =
      LatticeTorus.ofTorus hω v (LatticeTorus.monomial a) := by
  rw [dilogConjTorusHom_monomial, ha, dilogCocycle_zero, Units.val_one, mul_one]

/-- When `β a = -1`, `dilogConjTorusHom (monomial a) = ofTorus (monomial a + monomial (a + u₀))`
(using Weyl cancellation `v ^ s * v ^ (-ω a u₀) = 1` from `ω u₀ a = -s`). -/
theorem dilogConjTorusHom_of_neg_one (hω : IsAlternatingForm ω) (v : Rˣ) {u₀ : Λ}
    (hu₀ : u₀ ≠ 0) (s : ℤ) (β : Λ →+ ℤ) (hωu : ∀ a : Λ, ω u₀ a = s * β a) {a : Λ}
    (ha : β a = -1) :
    dilogConjTorusHom hω v hu₀ s β hωu (LatticeTorus.monomial a) =
      LatticeTorus.ofTorus hω v
        (LatticeTorus.monomial a + LatticeTorus.monomial (a + u₀)) := by
  rw [dilogConjTorusHom_monomial, ha, dilogCocycle_neg_one, val_dilogStepUnit, ← map_mul]
  congr 1
  dsimp only [dilogStepTorus]
  rw [mul_add, mul_one, mul_smul_comm, LatticeTorus.monomial_mul_monomial, smul_smul,
    ← Units.val_mul, ← zpow_add]
  have hexp : (2 * (0 : ℤ) + 1) * s + -ω a u₀ = 0 := by
    rw [hω.neg_swap a u₀, neg_neg, hωu a, ha]
    ring
  rw [hexp, zpow_zero, Units.val_one, one_smul]

/-- Homogeneous projection of `LatticeTorus ω v` onto `{a : Λ | β a = m}`. -/
noncomputable def degProj (ω : Λ →ₗ[ℤ] Λ →ₗ[ℤ] ℤ) (v : Rˣ) (β : Λ →+ ℤ) (m : ℤ) :
    LatticeTorus ω v →ₗ[R] LatticeTorus ω v where
  toFun f := ⟨f.toFinsupp.filter fun a ↦ β a = m⟩
  map_add' _ _ := congrArg LatticeTorus.ofFinsupp Finsupp.filter_add
  map_smul' _ _ := congrArg LatticeTorus.ofFinsupp Finsupp.filter_smul

omit [Module.Free ℤ Λ] [Module.Finite ℤ Λ] [IsDomain R] [IsNoetherianRing R] in
@[simp]
theorem toFinsupp_degProj_apply (ω : Λ →ₗ[ℤ] Λ →ₗ[ℤ] ℤ) (v : Rˣ) (β : Λ →+ ℤ) (m : ℤ)
    (g : LatticeTorus ω v) (d : Λ) :
    (degProj ω v β m g).toFinsupp d =
      if β d = m then g.toFinsupp d else 0 :=
  Finsupp.filter_apply (fun a ↦ β a = m) g.toFinsupp d

omit [Module.Free ℤ Λ] [Module.Finite ℤ Λ] [IsDomain R] [IsNoetherianRing R] in
@[simp]
theorem coeff_degProj (ω : Λ →ₗ[ℤ] Λ →ₗ[ℤ] ℤ) (v : Rˣ) (β : Λ →+ ℤ) (m : ℤ)
    (g : LatticeTorus ω v) (d : Λ) :
    LatticeTorus.coeff d (degProj ω v β m g) =
      if β d = m then LatticeTorus.coeff d g else 0 := by
  simp [LatticeTorus.coeff_def]

/-- Cleared right-denominator factor `E(z) * posTail 0 N` in `LatticeTorus ω v` for `z ≤ N`. -/
noncomputable def clearedDilogFactor (ω : Λ →ₗ[ℤ] Λ →ₗ[ℤ] ℤ) (v : Rˣ) (u₀ : Λ) (s : ℤ)
    (N : ℕ) : ℤ → LatticeTorus ω v
  | Int.ofNat n => posTail ω v u₀ s n (N - n)
  | Int.negSucc n => negNumer ω v u₀ s n * posTail ω v u₀ s 0 N

private lemma dilogCocycle_mul_posTail_eq (hω : IsAlternatingForm ω) (v : Rˣ) {u₀ : Λ}
    (hu₀ : u₀ ≠ 0) (s : ℤ) (N : ℕ) {z : ℤ} (hz : z ≤ (N : ℤ)) :
    (dilogCocycle hω v hu₀ s z : LatticeTorus.SkewFrac hω v) *
      LatticeTorus.ofTorus hω v (posTail ω v u₀ s 0 N) =
      LatticeTorus.ofTorus hω v (clearedDilogFactor ω v u₀ s N z) := by
  cases z with
  | ofNat n =>
    have hn : n ≤ N := Int.ofNat_le.mp hz
    have hsplit : posTail ω v u₀ s 0 N = posTail ω v u₀ s 0 n * posTail ω v u₀ s n (N - n) := by
      have h1 := posTail_add ω v u₀ s n (N - n)
      rwa [Nat.add_sub_of_le hn] at h1
    have hne : LatticeTorus.ofTorus hω v (posTail ω v u₀ s 0 n) ≠ 0 := fun h0 ↦
      posTail_ne_zero hω v hu₀ s 0 n
        (LatticeTorus.ofTorus_injective hω v (h0.trans (map_zero _).symm))
    change ((Units.mk0 (LatticeTorus.ofTorus hω v (posTail ω v u₀ s 0 n)) _)⁻¹ :
      (LatticeTorus.SkewFrac hω v)ˣ).val * LatticeTorus.ofTorus hω v (posTail ω v u₀ s 0 N) =
      LatticeTorus.ofTorus hω v (posTail ω v u₀ s n (N - n))
    rw [hsplit, map_mul, ← mul_assoc, Units.val_inv_eq_inv_val, Units.val_mk0,
      inv_mul_cancel₀ hne, one_mul]
  | negSucc n =>
    change LatticeTorus.ofTorus hω v (negNumer ω v u₀ s n) *
      LatticeTorus.ofTorus hω v (posTail ω v u₀ s 0 N) =
      LatticeTorus.ofTorus hω v (negNumer ω v u₀ s n * posTail ω v u₀ s 0 N)
    exact (map_mul _ _ _).symm

/-- Injectivity of `dilogConjTorusHom` when `β u₀ = 0`. -/
theorem dilogConjTorusHom_injective (hω : IsAlternatingForm ω) (v : Rˣ) {u₀ : Λ}
    (hu₀ : u₀ ≠ 0) (s : ℤ) (β : Λ →+ ℤ) (hβ₀ : β u₀ = 0)
    (hωu : ∀ a : Λ, ω u₀ a = s * β a) :
    Function.Injective (dilogConjTorusHom hω v hu₀ s β hωu) := by
  classical
  have : IsDomain (LatticeTorus ω v) := LatticeTorus.isDomain_of_free_finite hω v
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
  have hhom_deg : ∀ m : ℤ, dilogConjTorusHom hω v hu₀ s β hωu (degProj ω v β m f) =
      LatticeTorus.ofTorus hω v (degProj ω v β m f) *
        (dilogCocycle hω v hu₀ s m : LatticeTorus.SkewFrac hω v) := by
    intro m
    rw [LatticeTorus.eq_sum_toFinsupp (degProj ω v β m f), Finsupp.sum, map_sum, map_sum,
      Finset.sum_mul]
    refine Finset.sum_congr rfl fun a ha ↦ ?_
    have ham : β a = m := by
      by_contra hne
      exact Finsupp.mem_support_iff.mp ha (by simp [hne])
    rw [map_smul, map_smul, dilogConjTorusHom_monomial, ham, Algebra.smul_mul_assoc]
  have hclear : ∑ m ∈ M, degProj ω v β m f * clearedDilogFactor ω v u₀ s N m = 0 := by
    apply LatticeTorus.ofTorus_injective hω v
    rw [map_zero, map_sum]
    have hmul0 : dilogConjTorusHom hω v hu₀ s β hωu f *
        LatticeTorus.ofTorus hω v (posTail ω v u₀ s 0 N) = 0 := by rw [hf, zero_mul]
    rw [← hmul0]
    conv_rhs => rw [hf_sum]
    rw [map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    rcases Finset.mem_image.mp hm with ⟨a, ha, rfl⟩
    have hle : β a ≤ (N : ℤ) :=
      (Int.self_le_toNat _).trans (Nat.cast_le.mpr
        (Finset.le_sup (f := fun b : Λ ↦ (β b).toNat) ha))
    rw [hhom_deg (β a), mul_assoc, dilogCocycle_mul_posTail_eq hω v hu₀ s N hle, map_mul]
  have hsupp_clear : ∀ m : ℤ, ∀ c ∈ (clearedDilogFactor ω v u₀ s N m).toFinsupp.support,
      β c = 0 := by
    intro m
    cases m with
    | ofNat n => exact support_posTail_ker_beta hβ₀ s n (N - n)
    | negSucc n =>
      exact support_mul_ker_beta (support_negNumer_ker_beta hβ₀ s n)
        (support_posTail_ker_beta hβ₀ s 0 N)
  have hsupp_prod : ∀ (m : ℤ) (d : Λ),
      d ∈ (degProj ω v β m f * clearedDilogFactor ω v u₀ s N m).toFinsupp.support → β d = m := by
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
    | ofNat n => exact posTail_ne_zero hω v hu₀ s n (N - n)
    | negSucc n =>
      exact mul_ne_zero (negNumer_ne_zero hω v hu₀ s n) (posTail_ne_zero hω v hu₀ s 0 N)
  have hdeg0 : degProj ω v β (β a₀) f = 0 :=
    (mul_eq_zero.mp hproj_m0).resolve_right hcf_ne
  have ha₀_coeff : LatticeTorus.coeff a₀ (degProj ω v β (β a₀) f) = LatticeTorus.coeff a₀ f := by
    simp
  rw [hdeg0, map_zero] at ha₀_coeff
  exact Finsupp.mem_support_iff.mp ha₀ ha₀_coeff.symm

/-- Quantum dilogarithm rational conjugation `R`-algebra automorphism
`SkewFrac hω v ≃ₐ[R] SkewFrac hω v`. -/
noncomputable def dilogConjSkewFracAlgEquiv (hω : IsAlternatingForm ω) (v : Rˣ) {u₀ : Λ}
    (hu₀ : u₀ ≠ 0) (s : ℤ) (β : Λ →+ ℤ) (hβ₀ : β u₀ = 0)
    (hωu : ∀ a : Λ, ω u₀ a = s * β a) :
    LatticeTorus.SkewFrac hω v ≃ₐ[R] LatticeTorus.SkewFrac hω v := by
  let _ : DivisionRing (LatticeTorus.SkewFrac hω v) := LatticeTorus.instDivisionRingSkewFrac hω v
  let Φ : LatticeTorus.SkewFrac hω v →ₐ[R] LatticeTorus.SkewFrac hω v :=
    LatticeTorus.liftSkewFracAlgHom hω hω v (dilogConjTorusHom hω v hu₀ s β hωu)
      (dilogConjTorusHom_injective hω v hu₀ s β hβ₀ hωu)
  have hΦ_ker : ∀ g : LatticeTorus ω v, (∀ c ∈ g.toFinsupp.support, β c = 0) →
      Φ (LatticeTorus.ofTorus hω v g) = LatticeTorus.ofTorus hω v g := by
    intro g hg
    rw [LatticeTorus.eq_sum_toFinsupp g, Finsupp.sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun c hc ↦ ?_
    rw [map_smul, map_smul]
    congr 1
    change LatticeTorus.liftSkewFracAlgHom hω hω v _ _
      (LatticeTorus.ofTorus hω v (LatticeTorus.monomial c)) = _
    rw [LatticeTorus.liftSkewFracAlgHom_ofTorus, dilogConjTorusHom_of_zero hω v hu₀ s β hωu
      (hg c hc)]
  have hΦ_cocycle : ∀ z : ℤ,
      Φ (dilogCocycle hω v hu₀ s z : LatticeTorus.SkewFrac hω v) =
        (dilogCocycle hω v hu₀ s z : LatticeTorus.SkewFrac hω v) := by
    intro z
    cases z with
    | ofNat n =>
      change Φ ((LatticeTorus.ofTorus hω v (posTail ω v u₀ s 0 n))⁻¹) =
        (LatticeTorus.ofTorus hω v (posTail ω v u₀ s 0 n))⁻¹
      rw [map_inv₀, hΦ_ker _ (support_posTail_ker_beta hβ₀ s 0 n)]
    | negSucc n =>
      change Φ (LatticeTorus.ofTorus hω v (negNumer ω v u₀ s n)) =
        LatticeTorus.ofTorus hω v (negNumer ω v u₀ s n)
      exact hΦ_ker _ (support_negNumer_ker_beta hβ₀ s n)
  have hΦ_ofTorus_surj : ∀ x : LatticeTorus ω v, LatticeTorus.ofTorus hω v x ∈ Set.range Φ := by
    intro x
    induction x using LatticeTorus.induction_on with
    | zero => exact ⟨0, by simp⟩
    | add x₁ x₂ hx₁ hx₂ =>
      rcases hx₁ with ⟨y₁, hy₁⟩; rcases hx₂ with ⟨y₂, hy₂⟩
      exact ⟨y₁ + y₂, by rw [map_add, hy₁, hy₂, map_add]⟩
    | monomial_smul a r =>
      refine ⟨r • (LatticeTorus.ofTorus hω v (LatticeTorus.monomial a) *
        (((dilogCocycle hω v hu₀ s (β a))⁻¹ : (LatticeTorus.SkewFrac hω v)ˣ) :
          LatticeTorus.SkewFrac hω v)), ?_⟩
      rw [map_smul, map_mul, show Φ (LatticeTorus.ofTorus hω v (LatticeTorus.monomial a)) =
          dilogConjTorusHom hω v hu₀ s β hωu (LatticeTorus.monomial a) from
            LatticeTorus.liftSkewFracAlgHom_ofTorus _ _ _ _ _ _,
        dilogConjTorusHom_monomial, Units.val_inv_eq_inv_val, map_inv₀, hΦ_cocycle, mul_assoc,
        mul_inv_cancel₀ (Units.ne_zero _), mul_one, map_smul]
  refine AlgEquiv.ofBijective Φ ⟨Φ.toRingHom.injective, ?_⟩
  let _ := LatticeTorus.isDomain_of_free_finite hω v
  let _ := LatticeTorus.oreSetOfFreeFinite hω v
  refine OreLocalization.ind fun x s_den ↦ ?_
  rcases hΦ_ofTorus_surj x with ⟨yx, hyx⟩
  rcases hΦ_ofTorus_surj s_den with ⟨ys, hys⟩
  refine ⟨ys⁻¹ * yx, ?_⟩
  have hcancel : LatticeTorus.ofTorus hω v (s_den : LatticeTorus ω v) * (x /ₒ s_den) =
      LatticeTorus.ofTorus hω v x := GoldieQuotient.numeratorRingHom_mul_oreDiv x s_den
  have hs_ne : LatticeTorus.ofTorus hω v (s_den : LatticeTorus ω v) ≠ 0 := fun h0 ↦
    nonZeroDivisors.coe_ne_zero s_den
      (LatticeTorus.ofTorus_injective hω v (h0.trans (map_zero _).symm))
  rw [map_mul, map_inv₀, hys, hyx, ← hcancel, inv_mul_cancel_left₀ hs_ne]

@[simp, grind =]
theorem dilogConjSkewFracAlgEquiv_ofTorus (hω : IsAlternatingForm ω) (v : Rˣ) {u₀ : Λ}
    (hu₀ : u₀ ≠ 0) (s : ℤ) (β : Λ →+ ℤ) (hβ₀ : β u₀ = 0)
    (hωu : ∀ a : Λ, ω u₀ a = s * β a) (x : LatticeTorus ω v) :
    dilogConjSkewFracAlgEquiv hω v hu₀ s β hβ₀ hωu (LatticeTorus.ofTorus hω v x) =
      dilogConjTorusHom hω v hu₀ s β hωu x :=
  LatticeTorus.liftSkewFracAlgHom_ofTorus hω hω v _ _ x

end FreeFiniteSkewFrac

end DilogConjugation

/-! ### 2. Skew Quivers, Lattice Seeds, and Monomial Basis Mutations -/

section SeedsAndMutation

/-- Skew-symmetric exchange quiver datum on vertex set `I` with mutable embedding `row : K ↪ I`
and positive integer multiplier `d > 0` (clearing uniform multiplier `1 / d`). -/
structure SkewQuiver (I K : Type*) where
  /-- Embedding of mutable vertices into all vertices. -/
  row : K ↪ I
  /-- Skew-symmetric integer exchange matrix on `I`. -/
  ε : Matrix I I ℤ
  /-- Skew-symmetry `εᵀ = -ε`. -/
  skew : εᵀ = -ε
  /-- Positive integer multiplier clearing rational `1 / d` denominators. -/
  d : ℕ
  /-- Positivity `0 < d`. -/
  d_pos : 0 < d

namespace SkewQuiver

theorem ε_swap {I K : Type*} (Q : SkewQuiver I K) (i j : I) : Q.ε j i = -Q.ε i j := by
  have h := congrFun (congrFun Q.skew i) j
  simpa using h

@[simp, grind =]
theorem ε_diag {I K : Type*} (Q : SkewQuiver I K) (i : I) : Q.ε i i = 0 := by
  have h := Q.ε_swap i i
  omega

/-- Fomin--Zelevinsky quiver mutation of `Q : SkewQuiver I K` at mutable vertex `k : K`. -/
def mutate {I K : Type*} [DecidableEq I] (Q : SkewQuiver I K) (k : K) : SkewQuiver I K where
  row := Q.row
  ε := TauCeti.matrixMutation (Function.Embedding.refl I) Q.ε (Q.row k)
  skew := by
    ext i j
    change TauCeti.matrixMutation (Function.Embedding.refl I) Q.ε (Q.row k) j i =
      -(TauCeti.matrixMutation (Function.Embedding.refl I) Q.ε (Q.row k) i j)
    simp only [TauCeti.matrixMutation_apply, Function.Embedding.refl_apply]
    by_cases hi : i = Q.row k
    · subst hi; simp only [true_or, or_true, ↓reduceIte]; rw [Q.ε_swap]
    by_cases hj : j = Q.row k
    · subst hj; simp only [true_or, or_true, ↓reduceIte]; rw [Q.ε_swap]
    simp only [hi, hj, or_self, ↓reduceIte]
    rw [Q.ε_swap i j, Q.ε_swap i (Q.row k), Q.ε_swap (Q.row k) j]
    simp only [posPart_neg, negPart_neg]
    ring
  d := Q.d
  d_pos := Q.d_pos

@[simp, grind =]
theorem mutate_mutate {I K : Type*} [DecidableEq I] (Q : SkewQuiver I K) (k : K) :
    (Q.mutate k).mutate k = Q := by
  cases Q
  simp [mutate, TauCeti.matrixMutation_matrixMutation]

end SkewQuiver

/-- Quantum cluster lattice seed bundling a `SkewQuiver I K`, an alternating `ℤ`-bilinear form `ω`
on `Λ`, and a `ℤ`-basis `{e_i}_{i ∈ I}` with `ω(e_i, e_j) = d · ε_{ij}`. -/
structure SkewLatticeSeed (I K Λ : Type*) [Fintype I] [DecidableEq I] [AddCommGroup Λ] where
  /-- Underlying skew quiver. -/
  Q : SkewQuiver I K
  /-- Alternating `ℤ`-bilinear form on `Λ`. -/
  ω : Λ →ₗ[ℤ] Λ →ₗ[ℤ] ℤ
  /-- Proof that `ω` is alternating. -/
  hω : IsAlternatingForm ω
  /-- Seed `ℤ`-basis `{e_i}_{i ∈ I}` of `Λ`. -/
  basis : Module.Basis I ℤ Λ
  /-- Pairing law `ω(e_i, e_j) = d * ε_{ij}`. -/
  form_basis : ∀ i j : I, ω (basis i) (basis j) = (Q.d : ℤ) * Q.ε i j

/-- Involutive positive monomial basis mutation `e_{row k} ↦ -e_{row k}`,
`e_i ↦ e_i + [ε_{i, row k}]_+ e_{row k}` (`i ≠ row k`). -/
noncomputable def mutateBasisPosEquiv {I K Λ : Type*} [Fintype I] [DecidableEq I]
    [AddCommGroup Λ] (S : SkewLatticeSeed I K Λ) (k : K) : Λ ≃ₗ[ℤ] Λ :=
  let f : Λ →ₗ[ℤ] Λ := S.basis.constr ℤ fun i ↦
    if i = S.Q.row k then -S.basis (S.Q.row k)
    else S.basis i + (S.Q.ε i (S.Q.row k))⁺ • S.basis (S.Q.row k)
  LinearEquiv.ofInvolutive f fun x ↦ by
    have hf_b : ∀ u : I, f (S.basis u) =
        if u = S.Q.row k then -S.basis (S.Q.row k)
        else S.basis u + (S.Q.ε u (S.Q.row k))⁺ • S.basis (S.Q.row k) :=
      fun u ↦ S.basis.constr_basis ℤ _ u
    have hf_comp : f.comp f = LinearMap.id := S.basis.ext fun i ↦ by
      rw [LinearMap.comp_apply, LinearMap.id_apply, hf_b i]
      by_cases hi : i = S.Q.row k
      · subst hi; simp only [↓reduceIte, map_neg, hf_b, neg_neg]
      · simp only [hi, ↓reduceIte, map_add, map_zsmul, hf_b, smul_neg, add_neg_cancel_right]
    exact LinearMap.congr_fun hf_comp x

/-- Involutive negative monomial basis mutation `e_{row k} ↦ -e_{row k}`,
`e_i ↦ e_i + [-ε_{i, row k}]_+ e_{row k}` (`i ≠ row k`). -/
noncomputable def mutateBasisNegEquiv {I K Λ : Type*} [Fintype I] [DecidableEq I]
    [AddCommGroup Λ] (S : SkewLatticeSeed I K Λ) (k : K) : Λ ≃ₗ[ℤ] Λ :=
  let f : Λ →ₗ[ℤ] Λ := S.basis.constr ℤ fun i ↦
    if i = S.Q.row k then -S.basis (S.Q.row k)
    else S.basis i + (S.Q.ε i (S.Q.row k))⁻ • S.basis (S.Q.row k)
  LinearEquiv.ofInvolutive f fun x ↦ by
    have hf_b : ∀ u : I, f (S.basis u) =
        if u = S.Q.row k then -S.basis (S.Q.row k)
        else S.basis u + (S.Q.ε u (S.Q.row k))⁻ • S.basis (S.Q.row k) :=
      fun u ↦ S.basis.constr_basis ℤ _ u
    have hf_comp : f.comp f = LinearMap.id := S.basis.ext fun i ↦ by
      rw [LinearMap.comp_apply, LinearMap.id_apply, hf_b i]
      by_cases hi : i = S.Q.row k
      · subst hi; simp only [↓reduceIte, map_neg, hf_b, neg_neg]
      · simp only [hi, ↓reduceIte, map_add, map_zsmul, hf_b, smul_neg, add_neg_cancel_right]
    exact LinearMap.congr_fun hf_comp x

private lemma mut_bilinear_id {a b ap am bp bm : ℤ} (ha : a = ap - am) (hb : b = bp - bm)
    (d e : ℤ) : d * e + ap * (d * b) + bm * (d * a) = d * (e + ap * bp - am * bm) := by
  subst ha hb; ring

/-- Mutate a `SkewLatticeSeed` in direction `k : K`, preserving the ambient lattice `(Λ, ω)` and
updating `(Q, basis)` by quiver mutation and positive monomial basis mutation. -/
noncomputable def SkewLatticeSeed.mutate {I K Λ : Type*} [Fintype I] [DecidableEq I]
    [AddCommGroup Λ] (S : SkewLatticeSeed I K Λ) (k : K) : SkewLatticeSeed I K Λ where
  Q := S.Q.mutate k
  ω := S.ω
  hω := S.hω
  basis := S.basis.map (mutateBasisPosEquiv S k)
  form_basis i j := by
    have hb : ∀ u : I, (S.basis.map (mutateBasisPosEquiv S k)) u =
        if u = S.Q.row k then -S.basis (S.Q.row k)
        else S.basis u + (S.Q.ε u (S.Q.row k))⁺ • S.basis (S.Q.row k) := fun u ↦ by
      change (S.basis.constr ℤ _) (S.basis u) = _
      exact S.basis.constr_basis ℤ _ u
    rw [hb i, hb j]
    simp only [SkewQuiver.mutate, TauCeti.matrixMutation_apply, Function.Embedding.refl_apply]
    by_cases hi : i = S.Q.row k
    · subst hi
      by_cases hj : j = S.Q.row k
      · subst hj; simp [S.hω (S.basis (S.Q.row k))]
      · simp [hj, S.form_basis]
    · by_cases hj : j = S.Q.row k
      · subst hj; simp [hi, S.form_basis]
      · simp only [hi, hj, or_self, ↓reduceIte, map_add, map_zsmul, LinearMap.add_apply,
          LinearMap.smul_apply, smul_eq_mul, S.hω (S.basis (S.Q.row k)), mul_zero, add_zero,
          S.form_basis]
        have hjk : (S.Q.ε j (S.Q.row k))⁺ = (S.Q.ε (S.Q.row k) j)⁻ := by
          rw [S.Q.ε_swap (S.Q.row k) j, posPart_neg]
        rw [hjk]
        exact mut_bilinear_id (posPart_sub_negPart (S.Q.ε i (S.Q.row k))).symm
          (posPart_sub_negPart (S.Q.ε (S.Q.row k) j)).symm (S.Q.d : ℤ) (S.Q.ε i j)

end SeedsAndMutation

/-! ### 3. Berenstein--Zelevinsky Compatible Pairs, Quantum `𝒜`-Exchange, and Laurent Rings -/

section CompatiblePairsAndExchange

/-- Berenstein--Zelevinsky compatible pair `(b, ω_A)` on an `𝒜`-lattice `L` with basis
`{f_i}_{i ∈ I}`, mutable embedding `row : K ↪ I`, and integer step `d > 0` satisfying
`∑_r b_{rk} ω_A(f_r, f_j) = d δ_{j, row k}`. -/
structure CompatiblePair (I K L : Type*) [Fintype I] [DecidableEq I] [AddCommGroup L] where
  /-- Embedding of mutable indices into all vertices. -/
  row : K ↪ I
  /-- Extended ensemble / exchange matrix `I × K`. -/
  b : Matrix I K ℤ
  /-- Skew-symmetry on the mutable principal block `b (row i) j = -b (row j) i`. -/
  b_skew : ∀ i j : K, b (row i) j = -b (row j) i
  /-- Alternating `ℤ`-bilinear form on the `𝒜`-lattice `L`. -/
  ωA : L →ₗ[ℤ] L →ₗ[ℤ] ℤ
  /-- Proof that `ω_A` is alternating. -/
  hωA : IsAlternatingForm ωA
  /-- Initial quantum cluster `𝒜`-basis `{f_i}_{i ∈ I}` of `L`. -/
  basisA : Module.Basis I ℤ L
  /-- Positive integer compatibility multiplier `d > 0`. -/
  d : ℕ
  /-- Positivity `0 < d`. -/
  d_pos : 0 < d
  /-- Compatibility identity `∑_r b_{rk} ω_A(f_r, f_j) = d δ_{j, row k}`. -/
  compat : ∀ (k : K) (j : I),
    ∑ r : I, b r k * ωA (basisA r) (basisA j) = if j = row k then (d : ℤ) else 0

namespace CompatiblePair

variable {I K L : Type*} [Fintype I] [DecidableEq I] [AddCommGroup L]

@[simp, grind =]
theorem b_diag (P : CompatiblePair I K L) (k : K) : P.b (P.row k) k = 0 := by
  have h := P.b_skew k k
  omega

/-- Ensemble image vector `u_k = p^*(e_k) = ∑_{r ∈ I} b_{rk} f_r ∈ L`. -/
noncomputable def aVec (P : CompatiblePair I K L) (k : K) : L :=
  ∑ r : I, P.b r k • P.basisA r

/-- Unfolded basis-sum formula for `CompatiblePair.aVec`. -/
theorem aVec_def (P : CompatiblePair I K L) (k : K) :
    P.aVec k = ∑ r : I, P.b r k • P.basisA r := rfl

/-- Coordinate functional `β_k(x) = [f_{row k}](x) : L →+ ℤ`. -/
noncomputable def coordHom (P : CompatiblePair I K L) (k : K) : L →+ ℤ :=
  ((Finsupp.lapply (P.row k) : (I →₀ ℤ) →ₗ[ℤ] ℤ).comp P.basisA.repr.toLinearMap).toAddMonoidHom

@[simp, grind =]
theorem coordHom_basisA (P : CompatiblePair I K L) (k : K) (j : I) :
    P.coordHom k (P.basisA j) = if j = P.row k then 1 else 0 := by
  change P.basisA.repr (P.basisA j) (P.row k) = _
  simp [Finsupp.single_apply]

theorem coordHom_aVec (P : CompatiblePair I K L) (k : K) :
    P.coordHom k (P.aVec k) = 0 := by
  simp [aVec, map_sum, coordHom_basisA]

theorem ωA_aVec (P : CompatiblePair I K L) (k : K) (x : L) :
    P.ωA (P.aVec k) x = (P.d : ℤ) * P.coordHom k x := by
  have hlin : P.ωA (P.aVec k) =
      (P.d : ℤ) • ((Finsupp.lapply (P.row k) : (I →₀ ℤ) →ₗ[ℤ] ℤ).comp
        P.basisA.repr.toLinearMap) := P.basisA.ext fun j ↦ by
    change P.ωA (∑ r : I, P.b r k • P.basisA r) (P.basisA j) =
      (P.d : ℤ) * P.coordHom k (P.basisA j)
    simp only [map_sum, map_zsmul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
      P.compat k j, coordHom_basisA]
    split_ifs <;> ring
  exact LinearMap.congr_fun hlin x

theorem aVec_ne_zero (P : CompatiblePair I K L) (k : K) : P.aVec k ≠ 0 := by
  intro h0
  have h := P.ωA_aVec k (P.basisA (P.row k))
  simp only [h0, map_zero, LinearMap.zero_apply, coordHom_basisA, ↓reduceIte, mul_one] at h
  exact (Nat.cast_ne_zero.mpr P.d_pos.ne') h.symm

section SkewFracMutation

variable {R : Type*} [CommRing R] [IsDomain R] [IsNoetherianRing R]

/-- Quantum `𝒜`-mutation dilogarithm automorphism on `SkewFrac P.hωA v` in direction `k : K`. -/
noncomputable def dilogAMutateAlgEquiv (P : CompatiblePair I K L) (v : Rˣ) (k : K) :
    let _ : Module.Free ℤ L := Module.Free.of_basis P.basisA
    let _ : Module.Finite ℤ L := Module.Finite.of_basis P.basisA
    LatticeTorus.SkewFrac P.hωA v ≃ₐ[R] LatticeTorus.SkewFrac P.hωA v :=
  let _ : Module.Free ℤ L := Module.Free.of_basis P.basisA
  let _ : Module.Finite ℤ L := Module.Finite.of_basis P.basisA
  dilogConjSkewFracAlgEquiv P.hωA v (P.aVec_ne_zero k) (P.d : ℤ) (P.coordHom k)
    (P.coordHom_aVec k) (P.ωA_aVec k)

/-- Explicit evaluation of `dilogAMutateAlgEquiv` on elements of the initial quantum torus. -/
theorem dilogAMutateAlgEquiv_ofTorus (P : CompatiblePair I K L) (v : Rˣ) (k : K)
    (f : LatticeTorus P.ωA v) :
    let _ : Module.Free ℤ L := Module.Free.of_basis P.basisA
    let _ : Module.Finite ℤ L := Module.Finite.of_basis P.basisA
    P.dilogAMutateAlgEquiv v k (LatticeTorus.ofTorus P.hωA v f) =
      dilogConjTorusHom P.hωA v (P.aVec_ne_zero k) (P.d : ℤ) (P.coordHom k)
        (P.ωA_aVec k) f := by
  let _ : Module.Free ℤ L := Module.Free.of_basis P.basisA
  let _ : Module.Finite ℤ L := Module.Finite.of_basis P.basisA
  exact dilogConjSkewFracAlgEquiv_ofTorus P.hωA v (P.aVec_ne_zero k) (P.d : ℤ)
    (P.coordHom k) (P.coordHom_aVec k) (P.ωA_aVec k) f

/-- Initial quantum cluster `𝒜`-variable `A_i = ofTorus (monomial (f_i))` (`i : I`). -/
noncomputable def clusterVar (P : CompatiblePair I K L) (v : Rˣ) (i : I) :
    let _ : Module.Free ℤ L := Module.Free.of_basis P.basisA
    let _ : Module.Finite ℤ L := Module.Finite.of_basis P.basisA
    LatticeTorus.SkewFrac P.hωA v :=
  let _ : Module.Free ℤ L := Module.Free.of_basis P.basisA
  let _ : Module.Finite ℤ L := Module.Finite.of_basis P.basisA
  LatticeTorus.ofTorus P.hωA v (LatticeTorus.monomial (P.basisA i))

/-- Positive exchange lattice vector `g_+(k) = ∑_{r ∈ I} [b_{rk}]_+ f_r ∈ L`. -/
noncomputable def posExchangeVec (P : CompatiblePair I K L) (k : K) : L :=
  ∑ r : I, (P.b r k)⁺ • P.basisA r

/-- Negative exchange lattice vector `g_-(k) = ∑_{r ∈ I} [-b_{rk}]_+ f_r ∈ L`. -/
noncomputable def negExchangeVec (P : CompatiblePair I K L) (k : K) : L :=
  ∑ r : I, (P.b r k)⁻ • P.basisA r

/-- Mutated quantum cluster `𝒜`-variable `A'_k = Φ_k(Y_{-f_{row k} + g_-(k)})`. -/
noncomputable def mutatedClusterVar (P : CompatiblePair I K L) (v : Rˣ) (k : K) :
    let _ : Module.Free ℤ L := Module.Free.of_basis P.basisA
    let _ : Module.Finite ℤ L := Module.Finite.of_basis P.basisA
    LatticeTorus.SkewFrac P.hωA v :=
  let _ : Module.Free ℤ L := Module.Free.of_basis P.basisA
  let _ : Module.Finite ℤ L := Module.Finite.of_basis P.basisA
  P.dilogAMutateAlgEquiv v k
    (LatticeTorus.ofTorus P.hωA v
      (LatticeTorus.monomial (-P.basisA (P.row k) + P.negExchangeVec k)))

/-- Explicit Laurent expansion of `mutatedClusterVar P v k` in the initial quantum torus:
`A'_k = Y_{-f_{row k} + g_-(k)} + Y_{-f_{row k} + g_+(k)}`. -/
theorem mutatedClusterVar_eq_ofTorus (P : CompatiblePair I K L) (v : Rˣ) (k : K) :
    let _ : Module.Free ℤ L := Module.Free.of_basis P.basisA
    let _ : Module.Finite ℤ L := Module.Finite.of_basis P.basisA
    P.mutatedClusterVar v k =
      LatticeTorus.ofTorus P.hωA v
        (LatticeTorus.monomial (-P.basisA (P.row k) + P.negExchangeVec k) +
          LatticeTorus.monomial (-P.basisA (P.row k) + P.posExchangeVec k)) := by
  let _ : Module.Free ℤ L := Module.Free.of_basis P.basisA
  let _ : Module.Finite ℤ L := Module.Finite.of_basis P.basisA
  dsimp only [mutatedClusterVar, dilogAMutateAlgEquiv]
  rw [dilogConjSkewFracAlgEquiv_ofTorus]
  have hcoord : P.coordHom k (-P.basisA (P.row k) + P.negExchangeVec k) = -1 := by
    simp only [map_add, map_neg, coordHom_basisA, ↓reduceIte]
    have hneg0 : P.coordHom k (P.negExchangeVec k) = 0 := by
      simp only [negExchangeVec, map_sum, map_zsmul, coordHom_basisA, smul_eq_mul]
      rw [Finset.sum_eq_single (P.row k) (fun r _ hr ↦ by simp [hr])
        (fun hnot ↦ (hnot (Finset.mem_univ _)).elim)]
      simp [P.b_diag k]
    rw [hneg0, add_zero]
  rw [dilogConjTorusHom_of_neg_one P.hωA v (P.aVec_ne_zero k) (P.d : ℤ) (P.coordHom k)
    (P.ωA_aVec k) hcoord]
  have hvec : -P.basisA (P.row k) + P.negExchangeVec k + P.aVec k =
      -P.basisA (P.row k) + P.posExchangeVec k := by
    rw [add_assoc]
    congr 1
    simp only [negExchangeVec, aVec, posExchangeVec, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [← add_zsmul]
    congr 1
    have hdecomp := posPart_sub_negPart (P.b r k)
    omega
  rw [hvec]

/-- Berenstein--Zelevinsky quantum `𝒜`-exchange relation:
`A_{row k} * A'_k = v^(-ω_A(f_{row k}, g_-)) Y_{g_-} + v^(-ω_A(f_{row k}, g_+)) Y_{g_+}`. -/
theorem clusterVar_mul_mutatedClusterVar (P : CompatiblePair I K L) (v : Rˣ) (k : K) :
    let _ : Module.Free ℤ L := Module.Free.of_basis P.basisA
    let _ : Module.Finite ℤ L := Module.Finite.of_basis P.basisA
    P.clusterVar v (P.row k) * P.mutatedClusterVar v k =
      ((v ^ (-P.ωA (P.basisA (P.row k)) (P.negExchangeVec k)) : Rˣ) : R) •
        LatticeTorus.ofTorus P.hωA v (LatticeTorus.monomial (P.negExchangeVec k)) +
      ((v ^ (-P.ωA (P.basisA (P.row k)) (P.posExchangeVec k)) : Rˣ) : R) •
        LatticeTorus.ofTorus P.hωA v (LatticeTorus.monomial (P.posExchangeVec k)) := by
  let _ : Module.Free ℤ L := Module.Free.of_basis P.basisA
  let _ : Module.Finite ℤ L := Module.Finite.of_basis P.basisA
  rw [clusterVar, mutatedClusterVar_eq_ofTorus, ← map_mul, mul_add,
    LatticeTorus.monomial_mul_monomial, LatticeTorus.monomial_mul_monomial,
    add_neg_cancel_left, add_neg_cancel_left, map_add, map_smul, map_smul]
  simp [P.hωA (P.basisA (P.row k))]

/-- Every mutated quantum cluster variable `A'_k` lies simultaneously in the initial quantum torus
subalgebra and the `k`-mutated quantum torus subalgebra inside `SkewFrac P.hωA v`. -/
theorem mutatedClusterVar_mem_inter (P : CompatiblePair I K L) (v : Rˣ) (k : K) :
    let _ : Module.Free ℤ L := Module.Free.of_basis P.basisA
    let _ : Module.Finite ℤ L := Module.Finite.of_basis P.basisA
    P.mutatedClusterVar v k ∈
      (LatticeTorus.ofTorus P.hωA v).range ⊓
        ((P.dilogAMutateAlgEquiv v k).toAlgHom.comp (LatticeTorus.ofTorus P.hωA v)).range := by
  let _ : Module.Free ℤ L := Module.Free.of_basis P.basisA
  let _ : Module.Finite ℤ L := Module.Finite.of_basis P.basisA
  refine ⟨⟨_, (P.mutatedClusterVar_eq_ofTorus v k).symm⟩,
    ⟨LatticeTorus.monomial (-P.basisA (P.row k) + P.negExchangeVec k), rfl⟩⟩

end SkewFracMutation

end CompatiblePair

/-- Universal Laurent subalgebra `⋂_{α ∈ S} ι_α(𝒯_α)` inside an ambient `R`-algebra `F` indexed by
a subset `S ⊆ ι` of chart embeddings. -/
def universalLaurentSubalgebra {R F ι : Type*} [CommSemiring R] [Semiring F] [Algebra R F]
    {T : ι → Type*} [∀ i, Semiring (T i)] [∀ i, Algebra R (T i)]
    (chart : ∀ i : ι, T i →ₐ[R] F) (S : Set ι) : Subalgebra R F :=
  ⨅ i ∈ S, (chart i).range

@[simp, grind =]
theorem mem_universalLaurentSubalgebra_iff {R F ι : Type*} [CommSemiring R] [Semiring F]
    [Algebra R F] {T : ι → Type*} [∀ i, Semiring (T i)] [∀ i, Algebra R (T i)]
    (chart : ∀ i : ι, T i →ₐ[R] F) (S : Set ι) (x : F) :
    x ∈ universalLaurentSubalgebra chart S ↔ ∀ i ∈ S, x ∈ (chart i).range := by
  simp [universalLaurentSubalgebra]

/-- Berenstein--Fomin--Zelevinsky 1-step upper bound subalgebra around a base chart `i₀` and
adjacent charts `adj ⊆ ι`. -/
def upperBoundSubalgebra {R F ι : Type*} [CommSemiring R] [Semiring F] [Algebra R F]
    {T : ι → Type*} [∀ i, Semiring (T i)] [∀ i, Algebra R (T i)]
    (chart : ∀ i : ι, T i →ₐ[R] F) (i₀ : ι) (adj : Set ι) : Subalgebra R F :=
  (chart i₀).range ⊓ ⨅ i ∈ adj, (chart i).range

/-- Inclusion `universalLaurentSubalgebra chart S ≤ upperBoundSubalgebra chart i₀ adj` whenever
`i₀ ∈ S` and `adj ⊆ S`. -/
theorem universalLaurent_le_upperBound {R F ι : Type*} [CommSemiring R] [Semiring F] [Algebra R F]
    {T : ι → Type*} [∀ i, Semiring (T i)] [∀ i, Algebra R (T i)]
    (chart : ∀ i : ι, T i →ₐ[R] F) {S : Set ι} {i₀ : ι} (hi₀ : i₀ ∈ S) {adj : Set ι}
    (hadj : adj ≤ S) :
    universalLaurentSubalgebra chart S ≤ upperBoundSubalgebra chart i₀ adj :=
  le_inf (biInf_le _ hi₀) (biInf_mono hadj)

end CompatiblePairsAndExchange

/-! ### 4. Rank-`1` (`A_1` with Frozen Framing) Non-Vacuity Witness -/

section Witnesses

/-- Over any commutative Noetherian ring `R`, `LaurentPolynomial R` is Noetherian. -/
theorem isNoetherianRing_laurentPolynomial {R : Type*} [CommRing R] [IsNoetherianRing R] :
    IsNoetherianRing (LaurentPolynomial R) :=
  IsLocalization.isNoetherianRing (Submonoid.powers (Polynomial.X : Polynomial R))
    (LaurentPolynomial R) inferInstance

/-- Standard rank-`1` framed `A_1` compatible pair on `Fin 2 → ℤ` (`0` mutable, `1` frozen) with
`b = !![0; 1]` and standard symplectic form `ω((x₀, x₁), (y₀, y₁)) = x₁ y₀ - x₀ y₁`. -/
noncomputable def a1CompatiblePair : CompatiblePair (Fin 2) (Fin 1) (Fin 2 → ℤ) where
  row := ⟨fun _ ↦ 0, fun i j _ ↦ Subsingleton.elim i j⟩
  b := Matrix.of fun i _ ↦ if i = 1 then 1 else 0
  b_skew i j := by
    have hi : i = 0 := Subsingleton.elim i 0
    have hj : j = 0 := Subsingleton.elim j 0
    subst hi hj; rfl
  ωA := -LatticeTorus.stdSymplecticFinTwo
  hωA := LatticeTorus.isAlternatingForm_stdSymplecticFinTwo.neg
  basisA := Pi.basisFun ℤ (Fin 2)
  d := 1
  d_pos := Nat.one_pos
  compat k j := by
    have hk : k = 0 := Subsingleton.elim k 0
    subst hk
    rw [Fin.sum_univ_two]
    fin_cases j
    · change _ = if (0 : Fin 2) = 0 then ((1 : ℕ) : ℤ) else 0
      simp [Pi.basisFun_apply]
    · change _ = if (1 : Fin 2) = 0 then ((1 : ℕ) : ℤ) else 0
      simp [Pi.basisFun_apply]

/-- Rank-`1` framed quantum `𝒜`-exchange identity `A_0 * A'_0 = 1 + v • A_1` over
`LaurentPolynomial ℤ` at `v = T`. -/
theorem a1CompatiblePair_exchange :
    let _ : Module.Free ℤ (Fin 2 → ℤ) := Module.Free.of_basis a1CompatiblePair.basisA
    let _ : Module.Finite ℤ (Fin 2 → ℤ) := Module.Finite.of_basis a1CompatiblePair.basisA
    let _ : IsNoetherianRing (LaurentPolynomial ℤ) := isNoetherianRing_laurentPolynomial
    a1CompatiblePair.clusterVar LatticeTorus.laurentTUnit 0 *
      a1CompatiblePair.mutatedClusterVar LatticeTorus.laurentTUnit 0 =
      1 + (LatticeTorus.laurentTUnit : LaurentPolynomial ℤ) •
        a1CompatiblePair.clusterVar LatticeTorus.laurentTUnit 1 := by
  let _ : Module.Free ℤ (Fin 2 → ℤ) := Module.Free.of_basis a1CompatiblePair.basisA
  let _ : Module.Finite ℤ (Fin 2 → ℤ) := Module.Finite.of_basis a1CompatiblePair.basisA
  let _ : IsNoetherianRing (LaurentPolynomial ℤ) := isNoetherianRing_laurentPolynomial
  dsimp only
  have hex := a1CompatiblePair.clusterVar_mul_mutatedClusterVar LatticeTorus.laurentTUnit 0
  dsimp only at hex
  have hneg : a1CompatiblePair.negExchangeVec 0 = 0 := by
    simp [CompatiblePair.negExchangeVec, Fin.sum_univ_two, a1CompatiblePair]
  have hpos : a1CompatiblePair.posExchangeVec 0 = a1CompatiblePair.basisA 1 := by
    simp [CompatiblePair.posExchangeVec, Fin.sum_univ_two, a1CompatiblePair]
  have hω1 : a1CompatiblePair.ωA (a1CompatiblePair.basisA 0) (a1CompatiblePair.basisA 1) = -1 := by
    simp [a1CompatiblePair, Pi.basisFun_apply]
  have hrow : a1CompatiblePair.row 0 = 0 := rfl
  rw [hrow, hneg, hpos] at hex
  rw [hex]
  simp [hω1, ← LatticeTorus.one_def, CompatiblePair.clusterVar]

end Witnesses

end QuantumCluster
