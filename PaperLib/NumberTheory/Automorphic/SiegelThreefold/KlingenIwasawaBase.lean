/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.RingTheory.Length
public import PaperLib.NumberTheory.Automorphic.SiegelThreefold.KlingenLambdaBase
public import PaperLib.NumberTheory.Automorphic.SiegelThreefold.KlingenWeierstrass

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.PowerSeries.Ideal
import Mathlib.Tactic.Ring

/-!
# Cyclotomic Layers, Coinvariant Length Identities, and Elementary Iwasawa Growth

Provides the foundational algebraic infrastructure for the Iwasawa $(\mu, \lambda, \nu)$ growth
formula and specialization length control over $\Lambda = \mathcal{O}\llbracket T \rrbracket$:

1. **Cyclotomic Layers and Specialization Points**:
   defines $\omega_{n}(T) = (1 + T)^{\ell^{n}} - 1$, $\nu_{n+1,n}(T)$, and the specialization
   points $t_{m} = (1 + \ell)^{2m+1} - 1$; proves distinguishedness of $\omega_{n}$ of degree
   $\ell^{n}$, the factorization $\omega_{n+1} = \omega_{n} \nu_{n+1,n}$, the filtration
   $\omega_{n} \in \mathfrak{m}_{\Lambda}^{n+1}$, and $v_{\ell}(t_{m}) = 1$ for
   $\ell \nmid (2m + 1)$.
2. **Coinvariant Quotients and Snake-Lemma Length Identity**:
   establishes the canonical $\mathcal{O}$-linear coinvariant quotient equivalences for principal
   quotients, products, and finite products, proves the exact Snake-lemma Euler-Poincaré length
   identity for multiplication by $r \in \Lambda$, and deduces pseudo-isomorphism length transfer.
3. **Elementary Block Growth**:
   computes $\mathrm{length}_{\mathcal{O}}((\Lambda / (\ell^{a})) / \omega_{n}) = a \cdot \ell^{n}$
   for all $a, n \in \mathbb{N}$ and proves the exact stabilization
   $\omega_{n+1} F = \ell \cdot \omega_{n} F$ and linear length growth on distinguished cyclic
   modules $F = \Lambda / (Q)$ for all $n \ge \deg Q + 1$.
-/

open IsLocalRing IsDiscreteValuationRing
open scoped Polynomial PowerSeries BigOperators Matrix Pointwise

namespace PaperLib.NumberTheory.Automorphic.SiegelThreefold

public section

/-! ### 1. Cyclotomic Layers and Specialization Points -/

/-- Coinvariant quotient $M / r M = M / (r \cdot \top)$ of a $\Lambda$-module $M$ by a scalar
$r \in \mathcal{O}\llbracket T \rrbracket$. -/
abbrev iwaBaseModQuot {𝒪 : Type*} [CommRing 𝒪] (M : Type*) [AddCommGroup M] [Module 𝒪⟦X⟧ M]
    (r : 𝒪⟦X⟧) : Type _ :=
  M ⧸ (r • (⊤ : Submodule 𝒪⟦X⟧ M))

/-- The $n$-th cyclotomic layer polynomial $\omega_{n}(T) = (1 + T)^{\ell^{n}} - 1 \in
\mathcal{O}[T]$. -/
@[expose]
noncomputable def iwaBaseOmegaPoly (𝒪 : Type*) [CommRing 𝒪] (ℓ n : ℕ) : 𝒪[X] :=
  (1 + Polynomial.X) ^ (ℓ ^ n) - 1

/-- The $n$-th cyclotomic layer power series $\omega_{n}(T) = (1 + T)^{\ell^{n}} - 1 \in
\mathcal{O}\llbracket T \rrbracket$. -/
@[expose]
noncomputable def iwaBaseOmega (𝒪 : Type*) [CommRing 𝒪] (ℓ n : ℕ) : 𝒪⟦X⟧ :=
  (iwaBaseOmegaPoly 𝒪 ℓ n : 𝒪⟦X⟧)

/-- The cyclotomic transition polynomial
$\nu_{n+1,n}(T) = \sum_{j=0}^{\ell - 1} (1 + T)^{j \ell^{n}} \in \mathcal{O}[T]$. -/
@[expose]
noncomputable def iwaBaseNuPoly (𝒪 : Type*) [CommRing 𝒪] (ℓ n : ℕ) : 𝒪[X] :=
  ∑ j ∈ Finset.range ℓ, (1 + Polynomial.X) ^ (j * ℓ ^ n)

/-- The arithmetic specialization point $t_{m} = (1 + \ell)^{2m+1} - 1 \in \mathcal{O}$. -/
@[expose]
def iwaBaseSpecPoint (𝒪 : Type*) [CommRing 𝒪] (ℓ m : ℕ) : 𝒪 :=
  (1 + (ℓ : 𝒪)) ^ (2 * m + 1) - 1

/-- At level $n = 0$, $\omega_{0}(T) = T$ in $\mathcal{O}[T]$. -/
@[simp]
theorem iwaBase_omegaPoly_zero (𝒪 : Type*) [CommRing 𝒪] (ℓ : ℕ) :
    iwaBaseOmegaPoly 𝒪 ℓ 0 = Polynomial.X := by
  simp [iwaBaseOmegaPoly]

/-- At level $n = 0$, $\omega_{0}(T) = T$ in $\mathcal{O}\llbracket T \rrbracket$. -/
@[simp]
theorem iwaBase_omega_zero (𝒪 : Type*) [CommRing 𝒪] (ℓ : ℕ) :
    iwaBaseOmega 𝒪 ℓ 0 = PowerSeries.X := by
  simp [iwaBaseOmega]

/-- At weight parameter $m = 0$, $t_{0} = \ell$ in $\mathcal{O}$. -/
@[simp]
theorem iwaBase_specPoint_zero (𝒪 : Type*) [CommRing 𝒪] (ℓ : ℕ) :
    iwaBaseSpecPoint 𝒪 ℓ 0 = (ℓ : 𝒪) := by
  simp [iwaBaseSpecPoint]

/-- Coercion identity $\omega_{n} = (\omega_{n}(T) : \mathcal{O}\llbracket T \rrbracket)$. -/
theorem iwaBase_omega_eq_coe (𝒪 : Type*) [CommRing 𝒪] (ℓ n : ℕ) :
    iwaBaseOmega 𝒪 ℓ n = (iwaBaseOmegaPoly 𝒪 ℓ n : 𝒪⟦X⟧) := rfl

/-- Evaluation of $\omega_{n}(T) = (1 + T)^{\ell^{n}} - 1$ at any $x \in \mathcal{O}$. -/
theorem iwaBase_omegaPoly_eval {𝒪 : Type*} [CommRing 𝒪] (ℓ n : ℕ) (x : 𝒪) :
    (iwaBaseOmegaPoly 𝒪 ℓ n).eval x = (1 + x) ^ (ℓ ^ n) - 1 := by
  simp [iwaBaseOmegaPoly]

/-- Explicit formula $t_{m} = (1 + \ell)^{2m+1} - 1$ for the specialization point. -/
theorem iwaBase_specPoint_eq (𝒪 : Type*) [CommRing 𝒪] (ℓ m : ℕ) :
    iwaBaseSpecPoint 𝒪 ℓ m = (1 + (ℓ : 𝒪)) ^ (2 * m + 1) - 1 := rfl

private lemma iwaBase_freshman_pow {R : Type*} [CommRing R] {ℓ : ℕ} (hℓ : Nat.Prime ℓ)
    (h0 : (ℓ : R) = 0) (a b : R) : ∀ n : ℕ, (a + b) ^ (ℓ ^ n) = a ^ (ℓ ^ n) + b ^ (ℓ ^ n) := by
  have h1 : ∀ x y : R, (x + y) ^ ℓ = x ^ ℓ + y ^ ℓ := fun x y ↦ by
    rw [add_pow, Finset.sum_range_succ, Nat.choose_self, Nat.cast_one, mul_one, Nat.sub_self,
      pow_zero, mul_one]
    have hsplit : ℓ = (ℓ - 1) + 1 := by have := hℓ.two_le; omega
    have hsum : ∑ k ∈ Finset.range ℓ, x ^ k * y ^ (ℓ - k) * (ℓ.choose k : R) = y ^ ℓ := by
      have hr : Finset.range ℓ = Finset.range ((ℓ - 1) + 1) := congr_arg Finset.range hsplit
      rw [hr, Finset.sum_range_succ']
      simp only [pow_zero, one_mul, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one]
      have hmid : ∑ k ∈ Finset.range (ℓ - 1),
          x ^ (k + 1) * y ^ (ℓ - (k + 1)) * (ℓ.choose (k + 1) : R) = 0 := by
        refine Finset.sum_eq_zero fun k hk ↦ ?_
        have hlt : k + 1 < ℓ := by have := Finset.mem_range.mp hk; have := hℓ.two_le; omega
        obtain ⟨c, hc⟩ := hℓ.dvd_choose_self (Nat.succ_ne_zero k) hlt
        rw [hc, Nat.cast_mul, h0, zero_mul, mul_zero]
      rw [hmid, zero_add]
    rw [hsum, add_comm]
  intro n
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, pow_mul, pow_mul, pow_mul, ih, h1]

section CyclotomicBase

variable {𝒪 : Type*} [CommRing 𝒪] [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪]
  [IsAdicComplete (maximalIdeal 𝒪) 𝒪]

omit [IsAdicComplete (maximalIdeal 𝒪) 𝒪] in
/-- **Distinguishedness of Cyclotomic Layers**:
for a prime $\ell$ which is a uniformizer of $\mathcal{O}$, every $\omega_{n}(T) =
(1 + T)^{\ell^{n}} - 1$ is a distinguished polynomial of exact degree $\ell^{n}$ vanishing at
$T = 0$, with invariants $\mu(\omega_{n}) = 0$ and $\lambda(\omega_{n}) = \ell^{n}$. -/
theorem iwaBase_omegaPoly_distinguished {ℓ : ℕ} (hℓ : Nat.Prime ℓ) (hℓ_irr : Irreducible (ℓ : 𝒪))
    (n : ℕ) :
    (iwaBaseOmegaPoly 𝒪 ℓ n).IsDistinguishedAt (maximalIdeal 𝒪) ∧
      (iwaBaseOmegaPoly 𝒪 ℓ n).natDegree = ℓ ^ n ∧
      (iwaBaseOmegaPoly 𝒪 ℓ n).eval 0 = 0 ∧
      weierPrepMuVal (iwaBaseOmega 𝒪 ℓ n) = 0 ∧
      weierPrepLambdaVal (iwaBaseOmega 𝒪 ℓ n) = ℓ ^ n := by
  have h1X_mon : (1 + Polynomial.X : 𝒪[X]).Monic := by
    rw [add_comm]; exact Polynomial.monic_X_add_C 1
  have hpow_deg : ((1 + Polynomial.X : 𝒪[X]) ^ (ℓ ^ n)).natDegree = ℓ ^ n := by
    rw [h1X_mon.natDegree_pow, add_comm, ← map_one Polynomial.C, Polynomial.natDegree_X_add_C,
      mul_one]
  have hdeg_lt : (1 : 𝒪[X]).natDegree < ((1 + Polynomial.X : 𝒪[X]) ^ (ℓ ^ n)).natDegree := by
    rw [Polynomial.natDegree_one, hpow_deg]; exact pow_pos hℓ.pos n
  have hmon : (iwaBaseOmegaPoly 𝒪 ℓ n).Monic :=
    (h1X_mon.pow (ℓ ^ n)).sub_of_left (Polynomial.degree_lt_degree hdeg_lt)
  have hdeg : (iwaBaseOmegaPoly 𝒪 ℓ n).natDegree = ℓ ^ n := by
    rw [iwaBaseOmegaPoly, Polynomial.natDegree_sub_eq_left_of_natDegree_lt hdeg_lt, hpow_deg]
  have hℓ_res : ((ℓ : ℕ) : (ResidueField 𝒪)[X]) = 0 := by
    have h0 : IsLocalRing.residue 𝒪 (ℓ : 𝒪) = 0 :=
      (IsLocalRing.residue_eq_zero_iff _).mpr
        ((IsLocalRing.mem_maximalIdeal _).mpr hℓ_irr.not_isUnit)
    have h0' : ((ℓ : ℕ) : ResidueField 𝒪) = 0 := by simpa only [map_natCast] using h0
    rw [← Polynomial.C_eq_natCast, h0', map_zero]
  have hmap : (iwaBaseOmegaPoly 𝒪 ℓ n).map (IsLocalRing.residue 𝒪) = Polynomial.X ^ (ℓ ^ n) := by
    rw [iwaBaseOmegaPoly, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_add,
      Polynomial.map_one, Polynomial.map_X, iwaBase_freshman_pow hℓ hℓ_res, one_pow,
      add_sub_cancel_left]
  have hdist : (iwaBaseOmegaPoly 𝒪 ℓ n).IsDistinguishedAt (maximalIdeal 𝒪) := by
    rw [weierPrep_isDistinguished_iff]
    refine ⟨hmon, fun i hi ↦ ?_⟩
    rw [← IsLocalRing.residue_eq_zero_iff, ← Polynomial.coeff_map, hmap, Polynomial.coeff_X_pow]
    rw [hdeg] at hi; exact ite_eq_right_iff.mpr fun h ↦ absurd h hi.ne
  have hev0 : (iwaBaseOmegaPoly 𝒪 ℓ n).eval 0 = 0 := by simp [iwaBaseOmegaPoly]
  have hinv := (weierPrep_invariants_basic hℓ_irr).2.2.2 _ hdist
  rw [hdeg] at hinv
  exact ⟨hdist, hdeg, hev0, hinv.1, hinv.2⟩

omit [IsAdicComplete (maximalIdeal 𝒪) 𝒪] in
/-- **Cyclotomic Factorization, Binomial Expansion, and Filtration**:
for a prime uniformizer $\ell$ of $\mathcal{O}$ and every $n \in \mathbb{N}$:
1. $\omega_{n+1}(T) = \omega_{n}(T) \cdot \nu_{n+1,n}(T)$,
2. $\nu_{n+1,n}(T) = \ell + \sum_{k=2}^{\ell} \binom{\ell}{k} \omega_{n}(T)^{k-1}$,
3. $\omega_{n}(T) \in \mathfrak{m}_{\Lambda}^{n+1}$. -/
theorem iwaBase_omega_succ_and_nu {ℓ : ℕ} (hℓ : Nat.Prime ℓ) (hℓ_irr : Irreducible (ℓ : 𝒪))
    (n : ℕ) :
    iwaBaseOmegaPoly 𝒪 ℓ (n + 1) = iwaBaseOmegaPoly 𝒪 ℓ n * iwaBaseNuPoly 𝒪 ℓ n ∧
      iwaBaseNuPoly 𝒪 ℓ n = Polynomial.C (ℓ : 𝒪) +
        ∑ k ∈ Finset.Ico 2 (ℓ + 1),
          Polynomial.C ((ℓ.choose k : ℕ) : 𝒪) * iwaBaseOmegaPoly 𝒪 ℓ n ^ (k - 1) ∧
      iwaBaseOmega 𝒪 ℓ n ∈ maximalIdeal 𝒪⟦X⟧ ^ (n + 1) := by
  have hfac : ∀ m : ℕ,
      iwaBaseOmegaPoly 𝒪 ℓ (m + 1) = iwaBaseOmegaPoly 𝒪 ℓ m * iwaBaseNuPoly 𝒪 ℓ m := fun m ↦ by
    let y : 𝒪[X] := (1 + Polynomial.X) ^ (ℓ ^ m)
    have hnu : iwaBaseNuPoly 𝒪 ℓ m = ∑ j ∈ Finset.range ℓ, y ^ j := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp only [y]; rw [← pow_mul, mul_comm]
    rw [hnu, iwaBaseOmegaPoly, iwaBaseOmegaPoly, mul_comm, geom_sum_mul y ℓ]
    dsimp only [y]; rw [← pow_mul, ← pow_succ]
  have hexp : ∀ m : ℕ, iwaBaseNuPoly 𝒪 ℓ m = Polynomial.C (ℓ : 𝒪) +
      ∑ k ∈ Finset.Ico 2 (ℓ + 1),
        Polynomial.C ((ℓ.choose k : ℕ) : 𝒪) * iwaBaseOmegaPoly 𝒪 ℓ m ^ (k - 1) := fun m ↦ by
    let w : 𝒪[X] := iwaBaseOmegaPoly 𝒪 ℓ m
    have hw_ne : w ≠ 0 := (iwaBase_omegaPoly_distinguished hℓ hℓ_irr m).1.monic.ne_zero
    have h1w : (1 + Polynomial.X : 𝒪[X]) ^ (ℓ ^ m) = w + 1 := by
      dsimp only [w, iwaBaseOmegaPoly]; ring
    have hmul : w * iwaBaseNuPoly 𝒪 ℓ m = w * (Polynomial.C (ℓ : 𝒪) +
        ∑ k ∈ Finset.Ico 2 (ℓ + 1), Polynomial.C ((ℓ.choose k : ℕ) : 𝒪) * w ^ (k - 1)) := by
      rw [← hfac m, iwaBaseOmegaPoly, pow_succ, pow_mul, h1w, add_pow]
      have h2le : 2 ≤ ℓ + 1 := by have := hℓ.two_le; omega
      have hsum : ∑ k ∈ Finset.range (ℓ + 1), w ^ k * 1 ^ (ℓ - k) * (ℓ.choose k : 𝒪[X]) =
          1 + w * Polynomial.C (ℓ : 𝒪) +
            ∑ k ∈ Finset.Ico 2 (ℓ + 1), w ^ k * Polynomial.C ((ℓ.choose k : ℕ) : 𝒪) := by
        rw [← Finset.sum_range_add_sum_Ico _ h2le]
        have hhead : ∑ k ∈ Finset.range 2, w ^ k * 1 ^ (ℓ - k) * (ℓ.choose k : 𝒪[X]) =
            1 + w * Polynomial.C (ℓ : 𝒪) := by
          rw [Finset.sum_range_succ, Finset.sum_range_one]; simp
        rw [hhead]
        congr 1
        refine Finset.sum_congr rfl fun k _ ↦ by rw [one_pow, mul_one, Polynomial.C_eq_natCast]
      rw [hsum, add_assoc 1, add_sub_cancel_left, mul_add, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk1 : 1 ≤ k := by have := (Finset.mem_Ico.mp hk).1; omega
      have hpow : w * w ^ (k - 1) = w ^ k := by rw [← pow_succ', Nat.sub_add_cancel hk1]
      calc w ^ k * Polynomial.C ((ℓ.choose k : ℕ) : 𝒪)
          = (w * w ^ (k - 1)) * Polynomial.C ((ℓ.choose k : ℕ) : 𝒪) := by rw [hpow]
        _ = w * (Polynomial.C ((ℓ.choose k : ℕ) : 𝒪) * w ^ (k - 1)) := by ring
    exact mul_left_cancel₀ hw_ne hmul
  have hpow_max : ∀ m : ℕ, iwaBaseOmega 𝒪 ℓ m ∈ maximalIdeal 𝒪⟦X⟧ ^ (m + 1) := fun m ↦ by
    induction m with
    | zero =>
      rw [pow_one, iwaBase_omega_zero, IsLocalRing.mem_maximalIdeal]
      exact PowerSeries.prime_X.not_isUnit
    | succ m ih =>
      have hfacS : iwaBaseOmega 𝒪 ℓ (m + 1) =
          iwaBaseOmega 𝒪 ℓ m * (iwaBaseNuPoly 𝒪 ℓ m : 𝒪⟦X⟧) := by
        simp only [iwaBaseOmega, hfac m, Polynomial.coe_mul]
      have hnu_mem : (iwaBaseNuPoly 𝒪 ℓ m : 𝒪⟦X⟧) ∈ maximalIdeal 𝒪⟦X⟧ := by
        rw [hexp m]
        have hCℓ : PowerSeries.C (ℓ : 𝒪) ∈ maximalIdeal 𝒪⟦X⟧ := by
          rw [IsLocalRing.mem_maximalIdeal]; intro hu
          exact hℓ_irr.not_isUnit (PowerSeries.isUnit_iff_constantCoeff.mp hu |> fun h ↦ by
            simpa using h)
        have hwm : iwaBaseOmega 𝒪 ℓ m ∈ maximalIdeal 𝒪⟦X⟧ :=
          (Ideal.pow_le_self (Nat.succ_ne_zero m)) ih
        have hcoe : ((Polynomial.C (ℓ : 𝒪) + ∑ k ∈ Finset.Ico 2 (ℓ + 1),
              Polynomial.C ((ℓ.choose k : ℕ) : 𝒪) * iwaBaseOmegaPoly 𝒪 ℓ m ^ (k - 1) : 𝒪[X]) :
              𝒪⟦X⟧) = PowerSeries.C (ℓ : 𝒪) + ∑ k ∈ Finset.Ico 2 (ℓ + 1),
              PowerSeries.C ((ℓ.choose k : ℕ) : 𝒪) * iwaBaseOmega 𝒪 ℓ m ^ (k - 1) := by
          rw [Polynomial.coe_add, Polynomial.coe_C]
          congr 1
          change Polynomial.coeToPowerSeries.ringHom _ = _
          rw [map_sum]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          change ((Polynomial.C ((ℓ.choose k : ℕ) : 𝒪) *
            iwaBaseOmegaPoly 𝒪 ℓ m ^ (k - 1) : 𝒪[X]) : 𝒪⟦X⟧) = _
          rw [Polynomial.coe_mul, Polynomial.coe_C, Polynomial.coe_pow]; rfl
        rw [hcoe]
        refine Ideal.add_mem _ hCℓ (Ideal.sum_mem _ fun k hk ↦ ?_)
        have hk1 : 0 < k - 1 := by have := (Finset.mem_Ico.mp hk).1; omega
        exact Ideal.mul_mem_left _ _ (Ideal.pow_mem_of_mem _ hwm (k - 1) hk1)
      rw [hfacS, pow_succ]
      exact Ideal.mul_mem_mul ih hnu_mem
  exact ⟨hfac n, hexp n, hpow_max n⟩

omit [IsAdicComplete (maximalIdeal 𝒪) 𝒪] in
/-- **Arithmetic Properties of Specialization Points $t_{m} = (1 + \ell)^{2m+1} - 1$**:
for a prime uniformizer $\ell$ of $\mathcal{O}$ and any $m \in \mathbb{N}$:
1. $t_{m} \in \mathfrak{m}_{\mathcal{O}}$, and
2. whenever $\ell \nmid (2m + 1)$, $v_{\ell}(t_{m}) = 1$. -/
theorem iwaBase_specPoint_properties {ℓ : ℕ} (hℓ : Nat.Prime ℓ) (hℓ_irr : Irreducible (ℓ : 𝒪))
    (m : ℕ) :
    iwaBaseSpecPoint 𝒪 ℓ m ∈ maximalIdeal 𝒪 ∧
      (¬ (ℓ ∣ 2 * m + 1) → addVal 𝒪 (iwaBaseSpecPoint 𝒪 ℓ m) = 1) := by
  have hℓ_mem : (ℓ : 𝒪) ∈ maximalIdeal 𝒪 :=
    (IsLocalRing.mem_maximalIdeal _).mpr hℓ_irr.not_isUnit
  have hmem : iwaBaseSpecPoint 𝒪 ℓ m ∈ maximalIdeal 𝒪 := by
    rw [← IsLocalRing.residue_eq_zero_iff, iwaBaseSpecPoint, map_sub, map_pow, map_add, map_one,
      (IsLocalRing.residue_eq_zero_iff _).mpr hℓ_mem, add_zero, one_pow, sub_self]
  refine ⟨hmem, fun hndvd ↦ ?_⟩
  let N := 2 * m + 1
  have h2le : 2 ≤ N + 1 := by omega
  let R : 𝒪 := ∑ k ∈ Finset.Ico 2 (N + 1), (ℓ : 𝒪) ^ (k - 2) * ((N.choose k : ℕ) : 𝒪)
  have hfac : iwaBaseSpecPoint 𝒪 ℓ m = (ℓ : 𝒪) * ((N : 𝒪) + (ℓ : 𝒪) * R) := by
    rw [iwaBaseSpecPoint, add_comm 1 (ℓ : 𝒪), add_pow, ← Finset.sum_range_add_sum_Ico _ h2le]
    have hhead : ∑ k ∈ Finset.range 2, (ℓ : 𝒪) ^ k * 1 ^ (N - k) * ((N.choose k : ℕ) : 𝒪) =
        1 + (ℓ : 𝒪) * (N : 𝒪) := by
      rw [Finset.sum_range_succ, Finset.sum_range_one]
      simp [Nat.choose_one_right]
    rw [hhead, add_assoc 1, add_sub_cancel_left, mul_add, ← mul_assoc, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk2 : 2 ≤ k := (Finset.mem_Ico.mp hk).1
    have hpow : (ℓ : 𝒪) * (ℓ : 𝒪) * (ℓ : 𝒪) ^ (k - 2) = (ℓ : 𝒪) ^ k := by
      rw [← sq, ← pow_add, Nat.add_sub_of_le hk2]
    rw [one_pow, mul_one, ← mul_assoc, hpow]
  have hN_unit : IsUnit (N : 𝒪) := by
    rw [← notMem_maximalIdeal, (irreducible_iff_uniformizer (ℓ : 𝒪)).mp hℓ_irr,
      Ideal.mem_span_singleton]
    rintro ⟨q, hq⟩
    have hcop : Nat.Coprime ℓ N := (hℓ.coprime_iff_not_dvd).mpr hndvd
    obtain ⟨a, b, hab⟩ := hcop.isCoprime.map (Int.castRingHom 𝒪)
    have hab' : a * (ℓ : 𝒪) + b * (N : 𝒪) = 1 := by simpa using hab
    have h1 : (ℓ : 𝒪) * (a + b * q) = 1 := by
      calc (ℓ : 𝒪) * (a + b * q) = a * (ℓ : 𝒪) + b * ((ℓ : 𝒪) * q) := by ring
        _ = 1 := by rw [← hq]; exact hab'
    exact hℓ_irr.not_isUnit (IsUnit.of_mul_eq_one _ h1)
  have hu : IsUnit ((N : 𝒪) + (ℓ : 𝒪) * R) := by
    rw [← notMem_maximalIdeal, ← not_iff_not.mpr (IsLocalRing.residue_eq_zero_iff _), map_add,
      map_mul, (IsLocalRing.residue_eq_zero_iff _).mpr hℓ_mem, zero_mul, add_zero,
      not_iff_not.mpr (IsLocalRing.residue_eq_zero_iff _), notMem_maximalIdeal]
    exact hN_unit
  rw [hfac, AddValuation.map_mul, addVal_uniformizer hℓ_irr, addVal_eq_zero_iff.mpr hu, add_zero]

/-! ### 2. Coinvariant Equivalences and Snake-Lemma Length Identity -/

omit [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪] [IsAdicComplete (maximalIdeal 𝒪) 𝒪] in
/-- Canonical $\mathcal{O}$-linear equivalence
$(\Lambda / (f)) / r (\Lambda / (f)) \simeq_{\mathcal{O}} \Lambda / (f, r)$. -/
@[expose]
noncomputable def iwaBaseModQuotQuotSpanEquiv (f r : 𝒪⟦X⟧) :
    iwaBaseModQuot (𝒪⟦X⟧ ⧸ Ideal.span {f}) r ≃ₗ[𝒪] (𝒪⟦X⟧ ⧸ Ideal.span {f, r}) := by
  let φ : 𝒪⟦X⟧ →ₗ[𝒪⟦X⟧] iwaBaseModQuot (𝒪⟦X⟧ ⧸ Ideal.span {f}) r :=
    (r • (⊤ : Submodule 𝒪⟦X⟧ (𝒪⟦X⟧ ⧸ Ideal.span {f}))).mkQ.comp (Ideal.span {f}).mkQ
  have hsurj : Function.Surjective φ :=
    (Submodule.mkQ_surjective _).comp (Submodule.mkQ_surjective _)
  have hker : LinearMap.ker φ = Ideal.span {f, r} := by
    ext x
    rw [LinearMap.mem_ker]
    change Submodule.Quotient.mk (Ideal.Quotient.mk (Ideal.span {f}) x) = 0 ↔ _
    rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_smul_pointwise_iff_exists, Ideal.mem_span_pair]
    constructor
    · rintro ⟨q, _, hq⟩
      obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective q
      have hsub : Ideal.Quotient.mk (Ideal.span {f}) (x - b * r) = 0 := by
        change Ideal.Quotient.mk (Ideal.span {f}) (r * b) =
          Ideal.Quotient.mk (Ideal.span {f}) x at hq
        rw [map_sub, mul_comm b r, hq, sub_self]
      obtain ⟨a, ha⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hsub)
      exact ⟨a, b, by rw [mul_comm a f, ← ha]; ring⟩
    · rintro ⟨a, b, rfl⟩
      refine ⟨Ideal.Quotient.mk (Ideal.span {f}) b, Submodule.mem_top, ?_⟩
      change Ideal.Quotient.mk (Ideal.span {f}) (r * b) =
        Ideal.Quotient.mk (Ideal.span {f}) (a * f + b * r)
      rw [← sub_eq_zero, ← map_sub, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
      exact ⟨-a, by ring⟩
  exact (((Submodule.quotEquivOfEq _ _ hker).symm.trans
    (LinearMap.quotKerEquivOfSurjective φ hsurj)).symm).restrictScalars 𝒪

omit [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪] [IsAdicComplete (maximalIdeal 𝒪) 𝒪] in
/-- Canonical $\mathcal{O}$-linear equivalence
$(M \times N) / r (M \times N) \simeq_{\mathcal{O}} (M / r M) \times (N / r N)$. -/
@[expose]
noncomputable def iwaBaseModQuotProdEquiv {M N : Type*} [AddCommGroup M] [Module 𝒪⟦X⟧ M]
    [Module 𝒪 M] [IsScalarTower 𝒪 𝒪⟦X⟧ M] [AddCommGroup N] [Module 𝒪⟦X⟧ N] [Module 𝒪 N]
    [IsScalarTower 𝒪 𝒪⟦X⟧ N] (r : 𝒪⟦X⟧) :
    iwaBaseModQuot (M × N) r ≃ₗ[𝒪] (iwaBaseModQuot M r × iwaBaseModQuot N r) := by
  let φ : (M × N) →ₗ[𝒪⟦X⟧] (iwaBaseModQuot M r × iwaBaseModQuot N r) :=
    (r • (⊤ : Submodule 𝒪⟦X⟧ M)).mkQ.prodMap (r • (⊤ : Submodule 𝒪⟦X⟧ N)).mkQ
  have hsurj : Function.Surjective φ :=
    (Submodule.mkQ_surjective _).prodMap (Submodule.mkQ_surjective _)
  have hker : LinearMap.ker φ = r • (⊤ : Submodule 𝒪⟦X⟧ (M × N)) := by
    ext ⟨x, y⟩
    rw [LinearMap.mem_ker, Prod.ext_iff]
    change (Submodule.Quotient.mk x = (0 : iwaBaseModQuot M r) ∧
      Submodule.Quotient.mk y = (0 : iwaBaseModQuot N r)) ↔ _
    simp only [Submodule.Quotient.mk_eq_zero, Submodule.mem_smul_pointwise_iff_exists,
      Submodule.mem_top, true_and]
    exact ⟨fun ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ ↦ ⟨(a, b), Prod.ext ha hb⟩,
      fun ⟨⟨a, b⟩, hab⟩ ↦ ⟨⟨a, congr_arg Prod.fst hab⟩, ⟨b, congr_arg Prod.snd hab⟩⟩⟩
  exact ((Submodule.quotEquivOfEq _ _ hker.symm).trans
    (LinearMap.quotKerEquivOfSurjective φ hsurj)).restrictScalars 𝒪

omit [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪] [IsAdicComplete (maximalIdeal 𝒪) 𝒪] in
/-- Canonical $\mathcal{O}$-linear equivalence
$(\prod_{i} F_{i}) / r (\prod_{i} F_{i}) \simeq_{\mathcal{O}} \prod_{i} (F_{i} / r F_{i})$. -/
@[expose]
noncomputable def iwaBaseModQuotPiEquiv {ι : Type*} (F : ι → Type*)
    [∀ i, AddCommGroup (F i)] [∀ i, Module 𝒪⟦X⟧ (F i)] [∀ i, Module 𝒪 (F i)]
    [∀ i, IsScalarTower 𝒪 𝒪⟦X⟧ (F i)] (r : 𝒪⟦X⟧) :
    iwaBaseModQuot (∀ i, F i) r ≃ₗ[𝒪] (∀ i, iwaBaseModQuot (F i) r) := by
  let φ : (∀ i, F i) →ₗ[𝒪⟦X⟧] (∀ i, iwaBaseModQuot (F i) r) :=
    LinearMap.pi fun i ↦ (r • (⊤ : Submodule 𝒪⟦X⟧ (F i))).mkQ.comp (LinearMap.proj i)
  have hsurj : Function.Surjective φ := fun g ↦ by
    choose f hf using fun i ↦ Submodule.mkQ_surjective _ (g i)
    exact ⟨f, funext hf⟩
  have hker : LinearMap.ker φ = r • (⊤ : Submodule 𝒪⟦X⟧ (∀ i, F i)) := by
    ext x
    rw [LinearMap.mem_ker, funext_iff]
    change (∀ i, Submodule.Quotient.mk (x i) = (0 : iwaBaseModQuot (F i) r)) ↔ _
    simp only [Submodule.Quotient.mk_eq_zero, Submodule.mem_smul_pointwise_iff_exists,
      Submodule.mem_top, true_and]
    exact ⟨fun h ↦ let ⟨y, hy⟩ := Classical.axiomOfChoice h; ⟨y, funext hy⟩,
      fun ⟨y, hy⟩ i ↦ ⟨y i, congr_fun hy i⟩⟩
  exact ((Submodule.quotEquivOfEq _ _ hker.symm).trans
    (LinearMap.quotKerEquivOfSurjective φ hsurj)).restrictScalars 𝒪

omit [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪] [IsAdicComplete (maximalIdeal 𝒪) 𝒪] in
/-- On a finite-length $\mathcal{O}$-module $N$ with $\Lambda$-action, multiplication by any
$r \in \Lambda$ has kernel and cokernel of equal finite $\mathcal{O}$-length. -/
theorem iwaBase_length_ker_eq_quot {N : Type*} [AddCommGroup N] [Module 𝒪⟦X⟧ N] [Module 𝒪 N]
    [IsScalarTower 𝒪 𝒪⟦X⟧ N] (hfin : Module.length 𝒪 N < ⊤) (r : 𝒪⟦X⟧) :
    Module.length 𝒪 (LinearMap.ker ((LinearMap.lsmul 𝒪⟦X⟧ N r).restrictScalars 𝒪)) =
      Module.length 𝒪 (iwaBaseModQuot N r) ∧ Module.length 𝒪 (iwaBaseModQuot N r) < ⊤ := by
  let f : N →ₗ[𝒪] N := (LinearMap.lsmul 𝒪⟦X⟧ N r).restrictScalars 𝒪
  let S : Submodule 𝒪⟦X⟧ N := r • (⊤ : Submodule 𝒪⟦X⟧ N)
  have hrng : LinearMap.range f = S.restrictScalars 𝒪 := by
    ext x
    change (∃ y : N, r • y = x) ↔ x ∈ r • (⊤ : Submodule 𝒪⟦X⟧ N)
    rw [Submodule.mem_smul_pointwise_iff_exists]
    exact ⟨fun ⟨y, hy⟩ ↦ ⟨y, Submodule.mem_top, hy⟩, fun ⟨y, _, hy⟩ ↦ ⟨y, hy⟩⟩
  have h1 : Module.length 𝒪 N = Module.length 𝒪 (LinearMap.ker f) +
      Module.length 𝒪 (LinearMap.range f) :=
    Module.length_eq_add_of_exact (LinearMap.ker f).subtype (LinearMap.rangeRestrict f)
      (Submodule.subtype_injective _) (LinearMap.surjective_rangeRestrict f)
      (LinearMap.exact_iff.mpr (by ext x; simp))
  have h2 : Module.length 𝒪 N = Module.length 𝒪 (LinearMap.range f) +
      Module.length 𝒪 (iwaBaseModQuot N r) := by
    have h2' : Module.length 𝒪 N = Module.length 𝒪 (LinearMap.range f) +
        Module.length 𝒪 (N ⧸ LinearMap.range f) :=
      Module.length_eq_add_of_exact (LinearMap.range f).subtype (LinearMap.range f).mkQ
        (Submodule.subtype_injective _) (Submodule.mkQ_surjective _)
        (LinearMap.exact_iff.mpr (by ext x; simp))
    have eQ : (N ⧸ LinearMap.range f) ≃ₗ[𝒪] iwaBaseModQuot N r :=
      Submodule.quotEquivOfEq (LinearMap.range f) (S.restrictScalars 𝒪) hrng
    rw [h2', eQ.length_eq]
  have hrf : Module.length 𝒪 (LinearMap.range f) ≠ ⊤ := fun htop ↦ by
    rw [htop, top_add] at h2; exact hfin.ne h2
  have hqf : Module.length 𝒪 (iwaBaseModQuot N r) < ⊤ :=
    lt_of_le_of_lt (h2 ▸ le_add_self) hfin
  refine ⟨?_, hqf⟩
  have heq : Module.length 𝒪 (LinearMap.ker f) + Module.length 𝒪 (LinearMap.range f) =
      Module.length 𝒪 (iwaBaseModQuot N r) + Module.length 𝒪 (LinearMap.range f) := by
    rw [← h1, h2, add_comm]
  exact WithTop.add_right_cancel hrf heq

omit [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪] [IsAdicComplete (maximalIdeal 𝒪) 𝒪] in
/-- **Snake-Lemma Euler-Poincaré Length Identity**:
for any short exact sequence $0 \to A \xrightarrow{i} B \xrightarrow{p} C \to 0$ of
$\Lambda$-modules and any $r \in \Lambda$:
\[
  \mathrm{length}_{\mathcal{O}}(B / r B) + \mathrm{length}_{\mathcal{O}}(A[r]) +
    \mathrm{length}_{\mathcal{O}}(C[r])
  = \mathrm{length}_{\mathcal{O}}(A / r A) + \mathrm{length}_{\mathcal{O}}(C / r C) +
    \mathrm{length}_{\mathcal{O}}(B[r]),
\]
and $\mathrm{length}_{\mathcal{O}}(B / r B) \le
\mathrm{length}_{\mathcal{O}}(A / r A) + \mathrm{length}_{\mathcal{O}}(C / r C)$. -/
theorem iwaBase_snake_length_exact {A B C : Type*}
    [AddCommGroup A] [Module 𝒪⟦X⟧ A] [Module 𝒪 A] [IsScalarTower 𝒪 𝒪⟦X⟧ A]
    [AddCommGroup B] [Module 𝒪⟦X⟧ B] [Module 𝒪 B] [IsScalarTower 𝒪 𝒪⟦X⟧ B]
    [AddCommGroup C] [Module 𝒪⟦X⟧ C] [Module 𝒪 C] [IsScalarTower 𝒪 𝒪⟦X⟧ C]
    (i : A →ₗ[𝒪⟦X⟧] B) (p : B →ₗ[𝒪⟦X⟧] C) (hi : Function.Injective i)
    (hp : Function.Surjective p) (hex : LinearMap.range i = LinearMap.ker p) (r : 𝒪⟦X⟧) :
    Module.length 𝒪 (iwaBaseModQuot B r) +
        Module.length 𝒪 (LinearMap.ker ((LinearMap.lsmul 𝒪⟦X⟧ A r).restrictScalars 𝒪)) +
        Module.length 𝒪 (LinearMap.ker ((LinearMap.lsmul 𝒪⟦X⟧ C r).restrictScalars 𝒪)) =
      Module.length 𝒪 (iwaBaseModQuot A r) + Module.length 𝒪 (iwaBaseModQuot C r) +
        Module.length 𝒪 (LinearMap.ker ((LinearMap.lsmul 𝒪⟦X⟧ B r).restrictScalars 𝒪)) ∧
      Module.length 𝒪 (iwaBaseModQuot B r) ≤
        Module.length 𝒪 (iwaBaseModQuot A r) + Module.length 𝒪 (iwaBaseModQuot C r) := by
  let mA := (LinearMap.lsmul 𝒪⟦X⟧ A r).restrictScalars 𝒪
  let mB := (LinearMap.lsmul 𝒪⟦X⟧ B r).restrictScalars 𝒪
  let mC := (LinearMap.lsmul 𝒪⟦X⟧ C r).restrictScalars 𝒪
  let iK : LinearMap.ker mA →ₗ[𝒪] LinearMap.ker mB :=
    { toFun := fun a ↦ ⟨i a.1, by
        change r • i a.1 = 0; rw [← map_smul]; exact (map_zero i) ▸ congr_arg i a.2⟩
      map_add' := fun _ _ ↦ Subtype.ext (map_add i _ _)
      map_smul' := fun c _ ↦ Subtype.ext (map_smul (i.restrictScalars 𝒪) c _) }
  let pK : LinearMap.ker mB →ₗ[𝒪] LinearMap.ker mC :=
    { toFun := fun b ↦ ⟨p b.1, by
        change r • p b.1 = 0; rw [← map_smul]; exact (map_zero p) ▸ congr_arg p b.2⟩
      map_add' := fun _ _ ↦ Subtype.ext (map_add p _ _)
      map_smul' := fun c _ ↦ Subtype.ext (map_smul (p.restrictScalars 𝒪) c _) }
  have hex1 : LinearMap.range iK = LinearMap.ker pK := by
    ext ⟨b, hb⟩; simp only [LinearMap.mem_range, LinearMap.mem_ker, Subtype.ext_iff]
    refine ⟨by rintro ⟨⟨a, _⟩, rfl⟩; exact (LinearMap.mem_ker).mp (hex ▸ ⟨a, rfl⟩), fun hpb ↦ ?_⟩
    obtain ⟨a, ha⟩ : b ∈ LinearMap.range i := hex.symm ▸ hpb
    exact ⟨⟨a, hi (by change i (r • a) = i 0; rw [map_smul, ha, show r • b = 0 from hb,
      map_zero])⟩, ha⟩
  let eI : A ≃ₗ[𝒪] LinearMap.range (i.restrictScalars 𝒪) :=
    LinearEquiv.ofInjective (i.restrictScalars 𝒪) hi
  let S : Submodule 𝒪 B := (LinearMap.range (i.restrictScalars 𝒪)).comap mB
  let pS : S →ₗ[𝒪] LinearMap.ker mC :=
    { toFun := fun b ↦ ⟨p b.1, by
        change r • p b.1 = 0; rw [← map_smul]
        obtain ⟨a, ha⟩ := b.2
        exact (LinearMap.mem_ker).mp (hex ▸ ⟨a, ha⟩)⟩
      map_add' := fun _ _ ↦ Subtype.ext (map_add p _ _)
      map_smul' := fun c _ ↦ Subtype.ext (map_smul (p.restrictScalars 𝒪) c _) }
  have hpS : Function.Surjective pS := fun ⟨c, hc⟩ ↦ by
    obtain ⟨b, rfl⟩ := hp c
    have hb : r • b ∈ LinearMap.range i :=
      hex.symm ▸ (by change p (r • b) = 0; rw [map_smul]; exact hc)
    exact ⟨⟨b, hb⟩, rfl⟩
  let δ₀ : S →ₗ[𝒪] iwaBaseModQuot A r :=
    ((r • (⊤ : Submodule 𝒪⟦X⟧ A)).mkQ.restrictScalars 𝒪).comp
      { toFun := fun b ↦ eI.symm ⟨r • b.1, b.2⟩
        map_add' := fun _ _ ↦ by
          apply eI.injective
          rw [map_add, eI.apply_symm_apply, eI.apply_symm_apply, eI.apply_symm_apply]
          exact Subtype.ext (smul_add r _ _)
        map_smul' := fun c b ↦ by
          apply eI.injective
          rw [RingHom.id_apply, map_smul, eI.apply_symm_apply, eI.apply_symm_apply]
          exact Subtype.ext (by
            change r • (c • b.1) = c • (r • b.1)
            rw [← algebraMap_smul 𝒪⟦X⟧ c, smul_comm, algebraMap_smul 𝒪⟦X⟧ c]) }
  have hker_pS_le : LinearMap.ker pS ≤ LinearMap.ker δ₀ := fun ⟨b, hb⟩ hpb ↦ by
    rw [LinearMap.mem_ker] at hpb ⊢
    obtain ⟨a, ha⟩ : b ∈ LinearMap.range i := hex.symm ▸ congr_arg Subtype.val hpb
    have hpre : eI.symm ⟨r • b, hb⟩ = r • a := by
      apply eI.injective; rw [eI.apply_symm_apply]
      exact Subtype.ext (by change r • b = i (r • a); rw [map_smul, ha])
    change Submodule.Quotient.mk (eI.symm ⟨r • b, hb⟩) = (0 : iwaBaseModQuot A r)
    rw [hpre, Submodule.Quotient.mk_eq_zero]
    exact Submodule.smul_mem_pointwise_smul a r ⊤ Submodule.mem_top
  let δ : LinearMap.ker mC →ₗ[𝒪] iwaBaseModQuot A r :=
    (Submodule.liftQ (LinearMap.ker pS) δ₀ hker_pS_le).comp
      (LinearMap.quotKerEquivOfSurjective pS hpS).symm.toLinearMap
  have hδ_pS : ∀ b : S, δ (pS b) = δ₀ b := fun b ↦ by
    have h1 : (LinearMap.quotKerEquivOfSurjective pS hpS).symm (pS b) =
        Submodule.Quotient.mk b := by
      apply (LinearMap.quotKerEquivOfSurjective pS hpS).injective
      rw [LinearEquiv.apply_symm_apply]; rfl
    dsimp only [δ]; rw [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, h1]; rfl
  have hex2 : LinearMap.range pK = LinearMap.ker δ := by
    ext ⟨c, hc⟩
    obtain ⟨b, hb⟩ := hpS ⟨c, hc⟩
    rw [← hb, LinearMap.mem_ker, hδ_pS b]
    change (∃ x : LinearMap.ker mB, pK x = pS b) ↔
      Submodule.Quotient.mk (eI.symm ⟨r • b.1, b.2⟩) = (0 : iwaBaseModQuot A r)
    rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_smul_pointwise_iff_exists]
    constructor
    · rintro ⟨⟨b', hb'⟩, hEq⟩
      have hEq' : p b' = p b.1 := congr_arg Subtype.val hEq
      obtain ⟨a, ha⟩ : b.1 - b' ∈ LinearMap.range i :=
        hex.symm ▸ (by change p (b.1 - b') = 0; rw [map_sub, hEq', sub_self])
      refine ⟨a, Submodule.mem_top, ?_⟩
      apply eI.injective; rw [eI.apply_symm_apply]
      apply Subtype.ext; change i (r • a) = r • b.1
      have hb'0 : r • b' = 0 := hb'
      rw [map_smul, ha, smul_sub, hb'0, sub_zero]
    · rintro ⟨a, _, ha⟩
      have hia : r • i a = r • b.1 := by
        have h1 : (eI (r • a)).1 = (eI (eI.symm ⟨r • b.1, b.2⟩)).1 :=
          congr_arg (fun z ↦ (eI z).1) ha
        rw [eI.apply_symm_apply] at h1; change i (r • a) = r • b.1 at h1; rwa [map_smul] at h1
      refine ⟨⟨b.1 - i a, by change r • (b.1 - i a) = 0; rw [smul_sub, hia, sub_self]⟩,
        Subtype.ext ?_⟩
      change p (b.1 - i a) = p b.1
      have hpia : p (i a) = 0 := (LinearMap.mem_ker).mp (hex ▸ (⟨a, rfl⟩ : i a ∈ LinearMap.range i))
      rw [map_sub, hpia, sub_zero]
  let iBar : iwaBaseModQuot A r →ₗ[𝒪] iwaBaseModQuot B r :=
    (Submodule.mapQ (r • ⊤) (r • ⊤) i (fun a ha ↦ by
      rw [Submodule.mem_smul_pointwise_iff_exists] at ha; obtain ⟨a', _, rfl⟩ := ha
      rw [Submodule.mem_comap, map_smul]
      exact Submodule.smul_mem_pointwise_smul (i a') r ⊤ Submodule.mem_top)).restrictScalars 𝒪
  let pBar : iwaBaseModQuot B r →ₗ[𝒪] iwaBaseModQuot C r :=
    (Submodule.mapQ (r • ⊤) (r • ⊤) p (fun b hb ↦ by
      rw [Submodule.mem_smul_pointwise_iff_exists] at hb; obtain ⟨b', _, rfl⟩ := hb
      rw [Submodule.mem_comap, map_smul]
      exact Submodule.smul_mem_pointwise_smul (p b') r ⊤ Submodule.mem_top)).restrictScalars 𝒪
  have hpBar : Function.Surjective pBar := fun q ↦ by
    obtain ⟨c, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    obtain ⟨b, rfl⟩ := hp c; exact ⟨Submodule.Quotient.mk b, rfl⟩
  have hex3 : LinearMap.range δ = LinearMap.ker iBar := by
    ext q; obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    rw [LinearMap.mem_ker]
    change (∃ z : LinearMap.ker mC, δ z = Submodule.Quotient.mk a) ↔
      Submodule.Quotient.mk (i a) = (0 : iwaBaseModQuot B r)
    rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_smul_pointwise_iff_exists]
    constructor
    · rintro ⟨z, hz⟩
      obtain ⟨b, rfl⟩ := hpS z; rw [hδ_pS b] at hz
      have hsub : eI.symm ⟨r • b.1, b.2⟩ - a ∈ r • (⊤ : Submodule 𝒪⟦X⟧ A) :=
        (Submodule.Quotient.eq _).mp hz
      rw [Submodule.mem_smul_pointwise_iff_exists] at hsub
      obtain ⟨a', _, ha'⟩ := hsub; refine ⟨b.1 - i a', Submodule.mem_top, ?_⟩
      have heq : i (eI.symm ⟨r • b.1, b.2⟩) = r • b.1 :=
        congr_arg Subtype.val (eI.apply_symm_apply _)
      have ha'' := congr_arg i ha'; rw [map_sub, map_smul, heq] at ha''; rw [smul_sub, ha'']; abel
    · rintro ⟨b, _, hb⟩
      refine ⟨pS ⟨b, ⟨a, hb.symm⟩⟩, ?_⟩
      rw [hδ_pS]; change Submodule.Quotient.mk (eI.symm ⟨r • b, _⟩) = Submodule.Quotient.mk a
      congr 1; apply eI.injective; rw [eI.apply_symm_apply]; exact Subtype.ext hb
  have hex4 : LinearMap.range iBar = LinearMap.ker pBar := by
    ext q; obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    rw [LinearMap.mem_ker]
    change (∃ qa : iwaBaseModQuot A r, iBar qa = Submodule.Quotient.mk b) ↔
      Submodule.Quotient.mk (p b) = (0 : iwaBaseModQuot C r)
    rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_smul_pointwise_iff_exists]
    constructor
    · rintro ⟨qa, hqa⟩
      obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ qa
      have hsub : i a - b ∈ r • (⊤ : Submodule 𝒪⟦X⟧ B) := (Submodule.Quotient.eq _).mp hqa
      rw [Submodule.mem_smul_pointwise_iff_exists] at hsub
      obtain ⟨b', _, hb'⟩ := hsub; refine ⟨p (-b'), Submodule.mem_top, ?_⟩
      have hpia : p (i a) = 0 := (LinearMap.mem_ker).mp (hex ▸ (⟨a, rfl⟩ : i a ∈ LinearMap.range i))
      rw [← map_smul, smul_neg, hb', map_neg, map_sub, hpia, zero_sub, neg_neg]
    · rintro ⟨c, _, hc⟩
      obtain ⟨b', rfl⟩ := hp c
      obtain ⟨a, ha⟩ : b - r • b' ∈ LinearMap.range i :=
        hex.symm ▸ (by change p (b - r • b') = 0; rw [map_sub, map_smul, hc, sub_self])
      refine ⟨Submodule.Quotient.mk a, ?_⟩
      change Submodule.Quotient.mk (i a) = Submodule.Quotient.mk b
      rw [ha, Submodule.Quotient.eq]
      have hre : b - r • b' - b = r • (-b') := by rw [smul_neg]; abel
      rw [hre]; exact Submodule.smul_mem_pointwise_smul (-b') r ⊤ Submodule.mem_top
  have hL1 := Module.length_eq_add_of_exact iK (LinearMap.rangeRestrict pK)
    (fun _ _ h ↦ Subtype.ext (hi (congr_arg Subtype.val h))) (LinearMap.surjective_rangeRestrict pK)
    (LinearMap.exact_iff.mpr (by
      ext x; rw [LinearMap.mem_ker, Subtype.ext_iff]
      change pK x = 0 ↔ x ∈ LinearMap.range iK; rw [← LinearMap.mem_ker, hex1]))
  have hL2 := Module.length_eq_add_of_exact (LinearMap.ker δ).subtype (LinearMap.rangeRestrict δ)
    (Submodule.subtype_injective _) (LinearMap.surjective_rangeRestrict δ)
    (LinearMap.exact_iff.mpr (by ext x; simp))
  have hL3 := Module.length_eq_add_of_exact (LinearMap.ker iBar).subtype
    (LinearMap.rangeRestrict iBar) (Submodule.subtype_injective _)
    (LinearMap.surjective_rangeRestrict iBar) (LinearMap.exact_iff.mpr (by ext x; simp))
  have hL4 := Module.length_eq_add_of_exact (LinearMap.ker pBar).subtype pBar
    (Submodule.subtype_injective _) hpBar (LinearMap.exact_iff.mpr (by ext x; simp))
  rw [← hex2] at hL2; rw [← hex3] at hL3; rw [← hex4] at hL4
  refine ⟨?_, by rw [hL4]; exact add_le_add (hL3 ▸ le_add_self) le_rfl⟩
  rw [hL4, hL2, hL3, hL1]; ac_rfl

/-- **Pseudo-Isomorphism Coinvariant Length Transfer**:
for any pseudo-isomorphism $\psi : M \to_{\Lambda} E$ between finitely generated $\Lambda$-modules
and any $r \in \Lambda$:
1. if multiplication by $r$ is injective on $E$, then
   $\mathrm{length}_{\mathcal{O}}(M / r M) = \mathrm{length}_{\mathcal{O}}(E / r E) +
   \mathrm{length}_{\mathcal{O}}((\ker \psi)[r])$;
2. if $\mathrm{length}_{\mathcal{O}}(M / r M) < \top$, then
   $\mathrm{length}_{\mathcal{O}}(E / r E) < \top$. -/
theorem iwaBase_pseudoIso_length_eq {M E : Type*}
    [AddCommGroup M] [Module 𝒪⟦X⟧ M] [Module 𝒪 M] [IsScalarTower 𝒪 𝒪⟦X⟧ M] [Module.Finite 𝒪⟦X⟧ M]
    [AddCommGroup E] [Module 𝒪⟦X⟧ E] [Module 𝒪 E] [IsScalarTower 𝒪 𝒪⟦X⟧ E] [Module.Finite 𝒪⟦X⟧ E]
    (ψ : M →ₗ[𝒪⟦X⟧] E) (hψ : lamBaseIsPseudoIso (𝒪 := 𝒪) ψ) (r : 𝒪⟦X⟧) :
    (Function.Injective (LinearMap.lsmul 𝒪⟦X⟧ E r) →
      Module.length 𝒪 (iwaBaseModQuot M r) =
        Module.length 𝒪 (iwaBaseModQuot E r) +
          Module.length 𝒪
            (LinearMap.ker ((LinearMap.lsmul 𝒪⟦X⟧ (LinearMap.ker ψ) r).restrictScalars 𝒪))) ∧
      (Module.length 𝒪 (iwaBaseModQuot M r) < ⊤ → Module.length 𝒪 (iwaBaseModQuot E r) < ⊤) := by
  let A := LinearMap.ker ψ
  let I := LinearMap.range ψ
  let Q := E ⧸ I
  have hA_fin : Module.length 𝒪 A < ⊤ :=
    (lamBase_pseudoNull_tfae (𝒪 := 𝒪) (M := A)).2.2.2.1.mp hψ.1
  have hQ_fin : Module.length 𝒪 Q < ⊤ :=
    (lamBase_pseudoNull_tfae (𝒪 := 𝒪) (M := Q)).2.2.2.1.mp hψ.2
  have hS1 := iwaBase_snake_length_exact A.subtype (LinearMap.rangeRestrict ψ)
    (Submodule.subtype_injective _) (LinearMap.surjective_rangeRestrict ψ)
    (by ext x; simp [A]) r
  have hS2 := iwaBase_snake_length_exact I.subtype I.mkQ (Submodule.subtype_injective _)
    (Submodule.mkQ_surjective _) (by ext x; simp [I]) r
  have hQ_eq := iwaBase_length_ker_eq_quot hQ_fin r
  have hA_eq := iwaBase_length_ker_eq_quot hA_fin r
  refine ⟨fun hinjE ↦ ?_, fun hMfin ↦ ?_⟩
  · have hE0 : Module.length 𝒪
        (LinearMap.ker ((LinearMap.lsmul 𝒪⟦X⟧ E r).restrictScalars 𝒪)) = 0 :=
      Module.length_eq_zero_iff.mpr ⟨fun ⟨x, hx⟩ ⟨y, hy⟩ ↦ Subtype.ext
        (hinjE (by change r • x = r • y; rw [show r • x = 0 from hx, show r • y = 0 from hy]))⟩
    have hI0 : Module.length 𝒪
        (LinearMap.ker ((LinearMap.lsmul 𝒪⟦X⟧ I r).restrictScalars 𝒪)) = 0 :=
      Module.length_eq_zero_iff.mpr ⟨fun ⟨⟨x, _⟩, hx⟩ ⟨⟨y, _⟩, hy⟩ ↦ Subtype.ext (Subtype.ext
        (hinjE (by
          change r • x = r • y
          rw [show r • x = 0 from congr_arg Subtype.val hx,
            show r • y = 0 from congr_arg Subtype.val hy])))⟩
    have hIE : Module.length 𝒪 (iwaBaseModQuot I r) = Module.length 𝒪 (iwaBaseModQuot E r) := by
      have h2 := hS2.1; rw [hE0, hI0, add_zero, add_zero, hQ_eq.1] at h2
      exact (WithTop.add_right_cancel hQ_eq.2.ne h2).symm
    have hM0 : Module.length 𝒪 (LinearMap.ker ((LinearMap.lsmul 𝒪⟦X⟧ M r).restrictScalars 𝒪)) =
        Module.length 𝒪 (LinearMap.ker ((LinearMap.lsmul 𝒪⟦X⟧ A r).restrictScalars 𝒪)) := by
      let fK : LinearMap.ker ((LinearMap.lsmul 𝒪⟦X⟧ A r).restrictScalars 𝒪) →ₗ[𝒪]
          LinearMap.ker ((LinearMap.lsmul 𝒪⟦X⟧ M r).restrictScalars 𝒪) :=
        { toFun := fun a ↦ ⟨a.1.1, congr_arg Subtype.val a.2⟩
          map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
      exact (LinearEquiv.ofBijective fK
        ⟨fun _ _ h ↦ Subtype.ext (Subtype.ext (congr_arg (fun z ↦ z.1) h)),
         fun ⟨m, hm⟩ ↦ ⟨⟨⟨m, hinjE (by
            change r • ψ m = r • 0; rw [← map_smul, smul_zero]
            exact (map_zero ψ) ▸ congr_arg ψ hm)⟩, Subtype.ext hm⟩, rfl⟩⟩).length_eq.symm
    have h1 := hS1.1; rw [hI0, add_zero, hM0, hA_eq.1] at h1
    have hMI := WithTop.add_right_cancel hA_eq.2.ne (show
      Module.length 𝒪 (iwaBaseModQuot M r) + Module.length 𝒪 (iwaBaseModQuot A r) =
      (Module.length 𝒪 (iwaBaseModQuot I r) + Module.length 𝒪 (iwaBaseModQuot A r)) +
        Module.length 𝒪 (iwaBaseModQuot A r) by rw [h1]; ac_rfl)
    rw [hMI, hIE, ← hA_eq.1]
  · have hI_le : Module.length 𝒪 (iwaBaseModQuot I r) ≤ Module.length 𝒪 (iwaBaseModQuot M r) := by
      let q : iwaBaseModQuot M r →ₗ[𝒪] iwaBaseModQuot I r :=
        (Submodule.mapQ (r • ⊤) (r • ⊤) (LinearMap.rangeRestrict ψ) (fun x hx ↦ by
          rw [Submodule.mem_smul_pointwise_iff_exists] at hx
          obtain ⟨y, _, rfl⟩ := hx
          rw [Submodule.mem_comap, map_smul]
          exact Submodule.smul_mem_pointwise_smul _ r ⊤ Submodule.mem_top)).restrictScalars 𝒪
      have hq : Function.Surjective q := fun z ↦ by
        obtain ⟨⟨y, hy⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ z
        obtain ⟨x, rfl⟩ := hy
        exact ⟨Submodule.Quotient.mk x, rfl⟩
      exact Module.length_le_of_surjective q hq
    exact lt_of_le_of_lt (hS2.2.trans (add_le_add hI_le le_rfl))
      (WithTop.add_lt_top.mpr ⟨hMfin, hQ_eq.2⟩)

/-! ### 3. Exact Cyclotomic Growth on Elementary $\Lambda$-Modules -/

/-- **Exact Cyclotomic Coinvariant Length on $\varpi$-Primary Elementary Blocks**:
for a prime uniformizer $\ell$ of $\mathcal{O}$ and all $a, n \in \mathbb{N}$,
$\mathrm{length}_{\mathcal{O}}((\Lambda / (\ell^{a})) / \omega_{n}) = a \cdot \ell^{n}$. -/
theorem iwaBase_length_quot_pow_uniformizer_omega {ℓ : ℕ} (hℓ : Nat.Prime ℓ)
    (hℓ_irr : Irreducible (ℓ : 𝒪)) (a n : ℕ) :
    Module.length 𝒪
        (iwaBaseModQuot (𝒪⟦X⟧ ⧸ Ideal.span {PowerSeries.C (ℓ : 𝒪) ^ a}) (iwaBaseOmega 𝒪 ℓ n)) =
      ((a * ℓ ^ n : ℕ) : ℕ∞) := by
  have hω := iwaBase_omegaPoly_distinguished hℓ hℓ_irr n
  let ω := iwaBaseOmega 𝒪 ℓ n
  let cℓ := PowerSeries.C (ℓ : 𝒪) ^ a
  let Q := 𝒪⟦X⟧ ⧸ Ideal.span {ω}
  let b : Module.Basis (Fin (ℓ ^ n)) 𝒪 Q :=
    (weierPrepQuotBasis hω.1).reindex (finCongr hω.2.1)
  let e1 := iwaBaseModQuotQuotSpanEquiv cℓ ω
  let φ : 𝒪⟦X⟧ →ₗ[𝒪] (Fin (ℓ ^ n) → 𝒪 ⧸ Ideal.span {(ℓ : 𝒪) ^ a}) :=
    ((LinearMap.pi fun i ↦ (Ideal.span {(ℓ : 𝒪) ^ a}).mkQ.comp (LinearMap.proj i)).comp
      b.equivFun.toLinearMap).comp ((Ideal.span {ω}).mkQ.restrictScalars 𝒪)
  have hsurj : Function.Surjective φ := fun g ↦ by
    choose c hc using fun i ↦ Ideal.Quotient.mk_surjective (g i)
    obtain ⟨x, hx⟩ := Ideal.Quotient.mk_surjective (b.equivFun.symm c)
    refine ⟨x, funext fun i ↦ ?_⟩
    change Ideal.Quotient.mk (Ideal.span {(ℓ : 𝒪) ^ a})
      (b.equivFun (Ideal.Quotient.mk (Ideal.span {ω}) x) i) = g i
    rw [hx, LinearEquiv.apply_symm_apply, hc i]
  have hker : LinearMap.ker φ = (Ideal.span {cℓ, ω}).restrictScalars 𝒪 := by
    ext x
    rw [LinearMap.mem_ker, funext_iff]
    change (∀ i, Ideal.Quotient.mk (Ideal.span {(ℓ : 𝒪) ^ a})
      (b.equivFun (Ideal.Quotient.mk (Ideal.span {ω}) x) i) = 0) ↔ x ∈ Ideal.span {cℓ, ω}
    simp only [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton, Ideal.mem_span_pair]
    constructor
    · intro h
      choose c hc using h
      obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (b.equivFun.symm c)
      have hq : Ideal.Quotient.mk (Ideal.span {ω}) x =
          ((ℓ : 𝒪) ^ a) • Ideal.Quotient.mk (Ideal.span {ω}) y := b.equivFun.injective (funext
        fun i ↦ by rw [map_smul, Pi.smul_apply, smul_eq_mul, hy, LinearEquiv.apply_symm_apply,
          ← hc i])
      have hsub : Ideal.Quotient.mk (Ideal.span {ω}) (x - y * cℓ) = 0 := by
        rw [← algebraMap_smul 𝒪⟦X⟧ ((ℓ : 𝒪) ^ a)] at hq
        change Ideal.Quotient.mk _ x = Ideal.Quotient.mk _ (PowerSeries.C ((ℓ : 𝒪) ^ a) * y) at hq
        rw [map_sub, hq, map_pow, mul_comm y, sub_self]
      obtain ⟨z, hz⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hsub)
      exact ⟨y, z, by rw [mul_comm z, ← hz]; ring⟩
    · rintro ⟨y, z, rfl⟩ i
      have hq : Ideal.Quotient.mk (Ideal.span {ω}) (y * cℓ + z * ω) =
          ((ℓ : 𝒪) ^ a) • Ideal.Quotient.mk (Ideal.span {ω}) y := by
        rw [← algebraMap_smul 𝒪⟦X⟧ ((ℓ : 𝒪) ^ a)]
        change Ideal.Quotient.mk _ (y * cℓ + z * ω) =
          Ideal.Quotient.mk _ (PowerSeries.C ((ℓ : 𝒪) ^ a) * y)
        rw [← sub_eq_zero, ← map_sub, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
        exact ⟨z, by dsimp only [cℓ]; rw [map_pow]; ring⟩
      exact ⟨b.equivFun (Ideal.Quotient.mk (Ideal.span {ω}) y) i, by
        rw [hq, map_smul, Pi.smul_apply, smul_eq_mul]⟩
  let e2 : (𝒪⟦X⟧ ⧸ Ideal.span {cℓ, ω}) ≃ₗ[𝒪] (Fin (ℓ ^ n) → 𝒪 ⧸ Ideal.span {(ℓ : 𝒪) ^ a}) :=
    (Submodule.quotEquivOfEq ((Ideal.span {cℓ, ω}).restrictScalars 𝒪) (LinearMap.ker φ)
      hker.symm).trans (LinearMap.quotKerEquivOfSurjective φ hsurj)
  rw [(e1.trans e2).length_eq, Module.length_pi_of_fintype]
  have h1 : ∀ _ : Fin (ℓ ^ n),
      Module.length 𝒪 (𝒪 ⧸ Ideal.span {(ℓ : 𝒪) ^ a}) = (a : ℕ∞) := fun _ ↦ by
    rw [weierPrep_length_quotient_span_singleton, AddValuation.map_pow,
      addVal_uniformizer hℓ_irr, nsmul_eq_mul, mul_one]
  rw [Finset.sum_congr rfl fun i _ ↦ h1 i, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_comm, Nat.cast_mul]

/-- **Asymptotic Linear Growth on Distinguished Elementary Blocks**:
let $Q \in \mathcal{O}[T]$ be a distinguished polynomial of degree $d$ and $F = \Lambda / (Q)$.
If $\omega_{n}$ acts injectively on $F$ for every $n \in \mathbb{N}$, then for every $n \ge d + 1$:
1. $\omega_{n+1} F = \ell \cdot \omega_{n} F$, and
2. $\mathrm{length}_{\mathcal{O}}(F / \omega_{n+1} F) =
   \mathrm{length}_{\mathcal{O}}(F / \omega_{n} F) + d$. -/
theorem iwaBase_length_quot_distinguished_omega {ℓ : ℕ} (hℓ : Nat.Prime ℓ)
    (hℓ_irr : Irreducible (ℓ : 𝒪)) {Q : 𝒪[X]} (hQ : Q.IsDistinguishedAt (maximalIdeal 𝒪))
    (hinj : ∀ n : ℕ, Function.Injective
      (LinearMap.lsmul 𝒪⟦X⟧ (𝒪⟦X⟧ ⧸ Ideal.span {(Q : 𝒪⟦X⟧)}) (iwaBaseOmega 𝒪 ℓ n))) :
    let F := 𝒪⟦X⟧ ⧸ Ideal.span {(Q : 𝒪⟦X⟧)}
    (∀ n ≥ Q.natDegree + 1,
      iwaBaseOmega 𝒪 ℓ (n + 1) • (⊤ : Submodule 𝒪⟦X⟧ F) =
        PowerSeries.C (ℓ : 𝒪) • (iwaBaseOmega 𝒪 ℓ n • (⊤ : Submodule 𝒪⟦X⟧ F))) ∧
    (∀ n ≥ Q.natDegree + 1,
      Module.length 𝒪 (iwaBaseModQuot F (iwaBaseOmega 𝒪 ℓ (n + 1))) =
        Module.length 𝒪 (iwaBaseModQuot F (iwaBaseOmega 𝒪 ℓ n)) + (Q.natDegree : ℕ∞)) := by
  intro F
  let d := Q.natDegree
  let b : Module.Basis (Fin d) 𝒪 F := weierPrepQuotBasis hQ
  have hmax_span : maximalIdeal 𝒪 = Ideal.span {(ℓ : 𝒪)} :=
    (irreducible_iff_uniformizer (ℓ : 𝒪)).mp hℓ_irr
  have hdist_sub : ∀ {P : 𝒪[X]}, P.IsDistinguishedAt (maximalIdeal 𝒪) →
      ∃ R : 𝒪[X], P - Polynomial.X ^ P.natDegree = Polynomial.C (ℓ : 𝒪) * R := fun {P} hP ↦ by
    have hexp := weierPrep_isDistinguished_expansion hP
    have hdvd : ∀ k ∈ Finset.range P.natDegree, ∃ c : 𝒪, P.coeff k = (ℓ : 𝒪) * c := fun k hk ↦
      Ideal.mem_span_singleton.mp (hmax_span ▸
        ((weierPrep_isDistinguished_iff P).mp hP).2 k (Finset.mem_range.mp hk))
    choose c hc using fun k (hk : k ∈ Finset.range P.natDegree) ↦ hdvd k hk
    refine ⟨∑ k ∈ (Finset.range P.natDegree).attach,
      Polynomial.C (c k.1 k.2) * Polynomial.X ^ k.1, ?_⟩
    rw [Finset.mul_sum]
    have hsum : ∑ k ∈ Finset.range P.natDegree, Polynomial.C (P.coeff k) * Polynomial.X ^ k =
        ∑ k ∈ (Finset.range P.natDegree).attach,
          Polynomial.C (ℓ : 𝒪) * (Polynomial.C (c k.1 k.2) * Polynomial.X ^ k.1) := by
      rw [← Finset.sum_attach (Finset.range P.natDegree)]
      refine Finset.sum_congr rfl fun k _ ↦ by rw [hc k.1 k.2, map_mul, mul_assoc]
    conv_lhs => arg 1; rw [hexp.1]
    rw [add_sub_cancel_left, hsum]
  have hω_base : ∀ z : F, ∃ y : F, iwaBaseOmega 𝒪 ℓ d • z = (ℓ : 𝒪) • y := by
    have hωd := iwaBase_omegaPoly_distinguished hℓ hℓ_irr d
    obtain ⟨R₁, hR₁⟩ := hdist_sub hωd.1
    obtain ⟨R₂, hR₂⟩ := hdist_sub hQ
    have hle : d ≤ ℓ ^ d :=
      le_trans (Nat.le_of_lt (Nat.lt_two_pow_self (n := d))) (Nat.pow_le_pow_left hℓ.two_le d)
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hle
    have hpoly : iwaBaseOmegaPoly 𝒪 ℓ d =
        Polynomial.X ^ m * Q + Polynomial.C (ℓ : 𝒪) * (R₁ - Polynomial.X ^ m * R₂) := by
      have h1 : iwaBaseOmegaPoly 𝒪 ℓ d = Polynomial.X ^ (ℓ ^ d) + Polynomial.C (ℓ : 𝒪) * R₁ := by
        rw [← hωd.2.1]; exact (eq_add_of_sub_eq hR₁).trans (add_comm _ _)
      have h2 : Polynomial.X ^ d = Q - Polynomial.C (ℓ : 𝒪) * R₂ := by
        have hQeq : Q = Polynomial.C (ℓ : 𝒪) * R₂ + Polynomial.X ^ d := eq_add_of_sub_eq hR₂
        rw [hQeq, add_sub_cancel_left]
      rw [h1, hm, pow_add, mul_comm (Polynomial.X ^ d), h2]; ring
    intro z
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective z
    refine ⟨Ideal.Quotient.mk _ (((R₁ - Polynomial.X ^ m * R₂ : 𝒪[X]) : 𝒪⟦X⟧) * r), ?_⟩
    rw [← algebraMap_smul 𝒪⟦X⟧ (ℓ : 𝒪)]
    change Ideal.Quotient.mk (Ideal.span {(Q : 𝒪⟦X⟧)}) (iwaBaseOmega 𝒪 ℓ d * r) =
      Ideal.Quotient.mk (Ideal.span {(Q : 𝒪⟦X⟧)})
        (PowerSeries.C (ℓ : 𝒪) * (((R₁ - Polynomial.X ^ m * R₂ : 𝒪[X]) : 𝒪⟦X⟧) * r))
    rw [← sub_eq_zero, ← map_sub, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
    have hcoe : iwaBaseOmega 𝒪 ℓ d = ((Polynomial.X ^ m : 𝒪[X]) : 𝒪⟦X⟧) * (Q : 𝒪⟦X⟧) +
        PowerSeries.C (ℓ : 𝒪) * ((R₁ - Polynomial.X ^ m * R₂ : 𝒪[X]) : 𝒪⟦X⟧) := by
      rw [iwaBaseOmega, hpoly, Polynomial.coe_add, Polynomial.coe_mul, Polynomial.coe_mul,
        Polynomial.coe_C]
    refine ⟨((Polynomial.X ^ m : 𝒪[X]) : 𝒪⟦X⟧) * r, ?_⟩
    rw [hcoe]; ring
  have hnu_coe_eq : ∀ n : ℕ, (iwaBaseNuPoly 𝒪 ℓ n : 𝒪⟦X⟧) = PowerSeries.C (ℓ : 𝒪) +
      ∑ k ∈ Finset.Ico 2 (ℓ + 1),
        PowerSeries.C ((ℓ.choose k : ℕ) : 𝒪) * iwaBaseOmega 𝒪 ℓ n ^ (k - 1) := fun n ↦ by
    rw [(iwaBase_omega_succ_and_nu hℓ hℓ_irr n).2.1, Polynomial.coe_add, Polynomial.coe_C]
    congr 1; change Polynomial.coeToPowerSeries.ringHom _ = _; rw [map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    change ((Polynomial.C ((ℓ.choose k : ℕ) : 𝒪) *
      iwaBaseOmegaPoly 𝒪 ℓ n ^ (k - 1) : 𝒪[X]) : 𝒪⟦X⟧) = _
    rw [Polynomial.coe_mul, Polynomial.coe_C, Polynomial.coe_pow]; rfl
  have hω_sq_base : ∀ z : F, ∃ y : F, iwaBaseOmega 𝒪 ℓ (d + 1) • z = ((ℓ : 𝒪) ^ 2) • y := by
    have hsucc := iwaBase_omega_succ_and_nu hℓ hℓ_irr d
    have hnu_step : ∀ z : F, ∃ y : F, (iwaBaseNuPoly 𝒪 ℓ d : 𝒪⟦X⟧) • z = (ℓ : 𝒪) • y := fun z ↦ by
      rw [hnu_coe_eq d, add_smul, Finset.sum_smul]
      have hterm : ∀ k ∈ Finset.Ico 2 (ℓ + 1),
          ∃ y : F, (PowerSeries.C ((ℓ.choose k : ℕ) : 𝒪) * iwaBaseOmega 𝒪 ℓ d ^ (k - 1)) • z =
            (ℓ : 𝒪) • y := fun k hk ↦ by
        have hk2 : 2 ≤ k := (Finset.mem_Ico.mp hk).1
        have hpow : iwaBaseOmega 𝒪 ℓ d ^ (k - 1) =
            iwaBaseOmega 𝒪 ℓ d * iwaBaseOmega 𝒪 ℓ d ^ (k - 2) := by
          rw [← pow_succ', show k - 2 + 1 = k - 1 by omega]
        rw [hpow, mul_left_comm, mul_smul]
        exact hω_base _
      choose yk hyk using fun k (hk : k ∈ Finset.Ico 2 (ℓ + 1)) ↦ hterm k hk
      refine ⟨z + ∑ k ∈ (Finset.Ico 2 (ℓ + 1)).attach, yk k.1 k.2, ?_⟩
      rw [smul_add, Finset.smul_sum, ← Finset.sum_attach (Finset.Ico 2 (ℓ + 1))]
      congr 1
      · exact algebraMap_smul 𝒪⟦X⟧ (ℓ : 𝒪) z
      · exact Finset.sum_congr rfl fun k _ ↦ hyk k.1 k.2
    intro z
    obtain ⟨y₁, hy₁⟩ := hnu_step z
    obtain ⟨y₂, hy₂⟩ := hω_base y₁
    refine ⟨y₂, ?_⟩
    have hfac : iwaBaseOmega 𝒪 ℓ (d + 1) = iwaBaseOmega 𝒪 ℓ d * (iwaBaseNuPoly 𝒪 ℓ d : 𝒪⟦X⟧) := by
      simp only [iwaBaseOmega, hsucc.1, Polynomial.coe_mul]
    rw [hfac, mul_smul, hy₁, ← algebraMap_smul 𝒪⟦X⟧ (ℓ : 𝒪), smul_comm,
      algebraMap_smul 𝒪⟦X⟧ (ℓ : 𝒪), hy₂, sq, mul_smul]
  have hstep : ∀ n : ℕ, (∀ z : F, ∃ y : F, iwaBaseOmega 𝒪 ℓ n • z = ((ℓ : 𝒪) ^ 2) • y) →
      iwaBaseOmega 𝒪 ℓ (n + 1) • (⊤ : Submodule 𝒪⟦X⟧ F) =
        PowerSeries.C (ℓ : 𝒪) • (iwaBaseOmega 𝒪 ℓ n • (⊤ : Submodule 𝒪⟦X⟧ F)) ∧
      (∀ z : F, ∃ y : F, iwaBaseOmega 𝒪 ℓ (n + 1) • z = ((ℓ : 𝒪) ^ 2) • y) := by
    intro n hsq
    have hsucc := iwaBase_omega_succ_and_nu hℓ hℓ_irr n
    let S : 𝒪⟦X⟧ := ∑ k ∈ Finset.Ico 2 (ℓ + 1),
      PowerSeries.C ((ℓ.choose k : ℕ) : 𝒪) * iwaBaseOmega 𝒪 ℓ n ^ (k - 1)
    have hS_sq : ∀ z : F, ∃ y : F, S • z = ((ℓ : 𝒪) ^ 2) • y := fun z ↦ by
      rw [Finset.sum_smul]
      have hterm : ∀ k ∈ Finset.Ico 2 (ℓ + 1),
          ∃ y : F, (PowerSeries.C ((ℓ.choose k : ℕ) : 𝒪) * iwaBaseOmega 𝒪 ℓ n ^ (k - 1)) • z =
            ((ℓ : 𝒪) ^ 2) • y := fun k hk ↦ by
        have hk2 : 2 ≤ k := (Finset.mem_Ico.mp hk).1
        have hpow : iwaBaseOmega 𝒪 ℓ n ^ (k - 1) =
            iwaBaseOmega 𝒪 ℓ n * iwaBaseOmega 𝒪 ℓ n ^ (k - 2) := by
          rw [← pow_succ', show k - 2 + 1 = k - 1 by omega]
        rw [hpow, mul_left_comm, mul_smul]
        exact hsq _
      choose yk hyk using fun k (hk : k ∈ Finset.Ico 2 (ℓ + 1)) ↦ hterm k hk
      refine ⟨∑ k ∈ (Finset.Ico 2 (ℓ + 1)).attach, yk k.1 k.2, ?_⟩
      rw [Finset.smul_sum, ← Finset.sum_attach (Finset.Ico 2 (ℓ + 1))]
      exact Finset.sum_congr rfl fun k _ ↦ hyk k.1 k.2
    choose w hw using fun i : Fin d ↦ hS_sq (b i)
    let g : F →ₗ[𝒪] F := b.constr 𝒪 w
    have hSg : ∀ z : F, S • z = ((ℓ : 𝒪) ^ 2) • g z := fun z ↦ by
      rw [← b.sum_repr z, Finset.smul_sum, map_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have h1 : S • (b.repr z i • b i) = b.repr z i • (S • b i) := by
        rw [← algebraMap_smul 𝒪⟦X⟧ (b.repr z i), smul_comm S, algebraMap_smul 𝒪⟦X⟧]
      rw [h1, hw i, map_smul, smul_comm ((ℓ : 𝒪) ^ 2), Module.Basis.constr_basis]
    let u : F →ₗ[𝒪] F := LinearMap.id + (ℓ : 𝒪) • g
    have hnu_u : ∀ z : F, (iwaBaseNuPoly 𝒪 ℓ n : 𝒪⟦X⟧) • z = (ℓ : 𝒪) • u z := fun z ↦ by
      rw [hnu_coe_eq n, add_smul, hSg z]
      have hCz : PowerSeries.C (ℓ : 𝒪) • z = (ℓ : 𝒪) • z := algebraMap_smul 𝒪⟦X⟧ (ℓ : 𝒪) z
      rw [hCz]; change (ℓ : 𝒪) • z + ((ℓ : 𝒪) ^ 2) • g z = (ℓ : 𝒪) • (z + (ℓ : 𝒪) • g z)
      rw [smul_add, sq, mul_smul]
    have hu_surj : Function.Surjective u := by
      let e := b.equivFun
      let G : Matrix (Fin d) (Fin d) 𝒪 :=
        Matrix.of fun i j ↦ e (g (e.symm (Pi.single j 1))) i
      let M : Matrix (Fin d) (Fin d) 𝒪 := 1 + (ℓ : 𝒪) • G
      have hM_mulVec : ∀ v : Fin d → 𝒪, M.mulVec v = e (u (e.symm v)) := fun v ↦ by
        have hv : v = ∑ j : Fin d, v j • Pi.single j (1 : 𝒪) := funext fun i ↦ by
          simp [Finset.sum_apply, Pi.single_apply]
        have heq : ∀ j : Fin d, M.mulVec (Pi.single j 1) = e (u (e.symm (Pi.single j 1))) :=
          fun j ↦ funext fun i ↦ by
            simp only [Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite, mul_one, mul_zero,
              Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, M, G, Matrix.add_apply,
              Matrix.one_apply, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply, u,
              LinearMap.add_apply, LinearMap.id_apply, LinearMap.smul_apply, map_add, map_smul,
              LinearEquiv.apply_symm_apply, Pi.add_apply, Pi.smul_apply]
        conv_lhs => rw [hv]
        conv_rhs => rw [hv]
        rw [Matrix.mulVec_sum, map_sum, map_sum, map_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Matrix.mulVec_smul, map_smul, map_smul, map_smul, heq j]
      have hdet_unit : IsUnit M.det := by
        rw [← notMem_maximalIdeal, ← not_iff_not.mpr (IsLocalRing.residue_eq_zero_iff _),
          RingHom.map_det (IsLocalRing.residue 𝒪)]
        have hM_res : M.map (IsLocalRing.residue 𝒪) = 1 := by
          ext i j
          simp only [M, Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
            map_add, map_mul, (IsLocalRing.residue_eq_zero_iff _).mpr
              ((IsLocalRing.mem_maximalIdeal _).mpr hℓ_irr.not_isUnit),
            zero_mul, add_zero, Matrix.one_apply]
          split_ifs <;> simp
        change ¬ (M.map (IsLocalRing.residue 𝒪)).det = 0
        rw [hM_res, Matrix.det_one]
        exact one_ne_zero
      obtain ⟨c, hc⟩ := hdet_unit.exists_left_inv
      intro z
      refine ⟨e.symm ((c • M.adjugate).mulVec (e z)), e.injective ?_⟩
      rw [← hM_mulVec, Matrix.mulVec_mulVec, Matrix.mul_smul, Matrix.mul_adjugate,
        smul_smul, hc, one_smul, Matrix.one_mulVec]
    have hfac : iwaBaseOmega 𝒪 ℓ (n + 1) = iwaBaseOmega 𝒪 ℓ n * (iwaBaseNuPoly 𝒪 ℓ n : 𝒪⟦X⟧) := by
      simp only [iwaBaseOmega, hsucc.1, Polynomial.coe_mul]
    have hEq_sub : iwaBaseOmega 𝒪 ℓ (n + 1) • (⊤ : Submodule 𝒪⟦X⟧ F) =
        PowerSeries.C (ℓ : 𝒪) • (iwaBaseOmega 𝒪 ℓ n • (⊤ : Submodule 𝒪⟦X⟧ F)) := by
      ext z
      simp only [Submodule.mem_smul_pointwise_iff_exists, Submodule.mem_top, true_and]
      constructor
      · rintro ⟨x, rfl⟩
        refine ⟨iwaBaseOmega 𝒪 ℓ n • u x, ⟨u x, rfl⟩, ?_⟩
        rw [hfac, mul_smul, hnu_u x, ← algebraMap_smul 𝒪⟦X⟧ (ℓ : 𝒪), smul_comm]; rfl
      · rintro ⟨_, ⟨y, rfl⟩, rfl⟩
        obtain ⟨x, rfl⟩ := hu_surj y
        refine ⟨x, ?_⟩
        rw [hfac, mul_smul, hnu_u x, ← algebraMap_smul 𝒪⟦X⟧ (ℓ : 𝒪), smul_comm]; rfl
    refine ⟨hEq_sub, fun z ↦ ?_⟩
    obtain ⟨y, hy⟩ := hsq (u z)
    refine ⟨(ℓ : 𝒪) • y, ?_⟩
    rw [hfac, mul_smul, hnu_u z, ← algebraMap_smul 𝒪⟦X⟧ (ℓ : 𝒪), smul_comm,
      algebraMap_smul 𝒪⟦X⟧ (ℓ : 𝒪), hy, smul_comm ((ℓ : 𝒪) ^ 2)]
  have hall : ∀ k : ℕ,
      (∀ z : F, ∃ y : F, iwaBaseOmega 𝒪 ℓ (d + 1 + k) • z = ((ℓ : 𝒪) ^ 2) • y) ∧
      iwaBaseOmega 𝒪 ℓ (d + 1 + k + 1) • (⊤ : Submodule 𝒪⟦X⟧ F) =
        PowerSeries.C (ℓ : 𝒪) • (iwaBaseOmega 𝒪 ℓ (d + 1 + k) • (⊤ : Submodule 𝒪⟦X⟧ F)) :=
    fun k ↦ by
      induction k with
      | zero => exact ⟨hω_sq_base, (hstep (d + 1) hω_sq_base).1⟩
      | succ k ih =>
        have hnext := (hstep (d + 1 + k) ih.1).2
        exact ⟨hnext, (hstep (d + 1 + k + 1) hnext).1⟩
  have hsub_eq : ∀ n ≥ d + 1,
      iwaBaseOmega 𝒪 ℓ (n + 1) • (⊤ : Submodule 𝒪⟦X⟧ F) =
        PowerSeries.C (ℓ : 𝒪) • (iwaBaseOmega 𝒪 ℓ n • (⊤ : Submodule 𝒪⟦X⟧ F)) := fun n hn ↦ by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
    exact (hall k).2
  refine ⟨hsub_eq, fun n hn ↦ ?_⟩
  let S₁ : Submodule 𝒪⟦X⟧ F := iwaBaseOmega 𝒪 ℓ n • (⊤ : Submodule 𝒪⟦X⟧ F)
  let S₂ : Submodule 𝒪⟦X⟧ F := iwaBaseOmega 𝒪 ℓ (n + 1) • (⊤ : Submodule 𝒪⟦X⟧ F)
  have hS2_le : S₂ ≤ S₁ := by
    rw [show S₂ = PowerSeries.C (ℓ : 𝒪) • S₁ from hsub_eq n hn]
    intro x hx
    rw [Submodule.mem_smul_pointwise_iff_exists] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    exact S₁.smul_mem _ hy
  let qMap : (F ⧸ S₂) →ₗ[𝒪] (F ⧸ S₁) := (Submodule.factor hS2_le).restrictScalars 𝒪
  have hqSurj : Function.Surjective qMap := Submodule.factor_surjective hS2_le
  have hker_q : LinearMap.ker qMap = (S₁.map S₂.mkQ).restrictScalars 𝒪 := by
    ext z; obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ z
    rw [LinearMap.mem_ker]
    change Submodule.Quotient.mk x = (0 : F ⧸ S₁) ↔ Submodule.Quotient.mk x ∈ S₁.map S₂.mkQ
    rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_map]
    exact ⟨fun hx ↦ ⟨x, hx, rfl⟩, fun ⟨y, hy, hyx⟩ ↦ by
      have hsub : x - y ∈ S₂ := (Submodule.Quotient.eq S₂).mp hyx.symm
      simpa using S₁.add_mem (hS2_le hsub) hy⟩
  let eKer : (S₁.map S₂.mkQ) ≃ₗ[𝒪] (Fin d → 𝒪 ⧸ Ideal.span {(ℓ : 𝒪)}) := by
    let φ : F →ₗ[𝒪] (S₁.map S₂.mkQ) :=
      { toFun := fun x ↦ ⟨S₂.mkQ (iwaBaseOmega 𝒪 ℓ n • x),
          Submodule.mem_map_of_mem (Submodule.smul_mem_pointwise_smul x _ ⊤ Submodule.mem_top)⟩
        map_add' := fun x y ↦ Subtype.ext (by
          change S₂.mkQ (iwaBaseOmega 𝒪 ℓ n • (x + y)) =
            S₂.mkQ (iwaBaseOmega 𝒪 ℓ n • x) + S₂.mkQ (iwaBaseOmega 𝒪 ℓ n • y)
          rw [smul_add, map_add])
        map_smul' := fun c x ↦ Subtype.ext (by
          change S₂.mkQ (iwaBaseOmega 𝒪 ℓ n • (c • x)) = c • S₂.mkQ (iwaBaseOmega 𝒪 ℓ n • x)
          rw [← algebraMap_smul 𝒪⟦X⟧ c, smul_comm, map_smul, algebraMap_smul 𝒪⟦X⟧ c]) }
    have hφ_surj : Function.Surjective φ := fun ⟨z, hz⟩ ↦ by
      obtain ⟨y, hy, rfl⟩ := Submodule.mem_map.mp hz
      rw [Submodule.mem_smul_pointwise_iff_exists] at hy
      obtain ⟨x, _, rfl⟩ := hy
      exact ⟨x, rfl⟩
    have hφ_ker : LinearMap.ker φ = (ℓ : 𝒪) • (⊤ : Submodule 𝒪 F) := by
      ext x
      rw [LinearMap.mem_ker, Subtype.ext_iff]
      change S₂.mkQ (iwaBaseOmega 𝒪 ℓ n • x) = 0 ↔ x ∈ (ℓ : 𝒪) • (⊤ : Submodule 𝒪 F)
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero,
        show S₂ = PowerSeries.C (ℓ : 𝒪) • S₁ from hsub_eq n hn,
        Submodule.mem_smul_pointwise_iff_exists, Submodule.mem_smul_pointwise_iff_exists]
      constructor
      · rintro ⟨w, hw, hw_eq⟩
        rw [Submodule.mem_smul_pointwise_iff_exists] at hw
        obtain ⟨y, _, rfl⟩ := hw
        refine ⟨y, Submodule.mem_top, ?_⟩
        apply hinj n
        change iwaBaseOmega 𝒪 ℓ n • ((ℓ : 𝒪) • y) = iwaBaseOmega 𝒪 ℓ n • x
        rw [← algebraMap_smul 𝒪⟦X⟧ (ℓ : 𝒪), smul_comm]; exact hw_eq
      · rintro ⟨y, _, rfl⟩
        refine ⟨iwaBaseOmega 𝒪 ℓ n • y, Submodule.smul_mem_pointwise_smul y _ ⊤ Submodule.mem_top,
          ?_⟩
        rw [← algebraMap_smul 𝒪⟦X⟧ (ℓ : 𝒪), smul_comm]; rfl
    let ψ : F →ₗ[𝒪] (Fin d → 𝒪 ⧸ Ideal.span {(ℓ : 𝒪)}) :=
      (LinearMap.pi fun i ↦ (Ideal.span {(ℓ : 𝒪)}).mkQ.comp (LinearMap.proj i)).comp
        b.equivFun.toLinearMap
    have hψ_surj : Function.Surjective ψ := fun g ↦ by
      choose c hc using fun i ↦ Ideal.Quotient.mk_surjective (g i)
      refine ⟨b.equivFun.symm c, funext fun i ↦ ?_⟩
      change Ideal.Quotient.mk (Ideal.span {(ℓ : 𝒪)}) (b.equivFun (b.equivFun.symm c) i) = g i
      rw [LinearEquiv.apply_symm_apply, hc i]
    have hψ_ker : LinearMap.ker ψ = (ℓ : 𝒪) • (⊤ : Submodule 𝒪 F) := by
      ext x; rw [LinearMap.mem_ker, funext_iff]
      change (∀ i, Ideal.Quotient.mk (Ideal.span {(ℓ : 𝒪)}) (b.equivFun x i) = 0) ↔ _
      simp only [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton,
        Submodule.mem_smul_pointwise_iff_exists, Submodule.mem_top, true_and]
      constructor
      · intro h; choose c hc using h
        refine ⟨b.equivFun.symm c, b.equivFun.injective (funext fun i ↦ ?_)⟩
        rw [map_smul, Pi.smul_apply, smul_eq_mul, LinearEquiv.apply_symm_apply, ← hc i]
      · rintro ⟨y, rfl⟩ i
        exact ⟨b.equivFun y i, by rw [map_smul, Pi.smul_apply, smul_eq_mul]⟩
    exact ((LinearMap.quotKerEquivOfSurjective φ hφ_surj).symm.trans
      (Submodule.quotEquivOfEq _ _ (hφ_ker.trans hψ_ker.symm))).trans
      (LinearMap.quotKerEquivOfSurjective ψ hψ_surj)
  have hL := Module.length_eq_add_of_exact (LinearMap.ker qMap).subtype qMap
    (Submodule.subtype_injective _) hqSurj (LinearMap.exact_iff.mpr (by ext x; simp))
  have hKlen : Module.length 𝒪 (LinearMap.ker qMap) = (d : ℕ∞) := by
    have h1 : Module.length 𝒪 (LinearMap.ker qMap) = Module.length 𝒪 (S₁.map S₂.mkQ) := by
      rw [hker_q]; rfl
    rw [h1, eKer.length_eq, Module.length_pi_of_fintype]
    have h2 : ∀ _ : Fin d, Module.length 𝒪 (𝒪 ⧸ Ideal.span {(ℓ : 𝒪)}) = 1 := fun _ ↦ by
      rw [weierPrep_length_quotient_span_singleton, addVal_uniformizer hℓ_irr]
    rw [Finset.sum_congr rfl fun i _ ↦ h2 i, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one]
  rw [hL, hKlen, add_comm]

omit [IsDiscreteValuationRing 𝒪] [IsAdicComplete (maximalIdeal 𝒪) 𝒪] in
/-- For a prime $\pi \in \Lambda$ and $r \in \Lambda$ not divisible by $\pi$, multiplication by
$r$ is injective on $\Lambda / (\pi^{k})$ for every $k \in \mathbb{N}$. -/
theorem iwaBase_inj_of_prime_not_dvd {π r : 𝒪⟦X⟧} (hπ : Prime π) (hndvd : ¬ (π ∣ r)) (k : ℕ) :
    Function.Injective (LinearMap.lsmul 𝒪⟦X⟧ (𝒪⟦X⟧ ⧸ Ideal.span {π ^ k}) r) := by
  have hcop : ∀ (d : ℕ) (x : 𝒪⟦X⟧), π ^ d ∣ r * x → π ^ d ∣ x := fun d ↦ by
    induction d with
    | zero => intro _ _; exact one_dvd _
    | succ d ih =>
      intro x hrx
      have h1 : π ∣ r * x := (dvd_pow_self π (Nat.succ_ne_zero d)).trans hrx
      rcases hπ.dvd_or_dvd h1 with hπr | ⟨x', rfl⟩
      · exact absurd hπr hndvd
      · rw [pow_succ', mul_left_comm] at hrx
        obtain ⟨q, hq⟩ := ih x' ((mul_dvd_mul_iff_left hπ.ne_zero).mp hrx)
        exact ⟨q, by rw [pow_succ', mul_assoc, ← hq]⟩
  rw [injective_iff_map_eq_zero]
  intro q hq
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective q
  change Ideal.Quotient.mk _ (r * x) = 0 at hq
  rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at hq ⊢
  exact hcop k x hq

/-- If a distinguished polynomial $P$ of positive degree has finite coinvariant quotient
$\mathrm{length}_{\mathcal{O}}((\Lambda / (P^{f})) / r) < \top$ ($f \ge 1$), then $P \nmid r$ in
$\Lambda$. -/
theorem iwaBase_not_dvd_of_finite_quot {P : 𝒪[X]} (hP : P.IsDistinguishedAt (maximalIdeal 𝒪))
    (hPpos : 0 < P.natDegree) {f : ℕ} (hf : 1 ≤ f) {r : 𝒪⟦X⟧}
    (hfin : Module.length 𝒪 (iwaBaseModQuot (𝒪⟦X⟧ ⧸ Ideal.span {(P : 𝒪⟦X⟧) ^ f}) r) < ⊤) :
    ¬ ((P : 𝒪⟦X⟧) ∣ r) := by
  intro hdvd
  have hle : Ideal.span {(P : 𝒪⟦X⟧) ^ f, r} ≤ Ideal.span {(P : 𝒪⟦X⟧)} := by
    rw [Ideal.span_le]
    rintro x (rfl | rfl)
    · exact Ideal.mem_span_singleton.mpr (dvd_pow_self _ (by omega))
    · exact Ideal.mem_span_singleton.mpr hdvd
  let b : Module.Basis (Fin P.natDegree) 𝒪 (𝒪⟦X⟧ ⧸ Ideal.span {(P : 𝒪⟦X⟧)}) :=
    weierPrepQuotBasis hP
  let proj : (𝒪⟦X⟧ ⧸ Ideal.span {(P : 𝒪⟦X⟧) ^ f, r}) →ₗ[𝒪] 𝒪 :=
    { toFun := fun q ↦ b.equivFun (Submodule.factor hle q) ⟨0, hPpos⟩
      map_add' := fun _ _ ↦ by rw [map_add, map_add, Pi.add_apply]
      map_smul' := fun c _ ↦ by
        rw [RingHom.id_apply, ← algebraMap_smul 𝒪⟦X⟧ c, map_smul (Submodule.factor hle),
          algebraMap_smul 𝒪⟦X⟧ c, map_smul, Pi.smul_apply] }
  have hsurj : Function.Surjective proj := fun a ↦ by
    obtain ⟨q, hq⟩ := Submodule.factor_surjective hle (b.equivFun.symm (Pi.single ⟨0, hPpos⟩ a))
    refine ⟨q, ?_⟩
    change b.equivFun ((Submodule.factor hle) q) ⟨0, hPpos⟩ = a
    rw [hq, LinearEquiv.apply_symm_apply, Pi.single_eq_same]
  have htop : Module.length 𝒪 (𝒪⟦X⟧ ⧸ Ideal.span {(P : 𝒪⟦X⟧) ^ f, r}) = ⊤ := by
    have hO : Module.length 𝒪 𝒪 = ⊤ := by
      have e0 : 𝒪 ≃ₗ[𝒪] (𝒪 ⧸ Ideal.span {(0 : 𝒪)}) :=
        (Submodule.quotEquivOfEqBot ⊥ rfl).symm.trans
          (Submodule.quotEquivOfEq ⊥ (Ideal.span {(0 : 𝒪)}) Ideal.span_singleton_zero.symm)
      rw [e0.length_eq, weierPrep_length_quotient_span_singleton, addVal_zero]
    exact top_unique (hO ▸ Module.length_le_of_surjective proj hsurj)
  rw [(iwaBaseModQuotQuotSpanEquiv ((P : 𝒪⟦X⟧) ^ f) r).length_eq, htop] at hfin
  exact lt_irrefl ⊤ hfin

end CyclotomicBase

end

end PaperLib.NumberTheory.Automorphic.SiegelThreefold
