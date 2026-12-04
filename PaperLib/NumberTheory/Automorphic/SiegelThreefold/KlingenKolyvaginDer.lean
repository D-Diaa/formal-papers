/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Algebra.MonoidAlgebra.Lift
public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Data.ENat.Basic
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.ZMod.Basic
public import PaperLib.NumberTheory.Automorphic.SiegelThreefold.KlingenNormCompat

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.GCD
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Ring

/-!
# Kolyvagin Derivative Operators and Finite–Singular Local Comparison

Formalizes the group-ring algebra of Kolyvagin derivative operators, Rubin's inductive
Galois-invariance theorem for derived Euler-system classes modulo $\ell^n$, the local
finite–singular comparison isomorphism $\varphi_q^{\mathrm{fs}} : H^1_f \to H^1_s$ at tame primes
$q \equiv 1 \pmod{\ell^n}$, and order-of-vanishing descent, proved strictly from standard Lean
axioms:

1. **Kolyvagin Derivative Operators in $\mathbb{Z}[G]$**:
   defines $N_q = \sum_{i=0}^{d_q - 1} [\sigma_q^i]$ (`kolyDerNormElem`),
   $D_q = \sum_{i=0}^{d_q - 1} i [\sigma_q^i]$ (`kolyDerDerivElem`), and squarefree tame product
   operators $D_r = \prod_{q \mid r} D_q$ (`kolyDerProdDerivElem`), together with the canonical
   base-change homomorphism $\mathbb{Z}[G] \to R[G]$ (`kolyDerCastAlg`) and multiplicative
   coprime splitting.
2. **Exact Group-Ring Telescoping and Galois-Invariance of $\kappa(r) = D_r(c(r)) \bmod \ell^n$**:
   proves the exact integral telescoping identities
   $([\sigma_q] - 1) D_q = d_q - N_q = D_q ([\sigma_q] - 1)$, arbitrary-power telescoping
   $([\sigma_q^k] - 1) D_q = d_q N_{\sigma_q}(k) - k N_{\sigma_q}(d_q)$, generator-change scaling
   under $\sigma_q \mapsto \sigma_q^u$ ($\gcd(u, d_q) = 1$), and Rubin's inductive theorem that
   $\kappa(r) = D_r(c(r))$ is fixed by $\mathrm{Gal}(K(r)/K)$ modulo $\ell^n$ whenever
   $\ell^n \mid d_q$ and $P_q(1) = 0$ in $R$.
3. **Finite–Singular Comparison Map $\varphi_q^{\mathrm{fs}}$ and Order-of-Vanishing Descent**:
   constructs the quotient Euler polynomial $Q_q(X) = (P_q(X) - P_q(1)) / (X - 1)$
   (`kolyDerQuotEulerPoly`), the finite–singular comparison map
   $\varphi_q^{\mathrm{fs}} : H^1_f \to H^1_s$ (`kolyDerFiniteSingularMap`), bijectivity criteria
   (including the cyclotomic specialization), exact $\mathbb{N}_\infty$-valued $\ell$-order
   (`kolyDerOrdEll`) and divisibility index (`kolyDerDivIndex`), single-step finite–singular
   order comparison, and telescoping chain descent terminating at a primitive class.
4. **Zero-Hypothesis Ground Realizations ($\ell = 11$, $\mathbb{Z}/11\mathbb{Z}$ and
   $\mathbb{Z}/121\mathbb{Z}$) and Sharpness Suite**:
   verifies exact integral telescoping on $\mathbb{Z}/11\mathbb{Z}$ and
   $\mathbb{Z}/121\mathbb{Z}$, tame primes $727, 1453 \equiv 1 \pmod{121}$, explicit Galois
   invariance, finite–singular bijectivity, and order-of-vanishing descent, together with sharp
   counterexamples when $\ell \nmid d_q$, $P_q(1) \ne 0$, or $Q_q(1)$ is a non-unit.

## References

* V. A. Kolyvagin, *Euler systems*, in *The Grothendieck Festschrift*, Vol. II, Progr. Math.
  **87**, Birkhäuser, 1990, pp. 435–483.
* B. Mazur and K. Rubin, *Kolyvagin systems*, Mem. Amer. Math. Soc. **168** (2004), no. 799,
  §§1.2, 3.2.
* K. Rubin, *Euler Systems*, Ann. of Math. Stud. **147**, Princeton Univ. Press, 2000, Chapter IV,
  §§4.4–4.5.
-/

public section

noncomputable section

open Polynomial Submodule
open scoped BigOperators Polynomial

namespace PaperLib.NumberTheory.Automorphic.SiegelThreefold

/-! ### 1. Kolyvagin Derivative Operators $D_q$ and $D_r$ in $\mathbb{Z}[G]$ -/

section DerivativeOperators

/-- Cyclic group-ring norm element $N_\sigma(d) = \sum_{i=0}^{d-1} [\sigma^i] \in
\mathbb{Z}[G]$. -/
@[expose]
def kolyDerNormElem {G : Type*} [CommGroup G] (σ : G) (d : ℕ) : MonoidAlgebra ℤ G :=
  ∑ i ∈ Finset.range d, MonoidAlgebra.single (σ ^ i) (1 : ℤ)

/-- Cyclic Kolyvagin derivative element $D_\sigma(d) = \sum_{i=0}^{d-1} i [\sigma^i] \in
\mathbb{Z}[G]$. -/
@[expose]
def kolyDerDerivElem {G : Type*} [CommGroup G] (σ : G) (d : ℕ) : MonoidAlgebra ℤ G :=
  ∑ i ∈ Finset.range d, MonoidAlgebra.single (σ ^ i) (i : ℤ)

/-- Squarefree product Kolyvagin derivative operator
$D_r = \prod_{q \mid r} D_{\sigma_q}(d_q) \in \mathbb{Z}[G]$. -/
@[expose]
def kolyDerProdDerivElem {G : Type*} [CommGroup G]
    (σ : ℕ → G) (deg : ℕ → ℕ) (r : ℕ) : MonoidAlgebra ℤ G :=
  ∏ q ∈ r.primeFactors, kolyDerDerivElem (σ q) (deg q)

/-- Canonical base-change ring homomorphism $\mathbb{Z}[G] \to R[G]$ sending
$\sum a_g [g] \mapsto \sum (a_g : R) [g]$. -/
@[expose]
def kolyDerCastAlg {R G : Type*} [CommRing R] [CommGroup G] :
    MonoidAlgebra ℤ G →+* MonoidAlgebra R G :=
  MonoidAlgebra.liftNCRingHom
    ((algebraMap R (MonoidAlgebra R G)).comp (Int.castRingHom R))
    (MonoidAlgebra.of R G) (fun _ _ ↦ Commute.all _ _)

/-- The degree-$0$ cyclic norm element vanishes. -/
@[simp]
theorem kolyDer_normElem_zero {G : Type*} [CommGroup G] (σ : G) :
    kolyDerNormElem σ 0 = 0 := by
  simp [kolyDerNormElem]

/-- The degree-$0$ Kolyvagin derivative element vanishes. -/
@[simp]
theorem kolyDer_derivElem_zero {G : Type*} [CommGroup G] (σ : G) :
    kolyDerDerivElem σ 0 = 0 := by
  simp [kolyDerDerivElem]

/-- The degree-$1$ Kolyvagin derivative element vanishes. -/
@[simp]
theorem kolyDer_derivElem_one {G : Type*} [CommGroup G] (σ : G) :
    kolyDerDerivElem σ 1 = 0 := by
  simp [kolyDerDerivElem]

/-- The product Kolyvagin derivative over conductor $1$ is $1 \in \mathbb{Z}[G]$. -/
@[simp]
theorem kolyDer_prodDerivElem_one {G : Type*} [CommGroup G] (σ : ℕ → G) (deg : ℕ → ℕ) :
    kolyDerProdDerivElem σ deg 1 = 1 := by
  simp [kolyDerProdDerivElem]

/-- Base-change of a basis element $[g] \cdot a \in \mathbb{Z}[G]$ to $R[G]$. -/
@[simp]
theorem kolyDer_castAlg_single {R G : Type*} [CommRing R] [CommGroup G] (g : G) (a : ℤ) :
    kolyDerCastAlg (R := R) (MonoidAlgebra.single g a) = MonoidAlgebra.single g (a : R) := by
  rw [kolyDerCastAlg, MonoidAlgebra.liftNCRingHom_single, RingHom.comp_apply, eq_intCast,
    MonoidAlgebra.of_apply, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
    MonoidAlgebra.smul_single, smul_eq_mul, mul_one]

/-- **Functoriality of Squarefree Product Kolyvagin Derivative Operators**:
1. For every prime $q$, $D_q = \mathrm{kolyDer\_derivElem}(\sigma_q, d_q)$.
2. For coprime nonzero $r_1, r_2$, $D_{r_1 r_2} = D_{r_1} D_{r_2}$.
3. For a tame conductor $r$ and tame prime $q \nmid r$, $D_{r q} = D_r D_q = D_q D_r$.
4. Base-change $\mathbb{Z}[G] \to R[G]$ maps $N_\sigma(d)$ and $D_\sigma(d)$ coefficientwise. -/
theorem kolyDer_prodDerivElem_api {R G : Type*} [CommRing R] [CommGroup G]
    (σ : ℕ → G) (deg : ℕ → ℕ) :
    (∀ q, q.Prime → kolyDerProdDerivElem σ deg q = kolyDerDerivElem (σ q) (deg q)) ∧
      (∀ r₁ r₂, r₁ ≠ 0 → r₂ ≠ 0 → Nat.Coprime r₁ r₂ →
        kolyDerProdDerivElem σ deg (r₁ * r₂) =
          kolyDerProdDerivElem σ deg r₁ * kolyDerProdDerivElem σ deg r₂) ∧
      (∀ M N ℓ n r q, normCompIsTameConductor M N ℓ n r → normCompIsTamePrime M N ℓ n q →
        ¬ q ∣ r →
        kolyDerProdDerivElem σ deg (r * q) =
          kolyDerProdDerivElem σ deg r * kolyDerDerivElem (σ q) (deg q) ∧
        kolyDerProdDerivElem σ deg (r * q) =
          kolyDerDerivElem (σ q) (deg q) * kolyDerProdDerivElem σ deg r) ∧
      (∀ (g : G) (d : ℕ),
        kolyDerCastAlg (R := R) (kolyDerNormElem g d) =
          ∑ i ∈ Finset.range d, MonoidAlgebra.single (g ^ i) (1 : R) ∧
        kolyDerCastAlg (R := R) (kolyDerDerivElem g d) =
          ∑ i ∈ Finset.range d, MonoidAlgebra.single (g ^ i) (i : R)) := by
  have hcop : ∀ r₁ r₂, r₁ ≠ 0 → r₂ ≠ 0 → Nat.Coprime r₁ r₂ →
      kolyDerProdDerivElem σ deg (r₁ * r₂) =
        kolyDerProdDerivElem σ deg r₁ * kolyDerProdDerivElem σ deg r₂ := by
    intro r₁ r₂ hr₁ hr₂ hcr
    have hdisj : Disjoint r₁.primeFactors r₂.primeFactors := by
      rw [Finset.disjoint_left]
      intro p hp₁ hp₂
      have hp : p.Prime := Nat.prime_of_mem_primeFactors hp₁
      have h1 : p ∣ Nat.gcd r₁ r₂ :=
        Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hp₁) (Nat.dvd_of_mem_primeFactors hp₂)
      rw [hcr.gcd_eq_one] at h1
      exact hp.not_dvd_one h1
    simp only [kolyDerProdDerivElem, Nat.primeFactors_mul hr₁ hr₂, Finset.prod_union hdisj]
  refine ⟨fun q hq ↦ by simp [kolyDerProdDerivElem, hq.primeFactors], hcop, ?_, ?_⟩
  · intro M N ℓ n r q hr hq hnd
    have hcr : Nat.Coprime r q := (hq.1.coprime_iff_not_dvd.mpr hnd).symm
    have h1 := hcop r q hr.2.1 hq.1.ne_zero hcr
    rw [show kolyDerProdDerivElem σ deg q = kolyDerDerivElem (σ q) (deg q) by
      simp [kolyDerProdDerivElem, hq.1.primeFactors]] at h1
    exact ⟨h1, h1.trans (mul_comm _ _)⟩
  · intro g d
    refine ⟨?_, ?_⟩
    · simp only [kolyDerNormElem, map_sum, kolyDer_castAlg_single, Int.cast_one]
    · simp only [kolyDerDerivElem, map_sum, kolyDer_castAlg_single, Int.cast_natCast]

end DerivativeOperators

/-! ### 2. Exact Telescoping Identities and Galois-Invariance of $\kappa(r) \bmod \ell^n$ -/

section TelescopingAndGaloisInvariance

private lemma kolyDer_single_sub_one_mul_norm {G : Type*} [CommGroup G] (σ : G) (k : ℕ) :
    (MonoidAlgebra.single σ (1 : ℤ) - 1) * kolyDerNormElem σ k =
      MonoidAlgebra.single (σ ^ k) (1 : ℤ) - 1 := by
  induction k with
  | zero => simp [kolyDerNormElem, MonoidAlgebra.one_def]
  | succ k ih =>
    rw [kolyDerNormElem, Finset.sum_range_succ, mul_add]
    change (MonoidAlgebra.single σ (1 : ℤ) - 1) * kolyDerNormElem σ k +
      (MonoidAlgebra.single σ (1 : ℤ) - 1) * MonoidAlgebra.single (σ ^ k) (1 : ℤ) = _
    rw [ih, sub_mul, one_mul, MonoidAlgebra.single_mul_single, one_mul, ← pow_succ']
    abel

private lemma kolyDer_norm_mul_single_pow {G : Type*} [CommGroup G] (σ : G) (d : ℕ)
    (hσ : σ ^ d = 1) (k : ℕ) :
    MonoidAlgebra.single (σ ^ k) (1 : ℤ) * kolyDerNormElem σ d = kolyDerNormElem σ d := by
  have h1 : MonoidAlgebra.single σ (1 : ℤ) * kolyDerNormElem σ d = kolyDerNormElem σ d := by
    have hsub := kolyDer_single_sub_one_mul_norm σ d
    rw [hσ, ← MonoidAlgebra.one_def, sub_self, sub_mul, one_mul] at hsub
    exact sub_eq_zero.mp hsub
  induction k with
  | zero => rw [pow_zero, ← MonoidAlgebra.one_def, one_mul]
  | succ k ih =>
    rw [pow_succ', ← one_mul (1 : ℤ), ← MonoidAlgebra.single_mul_single, mul_assoc, ih, h1]

private lemma kolyDer_norm_mul_norm {G : Type*} [CommGroup G] (σ : G) (d k : ℕ)
    (hσ : σ ^ d = 1) :
    kolyDerNormElem σ k * kolyDerNormElem σ d = (k : ℤ) • kolyDerNormElem σ d := by
  simp only [kolyDerNormElem, Finset.sum_mul]
  have hterm : ∀ i ∈ Finset.range k,
      MonoidAlgebra.single (σ ^ i) (1 : ℤ) *
        (∑ j ∈ Finset.range d, MonoidAlgebra.single (σ ^ j) (1 : ℤ)) =
      kolyDerNormElem σ d := fun i _ ↦ kolyDer_norm_mul_single_pow σ d hσ i
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, natCast_zsmul]
  rfl

private lemma kolyDer_base_telescoping {G : Type*} [CommGroup G] (σ : G) (d : ℕ)
    (hσ : σ ^ d = 1) :
    (MonoidAlgebra.single σ (1 : ℤ) - 1) * kolyDerDerivElem σ d =
      (d : ℤ) • (1 : MonoidAlgebra ℤ G) - kolyDerNormElem σ d := by
  cases d with
  | zero => simp
  | succ m =>
    rw [sub_mul, one_mul]
    simp only [kolyDerDerivElem, kolyDerNormElem]
    rw [Finset.mul_sum]
    have hL : (∑ i ∈ Finset.range (m + 1),
        MonoidAlgebra.single σ (1 : ℤ) * MonoidAlgebra.single (σ ^ i) (i : ℤ)) =
        (∑ i ∈ Finset.range m, MonoidAlgebra.single (σ ^ (i + 1)) (i : ℤ)) +
          MonoidAlgebra.single (1 : G) (m : ℤ) := by
      rw [Finset.sum_range_succ]
      congr 1
      · refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [MonoidAlgebra.single_mul_single, one_mul, ← pow_succ']
      · rw [MonoidAlgebra.single_mul_single, one_mul, ← pow_succ', hσ]
    have hR : (∑ i ∈ Finset.range (m + 1), MonoidAlgebra.single (σ ^ i) (i : ℤ)) =
        ∑ i ∈ Finset.range m, MonoidAlgebra.single (σ ^ (i + 1)) ((i : ℤ) + 1) := by
      rw [Finset.sum_range_succ']
      simp only [Nat.cast_zero, MonoidAlgebra.single_zero, add_zero]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [Nat.cast_succ]
    have hN : (∑ i ∈ Finset.range (m + 1), MonoidAlgebra.single (σ ^ i) (1 : ℤ)) =
        (∑ i ∈ Finset.range m, MonoidAlgebra.single (σ ^ (i + 1)) (1 : ℤ)) +
          MonoidAlgebra.single (1 : G) (1 : ℤ) := by
      rw [Finset.sum_range_succ', pow_zero]
    have hdiff :
        (∑ i ∈ Finset.range m, MonoidAlgebra.single (σ ^ (i + 1)) (i : ℤ)) -
          (∑ i ∈ Finset.range m, MonoidAlgebra.single (σ ^ (i + 1)) ((i : ℤ) + 1)) =
        -(∑ i ∈ Finset.range m, MonoidAlgebra.single (σ ^ (i + 1)) (1 : ℤ)) := by
      rw [← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← MonoidAlgebra.single_neg, ← MonoidAlgebra.single_sub]
      congr 1
      ring
    have hone_smul : ((m + 1 : ℕ) : ℤ) • (1 : MonoidAlgebra ℤ G) =
        MonoidAlgebra.single (1 : G) (m : ℤ) + MonoidAlgebra.single (1 : G) (1 : ℤ) := by
      rw [MonoidAlgebra.one_def, MonoidAlgebra.smul_single, smul_eq_mul, mul_one, Nat.cast_succ,
        MonoidAlgebra.single_add]
    rw [hL, hR, hN, hone_smul]
    calc (∑ i ∈ Finset.range m, MonoidAlgebra.single (σ ^ (i + 1)) (i : ℤ)) +
            MonoidAlgebra.single (1 : G) (m : ℤ) -
            (∑ i ∈ Finset.range m, MonoidAlgebra.single (σ ^ (i + 1)) ((i : ℤ) + 1))
        = ((∑ i ∈ Finset.range m, MonoidAlgebra.single (σ ^ (i + 1)) (i : ℤ)) -
            (∑ i ∈ Finset.range m, MonoidAlgebra.single (σ ^ (i + 1)) ((i : ℤ) + 1))) +
            MonoidAlgebra.single (1 : G) (m : ℤ) := by abel
      _ = -(∑ i ∈ Finset.range m, MonoidAlgebra.single (σ ^ (i + 1)) (1 : ℤ)) +
            MonoidAlgebra.single (1 : G) (m : ℤ) := by rw [hdiff]
      _ = MonoidAlgebra.single (1 : G) (m : ℤ) + MonoidAlgebra.single (1 : G) (1 : ℤ) -
            ((∑ i ∈ Finset.range m, MonoidAlgebra.single (σ ^ (i + 1)) (1 : ℤ)) +
              MonoidAlgebra.single (1 : G) (1 : ℤ)) := by abel

private lemma kolyDer_norm_change_gen {G : Type*} [CommGroup G] {σ : G} {d u : ℕ}
    (hσ : σ ^ d = 1) (hud : Nat.Coprime u d) :
    kolyDerNormElem (σ ^ u) d = kolyDerNormElem σ d := by
  cases d with
  | zero => simp
  | succ m =>
    let _ : NeZero (m + 1) := ⟨Nat.succ_ne_zero m⟩
    have hpow_mod : ∀ n : ℕ, σ ^ n = σ ^ (n % (m + 1)) := fun n ↦ by
      have hdiv := (Nat.div_add_mod n (m + 1)).symm
      conv_lhs => rw [hdiv]
      rw [pow_add, pow_mul, hσ, one_pow, one_mul]
    let f : ℕ → ℕ := fun i ↦ (u * i) % (m + 1)
    have hbij : Set.BijOn f (↑(Finset.range (m + 1))) (↑(Finset.range (m + 1))) := by
      refine ⟨fun i _ ↦ Finset.mem_coe.mpr (Finset.mem_range.mpr (Nat.mod_lt _ (Nat.succ_pos m))),
        ?_, ?_⟩
      · intro i hi j hj hij
        have hi' : i < m + 1 := Finset.mem_range.mp (Finset.mem_coe.mp hi)
        have hj' : j < m + 1 := Finset.mem_range.mp (Finset.mem_coe.mp hj)
        have hmod : u * i ≡ u * j [MOD m + 1] := hij
        have hmod' : i ≡ j [MOD m + 1] := Nat.ModEq.cancel_left_of_coprime hud.symm hmod
        rw [Nat.ModEq, Nat.mod_eq_of_lt hi', Nat.mod_eq_of_lt hj'] at hmod'
        exact hmod'
      · intro j hj
        have hj' : j < m + 1 := Finset.mem_range.mp (Finset.mem_coe.mp hj)
        let uInv : ℕ := ((u : ZMod (m + 1))⁻¹ * (j : ZMod (m + 1))).val
        have hu_unit : IsUnit (u : ZMod (m + 1)) :=
          (ZMod.isUnit_iff_coprime u (m + 1)).mpr hud
        refine ⟨uInv, Finset.mem_coe.mpr (Finset.mem_range.mpr (ZMod.val_lt _)), ?_⟩
        have hz : ((u * uInv : ℕ) : ZMod (m + 1)) = (j : ZMod (m + 1)) := by
          rw [Nat.cast_mul, ZMod.natCast_zmod_val, ← mul_assoc,
            ZMod.mul_inv_of_unit _ hu_unit, one_mul]
        have hmod : u * uInv ≡ j [MOD m + 1] := (ZMod.natCast_eq_natCast_iff _ _ _).mp hz
        rw [Nat.ModEq, Nat.mod_eq_of_lt hj'] at hmod
        exact hmod
    simp only [kolyDerNormElem]
    calc ∑ i ∈ Finset.range (m + 1), MonoidAlgebra.single ((σ ^ u) ^ i) (1 : ℤ)
        = ∑ i ∈ Finset.range (m + 1), MonoidAlgebra.single (σ ^ f i) (1 : ℤ) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [← pow_mul, hpow_mod (u * i)]
      _ = ∑ j ∈ Finset.range (m + 1), MonoidAlgebra.single (σ ^ j) (1 : ℤ) :=
          Finset.sum_bij (fun i _ ↦ f i)
            (fun i hi ↦ hbij.mapsTo hi)
            (fun i₁ hi₁ i₂ hi₂ h ↦ hbij.injOn hi₁ hi₂ h)
            (fun j hj ↦ by
              obtain ⟨i, hi, hfi⟩ := hbij.surjOn hj
              exact ⟨i, hi, hfi⟩)
            (fun _ _ ↦ rfl)

/-- **Exact Integral Telescoping, Power-Telescoping, and Generator-Change Identities in
$\mathbb{Z}[G]$**:
for any cyclic element $\sigma \in G$ with $\sigma^d = 1$:
1. $([\sigma] - 1) D_\sigma(d) = d \cdot 1 - N_\sigma(d)$ and
   $D_\sigma(d) ([\sigma] - 1) = d \cdot 1 - N_\sigma(d)$;
2. for every $k \in \mathbb{N}$,
   $([\sigma^k] - 1) D_\sigma(d) = d \cdot N_\sigma(k) - k \cdot N_\sigma(d)$;
3. $N_\sigma(d)^2 = d \cdot N_\sigma(d)$ and $[\sigma^k] N_\sigma(d) = N_\sigma(d)$;
4. for any coprime generator change $\tau = \sigma^u$ ($\gcd(u, d) = 1$),
   $N_\tau(d) = N_\sigma(d)$ and
   $([\tau] - 1) (u \cdot D_\tau(d) - D_\sigma(d)) = d \cdot (u \cdot 1 - N_\sigma(u))$. -/
theorem kolyDer_telescoping_identity {G : Type*} [CommGroup G] (σ : G) (d : ℕ)
    (hσ : σ ^ d = 1) :
    (MonoidAlgebra.single σ (1 : ℤ) - 1) * kolyDerDerivElem σ d =
        (d : ℤ) • (1 : MonoidAlgebra ℤ G) - kolyDerNormElem σ d ∧
      kolyDerDerivElem σ d * (MonoidAlgebra.single σ (1 : ℤ) - 1) =
        (d : ℤ) • (1 : MonoidAlgebra ℤ G) - kolyDerNormElem σ d ∧
      (∀ k : ℕ, (MonoidAlgebra.single (σ ^ k) (1 : ℤ) - 1) * kolyDerDerivElem σ d =
        (d : ℤ) • kolyDerNormElem σ k - (k : ℤ) • kolyDerNormElem σ d) ∧
      (kolyDerNormElem σ d * kolyDerNormElem σ d = (d : ℤ) • kolyDerNormElem σ d ∧
        ∀ k : ℕ, MonoidAlgebra.single (σ ^ k) (1 : ℤ) * kolyDerNormElem σ d =
          kolyDerNormElem σ d) ∧
      (∀ u : ℕ, Nat.Coprime u d →
        kolyDerNormElem (σ ^ u) d = kolyDerNormElem σ d ∧
          (MonoidAlgebra.single (σ ^ u) (1 : ℤ) - 1) *
              ((u : ℤ) • kolyDerDerivElem (σ ^ u) d - kolyDerDerivElem σ d) =
            (d : ℤ) • ((u : ℤ) • (1 : MonoidAlgebra ℤ G) - kolyDerNormElem σ u)) := by
  have htel := kolyDer_base_telescoping σ d hσ
  have hpow : ∀ k : ℕ, (MonoidAlgebra.single (σ ^ k) (1 : ℤ) - 1) * kolyDerDerivElem σ d =
      (d : ℤ) • kolyDerNormElem σ k - (k : ℤ) • kolyDerNormElem σ d := by
    intro k
    calc (MonoidAlgebra.single (σ ^ k) (1 : ℤ) - 1) * kolyDerDerivElem σ d
        = kolyDerNormElem σ k *
            ((MonoidAlgebra.single σ (1 : ℤ) - 1) * kolyDerDerivElem σ d) := by
          rw [← mul_assoc, mul_comm (kolyDerNormElem σ k), kolyDer_single_sub_one_mul_norm]
      _ = kolyDerNormElem σ k *
            ((d : ℤ) • (1 : MonoidAlgebra ℤ G) - kolyDerNormElem σ d) := by rw [htel]
      _ = (d : ℤ) • kolyDerNormElem σ k - kolyDerNormElem σ k * kolyDerNormElem σ d := by
          rw [mul_sub, mul_smul_comm, mul_one]
      _ = (d : ℤ) • kolyDerNormElem σ k - (k : ℤ) • kolyDerNormElem σ d := by
          rw [kolyDer_norm_mul_norm σ d k hσ]
  refine ⟨htel, (mul_comm _ _).trans htel, hpow,
    ⟨kolyDer_norm_mul_norm σ d d hσ, kolyDer_norm_mul_single_pow σ d hσ⟩, ?_⟩
  intro u hud
  have hnorm_u := kolyDer_norm_change_gen hσ hud
  have hσu : (σ ^ u) ^ d = 1 := by rw [← pow_mul, mul_comm, pow_mul, hσ, one_pow]
  have htel_u := kolyDer_base_telescoping (σ ^ u) d hσu
  refine ⟨hnorm_u, ?_⟩
  calc (MonoidAlgebra.single (σ ^ u) (1 : ℤ) - 1) *
          ((u : ℤ) • kolyDerDerivElem (σ ^ u) d - kolyDerDerivElem σ d)
      = (u : ℤ) • ((MonoidAlgebra.single (σ ^ u) (1 : ℤ) - 1) * kolyDerDerivElem (σ ^ u) d) -
          (MonoidAlgebra.single (σ ^ u) (1 : ℤ) - 1) * kolyDerDerivElem σ d := by
        rw [mul_sub, mul_smul_comm]
    _ = (u : ℤ) • ((d : ℤ) • (1 : MonoidAlgebra ℤ G) - kolyDerNormElem (σ ^ u) d) -
          ((d : ℤ) • kolyDerNormElem σ u - (u : ℤ) • kolyDerNormElem σ d) := by
        rw [htel_u, hpow u]
    _ = (d : ℤ) • ((u : ℤ) • (1 : MonoidAlgebra ℤ G) - kolyDerNormElem σ u) := by
        rw [hnorm_u, smul_sub, smul_sub, smul_comm (u : ℤ) (d : ℤ)]
        abel

private lemma kolyDer_fixedSubgroup_closed {R G M : Type*} [CommRing R] [CommGroup G]
    [AddCommGroup M] [Module (MonoidAlgebra R G) M] (x : M) (K : Subgroup G)
    (S : Set G)
    (hK : ∀ g ∈ K, MonoidAlgebra.single g (1 : R) • x = x)
    (hS : ∀ g ∈ S, MonoidAlgebra.single g (1 : R) • x = x) :
    ∀ g ∈ K ⊔ Subgroup.closure S, MonoidAlgebra.single g (1 : R) • x = x := by
  let fixG : Subgroup G :=
    { carrier := {g : G | MonoidAlgebra.single g (1 : R) • x = x}
      one_mem' := by
        change MonoidAlgebra.single (1 : G) (1 : R) • x = x
        rw [← MonoidAlgebra.one_def, one_smul]
      mul_mem' := fun {a b} ha hb ↦ by
        change MonoidAlgebra.single (a * b) (1 : R) • x = x
        rw [← one_mul (1 : R), ← MonoidAlgebra.single_mul_single, mul_smul, hb, ha]
      inv_mem' := fun {a} ha ↦ by
        change MonoidAlgebra.single a⁻¹ (1 : R) • x = x
        have h := congrArg (fun y : M ↦ MonoidAlgebra.single a⁻¹ (1 : R) • y) ha
        rw [smul_smul, MonoidAlgebra.single_mul_single, inv_mul_cancel, one_mul,
          ← MonoidAlgebra.one_def, one_smul] at h
        exact h.symm }
  have hle : K ⊔ Subgroup.closure S ≤ fixG :=
    sup_le (fun g hg ↦ hK g hg) ((Subgroup.closure_le fixG).mpr (fun g hg ↦ hS g hg))
  intro g hg
  exact hle hg

/-- **Rubin's Inductive Galois-Invariance of Kolyvagin Derivative Classes $\kappa(r) = D_r(c(r))
\pmod{\ell^n}$**:
given a tame-prime norm-compatible cohomology system $c(r) \in H(r)$ over a commutative ring $R$
with $(\ell^n : R) = 0$, cyclic step generators $\sigma_q$ of order dividing $d_q$ with
$\ell^n \mid d_q$, cyclic trace $\mathrm{Res}(N_{rq/r}(x)) = N_q \cdot x$, tame Euler-factor
vanishing $P_q(1) = 0$ in $R$, and base fixed subgroup $K_{\mathrm{base}}$ with
$\mathrm{Frob}_q \in K_{\mathrm{base}} \vee \langle \sigma_p : p \mid r \rangle$:
for EVERY tame conductor $r$, the Kolyvagin derivative class
$\kappa(r) = D_r \cdot c(r) \in H(r)$ is fixed by EVERY $\sigma_p$ ($p \mid r$) and by the entire
Galois subgroup $K_{\mathrm{base}} \vee \langle \sigma_p : p \mid r \rangle$. -/
theorem kolyDer_kappa_galois_invariant {R G : Type*} [CommRing R] [CommGroup G]
    (M N₀ ℓ n : ℕ) (hchar : ((ℓ ^ n : ℕ) : R) = 0)
    (H : ℕ → Type*) [∀ r, AddCommGroup (H r)]
    [∀ r, Module (MonoidAlgebra R G) (H r)]
    [∀ r, Module R (H r)]
    [∀ r, IsScalarTower R (MonoidAlgebra R G) (H r)]
    (normMap : ∀ {d r : ℕ}, d ∣ r → H r →ₗ[MonoidAlgebra R G] H d)
    (resMap : ∀ {d r : ℕ}, d ∣ r → H d →ₗ[MonoidAlgebra R G] H r)
    (σ : ℕ → G) (deg : ℕ → ℕ)
    (hσ_ord : ∀ q, normCompIsTamePrime M N₀ ℓ n q → (σ q) ^ (deg q) = 1)
    (hdeg_dvd : ∀ q, normCompIsTamePrime M N₀ ℓ n q → ℓ ^ n ∣ deg q)
    (P : ℕ → R[X]) (frob : ℕ → G)
    (hP_one : ∀ q, normCompIsTamePrime M N₀ ℓ n q → (P q).eval 1 = 0)
    (c : ∀ r : ℕ, H r)
    (hnorm : ∀ r q, normCompIsTameConductor M N₀ ℓ n r →
      normCompIsTamePrime M N₀ ℓ n q → ¬ q ∣ r →
      normMap (dvd_mul_right r q) (c (r * q)) = normCompEulerFactorAlg (P q) (frob q) • c r)
    (htrace : ∀ r q, normCompIsTameConductor M N₀ ℓ n r →
      normCompIsTamePrime M N₀ ℓ n q → ¬ q ∣ r → ∀ x : H (r * q),
      resMap (dvd_mul_right r q) (normMap (dvd_mul_right r q) x) =
        kolyDerCastAlg (R := R) (kolyDerNormElem (σ q) (deg q)) • x)
    (K_base : Subgroup G)
    (hK_fix : ∀ r, normCompIsTameConductor M N₀ ℓ n r →
      ∀ g ∈ K_base, MonoidAlgebra.single g (1 : R) • c r = c r)
    (hfrob_mem : ∀ r q, normCompIsTameConductor M N₀ ℓ n r →
      normCompIsTamePrime M N₀ ℓ n q → ¬ q ∣ r →
      frob q ∈ K_base ⊔ Subgroup.closure ((fun p ↦ σ p) '' (r.primeFactors : Set ℕ))) :
    ∀ r, normCompIsTameConductor M N₀ ℓ n r →
      let κ : H r := kolyDerCastAlg (R := R) (kolyDerProdDerivElem σ deg r) • c r
      (∀ p ∈ r.primeFactors, MonoidAlgebra.single (σ p) (1 : R) • κ = κ) ∧
        ∀ g ∈ K_base ⊔ Subgroup.closure ((fun p ↦ σ p) '' (r.primeFactors : Set ℕ)),
          MonoidAlgebra.single g (1 : R) • κ = κ := by
  suffices hmain : ∀ k : ℕ, ∀ r, normCompIsTameConductor M N₀ ℓ n r →
      r.primeFactors.card = k →
      let κ : H r := kolyDerCastAlg (R := R) (kolyDerProdDerivElem σ deg r) • c r
      (∀ p ∈ r.primeFactors, MonoidAlgebra.single (σ p) (1 : R) • κ = κ) ∧
        ∀ g ∈ K_base ⊔ Subgroup.closure ((fun p ↦ σ p) '' (r.primeFactors : Set ℕ)),
          MonoidAlgebra.single g (1 : R) • κ = κ from
    fun r hr ↦ hmain r.primeFactors.card r hr rfl
  intro k
  induction k with
  | zero =>
    intro r hr hcard
    dsimp only
    have hpf : r.primeFactors = ∅ := Finset.card_eq_zero.mp hcard
    have hfix_p : ∀ p ∈ r.primeFactors,
        MonoidAlgebra.single (σ p) (1 : R) •
          (kolyDerCastAlg (R := R) (kolyDerProdDerivElem σ deg r) • c r) =
        kolyDerCastAlg (R := R) (kolyDerProdDerivElem σ deg r) • c r := by
      intro p hp; rw [hpf] at hp; exact absurd hp (Finset.notMem_empty p)
    have hfix_K : ∀ g ∈ K_base,
        MonoidAlgebra.single g (1 : R) •
          (kolyDerCastAlg (R := R) (kolyDerProdDerivElem σ deg r) • c r) =
        kolyDerCastAlg (R := R) (kolyDerProdDerivElem σ deg r) • c r := by
      intro g hg
      rw [smul_smul, mul_comm, ← smul_smul, hK_fix r hr g hg]
    refine ⟨hfix_p, kolyDer_fixedSubgroup_closed _ K_base _ hfix_K ?_⟩
    rintro _ ⟨p, hp, rfl⟩
    exact hfix_p p hp
  | succ k ih =>
    intro r hr hcard
    dsimp only
    have hfix_p : ∀ p ∈ r.primeFactors,
        MonoidAlgebra.single (σ p) (1 : R) •
          (kolyDerCastAlg (R := R) (kolyDerProdDerivElem σ deg r) • c r) =
        kolyDerCastAlg (R := R) (kolyDerProdDerivElem σ deg r) • c r := by
      intro p hp
      have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
      have hp_dvd : p ∣ r := Nat.dvd_of_mem_primeFactors hp
      have hptame : normCompIsTamePrime M N₀ ℓ n p := hr.2.2 p hpp hp_dvd
      let s : ℕ := r / p
      have hs_mul : s * p = r := by rw [mul_comm]; exact Nat.mul_div_cancel' hp_dvd
      have hs_dvd : s ∣ r := ⟨p, hs_mul.symm⟩
      obtain ⟨hs_tame, _, _, _, _, _⟩ :=
        (normComp_tameConductor_basic_api M N₀ ℓ n).2.2.2 r s hr hs_dvd
      have hnd_p : ¬ p ∣ s := by
        intro hps
        have hsqp : p * p ∣ r := by rw [← hs_mul]; exact mul_dvd_mul_right hps p
        exact hpp.ne_one (Nat.isUnit_iff.mp (hr.1 p hsqp))
      obtain ⟨_, _, hpf_mul⟩ :=
        (normComp_tameConductor_basic_api M N₀ ℓ n).2.2.1 s p hs_tame hptame hnd_p
      have hp_not_s : p ∉ s.primeFactors := fun hm ↦ hnd_p (Nat.dvd_of_mem_primeFactors hm)
      have hcard_s : s.primeFactors.card = k := by
        rw [← hs_mul, hpf_mul, Finset.card_insert_of_notMem hp_not_s] at hcard
        omega
      have hih_s := (ih s hs_tame hcard_s).2
      have hfrob_fix : MonoidAlgebra.single (frob p) (1 : R) •
          (kolyDerCastAlg (R := R) (kolyDerProdDerivElem σ deg s) • c s) =
          kolyDerCastAlg (R := R) (kolyDerProdDerivElem σ deg s) • c s :=
        hih_s (frob p) (hfrob_mem s p hs_tame hptame hnd_p)
      have hstep : ∀ {t : ℕ}, s * p = t →
          MonoidAlgebra.single (σ p) (1 : R) •
            (kolyDerCastAlg (R := R) (kolyDerProdDerivElem σ deg t) • c t) =
          kolyDerCastAlg (R := R) (kolyDerProdDerivElem σ deg t) • c t := by
        rintro _ rfl
        apply sub_eq_zero.mp
        have hsub_smul :
            MonoidAlgebra.single (σ p) (1 : R) •
                (kolyDerCastAlg (R := R) (kolyDerProdDerivElem σ deg (s * p)) • c (s * p)) -
              kolyDerCastAlg (R := R) (kolyDerProdDerivElem σ deg (s * p)) • c (s * p) =
            (MonoidAlgebra.single (σ p) (1 : R) - 1) •
              (kolyDerCastAlg (R := R) (kolyDerProdDerivElem σ deg (s * p)) • c (s * p)) := by
          rw [sub_smul, one_smul]
        rw [hsub_smul]
        have hprod_split := (kolyDer_prodDerivElem_api (R := R) σ deg).2.2.1
          M N₀ ℓ n s p hs_tame hptame hnd_p
        have htel_int := (kolyDer_telescoping_identity (σ p) (deg p) (hσ_ord p hptame)).1
        have htel_R := congrArg (kolyDerCastAlg (R := R)) htel_int
        have hdeg_zero : ((deg p : ℕ) : R) = 0 := by
          rcases hdeg_dvd p hptame with ⟨t, ht⟩
          rw [ht, Nat.cast_mul, hchar, zero_mul]
        have htel_R' : (MonoidAlgebra.single (σ p) (1 : R) - 1) *
            kolyDerCastAlg (R := R) (kolyDerDerivElem (σ p) (deg p)) =
            -kolyDerCastAlg (R := R) (kolyDerNormElem (σ p) (deg p)) := by
          simp only [map_mul, map_sub, map_one, kolyDer_castAlg_single, Int.cast_one,
            map_zsmul] at htel_R
          have hzero : ((deg p : ℤ) • (1 : MonoidAlgebra R G)) = 0 := by
            rw [natCast_zsmul, ← Nat.cast_smul_eq_nsmul R, hdeg_zero, zero_smul]
          rw [hzero, zero_sub] at htel_R
          exact htel_R
        rw [hprod_split.1, map_mul, smul_smul, ← mul_assoc,
          mul_comm (MonoidAlgebra.single (σ p) 1 - 1), mul_assoc, htel_R', mul_neg, neg_smul,
          mul_smul, ← htrace s p hs_tame hptame hnd_p (c (s * p)),
          hnorm s p hs_tame hptame hnd_p, ← LinearMap.map_smul, smul_smul,
          mul_comm (kolyDerCastAlg (R := R) (kolyDerProdDerivElem σ deg s)), ← smul_smul,
          (normComp_eulerFactor_tame_specialization (R := R) (G := G) (M := H s)
            0 0 0 0 0 0 0 (frob p) (P p)).2.2.2.1 _ hfrob_fix,
          hP_one p hptame, zero_smul, map_zero, neg_zero]
      exact hstep hs_mul
    have hfix_K : ∀ g ∈ K_base,
        MonoidAlgebra.single g (1 : R) •
          (kolyDerCastAlg (R := R) (kolyDerProdDerivElem σ deg r) • c r) =
        kolyDerCastAlg (R := R) (kolyDerProdDerivElem σ deg r) • c r := by
      intro g hg
      rw [smul_smul, mul_comm, ← smul_smul, hK_fix r hr g hg]
    refine ⟨hfix_p, kolyDer_fixedSubgroup_closed _ K_base _ hfix_K ?_⟩
    rintro _ ⟨p, hp, rfl⟩
    exact hfix_p p hp

end TelescopingAndGaloisInvariance

/-! ### 3. Finite–Singular Comparison Map $\varphi_q^{\mathrm{fs}}$ & Order Descent -/

section FiniteSingularAndOrderDescent

/-- Quotient Euler factor polynomial $Q_q(X) = (P_q(X) - P_q(1)) / (X - 1) \in R[X]$ mediating
the local finite–singular comparison map at a tame prime $q$. -/
@[expose]
def kolyDerQuotEulerPoly {R : Type*} [CommRing R] (P : R[X]) : R[X] :=
  (P - Polynomial.C (P.eval 1)) /ₘ (Polynomial.X - 1)

/-- **Exact Division Identity and Explicit Formulas for $Q_q(X)$**:
1. $(X - 1) Q_q(X) + P_q(1) = P_q(X)$ (so $(X - 1) Q_q(X) = P_q(X)$ whenever $P_q(1) = 0$).
2. For $P_q(X) = 1 - a_q X + q^w X^2$, $Q_q(X) = q^w X + (q^w - a_q)$ (which equals
   $q^w X - 1$ whenever $P_q(1) = 0$).
3. For the cyclotomic Euler factor $P_q(X) = 1 - \chi(q) q^{-1} X$,
   $Q_q(X) = -\chi(q) q^{-1}$ (a constant unit whenever $\chi(q) q^{-1} \in R^\times$). -/
theorem kolyDer_quotEulerPoly_spec {R : Type*} [CommRing R]
    (P : R[X]) (a_q chi_q qInv : R) (q w : ℕ) :
    (Polynomial.X - 1) * kolyDerQuotEulerPoly P + Polynomial.C (P.eval 1) = P ∧
      (P.eval 1 = 0 → (Polynomial.X - 1) * kolyDerQuotEulerPoly P = P) ∧
      kolyDerQuotEulerPoly (normCompEulerFactorPoly a_q q w) =
        Polynomial.C ((q : R) ^ w) * Polynomial.X + Polynomial.C ((q : R) ^ w - a_q) ∧
      ((normCompEulerFactorPoly a_q q w).eval 1 = 0 →
        kolyDerQuotEulerPoly (normCompEulerFactorPoly a_q q w) =
          Polynomial.C ((q : R) ^ w) * Polynomial.X - 1) ∧
      kolyDerQuotEulerPoly (normCompCyclotomicEulerPoly chi_q qInv) =
        -Polynomial.C (chi_q * qInv) := by
  have hmon : (Polynomial.X - (1 : R[X])).Monic := by
    rw [← map_one Polynomial.C]
    exact Polynomial.monic_X_sub_C (1 : R)
  have hdiv : ∀ F : R[X], (Polynomial.X - 1) * kolyDerQuotEulerPoly F +
      Polynomial.C (F.eval 1) = F := by
    intro F
    have hrem : (F - Polynomial.C (F.eval 1)) %ₘ (Polynomial.X - 1) = 0 := by
      rw [← map_one Polynomial.C, Polynomial.modByMonic_X_sub_C_eq_C_eval]
      simp
    have hdm := Polynomial.modByMonic_add_div (F - Polynomial.C (F.eval 1)) (Polynomial.X - 1)
    rw [hrem, zero_add] at hdm
    change (Polynomial.X - 1) * kolyDerQuotEulerPoly F = F - Polynomial.C (F.eval 1) at hdm
    rw [hdm, sub_add_cancel]
  have huniq : ∀ F Q : R[X], (Polynomial.X - 1) * Q = F - Polynomial.C (F.eval 1) →
      kolyDerQuotEulerPoly F = Q := by
    intro F Q hQ
    have h1 : (Polynomial.X - 1) * kolyDerQuotEulerPoly F = (Polynomial.X - 1) * Q := by
      rw [hQ]
      exact eq_sub_of_add_eq (hdiv F)
    exact hmon.isRegular.left h1
  have hdeg2 : kolyDerQuotEulerPoly (normCompEulerFactorPoly a_q q w) =
      Polynomial.C ((q : R) ^ w) * Polynomial.X + Polynomial.C ((q : R) ^ w - a_q) :=
    huniq _ _ (normComp_eulerFactorPoly_sub_eval_one a_q 0 0 q w).1.symm
  have hcyc : kolyDerQuotEulerPoly (normCompCyclotomicEulerPoly chi_q qInv) =
      -Polynomial.C (chi_q * qInv) :=
    huniq _ _ (normComp_eulerFactorPoly_sub_eval_one 0 chi_q qInv 0 0).2.symm
  refine ⟨hdiv P, fun h0 ↦ by simpa [h0] using hdiv P, hdeg2, ?_, hcyc⟩
  intro h0
  rw [hdeg2]
  have hev : 1 - a_q + (q : R) ^ w = 0 := by
    rwa [normComp_eulerFactorPoly_eval_one] at h0
  have hsub : (q : R) ^ w - a_q = -1 := by
    calc (q : R) ^ w - a_q = (1 - a_q + (q : R) ^ w) - 1 := by ring
      _ = 0 - 1 := by rw [hev]
      _ = -1 := by ring
  rw [hsub, map_neg, map_one, sub_eq_add_neg]

/-- **Local Finite–Singular Comparison Map $\varphi_q^{\mathrm{fs}} : H^1_f \to H^1_s$**:
given an $R$-linear Frobenius-inverse endomorphism $F_{\mathrm{inv}}$ on $H^1_f$ and the canonical
tame-prime evaluation identification $\iota_q : H^1_f \simeq_R H^1_s$, sets
$\varphi_q^{\mathrm{fs}} = \iota_q \circ Q_q(F_{\mathrm{inv}})$. -/
@[expose]
def kolyDerFiniteSingularMap {R Hf Hs : Type*} [CommRing R]
    [AddCommGroup Hf] [Module R Hf] [AddCommGroup Hs] [Module R Hs]
    (P : R[X]) (F_inv : Hf →ₗ[R] Hf) (ι_q : Hf ≃ₗ[R] Hs) : Hf →ₗ[R] Hs :=
  ι_q.toLinearMap.comp (Polynomial.aeval F_inv (kolyDerQuotEulerPoly P))

/-- **Bijectivity Criteria and Unramified–Vanishing Equivalence for $\varphi_q^{\mathrm{fs}}$**:
1. For the cyclotomic Euler factor $P_q(X) = 1 - \chi(q) q^{-1} X$, whenever
   $\chi(q) q^{-1} \in R^\times$, $\varphi_q^{\mathrm{fs}}$ is an $R$-linear isomorphism.
2. For any Euler factor $P_q(X)$, if $Q_q(F_{\mathrm{inv}})$ is a unit in $\mathrm{End}_R(H^1_f)$
   (in particular when $F_{\mathrm{inv}} = \mathrm{id}$ and $Q_q(1) \in R^\times$), then
   $\varphi_q^{\mathrm{fs}}$ is bijective.
3. Under the local Kolyvagin finite–singular relation
   $\partial_q(\kappa(rq)) = \varphi_q^{\mathrm{fs}}(\mathrm{loc}_q(\kappa(r)))$, whenever
   $\varphi_q^{\mathrm{fs}}$ is injective, $\kappa(rq)$ is locally unramified at $q$
   ($\partial_q(\kappa(rq)) = 0$) if and only if $\mathrm{loc}_q(\kappa(r)) = 0$. -/
theorem kolyDer_finiteSingularMap_bijective_and_reciprocity.{u} {R Hf Hs : Type u} [CommRing R]
    [AddCommGroup Hf] [Module R Hf] [AddCommGroup Hs] [Module R Hs]
    (F_inv : Hf →ₗ[R] Hf) (ι_q : Hf ≃ₗ[R] Hs) :
    (∀ chi_q qInv : R, IsUnit (chi_q * qInv) →
      Function.Bijective
        (kolyDerFiniteSingularMap (normCompCyclotomicEulerPoly chi_q qInv) F_inv ι_q)) ∧
      (∀ P : R[X], IsUnit (Polynomial.aeval F_inv (kolyDerQuotEulerPoly P)) →
        Function.Bijective (kolyDerFiniteSingularMap P F_inv ι_q)) ∧
      (∀ P : R[X], IsUnit ((kolyDerQuotEulerPoly P).eval 1) →
        Function.Bijective (kolyDerFiniteSingularMap P LinearMap.id ι_q)) ∧
      (∀ (P : R[X]) {Hglob : Type u} (sing_q : Hglob → Hs) (fin_q : Hglob → Hf)
        (κ_r κ_rq : Hglob),
        Function.Injective (kolyDerFiniteSingularMap P F_inv ι_q) →
        sing_q κ_rq = kolyDerFiniteSingularMap P F_inv ι_q (fin_q κ_r) →
        (sing_q κ_rq = 0 ↔ fin_q κ_r = 0)) := by
  have hunit_bij : ∀ P : R[X], IsUnit (Polynomial.aeval F_inv (kolyDerQuotEulerPoly P)) →
      Function.Bijective (kolyDerFiniteSingularMap P F_inv ι_q) := by
    intro P ⟨u, hu⟩
    have hbij_u : Function.Bijective (u : Hf →ₗ[R] Hf) := by
      refine ⟨fun x y hxy ↦ ?_, fun y ↦ ⟨((u⁻¹ : (Module.End R Hf)ˣ) : Module.End R Hf) y, ?_⟩⟩
      · have h1 := congrArg ((u⁻¹ : (Module.End R Hf)ˣ) : Module.End R Hf) hxy
        change (((u⁻¹ * u : (Module.End R Hf)ˣ) : Module.End R Hf) x) =
          (((u⁻¹ * u : (Module.End R Hf)ˣ) : Module.End R Hf) y) at h1
        simpa using h1
      · change (((u * u⁻¹ : (Module.End R Hf)ˣ) : Module.End R Hf) y) = y
        simp
    change Function.Bijective
      (ι_q.toLinearMap.comp (Polynomial.aeval F_inv (kolyDerQuotEulerPoly P)))
    rw [← hu]
    exact ι_q.bijective.comp hbij_u
  refine ⟨?_, hunit_bij, ?_, ?_⟩
  · intro chi_q qInv hu
    apply hunit_bij
    rw [(kolyDer_quotEulerPoly_spec 1 0 chi_q qInv 0 0).2.2.2.2, map_neg, aeval_C]
    exact (hu.map (algebraMap R (Module.End R Hf))).neg
  · intro P hu
    have hid : Polynomial.aeval (LinearMap.id : Module.End R Hf) (kolyDerQuotEulerPoly P) =
        algebraMap R (Module.End R Hf) ((kolyDerQuotEulerPoly P).eval 1) := by
      have h1 : (LinearMap.id : Module.End R Hf) = 1 := rfl
      rw [h1]
      induction kolyDerQuotEulerPoly P using Polynomial.induction_on' with
      | add p₁ p₂ ih₁ ih₂ => simp only [map_add, eval_add, ih₁, ih₂]
      | monomial k c => simp only [aeval_monomial, eval_monomial, one_pow, mul_one]
    have hunit : IsUnit (Polynomial.aeval (LinearMap.id : Module.End R Hf)
        (kolyDerQuotEulerPoly P)) := by
      rw [hid]; exact hu.map _
    rcases hunit with ⟨u, hu'⟩
    have hbij_u : Function.Bijective (u : Hf →ₗ[R] Hf) := by
      refine ⟨fun x y hxy ↦ ?_, fun y ↦ ⟨((u⁻¹ : (Module.End R Hf)ˣ) : Module.End R Hf) y, ?_⟩⟩
      · have h1 := congrArg ((u⁻¹ : (Module.End R Hf)ˣ) : Module.End R Hf) hxy
        change (((u⁻¹ * u : (Module.End R Hf)ˣ) : Module.End R Hf) x) =
          (((u⁻¹ * u : (Module.End R Hf)ˣ) : Module.End R Hf) y) at h1
        simpa using h1
      · change (((u * u⁻¹ : (Module.End R Hf)ˣ) : Module.End R Hf) y) = y
        simp
    change Function.Bijective (ι_q.toLinearMap.comp _)
    rw [← hu']
    exact ι_q.bijective.comp hbij_u
  · intro P Hglob sing_q fin_q κ_r κ_rq hinj hcomp
    rw [hcomp]
    exact ⟨fun h ↦ hinj (h.trans (map_zero _).symm), fun h ↦ by rw [h, map_zero]⟩

/-- Exact $\mathbb{N}_\infty$-valued additive $\ell$-order of $x \in M$: the least
$m \in \mathbb{N}$ such that $\ell^m \cdot x = 0$ (or $\top$ if none exists). -/
@[expose]
def kolyDerOrdEll {M : Type*} [AddCommGroup M] (ℓ : ℕ) (x : M) : ℕ∞ :=
  sInf {k : ℕ∞ | ∃ m : ℕ, k = (m : ℕ∞) ∧ (ℓ ^ m) • x = 0}

/-- Exact $\mathbb{N}_\infty$-valued $\ell$-divisibility index of $x \in M$: the supremum of
$m \in \mathbb{N}$ such that $x \in \ell^m \cdot M$. -/
@[expose]
def kolyDerDivIndex {M : Type*} [AddCommGroup M] (ℓ : ℕ) (x : M) : ℕ∞ :=
  sSup {k : ℕ∞ | ∃ m : ℕ, k = (m : ℕ∞) ∧ ∃ y : M, (ℓ ^ m) • y = x}

/-- The additive $\ell$-order of $0$ is $0$. -/
@[simp]
theorem kolyDer_ordEll_zero {M : Type*} [AddCommGroup M] (ℓ : ℕ) :
    kolyDerOrdEll ℓ (0 : M) = 0 := by
  apply le_antisymm
  · exact sInf_le ⟨0, rfl, by simp⟩
  · exact bot_le

/-- **Functoriality and Exact $\mathbb{Z}/\ell^n\mathbb{Z}$-Duality of $\mathrm{ord}_\ell$ and
$\mathrm{ind}_\ell$**:
1. $\mathrm{ord}_\ell(x) = 0 \iff x = 0$, and $\ell^n \cdot x = 0 \implies \mathrm{ord}_\ell(x)
   \le n < \top$.
2. Additive homomorphisms never increase $\mathrm{ord}_\ell$ (preserving it under injections) and
   never decrease $\mathrm{ind}_\ell$ (preserving it under bijections).
3. On $\mathbb{Z}/\ell^n\mathbb{Z}$ ($\ell$ prime, $1 \le n$), every nonzero $x$ satisfies
   $\mathrm{ind}_\ell(x) = v_\ell(x.\mathrm{val}) < n$,
   $\mathrm{ord}_\ell(x) = n - v_\ell(x.\mathrm{val})$, and
   $\mathrm{ord}_\ell(x) + \mathrm{ind}_\ell(x) = n$. -/
theorem kolyDer_ordEll_and_divIndex_api.{u, v} (ℓ : ℕ) :
    (∀ {M : Type u} [AddCommGroup M] (x : M), kolyDerOrdEll ℓ x = 0 ↔ x = 0) ∧
      (∀ {M : Type u} [AddCommGroup M] (n : ℕ) (x : M), (ℓ ^ n) • x = 0 →
        kolyDerOrdEll ℓ x ≤ (n : ℕ∞) ∧ kolyDerOrdEll ℓ x < ⊤) ∧
      (∀ {M : Type u} {N : Type v} [AddCommGroup M] [AddCommGroup N] (f : M →+ N) (x : M),
        kolyDerOrdEll ℓ (f x) ≤ kolyDerOrdEll ℓ x ∧
          (Function.Injective f → kolyDerOrdEll ℓ (f x) = kolyDerOrdEll ℓ x) ∧
          kolyDerDivIndex ℓ x ≤ kolyDerDivIndex ℓ (f x) ∧
          (Function.Bijective f → kolyDerDivIndex ℓ (f x) = kolyDerDivIndex ℓ x)) ∧
      (∀ [Fact ℓ.Prime] (n : ℕ) (x : ZMod (ℓ ^ n)), x ≠ 0 →
        kolyDerDivIndex ℓ x = (x.val.factorization ℓ : ℕ∞) ∧
          kolyDerOrdEll ℓ x = ((n - x.val.factorization ℓ : ℕ) : ℕ∞) ∧
          kolyDerOrdEll ℓ x + kolyDerDivIndex ℓ x = (n : ℕ∞) ∧
          kolyDerDivIndex ℓ x < (n : ℕ∞)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro M _ x
    constructor
    · intro h0
      have hne : ({k : ℕ∞ | ∃ m : ℕ, k = (m : ℕ∞) ∧ (ℓ ^ m) • x = 0}).Nonempty := by
        by_contra hemp
        rw [Set.not_nonempty_iff_eq_empty] at hemp
        have htop : kolyDerOrdEll ℓ x = ⊤ := by simp [kolyDerOrdEll, hemp]
        rw [htop] at h0
        exact ENat.top_ne_zero h0
      have hmem : (0 : ℕ∞) ∈ {k : ℕ∞ | ∃ m : ℕ, k = (m : ℕ∞) ∧ (ℓ ^ m) • x = 0} := by
        rw [← h0]
        exact csInf_mem hne
      rcases hmem with ⟨m, hm0, hmx⟩
      have hm : m = 0 := Nat.cast_injective hm0.symm
      subst hm
      simpa using hmx
    · rintro rfl; exact kolyDer_ordEll_zero ℓ
  · intro M _ n x hx
    have hle : kolyDerOrdEll ℓ x ≤ (n : ℕ∞) := sInf_le ⟨n, rfl, hx⟩
    exact ⟨hle, lt_of_le_of_lt hle (ENat.natCast_lt_top n)⟩
  · intro M N _ _ f x
    have hord_le : kolyDerOrdEll ℓ (f x) ≤ kolyDerOrdEll ℓ x := by
      refine le_sInf ?_
      rintro k ⟨m, rfl, hm⟩
      exact sInf_le ⟨m, rfl, by rw [← map_nsmul, hm, map_zero]⟩
    have hdiv_le : kolyDerDivIndex ℓ x ≤ kolyDerDivIndex ℓ (f x) := by
      refine sSup_le ?_
      rintro k ⟨m, rfl, y, hy⟩
      exact le_sSup ⟨m, rfl, f y, by rw [← map_nsmul, hy]⟩
    refine ⟨hord_le, ?_, hdiv_le, ?_⟩
    · intro hinj
      apply le_antisymm hord_le
      refine le_sInf ?_
      rintro k ⟨m, rfl, hm⟩
      have hmx : (ℓ ^ m) • x = 0 := hinj (by rw [map_nsmul, hm, map_zero])
      exact sInf_le ⟨m, rfl, hmx⟩
    · intro hbij
      apply le_antisymm _ hdiv_le
      refine sSup_le ?_
      rintro k ⟨m, rfl, z, hz⟩
      obtain ⟨y, rfl⟩ := hbij.2 z
      have hy : (ℓ ^ m) • y = x := hbij.1 (by rw [map_nsmul, hz])
      exact le_sSup ⟨m, rfl, y, hy⟩
  · intro hℓ n x hx
    have hℓp : ℓ.Prime := hℓ.out
    let _ : NeZero (ℓ ^ n) := ⟨pow_ne_zero n hℓp.ne_zero⟩
    have hx_val_ne : x.val ≠ 0 := by
      intro h0
      exact hx (by rw [← ZMod.natCast_zmod_val x, h0, Nat.cast_zero])
    have hx_lt : x.val < ℓ ^ n := ZMod.val_lt x
    have hvp_lt : x.val.factorization ℓ < n := by
      by_contra hge
      have hle : n ≤ x.val.factorization ℓ := Nat.le_of_not_lt hge
      have hdvd : ℓ ^ n ∣ x.val :=
        (hℓp.pow_dvd_iff_le_factorization hx_val_ne).mpr hle
      have hge' : ℓ ^ n ≤ x.val := Nat.le_of_dvd (Nat.pos_of_ne_zero hx_val_ne) hdvd
      omega
    have hdiv_iff : ∀ m : ℕ,
        (∃ y : ZMod (ℓ ^ n), (ℓ ^ m) • y = x) ↔ m ≤ x.val.factorization ℓ := by
      intro m
      constructor
      · rintro ⟨y, hy⟩
        have hmod : ℓ ^ m * y.val ≡ x.val [MOD ℓ ^ n] := by
          have hz : ((ℓ ^ m * y.val : ℕ) : ZMod (ℓ ^ n)) = (x.val : ZMod (ℓ ^ n)) := by
            simpa [nsmul_eq_mul, Nat.cast_mul, ZMod.natCast_zmod_val] using hy
          exact (ZMod.natCast_eq_natCast_iff _ _ _).mp hz
        have hmn : m < n := by
          by_contra hge
          have hdvd_pow : ℓ ^ n ∣ ℓ ^ m := Nat.pow_dvd_pow ℓ (Nat.le_of_not_lt hge)
          have hdvd_lhs : ℓ ^ n ∣ ℓ ^ m * y.val := hdvd_pow.trans (dvd_mul_right _ _)
          have hdvd_x : ℓ ^ n ∣ x.val := (Nat.ModEq.dvd_iff hmod dvd_rfl).mp hdvd_lhs
          have hge' : ℓ ^ n ≤ x.val := Nat.le_of_dvd (Nat.pos_of_ne_zero hx_val_ne) hdvd_x
          omega
        have hdvd_mn : ℓ ^ m ∣ ℓ ^ n := Nat.pow_dvd_pow ℓ (le_of_lt hmn)
        have hdvd_x : ℓ ^ m ∣ x.val :=
          (Nat.ModEq.dvd_iff hmod hdvd_mn).mp (dvd_mul_right _ _)
        exact (hℓp.pow_dvd_iff_le_factorization hx_val_ne).mp hdvd_x
      · intro hm
        have hdvd_x : ℓ ^ m ∣ x.val := (hℓp.pow_dvd_iff_le_factorization hx_val_ne).mpr hm
        rcases hdvd_x with ⟨k, hk⟩
        refine ⟨(k : ZMod (ℓ ^ n)), ?_⟩
        rw [nsmul_eq_mul, ← Nat.cast_mul, ← hk, ZMod.natCast_zmod_val]
    have hord_iff : ∀ m : ℕ, (ℓ ^ m) • x = 0 ↔ n - x.val.factorization ℓ ≤ m := by
      intro m
      have h0 : (ℓ ^ m) • x = 0 ↔ ℓ ^ n ∣ ℓ ^ m * x.val := by
        rw [nsmul_eq_mul]
        conv_lhs => rw [← ZMod.natCast_zmod_val x]
        rw [← Nat.cast_mul, ZMod.natCast_eq_zero_iff]
      rw [h0]
      have hmul_ne : ℓ ^ m * x.val ≠ 0 := mul_ne_zero (pow_ne_zero m hℓp.ne_zero) hx_val_ne
      rw [hℓp.pow_dvd_iff_le_factorization hmul_ne,
        Nat.factorization_mul (pow_ne_zero m hℓp.ne_zero) hx_val_ne, Finsupp.add_apply,
        hℓp.factorization_pow, Finsupp.single_eq_same]
      omega
    have hdiv_eq : kolyDerDivIndex ℓ x = (x.val.factorization ℓ : ℕ∞) := by
      apply le_antisymm
      · refine sSup_le ?_
        rintro k ⟨m, rfl, hy⟩
        exact Nat.cast_le.mpr ((hdiv_iff m).mp hy)
      · exact le_sSup ⟨x.val.factorization ℓ, rfl, (hdiv_iff _).mpr le_rfl⟩
    have hord_eq : kolyDerOrdEll ℓ x = ((n - x.val.factorization ℓ : ℕ) : ℕ∞) := by
      apply le_antisymm
      · exact sInf_le ⟨n - x.val.factorization ℓ, rfl, (hord_iff _).mpr le_rfl⟩
      · refine le_sInf ?_
        rintro k ⟨m, rfl, hm⟩
        exact Nat.cast_le.mpr ((hord_iff m).mp hm)
    have hsum : kolyDerOrdEll ℓ x + kolyDerDivIndex ℓ x = (n : ℕ∞) := by
      rw [hord_eq, hdiv_eq, ← Nat.cast_add, Nat.sub_add_cancel (le_of_lt hvp_lt)]
    exact ⟨hdiv_eq, hord_eq, hsum, by rw [hdiv_eq]; exact Nat.cast_lt.mpr hvp_lt⟩

/-- **Single-Step Finite–Singular Order-of-Vanishing Comparison**:
under the local Kolyvagin relation
$\partial_q(\kappa(rq)) = \varphi_q^{\mathrm{fs}}(\mathrm{loc}_q(\kappa(r)))$:
1. if $\varphi_q^{\mathrm{fs}}$ is injective, then
   $\mathrm{ord}_\ell(\partial_q(\kappa(rq))) = \mathrm{ord}_\ell(\mathrm{loc}_q(\kappa(r)))
   \le \mathrm{ord}_\ell(\kappa(rq))$;
2. if $\varphi_q^{\mathrm{fs}}$ is bijective, then
   $\mathrm{ind}_\ell(\kappa(rq)) \le \mathrm{ind}_\ell(\partial_q(\kappa(rq))) =
   \mathrm{ind}_\ell(\mathrm{loc}_q(\kappa(r)))$. -/
theorem kolyDer_order_descent_step {R Hglob Hf Hs : Type*} [CommRing R]
    [AddCommGroup Hglob]
    [AddCommGroup Hf] [Module R Hf] [AddCommGroup Hs] [Module R Hs]
    (ℓ : ℕ) (sing_q : Hglob →+ Hs) (fin_q : Hglob →+ Hf)
    (φ_fs : Hf →ₗ[R] Hs) (κ_r κ_rq : Hglob)
    (hcomp : sing_q κ_rq = φ_fs (fin_q κ_r)) :
    (Function.Injective φ_fs →
      kolyDerOrdEll ℓ (sing_q κ_rq) = kolyDerOrdEll ℓ (fin_q κ_r) ∧
        kolyDerOrdEll ℓ (fin_q κ_r) ≤ kolyDerOrdEll ℓ κ_rq) ∧
      (Function.Bijective φ_fs →
        kolyDerDivIndex ℓ (sing_q κ_rq) = kolyDerDivIndex ℓ (fin_q κ_r) ∧
          kolyDerDivIndex ℓ κ_rq ≤ kolyDerDivIndex ℓ (fin_q κ_r)) := by
  refine ⟨fun hinj ↦ ?_, fun hbij ↦ ?_⟩
  · have heq : kolyDerOrdEll ℓ (sing_q κ_rq) = kolyDerOrdEll ℓ (fin_q κ_r) := by
      rw [hcomp]
      exact ((kolyDer_ordEll_and_divIndex_api ℓ).2.2.1 φ_fs.toAddMonoidHom (fin_q κ_r)).2.1 hinj
    exact ⟨heq, heq ▸ ((kolyDer_ordEll_and_divIndex_api ℓ).2.2.1 sing_q κ_rq).1⟩
  · have heq : kolyDerDivIndex ℓ (sing_q κ_rq) = kolyDerDivIndex ℓ (fin_q κ_r) := by
      rw [hcomp]
      exact ((kolyDer_ordEll_and_divIndex_api ℓ).2.2.1 φ_fs.toAddMonoidHom (fin_q κ_r)).2.2.2 hbij
    exact ⟨heq,
      ((kolyDer_ordEll_and_divIndex_api ℓ).2.2.1 sing_q κ_rq).2.2.1.trans (le_of_eq heq)⟩

/-- **Iterated Order-of-Vanishing Descent Chain**:
along any sequence of Kolyvagin classes $\kappa_0, \dots, \kappa_t$ with step index drops
$\mathrm{ind}_\ell(\kappa_{i+1}) + \delta_i \le \mathrm{ind}_\ell(\kappa_i)$:
1. $\mathrm{ind}_\ell(\kappa_t) + \sum_{i=0}^{t-1} \delta_i \le \mathrm{ind}_\ell(\kappa_0)$;
2. if $\mathrm{ind}_\ell(\kappa_0) = d_0 < \top$ and every $\delta_i \ge 1$, then $t \le d_0$, and
   if $\sum \delta_i = d_0$, then $\mathrm{ind}_\ell(\kappa_t) = 0$ (the terminal Kolyvagin class
   $\kappa_t$ is primitive / indivisible modulo $\ell$). -/
theorem kolyDer_order_descent_chain {Hglob : Type*} [AddCommGroup Hglob]
    (ℓ t : ℕ) (κ : Fin (t + 1) → Hglob) (δ : Fin t → ℕ)
    (hstep : ∀ i : Fin t,
      kolyDerDivIndex ℓ (κ i.succ) + (δ i : ℕ∞) ≤ kolyDerDivIndex ℓ (κ i.castSucc)) :
    kolyDerDivIndex ℓ (κ (Fin.last t)) + ((∑ i : Fin t, δ i : ℕ) : ℕ∞) ≤
        kolyDerDivIndex ℓ (κ 0) ∧
      (∀ d₀ : ℕ, kolyDerDivIndex ℓ (κ 0) = (d₀ : ℕ∞) →
        ((∀ i : Fin t, 1 ≤ δ i) → t ≤ d₀) ∧
          ((∑ i : Fin t, δ i) = d₀ → kolyDerDivIndex ℓ (κ (Fin.last t)) = 0)) := by
  have htel : kolyDerDivIndex ℓ (κ (Fin.last t)) + ((∑ i : Fin t, δ i : ℕ) : ℕ∞) ≤
      kolyDerDivIndex ℓ (κ 0) := by
    induction t with
    | zero => simp
    | succ m ih =>
      have hprev := ih (fun j ↦ κ j.castSucc) (fun j ↦ δ j.castSucc)
        (fun j ↦ hstep j.castSucc)
      have hlast := hstep (Fin.last m)
      have hsum : (∑ i : Fin (m + 1), δ i) =
          (∑ j : Fin m, δ j.castSucc) + δ (Fin.last m) := Fin.sum_univ_castSucc δ
      rw [hsum, Nat.cast_add]
      calc kolyDerDivIndex ℓ (κ (Fin.last (m + 1))) +
              (((∑ j : Fin m, δ j.castSucc : ℕ) : ℕ∞) + (δ (Fin.last m) : ℕ∞))
          = (kolyDerDivIndex ℓ (κ (Fin.last m).succ) + (δ (Fin.last m) : ℕ∞)) +
              ((∑ j : Fin m, δ j.castSucc : ℕ) : ℕ∞) := by
            rw [Fin.succ_last]; ac_rfl
        _ ≤ kolyDerDivIndex ℓ (κ (Fin.last m).castSucc) +
              ((∑ j : Fin m, δ j.castSucc : ℕ) : ℕ∞) := add_le_add_left hlast _
        _ ≤ kolyDerDivIndex ℓ (κ 0) := hprev
  refine ⟨htel, ?_⟩
  intro d₀ hd₀
  rw [hd₀] at htel
  refine ⟨?_, ?_⟩
  · intro hpos
    have hsum_ge : t ≤ ∑ i : Fin t, δ i := by
      calc t = ∑ _i : Fin t, (1 : ℕ) := by simp
        _ ≤ ∑ i : Fin t, δ i := Finset.sum_le_sum fun i _ ↦ hpos i
    have hsum_le : ((∑ i : Fin t, δ i : ℕ) : ℕ∞) ≤ (d₀ : ℕ∞) :=
      le_trans le_add_self htel
    exact hsum_ge.trans (Nat.cast_le.mp hsum_le)
  · intro hsum_eq
    rw [hsum_eq] at htel
    have hle0 : kolyDerDivIndex ℓ (κ (Fin.last t)) ≤ 0 := by
      cases hx : kolyDerDivIndex ℓ (κ (Fin.last t)) with
      | top =>
        rw [hx, top_add] at htel
        exact absurd (le_antisymm le_top htel) (ENat.natCast_ne_top d₀)
      | coe a =>
        rw [hx, ← Nat.cast_add] at htel
        have ha : a + d₀ ≤ d₀ := Nat.cast_le.mp htel
        have ha0 : a = 0 := by omega
        subst ha0
        rfl
    exact le_antisymm hle0 bot_le

end FiniteSingularAndOrderDescent

/-! ### 4. Zero-Hypothesis Ground Realizations ($\ell = 11$, $\mathbb{Z}/11$, $\mathbb{Z}/121$)
& Sharpness Suite -/

section GroundAndSharpness

/-- **Zero-Hypothesis Ground Realization at $\ell = 11$ on $\mathbb{Z}/11\mathbb{Z}$ and
$\mathbb{Z}/121\mathbb{Z}$**:
1. Certifies exact integral telescoping $([\sigma] - 1) D_\sigma = d - N_\sigma$ with
   $D_\sigma \ne 0$ on both $\mathbb{Z}[\mathbb{Z}/11\mathbb{Z}]$ and
   $\mathbb{Z}[\mathbb{Z}/121\mathbb{Z}]$.
2. Certifies tame primes $727, 1453 \equiv 1 \pmod{121}$ and squarefree tame conductor
   $727 \cdot 1453 = 1056331$ at level $11^2 = 121$.
3. Certifies bijectivity of $\varphi_q^{\mathrm{fs}}$ on $\mathbb{Z}/121\mathbb{Z}$ for the
   cyclotomic Euler factor $P_q(X) = 1 - X$ and explicit quotient $Q_q(X) = X - 1$ for
   $P_q(X) = 1 - 2 X + 727^2 X^2$ in $(\mathbb{Z}/121\mathbb{Z})[X]$.
4. Certifies exact $\mathbb{Z}/121\mathbb{Z}$ divisibility/order duality and a concrete
   order-of-vanishing descent from $\kappa_0 = 11$ ($\mathrm{ind}_{11} = 1$,
   $\mathrm{ord}_{11} = 1$) to the primitive class $\kappa_1 = 1$ ($\mathrm{ind}_{11} = 0$,
   $\mathrm{ord}_{11} = 2$).
5. Certifies Galois invariance modulo $11$ of $\kappa(23) = D_{23}(c(23))$ on
   $\mathbb{Z}/11\mathbb{Z}$. -/
theorem kolyDer_ground_ell11_zmod11_zmod121 :
    let σ11 : Multiplicative (ZMod 11) := Multiplicative.ofAdd (1 : ZMod 11)
    let σ121 : Multiplicative (ZMod 121) := Multiplicative.ofAdd (1 : ZMod 121)
    ((MonoidAlgebra.single σ11 (1 : ℤ) - 1) * kolyDerDerivElem σ11 11 =
        (11 : ℤ) • (1 : MonoidAlgebra ℤ (Multiplicative (ZMod 11))) - kolyDerNormElem σ11 11 ∧
      kolyDerDerivElem σ11 11 ≠ 0) ∧
      ((MonoidAlgebra.single σ121 (1 : ℤ) - 1) * kolyDerDerivElem σ121 121 =
        (121 : ℤ) • (1 : MonoidAlgebra ℤ (Multiplicative (ZMod 121))) -
          kolyDerNormElem σ121 121 ∧
        kolyDerDerivElem σ121 121 ≠ 0) ∧
      (normCompIsTamePrime 3 5 11 2 727 ∧ normCompIsTamePrime 3 5 11 2 1453 ∧
        normCompIsTameConductor 3 5 11 2 (727 * 1453)) ∧
      (Function.Bijective
          (kolyDerFiniteSingularMap (R := ZMod 121)
            (normCompCyclotomicEulerPoly (1 : ZMod 121) 1)
            LinearMap.id (LinearEquiv.refl (ZMod 121) (ZMod 121))) ∧
        kolyDerQuotEulerPoly (normCompEulerFactorPoly (2 : ZMod 121) 727 2) =
          Polynomial.X - 1) ∧
      (kolyDerDivIndex 11 (11 : ZMod 121) = 1 ∧
        kolyDerOrdEll 11 (11 : ZMod 121) = 1 ∧
        kolyDerDivIndex 11 (1 : ZMod 121) = 0 ∧
        kolyDerOrdEll 11 (1 : ZMod 121) = 2) ∧
      (∀ x : MonoidAlgebra (ZMod 11) (Multiplicative (ZMod 11)),
        kolyDerCastAlg (R := ZMod 11) (kolyDerNormElem σ11 11) • x = 0 →
        MonoidAlgebra.single σ11 (1 : ZMod 11) •
            (kolyDerCastAlg (R := ZMod 11) (kolyDerDerivElem σ11 11) • x) =
          kolyDerCastAlg (R := ZMod 11) (kolyDerDerivElem σ11 11) • x) := by
  dsimp only
  set σ11 : Multiplicative (ZMod 11) := Multiplicative.ofAdd (1 : ZMod 11)
  set σ121 : Multiplicative (ZMod 121) := Multiplicative.ofAdd (1 : ZMod 121)
  have hσ11 : σ11 ^ 11 = 1 := by
    change Multiplicative.ofAdd ((11 : ℕ) • (1 : ZMod 11)) = Multiplicative.ofAdd (0 : ZMod 11)
    rw [nsmul_eq_mul, mul_one, ZMod.natCast_self]
  have hσ121 : σ121 ^ 121 = 1 := by
    change Multiplicative.ofAdd ((121 : ℕ) • (1 : ZMod 121)) = Multiplicative.ofAdd (0 : ZMod 121)
    rw [nsmul_eq_mul, mul_one, ZMod.natCast_self]
  have hd11_ne : kolyDerDerivElem σ11 11 ≠ 0 := by
    intro h0
    let ε := MonoidAlgebra.liftNCRingHom (RingHom.id ℤ)
      (1 : Multiplicative (ZMod 11) →* ℤ) (fun _ _ ↦ Commute.all _ _)
    have h1 := congrArg ε h0
    simp only [ε, kolyDerDerivElem, map_sum, MonoidAlgebra.liftNCRingHom_single, RingHom.id_apply,
      MonoidHom.one_apply, mul_one, map_zero] at h1
    exact (by decide : (∑ i ∈ Finset.range 11, (i : ℤ)) ≠ 0) h1
  have hd121_ne : kolyDerDerivElem σ121 121 ≠ 0 := by
    intro h0
    let ε := MonoidAlgebra.liftNCRingHom (RingHom.id ℤ)
      (1 : Multiplicative (ZMod 121) →* ℤ) (fun _ _ ↦ Commute.all _ _)
    have h1 := congrArg ε h0
    simp only [ε, kolyDerDerivElem, map_sum, MonoidAlgebra.liftNCRingHom_single, RingHom.id_apply,
      MonoidHom.one_apply, mul_one, map_zero] at h1
    have hpos : (0 : ℤ) < ∑ i ∈ Finset.range 121, (i : ℤ) := by
      have hterm : (1 : ℤ) ≤ ∑ i ∈ Finset.range 121, (i : ℤ) :=
        Finset.single_le_sum (f := fun i : ℕ ↦ (i : ℤ)) (fun i _ ↦ Int.natCast_nonneg i)
          (Finset.mem_range.mpr (by norm_num : 1 < 121))
      omega
    omega
  have h727 : normCompIsTamePrime 3 5 11 2 727 := by
    refine ⟨by norm_num, by norm_num, ?_⟩
    rw [Nat.ModEq]; norm_num
  have h1453 : normCompIsTamePrime 3 5 11 2 1453 := by
    refine ⟨by norm_num, by norm_num, ?_⟩
    rw [Nat.ModEq]; norm_num
  have hcond727 := (normComp_tameConductor_basic_api 3 5 11 2).2.1 727 h727
  have hcond_prod :=
    ((normComp_tameConductor_basic_api 3 5 11 2).2.2.1 727 1453 hcond727 h1453
      (by norm_num)).2.1
  have hfs_bij : Function.Bijective
      (kolyDerFiniteSingularMap (R := ZMod 121)
        (normCompCyclotomicEulerPoly (1 : ZMod 121) 1)
        LinearMap.id (LinearEquiv.refl (ZMod 121) (ZMod 121))) :=
    (kolyDer_finiteSingularMap_bijective_and_reciprocity
      (R := ZMod 121) LinearMap.id (LinearEquiv.refl (ZMod 121) (ZMod 121))).1
      1 1 (by simp)
  have hQ727 : kolyDerQuotEulerPoly (normCompEulerFactorPoly (2 : ZMod 121) 727 2) =
      Polynomial.X - 1 := by
    have h727_mod : (((727 : ℕ) : ZMod 121) ^ 2) = 1 := by
      change ((727 ^ 2 : ℕ) : ZMod 121) = ((1 : ℕ) : ZMod 121)
      rw [ZMod.natCast_eq_natCast_iff, Nat.ModEq]
      norm_num
    have hev : (normCompEulerFactorPoly (2 : ZMod 121) 727 2).eval 1 = 0 := by
      rw [normComp_eulerFactorPoly_eval_one, h727_mod]
      ring
    have hspec := (kolyDer_quotEulerPoly_spec (R := ZMod 121) 1 2 0 0 727 2).2.2.2.1 hev
    rw [hspec, h727_mod, map_one, one_mul]
  let _ : Fact (Nat.Prime 11) := ⟨by decide⟩
  have hapi11 := (kolyDer_ordEll_and_divIndex_api.{0, 0} 11).2.2.2 (n := 2)
  have h11_spec := hapi11 (11 : ZMod (11 ^ 2)) (by decide)
  have h1_spec := hapi11 (1 : ZMod (11 ^ 2)) (by decide)
  have hpad11 : (11 : ZMod (11 ^ 2)).val.factorization 11 = 1 := by
    change (11 : ℕ).factorization 11 = 1
    exact (by decide : Nat.Prime 11).factorization_self
  have hpad1 : (1 : ZMod (11 ^ 2)).val.factorization 11 = 0 := by
    change (1 : ℕ).factorization 11 = 0
    simp
  have hdiv11 : kolyDerDivIndex 11 (11 : ZMod 121) = 1 := by
    change kolyDerDivIndex 11 (11 : ZMod (11 ^ 2)) = 1
    rw [h11_spec.1, hpad11]; rfl
  have hord11 : kolyDerOrdEll 11 (11 : ZMod 121) = 1 := by
    change kolyDerOrdEll 11 (11 : ZMod (11 ^ 2)) = 1
    rw [h11_spec.2.1, hpad11]; rfl
  have hdiv1 : kolyDerDivIndex 11 (1 : ZMod 121) = 0 := by
    change kolyDerDivIndex 11 (1 : ZMod (11 ^ 2)) = 0
    rw [h1_spec.1, hpad1]; rfl
  have hord1 : kolyDerOrdEll 11 (1 : ZMod 121) = 2 := by
    change kolyDerOrdEll 11 (1 : ZMod (11 ^ 2)) = 2
    rw [h1_spec.2.1, hpad1]; rfl
  refine ⟨⟨(kolyDer_telescoping_identity σ11 11 hσ11).1, hd11_ne⟩,
    ⟨(kolyDer_telescoping_identity σ121 121 hσ121).1, hd121_ne⟩,
    ⟨h727, h1453, hcond_prod⟩, ⟨hfs_bij, hQ727⟩,
    ⟨hdiv11, hord11, hdiv1, hord1⟩, ?_⟩
  intro x hNx
  apply sub_eq_zero.mp
  have hsub : MonoidAlgebra.single σ11 (1 : ZMod 11) •
      (kolyDerCastAlg (R := ZMod 11) (kolyDerDerivElem σ11 11) • x) -
      kolyDerCastAlg (R := ZMod 11) (kolyDerDerivElem σ11 11) • x =
      ((MonoidAlgebra.single σ11 (1 : ZMod 11) - 1) *
        kolyDerCastAlg (R := ZMod 11) (kolyDerDerivElem σ11 11)) • x := by
    rw [sub_mul, one_mul, sub_smul, mul_smul]
  rw [hsub]
  have htel := congrArg (kolyDerCastAlg (R := ZMod 11))
    (kolyDer_telescoping_identity σ11 11 hσ11).1
  simp only [map_mul, map_sub, map_one, kolyDer_castAlg_single, Int.cast_one, map_zsmul] at htel
  have h11z : (((11 : ℕ) : ℤ) •
      (1 : MonoidAlgebra (ZMod 11) (Multiplicative (ZMod 11)))) = 0 := by
    rw [natCast_zsmul, ← Nat.cast_smul_eq_nsmul (ZMod 11),
      show ((11 : ℕ) : ZMod 11) = 0 by decide, zero_smul]
  rw [htel, h11z, zero_sub, neg_smul, hNx, neg_zero]

/-- **Sharpness Suite for Kolyvagin Derivatives & Finite–Singular Comparison**:
proves three sharp obstructions at $\ell = 11$:
1. when $11 \nmid d_q$ ($d_q = 5$ on $\mathbb{Z}/5\mathbb{Z}$ over $\mathbb{Z}/11\mathbb{Z}$),
   $([\sigma_q] - 1) D_q(1) \ne 0$, breaking Galois invariance;
2. when $P_q(1) = 2 \ne 0$ in $\mathbb{Z}/11\mathbb{Z}$ (even with $11 \mid d_q$), a class with
   $N_q(c) = P_q(1) \cdot 1$ fails Galois invariance: $([\sigma_q] - 1) D_q(c) \ne 0$;
3. when $Q_q(1) = 11 \in \mathbb{Z}/121\mathbb{Z}$ is a non-unit, $\varphi_q^{\mathrm{fs}}$ fails
   injectivity and strictly drops $\mathrm{ord}_{11}$ from $1$ to $0$. -/
theorem kolyDer_sharpness_suite :
    let σ5 : Multiplicative (ZMod 5) := Multiplicative.ofAdd (1 : ZMod 5)
    let σ11 : Multiplicative (ZMod 11) := Multiplicative.ofAdd (1 : ZMod 11)
    let P_nonunit : (ZMod 121)[X] := normCompCyclotomicEulerPoly (11 : ZMod 121) 1
    let φ_bad : ZMod 121 →ₗ[ZMod 121] ZMod 121 :=
      kolyDerFiniteSingularMap P_nonunit LinearMap.id (LinearEquiv.refl (ZMod 121) (ZMod 121))
    (MonoidAlgebra.single σ5 (1 : ZMod 11) *
        kolyDerCastAlg (R := ZMod 11) (kolyDerDerivElem σ5 5) ≠
      kolyDerCastAlg (R := ZMod 11) (kolyDerDerivElem σ5 5)) ∧
      (∀ c : MonoidAlgebra (ZMod 11) (Multiplicative (ZMod 11)),
        kolyDerCastAlg (R := ZMod 11) (kolyDerNormElem σ11 11) * c =
          MonoidAlgebra.single (1 : Multiplicative (ZMod 11)) (2 : ZMod 11) →
        MonoidAlgebra.single σ11 (1 : ZMod 11) *
            (kolyDerCastAlg (R := ZMod 11) (kolyDerDerivElem σ11 11) * c) ≠
          kolyDerCastAlg (R := ZMod 11) (kolyDerDerivElem σ11 11) * c) ∧
      (¬ Function.Injective φ_bad ∧
        φ_bad (11 : ZMod 121) = 0 ∧
        kolyDerOrdEll 11 (φ_bad (11 : ZMod 121)) < kolyDerOrdEll 11 (11 : ZMod 121)) := by
  dsimp only
  set σ5 : Multiplicative (ZMod 5) := Multiplicative.ofAdd (1 : ZMod 5)
  set σ11 : Multiplicative (ZMod 11) := Multiplicative.ofAdd (1 : ZMod 11)
  have hσ5 : σ5 ^ 5 = 1 := by
    change Multiplicative.ofAdd ((5 : ℕ) • (1 : ZMod 5)) = Multiplicative.ofAdd (0 : ZMod 5)
    rw [nsmul_eq_mul, mul_one, ZMod.natCast_self]
  have hσ11 : σ11 ^ 11 = 1 := by
    change Multiplicative.ofAdd ((11 : ℕ) • (1 : ZMod 11)) = Multiplicative.ofAdd (0 : ZMod 11)
    rw [nsmul_eq_mul, mul_one, ZMod.natCast_self]
  have hfail_deg : MonoidAlgebra.single σ5 (1 : ZMod 11) *
      kolyDerCastAlg (R := ZMod 11) (kolyDerDerivElem σ5 5) ≠
      kolyDerCastAlg (R := ZMod 11) (kolyDerDerivElem σ5 5) := by
    intro heq
    have hsub : (MonoidAlgebra.single σ5 (1 : ZMod 11) - 1) *
        kolyDerCastAlg (R := ZMod 11) (kolyDerDerivElem σ5 5) = 0 := by
      rw [sub_mul, one_mul, heq, sub_self]
    have htel := congrArg (kolyDerCastAlg (R := ZMod 11))
      (kolyDer_telescoping_identity σ5 5 hσ5).1
    simp only [map_mul, map_sub, map_one, kolyDer_castAlg_single, Int.cast_one, map_zsmul] at htel
    rw [htel] at hsub
    have h0_eq : (((5 : ℕ) : ℤ) • (1 : MonoidAlgebra (ZMod 11) (Multiplicative (ZMod 5)))) =
        kolyDerCastAlg (R := ZMod 11) (kolyDerNormElem σ5 5) := sub_eq_zero.mp hsub
    -- Evaluate at the nontrivial 5th-root-of-unity character χ : ZMod 5 →* (ZMod 11)ˣ with χ(1) = 4
    let χ : Multiplicative (ZMod 5) →* ZMod 11 :=
      { toFun := fun g ↦ (4 : ZMod 11) ^ (Multiplicative.toAdd g).val
        map_one' := by simp
        map_mul' := fun a b ↦ by
          change (4 : ZMod 11) ^ (Multiplicative.toAdd a + Multiplicative.toAdd b).val =
            (4 : ZMod 11) ^ (Multiplicative.toAdd a).val *
              (4 : ZMod 11) ^ (Multiplicative.toAdd b).val
          rw [← pow_add, ZMod.val_add]
          have h45 : (4 : ZMod 11) ^ 5 = 1 := by decide
          have hdiv := (Nat.div_add_mod ((Multiplicative.toAdd a).val +
            (Multiplicative.toAdd b).val) 5).symm
          conv_rhs => rw [hdiv]
          rw [pow_add, pow_mul, h45, one_pow, one_mul] }
    let evalχ := MonoidAlgebra.liftNCRingHom (RingHom.id (ZMod 11)) χ (fun _ _ ↦ Commute.all _ _)
    have hχ_eq := congrArg evalχ h0_eq
    have hL : evalχ (((5 : ℕ) : ℤ) • (1 : MonoidAlgebra (ZMod 11) (Multiplicative (ZMod 5)))) =
        (5 : ZMod 11) := by
      rw [map_zsmul, map_one]
      decide
    have hR : evalχ (kolyDerCastAlg (R := ZMod 11) (kolyDerNormElem σ5 5)) = 0 := by
      rw [(kolyDer_prodDerivElem_api (R := ZMod 11) (fun _ ↦ σ5) (fun _ ↦ 5)).2.2.2 σ5 5 |>.1,
        map_sum]
      have hterm : ∀ i ∈ Finset.range 5,
          evalχ (MonoidAlgebra.single (σ5 ^ i) (1 : ZMod 11)) = (4 : ZMod 11) ^ i := by
        intro i hi
        have hi5 : i < 5 := Finset.mem_range.mp hi
        simp only [evalχ, MonoidAlgebra.liftNCRingHom_single, RingHom.id_apply, one_mul, χ,
          MonoidHom.coe_mk, OneHom.coe_mk]
        congr 1
        have hadd : Multiplicative.toAdd (σ5 ^ i) = (i : ZMod 5) := by
          simp [σ5, nsmul_eq_mul]
        rw [hadd, ZMod.val_natCast_of_lt hi5]
      rw [Finset.sum_congr rfl hterm]
      decide
    rw [hL, hR] at hχ_eq
    exact (by decide : (5 : ZMod 11) ≠ 0) hχ_eq
  have hfail_P1 : ∀ c : MonoidAlgebra (ZMod 11) (Multiplicative (ZMod 11)),
      kolyDerCastAlg (R := ZMod 11) (kolyDerNormElem σ11 11) * c =
        MonoidAlgebra.single (1 : Multiplicative (ZMod 11)) (2 : ZMod 11) →
      MonoidAlgebra.single σ11 (1 : ZMod 11) *
          (kolyDerCastAlg (R := ZMod 11) (kolyDerDerivElem σ11 11) * c) ≠
        kolyDerCastAlg (R := ZMod 11) (kolyDerDerivElem σ11 11) * c := by
    intro c hNc heq
    have hsub : ((MonoidAlgebra.single σ11 (1 : ZMod 11) - 1) *
        kolyDerCastAlg (R := ZMod 11) (kolyDerDerivElem σ11 11)) * c = 0 := by
      rw [sub_mul, one_mul, sub_mul, mul_assoc, heq, sub_self]
    have htel := congrArg (kolyDerCastAlg (R := ZMod 11))
      (kolyDer_telescoping_identity σ11 11 hσ11).1
    simp only [map_mul, map_sub, map_one, kolyDer_castAlg_single, Int.cast_one, map_zsmul] at htel
    have h11z : (((11 : ℕ) : ℤ) •
        (1 : MonoidAlgebra (ZMod 11) (Multiplicative (ZMod 11)))) = 0 := by
      rw [natCast_zsmul, ← Nat.cast_smul_eq_nsmul (ZMod 11),
        show ((11 : ℕ) : ZMod 11) = 0 by decide, zero_smul]
    rw [htel, h11z, zero_sub, neg_mul, hNc, neg_eq_zero] at hsub
    have h1 := congrArg (MonoidAlgebra.liftNCRingHom (RingHom.id (ZMod 11))
      (1 : Multiplicative (ZMod 11) →* ZMod 11) (fun _ _ ↦ Commute.all _ _)) hsub
    simp only [MonoidAlgebra.liftNCRingHom_single, RingHom.id_apply, MonoidHom.one_apply, mul_one,
      map_zero] at h1
    exact (by decide : (2 : ZMod 11) ≠ 0) h1
  set P_nonunit : (ZMod 121)[X] := normCompCyclotomicEulerPoly (11 : ZMod 121) 1
  set φ_bad : ZMod 121 →ₗ[ZMod 121] ZMod 121 :=
    kolyDerFiniteSingularMap P_nonunit LinearMap.id (LinearEquiv.refl (ZMod 121) (ZMod 121))
  have hφ_apply : ∀ z : ZMod 121, φ_bad z = (-11 : ZMod 121) * z := by
    intro z
    simp only [φ_bad, kolyDerFiniteSingularMap, P_nonunit,
      (kolyDer_quotEulerPoly_spec (R := ZMod 121) 1 0 (11 : ZMod 121) 1 0 0).2.2.2.2,
      mul_one, map_neg, aeval_C, LinearMap.comp_apply, LinearEquiv.refl_toLinearMap,
      LinearMap.id_apply, LinearMap.neg_apply, Module.algebraMap_end_apply, smul_eq_mul, neg_mul]
  have hφ11 : φ_bad (11 : ZMod 121) = 0 := by rw [hφ_apply]; decide
  have hnot_inj : ¬ Function.Injective φ_bad := by
    intro hinj
    have h11_eq : (11 : ZMod 121) = 0 := hinj (hφ11.trans (map_zero φ_bad).symm)
    exact (by decide : (11 : ZMod 121) ≠ 0) h11_eq
  have hord_drop : kolyDerOrdEll 11 (φ_bad (11 : ZMod 121)) <
      kolyDerOrdEll 11 (11 : ZMod 121) := by
    rw [hφ11, kolyDer_ordEll_zero, kolyDer_ground_ell11_zmod11_zmod121.2.2.2.2.1.2.1]
    exact zero_lt_one
  exact ⟨hfail_deg, hfail_P1, hnot_inj, hφ11, hord_drop⟩

end GroundAndSharpness

end PaperLib.NumberTheory.Automorphic.SiegelThreefold
