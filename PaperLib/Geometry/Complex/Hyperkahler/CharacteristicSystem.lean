/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Complex.Hyperkahler.Invariants

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Hyper-Kähler Line-Bundle Euler Characteristics and Hitchin--Sawon Bound

Conditional consequences of line-bundle Hirzebruch--Riemann--Roch and Jiang's $\mathrm{tp}_{2k}$
decomposition on compact hyper-Kähler manifolds equipped with a characteristic compatibility
package `IsHyperkahlerCharacteristic`:
(1) holomorphic Euler characteristic identities ($\chi(X, \mathbb{C}) = n + 1$, dualization
invariance, and quadratic tensor-power scaling) deduced conditionally from line-bundle
Hirzebruch--Riemann--Roch;
(2) the Hitchin--Sawon square-root Todd bound `aX < 1` for `1 < hyperkahlerHalfDim E`, deduced
conditionally from symplectic wedge-to-sum conversion and Jiang's $\mathrm{tp}_{2k}$ decomposition
and positivity; and
(3) determination of `(aX, pRR, qRR)` for any characteristic package with `n = 1`, `cX = 1`, and
`mX = 2`.

## Main results
- `PaperLib.ComplexManifold.holomorphicEulerChar_eq`,
  `PaperLib.ComplexManifold.eulerChar_dual`,
  `PaperLib.ComplexManifold.eulerChar_npow`: conditional line-bundle Hirzebruch--Riemann--Roch
  identities.
- `PaperLib.ComplexManifold.ax_lt_one`: conditional Hitchin--Sawon square-root Todd bound
  `aX < 1` for `1 < hyperkahlerHalfDim E`.
- `PaperLib.ComplexManifold.isHyperkahlerCharacteristic_halfDim_one_eq`: invariant relations
  `aX = 1`, `pRR = C (1 / 2) * X + 2`, and `qRR = chebyshevSecondShift ℚ 1` for any
  characteristic compatibility package with `hyperkahlerHalfDim E = 1`, `cX = 1`, and `mX = 2`.

## References
- A. Beauville, *Variétés Kähleriennes dont la première classe de Chern est nulle*,
  J. Differential Geom. **18** (1983), 755--782, Thm. 5.
- A. Fujiki, *On the de Rham cohomology group of a compact Kähler symplectic manifold*,
  Adv. Stud. Pure Math. **10** (1987), 105--165, Thm. 4.7.
- D. Huybrechts, *Compact hyperkähler manifolds: basic results*, Invent. Math. **135** (1999),
  63--113, Thm. 3.11; and *Compact Hyperkähler Manifolds*, Universitext, Springer, 2003,
  Cor. 23.17.
- N. Hitchin and J. Sawon, *Curvature and characteristic numbers of hyper-Kähler manifolds*,
  Duke Math. J. **106** (2001), 599--615, Section 6.
- M. Nieper-Wißkirchen, *Hirzebruch--Riemann--Roch formulae on irreducible symplectic Kähler
  manifolds*, J. Algebraic Geom. **12** (2003), 715--739, Def. 17, Prop. 10, Thm. 5.2.
- C. Jiang, *Positivity of Riemann--Roch polynomials and Todd classes of hyperkähler manifolds*,
  J. Algebraic Geom. **32** (2023), 239--269, Prop. 2.3, Lem. 2.4(2), Cor. 4.4, Thm. 5.1,
  Cor. 5.2, Cor. 5.5.
-/

public section
noncomputable section

namespace PaperLib

open AlgebraicGeometry.Kollar (HolomorphicLineBundle HermitianLineMetric)
open ComplexManifold
open Module Polynomial
open TauCeti (deRhamCohomology holomorphicEulerChar)
open scoped ContDiff DirectSum Manifold TauCeti.ComplexManifold

namespace ComplexManifold

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ∞ X] [T2Space X] [CompactSpace X]

/-! ### 1. Conditional line-bundle Hirzebruch--Riemann--Roch consequences -/

section LineBundleHRR

/-- Conditional holomorphic Euler characteristic $\chi(X, \mathbb{C}) = n + 1$ deduced from the
line-bundle Hirzebruch--Riemann--Roch identity. -/
theorem holomorphicEulerChar_eq {h : IsCompactHyperkahler E X} {L} {cX : ℚ} {pRR : ℚ[X]}
    {c₂ : deRhamCohomology 𝓘(ℝ, E) X 4}
    {chEven : (k : ℕ) → deRhamCohomology 𝓘(ℝ, E) X (4 * k)}
    {mX aX : ℚ} {qRR : ℚ[X]}
    (hc : IsHyperkahlerCharacteristic E X h L cX pRR c₂ chEven mX aX qRR)
    (hrr : ∀ (B : HolomorphicLineBundle E X) (hB : HermitianLineMetric B),
      (holomorphicLineBundleEulerChar E X B : ℝ) =
        (qRR.map (algebraMap ℚ ℝ)).eval
          (nieperWisskirchenQuotient E X c₂ (lineBundleChernDR hB))) :
    holomorphicEulerChar E X ℂ = (hyperkahlerHalfDim E : ℤ) + 1 := by
  have htriv := hrr (HolomorphicLineBundle.trivial E X) (HermitianLineMetric.trivial E X)
  rw [holomorphicLineBundleEulerChar_trivial, lineBundleChernDR_trivial] at htriv
  have hlam0 : nieperWisskirchenQuotient E X c₂ 0 = 0 := by
    simpa using hc.lam_smul 0 (0 : deRhamCohomology 𝓘(ℝ, E) X 2)
  rw [hlam0] at htriv
  have h0 : (0 : ℝ) = algebraMap ℚ ℝ 0 := (map_zero _).symm
  rw [h0, Polynomial.eval_map, Polynomial.eval₂_hom, qrrPoly_eval_zero hc] at htriv
  have hreal : (holomorphicEulerChar E X ℂ : ℝ) = (((hyperkahlerHalfDim E : ℤ) + 1 : ℤ) : ℝ) := by
    simpa using htriv
  exact Int.cast_injective hreal

/-- Conditional dualization invariance $\chi(X, B^\vee) = \chi(X, B)$ for any Hermitian
holomorphic line bundle `(B, hB)` deduced from line-bundle Hirzebruch--Riemann--Roch. -/
theorem eulerChar_dual {h : IsCompactHyperkahler E X} {L} {cX : ℚ} {pRR : ℚ[X]}
    {c₂ : deRhamCohomology 𝓘(ℝ, E) X 4}
    {chEven : (k : ℕ) → deRhamCohomology 𝓘(ℝ, E) X (4 * k)}
    {mX aX : ℚ} {qRR : ℚ[X]}
    (hc : IsHyperkahlerCharacteristic E X h L cX pRR c₂ chEven mX aX qRR)
    (hrr : ∀ (B : HolomorphicLineBundle E X) (hB : HermitianLineMetric B),
      (holomorphicLineBundleEulerChar E X B : ℝ) =
        (qRR.map (algebraMap ℚ ℝ)).eval
          (nieperWisskirchenQuotient E X c₂ (lineBundleChernDR hB)))
    (B : HolomorphicLineBundle E X) (hB : HermitianLineMetric B) :
    holomorphicLineBundleEulerChar E X B.dual = holomorphicLineBundleEulerChar E X B := by
  have hdual := hrr B.dual hB.dual
  have hbase := hrr B hB
  rw [lineBundleChernDR_dual hB, ← neg_one_smul ℝ (lineBundleChernDR hB), hc.lam_smul,
    neg_one_sq, one_mul] at hdual
  exact Int.cast_injective (hdual.trans hbase.symm)

/-- Conditional quadratic scaling $\chi(X, B^{\otimes m}) =
Q_{RR}(m^2 \lambda(c_1^{\mathrm{dR}}(B, h_B)))$ for tensor powers of a Hermitian holomorphic
line bundle deduced from line-bundle Hirzebruch--Riemann--Roch. -/
theorem eulerChar_npow {h : IsCompactHyperkahler E X} {L} {cX : ℚ} {pRR : ℚ[X]}
    {c₂ : deRhamCohomology 𝓘(ℝ, E) X 4}
    {chEven : (k : ℕ) → deRhamCohomology 𝓘(ℝ, E) X (4 * k)}
    {mX aX : ℚ} {qRR : ℚ[X]}
    (hc : IsHyperkahlerCharacteristic E X h L cX pRR c₂ chEven mX aX qRR)
    (hrr : ∀ (B : HolomorphicLineBundle E X) (hB : HermitianLineMetric B),
      (holomorphicLineBundleEulerChar E X B : ℝ) =
        (qRR.map (algebraMap ℚ ℝ)).eval
          (nieperWisskirchenQuotient E X c₂ (lineBundleChernDR hB)))
    (B : HolomorphicLineBundle E X) (hB : HermitianLineMetric B) (m : ℕ) :
    (holomorphicLineBundleEulerChar E X (B.npow m) : ℝ) =
      (qRR.map (algebraMap ℚ ℝ)).eval
        ((m : ℝ) ^ 2 * nieperWisskirchenQuotient E X c₂ (lineBundleChernDR hB)) := by
  have hm := hrr (B.npow m) (hB.npow m)
  rwa [lineBundleChernDR_npow hB m, hc.lam_smul] at hm

end LineBundleHRR

/-! ### 2. Conditional Hitchin--Sawon bound and half-dimension one specialization -/

section HitchinSawonAndLowDim

/-- Conditional **Hitchin--Sawon square-root Todd bound** `aX < 1` for $n > 1$
(`1 < hyperkahlerHalfDim E`), deduced from `IsHyperkahlerCharacteristic`, positivity of
$\lambda(\sigma + \bar{\sigma})$, symplectic wedge-to-sum conversion, and Jiang's
$\mathrm{tp}_{2k}$ decomposition and positivity.

Reference: N. Hitchin and J. Sawon, *Curvature and characteristic numbers of hyper-Kähler
manifolds*, Duke Math. J. **106** (2001), 599--615, Section 6; C. Jiang, *Positivity of
Riemann--Roch polynomials and Todd classes of hyperkähler manifolds*, J. Algebraic Geom. **32**
(2023), 239--269, Corollary 5.5. -/
theorem ax_lt_one {h : IsCompactHyperkahler E X} {L} {cX : ℚ} {pRR : ℚ[X]}
    {c₂ : deRhamCohomology 𝓘(ℝ, E) X 4}
    {chEven : (k : ℕ) → deRhamCohomology 𝓘(ℝ, E) X (4 * k)}
    {mX aX : ℚ} {qRR : ℚ[X]}
    (hc : IsHyperkahlerCharacteristic E X h L cX pRR c₂ chEven mX aX qRR)
    (hn : 1 < hyperkahlerHalfDim E)
    (hlam_pos : ∀ (σ : HolomorphicTwoForm E X) (hσ : IsHolomorphicSymplectic σ),
      0 < nieperWisskirchenQuotient E X c₂ (symplecticRealSumClass σ hσ.isClosed))
    (hconv : ∀ (σ : HolomorphicTwoForm E X) (hσ : IsHolomorphicSymplectic σ) (i j : ℕ),
      i + j ≤ hyperkahlerHalfDim E →
      deRhamAlgebraTopIntegral E X
        (DirectSum.of _ (4 * i) (toddHalfEvenOfCh E X (hyperkahlerHalfDim E) chEven i) *
         DirectSum.of _ (4 * j) (toddHalfEvenOfCh E X (hyperkahlerHalfDim E) chEven j) *
         (DirectSum.of _ 4 (symplecticWedgeConjClass σ hσ.isClosed)) ^
           (hyperkahlerHalfDim E - i - j)) =
        (((hyperkahlerHalfDim E - i - j).factorial : ℝ) ^ 2 /
          ((2 * (hyperkahlerHalfDim E - i - j)).factorial : ℝ)) *
          deRhamAlgebraTopIntegral E X
            (DirectSum.of _ (4 * i) (toddHalfEvenOfCh E X (hyperkahlerHalfDim E) chEven i) *
             DirectSum.of _ (4 * j) (toddHalfEvenOfCh E X (hyperkahlerHalfDim E) chEven j) *
             (DirectSum.of _ 2 (symplecticRealSumClass σ hσ.isClosed)) ^
               (2 * (hyperkahlerHalfDim E - i - j))))
    (hnonneg : ∀ (σ : HolomorphicTwoForm E X) (hσ : IsHolomorphicSymplectic σ) (k : ℕ),
      k ≤ hyperkahlerHalfDim E / 2 →
      0 ≤ deRhamAlgebraTopIntegral E X
        ((DirectSum.of _ (4 * k)
          (jiangTpClass E X (hyperkahlerHalfDim E)
            (toddHalfEvenOfCh E X (hyperkahlerHalfDim E) chEven) σ hσ.isClosed
            (nieperWisskirchenQuotient E X c₂ (symplecticRealSumClass σ hσ.isClosed)) k)) ^ 2 *
         (DirectSum.of _ 4 (symplecticWedgeConjClass σ hσ.isClosed)) ^
           (hyperkahlerHalfDim E - 2 * k)))
    (hexp : ∀ (σ : HolomorphicTwoForm E X) (hσ : IsHolomorphicSymplectic σ) (m : ℕ),
      m ≤ hyperkahlerHalfDim E →
      deRhamAlgebraTopIntegral E X
        (DirectSum.of _ (4 * m) (toddEvenOfCh E X (hyperkahlerHalfDim E) chEven m) *
         (DirectSum.of _ 4 (symplecticWedgeConjClass σ hσ.isClosed)) ^
           (hyperkahlerHalfDim E - m)) =
        ∑ i ∈ Finset.range (m / 2 + 1),
          (((hyperkahlerHalfDim E - m).factorial : ℝ) ^ 2 /
            ((nieperWisskirchenQuotient E X c₂
              (symplecticRealSumClass σ hσ.isClosed)) ^ (m - 2 * i) *
              ((hyperkahlerHalfDim E - 2 * i).factorial : ℝ) ^ 2)) *
            ((Nat.choose (2 * hyperkahlerHalfDim E - 2 * i - m + 1) (m - 2 * i) : ℕ) : ℝ) *
            deRhamAlgebraTopIntegral E X
              ((DirectSum.of _ (4 * i)
                (jiangTpClass E X (hyperkahlerHalfDim E)
                  (toddHalfEvenOfCh E X (hyperkahlerHalfDim E) chEven) σ hσ.isClosed
                  (nieperWisskirchenQuotient E X c₂
                    (symplecticRealSumClass σ hσ.isClosed)) i)) ^ 2 *
               (DirectSum.of _ 4 (symplecticWedgeConjClass σ hσ.isClosed)) ^
                 (hyperkahlerHalfDim E - 2 * i)))
    (hpos1 : ∀ (σ : HolomorphicTwoForm E X) (hσ : IsHolomorphicSymplectic σ),
      0 < deRhamAlgebraTopIntegral E X
        ((DirectSum.of _ 4
          (jiangTpClass E X (hyperkahlerHalfDim E)
            (toddHalfEvenOfCh E X (hyperkahlerHalfDim E) chEven) σ hσ.isClosed
            (nieperWisskirchenQuotient E X c₂ (symplecticRealSumClass σ hσ.isClosed)) 1)) ^ 2 *
         (DirectSum.of _ 4 (symplecticWedgeConjClass σ hσ.isClosed)) ^
           (hyperkahlerHalfDim E - 2))) :
    aX < 1 := by
  set n := hyperkahlerHalfDim E
  have hdim : 2 * finrank ℂ E = 4 * n := by
    have hhalf := two_mul_hyperkahlerHalfDim_eq_finrank h
    omega
  obtain ⟨σ, hσ, -⟩ := h.exists_holomorphicSymplectic
  set lam := nieperWisskirchenQuotient E X c₂ (symplecticRealSumClass σ hσ.isClosed)
  have hlamσ_pos : 0 < lam := hlam_pos σ hσ
  have hlam_zero : nieperWisskirchenQuotient E X c₂ 0 = 0 := by
    have h0 := hc.lam_smul 0 (0 : deRhamCohomology 𝓘(ℝ, E) X 2)
    simpa using h0
  have htop : (n + 1 : ℝ) = deRhamAlgebraTopIntegral E X
      (DirectSum.of _ (4 * n) (toddEvenOfCh E X n chEven n)) := by
    have hq := hc.qRR_eval_lam 0
    have hq_lhs : (qRR.map (algebraMap ℚ ℝ)).eval 0 = (n + 1 : ℝ) := by
      have h0 : (0 : ℝ) = algebraMap ℚ ℝ 0 := (map_zero _).symm
      rw [h0, Polynomial.eval_map, Polynomial.eval₂_hom, qrrPoly_eval_zero hc]
      norm_cast
    rw [hlam_zero, hq_lhs] at hq
    simp only [map_zero, truncatedExp_at_zero, mul_one, map_sum] at hq
    rw [hq]
    refine Finset.sum_eq_single n ?_ ?_
    · intro m _ hm
      exact deRhamAlgebraTopIntegral_of_ne E X (by omega) _
    · intro hn_mem
      exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self n)) hn_mem
  have hexpN := hexp σ hσ n (le_refl n)
  conv_lhs at hexpN =>
    rw [Nat.sub_self, pow_zero, mul_one, ← htop]
  let f : ℕ → ℝ := fun i ↦
    (((n - n).factorial : ℝ) ^ 2 / (lam ^ (n - 2 * i) * ((n - 2 * i).factorial : ℝ) ^ 2)) *
      ((Nat.choose (2 * n - 2 * i - n + 1) (n - 2 * i) : ℕ) : ℝ) *
      deRhamAlgebraTopIntegral E X
        ((DirectSum.of _ (4 * i)
          (jiangTpClass E X n (toddHalfEvenOfCh E X n chEven) σ hσ.isClosed lam i)) ^ 2 *
          (DirectSum.of _ 4 (symplecticWedgeConjClass σ hσ.isClosed)) ^ (n - 2 * i))
  change (n + 1 : ℝ) = ∑ i ∈ Finset.range (n / 2 + 1), f i at hexpN
  have hf_nonneg : ∀ i ∈ Finset.range (n / 2 + 1), 0 ≤ f i := by
    intro i hi
    have hi_le : i ≤ n / 2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hint := hnonneg σ hσ i hi_le
    change 0 ≤ deRhamAlgebraTopIntegral E X
      ((DirectSum.of _ (4 * i)
        (jiangTpClass E X n (toddHalfEvenOfCh E X n chEven) σ hσ.isClosed lam i)) ^ 2 *
        (DirectSum.of _ 4 (symplecticWedgeConjClass σ hσ.isClosed)) ^ (n - 2 * i)) at hint
    dsimp only [f]
    positivity
  have hf1_pos : 0 < f 1 := by
    have hch_pos : 0 < Nat.choose (2 * n - 2 * 1 - n + 1) (n - 2 * 1) :=
      Nat.choose_pos (by omega)
    have hint1 := hpos1 σ hσ
    change 0 < deRhamAlgebraTopIntegral E X
      ((DirectSum.of _ (4 * 1)
        (jiangTpClass E X n (toddHalfEvenOfCh E X n chEven) σ hσ.isClosed lam 1)) ^ 2 *
        (DirectSum.of _ 4 (symplecticWedgeConjClass σ hσ.isClosed)) ^ (n - 2 * 1)) at hint1
    dsimp only [f]
    positivity
  have hof1 : DirectSum.of (deRhamCohomology 𝓘(ℝ, E) X) (4 * 0)
      (deRhamCohomology.const 𝓘(ℝ, E) X 1) = 1 := rfl
  have htp0 : DirectSum.of (deRhamCohomology 𝓘(ℝ, E) X) (4 * 0)
      (jiangTpClass E X n (toddHalfEvenOfCh E X n chEven) σ hσ.isClosed lam 0) = 1 := by
    rw [of_jiangTpClass, Finset.range_one, Finset.sum_singleton]
    simp only [Nat.mul_zero, Nat.sub_zero, pow_zero, one_mul, mul_one, Nat.factorial_zero,
      Nat.cast_one, toddHalfEvenOfCh_zero]
    have hfac_ne : ((n + 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    rw [div_self hfac_ne, one_smul, hof1]
  have hf0 : f 0 = (n + 1 : ℝ) * (aX : ℝ) := by
    dsimp only [f]
    rw [htp0, one_pow, one_mul]
    have hconv0 := hconv σ hσ 0 0 (Nat.zero_le n)
    simp only [Nat.mul_zero, Nat.sub_zero, toddHalfEvenOfCh_zero, hof1, one_mul] at hconv0
    change deRhamAlgebraTopIntegral E X
        ((DirectSum.of _ 4 (symplecticWedgeConjClass σ hσ.isClosed)) ^ n) =
      ((n.factorial : ℝ) ^ 2 / ((2 * n).factorial : ℝ)) *
        deRhamAlgebraTopIntegral E X
          ((DirectSum.of _ 2 (symplecticRealSumClass σ hσ.isClosed)) ^ (2 * n)) at hconv0
    have hpow := hc.topPow_eq_aX_mul_lam_pow (symplecticRealSumClass σ hσ.isClosed)
    change (((2 * n).factorial : ℝ)⁻¹ * deRhamAlgebraTopIntegral E X
        ((DirectSum.of _ 2 (symplecticRealSumClass σ hσ.isClosed)) ^ (2 * n)) =
      (aX : ℝ) * lam ^ n) at hpow
    have hfac2n : ((2 * n).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hfacn : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hpow' : deRhamAlgebraTopIntegral E X
        ((DirectSum.of _ 2 (symplecticRealSumClass σ hσ.isClosed)) ^ (2 * n)) =
        ((2 * n).factorial : ℝ) * (aX : ℝ) * lam ^ n := by
      calc deRhamAlgebraTopIntegral E X
            ((DirectSum.of _ 2 (symplecticRealSumClass σ hσ.isClosed)) ^ (2 * n))
          = ((2 * n).factorial : ℝ) * (((2 * n).factorial : ℝ)⁻¹ *
              deRhamAlgebraTopIntegral E X
                ((DirectSum.of _ 2 (symplecticRealSumClass σ hσ.isClosed)) ^ (2 * n))) := by
            field_simp
        _ = ((2 * n).factorial : ℝ) * ((aX : ℝ) * lam ^ n) := by rw [hpow]
        _ = ((2 * n).factorial : ℝ) * (aX : ℝ) * lam ^ n := by ring
    simp only [Nat.sub_zero, Nat.mul_zero]
    rw [hconv0, hpow']
    have hch : Nat.choose (2 * n - n + 1) n = n + 1 := by
      have h2n : 2 * n - n + 1 = n + 1 := by omega
      rw [h2n, Nat.choose_succ_self_right]
    rw [hch]
    have hlam_ne : lam ≠ 0 := hlamσ_pos.ne'
    have hnn : n - n = 0 := Nat.sub_self n
    rw [hnn, Nat.factorial_zero, Nat.cast_one, one_pow]
    push_cast
    field_simp
  have h0_mem : 0 ∈ Finset.range (n / 2 + 1) := Finset.mem_range.mpr (Nat.succ_pos _)
  have h1_mem : 1 ∈ (Finset.range (n / 2 + 1)).erase 0 :=
    Finset.mem_erase.mpr ⟨by omega, Finset.mem_range.mpr (by omega)⟩
  have hsum_split : ∑ i ∈ Finset.range (n / 2 + 1), f i =
      f 0 + (f 1 + ∑ i ∈ ((Finset.range (n / 2 + 1)).erase 0).erase 1, f i) := by
    rw [← Finset.add_sum_erase _ f h0_mem, ← Finset.add_sum_erase _ f h1_mem]
  have hrem_nonneg : 0 ≤ ∑ i ∈ ((Finset.range (n / 2 + 1)).erase 0).erase 1, f i :=
    Finset.sum_nonneg fun i hi ↦
      hf_nonneg i (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hi))
  have hlt_real : (n + 1 : ℝ) * (aX : ℝ) < (n + 1 : ℝ) := by
    linarith [hexpN, hsum_split, hf0, hf1_pos, hrem_nonneg]
  have hn1_pos : (0 : ℝ) < (n + 1 : ℝ) := by positivity
  have hax_real : (aX : ℝ) < 1 := (mul_lt_iff_lt_one_right hn1_pos).mp hlt_real
  exact_mod_cast hax_real

/-- Any characteristic compatibility package on a compact hyper-Kähler manifold with
`hyperkahlerHalfDim E = 1`, `cX = 1`, and `mX = 2` satisfies `aX = 1`,
`pRR = Polynomial.C (1 / 2 : ℚ) * Polynomial.X + 2`, and `qRR = chebyshevSecondShift ℚ 1`. -/
theorem isHyperkahlerCharacteristic_halfDim_one_eq
    {h : IsCompactHyperkahler E X} {L} {cX : ℚ} {pRR : ℚ[X]}
    {c₂ : deRhamCohomology 𝓘(ℝ, E) X 4}
    {chEven : (k : ℕ) → deRhamCohomology 𝓘(ℝ, E) X (4 * k)}
    {mX aX : ℚ} {qRR : ℚ[X]}
    (hc : IsHyperkahlerCharacteristic E X h L cX pRR c₂ chEven mX aX qRR)
    (hn : hyperkahlerHalfDim E = 1) (hcX : cX = 1) (hmX : mX = 2) :
    aX = 1 ∧ pRR = Polynomial.C (1 / 2 : ℚ) * Polynomial.X + 2 ∧
      qRR = chebyshevSecondShift ℚ 1 := by
  have haX : aX = 1 := by
    have hrel := hc.cX_eq
    rw [hn, hcX, hmX] at hrel
    norm_num [Nat.factorial] at hrel
    linarith
  obtain ⟨hp_deg, hp_coeff, hp_eval0, -⟩ := (isHyperkahlerHRR_iff E X).mp hc.isHyperkahlerHRR
  rw [hn] at hp_deg
  have hp_c1 : pRR.coeff 1 = 1 / 2 := by
    rw [hn, hcX] at hp_coeff
    norm_num [Nat.factorial] at hp_coeff
    exact hp_coeff
  have hp_c0 : pRR.coeff 0 = 2 := by
    rw [Polynomial.coeff_zero_eq_eval_zero, hp_eval0, hn]
    norm_num
  have hp_eq : pRR = Polynomial.C (1 / 2 : ℚ) * Polynomial.X + 2 := by
    ext k
    rcases k with _ | _ | k
    · simpa using hp_c0
    · simpa using hp_c1
    · have hzero : pRR.coeff (k + 2) = 0 :=
        Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hp_deg (by omega))
      rw [hzero]
      simp
  have hq_eq : qRR = chebyshevSecondShift ℚ 1 := by
    rw [hc.qRR_eq_comp, hp_eq, hmX, chebyshevSecondShift_one]
    apply Polynomial.funext
    intro t
    simp only [eval_add, eval_mul, eval_C, eval_X, eval_ofNat, eval_comp]
    ring
  exact ⟨haX, hp_eq, hq_eq⟩

end HitchinSawonAndLowDim

end ComplexManifold

end PaperLib
