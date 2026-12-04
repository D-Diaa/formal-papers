/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.InformationTheory.Coding.KrawtchoukTruncEigenvalue
public import PaperLib.InformationTheory.Coding.McElieceBound

import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Rayleigh Spectral Linear Programming Bounds on Binary Codes

This module formalizes the Rayleigh-quotient spectral dual linear programming bound
(McEliece–Rodemich–Rumsey–Welch / Navon–Samorodnitsky) for binary Hamming codes:

1. **Spectral dual polynomial `spectralDualPoly`**: defines the degree-`(2k + 1)` test polynomial
   `((n - 2x) - z₀) * (∑ j, v j * Real.krawtchoukOrtho 2 n j x)^2` and derives its nonnegative
   binary Krawtchouk expansion via `Real.krawtchoukOrtho_weighted_linear_eq` and
   `Real.krawtchoukEval_mul_krawtchoukEval`.
2. **Rayleigh spectral LP upper bounds**: establishes the algebraic upper bound on
   `hammingLPBound 2 n d` and `maxHammingCodeCard 2 n d` whenever
   `n - 2d < krawtchoukRayleighQuot n k`, together with the `3 k log n` near-Plotkin logarithmic
   bound.
3. **Base-case specialization and concrete evaluations**: Plotkin recovery at `k = 0`, exact
   attainment at `(4, 4, 0)`, sub-Plotkin evaluation at `(9, 4, 1)`, and tightness of the
   spectral distance threshold at `(16, 1, 1)`.

## Main definitions

* `InformationTheory.spectralDualPoly`: degree-`(2k + 1)` spectral dual LP test polynomial.

## Main results

* `InformationTheory.spectralDualPoly_def`, `InformationTheory.spectralDualPoly_zero_right`,
  `InformationTheory.exists_spectralDualPoly_krawtchouk_expansion`: evaluation at `0` and
  nonnegative binary Krawtchouk expansion.
* `InformationTheory.hammingLPBound_two_le_spectral`,
  `InformationTheory.maxHammingCodeCard_two_le_spectral_sum_choose`,
  `InformationTheory.card_le_spectralLPBound_sum_choose`,
  `InformationTheory.maxHammingCodeCard_two_le_spectral`,
  `InformationTheory.card_le_spectralLPBound`: Rayleigh spectral LP upper bounds on `LP_2(n, d)`,
  `A_2(n, d)`, and arbitrary finite binary codes.
* `InformationTheory.log_maxHammingCodeCard_two_le_three_mul_mul_log`,
  `InformationTheory.log_card_le_three_mul_mul_log`: logarithmic `3 k log n` near-Plotkin bounds.
* `InformationTheory.spectralLPBound_zero_le_plotkin`,
  `InformationTheory.spectralLPBound_zero_eq_plotkin`,
  `InformationTheory.maxHammingCodeCard_two_four_four_eq_spectral_zero`,
  `InformationTheory.spectralLPBound_witness_nine_four_one`,
  `InformationTheory.not_log_maxHammingCodeCard_two_sixteen_one_le`: Plotkin base-case recovery,
  attainment, sub-Plotkin evaluation, and threshold tightness.

## References

* R. J. McEliece, E. R. Rodemich, H. Rumsey, and L. R. Welch, *New upper bounds on the rate of a
  code via the Delsarte–MacWilliams inequalities*, IEEE Trans. Inform. Theory **23** (1977),
  157–166, doi:10.1109/tit.1977.1055688.
* M. Navon and A. Samorodnitsky, *Linear programming bounds for codes via a covering argument*,
  Discrete Comput. Geom. **41** (2009), 199–207, doi:10.1007/s00454-008-9128-0.
* M. Plotkin, *Binary codes with specified minimum distance*, IRE Trans. Inform. Theory **6**
  (1960), 445–450, doi:10.1109/tit.1960.1057584.
* F. J. MacWilliams and N. J. A. Sloane, *The Theory of Error-Correcting Codes*, North-Holland,
  Amsterdam, 1977, Chapter 17, ISBN 0-444-85193-3.
* W. C. Huffman and V. Pless, *Fundamentals of Error-Correcting Codes*, Cambridge University Press,
  Cambridge, 2003, ISBN 978-0-521-78280-7.
-/

public section

namespace InformationTheory

open Finset TauCeti

/-! ### 1. Spectral Dual Polynomial and Krawtchouk Positivity -/

section DualPolynomial

/-- The degree-`(2k + 1)` spectral dual linear programming polynomial
`((n - 2x) - z₀) * (∑ j, v j * Real.krawtchoukOrtho 2 n j.1 x) ^ 2`. -/
@[expose] noncomputable def spectralDualPoly (n k : ℕ) (v : Fin (k + 1) → ℝ) (z₀ : ℝ)
    (x : ℕ) : ℝ :=
  ((n : ℝ) - 2 * (x : ℝ) - z₀) *
    (∑ j : Fin (k + 1), v j * Real.krawtchoukOrtho 2 n j.1 x) ^ 2

/-- Definitional expansion of `InformationTheory.spectralDualPoly`. -/
theorem spectralDualPoly_def (n k : ℕ) (v : Fin (k + 1) → ℝ) (z₀ : ℝ) (x : ℕ) :
    spectralDualPoly n k v z₀ x =
      ((n : ℝ) - 2 * (x : ℝ) - z₀) *
        (∑ j : Fin (k + 1), v j * Real.krawtchoukOrtho 2 n j.1 x) ^ 2 :=
  rfl

/-- Evaluation of `InformationTheory.spectralDualPoly` at `x = 0`. -/
@[simp, grind =]
theorem spectralDualPoly_zero_right (n k : ℕ) (v : Fin (k + 1) → ℝ) (z₀ : ℝ) :
    spectralDualPoly n k v z₀ 0 =
      ((n : ℝ) - z₀) * (∑ j : Fin (k + 1), v j * Real.sqrt (n.choose j.1)) ^ 2 := by
  simp [spectralDualPoly_def, Real.krawtchoukOrtho_zero_wt (by norm_num : (1 : ℝ) ≤ 2),
    Real.krawtchoukNormWeight_def, show (2 : ℝ) - 1 = 1 by norm_num]

/-- **Krawtchouk positivity of `spectralDualPoly`** for any entrywise nonnegative unit eigenvector
`(v, lam)` of `Real.krawtchoukTruncMatrix 2 n k` (`k < n`) with `z₀ ≤ lam`. -/
theorem exists_spectralDualPoly_krawtchouk_expansion {n k : ℕ} (hkn : k < n)
    {v : Fin (k + 1) → ℝ} {lam z₀ : ℝ} (hv : ∀ j, 0 ≤ v j) (hunit : ∑ j, v j ^ 2 = 1)
    (heig : ∀ i, ∑ j, Real.krawtchoukTruncMatrix 2 n k i j * v j = lam * v i)
    (hz₀ : z₀ ≤ lam) :
    ∃ α : Fin (n + 1) → ℝ, α 0 = lam - z₀ ∧ (∀ r, 0 ≤ α r) ∧
      ∀ x ≤ n, spectralDualPoly n k v z₀ x = dualHammingLPPoly 2 n α x := by
  let bk : ℝ := Real.sqrt (((k : ℝ) + 1) * ((n - k : ℕ) : ℝ))
  let bCoeff : ℝ := bk / Real.krawtchoukNormWeight 2 n (k + 1) * v ⟨k, Nat.lt_succ_self k⟩
  let a : Fin (k + 1) → ℝ := fun j ↦ v j / Real.krawtchoukNormWeight 2 n j.1
  have ha_nn : ∀ j, 0 ≤ a j := fun j ↦ div_nonneg (hv j) (Real.sqrt_nonneg _)
  have hwt1 : 0 < Real.krawtchoukNormWeight 2 n (k + 1) :=
    Real.krawtchoukNormWeight_pos (by norm_num) hkn
  have hb_nn : 0 ≤ bCoeff := by
    dsimp [bCoeff, bk]; exact mul_nonneg (div_nonneg (Real.sqrt_nonneg _) hwt1.le) (hv _)
  let α : Fin (n + 1) → ℝ := fun r ↦
    (lam - z₀) * (∑ i : Fin (k + 1), ∑ j : Fin (k + 1),
      a i * a j * Real.krawtchoukKreinCoeff 2 n i.1 j.1 r.1) +
    bCoeff * ∑ i : Fin (k + 1), a i * Real.krawtchoukKreinCoeff 2 n (k + 1) i.1 r.1
  refine ⟨α, ?_, ?_, ?_⟩
  · -- Step 1: Verify `α 0 = lam - z₀` using orthogonality at `r = 0`.
    dsimp only [α]
    have hdiag : ∑ i : Fin (k + 1), ∑ j : Fin (k + 1),
          a i * a j * Real.krawtchoukKreinCoeff 2 n i.1 j.1 0 = 1 := by
      have hinner : ∀ i : Fin (k + 1), ∑ j : Fin (k + 1),
            a i * a j * Real.krawtchoukKreinCoeff 2 n i.1 j.1 0 = v i ^ 2 := fun i ↦ by
        rw [Finset.sum_eq_single i]
        · have hw : Real.krawtchoukNormWeight 2 n i.1 ≠ 0 :=
            (Real.krawtchoukNormWeight_pos (by norm_num) (by omega)).ne'
          rw [Real.krawtchoukKreinCoeff_zero_right, ite_eq_left rfl,
            ← Real.krawtchoukNormWeight_sq (by norm_num) n i.1]
          dsimp [a]; field_simp [hw]
        · intro j _ hji
          rw [Real.krawtchoukKreinCoeff_zero_right,
            ite_eq_right (fun h ↦ hji (Fin.ext h.symm)), mul_zero]
        · intro hm; exact absurd (Finset.mem_univ i) hm
      simp_rw [hinner]; exact hunit
    have hb0 : ∑ i : Fin (k + 1), a i * Real.krawtchoukKreinCoeff 2 n (k + 1) i.1 0 = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by
        rw [Real.krawtchoukKreinCoeff_zero_right, ite_eq_right (by omega), mul_zero]
    rw [Fin.val_zero, hdiag, hb0, mul_one, mul_zero, add_zero]
  · -- Step 2: Verify `0 ≤ α r` from nonnegativity of `a`, `bCoeff`, and binary Krein coefficients.
    intro r; dsimp only [α]
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr hz₀) (Finset.sum_nonneg fun i _ ↦
      Finset.sum_nonneg fun j _ ↦ mul_nonneg (mul_nonneg (ha_nn i) (ha_nn j))
        (Real.krawtchoukKreinCoeff_nonneg (by norm_num) n i.1 j.1 r.1)))
      (mul_nonneg hb_nn (Finset.sum_nonneg fun i _ ↦ mul_nonneg (ha_nn i)
        (Real.krawtchoukKreinCoeff_nonneg (by norm_num) n (k + 1) i.1 r.1)))
  · -- Step 3: Expand `spectralDualPoly` on `0 ≤ x ≤ n` via the weighted linear identity and Krein
    -- linearization.
    intro x hx
    let P : ℝ := ∑ j : Fin (k + 1), v j * Real.krawtchoukOrtho 2 n j.1 x
    have hP_eval : P = ∑ j : Fin (k + 1), a j * Real.krawtchoukEval 2 n j.1 x := by
      dsimp [P, a]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Real.krawtchoukOrtho_def]; ring
    have hlin := Real.krawtchoukOrtho_weighted_linear_eq (by norm_num : (1 : ℝ) < 2) hkn heig hx
    rw [show (2 : ℝ) - 1 = 1 by norm_num, one_mul, mul_one] at hlin
    have hlin2 : ((n : ℝ) - 2 * (x : ℝ) - lam) * P =
        v ⟨k, Nat.lt_succ_self k⟩ * bk * Real.krawtchoukOrtho 2 n (k + 1) x := by
      dsimp [P, bk]; linarith
    have hF : spectralDualPoly n k v z₀ x =
        (lam - z₀) * P ^ 2 +
          v ⟨k, Nat.lt_succ_self k⟩ * bk * Real.krawtchoukOrtho 2 n (k + 1) x * P := by
      rw [spectralDualPoly_def]
      change ((n : ℝ) - 2 * (x : ℝ) - z₀) * P ^ 2 = _
      have hsplit : ((n : ℝ) - 2 * (x : ℝ) - z₀) * P ^ 2 =
          (((n : ℝ) - 2 * (x : ℝ) - lam) * P) * P + (lam - z₀) * P ^ 2 := by ring
      rw [hsplit, hlin2]; ring
    have hP2 : P ^ 2 = ∑ r : Fin (n + 1), (∑ i : Fin (k + 1), ∑ j : Fin (k + 1),
        a i * a j * Real.krawtchoukKreinCoeff 2 n i.1 j.1 r.1) *
        Real.krawtchoukEval 2 n r.1 x := by
      rw [hP_eval, sq, Finset.sum_mul_sum]
      have hterm : ∀ i j : Fin (k + 1),
          (a i * Real.krawtchoukEval 2 n i.1 x) * (a j * Real.krawtchoukEval 2 n j.1 x) =
          ∑ r : Fin (n + 1),
            (a i * a j * Real.krawtchoukKreinCoeff 2 n i.1 j.1 r.1) *
              Real.krawtchoukEval 2 n r.1 x := fun i j ↦ by
        rw [mul_mul_mul_comm, Real.krawtchoukEval_mul_krawtchoukEval 2 i.1 j.1 hx,
          ← Fin.sum_univ_eq_sum_range, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
      simp_rw [hterm]
      conv_lhs => arg 2; ext i; rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by rw [Finset.sum_mul]
    have hrem : v ⟨k, Nat.lt_succ_self k⟩ * bk * Real.krawtchoukOrtho 2 n (k + 1) x * P =
        ∑ r : Fin (n + 1), (bCoeff * ∑ i : Fin (k + 1),
          a i * Real.krawtchoukKreinCoeff 2 n (k + 1) i.1 r.1) *
          Real.krawtchoukEval 2 n r.1 x := by
      rw [hP_eval, Real.krawtchoukOrtho_def]
      calc v ⟨k, Nat.lt_succ_self k⟩ * bk *
              (Real.krawtchoukEval 2 n (k + 1) x / Real.krawtchoukNormWeight 2 n (k + 1)) *
              ∑ i : Fin (k + 1), a i * Real.krawtchoukEval 2 n i.1 x
          = ∑ i : Fin (k + 1), bCoeff * a i *
              (Real.krawtchoukEval 2 n (k + 1) x * Real.krawtchoukEval 2 n i.1 x) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
            dsimp [bCoeff]; ring
        _ = _ := by
            simp_rw [Real.krawtchoukEval_mul_krawtchoukEval 2 (k + 1) _ hx,
              ← Fin.sum_univ_eq_sum_range, Finset.mul_sum]
            rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun r _ ↦ ?_
            rw [Finset.sum_mul]
            exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hF, hP2, hrem, Finset.mul_sum, ← Finset.sum_add_distrib, dualHammingLPPoly_apply]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hK := Real.krawtchoukEval_natCast 2 n r.1 x
    push_cast at hK
    dsimp only [α]
    rw [← hK]; ring

end DualPolynomial

/-! ### 2. Rayleigh Spectral Linear Programming Upper Bounds -/

section RayleighBound

/-- **Rayleigh Spectral LP Bound on `TauCeti.hammingLPBound 2 n d`**: for `k ≤ n` and
`n - 2d < krawtchoukRayleighQuot n k`,
`LP_2(n, d) ≤ (2d * ∑_{j=0}^k n.choose j) / (krawtchoukRayleighQuot n k - (n - 2d))`. -/
theorem hammingLPBound_two_le_spectral {n d k : ℕ} (hk : k ≤ n)
    (hz₀ : (n : ℝ) - 2 * (d : ℝ) < krawtchoukRayleighQuot n k) :
    hammingLPBound 2 n d ≤
      (2 * (d : ℝ)) * (∑ j ∈ Finset.range (k + 1), (n.choose j : ℝ)) /
        (krawtchoukRayleighQuot n k - ((n : ℝ) - 2 * (d : ℝ))) := by
  rcases eq_or_lt_of_le hk with hkn_eq | hkn
  · -- Case 1: `k = n`, using `R(k, k) ≤ λ(k, k) = k` and the universal `2 ^ k` LP bound.
    subst hkn_eq
    have hrq_le : krawtchoukRayleighQuot k k ≤ (k : ℝ) :=
      (krawtchoukRayleighQuot_le_krawtchoukTruncMaxEig k k).trans_eq
        (krawtchoukTruncMaxEig_self k)
    have hgap : 0 < krawtchoukRayleighQuot k k - ((k : ℝ) - 2 * d) := sub_pos.mpr hz₀
    have hgap_le : krawtchoukRayleighQuot k k - ((k : ℝ) - 2 * d) ≤ 2 * (d : ℝ) := by linarith
    have hsum : ∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) = (2 : ℝ) ^ k := by
      exact_mod_cast Nat.sum_range_choose k
    have hpow := hammingLPBound_le_pow (by decide : 1 ≤ 2) k d
    rw [hsum]
    have h1 : (2 : ℝ) ^ k ≤
        (2 * (d : ℝ)) * (2 : ℝ) ^ k / (krawtchoukRayleighQuot k k - ((k : ℝ) - 2 * d)) := by
      rw [le_div_iff₀ hgap, mul_comm ((2 : ℝ) ^ k)]
      exact mul_le_mul_of_nonneg_right hgap_le (by positivity)
    exact hpow.trans h1
  · -- Case 2: `k < n`, applying weak duality to `spectralDualPoly` at the Perron eigenvector.
    set z₀ : ℝ := (n : ℝ) - 2 * (d : ℝ)
    obtain ⟨v, lam, hv_pos, hv_unit, _, heig, _⟩ :=
      Real.exists_pos_eigenvector_krawtchoukTruncMatrix (by norm_num : (2 : ℝ) ≤ 2) hkn
    have hlam_eq : krawtchoukTruncMaxEig n k = lam :=
      krawtchoukTruncMaxEig_eq_of_pos_eigenvector hv_pos heig
    have hrq_le : krawtchoukRayleighQuot n k ≤ lam :=
      hlam_eq ▸ krawtchoukRayleighQuot_le_krawtchoukTruncMaxEig n k
    have hgap_rq : 0 < krawtchoukRayleighQuot n k - z₀ := sub_pos.mpr hz₀
    have hgap_lam : 0 < lam - z₀ := by linarith
    obtain ⟨α, hα0, hα_nonneg, hF_exp⟩ := exists_spectralDualPoly_krawtchouk_expansion hkn
      (fun j ↦ (hv_pos j).le) hv_unit heig (by linarith : z₀ ≤ lam)
    have hfeas : IsDualHammingLPFeasible 2 n d α := isDualHammingLPFeasible_iff.mpr
      ⟨hα0 ▸ hgap_lam, hα_nonneg, fun i _ hdi ↦ by
        rw [← hF_exp i.1 (Nat.lt_succ_iff.mp i.2), spectralDualPoly_def]
        have hdx : (d : ℝ) ≤ (i.1 : ℝ) := by exact_mod_cast hdi
        exact mul_nonpos_of_nonpos_of_nonneg (by dsimp [z₀]; linarith) (sq_nonneg _)⟩
    have hlp := hammingLPBound_le_of_isDualHammingLPFeasible (by decide : 1 ≤ 2) hfeas
    rw [← hF_exp 0 (Nat.zero_le n), hα0, spectralDualPoly_zero_right] at hlp
    have hF0_le : spectralDualPoly n k v z₀ 0 ≤
        (2 * (d : ℝ)) * ∑ j ∈ Finset.range (k + 1), (n.choose j : ℝ) := by
      rw [spectralDualPoly_zero_right, show (n : ℝ) - z₀ = 2 * (d : ℝ) by dsimp [z₀]; ring]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ v (fun j ↦ Real.sqrt (n.choose j.1))
      rw [hv_unit, one_mul] at hcs
      refine hcs.trans_eq ?_
      rw [← Fin.sum_univ_eq_sum_range]
      exact Finset.sum_congr rfl fun _ _ ↦ Real.sq_sqrt (Nat.cast_nonneg _)
    rw [← spectralDualPoly_zero_right] at hlp
    exact hlp.trans ((div_le_div_of_nonneg_right hF0_le hgap_lam.le).trans
      (div_le_div_of_nonneg_left (by positivity) hgap_rq (sub_le_sub_right hrq_le z₀)))

/-- **Ball-volume Spectral LP Upper Bound** on `TauCeti.maxHammingCodeCard 2 n d`. -/
theorem maxHammingCodeCard_two_le_spectral_sum_choose {n d k : ℕ} (hk : k ≤ n)
    (hz₀ : (n : ℝ) - 2 * (d : ℝ) < krawtchoukRayleighQuot n k) :
    (maxHammingCodeCard 2 n d : ℝ) ≤
      (2 * (d : ℝ)) * (∑ j ∈ Finset.range (k + 1), (n.choose j : ℝ)) /
        (krawtchoukRayleighQuot n k - ((n : ℝ) - 2 * (d : ℝ))) :=
  (maxHammingCodeCard_le_hammingLPBound (by decide : 1 ≤ 2) n d).trans
    (hammingLPBound_two_le_spectral hk hz₀)

/-- **Ball-volume Spectral LP Upper Bound** for any finite binary code `C : Finset (ι → α)` of
length `n` and pairwise Hamming distance at least `d`. -/
theorem card_le_spectralLPBound_sum_choose {ι α : Type*} [Fintype ι] [Fintype α] [DecidableEq α]
    {n d k : ℕ} {C : Finset (ι → α)} (hC : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → d ≤ hammingDist x y)
    (hn : Fintype.card ι = n) (hα : Fintype.card α = 2) (hk : k ≤ n)
    (hz₀ : (n : ℝ) - 2 * (d : ℝ) < krawtchoukRayleighQuot n k) :
    (C.card : ℝ) ≤
      (2 * (d : ℝ)) * (∑ j ∈ Finset.range (k + 1), (n.choose j : ℝ)) /
        (krawtchoukRayleighQuot n k - ((n : ℝ) - 2 * (d : ℝ))) := by
  have hle : (C.card : ℝ) ≤ (maxHammingCodeCard 2 n d : ℝ) := by
    exact_mod_cast card_le_maxHammingCodeCard hC hn hα
  exact hle.trans (maxHammingCodeCard_two_le_spectral_sum_choose hk hz₀)

/-- **Spectral LP Upper Bound** (square-root-sum corollary of
`maxHammingCodeCard_two_le_spectral_sum_choose`) on `maxHammingCodeCard 2 n d` with `2 * d ≤ n`
and `((n - 2 * d : ℕ) : ℝ) < krawtchoukRayleighQuot n k`. -/
theorem maxHammingCodeCard_two_le_spectral {n d k : ℕ} (hk : k ≤ n) (hd : 2 * d ≤ n)
    (hz₀ : ((n - 2 * d : ℕ) : ℝ) < krawtchoukRayleighQuot n k) :
    (maxHammingCodeCard 2 n d : ℝ) ≤
      ((n : ℝ) - ((n - 2 * d : ℕ) : ℝ)) *
          (∑ j ∈ Finset.range (k + 1), Real.sqrt (n.choose j)) ^ 2 /
        (krawtchoukRayleighQuot n k - ((n - 2 * d : ℕ) : ℝ)) := by
  have hz_eq : ((n - 2 * d : ℕ) : ℝ) = (n : ℝ) - 2 * (d : ℝ) := by
    simpa [Nat.cast_mul] using (Nat.cast_sub hd : ((n - 2 * d : ℕ) : ℝ) = _)
  have h1 := maxHammingCodeCard_two_le_spectral_sum_choose hk (hz_eq ▸ hz₀)
  rw [← hz_eq, show 2 * (d : ℝ) = (n : ℝ) - ((n - 2 * d : ℕ) : ℝ) by linarith] at h1
  refine h1.trans (div_le_div_of_nonneg_right ?_ (sub_pos.mpr hz₀).le)
  refine mul_le_mul_of_nonneg_left ?_ (by linarith)
  have hsq : ∑ j ∈ Finset.range (k + 1), (n.choose j : ℝ) =
      ∑ j ∈ Finset.range (k + 1), Real.sqrt (n.choose j) ^ 2 :=
    Finset.sum_congr rfl fun _ _ ↦ (Real.sq_sqrt (Nat.cast_nonneg _)).symm
  rw [hsq]
  exact Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ ↦ Real.sqrt_nonneg _

/-- **Spectral LP Upper Bound** (square-root-sum corollary of `card_le_spectralLPBound_sum_choose`)
for any finite binary code `C : Finset (ι → α)` of length `n` and pairwise Hamming distance at
least `d`. -/
theorem card_le_spectralLPBound {ι α : Type*} [Fintype ι] [Fintype α] [DecidableEq α]
    {n d k : ℕ} {C : Finset (ι → α)} (hC : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → d ≤ hammingDist x y)
    (hn : Fintype.card ι = n) (hα : Fintype.card α = 2) (hk : k ≤ n) (hd : 2 * d ≤ n)
    (hz₀ : ((n - 2 * d : ℕ) : ℝ) < krawtchoukRayleighQuot n k) :
    (C.card : ℝ) ≤
      ((n : ℝ) - ((n - 2 * d : ℕ) : ℝ)) *
          (∑ j ∈ Finset.range (k + 1), Real.sqrt (n.choose j)) ^ 2 /
        (krawtchoukRayleighQuot n k - ((n - 2 * d : ℕ) : ℝ)) := by
  have hle : (C.card : ℝ) ≤ (maxHammingCodeCard 2 n d : ℝ) := by
    exact_mod_cast card_le_maxHammingCodeCard hC hn hα
  exact hle.trans (maxHammingCodeCard_two_le_spectral hk hd hz₀)

/-- **Logarithmic Spectral LP Bound** in the near-Plotkin regime: when `1 ≤ k`, `2 * k ≤ n`, and
`(n - 2 * d : ℕ) ≤ √(k (n - k)) / 2`, one has
`Real.log (maxHammingCodeCard 2 n d) ≤ 3 * k * Real.log n`. -/
theorem log_maxHammingCodeCard_two_le_three_mul_mul_log {n d k : ℕ} (hk1 : 1 ≤ k)
    (hk2 : 2 * k ≤ n)
    (hd : ((n - 2 * d : ℕ) : ℝ) ≤ Real.sqrt ((k : ℝ) * ((n - k : ℕ) : ℝ)) / 2) :
    Real.log (maxHammingCodeCard 2 n d : ℝ) ≤ 3 * (k : ℝ) * Real.log (n : ℝ) := by
  have hcard_pos : (0 : ℝ) < (maxHammingCodeCard 2 n d : ℝ) := by
    exact_mod_cast maxHammingCodeCard_pos (by decide : 1 ≤ 2) n d
  suffices hpow : (maxHammingCodeCard 2 n d : ℝ) ≤ (n : ℝ) ^ (3 * k) by
    calc Real.log (maxHammingCodeCard 2 n d : ℝ)
        ≤ Real.log ((n : ℝ) ^ (3 * k)) := Real.log_le_log hcard_pos hpow
      _ = 3 * (k : ℝ) * Real.log (n : ℝ) := by rw [Real.log_pow]; push_cast; ring
  by_cases hn4 : n < 4
  · -- Case 1: `n ∈ {2, 3}`, so `k = 1` and `2 ^ n ≤ n ^ 3`.
    have h2pow : (maxHammingCodeCard 2 n d : ℝ) ≤ (2 : ℝ) ^ n :=
      (maxHammingCodeCard_le_hammingLPBound (by decide : 1 ≤ 2) n d).trans
        (hammingLPBound_le_pow (by decide : 1 ≤ 2) n d)
    have hnk : n = 2 ∨ n = 3 := by omega
    have hk_eq : k = 1 := by omega
    subst hk_eq
    rcases hnk with rfl | rfl <;> norm_num at h2pow ⊢ <;> linarith
  · push Not at hn4
    have hn4R : (4 : ℝ) ≤ n := by exact_mod_cast hn4
    have hn1R : (1 : ℝ) ≤ n := by linarith
    by_cases h2d_gt : n < 2 * d
    · -- Case 2: Plotkin regime `n < 2 * d`, giving `A_2(n, d) ≤ 2 n ≤ n ^ 2 ≤ n ^ (3 k)`.
      have hle_2n : (maxHammingCodeCard 2 n d : ℝ) ≤ 2 * (n : ℝ) := by
        by_cases hdn : d ≤ n
        · have hcast_lt : (n : ℝ) < 2 * (d : ℝ) := by exact_mod_cast h2d_gt
          have h1 : (1 : ℝ) ≤ 2 * (d : ℝ) - (n : ℝ) := by
            have h1_nat : 1 ≤ 2 * d - n := by omega
            have hcast : ((2 * d - n : ℕ) : ℝ) = 2 * (d : ℝ) - (n : ℝ) := by
              simpa [Nat.cast_mul] using (Nat.cast_sub h2d_gt.le : ((2 * d - n : ℕ) : ℝ) = _)
            rw [← hcast]; exact_mod_cast h1_nat
          have hspec0 := maxHammingCodeCard_two_le_spectral_sum_choose (k := 0) (Nat.zero_le n)
            (by rw [krawtchoukRayleighQuot_zero_right]; linarith)
          rw [krawtchoukRayleighQuot_zero_right, zero_sub, neg_sub, Finset.sum_range_one,
            Nat.choose_zero_right, Nat.cast_one, mul_one] at hspec0
          have hdnR : (d : ℝ) ≤ (n : ℝ) := by exact_mod_cast hdn
          exact hspec0.trans ((div_le_self (by positivity) h1).trans (by linarith))
        · obtain ⟨C, hsep, hcard⟩ := exists_hammingCode_card_eq_maxHammingCodeCard 2 n d
          have hC1 : C.card ≤ 1 := by
            by_contra hgt1
            obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp (not_le.mp hgt1)
            have hdist := hsep x hx y hy hxy
            have hub : hammingDist x y ≤ n := by
              simpa [Fintype.card_fin] using hammingDist_le_card_fintype (x := x) (y := y)
            omega
          have hC1R : (maxHammingCodeCard 2 n d : ℝ) ≤ 1 := by
            rw [← hcard]; exact_mod_cast hC1
          linarith
      exact hle_2n.trans ((show 2 * (n : ℝ) ≤ (n : ℝ) ^ 2 by nlinarith).trans
        (pow_le_pow_right₀ hn1R (by omega)))
    · -- Case 3: Sub-Plotkin regime `2 * d ≤ n`, bounding via `R(n, k) - (n - 2d) ≥ k / 2`.
      push Not at h2d_gt
      have hk_le : k ≤ n := by omega
      have hS_ge : (k : ℝ) ≤ Real.sqrt ((k : ℝ) * ((n - k : ℕ) : ℝ)) := by
        refine Real.le_sqrt_of_sq_le ?_
        have hsubR : (k : ℝ) ≤ ((n - k : ℕ) : ℝ) := by exact_mod_cast (show k ≤ n - k by omega)
        nlinarith
      have hrq_ge := sqrt_mul_sub_le_krawtchoukRayleighQuot n k
      have hz_eq : ((n - 2 * d : ℕ) : ℝ) = (n : ℝ) - 2 * (d : ℝ) := by
        simpa [Nat.cast_mul] using (Nat.cast_sub h2d_gt : ((n - 2 * d : ℕ) : ℝ) = _)
      have hk1R : (1 : ℝ) ≤ k := by exact_mod_cast hk1
      have hkR_pos : (0 : ℝ) < k := by positivity
      have hden : (k : ℝ) / 2 ≤ krawtchoukRayleighQuot n k - ((n : ℝ) - 2 * (d : ℝ)) := by
        linarith
      have hspec := maxHammingCodeCard_two_le_spectral_sum_choose hk_le (by linarith)
      have h2d_le_n : 2 * (d : ℝ) ≤ (n : ℝ) := by exact_mod_cast h2d_gt
      have hsum_le : ∑ j ∈ Finset.range (k + 1), (n.choose j : ℝ) ≤
          ((k : ℝ) + 1) * (n : ℝ) ^ k := by
        calc ∑ j ∈ Finset.range (k + 1), (n.choose j : ℝ)
            ≤ ∑ _j ∈ Finset.range (k + 1), (n : ℝ) ^ k := Finset.sum_le_sum fun j hj ↦ by
              have hc : (n.choose j : ℝ) ≤ (n : ℝ) ^ j := by
                exact_mod_cast Nat.choose_le_pow n j
              exact hc.trans (pow_le_pow_right₀ hn1R (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)))
          _ = ((k : ℝ) + 1) * (n : ℝ) ^ k := by simp
      have hnum : (2 * (d : ℝ)) * ∑ j ∈ Finset.range (k + 1), (n.choose j : ℝ) ≤
          (n : ℝ) * (((k : ℝ) + 1) * (n : ℝ) ^ k) :=
        mul_le_mul h2d_le_n hsum_le (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _) (by positivity)
      calc (maxHammingCodeCard 2 n d : ℝ)
          ≤ ((n : ℝ) * (((k : ℝ) + 1) * (n : ℝ) ^ k)) / ((k : ℝ) / 2) :=
            hspec.trans (div_le_div₀ (by positivity) hnum (by positivity) hden)
        _ = 2 * (((k : ℝ) + 1) / (k : ℝ)) * (n : ℝ) ^ (k + 1) := by rw [pow_succ']; field_simp
        _ ≤ 4 * (n : ℝ) ^ (k + 1) := by
            have hrat : ((k : ℝ) + 1) / (k : ℝ) ≤ 2 := (div_le_iff₀ hkR_pos).mpr (by linarith)
            have hnpow : (0 : ℝ) ≤ (n : ℝ) ^ (k + 1) := pow_nonneg (Nat.cast_nonneg n) (k + 1)
            nlinarith
        _ ≤ (n : ℝ) ^ (k + 2) := by
            rw [pow_succ' (n : ℝ) (k + 1)]
            exact mul_le_mul_of_nonneg_right hn4R (pow_nonneg (Nat.cast_nonneg n) (k + 1))
        _ ≤ (n : ℝ) ^ (3 * k) := pow_le_pow_right₀ hn1R (by omega)

/-- **Logarithmic Spectral LP Bound** for any finite binary code `C : Finset (ι → α)`. -/
theorem log_card_le_three_mul_mul_log {ι α : Type*} [Fintype ι] [Fintype α] [DecidableEq α]
    {n d k : ℕ} {C : Finset (ι → α)} (hC : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → d ≤ hammingDist x y)
    (hn : Fintype.card ι = n) (hα : Fintype.card α = 2) (hk1 : 1 ≤ k) (hk2 : 2 * k ≤ n)
    (hd : ((n - 2 * d : ℕ) : ℝ) ≤ Real.sqrt ((k : ℝ) * ((n - k : ℕ) : ℝ)) / 2) :
    Real.log (C.card : ℝ) ≤ 3 * (k : ℝ) * Real.log (n : ℝ) := by
  rcases Nat.eq_zero_or_pos C.card with h0 | hpos
  · rw [h0, Nat.cast_zero, Real.log_zero]
    exact mul_nonneg (by positivity) (Real.log_nonneg (by exact_mod_cast (show 1 ≤ n by omega)))
  · have hposR : (0 : ℝ) < C.card := by positivity
    have hle : (C.card : ℝ) ≤ (maxHammingCodeCard 2 n d : ℝ) := by
      exact_mod_cast card_le_maxHammingCodeCard hC hn hα
    exact (Real.log_le_log hposR hle).trans
      (log_maxHammingCodeCard_two_le_three_mul_mul_log hk1 hk2 hd)

end RayleighBound

/-! ### 3. Base-Case Plotkin Specialization and Sharpness Witnesses -/

section Witnesses

/-- **Base-case specialization (`k = 0`)**: when `n < 2 * d`, the spectral LP bound at `k = 0`
specializes directly to the binary Plotkin bound `2d / (2d - n)`. -/
theorem spectralLPBound_zero_le_plotkin {n d : ℕ} (hd : n < 2 * d) :
    (maxHammingCodeCard 2 n d : ℝ) ≤ (2 * (d : ℝ)) / (2 * (d : ℝ) - (n : ℝ)) := by
  have hz₀ : (n : ℝ) - 2 * (d : ℝ) < krawtchoukRayleighQuot n 0 := by
    rw [krawtchoukRayleighQuot_zero_right]
    have hcast : (n : ℝ) < 2 * (d : ℝ) := by exact_mod_cast hd
    linarith
  have h := maxHammingCodeCard_two_le_spectral_sum_choose (Nat.zero_le n) hz₀
  simpa [sub_neg_eq_add, sub_eq_add_neg, add_comm] using h

/-- Backwards-compatible alias for `InformationTheory.spectralLPBound_zero_le_plotkin`. -/
theorem spectralLPBound_zero_eq_plotkin {n d : ℕ} (hd : n < 2 * d) :
    (maxHammingCodeCard 2 n d : ℝ) ≤ (2 * (d : ℝ)) / (2 * (d : ℝ) - (n : ℝ)) :=
  spectralLPBound_zero_le_plotkin hd

/-- **Exact attainment witness (`n = 4, d = 4, k = 0`)**: the `k = 0` spectral LP bound evaluates
to `2`, matching `TauCeti.maxHammingCodeCard 2 4 4 = 2` with equality. -/
theorem maxHammingCodeCard_two_four_four_eq_spectral_zero :
    (maxHammingCodeCard 2 4 4 : ℝ) = (2 * (4 : ℝ)) / (2 * (4 : ℝ) - (4 : ℝ)) := by
  rw [maxHammingCodeCard_two_four_four]; norm_num

/-- **Sub-Plotkin `k = 1` witness (`n = 9, d = 4, k = 1`)**: below the binary Plotkin threshold
(`2 * 4 < 9`), `krawtchoukRayleighQuot 9 1 = 3` and the spectral LP bound gives
`maxHammingCodeCard 2 9 4 ≤ 40` (strictly below `2 ^ 9 = 512`). -/
theorem spectralLPBound_witness_nine_four_one :
    krawtchoukRayleighQuot 9 1 = 3 ∧ maxHammingCodeCard 2 9 4 ≤ 40 := by
  have hrq : krawtchoukRayleighQuot 9 1 = 3 := by
    rw [krawtchoukRayleighQuot_eq_two_mul_sum_div, Finset.sum_range_one]
    have h9 : Real.sqrt ((((0 : ℕ) : ℝ) + 1) * ((9 - 0 : ℕ) : ℝ)) = 3 := by
      rw [show (((0 : ℕ) : ℝ) + 1) * ((9 - 0 : ℕ) : ℝ) = (3 : ℝ) ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]
    rw [h9]; norm_num
  refine ⟨hrq, ?_⟩
  have hspec := maxHammingCodeCard_two_le_spectral_sum_choose (n := 9) (d := 4) (k := 1)
    (by decide) (by rw [hrq]; norm_num)
  rw [hrq, Finset.sum_range_succ, Finset.sum_range_one] at hspec
  have h40 : (maxHammingCodeCard 2 9 4 : ℝ) ≤ 40 := hspec.trans_eq (by norm_num)
  exact_mod_cast h40

/-- **Sharpness witness (`n = 16, d = 1, k = 1`)**: when `1 ≤ k` and `2 * k ≤ n` hold but the
spectral distance condition `(n - 2 * d : ℕ) ≤ √(k (n - k)) / 2` is omitted, the `3 * k * log n`
bound fails (`log (2 ^ 16) = 16 log 2 > 12 log 2 = 3 * 1 * log 16`). -/
theorem not_log_maxHammingCodeCard_two_sixteen_one_le :
    ¬ Real.log (maxHammingCodeCard 2 16 1 : ℝ) ≤ 3 * (1 : ℝ) * Real.log (16 : ℝ) := by
  have hcard : maxHammingCodeCard 2 16 1 = 2 ^ 16 := by
    refine le_antisymm ?_ ?_
    · have hle : (maxHammingCodeCard 2 16 1 : ℝ) ≤ (2 : ℝ) ^ 16 :=
        (maxHammingCodeCard_le_hammingLPBound (by decide) 16 1).trans
          (hammingLPBound_le_pow (by decide) 16 1)
      exact_mod_cast hle
    · have huniv : (Finset.univ : Finset (Fin 16 → Fin 2)).card ≤ maxHammingCodeCard 2 16 1 :=
        card_le_maxHammingCodeCard
          (fun x _ y _ hxy ↦ Nat.succ_le_of_lt (hammingDist_pos.mpr hxy))
          (Fintype.card_fin 16) (Fintype.card_fin 2)
      simpa using huniv
  rw [hcard, Nat.cast_pow, Nat.cast_ofNat, show (16 : ℝ) = (2 : ℝ) ^ 4 by norm_num,
    Real.log_pow, Real.log_pow]
  have hlog2 : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  norm_num
  linarith

end Witnesses

end InformationTheory
