/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.LFunctions.ComplexGammaFactor
public import Mathlib.Analysis.SpecialFunctions.Gamma.Deligne

import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Archimedean Doubling Gamma Factors, Multivariate $\Gamma_{\mathbb{C}}$, and Hua Ratios

This module develops the archimedean Gamma-factor identities underlying the unitary doubling
method for $\mathrm{U}(p, q) \subset \mathrm{U}(m, m)$ ($m = p + q$) under standard Lean axioms:

1. **Multivariate complex Gamma function**: `ArchimedeanDoubling.multivariateComplexGamma`
   $\Gamma_m^{\mathbb{C}}(s) = \prod_{i=0}^{m-1} \Gamma_{\mathbb{C}}(s - i)$, its splitting law
   `ArchimedeanDoubling.multivariateComplexGamma_add`, nonvanishing on right half-planes
   `ArchimedeanDoubling.multivariateComplexGamma_ne_zero_of_lt_re`, and shift recurrence
   `ArchimedeanDoubling.multivariateComplexGamma_add_one`.
2. **Hua matrix-ball Beta-Gamma ratio**: `ArchimedeanDoubling.huaGammaRatio`
   $B_{p,q}^{\mathbb{C}}(s) = \Gamma_p^{\mathbb{C}}(s - q) / \Gamma_p^{\mathbb{C}}(s)$,
   exact $p \leftrightarrow q$ symmetry `ArchimedeanDoubling.huaGammaRatio_comm`, comparison with
   ordinary `Complex.Gamma` and Lebesgue volume normalization
   `ArchimedeanDoubling.huaGammaRatio_eq_pi_mul_gamma`, and rank-one specialization
   `ArchimedeanDoubling.huaGammaRatio_one_left`.
3. **Scalar holomorphic $L$-factor, Siegel–Godement factor, and cancellation identity**:
   `ArchimedeanDoubling.scalarHolomorphicLFactor`, `ArchimedeanDoubling.siegelGodementFactor`,
   `ArchimedeanDoubling.doublingNormalizingFactor`, and the exact cancellation theorem
   `ArchimedeanDoubling.siegelGodementFactor_mul_huaGammaRatio`, together with half-plane
   nonvanishing bounds and concrete witnesses.

## Main declarations

* `ArchimedeanDoubling.multivariateComplexGamma`,
  `ArchimedeanDoubling.multivariateComplexGamma_add`,
  `ArchimedeanDoubling.multivariateComplexGamma_ne_zero_of_lt_re`,
  `ArchimedeanDoubling.multivariateComplexGamma_add_one`.
* `ArchimedeanDoubling.huaGammaRatio`, `ArchimedeanDoubling.huaGammaRatio_comm`,
  `ArchimedeanDoubling.huaGammaRatio_eq_pi_mul_gamma`,
  `ArchimedeanDoubling.huaGammaRatio_one_left`,
  `ArchimedeanDoubling.huaGammaRatio_one_right`.
* `ArchimedeanDoubling.scalarHolomorphicLFactor`, `ArchimedeanDoubling.siegelGodementFactor`,
  `ArchimedeanDoubling.doublingNormalizingFactor`,
  `ArchimedeanDoubling.siegelGodementFactor_mul_huaGammaRatio`,
  `ArchimedeanDoubling.scalarHolomorphicLFactor_ne_zero_of_lt_re`,
  `ArchimedeanDoubling.doublingNormalizingFactor_ne_zero_of_lt_re`.
* `ArchimedeanDoubling.witness_archimedean_doubling_gamma_u21`.
-/

public section

open Complex Real

namespace ArchimedeanDoubling

/-! ### 1. Multivariate Complex Gamma Function -/

section MultivariateGamma

/-- The rank-$m$ multivariate Deligne complex Gamma factor
$\Gamma_m^{\mathbb{C}}(s) \coloneqq \prod_{i=0}^{m-1} \Gamma_{\mathbb{C}}(s - i)$. -/
noncomputable def multivariateComplexGamma (m : ℕ) (s : ℂ) : ℂ :=
  ∏ i : Fin m, Complex.Gammaℂ (s - (i : ℂ))

/-- Definitional expansion of `ArchimedeanDoubling.multivariateComplexGamma`. -/
theorem multivariateComplexGamma_def (m : ℕ) (s : ℂ) :
    multivariateComplexGamma m s = ∏ i : Fin m, Complex.Gammaℂ (s - (i : ℂ)) := by
  rfl

@[simp, grind =] theorem multivariateComplexGamma_zero (s : ℂ) :
    multivariateComplexGamma 0 s = 1 := by
  simp [multivariateComplexGamma]

@[simp, grind =] theorem multivariateComplexGamma_one (s : ℂ) :
    multivariateComplexGamma 1 s = Complex.Gammaℂ s := by
  simp [multivariateComplexGamma]

/-- Recurrence peeling off the leading factor (`i = 0`) of `multivariateComplexGamma`. -/
theorem multivariateComplexGamma_succ (m : ℕ) (s : ℂ) :
    multivariateComplexGamma (m + 1) s =
      Complex.Gammaℂ s * multivariateComplexGamma m (s - 1) := by
  simp only [multivariateComplexGamma, Fin.prod_univ_succ, Fin.val_zero, Nat.cast_zero, sub_zero,
    Fin.val_succ, Nat.cast_add, Nat.cast_one]
  congr 1
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  ring_nf

/-- Recurrence peeling off the trailing factor (`i = m`) of `multivariateComplexGamma`. -/
theorem multivariateComplexGamma_succ_castSucc (m : ℕ) (s : ℂ) :
    multivariateComplexGamma (m + 1) s =
      multivariateComplexGamma m s * Complex.Gammaℂ (s - (m : ℂ)) := by
  simp only [multivariateComplexGamma, Fin.prod_univ_castSucc, Fin.val_castSucc, Fin.val_last]

/-- Splitting identity $\Gamma_{p+q}^{\mathbb{C}}(s) = \Gamma_p^{\mathbb{C}}(s)
\Gamma_q^{\mathbb{C}}(s - p)$. -/
theorem multivariateComplexGamma_add (p q : ℕ) (s : ℂ) :
    multivariateComplexGamma (p + q) s =
      multivariateComplexGamma p s * multivariateComplexGamma q (s - (p : ℂ)) := by
  simp only [multivariateComplexGamma, Fin.prod_univ_add, Fin.val_castAdd, Fin.val_natAdd,
    Nat.cast_add]
  congr 1
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  ring_nf

/-- Nonvanishing criterion for `multivariateComplexGamma m s` away from all shifted poles. -/
theorem multivariateComplexGamma_ne_zero {m : ℕ} {s : ℂ}
    (hs : ∀ i : Fin m, ∀ n : ℕ, s - (i : ℂ) ≠ -(n : ℂ)) :
    multivariateComplexGamma m s ≠ 0 := by
  rw [multivariateComplexGamma_def, Finset.prod_ne_zero_iff]
  intro i _
  exact Complex.Gammaℂ_ne_zero_of_not_nonpos_int (hs i)

/-- Half-plane nonvanishing for `multivariateComplexGamma m s` when `s.re > m - 1`. -/
theorem multivariateComplexGamma_ne_zero_of_lt_re {m : ℕ} {s : ℂ}
    (hs : (m : ℝ) - 1 < s.re) : multivariateComplexGamma m s ≠ 0 := by
  refine multivariateComplexGamma_ne_zero fun i n heq ↦ ?_
  have hre := congrArg Complex.re heq
  simp only [sub_re, natCast_re, neg_re] at hre
  have hi : (i : ℝ) ≤ (m : ℝ) - 1 := by
    have : (i : ℕ) + 1 ≤ m := i.isLt
    have : (i : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast this
    linarith
  have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  linarith

/-- Functional equation $\Gamma_m^{\mathbb{C}}(s + 1) =
\Gamma_m^{\mathbb{C}}(s) \prod_{i=0}^{m-1} \frac{s - i}{2\pi}$. -/
theorem multivariateComplexGamma_add_one {m : ℕ} {s : ℂ}
    (hs : ∀ i : Fin m, s - (i : ℂ) ≠ 0) :
    multivariateComplexGamma m (s + 1) =
      multivariateComplexGamma m s * ∏ i : Fin m, (s - (i : ℂ)) / (2 * (Real.pi : ℂ)) := by
  simp only [multivariateComplexGamma, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have hsub : s + 1 - (i : ℂ) = (s - (i : ℂ)) + 1 := by ring
  rw [hsub, Complex.Gammaℂ_add_one (hs i)]
  ring

/-- Expression of `multivariateComplexGamma m s` in terms of ordinary `Complex.Gamma`. -/
theorem multivariateComplexGamma_eq_prod_gamma (m : ℕ) (s : ℂ) :
    multivariateComplexGamma m s =
      (2 : ℂ) ^ m * (2 * (Real.pi : ℂ)) ^ (-(m : ℂ) * s + ((m * (m - 1) : ℕ) : ℂ) / 2) *
        ∏ i : Fin m, Complex.Gamma (s - (i : ℂ)) := by
  induction m generalizing s with
  | zero => simp
  | succ m ih =>
    rw [multivariateComplexGamma_succ_castSucc, ih s, Fin.prod_univ_castSucc,
      Complex.Gammaℂ_def]
    simp only [Fin.val_castSucc, Fin.val_last]
    have hpi2 : (2 * (Real.pi : ℂ)) ≠ 0 :=
      mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
    have hpow : (2 * (Real.pi : ℂ)) ^ (-(m : ℂ) * s + ((m * (m - 1) : ℕ) : ℂ) / 2) *
        (2 * (Real.pi : ℂ)) ^ (-(s - (m : ℂ))) =
        (2 * (Real.pi : ℂ)) ^ (-((m + 1 : ℕ) : ℂ) * s + (((m + 1) * m : ℕ) : ℂ) / 2) := by
      rw [← Complex.cpow_add _ _ hpi2]
      congr 1
      have hsub : ((m * (m - 1) : ℕ) : ℂ) + 2 * (m : ℂ) = (((m + 1) * m : ℕ) : ℂ) := by
        rcases m with _ | m
        · simp
        · rw [Nat.add_sub_cancel]; push_cast; ring
      rw [Nat.cast_add, Nat.cast_one, ← hsub]
      ring
    calc
      (2 : ℂ) ^ m * (2 * (Real.pi : ℂ)) ^ (-(m : ℂ) * s + ((m * (m - 1) : ℕ) : ℂ) / 2) *
          (∏ i : Fin m, Complex.Gamma (s - (i : ℂ))) *
          (2 * (2 * (Real.pi : ℂ)) ^ (-(s - (m : ℂ))) * Complex.Gamma (s - (m : ℂ)))
        = (2 : ℂ) ^ (m + 1) *
            ((2 * (Real.pi : ℂ)) ^ (-(m : ℂ) * s + ((m * (m - 1) : ℕ) : ℂ) / 2) *
              (2 * (Real.pi : ℂ)) ^ (-(s - (m : ℂ)))) *
            ((∏ i : Fin m, Complex.Gamma (s - (i : ℂ))) * Complex.Gamma (s - (m : ℂ))) := by
          rw [pow_succ]; ring
      _ = (2 : ℂ) ^ (m + 1) *
            (2 * (Real.pi : ℂ)) ^ (-((m + 1 : ℕ) : ℂ) * s + (((m + 1) * m : ℕ) : ℂ) / 2) *
            ((∏ i : Fin m, Complex.Gamma (s - (i : ℂ))) * Complex.Gamma (s - (m : ℂ))) := by
          rw [hpow]
      _ = _ := by rw [Nat.add_sub_cancel]

end MultivariateGamma

/-! ### 2. Hua Matrix-Ball Beta-Gamma Ratios -/

section HuaRatio

/-- The multivariate Beta-Gamma ratio for the bounded symmetric domain
$\mathcal{D}_{p,q} = \{Z \in \mathrm{Mat}_{p \times q}(\mathbb{C}) : I_p - Z Z^{\mathrm{H}} > 0\}$:
$B_{p,q}^{\mathbb{C}}(s) = \Gamma_p^{\mathbb{C}}(s - q) / \Gamma_p^{\mathbb{C}}(s)$. -/
noncomputable def huaGammaRatio (p q : ℕ) (s : ℂ) : ℂ :=
  multivariateComplexGamma p (s - (q : ℂ)) / multivariateComplexGamma p s

/-- Definitional expansion of `ArchimedeanDoubling.huaGammaRatio`. -/
theorem huaGammaRatio_def (p q : ℕ) (s : ℂ) :
    huaGammaRatio p q s =
      multivariateComplexGamma p (s - (q : ℂ)) / multivariateComplexGamma p s := by
  rfl

@[simp, grind =] theorem huaGammaRatio_zero_left (q : ℕ) (s : ℂ) :
    huaGammaRatio 0 q s = 1 := by
  simp [huaGammaRatio]

theorem huaGammaRatio_zero_right {p : ℕ} {s : ℂ}
    (hs : multivariateComplexGamma p s ≠ 0) :
    huaGammaRatio p 0 s = 1 := by
  simp [huaGammaRatio, hs]

theorem huaGammaRatio_one_left (q : ℕ) (s : ℂ) :
    huaGammaRatio 1 q s = Complex.Gammaℂ (s - (q : ℂ)) / Complex.Gammaℂ s := by
  simp [huaGammaRatio]

/-- Rank-one explicit rational evaluation $B_{1,1}^{\mathbb{C}}(s) = \frac{2\pi}{s - 1}$. -/
theorem huaGammaRatio_one_one {s : ℂ} (hs : ∀ n : ℕ, s - 1 ≠ -(n : ℂ)) :
    huaGammaRatio 1 1 s = 2 * (Real.pi : ℂ) / (s - 1) := by
  have hdiv := Complex.Gammaℂ_div_Gammaℂ_add_one hs
  rw [show (s - 1) + 1 = s by ring] at hdiv
  simpa [huaGammaRatio_one_left] using hdiv

/-- Exact $p \leftrightarrow q$ duality for the Hua Beta-Gamma ratio:
$B_{p,q}^{\mathbb{C}}(s) = B_{q,p}^{\mathbb{C}}(s)$ whenever denominators are nonzero. -/
theorem huaGammaRatio_comm {p q : ℕ} {s : ℂ}
    (hp : multivariateComplexGamma p s ≠ 0)
    (hq : multivariateComplexGamma q s ≠ 0) :
    huaGammaRatio p q s = huaGammaRatio q p s := by
  have h1 := multivariateComplexGamma_add p q s
  have h2 := multivariateComplexGamma_add q p s
  rw [Nat.add_comm p q] at h1
  have heq : multivariateComplexGamma p s * multivariateComplexGamma q (s - (p : ℂ)) =
      multivariateComplexGamma q s * multivariateComplexGamma p (s - (q : ℂ)) := h1.symm.trans h2
  rw [huaGammaRatio_def, huaGammaRatio_def, div_eq_div_iff hp hq]
  linear_combination -heq

/-- Comparison between the self-dual Hua ratio `huaGammaRatio p q s` and the Euclidean
Lebesgue matrix-ball factor $\pi^{pq} \prod_{i=0}^{p-1} \frac{\Gamma(s - q - i)}{\Gamma(s - i)}$. -/
theorem huaGammaRatio_eq_pi_mul_gamma {p q : ℕ} {s : ℂ}
    (hden : (∏ i : Fin p, Complex.Gamma (s - (i : ℂ))) ≠ 0) :
    (2 : ℂ) ^ (-((p * q : ℕ) : ℂ)) * huaGammaRatio p q s =
      (Real.pi : ℂ) ^ (p * q) *
        (∏ i : Fin p, Complex.Gamma (s - (q : ℂ) - (i : ℂ))) /
        (∏ i : Fin p, Complex.Gamma (s - (i : ℂ))) := by
  rw [huaGammaRatio_def, multivariateComplexGamma_eq_prod_gamma p (s - (q : ℂ)),
    multivariateComplexGamma_eq_prod_gamma p s]
  have hpi2 : (2 * (Real.pi : ℂ)) ≠ 0 :=
    mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  have hpow2 : (2 : ℂ) ^ p ≠ 0 := pow_ne_zero p two_ne_zero
  have hcpow_num : (2 * (Real.pi : ℂ)) ^
      (-(p : ℂ) * (s - (q : ℂ)) + ((p * (p - 1) : ℕ) : ℂ) / 2) =
      (2 * (Real.pi : ℂ)) ^ (-(p : ℂ) * s + ((p * (p - 1) : ℕ) : ℂ) / 2) *
        (2 * (Real.pi : ℂ)) ^ ((p * q : ℕ) : ℂ) := by
    rw [← Complex.cpow_add _ _ hpi2]
    congr 1; push_cast; ring
  have hcpow_den : (2 * (Real.pi : ℂ)) ^ (-(p : ℂ) * s + ((p * (p - 1) : ℕ) : ℂ) / 2) ≠ 0 :=
    Complex.cpow_ne_zero_iff.mpr (Or.inl hpi2)
  rw [hcpow_num]
  have hnat_pow : (2 * (Real.pi : ℂ)) ^ ((p * q : ℕ) : ℂ) =
      (2 : ℂ) ^ ((p * q : ℕ) : ℂ) * (Real.pi : ℂ) ^ (p * q) := by
    rw [Complex.cpow_natCast, mul_pow, ← Complex.cpow_natCast (2 : ℂ)]
  rw [hnat_pow]
  have h2neg : (2 : ℂ) ^ (-((p * q : ℕ) : ℂ)) * (2 : ℂ) ^ ((p * q : ℕ) : ℂ) = 1 := by
    rw [← Complex.cpow_add _ _ two_ne_zero, neg_add_cancel, Complex.cpow_zero]
  have hsimp : (2 : ℂ) ^ (-((p * q : ℕ) : ℂ)) *
      (((2 : ℂ) ^ p * ((2 * (Real.pi : ℂ)) ^ (-(p : ℂ) * s + ((p * (p - 1) : ℕ) : ℂ) / 2) *
          ((2 : ℂ) ^ ((p * q : ℕ) : ℂ) * (Real.pi : ℂ) ^ (p * q))) *
          ∏ i : Fin p, Complex.Gamma (s - (q : ℂ) - (i : ℂ))) /
        ((2 : ℂ) ^ p * (2 * (Real.pi : ℂ)) ^ (-(p : ℂ) * s + ((p * (p - 1) : ℕ) : ℂ) / 2) *
          ∏ i : Fin p, Complex.Gamma (s - (i : ℂ)))) =
      ((2 : ℂ) ^ (-((p * q : ℕ) : ℂ)) * (2 : ℂ) ^ ((p * q : ℕ) : ℂ)) *
        ((Real.pi : ℂ) ^ (p * q) * ∏ i : Fin p, Complex.Gamma (s - (q : ℂ) - (i : ℂ))) /
        ∏ i : Fin p, Complex.Gamma (s - (i : ℂ)) := by
    field_simp [hpow2, hcpow_den, hden]
  rw [hsimp, h2neg, one_mul]

/-- Closed-form Euclidean matrix-ball evaluation in terms of `Complex.Gamma` for $p = 1$,
matching the spherical ball integral over $\mathbb{C}^q$. -/
theorem huaGammaRatio_one_right_eq_gamma {q : ℕ} {s : ℂ} (hden : Complex.Gamma s ≠ 0) :
    (2 : ℂ) ^ (-(q : ℂ)) * huaGammaRatio 1 q s =
      (Real.pi : ℂ) ^ q * Complex.Gamma (s - (q : ℂ)) / Complex.Gamma s := by
  have h := huaGammaRatio_eq_pi_mul_gamma (p := 1) (q := q) (s := s) (by simpa using hden)
  simpa using h

end HuaRatio

/-! ### 3. Scalar Holomorphic $L$-Factor, Siegel–Godement Factor, and Doubling Cancellation -/

section DoublingGamma

/-- Archimedean standard $L$-factor $L_\infty^{\mathrm{std}}(s + \tfrac{1}{2}, \pi_{p,q,l})$
of the scalar holomorphic discrete series of $\mathrm{U}(p, q)$ with scalar weight parameter $l$:
$\Gamma_p^{\mathbb{C}}(s + \frac{l + p - q}{2}) \cdot
\Gamma_q^{\mathbb{C}}(s + \frac{l + q - p}{2})$. -/
noncomputable def scalarHolomorphicLFactor (p q : ℕ) (l s : ℂ) : ℂ :=
  multivariateComplexGamma p (s + (l + (p : ℂ) - (q : ℂ)) / 2) *
    multivariateComplexGamma q (s + (l + (q : ℂ) - (p : ℂ)) / 2)

/-- Definitional expansion of `ArchimedeanDoubling.scalarHolomorphicLFactor`. -/
theorem scalarHolomorphicLFactor_def (p q : ℕ) (l s : ℂ) :
    scalarHolomorphicLFactor p q l s =
      multivariateComplexGamma p (s + (l + (p : ℂ) - (q : ℂ)) / 2) *
        multivariateComplexGamma q (s + (l + (q : ℂ) - (p : ℂ)) / 2) := by
  rfl

theorem scalarHolomorphicLFactor_comm (p q : ℕ) (l s : ℂ) :
    scalarHolomorphicLFactor p q l s = scalarHolomorphicLFactor q p l s := by
  simp [scalarHolomorphicLFactor, mul_comm]

/-- The Siegel–Godement Gamma factor $\Gamma_m^{\mathbb{C}}(s + \frac{l + m}{2})$ produced by the
weight-$l$ matrix Gaussian integral on $\mathrm{GL}_m(\mathbb{C})$. -/
noncomputable def siegelGodementFactor (m : ℕ) (l s : ℂ) : ℂ :=
  multivariateComplexGamma m (s + (l + (m : ℂ)) / 2)

/-- Definitional expansion of `ArchimedeanDoubling.siegelGodementFactor`. -/
theorem siegelGodementFactor_def (m : ℕ) (l s : ℂ) :
    siegelGodementFactor m l s = multivariateComplexGamma m (s + (l + (m : ℂ)) / 2) := by
  rfl

/-- The archimedean Siegel Eisenstein normalizing factor
$d_{m,\infty}(s, \chi_k) = \prod_{j=0}^{m-1} \Gamma_{\mathbb{R}}(2s + m - j + \delta_{k+j})$,
where $\delta_r = (r \bmod 2) \in \{0, 1\}$ is the parity of the quadratic twist
$\chi_k|_{\mathbb{R}^\times} \epsilon_{\mathbb{C}/\mathbb{R}}^j$. -/
noncomputable def doublingNormalizingFactor (m : ℕ) (k : ℤ) (s : ℂ) : ℂ :=
  ∏ j : Fin m,
    Complex.Gammaℝ (2 * s + (m : ℂ) - (j : ℂ) + (Int.emod (k + (j : ℤ)) 2 : ℂ))

/-- Definitional expansion of `ArchimedeanDoubling.doublingNormalizingFactor`. -/
theorem doublingNormalizingFactor_def (m : ℕ) (k : ℤ) (s : ℂ) :
    doublingNormalizingFactor m k s =
      ∏ j : Fin m,
        Complex.Gammaℝ (2 * s + (m : ℂ) - (j : ℂ) + (Int.emod (k + (j : ℤ)) 2 : ℂ)) := by
  rfl

/-- **Exact Archimedean Doubling Cancellation Identity**: multiplying the Siegel–Godement
Gamma factor $\Gamma_{p+q}^{\mathbb{C}}(s + \frac{l+p+q}{2})$ by the Hua matrix-ball Beta ratio
$B_{p,q}^{\mathbb{C}}(s + \frac{l+p+q}{2})$ cancels the first $p$ Gamma factors and produces the
standard $L$-factor $L_\infty^{\mathrm{std}}(s + \tfrac{1}{2}, \pi_{p,q,l})$. -/
theorem siegelGodementFactor_mul_huaGammaRatio {p q : ℕ} {l s : ℂ}
    (hp : multivariateComplexGamma p (s + (l + (p : ℂ) + (q : ℂ)) / 2) ≠ 0) :
    siegelGodementFactor (p + q) l s * huaGammaRatio p q (s + (l + (p : ℂ) + (q : ℂ)) / 2) =
      scalarHolomorphicLFactor p q l s := by
  rw [siegelGodementFactor_def, huaGammaRatio_def, scalarHolomorphicLFactor_def]
  have hshift1 : s + (l + ((p + q : ℕ) : ℂ)) / 2 = s + (l + (p : ℂ) + (q : ℂ)) / 2 := by
    push_cast; ring
  have hshift2 : s + (l + (p : ℂ) + (q : ℂ)) / 2 - (q : ℂ) =
      s + (l + (p : ℂ) - (q : ℂ)) / 2 := by ring
  have hshift3 : s + (l + (p : ℂ) + (q : ℂ)) / 2 - (p : ℂ) =
      s + (l + (q : ℂ) - (p : ℂ)) / 2 := by ring
  rw [hshift1, hshift2, multivariateComplexGamma_add p q, hshift3, mul_assoc, mul_comm
      (multivariateComplexGamma q (s + (l + (q : ℂ) - (p : ℂ)) / 2)), ← mul_assoc,
    mul_div_cancel₀ _ hp, mul_comm]

/-- Nonvanishing of `scalarHolomorphicLFactor p q l s` on the convergence/holomorphy domain
$\mathrm{Re}(s) > \frac{p + q - \mathrm{Re}(l)}{2} - 1$. -/
theorem scalarHolomorphicLFactor_ne_zero_of_lt_re {p q : ℕ} {l s : ℂ}
    (hs : ((p : ℝ) + (q : ℝ) - l.re) / 2 - 1 < s.re) :
    scalarHolomorphicLFactor p q l s ≠ 0 := by
  rw [scalarHolomorphicLFactor_def]
  refine mul_ne_zero ?_ ?_
  · refine multivariateComplexGamma_ne_zero_of_lt_re ?_
    simp only [add_re, div_ofNat_re, sub_re, natCast_re]
    linarith
  · refine multivariateComplexGamma_ne_zero_of_lt_re ?_
    simp only [add_re, div_ofNat_re, sub_re, natCast_re]
    linarith

/-- Nonvanishing of the Siegel–Godement factor `siegelGodementFactor (p + q) l s` on
$\mathrm{Re}(s) > \frac{p + q - \mathrm{Re}(l)}{2} - 1$. -/
theorem siegelGodementFactor_ne_zero_of_lt_re {p q : ℕ} {l s : ℂ}
    (hs : ((p : ℝ) + (q : ℝ) - l.re) / 2 - 1 < s.re) :
    siegelGodementFactor (p + q) l s ≠ 0 := by
  rw [siegelGodementFactor_def]
  refine multivariateComplexGamma_ne_zero_of_lt_re ?_
  simp only [add_re, natCast_re, div_ofNat_re]
  push_cast
  linarith

/-- Nonvanishing of `doublingNormalizingFactor m k s` in the half-plane $\mathrm{Re}(s) > -1/2$. -/
theorem doublingNormalizingFactor_ne_zero_of_lt_re {m : ℕ} {k : ℤ} {s : ℂ}
    (hs : -(1 / 2 : ℝ) < s.re) :
    doublingNormalizingFactor m k s ≠ 0 := by
  rw [doublingNormalizingFactor_def, Finset.prod_ne_zero_iff]
  intro j _
  rw [Complex.Gammaℝ_def]
  refine mul_ne_zero (Complex.cpow_ne_zero_iff.mpr (Or.inl (by exact_mod_cast Real.pi_ne_zero))) ?_
  refine Complex.Gamma_ne_zero_of_re_pos ?_
  have hj : (j : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast j.isLt
  have hmod : (0 : ℝ) ≤ ((Int.emod (k + (j : ℤ)) 2 : ℤ) : ℝ) := by
    exact_mod_cast Int.emod_nonneg (k + (j : ℤ)) (by norm_num)
  simp only [div_ofNat_re, add_re, sub_re, mul_re, re_ofNat, im_ofNat, zero_mul, sub_zero,
    natCast_re, intCast_re]
  linarith

/-- Nonvanishing of `huaGammaRatio p q s` when $\mathrm{Re}(s) > p + q - 1$. -/
theorem huaGammaRatio_ne_zero_of_lt_re {p q : ℕ} {s : ℂ}
    (hs : ((p + q : ℕ) : ℝ) - 1 < s.re) : huaGammaRatio p q s ≠ 0 := by
  rw [huaGammaRatio_def]
  refine div_ne_zero (multivariateComplexGamma_ne_zero_of_lt_re ?_)
    (multivariateComplexGamma_ne_zero_of_lt_re ?_)
  · simp only [sub_re, natCast_re]
    push_cast at hs
    linarith
  · push_cast at hs
    have hq : (0 : ℝ) ≤ (q : ℝ) := Nat.cast_nonneg q
    linarith

/-- For real $t$, `Complex.Gammaℂ (t : ℂ)` equals the real value $2 (2\pi)^{-t} \Gamma(t)$. -/
theorem Gammaℂ_ofReal (t : ℝ) :
    Complex.Gammaℂ (t : ℂ) = ((2 * (2 * Real.pi) ^ (-t) * Real.Gamma t : ℝ) : ℂ) := by
  rw [Complex.Gammaℂ_def, Complex.Gamma_ofReal]
  have hpi : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  rw [show (-(t : ℂ)) = ((-t : ℝ) : ℂ) by push_cast; rfl,
    show (2 * (Real.pi : ℂ)) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; rfl,
    ← Complex.ofReal_cpow hpi (-t)]
  push_cast
  rfl

/-- For real $t > n - 1$, `multivariateComplexGamma n (t : ℂ)` is real and strictly positive. -/
theorem multivariateComplexGamma_ofReal_re_pos {n : ℕ} {t : ℝ} (ht : (n : ℝ) - 1 < t) :
    (multivariateComplexGamma n (t : ℂ)).im = 0 ∧
      0 < (multivariateComplexGamma n (t : ℂ)).re := by
  have heq : multivariateComplexGamma n (t : ℂ) =
      ((∏ i : Fin n, (2 * (2 * Real.pi) ^ (-(t - (i : ℝ))) * Real.Gamma (t - (i : ℝ))) : ℝ) :
        ℂ) := by
    rw [multivariateComplexGamma_def, Complex.ofReal_prod]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [show (t : ℂ) - (i : ℂ) = ((t - (i : ℝ) : ℝ) : ℂ) by push_cast; rfl, Gammaℂ_ofReal]
  rw [heq, Complex.ofReal_im, Complex.ofReal_re]
  refine ⟨rfl, Finset.prod_pos fun i _ ↦ ?_⟩
  have hi : (i : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast i.isLt
  have hti : 0 < t - (i : ℝ) := by linarith
  have h2pi : 0 < 2 * Real.pi := by positivity
  exact mul_pos (mul_pos zero_lt_two (Real.rpow_pos_of_pos h2pi _)) (Real.Gamma_pos_of_pos hti)

/-- On the real ray $s > p + q - 1$, `huaGammaRatio p q (s : ℂ)` is real and strictly positive. -/
theorem huaGammaRatio_ofReal_re_pos {p q : ℕ} {s : ℝ} (hs : ((p + q : ℕ) : ℝ) - 1 < s) :
    (huaGammaRatio p q (s : ℂ)).im = 0 ∧ 0 < (huaGammaRatio p q (s : ℂ)).re := by
  have hnum := multivariateComplexGamma_ofReal_re_pos (n := p) (t := s - (q : ℝ))
    (by push_cast at hs; linarith)
  have hden := multivariateComplexGamma_ofReal_re_pos (n := p) (t := s)
    (by push_cast at hs; have : (0 : ℝ) ≤ q := Nat.cast_nonneg q; linarith)
  rw [huaGammaRatio_def, show (s : ℂ) - (q : ℂ) = ((s - (q : ℝ) : ℝ) : ℂ) by push_cast; rfl]
  have h1 : multivariateComplexGamma p ((s - (q : ℝ) : ℝ) : ℂ) =
      ((multivariateComplexGamma p ((s - (q : ℝ) : ℝ) : ℂ)).re : ℂ) :=
    Complex.ext rfl hnum.1
  have h2 : multivariateComplexGamma p (s : ℂ) = ((multivariateComplexGamma p (s : ℂ)).re : ℂ) :=
    Complex.ext rfl hden.1
  rw [h1, h2, ← Complex.ofReal_div, Complex.ofReal_im, Complex.ofReal_re]
  exact ⟨rfl, div_pos hnum.2 hden.2⟩

end DoublingGamma

/-! ### 4. Non-Vacuity Witness -/

section Witness

/-- Non-vacuity witness for rank $(2, 1)$ at spectral shift $s = 1$, weight $l = 3$:
$B_{2,1}^{\mathbb{C}}(4) = 2\pi^2 / 3$, $2^{-2} B_{2,1}^{\mathbb{C}}(4) = \pi^2 / 6$,
and the doubling cancellation and nonvanishing properties hold unconditionally. -/
theorem witness_archimedean_doubling_gamma_u21 :
    huaGammaRatio 2 1 4 = 2 * (Real.pi : ℂ) ^ 2 / 3 ∧
      (2 : ℂ) ^ (-((2 * 1 : ℕ) : ℂ)) * huaGammaRatio 2 1 4 = (Real.pi : ℂ) ^ 2 / 6 ∧
      siegelGodementFactor (2 + 1) 3 1 * huaGammaRatio 2 1 (1 + (3 + 2 + 1) / 2) =
        scalarHolomorphicLFactor 2 1 3 1 ∧
      scalarHolomorphicLFactor 2 1 3 1 ≠ 0 ∧
      doublingNormalizingFactor 3 0 1 ≠ 0 := by
  have hratio : huaGammaRatio 2 1 4 = 2 * (Real.pi : ℂ) ^ 2 / 3 := by
    have hm4 : multivariateComplexGamma 2 (4 : ℂ) = Complex.Gammaℂ 4 * Complex.Gammaℂ 3 := by
      rw [multivariateComplexGamma_succ, multivariateComplexGamma_succ,
        multivariateComplexGamma_zero, mul_one]
      norm_num
    have hm3 :
        multivariateComplexGamma 2 ((4 : ℂ) - 1) = Complex.Gammaℂ 3 * Complex.Gammaℂ 2 := by
      rw [multivariateComplexGamma_succ, multivariateComplexGamma_succ,
        multivariateComplexGamma_zero, mul_one]
      norm_num
    have h43 : Complex.Gammaℂ (4 : ℂ) = Complex.Gammaℂ (3 : ℂ) * 3 / 2 / (Real.pi : ℂ) := by
      rw [show (4 : ℂ) = (3 : ℂ) + 1 by norm_num, Complex.Gammaℂ_add_one (by norm_num)]
    have h32 : Complex.Gammaℂ (3 : ℂ) = Complex.Gammaℂ (2 : ℂ) * 2 / 2 / (Real.pi : ℂ) := by
      rw [show (3 : ℂ) = (2 : ℂ) + 1 by norm_num, Complex.Gammaℂ_add_one (by norm_num)]
    have hg3 : Complex.Gammaℂ (3 : ℂ) ≠ 0 :=
      Complex.Gammaℂ_ne_zero_of_not_nonpos_int fun n heq ↦ by
        have := congrArg Complex.re heq; simp only [re_ofNat, neg_re, natCast_re] at this; linarith
    have hg2 : Complex.Gammaℂ (2 : ℂ) ≠ 0 :=
      Complex.Gammaℂ_ne_zero_of_not_nonpos_int fun n heq ↦ by
        have := congrArg Complex.re heq; simp only [re_ofNat, neg_re, natCast_re] at this; linarith
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    rw [huaGammaRatio_def, Nat.cast_one, hm4, hm3, h43, h32]
    field_simp [hg3, hg2, hpi]
  refine ⟨hratio, ?_, ?_, ?_, ?_⟩
  · rw [hratio]
    norm_num
    rw [show (-2 : ℂ) = ((-2 : ℤ) : ℂ) by norm_num, Complex.cpow_intCast]
    norm_num
    ring
  · have hcancel := siegelGodementFactor_mul_huaGammaRatio (p := 2) (q := 1) (l := 3) (s := 1)
      (multivariateComplexGamma_ne_zero_of_lt_re (by norm_num))
    simpa [Nat.cast_ofNat] using hcancel
  · refine scalarHolomorphicLFactor_ne_zero_of_lt_re ?_
    norm_num
  · refine doublingNormalizingFactor_ne_zero_of_lt_re ?_
    norm_num

end Witness

end ArchimedeanDoubling
