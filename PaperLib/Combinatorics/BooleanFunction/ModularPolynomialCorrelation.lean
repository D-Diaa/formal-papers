/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import CslibFrontier.Foundations.Data.BitString.Sign
public import PaperLib.Combinatorics.BooleanFunction.ModularGowersDecay
public import PaperLib.Computability.Circuit.SmolenskyLowerBound

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Fourier.FiniteAbelian.Orthogonality
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PaperLib.Combinatorics.BooleanFunction.SymmetricCorrelation

/-!
# Discrete Fourier Inversion on `ZMod q` and Correlation Bounds for Modular Residue Indicators

This module combines discrete Fourier inversion on $\mathbb{Z}/q\mathbb{Z}$ with the exponential
correlation decay for modular phases from
`PaperLib.Combinatorics.BooleanFunction.ModularGowersDecay` and modular Hamming-weight
equidistribution from `PaperLib.Combinatorics.BooleanFunction.SymmetricCorrelation` to prove
quantitative correlation and agreement bounds distinguishing $\mathrm{MOD}_q$ and arbitrary
non-constant modular residue indicators from low-degree multivariate polynomials over
$\mathbb{F}_p$ under the uniform distribution on $\{0, 1\}^n$. All results are proved entirely
under standard Lean axioms.

## Main definitions

* `PaperLib.BooleanFunction.zmodFourierCoeff`: discrete Fourier coefficient
  $\widehat{g}(k) = q^{-1} \sum_{r \in \mathbb{Z}/q\mathbb{Z}}
  g(r)\,\overline{\omega^{(kr).\mathrm{val}}}$.
* `PaperLib.BooleanFunction.zmodPrimePowProj`: $p$-power conditional expectation
  $\Pi_{p, q}(g)(z)$ averaging $g$ over residues congruent to $z$ modulo $p^{v_p(q)}$.

## Main results

* `PaperLib.BooleanFunction.zmodFourierCoeff_def`, `PaperLib.BooleanFunction.zmodFourierCoeff_zero`,
  `PaperLib.BooleanFunction.zmodPrimePowProj_def`: defining equations and zeroth Fourier mode.
* `PaperLib.BooleanFunction.zmod_fourier_inversion`, `PaperLib.BooleanFunction.zmod_parseval`,
  `PaperLib.BooleanFunction.sum_norm_zmodFourierCoeff_le_sqrt_sum_sq`,
  `PaperLib.BooleanFunction.sum_norm_zmodFourierCoeff_le_sqrt_of_norm_le_one`,
  `PaperLib.BooleanFunction.zmodPrimePowProj_eq_sum_fourier`,
  `PaperLib.BooleanFunction.zmodPrimePowProj_eq_mean_of_coprime`: discrete Fourier inversion,
  Parseval identity, $L^1$ Fourier norm bounds, and Fourier characterization of $\Pi_{p, q}$.
* `PaperLib.BooleanFunction.norm_expect_residueFun_sub_primePowProj_mul_addChar_le`,
  `PaperLib.BooleanFunction.norm_expect_residueFun_sub_mean_mul_addChar_le`,
  `PaperLib.BooleanFunction.norm_expect_modResFun_sub_inv_mul_addChar_le`: exponential correlation
  decay for residue functions and $\mathrm{MOD}_q$ against degree-$d$ polynomials over
  $\mathbb{F}_p$.
* `PaperLib.BooleanFunction.agreeProb_residueIndicator_le_of_coprime`,
  `PaperLib.BooleanFunction.abs_signedCorr_residueIndicator_sub_mean_le`,
  `PaperLib.BooleanFunction.agreeProb_residueIndicator_le`,
  `PaperLib.BooleanFunction.agreeProb_modResFun_le`: agreement and signed-correlation bounds
  distinguishing $\mathrm{MOD}_q$ and non-constant residue indicators from low-degree $\mathbb{F}_p$
  polynomials.

## References

* J. Bourgain, *Estimation of certain exponential sums arising in complexity theory*, Comptes
  Rendus Mathématique 340 (2005), no. 9, 627–631. DOI: 10.1016/j.crma.2005.03.014.
* W. T. Gowers, *A new proof of Szemerédi's theorem*, Geometric and Functional Analysis 11 (2001),
  no. 3, 465–588. DOI: 10.1007/s00039-001-0332-9.
* R. O'Donnell, *Analysis of Boolean Functions*, Cambridge University Press, 2014.
  DOI: 10.1017/cbo9781139814782.
* T. Tao, *Higher Order Fourier Analysis*, Graduate Studies in Mathematics, vol. 142, American
  Mathematical Society, 2012. DOI: 10.1090/gsm/142.
* T. Tao and V. H. Vu, *Additive Combinatorics*, Cambridge Studies in Advanced Mathematics,
  vol. 105, Cambridge University Press, 2006. DOI: 10.1017/cbo9780511755149.
* E. Viola and A. Wigderson, *Norms, XOR lemmas, and lower bounds for polynomials and protocols*,
  Theory of Computing 4 (2008), no. 7, 137–168. DOI: 10.4086/toc.2008.v004a007.
-/

public section

open Finset
open scoped BigOperators

namespace PaperLib.BooleanFunction

/-! ### Discrete Fourier Transform and `p`-Power Mode Projection on `ZMod q` -/

section ZModFourier

/-- The $k$-th discrete Fourier coefficient of $g : \mathbb{Z}/q\mathbb{Z} \to \mathbb{C}$ with
respect to a root of unity $\omega \in \mathbb{C}$:
$$
  \widehat{g}(k) \;=\; \frac{1}{q} \sum_{r \in \mathbb{Z}/q\mathbb{Z}}
    g(r)\,\overline{\omega^{(k r).\mathrm{val}}}.
$$ -/
noncomputable def zmodFourierCoeff {q : ℕ} [NeZero q] (ω : ℂ) (g : ZMod q → ℂ) (k : ZMod q) : ℂ :=
  (q : ℂ)⁻¹ * ∑ r : ZMod q, g r * starRingEnd ℂ (ω ^ (k * r).val)

/-- Unfolding lemma for `PaperLib.BooleanFunction.zmodFourierCoeff`. -/
theorem zmodFourierCoeff_def {q : ℕ} [NeZero q] (ω : ℂ) (g : ZMod q → ℂ) (k : ZMod q) :
    zmodFourierCoeff ω g k =
      (q : ℂ)⁻¹ * ∑ r : ZMod q, g r * starRingEnd ℂ (ω ^ (k * r).val) := by
  rfl

/-- The zeroth discrete Fourier coefficient is the uniform mean of $g$ over
$\mathbb{Z}/q\mathbb{Z}$. -/
@[simp]
theorem zmodFourierCoeff_zero {q : ℕ} [NeZero q] (ω : ℂ) (g : ZMod q → ℂ) :
    zmodFourierCoeff ω g 0 = (q : ℂ)⁻¹ * ∑ r : ZMod q, g r := by
  simp [zmodFourierCoeff]

/-- The $p$-power conditional expectation $\Pi_{p, q}(g) : \mathbb{Z}/q\mathbb{Z} \to \mathbb{C}$,
averaging $g$ over residues congruent to $z$ modulo $p^{v_p(q)}$. -/
noncomputable def zmodPrimePowProj (p q : ℕ) [NeZero q] (g : ZMod q → ℂ) (z : ZMod q) : ℂ :=
  ((q / p ^ (q.factorization p) : ℕ) : ℂ)⁻¹ *
    ∑ r ∈ Finset.univ.filter (fun r : ZMod q ↦
      r.val % (p ^ (q.factorization p)) = z.val % (p ^ (q.factorization p))), g r

/-- Unfolding lemma for `PaperLib.BooleanFunction.zmodPrimePowProj`. -/
theorem zmodPrimePowProj_def (p q : ℕ) [NeZero q] (g : ZMod q → ℂ) (z : ZMod q) :
    zmodPrimePowProj p q g z =
      ((q / p ^ (q.factorization p) : ℕ) : ℂ)⁻¹ *
        ∑ r ∈ Finset.univ.filter (fun r : ZMod q ↦
          r.val % (p ^ (q.factorization p)) = z.val % (p ^ (q.factorization p))), g r := by
  rfl

private lemma norm_eq_one_of_isPrimitiveRoot {q : ℕ} [NeZero q] {ω : ℂ}
    (hω : IsPrimitiveRoot ω q) : ‖ω‖ = 1 := by
  have hpow : ‖ω‖ ^ q = 1 := by
    rw [← norm_pow, hω.pow_eq_one, norm_one]
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have h := pow_lt_pow_left₀ hlt (norm_nonneg ω) (NeZero.ne q)
    rw [one_pow] at h
    linarith
  · have h := pow_lt_pow_left₀ hgt zero_le_one (NeZero.ne q)
    rw [one_pow] at h
    linarith

private lemma pow_val_natCast_of_isPrimitiveRoot {q : ℕ} {ω : ℂ}
    (hω : IsPrimitiveRoot ω q) (m : ℕ) : ω ^ (m : ZMod q).val = ω ^ m := by
  rw [ZMod.val_natCast]
  conv_rhs => rw [← Nat.div_add_mod m q, pow_add, pow_mul, hω.pow_eq_one, one_pow, one_mul]

private lemma pow_val_mul_conj_pow_val {q : ℕ} [NeZero q] {ω : ℂ}
    (hω : IsPrimitiveRoot ω q) (a b : ZMod q) :
    ω ^ a.val * starRingEnd ℂ (ω ^ b.val) = ω ^ (a - b).val := by
  have hnorm : ‖ω‖ = 1 := norm_eq_one_of_isPrimitiveRoot hω
  have hne : ω ^ b.val ≠ 0 := by
    intro h0
    have := congrArg norm h0
    simp [norm_pow, hnorm] at this
  apply mul_right_cancel₀ hne
  have hconj : starRingEnd ℂ (ω ^ b.val) * ω ^ b.val = 1 := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_pow, hnorm]
    simp
  calc
    ω ^ a.val * starRingEnd ℂ (ω ^ b.val) * ω ^ b.val
        = ω ^ a.val * (starRingEnd ℂ (ω ^ b.val) * ω ^ b.val) := by ring
    _ = ω ^ a.val := by rw [hconj, mul_one]
    _ = ω ^ (((a - b).val + b.val : ℕ) : ZMod q).val := by simp [Nat.cast_add]
    _ = ω ^ ((a - b).val + b.val) := pow_val_natCast_of_isPrimitiveRoot hω _
    _ = ω ^ (a - b).val * ω ^ b.val := by rw [pow_add]

private lemma sum_zmod_eq_sum_range {q : ℕ} [NeZero q] {M : Type*} [AddCommMonoid M]
    (f : ℕ → M) : ∑ k : ZMod q, f k.val = ∑ j ∈ Finset.range q, f j := by
  refine Finset.sum_bij (fun k _ ↦ k.val) ?_ ?_ ?_ ?_
  · intro k _; exact Finset.mem_range.mpr (ZMod.val_lt k)
  · intro k₁ _ k₂ _ h; exact ZMod.val_injective q h
  · intro j hj
    refine ⟨(j : ZMod q), Finset.mem_univ _, ZMod.val_natCast_of_lt (Finset.mem_range.mp hj)⟩
  · intro _ _; rfl

private lemma sum_zmod_pow_eq_ite {q : ℕ} [NeZero q] {ω : ℂ}
    (hω : IsPrimitiveRoot ω q) (u : ZMod q) :
    ∑ k : ZMod q, ω ^ (k * u).val = if u = 0 then (q : ℂ) else 0 := by
  have hterm : ∀ k : ZMod q, ω ^ (k * u).val = (ω ^ u.val) ^ k.val := fun k ↦ by
    have hmul : ((k.val * u.val : ℕ) : ZMod q) = k * u := by simp [Nat.cast_mul]
    rw [← hmul, pow_val_natCast_of_isPrimitiveRoot hω, mul_comm, pow_mul]
  simp_rw [hterm]
  rw [sum_zmod_eq_sum_range (fun j ↦ (ω ^ u.val) ^ j)]
  by_cases hu : u = 0
  · subst hu; simp
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hu)]
    have hne0 : u.val ≠ 0 := fun h ↦ hu ((ZMod.val_eq_zero u).mp h)
    have hne : ω ^ u.val ≠ 1 := hω.pow_ne_one_of_pos_of_lt hne0 (ZMod.val_lt u)
    rw [geom_sum_eq hne, ← pow_mul, mul_comm u.val q, pow_mul, hω.pow_eq_one, one_pow,
      sub_self, zero_div]

private lemma sum_zmod_orthog {q : ℕ} [NeZero q] {ω : ℂ}
    (hω : IsPrimitiveRoot ω q) (z r : ZMod q) :
    ∑ k : ZMod q, ω ^ (k * z).val * starRingEnd ℂ (ω ^ (k * r).val) =
      if r = z then (q : ℂ) else 0 := by
  have hterm : ∀ k : ZMod q,
      ω ^ (k * z).val * starRingEnd ℂ (ω ^ (k * r).val) = ω ^ (k * (z - r)).val := fun k ↦ by
    rw [pow_val_mul_conj_pow_val hω, mul_sub]
  simp_rw [hterm]
  rw [sum_zmod_pow_eq_ite hω (z - r)]
  by_cases hrz : r = z
  · subst hrz; simp
  · have hsub : z - r ≠ 0 := sub_ne_zero.mpr (Ne.symm hrz)
    simp [hsub, hrz]

/-- **Discrete Fourier inversion on $\mathbb{Z}/q\mathbb{Z}$**: for a primitive $q$-th root of
unity $\omega$ and any $g : \mathbb{Z}/q\mathbb{Z} \to \mathbb{C}$,
$$
  \sum_{k \in \mathbb{Z}/q\mathbb{Z}} \widehat{g}(k)\,\omega^{(k z).\mathrm{val}} \;=\; g(z).
$$ -/
theorem zmod_fourier_inversion {q : ℕ} [NeZero q] {ω : ℂ}
    (hω : IsPrimitiveRoot ω q) (g : ZMod q → ℂ) (z : ZMod q) :
    ∑ k : ZMod q, zmodFourierCoeff ω g k * ω ^ (k * z).val = g z := by
  simp_rw [zmodFourierCoeff, mul_assoc, Finset.sum_mul]
  rw [← Finset.mul_sum, Finset.sum_comm]
  have hinner : ∀ r : ZMod q,
      ∑ k : ZMod q, g r * starRingEnd ℂ (ω ^ (k * r).val) * ω ^ (k * z).val =
        g r * (if r = z then (q : ℂ) else 0) := fun r ↦ by
    have : ∀ k : ZMod q,
        g r * starRingEnd ℂ (ω ^ (k * r).val) * ω ^ (k * z).val =
          g r * (ω ^ (k * z).val * starRingEnd ℂ (ω ^ (k * r).val)) := fun k ↦ by ring
    simp_rw [this, ← Finset.mul_sum, sum_zmod_orthog hω z r]
  simp_rw [hinner]
  have hq0 : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  rw [Finset.sum_eq_single z (fun r _ hrz ↦ by simp [hrz]) (fun hz ↦ absurd (Finset.mem_univ z) hz)]
  simp only [↓reduceIte]
  field_simp [hq0]

/-- **Parseval identity on $\mathbb{Z}/q\mathbb{Z}$**: for a primitive $q$-th root of unity
$\omega$ and any $g : \mathbb{Z}/q\mathbb{Z} \to \mathbb{C}$,
$$
  \sum_{k \in \mathbb{Z}/q\mathbb{Z}} |\widehat{g}(k)|^2
    \;=\; \frac{1}{q} \sum_{r \in \mathbb{Z}/q\mathbb{Z}} |g(r)|^2.
$$ -/
theorem zmod_parseval {q : ℕ} [NeZero q] {ω : ℂ}
    (hω : IsPrimitiveRoot ω q) (g : ZMod q → ℂ) :
    ∑ k : ZMod q, ‖zmodFourierCoeff ω g k‖ ^ 2 = (q : ℝ)⁻¹ * ∑ r : ZMod q, ‖g r‖ ^ 2 := by
  apply Complex.ofReal_injective
  push_cast
  have hsq : ∀ z : ℂ, (‖z‖ : ℂ) ^ 2 = z * starRingEnd ℂ z := fun z ↦ by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; rfl
  simp_rw [hsq]
  have hexpand : ∀ k : ZMod q,
      zmodFourierCoeff ω g k * starRingEnd ℂ (zmodFourierCoeff ω g k) =
        (q : ℂ)⁻¹ * (q : ℂ)⁻¹ *
          ∑ r₁ : ZMod q, ∑ r₂ : ZMod q,
            g r₁ * starRingEnd ℂ (g r₂) *
              (ω ^ (k * r₂).val * starRingEnd ℂ (ω ^ (k * r₁).val)) := fun k ↦ by
    simp only [zmodFourierCoeff, map_mul, map_inv₀, map_natCast, map_sum,
      RingHomCompTriple.comp_apply, RingHom.id_apply]
    calc
      (q : ℂ)⁻¹ * (∑ r₁ : ZMod q, g r₁ * starRingEnd ℂ (ω ^ (k * r₁).val)) *
          ((q : ℂ)⁻¹ * ∑ r₂ : ZMod q, starRingEnd ℂ (g r₂) * ω ^ (k * r₂).val)
          = (q : ℂ)⁻¹ * (q : ℂ)⁻¹ *
              ((∑ r₁ : ZMod q, g r₁ * starRingEnd ℂ (ω ^ (k * r₁).val)) *
                ∑ r₂ : ZMod q, starRingEnd ℂ (g r₂) * ω ^ (k * r₂).val) := by ring
      _ = (q : ℂ)⁻¹ * (q : ℂ)⁻¹ *
            ∑ r₁ : ZMod q, ∑ r₂ : ZMod q,
              g r₁ * starRingEnd ℂ (g r₂) *
                (ω ^ (k * r₂).val * starRingEnd ℂ (ω ^ (k * r₁).val)) := by
          rw [Finset.sum_mul_sum]
          congr 1; apply Finset.sum_congr rfl; intro r₁ _
          apply Finset.sum_congr rfl; intro r₂ _; ring
  simp_rw [hexpand, ← Finset.mul_sum]
  rw [Finset.sum_comm]
  have hswap :
      ∑ r₁ : ZMod q, ∑ k : ZMod q, ∑ r₂ : ZMod q,
          g r₁ * starRingEnd ℂ (g r₂) * (ω ^ (k * r₂).val * starRingEnd ℂ (ω ^ (k * r₁).val)) =
        ∑ r₁ : ZMod q, g r₁ * starRingEnd ℂ (g r₁) * (q : ℂ) := by
    apply Finset.sum_congr rfl; intro r₁ _
    rw [Finset.sum_comm]
    have hinner : ∀ r₂ : ZMod q,
        ∑ k : ZMod q,
            g r₁ * starRingEnd ℂ (g r₂) *
              (ω ^ (k * r₂).val * starRingEnd ℂ (ω ^ (k * r₁).val)) =
          g r₁ * starRingEnd ℂ (g r₂) * (if r₁ = r₂ then (q : ℂ) else 0) := fun r₂ ↦ by
      rw [← Finset.mul_sum, sum_zmod_orthog hω r₂ r₁]
    simp_rw [hinner]
    simp only [mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  rw [hswap, ← Finset.sum_mul]
  have hq0 : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  field_simp [hq0]

/-- **$L^1$–$L^2$ Fourier norm bound on $\mathbb{Z}/q\mathbb{Z}$**: by Cauchy–Schwarz and Parseval,
$$
  \sum_{k \in \mathbb{Z}/q\mathbb{Z}} |\widehat{g}(k)|
    \;\le\; \sqrt{\sum_{r \in \mathbb{Z}/q\mathbb{Z}} |g(r)|^2}.
$$ -/
theorem sum_norm_zmodFourierCoeff_le_sqrt_sum_sq {q : ℕ} [NeZero q] {ω : ℂ}
    (hω : IsPrimitiveRoot ω q) (g : ZMod q → ℂ) :
    ∑ k : ZMod q, ‖zmodFourierCoeff ω g k‖ ≤ Real.sqrt (∑ r : ZMod q, ‖g r‖ ^ 2) := by
  apply Real.le_sqrt_of_sq_le
  have hcs := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (ZMod q)))
    (f := fun k : ZMod q ↦ ‖zmodFourierCoeff ω g k‖)
  rw [Finset.card_univ, ZMod.card, zmod_parseval hω g] at hcs
  have hq0 : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  simpa [mul_inv_cancel_left₀ hq0] using hcs

/-- **$L^1$ Fourier norm bound for bounded functions**: if $|g(r)| \le 1$ for all
$r \in \mathbb{Z}/q\mathbb{Z}$, then $\sum_k |\widehat{g}(k)| \le \sqrt{q}$. -/
theorem sum_norm_zmodFourierCoeff_le_sqrt_of_norm_le_one {q : ℕ} [NeZero q] {ω : ℂ}
    (hω : IsPrimitiveRoot ω q) {g : ZMod q → ℂ} (hg : ∀ r : ZMod q, ‖g r‖ ≤ 1) :
    ∑ k : ZMod q, ‖zmodFourierCoeff ω g k‖ ≤ Real.sqrt q := by
  refine (sum_norm_zmodFourierCoeff_le_sqrt_sum_sq hω g).trans ?_
  apply Real.sqrt_le_sqrt
  calc
    ∑ r : ZMod q, ‖g r‖ ^ 2 ≤ ∑ _r : ZMod q, (1 : ℝ) := by
      apply Finset.sum_le_sum; intro r _
      nlinarith [norm_nonneg (g r), hg r]
    _ = (q : ℝ) := by simp [ZMod.card]

private lemma dvd_val_sub_iff_mod_eq {q d : ℕ} [NeZero q] (hd : d ∣ q) (z r : ZMod q) :
    d ∣ (z - r).val ↔ r.val % d = z.val % d := by
  have hadd : (r.val + (z - r).val) % q = z.val := by
    have hcast : ((r.val + (z - r).val : ℕ) : ZMod q) = z := by simp [Nat.cast_add]
    rw [← ZMod.val_natCast, hcast]
  have hmod : (r.val + (z - r).val) % d = z.val % d := by
    rw [← hadd, Nat.mod_mod_of_dvd _ hd]
  have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd (NeZero.pos q)
  constructor
  · intro h
    rw [← hmod, Nat.add_mod, Nat.mod_eq_zero_of_dvd h, add_zero, Nat.mod_mod]
  · intro h
    rw [Nat.dvd_iff_mod_eq_zero]
    have h1 : (r.val % d + (z - r).val % d) % d = r.val % d := by
      rw [← Nat.add_mod, hmod, h]
    have ha : r.val % d < d := Nat.mod_lt _ hd_pos
    have hb : (z - r).val % d < d := Nat.mod_lt _ hd_pos
    by_cases hsum : r.val % d + (z - r).val % d < d
    · rw [Nat.mod_eq_of_lt hsum] at h1; omega
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at h1; omega

/-- **Fourier characterization of the $p$-power projection**: $\Pi_{p, q}(g)(z)$ equals the partial
Fourier sum over modes $k \in \mathbb{Z}/q\mathbb{Z}$ divisible by $m = q / p^{v_p(q)}$. -/
theorem zmodPrimePowProj_eq_sum_fourier {p q : ℕ} [NeZero q] {ω : ℂ}
    (hω : IsPrimitiveRoot ω q) (g : ZMod q → ℂ) (z : ZMod q) :
    zmodPrimePowProj p q g z =
      ∑ k ∈ Finset.univ.filter (fun k : ZMod q ↦ (q / p ^ (q.factorization p)) ∣ k.val),
        zmodFourierCoeff ω g k * ω ^ (k * z).val := by
  set qp : ℕ := p ^ (q.factorization p)
  set m : ℕ := q / qp
  have hqp_dvd : qp ∣ q := Nat.ordProj_dvd q p
  have hqp_pos : 0 < qp := Nat.pos_of_dvd_of_pos hqp_dvd (NeZero.pos q)
  have hq_eq : qp * m = q := Nat.mul_div_cancel' hqp_dvd
  have hm_pos : 0 < m := Nat.div_pos (Nat.le_of_dvd (NeZero.pos q) hqp_dvd) hqp_pos
  symm
  simp_rw [zmodFourierCoeff, mul_assoc, Finset.sum_mul]
  rw [← Finset.mul_sum, Finset.sum_comm]
  have hinner : ∀ r : ZMod q,
      ∑ k ∈ Finset.univ.filter (fun k : ZMod q ↦ m ∣ k.val),
          g r * starRingEnd ℂ (ω ^ (k * r).val) * ω ^ (k * z).val =
        g r * (if r.val % qp = z.val % qp then (qp : ℂ) else 0) := fun r ↦ by
    have hterm : ∀ k : ZMod q,
        g r * starRingEnd ℂ (ω ^ (k * r).val) * ω ^ (k * z).val =
          g r * ω ^ (k * (z - r)).val := fun k ↦ by
      rw [show g r * starRingEnd ℂ (ω ^ (k * r).val) * ω ^ (k * z).val =
            g r * (ω ^ (k * z).val * starRingEnd ℂ (ω ^ (k * r).val)) by ring,
        pow_val_mul_conj_pow_val hω, mul_sub]
    simp_rw [hterm, ← Finset.mul_sum]
    congr 1
    have hbij :
        ∑ k ∈ Finset.univ.filter (fun k : ZMod q ↦ m ∣ k.val), ω ^ (k * (z - r)).val =
          ∑ j ∈ Finset.range qp, (ω ^ (m * (z - r).val)) ^ j := by
      refine Finset.sum_bij (fun k _ ↦ k.val / m) ?_ ?_ ?_ ?_
      · intro k hk
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
        rw [Finset.mem_range]
        have hlt : k.val < qp * m := by linarith [ZMod.val_lt k, hq_eq]
        exact (Nat.div_lt_iff_lt_mul hm_pos).mpr hlt
      · intro k₁ hk₁ k₂ hk₂ h
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk₁ hk₂
        apply ZMod.val_injective q
        rw [← Nat.mul_div_cancel' hk₁, ← Nat.mul_div_cancel' hk₂, h]
      · intro j hj
        rw [Finset.mem_range] at hj
        have hlt : j * m < q := by
          have : j * m < qp * m := Nat.mul_lt_mul_of_pos_right hj hm_pos
          omega
        refine ⟨((j * m : ℕ) : ZMod q), ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and,
            ZMod.val_natCast_of_lt hlt]
          exact dvd_mul_left m j
        · rw [ZMod.val_natCast_of_lt hlt, Nat.mul_div_cancel j hm_pos]
      · intro k hk
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
        have hmul : ((k.val * (z - r).val : ℕ) : ZMod q) = k * (z - r) := by simp [Nat.cast_mul]
        rw [← hmul, pow_val_natCast_of_isPrimitiveRoot hω]
        conv_lhs => rw [← Nat.mul_div_cancel' hk]
        rw [show m * (k.val / m) * (z - r).val = m * (z - r).val * (k.val / m) by ring, pow_mul]
    rw [hbij]
    set ζ : ℂ := ω ^ (m * (z - r).val)
    have hζ_pow : ζ ^ qp = 1 := by
      dsimp [ζ]
      have hexp : m * (z - r).val * qp = q * (z - r).val := by nlinarith [hq_eq]
      rw [← pow_mul, hexp, pow_mul, hω.pow_eq_one, one_pow]
    by_cases hmod : r.val % qp = z.val % qp
    · simp only [hmod, ↓reduceIte]
      have hdvd : qp ∣ (z - r).val := (dvd_val_sub_iff_mod_eq hqp_dvd z r).mpr hmod
      have hq_dvd : q ∣ m * (z - r).val := by
        rcases hdvd with ⟨c, hc⟩
        exact ⟨c, by nlinarith [hq_eq, hc]⟩
      have hζ1 : ζ = 1 := by
        rcases hq_dvd with ⟨t, ht⟩
        dsimp [ζ]; rw [ht, pow_mul, hω.pow_eq_one, one_pow]
      simp [hζ1]
    · simp only [hmod, ↓reduceIte]
      have hndvd : ¬ qp ∣ (z - r).val := fun h ↦ hmod ((dvd_val_sub_iff_mod_eq hqp_dvd z r).mp h)
      have hζ_ne : ζ ≠ 1 := by
        intro hζ1
        have hq_dvd : q ∣ m * (z - r).val := hω.dvd_of_pow_eq_one (m * (z - r).val) hζ1
        rcases hq_dvd with ⟨c, hc⟩
        have hmqp : m * (z - r).val = m * (qp * c) := by nlinarith [hq_eq, hc]
        exact hndvd ⟨c, mul_left_cancel₀ hm_pos.ne' hmqp⟩
      rw [geom_sum_eq hζ_ne, hζ_pow, sub_self, zero_div]
  simp_rw [hinner]
  rw [show ∑ r : ZMod q, g r * (if r.val % qp = z.val % qp then (qp : ℂ) else 0) =
      (∑ r ∈ Finset.univ.filter (fun r : ZMod q ↦ r.val % qp = z.val % qp), g r) * (qp : ℂ) by
    rw [Finset.sum_mul, Finset.sum_filter]
    apply Finset.sum_congr rfl; intro r _
    split_ifs <;> ring]
  rw [zmodPrimePowProj_def]
  have hqp0 : (qp : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hqp_pos)
  have hm0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hm_pos)
  have hq_cast : (q : ℂ) = (qp : ℂ) * (m : ℂ) := by exact_mod_cast hq_eq.symm
  change (q : ℂ)⁻¹ * ((∑ r ∈ Finset.univ.filter (fun r : ZMod q ↦ r.val % qp = z.val % qp), g r) *
      (qp : ℂ)) =
    (m : ℂ)⁻¹ * ∑ r ∈ Finset.univ.filter (fun r : ZMod q ↦ r.val % qp = z.val % qp), g r
  rw [hq_cast]
  field_simp [hqp0, hm0]

/-- When $\gcd(p, q) = 1$, the $p$-power projection $\Pi_{p, q}(g)(z)$ equals the constant mean
$q^{-1} \sum_{r \in \mathbb{Z}/q\mathbb{Z}} g(r)$. -/
theorem zmodPrimePowProj_eq_mean_of_coprime {p q : ℕ} [NeZero q]
    (hcop : Nat.Coprime p q) (g : ZMod q → ℂ) (z : ZMod q) :
    zmodPrimePowProj p q g z = (q : ℂ)⁻¹ * ∑ r : ZMod q, g r := by
  have hfac : q.factorization p = 0 := by
    by_cases hp : p.Prime
    · exact Nat.factorization_eq_zero_of_not_dvd (hp.coprime_iff_not_dvd.mp hcop)
    · exact Nat.factorization_eq_zero_of_not_prime q hp
  rw [zmodPrimePowProj_def, hfac, pow_zero, Nat.div_one]
  congr 1
  simp only [Nat.mod_one, Finset.filter_true]

end ZModFourier

/-! ### Exponential Correlation Decay for Residue Functions Against Low-Degree Polynomials -/

section ResidueCorrelation

/-- **Correlation decay for residue functions against degree-$d$ $\mathbb{F}_p$ polynomials**:
for a prime $p$, modulus $q \ge 1$, primitive $q$-th root of unity $\omega$, additive character
$\psi : \mathbb{Z}/p\mathbb{Z} \to \mathbb{C}^\times$, polynomial
$P \in (\mathbb{Z}/p\mathbb{Z})[X_1, \dots, X_n]$ of total degree at most $d$, and
$g : \mathbb{Z}/q\mathbb{Z} \to \mathbb{C}$, writing $m = q / p^{v_p(q)}$,
$$
  \left|\mathbb{E}_{x \in \{0, 1\}^n}\!\left[\bigl(g(w(x)) -
    \Pi_{p, q}(g)(w(x))\bigr)\,\psi(P(x))\right]\right|
    \;\le\; \left(\sum_{m \nmid k.\mathrm{val}} |\widehat{g}(k)|\right)
      \exp\!\left(-c_{p, q}\,\frac{n}{C_p^d}\right).
$$ -/
theorem norm_expect_residueFun_sub_primePowProj_mul_addChar_le {p q n d : ℕ} [NeZero q] {ω : ℂ}
    (hp : p.Prime) (hω : IsPrimitiveRoot ω q) (ψ : AddChar (ZMod p) ℂ)
    {P : MvPolynomial (Fin n) (ZMod p)} (hP : P.totalDegree ≤ d) (g : ZMod q → ℂ) :
    ‖𝔼 x : Fin n → Bool,
        (g (Cslib.BitString.weight x : ZMod q) -
          zmodPrimePowProj p q g (Cslib.BitString.weight x : ZMod q)) *
          ψ (PaperLib.BooleanCube.evalBitString P x)‖ ≤
      (∑ k ∈ Finset.univ.filter (fun k : ZMod q ↦ ¬ (q / p ^ (q.factorization p)) ∣ k.val),
        ‖zmodFourierCoeff ω g k‖) *
        Real.exp (-modGowersConst p q * (n : ℝ) / modGowersBase p ^ d) := by
  set qp : ℕ := p ^ (q.factorization p)
  set m : ℕ := q / qp
  set S : Finset (ZMod q) := Finset.univ.filter (fun k : ZMod q ↦ ¬ m ∣ k.val)
  have hdiff : ∀ z : ZMod q,
      g z - zmodPrimePowProj p q g z =
        ∑ k ∈ S, zmodFourierCoeff ω g k * ω ^ (k * z).val := fun z ↦ by
    have hinv := zmod_fourier_inversion hω g z
    have hproj := zmodPrimePowProj_eq_sum_fourier (p := p) hω g z
    have hsplit := Finset.sum_filter_add_sum_filter_not (s := (Finset.univ : Finset (ZMod q)))
      (p := fun k : ZMod q ↦ m ∣ k.val)
      (f := fun k : ZMod q ↦ zmodFourierCoeff ω g k * ω ^ (k * z).val)
    rw [hinv] at hsplit
    rw [hproj]
    exact (eq_sub_of_add_eq' hsplit).symm
  have hexp_eq :
      (𝔼 x : Fin n → Bool,
          (g (Cslib.BitString.weight x : ZMod q) -
            zmodPrimePowProj p q g (Cslib.BitString.weight x : ZMod q)) *
            ψ (PaperLib.BooleanCube.evalBitString P x)) =
        ∑ k ∈ S, zmodFourierCoeff ω g k *
          (𝔼 x : Fin n → Bool,
            (ω ^ k.val) ^ Cslib.BitString.weight x *
              ψ (PaperLib.BooleanCube.evalBitString P x)) := by
    have hpt : ∀ x : Fin n → Bool,
        (g (Cslib.BitString.weight x : ZMod q) -
          zmodPrimePowProj p q g (Cslib.BitString.weight x : ZMod q)) *
          ψ (PaperLib.BooleanCube.evalBitString P x) =
        ∑ k ∈ S, zmodFourierCoeff ω g k *
          ((ω ^ k.val) ^ Cslib.BitString.weight x *
            ψ (PaperLib.BooleanCube.evalBitString P x)) := fun x ↦ by
      rw [hdiff, Finset.sum_mul]
      apply Finset.sum_congr rfl; intro k _
      have hpow : ω ^ (k * (Cslib.BitString.weight x : ZMod q)).val =
          (ω ^ k.val) ^ Cslib.BitString.weight x := by
        have hmul : ((k.val * Cslib.BitString.weight x : ℕ) : ZMod q) =
            k * (Cslib.BitString.weight x : ZMod q) := by simp [Nat.cast_mul]
        rw [← hmul, pow_val_natCast_of_isPrimitiveRoot hω, pow_mul]
      rw [hpow]; ring
    simp_rw [hpt, Finset.expect_sum_comm, ← Finset.mul_expect]
  rw [hexp_eq]
  calc
    ‖∑ k ∈ S, zmodFourierCoeff ω g k *
        (𝔼 x : Fin n → Bool,
          (ω ^ k.val) ^ Cslib.BitString.weight x *
            ψ (PaperLib.BooleanCube.evalBitString P x))‖
        ≤ ∑ k ∈ S, ‖zmodFourierCoeff ω g k *
            (𝔼 x : Fin n → Bool,
              (ω ^ k.val) ^ Cslib.BitString.weight x *
                ψ (PaperLib.BooleanCube.evalBitString P x))‖ := norm_sum_le _ _
    _ ≤ ∑ k ∈ S, ‖zmodFourierCoeff ω g k‖ *
          Real.exp (-modGowersConst p q * (n : ℝ) / modGowersBase p ^ d) := by
        apply Finset.sum_le_sum; intro k hk
        rw [norm_mul]
        apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hk
        set gk : ℕ := Nat.gcd q k.val
        set qk : ℕ := q / gk
        have hgk_dvd_q : gk ∣ q := Nat.gcd_dvd_left q k.val
        have hgk_pos : 0 < gk := Nat.gcd_pos_of_pos_left k.val (NeZero.pos q)
        have hq_mul : gk * qk = q := Nat.mul_div_cancel' hgk_dvd_q
        have hqk_pos : 0 < qk := Nat.div_pos (Nat.le_of_dvd (NeZero.pos q) hgk_dvd_q) hgk_pos
        have hqk_not_pow : ∀ t : ℕ, qk ≠ p ^ t := by
          intro t ht
          have hndvd_p : ¬ p ∣ m := Nat.not_dvd_ordCompl hp (NeZero.ne q)
          have hcop_pm : Nat.Coprime (p ^ t) m :=
            (hp.coprime_iff_not_dvd.mpr hndvd_p).pow_left t
          have hm_dvd_q : m ∣ q := Nat.div_dvd_of_dvd (Nat.ordProj_dvd q p)
          rw [← hq_mul, ht, mul_comm] at hm_dvd_q
          have hm_dvd_gk : m ∣ gk := hcop_pm.symm.dvd_of_dvd_mul_left hm_dvd_q
          exact hk (hm_dvd_gk.trans (Nat.gcd_dvd_right q k.val))
        have hqk2 : 2 ≤ qk := by
          have hne1 : qk ≠ 1 := by simpa using hqk_not_pow 0
          omega
        have hωk : IsPrimitiveRoot (ω ^ k.val) qk := by
          have h1 : IsPrimitiveRoot (ω ^ gk) qk := hω.pow_of_dvd hgk_pos.ne' hgk_dvd_q
          have hcop : Nat.Coprime (k.val / gk) qk :=
            (Nat.coprime_div_gcd_div_gcd hgk_pos).symm
          have h2 : IsPrimitiveRoot ((ω ^ gk) ^ (k.val / gk)) qk :=
            h1.pow_of_coprime (k.val / gk) hcop
          rwa [← pow_mul, Nat.mul_div_cancel' (Nat.gcd_dvd_right q k.val)] at h2
        have hdecay := norm_expect_bool_modPhase_mul_addChar_eval_le hp hqk2 hqk_not_pow hωk ψ hP
        refine hdecay.trans (Real.exp_le_exp.mpr ?_)
        have hanti : modGowersConst p q ≤ modGowersConst p qk :=
          modGowersConst_anti_right hp.two_le hqk2 (Nat.div_le_self q gk)
        have hbase_pos : 0 < modGowersBase p ^ d := pow_pos (modGowersBase_pos hp.two_le) d
        exact div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right (neg_le_neg hanti) (Nat.cast_nonneg n)) hbase_pos.le
    _ = (∑ k ∈ S, ‖zmodFourierCoeff ω g k‖) *
          Real.exp (-modGowersConst p q * (n : ℝ) / modGowersBase p ^ d) := by
        rw [Finset.sum_mul]

/-- **Correlation decay for residue functions when $\gcd(p, q) = 1$**: centering $g$ by its uniform
mean over $\mathbb{Z}/q\mathbb{Z}$ decays exponentially against every degree-$d$ $\mathbb{F}_p$
polynomial phase. -/
theorem norm_expect_residueFun_sub_mean_mul_addChar_le {p q n d : ℕ} [NeZero q] {ω : ℂ}
    (hp : p.Prime) (hcop : Nat.Coprime p q) (hω : IsPrimitiveRoot ω q)
    (ψ : AddChar (ZMod p) ℂ) {P : MvPolynomial (Fin n) (ZMod p)} (hP : P.totalDegree ≤ d)
    (g : ZMod q → ℂ) :
    ‖𝔼 x : Fin n → Bool,
        (g (Cslib.BitString.weight x : ZMod q) - (q : ℂ)⁻¹ * ∑ r : ZMod q, g r) *
          ψ (PaperLib.BooleanCube.evalBitString P x)‖ ≤
      (∑ k ∈ Finset.univ.filter (fun k : ZMod q ↦ k ≠ 0), ‖zmodFourierCoeff ω g k‖) *
        Real.exp (-modGowersConst p q * (n : ℝ) / modGowersBase p ^ d) := by
  have hfac : q.factorization p = 0 :=
    Nat.factorization_eq_zero_of_not_dvd (hp.coprime_iff_not_dvd.mp hcop)
  have hbase := norm_expect_residueFun_sub_primePowProj_mul_addChar_le hp hω ψ hP g
  have hproj : ∀ z : ZMod q, zmodPrimePowProj p q g z = (q : ℂ)⁻¹ * ∑ r : ZMod q, g r :=
    zmodPrimePowProj_eq_mean_of_coprime hcop g
  simp_rw [hproj] at hbase
  have hfilt :
      Finset.univ.filter (fun k : ZMod q ↦ ¬ (q / p ^ (q.factorization p)) ∣ k.val) =
        Finset.univ.filter (fun k : ZMod q ↦ k ≠ 0) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hfac, pow_zero, Nat.div_one]
    constructor
    · intro hndvd hk0; subst hk0; exact hndvd (by simp)
    · intro hk0 hdvd
      have hlt : k.val < q := ZMod.val_lt k
      have h0 : k.val = 0 := Nat.eq_zero_of_dvd_of_lt hdvd hlt
      exact hk0 ((ZMod.val_eq_zero k).mp h0)
  rwa [hfilt] at hbase

/-- **Centered correlation decay for $\mathrm{MOD}_n^{q, r}$ against degree-$d$ $\mathbb{F}_p$
polynomials when $\gcd(p, q) = 1$**: for $r < q$,
$$
  \left|\mathbb{E}_{x \in \{0, 1\}^n}\!\left[\bigl(\mathrm{MOD}_n^{q, r}(x) - q^{-1}\bigr)\,
    \psi(P(x))\right]\right|
    \;\le\; \sqrt{q}\,\exp\!\left(-c_{p, q}\,\frac{n}{C_p^d}\right).
$$ -/
theorem norm_expect_modResFun_sub_inv_mul_addChar_le {p q r n d : ℕ}
    (hp : p.Prime) (hcop : Nat.Coprime p q) (hr : r < q)
    (ψ : AddChar (ZMod p) ℂ) {P : MvPolynomial (Fin n) (ZMod p)} (hP : P.totalDegree ≤ d) :
    ‖𝔼 x : Fin n → Bool,
        ((if PaperLib.BooleanCube.modResFun n q r x then (1 : ℂ) else 0) - (q : ℂ)⁻¹) *
          ψ (PaperLib.BooleanCube.evalBitString P x)‖ ≤
      Real.sqrt q * Real.exp (-modGowersConst p q * (n : ℝ) / modGowersBase p ^ d) := by
  have : NeZero q := ⟨by omega⟩
  set ω : ℂ := Complex.exp (2 * Real.pi * Complex.I / (q : ℂ))
  have hω : IsPrimitiveRoot ω q := Complex.isPrimitiveRoot_exp q (NeZero.ne q)
  set g : ZMod q → ℂ := fun z ↦ if z = (r : ZMod q) then 1 else 0
  have hmean : (q : ℂ)⁻¹ * ∑ z : ZMod q, g z = (q : ℂ)⁻¹ := by
    simp [g]
  have hmod : ∀ x : Fin n → Bool,
      (if PaperLib.BooleanCube.modResFun n q r x then (1 : ℂ) else 0) =
        g (Cslib.BitString.weight x : ZMod q) := fun x ↦ by
    have hiff : PaperLib.BooleanCube.modResFun n q r x = true ↔
        (Cslib.BitString.weight x : ZMod q) = (r : ZMod q) := by
      rw [PaperLib.BooleanCube.modResFun_eq_true_iff, ZMod.natCast_eq_natCast_iff',
        Nat.mod_eq_of_lt hr]
    by_cases h : PaperLib.BooleanCube.modResFun n q r x = true
    · simp [g, h, hiff.mp h]
    · have hfalse : PaperLib.BooleanCube.modResFun n q r x = false :=
        Bool.eq_false_iff.mpr h
      simp [g, hfalse, mt hiff.mpr h]
  simp_rw [hmod]
  rw [← hmean]
  refine (norm_expect_residueFun_sub_mean_mul_addChar_le hp hcop hω ψ hP g).trans ?_
  apply mul_le_mul_of_nonneg_right _ (Real.exp_nonneg _)
  have hsub :
      ∑ k ∈ Finset.univ.filter (fun k : ZMod q ↦ k ≠ 0), ‖zmodFourierCoeff ω g k‖ ≤
        ∑ k : ZMod q, ‖zmodFourierCoeff ω g k‖ :=
    Finset.sum_le_univ_sum_of_nonneg (fun k ↦ norm_nonneg _)
  refine hsub.trans (sum_norm_zmodFourierCoeff_le_sqrt_of_norm_le_one hω (fun z ↦ ?_))
  dsimp [g]; split_ifs <;> norm_num

end ResidueCorrelation

/-! ### Agreement and Signed-Correlation Bounds for Modular Residue Indicators -/

section AgreementBounds

private lemma stdAddChar_one_ne_one {p : ℕ} [NeZero p] (hp : p.Prime) :
    (ZMod.stdAddChar : AddChar (ZMod p) ℂ) 1 ≠ 1 := by
  have : Fact (1 < p) := ⟨hp.one_lt⟩
  have hval : (1 : ZMod p).val = 1 := ZMod.val_one p
  rw [ZMod.stdAddChar_apply, ZMod.toCircle_apply, hval]
  have hprim : IsPrimitiveRoot (Complex.exp (2 * Real.pi * Complex.I / (p : ℂ))) p :=
    Complex.isPrimitiveRoot_exp p hp.ne_zero
  have hne := hprim.ne_one hp.one_lt
  simpa [mul_one] using hne

private lemma sum_stdAddChar_mul_eq_ite {p : ℕ} [NeZero p] (hp : p.Prime) (a : ZMod p) :
    ∑ b : ZMod p, (ZMod.stdAddChar : AddChar (ZMod p) ℂ) (b * a) =
      if a = 0 then (p : ℂ) else 0 := by
  by_cases ha : a = 0
  · subst ha; simp [ZMod.card]
  · simp only [ha, ↓reduceIte]
    have : Fact p.Prime := ⟨hp⟩
    have hbij : ∑ b : ZMod p, (ZMod.stdAddChar : AddChar (ZMod p) ℂ) (b * a) =
        ∑ c : ZMod p, (ZMod.stdAddChar : AddChar (ZMod p) ℂ) c :=
      Equiv.sum_comp (Equiv.mulRight₀ a ha) (fun c ↦ (ZMod.stdAddChar : AddChar (ZMod p) ℂ) c)
    rw [hbij]
    have hne : (ZMod.stdAddChar : AddChar (ZMod p) ℂ) ≠ 0 := by
      intro h0
      have h1 := congrArg (fun χ : AddChar (ZMod p) ℂ ↦ χ 1) h0
      exact stdAddChar_one_ne_one hp h1
    simpa [hne] using AddChar.sum_eq_ite (ZMod.stdAddChar : AddChar (ZMod p) ℂ)

private lemma eq_indicator_eq_avg_stdAddChar {p : ℕ} [NeZero p] (hp : p.Prime) (u v : ZMod p) :
    (if u = v then (1 : ℂ) else 0) =
      (p : ℂ)⁻¹ * ∑ b : ZMod p,
        (ZMod.stdAddChar : AddChar (ZMod p) ℂ) (-b * v) *
          (ZMod.stdAddChar : AddChar (ZMod p) ℂ) (b * u) := by
  have hterm : ∀ b : ZMod p,
      (ZMod.stdAddChar : AddChar (ZMod p) ℂ) (-b * v) *
          (ZMod.stdAddChar : AddChar (ZMod p) ℂ) (b * u) =
        (ZMod.stdAddChar : AddChar (ZMod p) ℂ) (b * (u - v)) := fun b ↦ by
    rw [← AddChar.map_add_eq_mul]; congr 1; ring
  simp_rw [hterm, sum_stdAddChar_mul_eq_ite hp (u - v)]
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  by_cases huv : u = v
  · subst huv; simp [hp0]
  · have hsub : u - v ≠ 0 := sub_ne_zero.mpr huv
    simp [huv, hsub]

private lemma card_filter_mod_eq {q d : ℕ} [NeZero q] (hd : d ∣ q) (u : ZMod q) :
    #(Finset.univ.filter (fun r : ZMod q ↦ r.val % d = u.val % d)) = q / d := by
  have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd (NeZero.pos q)
  have hq_eq : d * (q / d) = q := Nat.mul_div_cancel' hd
  have hbij :
      #(Finset.univ.filter (fun r : ZMod q ↦ r.val % d = u.val % d)) =
        #(Finset.range (q / d)) := by
    refine Finset.card_bij (fun r _ ↦ r.val / d) ?_ ?_ ?_
    · intro r _
      rw [Finset.mem_range]
      have hlt : r.val < (q / d) * d := by nlinarith [ZMod.val_lt r, hq_eq]
      exact (Nat.div_lt_iff_lt_mul hd_pos).mpr hlt
    · intro r₁ hr₁ r₂ hr₂ h
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr₁ hr₂
      apply ZMod.val_injective q
      rw [← Nat.div_add_mod r₁.val d, ← Nat.div_add_mod r₂.val d, h, hr₁, hr₂]
    · intro j hj
      rw [Finset.mem_range] at hj
      have hmod_lt : u.val % d < d := Nat.mod_lt _ hd_pos
      have hlt : d * j + u.val % d < q := by
        have hmul : d * j + d ≤ q := by
          rw [← Nat.mul_succ]
          exact (Nat.mul_le_mul_left d hj).trans hq_eq.le
        omega
      refine ⟨((d * j + u.val % d : ℕ) : ZMod q), ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, ZMod.val_natCast_of_lt hlt]
        rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hmod_lt]
      · rw [ZMod.val_natCast_of_lt hlt, Nat.mul_add_div hd_pos, Nat.div_eq_of_lt hmod_lt, add_zero]
  simpa using hbij

private lemma agreeProb_residueIndicator_le_expect_proj {p q n d : ℕ} [NeZero q]
    (hp : p.Prime) {P : MvPolynomial (Fin n) (ZMod p)} (hP : P.totalDegree ≤ d)
    (A : Finset (ZMod q)) :
    let qp : ℕ := p ^ (q.factorization p)
    let m : ℕ := q / qp
    let t : ZMod q → ℕ := fun u ↦
      #(Finset.univ.filter (fun r : ZMod q ↦ r.val % qp = u.val % qp ∧ r ∈ A))
    (𝔼 x : Fin n → Bool,
        if PaperLib.BooleanCube.evalBitString P x =
            Cslib.BitString.bitVal (ZMod p) (decide ((Cslib.BitString.weight x : ZMod q) ∈ A))
          then (1 : ℝ) else 0) ≤
      (𝔼 x : Fin n → Bool,
        max ((t (Cslib.BitString.weight x : ZMod q) : ℝ) / m)
          (1 - (t (Cslib.BitString.weight x : ZMod q) : ℝ) / m)) +
        Real.sqrt q * Real.exp (-modGowersConst p q * (n : ℝ) / modGowersBase p ^ d) := by
  intro qp m t
  have : NeZero p := ⟨hp.ne_zero⟩
  have hqp_dvd : qp ∣ q := Nat.ordProj_dvd q p
  have hqp_pos : 0 < qp := Nat.pos_of_dvd_of_pos hqp_dvd (NeZero.pos q)
  have hm_pos : 0 < m := Nat.div_pos (Nat.le_of_dvd (NeZero.pos q) hqp_dvd) hqp_pos
  set ω : ℂ := Complex.exp (2 * Real.pi * Complex.I / (q : ℂ))
  have hω : IsPrimitiveRoot ω q := Complex.isPrimitiveRoot_exp q (NeZero.ne q)
  set ψ : AddChar (ZMod p) ℂ := ZMod.stdAddChar
  set gb : ZMod p → ZMod q → ℂ := fun b z ↦
    ψ (-b * Cslib.BitString.bitVal (ZMod p) (decide (z ∈ A)))
  set mainC : ℂ := 𝔼 x : Fin n → Bool,
    (p : ℂ)⁻¹ * ∑ b : ZMod p,
      zmodPrimePowProj p q (gb b) (Cslib.BitString.weight x : ZMod q) *
        ψ (b * PaperLib.BooleanCube.evalBitString P x)
  set errC : ℂ := 𝔼 x : Fin n → Bool,
    (p : ℂ)⁻¹ * ∑ b : ZMod p,
      (gb b (Cslib.BitString.weight x : ZMod q) -
        zmodPrimePowProj p q (gb b) (Cslib.BitString.weight x : ZMod q)) *
        ψ (b * PaperLib.BooleanCube.evalBitString P x)
  set lhsR : ℝ := 𝔼 x : Fin n → Bool,
    if PaperLib.BooleanCube.evalBitString P x =
        Cslib.BitString.bitVal (ZMod p) (decide ((Cslib.BitString.weight x : ZMod q) ∈ A))
      then (1 : ℝ) else 0
  have hlhs_eq : (lhsR : ℂ) = mainC + errC := by
    have hlhs_cast : (lhsR : ℂ) =
        𝔼 x : Fin n → Bool,
          (if PaperLib.BooleanCube.evalBitString P x =
              Cslib.BitString.bitVal (ZMod p) (decide ((Cslib.BitString.weight x : ZMod q) ∈ A))
            then (1 : ℂ) else 0) := by
      dsimp [lhsR]
      simp only [Finset.expect_eq_sum_div_card, Complex.ofReal_div, Complex.ofReal_sum,
        Complex.ofReal_natCast]
      congr 1; apply Finset.sum_congr rfl; intro x _
      split_ifs <;> simp
    rw [hlhs_cast, ← Finset.expect_add_distrib]
    apply Finset.expect_congr rfl; intro x _
    rw [eq_indicator_eq_avg_stdAddChar hp]
    rw [← mul_add, ← Finset.sum_add_distrib]
    congr 1; apply Finset.sum_congr rfl; intro b _
    dsimp [gb, ψ]; ring
  have hmain_pt : ∀ x : Fin n → Bool,
      ((p : ℂ)⁻¹ * ∑ b : ZMod p,
          zmodPrimePowProj p q (gb b) (Cslib.BitString.weight x : ZMod q) *
            ψ (b * PaperLib.BooleanCube.evalBitString P x)) =
        (((m : ℝ)⁻¹ *
          ∑ r ∈ Finset.univ.filter (fun r : ZMod q ↦
              r.val % qp = (Cslib.BitString.weight x : ZMod q).val % qp),
            (if PaperLib.BooleanCube.evalBitString P x =
                Cslib.BitString.bitVal (ZMod p) (decide (r ∈ A))
              then (1 : ℝ) else 0) : ℝ) : ℂ) := fun x ↦ by
    set u : ZMod q := (Cslib.BitString.weight x : ZMod q)
    set F : Finset (ZMod q) := Finset.univ.filter (fun r : ZMod q ↦ r.val % qp = u.val % qp)
    push_cast
    have hrew : ∀ b : ZMod p,
        zmodPrimePowProj p q (gb b) u * ψ (b * PaperLib.BooleanCube.evalBitString P x) =
          (m : ℂ)⁻¹ * ∑ r ∈ F, gb b r * ψ (b * PaperLib.BooleanCube.evalBitString P x) := by
      intro b
      rw [zmodPrimePowProj_def]
      change ((m : ℂ)⁻¹ * ∑ r ∈ F, gb b r) * ψ (b * PaperLib.BooleanCube.evalBitString P x) = _
      rw [mul_assoc, Finset.sum_mul]
    simp_rw [hrew, ← Finset.mul_sum]
    rw [show (p : ℂ)⁻¹ * ((m : ℂ)⁻¹ * ∑ b : ZMod p, ∑ r ∈ F,
          gb b r * ψ (b * PaperLib.BooleanCube.evalBitString P x)) =
        (m : ℂ)⁻¹ * ∑ r ∈ F, ((p : ℂ)⁻¹ * ∑ b : ZMod p,
          gb b r * ψ (b * PaperLib.BooleanCube.evalBitString P x)) by
      rw [Finset.sum_comm, ← Finset.mul_sum]; ring]
    congr 1; apply Finset.sum_congr rfl; intro r _
    rw [← eq_indicator_eq_avg_stdAddChar hp (PaperLib.BooleanCube.evalBitString P x)
      (Cslib.BitString.bitVal (ZMod p) (decide (r ∈ A)))]
    split_ifs <;> simp
  have hmain_re : mainC.re ≤
      𝔼 x : Fin n → Bool,
        max ((t (Cslib.BitString.weight x : ZMod q) : ℝ) / m)
          (1 - (t (Cslib.BitString.weight x : ZMod q) : ℝ) / m) := by
    have hmain_cast : mainC =
        ((𝔼 x : Fin n → Bool,
            (m : ℝ)⁻¹ *
              ∑ r ∈ Finset.univ.filter (fun r : ZMod q ↦
                  r.val % qp = (Cslib.BitString.weight x : ZMod q).val % qp),
                (if PaperLib.BooleanCube.evalBitString P x =
                    Cslib.BitString.bitVal (ZMod p) (decide (r ∈ A))
                  then (1 : ℝ) else 0) : ℝ) : ℂ) := by
      dsimp [mainC]
      simp_rw [hmain_pt]
      simp only [Finset.expect_eq_sum_div_card, Complex.ofReal_div, Complex.ofReal_sum,
        Complex.ofReal_natCast]
    rw [hmain_cast, Complex.ofReal_re]
    apply Finset.expect_le_expect; intro x _
    set u : ZMod q := (Cslib.BitString.weight x : ZMod q)
    set F : Finset (ZMod q) := Finset.univ.filter (fun r : ZMod q ↦ r.val % qp = u.val % qp)
    have hF_card : #F = m := card_filter_mod_eq hqp_dvd u
    have h01 : (0 : ZMod p) ≠ (1 : ZMod p) := by
      have : Fact p.Prime := ⟨hp⟩
      exact zero_ne_one
    have htu_le : t u ≤ m := by
      rw [← hF_card]
      exact Finset.card_le_card (fun r hr ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
        simp [F, hr.1])
    have hm_posR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
    have hmax_nonneg : 0 ≤ max ((t u : ℝ) / m) (1 - (t u : ℝ) / m) :=
      le_max_of_le_left (div_nonneg (Nat.cast_nonneg _) hm_posR.le)
    by_cases hP1 : PaperLib.BooleanCube.evalBitString P x = 1
    · have hsum :
          ∑ r ∈ F, (if PaperLib.BooleanCube.evalBitString P x =
              Cslib.BitString.bitVal (ZMod p) (decide (r ∈ A))
            then (1 : ℝ) else 0) = (t u : ℝ) := by
        rw [hP1]
        have hcond : ∀ r ∈ F,
            (if (1 : ZMod p) = Cslib.BitString.bitVal (ZMod p) (decide (r ∈ A))
              then (1 : ℝ) else 0) = if r ∈ A then (1 : ℝ) else 0 := fun r _ ↦ by
          by_cases hrA : r ∈ A <;> simp [hrA, Cslib.BitString.bitVal, h01.symm]
        rw [Finset.sum_congr rfl hcond, Finset.sum_boole]
        congr 2; ext r
        simp [F, Finset.mem_filter]
      rw [hsum, inv_mul_eq_div]
      exact le_max_left _ _
    · by_cases hP0 : PaperLib.BooleanCube.evalBitString P x = 0
      · have hsum :
            ∑ r ∈ F, (if PaperLib.BooleanCube.evalBitString P x =
                Cslib.BitString.bitVal (ZMod p) (decide (r ∈ A)) then (1 : ℝ) else 0) =
              ((m : ℝ) - (t u : ℝ)) := by
          rw [hP0]
          have hcond : ∀ r ∈ F,
              (if (0 : ZMod p) = Cslib.BitString.bitVal (ZMod p) (decide (r ∈ A))
                then (1 : ℝ) else 0) = (1 : ℝ) - if r ∈ A then (1 : ℝ) else 0 := fun r _ ↦ by
            by_cases hrA : r ∈ A <;> simp [hrA, Cslib.BitString.bitVal, h01]
          rw [Finset.sum_congr rfl hcond, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
            mul_one, hF_card, Finset.sum_boole]
          congr 3; ext r
          simp [F, Finset.mem_filter]
        rw [hsum, mul_sub, inv_mul_cancel₀ hm_posR.ne', inv_mul_eq_div]
        exact le_max_right _ _
      · have hsum :
            ∑ r ∈ F, (if PaperLib.BooleanCube.evalBitString P x =
                Cslib.BitString.bitVal (ZMod p) (decide (r ∈ A)) then (1 : ℝ) else 0) = 0 := by
          apply Finset.sum_eq_zero; intro r _
          by_cases hrA : r ∈ A <;> simp [hrA, Cslib.BitString.bitVal, hP1, hP0]
        rw [hsum, mul_zero]
        exact hmax_nonneg
  have herr_norm : ‖errC‖ ≤
      Real.sqrt q * Real.exp (-modGowersConst p q * (n : ℝ) / modGowersBase p ^ d) := by
    have herr_eq : errC =
        (p : ℂ)⁻¹ * ∑ b : ZMod p,
          𝔼 x : Fin n → Bool,
            (gb b (Cslib.BitString.weight x : ZMod q) -
              zmodPrimePowProj p q (gb b) (Cslib.BitString.weight x : ZMod q)) *
              ψ (PaperLib.BooleanCube.evalBitString (MvPolynomial.C b * P) x) := by
      dsimp [errC]
      rw [← Finset.mul_expect, Finset.expect_sum_comm]
      congr 1; apply Finset.sum_congr rfl; intro b _
      apply Finset.expect_congr rfl; intro x _
      simp [PaperLib.BooleanCube.evalBitString_mul, PaperLib.BooleanCube.evalBitString_C]
    rw [herr_eq, norm_mul, norm_inv, Complex.norm_natCast]
    have hsum_le :
        ‖∑ b : ZMod p,
            𝔼 x : Fin n → Bool,
              (gb b (Cslib.BitString.weight x : ZMod q) -
                zmodPrimePowProj p q (gb b) (Cslib.BitString.weight x : ZMod q)) *
                ψ (PaperLib.BooleanCube.evalBitString (MvPolynomial.C b * P) x)‖ ≤
          (p : ℝ) * (Real.sqrt q *
            Real.exp (-modGowersConst p q * (n : ℝ) / modGowersBase p ^ d)) := by
      refine (norm_sum_le _ _).trans ?_
      calc
        ∑ b : ZMod p,
            ‖𝔼 x : Fin n → Bool,
              (gb b (Cslib.BitString.weight x : ZMod q) -
                zmodPrimePowProj p q (gb b) (Cslib.BitString.weight x : ZMod q)) *
                ψ (PaperLib.BooleanCube.evalBitString (MvPolynomial.C b * P) x)‖
            ≤ ∑ _b : ZMod p,
                Real.sqrt q *
                  Real.exp (-modGowersConst p q * (n : ℝ) / modGowersBase p ^ d) := by
              apply Finset.sum_le_sum; intro b _
              have hdeg : (MvPolynomial.C b * P).totalDegree ≤ d := by
                refine (MvPolynomial.totalDegree_mul _ _).trans ?_
                simpa [MvPolynomial.totalDegree_C] using hP
              refine (norm_expect_residueFun_sub_primePowProj_mul_addChar_le
                hp hω ψ hdeg (gb b)).trans ?_
              apply mul_le_mul_of_nonneg_right _ (Real.exp_nonneg _)
              have hsub :
                  ∑ k ∈ Finset.univ.filter (fun k : ZMod q ↦ ¬ m ∣ k.val),
                      ‖zmodFourierCoeff ω (gb b) k‖ ≤
                    ∑ k : ZMod q, ‖zmodFourierCoeff ω (gb b) k‖ :=
                Finset.sum_le_univ_sum_of_nonneg (fun k ↦ norm_nonneg _)
              refine hsub.trans (sum_norm_zmodFourierCoeff_le_sqrt_of_norm_le_one hω (fun z ↦ ?_))
              dsimp [gb]
              rw [norm_addChar_eq_one]
        _ = (p : ℝ) * (Real.sqrt q *
              Real.exp (-modGowersConst p q * (n : ℝ) / modGowersBase p ^ d)) := by
            simp [ZMod.card]
    have hp0 : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
    calc
      (p : ℝ)⁻¹ * ‖∑ b : ZMod p,
          𝔼 x : Fin n → Bool,
            (gb b (Cslib.BitString.weight x : ZMod q) -
              zmodPrimePowProj p q (gb b) (Cslib.BitString.weight x : ZMod q)) *
              ψ (PaperLib.BooleanCube.evalBitString (MvPolynomial.C b * P) x)‖
          ≤ (p : ℝ)⁻¹ * ((p : ℝ) * (Real.sqrt q *
              Real.exp (-modGowersConst p q * (n : ℝ) / modGowersBase p ^ d))) :=
            mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hp0.le)
      _ = Real.sqrt q * Real.exp (-modGowersConst p q * (n : ℝ) / modGowersBase p ^ d) := by
          field_simp [hp0.ne']
  have hlhs_re : lhsR = mainC.re + errC.re := by
    have := congrArg Complex.re hlhs_eq
    simpa using this
  linarith [Complex.re_le_norm errC]

/-- **Agreement bound for residue indicators when $\gcd(p, q) = 1$**: for a prime $p$, modulus
$q \ge 2$ coprime to $p$, polynomial $P \in (\mathbb{Z}/p\mathbb{Z})[X_1, \dots, X_n]$ of total
degree at most $d$, and $A \subseteq \mathbb{Z}/q\mathbb{Z}$,
$$
  \mathbb{P}_{x \in \{0, 1\}^n}\!\left[P(x) = \mathbf{1}_A(x)\right]
    \;\le\; \max\!\left(\frac{|A|}{q},\; 1 - \frac{|A|}{q}\right)
      + \sqrt{q}\,\exp\!\left(-c_{p, q}\,\frac{n}{C_p^d}\right).
$$ -/
theorem agreeProb_residueIndicator_le_of_coprime {p q n d : ℕ}
    (hp : p.Prime) (hq : 2 ≤ q) (hcop : Nat.Coprime p q)
    {P : MvPolynomial (Fin n) (ZMod p)} (hP : P.totalDegree ≤ d) (A : Finset (ZMod q)) :
    (𝔼 x : Fin n → Bool,
        if PaperLib.BooleanCube.evalBitString P x =
            Cslib.BitString.bitVal (ZMod p) (decide ((Cslib.BitString.weight x : ZMod q) ∈ A))
          then (1 : ℝ) else 0) ≤
      max ((#A : ℝ) / q) (1 - (#A : ℝ) / q) +
        Real.sqrt q * Real.exp (-modGowersConst p q * (n : ℝ) / modGowersBase p ^ d) := by
  have : NeZero q := ⟨by omega⟩
  have hfac : q.factorization p = 0 :=
    Nat.factorization_eq_zero_of_not_dvd (hp.coprime_iff_not_dvd.mp hcop)
  have hcore := agreeProb_residueIndicator_le_expect_proj hp hP A
  dsimp only at hcore
  have hconst : ∀ u : ZMod q,
      #(Finset.univ.filter (fun r : ZMod q ↦
        r.val % (p ^ (q.factorization p)) = u.val % (p ^ (q.factorization p)) ∧ r ∈ A)) = #A := by
    intro u
    simp only [hfac, pow_zero, Nat.mod_one, true_and]
    congr 1; ext r; simp
  simp_rw [hconst] at hcore
  simp only [hfac, pow_zero, Nat.div_one, Finset.expect_const Finset.univ_nonempty] at hcore
  exact hcore

/-- **Signed correlation bound for residue indicators when $\gcd(p, q) = 1$**: using the
$\{\pm 1\}$-valued sign `Cslib.BitString.signVal` ($\mathrm{false} \mapsto 1$,
$\mathrm{true} \mapsto -1$), whose uniform mean over $\mathbb{Z}/q\mathbb{Z}$ is
$1 - 2|A|/q$,
$$
  \left|\mathbb{E}_{x \in \{0, 1\}^n}\!\left[\bigl(s_A(x) -
    (1 - 2|A|/q)\bigr)\,\psi(P(x))\right]\right|
    \;\le\; \sqrt{q}\,\exp\!\left(-c_{p, q}\,\frac{n}{C_p^d}\right).
$$ -/
theorem abs_signedCorr_residueIndicator_sub_mean_le {p q n d : ℕ}
    (hp : p.Prime) (hq : 2 ≤ q) (hcop : Nat.Coprime p q)
    (ψ : AddChar (ZMod p) ℂ) {P : MvPolynomial (Fin n) (ZMod p)} (hP : P.totalDegree ≤ d)
    (A : Finset (ZMod q)) :
    ‖𝔼 x : Fin n → Bool,
        ((Cslib.BitString.signVal (decide ((Cslib.BitString.weight x : ZMod q) ∈ A)) -
          (1 - 2 * (#A : ℝ) / q) : ℝ) : ℂ) *
          ψ (PaperLib.BooleanCube.evalBitString P x)‖ ≤
      Real.sqrt q * Real.exp (-modGowersConst p q * (n : ℝ) / modGowersBase p ^ d) := by
  have : NeZero q := ⟨by omega⟩
  set ω : ℂ := Complex.exp (2 * Real.pi * Complex.I / (q : ℂ))
  have hω : IsPrimitiveRoot ω q := Complex.isPrimitiveRoot_exp q (NeZero.ne q)
  set g : ZMod q → ℂ := fun z ↦ ((Cslib.BitString.signVal (decide (z ∈ A)) : ℝ) : ℂ)
  have hmean : (q : ℂ)⁻¹ * ∑ z : ZMod q, g z = ((1 - 2 * (#A : ℝ) / q : ℝ) : ℂ) := by
    have hsum : ∑ z : ZMod q, g z = (q : ℂ) - 2 * (#A : ℂ) := by
      have hterm : ∀ z : ZMod q, g z = (1 : ℂ) - 2 * (if z ∈ A then (1 : ℂ) else 0) := fun z ↦ by
        dsimp [g]
        by_cases hz : z ∈ A
        · simp [hz, Cslib.BitString.signVal]; ring
        · simp [hz, Cslib.BitString.signVal]
      simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum]
      simp [ZMod.card]
    rw [hsum]
    have hq0 : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
    push_cast
    field_simp [hq0]
  have hpt : ∀ x : Fin n → Bool,
      ((Cslib.BitString.signVal (decide ((Cslib.BitString.weight x : ZMod q) ∈ A)) -
          (1 - 2 * (#A : ℝ) / q) : ℝ) : ℂ) =
        g (Cslib.BitString.weight x : ZMod q) - (q : ℂ)⁻¹ * ∑ z : ZMod q, g z := fun x ↦ by
    rw [hmean]; push_cast; rfl
  simp_rw [hpt]
  refine (norm_expect_residueFun_sub_mean_mul_addChar_le hp hcop hω ψ hP g).trans ?_
  apply mul_le_mul_of_nonneg_right _ (Real.exp_nonneg _)
  have hsub :
      ∑ k ∈ Finset.univ.filter (fun k : ZMod q ↦ k ≠ 0), ‖zmodFourierCoeff ω g k‖ ≤
        ∑ k : ZMod q, ‖zmodFourierCoeff ω g k‖ :=
    Finset.sum_le_univ_sum_of_nonneg (fun k ↦ norm_nonneg _)
  refine hsub.trans (sum_norm_zmodFourierCoeff_le_sqrt_of_norm_le_one hω (fun z ↦ ?_))
  dsimp [g]
  rw [Complex.norm_real, Real.norm_eq_abs, Cslib.BitString.abs_signVal]

/-- **General agreement bound for non-$q_p$-invariant residue indicators**: for a prime $p$,
$q \ge 2$, a polynomial $P \in (\mathbb{Z}/p\mathbb{Z})[X_1, \dots, X_n]$ of total degree at most
$d$, and any subset $A \subseteq \mathbb{Z}/q\mathbb{Z}$ that is not invariant under translation by
$q_p = p^{v_p(q)}$,
$$
  \mathbb{P}_{x \in \{0, 1\}^n}\!\left[P(x) = \mathbf{1}_A(x)\right]
    \;\le\; 1 - \frac{1}{q} + (\sqrt{q} + 1)\,\exp\!\left(-c_{p, q}\,\frac{n}{C_p^d}\right).
$$ -/
theorem agreeProb_residueIndicator_le {p q n d : ℕ}
    (hp : p.Prime) (hq : 2 ≤ q)
    {P : MvPolynomial (Fin n) (ZMod p)} (hP : P.totalDegree ≤ d) (A : Finset (ZMod q))
    (hA : ∃ z : ZMod q,
      decide (z ∈ A) ≠ decide (z + ((p ^ (q.factorization p) : ℕ) : ZMod q) ∈ A)) :
    (𝔼 x : Fin n → Bool,
        if PaperLib.BooleanCube.evalBitString P x =
            Cslib.BitString.bitVal (ZMod p) (decide ((Cslib.BitString.weight x : ZMod q) ∈ A))
          then (1 : ℝ) else 0) ≤
      1 - (q : ℝ)⁻¹ +
        (Real.sqrt q + 1) * Real.exp (-modGowersConst p q * (n : ℝ) / modGowersBase p ^ d) := by
  have : NeZero q := ⟨by omega⟩
  set qp : ℕ := p ^ (q.factorization p)
  set m : ℕ := q / qp
  set t : ZMod q → ℕ := fun u ↦
    #(Finset.univ.filter (fun r : ZMod q ↦ r.val % qp = u.val % qp ∧ r ∈ A))
  have hqp_dvd : qp ∣ q := Nat.ordProj_dvd q p
  have hqp_pos : 0 < qp := Nat.pos_of_dvd_of_pos hqp_dvd (NeZero.pos q)
  have hq_eq : qp * m = q := Nat.mul_div_cancel' hqp_dvd
  have hm_pos : 0 < m := Nat.div_pos (Nat.le_of_dvd (NeZero.pos q) hqp_dvd) hqp_pos
  have hm_posR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
  rcases hA with ⟨z₀, hz₀⟩
  have hshift_mod : (z₀ + (qp : ZMod q)).val % qp = z₀.val % qp := by
    have hadd : (z₀ + (qp : ZMod q)).val = (z₀.val + qp) % q := by
      have hcast : ((z₀.val + qp : ℕ) : ZMod q) = z₀ + (qp : ZMod q) := by simp [Nat.cast_add]
      rw [← hcast, ZMod.val_natCast]
    rw [hadd, Nat.mod_mod_of_dvd _ hqp_dvd, Nat.add_mod_right]
  have hF0_card : #(Finset.univ.filter (fun r : ZMod q ↦ r.val % qp = z₀.val % qp)) = m :=
    card_filter_mod_eq hqp_dvd z₀
  have htz₀_pos : 1 ≤ t z₀ := by
    by_cases h1 : z₀ ∈ A
    · exact Finset.card_pos.mpr ⟨z₀, by simp [h1]⟩
    · have h2 : z₀ + (qp : ZMod q) ∈ A := by
        by_contra h2; exact hz₀ (by simp [h1, h2])
      exact Finset.card_pos.mpr ⟨z₀ + (qp : ZMod q), by simp [hshift_mod, h2]⟩
  have htz₀_lt : t z₀ ≤ m - 1 := by
    have hlt : t z₀ < m := by
      rw [← hF0_card]
      apply Finset.card_lt_card
      rw [Finset.ssubset_iff_of_subset]
      · by_cases h1 : z₀ ∈ A
        · have h2 : z₀ + (qp : ZMod q) ∉ A := by
            intro h2; exact hz₀ (by simp [h1, h2])
          exact ⟨z₀ + (qp : ZMod q), by simp [hshift_mod], by simp [h2]⟩
        · exact ⟨z₀, by simp, by simp [h1]⟩
      · intro r hr; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢; exact hr.1
    omega
  have hpt_le : ∀ x : Fin n → Bool,
      max ((t (Cslib.BitString.weight x : ZMod q) : ℝ) / m)
        (1 - (t (Cslib.BitString.weight x : ZMod q) : ℝ) / m) ≤
      1 - (m : ℝ)⁻¹ * (if Cslib.BitString.weight x % qp = z₀.val % qp then (1 : ℝ) else 0) := by
    intro x
    set u : ZMod q := (Cslib.BitString.weight x : ZMod q)
    have hu_mod : u.val % qp = Cslib.BitString.weight x % qp := by
      dsimp [u]; rw [ZMod.val_natCast, Nat.mod_mod_of_dvd _ hqp_dvd]
    by_cases hhit : Cslib.BitString.weight x % qp = z₀.val % qp
    · simp only [hhit, ↓reduceIte, mul_one]
      have htu_eq : t u = t z₀ := by
        dsimp [t]; congr 1; ext r; simp [hu_mod, hhit]
      rw [htu_eq]
      have h1 : (t z₀ : ℝ) / m ≤ 1 - (m : ℝ)⁻¹ := by
        have hle : (t z₀ : ℝ) ≤ (m : ℝ) - 1 := by
          have : t z₀ + 1 ≤ m := by omega
          exact_mod_cast (by omega : (t z₀ : ℤ) ≤ (m : ℤ) - 1)
        calc
          (t z₀ : ℝ) / m ≤ ((m : ℝ) - 1) / m := div_le_div_of_nonneg_right hle hm_posR.le
          _ = 1 - (m : ℝ)⁻¹ := by field_simp [hm_posR.ne']
      have h2 : 1 - (t z₀ : ℝ) / m ≤ 1 - (m : ℝ)⁻¹ := by
        have hge : (1 : ℝ) ≤ (t z₀ : ℝ) := by exact_mod_cast htz₀_pos
        have hdiv : (m : ℝ)⁻¹ ≤ (t z₀ : ℝ) / m := by
          rw [inv_eq_one_div]; exact div_le_div_of_nonneg_right hge hm_posR.le
        linarith
      exact max_le h1 h2
    · simp only [hhit, ↓reduceIte, mul_zero, sub_zero]
      have htu_le : t u ≤ m := by
        have hcard : #(Finset.univ.filter (fun r : ZMod q ↦ r.val % qp = u.val % qp)) = m :=
          card_filter_mod_eq hqp_dvd u
        rw [← hcard]
        exact Finset.card_le_card (fun r hr ↦ by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢; exact hr.1)
      have h1 : (t u : ℝ) / m ≤ 1 := (div_le_one hm_posR).mpr (Nat.cast_le.mpr htu_le)
      have h2 : 1 - (t u : ℝ) / m ≤ 1 := by
        linarith [div_nonneg (Nat.cast_nonneg (t u)) hm_posR.le]
      exact max_le h1 h2
  have hexp_le :
      (𝔼 x : Fin n → Bool,
          max ((t (Cslib.BitString.weight x : ZMod q) : ℝ) / m)
            (1 - (t (Cslib.BitString.weight x : ZMod q) : ℝ) / m)) ≤
        1 - (q : ℝ)⁻¹ +
          Real.exp (-modGowersConst p q * (n : ℝ) / modGowersBase p ^ d) := by
    have hstep1 := Finset.expect_le_expect (s := Finset.univ) (fun x _ ↦ hpt_le x)
    have hrew :
        (𝔼 x : Fin n → Bool,
            (1 - (m : ℝ)⁻¹ *
              (if Cslib.BitString.weight x % qp = z₀.val % qp then (1 : ℝ) else 0))) =
          1 - (m : ℝ)⁻¹ *
            (𝔼 x : Fin n → Bool,
              if Cslib.BitString.weight x % qp = z₀.val % qp then (1 : ℝ) else 0) := by
      rw [Finset.expect_sub_distrib, Finset.expect_const (Finset.univ_nonempty),
        ← Finset.mul_expect]
    rw [hrew] at hstep1
    refine hstep1.trans ?_
    have hmqp : (m : ℝ)⁻¹ * (qp : ℝ)⁻¹ = (q : ℝ)⁻¹ := by
      rw [← mul_inv, show (m : ℝ) * (qp : ℝ) = (q : ℝ) by exact_mod_cast (mul_comm m qp ▸ hq_eq)]
    by_cases hqp1 : qp = 1
    · have heq1 :
          (𝔼 x : Fin n → Bool,
              if Cslib.BitString.weight x % qp = z₀.val % qp then (1 : ℝ) else 0) = 1 := by
        simp only [hqp1, Nat.mod_one, ↓reduceIte, Finset.expect_const Finset.univ_nonempty]
      rw [heq1, mul_one]
      have hm_eq_q : (m : ℝ) = (q : ℝ) := by
        have : m = q := by rw [← hq_eq, hqp1, one_mul]
        exact_mod_cast this
      rw [hm_eq_q]
      linarith [Real.exp_nonneg (-modGowersConst p q * (n : ℝ) / modGowersBase p ^ d)]
    · have hqp2 : 2 ≤ qp := by omega
      have hequi := abs_expect_weight_mod_sub_inv_le_cos_pow (ι := Fin n) hqp2 z₀.val
      rw [Fintype.card_fin] at hequi
      have hE_ge :
          (qp : ℝ)⁻¹ - Real.cos (Real.pi / qp) ^ n ≤
            𝔼 x : Fin n → Bool,
              if Cslib.BitString.weight x % qp = z₀.val % qp then (1 : ℝ) else 0 := by
        linarith [(abs_le.mp hequi).1]
      have hcos_nonneg : 0 ≤ Real.cos (Real.pi / qp) := by
        apply Real.cos_nonneg_of_mem_Icc
        constructor
        · have : 0 ≤ Real.pi / qp := div_nonneg Real.pi_pos.le (Nat.cast_nonneg qp)
          linarith [Real.pi_pos]
        · exact div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) (by exact_mod_cast hqp2)
      have hcos_pow_le :
          Real.cos (Real.pi / qp) ^ n ≤
            Real.exp (-modGowersConst p q * (n : ℝ) / modGowersBase p ^ d) := by
        have hstep : Real.cos (Real.pi / qp) ≤ Real.exp (-(1 - Real.cos (Real.pi / qp))) := by
          rw [show -(1 - Real.cos (Real.pi / qp)) = Real.cos (Real.pi / qp) - 1 by ring]
          linarith [Real.add_one_le_exp (Real.cos (Real.pi / qp) - 1)]
        have hpow : Real.cos (Real.pi / qp) ^ n ≤
            Real.exp (-(1 - Real.cos (Real.pi / qp)) * (n : ℝ)) := by
          calc
            Real.cos (Real.pi / qp) ^ n
                ≤ Real.exp (-(1 - Real.cos (Real.pi / qp))) ^ n :=
                  pow_le_pow_left₀ hcos_nonneg hstep n
            _ = Real.exp ((n : ℝ) * -(1 - Real.cos (Real.pi / qp))) := by
                  rw [← Real.exp_nat_mul]
            _ = Real.exp (-(1 - Real.cos (Real.pi / qp)) * (n : ℝ)) := by ring_nf
        refine hpow.trans (Real.exp_le_exp.mpr ?_)
        have hqp_le_q : qp ≤ q := Nat.le_of_dvd (NeZero.pos q) hqp_dvd
        have hcos_mono : Real.cos (Real.pi / qp) ≤ Real.cos (Real.pi / q) := by
          apply Real.strictAntiOn_cos.antitoneOn
          · exact ⟨div_nonneg Real.pi_pos.le (Nat.cast_nonneg q),
              div_le_self Real.pi_pos.le (by exact_mod_cast (by omega : 1 ≤ q))⟩
          · exact ⟨div_nonneg Real.pi_pos.le (Nat.cast_nonneg qp),
              div_le_self Real.pi_pos.le (by exact_mod_cast (by omega : 1 ≤ qp))⟩
          · exact div_le_div_of_nonneg_left Real.pi_pos.le (Nat.cast_pos.mpr hqp_pos)
              (Nat.cast_le.mpr hqp_le_q)
        have hconst_le : modGowersConst p q ≤ 1 - Real.cos (Real.pi / qp) :=
          (modGowersConst_le_one_sub_cos_pi_div hp.two_le hq).trans (by linarith)
        have hbase_ge : 1 ≤ modGowersBase p ^ d :=
          one_le_pow₀ (one_le_modGowersBase hp.two_le)
        have hdiv_le : modGowersConst p q / modGowersBase p ^ d ≤ modGowersConst p q :=
          div_le_self (modGowersConst_pos hp.two_le hq).le hbase_ge
        have hrate : modGowersConst p q / modGowersBase p ^ d ≤ 1 - Real.cos (Real.pi / qp) :=
          hdiv_le.trans hconst_le
        have hmul_le := mul_le_mul_of_nonneg_right hrate (Nat.cast_nonneg n)
        have hrew_rhs : -modGowersConst p q * (n : ℝ) / modGowersBase p ^ d =
            -(modGowersConst p q / modGowersBase p ^ d * (n : ℝ)) := by ring
        linarith
      have hminv_le : (m : ℝ)⁻¹ ≤ 1 :=
        inv_le_one_of_one_le₀ (by exact_mod_cast hm_pos)
      have hmul_cos : (m : ℝ)⁻¹ * Real.cos (Real.pi / qp) ^ n ≤ Real.cos (Real.pi / qp) ^ n :=
        mul_le_of_le_one_left (pow_nonneg hcos_nonneg n) hminv_le
      have h1 :
          1 - (m : ℝ)⁻¹ *
              (𝔼 x : Fin n → Bool,
                if Cslib.BitString.weight x % qp = z₀.val % qp then (1 : ℝ) else 0) ≤
            1 - (m : ℝ)⁻¹ * ((qp : ℝ)⁻¹ - Real.cos (Real.pi / qp) ^ n) := by
        nlinarith [inv_nonneg.mpr hm_posR.le]
      linarith
  have hcore := agreeProb_residueIndicator_le_expect_proj hp hP A
  linarith

/-- **Agreement bound for $\mathrm{MOD}_n^{q, r}$ against degree-$d$ $\mathbb{F}_p$ polynomials**:
for a prime $p$, $q \ge 2$ not a power of $p$, $r < q$, and a polynomial
$P \in (\mathbb{Z}/p\mathbb{Z})[X_1, \dots, X_n]$ of total degree at most $d$,
$$
  \mathbb{P}_{x \in \{0, 1\}^n}\!\left[P(x) = \mathrm{MOD}_n^{q, r}(x)\right]
    \;\le\; 1 - \frac{1}{q} + (\sqrt{q} + 1)\,\exp\!\left(-c_{p, q}\,\frac{n}{C_p^d}\right).
$$ -/
theorem agreeProb_modResFun_le {p q r n d : ℕ}
    (hp : p.Prime) (hq : 2 ≤ q) (hq_not_pow : ∀ k : ℕ, q ≠ p ^ k) (hr : r < q)
    {P : MvPolynomial (Fin n) (ZMod p)} (hP : P.totalDegree ≤ d) :
    (𝔼 x : Fin n → Bool,
        if PaperLib.BooleanCube.evalBitString P x =
            Cslib.BitString.bitVal (ZMod p) (PaperLib.BooleanCube.modResFun n q r x)
          then (1 : ℝ) else 0) ≤
      1 - (q : ℝ)⁻¹ +
        (Real.sqrt q + 1) * Real.exp (-modGowersConst p q * (n : ℝ) / modGowersBase p ^ d) := by
  have : NeZero q := ⟨by omega⟩
  set A : Finset (ZMod q) := {(r : ZMod q)}
  have hA : ∃ z : ZMod q,
      decide (z ∈ A) ≠ decide (z + ((p ^ (q.factorization p) : ℕ) : ZMod q) ∈ A) := by
    refine ⟨(r : ZMod q), ?_⟩
    have hqp_ne : ((p ^ (q.factorization p) : ℕ) : ZMod q) ≠ 0 := by
      intro h0
      have hdvd_q : q ∣ p ^ (q.factorization p) := (ZMod.natCast_eq_zero_iff _ _).mp h0
      have hqp_dvd : p ^ (q.factorization p) ∣ q := Nat.ordProj_dvd q p
      exact hq_not_pow (q.factorization p) (Nat.dvd_antisymm hdvd_q hqp_dvd)
    have hnotmem : (r : ZMod q) + ((p ^ (q.factorization p) : ℕ) : ZMod q) ∉ A := by
      simp only [A, Finset.mem_singleton, add_eq_left]
      exact hqp_ne
    rw [decide_eq_false hnotmem]
    simp only [A, Finset.mem_singleton, decide_true]
    decide
  have hmod : ∀ x : Fin n → Bool,
      PaperLib.BooleanCube.modResFun n q r x =
        decide ((Cslib.BitString.weight x : ZMod q) ∈ A) := fun x ↦ by
    apply Bool.eq_iff_iff.mpr
    simp only [PaperLib.BooleanCube.modResFun_eq_true_iff, decide_eq_true_eq, A,
      Finset.mem_singleton, ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hr]
  simp_rw [hmod]
  exact agreeProb_residueIndicator_le hp hq hP A hA

end AgreementBounds

/-! ### Concrete Positive and Sharpness Witnesses -/

section ConcreteWitnesses

/-- Positive witness for $\mathrm{MOD}_3$ against $\mathbb{Z}/2\mathbb{Z}$ quadratic polynomials:
non-vacuous invocation of `PaperLib.BooleanFunction.agreeProb_modResFun_le` with strictly positive
decay constant. -/
example :
    let P : MvPolynomial (Fin 2) (ZMod 2) := MvPolynomial.X 0 * MvPolynomial.X 1
    0 < modGowersConst 2 3 ∧
      (𝔼 x : Fin 2 → Bool,
          if PaperLib.BooleanCube.evalBitString P x =
              Cslib.BitString.bitVal (ZMod 2) (PaperLib.BooleanCube.modResFun 2 3 0 x)
            then (1 : ℝ) else 0) ≤
        1 - (3 : ℝ)⁻¹ +
          (Real.sqrt 3 + 1) * Real.exp (-modGowersConst 2 3 * 2 / modGowersBase 2 ^ 2) := by
  intro P
  have hnot_pow : ∀ k : ℕ, (3 : ℕ) ≠ 2 ^ k := fun k hk ↦ by
    have : k ≤ 2 := by
      by_contra hlt; push Not at hlt
      have := Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) hlt; omega
    interval_cases k <;> norm_num at hk
  have hP : P.totalDegree ≤ 2 := (MvPolynomial.totalDegree_mul _ _).trans
    (by rw [MvPolynomial.totalDegree_X, MvPolynomial.totalDegree_X])
  refine ⟨modGowersConst_pos (by norm_num) (by norm_num), ?_⟩
  simpa using agreeProb_modResFun_le Nat.prime_two (by norm_num) hnot_pow (by norm_num : 0 < 3) hP

/-- Positive witness for $\mathrm{MOD}_2$ against $\mathbb{Z}/3\mathbb{Z}$ linear polynomials:
non-vacuous invocation of `PaperLib.BooleanFunction.agreeProb_modResFun_le` at odd prime $p = 3$.
-/
example :
    let P : MvPolynomial (Fin 2) (ZMod 3) := MvPolynomial.X 0
    0 < modGowersConst 3 2 ∧
      (𝔼 x : Fin 2 → Bool,
          if PaperLib.BooleanCube.evalBitString P x =
              Cslib.BitString.bitVal (ZMod 3) (PaperLib.BooleanCube.modResFun 2 2 1 x)
            then (1 : ℝ) else 0) ≤
        1 - (2 : ℝ)⁻¹ +
          (Real.sqrt 2 + 1) * Real.exp (-modGowersConst 3 2 * 2 / modGowersBase 3 ^ 1) := by
  intro P
  have hnot_pow : ∀ k : ℕ, (2 : ℕ) ≠ 3 ^ k := fun k hk ↦ by
    cases k with
    | zero => norm_num at hk
    | succ k => have := Nat.pow_le_pow_right (by norm_num : 1 ≤ 3) (Nat.succ_pos k); omega
  refine ⟨modGowersConst_pos (by norm_num) (by norm_num), ?_⟩
  simpa using agreeProb_modResFun_le Nat.prime_three (by norm_num) hnot_pow (by norm_num : 1 < 2)
    (by simp [P, MvPolynomial.totalDegree_X] : P.totalDegree ≤ 1)

/-- Positive witness for composite non-coprime modulus $\mathrm{MOD}_6$ against
$\mathbb{Z}/2\mathbb{Z}$ polynomials ($p = 2 \mid 6$, $6$ not a power of $2$). -/
example :
    let P : MvPolynomial (Fin 2) (ZMod 2) := MvPolynomial.X 0 + MvPolynomial.X 1
    0 < modGowersConst 2 6 ∧
      (𝔼 x : Fin 2 → Bool,
          if PaperLib.BooleanCube.evalBitString P x =
              Cslib.BitString.bitVal (ZMod 2) (PaperLib.BooleanCube.modResFun 2 6 0 x)
            then (1 : ℝ) else 0) ≤
        1 - (6 : ℝ)⁻¹ +
          (Real.sqrt 6 + 1) * Real.exp (-modGowersConst 2 6 * 2 / modGowersBase 2 ^ 1) := by
  intro P
  have hnot_pow : ∀ k : ℕ, (6 : ℕ) ≠ 2 ^ k := fun k hk ↦ by
    have : k ≤ 3 := by
      by_contra hlt; push Not at hlt
      have := Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) hlt; omega
    interval_cases k <;> norm_num at hk
  have hP : P.totalDegree ≤ 1 := (MvPolynomial.totalDegree_add _ _).trans
    (by simp [MvPolynomial.totalDegree_X])
  refine ⟨modGowersConst_pos (by norm_num) (by norm_num), ?_⟩
  simpa using agreeProb_modResFun_le Nat.prime_two (by norm_num) hnot_pow (by norm_num : 0 < 6) hP

/-- Negative sharpness witness ($p = 2, q = 6$, $q_p = 2$,
$A = \{0, 2, 4\} \subseteq \mathbb{Z}/6\mathbb{Z}$): when $A$ is invariant under translation by
$q_p = 2$, the degree-$1$ polynomial
$P(x) = 1 + \sum_{i = 1}^n X_i \in (\mathbb{Z}/2\mathbb{Z})[X_1, \dots, X_n]$ agrees with
$\mathbf{1}_{w(x) \bmod 6 \in A}$ on $100\%$ of inputs $\{0, 1\}^n$ for every $n$, demonstrating
that the non-$q_p$-invariance hypothesis in `PaperLib.BooleanFunction.agreeProb_residueIndicator_le`
is sharp. -/
example (n : ℕ) :
    let A : Finset (ZMod 6) := {0, 2, 4}
    let P : MvPolynomial (Fin n) (ZMod 2) := 1 + ∑ i : Fin n, MvPolynomial.X i
    (∀ z : ZMod 6,
      decide (z ∈ A) = decide (z + ((2 ^ ((6 : ℕ).factorization 2) : ℕ) : ZMod 6) ∈ A)) ∧
      P.totalDegree ≤ 1 ∧
      (𝔼 x : Fin n → Bool,
          if PaperLib.BooleanCube.evalBitString P x =
              Cslib.BitString.bitVal (ZMod 2) (decide ((Cslib.BitString.weight x : ZMod 6) ∈ A))
            then (1 : ℝ) else 0) = 1 := by
  intro A P
  have hfac : (6 : ℕ).factorization 2 = 1 := by
    have h6 : (6 : ℕ) = 2 * 3 := by norm_num
    rw [h6, Nat.factorization_mul (by norm_num) (by norm_num), Finsupp.add_apply,
      Nat.Prime.factorization_self Nat.prime_two,
      Nat.factorization_eq_zero_of_not_dvd (by norm_num : ¬ (2 : ℕ) ∣ 3)]
  refine ⟨?_, ?_, ?_⟩
  · intro z
    rw [hfac, pow_one]
    fin_cases z <;> decide
  · refine (MvPolynomial.totalDegree_add _ _).trans (max_le (by simp) ?_)
    have hsum_deg : ∀ s : Finset (Fin n),
        (∑ i ∈ s, (MvPolynomial.X i : MvPolynomial (Fin n) (ZMod 2))).totalDegree ≤ 1 := by
      intro s
      induction s using Finset.cons_induction with
      | empty => simp
      | cons a s ha ih =>
        rw [Finset.sum_cons]
        exact (MvPolynomial.totalDegree_add _ _).trans
          (max_le (by simp [MvPolynomial.totalDegree_X]) ih)
    exact hsum_deg Finset.univ
  · have hall : ∀ x : Fin n → Bool,
        PaperLib.BooleanCube.evalBitString P x =
          Cslib.BitString.bitVal (ZMod 2) (decide ((Cslib.BitString.weight x : ZMod 6) ∈ A)) := by
      intro x
      have hPval : PaperLib.BooleanCube.evalBitString P x =
          1 + (Cslib.BitString.weight x : ZMod 2) := by
        dsimp [P]
        rw [PaperLib.BooleanCube.evalBitString_add, PaperLib.BooleanCube.evalBitString_one,
          PaperLib.BooleanCube.evalBitString_sum]
        congr 1
        rw [Cslib.BitString.weight_eq_sum_toNat, Nat.cast_sum]
        apply Finset.sum_congr rfl; intro i _
        rw [PaperLib.BooleanCube.evalBitString_X]
        cases x i <;> simp [Cslib.BitString.bitVal]
      have hmem : (Cslib.BitString.weight x : ZMod 6) ∈ A ↔
          Cslib.BitString.weight x % 2 = 0 := by
        have h6 : ((Cslib.BitString.weight x % 6 : ℕ) : ZMod 6) =
            (Cslib.BitString.weight x : ZMod 6) := by
          rw [← ZMod.val_natCast, ZMod.natCast_zmod_val]
        rw [← h6]
        have hlt : Cslib.BitString.weight x % 6 < 6 := Nat.mod_lt _ (by norm_num)
        have hmod2 : Cslib.BitString.weight x % 2 = (Cslib.BitString.weight x % 6) % 2 :=
          (Nat.mod_mod_of_dvd _ (by norm_num : 2 ∣ 6)).symm
        rw [hmod2]
        set r := Cslib.BitString.weight x % 6
        interval_cases r <;> decide
      rw [hPval]
      have hmod_z2 : (Cslib.BitString.weight x : ZMod 2) =
          ((Cslib.BitString.weight x % 2 : ℕ) : ZMod 2) := by
        rw [← ZMod.val_natCast, ZMod.natCast_zmod_val]
      rw [hmod_z2]
      have hlt2 : Cslib.BitString.weight x % 2 < 2 := Nat.mod_lt _ (by norm_num)
      by_cases heven : Cslib.BitString.weight x % 2 = 0
      · have hA_in : (Cslib.BitString.weight x : ZMod 6) ∈ A := hmem.mpr heven
        simp [heven, hA_in, Cslib.BitString.bitVal]
      · have hodd : Cslib.BitString.weight x % 2 = 1 := by omega
        have hA_out : (Cslib.BitString.weight x : ZMod 6) ∉ A := mt hmem.mp heven
        simp only [hodd, Nat.cast_one, hA_out, decide_false, Cslib.BitString.bitVal_false]
        decide
    simp [hall, Finset.expect_const]

end ConcreteWitnesses

end PaperLib.BooleanFunction
