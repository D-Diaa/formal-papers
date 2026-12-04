/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.Automorphic.SiegelThreefold.SiegelSatakeMap

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Satake Isomorphism for $\mathrm{GSp}_4$ and Primary Hecke Generators

Completes the proof of $W(C_2)$-invariance of the genuine Satake transform via Klingen parabolic
($s_2$-reflection) descent, establishes upper-triangularity and exact nonzero leading coefficients
on dominant Cartan double cosets, proves injectivity, surjectivity onto
$\mathbb{Q}[X_0^{\pm 1}, X_1^{\pm 1}, X_2^{\pm 1}]^{W(C_2)}$, constructs the $\mathbb{Q}$-algebra
isomorphism `satakeIso`, and computes the explicit Satake images of $R_p$, $R_p^{-1}$, and $T(p)$,
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `satakeHeight`, `satakeIso`.

## Main results

* `satakeTransform_weyl_invariant`, `satakeCoeff_dom_support`, `satakeCoeff_dom_leading`.
* `satakeTransform_injective`, `satakeTransform_surjective`, `satakeIso_apply`.
* `satakeTransform_Rp`, `satakeTransform_Tp`.

## References

* I. Satake, *Theory of spherical functions on reductive algebraic groups over $p$-adic fields*,
  Publ. Math. IHÉS **18** (1963), 5--69, doi:10.1007/bf02684781.
* B. H. Gross, *On the Satake isomorphism*, in *Galois Representations in Arithmetic Algebraic
  Geometry*, LMS Lecture Note Ser. **254**, Cambridge Univ. Press, 1998, 223--237,
  doi:10.1017/cbo9780511662010.006.

## Tags

Satake isomorphism, Klingen parabolic descent, Weyl invariants, spherical Hecke algebra, GSp(4)
-/

public section

open Matrix Finset
open scoped BigOperators

namespace PaperLib.NumberTheory.Automorphic.SiegelThreefold

/-! ### 1. Klingen Parabolic Descent and Full $W(C_2)$-Invariance -/

section KlingenDescent

private noncomputable def satakeKlingenMat {K : Type*} [Field K] (a b c d : K)
    (hdet : a * d - b * c ≠ 0) : CartanGSp4 K where
  mat := cartanMat4
    (cartanVec4 1 0 0 0) (cartanVec4 0 a 0 b)
    (cartanVec4 0 0 (a * d - b * c) 0) (cartanVec4 0 c 0 d)
  sim := Units.mk0 (a * d - b * c) hdet
  isGSp := by
    rw [cartanIsGSp4_iff]; ext i j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply, smul_eq_mul,
      Units.val_mk0, Fin.sum_univ_four, cartanSympJ_eq, cartanMat4_apply]
    fin_cases i <;> fin_cases j <;> simp [cartanVec4_eval] <;> ring

private lemma satakeKlingenMat_mem_compact {p : ℕ} [Fact p.Prime] {a b c d : ℚ_[p]}
    (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) (hc : ‖c‖ ≤ 1) (hd : ‖d‖ ≤ 1)
    (hdet : ‖a * d - b * c‖ = 1) :
    satakeKlingenMat a b c d (norm_ne_zero_iff.mp (by rw [hdet]; exact one_ne_zero)) ∈
      cartanCompactSubgroup p := by
  rw [cartanCompactSubgroup_mem_iff]
  refine ⟨by simp [satakeKlingenMat, hdet], fun i j ↦ ?_⟩
  fin_cases i <;> fin_cases j <;>
    simp [satakeKlingenMat, cartanMat4_apply, cartanVec4_eval, hdet, ha, hb, hc, hd]

private lemma satakeKlingenMat_conj_u2 {K : Type*} [Field K] (a b c d x s1 s2 : K)
    (hdet : a * d - b * c ≠ 0) :
    let Δ := a * d - b * c
    satakeKlingenMat a b c d hdet * cartanUnipMat x s1 s2 0 *
      (satakeKlingenMat a b c d hdet)⁻¹ =
      cartanUnipMat ((d * x - c * s2) / Δ)
        (s1 / Δ + (b * d * x ^ 2 - 2 * b * c * x * s2 + a * c * s2 ^ 2) / Δ ^ 2)
        ((a * s2 - b * x) / Δ) 0 := by
  dsimp only
  have hmul : satakeKlingenMat a b c d hdet * cartanUnipMat x s1 s2 0 =
      cartanUnipMat ((d * x - c * s2) / (a * d - b * c))
        (s1 / (a * d - b * c) +
          (b * d * x ^ 2 - 2 * b * c * x * s2 + a * c * s2 ^ 2) / (a * d - b * c) ^ 2)
        ((a * s2 - b * x) / (a * d - b * c)) 0 * satakeKlingenMat a b c d hdet := by
    ext1
    · have hΔ : ∀ Δ : K, Δ = a * d - b * c → Δ ≠ 0 →
          cartanMat4 (cartanVec4 1 0 0 0) (cartanVec4 0 a 0 b)
            (cartanVec4 0 0 Δ 0) (cartanVec4 0 c 0 d) *
          (cartanUnipMat x s1 s2 0).mat =
          (cartanUnipMat ((d * x - c * s2) / Δ)
            (s1 / Δ + (b * d * x ^ 2 - 2 * b * c * x * s2 + a * c * s2 ^ 2) / Δ ^ 2)
            ((a * s2 - b * x) / Δ) 0).mat *
          cartanMat4 (cartanVec4 1 0 0 0) (cartanVec4 0 a 0 b)
            (cartanVec4 0 0 Δ 0) (cartanVec4 0 c 0 d) := by
        intro Δ hΔeq hΔnz; ext i j
        simp only [Matrix.mul_apply, Fin.sum_univ_four, cartanUnipMat_mat, cartanMat4_apply]
        fin_cases i <;> fin_cases j <;>
          simp only [cartanVec4_eval, Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
            mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul] <;>
          (field_simp [hΔnz]; (try rw [hΔeq]); ring)
      exact hΔ (a * d - b * c) rfl hdet
    · simp [cartanGSp4_mul_sim, satakeKlingenMat, cartanUnipMat_sim]
  rw [hmul, mul_inv_cancel_right]

private lemma satakeKlingenMat_small_mat_eq {K : Type*} [Field K]
    (s3 pa pb pca pcb pab : K) (h1 : pab * pcb = pb) :
    (satakeKlingenMat 1 (-pab * s3) 0 1 (by norm_num)).mat *
      (Matrix.diagonal (cartanVec4 pa pb pca pcb) * (cartanUnipMat 0 0 0 s3).mat) =
    Matrix.diagonal (cartanVec4 pa pb pca pcb) * (cartanUnipMat 0 0 0 0).mat := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.diagonal_apply, Fin.sum_univ_four, satakeKlingenMat,
    cartanUnipMat_mat, cartanMat4_apply]
  fin_cases i <;> fin_cases j <;> simp [cartanVec4_eval]
  linear_combination -s3 * h1

private lemma satakeKlingenMat_large_mat_eq {K : Type*} [Field K]
    (uε pa pb pca pcb pk pmk pexp pbk pcbk : K)
    (hε : uε ≠ 0) (hp12 : pb * pmk = pbk) (hp34 : pmk * pk = 1)
    (hp56 : pcb * pk = pcbk) (hp78 : pexp * pbk = pcb) :
    (satakeKlingenMat 1 0 (-uε⁻¹ * pexp) 1 (by norm_num)).mat *
      (Matrix.diagonal (cartanVec4 pa pb pca pcb) *
        (cartanUnipMat 0 0 0 (pmk * uε)).mat) *
      (satakeKlingenMat 0 1 uε⁻¹ (-uε⁻¹ * pk) (by simp [hε])).mat =
    (satakeKlingenMat 1 0 0 (-uε⁻¹) (by simp [hε])).mat *
      (Matrix.diagonal (cartanVec4 pa pbk pca pcbk) *
        (cartanUnipMat 0 0 0 0).mat) := by
  have h1 : (0 : K) * (-uε⁻¹ * pk) - 1 * uε⁻¹ = -uε⁻¹ := by ring
  have h2 : (1 : K) * (-uε⁻¹) - 0 * 0 = -uε⁻¹ := by ring
  ext i j
  simp only [Matrix.mul_apply, Matrix.diagonal_apply, Fin.sum_univ_four, satakeKlingenMat,
    cartanUnipMat_mat, cartanMat4_apply, h1, h2]
  fin_cases i <;> fin_cases j <;> simp [cartanVec4_eval] <;> field_simp [hε]
  · exact hp12
  · linear_combination -pb * hp34
  · left; linear_combination -pexp * hp12 - hp78
  · linear_combination pexp * pb * hp34 - hp56

private lemma satakeCoeff_s2_inv {p : ℕ} [Fact p.Prime] (f : GSp4Hecke p) (w : CartanCochar) :
    satakeCoeff p f (CartanWeyl.s2 • w) = satakeCoeff p f w := by
  classical
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hpadic2 : ‖(2 : ℚ_[p])‖ ≤ 1 := by
    simpa using Padic.norm_int_le_one (p := p) (2 : ℤ)
  rcases satake_hecke_box_bound f with ⟨B0, hB0⟩
  wlog hle : w.c - w.b ≤ w.b generalizing w
  · have hw' : (CartanWeyl.s2 • w).c - (CartanWeyl.s2 • w).b ≤ (CartanWeyl.s2 • w).b := by
      simp only [cartanWeyl_smul_eval]; omega
    have hinv := this (CartanWeyl.s2 • w) hw'
    have hs22 : CartanWeyl.s2 • (CartanWeyl.s2 • w) = w := by
      ext <;> simp [cartanWeyl_smul_eval]
    rw [hs22] at hinv; exact hinv.symm
  let B : ℕ := max B0 (2 * w.b - w.c).toNat
  have hB_ge : B0 ≤ B := le_max_left _ _
  have hB_big : (2 * w.b - w.c).toNat ≤ B := le_max_right _ _
  have hB_mon : ∀ (u : CartanCochar) (x s1 s2 s3 : ℚ_[p]),
      f.toFun (cartanCocharMat p u * cartanUnipMat x s1 s2 s3) ≠ 0 →
        ‖x‖ ≤ (p : ℝ) ^ B ∧ ‖s1‖ ≤ (p : ℝ) ^ (2 * B) ∧
        ‖s2‖ ≤ (p : ℝ) ^ B ∧ ‖s3‖ ≤ (p : ℝ) ^ B := fun u x s1 s2 s3 hne ↦ by
    rcases hB0 u x s1 s2 s3 hne with ⟨h1, h2, h3, h4⟩
    exact ⟨le_trans h1 (pow_le_pow_right₀ hp1.le hB_ge),
      le_trans h2 (pow_le_pow_right₀ hp1.le (by omega)),
      le_trans h3 (pow_le_pow_right₀ hp1.le hB_ge),
      le_trans h4 (pow_le_pow_right₀ hp1.le hB_ge)⟩
  let N : ℕ := 2 * B
  let F : ℤ → ℤ → ℚ_[p] → ℚ := fun u v s3 ↦
    ∑ mx : Fin (p ^ N), ∑ m1 : Fin (p ^ (2 * N)), ∑ m2 : Fin (p ^ N),
      f.toFun (cartanCocharMat p ⟨w.a, u, u + v⟩ * cartanUnipMat 0 0 0 s3 *
        cartanUnipMat (satakePadicRep p N mx) (satakePadicRep p (2 * N) m1)
          (satakePadicRep p N m2) 0)
  have hF_box : ∀ u v : ℤ, u + v = w.c →
      satakeCoeff p f ⟨w.a, u, w.c⟩ =
        (p : ℚ) ^ (-(2 * w.a)) *
          ((p : ℚ) ^ (-u) * ∑ m : Fin (p ^ N), F u v (satakePadicRep p N m)) := by
    intro u v huvc
    have hBN : ∀ (x s1 s2 s3 : ℚ_[p]),
        f.toFun (cartanCocharMat p ⟨w.a, u, w.c⟩ * cartanUnipMat x s1 s2 s3) ≠ 0 →
          ‖x‖ ≤ (p : ℝ) ^ N ∧ ‖s1‖ ≤ (p : ℝ) ^ (2 * N) ∧
          ‖s2‖ ≤ (p : ℝ) ^ N ∧ ‖s3‖ ≤ (p : ℝ) ^ N := fun x s1 s2 s3 hne ↦ by
      rcases hB_mon ⟨w.a, u, w.c⟩ x s1 s2 s3 hne with ⟨h1, h2, h3, h4⟩
      exact ⟨le_trans h1 (pow_le_pow_right₀ hp1.le (by omega)),
        le_trans h2 (pow_le_pow_right₀ hp1.le (by omega)),
        le_trans h3 (pow_le_pow_right₀ hp1.le (by omega)),
        le_trans h4 (pow_le_pow_right₀ hp1.le (by omega))⟩
    rw [satake_coeff_eq_box_sum f ⟨w.a, u, w.c⟩ hBN]
    have hpow : (p : ℚ) ^ (-(2 * w.a + u)) = (p : ℚ) ^ (-(2 * w.a)) * (p : ℚ) ^ (-u) := by
      rw [← zpow_add₀ hp0]; congr 1; ring
    rw [hpow, mul_assoc]; congr 2
    dsimp only [F]; simp_rw [huvc]
    have hsum_kling :
        (∑ m3 : Fin (p ^ N), ∑ mx : Fin (p ^ N),
          ∑ m1 : Fin (p ^ (2 * N)), ∑ m2 : Fin (p ^ N),
          f.toFun (cartanCocharMat p ⟨w.a, u, w.c⟩ *
            cartanUnipMat 0 0 0 (satakePadicRep p N m3) *
            cartanUnipMat (satakePadicRep p N mx) (satakePadicRep p (2 * N) m1)
              (satakePadicRep p N m2) 0)) =
        ∑ᶠ q : GSp4LeftCoset p,
          if cartanIwasawaCochar p q = ⟨w.a, u, w.c⟩ then gsp4HeckeCoset f q else 0 := by
      let ψ : Fin (p ^ N) × Fin (p ^ N) × Fin (p ^ (2 * N)) × Fin (p ^ N) → GSp4LeftCoset p :=
        fun t ↦ ((cartanCocharMat p ⟨w.a, u, w.c⟩ *
          cartanUnipMat 0 0 0 (satakePadicRep p N t.1) *
          cartanUnipMat (satakePadicRep p N t.2.1) (satakePadicRep p (2 * N) t.2.2.1)
            (satakePadicRep p N t.2.2.2) 0 : CartanGSp4 ℚ_[p]) : GSp4LeftCoset p)
      have hψ_inj : Function.Injective ψ := by
        intro t1 t2 h
        have hmem := QuotientGroup.eq.mp h
        have hrel : (cartanCocharMat p ⟨w.a, u, w.c⟩ *
            cartanUnipMat 0 0 0 (satakePadicRep p N t1.1) *
            cartanUnipMat (satakePadicRep p N t1.2.1) (satakePadicRep p (2 * N) t1.2.2.1)
              (satakePadicRep p N t1.2.2.2) 0)⁻¹ *
            (cartanCocharMat p ⟨w.a, u, w.c⟩ *
            cartanUnipMat 0 0 0 (satakePadicRep p N t2.1) *
            cartanUnipMat (satakePadicRep p N t2.2.1) (satakePadicRep p (2 * N) t2.2.2.1)
              (satakePadicRep p N t2.2.2.2) 0) =
            (cartanUnipMat (satakePadicRep p N t1.2.1) (satakePadicRep p (2 * N) t1.2.2.1)
              (satakePadicRep p N t1.2.2.2) 0)⁻¹ *
            (cartanUnipMat 0 0 0 (satakePadicRep p N t2.1 - satakePadicRep p N t1.1)) *
            cartanUnipMat (satakePadicRep p N t2.2.1) (satakePadicRep p (2 * N) t2.2.2.1)
              (satakePadicRep p N t2.2.2.2) 0 := by
          have hs3d : (cartanUnipMat 0 0 0 (satakePadicRep p N t1.1))⁻¹ *
              cartanUnipMat 0 0 0 (satakePadicRep p N t2.1) =
              cartanUnipMat 0 0 0 (satakePadicRep p N t2.1 - satakePadicRep p N t1.1) := by
            rw [(cartanUnipMat_laws (0 : ℚ_[p]) 0 0 _ 0 0 0 0).2.2]
            simp only [neg_zero, mul_zero, zero_mul, add_zero, zero_pow two_ne_zero]
            rw [(cartanUnipMat_laws (0 : ℚ_[p]) 0 0 _ 0 0 0 _).2.1]
            congr 1 <;> ring
          rw [← hs3d]; group
        rw [hrel, (cartanUnipMat_laws _ _ _ 0 0 0 0 0).2.2,
          (cartanUnipMat_laws _ _ _ _ 0 0 0 _).2.1,
          (cartanUnipMat_laws _ _ _ _ _ _ _ 0).2.1, cartanUnipMat_mem_compact_iff] at hmem
        have e3 : t1.1 = t2.1 := ((satakePadicRep_existsUnique N).2.1 _ _).mp (by
          have h := hmem.2.2.2
          rw [show -0 + (satakePadicRep p N t2.1 - satakePadicRep p N t1.1) + 0 =
            -(satakePadicRep p N t1.1 - satakePadicRep p N t2.1) by ring, norm_neg] at h; exact h)
        have ex : t1.2.1 = t2.2.1 := ((satakePadicRep_existsUnique N).2.1 _ _).mp (by
          have h := hmem.1
          rw [show -satakePadicRep p N t1.2.1 + 0 + satakePadicRep p N t2.2.1 =
            -(satakePadicRep p N t1.2.1 - satakePadicRep p N t2.2.1) by ring, norm_neg] at h
          exact h)
        rcases t1 with ⟨a1, b1, c1, d1⟩; rcases t2 with ⟨a2, b2, c2, d2⟩
        dsimp only at e3 ex; subst e3; subst ex
        have e2 : d1 = d2 := ((satakePadicRep_existsUnique N).2.1 _ _).mp (by
          have h := hmem.2.2.1
          simp only [sub_self, mul_zero, add_zero, sub_zero, neg_zero] at h
          rwa [show -satakePadicRep p N d1 + satakePadicRep p N d2 =
            -(satakePadicRep p N d1 - satakePadicRep p N d2) by ring, norm_neg] at h)
        subst e2
        have e1 : c1 = c2 := ((satakePadicRep_existsUnique (2 * N)).2.1 _ _).mp (by
          have h := hmem.2.1
          simp only [sub_self, mul_zero, zero_mul, add_zero, sub_zero, neg_zero] at h
          rwa [show -(satakePadicRep p (2 * N) c1 +
              2 * satakePadicRep p N b1 * satakePadicRep p N d1) -
            2 * satakePadicRep p N b1 * -satakePadicRep p N d1 + satakePadicRep p (2 * N) c2 =
            -(satakePadicRep p (2 * N) c1 - satakePadicRep p (2 * N) c2) by ring, norm_neg] at h)
        subst e1; rfl
      have hψ_sub : Function.support (fun q : GSp4LeftCoset p ↦
          if cartanIwasawaCochar p q = ⟨w.a, u, w.c⟩ then gsp4HeckeCoset f q else 0) ⊆
          ((Finset.univ.image ψ) : Set _) := by
        intro q hq
        induction q using Quotient.inductionOn' with
        | h g =>
          change (if cartanIwasawaCochar p (g : GSp4LeftCoset p) = ⟨w.a, u, w.c⟩ then
            gsp4HeckeCoset f (g : GSp4LeftCoset p) else 0) ≠ 0 at hq
          have hqw : cartanIwasawaCochar p (g : GSp4LeftCoset p) = ⟨w.a, u, w.c⟩ := by
            by_contra hne; exact hq (by simp [hne])
          simp only [hqw, ↓reduceIte, (gsp4HeckeCoset_spec f g).1] at hq
          rcases (cartanIwasawaCocharG_spec p g).1 with ⟨x, s1, s2, s3, k, hk, hgeq⟩
          have hwg : cartanIwasawaCocharG p g = ⟨w.a, u, w.c⟩ := by
            rwa [← (cartanIwasawaCochar_laws p 0 0 0 0 0 g).1]
          rw [hwg] at hgeq
          have htu_ne :
              f.toFun (cartanCocharMat p ⟨w.a, u, w.c⟩ * cartanUnipMat x s1 s2 s3) ≠ 0 := by
            have h1 := f.biInv 1 (cartanCompactSubgroup p).one_mem k hk
              (cartanCocharMat p ⟨w.a, u, w.c⟩ * cartanUnipMat x s1 s2 s3)
            rw [one_mul, ← hgeq] at h1; rwa [← h1]
          rcases hB_mon ⟨w.a, u, w.c⟩ x s1 s2 s3 htu_ne with ⟨hxB, hs1B, hs2B, hs3B⟩
          have hs3N : ‖s3‖ ≤ (p : ℝ) ^ N :=
            le_trans hs3B (pow_le_pow_right₀ hp1.le (by omega))
          rcases ((satakePadicRep_existsUnique N).2.2 s3 hs3N).exists with ⟨m3, hm3⟩
          let d3 := satakePadicRep p N m3 - s3
          have hd3 : ‖d3‖ ≤ 1 := by
            rwa [show d3 = -(s3 - satakePadicRep p N m3) by ring, norm_neg]
          let s2_0 := s2 + x * satakePadicRep p N m3
          let s1_0 := s1 - x ^ 2 * satakePadicRep p N m3
          have hs3m : ‖satakePadicRep p N m3‖ ≤ (p : ℝ) ^ B := by
            rw [show satakePadicRep p N m3 = s3 + d3 by simp only [d3]; ring]
            exact (Padic.nonarchimedean _ _).trans
              (max_le hs3B (hd3.trans (one_le_pow₀ hp1.le)))
          have hs2_0 : ‖s2_0‖ ≤ (p : ℝ) ^ N := by
            refine (Padic.nonarchimedean _ _).trans
              (max_le (le_trans hs2B (pow_le_pow_right₀ hp1.le (by omega))) ?_)
            rw [norm_mul, show (p : ℝ) ^ N = (p : ℝ) ^ B * (p : ℝ) ^ B by
              simp only [N, two_mul, pow_add]]
            exact mul_le_mul hxB hs3m (norm_nonneg _) (pow_nonneg (zero_le_one.trans hp1.le) _)
          have hs1_0 : ‖s1_0‖ ≤ (p : ℝ) ^ (2 * N) := by
            dsimp only [s1_0]; rw [sub_eq_add_neg]; refine (Padic.nonarchimedean _ _).trans
              (max_le (le_trans hs1B (pow_le_pow_right₀ hp1.le (by omega))) ?_)
            rw [norm_neg, norm_mul, norm_pow]
            calc ‖x‖ ^ 2 * ‖satakePadicRep p N m3‖
                ≤ ((p : ℝ) ^ B) ^ 2 * (p : ℝ) ^ B :=
                  mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hxB 2) hs3m (norm_nonneg _)
                    (pow_nonneg (pow_nonneg (zero_le_one.trans hp1.le) _) _)
              _ ≤ (p : ℝ) ^ (2 * N) := by
                  rw [← pow_mul, ← pow_add]; exact pow_le_pow_right₀ hp1.le (by omega)
          have hxN : ‖x‖ ≤ (p : ℝ) ^ N :=
            le_trans hxB (pow_le_pow_right₀ hp1.le (by omega))
          rcases ((satakePadicRep_existsUnique N).2.2 x hxN).exists with ⟨mx, hmx⟩
          let dx := satakePadicRep p N mx - x
          have hdx : ‖dx‖ ≤ 1 := by
            rwa [show dx = -(x - satakePadicRep p N mx) by ring, norm_neg]
          rcases ((satakePadicRep_existsUnique N).2.2 s2_0 hs2_0).exists with ⟨m2, hm2⟩
          let d2 := satakePadicRep p N m2 - s2_0
          have hd2 : ‖d2‖ ≤ 1 := by
            rwa [show d2 = -(s2_0 - satakePadicRep p N m2) by ring, norm_neg]
          have hs1_0' : ‖s1_0 - 2 * dx * s2_0‖ ≤ (p : ℝ) ^ (2 * N) := by
            rw [sub_eq_add_neg]; refine (Padic.nonarchimedean _ _).trans (max_le hs1_0 ?_)
            rw [norm_neg, norm_mul, norm_mul]
            have h2dx : ‖(2 : ℚ_[p])‖ * ‖dx‖ ≤ 1 := le_trans (mul_le_mul hpadic2 hdx
              (norm_nonneg _) zero_le_one) (by norm_num)
            have hs2_2N : ‖s2_0‖ ≤ (p : ℝ) ^ (2 * N) :=
              le_trans hs2_0 (pow_le_pow_right₀ hp1.le (show N ≤ 2 * N by omega))
            exact le_trans (mul_le_mul h2dx hs2_2N (norm_nonneg _) zero_le_one) (by rw [one_mul])
          rcases ((satakePadicRep_existsUnique (2 * N)).2.2 _ hs1_0').exists with ⟨m1, hm1⟩
          let d1 := satakePadicRep p (2 * N) m1 - (s1_0 - 2 * dx * s2_0)
          have hd1 : ‖d1‖ ≤ 1 := by
            rwa [show d1 = -((s1_0 - 2 * dx * s2_0) - satakePadicRep p (2 * N) m1) by ring,
              norm_neg]
          have hprod : cartanUnipMat 0 0 0 (satakePadicRep p N m3) *
              cartanUnipMat (satakePadicRep p N mx) (satakePadicRep p (2 * N) m1)
                (satakePadicRep p N m2) 0 =
              cartanUnipMat x s1 s2 s3 * (cartanUnipMat 0 0 0 d3 *
                cartanUnipMat dx d1 d2 0) := by
            have h1 : cartanUnipMat x s1 s2 s3 =
                cartanUnipMat 0 0 0 (satakePadicRep p N m3) *
                cartanUnipMat x s1_0 s2_0 0 * cartanUnipMat 0 0 0 (-d3) := by
              rw [(cartanUnipMat_laws 0 0 0 _ x s1_0 s2_0 0).2.1,
                (cartanUnipMat_laws _ _ _ _ 0 0 0 (-d3)).2.1]
              dsimp only [s1_0, s2_0, d3]; congr 1 <;> ring
            rw [h1, mul_assoc, mul_assoc]
            have hc3 : cartanUnipMat 0 0 0 (-d3) * cartanUnipMat 0 0 0 d3 = 1 := by
              rw [(cartanUnipMat_laws (0 : ℚ_[p]) 0 0 (-d3) 0 0 0 d3).2.1]
              simp [(cartanUnipMat_laws (0 : ℚ_[p]) 0 0 0 0 0 0 0).1]
            rw [← mul_assoc (cartanUnipMat 0 0 0 (-d3)), hc3, one_mul,
              (cartanUnipMat_laws x s1_0 s2_0 0 dx d1 d2 0).2.1]
            dsimp only [dx, d1, d2]; congr 2 <;> ring
          have huk2 : cartanUnipMat 0 0 0 d3 * cartanUnipMat dx d1 d2 0 ∈
              cartanCompactSubgroup p :=
            (cartanCompactSubgroup p).mul_mem
              ((cartanUnipMat_mem_compact_iff _ _ _ _).mpr ⟨by simp, by simp, by simp, hd3⟩)
              ((cartanUnipMat_mem_compact_iff _ _ _ _).mpr ⟨hdx, hd1, hd2, by simp⟩)
          refine Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨(m3, mx, m1, m2), Finset.mem_univ _,
            QuotientGroup.eq.mpr ?_⟩)
          have hrel : (cartanCocharMat p ⟨w.a, u, w.c⟩ *
              cartanUnipMat 0 0 0 (satakePadicRep p N m3) *
              cartanUnipMat (satakePadicRep p N mx) (satakePadicRep p (2 * N) m1)
                (satakePadicRep p N m2) 0)⁻¹ * g =
              (cartanUnipMat 0 0 0 d3 * cartanUnipMat dx d1 d2 0)⁻¹ * k := by
            rw [hgeq, mul_assoc (cartanCocharMat p _), hprod]; group
          rw [hrel]
          exact (cartanCompactSubgroup p).mul_mem ((cartanCompactSubgroup p).inv_mem huk2) hk
      rw [finsum_eq_sum_of_support_subset _ hψ_sub,
        Finset.sum_image (fun a _ b _ h ↦ hψ_inj h)]
      have hev : ∀ t : Fin (p ^ N) × Fin (p ^ N) × Fin (p ^ (2 * N)) × Fin (p ^ N),
          (if cartanIwasawaCochar p (ψ t) = ⟨w.a, u, w.c⟩ then
            gsp4HeckeCoset f (ψ t) else 0) =
          f.toFun (cartanCocharMat p ⟨w.a, u, w.c⟩ *
            cartanUnipMat 0 0 0 (satakePadicRep p N t.1) *
            cartanUnipMat (satakePadicRep p N t.2.1) (satakePadicRep p (2 * N) t.2.2.1)
              (satakePadicRep p N t.2.2.2) 0) := fun t ↦ by
        have hiw : cartanIwasawaCochar p (ψ t) = ⟨w.a, u, w.c⟩ := by
          dsimp only [ψ]
          rw [mul_assoc, (cartanUnipMat_laws (0 : ℚ_[p]) 0 0 _ _ _ _ 0).2.1]
          exact (cartanIwasawaCochar_laws p ⟨w.a, u, w.c⟩ _ _ _ _ 1).2.1
        simp only [hiw, ↓reduceIte, ψ, (gsp4HeckeCoset_spec f _).1]
      rw [Finset.sum_congr rfl fun t _ ↦ hev t]
      simp only [Fintype.sum_prod_type]
    have hsum_std : (∑ x : Fin (p ^ N), ∑ s1 : Fin (p ^ (2 * N)), ∑ s2 : Fin (p ^ N),
        ∑ s3 : Fin (p ^ N),
        f.toFun (cartanCocharMat p ⟨w.a, u, w.c⟩ *
          cartanUnipMat (satakePadicRep p N x) (satakePadicRep p (2 * N) s1)
            (satakePadicRep p N s2) (satakePadicRep p N s3))) =
        ∑ᶠ q : GSp4LeftCoset p,
          if cartanIwasawaCochar p q = ⟨w.a, u, w.c⟩ then gsp4HeckeCoset f q else 0 := by
      have h1 := satake_coeff_eq_box_sum f ⟨w.a, u, w.c⟩ hBN
      rw [satakeCoeff_eq] at h1
      exact (mul_left_cancel₀ (zpow_ne_zero _ hp0) h1).symm
    rw [hsum_std, ← hsum_kling]
  have hF_conj : ∀ (g : CartanGSp4 ℚ_[p]) (a b c d : ℚ_[p]),
      ‖a‖ ≤ 1 → ‖b‖ ≤ 1 → ‖c‖ ≤ 1 → ‖d‖ ≤ 1 →
      ∀ (hdet : ‖a * d - b * c‖ = 1),
      let R := satakeKlingenMat a b c d (norm_ne_zero_iff.mp (by rw [hdet]; exact one_ne_zero))
      (∑ mx : Fin (p ^ N), ∑ m1 : Fin (p ^ (2 * N)), ∑ m2 : Fin (p ^ N),
        f.toFun (g * R * cartanUnipMat (satakePadicRep p N mx)
          (satakePadicRep p (2 * N) m1) (satakePadicRep p N m2) 0)) =
      ∑ mx : Fin (p ^ N), ∑ m1 : Fin (p ^ (2 * N)), ∑ m2 : Fin (p ^ N),
        f.toFun (g * cartanUnipMat (satakePadicRep p N mx)
          (satakePadicRep p (2 * N) m1) (satakePadicRep p N m2) 0) := by
    intro g a b c d ha hb hc hd hdet R
    have hRmem : R ∈ cartanCompactSubgroup p := satakeKlingenMat_mem_compact ha hb hc hd hdet
    have hdnz : a * d - b * c ≠ 0 := norm_ne_zero_iff.mp (by rw [hdet]; exact one_ne_zero)
    have hstep : ∀ t : (Fin (p ^ N) × Fin (p ^ (2 * N))) × Fin (p ^ N),
        let x := satakePadicRep p N t.1.1; let s1 := satakePadicRep p (2 * N) t.1.2
        let s2 := satakePadicRep p N t.2; let Δ := a * d - b * c
        ‖(d * x - c * s2) / Δ‖ ≤ (p : ℝ) ^ N ∧
        ‖s1 / Δ + (b * d * x ^ 2 - 2 * b * c * x * s2 + a * c * s2 ^ 2) / Δ ^ 2‖ ≤
          (p : ℝ) ^ (2 * N) ∧
        ‖(a * s2 - b * x) / Δ‖ ≤ (p : ℝ) ^ N := by
      intro t
      have hx := (satakePadicRep_existsUnique N).1 t.1.1
      have hs1 := (satakePadicRep_existsUnique (2 * N)).1 t.1.2
      have hs2 := (satakePadicRep_existsUnique N).1 t.2
      have h2N : (p : ℝ) ^ (2 * N) = (p : ℝ) ^ N * (p : ℝ) ^ N := by rw [two_mul, pow_add]
      have hm1 : ∀ u v : ℚ_[p], ‖u‖ ≤ 1 → ‖v‖ ≤ (p : ℝ) ^ N →
          ‖u * v‖ ≤ (p : ℝ) ^ N := fun u v hu hv ↦ by
        rw [norm_mul]; simpa using mul_le_mul hu hv (norm_nonneg _) zero_le_one
      have hm2 : ∀ u v : ℚ_[p], ‖u‖ ≤ 1 → ‖v‖ ≤ 1 →
          ‖u * v‖ ≤ 1 := fun u v hu hv ↦ by
        rw [norm_mul]; simpa using mul_le_mul hu hv (norm_nonneg _) zero_le_one
      have hm2N : ∀ u v : ℚ_[p], ‖u‖ ≤ 1 → ‖v‖ ≤ (p : ℝ) ^ (2 * N) →
          ‖u * v‖ ≤ (p : ℝ) ^ (2 * N) := fun u v hu hv ↦ by
        rw [norm_mul]; simpa using mul_le_mul hu hv (norm_nonneg _) zero_le_one
      have hsq : ∀ u : ℚ_[p], ‖u‖ ≤ (p : ℝ) ^ N →
          ‖u ^ 2‖ ≤ (p : ℝ) ^ (2 * N) := fun u hu ↦ by
        rw [norm_pow, sq, h2N]
        exact mul_le_mul hu hu (norm_nonneg _) (pow_nonneg (zero_le_one.trans hp1.le) _)
      refine ⟨by rw [norm_div, hdet, div_one, sub_eq_add_neg]
                 exact (Padic.nonarchimedean _ _).trans (max_le (hm1 d _ hd hx)
                   (by rw [norm_neg]; exact hm1 c _ hc hs2)),
        (Padic.nonarchimedean _ _).trans (max_le (by rw [norm_div, hdet, div_one]; exact hs1) (by
          rw [norm_div, norm_pow, hdet, one_pow, div_one, sub_eq_add_neg]
          refine (Padic.nonarchimedean _ _).trans (max_le
            ((Padic.nonarchimedean _ _).trans (max_le (hm2N _ _ (hm2 b d hb hd) (hsq _ hx)) (by
              rw [norm_neg, mul_assoc (2 * b * c)]
              exact hm2N _ _ (hm2 _ _ (hm2 _ _ hpadic2 hb) hc) (by
                rw [norm_mul, h2N]
                exact mul_le_mul hx hs2 (norm_nonneg _)
                  (pow_nonneg (zero_le_one.trans hp1.le) _)))))
            (hm2N _ _ (hm2 a c ha hc) (hsq _ hs2))))),
        by rw [norm_div, hdet, div_one, sub_eq_add_neg]
           exact (Padic.nonarchimedean _ _).trans (max_le (hm1 a _ ha hs2)
             (by rw [norm_neg]; exact hm1 b _ hb hx))⟩
    let act : ((Fin (p ^ N) × Fin (p ^ (2 * N))) × Fin (p ^ N)) →
        ((Fin (p ^ N) × Fin (p ^ (2 * N))) × Fin (p ^ N)) := fun t ↦
      have hbd := hstep t
      let mx := Classical.choose ((satakePadicRep_existsUnique N).2.2 _ hbd.1).exists
      let dx := satakePadicRep p N mx -
        (d * satakePadicRep p N t.1.1 - c * satakePadicRep p N t.2) / (a * d - b * c)
      let m2 := Classical.choose ((satakePadicRep_existsUnique N).2.2 _ hbd.2.2).exists
      have hdx : ‖dx‖ ≤ 1 := by
        have h := Classical.choose_spec ((satakePadicRep_existsUnique N).2.2 _ hbd.1).exists
        rwa [show dx = -((d * satakePadicRep p N t.1.1 - c * satakePadicRep p N t.2) /
          (a * d - b * c) - satakePadicRep p N mx) by ring, norm_neg]
      have hs1' : ‖(satakePadicRep p (2 * N) t.1.2 / (a * d - b * c) +
          (b * d * satakePadicRep p N t.1.1 ^ 2 -
            2 * b * c * satakePadicRep p N t.1.1 * satakePadicRep p N t.2 +
            a * c * satakePadicRep p N t.2 ^ 2) / (a * d - b * c) ^ 2) -
          2 * dx * ((a * satakePadicRep p N t.2 - b * satakePadicRep p N t.1.1) /
            (a * d - b * c))‖ ≤ (p : ℝ) ^ (2 * N) := by
        rw [sub_eq_add_neg]; refine (Padic.nonarchimedean _ _).trans (max_le hbd.2.1 ?_)
        rw [norm_neg, norm_mul, norm_mul]
        have h2dx : ‖(2 : ℚ_[p])‖ * ‖dx‖ ≤ 1 :=
          le_trans (mul_le_mul hpadic2 hdx (norm_nonneg _) zero_le_one) (by norm_num)
        have hbd2 : ‖(a * satakePadicRep p N t.2 - b * satakePadicRep p N t.1.1) /
            (a * d - b * c)‖ ≤ (p : ℝ) ^ (2 * N) :=
          le_trans hbd.2.2 (pow_le_pow_right₀ hp1.le (show N ≤ 2 * N by omega))
        exact le_trans (mul_le_mul h2dx hbd2 (norm_nonneg _) zero_le_one) (by rw [one_mul])
      ((mx, Classical.choose ((satakePadicRep_existsUnique (2 * N)).2.2 _ hs1').exists), m2)
    have hact_spec : ∀ t, ∃ k ∈ cartanCompactSubgroup p,
        R * cartanUnipMat (satakePadicRep p N t.1.1) (satakePadicRep p (2 * N) t.1.2)
          (satakePadicRep p N t.2) 0 =
        cartanUnipMat (satakePadicRep p N (act t).1.1) (satakePadicRep p (2 * N) (act t).1.2)
          (satakePadicRep p N (act t).2) 0 * k := by
      intro t
      have hbd := hstep t
      let xp := (d * satakePadicRep p N t.1.1 - c * satakePadicRep p N t.2) / (a * d - b * c)
      let s2p := (a * satakePadicRep p N t.2 - b * satakePadicRep p N t.1.1) / (a * d - b * c)
      let s1p := satakePadicRep p (2 * N) t.1.2 / (a * d - b * c) +
        (b * d * satakePadicRep p N t.1.1 ^ 2 -
          2 * b * c * satakePadicRep p N t.1.1 * satakePadicRep p N t.2 +
          a * c * satakePadicRep p N t.2 ^ 2) / (a * d - b * c) ^ 2
      have h1 : ‖xp - satakePadicRep p N (act t).1.1‖ ≤ 1 :=
        Classical.choose_spec ((satakePadicRep_existsUnique N).2.2 _ hbd.1).exists
      have h2 : ‖s2p - satakePadicRep p N (act t).2‖ ≤ 1 :=
        Classical.choose_spec ((satakePadicRep_existsUnique N).2.2 _ hbd.2.2).exists
      let dx := satakePadicRep p N (act t).1.1 - xp
      have hdx : ‖dx‖ ≤ 1 := by
        rwa [show dx = -(xp - satakePadicRep p N (act t).1.1) by ring, norm_neg]
      have hs1' : ‖s1p - 2 * dx * s2p‖ ≤ (p : ℝ) ^ (2 * N) := by
        rw [sub_eq_add_neg]; refine (Padic.nonarchimedean _ _).trans (max_le hbd.2.1 ?_)
        rw [norm_neg, norm_mul, norm_mul]
        have h2dx : ‖(2 : ℚ_[p])‖ * ‖dx‖ ≤ 1 :=
          le_trans (mul_le_mul hpadic2 hdx (norm_nonneg _) zero_le_one) (by norm_num)
        have hbd2 : ‖s2p‖ ≤ (p : ℝ) ^ (2 * N) :=
          le_trans hbd.2.2 (pow_le_pow_right₀ hp1.le (show N ≤ 2 * N by omega))
        exact le_trans (mul_le_mul h2dx hbd2 (norm_nonneg _) zero_le_one) (by rw [one_mul])
      have h3 : ‖(s1p - 2 * dx * s2p) - satakePadicRep p (2 * N) (act t).1.2‖ ≤ 1 :=
        Classical.choose_spec ((satakePadicRep_existsUnique (2 * N)).2.2 _ hs1').exists
      let u0 := cartanUnipMat dx (satakePadicRep p (2 * N) (act t).1.2 - (s1p - 2 * dx * s2p))
        (satakePadicRep p N (act t).2 - s2p) 0
      have hu0 : u0 ∈ cartanCompactSubgroup p := (cartanUnipMat_mem_compact_iff _ _ _ _).mpr
        ⟨hdx, by rwa [show satakePadicRep p (2 * N) (act t).1.2 - (s1p - 2 * dx * s2p) =
            -((s1p - 2 * dx * s2p) - satakePadicRep p (2 * N) (act t).1.2) by ring, norm_neg],
         by rwa [show satakePadicRep p N (act t).2 - s2p =
            -(s2p - satakePadicRep p N (act t).2) by ring, norm_neg], by simp⟩
      refine ⟨u0⁻¹ * R,
        (cartanCompactSubgroup p).mul_mem ((cartanCompactSubgroup p).inv_mem hu0) hRmem, ?_⟩
      have hconj : R * cartanUnipMat (satakePadicRep p N t.1.1) (satakePadicRep p (2 * N) t.1.2)
          (satakePadicRep p N t.2) 0 * R⁻¹ = cartanUnipMat xp s1p s2p 0 :=
        satakeKlingenMat_conj_u2 a b c d (satakePadicRep p N t.1.1)
          (satakePadicRep p (2 * N) t.1.2) (satakePadicRep p N t.2) hdnz
      have hprod : cartanUnipMat xp s1p s2p 0 * u0 =
          cartanUnipMat (satakePadicRep p N (act t).1.1) (satakePadicRep p (2 * N) (act t).1.2)
            (satakePadicRep p N (act t).2) 0 := by
        rw [(cartanUnipMat_laws xp s1p s2p 0 _ _ _ 0).2.1]
        dsimp only [dx]; congr 1 <;> ring
      calc R * cartanUnipMat (satakePadicRep p N t.1.1) (satakePadicRep p (2 * N) t.1.2)
            (satakePadicRep p N t.2) 0
          = (R * cartanUnipMat (satakePadicRep p N t.1.1) (satakePadicRep p (2 * N) t.1.2)
              (satakePadicRep p N t.2) 0 * R⁻¹) * R := by group
        _ = cartanUnipMat xp s1p s2p 0 * R := by rw [hconj]
        _ = (cartanUnipMat xp s1p s2p 0 * u0) * (u0⁻¹ * R) := by group
        _ = _ := by rw [hprod]
    have hact_inj : Function.Injective act := by
      intro t1 t2 heq
      rcases hact_spec t1 with ⟨k1, hk1, h1⟩; rcases hact_spec t2 with ⟨k2, hk2, h2⟩
      rw [heq] at h1
      have hmem : (cartanUnipMat (satakePadicRep p N t1.1.1) (satakePadicRep p (2 * N) t1.1.2)
          (satakePadicRep p N t1.2) 0)⁻¹ *
          cartanUnipMat (satakePadicRep p N t2.1.1) (satakePadicRep p (2 * N) t2.1.2)
            (satakePadicRep p N t2.2) 0 ∈ cartanCompactSubgroup p := by
        have hEq : (cartanUnipMat (satakePadicRep p N t1.1.1) (satakePadicRep p (2 * N) t1.1.2)
            (satakePadicRep p N t1.2) 0)⁻¹ *
            cartanUnipMat (satakePadicRep p N t2.1.1) (satakePadicRep p (2 * N) t2.1.2)
              (satakePadicRep p N t2.2) 0 = k1⁻¹ * k2 := by
          have hrel : R * cartanUnipMat (satakePadicRep p N t1.1.1)
              (satakePadicRep p (2 * N) t1.1.2) (satakePadicRep p N t1.2) 0 * k1⁻¹ =
              R * cartanUnipMat (satakePadicRep p N t2.1.1) (satakePadicRep p (2 * N) t2.1.2)
                (satakePadicRep p N t2.2) 0 * k2⁻¹ := by rw [h1, h2]; group
          calc _ = (R * cartanUnipMat (satakePadicRep p N t1.1.1)
                (satakePadicRep p (2 * N) t1.1.2) (satakePadicRep p N t1.2) 0)⁻¹ *
                (R * cartanUnipMat (satakePadicRep p N t2.1.1) (satakePadicRep p (2 * N) t2.1.2)
                  (satakePadicRep p N t2.2) 0 * k2⁻¹ * k2) := by group
            _ = (R * cartanUnipMat (satakePadicRep p N t1.1.1) (satakePadicRep p (2 * N) t1.1.2)
                (satakePadicRep p N t1.2) 0)⁻¹ *
                (R * cartanUnipMat (satakePadicRep p N t1.1.1) (satakePadicRep p (2 * N) t1.1.2)
                  (satakePadicRep p N t1.2) 0 * k1⁻¹ * k2) := by rw [← hrel]
            _ = k1⁻¹ * k2 := by group
        rw [hEq]
        exact (cartanCompactSubgroup p).mul_mem ((cartanCompactSubgroup p).inv_mem hk1) hk2
      rw [(cartanUnipMat_laws _ _ _ 0 0 0 0 0).2.2,
        (cartanUnipMat_laws _ _ _ _ _ _ _ 0).2.1, cartanUnipMat_mem_compact_iff] at hmem
      have e1 : t1.1.1 = t2.1.1 := ((satakePadicRep_existsUnique N).2.1 _ _).mp (by
        have h := hmem.1; rwa [show -satakePadicRep p N t1.1.1 + satakePadicRep p N t2.1.1 =
          -(satakePadicRep p N t1.1.1 - satakePadicRep p N t2.1.1) by ring, norm_neg] at h)
      rcases t1 with ⟨⟨x1, a1⟩, b1⟩; rcases t2 with ⟨⟨x2, a2⟩, b2⟩
      dsimp only at e1; subst e1
      have e3 : b1 = b2 := ((satakePadicRep_existsUnique N).2.1 _ _).mp (by
        have h := hmem.2.2.1
        simp only [mul_zero, add_zero, neg_zero, sub_zero] at h
        rwa [show -satakePadicRep p N b1 + satakePadicRep p N b2 =
          -(satakePadicRep p N b1 - satakePadicRep p N b2) by ring, norm_neg] at h)
      subst e3
      have e2 : a1 = a2 := ((satakePadicRep_existsUnique (2 * N)).2.1 _ _).mp (by
        have h := hmem.2.1
        simp only [mul_zero, add_zero, neg_zero] at h
        rwa [show -(satakePadicRep p (2 * N) a1 +
            2 * satakePadicRep p N x1 * satakePadicRep p N b1) -
          2 * satakePadicRep p N x1 * -satakePadicRep p N b1 + satakePadicRep p (2 * N) a2 =
          -(satakePadicRep p (2 * N) a1 - satakePadicRep p (2 * N) a2) by ring, norm_neg] at h)
      subst e2; rfl
    have hbij : Function.Bijective act := Finite.injective_iff_bijective.mp hact_inj
    rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type', ← Fintype.sum_prod_type',
      ← Fintype.sum_prod_type']
    refine Fintype.sum_bijective act hbij _ _ fun t ↦ ?_
    rcases hact_spec t with ⟨k, hk, heq⟩
    rw [mul_assoc, heq, ← mul_assoc]
    simpa [one_mul] using f.biInv 1 (cartanCompactSubgroup p).one_mem k hk _
  have hF_left : ∀ (L : CartanGSp4 ℚ_[p]), L ∈ cartanCompactSubgroup p →
      ∀ (g : CartanGSp4 ℚ_[p]),
      (∑ mx : Fin (p ^ N), ∑ m1 : Fin (p ^ (2 * N)), ∑ m2 : Fin (p ^ N),
        f.toFun (L * g * cartanUnipMat (satakePadicRep p N mx)
          (satakePadicRep p (2 * N) m1) (satakePadicRep p N m2) 0)) =
      ∑ mx : Fin (p ^ N), ∑ m1 : Fin (p ^ (2 * N)), ∑ m2 : Fin (p ^ N),
        f.toFun (g * cartanUnipMat (satakePadicRep p N mx)
          (satakePadicRep p (2 * N) m1) (satakePadicRep p N m2) 0) := fun L hL g ↦ by
    refine Finset.sum_congr rfl fun mx _ ↦ Finset.sum_congr rfl fun m1 _ ↦
      Finset.sum_congr rfl fun m2 _ ↦ ?_
    rw [mul_assoc]; simpa [mul_one] using f.biInv L hL 1 (cartanCompactSubgroup p).one_mem _
  have h_swap : F (w.c - w.b) w.b 0 = F w.b (w.c - w.b) 0 := by
    have hS : satakeKlingenMat (0 : ℚ_[p]) 1 (-1) 0 (by norm_num) ∈ cartanCompactSubgroup p :=
      satakeKlingenMat_mem_compact (by simp) (by simp) (by simp) (by simp) (by norm_num)
    have hmat : satakeKlingenMat (0 : ℚ_[p]) 1 (-1) 0 (by norm_num) *
        cartanCocharMat p ⟨w.a, w.c - w.b, (w.c - w.b) + w.b⟩ *
        satakeKlingenMat (0 : ℚ_[p]) (-1) 1 0 (by norm_num) =
        cartanCocharMat p ⟨w.a, w.b, w.b + (w.c - w.b)⟩ := by
      ext1
      · ext i j
        simp only [cartanGSp4_mul_mat, Matrix.mul_apply, Fin.sum_univ_four, satakeKlingenMat,
          cartanCocharMat_mat_apply, cartanMat4_apply]
        fin_cases i <;> fin_cases j <;> simp [cartanVec4_eval]
      · ext; simp [cartanGSp4_mul_sim, satakeKlingenMat, cartanCocharMat_sim]
    have hu0 : cartanUnipMat (0 : ℚ_[p]) 0 0 0 = 1 :=
      (cartanUnipMat_laws (0 : ℚ_[p]) 0 0 0 0 0 0 0).1
    dsimp only [F]; rw [hu0, mul_one, mul_one, ← hmat,
      hF_conj _ 0 (-1) 1 0 (by simp) (by simp) (by simp) (by simp) (by norm_num), hF_left _ hS]
  have h_small : ∀ s3 : ℚ_[p], ‖s3‖ ≤ (p : ℝ) ^ (w.b - (w.c - w.b)).toNat →
      F w.b (w.c - w.b) s3 = F w.b (w.c - w.b) 0 := by
    intro s3 hs3
    let t := -((cartanPrimeUnit p ^ (2 * w.b - w.c) : ℚ_[p]ˣ) : ℚ_[p]) * s3
    have ht : ‖t‖ ≤ 1 := by
      simp only [t, norm_mul, norm_neg, cartan_norm_primeUnit_zpow]
      have hd : ((w.b - (w.c - w.b)).toNat : ℤ) = 2 * w.b - w.c := by
        rw [Int.toNat_of_nonneg (by omega)]; ring
      calc (p : ℝ) ^ (-(2 * w.b - w.c)) * ‖s3‖
          ≤ (p : ℝ) ^ (-(2 * w.b - w.c)) * (p : ℝ) ^ (w.b - (w.c - w.b)).toNat :=
            mul_le_mul_of_nonneg_left hs3 (zpow_nonneg (zero_le_one.trans hp1.le) _)
        _ = 1 := by rw [← zpow_natCast, hd, ← zpow_add₀ (zero_lt_one.trans hp1).ne',
            neg_add_cancel, zpow_zero]
    have hLmem : satakeKlingenMat 1 t 0 1 (by norm_num) ∈ cartanCompactSubgroup p :=
      satakeKlingenMat_mem_compact (by simp) ht (by simp) (by simp) (by norm_num)
    have hmat : satakeKlingenMat 1 t 0 1 (by norm_num) *
        (cartanCocharMat p ⟨w.a, w.b, w.b + (w.c - w.b)⟩ * cartanUnipMat 0 0 0 s3) =
        cartanCocharMat p ⟨w.a, w.b, w.b + (w.c - w.b)⟩ * cartanUnipMat 0 0 0 0 := by
      have hdiag : (cartanCocharMat p ⟨w.a, w.b, w.b + (w.c - w.b)⟩).mat =
          Matrix.diagonal (cartanVec4
            ((cartanPrimeUnit p ^ w.a : ℚ_[p]ˣ) : ℚ_[p])
            ((cartanPrimeUnit p ^ w.b : ℚ_[p]ˣ) : ℚ_[p])
            ((cartanPrimeUnit p ^ (w.b + (w.c - w.b) - w.a) : ℚ_[p]ˣ) : ℚ_[p])
            ((cartanPrimeUnit p ^ (w.b + (w.c - w.b) - w.b) : ℚ_[p]ˣ) : ℚ_[p])) := by
        ext i j; simp only [cartanCocharMat_mat_apply, Matrix.diagonal_apply]
      have he : ((cartanPrimeUnit p ^ (2 * w.b - w.c) : ℚ_[p]ˣ) : ℚ_[p]) *
          ((cartanPrimeUnit p ^ (w.b + (w.c - w.b) - w.b) : ℚ_[p]ˣ) : ℚ_[p]) =
          ((cartanPrimeUnit p ^ w.b : ℚ_[p]ˣ) : ℚ_[p]) := by
        rw [← Units.val_mul, ← zpow_add]; congr 2; ring
      ext1
      · simp only [cartanGSp4_mul_mat, hdiag, t]
        exact satakeKlingenMat_small_mat_eq s3 _ _ _ _ _ he
      · ext; simp [cartanGSp4_mul_sim, satakeKlingenMat, cartanCocharMat_sim, cartanUnipMat_sim]
    dsimp only [F]; rw [← hF_left _ hLmem, hmat]
  have h_large : ∀ (a b : ℤ) (k : ℕ) (s3 : ℚ_[p]), 1 ≤ k → a ≤ b + k →
      ‖s3‖ = (p : ℝ) ^ k → F a b s3 = F (a - k) (b + k) 0 := by
    intro a b k s3 hk hab hs3
    have hsn : s3 ≠ 0 := norm_ne_zero_iff.mp (by rw [hs3]; positivity)
    rcases cartan_padic_factor_unit hsn with ⟨e, ε, hε_norm, hseq⟩
    have he_eq : e = -(k : ℤ) := by
      have h1 : ‖s3‖ = (p : ℝ) ^ (-e) := by
        rw [hseq, norm_mul, cartan_norm_primeUnit_zpow, hε_norm, mul_one]
      rw [hs3, ← zpow_natCast] at h1
      have := (zpow_right_strictMono₀ hp1).injective h1; omega
    subst he_eq
    let uε : ℚ_[p] := (ε : ℚ_[p])
    have hseq' : s3 = ((cartanPrimeUnit p ^ (-(k : ℤ)) : ℚ_[p]ˣ) : ℚ_[p]) * uε := hseq
    have hε_nz : uε ≠ 0 := ε.ne_zero
    have hεi_norm : ‖uε⁻¹‖ = 1 := by
      rw [norm_inv, show ‖uε‖ = 1 from hε_norm, inv_one]
    let pk : ℚ_[p] := ((cartanPrimeUnit p ^ (k : ℤ) : ℚ_[p]ˣ) : ℚ_[p])
    let p_exp : ℚ_[p] := ((cartanPrimeUnit p ^ (b - a + (k : ℤ)) : ℚ_[p]ˣ) : ℚ_[p])
    have hpk_le : ‖pk‖ ≤ 1 := by
      rw [show ‖pk‖ = (p : ℝ) ^ (-(k : ℤ)) from cartan_norm_primeUnit_zpow p k]
      exact zpow_le_one_of_nonpos₀ hp1.le (by omega)
    have hpexp_le : ‖p_exp‖ ≤ 1 := by
      rw [show ‖p_exp‖ = (p : ℝ) ^ (-(b - a + (k : ℤ))) from
        cartan_norm_primeUnit_zpow p (b - a + (k : ℤ))]
      exact zpow_le_one_of_nonpos₀ hp1.le (by omega)
    have hLdet : ‖(1 : ℚ_[p]) * 1 - 0 * (-uε⁻¹ * p_exp)‖ = 1 := by simp
    have hRdet : ‖(0 : ℚ_[p]) * (-uε⁻¹ * pk) - 1 * uε⁻¹‖ = 1 := by simp [hεi_norm]
    have hDdet : ‖(1 : ℚ_[p]) * (-uε⁻¹) - 0 * 0‖ = 1 := by simp [hεi_norm]
    have hLmem : satakeKlingenMat 1 0 (-uε⁻¹ * p_exp) 1
        (norm_ne_zero_iff.mp (by rw [hLdet]; norm_num)) ∈ cartanCompactSubgroup p :=
      satakeKlingenMat_mem_compact (by simp) (by simp)
        (by rw [norm_mul, norm_neg, hεi_norm, one_mul]; exact hpexp_le) (by simp) hLdet
    have hDmem : satakeKlingenMat 1 0 0 (-uε⁻¹)
        (norm_ne_zero_iff.mp (by rw [hDdet]; norm_num)) ∈ cartanCompactSubgroup p :=
      satakeKlingenMat_mem_compact (by simp) (by simp) (by simp)
        (by rw [norm_neg]; exact hεi_norm.le) hDdet
    have hmat : satakeKlingenMat 1 0 (-uε⁻¹ * p_exp) 1
          (norm_ne_zero_iff.mp (by rw [hLdet]; norm_num)) *
        (cartanCocharMat p ⟨w.a, a, a + b⟩ * cartanUnipMat 0 0 0 s3) *
        satakeKlingenMat 0 1 uε⁻¹ (-uε⁻¹ * pk)
          (norm_ne_zero_iff.mp (by rw [hRdet]; norm_num)) =
        satakeKlingenMat 1 0 0 (-uε⁻¹)
          (norm_ne_zero_iff.mp (by rw [hDdet]; norm_num)) *
        (cartanCocharMat p ⟨w.a, a - k, (a - k) + (b + k)⟩ * cartanUnipMat 0 0 0 0) := by
      have hdiag : ∀ u : CartanCochar, (cartanCocharMat p u).mat = Matrix.diagonal (cartanVec4
          ((cartanPrimeUnit p ^ u.a : ℚ_[p]ˣ) : ℚ_[p])
          ((cartanPrimeUnit p ^ u.b : ℚ_[p]ˣ) : ℚ_[p])
          ((cartanPrimeUnit p ^ (u.c - u.a) : ℚ_[p]ˣ) : ℚ_[p])
          ((cartanPrimeUnit p ^ (u.c - u.b) : ℚ_[p]ˣ) : ℚ_[p])) := fun u ↦ by
        ext i j; simp only [cartanCocharMat_mat_apply, Matrix.diagonal_apply]
      have hp12 : ((cartanPrimeUnit p ^ a : ℚ_[p]ˣ) : ℚ_[p]) *
          ((cartanPrimeUnit p ^ (-(k : ℤ)) : ℚ_[p]ˣ) : ℚ_[p]) =
          ((cartanPrimeUnit p ^ (a - k) : ℚ_[p]ˣ) : ℚ_[p]) := by
        rw [← Units.val_mul, ← zpow_add, ← sub_eq_add_neg]
      have hp34 : ((cartanPrimeUnit p ^ (-(k : ℤ)) : ℚ_[p]ˣ) : ℚ_[p]) * pk = 1 := by
        simp only [pk]
        rw [← Units.val_mul, ← zpow_add, neg_add_cancel, zpow_zero, Units.val_one]
      have hp56 : ((cartanPrimeUnit p ^ (a + b - a) : ℚ_[p]ˣ) : ℚ_[p]) * pk =
          ((cartanPrimeUnit p ^ ((a - k) + (b + k) - (a - k)) : ℚ_[p]ˣ) : ℚ_[p]) := by
        simp only [pk]; rw [← Units.val_mul, ← zpow_add]; congr 2; ring
      have hp78 : p_exp * ((cartanPrimeUnit p ^ (a - k) : ℚ_[p]ˣ) : ℚ_[p]) =
          ((cartanPrimeUnit p ^ (a + b - a) : ℚ_[p]ˣ) : ℚ_[p]) := by
        simp only [p_exp]; rw [← Units.val_mul, ← zpow_add]; congr 2; ring
      have hpab1 : (a - (k : ℤ)) + (b + (k : ℤ)) - w.a = a + b - w.a := by ring
      ext1
      · simp only [cartanGSp4_mul_mat, hdiag, hseq', hpab1]
        exact satakeKlingenMat_large_mat_eq uε _ _ _ _ pk _ p_exp _ _
          hε_nz hp12 hp34 hp56 hp78
      · ext
        simp only [cartanGSp4_mul_sim, satakeKlingenMat, cartanCocharMat_sim, cartanUnipMat_sim,
          Units.val_mul, Units.val_mk0, Units.val_one]
        have hsum : (a - (k : ℤ)) + (b + (k : ℤ)) = a + b := by ring
        rw [hsum]; ring
    dsimp only [F]
    rw [← hF_left _ hLmem,
      ← hF_conj _ 0 1 uε⁻¹ (-uε⁻¹ * pk) (by simp) (by simp) hεi_norm.le
        (by rw [norm_mul, norm_neg, hεi_norm, one_mul]; exact hpk_le) hRdet,
      hmat, hF_left _ hDmem]
  have hB_fn : ∀ u v : ℤ, ∀ s3 : ℚ_[p],
      F u v s3 ≠ 0 → ‖s3‖ ≤ (p : ℝ) ^ N := by
    intro u v s3 hne
    have hex : ∃ mx : Fin (p ^ N), ∃ m1 : Fin (p ^ (2 * N)), ∃ m2 : Fin (p ^ N),
        f.toFun (cartanCocharMat p ⟨w.a, u, u + v⟩ * cartanUnipMat 0 0 0 s3 *
          cartanUnipMat (satakePadicRep p N mx) (satakePadicRep p (2 * N) m1)
            (satakePadicRep p N m2) 0) ≠ 0 := by
      by_contra hall; push Not at hall; exact hne (by simp [F, hall])
    rcases hex with ⟨mx, m1, m2, hm⟩
    rw [mul_assoc, (cartanUnipMat_laws 0 0 0 s3 _ _ _ 0).2.1] at hm
    simp only [add_zero] at hm
    exact le_trans (hB_mon _ _ _ _ _ hm).2.2.2 (pow_le_pow_right₀ hp1.le (by omega))
  have hsym := satake_gl2_symm F N w.b (w.c - w.b) hle
    (hB_fn w.b (w.c - w.b))
    (by rw [show w.b - (w.c - w.b) = 2 * w.b - w.c by ring]; exact hB_big.trans (by omega))
    h_swap h_small h_large
  have hw_eq : w = ⟨w.a, w.b, w.c⟩ := by ext <;> rfl
  have hs2_eq : CartanWeyl.s2 • w = ⟨w.a, w.c - w.b, w.c⟩ := by
    ext <;> simp [cartanWeyl_smul_eval]
  rw [hs2_eq, hF_box (w.c - w.b) w.b (by omega), hw_eq, hF_box w.b (w.c - w.b) (by omega), hsym]

/-- The Satake transform maps $\mathcal{H}(\mathrm{GSp}_4(\mathbb{Q}_p), K_p)$ into the
$W(C_2)$-invariant subalgebra $\mathbb{Q}[X_0^{\pm 1}, X_1^{\pm 1}, X_2^{\pm 1}]^{W(C_2)}$. -/
theorem satakeTransform_weyl_invariant (p : ℕ) [Fact p.Prime] (f : GSp4Hecke p) :
    satakeTransform p f ∈ satakeInvariantSubalgebra ℚ := by
  rw [satakeInvariantSubalgebra_mem_iff]
  have hs1 : satakeWeylAct ℚ .s1 (satakeTransform p f) = satakeTransform p f := by
    apply AddMonoidAlgebra.ext; ext w
    rw [(satakeWeylAct_single_coeff ℚ .s1 w 0 _).2.2,
      satakeTransform_coeff, satakeTransform_coeff]
    have hinv : (CartanWeyl.s1)⁻¹ = .s1 := by simp [cartanWeyl_length_inv_eval]
    rw [hinv]; exact satakeCoeff_s1_inv f w
  have hs2 : satakeWeylAct ℚ .s2 (satakeTransform p f) = satakeTransform p f := by
    apply AddMonoidAlgebra.ext; ext w
    rw [(satakeWeylAct_single_coeff ℚ .s2 w 0 _).2.2,
      satakeTransform_coeff, satakeTransform_coeff]
    have hinv : (CartanWeyl.s2)⁻¹ = .s2 := by simp [cartanWeyl_length_inv_eval]
    rw [hinv]; exact satakeCoeff_s2_inv f w
  have hcomp : ∀ w1 w2 : CartanWeyl,
      satakeWeylAct ℚ w1 (satakeTransform p f) = satakeTransform p f →
      satakeWeylAct ℚ w2 (satakeTransform p f) = satakeTransform p f →
      satakeWeylAct ℚ (w1 * w2) (satakeTransform p f) =
        satakeTransform p f := fun w1 w2 h1 h2 ↦ by
    rw [(satakeWeylAct_mul ℚ w1 w2 _).2, h2, h1]
  have hs12 : satakeWeylAct ℚ .s12 (satakeTransform p f) = satakeTransform p f :=
    hcomp .s1 .s2 hs1 hs2
  have hs21 : satakeWeylAct ℚ .s21 (satakeTransform p f) = satakeTransform p f :=
    hcomp .s2 .s1 hs2 hs1
  have hs121 : satakeWeylAct ℚ .s121 (satakeTransform p f) = satakeTransform p f :=
    hcomp .s12 .s1 hs12 hs1
  have hs212 : satakeWeylAct ℚ .s212 (satakeTransform p f) = satakeTransform p f :=
    hcomp .s21 .s2 hs21 hs2
  have hw0 : satakeWeylAct ℚ .w0 (satakeTransform p f) = satakeTransform p f :=
    hcomp .s121 .s2 hs121 hs2
  intro w; cases w
  · exact (satakeWeylAct_mul ℚ .e .e _).1
  · exact hs1
  · exact hs2
  · exact hs12
  · exact hs21
  · exact hs121
  · exact hs212
  · exact hw0

end KlingenDescent

/-! ### 3. Triangularity, Leading Term, and the Satake Isomorphism -/

section SatakeIsomorphism

/-- Nonnegative dominance height $h(v) = 3 v.a + v.b - 2 v.c$ on dominant cocharacters
$v \in X_*(T)^+$. -/
def satakeHeight (v : CartanDomCochar) : ℕ :=
  (3 * v.val.a + v.val.b - 2 * v.val.c).toNat

/-- Upper-triangularity of $\mathcal{S}(\mathbf{1}_{K_p t_v K_p})$ on dominant cocharacters:
if $w \in X_*(T)^+$ has nonzero coefficient in $\mathcal{S}(\mathbf{1}_{K_p t_v K_p})$, then
$w.c = v.c$, $w.a \le v.a$, $w.a + w.b \le v.a + v.b$, and either $w = v$ or
$\mathrm{satakeHeight}(w) < \mathrm{satakeHeight}(v)$. -/
theorem satakeCoeff_dom_support {p : ℕ} [Fact p.Prime] {v w : CartanDomCochar}
    (hne : satakeCoeff p (gsp4HeckeBasis p v) w.val ≠ 0) :
    w.val.c = v.val.c ∧ w.val.a ≤ v.val.a ∧ w.val.a + w.val.b ≤ v.val.a + v.val.b ∧
      (w = v ∨ satakeHeight w < satakeHeight v) := by
  rw [satakeCoeff_eq] at hne
  have hsum := right_ne_zero_of_mul hne
  have hex : ∃ q : GSp4LeftCoset p,
      (if cartanIwasawaCochar p q = w.val then
        gsp4HeckeCoset (gsp4HeckeBasis p v) q else 0) ≠ 0 := by
    by_contra hall; push Not at hall; exact hsum (by simp [hall])
  rcases hex with ⟨q, hq⟩
  induction q using Quotient.inductionOn' with
  | h g =>
    have hqw : cartanIwasawaCochar p (g : GSp4LeftCoset p) = w.val := by
      by_contra hnot; exact hq (by simp [hnot])
    simp only [hqw, ↓reduceIte, (gsp4HeckeCoset_spec _ g).1, gsp4HeckeBasis_apply] at hq
    have hdomg : cartanDomInvariant p g = v := by by_contra hnot; exact hq (by simp [hnot])
    rcases (cartanIwasawaCocharG_spec p g).1 with ⟨x, s1, s2, s3, k, hk, hgeq⟩
    have hwg : cartanIwasawaCocharG p g = w.val := by
      rwa [← (cartanIwasawaCochar_laws p 0 0 0 0 0 g).1]
    rw [hwg] at hgeq
    have htu : cartanDomInvariant p (cartanCocharMat p w.val * cartanUnipMat x s1 s2 s3) = v := by
      have h1 := (cartanDomInvariant_laws p
        (cartanCocharMat p w.val * cartanUnipMat x s1 s2 s3)).2.2.1
        1 (cartanCompactSubgroup p).one_mem k hk
      rw [one_mul, ← hgeq, hdomg] at h1; exact h1.symm
    have hb := cartan_doubleCoset_iwasawa_bounds htu
    refine ⟨hb.1, hb.2.2.1, hb.2.2.2.2.2.1, ?_⟩
    by_cases heq : w = v
    · exact Or.inl heq
    · right
      unfold satakeHeight
      have hne_ab : w.val.a ≠ v.val.a ∨ w.val.b ≠ v.val.b := by
        by_contra hall; push Not at hall
        exact heq (CartanDomCochar.ext (by ext <;> [exact hall.1; exact hall.2; exact hb.1]))
      have hlt : 3 * w.val.a + w.val.b - 2 * w.val.c < 3 * v.val.a + v.val.b - 2 * v.val.c := by
        rcases hne_ab with ha | hb' <;> omega
      omega

/-- Exact leading coefficient of the Satake transform on a dominant basis element:
$[\mathcal{S}(\mathbf{1}_{K_p t_v K_p})](X^v) = p^{2 v.a + v.b - 3 v.c} \neq 0$. -/
theorem satakeCoeff_dom_leading {p : ℕ} [Fact p.Prime] (v : CartanDomCochar) :
    satakeCoeff p (gsp4HeckeBasis p v) v.val =
      (p : ℚ) ^ (2 * v.val.a + v.val.b - 3 * v.val.c) := by
  have hp : p.Prime := Fact.out
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
  have hdom := (cartanIsDominant_iff v.val).mp v.isDom
  let B : ℕ := (2 * v.val.a - v.val.c).toNat
  have hB : (B : ℤ) = 2 * v.val.a - v.val.c := Int.toNat_of_nonneg (by omega)
  have hB_bound : ∀ (x s1 s2 s3 : ℚ_[p]),
      (gsp4HeckeBasis p v).toFun (cartanCocharMat p v.val * cartanUnipMat x s1 s2 s3) ≠ 0 →
        ‖x‖ ≤ (p : ℝ) ^ B ∧ ‖s1‖ ≤ (p : ℝ) ^ (2 * B) ∧
        ‖s2‖ ≤ (p : ℝ) ^ B ∧ ‖s3‖ ≤ (p : ℝ) ^ B := fun x s1 s2 s3 hne ↦ by
    rw [gsp4HeckeBasis_apply] at hne
    have hinv : cartanDomInvariant p (cartanCocharMat p v.val * cartanUnipMat x s1 s2 s3) = v := by
      by_contra hnot; exact hne (by simp [hnot])
    have hb := cartan_doubleCoset_iwasawa_bounds hinv
    refine ⟨by rw [← zpow_natCast, hB]; exact hb.2.2.2.2.2.2.2.1,
      by rw [← zpow_natCast, Nat.cast_mul, Nat.cast_ofNat, hB,
           show 2 * (2 * v.val.a - v.val.c) = 4 * v.val.a - 2 * v.val.c by ring]
         exact hb.2.2.2.2.2.2.2.2.2.2,
      by rw [← zpow_natCast, hB]; exact hb.2.2.2.2.2.2.2.2.1,
      by rw [← zpow_natCast, hB]; exact hb.2.2.2.2.2.2.2.2.2.1⟩
  have hchar : ∀ (x s1 s2 s3 : ℚ_[p]),
      cartanDomInvariant p (cartanCocharMat p v.val * cartanUnipMat x s1 s2 s3) = v ↔
      ‖x‖ ≤ (p : ℝ) ^ (v.val.a - v.val.b).toNat ∧
      ‖s1‖ ≤ (p : ℝ) ^ (2 * v.val.a - v.val.c).toNat ∧
      ‖s2‖ ≤ (p : ℝ) ^ (v.val.a + v.val.b - v.val.c).toNat ∧
      ‖s3‖ ≤ (p : ℝ) ^ (2 * v.val.b - v.val.c).toNat := by
    intro x s1 s2 s3
    have e_ab : ((v.val.a - v.val.b).toNat : ℤ) = v.val.a - v.val.b :=
      Int.toNat_of_nonneg (by omega)
    have e_2a : ((2 * v.val.a - v.val.c).toNat : ℤ) = 2 * v.val.a - v.val.c :=
      Int.toNat_of_nonneg (by omega)
    have e_abc : ((v.val.a + v.val.b - v.val.c).toNat : ℤ) = v.val.a + v.val.b - v.val.c :=
      Int.toNat_of_nonneg (by omega)
    have e_2b : ((2 * v.val.b - v.val.c).toNat : ℤ) = 2 * v.val.b - v.val.c :=
      Int.toNat_of_nonneg (by omega)
    constructor
    · intro hinv
      rcases ((cartanDomInvariant_laws p _).2.1 v).mp hinv with ⟨k1, hk1, k2, hk2, heq⟩
      have hentry : ∀ i j : Fin 4,
          ‖(cartanCocharMat p v.val * cartanUnipMat x s1 s2 s3).mat i j‖ ≤
            (p : ℝ) ^ (v.val.a - v.val.c) := by
        rw [heq]; exact cartan_entry_norm_mul_compact hk1 hk2
          (zpow_nonneg (zero_le_one.trans hp1.le) _) (cartanCocharMat_entry_norm_le v.isDom)
      have hmin : ∀ i1 i2 j1 j2 : Fin 4,
          ‖cartanMinor2 (cartanCocharMat p v.val *
            cartanUnipMat x s1 s2 s3).mat i1 i2 j1 j2‖ ≤
            (p : ℝ) ^ (v.val.a + v.val.b - 2 * v.val.c) := by
        rw [heq]; exact cartan_minor2_norm_mul_compact hk1 hk2
          (cartanCocharMat_minor2_norm_le v.isDom)
      have hdiv : ∀ (e r : ℤ) (z : ℚ_[p]),
          (p : ℝ) ^ (-e) * ‖z‖ ≤ (p : ℝ) ^ r →
            ‖z‖ ≤ (p : ℝ) ^ (r + e) := fun e r z hz ↦ by
        have h1 := mul_le_mul_of_nonneg_left hz (zpow_pos (zero_lt_one.trans hp1) e).le
        rw [← mul_assoc, ← zpow_add₀ (zero_lt_one.trans hp1).ne', add_neg_cancel, zpow_zero,
          one_mul, ← zpow_add₀ (zero_lt_one.trans hp1).ne', add_comm] at h1; exact h1
      have hx : ‖x‖ ≤ (p : ℝ) ^ (v.val.a - v.val.b) := by
        have h := hentry 3 2
        simp only [cartanGSp4_mul_mat, Matrix.mul_apply, Fin.sum_univ_four,
          cartanCocharMat_mat_apply, cartanUnipMat_mat, cartanMat4_apply, cartanVec4_eval,
          ↓reduceIte, Fin.reduceEq, zero_mul, add_zero, zero_add, mul_neg, norm_neg, norm_mul,
          cartan_norm_primeUnit_zpow] at h
        have h1 := hdiv (v.val.c - v.val.b) (v.val.a - v.val.c) x h
        rwa [show v.val.a - v.val.c + (v.val.c - v.val.b) = v.val.a - v.val.b by ring] at h1
      have hs3 : ‖s3‖ ≤ (p : ℝ) ^ (2 * v.val.b - v.val.c) := by
        have h := hmin 1 2 2 3; rw [cartanMinor2_eq] at h
        simp only [cartanGSp4_mul_mat, Matrix.mul_apply, Fin.sum_univ_four,
          cartanCocharMat_mat_apply, cartanUnipMat_mat, cartanMat4_apply, cartanVec4_eval,
          ↓reduceIte, Fin.reduceEq, mul_zero, zero_mul, add_zero, zero_add, mul_one, zero_sub,
          norm_neg, norm_mul, cartan_norm_primeUnit_zpow] at h
        rw [mul_right_comm, ← zpow_add₀ (zero_lt_one.trans hp1).ne'] at h
        have h1 := hdiv (v.val.b + (v.val.c - v.val.a)) (v.val.a + v.val.b - 2 * v.val.c) s3 (by
          rwa [show -(v.val.b + (v.val.c - v.val.a)) = -v.val.b + -(v.val.c - v.val.a) by ring])
        rwa [show v.val.a + v.val.b - 2 * v.val.c + (v.val.b + (v.val.c - v.val.a)) =
          2 * v.val.b - v.val.c by ring] at h1
      have hs2 : ‖s2‖ ≤ (p : ℝ) ^ (v.val.a + v.val.b - v.val.c) := by
        have h := hmin 0 2 2 3; rw [cartanMinor2_eq] at h
        simp only [cartanGSp4_mul_mat, Matrix.mul_apply, Fin.sum_univ_four,
          cartanCocharMat_mat_apply, cartanUnipMat_mat, cartanMat4_apply, cartanVec4_eval,
          ↓reduceIte, Fin.reduceEq, mul_zero, zero_mul, add_zero, zero_add, mul_one, zero_sub,
          norm_neg, norm_mul, cartan_norm_primeUnit_zpow] at h
        rw [mul_right_comm, ← zpow_add₀ (zero_lt_one.trans hp1).ne'] at h
        have h23 := hdiv v.val.c (v.val.a + v.val.b - 2 * v.val.c) (s2 + x * s3) (by
          rwa [show -v.val.c = -v.val.a + -(v.val.c - v.val.a) by ring])
        rw [show v.val.a + v.val.b - 2 * v.val.c + v.val.c =
          v.val.a + v.val.b - v.val.c by ring] at h23
        have hxs3 : ‖-(x * s3)‖ ≤ (p : ℝ) ^ (v.val.a + v.val.b - v.val.c) := by
          rw [norm_neg, norm_mul]
          calc ‖x‖ * ‖s3‖
              ≤ (p : ℝ) ^ (v.val.a - v.val.b) * (p : ℝ) ^ (2 * v.val.b - v.val.c) :=
                mul_le_mul hx hs3 (norm_nonneg _) (zpow_nonneg (zero_le_one.trans hp1.le) _)
            _ = (p : ℝ) ^ (v.val.a + v.val.b - v.val.c) := by
                rw [← zpow_add₀ (zero_lt_one.trans hp1).ne']; congr 1; ring
        rw [show s2 = (s2 + x * s3) + -(x * s3) by ring]
        exact (Padic.nonarchimedean _ _).trans (max_le h23 hxs3)
      have hs1 : ‖s1‖ ≤ (p : ℝ) ^ (2 * v.val.a - v.val.c) := by
        let vw : CartanCochar := CartanWeyl.w0 • (-v.val)
        have hvw_dom : CartanIsDominant vw := (cartanIsDominant_iff vw).mpr (by
          simp only [vw, cartanWeyl_smul_eval, cartanCochar_neg_a, cartanCochar_neg_b,
            cartanCochar_neg_c]; omega)
        have hinv_eq : (cartanCocharMat p v.val * cartanUnipMat x s1 s2 s3)⁻¹ =
            (k2⁻¹ * (cartanWeylMat ℚ_[p] .w0)⁻¹) * cartanCocharMat p vw *
              (cartanWeylMat ℚ_[p] .w0 * k1⁻¹) := by
          have hwconj := cartanWeylMat_conj_cochar p .w0 (-v.val)
          rw [heq, mul_inv_rev, mul_inv_rev, ← (cartanCocharMat_hom p v.val 0).2.2.1]
          calc k2⁻¹ * (cartanCocharMat p (-v.val) * k1⁻¹)
              = (k2⁻¹ * (cartanWeylMat ℚ_[p] .w0)⁻¹) *
                (cartanWeylMat ℚ_[p] .w0 * cartanCocharMat p (-v.val) *
                  (cartanWeylMat ℚ_[p] .w0)⁻¹) *
                (cartanWeylMat ℚ_[p] .w0 * k1⁻¹) := by group
            _ = _ := by rw [hwconj]
        have h02 := cartan_entry_norm_mul_compact
          ((cartanCompactSubgroup p).mul_mem ((cartanCompactSubgroup p).inv_mem hk2)
            ((cartanCompactSubgroup p).inv_mem (cartanWeylMat_mem_compact .w0)))
          ((cartanCompactSubgroup p).mul_mem (cartanWeylMat_mem_compact .w0)
            ((cartanCompactSubgroup p).inv_mem hk1))
          (zpow_nonneg (zero_le_one.trans hp1.le) _) (cartanCocharMat_entry_norm_le hvw_dom) 0 2
        rw [← hinv_eq, mul_inv_rev, ← (cartanCocharMat_hom p v.val 0).2.2.1,
          (cartanUnipMat_laws x s1 s2 s3 0 0 0 0).2.2] at h02
        simp only [cartanGSp4_mul_mat, Matrix.mul_apply, Fin.sum_univ_four,
          cartanCocharMat_mat_apply, cartanUnipMat_mat, cartanMat4_apply, cartanVec4_eval,
          ↓reduceIte, Fin.reduceEq, mul_zero, add_zero, zero_add, norm_mul,
          cartan_norm_primeUnit_zpow, vw, cartanWeyl_smul_eval, cartanCochar_neg_a,
          cartanCochar_neg_b, cartanCochar_neg_c] at h02
        have hsimp : -(s1 + 2 * x * s2 + x ^ 2 * s3) + -x * -(s2 + x * s3) = -(s1 + x * s2) := by
          ring
        rw [hsimp, norm_neg, mul_comm] at h02
        have h12 := hdiv (-v.val.c - -v.val.a) (-v.val.c - -v.val.a - -v.val.c) (s1 + x * s2) h02
        rw [show -v.val.c - -v.val.a - -v.val.c + (-v.val.c - -v.val.a) =
          2 * v.val.a - v.val.c by ring] at h12
        have hxs2 : ‖-(x * s2)‖ ≤ (p : ℝ) ^ (2 * v.val.a - v.val.c) := by
          rw [norm_neg, norm_mul]
          calc ‖x‖ * ‖s2‖
              ≤ (p : ℝ) ^ (v.val.a - v.val.b) * (p : ℝ) ^ (v.val.a + v.val.b - v.val.c) :=
                mul_le_mul hx hs2 (norm_nonneg _) (zpow_nonneg (zero_le_one.trans hp1.le) _)
            _ = (p : ℝ) ^ (2 * v.val.a - v.val.c) := by
                rw [← zpow_add₀ (zero_lt_one.trans hp1).ne']; congr 1; ring
        rw [show s1 = (s1 + x * s2) + -(x * s2) by ring]
        exact (Padic.nonarchimedean _ _).trans (max_le h12 hxs2)
      refine ⟨by rw [← zpow_natCast, e_ab]; exact hx,
        by rw [← zpow_natCast, e_2a]; exact hs1,
        by rw [← zpow_natCast, e_abc]; exact hs2,
        by rw [← zpow_natCast, e_2b]; exact hs3⟩
    · rintro ⟨hx, hs1, hs2, hs3⟩
      rw [(cartanDomInvariant_laws p _).2.1 v]
      let u' := cartanCocharMat p v.val * cartanUnipMat x s1 s2 s3 * (cartanCocharMat p v.val)⁻¹
      have hu' : u' ∈ cartanCompactSubgroup p := by
        simp only [u', cartanCocharMat_conj_unipMat, cartanUnipMat_mem_compact_iff, norm_mul,
          cartan_norm_primeUnit_zpow]
        have hle1 : ∀ (k : ℕ) (e : ℤ) (z : ℚ_[p]),
            (k : ℤ) = e → ‖z‖ ≤ (p : ℝ) ^ k →
            (p : ℝ) ^ (-e) * ‖z‖ ≤ 1 := fun k e z hke hz ↦ by
          calc (p : ℝ) ^ (-e) * ‖z‖ ≤ (p : ℝ) ^ (-e) * (p : ℝ) ^ k :=
                mul_le_mul_of_nonneg_left hz (zpow_nonneg (zero_le_one.trans hp1.le) _)
            _ = 1 := by rw [← zpow_natCast, hke, ← zpow_add₀ (zero_lt_one.trans hp1).ne',
                neg_add_cancel, zpow_zero]
        exact ⟨hle1 _ _ _ e_ab hx, hle1 _ _ _ e_2a hs1,
          hle1 _ _ _ e_abc hs2, hle1 _ _ _ e_2b hs3⟩
      exact ⟨u', hu', 1, (cartanCompactSubgroup p).one_mem, by simp only [u']; group⟩
  rw [satake_coeff_eq_box_sum (gsp4HeckeBasis p v) v.val hB_bound]
  simp_rw [gsp4HeckeBasis_apply, hchar]
  have hcnt : ∀ (K j : ℕ), j ≤ K →
      (∑ m : Fin (p ^ K), if ‖satakePadicRep p K m‖ ≤ (p : ℝ) ^ j then (1 : ℚ) else 0) =
      (p : ℚ) ^ j := fun K j hjk ↦ by
    rw [← Finset.sum_filter, Finset.sum_const, satakePadicRep_card_le hjk, nsmul_eq_mul, mul_one,
      Nat.cast_pow]
  have hfactor : (∑ x : Fin (p ^ B), ∑ s1 : Fin (p ^ (2 * B)), ∑ s2 : Fin (p ^ B),
      ∑ s3 : Fin (p ^ B),
        if ‖satakePadicRep p B x‖ ≤ (p : ℝ) ^ (v.val.a - v.val.b).toNat ∧
           ‖satakePadicRep p (2 * B) s1‖ ≤ (p : ℝ) ^ (2 * v.val.a - v.val.c).toNat ∧
           ‖satakePadicRep p B s2‖ ≤ (p : ℝ) ^ (v.val.a + v.val.b - v.val.c).toNat ∧
           ‖satakePadicRep p B s3‖ ≤ (p : ℝ) ^ (2 * v.val.b - v.val.c).toNat
        then (1 : ℚ) else 0) =
      (p : ℚ) ^ (v.val.a - v.val.b).toNat * (p : ℚ) ^ (2 * v.val.a - v.val.c).toNat *
      (p : ℚ) ^ (v.val.a + v.val.b - v.val.c).toNat *
      (p : ℚ) ^ (2 * v.val.b - v.val.c).toNat := by
    have hsplit : ∀ (P1 P2 P3 P4 : Prop)
        [Decidable P1] [Decidable P2] [Decidable P3] [Decidable P4],
        (if P1 ∧ P2 ∧ P3 ∧ P4 then (1 : ℚ) else 0) =
        (if P1 then 1 else 0) * (if P2 then 1 else 0) * (if P3 then 1 else 0) *
          (if P4 then 1 else 0) := by
      intro P1 P2 P3 P4 _ _ _ _; by_cases h1 : P1 <;> by_cases h2 : P2 <;>
        by_cases h3 : P3 <;> by_cases h4 : P4 <;> simp [h1, h2, h3, h4]
    simp_rw [hsplit]
    simp_rw [← Finset.mul_sum, hcnt B (2 * v.val.b - v.val.c).toNat (by omega),
      ← Finset.sum_mul, ← Finset.mul_sum,
      hcnt B (v.val.a + v.val.b - v.val.c).toNat (by omega),
      ← Finset.sum_mul, ← Finset.mul_sum,
      hcnt (2 * B) (2 * v.val.a - v.val.c).toNat (by omega),
      ← Finset.sum_mul, hcnt B (v.val.a - v.val.b).toNat (by omega)]
  rw [hfactor]
  simp only [← zpow_natCast]
  rw [Int.toNat_of_nonneg (by omega), Int.toNat_of_nonneg (by omega),
    Int.toNat_of_nonneg (by omega), Int.toNat_of_nonneg (by omega)]
  repeat rw [← zpow_add₀ hp0]
  congr 1; ring

/-- Injectivity of the Satake transform $\mathcal{S} : \mathcal{H}(\mathrm{GSp}_4(\mathbb{Q}_p),
K_p) \to \mathbb{Q}[X_0^{\pm 1}, X_1^{\pm 1}, X_2^{\pm 1}]$. -/
theorem satakeTransform_injective (p : ℕ) [Fact p.Prime] :
    Function.Injective (satakeTransform p) := by
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  rw [injective_iff_map_eq_zero]
  intro f hf
  by_contra hne
  rcases gsp4Hecke_eq_sum_basis f with ⟨s, hfeq⟩
  let s' := s.filter fun v ↦ f.toFun (cartanCocharMat p v.val) ≠ 0
  have hs'_ne : s'.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    apply hne; rw [hfeq]
    refine Finset.sum_eq_zero fun v hv ↦ ?_
    have h0 : f.toFun (cartanCocharMat p v.val) = 0 := by
      by_contra h; exact Finset.notMem_empty v (hemp ▸ Finset.mem_filter.mpr ⟨hv, h⟩)
    rw [h0, zero_smul]
  rcases Finset.exists_max_image s' satakeHeight hs'_ne with ⟨vmax, hvmax, hmax⟩
  have hcoeff : (satakeTransform p f).coeff vmax.val = 0 := by rw [hf]; simp
  rw [hfeq, map_sum, satakeLaurent_coeff_sum] at hcoeff
  have hsingle : ∀ v ∈ s,
      (satakeTransform p (f.toFun (cartanCocharMat p v.val) •
        gsp4HeckeBasis p v)).coeff vmax.val =
      if v = vmax then
        f.toFun (cartanCocharMat p vmax.val) *
          (p : ℚ) ^ (2 * vmax.val.a + vmax.val.b - 3 * vmax.val.c)
      else 0 := by
    intro v hv
    rw [map_smul, AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_eq_mul,
      satakeTransform_coeff]
    by_cases hveq : v = vmax
    · subst hveq; rw [satakeCoeff_dom_leading]; simp
    · simp only [hveq, ↓reduceIte]
      by_cases hfv : f.toFun (cartanCocharMat p v.val) = 0
      · rw [hfv, zero_mul]
      · have hv' : v ∈ s' := Finset.mem_filter.mpr ⟨hv, hfv⟩
        have hsc0 : satakeCoeff p (gsp4HeckeBasis p v) vmax.val = 0 := by
          by_contra hsc
          rcases (satakeCoeff_dom_support hsc).2.2.2 with heq | hlt
          · exact hveq heq.symm
          · exact not_lt_of_ge (hmax v hv') hlt
        rw [hsc0, mul_zero]
  rw [Finset.sum_congr rfl hsingle, Finset.sum_ite_eq'] at hcoeff
  have hvmax_s : vmax ∈ s := (Finset.mem_filter.mp hvmax).1
  simp only [hvmax_s, ↓reduceIte] at hcoeff
  exact mul_ne_zero (Finset.mem_filter.mp hvmax).2 (zpow_ne_zero _ hp0) hcoeff

/-- Surjectivity of the Satake transform onto $W(C_2)$-invariant Laurent polynomials
$\mathbb{Q}[X_0^{\pm 1}, X_1^{\pm 1}, X_2^{\pm 1}]^{W(C_2)}$. -/
theorem satakeTransform_surjective (p : ℕ) [Fact p.Prime] {P : SatakeLaurent ℚ}
    (hP : P ∈ satakeInvariantSubalgebra ℚ) :
    ∃ f : GSp4Hecke p, satakeTransform p f = P := by
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hind : ∀ n : ℕ, ∀ Q : SatakeLaurent ℚ, Q ∈ satakeInvariantSubalgebra ℚ →
      (∀ v : CartanDomCochar, Q.coeff v.val ≠ 0 → satakeHeight v ≤ n) →
      ∃ f : GSp4Hecke p, satakeTransform p f = Q := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro Q hQ hbound
      rcases satakeInvariant_eq_sum_orbitSum hQ with ⟨s, hQeq⟩
      let sTop := s.filter fun v ↦ Q.coeff v.val ≠ 0 ∧ satakeHeight v = n
      let fTop : GSp4Hecke p := ∑ v ∈ sTop,
        (Q.coeff v.val * (p : ℚ) ^ (-(2 * v.val.a + v.val.b - 3 * v.val.c))) •
          gsp4HeckeBasis p v
      let R := Q - satakeTransform p fTop
      have hR_inv : R ∈ satakeInvariantSubalgebra ℚ :=
        Subalgebra.sub_mem _ hQ (satakeTransform_weyl_invariant p fTop)
      have hR_lt : ∀ v : CartanDomCochar, R.coeff v.val ≠ 0 → satakeHeight v < n := by
        intro v hvR
        have hRcoeff : R.coeff v.val = Q.coeff v.val -
            ∑ u ∈ sTop, Q.coeff u.val * (p : ℚ) ^ (-(2 * u.val.a + u.val.b - 3 * u.val.c)) *
              satakeCoeff p (gsp4HeckeBasis p u) v.val := by
          simp only [R, fTop, map_sum, AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply,
            satakeLaurent_coeff_sum, map_smul, AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply,
            smul_eq_mul, satakeTransform_coeff]
        have htop_le : satakeHeight v ≤ n := by
          by_contra hgt; push Not at hgt
          apply hvR; rw [hRcoeff]
          have hq0 : Q.coeff v.val = 0 := by
            by_contra hne; exact not_lt_of_ge (hbound v hne) hgt
          have hsum0 : (∑ u ∈ sTop, Q.coeff u.val *
              (p : ℚ) ^ (-(2 * u.val.a + u.val.b - 3 * u.val.c)) *
              satakeCoeff p (gsp4HeckeBasis p u) v.val) = 0 := by
            refine Finset.sum_eq_zero fun u hu ↦ ?_
            have hun := (Finset.mem_filter.mp hu).2.2
            have hsc0 : satakeCoeff p (gsp4HeckeBasis p u) v.val = 0 := by
              by_contra hsc
              rcases (satakeCoeff_dom_support hsc).2.2.2 with heq | hlt
              · rw [heq, hun] at hgt; exact lt_irrefl _ hgt
              · omega
            rw [hsc0, mul_zero]
          rw [hq0, hsum0, sub_self]
        by_contra hnotlt
        have hv_eq : satakeHeight v = n := by omega
        apply hvR; rw [hRcoeff]
        have hterm : ∀ u ∈ sTop,
            Q.coeff u.val * (p : ℚ) ^ (-(2 * u.val.a + u.val.b - 3 * u.val.c)) *
              satakeCoeff p (gsp4HeckeBasis p u) v.val =
            if u = v then Q.coeff v.val else 0 := by
          intro u hu
          by_cases huv : u = v
          · subst huv; simp only [↓reduceIte, satakeCoeff_dom_leading, mul_assoc,
              ← zpow_add₀ hp0, neg_add_cancel, zpow_zero, mul_one]
          · simp only [huv, ↓reduceIte]
            have hun := (Finset.mem_filter.mp hu).2.2
            have hsc0 : satakeCoeff p (gsp4HeckeBasis p u) v.val = 0 := by
              by_contra hsc
              rcases (satakeCoeff_dom_support hsc).2.2.2 with heq | hlt
              · exact huv heq.symm
              · omega
            rw [hsc0, mul_zero]
        rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
        by_cases hvs : v ∈ sTop
        · simp [hvs]
        · simp only [hvs, ↓reduceIte, sub_zero]
          by_contra hqne
          have hv_in_s : v ∈ s := by
            by_contra hnot
            apply hqne; rw [hQeq, satakeLaurent_coeff_sum]
            refine Finset.sum_eq_zero fun u hu ↦ ?_
            rw [AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_eq_mul,
              (satakeOrbitSum_mem_invariant ℚ u.val).2]
            have hno : ¬∃ w : CartanWeyl, w • u.val = v.val := by
              rintro ⟨w, hw⟩
              have hu_eq : u = v := by
                have hsp := (Classical.choose_spec (cartan_existsUnique_dominant_conjugate u.val)).2
                exact CartanDomCochar.ext
                  ((hsp u.val ⟨u.isDom, .e, by ext <;> simp [cartanWeyl_smul_eval]⟩).trans
                    (hsp v.val ⟨v.isDom, w, hw⟩).symm)
              exact hnot (hu_eq ▸ hu)
            simp [hno]
          exact hvs (Finset.mem_filter.mpr ⟨hv_in_s, hqne, hv_eq⟩)
      cases n with
      | zero =>
        have hR0 : R = 0 := by
          rcases satakeInvariant_eq_sum_orbitSum hR_inv with ⟨t, ht⟩
          rw [ht]; refine Finset.sum_eq_zero fun v _ ↦ ?_
          have h0 : R.coeff v.val = 0 := by by_contra h; exact Nat.not_lt_zero _ (hR_lt v h)
          rw [h0, zero_smul]
        exact ⟨fTop, sub_eq_zero.mp hR0 |>.symm⟩
      | succ m =>
        rcases ih m (Nat.lt_succ_self m) R hR_inv
          (fun v hv ↦ Nat.lt_succ_iff.mp (hR_lt v hv)) with ⟨fRem, hfRem⟩
        exact ⟨fTop + fRem, by rw [map_add, hfRem]; simp [R]⟩
  rcases satakeInvariant_eq_sum_orbitSum hP with ⟨s, hPeq⟩
  refine hind (s.sup satakeHeight) P hP fun v hv ↦ ?_
  have hv_in_s : v ∈ s := by
    by_contra hnot
    apply hv; rw [hPeq, satakeLaurent_coeff_sum]
    refine Finset.sum_eq_zero fun u hu ↦ ?_
    rw [AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_eq_mul,
      (satakeOrbitSum_mem_invariant ℚ u.val).2]
    have hno : ¬∃ w : CartanWeyl, w • u.val = v.val := by
      rintro ⟨w, hw⟩
      have hu_eq : u = v := by
        have hsp := (Classical.choose_spec (cartan_existsUnique_dominant_conjugate u.val)).2
        exact CartanDomCochar.ext
          ((hsp u.val ⟨u.isDom, .e, by ext <;> simp [cartanWeyl_smul_eval]⟩).trans
            (hsp v.val ⟨v.isDom, w, hw⟩).symm)
      exact hnot (hu_eq ▸ hu)
    simp [hno]
  exact Finset.le_sup hv_in_s

/-- The Satake isomorphism
$\mathcal{S} : \mathcal{H}(\mathrm{GSp}_4(\mathbb{Q}_p), K_p) \xrightarrow{\sim}
\mathbb{Q}[X_0^{\pm 1}, X_1^{\pm 1}, X_2^{\pm 1}]^{W(C_2)}$. -/
noncomputable def satakeIso (p : ℕ) [Fact p.Prime] :
    GSp4Hecke p ≃ₐ[ℚ] satakeInvariantSubalgebra ℚ :=
  AlgEquiv.ofBijective
    ((satakeTransform p).codRestrict (satakeInvariantSubalgebra ℚ)
      (satakeTransform_weyl_invariant p))
    ⟨fun _ _ h ↦ satakeTransform_injective p (congrArg Subtype.val h),
     fun ⟨P, hP⟩ ↦ by
       rcases satakeTransform_surjective p hP with ⟨f, hf⟩
       exact ⟨f, Subtype.ext hf⟩⟩

/-- Compatibility of `satakeIso` with `satakeTransform`. -/
@[simp]
theorem satakeIso_apply (p : ℕ) [Fact p.Prime] (f : GSp4Hecke p) :
    ((satakeIso p f : satakeInvariantSubalgebra ℚ) : SatakeLaurent ℚ) =
      satakeTransform p f := by
  rfl

end SatakeIsomorphism

/-! ### 4. Explicit Satake Images of Generators and Spinor / Standard Hecke Polynomials -/

section GeneratorsAndPolynomials

/-- Satake images of the central similitude operator $R_p$ and its inverse $R_p^{-1}$:
$\mathcal{S}(R_p) = p^{-3} X_0^2 X_1 X_2$ and $R_p \cdot R_p^{-1} = 1$. -/
theorem satakeTransform_Rp (p : ℕ) [Fact p.Prime] :
    satakeTransform p (gsp4HeckeRp p) =
      ((p : ℚ) ^ (-3 : ℤ)) • (satakeX0 ℚ ^ 2 * satakeX1 ℚ * satakeX2 ℚ) ∧
    satakeTransform p (gsp4HeckeRpInv p) =
      ((p : ℚ) ^ (3 : ℤ)) • (satakeX0Inv ℚ ^ 2 * satakeX1Inv ℚ * satakeX2Inv ℚ) ∧
    gsp4HeckeRp p * gsp4HeckeRpInv p = 1 := by
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hRp : satakeTransform p (gsp4HeckeRp p) =
      ((p : ℚ) ^ (-3 : ℤ)) • (satakeX0 ℚ ^ 2 * satakeX1 ℚ * satakeX2 ℚ) := by
    let vRp : CartanDomCochar :=
      ⟨⟨1, 1, 2⟩, (cartanIsDominant_iff _).mpr ⟨by simp, by simp⟩⟩
    rcases satakeInvariant_eq_sum_orbitSum (satakeTransform_weyl_invariant p (gsp4HeckeRp p)) with
      ⟨s, hs⟩
    have hcoeff_dom : ∀ u : CartanDomCochar,
        (satakeTransform p (gsp4HeckeRp p)).coeff u.val =
          if u = vRp then (p : ℚ) ^ (-3 : ℤ) else 0 := by
      intro u
      rw [satakeTransform_coeff, (gsp4Hecke_generators_eq p).1]
      by_cases huv : u = vRp
      · subst huv; simp only [↓reduceIte]
        change satakeCoeff p (gsp4HeckeBasis p vRp) vRp.val = (p : ℚ) ^ (-3 : ℤ)
        rw [satakeCoeff_dom_leading]; simp [vRp]
      · simp only [huv, ↓reduceIte]
        by_contra hne
        have hsup := satakeCoeff_dom_support hne
        have hudom := (cartanIsDominant_iff u.val).mp u.isDom
        exact huv (CartanDomCochar.ext (by ext <;> dsimp only [vRp] at * <;> omega))
    have hmon_eq : satakeX0 ℚ ^ 2 * satakeX1 ℚ * satakeX2 ℚ =
        satakeMon ℚ ⟨1, 1, 2⟩ := by
      rw [sq, (satakeX_identities ℚ).1, (satakeX_identities ℚ).2.1,
        (satakeX_identities ℚ).2.2.1, (satakeMon_mul_one ℚ _ _).1,
        (satakeMon_mul_one ℚ _ _).1, (satakeMon_mul_one ℚ _ _).1]
      congr 1
    have horb : satakeOrbitSum ℚ vRp.val = satakeMon ℚ ⟨1, 1, 2⟩ := by
      apply AddMonoidAlgebra.ext; ext u
      rw [(satakeOrbitSum_mem_invariant ℚ vRp.val).2, (satakeMon_mul_one ℚ _ 0).2.2,
        AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
      have hfix : ∀ w : CartanWeyl, w • vRp.val = vRp.val := fun w ↦ by
        cases w <;> ext <;> simp [vRp, cartanWeyl_smul_eval]
      simp only [hfix, exists_const, vRp]
    have hmem : vRp ∈ s := by
      by_contra hnot
      have hzero : (satakeTransform p (gsp4HeckeRp p)).coeff vRp.val = 0 := by
        rw [hs, satakeLaurent_coeff_sum]
        refine Finset.sum_eq_zero fun x hx ↦ ?_
        rw [hcoeff_dom x]; have hne : x ≠ vRp := fun h ↦ hnot (h ▸ hx)
        simp [hne]
      rw [hcoeff_dom vRp] at hzero; simp only [↓reduceIte] at hzero
      exact absurd hzero (zpow_ne_zero _ hp0)
    rw [hs, hmon_eq, ← horb]
    apply AddMonoidAlgebra.ext; ext u
    rw [satakeLaurent_coeff_sum, Finset.sum_eq_single vRp]
    · rw [hcoeff_dom vRp]; simp
    · intro x _ hne; rw [hcoeff_dom x]; simp [hne]
    · intro hnot; exact absurd hmem hnot
  have hRpInv : satakeTransform p (gsp4HeckeRpInv p) =
      ((p : ℚ) ^ (3 : ℤ)) • (satakeX0Inv ℚ ^ 2 * satakeX1Inv ℚ * satakeX2Inv ℚ) := by
    let vI : CartanDomCochar :=
      ⟨⟨-1, -1, -2⟩, (cartanIsDominant_iff _).mpr ⟨by simp, by simp⟩⟩
    rcases satakeInvariant_eq_sum_orbitSum
      (satakeTransform_weyl_invariant p (gsp4HeckeRpInv p)) with ⟨s, hs⟩
    have hcoeff_dom : ∀ u : CartanDomCochar,
        (satakeTransform p (gsp4HeckeRpInv p)).coeff u.val =
          if u = vI then (p : ℚ) ^ (3 : ℤ) else 0 := by
      intro u
      rw [satakeTransform_coeff, (gsp4Hecke_generators_eq p).2.1]
      by_cases huv : u = vI
      · subst huv; simp only [↓reduceIte]
        change satakeCoeff p (gsp4HeckeBasis p vI) vI.val = (p : ℚ) ^ (3 : ℤ)
        rw [satakeCoeff_dom_leading]; simp [vI]
      · simp only [huv, ↓reduceIte]
        by_contra hne
        have hsup := satakeCoeff_dom_support hne
        have hudom := (cartanIsDominant_iff u.val).mp u.isDom
        exact huv (CartanDomCochar.ext (by ext <;> dsimp only [vI] at * <;> omega))
    have hmon_eq : satakeX0Inv ℚ ^ 2 * satakeX1Inv ℚ * satakeX2Inv ℚ =
        satakeMon ℚ ⟨-1, -1, -2⟩ := by
      rw [sq, (satakeX_identities ℚ).2.2.2.1, (satakeX_identities ℚ).2.2.2.2.1,
        (satakeX_identities ℚ).2.2.2.2.2.1, (satakeMon_mul_one ℚ _ _).1,
        (satakeMon_mul_one ℚ _ _).1, (satakeMon_mul_one ℚ _ _).1]
      congr 1
    have horb : satakeOrbitSum ℚ vI.val = satakeMon ℚ ⟨-1, -1, -2⟩ := by
      apply AddMonoidAlgebra.ext; ext u
      rw [(satakeOrbitSum_mem_invariant ℚ vI.val).2, (satakeMon_mul_one ℚ _ 0).2.2,
        AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
      have hfix : ∀ w : CartanWeyl, w • vI.val = vI.val := fun w ↦ by
        cases w <;> ext <;> simp [vI, cartanWeyl_smul_eval]
      simp only [hfix, exists_const, vI]
    have hmem : vI ∈ s := by
      by_contra hnot
      have hzero : (satakeTransform p (gsp4HeckeRpInv p)).coeff vI.val = 0 := by
        rw [hs, satakeLaurent_coeff_sum]
        refine Finset.sum_eq_zero fun x hx ↦ ?_
        rw [hcoeff_dom x]; have hne : x ≠ vI := fun h ↦ hnot (h ▸ hx)
        simp [hne]
      rw [hcoeff_dom vI] at hzero; simp only [↓reduceIte] at hzero
      exact absurd hzero (zpow_ne_zero _ hp0)
    rw [hs, hmon_eq, ← horb]
    apply AddMonoidAlgebra.ext; ext u
    rw [satakeLaurent_coeff_sum, Finset.sum_eq_single vI]
    · rw [hcoeff_dom vI]; simp
    · intro x _ hne; rw [hcoeff_dom x]; simp [hne]
    · intro hnot; exact absurd hmem hnot
  refine ⟨hRp, hRpInv, satakeTransform_injective p ?_⟩
  rw [map_mul, map_one, hRp, hRpInv, smul_mul_smul_comm, ← zpow_add₀ hp0, neg_add_cancel,
    zpow_zero, one_smul]
  have h1 := (satakeX_identities ℚ).2.2.2.2.2.2
  calc (satakeX0 ℚ ^ 2 * satakeX1 ℚ * satakeX2 ℚ) *
        (satakeX0Inv ℚ ^ 2 * satakeX1Inv ℚ * satakeX2Inv ℚ)
      = (satakeX0 ℚ * satakeX0Inv ℚ) * (satakeX0 ℚ * satakeX0Inv ℚ) *
        (satakeX1 ℚ * satakeX1Inv ℚ) * (satakeX2 ℚ * satakeX2Inv ℚ) := by ring
    _ = 1 := by rw [h1.1, h1.2.1, h1.2.2]; ring

/-- Explicit Satake image of the primary Hecke operator $T(p)$:
$\mathcal{S}(T(p)) = X_0 (1 + X_1)(1 + X_2)$. -/
theorem satakeTransform_Tp (p : ℕ) [Fact p.Prime] :
    satakeTransform p (gsp4HeckeTp p) = satakeX0 ℚ * (1 + satakeX1 ℚ) * (1 + satakeX2 ℚ) := by
  let vTp : CartanDomCochar :=
    ⟨⟨1, 1, 1⟩, (cartanIsDominant_iff _).mpr ⟨by simp, by simp⟩⟩
  rcases satakeInvariant_eq_sum_orbitSum (satakeTransform_weyl_invariant p (gsp4HeckeTp p)) with
    ⟨s, hs⟩
  have hcoeff_dom : ∀ u : CartanDomCochar,
      (satakeTransform p (gsp4HeckeTp p)).coeff u.val = if u = vTp then 1 else 0 := by
    intro u
    rw [satakeTransform_coeff, (gsp4Hecke_generators_eq p).2.2.1]
    by_cases huv : u = vTp
    · subst huv; simp only [↓reduceIte]
      change satakeCoeff p (gsp4HeckeBasis p vTp) vTp.val = 1
      rw [satakeCoeff_dom_leading]; simp [vTp]
    · simp only [huv, ↓reduceIte]
      by_contra hne
      have hsup := satakeCoeff_dom_support hne
      have hudom := (cartanIsDominant_iff u.val).mp u.isDom
      exact huv (CartanDomCochar.ext (by ext <;> dsimp only [vTp] at * <;> omega))
  have horb_eq : satakeOrbitSum ℚ vTp.val =
      satakeX0 ℚ * (1 + satakeX1 ℚ) * (1 + satakeX2 ℚ) := by
    have hmul : satakeX0 ℚ * (1 + satakeX1 ℚ) * (1 + satakeX2 ℚ) =
        satakeMon ℚ ⟨0, 0, 1⟩ + satakeMon ℚ ⟨1, 0, 1⟩ +
        satakeMon ℚ ⟨0, 1, 1⟩ + satakeMon ℚ ⟨1, 1, 1⟩ := by
      have hx := satakeX_identities ℚ
      rw [hx.1, hx.2.1, hx.2.2.1]; ring_nf
      rw [(satakeMon_mul_one ℚ _ _).1, (satakeMon_mul_one ℚ _ _).1,
        (satakeMon_mul_one ℚ _ _).1]
      have e1 : (⟨0, 0, 1⟩ + ⟨1, 0, 0⟩ : CartanCochar) = ⟨1, 0, 1⟩ := by ext <;> simp
      have e2 : (⟨0, 0, 1⟩ + ⟨0, 1, 0⟩ : CartanCochar) = ⟨0, 1, 1⟩ := by ext <;> simp
      have e3 : (⟨1, 0, 1⟩ + ⟨0, 1, 0⟩ : CartanCochar) = ⟨1, 1, 1⟩ := by ext <;> simp
      rw [e1, e2, e3]; ring
    rw [hmul]
    apply AddMonoidAlgebra.ext; ext u
    rw [(satakeOrbitSum_mem_invariant ℚ vTp.val).2]
    simp only [AddMonoidAlgebra.coeff_add, (satakeMon_mul_one ℚ _ 0).2.2,
      AddMonoidAlgebra.coeff_single]
    have hiff : (∃ w : CartanWeyl, w • vTp.val = u) ↔
        u = ⟨0, 0, 1⟩ ∨ u = ⟨1, 0, 1⟩ ∨ u = ⟨0, 1, 1⟩ ∨ u = ⟨1, 1, 1⟩ := by
      constructor
      · rintro ⟨w, rfl⟩
        cases w <;> simp [vTp, cartanWeyl_smul_eval]
      · rintro (rfl | rfl | rfl | rfl)
        · exact ⟨.w0, by ext <;> simp [vTp, cartanWeyl_smul_eval]⟩
        · exact ⟨.s2, by ext <;> simp [vTp, cartanWeyl_smul_eval]⟩
        · exact ⟨.s12, by ext <;> simp [vTp, cartanWeyl_smul_eval]⟩
        · exact ⟨.e, by ext <;> simp [vTp, cartanWeyl_smul_eval]⟩
    by_cases h1 : (⟨0, 0, 1⟩ : CartanCochar) = u
    · subst h1; simp [hiff]
    · by_cases h2 : (⟨1, 0, 1⟩ : CartanCochar) = u
      · subst h2; simp [hiff]
      · by_cases h3 : (⟨0, 1, 1⟩ : CartanCochar) = u
        · subst h3; simp [hiff]
        · by_cases h4 : (⟨1, 1, 1⟩ : CartanCochar) = u
          · subst h4; simp [hiff]
          · have hno : ¬∃ w : CartanWeyl, w • vTp.val = u := by
              rw [hiff]; push Not; exact ⟨Ne.symm h1, Ne.symm h2, Ne.symm h3, Ne.symm h4⟩
            simp [h1, h2, h3, h4, hno]
  have hmem : vTp ∈ s := by
    by_contra hnot
    have hzero : (satakeTransform p (gsp4HeckeTp p)).coeff vTp.val = 0 := by
      rw [hs, satakeLaurent_coeff_sum]
      refine Finset.sum_eq_zero fun x hx ↦ ?_
      rw [hcoeff_dom x]; have hne : x ≠ vTp := fun h ↦ hnot (h ▸ hx)
      simp [hne]
    rw [hcoeff_dom vTp] at hzero; simp at hzero
  rw [← horb_eq, hs]
  apply AddMonoidAlgebra.ext; ext u
  rw [satakeLaurent_coeff_sum, Finset.sum_eq_single vTp]
  · rw [hcoeff_dom vTp]; simp
  · intro x _ hne; rw [hcoeff_dom x]; simp [hne]
  · intro hnot; exact absurd hmem hnot


end GeneratorsAndPolynomials

end PaperLib.NumberTheory.Automorphic.SiegelThreefold
