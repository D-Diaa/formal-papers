/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.EulerSystems.Kato.BcrisDeRhamEmbedding.DeRhamGalois
public import PaperLib.NumberTheory.EulerSystems.Kato.BcrisDeRhamEmbedding.AcrisStructure
public import PaperLib.NumberTheory.EulerSystems.Kato.BcrisDeRhamEmbedding.TateVanishing
import all PaperLib.NumberTheory.EulerSystems.Kato.FontaineCrystalline

import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.RingTheory.AdicCompletion.Basic
import Mathlib.RingTheory.AdicCompletion.LocalRing
import Mathlib.RingTheory.Jacobson.Ideal
import Mathlib.RingTheory.WittVector.Teichmuller
import Mathlib.RingTheory.WittVector.WittPolynomial
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import TauCeti.RingTheory.AdicCompletion.Perfection
import TauCeti.RingTheory.Perfectoid.Pair
import TauCeti.NumberTheory.Padics.Complex.Basic
import TauCeti.RingTheory.Perfectoid.Untilt

/-!
# Fontaine's Cyclotomic Period $t = \log([\varepsilon]) \in B_{\mathrm{dR}}^+$

Constructs the compatible tilt element $\varepsilon = (1, \zeta_p, \zeta_{p^2}, \dots) \in
\mathcal{O}_{\mathbb{C}_p}^\flat$, proves that the cyclotomic Witt vector
$\xi_{\mathrm{cyc}} = \sum_{i=0}^{p-1} [\varepsilon^{i/p}]$ is distinguished and generates
$\ker(\theta)$, defines Fontaine's $p$-adic period
$t = \log([\varepsilon]) = \sum_{k \ge 1} (-1)^{k-1} ([\varepsilon] - 1)^k / k$
in $B_{\mathrm{dR}}^+$,
proves that $t$ is an irreducible uniformizer of the discrete valuation ring $B_{\mathrm{dR}}^+$,
and proves the Galois transformation law $g \cdot t = \chi_{\mathrm{cyc}}(g) \cdot t$ for all
$g \in G_{\mathbb{Q}_p}$.
-/

public section

noncomputable section

open Ideal Polynomial TauCeti TauCeti.Huber TauCeti.Perfectoid PadicHodge
open scoped Nat nonZeroDivisors Pointwise Topology

namespace PaperLib.NumberTheory.EulerSystems.Kato.BcrisDeRhamEmbedding

/-! ### 1. Formal truncated logarithm polynomial identity modulo $I^N$ -/

section FormalLog

private def logTruncPoly (N : ℕ) : Polynomial ℚ :=
  ∑ k ∈ Finset.Ico 1 N,
    Polynomial.C ((-1 : ℚ) ^ (k - 1) * (k : ℚ)⁻¹) * Polynomial.X ^ k

private lemma logTruncPoly_eval_zero (N : ℕ) : (logTruncPoly N).eval 0 = 0 := by
  change Polynomial.evalRingHom (0 : ℚ) (logTruncPoly N) = 0
  rw [logTruncPoly, map_sum]
  refine Finset.sum_eq_zero fun k hk ↦ ?_
  have hk0 : k ≠ 0 := by have := (Finset.mem_Ico.mp hk).1; omega
  simp [zero_pow hk0]

private lemma derivative_logTruncPoly (N : ℕ) :
    Polynomial.derivative (logTruncPoly N) =
      ∑ j ∈ Finset.range (N - 1), (-Polynomial.X : Polynomial ℚ) ^ j := by
  rw [logTruncPoly, map_sum]
  have hsum : ∑ k ∈ Finset.Ico 1 N,
      Polynomial.derivative (Polynomial.C ((-1 : ℚ) ^ (k - 1) * (k : ℚ)⁻¹) * Polynomial.X ^ k) =
      ∑ k ∈ Finset.Ico 1 N, (-Polynomial.X : Polynomial ℚ) ^ (k - 1) := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk1 : 1 ≤ k := (Finset.mem_Ico.mp hk).1
    have hk0 : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [Polynomial.derivative_C_mul_X_pow]
    have hcoeff : ((-1 : ℚ) ^ (k - 1) * (k : ℚ)⁻¹) * (k : ℚ) = (-1 : ℚ) ^ (k - 1) := by
      rw [mul_assoc, inv_mul_cancel₀ hk0, mul_one]
    rw [hcoeff]
    rw [show (-Polynomial.X : Polynomial ℚ) = Polynomial.C (-1) * Polynomial.X by simp,
      mul_pow, ← map_pow]
  rw [hsum]
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  · refine Finset.sum_bij (fun k _ ↦ k - 1) ?_ ?_ ?_ ?_
    · intro k hk; rw [Finset.mem_Ico] at hk; rw [Finset.mem_range]; omega
    · intro a ha b hb hab
      rw [Finset.mem_Ico] at ha hb; omega
    · intro j hj
      rw [Finset.mem_range] at hj
      exact ⟨j + 1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro k _; rfl

private lemma one_add_X_mul_derivative_logTruncPoly (N : ℕ) :
    (1 + Polynomial.X) * Polynomial.derivative (logTruncPoly N) =
      1 - (-Polynomial.X : Polynomial ℚ) ^ (N - 1) := by
  rw [derivative_logTruncPoly]
  have h := geom_sum_mul_neg (-Polynomial.X : Polynomial ℚ) (N - 1)
  have h1 : (1 + Polynomial.X : Polynomial ℚ) = 1 - (-Polynomial.X) := by ring
  rw [h1, mul_comm]; exact h

private lemma logTruncPoly_mul_sub_mem {A : Type*} [CommRing A] [Algebra ℚ A]
    (I : Ideal A) {u v : A} (hu : u ∈ I) (hv : v ∈ I) (N : ℕ) :
    Polynomial.aeval (u + v + u * v) (logTruncPoly N) -
      (Polynomial.aeval u (logTruncPoly N) + Polynomial.aeval v (logTruncPoly N)) ∈ I ^ N := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  let R := Polynomial ℚ
  let Y : R := Polynomial.X
  let L_R : R[X] := (logTruncPoly N).map Polynomial.C
  let Z : R[X] := Polynomial.C Y + Polynomial.X * (1 + Polynomial.C Y)
  let P : R[X] := L_R.comp Z - L_R - Polynomial.C (logTruncPoly N)
  have hP0 : P.coeff 0 = 0 := by
    rw [Polynomial.coeff_zero_eq_eval_zero]
    simp only [P, L_R, Z, Y, Polynomial.eval_sub, Polynomial.eval_comp, Polynomial.eval_add,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, zero_mul, add_zero,
      Polynomial.eval_map]
    have h0 : (logTruncPoly N).eval₂ Polynomial.C (0 : R) = 0 := by
      rw [Polynomial.eval₂_at_zero, Polynomial.coeff_zero_eq_eval_zero, logTruncPoly_eval_zero,
        map_zero]
    rw [h0, sub_zero, Polynomial.eval₂_C_X, sub_self]
  have hLR_deriv : (1 + Polynomial.X) * Polynomial.derivative L_R =
      1 - (-Polynomial.X : R[X]) ^ (N - 1) := by
    have hm := congrArg (Polynomial.map (Polynomial.C : ℚ →+* R))
      (one_add_X_mul_derivative_logTruncPoly N)
    simp only [Polynomial.map_mul, Polynomial.map_add, Polynomial.map_one, Polynomial.map_X,
      Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_neg,
      ← Polynomial.derivative_map] at hm
    exact hm
  have hP_deriv : (1 + Polynomial.X) * Polynomial.derivative P =
      (-Polynomial.X : R[X]) ^ (N - 1) - (-Z) ^ (N - 1) := by
    have hdZ : Polynomial.derivative Z = 1 + Polynomial.C Y := by
      simp [Z, Polynomial.derivative_add, Polynomial.derivative_mul, Polynomial.derivative_C]
    have hdP : Polynomial.derivative P =
        (Polynomial.derivative L_R).comp Z * (1 + Polynomial.C Y) - Polynomial.derivative L_R := by
      simp only [P, Polynomial.derivative_sub, Polynomial.derivative_comp, hdZ,
        Polynomial.derivative_C, sub_zero]
      ring
    have hZ1 : (1 + Polynomial.X) * (1 + Polynomial.C Y) = 1 + Z := by simp only [Z]; ring
    have hcomp := congrArg (fun q : R[X] ↦ q.comp Z) hLR_deriv
    simp only [Polynomial.mul_comp, Polynomial.add_comp, Polynomial.one_comp, Polynomial.X_comp,
      Polynomial.sub_comp, Polynomial.pow_comp, Polynomial.neg_comp] at hcomp
    calc (1 + Polynomial.X) * Polynomial.derivative P
        = ((1 + Polynomial.X) * (1 + Polynomial.C Y)) * (Polynomial.derivative L_R).comp Z -
            (1 + Polynomial.X) * Polynomial.derivative L_R := by rw [hdP]; ring
      _ = (1 + Z) * (Polynomial.derivative L_R).comp Z -
            (1 + Polynomial.X) * Polynomial.derivative L_R := by rw [hZ1]
      _ = (1 - (-Z) ^ (N - 1)) - (1 - (-Polynomial.X : R[X]) ^ (N - 1)) := by
            rw [hcomp, hLR_deriv]
      _ = (-Polynomial.X : R[X]) ^ (N - 1) - (-Z) ^ (N - 1) := by ring
  have hrhs_dvd : ∀ k : ℕ, k < N - 1 →
      Y ^ (N - 1 - k) ∣ ((1 + Polynomial.X) * Polynomial.derivative P).coeff k := fun k hk ↦ by
    rw [hP_deriv, Polynomial.coeff_sub]
    have h1 : ((-Polynomial.X : R[X]) ^ (N - 1)).coeff k = 0 := by
      rw [show (-Polynomial.X : R[X]) = Polynomial.C (-1) * Polynomial.X by simp,
        mul_pow, ← map_pow, Polynomial.coeff_C_mul_X_pow]
      simp [hk.ne]
    rw [h1, zero_sub, dvd_neg]
    have hnegZ : (-Z) ^ (N - 1) = Polynomial.C ((-1 : R) ^ (N - 1)) * Z ^ (N - 1) := by
      rw [show (-Z : R[X]) = Polynomial.C (-1) * Z by simp, mul_pow, ← map_pow]
    rw [hnegZ, Polynomial.coeff_C_mul]
    refine dvd_mul_of_dvd_right ?_ _
    have hZpow : Z ^ (N - 1) = ∑ m ∈ Finset.range ((N - 1) + 1),
        Polynomial.C (Y ^ (N - 1 - m) * (1 + Y) ^ m * ((N - 1).choose m : R)) *
          Polynomial.X ^ m := by
      have ha : Z = Polynomial.X * (1 + Polynomial.C Y) + Polynomial.C Y := by
        simp only [Z]; ring
      rw [ha, add_pow]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [mul_pow]
      simp only [map_mul, map_pow, map_add, map_one, Polynomial.C_eq_natCast]
      ring
    rw [hZpow, ← Polynomial.lcoeff_apply, map_sum]
    refine Finset.dvd_sum fun m _ ↦ ?_
    rw [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow]
    split_ifs with hmk
    · subst hmk; exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
    · exact dvd_zero _
  have hdP_dvd : ∀ k : ℕ, k < N - 1 → Y ^ (N - 1 - k) ∣ (Polynomial.derivative P).coeff k := by
    intro k
    induction k with
    | zero =>
      intro hk
      have h0 : ((1 + Polynomial.X) * Polynomial.derivative P).coeff 0 =
          (Polynomial.derivative P).coeff 0 := by
        rw [add_mul, one_mul, Polynomial.coeff_add, Polynomial.coeff_X_mul_zero, add_zero]
      rw [← h0]; exact hrhs_dvd 0 hk
    | succ k ih =>
      intro hk
      have hstep : ((1 + Polynomial.X) * Polynomial.derivative P).coeff (k + 1) =
          (Polynomial.derivative P).coeff (k + 1) + (Polynomial.derivative P).coeff k := by
        rw [add_mul, one_mul, Polynomial.coeff_add, Polynomial.coeff_X_mul]
      have hsum_dvd := hrhs_dvd (k + 1) hk
      rw [hstep] at hsum_dvd
      have hprev : Y ^ (N - 1 - (k + 1)) ∣ (Polynomial.derivative P).coeff k :=
        (pow_dvd_pow Y (by omega)).trans (ih (by omega))
      have hsub := dvd_sub hsum_dvd hprev
      rwa [add_sub_cancel_right] at hsub
  have hP_dvd : ∀ m : ℕ, m < N → Y ^ (N - m) ∣ P.coeff m := fun m hm ↦ by
    rcases m with _ | k
    · rw [hP0]; exact dvd_zero _
    · have hk : k < N - 1 := by omega
      have h1 := hdP_dvd k hk
      rw [Polynomial.coeff_derivative] at h1
      have hsub : N - (k + 1) = N - 1 - k := by omega
      rw [hsub]
      obtain ⟨q, hq⟩ := h1
      have hk_ne : ((k + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
      refine ⟨q * Polynomial.C (((k + 1 : ℕ) : ℚ)⁻¹), ?_⟩
      have hmul := congrArg (· * Polynomial.C (((k + 1 : ℕ) : ℚ)⁻¹)) hq
      rw [← Nat.cast_succ, mul_assoc, ← Polynomial.C_eq_natCast, ← map_mul,
        mul_inv_cancel₀ hk_ne, map_one, mul_one] at hmul
      rw [hmul, mul_assoc]
  let evY : R →+* A := (Polynomial.aeval v).toRingHom
  let evXY : R[X] →+* A := Polynomial.eval₂RingHom evY u
  have hevXY_P : evXY P = Polynomial.aeval (u + v + u * v) (logTruncPoly N) -
      (Polynomial.aeval u (logTruncPoly N) + Polynomial.aeval v (logTruncPoly N)) := by
    have hL_eval : ∀ w : A, Polynomial.eval₂ evY w L_R = Polynomial.aeval w (logTruncPoly N) :=
      fun w ↦ by
        rw [Polynomial.eval₂_map, Polynomial.aeval_def]
        have hcomp : evY.comp Polynomial.C = algebraMap ℚ A :=
          RingHom.ext fun q ↦ Polynomial.aeval_C v q
        rw [hcomp]
    have hZ_eval : evXY Z = u + v + u * v := by
      change Polynomial.eval₂ evY u (Polynomial.C Y + Polynomial.X * (1 + Polynomial.C Y)) = _
      rw [Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_add, Polynomial.eval₂_one,
        Polynomial.eval₂_C, Polynomial.eval₂_X]
      have hvY : evY Y = v := Polynomial.aeval_X v
      rw [hvY]; ring
    have h1 : evXY (L_R.comp Z) = Polynomial.aeval (u + v + u * v) (logTruncPoly N) := by
      rw [show evXY (L_R.comp Z) = Polynomial.eval₂ evY u (L_R.comp Z) from rfl,
        Polynomial.eval₂_comp, show Polynomial.eval₂ evY u Z = evXY Z from rfl, hZ_eval, hL_eval]
    have h2 : evXY L_R = Polynomial.aeval u (logTruncPoly N) := hL_eval u
    have h3 : evXY (Polynomial.C (logTruncPoly N)) = Polynomial.aeval v (logTruncPoly N) := by
      simp [evXY, evY]
    simp only [P, map_sub, h1, h2, h3]; ring
  rw [← hevXY_P]
  change Polynomial.eval₂ evY u P ∈ I ^ N
  rw [Polynomial.eval₂_eq_sum, Polynomial.sum]
  refine Ideal.sum_mem _ fun m _ ↦ ?_
  by_cases hm : m < N
  · obtain ⟨q, hq⟩ := hP_dvd m hm
    rw [hq, map_mul, map_pow]
    have hevY_Y : evY Y = v := Polynomial.aeval_X v
    rw [hevY_Y]
    have hmul : v ^ (N - m) * evY q * u ^ m = evY q * (v ^ (N - m) * u ^ m) := by ring
    rw [hmul]
    refine Ideal.mul_mem_left _ _ ?_
    have hpow : I ^ N = I ^ (N - m) * I ^ m := by rw [← pow_add, Nat.sub_add_cancel hm.le]
    rw [hpow]
    exact Ideal.mul_mem_mul (Ideal.pow_mem_pow hv (N - m)) (Ideal.pow_mem_pow hu m)
  · have hge : N ≤ m := Nat.not_lt.mp hm
    exact Ideal.mul_mem_left _ _ (Ideal.pow_le_pow_right hge (Ideal.pow_mem_pow hu m))

end FormalLog

/-! ### 2. The logarithm map `bdrLog` on $1 + \ker(\theta[1/p])$ -/

section BdrLog

variable (p : ℕ) [hp : Fact p.Prime]

private instance ratAlgWInvP : Algebra ℚ (WInvP p) :=
  ((padicToWInvP p).comp (algebraMap ℚ ℚ_[p])).toAlgebra

private abbrev BdRPlusA := AdicCompletion (kerThetaInvP p) (WInvP p)

private def bdrEvalₐ (N : ℕ) : BdRPlus p →+* WInvP p ⧸ (kerThetaInvP p) ^ N :=
  (AdicCompletion.evalₐ (kerThetaInvP p) N).toRingHom

private lemma bdrEvalₐ_of (N : ℕ) (x : WInvP p) :
    bdrEvalₐ p N (AdicCompletion.of (kerThetaInvP p) (WInvP p) x) =
      Ideal.Quotient.mk ((kerThetaInvP p) ^ N) x :=
  AdicCompletion.evalₐ_of (kerThetaInvP p) N x

private lemma bdrPlus_ext_evalₐ {x y : BdRPlus p}
    (h : ∀ N, bdrEvalₐ p N x = bdrEvalₐ p N y) : x = y :=
  AdicCompletion.ext_evalₐ (I := kerThetaInvP p) (x := (x : BdRPlusA p)) (y := (y : BdRPlusA p)) h

private lemma logTruncPoly_wInvP_sub_mem {x : WInvP p} (hx : x - 1 ∈ kerThetaInvP p)
    {m n : ℕ} (hmn : m ≤ n) :
    Polynomial.aeval (x - 1) (logTruncPoly n) - Polynomial.aeval (x - 1) (logTruncPoly m) ∈
      (kerThetaInvP p) ^ m := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  have hdiff : logTruncPoly n - logTruncPoly m =
      ∑ k ∈ Finset.Ico m n,
        Polynomial.C ((-1 : ℚ) ^ (k - 1) * (k : ℚ)⁻¹) * Polynomial.X ^ k := by
    have hsplit : Finset.Ico 1 n = Finset.Ico 1 m ∪ Finset.Ico m n := by
      ext k; simp only [Finset.mem_Ico, Finset.mem_union]; omega
    have hdisj : Disjoint (Finset.Ico 1 m) (Finset.Ico m n) :=
      Finset.disjoint_left.mpr fun k hk1 hk2 ↦ by
        rw [Finset.mem_Ico] at hk1 hk2; omega
    simp only [logTruncPoly, hsplit, Finset.sum_union hdisj, add_sub_cancel_left]
  rw [← map_sub, hdiff, map_sum]
  refine Ideal.sum_mem _ fun k hk ↦ ?_
  have hmk : m ≤ k := (Finset.mem_Ico.mp hk).1
  rw [map_mul, map_pow, Polynomial.aeval_X]
  exact Ideal.mul_mem_left _ _ (Ideal.pow_le_pow_right hmk (Ideal.pow_mem_pow hx k))

private def bdrLog (x : WInvP p) (hx : x - 1 ∈ kerThetaInvP p) : BdRPlus p :=
  AdicCompletion.mk (kerThetaInvP p) (WInvP p)
    ⟨fun N ↦ Polynomial.aeval (x - 1) (logTruncPoly N), fun {m n} hmn ↦ by
      rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top, ← neg_mem_iff, neg_sub]
      exact logTruncPoly_wInvP_sub_mem p hx hmn⟩

private lemma bdrLog_evalₐ (x : WInvP p) (hx : x - 1 ∈ kerThetaInvP p) (N : ℕ) :
    bdrEvalₐ p N (bdrLog p x hx) =
      Ideal.Quotient.mk ((kerThetaInvP p) ^ N)
        (Polynomial.aeval (x - 1) (logTruncPoly N)) :=
  AdicCompletion.evalₐ_mk (kerThetaInvP p) N _

private lemma bdrLog_one :
    bdrLog p 1 (by rw [sub_self]; exact Ideal.zero_mem _) = 0 := by
  refine bdrPlus_ext_evalₐ p fun N ↦ ?_
  rw [bdrLog_evalₐ, map_zero, sub_self]
  have h0 : Polynomial.aeval (0 : WInvP p) (logTruncPoly N) = 0 := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_at_zero, Polynomial.coeff_zero_eq_eval_zero,
      logTruncPoly_eval_zero, map_zero]
  rw [h0, map_zero]

private lemma mul_sub_one_mem_kerThetaInvP {x y : WInvP p}
    (hx : x - 1 ∈ kerThetaInvP p) (hy : y - 1 ∈ kerThetaInvP p) :
    x * y - 1 ∈ kerThetaInvP p := by
  have heq : x * y - 1 = (x - 1) + (y - 1) + (x - 1) * (y - 1) := by ring
  rw [heq]
  exact Ideal.add_mem _ (Ideal.add_mem _ hx hy) (Ideal.mul_mem_left _ _ hy)

private lemma bdrLog_mul {x y : WInvP p}
    (hx : x - 1 ∈ kerThetaInvP p) (hy : y - 1 ∈ kerThetaInvP p) :
    bdrLog p (x * y) (mul_sub_one_mem_kerThetaInvP p hx hy) =
      bdrLog p x hx + bdrLog p y hy := by
  refine bdrPlus_ext_evalₐ p fun N ↦ ?_
  rw [map_add, bdrLog_evalₐ, bdrLog_evalₐ, bdrLog_evalₐ, ← map_add, Ideal.Quotient.eq]
  have heq : x * y - 1 = (x - 1) + (y - 1) + (x - 1) * (y - 1) := by ring
  rw [heq]
  exact logTruncPoly_mul_sub_mem (kerThetaInvP p) hx hy N

private lemma pow_sub_one_mem_kerThetaInvP {x : WInvP p}
    (hx : x - 1 ∈ kerThetaInvP p) (n : ℕ) : x ^ n - 1 ∈ kerThetaInvP p := by
  induction n with
  | zero => rw [pow_zero, sub_self]; exact Ideal.zero_mem _
  | succ n ih =>
    rw [pow_succ]
    exact mul_sub_one_mem_kerThetaInvP p ih hx

private lemma bdrLog_pow {x : WInvP p} (hx : x - 1 ∈ kerThetaInvP p) (n : ℕ) :
    bdrLog p (x ^ n) (pow_sub_one_mem_kerThetaInvP p hx n) = (n : BdRPlus p) * bdrLog p x hx := by
  induction n with
  | zero =>
    simp only [pow_zero, Nat.cast_zero, zero_mul]
    exact bdrLog_one p
  | succ n ih =>
    have hmul := bdrLog_mul p (pow_sub_one_mem_kerThetaInvP p hx n) hx
    have hpow : x ^ (n + 1) = x ^ n * x := pow_succ x n
    have h1 : bdrLog p (x ^ (n + 1)) (pow_sub_one_mem_kerThetaInvP p hx (n + 1)) =
        bdrLog p (x ^ n * x) (mul_sub_one_mem_kerThetaInvP p
          (pow_sub_one_mem_kerThetaInvP p hx n) hx) := by
      refine bdrPlus_ext_evalₐ p fun N ↦ ?_
      rw [bdrLog_evalₐ, bdrLog_evalₐ, hpow]
    rw [h1, hmul, ih, Nat.cast_add, Nat.cast_one, add_mul, one_mul]

private lemma wInvPGalHom_sub_one_mem (g : Field.absoluteGaloisGroup ℚ_[p])
    {x : WInvP p} (hx : x - 1 ∈ kerThetaInvP p) :
    wInvPGalHom p g x - 1 ∈ kerThetaInvP p := by
  have h1 : wInvPGalHom p g x - 1 = wInvPGalHom p g (x - 1) := by rw [map_sub, map_one]
  rw [h1]
  exact kerThetaInvP_le_comap_wInvPGalHom p g hx

private lemma bdrLog_gal (g : Field.absoluteGaloisGroup ℚ_[p])
    {x : WInvP p} (hx : x - 1 ∈ kerThetaInvP p) :
    g • bdrLog p x hx = bdrLog p (wInvPGalHom p g x) (wInvPGalHom_sub_one_mem p g hx) := by
  refine bdrPlus_ext_evalₐ p fun N ↦ ?_
  have hL : bdrEvalₐ p N (g • bdrLog p x hx) =
      Ideal.quotientMap ((kerThetaInvP p) ^ N) (wInvPGalHom p g)
        ((Ideal.pow_right_mono (kerThetaInvP_le_comap_wInvPGalHom p g) N).trans
          (Ideal.le_comap_pow _ N))
        (bdrEvalₐ p N (bdrLog p x hx)) :=
    evalₐ_bdrPlusGalHom p g N (bdrLog p x hx)
  rw [hL, bdrLog_evalₐ, bdrLog_evalₐ]
  change Ideal.Quotient.mk ((kerThetaInvP p) ^ N)
      (wInvPGalHom p g (Polynomial.aeval (x - 1) (logTruncPoly N))) = _
  congr 1
  have hrat : (wInvPGalHom p g).comp (algebraMap ℚ (WInvP p)) = algebraMap ℚ (WInvP p) :=
    RingHom.ext_rat _ _
  rw [Polynomial.aeval_def, Polynomial.aeval_def, Polynomial.hom_eval₂, hrat, map_sub, map_one]

end BdrLog

/-! ### 3. Cyclotomic tilt elements $\varepsilon$, $\varepsilon^z$, and $\xi_{\mathrm{cyc}}$ -/

section CyclotomicTilt

variable (p : ℕ) [hp : Fact p.Prime]

private def ocpRoot (n : ℕ) : OCp p :=
  ⟨((padicAlgClRoot p n : PadicAlgCl p) : ℂ_[p]), by
    rw [mem_powerBoundedSubring, isPowerBounded_iff_norm_le_one, PadicComplex.norm_extends]
    by_contra hgt
    have h1 : 1 < ‖padicAlgClRoot p n‖ := not_le.mp hgt
    have hpow : 1 < ‖padicAlgClRoot p n‖ ^ (p ^ n) :=
      one_lt_pow₀ h1 (pow_ne_zero n hp.out.ne_zero)
    rw [← norm_pow, (isPrimitiveRoot_padicAlgClRoot p n).pow_eq_one, norm_one] at hpow
    exact lt_irrefl 1 hpow⟩

private lemma ocpRoot_zero : ocpRoot p 0 = 1 :=
  Subtype.ext (by
    change ((padicAlgClRoot p 0 : PadicAlgCl p) : ℂ_[p]) = 1
    rw [padicAlgClRoot_zero, PadicComplex.coe_eq, map_one])

private lemma ocpRoot_pow_eq_one (n : ℕ) : ocpRoot p n ^ (p ^ n) = 1 :=
  Subtype.ext (by
    rw [SubmonoidClass.coe_pow]
    change ((padicAlgClRoot p n : PadicAlgCl p) : ℂ_[p]) ^ (p ^ n) = 1
    rw [PadicComplex.coe_eq, ← map_pow, (isPrimitiveRoot_padicAlgClRoot p n).pow_eq_one, map_one])

private lemma ocpRoot_succ_pow (n : ℕ) : ocpRoot p (n + 1) ^ p = ocpRoot p n :=
  Subtype.ext (by
    rw [SubmonoidClass.coe_pow]
    change ((padicAlgClRoot p (n + 1) : PadicAlgCl p) : ℂ_[p]) ^ p =
      ((padicAlgClRoot p n : PadicAlgCl p) : ℂ_[p])
    rw [PadicComplex.coe_eq, PadicComplex.coe_eq, ← map_pow, padicAlgClRoot_succ_pow])

private lemma ocpRoot_add_pow (m n : ℕ) : ocpRoot p (m + n) ^ (p ^ n) = ocpRoot p m := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', pow_mul, ← Nat.add_assoc, ocpRoot_succ_pow, ih]

private lemma ocpRoot_one_ne_one : ocpRoot p 1 ≠ 1 := fun h ↦ by
  have hv : algebraMap (PadicAlgCl p) ℂ_[p] (padicAlgClRoot p 1) =
      algebraMap (PadicAlgCl p) ℂ_[p] 1 := by
    rw [← PadicComplex.coe_eq, map_one]
    exact congrArg Subtype.val h
  have h1 : padicAlgClRoot p 1 = 1 := (algebraMap (PadicAlgCl p) ℂ_[p]).injective hv
  exact (isPrimitiveRoot_padicAlgClRoot p 1).ne_one (by simpa using hp.out.one_lt) h1

private lemma ocpRoot_gal_eq (g : Field.absoluteGaloisGroup ℚ_[p]) (n : ℕ) :
    g • ocpRoot p n = ocpRoot p n ^
      (PadicInt.toZModPow n (localCyclotomicCharacter p ℚ_[p] g : ℤ_[p])).val := by
  apply Subtype.ext
  rw [SubmonoidClass.coe_pow]
  change _root_.Iwasawa.padicComplexGalHom p g ((padicAlgClRoot p n : PadicAlgCl p) : ℂ_[p]) =
    ((padicAlgClRoot p n : PadicAlgCl p) : ℂ_[p]) ^ _
  rw [_root_.Iwasawa.padicComplexGalHom_coe, padicAlgClRoot_gal_eq p g n,
    PadicComplex.coe_eq p (padicAlgClRoot p n ^ _), map_pow, ← PadicComplex.coe_eq]

private lemma ocpRoot_pow_mod (n : ℕ) {a b : ℕ} (h : (a : ZMod (p ^ n)) = (b : ZMod (p ^ n))) :
    ocpRoot p n ^ a = ocpRoot p n ^ b := by
  have hmod : a % (p ^ n) = b % (p ^ n) := by
    have h1 := congrArg ZMod.val h
    rwa [ZMod.val_natCast, ZMod.val_natCast] at h1
  rw [← Nat.div_add_mod a (p ^ n), pow_add, pow_mul, ocpRoot_pow_eq_one, one_pow, one_mul,
    ← Nat.div_add_mod b (p ^ n), pow_add, pow_mul, ocpRoot_pow_eq_one, one_pow, one_mul, hmod]

private def epsPowPerf (z : ℤ_[p]) : Perfection (ModP (OCp p) p) p :=
  ⟨fun n ↦ Ideal.Quotient.mk _ (ocpRoot p n ^ (PadicInt.toZModPow n z).val), fun n ↦ by
    dsimp only
    rw [← map_pow, ← pow_mul, mul_comm, pow_mul, ocpRoot_succ_pow]
    congr 1
    apply ocpRoot_pow_mod p n
    have hcomp := RingHom.congr_fun
      (PadicInt.zmod_cast_comp_toZModPow (p := p) n (n + 1) (Nat.le_succ n)) z
    simp only [RingHom.comp_apply] at hcomp
    have h1 : (((PadicInt.toZModPow (n + 1) z).val : ℕ) : ZMod (p ^ n)) =
        ZMod.castHom (pow_dvd_pow p (Nat.le_succ n)) (ZMod (p ^ n))
          (PadicInt.toZModPow (n + 1) z) := by
      conv_rhs => rw [← ZMod.natCast_zmod_val (PadicInt.toZModPow (n + 1) z)]
      rw [map_natCast]
    rw [h1, hcomp, ZMod.natCast_zmod_val]⟩

private def epsPow (z : ℤ_[p]) : PreTilt (OCp p) p :=
  PreTilt.equivPerfection.symm (epsPowPerf p z)

private lemma coeff_epsPow (z : ℤ_[p]) (n : ℕ) :
    PreTilt.coeff n (epsPow p z) =
      Ideal.Quotient.mk _ (ocpRoot p n ^ (PadicInt.toZModPow n z).val) := by
  rw [epsPow, PreTilt.coeff_equivPerfection_symm]
  rfl

private lemma untilt_epsPow (z : ℤ_[p]) : (epsPow p z).untilt = 1 := by
  rw [epsPow, PreTilt.untilt_equivPerfection_symm]
  refine Perfection.teichmuller₀_spec fun n ↦
    ⟨ocpRoot p n ^ (PadicInt.toZModPow n z).val, rfl, ?_⟩
  rw [← pow_mul, mul_comm, pow_mul, ocpRoot_pow_eq_one, one_pow]
  exact SModEq.refl _

private lemma epsPow_add (z1 z2 : ℤ_[p]) :
    epsPow p (z1 + z2) = epsPow p z1 * epsPow p z2 := by
  refine PreTilt.ext fun n ↦ ?_
  rw [map_mul, coeff_epsPow, coeff_epsPow, coeff_epsPow, ← map_mul, ← pow_add]
  congr 1
  apply ocpRoot_pow_mod p n
  rw [Nat.cast_add, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, map_add]

private def epsTilt : PreTilt (OCp p) p := epsPow p 1

private lemma coeff_epsTilt (n : ℕ) :
    PreTilt.coeff n (epsTilt p) = Ideal.Quotient.mk _ (ocpRoot p n) := by
  rw [epsTilt, coeff_epsPow]
  congr 1
  have h1 : ocpRoot p n ^ (PadicInt.toZModPow n (1 : ℤ_[p])).val = ocpRoot p n ^ 1 :=
    ocpRoot_pow_mod p n (by rw [ZMod.natCast_zmod_val, map_one, Nat.cast_one])
  rw [h1, pow_one]

private lemma untilt_epsTilt : (epsTilt p).untilt = 1 := untilt_epsPow p 1

private lemma epsPow_natCast (m : ℕ) : epsPow p (m : ℤ_[p]) = epsTilt p ^ m := by
  refine PreTilt.ext fun n ↦ ?_
  rw [map_pow, coeff_epsPow, coeff_epsTilt, ← map_pow]
  congr 1
  exact ocpRoot_pow_mod p n (by rw [ZMod.natCast_zmod_val, map_natCast])

private lemma epsPow_p_pow_mul (k : ℕ) (z : ℤ_[p]) :
    epsPow p ((p : ℤ_[p]) ^ k * z) = epsPow p z ^ (p ^ k) := by
  refine PreTilt.ext fun n ↦ ?_
  rw [map_pow, coeff_epsPow, coeff_epsPow, ← map_pow, ← pow_mul]
  congr 1
  apply ocpRoot_pow_mod p n
  rw [Nat.cast_mul, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, map_mul, map_pow, map_natCast,
    mul_comm, Nat.cast_pow]

private lemma periodTiltMap_gal_epsTilt (g : Field.absoluteGaloisGroup ℚ_[p]) :
    periodTiltMap p (MulSemiringAction.toRingHom (Field.absoluteGaloisGroup ℚ_[p]) (OCp p) g)
      (epsTilt p) = epsPow p (localCyclotomicCharacter p ℚ_[p] g : ℤ_[p]) := by
  refine PreTilt.ext fun n ↦ ?_
  have h1 : PreTilt.coeff n (periodTiltMap p
      (MulSemiringAction.toRingHom (Field.absoluteGaloisGroup ℚ_[p]) (OCp p) g) (epsTilt p)) =
      modPRingHom p (MulSemiringAction.toRingHom _ (OCp p) g) (PreTilt.coeff n (epsTilt p)) :=
    rfl
  rw [h1, coeff_epsTilt, coeff_epsPow, modPRingHom_mk]
  congr 1
  exact ocpRoot_gal_eq p g n

private def epsRootP : PreTilt (OCp p) p :=
  (frobeniusEquiv (PreTilt (OCp p) p) p).symm (epsTilt p)

private lemma epsRootP_pow_p : epsRootP p ^ p = epsTilt p :=
  frobeniusEquiv_symm_pow_p (PreTilt (OCp p) p) p (epsTilt p)

private lemma coeff_epsRootP (n : ℕ) :
    PreTilt.coeff n (epsRootP p) = Ideal.Quotient.mk _ (ocpRoot p (n + 1)) := by
  have h := PreTilt.coeff_iterate_frobeniusEquiv_symm (O := OCp p) (p := p) n 1 (epsTilt p)
  simp only [Function.iterate_one] at h
  rw [epsRootP, h, coeff_epsTilt]

private lemma untilt_epsRootP : (epsRootP p).untilt = ocpRoot p 1 := by
  rw [← PreTilt.teichmuller₀_equivPerfection]
  refine Perfection.teichmuller₀_spec fun n ↦ ⟨ocpRoot p (n + 1), ?_, ?_⟩
  · rw [PreTilt.coeff_equivPerfection]
    exact (coeff_epsRootP p n).symm
  · rw [add_comm n 1, ocpRoot_add_pow p 1 n]
    exact SModEq.refl _

/-- Cyclotomic distinguished generator $\xi_{\mathrm{cyc}} = \sum_{i=0}^{p-1} [\varepsilon^{i/p}]$
of $\ker(\theta) \subset A_{\mathrm{inf}}(\mathcal{O}_{\mathbb{C}_p})$. -/
def xiCyc : Ainf p (OCp p) :=
  ∑ i ∈ Finset.range p, WittVector.teichmuller p (epsRootP p ^ i)

private lemma teichmuller_epsRootP_sub_one_mul_xiCyc :
    (WittVector.teichmuller p (epsRootP p) - 1) * xiCyc p =
      WittVector.teichmuller p (epsTilt p) - 1 := by
  have hsum : xiCyc p = ∑ i ∈ Finset.range p, (WittVector.teichmuller p (epsRootP p)) ^ i := by
    rw [xiCyc]
    exact Finset.sum_congr rfl fun i _ ↦ map_pow (WittVector.teichmuller p) (epsRootP p) i
  rw [hsum, mul_comm, geom_sum_mul, ← map_pow, epsRootP_pow_p]

private lemma fontaineTheta_xiCyc :
    WittVector.fontaineTheta (OCp p) p (xiCyc p) = 0 := by
  have hθ : WittVector.fontaineTheta (OCp p) p (xiCyc p) =
      ∑ i ∈ Finset.range p, (ocpRoot p 1) ^ i := by
    rw [xiCyc, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [WittVector.fontaineTheta_teichmuller, map_pow, untilt_epsRootP]
  rw [hθ]
  have hmul : (ocpRoot p 1 - 1) * ∑ i ∈ Finset.range p, (ocpRoot p 1) ^ i = 0 := by
    rw [mul_comm, geom_sum_mul, show ocpRoot p 1 ^ p = ocpRoot p 1 ^ (p ^ 1) by simp,
      ocpRoot_pow_eq_one, sub_self]
  exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr (ocpRoot_one_ne_one p))

private lemma xiCyc_isDistinguished : (xiCyc p).IsDistinguished := by
  rw [WittVector.isDistinguished_iff]
  let Ξ : WittVector p ℤ[X] :=
    ∑ i ∈ Finset.range p, WittVector.teichmuller p ((Polynomial.X : ℤ[X]) ^ i)
  have hgh0 : WittVector.ghostComponent 0 Ξ = ∑ i ∈ Finset.range p, (Polynomial.X : ℤ[X]) ^ i := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ by simp
  have hc0 : Ξ.coeff 0 = ∑ i ∈ Finset.range p, (Polynomial.X : ℤ[X]) ^ i := by
    have h0 : WittVector.ghostComponent 0 Ξ = Ξ.coeff 0 := by
      rw [WittVector.ghostComponent_apply, wittPolynomial_zero, MvPolynomial.aeval_X]
    exact h0.symm.trans hgh0
  have hgh1_a : WittVector.ghostComponent 1 Ξ =
      (p : ℤ[X]) * Ξ.coeff 1 + (Ξ.coeff 0) ^ p := by
    rw [WittVector.ghostComponent_apply, wittPolynomial_one]
    simp [MvPolynomial.aeval_X]
  have hgh1_b : WittVector.ghostComponent 1 Ξ =
      ∑ i ∈ Finset.range p, ((Polynomial.X : ℤ[X]) ^ i) ^ p := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ by
      simp only [WittVector.ghostComponent_teichmuller, pow_one]
  have heval1 : (Ξ.coeff 1).eval 1 = 1 - (p : ℤ) ^ (p - 1) := by
    have h := congrArg (Polynomial.evalRingHom (1 : ℤ)) (hgh1_a.symm.trans hgh1_b)
    simp only [map_add, map_mul, map_natCast, map_pow, map_sum, hc0,
      Polynomial.coe_evalRingHom, Polynomial.eval_X, one_pow, Finset.sum_const,
      Finset.card_range, nsmul_eq_mul, mul_one] at h
    have hp_ne : (p : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hp.out.ne_zero
    have hp_pow : (p : ℤ) ^ p = (p : ℤ) * (p : ℤ) ^ (p - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel hp.out.pos]
    apply mul_left_cancel₀ hp_ne
    linarith
  have hdvd : (Polynomial.X - 1 : ℤ[X]) ∣ (Ξ.coeff 1 - Polynomial.C (1 - (p : ℤ) ^ (p - 1))) := by
    rw [← Polynomial.C_1, Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def, Polynomial.eval_sub,
      Polynomial.eval_C, heval1, sub_self]
  obtain ⟨Q, hQ⟩ := hdvd
  have hΞ1 : Ξ.coeff 1 = Polynomial.C (1 - (p : ℤ) ^ (p - 1)) + (Polynomial.X - 1) * Q :=
    eq_add_of_sub_eq' hQ
  let ev : ℤ[X] →+* PreTilt (OCp p) p :=
    Polynomial.eval₂RingHom (Int.castRingHom _) (epsRootP p)
  have hmap_Ξ : WittVector.map ev Ξ = xiCyc p := by
    rw [map_sum, xiCyc]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [WittVector.map_teichmuller, map_pow]
    simp [ev]
  have hcoeff1 : (xiCyc p).coeff 1 = 1 + (epsRootP p - 1) * ev Q := by
    have hC : ev (Polynomial.C (1 - (p : ℤ) ^ (p - 1))) = 1 := by
      change Polynomial.eval₂ (Int.castRingHom _) (epsRootP p)
        (Polynomial.C (1 - (p : ℤ) ^ (p - 1))) = 1
      rw [Polynomial.eval₂_C]
      simp only [map_sub, map_one, map_pow, map_natCast]
      have hp0 : (p : PreTilt (OCp p) p) = 0 := CharP.cast_eq_zero _ p
      have hpm1 : p - 1 ≠ 0 := by have := hp.out.two_le; omega
      rw [hp0, zero_pow hpm1, sub_zero]
    have hX : ev Polynomial.X = epsRootP p := by simp [ev]
    rw [← hmap_Ξ, WittVector.map_coeff, hΞ1, map_add, map_mul, hC, map_sub, map_one, hX]
  rw [hcoeff1]
  let u : PreTilt (OCp p) p := -((epsRootP p - 1) * ev Q)
  have h1u : 1 + (epsRootP p - 1) * ev Q = 1 - u := by simp only [u]; ring
  rw [h1u]
  let y : PreTilt (OCp p) p := (epsRootP p - 1) ^ (p - 1)
  have hy_coeff0 : PreTilt.coeff 0 y = 0 := by
    rw [show y = (epsRootP p - 1) ^ (p - 1) from rfl, map_pow, map_sub, map_one, coeff_epsRootP,
      ← map_one (Ideal.Quotient.mk _), ← map_sub, ← map_pow, Ideal.Quotient.eq_zero_iff_mem,
      Ideal.mem_span_singleton]
    have hnorm_pow : ‖(((ocpRoot p 1 - 1) ^ (p - 1) : OCp p) : ℂ_[p])‖ = (p : ℝ)⁻¹ := by
      have h1 := norm_padicAlgClRoot_sub_one_pow p 0
      simp only [pow_zero, one_mul] at h1
      rw [← PadicComplex.norm_extends] at h1
      have hcoe : (((ocpRoot p 1 - 1) ^ (p - 1) : OCp p) : ℂ_[p]) =
          ((padicAlgClRoot p 1 - 1 : PadicAlgCl p) : ℂ_[p]) ^ (p - 1) := by
        rw [SubmonoidClass.coe_pow, AddSubgroupClass.coe_sub, OneMemClass.coe_one]
        change (((padicAlgClRoot p 1 : PadicAlgCl p) : ℂ_[p]) - 1) ^ (p - 1) = _
        rw [PadicComplex.coe_eq p (padicAlgClRoot p 1 - 1), map_sub, map_one,
          ← PadicComplex.coe_eq]
      rw [hcoe, norm_pow, h1]
    have hp_ne : (p : ℂ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
    let w : ℂ_[p] := (((ocpRoot p 1 - 1) ^ (p - 1) : OCp p) : ℂ_[p]) / (p : ℂ_[p])
    have hw_mem : w ∈ powerBoundedSubring ℂ_[p] := by
      rw [mem_powerBoundedSubring, isPowerBounded_iff_norm_le_one]
      simp only [w, norm_div, hnorm_pow, PadicComplex.norm_p]
      exact le_of_eq (div_self (inv_ne_zero (Nat.cast_ne_zero.mpr hp.out.ne_zero)))
    refine ⟨⟨w, hw_mem⟩, Subtype.ext ?_⟩
    change (((ocpRoot p 1 - 1) ^ (p - 1) : OCp p) : ℂ_[p]) = (p : ℂ_[p]) * w
    simp only [w, mul_div_cancel₀ _ hp_ne]
  have hy_compl : IsAdicComplete (Ideal.span {y}) (PreTilt (OCp p) p) := by
    let e : PreTilt (OCp p) p ≃+* Perfection (ModP (OCp p) p) p := PreTilt.equivPerfection
    have he0 : Perfection.coeff (ModP (OCp p) p) p 0 (e y) = 0 := by
      rw [show e y = PreTilt.equivPerfection y from rfl, PreTilt.coeff_equivPerfection]
      exact hy_coeff0
    have hc : IsAdicComplete (Ideal.span {e y}) (Perfection (ModP (OCp p) p) p) :=
      Perfection.isAdicComplete_span_singleton_of_coeff_zero_eq_zero he0
    have hmap : (Ideal.span {y}).map (e : PreTilt (OCp p) p →+* Perfection (ModP (OCp p) p) p) =
        Ideal.span {e y} := by
      rw [Ideal.map_span, Set.image_singleton, RingEquiv.coe_toRingHom]
    exact (IsAdicComplete.congr_ringEquiv (Ideal.span {y}) e).mp (hmap.symm ▸ hc)
  have hu_pow_mem : -u ^ (p - 1) ∈ Ideal.span {y} := by
    refine neg_mem ?_
    rw [Ideal.mem_span_singleton]
    refine ⟨(-ev Q) ^ (p - 1), ?_⟩
    simp only [u, y]
    rw [show -((epsRootP p - 1) * ev Q) = (epsRootP p - 1) * (-ev Q) by ring, mul_pow]
  have hu_pow_unit : IsUnit (1 - u ^ (p - 1)) := by
    have hjac : -u ^ (p - 1) ∈ Ring.jacobson (PreTilt (OCp p) p) :=
      (IsAdicComplete.le_jacobson (Ideal.span {y})) hu_pow_mem
    have h := (Ring.mem_jacobson_iff.mp hjac) 1
    rwa [mul_one, add_comm, ← sub_eq_add_neg] at h
  have hfac : (1 - u) * ∑ j ∈ Finset.range (p - 1), u ^ j = 1 - u ^ (p - 1) := by
    rw [mul_comm, geom_sum_mul_neg]
  exact isUnit_of_mul_isUnit_left (hfac.symm ▸ hu_pow_unit)

theorem ker_fontaineTheta_eq_span_xiCyc :
    RingHom.ker (WittVector.fontaineTheta (OCp p) p) = Ideal.span {xiCyc p} := by
  have hker : xiCyc p ∈ RingHom.ker (WittVector.fontaineTheta (powerBoundedSubring ℂ_[p]) p) :=
    RingHom.mem_ker.mpr (fontaineTheta_xiCyc p)
  have hplus : Huber.IsRingOfIntegralElements (powerBoundedSubring ℂ_[p]) :=
    isRingOfIntegralElements_powerBoundedSubring ℂ_[p]
  exact (hplus.ker_fontaineTheta_eq_span_iff_isDistinguished (p := p) hker).mpr
    (xiCyc_isDistinguished p)

end CyclotomicTilt

/-! ### 4. Fontaine's period $t = \log([\varepsilon])$, irreducibility, and Galois action -/

section FontainePeriodT

variable (p : ℕ) [hp : Fact p.Prime]

private lemma teichmuller_sub_one_mem_kerThetaInvP {y : PreTilt (OCp p) p} (hy : y.untilt = 1) :
    algebraMap (Ainf p (OCp p)) (WInvP p) (WittVector.teichmuller p y) - 1 ∈ kerThetaInvP p := by
  rw [← map_one (algebraMap (Ainf p (OCp p)) (WInvP p)), ← map_sub, RingHom.mem_ker,
    fontaineThetaInvertP_algebraMap, map_sub, map_one, WittVector.fontaineTheta_teichmuller,
    hy, sub_self, map_zero]

/-- Fontaine's $p$-adic period $t = \log([\varepsilon]) \in B_{\mathrm{dR}}^+$. -/
def fontainePeriodT : BdRPlus p :=
  bdrLog p (algebraMap (Ainf p (OCp p)) (WInvP p) (WittVector.teichmuller p (epsTilt p)))
    (teichmuller_sub_one_mem_kerThetaInvP p (untilt_epsTilt p))

theorem irreducible_fontainePeriodT : Irreducible (fontainePeriodT p) := by
  let ϖW : WInvP p := algebraMap (Ainf p (OCp p)) (WInvP p) (xiCyc p)
  let ϖ : BdRPlus p := AdicCompletion.of (kerThetaInvP p) (WInvP p) ϖW
  have hker_inv : kerThetaInvP p = Ideal.span {ϖW} :=
    ker_fontaineThetaInvertP_eq_span (ker_fontaineTheta_eq_span_xiCyc p)
  have hmax : IsLocalRing.maximalIdeal (BdRPlus p) = Ideal.span {ϖ} := by
    rw [← IsPerfectoidField.ker_fontaineThetaDeRhamField_eq_maximalIdeal (p := p) (K := ℂ_[p])]
    have hker_eq : RingHom.ker (IsPerfectoidField.fontaineThetaDeRhamField (p := p) (K := ℂ_[p])) =
        RingHom.ker (fontaineThetaDeRham (OCp p) p) := by
      ext x
      rw [RingHom.mem_ker, RingHom.mem_ker, IsPerfectoidField.fontaineThetaDeRhamField_apply]
      exact map_eq_zero_iff _ (IsPerfectoidField.powerBoundedSubringInvertPEquiv (p := p)
        (K := ℂ_[p])).injective
    rw [hker_eq]
    exact ker_fontaineThetaDeRham_eq_span (ker_fontaineTheta_eq_span_xiCyc p)
  have hϖ_ne : ϖ ≠ 0 := by
    intro h0
    have hm : IsLocalRing.maximalIdeal (BdRPlus p) = ⊥ := by
      rw [hmax, h0, Ideal.span_singleton_zero]
    exact IsDiscreteValuationRing.not_a_field (BdRPlus p) hm
  have hϖ_irr : Irreducible ϖ :=
    IsDiscreteValuationRing.irreducible_of_span_eq_maximalIdeal ϖ hϖ_ne hmax
  let u0W : WInvP p :=
    algebraMap (Ainf p (OCp p)) (WInvP p) (WittVector.teichmuller p (epsRootP p) - 1)
  let u0 : BdRPlus p := AdicCompletion.of (kerThetaInvP p) (WInvP p) u0W
  have hu0_theta : IsPerfectoidField.fontaineThetaDeRhamField (p := p) (K := ℂ_[p]) u0 =
      ((ocpRoot p 1 - 1 : OCp p) : ℂ_[p]) := by
    dsimp only [u0, u0W]
    rw [IsPerfectoidField.fontaineThetaDeRhamField_of, fontaineThetaInvertP_algebraMap,
      IsPerfectoidField.powerBoundedSubringInvertPEquiv_algebraMap, map_sub, map_one,
      WittVector.fontaineTheta_teichmuller, untilt_epsRootP]
  have hprod : AdicCompletion.of (kerThetaInvP p) (WInvP p)
      (algebraMap (Ainf p (OCp p)) (WInvP p) (WittVector.teichmuller p (epsTilt p)) - 1) =
      u0 * ϖ := by
    have hW : algebraMap (Ainf p (OCp p)) (WInvP p) (WittVector.teichmuller p (epsTilt p)) - 1 =
        u0W * ϖW := by
      rw [← map_one (algebraMap (Ainf p (OCp p)) (WInvP p)), ← map_sub,
        ← teichmuller_epsRootP_sub_one_mul_xiCyc p, map_mul]
    rw [hW]
    exact map_mul (algebraMap (WInvP p) (BdRPlus p)) u0W ϖW
  have hev2 : bdrEvalₐ p 2 (fontainePeriodT p - u0 * ϖ) = 0 := by
    rw [map_sub, fontainePeriodT, bdrLog_evalₐ, ← hprod, bdrEvalₐ_of]
    have hlog2 : logTruncPoly 2 = Polynomial.X := by
      rw [logTruncPoly]
      have hico : Finset.Ico 1 2 = {1} := by decide
      rw [hico, Finset.sum_singleton]; simp
    rw [hlog2, Polynomial.aeval_X, sub_self]
  let diff2 : BdRPlusA p := fontainePeriodT p - u0 * ϖ
  have hfg : (kerThetaInvP p).FG := by rw [hker_inv]; exact Submodule.fg_span_singleton _
  have hle2 : (kerThetaInvP p) ^ 2 ≤ (kerThetaInvP p) ^ 2 • (⊤ : Ideal (WInvP p)) :=
    le_of_eq (by simp)
  have hmem2 : diff2 ∈ (kerThetaInvP p) ^ 2 • (⊤ : Submodule (WInvP p) (BdRPlusA p)) := by
    rw [AdicCompletion.pow_smul_top_eq_ker_eval (I := kerThetaInvP p) (M := WInvP p) (n := 2) hfg,
      LinearMap.mem_ker, ← AdicCompletion.factor_evalₐ_eq_eval (kerThetaInvP p) diff2 hle2]
    change Submodule.factor hle2 (bdrEvalₐ p 2 (fontainePeriodT p - u0 * ϖ)) = 0
    rw [hev2, map_zero]
  have hmem2' : diff2 ∈ Ideal.span {ϖW} ^ 2 • (⊤ : Submodule (WInvP p) (BdRPlusA p)) := by
    have hsub : (kerThetaInvP p) ^ 2 • (⊤ : Submodule (WInvP p) (BdRPlusA p)) =
        Ideal.span {ϖW} ^ 2 • (⊤ : Submodule (WInvP p) (BdRPlusA p)) :=
      congrArg (fun I : Ideal (WInvP p) ↦ I ^ 2 • (⊤ : Submodule (WInvP p) (BdRPlusA p))) hker_inv
    exact hsub ▸ hmem2
  obtain ⟨r, hr⟩ := (mem_span_singleton_pow_smul_top_iff ϖW 2 _).mp hmem2'
  let rB : BdRPlus p := r
  have hsmul : ϖW ^ 2 • r = (ϖ ^ 2 * rB : BdRPlus p) := by
    change algebraMap (WInvP p) (BdRPlusA p) (ϖW ^ 2) * r = _
    rw [map_pow]; rfl
  have hrB : fontainePeriodT p - u0 * ϖ = ϖ ^ 2 * rB := by
    rw [← hsmul, hr]
  have ht_eq : fontainePeriodT p = ϖ * (u0 + ϖ * rB) := by
    have h1 := eq_add_of_sub_eq hrB
    calc fontainePeriodT p = ϖ ^ 2 * rB + u0 * ϖ := h1
      _ = ϖ * (u0 + ϖ * rB) := by ring
  have hunit : IsUnit (u0 + ϖ * rB) := by
    rw [← IsLocalRing.notMem_maximalIdeal,
      ← IsPerfectoidField.ker_fontaineThetaDeRhamField_eq_maximalIdeal (p := p) (K := ℂ_[p]),
      RingHom.mem_ker, map_add, map_mul]
    have hϖ0 : IsPerfectoidField.fontaineThetaDeRhamField (p := p) (K := ℂ_[p]) ϖ = 0 := by
      rw [← RingHom.mem_ker,
        IsPerfectoidField.ker_fontaineThetaDeRhamField_eq_maximalIdeal (p := p) (K := ℂ_[p]),
        hmax]
      exact Ideal.mem_span_singleton_self ϖ
    rw [hϖ0, zero_mul, add_zero, hu0_theta]
    intro h0
    exact ocpRoot_one_ne_one p (sub_eq_zero.mp (Subtype.ext h0))
  obtain ⟨v, hv⟩ := hunit
  have hassoc : Associated ϖ (fontainePeriodT p) := ⟨v, by rw [hv, ht_eq]⟩
  exact hassoc.irreducible hϖ_irr

private def logIntAinf (N : ℕ) (y : PreTilt (OCp p) p) : Ainf p (OCp p) :=
  ∑ j ∈ Finset.Ico 1 N,
    ((-1 : ℤ) ^ (j - 1) : Ainf p (OCp p)) * (((N - 1)! / j : ℕ) : Ainf p (OCp p)) *
      (WittVector.teichmuller p y - 1) ^ j

private lemma algebraMap_logIntAinf (N : ℕ) (y : PreTilt (OCp p) p) :
    algebraMap (Ainf p (OCp p)) (WInvP p) (logIntAinf p N y) =
      (((N - 1)! : ℕ) : WInvP p) *
        Polynomial.aeval (algebraMap (Ainf p (OCp p)) (WInvP p) (WittVector.teichmuller p y) - 1)
          (logTruncPoly N) := by
  rw [logIntAinf, logTruncPoly, map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj1 : 1 ≤ j := (Finset.mem_Ico.mp hj).1
  have hjN : j < N := (Finset.mem_Ico.mp hj).2
  have hjdvd : j ∣ (N - 1)! := Nat.dvd_factorial (by omega) (by omega)
  have hjmul : ((N - 1)! / j) * j = (N - 1)! := Nat.div_mul_cancel hjdvd
  have hq : ((N - 1)! : ℚ) * (j : ℚ)⁻¹ = (((N - 1)! / j : ℕ) : ℚ) := by
    have hj0 : (j : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have h1 : (((N - 1)! / j : ℕ) : ℚ) * (j : ℚ) = ((N - 1)! : ℚ) := by
      rw [← Nat.cast_mul, hjmul]
    rw [← h1, mul_assoc, mul_inv_cancel₀ hj0, mul_one]
  rw [map_mul, map_mul, map_pow, map_intCast, Int.cast_neg, Int.cast_one, map_natCast,
    map_pow, map_sub, map_one, map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X]
  have hC : algebraMap ℚ (WInvP p) ((-1 : ℚ) ^ (j - 1) * (j : ℚ)⁻¹) =
      (-1 : WInvP p) ^ (j - 1) * algebraMap ℚ (WInvP p) (j : ℚ)⁻¹ := by
    rw [map_mul, map_pow, map_neg, map_one]
  rw [hC]
  have hrat_eq : (((N - 1)! : ℕ) : WInvP p) * algebraMap ℚ (WInvP p) (j : ℚ)⁻¹ =
      (((N - 1)! / j : ℕ) : WInvP p) := by
    have h1 : (((N - 1)! : ℕ) : WInvP p) = algebraMap ℚ (WInvP p) ((N - 1)! : ℚ) := by simp
    rw [h1, ← map_mul, hq]; simp
  calc (-1 : WInvP p) ^ (j - 1) * (((N - 1)! / j : ℕ) : WInvP p) *
        (algebraMap (Ainf p (OCp p)) (WInvP p) (WittVector.teichmuller p y) - 1) ^ j
      = (-1 : WInvP p) ^ (j - 1) *
          ((((N - 1)! : ℕ) : WInvP p) * algebraMap ℚ (WInvP p) (j : ℚ)⁻¹) *
          (algebraMap (Ainf p (OCp p)) (WInvP p) (WittVector.teichmuller p y) - 1) ^ j := by
        rw [hrat_eq]
    _ = (((N - 1)! : ℕ) : WInvP p) *
          ((-1 : WInvP p) ^ (j - 1) * algebraMap ℚ (WInvP p) (j : ℚ)⁻¹ *
            (algebraMap (Ainf p (OCp p)) (WInvP p) (WittVector.teichmuller p y) - 1) ^ j) := by
        ring

private lemma quotient_mk_sub_mul_fac {A : Type*} [CommRing A] (I : Ideal A) (n : ℕ)
    (z a b : A) :
    Ideal.Quotient.mk I ((n : A) * a - z * ((n : A) * b)) =
      (n : A ⧸ I) * (Ideal.Quotient.mk I a - Ideal.Quotient.mk I z * Ideal.Quotient.mk I b) := by
  rw [map_sub, map_mul, map_mul, map_mul, map_natCast]; ring

private lemma bdrLog_epsPow_eval_diff (z : ℤ_[p]) (N : ℕ) :
    Ideal.Quotient.mk ((kerThetaInvP p) ^ N)
      (algebraMap (Ainf p (OCp p)) (WInvP p)
        (logIntAinf p N (epsPow p z) - padicIntToAinf p (OCp p) z * logIntAinf p N (epsTilt p))) =
      (((N - 1)! : ℕ) : WInvP p ⧸ (kerThetaInvP p) ^ N) *
        bdrEvalₐ p N
          (bdrLog p (algebraMap (Ainf p (OCp p)) (WInvP p)
              (WittVector.teichmuller p (epsPow p z)))
            (teichmuller_sub_one_mem_kerThetaInvP p (untilt_epsPow p z)) -
            padicToBdRPlus p (z : ℚ_[p]) * fontainePeriodT p) := by
  have hzW : algebraMap (Ainf p (OCp p)) (WInvP p) (padicIntToAinf p (OCp p) z) =
      padicToWInvP p (z : ℚ_[p]) := (padicToWInvP_padicInt p z).symm
  have hzB : bdrEvalₐ p N (padicToBdRPlus p (z : ℚ_[p])) =
      Ideal.Quotient.mk ((kerThetaInvP p) ^ N) (padicToWInvP p (z : ℚ_[p])) := by
    rw [padicToBdRPlus_apply, bdrEvalₐ_of]
  rw [map_sub (bdrEvalₐ p N), map_mul (bdrEvalₐ p N), fontainePeriodT, bdrLog_evalₐ, bdrLog_evalₐ,
    hzB, map_sub (algebraMap (Ainf p (OCp p)) (WInvP p)),
    map_mul (algebraMap (Ainf p (OCp p)) (WInvP p)), hzW,
    algebraMap_logIntAinf, algebraMap_logIntAinf]
  exact quotient_mk_sub_mul_fac ((kerThetaInvP p) ^ N) (N - 1)! _ _ _

private lemma bdrLog_epsPow_decomp (z : ℤ_[p]) (k : ℕ) :
    ∃ c : ℤ_[p],
      bdrLog p (algebraMap (Ainf p (OCp p)) (WInvP p) (WittVector.teichmuller p (epsPow p z)))
          (teichmuller_sub_one_mem_kerThetaInvP p (untilt_epsPow p z)) -
        padicToBdRPlus p (z : ℚ_[p]) * fontainePeriodT p =
      (p : BdRPlus p) ^ k *
        (bdrLog p (algebraMap (Ainf p (OCp p)) (WInvP p) (WittVector.teichmuller p (epsPow p c)))
            (teichmuller_sub_one_mem_kerThetaInvP p (untilt_epsPow p c)) -
          padicToBdRPlus p (c : ℚ_[p]) * fontainePeriodT p) := by
  let a : ℕ := (PadicInt.toZModPow k z).val
  have hmem : z - (a : ℤ_[p]) ∈ Ideal.span {(p : ℤ_[p]) ^ k} := by
    rw [← PadicInt.ker_toZModPow k, RingHom.mem_ker, map_sub, map_natCast,
      ZMod.natCast_zmod_val, sub_self]
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp hmem
  have hz_eq : z = (a : ℤ_[p]) + (p : ℤ_[p]) ^ k * c := eq_add_of_sub_eq' hc
  refine ⟨c, ?_⟩
  have heps_mul : epsPow p z = epsTilt p ^ a * (epsPow p c) ^ (p ^ k) := by
    rw [hz_eq, epsPow_add, epsPow_natCast, epsPow_p_pow_mul]
  have hW_mul : algebraMap (Ainf p (OCp p)) (WInvP p) (WittVector.teichmuller p (epsPow p z)) =
      (algebraMap (Ainf p (OCp p)) (WInvP p) (WittVector.teichmuller p (epsTilt p))) ^ a *
        (algebraMap (Ainf p (OCp p)) (WInvP p)
          (WittVector.teichmuller p (epsPow p c))) ^ (p ^ k) := by
    rw [heps_mul, map_mul, map_pow, map_pow, map_mul, map_pow, map_pow]
  have h1 : bdrLog p (algebraMap (Ainf p (OCp p)) (WInvP p)
          (WittVector.teichmuller p (epsPow p z)))
        (teichmuller_sub_one_mem_kerThetaInvP p (untilt_epsPow p z)) =
      bdrLog p
        ((algebraMap (Ainf p (OCp p)) (WInvP p) (WittVector.teichmuller p (epsTilt p))) ^ a *
          (algebraMap (Ainf p (OCp p)) (WInvP p)
            (WittVector.teichmuller p (epsPow p c))) ^ (p ^ k))
        (mul_sub_one_mem_kerThetaInvP p
          (pow_sub_one_mem_kerThetaInvP p
            (teichmuller_sub_one_mem_kerThetaInvP p (untilt_epsTilt p)) a)
          (pow_sub_one_mem_kerThetaInvP p
            (teichmuller_sub_one_mem_kerThetaInvP p (untilt_epsPow p c)) (p ^ k))) := by
    refine bdrPlus_ext_evalₐ p fun N ↦ ?_
    rw [bdrLog_evalₐ, bdrLog_evalₐ, hW_mul]
  have hbm := bdrLog_mul p
    (pow_sub_one_mem_kerThetaInvP p
      (teichmuller_sub_one_mem_kerThetaInvP p (untilt_epsTilt p)) a)
    (pow_sub_one_mem_kerThetaInvP p
      (teichmuller_sub_one_mem_kerThetaInvP p (untilt_epsPow p c)) (p ^ k))
  have hlog_eq :
      bdrLog p (algebraMap (Ainf p (OCp p)) (WInvP p) (WittVector.teichmuller p (epsPow p z)))
        (teichmuller_sub_one_mem_kerThetaInvP p (untilt_epsPow p z)) =
      (a : BdRPlus p) * fontainePeriodT p +
        (p : BdRPlus p) ^ k *
          bdrLog p (algebraMap (Ainf p (OCp p)) (WInvP p)
              (WittVector.teichmuller p (epsPow p c)))
            (teichmuller_sub_one_mem_kerThetaInvP p (untilt_epsPow p c)) := by
    rw [h1, hbm, bdrLog_pow, bdrLog_pow, Nat.cast_pow]
    rfl
  have hz_alg : padicToBdRPlus p (z : ℚ_[p]) =
      (a : BdRPlus p) + (p : BdRPlus p) ^ k * padicToBdRPlus p (c : ℚ_[p]) := by
    have hq : (z : ℚ_[p]) = (a : ℚ_[p]) + (p : ℚ_[p]) ^ k * (c : ℚ_[p]) := by
      rw [hz_eq]; push_cast; rfl
    rw [hq, map_add, map_natCast, map_mul, map_pow, map_natCast]
  rw [hlog_eq, hz_alg]; ring

private lemma bdrLog_epsPow_eq (z : ℤ_[p]) :
    bdrLog p (algebraMap (Ainf p (OCp p)) (WInvP p) (WittVector.teichmuller p (epsPow p z)))
      (teichmuller_sub_one_mem_kerThetaInvP p (untilt_epsPow p z)) =
    padicToBdRPlus p (z : ℚ_[p]) * fontainePeriodT p := by
  refine sub_eq_zero.mp (bdrPlus_ext_evalₐ p fun N ↦ ?_)
  rw [map_zero]
  let AinfQ := Ainf p (OCp p) ⧸ Ideal.span {xiGen p} ^ N
  have _ : IsAdicComplete (Ideal.span {(p : Ainf p (OCp p))}) AinfQ :=
    isAdicComplete_ainf_quot_xiGen_pow p N
  let D : Ainf p (OCp p) :=
    logIntAinf p N (epsPow p z) - padicIntToAinf p (OCp p) z * logIntAinf p N (epsTilt p)
  have hD_eval := bdrLog_epsPow_eval_diff p z N
  have hD_zero : Ideal.Quotient.mk (Ideal.span {xiGen p} ^ N) D = 0 := by
    refine IsHausdorff.haus' (I := Ideal.span {(p : Ainf p (OCp p))}) _ fun k ↦ ?_
    obtain ⟨c, hc⟩ := bdrLog_epsPow_decomp p z k
    let Ec : Ainf p (OCp p) :=
      logIntAinf p N (epsPow p c) - padicIntToAinf p (OCp p) c * logIntAinf p N (epsTilt p)
    have hEc_eval := bdrLog_epsPow_eval_diff p c N
    have hdiff_W : algebraMap (Ainf p (OCp p)) (WInvP p) (D - (p : Ainf p (OCp p)) ^ k * Ec) ∈
        Ideal.span {xiW p} ^ N := by
      rw [← kerThetaInvP_eq_span_xiW p, ← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_mul,
        map_pow, map_natCast, map_sub, map_mul, map_pow, map_natCast, hD_eval, hEc_eval, hc,
        map_mul, map_pow, map_natCast]
      ring
    have hdiff_A : D - (p : Ainf p (OCp p)) ^ k * Ec ∈ Ideal.span {xiGen p} ^ N :=
      mem_span_xiGen_pow_of_algebraMap_mem_span_xiW_pow p hdiff_W
    rw [SModEq.zero]
    refine (mem_span_singleton_pow_smul_top_iff (p : Ainf p (OCp p)) k _).mpr
      ⟨Ideal.Quotient.mk (Ideal.span {xiGen p} ^ N) Ec, ?_⟩
    symm
    change Ideal.Quotient.mk (Ideal.span {xiGen p} ^ N) D =
      Ideal.Quotient.mk (Ideal.span {xiGen p} ^ N) ((p : Ainf p (OCp p)) ^ k * Ec)
    exact Ideal.Quotient.eq.mpr hdiff_A
  have hD_mem : D ∈ Ideal.span {xiGen p} ^ N := Ideal.Quotient.eq_zero_iff_mem.mp hD_zero
  have hD_W0 : Ideal.Quotient.mk ((kerThetaInvP p) ^ N)
      (algebraMap (Ainf p (OCp p)) (WInvP p) D) = 0 := by
    rw [Ideal.Quotient.eq_zero_iff_mem, kerThetaInvP_eq_span_xiW p, Ideal.span_singleton_pow]
    rw [Ideal.span_singleton_pow] at hD_mem
    rcases Ideal.mem_span_singleton.mp hD_mem with ⟨q, hq⟩
    exact Ideal.mem_span_singleton.mpr ⟨algebraMap _ _ q, by
      rw [hq, map_mul, map_pow, ← xiW_def p]⟩
  rw [hD_eval] at hD_W0
  have hunit_fac : IsUnit ((((N - 1)! : ℕ) : WInvP p ⧸ (kerThetaInvP p) ^ N)) := by
    have hne : (((N - 1)! : ℕ) : ℚ_[p]) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (N - 1))
    have hu : IsUnit ((((N - 1)! : ℕ) : WInvP p)) := by
      simpa [map_natCast] using (IsUnit.mk0 _ hne).map (padicToWInvP p)
    simpa using hu.map (Ideal.Quotient.mk ((kerThetaInvP p) ^ N))
  exact hunit_fac.mul_right_eq_zero.mp hD_W0

/-- **Galois transformation law for Fontaine's period $t$**:
for every $g \in G_{\mathbb{Q}_p}$, $g \cdot t = \chi_{\mathrm{cyc}}(g) \cdot t$ in
$B_{\mathrm{dR}}^+$. -/
theorem smul_fontainePeriodT (g : Field.absoluteGaloisGroup ℚ_[p]) :
    g • fontainePeriodT p =
      algebraMap ℚ_[p] (BdRPlus p) ((localCyclotomicCharacter p ℚ_[p] g : ℤ_[p]) : ℚ_[p]) *
        fontainePeriodT p := by
  let χ : ℤ_[p] := (localCyclotomicCharacter p ℚ_[p] g : ℤ_[p])
  have hgeps : wInvPGalHom p g
      (algebraMap (Ainf p (OCp p)) (WInvP p) (WittVector.teichmuller p (epsTilt p))) =
      algebraMap (Ainf p (OCp p)) (WInvP p) (WittVector.teichmuller p (epsPow p χ)) := by
    rw [wInvPGalHom_algebraMap]
    congr 1
    change WittVector.map (periodTiltMap p (MulSemiringAction.toRingHom _ (OCp p) g))
      (WittVector.teichmuller p (epsTilt p)) = _
    rw [WittVector.map_teichmuller, periodTiltMap_gal_epsTilt p g]
  have hgt_eq : g • fontainePeriodT p =
      bdrLog p (algebraMap (Ainf p (OCp p)) (WInvP p) (WittVector.teichmuller p (epsPow p χ)))
        (teichmuller_sub_one_mem_kerThetaInvP p (untilt_epsPow p χ)) := by
    rw [fontainePeriodT, bdrLog_gal p g]
    refine bdrPlus_ext_evalₐ p fun N ↦ ?_
    rw [bdrLog_evalₐ, bdrLog_evalₐ, hgeps]
  exact hgt_eq.trans (bdrLog_epsPow_eq p χ)

end FontainePeriodT

end PaperLib.NumberTheory.EulerSystems.Kato.BcrisDeRhamEmbedding
