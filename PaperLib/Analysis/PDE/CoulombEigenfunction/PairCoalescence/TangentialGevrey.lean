/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PDE.CoulombEigenfunction.PairCoalescence.TangentialAnalytic

import PaperLib.Analysis.PDE.EllipticAnalytic.ConcentricH2
import Mathlib.Analysis.Complex.ExponentialBounds
import TauCeti.Analysis.Sobolev.W1p.Basic
import TauCeti.MeasureTheory.Function.LpSeminorm.AddMeasure
import TauCeti.MeasureTheory.Function.LpSeminorm.LpNorm

/-!
# Uniform Tangential Gevrey-1 $H^1$ Bounds for 3D-Singular Coulomb PDEs

This module upgrades the all-order tangential weak $H^1$ family constructed in
`PaperLib.Analysis.PDE.CoulombEigenfunction.PairCoalescence.TangentialAnalytic` to uniform
Gevrey-1 $H^1$ estimates when the smooth potential $W$ is real-analytic at $x_0 \in \Omega$.

Applying the scale-invariant concentric-ball Caccioppoli estimate
`exists_caccioppoli_coulomb_euc3d` in a Morrey–Nirenberg induction on shrinking balls
$B(x_0, 2 r_0 - m r_0 / N)$ yields uniform factorial growth bounds
$$\|D_l\|_{H^1(B(x_0, r_0 / 2))} \le M A^{|l|} |l|!$$
for every tangential multi-index list $l : \mathrm{List}\ (\mathrm{Fin}\ d)$.

## Main declarations

* `exists_tangential_gevrey_bound`: uniform Gevrey-1 $L^2$ and gradient $L^2$ bounds on
  `ball x₀ (r₀ / 2)` for all tangential weak derivatives of a weak solution of
  $-\Delta u + (c / \|\mathrm{proj}_3 x\| + W) u = 0$.
-/

@[expose] public section

open Filter InnerProductSpace MeasureTheory Metric Set Topology TopologicalSpace
open scoped ENNReal NNReal RealInnerProductSpace ContDiff BigOperators Distributions Gradient

open TauCeti

namespace CoulombEigenfunction

section TangentialGevrey

private lemma lpNorm_two_eq_sqrt {d : ℕ} {s : Set (EuclideanSpace ℝ (Fin (3 + d)))}
    {f : EuclideanSpace ℝ (Fin (3 + d)) → ℝ} (hf : MemLp f 2 (volume.restrict s)) :
    lpNorm f 2 (volume.restrict s) = Real.sqrt (∫ x in s, (f x) ^ 2) := by
  rw [lpNorm_eq_integral_norm_rpow_toReal two_ne_zero (by simp) hf.aestronglyMeasurable,
    Real.sqrt_eq_rpow]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs, one_div]

private lemma lpNorm_list_sum_le {d : ℕ} {s : Set (EuclideanSpace ℝ (Fin (3 + d)))}
    {α : Type*} : ∀ (L : List α) (f : α → EuclideanSpace ℝ (Fin (3 + d)) → ℝ),
      (∀ a ∈ L, MemLp (f a) 2 (volume.restrict s)) →
      lpNorm (fun x ↦ (L.map fun a ↦ f a x).sum) 2 (volume.restrict s) ≤
        (L.map fun a ↦ lpNorm (f a) 2 (volume.restrict s)).sum
  | [], _, _ => by simp
  | a :: L, f, h => by
      have ha := h a (List.mem_cons_self ..)
      have hL_mem : MemLp (fun x ↦ (L.map fun b ↦ f b x).sum) 2 (volume.restrict s) :=
        memLp_list_sum L f fun b hb ↦ h b (List.mem_cons_of_mem a hb)
      have hih := lpNorm_list_sum_le L f fun b hb ↦ h b (List.mem_cons_of_mem a hb)
      have hadd : lpNorm (fun x ↦ f a x + (L.map fun b ↦ f b x).sum) 2 (volume.restrict s) ≤
          lpNorm (f a) 2 (volume.restrict s) +
            lpNorm (fun x ↦ (L.map fun b ↦ f b x).sum) 2 (volume.restrict s) :=
        lpNorm_add_le ha one_le_two
      simp only [List.map_cons, List.sum_cons]
      linarith

private lemma lpNorm_mul_le_of_bdd {d : ℕ} {s : Set (EuclideanSpace ℝ (Fin (3 + d)))}
    (hs : MeasurableSet s) {a f : EuclideanSpace ℝ (Fin (3 + d)) → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (ha_m : AEStronglyMeasurable a (volume.restrict s)) (ha : ∀ x ∈ s, |a x| ≤ C)
    (hf : MemLp f 2 (volume.restrict s)) :
    lpNorm (fun x ↦ a x * f x) 2 (volume.restrict s) ≤ C * lpNorm f 2 (volume.restrict s) := by
  have hmul : MemLp (fun x ↦ a x * f x) 2 (volume.restrict s) := by
    refine hf.of_le_mul (c := C) (ha_m.mul hf.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem hs] with x hx
    rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (ha x hx) (abs_nonneg _)
  rw [lpNorm_two_eq_sqrt hmul, lpNorm_two_eq_sqrt hf, ← Real.sqrt_sq hC,
    ← Real.sqrt_mul (sq_nonneg C), ← integral_const_mul]
  refine Real.sqrt_le_sqrt (integral_mono_ae hmul.integrable_sq (hf.integrable_sq.const_mul _) ?_)
  filter_upwards [ae_restrict_mem hs] with x hx
  rw [mul_pow]
  have h1 : (a x) ^ 2 ≤ C ^ 2 := by
    rw [← sq_abs (a x)]
    exact pow_le_pow_left₀ (abs_nonneg _) (ha x hx) 2
  exact mul_le_mul_of_nonneg_right h1 (sq_nonneg _)

/-- Combinatorial Morrey–Nirenberg bound for the tangential Leibniz forcing sum on `ball x₀ R`. -/
private lemma lpNorm_tang_forcing_le {d : ℕ} {x₀ : EuclideanSpace ℝ (Fin (3 + d))} {R : ℝ}
    {W : EuclideanSpace ℝ (Fin (3 + d)) → ℝ} {U : Set (EuclideanSpace ℝ (Fin (3 + d)))}
    (hU : IsOpen U) (hsub : closedBall x₀ R ⊆ U) (hW : ContDiffOn ℝ ∞ W U)
    {C_W B M K : ℝ} (hCW : 0 ≤ C_W) (hB : 1 ≤ B) (hM : 0 ≤ M) (hK : 2 * B ≤ K)
    (hWb : ∀ l : List (Fin d), ∀ x ∈ closedBall x₀ R,
      |tangDeriv W l x| ≤ C_W * B ^ l.length * (l.length.factorial : ℝ))
    {N : ℕ} (hN : 1 ≤ N) {D : List (Fin d) → EuclideanSpace ℝ (Fin (3 + d)) → ℝ}
    (hD_lp : ∀ l : List (Fin d), MemLp (D l) 2 (volume.restrict (ball x₀ R)))
    {l : List (Fin d)} (hlN : l.length ≤ N)
    (hD_bd : ∀ l' : List (Fin d), l'.length < l.length →
      lpNorm (D l') 2 (volume.restrict (ball x₀ R)) ≤ M * (K * (N : ℝ)) ^ l'.length) :
    lpNorm (fun x ↦ -((tangProperSplits l).map fun p ↦ tangDeriv W p.1 x * D p.2 x).sum) 2
        (volume.restrict (ball x₀ R)) ≤
      2 * C_W * M * (K * (N : ℝ)) ^ l.length := by
  have hK_pos : 0 < K := by linarith
  have hN_nn : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  rw [show (fun x ↦ -((tangProperSplits l).map fun p ↦ tangDeriv W p.1 x * D p.2 x).sum) =
      -(fun x ↦ ((tangProperSplits l).map fun p ↦ tangDeriv W p.1 x * D p.2 x).sum) from rfl,
    lpNorm_neg]
  have hterm_lp : ∀ p ∈ tangProperSplits l,
      MemLp (fun x ↦ tangDeriv W p.1 x * D p.2 x) 2 (volume.restrict (ball x₀ R)) :=
    fun p _ ↦ by
      have hcd := tangDeriv_contDiffOn hU hW p.1
      refine (hD_lp p.2).of_le_mul (c := C_W * B ^ p.1.length * (p.1.length.factorial : ℝ))
        (((hcd.continuousOn.mono (ball_subset_closedBall.trans hsub)).aestronglyMeasurable
          isOpen_ball.measurableSet).mul (hD_lp p.2).aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_mem isOpen_ball.measurableSet] with x hx
      rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (hWb p.1 x (ball_subset_closedBall hx)) (abs_nonneg _)
  have h1 := lpNorm_list_sum_le (tangProperSplits l)
    (fun p x ↦ tangDeriv W p.1 x * D p.2 x) hterm_lp
  have h2 : ((tangProperSplits l).map fun p ↦
        lpNorm (fun x ↦ tangDeriv W p.1 x * D p.2 x) 2 (volume.restrict (ball x₀ R))).sum ≤
      ((tangProperSplits l).map fun p ↦
        (C_W * B ^ p.1.length * (p.1.length.factorial : ℝ)) *
          (M * (K * (N : ℝ)) ^ p.2.length)).sum := by
    have hle : ∀ L : List (List (Fin d) × List (Fin d)),
        (∀ p ∈ L, p ∈ tangProperSplits l) →
        (L.map fun p ↦
          lpNorm (fun x ↦ tangDeriv W p.1 x * D p.2 x) 2 (volume.restrict (ball x₀ R))).sum ≤
        (L.map fun p ↦
          (C_W * B ^ p.1.length * (p.1.length.factorial : ℝ)) *
            (M * (K * (N : ℝ)) ^ p.2.length)).sum := by
      intro L hL
      induction L with
      | nil => simp
      | cons p L ih =>
          have hp := hL p (List.mem_cons_self ..)
          have hlen := tangProperSplits_length_add l p hp
          have hcd := tangDeriv_contDiffOn hU hW p.1
          have hmul := lpNorm_mul_le_of_bdd isOpen_ball.measurableSet
            (by positivity : 0 ≤ C_W * B ^ p.1.length * (p.1.length.factorial : ℝ))
            ((hcd.continuousOn.mono (ball_subset_closedBall.trans hsub)).aestronglyMeasurable
              isOpen_ball.measurableSet)
            (fun x hx ↦ hWb p.1 x (ball_subset_closedBall hx)) (hD_lp p.2)
          have hDbd := hD_bd p.2 (by omega)
          have hhead : lpNorm (fun x ↦ tangDeriv W p.1 x * D p.2 x) 2
              (volume.restrict (ball x₀ R)) ≤
              (C_W * B ^ p.1.length * (p.1.length.factorial : ℝ)) *
                (M * (K * (N : ℝ)) ^ p.2.length) :=
            hmul.trans (mul_le_mul_of_nonneg_left hDbd (by positivity))
          have htail := ih fun q hq ↦ hL q (List.mem_cons_of_mem p hq)
          simp only [List.map_cons, List.sum_cons]
          linarith
    exact hle (tangProperSplits l) fun _ hp ↦ hp
  let F : ℕ → ℕ → ℝ := fun j m ↦
    (C_W * B ^ j * (j.factorial : ℝ)) * (M * (K * (N : ℝ)) ^ m)
  have hsum_eq := sum_tangProperSplits_length F l
  have hF0_nn : 0 ≤ F 0 l.length := by positivity
  have hgeo : ∑ j ∈ Finset.range (l.length + 1),
        (l.length.choose j : ℝ) * F j (l.length - j) ≤
      C_W * M * (K * (N : ℝ)) ^ l.length *
        ∑ j ∈ Finset.range (l.length + 1), (1 / 2 : ℝ) ^ j := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j hj ↦ ?_
    have hj_le : j ≤ l.length := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hdesc : (l.length.choose j : ℝ) * (j.factorial : ℝ) ≤ (N : ℝ) ^ j := by
      have h1 : l.length.choose j * j.factorial = l.length.descFactorial j := by
        rw [mul_comm]; exact (Nat.descFactorial_eq_factorial_mul_choose l.length j).symm
      exact_mod_cast h1.le.trans ((Nat.descFactorial_le_pow l.length j).trans
        (Nat.pow_le_pow_left hlN j))
    have hBK : B ^ j ≤ (1 / 2 : ℝ) ^ j * K ^ j := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (by linarith) (by linarith) j
    have hpow_split : (K * (N : ℝ)) ^ l.length =
        (K * (N : ℝ)) ^ j * (K * (N : ℝ)) ^ (l.length - j) := by
      rw [← pow_add, Nat.add_sub_of_le hj_le]
    calc (l.length.choose j : ℝ) * F j (l.length - j)
        = C_W * M * ((l.length.choose j : ℝ) * (j.factorial : ℝ)) * B ^ j *
            (K * (N : ℝ)) ^ (l.length - j) := by simp only [F]; ring
      _ ≤ C_W * M * (N : ℝ) ^ j * ((1 / 2 : ℝ) ^ j * K ^ j) *
            (K * (N : ℝ)) ^ (l.length - j) := by gcongr
      _ = C_W * M * ((K * (N : ℝ)) ^ j * (K * (N : ℝ)) ^ (l.length - j)) *
            (1 / 2 : ℝ) ^ j := by rw [mul_pow]; ring
      _ = C_W * M * (K * (N : ℝ)) ^ l.length * (1 / 2 : ℝ) ^ j := by rw [← hpow_split]
  have hsum_two : ∑ j ∈ Finset.range (l.length + 1), (1 / 2 : ℝ) ^ j ≤ 2 := by
    rw [geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]
    have h0 : 0 ≤ (1 / 2 : ℝ) ^ (l.length + 1) := by positivity
    have heq : ((1 / 2 : ℝ) ^ (l.length + 1) - 1) / (1 / 2 - 1) =
        2 - 2 * (1 / 2 : ℝ) ^ (l.length + 1) := by ring
    linarith
  have h3 : ((tangProperSplits l).map fun p ↦ F p.1.length p.2.length).sum ≤
      2 * C_W * M * (K * (N : ℝ)) ^ l.length := by
    have h4 : ∑ j ∈ Finset.range (l.length + 1),
          (l.length.choose j : ℝ) * F j (l.length - j) ≤
        2 * C_W * M * (K * (N : ℝ)) ^ l.length :=
      (hgeo.trans (mul_le_mul_of_nonneg_left hsum_two (by positivity))).trans_eq (by ring)
    linarith
  exact (h1.trans h2).trans h3

/-- Factorial Gevrey-1 bound for the tangential Leibniz forcing sum on a fixed ball `ball x₀ R`. -/
private lemma lpNorm_tang_forcing_factorial_le {d : ℕ} {x₀ : EuclideanSpace ℝ (Fin (3 + d))}
    {R : ℝ} {W : EuclideanSpace ℝ (Fin (3 + d)) → ℝ}
    {U : Set (EuclideanSpace ℝ (Fin (3 + d)))} (hU : IsOpen U) (hsub : closedBall x₀ R ⊆ U)
    (hW : ContDiffOn ℝ ∞ W U) {C_W B M A : ℝ} (hCW : 0 ≤ C_W) (hB : 1 ≤ B) (hM : 0 ≤ M)
    (hA : 2 * B ≤ A)
    (hWb : ∀ l : List (Fin d), ∀ x ∈ closedBall x₀ R,
      |tangDeriv W l x| ≤ C_W * B ^ l.length * (l.length.factorial : ℝ))
    {D : List (Fin d) → EuclideanSpace ℝ (Fin (3 + d)) → ℝ}
    (hD_lp : ∀ l : List (Fin d), MemLp (D l) 2 (volume.restrict (ball x₀ R)))
    (hD_bd : ∀ l' : List (Fin d),
      lpNorm (D l') 2 (volume.restrict (ball x₀ R)) ≤
        M * A ^ l'.length * (l'.length.factorial : ℝ))
    (l : List (Fin d)) :
    lpNorm (fun x ↦ -((tangProperSplits l).map fun p ↦ tangDeriv W p.1 x * D p.2 x).sum) 2
        (volume.restrict (ball x₀ R)) ≤
      2 * C_W * M * A ^ l.length * (l.length.factorial : ℝ) := by
  have hA_pos : 0 < A := by linarith
  rw [show (fun x ↦ -((tangProperSplits l).map fun p ↦ tangDeriv W p.1 x * D p.2 x).sum) =
      -(fun x ↦ ((tangProperSplits l).map fun p ↦ tangDeriv W p.1 x * D p.2 x).sum) from rfl,
    lpNorm_neg]
  have hterm_lp : ∀ p ∈ tangProperSplits l,
      MemLp (fun x ↦ tangDeriv W p.1 x * D p.2 x) 2 (volume.restrict (ball x₀ R)) :=
    fun p _ ↦ by
      have hcd := tangDeriv_contDiffOn hU hW p.1
      refine (hD_lp p.2).of_le_mul (c := C_W * B ^ p.1.length * (p.1.length.factorial : ℝ))
        (((hcd.continuousOn.mono (ball_subset_closedBall.trans hsub)).aestronglyMeasurable
          isOpen_ball.measurableSet).mul (hD_lp p.2).aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_mem isOpen_ball.measurableSet] with x hx
      rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (hWb p.1 x (ball_subset_closedBall hx)) (abs_nonneg _)
  have h1 := lpNorm_list_sum_le (tangProperSplits l)
    (fun p x ↦ tangDeriv W p.1 x * D p.2 x) hterm_lp
  have h2 : ((tangProperSplits l).map fun p ↦
        lpNorm (fun x ↦ tangDeriv W p.1 x * D p.2 x) 2 (volume.restrict (ball x₀ R))).sum ≤
      ((tangProperSplits l).map fun p ↦
        (C_W * B ^ p.1.length * (p.1.length.factorial : ℝ)) *
          (M * A ^ p.2.length * (p.2.length.factorial : ℝ))).sum := by
    have hle : ∀ L : List (List (Fin d) × List (Fin d)),
        (L.map fun p ↦
          lpNorm (fun x ↦ tangDeriv W p.1 x * D p.2 x) 2 (volume.restrict (ball x₀ R))).sum ≤
        (L.map fun p ↦
          (C_W * B ^ p.1.length * (p.1.length.factorial : ℝ)) *
            (M * A ^ p.2.length * (p.2.length.factorial : ℝ))).sum := by
      intro L
      induction L with
      | nil => simp
      | cons p L ih =>
          have hcd := tangDeriv_contDiffOn hU hW p.1
          have hmul := lpNorm_mul_le_of_bdd isOpen_ball.measurableSet
            (by positivity : 0 ≤ C_W * B ^ p.1.length * (p.1.length.factorial : ℝ))
            ((hcd.continuousOn.mono (ball_subset_closedBall.trans hsub)).aestronglyMeasurable
              isOpen_ball.measurableSet)
            (fun x hx ↦ hWb p.1 x (ball_subset_closedBall hx)) (hD_lp p.2)
          have hhead := hmul.trans (mul_le_mul_of_nonneg_left (hD_bd p.2) (by positivity))
          simp only [List.map_cons, List.sum_cons]
          linarith
    exact hle (tangProperSplits l)
  let G : ℕ → ℕ → ℝ := fun j k ↦
    (C_W * B ^ j * (j.factorial : ℝ)) * (M * A ^ k * (k.factorial : ℝ))
  have hsum_eq := sum_tangProperSplits_length G l
  have hG0_nn : 0 ≤ G 0 l.length := by positivity
  have hgeo : ∑ j ∈ Finset.range (l.length + 1),
        (l.length.choose j : ℝ) * G j (l.length - j) ≤
      C_W * M * A ^ l.length * (l.length.factorial : ℝ) *
        ∑ j ∈ Finset.range (l.length + 1), (1 / 2 : ℝ) ^ j := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j hj ↦ ?_
    have hj_le : j ≤ l.length := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hch : (l.length.choose j : ℝ) * (j.factorial : ℝ) *
        ((l.length - j).factorial : ℝ) = (l.length.factorial : ℝ) := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial hj_le
    have hBA : B ^ j ≤ (1 / 2 : ℝ) ^ j * A ^ j := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (by linarith) (by linarith) j
    have hApow : A ^ l.length = A ^ j * A ^ (l.length - j) := by
      rw [← pow_add, Nat.add_sub_of_le hj_le]
    calc (l.length.choose j : ℝ) * G j (l.length - j)
        = C_W * M * ((l.length.choose j : ℝ) * (j.factorial : ℝ) *
            ((l.length - j).factorial : ℝ)) * B ^ j * A ^ (l.length - j) := by
          simp only [G]; ring
      _ = C_W * M * (l.length.factorial : ℝ) * B ^ j * A ^ (l.length - j) := by rw [hch]
      _ ≤ C_W * M * (l.length.factorial : ℝ) * ((1 / 2 : ℝ) ^ j * A ^ j) *
            A ^ (l.length - j) := by gcongr
      _ = C_W * M * (A ^ j * A ^ (l.length - j)) * (l.length.factorial : ℝ) *
            (1 / 2 : ℝ) ^ j := by ring
      _ = C_W * M * A ^ l.length * (l.length.factorial : ℝ) * (1 / 2 : ℝ) ^ j := by
          rw [← hApow]
  have hsum_two : ∑ j ∈ Finset.range (l.length + 1), (1 / 2 : ℝ) ^ j ≤ 2 := by
    rw [geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]
    have h0 : 0 ≤ (1 / 2 : ℝ) ^ (l.length + 1) := by positivity
    have heq : ((1 / 2 : ℝ) ^ (l.length + 1) - 1) / (1 / 2 - 1) =
        2 - 2 * (1 / 2 : ℝ) ^ (l.length + 1) := by ring
    linarith
  have h3 : ∑ j ∈ Finset.range (l.length + 1),
        (l.length.choose j : ℝ) * G j (l.length - j) ≤
      2 * C_W * M * A ^ l.length * (l.length.factorial : ℝ) :=
    (hgeo.trans (mul_le_mul_of_nonneg_left hsum_two (by positivity))).trans_eq (by ring)
  exact (h1.trans h2).trans (by linarith)

/-- Shrinking-ball Morrey–Nirenberg induction step for `exists_tangential_gevrey_bound`. -/
private lemma tangential_gevrey_induction {d : ℕ} {c r₀ C_W B M₀ C_cac K : ℝ}
    {x₀ : EuclideanSpace ℝ (Fin (3 + d))}
    {U_an Bbig : Opens (EuclideanSpace ℝ (Fin (3 + d)))}
    {W : EuclideanSpace ℝ (Fin (3 + d)) → ℝ}
    (hr₀ : 0 < r₀) (hr₀_le1 : r₀ ≤ 1)
    (hsub2_U : closedBall x₀ (2 * r₀) ⊆ (U_an : Set (EuclideanSpace ℝ (Fin (3 + d)))))
    (hsub2_Bbig : closedBall x₀ (2 * r₀) ⊆ (Bbig : Set (EuclideanSpace ℝ (Fin (3 + d)))))
    (hW_cd : ContDiffOn ℝ ∞ W U_an)
    (hCW : 0 ≤ C_W) (hB : 1 ≤ B)
    (hW_tang_bdd : ∀ (l : List (Fin d)) {x : EuclideanSpace ℝ (Fin (3 + d))},
      x ∈ closedBall x₀ (2 * r₀) →
        |tangDeriv W l x| ≤ C_W * B ^ l.length * (l.length.factorial : ℝ))
    (hW_bdd0 : ∀ x ∈ closedBall x₀ (2 * r₀), |W x| ≤ C_W)
    (hC_cac : 0 ≤ C_cac)
    (hCac : ∀ {Omega : Opens (EuclideanSpace ℝ (Fin (3 + d)))}
        {W f : EuclideanSpace ℝ (Fin (3 + d)) → ℝ}
        {x₀ : EuclideanSpace ℝ (Fin (3 + d))} {R ρ : ℝ},
        0 < R → 0 < ρ → ρ ≤ 1 →
        closedBall x₀ (R + ρ) ⊆ Omega →
        ContinuousOn W (closedBall x₀ (R + ρ)) →
        (∀ x ∈ closedBall x₀ (R + ρ), |W x| ≤ C_W) →
        MemLp f 2 (volume.restrict (ball x₀ (R + ρ))) →
        ∀ {v : W1p (volume : Measure (EuclideanSpace ℝ (Fin (3 + d)))) Omega 2},
          (∀ φ : 𝓓(Omega, ℝ),
            (∫ x in Omega, ⟪W1p.gradient v x, ∇ (φ : _ → ℝ) x⟫_ℝ) +
              (∫ x in Omega, (c / ‖proj3 x‖ + W x) * W1p.value v x * φ x) =
              ∫ x in Omega, f x * φ x) →
          ∫ x in ball x₀ R, ‖W1p.gradient v x‖ ^ 2 ≤
            C_cac * (ρ⁻¹ ^ 2 * (∫ x in ball x₀ (R + ρ), (W1p.value v x) ^ 2) +
              ρ ^ 2 * ∫ x in ball x₀ (R + ρ), (f x) ^ 2))
    (Dbig : List (Fin d) → W1p (volume : Measure (EuclideanSpace ℝ (Fin (3 + d)))) Bbig 2)
    (hDbig_pde : ∀ l (φ : 𝓓(Bbig, ℝ)),
      (∫ x in Bbig, ⟪W1p.gradient (Dbig l) x, ∇ (φ : _ → ℝ) x⟫_ℝ) +
        (∫ x in Bbig, (c / ‖proj3 x‖ + W x) * W1p.value (Dbig l) x * φ x) =
        ∫ x in Bbig, (-((tangProperSplits l).map fun p ↦
          tangDeriv W p.1 x * W1p.value (Dbig p.2) x).sum) * φ x)
    (hD_le_grad : ∀ (l : List (Fin d)) (m : Fin d) {r : ℝ}, r ≤ 2 * r₀ →
      ∫ x in ball x₀ r, (W1p.value (Dbig (m :: l)) x) ^ 2 ≤
        ∫ x in ball x₀ r, ‖W1p.gradient (Dbig l) x‖ ^ 2)
    (hf_lp : ∀ (l : List (Fin d)) {r : ℝ}, r ≤ 2 * r₀ →
      MemLp (fun x ↦ -((tangProperSplits l).map fun p ↦
        tangDeriv W p.1 x * W1p.value (Dbig p.2) x).sum) 2 (volume.restrict (ball x₀ r)))
    (hM₀ : lpNorm (W1p.value (Dbig [])) 2 (volume.restrict (ball x₀ (2 * r₀))) ≤ M₀)
    (hM₀_pos : 0 < M₀) (hK_ge1 : 1 ≤ K) (hK_2B : 2 * B ≤ K)
    (hK_lin : 2 * Real.sqrt C_cac / r₀ + 4 * Real.sqrt C_cac * r₀ * C_W ≤ K) :
    ∀ (N : ℕ), 1 ≤ N → ∀ (m : ℕ), m ≤ N →
      ∀ (l : List (Fin d)), l.length = m →
        lpNorm (W1p.value (Dbig l)) 2
          (volume.restrict (ball x₀ (2 * r₀ - (m : ℝ) * (r₀ / (N : ℝ))))) ≤
          M₀ * (K * (N : ℝ)) ^ m := by
  let Cs : ℝ := Real.sqrt C_cac
  intro N hN m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro hmN l hl
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    have hN_ge1 : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr hN
    let ρ : ℝ := r₀ / (N : ℝ)
    have hρ_pos : 0 < ρ := div_pos hr₀ hN_pos
    have hρ_le1 : ρ ≤ 1 := (div_le_self hr₀.le hN_ge1).trans hr₀_le1
    cases l with
    | nil =>
        simp only [List.length_nil] at hl; subst hl
        simp only [Nat.cast_zero, zero_mul, sub_zero, pow_zero, mul_one]
        exact hM₀
    | cons i l' =>
        have hm_eq : m = l'.length + 1 := by simpa using hl.symm
        let k := l'.length
        have hk_lt : k < m := by omega
        have hk_leN : k ≤ N := by omega
        let R_m : ℝ := 2 * r₀ - (m : ℝ) * ρ
        have hR_m_pos : 0 < R_m := by
          have hm_le : (m : ℝ) * ρ ≤ r₀ := by
            calc (m : ℝ) * ρ = ((m : ℝ) / (N : ℝ)) * r₀ := by dsimp only [ρ]; ring
              _ ≤ 1 * r₀ := mul_le_mul_of_nonneg_right
                  ((div_le_one hN_pos).mpr (Nat.cast_le.mpr hmN)) hr₀.le
              _ = r₀ := one_mul r₀
          dsimp only [R_m]; linarith only [hm_le, hr₀]
        have hR_k_eq : R_m + ρ = 2 * r₀ - (k : ℝ) * ρ := by
          simp only [R_m, hm_eq, Nat.cast_add, Nat.cast_one]; ring
        have hR_k_le : R_m + ρ ≤ 2 * r₀ := by
          rw [hR_k_eq]; exact sub_le_self _ (mul_nonneg (Nat.cast_nonneg k) hρ_pos.le)
        have hR_m_le : R_m ≤ 2 * r₀ := by linarith only [hR_k_le, hρ_pos]
        have hsub_k : closedBall x₀ (R_m + ρ) ⊆ (Bbig : Set (EuclideanSpace ℝ (Fin (3 + d)))) :=
          (closedBall_subset_closedBall hR_k_le).trans hsub2_Bbig
        have hCac_l' := hCac hR_m_pos hρ_pos hρ_le1 hsub_k
          (hW_cd.continuousOn.mono ((closedBall_subset_closedBall hR_k_le).trans hsub2_U))
          (fun x hx ↦ hW_bdd0 x (closedBall_subset_closedBall hR_k_le hx))
          (hf_lp l' hR_k_le) (hDbig_pde l')
        have hsq_le : ∫ x in ball x₀ R_m, (W1p.value (Dbig (i :: l')) x) ^ 2 ≤
            C_cac * (ρ⁻¹ ^ 2 * (∫ x in ball x₀ (R_m + ρ), (W1p.value (Dbig l') x) ^ 2) +
              ρ ^ 2 * ∫ x in ball x₀ (R_m + ρ),
                (-((tangProperSplits l').map fun p ↦
                  tangDeriv W p.1 x * W1p.value (Dbig p.2) x).sum) ^ 2) :=
          (hD_le_grad l' i hR_m_le).trans hCac_l'
        have hsub_m_Bbig : ball x₀ R_m ⊆ (Bbig : Set (EuclideanSpace ℝ (Fin (3 + d)))) :=
          ball_subset_closedBall.trans ((closedBall_subset_closedBall hR_m_le).trans hsub2_Bbig)
        have hsub_k_Bbig : ball x₀ (R_m + ρ) ⊆ (Bbig : Set (EuclideanSpace ℝ (Fin (3 + d)))) :=
          ball_subset_closedBall.trans hsub_k
        have hmem_m : MemLp (W1p.value (Dbig (i :: l')) : _ → ℝ) 2
            (volume.restrict (ball x₀ R_m)) :=
          (Lp.memLp (W1p.value (Dbig (i :: l')))).mono_measure
            (Measure.restrict_mono hsub_m_Bbig le_rfl)
        have hmem_k : MemLp (W1p.value (Dbig l') : _ → ℝ) 2
            (volume.restrict (ball x₀ (R_m + ρ))) :=
          (Lp.memLp (W1p.value (Dbig l'))).mono_measure
            (Measure.restrict_mono hsub_k_Bbig le_rfl)
        have hL2_step :
            lpNorm (W1p.value (Dbig (i :: l'))) 2 (volume.restrict (ball x₀ R_m)) ≤
              Cs * (ρ⁻¹ *
                lpNorm (W1p.value (Dbig l')) 2 (volume.restrict (ball x₀ (R_m + ρ))) +
                ρ * lpNorm (fun x ↦ -((tangProperSplits l').map fun p ↦
                  tangDeriv W p.1 x * W1p.value (Dbig p.2) x).sum) 2
                  (volume.restrict (ball x₀ (R_m + ρ)))) := by
          have hflp_eq := lpNorm_two_eq_sqrt (hf_lp l' hR_k_le)
          rw [lpNorm_two_eq_sqrt hmem_m, lpNorm_two_eq_sqrt hmem_k, hflp_eq]
          have h1 := Real.sqrt_le_sqrt hsq_le
          rw [Real.sqrt_mul hC_cac] at h1
          refine h1.trans (mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _))
          refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
          rw [add_sq, mul_pow, mul_pow,
            Real.sq_sqrt (setIntegral_nonneg measurableSet_ball fun _ _ ↦ sq_nonneg _),
            Real.sq_sqrt (setIntegral_nonneg measurableSet_ball fun _ _ ↦ sq_nonneg _)]
          have hnn : 0 ≤ 2 * (ρ⁻¹ * Real.sqrt (∫ x in ball x₀ (R_m + ρ),
              (W1p.value (Dbig l') x) ^ 2)) *
            (ρ * Real.sqrt (∫ x in ball x₀ (R_m + ρ),
              (-((tangProperSplits l').map fun p ↦
                tangDeriv W p.1 x * W1p.value (Dbig p.2) x).sum) ^ 2)) := by positivity
          linarith only [hnn]
        have hIH_k : lpNorm (W1p.value (Dbig l')) 2 (volume.restrict (ball x₀ (R_m + ρ))) ≤
            M₀ * (K * (N : ℝ)) ^ k := by
          rw [hR_k_eq]; exact ih k hk_lt hk_leN l' rfl
        have hForc_k : lpNorm (fun x ↦ -((tangProperSplits l').map fun p ↦
              tangDeriv W p.1 x * W1p.value (Dbig p.2) x).sum) 2
              (volume.restrict (ball x₀ (R_m + ρ))) ≤
            2 * C_W * M₀ * (K * (N : ℝ)) ^ k := by
          refine lpNorm_tang_forcing_le U_an.isOpen
            ((closedBall_subset_closedBall hR_k_le).trans hsub2_U) hW_cd hCW hB hM₀_pos.le hK_2B
            (fun j x hx ↦ hW_tang_bdd j (closedBall_subset_closedBall hR_k_le hx))
            hN (fun j ↦ (Lp.memLp (W1p.value (Dbig j))).mono_measure
              (Measure.restrict_mono hsub_k_Bbig le_rfl)) hk_leN
            fun j hj ↦ ?_
          have hle_rad : R_m + ρ ≤ 2 * r₀ - (j.length : ℝ) * ρ := by
            have hjk : (j.length : ℝ) * ρ ≤ (k : ℝ) * ρ :=
              mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hj.le) hρ_pos.le
            linarith only [hR_k_eq, hjk]
          exact (lpNorm_mono_measure
            ((Lp.memLp (W1p.value (Dbig j))).mono_measure
              (Measure.restrict_mono (ball_subset_closedBall.trans
                ((closedBall_subset_closedBall (by
                  have hjj : 0 ≤ (j.length : ℝ) * ρ := mul_nonneg (Nat.cast_nonneg _) hρ_pos.le
                  linarith only [hjj])).trans hsub2_Bbig)) le_rfl))
            (Measure.restrict_mono (ball_subset_ball hle_rad) le_rfl)).trans
            (ih j.length (by omega) (by omega) j rfl)
        have hρinv : ρ⁻¹ = (N : ℝ) / r₀ := by simp only [ρ, inv_div]
        have hterm1 : Cs * (ρ⁻¹ * (M₀ * (K * (N : ℝ)) ^ k)) ≤
            (1 / 2 : ℝ) * (M₀ * (K * (N : ℝ)) ^ m) := by
          rw [hm_eq, pow_succ, hρinv]
          have hK1' : Cs / r₀ ≤ (1 / 2 : ℝ) * K := by
            have hnn : 0 ≤ 4 * Real.sqrt C_cac * r₀ * C_W := by positivity
            have h2 : 2 * (Real.sqrt C_cac / r₀) ≤ K := by
              rw [← mul_div_assoc]; linarith only [hK_lin, hnn]
            dsimp only [Cs]; linarith only [h2]
          have hfac : 0 ≤ M₀ * (K * (N : ℝ)) ^ k * (N : ℝ) := by positivity
          calc Cs * ((N : ℝ) / r₀ * (M₀ * (K * (N : ℝ)) ^ k))
              = (Cs / r₀) * (M₀ * (K * (N : ℝ)) ^ k * (N : ℝ)) := by ring
            _ ≤ ((1 / 2 : ℝ) * K) * (M₀ * (K * (N : ℝ)) ^ k * (N : ℝ)) :=
                mul_le_mul_of_nonneg_right hK1' hfac
            _ = (1 / 2 : ℝ) * (M₀ * ((K * (N : ℝ)) ^ k * (K * (N : ℝ)))) := by ring
        have hterm2 : Cs * (ρ * (2 * C_W * M₀ * (K * (N : ℝ)) ^ k)) ≤
            (1 / 2 : ℝ) * (M₀ * (K * (N : ℝ)) ^ m) := by
          rw [hm_eq, pow_succ]
          have hρ_le_r0 : ρ ≤ r₀ := div_le_self hr₀.le hN_ge1
          have hK2 : 2 * Cs * r₀ * C_W ≤ (1 / 2 : ℝ) * K := by
            have hnn : 0 ≤ 2 * Real.sqrt C_cac / r₀ := by positivity
            have h2 : 2 * (2 * Real.sqrt C_cac * r₀ * C_W) ≤ K := by
              have heq : 2 * (2 * Real.sqrt C_cac * r₀ * C_W) =
                  4 * Real.sqrt C_cac * r₀ * C_W := by ring
              linarith only [hK_lin, hnn, heq]
            dsimp only [Cs]; linarith only [h2]
          have hfac : 0 ≤ M₀ * (K * (N : ℝ)) ^ k := by positivity
          have h1 : 2 * Cs * ρ * C_W ≤ (1 / 2 : ℝ) * (K * (N : ℝ)) := by
            have hA : 2 * Cs * ρ * C_W ≤ 2 * Cs * r₀ * C_W :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hρ_le_r0 (by positivity)) hCW
            have hB' : (1 / 2 : ℝ) * K ≤ (1 / 2 : ℝ) * (K * (N : ℝ)) := by
              calc (1 / 2 : ℝ) * K = (1 / 2 : ℝ) * K * 1 := (mul_one _).symm
                _ ≤ (1 / 2 : ℝ) * K * (N : ℝ) :=
                    mul_le_mul_of_nonneg_left hN_ge1 (by linarith only [hK_ge1])
                _ = (1 / 2 : ℝ) * (K * (N : ℝ)) := by ring
            linarith only [hA, hK2, hB']
          calc Cs * (ρ * (2 * C_W * M₀ * (K * (N : ℝ)) ^ k))
              = (2 * Cs * ρ * C_W) * (M₀ * (K * (N : ℝ)) ^ k) := by ring
            _ ≤ ((1 / 2 : ℝ) * (K * (N : ℝ))) * (M₀ * (K * (N : ℝ)) ^ k) :=
                mul_le_mul_of_nonneg_right h1 hfac
            _ = (1 / 2 : ℝ) * (M₀ * ((K * (N : ℝ)) ^ k * (K * (N : ℝ)))) := by ring
        have hcomb : Cs * (ρ⁻¹ * lpNorm (W1p.value (Dbig l')) 2
              (volume.restrict (ball x₀ (R_m + ρ))) +
            ρ * lpNorm (fun x ↦ -((tangProperSplits l').map fun p ↦
              tangDeriv W p.1 x * W1p.value (Dbig p.2) x).sum) 2
              (volume.restrict (ball x₀ (R_m + ρ)))) ≤
            Cs * (ρ⁻¹ * (M₀ * (K * (N : ℝ)) ^ k)) +
              Cs * (ρ * (2 * C_W * M₀ * (K * (N : ℝ)) ^ k)) := by
          rw [← mul_add]
          refine mul_le_mul_of_nonneg_left (add_le_add
            (mul_le_mul_of_nonneg_left hIH_k (by positivity))
            (mul_le_mul_of_nonneg_left hForc_k hρ_pos.le)) (Real.sqrt_nonneg _)
        exact (hL2_step.trans hcomb).trans (by linarith only [hterm1, hterm2])

private lemma ae_list_map_mul_sum_eq {X α : Type*} {μ : Filter X}
    (a : α → X → ℝ) (f g : α → X → ℝ) :
    ∀ L : List α, (∀ p ∈ L, f p =ᶠ[μ] g p) →
      (fun x ↦ (L.map fun p ↦ a p x * f p x).sum) =ᶠ[μ]
        (fun x ↦ (L.map fun p ↦ a p x * g p x).sum)
  | [], _ => EventuallyEq.rfl
  | p :: L, h => by
      have hp := h p (List.mem_cons_self ..)
      have hL := ae_list_map_mul_sum_eq a f g L fun q hq ↦ h q (List.mem_cons_of_mem p hq)
      filter_upwards [hp, hL] with x hpx hLx
      simp only [List.map_cons, List.sum_cons, hpx, hLx]

private lemma restrictL_tang_leibniz_pde {d : ℕ} {c : ℝ}
    {Bbig B0 : Opens (EuclideanSpace ℝ (Fin (3 + d)))}
    (hB0_Bbig : B0 ≤ Bbig)
    {W : EuclideanSpace ℝ (Fin (3 + d)) → ℝ}
    (Dbig : List (Fin d) → W1p (volume : Measure (EuclideanSpace ℝ (Fin (3 + d)))) Bbig 2)
    (hDbig_pde : ∀ l (φ : 𝓓(Bbig, ℝ)),
      (∫ x in Bbig, ⟪W1p.gradient (Dbig l) x, ∇ (φ : _ → ℝ) x⟫_ℝ) +
        (∫ x in Bbig, (c / ‖proj3 x‖ + W x) * W1p.value (Dbig l) x * φ x) =
        ∫ x in Bbig, (-((tangProperSplits l).map fun p ↦
          tangDeriv W p.1 x * W1p.value (Dbig p.2) x).sum) * φ x)
    (l : List (Fin d)) (φ : 𝓓(B0, ℝ)) :
    (∫ x in B0, ⟪W1p.gradient (W1p.restrictL hB0_Bbig (Dbig l)) x, ∇ (φ : _ → ℝ) x⟫_ℝ) +
      (∫ x in B0, (c / ‖proj3 x‖ + W x) *
        W1p.value (W1p.restrictL hB0_Bbig (Dbig l)) x * φ x) =
      ∫ x in B0,
        (-((tangProperSplits l).map fun p ↦
          tangDeriv W p.1 x * W1p.value (W1p.restrictL hB0_Bbig (Dbig p.2)) x).sum) * φ x := by
  have hEq := weakCoulombPDE_restrict hB0_Bbig (hDbig_pde l) φ
  have hae := ae_list_map_mul_sum_eq
    (fun p x ↦ tangDeriv W p.1 x)
    (fun p x ↦ W1p.value (W1p.restrictL hB0_Bbig (Dbig p.2)) x)
    (fun p x ↦ W1p.value (Dbig p.2) x)
    (tangProperSplits l)
    (fun p _ ↦ W1p.value_restrictL_ae hB0_Bbig (Dbig p.2))
  refine hEq.trans (integral_congr_ae ?_)
  filter_upwards [hae] with x hx
  exact congrArg (fun t ↦ (-t) * φ x) hx.symm

private lemma restrictL_D_nil_eq {d : ℕ}
    {Omega U_an Bbig B0 : Opens (EuclideanSpace ℝ (Fin (3 + d)))}
    (hU_an_Ω : U_an ≤ Omega) (hBbig_U : Bbig ≤ U_an) (hB0_Bbig : B0 ≤ Bbig)
    (hB0_Ω : B0 ≤ Omega)
    {u : W1p (volume : Measure (EuclideanSpace ℝ (Fin (3 + d)))) Omega 2}
    {Dbig0 : W1p (volume : Measure (EuclideanSpace ℝ (Fin (3 + d)))) Bbig 2}
    (hDbig0 : Dbig0 = W1p.restrictL hBbig_U (W1p.restrictL hU_an_Ω u)) :
    W1p.restrictL hB0_Bbig Dbig0 = W1p.restrictL hB0_Ω u := by
  refine W1p.ext_value (Lp.ext ?_)
  have h1 : (W1p.value (W1p.restrictL hB0_Bbig Dbig0) : _ → ℝ) =ᵐ[volume.restrict (B0 : Set _)]
      W1p.value Dbig0 := W1p.value_restrictL_ae hB0_Bbig Dbig0
  have h2 : (W1p.value Dbig0 : _ → ℝ) =ᵐ[volume.restrict (B0 : Set _)]
      W1p.value (W1p.restrictL hU_an_Ω u) := by
    rw [hDbig0]
    exact ae_restrict_of_ae_restrict_of_subset (SetLike.coe_subset_coe.mpr hB0_Bbig)
      (W1p.value_restrictL_ae hBbig_U (W1p.restrictL hU_an_Ω u))
  have h3 : (W1p.value (W1p.restrictL hU_an_Ω u) : _ → ℝ) =ᵐ[volume.restrict (B0 : Set _)]
      W1p.value u :=
    ae_restrict_of_ae_restrict_of_subset
      (SetLike.coe_subset_coe.mpr (hB0_Bbig.trans hBbig_U))
      (W1p.value_restrictL_ae hU_an_Ω u)
  have h4 : (W1p.value (W1p.restrictL hB0_Ω u) : _ → ℝ) =ᵐ[volume.restrict (B0 : Set _)]
      W1p.value u := W1p.value_restrictL_ae hB0_Ω u
  exact ((h1.trans h2).trans h3).trans h4.symm

private lemma gevrey_l2_r0_bound {d : ℕ} {r₀ M₀ K A : ℝ}
    {x₀ : EuclideanSpace ℝ (Fin (3 + d))}
    {Bbig : Opens (EuclideanSpace ℝ (Fin (3 + d)))}
    (hr₀ : 0 < r₀)
    (hsub2_Bbig : closedBall x₀ (2 * r₀) ⊆ (Bbig : Set (EuclideanSpace ℝ (Fin (3 + d)))))
    (Dbig : List (Fin d) → W1p (volume : Measure (EuclideanSpace ℝ (Fin (3 + d)))) Bbig 2)
    (hM₀ : lpNorm (W1p.value (Dbig [])) 2 (volume.restrict (ball x₀ (2 * r₀))) ≤ M₀)
    (hM₀_nn : 0 ≤ M₀) (hK_nn : 0 ≤ K) (hA_3K : 3 * K ≤ A)
    (hMain : ∀ (N : ℕ), 1 ≤ N → ∀ (m : ℕ), m ≤ N →
      ∀ (l : List (Fin d)), l.length = m →
        lpNorm (W1p.value (Dbig l)) 2
          (volume.restrict (ball x₀ (2 * r₀ - (m : ℝ) * (r₀ / (N : ℝ))))) ≤
          M₀ * (K * (N : ℝ)) ^ m)
    (l : List (Fin d)) :
    lpNorm (W1p.value (Dbig l)) 2 (volume.restrict (ball x₀ r₀)) ≤
      M₀ * A ^ l.length * (l.length.factorial : ℝ) := by
  cases hlen : l.length with
  | zero =>
      have hl0 : l = [] := List.eq_nil_of_length_eq_zero hlen
      subst hl0
      simp only [pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one]
      have hmem0 : MemLp (W1p.value (Dbig []) : _ → ℝ) 2 (volume.restrict (ball x₀ (2 * r₀))) :=
        (Lp.memLp (W1p.value (Dbig []))).mono_measure
          (Measure.restrict_mono (ball_subset_closedBall.trans hsub2_Bbig) le_rfl)
      exact (lpNorm_mono_measure hmem0
        (Measure.restrict_mono (ball_subset_ball (by linarith only [hr₀])) le_rfl)).trans hM₀
  | succ k =>
      have hm1 : 1 ≤ l.length := by omega
      have hstep := hMain l.length hm1 l.length le_rfl l rfl
      have hl_ne : (l.length : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hrad : 2 * r₀ - (l.length : ℝ) * (r₀ / (l.length : ℝ)) = r₀ := by
        field_simp [hl_ne]; ring
      rw [hrad] at hstep
      have hpow_fac : ((l.length : ℝ) ^ l.length) ≤ Real.exp (l.length : ℝ) *
          (l.length.factorial : ℝ) := by
        have h1 := Real.pow_div_factorial_le_exp (l.length : ℝ) (Nat.cast_nonneg _) l.length
        rwa [div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos _))] at h1
      have hexp_le : Real.exp (l.length : ℝ) ≤ (3 : ℝ) ^ l.length := by
        rw [show (l.length : ℝ) = (l.length : ℕ) * (1 : ℝ) by ring, Real.exp_nat_mul]
        exact pow_le_pow_left₀ (Real.exp_pos 1).le
          (Real.exp_one_lt_d9.le.trans (by norm_num)) _
      calc lpNorm (W1p.value (Dbig l)) 2 (volume.restrict (ball x₀ r₀))
          ≤ M₀ * (K * (l.length : ℝ)) ^ l.length := hstep
        _ = M₀ * K ^ l.length * (l.length : ℝ) ^ l.length := by rw [mul_pow]; ring
        _ ≤ M₀ * K ^ l.length * ((3 : ℝ) ^ l.length * (l.length.factorial : ℝ)) := by
            have hfac : (l.length : ℝ) ^ l.length ≤ (3 : ℝ) ^ l.length *
                (l.length.factorial : ℝ) :=
              hpow_fac.trans (mul_le_mul_of_nonneg_right hexp_le (Nat.cast_nonneg _))
            exact mul_le_mul_of_nonneg_left hfac (by positivity)
        _ = M₀ * (3 * K) ^ l.length * (l.length.factorial : ℝ) := by rw [mul_pow]; ring
        _ ≤ M₀ * A ^ l.length * (l.length.factorial : ℝ) := by gcongr
        _ = M₀ * A ^ (k + 1) * ((k + 1).factorial : ℝ) := by rw [hlen]

private lemma gevrey_half_ball_l2_bound {d : ℕ} {r₀ M₀ A C_fin : ℝ}
    {x₀ : EuclideanSpace ℝ (Fin (3 + d))}
    {Bbig B0 : Opens (EuclideanSpace ℝ (Fin (3 + d)))}
    (hr₀ : 0 < r₀) (hB0_Bbig : B0 ≤ Bbig)
    (hB0_eq : (B0 : Set (EuclideanSpace ℝ (Fin (3 + d)))) = ball x₀ (2 * r₀))
    (hsub2_Bbig : closedBall x₀ (2 * r₀) ⊆ (Bbig : Set (EuclideanSpace ℝ (Fin (3 + d)))))
    (Dbig : List (Fin d) → W1p (volume : Measure (EuclideanSpace ℝ (Fin (3 + d)))) Bbig 2)
    (hM₀_nn : 0 ≤ M₀) (hA_nn : 0 ≤ A) (hC1 : 1 ≤ C_fin)
    (hL2_r0 : ∀ l : List (Fin d),
      lpNorm (W1p.value (Dbig l)) 2 (volume.restrict (ball x₀ r₀)) ≤
        M₀ * A ^ l.length * (l.length.factorial : ℝ))
    (l : List (Fin d)) :
    ∫ x in ball x₀ (r₀ / 2), (W1p.value (W1p.restrictL hB0_Bbig (Dbig l)) x) ^ 2 ≤
      ((C_fin * M₀) * A ^ l.length * (l.length.factorial : ℝ)) ^ 2 := by
  have hsub_half : ball x₀ (r₀ / 2) ⊆ (B0 : Set _) := by
    rw [hB0_eq]; exact ball_subset_ball (by linarith only [hr₀])
  have heq : ∫ x in ball x₀ (r₀ / 2),
        (W1p.value (W1p.restrictL hB0_Bbig (Dbig l)) x) ^ 2 =
      ∫ x in ball x₀ (r₀ / 2), (W1p.value (Dbig l) x) ^ 2 :=
    integral_congr_ae (by
      filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub_half
        (W1p.value_restrictL_ae hB0_Bbig (Dbig l))] with x hx; rw [hx])
  rw [heq]
  have hmem : MemLp (W1p.value (Dbig l) : _ → ℝ) 2 (volume.restrict (ball x₀ (r₀ / 2))) :=
    (Lp.memLp (W1p.value (Dbig l))).mono_measure
      (Measure.restrict_mono (hsub_half.trans (SetLike.coe_subset_coe.mpr hB0_Bbig)) le_rfl)
  have hmem_r0 : MemLp (W1p.value (Dbig l) : _ → ℝ) 2 (volume.restrict (ball x₀ r₀)) :=
    (Lp.memLp (W1p.value (Dbig l))).mono_measure
      (Measure.restrict_mono (ball_subset_closedBall.trans
        ((closedBall_subset_closedBall (by linarith only [hr₀])).trans hsub2_Bbig)) le_rfl)
  have hlp : lpNorm (W1p.value (Dbig l)) 2 (volume.restrict (ball x₀ (r₀ / 2))) ≤
      (C_fin * M₀) * A ^ l.length * (l.length.factorial : ℝ) := by
    have h1 := (lpNorm_mono_measure hmem_r0
      (Measure.restrict_mono (ball_subset_ball (by linarith only [hr₀] : r₀ / 2 ≤ r₀))
        le_rfl)).trans (hL2_r0 l)
    have hle : M₀ ≤ C_fin * M₀ := le_mul_of_one_le_left hM₀_nn hC1
    exact h1.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hle (pow_nonneg hA_nn _)) (Nat.cast_nonneg _))
  rw [lpNorm_two_eq_sqrt hmem] at hlp
  have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hlp 2
  rwa [Real.sq_sqrt (setIntegral_nonneg measurableSet_ball fun _ _ ↦ sq_nonneg _)] at hsq

private lemma gevrey_half_ball_grad_bound {d : ℕ} {c r₀ C_W B M₀ A C_cac C_fin : ℝ}
    {x₀ : EuclideanSpace ℝ (Fin (3 + d))}
    {U_an Bbig B0 : Opens (EuclideanSpace ℝ (Fin (3 + d)))}
    (hr₀ : 0 < r₀) (hr₀_le1 : r₀ ≤ 1) (hB0_Bbig : B0 ≤ Bbig)
    (hB0_eq : (B0 : Set (EuclideanSpace ℝ (Fin (3 + d)))) = ball x₀ (2 * r₀))
    (hsub2_U : closedBall x₀ (2 * r₀) ⊆ (U_an : Set (EuclideanSpace ℝ (Fin (3 + d)))))
    (hsub2_Bbig : closedBall x₀ (2 * r₀) ⊆ (Bbig : Set (EuclideanSpace ℝ (Fin (3 + d)))))
    {W : EuclideanSpace ℝ (Fin (3 + d)) → ℝ} (hW_cd : ContDiffOn ℝ ∞ W U_an)
    (hCW : 0 ≤ C_W) (hB : 1 ≤ B) (hM₀_nn : 0 ≤ M₀) (hA_2B : 2 * B ≤ A)
    (hW_tang_bdd : ∀ (l : List (Fin d)) {x : EuclideanSpace ℝ (Fin (3 + d))},
      x ∈ closedBall x₀ (2 * r₀) →
        |tangDeriv W l x| ≤ C_W * B ^ l.length * (l.length.factorial : ℝ))
    (hW_bdd0 : ∀ x ∈ closedBall x₀ (2 * r₀), |W x| ≤ C_W)
    (hC_cac : 0 ≤ C_cac)
    (hCfin_ge : Real.sqrt C_cac * (2 / r₀ + r₀ * C_W) ≤ C_fin)
    (hCac : ∀ {Omega : Opens (EuclideanSpace ℝ (Fin (3 + d)))}
        {W f : EuclideanSpace ℝ (Fin (3 + d)) → ℝ}
        {x₀ : EuclideanSpace ℝ (Fin (3 + d))} {R ρ : ℝ},
        0 < R → 0 < ρ → ρ ≤ 1 →
        closedBall x₀ (R + ρ) ⊆ Omega →
        ContinuousOn W (closedBall x₀ (R + ρ)) →
        (∀ x ∈ closedBall x₀ (R + ρ), |W x| ≤ C_W) →
        MemLp f 2 (volume.restrict (ball x₀ (R + ρ))) →
        ∀ {v : W1p (volume : Measure (EuclideanSpace ℝ (Fin (3 + d)))) Omega 2},
          (∀ φ : 𝓓(Omega, ℝ),
            (∫ x in Omega, ⟪W1p.gradient v x, ∇ (φ : _ → ℝ) x⟫_ℝ) +
              (∫ x in Omega, (c / ‖proj3 x‖ + W x) * W1p.value v x * φ x) =
              ∫ x in Omega, f x * φ x) →
          ∫ x in ball x₀ R, ‖W1p.gradient v x‖ ^ 2 ≤
            C_cac * (ρ⁻¹ ^ 2 * (∫ x in ball x₀ (R + ρ), (W1p.value v x) ^ 2) +
              ρ ^ 2 * ∫ x in ball x₀ (R + ρ), (f x) ^ 2))
    (Dbig : List (Fin d) → W1p (volume : Measure (EuclideanSpace ℝ (Fin (3 + d)))) Bbig 2)
    (hDbig_pde : ∀ l (φ : 𝓓(Bbig, ℝ)),
      (∫ x in Bbig, ⟪W1p.gradient (Dbig l) x, ∇ (φ : _ → ℝ) x⟫_ℝ) +
        (∫ x in Bbig, (c / ‖proj3 x‖ + W x) * W1p.value (Dbig l) x * φ x) =
        ∫ x in Bbig, (-((tangProperSplits l).map fun p ↦
          tangDeriv W p.1 x * W1p.value (Dbig p.2) x).sum) * φ x)
    (hf_lp : ∀ (l : List (Fin d)) {r : ℝ}, r ≤ 2 * r₀ →
      MemLp (fun x ↦ -((tangProperSplits l).map fun p ↦
        tangDeriv W p.1 x * W1p.value (Dbig p.2) x).sum) 2 (volume.restrict (ball x₀ r)))
    (hL2_r0 : ∀ l : List (Fin d),
      lpNorm (W1p.value (Dbig l)) 2 (volume.restrict (ball x₀ r₀)) ≤
        M₀ * A ^ l.length * (l.length.factorial : ℝ))
    (l : List (Fin d)) :
    ∫ x in ball x₀ (r₀ / 2), ‖W1p.gradient (W1p.restrictL hB0_Bbig (Dbig l)) x‖ ^ 2 ≤
      ((C_fin * M₀) * A ^ l.length * (l.length.factorial : ℝ)) ^ 2 := by
  have hsub_half : ball x₀ (r₀ / 2) ⊆ (B0 : Set _) := by
    rw [hB0_eq]; exact ball_subset_ball (by linarith only [hr₀])
  have heq : ∫ x in ball x₀ (r₀ / 2),
        ‖W1p.gradient (W1p.restrictL hB0_Bbig (Dbig l)) x‖ ^ 2 =
      ∫ x in ball x₀ (r₀ / 2), ‖W1p.gradient (Dbig l) x‖ ^ 2 :=
    integral_congr_ae (by
      filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub_half
        (W1p.gradient_restrictL_ae hB0_Bbig (Dbig l))] with x hx; rw [hx])
  rw [heq]
  have hrad_add : r₀ / 2 + r₀ / 2 = r₀ := by ring
  have hhalf_le1 : r₀ / 2 ≤ 1 := by linarith only [hr₀_le1]
  have hrad_sub_Bbig : closedBall x₀ (r₀ / 2 + r₀ / 2) ⊆
      (Bbig : Set (EuclideanSpace ℝ (Fin (3 + d)))) := by
    rw [hrad_add]
    exact (closedBall_subset_closedBall (by linarith only [hr₀])).trans hsub2_Bbig
  have hrad_cont : ContinuousOn W (closedBall x₀ (r₀ / 2 + r₀ / 2)) := by
    rw [hrad_add]
    exact hW_cd.continuousOn.mono
      ((closedBall_subset_closedBall (by linarith only [hr₀])).trans hsub2_U)
  have hrad_bdd : ∀ x ∈ closedBall x₀ (r₀ / 2 + r₀ / 2), |W x| ≤ C_W := by
    rw [hrad_add]
    exact fun x hx ↦ hW_bdd0 x (closedBall_subset_closedBall (by linarith only [hr₀]) hx)
  have hrad_lp : MemLp (fun x ↦ -((tangProperSplits l).map fun p ↦
        tangDeriv W p.1 x * W1p.value (Dbig p.2) x).sum) 2
      (volume.restrict (ball x₀ (r₀ / 2 + r₀ / 2))) := by
    rw [hrad_add]; exact hf_lp l (by linarith only [hr₀])
  have hCac_fin := hCac (by positivity : 0 < r₀ / 2) (by positivity : 0 < r₀ / 2)
    hhalf_le1 hrad_sub_Bbig hrad_cont hrad_bdd hrad_lp (hDbig_pde l)
  rw [hrad_add] at hCac_fin
  have hForc_r0 : lpNorm (fun x ↦ -((tangProperSplits l).map fun p ↦
        tangDeriv W p.1 x * W1p.value (Dbig p.2) x).sum) 2 (volume.restrict (ball x₀ r₀)) ≤
      2 * C_W * M₀ * A ^ l.length * (l.length.factorial : ℝ) :=
    lpNorm_tang_forcing_factorial_le U_an.isOpen
      ((closedBall_subset_closedBall (by linarith only [hr₀])).trans hsub2_U) hW_cd hCW hB
      hM₀_nn hA_2B
      (fun j x hx ↦ hW_tang_bdd j (closedBall_subset_closedBall (by linarith only [hr₀]) hx))
      (fun j ↦ (Lp.memLp (W1p.value (Dbig j))).mono_measure
        (Measure.restrict_mono (ball_subset_closedBall.trans
          ((closedBall_subset_closedBall (by linarith only [hr₀])).trans hsub2_Bbig)) le_rfl))
      hL2_r0 l
  have hv_r0_sq : ∫ x in ball x₀ r₀, (W1p.value (Dbig l) x) ^ 2 ≤
      (M₀ * A ^ l.length * (l.length.factorial : ℝ)) ^ 2 := by
    have hmem : MemLp (W1p.value (Dbig l) : _ → ℝ) 2 (volume.restrict (ball x₀ r₀)) :=
      (Lp.memLp (W1p.value (Dbig l))).mono_measure
        (Measure.restrict_mono (ball_subset_closedBall.trans
          ((closedBall_subset_closedBall (by linarith only [hr₀])).trans hsub2_Bbig)) le_rfl)
    have h1 := hL2_r0 l
    rw [lpNorm_two_eq_sqrt hmem] at h1
    have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
    rwa [Real.sq_sqrt (setIntegral_nonneg measurableSet_ball fun _ _ ↦ sq_nonneg _)] at hsq
  have hf_r0_sq : ∫ x in ball x₀ r₀,
        (-((tangProperSplits l).map fun p ↦
          tangDeriv W p.1 x * W1p.value (Dbig p.2) x).sum) ^ 2 ≤
      (2 * C_W * M₀ * A ^ l.length * (l.length.factorial : ℝ)) ^ 2 := by
    have h1 := hForc_r0
    rw [lpNorm_two_eq_sqrt (hf_lp l (by linarith only [hr₀]))] at h1
    have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
    rwa [Real.sq_sqrt (setIntegral_nonneg measurableSet_ball fun _ _ ↦ sq_nonneg _)] at hsq
  have hinv2 : (r₀ / 2)⁻¹ = 2 / r₀ := by field_simp [hr₀.ne']
  have hCs_sq : C_cac * ((2 / r₀) ^ 2 + (r₀ * C_W) ^ 2) ≤ C_fin ^ 2 := by
    have h1 : C_cac * ((2 / r₀) ^ 2 + (r₀ * C_W) ^ 2) ≤
        (Real.sqrt C_cac * (2 / r₀ + r₀ * C_W)) ^ 2 := by
      rw [mul_pow (Real.sqrt C_cac), Real.sq_sqrt hC_cac]
      have hsum_le : (2 / r₀) ^ 2 + (r₀ * C_W) ^ 2 ≤ (2 / r₀ + r₀ * C_W) ^ 2 := by
        have hnn : 0 ≤ 2 * (2 / r₀) * (r₀ * C_W) := by positivity
        linarith only [hnn, show (2 / r₀ + r₀ * C_W) ^ 2 =
          (2 / r₀) ^ 2 + (r₀ * C_W) ^ 2 + 2 * (2 / r₀) * (r₀ * C_W) by ring]
      exact mul_le_mul_of_nonneg_left hsum_le hC_cac
    exact h1.trans (pow_le_pow_left₀ (by positivity) hCfin_ge 2)
  have hfactor : C_cac *
        ((r₀ / 2)⁻¹ ^ 2 * (M₀ * A ^ l.length * (l.length.factorial : ℝ)) ^ 2 +
          (r₀ / 2) ^ 2 * (2 * C_W * M₀ * A ^ l.length * (l.length.factorial : ℝ)) ^ 2) =
      C_cac * ((2 / r₀) ^ 2 + (r₀ * C_W) ^ 2) *
        (M₀ * A ^ l.length * (l.length.factorial : ℝ)) ^ 2 := by
    rw [hinv2]; ring
  have hbound1 : C_cac *
        ((r₀ / 2)⁻¹ ^ 2 * (∫ x in ball x₀ r₀, (W1p.value (Dbig l) x) ^ 2) +
          (r₀ / 2) ^ 2 * ∫ x in ball x₀ r₀,
            (-((tangProperSplits l).map fun p ↦
              tangDeriv W p.1 x * W1p.value (Dbig p.2) x).sum) ^ 2) ≤
      C_cac * ((r₀ / 2)⁻¹ ^ 2 * (M₀ * A ^ l.length * (l.length.factorial : ℝ)) ^ 2 +
        (r₀ / 2) ^ 2 * (2 * C_W * M₀ * A ^ l.length * (l.length.factorial : ℝ)) ^ 2) :=
    mul_le_mul_of_nonneg_left (add_le_add
      (mul_le_mul_of_nonneg_left hv_r0_sq (sq_nonneg _))
      (mul_le_mul_of_nonneg_left hf_r0_sq (sq_nonneg _))) hC_cac
  calc ∫ x in ball x₀ (r₀ / 2), ‖W1p.gradient (Dbig l) x‖ ^ 2
      ≤ C_cac * ((2 / r₀) ^ 2 + (r₀ * C_W) ^ 2) *
          (M₀ * A ^ l.length * (l.length.factorial : ℝ)) ^ 2 :=
        (hCac_fin.trans hbound1).trans_eq hfactor
    _ ≤ C_fin ^ 2 * (M₀ * A ^ l.length * (l.length.factorial : ℝ)) ^ 2 :=
        mul_le_mul_of_nonneg_right hCs_sq (sq_nonneg _)
    _ = ((C_fin * M₀) * A ^ l.length * (l.length.factorial : ℝ)) ^ 2 := by ring

/-- **Tangential Gevrey-1 $H^1$ bounds for weak solutions of 3D-singular Coulomb PDEs.**
Suppose `u ∈ W^{1,2}(Omega)` solves `-Δ u + (c / ‖proj3 x‖ + W) u = 0` weakly on `Omega` and `W`
is real-analytic at `x₀ ∈ Omega`. Then there exist `r₀ > 0`, `M ≥ 0`, `A ≥ 1`, and a family
`D : List (Fin d) → W1p volume ⟨ball x₀ (2 * r₀), isOpen_ball⟩ 2` of all-order tangential weak
derivatives of `u` satisfying the Leibniz weak PDE on `ball x₀ (2 * r₀)` and the uniform
Gevrey-1 $H^1$ bounds on `ball x₀ (r₀ / 2)`:
$$\int_{B(x_0, r_0 / 2)} (D\, l)^2 \le (M A^{|l|} |l|!)^2, \qquad
  \int_{B(x_0, r_0 / 2)} \|\nabla (D\, l)\|^2 \le (M A^{|l|} |l|!)^2.$$ -/
theorem exists_tangential_gevrey_bound {d : ℕ} {c : ℝ}
    {Omega : Opens (EuclideanSpace ℝ (Fin (3 + d)))}
    {W : EuclideanSpace ℝ (Fin (3 + d)) → ℝ} {x₀ : EuclideanSpace ℝ (Fin (3 + d))}
    (hx₀ : x₀ ∈ (Omega : Set _)) (hW_an : AnalyticAt ℝ W x₀)
    {u : W1p (volume : Measure (EuclideanSpace ℝ (Fin (3 + d)))) Omega 2}
    (hu : ∀ φ : 𝓓(Omega, ℝ),
      (∫ x in Omega, ⟪W1p.gradient u x, ∇ (φ : _ → ℝ) x⟫_ℝ) +
        (∫ x in Omega, (c / ‖proj3 x‖ + W x) * W1p.value u x * φ x) = 0) :
    ∃ r₀ > 0, ∃ (hsub : closedBall x₀ (2 * r₀) ⊆ Omega),
      ∃ M ≥ 0, ∃ A ≥ 1,
        ∃ D : List (Fin d) → W1p (volume : Measure (EuclideanSpace ℝ (Fin (3 + d))))
            ⟨ball x₀ (2 * r₀), isOpen_ball⟩ 2,
          D [] = W1p.restrictL (fun _ hx ↦ hsub (ball_subset_closedBall hx)) u ∧
          (∀ l m, HasWeakLineDerivOn volume ⟨ball x₀ (2 * r₀), isOpen_ball⟩
            (W1p.value (D l)) (W1p.value (D (m :: l))) (tangBasis m)) ∧
          (∀ l (φ : 𝓓(⟨ball x₀ (2 * r₀), isOpen_ball⟩, ℝ)),
            (∫ x in ball x₀ (2 * r₀), ⟪W1p.gradient (D l) x, ∇ (φ : _ → ℝ) x⟫_ℝ) +
              (∫ x in ball x₀ (2 * r₀),
                (c / ‖proj3 x‖ + W x) * W1p.value (D l) x * φ x) =
              ∫ x in ball x₀ (2 * r₀),
                (-((tangProperSplits l).map fun p ↦
                  tangDeriv W p.1 x * W1p.value (D p.2) x).sum) * φ x) ∧
          (∀ l : List (Fin d),
            ∫ x in ball x₀ (r₀ / 2), (W1p.value (D l) x) ^ 2 ≤
              (M * A ^ l.length * (l.length.factorial : ℝ)) ^ 2) ∧
          (∀ l : List (Fin d),
            ∫ x in ball x₀ (r₀ / 2), ‖W1p.gradient (D l) x‖ ^ 2 ≤
              (M * A ^ l.length * (l.length.factorial : ℝ)) ^ 2) := by
  obtain ⟨r₁, hr₁, C_W, hCW, B, hB, hWb⟩ :=
    TauCeti.PDE.exists_norm_iteratedFDeriv_le_factorial_of_analyticAt hW_an
  obtain ⟨r₂, hr₂, hW_an_ball⟩ := Metric.isOpen_iff.mp (isOpen_analyticAt ℝ W) x₀ hW_an
  obtain ⟨r₃, hr₃, hΩ_ball⟩ := Metric.isOpen_iff.mp Omega.isOpen x₀ hx₀
  let r₀ : ℝ := min 1 (min r₁ (min r₂ r₃)) / 4
  have hr₀ : 0 < r₀ := by positivity
  have hr₀_le1 : r₀ ≤ 1 := by
    have : min 1 (min r₁ (min r₂ r₃)) ≤ 1 := min_le_left _ _
    dsimp only [r₀]; linarith
  have h3r₀_r₁ : 3 * r₀ ≤ r₁ := by
    have : min 1 (min r₁ (min r₂ r₃)) ≤ r₁ := (min_le_right _ _).trans (min_le_left _ _)
    dsimp only [r₀]; linarith
  have h3r₀_r₂ : 3 * r₀ ≤ r₂ := by
    have : min 1 (min r₁ (min r₂ r₃)) ≤ r₂ :=
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    dsimp only [r₀]; linarith
  have h3r₀_r₃ : 3 * r₀ ≤ r₃ := by
    have : min 1 (min r₁ (min r₂ r₃)) ≤ r₃ :=
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
    dsimp only [r₀]; linarith
  let U_an : Opens (EuclideanSpace ℝ (Fin (3 + d))) := ⟨ball x₀ (3 * r₀), isOpen_ball⟩
  have hU_an_Ω : U_an ≤ Omega := fun x hx ↦ hΩ_ball (ball_subset_ball h3r₀_r₃ hx)
  have hW_cd : ContDiffOn ℝ ∞ W U_an := fun x hx ↦
    ((hW_an_ball (ball_subset_ball h3r₀_r₂ hx)).contDiffAt (n := ∞)).contDiffWithinAt
  have hsub2_U : closedBall x₀ (2 * r₀) ⊆ (U_an : Set (EuclideanSpace ℝ (Fin (3 + d)))) :=
    closedBall_subset_ball (by linarith : 2 * r₀ < 3 * r₀)
  have hsub2 : closedBall x₀ (2 * r₀) ⊆ Omega :=
    hsub2_U.trans (SetLike.coe_subset_coe.mpr hU_an_Ω)
  let Bbig : Opens (EuclideanSpace ℝ (Fin (3 + d))) :=
    ⟨ball x₀ ((5 / 2 : ℝ) * r₀), isOpen_ball⟩
  have hclBbig_U : closure (Bbig : Set (EuclideanSpace ℝ (Fin (3 + d)))) ⊆
      (U_an : Set (EuclideanSpace ℝ (Fin (3 + d)))) := by
    dsimp only [Bbig, U_an]
    exact closure_ball_subset_closedBall.trans (closedBall_subset_ball (by linarith))
  have hcpBbig : IsCompact (closure (Bbig : Set _)) :=
    (isCompact_closedBall x₀ ((5 / 2 : ℝ) * r₀)).of_isClosed_subset isClosed_closure
      closure_ball_subset_closedBall
  have hsub2_Bbig : closedBall x₀ (2 * r₀) ⊆ (Bbig : Set (EuclideanSpace ℝ (Fin (3 + d)))) := by
    dsimp only [Bbig]; exact closedBall_subset_ball (by linarith)
  let B0 : Opens (EuclideanSpace ℝ (Fin (3 + d))) := ⟨ball x₀ (2 * r₀), isOpen_ball⟩
  have hB0_Bbig : B0 ≤ Bbig := by dsimp only [B0, Bbig]; exact ball_subset_ball (by linarith)
  let uU := W1p.restrictL hU_an_Ω u
  have huU : ∀ φ : 𝓓(U_an, ℝ),
      (∫ x in U_an, ⟪W1p.gradient uU x, ∇ (φ : _ → ℝ) x⟫_ℝ) +
        (∫ x in U_an, (c / ‖proj3 x‖ + W x) * W1p.value uU x * φ x) = 0 := fun φ ↦ by
    simpa only [Pi.zero_apply, zero_mul, integral_zero] using
      weakCoulombPDE_restrict hU_an_Ω (f := 0) (fun ψ ↦ by
        simpa only [Pi.zero_apply, zero_mul, integral_zero] using hu ψ) φ
  obtain ⟨Dbig, hDbig0, hDbig_wd, hDbig_pde⟩ :=
    exists_tangential_w1p_family hW_cd huU hcpBbig hclBbig_U
  have hW_tang_bdd : ∀ (l : List (Fin d)) {x : EuclideanSpace ℝ (Fin (3 + d))},
      x ∈ closedBall x₀ (2 * r₀) →
        |tangDeriv W l x| ≤ C_W * B ^ l.length * (l.length.factorial : ℝ) := fun l x hx ↦
    (abs_tangDeriv_le_norm_iteratedFDeriv U_an.isOpen hW_cd l (hsub2_U hx)).trans
      (hWb l.length x (ball_subset_ball h3r₀_r₁ (hsub2_U hx)))
  have hW_bdd0 : ∀ x ∈ closedBall x₀ (2 * r₀), |W x| ≤ C_W := fun x hx ↦ by
    simpa using hW_tang_bdd [] hx
  obtain ⟨C_cac, hC_cac, hCac⟩ := exists_caccioppoli_coulomb_euc3d d c C_W
  have hD_le_grad : ∀ (l : List (Fin d)) (m : Fin d) {r : ℝ}, r ≤ 2 * r₀ →
      ∫ x in ball x₀ r, (W1p.value (Dbig (m :: l)) x) ^ 2 ≤
        ∫ x in ball x₀ r, ‖W1p.gradient (Dbig l) x‖ ^ 2 := fun l m r hr ↦ by
    have hgrad_wd : HasWeakLineDerivOn volume Bbig (W1p.value (Dbig l))
        (fun x ↦ ⟪W1p.gradient (Dbig l) x, tangBasis m⟫_ℝ) (tangBasis m) := by
      simpa only [innerSL_apply_apply] using (W1p.hasWeakFDerivOn (Dbig l)).hasWeakLineDerivOn _
    have hae : (W1p.value (Dbig (m :: l)) : _ → ℝ) =ᵐ[volume.restrict (Bbig : Set _)]
        fun x ↦ ⟪W1p.gradient (Dbig l) x, tangBasis m⟫_ℝ := (hDbig_wd l m).ae_eq hgrad_wd
    have hsub_r : ball x₀ r ⊆ (Bbig : Set _) :=
      ball_subset_closedBall.trans ((closedBall_subset_closedBall hr).trans hsub2_Bbig)
    have h1 : MemLp (W1p.value (Dbig (m :: l)) : _ → ℝ) 2 (volume.restrict (ball x₀ r)) :=
      (Lp.memLp (W1p.value (Dbig (m :: l)))).mono_measure (Measure.restrict_mono hsub_r le_rfl)
    have h2 : MemLp (W1p.gradient (Dbig l) : _ → EuclideanSpace ℝ (Fin (3 + d))) 2
        (volume.restrict (ball x₀ r)) :=
      (Lp.memLp (W1p.gradient (Dbig l))).mono_measure (Measure.restrict_mono hsub_r le_rfl)
    refine integral_mono_ae h1.integrable_sq h2.norm.integrable_sq ?_
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub_r hae] with x hx
    rw [hx, ← sq_abs]
    have hcs : |⟪W1p.gradient (Dbig l) x, tangBasis m⟫_ℝ| ≤
        ‖W1p.gradient (Dbig l) x‖ := by
      simpa [norm_tangBasis] using abs_real_inner_le_norm (W1p.gradient (Dbig l) x) (tangBasis m)
    exact pow_le_pow_left₀ (abs_nonneg _) hcs 2
  have hf_lp : ∀ (l : List (Fin d)) {r : ℝ}, r ≤ 2 * r₀ →
      MemLp (fun x ↦ -((tangProperSplits l).map fun p ↦
        tangDeriv W p.1 x * W1p.value (Dbig p.2) x).sum) 2 (volume.restrict (ball x₀ r)) := by
    intro l r hr
    refine (memLp_list_sum (tangProperSplits l)
      (fun p x ↦ tangDeriv W p.1 x * W1p.value (Dbig p.2) x) fun p _ ↦ ?_).neg
    have hcd := tangDeriv_contDiffOn U_an.isOpen hW_cd p.1
    have hsub_r : ball x₀ r ⊆ (Bbig : Set _) :=
      ball_subset_closedBall.trans ((closedBall_subset_closedBall hr).trans hsub2_Bbig)
    have hv_lp : MemLp (W1p.value (Dbig p.2) : _ → ℝ) 2 (volume.restrict (ball x₀ r)) :=
      (Lp.memLp (W1p.value (Dbig p.2))).mono_measure (Measure.restrict_mono hsub_r le_rfl)
    refine hv_lp.of_le_mul (c := C_W * B ^ p.1.length * (p.1.length.factorial : ℝ))
      (((hcd.continuousOn.mono ((ball_subset_closedBall.trans
        (closedBall_subset_closedBall hr)).trans hsub2_U)).aestronglyMeasurable
        isOpen_ball.measurableSet).mul hv_lp.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem isOpen_ball.measurableSet] with x hx
    rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right
      (hW_tang_bdd p.1 (closedBall_subset_closedBall hr (ball_subset_closedBall hx))) (abs_nonneg _)
  let M₀ : ℝ := max (lpNorm (W1p.value (Dbig [])) 2 (volume.restrict (ball x₀ (2 * r₀)))) 1
  have hM₀_pos : 0 < M₀ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let Cs : ℝ := Real.sqrt C_cac
  let K : ℝ := max (2 * B) (max (2 * Cs / r₀ + 4 * Cs * r₀ * C_W) 1)
  have hK_ge1 : 1 ≤ K := (le_max_right _ _).trans (le_max_right _ _)
  have hK_2B : 2 * B ≤ K := le_max_left _ _
  have hK_lin : 2 * Cs / r₀ + 4 * Cs * r₀ * C_W ≤ K :=
    (le_max_left _ _).trans (le_max_right _ _)
  have hMain := tangential_gevrey_induction hr₀ hr₀_le1 hsub2_U hsub2_Bbig hW_cd hCW hB
    hW_tang_bdd hW_bdd0 hC_cac hCac Dbig hDbig_pde hD_le_grad hf_lp (le_max_left _ _) hM₀_pos
    hK_ge1 hK_2B hK_lin
  let A : ℝ := max (3 * K) (2 * B)
  have hA_ge1 : 1 ≤ A := (by linarith only [hK_ge1] : (1 : ℝ) ≤ 3 * K).trans (le_max_left _ _)
  have hL2_r0 : ∀ l : List (Fin d),
      lpNorm (W1p.value (Dbig l)) 2 (volume.restrict (ball x₀ r₀)) ≤
        M₀ * A ^ l.length * (l.length.factorial : ℝ) :=
    gevrey_l2_r0_bound hr₀ hsub2_Bbig Dbig (le_max_left _ _) hM₀_pos.le
      (by linarith only [hK_ge1]) (le_max_left _ _) hMain
  let C_fin : ℝ := max 1 (Cs * (2 / r₀ + r₀ * C_W))
  let M : ℝ := C_fin * M₀
  have hM_nn : 0 ≤ M := by positivity
  let D : List (Fin d) → W1p (volume : Measure (EuclideanSpace ℝ (Fin (3 + d)))) B0 2 :=
    fun l ↦ W1p.restrictL hB0_Bbig (Dbig l)
  refine ⟨r₀, hr₀, hsub2, M, hM_nn, A, hA_ge1, D, ?_, ?_, ?_, ?_, ?_⟩
  · exact restrictL_D_nil_eq hU_an_Ω (subset_closure.trans hclBbig_U) hB0_Bbig
      (fun _ hx ↦ hsub2 (ball_subset_closedBall hx)) hDbig0
  · intro l m
    exact (((hDbig_wd l m).mono hB0_Bbig).congr_ae
      (W1p.value_restrictL_ae hB0_Bbig (Dbig l)).symm).congr_ae_deriv
      (W1p.value_restrictL_ae hB0_Bbig (Dbig (m :: l))).symm
  · intro l φ
    exact restrictL_tang_leibniz_pde hB0_Bbig Dbig hDbig_pde l φ
  · exact gevrey_half_ball_l2_bound hr₀ hB0_Bbig rfl hsub2_Bbig Dbig hM₀_pos.le
      (by linarith : 0 ≤ A) (le_max_left _ _) hL2_r0
  · exact gevrey_half_ball_grad_bound hr₀ hr₀_le1 hB0_Bbig rfl hsub2_U hsub2_Bbig hW_cd hCW hB
      hM₀_pos.le (le_max_right _ _) hW_tang_bdd hW_bdd0 hC_cac (le_max_right _ _) hCac Dbig
      hDbig_pde hf_lp hL2_r0

end TangentialGevrey

end CoulombEigenfunction

