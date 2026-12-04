/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Polynomial
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.Baire.LocallyCompactRegular
import TauCeti.Analysis.Calculus.Deriv.Polynomial

/-!
# The Corominas–Sunyer Balaguer Theorem for Smooth Non-Polynomial Functions

Proves the Corominas–Sunyer Balaguer theorem (1954): if a smooth (`ContDiffOn ℝ ∞ f U`) real
function on a nonempty open convex subset `U ⊆ ℝ` (in particular on any nonempty open interval
`(a, b)` or on all of `ℝ`) is not the restriction of any real polynomial on `U`, then there exists
a single point `t₀ ∈ U` at which all derivatives `iteratedDeriv m f t₀` (`m : ℕ`) are simultaneously
nonzero.

## Main declarations

* `Real.eq_polynomial_of_iteratedDeriv_eq_zero_on_Ioo`: vanishing of `iteratedDeriv m f` on an
  open interval `(a, b)` forces `f` to agree with a polynomial of degree `< m` on `(a, b)`.
* `Real.exists_polynomial_eqOn_of_locally_polynomial`: locally polynomial functions on connected
  open sets of `ℝ` are globally polynomial.
* `Real.exists_iteratedDeriv_ne_zero_of_not_polynomialOn`: Corominas–Sunyer Balaguer theorem on
  any nonempty open convex set `U ⊆ ℝ`.
* `Real.exists_iteratedDeriv_ne_zero_of_not_polynomialOn_Ioo`: specialization to nonempty open
  intervals `(a, b)`.
* `Real.exists_iteratedDeriv_ne_zero_of_not_polynomial`: global Corominas–Sunyer Balaguer theorem
  on `ℝ`.
* `Real.forall_iteratedDeriv_polynomial_eq_zero_above_degree`,
  `Real.not_exists_iteratedDeriv_ne_zero_disconnected`,
  `Real.exists_contDiff_two_not_polynomial_iteratedDeriv_vanish`: sharpness results for the
  non-polynomial, connectedness, and `C^∞` hypotheses.
-/

noncomputable section

open Filter Set Topology
open scoped ContDiff Polynomial

namespace Real

/-! ### 1. Local Polynomiality and Vanishing Derivatives -/

private lemma polynomial_eq_of_eqOn_open {V : Set ℝ} (hVo : IsOpen V) (hVne : V.Nonempty)
    {P Q : ℝ[X]} (hPQ : ∀ x ∈ V, P.eval x = Q.eval x) : P = Q := by
  obtain ⟨x₀, hx₀⟩ := hVne
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hVo x₀ hx₀
  have hinf : (Metric.ball x₀ r).Infinite := by
    rw [Real.ball_eq_Ioo]
    exact Set.Ioo_infinite (by linarith)
  exact Polynomial.eq_of_infinite_eval_eq P Q (hinf.mono fun x hx ↦ hPQ x (hball hx))

private lemma polynomial_eq_zero_of_iteratedDeriv_eq_zero {Q : ℝ[X]} {x₀ : ℝ}
    (hQ : ∀ k : ℕ, iteratedDeriv k (fun t ↦ Q.eval t) x₀ = 0) : Q = 0 := by
  have htay : Polynomial.taylor x₀ Q = 0 := by
    ext k
    rw [Polynomial.taylor_coeff, Polynomial.coeff_zero]
    have h := hQ k
    rw [Polynomial.iteratedDeriv_eq_factorial_mul_eval_hasseDeriv] at h
    have hk : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
    exact (mul_eq_zero.mp h).resolve_left hk
  have hrec := congrArg (Polynomial.taylor (-x₀)) htay
  rw [Polynomial.taylor_taylor, neg_add_cancel, Polynomial.taylor_zero, map_zero] at hrec
  simpa using hrec

private lemma iteratedDeriv_eqOn_open {U : Set ℝ} (hUo : IsOpen U) {f g : ℝ → ℝ}
    (hfg : ∀ x ∈ U, f x = g x) (k : ℕ) {x : ℝ} (hx : x ∈ U) :
    iteratedDeriv k f x = iteratedDeriv k g x := by
  have hev : f =ᶠ[𝓝 x] g := Filter.eventuallyEq_iff_exists_mem.mpr ⟨U, hUo.mem_nhds hx, hfg⟩
  exact hev.iteratedDeriv_eq k

private lemma continuousAt_iteratedDeriv_of_open {U : Set ℝ} (hUo : IsOpen U) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ ∞ f U) (k : ℕ) {x : ℝ} (hx : x ∈ U) :
    ContinuousAt (iteratedDeriv k f) x := by
  have hcd : ContDiffOn ℝ (k : ℕ) f U := hf.of_le (WithTop.coe_le_coe.mpr le_top)
  have hcont : ContinuousOn (iteratedDeriv k f) U :=
    (hcd.continuousOn_iteratedDerivWithin le_rfl hUo.uniqueDiffOn).congr
      fun _ hy ↦ (iteratedDerivWithin_of_isOpen hUo hy).symm
  exact hcont.continuousAt (hUo.mem_nhds hx)

private lemma hasDerivAt_iteratedDeriv_of_open {U : Set ℝ} (hUo : IsOpen U) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ ∞ f U) (k : ℕ) {x : ℝ} (hx : x ∈ U) :
    HasDerivAt (iteratedDeriv k f) (iteratedDeriv (k + 1) f x) x := by
  have hcd : ContDiffOn ℝ ((k + 1 : ℕ) : ℕ) f U := hf.of_le (WithTop.coe_le_coe.mpr le_top)
  have hdiffW : DifferentiableWithinAt ℝ (iteratedDerivWithin k f U) U x :=
    (hcd.differentiableOn_iteratedDerivWithin (m := k)
      (WithTop.coe_lt_coe.mpr (Nat.cast_lt.mpr (Nat.lt_succ_self k))) hUo.uniqueDiffOn) x hx
  have hdiff : DifferentiableAt ℝ (iteratedDeriv k f) x := by
    refine (hdiffW.differentiableAt (hUo.mem_nhds hx)).congr_of_eventuallyEq ?_
    filter_upwards [hUo.mem_nhds hx] with y hy
    exact (iteratedDerivWithin_of_isOpen hUo hy).symm
  rw [iteratedDeriv_succ]
  exact hdiff.hasDerivAt

private lemma contDiff_poly (P : ℝ[X]) (n : WithTop ℕ∞) :
    ContDiff ℝ n (fun t : ℝ ↦ P.eval t) := by
  simpa [Polynomial.aeval_def] using P.contDiff_aeval (𝕜 := ℝ) (n := n)

private lemma continuousAt_iteratedDeriv_poly (P : ℝ[X]) (k : ℕ) (x : ℝ) :
    ContinuousAt (iteratedDeriv k fun t : ℝ ↦ P.eval t) x :=
  ((contDiff_poly P k).continuous_iteratedDeriv' k).continuousAt

/-- If `f` is `C^m` on `(a, b)` (`a < b`) and its `m`-th derivative vanishes on `(a, b)`, then `f`
agrees on `(a, b)` with a polynomial `P : ℝ[X]` of degree strictly less than `m`. -/
public theorem eq_polynomial_of_iteratedDeriv_eq_zero_on_Ioo {a b : ℝ} (hab : a < b) {f : ℝ → ℝ}
    {m : ℕ} (hf : ContDiffOn ℝ m f (Ioo a b)) (hzero : ∀ x ∈ Ioo a b, iteratedDeriv m f x = 0) :
    ∃ P : ℝ[X], P.degree < (m : WithBot ℕ) ∧ ∀ x ∈ Ioo a b, f x = P.eval x := by
  cases m with
  | zero =>
    refine ⟨0, by simp, fun x hx ↦ ?_⟩
    simpa [iteratedDeriv_zero] using hzero x hx
  | succ n =>
    let x₀ : ℝ := (a + b) / 2
    have hx₀ : x₀ ∈ Ioo a b := ⟨by dsimp [x₀]; linarith, by dsimp [x₀]; linarith⟩
    let P : ℝ[X] := ∑ k ∈ Finset.range (n + 1),
      Polynomial.C (iteratedDeriv k f x₀ / (k.factorial : ℝ)) *
        (Polynomial.X - Polynomial.C x₀) ^ k
    have hdeg : P.degree < ((n + 1 : ℕ) : WithBot ℕ) := by
      refine lt_of_le_of_lt (Polynomial.degree_sum_le _ _) ?_
      rw [Finset.sup_lt_iff (WithBot.bot_lt_coe _)]
      intro k hk
      rw [Finset.mem_range] at hk
      have hpow : ((Polynomial.X - Polynomial.C x₀) ^ k).degree ≤ (k : WithBot ℕ) := by
        rw [Polynomial.degree_pow, Polynomial.degree_X_sub_C, nsmul_one]
      calc (Polynomial.C (iteratedDeriv k f x₀ / (k.factorial : ℝ)) *
            (Polynomial.X - Polynomial.C x₀) ^ k).degree
          ≤ (Polynomial.C (iteratedDeriv k f x₀ / (k.factorial : ℝ))).degree +
              ((Polynomial.X - Polynomial.C x₀) ^ k).degree := Polynomial.degree_mul_le _ _
        _ ≤ (0 : WithBot ℕ) + (k : WithBot ℕ) := add_le_add Polynomial.degree_C_le hpow
        _ = (k : WithBot ℕ) := zero_add _
        _ < ((n + 1 : ℕ) : WithBot ℕ) := WithBot.coe_lt_coe.mpr hk
    refine ⟨P, hdeg, fun x hx ↦ ?_⟩
    have hev : P.eval x = ∑ k ∈ Finset.range (n + 1),
        (iteratedDeriv k f x₀ / (k.factorial : ℝ)) * (x - x₀) ^ k := by
      change Polynomial.evalRingHom x P = _
      simp only [P, map_sum, map_mul, map_pow, map_sub, Polynomial.coe_evalRingHom,
        Polynomial.eval_C, Polynomial.eval_X]
    rw [hev]
    rcases eq_or_ne x x₀ with rfl | hne
    · rw [Finset.sum_eq_single 0]
      · simp [iteratedDeriv_zero]
      · intro k _ hk0
        simp [zero_pow hk0]
      · intro h0
        exact absurd (Finset.mem_range.mpr (Nat.succ_pos n)) h0
    · have hsub : uIcc x₀ x ⊆ Ioo a b := (convex_Ioo a b).ordConnected.uIcc_subset hx₀ hx
      have hcd_sub : ContDiffOn ℝ ((n + 1 : ℕ) : WithTop ℕ∞) f (uIcc x₀ x) := hf.mono hsub
      obtain ⟨x', hx', hrem⟩ := taylor_mean_remainder_lagrange_iteratedDeriv hne.symm hcd_sub
      have hx'_mem : x' ∈ Ioo a b := hsub (uIoo_subset_uIcc_self hx')
      rw [hzero x' hx'_mem, zero_mul, zero_div, sub_eq_zero, taylor_within_apply] at hrem
      rw [hrem]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [Finset.mem_range] at hk
      have hk_le : (k : WithTop ℕ∞) ≤ (n + 1 : ℕ) :=
        WithTop.coe_le_coe.mpr (Nat.cast_le.mpr (by omega))
      have hx₀_at : ContDiffAt ℝ k f x₀ := (hf.of_le hk_le).contDiffAt (isOpen_Ioo.mem_nhds hx₀)
      rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc hne.symm) hx₀_at
        Set.left_mem_uIcc]
      simp only [smul_eq_mul]
      ring

/-- If a function `f : ℝ → ℝ` agrees locally with a polynomial around every point of a nonempty
preconnected open set `V ⊆ ℝ`, then `f` agrees globally on `V` with a single polynomial. -/
public theorem exists_polynomial_eqOn_of_locally_polynomial {V : Set ℝ} (hVo : IsOpen V)
    (hVc : IsPreconnected V) (hVne : V.Nonempty) {f : ℝ → ℝ}
    (hloc : ∀ x ∈ V, ∃ O : Set ℝ, IsOpen O ∧ x ∈ O ∧ ∃ P : ℝ[X], ∀ y ∈ O ∩ V, f y = P.eval y) :
    ∃ P : ℝ[X], ∀ x ∈ V, f x = P.eval x := by
  obtain ⟨x₀, hx₀⟩ := hVne
  obtain ⟨O₀, hO₀o, hx₀O, P₀, hP₀⟩ := hloc x₀ hx₀
  let A : Set ℝ := {x ∈ V | ∃ O : Set ℝ, IsOpen O ∧ x ∈ O ∧ ∀ y ∈ O ∩ V, f y = P₀.eval y}
  have hA_open : IsOpen A := by
    rw [isOpen_iff_forall_mem_open]
    rintro x ⟨hxV, O, hOo, hxO, hO⟩
    exact ⟨O ∩ V, fun y ⟨hyO, hyV⟩ ↦ ⟨hyV, O, hOo, hyO, hO⟩, hOo.inter hVo, ⟨hxO, hxV⟩⟩
  have hVA_open : IsOpen (V \ A) := by
    rw [isOpen_iff_forall_mem_open]
    rintro x ⟨hxV, hxnA⟩
    obtain ⟨Ox, hOxo, hxOx, Px, hPx⟩ := hloc x hxV
    refine ⟨Ox ∩ V, fun y ⟨hyOx, hyV⟩ ↦ ⟨hyV, fun hyA ↦ hxnA ?_⟩, hOxo.inter hVo, ⟨hxOx, hxV⟩⟩
    rcases hyA with ⟨_, Oy, hOyo, hyOy, hOy⟩
    have hOxy_ne : (Ox ∩ Oy ∩ V).Nonempty := ⟨y, ⟨hyOx, hyOy⟩, hyV⟩
    have hPeq : Px = P₀ := polynomial_eq_of_eqOn_open ((hOxo.inter hOyo).inter hVo) hOxy_ne
      fun z ⟨⟨hzOx, hzOy⟩, hzV⟩ ↦ (hPx z ⟨hzOx, hzV⟩).symm.trans (hOy z ⟨hzOy, hzV⟩)
    refine ⟨hxV, Ox, hOxo, hxOx, fun z hz ↦ ?_⟩
    rw [hPx z hz, hPeq]
  have hx₀A : x₀ ∈ V ∩ A := ⟨hx₀, hx₀, O₀, hO₀o, hx₀O, hP₀⟩
  have hdisj : Disjoint A (V \ A) := disjoint_sdiff_self_right
  have hsub : V ⊆ A := by
    have hcov : V ⊆ A ∪ (V \ A) := fun x hx ↦ by
      by_cases hxA : x ∈ A
      · exact Or.inl hxA
      · exact Or.inr ⟨hx, hxA⟩
    rcases hVc.subset_or_subset hA_open hVA_open hdisj hcov with h1 | h2
    · exact h1
    · exfalso
      exact (h2 hx₀).2 hx₀A.2
  exact ⟨P₀, fun x hx ↦ by
    obtain ⟨_, O, _, hxO, hO⟩ := hsub hx
    exact hO x ⟨hxO, hx⟩⟩

/-! ### 2. The Corominas–Sunyer Balaguer Theorem -/

/-- **Corominas–Sunyer Balaguer theorem** on any nonempty open convex set `U ⊆ ℝ`: if `f : ℝ → ℝ`
is `C^∞` on `U` and does not coincide on `U` with any polynomial, then there exists a single
point `t₀ ∈ U` at which `iteratedDeriv m f t₀ ≠ 0` for every `m : ℕ`. -/
public theorem exists_iteratedDeriv_ne_zero_of_not_polynomialOn {U : Set ℝ} (hUo : IsOpen U)
    (hUc : Convex ℝ U) (hUne : U.Nonempty) {f : ℝ → ℝ} (hf : ContDiffOn ℝ ∞ f U)
    (hnp : ∀ P : ℝ[X], ∃ x ∈ U, f x ≠ P.eval x) :
    ∃ t₀ ∈ U, ∀ m : ℕ, iteratedDeriv m f t₀ ≠ 0 := by
  -- `W` is the largest open subset of `U` on which `f` is locally a polynomial.
  let W : Set ℝ :=
    {x ∈ U | ∃ O : Set ℝ, IsOpen O ∧ x ∈ O ∧ O ⊆ U ∧ ∃ P : ℝ[X], ∀ y ∈ O, f y = P.eval y}
  have hWo : IsOpen W := by
    rw [isOpen_iff_forall_mem_open]
    rintro x ⟨hxU, O, hOo, hxO, hOU, P, hP⟩
    exact ⟨O, fun y hy ↦ ⟨hOU hy, O, hOo, hy, hOU, P, hP⟩, hOo, hxO⟩
  let F : Set ℝ := U \ W
  have hFU : F ⊆ U := sdiff_subset
  have hFne : F.Nonempty := by
    by_contra hFempty
    rw [not_nonempty_iff_eq_empty, sdiff_eq_empty] at hFempty
    have hloc : ∀ x ∈ U,
        ∃ O : Set ℝ, IsOpen O ∧ x ∈ O ∧ ∃ P : ℝ[X], ∀ y ∈ O ∩ U, f y = P.eval y := by
      intro x hx
      obtain ⟨_, O, hOo, hxO, hOU, P, hP⟩ := hFempty hx
      exact ⟨O, hOo, hxO, P, fun y hy ↦ hP y hy.1⟩
    obtain ⟨P, hP⟩ := exists_polynomial_eqOn_of_locally_polynomial hUo hUc.isPreconnected hUne hloc
    obtain ⟨x, hx, hne⟩ := hnp P
    exact hne (hP x hx)
  -- `F = U ∩ Wᶜ` is a Gδ subset of the locally compact Hausdorff space `ℝ`, hence a Baire space.
  have hFGd : IsGδ F := hUo.isGδ.inter hWo.isClosed_compl.isGδ
  have instBaireF : BaireSpace F := hFGd.baireSpace_of_t2Space_locallyCompactSpace
  -- Every point of `F` is a limit point of `F` (i.e., `F` has no isolated points).
  have hF_no_iso : ∀ x ∈ F, ∀ O : Set ℝ, IsOpen O → x ∈ O → ∃ y ∈ O ∩ F, y ≠ x := by
    intro x hxF O hOo hxO
    by_contra hnone
    push Not at hnone
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp (hOo.inter hUo) x ⟨hxO, hFU hxF⟩
    rw [Real.ball_eq_Ioo] at hball
    have hI_sub : Ioo (x - r) (x + r) ⊆ U := fun y hy ↦ (hball hy).2
    have hL_sub : Ioo (x - r) x ⊆ W := by
      intro y hy
      have hyO : y ∈ O := (hball ⟨hy.1, by linarith [hy.2]⟩).1
      have hyU : y ∈ U := hI_sub ⟨hy.1, by linarith [hy.2]⟩
      by_contra hynW
      exact hy.2.ne (hnone y ⟨hyO, hyU, hynW⟩)
    have hR_sub : Ioo x (x + r) ⊆ W := by
      intro y hy
      have hyO : y ∈ O := (hball ⟨by linarith [hy.1], hy.2⟩).1
      have hyU : y ∈ U := hI_sub ⟨by linarith [hy.1], hy.2⟩
      by_contra hynW
      exact hy.1.ne' (hnone y ⟨hyO, hyU, hynW⟩)
    have hloc_on : ∀ V : Set ℝ, V ⊆ W →
        ∀ z ∈ V, ∃ OV : Set ℝ, IsOpen OV ∧ z ∈ OV ∧ ∃ P : ℝ[X], ∀ w ∈ OV ∩ V, f w = P.eval w := by
      intro V hVW z hz
      obtain ⟨_, OV, hOVo, hzOV, _, P, hP⟩ := hVW hz
      exact ⟨OV, hOVo, hzOV, P, fun w hw ↦ hP w hw.1⟩
    obtain ⟨PL, hPL⟩ := exists_polynomial_eqOn_of_locally_polynomial isOpen_Ioo
      (convex_Ioo (x - r) x).isPreconnected ⟨x - r / 2, by linarith, by linarith⟩
      (hloc_on _ hL_sub)
    obtain ⟨PR, hPR⟩ := exists_polynomial_eqOn_of_locally_polynomial isOpen_Ioo
      (convex_Ioo x (x + r)).isPreconnected ⟨x + r / 2, by linarith, by linarith⟩
      (hloc_on _ hR_sub)
    have hderiv_L : ∀ k : ℕ, iteratedDeriv k f x = iteratedDeriv k (fun t ↦ PL.eval t) x := by
      intro k
      have hf_cont := continuousAt_iteratedDeriv_of_open hUo hf k (hFU hxF)
      have hP_cont := continuousAt_iteratedDeriv_poly PL k x
      have heq_nhds : iteratedDeriv k f =ᶠ[𝓝[<] x] iteratedDeriv k (fun t ↦ PL.eval t) := by
        filter_upwards [Ioo_mem_nhdsLT (by linarith : x - r < x)] with y hy
        exact iteratedDeriv_eqOn_open isOpen_Ioo hPL k hy
      exact tendsto_nhds_unique_of_eventuallyEq hf_cont.continuousWithinAt
        hP_cont.continuousWithinAt heq_nhds
    have hderiv_R : ∀ k : ℕ, iteratedDeriv k f x = iteratedDeriv k (fun t ↦ PR.eval t) x := by
      intro k
      have hf_cont := continuousAt_iteratedDeriv_of_open hUo hf k (hFU hxF)
      have hP_cont := continuousAt_iteratedDeriv_poly PR k x
      have heq_nhds : iteratedDeriv k f =ᶠ[𝓝[>] x] iteratedDeriv k (fun t ↦ PR.eval t) := by
        filter_upwards [Ioo_mem_nhdsGT (by linarith : x < x + r)] with y hy
        exact iteratedDeriv_eqOn_open isOpen_Ioo hPR k hy
      exact tendsto_nhds_unique_of_eventuallyEq hf_cont.continuousWithinAt
        hP_cont.continuousWithinAt heq_nhds
    have hLR : PL = PR := by
      rw [← sub_eq_zero]
      refine polynomial_eq_zero_of_iteratedDeriv_eq_zero (x₀ := x) fun k ↦ ?_
      have hsub_eval : (fun t ↦ (PL - PR).eval t) =
          (fun t ↦ PL.eval t) - (fun t ↦ PR.eval t) := funext fun t ↦ by simp
      rw [hsub_eval, iteratedDeriv_sub (contDiff_poly PL k).contDiffAt
        (contDiff_poly PR k).contDiffAt]
      simp [← hderiv_L k, ← hderiv_R k]
    have hx_val : f x = PL.eval x := by simpa [iteratedDeriv_zero] using hderiv_L 0
    have hI_poly : ∀ y ∈ Ioo (x - r) (x + r), f y = PL.eval y := by
      intro y hy
      rcases lt_trichotomy y x with hlt | rfl | hgt
      · exact hPL y ⟨hy.1, hlt⟩
      · exact hx_val
      · rw [hPR y ⟨hgt, hy.2⟩, hLR]
    exact hxF.2 ⟨hFU hxF, Ioo (x - r) (x + r), isOpen_Ioo, ⟨by linarith, by linarith⟩,
      hI_sub, PL, hI_poly⟩
  -- For each `m : ℕ`, define `Um := {x : F | iteratedDeriv m f x ≠ 0}` as an open dense subset.
  let Um : ℕ → Set F := fun m ↦ {x : F | iteratedDeriv m f x.1 ≠ 0}
  have hUm_open : ∀ m : ℕ, IsOpen (Um m) := by
    intro m
    have hcont : Continuous fun x : F ↦ iteratedDeriv m f x.1 := by
      rw [continuous_iff_continuousAt]
      intro x
      exact (continuousAt_iteratedDeriv_of_open hUo hf m (hFU x.2)).comp
        continuous_subtype_val.continuousAt
    exact isOpen_ne.preimage hcont
  have hUm_dense : ∀ m : ℕ, Dense (Um m) := by
    intro m
    rw [dense_iff_inter_open]
    intro OF hOFo hOFne
    rw [isOpen_induced_iff] at hOFo
    obtain ⟨V, hVo, rfl⟩ := hOFo
    by_contra hdisj
    rw [not_nonempty_iff_eq_empty] at hdisj
    have hV_zero : ∀ y ∈ V ∩ F, iteratedDeriv m f y = 0 := by
      intro y hy
      by_contra hne
      have hmem : (⟨y, hy.2⟩ : F) ∈ (Subtype.val ⁻¹' V) ∩ Um m := ⟨hy.1, hne⟩
      rw [hdisj] at hmem
      exact hmem
    -- Since `F` has no isolated points, all higher derivatives `(m + k)` also vanish on `V ∩ F`.
    have hV_higher : ∀ k : ℕ, ∀ y ∈ V ∩ F, iteratedDeriv (m + k) f y = 0 := by
      intro k
      induction k with
      | zero => simpa using hV_zero
      | succ k ih =>
        intro y hy
        have hdiff := hasDerivAt_iteratedDeriv_of_open hUo hf (m + k) (hFU hy.2)
        have hslope := hasDerivAt_iff_tendsto_slope.mp hdiff
        have hacc : (𝓝[(V ∩ F) \ {y}] y).NeBot := by
          rw [nhdsWithin_neBot]
          intro S hS
          obtain ⟨O, hOS, hOo, hyO⟩ := mem_nhds_iff.mp hS
          obtain ⟨z, hz, hzy⟩ := hF_no_iso y hy.2 (V ∩ O) (hVo.inter hOo) ⟨hy.1, hyO⟩
          exact ⟨z, hOS hz.1.2, ⟨⟨hz.1.1, hz.2⟩, hzy⟩⟩
        have hslope_zero :
            Tendsto (slope (iteratedDeriv (m + k) f) y) (𝓝[(V ∩ F) \ {y}] y) (𝓝 0) := by
          refine tendsto_const_nhds.congr' ?_
          filter_upwards [self_mem_nhdsWithin] with z hz
          simp only [slope_def_field, ih z hz.1, ih y hy, sub_zero, zero_div]
        have hlim := tendsto_nhds_unique
          (hslope.mono_left (nhdsWithin_mono y (fun _ (hz : _ ∈ (V ∩ F) \ {y}) ↦ hz.2)))
          hslope_zero
        simpa [Nat.add_assoc] using hlim
    -- Pick `x₀ ∈ V ∩ F` and an open interval `I ⊆ V ∩ U`; show `iteratedDeriv m f = 0` on `I`.
    obtain ⟨x₀F, hx₀V⟩ := hOFne
    let x₀ : ℝ := x₀F.1
    have hx₀VF : x₀ ∈ V ∩ F := ⟨hx₀V, x₀F.2⟩
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp (hVo.inter hUo) x₀ ⟨hx₀VF.1, hFU hx₀VF.2⟩
    rw [Real.ball_eq_Ioo] at hball
    have hI_zero : ∀ x ∈ Ioo (x₀ - r) (x₀ + r), iteratedDeriv m f x = 0 := by
      intro x hx
      by_cases hxF : x ∈ F
      · exact hV_zero x ⟨(hball hx).1, hxF⟩
      · rcases lt_trichotomy x₀ x with hlt | rfl | hgt
        · -- `x₀ < x`: take `e = sSup (Icc x₀ x ∩ F)`, so `e ∈ V ∩ F`, `e < x`, and `(e, x) ⊆ W`.
          let E : Set ℝ := Icc x₀ x ∩ F
          have hE_closed : IsClosed E := by
            have hIcc_U : Icc x₀ x ⊆ U := fun z hz ↦
              (hball ⟨by linarith [hx.1, hz.1], by linarith [hx.2, hz.2]⟩).2
            have hEq : E = Icc x₀ x ∩ Wᶜ := by
              ext z; simp only [E, F, mem_inter_iff, Set.mem_sdiff, mem_compl_iff]
              exact ⟨fun ⟨hzI, hzU, hzW⟩ ↦ ⟨hzI, hzW⟩,
                fun ⟨hzI, hzW⟩ ↦ ⟨hzI, hIcc_U hzI, hzW⟩⟩
            rw [hEq]
            exact isClosed_Icc.inter hWo.isClosed_compl
          have hE_ne : E.Nonempty := ⟨x₀, ⟨le_rfl, hlt.le⟩, hx₀VF.2⟩
          have hE_bdd : BddAbove E := ⟨x, fun _ hz ↦ hz.1.2⟩
          let e : ℝ := sSup E
          have heE : e ∈ E := hE_closed.csSup_mem hE_ne hE_bdd
          have hex : e < x := lt_of_le_of_ne heE.1.2 (fun h ↦ hxF (h ▸ heE.2))
          have heV : e ∈ V ∩ F :=
            ⟨(hball ⟨by linarith [heE.1.1], by linarith [heE.1.2, hx.2]⟩).1, heE.2⟩
          have he_x_W : Ioo e x ⊆ W := by
            intro y hy
            have hyU : y ∈ U := (hball ⟨by linarith [heE.1.1, hy.1], by linarith [hy.2, hx.2]⟩).2
            by_contra hynW
            have hy_le := le_csSup hE_bdd ⟨⟨heE.1.1.trans hy.1.le, hy.2.le⟩, hyU, hynW⟩
            linarith [hy.1]
          have hloc_ex : ∀ z ∈ Ioo e x, ∃ O : Set ℝ, IsOpen O ∧ z ∈ O ∧
              ∃ P : ℝ[X], ∀ w ∈ O ∩ Ioo e x, f w = P.eval w := by
            intro z hz
            obtain ⟨_, O, hOo, hzO, _, P, hP⟩ := he_x_W hz
            exact ⟨O, hOo, hzO, P, fun w hw ↦ hP w hw.1⟩
          obtain ⟨P, hP⟩ := exists_polynomial_eqOn_of_locally_polynomial isOpen_Ioo
            (convex_Ioo e x).isPreconnected ⟨(e + x) / 2, by linarith, by linarith⟩ hloc_ex
          let Q : ℝ[X] := Polynomial.derivative^[m] P
          have hQ_zero : Q = 0 := by
            refine polynomial_eq_zero_of_iteratedDeriv_eq_zero (x₀ := e) fun k ↦ ?_
            have hQ_eq : iteratedDeriv k (fun t ↦ Q.eval t) e =
                iteratedDeriv (k + m) (fun t ↦ P.eval t) e := by
              rw [Polynomial.iteratedDeriv, ← Function.iterate_add_apply, add_comm,
                Polynomial.iteratedDeriv]
            rw [hQ_eq]
            have hf_cont := continuousAt_iteratedDeriv_of_open hUo hf (k + m) (hFU heV.2)
            have hP_cont := continuousAt_iteratedDeriv_poly P (k + m) e
            have heq_nhds :
                iteratedDeriv (k + m) f =ᶠ[𝓝[>] e] iteratedDeriv (k + m) (fun t ↦ P.eval t) := by
              filter_upwards [Ioo_mem_nhdsGT hex] with y hy
              exact iteratedDeriv_eqOn_open isOpen_Ioo hP (k + m) hy
            have heq_e := tendsto_nhds_unique_of_eventuallyEq hf_cont.continuousWithinAt
              hP_cont.continuousWithinAt heq_nhds
            rw [← heq_e, add_comm]
            exact hV_higher k e heV
          have hm_P : ∀ t : ℝ, iteratedDeriv m (fun u ↦ P.eval u) t = 0 := by
            intro t
            rw [Polynomial.iteratedDeriv]
            change Q.eval t = 0
            simp [hQ_zero]
          have hf_cont_x := continuousAt_iteratedDeriv_of_open hUo hf m (hball hx).2
          have hP_cont_x := continuousAt_iteratedDeriv_poly P m x
          have heq_nhds_x :
              iteratedDeriv m f =ᶠ[𝓝[<] x] iteratedDeriv m (fun t ↦ P.eval t) := by
            filter_upwards [Ioo_mem_nhdsLT hex] with y hy
            exact iteratedDeriv_eqOn_open isOpen_Ioo hP m hy
          rw [tendsto_nhds_unique_of_eventuallyEq hf_cont_x.continuousWithinAt
            hP_cont_x.continuousWithinAt heq_nhds_x]
          exact hm_P x
        · exact absurd hx₀VF.2 hxF
        · -- `x < x₀`: symmetrically take `e = sInf (Icc x x₀ ∩ F)`, so `x < e` and `(x, e) ⊆ W`.
          let E : Set ℝ := Icc x x₀ ∩ F
          have hE_closed : IsClosed E := by
            have hIcc_U : Icc x x₀ ⊆ U := fun z hz ↦
              (hball ⟨by linarith [hx.1, hz.1], by linarith [hx.2, hz.2]⟩).2
            have hEq : E = Icc x x₀ ∩ Wᶜ := by
              ext z; simp only [E, F, mem_inter_iff, Set.mem_sdiff, mem_compl_iff]
              exact ⟨fun ⟨hzI, hzU, hzW⟩ ↦ ⟨hzI, hzW⟩,
                fun ⟨hzI, hzW⟩ ↦ ⟨hzI, hIcc_U hzI, hzW⟩⟩
            rw [hEq]
            exact isClosed_Icc.inter hWo.isClosed_compl
          have hE_ne : E.Nonempty := ⟨x₀, ⟨hgt.le, le_rfl⟩, hx₀VF.2⟩
          have hE_bdd : BddBelow E := ⟨x, fun _ hz ↦ hz.1.1⟩
          let e : ℝ := sInf E
          have heE : e ∈ E := hE_closed.csInf_mem hE_ne hE_bdd
          have hxe : x < e := lt_of_le_of_ne heE.1.1 (fun h ↦ hxF (h ▸ heE.2))
          have heV : e ∈ V ∩ F :=
            ⟨(hball ⟨by linarith [hx.1, heE.1.1], by linarith [heE.1.2]⟩).1, heE.2⟩
          have hx_e_W : Ioo x e ⊆ W := by
            intro y hy
            have hyU : y ∈ U := (hball ⟨by linarith [hx.1, hy.1], by linarith [hy.2, heE.1.2]⟩).2
            by_contra hynW
            have hle_y := csInf_le hE_bdd ⟨⟨hy.1.le, hy.2.le.trans heE.1.2⟩, hyU, hynW⟩
            linarith [hy.2]
          have hloc_xe : ∀ z ∈ Ioo x e, ∃ O : Set ℝ, IsOpen O ∧ z ∈ O ∧
              ∃ P : ℝ[X], ∀ w ∈ O ∩ Ioo x e, f w = P.eval w := by
            intro z hz
            obtain ⟨_, O, hOo, hzO, _, P, hP⟩ := hx_e_W hz
            exact ⟨O, hOo, hzO, P, fun w hw ↦ hP w hw.1⟩
          obtain ⟨P, hP⟩ := exists_polynomial_eqOn_of_locally_polynomial isOpen_Ioo
            (convex_Ioo x e).isPreconnected ⟨(x + e) / 2, by linarith, by linarith⟩ hloc_xe
          let Q : ℝ[X] := Polynomial.derivative^[m] P
          have hQ_zero : Q = 0 := by
            refine polynomial_eq_zero_of_iteratedDeriv_eq_zero (x₀ := e) fun k ↦ ?_
            have hQ_eq : iteratedDeriv k (fun t ↦ Q.eval t) e =
                iteratedDeriv (k + m) (fun t ↦ P.eval t) e := by
              rw [Polynomial.iteratedDeriv, ← Function.iterate_add_apply, add_comm,
                Polynomial.iteratedDeriv]
            rw [hQ_eq]
            have hf_cont := continuousAt_iteratedDeriv_of_open hUo hf (k + m) (hFU heV.2)
            have hP_cont := continuousAt_iteratedDeriv_poly P (k + m) e
            have heq_nhds :
                iteratedDeriv (k + m) f =ᶠ[𝓝[<] e] iteratedDeriv (k + m) (fun t ↦ P.eval t) := by
              filter_upwards [Ioo_mem_nhdsLT hxe] with y hy
              exact iteratedDeriv_eqOn_open isOpen_Ioo hP (k + m) hy
            have heq_e := tendsto_nhds_unique_of_eventuallyEq hf_cont.continuousWithinAt
              hP_cont.continuousWithinAt heq_nhds
            rw [← heq_e, add_comm]
            exact hV_higher k e heV
          have hm_P : ∀ t : ℝ, iteratedDeriv m (fun u ↦ P.eval u) t = 0 := by
            intro t
            rw [Polynomial.iteratedDeriv]
            change Q.eval t = 0
            simp [hQ_zero]
          have hf_cont_x := continuousAt_iteratedDeriv_of_open hUo hf m (hball hx).2
          have hP_cont_x := continuousAt_iteratedDeriv_poly P m x
          have heq_nhds_x :
              iteratedDeriv m f =ᶠ[𝓝[>] x] iteratedDeriv m (fun t ↦ P.eval t) := by
            filter_upwards [Ioo_mem_nhdsGT hxe] with y hy
            exact iteratedDeriv_eqOn_open isOpen_Ioo hP m hy
          rw [tendsto_nhds_unique_of_eventuallyEq hf_cont_x.continuousWithinAt
            hP_cont_x.continuousWithinAt heq_nhds_x]
          exact hm_P x
    have hI_cd : ContDiffOn ℝ m f (Ioo (x₀ - r) (x₀ + r)) :=
      (hf.of_le (WithTop.coe_le_coe.mpr le_top) : ContDiffOn ℝ (m : ℕ) f U).mono
        (fun y hy ↦ (hball hy).2)
    obtain ⟨P, _, hP⟩ :=
      eq_polynomial_of_iteratedDeriv_eq_zero_on_Ioo (by linarith : x₀ - r < x₀ + r) hI_cd hI_zero
    exact hx₀VF.2.2 ⟨hFU hx₀VF.2, Ioo (x₀ - r) (x₀ + r), isOpen_Ioo,
      ⟨by linarith, by linarith⟩, (fun y hy ↦ (hball hy).2), P, hP⟩
  have hdense : Dense (⋂ m : ℕ, Um m) := dense_iInter_of_isOpen_nat hUm_open hUm_dense
  have : Nonempty F := hFne.to_subtype
  obtain ⟨t₀, ht₀⟩ := hdense.nonempty
  rw [mem_iInter] at ht₀
  exact ⟨t₀.1, hFU t₀.2, fun m ↦ ht₀ m⟩

/-- **Corominas–Sunyer Balaguer theorem** on a nonempty open interval `(a, b)`: if `f : ℝ → ℝ`
is `C^∞` on `(a, b)` and does not agree on `(a, b)` with any polynomial, then there exists
`t₀ ∈ (a, b)` where `iteratedDeriv m f t₀ ≠ 0` for all `m : ℕ`. -/
public theorem exists_iteratedDeriv_ne_zero_of_not_polynomialOn_Ioo {a b : ℝ} (hab : a < b)
    {f : ℝ → ℝ} (hf : ContDiffOn ℝ ∞ f (Ioo a b))
    (hnp : ∀ P : ℝ[X], ∃ x ∈ Ioo a b, f x ≠ P.eval x) :
    ∃ t₀ ∈ Ioo a b, ∀ m : ℕ, iteratedDeriv m f t₀ ≠ 0 :=
  exists_iteratedDeriv_ne_zero_of_not_polynomialOn isOpen_Ioo (convex_Ioo a b)
    ⟨(a + b) / 2, by linarith, by linarith⟩ hf hnp

/-- **Corominas–Sunyer Balaguer theorem** on `ℝ`: if `f : ℝ → ℝ` is `C^∞` on `ℝ` and is not a
polynomial function, then there exists `t₀ : ℝ` such that `iteratedDeriv m f t₀ ≠ 0` for all
`m : ℕ`. -/
public theorem exists_iteratedDeriv_ne_zero_of_not_polynomial {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (hnp : ∀ P : ℝ[X], ∃ t : ℝ, f t ≠ P.eval t) :
    ∃ t₀ : ℝ, ∀ m : ℕ, iteratedDeriv m f t₀ ≠ 0 := by
  obtain ⟨t₀, -, ht₀⟩ := exists_iteratedDeriv_ne_zero_of_not_polynomialOn isOpen_univ convex_univ
    ⟨0, mem_univ 0⟩ hf.contDiffOn (fun P ↦ let ⟨t, ht⟩ := hnp P; ⟨t, mem_univ t, ht⟩)
  exact ⟨t₀, ht₀⟩

/-! ### 3. Hypothesis Sharpness -/

/-- Polynomial functions have vanishing derivatives strictly above `P.natDegree`, showing why the
non-polynomial hypothesis in `exists_iteratedDeriv_ne_zero_of_not_polynomial` is necessary. -/
public theorem forall_iteratedDeriv_polynomial_eq_zero_above_degree (P : ℝ[X]) {m : ℕ}
    (hm : P.natDegree < m) (x : ℝ) : iteratedDeriv m (fun t ↦ P.eval t) x = 0 := by
  rw [Polynomial.iteratedDeriv]
  have hder : Polynomial.derivative^[m] P = 0 := Polynomial.iterate_derivative_eq_zero hm
  simp [hder]

/-- Sharpness of connectedness: on the disconnected open set `U = (-2, -1) ∪ (1, 2)`, the locally
constant function `f(x) = 0` for `x < 0` and `f(x) = 1` for `x ≥ 0` is `C^∞` on `U` and equals no
global polynomial on `U`, yet `iteratedDeriv 1 f x = 0` at every `x ∈ U`. -/
public theorem not_exists_iteratedDeriv_ne_zero_disconnected :
    let U : Set ℝ := Ioo (-2) (-1) ∪ Ioo 1 2
    let f : ℝ → ℝ := fun x ↦ if x < 0 then 0 else 1
    IsOpen U ∧ U.Nonempty ∧ ContDiffOn ℝ ∞ f U ∧
      (∀ P : ℝ[X], ∃ x ∈ U, f x ≠ P.eval x) ∧
      (∀ x ∈ U, iteratedDeriv 1 f x = 0) := by
  intro U f
  refine ⟨isOpen_Ioo.union isOpen_Ioo, ⟨-3 / 2, Or.inl ⟨by norm_num, by norm_num⟩⟩, ?_, ?_, ?_⟩
  · intro x hx
    rcases hx with hxL | hxR
    · refine ContDiffWithinAt.congr_of_eventuallyEq
        (contDiffOn_const (c := (0 : ℝ)) x (Or.inl hxL)) ?_ ?_
      · filter_upwards [nhdsWithin_le_nhds (isOpen_Ioo.mem_nhds hxL)] with y hy
        simp [f, (by linarith [hy.2] : y < 0)]
      · simp [f, (by linarith [hxL.2] : x < 0)]
    · refine ContDiffWithinAt.congr_of_eventuallyEq
        (contDiffOn_const (c := (1 : ℝ)) x (Or.inr hxR)) ?_ ?_
      · filter_upwards [nhdsWithin_le_nhds (isOpen_Ioo.mem_nhds hxR)] with y hy
        simp [f, (by linarith [hy.1] : ¬ y < 0)]
      · simp [f, (by linarith [hxR.1] : ¬ x < 0)]
  · intro P
    by_contra hall
    push Not at hall
    have hL : ∀ x ∈ Ioo (-2 : ℝ) (-1), P.eval x = (0 : ℝ[X]).eval x := fun x hx ↦ by
      have h1 := hall x (Or.inl hx)
      simp [f, (by linarith [hx.2] : x < 0)] at h1
      simpa using h1.symm
    have hR : ∀ x ∈ Ioo (1 : ℝ) 2, P.eval x = (1 : ℝ[X]).eval x := fun x hx ↦ by
      have h1 := hall x (Or.inr hx)
      simp [f, (by linarith [hx.1] : ¬ x < 0)] at h1
      simpa using h1.symm
    have h0 := polynomial_eq_of_eqOn_open isOpen_Ioo ⟨-3 / 2, by norm_num, by norm_num⟩ hL
    have h1 := polynomial_eq_of_eqOn_open isOpen_Ioo ⟨3 / 2, by norm_num, by norm_num⟩ hR
    have h01 : (0 : ℝ[X]) = 1 := h0.symm.trans h1
    exact zero_ne_one h01
  · intro x hx
    rcases hx with hxL | hxR
    · have heq : f =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) := by
        filter_upwards [isOpen_Ioo.mem_nhds hxL] with y hy
        simp [f, (by linarith [hy.2] : y < 0)]
      rw [heq.iteratedDeriv_eq 1]
      simp
    · have heq : f =ᶠ[𝓝 x] fun _ ↦ (1 : ℝ) := by
        filter_upwards [isOpen_Ioo.mem_nhds hxR] with y hy
        simp [f, (by linarith [hy.1] : ¬ y < 0)]
      rw [heq.iteratedDeriv_eq 1]
      simp

/-- Sharpness of `C^∞`: the `C^2` piecewise cubic `f(x) = 0` for `x ≤ 0` and `f(x) = x ^ 3` for
`x > 0` is not a polynomial on `ℝ`, yet at every `x : ℝ` either `iteratedDeriv 1 f x = 0` (for
`x ≤ 0`) or `iteratedDeriv 4 f x = 0` (for `x > 0`), so no point has all derivatives nonzero. -/
public theorem exists_contDiff_two_not_polynomial_iteratedDeriv_vanish :
    let f : ℝ → ℝ := fun x ↦ if x ≤ 0 then 0 else x ^ 3
    ContDiff ℝ 2 f ∧ (∀ P : ℝ[X], ∃ t : ℝ, f t ≠ P.eval t) ∧
      ∀ x : ℝ, iteratedDeriv 1 f x = 0 ∨ iteratedDeriv 4 f x = 0 := by
  intro f
  let f1 : ℝ → ℝ := fun x ↦ if x ≤ 0 then 0 else 3 * x ^ 2
  let f2 : ℝ → ℝ := fun x ↦ if x ≤ 0 then 0 else 6 * x
  have hf2_cont : Continuous f2 := by
    refine continuous_iff_continuousAt.mpr fun x ↦ ?_
    rcases lt_trichotomy x 0 with hlt | rfl | hgt
    · exact (continuousAt_const (y := (0 : ℝ))).congr
        (Eventually.mono (Iio_mem_nhds hlt) fun y hy ↦ by simp [f2, le_of_lt hy])
    · refine Metric.continuousAt_iff.mpr fun ε hε ↦ ⟨ε / 6, by positivity, fun y hy ↦ ?_⟩
      rw [Real.dist_eq, sub_zero] at hy
      simp only [f2, le_refl, ↓reduceIte, dist_zero_right, Real.norm_eq_abs]
      split_ifs with hy0
      · simpa using hε
      · have hypos : 0 < y := lt_of_not_ge hy0
        rw [abs_of_pos hypos] at hy
        rw [abs_of_pos (mul_pos (by norm_num) hypos)]
        linarith
    · exact ((continuousAt_const.mul continuousAt_id : ContinuousAt (fun t ↦ 6 * t) x)).congr
        (Eventually.mono (Ioi_mem_nhds hgt) fun y hy ↦ by simp [f2, not_le.mpr hy])
  have hf1_deriv : ∀ x : ℝ, HasDerivAt f1 (f2 x) x := by
    intro x
    rcases lt_trichotomy x 0 with hlt | rfl | hgt
    · exact (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq
        (Eventually.mono (Iio_mem_nhds hlt) fun y hy ↦ by simp [f1, le_of_lt hy]) |>.congr_deriv
        (by simp [f2, le_of_lt hlt])
    · refine hasDerivAt_iff_tendsto_slope.mpr ?_
      rw [Metric.tendsto_nhdsWithin_nhds]
      intro ε hε
      refine ⟨ε / 3, by positivity, fun y _ hy_dist ↦ ?_⟩
      rw [Real.dist_eq, sub_zero] at hy_dist
      rw [Real.dist_eq]
      simp only [f1, f2, le_refl, ↓reduceIte, slope_def_field, sub_zero]
      split_ifs with hy0
      · simpa using hε
      · have hypos : 0 < y := lt_of_not_ge hy0
        rw [abs_of_pos hypos] at hy_dist
        have hcalc : 3 * y ^ 2 / y = 3 * y := by field_simp [hypos.ne']
        rw [hcalc, abs_of_pos (by linarith)]
        linarith
    · have hd : HasDerivAt (fun t : ℝ ↦ 3 * t ^ 2) (6 * x) x := by
        simpa [show (3 : ℝ) * (2 * x) = 6 * x by ring] using
          ((hasDerivAt_pow 2 x).const_mul (3 : ℝ))
      exact hd.congr_of_eventuallyEq
        (Eventually.mono (Ioi_mem_nhds hgt) fun y hy ↦ by simp [f1, not_le.mpr hy]) |>.congr_deriv
        (by simp [f2, not_le.mpr hgt])
  have hf_deriv : ∀ x : ℝ, HasDerivAt f (f1 x) x := by
    intro x
    rcases lt_trichotomy x 0 with hlt | rfl | hgt
    · exact (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq
        (Eventually.mono (Iio_mem_nhds hlt) fun y hy ↦ by simp [f, le_of_lt hy]) |>.congr_deriv
        (by simp [f1, le_of_lt hlt])
    · refine hasDerivAt_iff_tendsto_slope.mpr ?_
      rw [Metric.tendsto_nhdsWithin_nhds]
      intro ε hε
      refine ⟨Real.sqrt ε, Real.sqrt_pos.mpr hε, fun y _ hy_dist ↦ ?_⟩
      rw [Real.dist_eq, sub_zero] at hy_dist
      rw [Real.dist_eq]
      simp only [f, f1, le_refl, ↓reduceIte, slope_def_field, sub_zero]
      split_ifs with hy0
      · simpa using hε
      · have hypos : 0 < y := lt_of_not_ge hy0
        rw [abs_of_pos hypos] at hy_dist
        have hcalc : y ^ 3 / y = y ^ 2 := by field_simp [hypos.ne']
        rw [hcalc, abs_of_pos (sq_pos_of_pos hypos)]
        calc y ^ 2 < (Real.sqrt ε) ^ 2 := pow_lt_pow_left₀ hy_dist hypos.le (by norm_num)
          _ = ε := Real.sq_sqrt hε.le
    · have hd : HasDerivAt (fun t : ℝ ↦ t ^ 3) (3 * x ^ 2) x := by
        simpa using hasDerivAt_pow 3 x
      exact hd.congr_of_eventuallyEq
        (Eventually.mono (Ioi_mem_nhds hgt) fun y hy ↦ by simp [f, not_le.mpr hy]) |>.congr_deriv
        (by simp [f1, not_le.mpr hgt])
  have hf_deriv_eq : deriv f = f1 := funext fun x ↦ (hf_deriv x).deriv
  have hf1_deriv_eq : deriv f1 = f2 := funext fun x ↦ (hf1_deriv x).deriv
  have hf_cd2 : ContDiff ℝ 2 f := by
    refine (contDiff_nat_iff_iteratedDeriv (n := 2)).mpr ⟨fun m hm ↦ ?_, fun m hm ↦ ?_⟩
    · rcases m with _ | _ | _ | m
      · simpa [iteratedDeriv_zero] using
          continuous_iff_continuousAt.mpr fun x ↦ (hf_deriv x).differentiableAt.continuousAt
      · rw [iteratedDeriv_one, hf_deriv_eq]
        exact continuous_iff_continuousAt.mpr fun x ↦ (hf1_deriv x).differentiableAt.continuousAt
      · rw [iteratedDeriv_succ, iteratedDeriv_one, hf_deriv_eq, hf1_deriv_eq]
        exact hf2_cont
      · omega
    · rcases m with _ | _ | m
      · rw [iteratedDeriv_zero]
        exact fun x ↦ (hf_deriv x).differentiableAt
      · rw [iteratedDeriv_one, hf_deriv_eq]
        exact fun x ↦ (hf1_deriv x).differentiableAt
      · omega
  refine ⟨hf_cd2, ?_, ?_⟩
  · intro P
    by_contra hall
    push Not at hall
    have hL : ∀ x ∈ Ioo (-2 : ℝ) (-1), P.eval x = (0 : ℝ[X]).eval x := fun x hx ↦ by
      have h1 := hall x
      simp [f, (by linarith [hx.2] : x ≤ 0)] at h1
      simpa using h1.symm
    have hR : ∀ x ∈ Ioo (1 : ℝ) 2, P.eval x = ((Polynomial.X ^ 3 : ℝ[X])).eval x := fun x hx ↦ by
      have h1 := hall x
      simp [f, (by linarith [hx.1] : ¬ x ≤ 0)] at h1
      simpa using h1.symm
    have h0 := polynomial_eq_of_eqOn_open isOpen_Ioo ⟨-3 / 2, by norm_num, by norm_num⟩ hL
    have h1 := polynomial_eq_of_eqOn_open isOpen_Ioo ⟨3 / 2, by norm_num, by norm_num⟩ hR
    have hX : (Polynomial.X ^ 3 : ℝ[X]).eval 1 = (0 : ℝ) := by
      simpa using congrArg (Polynomial.eval (1 : ℝ)) (h1.symm.trans h0)
    norm_num at hX
  · intro x
    rcases le_or_gt x 0 with hle | hgt
    · left
      rw [iteratedDeriv_one]
      exact (hf_deriv x).deriv.trans (by simp [f1, hle])
    · right
      have heq : f =ᶠ[𝓝 x] fun t ↦ (Polynomial.X ^ 3 : ℝ[X]).eval t := by
        filter_upwards [Ioi_mem_nhds hgt] with y hy
        simp [f, not_le.mpr hy]
      rw [heq.iteratedDeriv_eq 4]
      exact forall_iteratedDeriv_polynomial_eq_zero_above_degree (Polynomial.X ^ 3)
        (by simp) x

end Real
