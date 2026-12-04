/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.CalculusOfVariations.FilterGamma
public import Mathlib.Topology.MetricSpace.Basic

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# Local Minimizers and Infimum-Fiber Pushforwards for Filter-Indexed Γ-Convergence

This module extends `PaperLib.Analysis.CalculusOfVariations.FilterGamma` with two general
variational tools used in mesh-refinement and discrete-to-continuum `Γ`-convergence:

1. **Infimum-fiber pushforward functionals
   (`PaperLib.Analysis.CalculusOfVariations.gammaPushforward`)**: given families of admissible
   spaces `A ν`, discrete functionals `E ν : A ν → EReal`, and lift maps `L ν : A ν → X` into a
   topological space `X`, the pushed-forward functional
   `gammaPushforward E L u = ⨅ (a : A) (_ : L a = u), E a` embeds discrete energies onto the
   continuum space `X` (with `inf ∅ = ⊤`). We provide its definitional API, monotonicity,
   `Γ`-liminf transfer from a lower semicontinuous limit functional with asymptotic one-sided
   comparison, and diagonal recovery construction along `𝓝[>] (0 : ℝ)` from a dense continuum
   approximation plus discrete recovery.
2. **Convergence of local minimizers in fixed metric balls**: while `Γ`-convergence does not
   preserve arbitrary local minimizers whose basins shrink, local minimizers in balls of a fixed
   radius `ρ > 0` *do* pass to local minimizers of the `Γ`-limit on `Metric.ball x₀ ρ`, with exact
   energy convergence `F ν (u ν) → f x₀`
   (`PaperLib.Analysis.CalculusOfVariations.TendstoGammaFilter.isMinOn_ball_of_tendsto`,
   `PaperLib.Analysis.CalculusOfVariations.TendstoGammaFilter.tendsto_apply_of_isMinOn_ball`, and
   their pushed-forward discrete version
   `TendstoGammaFilter.isMinOn_ball_and_tendsto_of_gammaPushforward`).

## Main definitions

* `PaperLib.Analysis.CalculusOfVariations.gammaPushforward`: infimum-fiber pushforward functional.

## Main results

* `PaperLib.Analysis.CalculusOfVariations.gammaPushforward_def`,
  `PaperLib.Analysis.CalculusOfVariations.gammaPushforward_le`,
  `PaperLib.Analysis.CalculusOfVariations.le_gammaPushforward_iff`,
  `PaperLib.Analysis.CalculusOfVariations.iInf_gammaPushforward`: order and infimum API for
  `gammaPushforward`.
* `PaperLib.Analysis.CalculusOfVariations.hasGammaLiminf_gammaPushforward_of_lsc`: `Γ`-liminf
  inequality for pushed-forward nonnegative functionals from lower semicontinuity and asymptotic
  comparison `f (L ν a) ≤ c ν * E ν a`.
* `PaperLib.Analysis.CalculusOfVariations.hasGammaLimsup_nhdsGT_zero_of_dense_approx`: diagonal
  `Γ`-limsup recovery along `𝓝[>] (0 : ℝ)` from continuum density and per-approximant recovery.
* `TendstoGammaFilter.isMinOn_ball_of_tendsto`,
  `TendstoGammaFilter.tendsto_apply_of_isMinOn_ball`,
  `TendstoGammaFilter.isMinOn_ball_and_tendsto_of_gammaPushforward` (in
  `PaperLib.Analysis.CalculusOfVariations`): fixed-radius local minimizers and their energy
  convergence under filter-indexed `Γ`-convergence on pseudometric spaces.

## References

* A. Braides, *Γ-Convergence for Beginners* (2002), Oxford University Press.
* B. Dacorogna, *Direct Methods in the Calculus of Variations* (2007), Springer.
* G. Dal Maso, *An Introduction to Γ-Convergence* (1993), Birkhäuser.
-/

public section

noncomputable section

open Filter Set Topology
open scoped ENNReal

namespace PaperLib.Analysis.CalculusOfVariations

/-! ### Infimum-fiber pushforward functionals -/

section GammaPushforward

variable {A X : Type*}

/-- The infimum-fiber pushforward of a functional `E : A → EReal` along a lift map `L : A → X`,
taking value `⊤` outside the range of `L`. -/
def gammaPushforward (E : A → EReal) (L : A → X) (u : X) : EReal :=
  ⨅ (a : A) (_ : L a = u), E a

/-- Definitional formula for `PaperLib.Analysis.CalculusOfVariations.gammaPushforward`. -/
theorem gammaPushforward_def (E : A → EReal) (L : A → X) (u : X) :
    gammaPushforward E L u = ⨅ (a : A) (_ : L a = u), E a := by
  rfl

/-- Evaluating `gammaPushforward E L` at `L a` is bounded above by `E a`. -/
@[simp]
theorem gammaPushforward_le (E : A → EReal) (L : A → X) (a : A) :
    gammaPushforward E L (L a) ≤ E a :=
  iInf_le_of_le a (iInf_le (fun _ : L a = L a ↦ E a) rfl)

/-- Order characterization of lower bounds on `gammaPushforward E L u`. -/
@[grind =]
theorem le_gammaPushforward_iff {E : A → EReal} {L : A → X} {u : X} {c : EReal} :
    c ≤ gammaPushforward E L u ↔ ∀ a : A, L a = u → c ≤ E a :=
  le_iInf₂_iff

/-- If `u` is not in the range of `L`, then `gammaPushforward E L u = ⊤`. -/
theorem gammaPushforward_eq_top_of_not_mem_range {E : A → EReal} {L : A → X} {u : X}
    (hu : u ∉ Set.range L) : gammaPushforward E L u = ⊤ :=
  top_unique <| le_gammaPushforward_iff.mpr fun a ha ↦ (hu ⟨a, ha⟩).elim

/-- The global infimum of `gammaPushforward E L` over `X` equals the global infimum of `E` over
`A`. -/
@[simp]
theorem iInf_gammaPushforward (E : A → EReal) (L : A → X) :
    (⨅ u : X, gammaPushforward E L u) = ⨅ a : A, E a := by
  refine le_antisymm ?_ ?_
  · exact le_iInf fun a ↦ (iInf_le _ (L a)).trans (gammaPushforward_le E L a)
  · exact le_iInf fun u ↦ le_gammaPushforward_iff.mpr fun a _ ↦ iInf_le E a

/-- If `f (L a) ≤ c * E a` for a positive finite real `c`, then
`f u ≤ c * gammaPushforward E L u` for all `u : X`. -/
theorem le_mul_gammaPushforward_of_forall {E : A → EReal} {L : A → X} {f : X → EReal}
    {c : ℝ} (hc : 0 < c) (h : ∀ a : A, f (L a) ≤ (c : EReal) * E a) (u : X) :
    f u ≤ (c : EReal) * gammaPushforward E L u := by
  have hc_pos : (0 : EReal) < (c : EReal) := EReal.coe_pos.mpr hc
  have hinv_pos : (0 : EReal) < ((c⁻¹ : ℝ) : EReal) := EReal.coe_pos.mpr (inv_pos.mpr hc)
  have hle : ((c⁻¹ : ℝ) : EReal) * f u ≤ gammaPushforward E L u := by
    rw [le_gammaPushforward_iff]
    intro a ha
    subst ha
    have hmul : ((c⁻¹ : ℝ) : EReal) * f (L a) ≤ ((c⁻¹ : ℝ) : EReal) * ((c : EReal) * E a) :=
      mul_le_mul_of_nonneg_left (h a) hinv_pos.le
    calc ((c⁻¹ : ℝ) : EReal) * f (L a)
        ≤ ((c⁻¹ : ℝ) : EReal) * ((c : EReal) * E a) := hmul
      _ = (((c⁻¹ : ℝ) : EReal) * (c : EReal)) * E a := (mul_assoc _ _ _).symm
      _ = (1 : EReal) * E a := by
          rw [← EReal.coe_mul, inv_mul_cancel₀ hc.ne', EReal.coe_one]
      _ = E a := one_mul _
  have hmul2 : (c : EReal) * (((c⁻¹ : ℝ) : EReal) * f u) ≤
      (c : EReal) * gammaPushforward E L u :=
    mul_le_mul_of_nonneg_left hle hc_pos.le
  calc f u = (1 : EReal) * f u := (one_mul _).symm
    _ = ((c : EReal) * ((c⁻¹ : ℝ) : EReal)) * f u := by
        rw [← EReal.coe_mul, mul_inv_cancel₀ hc.ne', EReal.coe_one]
    _ = (c : EReal) * (((c⁻¹ : ℝ) : EReal) * f u) := mul_assoc _ _ _
    _ ≤ (c : EReal) * gammaPushforward E L u := hmul2

end GammaPushforward

/-! ### Γ-liminf from lower semicontinuity and diagonal Γ-limsup along `𝓝[>] 0` -/

section GammaLiminfLimsup

variable {ι X : Type*}

/-- `Γ`-liminf inequality for pushed-forward functionals: if `f : X → EReal` is lower
semicontinuous and nonnegative, and eventually `f (L ν a) ≤ (c ν : EReal) * E ν a` with
`c ν → 1` along `l`, then `HasGammaLiminf l (fun ν ↦ gammaPushforward (E ν) (L ν)) f`. -/
theorem hasGammaLiminf_gammaPushforward_of_lsc [TopologicalSpace X]
    {A : ι → Type*} {l : Filter ι}
    {E : ∀ ν, A ν → EReal} {L : ∀ ν, A ν → X} {f : X → EReal} {c : ι → ℝ}
    (hlsc : LowerSemicontinuous f)
    (hf_nn : ∀ x, 0 ≤ f x)
    (hc : Tendsto c l (𝓝 1))
    (hcomp : ∀ᶠ ν in l, ∀ a : A ν, f (L ν a) ≤ (c ν : EReal) * E ν a) :
    HasGammaLiminf l (fun ν ↦ gammaPushforward (E ν) (L ν)) f := by
  intro x u hu
  have hc_pos : ∀ᶠ ν in l, 0 < c ν := hc.eventually (lt_mem_nhds zero_lt_one)
  have hle_ev : ∀ᶠ ν in l,
      (((c ν)⁻¹ : ℝ) : EReal) * f (u ν) ≤ gammaPushforward (E ν) (L ν) (u ν) := by
    filter_upwards [hc_pos, hcomp] with ν hν hcompν
    have hmul := le_mul_gammaPushforward_of_forall hν hcompν (u ν)
    have hinv_nn : (0 : EReal) ≤ (((c ν)⁻¹ : ℝ) : EReal) :=
      EReal.coe_nonneg.mpr (inv_nonneg.mpr hν.le)
    calc (((c ν)⁻¹ : ℝ) : EReal) * f (u ν)
        ≤ (((c ν)⁻¹ : ℝ) : EReal) * ((c ν : EReal) * gammaPushforward (E ν) (L ν) (u ν)) :=
          mul_le_mul_of_nonneg_left hmul hinv_nn
      _ = ((((c ν)⁻¹ : ℝ) : EReal) * (c ν : EReal)) * gammaPushforward (E ν) (L ν) (u ν) :=
          (mul_assoc _ _ _).symm
      _ = gammaPushforward (E ν) (L ν) (u ν) := by
          rw [← EReal.coe_mul, inv_mul_cancel₀ hν.ne', EReal.coe_one, one_mul]
  refine le_trans ?_ (liminf_le_liminf hle_ev)
  rw [le_liminf_iff]
  intro y hy
  induction y using EReal.rec with
  | bot =>
    filter_upwards [hc_pos] with ν hν
    exact lt_of_lt_of_le (EReal.bot_lt_coe 0)
      (mul_nonneg (EReal.coe_nonneg.mpr (inv_nonneg.mpr hν.le)) (hf_nn _))
  | top => exact (not_top_lt hy).elim
  | coe r =>
    by_cases hr : r < 0
    · filter_upwards [hc_pos] with ν hν
      exact lt_of_lt_of_le (EReal.coe_lt_coe_iff.mpr hr)
        (mul_nonneg (EReal.coe_nonneg.mpr (inv_nonneg.mpr hν.le)) (hf_nn _))
    · push Not at hr
      -- Choose a real `s` with `r < s` and `(s : EReal) < f x`
      obtain ⟨s, hrs, hsf⟩ : ∃ s : ℝ, r < s ∧ (s : EReal) < f x := by
        cases hfx : f x using EReal.rec with
        | bot => rw [hfx] at hy; exact (not_lt_bot hy).elim
        | top => exact ⟨r + 1, lt_add_one r, EReal.coe_lt_top _⟩
        | coe a =>
          rw [hfx, EReal.coe_lt_coe_iff] at hy
          exact ⟨(r + a) / 2, by linarith, EReal.coe_lt_coe_iff.mpr (by linarith)⟩
      have hs_pos : 0 < s := lt_of_le_of_lt hr hrs
      have hc_lt : ∀ᶠ ν in l, c ν < s / r ∨ r = 0 := by
        rcases eq_or_lt_of_le hr with rfl | hr_pos
        · exact Eventually.of_forall fun _ ↦ Or.inr rfl
        · have h1lt : 1 < s / r := (one_lt_div hr_pos).mpr hrs
          exact (hc.eventually (gt_mem_nhds h1lt)).mono fun _ h ↦ Or.inl h
      filter_upwards [hc_pos, hc_lt, hu.eventually (hlsc x s hsf)] with ν hν hcν hfν
      have hr_lt_inv_s : (r : EReal) < (((c ν)⁻¹ : ℝ) : EReal) * (s : EReal) := by
        rw [← EReal.coe_mul, EReal.coe_lt_coe_iff]
        rcases hcν with hlt | rfl
        · rcases eq_or_lt_of_le hr with rfl | hr_pos
          · positivity
          · have hmul : r * c ν < s := (lt_div_iff₀' hr_pos).mp hlt
            rw [inv_mul_eq_div]
            exact (lt_div_iff₀ hν).mpr hmul
        · positivity
      have hinv_pos : (0 : EReal) < (((c ν)⁻¹ : ℝ) : EReal) :=
        EReal.coe_pos.mpr (inv_pos.mpr hν)
      exact hr_lt_inv_s.trans_le (mul_le_mul_of_nonneg_left hfν.le hinv_pos.le)

private theorem exists_dyadic_thresholds {δ₀ : ℕ → ℝ} (hδ₀ : ∀ n, 0 < δ₀ n) :
    ∃ t : ℕ → ℝ,
      (∀ n, 0 < t n) ∧
      (∀ n, t n ≤ δ₀ n) ∧
      StrictAnti t ∧
      (∀ h : ℝ, 0 < h → h < t 0 → ∃ n : ℕ, t (n + 1) ≤ h ∧ h < t n) := by
  let t : ℕ → ℝ := Nat.rec (min (δ₀ 0) 1) (fun n prev ↦ min (prev / 2) (δ₀ (n + 1)))
  have ht_pos : ∀ n, 0 < t n := fun n ↦ by
    induction n with
    | zero => exact lt_min (hδ₀ 0) zero_lt_one
    | succ n ih => exact lt_min (half_pos ih) (hδ₀ (n + 1))
  have ht_le_δ : ∀ n, t n ≤ δ₀ n := fun n ↦ by
    cases n with
    | zero => exact min_le_left _ _
    | succ n => exact min_le_right _ _
  have ht_half : ∀ n, t (n + 1) ≤ t n / 2 := fun n ↦ min_le_left _ _
  have ht_le_pow : ∀ n, t n ≤ t 0 * (1 / 2 : ℝ) ^ n := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih =>
      calc t (n + 1) ≤ t n / 2 := ht_half n
        _ ≤ (t 0 * (1 / 2 : ℝ) ^ n) / 2 := by linarith
        _ = t 0 * (1 / 2 : ℝ) ^ (n + 1) := by ring
  have ht_tendsto : Tendsto t atTop (𝓝 0) := by
    refine squeeze_zero (fun n ↦ (ht_pos n).le) ht_le_pow ?_
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
      (by norm_num : (1 / 2 : ℝ) < 1)).const_mul (t 0)
  have ht_anti : StrictAnti t := strictAnti_nat_of_succ_lt fun n ↦
    (ht_half n).trans_lt (half_lt_self (ht_pos n))
  refine ⟨t, ht_pos, ht_le_δ, ht_anti, fun h hh0 hht0 ↦ ?_⟩
  have hex_le : ∃ m : ℕ, t m ≤ h := by
    obtain ⟨m, hm⟩ := (ht_tendsto.eventually (gt_mem_nhds hh0)).exists
    exact ⟨m, hm.le⟩
  let m := @Nat.find (fun k ↦ t k ≤ h) (Classical.decPred _) hex_le
  have hm_le : t m ≤ h := @Nat.find_spec (fun k ↦ t k ≤ h) (Classical.decPred _) hex_le
  have hm_pos : 0 < m := by
    by_contra hm0
    have : m = 0 := Nat.eq_zero_of_not_pos hm0
    rw [this] at hm_le
    linarith
  refine ⟨m - 1, ?_, ?_⟩
  · rwa [Nat.sub_add_cancel hm_pos]
  · exact not_le.mp (@Nat.find_min (fun k ↦ t k ≤ h) (Classical.decPred _) hex_le _
      (Nat.sub_lt hm_pos zero_lt_one))

/-- Diagonal `Γ`-limsup construction along `𝓝[>] (0 : ℝ)` on a pseudometric space `X`:
if every `u : X` with `f u < ⊤` can be approximated in `(X, dist)` and in energy by elements
admitting recovery families for `F h` as `h → 0⁺`, then `HasGammaLimsup (𝓝[>] (0 : ℝ)) F f`. -/
theorem hasGammaLimsup_nhdsGT_zero_of_dense_approx [PseudoMetricSpace X]
    {F : ℝ → X → EReal} {f : X → EReal}
    (happrox : ∀ u : X, f u ≠ ⊤ →
      ∀ ε : ℝ, 0 < ε → ∃ v : X, dist v u < ε ∧ f v ≤ f u + (ε : EReal) ∧
        ∀ η : ℝ, 0 < η → ∀ᶠ h in 𝓝[>] (0 : ℝ),
          ∃ w : X, dist w v < η ∧ F h w ≤ f v + (η : EReal)) :
    HasGammaLimsup (𝓝[>] (0 : ℝ)) F f := by
  intro u
  by_cases htop : f u = ⊤
  · exact ⟨fun _ ↦ u, tendsto_const_nhds, by rw [htop]; exact le_top⟩
  · have hstep : ∀ n : ℕ, ∃ v : X,
        dist v u < (1 : ℝ) / ((n : ℝ) + 1) ∧
        f v ≤ f u + (((1 : ℝ) / ((n : ℝ) + 1) : ℝ) : EReal) ∧
        ∃ δ > 0, ∀ h : ℝ, 0 < h → h < δ →
          ∃ w : X, dist w v < (1 : ℝ) / ((n : ℝ) + 1) ∧
            F h w ≤ f v + (((1 : ℝ) / ((n : ℝ) + 1) : ℝ) : EReal) := by
      intro n
      have hε : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      obtain ⟨v, hdv, hfv, hrec⟩ := happrox u htop _ hε
      obtain ⟨δ, hδ, hδ_spec⟩ := Metric.mem_nhdsWithin_iff.mp (hrec _ hε)
      refine ⟨v, hdv, hfv, δ, hδ, fun h hh0 hhδ ↦ hδ_spec ⟨?_, hh0⟩⟩
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hh0]
      exact hhδ
    choose v hdv hfv δ₀ hδ₀ hrec using hstep
    obtain ⟨t, ht_pos, ht_le_δ, ht_anti, hex_idx⟩ := exists_dyadic_thresholds hδ₀
    let w : ℝ → X := fun h ↦
      @dite _ (0 < h ∧ h < t 0) (Classical.propDecidable _)
        (fun hh ↦
          let n := (hex_idx h hh.1 hh.2).choose
          have hn : h < t n := (hex_idx h hh.1 hh.2).choose_spec.2
          (hrec n h hh.1 (hn.trans_le (ht_le_δ n))).choose)
        (fun _ ↦ u)
    have hw_eq : ∀ {h : ℝ} (hh : 0 < h ∧ h < t 0),
        w h = (hrec (hex_idx h hh.1 hh.2).choose h hh.1
          ((hex_idx h hh.1 hh.2).choose_spec.2.trans_le (ht_le_δ _))).choose :=
      fun hh ↦ by simp [w, hh]
    refine ⟨w, ?_, ?_⟩
    · rw [Metric.tendsto_nhds]
      intro ε hε
      obtain ⟨N, hN⟩ := exists_nat_gt (2 / ε)
      have hN_pos : 0 < (N : ℝ) := lt_trans (by positivity) hN
      have hinvN : 2 / ((N : ℝ) + 1) < ε := by
        have hlt : 2 / ε < (N : ℝ) + 1 := by linarith
        have hden : 0 < (N : ℝ) + 1 := by linarith
        exact (div_lt_iff₀ hden).mpr ((div_lt_iff₀ hε).mp hlt |> fun h' ↦ by linarith)
      filter_upwards [Ioo_mem_nhdsGT (ht_pos N)] with h hh
      have hht0 : h < t 0 := by
        rcases eq_or_lt_of_le (Nat.zero_le N) with h0 | h0
        · rw [← h0] at hh; exact hh.2
        · exact hh.2.trans (ht_anti h0)
      have hcond : 0 < h ∧ h < t 0 := ⟨hh.1, hht0⟩
      set n := (hex_idx h hh.1 hht0).choose
      have hn_spec := (hex_idx h hh.1 hht0).choose_spec
      have hN_le_n : N ≤ n := by
        by_contra hlt
        push Not at hlt
        have hle : t N ≤ t (n + 1) := ht_anti.antitone hlt
        linarith [hh.2, hn_spec.1]
      have hw_spec := (hrec n h hh.1 (hn_spec.2.trans_le (ht_le_δ n))).choose_spec
      calc dist (w h) u
          ≤ dist (w h) (v n) + dist (v n) u := dist_triangle _ (v n) u
        _ < 1 / ((n : ℝ) + 1) + 1 / ((n : ℝ) + 1) :=
            add_lt_add (by rw [hw_eq hcond]; exact hw_spec.1) (hdv n)
        _ = 2 / ((n : ℝ) + 1) := by ring
        _ ≤ 2 / ((N : ℝ) + 1) := by gcongr
        _ < ε := hinvN
    · rw [limsup_le_iff]
      intro b hb
      induction b using EReal.rec with
      | bot => exact (not_lt_bot hb).elim
      | top =>
        filter_upwards [Ioo_mem_nhdsGT (ht_pos 0)] with h hh
        have hcond : 0 < h ∧ h < t 0 := ⟨hh.1, hh.2⟩
        set n := (hex_idx h hh.1 hh.2).choose
        have hn_spec := (hex_idx h hh.1 hh.2).choose_spec
        have hw_spec := (hrec n h hh.1 (hn_spec.2.trans_le (ht_le_δ n))).choose_spec
        have hle : F h (w h) ≤ f u + (((1 : ℝ) / ((n : ℝ) + 1) : ℝ) : EReal) +
            (((1 : ℝ) / ((n : ℝ) + 1) : ℝ) : EReal) := by
          rw [hw_eq hcond]
          exact hw_spec.2.trans (add_le_add_left (hfv n) _)
        refine lt_of_le_of_lt hle ?_
        have h1ne : f u + (((1 : ℝ) / ((n : ℝ) + 1) : ℝ) : EReal) ≠ ⊤ :=
          (EReal.add_lt_top htop (EReal.coe_ne_top _)).ne
        exact EReal.add_lt_top h1ne (EReal.coe_ne_top _)
      | coe r =>
        cases hfu : f u using EReal.rec with
        | top => exact (htop hfu).elim
        | bot =>
          filter_upwards [Ioo_mem_nhdsGT (ht_pos 0)] with h hh
          have hcond : 0 < h ∧ h < t 0 := ⟨hh.1, hh.2⟩
          set n := (hex_idx h hh.1 hh.2).choose
          have hn_spec := (hex_idx h hh.1 hh.2).choose_spec
          have hw_spec := (hrec n h hh.1 (hn_spec.2.trans_le (ht_le_δ n))).choose_spec
          have hle : F h (w h) ≤ ⊥ + (((1 : ℝ) / ((n : ℝ) + 1) : ℝ) : EReal) +
              (((1 : ℝ) / ((n : ℝ) + 1) : ℝ) : EReal) := by
            rw [hw_eq hcond, ← hfu]
            exact hw_spec.2.trans (add_le_add_left (hfv n) _)
          have hbot : (⊥ : EReal) + (((1 : ℝ) / ((n : ℝ) + 1) : ℝ) : EReal) +
              (((1 : ℝ) / ((n : ℝ) + 1) : ℝ) : EReal) = ⊥ := by simp
          rw [hbot] at hle
          exact lt_of_le_of_lt hle (EReal.bot_lt_coe r)
        | coe a =>
          rw [hfu, EReal.coe_lt_coe_iff] at hb
          have hε : 0 < r - a := sub_pos.mpr hb
          obtain ⟨N, hN⟩ := exists_nat_gt (2 / (r - a))
          have hinvN : 2 / ((N : ℝ) + 1) < r - a := by
            have hlt : 2 / (r - a) < (N : ℝ) + 1 := by linarith
            have hden : 0 < (N : ℝ) + 1 := by
              have : 0 < (N : ℝ) := lt_trans (by positivity) hN
              linarith
            exact (div_lt_iff₀ hden).mpr ((div_lt_iff₀ hε).mp hlt |> fun h' ↦ by linarith)
          filter_upwards [Ioo_mem_nhdsGT (ht_pos N)] with h hh
          have hht0 : h < t 0 := by
            rcases eq_or_lt_of_le (Nat.zero_le N) with h0 | h0
            · rw [← h0] at hh; exact hh.2
            · exact hh.2.trans (ht_anti h0)
          have hcond : 0 < h ∧ h < t 0 := ⟨hh.1, hht0⟩
          set n := (hex_idx h hh.1 hht0).choose
          have hn_spec := (hex_idx h hh.1 hht0).choose_spec
          have hN_le_n : N ≤ n := by
            by_contra hlt
            push Not at hlt
            have hle : t N ≤ t (n + 1) := ht_anti.antitone hlt
            linarith [hh.2, hn_spec.1]
          have hw_spec := (hrec n h hh.1 (hn_spec.2.trans_le (ht_le_δ n))).choose_spec
          have hle : F h (w h) ≤ ((a + 2 / ((n : ℝ) + 1) : ℝ) : EReal) := by
            rw [hw_eq hcond]
            calc F h _
                ≤ f (v n) + (((1 : ℝ) / ((n : ℝ) + 1) : ℝ) : EReal) := hw_spec.2
              _ ≤ (f u + (((1 : ℝ) / ((n : ℝ) + 1) : ℝ) : EReal)) +
                    (((1 : ℝ) / ((n : ℝ) + 1) : ℝ) : EReal) :=
                  add_le_add_left (hfv n) _
              _ = ((a + 2 / ((n : ℝ) + 1) : ℝ) : EReal) := by
                  rw [hfu, ← EReal.coe_add, ← EReal.coe_add]
                  congr 1; ring
          refine lt_of_le_of_lt hle (EReal.coe_lt_coe_iff.mpr ?_)
          have hle2 : 2 / ((n : ℝ) + 1) ≤ 2 / ((N : ℝ) + 1) := by gcongr
          linarith

end GammaLiminfLimsup

/-! ### Fixed-radius local minimizers under filter-indexed Γ-convergence -/

section LocalMinimizers

variable {ι X : Type*} [PseudoMetricSpace X]

/-- If `F` `Γ`-converges to `f` along a proper filter `l` on a pseudometric space `X`, and
`u : ι → X` converges to `x₀` while eventually minimizing `F ν` on `Metric.ball (u ν) ρ` (with a
fixed radius `ρ > 0`), then `x₀` minimizes `f` on `Metric.ball x₀ ρ`. -/
theorem TendstoGammaFilter.isMinOn_ball_of_tendsto {l : Filter ι} [l.NeBot]
    {F : ι → X → EReal} {f : X → EReal} (h : TendstoGammaFilter l F f)
    {x₀ : X} {u : ι → X} {ρ : ℝ} (hu : Tendsto u l (𝓝 x₀))
    (hmin : ∀ᶠ ν in l, IsMinOn (F ν) (Metric.ball (u ν) ρ) (u ν)) :
    IsMinOn f (Metric.ball x₀ ρ) x₀ := by
  intro v hv
  obtain ⟨w, hw, hwsup⟩ := h.hasGammaLimsup.exists_tendsto_limsup_le v
  have hdist : dist v x₀ < ρ := hv
  have hε : 0 < (ρ - dist v x₀) / 2 := by linarith
  have hw_ball : ∀ᶠ ν in l, w ν ∈ Metric.ball (u ν) ρ := by
    filter_upwards [hw.eventually (Metric.ball_mem_nhds v hε),
      hu.eventually (Metric.ball_mem_nhds x₀ hε)] with ν hνw hνu
    rw [Metric.mem_ball]
    calc dist (w ν) (u ν)
        ≤ dist (w ν) v + dist v x₀ + dist x₀ (u ν) := dist_triangle4 (w ν) v x₀ (u ν)
      _ = dist (w ν) v + dist v x₀ + dist (u ν) x₀ := by rw [dist_comm x₀ (u ν)]
      _ < (ρ - dist v x₀) / 2 + dist v x₀ + (ρ - dist v x₀) / 2 := by
          linarith [Metric.mem_ball.mp hνw, Metric.mem_ball.mp hνu]
      _ = ρ := by ring
  have hle_ev : ∀ᶠ ν in l, F ν (u ν) ≤ F ν (w ν) := by
    filter_upwards [hmin, hw_ball] with ν hminν hwν
    exact hminν hwν
  calc f x₀ ≤ liminf (fun ν ↦ F ν (u ν)) l := h.hasGammaLiminf.le_liminf hu
    _ ≤ limsup (fun ν ↦ F ν (u ν)) l := liminf_le_limsup
    _ ≤ limsup (fun ν ↦ F ν (w ν)) l := limsup_le_limsup hle_ev
    _ ≤ f v := hwsup

/-- Under the hypotheses of `TendstoGammaFilter.isMinOn_ball_of_tendsto` with `0 < ρ`, the
energies `F ν (u ν)` converge to `f x₀` along `l`. -/
theorem TendstoGammaFilter.tendsto_apply_of_isMinOn_ball {l : Filter ι}
    {F : ι → X → EReal} {f : X → EReal} (h : TendstoGammaFilter l F f)
    {x₀ : X} {u : ι → X} {ρ : ℝ} (hρ : 0 < ρ) (hu : Tendsto u l (𝓝 x₀))
    (hmin : ∀ᶠ ν in l, IsMinOn (F ν) (Metric.ball (u ν) ρ) (u ν)) :
    Tendsto (fun ν ↦ F ν (u ν)) l (𝓝 (f x₀)) := by
  obtain ⟨w, hw, hwsup⟩ := h.hasGammaLimsup.exists_tendsto_limsup_le x₀
  have hε : 0 < ρ / 2 := half_pos hρ
  have hle_ev : ∀ᶠ ν in l, F ν (u ν) ≤ F ν (w ν) := by
    filter_upwards [hmin, hw.eventually (Metric.ball_mem_nhds x₀ hε),
      hu.eventually (Metric.ball_mem_nhds x₀ hε)] with ν hminν hνw hνu
    refine hminν ?_
    rw [Metric.mem_ball]
    calc dist (w ν) (u ν) ≤ dist (w ν) x₀ + dist x₀ (u ν) := dist_triangle _ _ _
      _ = dist (w ν) x₀ + dist (u ν) x₀ := by rw [dist_comm x₀ (u ν)]
      _ < ρ / 2 + ρ / 2 := by
          linarith [Metric.mem_ball.mp hνw, Metric.mem_ball.mp hνu]
      _ = ρ := add_halves ρ
  exact h.hasGammaLiminf.tendsto_apply_of_limsup_le hu
    ((limsup_le_limsup hle_ev).trans hwsup)

/-- Fixed-radius local minimizers of discrete functionals lifted via `gammaPushforward`: if
`gammaPushforward (E ν) (L ν)` `Γ`-converges to `f` along a proper filter `l`, and discrete
elements `a ν : A ν` eventually minimize `E ν` among all `b : A ν` with
`dist (L ν b) (L ν (a ν)) < ρ`, and `L ν (a ν) → x₀`, then `x₀` minimizes `f` on
`Metric.ball x₀ ρ` and `E ν (a ν) → f x₀`. -/
theorem TendstoGammaFilter.isMinOn_ball_and_tendsto_of_gammaPushforward
    {A : ι → Type*} {l : Filter ι} [l.NeBot]
    {E : ∀ ν, A ν → EReal} {L : ∀ ν, A ν → X} {f : X → EReal}
    (h : TendstoGammaFilter l (fun ν ↦ gammaPushforward (E ν) (L ν)) f)
    {x₀ : X} {a : ∀ ν, A ν} {ρ : ℝ} (hρ : 0 < ρ)
    (ha : Tendsto (fun ν ↦ L ν (a ν)) l (𝓝 x₀))
    (hmin : ∀ᶠ ν in l, ∀ b : A ν, dist (L ν b) (L ν (a ν)) < ρ → E ν (a ν) ≤ E ν b) :
    IsMinOn f (Metric.ball x₀ ρ) x₀ ∧ Tendsto (fun ν ↦ E ν (a ν)) l (𝓝 (f x₀)) := by
  have hpush_min : ∀ᶠ ν in l, ∀ v ∈ Metric.ball (L ν (a ν)) ρ,
      E ν (a ν) ≤ gammaPushforward (E ν) (L ν) v := by
    filter_upwards [hmin] with ν hminν v hv
    rw [le_gammaPushforward_iff]
    intro b hb
    exact hminν b (hb ▸ Metric.mem_ball.mp hv)
  have hmin_push : ∀ᶠ ν in l,
      IsMinOn (gammaPushforward (E ν) (L ν)) (Metric.ball (L ν (a ν)) ρ) (L ν (a ν)) := by
    filter_upwards [hpush_min] with ν hν v hv
    exact (gammaPushforward_le (E ν) (L ν) (a ν)).trans (hν v hv)
  have hball := h.isMinOn_ball_of_tendsto ha hmin_push
  have hlim_push := h.tendsto_apply_of_isMinOn_ball hρ ha hmin_push
  have heq_ev : ∀ᶠ ν in l, E ν (a ν) = gammaPushforward (E ν) (L ν) (L ν (a ν)) := by
    filter_upwards [hpush_min] with ν hν
    exact le_antisymm (hν (L ν (a ν)) (Metric.mem_ball_self hρ))
      (gammaPushforward_le (E ν) (L ν) (a ν))
  exact ⟨hball, hlim_push.congr' (heq_ev.mono fun _ h ↦ h.symm)⟩

end LocalMinimizers

/-! ### Non-vacuity witnesses -/

section Witnesses

/-- Positive and negative witnesses for `gammaPushforward` and fixed-radius local minimizers on
`ℝ`: over a two-element fiber `Bool`, `gammaPushforward` takes the minimum value `0` on the range
of `L` and `⊤` outside it, and the constant family `x ↦ (x ^ 2 : EReal)` achieves local (and
global) minimality at `0` while failing minimality at `1`. -/
private theorem exists_gammaPushforward_localMin_witnesses :
    (∃ (E : Bool → EReal) (L : Bool → ℝ),
      gammaPushforward E L 0 = 0 ∧ gammaPushforward E L 1 = ⊤) ∧
    (∃ (F : ℝ → ℝ → EReal) (f : ℝ → EReal),
      TendstoGammaFilter (𝓝[>] (0 : ℝ)) F f ∧
      IsMinOn f (Metric.ball (0 : ℝ) 1) 0 ∧
      ¬ IsMinOn f (Metric.ball (1 : ℝ) 1) 1) := by
  refine ⟨⟨fun b ↦ if b then 0 else 1, fun _ ↦ 0, ?_, ?_⟩,
    ⟨fun _ x ↦ ((x ^ 2 : ℝ) : EReal), fun x ↦ ((x ^ 2 : ℝ) : EReal), ?_, ?_, ?_⟩⟩
  · refine le_antisymm (gammaPushforward_le _ _ true) ?_
    rw [le_gammaPushforward_iff]
    intro b _
    cases b <;> simp
  · exact gammaPushforward_eq_top_of_not_mem_range fun ⟨_, h⟩ ↦ zero_ne_one h
  · exact LowerSemicontinuous.tendstoGammaFilter_const
      (continuous_coe_real_ereal.comp (continuous_pow 2)).lowerSemicontinuous
  · intro x _
    exact EReal.coe_le_coe_iff.mpr (by nlinarith)
  · intro hmin
    have hmem : (1 / 2 : ℝ) ∈ Metric.ball (1 : ℝ) 1 := by
      rw [Metric.mem_ball, Real.dist_eq]; norm_num
    have hle := EReal.coe_le_coe_iff.mp (hmin hmem)
    norm_num at hle

end Witnesses

end PaperLib.Analysis.CalculusOfVariations
