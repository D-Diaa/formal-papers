module

public import Mathlib.Analysis.Analytic.Order
public import Mathlib.Analysis.Meromorphic.Order
public import Mathlib.NumberTheory.Harmonic.ZetaAsymp
public import Mathlib.NumberTheory.LSeries.ZetaZeros

import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaBounds
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.BorelCaratheodory
import Mathlib.Analysis.Complex.JensenFormula
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Meromorphic.NormalForm
import TauCeti.Analysis.Complex.BranchLogRoot
import TauCeti.NumberTheory.LSeries.CompletedRiemannZeta

/-!
# Zero Multiplicity, Jensen Counts, and Local Partial Fraction of `ζ'/ζ`

This module defines the zero-counting function `RiemannZeta.zetaZeroCount` for `riemannZeta`
weighted by analytic multiplicity, proves the Jensen unit-strip zero count and Borel–Carathéodory
local partial-fraction expansion of `logDeriv riemannZeta`, and establishes horizontal-line
avoidance bounds on `logDeriv riemannZeta (σ ± T' * I)`.
-/

@[expose] public section

open Complex Real Filter Set Finset MeasureTheory Metric
open scoped Topology

namespace RiemannZeta

/-! ### Section 1: Zero multiplicity, nonvanishing strip `(-2, 0]`, and zero boxes -/

/-- Multiplicity of `ρ` as a zero of `riemannZeta₁ s = (s - 1) * riemannZeta s` (which agrees
with the zero multiplicity of `riemannZeta` everywhere away from `s = 1`, and is `0` at `1`). -/
noncomputable def zetaZeroOrder (ρ : ℂ) : ℕ :=
  analyticOrderNatAt riemannZeta₁ ρ

/-- Away from `s = 1`, `riemannZeta₁ s = 0` iff `riemannZeta s = 0`. -/
theorem riemannZeta₁_eq_zero_iff {s : ℂ} (hs : s ≠ 1) :
    riemannZeta₁ s = 0 ↔ riemannZeta s = 0 := by
  rw [riemannZeta_eq_inv_sub_mul hs]
  have hinv : (s - 1)⁻¹ ≠ 0 := inv_ne_zero (sub_ne_zero.mpr hs)
  simp [hinv]

/-- `riemannZeta₁` is analytic at every complex point. -/
theorem analyticAt_riemannZeta₁ (s : ℂ) : AnalyticAt ℂ riemannZeta₁ s :=
  differentiable_riemannZeta₁.analyticAt s

/-- `riemannZeta₁` is not identically zero near any point (finite analytic order everywhere). -/
theorem analyticOrderAt_riemannZeta₁_ne_top (s : ℂ) :
    analyticOrderAt riemannZeta₁ s ≠ ⊤ := by
  intro htop
  have hev : ∀ᶠ z in 𝓝 s, riemannZeta₁ z = 0 := analyticOrderAt_eq_top.mp htop
  have han : AnalyticOnNhd ℂ riemannZeta₁ univ := fun z _ ↦ analyticAt_riemannZeta₁ z
  have h1 : riemannZeta₁ 1 = 0 :=
    han.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ (mem_univ s) hev
      (mem_univ (1 : ℂ))
  rw [riemannZeta₁_one] at h1
  exact one_ne_zero h1

/-- `zetaZeroOrder ρ = 0` iff `riemannZeta₁ ρ ≠ 0`. -/
theorem zetaZeroOrder_eq_zero_iff {ρ : ℂ} :
    zetaZeroOrder ρ = 0 ↔ riemannZeta₁ ρ ≠ 0 := by
  rw [zetaZeroOrder, analyticOrderNatAt]
  have hne := analyticOrderAt_riemannZeta₁_ne_top ρ
  have hiff := (analyticAt_riemannZeta₁ ρ).analyticOrderAt_eq_zero
  constructor
  · intro h0
    have hord : analyticOrderAt riemannZeta₁ ρ = 0 := by
      have hcast := ENat.natCast_toNat hne
      rw [h0, Nat.cast_zero] at hcast
      exact hcast.symm
    exact hiff.mp hord
  · intro hnz
    have hord : analyticOrderAt riemannZeta₁ ρ = 0 := hiff.mpr hnz
    rw [hord]
    rfl

/-- At any zero `ρ ≠ 1` of `riemannZeta`, `zetaZeroOrder ρ` is positive. -/
theorem zetaZeroOrder_pos_of_eq_zero {ρ : ℂ} (hρ : riemannZeta ρ = 0) (h1 : ρ ≠ 1) :
    0 < zetaZeroOrder ρ := by
  refine Nat.pos_of_ne_zero fun h0 ↦ ?_
  exact (zetaZeroOrder_eq_zero_iff.mp h0) ((riemannZeta₁_eq_zero_iff h1).mpr hρ)

/-- The meromorphic order of `riemannZeta₁` at any `ρ : ℂ` equals `zetaZeroOrder ρ`. -/
theorem meromorphicOrderAt_riemannZeta₁_eq (ρ : ℂ) :
    meromorphicOrderAt riemannZeta₁ ρ = ((zetaZeroOrder ρ : ℤ) : WithTop ℤ) := by
  rw [(analyticAt_riemannZeta₁ ρ).meromorphicOrderAt_eq, zetaZeroOrder, analyticOrderNatAt]
  have hcast := ENat.natCast_toNat (analyticOrderAt_riemannZeta₁_ne_top ρ)
  rw [← hcast]
  simp

/-- `riemannZeta` has no zeros in the vertical strip `-2 < s.re ≤ 0`. -/
theorem riemannZeta_ne_zero_of_neg_two_lt_re_le_zero {s : ℂ}
    (hlo : (-2 : ℝ) < s.re) (hhi : s.re ≤ 0) : riemannZeta s ≠ 0 := by
  rcases eq_or_ne s 0 with rfl | hs0
  · rw [riemannZeta_zero]; norm_num
  have hs1 : s ≠ 1 := fun h ↦ by rw [h, one_re] at hhi; linarith
  have h1s_re : 1 ≤ (1 - s).re := by simp only [sub_re, one_re]; linarith
  have h1s_ne0 : 1 - s ≠ 0 := fun h ↦ by
    have := congrArg Complex.re h; simp only [sub_re, one_re, zero_re] at this; linarith
  have h1s_ne1 : 1 - s ≠ 1 := fun h ↦ hs0 (sub_eq_self.mp h)
  -- Use `completedRiemannZeta s = completedRiemannZeta (1 - s)` and `riemannZeta_def_of_ne_zero`
  have hΛ1s : completedRiemannZeta (1 - s) ≠ 0 := by
    have hdef := riemannZeta_def_of_ne_zero h1s_ne0
    have hζ1s : riemannZeta (1 - s) ≠ 0 := riemannZeta_ne_zero_of_one_le_re h1s_re
    intro h0
    rw [h0, zero_div] at hdef
    exact hζ1s hdef
  have hΛs : completedRiemannZeta s ≠ 0 := by
    rwa [completedRiemannZeta_one_sub] at hΛ1s
  have hΓs : Complex.Gammaℝ s ≠ 0 := by
    rw [Complex.Gammaℝ_def]
    refine mul_ne_zero ?_ (Complex.Gamma_ne_zero fun m hm ↦ ?_)
    · rw [Complex.cpow_def_of_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero)]
      exact Complex.exp_ne_zero _
    · have hre := congrArg Complex.re hm
      simp only [div_ofNat_re, neg_re, natCast_re] at hre
      have hm_eq : m = 0 := by
        rcases Nat.eq_zero_or_pos m with rfl | hmpos
        · rfl
        · have : (1 : ℝ) ≤ m := by exact_mod_cast hmpos
          linarith
      subst hm_eq
      simp only [Nat.cast_zero, neg_zero, div_eq_zero_iff, OfNat.ofNat_ne_zero, or_false] at hm
      exact hs0 hm
  rw [riemannZeta_def_of_ne_zero hs0]
  exact div_ne_zero hΛs hΓs

/-- Every zero of `riemannZeta₁` in `ℂ` satisfies either `ρ.re ≤ -2` or `0 < ρ.re < 1`. -/
theorem re_le_neg_two_or_mem_Ioo_of_riemannZeta₁_eq_zero {ρ : ℂ}
    (hρ : riemannZeta₁ ρ = 0) :
    ρ.re ≤ -2 ∨ (0 < ρ.re ∧ ρ.re < 1) := by
  have hρ1 : ρ ≠ 1 := fun h ↦ by rw [h, riemannZeta₁_one] at hρ; exact one_ne_zero hρ
  have hζ : riemannZeta ρ = 0 := (riemannZeta₁_eq_zero_iff hρ1).mp hρ
  by_cases h1 : 1 ≤ ρ.re
  · exact absurd hζ (riemannZeta_ne_zero_of_one_le_re h1)
  push Not at h1
  by_cases h0 : 0 < ρ.re
  · exact Or.inr ⟨h0, h1⟩
  push Not at h0
  by_cases h2 : -2 < ρ.re
  · exact absurd hζ (riemannZeta_ne_zero_of_neg_two_lt_re_le_zero h2 h0)
  push Not at h2
  exact Or.inl h2

/-- Finite set of zeros of `riemannZeta` in the closed box `[σ, 1] × [-T, T]`. -/
noncomputable def zetaZerosInBox (σ T : ℝ) : Finset ℂ :=
  ((isCompact_Icc (a := σ) (b := 1)).reProdIm (isCompact_Icc (a := -T) (b := T))
    |>.inter_riemannZetaZeros_finite).toFinset

/-- Membership characterization of `zetaZerosInBox`. -/
@[simp]
theorem mem_zetaZerosInBox {σ T : ℝ} {ρ : ℂ} :
    ρ ∈ zetaZerosInBox σ T ↔
      riemannZeta ρ = 0 ∧ σ ≤ ρ.re ∧ ρ.re ≤ 1 ∧ |ρ.im| ≤ T := by
  simp only [zetaZerosInBox, Set.Finite.mem_toFinset, Set.mem_inter_iff, Complex.mem_reProdIm,
    Set.mem_Icc, mem_riemannZetaZeros, abs_le]
  tauto

/-- Every zero in `zetaZerosInBox σ T` for `0 ≤ σ` lies strictly in the critical strip
`0 < ρ.re < 1` (in particular `ρ ≠ 0` and `ρ ≠ 1`). -/
theorem re_mem_Ioo_of_mem_zetaZerosInBox {σ T : ℝ} (hσ : 0 ≤ σ) {ρ : ℂ}
    (hρ : ρ ∈ zetaZerosInBox σ T) : 0 < ρ.re ∧ ρ.re < 1 := by
  obtain ⟨hζ, hlo, _, _⟩ := mem_zetaZerosInBox.mp hρ
  have hlt1 : ρ.re < 1 := by
    by_contra h
    push Not at h
    exact riemannZeta_ne_zero_of_one_le_re h hζ
  have hgt0 : 0 < ρ.re := by
    by_contra h
    push Not at h
    exact riemannZeta_ne_zero_of_neg_two_lt_re_le_zero (by linarith) h hζ
  exact ⟨hgt0, hlt1⟩

/-- Zero-counting function `N(σ, T)`: total multiplicity of zeros of `riemannZeta` in
`[σ, 1] × [-T, T]`. -/
noncomputable def zetaZeroCount (σ T : ℝ) : ℕ :=
  ∑ ρ ∈ zetaZerosInBox σ T, zetaZeroOrder ρ

/-- `zetaZeroCount σ T` is monotone in `T`. -/
theorem zetaZeroCount_mono_right {σ T₁ T₂ : ℝ} (hT : T₁ ≤ T₂) :
    zetaZeroCount σ T₁ ≤ zetaZeroCount σ T₂ := by
  refine Finset.sum_le_sum_of_subset fun ρ hρ ↦ ?_
  obtain ⟨hζ, hlo, hhi, him⟩ := mem_zetaZerosInBox.mp hρ
  exact mem_zetaZerosInBox.mpr ⟨hζ, hlo, hhi, him.trans hT⟩

/-- `zetaZeroCount σ T` is antitone in `σ`. -/
theorem zetaZeroCount_anti_left {σ₁ σ₂ T : ℝ} (hσ : σ₁ ≤ σ₂) :
    zetaZeroCount σ₂ T ≤ zetaZeroCount σ₁ T := by
  refine Finset.sum_le_sum_of_subset fun ρ hρ ↦ ?_
  obtain ⟨hζ, hlo, hhi, him⟩ := mem_zetaZerosInBox.mp hρ
  exact mem_zetaZerosInBox.mpr ⟨hζ, hσ.trans hlo, hhi, him⟩

/-- Finite set of zeros of `riemannZeta₁` in a closed ball `closedBall c r`. -/
noncomputable def zetaZerosInClosedBall (c : ℂ) (r : ℝ) : Finset ℂ :=
  (((isCompact_closedBall c r).inter_riemannZetaZeros_finite).subset
    (t := closedBall c r ∩ riemannZeta₁ ⁻¹' {0}) fun z hz ↦ by
      refine ⟨hz.1, ?_⟩
      have hz1 : z ≠ 1 := fun h ↦ by
        have h1 : riemannZeta₁ 1 = 0 := h ▸ hz.2
        rw [riemannZeta₁_one] at h1
        exact one_ne_zero h1
      exact (riemannZeta₁_eq_zero_iff hz1).mp hz.2).toFinset

/-- Membership characterization of `zetaZerosInClosedBall`. -/
@[simp]
theorem mem_zetaZerosInClosedBall {c : ℂ} {r : ℝ} {ρ : ℂ} :
    ρ ∈ zetaZerosInClosedBall c r ↔ ρ ∈ closedBall c r ∧ riemannZeta₁ ρ = 0 := by
  simp only [zetaZerosInClosedBall, Set.Finite.mem_toFinset, Set.mem_inter_iff, Set.mem_preimage,
    Set.mem_singleton_iff]

/-! ### Section 2: Strip growth of `riemannZeta₁` and Jensen zero count in balls -/

/-- Polynomial growth of `riemannZeta₁` on any vertical strip `a ≤ s.re ≤ b`. -/
theorem exists_norm_riemannZeta₁_le_on_strip (a b : ℝ) :
    ∃ C A : ℝ, 0 < C ∧ 0 ≤ A ∧ ∀ s : ℂ, a ≤ s.re → s.re ≤ b →
      ‖riemannZeta₁ s‖ ≤ C * (2 + |s.im|) ^ A := by
  obtain ⟨Cs, As, hCs, hAs, hstrip⟩ := exists_norm_riemannZeta_le_on_strip a b
  have hcomp : IsCompact (Set.Icc a b ×ℂ Set.Icc (-1 : ℝ) 1) :=
    isCompact_Icc.reProdIm isCompact_Icc
  obtain ⟨M₀, hM₀⟩ := hcomp.exists_bound_of_continuousOn
    differentiable_riemannZeta₁.continuous.continuousOn
  set B : ℝ := max (|a| + 1) (|b| + 1) + 1
  set C₀ : ℝ := max (max 1 M₀) (B * Cs)
  refine ⟨C₀, As + 1, by positivity, by positivity, fun s hsa hsb ↦ ?_⟩
  have hbase : 1 ≤ 2 + |s.im| := by linarith [abs_nonneg s.im]
  by_cases him : 1 ≤ |s.im|
  · have hs1 : s ≠ 1 := fun h ↦ by rw [h, one_im, abs_zero] at him; linarith
    have h1 : ‖s - 1‖ ≤ B * (2 + |s.im|) := by
      have hre : |s.re - 1| ≤ B := by
        have h1' : |s.re| ≤ max (|a|) (|b|) := by
          rw [abs_le]
          constructor
          · linarith [neg_abs_le a, le_max_left (|a|) (|b|)]
          · linarith [le_abs_self b, le_max_right (|a|) (|b|)]
        have htri : |s.re - 1| ≤ |s.re| + 1 := by
          simpa using abs_sub s.re 1
        dsimp only [B]
        have : max (|a|) (|b|) + 1 ≤ max (|a| + 1) (|b| + 1) + 1 := by
          rcases le_total (|a|) (|b|) with hab | hba
          · rw [max_eq_right hab]; linarith [le_max_right (|a| + 1) (|b| + 1)]
          · rw [max_eq_left hba]; linarith [le_max_left (|a| + 1) (|b| + 1)]
        linarith
      have hnorm : ‖s - 1‖ ≤ |s.re - 1| + |s.im| := by
        have := Complex.norm_le_abs_re_add_abs_im (s - 1)
        simpa only [sub_re, one_re, sub_im, one_im, sub_zero] using this
      have hB1 : 1 ≤ B := by
        dsimp only [B]; linarith [le_max_left (|a| + 1) (|b| + 1), abs_nonneg a]
      nlinarith [abs_nonneg s.im]
    have hζ₁ : riemannZeta₁ s = (s - 1) * riemannZeta s := by
      rw [riemannZeta_eq_inv_sub_mul hs1, ← mul_assoc, mul_inv_cancel₀ (sub_ne_zero.mpr hs1),
        one_mul]
    rw [hζ₁, norm_mul]
    have hζbd := hstrip s hsa hsb him
    have h12 : (1 + |s.im|) ^ As ≤ (2 + |s.im|) ^ As := by
      gcongr; linarith
    calc ‖s - 1‖ * ‖riemannZeta s‖
        ≤ (B * (2 + |s.im|)) * (Cs * (1 + |s.im|) ^ As) := by gcongr
      _ ≤ (B * (2 + |s.im|)) * (Cs * (2 + |s.im|) ^ As) := by gcongr
      _ = (B * Cs) * (2 + |s.im|) ^ (As + 1) := by
            rw [Real.rpow_add (by positivity), Real.rpow_one]; ring
      _ ≤ C₀ * (2 + |s.im|) ^ (As + 1) := by
            gcongr; exact le_max_right _ _
  · push Not at him
    have hmem : s ∈ Set.Icc a b ×ℂ Set.Icc (-1 : ℝ) 1 := by
      rw [Complex.mem_reProdIm]
      exact ⟨⟨hsa, hsb⟩, abs_le.mp him.le⟩
    have hbd := hM₀ s hmem
    have hrp : 1 ≤ (2 + |s.im|) ^ (As + 1) := Real.one_le_rpow hbase (by positivity)
    calc ‖riemannZeta₁ s‖ ≤ M₀ := hbd
      _ ≤ max 1 M₀ := le_max_right _ _
      _ ≤ C₀ := le_max_left _ _
      _ = C₀ * 1 := (mul_one _).symm
      _ ≤ C₀ * (2 + |s.im|) ^ (As + 1) := by gcongr

/-- Lower bound `‖riemannZeta₁ (2 + t * I)‖ ≥ 1 / 4` for all `t : ℝ`. -/
theorem one_fourth_le_norm_riemannZeta₁_two_add (t : ℝ) :
    (1 / 4 : ℝ) ≤ ‖riemannZeta₁ ((2 : ℂ) + (t : ℂ) * I)‖ := by
  set c : ℂ := (2 : ℂ) + (t : ℂ) * I
  have hc_re : c.re = 2 := by simp [c]
  have hc1 : c ≠ 1 := fun h ↦ by have := congrArg Complex.re h; simp [c] at this
  have hζ₁ : riemannZeta₁ c = (c - 1) * riemannZeta c := by
    rw [riemannZeta_eq_inv_sub_mul hc1, ← mul_assoc, mul_inv_cancel₀ (sub_ne_zero.mpr hc1),
      one_mul]
  rw [hζ₁, norm_mul]
  have h1 : (1 : ℝ) ≤ ‖c - 1‖ := by
    have hre : (c - 1).re = 1 := by simp [c]; norm_num
    calc (1 : ℝ) = |(c - 1).re| := by rw [hre, abs_one]
      _ ≤ ‖c - 1‖ := Complex.abs_re_le_norm _
  have h2 : (1 / 4 : ℝ) ≤ ‖riemannZeta c‖ :=
    one_fourth_le_norm_riemannZeta_of_two_le_re (by rw [hc_re])
  nlinarith

/-- The sum of `zetaZeroOrder ρ` over `zetaZerosInClosedBall c r` equals the finsum of the
analytic divisor of `riemannZeta₁` on `closedBall c r`. -/
private lemma sum_zetaZeroOrder_closedBall_eq_finsum_divisor (c : ℂ) (r : ℝ) :
    ((∑ ρ ∈ zetaZerosInClosedBall c r, zetaZeroOrder ρ : ℕ) : ℝ) =
      ((∑ᶠ u, MeromorphicOn.divisor riemannZeta₁ (closedBall c r) u : ℤ) : ℝ) := by
  have han : AnalyticOnNhd ℂ riemannZeta₁ (closedBall c r) :=
    fun z _ ↦ analyticAt_riemannZeta₁ z
  have hdiv_eq : ∀ u : ℂ, MeromorphicOn.divisor riemannZeta₁ (closedBall c r) u =
      if u ∈ zetaZerosInClosedBall c r then (zetaZeroOrder u : ℤ) else 0 := by
    intro u
    by_cases hu : u ∈ closedBall c r
    · rw [han.meromorphicOn.divisor_apply hu, (han u hu).meromorphicOrderAt_eq]
      have hord :
          ((analyticOrderAt riemannZeta₁ u).map (↑)).untop₀ = (zetaZeroOrder u : ℤ) := by
        rw [zetaZeroOrder, analyticOrderNatAt]
        have hcast := ENat.natCast_toNat (analyticOrderAt_riemannZeta₁_ne_top u)
        rw [← hcast]
        simp
      rw [hord]
      by_cases hz : riemannZeta₁ u = 0
      · have hmem : u ∈ zetaZerosInClosedBall c r := mem_zetaZerosInClosedBall.mpr ⟨hu, hz⟩
        simp only [hmem, ↓reduceIte]
      · have hmem : u ∉ zetaZerosInClosedBall c r :=
          fun h ↦ hz (mem_zetaZerosInClosedBall.mp h).2
        simp only [hmem, ↓reduceIte]
        have h0 : zetaZeroOrder u = 0 := zetaZeroOrder_eq_zero_iff.mpr hz
        simp [h0]
    · have hmem : u ∉ zetaZerosInClosedBall c r :=
        fun h ↦ hu (mem_zetaZerosInClosedBall.mp h).1
      simp only [hmem, ↓reduceIte]
      exact Function.locallyFinsuppWithin.apply_eq_zero_of_notMem _ hu
  have hfinsum : ∑ᶠ u, MeromorphicOn.divisor riemannZeta₁ (closedBall c r) u =
      ∑ ρ ∈ zetaZerosInClosedBall c r, (zetaZeroOrder ρ : ℤ) := by
    simp_rw [hdiv_eq]
    rw [finsum_eq_sum_of_support_subset _ (s := zetaZerosInClosedBall c r) (fun u hu ↦ by
      rw [Function.mem_support] at hu
      by_contra h
      exact hu (by simp [Finset.mem_coe.not.mp h]))]
    refine Finset.sum_congr rfl fun u hu ↦ by simp only [hu, ↓reduceIte]
  rw [hfinsum]
  push_cast
  rfl

/-- **Jensen zero-count bound in a ball of radius `4` around `2 + i t`**: the total multiplicity
of zeros of `riemannZeta₁` in `closedBall (2 + t * I) 4` is `O(log (|t| + 2))`. -/
theorem exists_sum_zetaZeroOrder_closedBall_le :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ,
      ((∑ ρ ∈ zetaZerosInClosedBall ((2 : ℂ) + (t : ℂ) * I) 4,
          zetaZeroOrder ρ : ℕ) : ℝ) ≤
        C * Real.log (|t| + 2) := by
  obtain ⟨C₁, A₁, hC₁, hA₁, hbd⟩ := exists_norm_riemannZeta₁_le_on_strip (-3) 7
  have hlog54 : 0 < Real.log ((5 : ℝ) / 4) := Real.log_pos (by norm_num)
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  set K : ℝ := (|Real.log (4 * max 1 C₁)| + A₁ * Real.log 4 + 1) / Real.log 2 + A₁
  refine ⟨(K + 1) / Real.log ((5 : ℝ) / 4), by positivity, fun t ↦ ?_⟩
  set c : ℂ := (2 : ℂ) + (t : ℂ) * I
  have han : AnalyticOnNhd ℂ riemannZeta₁ (closedBall c 5) :=
    fun z _ ↦ analyticAt_riemannZeta₁ z
  set M : ℝ := max 1 C₁ * (7 + |t|) ^ A₁
  have hM1 : 1 ≤ M := by
    have h1 : 1 ≤ max 1 C₁ := le_max_left _ _
    have h2 : 1 ≤ (7 + |t|) ^ A₁ := Real.one_le_rpow (by linarith [abs_nonneg t]) hA₁
    nlinarith
  have hMbd : ∀ z ∈ sphere c 5, ‖riemannZeta₁ z‖ ≤ M := by
    intro z hz
    have hdist : ‖z - c‖ = 5 := by simpa only [mem_sphere, dist_eq_norm] using hz
    have hre_diff : |z.re - 2| ≤ 5 := by
      have h := Complex.abs_re_le_norm (z - c)
      simpa only [c, sub_re, add_re, re_ofNat, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im,
        mul_one, sub_self, add_zero, hdist] using h
    have him_diff : |z.im - t| ≤ 5 := by
      have h := Complex.abs_im_le_norm (z - c)
      simpa only [c, sub_im, add_im, im_ofNat, ofReal_im, mul_im, I_re, mul_zero, ofReal_re, I_im,
        mul_one, zero_add, add_zero, hdist] using h
    have hzre_lo : (-3 : ℝ) ≤ z.re := by linarith [(abs_le.mp hre_diff).1]
    have hzre_hi : z.re ≤ 7 := by linarith [(abs_le.mp hre_diff).2]
    have hzim : |z.im| ≤ |t| + 5 := by
      have := abs_sub_abs_le_abs_sub z.im t
      linarith
    have h1 := hbd z hzre_lo hzre_hi
    calc ‖riemannZeta₁ z‖ ≤ C₁ * (2 + |z.im|) ^ A₁ := h1
      _ ≤ max 1 C₁ * (7 + |t|) ^ A₁ :=
            mul_le_mul (le_max_right _ _)
              (Real.rpow_le_rpow (by positivity) (by linarith) hA₁)
              (by positivity) (by positivity)
  have hc_ge : (1 / 4 : ℝ) ≤ ‖riemannZeta₁ c‖ :=
    one_fourth_le_norm_riemannZeta₁_two_add t
  have hc_ne : riemannZeta₁ c ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hc_ge; norm_num at hc_ge
  have han' : AnalyticOnNhd ℂ riemannZeta₁ (closedBall c |(5 : ℝ)|) := by
    simpa only [abs_of_pos (by norm_num : (0 : ℝ) < 5)] using han
  have hMbd' : ∀ z ∈ sphere c |(5 : ℝ)|, ‖riemannZeta₁ z‖ ≤ M := by
    simpa only [abs_of_pos (by norm_num : (0 : ℝ) < 5)] using hMbd
  have hjen := han'.sum_divisor_le (r := 4) (R := 5) (M := M)
    (by norm_num) (by norm_num) hM1 hc_ne hMbd'
  rw [abs_of_pos (by norm_num : (0 : ℝ) < 4),
    ← sum_zetaZeroOrder_closedBall_eq_finsum_divisor c 4] at hjen
  have hMdiv : M / ‖riemannZeta₁ c‖ ≤ 4 * max 1 C₁ * (4 * (|t| + 2)) ^ A₁ := by
    have h7 : 7 + |t| ≤ 4 * (|t| + 2) := by linarith [abs_nonneg t]
    calc M / ‖riemannZeta₁ c‖ ≤ M / (1 / 4) := by
            gcongr
      _ = 4 * max 1 C₁ * (7 + |t|) ^ A₁ := by dsimp only [M]; ring
      _ ≤ 4 * max 1 C₁ * (4 * (|t| + 2)) ^ A₁ := by gcongr
  have hlog_bound : Real.log (M / ‖riemannZeta₁ c‖) ≤ (K + 1) * Real.log (|t| + 2) := by
    have hlog_le := Real.log_le_log (div_pos (by linarith) (by linarith)) hMdiv
    have hpos1 : (0 : ℝ) < 4 * max 1 C₁ := by positivity
    have hpos2 : (0 : ℝ) < 4 * (|t| + 2) := by positivity
    have hlog4t : Real.log (4 * (|t| + 2)) = Real.log 4 + Real.log (|t| + 2) :=
      Real.log_mul (by norm_num) (by positivity)
    rw [Real.log_mul hpos1.ne' (Real.rpow_pos_of_pos hpos2 _).ne',
      Real.log_rpow hpos2, hlog4t] at hlog_le
    have hlogt2 : Real.log 2 ≤ Real.log (|t| + 2) :=
      Real.log_le_log (by norm_num) (by linarith [abs_nonneg t])
    have h1 : Real.log (4 * max 1 C₁) + A₁ * Real.log 4 ≤
        (|Real.log (4 * max 1 C₁)| + A₁ * Real.log 4 + 1) / Real.log 2 *
          Real.log (|t| + 2) := by
      have hratio : (1 : ℝ) ≤ Real.log (|t| + 2) / Real.log 2 :=
        (one_le_div hlog2).mpr hlogt2
      have hnn : 0 ≤ |Real.log (4 * max 1 C₁)| + A₁ * Real.log 4 + 1 := by
        have : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
        positivity
      have hmul : (|Real.log (4 * max 1 C₁)| + A₁ * Real.log 4 + 1) * 1 ≤
          (|Real.log (4 * max 1 C₁)| + A₁ * Real.log 4 + 1) *
            (Real.log (|t| + 2) / Real.log 2) :=
        mul_le_mul_of_nonneg_left hratio hnn
      have hle_abs : Real.log (4 * max 1 C₁) ≤ |Real.log (4 * max 1 C₁)| := le_abs_self _
      have hmul' : (|Real.log (4 * max 1 C₁)| + A₁ * Real.log 4 + 1) / Real.log 2 *
          Real.log (|t| + 2) = (|Real.log (4 * max 1 C₁)| + A₁ * Real.log 4 + 1) *
          (Real.log (|t| + 2) / Real.log 2) := by ring
      linarith
    have hlog_nn : 0 ≤ Real.log (|t| + 2) := Real.log_nonneg (by linarith [abs_nonneg t])
    calc Real.log (M / ‖riemannZeta₁ c‖)
        ≤ Real.log (4 * max 1 C₁) + A₁ * (Real.log 4 + Real.log (|t| + 2)) := hlog_le
      _ = (Real.log (4 * max 1 C₁) + A₁ * Real.log 4) + A₁ * Real.log (|t| + 2) := by ring
      _ ≤ (|Real.log (4 * max 1 C₁)| + A₁ * Real.log 4 + 1) / Real.log 2 *
            Real.log (|t| + 2) +
            A₁ * Real.log (|t| + 2) + Real.log (|t| + 2) := by linarith
      _ = (K + 1) * Real.log (|t| + 2) := by dsimp only [K]; ring
  calc ((∑ ρ ∈ zetaZerosInClosedBall c 4, zetaZeroOrder ρ : ℕ) : ℝ)
      ≤ Real.log (M / ‖riemannZeta₁ c‖) / Real.log ((5 : ℝ) / 4) := hjen
    _ ≤ ((K + 1) * Real.log (|t| + 2)) / Real.log ((5 : ℝ) / 4) := by gcongr
    _ = (K + 1) / Real.log ((5 : ℝ) / 4) * Real.log (|t| + 2) := by ring

/-- **Unit-strip zero count**: the total multiplicity of zeros of `riemannZeta` in `[0, 1]` with
`T < |Im ρ| ≤ T + 1` is `O(log (T + 2))` for `T ≥ 0`. -/
theorem exists_zetaZeroCount_unit_strip_le :
    ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 0 ≤ T →
      ((zetaZeroCount 0 (T + 1) - zetaZeroCount 0 T : ℕ) : ℝ) ≤ C * Real.log (T + 2) := by
  obtain ⟨C₀, hC₀, hball⟩ := exists_sum_zetaZeroOrder_closedBall_le
  refine ⟨2 * C₀, by positivity, fun T hT ↦ ?_⟩
  have hsub : zetaZerosInBox 0 T ⊆ zetaZerosInBox 0 (T + 1) := by
    intro ρ hρ
    obtain ⟨hζ, hlo, hhi, him⟩ := mem_zetaZerosInBox.mp hρ
    exact mem_zetaZerosInBox.mpr ⟨hζ, hlo, hhi, by linarith⟩
  have hdiff : zetaZeroCount 0 (T + 1) - zetaZeroCount 0 T =
      ∑ ρ ∈ zetaZerosInBox 0 (T + 1) \ zetaZerosInBox 0 T, zetaZeroOrder ρ := by
    dsimp only [zetaZeroCount]
    have hadd := Finset.sum_sdiff (f := zetaZeroOrder) hsub
    omega
  rw [hdiff]
  set Spos := zetaZerosInClosedBall ((2 : ℂ) + (T : ℂ) * I) 4
  set Sneg := zetaZerosInClosedBall ((2 : ℂ) + ((-T : ℝ) : ℂ) * I) 4
  have hcov : zetaZerosInBox 0 (T + 1) \ zetaZerosInBox 0 T ⊆ Spos ∪ Sneg := by
    intro ρ hρ
    rw [Finset.mem_sdiff] at hρ
    obtain ⟨hζ, hlo, hhi, him1⟩ := mem_zetaZerosInBox.mp hρ.1
    have hnot : T < |ρ.im| := by
      by_contra h
      push Not at h
      exact hρ.2 (mem_zetaZerosInBox.mpr ⟨hζ, hlo, hhi, h⟩)
    have hρ1 : ρ ≠ 1 := fun h ↦ riemannZeta_ne_zero_of_one_le_re (by rw [h, one_re]) hζ
    have hζ₁ : riemannZeta₁ ρ = 0 := (riemannZeta₁_eq_zero_iff hρ1).mpr hζ
    rw [Finset.mem_union, mem_zetaZerosInClosedBall, mem_zetaZerosInClosedBall]
    rcases le_or_gt 0 ρ.im with him_nn | him_neg
    · left
      refine ⟨?_, hζ₁⟩
      rw [mem_closedBall, dist_eq_norm]
      have hre : |(ρ - ((2 : ℂ) + (T : ℂ) * I)).re| ≤ 2 := by
        simp only [sub_re, add_re, re_ofNat, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im,
          mul_one, sub_self, add_zero]
        rw [abs_le]; constructor <;> linarith
      have him : |(ρ - ((2 : ℂ) + (T : ℂ) * I)).im| ≤ 1 := by
        simp only [sub_im, add_im, im_ofNat, ofReal_im, mul_im, I_re, mul_zero, ofReal_re, I_im,
          mul_one, zero_add, add_zero]
        rw [abs_of_nonneg him_nn] at him1 hnot
        rw [abs_le]; constructor <;> linarith
      exact (Complex.norm_le_abs_re_add_abs_im _).trans (by linarith)
    · right
      refine ⟨?_, hζ₁⟩
      rw [mem_closedBall, dist_eq_norm]
      have hre : |(ρ - ((2 : ℂ) + ((-T : ℝ) : ℂ) * I)).re| ≤ 2 := by
        simp only [sub_re, add_re, re_ofNat, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im,
          mul_one, sub_self, add_zero]
        rw [abs_le]; constructor <;> linarith
      have him : |(ρ - ((2 : ℂ) + ((-T : ℝ) : ℂ) * I)).im| ≤ 1 := by
        simp only [sub_im, add_im, im_ofNat, ofReal_im, mul_im, I_re, mul_zero, ofReal_re, I_im,
          mul_one, zero_add, add_zero]
        rw [abs_of_neg him_neg] at him1 hnot
        rw [abs_le]; constructor <;> linarith
      exact (Complex.norm_le_abs_re_add_abs_im _).trans (by linarith)
  have hsum_union : (∑ ρ ∈ Spos ∪ Sneg, zetaZeroOrder ρ) ≤
      (∑ ρ ∈ Spos, zetaZeroOrder ρ) + (∑ ρ ∈ Sneg, zetaZeroOrder ρ) := by
    have h := Finset.sum_union_inter (s₁ := Spos) (s₂ := Sneg) (f := zetaZeroOrder)
    omega
  have hsum_le : (∑ ρ ∈ zetaZerosInBox 0 (T + 1) \ zetaZerosInBox 0 T, zetaZeroOrder ρ) ≤
      (∑ ρ ∈ Spos, zetaZeroOrder ρ) + (∑ ρ ∈ Sneg, zetaZeroOrder ρ) :=
    (Finset.sum_le_sum_of_subset hcov).trans hsum_union
  have h1 := hball T
  have h2 := hball (-T)
  rw [abs_neg] at h2
  rw [abs_of_nonneg hT] at h1 h2
  have hcast :
      ((∑ ρ ∈ zetaZerosInBox 0 (T + 1) \ zetaZerosInBox 0 T, zetaZeroOrder ρ : ℕ) : ℝ) ≤
      ((∑ ρ ∈ Spos, zetaZeroOrder ρ : ℕ) : ℝ) +
        ((∑ ρ ∈ Sneg, zetaZeroOrder ρ : ℕ) : ℝ) := by
    exact_mod_cast hsum_le
  linarith

/-! ### Section 3: Local partial fraction for `logDeriv riemannZeta` -/

/-- Logarithmic derivative of a finite polynomial product `∏ ρ ∈ S, (z - ρ) ^ m ρ`. -/
private lemma logDeriv_prod_sub_pow {S : Finset ℂ} (m : ℂ → ℕ) {z : ℂ}
    (hz : ∀ ρ ∈ S, z ≠ ρ) :
    logDeriv (fun w : ℂ ↦ ∏ ρ ∈ S, (w - ρ) ^ m ρ) z =
      ∑ ρ ∈ S, (m ρ : ℂ) / (z - ρ) := by
  induction S using Finset.cons_induction with
  | empty => simp [logDeriv_apply]
  | cons a s has ih =>
    have hza : z ≠ a := hz a (Finset.mem_cons_self a s)
    have hzs : ∀ ρ ∈ s, z ≠ ρ := fun ρ hρ ↦ hz ρ (Finset.mem_cons_of_mem hρ)
    have hfa : (z - a) ^ m a ≠ 0 := pow_ne_zero _ (sub_ne_zero.mpr hza)
    have hfs : (∏ ρ ∈ s, (z - ρ) ^ m ρ) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun ρ hρ ↦ pow_ne_zero _ (sub_ne_zero.mpr (hzs ρ hρ))
    have hda : DifferentiableAt ℂ (fun w : ℂ ↦ (w - a) ^ m a) z := by fun_prop
    have hds : DifferentiableAt ℂ (fun w : ℂ ↦ ∏ ρ ∈ s, (w - ρ) ^ m ρ) z :=
      DifferentiableAt.fun_finsetProd fun ρ _ ↦ by fun_prop
    have hfn : (fun w : ℂ ↦ ∏ ρ ∈ Finset.cons a s has, (w - ρ) ^ m ρ) =
        (fun w : ℂ ↦ (w - a) ^ m a) * (fun w : ℂ ↦ ∏ ρ ∈ s, (w - ρ) ^ m ρ) := by
      ext w
      simp only [Finset.prod_cons, Pi.mul_apply]
    rw [hfn, logDeriv_mul z hfa hfs hda hds, ih hzs, Finset.sum_cons]
    congr 1
    rw [logDeriv_apply]
    have hderiv : deriv (fun w : ℂ ↦ (w - a) ^ m a) z = (m a : ℂ) * (z - a) ^ (m a - 1) := by
      simp
    rw [hderiv]
    rcases Nat.eq_zero_or_pos (m a) with hm0 | hmpos
    · simp [hm0]
    · have hsub : z - a ≠ 0 := sub_ne_zero.mpr hza
      have hpow : (z - a) ^ m a = (z - a) ^ (m a - 1) * (z - a) := by
        rw [← pow_succ, Nat.sub_add_cancel hmpos]
      rw [hpow]
      field_simp [hsub, pow_ne_zero _ hsub]

/-- Meromorphic order of `∏ ρ ∈ S, (w - ρ) ^ m ρ` at any point `z : ℂ`. -/
private lemma meromorphicOrderAt_prod_sub_pow (S : Finset ℂ) (m : ℂ → ℕ) (z : ℂ) :
    meromorphicOrderAt (fun w : ℂ ↦ ∏ ρ ∈ S, (w - ρ) ^ m ρ) z =
      if z ∈ S then ((m z : ℤ) : WithTop ℤ) else 0 := by
  induction S using Finset.cons_induction with
  | empty =>
    simp only [Finset.prod_empty, Finset.notMem_empty, ↓reduceIte]
    rw [(analyticAt_const (v := (1 : ℂ))).meromorphicOrderAt_eq,
      (analyticAt_const (v := (1 : ℂ))).analyticOrderAt_eq_zero.mpr one_ne_zero]
    rfl
  | cons a s has ih =>
    have hfn : (fun w : ℂ ↦ ∏ ρ ∈ Finset.cons a s has, (w - ρ) ^ m ρ) =
        (fun w : ℂ ↦ (w - a) ^ m a) * (fun w : ℂ ↦ ∏ ρ ∈ s, (w - ρ) ^ m ρ) := by
      ext w
      simp only [Finset.prod_cons, Pi.mul_apply]
    have hm1 : MeromorphicAt (fun w : ℂ ↦ (w - a) ^ m a) z :=
      ((analyticAt_id.sub analyticAt_const).pow (m a)).meromorphicAt
    have hm2 : MeromorphicAt (fun w : ℂ ↦ ∏ ρ ∈ s, (w - ρ) ^ m ρ) z := by
      have hdiff : Differentiable ℂ (fun w : ℂ ↦ ∏ ρ ∈ s, (w - ρ) ^ m ρ) :=
        Differentiable.fun_finsetProd fun ρ _ ↦ (differentiable_id.sub_const ρ).pow (m ρ)
      exact (hdiff.analyticAt z).meromorphicAt
    rw [hfn, meromorphicOrderAt_mul hm1 hm2, ih]
    have hpow_ord : meromorphicOrderAt (fun w : ℂ ↦ (w - a) ^ m a) z =
        if z = a then ((m a : ℤ) : WithTop ℤ) else 0 := by
      have hsub_an : AnalyticAt ℂ (fun w : ℂ ↦ w - a) z := analyticAt_id.sub analyticAt_const
      change meromorphicOrderAt ((fun w : ℂ ↦ w - a) ^ m a) z = _
      rw [meromorphicOrderAt_pow hsub_an.meromorphicAt]
      by_cases hza : z = a
      · subst hza
        simp [meromorphicOrderAt_id_sub_const]
      · simp only [hza, ↓reduceIte]
        have hnz : z - a ≠ 0 := sub_ne_zero.mpr hza
        have h0 : meromorphicOrderAt (fun w : ℂ ↦ w - a) z = 0 := by
          rw [hsub_an.meromorphicOrderAt_eq, hsub_an.analyticOrderAt_eq_zero.mpr hnz]
          rfl
        simp [h0]
    rw [hpow_ord]
    by_cases hza : z = a
    · subst hza
      simp [has]
    · simp only [Finset.mem_cons, hza, false_or, ↓reduceIte, zero_add]

/-- **Local partial-fraction expansion of `logDeriv riemannZeta`**: on `closedBall (2 + t * I) 3`,
subtracting the pole `-(s - 1)⁻¹` and the zeros in `closedBall (2 + t * I) 4` leaves a remainder
of size `O(log (|t| + 2))`. -/
theorem exists_norm_logDeriv_riemannZeta_sub_sum_le :
    ∃ C : ℝ, 0 < C ∧ ∀ (t : ℝ) (s : ℂ),
      s ∈ closedBall ((2 : ℂ) + (t : ℂ) * I) 3 → s ≠ 1 → riemannZeta s ≠ 0 →
      ‖logDeriv riemannZeta s + (s - 1)⁻¹ -
        ∑ ρ ∈ zetaZerosInClosedBall ((2 : ℂ) + (t : ℂ) * I) 4,
          (zetaZeroOrder ρ : ℂ) / (s - ρ)‖ ≤ C * Real.log (|t| + 2) := by
  obtain ⟨C₁, A₁, hC₁, hA₁, hstrip⟩ := exists_norm_riemannZeta₁_le_on_strip (-3) 7
  obtain ⟨C₂, hC₂, hcount⟩ := exists_sum_zetaZeroOrder_closedBall_le
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  set K₀ : ℝ := (|Real.log (4 * max 1 C₁)| + A₁ * Real.log 4 + 1) / Real.log 2 +
      A₁ + C₂ * Real.log 4 + 1
  refine ⟨28 * K₀, by positivity, fun t s hs hs1 hζs ↦ ?_⟩
  set c : ℂ := (2 : ℂ) + (t : ℂ) * I
  set S : Finset ℂ := zetaZerosInClosedBall c 4
  set P : ℂ → ℂ := fun z ↦ ∏ ρ ∈ S, (z - ρ) ^ zetaZeroOrder ρ
  have hP_diff : Differentiable ℂ P :=
    Differentiable.fun_finsetProd fun ρ _ ↦ (differentiable_id.sub_const ρ).pow _
  -- Define entire quotient `q = riemannZeta₁ / P` in meromorphic normal form on `univ`.
  set q : ℂ → ℂ := toMeromorphicNFOn (fun z ↦ riemannZeta₁ z / P z) univ
  have hqm : MeromorphicOn (fun z ↦ riemannZeta₁ z / P z) univ :=
    fun z _ ↦ (analyticAt_riemannZeta₁ z).meromorphicAt.div
      (hP_diff.analyticAt z).meromorphicAt
  have hqnf : MeromorphicNFOn q univ := meromorphicNFOn_toMeromorphicNFOn _ _
  have hqord : ∀ z : ℂ, meromorphicOrderAt q z =
      if z ∈ S then 0 else ((zetaZeroOrder z : ℤ) : WithTop ℤ) := by
    intro z
    dsimp only [q]
    rw [meromorphicOrderAt_toMeromorphicNFOn hqm (mem_univ z),
      fun_meromorphicOrderAt_div (analyticAt_riemannZeta₁ z).meromorphicAt
        (hP_diff.analyticAt z).meromorphicAt,
      meromorphicOrderAt_prod_sub_pow S zetaZeroOrder z,
      meromorphicOrderAt_riemannZeta₁_eq z]
    split_ifs with hzS
    · simp
    · simp
  have hq_an : ∀ z : ℂ, AnalyticAt ℂ q z := fun z ↦
    (hqnf (mem_univ z)).meromorphicOrderAt_nonneg_iff_analyticAt.mp (by
      rw [hqord z]; split_ifs <;> simp)
  have hq_diff : Differentiable ℂ q := fun z ↦ (hq_an z).differentiableAt
  -- Product identity `riemannZeta₁ z = P z * q z` everywhere on `ℂ`.
  have hP_ne_of_notMem : ∀ z : ℂ, z ∉ S → P z ≠ 0 := fun z hzS ↦
    Finset.prod_ne_zero_iff.mpr fun ρ hρ ↦
      pow_ne_zero _ (sub_ne_zero.mpr fun h ↦ hzS (h ▸ hρ))
  have hprod : ∀ z : ℂ, riemannZeta₁ z = P z * q z := by
    intro z
    have hge : riemannZeta₁ =ᶠ[𝓝[≠] z] fun w ↦ P w * q w := by
      have hPne : ∀ᶠ w in 𝓝[≠] z, P w ≠ 0 := by
        have hnot : ∀ᶠ w in 𝓝[≠] z, w ∉ (S : Set ℂ) := by
          have : ((S : Set ℂ) \ {z})ᶜ ∈ 𝓝[≠] z := by
            refine nhdsWithin_le_nhds ?_
            exact (S.finite_toSet.subset Set.sdiff_subset).isClosed.isOpen_compl.mem_nhds (by simp)
          filter_upwards [this, self_mem_nhdsWithin] with w hw hne hwS
          exact hw ⟨hwS, hne⟩
        filter_upwards [hnot] with w hw using hP_ne_of_notMem w hw
      filter_upwards [hqm.toMeromorphicNFOn_eq_self_on_nhdsNE (mem_univ z), hPne]
        with w hqw hPw
      have hqw' : q w = riemannZeta₁ w / P w := hqw
      rw [hqw', mul_div_cancel₀ _ hPw]
    exact (((analyticAt_riemannZeta₁ z).continuousAt.eventuallyEq_nhds_iff_eventuallyEq_nhdsNE
      ((hP_diff.analyticAt z).mul (hq_an z)).continuousAt).mp hge).eq_of_nhds
  -- `q` has NO zeros on `ball c 4` (in fact on `closedBall c 4`).
  have hq_ne : ∀ z ∈ closedBall c 4, q z ≠ 0 := by
    intro z hz
    refine (hqnf (mem_univ z)).meromorphicOrderAt_eq_zero_iff.mp ?_
    rw [hqord z]
    by_cases hzS : z ∈ S
    · simp [hzS]
    · simp only [hzS, ↓reduceIte]
      have hnz : riemannZeta₁ z ≠ 0 :=
        fun h0 ↦ hzS (mem_zetaZerosInClosedBall.mpr ⟨hz, h0⟩)
      have h0 : zetaZeroOrder z = 0 := zetaZeroOrder_eq_zero_iff.mpr hnz
      simp [h0]
  -- Bound `‖q z‖ ≤ M` on `sphere c 5`, hence on `closedBall c 5` by Maximum Modulus.
  set M : ℝ := max 1 C₁ * (7 + |t|) ^ A₁
  have hM_pos : 0 < M := by positivity
  have hq_sphere : ∀ z ∈ sphere c 5, ‖q z‖ ≤ M := by
    intro z hz
    have hdist : ‖z - c‖ = 5 := by simpa only [mem_sphere, dist_eq_norm] using hz
    have hP_ge1 : (1 : ℝ) ≤ ‖P z‖ := by
      rw [norm_prod]
      have h1 : (1 : ℝ) = ∏ _ ∈ S, (1 : ℝ) := by simp
      rw [h1]
      refine Finset.prod_le_prod₀ (fun _ _ ↦ zero_le_one) fun ρ hρ ↦ ?_
      rw [norm_pow]
      refine one_le_pow₀ ?_
      have hρdist : ‖ρ - c‖ ≤ 4 := by
        simpa only [mem_closedBall, dist_eq_norm] using (mem_zetaZerosInClosedBall.mp hρ).1
      have htri : ‖z - c‖ ≤ ‖z - ρ‖ + ‖ρ - c‖ := by
        simpa only [sub_add_sub_cancel] using norm_add_le (z - ρ) (ρ - c)
      linarith
    have hPz_ne : P z ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hP_ge1; linarith
    have hq_eq : ‖q z‖ = ‖riemannZeta₁ z‖ / ‖P z‖ := by
      have := congrArg norm (hprod z)
      rw [norm_mul] at this
      rw [eq_div_iff (norm_pos_iff.mpr hPz_ne).ne', mul_comm, ← this]
    rw [hq_eq]
    refine (div_le_self (norm_nonneg _) hP_ge1).trans ?_
    have hre_diff : |z.re - 2| ≤ 5 := by
      have h := Complex.abs_re_le_norm (z - c)
      simpa only [c, sub_re, add_re, re_ofNat, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im,
        mul_one, sub_self, add_zero, hdist] using h
    have him_diff : |z.im - t| ≤ 5 := by
      have h := Complex.abs_im_le_norm (z - c)
      simpa only [c, sub_im, add_im, im_ofNat, ofReal_im, mul_im, I_re, mul_zero, ofReal_re, I_im,
        mul_one, zero_add, add_zero, hdist] using h
    have hzim : |z.im| ≤ |t| + 5 := by linarith [abs_sub_abs_le_abs_sub z.im t]
    calc ‖riemannZeta₁ z‖ ≤ C₁ * (2 + |z.im|) ^ A₁ :=
            hstrip z (by linarith [(abs_le.mp hre_diff).1]) (by linarith [(abs_le.mp hre_diff).2])
      _ ≤ max 1 C₁ * (7 + |t|) ^ A₁ :=
            mul_le_mul (le_max_right _ _)
              (Real.rpow_le_rpow (by positivity) (by linarith) hA₁)
              (by positivity) (by positivity)
  have hq_ball5 : ∀ z ∈ closedBall c 5, ‖q z‖ ≤ M := fun z hz ↦
    Complex.norm_le_of_forall_mem_frontier_norm_le Metric.isBounded_ball hq_diff.diffContOnCl
      (fun w hw ↦ hq_sphere w (Metric.frontier_ball_subset_sphere hw))
      (by rwa [closure_ball c (by norm_num : (5 : ℝ) ≠ 0)])
  -- Obtain holomorphic logarithm `L` of `q` on `ball c 4`.
  have hsc : IsSimplyConnected (ball c 4) := by
    have : ContractibleSpace (ball c 4) := Metric.contractibleSpace_ball (by norm_num)
    exact SimplyConnectedSpace.ofContractible _
  obtain ⟨L, hLd, hLeq⟩ := TauCeti.exists_differentiableOn_eqOn_exp_comp hsc isOpen_ball
    hq_diff.differentiableOn (by
      rintro ⟨z, hz, hz0⟩
      exact hq_ne z (ball_subset_closedBall hz) hz0)
  -- Normalize `L₀(w) = L(c + w) - L(c)` on `ball 0 4`.
  set L₀ : ℂ → ℂ := fun w ↦ L (c + w) - L c
  have hL₀_diff : DifferentiableOn ℂ L₀ (ball 0 4) := by
    intro w hw
    have hcw : c + w ∈ ball c 4 := by
      simpa only [mem_ball, dist_eq_norm, add_sub_cancel_left, sub_zero] using hw
    have hcomp : DifferentiableAt ℂ (fun u ↦ L (c + u)) w :=
      ((hLd (c + w) hcw).differentiableAt (isOpen_ball.mem_nhds hcw)).comp w
        (differentiableAt_id.const_add c)
    exact (hcomp.sub_const (L c)).differentiableWithinAt
  have hL₀_zero : L₀ 0 = 0 := by simp [L₀]
  -- Upper bound on `Re (L₀ w)` on `ball 0 4`.
  set N_S : ℕ := ∑ ρ ∈ S, zetaZeroOrder ρ
  have hPc_le : ‖P c‖ ≤ (4 : ℝ) ^ N_S := by
    rw [norm_prod]
    calc ∏ ρ ∈ S, ‖(c - ρ) ^ zetaZeroOrder ρ‖
        = ∏ ρ ∈ S, ‖c - ρ‖ ^ zetaZeroOrder ρ := by
          refine Finset.prod_congr rfl fun ρ _ ↦ norm_pow _ _
      _ ≤ ∏ ρ ∈ S, (4 : ℝ) ^ zetaZeroOrder ρ := by
          refine Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun ρ hρ ↦ ?_
          have hρd : ‖c - ρ‖ ≤ 4 := by
            rw [norm_sub_rev]
            simpa only [mem_closedBall, dist_eq_norm] using (mem_zetaZerosInClosedBall.mp hρ).1
          gcongr
      _ = (4 : ℝ) ^ N_S := by rw [← Finset.prod_pow_eq_pow_sum]
  have hqc_ge : (1 / 4 : ℝ) * (4 : ℝ) ^ (-(N_S : ℝ)) ≤ ‖q c‖ := by
    have hζc := one_fourth_le_norm_riemannZeta₁_two_add t
    have hprod_c := congrArg norm (hprod c)
    rw [norm_mul] at hprod_c
    have h4pos : (0 : ℝ) < (4 : ℝ) ^ N_S := by positivity
    rw [Real.rpow_neg (by norm_num), Real.rpow_natCast]
    have h1 : (1 / 4 : ℝ) ≤ (4 : ℝ) ^ N_S * ‖q c‖ := by
      calc (1 / 4 : ℝ) ≤ ‖riemannZeta₁ c‖ := hζc
        _ = ‖P c‖ * ‖q c‖ := hprod_c
        _ ≤ (4 : ℝ) ^ N_S * ‖q c‖ := by gcongr
    calc (1 / 4 : ℝ) * ((4 : ℝ) ^ N_S)⁻¹ = (1 / 4 : ℝ) / (4 : ℝ) ^ N_S := by ring
      _ ≤ ‖q c‖ := (div_le_iff₀ h4pos).mpr (by linarith)
  set B_re : ℝ := K₀ * Real.log (|t| + 2)
  have hB_pos : 0 < B_re := mul_pos (by positivity) (Real.log_pos (by linarith [abs_nonneg t]))
  have hL₀_re : Set.MapsTo L₀ (ball 0 4) {z | z.re ≤ B_re} := by
    intro w hw
    have hcw : c + w ∈ ball c 4 := by
      simpa only [mem_ball, dist_eq_norm, add_sub_cancel_left, sub_zero] using hw
    have hcw5 : c + w ∈ closedBall c 5 := by
      have : dist (c + w) c < 4 := mem_ball.mp hcw
      exact mem_closedBall.mpr (by linarith)
    have hce : c ∈ ball c 4 := mem_ball_self (by norm_num)
    have hexp : Complex.exp (L₀ w) = q (c + w) / q c := by
      simp only [L₀, Complex.exp_sub]
      rw [show Complex.exp (L (c + w)) = q (c + w) from hLeq hcw,
        show Complex.exp (L c) = q c from hLeq hce]
    have hnorm_exp : Real.exp (L₀ w).re = ‖q (c + w)‖ / ‖q c‖ := by
      rw [← Complex.norm_exp, hexp, norm_div]
    have hqc_pos : 0 < ‖q c‖ := norm_pos_iff.mpr (hq_ne c (mem_closedBall_self (by norm_num)))
    have hqcw_pos : 0 < ‖q (c + w)‖ :=
      norm_pos_iff.mpr (hq_ne (c + w) (ball_subset_closedBall hcw))
    have hratio :
        ‖q (c + w)‖ / ‖q c‖ ≤ 4 * max 1 C₁ * (4 * (|t| + 2)) ^ A₁ * (4 : ℝ) ^ N_S := by
      have h1 := hq_ball5 (c + w) hcw5
      have h7 : 7 + |t| ≤ 4 * (|t| + 2) := by linarith [abs_nonneg t]
      have h4pos : (0 : ℝ) < (1 / 4 : ℝ) * (4 : ℝ) ^ (-(N_S : ℝ)) := by positivity
      calc ‖q (c + w)‖ / ‖q c‖ ≤ M / ((1 / 4 : ℝ) * (4 : ℝ) ^ (-(N_S : ℝ))) :=
              div_le_div₀ hM_pos.le h1 h4pos hqc_ge
        _ = 4 * max 1 C₁ * (7 + |t|) ^ A₁ * (4 : ℝ) ^ N_S := by
              rw [Real.rpow_neg (by norm_num), Real.rpow_natCast]; dsimp only [M]; field_simp
        _ ≤ 4 * max 1 C₁ * (4 * (|t| + 2)) ^ A₁ * (4 : ℝ) ^ N_S := by gcongr
    rw [Set.mem_ofPred_eq, ← Real.log_exp (L₀ w).re, hnorm_exp]
    have hlog_le := Real.log_le_log (div_pos hqcw_pos hqc_pos) hratio
    have hp1 : (0 : ℝ) < 4 * max 1 C₁ := by positivity
    have hp2 : (0 : ℝ) < 4 * (|t| + 2) := by positivity
    have hlog4t : Real.log (4 * (|t| + 2)) = Real.log 4 + Real.log (|t| + 2) :=
      Real.log_mul (by norm_num) (by positivity)
    rw [Real.log_mul (by positivity) (by positivity),
      Real.log_mul hp1.ne' (Real.rpow_pos_of_pos hp2 _).ne',
      Real.log_rpow hp2, hlog4t, Real.log_pow] at hlog_le
    have hlogt2 : Real.log 2 ≤ Real.log (|t| + 2) :=
      Real.log_le_log (by norm_num) (by linarith [abs_nonneg t])
    have hlog_nn : 0 ≤ Real.log (|t| + 2) := Real.log_nonneg (by linarith [abs_nonneg t])
    have hN_bd : (N_S : ℝ) ≤ C₂ * Real.log (|t| + 2) := hcount t
    have hconst : Real.log (4 * max 1 C₁) + A₁ * Real.log 4 ≤
        (|Real.log (4 * max 1 C₁)| + A₁ * Real.log 4 + 1) / Real.log 2 *
          Real.log (|t| + 2) := by
      have hrat : (1 : ℝ) ≤ Real.log (|t| + 2) / Real.log 2 := (one_le_div hlog2).mpr hlogt2
      have hnn : 0 ≤ |Real.log (4 * max 1 C₁)| + A₁ * Real.log 4 + 1 := by
        have : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
        positivity
      have hmul := mul_le_mul_of_nonneg_left hrat hnn
      have hle_abs : Real.log (4 * max 1 C₁) ≤ |Real.log (4 * max 1 C₁)| := le_abs_self _
      have heq : (|Real.log (4 * max 1 C₁)| + A₁ * Real.log 4 + 1) / Real.log 2 *
          Real.log (|t| + 2) = (|Real.log (4 * max 1 C₁)| + A₁ * Real.log 4 + 1) *
          (Real.log (|t| + 2) / Real.log 2) := by ring
      linarith
    have hN_mul : (N_S : ℝ) * Real.log 4 ≤ C₂ * Real.log 4 * Real.log (|t| + 2) := by
      have h4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
      calc (N_S : ℝ) * Real.log 4 ≤ (C₂ * Real.log (|t| + 2)) * Real.log 4 := by gcongr
        _ = C₂ * Real.log 4 * Real.log (|t| + 2) := by ring
    calc Real.log (‖q (c + w)‖ / ‖q c‖)
        ≤ Real.log (4 * max 1 C₁) + A₁ * (Real.log 4 + Real.log (|t| + 2)) +
            (N_S : ℝ) * Real.log 4 := hlog_le
      _ = (Real.log (4 * max 1 C₁) + A₁ * Real.log 4) + A₁ * Real.log (|t| + 2) +
            (N_S : ℝ) * Real.log 4 := by ring
      _ ≤ (|Real.log (4 * max 1 C₁)| + A₁ * Real.log 4 + 1) / Real.log 2 *
            Real.log (|t| + 2) +
            A₁ * Real.log (|t| + 2) + C₂ * Real.log 4 * Real.log (|t| + 2) +
            Real.log (|t| + 2) := by linarith
      _ = B_re := by dsimp only [B_re, K₀]; ring
  -- Apply Borel–Carathéodory to `L₀` on `ball 0 4` to bound `‖L₀ w‖ ≤ 14 * B_re`.
  have hL₀_norm : ∀ w ∈ closedBall (0 : ℂ) (7 / 2), ‖L₀ w‖ ≤ 14 * B_re := by
    intro w hw
    have hwn : ‖w‖ ≤ 7 / 2 := by simpa only [mem_closedBall, dist_zero_right] using hw
    have hw4 : w ∈ ball (0 : ℂ) 4 := by rw [mem_ball, dist_zero_right]; linarith
    have hbc :=
      Complex.borelCaratheodory_zero hB_pos hL₀_diff hL₀_re (by norm_num) hw4 hL₀_zero
    have hden : (1 / 2 : ℝ) ≤ 4 - ‖w‖ := by linarith
    calc ‖L₀ w‖ ≤ 2 * B_re * ‖w‖ / (4 - ‖w‖) := hbc
      _ ≤ 2 * B_re * (7 / 2) / (1 / 2) :=
            div_le_div₀ (by positivity) (by gcongr) (by norm_num) hden
      _ = 14 * B_re := by ring
  -- Apply Cauchy derivative bound to `L₀` on `ball (s - c) (1/2) ⊆ closedBall 0 (7/2)`.
  have hsc_norm : ‖s - c‖ ≤ 3 := by simpa only [mem_closedBall, dist_eq_norm] using hs
  have hsub_cl : closedBall (s - c) (1 / 2) ⊆ ball (0 : ℂ) 4 := by
    intro w hw
    have h1 : ‖w - (s - c)‖ ≤ 1 / 2 := by simpa only [mem_closedBall, dist_eq_norm] using hw
    have h2 : ‖w‖ ≤ ‖w - (s - c)‖ + ‖s - c‖ := by
      simpa only [sub_add_cancel] using norm_add_le (w - (s - c)) (s - c)
    rw [mem_ball, dist_zero_right]; linarith
  have hsub_cl' : sphere (s - c) (1 / 2) ⊆ closedBall (0 : ℂ) (7 / 2) := by
    intro w hw
    have h1 : ‖w - (s - c)‖ = 1 / 2 := by simpa only [mem_sphere, dist_eq_norm] using hw
    have h2 : ‖w‖ ≤ ‖w - (s - c)‖ + ‖s - c‖ := by
      simpa only [sub_add_cancel] using norm_add_le (w - (s - c)) (s - c)
    rw [mem_closedBall, dist_zero_right]; linarith
  have hdiffcl : DiffContOnCl ℂ L₀ (ball (s - c) (1 / 2)) := by
    have hcl : closure (ball (s - c) (1 / 2)) ⊆ ball (0 : ℂ) 4 := by
      rw [closure_ball _ (by norm_num)]; exact hsub_cl
    exact ⟨hL₀_diff.mono (ball_subset_closedBall.trans hsub_cl),
      hL₀_diff.continuousOn.mono hcl⟩
  have hderiv_bd := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (c := s - c)
    (R := 1 / 2) (C := 14 * B_re) (by norm_num) hdiffcl
    (fun w hw ↦ hL₀_norm w (hsub_cl' hw))
  -- Identify `deriv L₀ (s - c)` with the local partial-fraction remainder.
  have hs_ball4 : s ∈ ball c 4 := by rw [mem_ball, dist_eq_norm]; linarith
  have hderiv_L₀ : deriv L₀ (s - c) = deriv L s := by
    have h1 : HasDerivAt L (deriv L s) s :=
      ((hLd s hs_ball4).differentiableAt (isOpen_ball.mem_nhds hs_ball4)).hasDerivAt
    have h1' : HasDerivAt L (deriv L (c + (s - c))) (c + (s - c)) := by
      simpa only [add_sub_cancel] using h1
    have h2 : HasDerivAt (fun w : ℂ ↦ c + w) 1 (s - c) :=
      (hasDerivAt_id (s - c)).const_add c
    have h3 : HasDerivAt L₀ (deriv L (c + (s - c)) * 1) (s - c) :=
      (h1'.comp (s - c) h2).sub_const (L c)
    rw [h3.deriv, add_sub_cancel, mul_one]
  have hderiv_L : deriv L s = logDeriv q s :=
    TauCeti.deriv_eq_logDeriv_of_eqOn_exp_comp isOpen_ball hLd hLeq hs_ball4
  have hζ₁_ne : riemannZeta₁ s ≠ 0 := (riemannZeta₁_eq_zero_iff hs1).not.mpr hζs
  have hs_notS : ∀ ρ ∈ S, s ≠ ρ := fun ρ hρ hEq ↦
    hζ₁_ne (hEq ▸ (mem_zetaZerosInClosedBall.mp hρ).2)
  have hPs_ne : P s ≠ 0 := hP_ne_of_notMem s fun h ↦ hs_notS s h rfl
  have hqs_ne : q s ≠ 0 := hq_ne s (ball_subset_closedBall hs_ball4)
  have hlog_prod : logDeriv riemannZeta₁ s = logDeriv P s + logDeriv q s := by
    have hfn : riemannZeta₁ = P * q := funext hprod
    rw [hfn, logDeriv_mul s hPs_ne hqs_ne (hP_diff s) (hq_diff s)]
  have hlog_ζ : logDeriv riemannZeta s + (s - 1)⁻¹ = logDeriv riemannZeta₁ s := by
    have hsub1 : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
    rw [logDeriv_apply, logDeriv_apply, deriv_riemannZeta_eq_neg_inv_sub_sq_mul_add hs1,
      riemannZeta_eq_inv_sub_mul hs1]
    field_simp [hsub1, hζ₁_ne]
    ring
  have hident : logDeriv riemannZeta s + (s - 1)⁻¹ -
      ∑ ρ ∈ S, (zetaZeroOrder ρ : ℂ) / (s - ρ) = deriv L₀ (s - c) := by
    rw [hlog_ζ, hlog_prod, logDeriv_prod_sub_pow zetaZeroOrder hs_notS,
      hderiv_L₀, hderiv_L]
    ring
  rw [hident]
  calc ‖deriv L₀ (s - c)‖ ≤ 14 * B_re / (1 / 2) := hderiv_bd
    _ = 28 * K₀ * Real.log (|t| + 2) := by dsimp only [B_re]; ring

/-- Bound on `logDeriv riemannZeta` along the vertical line `Re s = -1 / 2`:
`‖logDeriv riemannZeta (-1/2 + t * I)‖ ≤ C * log (|t| + 2)`. -/
theorem exists_norm_logDeriv_riemannZeta_neg_half_le :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ,
      ‖logDeriv riemannZeta ((-1 / 2 : ℂ) + (t : ℂ) * I)‖ ≤ C * Real.log (|t| + 2) := by
  obtain ⟨C₁, hC₁, hpf⟩ := exists_norm_logDeriv_riemannZeta_sub_sum_le
  obtain ⟨C₂, hC₂, hcnt⟩ := exists_sum_zetaZeroOrder_closedBall_le
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  refine ⟨C₁ + 2 * C₂ + 1 / Real.log 2, by positivity, fun t ↦ ?_⟩
  set s : ℂ := (-1 / 2 : ℂ) + (t : ℂ) * I
  set c : ℂ := (2 : ℂ) + (t : ℂ) * I
  have hs_ball : s ∈ closedBall c 3 := by
    rw [mem_closedBall, dist_eq_norm]
    have hsc : s - c = (-5 / 2 : ℂ) := by simp only [s, c]; ring
    rw [hsc]
    norm_num
  have hs_re : s.re = -1 / 2 := by simp [s]
  have hs1 : s ≠ 1 := fun h ↦ by
    have := congrArg Complex.re h; rw [hs_re, one_re] at this; norm_num at this
  have hζs : riemannZeta s ≠ 0 :=
    riemannZeta_ne_zero_of_neg_two_lt_re_le_zero (by linarith) (by linarith)
  have h1 := hpf t s hs_ball hs1 hζs
  have h2 : ‖(s - 1)⁻¹‖ ≤ 1 := by
    rw [norm_inv]
    refine inv_le_one_of_one_le₀ ?_
    have hre : |(s - 1).re| = 3 / 2 := by rw [sub_re, hs_re, one_re]; norm_num
    calc (1 : ℝ) ≤ 3 / 2 := by norm_num
      _ = |(s - 1).re| := hre.symm
      _ ≤ ‖s - 1‖ := Complex.abs_re_le_norm _
  have h3 : ‖∑ ρ ∈ zetaZerosInClosedBall c 4, (zetaZeroOrder ρ : ℂ) / (s - ρ)‖ ≤
      2 * C₂ * Real.log (|t| + 2) := by
    calc ‖∑ ρ ∈ zetaZerosInClosedBall c 4, (zetaZeroOrder ρ : ℂ) / (s - ρ)‖
        ≤ ∑ ρ ∈ zetaZerosInClosedBall c 4, ‖(zetaZeroOrder ρ : ℂ) / (s - ρ)‖ :=
            norm_sum_le _ _
      _ ≤ ∑ ρ ∈ zetaZerosInClosedBall c 4, 2 * (zetaZeroOrder ρ : ℝ) := by
            refine Finset.sum_le_sum fun ρ hρ ↦ ?_
            have hζ₁ : riemannZeta₁ ρ = 0 := (mem_zetaZerosInClosedBall.mp hρ).2
            have hdist : (1 / 2 : ℝ) ≤ ‖s - ρ‖ := by
              have hre_le : |(s - ρ).re| ≤ ‖s - ρ‖ := Complex.abs_re_le_norm _
              rw [sub_re, hs_re] at hre_le
              rcases re_le_neg_two_or_mem_Ioo_of_riemannZeta₁_eq_zero hζ₁
                with hle | ⟨hgt, _⟩
              · have : (3 / 2 : ℝ) ≤ |-1 / 2 - ρ.re| := by
                  rw [abs_of_nonneg (by linarith)]; linarith
                linarith
              · have : (1 / 2 : ℝ) ≤ |-1 / 2 - ρ.re| := by
                  rw [abs_of_neg (by linarith)]; linarith
                linarith
            rw [norm_div, Complex.norm_natCast]
            calc (zetaZeroOrder ρ : ℝ) / ‖s - ρ‖ ≤ (zetaZeroOrder ρ : ℝ) / (1 / 2) :=
                    div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by norm_num) hdist
              _ = 2 * (zetaZeroOrder ρ : ℝ) := by ring
      _ = 2 * ((∑ ρ ∈ zetaZerosInClosedBall c 4, zetaZeroOrder ρ : ℕ) : ℝ) := by
            rw [← Finset.mul_sum]; push_cast; rfl
      _ ≤ 2 * (C₂ * Real.log (|t| + 2)) := by gcongr; exact hcnt t
      _ = 2 * C₂ * Real.log (|t| + 2) := by ring
  have hlog_ge : Real.log 2 ≤ Real.log (|t| + 2) :=
    Real.log_le_log (by norm_num) (by linarith [abs_nonneg t])
  have h1_le : (1 : ℝ) ≤ (1 / Real.log 2) * Real.log (|t| + 2) := by
    rw [one_div_mul_eq_div, one_le_div hlog2]; exact hlog_ge
  have htri : logDeriv riemannZeta s =
      (logDeriv riemannZeta s + (s - 1)⁻¹ -
        ∑ ρ ∈ zetaZerosInClosedBall c 4, (zetaZeroOrder ρ : ℂ) / (s - ρ)) -
      (s - 1)⁻¹ +
      ∑ ρ ∈ zetaZerosInClosedBall c 4, (zetaZeroOrder ρ : ℂ) / (s - ρ) := by ring
  rw [htri]
  have hna := norm_add_le
    ((logDeriv riemannZeta s + (s - 1)⁻¹ -
      ∑ ρ ∈ zetaZerosInClosedBall c 4, (zetaZeroOrder ρ : ℂ) / (s - ρ)) - (s - 1)⁻¹)
    (∑ ρ ∈ zetaZerosInClosedBall c 4, (zetaZeroOrder ρ : ℂ) / (s - ρ))
  have hns := norm_sub_le
    (logDeriv riemannZeta s + (s - 1)⁻¹ -
      ∑ ρ ∈ zetaZerosInClosedBall c 4, (zetaZeroOrder ρ : ℂ) / (s - ρ))
    (s - 1)⁻¹
  linarith

/-- Pigeonhole gap lemma: given a finite set `F` of reals, there exists `T' ∈ [T + 1/4, T + 3/4]`
at distance at least `1 / (4 * (F.card + 1))` from every element of `F`. -/
private lemma exists_mem_Icc_dist_ge_of_finset (F : Finset ℝ) (T : ℝ) :
    ∃ T' : ℝ, T + 1 / 4 ≤ T' ∧ T' ≤ T + 3 / 4 ∧
      ∀ y ∈ F, (1 : ℝ) / (4 * (F.card + 1 : ℝ)) ≤ |T' - y| := by
  set M : ℕ := F.card + 1
  set δ : ℝ := (1 : ℝ) / (4 * (M : ℝ))
  -- Look at the `M + 1` points `p_k = T + 1/4 + k / (2 * M)` for `k ∈ range (M + 1)`.
  -- Each `y ∈ F` is within `< δ` of at most one `p_k` (since `|p_k - p_j| ≥ 2δ`).
  set pts : Finset ℕ := Finset.range (M + 1)
  let p : ℕ → ℝ := fun k ↦ T + 1 / 4 + (k : ℝ) / (2 * (M : ℝ))
  have hMpos : (0 : ℝ) < (M : ℝ) := by positivity
  have hbad_card : (pts.filter fun k ↦ ∃ y ∈ F, |p k - y| < δ).card ≤ F.card := by
    -- Map each bad `k` to a witness `y ∈ F` with `|p k - y| < δ`; this map is injective!
    classical
    let bad := pts.filter fun k ↦ ∃ y ∈ F, |p k - y| < δ
    have hchoose : ∀ k ∈ bad, ∃ y ∈ F, |p k - y| < δ :=
      fun k hk ↦ (Finset.mem_filter.mp hk).2
    let f : ℕ → ℝ := fun k ↦ if h : ∃ y ∈ F, |p k - y| < δ then h.choose else 0
    refine Finset.card_le_card_of_injOn f (fun k hk ↦ ?_) (fun k₁ hk₁ k₂ hk₂ hfeq ↦ ?_)
    · have hex := hchoose k hk
      simp only [f, hex, ↓reduceDIte]
      exact hex.choose_spec.1
    · have hex₁ := hchoose k₁ hk₁
      have hex₂ := hchoose k₂ hk₂
      simp only [f, hex₁, hex₂, ↓reduceDIte] at hfeq
      have h1 : |p k₁ - hex₁.choose| < δ := hex₁.choose_spec.2
      have h2 : |p k₂ - hex₁.choose| < δ := by rw [hfeq]; exact hex₂.choose_spec.2
      have hdiff : |p k₁ - p k₂| < 2 * δ := by
        have htri : |p k₁ - p k₂| ≤ |p k₁ - hex₁.choose| + |p k₂ - hex₁.choose| := by
          have := abs_sub_le (p k₁) hex₁.choose (p k₂)
          rwa [abs_sub_comm hex₁.choose (p k₂)] at this
        linarith
      have hpdiff : |p k₁ - p k₂| = |(k₁ : ℝ) - (k₂ : ℝ)| / (2 * (M : ℝ)) := by
        dsimp only [p]
        have : T + 1 / 4 + (k₁ : ℝ) / (2 * (M : ℝ)) -
            (T + 1 / 4 + (k₂ : ℝ) / (2 * (M : ℝ))) =
            ((k₁ : ℝ) - (k₂ : ℝ)) / (2 * (M : ℝ)) := by ring
        rw [this, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * (M : ℝ))]
      rw [hpdiff] at hdiff
      have h2δ : 2 * δ = 1 / (2 * (M : ℝ)) := by dsimp only [δ]; ring
      rw [h2δ, div_lt_div_iff_of_pos_right (by positivity : (0 : ℝ) < 2 * (M : ℝ))] at hdiff
      by_contra hne
      have hge1 : (1 : ℝ) ≤ |(k₁ : ℝ) - (k₂ : ℝ)| := by
        rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
        · have : (k₁ : ℝ) + 1 ≤ (k₂ : ℝ) := by exact_mod_cast hlt
          rw [abs_of_neg (by linarith)]; linarith
        · have : (k₂ : ℝ) + 1 ≤ (k₁ : ℝ) := by exact_mod_cast hgt
          rw [abs_of_pos (by linarith)]; linarith
      linarith
  have hlt : (pts.filter fun k ↦ ∃ y ∈ F, |p k - y| < δ).card < pts.card := by
    rw [Finset.card_range]; omega
  obtain ⟨k, hkpts, hkbad⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  have hk_le : k ≤ M := by
    have := Finset.mem_range.mp hkpts; omega
  refine ⟨p k, ?_, ?_, fun y hy ↦ ?_⟩
  · dsimp only [p]
    have hnn : 0 ≤ (k : ℝ) / (2 * (M : ℝ)) := by positivity
    linarith
  · dsimp only [p]
    have hle : (k : ℝ) / (2 * (M : ℝ)) ≤ 1 / 2 := by
      rw [div_le_iff₀ (by positivity : (0 : ℝ) < 2 * (M : ℝ))]
      have : (k : ℝ) ≤ (M : ℝ) := by exact_mod_cast hk_le
      linarith
    linarith
  · by_contra hlt'
    push Not at hlt'
    have hltδ : |p k - y| < δ := by
      dsimp only [δ, M]
      push_cast
      exact hlt'
    exact hkbad (Finset.mem_filter.mpr ⟨hkpts, ⟨y, hy, hltδ⟩⟩)

/-- **Horizontal line avoidance & bound**: for every `T ≥ 2`, there exists `T' ∈ [T, T + 1]`
avoiding all zero ordinates `|ρ.im|` with `‖logDeriv riemannZeta (σ ± T' * I)‖ ≤ C (log T)²`
uniformly for `σ ∈ [-1/2, 3]`. -/
theorem exists_good_height_and_logDeriv_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 2 ≤ T →
      ∃ T' : ℝ, T ≤ T' ∧ T' ≤ T + 1 ∧
        (∀ ρ : ℂ, riemannZeta ρ = 0 → |ρ.im| ≠ T') ∧
        ∀ σ : ℝ, (-1 / 2 : ℝ) ≤ σ → σ ≤ 3 →
          ‖logDeriv riemannZeta ((σ : ℂ) + (T' : ℂ) * I)‖ ≤ C * (Real.log T) ^ 2 ∧
          ‖logDeriv riemannZeta ((σ : ℂ) - (T' : ℂ) * I)‖ ≤ C * (Real.log T) ^ 2 := by
  obtain ⟨C₁, hC₁, hpf⟩ := exists_norm_logDeriv_riemannZeta_sub_sum_le
  obtain ⟨C₂, hC₂, hcnt⟩ := exists_sum_zetaZeroOrder_closedBall_le
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  -- Helper: for any `T ≥ 2`, `log (T + 3) ≤ 3 * log T` (since `T + 3 ≤ T^3`).
  have hlog_shift : ∀ T : ℝ, 2 ≤ T → Real.log (T + 3) ≤ 3 * Real.log T := by
    intro T hT
    have hT2 : 4 ≤ T ^ 2 := by nlinarith
    have hT3 : T + 3 ≤ T ^ 3 := by
      have : T ^ 3 = T * T ^ 2 := by ring
      nlinarith
    calc Real.log (T + 3) ≤ Real.log (T ^ 3) := Real.log_le_log (by linarith) hT3
      _ = 3 * Real.log T := by rw [Real.log_pow]; ring
  set C_big : ℝ := (3 * C₁ + 1 / Real.log 2) / Real.log 2 +
      (3 * C₂) * (24 * C₂ + 4 / Real.log 2 + 4)
  refine ⟨C_big, by positivity, fun T hT ↦ ?_⟩
  set Spos := zetaZerosInClosedBall ((2 : ℂ) + ((T + 1 / 2 : ℝ) : ℂ) * I) 4
  set Sneg := zetaZerosInClosedBall ((2 : ℂ) + ((-(T + 1 / 2) : ℝ) : ℂ) * I) 4
  set F : Finset ℝ := (Spos ∪ Sneg).image fun ρ ↦ |ρ.im|
  obtain ⟨T', hT'lo, hT'hi, hT'gap⟩ := exists_mem_Icc_dist_ge_of_finset F T
  have hT'_ge : T ≤ T' := by linarith
  have hT'_le : T' ≤ T + 1 := by linarith
  have hT'_pos : 0 < T' := by linarith
  have hlogT : Real.log 2 ≤ Real.log T := Real.log_le_log (by norm_num) hT
  have hlogT_pos : 0 < Real.log T := hlog2.trans_le hlogT
  -- Cardinality bound on `F`: every element of `Spos ∪ Sneg` has `zetaZeroOrder ≥ 1`.
  have hF_card : (F.card : ℝ) ≤ 6 * C₂ * Real.log T := by
    have hcard1 : F.card ≤ (Spos ∪ Sneg).card := Finset.card_image_le
    have hcard2 : (Spos ∪ Sneg).card ≤ Spos.card + Sneg.card := Finset.card_union_le _ _
    have hcard_le_sum : ∀ (c : ℂ), (zetaZerosInClosedBall c 4).card ≤
        ∑ ρ ∈ zetaZerosInClosedBall c 4, zetaZeroOrder ρ := fun c ↦ by
      calc (zetaZerosInClosedBall c 4).card = ∑ _ ∈ zetaZerosInClosedBall c 4, 1 := by simp
        _ ≤ ∑ ρ ∈ zetaZerosInClosedBall c 4, zetaZeroOrder ρ := by
            refine Finset.sum_le_sum fun ρ hρ ↦ ?_
            have hζ₁ : riemannZeta₁ ρ = 0 := (mem_zetaZerosInClosedBall.mp hρ).2
            exact Nat.pos_of_ne_zero fun h0 ↦ (zetaZeroOrder_eq_zero_iff.mp h0) hζ₁
    have h1 := hcnt (T + 1 / 2)
    have h2 := hcnt (-(T + 1 / 2))
    rw [abs_neg] at h2
    have habs : |T + 1 / 2| + 2 ≤ T + 3 := by rw [abs_of_nonneg (by linarith)]; linarith
    have hlog_le : Real.log (|T + 1 / 2| + 2) ≤ 3 * Real.log T :=
      (Real.log_le_log (by positivity) habs).trans (hlog_shift T hT)
    have hF_le : (F.card : ℝ) ≤ ((∑ ρ ∈ Spos, zetaZeroOrder ρ : ℕ) : ℝ) +
        ((∑ ρ ∈ Sneg, zetaZeroOrder ρ : ℕ) : ℝ) := by
      have : F.card ≤ (∑ ρ ∈ Spos, zetaZeroOrder ρ) + (∑ ρ ∈ Sneg, zetaZeroOrder ρ) :=
        hcard1.trans (hcard2.trans (add_le_add (hcard_le_sum _) (hcard_le_sum _)))
      exact_mod_cast this
    nlinarith
  -- Every zero of `riemannZeta` satisfies `|ρ.im| ≠ T'`.
  have hno_zero : ∀ ρ : ℂ, riemannZeta ρ = 0 → |ρ.im| ≠ T' := by
    intro ρ hζ hEq
    have hρ1 : ρ ≠ 1 := fun h ↦ riemannZeta_ne_zero_of_one_le_re (by rw [h, one_re]) hζ
    have hζ₁ : riemannZeta₁ ρ = 0 := (riemannZeta₁_eq_zero_iff hρ1).mpr hζ
    -- If `ρ.re ≤ -2` then `ρ` is a trivial zero (real, so `ρ.im = 0 ≠ T'`).
    have hre_strip : 0 < ρ.re ∧ ρ.re < 1 := by
      rcases re_le_neg_two_or_mem_Ioo_of_riemannZeta₁_eq_zero hζ₁ with hle | hstrip
      · exfalso
        have him_ne : ρ.im ≠ 0 := fun h0 ↦ by rw [h0, abs_zero] at hEq; linarith
        set w : ℂ := 1 - ρ
        have hw_re : 3 ≤ w.re := by simp only [w, sub_re, one_re]; linarith
        have hw_im : w.im ≠ 0 := by
          simp only [w, sub_im, one_im, zero_sub, neg_ne_zero]; exact him_ne
        have hw_not_neg : ∀ n : ℕ, w ≠ -n := fun n h ↦ by
          have := congrArg Complex.re h; simp only [neg_re, natCast_re] at this; linarith
        have hw_ne1 : w ≠ 1 := fun h ↦ by
          have := congrArg Complex.re h; simp only [one_re] at this; linarith
        have hfe := riemannZeta_one_sub hw_not_neg hw_ne1
        rw [show 1 - w = ρ by simp [w]] at hfe
        rw [hfe] at hζ
        have hζw : riemannZeta w ≠ 0 := riemannZeta_ne_zero_of_one_le_re (by linarith)
        have hΓw : Complex.Gamma w ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by linarith)
        have hpow : (2 * (π : ℂ)) ^ (-w) ≠ 0 := by
          rw [Complex.cpow_def_of_ne_zero
            (mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero))]
          exact Complex.exp_ne_zero _
        have hcos : Complex.cos ((π : ℂ) * w / 2) ≠ 0 := by
          intro h0
          rw [Complex.cos_eq_zero_iff] at h0
          rcases h0 with ⟨k, hk⟩
          have him := congrArg Complex.im hk
          exact hw_im (by simpa [Complex.div_ofNat_im] using him)
        exact mul_ne_zero
          (mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hpow) hΓw) hcos) hζw hζ
      · exact hstrip
    -- So `ρ ∈ Spos ∪ Sneg`, hence `|ρ.im| ∈ F`, contradicting `hT'gap`.
    have hmem_F : |ρ.im| ∈ F := by
      refine Finset.mem_image.mpr ⟨ρ, ?_, rfl⟩
      rw [Finset.mem_union, mem_zetaZerosInClosedBall, mem_zetaZerosInClosedBall]
      rcases le_or_gt 0 ρ.im with hnn | hneg
      · left
        refine ⟨?_, hζ₁⟩
        rw [mem_closedBall, dist_eq_norm]
        have hre : |(ρ - ((2 : ℂ) + ((T + 1 / 2 : ℝ) : ℂ) * I)).re| ≤ 2 := by
          simp only [sub_re, add_re, re_ofNat, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im,
            mul_one, sub_self, add_zero]
          rw [abs_le]; constructor <;> linarith
        have him : |(ρ - ((2 : ℂ) + ((T + 1 / 2 : ℝ) : ℂ) * I)).im| ≤ 1 := by
          simp only [sub_im, add_im, im_ofNat, ofReal_im, mul_im, I_re, mul_zero, ofReal_re, I_im,
            mul_one, zero_add, add_zero]
          rw [abs_of_nonneg hnn] at hEq
          rw [abs_le]; constructor <;> linarith
        exact (Complex.norm_le_abs_re_add_abs_im _).trans (by linarith)
      · right
        refine ⟨?_, hζ₁⟩
        rw [mem_closedBall, dist_eq_norm]
        have hre : |(ρ - ((2 : ℂ) + ((-(T + 1 / 2) : ℝ) : ℂ) * I)).re| ≤ 2 := by
          simp only [sub_re, add_re, re_ofNat, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im,
            mul_one, sub_self, add_zero]
          rw [abs_le]; constructor <;> linarith
        have him : |(ρ - ((2 : ℂ) + ((-(T + 1 / 2) : ℝ) : ℂ) * I)).im| ≤ 1 := by
          simp only [sub_im, add_im, im_ofNat, ofReal_im, mul_im, I_re, mul_zero, ofReal_re, I_im,
            mul_one, zero_add, add_zero]
          rw [abs_of_neg hneg] at hEq
          rw [abs_le]; constructor <;> linarith
        exact (Complex.norm_le_abs_re_add_abs_im _).trans (by linarith)
    have hgap := hT'gap |ρ.im| hmem_F
    rw [hEq, sub_self, abs_zero] at hgap
    have hpos : (0 : ℝ) < 1 / (4 * (F.card + 1 : ℝ)) := by positivity
    linarith
  -- Now prove the bound uniformly for `t_sign ∈ {T', -T'}`.
  have hbound_sign :
      ∀ (y : ℝ), |y| = T' → ∀ σ : ℝ, (-1 / 2 : ℝ) ≤ σ → σ ≤ 3 →
      ‖logDeriv riemannZeta ((σ : ℂ) + (y : ℂ) * I)‖ ≤ C_big * (Real.log T) ^ 2 := by
    intro y hy σ hσlo hσhi
    set s : ℂ := (σ : ℂ) + (y : ℂ) * I
    set c : ℂ := (2 : ℂ) + (y : ℂ) * I
    have hs_ball : s ∈ closedBall c 3 := by
      rw [mem_closedBall, dist_eq_norm]
      have hsc : s - c = ((σ - 2 : ℝ) : ℂ) := by simp only [s, c]; push_cast; ring
      rw [hsc, Complex.norm_real, Real.norm_eq_abs, abs_le]
      constructor <;> linarith
    have hs1 : s ≠ 1 := fun h ↦ by
      have := congrArg Complex.im h
      simp only [s, add_im, ofReal_im, mul_im, I_re, mul_zero, ofReal_re, I_im, mul_one,
        zero_add, add_zero, one_im] at this
      rw [this, abs_zero] at hy; linarith
    have hζs : riemannZeta s ≠ 0 := fun h0 ↦ hno_zero s h0 (by simp [s, hy])
    have hpf_s := hpf y s hs_ball hs1 hζs
    have hlog_y : Real.log (|y| + 2) ≤ 3 * Real.log T := by
      rw [hy]
      exact (Real.log_le_log (by positivity) (by linarith)).trans (hlog_shift T hT)
    have hinv : ‖(s - 1)⁻¹‖ ≤ 1 := by
      rw [norm_inv]
      refine inv_le_one_of_one_le₀ ?_
      have him : |(s - 1).im| = T' := by
        simpa only [s, sub_im, add_im, ofReal_im, mul_im, I_re, mul_zero, ofReal_re, I_im, mul_one,
          zero_add, add_zero, one_im, sub_zero] using hy
      calc (1 : ℝ) ≤ T' := by linarith
        _ = |(s - 1).im| := him.symm
        _ ≤ ‖s - 1‖ := Complex.abs_im_le_norm _
    -- Every `ρ ∈ zetaZerosInClosedBall c 4` has `‖s - ρ‖ ≥ δ_min`.
    set δ₀ : ℝ := 1 / (4 * (F.card + 1 : ℝ))
    have hδ₀_pos : 0 < δ₀ := by positivity
    have hδ₀_le : δ₀ ≤ 1 / 4 := by
      dsimp only [δ₀]
      have : (1 : ℝ) ≤ (F.card : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) F.card]
      exact div_le_div_of_nonneg_left zero_le_one (by positivity) (by linarith)
    have hsum_bd :
        ‖∑ ρ ∈ zetaZerosInClosedBall c 4, (zetaZeroOrder ρ : ℂ) / (s - ρ)‖ ≤
        (1 / δ₀) * (3 * C₂ * Real.log T) := by
      calc ‖∑ ρ ∈ zetaZerosInClosedBall c 4, (zetaZeroOrder ρ : ℂ) / (s - ρ)‖
          ≤ ∑ ρ ∈ zetaZerosInClosedBall c 4, ‖(zetaZeroOrder ρ : ℂ) / (s - ρ)‖ :=
              norm_sum_le _ _
        _ ≤ ∑ ρ ∈ zetaZerosInClosedBall c 4, (1 / δ₀) * (zetaZeroOrder ρ : ℝ) := by
              refine Finset.sum_le_sum fun ρ hρ ↦ ?_
              have hρ_mem := mem_zetaZerosInClosedBall.mp hρ
              have hdist_ge : δ₀ ≤ ‖s - ρ‖ := by
                have him_ge : |y - ρ.im| ≤ ‖s - ρ‖ := by
                  have h := Complex.abs_im_le_norm (s - ρ)
                  simpa only [s, sub_im, add_im, ofReal_im, mul_im, I_re, mul_zero, ofReal_re,
                    I_im, mul_one, zero_add, add_zero] using h
                have hgap_abs : |(|y| - |ρ.im|)| ≤ |y - ρ.im| :=
                  abs_abs_sub_abs_le_abs_sub y ρ.im
                rw [hy] at hgap_abs
                by_cases hρin : |ρ.im| ∈ F
                · exact (hT'gap |ρ.im| hρin).trans (hgap_abs.trans him_ge)
                · -- Otherwise `ρ ∉ Spos ∪ Sneg`, so `|T' - (|ρ.im|)| ≥ 1/4 ≥ δ₀`.
                  have hge_q : (1 / 4 : ℝ) ≤ |T' - (|ρ.im|)| := by
                    by_contra hlt_q
                    push Not at hlt_q
                    have hρ_not_triv : 0 < ρ.re ∧ ρ.re < 1 := by
                      rcases re_le_neg_two_or_mem_Ioo_of_riemannZeta₁_eq_zero hρ_mem.2
                        with hle | hs'
                      · exfalso
                        have hρ_im_pos : 1 < |ρ.im| := by linarith [(abs_lt.mp hlt_q).2]
                        have hρ1 : ρ ≠ 1 := fun h ↦ by
                          rw [h, riemannZeta₁_one] at hρ_mem; exact one_ne_zero hρ_mem.2
                        have hζρ := (riemannZeta₁_eq_zero_iff hρ1).mp hρ_mem.2
                        set w : ℂ := 1 - ρ
                        have hw_re : 3 ≤ w.re := by simp only [w, sub_re, one_re]; linarith
                        have hw_im : w.im ≠ 0 := by
                          simp only [w, sub_im, one_im, zero_sub, neg_ne_zero]
                          intro h0; rw [h0, abs_zero] at hρ_im_pos; linarith
                        have hw_not_neg : ∀ n : ℕ, w ≠ -n := fun n h ↦ by
                          have := congrArg Complex.re h
                          simp only [neg_re, natCast_re] at this; linarith
                        have hw_ne1 : w ≠ 1 := fun h ↦ by
                          have := congrArg Complex.re h; simp only [one_re] at this; linarith
                        have hfe := riemannZeta_one_sub hw_not_neg hw_ne1
                        rw [show 1 - w = ρ by simp [w]] at hfe
                        rw [hfe] at hζρ
                        have hζw := riemannZeta_ne_zero_of_one_le_re (s := w) (by linarith)
                        have hΓw := Complex.Gamma_ne_zero_of_re_pos (s := w) (by linarith)
                        have hpow : (2 * (π : ℂ)) ^ (-w) ≠ 0 := by
                          rw [Complex.cpow_def_of_ne_zero (mul_ne_zero two_ne_zero
                            (ofReal_ne_zero.mpr Real.pi_ne_zero))]
                          exact Complex.exp_ne_zero _
                        have hcos : Complex.cos ((π : ℂ) * w / 2) ≠ 0 := by
                          intro h0
                          rw [Complex.cos_eq_zero_iff] at h0
                          rcases h0 with ⟨k, hk⟩
                          have him := congrArg Complex.im hk
                          exact hw_im (by simpa [Complex.div_ofNat_im] using him)
                        exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hpow)
                          hΓw) hcos) hζw hζρ
                      · exact hs'
                    -- Then `ρ ∈ Spos ∪ Sneg`, contradicting `hρin`!
                    refine hρin (Finset.mem_image.mpr ⟨ρ, ?_, rfl⟩)
                    rw [Finset.mem_union, mem_zetaZerosInClosedBall, mem_zetaZerosInClosedBall]
                    have hlt_q' := abs_lt.mp hlt_q
                    rcases le_or_gt 0 ρ.im with hnn | hneg
                    · left
                      refine ⟨?_, hρ_mem.2⟩
                      rw [mem_closedBall, dist_eq_norm]
                      have hre : |(ρ - ((2 : ℂ) + ((T + 1 / 2 : ℝ) : ℂ) * I)).re| ≤ 2 := by
                        simp only [sub_re, add_re, re_ofNat, ofReal_re, mul_re, I_re, mul_zero,
                          ofReal_im, I_im, mul_one, sub_self, add_zero]
                        rw [abs_le]; constructor <;> linarith
                      have him : |(ρ - ((2 : ℂ) + ((T + 1 / 2 : ℝ) : ℂ) * I)).im| ≤ 1 := by
                        simp only [sub_im, add_im, im_ofNat, ofReal_im, mul_im, I_re, mul_zero,
                          ofReal_re, I_im, mul_one, zero_add, add_zero]
                        rw [abs_of_nonneg hnn] at hlt_q'
                        rw [abs_le]; constructor <;> linarith
                      exact (Complex.norm_le_abs_re_add_abs_im _).trans (by linarith)
                    · right
                      refine ⟨?_, hρ_mem.2⟩
                      rw [mem_closedBall, dist_eq_norm]
                      have hre :
                          |(ρ - ((2 : ℂ) + ((-(T + 1 / 2) : ℝ) : ℂ) * I)).re| ≤ 2 := by
                        simp only [sub_re, add_re, re_ofNat, ofReal_re, mul_re, I_re, mul_zero,
                          ofReal_im, I_im, mul_one, sub_self, add_zero]
                        rw [abs_le]; constructor <;> linarith
                      have him :
                          |(ρ - ((2 : ℂ) + ((-(T + 1 / 2) : ℝ) : ℂ) * I)).im| ≤ 1 := by
                        simp only [sub_im, add_im, im_ofNat, ofReal_im, mul_im, I_re, mul_zero,
                          ofReal_re, I_im, mul_one, zero_add, add_zero]
                        rw [abs_of_neg hneg] at hlt_q'
                        rw [abs_le]; constructor <;> linarith
                      exact (Complex.norm_le_abs_re_add_abs_im _).trans (by linarith)
                  exact hδ₀_le.trans (hge_q.trans (hgap_abs.trans him_ge))
              rw [norm_div, Complex.norm_natCast]
              calc (zetaZeroOrder ρ : ℝ) / ‖s - ρ‖ ≤ (zetaZeroOrder ρ : ℝ) / δ₀ :=
                      div_le_div_of_nonneg_left (Nat.cast_nonneg _) hδ₀_pos hdist_ge
                _ = (1 / δ₀) * (zetaZeroOrder ρ : ℝ) := by ring
        _ = (1 / δ₀) *
              ((∑ ρ ∈ zetaZerosInClosedBall c 4, zetaZeroOrder ρ : ℕ) : ℝ) := by
              rw [← Finset.mul_sum]; push_cast; rfl
        _ ≤ (1 / δ₀) * (C₂ * Real.log (|y| + 2)) := by gcongr; exact hcnt y
        _ ≤ (1 / δ₀) * (3 * C₂ * Real.log T) := by
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              nlinarith
    have hinv_δ : 1 / δ₀ ≤ (24 * C₂ + 4 / Real.log 2 + 4) * Real.log T := by
      have h1 : 1 / δ₀ = 4 * ((F.card : ℝ) + 1) := by dsimp only [δ₀]; rw [one_div_one_div]
      rw [h1]
      have h1_le : (1 : ℝ) ≤ (1 / Real.log 2) * Real.log T := by
        rw [one_div_mul_eq_div, one_le_div hlog2]; exact hlogT
      have h4 : (4 : ℝ) ≤ (4 / Real.log 2) * Real.log T := by
        have := mul_le_mul_of_nonneg_left h1_le (by norm_num : (0 : ℝ) ≤ 4)
        linarith [show 4 * (1 / Real.log 2 * Real.log T) = 4 / Real.log 2 * Real.log T by ring]
      nlinarith
    have htri : logDeriv riemannZeta s =
        (logDeriv riemannZeta s + (s - 1)⁻¹ -
          ∑ ρ ∈ zetaZerosInClosedBall c 4, (zetaZeroOrder ρ : ℂ) / (s - ρ)) -
        (s - 1)⁻¹ +
        ∑ ρ ∈ zetaZerosInClosedBall c 4, (zetaZeroOrder ρ : ℂ) / (s - ρ) := by ring
    rw [htri]
    have h1_le : (1 : ℝ) ≤ (1 / Real.log 2) * Real.log T := by
      rw [one_div_mul_eq_div, one_le_div hlog2]; exact hlogT
    have hlog_sq : Real.log T ≤ (1 / Real.log 2) * (Real.log T) ^ 2 := by
      have := mul_le_mul_of_nonneg_right h1_le hlogT_pos.le
      linarith [sq (Real.log T)]
    have hterm1 : C₁ * Real.log (|y| + 2) + 1 ≤
        ((3 * C₁ + 1 / Real.log 2) / Real.log 2) * (Real.log T) ^ 2 := by
      have hA : C₁ * Real.log (|y| + 2) + 1 ≤ (3 * C₁ + 1 / Real.log 2) * Real.log T := by
        nlinarith
      calc C₁ * Real.log (|y| + 2) + 1 ≤ (3 * C₁ + 1 / Real.log 2) * Real.log T := hA
        _ ≤ (3 * C₁ + 1 / Real.log 2) * ((1 / Real.log 2) * (Real.log T) ^ 2) := by
              gcongr
        _ = (3 * C₁ + 1 / Real.log 2) / Real.log 2 * (Real.log T) ^ 2 := by ring
    have hterm2 : (1 / δ₀) * (3 * C₂ * Real.log T) ≤
        (3 * C₂) * (24 * C₂ + 4 / Real.log 2 + 4) * (Real.log T) ^ 2 := by
      calc (1 / δ₀) * (3 * C₂ * Real.log T)
          ≤ ((24 * C₂ + 4 / Real.log 2 + 4) * Real.log T) * (3 * C₂ * Real.log T) := by
              gcongr
        _ = (3 * C₂) * (24 * C₂ + 4 / Real.log 2 + 4) * (Real.log T) ^ 2 := by ring
    have hna := norm_add_le
      ((logDeriv riemannZeta s + (s - 1)⁻¹ -
        ∑ ρ ∈ zetaZerosInClosedBall c 4, (zetaZeroOrder ρ : ℂ) / (s - ρ)) - (s - 1)⁻¹)
      (∑ ρ ∈ zetaZerosInClosedBall c 4, (zetaZeroOrder ρ : ℂ) / (s - ρ))
    have hns := norm_sub_le
      (logDeriv riemannZeta s + (s - 1)⁻¹ -
        ∑ ρ ∈ zetaZerosInClosedBall c 4, (zetaZeroOrder ρ : ℂ) / (s - ρ))
      (s - 1)⁻¹
    dsimp only [C_big]
    linarith
  refine ⟨T', hT'_ge, hT'_le, hno_zero, fun σ hσlo hσhi ↦ ?_⟩
  refine ⟨hbound_sign T' (abs_of_pos hT'_pos) σ hσlo hσhi, ?_⟩
  have hsub :
      (σ : ℂ) - (T' : ℂ) * I = (σ : ℂ) + ((-T' : ℝ) : ℂ) * I := by push_cast; ring
  rw [hsub]
  exact hbound_sign (-T') (by rw [abs_neg, abs_of_pos hT'_pos]) σ hσlo hσhi

end RiemannZeta
