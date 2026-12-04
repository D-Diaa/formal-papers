/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.HeckeAnalytic.SecB_3_1.StripSchwartz

import TauCeti.Analysis.Complex.Rectangle
import TauCeti.Analysis.Complex.VerticalStrip.Basic

/-!
# Slow Growth Near Poles and Horizontal Contour Vanishing on Vertical Strips

This module defines slow growth near poles for meromorphic functions on open vertical strips
`Complex.HadamardThreeLines.verticalStrip a b` (`Complex.IsSlowGrowthWitness` and
`Complex.HasSlowGrowthNearPoles`) and establishes the asymptotic vanishing of horizontal
contour integrals against holomorphic uniformly Schwartz functions on widened vertical strips.

## Main declarations

- `Complex.IsSlowGrowthWitness`, `Complex.HasSlowGrowthNearPoles`,
  `Complex.hasSlowGrowthNearPoles_def`: witnessing sequences `T : ℤ → ℝ` with monotone
  `|T_{±k}| → ∞`, two-sided polynomial growth `c |k|^γ ≤ |T_k| ≤ C |k|^α`, horizontal
  holomorphy strips, polynomial horizontal growth `‖f (σ + i T_k)‖ ≤ A |k|^β`, and two interior
  vertical lines of continuous polynomial growth.
- `Complex.IsSlowGrowthWitness.continuousOn_horizontalSegment`,
  `Complex.IsSlowGrowthWitness.exists_horizontal_bound_in_T`,
  `Complex.IsSlowGrowthWitness.exists_pole_free_vertical_lines`,
  `Complex.IsSlowGrowthWitness.neg_sequence_of_odd`, `Complex.IsSlowGrowthWitness.const_mul`,
  `Complex.IsSlowGrowthWitness.neg`,
  `Complex.hasSlowGrowthNearPoles_of_differentiableOn_hasVerticalStripGrowth`.
- `Complex.tendsto_horizontalIntegral_norm_mul_zero_of_rpow_bound`,
  `Complex.tendsto_horizontalIntegral_mul_zero_of_rpow_bound`,
  `Complex.IsSlowGrowthWitness.tendsto_horizontalIntegral_norm_mul_zero`,
  `Complex.IsSlowGrowthWitness.tendsto_horizontalIntegral_mul_zero`,
  `Complex.IsSlowGrowthWitness.tendsto_horizontalIntegral_subinterval_norm_mul_zero`,
  `Complex.IsSlowGrowthWitness.tendsto_horizontalIntegral_subinterval_mul_zero`,
  `Complex.IsSlowGrowthWitness.tendsto_horizontalLineMapIntegral_mul_zero`,
  `Complex.IsSlowGrowthWitness.tendsto_horizontalIntegral_norm_mul_pm_zero`,
  `Complex.IsSlowGrowthWitness.tendsto_horizontalIntegral_norm_mul_pm_zero_of_odd`,
  `Complex.IsSlowGrowthWitness.tendsto_horizontalIntegral_norm_mul_atTop`,
  `Complex.IsSlowGrowthWitness.tendsto_horizontalIntegral_norm_mul_atBot`,
  `Complex.IsSlowGrowthWitness.exists_integrable_vertical_lines`.
-/

public section

open Complex.HadamardThreeLines Filter MeasureTheory Metric Set Topology
open scoped Asymptotics Interval Real

namespace Complex

/-! ### 1. Slow Growth Near Poles on a Vertical Strip -/

/-- A sequence `T : ℤ → ℝ` witnesses that a meromorphic function `f` on `verticalStrip a b` has
slow growth near its poles if:
1. `|T_k|` is monotone on `k ≥ 0` and on `k ≤ 0`, diverges to `+∞` as `|k| → ∞`, and satisfies
   two-sided polynomial growth `c |k|^γ ≤ |T_k| ≤ C |k|^α` along `cocompact ℤ`, with `f`
   holomorphic on an open horizontal substrip `Ioo a b ×ℂ Ioo (T k - δ) (T k + δ)` around each
   ordinate `T k`;
2. `‖f (σ + T k * I)‖ ≤ A * |k|^β` uniformly for `σ ∈ (a, b)` and `k ≠ 0`;
3. there exist `0 < ε₁ < ε₂ < (b - a) / 2` such that `f` has continuous polynomial growth along
   the two interior vertical lines `a + ε₁ + i ℝ` and `b - ε₂ + i ℝ`. -/
structure IsSlowGrowthWitness (f : ℂ → ℂ) (a b : ℝ) (T : ℤ → ℝ) : Prop where
  /-- The vertical strip is nonempty (`a < b`). -/
  hab : a < b
  /-- `f` is meromorphic on the open vertical strip `verticalStrip a b`. -/
  meromorphicOn : MeromorphicOn f (verticalStrip a b)
  /-- `|T_k|` is non-decreasing for `k ≥ 0`. -/
  mono_nonneg : Monotone (fun k : ℕ ↦ |T k|)
  /-- `|T_{-k}|` is non-decreasing for `k ≥ 0`. -/
  mono_nonpos : Monotone (fun k : ℕ ↦ |T (-(k : ℤ))|)
  /-- `|T_k| → +∞` as `|k| → ∞`. -/
  tendsto_abs_atTop : Tendsto (fun k : ℤ ↦ |T k|) (cocompact ℤ) atTop
  /-- `T_k = O(|k|^α)` as `|k| → ∞` for some `α > 0`. -/
  exists_upper_isBigO :
    ∃ α : ℝ, 0 < α ∧ T =O[cocompact ℤ] (fun k : ℤ ↦ (k.natAbs : ℝ) ^ α)
  /-- Polynomial lower bound `c * |k|^γ ≤ |T_k|` eventually as `|k| → ∞` for some `γ, c > 0`. -/
  exists_lower_bound :
    ∃ γ : ℝ, 0 < γ ∧ ∃ c : ℝ, 0 < c ∧
      ∀ᶠ k : ℤ in cocompact ℤ, c * (k.natAbs : ℝ) ^ γ ≤ |T k|
  /-- Around every ordinate `T k`, `f` is holomorphic on a small horizontal strip inside
  `verticalStrip a b`. -/
  differentiableOn_horizontalStrip :
    ∀ k : ℤ, ∃ δ : ℝ, 0 < δ ∧
      DifferentiableOn ℂ f (Ioo a b ×ℂ Ioo (T k - δ) (T k + δ))
  /-- Uniform horizontal polynomial bound `‖f (σ + T k * I)‖ ≤ A |k|^β` for `k ≠ 0` and
  `σ ∈ (a, b)`. -/
  exists_horizontal_bound :
    ∃ β : ℝ, 0 < β ∧ ∃ A : ℝ, 0 < A ∧
      ∀ k : ℤ, k ≠ 0 → ∀ σ ∈ Ioo a b, ‖f (σ + T k * I)‖ ≤ A * (k.natAbs : ℝ) ^ β
  /-- Two interior vertical lines `a + ε₁ + i ℝ` and `b - ε₂ + i ℝ` with continuous polynomial
  growth. -/
  exists_vertical_lines :
    ∃ ε₁ ε₂ : ℝ, 0 < ε₁ ∧ ε₁ < ε₂ ∧ ε₂ < (b - a) / 2 ∧
      HasPolynomialGrowthOnLine f (a + ε₁) ∧ HasPolynomialGrowthOnLine f (b - ε₂)

/-- A meromorphic function `f` on `verticalStrip a b` has slow growth near its poles if there
exists a witnessing sequence `T : ℤ → ℝ`. -/
def HasSlowGrowthNearPoles (f : ℂ → ℂ) (a b : ℝ) : Prop :=
  ∃ T : ℤ → ℝ, IsSlowGrowthWitness f a b T

/-- Unfolding lemma for `HasSlowGrowthNearPoles`. -/
theorem hasSlowGrowthNearPoles_def {f : ℂ → ℂ} {a b : ℝ} :
    HasSlowGrowthNearPoles f a b ↔ ∃ T : ℤ → ℝ, IsSlowGrowthWitness f a b T :=
  Iff.rfl

/-- Any slow-growth witness establishes `HasSlowGrowthNearPoles`. -/
theorem IsSlowGrowthWitness.hasSlowGrowthNearPoles {f : ℂ → ℂ} {a b : ℝ} {T : ℤ → ℝ}
    (hT : IsSlowGrowthWitness f a b T) :
    HasSlowGrowthNearPoles f a b :=
  ⟨T, hT⟩

private lemma abs_intCast_eq_natAbs_cast (k : ℤ) : |(k : ℝ)| = (k.natAbs : ℝ) := by
  rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]

private lemma eventually_natAbs_ge_cocompact (N : ℕ) :
    ∀ᶠ k : ℤ in cocompact ℤ, N ≤ k.natAbs := by
  refine Filter.mem_cocompact.mpr
    ⟨(Finset.Icc (-(N : ℤ)) N : Set ℤ), (Finset.finite_toSet _).isCompact, fun k hk ↦ ?_⟩
  simp only [mem_compl_iff, Finset.coe_Icc, mem_Icc, not_and_or, not_le] at hk
  change N ≤ k.natAbs
  omega

private lemma eventually_ne_zero_cocompact : ∀ᶠ k : ℤ in cocompact ℤ, k ≠ 0 := by
  filter_upwards [eventually_natAbs_ge_cocompact 1] with k hk
  omega

private lemma tendsto_natAbs_cocompact :
    Tendsto (fun k : ℤ ↦ (k.natAbs : ℝ)) (cocompact ℤ) atTop := by
  rw [Filter.tendsto_atTop]
  intro M
  filter_upwards [eventually_natAbs_ge_cocompact (Nat.ceil (max M 0))] with k hk
  have h1 : M ≤ (Nat.ceil (max M 0) : ℝ) := (le_max_left M 0).trans (Nat.le_ceil _)
  exact h1.trans (Nat.cast_le.mpr hk)

private lemma atTop_le_cocompact_int : (atTop : Filter ℤ) ≤ cocompact ℤ := by
  intro s hs
  obtain ⟨K, hKcomp, hK⟩ := Filter.mem_cocompact.mp hs
  have hKfin : K.Finite := hKcomp.finite_of_discrete
  by_cases hne : hKfin.toFinset.Nonempty
  · refine Filter.mem_atTop_sets.mpr ⟨hKfin.toFinset.max' hne + 1, fun k hk ↦ hK ?_⟩
    intro hkK
    have hle := Finset.le_max' hKfin.toFinset k (hKfin.mem_toFinset.mpr hkK)
    omega
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    refine Filter.mem_atTop_sets.mpr ⟨0, fun k _ ↦ hK ?_⟩
    intro hkK
    have := hKfin.mem_toFinset.mpr hkK
    simp [hne] at this

private lemma atBot_le_cocompact_int : (atBot : Filter ℤ) ≤ cocompact ℤ := by
  have h := Filter.map_mono (m := fun k : ℤ ↦ -k) atTop_le_cocompact_int
  have hmap : Filter.map (fun k : ℤ ↦ -k) (cocompact ℤ) = cocompact ℤ :=
    (Homeomorph.neg ℤ).map_cocompact
  rw [hmap, Filter.map_neg_atTop] at h
  exact h

namespace IsSlowGrowthWitness

variable {f g : ℂ → ℂ} {a b : ℝ} {T : ℤ → ℝ}

/-- For each `k : ℤ`, the horizontal restriction `σ ↦ f (σ + T k * I)` is continuous on
`Ioo a b`. -/
theorem continuousOn_horizontalSegment (hT : IsSlowGrowthWitness f a b T) (k : ℤ) :
    ContinuousOn (fun σ : ℝ ↦ f (σ + T k * I)) (Ioo a b) := by
  obtain ⟨δ, hδ, hdiff⟩ := hT.differentiableOn_horizontalStrip k
  have hline : Continuous (fun σ : ℝ ↦ (σ : ℂ) + T k * I) :=
    continuous_ofReal.add continuous_const
  refine hdiff.continuousOn.comp hline.continuousOn fun σ hσ ↦ ?_
  rw [mem_reProdIm]
  exact ⟨by simpa using hσ, by simp [hδ]⟩

/-- Combining the horizontal `|k|^β` bound with the polynomial lower bound `c |k|^γ ≤ |T_k|`
yields a uniform polynomial bound `‖f (σ + T k * I)‖ ≤ A' * (1 + |T k|) ^ β'` in `|T_k|` along
`cocompact ℤ`. -/
theorem exists_horizontal_bound_in_T (hT : IsSlowGrowthWitness f a b T) :
    ∃ β' : ℝ, 0 < β' ∧ ∃ A' : ℝ, 0 < A' ∧
      ∀ᶠ k : ℤ in cocompact ℤ, ∀ σ ∈ Ioo a b,
        ‖f (σ + T k * I)‖ ≤ A' * (1 + |T k|) ^ β' := by
  obtain ⟨γ, hγ, c, hc, hlow⟩ := hT.exists_lower_bound
  obtain ⟨β, hβ, A, hA, hhoriz⟩ := hT.exists_horizontal_bound
  refine ⟨β / γ, div_pos hβ hγ, A * c ^ (-(β / γ)), by positivity, ?_⟩
  filter_upwards [hlow, eventually_ne_zero_cocompact] with k hlk hk0 σ hσ
  have hkpos : (0 : ℝ) < (k.natAbs : ℝ) := Nat.cast_pos.mpr (Int.natAbs_pos.mpr hk0)
  have hTpos : 0 < |T k| := lt_of_lt_of_le (by positivity) hlk
  have hk_le : (k.natAbs : ℝ) ^ γ ≤ c⁻¹ * |T k| := by
    rw [inv_mul_eq_div, le_div_iff₀ hc, mul_comm]
    exact hlk
  have hpow : (k.natAbs : ℝ) ^ β ≤ c ^ (-(β / γ)) * |T k| ^ (β / γ) := by
    have h1 : ((k.natAbs : ℝ) ^ γ) ^ (β / γ) ≤ (c⁻¹ * |T k|) ^ (β / γ) :=
      Real.rpow_le_rpow (by positivity) hk_le (div_pos hβ hγ).le
    rw [← Real.rpow_mul hkpos.le, mul_div_cancel₀ β hγ.ne',
      Real.mul_rpow (inv_nonneg.mpr hc.le) hTpos.le, Real.inv_rpow hc.le,
      ← Real.rpow_neg hc.le] at h1
    exact h1
  have hT1 : |T k| ^ (β / γ) ≤ (1 + |T k|) ^ (β / γ) :=
    Real.rpow_le_rpow hTpos.le (by linarith) (div_pos hβ hγ).le
  calc
    ‖f (σ + T k * I)‖ ≤ A * (k.natAbs : ℝ) ^ β := hhoriz k hk0 σ hσ
    _ ≤ A * (c ^ (-(β / γ)) * |T k| ^ (β / γ)) := mul_le_mul_of_nonneg_left hpow hA.le
    _ = (A * c ^ (-(β / γ))) * |T k| ^ (β / γ) := by ring
    _ ≤ (A * c ^ (-(β / γ))) * (1 + |T k|) ^ (β / γ) :=
      mul_le_mul_of_nonneg_left hT1 (by positivity)

/-- The two interior vertical lines of Clause (3) lie strictly inside `verticalStrip a b`,
carry continuous polynomial growth, and contain no poles of `f`. -/
theorem exists_pole_free_vertical_lines (hT : IsSlowGrowthWitness f a b T) :
    ∃ ε₁ ε₂ : ℝ, 0 < ε₁ ∧ ε₁ < ε₂ ∧ ε₂ < (b - a) / 2 ∧
      HasPolynomialGrowthOnLine f (a + ε₁) ∧ HasPolynomialGrowthOnLine f (b - ε₂) ∧
      (∀ t : ℝ, 0 ≤ meromorphicOrderAt f ((a + ε₁ : ℝ) + t * I)) ∧
      (∀ t : ℝ, 0 ≤ meromorphicOrderAt f ((b - ε₂ : ℝ) + t * I)) := by
  obtain ⟨ε₁, ε₂, hε₁, hε₁₂, hε₂, hL, hR⟩ := hT.exists_vertical_lines
  exact ⟨ε₁, ε₂, hε₁, hε₁₂, hε₂, hL, hR,
    no_pole_on_verticalLine_of_continuous hL.continuous,
    no_pole_on_verticalLine_of_continuous hR.continuous⟩

/-- If `T` is an odd slow-growth witness (`T (-k) = -T k`), then `-T` is also a slow-growth
witness. -/
theorem neg_sequence_of_odd (hT : IsSlowGrowthWitness f a b T)
    (hodd : ∀ k : ℤ, T (-k) = -T k) :
    IsSlowGrowthWitness f a b (fun k ↦ -T k) where
  hab := hT.hab
  meromorphicOn := hT.meromorphicOn
  mono_nonneg := by simpa only [abs_neg] using hT.mono_nonneg
  mono_nonpos := by simpa only [abs_neg] using hT.mono_nonpos
  tendsto_abs_atTop := by simpa only [abs_neg] using hT.tendsto_abs_atTop
  exists_upper_isBigO := by
    obtain ⟨α, hα, hO⟩ := hT.exists_upper_isBigO
    exact ⟨α, hα, hO.neg_left⟩
  exists_lower_bound := by
    obtain ⟨γ, hγ, c, hc, hlow⟩ := hT.exists_lower_bound
    exact ⟨γ, hγ, c, hc, by simpa only [abs_neg] using hlow⟩
  differentiableOn_horizontalStrip k := by
    simpa only [hodd k] using hT.differentiableOn_horizontalStrip (-k)
  exists_horizontal_bound := by
    obtain ⟨β, hβ, A, hA, hb⟩ := hT.exists_horizontal_bound
    refine ⟨β, hβ, A, hA, fun k hk σ hσ ↦ ?_⟩
    simpa only [hodd k, Int.natAbs_neg] using hb (-k) (neg_ne_zero.mpr hk) σ hσ
  exists_vertical_lines := hT.exists_vertical_lines

/-- Scalar multiplication preserves slow-growth witnesses. -/
theorem const_mul (hT : IsSlowGrowthWitness f a b T) (c : ℂ) :
    IsSlowGrowthWitness (fun s ↦ c * f s) a b T where
  hab := hT.hab
  meromorphicOn := fun z hz ↦ (MeromorphicAt.const c z).mul (hT.meromorphicOn z hz)
  mono_nonneg := hT.mono_nonneg
  mono_nonpos := hT.mono_nonpos
  tendsto_abs_atTop := hT.tendsto_abs_atTop
  exists_upper_isBigO := hT.exists_upper_isBigO
  exists_lower_bound := hT.exists_lower_bound
  differentiableOn_horizontalStrip k := by
    obtain ⟨δ, hδ, hd⟩ := hT.differentiableOn_horizontalStrip k
    exact ⟨δ, hδ, hd.const_mul c⟩
  exists_horizontal_bound := by
    obtain ⟨β, hβ, A, hA, hb⟩ := hT.exists_horizontal_bound
    refine ⟨β, hβ, (‖c‖ + 1) * A, by positivity, fun k hk σ hσ ↦ ?_⟩
    calc
      ‖c * f (σ + T k * I)‖ = ‖c‖ * ‖f (σ + T k * I)‖ := norm_mul _ _
      _ ≤ (‖c‖ + 1) * (A * (k.natAbs : ℝ) ^ β) :=
        mul_le_mul (by linarith) (hb k hk σ hσ) (norm_nonneg _) (by positivity)
      _ = (‖c‖ + 1) * A * (k.natAbs : ℝ) ^ β := by ring
  exists_vertical_lines := by
    obtain ⟨ε₁, ε₂, hε₁, hε₁₂, hε₂, hL, hR⟩ := hT.exists_vertical_lines
    exact ⟨ε₁, ε₂, hε₁, hε₁₂, hε₂, hL.const_mul c, hR.const_mul c⟩

/-- Negation preserves slow-growth witnesses. -/
theorem neg (hT : IsSlowGrowthWitness f a b T) :
    IsSlowGrowthWitness (fun s ↦ -f s) a b T := by
  simpa only [neg_one_mul] using hT.const_mul (-1)

end IsSlowGrowthWitness

/-- Any holomorphic function on `verticalStrip a b` (`a < b`) with global vertical-strip growth
(`TauCeti.HasVerticalStripGrowth`) satisfies `HasSlowGrowthNearPoles` on `verticalStrip a b`,
witnessed by a scaled integer sequence `T k = M * k`. -/
theorem hasSlowGrowthNearPoles_of_differentiableOn_hasVerticalStripGrowth
    {f : ℂ → ℂ} {a b : ℝ} (hab : a < b)
    (hd : DifferentiableOn ℂ f (verticalStrip a b))
    (hg : TauCeti.HasVerticalStripGrowth f) :
    HasSlowGrowthNearPoles f a b := by
  obtain ⟨C, hC, A, hA, T₀, _, hbound⟩ := hg.exists_bound hab.le
  set M : ℝ := max 1 T₀
  have hM1 : 1 ≤ M := le_max_left 1 T₀
  have hM0 : 0 < M := lt_of_lt_of_le zero_lt_one hM1
  have hMT₀ : T₀ ≤ M := le_max_right 1 T₀
  refine ⟨fun k : ℤ ↦ M * (k : ℝ), ?_⟩
  refine
    { hab := hab
      meromorphicOn := fun z hz ↦
        (hd.analyticAt
          ((TauCeti.Complex.HadamardThreeLines.isOpen_verticalStrip a b).mem_nhds hz)).meromorphicAt
      mono_nonneg := fun m n hmn ↦ by
        change |M * ((m : ℤ) : ℝ)| ≤ |M * ((n : ℤ) : ℝ)|
        rw [Int.cast_natCast, Int.cast_natCast, abs_mul, abs_mul, abs_of_pos hM0,
          abs_of_nonneg (Nat.cast_nonneg (α := ℝ) m), abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)]
        exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hmn) hM0.le
      mono_nonpos := fun m n hmn ↦ by
        change |M * ((-(m : ℤ) : ℤ) : ℝ)| ≤ |M * ((-(n : ℤ) : ℤ) : ℝ)|
        rw [Int.cast_neg, Int.cast_neg, Int.cast_natCast, Int.cast_natCast, mul_neg, mul_neg,
          abs_neg, abs_neg, abs_mul, abs_mul, abs_of_pos hM0,
          abs_of_nonneg (Nat.cast_nonneg (α := ℝ) m), abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)]
        exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hmn) hM0.le
      tendsto_abs_atTop := by
        have heq : (fun k : ℤ ↦ |M * (k : ℝ)|) = fun k : ℤ ↦ M * (k.natAbs : ℝ) := by
          ext k
          rw [abs_mul, abs_of_pos hM0, abs_intCast_eq_natAbs_cast]
        rw [heq]
        exact tendsto_natAbs_cocompact.const_mul_atTop hM0
      exists_upper_isBigO := ⟨1, one_pos, by
        rw [Asymptotics.isBigO_iff]
        refine ⟨M, Eventually.of_forall fun k ↦ ?_⟩
        rw [Real.rpow_one, Real.norm_eq_abs, Real.norm_of_nonneg (Nat.cast_nonneg _), abs_mul,
          abs_of_pos hM0, abs_intCast_eq_natAbs_cast]⟩
      exists_lower_bound := ⟨1, one_pos, M, hM0, Eventually.of_forall fun k ↦ by
        rw [Real.rpow_one, abs_mul, abs_of_pos hM0, abs_intCast_eq_natAbs_cast]⟩
      differentiableOn_horizontalStrip := fun k ↦ ⟨1, one_pos, hd.mono fun z hz ↦ by
        rw [TauCeti.Complex.HadamardThreeLines.mem_verticalStrip_iff]
        exact hz.1⟩
      exists_horizontal_bound := by
        refine ⟨A + 1, by linarith, C * (2 * M) ^ A, by positivity, fun k hk σ hσ ↦ ?_⟩
        have hk1 : (1 : ℝ) ≤ (k.natAbs : ℝ) := Nat.one_le_cast.mpr (Int.natAbs_pos.mpr hk)
        have him : T₀ ≤ |((σ : ℂ) + (M * (k : ℝ) : ℝ) * I).im| := by
          have : |M * (k : ℝ)| = M * (k.natAbs : ℝ) := by
            rw [abs_mul, abs_of_pos hM0, abs_intCast_eq_natAbs_cast]
          simp only [add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero,
            add_zero, zero_add]
          rw [this]
          nlinarith
        have hre : ((σ : ℂ) + (M * (k : ℝ) : ℝ) * I).re ∈ Icc a b := by
          simpa using Ioo_subset_Icc_self hσ
        have hb := hbound ((σ : ℂ) + (M * (k : ℝ) : ℝ) * I) hre him
        have h1im : 1 + |M * (k : ℝ)| ≤ 2 * M * (k.natAbs : ℝ) := by
          rw [abs_mul, abs_of_pos hM0, abs_intCast_eq_natAbs_cast]
          nlinarith
        have hpow1 : (1 + |M * (k : ℝ)|) ^ A ≤ (2 * M) ^ A * (k.natAbs : ℝ) ^ A := by
          calc
            (1 + |M * (k : ℝ)|) ^ A ≤ (2 * M * (k.natAbs : ℝ)) ^ A :=
              Real.rpow_le_rpow (by positivity) h1im hA
            _ = (2 * M) ^ A * (k.natAbs : ℝ) ^ A :=
              Real.mul_rpow (by positivity) (Nat.cast_nonneg _)
        have hpow2 : (k.natAbs : ℝ) ^ A ≤ (k.natAbs : ℝ) ^ (A + 1) :=
          Real.rpow_le_rpow_of_exponent_le hk1 (by linarith)
        simp only [add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero,
          add_zero, zero_add] at hb
        calc
          ‖f ((σ : ℂ) + (M * (k : ℝ) : ℝ) * I)‖ ≤ C * (1 + |M * (k : ℝ)|) ^ A := hb
          _ ≤ C * ((2 * M) ^ A * (k.natAbs : ℝ) ^ A) := mul_le_mul_of_nonneg_left hpow1 hC.le
          _ = C * (2 * M) ^ A * (k.natAbs : ℝ) ^ A := by ring
          _ ≤ C * (2 * M) ^ A * (k.natAbs : ℝ) ^ (A + 1) :=
            mul_le_mul_of_nonneg_left hpow2 (by positivity)
      exists_vertical_lines := by
        refine ⟨(b - a) / 6, (b - a) / 3, by linarith, by linarith, by linarith, ?_, ?_⟩
        · apply HasPolynomialGrowthOnLine.of_hasVerticalStripGrowth hg
          have hline : Continuous (fun t : ℝ ↦ ((a + (b - a) / 6 : ℝ) : ℂ) + t * I) :=
            continuous_const.add (continuous_ofReal.mul continuous_const)
          exact hd.continuousOn.comp_continuous hline fun t ↦ by
            rw [TauCeti.Complex.HadamardThreeLines.mem_verticalStrip_iff]
            simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
              sub_zero, add_zero]
            exact ⟨by linarith, by linarith⟩
        · apply HasPolynomialGrowthOnLine.of_hasVerticalStripGrowth hg
          have hline : Continuous (fun t : ℝ ↦ ((b - (b - a) / 3 : ℝ) : ℂ) + t * I) :=
            continuous_const.add (continuous_ofReal.mul continuous_const)
          exact hd.continuousOn.comp_continuous hline fun t ↦ by
            rw [TauCeti.Complex.HadamardThreeLines.mem_verticalStrip_iff]
            simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
              sub_zero, add_zero]
            exact ⟨by linarith, by linarith⟩ }

/-! ### 2. Asymptotic Vanishing of Horizontal Integrals -/

private lemma intervalIntegrable_of_continuousOn_Ioo_bounded {E : Type*} [NormedAddCommGroup E]
    {g : ℝ → E} {a' b' M : ℝ} (hab' : a' ≤ b')
    (hcont : ContinuousOn g (Ioo a' b')) (hbound : ∀ σ ∈ Ioo a' b', ‖g σ‖ ≤ M) :
    IntervalIntegrable g volume a' b' := by
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hab']
  have hmeas : AEStronglyMeasurable g (volume.restrict (Ioo a' b')) :=
    hcont.aestronglyMeasurable measurableSet_Ioo
  have hfin : volume (Ioo a' b') < ⊤ := by
    rw [Real.volume_Ioo]
    exact ENNReal.ofReal_lt_top
  refine Integrable.mono' (integrableOn_const (C := max M 0) (hs := hfin.ne)) hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with σ hσ
  exact (hbound σ hσ).trans (le_max_left M 0)

private lemma integral_norm_le_of_continuousOn_Ioo_bounded {g : ℝ → ℂ} {a' b' M : ℝ}
    (hab' : a' ≤ b')
    (hcont : ContinuousOn g (Ioo a' b')) (hbound : ∀ σ ∈ Ioo a' b', ‖g σ‖ ≤ M) :
    ∫ σ in a'..b', ‖g σ‖ ≤ (b' - a') * M := by
  rw [intervalIntegral.integral_of_le hab', MeasureTheory.integral_Ioc_eq_integral_Ioo]
  have hint : IntegrableOn (fun σ ↦ ‖g σ‖) (Ioo a' b') volume :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hab').mp
      (intervalIntegrable_of_continuousOn_Ioo_bounded hab' hcont.norm fun σ hσ ↦ by
        rw [Real.norm_of_nonneg (norm_nonneg _)]
        exact hbound σ hσ)
  have hfin : volume (Ioo a' b') < ⊤ := by
    rw [Real.volume_Ioo]
    exact ENNReal.ofReal_lt_top
  calc
    ∫ σ in Ioo a' b', ‖g σ‖ ≤ ∫ _ in Ioo a' b', M :=
      MeasureTheory.setIntegral_mono_on hint (integrableOn_const (hs := hfin.ne))
        measurableSet_Ioo hbound
    _ = (b' - a') * M := by
      rw [MeasureTheory.setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioo,
        ENNReal.toReal_ofReal (sub_nonneg.mpr hab')]

/-- General horizontal contour vanishing theorem under a direct polynomial bound
`‖f (σ + T k * I)‖ ≤ A * (1 + |T k|) ^ β` along a sequence with `|T k| → +∞`: for any
`Φ` uniformly Schwartz on `verticalStrip (a - ε) (b + ε)` (`ε > 0`) and any subinterval
`[a', b'] ⊆ [a, b]`, the horizontal norm integrals vanish as `|k| → ∞`. -/
theorem tendsto_horizontalIntegral_norm_mul_zero_of_rpow_bound
    {f Φ : ℂ → ℂ} {a b a' b' ε : ℝ} {T : ℤ → ℝ}
    (ha' : a ≤ a') (hab' : a' ≤ b') (hb' : b' ≤ b) (hε : 0 < ε)
    (hΦ : IsUniformSchwartzOnStrip Φ (a - ε) (b + ε))
    (hT_top : Tendsto (fun k : ℤ ↦ |T k|) (cocompact ℤ) atTop)
    (hcont : ∀ᶠ k : ℤ in cocompact ℤ, ContinuousOn (fun σ : ℝ ↦ f (σ + T k * I)) (Ioo a b))
    (hbound : ∃ β : ℝ, 0 ≤ β ∧ ∃ A : ℝ, 0 < A ∧
      ∀ᶠ k : ℤ in cocompact ℤ, ∀ σ ∈ Ioo a b, ‖f (σ + T k * I)‖ ≤ A * (1 + |T k|) ^ β) :
    Tendsto (fun k : ℤ ↦ ∫ σ in a'..b', ‖f (σ + T k * I) * Φ (σ + T k * I)‖)
      (cocompact ℤ) (𝓝 0) := by
  obtain ⟨β, _, A, hA, hfb⟩ := hbound
  obtain ⟨C, hC, hΦb⟩ :=
    hΦ.exists_rpow_decay (a' := a) (b' := b) (by linarith) (by linarith) (β + 1)
  have hupper : Tendsto (fun k : ℤ ↦ (b' - a') * (A * C) * (1 + |T k|)⁻¹) (cocompact ℤ) (𝓝 0) := by
    have h1 : Tendsto (fun k : ℤ ↦ 1 + |T k|) (cocompact ℤ) atTop :=
      tendsto_atTop_add_const_left _ 1 hT_top
    have hinv : Tendsto (fun k : ℤ ↦ (1 + |T k|)⁻¹) (cocompact ℤ) (𝓝 0) :=
      tendsto_inv_atTop_zero.comp h1
    simpa only [mul_zero] using hinv.const_mul ((b' - a') * (A * C))
  refine squeeze_zero' ?_ ?_ hupper
  · exact Eventually.of_forall fun k ↦
      intervalIntegral.integral_nonneg hab' fun σ _ ↦ norm_nonneg _
  · filter_upwards [hcont, hfb] with k hck hbk
    have hcontΦ : ContinuousOn (fun σ : ℝ ↦ Φ (σ + T k * I)) (Ioo a' b') := by
      have hline : Continuous (fun σ : ℝ ↦ (σ : ℂ) + T k * I) :=
        continuous_ofReal.add continuous_const
      refine hΦ.continuousOn.comp hline.continuousOn fun σ hσ ↦ ?_
      rw [TauCeti.Complex.HadamardThreeLines.mem_verticalStrip_iff]
      simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
        sub_zero, add_zero]
      exact ⟨by linarith [hσ.1], by linarith [hσ.2]⟩
    have hsub : Ioo a' b' ⊆ Ioo a b := Ioo_subset_Ioo ha' hb'
    have hprod_cont : ContinuousOn (fun σ : ℝ ↦ f (σ + T k * I) * Φ (σ + T k * I)) (Ioo a' b') :=
      (hck.mono hsub).mul hcontΦ
    have hprod_bound : ∀ σ ∈ Ioo a' b',
        ‖f (σ + T k * I) * Φ (σ + T k * I)‖ ≤ A * C * (1 + |T k|)⁻¹ := by
      intro σ hσ
      have hσab : σ ∈ Ioo a b := hsub hσ
      have h1pos : 0 < 1 + |T k| := by positivity
      calc
        ‖f (σ + T k * I) * Φ (σ + T k * I)‖
            = ‖f (σ + T k * I)‖ * ‖Φ (σ + T k * I)‖ := norm_mul _ _
        _ ≤ (A * (1 + |T k|) ^ β) * (C * (1 + |T k|) ^ (-(β + 1))) :=
          mul_le_mul (hbk σ hσab) (hΦb σ (Ioo_subset_Icc_self hσab) (T k))
            (norm_nonneg _) (by positivity)
        _ = A * C * ((1 + |T k|) ^ β * (1 + |T k|) ^ (-(β + 1))) := by ring
        _ = A * C * (1 + |T k|) ^ (β + -(β + 1)) := by rw [← Real.rpow_add h1pos]
        _ = A * C * (1 + |T k|)⁻¹ := by
          have : β + -(β + 1) = (-1 : ℝ) := by ring
          rw [this, Real.rpow_neg_one]
    calc
      ∫ σ in a'..b', ‖f (σ + T k * I) * Φ (σ + T k * I)‖
          ≤ (b' - a') * (A * C * (1 + |T k|)⁻¹) :=
        integral_norm_le_of_continuousOn_Ioo_bounded hab' hprod_cont hprod_bound
      _ = (b' - a') * (A * C) * (1 + |T k|)⁻¹ := by ring

/-- Complex horizontal contour integral vanishing under a polynomial bound in `|T k|`. -/
theorem tendsto_horizontalIntegral_mul_zero_of_rpow_bound
    {f Φ : ℂ → ℂ} {a b a' b' ε : ℝ} {T : ℤ → ℝ}
    (ha' : a ≤ a') (hab' : a' ≤ b') (hb' : b' ≤ b) (hε : 0 < ε)
    (hΦ : IsUniformSchwartzOnStrip Φ (a - ε) (b + ε))
    (hT_top : Tendsto (fun k : ℤ ↦ |T k|) (cocompact ℤ) atTop)
    (hcont : ∀ᶠ k : ℤ in cocompact ℤ, ContinuousOn (fun σ : ℝ ↦ f (σ + T k * I)) (Ioo a b))
    (hbound : ∃ β : ℝ, 0 ≤ β ∧ ∃ A : ℝ, 0 < A ∧
      ∀ᶠ k : ℤ in cocompact ℤ, ∀ σ ∈ Ioo a b, ‖f (σ + T k * I)‖ ≤ A * (1 + |T k|) ^ β) :
    Tendsto (fun k : ℤ ↦ ∫ σ in a'..b', f (σ + T k * I) * Φ (σ + T k * I))
      (cocompact ℤ) (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _)
    (fun k ↦ intervalIntegral.norm_integral_le_integral_norm hab')
    (tendsto_horizontalIntegral_norm_mul_zero_of_rpow_bound
      ha' hab' hb' hε hΦ hT_top hcont hbound)

namespace IsSlowGrowthWitness

variable {f Φ : ℂ → ℂ} {a b ε : ℝ} {T : ℤ → ℝ}

/-- Horizontal norm integrals of `f * Φ` over any subinterval `[a', b'] ⊆ [a, b]` vanish as
`|k| → ∞` along a slow-growth witness `T`. -/
theorem tendsto_horizontalIntegral_subinterval_norm_mul_zero
    (hT : IsSlowGrowthWitness f a b T)
    {a' b' : ℝ} (ha' : a ≤ a') (hab' : a' ≤ b') (hb' : b' ≤ b)
    (hε : 0 < ε) (hΦ : IsUniformSchwartzOnStrip Φ (a - ε) (b + ε)) :
    Tendsto (fun k : ℤ ↦ ∫ σ in a'..b', ‖f (σ + T k * I) * Φ (σ + T k * I)‖)
      (cocompact ℤ) (𝓝 0) := by
  obtain ⟨β', hβ', A', hA', hfb⟩ := hT.exists_horizontal_bound_in_T
  exact tendsto_horizontalIntegral_norm_mul_zero_of_rpow_bound ha' hab' hb' hε hΦ
    hT.tendsto_abs_atTop (Eventually.of_forall hT.continuousOn_horizontalSegment)
    ⟨β', hβ'.le, A', hA', hfb⟩

/-- Complex horizontal contour integrals of `f * Φ` over any subinterval `[a', b'] ⊆ [a, b]`
vanish as `|k| → ∞` along a slow-growth witness `T`. -/
theorem tendsto_horizontalIntegral_subinterval_mul_zero
    (hT : IsSlowGrowthWitness f a b T)
    {a' b' : ℝ} (ha' : a ≤ a') (hab' : a' ≤ b') (hb' : b' ≤ b)
    (hε : 0 < ε) (hΦ : IsUniformSchwartzOnStrip Φ (a - ε) (b + ε)) :
    Tendsto (fun k : ℤ ↦ ∫ σ in a'..b', f (σ + T k * I) * Φ (σ + T k * I))
      (cocompact ℤ) (𝓝 0) := by
  obtain ⟨β', hβ', A', hA', hfb⟩ := hT.exists_horizontal_bound_in_T
  exact tendsto_horizontalIntegral_mul_zero_of_rpow_bound ha' hab' hb' hε hΦ
    hT.tendsto_abs_atTop (Eventually.of_forall hT.continuousOn_horizontalSegment)
    ⟨β', hβ'.le, A', hA', hfb⟩

/-- Main horizontal vanishing theorem: for a meromorphic function `f` with slow-growth witness
`T` on `verticalStrip a b` and `Φ` holomorphic and uniformly Schwartz on
`verticalStrip (a - ε) (b + ε)` (`ε > 0`), the horizontal norm integrals over `[a, b]` vanish
as `|k| → ∞`. -/
theorem tendsto_horizontalIntegral_norm_mul_zero
    (hT : IsSlowGrowthWitness f a b T)
    (hε : 0 < ε) (hΦ : IsUniformSchwartzOnStrip Φ (a - ε) (b + ε)) :
    Tendsto (fun k : ℤ ↦ ∫ σ in a..b, ‖f (σ + T k * I) * Φ (σ + T k * I)‖)
      (cocompact ℤ) (𝓝 0) :=
  hT.tendsto_horizontalIntegral_subinterval_norm_mul_zero le_rfl hT.hab.le le_rfl hε hΦ

/-- The complex horizontal integrals `∫ σ in a..b, f (σ + T k * I) * Φ (σ + T k * I)` vanish
as `|k| → ∞`. -/
theorem tendsto_horizontalIntegral_mul_zero
    (hT : IsSlowGrowthWitness f a b T)
    (hε : 0 < ε) (hΦ : IsUniformSchwartzOnStrip Φ (a - ε) (b + ε)) :
    Tendsto (fun k : ℤ ↦ ∫ σ in a..b, f (σ + T k * I) * Φ (σ + T k * I))
      (cocompact ℤ) (𝓝 0) :=
  hT.tendsto_horizontalIntegral_subinterval_mul_zero le_rfl hT.hab.le le_rfl hε hΦ

/-- Parametrized horizontal segment contour integrals (compatible with
`Complex.smul_integral_lineMap_of_im_eq`) vanish as `|k| → ∞` on any subinterval
`[a', b'] ⊆ [a, b]`. -/
theorem tendsto_horizontalLineMapIntegral_mul_zero
    (hT : IsSlowGrowthWitness f a b T)
    {a' b' : ℝ} (ha' : a ≤ a') (hab' : a' ≤ b') (hb' : b' ≤ b)
    (hε : 0 < ε) (hΦ : IsUniformSchwartzOnStrip Φ (a - ε) (b + ε)) :
    Tendsto
      (fun k : ℤ ↦
        (((b' : ℂ) + T k * I) - ((a' : ℂ) + T k * I)) •
          ∫ t in (0 : ℝ)..1,
            (fun s ↦ f s * Φ s)
              (AffineMap.lineMap ((a' : ℂ) + T k * I) ((b' : ℂ) + T k * I) t))
      (cocompact ℤ) (𝓝 0) := by
  have heq :
      (fun k : ℤ ↦
        (((b' : ℂ) + T k * I) - ((a' : ℂ) + T k * I)) •
          ∫ t in (0 : ℝ)..1,
            (fun s ↦ f s * Φ s)
              (AffineMap.lineMap ((a' : ℂ) + T k * I) ((b' : ℂ) + T k * I) t)) =
      fun k : ℤ ↦ ∫ σ in a'..b', f (σ + T k * I) * Φ (σ + T k * I) := by
    ext k
    have him : ((a' : ℂ) + T k * I).im = ((b' : ℂ) + T k * I).im := by simp
    simpa using Complex.smul_integral_lineMap_of_im_eq (fun s ↦ f s * Φ s) him
  rw [heq]
  exact hT.tendsto_horizontalIntegral_subinterval_mul_zero ha' hab' hb' hε hΦ

/-- Two-sided symmetric horizontal vanishing along both `σ - i T_k` and `σ + i T_k` when both
`T` and `-T` witness slow growth of `f` on `verticalStrip a b`. -/
theorem tendsto_horizontalIntegral_norm_mul_pm_zero
    (hT : IsSlowGrowthWitness f a b T)
    (hTneg : IsSlowGrowthWitness f a b (fun k ↦ -T k))
    (hε : 0 < ε) (hΦ : IsUniformSchwartzOnStrip Φ (a - ε) (b + ε)) :
    Tendsto (fun k : ℤ ↦ ∫ σ in a..b, ‖f (σ - T k * I) * Φ (σ - T k * I)‖)
        (cocompact ℤ) (𝓝 0) ∧
      Tendsto (fun k : ℤ ↦ ∫ σ in a..b, ‖f (σ + T k * I) * Φ (σ + T k * I)‖)
        (cocompact ℤ) (𝓝 0) := by
  refine ⟨?_, hT.tendsto_horizontalIntegral_norm_mul_zero hε hΦ⟩
  have hneg := hTneg.tendsto_horizontalIntegral_norm_mul_zero hε hΦ
  simpa only [ofReal_neg, neg_mul, ← sub_eq_add_neg] using hneg

/-- Two-sided symmetric horizontal vanishing along `σ ± i T_k` for any odd witnessing sequence
`T (-k) = -T k`. -/
theorem tendsto_horizontalIntegral_norm_mul_pm_zero_of_odd
    (hT : IsSlowGrowthWitness f a b T)
    (hodd : ∀ k : ℤ, T (-k) = -T k)
    (hε : 0 < ε) (hΦ : IsUniformSchwartzOnStrip Φ (a - ε) (b + ε)) :
    Tendsto (fun k : ℤ ↦ ∫ σ in a..b, ‖f (σ - T k * I) * Φ (σ - T k * I)‖)
        (cocompact ℤ) (𝓝 0) ∧
      Tendsto (fun k : ℤ ↦ ∫ σ in a..b, ‖f (σ + T k * I) * Φ (σ + T k * I)‖)
        (cocompact ℤ) (𝓝 0) :=
  hT.tendsto_horizontalIntegral_norm_mul_pm_zero (hT.neg_sequence_of_odd hodd) hε hΦ

/-- Specialization of horizontal vanishing to `k → +∞`. -/
theorem tendsto_horizontalIntegral_norm_mul_atTop
    (hT : IsSlowGrowthWitness f a b T)
    (hε : 0 < ε) (hΦ : IsUniformSchwartzOnStrip Φ (a - ε) (b + ε)) :
    Tendsto (fun k : ℤ ↦ ∫ σ in a..b, ‖f (σ + T k * I) * Φ (σ + T k * I)‖) atTop (𝓝 0) :=
  (hT.tendsto_horizontalIntegral_norm_mul_zero hε hΦ).mono_left atTop_le_cocompact_int

/-- Specialization of horizontal vanishing to `k → -∞`. -/
theorem tendsto_horizontalIntegral_norm_mul_atBot
    (hT : IsSlowGrowthWitness f a b T)
    (hε : 0 < ε) (hΦ : IsUniformSchwartzOnStrip Φ (a - ε) (b + ε)) :
    Tendsto (fun k : ℤ ↦ ∫ σ in a..b, ‖f (σ + T k * I) * Φ (σ + T k * I)‖) atBot (𝓝 0) :=
  (hT.tendsto_horizontalIntegral_norm_mul_zero hε hΦ).mono_left atBot_le_cocompact_int

/-- Bridge to asymptotic residue calculus: there exist `0 < ε₁ < ε₂ < (b - a) / 2` such that
`f` has no poles on the vertical lines `a + ε₁ + i ℝ` and `b - ε₂ + i ℝ`, and `f * Φ` is
Lebesgue integrable along both vertical lines. -/
theorem exists_integrable_vertical_lines
    (hT : IsSlowGrowthWitness f a b T)
    (hε : 0 < ε) (hΦ : IsUniformSchwartzOnStrip Φ (a - ε) (b + ε)) :
    ∃ ε₁ ε₂ : ℝ, 0 < ε₁ ∧ ε₁ < ε₂ ∧ ε₂ < (b - a) / 2 ∧
      (∀ t : ℝ, 0 ≤ meromorphicOrderAt f ((a + ε₁ : ℝ) + t * I)) ∧
      (∀ t : ℝ, 0 ≤ meromorphicOrderAt f ((b - ε₂ : ℝ) + t * I)) ∧
      Integrable (fun t : ℝ ↦ f ((a + ε₁ : ℝ) + t * I) * Φ ((a + ε₁ : ℝ) + t * I)) ∧
      Integrable (fun t : ℝ ↦ f ((b - ε₂ : ℝ) + t * I) * Φ ((b - ε₂ : ℝ) + t * I)) := by
  obtain ⟨ε₁, ε₂, hε₁, hε₁₂, hε₂, hL, hR, hLp, hRp⟩ := hT.exists_pole_free_vertical_lines
  have hΦab : IsUniformSchwartzOnStrip Φ a b := hΦ.mono (by linarith) (by linarith)
  refine ⟨ε₁, ε₂, hε₁, hε₁₂, hε₂, hLp, hRp,
    integrable_mul_of_hasPolynomialGrowthOnLine (by linarith) (by linarith) hL hΦab,
    integrable_mul_of_hasPolynomialGrowthOnLine (by linarith) (by linarith) hR hΦab⟩

end IsSlowGrowthWitness

end Complex
