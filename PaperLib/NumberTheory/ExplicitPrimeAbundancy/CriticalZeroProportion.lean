/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.ExplicitPrimeAbundancy.CriticalZeroCount

/-!
# Critical-Line Zero Proportions and Multiplicity Bridges

This module builds on `PaperLib.NumberTheory.ExplicitPrimeAbundancy.CriticalZeroCount` to
develop unconditional ratio bounds, denominator-free proportion criteria, general
positive-proportion counting consequences, and direct `completedRiemannZeta` / `riemannZeta`
analytic vanishing-order identities for `ExplicitPrimeAbundancy.HasCriticalLineZeroProportion`,
proved strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Unconditional ratio bounds, criteria, and sharpness**: nonpositive zero-ratio evaluation,
   `[0, 1]` enclosure of `liminf_{T → ∞} N₀(T) / N(T)`, denominator-free eventual characterization
   of `HasCriticalLineZeroProportion α`, eventual upper-ratio refutation criterion, and the sharp
   upper obstruction `¬ HasCriticalLineZeroProportion α` for every `α > 1`.
2. **General positive-proportion consequences**: for any real threshold `α` satisfying
   `HasCriticalLineZeroProportion α`, eventual counting lower bounds `β * N(T) ≤ N₀(T)` (for all
   `β < α`) and `(α - ε) * N(T) ≤ N₀(T)` (for all `ε > 0`); and whenever `0 < α`, divergence
   `N₀(T) → ∞`, eventual strict positivity `0 < N₀(T)`, and existence of critical-line zeros of
   `completedRiemannZeta` and `riemannZeta` of arbitrarily large ordinate `Im ρ > T₀`.
3. **Direct `completedRiemannZeta` and `riemannZeta` multiplicity bridges**: equality of
   `analyticOrderNatAt completedRiemannZeta ρ` and `analyticOrderNatAt riemannZeta ρ` away from the
   real axis (`Im ρ ≠ 0`), direct `riemannZeta` multiplicity-sum formulas for `zetaZeroCount T` and
   `zetaCriticalZeroCount T`, and an exact `liminf` equivalence for
   `HasCriticalLineZeroProportion α` stated purely in terms of `analyticOrderNatAt riemannZeta`.

## Main declarations

- `PaperLib.NumberTheory.RiemannZeta.zetaCriticalZeroCount_div_zetaZeroCount_of_nonpos`,
  `PaperLib.NumberTheory.RiemannZeta.liminf_zetaCriticalZeroCount_div_mem_Icc`,
  `PaperLib.NumberTheory.RiemannZeta.hasCriticalLineZeroProportion_of_eventually_mul_le`,
  `PaperLib.NumberTheory.RiemannZeta.not_hasCriticalLineZeroProportion_of_eventually_div_le`,
  `PaperLib.NumberTheory.RiemannZeta.not_hasCriticalLineZeroProportion_of_one_lt`
- `PaperLib.NumberTheory.RiemannZeta.eventually_zetaCriticalZeroCount_ge_mul_of_lt`,
  `PaperLib.NumberTheory.RiemannZeta.eventually_zetaCriticalZeroCount_ge_mul_sub`,
  `PaperLib.NumberTheory.RiemannZeta.tendsto_zetaCriticalZeroCount_atTop`,
  `PaperLib.NumberTheory.RiemannZeta.eventually_pos_zetaCriticalZeroCount`,
  `PaperLib.NumberTheory.RiemannZeta.exists_completedRiemannZeta_criticalLine_zero_im_gt`,
  `PaperLib.NumberTheory.RiemannZeta.exists_riemannZeta_criticalLine_zero_im_gt`
- `PaperLib.NumberTheory.RiemannZeta.analyticOrderNatAt_completedRiemannZeta_eq_riemannZeta`,
  `PaperLib.NumberTheory.RiemannZeta.zetaZeroCount_eq_finsum_riemannZeta`,
  `PaperLib.NumberTheory.RiemannZeta.zetaZeroCount_eq_finsum_strip_riemannZeta`,
  `PaperLib.NumberTheory.RiemannZeta.zetaCriticalZeroCount_eq_finsum_riemannZeta`,
  `PaperLib.NumberTheory.RiemannZeta.hasCriticalLineZeroProportion_iff_riemannZeta_liminf`

## References

- E. C. Titchmarsh, *The Theory of the Riemann Zeta-Function*, 2nd ed., rev. D. R. Heath-Brown,
  Oxford University Press, 1986.
- H. L. Montgomery and R. C. Vaughan, *Multiplicative Number Theory I: Classical Theory*,
  Cambridge University Press, 2006.
- G. Tenenbaum, *Introduction to Analytic and Probabilistic Number Theory*, 3rd ed.,
  American Mathematical Society, 2015.
-/

open Complex Real Set Filter Topology

namespace PaperLib.NumberTheory.RiemannZeta

/-! ### 1. Unconditional Ratio Bounds, Criteria, and Sharpness -/

section RatioBoundsAndCriteria

/-- On the nonpositive half-line `T ≤ 0`, `zetaCriticalZeroCount T = 0`, so the critical-line zero
ratio evaluates to `0`. -/
public theorem zetaCriticalZeroCount_div_zetaZeroCount_of_nonpos {T : ℝ} (hT : T ≤ 0) :
    (ExplicitPrimeAbundancy.zetaCriticalZeroCount T : ℝ) /
      ExplicitPrimeAbundancy.zetaZeroCount T = 0 := by
  rw [ExplicitPrimeAbundancy.zetaCriticalZeroCount_of_nonpos hT, Nat.cast_zero, zero_div]

/-- Unconditional enclosure of the asymptotic critical-line zero proportion under standard Lean
axioms: `liminf_{T → ∞} (N₀(T) / N(T)) ∈ [0, 1]`. -/
public theorem liminf_zetaCriticalZeroCount_div_mem_Icc :
    Filter.liminf
        (fun T : ℝ ↦
          (ExplicitPrimeAbundancy.zetaCriticalZeroCount T : ℝ) /
            ExplicitPrimeAbundancy.zetaZeroCount T)
        atTop ∈
      Icc (0 : ℝ) 1 := by
  refine ⟨(ExplicitPrimeAbundancy.hasCriticalLineZeroProportion_def 0).mp
    ExplicitPrimeAbundancy.hasCriticalLineZeroProportion_zero, ?_⟩
  refine Filter.liminf_le_of_le ExplicitPrimeAbundancy.isBoundedUnder_ge_zetaCriticalZeroCount_div
    fun b hb ↦ ?_
  obtain ⟨T, hT⟩ := hb.exists
  exact hT.trans (ExplicitPrimeAbundancy.zetaCriticalZeroCount_div_zetaZeroCount_mem_Icc T).2

/-- Denominator-free criterion for `HasCriticalLineZeroProportion α`: if for every `β < α`,
`β * N(T) ≤ N₀(T)` holds eventually as `T → ∞`, then `HasCriticalLineZeroProportion α` holds. -/
public theorem hasCriticalLineZeroProportion_of_eventually_mul_le {α : ℝ}
    (h : ∀ β : ℝ, β < α → ∀ᶠ T : ℝ in atTop,
      β * (ExplicitPrimeAbundancy.zetaZeroCount T : ℝ) ≤
        ExplicitPrimeAbundancy.zetaCriticalZeroCount T) :
    ExplicitPrimeAbundancy.HasCriticalLineZeroProportion α := by
  rw [ExplicitPrimeAbundancy.hasCriticalLineZeroProportion_iff]
  intro β hβ
  refine (ExplicitPrimeAbundancy.eventually_zetaZeroCount_pos.and (h β hβ)).mono
    fun T ⟨hpos, hmul⟩ ↦ ?_
  have hposR : (0 : ℝ) < ExplicitPrimeAbundancy.zetaZeroCount T := Nat.cast_pos.mpr hpos
  rwa [le_div_iff₀ hposR]

/-- Asymptotic upper-ratio refutation criterion: if `N₀(T) / N(T) ≤ γ` holds eventually along
`atTop` and `γ < α`, then `¬ HasCriticalLineZeroProportion α`. -/
public theorem not_hasCriticalLineZeroProportion_of_eventually_div_le {α γ : ℝ} (hlt : γ < α)
    (hev : ∀ᶠ T : ℝ in atTop,
      (ExplicitPrimeAbundancy.zetaCriticalZeroCount T : ℝ) /
        ExplicitPrimeAbundancy.zetaZeroCount T ≤ γ) :
    ¬ ExplicitPrimeAbundancy.HasCriticalLineZeroProportion α := by
  intro hα
  obtain ⟨β, hγβ, hβα⟩ := exists_between hlt
  have hge := (ExplicitPrimeAbundancy.hasCriticalLineZeroProportion_iff α).mp hα β hβα
  obtain ⟨T, hT_le, hT_ge⟩ := (hev.and hge).exists
  linarith

/-- Sharp upper obstruction: `HasCriticalLineZeroProportion α` fails for every `α > 1`, since
`liminf_{T → ∞} (N₀(T) / N(T)) ≤ 1`. -/
public theorem not_hasCriticalLineZeroProportion_of_one_lt {α : ℝ} (hα : 1 < α) :
    ¬ ExplicitPrimeAbundancy.HasCriticalLineZeroProportion α := by
  intro h
  have hle := (ExplicitPrimeAbundancy.hasCriticalLineZeroProportion_def α).mp h
  have h1 := liminf_zetaCriticalZeroCount_div_mem_Icc.2
  linarith

end RatioBoundsAndCriteria

/-! ### 2. General Positive-Proportion Consequences -/

section PositiveProportionConsequences

/-- If critical-line zero proportion `α` is achieved, then for every `β < α`, eventually
`β * N(T) ≤ N₀(T)` and `0 < N(T)` as `T → ∞`. -/
public theorem eventually_zetaCriticalZeroCount_ge_mul_of_lt {α β : ℝ}
    (h : ExplicitPrimeAbundancy.HasCriticalLineZeroProportion α) (hβ : β < α) :
    ∀ᶠ T : ℝ in atTop,
      β * (ExplicitPrimeAbundancy.zetaZeroCount T : ℝ) ≤
          ExplicitPrimeAbundancy.zetaCriticalZeroCount T ∧
        0 < ExplicitPrimeAbundancy.zetaZeroCount T := by
  have hrat := (ExplicitPrimeAbundancy.hasCriticalLineZeroProportion_iff α).mp h β hβ
  refine (hrat.and ExplicitPrimeAbundancy.eventually_zetaZeroCount_pos).mono
    fun T ⟨hdiv, hpos⟩ ↦ ⟨?_, hpos⟩
  have hposR : (0 : ℝ) < ExplicitPrimeAbundancy.zetaZeroCount T := Nat.cast_pos.mpr hpos
  calc β * (ExplicitPrimeAbundancy.zetaZeroCount T : ℝ)
      ≤ ((ExplicitPrimeAbundancy.zetaCriticalZeroCount T : ℝ) /
            ExplicitPrimeAbundancy.zetaZeroCount T) *
          ExplicitPrimeAbundancy.zetaZeroCount T :=
        mul_le_mul_of_nonneg_right hdiv hposR.le
    _ = ExplicitPrimeAbundancy.zetaCriticalZeroCount T :=
        ExplicitPrimeAbundancy.zetaCriticalZeroCount_div_zetaZeroCount_mul_self hpos

/-- If critical-line zero proportion `α` is achieved, then for every `ε > 0`, eventually
`(α - ε) * N(T) ≤ N₀(T)` and `0 < N(T)` as `T → ∞`. -/
public theorem eventually_zetaCriticalZeroCount_ge_mul_sub {α ε : ℝ}
    (h : ExplicitPrimeAbundancy.HasCriticalLineZeroProportion α) (hε : 0 < ε) :
    ∀ᶠ T : ℝ in atTop,
      (α - ε) * (ExplicitPrimeAbundancy.zetaZeroCount T : ℝ) ≤
          ExplicitPrimeAbundancy.zetaCriticalZeroCount T ∧
        0 < ExplicitPrimeAbundancy.zetaZeroCount T := by
  have hlt : α - ε < α := sub_lt_self α hε
  exact eventually_zetaCriticalZeroCount_ge_mul_of_lt h hlt

/-- Any positive critical-line zero proportion `0 < α` implies `zetaCriticalZeroCount T → ∞`
as `T → ∞`. -/
public theorem tendsto_zetaCriticalZeroCount_atTop {α : ℝ} (hα : 0 < α)
    (h : ExplicitPrimeAbundancy.HasCriticalLineZeroProportion α) :
    Tendsto ExplicitPrimeAbundancy.zetaCriticalZeroCount atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro M
  have hhalf_pos : 0 < α / 2 := half_pos hα
  have hmul := eventually_zetaCriticalZeroCount_ge_mul_of_lt h (half_lt_self hα)
  have hN := ExplicitPrimeAbundancy.tendsto_zetaZeroCount_atTop.eventually_ge_atTop
    (Nat.ceil ((M : ℝ) / (α / 2)))
  obtain ⟨T₀, hT₀⟩ := Filter.eventually_atTop.mp (hmul.and hN)
  refine ⟨T₀, fun T hT ↦ ?_⟩
  obtain ⟨⟨hle, _⟩, hge⟩ := hT₀ T hT
  have hceil : (M : ℝ) / (α / 2) ≤ (ExplicitPrimeAbundancy.zetaZeroCount T : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr hge)
  have hM : (M : ℝ) ≤ ExplicitPrimeAbundancy.zetaCriticalZeroCount T := by
    calc (M : ℝ) = (α / 2) * ((M : ℝ) / (α / 2)) := by field_simp [hhalf_pos.ne']
      _ ≤ (α / 2) * (ExplicitPrimeAbundancy.zetaZeroCount T : ℝ) :=
          mul_le_mul_of_nonneg_left hceil hhalf_pos.le
      _ ≤ ExplicitPrimeAbundancy.zetaCriticalZeroCount T := hle
  exact Nat.cast_le.mp hM

/-- Any positive critical-line zero proportion `0 < α` implies that `zetaCriticalZeroCount T` is
eventually strictly positive as `T → ∞`. -/
public theorem eventually_pos_zetaCriticalZeroCount {α : ℝ} (hα : 0 < α)
    (h : ExplicitPrimeAbundancy.HasCriticalLineZeroProportion α) :
    ∀ᶠ T : ℝ in atTop, 0 < ExplicitPrimeAbundancy.zetaCriticalZeroCount T := by
  have hev := (tendsto_zetaCriticalZeroCount_atTop hα h).eventually_ge_atTop 1
  exact hev.mono fun _ h1 ↦ h1

/-- Any positive critical-line zero proportion `0 < α` implies that `completedRiemannZeta` has
critical-line zeros of arbitrarily large ordinate: for every `T₀ : ℝ`, there exists `ρ : ℂ` with
`completedRiemannZeta ρ = 0`, `ρ.re = 1 / 2`, and `T₀ < ρ.im`. -/
public theorem exists_completedRiemannZeta_criticalLine_zero_im_gt {α : ℝ} (hα : 0 < α)
    (h : ExplicitPrimeAbundancy.HasCriticalLineZeroProportion α) (T₀ : ℝ) :
    ∃ ρ : ℂ, completedRiemannZeta ρ = 0 ∧ ρ.re = 1 / 2 ∧ T₀ < ρ.im := by
  set T₁ : ℝ := max T₀ 0
  have hev := (tendsto_zetaCriticalZeroCount_atTop hα h).eventually_gt_atTop
    (ExplicitPrimeAbundancy.zetaCriticalZeroCount T₁)
  obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp hev
  set T₂ : ℝ := max K (T₁ + 1)
  have hT₁₂ : T₁ ≤ T₂ := by
    have hstep : T₁ ≤ T₁ + 1 := by linarith
    exact hstep.trans (le_max_right K (T₁ + 1))
  have hlt : ExplicitPrimeAbundancy.zetaCriticalZeroCount T₁ <
      ExplicitPrimeAbundancy.zetaCriticalZeroCount T₂ := hK T₂ (le_max_left _ _)
  have hanal : AnalyticOnNhd ℂ TauCeti.LFunctions.zetaEntireCompletion Set.univ :=
    TauCeti.LFunctions.differentiable_zetaEntireCompletion.differentiableOn.analyticOnNhd
      isOpen_univ
  have hord0 : ∀ {ρ : ℂ}, TauCeti.LFunctions.zetaEntireCompletion ρ ≠ 0 →
      analyticOrderNatAt TauCeti.LFunctions.zetaEntireCompletion ρ = 0 := fun hρ ↦ by
    rw [analyticOrderNatAt, (hanal _ (Set.mem_univ _)).analyticOrderAt_eq_zero.mpr hρ,
      ENat.toNat_zero]
  have hfin : ∀ T : ℝ, (Function.support fun ρ : ℂ ↦ if ρ.re = 1 / 2 ∧ 0 < ρ.im ∧ ρ.im ≤ T then
      analyticOrderNatAt TauCeti.LFunctions.zetaEntireCompletion ρ else 0).Finite := fun T ↦ by
    refine (ExplicitPrimeAbundancy.finite_zeros_zetaEntireCompletion_strip T).subset
      fun ρ hρ ↦ ?_
    simp only [Function.mem_support, ne_eq] at hρ
    split_ifs at hρ with hcond
    · refine ⟨?_, ?_⟩
      · by_contra hne
        exact hρ (hord0 hne)
      · rw [abs_of_pos hcond.2.1]
        exact hcond.2.2
    · exact (hρ rfl).elim
  have hfin1 := hfin T₁
  have hfin2 := hfin T₂
  set U : Finset ℂ := hfin1.toFinset ∪ hfin2.toFinset
  set f₁ : ℂ → ℕ := fun ρ ↦ if ρ.re = 1 / 2 ∧ 0 < ρ.im ∧ ρ.im ≤ T₁ then
    analyticOrderNatAt TauCeti.LFunctions.zetaEntireCompletion ρ else 0
  set f₂ : ℂ → ℕ := fun ρ ↦ if ρ.re = 1 / 2 ∧ 0 < ρ.im ∧ ρ.im ≤ T₂ then
    analyticOrderNatAt TauCeti.LFunctions.zetaEntireCompletion ρ else 0
  have hsum1 : ExplicitPrimeAbundancy.zetaCriticalZeroCount T₁ = ∑ ρ ∈ U, f₁ ρ := by
    rw [ExplicitPrimeAbundancy.zetaCriticalZeroCount_eq T₁]
    exact finsum_eq_sum_of_support_subset _ fun x hx ↦
      Finset.mem_coe.mpr (Finset.mem_union_left _ (hfin1.mem_toFinset.mpr hx))
  have hsum2 : ExplicitPrimeAbundancy.zetaCriticalZeroCount T₂ = ∑ ρ ∈ U, f₂ ρ := by
    rw [ExplicitPrimeAbundancy.zetaCriticalZeroCount_eq T₂]
    exact finsum_eq_sum_of_support_subset _ fun x hx ↦
      Finset.mem_coe.mpr (Finset.mem_union_right _ (hfin2.mem_toFinset.mpr hx))
  rw [hsum1, hsum2] at hlt
  have hnot_le : ¬ ∀ ρ ∈ U, f₂ ρ ≤ f₁ ρ := fun hall ↦ (Finset.sum_le_sum hall).not_gt hlt
  push Not at hnot_le
  obtain ⟨ρ, _, hρ_lt⟩ := hnot_le
  dsimp only [f₁, f₂] at hρ_lt
  by_cases h1 : ρ.re = 1 / 2 ∧ 0 < ρ.im ∧ ρ.im ≤ T₁
  · have h2 : ρ.re = 1 / 2 ∧ 0 < ρ.im ∧ ρ.im ≤ T₂ := ⟨h1.1, h1.2.1, h1.2.2.trans hT₁₂⟩
    rw [ite_eq_left h1, ite_eq_left h2] at hρ_lt
    exact (lt_irrefl _ hρ_lt).elim
  · by_cases h2 : ρ.re = 1 / 2 ∧ 0 < ρ.im ∧ ρ.im ≤ T₂
    · rw [ite_eq_right h1, ite_eq_left h2] at hρ_lt
      have hξ : TauCeti.LFunctions.zetaEntireCompletion ρ = 0 := by
        by_contra hne
        rw [hord0 hne] at hρ_lt
        exact (lt_irrefl 0 hρ_lt).elim
      have him_gt : T₁ < ρ.im := by
        by_contra hle
        push Not at hle
        exact h1 ⟨h2.1, h2.2.1, hle⟩
      have hρ0 : ρ ≠ 0 := fun h0 ↦ by rw [h0, Complex.zero_re] at h2; norm_num at h2
      have hρ1 : ρ ≠ 1 := fun h1' ↦ by rw [h1', Complex.one_re] at h2; norm_num at h2
      rw [TauCeti.LFunctions.zetaEntireCompletion_eq_mul hρ0 hρ1] at hξ
      have hfac : ρ * (ρ - 1) ≠ 0 := mul_ne_zero hρ0 (sub_ne_zero.mpr hρ1)
      have hΛ : completedRiemannZeta ρ = 0 := (mul_eq_zero.mp hξ).resolve_left hfac
      exact ⟨ρ, hΛ, h2.1, lt_of_le_of_lt (le_max_left T₀ 0) him_gt⟩
    · rw [ite_eq_right h1, ite_eq_right h2] at hρ_lt
      exact (lt_irrefl 0 hρ_lt).elim

/-- Any positive critical-line zero proportion `0 < α` implies that `riemannZeta` has critical-line
zeros of arbitrarily large ordinate: for every `T₀ : ℝ`, there exists `ρ : ℂ` with
`riemannZeta ρ = 0`, `ρ.re = 1 / 2`, and `T₀ < ρ.im`. -/
public theorem exists_riemannZeta_criticalLine_zero_im_gt {α : ℝ} (hα : 0 < α)
    (h : ExplicitPrimeAbundancy.HasCriticalLineZeroProportion α) (T₀ : ℝ) :
    ∃ ρ : ℂ, riemannZeta ρ = 0 ∧ ρ.re = 1 / 2 ∧ T₀ < ρ.im := by
  obtain ⟨ρ, hΛ, hre, him⟩ := exists_completedRiemannZeta_criticalLine_zero_im_gt hα h T₀
  have hρ0 : ρ ≠ 0 := fun h0 ↦ by rw [h0, Complex.zero_re] at hre; norm_num at hre
  have hζ : riemannZeta ρ = 0 := by
    rw [riemannZeta_def_of_ne_zero hρ0, hΛ, zero_div]
  exact ⟨ρ, hζ, hre, him⟩

end PositiveProportionConsequences

/-! ### 3. Direct `completedRiemannZeta` and `riemannZeta` Multiplicity Bridges -/

section RiemannZetaMultiplicityBridges

/-- Away from the real axis (`ρ.im ≠ 0`), the archimedean factor `Gammaℝ` is analytic and
nonvanishing at `ρ`, so `completedRiemannZeta` and `riemannZeta` have identical analytic vanishing
order `analyticOrderNatAt` at `ρ`. -/
public theorem analyticOrderNatAt_completedRiemannZeta_eq_riemannZeta {ρ : ℂ} (hρ : ρ.im ≠ 0) :
    analyticOrderNatAt completedRiemannZeta ρ = analyticOrderNatAt riemannZeta ρ := by
  set U : Set ℂ := {z : ℂ | z.im ≠ 0}
  have hU_open : IsOpen U := isOpen_ne_fun Complex.continuous_im continuous_const
  have hρU : ρ ∈ U := hρ
  have hz0 : ∀ z ∈ U, z ≠ 0 := fun z hz h ↦ hz (by simp [h])
  have hz1 : ∀ z ∈ U, z ≠ 1 := fun z hz h ↦ hz (by simp [h])
  have hpole : ∀ z ∈ U, ∀ m : ℕ, z / 2 ≠ -(m : ℂ) := by
    intro z hz m hm
    exact hz (by simpa using congrArg Complex.im hm)
  have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
  have hG_eq : ∀ z : ℂ, Gammaℝ z =
      Complex.exp (Complex.log (π : ℂ) * (-z / 2)) * Complex.Gamma (z / 2) := by
    intro z
    rw [Gammaℝ_def, cpow_def_of_ne_zero hpi]
  have hG_diff : DifferentiableOn ℂ Gammaℝ U := by
    intro z hz
    refine DifferentiableAt.differentiableWithinAt ?_
    have hd1 : DifferentiableAt ℂ (fun w : ℂ ↦ Complex.exp (Complex.log (π : ℂ) * (-w / 2))) z :=
      Complex.differentiable_exp.differentiableAt.comp z
        ((differentiableAt_const _).mul (differentiableAt_id.neg.div_const (2 : ℂ)))
    have hd2 : DifferentiableAt ℂ (fun w : ℂ ↦ Complex.Gamma (w / 2)) z :=
      (Complex.differentiableAt_Gamma (z / 2) (hpole z hz)).comp z
        (differentiableAt_id.div_const (2 : ℂ))
    exact (hd1.mul hd2).congr_of_eventuallyEq (Eventually.of_forall hG_eq)
  have hG_anal : AnalyticAt ℂ Gammaℝ ρ := (hG_diff.analyticOnNhd hU_open) ρ hρU
  have hζ_diff : DifferentiableOn ℂ riemannZeta U :=
    differentiableOn_riemannZeta.mono fun z hz h1 ↦ hz1 z hz (Set.mem_singleton_iff.mp h1)
  have hζ_anal : AnalyticAt ℂ riemannZeta ρ := (hζ_diff.analyticOnNhd hU_open) ρ hρU
  have hG_ne : ∀ z ∈ U, Gammaℝ z ≠ 0 := by
    intro z hz
    rw [hG_eq z]
    exact mul_ne_zero (Complex.exp_ne_zero _) (Complex.Gamma_ne_zero (hpole z hz))
  have heq : completedRiemannZeta =ᶠ[𝓝 ρ] fun z ↦ Gammaℝ z * riemannZeta z := by
    filter_upwards [hU_open.mem_nhds hρU] with z hz
    rw [riemannZeta_def_of_ne_zero (hz0 z hz)]
    have hGz := hG_ne z hz
    field_simp [hGz]
  have hord : analyticOrderAt completedRiemannZeta ρ = analyticOrderAt riemannZeta ρ := by
    rw [analyticOrderAt_congr heq]
    change analyticOrderAt (Gammaℝ * riemannZeta) ρ = analyticOrderAt riemannZeta ρ
    rw [analyticOrderAt_mul hG_anal hζ_anal, hG_anal.analyticOrderAt_eq_zero.mpr (hG_ne ρ hρU),
      zero_add]
  simp only [analyticOrderNatAt, hord]

/-- Internal bridge from the entire completion `TauCeti.LFunctions.zetaEntireCompletion` to
`riemannZeta` away from the real axis (`ρ.im ≠ 0`). -/
private theorem analyticOrderNatAt_zetaEntireCompletion_eq_riemannZeta {ρ : ℂ} (hρ : ρ.im ≠ 0) :
    analyticOrderNatAt TauCeti.LFunctions.zetaEntireCompletion ρ =
      analyticOrderNatAt riemannZeta ρ := by
  have hρ0 : ρ ≠ 0 := fun h ↦ hρ (by simp [h])
  have hρ1 : ρ ≠ 1 := fun h ↦ hρ (by simp [h])
  have hp_an : AnalyticAt ℂ (fun z : ℂ ↦ z * (z - 1)) ρ :=
    analyticAt_id.mul (analyticAt_id.sub analyticAt_const)
  have hp_ne : ρ * (ρ - 1) ≠ 0 := mul_ne_zero hρ0 (sub_ne_zero.mpr hρ1)
  have hU_open : IsOpen ({0, 1}ᶜ : Set ℂ) :=
    (Set.toFinite ({0, 1} : Set ℂ)).isClosed.isOpen_compl
  have hcomp_diff : DifferentiableOn ℂ completedRiemannZeta ({0, 1}ᶜ : Set ℂ) := fun z hz ↦ by
    simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hz
    exact (differentiableAt_completedZeta hz.1 hz.2).differentiableWithinAt
  have hcomp_an : AnalyticAt ℂ completedRiemannZeta ρ :=
    hcomp_diff.analyticAt (hU_open.mem_nhds (by simp [hρ0, hρ1]))
  have heq : TauCeti.LFunctions.zetaEntireCompletion =ᶠ[𝓝 ρ]
      fun z : ℂ ↦ (z * (z - 1)) * completedRiemannZeta z := by
    filter_upwards [eventually_ne_nhds hρ0, eventually_ne_nhds hρ1] with z hz0 hz1
    exact TauCeti.LFunctions.zetaEntireCompletion_eq_mul hz0 hz1
  have hord : analyticOrderAt TauCeti.LFunctions.zetaEntireCompletion ρ =
      analyticOrderAt completedRiemannZeta ρ := by
    rw [analyticOrderAt_congr heq]
    change analyticOrderAt ((fun z : ℂ ↦ z * (z - 1)) * completedRiemannZeta) ρ =
      analyticOrderAt completedRiemannZeta ρ
    rw [analyticOrderAt_mul hp_an hcomp_an, hp_an.analyticOrderAt_eq_zero.mpr hp_ne, zero_add]
  have hnat : analyticOrderNatAt TauCeti.LFunctions.zetaEntireCompletion ρ =
      analyticOrderNatAt completedRiemannZeta ρ := by
    simp only [analyticOrderNatAt, hord]
  rw [hnat]
  exact analyticOrderNatAt_completedRiemannZeta_eq_riemannZeta hρ

/-- Unconditional identity expressing `zetaZeroCount T` directly via `analyticOrderNatAt
riemannZeta` on the upper ordinate strip `0 < ρ.im ∧ ρ.im ≤ T`. -/
public theorem zetaZeroCount_eq_finsum_riemannZeta (T : ℝ) :
    ExplicitPrimeAbundancy.zetaZeroCount T =
      ∑ᶠ ρ : ℂ, if 0 < ρ.im ∧ ρ.im ≤ T then analyticOrderNatAt riemannZeta ρ else 0 := by
  rw [ExplicitPrimeAbundancy.zetaZeroCount_eq]
  refine finsum_congr fun ρ ↦ ?_
  split_ifs with h
  · exact analyticOrderNatAt_zetaEntireCompletion_eq_riemannZeta h.1.ne'
  · rfl

/-- Unconditional identity expressing `zetaZeroCount T` directly as the multiplicity-weighted count
of zeros of `riemannZeta` in the open critical strip `0 < ρ.re < 1` with `0 < ρ.im ≤ T`. -/
public theorem zetaZeroCount_eq_finsum_strip_riemannZeta (T : ℝ) :
    ExplicitPrimeAbundancy.zetaZeroCount T =
      ∑ᶠ ρ : ℂ,
        if 0 < ρ.re ∧ ρ.re < 1 ∧ 0 < ρ.im ∧ ρ.im ≤ T then
          analyticOrderNatAt riemannZeta ρ
        else 0 := by
  rw [ExplicitPrimeAbundancy.zetaZeroCount_eq]
  have hanal : AnalyticOnNhd ℂ TauCeti.LFunctions.zetaEntireCompletion Set.univ :=
    TauCeti.LFunctions.differentiable_zetaEntireCompletion.differentiableOn.analyticOnNhd
      isOpen_univ
  refine finsum_congr fun ρ ↦ ?_
  by_cases him : 0 < ρ.im ∧ ρ.im ≤ T
  · by_cases hstrip : 0 < ρ.re ∧ ρ.re < 1
    · have hcond : 0 < ρ.re ∧ ρ.re < 1 ∧ 0 < ρ.im ∧ ρ.im ≤ T :=
        ⟨hstrip.1, hstrip.2, him.1, him.2⟩
      rw [ite_eq_left him, ite_eq_left hcond]
      exact analyticOrderNatAt_zetaEntireCompletion_eq_riemannZeta him.1.ne'
    · have hcond : ¬ (0 < ρ.re ∧ ρ.re < 1 ∧ 0 < ρ.im ∧ ρ.im ≤ T) :=
        fun hc ↦ hstrip ⟨hc.1, hc.2.1⟩
      rw [ite_eq_left him, ite_eq_right hcond]
      have hne : TauCeti.LFunctions.zetaEntireCompletion ρ ≠ 0 := fun h0 ↦
        hstrip ⟨(ExplicitPrimeAbundancy.zero_strip_of_zetaEntireCompletion_eq_zero h0).1,
          (ExplicitPrimeAbundancy.zero_strip_of_zetaEntireCompletion_eq_zero h0).2.1⟩
      rw [analyticOrderNatAt, (hanal ρ (Set.mem_univ ρ)).analyticOrderAt_eq_zero.mpr hne,
        ENat.toNat_zero]
  · have hcond : ¬ (0 < ρ.re ∧ ρ.re < 1 ∧ 0 < ρ.im ∧ ρ.im ≤ T) :=
      fun hc ↦ him hc.2.2
    rw [ite_eq_right him, ite_eq_right hcond]

/-- Unconditional identity expressing `zetaCriticalZeroCount T` directly as the
multiplicity-weighted count of zeros of `riemannZeta` on the critical line `ρ.re = 1 / 2` with
`0 < ρ.im ≤ T`. -/
public theorem zetaCriticalZeroCount_eq_finsum_riemannZeta (T : ℝ) :
    ExplicitPrimeAbundancy.zetaCriticalZeroCount T =
      ∑ᶠ ρ : ℂ,
        if ρ.re = 1 / 2 ∧ 0 < ρ.im ∧ ρ.im ≤ T then
          analyticOrderNatAt riemannZeta ρ
        else 0 := by
  rw [ExplicitPrimeAbundancy.zetaCriticalZeroCount_eq]
  refine finsum_congr fun ρ ↦ ?_
  split_ifs with h
  · exact analyticOrderNatAt_zetaEntireCompletion_eq_riemannZeta h.2.1.ne'
  · rfl

/-- Exact `liminf` characterization of `HasCriticalLineZeroProportion α` stated directly in terms
of the analytic vanishing orders `analyticOrderNatAt riemannZeta ρ` on the critical line
`ρ.re = 1 / 2` versus the open critical strip `0 < ρ.re < 1` for `0 < ρ.im ≤ T`. -/
public theorem hasCriticalLineZeroProportion_iff_riemannZeta_liminf (α : ℝ) :
    ExplicitPrimeAbundancy.HasCriticalLineZeroProportion α ↔
      α ≤
        Filter.liminf
          (fun T : ℝ ↦
            ((∑ᶠ ρ : ℂ,
                if ρ.re = 1 / 2 ∧ 0 < ρ.im ∧ ρ.im ≤ T then
                  analyticOrderNatAt riemannZeta ρ
                else 0 : ℕ) : ℝ) /
              (∑ᶠ ρ : ℂ,
                if 0 < ρ.re ∧ ρ.re < 1 ∧ 0 < ρ.im ∧ ρ.im ≤ T then
                  analyticOrderNatAt riemannZeta ρ
                else 0 : ℕ))
          atTop := by
  have hfun :
      (fun T : ℝ ↦
          ((∑ᶠ ρ : ℂ,
              if ρ.re = 1 / 2 ∧ 0 < ρ.im ∧ ρ.im ≤ T then
                analyticOrderNatAt riemannZeta ρ
              else 0 : ℕ) : ℝ) /
            (∑ᶠ ρ : ℂ,
              if 0 < ρ.re ∧ ρ.re < 1 ∧ 0 < ρ.im ∧ ρ.im ≤ T then
                analyticOrderNatAt riemannZeta ρ
              else 0 : ℕ)) =
        fun T : ℝ ↦
          (ExplicitPrimeAbundancy.zetaCriticalZeroCount T : ℝ) /
            ExplicitPrimeAbundancy.zetaZeroCount T := by
    funext T
    rw [← zetaCriticalZeroCount_eq_finsum_riemannZeta T,
      ← zetaZeroCount_eq_finsum_strip_riemannZeta T]
  rw [hfun, ExplicitPrimeAbundancy.hasCriticalLineZeroProportion_def]

end RiemannZetaMultiplicityBridges

end PaperLib.NumberTheory.RiemannZeta
