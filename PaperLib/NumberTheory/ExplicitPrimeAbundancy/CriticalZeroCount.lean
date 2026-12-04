module

public import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaZeroBounds
public import Mathlib.Topology.Algebra.Order.LiminfLimsup

import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Critical-Line Zero-Counting Function and Asymptotic Zero Proportions

This module builds on `ExplicitPrimeAbundancy.zetaZeroCount` and the explicit Backlund–Jensen
bounds in `ZetaZeroBounds` to define the critical-line zero-counting function
`zetaCriticalZeroCount`, prove the divergence `tendsto_zetaZeroCount_atTop`, and define the
asymptotic critical-line zero proportion predicate `HasCriticalLineZeroProportion`.

## Main declarations

- `ExplicitPrimeAbundancy.zetaCriticalZeroCount`, `zetaCriticalZeroCount_eq`,
  `zetaCriticalZeroCount_of_nonpos`, `zetaCriticalZeroCount_mono`,
  `zetaCriticalZeroCount_le_zetaZeroCount`, `zetaCriticalZeroCount_div_zetaZeroCount_mem_Icc`,
  `zetaCriticalZeroCount_div_zetaZeroCount_mul_self`:
  multiplicity-weighted count `N₀(T)` of zeros of `zetaEntireCompletion` on the critical line
  `Re ρ = 1 / 2` with `0 < Im ρ ≤ T`, its `[0, 1]` ratio bounds, and guarded denominator clearing.
- `ExplicitPrimeAbundancy.riemannHypothesis_imp_zetaCriticalZeroCount_eq`,
  `ExplicitPrimeAbundancy.zetaCriticalZeroCount_eq_iff_forall_re_eq_half`:
  characterization of `N₀(T) = N(T)` via critical-line containment in `(0, T]`, and conditional
  equality under `RiemannHypothesis`.
- `ExplicitPrimeAbundancy.tendsto_zetaZeroCount_atTop`,
  `ExplicitPrimeAbundancy.eventually_zetaZeroCount_pos`:
  unconditional divergence `N(T) → ∞` as `T → ∞` deduced from `abs_zetaZeroCount_sub_main_le`.
- `ExplicitPrimeAbundancy.HasCriticalLineZeroProportion`,
  `hasCriticalLineZeroProportion_def`, `hasCriticalLineZeroProportion_iff`,
  `isBoundedUnder_le_zetaCriticalZeroCount_div`, `isBoundedUnder_ge_zetaCriticalZeroCount_div`,
  `isCoboundedUnder_le_zetaCriticalZeroCount_div`, `isCoboundedUnder_ge_zetaCriticalZeroCount_div`,
  `HasCriticalLineZeroProportion.anti`, `hasCriticalLineZeroProportion_zero`,
  `not_hasCriticalLineZeroProportion_of_one_lt`, `not_hasCriticalLineZeroProportion_two`,
  `riemannHypothesis_imp_hasCriticalLineZeroProportion`,
  `riemannHypothesis_imp_hasCriticalLineZeroProportion_one`,
  `riemannHypothesis_imp_hasCriticalLineZeroProportion_two_thirds`:
  asymptotic critical-line zero proportion `α ≤ liminf_{T → ∞} N₀(T) / N(T)`, `liminf` guards,
  unconditional `[0, 1]` bounds and witnesses, and conditional `RiemannHypothesis` implications.
-/

open Complex Real Set Filter Topology

namespace ExplicitPrimeAbundancy

public section

private theorem zetaEntireCompletion_anal :
    AnalyticOnNhd ℂ TauCeti.LFunctions.zetaEntireCompletion Set.univ :=
  TauCeti.LFunctions.differentiable_zetaEntireCompletion.differentiableOn.analyticOnNhd isOpen_univ

private theorem zetaEntireCompletion_analyticOrderAt_ne_top (s : ℂ) :
    analyticOrderAt TauCeti.LFunctions.zetaEntireCompletion s ≠ ⊤ := by
  intro htop
  have hev := analyticOrderAt_eq_top.mp htop
  have heq : EqOn TauCeti.LFunctions.zetaEntireCompletion 0 Set.univ :=
    zetaEntireCompletion_anal.eqOn_zero_of_preconnected_of_eventuallyEq_zero
      isPreconnected_univ (Set.mem_univ s) hev
  exact zetaEntireCompletion_half_ne_zero (heq (Set.mem_univ (1 / 2 : ℂ)))

private theorem analyticOrderNatAt_zetaEntireCompletion_pos {ρ : ℂ}
    (hρ : TauCeti.LFunctions.zetaEntireCompletion ρ = 0) :
    1 ≤ analyticOrderNatAt TauCeti.LFunctions.zetaEntireCompletion ρ := by
  have hne_top := zetaEntireCompletion_analyticOrderAt_ne_top ρ
  have hne_zero : analyticOrderAt TauCeti.LFunctions.zetaEntireCompletion ρ ≠ 0 := by
    rw [ne_eq, (zetaEntireCompletion_anal ρ (Set.mem_univ ρ)).analyticOrderAt_eq_zero]
    exact not_not.mpr hρ
  have hnat_ne : analyticOrderNatAt TauCeti.LFunctions.zetaEntireCompletion ρ ≠ 0 := by
    intro h0
    have hcoe : (analyticOrderNatAt TauCeti.LFunctions.zetaEntireCompletion ρ : ℕ∞) =
        analyticOrderAt TauCeti.LFunctions.zetaEntireCompletion ρ :=
      ENat.natCast_toNat hne_top
    rw [h0, Nat.cast_zero] at hcoe
    exact hne_zero hcoe.symm
  exact Nat.one_le_iff_ne_zero.mpr hnat_ne

private theorem analyticOrderNatAt_zetaEntireCompletion_eq_zero {ρ : ℂ}
    (hρ : TauCeti.LFunctions.zetaEntireCompletion ρ ≠ 0) :
    analyticOrderNatAt TauCeti.LFunctions.zetaEntireCompletion ρ = 0 := by
  rw [analyticOrderNatAt,
    (zetaEntireCompletion_anal ρ (Set.mem_univ ρ)).analyticOrderAt_eq_zero.mpr hρ,
    ENat.toNat_zero]

/-! ### 1. Critical-line zero-counting function `zetaCriticalZeroCount` -/

/-- Number of nontrivial zeros of the Riemann zeta function on the critical line `Re ρ = 1 / 2`
with `0 < Im ρ ≤ T`, counted with multiplicity via `zetaEntireCompletion`. -/
noncomputable def zetaCriticalZeroCount (T : ℝ) : ℕ :=
  ∑ᶠ ρ : ℂ, if ρ.re = 1 / 2 ∧ 0 < ρ.im ∧ ρ.im ≤ T then
    analyticOrderNatAt TauCeti.LFunctions.zetaEntireCompletion ρ else 0

/-- Defining formula for `zetaCriticalZeroCount`. -/
theorem zetaCriticalZeroCount_eq (T : ℝ) :
    zetaCriticalZeroCount T =
      ∑ᶠ ρ : ℂ, if ρ.re = 1 / 2 ∧ 0 < ρ.im ∧ ρ.im ≤ T then
        analyticOrderNatAt TauCeti.LFunctions.zetaEntireCompletion ρ else 0 := by
  rw [zetaCriticalZeroCount]

private theorem finite_support_zetaCriticalZeroCount (T : ℝ) :
    (Function.support fun ρ : ℂ ↦ if ρ.re = 1 / 2 ∧ 0 < ρ.im ∧ ρ.im ≤ T then
      analyticOrderNatAt TauCeti.LFunctions.zetaEntireCompletion ρ else 0).Finite := by
  refine (finite_zeros_zetaEntireCompletion_strip T).subset ?_
  intro ρ hρ
  simp only [Function.mem_support, ne_eq] at hρ
  split_ifs at hρ with hcond
  · refine ⟨?_, ?_⟩
    · by_contra hne
      exact hρ (analyticOrderNatAt_zetaEntireCompletion_eq_zero hne)
    · rw [abs_of_pos hcond.2.1]; exact hcond.2.2
  · exact (hρ rfl).elim

private theorem finite_support_zetaZeroCount' (T : ℝ) :
    (Function.support fun ρ : ℂ ↦ if 0 < ρ.im ∧ ρ.im ≤ T then
      analyticOrderNatAt TauCeti.LFunctions.zetaEntireCompletion ρ else 0).Finite := by
  refine (finite_zeros_zetaEntireCompletion_strip T).subset ?_
  intro ρ hρ
  simp only [Function.mem_support, ne_eq] at hρ
  split_ifs at hρ with hcond
  · refine ⟨?_, ?_⟩
    · by_contra hne
      exact hρ (analyticOrderNatAt_zetaEntireCompletion_eq_zero hne)
    · rw [abs_of_pos hcond.1]; exact hcond.2
  · exact (hρ rfl).elim

/-- For `T ≤ 0`, there are no critical-line zeros in `(0, T]`, so `zetaCriticalZeroCount T = 0`. -/
@[simp]
theorem zetaCriticalZeroCount_of_nonpos {T : ℝ} (hT : T ≤ 0) :
    zetaCriticalZeroCount T = 0 := by
  rw [zetaCriticalZeroCount_eq]
  have hfun : ∀ ρ : ℂ, (if ρ.re = 1 / 2 ∧ 0 < ρ.im ∧ ρ.im ≤ T then
      analyticOrderNatAt TauCeti.LFunctions.zetaEntireCompletion ρ else 0) = 0 := fun ρ ↦ by
    split_ifs with hcond
    · exfalso; linarith [hcond.2.1, hcond.2.2, hT]
    · rfl
  simp_rw [hfun]
  exact finsum_zero

/-- The critical-line zero-counting function `zetaCriticalZeroCount` is monotone nondecreasing. -/
theorem zetaCriticalZeroCount_mono {T₁ T₂ : ℝ} (h : T₁ ≤ T₂) :
    zetaCriticalZeroCount T₁ ≤ zetaCriticalZeroCount T₂ := by
  have hfin1 := finite_support_zetaCriticalZeroCount T₁
  have hfin2 := finite_support_zetaCriticalZeroCount T₂
  set U : Finset ℂ := hfin1.toFinset ∪ hfin2.toFinset
  rw [zetaCriticalZeroCount_eq T₁, zetaCriticalZeroCount_eq T₂,
    finsum_eq_sum_of_support_subset _
      (show _ ⊆ (U : Set ℂ) by
        intro x hx
        exact Finset.mem_coe.mpr (Finset.mem_union_left _ (hfin1.mem_toFinset.mpr hx))),
    finsum_eq_sum_of_support_subset _
      (show _ ⊆ (U : Set ℂ) by
        intro x hx
        exact Finset.mem_coe.mpr (Finset.mem_union_right _ (hfin2.mem_toFinset.mpr hx)))]
  refine Finset.sum_le_sum fun ρ _ ↦ ?_
  split_ifs with h1 h2
  · exact le_rfl
  · exact (h2 ⟨h1.1, h1.2.1, h1.2.2.trans h⟩).elim
  · exact Nat.zero_le _
  · exact le_rfl

/-- Critical-line zeros form a subset of all zeros in `(0, T]`, so
`zetaCriticalZeroCount T ≤ zetaZeroCount T`. -/
theorem zetaCriticalZeroCount_le_zetaZeroCount (T : ℝ) :
    zetaCriticalZeroCount T ≤ zetaZeroCount T := by
  have hfin1 := finite_support_zetaCriticalZeroCount T
  have hfin2 := finite_support_zetaZeroCount' T
  set U : Finset ℂ := hfin1.toFinset ∪ hfin2.toFinset
  rw [zetaCriticalZeroCount_eq T, zetaZeroCount_eq T,
    finsum_eq_sum_of_support_subset _
      (show _ ⊆ (U : Set ℂ) by
        intro x hx
        exact Finset.mem_coe.mpr (Finset.mem_union_left _ (hfin1.mem_toFinset.mpr hx))),
    finsum_eq_sum_of_support_subset _
      (show _ ⊆ (U : Set ℂ) by
        intro x hx
        exact Finset.mem_coe.mpr (Finset.mem_union_right _ (hfin2.mem_toFinset.mpr hx)))]
  refine Finset.sum_le_sum fun ρ _ ↦ ?_
  split_ifs with h1 h2
  · exact le_rfl
  · exact (h2 h1.2).elim
  · exact Nat.zero_le _
  · exact le_rfl

/-- The proportion `(zetaCriticalZeroCount T : ℝ) / zetaZeroCount T` always lies in `[0, 1]`
(including the totalized `0 / 0 = 0` edge case). -/
theorem zetaCriticalZeroCount_div_zetaZeroCount_mem_Icc (T : ℝ) :
    (zetaCriticalZeroCount T : ℝ) / zetaZeroCount T ∈ Icc (0 : ℝ) 1 := by
  constructor
  · positivity
  · by_cases h0 : zetaZeroCount T = 0
    · simp [h0]
    · have hpos : (0 : ℝ) < (zetaZeroCount T : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero h0
      rw [div_le_one hpos]
      exact_mod_cast zetaCriticalZeroCount_le_zetaZeroCount T

/-! ### 2. Exact equality characterization and conditional `RiemannHypothesis` bridge -/

/-- The critical-line count `zetaCriticalZeroCount T` equals the full count `zetaZeroCount T`
if and only if every zero of `zetaEntireCompletion` with `0 < Im ρ ≤ T` lies on `Re ρ = 1 / 2`. -/
theorem zetaCriticalZeroCount_eq_iff_forall_re_eq_half (T : ℝ) :
    zetaCriticalZeroCount T = zetaZeroCount T ↔
      ∀ ρ : ℂ, TauCeti.LFunctions.zetaEntireCompletion ρ = 0 →
        0 < ρ.im → ρ.im ≤ T → ρ.re = 1 / 2 := by
  have hfin1 := finite_support_zetaCriticalZeroCount T
  have hfin2 := finite_support_zetaZeroCount' T
  set U : Finset ℂ := hfin1.toFinset ∪ hfin2.toFinset
  set f : ℂ → ℕ := fun ρ ↦ if ρ.re = 1 / 2 ∧ 0 < ρ.im ∧ ρ.im ≤ T then
    analyticOrderNatAt TauCeti.LFunctions.zetaEntireCompletion ρ else 0
  set g : ℂ → ℕ := fun ρ ↦ if 0 < ρ.im ∧ ρ.im ≤ T then
    analyticOrderNatAt TauCeti.LFunctions.zetaEntireCompletion ρ else 0
  have hfg_le : ∀ ρ : ℂ, f ρ ≤ g ρ := fun ρ ↦ by
    dsimp only [f, g]
    split_ifs with h1 h2
    · exact le_rfl
    · exact (h2 h1.2).elim
    · exact Nat.zero_le _
    · exact le_rfl
  have hsum_f : zetaCriticalZeroCount T = ∑ ρ ∈ U, f ρ := by
    rw [zetaCriticalZeroCount_eq T]
    exact finsum_eq_sum_of_support_subset _ fun x hx ↦
      Finset.mem_coe.mpr (Finset.mem_union_left _ (hfin1.mem_toFinset.mpr hx))
  have hsum_g : zetaZeroCount T = ∑ ρ ∈ U, g ρ := by
    rw [zetaZeroCount_eq T]
    exact finsum_eq_sum_of_support_subset _ fun x hx ↦
      Finset.mem_coe.mpr (Finset.mem_union_right _ (hfin2.mem_toFinset.mpr hx))
  constructor
  · intro heq ρ hρ him0 himT
    have hsum_eq : ∑ x ∈ U, f x = ∑ x ∈ U, g x := by rw [← hsum_f, ← hsum_g, heq]
    have hρ_pos : 1 ≤ analyticOrderNatAt TauCeti.LFunctions.zetaEntireCompletion ρ :=
      analyticOrderNatAt_zetaEntireCompletion_pos hρ
    have hρ_supp : ρ ∈ Function.support g := by
      simp only [Function.mem_support, ne_eq, g, him0, himT, and_self, ↓reduceIte]
      exact Nat.ne_of_gt hρ_pos
    have hρU : ρ ∈ U := Finset.mem_union_right _ (hfin2.mem_toFinset.mpr hρ_supp)
    have hpt : f ρ = g ρ := by
      by_contra hne
      have hlt : f ρ < g ρ := lt_of_le_of_ne (hfg_le ρ) hne
      have hsum_lt : ∑ x ∈ U, f x < ∑ x ∈ U, g x :=
        Finset.sum_lt_sum (fun x _ ↦ hfg_le x) ⟨ρ, hρU, hlt⟩
      exact hsum_lt.ne hsum_eq
    dsimp only [f, g] at hpt
    simp only [him0, himT, and_self, ↓reduceIte] at hpt
    by_contra hre
    simp only [hre, false_and, ↓reduceIte] at hpt
    omega
  · intro hall
    rw [zetaCriticalZeroCount_eq T, zetaZeroCount_eq T]
    congr 1
    ext ρ
    by_cases hcond : 0 < ρ.im ∧ ρ.im ≤ T
    · by_cases hξ : TauCeti.LFunctions.zetaEntireCompletion ρ = 0
      · have hre := hall ρ hξ hcond.1 hcond.2
        simp [hre, hcond]
      · simp [hcond, analyticOrderNatAt_zetaEntireCompletion_eq_zero hξ]
    · simp [hcond]

/-- Every nontrivial zero of `zetaEntireCompletion` is a nontrivial zero of `riemannZeta` (not a
trivial zero `-2(n+1)` and not `1`), so `RiemannHypothesis` forces `Re ρ = 1 / 2`. -/
private theorem re_eq_half_of_riemannHypothesis (hRH : RiemannHypothesis) {ρ : ℂ}
    (hρ : TauCeti.LFunctions.zetaEntireCompletion ρ = 0) : ρ.re = 1 / 2 := by
  obtain ⟨hre0, _, hζ0⟩ := zero_strip_of_zetaEntireCompletion_eq_zero hρ
  refine hRH ρ hζ0 ?_ ?_
  · rintro ⟨n, rfl⟩
    have : ((-2 * ((n : ℂ) + 1)).re) < 0 := by simp; linarith
    linarith
  · intro h1
    rw [h1] at hρ
    simp [TauCeti.LFunctions.zetaEntireCompletion_one] at hρ

/-- Under the Riemann Hypothesis, every zero in `(0, T]` lies on the critical line, so
`zetaCriticalZeroCount T = zetaZeroCount T` for all `T : ℝ`. -/
theorem riemannHypothesis_imp_zetaCriticalZeroCount_eq (hRH : RiemannHypothesis) (T : ℝ) :
    zetaCriticalZeroCount T = zetaZeroCount T :=
  (zetaCriticalZeroCount_eq_iff_forall_re_eq_half T).mpr fun _ hρ _ _ ↦
    re_eq_half_of_riemannHypothesis hRH hρ

/-! ### 3. Unconditional divergence `N(T) → ∞` -/

/-- Unconditional divergence of the Riemann zeta zero-counting function: `zetaZeroCount T → ∞`
as `T → ∞`, proved directly from `abs_zetaZeroCount_sub_main_le`. -/
theorem tendsto_zetaZeroCount_atTop :
    Tendsto zetaZeroCount atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro M
  set K : ℝ := max (2 * π * Real.exp 10) (2 * (M : ℝ) + 120)
  have hpi_ge : (3 : ℝ) < π := Real.pi_gt_three
  have hexp10 : (10 : ℝ) < Real.exp 10 := by
    have h1 := Real.add_one_lt_exp (by norm_num : (10 : ℝ) ≠ 0)
    linarith
  have hT0 : 10 ≤ K := by
    refine le_trans ?_ (le_max_left _ _)
    nlinarith [hpi_ge, hexp10]
  have hlog_ge : 10 ≤ Real.log (K / (2 * π)) := by
    have hdiv : Real.exp 10 ≤ K / (2 * π) := by
      rw [le_div_iff₀ (by positivity)]
      exact (le_max_left _ _).trans_eq' (by ring)
    have h1 := Real.log_le_log (Real.exp_pos 10) hdiv
    rwa [Real.log_exp] at h1
  have hK_ge_M : 2 * (M : ℝ) + 120 ≤ K := le_max_right _ _
  refine ⟨K, fun T hT ↦ ?_⟩
  have hT10 : 10 ≤ T := hT0.trans hT
  have hT_pos : 0 < T := by linarith
  have hmain := (abs_le.mp (abs_zetaZeroCount_sub_main_le hT10)).1
  have hlog_T : 10 ≤ Real.log (T / (2 * π)) := by
    refine hlog_ge.trans (Real.log_le_log (by positivity) ?_)
    exact div_le_div_of_nonneg_right hT (by positivity)
  have hlog_le_T : Real.log T ≤ T / 10 + 9 := by
    have h1 : Real.log (T / 10) ≤ T / 10 - 1 :=
      Real.log_le_sub_one_of_pos (by positivity : 0 < T / 10)
    have hlog10 : Real.log 10 ≤ 10 - 1 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 10)
      linarith
    have hsplit : Real.log T = Real.log (T / 10) + Real.log 10 := by
      rw [Real.log_div hT_pos.ne' (by norm_num)]; ring
    linarith
  have hlin1 : (T / (2 * π)) * Real.log (T / (2 * π)) - T / (2 * π) + 7 / 8 ≥
      9 * (T / (2 * π)) + 7 / 8 := by
    have hmul : 10 * (T / (2 * π)) ≤ (T / (2 * π)) * Real.log (T / (2 * π)) := by
      nlinarith [div_nonneg hT_pos.le (by positivity : 0 ≤ 2 * π)]
    linarith
  have hpi4 : π < 4 := Real.pi_lt_four
  have hlin2 : T ≤ 9 * (T / (2 * π)) := by
    rw [show 9 * (T / (2 * π)) = (9 / (2 * π)) * T by ring]
    have hcoef : (1 : ℝ) ≤ 9 / (2 * π) := by
      rw [le_div_iff₀ (by positivity)]
      linarith
    nlinarith
  have hcast : (M : ℝ) ≤ (zetaZeroCount T : ℝ) := by
    linarith [hmain, hlin1, hlin2, hlog_le_T, hK_ge_M, hT]
  exact_mod_cast hcast

/-- Unconditionally, `zetaZeroCount T` is eventually strictly positive as `T → ∞`. -/
theorem eventually_zetaZeroCount_pos : ∀ᶠ T : ℝ in atTop, 0 < zetaZeroCount T :=
  (tendsto_zetaZeroCount_atTop.eventually_ge_atTop 1).mono fun _ h ↦ h

/-! ### 4. Asymptotic critical-line zero proportion predicate `HasCriticalLineZeroProportion` -/

/-- Asymptotic critical-line zero proportion predicate: `HasCriticalLineZeroProportion α`
asserts that `α ≤ liminf_{T → ∞} (N₀(T) / N(T))`, where `N₀(T) = zetaCriticalZeroCount T` and
`N(T) = zetaZeroCount T`. -/
def HasCriticalLineZeroProportion (α : ℝ) : Prop :=
  α ≤ Filter.liminf (fun T : ℝ ↦ (zetaCriticalZeroCount T : ℝ) / zetaZeroCount T) atTop

/-- Defining inequality for `HasCriticalLineZeroProportion`. -/
theorem hasCriticalLineZeroProportion_def (α : ℝ) :
    HasCriticalLineZeroProportion α ↔
      α ≤ Filter.liminf (fun T : ℝ ↦ (zetaCriticalZeroCount T : ℝ) / zetaZeroCount T) atTop :=
  Iff.rfl

/-- Guarded clearing of the denominator in `(zetaCriticalZeroCount T : ℝ) / zetaZeroCount T`:
whenever `0 < zetaZeroCount T`, `((zetaCriticalZeroCount T : ℝ) / zetaZeroCount T) * zetaZeroCount T
= zetaCriticalZeroCount T`. -/
theorem zetaCriticalZeroCount_div_zetaZeroCount_mul_self {T : ℝ} (hpos : 0 < zetaZeroCount T) :
    ((zetaCriticalZeroCount T : ℝ) / zetaZeroCount T) * zetaZeroCount T =
      zetaCriticalZeroCount T :=
  div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hpos.ne')

/-- Upper boundedness of `(zetaCriticalZeroCount T : ℝ) / zetaZeroCount T` along `atTop`. -/
theorem isBoundedUnder_le_zetaCriticalZeroCount_div :
    Filter.IsBoundedUnder (· ≤ ·) atTop
      (fun T : ℝ ↦ (zetaCriticalZeroCount T : ℝ) / zetaZeroCount T) :=
  ⟨1, Filter.eventually_atTop.mpr
    ⟨0, fun T _ ↦ (zetaCriticalZeroCount_div_zetaZeroCount_mem_Icc T).2⟩⟩

/-- Lower boundedness of `(zetaCriticalZeroCount T : ℝ) / zetaZeroCount T` along `atTop`. -/
theorem isBoundedUnder_ge_zetaCriticalZeroCount_div :
    Filter.IsBoundedUnder (· ≥ ·) atTop
      (fun T : ℝ ↦ (zetaCriticalZeroCount T : ℝ) / zetaZeroCount T) :=
  ⟨0, Filter.eventually_atTop.mpr
    ⟨0, fun T _ ↦ (zetaCriticalZeroCount_div_zetaZeroCount_mem_Icc T).1⟩⟩

/-- Lower coboundedness of `(zetaCriticalZeroCount T : ℝ) / zetaZeroCount T` along `atTop`
(guarding `Filter.liminf`). -/
theorem isCoboundedUnder_le_zetaCriticalZeroCount_div :
    Filter.IsCoboundedUnder (· ≤ ·) atTop
      (fun T : ℝ ↦ (zetaCriticalZeroCount T : ℝ) / zetaZeroCount T) :=
  isBoundedUnder_ge_zetaCriticalZeroCount_div.isCoboundedUnder_le

/-- Upper coboundedness of `(zetaCriticalZeroCount T : ℝ) / zetaZeroCount T` along `atTop`
(guarding `Filter.liminf`). -/
theorem isCoboundedUnder_ge_zetaCriticalZeroCount_div :
    Filter.IsCoboundedUnder (· ≥ ·) atTop
      (fun T : ℝ ↦ (zetaCriticalZeroCount T : ℝ) / zetaZeroCount T) :=
  isBoundedUnder_le_zetaCriticalZeroCount_div.isCoboundedUnder_ge

/-- Epsilon-threshold characterization of `HasCriticalLineZeroProportion α`: `α` is at most
`liminf_{T → ∞} N₀(T) / N(T)` if and only if for every `β < α`, eventually `β ≤ N₀(T) / N(T)`
(equivalently `β * N(T) ≤ N₀(T)` since `N(T) > 0` eventually). -/
theorem hasCriticalLineZeroProportion_iff (α : ℝ) :
    HasCriticalLineZeroProportion α ↔
      ∀ β : ℝ, β < α → ∀ᶠ T : ℝ in atTop,
        β ≤ (zetaCriticalZeroCount T : ℝ) / zetaZeroCount T := by
  constructor
  · intro h β hβ
    have hlt : β < Filter.liminf (fun T : ℝ ↦ (zetaCriticalZeroCount T : ℝ) / zetaZeroCount T)
        atTop := lt_of_lt_of_le hβ h
    exact (Filter.eventually_lt_of_lt_liminf hlt
      isBoundedUnder_ge_zetaCriticalZeroCount_div).mono fun _ h ↦ h.le
  · intro hall
    refine le_of_forall_lt fun β hβ ↦ ?_
    obtain ⟨γ, hβγ, hγα⟩ := exists_between hβ
    exact lt_of_lt_of_le hβγ
      (Filter.le_liminf_of_le isCoboundedUnder_ge_zetaCriticalZeroCount_div (hall γ hγα))

/-- Antitonicity of `HasCriticalLineZeroProportion` in `α`: if a proportion `α₂` is achieved
and `α₁ ≤ α₂`, then `α₁` is also achieved. -/
theorem HasCriticalLineZeroProportion.anti {α₁ α₂ : ℝ}
    (h : HasCriticalLineZeroProportion α₂) (hα : α₁ ≤ α₂) :
    HasCriticalLineZeroProportion α₁ :=
  hα.trans h

/-- Trivial non-vacuity witness: `HasCriticalLineZeroProportion 0` holds unconditionally. -/
theorem hasCriticalLineZeroProportion_zero : HasCriticalLineZeroProportion 0 :=
  Filter.le_liminf_of_le isCoboundedUnder_ge_zetaCriticalZeroCount_div
    (Filter.Eventually.of_forall fun T ↦ (zetaCriticalZeroCount_div_zetaZeroCount_mem_Icc T).1)

/-- Non-tautology: `HasCriticalLineZeroProportion α` fails for every `α > 1` because the ratio
`N₀(T) / N(T)` never exceeds `1`. -/
theorem not_hasCriticalLineZeroProportion_of_one_lt {α : ℝ} (hα : 1 < α) :
    ¬ HasCriticalLineZeroProportion α := by
  intro h
  have hlim : Filter.liminf (fun T : ℝ ↦ (zetaCriticalZeroCount T : ℝ) / zetaZeroCount T)
      atTop ≤ 1 := by
    refine Filter.liminf_le_of_le isBoundedUnder_ge_zetaCriticalZeroCount_div fun b hb ↦ ?_
    obtain ⟨T, hT⟩ := hb.exists
    exact hT.trans (zetaCriticalZeroCount_div_zetaZeroCount_mem_Icc T).2
  have hle' : α ≤ Filter.liminf (fun T : ℝ ↦ (zetaCriticalZeroCount T : ℝ) / zetaZeroCount T)
      atTop := h
  linarith [hα, hlim, hle']

/-- Concrete negative witness at `α = 2`. -/
theorem not_hasCriticalLineZeroProportion_two : ¬ HasCriticalLineZeroProportion 2 :=
  not_hasCriticalLineZeroProportion_of_one_lt (by norm_num)

/-- Under `RiemannHypothesis`, the ratio `N₀(T) / N(T)` is eventually identically `1`
(since `N(T) ≥ 1` eventually and `N₀(T) = N(T)`), so `HasCriticalLineZeroProportion α` holds
for every `α ≤ 1` (and in particular at `α = 1`). -/
theorem riemannHypothesis_imp_hasCriticalLineZeroProportion (hRH : RiemannHypothesis)
    {α : ℝ} (hα : α ≤ 1) : HasCriticalLineZeroProportion α := by
  have hev : ∀ᶠ T : ℝ in atTop,
      (1 : ℝ) ≤ (zetaCriticalZeroCount T : ℝ) / zetaZeroCount T := by
    refine eventually_zetaZeroCount_pos.mono fun T hT ↦ ?_
    have hne : (zetaZeroCount T : ℝ) ≠ 0 := by exact_mod_cast hT.ne'
    rw [riemannHypothesis_imp_zetaCriticalZeroCount_eq hRH T, div_self hne]
  exact hα.trans (Filter.le_liminf_of_le isCoboundedUnder_ge_zetaCriticalZeroCount_div hev)

/-- Under `RiemannHypothesis`, 100% (`α = 1`) of nontrivial zeros lie on the critical line. -/
theorem riemannHypothesis_imp_hasCriticalLineZeroProportion_one (hRH : RiemannHypothesis) :
    HasCriticalLineZeroProportion 1 :=
  riemannHypothesis_imp_hasCriticalLineZeroProportion hRH le_rfl

/-- Under `RiemannHypothesis`, at least two-thirds (`α = 2 / 3`) of nontrivial zeros lie on the
critical line. -/
theorem riemannHypothesis_imp_hasCriticalLineZeroProportion_two_thirds
    (hRH : RiemannHypothesis) : HasCriticalLineZeroProportion (2 / 3) :=
  riemannHypothesis_imp_hasCriticalLineZeroProportion hRH (by norm_num)

end

end ExplicitPrimeAbundancy
