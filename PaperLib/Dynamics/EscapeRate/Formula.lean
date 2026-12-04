module

public import PaperLib.Dynamics.EscapeRate.IrreducibleReduction
public import PaperLib.Dynamics.Ergodic.EscapeRate.SpectralApprox

import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Ferguson–Pollicott Escape-Rate Limit Theorem for One-Sided Markov Shifts

Building on `PaperLib.Dynamics.EscapeRate.IrreducibleReduction` and
`PaperLib.Dynamics.Ergodic.EscapeRate.SpectralApprox`, this module proves the Ferguson–Pollicott
escape-rate limit theorem (2012, Theorem 5.1) under standard Lean axioms for nested shrinking hole
families on
irreducible finite-alphabet one-sided topological Markov shifts:

1. **Last-visit survival complement decomposition and asymptotic return ratios**:
   - `Dynamics.discreteSurvivalSet_compl_eq_biUnion_lastVisit`: partitions
     `(discreteSurvivalSet σ H K)ᶜ` by the last visit index `i < K` into `PairwiseDisjoint` sets.
   - `Dynamics.IsRuelleGibbsEquilibrium.tendsto_compl_survivalSet_div_nonperiodic` and
     `Dynamics.IsRuelleGibbsEquilibrium.tendsto_compl_survivalSet_div_periodic`: establish
     `ν.real (discreteSurvivalSet σ (I n) (n ^ 2))ᶜ / (n ^ 2 * ν.real (I n)) → γ(z)` in the
     non-periodic (`γ(z) = 1`) and minimal-period-`p` (`γ(z) = 1 - exp(S_p ψ z - p log lam)`)
     cases.

2. **Primitive and irreducible Ferguson–Pollicott escape-rate limit theorems**:
   - `Dynamics.IsRuelleGibbsEquilibrium.discreteEscapeRate_div_tendsto_escapeRateFactor`
   - `Dynamics.discreteEscapeRate_div_tendsto_escapeRateFactor_of_isPrimitive`
   - `Dynamics.discreteEscapeRate_div_tendsto_escapeRateFactor`
   - `Dynamics.tendsto_toReal_discreteEscapeRate_div_escapeRateFactor`

3. **Concrete binary Bernoulli symbolic witnesses (periodic and non-periodic)**:
   - `Dynamics.discreteEscapeRate_div_tendsto_bernoulliOneSidedFullFinTwo`
   - `Dynamics.discreteEscapeRate_div_tendsto_bernoulliOneSidedFullFinTwo_constZero` (limit `1 / 2`)
   - `Dynamics.discreteEscapeRate_div_tendsto_bernoulliOneSidedFullFinTwo_impulse` (limit `1`)
-/

@[expose] public section

open Filter Finset MeasureTheory Set
open scoped ENNReal Matrix Topology

namespace Dynamics

open PaperLib.Dynamics.IsRuelleGibbsEquilibrium
  (measureReal_inter_preimage_shift_le exists_punctured_eigenvalue_survival_approx_pow)

/-! ### Last-Visit Decomposition and Survival-Complement Identities -/

section LastVisit

variable {X : Type*} (σ : X → X) (H_set : Set X)

/-- Points in `(discreteSurvivalSet σ H_set K)ᶜ` whose final visit to `H_set` before time `K`
occurs at step `i`. -/
def lastVisitSet (K i : ℕ) : Set X :=
  σ^[i] ⁻¹' (H_set \ ⋃ d ∈ Finset.Ioo 0 (K - i), σ^[d] ⁻¹' H_set)

lemma lastVisitSet_def (K i : ℕ) :
    lastVisitSet σ H_set K i =
      σ^[i] ⁻¹' (H_set \ ⋃ d ∈ Finset.Ioo 0 (K - i), σ^[d] ⁻¹' H_set) := rfl

lemma measurableSet_lastVisitSet [MeasurableSpace X] (hσ : Measurable σ)
    (hH : MeasurableSet H_set) (K i : ℕ) :
    MeasurableSet (lastVisitSet σ H_set K i) := by
  have hU : MeasurableSet (⋃ d ∈ Finset.Ioo 0 (K - i), σ^[d] ⁻¹' H_set) :=
    Finset.measurableSet_biUnion _ fun d _ ↦ (hσ.iterate d) hH
  exact (hσ.iterate i) (hH.diff hU)

/-- Exact disjoint partition of `(discreteSurvivalSet σ H_set K)ᶜ` by the last visit time
`i < K` to `H_set`. -/
theorem discreteSurvivalSet_compl_eq_biUnion_lastVisit (K : ℕ) :
    (discreteSurvivalSet σ H_set K)ᶜ = ⋃ i ∈ Finset.range K, lastVisitSet σ H_set K i ∧
      (Finset.range K : Set ℕ).PairwiseDisjoint (lastVisitSet σ H_set K) := by
  classical
  refine ⟨?_, fun i₁ hi₁ i₂ hi₂ hne ↦ Set.disjoint_left.mpr fun x hx₁ hx₂ ↦ ?_⟩
  · ext x
    simp only [mem_compl_iff, mem_discreteSurvivalSet_iff, not_forall, not_not, mem_iUnion,
      Finset.mem_range, exists_prop, lastVisitSet_def, Set.mem_preimage, Set.mem_sdiff,
      Finset.mem_Ioo]
    constructor
    · rintro ⟨j, hjK, hj⟩
      let S : Finset ℕ := (Finset.range K).filter fun r ↦ σ^[r] x ∈ H_set
      have hS_ne : S.Nonempty := ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hjK, hj⟩⟩
      let i := S.max' hS_ne
      have hi_mem : i ∈ S := Finset.max'_mem S hS_ne
      have hi_flt := Finset.mem_filter.mp hi_mem
      refine ⟨i, Finset.mem_range.mp hi_flt.1, hi_flt.2, ?_⟩
      rintro ⟨d, ⟨hd0, hdi⟩, hdx⟩
      have hsum_mem : i + d ∈ S := Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (by omega), by
          rw [show i + d = d + i by omega, Function.iterate_add_apply]; exact hdx⟩
      have hle := Finset.le_max' S (i + d) hsum_mem
      omega
    · rintro ⟨i, hiK, hiH, _⟩
      exact ⟨i, hiK, hiH⟩
  · simp only [lastVisitSet_def, Set.mem_preimage, Set.mem_sdiff] at hx₁ hx₂
    have h1K : i₁ < K := Finset.mem_range.mp (Finset.mem_coe.mp hi₁)
    have h2K : i₂ < K := Finset.mem_range.mp (Finset.mem_coe.mp hi₂)
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · refine hx₁.2 (Set.mem_iUnion₂.mpr ⟨i₂ - i₁, Finset.mem_Ioo.mpr ⟨by omega, by omega⟩, ?_⟩)
      rw [Set.mem_preimage, ← Function.iterate_add_apply, show i₂ - i₁ + i₁ = i₂ by omega]
      exact hx₂.1
    · refine hx₂.2 (Set.mem_iUnion₂.mpr ⟨i₁ - i₂, Finset.mem_Ioo.mpr ⟨by omega, by omega⟩, ?_⟩)
      rw [Set.mem_preimage, ← Function.iterate_add_apply, show i₁ - i₂ + i₂ = i₁ by omega]
      exact hx₁.1

lemma measureReal_compl_discreteSurvivalSet_eq [MeasurableSpace X] {ν : Measure X}
    [IsFiniteMeasure ν] (hmp : MeasurePreserving σ ν ν) (hH : MeasurableSet H_set) (K : ℕ) :
    ν.real (discreteSurvivalSet σ H_set K)ᶜ =
      ∑ i ∈ Finset.range K,
        ν.real (H_set \ ⋃ d ∈ Finset.Ioo 0 (K - i), σ^[d] ⁻¹' H_set) := by
  have hpart := discreteSurvivalSet_compl_eq_biUnion_lastVisit σ H_set K
  rw [hpart.1, measureReal_biUnion_finset hpart.2
    (fun i _ ↦ measurableSet_lastVisitSet σ H_set hmp.measurable hH K i)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hUm : MeasurableSet (H_set \ ⋃ d ∈ Finset.Ioo 0 (K - i), σ^[d] ⁻¹' H_set) :=
    hH.diff (Finset.measurableSet_biUnion _ fun d _ ↦ (hmp.measurable.iterate d) hH)
  rw [lastVisitSet_def, Measure.real_def,
    (hmp.iterate i).measure_preimage hUm.nullMeasurableSet, ← Measure.real_def]

end LastVisit

/-! ### Non-Periodic and Periodic Survival-Complement Asymptotics -/

section SurvivalAsymptotics

private lemma geom_tail_sum_le {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) (D M : ℕ) :
    ∑ d ∈ Finset.Ioc D M, θ ^ d ≤ θ ^ (D + 1) / (1 - θ) := by
  by_cases hDM : M ≤ D
  · rw [Finset.Ioc_eq_empty (by omega), Finset.sum_empty]
    exact div_nonneg (pow_nonneg hθ0 _) (sub_nonneg.mpr hθ1.le)
  · have hbi : ∑ k ∈ Finset.range (M - D), θ ^ (D + 1 + k) =
        ∑ d ∈ Finset.Ioc D M, θ ^ d := by
      refine Finset.sum_bij (fun k _ ↦ D + 1 + k) ?_ ?_ ?_ ?_
      · intro k hk
        simp only [Finset.mem_range] at hk
        exact Finset.mem_Ioc.mpr ⟨by omega, by omega⟩
      · intro _ _ _ _ h; omega
      · intro d hd; simp only [Finset.mem_Ioc] at hd
        exact ⟨d - (D + 1), Finset.mem_range.mpr (by omega), by omega⟩
      · intro _ _; rfl
    rw [← hbi]
    simp_rw [pow_add θ (D + 1), ← Finset.mul_sum]
    rw [div_eq_mul_inv]
    refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hθ0 _)
    rw [← one_div, geom_sum_eq hθ1.ne,
      show (θ ^ (M - D) - 1) / (θ - 1) = (1 - θ ^ (M - D)) / (1 - θ) by
        have hne : 1 - θ ≠ 0 := sub_ne_zero.mpr hθ1.ne'
        have hne' : θ - 1 ≠ 0 := sub_ne_zero.mpr hθ1.ne
        field_simp [hne, hne']; ring]
    exact div_le_div_of_nonneg_right (by linarith [pow_nonneg hθ0 (M - D)]) (sub_nonneg.mpr hθ1.le)

private lemma abs_birkhoffSum_sub_le {β : Type*} {T : β → β → Prop}
    {ψ : OneSidedMarkovSpace T → ℝ} {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hψ : IsOneSidedHolder ρ ψ) {p m : ℕ} {x y : OneSidedMarkovSpace T}
    (hxy : OneSidedAgreesUpTo (p + m) x y) :
    |birkhoffSum (oneSidedMarkovShift T) ψ p x -
        birkhoffSum (oneSidedMarkovShift T) ψ p y| ≤
      (oneSidedHolderSeminorm ρ ψ / (1 - ρ)) * ρ ^ m := by
  rw [birkhoffSum, birkhoffSum, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hterm (j : ℕ) (hj : j ∈ Finset.range p) :
      |ψ ((oneSidedMarkovShift T)^[j] x) - ψ ((oneSidedMarkovShift T)^[j] y)| ≤
        oneSidedHolderSeminorm ρ ψ * ρ ^ (m + (p - j)) := by
    refine abs_sub_le_oneSidedHolderSeminorm_mul_pow hψ fun i hi ↦ ?_
    rw [oneSidedMarkovShift_iterate_val_apply, oneSidedMarkovShift_iterate_val_apply]
    exact hxy (i + j) (by have := Finset.mem_range.mp hj; omega)
  calc ∑ j ∈ Finset.range p,
          |ψ ((oneSidedMarkovShift T)^[j] x) - ψ ((oneSidedMarkovShift T)^[j] y)|
      ≤ ∑ j ∈ Finset.range p, oneSidedHolderSeminorm ρ ψ * ρ ^ (m + (p - j)) :=
        Finset.sum_le_sum hterm
    _ = oneSidedHolderSeminorm ρ ψ * ρ ^ m * ∑ j ∈ Finset.range p, ρ ^ (p - j) := by
        simp_rw [pow_add, ← mul_assoc, ← Finset.mul_sum]
    _ ≤ oneSidedHolderSeminorm ρ ψ * ρ ^ m * (1 / (1 - ρ)) := by
        refine mul_le_mul_of_nonneg_left ?_
          (mul_nonneg (oneSidedHolderSeminorm_nonneg hρ0 ψ) (pow_nonneg hρ0.le m))
        have hbij : ∑ j ∈ Finset.range p, ρ ^ (p - j) = ∑ k ∈ Finset.Icc 1 p, ρ ^ k := by
          refine Finset.sum_bij (fun j _ ↦ p - j) ?_ ?_ ?_ ?_
          · intro j hj
            simp only [Finset.mem_range] at hj
            exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
          · intro a ha b hb hab
            have := Finset.mem_range.mp ha; have := Finset.mem_range.mp hb; omega
          · intro k hk; simp only [Finset.mem_Icc] at hk
            exact ⟨p - k, Finset.mem_range.mpr (by omega), by omega⟩
          · intro _ _; rfl
        rw [hbij]
        have hsub : Finset.Icc 1 p ⊆ Finset.Ioc 0 p := fun k hk ↦ by
          simp only [Finset.mem_Icc, Finset.mem_Ioc] at hk ⊢; omega
        refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ pow_nonneg hρ0.le _).trans ?_
        refine (geom_tail_sum_le hρ0.le hρ1 0 p).trans ?_
        rw [pow_one]
        exact div_le_div_of_nonneg_right hρ1.le (sub_nonneg.mpr hρ1.le)
    _ = (oneSidedHolderSeminorm ρ ψ / (1 - ρ)) * ρ ^ m := by ring

private lemma measureReal_sdiff_ge_inter {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [IsFiniteMeasure μ] {A B : Set X} (hA : MeasurableSet A)
    (hB : MeasurableSet B) :
    μ.real A - μ.real (A ∩ B) ≤ μ.real (A \ B) := by
  have hpart : A = (A \ B) ∪ (A ∩ B) := (Set.sdiff_union_inter A B).symm
  have hdisj : Disjoint (A \ B) (A ∩ B) := Set.disjoint_left.mpr fun _ hx₁ hx₂ ↦ hx₁.2 hx₂.2
  have hadd : μ.real A = μ.real (A \ B) + μ.real (A ∩ B) := by
    conv_lhs => rw [hpart]
    exact measureReal_union hdisj (hA.inter hB)
  linarith

private lemma eventually_ge_of_linear_growth {l : ℕ → ℕ} {κ : ℝ} (hκ : 0 < κ)
    (hrat : ∀ n : ℕ, 1 ≤ n → κ < (l n : ℝ) / (n : ℝ) ∧ (l n : ℝ) / (n : ℝ) ≤ 1) (L₀ : ℕ) :
    ∀ᶠ n : ℕ in atTop, L₀ ≤ l n := by
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt ((L₀ : ℝ) / κ)
  filter_upwards [eventually_ge_atTop (max N₀ 1)] with n hn
  have hn1 : 1 ≤ n := (le_max_right N₀ 1).trans hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  have h1 : (L₀ : ℝ) < κ * (n : ℝ) :=
    ((div_lt_iff₀ hκ).mp (hN₀.trans_le (Nat.cast_le.mpr ((le_max_left N₀ 1).trans hn)))).trans_eq
      (mul_comm _ _)
  have h2 : κ * (n : ℝ) < (l n : ℝ) := (lt_div_iff₀ hn_pos).mp (hrat n hn1).1
  exact Nat.le_of_lt (Nat.cast_lt.mp (h1.trans h2))

private lemma periodicPt_coord_mod {β : Type*} {T : β → β → Prop} {z : OneSidedMarkovSpace T}
    {p : ℕ} (hper : Function.IsPeriodicPt (oneSidedMarkovShift T) p z) (k : ℕ) :
    z.1 k = z.1 (k % p) := by
  have hqp : Function.IsPeriodicPt (oneSidedMarkovShift T) (k / p * p) z := hper.const_mul (k / p)
  have hmod := congrArg (fun x : OneSidedMarkovSpace T ↦ x.1 (k % p)) hqp.eq
  simpa [oneSidedMarkovShift_iterate_val_apply,
    show k % p + k / p * p = k by have := Nat.div_add_mod' k p; omega] using hmod

namespace IsRuelleGibbsEquilibrium

variable {β : Type*} [Fintype β] [DecidableEq β] [MeasurableSpace β] [TopologicalSpace β]
  [MeasurableSingletonClass β] {T : β → β → Prop} {ρ lam : ℝ}
  {ψ h : OneSidedMarkovSpace T → ℝ} {m ν : Measure (OneSidedMarkovSpace T)}
  {νHat : Measure (TwoSidedMarkovSpace T)}

/-- Non-periodic survival-complement ratio limit: `ν.real S_{n^2}ᶜ / (n^2 * ν.real (I n)) → 1`
when `z ∉ Function.periodicPts (oneSidedMarkovShift T)`. -/
theorem tendsto_compl_survivalSet_div_nonperiodic [Nontrivial (OneSidedMarkovSpace T)]
    (H : IsRuelleGibbsEquilibrium T ρ ψ lam h m ν νHat)
    (hprim : (Matrix.transitionMatrix ℝ T).IsPrimitive)
    {I : ℕ → Set (OneSidedMarkovSpace T)} {z : OneSidedMarkovSpace T}
    (hI : IsNestedHoleSeq T ν I z)
    (hz_nper : z ∉ Function.periodicPts (oneSidedMarkovShift T)) :
    Tendsto
      (fun n : ℕ ↦
        ν.real (discreteSurvivalSet (oneSidedMarkovShift T) (I n) (n ^ 2))ᶜ /
          (((n ^ 2 : ℕ) : ℝ) * ν.real (I n)))
      atTop (𝓝 1) := by
  have hprob_ν := H.isProbabilityMeasure_nu
  have hmp_ν := H.measurePreserving_oneSidedMarkovShift_nu
  have hν_gibbs := H.isOneSidedGibbsMeasure_nu hprim
  obtain ⟨C_kern, hC_kern, hkern⟩ := H.exists_cylinder_kernel_bound hprim
  obtain ⟨C₀, hC₀_pos, θ₀, hθ₀0, hθ₀1, hcyl_dec⟩ :=
    H.exists_cylinder_measureReal_le_pow_of_nontrivial hprim
  obtain ⟨l, κ, hκ_pos, hl_rat, hl_sub⟩ := hI.2.2.2.2.1
  set σ := oneSidedMarkovShift T
  rw [Metric.tendsto_atTop]
  intro ε hε_pos
  have htail_tend : Tendsto (fun D : ℕ ↦ C_kern * C₀ * θ₀ ^ (D + 1) / (1 - θ₀)) atTop (𝓝 0) := by
    have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one hθ₀0.le hθ₀1).comp (tendsto_add_atTop_nat 1)
    simpa [Function.comp_def, div_eq_mul_inv] using (ht.const_mul (C_kern * C₀)).div_const (1 - θ₀)
  obtain ⟨D, hD⟩ := eventually_atTop.mp ((tendsto_order.mp htail_tend).2 (ε / 4) (by positivity))
  have hD_le : C_kern * C₀ * θ₀ ^ (D + 1) / (1 - θ₀) ≤ ε / 4 := (hD D le_rfl).le
  have hdiff (d : ℕ) (hd : d ∈ Finset.Icc 1 D) : ∃ k : ℕ, z.1 (k + d) ≠ z.1 k := by
    have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
    have hneq : σ^[d] z ≠ z := fun hper ↦ hz_nper ⟨d, hd1, hper⟩
    by_contra! hall
    apply hneq; ext k; simpa [σ] using hall k
  choose k_wit hk_wit using hdiff
  let L₀ : ℕ := (Finset.Icc 1 D).sup fun d ↦
    if hd : d ∈ Finset.Icc 1 D then k_wit d hd + d + 1 else 0
  have hl_ev := eventually_ge_of_linear_growth hκ_pos hl_rat L₀
  have hθκ_pos : 0 < θ₀ ^ κ := Real.rpow_pos_of_pos hθ₀0 κ
  have hθκ_lt : θ₀ ^ κ < 1 := Real.rpow_lt_one hθ₀0.le hθ₀1 hκ_pos
  have htail2_tend :
      Tendsto (fun n : ℕ ↦ (n : ℝ) ^ 2 * C_kern * C₀ * (θ₀ ^ κ) ^ n) atTop (𝓝 0) := by
    have ht := (tendsto_pow_const_mul_const_pow_of_lt_one 2 hθκ_pos.le hθκ_lt).const_mul
      (C_kern * C₀)
    simpa [mul_assoc, mul_left_comm] using ht
  have htail2_ev : ∀ᶠ n : ℕ in atTop,
      (n : ℝ) ^ 2 * C_kern * C₀ * (θ₀ ^ κ) ^ n < ε / 4 :=
    (tendsto_order.mp htail2_tend).2 (ε / 4) (by positivity)
  obtain ⟨N, hN⟩ := eventually_atTop.mp (eventually_ge_atTop 1 |>.and (hl_ev.and htail2_ev))
  refine ⟨N, fun n hn ↦ ?_⟩
  obtain ⟨hn1, hLn, htail2_lt⟩ := hN n hn
  have hIn_pos : 0 < ν.real (I n) := hI.measureReal_pos_of_isOneSidedGibbsMeasure hν_gibbs n
  have hK_pos : 0 < ((n ^ 2 : ℕ) : ℝ) * ν.real (I n) := by positivity
  have hdisj_empty {d : ℕ} (hd1 : 1 ≤ d) (hdD : d ≤ D) : I n ∩ σ^[d] ⁻¹' (I n) = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    rintro x ⟨hx1, hx2⟩
    have hd_mem : d ∈ Finset.Icc 1 D := Finset.mem_Icc.mpr ⟨hd1, hdD⟩
    have hk_le : k_wit d hd_mem + d + 1 ≤ L₀ := by
      have hsup := Finset.le_sup (f := fun j ↦
        if hj : j ∈ Finset.Icc 1 D then k_wit j hj + j + 1 else 0) hd_mem
      simpa [L₀, hd_mem] using hsup
    have hk1 : k_wit d hd_mem < l n := by omega
    have hk2 : k_wit d hd_mem + d < l n := by omega
    have hzx1 : x.1 (k_wit d hd_mem + d) = z.1 (k_wit d hd_mem + d) :=
      hl_sub n hx1 ⟨k_wit d hd_mem + d, hk2⟩
    have hzx2 : x.1 (k_wit d hd_mem + d) = z.1 (k_wit d hd_mem) := by
      simpa [σ, oneSidedMarkovShift_iterate_val_apply] using hl_sub n hx2 ⟨k_wit d hd_mem, hk1⟩
    exact hk_wit d hd_mem (hzx1.symm.trans hzx2)
  have hsum_hi : ν.real (discreteSurvivalSet σ (I n) (n ^ 2))ᶜ ≤
      ((n ^ 2 : ℕ) : ℝ) * ν.real (I n) := by
    have hcov : (discreteSurvivalSet σ (I n) (n ^ 2))ᶜ =
        ⋃ i ∈ Finset.range (n ^ 2), σ^[i] ⁻¹' (I n) := by
      ext x; simp [mem_discreteSurvivalSet_iff]
    rw [hcov]
    calc ν.real (⋃ i ∈ Finset.range (n ^ 2), σ^[i] ⁻¹' (I n))
        ≤ ∑ i ∈ Finset.range (n ^ 2), ν.real (σ^[i] ⁻¹' (I n)) := measureReal_biUnion_finset_le _ _
      _ = ∑ _ ∈ Finset.range (n ^ 2), ν.real (I n) := Finset.sum_congr rfl fun i _ ↦ by
          rw [Measure.real_def, (hmp_ν.iterate i).measure_preimage
            (hI.measurableSet n).nullMeasurableSet, ← Measure.real_def]
      _ = ((n ^ 2 : ℕ) : ℝ) * ν.real (I n) := by simp [nsmul_eq_mul]
  have hθl_le : θ₀ ^ (l n) ≤ (θ₀ ^ κ) ^ n := by
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
    have hkn : κ * (n : ℝ) ≤ (l n : ℝ) := (lt_div_iff₀ hn_pos).mp (hl_rat n hn1).1 |>.le
    calc θ₀ ^ (l n) = θ₀ ^ (l n : ℝ) := (Real.rpow_natCast θ₀ (l n)).symm
      _ ≤ θ₀ ^ (κ * (n : ℝ)) := Real.rpow_le_rpow_of_exponent_ge hθ₀0 hθ₀1.le hkn
      _ = (θ₀ ^ κ) ^ n := by rw [Real.rpow_mul hθ₀0.le, Real.rpow_natCast]
  have hstep_ge (i : ℕ) (hi : i ∈ Finset.range (n ^ 2)) :
      (1 - ε / 2) * ν.real (I n) ≤
        ν.real (I n \ ⋃ d ∈ Finset.Ioo 0 (n ^ 2 - i), σ^[d] ⁻¹' (I n)) := by
    let U := ⋃ d ∈ Finset.Ioo 0 (n ^ 2 - i), σ^[d] ⁻¹' (I n)
    have hUm : MeasurableSet U :=
      Finset.measurableSet_biUnion _ fun d _ ↦ (hmp_ν.measurable.iterate d) (hI.measurableSet n)
    have hinter_eq : I n ∩ U = ⋃ d ∈ Finset.Ioo 0 (n ^ 2 - i), (I n ∩ σ^[d] ⁻¹' (I n)) := by
      ext x; simp [U]
    let A := (Finset.Ioo 0 (n ^ 2 - i)).filter fun d ↦ d ≤ l n
    let B := (Finset.Ioo 0 (n ^ 2 - i)).filter fun d ↦ l n < d
    have hdisj_AB : Disjoint A B := Finset.disjoint_filter.mpr fun _ _ hle hgt ↦ by omega
    have hIoo_sub : Finset.Ioo 0 (n ^ 2 - i) ⊆ A ∪ B := fun d hd ↦ by
      rcases le_or_gt d (l n) with hle | hgt
      · exact Finset.mem_union_left B (Finset.mem_filter.mpr ⟨hd, hle⟩)
      · exact Finset.mem_union_right A (Finset.mem_filter.mpr ⟨hd, hgt⟩)
    have hU_le : ν.real (I n ∩ U) ≤
        (∑ d ∈ A, ν.real (I n ∩ σ^[d] ⁻¹' (I n))) +
          ∑ d ∈ B, ν.real (I n ∩ σ^[d] ⁻¹' (I n)) := by
      rw [hinter_eq]
      calc ν.real (⋃ d ∈ Finset.Ioo 0 (n ^ 2 - i), (I n ∩ σ^[d] ⁻¹' (I n)))
          ≤ ∑ d ∈ Finset.Ioo 0 (n ^ 2 - i), ν.real (I n ∩ σ^[d] ⁻¹' (I n)) :=
            measureReal_biUnion_finset_le _ _
        _ ≤ ∑ d ∈ A ∪ B, ν.real (I n ∩ σ^[d] ⁻¹' (I n)) :=
            Finset.sum_le_sum_of_subset_of_nonneg hIoo_sub fun _ _ _ ↦ measureReal_nonneg
        _ = (∑ d ∈ A, ν.real (I n ∩ σ^[d] ⁻¹' (I n))) +
              ∑ d ∈ B, ν.real (I n ∩ σ^[d] ⁻¹' (I n)) := Finset.sum_union hdisj_AB
    have hA_le : ∑ d ∈ A, ν.real (I n ∩ σ^[d] ⁻¹' (I n)) ≤ (ε / 4) * ν.real (I n) := by
      have hterm_A (d : ℕ) (hd : d ∈ A) :
          ν.real (I n ∩ σ^[d] ⁻¹' (I n)) ≤
            if d ≤ D then 0 else C_kern * C₀ * θ₀ ^ d * ν.real (I n) := by
        have hd_flt := Finset.mem_filter.mp hd
        have hd_Ioo := Finset.mem_Ioo.mp hd_flt.1
        split_ifs with hdD
        · rw [hdisj_empty hd_Ioo.1 hdD, measureReal_empty]
        · have hinter :=
            measureReal_inter_preimage_shift_le H hkern (hI.measurableSet n) (hl_sub n) d
          rw [min_eq_left hd_flt.2] at hinter
          refine hinter.trans (mul_le_mul_of_nonneg_right ?_ measureReal_nonneg)
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left (hcyl_dec d _) hC_kern.le
      calc ∑ d ∈ A, ν.real (I n ∩ σ^[d] ⁻¹' (I n))
          ≤ ∑ d ∈ A, (if d ≤ D then (0 : ℝ) else C_kern * C₀ * θ₀ ^ d * ν.real (I n)) :=
            Finset.sum_le_sum hterm_A
        _ = ∑ d ∈ A.filter (fun d ↦ D < d), C_kern * C₀ * θ₀ ^ d * ν.real (I n) := by
            conv_rhs => rw [Finset.sum_filter]
            refine Finset.sum_congr rfl fun d _ ↦ ?_
            split_ifs with hd1 hd2 <;> first | rfl | omega
        _ ≤ ∑ d ∈ Finset.Ioc D (l n), C_kern * C₀ * θ₀ ^ d * ν.real (I n) := by
            refine Finset.sum_le_sum_of_subset_of_nonneg (fun d hd ↦ ?_) fun _ _ _ ↦ by
              positivity [hIn_pos]
            have hd1 := Finset.mem_filter.mp hd
            have hd2 := Finset.mem_filter.mp hd1.1
            exact Finset.mem_Ioc.mpr ⟨hd1.2, hd2.2⟩
        _ = (C_kern * C₀ * ∑ d ∈ Finset.Ioc D (l n), θ₀ ^ d) * ν.real (I n) := by
            rw [← Finset.sum_mul, ← Finset.mul_sum]
        _ ≤ (C_kern * C₀ * (θ₀ ^ (D + 1) / (1 - θ₀))) * ν.real (I n) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
              (geom_tail_sum_le hθ₀0.le hθ₀1 D (l n)) (by positivity)) measureReal_nonneg
        _ = (C_kern * C₀ * θ₀ ^ (D + 1) / (1 - θ₀)) * ν.real (I n) := by ring
        _ ≤ (ε / 4) * ν.real (I n) := mul_le_mul_of_nonneg_right hD_le measureReal_nonneg
    have hB_le : ∑ d ∈ B, ν.real (I n ∩ σ^[d] ⁻¹' (I n)) ≤ (ε / 4) * ν.real (I n) := by
      have hterm_B (d : ℕ) (hd : d ∈ B) :
          ν.real (I n ∩ σ^[d] ⁻¹' (I n)) ≤ C_kern * C₀ * (θ₀ ^ κ) ^ n * ν.real (I n) := by
        have hd_flt := Finset.mem_filter.mp hd
        have hinter := measureReal_inter_preimage_shift_le H hkern (hI.measurableSet n) (hl_sub n) d
        rw [min_eq_right hd_flt.2.le] at hinter
        refine hinter.trans (mul_le_mul_of_nonneg_right ?_ measureReal_nonneg)
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left ((hcyl_dec (l n) _).trans
          (mul_le_mul_of_nonneg_left hθl_le hC₀_pos.le)) hC_kern.le
      have hcard_B : B.card ≤ n ^ 2 := by
        calc B.card ≤ (Finset.Ioo 0 (n ^ 2 - i)).card := Finset.card_filter_le _ _
          _ ≤ (Finset.range (n ^ 2)).card := Finset.card_le_card fun d hd ↦ by
              simp only [Finset.mem_Ioo] at hd; exact Finset.mem_range.mpr (by omega)
          _ = n ^ 2 := Finset.card_range _
      calc ∑ d ∈ B, ν.real (I n ∩ σ^[d] ⁻¹' (I n))
          ≤ ∑ _ ∈ B, C_kern * C₀ * (θ₀ ^ κ) ^ n * ν.real (I n) := Finset.sum_le_sum hterm_B
        _ = (B.card : ℝ) * (C_kern * C₀ * (θ₀ ^ κ) ^ n * ν.real (I n)) := by simp [nsmul_eq_mul]
        _ ≤ (n : ℝ) ^ 2 * (C_kern * C₀ * (θ₀ ^ κ) ^ n * ν.real (I n)) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_B) (by positivity [hIn_pos])
        _ = ((n : ℝ) ^ 2 * C_kern * C₀ * (θ₀ ^ κ) ^ n) * ν.real (I n) := by ring
        _ ≤ (ε / 4) * ν.real (I n) := mul_le_mul_of_nonneg_right htail2_lt.le measureReal_nonneg
    have hsdiff := measureReal_sdiff_ge_inter (μ := ν) (hI.measurableSet n) hUm
    have hdiff_le : ν.real (I n \ U) ≥ ν.real (I n) - (ε / 2) * ν.real (I n) := by linarith
    linarith
  have hsum_lo : (1 - ε / 2) * (((n ^ 2 : ℕ) : ℝ) * ν.real (I n)) ≤
      ν.real (discreteSurvivalSet σ (I n) (n ^ 2))ᶜ := by
    rw [measureReal_compl_discreteSurvivalSet_eq σ (I n) hmp_ν (hI.measurableSet n) (n ^ 2)]
    calc (1 - ε / 2) * (((n ^ 2 : ℕ) : ℝ) * ν.real (I n))
        = ∑ _ ∈ Finset.range (n ^ 2), (1 - ε / 2) * ν.real (I n) := by simp [nsmul_eq_mul]; ring
      _ ≤ ∑ i ∈ Finset.range (n ^ 2),
            ν.real (I n \ ⋃ d ∈ Finset.Ioo 0 (n ^ 2 - i), σ^[d] ⁻¹' (I n)) :=
          Finset.sum_le_sum hstep_ge
  have hrat_hi : ν.real (discreteSurvivalSet σ (I n) (n ^ 2))ᶜ /
      (((n ^ 2 : ℕ) : ℝ) * ν.real (I n)) ≤ 1 := (div_le_one hK_pos).mpr hsum_hi
  have hrat_lo : 1 - ε / 2 ≤ ν.real (discreteSurvivalSet σ (I n) (n ^ 2))ᶜ /
      (((n ^ 2 : ℕ) : ℝ) * ν.real (I n)) := (le_div_iff₀ hK_pos).mpr hsum_lo
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith, by linarith⟩

/-- Periodic return limit along minimal period `p > 0`:
`ν.real (I n \ σ^[p] ⁻¹' I n) / ν.real (I n) → 1 - exp(S_p ψ z - p * log lam)`. -/
private theorem tendsto_sdiff_periodic_return_div
    (H : IsRuelleGibbsEquilibrium T ρ ψ lam h m ν νHat)
    (hprim : (Matrix.transitionMatrix ℝ T).IsPrimitive)
    {I : ℕ → Set (OneSidedMarkovSpace T)} {z : OneSidedMarkovSpace T}
    (hI : IsNestedHoleSeq T ν I z) {p : ℕ} (hp_pos : 0 < p)
    (hmin : Function.minimalPeriod (oneSidedMarkovShift T) z = p) :
    Tendsto
      (fun n : ℕ ↦
        ν.real (I n \ (oneSidedMarkovShift T)^[p] ⁻¹' (I n)) / ν.real (I n))
      atTop
      (𝓝 (1 - Real.exp (birkhoffSum (oneSidedMarkovShift T) ψ p z - (p : ℝ) * Real.log lam))) := by
  have hprob_ν := H.isProbabilityMeasure_nu
  have hν_gibbs := H.isOneSidedGibbsMeasure_nu hprim
  have hh_ne : ∀ x, h x ≠ 0 := fun x ↦ (H.eigenfunc_pos x).ne'
  obtain ⟨c_h, hc_h, hlo_h⟩ :=
    exists_pos_le_of_isOneSidedHolder H.isOneSidedHolder_eigenfunc H.rho_lt_one H.eigenfunc_pos
  obtain ⟨l, κ, hκ_pos, hl_rat, hl_sub⟩ := hI.2.2.2.2.1
  set σ := oneSidedMarkovShift T
  let w_p : Fin p → β := fun j ↦ z.1 j.1
  let C_p : Set (OneSidedMarkovSpace T) := oneSidedCylinder T w_p
  have hCp_m : MeasurableSet C_p := measurableSet_oneSidedCylinder T w_p
  let f_p : OneSidedMarkovSpace T → ℝ := C_p.indicator (fun _ ↦ 1)
  have hf_m : Measurable f_p := measurable_const.indicator hCp_m
  have hf_bdd : ∃ Bf : ℝ, ∀ x, |f_p x| ≤ Bf :=
    ⟨1, fun x ↦ by dsimp [f_p]; by_cases hx : x ∈ C_p <;> simp [hx]⟩
  let g_n : ℕ → OneSidedMarkovSpace T → ℝ := fun n ↦ (I n).indicator (fun _ ↦ 1)
  have hg_m (n : ℕ) : Measurable (g_n n) := measurable_const.indicator (hI.measurableSet n)
  have hg_bdd (n : ℕ) : ∃ Bg : ℝ, ∀ x, |g_n n x| ≤ Bg :=
    ⟨1, fun x ↦ by dsimp [g_n]; by_cases hx : x ∈ I n <;> simp [hx]⟩
  have hper_ev := hI.2.2.2.2.2 p hp_pos hmin
  have hl_ev := eventually_ge_of_linear_growth hκ_pos hl_rat p
  have hper_z : σ^[p] z = z := hmin ▸ Function.iterate_minimalPeriod
  let L_val : ℝ := Real.exp (birkhoffSum σ ψ p z - (p : ℝ) * Real.log lam)
  let L_op : OneSidedMarkovSpace T → ℝ := (normalizedTransferOp T ψ lam h)^[p] f_p
  have hL_tend_I : ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ y ∈ I n, |L_op y - L_val| ≤ ε := by
    intro ε hε_pos
    let M_h := oneSidedSupNorm h
    have hMh_nn : 0 ≤ M_h := oneSidedSupNorm_nonneg h
    let C_h := oneSidedHolderSeminorm ρ h
    have hCh_nn : 0 ≤ C_h := oneSidedHolderSeminorm_nonneg H.rho_pos h
    let D_ψ := oneSidedHolderSeminorm ρ ψ / (1 - ρ)
    have hDψ_nn : 0 ≤ D_ψ := div_nonneg (oneSidedHolderSeminorm_nonneg H.rho_pos ψ)
      (sub_nonneg.mpr H.rho_lt_one.le)
    let B₀ : ℝ := Real.exp (birkhoffSum σ ψ p z)
    let B₁ : ℝ := Real.exp (birkhoffSum σ ψ p z + D_ψ)
    have hB₀ : 0 < B₀ := Real.exp_pos _
    let C_err : ℝ :=
      lam⁻¹ ^ p * (B₁ * (C_h / c_h + M_h * C_h / c_h ^ 2) + B₀ * (D_ψ * Real.exp D_ψ))
    have hC_err_nn : 0 ≤ C_err := by have := H.eigval_pos; positivity
    have herr_tend : Tendsto (fun m : ℕ ↦ C_err * ρ ^ m) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one H.rho_pos.le H.rho_lt_one).const_mul C_err
    obtain ⟨M_err, hM_err⟩ := eventually_atTop.mp ((tendsto_order.mp herr_tend).2 ε hε_pos)
    have hl_ev_M := eventually_ge_of_linear_growth hκ_pos hl_rat (max p M_err)
    filter_upwards [hl_ev_M] with n hln y hy
    have hp_le_ln : p ≤ l n := (le_max_left p M_err).trans hln
    have hM_le_ln : M_err ≤ l n := (le_max_right p M_err).trans hln
    have hρ_le : ρ ^ (l n) ≤ ρ ^ M_err :=
      pow_le_pow_of_le_one H.rho_pos.le H.rho_lt_one.le hM_le_ln
    have hyz : OneSidedAgreesUpTo (l n) y z := fun i hi ↦ hl_sub n hy ⟨i, hi⟩
    have hwy : CanPrepend T w_p y := by
      refine ⟨fun i hi ↦ ?_, fun _ ↦ ?_⟩
      · simpa [w_p] using z.2 i
      · have hy0 : y.1 0 = z.1 0 := hyz 0 (lt_of_lt_of_le hp_pos hp_le_ln)
        have hz_eq : z.1 ((p - 1) + 1) = z.1 0 := by
          have := congrArg (fun u : OneSidedMarkovSpace T ↦ u.1 0) hper_z
          rw [oneSidedMarkovShift_iterate_val_apply, zero_add] at this
          rwa [show p - 1 + 1 = p by omega]
        dsimp only [w_p]; rw [hy0, ← hz_eq]; exact z.2 (p - 1)
    set z' := prependWord T w_p y hwy
    have hz'_agr : OneSidedAgreesUpTo (p + l n) z' z := fun i hi ↦ by
      by_cases hip : i < p
      · rw [prependWord_val_of_lt w_p y hwy hip]
      · have hi_ge : p ≤ i := Nat.le_of_not_lt hip
        rw [prependWord_val_of_ge w_p y hwy hi_ge]
        have hi_lt : i - p < l n := by omega
        rw [hyz (i - p) hi_lt]
        have h1 := congrArg (fun u : OneSidedMarkovSpace T ↦ u.1 (i - p)) hper_z.symm
        rw [oneSidedMarkovShift_iterate_val_apply, show i - p + p = i by omega] at h1
        exact h1
    have hz'_agr_l : OneSidedAgreesUpTo (l n) z' z := fun i hi ↦
      hz'_agr i (lt_of_lt_of_le hi (Nat.le_add_left (l n) p))
    have hLop_eq : L_op y =
        lam⁻¹ ^ p * ((h y)⁻¹ * h z' * Real.exp (birkhoffSum σ ψ p z')) := by
      dsimp [L_op, f_p]
      rw [normalizedTransferOp_iterate_indicator_cylinder hh_ne w_p (fun _ ↦ 1) y,
        dite_eq_left hwy, mul_one]; ring
    have hLval_eq : L_val = lam⁻¹ ^ p * (1 * Real.exp (birkhoffSum σ ψ p z)) := by
      have hlam_p : lam⁻¹ ^ p = Real.exp (-(p : ℝ) * Real.log lam) := by
        rw [show -(p : ℝ) * Real.log lam = (p : ℝ) * (-Real.log lam) by ring, Real.exp_nat_mul,
          Real.exp_neg, Real.exp_log H.eigval_pos]
      dsimp only [L_val]
      rw [one_mul, sub_eq_add_neg, add_comm, Real.exp_add, ← neg_mul, ← hlam_p]
    have hh_z' : |h z' - h z| ≤ C_h * ρ ^ (l n) :=
      abs_sub_le_oneSidedHolderSeminorm_mul_pow H.isOneSidedHolder_eigenfunc hz'_agr_l
    have hh_y : |h y - h z| ≤ C_h * ρ ^ (l n) :=
      abs_sub_le_oneSidedHolderSeminorm_mul_pow H.isOneSidedHolder_eigenfunc hyz
    have hinv_y : |(h y)⁻¹ - (h z)⁻¹| ≤ (C_h / c_h ^ 2) * ρ ^ (l n) := by
      rw [inv_sub_inv (hh_ne y) (hh_ne z), abs_div, abs_mul, abs_sub_comm (h z) (h y)]
      have hden : c_h ^ 2 ≤ |h y| * |h z| := by
        rw [sq, abs_of_pos (H.eigenfunc_pos y), abs_of_pos (H.eigenfunc_pos z)]
        exact mul_le_mul (hlo_h y) (hlo_h z) hc_h.le (H.eigenfunc_pos y).le
      have hρ_nn : 0 ≤ ρ := H.rho_pos.le
      calc |h y - h z| / (|h y| * |h z|)
          ≤ (C_h * ρ ^ (l n)) / (c_h ^ 2) := div_le_div₀ (by positivity) hh_y (sq_pos_of_pos hc_h)
              hden
        _ = (C_h / c_h ^ 2) * ρ ^ (l n) := by ring
    have hrat_diff : |(h y)⁻¹ * h z' - 1| ≤
        (C_h / c_h + M_h * C_h / c_h ^ 2) * ρ ^ (l n) := by
      have hid : (h y)⁻¹ * h z' - 1 =
          (h y)⁻¹ * (h z' - h z) + ((h y)⁻¹ - (h z)⁻¹) * h z := by
        field_simp [hh_ne y, hh_ne z]; ring
      rw [hid]
      have hy_inv_le : |(h y)⁻¹| ≤ c_h⁻¹ := by
        rw [abs_of_pos (inv_pos.mpr (H.eigenfunc_pos y))]; exact inv_anti₀ hc_h (hlo_h y)
      have hz_le : |h z| ≤ M_h := abs_apply_le_oneSidedSupNorm H.isOneSidedHolder_eigenfunc z
      have hρ_nn : 0 ≤ ρ := H.rho_pos.le
      calc |(h y)⁻¹ * (h z' - h z) + ((h y)⁻¹ - (h z)⁻¹) * h z|
          ≤ |(h y)⁻¹ * (h z' - h z)| + |((h y)⁻¹ - (h z)⁻¹) * h z| := abs_add_le _ _
        _ = |(h y)⁻¹| * |h z' - h z| + |(h y)⁻¹ - (h z)⁻¹| * |h z| := by rw [abs_mul, abs_mul]
        _ ≤ c_h⁻¹ * (C_h * ρ ^ (l n)) + ((C_h / c_h ^ 2) * ρ ^ (l n)) * M_h :=
            add_le_add (mul_le_mul hy_inv_le hh_z' (abs_nonneg _) (inv_nonneg.mpr hc_h.le))
              (mul_le_mul hinv_y hz_le (abs_nonneg _) (by positivity))
        _ = (C_h / c_h + M_h * C_h / c_h ^ 2) * ρ ^ (l n) := by ring
    have hS_diff : |birkhoffSum σ ψ p z' - birkhoffSum σ ψ p z| ≤ D_ψ * ρ ^ (l n) :=
      abs_birkhoffSum_sub_le H.rho_pos H.rho_lt_one H.isOneSidedHolder_potential hz'_agr
    have hΔ : |birkhoffSum σ ψ p z' - birkhoffSum σ ψ p z| ≤ D_ψ := by
      calc |birkhoffSum σ ψ p z' - birkhoffSum σ ψ p z|
          ≤ D_ψ * ρ ^ (l n) := hS_diff
        _ ≤ D_ψ * 1 := mul_le_mul_of_nonneg_left
            (pow_le_one₀ H.rho_pos.le H.rho_lt_one.le) hDψ_nn
        _ = D_ψ := mul_one D_ψ
    have hexp_diff :
        |Real.exp (birkhoffSum σ ψ p z') - Real.exp (birkhoffSum σ ψ p z)| ≤
          B₀ * (D_ψ * Real.exp D_ψ) * ρ ^ (l n) := by
      set Δ := birkhoffSum σ ψ p z' - birkhoffSum σ ψ p z
      have hfactor : Real.exp (birkhoffSum σ ψ p z') - Real.exp (birkhoffSum σ ψ p z) =
          B₀ * (Real.exp Δ - 1) := by
        dsimp [B₀, Δ]; rw [mul_sub, mul_one, ← Real.exp_add, add_sub_cancel]
      rw [hfactor, abs_mul, abs_of_pos hB₀]
      have hexp1 : |Real.exp Δ - 1| ≤ |Δ| * Real.exp D_ψ := by
        rcases le_or_gt 0 Δ with hΔ0 | hΔ0
        · rw [abs_of_nonneg (sub_nonneg.mpr (Real.one_le_exp hΔ0)), abs_of_nonneg hΔ0]
          have hle1 : 1 - Real.exp (-Δ) ≤ Δ := by linarith [Real.add_one_le_exp (-Δ)]
          have hle2 : Real.exp Δ ≤ Real.exp D_ψ :=
            Real.exp_le_exp.mpr ((abs_of_nonneg hΔ0) ▸ hΔ)
          have hfac : Real.exp Δ - 1 = Real.exp Δ * (1 - Real.exp (-Δ)) := by
            rw [mul_sub, mul_one, ← Real.exp_add, add_neg_cancel, Real.exp_zero]
          rw [hfac, mul_comm Δ (Real.exp D_ψ)]
          exact mul_le_mul hle2 hle1 (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith)))
            (Real.exp_pos _).le
        · rw [abs_of_neg (sub_neg.mpr (Real.exp_lt_one_iff.mpr hΔ0)), abs_of_neg hΔ0, neg_sub]
          have hle1 : 1 - Real.exp Δ ≤ -Δ := by linarith [Real.add_one_le_exp Δ]
          calc 1 - Real.exp Δ ≤ -Δ := hle1
            _ = (-Δ) * 1 := (mul_one _).symm
            _ ≤ (-Δ) * Real.exp D_ψ :=
                mul_le_mul_of_nonneg_left (Real.one_le_exp hDψ_nn) (by linarith)
      calc B₀ * |Real.exp Δ - 1|
          ≤ B₀ * (|Δ| * Real.exp D_ψ) := mul_le_mul_of_nonneg_left hexp1 hB₀.le
        _ ≤ B₀ * (D_ψ * ρ ^ (l n) * Real.exp D_ψ) := mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hS_diff (Real.exp_pos D_ψ).le) hB₀.le
        _ = B₀ * (D_ψ * Real.exp D_ψ) * ρ ^ (l n) := by ring
    have hexp_z'_le : Real.exp (birkhoffSum σ ψ p z') ≤ B₁ :=
      Real.exp_le_exp.mpr (by linarith [(abs_le.mp hΔ).2])
    have hid_tot : L_op y - L_val =
        lam⁻¹ ^ p * (((h y)⁻¹ * h z' - 1) * Real.exp (birkhoffSum σ ψ p z') +
          (Real.exp (birkhoffSum σ ψ p z') - Real.exp (birkhoffSum σ ψ p z))) := by
      rw [hLop_eq, hLval_eq, ← mul_sub]; congr 1; ring
    have hρ_nn : 0 ≤ ρ := H.rho_pos.le
    calc |L_op y - L_val|
        = lam⁻¹ ^ p * |((h y)⁻¹ * h z' - 1) * Real.exp (birkhoffSum σ ψ p z') +
            (Real.exp (birkhoffSum σ ψ p z') - Real.exp (birkhoffSum σ ψ p z))| := by
          rw [hid_tot, abs_mul, abs_of_pos (pow_pos (inv_pos.mpr H.eigval_pos) p)]
      _ ≤ lam⁻¹ ^ p * (|(h y)⁻¹ * h z' - 1| * Real.exp (birkhoffSum σ ψ p z') +
            |Real.exp (birkhoffSum σ ψ p z') - Real.exp (birkhoffSum σ ψ p z)|) := by
          refine mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans ?_)
            (pow_nonneg (inv_nonneg.mpr H.eigval_pos.le) p)
          rw [abs_mul, abs_of_pos (Real.exp_pos _)]
      _ ≤ lam⁻¹ ^ p * (((C_h / c_h + M_h * C_h / c_h ^ 2) * ρ ^ (l n)) * B₁ +
            B₀ * (D_ψ * Real.exp D_ψ) * ρ ^ (l n)) := by
          refine mul_le_mul_of_nonneg_left (add_le_add ?_ hexp_diff)
            (pow_nonneg (inv_nonneg.mpr H.eigval_pos.le) p)
          exact mul_le_mul hrat_diff hexp_z'_le (Real.exp_pos _).le (by positivity)
      _ = C_err * ρ ^ (l n) := by dsimp [C_err]; ring
      _ ≤ C_err * ρ ^ M_err := mul_le_mul_of_nonneg_left hρ_le hC_err_nn
      _ ≤ ε := (hM_err M_err le_rfl).le
  have hret_tend : Tendsto (fun n : ℕ ↦ ν.real (I n ∩ σ^[p] ⁻¹' (I n)) / ν.real (I n))
      atTop (𝓝 L_val) := by
    rw [Metric.tendsto_atTop]
    intro ε hε_pos
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hper_ev.and (hl_ev.and (hL_tend_I (ε / 2)
      (half_pos hε_pos))))
    refine ⟨N, fun n hn ↦ ?_⟩
    obtain ⟨habs_n, hln, hL_bd⟩ := hN n hn
    have hinter_eq : I n ∩ σ^[p] ⁻¹' (I n) = C_p ∩ σ^[p] ⁻¹' (I n) := by
      have hsub_Cp : I n ⊆ C_p := fun x hx j ↦ hl_sub n hx ⟨j.1, lt_of_lt_of_le j.2 hln⟩
      refine Set.Subset.antisymm (inter_subset_inter_left _ hsub_Cp) fun x ⟨hxC, hxS⟩ ↦ ⟨?_, hxS⟩
      exact habs_n ⟨hxS, hxC⟩
    have hm_int : MeasurableSet (I n ∩ σ^[p] ⁻¹' (I n)) :=
      (hI.measurableSet n).inter (((hI.measurableSet n).preimage
        ((measurable_oneSidedMarkovShift T).iterate p)))
    have hadj := H.integral_mul_comp_shift_eq hf_m (hg_m n) hf_bdd (hg_bdd n) p
    have hlhs : ∫ x, f_p x * g_n n (σ^[p] x) ∂ν = ν.real (I n ∩ σ^[p] ⁻¹' (I n)) := by
      have hprod_eq : (fun x ↦ f_p x * g_n n (σ^[p] x)) =
          (C_p ∩ σ^[p] ⁻¹' (I n)).indicator (fun _ ↦ (1 : ℝ)) := by
        ext x
        by_cases h1 : x ∈ C_p <;> by_cases h2 : σ^[p] x ∈ I n <;>
          simp [f_p, g_n, h1, h2]
      rw [hprod_eq, ← hinter_eq, integral_indicator_const _ hm_int, smul_eq_mul, mul_one]
    have hrhs : ∫ y, g_n n y * L_op y ∂ν = ∫ y in I n, L_op y ∂ν := by
      have hmul_eq : (fun y ↦ g_n n y * L_op y) = (I n).indicator L_op := by
        ext y; by_cases hy : y ∈ I n <;> simp [g_n, hy]
      rw [hmul_eq, integral_indicator (hI.measurableSet n)]
    have hint_eq : ν.real (I n ∩ σ^[p] ⁻¹' (I n)) = ∫ y in I n, L_op y ∂ν :=
      hlhs.symm.trans (hadj.trans hrhs)
    have hL_int : Integrable L_op ν :=
      .of_bound (H.measurable_normalizedTransferOp_iterate hf_m p).aestronglyMeasurable 1
        (.of_forall fun y ↦ (Real.norm_eq_abs _).trans_le
          (H.abs_normalizedTransferOp_iterate_le (fun x ↦ by
            dsimp [f_p]; by_cases hx : x ∈ C_p <;> simp [hx]) p y))
    have hsub_int : ∫ y in I n, L_op y ∂ν - L_val * ν.real (I n) =
        ∫ y in I n, (L_op y - L_val) ∂ν := by
      rw [integral_sub hL_int.integrableOn (integrable_const L_val).integrableOn,
        setIntegral_const, smul_eq_mul]; ring
    have hIn_pos : 0 < ν.real (I n) := hI.measureReal_pos_of_isOneSidedGibbsMeasure hν_gibbs n
    have hdiff_abs : |ν.real (I n ∩ σ^[p] ⁻¹' (I n)) - L_val * ν.real (I n)| ≤
        (ε / 2) * ν.real (I n) := by
      rw [hint_eq, hsub_int]
      calc |∫ y in I n, (L_op y - L_val) ∂ν|
          ≤ ∫ y in I n, |L_op y - L_val| ∂ν := abs_integral_le_integral_abs
        _ ≤ ∫ _ in I n, (ε / 2) ∂ν := setIntegral_mono_on
            (hL_int.sub (integrable_const L_val)).norm.integrableOn
            (integrable_const _).integrableOn (hI.measurableSet n) hL_bd
        _ = (ε / 2) * ν.real (I n) := by rw [setIntegral_const, smul_eq_mul]; ring
    have hdiv_abs : |ν.real (I n ∩ σ^[p] ⁻¹' (I n)) / ν.real (I n) - L_val| ≤ ε / 2 := by
      rw [show ν.real (I n ∩ σ^[p] ⁻¹' (I n)) / ν.real (I n) - L_val =
          (ν.real (I n ∩ σ^[p] ⁻¹' (I n)) - L_val * ν.real (I n)) / ν.real (I n) by
        field_simp [hIn_pos.ne'], abs_div, abs_of_pos hIn_pos]
      exact (div_le_div_of_nonneg_right hdiff_abs hIn_pos.le).trans_eq
        (mul_div_cancel_right₀ _ hIn_pos.ne')
    exact (Real.dist_eq _ _ ▸ hdiv_abs).trans_lt (half_lt_self hε_pos)
  have hcomp_eq (n : ℕ) :
      ν.real (I n \ σ^[p] ⁻¹' (I n)) / ν.real (I n) =
        1 - ν.real (I n ∩ σ^[p] ⁻¹' (I n)) / ν.real (I n) := by
    have hIn_pos : 0 < ν.real (I n) := hI.measureReal_pos_of_isOneSidedGibbsMeasure hν_gibbs n
    have hm_sub : MeasurableSet (σ^[p] ⁻¹' (I n)) :=
      (hI.measurableSet n).preimage ((measurable_oneSidedMarkovShift T).iterate p)
    have hpart : I n = (I n \ σ^[p] ⁻¹' (I n)) ∪ (I n ∩ σ^[p] ⁻¹' (I n)) :=
      (Set.sdiff_union_inter _ _).symm
    have hdisj : Disjoint (I n \ σ^[p] ⁻¹' (I n)) (I n ∩ σ^[p] ⁻¹' (I n)) :=
      Set.disjoint_left.mpr fun _ hx₁ hx₂ ↦ hx₁.2 hx₂.2
    have hadd : ν.real (I n) = ν.real (I n \ σ^[p] ⁻¹' (I n)) + ν.real (I n ∩ σ^[p] ⁻¹' (I n)) := by
      conv_lhs => rw [hpart]
      exact measureReal_union hdisj ((hI.measurableSet n).inter hm_sub)
    field_simp [hIn_pos.ne']; linarith
  simp_rw [hcomp_eq]
  exact tendsto_const_nhds.sub hret_tend

/-- Periodic survival-complement ratio limit:
`ν.real S_{n^2}ᶜ / (n^2 * ν.real (I n)) → 1 - exp(S_p ψ z - p * log lam)` when `z` has minimal
period `p > 0`. -/
theorem tendsto_compl_survivalSet_div_periodic [Nontrivial (OneSidedMarkovSpace T)]
    (H : IsRuelleGibbsEquilibrium T ρ ψ lam h m ν νHat)
    (hprim : (Matrix.transitionMatrix ℝ T).IsPrimitive)
    {I : ℕ → Set (OneSidedMarkovSpace T)} {z : OneSidedMarkovSpace T}
    (hI : IsNestedHoleSeq T ν I z) {p : ℕ} (hp_pos : 0 < p)
    (hmin : Function.minimalPeriod (oneSidedMarkovShift T) z = p) :
    Tendsto
      (fun n : ℕ ↦
        ν.real (discreteSurvivalSet (oneSidedMarkovShift T) (I n) (n ^ 2))ᶜ /
          (((n ^ 2 : ℕ) : ℝ) * ν.real (I n)))
      atTop
      (𝓝 (1 - Real.exp (birkhoffSum (oneSidedMarkovShift T) ψ p z - (p : ℝ) * Real.log lam))) := by
  have hprob_ν := H.isProbabilityMeasure_nu
  have hmp_ν := H.measurePreserving_oneSidedMarkovShift_nu
  have hν_gibbs := H.isOneSidedGibbsMeasure_nu hprim
  obtain ⟨C_kern, hC_kern, hkern⟩ := H.exists_cylinder_kernel_bound hprim
  obtain ⟨C₀, hC₀_pos, θ₀, hθ₀0, hθ₀1, hcyl_dec⟩ :=
    H.exists_cylinder_measureReal_le_pow_of_nontrivial hprim
  obtain ⟨l, κ, hκ_pos, hl_rat, hl_sub⟩ := hI.2.2.2.2.1
  set σ := oneSidedMarkovShift T
  let C_p : Set (OneSidedMarkovSpace T) := oneSidedCylinder T (fun j : Fin p ↦ z.1 j.1)
  have hper_z : Function.IsPeriodicPt σ p z := hmin ▸ Function.isPeriodicPt_minimalPeriod σ z
  let γ : ℝ := 1 - Real.exp (birkhoffSum σ ψ p z - (p : ℝ) * Real.log lam)
  have hsdiff_tend := H.tendsto_sdiff_periodic_return_div hprim hI hp_pos hmin
  have hper_ev := hI.2.2.2.2.2 p hp_pos hmin
  have hl_ev := eventually_ge_of_linear_growth hκ_pos hl_rat p
  let tail : ℕ → ℝ := fun n ↦ (n : ℝ) ^ 2 * C_kern * C₀ * θ₀ ^ (l n - p)
  have htail_tend : Tendsto tail atTop (𝓝 0) := by
    have hθκ_pos : 0 < θ₀ ^ κ := Real.rpow_pos_of_pos hθ₀0 κ
    have hθκ_lt : θ₀ ^ κ < 1 := Real.rpow_lt_one hθ₀0.le hθ₀1 hκ_pos
    have h_hi : Tendsto (fun n : ℕ ↦ (C_kern * C₀ * θ₀⁻¹ ^ p) * ((n : ℝ) ^ 2 * (θ₀ ^ κ) ^ n))
        atTop (𝓝 0) := by
      simpa using (tendsto_pow_const_mul_const_pow_of_lt_one 2 hθκ_pos.le hθκ_lt).const_mul
        (C_kern * C₀ * θ₀⁻¹ ^ p)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h_hi
      (Eventually.of_forall fun n ↦ by positivity) ?_
    filter_upwards [eventually_ge_atTop 1, hl_ev] with n hn1 hln
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
    have hkn : κ * (n : ℝ) ≤ (l n : ℝ) := (lt_div_iff₀ hn_pos).mp (hl_rat n hn1).1 |>.le
    have hθl_le : θ₀ ^ (l n) ≤ (θ₀ ^ κ) ^ n := by
      calc θ₀ ^ (l n) = θ₀ ^ (l n : ℝ) := (Real.rpow_natCast θ₀ (l n)).symm
        _ ≤ θ₀ ^ (κ * (n : ℝ)) := Real.rpow_le_rpow_of_exponent_ge hθ₀0 hθ₀1.le hkn
        _ = (θ₀ ^ κ) ^ n := by rw [Real.rpow_mul hθ₀0.le, Real.rpow_natCast]
    have hpow_sub : θ₀ ^ (l n - p) = θ₀ ^ (l n) * θ₀⁻¹ ^ p := by
      calc θ₀ ^ (l n - p) = θ₀ ^ (l n - p) * (θ₀ ^ p * θ₀⁻¹ ^ p) := by
            rw [← mul_pow, mul_inv_cancel₀ hθ₀0.ne', one_pow, mul_one]
        _ = (θ₀ ^ (l n - p) * θ₀ ^ p) * θ₀⁻¹ ^ p := by ring
        _ = θ₀ ^ (l n) * θ₀⁻¹ ^ p := by rw [← pow_add, Nat.sub_add_cancel hln]
    calc tail n = (C_kern * C₀ * θ₀⁻¹ ^ p) * ((n : ℝ) ^ 2 * θ₀ ^ (l n)) := by
          dsimp [tail]; rw [hpow_sub]; ring
      _ ≤ (C_kern * C₀ * θ₀⁻¹ ^ p) * ((n : ℝ) ^ 2 * (θ₀ ^ κ) ^ n) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hθl_le (by positivity))
            (by positivity)
  have hlo_seq_tend : Tendsto (fun n : ℕ ↦
      (((n ^ 2 - p : ℕ) : ℝ) / ((n ^ 2 : ℕ) : ℝ)) *
        (ν.real (I n \ σ^[p] ⁻¹' (I n)) / ν.real (I n)) - tail n) atTop (𝓝 γ) := by
    have hfrac_tend : Tendsto (fun n : ℕ ↦ ((n ^ 2 - p : ℕ) : ℝ) / ((n ^ 2 : ℕ) : ℝ))
        atTop (𝓝 1) := by
      have hp_div : Tendsto (fun n : ℕ ↦ (p : ℝ) / (n : ℝ) ^ 2) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp tendsto_natCast_atTop_atTop)
      have heq : (fun n : ℕ ↦ 1 - (p : ℝ) / (n : ℝ) ^ 2) =ᶠ[atTop]
          fun n : ℕ ↦ ((n ^ 2 - p : ℕ) : ℝ) / ((n ^ 2 : ℕ) : ℝ) := by
        filter_upwards [eventually_ge_atTop (p + 1)] with n hn
        have hpn2 : p ≤ n ^ 2 := le_trans (by omega) (Nat.le_self_pow (by omega) n)
        have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        rw [Nat.cast_sub hpn2]; push_cast; field_simp [hn0]
      simpa using (tendsto_const_nhds.sub hp_div).congr' heq
    simpa [γ] using ((hfrac_tend.mul hsdiff_tend).sub htail_tend)
  have hhi_seq_tend : Tendsto (fun n : ℕ ↦
      ν.real (I n \ σ^[p] ⁻¹' (I n)) / ν.real (I n) + (p : ℝ) / ((n ^ 2 : ℕ) : ℝ))
      atTop (𝓝 γ) := by
    have hp_div : Tendsto (fun n : ℕ ↦ (p : ℝ) / ((n ^ 2 : ℕ) : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp tendsto_natCast_atTop_atTop).congr
          fun _ ↦ by push_cast; rfl)
    simpa [γ] using (hsdiff_tend.add hp_div)
  have hν_fin (S : Set (OneSidedMarkovSpace T)) : ν S ≠ ⊤ :=
    ne_top_of_le_ne_top (by rw [hprob_ν.measure_univ]; exact ENNReal.one_ne_top)
      (measure_mono (subset_univ _))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo_seq_tend hhi_seq_tend ?_ ?_
  · filter_upwards [eventually_ge_atTop (p + 1), hl_ev, hper_ev] with n hn hln habs_n
    have hn_pos : 0 < n := by omega
    have hpn2 : p ≤ n ^ 2 := le_trans (by omega) (Nat.le_self_pow (by omega) n)
    have hIn_pos : 0 < ν.real (I n) := hI.measureReal_pos_of_isOneSidedGibbsMeasure hν_gibbs n
    have hK_pos : 0 < ((n ^ 2 : ℕ) : ℝ) * ν.real (I n) := by positivity
    have hno_ret {d : ℕ} (hd1 : 1 ≤ d) (hdl : d ≤ l n - p) :
        (I n \ σ^[p] ⁻¹' (I n)) ∩ σ^[d] ⁻¹' (I n) = ∅ := by
      rw [Set.eq_empty_iff_forall_notMem]
      rintro x ⟨⟨hxI, hxnp⟩, hxd⟩
      by_cases hdiv : p ∣ d
      · obtain ⟨k, rfl⟩ := hdiv
        have hk1 : 1 ≤ k := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, mul_zero] at hd1; omega
        have hk_step (m : ℕ) (hm : m ≤ k - 1) : σ^[(k - m) * p] x ∈ I n := by
          induction m with
          | zero => simpa [mul_comm] using hxd
          | succ m ih =>
            have ihm := ih (by omega)
            have heq : (k - m) * p = p + (k - (m + 1)) * p := by
              rw [show k - m = (k - (m + 1)) + 1 by omega, add_mul, one_mul, add_comm]
            have hshift_mem : σ^[p] (σ^[(k - (m + 1)) * p] x) ∈ I n := by
              rwa [← Function.iterate_add_apply, ← heq]
            have hCp_mem : σ^[(k - (m + 1)) * p] x ∈ C_p := fun j ↦ by
              have hj_lt : (k - (m + 1)) * p + j.1 < l n := by
                have hj := j.2
                have hkm : (k - (m + 1)) * p + p ≤ k * p := by
                  rw [← add_one_mul]
                  exact Nat.mul_le_mul_right p (by omega)
                have hkp : k * p = p * k := mul_comm k p
                omega
              have hx_coord : x.1 (j.1 + (k - (m + 1)) * p) = z.1 (j.1 + (k - (m + 1)) * p) :=
                hl_sub n hxI ⟨j.1 + (k - (m + 1)) * p, by omega⟩
              have hzp := congrArg (fun u : OneSidedMarkovSpace T ↦ u.1 j.1)
                (hper_z.const_mul (k - (m + 1))).eq
              dsimp only [σ] at hzp ⊢
              rw [oneSidedMarkovShift_iterate_val_apply] at hzp ⊢
              exact hx_coord.trans hzp
            exact habs_n ⟨hshift_mem, hCp_mem⟩
        have hk1_mem := hk_step (k - 1) le_rfl
        rw [show k - (k - 1) = 1 by omega, one_mul] at hk1_mem
        exact hxnp hk1_mem
      · apply hdiv
        have hagree : ∀ j < p, (σ^[d] z).1 j = z.1 j := fun j hj ↦ by
          have hj1 : j < l n := lt_of_lt_of_le hj hln
          have hj2 : d + j < l n := by omega
          have hx1 : (σ^[d] x).1 j = z.1 j := hl_sub n hxd ⟨j, hj1⟩
          have hx2 : x.1 (d + j) = z.1 (d + j) := hl_sub n hxI ⟨d + j, hj2⟩
          simp only [σ, oneSidedMarkovShift_iterate_val_apply, add_comm j d] at hx1 ⊢
          exact hx2.symm.trans hx1
        have hper_dz : Function.IsPeriodicPt σ d z := by
          ext r
          have h1 := periodicPt_coord_mod hper_z (r + d)
          have h2 := periodicPt_coord_mod hper_z r
          have hmod_lt : r % p < p := Nat.mod_lt r hp_pos
          have h4 := hagree (r % p) hmod_lt
          dsimp only [σ] at h4 ⊢
          rw [oneSidedMarkovShift_iterate_val_apply] at h4 ⊢
          have hr_mod : (r + d) % p = (r % p + d) % p := by simp [Nat.add_mod]
          have h5 := periodicPt_coord_mod hper_z (r % p + d)
          rw [hr_mod] at h1
          exact h1.trans (h5.symm.trans (h4.trans h2.symm))
        exact hmin ▸ hper_dz.minimalPeriod_dvd
    have hstep_lo (i : ℕ) (hi : i < n ^ 2 - p) :
        ν.real (I n \ σ^[p] ⁻¹' (I n)) - tail n * ν.real (I n) ≤
          ν.real (I n \ ⋃ d ∈ Finset.Ioo 0 (n ^ 2 - i), σ^[d] ⁻¹' (I n)) := by
      let U := ⋃ d ∈ Finset.Ioo 0 (n ^ 2 - i), σ^[d] ⁻¹' (I n)
      have hUm : MeasurableSet U :=
        Finset.measurableSet_biUnion _ fun d _ ↦ (hmp_ν.measurable.iterate d) (hI.measurableSet n)
      have hp_m : MeasurableSet (σ^[p] ⁻¹' (I n)) :=
        (hI.measurableSet n).preimage ((measurable_oneSidedMarkovShift T).iterate p)
      have hsub_A : I n \ U ⊆ I n \ σ^[p] ⁻¹' (I n) := fun x ⟨hxI, hxU⟩ ↦ ⟨hxI, fun hxp ↦
        hxU (mem_biUnion (Finset.mem_Ioo.mpr ⟨hp_pos, by omega⟩) hxp)⟩
      have hdiff_sub : (I n \ σ^[p] ⁻¹' (I n)) \ (I n \ U) ⊆
          ⋃ d ∈ Finset.Ioo (l n - p) (n ^ 2), (I n ∩ σ^[d] ⁻¹' (I n)) := by
        rintro x ⟨⟨hxI, hxnp⟩, hxn⟩
        have hxU : x ∈ U := by by_contra hnu; exact hxn ⟨hxI, hnu⟩
        obtain ⟨d, hd, hxd⟩ := mem_iUnion₂.mp hxU
        have hd_Ioo := Finset.mem_Ioo.mp hd
        have hd_gt : l n - p < d := by
          by_contra hle; push Not at hle
          have hmem : x ∈ (I n \ σ^[p] ⁻¹' (I n)) ∩ σ^[d] ⁻¹' (I n) := ⟨⟨hxI, hxnp⟩, hxd⟩
          rw [hno_ret hd_Ioo.1 hle] at hmem; exact hmem
        exact mem_biUnion (Finset.mem_Ioo.mpr ⟨hd_gt, by omega⟩) ⟨hxI, hxd⟩
      have hdiff_le : ν.real ((I n \ σ^[p] ⁻¹' (I n)) \ (I n \ U)) ≤ tail n * ν.real (I n) := by
        calc ν.real ((I n \ σ^[p] ⁻¹' (I n)) \ (I n \ U))
            ≤ ν.real (⋃ d ∈ Finset.Ioo (l n - p) (n ^ 2), (I n ∩ σ^[d] ⁻¹' (I n))) :=
              ENNReal.toReal_mono (hν_fin _) (measure_mono hdiff_sub)
          _ ≤ ∑ d ∈ Finset.Ioo (l n - p) (n ^ 2), ν.real (I n ∩ σ^[d] ⁻¹' (I n)) :=
              measureReal_biUnion_finset_le _ _
          _ ≤ ∑ _ ∈ Finset.Ioo (l n - p) (n ^ 2),
                C_kern * C₀ * θ₀ ^ (l n - p) * ν.real (I n) := by
              refine Finset.sum_le_sum fun d hd ↦ ?_
              have hd_Ioo := Finset.mem_Ioo.mp hd
              have hinter := measureReal_inter_preimage_shift_le H hkern (hI.measurableSet n)
                (hl_sub n) d
              have hmin_ge : l n - p ≤ min d (l n) := le_min hd_Ioo.1.le (Nat.sub_le _ _)
              have hθ_min : θ₀ ^ min d (l n) ≤ θ₀ ^ (l n - p) :=
                pow_le_pow_of_le_one hθ₀0.le hθ₀1.le hmin_ge
              refine hinter.trans (mul_le_mul_of_nonneg_right ?_ measureReal_nonneg)
              rw [mul_assoc]
              exact mul_le_mul_of_nonneg_left
                ((hcyl_dec _ _).trans (mul_le_mul_of_nonneg_left hθ_min hC₀_pos.le)) hC_kern.le
          _ = ((Finset.Ioo (l n - p) (n ^ 2)).card : ℝ) *
                (C_kern * C₀ * θ₀ ^ (l n - p) * ν.real (I n)) := by simp [nsmul_eq_mul]
          _ ≤ (n : ℝ) ^ 2 * (C_kern * C₀ * θ₀ ^ (l n - p) * ν.real (I n)) := by
              refine mul_le_mul_of_nonneg_right ?_ (by positivity [hIn_pos])
              have hcard : (Finset.Ioo (l n - p) (n ^ 2)).card ≤ n ^ 2 := by
                calc (Finset.Ioo (l n - p) (n ^ 2)).card
                    ≤ (Finset.range (n ^ 2)).card := Finset.card_le_card fun d hd ↦ by
                        simp only [Finset.mem_Ioo] at hd; exact Finset.mem_range.mpr hd.2
                  _ = n ^ 2 := Finset.card_range _
              exact_mod_cast hcard
          _ = tail n * ν.real (I n) := by dsimp [tail]; ring
      have hA_eq : ν.real (I n \ σ^[p] ⁻¹' (I n)) =
          ν.real (I n \ U) + ν.real ((I n \ σ^[p] ⁻¹' (I n)) \ (I n \ U)) := by
        have hp_diff : I n \ σ^[p] ⁻¹' (I n) =
            (I n \ U) ∪ ((I n \ σ^[p] ⁻¹' (I n)) \ (I n \ U)) :=
          (Set.union_sdiff_cancel hsub_A).symm
        have hdisj_diff : Disjoint (I n \ U) ((I n \ σ^[p] ⁻¹' (I n)) \ (I n \ U)) :=
          Set.disjoint_left.mpr fun _ hx₁ hx₂ ↦ hx₂.2 hx₁
        conv_lhs => rw [hp_diff]
        exact measureReal_union hdisj_diff
          (((hI.measurableSet n).diff hp_m).diff ((hI.measurableSet n).diff hUm))
      linarith
    have hsplit_sum :
        ((n ^ 2 - p : ℕ) : ℝ) * (ν.real (I n \ σ^[p] ⁻¹' (I n)) - tail n * ν.real (I n)) ≤
          ν.real (discreteSurvivalSet σ (I n) (n ^ 2))ᶜ := by
      rw [measureReal_compl_discreteSurvivalSet_eq σ (I n) hmp_ν (hI.measurableSet n) (n ^ 2)]
      have hsub_rng : Finset.range (n ^ 2 - p) ⊆ Finset.range (n ^ 2) :=
        Finset.range_mono (Nat.sub_le _ _)
      calc ((n ^ 2 - p : ℕ) : ℝ) * (ν.real (I n \ σ^[p] ⁻¹' (I n)) - tail n * ν.real (I n))
          = ∑ _ ∈ Finset.range (n ^ 2 - p),
              (ν.real (I n \ σ^[p] ⁻¹' (I n)) - tail n * ν.real (I n)) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        _ ≤ ∑ i ∈ Finset.range (n ^ 2 - p),
              ν.real (I n \ ⋃ d ∈ Finset.Ioo 0 (n ^ 2 - i), σ^[d] ⁻¹' (I n)) :=
            Finset.sum_le_sum fun i hi ↦ hstep_lo i (Finset.mem_range.mp hi)
        _ ≤ ∑ i ∈ Finset.range (n ^ 2),
              ν.real (I n \ ⋃ d ∈ Finset.Ioo 0 (n ^ 2 - i), σ^[d] ⁻¹' (I n)) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub_rng fun _ _ _ ↦ measureReal_nonneg
    refine (le_div_iff₀ hK_pos).mpr (hsplit_sum.trans' ?_)
    have hpt_le :
        ((n ^ 2 - p : ℕ) : ℝ) * (ν.real (I n \ σ^[p] ⁻¹' (I n)) / ν.real (I n)) * ν.real (I n) -
          tail n * (((n ^ 2 : ℕ) : ℝ) * ν.real (I n)) ≤
          ((n ^ 2 - p : ℕ) : ℝ) * (ν.real (I n \ σ^[p] ⁻¹' (I n)) - tail n * ν.real (I n)) := by
      have : ((n ^ 2 - p : ℕ) : ℝ) ≤ ((n ^ 2 : ℕ) : ℝ) := by exact_mod_cast Nat.sub_le (n ^ 2) p
      have h1 : ((n ^ 2 - p : ℕ) : ℝ) * (ν.real (I n \ σ^[p] ⁻¹' (I n)) / ν.real (I n)) *
          ν.real (I n) = ((n ^ 2 - p : ℕ) : ℝ) * ν.real (I n \ σ^[p] ⁻¹' (I n)) := by
        field_simp [hIn_pos.ne']
      rw [h1]
      nlinarith [show 0 ≤ tail n * ν.real (I n) from by positivity]
    calc ((((n ^ 2 - p : ℕ) : ℝ) / ((n ^ 2 : ℕ) : ℝ)) *
            (ν.real (I n \ σ^[p] ⁻¹' (I n)) / ν.real (I n)) - tail n) *
          (((n ^ 2 : ℕ) : ℝ) * ν.real (I n))
        = ((n ^ 2 - p : ℕ) : ℝ) * (ν.real (I n \ σ^[p] ⁻¹' (I n)) / ν.real (I n)) * ν.real (I n) -
            tail n * (((n ^ 2 : ℕ) : ℝ) * ν.real (I n)) := by
          have hn0 : ((n ^ 2 : ℕ) : ℝ) ≠ 0 := by positivity
          rw [sub_mul]; field_simp [hn0]
      _ ≤ ((n ^ 2 - p : ℕ) : ℝ) * (ν.real (I n \ σ^[p] ⁻¹' (I n)) - tail n * ν.real (I n)) :=
          hpt_le
  · filter_upwards [eventually_ge_atTop (p + 1)] with n hn
    have hn_pos : 0 < n := by omega
    have hpn2 : p ≤ n ^ 2 := le_trans (by omega) (Nat.le_self_pow (by omega) n)
    have hIn_pos : 0 < ν.real (I n) := hI.measureReal_pos_of_isOneSidedGibbsMeasure hν_gibbs n
    have hK_pos : 0 < ((n ^ 2 : ℕ) : ℝ) * ν.real (I n) := by positivity
    rw [measureReal_compl_discreteSurvivalSet_eq σ (I n) hmp_ν (hI.measurableSet n) (n ^ 2),
      show n ^ 2 = (n ^ 2 - p) + p by omega, Finset.sum_range_add]
    have hpart1 : ∑ i ∈ Finset.range (n ^ 2 - p),
        ν.real (I n \ ⋃ d ∈ Finset.Ioo 0 ((n ^ 2 - p) + p - i), σ^[d] ⁻¹' (I n)) ≤
        ((n ^ 2 : ℕ) : ℝ) * ν.real (I n \ σ^[p] ⁻¹' (I n)) := by
      have hterm (i : ℕ) (hi : i ∈ Finset.range (n ^ 2 - p)) :
          ν.real (I n \ ⋃ d ∈ Finset.Ioo 0 ((n ^ 2 - p) + p - i), σ^[d] ⁻¹' (I n)) ≤
            ν.real (I n \ σ^[p] ⁻¹' (I n)) := by
        refine measureReal_mono fun x ⟨hxI, hxU⟩ ↦ ⟨hxI, fun hxp ↦ hxU ?_⟩
        exact mem_biUnion (Finset.mem_Ioo.mpr ⟨hp_pos, by have := Finset.mem_range.mp hi; omega⟩)
          hxp
      calc ∑ i ∈ Finset.range (n ^ 2 - p),
              ν.real (I n \ ⋃ d ∈ Finset.Ioo 0 ((n ^ 2 - p) + p - i), σ^[d] ⁻¹' (I n))
          ≤ ∑ _ ∈ Finset.range (n ^ 2 - p), ν.real (I n \ σ^[p] ⁻¹' (I n)) :=
            Finset.sum_le_sum hterm
        _ = ((n ^ 2 - p : ℕ) : ℝ) * ν.real (I n \ σ^[p] ⁻¹' (I n)) := by simp [nsmul_eq_mul]
        _ ≤ ((n ^ 2 : ℕ) : ℝ) * ν.real (I n \ σ^[p] ⁻¹' (I n)) := by
            refine mul_le_mul_of_nonneg_right ?_ measureReal_nonneg
            exact_mod_cast Nat.sub_le (n ^ 2) p
    have hpart2 : ∑ i ∈ Finset.range p,
        ν.real (I n \ ⋃ d ∈ Finset.Ioo 0 ((n ^ 2 - p) + p - ((n ^ 2 - p) + i)), σ^[d] ⁻¹' (I n)) ≤
        (p : ℝ) * ν.real (I n) := by
      calc ∑ i ∈ Finset.range p,
              ν.real (I n \ ⋃ d ∈ Finset.Ioo 0 ((n ^ 2 - p) + p - ((n ^ 2 - p) + i)),
                σ^[d] ⁻¹' (I n))
          ≤ ∑ _ ∈ Finset.range p, ν.real (I n) := Finset.sum_le_sum fun _ _ ↦
              measureReal_mono Set.sdiff_subset
        _ = (p : ℝ) * ν.real (I n) := by simp [nsmul_eq_mul]
    rw [show (n ^ 2 - p) + p = n ^ 2 by omega] at hpart1 hpart2 ⊢
    refine (div_le_iff₀ hK_pos).mpr ((add_le_add hpart1 hpart2).trans_eq ?_)
    have hn0 : ((n ^ 2 : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp [hn0, hIn_pos.ne']

/-- Full Ferguson–Pollicott escape-rate limit theorem under an explicit
`IsRuelleGibbsEquilibrium` witness on a nontrivial primitive one-sided Markov shift. -/
theorem discreteEscapeRate_div_tendsto_escapeRateFactor [Nontrivial (OneSidedMarkovSpace T)]
    (H : IsRuelleGibbsEquilibrium T ρ ψ lam h m ν νHat)
    (hprim : (Matrix.transitionMatrix ℝ T).IsPrimitive)
    {I : ℕ → Set (OneSidedMarkovSpace T)} {z : OneSidedMarkovSpace T}
    (hI : IsNestedHoleSeq T ν I z) :
    Tendsto
      (fun n : ℕ ↦
        discreteEscapeRate ν (oneSidedMarkovShift T) (I n) / (ν.real (I n) : EReal))
      atTop (𝓝 (escapeRateFactor T ψ (Real.log lam) z : EReal)) := by
  have hprob_ν := H.isProbabilityMeasure_nu
  have hν_gibbs := H.isOneSidedGibbsMeasure_nu hprim
  set σ := oneSidedMarkovShift T
  obtain ⟨α, _, _, hrate_eq, happrox⟩ :=
    exists_punctured_eigenvalue_survival_approx_pow H hprim hI 2 (by norm_num)
  have hS_tend :
      Tendsto
        (fun n : ℕ ↦
          ν.real (discreteSurvivalSet σ (I n) (n ^ 2))ᶜ / (((n ^ 2 : ℕ) : ℝ) * ν.real (I n)))
        atTop (𝓝 (escapeRateFactor T ψ (Real.log lam) z)) := by
    by_cases hz_per : z ∈ Function.periodicPts σ
    · set p := Function.minimalPeriod σ z
      have hp_pos : 0 < p := Function.minimalPeriod_pos_of_mem_periodicPts hz_per
      rw [escapeRateFactor_of_minimalPeriod_eq ψ (Real.log lam) hp_pos rfl]
      exact H.tendsto_compl_survivalSet_div_periodic hprim hI hp_pos rfl
    · rw [escapeRateFactor_of_notMem_periodicPts ψ (Real.log lam) hz_per]
      exact H.tendsto_compl_survivalSet_div_nonperiodic hprim hI hz_per
  have h1_α_div :
      Tendsto (fun n : ℕ ↦ (1 - α n) / (((n ^ 2 : ℕ) : ℝ) * ν.real (I n)))
        atTop (𝓝 (escapeRateFactor T ψ (Real.log lam) z)) := by
    have hsum := happrox.add hS_tend
    simpa [zero_add] using hsum.congr fun n ↦ by push_cast; ring
  obtain ⟨c_I, _, ρ_I, hρ_I0, hρ_I1, hI_dec⟩ := hI.2.2.2.1
  have hδ_tend : Tendsto (fun n : ℕ ↦ ((n ^ 2 : ℕ) : ℝ) * ν.real (I n)) atTop (𝓝 0) := by
    have h_hi : Tendsto (fun n : ℕ ↦ c_I * ((n : ℝ) ^ 2 * ρ_I ^ n)) atTop (𝓝 0) := by
      simpa using (tendsto_pow_const_mul_const_pow_of_lt_one 2 hρ_I0.le hρ_I1).const_mul c_I
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h_hi
      (fun n ↦ mul_nonneg (Nat.cast_nonneg _) measureReal_nonneg) fun n ↦ ?_
    calc ((n ^ 2 : ℕ) : ℝ) * ν.real (I n) = (n : ℝ) ^ 2 * ν.real (I n) := by push_cast; rfl
      _ ≤ (n : ℝ) ^ 2 * (c_I * ρ_I ^ n) := mul_le_mul_of_nonneg_left (hI_dec n) (by positivity)
      _ = c_I * ((n : ℝ) ^ 2 * ρ_I ^ n) := by ring
  have hα_tend : Tendsto α atTop (𝓝 1) := by
    have h1_sub : Tendsto (fun n : ℕ ↦ 1 - α n) atTop (𝓝 0) := by
      have hev : (fun n : ℕ ↦ 1 - α n) =ᶠ[atTop]
          fun n : ℕ ↦ ((1 - α n) / (((n ^ 2 : ℕ) : ℝ) * ν.real (I n))) *
            (((n ^ 2 : ℕ) : ℝ) * ν.real (I n)) := by
        filter_upwards [eventually_ge_atTop 1] with n hn
        have hIn_pos : 0 < ν.real (I n) := hI.measureReal_pos_of_isOneSidedGibbsMeasure hν_gibbs n
        have hK_pos : (((n ^ 2 : ℕ) : ℝ) * ν.real (I n)) ≠ 0 := by positivity
        rw [div_mul_cancel₀ _ hK_pos]
      simpa using (h1_α_div.mul hδ_tend).congr' hev.symm
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub h1_sub
  let Q : ℝ → ℝ := fun x ↦ if x = 1 then 1 else (-Real.log x) / (1 - x)
  have hQ_tend : Tendsto (fun n : ℕ ↦ Q (α n)) atTop (𝓝 1) := by
    have hslope : Tendsto (fun x : ℝ ↦ (-Real.log x) / (1 - x)) (𝓝[≠] 1) (𝓝 1) := by
      have hd := (Real.hasDerivAt_log one_ne_zero).tendsto_slope
      rw [inv_one] at hd
      refine hd.congr' (eventually_nhdsWithin_of_forall fun x hx ↦ ?_)
      have hne : x - 1 ≠ 0 := sub_ne_zero.mpr hx
      have hne' : 1 - x ≠ 0 := sub_ne_zero.mpr (Ne.symm hx)
      rw [slope_def_field, Real.log_one, sub_zero]
      field_simp [hne, hne']; ring
    rw [Metric.tendsto_atTop]
    intro ε hε_pos
    rw [Metric.tendsto_nhdsWithin_nhds] at hslope
    obtain ⟨δ, hδ_pos, hδ⟩ := hslope ε hε_pos
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hα_tend δ hδ_pos
    refine ⟨N, fun n hn ↦ ?_⟩
    by_cases h1 : α n = 1
    · simp [Q, h1, hε_pos]
    · dsimp only [Q]; rw [ite_eq_right h1]
      exact hδ h1 (hN n hn)
  have hreal_tend :
      Tendsto (fun n : ℕ ↦ (-Real.log (α n) / ((n ^ 2 : ℕ) : ℝ)) / ν.real (I n))
        atTop (𝓝 (escapeRateFactor T ψ (Real.log lam) z)) := by
    have heq : (fun n : ℕ ↦ ((1 - α n) / (((n ^ 2 : ℕ) : ℝ) * ν.real (I n))) * Q (α n)) =ᶠ[atTop]
        fun n : ℕ ↦ (-Real.log (α n) / ((n ^ 2 : ℕ) : ℝ)) / ν.real (I n) := by
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hIn_pos : 0 < ν.real (I n) := hI.measureReal_pos_of_isOneSidedGibbsMeasure hν_gibbs n
      have hn0 : ((n ^ 2 : ℕ) : ℝ) ≠ 0 := by positivity
      by_cases h1 : α n = 1
      · simp [Q, h1]
      · dsimp only [Q]; rw [ite_eq_right h1]
        have h1ne : 1 - α n ≠ 0 := sub_ne_zero.mpr (Ne.symm h1)
        field_simp [hn0, hIn_pos.ne', h1ne]
    simpa using (h1_α_div.mul hQ_tend).congr' heq
  refine (EReal.tendsto_coe.mpr hreal_tend).congr' ?_
  filter_upwards [hrate_eq] with n hrate
  rw [hrate, ← EReal.coe_div]

end IsRuelleGibbsEquilibrium

end SurvivalAsymptotics

/-! ### General Primitive and Irreducible Ferguson–Pollicott Limit Theorems -/

section GeneralEscapeRateFormula

private theorem discreteEscapeRate_div_tendsto_escapeRateFactor_of_isPrimitive_aux
    {β : Type*} [Fintype β] [DecidableEq β] [MeasurableSpace β] [MeasurableSingletonClass β]
    [TopologicalSpace β] [DiscreteTopology β]
    {T : β → β → Prop} (hprim : (Matrix.transitionMatrix ℝ T).IsPrimitive)
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) {ψ : OneSidedMarkovSpace T → ℝ}
    (hψ : IsOneSidedHolder ρ ψ) {P : ℝ} {μ : Measure (OneSidedMarkovSpace T)}
    (hμ : IsOneSidedGibbsMeasure T ψ P μ)
    {I : ℕ → Set (OneSidedMarkovSpace T)} {z : OneSidedMarkovSpace T}
    (hI : IsNestedHoleSeq T μ I z) :
    Tendsto
      (fun n : ℕ ↦
        discreteEscapeRate μ (oneSidedMarkovShift T) (I n) / (μ.real (I n) : EReal))
      atTop (𝓝 (escapeRateFactor T ψ P z : EReal)) := by
  have hprob_μ := hμ.1
  rcases subsingleton_or_nontrivial (OneSidedMarkovSpace T) with hsub | hnt
  · exact absurd hI (not_isNestedHoleSeq_of_subsingleton I z)
  · have : Nonempty β := ⟨z.1 0⟩
    obtain ⟨lam, h, m, ν, νHat, H⟩ := ruelle_perronFrobenius_gibbs_of_isPrimitive hprim hρ0 hρ1 hψ
    obtain ⟨rfl, _, rfl⟩ := H.eq_and_pressure_eq_of_isOneSidedGibbsMeasure hprim hμ
    exact H.discreteEscapeRate_div_tendsto_escapeRateFactor hprim hI

/-- Ferguson–Pollicott escape-rate limit theorem for every one-sided Gibbs measure of a Hölder
potential on a **primitive** finite-alphabet one-sided Markov shift. -/
theorem discreteEscapeRate_div_tendsto_escapeRateFactor_of_isPrimitive
    {β : Type*} [Fintype β] [DecidableEq β] [MeasurableSpace β] [MeasurableSingletonClass β]
    {T : β → β → Prop} (hprim : (Matrix.transitionMatrix ℝ T).IsPrimitive)
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) {ψ : OneSidedMarkovSpace T → ℝ}
    (hψ : IsOneSidedHolder ρ ψ) {P : ℝ} {μ : Measure (OneSidedMarkovSpace T)}
    (hμ : IsOneSidedGibbsMeasure T ψ P μ)
    {I : ℕ → Set (OneSidedMarkovSpace T)} {z : OneSidedMarkovSpace T}
    (hI : IsNestedHoleSeq T μ I z) :
    Tendsto
      (fun n : ℕ ↦
        discreteEscapeRate μ (oneSidedMarkovShift T) (I n) / (μ.real (I n) : EReal))
      atTop (𝓝 (escapeRateFactor T ψ P z : EReal)) :=
  @discreteEscapeRate_div_tendsto_escapeRateFactor_of_isPrimitive_aux _ _ _ _ _
    (⊥ : TopologicalSpace β) (@DiscreteTopology.mk β ⊥ rfl) T hprim ρ hρ0 hρ1 ψ hψ P μ hμ I z hI

private theorem discreteEscapeRate_div_tendsto_block_aux
    {ι : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    {T : ι → ι → Prop} {a₀ : ι} (D : CyclicDecomposition T a₀) {m : ℕ}
    (hm1 : 1 ≤ m) (hmd : m ≤ D.d)
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) {ψ : OneSidedMarkovSpace T → ℝ}
    (hψ : IsOneSidedHolder ρ ψ) {P : ℝ} {μ : Measure (OneSidedMarkovSpace T)}
    (hμ : IsOneSidedGibbsMeasure T ψ P μ)
    {I : ℕ → Set (OneSidedMarkovSpace T)} {z : OneSidedMarkovSpace T} (hz : z ∈ D.phaseSet 0)
    (hI : IsNestedHoleSeq T μ I z) :
    Tendsto
      (fun n : ℕ ↦
        discreteEscapeRate μ (oneSidedMarkovShift T) (I (n * D.d + m)) /
          (μ.real (I (n * D.d + m)) : EReal))
      atTop (𝓝 (escapeRateFactor T ψ P z : EReal)) := by
  classical
  obtain ⟨N₁, J, hJ, hJ_eq⟩ := D.exists_block_nestedHoleSeq hm1 hmd hz hμ hI
  have hblock := discreteEscapeRate_div_tendsto_escapeRateFactor_of_isPrimitive
    (D.isPrimitive_TBlock hm1 hmd) hρ0 hρ1
    (D.isOneSidedHolder_blockPotential hm1 hρ0 hψ)
    (D.isOneSidedGibbsMeasure_blockMeasure hm1 hmd z hz hψ hμ) hJ
  have hfac := (D.minimalPeriod_and_escapeRateFactor_block hm1 hmd z hz ψ P).2
  rw [hfac] at hblock
  refine hblock.congr' ?_
  filter_upwards [D.discreteEscapeRate_div_eq_block hm1 hmd z hz hμ hI,
    eventually_ge_atTop N₁] with n hrate hn
  rw [hrate, hJ_eq n hn]

/-- **Ferguson–Pollicott Escape-Rate Limit Theorem** (Ferguson–Pollicott, 2012) for irreducible
finite-alphabet one-sided Markov shifts: for any one-sided Gibbs measure `μ` of a `ρ`-Hölder
potential `ψ` (`0 < ρ < 1`) with pressure `P` on an irreducible shift `T`, and any nested shrinking
hole sequence `I` around `z`,
`discreteEscapeRate μ (oneSidedMarkovShift T) (I n) / μ.real (I n) → escapeRateFactor T ψ P z`
in `EReal`. -/
theorem discreteEscapeRate_div_tendsto_escapeRateFactor
    {ι : Type*} [Finite ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    {T : ι → ι → Prop} (hirr : (Matrix.transitionMatrix ℝ T).IsIrreducible)
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) {ψ : OneSidedMarkovSpace T → ℝ}
    (hψ : IsOneSidedHolder ρ ψ) {P : ℝ} {μ : Measure (OneSidedMarkovSpace T)}
    (hμ : IsOneSidedGibbsMeasure T ψ P μ)
    {I : ℕ → Set (OneSidedMarkovSpace T)} {z : OneSidedMarkovSpace T}
    (hI : IsNestedHoleSeq T μ I z) :
    Tendsto
      (fun n : ℕ ↦
        discreteEscapeRate μ (oneSidedMarkovShift T) (I n) / (μ.real (I n) : EReal))
      atTop (𝓝 (escapeRateFactor T ψ P z : EReal)) := by
  classical
  obtain ⟨hfin⟩ := nonempty_fintype ι
  let D := @CyclicDecomposition.ofIrreducible ι hfin (Classical.decEq ι) T hirr (z.1 0)
  have hz : z ∈ D.phaseSet 0 := D.cls_a₀
  refine tendsto_atTop_of_residue_step D.hd_pos fun s ↦ ?_
  exact @discreteEscapeRate_div_tendsto_block_aux ι hfin (Classical.decEq ι) _ _ T (z.1 0) D
    (s.1 + 1) (Nat.succ_pos _) s.2 _ hρ0 hρ1 _ hψ _ _ hμ _ z hz hI

/-- Real-valued corollary of `Dynamics.discreteEscapeRate_div_tendsto_escapeRateFactor`:
eventually `discreteEscapeRate μ (oneSidedMarkovShift T) (I n)` is finite and
`(discreteEscapeRate μ σ (I n)).toReal / μ.real (I n) → escapeRateFactor T ψ P z`. -/
theorem tendsto_toReal_discreteEscapeRate_div_escapeRateFactor
    {ι : Type*} [Finite ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    {T : ι → ι → Prop} (hirr : (Matrix.transitionMatrix ℝ T).IsIrreducible)
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) {ψ : OneSidedMarkovSpace T → ℝ}
    (hψ : IsOneSidedHolder ρ ψ) {P : ℝ} {μ : Measure (OneSidedMarkovSpace T)}
    (hμ : IsOneSidedGibbsMeasure T ψ P μ)
    {I : ℕ → Set (OneSidedMarkovSpace T)} {z : OneSidedMarkovSpace T}
    (hI : IsNestedHoleSeq T μ I z) :
    (∀ᶠ n : ℕ in atTop,
      discreteEscapeRate μ (oneSidedMarkovShift T) (I n) ≠ ⊥ ∧
        discreteEscapeRate μ (oneSidedMarkovShift T) (I n) ≠ ⊤) ∧
      Tendsto
        (fun n : ℕ ↦
          (discreteEscapeRate μ (oneSidedMarkovShift T) (I n)).toReal / μ.real (I n))
        atTop (𝓝 (escapeRateFactor T ψ P z)) :=
  tendsto_toReal_div_of_tendsto_ereal_div
    (Eventually.of_forall fun n ↦ hI.measureReal_pos_of_isOneSidedGibbsMeasure hμ n)
    (discreteEscapeRate_div_tendsto_escapeRateFactor hirr hρ0 hρ1 hψ hμ hI)

end GeneralEscapeRateFormula

/-! ### Concrete Periodic and Non-Periodic Bernoulli Witnesses -/

section Witnesses

private lemma isIrreducible_fullRel_finTwo :
    (Matrix.transitionMatrix ℝ (FullRel (Fin 2))).IsIrreducible :=
  isPrimitive_transitionMatrix_fullRel.isIrreducible

/-- Concrete Ferguson–Pollicott escape-rate limit for shrinking prefix cylinders around any point
`z` on the binary `(1/2, 1/2)`-Bernoulli shift. -/
theorem discreteEscapeRate_div_tendsto_bernoulliOneSidedFullFinTwo
    (z : OneSidedMarkovSpace (FullRel (Fin 2))) :
    Tendsto
      (fun n : ℕ ↦
        discreteEscapeRate bernoulliOneSidedFullFinTwo
            (oneSidedMarkovShift (FullRel (Fin 2)))
            (oneSidedCylinder (FullRel (Fin 2)) (fun j : Fin n ↦ z.1 j.1)) /
          ((1 / 2 : ℝ) ^ n : EReal))
      atTop (𝓝 (escapeRateFactor (FullRel (Fin 2)) 0 (Real.log 2) z : EReal)) := by
  have h := discreteEscapeRate_div_tendsto_escapeRateFactor
    isIrreducible_fullRel_finTwo (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
    (isOneSidedHolder_zero (T := FullRel (Fin 2)) (by norm_num))
    isOneSidedGibbsMeasure_bernoulliOneSidedFullFinTwo
    (isNestedHoleSeq_bernoulliOneSidedFullFinTwo_cylinder z)
  simpa only [bernoulliOneSidedFullFinTwo_real_cylinder, EReal.coe_pow] using h

/-- Periodic Bernoulli witness (`z = 0^∞` of minimal period `1`): the normalized escape-rate limit
equals `1 - exp(-log 2) = 1 / 2`. -/
theorem discreteEscapeRate_div_tendsto_bernoulliOneSidedFullFinTwo_constZero :
    let z : OneSidedMarkovSpace (FullRel (Fin 2)) := ⟨fun _ ↦ 0, fun _ ↦ trivial⟩
    Tendsto
      (fun n : ℕ ↦
        discreteEscapeRate bernoulliOneSidedFullFinTwo
            (oneSidedMarkovShift (FullRel (Fin 2)))
            (oneSidedCylinder (FullRel (Fin 2)) (fun j : Fin n ↦ z.1 j.1)) /
          ((1 / 2 : ℝ) ^ n : EReal))
      atTop (𝓝 ((1 / 2 : ℝ) : EReal)) := by
  intro z
  have hper : Function.IsPeriodicPt (oneSidedMarkovShift (FullRel (Fin 2))) 1 z := by
    ext i; rfl
  have hmin : Function.minimalPeriod (oneSidedMarkovShift (FullRel (Fin 2))) z = 1 :=
    Function.minimalPeriod_eq_one_iff_isFixedPt.mpr hper
  have hfac : escapeRateFactor (FullRel (Fin 2)) 0 (Real.log 2) z = 1 / 2 := by
    rw [escapeRateFactor_of_minimalPeriod_eq 0 (Real.log 2) zero_lt_one hmin]
    simp [birkhoffSum, Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    norm_num
  simpa [hfac] using discreteEscapeRate_div_tendsto_bernoulliOneSidedFullFinTwo z

/-- Non-periodic Bernoulli witness (`z = 1 0^∞`): the normalized escape-rate limit equals `1`. -/
theorem discreteEscapeRate_div_tendsto_bernoulliOneSidedFullFinTwo_impulse :
    let z : OneSidedMarkovSpace (FullRel (Fin 2)) :=
      ⟨fun k ↦ if k = 0 then 1 else 0, fun _ ↦ trivial⟩
    Tendsto
      (fun n : ℕ ↦
        discreteEscapeRate bernoulliOneSidedFullFinTwo
            (oneSidedMarkovShift (FullRel (Fin 2)))
            (oneSidedCylinder (FullRel (Fin 2)) (fun j : Fin n ↦ z.1 j.1)) /
          ((1 / 2 : ℝ) ^ n : EReal))
      atTop (𝓝 (1 : EReal)) := by
  intro z
  have hnper : z ∉ Function.periodicPts (oneSidedMarkovShift (FullRel (Fin 2))) := by
    rintro ⟨p, hp_pos, hp⟩
    have h0 := congrArg (fun u : OneSidedMarkovSpace (FullRel (Fin 2)) ↦ u.1 0) hp
    simp [z, oneSidedMarkovShift_iterate_val_apply, hp_pos.ne'] at h0
  have hfac : escapeRateFactor (FullRel (Fin 2)) 0 (Real.log 2) z = 1 :=
    escapeRateFactor_of_notMem_periodicPts 0 (Real.log 2) hnper
  simpa [hfac] using discreteEscapeRate_div_tendsto_bernoulliOneSidedFullFinTwo z

end Witnesses

end Dynamics
