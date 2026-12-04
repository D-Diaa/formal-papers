/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Asymptotics.RegularVariation
public import PaperLib.Probability.BranchingProcess.KolmogorovConstant

/-!
# Strict Upper Bound and Seneta's Slow-Variation Theorem

Extends `PaperLib.Probability.BranchingProcess.KolmogorovConstant` with the strict upper bound
$\kappa(\mu) < q_{\mathrm{ext}}(\mu)$ on Kolmogorov's constant and Seneta's Karamata slow-variation
theorem for non-critical Galton–Watson processes without second-moment or $x \log x$ assumptions.
All results are proved under standard Lean axioms.

## Main definitions

- `ProbabilityTheory.gwSlowlyVaryingAtTop`: Seneta's step-interpolated norming function at
  $+\infty$.
- `ProbabilityTheory.gwSlowlyVaryingAtZero`: Seneta's step-interpolated norming function at $0^+$,
  defined by inversion from `gwSlowlyVaryingAtTop`.

## Main results

- `ProbabilityTheory.kolmogorovConstant_lt_gwExtinctionProb`,
  `ProbabilityTheory.kolmogorovConstant_lt_one`,
  `ProbabilityTheory.one_lt_inv_kolmogorovConstant`: strict upper bound
  $\kappa(\mu) < q_{\mathrm{ext}}(\mu) \le 1$ and $\kappa(\mu)^{-1} > 1$ when $\kappa(\mu) > 0$.
- `ProbabilityTheory.tendsto_gwResidual_succ_div_gwResidual`: ratio convergence
  $R_{n+1}(\mu, 0) / (\gamma(\mu) R_n(\mu, 0)) \to 1$.
- `ProbabilityTheory.gwSlowlyVaryingAtTop_inv_pow`, `ProbabilityTheory.gwSlowlyVaryingAtZero_pow`:
  exact evaluation of Seneta's step-interpolations along powers of $\gamma(\mu)$.
- `ProbabilityTheory.isSlowlyVarying_gwSlowlyVaryingAtTop`,
  `ProbabilityTheory.isSlowlyVaryingAtZero_gwSlowlyVaryingAtZero`: Karamata slow variation of
  Seneta's norming functions at $+\infty$ and $0^+$.

## References

- E. Seneta, "Functional equations and the Galton–Watson process", *Adv. in Appl. Probab.* **1**
  (1969), 1–42, doi:10.1017/s0001867800036880.
- C. C. Heyde, "Extension of a Result of Seneta for the Super-Critical Galton–Watson Process",
  *Ann. Math. Statist.* **41** (1970), no. 2, 739–742, doi:10.1214/aoms/1177697127.
- K. B. Athreya and P. E. Ney, *Branching Processes*, Springer, 1972,
  doi:10.1007/978-3-642-65371-1.
- E. Seneta, "Regularly varying functions in the theory of simple branching processes",
  *Adv. in Appl. Probab.* **6** (1974), no. 3, 408–420, doi:10.1017/s0001867800039902.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace ProbabilityTheory

/-! ### 1. Strict upper bound on Kolmogorov's constant -/

section StrictUpperBound

/-- Mean value theorem for the probability generating function on `[x, q]`, expressing the
difference quotient `(q - G_μ(x)) / (q - x)` as `G_μ'(c)` for some `c ∈ (x, q)`. -/
private lemma exists_deriv_pgf_eq_residual_div (μ : Measure ℕ) [HasFiniteOffspringMean μ]
    {x : ℝ} (hx : x ∈ Ico 0 (gwExtinctionProb μ)) :
    ∃ c ∈ Ioo x (gwExtinctionProb μ),
      (gwExtinctionProb μ - TauCeti.Probability.pgf id μ x) / (gwExtinctionProb μ - x) =
        deriv (TauCeti.Probability.pgf id μ) c := by
  set q := gwExtinctionProb μ
  have hq1 : q ≤ 1 := (gwExtinctionProb_mem_Icc μ).2
  let d₁ : ℝ → ℝ := fun z ↦
    if z < q then deriv (TauCeti.Probability.pgf id μ) z else gwExtinctionSlope μ
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (TauCeti.Probability.pgf id μ) d₁ hx.2
    ((continuousOn_pgf_Icc_unit μ).mono (Icc_subset_Icc (by linarith [hx.1]) hq1))
    fun z hz ↦ by
      have hz_mem : z ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [hx.1, hz.1], hz.2.trans_le hq1⟩
      simpa [d₁, hz.2] using pgf_hasDerivAt (μ := μ) hz_mem
  refine ⟨c, hc, ?_⟩
  have hd1_c : d₁ c = deriv (TauCeti.Probability.pgf id μ) c := ite_eq_left hc.2
  rw [← hd1_c, hslope, pgf_gwExtinctionProb μ]

/-- Strict upper bound on Kolmogorov's constant: for a finite-mean offspring law $\mu$ with
$\mu(\{0\}) > 0$ and $\mu_{\mathbb{R}}(\{0\}) + \mu_{\mathbb{R}}(\{1\}) < 1$, one has
$\kappa(\mu) < q_{\mathrm{ext}}(\mu)$. -/
theorem kolmogorovConstant_lt_gwExtinctionProb (μ : Measure ℕ) [HasFiniteOffspringMean μ]
    (h0 : 0 < μ {0}) (h01 : μ.real {0} + μ.real {1} < 1) :
    kolmogorovConstant μ < gwExtinctionProb μ := by
  set q := gwExtinctionProb μ
  set γ := gwExtinctionSlope μ
  have hq0 : 0 < q := gwExtinctionProb_pos_of_singleton_zero_pos μ h0
  have hq1 : q ≤ 1 := (gwExtinctionProb_mem_Icc μ).2
  have hγ0 : 0 < γ := gwExtinctionSlope_pos μ h0 h01
  have hsupp := exists_two_le_singleton_ne_zero_of_add_lt_one μ h01
  obtain ⟨c, hc, hslope⟩ := exists_deriv_pgf_eq_residual_div μ ⟨le_rfl, hq0⟩
  have hdc_lt : deriv (TauCeti.Probability.pgf id μ) c < γ := by
    rcases eq_or_lt_of_le hq1 with hqeq | hqlt
    · have hc_lt : c < (c + 1) / 2 := by linarith [hc.2, hqeq]
      have hc'_lt1 : (c + 1) / 2 < 1 := by linarith [hc.2, hqeq]
      have h1 : deriv (TauCeti.Probability.pgf id μ) c <
          deriv (TauCeti.Probability.pgf id μ) ((c + 1) / 2) :=
        strictMonoOn_deriv_pgf μ hsupp ⟨hc.1.le, hc.2.trans_le hq1⟩
          ⟨by linarith [hc.1], hc'_lt1⟩ hc_lt
      have hlim : Tendsto (deriv (TauCeti.Probability.pgf id μ)) (𝓝[<] 1) (𝓝 γ) := by
        simpa [q, hqeq] using tendsto_deriv_pgf_nhdsLT_gwExtinctionProb μ
      have h2 : deriv (TauCeti.Probability.pgf id μ) ((c + 1) / 2) ≤ γ := by
        refine ge_of_tendsto hlim ?_
        filter_upwards [Ico_mem_nhdsLT hc'_lt1] with z hz
        exact monotoneOn_deriv_pgf μ ⟨by linarith [hc.1], hc'_lt1⟩
          ⟨(by linarith [hc.1] : 0 ≤ (c + 1) / 2).trans hz.1, hz.2⟩ hz.1
      exact h1.trans_le h2
    · have hγ_eq : γ = deriv (TauCeti.Probability.pgf id μ) q := by
        rw [show γ = gwExtinctionSlope μ from rfl, gwExtinctionSlope_def, ite_eq_left hqlt]
      rw [hγ_eq]
      exact strictMonoOn_deriv_pgf μ hsupp ⟨hc.1.le, hc.2.trans hqlt⟩
        ⟨hq0.le, hqlt⟩ hc.2
  have hslope_eq : gwResidual μ 1 0 / q = deriv (TauCeti.Probability.pgf id μ) c := by
    simpa only [sub_zero, gwResidual_apply, Function.iterate_one] using hslope
  have h1_lt : gwResidual μ 1 0 / γ ^ 1 < q := by
    rw [pow_one, div_lt_iff₀ hγ0]
    have hslope_mul : gwResidual μ 1 0 = deriv (TauCeti.Probability.pgf id μ) c * q :=
      (div_eq_iff hq0.ne').mp hslope_eq
    nlinarith [hdc_lt, hslope_mul]
  have hle_1 : kolmogorovConstant μ ≤ gwResidual μ 1 0 / γ ^ 1 := by
    rw [kolmogorovConstant_def]
    exact le_of_tendsto (tendsto_gwResidual_div_pow_of_mem_Ico μ h0 h01 ⟨le_rfl, hq0⟩)
      (eventually_atTop.mpr ⟨1, fun _ hn ↦
        antitone_gwResidual_div_pow μ h0 h01 ⟨le_rfl, hq0⟩ hn⟩)
  exact hle_1.trans_lt h1_lt

/-- Under `[HasFiniteOffspringMean μ]`, `0 < μ {0}`, and `μ.real {0} + μ.real {1} < 1`,
`kolmogorovConstant μ < 1`. -/
theorem kolmogorovConstant_lt_one (μ : Measure ℕ) [HasFiniteOffspringMean μ]
    (h0 : 0 < μ {0}) (h01 : μ.real {0} + μ.real {1} < 1) :
    kolmogorovConstant μ < 1 :=
  (kolmogorovConstant_lt_gwExtinctionProb μ h0 h01).trans_le (gwExtinctionProb_mem_Icc μ).2

/-- Whenever `0 < kolmogorovConstant μ` under the standard non-degeneracy assumptions,
`1 < (kolmogorovConstant μ)⁻¹`. -/
theorem one_lt_inv_kolmogorovConstant (μ : Measure ℕ) [HasFiniteOffspringMean μ]
    (h0 : 0 < μ {0}) (h01 : μ.real {0} + μ.real {1} < 1) (hk : 0 < kolmogorovConstant μ) :
    1 < (kolmogorovConstant μ)⁻¹ :=
  (one_lt_inv₀ hk).mpr (kolmogorovConstant_lt_one μ h0 h01)

end StrictUpperBound

/-! ### 2. Seneta's slow-variation theorem -/

section SenetaSlowVariation

/-- Seneta ratio convergence: under `[HasFiniteOffspringMean μ]`, `0 < μ {0}`, and
`μ.real {0} + μ.real {1} < 1`,
`gwResidual μ (n + 1) 0 / (gwExtinctionSlope μ * gwResidual μ n 0) → 1`. -/
theorem tendsto_gwResidual_succ_div_gwResidual (μ : Measure ℕ) [HasFiniteOffspringMean μ]
    (h0 : 0 < μ {0}) (h01 : μ.real {0} + μ.real {1} < 1) :
    Tendsto (fun n : ℕ ↦ gwResidual μ (n + 1) 0 / (gwExtinctionSlope μ * gwResidual μ n 0))
      atTop (𝓝 1) := by
  set q := gwExtinctionProb μ
  set γ := gwExtinctionSlope μ
  have hq0 : 0 < q := gwExtinctionProb_pos_of_singleton_zero_pos μ h0
  have hγ0 : 0 < γ := gwExtinctionSlope_pos μ h0 h01
  have h_ex : ∀ n : ℕ, ∃ c ∈ Ioo ((TauCeti.Probability.pgf id μ)^[n] 0) q,
      gwResidual μ (n + 1) 0 / gwResidual μ n 0 = deriv (TauCeti.Probability.pgf id μ) c := by
    intro n
    obtain ⟨c, hc, hslope⟩ :=
      exists_deriv_pgf_eq_residual_div μ (iterate_pgf_mem_Ico μ h01 ⟨le_rfl, hq0⟩ n)
    exact ⟨c, hc, by simpa only [gwResidual_apply, Function.iterate_succ_apply'] using hslope⟩
  choose c hc_mem hc_eq using h_ex
  have hc_tend : Tendsto c atTop (𝓝[<] q) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (tendsto_of_tendsto_of_tendsto_of_le_of_le (tendsto_iterate_pgf_zero μ)
        tendsto_const_nhds (fun n ↦ (hc_mem n).1.le) (fun n ↦ (hc_mem n).2.le))
      (Eventually.of_forall fun n ↦ (hc_mem n).2)
  have hderiv_tend : Tendsto (fun n : ℕ ↦ gwResidual μ (n + 1) 0 / gwResidual μ n 0)
      atTop (𝓝 γ) := by
    simp_rw [hc_eq]
    exact (tendsto_deriv_pgf_nhdsLT_gwExtinctionProb μ).comp hc_tend
  have hdiv := hderiv_tend.div_const γ
  rw [div_self hγ0.ne'] at hdiv
  refine hdiv.congr fun n ↦ ?_
  rw [div_div, mul_comm (gwResidual μ n 0) γ]

/-- Seneta's slowly varying step-interpolation at $+\infty$, defined as
$\gamma(\mu)^n / R_n(\mu, 0)$ at $n = \lfloor \log x / (-\log \gamma(\mu)) \rfloor$ whenever
$\gamma(\mu) \in (0, 1)$ and $x \ge 1$, and $1$ otherwise. -/
@[expose] def gwSlowlyVaryingAtTop (μ : Measure ℕ) (x : ℝ) : ℝ :=
  if gwExtinctionSlope μ ∈ Ioo (0 : ℝ) 1 ∧ 1 ≤ x then
    (gwExtinctionSlope μ) ^ Nat.floor (Real.log x / (-Real.log (gwExtinctionSlope μ))) /
      gwResidual μ (Nat.floor (Real.log x / (-Real.log (gwExtinctionSlope μ)))) 0
  else 1

/-- Definitional unfolding of `ProbabilityTheory.gwSlowlyVaryingAtTop`. -/
theorem gwSlowlyVaryingAtTop_def (μ : Measure ℕ) :
    gwSlowlyVaryingAtTop μ = fun x : ℝ ↦
      if gwExtinctionSlope μ ∈ Ioo (0 : ℝ) 1 ∧ 1 ≤ x then
        (gwExtinctionSlope μ) ^ Nat.floor (Real.log x / (-Real.log (gwExtinctionSlope μ))) /
          gwResidual μ (Nat.floor (Real.log x / (-Real.log (gwExtinctionSlope μ)))) 0
      else 1 := rfl

/-- Pointwise evaluation of `ProbabilityTheory.gwSlowlyVaryingAtTop`. -/
theorem gwSlowlyVaryingAtTop_apply (μ : Measure ℕ) (x : ℝ) :
    gwSlowlyVaryingAtTop μ x =
      if gwExtinctionSlope μ ∈ Ioo (0 : ℝ) 1 ∧ 1 ≤ x then
        (gwExtinctionSlope μ) ^ Nat.floor (Real.log x / (-Real.log (gwExtinctionSlope μ))) /
          gwResidual μ (Nat.floor (Real.log x / (-Real.log (gwExtinctionSlope μ)))) 0
      else 1 := rfl

/-- Seneta's slowly varying step-interpolation at $0^+$, defined by inversion
`gwSlowlyVaryingAtZero μ u = gwSlowlyVaryingAtTop μ u⁻¹`. -/
@[expose] def gwSlowlyVaryingAtZero (μ : Measure ℕ) (u : ℝ) : ℝ :=
  gwSlowlyVaryingAtTop μ u⁻¹

/-- Definitional unfolding of `ProbabilityTheory.gwSlowlyVaryingAtZero`. -/
theorem gwSlowlyVaryingAtZero_def (μ : Measure ℕ) :
    gwSlowlyVaryingAtZero μ = fun u : ℝ ↦ gwSlowlyVaryingAtTop μ u⁻¹ := rfl

/-- Pointwise evaluation of `ProbabilityTheory.gwSlowlyVaryingAtZero`. -/
@[grind =]
theorem gwSlowlyVaryingAtZero_apply (μ : Measure ℕ) (u : ℝ) :
    gwSlowlyVaryingAtZero μ u = gwSlowlyVaryingAtTop μ u⁻¹ := rfl

/-- Exact evaluation of `gwSlowlyVaryingAtTop μ` at `(gwExtinctionSlope μ ^ n)⁻¹`. -/
theorem gwSlowlyVaryingAtTop_inv_pow (μ : Measure ℕ)
    (hγ : gwExtinctionSlope μ ∈ Ioo (0 : ℝ) 1) (n : ℕ) :
    gwSlowlyVaryingAtTop μ ((gwExtinctionSlope μ ^ n)⁻¹) =
      (gwExtinctionSlope μ) ^ n / gwResidual μ n 0 := by
  set γ := gwExtinctionSlope μ
  have hpow_pos : 0 < γ ^ n := pow_pos hγ.1 n
  have hpow_le : γ ^ n ≤ 1 := pow_le_one₀ hγ.1.le hγ.2.le
  have h_one_le : 1 ≤ (γ ^ n)⁻¹ := (one_le_inv₀ hpow_pos).mpr hpow_le
  have hlog_ne : Real.log γ ≠ 0 := (Real.log_neg hγ.1 hγ.2).ne
  have hdiv : Real.log (γ ^ n)⁻¹ / (-Real.log γ) = (n : ℝ) := by
    rw [Real.log_inv, Real.log_pow, neg_div_neg_eq, mul_div_cancel_right₀ _ hlog_ne]
  rw [gwSlowlyVaryingAtTop_apply, ite_eq_left ⟨hγ, h_one_le⟩, hdiv, Nat.floor_natCast]

/-- Exact evaluation of `gwSlowlyVaryingAtZero μ` at `(gwExtinctionSlope μ) ^ n`. -/
theorem gwSlowlyVaryingAtZero_pow (μ : Measure ℕ)
    (hγ : gwExtinctionSlope μ ∈ Ioo (0 : ℝ) 1) (n : ℕ) :
    gwSlowlyVaryingAtZero μ ((gwExtinctionSlope μ) ^ n) =
      (gwExtinctionSlope μ) ^ n / gwResidual μ n 0 := by
  rw [gwSlowlyVaryingAtZero_apply, gwSlowlyVaryingAtTop_inv_pow μ hγ n]

private lemma tendsto_ratio_add_of_tendsto_succ {u : ℕ → ℝ} (hu_pos : ∀ n : ℕ, 0 < u n)
    (hu : Tendsto (fun n : ℕ ↦ u (n + 1) / u n) atTop (𝓝 1)) (j : ℕ) :
    Tendsto (fun n : ℕ ↦ u (n + j) / u n) atTop (𝓝 1) := by
  induction j with
  | zero =>
    simp_rw [Nat.add_zero, div_self (hu_pos _).ne']
    exact tendsto_const_nhds
  | succ j ih =>
    have hstep : Tendsto (fun n : ℕ ↦ u (n + j + 1) / u (n + j)) atTop (𝓝 1) :=
      (tendsto_add_atTop_iff_nat j).mpr hu
    have hmul := hstep.mul ih
    rw [one_mul] at hmul
    refine hmul.congr fun n ↦ ?_
    have hne : u (n + j) ≠ 0 := (hu_pos (n + j)).ne'
    have heq : n + (j + 1) = n + j + 1 := by omega
    rw [heq]
    field_simp [hne]

private lemma exists_uniform_ratio_bound_of_tendsto_succ {u : ℕ → ℝ} (hu_pos : ∀ n : ℕ, 0 < u n)
    (hu : Tendsto (fun n : ℕ ↦ u (n + 1) / u n) atTop (𝓝 1)) (K : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ k ≥ N₀, ∀ j ≤ K,
      |u (k + j) / u k - 1| < ε ∧ |u k / u (k + j) - 1| < ε := by
  have h_each : ∀ j : ℕ, ∃ N : ℕ, ∀ k ≥ N,
      |u (k + j) / u k - 1| < ε ∧ |u k / u (k + j) - 1| < ε := fun j ↦ by
    have h_add := tendsto_ratio_add_of_tendsto_succ hu_pos hu j
    have hinv : Tendsto (fun k : ℕ ↦ u k / u (k + j)) atTop (𝓝 1) := by
      simpa only [inv_div, inv_one] using h_add.inv₀ one_ne_zero
    obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp h_add ε hε
    obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp hinv ε hε
    exact ⟨max N₁ N₂, fun k hk ↦
      ⟨by simpa only [Real.dist_eq] using hN₁ k ((le_max_left _ _).trans hk),
       by simpa only [Real.dist_eq] using hN₂ k ((le_max_right _ _).trans hk)⟩⟩
  choose N hN using h_each
  exact ⟨(Finset.Iic K).sup N, fun k hk j hj ↦
    hN j k ((Finset.le_sup (f := N) (Finset.mem_Iic.mpr hj)).trans hk)⟩

/-- Seneta's slow-variation theorem at $+\infty$: under `[HasFiniteOffspringMean μ]`,
`0 < μ {0}`, `μ.real {0} + μ.real {1} < 1`, and `offspringMean μ ≠ 1`,
`gwSlowlyVaryingAtTop μ` is slowly varying at $+\infty$ (without requiring $x \log x$ or finite
second moments). -/
theorem isSlowlyVarying_gwSlowlyVaryingAtTop (μ : Measure ℕ) [HasFiniteOffspringMean μ]
    (h0 : 0 < μ {0}) (h01 : μ.real {0} + μ.real {1} < 1) (hm : offspringMean μ ≠ 1) :
    Asymptotics.IsSlowlyVarying (gwSlowlyVaryingAtTop μ) := by
  -- Step 1: Verify positivity and step-ratio convergence of `u n = γ ^ n / R_n(μ, 0)`.
  set γ := gwExtinctionSlope μ
  have hq0 : 0 < gwExtinctionProb μ := gwExtinctionProb_pos_of_singleton_zero_pos μ h0
  have hγ0 : 0 < γ := gwExtinctionSlope_pos μ h0 h01
  have hγ1 : γ < 1 := gwExtinctionSlope_lt_one μ h01 hm
  have hγ : γ ∈ Ioo (0 : ℝ) 1 := ⟨hγ0, hγ1⟩
  have hneg_pos : 0 < -Real.log γ := neg_pos.mpr (Real.log_neg hγ0 hγ1)
  let u : ℕ → ℝ := fun n ↦ γ ^ n / gwResidual μ n 0
  have hu_pos : ∀ n : ℕ, 0 < u n := fun n ↦
    div_pos (pow_pos hγ0 n) (gwResidual_pos_of_mem_Ico μ h01 ⟨le_rfl, hq0⟩ n)
  have hL_pos : ∀ x : ℝ, 0 < gwSlowlyVaryingAtTop μ x := fun x ↦ by
    rw [gwSlowlyVaryingAtTop_apply]
    split_ifs
    · exact hu_pos _
    · exact zero_lt_one
  refine ⟨Eventually.of_forall hL_pos, fun c hc ↦ ?_⟩
  have hu_succ : Tendsto (fun n : ℕ ↦ u (n + 1) / u n) atTop (𝓝 1) := by
    have hinv := (tendsto_gwResidual_succ_div_gwResidual μ h0 h01).inv₀ one_ne_zero
    rw [inv_one] at hinv
    refine hinv.congr fun n ↦ ?_
    dsimp only [u, γ]
    have hne : gwResidual μ (n + 1) 0 ≠ 0 :=
      (gwResidual_pos_of_mem_Ico μ h01 ⟨le_rfl, hq0⟩ (n + 1)).ne'
    have hne0 : gwResidual μ n 0 ≠ 0 :=
      (gwResidual_pos_of_mem_Ico μ h01 ⟨le_rfl, hq0⟩ n).ne'
    rw [pow_succ']
    field_simp [hne, hne0, (pow_pos hγ0 n).ne', hγ0.ne']
    exact (mul_div_cancel_right₀ _ (pow_pos hγ0 n).ne').symm
  -- Step 2: Uniformize finite-shift ratios up to `K = ⌈|log c| / (-log γ)⌉ + 1`.
  let K : ℕ := Nat.ceil (|Real.log c| / (-Real.log γ)) + 1
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N₀, hN₀⟩ := exists_uniform_ratio_bound_of_tendsto_succ hu_pos hu_succ K hε
  -- Step 3: Compare floor indices for `x` and `c * x` when `x` is sufficiently large.
  let B : ℝ := Real.exp ((N₀ : ℝ) * (-Real.log γ))
  have hfloor_ge {y : ℝ} (hy1 : 1 ≤ y) (hyB : B ≤ y) :
      N₀ ≤ Nat.floor (Real.log y / (-Real.log γ)) := by
    have hlog : (N₀ : ℝ) ≤ Real.log y / (-Real.log γ) := by
      rw [le_div_iff₀ hneg_pos, ← Real.log_exp ((N₀ : ℝ) * (-Real.log γ))]
      exact Real.log_le_log (Real.exp_pos _) hyB
    exact (Nat.le_floor_iff (div_nonneg (Real.log_nonneg hy1) hneg_pos.le)).mpr hlog
  refine ⟨max 1 (max c⁻¹ (max B (B / c))), fun x hx ↦ ?_⟩
  have hx1 : 1 ≤ x := (le_max_left _ _).trans hx
  have hcx1 : 1 ≤ c * x := by
    have hc_inv : c⁻¹ ≤ x := (le_max_left _ _).trans ((le_max_right _ _).trans hx)
    calc 1 = c * c⁻¹ := (mul_inv_cancel₀ hc.ne').symm
      _ ≤ c * x := mul_le_mul_of_nonneg_left hc_inv hc.le
  have hxB : B ≤ x := (le_max_left _ _).trans ((le_max_right _ _).trans
    ((le_max_right _ _).trans hx))
  have hcxB : B ≤ c * x := by
    have hbc : B / c ≤ x := (le_max_right _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans hx))
    exact (div_le_iff₀' hc).mp hbc
  let nx : ℕ := Nat.floor (Real.log x / (-Real.log γ))
  let mx : ℕ := Nat.floor (Real.log (c * x) / (-Real.log γ))
  have hnx_ge : N₀ ≤ nx := hfloor_ge hx1 hxB
  have hmx_ge : N₀ ≤ mx := hfloor_ge hcx1 hcxB
  have hdiff_le : ((mx : ℝ) - (nx : ℝ)) ≤ (K : ℝ) ∧ ((nx : ℝ) - (mx : ℝ)) ≤ (K : ℝ) := by
    have hnx_lt : Real.log x / (-Real.log γ) < (nx : ℝ) + 1 := Nat.lt_floor_add_one _
    have hmx_le : (mx : ℝ) ≤ Real.log (c * x) / (-Real.log γ) :=
      Nat.floor_le (div_nonneg (Real.log_nonneg hcx1) hneg_pos.le)
    have hmx_lt : Real.log (c * x) / (-Real.log γ) < (mx : ℝ) + 1 := Nat.lt_floor_add_one _
    have hnx_le : (nx : ℝ) ≤ Real.log x / (-Real.log γ) :=
      Nat.floor_le (div_nonneg (Real.log_nonneg hx1) hneg_pos.le)
    have hlog_cx : Real.log (c * x) = Real.log c + Real.log x :=
      Real.log_mul hc.ne' (zero_lt_one.trans_le hx1).ne'
    have hK_ge : |Real.log c| / (-Real.log γ) + 1 ≤ (K : ℝ) := by
      dsimp only [K]; push_cast; linarith [Nat.le_ceil (|Real.log c| / (-Real.log γ))]
    have h1 : Real.log c / (-Real.log γ) ≤ |Real.log c| / (-Real.log γ) :=
      div_le_div_of_nonneg_right (le_abs_self _) hneg_pos.le
    have h2 : -(Real.log c / (-Real.log γ)) ≤ |Real.log c| / (-Real.log γ) := by
      rw [← neg_div]
      exact div_le_div_of_nonneg_right (neg_le_abs _) hneg_pos.le
    rw [hlog_cx, add_div] at hmx_le hmx_lt
    exact ⟨by linarith, by linarith⟩
  have heq_x : gwSlowlyVaryingAtTop μ x = u nx := by
    rw [gwSlowlyVaryingAtTop_apply, ite_eq_left ⟨hγ, hx1⟩]
  have heq_cx : gwSlowlyVaryingAtTop μ (c * x) = u mx := by
    rw [gwSlowlyVaryingAtTop_apply, ite_eq_left ⟨hγ, hcx1⟩]
  rw [Real.dist_eq, heq_cx, heq_x]
  rcases le_total nx mx with hnm | hmn
  · have h_add : mx = nx + (mx - nx) := (Nat.add_sub_cancel' hnm).symm
    have hj_le : mx - nx ≤ K := by
      have : ((mx - nx : ℕ) : ℝ) ≤ (K : ℝ) := by
        rw [Nat.cast_sub hnm]; exact hdiff_le.1
      exact_mod_cast this
    rw [h_add]
    exact (hN₀ nx hnx_ge (mx - nx) hj_le).1
  · have h_add : nx = mx + (nx - mx) := (Nat.add_sub_cancel' hmn).symm
    have hj_le : nx - mx ≤ K := by
      have : ((nx - mx : ℕ) : ℝ) ≤ (K : ℝ) := by
        rw [Nat.cast_sub hmn]; exact hdiff_le.2
      exact_mod_cast this
    rw [h_add]
    exact (hN₀ mx hmx_ge (nx - mx) hj_le).2

/-- Seneta's slow-variation theorem at $0^+$: under `[HasFiniteOffspringMean μ]`,
`0 < μ {0}`, `μ.real {0} + μ.real {1} < 1`, and `offspringMean μ ≠ 1`,
`gwSlowlyVaryingAtZero μ` is slowly varying at $0^+$. -/
theorem isSlowlyVaryingAtZero_gwSlowlyVaryingAtZero (μ : Measure ℕ) [HasFiniteOffspringMean μ]
    (h0 : 0 < μ {0}) (h01 : μ.real {0} + μ.real {1} < 1) (hm : offspringMean μ ≠ 1) :
    Asymptotics.IsSlowlyVaryingAtZero (gwSlowlyVaryingAtZero μ) :=
  Asymptotics.isSlowlyVarying_iff_isSlowlyVaryingAtZero_inv.mp
    (isSlowlyVarying_gwSlowlyVaryingAtTop μ h0 h01 hm)

end SenetaSlowVariation

end ProbabilityTheory
