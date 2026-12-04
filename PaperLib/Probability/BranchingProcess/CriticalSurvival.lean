module

public import PaperLib.Probability.BranchingProcess.Extinction

import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import TauCeti.MeasureTheory.Function.L1Space.Integrable

/-!
# Subcritical Logarithmic Decay and Critical Kolmogorov Survival Asymptotics

This module establishes the asymptotic survival rates for subcritical and critical Galton–Watson
branching processes, building on `PaperLib.Probability.BranchingProcess.Extinction`:

1. **Bounded offspring truncation and monotone survival comparison**:
   `ProbabilityTheory.gwTruncOffspringMeasure` $\mu^{(L)} = \mu \circ (k \mapsto \mathbf{1}_{k \le
   L} k)_*$, showing $G_\mu(s) \le G_{\mu^{(L)}}(s)$ on $[0, 1]$,
   $\nu_n(\mu^{(L)})_{\mathbb{R}}(\mathbb{N}_{\ge 1}) \le
   \nu_n(\mu)_{\mathbb{R}}(\mathbb{N}_{\ge 1})$, and monotone convergence $m(\mu^{(L)}) \to m(\mu)$
   under `ProbabilityTheory.HasFiniteOffspringMean`.
2. **Subcritical exponential survival asymptotic (without second-moment or $L \log L$ hypotheses)**:
   for every `ProbabilityTheory.IsSubcriticalOffspring` law $\mu$ with $m(\mu) > 0$,
   $\lim_{n \to \infty} n^{-1} \log \nu_n(\mu)_{\mathbb{R}}(\mathbb{N}_{\ge 1}) = \log m(\mu)$
   via
`ProbabilityTheory.tendsto_inv_mul_log_gwDescendantMeasure_real_Ici_one_of_isSubcriticalOffspring`,
   together with the degenerate $m(\mu) = 0$ extinction boundary.
3. **Offspring variance and Kolmogorov critical survival asymptotic**:
   `ProbabilityTheory.offspringVariance`, positivity $\sigma^2(\mu) > 0$ under
   `ProbabilityTheory.IsCriticalOffspring`, $\mu_{\mathbb{R}}(\{1\}) < 1$, and finite second moment,
   the left-hand generating-function reciprocal asymptotic
   $(1 - G_\mu(s))^{-1} - (1 - s)^{-1} \to \sigma^2(\mu) / 2$ as $s \uparrow 1$
   (`ProbabilityTheory.tendsto_inv_one_sub_pgf_sub_inv_nhdsLT_one`), Kolmogorov's critical survival
   asymptotic $n\,\nu_n(\mu)_{\mathbb{R}}(\mathbb{N}_{\ge 1}) \to 2 / \sigma^2(\mu)$
   (`ProbabilityTheory.tendsto_mul_gwDescendantMeasure_real_Ici_one_of_isCriticalOffspring`), and
   its uniform $C / n$ lower bound.
4. **Non-vacuity and sharpness witnesses**:
   at-most-binary subcritical and critical laws separating $\sigma^2(\mu) = 1$ from the raw second
   moment $2$, together with the deterministic critical law $\delta_1$ where
   $\mu_{\mathbb{R}}(\{1\}) = 1$, $\sigma^2(\delta_1) = 0$, and $n\,\nu_n(\delta_1)_{\mathbb{R}}(
   \mathbb{N}_{\ge 1}) = n \to \infty$.

## Main declarations

- `ProbabilityTheory.gwTruncOffspringMeasure`, `ProbabilityTheory.offspringVariance`: bounded
  offspring truncation and offspring variance on `MeasureTheory.Measure ℕ`.
- `ProbabilityTheory.tendsto_offspringMean_gwTruncOffspringMeasure`,
  `ProbabilityTheory.gwDescendantMeasure_real_Ici_one_gwTruncOffspringMeasure_le`: truncation mean
  convergence and survival comparison.
- `ProbabilityTheory.tendsto_inv_mul_log_gwDescendantMeasure_real_Ici_one_of_isSubcriticalOffspring`
  gives the subcritical logarithmic survival asymptotic without second-moment assumptions.
- `ProbabilityTheory.offspringVariance_pos_of_isCriticalOffspring`,
  `ProbabilityTheory.tendsto_inv_one_sub_pgf_sub_inv_nhdsLT_one`,
  `ProbabilityTheory.tendsto_mul_gwDescendantMeasure_real_Ici_one_of_isCriticalOffspring`,
  `ProbabilityTheory.exists_pos_div_le_gwDescendantMeasure_real_Ici_one_of_isCriticalOffspring`:
  critical variance positivity, reciprocal PGF limit, and Kolmogorov critical survival asymptotic.
- `ProbabilityTheory.tendsto_inv_mul_log_gwDescendantMeasure_binary_subcritical`,
  `ProbabilityTheory.tendsto_mul_gwDescendantMeasure_binary_critical`,
  `ProbabilityTheory.dirac_one_critical_survival_sharpness`: non-vacuity and sharpness witnesses.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal MeasureTheory Topology

namespace ProbabilityTheory

/-! ### 1. Bounded offspring truncation and monotone survival comparison -/

section Truncation

private lemma monotoneOn_pgf_Icc (μ : Measure ℕ) [IsFiniteMeasure μ] :
    MonotoneOn (TauCeti.Probability.pgf id μ) (Icc (0 : ℝ) 1) := by
  intro s₁ hs₁ s₂ hs₂ hle
  have habs₁ : |s₁| ≤ 1 := abs_le.mpr ⟨by linarith [hs₁.1], hs₁.2⟩
  have habs₂ : |s₂| ≤ 1 := abs_le.mpr ⟨by linarith [hs₂.1], hs₂.2⟩
  rw [TauCeti.Probability.pgf_def, TauCeti.Probability.pgf_def]
  exact integral_mono
    (TauCeti.Probability.integrable_pow_of_abs_le_one aemeasurable_id habs₁)
    (TauCeti.Probability.integrable_pow_of_abs_le_one aemeasurable_id habs₂)
    fun k ↦ pow_le_pow_left₀ hs₁.1 hle k

private lemma continuousOn_pgf_Icc (μ : Measure ℕ) [IsFiniteMeasure μ] :
    ContinuousOn (TauCeti.Probability.pgf id μ) (Icc (-1 : ℝ) 1) := by
  have hsum : Summable (fun k : ℕ ↦ μ.real {k}) := by
    simpa using summable_measureReal_mul_norm_of_integrable (integrable_const (μ := μ) (1 : ℝ))
  have hunif : TendstoUniformlyOn (fun (fs : Finset ℕ) (t : ℝ) ↦ ∑ k ∈ fs, μ.real {k} * t ^ k)
      (fun t : ℝ ↦ ∑' k : ℕ, μ.real {k} * t ^ k) atTop (Icc (-1 : ℝ) 1) :=
    tendstoUniformlyOn_tsum hsum fun k t ht ↦ by
      have htabs : |t| ≤ 1 := abs_le.mpr ht
      rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg, norm_pow, Real.norm_eq_abs]
      exact mul_le_of_le_one_right measureReal_nonneg (pow_le_one₀ (abs_nonneg t) htabs)
  have hcont : ContinuousOn (fun t : ℝ ↦ ∑' k : ℕ, μ.real {k} * t ^ k) (Icc (-1 : ℝ) 1) :=
    hunif.continuousOn ((Eventually.of_forall fun fs : Finset ℕ ↦
      continuousOn_finsetSum fs fun k _ ↦ continuousOn_const.mul (continuousOn_pow k)).frequently)
  exact hcont.congr fun t ht ↦ TauCeti.Probability.pgf_eq_tsum μ (abs_le.mpr ht)

private lemma integrable_of_Ioi_eq_zero {ν : Measure ℕ} [IsFiniteMeasure ν] {L : ℕ}
    (hL : ν (Ioi L) = 0) (f : ℕ → ℝ) : Integrable f ν := by
  refine (integrable_const ((Finset.range (L + 1)).sup'
    ⟨0, Finset.mem_range.mpr (Nat.succ_pos L)⟩ (fun k ↦ ‖f k‖))).mono' (by fun_prop) ?_
  have hae : ∀ᵐ k : ℕ ∂ν, k ≤ L := by
    rw [ae_iff]
    rwa [show {k : ℕ | ¬ k ≤ L} = Ioi L by ext k; simp [mem_Ioi]]
  filter_upwards [hae] with k hk
  exact Finset.le_sup' (f := fun j ↦ ‖f j‖) (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))

/-- Bounded offspring truncation $\mu^{(L)}$ on $\mathbb{N}$, obtained as the pushforward of $\mu$
under $k \mapsto \mathbf{1}_{k \le L}\,k$ (redirecting offspring counts strictly above $L$ to $0$).
-/
@[expose]
def gwTruncOffspringMeasure (μ : Measure ℕ) (L : ℕ) : Measure ℕ :=
  μ.map (fun k ↦ if k ≤ L then k else 0)

/-- Definitional unfolding of `ProbabilityTheory.gwTruncOffspringMeasure`. -/
theorem gwTruncOffspringMeasure_def (μ : Measure ℕ) (L : ℕ) :
    gwTruncOffspringMeasure μ L = μ.map (fun k ↦ if k ≤ L then k else 0) := rfl

/-- Evaluation of `ProbabilityTheory.gwTruncOffspringMeasure` on a set $A \subseteq \mathbb{N}$. -/
@[simp, grind =]
theorem gwTruncOffspringMeasure_apply (μ : Measure ℕ) (L : ℕ) (A : Set ℕ) :
    gwTruncOffspringMeasure μ L A = μ ((fun k : ℕ ↦ if k ≤ L then k else 0) ⁻¹' A) := by
  rw [gwTruncOffspringMeasure_def, Measure.map_apply (measurable_of_countable _) .of_discrete]

/-- Truncating the zero measure yields the zero measure. -/
@[simp, grind =]
theorem gwTruncOffspringMeasure_zero_measure (L : ℕ) :
    gwTruncOffspringMeasure 0 L = 0 := by
  rw [gwTruncOffspringMeasure_def, Measure.map_zero]

/-- The truncated offspring law $\mu^{(L)}$ assigns zero mass above $L$. -/
theorem gwTruncOffspringMeasure_Ioi (μ : Measure ℕ) (L : ℕ) :
    gwTruncOffspringMeasure μ L (Ioi L) = 0 := by
  rw [gwTruncOffspringMeasure_apply]
  have hempty : (fun k : ℕ ↦ if k ≤ L then k else 0) ⁻¹' Ioi L = ∅ := by
    ext k
    simp only [mem_preimage, mem_Ioi, mem_empty_iff_false, iff_false]
    split_ifs with hk <;> omega
  rw [hempty, measure_empty]

/-- Truncating a finite measure on $\mathbb{N}$ yields a finite measure. -/
instance instIsFiniteMeasureGwTruncOffspringMeasure (μ : Measure ℕ) [IsFiniteMeasure μ] (L : ℕ) :
    IsFiniteMeasure (gwTruncOffspringMeasure μ L) := by
  rw [gwTruncOffspringMeasure_def]
  infer_instance

/-- Truncating a probability measure on $\mathbb{N}$ yields a probability measure. -/
instance instIsProbabilityMeasureGwTruncOffspringMeasure (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (L : ℕ) : IsProbabilityMeasure (gwTruncOffspringMeasure μ L) :=
  ⟨by rw [gwTruncOffspringMeasure_apply, preimage_univ, measure_univ]⟩

/-- Probability generating function of `ProbabilityTheory.gwTruncOffspringMeasure`:
$G_{\mu^{(L)}}(s) = \int_{\mathbb{N}} s^{\mathbf{1}_{k \le L}\,k}\,\mathrm{d}\mu(k)$. -/
@[simp, grind =]
theorem pgf_gwTruncOffspringMeasure (μ : Measure ℕ) (L : ℕ) (s : ℝ) :
    TauCeti.Probability.pgf id (gwTruncOffspringMeasure μ L) s =
      ∫ k : ℕ, s ^ (if k ≤ L then k else 0) ∂μ := by
  rw [gwTruncOffspringMeasure_def,
    TauCeti.Probability.pgf_map (measurable_of_countable _).aemeasurable,
    TauCeti.Probability.pgf_def]

/-- Offspring mean of `ProbabilityTheory.gwTruncOffspringMeasure`:
$m(\mu^{(L)}) = \int_{\mathbb{N}} \mathbf{1}_{k \le L}\,k\,\mathrm{d}\mu(k)$. -/
theorem offspringMean_gwTruncOffspringMeasure (μ : Measure ℕ) (L : ℕ) :
    offspringMean (gwTruncOffspringMeasure μ L) =
      ∫ k : ℕ, (if k ≤ L then (k : ℝ) else 0) ∂μ := by
  rw [offspringMean_def, gwTruncOffspringMeasure_def,
    integral_map (measurable_of_countable _).aemeasurable (by fun_prop)]
  congr 1
  funext k
  split_ifs <;> simp

/-- Under any finite measure $\mu$ on $\mathbb{N}$, the identity cast $k \mapsto (k : \mathbb{R})$
is integrable with respect to `ProbabilityTheory.gwTruncOffspringMeasure` $\mu\;L$. -/
theorem integrable_natCast_gwTruncOffspringMeasure (μ : Measure ℕ) [IsFiniteMeasure μ] (L : ℕ) :
    Integrable (fun k : ℕ ↦ (k : ℝ)) (gwTruncOffspringMeasure μ L) :=
  integrable_of_Ioi_eq_zero (gwTruncOffspringMeasure_Ioi μ L) _

/-- Truncating any probability measure $\mu$ on $\mathbb{N}$ gives a finite-mean offspring law.
-/
instance instHasFiniteOffspringMeanGwTruncOffspringMeasure (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (L : ℕ) : HasFiniteOffspringMean (gwTruncOffspringMeasure μ L) where
  toIsProbabilityMeasure := inferInstance
  integrable_natCast := integrable_natCast_gwTruncOffspringMeasure μ L

/-- Monotonicity of offspring mean under truncation: $m(\mu^{(L)}) \le m(\mu)$ for every
finite-mean offspring law $\mu$. -/
theorem offspringMean_gwTruncOffspringMeasure_le (μ : Measure ℕ) [hμ : HasFiniteOffspringMean μ]
    (L : ℕ) : offspringMean (gwTruncOffspringMeasure μ L) ≤ offspringMean μ := by
  rw [offspringMean_gwTruncOffspringMeasure, offspringMean_def]
  have hint : Integrable (fun k : ℕ ↦ if k ≤ L then (k : ℝ) else 0) μ :=
    hμ.integrable_natCast.mono' (by fun_prop) (Eventually.of_forall fun k ↦ by
      have hnn : 0 ≤ (if k ≤ L then (k : ℝ) else 0) := by split_ifs <;> positivity
      rw [Real.norm_of_nonneg hnn]
      split_ifs
      · exact le_rfl
      · exact Nat.cast_nonneg k)
  refine integral_mono hint hμ.integrable_natCast fun k ↦ ?_
  split_ifs
  · exact le_rfl
  · exact Nat.cast_nonneg k

/-- Truncating a subcritical finite-mean offspring law preserves subcriticality. -/
theorem isSubcriticalOffspring_gwTruncOffspringMeasure (μ : Measure ℕ)
    [hμ : IsSubcriticalOffspring μ] (L : ℕ) :
    IsSubcriticalOffspring (gwTruncOffspringMeasure μ L) where
  toHasFiniteOffspringMean := inferInstance
  offspringMean_lt_one :=
    (offspringMean_gwTruncOffspringMeasure_le μ L).trans_lt hμ.offspringMean_lt_one

/-- Generating-function comparison on $[0, 1]$: for every finite measure $\mu$ on $\mathbb{N}$ and
$s \in [0, 1]$, $G_\mu(s) \le G_{\mu^{(L)}}(s)$. -/
theorem pgf_le_pgf_gwTruncOffspringMeasure (μ : Measure ℕ) [IsFiniteMeasure μ] (L : ℕ) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) :
    TauCeti.Probability.pgf id μ s ≤
      TauCeti.Probability.pgf id (gwTruncOffspringMeasure μ L) s := by
  have habs : |s| ≤ 1 := abs_le.mpr ⟨by linarith [hs.1], hs.2⟩
  have hint₁ : Integrable (fun k : ℕ ↦ s ^ (id k)) μ :=
    TauCeti.Probability.integrable_pow_of_abs_le_one aemeasurable_id habs
  have hint₂ : Integrable (fun k : ℕ ↦ s ^ (if k ≤ L then k else 0)) μ :=
    (integrable_const (1 : ℝ)).mono' (by fun_prop) (Eventually.of_forall fun k ↦ by
      rw [Real.norm_eq_abs, abs_pow]
      exact pow_le_one₀ (abs_nonneg s) habs)
  rw [TauCeti.Probability.pgf_def, pgf_gwTruncOffspringMeasure]
  refine integral_mono hint₁ hint₂ fun k ↦ ?_
  simp only [id_eq]
  split_ifs with hk
  · exact le_rfl
  · simpa only [pow_zero] using pow_le_one₀ hs.1 hs.2

/-- Iterate comparison at $s = 0$: $G_\mu^{\circ n}(0) \le G_{\mu^{(L)}}^{\circ n}(0)$ for every
probability measure $\mu$ on $\mathbb{N}$ and $n, L \in \mathbb{N}$. -/
theorem iterate_pgf_zero_le_iterate_pgf_zero_gwTruncOffspringMeasure (μ : Measure ℕ)
    [IsProbabilityMeasure μ] (L n : ℕ) :
    (TauCeti.Probability.pgf id μ)^[n] 0 ≤
      (TauCeti.Probability.pgf id (gwTruncOffspringMeasure μ L))^[n] 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    have hmem₁ := iterate_pgf_zero_mem_Icc μ n
    have hmem₂ := iterate_pgf_zero_mem_Icc (gwTruncOffspringMeasure μ L) n
    exact (monotoneOn_pgf_Icc μ hmem₁ hmem₂ ih).trans
      (pgf_le_pgf_gwTruncOffspringMeasure μ L hmem₂)

/-- Survival comparison under truncation:
$\nu_n(\mu^{(L)})_{\mathbb{R}}(\mathbb{N}_{\ge 1}) \le
\nu_n(\mu)_{\mathbb{R}}(\mathbb{N}_{\ge 1})$. -/
theorem gwDescendantMeasure_real_Ici_one_gwTruncOffspringMeasure_le (μ : Measure ℕ)
    [IsProbabilityMeasure μ] (L n : ℕ) :
    (gwDescendantMeasure (gwTruncOffspringMeasure μ L) n).real (Ici 1) ≤
      (gwDescendantMeasure μ n).real (Ici 1) := by
  rw [← one_sub_iterate_pgf_zero_eq_gwDescendantMeasure_real_Ici_one,
    ← one_sub_iterate_pgf_zero_eq_gwDescendantMeasure_real_Ici_one]
  exact sub_le_sub_left (iterate_pgf_zero_le_iterate_pgf_zero_gwTruncOffspringMeasure μ L n) 1

/-- Monotone convergence of truncated offspring means: under
`ProbabilityTheory.HasFiniteOffspringMean`, $m(\mu^{(L)}) \to m(\mu)$ as $L \to \infty$. -/
theorem tendsto_offspringMean_gwTruncOffspringMeasure (μ : Measure ℕ)
    [hμ : HasFiniteOffspringMean μ] :
    Tendsto (fun L ↦ offspringMean (gwTruncOffspringMeasure μ L)) atTop
      (𝓝 (offspringMean μ)) := by
  simp_rw [offspringMean_gwTruncOffspringMeasure]
  rw [offspringMean_def]
  refine tendsto_integral_of_dominated_convergence (fun k : ℕ ↦ (k : ℝ))
    (fun _ ↦ by fun_prop) hμ.integrable_natCast ?_ ?_
  · intro L
    refine Eventually.of_forall fun k ↦ ?_
    have hnn : 0 ≤ (if k ≤ L then (k : ℝ) else 0) := by split_ifs <;> positivity
    rw [Real.norm_of_nonneg hnn]
    split_ifs
    · exact le_rfl
    · exact Nat.cast_nonneg k
  · refine Eventually.of_forall fun k ↦ ?_
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop k] with L hL
    simp [hL]

end Truncation

/-! ### 2. Subcritical logarithmic survival asymptotic -/

section SubcriticalDecay

private lemma one_sub_pow_le_natCast_mul {u : ℝ} (hu1 : u ≤ 1) (k : ℕ) :
    1 - (1 - u) ^ k ≤ (k : ℝ) * u := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h1u : 0 ≤ 1 - u := sub_nonneg.mpr hu1
    have hmul : (1 - u) * (1 - (k : ℝ) * u) ≤ (1 - u) * (1 - u) ^ k :=
      mul_le_mul_of_nonneg_left (by linarith) h1u
    have hsq : 0 ≤ (k : ℝ) * u ^ 2 := mul_nonneg (Nat.cast_nonneg k) (sq_nonneg u)
    rw [pow_succ']
    push_cast
    linarith

private lemma pow_one_sub_le_quadratic {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (k : ℕ) :
    (1 - u) ^ k ≤ 1 - (k : ℝ) * u + ((k : ℝ) ^ 2 / 2) * u ^ 2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h1u : 0 ≤ 1 - u := sub_nonneg.mpr hu1
    have hmul : (1 - u) ^ (k + 1) ≤
        (1 - u) * (1 - (k : ℝ) * u + ((k : ℝ) ^ 2 / 2) * u ^ 2) := by
      rw [pow_succ']
      exact mul_le_mul_of_nonneg_left ih h1u
    have hk_nn : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have hpoly : (1 - u) * (1 - (k : ℝ) * u + ((k : ℝ) ^ 2 / 2) * u ^ 2) ≤
        1 - ((k + 1 : ℕ) : ℝ) * u + (((k + 1 : ℕ) : ℝ) ^ 2 / 2) * u ^ 2 := by
      push_cast
      nlinarith [sq_nonneg u, pow_nonneg hu0 3, sq_nonneg (k : ℝ)]
    exact hmul.trans hpoly

/-- Global first-moment upper bound on $1 - G_\mu(1 - u)$ for $u \in [0, 1]$ under finite
offspring mean: $1 - G_\mu(1 - u) \le m(\mu)\,u$. -/
theorem one_sub_pgf_one_sub_le_offspringMean_mul (μ : Measure ℕ)
    [hμ : HasFiniteOffspringMean μ] {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    1 - TauCeti.Probability.pgf id μ (1 - u) ≤ offspringMean μ * u := by
  have habs : |1 - u| ≤ 1 := abs_le.mpr ⟨by linarith [hu.2], by linarith [hu.1]⟩
  have hp : Integrable (fun k : ℕ ↦ (1 - u) ^ k) μ := by
    simpa only [id_eq] using TauCeti.Probability.integrable_pow_of_abs_le_one aemeasurable_id habs
  have h1p : Integrable (fun k : ℕ ↦ 1 - (1 - u) ^ k) μ := (integrable_const 1).sub hp
  have hmu : Integrable (fun k : ℕ ↦ (k : ℝ) * u) μ := hμ.integrable_natCast.mul_const u
  calc
    1 - TauCeti.Probability.pgf id μ (1 - u)
        = ∫ k : ℕ, (1 - (1 - u) ^ k) ∂μ := by
          rw [TauCeti.Probability.pgf_def]
          simp only [id_eq]
          rw [integral_sub (integrable_const 1) hp, integral_const, probReal_univ, one_smul]
    _ ≤ ∫ k : ℕ, (k : ℝ) * u ∂μ :=
        integral_mono h1p hmu (one_sub_pow_le_natCast_mul hu.2)
    _ = offspringMean μ * u := by rw [integral_mul_const, ← offspringMean_def]

/-- Elementary quadratic lower bound on $1 - G_\mu(1 - u)$ for $u \in [0, 1]$ when $\mu$ is
supported on $[0, L]$: $m(\mu)\,u - \frac{L^2}{2}\,u^2 \le 1 - G_\mu(1 - u)$. -/
theorem one_sub_pgf_one_sub_ge_of_Ioi_eq_zero (μ : Measure ℕ) [IsProbabilityMeasure μ] {L : ℕ}
    (hL : μ (Ioi L) = 0) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    offspringMean μ * u - ((L : ℝ) ^ 2 / 2) * u ^ 2 ≤
      1 - TauCeti.Probability.pgf id μ (1 - u) := by
  have habs : |1 - u| ≤ 1 := abs_le.mpr ⟨by linarith [hu.2], by linarith [hu.1]⟩
  have hp : Integrable (fun k : ℕ ↦ (1 - u) ^ (id k)) μ :=
    TauCeti.Probability.integrable_pow_of_abs_le_one aemeasurable_id habs
  have hnat : Integrable (fun k : ℕ ↦ (k : ℝ)) μ := integrable_of_Ioi_eq_zero hL _
  have hrhs : Integrable (fun k : ℕ ↦ 1 - (k : ℝ) * u + ((L : ℝ) ^ 2 / 2) * u ^ 2) μ :=
    ((integrable_const 1).sub (hnat.mul_const u)).add (integrable_const _)
  have hae : ∀ᵐ k : ℕ ∂μ, k ≤ L := by
    rw [ae_iff]
    rwa [show {k : ℕ | ¬ k ≤ L} = Ioi L by ext k; simp [mem_Ioi]]
  have hle : TauCeti.Probability.pgf id μ (1 - u) ≤
      ∫ k : ℕ, (1 - (k : ℝ) * u + ((L : ℝ) ^ 2 / 2) * u ^ 2) ∂μ := by
    rw [TauCeti.Probability.pgf_def]
    refine integral_mono_ae hp hrhs ?_
    filter_upwards [hae] with k hk
    have hquad := pow_one_sub_le_quadratic hu.1 hu.2 k
    have hk_sq : (k : ℝ) ^ 2 ≤ (L : ℝ) ^ 2 := by gcongr
    have hcoeff : ((k : ℝ) ^ 2 / 2) * u ^ 2 ≤ ((L : ℝ) ^ 2 / 2) * u ^ 2 := by gcongr
    simp only [id_eq]
    linarith
  have hint_rhs : ∫ k : ℕ, (1 - (k : ℝ) * u + ((L : ℝ) ^ 2 / 2) * u ^ 2) ∂μ =
      1 - offspringMean μ * u + ((L : ℝ) ^ 2 / 2) * u ^ 2 := by
    rw [integral_add (f := fun k : ℕ ↦ 1 - (k : ℝ) * u)
        (g := fun _ : ℕ ↦ ((L : ℝ) ^ 2 / 2) * u ^ 2)
        ((integrable_const 1).sub (hnat.mul_const u)) (integrable_const _),
      integral_sub (f := fun _ : ℕ ↦ (1 : ℝ)) (g := fun k : ℕ ↦ (k : ℝ) * u)
        (integrable_const 1) (hnat.mul_const u),
      integral_mul_const, integral_const, integral_const, probReal_univ, one_smul, one_smul,
      ← offspringMean_def]
  linarith

/-- Survival contraction lower bound: for any probability measure $\mu$ on $\mathbb{N}$ and
$s \in [0, 1]$, $(1 - s)\,\mu_{\mathbb{R}}(\mathbb{N}_{\ge 1}) \le 1 - G_\mu(s)$. -/
theorem one_sub_pgf_ge_sub_mul_measureReal_Ici_one (μ : Measure ℕ) [IsProbabilityMeasure μ]
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    (1 - s) * μ.real (Ici 1) ≤ 1 - TauCeti.Probability.pgf id μ s := by
  have habs : |s| ≤ 1 := abs_le.mpr ⟨by linarith [hs.1], hs.2⟩
  have hp : Integrable (fun k : ℕ ↦ s ^ k) μ := by
    simpa only [id_eq] using TauCeti.Probability.integrable_pow_of_abs_le_one aemeasurable_id habs
  have hind : Integrable ((Ici (1 : ℕ)).indicator (fun _ ↦ 1 - s)) μ :=
    (integrable_const (1 - s)).indicator measurableSet_Ici
  have h1p : Integrable (fun k : ℕ ↦ 1 - s ^ k) μ := (integrable_const 1).sub hp
  have hint_ind : ∫ k : ℕ, (Ici (1 : ℕ)).indicator (fun _ ↦ 1 - s) k ∂μ =
      (1 - s) * μ.real (Ici 1) := by
    rw [integral_indicator measurableSet_Ici, setIntegral_const, smul_eq_mul, mul_comm]
  rw [← hint_ind]
  have hdiff : 1 - TauCeti.Probability.pgf id μ s = ∫ k : ℕ, (1 - s ^ k) ∂μ := by
    rw [TauCeti.Probability.pgf_def]
    simp only [id_eq]
    rw [integral_sub (integrable_const 1) hp, integral_const, probReal_univ, one_smul]
  rw [hdiff]
  refine integral_mono hind h1p fun k ↦ ?_
  rcases eq_or_ne k 0 with rfl | hk
  · simp [mem_Ici]
  · have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk
    simp only [indicator_of_mem (mem_Ici.mpr hk1)]
    have hpow : s ^ k ≤ s := by
      have : s ^ k ≤ s ^ 1 := pow_le_pow_of_le_one hs.1 hs.2 hk1
      simpa using this
    linarith

/-- Any finite-mean offspring law with strictly positive mean assigns strictly positive probability
to having at least one child. -/
theorem measureReal_Ici_one_pos_of_offspringMean_pos (μ : Measure ℕ)
    [hμ : HasFiniteOffspringMean μ] (hm : 0 < offspringMean μ) :
    0 < μ.real (Ici 1) := by
  by_contra hle
  have h0 : μ.real (Ici 1) = 0 := le_antisymm (not_lt.mp hle) measureReal_nonneg
  have hnull : μ (Ici 1) = 0 :=
    (ENNReal.toReal_eq_zero_iff _).mp h0 |>.resolve_right (measure_ne_top μ _)
  have hae : ∀ᵐ k : ℕ ∂μ, (k : ℝ) = 0 := by
    rw [ae_iff]
    exact measure_mono_null (fun k hk ↦ by simp at hk; rw [mem_Ici]; omega) hnull
  have hm0 : offspringMean μ = 0 := by
    rw [offspringMean_def, integral_congr_ae hae, integral_zero]
  linarith

/-- Whenever $\mu_{\mathbb{R}}(\mathbb{N}_{\ge 1}) > 0$, every generation $n \in \mathbb{N}$
survives with strictly positive probability: $\nu_n(\mu)_{\mathbb{R}}(\mathbb{N}_{\ge 1}) > 0$. -/
theorem gwDescendantMeasure_real_Ici_one_pos_of_measureReal_Ici_one_pos (μ : Measure ℕ)
    [IsProbabilityMeasure μ] (hpos : 0 < μ.real (Ici 1)) (n : ℕ) :
    0 < (gwDescendantMeasure μ n).real (Ici 1) := by
  induction n with
  | zero =>
    rw [gwDescendantMeasure_zero, Measure.real, Measure.dirac_apply_of_mem (mem_Ici.mpr le_rfl),
      ENNReal.toReal_one]
    exact zero_lt_one
  | succ n ih =>
    rw [← one_sub_iterate_pgf_zero_eq_gwDescendantMeasure_real_Ici_one] at ih ⊢
    rw [Function.iterate_succ_apply']
    have hmem := iterate_pgf_zero_mem_Icc μ n
    exact lt_of_lt_of_le (mul_pos ih hpos) (one_sub_pgf_ge_sub_mul_measureReal_Ici_one μ hmem)

/-- Under `ProbabilityTheory.HasFiniteOffspringMean` with $m(\mu) > 0$, every generation $n$
has strictly positive survival probability $\nu_n(\mu)_{\mathbb{R}}(\mathbb{N}_{\ge 1}) > 0$. -/
theorem gwDescendantMeasure_real_Ici_one_pos (μ : Measure ℕ) [HasFiniteOffspringMean μ]
    (hm : 0 < offspringMean μ) (n : ℕ) :
    0 < (gwDescendantMeasure μ n).real (Ici 1) :=
  gwDescendantMeasure_real_Ici_one_pos_of_measureReal_Ici_one_pos μ
    (measureReal_Ici_one_pos_of_offspringMean_pos μ hm) n

/-- Bounded-support subcritical survival ratio limit: if $\mu((L, \infty)) = 0$, $\mu$ is
subcritical, and $0 < m(\mu)$, then
$\nu_{n+1}(\mu)_{\mathbb{R}}(\mathbb{N}_{\ge 1}) /
\nu_n(\mu)_{\mathbb{R}}(\mathbb{N}_{\ge 1}) \to m(\mu)$. -/
theorem tendsto_gwDescendantMeasure_real_Ici_one_ratio_of_Ioi_eq_zero (μ : Measure ℕ)
    [hμ : IsSubcriticalOffspring μ] {L : ℕ} (hL : μ (Ioi L) = 0) (hm : 0 < offspringMean μ) :
    Tendsto (fun n : ℕ ↦
      (gwDescendantMeasure μ (n + 1)).real (Ici 1) / (gwDescendantMeasure μ n).real (Ici 1))
      atTop (𝓝 (offspringMean μ)) := by
  let q : ℕ → ℝ := fun n ↦ (gwDescendantMeasure μ n).real (Ici 1)
  have hq_pos : ∀ n : ℕ, 0 < q n := gwDescendantMeasure_real_Ici_one_pos μ hm
  have hq_mem : ∀ n : ℕ, q n ∈ Icc (0 : ℝ) 1 := fun n ↦ by
    dsimp only [q]
    exact ⟨measureReal_nonneg, (measureReal_mono (subset_univ _)).trans_eq probReal_univ⟩
  have hq_step : ∀ n : ℕ, q (n + 1) = 1 - TauCeti.Probability.pgf id μ (1 - q n) := fun n ↦ by
    dsimp only [q]
    rw [← one_sub_iterate_pgf_zero_eq_gwDescendantMeasure_real_Ici_one,
      ← one_sub_iterate_pgf_zero_eq_gwDescendantMeasure_real_Ici_one,
      Function.iterate_succ_apply', sub_sub_cancel]
  have hq_zero : Tendsto q atTop (𝓝 0) := by
    have hlim : Tendsto (fun n : ℕ ↦ 1 - (TauCeti.Probability.pgf id μ)^[n] 0) atTop
        (𝓝 (1 - gwExtinctionProb μ)) := tendsto_const_nhds.sub (tendsto_iterate_pgf_zero μ)
    rw [gwExtinctionProb_eq_one_of_isSubcriticalOffspring μ, sub_self] at hlim
    exact hlim.congr fun n ↦ one_sub_iterate_pgf_zero_eq_gwDescendantMeasure_real_Ici_one μ n
  let C : ℝ := (L : ℝ) ^ 2 / 2
  have hlow : Tendsto (fun n : ℕ ↦ offspringMean μ - C * q n) atTop (𝓝 (offspringMean μ)) := by
    simpa using tendsto_const_nhds.sub (hq_zero.const_mul C)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlow tendsto_const_nhds ?_ ?_
  · intro n
    have hquad := one_sub_pgf_one_sub_ge_of_Ioi_eq_zero μ hL (hq_mem n)
    rw [← hq_step n] at hquad
    rw [le_div_iff₀ (hq_pos n)]
    calc
      (offspringMean μ - C * q n) * q n = offspringMean μ * q n - C * (q n) ^ 2 := by ring
      _ ≤ q (n + 1) := hquad
  · intro n
    have hub := one_sub_pgf_one_sub_le_offspringMean_mul μ (hq_mem n)
    rw [← hq_step n] at hub
    exact (div_le_iff₀ (hq_pos n)).mpr hub

/-- Bounded-support subcritical logarithmic survival rate: if $\mu((L, \infty)) = 0$, $\mu$ is
subcritical, and $0 < m(\mu)$, then
$n^{-1} \log \nu_n(\mu)_{\mathbb{R}}(\mathbb{N}_{\ge 1}) \to \log m(\mu)$. -/
theorem tendsto_inv_mul_log_gwDescendantMeasure_real_Ici_one_of_Ioi_eq_zero (μ : Measure ℕ)
    [IsSubcriticalOffspring μ] {L : ℕ} (hL : μ (Ioi L) = 0) (hm : 0 < offspringMean μ) :
    Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * Real.log ((gwDescendantMeasure μ n).real (Ici 1)))
      atTop (𝓝 (Real.log (offspringMean μ))) := by
  let q : ℕ → ℝ := fun n ↦ (gwDescendantMeasure μ n).real (Ici 1)
  have hq_pos : ∀ n : ℕ, 0 < q n := gwDescendantMeasure_real_Ici_one_pos μ hm
  have hratio := tendsto_gwDescendantMeasure_real_Ici_one_ratio_of_Ioi_eq_zero μ hL hm
  have hlog : Tendsto (fun k : ℕ ↦ Real.log (q (k + 1)) - Real.log (q k)) atTop
      (𝓝 (Real.log (offspringMean μ))) := by
    have hc := (Real.continuousAt_log hm.ne').tendsto.comp hratio
    refine hc.congr fun k ↦ ?_
    exact Real.log_div (hq_pos (k + 1)).ne' (hq_pos k).ne'
  have hces := hlog.cesaro
  have hq0 : q 0 = 1 := by
    dsimp only [q]
    rw [gwDescendantMeasure_zero, Measure.real, Measure.dirac_apply_of_mem (mem_Ici.mpr le_rfl),
      ENNReal.toReal_one]
  refine hces.congr fun n ↦ ?_
  rw [Finset.sum_range_sub (fun k ↦ Real.log (q k)), hq0, Real.log_one, sub_zero]

/-- Markov survival upper bound: for any finite-mean offspring law $\mu$ and $n \in \mathbb{N}$,
$\nu_n(\mu)_{\mathbb{R}}(\mathbb{N}_{\ge 1}) \le m(\mu)^n$. -/
theorem gwDescendantMeasure_real_Ici_one_le_offspringMean_pow (μ : Measure ℕ)
    [HasFiniteOffspringMean μ] (n : ℕ) :
    (gwDescendantMeasure μ n).real (Ici 1) ≤ (offspringMean μ) ^ n := by
  have hmean := (instHasFiniteOffspringMeanGwDescendantMeasure μ n).integrable_natCast
  have hind : Integrable ((Ici (1 : ℕ)).indicator (fun _ : ℕ ↦ (1 : ℝ)))
      (gwDescendantMeasure μ n) :=
    (integrable_const (1 : ℝ)).indicator measurableSet_Ici
  have hle : (gwDescendantMeasure μ n).real (Ici 1) ≤ offspringMean (gwDescendantMeasure μ n) := by
    have hint_ind : ∫ k : ℕ, (Ici (1 : ℕ)).indicator (fun _ : ℕ ↦ (1 : ℝ)) k
        ∂gwDescendantMeasure μ n = (gwDescendantMeasure μ n).real (Ici 1) := by
      rw [integral_indicator measurableSet_Ici, setIntegral_const, smul_eq_mul, mul_one]
    rw [← hint_ind, offspringMean_def]
    refine integral_mono hind hmean fun k ↦ ?_
    rcases eq_or_ne k 0 with rfl | hk
    · simp [mem_Ici]
    · have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk
      simp only [indicator_of_mem (mem_Ici.mpr hk1)]
      exact_mod_cast hk1
  exact hle.trans_eq (offspringMean_gwDescendantMeasure μ n)

/-- **Subcritical Exponential Survival Asymptotic**: for every subcritical finite-mean offspring
law $\mu$ ($m(\mu) < 1$) with $m(\mu) > 0$, without any second-moment or $L \log L$ assumption,
$\lim_{n \to \infty} n^{-1} \log \nu_n(\mu)_{\mathbb{R}}(\mathbb{N}_{\ge 1}) = \log m(\mu)$. -/
theorem tendsto_inv_mul_log_gwDescendantMeasure_real_Ici_one_of_isSubcriticalOffspring
    (μ : Measure ℕ) [hμ : IsSubcriticalOffspring μ] (hm : 0 < offspringMean μ) :
    Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * Real.log ((gwDescendantMeasure μ n).real (Ici 1)))
      atTop (𝓝 (Real.log (offspringMean μ))) := by
  let q : ℕ → ℝ := fun n ↦ (gwDescendantMeasure μ n).real (Ici 1)
  have hq_pos : ∀ n : ℕ, 0 < q n := gwDescendantMeasure_real_Ici_one_pos μ hm
  refine tendsto_order.2 ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · have hlog_cont : Tendsto Real.log (𝓝 (offspringMean μ)) (𝓝 (Real.log (offspringMean μ))) :=
      (Real.continuousAt_log hm.ne').tendsto
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.tendsto_nhds_nhds.mp hlog_cont
      (Real.log (offspringMean μ) - a) (sub_pos.mpr ha)
    have hmean_lim := tendsto_offspringMean_gwTruncOffspringMeasure μ
    obtain ⟨L, hL⟩ := eventually_atTop.mp (hmean_lim.eventually
      (Metric.ball_mem_nhds (offspringMean μ) (lt_min (half_pos hm) hδ_pos)))
    have hL_ball : dist (offspringMean (gwTruncOffspringMeasure μ L)) (offspringMean μ) <
        min (offspringMean μ / 2) δ := hL L le_rfl
    have hmL_pos : 0 < offspringMean (gwTruncOffspringMeasure μ L) := by
      have hdist := lt_of_lt_of_le hL_ball (min_le_left _ _)
      rw [Real.dist_eq, abs_lt] at hdist
      linarith
    have ha_lt_logL : a < Real.log (offspringMean (gwTruncOffspringMeasure μ L)) := by
      have hdist := lt_of_lt_of_le hL_ball (min_le_right _ _)
      have hlog_dist := hδ hdist
      rw [Real.dist_eq, abs_lt] at hlog_dist
      linarith
    have instSubL : IsSubcriticalOffspring (gwTruncOffspringMeasure μ L) :=
      isSubcriticalOffspring_gwTruncOffspringMeasure μ L
    have hlimL := tendsto_inv_mul_log_gwDescendantMeasure_real_Ici_one_of_Ioi_eq_zero
      (gwTruncOffspringMeasure μ L) (gwTruncOffspringMeasure_Ioi μ L) hmL_pos
    filter_upwards [hlimL.eventually (lt_mem_nhds ha_lt_logL), eventually_ge_atTop 1]
      with n hn_gt hn1
    have hqL_pos : 0 < (gwDescendantMeasure (gwTruncOffspringMeasure μ L) n).real (Ici 1) :=
      gwDescendantMeasure_real_Ici_one_pos (gwTruncOffspringMeasure μ L) hmL_pos n
    have hlog_le : Real.log ((gwDescendantMeasure (gwTruncOffspringMeasure μ L) n).real (Ici 1)) ≤
        Real.log (q n) :=
      Real.log_le_log hqL_pos (gwDescendantMeasure_real_Ici_one_gwTruncOffspringMeasure_le μ L n)
    have hn_inv : 0 ≤ (n : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg n)
    exact hn_gt.trans_le (mul_le_mul_of_nonneg_left hlog_le hn_inv)
  · filter_upwards [eventually_ge_atTop 1] with n hn1
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
    have hpow := gwDescendantMeasure_real_Ici_one_le_offspringMean_pow μ n
    have hlog_le : Real.log (q n) ≤ (n : ℝ) * Real.log (offspringMean μ) := by
      calc
        Real.log (q n) ≤ Real.log ((offspringMean μ) ^ n) := Real.log_le_log (hq_pos n) hpow
        _ = (n : ℝ) * Real.log (offspringMean μ) := Real.log_pow (offspringMean μ) n
    have hmul : (n : ℝ)⁻¹ * Real.log (q n) ≤ Real.log (offspringMean μ) := by
      calc
        (n : ℝ)⁻¹ * Real.log (q n) ≤ (n : ℝ)⁻¹ * ((n : ℝ) * Real.log (offspringMean μ)) :=
          mul_le_mul_of_nonneg_left hlog_le (inv_nonneg.mpr hn_pos.le)
        _ = Real.log (offspringMean μ) := by
          rw [← mul_assoc, inv_mul_cancel₀ hn_pos.ne', one_mul]
    exact hmul.trans_lt hb

/-- Degenerate mean-zero characterization: any finite-mean offspring law with $m(\mu) = 0$ equals
$\delta_0$. -/
theorem eq_dirac_zero_of_offspringMean_eq_zero (μ : Measure ℕ) [hμ : HasFiniteOffspringMean μ]
    (hm : offspringMean μ = 0) : μ = Measure.dirac 0 := by
  have hae : ∀ᵐ k : ℕ ∂μ, k = 0 := by
    have hae_real : ∀ᵐ k : ℕ ∂μ, (k : ℝ) = 0 :=
      (integral_eq_zero_iff_of_nonneg (fun k ↦ Nat.cast_nonneg k) hμ.integrable_natCast).mp
        (by rwa [← offspringMean_def])
    filter_upwards [hae_real] with k hk
    exact_mod_cast hk
  refine Measure.ext_iff_singleton.mpr fun k ↦ ?_
  rcases eq_or_ne k 0 with rfl | hk
  · have hzero : μ ({0} : Set ℕ)ᶜ = 0 := by rwa [ae_iff] at hae
    have huniv : μ ({0} : Set ℕ) + μ ({0} : Set ℕ)ᶜ = 1 := by
      rw [measure_add_measure_compl (measurableSet_singleton 0), measure_univ]
    rw [hzero, add_zero] at huniv
    simpa [Measure.dirac_apply_of_mem (mem_singleton 0)] using huniv
  · have hsub : ({k} : Set ℕ) ⊆ {j : ℕ | j ≠ 0} := fun j hj ↦ by
      rw [mem_singleton_iff] at hj; rwa [mem_ofPred_eq, hj]
    have h0 : μ {k} = 0 := measure_mono_null hsub (ae_iff.mp hae)
    simp [h0, Measure.dirac_apply' _ (measurableSet_singleton k), hk.symm]

/-- For every generation $n \ge 1$, the single-ancestor descendant law of $\delta_0$ equals
$\delta_0$. -/
@[simp, grind =]
theorem gwDescendantMeasure_dirac_zero_of_pos {n : ℕ} (hn : 1 ≤ n) :
    gwDescendantMeasure (Measure.dirac 0) n = Measure.dirac 0 := by
  induction n, hn using Nat.le_induction with
  | base => exact gwDescendantMeasure_one (Measure.dirac 0)
  | succ k _ ih =>
    rw [gwDescendantMeasure_succ, ih, compoundRandomSumMeasure_dirac_left,
      Measure.convolutionPower_zero]

/-- At generation $n = 1$, the positive-population mass of $\nu_1(\delta_0)$ vanishes. -/
theorem gwDescendantMeasure_dirac_zero_one_Ici_one :
    gwDescendantMeasure (Measure.dirac 0) 1 (Ici 1) = 0 := by
  rw [gwDescendantMeasure_one, Measure.dirac_apply' _ measurableSet_Ici]
  simp [mem_Ici]

/-- Boundary $m(\mu) = 0$ extinction: if $\mu$ is a finite-mean offspring law with $m(\mu) = 0$,
then $\nu_n(\mu)_{\mathbb{R}}(\mathbb{N}_{\ge 1}) = 0$ for all $n \ge 1$. -/
theorem gwDescendantMeasure_real_Ici_one_eq_zero_of_offspringMean_eq_zero (μ : Measure ℕ)
    [HasFiniteOffspringMean μ] (hm : offspringMean μ = 0) {n : ℕ} (hn : 1 ≤ n) :
    (gwDescendantMeasure μ n).real (Ici 1) = 0 := by
  rw [eq_dirac_zero_of_offspringMean_eq_zero μ hm, gwDescendantMeasure_dirac_zero_of_pos hn,
    Measure.real, Measure.dirac_apply' _ measurableSet_Ici]
  simp [mem_Ici]

end SubcriticalDecay

/-! ### 3. Offspring variance and Kolmogorov critical survival asymptotic -/

section KolmogorovCritical

/-- The offspring variance $\sigma^2(\mu) = \mathrm{Var}_\mu(k \mapsto (k : \mathbb{R}))$ of a
measure $\mu$ on $\mathbb{N}$ (defaulting to $0$ when the second moment is infinite). -/
@[expose]
def offspringVariance (μ : Measure ℕ) : ℝ :=
  variance (fun k : ℕ ↦ (k : ℝ)) μ

/-- Definitional unfolding of `ProbabilityTheory.offspringVariance`. -/
theorem offspringVariance_def (μ : Measure ℕ) :
    offspringVariance μ = variance (fun k : ℕ ↦ (k : ℝ)) μ := rfl

/-- The offspring variance of the zero measure is $0$. -/
@[simp, grind =]
theorem offspringVariance_zero : offspringVariance 0 = 0 := by
  simp [offspringVariance_def]

/-- The offspring variance of a Dirac point mass $\delta_m$ is $0$. -/
@[simp, grind =]
theorem offspringVariance_dirac (m : ℕ) : offspringVariance (Measure.dirac m) = 0 := by
  rw [offspringVariance_def, variance_eq_integral (measurable_of_countable _).aemeasurable]
  simp

/-- For every measure $\mu$ on $\mathbb{N}$, `ProbabilityTheory.offspringVariance` is nonneg. -/
theorem offspringVariance_nonneg (μ : Measure ℕ) : 0 ≤ offspringVariance μ :=
  variance_nonneg _ _

/-- Integral representation of `ProbabilityTheory.offspringVariance`:
$\sigma^2(\mu) = \int_{\mathbb{N}} (k - m(\mu))^2\,\mathrm{d}\mu(k)$. -/
theorem offspringVariance_eq_integral (μ : Measure ℕ) :
    offspringVariance μ = ∫ k : ℕ, ((k : ℝ) - offspringMean μ) ^ 2 ∂μ := by
  rw [offspringVariance_def, variance_eq_integral (measurable_of_countable _).aemeasurable,
    ← offspringMean_def]

/-- Second-moment expansion of `ProbabilityTheory.offspringVariance` for any probability measure
with finite second moment: $\sigma^2(\mu) = \int k^2\,\mathrm{d}\mu(k) - m(\mu)^2$. -/
theorem offspringVariance_eq_integral_sq_sub (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (h2 : Integrable (fun k : ℕ ↦ (k : ℝ) ^ 2) μ) :
    offspringVariance μ = (∫ k : ℕ, (k : ℝ) ^ 2 ∂μ) - (offspringMean μ) ^ 2 := by
  have hmem : MemLp (fun k : ℕ ↦ (k : ℝ)) 2 μ :=
    (memLp_two_iff_integrable_sq (measurable_of_countable _).aestronglyMeasurable).mpr h2
  rw [offspringVariance_def, variance_eq_sub hmem, offspringMean_def]
  rfl

/-- Under criticality ($m(\mu) = 1$) and finite second moment, `ProbabilityTheory.offspringVariance`
equals the second factorial moment $\int_{\mathbb{N}} k(k - 1)\,\mathrm{d}\mu(k)$. -/
theorem offspringVariance_eq_integral_descFactorial_two (μ : Measure ℕ)
    [hμ : IsCriticalOffspring μ] (h2 : Integrable (fun k : ℕ ↦ (k : ℝ) ^ 2) μ) :
    offspringVariance μ = ∫ k : ℕ, (k.descFactorial 2 : ℝ) ∂μ := by
  have hcongr : (fun k : ℕ ↦ (k.descFactorial 2 : ℝ)) = fun k : ℕ ↦ (k : ℝ) ^ 2 - (k : ℝ) := by
    funext k
    rcases k with _ | k
    · simp
    · simp only [Nat.descFactorial_succ, Nat.descFactorial_zero, Nat.add_one_sub_one]
      push_cast
      ring
  rw [hcongr, integral_sub h2 hμ.toHasFiniteOffspringMean.integrable_natCast,
    ← offspringMean_def, hμ.offspringMean_eq_one, offspringVariance_eq_integral_sq_sub μ h2,
    hμ.offspringMean_eq_one, one_pow]

/-- Under criticality ($m(\mu) = 1$) and finite second moment,
$\sigma^2(\mu) = \int_{\mathbb{N}} k^2\,\mathrm{d}\mu(k) - 1$. -/
theorem offspringVariance_eq_integral_sq_sub_one (μ : Measure ℕ) [hμ : IsCriticalOffspring μ]
    (h2 : Integrable (fun k : ℕ ↦ (k : ℝ) ^ 2) μ) :
    offspringVariance μ = (∫ k : ℕ, (k : ℝ) ^ 2 ∂μ) - 1 := by
  rw [offspringVariance_eq_integral_sq_sub μ h2, hμ.offspringMean_eq_one, one_pow]

/-- Offspring variance of `ProbabilityTheory.binaryOffspringMeasure` when $p_0, p_1, p_2 \ge 0$
and $p_0 + p_1 + p_2 = 1$: $\sigma^2(\pi_{p_0, p_1, p_2}) = p_1 + 4 p_2 - (p_1 + 2 p_2)^2$. -/
@[simp, grind =]
theorem offspringVariance_binaryOffspringMeasure {p₀ p₁ p₂ : ℝ} (hp₀ : 0 ≤ p₀) (hp₁ : 0 ≤ p₁)
    (hp₂ : 0 ≤ p₂) (hsum : p₀ + p₁ + p₂ = 1) :
    offspringVariance (binaryOffspringMeasure p₀ p₁ p₂) = p₁ + 4 * p₂ - (p₁ + 2 * p₂) ^ 2 := by
  let μ := binaryOffspringMeasure p₀ p₁ p₂
  have instProb : IsProbabilityMeasure μ :=
    isProbabilityMeasure_binaryOffspringMeasure hp₀ hp₁ hp₂ hsum
  have hIoi : μ (Ioi 2) = 0 := by
    dsimp [μ]
    rw [binaryOffspringMeasure_apply]
    simp [mem_Ioi]
  have h2 : Integrable (fun k : ℕ ↦ (k : ℝ) ^ 2) μ := integrable_of_Ioi_eq_zero hIoi _
  rw [offspringVariance_eq_integral_sq_sub μ h2,
    offspringMean_binaryOffspringMeasure hp₀ hp₁ hp₂]
  have htsum : ∫ k : ℕ, (k : ℝ) ^ 2 ∂μ = ∑ k ∈ Finset.range 3, μ.real {k} * (k : ℝ) ^ 2 := by
    rw [integral_countable h2, tsum_eq_sum (s := Finset.range 3)]
    · simp [smul_eq_mul]
    · intro k hk
      simp only [Finset.mem_range, not_lt] at hk
      have hk_mem : ({k} : Set ℕ) ⊆ Ioi 2 := fun j hj ↦ by
        rw [mem_singleton_iff] at hj; rw [mem_Ioi]; omega
      have h0 : μ {k} = 0 := measure_mono_null hk_mem hIoi
      simp [Measure.real, h0]
  have hr0 : μ.real {0} = p₀ := by
    dsimp [μ]
    rw [Measure.real, binaryOffspringMeasure_apply]
    simp [ENNReal.toReal_ofReal hp₀]
  have hr1 : μ.real {1} = p₁ := by
    dsimp [μ]
    rw [Measure.real, binaryOffspringMeasure_apply]
    simp [ENNReal.toReal_ofReal hp₁]
  have hr2 : μ.real {2} = p₂ := by
    dsimp [μ]
    rw [Measure.real, binaryOffspringMeasure_apply]
    simp [ENNReal.toReal_ofReal hp₂]
  rw [htsum, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one, hr0, hr1, hr2]
  norm_num
  ring

/-- Positivity of offspring variance for non-degenerate critical laws: if $\mu$ is critical
($m(\mu) = 1$) with $\mu_{\mathbb{R}}(\{1\}) < 1$ and finite second moment, then
$0 < \sigma^2(\mu)$. -/
theorem offspringVariance_pos_of_isCriticalOffspring (μ : Measure ℕ) [hμ : IsCriticalOffspring μ]
    (h1 : μ.real {1} < 1) (h2 : Integrable (fun k : ℕ ↦ (k : ℝ) ^ 2) μ) :
    0 < offspringVariance μ := by
  refine lt_of_le_of_ne (offspringVariance_nonneg μ) ?_
  intro heq
  have hmem : MemLp (fun k : ℕ ↦ (k : ℝ)) 2 μ :=
    (memLp_two_iff_integrable_sq (measurable_of_countable _).aestronglyMeasurable).mpr h2
  have hae := ae_eq_integral_of_variance_eq_zero hmem (by rwa [← offspringVariance_def, eq_comm])
  have hae_one : ∀ᵐ k : ℕ ∂μ, k = 1 := by
    filter_upwards [hae] with k hk
    rw [← offspringMean_def, hμ.offspringMean_eq_one] at hk
    exact_mod_cast hk
  have hcompl : μ ({1} : Set ℕ)ᶜ = 0 := by rwa [ae_iff] at hae_one
  have huniv : μ ({1} : Set ℕ) + μ ({1} : Set ℕ)ᶜ = 1 := by
    rw [measure_add_measure_compl (measurableSet_singleton 1), measure_univ]
  rw [hcompl, add_zero] at huniv
  have hreal1 : μ.real {1} = 1 := by simp [Measure.real, huniv]
  linarith

/-- Critical generating-function reciprocal asymptotic: for any critical finite-mean offspring law
$\mu$ ($m(\mu) = 1$) with finite second moment (including the degenerate unit mass $\delta_1$, where
both sides vanish), $\lim_{s \uparrow 1} \bigl((1 - G_\mu(s))^{-1} - (1 - s)^{-1}\bigr) =
\sigma^2(\mu) / 2$. -/
theorem tendsto_inv_one_sub_pgf_sub_inv_nhdsLT_one (μ : Measure ℕ) [hμ : IsCriticalOffspring μ]
    (h2 : Integrable (fun k : ℕ ↦ (k : ℝ) ^ 2) μ) :
    Tendsto (fun s : ℝ ↦ (1 - TauCeti.Probability.pgf id μ s)⁻¹ - (1 - s)⁻¹)
      (𝓝[<] 1) (𝓝 (offspringVariance μ / 2)) := by
  let G : ℝ → ℝ := TauCeti.Probability.pgf id μ
  have hG_one : G 1 = 1 := by simp [G]
  have hG_ana : AnalyticOnNhd ℝ G (Ioo (-1) 1) := TauCeti.Probability.analyticOnNhd_pgf μ
  have hdG_ana : AnalyticOnNhd ℝ (deriv G) (Ioo (-1) 1) := hG_ana.deriv
  have hd1_lim : Tendsto (fun z : ℝ ↦ deriv G z) (𝓝[<] 1) (𝓝 1) := by
    have hdesc1 : Integrable (fun k : ℕ ↦ (k.descFactorial 1 : ℝ)) μ := by
      simpa [Nat.descFactorial_one] using hμ.toHasFiniteOffspringMean.integrable_natCast
    have ht := TauCeti.Probability.tendsto_iteratedDeriv_pgf_nhdsLT_one hdesc1
    simp only [iteratedDeriv_one, Nat.descFactorial_one] at ht
    rwa [← offspringMean_def, hμ.offspringMean_eq_one] at ht
  have hd2_lim : Tendsto (fun z : ℝ ↦ iteratedDeriv 2 G z) (𝓝[<] 1)
      (𝓝 (offspringVariance μ)) := by
    simpa [G, offspringVariance_eq_integral_descFactorial_two μ h2] using
      TauCeti.Probability.tendsto_iteratedDeriv_pgf_nhdsLT_one_of_integrable_pow_natCast
        (ν := μ) (n := 2) h2
  have h_slope_lim : Tendsto (fun s : ℝ ↦ (1 - G s) / (1 - s)) (𝓝[<] 1) (𝓝 1) := by
    rw [Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.tendsto_nhdsWithin_nhds.mp hd1_lim ε hε
    refine ⟨min (1 / 2) δ, lt_min (by norm_num) hδ_pos, fun s hs_lt hs_dist ↦ ?_⟩
    have hs_pos : 0 < s := by
      rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hs_lt)] at hs_dist
      linarith [min_le_left (1 / 2 : ℝ) δ]
    have hG_cont : ContinuousOn G (Icc s 1) :=
      (continuousOn_pgf_Icc μ).mono (Icc_subset_Icc (by linarith) le_rfl)
    have hG_diff : DifferentiableOn ℝ G (Ioo s 1) :=
      hG_ana.differentiableOn.mono (Ioo_subset_Ioo (by linarith) le_rfl)
    obtain ⟨c, hc, hderiv⟩ := exists_deriv_eq_slope G hs_lt hG_cont hG_diff
    have hc_dist : dist c 1 < δ := by
      rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hc.2)]
      rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hs_lt)] at hs_dist
      linarith [hc.1, min_le_right (1 / 2 : ℝ) δ]
    have hcd := hδ hc.2 hc_dist
    rwa [hderiv, hG_one] at hcd
  have h_quad_lim : Tendsto (fun s : ℝ ↦ (G s - s) / (1 - s) ^ 2) (𝓝[<] 1)
      (𝓝 (offspringVariance μ / 2)) := by
    rw [Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.tendsto_nhdsWithin_nhds.mp hd2_lim (2 * ε) (by positivity)
    refine ⟨min (1 / 2) δ, lt_min (by norm_num) hδ_pos, fun s hs_lt hs_dist ↦ ?_⟩
    have hs_pos : 0 < s := by
      rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hs_lt)] at hs_dist
      linarith [min_le_left (1 / 2 : ℝ) δ]
    have hG_cont : ContinuousOn G (Icc s 1) :=
      (continuousOn_pgf_Icc μ).mono (Icc_subset_Icc (by linarith) le_rfl)
    have hG_diff : DifferentiableOn ℝ G (Ioo s 1) :=
      hG_ana.differentiableOn.mono (Ioo_subset_Ioo (by linarith) le_rfl)
    let f : ℝ → ℝ := fun t ↦ G t - t
    let g : ℝ → ℝ := fun t ↦ (1 - t) ^ 2
    have hf_cont : ContinuousOn f (Icc s 1) := hG_cont.sub continuousOn_id
    have hg_cont : ContinuousOn g (Icc s 1) := (continuousOn_const.sub continuousOn_id).pow 2
    have hf_diff : DifferentiableOn ℝ f (Ioo s 1) := hG_diff.sub differentiableOn_id
    have hg_diff : DifferentiableOn ℝ g (Ioo s 1) :=
      ((differentiableOn_const _).sub differentiableOn_id).pow 2
    obtain ⟨c, hc, hratio⟩ := exists_ratio_deriv_eq_ratio_slope f hs_lt hf_cont hf_diff g
      hg_cont hg_diff
    have hfc_deriv : deriv f c = deriv G c - 1 := by
      have hGc : DifferentiableAt ℝ G c :=
        (hG_diff c hc).differentiableAt (Ioo_mem_nhds hc.1 hc.2)
      exact ((hGc.hasDerivAt).sub (hasDerivAt_id c)).deriv
    have hgc_deriv : deriv g c = -2 * (1 - c) := by
      have hsub : HasDerivAt (fun t : ℝ ↦ 1 - t) (0 - 1) c :=
        (hasDerivAt_const c (1 : ℝ)).fun_sub (hasDerivAt_id' c)
      have hpow : HasDerivAt g (↑2 * (1 - c) ^ (2 - 1) * (0 - 1)) c := hsub.pow 2
      have hg_has : HasDerivAt g (-2 * (1 - c)) c := by
        convert hpow using 1
        ring
      exact hg_has.deriv
    have hc_mem : c ∈ Ioo (-1) 1 := Ioo_subset_Ioo (by linarith) le_rfl hc
    have hdG_diff : DifferentiableOn ℝ (deriv G) (Ioo c 1) :=
      hdG_ana.differentiableOn.mono (Ioo_subset_Ioo (by linarith [hs_pos, hc.1]) le_rfl)
    have hdG_left : Tendsto (deriv G) (𝓝[>] c) (𝓝 (deriv G c)) :=
      (hdG_ana.continuousOn.continuousAt (Ioo_mem_nhds hc_mem.1 hc_mem.2)
        ).continuousWithinAt.tendsto
    obtain ⟨d, hd, hratio2⟩ := exists_ratio_deriv_eq_ratio_slope' (deriv G) hc.2 id hdG_diff
      differentiableOn_id hdG_left (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id) hd1_lim
      (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id)
    have hd_deriv : deriv (deriv G) d = iteratedDeriv 2 G d := by
      rw [iteratedDeriv_succ, iteratedDeriv_one]
    rw [hd_deriv, deriv_id, mul_one] at hratio2
    have hf1 : f 1 = 0 := by simp [f, hG_one]
    have hg1 : g 1 = 0 := by simp [g]
    rw [hf1, hg1, hfc_deriv, hgc_deriv] at hratio
    have h1c_pos : 0 < 1 - c := sub_pos.mpr hc.2
    have h1s_pos : 0 < 1 - s := sub_pos.mpr hs_lt
    have heq_quad : (G s - s) / (1 - s) ^ 2 = iteratedDeriv 2 G d / 2 := by
      have hmul : 2 * (1 - c) * (G s - s) = (1 - s) ^ 2 * ((1 - c) * iteratedDeriv 2 G d) := by
        have h1 : g s = (1 - s) ^ 2 := rfl
        have h2' : f s = G s - s := rfl
        rw [h1, h2'] at hratio
        calc
          2 * (1 - c) * (G s - s) = (0 - (G s - s)) * (-2 * (1 - c)) := by ring
          _ = (0 - (1 - s) ^ 2) * (deriv G c - 1) := hratio.symm
          _ = (1 - s) ^ 2 * (1 - deriv G c) := by ring
          _ = (1 - s) ^ 2 * ((1 - c) * iteratedDeriv 2 G d) := by rw [← hratio2]
      have hcancel : 2 * (G s - s) = (1 - s) ^ 2 * iteratedDeriv 2 G d :=
        mul_left_cancel₀ h1c_pos.ne' (by linarith)
      field_simp [h1s_pos.ne']
      linarith
    have hd_dist : dist d 1 < δ := by
      rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hd.2)]
      rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hs_lt)] at hs_dist
      linarith [hc.1, hd.1, min_le_right (1 / 2 : ℝ) δ]
    have hdd := hδ hd.2 hd_dist
    rw [Real.dist_eq] at hdd
    rw [heq_quad, Real.dist_eq]
    rw [show iteratedDeriv 2 G d / 2 - offspringVariance μ / 2 =
        (iteratedDeriv 2 G d - offspringVariance μ) / 2 by ring, abs_div,
      abs_two, div_lt_iff₀ zero_lt_two]
    linarith [hdd]
  have hμ_pos : 0 < μ.real (Ici 1) :=
    measureReal_Ici_one_pos_of_offspringMean_pos μ
      (by rw [hμ.offspringMean_eq_one]; exact zero_lt_one)
  have hdiv : Tendsto (fun s : ℝ ↦ ((G s - s) / (1 - s) ^ 2) / ((1 - G s) / (1 - s)))
      (𝓝[<] 1) (𝓝 (offspringVariance μ / 2)) := by
    have hraw := h_quad_lim.div h_slope_lim one_ne_zero
    rw [div_one] at hraw
    exact hraw.congr fun _ ↦ rfl
  refine hdiv.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with s hs
  have h1s_ne : 1 - s ≠ 0 := (sub_pos.mpr hs.2).ne'
  have h1G_pos : 0 < 1 - G s :=
    lt_of_lt_of_le (mul_pos (sub_pos.mpr hs.2) hμ_pos)
      (one_sub_pgf_ge_sub_mul_measureReal_Ici_one μ ⟨hs.1.le, hs.2.le⟩)
  have h1G_ne : 1 - G s ≠ 0 := h1G_pos.ne'
  dsimp only [G] at h1G_ne ⊢
  field_simp [h1s_ne, h1G_ne]
  ring

/-- **Kolmogorov Critical Survival Asymptotic**: for every critical finite-mean offspring law
$\mu$ ($m(\mu) = 1$) with $\mu_{\mathbb{R}}(\{1\}) < 1$ and finite second moment,
$\lim_{n \to \infty} n\,\nu_n(\mu)_{\mathbb{R}}(\mathbb{N}_{\ge 1}) = 2 / \sigma^2(\mu)$. -/
theorem tendsto_mul_gwDescendantMeasure_real_Ici_one_of_isCriticalOffspring (μ : Measure ℕ)
    [hμ : IsCriticalOffspring μ] (h1 : μ.real {1} < 1)
    (h2 : Integrable (fun k : ℕ ↦ (k : ℝ) ^ 2) μ) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) * (gwDescendantMeasure μ n).real (Ici 1))
      atTop (𝓝 (2 / offspringVariance μ)) := by
  let q : ℕ → ℝ := fun n ↦ (gwDescendantMeasure μ n).real (Ici 1)
  let x : ℕ → ℝ := fun n ↦ (TauCeti.Probability.pgf id μ)^[n] 0
  have hm_pos : 0 < offspringMean μ := by rw [hμ.offspringMean_eq_one]; exact zero_lt_one
  have hq_pos : ∀ n : ℕ, 0 < q n := gwDescendantMeasure_real_Ici_one_pos μ hm_pos
  have hx_lt : ∀ n : ℕ, x n < 1 := fun n ↦ by
    have hq_eq := one_sub_iterate_pgf_zero_eq_gwDescendantMeasure_real_Ici_one μ n
    have hqp : 0 < q n := hq_pos n
    dsimp [x, q] at hq_eq hqp ⊢
    linarith
  have hx_lim : Tendsto x atTop (𝓝[<] 1) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall hx_lt⟩
    simpa [x, gwExtinctionProb_eq_one_of_isCriticalOffspring μ h1] using
      tendsto_iterate_pgf_zero μ
  have hrec := (tendsto_inv_one_sub_pgf_sub_inv_nhdsLT_one μ h2).comp hx_lim
  have hstep : Tendsto (fun k : ℕ ↦ (q (k + 1))⁻¹ - (q k)⁻¹) atTop
      (𝓝 (offspringVariance μ / 2)) := by
    refine hrec.congr fun k ↦ ?_
    dsimp only [Function.comp_apply, q, x]
    rw [← one_sub_iterate_pgf_zero_eq_gwDescendantMeasure_real_Ici_one μ k,
      ← one_sub_iterate_pgf_zero_eq_gwDescendantMeasure_real_Ici_one μ (k + 1),
      Function.iterate_succ_apply']
  have hces := hstep.cesaro
  have hq0 : q 0 = 1 := by
    dsimp only [q]
    rw [gwDescendantMeasure_zero, Measure.real, Measure.dirac_apply_of_mem (mem_Ici.mpr le_rfl),
      ENNReal.toReal_one]
  have hces_simp : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * (q n)⁻¹ - (n : ℝ)⁻¹) atTop
      (𝓝 (offspringVariance μ / 2)) := by
    refine hces.congr fun n ↦ ?_
    rw [Finset.sum_range_sub (fun k ↦ (q k)⁻¹), hq0, inv_one]
    ring
  have hinv_nat : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hprod : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * (q n)⁻¹) atTop
      (𝓝 (offspringVariance μ / 2)) := by
    have hadd := hces_simp.add hinv_nat
    rw [add_zero] at hadd
    exact hadd.congr fun n ↦ by ring
  have hvar_pos : 0 < offspringVariance μ :=
    offspringVariance_pos_of_isCriticalOffspring μ h1 h2
  have hinv_prod := hprod.inv₀ (by positivity)
  have heq_target : (offspringVariance μ / 2)⁻¹ = 2 / offspringVariance μ := by
    rw [inv_div]
  rw [heq_target] at hinv_prod
  refine hinv_prod.congr fun n ↦ ?_
  rw [mul_inv, inv_inv, inv_inv, mul_comm]

/-- Uniform $C / n$ survival lower bound in the critical regime: under criticality ($m(\mu) = 1$),
$\mu_{\mathbb{R}}(\{1\}) < 1$, and finite second moment, there exists $C > 0$ such that
$C / n \le \nu_n(\mu)_{\mathbb{R}}(\mathbb{N}_{\ge 1})$ for all $n \ge 1$. -/
theorem exists_pos_div_le_gwDescendantMeasure_real_Ici_one_of_isCriticalOffspring (μ : Measure ℕ)
    [hμ : IsCriticalOffspring μ] (h1 : μ.real {1} < 1)
    (h2 : Integrable (fun k : ℕ ↦ (k : ℝ) ^ 2) μ) :
    ∃ C > 0, ∀ n : ℕ, 1 ≤ n → C / (n : ℝ) ≤ (gwDescendantMeasure μ n).real (Ici 1) := by
  have hm_pos : 0 < offspringMean μ := by rw [hμ.offspringMean_eq_one]; exact zero_lt_one
  have hvar_pos : 0 < offspringVariance μ := offspringVariance_pos_of_isCriticalOffspring μ h1 h2
  have hlim := tendsto_mul_gwDescendantMeasure_real_Ici_one_of_isCriticalOffspring μ h1 h2
  have hhalf : 1 / offspringVariance μ < 2 / offspringVariance μ := by
    gcongr
    norm_num
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hlim.eventually (lt_mem_nhds hhalf))
  let S : Finset ℕ := Finset.Ico 1 (max N 2)
  have hS_ne : S.Nonempty :=
    ⟨1, Finset.mem_Ico.mpr ⟨le_rfl, lt_of_lt_of_le one_lt_two (le_max_right N 2)⟩⟩
  let m₀ : ℝ := S.inf' hS_ne (fun n ↦ (n : ℝ) * (gwDescendantMeasure μ n).real (Ici 1))
  have hm₀_pos : 0 < m₀ := by
    rw [Finset.lt_inf'_iff]
    intro n hn
    have hn1 : 1 ≤ n := (Finset.mem_Ico.mp hn).1
    exact mul_pos (Nat.cast_pos.mpr hn1) (gwDescendantMeasure_real_Ici_one_pos μ hm_pos n)
  let C : ℝ := min (1 / offspringVariance μ) m₀
  have hC_pos : 0 < C := lt_min (one_div_pos.mpr hvar_pos) hm₀_pos
  refine ⟨C, hC_pos, fun n hn1 ↦ ?_⟩
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  rw [div_le_iff₀ hn_pos]
  by_cases hnN : N ≤ n
  · exact ((min_le_left _ _).trans (hN n hnN).le).trans_eq (mul_comm _ _)
  · have hn_mem : n ∈ S :=
      Finset.mem_Ico.mpr ⟨hn1, lt_of_lt_of_le (not_le.mp hnN) (le_max_left N 2)⟩
    exact ((min_le_right _ _).trans (Finset.inf'_le _ hn_mem)).trans_eq (mul_comm _ _)

end KolmogorovCritical

/-! ### 4. Non-vacuity and sharpness witnesses -/

section Witnesses

/-- Subcritical binary non-vacuity witness: for $\pi_{3/4, 0, 1/4}$ ($m = 1/2$),
$\lim_{n \to \infty} n^{-1} \log \nu_n(\pi_{3/4, 0, 1/4})_{\mathbb{R}}(\mathbb{N}_{\ge 1}) =
-\log 2$. -/
theorem tendsto_inv_mul_log_gwDescendantMeasure_binary_subcritical :
    Tendsto (fun n : ℕ ↦
      (n : ℝ)⁻¹ * Real.log ((gwDescendantMeasure (binaryOffspringMeasure (3 / 4) 0 (1 / 4)) n).real
        (Ici 1))) atTop (𝓝 (-Real.log 2)) := by
  let μ := binaryOffspringMeasure (3 / 4) 0 (1 / 4)
  have instSub : IsSubcriticalOffspring μ :=
    isSubcriticalOffspring_binaryOffspringMeasure (by norm_num) le_rfl (by norm_num) (by ring)
      (by norm_num)
  have hm : offspringMean μ = 1 / 2 := by
    rw [offspringMean_binaryOffspringMeasure (by norm_num) le_rfl (by norm_num)]
    norm_num
  have hlim := tendsto_inv_mul_log_gwDescendantMeasure_real_Ici_one_of_isSubcriticalOffspring μ
    (by rw [hm]; norm_num)
  rwa [hm, one_div, Real.log_inv] at hlim

/-- Critical binary non-vacuity and variance-vs-second-moment separation witness: for
$\pi_{1/2, 0, 1/2}$ ($m = 1$, $\mathbb{E}[X^2] = 2$, $\sigma^2 = 1$),
$n\,\nu_n(\pi_{1/2, 0, 1/2})_{\mathbb{R}}(\mathbb{N}_{\ge 1}) \to 2 \ne 2 / \mathbb{E}[X^2] = 1$. -/
theorem tendsto_mul_gwDescendantMeasure_binary_critical :
    let μ := binaryOffspringMeasure (1 / 2) 0 (1 / 2)
    IsCriticalOffspring μ ∧ μ.real {1} < 1 ∧ Integrable (fun k : ℕ ↦ (k : ℝ) ^ 2) μ ∧
      offspringVariance μ = 1 ∧ (∫ k : ℕ, (k : ℝ) ^ 2 ∂μ) = 2 ∧
      Tendsto (fun n : ℕ ↦ (n : ℝ) * (gwDescendantMeasure μ n).real (Ici 1)) atTop (𝓝 2) ∧
      (2 : ℝ) ≠ 2 / (∫ k : ℕ, (k : ℝ) ^ 2 ∂μ) := by
  let μ := binaryOffspringMeasure (1 / 2) 0 (1 / 2)
  have instCrit : IsCriticalOffspring μ :=
    isCriticalOffspring_binaryOffspringMeasure (by norm_num) le_rfl (by norm_num) (by ring)
      (by norm_num)
  have hIoi : μ (Ioi 2) = 0 := by
    dsimp [μ]
    rw [binaryOffspringMeasure_apply]
    simp [mem_Ioi]
  have h2 : Integrable (fun k : ℕ ↦ (k : ℝ) ^ 2) μ := integrable_of_Ioi_eq_zero hIoi _
  have h1 : μ.real {1} < 1 := by
    dsimp [μ]
    rw [Measure.real, binaryOffspringMeasure_apply]
    norm_num
  have hvar : offspringVariance μ = 1 := by
    rw [offspringVariance_binaryOffspringMeasure (by norm_num) le_rfl (by norm_num) (by ring)]
    norm_num
  have hsq : ∫ k : ℕ, (k : ℝ) ^ 2 ∂μ = 2 := by
    have hv := offspringVariance_eq_integral_sq_sub_one μ h2
    linarith
  have hlim := tendsto_mul_gwDescendantMeasure_real_Ici_one_of_isCriticalOffspring μ h1 h2
  rw [hvar, div_one] at hlim
  exact ⟨instCrit, h1, h2, hvar, hsq, hlim, by rw [hsq]; norm_num⟩

/-- Deterministic critical sharpness witness: $\delta_1$ is critical ($m(\delta_1) = 1$), violates
$\mu_{\mathbb{R}}(\{1\}) < 1$, has $\sigma^2(\delta_1) = 0$, and satisfies
$n\,\nu_n(\delta_1)_{\mathbb{R}}(\mathbb{N}_{\ge 1}) = n \to \infty$. -/
theorem dirac_one_critical_survival_sharpness :
    IsCriticalOffspring (Measure.dirac 1) ∧ ¬ (Measure.dirac 1).real {1} < 1 ∧
      offspringVariance (Measure.dirac 1) = 0 ∧
      (∀ n : ℕ, (n : ℝ) * (gwDescendantMeasure (Measure.dirac 1) n).real (Ici 1) = (n : ℝ)) ∧
      Tendsto (fun n : ℕ ↦ (n : ℝ) * (gwDescendantMeasure (Measure.dirac 1) n).real (Ici 1))
        atTop atTop := by
  have instCrit : IsCriticalOffspring (Measure.dirac 1) := ⟨inferInstance, by simp⟩
  have h1 : ¬ (Measure.dirac 1).real {1} < 1 := by
    rw [Measure.real, Measure.dirac_apply_of_mem (mem_singleton 1), ENNReal.toReal_one]
    exact lt_irrefl 1
  have hgw : ∀ n : ℕ, gwDescendantMeasure (Measure.dirac 1) n = Measure.dirac 1 := by
    intro n
    induction n with
    | zero => exact gwDescendantMeasure_zero (Measure.dirac 1)
    | succ n ih => rw [gwDescendantMeasure_succ, ih, compoundRandomSumMeasure_dirac_one_right]
  have hsurv : ∀ n : ℕ,
      (n : ℝ) * (gwDescendantMeasure (Measure.dirac 1) n).real (Ici 1) = (n : ℝ) := fun n ↦ by
    rw [hgw n, Measure.real, Measure.dirac_apply_of_mem (mem_Ici.mpr le_rfl), ENNReal.toReal_one,
      mul_one]
  have htop : Tendsto (fun n : ℕ ↦ (n : ℝ) * (gwDescendantMeasure (Measure.dirac 1) n).real (Ici 1))
      atTop atTop := by
    simpa [hsurv] using tendsto_natCast_atTop_atTop (R := ℝ)
  exact ⟨instCrit, h1, offspringVariance_dirac 1, hsurv, htop⟩

/-- Non-vacuity and non-tautology witnesses for `ProbabilityTheory.offspringVariance` among
probability measures on $\mathbb{N}$. -/
theorem exists_offspringVariance_pos_and_eq_zero :
    (∃ μ : Measure ℕ, IsProbabilityMeasure μ ∧ 0 < offspringVariance μ) ∧
      (∃ μ : Measure ℕ, IsProbabilityMeasure μ ∧ offspringVariance μ = 0) :=
  ⟨⟨binaryOffspringMeasure (1 / 2) 0 (1 / 2),
      isProbabilityMeasure_binaryOffspringMeasure (by norm_num) le_rfl (by norm_num) (by ring),
      by rw [offspringVariance_binaryOffspringMeasure (by norm_num) le_rfl (by norm_num) (by ring)]
         norm_num⟩,
    ⟨Measure.dirac 1, inferInstance, offspringVariance_dirac 1⟩⟩

end Witnesses

end ProbabilityTheory
