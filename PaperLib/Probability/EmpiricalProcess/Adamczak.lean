module

public import PaperLib.Probability.EmpiricalProcess.KleinRio
public import PaperLib.Probability.EmpiricalProcess.TalagrandOrlicz
public import PaperLib.Probability.Moments.OrliczPsiNorm

import PaperLib.Probability.Independence.HoffmannJorgensen
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Distributions.Pareto.Basic

/-!
# Adamczak's Concentration Inequality for Unbounded $\psi_\alpha$ Empirical Processes

Upper-tail and high-probability concentration inequalities for suprema of empirical processes
indexed by countable function classes and evaluated on mutually independent (not necessarily
identically distributed) unbounded observations whose envelope belongs to the exponential Orlicz
space $L^{\psi_\alpha}(\mu)$ for $0 < \alpha \le 1$, proved under standard Lean axioms.

The proof truncates each coordinate envelope at level $\tau = 8\,\mathbb{E}[M]$
($M = \max_{i < n} \sup_{j \in \iota} |f_j(X_i)|$), applies the Klein–Rio bounded empirical
concentration inequality to the centered bounded part on the coordinate-augmented state space
$\mathrm{Fin}\,n \times S$, bounds the expected supremum of the centered heavy-tail part linearly
in $\mathbb{E}[M]$ (independent of sample size $n$) via the Hoffmann–Jørgensen $L^1$ inequality
along finite exhaustions, and controls the heavy-tail $\psi_\alpha$ quasi-norm via the
Ledoux–Talagrand exponential Orlicz inequality.

## Main declarations

- `ProbabilityTheory.integrable_iSup_abs_sum_of_memOrliczPsi`,
  `ProbabilityTheory.bddAbove_sum_integral_sq_of_memOrliczPsi`: Bochner integrability of the
  empirical supremum $Z$ and uniform boundedness of the weak variance functional $\sigma^2$ under
  an $L^{\psi_\alpha}$ envelope hypothesis ($\alpha > 0$).
- `ProbabilityTheory.exists_adamczak_tail_const`: Adamczak's upper-tail concentration inequality
  for $0 < \alpha \le 1$ and $\eta > 0$, combining sub-Gaussian weak-variance decay
  $\exp(-t^2 / (K_1 \sigma^2))$ with sub-Weibull envelope decay
  $3 \exp(-(t / (K_2 \|M\|_{\psi_\alpha}))^\alpha)$.
- `ProbabilityTheory.exists_adamczak_high_prob_const`: $(1 - \delta)$ high-probability deviation
  bound derived from `exists_adamczak_tail_const`.
- `ProbabilityTheory.exists_adamczak_subexp_tail_const`,
  `ProbabilityTheory.exists_adamczak_subexp_high_prob_const`: sub-exponential ($\alpha = 1$)
  specializations.
- `ProbabilityTheory.exists_nontrivial_adamczak_witness`,
  `ProbabilityTheory.exists_pareto_not_memOrliczPsi_adamczak_counterexample`: nontrivial
  Rademacher positive witness and centered Pareto sharpness counterexample showing that finite
  variance cannot substitute for the $L^{\psi_\alpha}$ envelope condition.

## Source correspondence

- Radosław Adamczak, *A tail inequality for suprema of unbounded empirical processes with
  applications to Markov chains*, Electronic Journal of Probability 13 (2008), no. 34, 1000–1034.
- Michel Ledoux and Michel Talagrand, *Probability in Banach Spaces*, Springer, 1991.
-/

public section

namespace ProbabilityTheory

open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology

/-! ### Envelope integrability and weak-variance regularity -/

section EnvelopeRegularity

/-- Under $M = \mathrm{maxSingleSup}\,f\,X \in L^{\psi_\alpha}(\mu)$ ($\alpha > 0$) and
a.e.-bounded coordinate envelopes on a probability space, the empirical supremum
$Z(\omega) = \sup_{j \in \iota} |\sum_{i < n} f_j(X_i(\omega))|$ is Bochner integrable. -/
theorem integrable_iSup_abs_sum_of_memOrliczPsi {α : ℝ} (hα0 : 0 < α) {n : ℕ}
    {ι Ω S : Type*} [Countable ι] [MeasurableSpace Ω] [MeasurableSpace S]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {f : ι → S → ℝ} (hf : ∀ j, Measurable (f j))
    {X : Fin n → Ω → S} (hX : ∀ i, AEMeasurable (X i) μ)
    (hbdd : ∀ i : Fin n, ∀ᵐ ω ∂μ, BddAbove (Set.range fun j : ι ↦ |f j (X i ω)|))
    (hmem : MemOrliczPsi α (maxSingleSup f X) μ) :
    Integrable (fun ω ↦ ⨆ j : ι, |∑ i : Fin n, f j (X i ω)|) μ := by
  have hZ_eq : (fun ω ↦ ⨆ j : ι, |∑ i : Fin n, f j (X i ω)|) = partialSup f X n :=
    funext fun ω ↦ (partialSup_eq_iSup_abs_sum f X ω).symm
  rw [hZ_eq]
  have hM_int : Integrable (maxSingleSup f X) μ :=
    hmem.integrable hα0 (aemeasurable_maxSingleSup hf hX).aestronglyMeasurable
  refine (hM_int.const_mul (n : ℝ)).mono'
    (aemeasurable_partialSup hf hX n).aestronglyMeasurable ?_
  filter_upwards [ae_all_iff.mpr hbdd] with ω hω
  rw [Real.norm_of_nonneg (partialSup_nonneg f X n ω)]
  exact (partialSup_le_maxPartialSup f X ω le_rfl).trans (maxPartialSup_le_mul_maxSingleSup hω)

private lemma ae_abs_eval_le_maxSingleSup {n : ℕ} {ι Ω S : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {f : ι → S → ℝ} {X : Fin n → Ω → S}
    (hbdd : ∀ i : Fin n, ∀ᵐ ω ∂μ, BddAbove (Set.range fun j : ι ↦ |f j (X i ω)|))
    (j : ι) (i : Fin n) :
    ∀ᵐ ω ∂μ, |f j (X i ω)| ≤ maxSingleSup f X ω := by
  filter_upwards [hbdd i] with ω hω
  exact (le_ciSup hω j).trans ((maxSingleSup_le_iff.mp le_rfl).2 i)

/-- Under $\mathrm{maxSingleSup}\,f\,X \in L^{\psi_\alpha}(\mu)$ ($\alpha > 0$) and a.e.-bounded
coordinate envelopes on a probability space, every $(f_j \circ X_i)^2$ is Bochner integrable and
the family of coordinate variance sums $j \mapsto \sum_{i < n} \int (f_j(X_i))^2\,\mathrm{d}\mu$
is bounded above (with nonnegative supremum). -/
theorem bddAbove_sum_integral_sq_of_memOrliczPsi {α : ℝ} (hα0 : 0 < α) {n : ℕ}
    {ι Ω S : Type*} [Countable ι] [MeasurableSpace Ω] [MeasurableSpace S]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {f : ι → S → ℝ} (hf : ∀ j, Measurable (f j))
    {X : Fin n → Ω → S} (hX : ∀ i, AEMeasurable (X i) μ)
    (hbdd : ∀ i : Fin n, ∀ᵐ ω ∂μ, BddAbove (Set.range fun j : ι ↦ |f j (X i ω)|))
    (hmem : MemOrliczPsi α (maxSingleSup f X) μ) :
    (∀ j : ι, ∀ i : Fin n, Integrable (fun ω ↦ (f j (X i ω)) ^ 2) μ) ∧
      BddAbove (Set.range fun j : ι ↦ ∑ i : Fin n, ∫ ω, (f j (X i ω)) ^ 2 ∂μ) ∧
      0 ≤ ⨆ j : ι, ∑ i : Fin n, ∫ ω, (f j (X i ω)) ^ 2 ∂μ := by
  have hM_lp : MemLp (maxSingleSup f X) (2 : ℝ≥0) μ :=
    hmem.memLp hα0 (aemeasurable_maxSingleSup hf hX).aestronglyMeasurable 2
  have hM_sq : Integrable (fun ω ↦ (maxSingleSup f X ω) ^ 2) μ := hM_lp.integrable_sq
  have hint_sq (j : ι) (i : Fin n) : Integrable (fun ω ↦ (f j (X i ω)) ^ 2) μ := by
    refine hM_sq.mono' ((((hf j).comp_aemeasurable (hX i)).pow_const 2).aestronglyMeasurable) ?_
    filter_upwards [ae_abs_eval_le_maxSingleSup hbdd j i] with ω hω
    rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hω 2
  refine ⟨hint_sq, ⟨(n : ℝ) * ∫ ω, (maxSingleSup f X ω) ^ 2 ∂μ, ?_⟩,
    Real.iSup_nonneg fun j ↦ Finset.sum_nonneg fun i _ ↦ integral_nonneg fun _ ↦ sq_nonneg _⟩
  rintro _ ⟨j, rfl⟩
  calc ∑ i : Fin n, ∫ ω, (f j (X i ω)) ^ 2 ∂μ
      ≤ ∑ _i : Fin n, ∫ ω, (maxSingleSup f X ω) ^ 2 ∂μ := by
        refine Finset.sum_le_sum fun i _ ↦ integral_mono_ae (hint_sq j i) hM_sq ?_
        filter_upwards [ae_abs_eval_le_maxSingleSup hbdd j i] with ω hω
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) hω 2
    _ = (n : ℝ) * ∫ ω, (maxSingleSup f X ω) ^ 2 ∂μ := by simp

end EnvelopeRegularity

/-! ### Truncation, Hoffmann–Jørgensen tail expectation, and Adamczak's tail inequality -/

section AdamczakInequality

private lemma one_le_three_mul_exp_neg_one : (1 : ℝ) ≤ 3 * Real.exp (-1) := by
  have h910 : (9 / 10 : ℝ) ≤ Real.exp (-1 / 10) := by
    linarith [Real.add_one_le_exp (-1 / 10 : ℝ)]
  have hpow : ((9 / 10 : ℝ) ^ 10) ≤ (Real.exp (-1 / 10)) ^ 10 :=
    pow_le_pow_left₀ (by norm_num) h910 10
  rw [← Real.exp_nat_mul] at hpow
  norm_num at hpow ⊢
  linarith

private lemma markov_gt_le_one_eighth {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {M : Ω → ℝ} (hM_nn : ∀ ω, 0 ≤ M ω) (hM_int : Integrable M μ)
    (hEM_pos : 0 < ∫ ω, M ω ∂μ) :
    μ.real {ω | 8 * ∫ ω', M ω' ∂μ < M ω} ≤ 1 / 8 := by
  set EM : ℝ := ∫ ω, M ω ∂μ
  set τ : ℝ := 8 * EM
  have hτ_pos : 0 < τ := by positivity
  have hsub : {ω | τ < M ω} ⊆ {ω | ENNReal.ofReal τ ≤ ENNReal.ofReal (M ω)} :=
    fun _ (hω : τ < M _) ↦ ENNReal.ofReal_le_ofReal hω.le
  have hlint : ∫⁻ ω, ENNReal.ofReal (M ω) ∂μ = ENNReal.ofReal EM :=
    (ofReal_integral_eq_lintegral_ofReal hM_int (Eventually.of_forall hM_nn)).symm
  have hmul : ENNReal.ofReal τ * μ {ω | τ < M ω} ≤ ENNReal.ofReal EM :=
    ((mul_le_mul_of_nonneg_left (measure_mono hsub) zero_le).trans
      (mul_meas_ge_le_lintegral₀ hM_int.aemeasurable.ennreal_ofReal (ENNReal.ofReal τ))).trans_eq
      hlint
  have hto := ENNReal.toReal_mono ENNReal.ofReal_ne_top hmul
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hτ_pos.le, ENNReal.toReal_ofReal hEM_pos.le,
    ← measureReal_def] at hto
  have hdiv : μ.real {ω | τ < M ω} ≤ EM / τ := (le_div_iff₀' hτ_pos).mpr hto
  exact hdiv.trans_eq (by dsimp [τ]; field_simp [hEM_pos.ne'])

private lemma integral_sum_fin {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {u : Fin n → Ω → ℝ} (hu : ∀ i, Integrable (u i) μ) :
    Integrable (fun ω ↦ ∑ i : Fin n, u i ω) μ ∧
      (∫ ω, (∑ i : Fin n, u i ω) ∂μ) = ∑ i : Fin n, ∫ ω, u i ω ∂μ := by
  suffices ∀ s : Finset (Fin n), Integrable (fun ω ↦ ∑ i ∈ s, u i ω) μ ∧
      (∫ ω, (∑ i ∈ s, u i ω) ∂μ) = ∑ i ∈ s, ∫ ω, u i ω ∂μ from this Finset.univ
  intro s
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s _ ih =>
    simp_rw [Finset.sum_cons]
    exact ⟨(hu a).add ih.1, (integral_add (hu a) ih.1).trans (congrArg _ ih.2)⟩

/-- Uncentered heavy-tail supremum expectation bound via Hoffmann–Jørgensen along finite
exhaustions: if $h_j(X_i(\omega)) = 0$ for all $i, j$ whenever $\omega \in \Omega_{\mathrm{bdd}}$
and $M(\omega) \le \tau$ (with $\tau = 8 \int M\,\mathrm{d}\mu > 0$), and $|h_j(x)| \le |f_j(x)|$
everywhere, then
$\int \sup_{j \in \iota} |\sum_{i < n} h_j(X_i)|\,\mathrm{d}\mu \le 8 \int M\,\mathrm{d}\mu$. -/
private lemma integral_iSup_abs_sum_tail_le_eight_mul {n : ℕ} {ι Ω S : Type*}
    [Countable ι] [Nonempty ι] [MeasurableSpace Ω] [MeasurableSpace S]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {f h : ι → S → ℝ} (hh : ∀ j, Measurable (h j))
    (hh_le : ∀ j x, |h j x| ≤ |f j x|)
    {X : Fin n → Ω → S} (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X μ)
    (hbdd : ∀ i : Fin n, ∀ᵐ ω ∂μ, BddAbove (Set.range fun j : ι ↦ |f j (X i ω)|))
    (hM_int : Integrable (maxSingleSup f X) μ)
    (hEM_pos : 0 < ∫ ω, maxSingleSup f X ω ∂μ)
    (hvanish : ∀ ω, (∀ i : Fin n, BddAbove (Set.range fun j : ι ↦ |f j (X i ω)|)) →
      maxSingleSup f X ω ≤ 8 * ∫ ω', maxSingleSup f X ω' ∂μ → ∀ j i, h j (X i ω) = 0)
    (hZh_int : Integrable (fun ω ↦ ⨆ j : ι, |∑ i : Fin n, h j (X i ω)|) μ) :
    ∫ ω, (⨆ j : ι, |∑ i : Fin n, h j (X i ω)|) ∂μ ≤ 8 * ∫ ω, maxSingleSup f X ω ∂μ := by
  set M : Ω → ℝ := maxSingleSup f X
  set EM : ℝ := ∫ ω, M ω ∂μ
  set Zh : Ω → ℝ := fun ω ↦ ⨆ j : ι, |∑ i : Fin n, h j (X i ω)|
  obtain ⟨e, he⟩ := exists_surjective_nat ι
  let φ (m : ℕ) (x : S) (r : Fin (m + 1)) : ℝ := h (e r.1) x
  have hφ_meas (m : ℕ) : Measurable (φ m) := Measurable.of_eval fun r ↦ hh (e r.1)
  let Y (m : ℕ) : Fin n → Ω → (Fin (m + 1) → ℝ) := fun i ω ↦ φ m (X i ω)
  have hY_meas (m : ℕ) (i : Fin n) : Measurable (Y m i) := (hφ_meas m).comp (hX i)
  have hY_ind (m : ℕ) : iIndepFun (Y m) μ := hind.comp (fun _ ↦ φ m) (fun _ ↦ hφ_meas m)
  have hΩ_bdd : ∀ᵐ ω ∂μ, ∀ i : Fin n, BddAbove (Set.range fun j : ι ↦ |f j (X i ω)|) :=
    ae_all_iff.mpr hbdd
  have hM_markov : μ.real {ω | 8 * EM < M ω} ≤ 1 / 8 :=
    markov_gt_le_one_eighth (maxSingleSup_nonneg f X) hM_int hEM_pos
  have hm_bound (m : ℕ) : ∫ ω, ‖∑ i : Fin n, Y m i ω‖ ∂μ ≤ 8 * EM := by
    have hsing_le : ∀ᵐ ω ∂μ, maxSingleNorm (Y m) ω ≤ M ω := by
      filter_upwards [hΩ_bdd] with ω hω
      refine maxSingleNorm_le_iff.mpr ⟨maxSingleSup_nonneg f X ω, fun i ↦ ?_⟩
      refine (pi_norm_le_iff_of_nonneg (maxSingleSup_nonneg f X ω)).mpr fun r ↦ ?_
      rw [Real.norm_eq_abs]
      exact (hh_le (e r.1) (X i ω)).trans
        ((le_ciSup (hω i) (e r.1)).trans ((maxSingleSup_le_iff.mp le_rfl).2 i))
    have hsing_aem : AEMeasurable (maxSingleNorm (Y m)) μ :=
      aemeasurable_maxSingleNorm fun i ↦ (hY_meas m i).aemeasurable
    have hsing_int : Integrable (maxSingleNorm (Y m)) μ :=
      hM_int.mono' hsing_aem.aestronglyMeasurable
        (hsing_le.mono fun ω hω ↦ by
          rw [Real.norm_of_nonneg (maxSingleNorm_nonneg (Y m) ω)]; exact hω)
    have htail_m : μ.real {ω | 0 < maxPartialNorm (Y m) ω} ≤ 1 / 8 := by
      let B : Set Ω := {ω | ∀ i : Fin n, BddAbove (Set.range fun j : ι ↦ |f j (X i ω)|)}
      have hB_null : μ Bᶜ = 0 := ae_iff.mp hΩ_bdd
      have hsub : {ω | 0 < maxPartialNorm (Y m) ω} ⊆ Bᶜ ∪ {ω | 8 * EM < M ω} := by
        intro ω hω
        by_cases hB : ω ∈ B
        · right
          change 8 * EM < M ω
          by_contra! hle
          have h0 : maxPartialNorm (Y m) ω ≤ 0 := by
            refine maxPartialNorm_le_iff.mpr fun k _ ↦ ?_
            have hsum0 : (∑ i : Fin n with i.1 < k, Y m i ω) = 0 :=
              Finset.sum_eq_zero fun i _ ↦ funext fun r ↦ hvanish ω hB hle (e r.1) i
            simp [hsum0]
          exact absurd h0 (not_le_of_gt hω)
        · exact Or.inl hB
      have hmeas_le : μ {ω | 0 < maxPartialNorm (Y m) ω} ≤ μ {ω | 8 * EM < M ω} :=
        (measure_mono hsub).trans ((measure_union_le _ _).trans_eq (by simp [hB_null]))
      exact (ENNReal.toReal_mono (measure_ne_top μ _) hmeas_le).trans hM_markov
    calc ∫ ω, ‖∑ i : Fin n, Y m i ω‖ ∂μ
        ≤ 8 * (0 + ∫ ω, maxSingleNorm (Y m) ω ∂μ) :=
          integral_norm_sum_le (fun i ↦ (hY_meas m i).aemeasurable) (hY_ind m) hsing_int
            le_rfl htail_m
      _ ≤ 8 * (0 + EM) :=
          mul_le_mul_of_nonneg_left
            (add_le_add le_rfl (integral_mono_ae hsing_int hM_int hsing_le)) (by norm_num)
      _ = 8 * EM := by ring
  let F (m : ℕ) (ω : Ω) : ℝ := ‖∑ i : Fin n, Y m i ω‖
  have hF_meas (m : ℕ) : AEStronglyMeasurable (F m) μ :=
    (continuous_norm.measurable.comp
      (Finset.measurable_sum Finset.univ fun i _ ↦ hY_meas m i)).aestronglyMeasurable
  have hF_dom (m : ℕ) : ∀ᵐ ω ∂μ, ‖F m ω‖ ≤ Zh ω := by
    filter_upwards [hΩ_bdd] with ω hω
    have hbh : BddAbove (Set.range fun j : ι ↦ |∑ i : Fin n, h j (X i ω)|) := by
      choose C hC using hω
      refine ⟨∑ i : Fin n, C i, ?_⟩
      rintro _ ⟨j, rfl⟩
      exact (Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun i _ ↦ (hh_le j (X i ω)).trans (hC i ⟨j, rfl⟩))
    have hZh_nn : 0 ≤ Zh ω := by
      rw [show Zh ω = partialSup h X n ω from (partialSup_eq_iSup_abs_sum h X ω).symm]
      exact partialSup_nonneg h X n ω
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    refine (pi_norm_le_iff_of_nonneg hZh_nn).mpr fun r ↦ ?_
    simpa [Y, φ, Finset.sum_apply, Real.norm_eq_abs] using le_ciSup hbh (e r.1)
  have hF_lim : ∀ᵐ ω ∂μ, Tendsto (fun m ↦ F m ω) atTop (𝓝 (Zh ω)) := by
    filter_upwards [hΩ_bdd] with ω hω
    have hbh : BddAbove (Set.range fun j : ι ↦ |∑ i : Fin n, h j (X i ω)|) := by
      choose C hC using hω
      refine ⟨∑ i : Fin n, C i, ?_⟩
      rintro _ ⟨j, rfl⟩
      exact (Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun i _ ↦ (hh_le j (X i ω)).trans (hC i ⟨j, rfl⟩))
    have hZh_nn : 0 ≤ Zh ω := by
      rw [show Zh ω = partialSup h X n ω from (partialSup_eq_iSup_abs_sum h X ω).symm]
      exact partialSup_nonneg h X n ω
    refine Metric.tendsto_atTop.mpr fun ε hε ↦ ?_
    obtain ⟨_, ⟨j₀, rfl⟩, hj₀⟩ :=
      exists_lt_of_lt_csSup (range_nonempty fun j : ι ↦ |∑ i : Fin n, h j (X i ω)|)
        (sub_lt_self (Zh ω) hε)
    obtain ⟨m₀, rfl⟩ := he j₀
    refine ⟨m₀, fun m hm ↦ ?_⟩
    have hle : F m ω ≤ Zh ω := by
      refine (pi_norm_le_iff_of_nonneg hZh_nn).mpr fun r ↦ ?_
      simpa [Y, φ, Finset.sum_apply, Real.norm_eq_abs] using le_ciSup hbh (e r.1)
    let r₀ : Fin (m + 1) := ⟨m₀, Nat.lt_succ_of_le hm⟩
    have hge : |∑ i : Fin n, h (e m₀) (X i ω)| ≤ F m ω := by
      simpa [F, Y, φ, r₀, Finset.sum_apply, Real.norm_eq_abs] using
        norm_le_pi_norm (∑ i : Fin n, Y m i ω) r₀
    rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hle)]
    have hsup_eq : sSup (Set.range fun j : ι ↦ |∑ i : Fin n, h j (X i ω)|) = Zh ω := rfl
    linarith
  exact le_of_tendsto'
    (tendsto_integral_of_dominated_convergence Zh hF_meas hZh_int hF_dom hF_lim) hm_bound

/-- Variance of a centered bounded variable does not exceed its uncentered second moment:
$\int (g(\omega) - \int g)^2\,\mathrm{d}\mu \le \int g(\omega)^2\,\mathrm{d}\mu$ on a probability
space. -/
private lemma integral_sub_integral_sq_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {g : Ω → ℝ} (hg : Measurable g) {τ : ℝ}
    (hb : ∀ ω, |g ω| ≤ τ) :
    ∫ ω, (g ω - ∫ ω', g ω' ∂μ) ^ 2 ∂μ ≤ ∫ ω, (g ω) ^ 2 ∂μ := by
  set c : ℝ := ∫ ω', g ω' ∂μ
  have hg_int : Integrable g μ :=
    (integrable_const τ).mono' hg.aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ by rw [Real.norm_eq_abs]; exact hb ω)
  have hg2_int : Integrable (fun ω ↦ (g ω) ^ 2) μ :=
    (integrable_const (τ ^ 2)).mono' (hg.pow_const 2).aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hb ω) 2)
  let u : Ω → ℝ := fun ω ↦ (g ω) ^ 2 - 2 * c * g ω
  have hu_int : Integrable u μ := hg2_int.sub (hg_int.const_mul (2 * c))
  have hu_eq : ∫ ω, u ω ∂μ = (∫ ω, (g ω) ^ 2 ∂μ) - 2 * c ^ 2 := by
    dsimp [u]
    rw [integral_sub hg2_int (hg_int.const_mul (2 * c)), integral_const_mul]
    change (∫ ω, (g ω) ^ 2 ∂μ) - 2 * c * c = _
    ring
  have hexp : (fun ω ↦ (g ω - c) ^ 2) = fun ω ↦ u ω + c ^ 2 := by dsimp [u]; ext ω; ring
  rw [hexp, integral_add hu_int (integrable_const (c ^ 2)), hu_eq, integral_const, probReal_univ,
    one_smul]
  linarith [sq_nonneg c]

/-- **Adamczak's Concentration Inequality** for suprema of empirical processes of mutually
independent (not necessarily identically distributed) unbounded $\psi_\alpha$ random variables
($0 < \alpha \le 1$): for every $\alpha \in (0, 1]$ and $\eta > 0$, there exist universal
constants $K_1, K_2 > 0$ depending only on $\alpha$ and $\eta$ such that for any probability space
$(\Omega, \mu)$, measurable space $S$, nonempty countable index set $\iota$, centered measurable
evaluation family $(f_j(X_i))$ of mutually independent observations
$X : \mathrm{Fin}\,n \to \Omega \to S$ with a.e.-bounded coordinate envelopes and
$M = \mathrm{maxSingleSup}\,f\,X \in L^{\psi_\alpha}(\mu)$, and every $t \ge 0$,
$$\mu_{\mathbb{R}}\bigl(\{Z > (1 + \eta)\,\mathbb{E}[Z] + t\}\bigr) \le
  \exp\!\left(-\frac{t^2}{K_1 \sigma^2}\right) +
  3 \exp\!\left(-\left(\frac{t}{K_2 \|M\|_{\psi_\alpha}}\right)^\alpha\right).$$ -/
theorem exists_adamczak_tail_const {α η : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (hη : 0 < η) :
    ∃ K₁ K₂ : ℝ, 0 < K₁ ∧ 0 < K₂ ∧
      ∀ {n : ℕ} {ι Ω S : Type*} [Countable ι] [Nonempty ι] [MeasurableSpace Ω]
        [MeasurableSpace S] {μ : Measure Ω} [IsProbabilityMeasure μ] {f : ι → S → ℝ},
        (∀ j, Measurable (f j)) →
        ∀ {X : Fin n → Ω → S}, (∀ i, Measurable (X i)) → iIndepFun X μ →
        (∀ j i, ∫ ω, f j (X i ω) ∂μ = 0) →
        (∀ i : Fin n, ∀ᵐ ω ∂μ, BddAbove (Set.range fun j : ι ↦ |f j (X i ω)|)) →
        MemOrliczPsi α (maxSingleSup f X) μ →
        let Z : Ω → ℝ := fun ω ↦ ⨆ j : ι, |∑ i : Fin n, f j (X i ω)|
        let σsq : ℝ := ⨆ j : ι, ∑ i : Fin n, ∫ ω, (f j (X i ω)) ^ 2 ∂μ
        ∀ {t : ℝ}, 0 ≤ t →
          μ.real {ω | (1 + η) * ∫ ω', Z ω' ∂μ + t < Z ω} ≤
            Real.exp (-(t ^ 2 / (K₁ * σsq))) +
              3 * Real.exp (-((t / (K₂ * psiOrliczNorm α (maxSingleSup f X) μ)) ^ α)) := by
  obtain ⟨C_int, hC_int_pos, hC_int⟩ := exists_integral_abs_le_mul_psiOrliczNorm hα0
  obtain ⟨K_T, hKT_pos, hKT⟩ := exists_psiOrliczNorm_partialSup_le hα0 hα1
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog2_pow : 0 < (Real.log 2) ^ (1 / α) := Real.rpow_pos_of_pos hlog2 _
  let C_env : ℝ := 2 ^ (1 / α - 1) * (1 + 8 * C_int / (Real.log 2) ^ (1 / α))
  have hC_env_pos : 0 < C_env := by positivity
  let B₁_const : ℝ := 64 * (3 + 4 / η) * C_int
  let B₂_const : ℝ := K_T * (16 * C_int + C_env)
  have hB₁_pos : 0 < B₁_const := by positivity
  have hB₂_pos : 0 < B₂_const := by positivity
  let K₁ : ℝ := 16
  let K₂ : ℝ := max (max B₁_const (64 * (1 + η / 2) * C_int)) (4 * B₂_const)
  have hK₁_pos : 0 < K₁ := by norm_num
  have hK₂_pos : 0 < K₂ :=
    lt_of_lt_of_le (lt_of_lt_of_le hB₁_pos (le_max_left _ _)) (le_max_left _ _)
  refine ⟨K₁, K₂, hK₁_pos, hK₂_pos, ?_⟩
  intro n ι Ω S _ _ _ _ μ _ f hf X hX hind hmean hbdd hmem Z σsq t ht
  set M : Ω → ℝ := maxSingleSup f X
  set s : ℝ := psiOrliczNorm α M μ
  have hs_nn : 0 ≤ s := psiOrliczNorm_nonneg α M μ
  -- Handle small-t and zero-Orlicz-norm regimes directly via `1 ≤ 3 * exp (-1)`.
  rcases eq_or_lt_of_le hs_nn with hs0 | hs_pos
  · rw [← hs0, mul_zero, div_zero, Real.zero_rpow hα0.ne', neg_zero, Real.exp_zero, mul_one]
    linarith [measureReal_le_one (μ := μ) (s := {ω | (1 + η) * ∫ ω', Z ω' ∂μ + t < Z ω}),
      Real.exp_nonneg (-(t ^ 2 / (K₁ * σsq)))]
  by_cases ht_small : t ≤ K₂ * s
  · have hdiv_le : t / (K₂ * s) ≤ 1 := (div_le_one (mul_pos hK₂_pos hs_pos)).mpr ht_small
    have hrpow_le : (t / (K₂ * s)) ^ α ≤ 1 :=
      Real.rpow_le_one (div_nonneg ht (mul_pos hK₂_pos hs_pos).le) hdiv_le hα0.le
    have hexp_ge : Real.exp (-1) ≤ Real.exp (-((t / (K₂ * s)) ^ α)) :=
      Real.exp_le_exp.mpr (neg_le_neg hrpow_le)
    linarith [measureReal_le_one (μ := μ) (s := {ω | (1 + η) * ∫ ω', Z ω' ∂μ + t < Z ω}),
      one_le_three_mul_exp_neg_one, Real.exp_nonneg (-(t ^ 2 / (K₁ * σsq)))]
  push Not at ht_small
  have ht_pos : 0 < t := (mul_pos hK₂_pos hs_pos).trans ht_small
  -- Envelope expectation and strictly positive truncation threshold `τ = 8 * E[M]`.
  have hX_aem : ∀ i, AEMeasurable (X i) μ := fun i ↦ (hX i).aemeasurable
  have hM_aesm : AEStronglyMeasurable M μ :=
    (aemeasurable_maxSingleSup hf hX_aem).aestronglyMeasurable
  have hM_int : Integrable M μ := hmem.integrable hα0 hM_aesm
  set EM : ℝ := ∫ ω, M ω ∂μ
  have hEM_nn : 0 ≤ EM := integral_nonneg (maxSingleSup_nonneg f X)
  have hEM_pos : 0 < EM := by
    refine lt_of_le_of_ne hEM_nn fun h0 ↦ ?_
    have hM_ae0 : M =ᵐ[μ] 0 :=
      (integral_eq_zero_iff_of_nonneg (maxSingleSup_nonneg f X) hM_int).mp h0.symm
    have hs_eq0 : s = 0 := by
      dsimp [s]; rw [psiOrliczNorm_congr_ae hM_ae0, psiOrliczNorm_zero hα0]
    exact hs_pos.ne' hs_eq0
  have hEM_le : EM ≤ C_int * s := by
    have habs : (∫ ω, |M ω| ∂μ) = EM :=
      integral_congr_ae (Eventually.of_forall fun ω ↦ abs_of_nonneg (maxSingleSup_nonneg f X ω))
    exact habs ▸ hC_int hM_aesm hmem
  set τ : ℝ := 8 * EM
  have hτ_pos : 0 < τ := by positivity
  have hτ_le : τ ≤ 8 * C_int * s := by dsimp [τ]; linarith
  -- Coordinate-augmented state space `Fin n × S` and indicator split at threshold `τ`.
  let X' : Fin n → Ω → Fin n × S := fun i ω ↦ (i, X i ω)
  have hX' (i : Fin n) : Measurable (X' i) := (measurable_const.prodMk measurable_id).comp (hX i)
  have hind' : iIndepFun X' μ :=
    hind.comp (fun i x ↦ (i, x)) (fun _ ↦ measurable_const.prodMk measurable_id)
  let A_τ : Set S := {x : S | ∀ j : ι, |f j x| ≤ τ}
  have hA_eq : A_τ = ⋂ j : ι, {x : S | |f j x| ≤ τ} := by ext x; simp [A_τ]
  have hA_meas : MeasurableSet A_τ := by
    rw [hA_eq]
    exact MeasurableSet.iInter fun j ↦
      measurableSet_le (continuous_abs.measurable.comp (hf j)) measurable_const
  let g (j : ι) (x : S) : ℝ := A_τ.indicator (f j) x
  let h (j : ι) (x : S) : ℝ := A_τᶜ.indicator (f j) x
  have hg_meas (j : ι) : Measurable (g j) := (hf j).indicator hA_meas
  have hh_meas (j : ι) : Measurable (h j) := (hf j).indicator hA_meas.compl
  have hgh_add (j : ι) (x : S) : g j x + h j x = f j x :=
    congrFun (A_τ.indicator_self_add_compl (f j)) x
  have hg_bdd (j : ι) (x : S) : |g j x| ≤ τ := by
    dsimp [g]; by_cases hx : x ∈ A_τ
    · rw [Set.indicator_of_mem hx]; exact hx j
    · rw [Set.indicator_of_notMem hx, abs_zero]; exact hτ_pos.le
  have hh_le_f (j : ι) (x : S) : |h j x| ≤ |f j x| := by
    dsimp [h]; by_cases hx : x ∈ A_τᶜ
    · rw [Set.indicator_of_mem hx]
    · rw [Set.indicator_of_notMem hx, abs_zero]; exact abs_nonneg _
  have hf_int (j : ι) (i : Fin n) : Integrable (fun ω ↦ f j (X i ω)) μ :=
    hM_int.mono' ((hf j).comp (hX i)).aestronglyMeasurable
      ((ae_abs_eval_le_maxSingleSup hbdd j i).mono fun ω hω ↦ by rw [Real.norm_eq_abs]; exact hω)
  have hg_int (j : ι) (i : Fin n) : Integrable (fun ω ↦ g j (X i ω)) μ :=
    (integrable_const τ).mono' ((hg_meas j).comp (hX i)).aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ by rw [Real.norm_eq_abs]; exact hg_bdd j (X i ω))
  have hh_int (j : ι) (i : Fin n) : Integrable (fun ω ↦ h j (X i ω)) μ :=
    (hf_int j i).abs.mono' ((hh_meas j).comp (hX i)).aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ by rw [Real.norm_eq_abs]; exact hh_le_f j (X i ω))
  let cg (j : ι) (i : Fin n) : ℝ := ∫ ω, g j (X i ω) ∂μ
  let ch (j : ι) (i : Fin n) : ℝ := ∫ ω, h j (X i ω) ∂μ
  have hc_sum (j : ι) (i : Fin n) : cg j i + ch j i = 0 := by
    dsimp [cg, ch]
    rw [← integral_add (hg_int j i) (hh_int j i)]
    simp_rw [hgh_add]
    exact hmean j i
  have hcg_bdd (j : ι) (i : Fin n) : |cg j i| ≤ τ := by
    calc |cg j i| ≤ ∫ ω, |g j (X i ω)| ∂μ := abs_integral_le_integral_abs
      _ ≤ ∫ _ : Ω, τ ∂μ :=
          integral_mono (hg_int j i).abs (integrable_const τ) fun ω ↦ hg_bdd j (X i ω)
      _ = τ := by simp
  have hch_bdd (j : ι) (i : Fin n) : |ch j i| ≤ τ := by
    have : ch j i = -cg j i := by linarith [hc_sum j i]
    rw [this, abs_neg]; exact hcg_bdd j i
  let g₀ (j : ι) (p : Fin n × S) : ℝ := g j p.2 - cg j p.1
  let h₀ (j : ι) (p : Fin n × S) : ℝ := h j p.2 - ch j p.1
  have hg₀_meas (j : ι) : Measurable (g₀ j) :=
    ((hg_meas j).comp measurable_snd).sub ((measurable_of_finite (cg j)).comp measurable_fst)
  have hh₀_meas (j : ι) : Measurable (h₀ j) :=
    ((hh_meas j).comp measurable_snd).sub ((measurable_of_finite (ch j)).comp measurable_fst)
  have hg₀_bdd (j : ι) (p : Fin n × S) : |g₀ j p| ≤ 2 * τ := by
    calc |g j p.2 - cg j p.1| ≤ |g j p.2| + |cg j p.1| := abs_sub _ _
      _ ≤ τ + τ := add_le_add (hg_bdd j p.2) (hcg_bdd j p.1)
      _ = 2 * τ := by ring
  have hg₀_mean (j : ι) (i : Fin n) : ∫ ω, g₀ j (X' i ω) ∂μ = 0 := by
    change ∫ ω, (g j (X i ω) - cg j i) ∂μ = 0
    rw [integral_sub (hg_int j i) (integrable_const (cg j i)), integral_const, probReal_univ,
      one_smul]
    exact sub_self _
  have hdecomp (j : ι) (i : Fin n) (ω : Ω) : g₀ j (X' i ω) + h₀ j (X' i ω) = f j (X i ω) := by
    change (g j (X i ω) - cg j i) + (h j (X i ω) - ch j i) = f j (X i ω)
    linarith [hgh_add j (X i ω), hc_sum j i]
  -- Define `Z_le`, `Z_gt`, and `Z_h` and verify their integrability and pointwise bounds.
  let Z_le (ω : Ω) : ℝ := ⨆ j : ι, |∑ i : Fin n, g₀ j (X' i ω)|
  let Z_gt (ω : Ω) : ℝ := ⨆ j : ι, |∑ i : Fin n, h₀ j (X' i ω)|
  let Z_h (ω : Ω) : ℝ := ⨆ j : ι, |∑ i : Fin n, h j (X i ω)|
  have hZ_int : Integrable Z μ :=
    integrable_iSup_abs_sum_of_memOrliczPsi hα0 hf hX_aem hbdd hmem
  have hZ_nn (ω : Ω) : 0 ≤ Z ω := by
    rw [show Z ω = partialSup f X n ω from (partialSup_eq_iSup_abs_sum f X ω).symm]
    exact partialSup_nonneg f X n ω
  have hZgt_nn (ω : Ω) : 0 ≤ Z_gt ω := by
    rw [show Z_gt ω = partialSup h₀ X' n ω from (partialSup_eq_iSup_abs_sum h₀ X' ω).symm]
    exact partialSup_nonneg h₀ X' n ω
  have hZle_int : Integrable Z_le μ := by
    have hZle_eq : Z_le = partialSup g₀ X' n :=
      funext fun ω ↦ (partialSup_eq_iSup_abs_sum g₀ X' ω).symm
    rw [hZle_eq]
    refine (integrable_const ((n : ℝ) * (2 * τ))).mono'
      (aemeasurable_partialSup hg₀_meas (fun i ↦ (hX' i).aemeasurable) n).aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (partialSup_nonneg g₀ X' n ω), partialSup_eq_iSup_abs_sum]
    refine ciSup_le fun j ↦ (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ i : Fin n, |g₀ j (X' i ω)| ≤ ∑ _i : Fin n, (2 * τ) :=
          Finset.sum_le_sum fun i _ ↦ hg₀_bdd j (X' i ω)
      _ = (n : ℝ) * (2 * τ) := by simp
  -- Envelope bounds for `h` and `h₀`.
  have hbdd_h : ∀ i : Fin n, ∀ᵐ ω ∂μ, BddAbove (Set.range fun j : ι ↦ |h j (X i ω)|) :=
    fun i ↦ (hbdd i).mono fun ω ⟨C, hC⟩ ↦ ⟨C, by
      rintro _ ⟨j, rfl⟩; exact (hh_le_f j (X i ω)).trans (hC ⟨j, rfl⟩)⟩
  have hMh_le : ∀ᵐ ω ∂μ, |maxSingleSup h X ω| ≤ |M ω| := by
    filter_upwards [ae_all_iff.mpr hbdd] with ω hω
    rw [abs_of_nonneg (maxSingleSup_nonneg h X ω), abs_of_nonneg (maxSingleSup_nonneg f X ω)]
    refine maxSingleSup_le_iff.mpr ⟨maxSingleSup_nonneg f X ω, fun i ↦ ?_⟩
    exact ciSup_le fun j ↦
      (hh_le_f j (X i ω)).trans ((le_ciSup (hω i) j).trans ((maxSingleSup_le_iff.mp le_rfl).2 i))
  have hmem_h : MemOrliczPsi α (maxSingleSup h X) μ :=
    ne_top_of_le_ne_top hmem (eOrliczPsiNorm_mono_ae hα0 hMh_le)
  have hZh_int : Integrable Z_h μ :=
    integrable_iSup_abs_sum_of_memOrliczPsi hα0 hh_meas hX_aem hbdd_h hmem_h
  have hbdd_h₀ : ∀ i : Fin n, ∀ᵐ ω ∂μ, BddAbove (Set.range fun j : ι ↦ |h₀ j (X' i ω)|) :=
    fun i ↦ (hbdd i).mono fun ω ⟨C, hC⟩ ↦ ⟨C + τ, by
      rintro _ ⟨j, rfl⟩
      exact (abs_sub _ _).trans
        (add_le_add ((hh_le_f j (X i ω)).trans (hC ⟨j, rfl⟩)) (hch_bdd j i))⟩
  let Mτ : Ω → ℝ := M + fun _ ↦ τ
  have hMh₀_le : ∀ᵐ ω ∂μ, |maxSingleSup h₀ X' ω| ≤ |Mτ ω| := by
    filter_upwards [ae_all_iff.mpr hbdd] with ω hω
    have hMτ_nn : 0 ≤ M ω + τ := add_nonneg (maxSingleSup_nonneg f X ω) hτ_pos.le
    rw [abs_of_nonneg (maxSingleSup_nonneg h₀ X' ω), show Mτ ω = M ω + τ from rfl,
      abs_of_nonneg hMτ_nn]
    refine maxSingleSup_le_iff.mpr ⟨hMτ_nn, fun i ↦ ciSup_le fun j ↦ ?_⟩
    exact (abs_sub _ _).trans (add_le_add
      ((hh_le_f j (X i ω)).trans
        ((le_ciSup (hω i) j).trans ((maxSingleSup_le_iff.mp le_rfl).2 i)))
      (hch_bdd j i))
  have hmem_const : MemOrliczPsi α (fun _ : Ω ↦ τ) μ := by
    rw [memOrliczPsi_iff, eOrliczPsiNorm_const hα0]
    exact ENNReal.ofReal_ne_top
  have hmem_Mτ : MemOrliczPsi α Mτ μ :=
    ne_top_of_le_ne_top
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.add_ne_top.mpr ⟨hmem, hmem_const⟩))
      (eOrliczPsiNorm_add_le hα0 hα1 hM_aesm aestronglyMeasurable_const)
  have hmem_h₀ : MemOrliczPsi α (maxSingleSup h₀ X') μ :=
    ne_top_of_le_ne_top hmem_Mτ (eOrliczPsiNorm_mono_ae hα0 hMh₀_le)
  have hnorm_h₀ : psiOrliczNorm α (maxSingleSup h₀ X') μ ≤ C_env * s := by
    calc psiOrliczNorm α (maxSingleSup h₀ X') μ
        ≤ psiOrliczNorm α Mτ μ := psiOrliczNorm_mono_ae hα0 hmem_Mτ hMh₀_le
      _ ≤ 2 ^ (1 / α - 1) * (s + psiOrliczNorm α (fun _ ↦ τ) μ) :=
          psiOrliczNorm_add_le hα0 hα1 hM_aesm aestronglyMeasurable_const hmem hmem_const
      _ = 2 ^ (1 / α - 1) * (s + τ / (Real.log 2) ^ (1 / α)) := by
          rw [psiOrliczNorm_const hα0, abs_of_pos hτ_pos]
      _ ≤ 2 ^ (1 / α - 1) * (s + (8 * C_int * s) / (Real.log 2) ^ (1 / α)) :=
          mul_le_mul_of_nonneg_left
            (add_le_add le_rfl (div_le_div_of_nonneg_right hτ_le hlog2_pow.le)) (by positivity)
      _ = C_env * s := by dsimp [C_env]; ring
  have hZgt_int : Integrable Z_gt μ :=
    integrable_iSup_abs_sum_of_memOrliczPsi hα0 hh₀_meas (fun i ↦ (hX' i).aemeasurable)
      hbdd_h₀ hmem_h₀
  -- Hoffmann–Jørgensen expectation bound `∫ Z_gt ≤ 16 * EM ≤ 16 * C_int * s`.
  have hZh_exp : ∫ ω, Z_h ω ∂μ ≤ 8 * EM := by
    refine integral_iSup_abs_sum_tail_le_eight_mul hh_meas hh_le_f hX hind hbdd hM_int
      hEM_pos (fun ω hω hle j i ↦ ?_) hZh_int
    have hxA : X i ω ∈ A_τ := fun k ↦
      ((le_ciSup (hω i) k).trans ((maxSingleSup_le_iff.mp le_rfl).2 i)).trans hle
    exact Set.indicator_of_notMem (not_not.mpr hxA) (f j)
  have hZgt_le_Zh : ∀ᵐ ω ∂μ, Z_gt ω ≤ Z_h ω + ∫ ω', Z_h ω' ∂μ := by
    have hsum_ch (j : ι) : |∑ i : Fin n, ch j i| ≤ ∫ ω', Z_h ω' ∂μ := by
      obtain ⟨hsum_int, hsum_eq⟩ := integral_sum_fin (fun i ↦ hh_int j i)
      rw [show (∑ i : Fin n, ch j i) = ∫ ω', ∑ i : Fin n, h j (X i ω') ∂μ from hsum_eq.symm]
      refine abs_integral_le_integral_abs.trans (integral_mono_ae hsum_int.abs hZh_int ?_)
      filter_upwards [ae_all_iff.mpr hbdd_h] with ω' hω'
      have hbh' : BddAbove (Set.range fun k : ι ↦ |∑ i : Fin n, h k (X i ω')|) := by
        choose C hC using hω'
        refine ⟨∑ i : Fin n, C i, ?_⟩
        rintro _ ⟨k, rfl⟩
        exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ hC i ⟨k, rfl⟩)
      exact le_ciSup hbh' j
    filter_upwards [ae_all_iff.mpr hbdd_h] with ω hω
    have hbh : BddAbove (Set.range fun k : ι ↦ |∑ i : Fin n, h k (X i ω)|) := by
      choose C hC using hω
      refine ⟨∑ i : Fin n, C i, ?_⟩
      rintro _ ⟨k, rfl⟩
      exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ hC i ⟨k, rfl⟩)
    refine ciSup_le fun j ↦ ?_
    have hsub : (∑ i : Fin n, h₀ j (X' i ω)) =
        (∑ i : Fin n, h j (X i ω)) - ∑ i : Fin n, ch j i := by
      simp [h₀, X', Finset.sum_sub_distrib]
    rw [hsub]
    exact (abs_sub _ _).trans (add_le_add (le_ciSup hbh j) (hsum_ch j))
  have hZgt_exp : ∫ ω, Z_gt ω ∂μ ≤ 16 * C_int * s := by
    calc ∫ ω, Z_gt ω ∂μ
        ≤ ∫ ω, (Z_h ω + ∫ ω', Z_h ω' ∂μ) ∂μ :=
          integral_mono_ae hZgt_int (hZh_int.add (integrable_const _)) hZgt_le_Zh
      _ = (∫ ω, Z_h ω ∂μ) + ∫ ω', Z_h ω' ∂μ := by
          rw [integral_add hZh_int (integrable_const _), integral_const, probReal_univ, one_smul]
      _ ≤ 8 * EM + 8 * EM := add_le_add hZh_exp hZh_exp
      _ ≤ 16 * (C_int * s) := by linarith
      _ = 16 * C_int * s := by ring
  -- Ledoux–Talagrand Orlicz bound on `Z_gt` and Chebyshev exponential tail.
  have hZgt_eq : Z_gt = partialSup h₀ X' n :=
    funext fun ω ↦ (partialSup_eq_iSup_abs_sum h₀ X' ω).symm
  obtain ⟨hmem_Zgt, hnorm_Zgt_raw⟩ : MemOrliczPsi α Z_gt μ ∧
      psiOrliczNorm α Z_gt μ ≤
        K_T * (∫ ω, Z_gt ω ∂μ + psiOrliczNorm α (maxSingleSup h₀ X') μ) := by
    rw [hZgt_eq]
    exact hKT hh₀_meas (fun i ↦ (hX' i).aemeasurable) hind' hbdd_h₀ hmem_h₀
  have hnorm_Zgt : psiOrliczNorm α Z_gt μ ≤ B₂_const * s := by
    calc psiOrliczNorm α Z_gt μ
        ≤ K_T * (∫ ω, Z_gt ω ∂μ + psiOrliczNorm α (maxSingleSup h₀ X') μ) := hnorm_Zgt_raw
      _ ≤ K_T * (16 * C_int * s + C_env * s) :=
          mul_le_mul_of_nonneg_left (add_le_add hZgt_exp hnorm_h₀) hKT_pos.le
      _ = B₂_const * s := by dsimp [B₂_const]; ring
  have hZgt_aesm : AEStronglyMeasurable Z_gt μ := hZgt_int.aestronglyMeasurable
  have htail_Zgt : μ.real {ω | t / 4 ≤ |Z_gt ω|} ≤ 2 * Real.exp (-((t / (K₂ * s)) ^ α)) := by
    rcases eq_or_lt_of_le (psiOrliczNorm_nonneg α Z_gt μ) with hz0 | hz_pos
    · rw [measureReal_abs_ge_eq_zero_of_psiOrliczNorm_eq_zero hα0 hZgt_aesm hmem_Zgt hz0.symm
        (by positivity)]
      positivity
    · refine (measureReal_abs_ge_le_of_memOrliczPsi hα0 hZgt_aesm hmem_Zgt hz_pos
        (by positivity)).trans ?_
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg ?_)) zero_le_two
      refine Real.rpow_le_rpow (div_nonneg ht_pos.le (mul_pos hK₂_pos hs_pos).le) ?_ hα0.le
      have h4 : 4 * B₂_const ≤ K₂ := le_max_right _ _
      have hK₂_ge : 4 * psiOrliczNorm α Z_gt μ ≤ K₂ * s :=
        ((mul_le_mul_of_nonneg_left hnorm_Zgt (by norm_num)).trans_eq (by ring)).trans
          (mul_le_mul_of_nonneg_right h4 hs_nn)
      rw [div_div]
      exact div_le_div_of_nonneg_left ht_pos.le (by positivity) hK₂_ge
  -- Bounded part `Z_le` via Klein–Rio (handling `σsq_g = 0` separately for `0 / 0` safety).
  obtain ⟨hf_sq_int, hσ_bdd, _⟩ :=
    bddAbove_sum_integral_sq_of_memOrliczPsi hα0 hf hX_aem hbdd hmem
  set σsq_g : ℝ := ⨆ j : ι, ∑ i : Fin n, ∫ ω, (g₀ j (X' i ω)) ^ 2 ∂μ
  have hσg_nn : 0 ≤ σsq_g :=
    Real.iSup_nonneg fun _ ↦ Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
  have hσg_le : σsq_g ≤ σsq := by
    refine ciSup_le fun j ↦ (Finset.sum_le_sum fun i _ ↦ ?_).trans (le_ciSup hσ_bdd j)
    refine (integral_sub_integral_sq_le ((hg_meas j).comp (hX i))
      fun ω ↦ hg_bdd j (X i ω)).trans ?_
    refine integral_mono ?_ (hf_sq_int j i) fun ω ↦ ?_
    · exact (integrable_const (τ ^ 2)).mono'
        (((hg_meas j).comp (hX i)).pow_const 2).aestronglyMeasurable
        (Eventually.of_forall fun ω ↦ by
          rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (hg_bdd j (X i ω)) 2)
    · dsimp [g]; by_cases hx : X i ω ∈ A_τ
      · rw [Set.indicator_of_mem hx]
      · rw [Set.indicator_of_notMem hx, sq_eq_zero_iff.mpr rfl]; exact sq_nonneg _
  have htail_Zle : μ.real {ω | (1 + η / 2) * ∫ ω', Z_le ω' ∂μ + t / 2 ≤ Z_le ω} ≤
      Real.exp (-(t ^ 2 / (K₁ * σsq))) + Real.exp (-((t / (K₂ * s)) ^ α)) := by
    rcases eq_or_lt_of_le hσg_nn with hσg0 | hσg_pos
    · -- When `σsq_g = 0`, every `g₀ j (X' i ·)` vanishes a.e., so `Z_le =ᵐ[μ] 0`.
      have hg₀_sq_bdd :
          BddAbove (Set.range fun j : ι ↦ ∑ i : Fin n, ∫ ω, (g₀ j (X' i ω)) ^ 2 ∂μ) := by
        refine ⟨(n : ℝ) * (2 * τ) ^ 2, ?_⟩
        rintro _ ⟨j, rfl⟩
        calc ∑ i : Fin n, ∫ ω, (g₀ j (X' i ω)) ^ 2 ∂μ
            ≤ ∑ _i : Fin n, (2 * τ) ^ 2 := Finset.sum_le_sum fun i _ ↦ by
              refine (integral_mono ?_ (integrable_const ((2 * τ) ^ 2)) fun ω ↦ ?_).trans_eq
                (by simp)
              · exact (integrable_const ((2 * τ) ^ 2)).mono'
                  (((hg₀_meas j).comp (hX' i)).pow_const 2).aestronglyMeasurable
                  (Eventually.of_forall fun ω ↦ by
                    rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
                    exact pow_le_pow_left₀ (abs_nonneg _) (hg₀_bdd j (X' i ω)) 2)
              · rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hg₀_bdd j (X' i ω)) 2
          _ = (n : ℝ) * (2 * τ) ^ 2 := by simp
      have hg₀_ae0 : ∀ j : ι, ∀ i : Fin n, (fun ω ↦ g₀ j (X' i ω)) =ᵐ[μ] 0 := by
        intro j i
        have hsum_le : ∑ k : Fin n, ∫ ω, (g₀ j (X' k ω)) ^ 2 ∂μ ≤ 0 :=
          (le_ciSup hg₀_sq_bdd j).trans hσg0.symm.le
        have hint_gi : Integrable (fun ω ↦ (g₀ j (X' i ω)) ^ 2) μ :=
          (integrable_const ((2 * τ) ^ 2)).mono'
            (((hg₀_meas j).comp (hX' i)).pow_const 2).aestronglyMeasurable
            (Eventually.of_forall fun ω ↦ by
              rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
              exact pow_le_pow_left₀ (abs_nonneg _) (hg₀_bdd j (X' i ω)) 2)
        have hi0 : ∫ ω, (g₀ j (X' i ω)) ^ 2 ∂μ = 0 := le_antisymm
          ((Finset.single_le_sum (fun k _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
            (Finset.mem_univ i)).trans hsum_le)
          (integral_nonneg fun _ ↦ sq_nonneg _)
        exact ((integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) hint_gi).mp hi0).mono
          fun _ hω ↦ sq_eq_zero_iff.mp hω
      have hZle_ae0 : Z_le =ᵐ[μ] fun _ ↦ (0 : ℝ) := by
        filter_upwards [ae_all_iff.mpr fun j ↦ ae_all_iff.mpr (hg₀_ae0 j)] with ω hω
        dsimp [Z_le]
        simp [show ∀ j : ι, ∑ i : Fin n, g₀ j (X' i ω) = 0 from fun j ↦
          Finset.sum_eq_zero fun i _ ↦ hω j i]
      have hintZle0 : ∫ ω', Z_le ω' ∂μ = 0 := by
        rw [integral_congr_ae hZle_ae0, integral_zero]
      have hnull : μ {ω | (1 + η / 2) * ∫ ω', Z_le ω' ∂μ + t / 2 ≤ Z_le ω} = 0 := by
        refine measure_mono_null (t := {ω | Z_le ω ≠ 0}) (fun ω hω h0 ↦ ?_) (ae_iff.mp hZle_ae0)
        simp only [Set.mem_ofPred_eq, hintZle0, mul_zero, zero_add, h0] at hω
        linarith
      rw [measureReal_def, hnull, ENNReal.toReal_zero]
      positivity
    · have hσ_pos : 0 < σsq := hσg_pos.trans_le hσg_le
      have hkr := measureReal_iSup_abs_sum_ge_le_subgaussian_add_exp hX' hind' hg₀_meas
        (by positivity : 0 ≤ 2 * τ) hg₀_bdd hg₀_mean (half_pos hη) zero_lt_one
        (half_pos ht_pos).le
      refine hkr.trans (add_le_add ?_ ?_)
      · refine Real.exp_le_exp.mpr (neg_le_neg ?_)
        have heq : (t / 2) ^ 2 / (2 * (1 + (1 : ℝ)) * σsq_g) = t ^ 2 / (16 * σsq_g) := by ring
        rw [heq]
        exact div_le_div_of_nonneg_left (sq_nonneg t) (by positivity)
          (mul_le_mul_of_nonneg_left hσg_le (by norm_num))
      · refine Real.exp_le_exp.mpr (neg_le_neg ?_)
        have hden_eq : (t / 2) / ((1 + (1 : ℝ)⁻¹) * (3 + 2 * (η / 2)⁻¹) * (2 * τ)) =
            t / (8 * (3 + 4 / η) * τ) := by
          field_simp [hη.ne', hτ_pos.ne']; ring
        rw [hden_eq]
        have hu_gt1 : 1 ≤ t / (K₂ * s) := (one_le_div (mul_pos hK₂_pos hs_pos)).mpr ht_small.le
        have hrpow_le_u : (t / (K₂ * s)) ^ α ≤ t / (K₂ * s) := by
          simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hu_gt1 hα1
        have h1 : 8 * (3 + 4 / η) * τ ≤ B₁_const * s :=
          (mul_le_mul_of_nonneg_left hτ_le (by positivity)).trans_eq (by dsimp [B₁_const]; ring)
        have h2 : B₁_const ≤ K₂ := (le_max_left _ _).trans (le_max_left _ _)
        have hB₁_le : 8 * (3 + 4 / η) * τ ≤ K₂ * s :=
          h1.trans (mul_le_mul_of_nonneg_right h2 hs_nn)
        exact hrpow_le_u.trans (div_le_div_of_nonneg_left ht_pos.le (by positivity) hB₁_le)
  -- Final union bound combining `Z ≤ Z_le + Z_gt` and `Z_le ≤ Z + Z_gt` on the full-measure set.
  have hΩ_bdd : ∀ᵐ ω ∂μ, ∀ i : Fin n, BddAbove (Set.range fun j : ι ↦ |f j (X i ω)|) :=
    ae_all_iff.mpr hbdd
  have htri : ∀ᵐ ω ∂μ, Z ω ≤ Z_le ω + Z_gt ω ∧ Z_le ω ≤ Z ω + Z_gt ω := by
    filter_upwards [hΩ_bdd] with ω hω
    choose C hC using hω
    have hbZ : BddAbove (Set.range fun j : ι ↦ |∑ i : Fin n, f j (X i ω)|) := by
      refine ⟨∑ i : Fin n, C i, ?_⟩
      rintro _ ⟨j, rfl⟩
      exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ hC i ⟨j, rfl⟩)
    have hbZle : BddAbove (Set.range fun j : ι ↦ |∑ i : Fin n, g₀ j (X' i ω)|) := by
      refine ⟨(n : ℝ) * (2 * τ), ?_⟩
      rintro _ ⟨j, rfl⟩
      exact (Finset.abs_sum_le_sum_abs _ _).trans
        ((Finset.sum_le_sum fun i _ ↦ hg₀_bdd j (X' i ω)).trans_eq (by simp))
    have hbZgt : BddAbove (Set.range fun j : ι ↦ |∑ i : Fin n, h₀ j (X' i ω)|) := by
      refine ⟨∑ i : Fin n, (C i + τ), ?_⟩
      rintro _ ⟨j, rfl⟩
      exact (Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun i _ ↦ (abs_sub _ _).trans
          (add_le_add ((hh_le_f j (X i ω)).trans (hC i ⟨j, rfl⟩)) (hch_bdd j i)))
    refine ⟨ciSup_le fun j ↦ ?_, ciSup_le fun j ↦ ?_⟩
    · have hsum : (∑ i : Fin n, f j (X i ω)) =
          (∑ i : Fin n, g₀ j (X' i ω)) + ∑ i : Fin n, h₀ j (X' i ω) := by
        rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ ↦ (hdecomp j i ω).symm
      rw [hsum]
      exact (abs_add_le _ _).trans (add_le_add (le_ciSup hbZle j) (le_ciSup hbZgt j))
    · have hsum : (∑ i : Fin n, g₀ j (X' i ω)) =
          (∑ i : Fin n, f j (X i ω)) - ∑ i : Fin n, h₀ j (X' i ω) := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ by linarith [hdecomp j i ω]
      rw [hsum]
      exact (abs_sub _ _).trans (add_le_add (le_ciSup hbZ j) (le_ciSup hbZgt j))
  have hint_tri : ∫ ω, Z_le ω ∂μ ≤ ∫ ω, Z ω ∂μ + ∫ ω, Z_gt ω ∂μ :=
    (integral_mono_ae hZle_int (hZ_int.add hZgt_int) (htri.mono fun _ h ↦ h.2)).trans_eq
      (integral_add hZ_int hZgt_int)
  have hintZ_nn : 0 ≤ ∫ ω, Z ω ∂μ := integral_nonneg hZ_nn
  have hshift : (1 + η / 2) * ∫ ω, Z_gt ω ∂μ ≤ t / 4 := by
    have hK₂_shift : 64 * (1 + η / 2) * C_int ≤ K₂ := (le_max_right _ _).trans (le_max_left _ _)
    have h1a : (1 + η / 2) * ∫ ω, Z_gt ω ∂μ ≤ (1 + η / 2) * (16 * C_int * s) :=
      mul_le_mul_of_nonneg_left hZgt_exp (by positivity)
    have h1 : 4 * ((1 + η / 2) * ∫ ω, Z_gt ω ∂μ) ≤ 64 * (1 + η / 2) * C_int * s :=
      (mul_le_mul_of_nonneg_left h1a (by norm_num)).trans_eq (by ring)
    have h2 : 64 * (1 + η / 2) * C_int * s ≤ K₂ * s :=
      mul_le_mul_of_nonneg_right hK₂_shift hs_nn
    linarith
  let N_null : Set Ω := {ω | ¬(Z ω ≤ Z_le ω + Z_gt ω ∧ Z_le ω ≤ Z ω + Z_gt ω)}
  have hN_null : μ N_null = 0 := ae_iff.mp htri
  let E₁ : Set Ω := {ω | (1 + η / 2) * ∫ ω', Z_le ω' ∂μ + t / 2 ≤ Z_le ω}
  let E₂ : Set Ω := {ω | t / 4 ≤ |Z_gt ω|}
  have hsub_event : {ω | (1 + η) * ∫ ω', Z ω' ∂μ + t < Z ω} ⊆ N_null ∪ (E₁ ∪ E₂) := by
    intro ω hω
    by_cases hN : ω ∈ N_null
    · exact Or.inl hN
    · right
      have hω_tri : Z ω ≤ Z_le ω + Z_gt ω := (not_not.mp hN).1
      change (1 + η) * ∫ ω', Z ω' ∂μ + t < Z ω at hω
      by_contra hnot
      rw [Set.mem_union, not_or] at hnot
      have h1 : Z_le ω < (1 + η / 2) * ∫ ω', Z_le ω' ∂μ + t / 2 :=
        lt_of_not_ge hnot.1
      have h2 : Z_gt ω < t / 4 := by
        have hlt : |Z_gt ω| < t / 4 := lt_of_not_ge hnot.2
        rwa [abs_of_nonneg (hZgt_nn ω)] at hlt
      have hlin1 : (1 + η / 2) * ∫ ω', Z_le ω' ∂μ ≤
          (1 + η / 2) * ∫ ω', Z ω' ∂μ + (1 + η / 2) * ∫ ω', Z_gt ω' ∂μ :=
        (mul_le_mul_of_nonneg_left hint_tri (by positivity)).trans_eq (by ring)
      have hηZ : 0 ≤ (η / 2) * ∫ ω', Z ω' ∂μ := mul_nonneg (half_pos hη).le hintZ_nn
      have hZ_split : (1 + η) * ∫ ω', Z ω' ∂μ =
          (1 + η / 2) * ∫ ω', Z ω' ∂μ + (η / 2) * ∫ ω', Z ω' ∂μ := by ring
      linarith
  have hmeas_bound : μ {ω | (1 + η) * ∫ ω', Z ω' ∂μ + t < Z ω} ≤ μ (E₁ ∪ E₂) :=
    (measure_mono hsub_event).trans ((measure_union_le _ _).trans_eq (by simp [hN_null]))
  calc μ.real {ω | (1 + η) * ∫ ω', Z ω' ∂μ + t < Z ω}
      ≤ μ.real (E₁ ∪ E₂) := ENNReal.toReal_mono (measure_ne_top μ _) hmeas_bound
    _ ≤ μ.real E₁ + μ.real E₂ := measureReal_union_le E₁ E₂
    _ ≤ (Real.exp (-(t ^ 2 / (K₁ * σsq))) + Real.exp (-((t / (K₂ * s)) ^ α))) +
          2 * Real.exp (-((t / (K₂ * s)) ^ α)) := add_le_add htail_Zle htail_Zgt
    _ = Real.exp (-(t ^ 2 / (K₁ * σsq))) + 3 * Real.exp (-((t / (K₂ * s)) ^ α)) := by ring

end AdamczakInequality

/-! ### High-probability inversion and sub-exponential ($\alpha = 1$) specializations -/

section HighProbabilityAndSubexponential

/-- **High-probability form of Adamczak's concentration inequality** ($0 < \alpha \le 1$): for
every $\alpha \in (0, 1]$ and $\eta > 0$, there exist universal constants $C_1, C_2 > 0$ depending
only on $\alpha$ and $\eta$ such that for any $\delta \in (0, 1]$, with probability at least
$1 - \delta$,
$$Z \le (1 + \eta)\,\mathbb{E}[Z] +
  \max\Bigl(\sqrt{C_1 \sigma^2 \log(4 / \delta)},\;
    C_2 \|M\|_{\psi_\alpha} \bigl(\log(12 / \delta)\bigr)^{1/\alpha}\Bigr).$$ -/
theorem exists_adamczak_high_prob_const {α η : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (hη : 0 < η) :
    ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧
      ∀ {n : ℕ} {ι Ω S : Type*} [Countable ι] [Nonempty ι] [MeasurableSpace Ω]
        [MeasurableSpace S] {μ : Measure Ω} [IsProbabilityMeasure μ] {f : ι → S → ℝ},
        (∀ j, Measurable (f j)) →
        ∀ {X : Fin n → Ω → S}, (∀ i, Measurable (X i)) → iIndepFun X μ →
        (∀ j i, ∫ ω, f j (X i ω) ∂μ = 0) →
        (∀ i : Fin n, ∀ᵐ ω ∂μ, BddAbove (Set.range fun j : ι ↦ |f j (X i ω)|)) →
        MemOrliczPsi α (maxSingleSup f X) μ →
        let Z : Ω → ℝ := fun ω ↦ ⨆ j : ι, |∑ i : Fin n, f j (X i ω)|
        let σsq : ℝ := ⨆ j : ι, ∑ i : Fin n, ∫ ω, (f j (X i ω)) ^ 2 ∂μ
        ∀ {δ : ℝ}, 0 < δ → δ ≤ 1 →
          1 - δ ≤ μ.real {ω | Z ω ≤ (1 + η) * ∫ ω', Z ω' ∂μ +
            max (Real.sqrt (C₁ * σsq * Real.log (4 / δ)))
              (C₂ * psiOrliczNorm α (maxSingleSup f X) μ * (Real.log (12 / δ)) ^ (1 / α))} := by
  obtain ⟨K₁, K₂, hK₁, hK₂, htail⟩ := exists_adamczak_tail_const hα0 hα1 hη
  refine ⟨K₁, K₂, hK₁, hK₂, ?_⟩
  intro n ι Ω S _ _ _ _ μ _ f hf X hX hind hmean hbdd hmem Z σsq δ hδ0 hδ1
  set s : ℝ := psiOrliczNorm α (maxSingleSup f X) μ
  have hs_nn : 0 ≤ s := psiOrliczNorm_nonneg _ _ _
  have hX_aem : ∀ i, AEMeasurable (X i) μ := fun i ↦ (hX i).aemeasurable
  obtain ⟨hf_sq_int, hσ_bdd, hσ_nn⟩ :=
    bddAbove_sum_integral_sq_of_memOrliczPsi hα0 hf hX_aem hbdd hmem
  have hlog4 : 0 < Real.log (4 / δ) := Real.log_pos (by rw [lt_div_iff₀ hδ0]; linarith)
  have hlog12 : 0 < Real.log (12 / δ) := Real.log_pos (by rw [lt_div_iff₀ hδ0]; linarith)
  set t₁ : ℝ := Real.sqrt (K₁ * σsq * Real.log (4 / δ))
  set t₂ : ℝ := K₂ * s * (Real.log (12 / δ)) ^ (1 / α)
  set t : ℝ := max t₁ t₂
  have ht_nn : 0 ≤ t := (Real.sqrt_nonneg _).trans (le_max_left t₁ t₂)
  set A : ℝ := (1 + η) * ∫ ω', Z ω' ∂μ + t
  have hZ_meas : Measurable Z :=
    Measurable.iSup fun j ↦ continuous_abs.measurable.comp
      (Finset.measurable_sum Finset.univ fun i _ ↦ (hf j).comp (hX i))
  have hgood_meas : MeasurableSet {ω | Z ω ≤ A} := measurableSet_le hZ_meas measurable_const
  have hcompl : ({ω | Z ω ≤ A})ᶜ = {ω | A < Z ω} := by ext ω; simp
  suffices hbad : μ.real {ω | A < Z ω} ≤ δ by
    rw [← hcompl, probReal_compl_eq_one_sub hgood_meas] at hbad
    linarith
  -- Separate the degenerate zero-variance / zero-Orlicz-norm regimes from the positive regime.
  rcases eq_or_lt_of_le hσ_nn with hσ0 | hσ_pos
  · have hZ_ae0 : Z =ᵐ[μ] fun _ ↦ (0 : ℝ) := by
      have hf_ae0 : ∀ j : ι, ∀ i : Fin n, (fun ω ↦ f j (X i ω)) =ᵐ[μ] fun _ ↦ (0 : ℝ) := by
        intro j i
        have hsum_le : ∑ k : Fin n, ∫ ω, (f j (X k ω)) ^ 2 ∂μ ≤ 0 :=
          (le_ciSup hσ_bdd j).trans hσ0.symm.le
        have hi0 : ∫ ω, (f j (X i ω)) ^ 2 ∂μ = 0 := le_antisymm
          ((Finset.single_le_sum (fun k _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
            (Finset.mem_univ i)).trans hsum_le)
          (integral_nonneg fun _ ↦ sq_nonneg _)
        exact ((integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) (hf_sq_int j i)).mp hi0).mono
          fun _ hω ↦ sq_eq_zero_iff.mp hω
      filter_upwards [ae_all_iff.mpr fun j ↦ ae_all_iff.mpr (hf_ae0 j)] with ω hω
      dsimp [Z]
      simp [show ∀ j : ι, ∑ i : Fin n, f j (X i ω) = 0 from fun j ↦
        Finset.sum_eq_zero fun i _ ↦ hω j i]
    have hint0 : ∫ ω', Z ω' ∂μ = 0 := by rw [integral_congr_ae hZ_ae0, integral_zero]
    have hnull : μ {ω | A < Z ω} = 0 := by
      refine measure_mono_null (t := {ω | Z ω ≠ 0}) (fun ω hω h0 ↦ ?_) (ae_iff.mp hZ_ae0)
      simp only [Set.mem_ofPred_eq, A, hint0, mul_zero, zero_add, h0] at hω
      linarith
    rw [measureReal_def, hnull, ENNReal.toReal_zero]
    exact hδ0.le
  rcases eq_or_lt_of_le hs_nn with hs0 | hs_pos
  · have hM_ae0 : maxSingleSup f X =ᵐ[μ] 0 :=
      (eOrliczPsiNorm_eq_zero_iff hα0
        (aemeasurable_maxSingleSup hf hX_aem).aestronglyMeasurable).mp
        ((ENNReal.toReal_eq_zero_iff _).mp hs0.symm |>.resolve_right hmem)
    have hZ_ae0 : Z =ᵐ[μ] fun _ ↦ (0 : ℝ) := by
      filter_upwards [hM_ae0, ae_all_iff.mpr hbdd] with ω hM0 hω
      have hZ_nn : 0 ≤ Z ω := by
        rw [show Z ω = partialSup f X n ω from (partialSup_eq_iSup_abs_sum f X ω).symm]
        exact partialSup_nonneg f X n ω
      have hZ_le : Z ω ≤ (n : ℝ) * maxSingleSup f X ω := by
        rw [show Z ω = partialSup f X n ω from (partialSup_eq_iSup_abs_sum f X ω).symm]
        exact (partialSup_le_maxPartialSup f X ω le_rfl).trans
          (maxPartialSup_le_mul_maxSingleSup hω)
      have hM0' : maxSingleSup f X ω = 0 := hM0
      rw [hM0', mul_zero] at hZ_le
      linarith
    have hint0 : ∫ ω', Z ω' ∂μ = 0 := by rw [integral_congr_ae hZ_ae0, integral_zero]
    have hnull : μ {ω | A < Z ω} = 0 := by
      refine measure_mono_null (t := {ω | Z ω ≠ 0}) (fun ω hω h0 ↦ ?_) (ae_iff.mp hZ_ae0)
      simp only [Set.mem_ofPred_eq, A, hint0, mul_zero, zero_add, h0] at hω
      linarith
    rw [measureReal_def, hnull, ENNReal.toReal_zero]
    exact hδ0.le
  -- Strictly positive `σsq > 0` and `s > 0`: invert both exponential terms of `htail`.
  have hb := htail hf hX hind hmean hbdd hmem ht_nn
  have h1 : Real.exp (-(t ^ 2 / (K₁ * σsq))) ≤ δ / 4 := by
    have ht1_sq : K₁ * σsq * Real.log (4 / δ) ≤ t ^ 2 := by
      calc K₁ * σsq * Real.log (4 / δ) = t₁ ^ 2 := (Real.sq_sqrt (by positivity)).symm
        _ ≤ t ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) (le_max_left t₁ t₂) 2
    have hdiv : Real.log (4 / δ) ≤ t ^ 2 / (K₁ * σsq) :=
      (le_div_iff₀' (mul_pos hK₁ hσ_pos)).mpr ht1_sq
    calc Real.exp (-(t ^ 2 / (K₁ * σsq)))
        ≤ Real.exp (-Real.log (4 / δ)) := Real.exp_le_exp.mpr (neg_le_neg hdiv)
      _ = δ / 4 := by rw [Real.exp_neg, Real.exp_log (by positivity), inv_div]
  have h2 : 3 * Real.exp (-((t / (K₂ * s)) ^ α)) ≤ δ / 4 := by
    have hdiv : (Real.log (12 / δ)) ^ (1 / α) ≤ t / (K₂ * s) :=
      (le_div_iff₀' (mul_pos hK₂ hs_pos)).mpr (le_max_right t₁ t₂)
    have hrpow : Real.log (12 / δ) ≤ (t / (K₂ * s)) ^ α := by
      calc Real.log (12 / δ) = ((Real.log (12 / δ)) ^ (1 / α)) ^ α := by
            rw [← Real.rpow_mul hlog12.le, one_div_mul_cancel hα0.ne', Real.rpow_one]
        _ ≤ (t / (K₂ * s)) ^ α :=
            Real.rpow_le_rpow (Real.rpow_nonneg hlog12.le _) hdiv hα0.le
    calc 3 * Real.exp (-((t / (K₂ * s)) ^ α))
        ≤ 3 * Real.exp (-Real.log (12 / δ)) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg hrpow)) (by norm_num)
      _ = δ / 4 := by
          rw [Real.exp_neg, Real.exp_log (by positivity), inv_div]
          ring
  linarith

/-- **Sub-exponential ($\alpha = 1$) specialization of Adamczak's tail inequality**: for every
$\eta > 0$, there exist $K_1, K_2 > 0$ depending only on $\eta$ such that under
$M = \mathrm{maxSingleSup}\,f\,X \in L^{\psi_1}(\mu)$,
$$\mu_{\mathbb{R}}\bigl(\{Z > (1 + \eta)\,\mathbb{E}[Z] + t\}\bigr) \le
  \exp\!\left(-\frac{t^2}{K_1 \sigma^2}\right) +
  3 \exp\!\left(-\frac{t}{K_2 \|M\|_{\psi_1}}\right)$$
for every $t \ge 0$. -/
theorem exists_adamczak_subexp_tail_const {η : ℝ} (hη : 0 < η) :
    ∃ K₁ K₂ : ℝ, 0 < K₁ ∧ 0 < K₂ ∧
      ∀ {n : ℕ} {ι Ω S : Type*} [Countable ι] [Nonempty ι] [MeasurableSpace Ω]
        [MeasurableSpace S] {μ : Measure Ω} [IsProbabilityMeasure μ] {f : ι → S → ℝ},
        (∀ j, Measurable (f j)) →
        ∀ {X : Fin n → Ω → S}, (∀ i, Measurable (X i)) → iIndepFun X μ →
        (∀ j i, ∫ ω, f j (X i ω) ∂μ = 0) →
        (∀ i : Fin n, ∀ᵐ ω ∂μ, BddAbove (Set.range fun j : ι ↦ |f j (X i ω)|)) →
        MemOrliczPsi 1 (maxSingleSup f X) μ →
        let Z : Ω → ℝ := fun ω ↦ ⨆ j : ι, |∑ i : Fin n, f j (X i ω)|
        let σsq : ℝ := ⨆ j : ι, ∑ i : Fin n, ∫ ω, (f j (X i ω)) ^ 2 ∂μ
        ∀ {t : ℝ}, 0 ≤ t →
          μ.real {ω | (1 + η) * ∫ ω', Z ω' ∂μ + t < Z ω} ≤
            Real.exp (-(t ^ 2 / (K₁ * σsq))) +
              3 * Real.exp (-(t / (K₂ * psiOrliczNorm 1 (maxSingleSup f X) μ))) := by
  obtain ⟨K₁, K₂, hK₁, hK₂, h⟩ := exists_adamczak_tail_const zero_lt_one le_rfl hη
  refine ⟨K₁, K₂, hK₁, hK₂, ?_⟩
  intro n ι Ω S _ _ _ _ μ _ f hf X hX hind hmean hbdd hmem _ _ t ht
  simpa only [Real.rpow_one] using h hf hX hind hmean hbdd hmem ht

/-- **Sub-exponential ($\alpha = 1$) high-probability form of Adamczak's concentration**:
for every $\eta > 0$, there exist $C_1, C_2 > 0$ depending only on $\eta$ such that under
$M = \mathrm{maxSingleSup}\,f\,X \in L^{\psi_1}(\mu)$ and $\delta \in (0, 1]$, with probability at
least $1 - \delta$,
$$Z \le (1 + \eta)\,\mathbb{E}[Z] +
  \max\Bigl(\sqrt{C_1 \sigma^2 \log(4 / \delta)},\;
    C_2 \|M\|_{\psi_1} \log(12 / \delta)\Bigr).$$ -/
theorem exists_adamczak_subexp_high_prob_const {η : ℝ} (hη : 0 < η) :
    ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧
      ∀ {n : ℕ} {ι Ω S : Type*} [Countable ι] [Nonempty ι] [MeasurableSpace Ω]
        [MeasurableSpace S] {μ : Measure Ω} [IsProbabilityMeasure μ] {f : ι → S → ℝ},
        (∀ j, Measurable (f j)) →
        ∀ {X : Fin n → Ω → S}, (∀ i, Measurable (X i)) → iIndepFun X μ →
        (∀ j i, ∫ ω, f j (X i ω) ∂μ = 0) →
        (∀ i : Fin n, ∀ᵐ ω ∂μ, BddAbove (Set.range fun j : ι ↦ |f j (X i ω)|)) →
        MemOrliczPsi 1 (maxSingleSup f X) μ →
        let Z : Ω → ℝ := fun ω ↦ ⨆ j : ι, |∑ i : Fin n, f j (X i ω)|
        let σsq : ℝ := ⨆ j : ι, ∑ i : Fin n, ∫ ω, (f j (X i ω)) ^ 2 ∂μ
        ∀ {δ : ℝ}, 0 < δ → δ ≤ 1 →
          1 - δ ≤ μ.real {ω | Z ω ≤ (1 + η) * ∫ ω', Z ω' ∂μ +
            max (Real.sqrt (C₁ * σsq * Real.log (4 / δ)))
              (C₂ * psiOrliczNorm 1 (maxSingleSup f X) μ * Real.log (12 / δ))} := by
  obtain ⟨C₁, C₂, hC₁, hC₂, h⟩ := exists_adamczak_high_prob_const zero_lt_one le_rfl hη
  refine ⟨C₁, C₂, hC₁, hC₂, ?_⟩
  intro n ι Ω S _ _ _ _ μ _ f hf X hX hind hmean hbdd hmem _ _ δ hδ0 hδ1
  simpa only [div_one, Real.rpow_one] using h hf hX hind hmean hbdd hmem hδ0 hδ1

end HighProbabilityAndSubexponential

/-! ### Positive Rademacher witness and Pareto heavy-tail sharpness counterexample -/

section Witnesses

open TauCeti.Probability

/-- **Nontrivial positive Rademacher witness** for Adamczak's concentration inequality: on the
two-coordinate Rademacher product space
$(\mathrm{Fin}\,2 \to \mathbb{R}, \mu_{\mathrm{Rad}}^{\otimes 2})$ with coordinate projections
$X_i(\omega) = \omega_i$ and centered function class $f = (\mathrm{id}, -\mathrm{id})$, every
hypothesis of `exists_adamczak_tail_const` holds with strictly positive expected supremum
$\mathbb{E}[Z] > 0$, strictly positive weak variance $\sigma^2 = 2 > 0$, and strictly positive
$\psi_\alpha$ envelope quasi-norm for all $\alpha \in (0, 1]$. -/
theorem exists_nontrivial_adamczak_witness :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (_ : Nontrivial Ω) (μ : Measure Ω)
      (_ : IsProbabilityMeasure μ) (X : Fin 2 → Ω → ℝ) (f : Fin 2 → ℝ → ℝ),
      (∀ j, Measurable (f j)) ∧ (∀ i, Measurable (X i)) ∧ iIndepFun X μ ∧
      (∀ j i, ∫ ω, f j (X i ω) ∂μ = 0) ∧
      (∀ i, ∀ᵐ ω ∂μ, BddAbove (Set.range fun j : Fin 2 ↦ |f j (X i ω)|)) ∧
      0 < (∫ ω, (⨆ j : Fin 2, |∑ i : Fin 2, f j (X i ω)|) ∂μ) ∧
      (⨆ j : Fin 2, ∑ i : Fin 2, ∫ ω, (f j (X i ω)) ^ 2 ∂μ) = 2 ∧
      ∀ α : ℝ, 0 < α → α ≤ 1 →
        MemOrliczPsi α (maxSingleSup f X) μ ∧ 0 < psiOrliczNorm α (maxSingleSup f X) μ := by
  let μ : Measure (Fin 2 → ℝ) := Measure.pi (fun _ : Fin 2 ↦ rademacherMeasure)
  let X (i : Fin 2) (ω : Fin 2 → ℝ) : ℝ := ω i
  let f : Fin 2 → ℝ → ℝ := ![id, fun x ↦ -x]
  have hX_meas (i : Fin 2) : Measurable (X i) := measurable_pi_apply i
  have hind : iIndepFun X μ := iIndepFun_pi fun _ ↦ measurable_id.aemeasurable
  have hf_meas (j : Fin 2) : Measurable (f j) := by
    fin_cases j; exacts [measurable_id, continuous_neg.measurable]
  have hmap (i : Fin 2) : μ.map (X i) = rademacherMeasure :=
    (measurePreserving_eval (fun _ : Fin 2 ↦ rademacherMeasure) i).map_eq
  have hmean (j i : Fin 2) : ∫ ω, f j (X i ω) ∂μ = 0 := by
    have := (hmap i) ▸ integral_map (hX_meas i).aemeasurable (hf_meas j).aestronglyMeasurable
    rw [← this, integral_rademacherMeasure]
    fin_cases j <;> norm_num [f]
  have hsq (j i : Fin 2) : ∫ ω, (f j (X i ω)) ^ 2 ∂μ = 1 := by
    have := (hmap i) ▸ integral_map (hX_meas i).aemeasurable
      ((hf_meas j).pow_const 2).aestronglyMeasurable
    rw [← this, integral_rademacherMeasure]
    fin_cases j <;> norm_num [f]
  have hσsq : (⨆ j : Fin 2, ∑ i : Fin 2, ∫ ω, (f j (X i ω)) ^ 2 ∂μ) = 2 := by
    simp [hsq]
  have hZ_eq : (fun ω : Fin 2 → ℝ ↦ ⨆ j : Fin 2, |∑ i : Fin 2, f j (X i ω)|) =
      fun ω ↦ ‖∑ i : Fin 2, X i ω‖ := funext fun ω ↦ by
    have hconst (j : Fin 2) : |∑ i : Fin 2, f j (X i ω)| = ‖∑ i : Fin 2, X i ω‖ := by
      fin_cases j
      · simp [f, Real.norm_eq_abs]
      · simp only [f, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero,
          Finset.sum_neg_distrib, abs_neg, Real.norm_eq_abs]
    simp_rw [hconst]
    simp
  have hEZ_pos : 0 < ∫ ω, (⨆ j : Fin 2, |∑ i : Fin 2, f j (X i ω)|) ∂μ := by
    rw [hZ_eq]
    have hZ_int : Integrable (fun ω ↦ ‖∑ i : Fin 2, X i ω‖) μ := by
      have hsupp_i (i : Fin 2) : ∀ᵐ ω ∂μ, ‖X i ω‖ ≤ 1 :=
        (ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure (hmap i)).mono fun ω hω ↦ by
          rcases hω with h | h <;> simp [X, h]
      refine (integrable_const (2 : ℝ)).mono'
        (continuous_norm.measurable.comp
          (Finset.measurable_sum Finset.univ fun i _ ↦ hX_meas i)).aestronglyMeasurable ?_
      filter_upwards [ae_all_iff.mpr hsupp_i] with ω hω
      rw [Real.norm_of_nonneg (norm_nonneg _)]
      exact (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ ↦ hω i).trans_eq (by norm_num))
    refine lt_of_le_of_ne (integral_nonneg fun _ ↦ norm_nonneg _) fun h0 ↦ ?_
    have hae0 : (fun ω ↦ ‖∑ i : Fin 2, X i ω‖) =ᵐ[μ] 0 :=
      (integral_eq_zero_iff_of_nonneg (fun _ ↦ norm_nonneg _) hZ_int).mp h0.symm
    have hhalf : μ.real {ω | (1 : ℝ) ≤ ‖∑ i : Fin 2, X i ω‖} = 1 / 2 :=
      exists_rademacher_levy_tight.2.2.2.2.2
    have hnull : μ {ω | (1 : ℝ) ≤ ‖∑ i : Fin 2, X i ω‖} = 0 :=
      measure_mono_null (t := {ω | ‖∑ i : Fin 2, X i ω‖ ≠ 0})
        (fun ω hω h0' ↦ by simp only [Set.mem_ofPred_eq, h0'] at hω; linarith) (ae_iff.mp hae0)
    rw [measureReal_def, hnull, ENNReal.toReal_zero] at hhalf
    norm_num at hhalf
  have hsupp : ∀ᵐ ω ∂μ, ∀ i : Fin 2, ω i = 1 ∨ ω i = -1 := ae_all_iff.mpr fun i ↦
    ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure (hmap i)
  have hMS_ae : maxSingleSup f X =ᵐ[μ] fun _ ↦ (1 : ℝ) := hsupp.mono fun ω hω ↦ by
    have h1 (i : Fin 2) : (⨆ j : Fin 2, |f j (X i ω)|) = 1 := by
      simp [show ∀ j : Fin 2, |f j (X i ω)| = 1 from fun j ↦ by
        fin_cases j <;> rcases hω i with h | h <;> simp [f, X, h]]
    rw [maxSingleSup_eq_iSup_iSup_abs]; simp [h1]
  refine ⟨Fin 2 → ℝ, inferInstance, inferInstance, μ, inferInstance, X, f, hf_meas, hX_meas,
    hind, hmean, fun _ ↦ Eventually.of_forall fun _ ↦ (Set.finite_range _).bddAbove,
    hEZ_pos, hσsq, fun α hα0 _ ↦ ?_⟩
  have hmem : MemOrliczPsi α (maxSingleSup f X) μ := by
    rw [memOrliczPsi_iff, eOrliczPsiNorm_congr_ae hMS_ae, eOrliczPsiNorm_const hα0]
    exact ENNReal.ofReal_ne_top
  have hpos : 0 < psiOrliczNorm α (maxSingleSup f X) μ := by
    rw [psiOrliczNorm_congr_ae hMS_ae, psiOrliczNorm_const hα0, abs_one]
    exact div_pos zero_lt_one (Real.rpow_pos_of_pos (Real.log_pos one_lt_two) _)
  exact ⟨hmem, hpos⟩

/-- **Sharpness counterexample (`MemOrliczPsi` cannot be replaced by finite variance)**: on
$(\mathbb{R}, \mathrm{paretoMeasure}\,1\,3)$, the single observation $X_0(\omega) = \omega$ and
centered class $f = (\omega - 3/2, -(\omega - 3/2))$ satisfy mutual independence, exact centering,
bounded coordinate envelopes, and finite positive weak variance $\sigma^2 = 3 / 4$, yet for every
$\alpha \in (0, 1]$ the envelope fails $L^{\psi_\alpha}$ membership and the empirical supremum
$Z(\omega) = |\omega - 3/2|$ admits no sub-Weibull exponential tail bound of order $\alpha$. -/
theorem exists_pareto_not_memOrliczPsi_adamczak_counterexample :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (_ : Nontrivial Ω) (μ : Measure Ω)
      (_ : IsProbabilityMeasure μ) (X : Fin 1 → Ω → ℝ) (f : Fin 2 → ℝ → ℝ),
      (∀ j, Measurable (f j)) ∧ (∀ i, Measurable (X i)) ∧ iIndepFun X μ ∧
      (∀ j i, ∫ ω, f j (X i ω) ∂μ = 0) ∧
      (∀ i, ∀ᵐ ω ∂μ, BddAbove (Set.range fun j : Fin 2 ↦ |f j (X i ω)|)) ∧
      (⨆ j : Fin 2, ∑ i : Fin 1, ∫ ω, (f j (X i ω)) ^ 2 ∂μ) = 3 / 4 ∧
      ∀ α : ℝ, 0 < α → α ≤ 1 →
        ¬ MemOrliczPsi α (maxSingleSup f X) μ ∧
        ¬ ∃ A B C : ℝ, 0 ≤ A ∧ 0 < B ∧ 0 ≤ C ∧
          ∀ t : ℝ, 0 ≤ t →
            μ.real {ω | A + t < ⨆ j : Fin 2, |∑ i : Fin 1, f j (X i ω)|} ≤
              C * Real.exp (-((t / B) ^ α)) := by
  let μ : Measure ℝ := paretoMeasure 1 3
  have hprob : IsProbabilityMeasure μ :=
    isProbabilityMeasure_paretoMeasure zero_lt_one (by norm_num)
  let X : Fin 1 → ℝ → ℝ := fun _ ω ↦ ω
  let f : Fin 2 → ℝ → ℝ := ![fun x ↦ x - 3 / 2, fun x ↦ -(x - 3 / 2)]
  have hf_meas (j : Fin 2) : Measurable (f j) := by
    fin_cases j
    · exact measurable_id.sub measurable_const
    · exact (measurable_id.sub measurable_const).neg
  have hX_meas (i : Fin 1) : Measurable (X i) := measurable_id
  have hind : iIndepFun X μ :=
    iIndepFun_iff_measure_inter_preimage_eq_mul.mpr fun S sets hsets ↦ by
      rcases S.eq_empty_or_nonempty with rfl | ⟨i₀, hi₀⟩
      · simp
      · have hS : S = {i₀} := Finset.eq_singleton_iff_unique_mem.mpr
          ⟨hi₀, fun i _ ↦ Subsingleton.elim i i₀⟩
        rw [hS]; simp
  have hid_int : Integrable (fun x : ℝ ↦ x) μ := by
    have h1 :=
      (integrable_rpow_paretoMeasure_iff (t := 1) (r := 3) zero_lt_one (by norm_num) 1).mpr
        (by norm_num)
    exact h1.congr ((ae_paretoMeasure_mem_Ici 1 3).mono fun x _ ↦ Real.rpow_one x)
  have hid_sq_int : Integrable (fun x : ℝ ↦ x ^ 2) μ := by
    have h2 :=
      (integrable_rpow_paretoMeasure_iff (t := 1) (r := 3) zero_lt_one (by norm_num) 2).mpr
        (by norm_num)
    exact h2.congr ((ae_paretoMeasure_mem_Ici 1 3).mono fun x _ ↦ Real.rpow_two x)
  have hid_mean : ∫ x : ℝ, x ∂μ = 3 / 2 := by
    rw [integral_id_paretoMeasure zero_lt_one (by norm_num)]; norm_num
  have hid_sq : ∫ x : ℝ, x ^ 2 ∂μ = 3 := by
    rw [integral_sq_paretoMeasure zero_lt_one (by norm_num)]; norm_num
  have hmean (j : Fin 2) (i : Fin 1) : ∫ ω, f j (X i ω) ∂μ = 0 := by
    fin_cases j
    · change ∫ x : ℝ, (x - 3 / 2) ∂μ = 0
      rw [integral_sub hid_int (integrable_const _), integral_const, probReal_univ, one_smul,
        hid_mean]; ring
    · change ∫ x : ℝ, -(x - 3 / 2) ∂μ = 0
      rw [integral_neg, integral_sub hid_int (integrable_const _), integral_const, probReal_univ,
        one_smul, hid_mean]; ring
  have hvar (j : Fin 2) (i : Fin 1) : ∫ ω, (f j (X i ω)) ^ 2 ∂μ = 3 / 4 := by
    have hsq_eq : ∫ x : ℝ, (x - 3 / 2) ^ 2 ∂μ = 3 / 4 := by
      let u : ℝ → ℝ := fun x ↦ x ^ 2 - 3 * x
      have hu_int : Integrable u μ := hid_sq_int.sub (hid_int.const_mul 3)
      have hu_eq : ∫ x : ℝ, u x ∂μ = 3 - 9 / 2 := by
        dsimp [u]
        rw [integral_sub hid_sq_int (hid_int.const_mul 3), integral_const_mul, hid_sq, hid_mean]
        ring
      have hexp : (fun x : ℝ ↦ (x - 3 / 2) ^ 2) = fun x ↦ u x + 9 / 4 := by
        dsimp [u]; ext x; ring
      rw [hexp, integral_add hu_int (integrable_const (9 / 4)), hu_eq, integral_const,
        probReal_univ, one_smul]
      ring
    fin_cases j
    · exact hsq_eq
    · simpa only [f, X, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero, neg_sq]
        using hsq_eq
  have hσsq : (⨆ j : Fin 2, ∑ i : Fin 1, ∫ ω, (f j (X i ω)) ^ 2 ∂μ) = 3 / 4 := by
    simp [hvar]
  have hZ_eq (ω : ℝ) : (⨆ j : Fin 2, |∑ i : Fin 1, f j (X i ω)|) = |ω - 3 / 2| := by
    have hconst (j : Fin 2) : |∑ i : Fin 1, f j (X i ω)| = |ω - 3 / 2| := by
      fin_cases j
      · simp [f, X]
      · simp [f, X, abs_sub_comm]
    simp_rw [hconst]
    simp
  have hMS_eq : maxSingleSup f X = fun ω : ℝ ↦ |ω - 3 / 2| := funext fun ω ↦ by
    rw [maxSingleSup_eq_iSup_iSup_abs]
    have hconst (j : Fin 2) : |f j (X 0 ω)| = |ω - 3 / 2| := by
      fin_cases j
      · simp [f, X]
      · simp [f, X, abs_sub_comm]
    have h0 : (⨆ j : Fin 2, |f j (X 0 ω)|) = |ω - 3 / 2| := by simp_rw [hconst]; simp
    simp [h0]
  refine ⟨ℝ, inferInstance, inferInstance, μ, hprob, X, f, hf_meas, hX_meas, hind, hmean,
    fun _ ↦ Eventually.of_forall fun _ ↦ (Set.finite_range _).bddAbove, hσsq, fun α hα0 hα1 ↦ ?_⟩
  have hnot_mem : ¬ MemOrliczPsi α (maxSingleSup f X) μ := by
    rw [hMS_eq]
    intro hmem_abs
    have hmem_sub : MemOrliczPsi α (fun ω : ℝ ↦ ω - 3 / 2) μ := by
      rwa [memOrliczPsi_iff, ← eOrliczPsiNorm_abs]
    have hmem_c : MemOrliczPsi α (fun _ : ℝ ↦ (3 / 2 : ℝ)) μ := by
      rw [memOrliczPsi_iff, eOrliczPsiNorm_const hα0]
      exact ENNReal.ofReal_ne_top
    have hmem_sum : MemOrliczPsi α ((fun ω : ℝ ↦ ω - 3 / 2) + fun _ ↦ (3 / 2 : ℝ)) μ :=
      ne_top_of_le_ne_top
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.add_ne_top.mpr ⟨hmem_sub, hmem_c⟩))
        (eOrliczPsiNorm_add_le hα0 hα1
          (measurable_id.sub measurable_const).aestronglyMeasurable aestronglyMeasurable_const)
    have hsum_id : ((fun ω : ℝ ↦ ω - 3 / 2) + fun _ ↦ (3 / 2 : ℝ)) = (id : ℝ → ℝ) := by
      ext ω; simp
    rw [hsum_id] at hmem_sum
    exact not_memOrliczPsi_id_paretoMeasure zero_lt_one (by norm_num) hα0 hmem_sum
  refine ⟨hnot_mem, ?_⟩
  rintro ⟨A, B, C, hA, hB, hC, htail⟩
  have htail_ge (t : ℝ) (ht : 0 ≤ t) :
      μ.real {ω : ℝ | (A + B) + t ≤ |ω - 3 / 2|} ≤ C * Real.exp (-((t / B) ^ α)) := by
    have hsub : {ω : ℝ | (A + B) + t ≤ |ω - 3 / 2|} ⊆
        {ω : ℝ | A + (t + B / 2) < ⨆ j : Fin 2, |∑ i : Fin 1, f j (X i ω)|} := by
      intro ω (hω : (A + B) + t ≤ |ω - 3 / 2|)
      change A + (t + B / 2) < ⨆ j : Fin 2, |∑ i : Fin 1, f j (X i ω)|
      rw [hZ_eq]
      linarith
    refine (measureReal_mono hsub).trans ((htail (t + B / 2) (by positivity)).trans ?_)
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg ?_)) hC
    exact Real.rpow_le_rpow (div_nonneg ht hB.le)
      (div_le_div_of_nonneg_right (by linarith) hB.le) hα0.le
  have hmem_abs : MemOrliczPsi α (fun ω : ℝ ↦ |ω - 3 / 2|) μ :=
    memOrliczPsi_of_subWeibull_tail hα0 hC (add_nonneg hA hB.le) hB
      (continuous_abs.measurable.comp (measurable_id.sub measurable_const)).aestronglyMeasurable
      (fun t ht ↦ by
        have ht' := htail_ge t ht
        simpa only [abs_abs] using ht')
  rw [← hMS_eq] at hmem_abs
  exact hnot_mem hmem_abs

end Witnesses

end ProbabilityTheory
