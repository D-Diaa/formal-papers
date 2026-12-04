/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Probability.EmpiricalProcess.EpiConvergence.NormalIntegrand
public import Mathlib.Probability.IdentDistrib
public import TauCeti.Topology.Semicontinuity.GammaConvergence

import Mathlib.Probability.StrongLaw

/-!
# Strong Law of Large Numbers in Epi-Convergence (Korf–Wets / Artstein–Wets)

Strong laws of large numbers in $\Gamma$-convergence (epi-convergence) for sample averages of
pairwise independent, identically distributed real-valued normal integrands on separable
pseudometric spaces. Under pointwise integrability and local lower integrability of open-set
infima, the sample averages
$$
  F_n(\omega, q) := \frac{1}{n} \sum_{i = 0}^{n - 1} c(Y_i(\omega), q)
$$
(and their positive-denominator shift at $n + 1$) $\Gamma$-converge almost surely to the expected
functional $q \mapsto \mathbb{E}[c(Y_0, q)]$.

## Main declarations

* `PaperLib.ProbabilityTheory.tendstoGamma_sampleAvg_ae`: the Korf–Wets / Artstein–Wets strong law
  of large numbers in `TauCeti.TendstoGamma` for sample averages indexed by `n : ℕ`.
* `PaperLib.ProbabilityTheory.tendstoGamma_sampleAvg_succ_ae`: positive-denominator (`n + 1`)
  formulation avoiding the totalized `0⁻¹ = 0` convention at `n = 0`.
* `PaperLib.ProbabilityTheory.tendstoGamma_sampleAvg_succ_ae_of_global`: specialization assuming
  global lower integrability of the infimum over all of `Q`.

## References

* Z. Artstein and R. J.-B. Wets, *Consistency of Minimizers and the SLLN for Stochastic Programs*,
  Journal of Convex Analysis, 1995. DOI: `10.68381/jca02001`.
* C. Hess, *Epi-convergence of sequences of normal integrands and strong consistency of the
  maximum likelihood estimator*, The Annals of Statistics, 1996. DOI: `10.1214/aos/1032526970`.
* Z. Artstein and R. A. Vitale, *A Strong Law of Large Numbers for Random Compact Sets*,
  The Annals of Probability, 1975. DOI: `10.1214/aop/1176996275`.
* R. T. Rockafellar and R. J.-B. Wets, *Variational Analysis*, Grundlehren der mathematischen
  Wissenschaften, vol. 317, Springer, 1998. DOI: `10.1007/978-3-642-02431-3`.
* O. Kallenberg, *Foundations of Modern Probability*, 3rd ed., Springer, 2021.
  DOI: `10.1007/978-3-030-61871-1`.
-/

public section

open Filter Finset MeasureTheory Set TopologicalSpace Topology _root_.ProbabilityTheory
open scoped ENNReal MeasureTheory _root_.ProbabilityTheory

namespace PaperLib.ProbabilityTheory

section StrongLawHelpers

variable {Ω α Q : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  [MeasurableSpace α] [PseudoMetricSpace Q] [SeparableSpace Q]

omit [SeparableSpace Q] in
/-- On an open set `U` containing `x` whose negative-part infimum is Lebesgue integrable, the
extended-real infimum `⨅ q ∈ U, (c (Y ω) q : EReal)` is almost surely finite, and its `.toReal`
is integrable. -/
private lemma integrable_iInf_toReal_of_isOpen {Y : Ω → α} {c : α → Q → ℝ}
    (hY : Measurable Y) (h_norm : IsNormalIntegrand c)
    {U : Set Q} (hU : IsOpen U) {x : Q} (hxU : x ∈ U)
    (h_int : Integrable (fun ω ↦ c (Y ω) x) P)
    (h_loc : ∫⁻ ω, (-(⨅ q ∈ U, (c (Y ω) q : EReal))).toENNReal ∂P < ⊤) :
    (∀ᵐ ω ∂P, ⨅ q ∈ U, (c (Y ω) q : EReal) ≠ ⊥) ∧
    (∀ ω, ⨅ q ∈ U, (c (Y ω) q : EReal) ≠ ⊤) ∧
    Integrable (fun ω ↦ (⨅ q ∈ U, (c (Y ω) q : EReal)).toReal) P := by
  let g : α → EReal := fun y ↦ ⨅ q ∈ U, (c y q : EReal)
  have hg_meas : Measurable g := h_norm.measurable_biInf_isOpen U hU
  have hg_ne_top : ∀ ω, g (Y ω) ≠ ⊤ := fun ω htop ↦ by
    have hle : g (Y ω) ≤ (c (Y ω) x : EReal) := iInf₂_le x hxU
    rw [htop] at hle
    exact (EReal.coe_lt_top _).not_ge hle
  have hneg_ae_ne_top : ∀ᵐ ω ∂P, (-(g (Y ω))).toENNReal ≠ ⊤ :=
    (ae_lt_top ((hg_meas.comp hY).neg.ereal_toENNReal) h_loc.ne).mono fun _ h ↦ h.ne
  have hg_ne_bot : ∀ᵐ ω ∂P, g (Y ω) ≠ ⊥ := by
    filter_upwards [hneg_ae_ne_top] with ω hω hbot
    apply hω
    simp [hbot]
  have hneg_int : Integrable (fun ω ↦ (-(g (Y ω))).toENNReal.toReal) P :=
    integrable_toReal_of_lintegral_ne_top
      ((hg_meas.comp hY).neg.ereal_toENNReal.aemeasurable) h_loc.ne
  have hdom : Integrable (fun ω ↦ (-(g (Y ω))).toENNReal.toReal + |c (Y ω) x|) P :=
    hneg_int.add h_int.abs
  have hg_int : Integrable (fun ω ↦ (g (Y ω)).toReal) P := by
    refine Integrable.mono' hdom ((hg_meas.comp hY).ereal_toReal.aestronglyMeasurable) ?_
    filter_upwards [hg_ne_bot] with ω hbot
    rw [Real.norm_eq_abs]
    have htop : g (Y ω) ≠ ⊤ := hg_ne_top ω
    have hle_x : (g (Y ω)).toReal ≤ c (Y ω) x := by
      have h1 : g (Y ω) ≤ (c (Y ω) x : EReal) := iInf₂_le x hxU
      simpa only [EReal.toReal_coe] using EReal.toReal_le_toReal h1 hbot (EReal.coe_ne_top _)
    have hneg_ge : -((-(g (Y ω))).toENNReal.toReal) ≤ (g (Y ω)).toReal := by
      rcases le_total 0 (g (Y ω)) with h0 | h0
      · have h0' : (0 : ℝ) ≤ (g (Y ω)).toReal := EReal.toReal_nonneg h0
        have hnn : 0 ≤ (-(g (Y ω))).toENNReal.toReal := ENNReal.toReal_nonneg
        linarith
      · have hneg0 : 0 ≤ -(g (Y ω)) := EReal.neg_nonneg.2 h0
        rw [EReal.toReal_toENNReal hneg0, EReal.toReal_neg_eq, neg_neg]
    have hnn : 0 ≤ (-(g (Y ω))).toENNReal.toReal := ENNReal.toReal_nonneg
    have habs : -|c (Y ω) x| ≤ c (Y ω) x ∧ c (Y ω) x ≤ |c (Y ω) x| :=
      ⟨neg_abs_le _, le_abs_self _⟩
    exact abs_le.2 ⟨by linarith, by linarith⟩
  exact ⟨hg_ne_bot, hg_ne_top, hg_int⟩

omit [MeasurableSpace Ω] [MeasurableSpace α] [PseudoMetricSpace Q] [SeparableSpace Q] in
/-- Lower bound for a finite sample average evaluated at `q ∈ U` by the average of the `.toReal`
infima over `U`, provided each infimum is not `⊥`. -/
private lemma avg_iInf_toReal_le_sampleAvg {Y : ℕ → Ω → α} {c : α → Q → ℝ} {U : Set Q}
    {ω : Ω} (h_not_bot : ∀ i, ⨅ q ∈ U, (c (Y i ω) q : EReal) ≠ ⊥)
    {q : Q} (hq : q ∈ U) (n : ℕ) :
    (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, (⨅ q' ∈ U, (c (Y i ω) q' : EReal)).toReal ≤
      (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, c (Y i ω) q := by
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_)
    (inv_nonneg.2 (Nat.cast_nonneg n))
  have hle : ⨅ q' ∈ U, (c (Y i ω) q' : EReal) ≤ (c (Y i ω) q : EReal) := iInf₂_le q hq
  simpa only [EReal.toReal_coe] using
    EReal.toReal_le_toReal hle (h_not_bot i) (EReal.coe_ne_top _)

/-- Almost sure limsup (recovery-sequence) property for sample averages of i.i.d. integrands: using
separability of the graph of `F q = ∫ ω', c (Y 0 ω') q ∂P`, countably many pointwise SLLNs yield
a single full-measure event on which every `x : Q` has a recovery sequence `u n → x` with
`limsup F_n(u n) ≤ F x`. -/
private lemma ae_exists_recovery_sampleAvg {Y : ℕ → Ω → α} {c : α → Q → ℝ}
    (h_indep : Pairwise fun i j ↦ IndepFun (Y i) (Y j) P)
    (h_ident : ∀ i, IdentDistrib (Y i) (Y 0) P P)
    (h_norm : IsNormalIntegrand c)
    (h_int : ∀ q : Q, Integrable (fun ω ↦ c (Y 0 ω) q) P) :
    ∀ᵐ ω ∂P, ∀ x : Q, ∃ u : ℕ → Q, Tendsto u atTop (𝓝 x) ∧
      limsup (fun n : ℕ ↦ (((n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, c (Y i ω) (u n)).toEReal))
        atTop ≤ ((∫ ω', c (Y 0 ω') x ∂P : ℝ) : EReal) := by
  let F : Q → ℝ := fun q ↦ ∫ ω', c (Y 0 ω') q ∂P
  let G : Set (Q × ℝ) := {p | p.2 = F p.1}
  have : SecondCountableTopology Q := UniformSpace.secondCountable_of_separable Q
  have : SeparableSpace G := inferInstance
  obtain ⟨D, hD_count, hD_dense⟩ := exists_countable_dense G
  let D_Q : Set Q := Prod.fst ∘ Subtype.val '' D
  have hDQ_count : D_Q.Countable := hD_count.image _
  have hslln : ∀ q ∈ D_Q, ∀ᵐ ω ∂P,
      Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, c (Y i ω) q) atTop (𝓝 (F q)) := by
    intro q _
    have hmeas_q : Measurable fun y ↦ c y q := h_norm.measurable_eval q
    have hlaw := strong_law_ae_real (μ := P) (fun i ω ↦ c (Y i ω) q) (h_int q)
      (fun i j hij ↦ (h_indep hij).comp hmeas_q hmeas_q)
      (fun i ↦ (h_ident i).comp hmeas_q)
    filter_upwards [hlaw] with ω hω
    simpa only [div_eq_inv_mul] using hω
  have h_all : ∀ᵐ ω ∂P, ∀ q ∈ D_Q,
      Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, c (Y i ω) q) atTop (𝓝 (F q)) :=
    (ae_ball_iff hDQ_count).2 hslln
  filter_upwards [h_all] with ω hω x
  have happrox : ∀ k : ℕ, ∃ q ∈ D_Q,
      dist q x < ((k + 1 : ℕ) : ℝ)⁻¹ ∧ F q < F x + ((k + 1 : ℕ) : ℝ)⁻¹ := by
    intro k
    have hpos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ)⁻¹ := inv_pos.2 (Nat.cast_pos.2 (Nat.succ_pos k))
    let W : Set (Q × ℝ) := Metric.ball x ((k + 1 : ℕ) : ℝ)⁻¹ ×ˢ Iio (F x + ((k + 1 : ℕ) : ℝ)⁻¹)
    have hW_open : IsOpen W := Metric.isOpen_ball.prod isOpen_Iio
    let xG : G := ⟨(x, F x), rfl⟩
    have hxW : xG ∈ ((Subtype.val : G → Q × ℝ) ⁻¹' W) :=
      ⟨Metric.mem_ball_self hpos, lt_add_of_pos_right (F x) hpos⟩
    obtain ⟨d, hdW, hdD⟩ := hD_dense.inter_open_nonempty _ (hW_open.preimage continuous_subtype_val)
      ⟨xG, hxW⟩
    refine ⟨d.1.1, ⟨d, hdD, rfl⟩, Metric.mem_ball.1 hdW.1, ?_⟩
    have hd_eq : d.1.2 = F d.1.1 := d.2
    rw [← hd_eq]
    exact hdW.2
  choose qseq hqseq_mem hqseq_dist hqseq_F using happrox
  have hev : ∀ k : ℕ, ∀ᶠ n : ℕ in atTop,
      (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, c (Y i ω) (qseq k) <
        F x + 2 * ((k + 1 : ℕ) : ℝ)⁻¹ := by
    intro k
    have hpos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ)⁻¹ := inv_pos.2 (Nat.cast_pos.2 (Nat.succ_pos k))
    have hlt : F (qseq k) < F x + 2 * ((k + 1 : ℕ) : ℝ)⁻¹ := by linarith [hqseq_F k]
    exact (hω (qseq k) (hqseq_mem k)).eventually (Iio_mem_nhds hlt)
  obtain ⟨κ, hκ_top, hκ_ev⟩ := TauCeti.exists_tendsto_atTop_of_forall_eventually hev
  let u : ℕ → Q := fun n ↦ qseq (κ n)
  refine ⟨u, ?_, ?_⟩
  · rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨K, hK⟩ := exists_nat_one_div_lt hε
    obtain ⟨N, hN⟩ := (hκ_top.eventually_ge_atTop K).exists_forall_of_atTop
    refine ⟨N, fun n hn ↦ ?_⟩
    have h1 : dist (u n) x < ((κ n + 1 : ℕ) : ℝ)⁻¹ := hqseq_dist (κ n)
    have h2 : ((κ n + 1 : ℕ) : ℝ)⁻¹ ≤ ((K + 1 : ℕ) : ℝ)⁻¹ := by
      refine inv_anti₀ (Nat.cast_pos.2 (Nat.succ_pos K)) ?_
      exact_mod_cast Nat.succ_le_succ (hN n hn)
    have h3 : ((K + 1 : ℕ) : ℝ)⁻¹ < ε := by
      simpa only [one_div, Nat.cast_add, Nat.cast_one] using hK
    exact h1.trans_le h2 |>.trans h3
  · refine le_of_forall_gt fun d hd ↦ ?_
    obtain ⟨r, hFr, hrd⟩ := EReal.lt_iff_exists_real_btwn.1 hd
    have hFr' : F x < r := EReal.coe_lt_coe_iff.1 hFr
    have hpos_eps : 0 < (r - F x) / 2 := by linarith
    obtain ⟨K, hK⟩ := exists_nat_one_div_lt hpos_eps
    refine (limsup_le_of_le (h := ?_)).trans_lt hrd
    filter_upwards [hκ_ev, hκ_top.eventually_ge_atTop K] with n hn hKn
    have h2 : ((κ n + 1 : ℕ) : ℝ)⁻¹ ≤ ((K + 1 : ℕ) : ℝ)⁻¹ := by
      refine inv_anti₀ (Nat.cast_pos.2 (Nat.succ_pos K)) ?_
      exact_mod_cast Nat.succ_le_succ hKn
    have h3 : ((K + 1 : ℕ) : ℝ)⁻¹ < (r - F x) / 2 := by
      simpa only [one_div, Nat.cast_add, Nat.cast_one] using hK
    exact EReal.coe_le_coe_iff.2 (by dsimp only [u]; linarith)

/-- Almost sure liminf property for sample averages of i.i.d. normal integrands: countable SLLN on
basic open neighborhoods with integrable negative-part infima plus dominated convergence gives a
single full-measure event on which `F x ≤ liminf F_n(u n)` along every `u n → x`. -/
private lemma ae_le_liminf_sampleAvg {Y : ℕ → Ω → α} {c : α → Q → ℝ}
    (hY : ∀ i, Measurable (Y i))
    (h_indep : Pairwise fun i j ↦ IndepFun (Y i) (Y j) P)
    (h_ident : ∀ i, IdentDistrib (Y i) (Y 0) P P)
    (h_norm : IsNormalIntegrand c)
    (h_int : ∀ q : Q, Integrable (fun ω ↦ c (Y 0 ω) q) P)
    (h_loc : HasLocalIntegrableInf P (Y 0) c) :
    ∀ᵐ ω ∂P, ∀ ⦃x : Q⦄ ⦃u : ℕ → Q⦄, Tendsto u atTop (𝓝 x) →
      ((∫ ω', c (Y 0 ω') x ∂P : ℝ) : EReal) ≤
        liminf (fun n : ℕ ↦ (((n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, c (Y i ω) (u n)).toEReal))
          atTop := by
  have : SecondCountableTopology Q := UniformSpace.secondCountable_of_separable Q
  obtain ⟨ℬ, hℬ_count, -, hℬ_basis⟩ := exists_countable_basis Q
  let 𝒰 : Set (Set Q) := {U ∈ ℬ | U.Nonempty ∧
    ∫⁻ ω, (-(⨅ q ∈ U, (c (Y 0 ω) q : EReal))).toENNReal ∂P < ⊤}
  have h𝒰_count : 𝒰.Countable := hℬ_count.mono fun U hU ↦ hU.1
  have h_one : ∀ U ∈ 𝒰, ∀ᵐ ω ∂P,
      (∀ i, ⨅ q ∈ U, (c (Y i ω) q : EReal) ≠ ⊥) ∧
      Tendsto
        (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, (⨅ q ∈ U, (c (Y i ω) q : EReal)).toReal)
        atTop (𝓝 (∫ ω', (⨅ q ∈ U, (c (Y 0 ω') q : EReal)).toReal ∂P)) := by
    intro U hU
    obtain ⟨hUℬ, ⟨x₀, hx₀U⟩, hUloc⟩ := hU
    have hUopen : IsOpen U := hℬ_basis.isOpen hUℬ
    obtain ⟨h_ne_bot0, -, h_g_int⟩ :=
      integrable_iInf_toReal_of_isOpen (hY 0) h_norm hUopen hx₀U (h_int x₀) hUloc
    let gE : α → EReal := fun y ↦ ⨅ q ∈ U, (c y q : EReal)
    have hgE_meas : Measurable gE := h_norm.measurable_biInf_isOpen U hUopen
    let gR : α → ℝ := fun y ↦ (gE y).toReal
    have hgR_meas : Measurable gR := hgE_meas.ereal_toReal
    have h_ne_bot_all : ∀ᵐ ω ∂P, ∀ i, gE (Y i ω) ≠ ⊥ := by
      refine ae_all_iff.2 fun i ↦ ?_
      have hidE : IdentDistrib (gE ∘ Y i) (gE ∘ Y 0) P P := (h_ident i).comp hgE_meas
      have hmeas_set : MeasurableSet {z : EReal | z ≠ ⊥} := (measurableSet_singleton ⊥).compl
      exact hidE.symm.ae_snd hmeas_set h_ne_bot0
    have hslln := strong_law_ae_real (μ := P) (fun i ω ↦ gR (Y i ω)) h_g_int
      (fun i j hij ↦ (h_indep hij).comp hgR_meas hgR_meas)
      (fun i ↦ (h_ident i).comp hgR_meas)
    filter_upwards [h_ne_bot_all, hslln] with ω hnb hlim
    exact ⟨hnb, by simpa only [div_eq_inv_mul] using hlim⟩
  have h_all : ∀ᵐ ω ∂P, ∀ U ∈ 𝒰,
      (∀ i, ⨅ q ∈ U, (c (Y i ω) q : EReal) ≠ ⊥) ∧
      Tendsto
        (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, (⨅ q ∈ U, (c (Y i ω) q : EReal)).toReal)
        atTop (𝓝 (∫ ω', (⨅ q ∈ U, (c (Y 0 ω') q : EReal)).toReal ∂P)) :=
    (ae_ball_iff h𝒰_count).2 h_one
  filter_upwards [h_all] with ω hω x u hu
  obtain ⟨V, hV_open, hxV, hV_loc⟩ := hasLocalIntegrableInf_def.1 h_loc x
  obtain ⟨hV_ne_bot, -, hV_int⟩ :=
    integrable_iInf_toReal_of_isOpen (hY 0) h_norm hV_open hxV (h_int x) hV_loc
  have hchoose : ∀ m : ℕ, ∃ U ∈ ℬ, x ∈ U ∧ U ⊆ Metric.ball x ((m + 1 : ℕ) : ℝ)⁻¹ ∩ V := by
    intro m
    have hpos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ)⁻¹ := inv_pos.2 (Nat.cast_pos.2 (Nat.succ_pos m))
    exact hℬ_basis.exists_subset_of_mem_open ⟨Metric.mem_ball_self hpos, hxV⟩
      (Metric.isOpen_ball.inter hV_open)
  choose Useq hUseq_B hUseq_x hUseq_sub using hchoose
  have hUseq_mem : ∀ m, Useq m ∈ 𝒰 := by
    intro m
    refine ⟨hUseq_B m, ⟨x, hUseq_x m⟩, ?_⟩
    refine lt_of_le_of_lt (lintegral_mono fun ω' ↦ ?_) hV_loc
    have hmono : ⨅ q ∈ V, (c (Y 0 ω') q : EReal) ≤ ⨅ q ∈ Useq m, (c (Y 0 ω') q : EReal) :=
      biInf_mono fun q hq ↦ (hUseq_sub m hq).2
    exact EReal.toENNReal_le_toENNReal (EReal.neg_le_neg_iff.2 hmono)
  have h_le_liminf : ∀ m : ℕ,
      ((∫ ω', (⨅ q ∈ Useq m, (c (Y 0 ω') q : EReal)).toReal ∂P : ℝ) : EReal) ≤
        liminf (fun n : ℕ ↦ (((n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, c (Y i ω) (u n)).toEReal))
          atTop := by
    intro m
    obtain ⟨hnb, hlim⟩ := hω (Useq m) (hUseq_mem m)
    have hlim_ereal :
        Tendsto (fun n : ℕ ↦ (((n : ℝ)⁻¹ *
          ∑ i ∈ Finset.range n, (⨅ q ∈ Useq m, (c (Y i ω) q : EReal)).toReal).toEReal))
          atTop
          (𝓝 ((∫ ω', (⨅ q ∈ Useq m, (c (Y 0 ω') q : EReal)).toReal ∂P : ℝ) : EReal)) :=
      (continuous_coe_real_ereal.tendsto _).comp hlim
    rw [← hlim_ereal.liminf_eq]
    refine liminf_le_liminf ?_
    have hev_u : ∀ᶠ n in atTop, u n ∈ Useq m :=
      hu.eventually ((hℬ_basis.isOpen (hUseq_B m)).mem_nhds (hUseq_x m))
    filter_upwards [hev_u] with n hn
    exact EReal.coe_le_coe_iff.2 (avg_iInf_toReal_le_sampleAvg hnb hn n)
  have h_dct :
      Tendsto (fun m ↦ ∫ ω', (⨅ q ∈ Useq m, (c (Y 0 ω') q : EReal)).toReal ∂P) atTop
        (𝓝 (∫ ω', c (Y 0 ω') x ∂P)) := by
    let bound : Ω → ℝ := fun ω' ↦ |(⨅ q ∈ V, (c (Y 0 ω') q : EReal)).toReal| + |c (Y 0 ω') x|
    refine tendsto_integral_of_dominated_convergence bound ?_ (hV_int.abs.add (h_int x).abs) ?_ ?_
    · intro m
      exact ((h_norm.measurable_biInf_isOpen (Useq m)
        (hℬ_basis.isOpen (hUseq_B m))).comp (hY 0)).ereal_toReal.aestronglyMeasurable
    · intro m
      filter_upwards [hV_ne_bot] with ω' hbotV
      rw [Real.norm_eq_abs]
      have h1 : ⨅ q ∈ V, (c (Y 0 ω') q : EReal) ≤ ⨅ q ∈ Useq m, (c (Y 0 ω') q : EReal) :=
        biInf_mono fun q hq ↦ (hUseq_sub m hq).2
      have h2 : ⨅ q ∈ Useq m, (c (Y 0 ω') q : EReal) ≤ (c (Y 0 ω') x : EReal) :=
        iInf₂_le x (hUseq_x m)
      have hbotU : ⨅ q ∈ Useq m, (c (Y 0 ω') q : EReal) ≠ ⊥ := fun hbot ↦ by
        rw [hbot] at h1
        exact hbotV (le_bot_iff.1 h1)
      have htopU : ⨅ q ∈ Useq m, (c (Y 0 ω') q : EReal) ≠ ⊤ := fun htop ↦ by
        rw [htop] at h2
        exact (EReal.coe_lt_top _).not_ge h2
      have hr1 : (⨅ q ∈ V, (c (Y 0 ω') q : EReal)).toReal ≤
          (⨅ q ∈ Useq m, (c (Y 0 ω') q : EReal)).toReal :=
        EReal.toReal_le_toReal h1 hbotV htopU
      have hr2 : (⨅ q ∈ Useq m, (c (Y 0 ω') q : EReal)).toReal ≤ c (Y 0 ω') x := by
        simpa only [EReal.toReal_coe] using
          EReal.toReal_le_toReal h2 hbotU (EReal.coe_ne_top _)
      have hV_abs := neg_abs_le (⨅ q ∈ V, (c (Y 0 ω') q : EReal)).toReal
      have hx_abs := le_abs_self (c (Y 0 ω') x)
      have hV_nn : 0 ≤ |(⨅ q ∈ V, (c (Y 0 ω') q : EReal)).toReal| := abs_nonneg _
      have hx_nn : 0 ≤ |c (Y 0 ω') x| := abs_nonneg _
      exact abs_le.2 ⟨by linarith, by linarith⟩
    · filter_upwards [hV_ne_bot] with ω' hbotV
      rw [tendsto_order]
      refine ⟨fun a ha ↦ ?_, fun b hb ↦ Filter.Eventually.of_forall fun m ↦ ?_⟩
      · have h_mid1 : a < (a + c (Y 0 ω') x) / 2 := by linarith
        have h_mid2 : (a + c (Y 0 ω') x) / 2 < c (Y 0 ω') x := by linarith
        obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1
          (h_norm.lowerSemicontinuous (Y 0 ω') x ((a + c (Y 0 ω') x) / 2) h_mid2)
        obtain ⟨M, hM⟩ := exists_nat_one_div_lt hδ
        filter_upwards [eventually_ge_atTop M] with m hm
        have h1 : ⨅ q ∈ V, (c (Y 0 ω') q : EReal) ≤ ⨅ q ∈ Useq m, (c (Y 0 ω') q : EReal) :=
          biInf_mono fun q hq ↦ (hUseq_sub m hq).2
        have h2 : ⨅ q ∈ Useq m, (c (Y 0 ω') q : EReal) ≤ (c (Y 0 ω') x : EReal) :=
          iInf₂_le x (hUseq_x m)
        have htopU : ⨅ q ∈ Useq m, (c (Y 0 ω') q : EReal) ≠ ⊤ := fun htop ↦ by
          rw [htop] at h2
          exact (EReal.coe_lt_top _).not_ge h2
        have h_inv_le : ((m + 1 : ℕ) : ℝ)⁻¹ < δ := by
          have hle : ((m + 1 : ℕ) : ℝ)⁻¹ ≤ ((M + 1 : ℕ) : ℝ)⁻¹ := by
            refine inv_anti₀ (Nat.cast_pos.2 (Nat.succ_pos M)) ?_
            exact_mod_cast Nat.succ_le_succ hm
          exact hle.trans_lt (by simpa only [one_div, Nat.cast_add, Nat.cast_one] using hM)
        have h_mid_le : (((a + c (Y 0 ω') x) / 2 : ℝ) : EReal) ≤
            ⨅ q ∈ Useq m, (c (Y 0 ω') q : EReal) := by
          refine le_iInf₂ fun q hq ↦ ?_
          have hq_dist : dist q x < δ :=
            (Metric.mem_ball.1 (hUseq_sub m hq).1).trans h_inv_le
          exact EReal.coe_le_coe_iff.2 (hball hq_dist).le
        have h_real_le : (a + c (Y 0 ω') x) / 2 ≤
            (⨅ q ∈ Useq m, (c (Y 0 ω') q : EReal)).toReal := by
          simpa only [EReal.toReal_coe] using
            EReal.toReal_le_toReal h_mid_le (EReal.coe_ne_bot _) htopU
        exact h_mid1.trans_le h_real_le
      · have h1 : ⨅ q ∈ V, (c (Y 0 ω') q : EReal) ≤ ⨅ q ∈ Useq m, (c (Y 0 ω') q : EReal) :=
          biInf_mono fun q hq ↦ (hUseq_sub m hq).2
        have h2 : ⨅ q ∈ Useq m, (c (Y 0 ω') q : EReal) ≤ (c (Y 0 ω') x : EReal) :=
          iInf₂_le x (hUseq_x m)
        have hbotU : ⨅ q ∈ Useq m, (c (Y 0 ω') q : EReal) ≠ ⊥ := fun hbot ↦ by
          rw [hbot] at h1
          exact hbotV (le_bot_iff.1 h1)
        have hr2 : (⨅ q ∈ Useq m, (c (Y 0 ω') q : EReal)).toReal ≤ c (Y 0 ω') x := by
          simpa only [EReal.toReal_coe] using
            EReal.toReal_le_toReal h2 hbotU (EReal.coe_ne_top _)
        exact hr2.trans_lt hb
  have h_dct_ereal :
      Tendsto (fun m ↦ ((∫ ω', (⨅ q ∈ Useq m, (c (Y 0 ω') q : EReal)).toReal ∂P : ℝ) : EReal))
        atTop (𝓝 ((∫ ω', c (Y 0 ω') x ∂P : ℝ) : EReal)) :=
    (continuous_coe_real_ereal.tendsto _).comp h_dct
  exact le_of_tendsto h_dct_ereal (Filter.Eventually.of_forall h_le_liminf)

end StrongLawHelpers

section StrongLawMain

variable {Ω α Q : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  [MeasurableSpace α] [PseudoMetricSpace Q] [SeparableSpace Q]

/-- **Korf–Wets / Artstein–Wets strong law of large numbers in $\Gamma$-convergence**: for pairwise
independent identically distributed measurable random variables `Y : ℕ → Ω → α` and a real-valued
normal integrand `c : α → Q → ℝ` on a separable pseudometric space `Q` satisfying pointwise
integrability and local lower integrability of open-set infima, the empirical averages
`n⁻¹ * ∑ i ∈ Finset.range n, c (Y i ω) q` almost surely $\Gamma$-converge to
`q ↦ ∫ ω', c (Y 0 ω') q ∂P`. No explicit `[IsProbabilityMeasure P]` hypothesis is required since
the underlying real strong law handles both non-degenerate pairwise-independent measures
(automatically probability measures) and constant-zero observables on arbitrary measures. -/
theorem tendstoGamma_sampleAvg_ae {Y : ℕ → Ω → α} {c : α → Q → ℝ}
    (hY : ∀ i, Measurable (Y i))
    (h_indep : Pairwise fun i j ↦ IndepFun (Y i) (Y j) P)
    (h_ident : ∀ i, IdentDistrib (Y i) (Y 0) P P)
    (h_norm : IsNormalIntegrand c)
    (h_int : ∀ q : Q, Integrable (fun ω ↦ c (Y 0 ω) q) P)
    (h_loc : HasLocalIntegrableInf P (Y 0) c) :
    ∀ᵐ ω ∂P, TauCeti.TendstoGamma
      (fun n q ↦ (((n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, c (Y i ω) q).toEReal))
      (fun q ↦ ((∫ ω', c (Y 0 ω') q ∂P : ℝ) : EReal)) := by
  have h_liminf := ae_le_liminf_sampleAvg hY h_indep h_ident h_norm h_int h_loc
  have h_limsup := ae_exists_recovery_sampleAvg h_indep h_ident h_norm h_int
  filter_upwards [h_liminf, h_limsup] with ω h1 h2
  exact ⟨h1, h2⟩

/-- Positive-denominator (`n + 1`) formulation of the Korf–Wets / Artstein–Wets strong law of large
numbers in $\Gamma$-convergence, obtained by shifting the sample-average sequence along `n ↦ n + 1`.
-/
theorem tendstoGamma_sampleAvg_succ_ae {Y : ℕ → Ω → α} {c : α → Q → ℝ}
    (hY : ∀ i, Measurable (Y i))
    (h_indep : Pairwise fun i j ↦ IndepFun (Y i) (Y j) P)
    (h_ident : ∀ i, IdentDistrib (Y i) (Y 0) P P)
    (h_norm : IsNormalIntegrand c)
    (h_int : ∀ q : Q, Integrable (fun ω ↦ c (Y 0 ω) q) P)
    (h_loc : HasLocalIntegrableInf P (Y 0) c) :
    ∀ᵐ ω ∂P, TauCeti.TendstoGamma
      (fun n q ↦ ((((n + 1 : ℕ) : ℝ)⁻¹ * ∑ i ∈ Finset.range (n + 1), c (Y i ω) q).toEReal))
      (fun q ↦ ((∫ ω', c (Y 0 ω') q ∂P : ℝ) : EReal)) := by
  filter_upwards [tendstoGamma_sampleAvg_ae hY h_indep h_ident h_norm h_int h_loc] with ω hω
  exact hω.comp (tendsto_add_atTop_nat 1)

/-- Specialization of `PaperLib.ProbabilityTheory.tendstoGamma_sampleAvg_succ_ae` assuming global
lower integrability of the infimum over the whole space `Q`. -/
theorem tendstoGamma_sampleAvg_succ_ae_of_global {Y : ℕ → Ω → α} {c : α → Q → ℝ}
    (hY : ∀ i, Measurable (Y i))
    (h_indep : Pairwise fun i j ↦ IndepFun (Y i) (Y j) P)
    (h_ident : ∀ i, IdentDistrib (Y i) (Y 0) P P)
    (h_norm : IsNormalIntegrand c)
    (h_int : ∀ q : Q, Integrable (fun ω ↦ c (Y 0 ω) q) P)
    (h_glob : ∫⁻ ω, (-(⨅ q : Q, (c (Y 0 ω) q : EReal))).toENNReal ∂P < ⊤) :
    ∀ᵐ ω ∂P, TauCeti.TendstoGamma
      (fun n q ↦ ((((n + 1 : ℕ) : ℝ)⁻¹ * ∑ i ∈ Finset.range (n + 1), c (Y i ω) q).toEReal))
      (fun q ↦ ((∫ ω', c (Y 0 ω') q ∂P : ℝ) : EReal)) :=
  tendstoGamma_sampleAvg_succ_ae hY h_indep h_ident h_norm h_int
    (HasLocalIntegrableInf.of_global h_glob)

end StrongLawMain

end PaperLib.ProbabilityTheory
