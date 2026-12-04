module

public import PaperLib.Probability.CentralLimitTheorem.StableSlutsky
public import PaperLib.Probability.CentralLimitTheorem.TailSumMartingale

import Mathlib.Analysis.PSeries
import Mathlib.Probability.BorelCantelli
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Martingale.Convergence
import TauCeti.MeasureTheory.Integral.Bind
import TauCeti.Probability.Distributions.Rademacher.Basic

/-!
# $\mathcal{F}_\infty$-Stable and $\mathcal{F}_\infty$-Mixing Tail-Sum Martingale CLTs

Unlike row-wise triangular arrays converging to a deterministic variance, tail sums
`T_tail N = ∑' j, X (N + j)` of an `L²`-bounded martingale typically converge to a **random**
asymptotic variance `v : Ω → ℝ` measurable with respect to `⨆ n, ℱ n`. Establishing asymptotic
normality after random self-normalization therefore requires $\mathcal{F}_\infty$-stable convergence
(Häusler–Luschgy 2015, Exercise 6.7; Heyde 1977) followed by random-scale Slutsky division.

This module proves:
1. **$\mathcal{F}_\infty$-stable tail-sum martingale CLT** (`app:th:tailsum_CLT`):
   `ProbabilityTheory.IsTailSumMartingaleDiffSeq.tendstoStablyKernel_of_condLindeberg` and its
   `limitProcess` specialization
   `ProbabilityTheory.IsTailSumMartingaleDiffSeq.tendstoStablyKernel_limitProcess_of_condLindeberg`,
   combining Lévy upward `L¹` indicator approximation of `⨆ n, ℱ n` events, conditional probability
   preservation of shifted martingale differences after finite conditioning time `m`, and the
   McLeish–Brown compensated exponential telescoping bound.
2. **$\mathcal{F}_\infty$-stable and self-normalized $\mathcal{F}_\infty$-mixing tail-sum CLT**
   (`app:th:tailsum_CLT_final`):
   `ProbabilityTheory.IsTailSumMartingaleDiffSeq.tendstoStablyKernel_and_mixing_of_uncondLindeberg`
   and `ProbabilityTheory.IsTailSumMartingaleDiffSeq.tendstoMixing_limitProcess_of_uncondLindeberg`,
   combining `IsUncondLindebergTail.isCondLindebergTail` and
   `ProbabilityTheory.div_gaussianReal_std_mixing`.
3. **Non-vacuity witness**: `ProbabilityTheory.exists_tailSumMartingaleDiffSeq_rademacher_witness`,
   realizing a harmonic-step independent Rademacher tail-sum martingale on `(ℕ → ℝ)`.

## Main declarations

* `ProbabilityTheory.IsTailSumMartingaleDiffSeq.tendstoStablyKernel_of_condLindeberg`,
  `ProbabilityTheory.IsTailSumMartingaleDiffSeq.tendstoStablyKernel_limitProcess_of_condLindeberg`:
  $\mathcal{F}_\infty$-stable tail-sum martingale CLT under `IsCondLindebergTail`.
* `ProbabilityTheory.IsTailSumMartingaleDiffSeq.tendstoStablyKernel_and_mixing_of_uncondLindeberg`,
  `ProbabilityTheory.IsTailSumMartingaleDiffSeq.tendstoMixing_limitProcess_of_uncondLindeberg`:
  $\mathcal{F}_\infty$-stable and self-normalized $\mathcal{F}_\infty$-mixing tail-sum martingale
  CLTs under `IsUncondLindebergTail`.
* `ProbabilityTheory.exists_tailSumMartingaleDiffSeq_rademacher_witness`: `[Nontrivial]` Rademacher
  harmonic-step tail-sum martingale witness on `(ℕ → ℝ)`.
-/

public section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

/-! ### 1. Conditional Filtration Approximation and Compensated Exponential Helpers -/

section TailSumStableHelpers

variable {Ω : Type*} {m₀ : MeasurableSpace Ω}

private lemma exists_filtration_approx_symmDiff {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ m₀} {F : Set Ω} (hF : MeasurableSet[⨆ n, ℱ n] F) {ε : ℝ} (hε : 0 < ε) :
    ∃ m : ℕ, ∃ D : Set Ω, MeasurableSet[ℱ m] D ∧ P.real (symmDiff F D) ≤ ε := by
  let g : Ω → ℝ := F.indicator (fun _ ↦ 1)
  have hg_sm : StronglyMeasurable[⨆ n, ℱ n] g :=
    (@stronglyMeasurable_const Ω ℝ (⨆ n, ℱ n) _ _).indicator hF
  have hg_int : Integrable g P :=
    (integrable_const (1 : ℝ)).indicator (iSup_le ℱ.le F hF)
  have hce : P[g | ⨆ n, ℱ n] = g :=
    condExp_of_stronglyMeasurable (iSup_le ℱ.le) hg_sm hg_int
  have ht : Tendsto (fun m ↦ ∫ ω, |P[g | ℱ m] ω - g ω| ∂P) atTop (𝓝 0) := by
    have h0 := tendsto_eLpNorm_condExp (μ := P) (ℱ := ℱ) g
    have heq (m : ℕ) : eLpNorm (P[g | ℱ m] - P[g | ⨆ n, ℱ n]) 1 P =
        ENNReal.ofReal (∫ ω, |P[g | ℱ m] ω - g ω| ∂P) := by
      have hint_diff : Integrable (P[g | ℱ m] - g) P := integrable_condExp.sub hg_int
      rw [hce, eLpNorm_one_eq_lintegral_eNorm hint_diff.aestronglyMeasurable,
        ← ofReal_integral_norm_eq_lintegral_eNorm hint_diff]
      congr 1
    simp_rw [heq] at h0
    refine ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h0).congr fun m ↦ ?_
    exact ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ abs_nonneg _)
  obtain ⟨m, hm⟩ := ((tendsto_order.mp ht).2 (ε / 2) (half_pos hε)).exists
  let D : Set Ω := {ω | 1 / 2 ≤ P[g | ℱ m] ω}
  have hDm : MeasurableSet[ℱ m] D :=
    (stronglyMeasurable_condExp : StronglyMeasurable[ℱ m] (P[g | ℱ m])).measurable
      measurableSet_Ici
  refine ⟨m, D, hDm, ?_⟩
  have hS_int : Integrable (fun ω ↦ |P[g | ℱ m] ω - g ω|) P :=
    (integrable_condExp.sub hg_int).abs
  have hsym_m : NullMeasurableSet (symmDiff F D) P :=
    ((iSup_le ℱ.le F hF).symmDiff (ℱ.le m D hDm)).nullMeasurableSet
  have hmark : (1 / 2 : ℝ) * P.real (symmDiff F D) ≤ ∫ ω, |P[g | ℱ m] ω - g ω| ∂P := by
    calc (1 / 2 : ℝ) * P.real (symmDiff F D) = ∫ _ in symmDiff F D, (1 / 2 : ℝ) ∂P := by
          rw [setIntegral_const, smul_eq_mul, mul_comm]
      _ ≤ ∫ ω in symmDiff F D, |P[g | ℱ m] ω - g ω| ∂P := by
          refine setIntegral_mono_on₀ (integrable_const _) hS_int.integrableOn hsym_m fun ω hω ↦ ?_
          rcases hω with ⟨hFω, hDn⟩ | ⟨hDω, hFn⟩
          · have h1 : P[g | ℱ m] ω < 1 / 2 := not_le.mp (by simpa [D] using hDn)
            have h2 : g ω = 1 := Set.indicator_of_mem hFω _
            rw [h2, abs_sub_comm, abs_of_nonneg (by linarith)]
            linarith
          · have h1 : 1 / 2 ≤ P[g | ℱ m] ω := by simpa [D] using hDω
            have h2 : g ω = 0 := Set.indicator_of_notMem hFn _
            rw [h2, sub_zero, abs_of_nonneg (by linarith)]
            exact h1
      _ ≤ ∫ ω, |P[g | ℱ m] ω - g ω| ∂P :=
          setIntegral_le_integral hS_int (.of_forall fun _ ↦ abs_nonneg _)
  linarith [hm.le]

private lemma condExp_cond_ae_eq {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ m₀} (i : ℕ) {D : Set Ω} (hDm : MeasurableSet[ℱ i] D)
    (hDP : P D ≠ 0) {Y : Ω → ℝ} (hY : Integrable Y P) :
    (P[|D])[Y | ℱ i] =ᵐ[P[|D]] P[Y | ℱ i] := by
  let _ : IsProbabilityMeasure (P[|D]) := cond_isProbabilityMeasure hDP
  have hY_cond : Integrable Y (P[|D]) := by
    unfold ProbabilityTheory.cond
    exact hY.integrableOn.smul_measure (ENNReal.inv_ne_top.mpr hDP)
  have hPY_cond : Integrable (P[Y | ℱ i]) (P[|D]) := by
    unfold ProbabilityTheory.cond
    exact (integrable_condExp : Integrable (P[Y | ℱ i]) P).integrableOn.smul_measure
      (ENNReal.inv_ne_top.mpr hDP)
  have hPY_sm : StronglyMeasurable[ℱ i] (P[Y | ℱ i]) := stronglyMeasurable_condExp
  refine (ae_eq_condExp_of_forall_setIntegral_eq (ℱ.le i) hY_cond
    (fun s _ _ ↦ hPY_cond.integrableOn) (fun s hs _ ↦ ?_)
    hPY_sm.aestronglyMeasurable).symm
  have hsd : MeasurableSet[ℱ i] (s ∩ D) := hs.inter hDm
  have h_eq (f : Ω → ℝ) : ∫ ω in s, f ω ∂P[|D] = (P.real D)⁻¹ * ∫ ω in s ∩ D, f ω ∂P := by
    unfold ProbabilityTheory.cond
    rw [Measure.restrict_smul, integral_smul_measure, Measure.restrict_restrict (ℱ.le i s hs),
      ENNReal.toReal_inv, ← Measure.real_def, smul_eq_mul]
  rw [h_eq (P[Y | ℱ i]), h_eq Y, setIntegral_condExp (ℱ.le i) hY hsd]

private lemma abs_exp_neg_sub_exp_neg_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    |Real.exp (-a) - Real.exp (-b)| ≤ |a - b| := by
  wlog hab : a ≤ b generalizing a b
  · rw [abs_sub_comm (Real.exp (-a)), abs_sub_comm a b]
    exact this hb ha (le_of_not_ge hab)
  have h1 : Real.exp (-b) ≤ Real.exp (-a) := Real.exp_le_exp.mpr (by linarith)
  rw [abs_of_nonneg (sub_nonneg.mpr h1), abs_of_nonpos (sub_nonpos.mpr hab), neg_sub]
  have h2 : 1 - (b - a) ≤ Real.exp (-(b - a)) := by linarith [Real.add_one_le_exp (-(b - a))]
  have h3 : Real.exp (-a) - Real.exp (-b) = Real.exp (-a) * (1 - Real.exp (-(b - a))) := by
    rw [mul_sub, mul_one, ← Real.exp_add]
    congr 2; ring
  have h4 : Real.exp (-a) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have h5 : 0 ≤ 1 - Real.exp (-(b - a)) := by
    have : Real.exp (-(b - a)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    linarith
  nlinarith [Real.exp_pos (-a)]

private lemma abs_one_sub_exp_le {x B : ℝ} (hx : x ≤ B) (hB : 0 ≤ B) :
    |1 - Real.exp x| ≤ Real.exp B * |x| := by
  rcases le_total x 0 with hx0 | hx0
  · have h1 : Real.exp (-0) = 1 := by simp
    have h2 := abs_exp_neg_sub_exp_neg_le (a := 0) (b := -x) le_rfl (by linarith)
    rw [h1, neg_neg, zero_sub, abs_neg, abs_neg] at h2
    exact h2.trans (le_mul_of_one_le_left (abs_nonneg x) (Real.one_le_exp hB))
  · have he1 : 1 ≤ Real.exp x := Real.one_le_exp hx0
    have hmv : Real.exp (-x) ≥ 1 - x := by linarith [Real.add_one_le_exp (-x)]
    have hprod : Real.exp x * (1 - Real.exp (-x)) = Real.exp x - 1 := by
      rw [mul_sub, mul_one, ← Real.exp_add, add_neg_cancel, Real.exp_zero]
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr he1), abs_of_nonneg hx0, ← hprod]
    calc Real.exp x * (1 - Real.exp (-x))
        ≤ Real.exp x * x := mul_le_mul_of_nonneg_left (by linarith) (Real.exp_nonneg x)
      _ ≤ Real.exp B * x := mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hx) hx0

private lemma norm_exp_mul_I_sub_le (x y : ℝ) :
    ‖Complex.exp ((x : ℂ) * Complex.I) - Complex.exp ((y : ℂ) * Complex.I)‖ ≤ |x - y| := by
  have hfac : Complex.exp ((x : ℂ) * Complex.I) - Complex.exp ((y : ℂ) * Complex.I) =
      Complex.exp ((y : ℂ) * Complex.I) *
        (Complex.exp (Complex.I * ((x - y : ℝ) : ℂ)) - 1) := by
    rw [mul_sub, mul_one, ← Complex.exp_add]
    exact congrArg (fun z ↦ Complex.exp z - Complex.exp ((y : ℂ) * Complex.I)) (by push_cast; ring)
  rw [hfac, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  simpa only [Real.norm_eq_abs] using Real.norm_exp_I_mul_ofReal_sub_one_le (x := x - y)

private lemma norm_setIntegral_symmDiff_le {P : Measure Ω} [IsProbabilityMeasure P]
    {A B : Set Ω} (hA : MeasurableSet A) (hB : MeasurableSet B)
    {f : Ω → ℂ} {C : ℝ} (hf_aem : AEStronglyMeasurable f P)
    (hf_bdd : ∀ ω, ‖f ω‖ ≤ C) :
    ‖(∫ ω in A, f ω ∂P) - ∫ ω in B, f ω ∂P‖ ≤ C * P.real (symmDiff A B) := by
  have _ : Nonempty Ω := nonempty_of_isProbabilityMeasure P
  have hf_int : Integrable f P := Integrable.of_bound hf_aem C (.of_forall hf_bdd)
  have hA_eq : ∫ ω in A, f ω ∂P = (∫ ω in A ∩ B, f ω ∂P) + ∫ ω in A \ B, f ω ∂P := by
    rw [← setIntegral_union (disjoint_sdiff_self_right.mono_left Set.inter_subset_right)
      (hA.diff hB) hf_int.integrableOn hf_int.integrableOn, Set.inter_union_sdiff]
  have hB_eq : ∫ ω in B, f ω ∂P = (∫ ω in A ∩ B, f ω ∂P) + ∫ ω in B \ A, f ω ∂P := by
    rw [← setIntegral_union (disjoint_sdiff_self_right.mono_left Set.inter_subset_left)
      (hB.diff hA) hf_int.integrableOn hf_int.integrableOn, Set.inter_comm A B,
      Set.inter_union_sdiff]
  have hdiff : (∫ ω in A, f ω ∂P) - ∫ ω in B, f ω ∂P =
      (∫ ω in A \ B, f ω ∂P) - ∫ ω in B \ A, f ω ∂P := by rw [hA_eq, hB_eq]; ring
  rw [hdiff]
  have hb1 : ‖∫ ω in A \ B, f ω ∂P‖ ≤ C * P.real (A \ B) :=
    norm_setIntegral_le_of_norm_le_const (measure_lt_top P _) fun ω _ ↦ hf_bdd ω
  have hb2 : ‖∫ ω in B \ A, f ω ∂P‖ ≤ C * P.real (B \ A) :=
    norm_setIntegral_le_of_norm_le_const (measure_lt_top P _) fun ω _ ↦ hf_bdd ω
  have hsym : P.real (symmDiff A B) = P.real (A \ B) + P.real (B \ A) := by
    change P.real ((A \ B) ∪ (B \ A)) = _
    exact measureReal_union disjoint_sdiff_sdiff (hB.diff hA)
  calc ‖(∫ ω in A \ B, f ω ∂P) - ∫ ω in B \ A, f ω ∂P‖
      ≤ ‖∫ ω in A \ B, f ω ∂P‖ + ‖∫ ω in B \ A, f ω ∂P‖ := norm_sub_le _ _
    _ ≤ C * P.real (A \ B) + C * P.real (B \ A) := add_le_add hb1 hb2
    _ = C * P.real (symmDiff A B) := by rw [← mul_add, ← hsym]

/-- On any `ℱ m`-measurable event `D`, for all `N ≥ m`, a bounded predictable-stopped martingale
array `ξ_t` on `tailShiftFiltration ℱ` remains a martingale difference array under `P[|D]`, so
`∫ ω in D, (mcleishCompExp ξ_t v_t N (k N) u ω - 1) ∂P → 0` as `N → ∞`. -/
private lemma tendsto_setIntegral_mcleishCompExp_sub_one_zero {P : Measure Ω}
    [IsProbabilityMeasure P] {ℱ : Filtration ℕ m₀} {k : ℕ → ℕ} {M : ℕ → ℝ}
    {ξ_t v_t : ℕ → ℕ → Ω → ℝ} {K : ℝ} (_ : 0 < K)
    (hM_nn : ∀ N, 0 ≤ M N) (hM_lim : Tendsto M atTop (𝓝 0))
    (hξt_mda : IsMartingaleDiffArray ξ_t (tailShiftFiltration ℱ) k (fun _ ↦ P))
    (hvt_sm : ∀ N j, StronglyMeasurable[ℱ (N + j)] (v_t N j))
    (hvt_ae : ∀ N, ∀ j < k N, v_t N j =ᵐ[P] P[fun ω' ↦ ξ_t N j ω' ^ 2 | ℱ (N + j)])
    (hξt_bdd : ∀ N, ∀ j < k N, ∀ᵐ ω ∂P, |ξ_t N j ω| ≤ M N)
    (hVt_bounds : ∀ N ω, 0 ≤ ∑ j ∈ Finset.range (k N), v_t N j ω ∧
      ∑ j ∈ Finset.range (k N), v_t N j ω ≤ K + 2)
    {m : ℕ} {D : Set Ω} (hDm : MeasurableSet[ℱ m] D) (u : ℝ) :
    Tendsto (fun N ↦ ∫ ω in D, (mcleishCompExp ξ_t v_t N (k N) u ω - 1) ∂P) atTop (𝓝 0) := by
  by_cases hDP : P D = 0
  · refine tendsto_const_nhds.congr fun N ↦ ?_
    rw [setIntegral_measure_zero _ hDP]
  · let _ : IsProbabilityMeasure (P[|D]) := cond_isProbabilityMeasure hDP
    have h_ident : ∀ N ≥ m,
        ‖∫ ω in D, (mcleishCompExp ξ_t v_t N (k N) u ω - 1) ∂P‖ =
          P.real D * ‖(∫ ω, mcleishCompExp ξ_t v_t N (k N) u ω ∂P[|D]) - 1‖ := by
      intro N _
      have hZ_sm : StronglyMeasurable (mcleishCompExp ξ_t v_t N (k N) u) := by
        have h1 : StronglyMeasurable (fun ω ↦ ∑ j ∈ Finset.range (k N), ξ_t N j ω) :=
          Finset.stronglyMeasurable_fun_sum _ fun j hj ↦
            (hξt_mda.stronglyMeasurable N (Finset.mem_range.mp hj)).mono
              ((tailShiftFiltration ℱ N).le (j + 1))
        have h2 : StronglyMeasurable (fun ω ↦ ∑ j ∈ Finset.range (k N), v_t N j ω) :=
          Finset.stronglyMeasurable_fun_sum _ fun j _ ↦ (hvt_sm N j).mono (ℱ.le (N + j))
        have hc : Continuous (fun p : ℝ × ℝ ↦
            Complex.exp (Complex.I * u * (p.1 : ℂ) + (u : ℂ) ^ 2 / 2 * (p.2 : ℂ))) := by fun_prop
        have heq_fn : mcleishCompExp ξ_t v_t N (k N) u = fun ω ↦
            Complex.exp (Complex.I * u * ((∑ j ∈ Finset.range (k N), ξ_t N j ω : ℝ) : ℂ) +
              (u : ℂ) ^ 2 / 2 * ((∑ j ∈ Finset.range (k N), v_t N j ω : ℝ) : ℂ)) := by
          ext ω; rw [mcleishCompExp_def]
        rw [heq_fn]
        exact hc.comp_stronglyMeasurable (h1.prodMk h2)
      have hZ_bdd : ∀ ω, ‖mcleishCompExp ξ_t v_t N (k N) u ω‖ ≤
          Real.exp (u ^ 2 * (K + 2) / 2) := fun ω ↦ by
        have heq : mcleishCompExp ξ_t v_t N (k N) u ω =
            Complex.exp (Complex.I * ((u * ∑ j ∈ Finset.range (k N), ξ_t N j ω : ℝ) : ℂ) +
              ((u ^ 2 / 2 * ∑ j ∈ Finset.range (k N), v_t N j ω : ℝ) : ℂ)) := by
          rw [mcleishCompExp_def]
          exact congrArg Complex.exp (by push_cast; ring)
        rw [heq, Complex.norm_exp]
        simp only [Complex.add_re, Complex.I_mul_re, Complex.ofReal_im, neg_zero, zero_add,
          Complex.ofReal_re, Real.exp_le_exp]
        nlinarith [sq_nonneg u, (hVt_bounds N ω).2]
      have hZ_int_D : Integrable (mcleishCompExp ξ_t v_t N (k N) u) (P[|D]) :=
        Integrable.of_bound hZ_sm.aestronglyMeasurable _ (.of_forall hZ_bdd)
      have h1 : (∫ ω, mcleishCompExp ξ_t v_t N (k N) u ω ∂P[|D]) - 1 =
          ∫ ω, (mcleishCompExp ξ_t v_t N (k N) u ω - 1) ∂P[|D] := by
        rw [integral_sub hZ_int_D (integrable_const (1 : ℂ)), integral_const]; simp
      have h2 : ∫ ω, (mcleishCompExp ξ_t v_t N (k N) u ω - 1) ∂P[|D] =
          (((P.real D)⁻¹ : ℝ) : ℂ) * ∫ ω in D, (mcleishCompExp ξ_t v_t N (k N) u ω - 1) ∂P := by
        unfold ProbabilityTheory.cond
        rw [integral_smul_measure, ENNReal.toReal_inv, ← Measure.real_def, Complex.real_smul]
      have hPD_pos : 0 < P.real D :=
        ENNReal.toReal_pos hDP (measure_ne_top P D)
      rw [h1, h2, norm_mul, Complex.norm_of_nonneg (inv_nonneg.mpr hPD_pos.le),
        ← mul_assoc, mul_inv_cancel₀ hPD_pos.ne', one_mul]
    let ξ_sh : ℕ → ℕ → Ω → ℝ := fun n j ↦ ξ_t (m + n) j
    let v_sh : ℕ → ℕ → Ω → ℝ := fun n j ↦ v_t (m + n) j
    let k_sh : ℕ → ℕ := fun n ↦ k (m + n)
    let ℱ_m : ℕ → Filtration ℕ m₀ := fun n ↦ tailShiftFiltration ℱ (m + n)
    have hDm_mn (n j : ℕ) : MeasurableSet[ℱ_m n j] D := by
      change MeasurableSet[tailShiftFiltration ℱ (m + n) j] D
      rw [tailShiftFiltration_apply]
      exact ℱ.mono (by omega) D hDm
    have hmda_D : IsMartingaleDiffArray ξ_sh ℱ_m k_sh (fun _ ↦ P[|D]) :=
      isMartingaleDiffArray_iff.mpr fun n j hj ↦ by
        have hmem_P : MemLp (ξ_t (m + n) j) 2 P := hξt_mda.memLp (m + n) hj
        have hmem_D : MemLp (ξ_sh n j) 2 (P[|D]) := by
          refine (memLp_two_iff_integrable_sq
            ((hξt_mda.stronglyMeasurable (m + n) hj).mono
              ((ℱ_m n).le (j + 1))).aestronglyMeasurable).mpr ?_
          unfold ProbabilityTheory.cond
          exact hmem_P.integrable_sq.integrableOn.smul_measure (ENNReal.inv_ne_top.mpr hDP)
        have hint_P : Integrable (ξ_t (m + n) j) P := hξt_mda.integrable (m + n) hj
        have hint_D : Integrable (ξ_sh n j) (P[|D]) := hmem_D.integrable one_le_two
        refine ⟨hξt_mda.stronglyMeasurable (m + n) hj, hmem_D, hint_D, ?_⟩
        exact (condExp_cond_ae_eq (ℱ := ℱ_m n) j (hDm_mn n j) hDP hint_P).trans
          (cond_absolutelyContinuous.ae_le (hξt_mda.condExp_ae_eq_zero (m + n) hj))
    have huM_lim : Tendsto (fun N ↦ |u| * M N) atTop (𝓝 0) := by
      simpa only [mul_zero] using hM_lim.const_mul |u|
    have h_ev_uM : ∀ᶠ N in atTop, |u| * M N ≤ 1 :=
      huM_lim.eventually (ge_mem_nhds zero_lt_one)
    have h_upper_lim : Tendsto (fun N ↦ P.real D *
        (2 * Real.exp (u ^ 2 * (K + 2) / 2) * (K + 2) * |u| ^ 3 * M N)) atTop (𝓝 0) := by
      have hc : Tendsto (fun N ↦ (P.real D *
          (2 * Real.exp (u ^ 2 * (K + 2) / 2) * (K + 2) * |u| ^ 3)) * M N) atTop (𝓝 0) := by
        simpa only [mul_zero] using hM_lim.const_mul _
      exact hc.congr fun N ↦ by ring
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero' (.of_forall fun _ ↦ norm_nonneg _) ?_ h_upper_lim
    filter_upwards [eventually_ge_atTop m, h_ev_uM] with N hNm huMN
    rw [h_ident N hNm]
    refine mul_le_mul_of_nonneg_left ?_ measureReal_nonneg
    let n : ℕ := N - m
    have hmn : m + n = N := Nat.add_sub_of_le hNm
    have hvt_sm_m : ∀ j < k_sh n, StronglyMeasurable[ℱ_m n j] (v_sh n j) := fun j _ ↦ by
      dsimp only [ℱ_m, v_sh]; rw [tailShiftFiltration_apply]
      exact hvt_sm (m + n) j
    have hv_ae_D : ∀ j < k_sh n,
        v_sh n j =ᵐ[P[|D]] (P[|D])[fun ω' ↦ ξ_sh n j ω' ^ 2 | ℱ_m n j] := fun j hj ↦ by
      have hsq_int : Integrable (fun ω' ↦ ξ_sh n j ω' ^ 2) P :=
        (hξt_mda.memLp (m + n) hj).integrable_sq
      have hvt_eq : P[fun ω' ↦ ξ_sh n j ω' ^ 2 | ℱ (m + n + j)] =
          P[fun ω' ↦ ξ_sh n j ω' ^ 2 | ℱ_m n j] := by
        change P[fun ω' ↦ ξ_sh n j ω' ^ 2 | ℱ (m + n + j)] =
          P[fun ω' ↦ ξ_sh n j ω' ^ 2 | tailShiftFiltration ℱ (m + n) j]
        rw [tailShiftFiltration_apply]
      have hvt_ae_mn : v_sh n j =ᵐ[P] P[fun ω' ↦ ξ_sh n j ω' ^ 2 | ℱ_m n j] := by
        rw [← hvt_eq]; exact hvt_ae (m + n) j hj
      have h1 : v_sh n j =ᵐ[P[|D]] P[fun ω' ↦ ξ_sh n j ω' ^ 2 | ℱ_m n j] :=
        cond_absolutelyContinuous.ae_le hvt_ae_mn
      exact h1.trans (condExp_cond_ae_eq (ℱ := ℱ_m n) j (hDm_mn n j) hDP hsq_int).symm
    have hbdd_D : ∀ j < k_sh n, ∀ᵐ ω ∂P[|D], |ξ_sh n j ω| ≤ M (m + n) := fun j hj ↦
      cond_absolutelyContinuous.ae_le (hξt_bdd (m + n) j hj)
    have hbd := hmda_D.norm_integral_mcleishCompExp_sub_one_le_of_ae_eq (n := n)
      hvt_sm_m hv_ae_D (hM_nn (m + n)) (hmn.symm ▸ huMN) hbdd_D
      (.of_forall fun ω ↦ (hVt_bounds (m + n) ω).2)
    simp only [mcleishCompExp_def] at hbd ⊢
    dsimp only [ξ_sh, v_sh, k_sh] at hbd
    rwa [hmn] at hbd

end TailSumStableHelpers

/-! ### 2. $\mathcal{F}_\infty$-Stable and $\mathcal{F}_\infty$-Mixing Tail-Sum Martingale CLTs -/

section TailSumStableCLT

variable {Ω : Type*} {m₀ : MeasurableSpace Ω}

/-- **$\mathcal{F}_\infty$-stable tail-sum martingale central limit theorem (`app:th:tailsum_CLT`,
conditional Lindeberg form)**: let `X` be a square-integrable tail-sum martingale difference
sequence on `(Ω, P)` with `L²(P)` tail sums `T_tail N` (`∑_{j < k} X (N + j) → T_tail N` in
`L²(P)`). Suppose `s_N^2 = tailUncondVar X P N > 0` eventually, `IsCondLindebergTail X ℱ P` holds,
and `V_N^2 / s_N^2 → v` in `P`-probability for a nonnegative `⨆ n, ℱ n`-measurable random variable
`v : Ω → ℝ`. Then `T_tail N / √(s_N^2)` converges `(⨆ n, ℱ n)`-stably to
`ω ↦ gaussianReal 0 ⟨v ω, hv_nn ω⟩`. -/
theorem IsTailSumMartingaleDiffSeq.tendstoStablyKernel_of_condLindeberg
    {X : ℕ → Ω → ℝ} {ℱ : Filtration ℕ m₀} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : IsTailSumMartingaleDiffSeq X ℱ P)
    {T_tail : ℕ → Ω → ℝ} (hT_meas : ∀ N, AEMeasurable (T_tail N) P)
    (hT_lim : ∀ N, Tendsto (fun k ↦ eLpNorm
      ((fun ω ↦ ∑ j ∈ Finset.range k, X (N + j) ω) - T_tail N) 2 P) atTop (𝓝 0))
    (hs_pos : ∀ᶠ N in atTop, 0 < tailUncondVar X P N)
    {v : Ω → ℝ} (hv_nn : ∀ ω, 0 ≤ v ω) (hv_m : Measurable[⨆ n, ℱ n] v)
    (hV_prob : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun N ↦ P.real {ω | ε ≤ |tailPredictableQuadVar X ℱ P N ω /
        tailUncondVar X P N - v ω|}) atTop (𝓝 0))
    (hL : IsCondLindebergTail X ℱ P) :
    TendstoStablyKernel (fun N ω ↦ T_tail N ω / Real.sqrt (tailUncondVar X P N)) atTop
      (fun ω ↦ gaussianReal 0 (NNReal.mk (v ω) (hv_nn ω))) (⨆ n, ℱ n) (m₀ := m₀) P := by
  have hmInf : (⨆ n, ℱ n) ≤ m₀ := iSup_le ℱ.le
  have hv_amb : Measurable[m₀] v := hv_m.mono hmInf le_rfl
  have hF_amb_of : ∀ {S : Set Ω}, MeasurableSet[⨆ n, ℱ n] S → MeasurableSet S := fun hS ↦
    hmInf _ hS
  let κ : Ω → Measure ℝ := fun ω ↦ gaussianReal 0 (NNReal.mk (v ω) (hv_nn ω))
  have hκ_m : ∀ s : Set ℝ, MeasurableSet s → Measurable[⨆ n, ℱ n] (fun ω ↦ κ ω s) :=
    fun s hs ↦ by
      have h1 : Measurable[⨆ n, ℱ n] (fun ω ↦ ((0 : ℝ), NNReal.mk (v ω) (hv_nn ω))) :=
        measurable_const.prodMk hv_m.subtype_mk
      have h2 : Measurable (fun q : ℝ × ℝ≥0 ↦ gaussianReal q.1 q.2 s) :=
        (Measure.measurable_coe hs).comp measurable_gaussianReal
      exact @Measurable.comp Ω (ℝ × ℝ≥0) ℝ≥0∞ (⨆ n, ℱ n) _ _
        (fun q : ℝ × ℝ≥0 ↦ gaussianReal q.1 q.2 s)
        (fun ω ↦ ((0 : ℝ), NNReal.mk (v ω) (hv_nn ω))) h2 h1
  have hκ_amb : @Measurable Ω (Measure ℝ) m₀ _ κ :=
    (@Measure.measurable_of_measurable_coe ℝ Ω _ (⨆ n, ℱ n) κ hκ_m).mono hmInf le_rfl
  let W : ℕ → Ω → ℝ := fun N ω ↦ T_tail N ω / Real.sqrt (tailUncondVar X P N)
  have hW_meas (N : ℕ) : AEMeasurable (W N) P := (hT_meas N).div_const _
  rw [@tendstoStablyKernel_iff_forall_cond_charFun ℕ Ω ℝ _ _ _ _ _ W atTop _ κ (⨆ n, ℱ n) m₀ P _]
  refine ⟨hmInf, hW_meas, fun _ ↦ inferInstance, hκ_m, fun F hF hFP u ↦ ?_⟩
  let _ : IsProbabilityMeasure (P[|F]) := cond_isProbabilityMeasure hFP
  have hκ_aem_F : AEMeasurable κ (P[|F]) := hκ_amb.aemeasurable
  let _ : IsProbabilityMeasure ((P[|F]).bind κ) :=
    isProbabilityMeasure_bind hκ_aem_F (ae_of_all _ fun _ ↦ inferInstance)
  have hcf_lhs (N : ℕ) : charFun ((P[|F]).map (W N)) u =
      ((P.real F)⁻¹ : ℂ) * ∫ ω in F, Complex.exp ((u * W N ω : ℝ) * Complex.I) ∂P := by
    have hWF : AEMeasurable (W N) (P[|F]) := (hW_meas N).mono_ac cond_absolutelyContinuous
    rw [charFun_apply_real, integral_map hWF (by fun_prop)]
    unfold ProbabilityTheory.cond
    rw [integral_smul_measure, ENNReal.toReal_inv, ← Measure.real_def, Complex.real_smul,
      Complex.ofReal_inv]
    congr 1; refine integral_congr_ae (.of_forall fun ω ↦ ?_); push_cast; ring_nf
  have hcf_rhs : charFun ((P[|F]).bind κ) u =
      ((P.real F)⁻¹ : ℂ) * ∫ ω in F, Complex.exp (-(v ω : ℂ) * (u : ℂ) ^ 2 / 2) ∂P := by
    have hexp_int : Integrable (fun x : ℝ ↦ Complex.exp ((u : ℂ) * (x : ℂ) * Complex.I))
        ((P[|F]).bind κ) :=
      Integrable.of_bound (by fun_prop) 1 (ae_of_all _ fun x ↦ by
        rw [show (u : ℂ) * (x : ℂ) * Complex.I = ((u * x : ℝ) : ℂ) * Complex.I by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I])
    rw [charFun_apply_real, Measure.integral_bind hκ_aem_F hexp_int]
    have hpt (ω : Ω) : (∫ x : ℝ, Complex.exp ((u : ℂ) * (x : ℂ) * Complex.I) ∂κ ω) =
        Complex.exp (-(v ω : ℂ) * (u : ℂ) ^ 2 / 2) := by
      rw [← charFun_apply_real]
      dsimp only [κ]; rw [charFun_gaussianReal]; simp [neg_div]
    simp_rw [hpt]
    unfold ProbabilityTheory.cond
    rw [integral_smul_measure, ENNReal.toReal_inv, ← Measure.real_def, Complex.real_smul,
      Complex.ofReal_inv]
  simp_rw [hcf_lhs, hcf_rhs]
  suffices hF_int : Tendsto (fun N ↦ ∫ ω in F, Complex.exp ((u * W N ω : ℝ) * Complex.I) ∂P)
      atTop (𝓝 (∫ ω in F, Complex.exp (-(v ω : ℂ) * (u : ℂ) ^ 2 / 2) ∂P)) by
    exact hF_int.const_mul ((P.real F)⁻¹ : ℂ)
  rw [Metric.tendsto_nhds]; intro ε hε
  -- Step A: Truncate `v` at `K > 0` so `P.real {ω | K < v ω} < ε / 16`.
  have hv_tail : Tendsto (fun m : ℕ ↦ P.real {ω | (m : ℝ) + 1 < v ω}) atTop (𝓝 0) := by
    change Tendsto (fun m : ℕ ↦ P.real (v ⁻¹' Set.Ioi ((m : ℝ) + 1))) atTop (𝓝 0)
    have hanti : Antitone (fun m : ℕ ↦ v ⁻¹' Set.Ioi ((m : ℝ) + 1)) := fun i j hij ω hω ↦ by
      simp only [Set.mem_preimage, Set.mem_Ioi] at hω ⊢
      have hij' : (i : ℝ) + 1 ≤ (j : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hij 1
      exact lt_of_le_of_lt hij' hω
    have hempty : (⋂ m : ℕ, v ⁻¹' Set.Ioi ((m : ℝ) + 1)) = ∅ := by
      ext ω; simp only [Set.mem_iInter, Set.mem_preimage, Set.mem_Ioi, Set.mem_empty_iff_false,
        iff_false, not_forall]
      obtain ⟨m, hm⟩ := exists_nat_gt (v ω)
      exact ⟨m, not_lt.mpr (hm.le.trans (le_add_of_nonneg_right zero_le_one))⟩
    have ht := tendsto_measure_iInter_atTop
      (fun m ↦ (measurableSet_Ioi.preimage hv_amb).nullMeasurableSet) hanti
      ⟨0, measure_ne_top P _⟩
    rw [hempty, measure_empty] at ht
    simpa only [Measure.real, Function.comp_def, ENNReal.toReal_zero] using
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp ht
  obtain ⟨mK, hmK⟩ := ((tendsto_order.mp hv_tail).2 (ε / 16) (by positivity)).exists
  let K : ℝ := (mK : ℝ) + 1
  have hK_pos : 0 < K := by positivity
  obtain ⟨k, M, ξ_t, v_t, hM_nn, hM_lim, hξt_mda, hvt_sm, hvt_ae, hξt_bdd, hVt_bounds,
    hSt_prob, hVt_prob⟩ := hX.exists_bounded_stopped_mda_approx hT_meas hT_lim hs_pos
      hV_prob hL hK_pos
  -- Step B: Grid partition of `F_K := F ∩ {ω | v ω ≤ K}` into `J` cells of oscillation `≤ r`.
  let F_K : Set Ω := F ∩ {ω | v ω ≤ K}
  have hFK_mInf : MeasurableSet[⨆ n, ℱ n] F_K := hF.inter (hv_m measurableSet_Iic)
  have hFK_amb : MeasurableSet F_K := hF_amb_of hFK_mInf
  let C_exp : ℝ := Real.exp (u ^ 2 * (K + 2) / 2)
  have hC_pos : 1 ≤ C_exp := Real.one_le_exp (by positivity)
  let r : ℝ := ε / (16 * (u ^ 2 * (C_exp + 1) + 1))
  have hr_pos : 0 < r := by positivity
  let J : ℕ := Nat.ceil (K / r) + 1
  have hJ_pos : 0 < J := Nat.succ_pos _
  let cell : ℕ → Set Ω := fun j ↦
    if j = 0 then F_K ∩ {ω | v ω ≤ r}
    else F_K ∩ {ω | (j : ℝ) * r < v ω ∧ v ω ≤ ((j : ℝ) + 1) * r}
  have hcell_mInf (j : ℕ) : MeasurableSet[⨆ n, ℱ n] (cell j) := by
    dsimp only [cell]; split_ifs with hj
    · exact hFK_mInf.inter (hv_m measurableSet_Iic)
    · exact hFK_mInf.inter ((hv_m measurableSet_Ioi).inter (hv_m measurableSet_Iic))
  have hcell_amb (j : ℕ) : MeasurableSet (cell j) := hF_amb_of (hcell_mInf j)
  have hcell_disj : Pairwise (Disjoint on cell) := by
    intro i j hij
    wlog hlt : i < j generalizing i j
    · exact (this hij.symm (lt_of_le_of_ne (not_lt.mp hlt) hij.symm)).symm
    change Disjoint (cell i) (cell j)
    rw [Set.disjoint_left]; intro ω hωi hωj
    have hj0 : j ≠ 0 := by omega
    dsimp only [cell] at hωi hωj
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hj0] at hωj
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq] at hωi hωj
    by_cases hi0 : i = 0
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hi0 h] at hωi
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq] at hωi
      have hj1 : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hj0
      linarith [hωi.2, hωj.2.1, mul_le_mul_of_nonneg_right hj1 hr_pos.le]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hi0] at hωi
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq] at hωi
      have hij1 : (i : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
      linarith [hωi.2.2, hωj.2.1, mul_le_mul_of_nonneg_right hij1 hr_pos.le]
  have hFK_eq : F_K = ⋃ j ∈ Finset.range J, cell j := by
    apply Set.Subset.antisymm
    · intro ω hFKω; simp only [Set.mem_iUnion, Finset.mem_range]
      by_cases h0 : v ω ≤ r
      · exact ⟨0, hJ_pos, by simp [cell, hFKω, h0]⟩
      · push Not at h0
        let q : ℕ := Nat.ceil (v ω / r) - 1
        have hceil_ge2 : 2 ≤ Nat.ceil (v ω / r) := by
          have hgt1 : 1 < v ω / r := (one_lt_div hr_pos).mpr h0
          have hgt_cast : (1 : ℝ) < (Nat.ceil (v ω / r) : ℝ) := hgt1.trans_le (Nat.le_ceil _)
          have : 1 < Nat.ceil (v ω / r) := by exact_mod_cast hgt_cast
          omega
        refine ⟨q, ?_, ?_⟩
        · have hle := Nat.ceil_mono (div_le_div_of_nonneg_right hFKω.2 hr_pos.le)
          dsimp [q, J]; omega
        · dsimp only [cell]
          have hq0 : q ≠ 0 := by omega
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h hq0]
          refine ⟨hFKω, (lt_div_iff₀ hr_pos).mp (Nat.lt_ceil.mp (by dsimp [q]; omega)), ?_⟩
          have heq : q + 1 = Nat.ceil (v ω / r) := by dsimp [q]; omega
          exact (div_le_iff₀ hr_pos).mp ((Nat.le_ceil _).trans_eq (by exact_mod_cast heq.symm))
    · intro ω hω; simp only [Set.mem_iUnion, Finset.mem_range] at hω
      rcases hω with ⟨j, _, hωj⟩
      dsimp only [cell] at hωj; split_ifs at hωj <;> exact hωj.1
  have hcell_osc (j : ℕ) {ω : Ω} (hω : ω ∈ cell j) : |v ω - (j : ℝ) * r| ≤ r := by
    dsimp only [cell] at hω; split_ifs at hω with hj
    · subst hj; simp only [Nat.cast_zero, zero_mul, sub_zero, abs_of_nonneg (hv_nn ω)]
      exact hω.2
    · rw [abs_of_nonneg (by linarith [hω.2.1])]
      linarith [hω.2.2]
  -- Step C: Approximate each `cell j` in symmetric difference by an `ℱ (m_seq j)`-event `D_seq j`.
  let η_sym : ℝ := ε / (32 * (C_exp + 1) * (J : ℝ))
  have hη_sym : 0 < η_sym := by positivity
  have hD_ex : ∀ j : ℕ, ∃ m : ℕ, ∃ D : Set Ω,
      MeasurableSet[ℱ m] D ∧ P.real (symmDiff (cell j) D) ≤ η_sym :=
    fun j ↦ exists_filtration_approx_symmDiff (hcell_mInf j) hη_sym
  choose m_seq D_seq hD_meas hD_sym using hD_ex
  have hD_lim (j : ℕ) :
      Tendsto (fun N ↦ ∫ ω in D_seq j, (mcleishCompExp ξ_t v_t N (k N) u ω - 1) ∂P)
        atTop (𝓝 0) :=
    tendsto_setIntegral_mcleishCompExp_sub_one_zero hK_pos hM_nn hM_lim hξt_mda hvt_sm hvt_ae
      hξt_bdd hVt_bounds (hD_meas j) u
  have hD_ev : ∀ᶠ N in atTop, ∀ j ∈ Finset.range J,
      ‖∫ ω in D_seq j, (mcleishCompExp ξ_t v_t N (k N) u ω - 1) ∂P‖ < ε / (32 * (J : ℝ)) := by
    rw [eventually_all_finset]
    intro j _
    exact (Metric.tendsto_nhds.mp (hD_lim j) (ε / (32 * (J : ℝ))) (by positivity)).mono
      fun N hN ↦ by simpa [dist_zero_right] using hN
  -- Step D: Choose probability tolerances for `S_t - W_N` and `V_t - v` on `{v ≤ K}`.
  let δ₁ : ℝ := ε / (32 * (|u| + 1))
  let δ₂ : ℝ := ε / (16 * (u ^ 2 * C_exp + 1))
  have hSt_ev : ∀ᶠ N in atTop, P.real {ω | v ω ≤ K ∧
      δ₁ ≤ |(∑ j ∈ Finset.range (k N), ξ_t N j ω) - W N ω|} < ε / 32 :=
    (hSt_prob δ₁ (by positivity)).eventually (gt_mem_nhds (by positivity))
  have hVt_ev : ∀ᶠ N in atTop, P.real {ω | v ω ≤ K ∧
      δ₂ ≤ |(∑ j ∈ Finset.range (k N), v_t N j ω) - v ω|} < ε / (16 * (C_exp + 1)) :=
    (hVt_prob δ₂ (by positivity)).eventually (gt_mem_nhds (by positivity))
  filter_upwards [hD_ev, hSt_ev, hVt_ev] with N hDN hStN hVtN
  let S_t : Ω → ℝ := fun ω ↦ ∑ j ∈ Finset.range (k N), ξ_t N j ω
  let V_t : Ω → ℝ := fun ω ↦ ∑ j ∈ Finset.range (k N), v_t N j ω
  let Z_N : Ω → ℂ := mcleishCompExp ξ_t v_t N (k N) u
  let e_W : Ω → ℂ := fun ω ↦ Complex.exp ((u * W N ω : ℝ) * Complex.I)
  let e_S : Ω → ℂ := fun ω ↦ Complex.exp ((u * S_t ω : ℝ) * Complex.I)
  let e_v : Ω → ℂ := fun ω ↦ Complex.exp (-(v ω : ℂ) * (u : ℂ) ^ 2 / 2)
  have hSt_sm : StronglyMeasurable S_t :=
    Finset.stronglyMeasurable_fun_sum _ fun j hj ↦
      (hξt_mda.stronglyMeasurable N (Finset.mem_range.mp hj)).mono
        ((tailShiftFiltration ℱ N).le (j + 1))
  have hVt_sm : StronglyMeasurable V_t :=
    Finset.stronglyMeasurable_fun_sum _ fun j _ ↦ (hvt_sm N j).mono (ℱ.le (N + j))
  have heW_int : Integrable e_W P := Integrable.of_bound
    ((Complex.continuous_exp.comp
      (Complex.continuous_ofReal.mul continuous_const)).measurable.comp_aemeasurable
        ((hW_meas N).const_mul u)).aestronglyMeasurable 1
    (.of_forall fun ω ↦ le_of_eq (Complex.norm_exp_ofReal_mul_I _))
  have heS_int : Integrable e_S P := Integrable.of_bound
    ((Complex.continuous_exp.comp
      (Complex.continuous_ofReal.mul continuous_const)).comp_stronglyMeasurable
        (hSt_sm.const_mul u)).aestronglyMeasurable 1
    (.of_forall fun ω ↦ le_of_eq (Complex.norm_exp_ofReal_mul_I _))
  have hev_eq_real (ω : Ω) : e_v ω = ((Real.exp (-(v ω * u ^ 2 / 2)) : ℝ) : ℂ) := by
    dsimp only [e_v]; rw [Complex.ofReal_exp]
    exact congrArg Complex.exp (by push_cast; ring)
  have hev_norm (ω : Ω) : ‖e_v ω‖ ≤ 1 := by
    rw [hev_eq_real, Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _)]
    exact Real.exp_le_one_iff.mpr (by nlinarith [hv_nn ω, sq_nonneg u])
  have hev_int : Integrable e_v P := Integrable.of_bound
    ((Complex.continuous_exp.comp (((Complex.continuous_ofReal.neg).mul continuous_const).div_const
      2)).measurable.comp_aemeasurable hv_amb.aemeasurable).aestronglyMeasurable 1
    (.of_forall hev_norm)
  have hZN_sm : StronglyMeasurable Z_N := by
    have hc : Continuous (fun p : ℝ × ℝ ↦
        Complex.exp (Complex.I * u * (p.1 : ℂ) + (u : ℂ) ^ 2 / 2 * (p.2 : ℂ))) := by fun_prop
    have heq_fn : Z_N = fun ω ↦
        Complex.exp (Complex.I * u * (S_t ω : ℂ) + (u : ℂ) ^ 2 / 2 * (V_t ω : ℂ)) := by
      ext ω; dsimp only [Z_N, S_t, V_t]; rw [mcleishCompExp_def]
    rw [heq_fn]
    exact hc.comp_stronglyMeasurable (hSt_sm.prodMk hVt_sm)
  have hZN_norm (ω : Ω) : ‖Z_N ω‖ ≤ C_exp := by
    have heq : Z_N ω = Complex.exp (Complex.I * ((u * S_t ω : ℝ) : ℂ) +
        ((u ^ 2 / 2 * V_t ω : ℝ) : ℂ)) := by
      dsimp only [Z_N, S_t, V_t]; rw [mcleishCompExp_def]
      exact congrArg Complex.exp (by push_cast; ring)
    rw [heq, Complex.norm_exp]
    simp only [Complex.add_re, Complex.I_mul_re, Complex.ofReal_im, neg_zero, zero_add,
      Complex.ofReal_re]
    dsimp only [C_exp]; rw [Real.exp_le_exp]
    nlinarith [sq_nonneg u, (hVt_bounds N ω).2]
  have hZN_int : Integrable Z_N P :=
    Integrable.of_bound hZN_sm.aestronglyMeasurable C_exp (.of_forall hZN_norm)
  have hZsub_norm (ω : Ω) : ‖Z_N ω - 1‖ ≤ C_exp + 1 :=
    (norm_sub_le _ _).trans (add_le_add (hZN_norm ω) (by simp))
  have hZev_int : Integrable (fun ω ↦ (Z_N ω - 1) * e_v ω) P :=
    Integrable.of_bound
      ((hZN_sm.sub stronglyMeasurable_const).aestronglyMeasurable.mul hev_int.aestronglyMeasurable)
      (C_exp + 1) (.of_forall fun ω ↦ by
        calc ‖(Z_N ω - 1) * e_v ω‖ = ‖Z_N ω - 1‖ * ‖e_v ω‖ := norm_mul _ _
          _ ≤ (C_exp + 1) * 1 := mul_le_mul (hZsub_norm ω) (hev_norm ω) (norm_nonneg _)
              (by positivity)
          _ = C_exp + 1 := mul_one _)
  -- Tail of `F`: `F \ F_K = F ∩ {ω | K < v ω}` contributes `< ε / 8`.
  let F_tail : Set Ω := F ∩ {ω | K < v ω}
  have hFtail_amb : MeasurableSet F_tail := (hF_amb_of hF).inter (hv_amb measurableSet_Ioi)
  have hF_split : ∫ ω in F, (e_W ω - e_v ω) ∂P =
      (∫ ω in F_K, (e_W ω - e_v ω) ∂P) + ∫ ω in F_tail, (e_W ω - e_v ω) ∂P := by
    have hunion : F = F_K ∪ F_tail := by
      ext ω; simp only [F_K, F_tail, Set.mem_union, Set.mem_inter_iff, Set.mem_ofPred_eq]
      exact ⟨fun h ↦ (le_or_gt (v ω) K).elim (fun h1 ↦ Or.inl ⟨h, h1⟩) (fun h2 ↦ Or.inr ⟨h, h2⟩),
        fun h ↦ h.elim And.left And.left⟩
    have hdisj : Disjoint F_K F_tail := by
      rw [Set.disjoint_left]; intro ω h1 h2
      simp only [F_K, F_tail, Set.mem_inter_iff, Set.mem_ofPred_eq] at h1 h2
      linarith [h1.2, h2.2]
    conv_lhs => rw [hunion]
    exact setIntegral_union hdisj hFtail_amb (heW_int.sub hev_int).integrableOn
      (heW_int.sub hev_int).integrableOn
  have htail_bd : ‖∫ ω in F_tail, (e_W ω - e_v ω) ∂P‖ < ε / 8 := by
    have hb1 : ‖∫ ω in F_tail, (e_W ω - e_v ω) ∂P‖ ≤ 2 * P.real F_tail :=
      norm_setIntegral_le_of_norm_le_const (measure_lt_top P _) fun ω _ ↦ by
        calc ‖e_W ω - e_v ω‖ ≤ ‖e_W ω‖ + ‖e_v ω‖ := norm_sub_le _ _
          _ ≤ 1 + 1 := add_le_add (le_of_eq (Complex.norm_exp_ofReal_mul_I _)) (hev_norm ω)
          _ = 2 := by norm_num
    have hb2 : P.real F_tail ≤ P.real {ω | K < v ω} := measureReal_mono Set.inter_subset_right
    linarith [hmK]
  -- Algebraic decomposition on `F_K`:
  -- `e_W - e_v = (e_W - e_S) + (e_S - Z_N * e_v) + (Z_N - 1) * e_v`.
  have hFK_alg : ∫ ω in F_K, (e_W ω - e_v ω) ∂P =
      (∫ ω in F_K, (e_W ω - e_S ω) ∂P) +
        ((∫ ω in F_K, (e_S ω - Z_N ω * e_v ω) ∂P) +
          ∫ ω in F_K, (Z_N ω - 1) * e_v ω ∂P) := by
    have hZev_int' : Integrable (fun ω ↦ Z_N ω * e_v ω) P :=
      (hZev_int.add hev_int).congr (.of_forall fun ω ↦ by simp only [Pi.add_apply]; ring)
    have h1 := integral_add (μ := P.restrict F_K) (heW_int.sub heS_int).integrableOn
      ((heS_int.sub hZev_int').add hZev_int).integrableOn
    have h2 := integral_add (μ := P.restrict F_K) (heS_int.sub hZev_int').integrableOn
      hZev_int.integrableOn
    simp only [Pi.add_apply, Pi.sub_apply] at h1 h2
    rw [← h2, ← h1]
    refine integral_congr_ae (.of_forall fun ω ↦ ?_)
    ring
  -- Bound 1: `‖∫_{F_K} (e_W - e_S) dP‖ < ε / 8`.
  have hbd1 : ‖∫ ω in F_K, (e_W ω - e_S ω) ∂P‖ < ε / 8 := by
    let B₁ : Set Ω := F_K ∩ {ω | δ₁ ≤ |S_t ω - W N ω|}
    let G₁ : Set Ω := F_K \ {ω | δ₁ ≤ |S_t ω - W N ω|}
    have hB₁_m : NullMeasurableSet B₁ P := hFK_amb.nullMeasurableSet.inter
      (nullMeasurableSet_le aemeasurable_const (hSt_sm.aemeasurable.sub (hW_meas N)).norm)
    have hG₁_m : NullMeasurableSet G₁ P := hFK_amb.nullMeasurableSet.diff
      (nullMeasurableSet_le aemeasurable_const (hSt_sm.aemeasurable.sub (hW_meas N)).norm)
    have hsplit1 : ∫ ω in F_K, (e_W ω - e_S ω) ∂P =
        (∫ ω in G₁, (e_W ω - e_S ω) ∂P) + ∫ ω in B₁, (e_W ω - e_S ω) ∂P := by
      have hu : G₁ ∪ B₁ = F_K := Set.sdiff_union_inter _ _
      conv_lhs => rw [← hu]
      exact setIntegral_union₀
        (disjoint_sdiff_self_left.mono_right Set.inter_subset_right).aedisjoint
        hB₁_m (heW_int.sub heS_int).integrableOn (heW_int.sub heS_int).integrableOn
    have hbG₁ : ‖∫ ω in G₁, (e_W ω - e_S ω) ∂P‖ ≤ |u| * δ₁ := by
      refine (norm_setIntegral_le_of_norm_le_const (C := |u| * δ₁) (measure_lt_top P _)
        fun ω hω ↦ ?_).trans ?_
      · have hlt : |S_t ω - W N ω| < δ₁ := not_le.mp hω.2
        calc ‖e_W ω - e_S ω‖ ≤ |u * W N ω - u * S_t ω| := norm_exp_mul_I_sub_le _ _
          _ = |u| * |S_t ω - W N ω| := by rw [← mul_sub, abs_mul, abs_sub_comm]
          _ ≤ |u| * δ₁ := mul_le_mul_of_nonneg_left hlt.le (abs_nonneg u)
      · exact mul_le_of_le_one_right (by positivity)
          ((measureReal_mono (Set.subset_univ G₁)).trans_eq probReal_univ)
    have hbB₁ : ‖∫ ω in B₁, (e_W ω - e_S ω) ∂P‖ ≤ 2 * P.real B₁ :=
      norm_setIntegral_le_of_norm_le_const (measure_lt_top P _) fun ω _ ↦ by
        calc ‖e_W ω - e_S ω‖ ≤ ‖e_W ω‖ + ‖e_S ω‖ := norm_sub_le _ _
          _ = 2 := by rw [Complex.norm_exp_ofReal_mul_I, Complex.norm_exp_ofReal_mul_I]; norm_num
    have hB₁_prob : P.real B₁ < ε / 32 := by
      refine (measureReal_mono fun ω hω ↦ ?_).trans_lt hStN
      simp only [B₁, F_K, Set.mem_inter_iff, Set.mem_ofPred_eq] at hω ⊢
      exact ⟨hω.1.2, hω.2⟩
    have huδ₁ : |u| * δ₁ < ε / 16 := by
      dsimp only [δ₁]
      have h1 : |u| * (ε / (32 * (|u| + 1))) ≤ ε / 32 := by
        rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [abs_nonneg u]
      linarith
    rw [hsplit1]
    calc ‖(∫ ω in G₁, (e_W ω - e_S ω) ∂P) + ∫ ω in B₁, (e_W ω - e_S ω) ∂P‖
        ≤ ‖∫ ω in G₁, (e_W ω - e_S ω) ∂P‖ + ‖∫ ω in B₁, (e_W ω - e_S ω) ∂P‖ := norm_add_le _ _
      _ ≤ |u| * δ₁ + 2 * P.real B₁ := add_le_add hbG₁ hbB₁
      _ < ε / 8 := by linarith
  -- Bound 2: `‖∫_{F_K} (e_S - Z_N * e_v) dP‖ < ε / 8`.
  have hbd2 : ‖∫ ω in F_K, (e_S ω - Z_N ω * e_v ω) ∂P‖ < ε / 8 := by
    have hZev_eq (ω : Ω) : e_S ω - Z_N ω * e_v ω =
        e_S ω * ((1 - Real.exp (u ^ 2 / 2 * (V_t ω - v ω)) : ℝ) : ℂ) := by
      have hid : Z_N ω * e_v ω =
          e_S ω * ((Real.exp (u ^ 2 / 2 * (V_t ω - v ω)) : ℝ) : ℂ) := by
        dsimp only [Z_N, e_S, e_v, S_t, V_t]
        rw [mcleishCompExp_def, Complex.ofReal_exp, ← Complex.exp_add, ← Complex.exp_add]
        congr 1; push_cast; ring
      rw [hid, Complex.ofReal_sub, Complex.ofReal_one]; ring
    have hnorm_pt (ω : Ω) :
        ‖e_S ω - Z_N ω * e_v ω‖ = |1 - Real.exp (u ^ 2 / 2 * (V_t ω - v ω))| := by
      rw [hZev_eq, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real,
        Real.norm_eq_abs]
    have hnorm_bdd (ω : Ω) : ‖e_S ω - Z_N ω * e_v ω‖ ≤ 1 + C_exp := by
      rw [hnorm_pt]
      have hexp_le : Real.exp (u ^ 2 / 2 * (V_t ω - v ω)) ≤ C_exp := by
        dsimp only [C_exp]; rw [Real.exp_le_exp]
        nlinarith [sq_nonneg u, (hVt_bounds N ω).2, hv_nn ω]
      calc |1 - Real.exp (u ^ 2 / 2 * (V_t ω - v ω))|
          ≤ |1| + |Real.exp (u ^ 2 / 2 * (V_t ω - v ω))| := abs_sub _ _
        _ ≤ 1 + C_exp := by rw [abs_one, abs_of_pos (Real.exp_pos _)]; linarith
    let B₂ : Set Ω := F_K ∩ {ω | δ₂ ≤ |V_t ω - v ω|}
    let G₂ : Set Ω := F_K \ {ω | δ₂ ≤ |V_t ω - v ω|}
    have hB₂_m : MeasurableSet B₂ := hFK_amb.inter
      ((continuous_abs.comp_stronglyMeasurable (hVt_sm.sub hv_amb.stronglyMeasurable)).measurable
        measurableSet_Ici)
    have hZev_int' : Integrable (fun ω ↦ Z_N ω * e_v ω) P :=
      (hZev_int.add hev_int).congr (.of_forall fun ω ↦ by simp only [Pi.add_apply]; ring)
    have hsplit2 : ∫ ω in F_K, (e_S ω - Z_N ω * e_v ω) ∂P =
        (∫ ω in G₂, (e_S ω - Z_N ω * e_v ω) ∂P) + ∫ ω in B₂, (e_S ω - Z_N ω * e_v ω) ∂P := by
      have hu : G₂ ∪ B₂ = F_K := Set.sdiff_union_inter _ _
      conv_lhs => rw [← hu]
      exact setIntegral_union (disjoint_sdiff_self_left.mono_right Set.inter_subset_right)
        hB₂_m (heS_int.sub hZev_int').integrableOn (heS_int.sub hZev_int').integrableOn
    have hbG₂ : ‖∫ ω in G₂, (e_S ω - Z_N ω * e_v ω) ∂P‖ ≤ C_exp * (u ^ 2 / 2 * δ₂) := by
      refine (norm_setIntegral_le_of_norm_le_const (C := C_exp * (u ^ 2 / 2 * δ₂))
        (measure_lt_top P _) fun ω hω ↦ ?_).trans
          (mul_le_of_le_one_right (by positivity)
            ((measureReal_mono (Set.subset_univ G₂)).trans_eq probReal_univ))
      have hlt : |V_t ω - v ω| < δ₂ := not_le.mp hω.2
      rw [hnorm_pt]
      have hx_le : u ^ 2 / 2 * (V_t ω - v ω) ≤ u ^ 2 * (K + 2) / 2 := by
        nlinarith [sq_nonneg u, (hVt_bounds N ω).2, hv_nn ω]
      refine (abs_one_sub_exp_le hx_le (by positivity)).trans ?_
      rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ u ^ 2 / 2)]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlt.le (by positivity))
        (by positivity)
    have hbB₂ : ‖∫ ω in B₂, (e_S ω - Z_N ω * e_v ω) ∂P‖ ≤ (1 + C_exp) * P.real B₂ :=
      norm_setIntegral_le_of_norm_le_const (measure_lt_top P _) fun ω _ ↦ hnorm_bdd ω
    have hB₂_prob : P.real B₂ < ε / (16 * (C_exp + 1)) := by
      refine (measureReal_mono fun ω hω ↦ ?_).trans_lt hVtN
      simp only [B₂, F_K, Set.mem_inter_iff, Set.mem_ofPred_eq] at hω ⊢
      exact ⟨hω.1.2, hω.2⟩
    have hprod_B₂ : (1 + C_exp) * P.real B₂ < ε / 16 := by
      have hp : 0 < C_exp + 1 := by positivity
      calc (1 + C_exp) * P.real B₂ < (C_exp + 1) * (ε / (16 * (C_exp + 1))) := by
            rw [add_comm 1 C_exp]; exact mul_lt_mul_of_pos_left hB₂_prob hp
        _ = ε / 16 := by field_simp [hp.ne']
    have hG₂_lt : C_exp * (u ^ 2 / 2 * δ₂) < ε / 16 := by
      dsimp only [δ₂]
      have h1 : (u ^ 2 * C_exp) * (ε / (16 * (u ^ 2 * C_exp + 1))) ≤ ε / 16 := by
        rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [sq_nonneg u, hC_pos]
      have h2 : C_exp * (u ^ 2 / 2 * (ε / (16 * (u ^ 2 * C_exp + 1)))) =
          ((u ^ 2 * C_exp) * (ε / (16 * (u ^ 2 * C_exp + 1)))) / 2 := by ring
      linarith
    rw [hsplit2]
    calc ‖(∫ ω in G₂, (e_S ω - Z_N ω * e_v ω) ∂P) + ∫ ω in B₂, (e_S ω - Z_N ω * e_v ω) ∂P‖
        ≤ ‖∫ ω in G₂, (e_S ω - Z_N ω * e_v ω) ∂P‖ +
            ‖∫ ω in B₂, (e_S ω - Z_N ω * e_v ω) ∂P‖ := norm_add_le _ _
      _ ≤ C_exp * (u ^ 2 / 2 * δ₂) + (1 + C_exp) * P.real B₂ := add_le_add hbG₂ hbB₂
      _ < ε / 8 := by linarith
  -- Bound 3: `‖∫_{F_K} (Z_N - 1) * e_v dP‖ < ε / 4` via finite cell grid + `D_seq j`.
  have hbd3 : ‖∫ ω in F_K, (Z_N ω - 1) * e_v ω ∂P‖ < ε / 4 := by
    let g_c : ℕ → ℂ := fun j ↦ ((Real.exp (-((j : ℝ) * r * u ^ 2 / 2)) : ℝ) : ℂ)
    have hgc_norm (j : ℕ) : ‖g_c j‖ ≤ 1 := by
      dsimp only [g_c]; rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _)]
      exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
    have hbiU : ∫ ω in F_K, (Z_N ω - 1) * e_v ω ∂P =
        ∑ j ∈ Finset.range J, ∫ ω in cell j, (Z_N ω - 1) * e_v ω ∂P := by
      conv_lhs => rw [hFK_eq]
      exact integral_biUnion_finset (Finset.range J) (fun j _ ↦ hcell_amb j)
        (hcell_disj.set_pairwise _) fun j _ ↦ hZev_int.integrableOn
    have hcell_bound (j : ℕ) (hj : j ∈ Finset.range J) :
        ‖∫ ω in cell j, (Z_N ω - 1) * e_v ω ∂P‖ <
          (C_exp + 1) * (u ^ 2 / 2 * r) * P.real (cell j) + ε / (16 * (J : ℝ)) := by
      have hosc_int : ‖(∫ ω in cell j, (Z_N ω - 1) * e_v ω ∂P) -
          ∫ ω in cell j, (Z_N ω - 1) * g_c j ∂P‖ ≤
            (C_exp + 1) * (u ^ 2 / 2 * r) * P.real (cell j) := by
        have hgc_int : Integrable (fun ω ↦ (Z_N ω - 1) * g_c j) P :=
          (hZN_int.sub (integrable_const 1)).mul_const (g_c j)
        rw [← integral_sub hZev_int.integrableOn hgc_int.integrableOn]
        refine norm_setIntegral_le_of_norm_le_const (measure_lt_top P _) fun ω hω ↦ ?_
        have hev_eq : e_v ω - g_c j =
            ((Real.exp (-(v ω * u ^ 2 / 2)) - Real.exp (-((j : ℝ) * r * u ^ 2 / 2)) : ℝ) : ℂ) := by
          rw [hev_eq_real]; dsimp only [g_c]; rw [Complex.ofReal_sub]
        have hdiff_ev : ‖e_v ω - g_c j‖ ≤ u ^ 2 / 2 * r := by
          rw [hev_eq, Complex.norm_real, Real.norm_eq_abs]
          refine (abs_exp_neg_sub_exp_neg_le (by have := hv_nn ω; positivity)
            (by positivity)).trans ?_
          have hmul : v ω * u ^ 2 / 2 - (j : ℝ) * r * u ^ 2 / 2 =
              u ^ 2 / 2 * (v ω - (j : ℝ) * r) := by ring
          rw [hmul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ u ^ 2 / 2)]
          exact mul_le_mul_of_nonneg_left (hcell_osc j hω) (by positivity)
        calc ‖(Z_N ω - 1) * e_v ω - (Z_N ω - 1) * g_c j‖
            = ‖Z_N ω - 1‖ * ‖e_v ω - g_c j‖ := by rw [← mul_sub, norm_mul]
          _ ≤ (C_exp + 1) * (u ^ 2 / 2 * r) :=
              mul_le_mul (hZsub_norm ω) hdiff_ev (norm_nonneg _) (by positivity)
      have hsym_int : ‖(∫ ω in cell j, (Z_N ω - 1) * g_c j ∂P) -
          ∫ ω in D_seq j, (Z_N ω - 1) * g_c j ∂P‖ ≤ ε / (32 * (J : ℝ)) := by
        have h1 := norm_setIntegral_symmDiff_le (P := P) (hcell_amb j)
          (ℱ.le (m_seq j) _ (hD_meas j))
          ((hZN_sm.sub stronglyMeasurable_const).mul stronglyMeasurable_const).aestronglyMeasurable
          (C := C_exp + 1) fun ω ↦ by
            calc ‖(Z_N ω - 1) * g_c j‖ = ‖Z_N ω - 1‖ * ‖g_c j‖ := norm_mul _ _
              _ ≤ (C_exp + 1) * 1 := mul_le_mul (hZsub_norm ω) (hgc_norm j) (norm_nonneg _)
                  (by positivity)
              _ = C_exp + 1 := mul_one _
        refine h1.trans ?_
        calc (C_exp + 1) * P.real (symmDiff (cell j) (D_seq j))
            ≤ (C_exp + 1) * η_sym := mul_le_mul_of_nonneg_left (hD_sym j) (by positivity)
          _ = ε / (32 * (J : ℝ)) := by
              dsimp only [η_sym]
              have hp : (C_exp + 1) ≠ 0 := by positivity
              have hJp : (J : ℝ) ≠ 0 := by positivity
              field_simp [hp, hJp]
      have hD_int : ‖∫ ω in D_seq j, (Z_N ω - 1) * g_c j ∂P‖ < ε / (32 * (J : ℝ)) := by
        rw [integral_mul_const, norm_mul]
        calc ‖∫ ω in D_seq j, (Z_N ω - 1) ∂P‖ * ‖g_c j‖
            ≤ ‖∫ ω in D_seq j, (Z_N ω - 1) ∂P‖ * 1 :=
              mul_le_mul_of_nonneg_left (hgc_norm j) (norm_nonneg _)
          _ = ‖∫ ω in D_seq j, (Z_N ω - 1) ∂P‖ := mul_one _
          _ < ε / (32 * (J : ℝ)) := hDN j hj
      have htri : ‖∫ ω in cell j, (Z_N ω - 1) * e_v ω ∂P‖ ≤
          ‖(∫ ω in cell j, (Z_N ω - 1) * e_v ω ∂P) - ∫ ω in cell j, (Z_N ω - 1) * g_c j ∂P‖ +
            (‖(∫ ω in cell j, (Z_N ω - 1) * g_c j ∂P) - ∫ ω in D_seq j, (Z_N ω - 1) * g_c j ∂P‖ +
              ‖∫ ω in D_seq j, (Z_N ω - 1) * g_c j ∂P‖) := by
        let a := (∫ ω in cell j, (Z_N ω - 1) * e_v ω ∂P) - ∫ ω in cell j, (Z_N ω - 1) * g_c j ∂P
        let b := (∫ ω in cell j, (Z_N ω - 1) * g_c j ∂P) - ∫ ω in D_seq j, (Z_N ω - 1) * g_c j ∂P
        let c := ∫ ω in D_seq j, (Z_N ω - 1) * g_c j ∂P
        have h_eq : (∫ ω in cell j, (Z_N ω - 1) * e_v ω ∂P) = a + (b + c) := by
          dsimp [a, b, c]; ring
        calc ‖∫ ω in cell j, (Z_N ω - 1) * e_v ω ∂P‖ = ‖a + (b + c)‖ := by rw [h_eq]
          _ ≤ ‖a‖ + ‖b + c‖ := norm_add_le a (b + c)
          _ ≤ ‖a‖ + (‖b‖ + ‖c‖) := add_le_add_right (norm_add_le b c) ‖a‖
      have hhalf : ε / (32 * (J : ℝ)) + ε / (32 * (J : ℝ)) = ε / (16 * (J : ℝ)) := by ring
      linarith
    have hsum_prob : ∑ j ∈ Finset.range J, P.real (cell j) ≤ 1 := by
      have h1 : ∑ j ∈ Finset.range J, P.real (cell j) = P.real F_K := by
        rw [hFK_eq, measureReal_biUnion_finset (hcell_disj.set_pairwise _) fun j _ ↦ hcell_amb j]
      exact h1.trans_le ((measureReal_mono (Set.subset_univ F_K)).trans_eq probReal_univ)
    have hosc_tot : (C_exp + 1) * (u ^ 2 / 2 * r) < ε / 16 := by
      dsimp only [r]
      have h1 : (u ^ 2 * (C_exp + 1)) * (ε / (16 * (u ^ 2 * (C_exp + 1) + 1))) ≤ ε / 16 := by
        rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [sq_nonneg u, hC_pos]
      have h2 : (C_exp + 1) * (u ^ 2 / 2 * (ε / (16 * (u ^ 2 * (C_exp + 1) + 1)))) =
          ((u ^ 2 * (C_exp + 1)) * (ε / (16 * (u ^ 2 * (C_exp + 1) + 1)))) / 2 := by ring
      linarith
    rw [hbiU]
    calc ‖∑ j ∈ Finset.range J, ∫ ω in cell j, (Z_N ω - 1) * e_v ω ∂P‖
        ≤ ∑ j ∈ Finset.range J, ‖∫ ω in cell j, (Z_N ω - 1) * e_v ω ∂P‖ := norm_sum_le _ _
      _ < ∑ j ∈ Finset.range J,
            ((C_exp + 1) * (u ^ 2 / 2 * r) * P.real (cell j) + ε / (16 * (J : ℝ))) :=
          Finset.sum_lt_sum_of_nonempty ⟨0, Finset.mem_range.mpr hJ_pos⟩ hcell_bound
      _ = (C_exp + 1) * (u ^ 2 / 2 * r) * (∑ j ∈ Finset.range J, P.real (cell j)) + ε / 16 := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range,
            nsmul_eq_mul]
          have hJp : (J : ℝ) ≠ 0 := by positivity
          congr 1; field_simp [hJp]
      _ ≤ (C_exp + 1) * (u ^ 2 / 2 * r) * 1 + ε / 16 :=
          add_le_add_left (mul_le_mul_of_nonneg_left hsum_prob (by positivity)) _
      _ < ε / 4 := by linarith
  -- Combine all four pieces: `< ε / 8 + ε / 8 + ε / 4 + ε / 8 < ε`.
  rw [dist_eq_norm, ← integral_sub heW_int.integrableOn hev_int.integrableOn, hF_split, hFK_alg]
  let t1 := ∫ ω in F_K, (e_W ω - e_S ω) ∂P
  let t2 := ∫ ω in F_K, (e_S ω - Z_N ω * e_v ω) ∂P
  let t3 := ∫ ω in F_K, (Z_N ω - 1) * e_v ω ∂P
  let t4 := ∫ ω in F_tail, (e_W ω - e_v ω) ∂P
  calc ‖(t1 + (t2 + t3)) + t4‖ ≤ ‖t1 + (t2 + t3)‖ + ‖t4‖ := norm_add_le _ _
    _ ≤ (‖t1‖ + ‖t2 + t3‖) + ‖t4‖ := add_le_add_left (norm_add_le t1 (t2 + t3)) ‖t4‖
    _ ≤ (‖t1‖ + (‖t2‖ + ‖t3‖)) + ‖t4‖ :=
        add_le_add_left (add_le_add_right (norm_add_le t2 t3) ‖t1‖) ‖t4‖
    _ < ε := by dsimp only [t1, t2, t3, t4] at *; linarith

/-- Specialization of `IsTailSumMartingaleDiffSeq.tendstoStablyKernel_of_condLindeberg` to the
canonical martingale limit differences `ℱ.limitProcess S P - S N`, where
`S m = ∑ j ∈ Finset.range m, X j`. -/
theorem IsTailSumMartingaleDiffSeq.tendstoStablyKernel_limitProcess_of_condLindeberg
    {X : ℕ → Ω → ℝ} {ℱ : Filtration ℕ m₀} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : IsTailSumMartingaleDiffSeq X ℱ P)
    (hs_pos : ∀ᶠ N in atTop, 0 < tailUncondVar X P N)
    {v : Ω → ℝ} (hv_nn : ∀ ω, 0 ≤ v ω) (hv_m : Measurable[⨆ n, ℱ n] v)
    (hV_prob : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun N ↦ P.real {ω | ε ≤ |tailPredictableQuadVar X ℱ P N ω /
        tailUncondVar X P N - v ω|}) atTop (𝓝 0))
    (hL : IsCondLindebergTail X ℱ P) :
    let S : ℕ → Ω → ℝ := fun m ω ↦ ∑ j ∈ Finset.range m, X j ω
    TendstoStablyKernel
      (fun N ω ↦ (ℱ.limitProcess S P ω - S N ω) / Real.sqrt (tailUncondVar X P N)) atTop
      (fun ω ↦ gaussianReal 0 (NNReal.mk (v ω) (hv_nn ω))) (⨆ n, ℱ n) (m₀ := m₀) P := by
  intro S
  have hX1 := (isTailSumMartingaleDiffSeq_iff.mp hX).1
  have hT_meas (N : ℕ) : AEMeasurable (fun ω ↦ ℱ.limitProcess S P ω - S N ω) P :=
    ((Filtration.stronglyMeasurable_limitProcess.mono (iSup_le ℱ.le)).sub
      (Finset.stronglyMeasurable_fun_sum _ fun j _ ↦ (hX1 j).1.mono (ℱ.le (j + 1)))).aemeasurable
  exact hX.tendstoStablyKernel_of_condLindeberg hT_meas
    (fun N ↦ (hX.tendsto_tail_limitProcess N).2.1) hs_pos hv_nn hv_m hV_prob hL

/-- **$\mathcal{F}_\infty$-stable and self-normalized $\mathcal{F}_\infty$-mixing tail-sum
martingale central limit theorem (`app:th:tailsum_CLT_final`)**: under the unconditional tail
Lindeberg condition `IsUncondLindebergTail X P`, if `s_N^2 = tailUncondVar X P N > 0` eventually and
`V_N^2 / s_N^2 → v` in `P`-probability for a nonnegative `⨆ n, ℱ n`-measurable `v : Ω → ℝ`, then:
1. `T_tail N / √(s_N^2) → ω ↦ gaussianReal 0 ⟨v ω, hv_nn ω⟩` `(⨆ n, ℱ n)`-stably; and
2. if moreover `∀ᵐ ω ∂P, 0 < v ω`, then for any `Z : Ω' → ℝ` with `HasLaw Z (gaussianReal 0 1) P'`,
   the self-normalized tail sum `T_tail N / √(V_N^2)` converges `(⨆ n, ℱ n)`-mixing to `Z`. -/
theorem IsTailSumMartingaleDiffSeq.tendstoStablyKernel_and_mixing_of_uncondLindeberg
    {Ω' : Type*} [mΩ' : MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {X : ℕ → Ω → ℝ} {ℱ : Filtration ℕ m₀} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : IsTailSumMartingaleDiffSeq X ℱ P)
    {T_tail : ℕ → Ω → ℝ} (hT_meas : ∀ N, AEMeasurable (T_tail N) P)
    (hT_lim : ∀ N, Tendsto (fun k ↦ eLpNorm
      ((fun ω ↦ ∑ j ∈ Finset.range k, X (N + j) ω) - T_tail N) 2 P) atTop (𝓝 0))
    (hs_pos : ∀ᶠ N in atTop, 0 < tailUncondVar X P N)
    {v : Ω → ℝ} (hv_nn : ∀ ω, 0 ≤ v ω) (hv_m : Measurable[⨆ n, ℱ n] v)
    (hV_prob : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun N ↦ P.real {ω | ε ≤ |tailPredictableQuadVar X ℱ P N ω /
        tailUncondVar X P N - v ω|}) atTop (𝓝 0))
    (hL : IsUncondLindebergTail X P) :
    TendstoStablyKernel (fun N ω ↦ T_tail N ω / Real.sqrt (tailUncondVar X P N)) atTop
      (fun ω ↦ gaussianReal 0 (NNReal.mk (v ω) (hv_nn ω))) (⨆ n, ℱ n) (m₀ := m₀) P ∧
      (∀ {Z : Ω' → ℝ}, (∀ᵐ ω ∂P, 0 < v ω) → HasLaw Z (gaussianReal 0 1) P' →
        @TendstoMixing ℕ Ω Ω' ℝ _ _
          (fun N ω ↦ T_tail N ω / Real.sqrt (tailPredictableQuadVar X ℱ P N ω))
          atTop Z (⨆ n, ℱ n) m₀ mΩ' P P') := by
  have hst := hX.tendstoStablyKernel_of_condLindeberg hT_meas hT_lim hs_pos hv_nn hv_m hV_prob
    (hL.isCondLindebergTail hX)
  refine ⟨hst, fun {Z} hv_pos hZ ↦ ?_⟩
  let D : ℕ → Ω → ℝ := fun N ω ↦
    Real.sqrt (tailPredictableQuadVar X ℱ P N ω / tailUncondVar X P N)
  let DLim : Ω → ℝ := fun ω ↦ Real.sqrt (v ω)
  have hV_aem (N : ℕ) : AEMeasurable (tailPredictableQuadVar X ℱ P N) P := by
    rw [tailPredictableQuadVar_eq_infiniteRowPredictableQuadVar]
    exact (hX.infiniteArray.summable_and_integrable_infiniteRowPredictableQuadVar
      N).2.1.aemeasurable
  have hD_aem (N : ℕ) : AEMeasurable (D N) P := ((hV_aem N).div_const _).sqrt
  have hDL_m : Measurable[⨆ n, ℱ n] DLim := Real.continuous_sqrt.measurable.comp hv_m
  have hD_prob : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun N ↦ P.real {ω | ε ≤ |D N ω - DLim ω|}) atTop (𝓝 0) := by
    intro ε hε
    have hsqrt_ineq (a b : ℝ) (hb : 0 ≤ b) : |Real.sqrt a - Real.sqrt b| ≤ Real.sqrt |a - b| := by
      rcases le_or_gt a 0 with ha | ha
      · rw [Real.sqrt_eq_zero_of_nonpos ha, zero_sub, abs_neg, abs_of_nonneg (Real.sqrt_nonneg b)]
        exact Real.sqrt_le_sqrt (by rw [abs_of_nonpos (by linarith)]; linarith)
      · rcases le_total a b with hab | hba
        · have hs : Real.sqrt a ≤ Real.sqrt b := Real.sqrt_le_sqrt hab
          rw [abs_of_nonpos (sub_nonpos.mpr hs), neg_sub, abs_of_nonpos (sub_nonpos.mpr hab),
            neg_sub]
          have hsq : (Real.sqrt b - Real.sqrt a) ^ 2 ≤ b - a := by
            rw [sub_sq, Real.sq_sqrt hb, Real.sq_sqrt ha.le]
            have hp : Real.sqrt a ^ 2 ≤ Real.sqrt b * Real.sqrt a :=
              by rw [sq]; exact mul_le_mul_of_nonneg_right hs (Real.sqrt_nonneg a)
            rw [Real.sq_sqrt ha.le] at hp; linarith
          exact Real.le_sqrt_of_sq_le hsq
        · have hs : Real.sqrt b ≤ Real.sqrt a := Real.sqrt_le_sqrt hba
          rw [abs_of_nonneg (sub_nonneg.mpr hs), abs_of_nonneg (sub_nonneg.mpr hba)]
          have hsq : (Real.sqrt a - Real.sqrt b) ^ 2 ≤ a - b := by
            rw [sub_sq, Real.sq_sqrt ha.le, Real.sq_sqrt hb]
            have hp : Real.sqrt b ^ 2 ≤ Real.sqrt a * Real.sqrt b :=
              by rw [sq]; exact mul_le_mul_of_nonneg_right hs (Real.sqrt_nonneg b)
            rw [Real.sq_sqrt hb] at hp; linarith
          exact Real.le_sqrt_of_sq_le hsq
    refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun N ↦ measureReal_mono fun ω hω ↦ ?_)
      (hV_prob (ε ^ 2) (sq_pos_of_pos hε))
    simp only [Set.mem_ofPred_eq, D, DLim] at hω ⊢
    have h1 := hω.trans (hsqrt_ineq _ _ (hv_nn ω))
    have h2 := pow_le_pow_left₀ hε.le h1 2
    rwa [Real.sq_sqrt (abs_nonneg _)] at h2
  have hmix0 := @div_gaussianReal_std_mixing ℕ Ω Ω'
    (fun N ω ↦ T_tail N ω / Real.sqrt (tailUncondVar X P N)) D atTop _ Z v hv_nn DLim
    (⨆ n, ℱ n) m₀ mΩ' P _ P' _ hst hD_aem hDL_m
    (hv_pos.mono fun ω hω ↦ (Real.sqrt_pos.mpr hω).ne')
    (.of_forall fun ω ↦ (Real.sq_sqrt (hv_nn ω)).symm) hD_prob hZ
  obtain ⟨hst_div, hZ_aem⟩ := @tendstoMixing_iff ℕ Ω Ω' ℝ _ _ _ atTop Z (⨆ n, ℱ n) m₀ mΩ' P P'
    |>.mp hmix0
  obtain ⟨hmInf, hdiv_aem, hκp, hκm, hdiv_lim⟩ :=
    @tendstoStablyKernel_iff ℕ Ω ℝ _ _ _ atTop _ (⨆ n, ℱ n) m₀ P |>.mp hst_div
  have hae_eq_ev : ∀ᶠ N in atTop,
      (fun ω ↦ (T_tail N ω / Real.sqrt (tailUncondVar X P N)) / D N ω) =ᵐ[P]
        fun ω ↦ T_tail N ω / Real.sqrt (tailPredictableQuadVar X ℱ P N ω) :=
    hs_pos.mono fun N hN_pos ↦ by
      have hV_nn : ∀ᵐ ω ∂P, 0 ≤ tailPredictableQuadVar X ℱ P N ω := by
        have hall : ∀ᵐ ω ∂P, ∀ j, 0 ≤ (P[fun ω' ↦ X (N + j) ω' ^ 2 | ℱ (N + j)]) ω :=
          ae_all_iff.mpr fun j ↦ condExp_nonneg (ae_of_all _ fun _ ↦ sq_nonneg _)
        exact hall.mono fun ω hω ↦ by rw [tailPredictableQuadVar_def]; exact tsum_nonneg hω
      filter_upwards [hV_nn] with ω hω
      dsimp only [D]
      rw [div_div, mul_comm (Real.sqrt (tailUncondVar X P N)), Real.sqrt_div hω,
        div_mul_cancel₀ _ (Real.sqrt_pos.mpr hN_pos).ne']
  refine (@tendstoMixing_iff ℕ Ω Ω' ℝ _ _ _ atTop Z (⨆ n, ℱ n) m₀ mΩ' P P').mpr
    ⟨(@tendstoStablyKernel_iff ℕ Ω ℝ _ _ _ atTop _ (⨆ n, ℱ n) m₀ P).mpr
      ⟨hmInf, fun N ↦ (hT_meas N).div (hV_aem N).sqrt, hκp, hκm, fun f hf h ↦ ?_⟩, hZ_aem⟩
  refine (hdiv_lim f hf h).congr' (hae_eq_ev.mono fun N hN_ae ↦ ?_)
  have hce : P[fun ω' ↦ h ((T_tail N ω' / Real.sqrt (tailUncondVar X P N)) / D N ω') | ⨆ n, ℱ n]
      =ᵐ[P] P[fun ω' ↦ h (T_tail N ω' / Real.sqrt (tailPredictableQuadVar X ℱ P N ω')) |
        ⨆ n, ℱ n] :=
    condExp_congr_ae (hN_ae.mono fun ω hω ↦ by dsimp only at hω ⊢; rw [hω])
  exact integral_congr_ae (hce.mono fun ω hω ↦ by dsimp only at hω ⊢; rw [hω])

/-- Specialization of
`IsTailSumMartingaleDiffSeq.tendstoStablyKernel_and_mixing_of_uncondLindeberg` to the martingale
tail differences `(ℱ.limitProcess S P ω - S N ω) / √(V_N^2(ω))`. -/
theorem IsTailSumMartingaleDiffSeq.tendstoMixing_limitProcess_of_uncondLindeberg
    {Ω' : Type*} [mΩ' : MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {X : ℕ → Ω → ℝ} {ℱ : Filtration ℕ m₀} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : IsTailSumMartingaleDiffSeq X ℱ P)
    (hs_pos : ∀ᶠ N in atTop, 0 < tailUncondVar X P N)
    {v : Ω → ℝ} (hv_nn : ∀ ω, 0 ≤ v ω) (hv_pos : ∀ᵐ ω ∂P, 0 < v ω)
    (hv_m : Measurable[⨆ n, ℱ n] v)
    (hV_prob : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun N ↦ P.real {ω | ε ≤ |tailPredictableQuadVar X ℱ P N ω /
        tailUncondVar X P N - v ω|}) atTop (𝓝 0))
    (hL : IsUncondLindebergTail X P)
    {Z : Ω' → ℝ} (hZ : HasLaw Z (gaussianReal 0 1) P') :
    let S : ℕ → Ω → ℝ := fun m ω ↦ ∑ j ∈ Finset.range m, X j ω
    @TendstoMixing ℕ Ω Ω' ℝ _ _
      (fun N ω ↦ (ℱ.limitProcess S P ω - S N ω) /
        Real.sqrt (tailPredictableQuadVar X ℱ P N ω))
      atTop Z (⨆ n, ℱ n) m₀ mΩ' P P' := by
  intro S
  have hX1 := (isTailSumMartingaleDiffSeq_iff.mp hX).1
  have hT_meas (N : ℕ) : AEMeasurable (fun ω ↦ ℱ.limitProcess S P ω - S N ω) P :=
    ((Filtration.stronglyMeasurable_limitProcess.mono (iSup_le ℱ.le)).sub
      (Finset.stronglyMeasurable_fun_sum _ fun j _ ↦ (hX1 j).1.mono (ℱ.le (j + 1)))).aemeasurable
  exact (hX.tendstoStablyKernel_and_mixing_of_uncondLindeberg (P' := P') hT_meas
    (fun N ↦ (hX.tendsto_tail_limitProcess N).2.1) hs_pos hv_nn hv_m hV_prob hL).2 hv_pos hZ

end TailSumStableCLT

/-! ### 3. `[Nontrivial]` Harmonic-Step Rademacher Tail-Sum Martingale Witness -/

section TailSumWitnesses

private lemma rademacher_coord_sq_ae_tail (j : ℕ) :
    ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ ↦ TauCeti.Probability.rademacherMeasure),
      (ω j) ^ 2 = 1 :=
  (TauCeti.Probability.ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure
    (measurePreserving_eval_infinitePi
      (fun _ : ℕ ↦ TauCeti.Probability.rademacherMeasure) j).map_eq).mono
    fun _ hω ↦ by rcases hω with h | h <;> simp [h]

/-- **Non-vacuity Rademacher harmonic-step tail-sum martingale witness on `(ℕ → ℝ)`**: independent
Rademacher harmonic increments `X j ω = ((j : ℝ) + 1)⁻¹ * ω j` on `Measure.infinitePi (fun _ ↦
rademacherMeasure)` satisfy `IsTailSumMartingaleDiffSeq` and `IsUncondLindebergTail`, with strictly
positive tail variances `s_N^2 = ∑' j, ((N + j : ℝ) + 1)⁻¹ ^ 2 ≥ ((N : ℝ) + 2)⁻¹`, and both
`(S_∞ - S_N) / √(s_N^2)` and `(S_∞ - S_N) / √(V_N^2)` converge `(⨆ n, ℱ n)`-stably / mixing to
`gaussianReal 0 1`. -/
theorem exists_tailSumMartingaleDiffSeq_rademacher_witness :
    Nontrivial (ℕ → ℝ) ∧ Nontrivial ℝ ∧
      ∃ (P : ProbabilityMeasure (ℕ → ℝ)) (ℱ : Filtration ℕ inferInstance)
        (X : ℕ → (ℕ → ℝ) → ℝ),
        (∀ j, ∃ ω₁ ω₂ : ℕ → ℝ, X j ω₁ ≠ X j ω₂) ∧
        IsTailSumMartingaleDiffSeq X ℱ (P : Measure (ℕ → ℝ)) ∧
        IsUncondLindebergTail X (P : Measure (ℕ → ℝ)) ∧
        (∀ N, 0 < tailUncondVar X (P : Measure (ℕ → ℝ)) N) ∧
        @TendstoMixing ℕ (ℕ → ℝ) ℝ ℝ _ _
          (fun N ω ↦
            (ℱ.limitProcess (fun m ω' ↦ ∑ j ∈ Finset.range m, X j ω') (P : Measure (ℕ → ℝ)) ω -
              ∑ j ∈ Finset.range N, X j ω) /
              Real.sqrt (tailPredictableQuadVar X ℱ (P : Measure (ℕ → ℝ)) N ω))
          atTop (id : ℝ → ℝ) (⨆ n, ℱ n) inferInstance Real.measurableSpace
          (P : Measure (ℕ → ℝ)) (gaussianReal 0 1) := by
  let ρ : Measure ℝ := TauCeti.Probability.rademacherMeasure
  let P : ProbabilityMeasure (ℕ → ℝ) := ⟨Measure.infinitePi fun _ : ℕ ↦ ρ, inferInstance⟩
  let P₀ : Measure (ℕ → ℝ) := (P : Measure (ℕ → ℝ))
  let ξ₀ : ℕ → (ℕ → ℝ) → ℝ := fun j ω ↦ ω j
  have hξ₀_sm (j : ℕ) : StronglyMeasurable (ξ₀ j) := (measurable_pi_apply j).stronglyMeasurable
  have hind : iIndepFun ξ₀ P₀ :=
    iIndepFun_infinitePi (P := fun _ : ℕ ↦ ρ) (X := fun _ (x : ℝ) ↦ x) fun _ ↦ measurable_id
  have hmp (j : ℕ) : MeasurePreserving (ξ₀ j) P₀ ρ :=
    measurePreserving_eval_infinitePi (fun _ : ℕ ↦ ρ) j
  let ℱnat : Filtration ℕ inferInstance := Filtration.natural ξ₀ hξ₀_sm
  let ℱ : Filtration ℕ inferInstance :=
    { seq := fun j ↦ match j with | 0 => ⊥ | j + 1 => ℱnat j
      mono' := fun i j hij ↦ by
        cases i with
        | zero => exact bot_le
        | succ i =>
          cases j with
          | zero => omega
          | succ j => exact ℱnat.mono (Nat.le_of_succ_le_succ hij)
      le' := fun j ↦ by cases j with | zero => exact bot_le | succ j => exact ℱnat.le j }
  let w : ℕ → ℝ := fun j ↦ ((j : ℝ) + 1)⁻¹
  let X : ℕ → (ℕ → ℝ) → ℝ := fun j ω ↦ w j * ξ₀ j ω
  have hw_pos (j : ℕ) : 0 < w j := by dsimp [w]; positivity
  have hξ₀_int (j : ℕ) : Integrable (ξ₀ j) P₀ :=
    (integrable_map_measure measurable_id.aestronglyMeasurable
      (measurable_pi_apply j).aemeasurable).mp
      ((hmp j).map_eq ▸ TauCeti.Probability.integrable_rademacherMeasure _)
  have hξ₀_mean (j : ℕ) : ∫ ω, ξ₀ j ω ∂P₀ = 0 := by
    have hm := integral_map (μ := P₀) (φ := ξ₀ j) (measurable_pi_apply j).aemeasurable
      (f := fun u : ℝ ↦ u) measurable_id.aestronglyMeasurable
    rw [(hmp j).map_eq] at hm
    exact hm.symm.trans TauCeti.Probability.integral_id_rademacherMeasure
  have hξ₀_sq (j : ℕ) : ∀ᵐ ω ∂P₀, ξ₀ j ω ^ 2 = 1 := rademacher_coord_sq_ae_tail j
  have hX_int_sq (j : ℕ) : ∫ ω, X j ω ^ 2 ∂P₀ = w j ^ 2 := by
    have hae : (fun ω ↦ X j ω ^ 2) =ᵐ[P₀] fun _ ↦ w j ^ 2 :=
      (hξ₀_sq j).mono fun ω hω ↦ by simp only [X, mul_pow, hω, mul_one]
    rw [integral_congr_ae hae, integral_const, probReal_univ, smul_eq_mul, one_mul]
  have hw2_sum : Summable (fun j : ℕ ↦ w j ^ 2) := by
    have hp : Summable (fun n : ℕ ↦ ((n : ℝ) ^ 2)⁻¹) :=
      (Real.summable_nat_pow_inv (p := 2)).mpr one_lt_two
    have hp_shift := (summable_nat_add_iff 1).mpr hp
    refine hp_shift.congr fun j ↦ ?_
    dsimp only [w]; rw [inv_pow]
    exact congrArg Inv.inv (by push_cast; ring)
  have htail_mds : IsTailSumMartingaleDiffSeq X ℱ P₀ := by
    rw [isTailSumMartingaleDiffSeq_iff]
    refine ⟨fun j ↦ ?_, by simpa only [hX_int_sq] using hw2_sum⟩
    have hsm1 : StronglyMeasurable[ℱ (j + 1)] (ξ₀ j) :=
      ((comap_measurable (ξ₀ j)).mono (le_iSup₂ (f := fun i (_ : i ≤ j) ↦
        MeasurableSpace.comap (ξ₀ i) inferInstance) j le_rfl) le_rfl).stronglyMeasurable
    have hξ₀_mem : MemLp (ξ₀ j) 2 P₀ :=
      (memLp_two_iff_integrable_sq (hξ₀_sm j).aestronglyMeasurable).mpr
        ((integrable_const (1 : ℝ)).congr ((hξ₀_sq j).mono fun _ h ↦ h.symm))
    have hcond : P₀[ξ₀ j | ℱ j] =ᵐ[P₀] 0 := by
      cases j with
      | zero => change P₀[ξ₀ 0 | ⊥] =ᵐ[P₀] 0; rw [condExp_bot, hξ₀_mean 0]; rfl
      | succ j =>
        change P₀[ξ₀ (j + 1) | ℱnat j] =ᵐ[P₀] 0
        refine (iIndepFun.condExp_natural_ae_eq_of_lt hξ₀_sm hind
          (Nat.lt_succ_self j)).trans ?_
        simp only [hξ₀_mean (j + 1)]; rfl
    refine ⟨hsm1.const_mul _, hξ₀_mem.const_mul _, (hξ₀_int j).const_mul _, ?_⟩
    filter_upwards [condExp_smul (μ := P₀) (w j) (ξ₀ j) (ℱ j), hcond] with ω h1 h2
    simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h1 h2
    change P₀[w j • ξ₀ j | ℱ j] ω = 0; rw [h1, h2, mul_zero]
  -- Lower bound `tailUncondVar X P₀ N ≥ ((N : ℝ) + 2)⁻¹` via telescoping.
  have hs_lower (N : ℕ) : ((N : ℝ) + 2)⁻¹ ≤ tailUncondVar X P₀ N := by
    rw [tailUncondVar_def]
    simp_rw [hX_int_sq]
    have hsum_N : Summable (fun j : ℕ ↦ w (N + j) ^ 2) :=
      hw2_sum.comp_injective (add_right_injective N)
    let tele : ℕ → ℝ := fun j ↦
      (((N + j : ℕ) : ℝ) + 2)⁻¹ - (((N + (j + 1) : ℕ) : ℝ) + 2)⁻¹
    have htele_le (j : ℕ) : tele j ≤ w (N + j) ^ 2 := by
      dsimp only [tele, w]
      have ha : (0 : ℝ) < ((N + j : ℕ) : ℝ) + 1 := by positivity
      have hb : (0 : ℝ) < ((N + j : ℕ) : ℝ) + 2 := by positivity
      have hhc : ((N + (j + 1) : ℕ) : ℝ) + 2 = (((N + j : ℕ) : ℝ) + 2) + 1 := by push_cast; ring
      rw [hhc, inv_sub_inv hb.ne' (by positivity), inv_pow]
      have hnum : (((N + j : ℕ) : ℝ) + 2 + 1) - (((N + j : ℕ) : ℝ) + 2) = 1 := by ring
      rw [hnum, one_div, inv_le_inv₀ (by positivity) (by positivity)]
      nlinarith
    have hpart (m : ℕ) : ∑ j ∈ Finset.range m, tele j =
        ((N : ℝ) + 2)⁻¹ - (((N + m : ℕ) : ℝ) + 2)⁻¹ := by
      induction m with
      | zero => simp
      | succ m ih => rw [Finset.sum_range_succ, ih]; dsimp only [tele]; ring
    have hpart_lim : Tendsto (fun m : ℕ ↦ ∑ j ∈ Finset.range m, tele j) atTop
        (𝓝 ((N : ℝ) + 2)⁻¹) := by
      simp_rw [hpart]
      have h0 : Tendsto (fun m : ℕ ↦ (((N + m : ℕ) : ℝ) + 2)⁻¹) atTop (𝓝 0) := by
        refine tendsto_inv_atTop_zero.comp ?_
        have hcast :
            (fun m : ℕ ↦ (((N + m : ℕ) : ℝ) + 2)) = fun m : ℕ ↦ (m : ℝ) + ((N : ℝ) + 2) := by
          ext m; push_cast; ring
        rw [hcast]
        exact tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
      simpa only [sub_zero] using (tendsto_const_nhds (x := ((N : ℝ) + 2)⁻¹)).sub h0
    exact le_of_tendsto hpart_lim (.of_forall fun m ↦
      (Finset.sum_le_sum fun j _ ↦ htele_le j).trans
        (hsum_N.sum_le_tsum (Finset.range m) fun j _ ↦ sq_nonneg _))
  have hs_pos (N : ℕ) : 0 < tailUncondVar X P₀ N :=
    lt_of_lt_of_le (by positivity) (hs_lower N)
  have hV_ae (N : ℕ) : tailPredictableQuadVar X ℱ P₀ N =ᵐ[P₀] fun _ ↦ tailUncondVar X P₀ N := by
    have hall : ∀ᵐ ω ∂P₀, ∀ j,
        (P₀[fun ω' ↦ X (N + j) ω' ^ 2 | ℱ (N + j)]) ω = w (N + j) ^ 2 := ae_all_iff.mpr fun j ↦ by
      have hsq : (fun ω' ↦ X (N + j) ω' ^ 2) =ᵐ[P₀] fun _ ↦ w (N + j) ^ 2 :=
        (hξ₀_sq (N + j)).mono fun ω hω ↦ by simp only [X, mul_pow, hω, mul_one]
      filter_upwards [condExp_congr_ae (m := ℱ (N + j)) hsq] with ω hω
      rwa [condExp_const (ℱ.le (N + j))] at hω
    filter_upwards [hall] with ω hω
    rw [tailPredictableQuadVar_def, tailUncondVar_def]
    simp_rw [hω, hX_int_sq]
  have hV_prob : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun N ↦ P₀.real {ω | ε ≤ |tailPredictableQuadVar X ℱ P₀ N ω /
        tailUncondVar X P₀ N - 1|}) atTop (𝓝 0) := fun ε hε ↦
    tendsto_const_nhds.congr fun N ↦ by
      have hcongr : P₀.real {ω | ε ≤ |tailPredictableQuadVar X ℱ P₀ N ω /
          tailUncondVar X P₀ N - 1|} = P₀.real (∅ : Set (ℕ → ℝ)) :=
        measureReal_congr ((hV_ae N).mono fun ω hω ↦ by
          dsimp only at hω ⊢
          rw [Set.mem_ofPred_eq, hω, div_self (hs_pos N).ne', sub_self, abs_zero]
          simp [not_le_of_gt hε])
      rw [hcongr, measureReal_empty]
  have hL : IsUncondLindebergTail X P₀ := by
    rw [isUncondLindebergTail_iff]; intro ε hε
    have hratio_lim : Tendsto (fun N : ℕ ↦ ((N : ℝ) + 1)⁻¹ / Real.sqrt (((N : ℝ) + 2)⁻¹))
        atTop (𝓝 0) := by
      have hle (N : ℕ) : ((N : ℝ) + 1)⁻¹ / Real.sqrt (((N : ℝ) + 2)⁻¹) ≤
          2 * Real.sqrt (((N : ℝ) + 2)⁻¹) := by
        have hN2 : ((N : ℝ) + 2) ≤ 2 * ((N : ℝ) + 1) := by linarith
        have hinv : ((N : ℝ) + 1)⁻¹ ≤ 2 * ((N : ℝ) + 2)⁻¹ := by
          rw [show 2 * ((N : ℝ) + 2)⁻¹ = 2 / ((N : ℝ) + 2) by ring,
            one_div ((N : ℝ) + 1) |>.symm, div_le_div_iff₀ (by positivity) (by positivity)]
          linarith
        have hsp : 0 < Real.sqrt (((N : ℝ) + 2)⁻¹) := Real.sqrt_pos.mpr (by positivity)
        calc ((N : ℝ) + 1)⁻¹ / Real.sqrt (((N : ℝ) + 2)⁻¹)
            ≤ (2 * ((N : ℝ) + 2)⁻¹) / Real.sqrt (((N : ℝ) + 2)⁻¹) :=
              div_le_div_of_nonneg_right hinv hsp.le
          _ = 2 * Real.sqrt (((N : ℝ) + 2)⁻¹) := by
              rw [mul_div_assoc]
              congr 1
              rw [div_eq_iff hsp.ne', Real.mul_self_sqrt (by positivity)]
      have hsqrt0 : Tendsto (fun N : ℕ ↦ 2 * Real.sqrt (((N : ℝ) + 2)⁻¹)) atTop (𝓝 0) := by
        simpa only [mul_zero, Function.comp_def, Real.sqrt_zero] using
          ((Real.continuous_sqrt.tendsto 0).comp (tendsto_inv_atTop_zero.comp
            (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))).const_mul 2
      exact squeeze_zero (fun _ ↦ by positivity) hle hsqrt0
    refine tendsto_const_nhds.congr' ((hratio_lim.eventually (gt_mem_nhds hε)).mono fun N hN ↦ ?_)
    have hset_zero (j : ℕ) :
        P₀ {ω | ε * Real.sqrt (tailUncondVar X P₀ N) < |X (N + j) ω|} = 0 := by
      rw [show {ω | ε * Real.sqrt (tailUncondVar X P₀ N) < |X (N + j) ω|} =
        {ω | ¬ |X (N + j) ω| ≤ ε * Real.sqrt (tailUncondVar X P₀ N)} by ext; simp [not_le]]
      refine ae_iff.mp ?_
      filter_upwards [hξ₀_sq (N + j)] with ω hω
      have h1 : |ξ₀ (N + j) ω| = 1 :=
        (sq_eq_one_iff.mp hω).elim (fun h ↦ by simp [h]) (fun h ↦ by simp [h])
      have hw_le : w (N + j) ≤ ((N : ℝ) + 1)⁻¹ := by
        dsimp only [w]
        exact inv_anti₀ (by positivity) (by push_cast; linarith)
      have hsp : 0 < Real.sqrt (((N : ℝ) + 2)⁻¹) := Real.sqrt_pos.mpr (by positivity)
      have hlt1 : ((N : ℝ) + 1)⁻¹ < ε * Real.sqrt (((N : ℝ) + 2)⁻¹) :=
        (div_lt_iff₀ hsp).mp hN
      have hle2 : ε * Real.sqrt (((N : ℝ) + 2)⁻¹) ≤ ε * Real.sqrt (tailUncondVar X P₀ N) :=
        mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hs_lower N)) hε.le
      rw [show |X (N + j) ω| = w (N + j) by simp [X, abs_mul, abs_of_pos (hw_pos _), h1]]
      linarith
    simp [setIntegral_measure_zero _ (hset_zero _)]
  have hmix := htail_mds.tendstoMixing_limitProcess_of_uncondLindeberg
    (.of_forall hs_pos) (v := fun _ ↦ 1) (fun _ ↦ zero_le_one) (.of_forall fun _ ↦ one_pos)
    (@measurable_const ℝ (ℕ → ℝ) _ (⨆ n, ℱ n) 1) hV_prob hL
    (HasLaw.id (μ := gaussianReal 0 1))
  refine ⟨inferInstance, inferInstance, P, ℱ, X, fun j ↦ ⟨fun _ ↦ 1, fun _ ↦ -1, ?_⟩,
    htail_mds, hL, hs_pos, hmix⟩
  intro heq; dsimp only [X, ξ₀] at heq; linarith [hw_pos j]

end TailSumWitnesses

end ProbabilityTheory
