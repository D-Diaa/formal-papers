module

public import PaperLib.MeasureTheory.OptimalTransport.LinearDerivative.Basic
public import PaperLib.Probability.Control.MeanFieldControl.LionsCalculus

import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Linear Derivative Implies Lions Gradient on 2-Wasserstein Space

This module proves the forward direction of the Carmona–Delarue equivalence between linear (flat)
derivatives and Lions (Wasserstein) $L$-derivatives on `TauCeti.WassersteinSpace 2 E`: if
$F : \mathcal{P}_2(E) \to \mathbb{R}$ admits a jointly continuous linear derivative $f$ whose
spatial Fréchet gradient $D_x f(m, x)$ is jointly continuous with uniform linear growth on bounded
second-moment balls, then $F$ has continuous Lions derivative $D_x f$ on $L^2(\Omega, P; E)$.

## Main declarations

- `MeasureTheory.hasLionsDerivOnSpace_of_hasWassersteinLinearDeriv`:
  linear derivative with continuous, linearly growing spatial gradient implies continuous Lions
  differentiability on `Lp E 2 P`.
-/

@[expose] public section

noncomputable section

open Filter Set Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace MeasureTheory

section LionsForward

private lemma exists_subseq_ae_dominated_of_tendsto_Lp {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] {P : Measure Ω}
    {u : ℕ → Lp E 2 P} {u₀ : Lp E 2 P} (hu : Tendsto u atTop (𝓝 u₀)) :
    ∃ (ms : ℕ → ℕ) (g : Ω → ℝ), StrictMono ms ∧ MemLp g 2 P ∧
      (∀ j, ∀ᵐ ω ∂P, ‖u (ms j) ω - u₀ ω‖ ≤ g ω) ∧
      (∀ᵐ ω ∂P, Tendsto (fun j ↦ u (ms j) ω) atTop (𝓝 (u₀ ω))) := by
  have hnorm : Tendsto (fun k ↦ ‖u k - u₀‖) atTop (𝓝 0) := tendsto_iff_norm_sub_tendsto_zero.1 hu
  obtain ⟨ms, hms, hle⟩ := extraction_forall_of_eventually fun j : ℕ ↦
    (tendsto_order.1 hnorm).2 ((1 / 2 : ℝ) ^ j) (by positivity)
  let δ_mem : ∀ j : ℕ, MemLp (fun ω ↦ ‖u (ms j) ω - u₀ ω‖) 2 P :=
    fun j ↦ ((Lp.memLp (u (ms j))).sub (Lp.memLp u₀)).norm
  let δ : ℕ → Lp ℝ 2 P := fun j ↦ (δ_mem j).toLp (fun ω ↦ ‖u (ms j) ω - u₀ ω‖)
  have hδ_enorm : ∀ j : ℕ, ‖δ j‖ₑ ≤ ((2 : ℝ≥0∞)⁻¹) ^ j := fun j ↦ by
    rw [Lp.eNorm_toLp]
    have h1 : eLpNorm (fun ω ↦ ‖u (ms j) ω - u₀ ω‖) 2 P = eLpNorm (u (ms j) - u₀) 2 P :=
      eLpNorm_congr_eNorm_ae (δ_mem j).aestronglyMeasurable
        (Lp.aestronglyMeasurable (u (ms j) - u₀))
        ((Lp.coeFn_sub (u (ms j)) u₀).mono fun ω hω ↦ by
          rw [eNorm_norm, hω]; rfl)
    rw [h1, ← Lp.eNorm_def]
    calc ‖u (ms j) - u₀‖ₑ = ENNReal.ofReal ‖u (ms j) - u₀‖ := (ofReal_norm _).symm
      _ ≤ ENNReal.ofReal ((1 / 2 : ℝ) ^ j) := ENNReal.ofReal_le_ofReal (hle j).le
      _ = ((2 : ℝ≥0∞)⁻¹) ^ j := by
          rw [ENNReal.ofReal_pow (by positivity), one_div, ENNReal.ofReal_inv_of_pos two_pos,
            ENNReal.ofReal_ofNat]
  have htsum_ne : ∑' j, ‖δ j‖ₑ ≠ ∞ :=
    ne_top_of_le_ne_top
      (by rw [ENNReal.tsum_geometric, ENNReal.one_sub_inv_two, inv_inv]; exact ENNReal.ofNat_ne_top)
      (tsum_le_tsum hδ_enorm)
  have hae_sum : ∀ᵐ ω ∂P, HasSum (fun j ↦ δ j ω) ((∑' j, δ j : Lp ℝ 2 P) ω) :=
    Lp.hasSum_coeFn_tsum htsum_ne
  have hae_δ : ∀ j, ∀ᵐ ω ∂P, δ j ω = ‖u (ms j) ω - u₀ ω‖ := fun j ↦ (δ_mem j).coeFn_toLp
  refine ⟨ms, fun ω ↦ ((∑' j, δ j : Lp ℝ 2 P) ω), hms, Lp.memLp _, ?_, ?_⟩
  · intro j
    filter_upwards [hae_sum, ae_all_iff.2 hae_δ] with ω hsum hδ_eq
    rw [← hδ_eq j]
    exact hsum.summable.le_tsum j (fun k _ ↦ by rw [hδ_eq k]; exact norm_nonneg _)
      |>.trans_eq hsum.tsum_eq
  · filter_upwards [hae_sum, ae_all_iff.2 hae_δ] with ω hsum hδ_eq
    have hzero : Tendsto (fun j ↦ ‖u (ms j) ω - u₀ ω‖) atTop (𝓝 0) :=
      hsum.summable.tendsto_atTop_zero.congr fun j ↦ hδ_eq j
    rwa [tendsto_iff_norm_sub_tendsto_zero]

private lemma memLp_dxf_of_linear_growth {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [StandardBorelSpace E]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {Dxf : TauCeti.WassersteinSpace 2 E → E → E}
    (hDxf_cont : Continuous (Function.uncurry Dxf))
    (hgrowth : ∀ R : ℝ, ∃ C : ℝ, ∀ m : TauCeti.WassersteinSpace 2 E, ∀ x : E,
      ∫ y, ‖y‖ ^ 2 ∂((m : ProbabilityMeasure E) : Measure E) ≤ R → ‖Dxf m x‖ ≤ C * (1 + ‖x‖))
    (m : TauCeti.WassersteinSpace 2 E) {X : Ω → E} (hX : MemLp X 2 P) :
    MemLp (fun ω ↦ Dxf m (X ω)) 2 P := by
  obtain ⟨C, hC⟩ := hgrowth (∫ y, ‖y‖ ^ 2 ∂((m : ProbabilityMeasure E) : Measure E))
  refine (((memLp_const (1 : ℝ)).add hX.norm).const_mul (max 0 C)).mono'
    ((hDxf_cont.comp (continuous_const.prodMk continuous_id)).comp_aestronglyMeasurable
      hX.aestronglyMeasurable)
    (.of_forall fun ω ↦
      (hC m (X ω) le_rfl).trans (mul_le_mul_of_nonneg_right (le_max_right 0 C) (by positivity)))

private lemma integral_norm_sq_wassersteinLawOfLp {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    (P : Measure Ω) [IsProbabilityMeasure P] (θ : Lp E 2 P) :
    ∫ y : E, ‖y‖ ^ 2 ∂((PaperLib.ProbabilityTheory.wassersteinLawOfLp P θ : ProbabilityMeasure E) :
      Measure E) = ‖θ‖ ^ 2 := by
  rw [PaperLib.ProbabilityTheory.wassersteinLawOfLp_toMeasure,
    integral_map (f := fun y : E ↦ ‖y‖ ^ 2) (Lp.aestronglyMeasurable θ).aemeasurable
      ((continuous_pow 2).comp continuous_norm).aestronglyMeasurable,
    (real_inner_self_eq_norm_sq θ).symm, L2.inner_def]
  exact integral_congr_ae (.of_forall fun ω ↦ (real_inner_self_eq_norm_sq (θ ω)).symm)

private lemma tendsto_dxf_toLp {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [StandardBorelSpace E]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {Dxf : TauCeti.WassersteinSpace 2 E → E → E}
    (hDxf_cont : Continuous (Function.uncurry Dxf))
    (hgrowth : ∀ R : ℝ, ∃ C : ℝ, ∀ m : TauCeti.WassersteinSpace 2 E, ∀ x : E,
      ∫ y, ‖y‖ ^ 2 ∂((m : ProbabilityMeasure E) : Measure E) ≤ R → ‖Dxf m x‖ ≤ C * (1 + ‖x‖))
    {mseq : ℕ → TauCeti.WassersteinSpace 2 E} {m₀ : TauCeti.WassersteinSpace 2 E}
    (hm_lim : Tendsto mseq atTop (𝓝 m₀))
    {R : ℝ} (hR : ∀ n, ∫ y, ‖y‖ ^ 2 ∂((mseq n : ProbabilityMeasure E) : Measure E) ≤ R)
    {θseq : ℕ → Lp E 2 P} {θ₀ : Lp E 2 P} (hθ_lim : Tendsto θseq atTop (𝓝 θ₀)) :
    Tendsto
      (fun n ↦ (memLp_dxf_of_linear_growth hDxf_cont hgrowth (mseq n) (Lp.memLp (θseq n))).toLp
        (fun ω ↦ Dxf (mseq n) (θseq n ω)))
      atTop
      (𝓝 ((memLp_dxf_of_linear_growth hDxf_cont hgrowth m₀ (Lp.memLp θ₀)).toLp
        (fun ω ↦ Dxf m₀ (θ₀ ω)))) := by
  let hmem_n := fun n ↦ memLp_dxf_of_linear_growth hDxf_cont hgrowth (mseq n) (Lp.memLp (θseq n))
  let hmem_0 := memLp_dxf_of_linear_growth hDxf_cont hgrowth m₀ (Lp.memLp θ₀)
  obtain ⟨C, hC⟩ := hgrowth (max R (∫ y, ‖y‖ ^ 2 ∂((m₀ : ProbabilityMeasure E) : Measure E)))
  let C' := max 0 C; have hC'_nn : 0 ≤ C' := le_max_left 0 C
  refine tendsto_of_subseq_tendsto fun ns hns ↦ ?_
  obtain ⟨ms, g, hms, hg_lp, hθ_dom, hθ_ae⟩ :=
    exists_subseq_ae_dominated_of_tendsto_Lp (hθ_lim.comp hns)
  let dom : Ω → ℝ := fun ω ↦ 2 * C' * (1 + ‖θ₀ ω‖ + g ω)
  have hdom_lp : MemLp dom 2 P :=
    (((memLp_const (1 : ℝ)).add (Lp.memLp θ₀).norm).add hg_lp).const_mul (2 * C')
  refine ⟨ms, tendsto_Lp_of_dominated_ae (fun j ↦ hmem_n (ns (ms j))) hmem_0 hdom_lp ?_ ?_⟩
  · intro j; filter_upwards [hθ_dom j] with ω hω
    have hg_nn : 0 ≤ g ω := (norm_nonneg _).trans hω
    have htri : ‖θseq (ns (ms j)) ω‖ ≤ ‖θ₀ ω‖ + g ω :=
      (norm_le_insert' _ _).trans (add_le_add_right hω _)
    have h1 : ‖Dxf (mseq (ns (ms j))) (θseq (ns (ms j)) ω)‖ ≤ C' * (1 + ‖θ₀ ω‖ + g ω) :=
      (hC _ _ ((hR (ns (ms j))).trans (le_max_left _ _))).trans <|
        (mul_le_mul_of_nonneg_right (le_max_right 0 C) (by positivity)).trans
          (mul_le_mul_of_nonneg_left (by linarith) hC'_nn)
    have h2 : ‖Dxf m₀ (θ₀ ω)‖ ≤ C' * (1 + ‖θ₀ ω‖ + g ω) :=
      (hC m₀ (θ₀ ω) (le_max_right _ _)).trans <|
        (mul_le_mul_of_nonneg_right (le_max_right 0 C) (by positivity)).trans
          (mul_le_mul_of_nonneg_left (by linarith) hC'_nn)
    exact (norm_sub_le _ _).trans (by dsimp [dom]; linarith)
  · filter_upwards [hθ_ae] with ω hω
    exact (hDxf_cont.tendsto (m₀, θ₀ ω)).comp
      ((hm_lim.comp (hns.comp hms.tendsto_atTop)).prodMk_nhds hω)

section Forward

variable {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
  [StandardBorelSpace E]

/-- **Linear derivative implies Lions/Wasserstein gradient**: if $F : \mathcal{P}_2(E) \to
\mathbb{R}$ has a linear derivative $f$ that is jointly continuous on $\mathcal{P}_2(E) \times E$
with continuous spatial Fr\'echet gradient $D_x f(m, x)$ having at most linear growth in $x$
uniformly on bounded second-moment balls of $\mathcal{P}_2(E)$, then $F$ has continuous Lions
derivative $D_x f$ on $L^2(\Omega, P; E)$. -/
theorem hasLionsDerivOnSpace_of_hasWassersteinLinearDeriv (P : Measure Ω) [IsProbabilityMeasure P]
    {F : TauCeti.WassersteinSpace 2 E → ℝ} {f : TauCeti.WassersteinSpace 2 E → E → ℝ}
    {Dxf : TauCeti.WassersteinSpace 2 E → E → E}
    (hF : HasWassersteinLinearDeriv F f)
    (hf_cont : Continuous (Function.uncurry f))
    (hDxf : ∀ m : TauCeti.WassersteinSpace 2 E, ∀ x : E,
      HasFDerivAt (f m) (innerSL ℝ (Dxf m x)) x)
    (hDxf_cont : Continuous (Function.uncurry Dxf))
    (hgrowth : ∀ R : ℝ, ∃ C : ℝ, ∀ m : TauCeti.WassersteinSpace 2 E, ∀ x : E,
      ∫ y, ‖y‖ ^ 2 ∂((m : ProbabilityMeasure E) : Measure E) ≤ R → ‖Dxf m x‖ ≤ C * (1 + ‖x‖)) :
    PaperLib.ProbabilityTheory.HasLionsDerivOnSpace P F Dxf ∧
      ∃ hmem : ∀ θ : Lp E 2 P,
        MemLp (fun ω ↦ Dxf (PaperLib.ProbabilityTheory.wassersteinLawOfLp P θ) (θ ω)) 2 P,
        Continuous (fun θ : Lp E 2 P ↦ (hmem θ).toLp
          (fun ω ↦ Dxf (PaperLib.ProbabilityTheory.wassersteinLawOfLp P θ) (θ ω))) := by
  let hmem : ∀ θ : Lp E 2 P,
      MemLp (fun ω ↦ Dxf (PaperLib.ProbabilityTheory.wassersteinLawOfLp P θ) (θ ω)) 2 P :=
    fun θ ↦ memLp_dxf_of_linear_growth hDxf_cont hgrowth
      (PaperLib.ProbabilityTheory.wassersteinLawOfLp P θ) (Lp.memLp θ)
  let G : Lp E 2 P → Lp E 2 P := fun θ ↦
    (hmem θ).toLp (fun ω ↦ Dxf (PaperLib.ProbabilityTheory.wassersteinLawOfLp P θ) (θ ω))
  have hG_cont : Continuous G := by
    rw [continuous_iff_seqContinuous]; intro θseq θ₀ hθ_lim
    obtain ⟨R, hR⟩ := (((continuous_pow 2).comp continuous_norm).continuousAt.tendsto.comp
      hθ_lim).bddAbove_range
    refine tendsto_dxf_toLp (R := R) hDxf_cont hgrowth
      ((PaperLib.ProbabilityTheory.continuous_wassersteinLawOfLp P).continuousAt.tendsto.comp
        hθ_lim)
      (fun n ↦ ?_) hθ_lim
    change ∫ y, ‖y‖ ^ 2 ∂((PaperLib.ProbabilityTheory.wassersteinLawOfLp P (θseq n) :
      ProbabilityMeasure E) : Measure E) ≤ R
    rw [integral_norm_sq_wassersteinLawOfLp]; exact hR ⟨n, rfl⟩
  refine ⟨fun θ ↦ ⟨hmem θ, ?_⟩, hmem, hG_cont⟩
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  let μ₀ := PaperLib.ProbabilityTheory.wassersteinLawOfLp P θ
  let H_mem : ∀ (η : Lp E 2 P) (s t : ℝ),
      MemLp (fun ω ↦ Dxf (wassersteinConvexComb s μ₀
        (PaperLib.ProbabilityTheory.wassersteinLawOfLp P (θ + η))) (θ ω + t • η ω)) 2 P :=
    fun η s t ↦ memLp_dxf_of_linear_growth hDxf_cont hgrowth
      (wassersteinConvexComb s μ₀ (PaperLib.ProbabilityTheory.wassersteinLawOfLp P (θ + η)))
      ((Lp.memLp θ).add ((Lp.memLp η).const_smul t))
  let H : Lp E 2 P → ℝ → ℝ → Lp E 2 P := fun η s t ↦
    (H_mem η s t).toLp (fun ω ↦ Dxf (wassersteinConvexComb s μ₀
      (PaperLib.ProbabilityTheory.wassersteinLawOfLp P (θ + η))) (θ ω + t • η ω))
  have hunif_H : ∀ ε > 0, ∃ δ > 0, ∀ η : Lp E 2 P, ‖η‖ < δ →
      ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖H η s t - G θ‖ ≤ ε := by
    intro ε hε; by_contra! hbad
    choose ηn hηn_norm sn hsn tn htn hgt using fun n : ℕ ↦
      hbad (1 / ((n : ℝ) + 1)) (by positivity)
    have hηn_lim : Tendsto ηn atTop (𝓝 0) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero (fun _ ↦ by simp) (fun n ↦ by simpa using (hηn_norm n).le) ?_
      simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    have hθt_eq : ∀ n, H (ηn n) (sn n) (tn n) =
        (memLp_dxf_of_linear_growth hDxf_cont hgrowth
          (wassersteinConvexComb (sn n) μ₀ (PaperLib.ProbabilityTheory.wassersteinLawOfLp P (θ +
            ηn n)))
          (Lp.memLp (θ + tn n • ηn n))).toLp
        (fun ω ↦ Dxf (wassersteinConvexComb (sn n) μ₀
          (PaperLib.ProbabilityTheory.wassersteinLawOfLp P (θ + ηn n))) ((θ + tn n • ηn n) ω)) :=
            fun n ↦ by
      rw [Lp.ext_iff]
      filter_upwards [(H_mem (ηn n) (sn n) (tn n)).coeFn_toLp,
        (memLp_dxf_of_linear_growth hDxf_cont hgrowth
          (wassersteinConvexComb (sn n) μ₀ (PaperLib.ProbabilityTheory.wassersteinLawOfLp P (θ +
            ηn n)))
          (Lp.memLp (θ + tn n • ηn n))).coeFn_toLp,
        Lp.coeFn_add θ (tn n • ηn n), Lp.coeFn_smul (tn n) (ηn n)] with ω h1 h2 hadd hsmul
      rw [h1, h2]; dsimp only [Pi.add_apply, Pi.smul_apply] at hadd hsmul ⊢; rw [hadd, hsmul]
    have hθt_lim : Tendsto (fun n ↦ θ + tn n • ηn n) atTop (𝓝 θ) := by
      have htn_lim : Tendsto (fun n ↦ tn n • ηn n) atTop (𝓝 0) := by
        rw [tendsto_iff_norm_sub_tendsto_zero]
        refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
          (tendsto_iff_norm_sub_tendsto_zero.1 hηn_lim)
        simp only [sub_zero, norm_smul, Real.norm_eq_abs, abs_of_nonneg (htn n).1]
        exact mul_le_of_le_one_left (norm_nonneg _) (htn n).2
      simpa using tendsto_const_nhds.add htn_lim
    have hlaw_lim : Tendsto
        (fun n ↦ PaperLib.ProbabilityTheory.wassersteinLawOfLp P (θ + ηn n)) atTop (𝓝 μ₀) :=
      (PaperLib.ProbabilityTheory.continuous_wassersteinLawOfLp P).continuousAt.tendsto.comp
        (by simpa using tendsto_const_nhds.add hηn_lim)
    have hm_lim : Tendsto
        (fun n ↦ wassersteinConvexComb (sn n) μ₀
          (PaperLib.ProbabilityTheory.wassersteinLawOfLp P (θ + ηn n))) atTop (𝓝 μ₀) := by
      rw [Metric.tendsto_atTop] at hlaw_lim ⊢
      intro r hr; obtain ⟨N, hN⟩ := hlaw_lim r hr
      refine ⟨N, fun n hn ↦ (sq_lt_sq₀ dist_nonneg hr.le).1 ?_⟩
      calc dist (wassersteinConvexComb (sn n) μ₀
              (PaperLib.ProbabilityTheory.wassersteinLawOfLp P (θ + ηn n))) μ₀ ^ 2
          ≤ sn n * dist (PaperLib.ProbabilityTheory.wassersteinLawOfLp P (θ + ηn n)) μ₀ ^ 2 :=
            dist_wassersteinConvexComb_left_sq_le (hsn n) _ _
        _ ≤ 1 * dist (PaperLib.ProbabilityTheory.wassersteinLawOfLp P (θ + ηn n)) μ₀ ^ 2 :=
            mul_le_mul_of_nonneg_right (hsn n).2 (sq_nonneg _)
        _ < r ^ 2 := by
            rw [one_mul]
            exact sq_lt_sq' (by linarith [dist_nonneg (x :=
              PaperLib.ProbabilityTheory.wassersteinLawOfLp P (θ + ηn n)) (y := μ₀)]) (hN n hn)
    have hR_bdd : ∀ n, ∫ y, ‖y‖ ^ 2 ∂((wassersteinConvexComb (sn n) μ₀
        (PaperLib.ProbabilityTheory.wassersteinLawOfLp P (θ +
          ηn n)) : ProbabilityMeasure E) : Measure E) ≤
        (‖θ‖ + 1) ^ 2 := fun n ↦ by
      rw [integral_wassersteinConvexComb (hsn n)
          (PaperLib.ProbabilityTheory.memLp_norm_of_wassersteinSpace _).integrable_sq
          (PaperLib.ProbabilityTheory.memLp_norm_of_wassersteinSpace _).integrable_sq,
        integral_norm_sq_wassersteinLawOfLp, integral_norm_sq_wassersteinLawOfLp]
      have hη1 : ‖ηn n‖ ≤ 1 := (hηn_norm n).le.trans
        (div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by positivity))
      have hsq_le : ‖θ + ηn n‖ ^ 2 ≤ (‖θ‖ + 1) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) ((norm_add_le _ _).trans (by linarith)) 2
      have hθ_le : ‖θ‖ ^ 2 ≤ (‖θ‖ + 1) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (by linarith) 2
      nlinarith [(hsn n).1, (hsn n).2]
    have hH_lim' : Tendsto (fun n ↦ H (ηn n) (sn n) (tn n)) atTop (𝓝 (G θ)) :=
      (tendsto_dxf_toLp (R := (‖θ‖ + 1) ^ 2) hDxf_cont hgrowth hm_lim hR_bdd hθt_lim).congr
        fun n ↦ (hθt_eq n).symm
    obtain ⟨N, hN⟩ := eventually_atTop.1
      ((tendsto_order.1 (tendsto_iff_norm_sub_tendsto_zero.1 hH_lim')).2 ε hε)
    exact not_lt_of_ge (hN N le_rfl).le (hgt N)
  rw [Asymptotics.isLittleO_iff]; intro ε hε
  obtain ⟨δ, hδ, hH_le⟩ := hunif_H ε hε
  filter_upwards [Metric.ball_mem_nhds (0 : Lp E 2 P) hδ] with η hη_ball
  have hη_norm : ‖η‖ < δ := by simpa using Metric.mem_ball.1 hη_ball
  let ν := PaperLib.ProbabilityTheory.wassersteinLawOfLp P (θ + η)
  have hF_diff := (hF μ₀ ν).2.2
  have hinner_G : (innerSL ℝ (G θ)) η = ∫ ω, ⟪Dxf μ₀ (θ ω), η ω⟫ ∂P := by
    rw [innerSL_apply_apply, L2.inner_def]
    exact integral_congr_ae ((hmem θ).coeFn_toLp.mono fun ω hω ↦ by dsimp only; rw [hω])
  have hs_bound : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      |(∫ x, f (wassersteinConvexComb s μ₀ ν) x ∂((ν : ProbabilityMeasure E) : Measure E) -
          ∫ x, f (wassersteinConvexComb s μ₀ ν) x ∂((μ₀ : ProbabilityMeasure E) : Measure E)) -
        ∫ ω, ⟪Dxf μ₀ (θ ω), η ω⟫ ∂P| ≤ ε * ‖η‖ := by
    intro s hs
    let μ_s := wassersteinConvexComb s μ₀ ν
    have hf_meas : ∀ ρ : Measure E, AEStronglyMeasurable (f μ_s) ρ := fun _ ↦
      (hf_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
    have hint_P1 : Integrable (fun ω ↦ f μ_s ((θ + η) ω)) P :=
      (integrable_map_measure (hf_meas _) (Lp.aestronglyMeasurable (θ + η)).aemeasurable).1 <| by
        simpa [ν, PaperLib.ProbabilityTheory.wassersteinLawOfLp_toMeasure] using
          hF.integrable_right μ₀ ν hs
    have hint_P0 : Integrable (fun ω ↦ f μ_s (θ ω)) P :=
      (integrable_map_measure (hf_meas _) (Lp.aestronglyMeasurable θ).aemeasurable).1 <| by
        simpa [μ₀, PaperLib.ProbabilityTheory.wassersteinLawOfLp_toMeasure] using
          hF.integrable_left μ₀ ν hs
    have hexp_diff :
        ∫ x, f μ_s x ∂((ν : ProbabilityMeasure E) : Measure E) -
          ∫ x, f μ_s x ∂((μ₀ : ProbabilityMeasure E) : Measure E) =
        ∫ ω, (f μ_s (θ ω + η ω) - f μ_s (θ ω)) ∂P := by
      rw [PaperLib.ProbabilityTheory.wassersteinLawOfLp_toMeasure,
        PaperLib.ProbabilityTheory.wassersteinLawOfLp_toMeasure,
        integral_map (Lp.aestronglyMeasurable (θ + η)).aemeasurable (hf_meas _),
        integral_map (Lp.aestronglyMeasurable θ).aemeasurable (hf_meas _),
        ← integral_sub hint_P1 hint_P0]
      exact integral_congr_ae ((Lp.coeFn_add θ η).mono fun ω hω ↦ by
        dsimp only [Pi.add_apply] at hω ⊢; rw [hω])
    have hftc_pt : ∀ ω : Ω,
        f μ_s (θ ω + η ω) - f μ_s (θ ω) =
          ∫ t in (0 : ℝ)..1, ⟪Dxf μ_s (θ ω + t • η ω), η ω⟫ := fun ω ↦ by
      have hd : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
          HasDerivAt (fun t : ℝ ↦ f μ_s (θ ω + t • η ω))
            ⟪Dxf μ_s (θ ω + t • η ω), η ω⟫ t := fun t _ ↦ by
        have hline : HasDerivAt (fun r : ℝ ↦ θ ω + r • η ω) (η ω) t := by
          simpa using ((hasDerivAt_id t).smul_const (η ω)).const_add (θ ω)
        simpa [Function.comp_def, innerSL_apply_apply] using
          (hDxf μ_s (θ ω + t • η ω)).comp_hasDerivAt t hline
      have hcont_t : Continuous (fun t : ℝ ↦ ⟪Dxf μ_s (θ ω + t • η ω), η ω⟫) :=
        Continuous.inner
          (hDxf_cont.comp (continuous_const.prodMk
            (continuous_const.add (continuous_id.smul continuous_const)))) continuous_const
      simpa using (intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        (hcont_t.intervalIntegrable 0 1)).symm
    obtain ⟨C_s, hC_s⟩ := hgrowth (∫ y, ‖y‖ ^ 2 ∂((μ_s : ProbabilityMeasure E) : Measure E))
    let C_s' := max 0 C_s
    have : IsFiniteMeasure (volume.restrict (Set.uIoc (0 : ℝ) 1)) :=
      ⟨by rw [Measure.restrict_apply_univ, Set.uIoc_of_le zero_le_one, Real.volume_Ioc]
          exact ENNReal.ofReal_lt_top⟩
    have hprod_int : Integrable
        (Function.uncurry fun (t : ℝ) (ω : Ω) ↦ ⟪Dxf μ_s (θ ω + t • η ω), η ω⟫)
        ((volume.restrict (Set.uIoc (0 : ℝ) 1)).prod P) := by
      have h1 : AEStronglyMeasurable (fun q : ℝ × Ω ↦ θ q.2)
          ((volume.restrict (Set.uIoc (0 : ℝ) 1)).prod P) := (Lp.aestronglyMeasurable θ).comp_snd
      have h2 : AEStronglyMeasurable (fun q : ℝ × Ω ↦ η q.2)
          ((volume.restrict (Set.uIoc (0 : ℝ) 1)).prod P) := (Lp.aestronglyMeasurable η).comp_snd
      have hmeas_prod : AEStronglyMeasurable
          (Function.uncurry fun (t : ℝ) (ω : Ω) ↦ ⟪Dxf μ_s (θ ω + t • η ω), η ω⟫)
          ((volume.restrict (Set.uIoc (0 : ℝ) 1)).prod P) :=
        AEStronglyMeasurable.inner
          (hDxf_cont.comp_aestronglyMeasurable
            (aestronglyMeasurable_const.prodMk
              (h1.add (measurable_fst.aestronglyMeasurable.smul h2)))) h2
      have hdom_P : Integrable (fun ω : Ω ↦ C_s' * (1 + ‖θ ω‖ + ‖η ω‖) * ‖η ω‖) P :=
        ((Lp.memLp η).norm.integrable_mul
          ((((memLp_const (1 : ℝ)).add (Lp.memLp θ).norm).add (Lp.memLp η).norm).const_mul
            C_s')).congr (.of_forall fun _ ↦ by dsimp; ring)
      have hae_Ioc : ∀ᵐ q : ℝ × Ω ∂((volume.restrict (Set.uIoc (0 : ℝ) 1)).prod P),
          q.1 ∈ Set.Icc (0 : ℝ) 1 :=
        QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_fst <| by
          filter_upwards [ae_restrict_mem measurableSet_uIoc] with t ht
          rw [Set.uIoc_of_le zero_le_one] at ht; exact Set.Ioc_subset_Icc_self ht
      refine (hdom_P.comp_snd (volume.restrict (Set.uIoc (0 : ℝ) 1))).mono' hmeas_prod
        (hae_Ioc.mono fun q hq ↦ ?_)
      dsimp only [Function.uncurry]
      calc ‖⟪Dxf μ_s (θ q.2 + q.1 • η q.2), η q.2⟫‖
          ≤ ‖Dxf μ_s (θ q.2 + q.1 • η q.2)‖ * ‖η q.2‖ := norm_inner_le_norm _ _
        _ ≤ C_s * (1 + ‖θ q.2 + q.1 • η q.2‖) * ‖η q.2‖ :=
            mul_le_mul_of_nonneg_right (hC_s μ_s _ le_rfl) (norm_nonneg _)
        _ ≤ C_s' * (1 + ‖θ q.2 + q.1 • η q.2‖) * ‖η q.2‖ :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (le_max_right 0 C_s) (by positivity)) (norm_nonneg _)
        _ ≤ C_s' * (1 + ‖θ q.2‖ + ‖η q.2‖) * ‖η q.2‖ := by
            refine mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left ?_ (le_max_left 0 C_s)) (norm_nonneg _)
            have hnorm_add : ‖θ q.2 + q.1 • η q.2‖ ≤ ‖θ q.2‖ + ‖η q.2‖ := by
              refine (norm_add_le _ _).trans (add_le_add_right ?_ _)
              rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hq.1]
              exact mul_le_of_le_one_left (norm_nonneg _) hq.2
            linarith
    have hII_t : IntervalIntegrable
        (fun t ↦ ∫ ω, ⟪Dxf μ_s (θ ω + t • η ω), η ω⟫ ∂P) volume 0 1 :=
      intervalIntegrable_iff.2 hprod_int.integral_prod_left
    rw [hexp_diff, show ∫ ω, (f μ_s (θ ω + η ω) - f μ_s (θ ω)) ∂P =
        ∫ t in (0 : ℝ)..1, ∫ ω, ⟪Dxf μ_s (θ ω + t • η ω), η ω⟫ ∂P by
          simp_rw [hftc_pt]; exact (intervalIntegral_integral_swap hprod_int).symm,
      show ∫ ω, ⟪Dxf μ₀ (θ ω), η ω⟫ ∂P = ∫ _ in (0 : ℝ)..1, ∫ ω, ⟪Dxf μ₀ (θ ω), η ω⟫ ∂P by
        simp [intervalIntegral.integral_const],
      ← intervalIntegral.integral_sub hII_t intervalIntegrable_const]
    have hpt_t : ∀ t ∈ Set.uIoc (0 : ℝ) 1,
        ‖(∫ ω, ⟪Dxf μ_s (θ ω + t • η ω), η ω⟫ ∂P) - ∫ ω, ⟪Dxf μ₀ (θ ω), η ω⟫ ∂P‖ ≤ ε * ‖η‖ := by
      intro t ht; rw [Set.uIoc_of_le zero_le_one] at ht
      have hL2_eq : (∫ ω, ⟪Dxf μ_s (θ ω + t • η ω), η ω⟫ ∂P) - ∫ ω, ⟪Dxf μ₀ (θ ω), η ω⟫ ∂P =
          ⟪H η s t - G θ, η⟫ := by
        rw [L2.inner_def]
        have hint1 : Integrable (fun ω ↦ ⟪Dxf μ_s (θ ω + t • η ω), η ω⟫) P :=
          (L2.integrable_inner (H η s t) η).congr
            ((H_mem η s t).coeFn_toLp.mono fun ω hω ↦ by dsimp only [H]; rw [hω])
        have hint0 : Integrable (fun ω ↦ ⟪Dxf μ₀ (θ ω), η ω⟫) P :=
          (L2.integrable_inner (G θ) η).congr
            ((hmem θ).coeFn_toLp.mono fun ω hω ↦ by dsimp only [G]; rw [hω])
        rw [← integral_sub hint1 hint0]
        refine integral_congr_ae ?_
        filter_upwards [(H_mem η s t).coeFn_toLp, (hmem θ).coeFn_toLp,
          Lp.coeFn_sub (H η s t) (G θ)] with ω h1 h0 hsub
        dsimp only [Pi.sub_apply] at hsub ⊢; rw [hsub, h1, h0, inner_sub_left]
      rw [hL2_eq]
      exact (norm_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_right (hH_le η hη_norm s hs t (Set.Ioc_subset_Icc_self ht))
          (norm_nonneg _))
    simpa [Real.norm_eq_abs] using intervalIntegral.norm_integral_le_of_norm_le_const hpt_t
  have hconst_s : (innerSL ℝ (G θ)) η = ∫ _ in (0 : ℝ)..1, ∫ ω, ⟪Dxf μ₀ (θ ω), η ω⟫ ∂P := by
    rw [hinner_G]; simp [intervalIntegral.integral_const]
  rw [PaperLib.ProbabilityTheory.wassersteinLift_apply,
    PaperLib.ProbabilityTheory.wassersteinLift_apply]
  change ‖F ν - F μ₀ - (innerSL ℝ (G θ)) η‖ ≤ ε * ‖η‖
  rw [hF_diff, hconst_s,
    ← intervalIntegral.integral_sub (hF.intervalIntegrable μ₀ ν) intervalIntegrable_const]
  have hnorm_s := intervalIntegral.norm_integral_le_of_norm_le_const (C := ε * ‖η‖)
    (f := fun s ↦ (∫ x, f (wassersteinConvexComb s μ₀ ν) x
          ∂((ν : ProbabilityMeasure E) : Measure E) -
        ∫ x, f (wassersteinConvexComb s μ₀ ν) x ∂((μ₀ : ProbabilityMeasure E) : Measure E)) -
      ∫ ω, ⟪Dxf μ₀ (θ ω), η ω⟫ ∂P)
    (fun s hs ↦ by
      rw [Set.uIoc_of_le zero_le_one] at hs
      rw [Real.norm_eq_abs]; exact hs_bound s (Set.Ioc_subset_Icc_self hs))
  simpa using hnorm_s

end Forward

end LionsForward

end MeasureTheory
