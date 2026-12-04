module

public import PaperLib.Probability.Diffusion.ErgodicFellerMartingale

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Prod
import PaperLib.Analysis.LaplaceTransform.LerchLaplaceUniqueness
import PaperLib.Probability.Diffusion.FellerResolventUniqueness
import PaperLib.Probability.Diffusion.FellerScaleTransform

/-!
# Detailed-Balance Reversibility for 1D Ergodic Feller Diffusions

Proves under standard Lean axioms that the canonical Feller diffusion path law family
`PaperLib.ProbabilityTheory.ergodicDiffusionPathLaw b σ` associated with any ergodic
one-dimensional diffusion coefficient pair `(b, σ)` (`IsErgodicDiffusionCoeff b σ`) has transition
kernels reversible with respect to `diffusionInvariantMeasure b (fun y ↦ σ y ^ 2)` and therefore
forms a `ProbabilityTheory.IsReversibleDiffusionPathFamily b σ`.

The proof proceeds via:
1. **Wronskian Green-resolvent symmetry**: for every natural-scale speed function `w` and `λ > 0`,
   the symmetric Green kernel `(y, z) ↦ ψ_↓(max y z) ψ_↑(min y z)` yields symmetry of
   `fellerGreenResolvent w λ K` with respect to `w.measure` by Fubini's theorem.
2. **Laplace-transform uniqueness (Lerch)**: transferring to natural scale via `scaleOrderIso`,
   the functions `t ↦ ∫ f₁(x) E_x[f₂(ω_t)] dπ(x)` and `t ↦ ∫ f₂(x) E_x[f₁(ω_t)] dπ(x)` for
   `f₁, f₂ ∈ C_c(ℝ)` have identical Laplace transforms for all `λ > 0` (by
   `laplace_expectation_eq_fellerGreenResolvent` and Green-resolvent symmetry), hence coincide for
   all `t ≥ 0` by `eq_of_laplace_eq_of_continuousOn`.
3. **Detailed-balance extension**: monotone tent approximations extend symmetry from `C_c × C_c` to
   open rectangles `Ioo a₁ b₁ ×ˢ Ioo a₂ b₂`, and the π–λ theorem
   (`Measure.ext_of_generateFrom_of_iUnion`) concludes `(π ⊗ₘ κ_t).map Prod.swap = π ⊗ₘ κ_t`.

## Main declarations

* `PaperLib.ProbabilityTheory.isReversible_diffusionPathTransitionKernel_ergodic`
* `PaperLib.ProbabilityTheory.isReversibleDiffusionPathFamily_ergodicDiffusionPathLaw`

## References

* W. Feller, *Diffusion Processes in One Dimension*, Trans. Amer. Math. Soc. 77 (1954), 1–31.
* K. Itô and H. P. McKean, *Diffusion Processes and their Sample Paths*, Springer, 1996.
* D. Revuz and M. Yor, *Continuous Martingales and Brownian Motion*, 3rd ed., Springer, 1999.

* `\label{sec:reversible-diffusion-realization}`: module overview.
* `\label{thm:reversible-diffusion-realization}`:
  `isReversible_diffusionPathTransitionKernel_ergodic`,
  `isReversibleDiffusionPathFamily_ergodicDiffusionPathLaw`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal ProbabilityTheory

namespace PaperLib.ProbabilityTheory

section Reversibility

/-- Symmetry of the Wronskian Green resolvent `fellerGreenResolvent w lam K` with respect to the
speed measure `w.measure` on compactly supported continuous functions. -/
private lemma integral_mul_fellerGreenResolvent_symm {w : StieltjesFunction ℝ} (hw : StrictMono w)
    {lam K : ℝ} (hlam : 0 < lam) (_hK : 0 ≤ K) {g₁ g₂ : ℝ → ℝ}
    (hg₁_cont : Continuous g₁) (hg₂_cont : Continuous g₂)
    (hg₁_supp : ∀ z, K < |z| → g₁ z = 0) (hg₂_supp : ∀ z, K < |z| → g₂ z = 0) :
    ∫ y, g₁ y * fellerGreenResolvent w lam K g₂ y ∂w.measure =
      ∫ y, g₂ y * fellerGreenResolvent w lam K g₁ y ∂w.measure := by
  let L : ℝ := -K - 1
  let U : ℝ := K + 1
  let c : ℝ := (∫ y, (fellerEigenPhi w lam y)⁻¹ ^ 2)⁻¹
  let ψd := fellerPsiDown w lam
  let ψu := fellerPsiUp w lam
  obtain ⟨hψd_cont, _, _, _⟩ := hasFellerGen_fellerPsiDown_and_antitone hw hlam
  obtain ⟨hψu_cont, _, _, _⟩ := hasFellerGen_fellerPsiUp_and_monotone hw hlam
  let μ : Measure ℝ := w.measure.restrict (Ioc L U)
  have hμ_fin : IsFiniteMeasure μ := ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioc_lt_top⟩
  let ker : ℝ × ℝ → ℝ := fun p ↦
    if p.2 ≤ p.1 then ψd p.1 * ψu p.2 else ψu p.1 * ψd p.2
  have hker_symm (y z : ℝ) : ker (y, z) = ker (z, y) := by
    dsimp [ker]
    rcases lt_trichotomy y z with hlt | rfl | hgt
    · simp [not_le.mpr hlt, hlt.le, mul_comm]
    · simp
    · simp [hgt.le, not_le.mpr hgt, mul_comm]
  have hker_meas : Measurable ker :=
    Measurable.ite (measurableSet_le measurable_snd measurable_fst)
      ((hψd_cont.measurable.comp measurable_fst).mul (hψu_cont.measurable.comp measurable_snd))
      ((hψu_cont.measurable.comp measurable_fst).mul (hψd_cont.measurable.comp measurable_snd))
  have hker_bdd : ∃ Mk, ∀ p ∈ Ioc L U ×ˢ Ioc L U, |ker p| ≤ Mk := by
    obtain ⟨Md, hMd⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (hψd_cont.continuousOn (s := Icc L U))
    obtain ⟨Mu, hMu⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (hψu_cont.continuousOn (s := Icc L U))
    refine ⟨max Md 0 * max Mu 0, fun p hp ↦ ?_⟩
    have hp1 : p.1 ∈ Icc L U := Ioc_subset_Icc_self hp.1
    have hp2 : p.2 ∈ Icc L U := Ioc_subset_Icc_self hp.2
    dsimp [ker]; split_ifs
    · rw [abs_mul]
      exact mul_le_mul
        ((Real.norm_eq_abs (ψd p.1) ▸ hMd p.1 hp1).trans (le_max_left _ _))
        ((Real.norm_eq_abs (ψu p.2) ▸ hMu p.2 hp2).trans (le_max_left _ _))
        (abs_nonneg _) (le_max_right _ _)
    · rw [abs_mul, mul_comm]
      exact mul_le_mul
        ((Real.norm_eq_abs (ψd p.2) ▸ hMd p.2 hp2).trans (le_max_left _ _))
        ((Real.norm_eq_abs (ψu p.1) ▸ hMu p.1 hp1).trans (le_max_left _ _))
        (abs_nonneg _) (le_max_right _ _)
  have hrewrite {f₁ f₂ : ℝ → ℝ} (hf₁_cont : Continuous f₁) (hf₂_cont : Continuous f₂)
      (hf₁_supp : ∀ z, K < |z| → f₁ z = 0) :
      ∫ y, f₁ y * fellerGreenResolvent w lam K f₂ y ∂w.measure =
        c * ∫ y, (∫ z, f₁ y * f₂ z * ker (y, z) ∂μ) ∂μ := by
    have hzero_out : ∀ y ∉ Ioc L U, f₁ y * fellerGreenResolvent w lam K f₂ y = 0 := fun y hy ↦ by
      have hyK : K < |y| := by
        by_contra hle; push Not at hle
        exact hy ⟨by dsimp [L]; linarith [(abs_le.mp hle).1],
          by dsimp [U]; linarith [(abs_le.mp hle).2]⟩
      rw [hf₁_supp y hyK, zero_mul]
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hzero_out]
    change ∫ y, f₁ y * fellerGreenResolvent w lam K f₂ y ∂μ = _
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioc fun y hy ↦ ?_
    have hyL : -K - 1 ≤ y := hy.1.le
    have hyU : y ≤ K + 1 := hy.2
    rw [fellerGreenResolvent_apply]
    simp only [hyL, hyU, ↓reduceIte]
    have hsplit : Ioc L U = Ioc L y ∪ Ioc y U := (Ioc_union_Ioc_eq_Ioc hyL hyU).symm
    have hdisj : Disjoint (Ioc L y) (Ioc y U) := Ioc_disjoint_Ioc_of_le le_rfl
    have hker_int : Integrable (fun z ↦ f₁ y * f₂ z * ker (y, z)) μ := by
      obtain ⟨Mk, hMk⟩ := hker_bdd
      obtain ⟨M₂, hM₂⟩ := isCompact_Icc.exists_bound_of_continuousOn
        (hf₂_cont.continuousOn (s := Icc L U))
      refine Integrable.of_bound
        ((measurable_const.mul hf₂_cont.measurable).mul
          (hker_meas.comp (measurable_const.prodMk measurable_id))).aestronglyMeasurable
        (|f₁ y| * max M₂ 0 * max Mk 0) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with z hz
      rw [Real.norm_eq_abs, abs_mul, abs_mul]
      exact mul_le_mul (mul_le_mul_of_nonneg_left
        ((Real.norm_eq_abs (f₂ z) ▸ hM₂ z (Ioc_subset_Icc_self hz)).trans
          (le_max_left _ _)) (abs_nonneg _))
        ((hMk (y, z) ⟨hy, hz⟩).trans (le_max_left _ _)) (abs_nonneg _)
        (mul_nonneg (abs_nonneg _) (le_max_right _ _))
    have hsum : ∫ z, f₁ y * f₂ z * ker (y, z) ∂μ =
        (∫ z in Ioc L y, f₁ y * f₂ z * ker (y, z) ∂w.measure) +
          ∫ z in Ioc y U, f₁ y * f₂ z * ker (y, z) ∂w.measure := by
      change ∫ z in Ioc L U, f₁ y * f₂ z * ker (y, z) ∂w.measure = _
      rw [hsplit, setIntegral_union hdisj measurableSet_Ioc
        (IntegrableOn.mono_set hker_int (Ioc_subset_Ioc_right hyU))
        (IntegrableOn.mono_set hker_int (Ioc_subset_Ioc_left hyL))]
    rw [hsum]
    have h1 : ∫ z in Ioc L y, f₁ y * f₂ z * ker (y, z) ∂w.measure =
        f₁ y * ψd y * ∫ z in Ioc L y, ψu z * f₂ z ∂w.measure := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioc fun z hz ↦ ?_
      dsimp [ker]; simp only [hz.2, ↓reduceIte]; ring
    have h2 : ∫ z in Ioc y U, f₁ y * f₂ z * ker (y, z) ∂w.measure =
        f₁ y * ψu y * ∫ z in Ioc y U, ψd z * f₂ z ∂w.measure := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioc fun z hz ↦ ?_
      dsimp [ker]; simp only [not_le.mpr hz.1, ↓reduceIte]; ring
    rw [h1, h2]; dsimp [c, L, U, ψd, ψu]; ring
  rw [hrewrite hg₁_cont hg₂_cont hg₁_supp, hrewrite hg₂_cont hg₁_cont hg₂_supp]
  congr 1
  have hprod_int : Integrable (fun p : ℝ × ℝ ↦ g₁ p.1 * g₂ p.2 * ker p) (μ.prod μ) := by
    obtain ⟨Mk, hMk⟩ := hker_bdd
    obtain ⟨M₁, hM₁⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (hg₁_cont.continuousOn (s := Icc L U))
    obtain ⟨M₂, hM₂⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (hg₂_cont.continuousOn (s := Icc L U))
    refine Integrable.of_bound
      (((hg₁_cont.measurable.comp measurable_fst).mul
        (hg₂_cont.measurable.comp measurable_snd)).mul hker_meas).aestronglyMeasurable
      (max M₁ 0 * max M₂ 0 * max Mk 0) ?_
    have hmem : ∀ᵐ p ∂(μ.prod μ), p ∈ Ioc L U ×ˢ Ioc L U :=
      (Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)).and
        (Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioc))
    filter_upwards [hmem] with p hp
    rw [Real.norm_eq_abs, abs_mul, abs_mul]
    exact mul_le_mul (mul_le_mul
      ((Real.norm_eq_abs (g₁ p.1) ▸ hM₁ p.1 (Ioc_subset_Icc_self hp.1)).trans (le_max_left _ _))
      ((Real.norm_eq_abs (g₂ p.2) ▸ hM₂ p.2 (Ioc_subset_Icc_self hp.2)).trans (le_max_left _ _))
      (abs_nonneg _) (le_max_right _ _))
      ((hMk p hp).trans (le_max_left _ _)) (abs_nonneg _)
      (mul_nonneg (le_max_right _ _) (le_max_right _ _))
  rw [integral_integral_swap hprod_int]
  refine integral_congr_ae (.of_forall fun z ↦ integral_congr_ae (.of_forall fun y ↦ ?_))
  dsimp only
  rw [hker_symm y z]; ring

/-- Compactly supported continuous symmetry of the transition kernel of `ergodicDiffusionPathLaw`
with respect to `diffusionInvariantMeasure`. -/
private lemma integral_mul_transition_symm_cc {b σ : ℝ → ℝ} (h : IsErgodicDiffusionCoeff b σ)
    {t : ℝ} (ht : 0 ≤ t) {f₁ f₂ : ℝ → ℝ} (hf₁_cont : Continuous f₁) (hf₂_cont : Continuous f₂)
    (hf₁_supp : HasCompactSupport f₁) (hf₂_supp : HasCompactSupport f₂) :
    ∫ x, f₁ x * (∫ ω, f₂ (ω t.toNNReal) ∂ergodicDiffusionPathLaw b σ x)
        ∂diffusionInvariantMeasure b (fun y ↦ σ y ^ 2) =
      ∫ x, f₂ x * (∫ ω, f₁ (ω t.toNNReal) ∂ergodicDiffusionPathLaw b σ x)
        ∂diffusionInvariantMeasure b (fun y ↦ σ y ^ 2) := by
  let P := ergodicDiffusionPathLaw b σ
  let a : ℝ → ℝ := fun y ↦ σ y ^ 2
  let u := ergodicScaleStieltjes h
  let v := ergodicSpeedStieltjes h
  have hP := isFellerDiffusion_ergodicDiffusionPathLaw h
  have hZ_pos : 0 < diffusionInvariantZ b a := diffusionInvariantZ_pos h
  suffices hv_eq : ∫ x, f₁ x * (∫ ω, f₂ (ω t.toNNReal) ∂P x) ∂v.measure =
      ∫ x, f₂ x * (∫ ω, f₁ (ω t.toNNReal) ∂P x) ∂v.measure by
    rw [ergodicSpeedStieltjes_measure_eq_smul h, integral_smul_measure, integral_smul_measure,
      ENNReal.toReal_ofReal (by positivity), smul_eq_mul, smul_eq_mul] at hv_eq
    exact mul_left_cancel₀ (mul_ne_zero two_ne_zero hZ_pos.ne') hv_eq
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · simp only [Real.toNNReal_zero]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    have := hP.isProbabilityMeasure x
    have h1 : ∫ ω, f₂ (ω 0) ∂P x = f₂ x := by
      rw [integral_congr_ae ((hP.ae_eval_zero_eq x).mono fun _ hω ↦ congrArg f₂ hω),
        integral_const, probReal_univ, one_smul]
    have h2 : ∫ ω, f₁ (ω 0) ∂P x = f₁ x := by
      rw [integral_congr_ae ((hP.ae_eval_zero_eq x).mono fun _ hω ↦ congrArg f₁ hω),
        integral_const, probReal_univ, one_smul]
    dsimp only; rw [h1, h2, mul_comm]
  let e : ℝ ≃o ℝ := scaleOrderIso u (continuous_ergodicScaleStieltjes h)
    (strictMono_ergodicScaleStieltjes h) (tendsto_ergodicScaleStieltjes_atTop h)
    (tendsto_ergodicScaleStieltjes_atBot h)
  let w : StieltjesFunction ℝ := naturalSpeed e v
  let Q : ℝ → Measure C(ℝ≥0, ℝ) := scaleTransformLaw e P
  have hw_strict : StrictMono w := strictMono_naturalSpeed e (strictMono_ergodicSpeedStieltjes h)
  have hQ : IsFellerDiffusion StieltjesFunction.id w Q :=
    (isFellerDiffusion_iff_naturalScale u v (continuous_ergodicScaleStieltjes h)
      (strictMono_ergodicScaleStieltjes h) (tendsto_ergodicScaleStieltjes_atTop h)
      (tendsto_ergodicScaleStieltjes_atBot h) P).mp hP
  let g₁ : ℝ → ℝ := fun y ↦ f₁ (e.symm y)
  let g₂ : ℝ → ℝ := fun y ↦ f₂ (e.symm y)
  have hg₁_cont : Continuous g₁ := hf₁_cont.comp e.symm.continuous
  have hg₂_cont : Continuous g₂ := hf₂_cont.comp e.symm.continuous
  have hg₁_cs : HasCompactSupport g₁ := hf₁_supp.comp_homeomorph e.symm.toHomeomorph
  have hg₂_cs : HasCompactSupport g₂ := hf₂_supp.comp_homeomorph e.symm.toHomeomorph
  obtain ⟨K₁, hK₁⟩ := (hg₁_cs.isCompact.isBounded).subset_closedBall 0
  obtain ⟨K₂, hK₂⟩ := (hg₂_cs.isCompact.isBounded).subset_closedBall 0
  set K : ℝ := max (max K₁ K₂) 0
  have hK0 : 0 ≤ K := le_max_right _ _
  have hg₁_supp : ∀ z, K < |z| → g₁ z = 0 := fun z hz ↦ by
    by_contra hne
    have hmem : z ∈ Metric.closedBall (0 : ℝ) K₁ := hK₁ (subset_tsupport g₁ hne)
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at hmem
    linarith [le_max_left K₁ K₂, le_max_left (max K₁ K₂) 0]
  have hg₂_supp : ∀ z, K < |z| → g₂ z = 0 := fun z hz ↦ by
    by_contra hne
    have hmem : z ∈ Metric.closedBall (0 : ℝ) K₂ := hK₂ (subset_tsupport g₂ hne)
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at hmem
    linarith [le_max_right K₁ K₂, le_max_left (max K₁ K₂) 0]
  have htransfer {fA fB : ℝ → ℝ} (hfA : Continuous fA) (hfB : Continuous fB) (r : ℝ) :
      ∫ x, fA x * (∫ ω, fB (ω r.toNNReal) ∂P x) ∂v.measure =
        ∫ y, fA (e.symm y) * (∫ ω, fB (e.symm (ω r.toNNReal)) ∂Q y) ∂w.measure := by
    have hwm : w.measure = v.measure.map e := naturalSpeed_measure_eq_map e v
    have hmeas_inner : Measurable (fun y : ℝ ↦ ∫ ω, fB (e.symm (ω r.toNNReal)) ∂Q y) := by
      have hm := measurable_integral_pathLaw hQ.isMarkovPathLawFamily
        (α := Unit) (F := fun p ↦ fB (e.symm (p.2.2 r.toNNReal)))
        ((hfB.comp e.symm.continuous).measurable.comp
          ((continuous_eval_const r.toNNReal).measurable.comp measurable_snd.snd))
      exact hm.comp ((measurable_const (a := ())).prodMk measurable_id)
    have hmap := integral_map (μ := v.measure) (φ := e) e.continuous.measurable.aemeasurable
      (f := fun y : ℝ ↦ fA (e.symm y) * ∫ ω, fB (e.symm (ω r.toNNReal)) ∂Q y)
      ((hfA.comp e.symm.continuous).measurable.mul hmeas_inner).aestronglyMeasurable
    rw [hwm, hmap]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    simp only [OrderIso.symm_apply_apply]
    congr 1
    dsimp only [Q]
    rw [scaleTransformLaw_def, OrderIso.symm_apply_apply,
      integral_map (pathOrderHomeomorph e).continuous.measurable.aemeasurable
        (f := fun ω : C(ℝ≥0, ℝ) ↦ fB (e.symm (ω r.toNNReal)))
        ((hfB.comp e.symm.continuous).comp
          (continuous_eval_const r.toNNReal)).measurable.aestronglyMeasurable]
    refine integral_congr_ae (.of_forall fun ω ↦ ?_)
    simp [pathOrderHomeomorph_def]
  rw [htransfer hf₁_cont hf₂_cont t, htransfer hf₂_cont hf₁_cont t]
  obtain ⟨M₁_raw, hM₁_raw⟩ := hg₁_cs.exists_bound_of_continuous hg₁_cont
  obtain ⟨M₂_raw, hM₂_raw⟩ := hg₂_cs.exists_bound_of_continuous hg₂_cont
  set M₁ := max M₁_raw 0; set M₂ := max M₂_raw 0
  have hM₁ (y : ℝ) : |g₁ y| ≤ M₁ :=
    (show |g₁ y| ≤ M₁_raw by simpa [Real.norm_eq_abs] using hM₁_raw y).trans (le_max_left _ _)
  have hM₂ (y : ℝ) : |g₂ y| ≤ M₂ :=
    (show |g₂ y| ≤ M₂_raw by simpa [Real.norm_eq_abs] using hM₂_raw y).trans (le_max_left _ _)
  have hΦ_props {hA hB : ℝ → ℝ} {MA MB : ℝ} (hMA0 : 0 ≤ MA) (hMB0 : 0 ≤ MB)
      (hhA_cont : Continuous hA) (hhB_cont : Continuous hB)
      (hhA_supp : ∀ z, K < |z| → hA z = 0) (hhB_supp : ∀ z, K < |z| → hB z = 0)
      (hhA_bd : ∀ z, |hA z| ≤ MA) (hhB_bd : ∀ z, |hB z| ≤ MB) :
      Continuous (fun r : ℝ ↦ ∫ y, hA y * (∫ ω, hB (ω r.toNNReal) ∂Q y) ∂w.measure) ∧
      (∀ r : ℝ, |∫ y, hA y * (∫ ω, hB (ω r.toNNReal) ∂Q y) ∂w.measure| ≤
        MA * MB * (w.measure (Icc (-K) K)).toReal) ∧
      (∀ s > 0, ∫ r in Ioi (0 : ℝ), Real.exp (-(s * r)) *
          (∫ y, hA y * (∫ ω, hB (ω r.toNNReal) ∂Q y) ∂w.measure) =
        ∫ y, hA y * fellerGreenResolvent w s K hB y ∂w.measure) := by
    have hdom_y : Integrable (fun y ↦ (Icc (-K) K).indicator (fun _ ↦ MA * MB) y) w.measure :=
      (integrableOn_const (measure_Icc_lt_top.ne)).integrable_indicator measurableSet_Icc
    have hinner_meas (r : ℝ) : Measurable (fun y ↦ ∫ ω, hB (ω r.toNNReal) ∂Q y) := by
      have hm := measurable_integral_pathLaw hQ.isMarkovPathLawFamily
        (α := Unit) (F := fun p ↦ hB (p.2.2 r.toNNReal))
        (hhB_cont.measurable.comp
          ((continuous_eval_const r.toNNReal).measurable.comp measurable_snd.snd))
      exact hm.comp ((measurable_const (a := ())).prodMk measurable_id)
    have hinner_bd (r y : ℝ) : |∫ ω, hB (ω r.toNNReal) ∂Q y| ≤ MB := by
      have := hQ.isProbabilityMeasure y
      simpa [Real.norm_eq_abs, probReal_univ, one_mul] using
        norm_integral_le_of_norm_le_const (μ := Q y) (f := fun ω : C(ℝ≥0, ℝ) ↦ hB (ω r.toNNReal))
          (C := MB) (.of_forall fun ω ↦ (Real.norm_eq_abs _).trans_le (hhB_bd _))
    have hinner_cont (y : ℝ) : Continuous (fun r : ℝ ↦ ∫ ω, hB (ω r.toNNReal) ∂Q y) := by
      have := hQ.isProbabilityMeasure y
      refine continuous_of_dominated
        (fun r ↦ (hhB_cont.comp (continuous_eval_const r.toNNReal)).measurable.aestronglyMeasurable)
        (fun r ↦ .of_forall fun ω ↦ (Real.norm_eq_abs _).trans_le (hhB_bd _))
        (integrable_const MB) (.of_forall fun ω ↦ ?_)
      exact hhB_cont.comp (ω.continuous.comp continuous_real_toNNReal)
    have hy_bd (r y : ℝ) :
        |hA y * ∫ ω, hB (ω r.toNNReal) ∂Q y| ≤ (Icc (-K) K).indicator (fun _ ↦ MA * MB) y := by
      by_cases hy : y ∈ Icc (-K) K
      · rw [indicator_of_mem hy, abs_mul]
        exact mul_le_mul (hhA_bd y) (hinner_bd r y) (abs_nonneg _) hMA0
      · rw [indicator_of_notMem hy]
        have hyK : K < |y| := by
          by_contra hle; push Not at hle; exact hy (abs_le.mp hle)
        rw [hhA_supp y hyK, zero_mul, abs_zero]
    refine ⟨?_, ?_, ?_⟩
    · refine continuous_of_dominated
        (fun r ↦ (hhA_cont.measurable.mul (hinner_meas r)).aestronglyMeasurable)
        (fun r ↦ .of_forall fun y ↦ (Real.norm_eq_abs _).trans_le (hy_bd r y))
        hdom_y (.of_forall fun y ↦ continuous_const.mul (hinner_cont y))
    · intro r
      rw [← Real.norm_eq_abs]
      calc ‖∫ y, hA y * (∫ ω, hB (ω r.toNNReal) ∂Q y) ∂w.measure‖
          ≤ ∫ y, ‖hA y * (∫ ω, hB (ω r.toNNReal) ∂Q y)‖ ∂w.measure :=
            norm_integral_le_integral_norm _
        _ ≤ ∫ y, (Icc (-K) K).indicator (fun _ ↦ MA * MB) y ∂w.measure :=
            integral_mono_of_nonneg (.of_forall fun _ ↦ norm_nonneg _) hdom_y
              (.of_forall fun y ↦ (Real.norm_eq_abs _).trans_le (hy_bd r y))
        _ = MA * MB * (w.measure (Icc (-K) K)).toReal := by
            rw [integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul,
              mul_comm, Measure.real]
    · intro s hs
      let μr : Measure ℝ := volume.restrict (Ioi (0 : ℝ))
      have hmeas_2d : Measurable (Function.uncurry fun (r y : ℝ) ↦
          Real.exp (-(s * r)) * (hA y * ∫ ω, hB (ω r.toNNReal) ∂Q y)) := by
        have hF_meas : Measurable (fun p : ℝ × ℝ ↦ ∫ ω, hB (ω p.1.toNNReal) ∂Q p.2) :=
          measurable_integral_pathLaw hQ.isMarkovPathLawFamily
            (α := ℝ) (F := fun q ↦ hB (q.2.2 q.1.toNNReal))
            (hhB_cont.measurable.comp (continuous_eval.measurable.comp
              (measurable_snd.snd.prodMk (measurable_real_toNNReal.comp measurable_fst))))
        exact ((Real.continuous_exp.comp (continuous_const.mul continuous_fst).neg).measurable).mul
          ((hhA_cont.measurable.comp measurable_snd).mul hF_meas)
      have hexp_int : IntegrableOn (fun r : ℝ ↦ Real.exp (-(s * r))) (Ioi (0 : ℝ)) := by
        have h1 := integrableOn_exp_mul_Ioi (a := -s) (by linarith) 0
        refine h1.congr_fun (fun r _ ↦ ?_) measurableSet_Ioi
        ring_nf
      have hprod_int : Integrable (Function.uncurry fun (r y : ℝ) ↦
          Real.exp (-(s * r)) * (hA y * ∫ ω, hB (ω r.toNNReal) ∂Q y)) (μr.prod w.measure) := by
        have hdom_prod : Integrable (fun p : ℝ × ℝ ↦
            Real.exp (-(s * p.1)) * (Icc (-K) K).indicator (fun _ ↦ MA * MB) p.2)
            (μr.prod w.measure) :=
          hexp_int.mul_prod hdom_y
        refine hdom_prod.mono' hmeas_2d.aestronglyMeasurable (.of_forall fun p ↦ ?_)
        rw [Function.uncurry, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
        exact mul_le_mul_of_nonneg_left (hy_bd p.1 p.2) (Real.exp_pos _).le
      have hswap := integral_integral_swap hprod_int
      have hlhs_eq : ∫ r in Ioi (0 : ℝ), Real.exp (-(s * r)) *
          ∫ y, hA y * (∫ ω, hB (ω r.toNNReal) ∂Q y) ∂w.measure =
          ∫ r, ∫ y, Real.exp (-(s * r)) *
            (hA y * ∫ ω, hB (ω r.toNNReal) ∂Q y) ∂w.measure ∂μr :=
        integral_congr_ae (.of_forall fun r ↦ (integral_const_mul _ _).symm)
      rw [hlhs_eq, hswap]
      refine integral_congr_ae (.of_forall fun y ↦ ?_)
      have hpull : ∫ r in Ioi (0 : ℝ),
          Real.exp (-(s * r)) * (hA y * ∫ ω, hB (ω r.toNNReal) ∂Q y) =
          hA y * ∫ r in Ioi (0 : ℝ), Real.exp (-(s * r)) * ∫ ω, hB (ω r.toNNReal) ∂Q y := by
        rw [← integral_const_mul]
        refine setIntegral_congr_fun measurableSet_Ioi fun r _ ↦ by ring
      dsimp only [μr]
      rw [hpull,
        laplace_expectation_eq_fellerGreenResolvent hw_strict hQ hs hK0 hhB_cont hhB_supp y]
  obtain ⟨hΦ₁_cont, hΦ₁_bd, hΦ₁_lap⟩ :=
    hΦ_props (le_max_right _ _) (le_max_right _ _) hg₁_cont hg₂_cont hg₁_supp hg₂_supp hM₁ hM₂
  obtain ⟨hΦ₂_cont, hΦ₂_bd, hΦ₂_lap⟩ :=
    hΦ_props (le_max_right _ _) (le_max_right _ _) hg₂_cont hg₁_cont hg₂_supp hg₁_supp hM₂ hM₁
  have hexp1 : IntegrableOn (fun r : ℝ ↦ Real.exp (-r)) (Ioi (0 : ℝ)) := by
    have h1 := integrableOn_exp_mul_Ioi (a := (-1 : ℝ)) (by norm_num) 0
    refine h1.congr_fun (fun r _ ↦ ?_) measurableSet_Ioi
    ring_nf
  have hint₁ : IntegrableOn (fun r : ℝ ↦ Real.exp (-(1 * r)) *
      ∫ y, g₁ y * (∫ ω, g₂ (ω r.toNNReal) ∂Q y) ∂w.measure) (Ioi (0 : ℝ)) :=
    (hexp1.const_mul _).mono'
      (((Real.continuous_exp.comp (continuous_const.mul continuous_id).neg).mul
        hΦ₁_cont).measurable.aestronglyMeasurable)
      (.of_forall fun r ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), one_mul, mul_comm]
        exact mul_le_mul_of_nonneg_right (hΦ₁_bd r) (Real.exp_pos _).le)
  have hint₂ : IntegrableOn (fun r : ℝ ↦ Real.exp (-(1 * r)) *
      ∫ y, g₂ y * (∫ ω, g₁ (ω r.toNNReal) ∂Q y) ∂w.measure) (Ioi (0 : ℝ)) :=
    (hexp1.const_mul _).mono'
      (((Real.continuous_exp.comp (continuous_const.mul continuous_id).neg).mul
        hΦ₂_cont).measurable.aestronglyMeasurable)
      (.of_forall fun r ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), one_mul, mul_comm]
        exact mul_le_mul_of_nonneg_right (hΦ₂_bd r) (Real.exp_pos _).le)
  exact eq_of_laplace_eq_of_continuousOn hΦ₁_cont.continuousOn hΦ₂_cont.continuousOn hint₁ hint₂
    (fun s hs ↦ by
      have hs_pos : 0 < s := lt_of_lt_of_le zero_lt_one hs
      rw [hΦ₁_lap s hs_pos, hΦ₂_lap s hs_pos]
      exact integral_mul_fellerGreenResolvent_symm hw_strict hs_pos hK0 hg₁_cont hg₂_cont
        hg₁_supp hg₂_supp) ht_pos

/-- Detailed-balance reversibility of `diffusionPathTransitionKernel` for
`ergodicDiffusionPathLaw b σ` with respect to `diffusionInvariantMeasure b (fun y ↦ σ y ^ 2)`
for every `t ≥ 0`. -/
theorem isReversible_diffusionPathTransitionKernel_ergodic {b σ : ℝ → ℝ}
    (h : IsErgodicDiffusionCoeff b σ) {t : ℝ} (ht : 0 ≤ t) :
    (diffusionPathTransitionKernel (ergodicDiffusionPathLaw b σ) t).IsReversible
      (diffusionInvariantMeasure b (fun y ↦ σ y ^ 2)) := by
  let P := ergodicDiffusionPathLaw b σ
  let a : ℝ → ℝ := fun y ↦ σ y ^ 2
  let π := diffusionInvariantMeasure b a
  let κ := diffusionPathTransitionKernel P t
  have hP := isFellerDiffusion_ergodicDiffusionPathLaw h
  have := isProbabilityMeasure_diffusionInvariantMeasure h
  have := hP.isMarkovPathLawFamily.isMarkovKernel_diffusionPathTransitionKernel t
  have hμ_eq : (π ⊗ₘ κ).map Prod.swap = π ⊗ₘ κ := by
    have hcomp_int (f₁ f₂ : ℝ → ℝ) (hf₁_c : Continuous f₁) (hf₂_c : Continuous f₂)
        (hf₁_cs : HasCompactSupport f₁) (hf₂_cs : HasCompactSupport f₂) :
        ∫ p : ℝ × ℝ, f₁ p.1 * f₂ p.2 ∂((π ⊗ₘ κ).map Prod.swap) =
          ∫ p : ℝ × ℝ, f₁ p.1 * f₂ p.2 ∂(π ⊗ₘ κ) := by
      obtain ⟨M₁, hM₁⟩ := hf₁_cs.exists_bound_of_continuous hf₁_c
      obtain ⟨M₂, hM₂⟩ := hf₂_cs.exists_bound_of_continuous hf₂_c
      have hf₁_le (x : ℝ) : |f₁ x| ≤ max M₁ 0 :=
        (show |f₁ x| ≤ M₁ by simpa [Real.norm_eq_abs] using hM₁ x).trans (le_max_left _ _)
      have hf₂_le (x : ℝ) : |f₂ x| ≤ max M₂ 0 :=
        (show |f₂ x| ≤ M₂ by simpa [Real.norm_eq_abs] using hM₂ x).trans (le_max_left _ _)
      have hprod_c : Continuous (fun p : ℝ × ℝ ↦ f₁ p.1 * f₂ p.2) :=
        (hf₁_c.comp continuous_fst).mul (hf₂_c.comp continuous_snd)
      have hprod_int : Integrable (fun p : ℝ × ℝ ↦ f₁ p.1 * f₂ p.2) (π ⊗ₘ κ) :=
        Integrable.of_bound hprod_c.aestronglyMeasurable (max M₁ 0 * max M₂ 0)
          (.of_forall fun p ↦ by
            rw [Real.norm_eq_abs, abs_mul]
            exact mul_le_mul (hf₁_le p.1) (hf₂_le p.2) (abs_nonneg _) (le_max_right _ _))
      have hswap_int : Integrable (fun p : ℝ × ℝ ↦ f₂ p.1 * f₁ p.2) (π ⊗ₘ κ) :=
        Integrable.of_bound
          ((hf₂_c.comp continuous_fst).mul (hf₁_c.comp continuous_snd)).aestronglyMeasurable
          (max M₂ 0 * max M₁ 0) (.of_forall fun p ↦ by
            rw [Real.norm_eq_abs, abs_mul]
            exact mul_le_mul (hf₂_le p.1) (hf₁_le p.2) (abs_nonneg _) (le_max_right _ _))
      rw [integral_map measurable_swap.aemeasurable hprod_c.aestronglyMeasurable,
        show (fun p : ℝ × ℝ ↦ f₁ p.swap.1 * f₂ p.swap.2) = fun p ↦ f₂ p.1 * f₁ p.2 from
          funext fun _ ↦ mul_comm _ _,
        Measure.integral_compProd hswap_int, Measure.integral_compProd hprod_int]
      have hκ_int (g : ℝ → ℝ) (hg : Continuous g) (x : ℝ) :
          ∫ y, g y ∂κ x = ∫ ω, g (ω t.toNNReal) ∂P x := by
        dsimp [κ]
        rw [diffusionPathTransitionKernel_apply hP.isMarkovPathLawFamily.measurable ht x,
          integral_map (continuous_eval_const t.toNNReal).measurable.aemeasurable
            hg.aestronglyMeasurable]
      simp_rw [integral_const_mul, hκ_int f₁ hf₁_c, hκ_int f₂ hf₂_c]
      exact (integral_mul_transition_symm_cc h ht hf₁_c hf₂_c hf₁_cs hf₂_cs).symm
    have hrect_open (a₁ b₁ a₂ b₂ : ℝ) :
        ((π ⊗ₘ κ).map Prod.swap) (Ioo a₁ b₁ ×ˢ Ioo a₂ b₂) =
          (π ⊗ₘ κ) (Ioo a₁ b₁ ×ˢ Ioo a₂ b₂) := by
      let tent (a b : ℝ) (n : ℕ) (x : ℝ) : ℝ :=
        max 0 (min 1 (((n : ℝ) + 1) * min (x - a) (b - x)))
      have htent_cont (a b : ℝ) (n : ℕ) : Continuous (tent a b n) :=
        continuous_const.max (continuous_const.min (continuous_const.mul
          ((continuous_id.sub continuous_const).min (continuous_const.sub continuous_id))))
      have htent_cs (a b : ℝ) (n : ℕ) : HasCompactSupport (tent a b n) := by
        refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := a) (b := b)) ?_
        intro x hx; simp only [Function.mem_support, ne_eq] at hx
        by_contra hnot
        have hle0 : min (x - a) (b - x) ≤ 0 := by
          rw [mem_Icc, not_and_or] at hnot
          rcases hnot with h1 | h2
          · exact min_le_of_left_le (by linarith)
          · exact min_le_of_right_le (by linarith)
        exact hx (max_eq_left ((min_le_right _ _).trans
          (mul_nonpos_of_nonneg_of_nonpos (by positivity) hle0)))
      have htent_nn (a b : ℝ) (n : ℕ) (x : ℝ) : 0 ≤ tent a b n x := le_max_left _ _
      have htent_le1 (a b : ℝ) (n : ℕ) (x : ℝ) : tent a b n x ≤ 1 :=
        max_le zero_le_one (min_le_left _ _)
      have htent_lim (a b : ℝ) (x : ℝ) :
          Tendsto (fun n ↦ tent a b n x) atTop (𝓝 ((Ioo a b).indicator (fun _ ↦ (1 : ℝ)) x)) := by
        by_cases hx : x ∈ Ioo a b
        · rw [indicator_of_mem hx]
          have hpos : 0 < min (x - a) (b - x) := lt_min (sub_pos.mpr hx.1) (sub_pos.mpr hx.2)
          obtain ⟨N, hN⟩ := exists_nat_gt (min (x - a) (b - x))⁻¹
          refine tendsto_const_nhds.congr' ?_
          filter_upwards [eventually_ge_atTop N] with n hn
          have hge1 : 1 ≤ ((n : ℝ) + 1) * min (x - a) (b - x) := by
            have h1 : (min (x - a) (b - x))⁻¹ < (n : ℝ) + 1 := by
              linarith [(Nat.cast_le (α := ℝ)).mpr hn]
            exact ((inv_lt_iff_one_lt_mul₀ hpos).mp h1).le
          dsimp [tent]; rw [min_eq_left hge1, max_eq_right zero_le_one]
        · rw [indicator_of_notMem hx]
          have hle0 : min (x - a) (b - x) ≤ 0 := by
            rw [mem_Ioo, not_and_or] at hx
            rcases hx with h1 | h2
            · exact min_le_of_left_le (by linarith)
            · exact min_le_of_right_le (by linarith)
          refine tendsto_const_nhds.congr fun n ↦
            (max_eq_left ((min_le_right _ _).trans
              (mul_nonpos_of_nonneg_of_nonpos (by positivity) hle0))).symm
      have hlim_meas (ν : Measure (ℝ × ℝ)) [IsFiniteMeasure ν] :
          Tendsto (fun n ↦ ∫ p : ℝ × ℝ, tent a₁ b₁ n p.1 * tent a₂ b₂ n p.2 ∂ν) atTop
            (𝓝 (ν (Ioo a₁ b₁ ×ˢ Ioo a₂ b₂)).toReal) := by
        have h1 : (ν (Ioo a₁ b₁ ×ˢ Ioo a₂ b₂)).toReal =
            ∫ p : ℝ × ℝ, (Ioo a₁ b₁ ×ˢ Ioo a₂ b₂).indicator (1 : ℝ × ℝ → ℝ) p ∂ν := by
          rw [integral_indicator_one (measurableSet_Ioo.prod measurableSet_Ioo)]; rfl
        rw [h1]
        refine tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
          (fun n ↦ (((htent_cont a₁ b₁ n).comp continuous_fst).mul
            ((htent_cont a₂ b₂ n).comp continuous_snd)).aestronglyMeasurable)
          (integrable_const 1)
          (fun n ↦ .of_forall fun p ↦ by
            rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (htent_nn _ _ _ _) (htent_nn _ _ _ _))]
            exact (mul_le_mul (htent_le1 _ _ _ _) (htent_le1 _ _ _ _)
              (htent_nn _ _ _ _) zero_le_one).trans_eq (mul_one _))
          (.of_forall fun p ↦ ?_)
        have hprod_ind : (Ioo a₁ b₁ ×ˢ Ioo a₂ b₂).indicator (1 : ℝ × ℝ → ℝ) p =
            (Ioo a₁ b₁).indicator (fun _ ↦ (1 : ℝ)) p.1 *
              (Ioo a₂ b₂).indicator (fun _ ↦ (1 : ℝ)) p.2 := by
          by_cases h1 : p.1 ∈ Ioo a₁ b₁ <;> by_cases h2 : p.2 ∈ Ioo a₂ b₂ <;> simp [h1, h2]
        rw [hprod_ind]
        exact (htent_lim a₁ b₁ p.1).mul (htent_lim a₂ b₂ p.2)
      have heq_real : (((π ⊗ₘ κ).map Prod.swap) (Ioo a₁ b₁ ×ˢ Ioo a₂ b₂)).toReal =
          ((π ⊗ₘ κ) (Ioo a₁ b₁ ×ˢ Ioo a₂ b₂)).toReal :=
        tendsto_nhds_unique
          ((hlim_meas ((π ⊗ₘ κ).map Prod.swap)).congr fun n ↦
            hcomp_int _ _ (htent_cont a₁ b₁ n) (htent_cont a₂ b₂ n)
              (htent_cs a₁ b₁ n) (htent_cs a₂ b₂ n))
          (hlim_meas (π ⊗ₘ κ))
      exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp heq_real
    refine Measure.ext_of_generateFrom_of_iUnion (C := {s : Set (ℝ × ℝ) |
        ∃ a₁ b₁ a₂ b₂ : ℝ, s = Ioo a₁ b₁ ×ˢ Ioo a₂ b₂})
      (B := fun n : ℕ ↦ Ioo (-(n : ℝ) - 1) ((n : ℝ) + 1) ×ˢ Ioo (-(n : ℝ) - 1) ((n : ℝ) + 1))
      ?_ ?_ ?_ ?_ ?_ ?_
    · rw [BorelSpace.measurable_eq (α := ℝ × ℝ)]
      change MeasurableSpace.generateFrom {s : Set (ℝ × ℝ) | IsOpen s} = _
      refine le_antisymm ?_ (MeasurableSpace.generateFrom_le fun s hs ↦ ?_)
      · refine MeasurableSpace.generateFrom_le fun U hU ↦ ?_
        have hopen : U = ⋃ (q : ℚ × ℚ × ℚ × ℚ)
            (_ : Ioo (q.1 : ℝ) (q.2.1 : ℝ) ×ˢ Ioo (q.2.2.1 : ℝ) (q.2.2.2 : ℝ) ⊆ U),
            Ioo (q.1 : ℝ) (q.2.1 : ℝ) ×ˢ Ioo (q.2.2.1 : ℝ) (q.2.2.2 : ℝ) := by
          ext ⟨x, y⟩; simp only [mem_iUnion, exists_prop]
          refine ⟨fun hxy ↦ ?_, fun ⟨_, hsub, hmem⟩ ↦ hsub hmem⟩
          obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU (x, y) hxy
          obtain ⟨a₁, ha₁, ha₁'⟩ := exists_rat_btwn (sub_lt_self x hε)
          obtain ⟨b₁, hb₁, hb₁'⟩ := exists_rat_btwn (lt_add_of_pos_right x hε)
          obtain ⟨a₂, ha₂, ha₂'⟩ := exists_rat_btwn (sub_lt_self y hε)
          obtain ⟨b₂, hb₂, hb₂'⟩ := exists_rat_btwn (lt_add_of_pos_right y hε)
          refine ⟨(a₁, b₁, a₂, b₂), fun ⟨u, v⟩ ⟨⟨hu1, hu2⟩, ⟨hv1, hv2⟩⟩ ↦ hball ?_,
            ⟨⟨ha₁', hb₁⟩, ⟨ha₂', hb₂⟩⟩⟩
          rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq, abs_lt, abs_lt]
          exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
        rw [hopen]
        exact MeasurableSet.iUnion fun q ↦ MeasurableSet.iUnion fun _ ↦
          MeasurableSpace.measurableSet_generateFrom ⟨q.1, q.2.1, q.2.2.1, q.2.2.2, rfl⟩
      · rcases hs with ⟨a₁, b₁, a₂, b₂, rfl⟩
        exact MeasurableSpace.measurableSet_generateFrom (isOpen_Ioo.prod isOpen_Ioo)
    · rintro _ ⟨a₁, b₁, a₂, b₂, rfl⟩ _ ⟨c₁, d₁, c₂, d₂, rfl⟩ _
      exact ⟨max a₁ c₁, min b₁ d₁, max a₂ c₂, min b₂ d₂, by
        rw [Set.prod_inter_prod, Ioo_inter_Ioo, Ioo_inter_Ioo]⟩
    · ext ⟨x, y⟩; simp only [mem_iUnion, mem_prod, mem_Ioo, mem_univ, iff_true]
      obtain ⟨N, hN⟩ := exists_nat_ge (max |x| |y|)
      exact ⟨N, ⟨by linarith [neg_abs_le x, le_max_left |x| |y|],
          by linarith [le_abs_self x, le_max_left |x| |y|]⟩,
        ⟨by linarith [neg_abs_le y, le_max_right |x| |y|],
          by linarith [le_abs_self y, le_max_right |x| |y|]⟩⟩
    · intro n; exact ⟨-(n : ℝ) - 1, (n : ℝ) + 1, -(n : ℝ) - 1, (n : ℝ) + 1, rfl⟩
    · intro n; exact measure_ne_top _ _
    · rintro _ ⟨a₁, b₁, a₂, b₂, rfl⟩; exact hrect_open a₁ b₁ a₂ b₂
  intro A B hA hB
  have hrect : ∀ {S T : Set ℝ}, MeasurableSet S → MeasurableSet T →
      ∫⁻ x in S, κ x T ∂π = (π ⊗ₘ κ) (S ×ˢ T) := fun {S T} hS hT ↦ by
    rw [Measure.compProd_apply (hS.prod hT), ← lintegral_indicator hS]
    refine lintegral_congr fun x ↦ ?_
    by_cases hx : x ∈ S
    · simp [hx, Set.mk_preimage_prod_right hx]
    · simp [hx, Set.mk_preimage_prod_right_eq_empty hx]
  have hpre : Prod.swap ⁻¹' (B ×ˢ A) = A ×ˢ B := by ext p; exact and_comm
  rw [hrect hA hB, hrect hB hA]
  calc (π ⊗ₘ κ) (A ×ˢ B)
      = (π ⊗ₘ κ) (Prod.swap ⁻¹' (B ×ˢ A)) := by rw [hpre]
    _ = ((π ⊗ₘ κ).map Prod.swap) (B ×ˢ A) := (Measure.map_apply measurable_swap (hB.prod hA)).symm
    _ = (π ⊗ₘ κ) (B ×ˢ A) := by rw [hμ_eq]

/-- **Main realization theorem (standard Lean axioms)**: every pair of ergodic one-dimensional
diffusion coefficients `(b, σ)` admits the canonical reversible continuous-path diffusion law
family `ergodicDiffusionPathLaw b σ`. -/
theorem isReversibleDiffusionPathFamily_ergodicDiffusionPathLaw {b σ : ℝ → ℝ}
    (h : IsErgodicDiffusionCoeff b σ) :
    IsReversibleDiffusionPathFamily b σ (ergodicDiffusionPathLaw b σ) := by
  have hP := isFellerDiffusion_ergodicDiffusionPathLaw h
  exact ⟨hP.isMarkovPathLawFamily,
    isMartingaleProblemSolution_ergodicDiffusionPathLaw h,
    isMarkovSemigroup_diffusionPathTransitionKernel hP.isMarkovPathLawFamily,
    fun _ ht ↦ isReversible_diffusionPathTransitionKernel_ergodic h ht⟩

end Reversibility

end PaperLib.ProbabilityTheory
