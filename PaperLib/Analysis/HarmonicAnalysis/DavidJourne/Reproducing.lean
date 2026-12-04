module

public import PaperLib.Analysis.HarmonicAnalysis.DavidJourne.RadialWavelet

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Fourier.Convolution
import Mathlib.MeasureTheory.Integral.Bochner.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.Analysis.Calculus.ContDiff.Convolution
import TauCeti.Analysis.Calculus.IteratedFDeriv.CompLinear
import TauCeti.Analysis.Distribution.TestFunction.Convergence
import TauCeti.Analysis.InnerProductSpace.Reflection

/-!
# Compactly Supported Calderón Reproducing Kernel and Approximate Identity

Constructs the compactly supported smooth reproducing kernel `Θ` associated with the radial
mean-zero wavelet `ψ` from `PaperLib.Analysis.HarmonicAnalysis.DavidJourne.RadialWavelet`:

* `MeasureTheory.calderonG`: smooth radial mean-zero convolution `g = ψ * ψ` supported in
  `closedBall 0 1`.
* `MeasureTheory.calderonTheta`: smooth compactly supported kernel
  `Θ(z) = c_ψ⁻¹ ∫_1^∞ s^(-n) g(s⁻¹ z) ds / s` supported in `closedBall 0 1` with `∫ Θ = 1`.
* `MeasureTheory.integral_calderonDilate_calderonG_Ioc`: exact truncated reproducing identity
  `c_ψ⁻¹ ∫_{s ∈ (ε, R]} (ψ_s * ψ_s)(z) ds / s = Θ_ε(z) - Θ_R(z)`.
* `MeasureTheory.calderonThetaConvTest`, `MeasureTheory.tendsto_calderonThetaConvTest`:
  convolution `Θ_t * φ` in `𝓓(⊤, ℝ)` and LF convergence `Θ_{(m+1)⁻¹} * φ → φ`.
-/

public section

open Filter MeasureTheory Metric Module Set TopologicalSpace
open scoped Convolution Distributions ENNReal FourierTransform NNReal Pointwise
  RealInnerProductSpace SchwartzMap Topology

namespace MeasureTheory

section ReproducingKernel

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [Nontrivial V] [MeasurableSpace V] [BorelSpace V]

/-- Convolution kernel `g = ψ * ψ`, smooth, radial, mean zero, supported in `closedBall 0 1`. -/
noncomputable def calderonG (z : V) : ℝ :=
  ∫ y : V, calderonPsi (z - y) * calderonPsi y

omit [Nontrivial V] in
theorem calderonG_eq_convolution :
    calderonG (V := V) =
      calderonPsi ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] calderonPsi := by
  ext z
  simp only [calderonG, convolution_def, ContinuousLinearMap.lsmul_apply, smul_eq_mul, mul_comm]

omit [Nontrivial V] in
theorem contDiff_calderonG : ContDiff ℝ (⊤ : ℕ∞) (calderonG (V := V)) := by
  rw [calderonG_eq_convolution]
  exact hasCompactSupport_calderonPsi.contDiff_convolution_right _
    contDiff_calderonPsi.continuous.locallyIntegrable contDiff_calderonPsi

omit [Nontrivial V] in
theorem tsupport_calderonG_subset :
    tsupport (calderonG (V := V)) ⊆ closedBall (0 : V) 1 := by
  refine closure_minimal (fun z hz ↦ ?_) isClosed_closedBall
  rw [Function.mem_support, calderonG] at hz
  by_contra hnot
  apply hz
  refine integral_eq_zero_of_ae (.of_forall fun y ↦ ?_)
  dsimp only [Pi.zero_apply]
  by_cases hy : y ∈ closedBall (0 : V) (1 / 2)
  · have hzy : z - y ∉ closedBall (0 : V) (1 / 2) := by
      intro hmem
      apply hnot
      rw [mem_closedBall_zero_iff] at hy hmem ⊢
      calc ‖z‖ = ‖(z - y) + y‖ := by rw [sub_add_cancel]
        _ ≤ ‖z - y‖ + ‖y‖ := norm_add_le _ _
        _ ≤ 1 / 2 + 1 / 2 := add_le_add hmem hy
        _ = 1 := by norm_num
    rw [image_eq_zero_of_notMem_tsupport fun hm ↦ hzy (tsupport_calderonPsi_subset hm), zero_mul]
  · rw [image_eq_zero_of_notMem_tsupport fun hm ↦ hy (tsupport_calderonPsi_subset hm), mul_zero]

omit [Nontrivial V] in
theorem hasCompactSupport_calderonG : HasCompactSupport (calderonG (V := V)) :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : V) 1)
    ((subset_tsupport _).trans tsupport_calderonG_subset)

omit [Nontrivial V] in
theorem integrable_calderonG : Integrable (calderonG (V := V)) volume :=
  contDiff_calderonG.continuous.integrable_of_hasCompactSupport hasCompactSupport_calderonG

omit [Nontrivial V] in
theorem calderonG_eq_of_norm_eq {z₁ z₂ : V} (h : ‖z₁‖ = ‖z₂‖) :
    calderonG z₁ = calderonG z₂ := by
  set U : V ≃ₗᵢ[ℝ] V := (ℝ ∙ (z₁ - z₂))ᗮ.reflection
  have hUz : U z₁ = z₂ := Submodule.reflection_sub_of_inner_comm h (real_inner_comm _ _)
  have hmp : MeasurePreserving U volume volume := U.measurePreserving
  rw [calderonG, calderonG, ← hmp.integral_comp U.toHomeomorph.isOpenEmbedding.measurableEmbedding]
  refine integral_congr_ae (.of_forall fun y ↦ ?_)
  dsimp only
  rw [← hUz]
  congr 1
  · exact calderonPsi_eq_of_norm_eq (by
      rw [← U.norm_map (z₁ - U y), map_sub, Submodule.reflection_reflection])
  · exact calderonPsi_eq_of_norm_eq (U.norm_map y)

omit [Nontrivial V] in
theorem integral_calderonG : ∫ z : V, calderonG z = 0 := by
  have hprod : Integrable (fun p : V × V ↦ calderonPsi (p.1 - p.2) * calderonPsi p.2)
      (volume.prod volume) := by
    have h1 : Integrable (fun p : V × V ↦ calderonPsi p.1 * calderonPsi p.2)
        (volume.prod volume) :=
      (integrable_calderonPsi (V := V)).mul_prod (integrable_calderonPsi (V := V))
    let e : V × V ≃ₜ V × V :=
      { toFun := fun p ↦ (p.1 - p.2, p.2)
        invFun := fun p ↦ (p.1 + p.2, p.2)
        left_inv := fun ⟨a, b⟩ ↦ by simp
        right_inv := fun ⟨a, b⟩ ↦ by simp
        continuous_toFun := (continuous_fst.sub continuous_snd).prodMk continuous_snd
        continuous_invFun := (continuous_fst.add continuous_snd).prodMk continuous_snd }
    have hmp : MeasurePreserving e (volume.prod volume) (volume.prod volume) :=
      MeasureTheory.measurePreserving_sub_prod volume volume
    exact (hmp.integrable_comp_emb e.isOpenEmbedding.measurableEmbedding).mpr h1
  simp only [calderonG]
  rw [integral_integral_swap hprod]
  refine integral_eq_zero_of_ae (.of_forall fun y ↦ ?_)
  dsimp only [Pi.zero_apply]
  rw [integral_mul_const, integral_sub_right_eq_self (calderonPsi (V := V)) y,
    integral_calderonPsi, zero_mul]

omit [Nontrivial V] in
theorem convolution_calderonPsiT {s : ℝ} (hs : 0 < s) (z : V) :
    ∫ y : V, calderonPsiT s (z - y) * calderonPsiT s y = calderonDilate calderonG s z := by
  simp only [calderonPsiT_apply, calderonDilate_apply, calderonG]
  have hsub : ∀ y : V, (s ^ finrank ℝ V)⁻¹ * calderonPsi (s⁻¹ • (z - y)) *
      ((s ^ finrank ℝ V)⁻¹ * calderonPsi (s⁻¹ • y)) =
      (s ^ finrank ℝ V)⁻¹ * ((s ^ finrank ℝ V)⁻¹ *
        (calderonPsi (s⁻¹ • z - s⁻¹ • y) * calderonPsi (s⁻¹ • y))) := fun y ↦ by
    rw [smul_sub]; ring
  simp_rw [hsub, integral_const_mul]
  rw [Measure.integral_comp_smul_of_nonneg volume
      (fun w : V ↦ calderonPsi (s⁻¹ • z - w) * calderonPsi w) s⁻¹ (hR := (inv_pos.mpr hs).le),
    smul_eq_mul, inv_pow, inv_inv, inv_mul_cancel_left₀ (pow_pos hs _).ne']

/-- Compactly supported smooth reproducing kernel
`Θ(z) = c_ψ⁻¹ ∫_1^∞ s^(-n) (ψ * ψ)(s⁻¹ z) ds / s`. -/
noncomputable def calderonTheta (z : V) : ℝ :=
  (calderonConst V)⁻¹ * ∫ s in Ioi (1 : ℝ), calderonDilate calderonG s z / s

omit [Nontrivial V] in
private lemma exists_bound_iteratedFDeriv_calderonG (k : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ z : V, ‖iteratedFDeriv ℝ k (calderonG (V := V)) z‖ ≤ M := by
  have hcont : Continuous (iteratedFDeriv ℝ k (calderonG (V := V))) :=
    contDiff_calderonG.continuous_iteratedFDeriv (by simp)
  have hcomp : HasCompactSupport (iteratedFDeriv ℝ k (calderonG (V := V))) :=
    hasCompactSupport_calderonG.iteratedFDeriv k
  obtain ⟨M, hM⟩ := hcomp.exists_bound_of_continuous hcont
  exact ⟨max M 0, le_max_right _ _, fun z ↦ (hM z).trans (le_max_left _ _)⟩

private lemma integrableOn_calderonDilate_calderonG_div {a : ℝ} (ha : 0 < a) (z : V) :
    IntegrableOn (fun s : ℝ ↦ calderonDilate calderonG s z / s) (Ioi a) volume := by
  obtain ⟨M, _, hM⟩ := exists_bound_iteratedFDeriv_calderonG (V := V) 0
  have hn : 1 ≤ finrank ℝ V := Nat.succ_le_of_lt (finrank_pos (R := ℝ) (M := V))
  have hexp : -((finrank ℝ V : ℝ) + 1) < -1 := by
    have : (1 : ℝ) ≤ (finrank ℝ V : ℝ) := by exact_mod_cast hn
    linarith
  have hdom : IntegrableOn (fun s : ℝ ↦ M * s ^ (-((finrank ℝ V : ℝ) + 1))) (Ioi a) volume :=
    (integrableOn_Ioi_rpow_of_lt hexp ha).const_mul M
  have hcont : ContinuousOn (fun s : ℝ ↦ calderonDilate calderonG s z / s) (Ioi a) := by
    simp only [calderonDilate_apply]
    refine ContinuousOn.div ?_ continuousOn_id fun s hs ↦ (ha.trans hs).ne'
    refine ContinuousOn.mul ?_ ?_
    · exact ((continuousOn_pow _).inv₀ fun s hs ↦ pow_ne_zero _ (ha.trans hs).ne')
    · exact contDiff_calderonG.continuous.comp_continuousOn
        ((continuousOn_inv₀.mono fun s hs ↦ (ha.trans hs).ne').smul continuousOn_const)
  refine hdom.mono' (hcont.aestronglyMeasurable measurableSet_Ioi) ?_
  refine (ae_restrict_mem measurableSet_Ioi).mono fun s hs ↦ ?_
  have hs0 : 0 < s := ha.trans hs
  have hg := hM (s⁻¹ • z)
  rw [norm_iteratedFDeriv_zero] at hg
  rw [calderonDilate_apply, norm_div, norm_mul, norm_inv, Real.norm_of_nonneg (pow_pos hs0 _).le,
    Real.norm_of_nonneg hs0.le]
  calc (s ^ finrank ℝ V)⁻¹ * ‖calderonG (s⁻¹ • z)‖ / s
      ≤ (s ^ finrank ℝ V)⁻¹ * M / s := by gcongr
    _ = M * s ^ (-((finrank ℝ V : ℝ) + 1)) := by
        rw [Real.rpow_neg hs0.le, Real.rpow_add hs0, Real.rpow_natCast, Real.rpow_one]
        field_simp [hs0.ne']

theorem contDiff_calderonTheta : ContDiff ℝ (⊤ : ℕ∞) (calderonTheta (V := V)) := by
  refine contDiff_const.mul ?_
  choose M _ hM using fun k ↦ exists_bound_iteratedFDeriv_calderonG (V := V) k
  set F : V → ℝ → ℝ := fun z s ↦ calderonDilate calderonG s z / s
  set p : V → ℝ → FormalMultilinearSeries ℝ V ℝ :=
    fun z s k ↦ iteratedFDeriv ℝ k (fun w ↦ F w s) z
  have hF_smooth : ∀ s : ℝ, ContDiff ℝ (⊤ : ℕ∞) (fun w ↦ F w s) := fun s ↦
    (contDiff_calderonDilate contDiff_calderonG s).div_const s
  have hp_bound : ∀ s ∈ Ioi (1 : ℝ), ∀ z : V, ∀ k : ℕ,
      ‖p z s k‖ ≤ M k * s ^ (-((finrank ℝ V : ℝ) + k + 1)) := fun s hs z k ↦ by
    have hs0 : 0 < s := zero_lt_one.trans hs
    have hdiv : (fun w ↦ F w s) = (s⁻¹ • ContinuousLinearMap.id ℝ ℝ) ∘
        (calderonDilate calderonG s) := by
      ext w; simp [F, div_eq_inv_mul]
    have h1 : ‖p z s k‖ ≤ s⁻¹ * ‖iteratedFDeriv ℝ k (calderonDilate calderonG s) z‖ := by
      dsimp only [p]
      rw [hdiv]
      refine ((s⁻¹ • ContinuousLinearMap.id ℝ ℝ).norm_iteratedFDeriv_comp_left
        ((contDiff_calderonDilate contDiff_calderonG s).contDiffAt (n := (⊤ : ℕ∞)))
        (by simp)).trans ?_
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun r ↦ ?_
      simp [Real.norm_of_nonneg (inv_pos.mpr hs0).le]
    have h2 := norm_iteratedFDeriv_calderonDilate_le contDiff_calderonG hs0 k z
    calc ‖p z s k‖
        ≤ s⁻¹ * ((s ^ finrank ℝ V)⁻¹ * s ^ (-(k : ℝ)) *
            ‖iteratedFDeriv ℝ k calderonG (s⁻¹ • z)‖) :=
          h1.trans (mul_le_mul_of_nonneg_left h2 (inv_pos.mpr hs0).le)
      _ ≤ s⁻¹ * ((s ^ finrank ℝ V)⁻¹ * s ^ (-(k : ℝ)) * M k) := by
          gcongr; exact hM k (s⁻¹ • z)
      _ = M k * s ^ (-((finrank ℝ V : ℝ) + k + 1)) := by
          rw [Real.rpow_neg hs0.le, Real.rpow_neg hs0.le, Real.rpow_add hs0,
            Real.rpow_add hs0, Real.rpow_natCast, Real.rpow_natCast, Real.rpow_one]
          field_simp [hs0.ne']
  have hmeas : ∀ z : V, ∀ k : ℕ,
      AEStronglyMeasurable (fun s : ℝ ↦ p z s k) (volume.restrict (Ioi 1)) := fun z k ↦ by
    have hform : ∀ s ∈ Ioi (1 : ℝ), p z s k =
        ((s ^ finrank ℝ V * s)⁻¹ * (s⁻¹) ^ k) •
          iteratedFDeriv ℝ k (calderonG (V := V)) (s⁻¹ • z) := fun s hs ↦ by
      have hs0 : 0 < s := zero_lt_one.trans hs
      set L : ℝ →L[ℝ] ℝ := (s ^ finrank ℝ V * s)⁻¹ • ContinuousLinearMap.id ℝ ℝ
      have hfn : (fun w ↦ F w s) =
          L ∘ (calderonG ∘ (s⁻¹ • ContinuousLinearMap.id ℝ V)) := by
        ext w; simp [L, F, calderonDilate_apply]; field_simp [hs0.ne']
      dsimp only [p]
      rw [hfn, L.iteratedFDeriv_comp_left
        ((contDiff_calderonG.comp (s⁻¹ • ContinuousLinearMap.id ℝ V).contDiff).contDiffAt
          (n := (⊤ : ℕ∞))) (by simp),
        (s⁻¹ • ContinuousLinearMap.id ℝ V).iteratedFDeriv_comp_right contDiff_calderonG z
          (by simp)]
      ext m
      change L ((iteratedFDeriv ℝ k (calderonG (V := V)) (s⁻¹ • z)).compContinuousLinearMap
        (fun _ ↦ s⁻¹ • ContinuousLinearMap.id ℝ V) m) = _
      simp only [L, ContinuousMultilinearMap.compContinuousLinearMap_apply,
        smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul,
        ContinuousMultilinearMap.map_smul_univ, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin]
      ring
    have hcont_rhs : ContinuousOn (fun s : ℝ ↦
        ((s ^ finrank ℝ V * s)⁻¹ * (s⁻¹) ^ k) •
          iteratedFDeriv ℝ k (calderonG (V := V)) (s⁻¹ • z)) (Ioi 1) := by
      have h1 : ContinuousOn (fun s : ℝ ↦ (s ^ finrank ℝ V * s)⁻¹ * (s⁻¹) ^ k) (Ioi 1) := by
        refine ContinuousOn.mul ?_ ?_
        · exact ((continuousOn_pow _).mul continuousOn_id).inv₀ fun s hs ↦
            mul_ne_zero (pow_ne_zero _ (zero_lt_one.trans hs).ne') (zero_lt_one.trans hs).ne'
        · exact (continuousOn_inv₀.mono fun s hs ↦ (zero_lt_one.trans hs).ne').pow k
      have h2 : ContinuousOn (fun s : ℝ ↦
          iteratedFDeriv ℝ k (calderonG (V := V)) (s⁻¹ • z)) (Ioi 1) :=
        (contDiff_calderonG.continuous_iteratedFDeriv (by simp)).comp_continuousOn
          ((continuousOn_inv₀.mono fun s hs ↦ (zero_lt_one.trans hs).ne').smul continuousOn_const)
      exact h1.smul h2
    exact (hcont_rhs.aestronglyMeasurable measurableSet_Ioi).congr
      ((ae_restrict_mem measurableSet_Ioi).mono fun s hs ↦ (hform s hs).symm)
  have htaylor := hasFTaylorSeriesUpToOn_integral_of_le_bound (𝕜 := ℝ)
    (n := ((⊤ : ℕ∞) : WithTop ℕ∞)) (μ := volume.restrict (Ioi (1 : ℝ))) (F := F)
    (bound := fun k s ↦ M k * s ^ (-((finrank ℝ V : ℝ) + k + 1))) (p := p) isOpen_univ
    (fun z _ k _ ↦ hmeas z k)
    ((ae_restrict_mem measurableSet_Ioi).mono fun s hs z _ k _ ↦ hp_bound s hs z k)
    (fun k _ ↦ by
      have hn : 1 ≤ finrank ℝ V := Nat.succ_le_of_lt (finrank_pos (R := ℝ) (M := V))
      have hexp : -((finrank ℝ V : ℝ) + k + 1) < -1 := by
        have : (1 : ℝ) ≤ (finrank ℝ V : ℝ) := by exact_mod_cast hn
        have : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
        linarith
      exact (integrableOn_Ioi_rpow_of_lt hexp zero_lt_one).const_mul (M k))
    (.of_forall fun s ↦ hasFTaylorSeriesUpToOn_univ_iff.mpr (hF_smooth s).ftaylorSeries)
  exact contDiffOn_univ.mp htaylor.contDiffOn

theorem tsupport_calderonTheta_subset :
    tsupport (calderonTheta (V := V)) ⊆ closedBall (0 : V) 1 := by
  refine closure_minimal (fun z hz ↦ ?_) isClosed_closedBall
  rw [Function.mem_support, calderonTheta] at hz
  by_contra hnot
  apply hz
  rw [mem_closedBall_zero_iff, not_le] at hnot
  have hzn : 0 < ‖z‖ := zero_lt_one.trans hnot
  have hzero_Ioc : ∀ s ∈ Ioc (0 : ℝ) 1, calderonDilate calderonG s z / s = 0 := fun s hs ↦ by
    have hgt : 1 < ‖s⁻¹ • z‖ := by
      rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr hs.1).le]
      calc (1 : ℝ) < ‖z‖ := hnot
        _ ≤ s⁻¹ * ‖z‖ := le_mul_of_one_le_left hzn.le (one_le_inv₀ hs.1 |>.mpr hs.2)
    have hgx : calderonG (s⁻¹ • z) = 0 :=
      image_eq_zero_of_notMem_tsupport fun hm ↦ by
        have := mem_closedBall_zero_iff.mp (tsupport_calderonG_subset hm); linarith
    simp [calderonDilate_apply, hgx]
  have heq_Ioi0 : ∫ s in Ioi (1 : ℝ), calderonDilate calderonG s z / s =
      ∫ s in Ioi (0 : ℝ), calderonDilate calderonG s z / s := by
    rw [← Ioc_union_Ioi_eq_Ioi (zero_le_one : (0 : ℝ) ≤ 1),
      setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
        ((integrableOn_zero (μ := volume) (s := Ioc (0 : ℝ) 1)).congr_fun
          (fun s hs ↦ (hzero_Ioc s hs).symm) measurableSet_Ioc)
        (integrableOn_calderonDilate_calderonG_div zero_lt_one z),
      setIntegral_eq_zero_of_forall_eq_zero hzero_Ioc, zero_add]
  have hsub : ∫ s in Ioi (0 : ℝ), calderonDilate calderonG s z / s =
      (‖z‖ ^ finrank ℝ V)⁻¹ *
        ∫ u in Ioi (0 : ℝ), u ^ (finrank ℝ V - 1) * calderonG (u • calderonUnitVec (V := V)) := by
    set φ : ℝ → ℝ := fun u ↦ ‖z‖ / u
    have hφ_img : φ '' Ioi (0 : ℝ) = Ioi (0 : ℝ) := by
      ext s; simp only [mem_image, mem_Ioi, φ]
      exact ⟨fun ⟨u, hu, heq⟩ ↦ heq ▸ div_pos hzn hu,
        fun hs ↦ ⟨‖z‖ / s, div_pos hzn hs, div_div_cancel₀ hzn.ne'⟩⟩
    have hφ_inj : InjOn φ (Ioi (0 : ℝ)) := fun u₁ hu₁ u₂ hu₂ heq ↦ by
      dsimp only [φ] at heq
      have h1 : ‖z‖ * u₂ = ‖z‖ * u₁ := by
        have := (div_eq_div_iff hu₁.ne' hu₂.ne').mp heq; linarith
      exact (mul_left_cancel₀ hzn.ne' h1).symm
    have hφ_deriv : ∀ u ∈ Ioi (0 : ℝ),
        HasDerivWithinAt φ (-(‖z‖ / u ^ 2)) (Ioi 0) u := fun u hu ↦ by
      have h1 : HasDerivAt (fun x : ℝ ↦ ‖z‖ / x) (-(‖z‖ / u ^ 2)) u := by
        simpa only [zero_mul, mul_one, zero_sub, neg_div] using
          (hasDerivAt_const u ‖z‖).fun_div (hasDerivAt_id' u) hu.ne'
      exact h1.hasDerivWithinAt
    conv_lhs =>
      rw [← hφ_img, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hφ_deriv hφ_inj]
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun u hu ↦ ?_
    have hu0 : 0 < u := hu
    have hrad : calderonG ((‖z‖ / u)⁻¹ • z) = calderonG (u • calderonUnitVec (V := V)) := by
      refine calderonG_eq_of_norm_eq ?_
      rw [norm_smul, norm_smul, Real.norm_of_nonneg (inv_pos.mpr (div_pos hzn hu0)).le,
        Real.norm_of_nonneg hu0.le, norm_calderonUnitVec, mul_one, inv_div]
      field_simp [hzn.ne']
    have hn : 1 ≤ finrank ℝ V := Nat.succ_le_of_lt (finrank_pos (R := ℝ) (M := V))
    have hpow_split : u ^ finrank ℝ V = u ^ (finrank ℝ V - 1) * u := by
      conv_lhs => rw [← Nat.sub_add_cancel hn, pow_succ]
    simp only [φ, abs_neg, abs_of_pos (div_pos hzn (sq_pos_of_pos hu0)), smul_eq_mul,
      calderonDilate_apply, hrad]
    rw [div_pow, inv_div, hpow_split]
    field_simp [hzn.ne', hu0.ne']
  rw [heq_Ioi0, hsub,
    integral_rpow_mul_radial_eq_zero contDiff_calderonG.continuous integrable_calderonG
      (fun _ _ h ↦ calderonG_eq_of_norm_eq h) integral_calderonG norm_calderonUnitVec,
    mul_zero, mul_zero]

theorem hasCompactSupport_calderonTheta : HasCompactSupport (calderonTheta (V := V)) :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : V) 1)
    ((subset_tsupport _).trans tsupport_calderonTheta_subset)

theorem integrable_calderonTheta : Integrable (calderonTheta (V := V)) volume :=
  contDiff_calderonTheta.continuous.integrable_of_hasCompactSupport hasCompactSupport_calderonTheta

/-- Exact truncated reproducing identity:
`c_ψ⁻¹ ∫_{s ∈ (ε, R]} (ψ_s * ψ_s)(z) ds / s = Θ_ε(z) - Θ_R(z)`. -/
theorem integral_calderonDilate_calderonG_Ioc {ε R : ℝ} (hε : 0 < ε) (hεR : ε ≤ R) (z : V) :
    (calderonConst V)⁻¹ * ∫ s in Ioc ε R, calderonDilate calderonG s z / s =
      calderonDilate calderonTheta ε z - calderonDilate calderonTheta R z := by
  have htail : ∀ {t : ℝ}, 0 < t →
      (calderonConst V)⁻¹ * ∫ s in Ioi t, calderonDilate calderonG s z / s =
        calderonDilate calderonTheta t z := fun {t} ht ↦ by
    rw [calderonDilate_apply, calderonTheta]
    have hmul : ∫ s in Ioi t, calderonDilate calderonG s z / s =
        (t ^ finrank ℝ V)⁻¹ *
          ∫ u in Ioi (1 : ℝ), calderonDilate calderonG u (t⁻¹ • z) / u := by
      have hcov := integral_comp_mul_left_Ioi
        (fun s : ℝ ↦ calderonDilate calderonG s z / s) 1 ht
      rw [mul_one, smul_eq_mul] at hcov
      have heq : ∫ u in Ioi (1 : ℝ), calderonDilate calderonG (t * u) z / (t * u) =
          t⁻¹ * (t ^ finrank ℝ V)⁻¹ *
            ∫ u in Ioi (1 : ℝ), calderonDilate calderonG u (t⁻¹ • z) / u := by
        rw [← integral_const_mul]
        refine setIntegral_congr_fun measurableSet_Ioi fun u hu ↦ ?_
        have hu0 : 0 < u := zero_lt_one.trans hu
        simp only [calderonDilate_apply, mul_pow, mul_inv, mul_smul]
        rw [smul_comm]
        field_simp [ht.ne', hu0.ne']
      rw [heq] at hcov
      have hres := congrArg (fun r : ℝ ↦ t * r) hcov
      rw [← mul_assoc, mul_inv_cancel_left₀ ht.ne', mul_inv_cancel_left₀ ht.ne'] at hres
      exact hres.symm
    rw [hmul]; ring
  have hunion : Ioc ε R ∪ Ioi R = Ioi ε := Ioc_union_Ioi_eq_Ioi hεR
  have hint_Ioc : IntegrableOn (fun s : ℝ ↦ calderonDilate calderonG s z / s) (Ioc ε R) volume :=
    (integrableOn_calderonDilate_calderonG_div hε z).mono_set Ioc_subset_Ioi_self
  have hint_IoiR : IntegrableOn (fun s : ℝ ↦ calderonDilate calderonG s z / s) (Ioi R) volume :=
    integrableOn_calderonDilate_calderonG_div (hε.trans_le hεR) z
  have hadd := setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi hint_Ioc hint_IoiR
  rw [hunion] at hadd
  have hdiff : ∫ s in Ioc ε R, calderonDilate calderonG s z / s =
      (∫ s in Ioi ε, calderonDilate calderonG s z / s) -
        ∫ s in Ioi R, calderonDilate calderonG s z / s := eq_sub_of_add_eq hadd.symm
  rw [hdiff, mul_sub, htail hε, htail (hε.trans_le hεR)]

/-- Total integral of the compactly supported reproducing kernel equals `1`. -/
@[simp]
theorem integral_calderonTheta : ∫ z : V, calderonTheta z = 1 := by
  set ΘS : 𝓢(V, ℂ) :=
    (hasCompactSupport_calderonTheta.comp_left Complex.ofReal_zero).toSchwartzMap
      (Complex.ofRealCLM.contDiff.comp contDiff_calderonTheta)
  have hΘS_apply : ∀ z : V, ΘS z = (calderonTheta z : ℂ) := fun z ↦
    HasCompactSupport.toSchwartzMap_toFun _ _ z
  have hdiff_ft : ∀ {ξ : V}, ξ ≠ 0 → ∀ {R : ℝ}, 1 ≤ R →
      (𝓕 ΘS : 𝓢(V, ℂ)) ξ - (𝓕 ΘS : 𝓢(V, ℂ)) (R • ξ) =
        (((calderonConst V)⁻¹ *
          ∫ u in Ioc ‖ξ‖ (R * ‖ξ‖),
            ‖(𝓕 (calderonPsiSchwartz (V := V) 1) : 𝓢(V, ℂ))
              (u • calderonUnitVec)‖ ^ 2 / u : ℝ) : ℂ) := by
    intro ξ hξ R hR
    have hR0 : 0 < R := zero_lt_one.trans_le hR
    have hξn : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
    have hft_dil : 𝓕 (fun z : V ↦ (calderonDilate calderonTheta R z : ℂ)) ξ =
        (𝓕 ΘS : 𝓢(V, ℂ)) (R • ξ) := by
      have hfun : (fun z : V ↦ (calderonDilate calderonTheta R z : ℂ)) =
          fun z : V ↦ ((R ^ finrank ℝ V)⁻¹ : ℝ) • (ΘS : V → ℂ) (R⁻¹ • z) := by
        ext z; simp [calderonDilate_apply, hΘS_apply, Complex.real_smul]
      rw [hfun, SchwartzMap.fourier_coe]
      have hsmul : 𝓕 (fun z : V ↦ ((R ^ finrank ℝ V)⁻¹ : ℝ) • (ΘS : V → ℂ) (R⁻¹ • z)) ξ =
          ((R ^ finrank ℝ V)⁻¹ : ℝ) • 𝓕 (fun z : V ↦ (ΘS : V → ℂ) (R⁻¹ • z)) ξ := by
        simp only [Real.fourier_eq]
        rw [← integral_smul]
        refine integral_congr_ae (.of_forall fun z ↦ smul_comm _ _ _)
      rw [hsmul, TauCeti.fourier_comp_smul, inv_inv, inv_pow, abs_inv, inv_inv,
        abs_of_pos (pow_pos hR0 _), smul_smul, inv_mul_cancel₀ (pow_pos hR0 _).ne', one_smul]
    have hcont_char : Continuous fun z : V ↦ 𝐞 (-⟪z, ξ⟫) :=
      Real.continuous_fourierChar.comp (continuous_id.inner continuous_const).neg
    have hΘ_sub : (𝓕 ΘS : 𝓢(V, ℂ)) ξ - (𝓕 ΘS : 𝓢(V, ℂ)) (R • ξ) =
        ∫ z : V, 𝐞 (-⟪z, ξ⟫) •
          (((calderonConst V)⁻¹ *
            ∫ s in Ioc 1 R, calderonDilate calderonG s z / s : ℝ) : ℂ) := by
      rw [← hft_dil, SchwartzMap.fourier_coe, Real.fourier_eq, Real.fourier_eq, ← integral_sub]
      · refine integral_congr_ae (.of_forall fun z ↦ ?_)
        dsimp only
        have hsub_z := integral_calderonDilate_calderonG_Ioc zero_lt_one hR z
        rw [calderonDilate_one] at hsub_z
        rw [← smul_sub, hΘS_apply, ← Complex.ofReal_sub, ← hsub_z]
      · exact ΘS.integrable.norm.mono' (hcont_char.smul ΘS.continuous).aestronglyMeasurable
          (.of_forall fun z ↦ by simp)
      · have hint_dil : Integrable (fun z : V ↦ calderonDilate calderonTheta R z) volume :=
          (contDiff_calderonDilate contDiff_calderonTheta
            R).continuous.integrable_of_hasCompactSupport
            (hasCompactSupport_calderonDilate hasCompactSupport_calderonTheta R)
        have hcont_dil : Continuous fun z : V ↦ (calderonDilate calderonTheta R z : ℂ) :=
          Complex.continuous_ofReal.comp
            (contDiff_calderonDilate contDiff_calderonTheta R).continuous
        exact hint_dil.norm.mono' (hcont_char.smul hcont_dil).aestronglyMeasurable
          (.of_forall fun z ↦ by simp)
    rw [hΘ_sub]
    obtain ⟨Mg, hMg0, hMg⟩ := exists_bound_iteratedFDeriv_calderonG (V := V) 0
    have hprod_int : Integrable (fun p : V × ℝ ↦
        𝐞 (-⟪p.1, ξ⟫) • ((calderonDilate calderonG p.2 p.1 / p.2 : ℝ) : ℂ))
        (volume.prod (volume.restrict (Ioc 1 R))) := by
      have hcont : ContinuousOn (fun p : V × ℝ ↦
          𝐞 (-⟪p.1, ξ⟫) • ((calderonDilate calderonG p.2 p.1 / p.2 : ℝ) : ℂ))
          (univ ×ˢ Ioc 1 R) := by
        refine (hcont_char.comp continuous_fst).continuousOn.smul
          (Complex.continuous_ofReal.comp_continuousOn ?_)
        simp only [calderonDilate_apply]
        refine ContinuousOn.div ?_ continuousOn_snd fun p hp ↦ (zero_lt_one.trans hp.2.1).ne'
        refine ContinuousOn.mul ?_ ?_
        · exact ((continuousOn_pow _).comp continuousOn_snd (fun _ _ ↦ mem_univ _)).inv₀
            fun p hp ↦ pow_ne_zero _ (zero_lt_one.trans hp.2.1).ne'
        · refine contDiff_calderonG.continuous.comp_continuousOn ?_
          have hinv : ContinuousOn (fun p : V × ℝ ↦ p.2⁻¹) ((univ : Set V) ×ˢ Ioc 1 R) :=
            continuousOn_inv₀.comp continuousOn_snd fun p hp ↦ (zero_lt_one.trans hp.2.1).ne'
          exact hinv.smul continuousOn_fst
      have hdom : Integrable (fun p : V × ℝ ↦
          (closedBall (0 : V) R).indicator (fun _ ↦ Mg) p.1)
          (volume.prod (volume.restrict (Ioc 1 R))) := by
        have h1 : Integrable ((closedBall (0 : V) R).indicator (fun _ : V ↦ Mg)) volume :=
          (integrable_indicator_iff measurableSet_closedBall).mpr
            (integrableOn_const measure_closedBall_lt_top.ne)
        have h2 : Integrable (fun _ : ℝ ↦ (1 : ℝ)) (volume.restrict (Ioc 1 R)) :=
          integrableOn_const measure_Ioc_lt_top.ne
        simpa only [mul_one] using h1.mul_prod h2
      have hprod_eq : (volume : Measure V).prod (volume.restrict (Ioc (1 : ℝ) R)) =
          ((volume : Measure V).prod (volume : Measure ℝ)).restrict (univ ×ˢ Ioc 1 R) := by
        rw [← Measure.prod_restrict, Measure.restrict_univ]
      refine hdom.mono' (by
        rw [hprod_eq]
        exact hcont.aestronglyMeasurable (MeasurableSet.prod MeasurableSet.univ measurableSet_Ioc))
        ?_
      rw [hprod_eq]
      refine (ae_restrict_mem (MeasurableSet.prod MeasurableSet.univ measurableSet_Ioc)).mono
        fun p hp ↦ ?_
      have hs1 : 1 < p.2 := hp.2.1
      have hs0 : 0 < p.2 := zero_lt_one.trans hs1
      rw [Circle.norm_smul, Complex.norm_real, Real.norm_eq_abs]
      by_cases hz : p.1 ∈ closedBall (0 : V) R
      · rw [indicator_of_mem hz, calderonDilate_apply, abs_div, abs_mul,
          abs_of_pos (inv_pos.mpr (pow_pos hs0 _)), abs_of_pos hs0]
        have hg0 := hMg (p.2⁻¹ • p.1)
        rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at hg0
        have hpow_le : (p.2 ^ finrank ℝ V)⁻¹ ≤ 1 :=
          inv_le_one_of_one_le₀ (one_le_pow₀ hs1.le)
        calc (p.2 ^ finrank ℝ V)⁻¹ * |calderonG (p.2⁻¹ • p.1)| / p.2
            ≤ 1 * Mg / 1 := by
              refine div_le_div₀ (by linarith : (0 : ℝ) ≤ 1 * Mg)
                (mul_le_mul hpow_le hg0 (abs_nonneg _) zero_le_one)
                zero_lt_one hs1.le
          _ = Mg := by ring
      · rw [indicator_of_notMem hz]
        have hnot : p.1 ∉ closedBall (0 : V) (p.2 * 1) := fun hm ↦
          hz (closedBall_subset_closedBall (by linarith [hp.2.2]) hm)
        have h0 : calderonDilate calderonG p.2 p.1 = 0 :=
          image_eq_zero_of_notMem_tsupport fun hm ↦
            hnot (tsupport_calderonDilate_subset tsupport_calderonG_subset hs0 hm)
        rw [h0]
        simp
    have hpull : ∫ z : V, 𝐞 (-⟪z, ξ⟫) • (((calderonConst V)⁻¹ *
          ∫ s in Ioc 1 R, calderonDilate calderonG s z / s : ℝ) : ℂ) =
        ((calderonConst V)⁻¹ : ℂ) *
          ∫ z : V, ∫ s in Ioc 1 R,
            𝐞 (-⟪z, ξ⟫) • ((calderonDilate calderonG s z / s : ℝ) : ℂ) := by
      rw [← integral_const_mul]
      refine integral_congr_ae (.of_forall fun z ↦ ?_)
      dsimp only
      have hint_s : IntegrableOn (fun s : ℝ ↦ calderonDilate calderonG s z / s)
          (Ioc 1 R) volume :=
        (integrableOn_calderonDilate_calderonG_div zero_lt_one z).mono_set Ioc_subset_Ioi_self
      have hofReal : ((∫ s in Ioc 1 R, calderonDilate calderonG s z / s : ℝ) : ℂ) =
          ∫ s in Ioc 1 R, ((calderonDilate calderonG s z / s : ℝ) : ℂ) := by
        simpa only [Complex.ofRealCLM_apply] using
          (Complex.ofRealCLM.integral_comp_comm hint_s).symm
      rw [Complex.ofReal_mul, hofReal, Complex.ofReal_inv, Circle.smul_def, smul_eq_mul,
        mul_left_comm]
      congr 1
      rw [← integral_const_mul]
      exact integral_congr_ae (.of_forall fun s ↦ by simp [Circle.smul_def])
    rw [hpull, integral_integral_swap hprod_int]
    have hinner : ∀ s ∈ Ioc (1 : ℝ) R,
        ∫ z : V, 𝐞 (-⟪z, ξ⟫) • ((calderonDilate calderonG s z / s : ℝ) : ℂ) =
          ((‖(𝓕 (calderonPsiSchwartz (V := V) 1) : 𝓢(V, ℂ)) (s • ξ)‖ ^ 2 / s : ℝ) : ℂ) :=
      fun s hs ↦ by
        have hs0 : 0 < s := zero_lt_one.trans hs.1
        have hdiv_z : ∫ z : V, 𝐞 (-⟪z, ξ⟫) • ((calderonDilate calderonG s z / s : ℝ) : ℂ) =
            𝓕 (fun z : V ↦ (calderonDilate calderonG s z : ℂ)) ξ / (s : ℂ) := by
          rw [Real.fourier_eq, ← integral_div]
          refine integral_congr_ae (.of_forall fun z ↦ ?_)
          simp only [Complex.ofReal_div, Circle.smul_def, smul_eq_mul, mul_div_assoc]
        rw [hdiv_z]
        have hconv : (fun z : V ↦ (calderonDilate calderonG s z : ℂ)) =
            (calderonPsiSchwartz s : V → ℂ) ⋆[ContinuousLinearMap.mul ℂ ℂ, volume]
              (calderonPsiSchwartz s : V → ℂ) := by
          ext z
          rw [← convolution_calderonPsiT hs0 z, convolution_def]
          have hint_y : Integrable (fun y : V ↦ calderonPsiT s (z - y) * calderonPsiT s y)
              volume := by
            have hpsi_eq : calderonPsiT (V := V) s = calderonDilate calderonPsi s := by
              ext w; rw [calderonPsiT_apply, calderonDilate_apply]
            have hcs : ContDiff ℝ (⊤ : ℕ∞) (calderonPsiT (V := V) s) := by
              rw [hpsi_eq]; exact contDiff_calderonDilate contDiff_calderonPsi s
            have hhc : HasCompactSupport (calderonPsiT (V := V) s) := by
              rw [hpsi_eq]
              exact hasCompactSupport_calderonDilate hasCompactSupport_calderonPsi s
            have hcont_y : Continuous (fun y : V ↦ calderonPsiT s (z - y) * calderonPsiT s y) :=
              (hcs.continuous.comp (continuous_const.sub continuous_id)).mul hcs.continuous
            exact hcont_y.integrable_of_hasCompactSupport hhc.mul_left
          have hofReal : ((∫ y : V, calderonPsiT s (z - y) * calderonPsiT s y : ℝ) : ℂ) =
              ∫ y : V, ((calderonPsiT s (z - y) * calderonPsiT s y : ℝ) : ℂ) := by
            simpa only [Complex.ofRealCLM_apply] using
              (Complex.ofRealCLM.integral_comp_comm hint_y).symm
          rw [hofReal]
          refine integral_congr_ae (.of_forall fun y ↦ ?_)
          simp only [calderonPsiSchwartz_apply, ContinuousLinearMap.mul_apply', Complex.ofReal_mul]
          rw [mul_comm]
        have hft_conv := Real.fourier_mul_convolution_eq
          (calderonPsiSchwartz (V := V) s).integrable
          (calderonPsiSchwartz (V := V) s).integrable ξ
        rw [hconv, hft_conv, ← SchwartzMap.fourier_coe, fourier_calderonPsiSchwartz_apply hs0 ξ]
        have hreal := fourier_calderonPsiSchwartz_conj (V := V) 1 (s • ξ)
        have hsq : (𝓕 (calderonPsiSchwartz (V := V) 1) : 𝓢(V, ℂ)) (s • ξ) *
            (𝓕 (calderonPsiSchwartz (V := V) 1) : 𝓢(V, ℂ)) (s • ξ) =
            (‖(𝓕 (calderonPsiSchwartz (V := V) 1) : 𝓢(V, ℂ)) (s • ξ)‖ ^ 2 : ℂ) := by
          conv_lhs => arg 1; rw [← hreal]
          rw [Complex.conj_mul']
        rw [hsq, ← Complex.ofReal_pow, ← Complex.ofReal_div]
    rw [setIntegral_congr_fun measurableSet_Ioc hinner]
    have hint_f : IntegrableOn (fun s : ℝ ↦
        ‖(𝓕 (calderonPsiSchwartz (V := V) 1) : 𝓢(V, ℂ)) (s • ξ)‖ ^ 2 / s) (Ioc 1 R) volume := by
      have hcont_f : ContinuousOn (fun s : ℝ ↦
          ‖(𝓕 (calderonPsiSchwartz (V := V) 1) : 𝓢(V, ℂ)) (s • ξ)‖ ^ 2 / s) (Icc 1 R) :=
        (((𝓕 (calderonPsiSchwartz (V := V) 1) : 𝓢(V, ℂ)).continuous.comp
          (continuous_id.smul continuous_const)).norm.pow 2).continuousOn.div
          continuousOn_id fun s hs ↦ (zero_lt_one.trans_le hs.1).ne'
      exact (hcont_f.integrableOn_Icc).mono_set Ioc_subset_Icc_self
    have hofReal_f : ∫ x in Ioc (1 : ℝ) R,
        ((‖(𝓕 (calderonPsiSchwartz (V := V) 1) : 𝓢(V, ℂ)) (x • ξ)‖ ^ 2 / x : ℝ) : ℂ) =
        ((∫ x in Ioc (1 : ℝ) R,
          ‖(𝓕 (calderonPsiSchwartz (V := V) 1) : 𝓢(V, ℂ)) (x • ξ)‖ ^ 2 / x : ℝ) : ℂ) := by
      simpa only [Complex.ofRealCLM_apply] using Complex.ofRealCLM.integral_comp_comm hint_f
    rw [hofReal_f, ← Complex.ofReal_inv, ← Complex.ofReal_mul]
    congr 2
    have hrad : ∀ s ∈ Ioc (1 : ℝ) R,
        ‖(𝓕 (calderonPsiSchwartz (V := V) 1) : 𝓢(V, ℂ)) (s • ξ)‖ ^ 2 / s =
          ‖ξ‖ * (‖(𝓕 (calderonPsiSchwartz (V := V) 1) : 𝓢(V, ℂ))
            ((s * ‖ξ‖) • calderonUnitVec)‖ ^ 2 / (s * ‖ξ‖)) := fun s hs ↦ by
      have hs0 : 0 < s := zero_lt_one.trans hs.1
      have heq : (𝓕 (calderonPsiSchwartz (V := V) 1) : 𝓢(V, ℂ)) (s • ξ) =
          (𝓕 (calderonPsiSchwartz (V := V) 1) : 𝓢(V, ℂ)) ((s * ‖ξ‖) • calderonUnitVec) := by
        rw [SchwartzMap.fourier_coe]
        refine fourier_eq_of_norm_eq (fun x y hxy ↦ ?_) ?_
        · simp only [calderonPsiSchwartz_apply, calderonPsiT_apply, one_pow, inv_one, one_smul,
            one_mul, calderonPsi_eq_of_norm_eq hxy]
        · rw [norm_smul, norm_smul, Real.norm_of_nonneg hs0.le,
            Real.norm_of_nonneg (mul_pos hs0 hξn).le, norm_calderonUnitVec, mul_one]
      rw [heq]; field_simp [hξn.ne']
    rw [setIntegral_congr_fun measurableSet_Ioc hrad, integral_const_mul,
      ← intervalIntegral.integral_of_le hR,
      intervalIntegral.integral_comp_mul_right
        (fun u : ℝ ↦ ‖(𝓕 (calderonPsiSchwartz (V := V) 1) : 𝓢(V, ℂ))
          (u • calderonUnitVec)‖ ^ 2 / u) hξn.ne',
      one_mul, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hξn.ne', one_mul,
      intervalIntegral.integral_of_le (by nlinarith)]
  have hft_eq : ∀ {ξ : V}, ξ ≠ 0 →
      (𝓕 ΘS : 𝓢(V, ℂ)) ξ = (((calderonConst V)⁻¹ *
        ∫ u in Ioi ‖ξ‖,
          ‖(𝓕 (calderonPsiSchwartz (V := V) 1) : 𝓢(V, ℂ))
            (u • calderonUnitVec)‖ ^ 2 / u : ℝ) : ℂ) := by
    intro ξ hξ
    have hξn : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
    have hlim_zero : Tendsto (fun R : ℝ ↦ (𝓕 ΘS : 𝓢(V, ℂ)) (R • ξ)) atTop (𝓝 0) := by
      obtain ⟨C, hC⟩ := (𝓕 ΘS : 𝓢(V, ℂ)).decay' 1 0
      refine squeeze_zero_norm' (a := fun R : ℝ ↦ max C 0 / (R * ‖ξ‖)) ?_ ?_
      · filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
        have h := hC (R • ξ)
        rw [pow_one, norm_iteratedFDeriv_zero, norm_smul, Real.norm_of_nonneg hR.le] at h
        exact (le_div_iff₀' (mul_pos hR hξn)).mpr (h.trans (le_max_left _ _))
      · have h1 : Tendsto (fun R : ℝ ↦ R * ‖ξ‖) atTop atTop :=
          tendsto_id.atTop_mul_const hξn
        exact tendsto_const_nhds.div_atTop h1
    have hlim_lhs : Tendsto (fun R : ℝ ↦ (𝓕 ΘS : 𝓢(V, ℂ)) ξ - (𝓕 ΘS : 𝓢(V, ℂ)) (R • ξ))
        atTop (𝓝 ((𝓕 ΘS : 𝓢(V, ℂ)) ξ)) := by
      simpa only [sub_zero] using tendsto_const_nhds.sub hlim_zero
    have hlim_rhs : Tendsto (fun R : ℝ ↦
        (((calderonConst V)⁻¹ *
          ∫ u in Ioc ‖ξ‖ (R * ‖ξ‖),
            ‖(𝓕 (calderonPsiSchwartz (V := V) 1) : 𝓢(V, ℂ))
              (u • calderonUnitVec)‖ ^ 2 / u : ℝ) : ℂ))
        atTop (𝓝 (((calderonConst V)⁻¹ *
          ∫ u in Ioi ‖ξ‖,
            ‖(𝓕 (calderonPsiSchwartz (V := V) 1) : 𝓢(V, ℂ))
              (u • calderonUnitVec)‖ ^ 2 / u : ℝ) : ℂ)) := by
      refine Complex.continuous_ofReal.continuousAt.tendsto.comp ?_
      refine tendsto_const_nhds.mul ?_
      set g : ℝ → ℝ := fun u ↦
        ‖(𝓕 (calderonPsiSchwartz (V := V) 1) : 𝓢(V, ℂ)) (u • calderonUnitVec)‖ ^ 2 / u
      have hg_int : IntegrableOn g (Ioi ‖ξ‖) volume :=
        integrableOn_calderonConst.mono_set (Ioi_subset_Ioi hξn.le)
      have hconv : Tendsto (fun R : ℝ ↦ ∫ u in Ioi ‖ξ‖, (Iic (R * ‖ξ‖)).indicator g u)
          atTop (𝓝 (∫ u in Ioi ‖ξ‖, g u)) := by
        refine tendsto_integral_filter_of_dominated_convergence (fun u ↦ ‖g u‖)
          (.of_forall fun R ↦ hg_int.aestronglyMeasurable.indicator measurableSet_Iic)
          (.of_forall fun R ↦ .of_forall fun u ↦ norm_indicator_le_norm_self g u)
          hg_int.norm (.of_forall fun u ↦ ?_)
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [eventually_ge_atTop (u / ‖ξ‖)] with R hR
        rw [indicator_of_mem (show u ≤ R * ‖ξ‖ from (div_le_iff₀ hξn).mp hR)]
      refine hconv.congr' ?_
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with R _
      rw [setIntegral_indicator measurableSet_Iic, Ioi_inter_Iic]
    exact tendsto_nhds_unique hlim_lhs
      (hlim_rhs.congr' (by filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hR
                           exact (hdiff_ft hξ hR).symm))
  have hlim_zero_l : Tendsto (fun t : ℝ ↦ (𝓕 ΘS : 𝓢(V, ℂ)) (t • calderonUnitVec))
      (𝓝[>] 0) (𝓝 ((𝓕 ΘS : 𝓢(V, ℂ)) 0)) := by
    have hcont : Continuous (fun t : ℝ ↦ (𝓕 ΘS : 𝓢(V, ℂ)) (t • calderonUnitVec)) :=
      (𝓕 ΘS : 𝓢(V, ℂ)).continuous.comp (continuous_id.smul continuous_const)
    have h1 := hcont.continuousWithinAt (s := Ioi 0) (x := 0)
    rw [ContinuousWithinAt, zero_smul] at h1
    exact h1
  have hlim_zero_r : Tendsto (fun t : ℝ ↦
      (((calderonConst V)⁻¹ *
        ∫ u in Ioi t,
          ‖(𝓕 (calderonPsiSchwartz (V := V) 1) : 𝓢(V, ℂ))
            (u • calderonUnitVec)‖ ^ 2 / u : ℝ) : ℂ))
      (𝓝[>] 0) (𝓝 (1 : ℂ)) := by
    have h1 : (((calderonConst V)⁻¹ * calderonConst V : ℝ) : ℂ) = 1 := by
      rw [inv_mul_cancel₀ calderonConst_pos.ne', Complex.ofReal_one]
    rw [← h1]
    refine Complex.continuous_ofReal.continuousAt.tendsto.comp ?_
    refine tendsto_const_nhds.mul ?_
    set g : ℝ → ℝ := fun u ↦
      ‖(𝓕 (calderonPsiSchwartz (V := V) 1) : 𝓢(V, ℂ)) (u • calderonUnitVec)‖ ^ 2 / u
    have hg_int : IntegrableOn g (Ioi 0) volume := integrableOn_calderonConst
    have hconv : Tendsto (fun t : ℝ ↦ ∫ u in Ioi (0 : ℝ), (Ioi t).indicator g u)
        (𝓝[>] 0) (𝓝 (∫ u in Ioi (0 : ℝ), g u)) := by
      refine tendsto_integral_filter_of_dominated_convergence (fun u ↦ ‖g u‖)
        (.of_forall fun t ↦ hg_int.aestronglyMeasurable.indicator measurableSet_Ioi)
        (.of_forall fun t ↦ .of_forall fun u ↦ norm_indicator_le_norm_self g u)
        hg_int.norm ((ae_restrict_mem measurableSet_Ioi).mono fun u hu ↦ ?_)
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT hu] with t ht
      rw [indicator_of_mem ht.2]
    rw [calderonConst_eq]
    refine hconv.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [setIntegral_indicator measurableSet_Ioi, inter_eq_right.mpr (Ioi_subset_Ioi ht.le)]
  have hEq : (𝓕 ΘS : 𝓢(V, ℂ)) 0 = 1 := by
    refine tendsto_nhds_unique hlim_zero_l (hlim_zero_r.congr' ?_)
    filter_upwards [self_mem_nhdsWithin] with t ht
    have hne : t • (calderonUnitVec (V := V)) ≠ 0 := by
      intro h0
      have := congrArg norm h0
      rw [norm_smul, Real.norm_of_nonneg (mem_Ioi.mp ht).le, norm_calderonUnitVec, mul_one,
        norm_zero] at this
      exact (mem_Ioi.mp ht).ne' this
    have hnorm : ‖t • (calderonUnitVec (V := V))‖ = t := by
      rw [norm_smul, Real.norm_of_nonneg (mem_Ioi.mp ht).le, norm_calderonUnitVec, mul_one]
    simpa only [hnorm] using (hft_eq hne).symm
  rw [SchwartzMap.fourier_coe, Real.fourier_eq] at hEq
  simp only [inner_zero_right, neg_zero, AddChar.map_zero_eq_one, one_smul, hΘS_apply] at hEq
  have hofReal : (∫ v : V, (calderonTheta v : ℂ)) = ((∫ v : V, calderonTheta v : ℝ) : ℂ) := by
    simpa only [Complex.ofRealCLM_apply] using
      Complex.ofRealCLM.integral_comp_comm (integrable_calderonTheta (V := V))
  rw [hofReal] at hEq
  exact Complex.ofReal_injective hEq

/-- Convolution `Θ_t * φ` of a real test function with the dilated reproducing kernel `Θ_t`. -/
noncomputable def calderonThetaConvTest (t : ℝ) (φ : 𝓓((⊤ : Opens V), ℝ)) :
    𝓓((⊤ : Opens V), ℝ) where
  toFun := calderonDilate calderonTheta t ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] (φ : V → ℝ)
  contDiff' := φ.hasCompactSupport.contDiff_convolution_right _
    (contDiff_calderonDilate contDiff_calderonTheta t).continuous.locallyIntegrable φ.contDiff
  hasCompactSupport' :=
    (hasCompactSupport_calderonDilate hasCompactSupport_calderonTheta t).convolution _
      φ.hasCompactSupport
  tsupport_subset' := subset_univ _

@[simp]
theorem calderonThetaConvTest_apply (t : ℝ) (φ : 𝓓((⊤ : Opens V), ℝ)) (x : V) :
    calderonThetaConvTest t φ x =
      ∫ y : V, calderonDilate calderonTheta t y * φ (x - y) := by
  rfl

theorem tsupport_calderonThetaConvTest_subset {t : ℝ} (ht : 0 < t) (φ : 𝓓((⊤ : Opens V), ℝ)) :
    tsupport (calderonThetaConvTest t φ : V → ℝ) ⊆ closedBall (0 : V) t + tsupport (φ : V → ℝ) := by
  have h2 : tsupport (calderonDilate calderonTheta t) ⊆ closedBall (0 : V) t := by
    simpa only [mul_one] using tsupport_calderonDilate_subset tsupport_calderonTheta_subset ht
  have hclosed : IsClosed (closedBall (0 : V) t + tsupport (φ : V → ℝ)) :=
    ((isCompact_closedBall (0 : V) t).add φ.hasCompactSupport.isCompact).isClosed
  refine closure_minimal ((support_convolution_subset _).trans ?_) hclosed
  exact add_subset_add (subset_closure.trans h2) subset_closure

theorem iteratedFDeriv_calderonThetaConvTest (t : ℝ) (φ : 𝓓((⊤ : Opens V), ℝ)) (k : ℕ) :
    iteratedFDeriv ℝ k (calderonThetaConvTest t φ : V → ℝ) =
      calderonDilate calderonTheta t ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
        iteratedFDeriv ℝ k (φ : V → ℝ) :=
  φ.hasCompactSupport.iteratedFDeriv_convolution_right _
    (contDiff_calderonDilate contDiff_calderonTheta t).continuous.locallyIntegrable
    φ.contDiff (by simp)

/-- As `ε → 0⁺`, `Θ_ε * φ → φ` in the LF topology of `𝓓(⊤, ℝ)`. -/
theorem tendsto_calderonThetaConvTest (φ : 𝓓((⊤ : Opens V), ℝ)) :
    Tendsto (fun m : ℕ ↦ calderonThetaConvTest ((m + 1 : ℝ)⁻¹) φ) atTop (𝓝 φ) := by
  set K : Set V := closedBall (0 : V) 1 + tsupport (φ : V → ℝ)
  have hK : IsCompact K := (isCompact_closedBall (0 : V) 1).add φ.hasCompactSupport.isCompact
  have hsupp : ∀ m : ℕ, tsupport (calderonThetaConvTest ((m + 1 : ℝ)⁻¹) φ : V → ℝ) ⊆ K :=
    fun m ↦ by
      have hm_pos : (0 : ℝ) < ((m + 1 : ℝ)⁻¹) := inv_pos.mpr (by positivity)
      have hm_le : ((m + 1 : ℝ)⁻¹) ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
      exact (tsupport_calderonThetaConvTest_subset hm_pos φ).trans
        (add_subset_add (closedBall_subset_closedBall hm_le) Subset.rfl)
  refine TestFunction.tendsto_of_tendstoUniformly_iteratedFDeriv hK (subset_univ _) hsupp
    fun k _ ↦ ?_
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  set L1 : ℝ := ∫ y : V, ‖calderonTheta y‖
  have hL1_nn : 0 ≤ L1 := integral_nonneg fun _ ↦ norm_nonneg _
  set η : ℝ := ε / (L1 + 1)
  have hη : 0 < η := div_pos hε (by linarith)
  have huc : UniformContinuous (iteratedFDeriv ℝ k (φ : V → ℝ)) :=
    (φ.hasCompactSupport.iteratedFDeriv k).uniformContinuous_of_continuous
      (φ.contDiff.continuous_iteratedFDeriv (by simp))
  obtain ⟨δ, hδ, hδ_uc⟩ := Metric.uniformContinuous_iff.mp huc η hη
  obtain ⟨N, hN⟩ := exists_nat_gt (δ⁻¹)
  filter_upwards [eventually_ge_atTop N] with m hm x
  have hm_pos : (0 : ℝ) < (m + 1 : ℝ)⁻¹ := inv_pos.mpr (by positivity)
  have hm_lt : (m + 1 : ℝ)⁻¹ < δ := by
    rw [inv_lt_comm₀ (by positivity) hδ]
    exact lt_of_lt_of_le hN (by exact_mod_cast Nat.le_succ_of_le hm)
  rw [dist_comm, dist_eq_norm, iteratedFDeriv_calderonThetaConvTest]
  have hint_dil : Integrable (calderonDilate (calderonTheta (V := V)) (m + 1 : ℝ)⁻¹)
      (volume : Measure V) :=
    (contDiff_calderonDilate contDiff_calderonTheta _).continuous.integrable_of_hasCompactSupport
      (hasCompactSupport_calderonDilate hasCompactSupport_calderonTheta _)
  have hint_one : ∫ y : V, calderonDilate calderonTheta (m + 1 : ℝ)⁻¹ y = 1 :=
    (integral_calderonDilate hm_pos).trans integral_calderonTheta
  have hdiff : (calderonDilate calderonTheta (m + 1 : ℝ)⁻¹ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
        iteratedFDeriv ℝ k (φ : V → ℝ)) x - iteratedFDeriv ℝ k (φ : V → ℝ) x =
      ∫ y : V, calderonDilate calderonTheta (m + 1 : ℝ)⁻¹ y •
        (iteratedFDeriv ℝ k (φ : V → ℝ) (x - y) - iteratedFDeriv ℝ k (φ : V → ℝ) x) := by
    have hconst : iteratedFDeriv ℝ k (φ : V → ℝ) x =
        ∫ y : V, calderonDilate calderonTheta (m + 1 : ℝ)⁻¹ y •
          iteratedFDeriv ℝ k (φ : V → ℝ) x := by
      rw [integral_smul_const, hint_one, one_smul]
    conv_lhs => rw [hconst, convolution_def]
    rw [← integral_sub]
    · refine integral_congr_ae (.of_forall fun y ↦ ?_)
      simp only [ContinuousLinearMap.lsmul_apply, smul_sub]
    · exact ((φ.hasCompactSupport.iteratedFDeriv k).convolutionExists_right
        (ContinuousLinearMap.lsmul ℝ ℝ)
        (contDiff_calderonDilate contDiff_calderonTheta _).continuous.locallyIntegrable
        (φ.contDiff.continuous_iteratedFDeriv (by simp)) x)
    · exact hint_dil.smul_const _
  rw [hdiff]
  have hnorm_dil : ∫ y : V, ‖calderonDilate calderonTheta (m + 1 : ℝ)⁻¹ y‖ = L1 := by
    have hfun : (fun y : V ↦ ‖calderonDilate calderonTheta (m + 1 : ℝ)⁻¹ y‖) =
        calderonDilate (fun y : V ↦ ‖calderonTheta y‖) (m + 1 : ℝ)⁻¹ := by
      ext y
      simp only [calderonDilate_apply, norm_mul, norm_inv,
        Real.norm_of_nonneg (pow_pos hm_pos _).le]
    rw [hfun, integral_calderonDilate hm_pos]
  calc ‖∫ y : V, calderonDilate calderonTheta (m + 1 : ℝ)⁻¹ y •
          (iteratedFDeriv ℝ k (φ : V → ℝ) (x - y) - iteratedFDeriv ℝ k (φ : V → ℝ) x)‖
      ≤ ∫ y : V, ‖calderonDilate calderonTheta (m + 1 : ℝ)⁻¹ y •
          (iteratedFDeriv ℝ k (φ : V → ℝ) (x - y) - iteratedFDeriv ℝ k (φ : V → ℝ) x)‖ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ y : V, ‖calderonDilate calderonTheta (m + 1 : ℝ)⁻¹ y‖ * η := by
        refine integral_mono_of_nonneg (.of_forall fun _ ↦ norm_nonneg _)
          (hint_dil.norm.mul_const η) (.of_forall fun y ↦ ?_)
        dsimp only
        by_cases hy : y ∈ closedBall (0 : V) ((m + 1 : ℝ)⁻¹)
        · rw [norm_smul]
          refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
          have hdist : dist (x - y) x < δ := by
            rw [dist_eq_norm, sub_sub_cancel_left, norm_neg]
            exact (mem_closedBall_zero_iff.mp hy).trans_lt hm_lt
          rw [← dist_eq_norm]
          exact (hδ_uc hdist).le
        · have hzero : calderonDilate calderonTheta (m + 1 : ℝ)⁻¹ y = 0 :=
            image_eq_zero_of_notMem_tsupport fun hm' ↦ hy <| by
              simpa only [mul_one] using
                tsupport_calderonDilate_subset tsupport_calderonTheta_subset hm_pos hm'
          rw [hzero]
          simp
    _ = L1 * η := by rw [integral_mul_const, hnorm_dil]
    _ < ε := by
        rw [show ε = (L1 + 1) * η from (mul_div_cancel₀ ε (by linarith)).symm]
        exact mul_lt_mul_of_pos_right (by linarith) hη

end ReproducingKernel

end MeasureTheory

end
