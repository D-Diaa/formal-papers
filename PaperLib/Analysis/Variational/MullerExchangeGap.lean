module

public import PaperLib.Analysis.LiebThirring.HartreeFockMuller
public import PaperLib.Analysis.Spectral.RuminLiebThirring

import PaperLib.Analysis.PositiveTrace
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Pow.Integral

/-!
# Müller–Hartree–Fock Exchange Gap and A Priori Kinetic Energy Bound

This module establishes the operator-theoretic exchange comparison and kinetic-energy a priori
estimates needed for Siedentop's $o(Z^{5/3})$ asymptotics comparing the neutral atomic Müller and
Hartree–Fock ground-state energies:

1. **Monotonicity of one-body density and kinetic energy**: for $0 \le \gamma \le 1$ admissible,
   $\gamma(1 - \gamma)$ is also admissible with $T(\gamma(1 - \gamma)) \le T(\gamma)$.
2. **Optimized Hardy–exchange bound**:
   $$X(\sqrt{\gamma}) \le \sqrt{2\,T(\gamma)\,\mathrm{Tr}(\gamma)}.$$
3. **Müller–Hartree–Fock exchange gap** (Siedentop 2009):
   $$\mathcal{E}_Z^{\mathrm{HF}}(\gamma) - \mathcal{E}_Z^{\mathrm{M}}(\gamma)
     = X(\sqrt{\gamma}) - X(\gamma)
     \le 2\sqrt{X(\gamma)\,X(\sqrt{\gamma(1-\gamma)})} + X(\sqrt{\gamma(1-\gamma)})$$
   and its explicit upper bound in terms of $T(\gamma)$, $\mathrm{Tr}(\gamma)$, and
   $\mathrm{Tr}(\gamma(1-\gamma))$.
4. **Ball-localized Coulomb Young bound and $O(Z^{7/3})$ kinetic a priori bound**: for every
   fixed spin multiplicity $q \ge 1$, every $Z \ge 1$, and every $\gamma \in \mathfrak{Q}_Z$ with
   $\mathcal{E}_Z^{\mathrm{M}}(\gamma) \le 0$,
   $$T(\gamma) \le C_q\,Z^{7/3}.$$

## Main declarations

* `PaperLib.Variational.IsAdmissibleDensityMatrix.comp_one_sub`
* `PaperLib.Variational.exchangeEnergy_posSqrt_le_sqrt`
* `PaperLib.Variational.exchangeEnergy_posSqrt_sub_self_le`
* `PaperLib.Variational.hartreeFockEnergy_sub_mullerEnergy_le`
* `PaperLib.Variational.exists_ball_coulomb_young_bound`
* `PaperLib.Variational.spinKineticEnergy_le_of_mullerEnergy_nonpos`

## References

* H. Siedentop, *Das asymptotische Verhalten der Grundzustandsenergie des Müllerfunktionals für
  schwere Atome*, J. Phys. A **42** (2009), 085201, Section 2.
* E. H. Lieb and R. Seiringer, *The Stability of Matter in Quantum Mechanics*, Cambridge University
  Press (2010), Chapter 4.
-/

public section

noncomputable section

open Filter Finset MeasureTheory Metric Set Topology InnerProductSpace ContinuousLinearMap
open scoped ENNReal NNReal InnerProductSpace ComplexConjugate

namespace PaperLib.Variational

private abbrev R3 := EuclideanSpace ℝ (Fin 3)

/-! ### 1. Monotonicity of One-Body Density and Kinetic Energy -/

section KineticMonotonicity

private lemma spatialIndicator_memLp (s : Set R3) (hs : MeasurableSet s)
    (f : Lp ℂ 2 (volume : Measure R3)) :
    MemLp (s.indicator (f : R3 → ℂ)) 2 (volume : Measure R3) :=
  (Lp.memLp f).indicator hs.nullMeasurableSet

private noncomputable def spatialIndicatorCLM (s : Set R3) (hs : MeasurableSet s) :
    Lp ℂ 2 (volume : Measure R3) →L[ℂ] Lp ℂ 2 (volume : Measure R3) :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ (spatialIndicator_memLp s hs f).toLp (s.indicator f)
      map_add' := fun f g ↦ Lp.ext <| by
        filter_upwards [(spatialIndicator_memLp s hs (f + g)).coeFn_toLp,
          Lp.coeFn_add ((spatialIndicator_memLp s hs f).toLp _)
            ((spatialIndicator_memLp s hs g).toLp _),
          (spatialIndicator_memLp s hs f).coeFn_toLp,
          (spatialIndicator_memLp s hs g).coeFn_toLp,
          Lp.coeFn_add f g] with x h1 h2 h3 h4 h5
        rw [h1, h2, Pi.add_apply, h3, h4]
        by_cases hx : x ∈ s
        · simp only [Set.indicator_of_mem hx, h5, Pi.add_apply]
        · simp only [Set.indicator_of_notMem hx, add_zero]
      map_smul' := fun c f ↦ Lp.ext <| by
        filter_upwards [(spatialIndicator_memLp s hs (c • f)).coeFn_toLp,
          Lp.coeFn_smul c ((spatialIndicator_memLp s hs f).toLp _),
          (spatialIndicator_memLp s hs f).coeFn_toLp,
          Lp.coeFn_smul c f] with x h1 h2 h3 h4
        rw [RingHom.id_apply, h1, h2, Pi.smul_apply, h3]
        by_cases hx : x ∈ s
        · simp only [Set.indicator_of_mem hx, h4, Pi.smul_apply]
        · simp only [Set.indicator_of_notMem hx, smul_zero] }
    1 fun f ↦ by
      change ‖(spatialIndicator_memLp s hs f).toLp (s.indicator f)‖ ≤ 1 * ‖f‖
      rw [one_mul, Lp.norm_def, Lp.norm_def]
      refine ENNReal.toReal_mono (Lp.memLp f).eLpNorm_ne_top ?_
      have h1 : eLpNorm (s.indicator (f : R3 → ℂ)) 2 volume ≤
          eLpNorm (f : R3 → ℂ) 2 volume := by
        rw [eLpNorm_eq_eLpNorm' (by norm_num) (by norm_num)
            ((Lp.aestronglyMeasurable f).indicator hs),
          eLpNorm_eq_eLpNorm' (by norm_num) (by norm_num) (Lp.aestronglyMeasurable f),
          eLpNorm', eLpNorm']
        gcongr with x
        by_cases hx : x ∈ s <;> simp [hx]
      calc eLpNorm ((spatialIndicator_memLp s hs f).toLp (s.indicator f) : R3 → ℂ) 2 volume
          = eLpNorm (s.indicator (f : R3 → ℂ)) 2 volume :=
            eLpNorm_congr_ae (spatialIndicator_memLp s hs f).coeFn_toLp
        _ ≤ eLpNorm (f : R3 → ℂ) 2 volume := h1

private lemma isSelfAdjoint_spatialIndicatorCLM (s : Set R3) (hs : MeasurableSet s) :
    IsSelfAdjoint (spatialIndicatorCLM s hs) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro f g
  rw [L2.inner_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [(spatialIndicator_memLp s hs f).coeFn_toLp,
    (spatialIndicator_memLp s hs g).coeFn_toLp] with x hf hg
  change ⟪(spatialIndicatorCLM s hs f : R3 → ℂ) x, g x⟫_ℂ =
    ⟪f x, (spatialIndicatorCLM s hs g : R3 → ℂ) x⟫_ℂ
  change (spatialIndicatorCLM s hs f : R3 → ℂ) x = s.indicator (f : R3 → ℂ) x at hf
  change (spatialIndicatorCLM s hs g : R3 → ℂ) x = s.indicator (g : R3 → ℂ) x at hg
  rw [hf, hg]
  by_cases hx : x ∈ s <;> simp [hx]

private lemma norm_sq_spatialIndicatorCLM (s : Set R3) (hs : MeasurableSet s)
    (f : Lp ℂ 2 (volume : Measure R3)) :
    ENNReal.ofReal (‖spatialIndicatorCLM s hs f‖ ^ 2) = ∫⁻ x in s, ‖f x‖ₑ ^ 2 := by
  have hnorm : ENNReal.ofReal (‖spatialIndicatorCLM s hs f‖ ^ 2) =
      ∫⁻ x : R3, ‖(spatialIndicatorCLM s hs f : R3 → ℂ) x‖ₑ ^ 2 := by
    let g := spatialIndicatorCLM s hs f
    have h1 := Lp.norm_def g
    rw [eLpNorm_eq_eLpNorm' (by norm_num) (by norm_num) (Lp.aestronglyMeasurable g), eLpNorm'] at h1
    simp only [ENNReal.toReal_ofNat, one_div] at h1
    have hfin : (∫⁻ x : R3, ‖(g : R3 → ℂ) x‖ₑ ^ (2 : ℝ)) ≠ ⊤ := by
      have hlt := (Lp.memLp g).eLpNorm_lt_top
      rw [eLpNorm_eq_eLpNorm' (by norm_num) (by norm_num) (Lp.aestronglyMeasurable g),
        eLpNorm'] at hlt
      simp only [ENNReal.toReal_ofNat, one_div] at hlt
      intro htop
      rw [htop, ENNReal.top_rpow_of_pos (by norm_num : (0 : ℝ) < 2⁻¹)] at hlt
      exact lt_irrefl _ hlt
    change ENNReal.ofReal (‖g‖ ^ 2) = ∫⁻ x : R3, ‖(g : R3 → ℂ) x‖ₑ ^ 2
    rw [h1, ← ENNReal.toReal_pow, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul,
      show (2⁻¹ : ℝ) * (2 : ℕ) = 1 by norm_num, ENNReal.rpow_one, ENNReal.ofReal_toReal hfin]
    exact lintegral_congr fun x ↦ ENNReal.rpow_natCast _ 2
  rw [hnorm]
  have hcongr : (fun x : R3 ↦ ‖(spatialIndicatorCLM s hs f : R3 → ℂ) x‖ₑ ^ 2) =ᵐ[volume]
      s.indicator (fun x : R3 ↦ ‖f x‖ₑ ^ 2) := by
    filter_upwards [(spatialIndicator_memLp s hs f).coeFn_toLp] with x hx
    change (spatialIndicatorCLM s hs f : R3 → ℂ) x = s.indicator (f : R3 → ℂ) x at hx
    rw [hx]
    by_cases hx' : x ∈ s <;> simp [hx']
  rw [lintegral_congr_ae hcongr, lintegral_indicator hs]

private lemma sandwich_nonneg
    {M T : Lp ℂ 2 (volume : Measure R3) →L[ℂ] Lp ℂ 2 (volume : Measure R3)}
    (hM : IsSelfAdjoint M) (hT : 0 ≤ T) : 0 ≤ M ∘L T ∘L M := by
  rw [ContinuousLinearMap.nonneg_iff_isPositive, ContinuousLinearMap.isPositive_iff_complex]
  intro f
  have hinner : ⟪(M ∘L T ∘L M) f, f⟫_ℂ = ⟪T (M f), M f⟫_ℂ := by
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      ← ContinuousLinearMap.adjoint_inner_right, hM.adjoint_eq]
  rw [hinner]
  exact (ContinuousLinearMap.isPositive_iff_complex T).mp
    (ContinuousLinearMap.nonneg_iff_isPositive.mp hT) (M f)

private lemma sandwich_le
    {M A B : Lp ℂ 2 (volume : Measure R3) →L[ℂ] Lp ℂ 2 (volume : Measure R3)}
    (hM : IsSelfAdjoint M) (hAB : A ≤ B) : M ∘L A ∘L M ≤ M ∘L B ∘L M := by
  have hdiff : M ∘L B ∘L M - M ∘L A ∘L M = M ∘L (B - A) ∘L M := by
    ext f; simp [ContinuousLinearMap.comp_apply]
  rw [ContinuousLinearMap.le_def, hdiff]
  exact ContinuousLinearMap.nonneg_iff_isPositive.mp
    (sandwich_nonneg hM (ContinuousLinearMap.nonneg_iff_isPositive.mpr
      (ContinuousLinearMap.le_def.mp hAB)))

private lemma nuclearENorm_spatialIndicator_sandwich (s : Set R3) (hs : MeasurableSet s)
    {T : Lp ℂ 2 (volume : Measure R3) →L[ℂ] Lp ℂ 2 (volume : Measure R3)}
    (hT_pos : 0 ≤ T) (hT_tr : T.nuclearENorm ≠ ∞) :
    (spatialIndicatorCLM s hs ∘L T ∘L spatialIndicatorCLM s hs).nuclearENorm =
      ∫⁻ x in s, ENNReal.ofReal (LiebThirring.oneBodyDensity T x) := by
  let M := spatialIndicatorCLM s hs
  have hM_sa : IsSelfAdjoint M := isSelfAdjoint_spatialIndicatorCLM s hs
  have hS_pos : 0 ≤ M ∘L T ∘L M := sandwich_nonneg hM_sa hT_pos
  have hS_fin : (M ∘L T ∘L M).nuclearENorm < ⊤ :=
    (ContinuousLinearMap.nuclearENorm_comp_comp_le M T M).trans_lt
      (ENNReal.mul_lt_top (ENNReal.mul_lt_top eNorm_ne_top.lt_top hT_tr.lt_top) eNorm_ne_top.lt_top)
  have hS_mem : M ∘L T ∘L M ∈
      ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge
        (Lp ℂ 2 (volume : Measure R3)) (Lp ℂ 2 (volume : Measure R3))).finiteSubmodule := by
    rw [TauCeti.OperatorGauge.mem_finiteSubmodule,
      TauCeti.OperatorIdealFamily.operatorGauge_apply,
      TauCeti.OperatorIdealFamily.gauge_traceClass]
    exact hS_fin
  obtain ⟨ξ, lam, hlam_nn, hξ_norm, _, hξ_orth, _, _, _, hquad⟩ :=
    LiebThirring.exists_spectral_decomposition_of_isPositive_traceClass hT_pos hT_tr
  obtain ⟨ι, b, -⟩ := exists_hilbertBasis ℂ (Lp ℂ 2 (volume : Measure R3))
  have htr_re : (M ∘L T ∘L M).nuclearENorm.toReal =
      ∑' i : ι, (⟪b i, (M ∘L T ∘L M) (b i)⟫_ℂ).re := by
    rw [← PaperLib.ContinuousLinearMap.re_operatorTrace_eq_nuclearENorm_of_isPositive
      (ContinuousLinearMap.nonneg_iff_isPositive.mp hS_pos) hS_fin,
      ← ContinuousLinearMap.tsum_inner_apply_eq_operatorTrace_of_mem_traceClass hS_mem b]
    have hsum_c : Summable (fun i : ι ↦ ⟪b i, (M ∘L T ∘L M) (b i)⟫_ℂ) :=
      (ContinuousLinearMap.summable_norm_inner_apply_of_mem_traceClass hS_mem b).of_norm
    exact (Complex.reCLM.hasSum hsum_c.hasSum).tsum_eq.symm
  have hdiag_nn (i : ι) : 0 ≤ (⟪b i, (M ∘L T ∘L M) (b i)⟫_ℂ).re := by
    have hpos := (ContinuousLinearMap.isPositive_iff_complex _).mp
      (ContinuousLinearMap.nonneg_iff_isPositive.mp hS_pos) (b i)
    rw [← inner_conj_symm, Complex.conj_re]; exact hpos.2
  have hdiag_sum : Summable (fun i : ι ↦ (⟪b i, (M ∘L T ∘L M) (b i)⟫_ℂ).re) :=
    Complex.reCLM.summable
      ((ContinuousLinearMap.summable_norm_inner_apply_of_mem_traceClass hS_mem b).of_norm)
  have hS_enn : (M ∘L T ∘L M).nuclearENorm =
      ∑' i : ι, ENNReal.ofReal (⟪b i, (M ∘L T ∘L M) (b i)⟫_ℂ).re := by
    rw [← ENNReal.ofReal_toReal hS_fin.ne, htr_re,
      ENNReal.ofReal_tsum_of_nonneg hdiag_nn hdiag_sum]
  have hterm (i : ι) : ENNReal.ofReal (⟪b i, (M ∘L T ∘L M) (b i)⟫_ℂ).re =
      ∑' n : ℕ, ENNReal.ofReal (lam n) * ‖⟪b i, M (ξ n)⟫_ℂ‖ₑ ^ 2 := by
    have hinner : ⟪b i, (M ∘L T ∘L M) (b i)⟫_ℂ = ⟪M (b i), T (M (b i))⟫_ℂ := by
      have h1 := ContinuousLinearMap.adjoint_inner_right M (b i) (T (M (b i)))
      rw [hM_sa.adjoint_eq] at h1
      exact h1
    rw [hinner, ← (hquad (M (b i))).tsum_eq,
      ENNReal.ofReal_tsum_of_nonneg (fun n ↦ mul_nonneg (hlam_nn n) (sq_nonneg _))
        (hquad (M (b i))).summable]
    refine tsum_congr fun n ↦ ?_
    have hsw : ‖⟪ξ n, M (b i)⟫_ℂ‖ = ‖⟪b i, M (ξ n)⟫_ℂ‖ := by
      have h1 := ContinuousLinearMap.adjoint_inner_right M (ξ n) (b i)
      rw [hM_sa.adjoint_eq] at h1
      rw [h1, norm_inner_symm]
    rw [hsw, ENNReal.ofReal_mul (hlam_nn n), ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  rw [hS_enn]
  simp_rw [hterm]
  rw [tsum_comm]
  have hparseval (n : ℕ) :
      (∑' i : ι, ENNReal.ofReal (lam n) * ‖⟪b i, M (ξ n)⟫_ℂ‖ₑ ^ 2) =
        ENNReal.ofReal (lam n) * ∫⁻ x in s, ‖ξ n x‖ₑ ^ 2 := by
    rw [ENNReal.tsum_mul_left]
    congr 1
    rw [← norm_sq_spatialIndicatorCLM s hs (ξ n)]
    have hp0 := Complex.reCLM.hasSum (b.hasSum_inner_mul_inner (M (ξ n)) (M (ξ n)))
    have hp : HasSum (fun i : ι ↦ ‖⟪b i, M (ξ n)⟫_ℂ‖ ^ 2) (‖M (ξ n)‖ ^ 2) := by
      convert hp0 using 1
      · ext i
        dsimp only [Function.comp_apply, Complex.reCLM_apply]
        rw [← inner_conj_symm (b i), Complex.mul_conj', ← Complex.ofReal_pow,
          Complex.ofReal_re, RCLike.norm_conj]
      · dsimp only [Complex.reCLM_apply]
        exact (inner_self_eq_norm_sq (𝕜 := ℂ) (M (ξ n))).symm
    rw [← hp.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _) hp.summable]
    refine tsum_congr fun i ↦ ?_
    rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  simp_rw [hparseval]
  have hW : AEMeasurable (s.indicator (fun _ : R3 ↦ (1 : ℝ≥0∞))) volume :=
    (measurable_const.indicator hs).aemeasurable
  have hmul := LiebThirring.lintegral_mul_oneBodyDensity_eq_tsum hT_pos hT_tr hlam_nn hξ_norm
    hξ_orth hquad hW
  have hL : (∫⁻ x : R3, s.indicator (fun _ : R3 ↦ (1 : ℝ≥0∞)) x *
      ENNReal.ofReal (LiebThirring.oneBodyDensity T x)) =
      ∫⁻ x in s, ENNReal.ofReal (LiebThirring.oneBodyDensity T x) := by
    rw [← lintegral_indicator hs]
    exact lintegral_congr fun x ↦ by by_cases hx : x ∈ s <;> simp [hx]
  have hR (n : ℕ) : (∫⁻ x : R3, s.indicator (fun _ : R3 ↦ (1 : ℝ≥0∞)) x * ‖ξ n x‖ₑ ^ 2) =
      ∫⁻ x in s, ‖ξ n x‖ₑ ^ 2 := by
    rw [← lintegral_indicator hs]
    exact lintegral_congr fun x ↦ by by_cases hx : x ∈ s <;> simp [hx]
  simp_rw [hL, hR] at hmul
  exact hmul.symm

private lemma oneBodyDensity_ae_le_of_le
    {A B : Lp ℂ 2 (volume : Measure R3) →L[ℂ] Lp ℂ 2 (volume : Measure R3)}
    (hA_pos : 0 ≤ A) (hAB : A ≤ B) (hB_tr : B.nuclearENorm ≠ ∞) :
    LiebThirring.oneBodyDensity A ≤ᵐ[volume] LiebThirring.oneBodyDensity B := by
  have hB_pos : 0 ≤ B := hA_pos.trans hAB
  have hA_tr : A.nuclearENorm ≠ ∞ :=
    ((ContinuousLinearMap.nuclearENorm_le_of_nonneg_of_le hA_pos hAB).trans_lt hB_tr.lt_top).ne
  have hA_int := LiebThirring.integrable_oneBodyDensity hA_pos hA_tr
  have hB_int := LiebThirring.integrable_oneBodyDensity hB_pos hB_tr
  have hset_le (s : Set R3) (hs : MeasurableSet s) :
      ∫ x in s, LiebThirring.oneBodyDensity A x ≤ ∫ x in s, LiebThirring.oneBodyDensity B x := by
    have hM_sa := isSelfAdjoint_spatialIndicatorCLM s hs
    have hlin : (∫⁻ x in s, ENNReal.ofReal (LiebThirring.oneBodyDensity A x)) ≤
        ∫⁻ x in s, ENNReal.ofReal (LiebThirring.oneBodyDensity B x) := by
      rw [← nuclearENorm_spatialIndicator_sandwich s hs hA_pos hA_tr,
        ← nuclearENorm_spatialIndicator_sandwich s hs hB_pos hB_tr]
      exact ContinuousLinearMap.nuclearENorm_le_of_nonneg_of_le
        (sandwich_nonneg hM_sa hA_pos) (sandwich_le hM_sa hAB)
    rw [← ofReal_integral_eq_lintegral_ofReal hA_int.integrableOn
      (ae_of_all _ fun x ↦ LiebThirring.oneBodyDensity_nonneg A x),
      ← ofReal_integral_eq_lintegral_ofReal hB_int.integrableOn
        (ae_of_all _ fun x ↦ LiebThirring.oneBodyDensity_nonneg B x)] at hlin
    exact (ENNReal.ofReal_le_ofReal_iff (setIntegral_nonneg hs
      fun x _ ↦ LiebThirring.oneBodyDensity_nonneg B x)).mp hlin
  let f := hA_int.aestronglyMeasurable.mk (LiebThirring.oneBodyDensity A)
  let g := hB_int.aestronglyMeasurable.mk (LiebThirring.oneBodyDensity B)
  have hf_meas : Measurable f := hA_int.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hg_meas : Measurable g := hB_int.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hf_ae : LiebThirring.oneBodyDensity A =ᵐ[volume] f :=
    hA_int.aestronglyMeasurable.ae_eq_mk
  have hg_ae : LiebThirring.oneBodyDensity B =ᵐ[volume] g :=
    hB_int.aestronglyMeasurable.ae_eq_mk
  let s : Set R3 := {x | g x < f x}
  have hs : MeasurableSet s := measurableSet_lt hg_meas hf_meas
  have hdiff_int : IntegrableOn (fun x ↦ f x - g x) s volume :=
    ((hA_int.congr hf_ae).sub (hB_int.congr hg_ae)).integrableOn
  have hdiff_nonpos : ∫ x in s, (f x - g x) ≤ 0 := by
    rw [integral_sub (hA_int.congr hf_ae).integrableOn (hB_int.congr hg_ae).integrableOn,
      sub_nonpos,
      ← setIntegral_congr_ae hs (hf_ae.mono fun _ hx _ ↦ hx),
      ← setIntegral_congr_ae hs (hg_ae.mono fun _ hx _ ↦ hx)]
    exact hset_le s hs
  have hdiff_nonneg : 0 ≤ᵐ[volume.restrict s] fun x ↦ f x - g x := by
    filter_upwards [ae_restrict_mem hs] with x hx
    exact sub_nonneg.mpr (le_of_lt hx)
  have hdiff_zero : ∫ x in s, (f x - g x) = 0 :=
    le_antisymm hdiff_nonpos (integral_nonneg_of_ae hdiff_nonneg)
  have hzero_ae : (fun x ↦ f x - g x) =ᵐ[volume.restrict s] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae hdiff_nonneg hdiff_int).mp hdiff_zero
  have hs_null : volume s = 0 := by
    have hcontra : ∀ᵐ x ∂volume.restrict s, False := by
      filter_upwards [ae_restrict_mem hs, hzero_ae] with x hx h0
      exact (sub_pos.mpr hx).ne' h0
    rw [ae_iff] at hcontra
    simpa [Measure.restrict_apply_univ] using hcontra
  have hfg : f ≤ᵐ[volume] g := by
    rw [Filter.EventuallyLE, ae_iff]
    refine measure_mono_null (fun x hx ↦ ?_) hs_null
    exact lt_of_not_ge hx
  filter_upwards [hf_ae, hg_ae, hfg] with x h1 h2 h3
  rw [h1, h2]; exact h3

private lemma kineticEnergyENorm_le_of_le
    {A B : Lp ℂ 2 (volume : Measure R3) →L[ℂ] Lp ℂ 2 (volume : Measure R3)}
    (hA_pos : 0 ≤ A) (hAB : A ≤ B) (hB_tr : B.nuclearENorm ≠ ∞) :
    LiebThirring.kineticEnergyENorm A ≤ LiebThirring.kineticEnergyENorm B := by
  have hmom_le : LiebThirring.momentumOperator A ≤ LiebThirring.momentumOperator B := by
    rw [ContinuousLinearMap.le_def, ContinuousLinearMap.isPositive_iff_complex]
    intro f
    let F := Lp.bochnerPlancherelEquiv R3 ℂ
    have hsub : (LiebThirring.momentumOperator B - LiebThirring.momentumOperator A) f =
        F ((B - A) (F.symm f)) := by
      have h1 : (LiebThirring.momentumOperator B - LiebThirring.momentumOperator A) f =
          LiebThirring.momentumOperator B f - LiebThirring.momentumOperator A f := rfl
      rw [h1, LiebThirring.momentumOperator_apply, LiebThirring.momentumOperator_apply, ← map_sub]
      rfl
    have hinner : ⟪(LiebThirring.momentumOperator B - LiebThirring.momentumOperator A) f, f⟫_ℂ =
        ⟪(B - A) (F.symm f), F.symm f⟫_ℂ := by
      rw [hsub]
      simpa only [LinearIsometryEquiv.apply_symm_apply] using
        F.inner_map_map ((B - A) (F.symm f)) (F.symm f)
    rw [hinner]
    exact (ContinuousLinearMap.isPositive_iff_complex (B - A)).mp
      (ContinuousLinearMap.le_def.mp hAB) (F.symm f)
  have hmom_pos : 0 ≤ LiebThirring.momentumOperator A := LiebThirring.momentumOperator_nonneg hA_pos
  have hmom_tr : (LiebThirring.momentumOperator B).nuclearENorm ≠ ∞ := by
    rwa [LiebThirring.nuclearENorm_momentumOperator]
  have hρ_le := oneBodyDensity_ae_le_of_le hmom_pos hmom_le hmom_tr
  rw [LiebThirring.kineticEnergyENorm_def, LiebThirring.kineticEnergyENorm_def]
  exact lintegral_mono_ae (hρ_le.mono fun p hp ↦
    mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal hp) zero_le)

private lemma spinDiagonalBlock_mono {q : ℕ} (σ : Fin q)
    {A B : Lp ℂ 2 (LiebThirring.spinMeasure R3 q) →L[ℂ]
      Lp ℂ 2 (LiebThirring.spinMeasure R3 q)}
    (hAB : A ≤ B) :
    LiebThirring.spinDiagonalBlock σ A ≤ LiebThirring.spinDiagonalBlock σ B := by
  have hdiff : LiebThirring.spinDiagonalBlock σ B - LiebThirring.spinDiagonalBlock σ A =
      LiebThirring.spinDiagonalBlock σ (B - A) := by
    ext f; simp [LiebThirring.spinDiagonalBlock_def, ContinuousLinearMap.comp_apply]
  rw [ContinuousLinearMap.le_def, hdiff]
  exact ContinuousLinearMap.nonneg_iff_isPositive.mp
    (LiebThirring.spinDiagonalBlock_nonneg σ
      (ContinuousLinearMap.nonneg_iff_isPositive.mpr (ContinuousLinearMap.le_def.mp hAB)))

/-- **Admissibility and kinetic monotonicity of $\gamma(1 - \gamma)$**: if $\gamma \in \mathfrak{Q}$
is an admissible $q$-spin fermionic one-body density matrix, then $\gamma(1 - \gamma)$ is also
admissible and satisfies $T(\gamma(1 - \gamma)) \le T(\gamma)$. -/
theorem IsAdmissibleDensityMatrix.comp_one_sub {q : ℕ}
    {γ : Lp ℂ 2 (LiebThirring.spinMeasure (EuclideanSpace ℝ (Fin 3)) q) →L[ℂ]
      Lp ℂ 2 (LiebThirring.spinMeasure (EuclideanSpace ℝ (Fin 3)) q)}
    (hγ : LiebThirring.IsAdmissibleDensityMatrix γ) :
    LiebThirring.IsAdmissibleDensityMatrix (γ ∘L (1 - γ)) ∧
      LiebThirring.spinKineticEnergy (γ ∘L (1 - γ)) ≤ LiebThirring.spinKineticEnergy γ := by
  obtain ⟨hγ_pos, hγ_le, hγ_tr, hγ_kin⟩ := (LiebThirring.isAdmissibleDensityMatrix_iff γ).mp hγ
  have h1_pos : 0 ≤ γ ∘L (1 - γ) := LiebThirring.comp_one_sub_nonneg hγ_pos hγ_le
  have h1_le_γ : γ ∘L (1 - γ) ≤ γ := LiebThirring.comp_one_sub_le_self hγ_pos
  have h1_le_one : γ ∘L (1 - γ) ≤ 1 := h1_le_γ.trans hγ_le
  have h1_tr : (γ ∘L (1 - γ)).nuclearENorm ≠ ∞ :=
    ((LiebThirring.nuclearENorm_comp_one_sub_le hγ_pos hγ_le).trans_lt hγ_tr.lt_top).ne
  have hkin_enorm_le : LiebThirring.spinKineticEnergyENorm (γ ∘L (1 - γ)) ≤
      LiebThirring.spinKineticEnergyENorm γ := by
    rw [LiebThirring.spinKineticEnergyENorm_def, LiebThirring.spinKineticEnergyENorm_def]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun σ _ ↦ ?_) zero_le
    exact kineticEnergyENorm_le_of_le
      (LiebThirring.spinDiagonalBlock_nonneg σ h1_pos)
      (spinDiagonalBlock_mono σ h1_le_γ)
      ((LiebThirring.nuclearENorm_spinDiagonalBlock_le σ γ).trans_lt hγ_tr.lt_top).ne
  have h1_kin : LiebThirring.spinKineticEnergyENorm (γ ∘L (1 - γ)) ≠ ∞ :=
    (hkin_enorm_le.trans_lt hγ_kin.lt_top).ne
  refine ⟨(LiebThirring.isAdmissibleDensityMatrix_iff _).mpr ⟨h1_pos, h1_le_one, h1_tr, h1_kin⟩, ?_⟩
  rw [LiebThirring.spinKineticEnergy_def, LiebThirring.spinKineticEnergy_def]
  exact ENNReal.toReal_mono hγ_kin hkin_enorm_le

end KineticMonotonicity

/-! ### 2. Optimized Hardy Exchange Bound and Müller–Hartree–Fock Exchange Gap -/

section ExchangeGap

/-- **Optimized Hardy–exchange bound**: for every admissible $q$-spin density matrix
$\gamma \in \mathfrak{Q}$,
$$X(\sqrt{\gamma}) \le \sqrt{2\,T(\gamma)\,\mathrm{Tr}(\gamma)}.$$ -/
theorem exchangeEnergy_posSqrt_le_sqrt {q : ℕ}
    {γ : Lp ℂ 2 (LiebThirring.spinMeasure (EuclideanSpace ℝ (Fin 3)) q) →L[ℂ]
      Lp ℂ 2 (LiebThirring.spinMeasure (EuclideanSpace ℝ (Fin 3)) q)}
    (hγ : LiebThirring.IsAdmissibleDensityMatrix γ) :
    LiebThirring.exchangeEnergy γ.posSqrt ≤
      Real.sqrt (2 * LiebThirring.spinKineticEnergy γ * γ.nuclearENorm.toReal) := by
  set T := LiebThirring.spinKineticEnergy γ
  set N := γ.nuclearENorm.toReal
  have hT_nn : 0 ≤ T := LiebThirring.spinKineticEnergy_nonneg γ
  have hN_nn : 0 ≤ N := ENNReal.toReal_nonneg
  by_cases hT0 : T = 0
  · rw [hT0, mul_zero, zero_mul, Real.sqrt_zero]
    by_contra hlt
    push Not at hlt
    have hX := LiebThirring.exchangeEnergy_posSqrt_le
      (β := (N + 1) / (4 * LiebThirring.exchangeEnergy γ.posSqrt)) (by positivity) hγ
    have h0 : 4 * ((N + 1) / (4 * LiebThirring.exchangeEnergy γ.posSqrt)) * T +
        1 / (8 * ((N + 1) / (4 * LiebThirring.exchangeEnergy γ.posSqrt))) * N =
        LiebThirring.exchangeEnergy γ.posSqrt * N / (2 * (N + 1)) := by
      rw [hT0]; field_simp; ring
    rw [h0] at hX
    have hle : LiebThirring.exchangeEnergy γ.posSqrt * N / (2 * (N + 1)) ≤
        LiebThirring.exchangeEnergy γ.posSqrt / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    linarith
  · by_cases hN0 : N = 0
    · rw [hN0, mul_zero, Real.sqrt_zero]
      by_contra hlt
      push Not at hlt
      have hX := LiebThirring.exchangeEnergy_posSqrt_le
        (β := LiebThirring.exchangeEnergy γ.posSqrt / (8 * T))
        (div_pos hlt (mul_pos (by norm_num) (lt_of_le_of_ne hT_nn (Ne.symm hT0)))) hγ
      have hT_pos : 0 < T := lt_of_le_of_ne hT_nn (Ne.symm hT0)
      have h0 : 4 * (LiebThirring.exchangeEnergy γ.posSqrt / (8 * T)) * T +
          1 / (8 * (LiebThirring.exchangeEnergy γ.posSqrt / (8 * T))) * N =
          LiebThirring.exchangeEnergy γ.posSqrt / 2 := by
        rw [hN0]; field_simp; ring
      rw [h0] at hX
      linarith
    · have hT_pos : 0 < T := lt_of_le_of_ne hT_nn (Ne.symm hT0)
      have hN_pos : 0 < N := lt_of_le_of_ne hN_nn (Ne.symm hN0)
      set β := Real.sqrt (N / (32 * T))
      have hβ_pos : 0 < β := Real.sqrt_pos.mpr (by positivity)
      have hX := LiebThirring.exchangeEnergy_posSqrt_le (β := β) hβ_pos hγ
      have hβ_sq : β ^ 2 = N / (32 * T) := Real.sq_sqrt (by positivity)
      have hRHS : 4 * β * T + 1 / (8 * β) * N = Real.sqrt (2 * T * N) := by
        have h1 : 4 * β * T = Real.sqrt (2 * T * N) / 2 := by
          have h1_nn : 0 ≤ 4 * β * T := by positivity
          have hsq : (4 * β * T) ^ 2 = (Real.sqrt (2 * T * N) / 2) ^ 2 := by
            rw [div_pow, Real.sq_sqrt (by positivity)]
            calc (4 * β * T) ^ 2 = 16 * β ^ 2 * T ^ 2 := by ring
              _ = 16 * (N / (32 * T)) * T ^ 2 := by rw [hβ_sq]
              _ = 2 * T * N / 2 ^ 2 := by field_simp; ring
          nlinarith [Real.sqrt_nonneg (2 * T * N), h1_nn]
        have h2 : 1 / (8 * β) * N = Real.sqrt (2 * T * N) / 2 := by
          have h2_nn : 0 ≤ 1 / (8 * β) * N := by positivity
          have hsq : (1 / (8 * β) * N) ^ 2 = (Real.sqrt (2 * T * N) / 2) ^ 2 := by
            rw [div_pow, Real.sq_sqrt (by positivity)]
            calc (1 / (8 * β) * N) ^ 2 = N ^ 2 / (64 * β ^ 2) := by ring
              _ = N ^ 2 / (64 * (N / (32 * T))) := by rw [hβ_sq]
              _ = 2 * T * N / 2 ^ 2 := by field_simp; ring
          nlinarith [Real.sqrt_nonneg (2 * T * N), h2_nn]
        linarith
      linarith

private lemma norm_add_sq_le_weighted {t : ℝ} (ht : 0 < t) (a b : ℂ) :
    ‖a + b‖ ^ 2 ≤ (1 + t) * ‖a‖ ^ 2 + (1 + t⁻¹) * ‖b‖ ^ 2 := by
  have htri : ‖a + b‖ ≤ ‖a‖ + ‖b‖ := norm_add_le a b
  have hsq : ‖a + b‖ ^ 2 ≤ (‖a‖ + ‖b‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) htri 2
  have hcs : 2 * ‖a‖ * ‖b‖ ≤ t * ‖a‖ ^ 2 + t⁻¹ * ‖b‖ ^ 2 := by
    have h0 : 0 ≤ (Real.sqrt t * ‖a‖ - (Real.sqrt t)⁻¹ * ‖b‖) ^ 2 := sq_nonneg _
    have hst : Real.sqrt t * (Real.sqrt t)⁻¹ = 1 := mul_inv_cancel₀ (Real.sqrt_pos.mpr ht).ne'
    have hsq1 : Real.sqrt t ^ 2 = t := Real.sq_sqrt ht.le
    have hsq2 : (Real.sqrt t)⁻¹ ^ 2 = t⁻¹ := by rw [inv_pow, hsq1]
    nlinarith [h0, hst, hsq1, hsq2]
  nlinarith [hsq, hcs]

private lemma exchangeEnergy_posSqrt_sub_le_posSqrt_comp_one_sub {q : ℕ}
    {γ : Lp ℂ 2 (LiebThirring.spinMeasure R3 q) →L[ℂ]
      Lp ℂ 2 (LiebThirring.spinMeasure R3 q)}
    (hγ : LiebThirring.IsAdmissibleDensityMatrix γ) :
    LiebThirring.exchangeEnergyENorm (γ.posSqrt - γ) ≤
      LiebThirring.exchangeEnergyENorm (γ ∘L (1 - γ)).posSqrt := by
  obtain ⟨hγ_pos, hγ_le, hγ_tr, _⟩ := (LiebThirring.isAdmissibleDensityMatrix_iff γ).mp hγ
  obtain ⟨ξ, lam, hlam_nn, hξ_norm, _, hξ_orth, _, _, hξ_eig, hquad⟩ :=
    LiebThirring.exists_spectral_decomposition_of_isPositive_traceClass hγ_pos hγ_tr
  have hlam_le1 (n : ℕ) : lam n ≤ 1 :=
    LiebThirring.eigenvalue_le_one_of_le_one hγ_le hξ_norm hξ_eig n
  have hsqrt_hs := LiebThirring.isHilbertSchmidt_posSqrt_of_traceClass hγ_pos hγ_tr
  have hself_hs := LiebThirring.isHilbertSchmidt_of_nonneg_traceClass hγ_pos hγ_tr
  have hdiff_hs : (γ.posSqrt - γ).IsHilbertSchmidt := by
    have heq : γ.posSqrt - γ = γ.posSqrt + (-1 : ℂ) • γ :=
      ContinuousLinearMap.ext fun x ↦ by simp [sub_eq_add_neg]
    rw [heq]
    exact hsqrt_hs.add (hself_hs.smul (-1 : ℂ))
  have hsum_diff (ψ : Lp ℂ 2 (LiebThirring.spinMeasure R3 q)) :
      HasSum (fun n ↦ (((Real.sqrt (lam n) - lam n : ℝ) : ℂ) * ⟪ξ n, ψ⟫_ℂ) • ξ n)
        ((γ.posSqrt - γ) ψ) := by
    have h1 := LiebThirring.hasSum_posSqrt_apply hγ_pos hlam_nn hξ_norm hξ_orth hquad ψ
    have h2 := LiebThirring.hasSum_spectral_apply hγ_pos hlam_nn hξ_norm hξ_orth hquad ψ
    refine (h1.sub h2).congr_fun fun n ↦ ?_
    rw [Complex.ofReal_sub, sub_mul, sub_smul]
  refine LiebThirring.exchangeEnergyENorm_le_of_spectral_le hdiff_hs
    (LiebThirring.isHilbertSchmidt_posSqrt_comp_one_sub hγ_pos hγ_le hγ_tr)
    (fun n ↦ sub_nonneg.mpr (Real.le_sqrt_of_sq_le (by
      rw [sq]; exact mul_le_of_le_one_right (hlam_nn n) (hlam_le1 n))))
    (fun n ↦ by
      have ht0 : 0 ≤ lam n := hlam_nn n
      have ht1 : lam n ≤ 1 := hlam_le1 n
      have hsub_nn : 0 ≤ Real.sqrt (lam n) - lam n := sub_nonneg.mpr
        (Real.le_sqrt_of_sq_le (by rw [sq]; exact mul_le_of_le_one_right ht0 ht1))
      refine Real.le_sqrt_of_sq_le ?_
      have hsq_s : Real.sqrt (lam n) ^ 2 = lam n := Real.sq_sqrt ht0
      have hle_s : lam n ≤ Real.sqrt (lam n) :=
        Real.le_sqrt_of_sq_le (by rw [sq]; exact mul_le_of_le_one_right ht0 ht1)
      nlinarith [hsq_s, hle_s, Real.sqrt_nonneg (lam n)])
    (fun n hn ↦ hξ_norm n fun h0 ↦ hn (by simp [h0]))
    (fun n hn ↦ hξ_norm n fun h0 ↦ hn (by simp [h0]))
    hξ_orth hsum_diff
    (LiebThirring.hasSum_posSqrt_mul_one_sub_apply hγ_pos hγ_le hlam_nn hξ_norm hξ_orth hquad)

private lemma exchangeEnergy_posSqrt_le_weighted {q : ℕ}
    {γ : Lp ℂ 2 (LiebThirring.spinMeasure R3 q) →L[ℂ]
      Lp ℂ 2 (LiebThirring.spinMeasure R3 q)}
    (hγ : LiebThirring.IsAdmissibleDensityMatrix γ) {t : ℝ} (ht : 0 < t) :
    LiebThirring.exchangeEnergy γ.posSqrt ≤
      (1 + t) * LiebThirring.exchangeEnergy γ +
        (1 + t⁻¹) * LiebThirring.exchangeEnergy (γ.posSqrt - γ) := by
  obtain ⟨hγ_pos, _, hγ_tr, _⟩ := (LiebThirring.isAdmissibleDensityMatrix_iff γ).mp hγ
  have hsqrt_hs := LiebThirring.isHilbertSchmidt_posSqrt_of_traceClass hγ_pos hγ_tr
  have hself_hs := LiebThirring.isHilbertSchmidt_of_nonneg_traceClass hγ_pos hγ_tr
  let B := γ.posSqrt - γ
  have hB_hs : B.IsHilbertSchmidt := by
    have heq : B = γ.posSqrt + (-1 : ℂ) • γ :=
      ContinuousLinearMap.ext fun x ↦ by simp [B, sub_eq_add_neg]
    rw [heq]
    exact hsqrt_hs.add (hself_hs.smul (-1 : ℂ))
  have hB_ne_top : LiebThirring.exchangeEnergyENorm B ≠ ∞ :=
    ((exchangeEnergy_posSqrt_sub_le_posSqrt_comp_one_sub hγ).trans_lt
      (LiebThirring.exchangeEnergyENorm_posSqrt_comp_one_sub_ne_top hγ).lt_top).ne
  have hadd_op : γ.posSqrt = γ + B :=
    ContinuousLinearMap.ext fun x ↦ by simp [B]
  have hK_add : LiebThirring.hilbertSchmidtKernel γ.posSqrt =
      LiebThirring.hilbertSchmidtKernel γ + LiebThirring.hilbertSchmidtKernel B := by
    conv_lhs => rw [hadd_op]
    exact LiebThirring.hilbertSchmidtKernel_add hself_hs hB_hs
  let μq := LiebThirring.spinMeasure R3 q
  let ν := μq.prod μq
  have h1t_nn : 0 ≤ 1 + t := by positivity
  have h1ti_nn : 0 ≤ 1 + t⁻¹ := by positivity
  have h1t_ne : ENNReal.ofReal (1 + t) ≠ ∞ := ENNReal.ofReal_ne_top
  have h1ti_ne : ENNReal.ofReal (1 + t⁻¹) ≠ ∞ := ENNReal.ofReal_ne_top
  have hae : (fun p : LiebThirring.SpinSpace R3 q × LiebThirring.SpinSpace R3 q ↦
        ENNReal.ofReal (‖LiebThirring.hilbertSchmidtKernel γ.posSqrt p‖ ^ 2) /
          ENNReal.ofReal ‖p.1.1 - p.2.1‖) ≤ᵐ[ν]
      fun p ↦ ENNReal.ofReal (1 + t) *
          (ENNReal.ofReal (‖LiebThirring.hilbertSchmidtKernel γ p‖ ^ 2) /
            ENNReal.ofReal ‖p.1.1 - p.2.1‖) +
        ENNReal.ofReal (1 + t⁻¹) *
          (ENNReal.ofReal (‖LiebThirring.hilbertSchmidtKernel B p‖ ^ 2) /
            ENNReal.ofReal ‖p.1.1 - p.2.1‖) := by
    have hcoe := Lp.coeFn_add (LiebThirring.hilbertSchmidtKernel γ)
      (LiebThirring.hilbertSchmidtKernel B)
    filter_upwards [hcoe] with p hp
    rw [hK_add, hp, Pi.add_apply]
    have hpt := ENNReal.ofReal_le_ofReal (norm_add_sq_le_weighted ht
      (LiebThirring.hilbertSchmidtKernel γ p) (LiebThirring.hilbertSchmidtKernel B p))
    rw [ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_mul h1t_nn, ENNReal.ofReal_mul h1ti_nn] at hpt
    calc ENNReal.ofReal (‖LiebThirring.hilbertSchmidtKernel γ p +
            LiebThirring.hilbertSchmidtKernel B p‖ ^ 2) / ENNReal.ofReal ‖p.1.1 - p.2.1‖
        ≤ (ENNReal.ofReal (1 + t) *
              ENNReal.ofReal (‖LiebThirring.hilbertSchmidtKernel γ p‖ ^ 2) +
            ENNReal.ofReal (1 + t⁻¹) *
              ENNReal.ofReal (‖LiebThirring.hilbertSchmidtKernel B p‖ ^ 2)) /
            ENNReal.ofReal ‖p.1.1 - p.2.1‖ := ENNReal.div_le_div_right hpt _
      _ = ENNReal.ofReal (1 + t) *
            (ENNReal.ofReal (‖LiebThirring.hilbertSchmidtKernel γ p‖ ^ 2) /
              ENNReal.ofReal ‖p.1.1 - p.2.1‖) +
          ENNReal.ofReal (1 + t⁻¹) *
            (ENNReal.ofReal (‖LiebThirring.hilbertSchmidtKernel B p‖ ^ 2) /
              ENNReal.ofReal ‖p.1.1 - p.2.1‖) := by
          simp only [div_eq_mul_inv]; ring
  have hmeas1 : AEMeasurable
      (fun p : LiebThirring.SpinSpace R3 q × LiebThirring.SpinSpace R3 q ↦
        ENNReal.ofReal (‖LiebThirring.hilbertSchmidtKernel γ p‖ ^ 2) /
          ENNReal.ofReal ‖p.1.1 - p.2.1‖) ν :=
    ((Lp.aestronglyMeasurable _).norm.pow 2).aemeasurable.ennreal_ofReal.div
      (((continuous_fst.fst.sub continuous_snd.fst).norm).measurable.ennreal_ofReal.aemeasurable)
  have henorm : LiebThirring.exchangeEnergyENorm γ.posSqrt ≤
      ENNReal.ofReal (1 + t) * LiebThirring.exchangeEnergyENorm γ +
        ENNReal.ofReal (1 + t⁻¹) * LiebThirring.exchangeEnergyENorm B := by
    rw [LiebThirring.exchangeEnergyENorm_def, LiebThirring.exchangeEnergyENorm_def,
      LiebThirring.exchangeEnergyENorm_def]
    calc (1 / 2 : ℝ≥0∞) * ∫⁻ p,
            ENNReal.ofReal (‖LiebThirring.hilbertSchmidtKernel γ.posSqrt p‖ ^ 2) /
              ENNReal.ofReal ‖p.1.1 - p.2.1‖ ∂ν
        ≤ (1 / 2 : ℝ≥0∞) * ∫⁻ p, (ENNReal.ofReal (1 + t) *
              (ENNReal.ofReal (‖LiebThirring.hilbertSchmidtKernel γ p‖ ^ 2) /
                ENNReal.ofReal ‖p.1.1 - p.2.1‖) +
            ENNReal.ofReal (1 + t⁻¹) *
              (ENNReal.ofReal (‖LiebThirring.hilbertSchmidtKernel B p‖ ^ 2) /
                ENNReal.ofReal ‖p.1.1 - p.2.1‖)) ∂ν :=
          mul_le_mul_of_nonneg_left (lintegral_mono_ae hae) zero_le
      _ = (1 / 2 : ℝ≥0∞) * (ENNReal.ofReal (1 + t) *
            (∫⁻ p, ENNReal.ofReal (‖LiebThirring.hilbertSchmidtKernel γ p‖ ^ 2) /
              ENNReal.ofReal ‖p.1.1 - p.2.1‖ ∂ν) +
          ENNReal.ofReal (1 + t⁻¹) *
            (∫⁻ p, ENNReal.ofReal (‖LiebThirring.hilbertSchmidtKernel B p‖ ^ 2) /
              ENNReal.ofReal ‖p.1.1 - p.2.1‖ ∂ν)) := by
          rw [lintegral_add_left' (hmeas1.const_mul _),
            lintegral_const_mul' _ _ h1t_ne, lintegral_const_mul' _ _ h1ti_ne]
      _ = ENNReal.ofReal (1 + t) * ((1 / 2 : ℝ≥0∞) *
            ∫⁻ p, ENNReal.ofReal (‖LiebThirring.hilbertSchmidtKernel γ p‖ ^ 2) /
              ENNReal.ofReal ‖p.1.1 - p.2.1‖ ∂ν) +
          ENNReal.ofReal (1 + t⁻¹) * ((1 / 2 : ℝ≥0∞) *
            ∫⁻ p, ENNReal.ofReal (‖LiebThirring.hilbertSchmidtKernel B p‖ ^ 2) /
              ENNReal.ofReal ‖p.1.1 - p.2.1‖ ∂ν) := by ring
  have hfin_rhs : ENNReal.ofReal (1 + t) * LiebThirring.exchangeEnergyENorm γ +
      ENNReal.ofReal (1 + t⁻¹) * LiebThirring.exchangeEnergyENorm B ≠ ∞ :=
    ENNReal.add_ne_top.mpr
      ⟨ENNReal.mul_ne_top h1t_ne (LiebThirring.exchangeEnergyENorm_self_ne_top hγ),
        ENNReal.mul_ne_top h1ti_ne hB_ne_top⟩
  have hto := ENNReal.toReal_mono hfin_rhs henorm
  rw [ENNReal.toReal_add
      (ENNReal.mul_ne_top h1t_ne (LiebThirring.exchangeEnergyENorm_self_ne_top hγ))
      (ENNReal.mul_ne_top h1ti_ne hB_ne_top),
    ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal h1t_nn,
    ENNReal.toReal_ofReal h1ti_nn] at hto
  simpa only [LiebThirring.exchangeEnergy_def] using hto

/-- **Müller–Hartree–Fock exchange gap** (Siedentop 2009): for every admissible $q$-spin density
matrix $\gamma \in \mathfrak{Q}$,
$$X(\sqrt{\gamma}) - X(\gamma)
  \le 2\sqrt{X(\gamma)\,X(\sqrt{\gamma(1-\gamma)})} + X(\sqrt{\gamma(1-\gamma)}).$$ -/
theorem exchangeEnergy_posSqrt_sub_self_le {q : ℕ}
    {γ : Lp ℂ 2 (LiebThirring.spinMeasure (EuclideanSpace ℝ (Fin 3)) q) →L[ℂ]
      Lp ℂ 2 (LiebThirring.spinMeasure (EuclideanSpace ℝ (Fin 3)) q)}
    (hγ : LiebThirring.IsAdmissibleDensityMatrix γ) :
    LiebThirring.exchangeEnergy γ.posSqrt - LiebThirring.exchangeEnergy γ ≤
      2 * Real.sqrt (LiebThirring.exchangeEnergy γ *
        LiebThirring.exchangeEnergy (γ ∘L (1 - γ)).posSqrt) +
      LiebThirring.exchangeEnergy (γ ∘L (1 - γ)).posSqrt := by
  have hB_le : LiebThirring.exchangeEnergy (γ.posSqrt - γ) ≤
      LiebThirring.exchangeEnergy (γ ∘L (1 - γ)).posSqrt := by
    rw [LiebThirring.exchangeEnergy_def, LiebThirring.exchangeEnergy_def]
    exact ENNReal.toReal_mono (LiebThirring.exchangeEnergyENorm_posSqrt_comp_one_sub_ne_top hγ)
      (exchangeEnergy_posSqrt_sub_le_posSqrt_comp_one_sub hγ)
  have hwt (t : ℝ) (ht : 0 < t) :
      LiebThirring.exchangeEnergy γ.posSqrt ≤
        (1 + t) * LiebThirring.exchangeEnergy γ +
          (1 + t⁻¹) * LiebThirring.exchangeEnergy (γ.posSqrt - γ) :=
    exchangeEnergy_posSqrt_le_weighted hγ ht
  set Xγ := LiebThirring.exchangeEnergy γ
  set XB := LiebThirring.exchangeEnergy (γ.posSqrt - γ)
  set XD := LiebThirring.exchangeEnergy (γ ∘L (1 - γ)).posSqrt
  have hXγ_nn : 0 ≤ Xγ := LiebThirring.exchangeEnergy_nonneg _
  have hXB_nn : 0 ≤ XB := LiebThirring.exchangeEnergy_nonneg _
  have hstep : LiebThirring.exchangeEnergy γ.posSqrt - Xγ ≤ 2 * Real.sqrt (Xγ * XB) + XB := by
    by_cases hXB0 : XB = 0
    · rw [hXB0, mul_zero, Real.sqrt_zero, mul_zero, add_zero]
      by_contra hlt
      push Not at hlt
      by_cases hXγ0 : Xγ = 0
      · have h1 := hwt 1 zero_lt_one
        linarith
      · have hXγ_pos : 0 < Xγ := lt_of_le_of_ne hXγ_nn (Ne.symm hXγ0)
        have h1 := hwt ((LiebThirring.exchangeEnergy γ.posSqrt - Xγ) / (2 * Xγ)) (by positivity)
        have h2 : (1 + (LiebThirring.exchangeEnergy γ.posSqrt - Xγ) / (2 * Xγ)) * Xγ =
            Xγ + (LiebThirring.exchangeEnergy γ.posSqrt - Xγ) / 2 := by
          field_simp
        rw [hXB0, mul_zero, add_zero, h2] at h1
        linarith
    · by_cases hXγ0 : Xγ = 0
      · rw [hXγ0, zero_mul, Real.sqrt_zero, mul_zero, zero_add, sub_zero]
        by_contra hlt
        push Not at hlt
        set δ := LiebThirring.exchangeEnergy γ.posSqrt - XB
        have hδ_pos : 0 < δ := sub_pos.mpr hlt
        have h1 := hwt (2 * XB / δ) (div_pos (mul_pos zero_lt_two
          (lt_of_le_of_ne hXB_nn (Ne.symm hXB0))) hδ_pos)
        rw [hXγ0, mul_zero, zero_add] at h1
        have h2 : (1 + (2 * XB / δ)⁻¹) * XB = XB + δ / 2 := by
          have hXB_ne : XB ≠ 0 := hXB0
          field_simp
        rw [h2] at h1
        linarith
      · have hXγ_pos : 0 < Xγ := lt_of_le_of_ne hXγ_nn (Ne.symm hXγ0)
        have hXB_pos : 0 < XB := lt_of_le_of_ne hXB_nn (Ne.symm hXB0)
        set t := Real.sqrt (XB / Xγ)
        have ht_pos : 0 < t := Real.sqrt_pos.mpr (by positivity)
        have h1 := hwt t ht_pos
        have ht_sq : t ^ 2 = XB / Xγ := Real.sq_sqrt (by positivity)
        have hterm1 : t * Xγ = Real.sqrt (Xγ * XB) := by
          have ht1_nn : 0 ≤ t * Xγ := by positivity
          have hsq : (t * Xγ) ^ 2 = (Real.sqrt (Xγ * XB)) ^ 2 := by
            rw [Real.sq_sqrt (by positivity), mul_pow, ht_sq]; field_simp
          nlinarith [Real.sqrt_nonneg (Xγ * XB), ht1_nn]
        have hterm2 : t⁻¹ * XB = Real.sqrt (Xγ * XB) := by
          have ht2_nn : 0 ≤ t⁻¹ * XB := by positivity
          have hsq : (t⁻¹ * XB) ^ 2 = (Real.sqrt (Xγ * XB)) ^ 2 := by
            rw [Real.sq_sqrt (by positivity), mul_pow, inv_pow, ht_sq]; field_simp
          nlinarith [Real.sqrt_nonneg (Xγ * XB), ht2_nn]
        linarith
  have hmono : 2 * Real.sqrt (Xγ * XB) + XB ≤ 2 * Real.sqrt (Xγ * XD) + XD := by
    have hsq : Real.sqrt (Xγ * XB) ≤ Real.sqrt (Xγ * XD) :=
      Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hB_le hXγ_nn)
    linarith
  exact hstep.trans hmono

/-- **Explicit Müller–Hartree–Fock energy gap bound** in terms of $T(\gamma)$,
$\mathrm{Tr}(\gamma)$, and the non-idempotency $\mathrm{Tr}(\gamma(1 - \gamma))$. -/
theorem hartreeFockEnergy_sub_mullerEnergy_le {q : ℕ} (Z : ℝ)
    {γ : Lp ℂ 2 (LiebThirring.spinMeasure (EuclideanSpace ℝ (Fin 3)) q) →L[ℂ]
      Lp ℂ 2 (LiebThirring.spinMeasure (EuclideanSpace ℝ (Fin 3)) q)}
    (hγ : LiebThirring.IsAdmissibleDensityMatrix γ) :
    LiebThirring.hartreeFockEnergy Z γ - LiebThirring.mullerEnergy Z γ ≤
      2 * Real.sqrt (Real.sqrt (2 * LiebThirring.spinKineticEnergy γ * γ.nuclearENorm.toReal) *
        Real.sqrt (2 * LiebThirring.spinKineticEnergy γ *
          (γ ∘L (1 - γ)).nuclearENorm.toReal)) +
      Real.sqrt (2 * LiebThirring.spinKineticEnergy γ *
        (γ ∘L (1 - γ)).nuclearENorm.toReal) := by
  have hdiff : LiebThirring.hartreeFockEnergy Z γ - LiebThirring.mullerEnergy Z γ =
      LiebThirring.exchangeEnergy γ.posSqrt - LiebThirring.exchangeEnergy γ := by
    rw [LiebThirring.hartreeFockEnergy_def, LiebThirring.mullerEnergy_def]; ring
  rw [hdiff]
  obtain ⟨h1_adm, h1_kin⟩ := IsAdmissibleDensityMatrix.comp_one_sub hγ
  have hXγ : LiebThirring.exchangeEnergy γ ≤
      Real.sqrt (2 * LiebThirring.spinKineticEnergy γ * γ.nuclearENorm.toReal) :=
    (LiebThirring.exchangeEnergy_self_le_posSqrt hγ).trans (exchangeEnergy_posSqrt_le_sqrt hγ)
  have hXD : LiebThirring.exchangeEnergy (γ ∘L (1 - γ)).posSqrt ≤
      Real.sqrt (2 * LiebThirring.spinKineticEnergy γ * (γ ∘L (1 - γ)).nuclearENorm.toReal) := by
    refine (exchangeEnergy_posSqrt_le_sqrt h1_adm).trans (Real.sqrt_le_sqrt ?_)
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left h1_kin (by norm_num)) ENNReal.toReal_nonneg
  have hprod : Real.sqrt (LiebThirring.exchangeEnergy γ *
      LiebThirring.exchangeEnergy (γ ∘L (1 - γ)).posSqrt) ≤
      Real.sqrt (Real.sqrt (2 * LiebThirring.spinKineticEnergy γ * γ.nuclearENorm.toReal) *
        Real.sqrt (2 * LiebThirring.spinKineticEnergy γ *
          (γ ∘L (1 - γ)).nuclearENorm.toReal)) :=
    Real.sqrt_le_sqrt (mul_le_mul hXγ hXD (LiebThirring.exchangeEnergy_nonneg _)
      (Real.sqrt_nonneg _))
  linarith [exchangeEnergy_posSqrt_sub_self_le hγ, hprod, hXD]

end ExchangeGap

/-! ### 3. Ball-Localized Coulomb Young Bound and $O(Z^{7/3})$ Kinetic A Priori Bound -/

section KineticAPriori

private lemma integrableOn_norm_rpow_neg_five_halves (R : ℝ) :
    IntegrableOn (fun x : R3 ↦ ‖x‖ ^ (-(5 / 2 : ℝ))) (Metric.ball (0 : R3) R) volume := by
  have hdim : Module.finrank ℝ R3 = 3 := finrank_euclideanSpace_fin
  refine integrableOn_ball_of_norm_le_rpow (C := 1) (α := (5 / 2 : ℝ))
    (by omega) (by rw [hdim]; norm_num)
    (ae_of_all _ fun x ↦ ?_) ?_
  · rw [one_mul, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg x) _)]
  · exact (continuous_norm.measurable.pow_const _).aestronglyMeasurable

private lemma integral_norm_rpow_neg_five_halves_ball {R : ℝ} (hR : 0 < R) :
    ∫ x in Metric.ball (0 : R3) R, ‖x‖ ^ (-(5 / 2 : ℝ)) =
      R ^ (1 / 2 : ℝ) * ∫ y in Metric.ball (0 : R3) 1, ‖y‖ ^ (-(5 / 2 : ℝ)) := by
  have hball : (fun y : R3 ↦ R • y) '' Metric.ball (0 : R3) 1 = Metric.ball (0 : R3) R := by
    ext x
    simp only [Set.mem_image, Metric.mem_ball, dist_zero_right]
    constructor
    · rintro ⟨y, hy, rfl⟩
      rw [norm_smul, Real.norm_of_nonneg hR.le]
      nlinarith
    · intro hx
      refine ⟨R⁻¹ • x, ?_, smul_inv_smul₀ hR.ne' x⟩
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR.le)]
      exact (inv_mul_lt_iff₀ hR).mpr (by simpa using hx)
  have hdim : Module.finrank ℝ R3 = 3 := finrank_euclideanSpace_fin
  have hcomp : ∫ x in Metric.ball (0 : R3) R, ‖x‖ ^ (-(5 / 2 : ℝ)) =
      ∫ y in Metric.ball (0 : R3) 1, |R ^ 3| * ‖R • y‖ ^ (-(5 / 2 : ℝ)) := by
    rw [← hball, MeasureTheory.integral_image_eq_integral_abs_det_fderiv_smul volume
      Metric.isOpen_ball.measurableSet (f := fun y : R3 ↦ R • y)
      (f' := fun _ ↦ R • ContinuousLinearMap.id ℝ R3)
      (fun y _ ↦ ((hasFDerivAt_id y).const_smul R).hasFDerivWithinAt)
      (fun y₁ _ y₂ _ h ↦ smul_right_injective R3 hR.ne' h)]
    refine setIntegral_congr_fun Metric.isOpen_ball.measurableSet fun y _ ↦ ?_
    have hdet : (R • ContinuousLinearMap.id ℝ R3).det = R ^ 3 := by
      change (R • LinearMap.id (R := ℝ) (M := R3)).det = R ^ 3
      rw [LinearMap.det_smul, LinearMap.det_id, mul_one, hdim]
    rw [hdet, smul_eq_mul]
  rw [hcomp, abs_of_pos (pow_pos hR 3)]
  have hpow : ∀ y : R3, R ^ 3 * ‖R • y‖ ^ (-(5 / 2 : ℝ)) =
      R ^ (1 / 2 : ℝ) * ‖y‖ ^ (-(5 / 2 : ℝ)) := fun y ↦ by
    rw [norm_smul, Real.norm_of_nonneg hR.le,
      Real.mul_rpow hR.le (norm_nonneg y), ← mul_assoc,
      ← Real.rpow_natCast R 3, ← Real.rpow_add hR]
    norm_num
  simp_rw [hpow, integral_const_mul]

private lemma young_five_thirds {a b t : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (ht : 0 < t) :
    a * b ≤ (3 / 5 : ℝ) * t ^ (5 / 3 : ℝ) * a ^ (5 / 3 : ℝ) +
      (2 / 5 : ℝ) * t ^ (-(5 / 2 : ℝ)) * b ^ (5 / 2 : ℝ) := by
  have hpq : (3 / 5 : ℝ) + (2 / 5 : ℝ) = 1 := by norm_num
  have h1 : 0 ≤ (t * a) ^ (5 / 3 : ℝ) := Real.rpow_nonneg (mul_nonneg ht.le ha) _
  have h2 : 0 ≤ (t⁻¹ * b) ^ (5 / 2 : ℝ) := Real.rpow_nonneg (mul_nonneg (inv_nonneg.mpr ht.le) hb) _
  have hgm := Real.geom_mean_le_arith_mean2_weighted (by norm_num : (0 : ℝ) ≤ 3 / 5)
    (by norm_num : (0 : ℝ) ≤ 2 / 5) h1 h2 hpq
  have hL1 : ((t * a) ^ (5 / 3 : ℝ)) ^ (3 / 5 : ℝ) = t * a := by
    rw [← Real.rpow_mul (mul_nonneg ht.le ha)]
    norm_num
  have hL2 : ((t⁻¹ * b) ^ (5 / 2 : ℝ)) ^ (2 / 5 : ℝ) = t⁻¹ * b := by
    rw [← Real.rpow_mul (mul_nonneg (inv_nonneg.mpr ht.le) hb)]
    norm_num
  rw [hL1, hL2] at hgm
  have hprod : (t * a) * (t⁻¹ * b) = a * b := by field_simp
  rw [hprod, Real.mul_rpow ht.le ha, Real.mul_rpow (inv_nonneg.mpr ht.le) hb,
    Real.inv_rpow ht.le, ← Real.rpow_neg ht.le] at hgm
  linarith

/-- **Ball-localized Coulomb Young inequality**: there is a universal constant $C > 0$ such that
for every nonnegative density $\rho \in L^{5/3}(\mathbb{R}^3)$, every radius $R > 0$, and every
$\eta > 0$,
$$\int_{B(0, R)} \frac{\rho(x)}{\|x\|}\,dx
  \le \eta \int_{\mathbb{R}^3} \rho(x)^{5/3}\,dx + C\,\eta^{-3/2}\,R^{1/2}.$$ -/
theorem exists_ball_coulomb_young_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ {ρ : EuclideanSpace ℝ (Fin 3) → ℝ},
      (∀ x, 0 ≤ ρ x) →
      Integrable (fun x : EuclideanSpace ℝ (Fin 3) ↦ ρ x ^ (5 / 3 : ℝ)) volume →
      ∀ {R η : ℝ}, 0 < R → 0 < η →
        IntegrableOn (fun x : EuclideanSpace ℝ (Fin 3) ↦ ρ x / ‖x‖) (Metric.ball 0 R) volume ∧
        ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) R, ρ x / ‖x‖ ≤
          η * (∫ x : EuclideanSpace ℝ (Fin 3), ρ x ^ (5 / 3 : ℝ)) +
            C * η ^ (-(3 / 2 : ℝ)) * R ^ (1 / 2 : ℝ) := by
  let I₀ : ℝ := ∫ y in Metric.ball (0 : R3) 1, ‖y‖ ^ (-(5 / 2 : ℝ))
  have hI₀_nn : 0 ≤ I₀ := setIntegral_nonneg Metric.isOpen_ball.measurableSet
    fun y _ ↦ Real.rpow_nonneg (norm_nonneg y) _
  let C : ℝ := (2 / 5 : ℝ) * (5 / 3 : ℝ) ^ (-(3 / 2 : ℝ)) * (I₀ + 1)
  have hC_pos : 0 < C := by positivity
  refine ⟨C, hC_pos, fun {ρ} hρ_nn hρ53 {R η} hR hη ↦ ?_⟩
  let t : ℝ := ((5 / 3 : ℝ) * η) ^ (3 / 5 : ℝ)
  have ht_pos : 0 < t := Real.rpow_pos_of_pos (by positivity) _
  have ht53 : (3 / 5 : ℝ) * t ^ (5 / 3 : ℝ) = η := by
    dsimp only [t]
    rw [← Real.rpow_mul (by positivity)]
    norm_num
    ring
  have ht52 : (2 / 5 : ℝ) * t ^ (-(5 / 2 : ℝ)) =
      (2 / 5 : ℝ) * (5 / 3 : ℝ) ^ (-(3 / 2 : ℝ)) * η ^ (-(3 / 2 : ℝ)) := by
    dsimp only [t]
    rw [← Real.rpow_mul (by positivity)]
    norm_num
    rw [Real.mul_rpow (by positivity) hη.le]
    ring
  have hpt (x : R3) : ρ x / ‖x‖ ≤
      η * ρ x ^ (5 / 3 : ℝ) +
        (2 / 5 : ℝ) * (5 / 3 : ℝ) ^ (-(3 / 2 : ℝ)) * η ^ (-(3 / 2 : ℝ)) *
          ‖x‖ ^ (-(5 / 2 : ℝ)) := by
    have hy := young_five_thirds (hρ_nn x) (inv_nonneg.mpr (norm_nonneg x)) ht_pos
    rw [ht53, ht52, ← div_eq_mul_inv, Real.inv_rpow (norm_nonneg x),
      ← Real.rpow_neg (norm_nonneg x)] at hy
    exact hy
  have hρ_meas : AEMeasurable ρ volume := by
    have h1 := hρ53.aestronglyMeasurable.aemeasurable.pow_const (3 / 5 : ℝ)
    refine h1.congr (ae_of_all _ fun x ↦ ?_)
    dsimp only
    rw [← Real.rpow_mul (hρ_nn x)]
    norm_num
  have hdom_int : IntegrableOn
      (fun x : R3 ↦ η * ρ x ^ (5 / 3 : ℝ) +
        (2 / 5 : ℝ) * (5 / 3 : ℝ) ^ (-(3 / 2 : ℝ)) * η ^ (-(3 / 2 : ℝ)) *
          ‖x‖ ^ (-(5 / 2 : ℝ))) (Metric.ball 0 R) volume :=
    (hρ53.const_mul η).integrableOn.add ((integrableOn_norm_rpow_neg_five_halves R).const_mul _)
  have hquot_int : IntegrableOn (fun x : R3 ↦ ρ x / ‖x‖) (Metric.ball 0 R) volume :=
    hdom_int.mono'
      (hρ_meas.div continuous_norm.measurable.aemeasurable).aestronglyMeasurable.restrict
      (ae_of_all _ fun x ↦ by
        rw [Real.norm_of_nonneg (div_nonneg (hρ_nn x) (norm_nonneg x))]; exact hpt x)
  refine ⟨hquot_int, ?_⟩
  calc ∫ x in Metric.ball (0 : R3) R, ρ x / ‖x‖
      ≤ ∫ x in Metric.ball (0 : R3) R, (η * ρ x ^ (5 / 3 : ℝ) +
          (2 / 5 : ℝ) * (5 / 3 : ℝ) ^ (-(3 / 2 : ℝ)) * η ^ (-(3 / 2 : ℝ)) *
            ‖x‖ ^ (-(5 / 2 : ℝ))) :=
        setIntegral_mono_on hquot_int hdom_int Metric.isOpen_ball.measurableSet fun x _ ↦ hpt x
    _ = η * (∫ x in Metric.ball (0 : R3) R, ρ x ^ (5 / 3 : ℝ)) +
          (2 / 5 : ℝ) * (5 / 3 : ℝ) ^ (-(3 / 2 : ℝ)) * η ^ (-(3 / 2 : ℝ)) *
            (∫ x in Metric.ball (0 : R3) R, ‖x‖ ^ (-(5 / 2 : ℝ))) := by
        rw [integral_add (hρ53.const_mul η).integrableOn
            ((integrableOn_norm_rpow_neg_five_halves R).const_mul _),
          integral_const_mul, integral_const_mul]
    _ ≤ η * (∫ x : R3, ρ x ^ (5 / 3 : ℝ)) +
          (2 / 5 : ℝ) * (5 / 3 : ℝ) ^ (-(3 / 2 : ℝ)) * η ^ (-(3 / 2 : ℝ)) *
            (R ^ (1 / 2 : ℝ) * I₀) := by
        rw [integral_norm_rpow_neg_five_halves_ball hR]
        exact add_le_add (mul_le_mul_of_nonneg_left
          (setIntegral_le_integral hρ53 (ae_of_all _ fun x ↦ Real.rpow_nonneg (hρ_nn x) _))
          hη.le) le_rfl
    _ ≤ η * (∫ x : R3, ρ x ^ (5 / 3 : ℝ)) + C * η ^ (-(3 / 2 : ℝ)) * R ^ (1 / 2 : ℝ) := by
        refine add_le_add le_rfl ?_
        have hle : I₀ ≤ I₀ + 1 := le_add_of_nonneg_right zero_le_one
        have hfac : 0 ≤ (2 / 5 : ℝ) * (5 / 3 : ℝ) ^ (-(3 / 2 : ℝ)) * η ^ (-(3 / 2 : ℝ)) *
            R ^ (1 / 2 : ℝ) := by positivity
        dsimp only [C]
        nlinarith [mul_le_mul_of_nonneg_left hle hfac]

/-- **A priori $O(Z^{7/3})$ kinetic energy bound for Müller sub-zero states**: for every fixed spin
multiplicity $q \ge 1$, there exists $C > 0$ such that for all $Z \ge 1$ and all particle-bounded
density matrices $\gamma \in \mathfrak{Q}_Z$ with $\mathcal{E}_Z^{\mathrm{M}}(\gamma) \le 0$,
$$T(\gamma) \le C\,Z^{7/3}.$$ -/
theorem spinKineticEnergy_le_of_mullerEnergy_nonpos {q : ℕ} (hq : 1 ≤ q) :
    ∃ C : ℝ, 0 < C ∧ ∀ {Z : ℝ}, 1 ≤ Z →
      ∀ {γ : Lp ℂ 2 (LiebThirring.spinMeasure (EuclideanSpace ℝ (Fin 3)) q) →L[ℂ]
        Lp ℂ 2 (LiebThirring.spinMeasure (EuclideanSpace ℝ (Fin 3)) q)},
      LiebThirring.IsParticleBoundedDensityMatrix Z γ →
      LiebThirring.mullerEnergy Z γ ≤ 0 →
      LiebThirring.spinKineticEnergy γ ≤ C * Z ^ (7 / 3 : ℝ) := by
  obtain ⟨C₀, hC₀_pos, hball⟩ := exists_ball_coulomb_young_bound
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
  let cq : ℝ := (1 / 2 : ℝ) * Spectral.ruminConst3D * (q : ℝ) ^ (-(2 / 3 : ℝ))
  have hcq_pos : 0 < cq := mul_pos (mul_pos (by norm_num) Spectral.ruminConst3D_pos) (by positivity)
  let C : ℝ := 2 * (C₀ * (4 / cq) ^ (3 / 2 : ℝ) + 3)
  have hC_pos : 0 < C := by positivity
  refine ⟨C, hC_pos, fun {Z} hZ {γ} hγ_pb hE_nonpos ↦ ?_⟩
  have hZ_pos : 0 < Z := lt_of_lt_of_le zero_lt_one hZ
  obtain ⟨hγ_adm, hγ_N⟩ := (LiebThirring.isParticleBoundedDensityMatrix_iff Z γ).mp hγ_pb
  obtain ⟨hγ_pos, _, hγ_tr, _⟩ := (LiebThirring.isAdmissibleDensityMatrix_iff γ).mp hγ_adm
  obtain ⟨hρ53_int, hLT⟩ := Spectral.liebThirring_kinetic_spin hq hγ_adm
  have hρ_int : Integrable (LiebThirring.spinOneBodyDensity γ) volume :=
    LiebThirring.integrable_spinOneBodyDensity hγ_pos hγ_tr
  have hρ_mass : ∫ x : R3, LiebThirring.spinOneBodyDensity γ x ≤ Z := by
    rw [LiebThirring.integral_spinOneBodyDensity_eq_nuclearENorm hγ_pos hγ_tr]; exact hγ_N
  have hdiv_int : Integrable (fun x : R3 ↦ LiebThirring.spinOneBodyDensity γ x / ‖x‖) volume := by
    have h0 := (LiebThirring.integrable_and_integral_spinOneBodyDensity_div_norm_sub
      (0 : R3) zero_lt_one hγ_adm).1
    simpa only [sub_zero] using h0
  let R : ℝ := Z ^ (-(1 / 3 : ℝ))
  have hR_pos : 0 < R := Real.rpow_pos_of_pos hZ_pos _
  let η : ℝ := cq / (4 * Z)
  have hη_pos : 0 < η := by positivity
  have hsplit : ∫ x : R3, LiebThirring.spinOneBodyDensity γ x / ‖x‖ =
      (∫ x in Metric.ball (0 : R3) R, LiebThirring.spinOneBodyDensity γ x / ‖x‖) +
      ∫ x in (Metric.ball (0 : R3) R)ᶜ, LiebThirring.spinOneBodyDensity γ x / ‖x‖ :=
    (integral_add_compl Metric.isOpen_ball.measurableSet hdiv_int).symm
  have hout : ∫ x in (Metric.ball (0 : R3) R)ᶜ, LiebThirring.spinOneBodyDensity γ x / ‖x‖ ≤
      R⁻¹ * Z := by
    have hpt : ∀ x ∈ (Metric.ball (0 : R3) R)ᶜ,
        LiebThirring.spinOneBodyDensity γ x / ‖x‖ ≤ R⁻¹ * LiebThirring.spinOneBodyDensity γ x := by
      intro x hx
      rw [Set.mem_compl_iff, Metric.mem_ball, dist_zero_right, not_lt] at hx
      rw [div_eq_mul_inv, mul_comm]
      exact mul_le_mul_of_nonneg_right (inv_anti₀ hR_pos hx)
        (LiebThirring.spinOneBodyDensity_nonneg γ x)
    calc ∫ x in (Metric.ball (0 : R3) R)ᶜ, LiebThirring.spinOneBodyDensity γ x / ‖x‖
        ≤ ∫ x in (Metric.ball (0 : R3) R)ᶜ, R⁻¹ * LiebThirring.spinOneBodyDensity γ x :=
          setIntegral_mono_on hdiv_int.integrableOn (hρ_int.const_mul R⁻¹).integrableOn
            Metric.isOpen_ball.measurableSet.compl hpt
      _ = R⁻¹ * ∫ x in (Metric.ball (0 : R3) R)ᶜ, LiebThirring.spinOneBodyDensity γ x :=
          integral_const_mul _ _
      _ ≤ R⁻¹ * ∫ x : R3, LiebThirring.spinOneBodyDensity γ x :=
          mul_le_mul_of_nonneg_left (setIntegral_le_integral hρ_int
            (ae_of_all _ fun x ↦ LiebThirring.spinOneBodyDensity_nonneg γ x))
            (inv_nonneg.mpr hR_pos.le)
      _ ≤ R⁻¹ * Z := mul_le_mul_of_nonneg_left hρ_mass (inv_nonneg.mpr hR_pos.le)
  have hin := (hball (LiebThirring.spinOneBodyDensity_nonneg γ) hρ53_int hR_pos hη_pos).2
  have hZ_out : Z * (R⁻¹ * Z) = Z ^ (7 / 3 : ℝ) := by
    have hRinv : R⁻¹ = Z ^ (1 / 3 : ℝ) := by
      dsimp only [R]; rw [← Real.rpow_neg hZ_pos.le, neg_neg]
    calc Z * (R⁻¹ * Z) = Z ^ (1 : ℝ) * Z ^ (1 / 3 : ℝ) * Z ^ (1 : ℝ) := by
            rw [hRinv, Real.rpow_one]; ring
      _ = Z ^ ((1 : ℝ) + 1 / 3 + 1) := by rw [← Real.rpow_add hZ_pos, ← Real.rpow_add hZ_pos]
      _ = Z ^ (7 / 3 : ℝ) := by norm_num
  have hZ_in1 : Z * (η * ∫ x : R3, LiebThirring.spinOneBodyDensity γ x ^ (5 / 3 : ℝ)) ≤
      (1 / 4 : ℝ) * LiebThirring.spinKineticEnergy γ := by
    have heq : Z * (η * ∫ x : R3, LiebThirring.spinOneBodyDensity γ x ^ (5 / 3 : ℝ)) =
        (1 / 4 : ℝ) * (cq * ∫ x : R3, LiebThirring.spinOneBodyDensity γ x ^ (5 / 3 : ℝ)) := by
      dsimp only [η]; field_simp
    rw [heq]
    exact mul_le_mul_of_nonneg_left hLT (by norm_num)
  have hZ_in2 : Z * (C₀ * η ^ (-(3 / 2 : ℝ)) * R ^ (1 / 2 : ℝ)) =
      C₀ * (4 / cq) ^ (3 / 2 : ℝ) * Z ^ (7 / 3 : ℝ) := by
    have hη_pow : η ^ (-(3 / 2 : ℝ)) = (4 / cq) ^ (3 / 2 : ℝ) * Z ^ (3 / 2 : ℝ) := by
      dsimp only [η]
      rw [Real.rpow_neg (by positivity), ← Real.inv_rpow (by positivity), inv_div,
        mul_div_right_comm, Real.mul_rpow (by positivity) hZ_pos.le]
    have hR_pow : R ^ (1 / 2 : ℝ) = Z ^ (-(1 / 6 : ℝ)) := by
      dsimp only [R]; rw [← Real.rpow_mul hZ_pos.le]; norm_num
    have hZ_exp : Z * (Z ^ (3 / 2 : ℝ) * Z ^ (-(1 / 6 : ℝ))) = Z ^ (7 / 3 : ℝ) := by
      calc Z * (Z ^ (3 / 2 : ℝ) * Z ^ (-(1 / 6 : ℝ)))
          = Z ^ (1 : ℝ) * (Z ^ (3 / 2 : ℝ) * Z ^ (-(1 / 6 : ℝ))) := by rw [Real.rpow_one]
        _ = Z ^ ((1 : ℝ) + (3 / 2 + -(1 / 6))) := by
            rw [← Real.rpow_add hZ_pos, ← Real.rpow_add hZ_pos]
        _ = Z ^ (7 / 3 : ℝ) := by norm_num
    calc Z * (C₀ * η ^ (-(3 / 2 : ℝ)) * R ^ (1 / 2 : ℝ))
        = C₀ * (4 / cq) ^ (3 / 2 : ℝ) * (Z * (Z ^ (3 / 2 : ℝ) * Z ^ (-(1 / 6 : ℝ)))) := by
            rw [hη_pow, hR_pow]; ring
      _ = C₀ * (4 / cq) ^ (3 / 2 : ℝ) * Z ^ (7 / 3 : ℝ) := by rw [hZ_exp]
  have hAtt : LiebThirring.spinNuclearAttraction Z γ ≤
      (1 / 4 : ℝ) * LiebThirring.spinKineticEnergy γ +
        (C₀ * (4 / cq) ^ (3 / 2 : ℝ) + 1) * Z ^ (7 / 3 : ℝ) := by
    rw [LiebThirring.spinNuclearAttraction_def, hsplit, mul_add]
    have h1 := mul_le_mul_of_nonneg_left hin hZ_pos.le
    rw [mul_add, hZ_in2] at h1
    have h2 := mul_le_mul_of_nonneg_left hout hZ_pos.le
    rw [hZ_out] at h2
    linarith [h1, h2, hZ_in1]
  have hEx : LiebThirring.exchangeEnergy γ.posSqrt ≤
      (1 / 4 : ℝ) * LiebThirring.spinKineticEnergy γ + 2 * Z ^ (7 / 3 : ℝ) := by
    have hX := LiebThirring.exchangeEnergy_posSqrt_le (β := (1 / 16 : ℝ)) (by norm_num) hγ_adm
    have hZ_le : Z ≤ Z ^ (7 / 3 : ℝ) := by
      calc Z = Z ^ (1 : ℝ) := (Real.rpow_one Z).symm
        _ ≤ Z ^ (7 / 3 : ℝ) := Real.rpow_le_rpow_of_exponent_le hZ (by norm_num)
    linarith [hX, hγ_N, hZ_le]
  have hDir : 0 ≤ LiebThirring.directCoulombEnergy (LiebThirring.spinOneBodyDensity γ) :=
    LiebThirring.directCoulombEnergy_nonneg (LiebThirring.spinOneBodyDensity_nonneg γ)
  rw [LiebThirring.mullerEnergy_def] at hE_nonpos
  dsimp only [C]
  linarith [hE_nonpos, hAtt, hEx, hDir]

end KineticAPriori

end PaperLib.Variational

end
