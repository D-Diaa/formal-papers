module

public import PaperLib.Analysis.CoronaCauchyBeltrami.DenjoyAhlfors
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Maximum Principles for Denjoy Cauchy Transforms and $H^\infty(\mathbb{C} \setminus E)$

This module re-exports `PaperLib.Analysis.CoronaCauchyBeltrami.DenjoyAhlfors` (and transitively
`PaperLib.Analysis.CoronaCauchyBeltrami.DenjoyCauchyTrace`) and establishes the $L^p$ $k$-th
power and $H^\infty$ boundary maximum principles on real Denjoy domains $\mathbb{C} \setminus E$:

- Poisson integral representation of upper and lower horizontal slices of `Complex.Denjoy.cauchyE`.
- $L^p$ contraction of the Poisson convolution operator via Hölder's inequality and Tonelli's
  theorem (`lintegral_enorm_poissonConv_rpow_le`).
- $L^2(\mathbb{R})$ convergence of powers $(\mathcal{C}_E \psi(x \pm i y))^j$ via the
  Mihlin–Hörmander $L^p$ boundedness of `TauCeti.rieszTransform`.
- The general $L^p$ $k$-th power Cauchy maximum principle
  (`Complex.Denjoy.cauchyE_norm_le_of_ae_boundary_le`) and its $H^\infty$ boundary maximum
  principle corollary (`Complex.Denjoy.norm_le_of_ae_boundary_le`).

## Main declarations

- `Complex.Denjoy.cauchyE_norm_le_of_ae_boundary_le`
- `Complex.Denjoy.norm_le_of_ae_boundary_le`
-/

open MeasureTheory Filter Topology Set Metric Complex
open PaperLib.Analysis.Complex
open scoped ENNReal NNReal

namespace Complex.Denjoy

private lemma isOpen_compl_ofReal_set {E : Set ℝ} (hE : IsCompact E) :
    IsOpen (Complex.ofReal '' E)ᶜ :=
  (hE.image Complex.continuous_ofReal).isClosed.isOpen_compl

private lemma mem_compl_ofReal_of_im_ne_zero {E : Set ℝ} {z : ℂ} (hz : z.im ≠ 0) :
    z ∈ (Complex.ofReal '' E)ᶜ := by
  rintro ⟨t, _, rfl⟩; exact hz (by simp)

private lemma cauchyE_eq_poissonIntegral_upper {E : Set ℝ} (hE : IsCompact E) {ψ : ℝ → ℂ}
    (hmem : MemLp (E.indicator ψ) 2 (volume : Measure ℝ)) (x : ℝ) {y : ℝ} (hy : 0 < y) :
    cauchyE E ψ ((x : ℂ) + (y : ℂ) * I) =
      ∫ t : ℝ, (poissonKernelUHP ((x : ℂ) + (y : ℂ) * I) t : ℂ) *
        (((1 / 2 : ℂ) • hmem.toLp _ + (Complex.I / 2) • hilbertTransform1D (hmem.toLp _) :
          Lp ℂ 2 (volume : Measure ℝ)) t) := by
  have hfinE : IsFiniteMeasure (volume.restrict E) := ⟨by simpa using hE.measure_lt_top⟩
  have hψ_int : IntegrableOn ψ E volume :=
    ((memLp_indicator_iff_restrict hE.measurableSet.nullMeasurableSet).1 hmem).integrable one_le_two
  have hshift : ∀ ε : ℝ, 0 < ε → cauchyE E ψ ((x : ℂ) + ((y + ε : ℝ) : ℂ) * I) =
      ∫ t : ℝ, (poissonKernelUHP ((x : ℂ) + (y : ℂ) * I) t : ℂ) *
        cauchyE E ψ ((t : ℂ) + (ε : ℂ) * I) := fun ε hε ↦ by
    let F : ℂ → ℂ := fun z ↦ cauchyE E ψ (z + (ε : ℂ) * I)
    have hF_diff : DifferentiableOn ℂ F {z : ℂ | 0 < z.im} :=
      (differentiableOn_cauchyE hE hψ_int).comp
        (differentiableOn_id.add (differentiableOn_const _))
        fun z (hz : 0 < z.im) ↦ mem_compl_ofReal_of_im_ne_zero (by simp; linarith)
    have hF_cont : ContinuousOn F {z : ℂ | 0 ≤ z.im} :=
      (differentiableOn_cauchyE hE hψ_int).continuousOn.comp
        (continuousOn_id.add continuousOn_const)
        fun z (hz : 0 ≤ z.im) ↦ mem_compl_ofReal_of_im_ne_zero (by simp; linarith)
    set B : ℝ := (2 * Real.pi * ε)⁻¹ * ∫ t in E, ‖ψ t‖
    have hF_bdd : ∀ z : ℂ, 0 ≤ z.im → ‖F z‖ ≤ B := fun z hz ↦ by
      have him : ε ≤ (z + (ε : ℂ) * I).im := by simp [hz]
      have hdist : ∀ t ∈ E, ε ≤ ‖(t : ℂ) - (z + (ε : ℂ) * I)‖ := fun t _ ↦ by
        have h := Complex.abs_im_le_norm ((t : ℂ) - (z + (ε : ℂ) * I))
        simp only [Complex.sub_im, Complex.ofReal_im, zero_sub, abs_neg] at h
        exact him.trans ((le_abs_self _).trans h)
      have hi : IntegrableOn (fun t : ℝ ↦ ψ t / ((t : ℂ) - (z + (ε : ℂ) * I))) E volume := by
        have hm : AEStronglyMeasurable (fun t : ℝ ↦ ψ t / ((t : ℂ) - (z + (ε : ℂ) * I)))
            (volume.restrict E) :=
          (hψ_int.aestronglyMeasurable.mul
            ((Complex.continuous_ofReal.measurable.sub
              measurable_const).inv.aestronglyMeasurable)).congr
            (.of_forall fun _ ↦ (div_eq_mul_inv _ _).symm)
        refine (hψ_int.norm.const_mul ε⁻¹).mono' hm
          ((ae_restrict_iff' hE.measurableSet).2 (.of_forall fun t ht ↦ ?_))
        rw [norm_div, div_eq_inv_mul]
        exact mul_le_mul_of_nonneg_right (inv_anti₀ hε (hdist t ht)) (norm_nonneg _)
      dsimp [F]; rw [cauchyE_def, norm_mul, one_div, norm_inv, norm_mul, norm_mul, norm_ofNat,
        Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one]
      calc (2 * Real.pi)⁻¹ * ‖∫ t in E, ψ t / ((t : ℂ) - (z + (ε : ℂ) * I))‖
          ≤ (2 * Real.pi)⁻¹ * ∫ t in E, ‖ψ t / ((t : ℂ) - (z + (ε : ℂ) * I))‖ := by
            gcongr; exact norm_integral_le_integral_norm _
        _ ≤ (2 * Real.pi)⁻¹ * ∫ t in E, ε⁻¹ * ‖ψ t‖ := by
            refine mul_le_mul_of_nonneg_left
              (setIntegral_mono_on hi.norm (hψ_int.norm.const_mul _) hE.measurableSet
                fun t ht ↦ ?_) (by positivity)
            rw [norm_div, div_eq_inv_mul]
            exact mul_le_mul_of_nonneg_right (inv_anti₀ hε (hdist t ht)) (norm_nonneg _)
        _ = B := by rw [integral_const_mul]; dsimp [B]; field_simp
    have hopen : IsOpen {z : ℂ | 0 < z.im} := isOpen_lt continuous_const Complex.continuous_im
    have hre := harmonic_eq_poissonIntegral_of_bounded (v := fun z ↦ (F z).re) (B := B)
      (fun z hz ↦ ((hF_diff.analyticOnNhd hopen) z hz).harmonicAt_re)
      (Complex.continuous_re.comp_continuousOn hF_cont)
      (fun z hz ↦ (Complex.abs_re_le_norm (F z)).trans (hF_bdd z hz))
      (w := (x : ℂ) + (y : ℂ) * I) (by simp [hy])
    have him := harmonic_eq_poissonIntegral_of_bounded (v := fun z ↦ (F z).im) (B := B)
      (fun z hz ↦ ((hF_diff.analyticOnNhd hopen) z hz).harmonicAt_im)
      (Complex.continuous_im.comp_continuousOn hF_cont)
      (fun z hz ↦ (Complex.abs_im_le_norm (F z)).trans (hF_bdd z hz))
      (w := (x : ℂ) + (y : ℂ) * I) (by simp [hy])
    have hint_PF : Integrable (fun t : ℝ ↦
        (poissonKernelUHP ((x : ℂ) + (y : ℂ) * I) t : ℂ) * F t) volume := by
      have hP := integrable_poissonKernelUHP (w := (x : ℂ) + (y : ℂ) * I) (by simp [hy])
      refine (hP.const_mul B).mono'
        ((Complex.continuous_ofReal.comp_aestronglyMeasurable hP.aestronglyMeasurable).mul
          (hF_cont.comp_continuous Complex.continuous_ofReal fun _ ↦ by simp).aestronglyMeasurable)
        (.of_forall fun t ↦ ?_)
      rw [norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (poissonKernelUHP_nonneg (by simp [hy]) t), mul_comm]
      exact mul_le_mul_of_nonneg_right (hF_bdd t (by simp))
        (poissonKernelUHP_nonneg (by simp [hy]) t)
    have hFz : F ((x : ℂ) + (y : ℂ) * I) = cauchyE E ψ ((x : ℂ) + ((y + ε : ℝ) : ℂ) * I) := by
      dsimp [F]; congr 1; push_cast; ring
    rw [← hFz]
    apply Complex.ext
    · rw [hre, ← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hint_PF]
      exact integral_congr_ae (.of_forall fun t ↦ by simp)
    · rw [him, ← Complex.imCLM_apply, ← Complex.imCLM.integral_comp_comm hint_PF]
      exact integral_congr_ae (.of_forall fun t ↦ by simp)
  have hP_mem : MemLp (fun t : ℝ ↦ (poissonKernelUHP ((x : ℂ) + (y : ℂ) * I) t : ℂ)) 2 volume := by
    have hP := integrable_poissonKernelUHP (w := (x : ℂ) + (y : ℂ) * I) (by simp [hy])
    refine (memLp_two_iff_integrable_sq_norm
      (Complex.continuous_ofReal.comp_aestronglyMeasurable hP.aestronglyMeasurable)).2 ?_
    refine (hP.const_mul (1 / (Real.pi * y))).mono'
      ((Complex.continuous_ofReal.comp_aestronglyMeasurable hP.aestronglyMeasurable).norm.pow 2)
      (.of_forall fun t ↦ ?_)
    have hnn := poissonKernelUHP_nonneg (w := (x : ℂ) + (y : ℂ) * I) (by simp [hy]) t
    have hle := poissonKernelUHP_le (w := (x : ℂ) + (y : ℂ) * I) (by simp [hy]) t
    simp only [Complex.add_im, Complex.ofReal_im, zero_add, Complex.mul_I_im, Complex.ofReal_re]
      at hle
    rw [Real.norm_of_nonneg (sq_nonneg _), Complex.norm_real, Real.norm_of_nonneg hnn, sq]
    exact mul_le_mul_of_nonneg_right hle hnn
  have hLHS : Tendsto (fun ε : ℝ ↦ cauchyE E ψ ((x : ℂ) + ((y + ε : ℝ) : ℂ) * I))
      (𝓝[>] (0 : ℝ)) (𝓝 (cauchyE E ψ ((x : ℂ) + (y : ℂ) * I))) := by
    have hc := ((differentiableOn_cauchyE hE hψ_int).differentiableAt
      ((isOpen_compl_ofReal_set hE).mem_nhds
        (mem_compl_ofReal_of_im_ne_zero (z := (x : ℂ) + (y : ℂ) * I)
          (by simp [hy.ne'])))).continuousAt.tendsto
    have harg : Tendsto (fun ε : ℝ ↦ (x : ℂ) + ((y + ε : ℝ) : ℂ) * I) (𝓝[>] (0 : ℝ))
        (𝓝 ((x : ℂ) + (y : ℂ) * I)) := by
      have h0 : Tendsto (fun ε : ℝ ↦ ((y + ε : ℝ) : ℂ)) (𝓝[>] (0 : ℝ)) (𝓝 (y : ℂ)) := by
        have hreal : Tendsto (fun ε : ℝ ↦ y + ε) (𝓝[>] (0 : ℝ)) (𝓝 y) := by
          have h1 := (tendsto_const_nhds (x := y)).add
            (tendsto_id.mono_left (nhdsWithin_le_nhds (a := (0 : ℝ)) (s := Set.Ioi 0)))
          rwa [add_zero] at h1
        exact Complex.continuous_ofReal.continuousAt.tendsto.comp hreal
      exact tendsto_const_nhds.add (h0.mul_const I)
    exact hc.comp harg
  set fLp : Lp ℂ 2 (volume : Measure ℝ) :=
    (1 / 2 : ℂ) • hmem.toLp _ + (Complex.I / 2) • hilbertTransform1D (hmem.toLp _)
  have hRHS : Tendsto (fun ε : ℝ ↦
      if hε : 0 < ε then ∫ t : ℝ, (poissonKernelUHP ((x : ℂ) + (y : ℂ) * I) t : ℂ) *
        cauchyE E ψ ((t : ℂ) + (ε : ℂ) * I) else 0)
      (𝓝[>] (0 : ℝ)) (𝓝 (∫ t : ℝ, (poissonKernelUHP ((x : ℂ) + (y : ℂ) * I) t : ℂ) * fLp t)) := by
    let pair : Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] ℂ :=
      (ContinuousLinearMap.lsmul ℂ ℂ : ℂ →L[ℂ] ℂ →L[ℂ] ℂ).lpPairing volume 2 2 (hP_mem.toLp _)
    have hpair : ∀ g : Lp ℂ 2 (volume : Measure ℝ),
        pair g = ∫ t : ℝ, (poissonKernelUHP ((x : ℂ) + (y : ℂ) * I) t : ℂ) * g t := fun g ↦ by
      rw [ContinuousLinearMap.lpPairing_eq_integral]
      refine integral_congr_ae ?_
      filter_upwards [hP_mem.coeFn_toLp] with t ht
      rw [ContinuousLinearMap.lsmul_apply, ht, smul_eq_mul]
    have hlim := (pair.continuous.tendsto fLp).comp (tendsto_cauchyE_L2_upper hE.measurableSet hmem)
    rw [hpair fLp] at hlim
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    simp only [Function.comp_apply, dite_eq_left hε, hpair]
    refine integral_congr_ae ?_
    filter_upwards [(cauchyE_upper_memLp hE.measurableSet hmem hε).coeFn_toLp] with t ht; rw [ht]
  exact tendsto_nhds_unique hLHS (hRHS.congr' (by
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    simp only [dite_eq_left hε, hshift ε hε]))

private lemma cauchyE_eq_poissonIntegral_lower {E : Set ℝ} (hE : IsCompact E) {ψ : ℝ → ℂ}
    (hmem : MemLp (E.indicator ψ) 2 (volume : Measure ℝ)) (x : ℝ) {y : ℝ} (hy : 0 < y) :
    cauchyE E ψ ((x : ℂ) - (y : ℂ) * I) =
      ∫ t : ℝ, (poissonKernelUHP ((x : ℂ) + (y : ℂ) * I) t : ℂ) *
        ((-(1 / 2 : ℂ) • hmem.toLp _ + (Complex.I / 2) • hilbertTransform1D (hmem.toLp _) :
          Lp ℂ 2 (volume : Measure ℝ)) t) := by
  have hmem' : MemLp (E.indicator (fun t ↦ -(starRingEnd ℂ (ψ t)))) 2 (volume : Measure ℝ) :=
    (hmem.norm.mono'
      ((Complex.continuous_conj.comp_aestronglyMeasurable hmem.aestronglyMeasurable).neg)
      (.of_forall fun t ↦ by by_cases ht : t ∈ E <;> simp [ht])).ae_eq
      (.of_forall fun t ↦ by by_cases ht : t ∈ E <;> simp [ht])
  have hconj_cauchy : ∀ z : ℂ, starRingEnd ℂ (cauchyE E ψ (starRingEnd ℂ z)) =
      cauchyE E (fun t ↦ -(starRingEnd ℂ (ψ t))) z := fun z ↦ by
    rw [cauchyE_def, cauchyE_def, map_mul, ← integral_conj]
    have hc : starRingEnd ℂ (1 / (2 * Real.pi * Complex.I)) = -(1 / (2 * Real.pi * Complex.I)) := by
      simp only [one_div, map_inv₀, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
      ring
    rw [hc, show -(1 / (2 * Real.pi * Complex.I)) * (∫ t in E, starRingEnd ℂ (ψ t / ((t : ℂ) -
        starRingEnd ℂ z))) = (1 / (2 * Real.pi * Complex.I)) *
        ∫ t in E, -(starRingEnd ℂ (ψ t / ((t : ℂ) - starRingEnd ℂ z))) by
      rw [integral_neg]; ring]
    congr 1; refine integral_congr_ae (.of_forall fun t ↦ ?_)
    simp [map_div₀, map_sub, neg_div]
  have hup := cauchyE_eq_poissonIntegral_upper hE hmem' x hy
  have hleft : starRingEnd ℂ (cauchyE E ψ ((x : ℂ) - (y : ℂ) * I)) =
      cauchyE E (fun t ↦ -(starRingEnd ℂ (ψ t))) ((x : ℂ) + (y : ℂ) * I) := by
    rw [← hconj_cauchy]; congr 2; simp [map_add, map_mul, sub_eq_add_neg]
  have hLp_eq : ((1 / 2 : ℂ) • hmem'.toLp _ + (Complex.I / 2) • hilbertTransform1D (hmem'.toLp _) :
        Lp ℂ 2 (volume : Measure ℝ)) =ᵐ[volume]
      fun t ↦ starRingEnd ℂ ((-(1 / 2 : ℂ) • hmem.toLp _ +
        (Complex.I / 2) • hilbertTransform1D (hmem.toLp _) : Lp ℂ 2 (volume : Measure ℝ)) t) := by
    let yseq : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
    have hyseq_pos : ∀ n, 0 < yseq n := fun _ ↦ by positivity
    have hyseq_lim : Tendsto yseq atTop (𝓝[>] (0 : ℝ)) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        tendsto_one_div_add_atTop_nhds_zero_nat (.of_forall hyseq_pos)
    have h1 := (tendsto_cauchyE_L2_upper hE.measurableSet hmem').comp hyseq_lim
    have h1' : Tendsto (fun n ↦ (cauchyE_upper_memLp hE.measurableSet hmem' (hyseq_pos n)).toLp _)
        atTop
          (𝓝 ((1 / 2 : ℂ) • hmem'.toLp _ + (Complex.I / 2) • hilbertTransform1D (hmem'.toLp _))) :=
      by simpa only [Function.comp_def, dite_eq_left (hyseq_pos _)] using h1
    obtain ⟨ns₁, hns₁, hae₁⟩ := (tendstoInMeasure_of_tendsto_Lp h1').exists_seq_tendsto_ae
    have h2 := ((tendsto_cauchyE_L2_lower hE.measurableSet hmem).comp hyseq_lim).comp
      hns₁.tendsto_atTop
    have h2' : Tendsto (fun n ↦
        (cauchyE_lower_memLp hE.measurableSet hmem (hyseq_pos (ns₁ n))).toLp _)
        atTop
          (𝓝 (-(1 / 2 : ℂ) • hmem.toLp _ + (Complex.I / 2) • hilbertTransform1D (hmem.toLp _))) :=
      by simpa only [Function.comp_def, dite_eq_left (hyseq_pos _)] using h2
    obtain ⟨ns₂, hns₂, hae₂⟩ := (tendstoInMeasure_of_tendsto_Lp h2').exists_seq_tendsto_ae
    have hev₁ : ∀ᵐ t ∂(volume : Measure ℝ), ∀ k : ℕ,
        ((cauchyE_upper_memLp hE.measurableSet hmem' (hyseq_pos (ns₁ (ns₂ k)))).toLp _ : ℝ → ℂ) t =
          cauchyE E (fun s ↦ -(starRingEnd ℂ (ψ s)))
            ((t : ℂ) + (yseq (ns₁ (ns₂ k)) : ℂ) * I) :=
      ae_all_iff.2 fun k ↦
        (cauchyE_upper_memLp hE.measurableSet hmem' (hyseq_pos (ns₁ (ns₂ k)))).coeFn_toLp
    have hev₂ : ∀ᵐ t ∂(volume : Measure ℝ), ∀ k : ℕ,
        ((cauchyE_lower_memLp hE.measurableSet hmem (hyseq_pos (ns₁ (ns₂ k)))).toLp _ : ℝ → ℂ) t =
          cauchyE E ψ ((t : ℂ) - (yseq (ns₁ (ns₂ k)) : ℂ) * I) :=
      ae_all_iff.2 fun k ↦
        (cauchyE_lower_memLp hE.measurableSet hmem (hyseq_pos (ns₁ (ns₂ k)))).coeFn_toLp
    filter_upwards [hae₁, hae₂, hev₁, hev₂] with t ht₁ ht₂ hfe₁ hfe₂
    have hconj_lim := Complex.continuous_conj.continuousAt.tendsto.comp ht₂
    refine tendsto_nhds_unique (ht₁.comp hns₂.tendsto_atTop) (hconj_lim.congr fun k ↦ ?_)
    simp only [Function.comp_apply, hfe₁ k, hfe₂ k]
    rw [← hconj_cauchy]; congr 2; simp [map_add, map_mul, sub_eq_add_neg]
  have hstar := congrArg (starRingEnd ℂ) (hleft.trans hup)
  rw [Complex.conj_conj, ← integral_conj] at hstar
  rw [hstar]
  refine integral_congr_ae ?_
  filter_upwards [hLp_eq] with t ht
  rw [map_mul, Complex.conj_ofReal, ht, Complex.conj_conj]

private lemma lintegral_enorm_poissonConv_rpow_le {y p : ℝ} (hy : 0 < y) (hp : 1 < p)
    {v : ℝ → ℂ} (hv : MemLp v 2 (volume : Measure ℝ)) :
    ∫⁻ x : ℝ, ‖∫ t : ℝ, (poissonKernelUHP ((x : ℂ) + (y : ℂ) * I) t : ℂ) * v t‖ₑ ^ p ≤
      ∫⁻ t : ℝ, ‖v t‖ₑ ^ p := by
  have hp0 : 0 < p := by linarith
  set q : ℝ := p / (p - 1)
  have hhq : p.HolderConjugate q := Real.holderConjugate_iff.2 ⟨hp, by
    dsimp [q]; have hne : p - 1 ≠ 0 := sub_ne_zero.2 hp.ne'; field_simp; ring⟩
  have hq0 : 0 < q := hhq.symm.pos
  obtain ⟨P, hP_def⟩ : ∃ P : ℝ → ℝ → ℝ≥0∞, ∀ x t : ℝ,
      P x t = ENNReal.ofReal (poissonKernelUHP ((x : ℂ) + (y : ℂ) * I) t) :=
    ⟨_, fun _ _ ↦ rfl⟩
  have hP_meas : Measurable (fun z : ℝ × ℝ ↦ P z.1 z.2) := by
    simp_rw [hP_def]
    refine ENNReal.continuous_ofReal.measurable.comp ?_
    simp only [poissonKernelUHP_def, Complex.add_re, Complex.ofReal_re, Complex.mul_I_re,
      Complex.ofReal_im, neg_zero, add_zero, Complex.add_im, zero_add, Complex.mul_I_im]
    exact measurable_const.mul (measurable_const.div
      (((measurable_fst.sub measurable_snd).pow_const 2).add measurable_const))
  have hP_int_t : ∀ x : ℝ, ∫⁻ t : ℝ, P x t = 1 := fun x ↦ by
    simp_rw [hP_def]
    have hi := integrable_poissonKernelUHP (w := (x : ℂ) + (y : ℂ) * I) (by simp [hy])
    have hnn : 0 ≤ᵐ[volume] poissonKernelUHP ((x : ℂ) + (y : ℂ) * I) :=
      .of_forall (poissonKernelUHP_nonneg (by simp [hy]))
    rw [← ofReal_integral_eq_lintegral_ofReal hi hnn, integral_poissonKernelUHP (by simp [hy]),
      ENNReal.ofReal_one]
  have hP_sym : ∀ x t : ℝ, P x t = P t x := fun x t ↦ by
    simp_rw [hP_def]; rw [poissonKernelUHP_def, poissonKernelUHP_def]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_I_re, Complex.ofReal_im,
      Complex.add_im, zero_add, Complex.mul_I_im]
    congr 3; ring
  have hpt : ∀ x : ℝ, ‖∫ t : ℝ, (poissonKernelUHP ((x : ℂ) + (y : ℂ) * I) t : ℂ) * v t‖ₑ ^ p ≤
      ∫⁻ t : ℝ, P x t * ‖v t‖ₑ ^ p := fun x ↦ by
    have h1 : ‖∫ t : ℝ, (poissonKernelUHP ((x : ℂ) + (y : ℂ) * I) t : ℂ) * v t‖ₑ ≤
        ∫⁻ t : ℝ, P x t * ‖v t‖ₑ := by
      refine (eNorm_integral_le_lintegral_eNorm _).trans_eq (lintegral_congr fun t ↦ ?_)
      rw [eNorm_mul, ← ofReal_norm, Complex.norm_real,
        Real.norm_of_nonneg (poissonKernelUHP_nonneg (by simp [hy]) t), hP_def]
    have ha : AEMeasurable (fun t : ℝ ↦ P x t ^ (1 / p) * ‖v t‖ₑ) volume :=
      ((hP_meas.comp (measurable_const.prodMk measurable_id)).aemeasurable.pow_const _).mul
        hv.aestronglyMeasurable.eNorm
    have hb : AEMeasurable (fun t : ℝ ↦ P x t ^ (1 / q)) volume :=
      (hP_meas.comp (measurable_const.prodMk measurable_id)).aemeasurable.pow_const _
    have hcs := ENNReal.lintegral_mul_le_Lp_mul_Lq volume hhq ha hb
    have h2 : ∫⁻ t : ℝ, P x t * ‖v t‖ₑ ≤ (∫⁻ t : ℝ, P x t * ‖v t‖ₑ ^ p) ^ (1 / p) := by
      refine (lintegral_mono fun t ↦ ?_).trans (hcs.trans_eq ?_)
      · rw [Pi.mul_apply, mul_comm (P x t ^ (1 / p) * _), ← mul_assoc,
          ← ENNReal.rpow_add_of_nonneg (1 / q) (1 / p) (by positivity) (by positivity),
          add_comm, one_div, one_div, hhq.inv_add_inv_eq_one, ENNReal.rpow_one]
      · have hq_int : (∫⁻ t : ℝ, (P x t ^ (1 / q)) ^ q) ^ (1 / q) = 1 := by
          have heq : (fun t : ℝ ↦ (P x t ^ (1 / q)) ^ q) = fun t ↦ P x t := by
            funext t; rw [← ENNReal.rpow_mul, one_div_mul_cancel hq0.ne', ENNReal.rpow_one]
          rw [heq, hP_int_t x, ENNReal.one_rpow]
        rw [hq_int, mul_one]
        congr 1; refine lintegral_congr fun t ↦ ?_
        rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le, ← ENNReal.rpow_mul,
          one_div_mul_cancel hp0.ne', ENNReal.rpow_one]
    calc ‖∫ t : ℝ, (poissonKernelUHP ((x : ℂ) + (y : ℂ) * I) t : ℂ) * v t‖ₑ ^ p
        ≤ ((∫⁻ t : ℝ, P x t * ‖v t‖ₑ ^ p) ^ (1 / p)) ^ p :=
          ENNReal.rpow_le_rpow (h1.trans h2) hp0.le
      _ = ∫⁻ t : ℝ, P x t * ‖v t‖ₑ ^ p := by
          rw [← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne', ENNReal.rpow_one]
  calc ∫⁻ x : ℝ, ‖∫ t : ℝ, (poissonKernelUHP ((x : ℂ) + (y : ℂ) * I) t : ℂ) * v t‖ₑ ^ p
      ≤ ∫⁻ x : ℝ, ∫⁻ t : ℝ, P x t * ‖v t‖ₑ ^ p := lintegral_mono hpt
    _ = ∫⁻ t : ℝ, ∫⁻ x : ℝ, P x t * ‖v t‖ₑ ^ p :=
        lintegral_lintegral_swap (hP_meas.aemeasurable.mul
          (hv.aestronglyMeasurable.comp_snd.eNorm.pow_const p))
    _ = ∫⁻ t : ℝ, ‖v t‖ₑ ^ p := by
        refine lintegral_congr fun t ↦ ?_
        have hPx : Measurable (fun x : ℝ ↦ P x t) := by
          simp_rw [hP_sym _ t]
          exact hP_meas.comp (measurable_const.prodMk measurable_id)
        rw [lintegral_mul_const _ hPx]
        have h1 : ∫⁻ x : ℝ, P x t = 1 := by simp_rw [hP_sym _ t]; exact hP_int_t t
        rw [h1, one_mul]

private lemma tendsto_pow_cauchyE_L2 {E : Set ℝ} (hE : IsCompact E) {ψ : ℝ → ℂ} {B : ℝ}
    (hψ_sm : StronglyMeasurable ψ) (hψ_bd : ∀ t : ℝ, ‖ψ t‖ ≤ B)
    (hmem : MemLp (E.indicator ψ) 2 (volume : Measure ℝ))
    (j : ℕ) (hj : 1 ≤ j) (s : ℝ) (hs : s = 1 ∨ s = -1) :
    let fLp : Lp ℂ 2 (volume : Measure ℝ) :=
      ((s / 2 : ℝ) : ℂ) • hmem.toLp _ + (Complex.I / 2) • hilbertTransform1D (hmem.toLp _)
    Tendsto (fun y : ℝ ↦
      ∫⁻ x : ℝ, ‖cauchyE E ψ ((x : ℂ) + (s * y : ℂ) * I) ^ j - fLp x ^ j‖ₑ ^ (2 : ℝ))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  intro fLp
  have hcy_mem : ∀ {y : ℝ}, 0 < y →
      MemLp (fun x : ℝ ↦ cauchyE E ψ ((x : ℂ) + (s * y : ℂ) * I)) 2 volume := fun {y} hy ↦ by
    rcases hs with rfl | rfl
    · simpa using cauchyE_upper_memLp hE.measurableSet hmem hy
    · have harg : (fun x : ℝ ↦ cauchyE E ψ ((x : ℂ) + ((-1 : ℝ) * y : ℂ) * I)) =
          fun x : ℝ ↦ cauchyE E ψ ((x : ℂ) - (y : ℂ) * I) := by
        funext x; congr 1; push_cast; ring
      rw [harg]; exact cauchyE_lower_memLp hE.measurableSet hmem hy
  have hmem_p : ∀ (p : ℝ≥0∞), 1 < p → p ≠ ⊤ → MemLp (fLp : ℝ → ℂ) p volume := fun p hp hpt ↦ by
    have hψ_p : MemLp (hmem.toLp _ : ℝ → ℂ) p volume := by
      have h1 : MemLp (E.indicator ψ) p volume := by
        refine (memLp_indicator_iff_restrict hE.measurableSet.nullMeasurableSet).2 ?_
        have hfinE : IsFiniteMeasure (volume.restrict E) := ⟨by simpa using hE.measure_lt_top⟩
        exact MemLp.of_bound hψ_sm.aestronglyMeasurable B (.of_forall hψ_bd)
      exact h1.ae_eq hmem.coeFn_toLp.symm
    obtain ⟨C, hC⟩ := TauCeti.exists_eLpNorm_rieszTransform_le (E := ℝ) (F := ℂ) hp hpt
    have hR_p : MemLp (hilbertTransform1D (hmem.toLp _) : ℝ → ℂ) p volume := by
      have hle := hC (1 : ℝ) (hmem.toLp _)
      rw [← hilbertTransform1D_def] at hle
      exact lt_of_le_of_lt hle (ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.coe_lt_top
        ENNReal.coe_lt_top) hψ_p.eLpNorm_lt_top)
    exact ((hψ_p.const_smul _).add (hR_p.const_smul _)).ae_eq
      ((Lp.coeFn_add _ _).trans (Filter.EventuallyEq.add (Lp.coeFn_smul _ _)
        (Lp.coeFn_smul _ _))).symm
  have hpoi : ∀ (x : ℝ) {y : ℝ}, 0 < y →
      cauchyE E ψ ((x : ℂ) + (s * y : ℂ) * I) =
        ∫ t : ℝ, (poissonKernelUHP ((x : ℂ) + (y : ℂ) * I) t : ℂ) * fLp t := fun x y hy ↦ by
    rcases hs with rfl | rfl
    · simpa [fLp] using cauchyE_eq_poissonIntegral_upper hE hmem x hy
    · have h1 : (x : ℂ) + ((-1 : ℝ) * y : ℂ) * I = (x : ℂ) - (y : ℂ) * I := by push_cast; ring
      have h2 : fLp =
          -(1 / 2 : ℂ) • hmem.toLp _ + (Complex.I / 2) • hilbertTransform1D (hmem.toLp _) := by
        dsimp only [fLp]
        rw [show (((-1 : ℝ) / 2 : ℝ) : ℂ) = -(1 / 2 : ℂ) by push_cast; ring, neg_smul]
      rw [h1, h2]; exact cauchyE_eq_poissonIntegral_lower hE hmem x hy
  have hL2 : Tendsto (fun y : ℝ ↦
      ∫⁻ x : ℝ, ‖cauchyE E ψ ((x : ℂ) + (s * y : ℂ) * I) - fLp x‖ₑ ^ (2 : ℝ))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hbv : HasL2BoundaryValues E (cauchyE E ψ)
        (fun x ↦ ((1 / 2 : ℂ) • hmem.toLp _ + (Complex.I / 2) • hilbertTransform1D (hmem.toLp _) :
          Lp ℂ 2 (volume : Measure ℝ)) x)
        (fun x ↦ (-(1 / 2 : ℂ) • hmem.toLp _ + (Complex.I / 2) • hilbertTransform1D (hmem.toLp _) :
          Lp ℂ 2 (volume : Measure ℝ)) x) := by
      refine (hasL2BoundaryValues_def ..).2 ⟨0, ψ, hmem, fun z _ ↦ by simp, ?_, ?_⟩
      · filter_upwards [Lp.coeFn_add ((1 / 2 : ℂ) • hmem.toLp _)
            ((Complex.I / 2) • hilbertTransform1D (hmem.toLp _)),
          Lp.coeFn_smul (1 / 2 : ℂ) (hmem.toLp _),
          Lp.coeFn_smul (Complex.I / 2) (hilbertTransform1D (hmem.toLp _)), hmem.coeFn_toLp]
          with x h1 h2 h3 h4
        rw [h1, Pi.add_apply, h2, Pi.smul_apply, smul_eq_mul, h3, Pi.smul_apply, smul_eq_mul, h4,
          zero_add]
      · filter_upwards [Lp.coeFn_add (-(1 / 2 : ℂ) • hmem.toLp _)
            ((Complex.I / 2) • hilbertTransform1D (hmem.toLp _)),
          Lp.coeFn_smul (-(1 / 2 : ℂ)) (hmem.toLp _),
          Lp.coeFn_smul (Complex.I / 2) (hilbertTransform1D (hmem.toLp _)), hmem.coeFn_toLp]
          with x h1 h2 h3 h4
        rw [h1, Pi.add_apply, h2, Pi.smul_apply, smul_eq_mul, h3, Pi.smul_apply, smul_eq_mul, h4,
          neg_mul, zero_sub]
    have hlim : Tendsto (fun y : ℝ ↦
        ∫ x : ℝ, ‖cauchyE E ψ ((x : ℂ) + (s * y : ℂ) * I) - fLp x‖ ^ 2)
        (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      rcases hs with rfl | rfl
      · simpa [fLp] using tendsto_L2_upper_of_hasL2BoundaryValues hE hbv
      · have h := tendsto_L2_lower_of_hasL2BoundaryValues hE hbv
        have h2 : fLp =
            -(1 / 2 : ℂ) • hmem.toLp _ + (Complex.I / 2) • hilbertTransform1D (hmem.toLp _) := by
          dsimp only [fLp]
          rw [show (((-1 : ℝ) / 2 : ℝ) : ℂ) = -(1 / 2 : ℂ) by push_cast; ring, neg_smul]
        rw [h2]
        refine h.congr fun y ↦ integral_congr_ae (.of_forall fun x ↦ ?_)
        have harg : (x : ℂ) + ((-1 : ℝ) * y : ℂ) * I = (x : ℂ) - (y : ℂ) * I := by push_cast; ring
        rw [← harg]
    have hofReal := ENNReal.continuous_ofReal.continuousAt.tendsto.comp hlim
    rw [ENNReal.ofReal_zero] at hofReal
    refine hofReal.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with y (hy : 0 < y)
    have hint : Integrable (fun x : ℝ ↦ ‖cauchyE E ψ ((x : ℂ) + (s * y : ℂ) * I) - fLp x‖ ^ 2)
        volume := ((hcy_mem hy).sub (Lp.memLp fLp)).norm.integrable_sq
    dsimp only [Function.comp_apply]
    rw [ofReal_integral_eq_lintegral_ofReal hint (.of_forall fun _ ↦ sq_nonneg _)]
    refine lintegral_congr fun x ↦ ?_
    rw [← ofReal_norm, ENNReal.rpow_two, ENNReal.ofReal_pow (norm_nonneg _)]
  by_cases hj1 : j = 1
  · subst hj1; simpa using hL2
  have hj2 : 2 ≤ j := by omega
  set p : ℝ := 4 * (j : ℝ) - 2
  have hp1 : (1 : ℝ) < p := by
    have hjr : (2 : ℝ) ≤ j := by exact_mod_cast hj2
    dsimp [p]; linarith
  have hfp_lt : ∫⁻ x : ℝ, ‖fLp x‖ₑ ^ p < ⊤ := by
    have hm := hmem_p (ENNReal.ofReal p)
      (by rw [← ENNReal.ofReal_one]; exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 hp1)
      ENNReal.ofReal_ne_top
    have h := hm.eLpNorm_lt_top
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by positivity) ENNReal.ofReal_ne_top
      hm.aestronglyMeasurable, ENNReal.toReal_ofReal (by linarith)] at h
    exact (ENNReal.rpow_lt_top_iff_of_pos (by positivity : 0 < 1 / p)).1 h
  set M₀ : ℝ≥0∞ := ((8 : ℝ≥0∞) * ∫⁻ x : ℝ, ‖fLp x‖ₑ ^ p) ^ ((1 : ℝ) / 2)
  have hM₀_top : M₀ ≠ ⊤ :=
    (ENNReal.rpow_lt_top_of_nonneg (by positivity) (ENNReal.mul_ne_top (by norm_num) hfp_lt.ne)).ne
  set Cj : ℝ≥0∞ := ENNReal.ofReal ((j : ℝ) ^ 2 * 2) * M₀
  have hCj_top : Cj ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top hM₀_top
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (show Tendsto (fun y : ℝ ↦ Cj * (∫⁻ x : ℝ,
        ‖cauchyE E ψ ((x : ℂ) + (s * y : ℂ) * I) - fLp x‖ₑ ^ (2 : ℝ)) ^ ((1 : ℝ) / 2))
      (𝓝[>] (0 : ℝ)) (𝓝 0) by
      have h1 : Tendsto (fun y : ℝ ↦ (∫⁻ x : ℝ,
          ‖cauchyE E ψ ((x : ℂ) + (s * y : ℂ) * I) - fLp x‖ₑ ^ (2 : ℝ)) ^ ((1 : ℝ) / 2))
          (𝓝[>] (0 : ℝ)) (𝓝 0) := by
        simpa [Function.comp_def, ENNReal.zero_rpow_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] using
          (ENNReal.continuous_rpow_const (y := (1 : ℝ) / 2)).continuousAt.tendsto.comp hL2
      simpa using (ENNReal.Tendsto.const_mul h1 (Or.inr hCj_top)))
    (.of_forall fun _ ↦ zero_le) ?_
  filter_upwards [self_mem_nhdsWithin] with y (hy : 0 < y)
  have hcy_meas : AEMeasurable (fun x : ℝ ↦ ‖cauchyE E ψ ((x : ℂ) + (s * y : ℂ) * I)‖ₑ) volume :=
    (hcy_mem hy).aestronglyMeasurable.eNorm
  have hdiff_meas : AEMeasurable
      (fun x : ℝ ↦ ‖cauchyE E ψ ((x : ℂ) + (s * y : ℂ) * I) - fLp x‖ₑ) volume :=
    ((hcy_mem hy).sub (Lp.memLp fLp)).aestronglyMeasurable.eNorm
  have hcy_p : ∫⁻ x : ℝ, ‖cauchyE E ψ ((x : ℂ) + (s * y : ℂ) * I)‖ₑ ^ p ≤
      ∫⁻ x : ℝ, ‖fLp x‖ₑ ^ p := by
    simpa only [hpoi _ hy] using lintegral_enorm_poissonConv_rpow_le hy hp1 (Lp.memLp fLp)
  have hpt_alg : ∀ a b : ℂ, ‖a ^ j - b ^ j‖ₑ ^ (2 : ℝ) ≤
      ENNReal.ofReal ((j : ℝ) ^ 2 * 2) *
        (‖a - b‖ₑ * (‖a‖ₑ ^ (2 * (j : ℝ) - 1) + ‖b‖ₑ ^ (2 * (j : ℝ) - 1))) := fun a b ↦ by
    have hsub : ‖a ^ j - b ^ j‖ ≤ (j : ℝ) * (max ‖a‖ ‖b‖) ^ (j - 1) * ‖a - b‖ := by
      have htel : a ^ j - b ^ j = (a - b) * ∑ i ∈ Finset.range j, a ^ i * b ^ (j - 1 - i) := by
        have h := geom_sum₂_mul a b j; rw [mul_comm] at h; exact h.symm
      rw [htel, norm_mul]
      have hsum : ‖∑ i ∈ Finset.range j, a ^ i * b ^ (j - 1 - i)‖ ≤
          (j : ℝ) * (max ‖a‖ ‖b‖) ^ (j - 1) := by
        calc ‖∑ i ∈ Finset.range j, a ^ i * b ^ (j - 1 - i)‖
            ≤ ∑ i ∈ Finset.range j, ‖a ^ i * b ^ (j - 1 - i)‖ := norm_sum_le _ _
          _ ≤ ∑ _ ∈ Finset.range j, (max ‖a‖ ‖b‖) ^ (j - 1) := by
              refine Finset.sum_le_sum fun i hi ↦ ?_
              have hij : i ≤ j - 1 := by have := Finset.mem_range.1 hi; omega
              rw [norm_mul, norm_pow, norm_pow]
              calc ‖a‖ ^ i * ‖b‖ ^ (j - 1 - i)
                  ≤ (max ‖a‖ ‖b‖) ^ i * (max ‖a‖ ‖b‖) ^ (j - 1 - i) := by
                    gcongr <;> [exact le_max_left _ _; exact le_max_right _ _]
                _ = (max ‖a‖ ‖b‖) ^ (j - 1) := by rw [← pow_add, Nat.add_sub_cancel' hij]
          _ = (j : ℝ) * (max ‖a‖ ‖b‖) ^ (j - 1) := by simp
      nlinarith [norm_nonneg (a - b)]
    have hsub2 : ‖a ^ j - b ^ j‖ ^ 2 ≤
        (j : ℝ) ^ 2 * 2 * (‖a - b‖ * (‖a‖ ^ (2 * j - 1) + ‖b‖ ^ (2 * j - 1))) := by
      have hmax_le : ‖a - b‖ ≤ 2 * max ‖a‖ ‖b‖ := by
        linarith [norm_sub_le a b, le_max_left ‖a‖ ‖b‖, le_max_right ‖a‖ ‖b‖]
      have hmpow : (max ‖a‖ ‖b‖) ^ (2 * j - 1) ≤ ‖a‖ ^ (2 * j - 1) + ‖b‖ ^ (2 * j - 1) := by
        rcases le_total ‖a‖ ‖b‖ with h | h
        · rw [max_eq_right h]; exact le_add_of_nonneg_left (pow_nonneg (norm_nonneg _) _)
        · rw [max_eq_left h]; exact le_add_of_nonneg_right (pow_nonneg (norm_nonneg _) _)
      have hpow_eq : ((max ‖a‖ ‖b‖) ^ (j - 1)) ^ 2 * (max ‖a‖ ‖b‖) = (max ‖a‖ ‖b‖) ^ (2 * j - 1) :=
        by rw [← pow_mul, ← pow_succ]; congr 1; omega
      calc ‖a ^ j - b ^ j‖ ^ 2
          ≤ ((j : ℝ) * (max ‖a‖ ‖b‖) ^ (j - 1) * ‖a - b‖) ^ 2 := by gcongr
        _ = (j : ℝ) ^ 2 * (((max ‖a‖ ‖b‖) ^ (j - 1)) ^ 2 * ‖a - b‖) * ‖a - b‖ := by ring
        _ ≤ (j : ℝ) ^ 2 * (((max ‖a‖ ‖b‖) ^ (j - 1)) ^ 2 * (2 * max ‖a‖ ‖b‖)) * ‖a - b‖ := by gcongr
        _ = (j : ℝ) ^ 2 * 2 * (‖a - b‖ * (max ‖a‖ ‖b‖) ^ (2 * j - 1)) := by
            rw [show ((max ‖a‖ ‖b‖) ^ (j - 1)) ^ 2 * (2 * max ‖a‖ ‖b‖) =
              2 * (((max ‖a‖ ‖b‖) ^ (j - 1)) ^ 2 * max ‖a‖ ‖b‖) by ring, hpow_eq]; ring
        _ ≤ (j : ℝ) ^ 2 * 2 * (‖a - b‖ * (‖a‖ ^ (2 * j - 1) + ‖b‖ ^ (2 * j - 1))) := by gcongr
    have hof := ENNReal.ofReal_le_ofReal hsub2
    have hnat : (2 * (j : ℝ) - 1) = ((2 * j - 1 : ℕ) : ℝ) := by
      have hle : 1 ≤ 2 * j := by omega
      rw [Nat.cast_sub hle]; push_cast; rfl
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (norm_nonneg _),
      ENNReal.ofReal_add (pow_nonneg (norm_nonneg _) _) (pow_nonneg (norm_nonneg _) _),
      ofReal_norm, ENNReal.ofReal_pow (norm_nonneg _), ENNReal.ofReal_pow (norm_nonneg _),
      ofReal_norm, ofReal_norm, ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm] at hof
    simpa [ENNReal.rpow_two, hnat, ENNReal.rpow_natCast] using hof
  have hhc : (2 : ℝ).HolderConjugate 2 := Real.holderConjugate_iff.2 ⟨by norm_num, by norm_num⟩
  have hcs := ENNReal.lintegral_mul_le_Lp_mul_Lq volume hhc hdiff_meas
    ((hcy_meas.pow_const (2 * (j : ℝ) - 1)).add
      ((Lp.aestronglyMeasurable fLp).eNorm.pow_const (2 * (j : ℝ) - 1)))
  have hsum_pow : ∫⁻ x : ℝ, (‖cauchyE E ψ ((x : ℂ) + (s * y : ℂ) * I)‖ₑ ^ (2 * (j : ℝ) - 1) +
      ‖fLp x‖ₑ ^ (2 * (j : ℝ) - 1)) ^ (2 : ℝ) ≤ (8 : ℝ≥0∞) * ∫⁻ x : ℝ, ‖fLp x‖ₑ ^ p := by
    have hpt2 : ∀ u v : ℝ≥0∞, (u + v) ^ (2 : ℝ) ≤ 4 * (u ^ (2 : ℝ) + v ^ (2 : ℝ)) := fun u v ↦ by
      rw [ENNReal.rpow_two, ENNReal.rpow_two, ENNReal.rpow_two]
      rcases le_total u v with h | h
      · calc (u + v) ^ 2 ≤ (v + v) ^ 2 := by gcongr
          _ = 4 * v ^ 2 := by ring
          _ ≤ 4 * (u ^ 2 + v ^ 2) := by gcongr; exact le_add_of_nonneg_left zero_le
      · calc (u + v) ^ 2 ≤ (u + u) ^ 2 := by gcongr
          _ = 4 * u ^ 2 := by ring
          _ ≤ 4 * (u ^ 2 + v ^ 2) := by gcongr; exact le_add_of_nonneg_right zero_le
    have hexp : (2 * (j : ℝ) - 1) * 2 = p := by dsimp [p]; ring
    have hm_sum : AEMeasurable (fun x : ℝ ↦
        ‖cauchyE E ψ ((x : ℂ) + (s * y : ℂ) * I)‖ₑ ^ p + ‖fLp x‖ₑ ^ p) volume :=
      (hcy_meas.pow_const p).add ((Lp.aestronglyMeasurable fLp).eNorm.pow_const p)
    calc ∫⁻ x : ℝ, (‖cauchyE E ψ ((x : ℂ) + (s * y : ℂ) * I)‖ₑ ^ (2 * (j : ℝ) - 1) +
            ‖fLp x‖ₑ ^ (2 * (j : ℝ) - 1)) ^ (2 : ℝ)
        ≤ ∫⁻ x : ℝ, 4 * (‖cauchyE E ψ ((x : ℂ) + (s * y : ℂ) * I)‖ₑ ^ p + ‖fLp x‖ₑ ^ p) :=
          lintegral_mono fun x ↦ (hpt2 _ _).trans_eq (by
            rw [← ENNReal.rpow_mul, ← ENNReal.rpow_mul, hexp])
      _ = 4 * ((∫⁻ x : ℝ, ‖cauchyE E ψ ((x : ℂ) + (s * y : ℂ) * I)‖ₑ ^ p) +
            ∫⁻ x : ℝ, ‖fLp x‖ₑ ^ p) := by
          rw [lintegral_const_mul'' _ hm_sum, lintegral_add_left' (hcy_meas.pow_const p)]
      _ ≤ 4 * ((∫⁻ x : ℝ, ‖fLp x‖ₑ ^ p) + ∫⁻ x : ℝ, ‖fLp x‖ₑ ^ p) := by gcongr
      _ = 8 * ∫⁻ x : ℝ, ‖fLp x‖ₑ ^ p := by ring
  calc ∫⁻ x : ℝ, ‖cauchyE E ψ ((x : ℂ) + (s * y : ℂ) * I) ^ j - fLp x ^ j‖ₑ ^ (2 : ℝ)
      ≤ ∫⁻ x : ℝ, ENNReal.ofReal ((j : ℝ) ^ 2 * 2) *
          (‖cauchyE E ψ ((x : ℂ) + (s * y : ℂ) * I) - fLp x‖ₑ *
            (‖cauchyE E ψ ((x : ℂ) + (s * y : ℂ) * I)‖ₑ ^ (2 * (j : ℝ) - 1) +
              ‖fLp x‖ₑ ^ (2 * (j : ℝ) - 1))) := lintegral_mono fun x ↦ hpt_alg _ _
    _ = ENNReal.ofReal ((j : ℝ) ^ 2 * 2) *
          ∫⁻ x : ℝ, ‖cauchyE E ψ ((x : ℂ) + (s * y : ℂ) * I) - fLp x‖ₑ *
            (‖cauchyE E ψ ((x : ℂ) + (s * y : ℂ) * I)‖ₑ ^ (2 * (j : ℝ) - 1) +
              ‖fLp x‖ₑ ^ (2 * (j : ℝ) - 1)) :=
        lintegral_const_mul'' _ (hdiff_meas.mul ((hcy_meas.pow_const _).add
          ((Lp.aestronglyMeasurable fLp).eNorm.pow_const _)))
    _ ≤ ENNReal.ofReal ((j : ℝ) ^ 2 * 2) *
          ((∫⁻ x : ℝ, ‖cauchyE E ψ ((x : ℂ) + (s * y : ℂ) * I) - fLp x‖ₑ ^ (2 : ℝ)) ^
              ((1 : ℝ) / 2) * M₀) := by
        gcongr
        refine hcs.trans ?_
        dsimp only [M₀]; gcongr
        simpa only [Pi.add_apply] using hsum_pow
    _ = Cj * (∫⁻ x : ℝ, ‖cauchyE E ψ ((x : ℂ) + (s * y : ℂ) * I) - fLp x‖ₑ ^ (2 : ℝ)) ^
          ((1 : ℝ) / 2) := by dsimp [Cj]; ring

private lemma tendsto_L1_Icc_of_tendsto_lintegral_sq {A : ℝ}
    {F : ℝ → ℝ → ℂ} {F₀ : ℝ → ℂ} {l : Filter ℝ}
    (hmeas : ∀ᶠ y in l,
      AEMeasurable (fun x : ℝ ↦ ‖F y x - F₀ x‖ₑ) (volume.restrict (Set.Icc (-A) A)))
    (hlim : Tendsto (fun y : ℝ ↦ ∫⁻ x : ℝ, ‖F y x - F₀ x‖ₑ ^ (2 : ℝ)) l (𝓝 0)) :
    Tendsto (fun y : ℝ ↦ ∫ x in Set.Icc (-A) A, ‖F y x - F₀ x‖) l (𝓝 0) := by
  have hvol : volume (Set.Icc (-A) A) = ENNReal.ofReal (2 * A) := by
    rw [Real.volume_Icc]; congr 1; ring
  have hC_top : (ENNReal.ofReal (2 * A)) ^ ((1 : ℝ) / 2) ≠ ⊤ :=
    (ENNReal.rpow_lt_top_of_nonneg (by positivity) ENNReal.ofReal_ne_top).ne
  have hle_lim : Tendsto (fun y : ℝ ↦
      (ENNReal.ofReal (2 * A)) ^ ((1 : ℝ) / 2) *
        (∫⁻ x : ℝ, ‖F y x - F₀ x‖ₑ ^ (2 : ℝ)) ^ ((1 : ℝ) / 2)) l (𝓝 0) := by
    have h1 : Tendsto (fun y : ℝ ↦ (∫⁻ x : ℝ, ‖F y x - F₀ x‖ₑ ^ (2 : ℝ)) ^ ((1 : ℝ) / 2))
        l (𝓝 0) := by
      simpa [Function.comp_def, ENNReal.zero_rpow_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] using
        (ENNReal.continuous_rpow_const (y := (1 : ℝ) / 2)).continuousAt.tendsto.comp hlim
    simpa using ENNReal.Tendsto.const_mul h1 (Or.inr hC_top)
  have hli0 : Tendsto (fun y : ℝ ↦ ∫⁻ x in Set.Icc (-A) A, ‖F y x - F₀ x‖ₑ) l (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hle_lim
      (.of_forall fun _ ↦ zero_le) ?_
    filter_upwards [hmeas] with y hy
    have hhc : (2 : ℝ).HolderConjugate 2 := Real.holderConjugate_iff.2 ⟨by norm_num, by norm_num⟩
    have hcs := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.restrict (Set.Icc (-A) A)) hhc
      (aemeasurable_const (b := (1 : ℝ≥0∞))) hy
    have h1 : (∫⁻ _ in Set.Icc (-A) A, (1 : ℝ≥0∞) ^ (2 : ℝ)) ^ ((1 : ℝ) / 2) =
        (ENNReal.ofReal (2 * A)) ^ ((1 : ℝ) / 2) := by
      simp [hvol]
    have h2 : ∫⁻ x in Set.Icc (-A) A, ‖F y x - F₀ x‖ₑ ^ (2 : ℝ) ≤
        ∫⁻ x : ℝ, ‖F y x - F₀ x‖ₑ ^ (2 : ℝ) :=
      lintegral_mono' Measure.restrict_le_self le_rfl
    calc ∫⁻ x in Set.Icc (-A) A, ‖F y x - F₀ x‖ₑ
        = ∫⁻ x in Set.Icc (-A) A, 1 * ‖F y x - F₀ x‖ₑ := by simp
      _ ≤ (ENNReal.ofReal (2 * A)) ^ ((1 : ℝ) / 2) *
            (∫⁻ x in Set.Icc (-A) A, ‖F y x - F₀ x‖ₑ ^ (2 : ℝ)) ^ ((1 : ℝ) / 2) := by
          rw [h1] at hcs; exact hcs
      _ ≤ (ENNReal.ofReal (2 * A)) ^ ((1 : ℝ) / 2) *
            (∫⁻ x : ℝ, ‖F y x - F₀ x‖ₑ ^ (2 : ℝ)) ^ ((1 : ℝ) / 2) := by gcongr
  have hreal := (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp hli0
  rw [ENNReal.toReal_zero] at hreal
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hreal
    (.of_forall fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) ?_
  filter_upwards [hli0.eventually (gt_mem_nhds ENNReal.zero_lt_top), hmeas] with y hy_lt hy_m
  have hint : IntegrableOn (fun x : ℝ ↦ ‖F y x - F₀ x‖) (Set.Icc (-A) A) volume := by
    refine ⟨((ENNReal.measurable_toReal.comp_aemeasurable hy_m).congr
      (.of_forall fun x ↦ by simp [eNorm_eq_nnNorm])).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_eNorm]
    simpa only [eNorm_norm] using hy_lt
  rw [Function.comp_apply,
    show ∫⁻ x in Set.Icc (-A) A, ‖F y x - F₀ x‖ₑ =
      ENNReal.ofReal (∫ x in Set.Icc (-A) A, ‖F y x - F₀ x‖) by
    rw [ofReal_integral_eq_lintegral_ofReal hint (.of_forall fun _ ↦ norm_nonneg _)]
    exact lintegral_congr fun _ ↦ (ofReal_norm _).symm,
    ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ norm_nonneg _)]

private lemma le_of_pow_le_const_mul_pow {a M C : ℝ} (_ha : 0 ≤ a) (hM : 0 ≤ M) (_hC : 0 < C)
    (h : ∀ k : ℕ, 1 ≤ k → a ^ k ≤ C * M ^ k) : a ≤ M := by
  by_cases hM0 : M = 0
  · subst hM0; have h1 := h 1 le_rfl; simpa using h1
  have hMp : 0 < M := lt_of_le_of_ne hM (Ne.symm hM0)
  by_contra hlt; push Not at hlt
  have hr : 1 < a / M := (one_lt_div hMp).2 hlt
  obtain ⟨k, hk⟩ := ((tendsto_pow_atTop_atTop_of_one_lt hr).eventually_gt_atTop (max C 1)).exists
  have hk1 : 1 ≤ max k 1 := le_max_right _ _
  have h1 := h (max k 1) hk1
  have hdiv : (a / M) ^ (max k 1) ≤ C := by
    rw [div_pow, div_le_iff₀ (pow_pos hMp _)]; exact h1
  have hgrow : (a / M) ^ k ≤ (a / M) ^ (max k 1) := pow_le_pow_right₀ hr.le (le_max_left _ _)
  linarith [le_max_left C 1]

private lemma tendsto_finset_sum_zero {ι : Type*} {l : Filter ℝ} (s : Finset ι)
    {F : ι → ℝ → ℝ} (hF : ∀ i ∈ s, Tendsto (F i) l (𝓝 0)) :
    Tendsto (fun y : ℝ ↦ ∑ i ∈ s, F i y) l (𝓝 0) := by
  induction s using Finset.cons_induction with
  | empty => simpa using tendsto_const_nhds
  | cons a s ha ih =>
    simp_rw [Finset.sum_cons]
    have h1 := hF a (Finset.mem_cons_self a s)
    have h2 := ih fun i hi ↦ hF i (Finset.mem_cons_of_mem hi)
    simpa using h1.add h2

public section

/-- General $L^p$ $k$-th power Cauchy maximum principle: if $g(z) = c + \mathcal{C}_E \psi(z)$ with
bounded measurable density $\psi$ supported on compact $E$ ($|E| > 0$) has boundary traces
$g_\pm = c \pm \tfrac{1}{2} \psi + \tfrac{i}{2} R_1(\psi)$ bounded a.e. on $E$ by $M \ge 0$,
then $\|g(z)\| \le M$ for every $z \in \mathbb{C} \setminus E$. -/
theorem cauchyE_norm_le_of_ae_boundary_le {E : Set ℝ} (hE : IsCompact E)
    (hE_pos : 0 < volume E) {c : ℂ} {ψ : ℝ → ℂ} {B M : ℝ} (hM : 0 ≤ M)
    (hψ_sm : StronglyMeasurable ψ) (hψ_bd : ∀ t : ℝ, ‖ψ t‖ ≤ B)
    (hmem : MemLp (E.indicator ψ) 2 (volume : Measure ℝ))
    (hbd : ∀ᵐ x ∂(volume.restrict E),
      ‖c + (1 / 2 : ℂ) * E.indicator ψ x +
          (Complex.I / 2) * hilbertTransform1D (hmem.toLp _) x‖ ≤ M ∧
      ‖c - (1 / 2 : ℂ) * E.indicator ψ x +
          (Complex.I / 2) * hilbertTransform1D (hmem.toLp _) x‖ ≤ M) :
    ∀ z ∈ (Complex.ofReal '' E)ᶜ, ‖c + cauchyE E ψ z‖ ≤ M := by
  have hvolE_pos : 0 < volume.real E :=
    ENNReal.toReal_pos hE_pos.ne' hE.measure_lt_top.ne
  have hfinE : IsFiniteMeasure (volume.restrict E) := ⟨by simpa using hE.measure_lt_top⟩
  have hψ_int : IntegrableOn ψ E volume :=
    ((memLp_indicator_iff_restrict hE.measurableSet.nullMeasurableSet).1 hmem).integrable one_le_two
  obtain ⟨R, hR⟩ := hE.isBounded.subset_closedBall (0 : ℝ)
  set A : ℝ := max R 0 + 1
  have hA : 0 < A := by dsimp [A]; linarith [le_max_right R 0]
  have hEA : E ⊆ Set.Ioo (-A) A := fun t ht ↦ abs_lt.1 <| by
    have htR : |t| ≤ R := by simpa [Metric.mem_closedBall, dist_eq_norm] using hR ht
    dsimp [A]; linarith [le_max_left R 0]
  set f : ℂ → ℂ := cauchyE E ψ
  set g : ℂ → ℂ := fun z ↦ c + f z
  set fLp_p : Lp ℂ 2 (volume : Measure ℝ) :=
    ((1 / 2 : ℝ) : ℂ) • hmem.toLp _ + (Complex.I / 2) • hilbertTransform1D (hmem.toLp _)
  set fLp_m : Lp ℂ 2 (volume : Measure ℝ) :=
    (((-1 : ℝ) / 2 : ℝ) : ℂ) • hmem.toLp _ + (Complex.I / 2) • hilbertTransform1D (hmem.toLp _)
  set gp : ℝ → ℂ := fun x ↦ c + fLp_p x
  set gm : ℝ → ℂ := fun x ↦ c + fLp_m x
  have hgp_eq : ∀ᵐ x ∂(volume : Measure ℝ),
      gp x = c + (1 / 2 : ℂ) * E.indicator ψ x +
        (Complex.I / 2) * hilbertTransform1D (hmem.toLp _) x := by
    filter_upwards [Lp.coeFn_add (((1 / 2 : ℝ) : ℂ) • hmem.toLp _)
        ((Complex.I / 2) • hilbertTransform1D (hmem.toLp _)),
      Lp.coeFn_smul ((1 / 2 : ℝ) : ℂ) (hmem.toLp _),
      Lp.coeFn_smul (Complex.I / 2) (hilbertTransform1D (hmem.toLp _)), hmem.coeFn_toLp]
      with x h1 h2 h3 h4
    simp only [gp, fLp_p, h1, Pi.add_apply, h2, Pi.smul_apply, smul_eq_mul, h3, h4]
    push_cast; ring
  have hgm_eq : ∀ᵐ x ∂(volume : Measure ℝ),
      gm x = c - (1 / 2 : ℂ) * E.indicator ψ x +
        (Complex.I / 2) * hilbertTransform1D (hmem.toLp _) x := by
    filter_upwards [Lp.coeFn_add ((((-1 : ℝ) / 2 : ℝ) : ℂ) • hmem.toLp _)
        ((Complex.I / 2) • hilbertTransform1D (hmem.toLp _)),
      Lp.coeFn_smul (((-1 : ℝ) / 2 : ℝ) : ℂ) (hmem.toLp _),
      Lp.coeFn_smul (Complex.I / 2) (hilbertTransform1D (hmem.toLp _)), hmem.coeFn_toLp]
      with x h1 h2 h3 h4
    simp only [gm, fLp_m, h1, Pi.add_apply, h2, Pi.smul_apply, smul_eq_mul, h3, h4]
    push_cast; ring
  have hgp_gm_bd : ∀ᵐ x ∂(volume.restrict E), ‖gp x‖ ≤ M ∧ ‖gm x‖ ≤ M := by
    filter_upwards [hbd, hgp_eq.filter_mono (MeasureTheory.ae_mono Measure.restrict_le_self),
      hgm_eq.filter_mono (MeasureTheory.ae_mono Measure.restrict_le_self)] with x hx hp hm
    rw [hp, hm]; exact hx
  have hgp_gm_compl : ∀ᵐ x ∂(volume.restrict (Set.Icc (-A) A \ E)), gp x = gm x := by
    refine (ae_restrict_iff' (measurableSet_Icc.diff hE.measurableSet)).2 ?_
    filter_upwards [hgp_eq, hgm_eq] with x hp hm hx
    rw [hp, hm, Set.indicator_of_notMem hx.2]; ring
  have hf_diff : DifferentiableOn ℂ f (Complex.ofReal '' E)ᶜ := differentiableOn_cauchyE hE hψ_int
  have hf_0 : Tendsto f (cocompact ℂ) (𝓝 0) := tendsto_cauchyE_cocompact hE hψ_int
  have hg_diff : DifferentiableOn ℂ g (Complex.ofReal '' E)ᶜ :=
    (differentiableOn_const c).add hf_diff
  have hg_c : Tendsto g (cocompact ℂ) (𝓝 c) := by simpa [g] using tendsto_const_nhds.add hf_0
  have hAE_bh : IsBoundedHolomorphicOn (Complex.ofReal '' E)ᶜ (ahlforsFn E) :=
    isBoundedHolomorphicOn_ahlforsFn hE
  obtain ⟨Ap, Am, hAp_sm, hAm_sm, hAE_bv, hA_bd⟩ :=
    exists_Hinfty_boundary_values hE zero_le_one hAE_bh fun z _ ↦ norm_ahlforsFn_le_one hE z
  have hA_compl : ∀ᵐ x ∂(volume.restrict (Set.Icc (-A) A \ E)), Ap x = Am x :=
    (hasL2BoundaryValues_ae_eq_compl hE hAE_bv).filter_mono
      (MeasureTheory.ae_mono (Measure.restrict_mono (s := Set.Icc (-A) A \ E) (s' := Eᶜ)
        (fun _ hx ↦ hx.2) le_rfl))
  let y₀ : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
  have hy₀_pos : ∀ n, 0 < y₀ n := fun _ ↦ by positivity
  have hy₀_lim : Tendsto y₀ atTop (𝓝[>] (0 : ℝ)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      tendsto_one_div_add_atTop_nhds_zero_nat (.of_forall hy₀_pos)
  obtain ⟨ns, hns, hAp_seq, hAm_seq⟩ :=
    exists_seq_ae_tendsto_of_hasL2BoundaryValues hE hAE_bv hy₀_pos hy₀_lim
  set ε : ℕ → ℝ := fun n ↦ y₀ (ns n)
  have hε_pos : ∀ n, 0 < ε n := fun n ↦ hy₀_pos (ns n)
  have hε_lim_nhdsW : Tendsto ε atTop (𝓝[>] (0 : ℝ)) := hy₀_lim.comp hns.tendsto_atTop
  have hε_lim : Tendsto ε atTop (𝓝 0) := hε_lim_nhdsW.mono_right nhdsWithin_le_nhds
  have hG1_L1 : ∀ (k : ℕ), 1 ≤ k → ∀ (s : ℝ) (hs : s = 1 ∨ s = -1),
      let fLp_s : Lp ℂ 2 (volume : Measure ℝ) :=
        ((s / 2 : ℝ) : ℂ) • hmem.toLp _ + (Complex.I / 2) • hilbertTransform1D (hmem.toLp _)
      IntegrableOn (fun x : ℝ ↦ (c + fLp_s x) ^ k - c ^ k) (Set.Icc (-A) A) volume ∧
      Tendsto (fun y : ℝ ↦ ∫ x in Set.Icc (-A) A,
        ‖g ((x : ℂ) + (s * y : ℂ) * I) ^ k - c ^ k - ((c + fLp_s x) ^ k - c ^ k)‖)
        (𝓝[>] (0 : ℝ)) (𝓝 0) := fun k hk s hs ↦ by
    intro fLp_s
    have hbinom : ∀ w : ℂ, (c + w) ^ k - c ^ k =
        ∑ j ∈ Finset.Ico 1 (k + 1), (k.choose j : ℂ) * c ^ (k - j) * w ^ j := fun w ↦ by
      rw [add_comm c w, add_pow, Finset.sum_range_eq_add_Ico _ (by omega : 0 < k + 1)]
      simp [mul_comm, mul_assoc]
    have hmem_j : ∀ j ∈ Finset.Ico 1 (k + 1),
        IntegrableOn (fun x : ℝ ↦ fLp_s x ^ j) (Set.Icc (-A) A) volume := fun j hj ↦ by
      have hj1 : 1 ≤ j := (Finset.mem_Ico.1 hj).1
      have hfinA : IsFiniteMeasure (volume.restrict (Set.Icc (-A) A)) := ⟨by
        rw [Measure.restrict_apply_univ, Real.volume_Icc]; exact ENNReal.ofReal_lt_top⟩
      have hfj_p : MemLp (fLp_s : ℝ → ℂ) (ENNReal.ofReal (2 * (j : ℝ))) volume := by
        have h2j_pos : (0 : ℝ) < 2 * (j : ℝ) := by positivity
        have hp1 : (1 : ℝ≥0∞) < ENNReal.ofReal (2 * (j : ℝ)) := by
          rw [← ENNReal.ofReal_one]
          refine (ENNReal.ofReal_lt_ofReal_iff h2j_pos).2 ?_
          have hjr : (1 : ℝ) ≤ j := by exact_mod_cast hj1
          linarith
        have hψ_p : MemLp (hmem.toLp _ : ℝ → ℂ) (ENNReal.ofReal (2 * (j : ℝ))) volume := by
          have h1 : MemLp (E.indicator ψ) (ENNReal.ofReal (2 * (j : ℝ))) volume :=
            (memLp_indicator_iff_restrict hE.measurableSet.nullMeasurableSet).2
              (MemLp.of_bound hψ_sm.aestronglyMeasurable B (.of_forall hψ_bd))
          exact h1.ae_eq hmem.coeFn_toLp.symm
        obtain ⟨C, hC⟩ := TauCeti.exists_eLpNorm_rieszTransform_le (E := ℝ) (F := ℂ) hp1
          ENNReal.ofReal_ne_top
        have hR_p :
            MemLp (hilbertTransform1D (hmem.toLp _) : ℝ → ℂ) (ENNReal.ofReal (2 * (j : ℝ)))
              volume :=
          lt_of_le_of_lt (by simpa [← hilbertTransform1D_def] using hC 1 (hmem.toLp _))
            (ENNReal.mul_lt_top ENNReal.coe_lt_top hψ_p.eLpNorm_lt_top)
        exact ((hψ_p.const_smul _).add (hR_p.const_smul _)).ae_eq
          ((Lp.coeFn_add _ _).trans (Filter.EventuallyEq.add (Lp.coeFn_smul _ _)
            (Lp.coeFn_smul _ _))).symm
      have h2j : Integrable (fun x : ℝ ↦ ‖fLp_s x‖ ^ (2 * j)) volume := by
        have h := hfj_p.integrable_norm_rpow (by positivity) ENNReal.ofReal_ne_top
        rw [ENNReal.toReal_ofReal (by positivity)] at h
        exact h.congr (.of_forall fun x ↦ by
          dsimp only
          rw [show (2 * (j : ℝ)) = ((2 * j : ℕ) : ℝ) by push_cast; rfl, Real.rpow_natCast])
      have hmem2 : MemLp (fun x : ℝ ↦ fLp_s x ^ j) 2 volume := by
        refine (memLp_two_iff_integrable_sq_norm
          ((Lp.aestronglyMeasurable fLp_s).pow j)).2 ?_
        exact h2j.congr (.of_forall fun x ↦ by
          dsimp only; rw [Pi.pow_apply, norm_pow, ← pow_mul, mul_comm])
      exact (hmem2.restrict _).integrable one_le_two
    have hint_k : IntegrableOn (fun x : ℝ ↦ (c + fLp_s x) ^ k - c ^ k) (Set.Icc (-A) A) volume := by
      simp_rw [hbinom]
      exact integrable_finsetSum _ fun j hj ↦ (hmem_j j hj).const_mul _
    refine ⟨hint_k, ?_⟩
    have hterm_lim : ∀ j ∈ Finset.Ico 1 (k + 1),
        Tendsto (fun y : ℝ ↦ ‖(k.choose j : ℂ) * c ^ (k - j)‖ *
          ∫ x in Set.Icc (-A) A, ‖f ((x : ℂ) + (s * y : ℂ) * I) ^ j - fLp_s x ^ j‖)
          (𝓝[>] (0 : ℝ)) (𝓝 0) := fun j hj ↦ by
      have hj1 : 1 ≤ j := (Finset.mem_Ico.1 hj).1
      have hL2j := tendsto_pow_cauchyE_L2 hE hψ_sm hψ_bd hmem j hj1 s hs
      have hL1j := tendsto_L1_Icc_of_tendsto_lintegral_sq (A := A) (by
        filter_upwards [self_mem_nhdsWithin] with y (hy : 0 < y)
        have hcont_f : ContinuousOn (fun x : ℝ ↦ f ((x : ℂ) + (s * y : ℂ) * I))
            (Set.Icc (-A) A) :=
          hf_diff.continuousOn.comp (Complex.continuous_ofReal.add continuous_const).continuousOn
            fun _ _ ↦ mem_compl_ofReal_of_im_ne_zero (by
              rcases hs with rfl | rfl <;> simp [hy.ne'])
        exact ((hcont_f.aestronglyMeasurable measurableSet_Icc).pow j |>.sub
          ((Lp.aestronglyMeasurable fLp_s).restrict.pow j)).eNorm) hL2j
      have hmul := hL1j.const_mul ‖(k.choose j : ℂ) * c ^ (k - j)‖
      rwa [mul_zero] at hmul
    have hsum_lim : Tendsto (fun y : ℝ ↦ ∑ j ∈ Finset.Ico 1 (k + 1),
        ‖(k.choose j : ℂ) * c ^ (k - j)‖ *
          ∫ x in Set.Icc (-A) A, ‖f ((x : ℂ) + (s * y : ℂ) * I) ^ j - fLp_s x ^ j‖)
        (𝓝[>] (0 : ℝ)) (𝓝 0) := tendsto_finset_sum_zero _ hterm_lim
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum_lim
      (.of_forall fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) ?_
    filter_upwards [self_mem_nhdsWithin] with y (hy : 0 < y)
    have hcont_f : ContinuousOn (fun x : ℝ ↦ f ((x : ℂ) + (s * y : ℂ) * I)) (Set.Icc (-A) A) :=
      hf_diff.continuousOn.comp (Complex.continuous_ofReal.add continuous_const).continuousOn
        fun _ _ ↦ mem_compl_ofReal_of_im_ne_zero (by rcases hs with rfl | rfl <;> simp [hy.ne'])
    have hint_lhs : IntegrableOn (fun x : ℝ ↦
        ‖g ((x : ℂ) + (s * y : ℂ) * I) ^ k - c ^ k - ((c + fLp_s x) ^ k - c ^ k)‖)
        (Set.Icc (-A) A) volume :=
      ((((continuousOn_const.add hcont_f).pow k).sub continuousOn_const).integrableOn_Icc.sub
        hint_k).norm
    have hint_rhs_j : ∀ j ∈ Finset.Ico 1 (k + 1),
        IntegrableOn (fun x : ℝ ↦ ‖(k.choose j : ℂ) * c ^ (k - j)‖ *
          ‖f ((x : ℂ) + (s * y : ℂ) * I) ^ j - fLp_s x ^ j‖) (Set.Icc (-A) A) volume := fun j hj ↦
      (((hcont_f.pow j).integrableOn_Icc.sub (hmem_j j hj)).norm).const_mul _
    calc ∫ x in Set.Icc (-A) A,
          ‖g ((x : ℂ) + (s * y : ℂ) * I) ^ k - c ^ k - ((c + fLp_s x) ^ k - c ^ k)‖
        ≤ ∫ x in Set.Icc (-A) A, ∑ j ∈ Finset.Ico 1 (k + 1),
            ‖(k.choose j : ℂ) * c ^ (k - j)‖ *
              ‖f ((x : ℂ) + (s * y : ℂ) * I) ^ j - fLp_s x ^ j‖ := by
          refine integral_mono_ae hint_lhs (integrable_finsetSum _ hint_rhs_j)
            (.of_forall fun x ↦ ?_)
          dsimp only [g]; rw [hbinom, hbinom, ← Finset.sum_sub_distrib]
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
          rw [← mul_sub, norm_mul]
      _ = ∑ j ∈ Finset.Ico 1 (k + 1), ‖(k.choose j : ℂ) * c ^ (k - j)‖ *
            ∫ x in Set.Icc (-A) A, ‖f ((x : ℂ) + (s * y : ℂ) * I) ^ j - fLp_s x ^ j‖ := by
          rw [integral_finsetSum _ hint_rhs_j]
          exact Finset.sum_congr rfl fun j _ ↦ integral_const_mul _ _
  have hrep1 : ∀ (k : ℕ), 1 ≤ k → ∀ z ∈ (Complex.ofReal '' E)ᶜ,
      g z ^ k - c ^ k = cauchyE E (fun x ↦ gp x ^ k - gm x ^ k) z := fun k hk ↦ by
    obtain ⟨hGp_int, hLp⟩ := hG1_L1 k hk 1 (Or.inl rfl)
    obtain ⟨hGm_int, hLm⟩ := hG1_L1 k hk (-1) (Or.inr rfl)
    have hG1_rep := eq_cauchyE_of_tendsto_L1_seq hE hA hEA
      (G := fun z ↦ g z ^ k - c ^ k) (Gp := fun x ↦ gp x ^ k - c ^ k)
      (Gm := fun x ↦ gm x ^ k - c ^ k)
      ((hg_diff.pow k).sub (differentiableOn_const _))
      (by simpa using (hg_c.pow k).sub_const (c ^ k))
      hGp_int hGm_int
      (hgp_gm_compl.mono fun x hx ↦ by rw [hx])
      hε_pos hε_lim
      (by
        refine (hLp.comp hε_lim_nhdsW).congr fun n ↦ integral_congr_ae (.of_forall fun x ↦ ?_)
        dsimp only [Function.comp_apply, gp, fLp_p]
        rw [Complex.ofReal_one, one_mul])
      (by
        refine (hLm.comp hε_lim_nhdsW).congr fun n ↦ integral_congr_ae (.of_forall fun x ↦ ?_)
        have harg : (x : ℂ) + ((-1 : ℝ) * ε n : ℂ) * I = (x : ℂ) - (ε n : ℂ) * I := by
          push_cast; ring
        rw [harg])
    intro z hz
    rw [hG1_rep z hz, cauchyE_def, cauchyE_def]
    congr 1; exact integral_congr_ae (.of_forall fun x ↦ by ring)
  have hrep2 : ∀ (k : ℕ), 1 ≤ k → ∀ z ∈ (Complex.ofReal '' E)ᶜ,
      g z ^ k * ahlforsFn E z =
        cauchyE E (fun x ↦ gp x ^ k * Ap x - gm x ^ k * Am x) z := fun k hk ↦ by
    obtain ⟨hGp_int, hLp⟩ := hG1_L1 k hk 1 (Or.inl rfl)
    obtain ⟨hGm_int, hLm⟩ := hG1_L1 k hk (-1) (Or.inr rfl)
    have hfinA : IsFiniteMeasure (volume.restrict (Set.Icc (-A) A)) := ⟨by
      rw [Measure.restrict_apply_univ, Real.volume_Icc]; exact ENNReal.ofReal_lt_top⟩
    have hgp_k_int : IntegrableOn (fun x : ℝ ↦ gp x ^ k) (Set.Icc (-A) A) volume := by
      have h := hGp_int.add (integrableOn_const (by
          rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top) :
        IntegrableOn (fun _ : ℝ ↦ c ^ k) (Set.Icc (-A) A) volume)
      exact h.congr (.of_forall fun x ↦ by dsimp only [Pi.add_apply]; ring)
    have hgm_k_int : IntegrableOn (fun x : ℝ ↦ gm x ^ k) (Set.Icc (-A) A) volume := by
      have h := hGm_int.add (integrableOn_const (by
          rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top) :
        IntegrableOn (fun _ : ℝ ↦ c ^ k) (Set.Icc (-A) A) volume)
      exact h.congr (.of_forall fun x ↦ by dsimp only [Pi.add_apply]; ring)
    have hG2p_int : IntegrableOn (fun x : ℝ ↦ gp x ^ k * Ap x) (Set.Icc (-A) A) volume :=
      hgp_k_int.norm.mono' (hgp_k_int.aestronglyMeasurable.mul hAp_sm.aestronglyMeasurable)
        (.of_forall fun x ↦ by rw [norm_mul]; nlinarith [norm_nonneg (gp x ^ k), (hA_bd x).1])
    have hG2m_int : IntegrableOn (fun x : ℝ ↦ gm x ^ k * Am x) (Set.Icc (-A) A) volume :=
      hgm_k_int.norm.mono' (hgm_k_int.aestronglyMeasurable.mul hAm_sm.aestronglyMeasurable)
        (.of_forall fun x ↦ by rw [norm_mul]; nlinarith [norm_nonneg (gm x ^ k), (hA_bd x).2])
    have hL1_prod : ∀ (s : ℝ) (hs : s = 1 ∨ s = -1) (gs As : ℝ → ℂ),
        IntegrableOn (fun x : ℝ ↦ gs x ^ k) (Set.Icc (-A) A) volume →
        StronglyMeasurable As → (∀ x, ‖As x‖ ≤ 1) →
        (∀ᵐ x : ℝ ∂(volume : Measure ℝ),
          Tendsto (fun n ↦ ahlforsFn E ((x : ℂ) + (s * ε n : ℂ) * I)) atTop (𝓝 (As x))) →
        Tendsto (fun n ↦ ∫ x in Set.Icc (-A) A,
          ‖g ((x : ℂ) + (s * ε n : ℂ) * I) ^ k - gs x ^ k‖) atTop (𝓝 0) →
        Tendsto (fun n ↦ ∫ x in Set.Icc (-A) A,
          ‖g ((x : ℂ) + (s * ε n : ℂ) * I) ^ k * ahlforsFn E ((x : ℂ) + (s * ε n : ℂ) * I) -
            gs x ^ k * As x‖) atTop (𝓝 0) := fun s hs gs As hgs_int hAs_sm hAs_bd hAs_lim hgs_lim ↦
      by
      have hdom_lim : Tendsto (fun n ↦ ∫ x in Set.Icc (-A) A,
          ‖gs x ^ k‖ * ‖ahlforsFn E ((x : ℂ) + (s * ε n : ℂ) * I) - As x‖) atTop (𝓝 0) := by
        have h := MeasureTheory.tendsto_integral_of_dominated_convergence
          (μ := volume.restrict (Set.Icc (-A) A))
          (fun x ↦ 2 * ‖gs x ^ k‖)
          (fun n ↦ by
            have hcA : ContinuousOn (fun x : ℝ ↦ ahlforsFn E ((x : ℂ) + (s * ε n : ℂ) * I))
                (Set.Icc (-A) A) :=
              (differentiableOn_ahlforsFn hE).continuousOn.comp
                (Complex.continuous_ofReal.add continuous_const).continuousOn
                fun _ _ ↦ mem_compl_ofReal_of_im_ne_zero (by
                  rcases hs with rfl | rfl <;> simp [(hε_pos n).ne'])
            exact hgs_int.norm.aestronglyMeasurable.mul
              ((hcA.aestronglyMeasurable measurableSet_Icc).sub hAs_sm.aestronglyMeasurable).norm)
          (hgs_int.norm.const_mul 2)
          (fun n ↦ .of_forall fun x ↦ by
            dsimp only [Pi.mul_apply, Pi.sub_apply]
            rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
            have hA1 := norm_ahlforsFn_le_one hE ((x : ℂ) + (s * ε n : ℂ) * I)
            have h2 : ‖ahlforsFn E ((x : ℂ) + (s * ε n : ℂ) * I) - As x‖ ≤ 2 :=
              (norm_sub_le _ _).trans (by linarith [hA1, hAs_bd x])
            nlinarith [norm_nonneg (gs x ^ k)])
          (by
            filter_upwards [hAs_lim.filter_mono (MeasureTheory.ae_mono Measure.restrict_le_self)]
              with x hx
            simpa using tendsto_const_nhds.mul (hx.sub_const (As x)).norm)
        simpa using h
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
        (by have h := hgs_lim.add hdom_lim; rwa [add_zero] at h)
        (.of_forall fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) (.of_forall fun n ↦ ?_)
      have hcg : ContinuousOn (fun x : ℝ ↦ g ((x : ℂ) + (s * ε n : ℂ) * I) ^ k) (Set.Icc (-A) A) :=
        (hg_diff.pow k).continuousOn.comp
          (Complex.continuous_ofReal.add continuous_const).continuousOn
          fun _ _ ↦ mem_compl_ofReal_of_im_ne_zero (by
            rcases hs with rfl | rfl <;> simp [(hε_pos n).ne'])
      have hcA : ContinuousOn (fun x : ℝ ↦ ahlforsFn E ((x : ℂ) + (s * ε n : ℂ) * I))
          (Set.Icc (-A) A) :=
        (differentiableOn_ahlforsFn hE).continuousOn.comp
          (Complex.continuous_ofReal.add continuous_const).continuousOn
          fun _ _ ↦ mem_compl_ofReal_of_im_ne_zero (by
            rcases hs with rfl | rfl <;> simp [(hε_pos n).ne'])
      have hi1 : IntegrableOn (fun x : ℝ ↦ ‖g ((x : ℂ) + (s * ε n : ℂ) * I) ^ k - gs x ^ k‖)
          (Set.Icc (-A) A) volume := (hcg.integrableOn_Icc.sub hgs_int).norm
      have hi2 : IntegrableOn (fun x : ℝ ↦
          ‖gs x ^ k‖ * ‖ahlforsFn E ((x : ℂ) + (s * ε n : ℂ) * I) - As x‖)
          (Set.Icc (-A) A) volume :=
        (hgs_int.norm.const_mul 2).mono'
          (hgs_int.norm.aestronglyMeasurable.mul
            ((hcA.aestronglyMeasurable measurableSet_Icc).sub hAs_sm.aestronglyMeasurable).norm)
          (.of_forall fun x ↦ by
            rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
            have hA1 := norm_ahlforsFn_le_one hE ((x : ℂ) + (s * ε n : ℂ) * I)
            have h2 : ‖ahlforsFn E ((x : ℂ) + (s * ε n : ℂ) * I) - As x‖ ≤ 2 :=
              (norm_sub_le _ _).trans (by linarith [hA1, hAs_bd x])
            nlinarith [norm_nonneg (gs x ^ k)])
      have hi_gsAs : IntegrableOn (fun x : ℝ ↦ gs x ^ k * As x) (Set.Icc (-A) A) volume :=
        hgs_int.norm.mono' (hgs_int.aestronglyMeasurable.mul hAs_sm.aestronglyMeasurable)
          (.of_forall fun x ↦ by
            rw [norm_mul]; nlinarith [norm_nonneg (gs x ^ k), hAs_bd x])
      have hi_lhs : IntegrableOn (fun x : ℝ ↦
          ‖g ((x : ℂ) + (s * ε n : ℂ) * I) ^ k * ahlforsFn E ((x : ℂ) + (s * ε n : ℂ) * I) -
            gs x ^ k * As x‖) (Set.Icc (-A) A) volume :=
        ((hcg.mul hcA).integrableOn_Icc.sub hi_gsAs).norm
      rw [← integral_add hi1 hi2]
      refine integral_mono_ae hi_lhs (hi1.add hi2) (.of_forall fun x ↦ ?_)
      dsimp only [Pi.add_apply]
      have htri : g ((x : ℂ) + (s * ε n : ℂ) * I) ^ k * ahlforsFn E ((x : ℂ) + (s * ε n : ℂ) * I) -
          gs x ^ k * As x =
          (g ((x : ℂ) + (s * ε n : ℂ) * I) ^ k - gs x ^ k) *
            ahlforsFn E ((x : ℂ) + (s * ε n : ℂ) * I) +
          gs x ^ k * (ahlforsFn E ((x : ℂ) + (s * ε n : ℂ) * I) - As x) := by ring
      rw [htri]
      refine (norm_add_le _ _).trans (add_le_add ?_ (by rw [norm_mul]))
      rw [norm_mul]
      nlinarith [norm_nonneg (g ((x : ℂ) + (s * ε n : ℂ) * I) ^ k - gs x ^ k),
        norm_ahlforsFn_le_one hE ((x : ℂ) + (s * ε n : ℂ) * I)]
    have hAE_0 : Tendsto (ahlforsFn E) (cocompact ℂ) (𝓝 0) := by
      have h := tendsto_mul_ahlforsFn_cocompact hE
      have hinv : Tendsto (fun z : ℂ ↦ z⁻¹) (cocompact ℂ) (𝓝 0) := by
        rw [← Metric.cobounded_eq_cocompact]; exact tendsto_inv₀_cobounded
      have hmul := hinv.mul h
      rw [zero_mul] at hmul
      refine hmul.congr' ?_
      filter_upwards [(isCompact_singleton : IsCompact ({(0 : ℂ)} : Set ℂ)).compl_mem_cocompact]
        with z hz
      rw [← mul_assoc, inv_mul_cancel₀ hz, one_mul]
    exact eq_cauchyE_of_tendsto_L1_seq hE hA hEA
      (G := fun z ↦ g z ^ k * ahlforsFn E z)
      (Gp := fun x ↦ gp x ^ k * Ap x) (Gm := fun x ↦ gm x ^ k * Am x)
      ((hg_diff.pow k).mul (differentiableOn_ahlforsFn hE))
      (by simpa using (hg_c.pow k).mul hAE_0)
      hG2p_int hG2m_int
      (by filter_upwards [hgp_gm_compl, hA_compl] with x h1 h2; rw [h1, h2])
      hε_pos hε_lim
      (by
        simpa using hL1_prod 1 (Or.inl rfl) gp Ap hgp_k_int hAp_sm (fun x ↦ (hA_bd x).1)
          (by simpa [ε] using hAp_seq) (by
            refine (hLp.comp hε_lim_nhdsW).congr fun n ↦ integral_congr_ae (.of_forall fun x ↦ ?_)
            congr 1; ring))
      (by
        have h := hL1_prod (-1) (Or.inr rfl) gm Am hgm_k_int hAm_sm (fun x ↦ (hA_bd x).2)
          (by
            filter_upwards [hAm_seq] with x hx
            refine hx.congr fun n ↦ ?_
            congr 1; dsimp [ε]; push_cast; ring)
          (by
            refine (hLm.comp hε_lim_nhdsW).congr fun n ↦ integral_congr_ae (.of_forall fun x ↦ ?_)
            congr 1; ring)
        refine h.congr fun n ↦ integral_congr_ae (.of_forall fun x ↦ ?_)
        have harg : (x : ℂ) + ((-1 : ℝ) * ε n : ℂ) * I = (x : ℂ) - (ε n : ℂ) * I := by
          push_cast; ring
        rw [harg])
  have hc_le : ‖c‖ ≤ M := by
    refine le_of_pow_le_const_mul_pow (norm_nonneg c) hM (by positivity : 0 < 4 / Real.pi)
      fun k hk ↦ ?_
    have hint_diff : IntegrableOn (fun x : ℝ ↦ gp x ^ k * Ap x - gm x ^ k * Am x) E volume := by
      refine (integrableOn_const hE.measure_lt_top.ne :
          IntegrableOn (fun _ : ℝ ↦ 2 * M ^ k) E volume).mono'
        ((((Lp.aestronglyMeasurable fLp_p).const_add c).pow k |>.mul
          hAp_sm.aestronglyMeasurable).sub
          (((Lp.aestronglyMeasurable fLp_m).const_add c).pow k |>.mul
            hAm_sm.aestronglyMeasurable)).restrict ?_
      filter_upwards [hgp_gm_bd] with x hx
      refine (norm_sub_le _ _).trans ?_
      rw [norm_mul, norm_mul, norm_pow, norm_pow]
      have hp1 : ‖gp x‖ ^ k * ‖Ap x‖ ≤ M ^ k := by
        calc ‖gp x‖ ^ k * ‖Ap x‖ ≤ M ^ k * 1 :=
              mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hx.1 k) (hA_bd x).1
                (norm_nonneg _) (pow_nonneg hM k)
          _ = M ^ k := mul_one _
      have hm1 : ‖gm x‖ ^ k * ‖Am x‖ ≤ M ^ k := by
        calc ‖gm x‖ ^ k * ‖Am x‖ ≤ M ^ k * 1 :=
              mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hx.2 k) (hA_bd x).2
                (norm_nonneg _) (pow_nonneg hM k)
          _ = M ^ k := mul_one _
      linarith
    have hL : Tendsto (fun z : ℂ ↦ z * (g z ^ k * ahlforsFn E z)) (cocompact ℂ)
        (𝓝 (c ^ k * -((volume.real E / 4 : ℝ) : ℂ))) := by
      have h := (hg_c.pow k).mul (tendsto_mul_ahlforsFn_cocompact hE)
      exact h.congr fun z ↦ by ring
    have hR : Tendsto (fun z : ℂ ↦ z * (g z ^ k * ahlforsFn E z)) (cocompact ℂ)
        (𝓝 (-(1 / (2 * Real.pi * I)) * ∫ t in E, (gp t ^ k * Ap t - gm t ^ k * Am t))) := by
      refine (tendsto_mul_cauchyE_cocompact hE hint_diff).congr' ?_
      filter_upwards [(hE.image Complex.continuous_ofReal).compl_mem_cocompact] with z hz
      rw [hrep2 k hk z hz]
    have heq := tendsto_nhds_unique hL hR
    have hnorm_eq := congrArg norm heq
    rw [norm_mul, norm_pow, norm_neg, Complex.norm_real, Real.norm_of_nonneg (by positivity),
      norm_mul, norm_neg, one_div, norm_inv, norm_mul, norm_mul, norm_ofNat, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one] at hnorm_eq
    have hint_le : ‖∫ t in E, (gp t ^ k * Ap t - gm t ^ k * Am t)‖ ≤ volume.real E * (2 * M ^ k) :=
      by
      refine (norm_integral_le_integral_norm _).trans ?_
      calc ∫ t in E, ‖gp t ^ k * Ap t - gm t ^ k * Am t‖
          ≤ ∫ _ in E, (2 * M ^ k) := by
            refine integral_mono_ae hint_diff.norm (integrableOn_const hE.measure_lt_top.ne) ?_
            filter_upwards [hgp_gm_bd] with x hx
            refine (norm_sub_le _ _).trans ?_
            rw [norm_mul, norm_mul, norm_pow, norm_pow]
            have hp1 : ‖gp x‖ ^ k * ‖Ap x‖ ≤ M ^ k := by
              calc ‖gp x‖ ^ k * ‖Ap x‖ ≤ M ^ k * 1 :=
                    mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hx.1 k) (hA_bd x).1
                      (norm_nonneg _) (pow_nonneg hM k)
                _ = M ^ k := mul_one _
            have hm1 : ‖gm x‖ ^ k * ‖Am x‖ ≤ M ^ k := by
              calc ‖gm x‖ ^ k * ‖Am x‖ ≤ M ^ k * 1 :=
                    mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hx.2 k) (hA_bd x).2
                      (norm_nonneg _) (pow_nonneg hM k)
                _ = M ^ k := mul_one _
            linarith
        _ = volume.real E * (2 * M ^ k) := by rw [setIntegral_const, smul_eq_mul]
    have hstep : ‖c‖ ^ k * (volume.real E / 4) ≤ (2 * Real.pi)⁻¹ * (volume.real E * (2 * M ^ k)) :=
      hnorm_eq ▸ mul_le_mul_of_nonneg_left hint_le (by positivity)
    have hstep2 : ‖c‖ ^ k * (volume.real E / 4) ≤ ((4 / Real.pi) * M ^ k) * (volume.real E / 4) :=
      hstep.trans_eq (by field_simp [Real.pi_ne_zero])
    exact le_of_mul_le_mul_right hstep2 (by positivity : (0 : ℝ) < volume.real E / 4)
  intro z hz
  obtain ⟨r, hr, hdist⟩ : ∃ r : ℝ, 0 < r ∧ ∀ t ∈ E, r ≤ ‖(t : ℂ) - z‖ := by
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 (isOpen_compl_ofReal_set hE) z hz
    refine ⟨δ, hδ, fun t ht ↦ ?_⟩
    by_contra hlt; push Not at hlt
    exact hball (by simpa [Metric.mem_ball, dist_eq_norm] using hlt) ⟨t, ht, rfl⟩
  refine le_of_pow_le_const_mul_pow (norm_nonneg (g z)) hM
    (by positivity : 0 < 1 + volume.real E / (Real.pi * r)) fun k hk ↦ ?_
  have hint_diff : IntegrableOn (fun x : ℝ ↦ (gp x ^ k - gm x ^ k) / ((x : ℂ) - z)) E volume := by
    refine (integrableOn_const hE.measure_lt_top.ne :
        IntegrableOn (fun _ : ℝ ↦ (2 * M ^ k) / r) E volume).mono'
      ((((((Lp.aestronglyMeasurable fLp_p).const_add c).pow k).sub
          (((Lp.aestronglyMeasurable fLp_m).const_add c).pow k)).mul
        ((Complex.continuous_ofReal.measurable.sub
          measurable_const).inv.aestronglyMeasurable)).congr
        (.of_forall fun _ ↦ (div_eq_mul_inv _ _).symm)).restrict ?_
    filter_upwards [hgp_gm_bd, self_mem_ae_restrict hE.measurableSet] with x hx hxE
    rw [norm_div]
    refine div_le_div₀ (by positivity) ?_ hr (hdist x hxE)
    refine (norm_sub_le _ _).trans ?_
    rw [norm_pow, norm_pow]
    linarith [pow_le_pow_left₀ (norm_nonneg _) hx.1 k, pow_le_pow_left₀ (norm_nonneg _) hx.2 k]
  have hdiff_le : ‖g z ^ k - c ^ k‖ ≤ (volume.real E / (Real.pi * r)) * M ^ k := by
    rw [hrep1 k hk z hz, cauchyE_def, norm_mul, one_div, norm_inv, norm_mul, norm_mul, norm_ofNat,
      Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one]
    calc (2 * Real.pi)⁻¹ * ‖∫ x in E, (gp x ^ k - gm x ^ k) / ((x : ℂ) - z)‖
        ≤ (2 * Real.pi)⁻¹ * ∫ x in E, ‖(gp x ^ k - gm x ^ k) / ((x : ℂ) - z)‖ := by
          gcongr; exact norm_integral_le_integral_norm _
      _ ≤ (2 * Real.pi)⁻¹ * ∫ _ in E, (2 * M ^ k) / r := by
          refine mul_le_mul_of_nonneg_left
            (integral_mono_ae hint_diff.norm (integrableOn_const hE.measure_lt_top.ne) ?_)
            (by positivity)
          filter_upwards [hgp_gm_bd, self_mem_ae_restrict hE.measurableSet] with x hx hxE
          rw [norm_div]
          refine div_le_div₀ (by positivity) ?_ hr (hdist x hxE)
          refine (norm_sub_le _ _).trans ?_
          rw [norm_pow, norm_pow]
          linarith [pow_le_pow_left₀ (norm_nonneg _) hx.1 k,
            pow_le_pow_left₀ (norm_nonneg _) hx.2 k]
      _ = (2 * Real.pi)⁻¹ * (volume.real E * ((2 * M ^ k) / r)) := by
          rw [setIntegral_const, smul_eq_mul]
      _ = (volume.real E / (Real.pi * r)) * M ^ k := by field_simp [Real.pi_ne_zero, hr.ne']
  have hgk : ‖g z‖ ^ k ≤ ‖g z ^ k - c ^ k‖ + ‖c‖ ^ k := by
    rw [← norm_pow, ← norm_pow]; exact norm_le_norm_sub_add _ _
  have hck : ‖c‖ ^ k ≤ M ^ k := pow_le_pow_left₀ (norm_nonneg c) hc_le k
  linarith

/-- $H^\infty$ boundary maximum principle on real Denjoy domains: if $G \in H^\infty(\mathbb{C}
\setminus E)$ ($|E| > 0$) has $L^2$ boundary traces bounded a.e. on $E$ by $M \ge 0$, then
$\|G(z)\| \le M$ for every $z \in \mathbb{C} \setminus E$. -/
theorem norm_le_of_ae_boundary_le {E : Set ℝ} (hE : IsCompact E) (hE_pos : 0 < volume E)
    {G : ℂ → ℂ} {G_plus G_minus : ℝ → ℂ} {M : ℝ} (hM : 0 ≤ M)
    (hG : IsBoundedHolomorphicOn (Complex.ofReal '' E)ᶜ G)
    (hbv : HasL2BoundaryValues E G G_plus G_minus)
    (hbd : ∀ᵐ x ∂(volume.restrict E), ‖G_plus x‖ ≤ M ∧ ‖G_minus x‖ ≤ M) :
    ∀ z ∈ (Complex.ofReal '' E)ᶜ, ‖G z‖ ≤ M := by
  obtain ⟨B, hB, hGB⟩ := hG.exists_norm_le
  obtain ⟨c, ψ, _, hψ_sm, _, hψ_bd, hrep⟩ := exists_bounded_cauchy_rep hE hB hG hGB
  have hmem : MemLp (E.indicator ψ) 2 (volume : Measure ℝ) := by
    refine (memLp_indicator_iff_restrict hE.measurableSet.nullMeasurableSet).2 ?_
    have hfinE : IsFiniteMeasure (volume.restrict E) := ⟨by simpa using hE.measure_lt_top⟩
    exact MemLp.of_bound hψ_sm.aestronglyMeasurable (2 * B) (.of_forall hψ_bd)
  have hbv' : HasL2BoundaryValues E G
      (fun x ↦ c + (1 / 2 : ℂ) * E.indicator ψ x +
        (Complex.I / 2) * hilbertTransform1D (hmem.toLp _) x)
      (fun x ↦ c - (1 / 2 : ℂ) * E.indicator ψ x +
        (Complex.I / 2) * hilbertTransform1D (hmem.toLp _) x) :=
    (hasL2BoundaryValues_def ..).2
      ⟨c, ψ, hmem, hrep, .of_forall fun _ ↦ rfl, .of_forall fun _ ↦ rfl⟩
  obtain ⟨hup_ae, hlo_ae⟩ := hasL2BoundaryValues_unique hE hbv hbv'
  have hbd' : ∀ᵐ x ∂(volume.restrict E),
      ‖c + (1 / 2 : ℂ) * E.indicator ψ x +
          (Complex.I / 2) * hilbertTransform1D (hmem.toLp _) x‖ ≤ M ∧
      ‖c - (1 / 2 : ℂ) * E.indicator ψ x +
          (Complex.I / 2) * hilbertTransform1D (hmem.toLp _) x‖ ≤ M := by
    filter_upwards [hbd, hup_ae.filter_mono (MeasureTheory.ae_mono Measure.restrict_le_self),
      hlo_ae.filter_mono (MeasureTheory.ae_mono Measure.restrict_le_self)] with x hx hp hm
    rwa [← hp, ← hm]
  intro z hz
  rw [hrep z hz]
  exact cauchyE_norm_le_of_ae_boundary_le hE hE_pos hM hψ_sm hψ_bd hmem hbd' z hz

end

end Complex.Denjoy
