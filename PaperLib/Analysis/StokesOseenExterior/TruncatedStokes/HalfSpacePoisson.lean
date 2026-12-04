module

public import PaperLib.Analysis.PDE.TruncatedStokes.HalfSpaceLimit

import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.Analysis.SpecialFunctions.SmoothTransition
import TauCeti.MeasureTheory.Integral.NormRpow

/-!
# Half-Space $H^1$ Integration by Parts and Exponential Fourier Lifts

Completes the $H^1(\mathbb{R}^3_+)$ integration-by-parts and Poisson/resolvent Fourier-lift
regularity toolkit for verifying zero Dirichlet trace of the half-space Stokes boundary-layer
corrector:
1. `ibp_tang_w12_halfSpace3`: tangential integration by parts for $u, v \in H^1(\mathbb{R}^3_+)$.
2. `ibp_norm_w12_halfSpace3_of_vanish` and `strip_vanish_of_slice_l2_le`: normal integration by
   parts when $v$ vanishes at $\{x_3 = 0\}$ in the strip-$L^2$ sense.
3. `invFourier2D_exp_neg_props`, `invFourier2D_exp_neg_sub_slice_l2_le`, and
   `invFourier2D_exp_neg_sub_phi_slice_l2_le`: $H^1(\mathbb{R}^3_+)$ regularity and boundary-strip
   $L^2$ estimates for exponential-decay 2D Fourier lifts.
-/
public section
noncomputable section
namespace TauCeti.PDE
open _root_.MeasureTheory Metric Set Filter TopologicalSpace ContinuousLinearMap
open PaperLib.Analysis.StokesOseenExterior.TruncatedStokes
open scoped ContDiff Distributions ENNReal NNReal Topology InnerProductSpace SchwartzMap
open scoped FourierTransform
private lemma prodToHalf3_fst_hp (t : ℝ) (x' : Euc2) : prodToHalf3 (t, x') 2 = t := by
  have h := congrArg Prod.fst (half3ToProd_prodToHalf3 (t, x')); rwa [half3ToProd_fst] at h
private lemma measurableEmbedding_prodToHalf3_hp : MeasurableEmbedding prodToHalf3 := by
  rw [prodToHalf3_eq_symm_bt]; exact half3ToProdEquiv.symm.toHomeomorph.measurableEmbedding
private lemma setIntegral_halfSpace3_eq_prod_hp {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (f : Euclid3 → E) :
    ∫ x in halfSpace3, f x = ∫ z, f (prodToHalf3 z) ∂(μHalf Euc2) :=
  (measurePreserving_prodToHalf3_hs.integral_comp measurableEmbedding_prodToHalf3_hp f).symm
private lemma norm_integral_mul_le_lpNorm_two_hp {f g : Euclid3 → ℂ}
    (hf : MemLp f (pQ3 2) μHs3) (hg : MemLp g (pQ3 2) μHs3) :
    ‖∫ x in halfSpace3, f x * g x‖ ≤ lpNorm f (pQ3 2) μHs3 * lpNorm g (pQ3 2) μHs3 := by
  have h2 : (2 : ℝ) / (2 - 1) = 2 := by norm_num
  have hms : NullMeasurableSet halfSpace3 (volume : Measure Euclid3) :=
    measurableSet_halfSpace3.nullMeasurableSet
  have hi := (norm_integral_mul_le_lpNorm_mul (q := 2) (by norm_num)
    ((memLp_indicator_iff_restrict hms).mpr hf)
    ((memLp_indicator_iff_restrict hms).mpr (h2.symm ▸ hg))).2
  have hmul : (fun x ↦ halfSpace3.indicator f x * halfSpace3.indicator g x) =
      halfSpace3.indicator (fun x ↦ f x * g x) := by
    ext x; by_cases hx : x ∈ halfSpace3 <;> simp [hx]
  rw [hmul, integral_indicator measurableSet_halfSpace3, h2] at hi
  simp only [lpNorm, eLpNorm_indicator_eq_eLpNorm_restrict hms] at hi ⊢; exact hi
private lemma comp_prodToHalf3_props_hp {φ : Euclid3 → ℝ}
    (hφ : IsSmoothCompactSupportedOn Set.univ φ) :
    HasCompactSupport (φ ∘ prodToHalf3) ∧ ContDiff ℝ ∞ (φ ∘ prodToHalf3) := by
  rw [show φ ∘ prodToHalf3 = φ ∘ half3ToProdEquiv.symm by ext z; simp [prodToHalf3_eq_symm_bt]]
  exact ⟨hφ.1.comp_homeomorph half3ToProdEquiv.symm.toHomeomorph,
    hφ.2.1.comp half3ToProdEquiv.symm.contDiff⟩
private abbrev slice0_hp (φ : Euclid3 → ℝ) : ℝ → Euc2 → ℂ := horizSlice (φ ∘ prodToHalf3)
private lemma int_inv_pow_hp {n : ℕ} (hn : 2 ≤ n) :
    Integrable (fun ξ' : Euc2 ↦ ((1 + ‖ξ'‖ ^ 2) ^ n)⁻¹) (volume : Measure Euc2) :=
  integrable_inv_one_add_norm_sq_pow (V := Euc2) (by rw [finrank_euclideanSpace_fin]; omega)
private lemma slice0_decay_hp {φ : Euclid3 → ℝ} (hφ : IsSmoothCompactSupportedOn Set.univ φ) :
    ∃ C : ℝ, 0 ≤ C ∧
      (∀ t : ℝ, ∀ ξ' : Euc2, ‖𝓕 (slice0_hp φ t) ξ'‖ ≤ C / (1 + ‖ξ'‖ ^ 2) ^ 4) ∧
      (∀ t s : ℝ, ∀ ξ' : Euc2,
        ‖𝓕 (slice0_hp φ t) ξ' - 𝓕 (slice0_hp φ s) ξ'‖ ≤ C * |t - s| / (1 + ‖ξ'‖ ^ 2) ^ 4) :=
  let h := comp_prodToHalf3_props_hp hφ; fourier_horizSlice_decay_and_lip 4 h.1 h.2
private lemma fourier_slice0_partialDerivReal_hp (k : Fin 2) {φ : Euclid3 → ℝ}
    (hφ : IsSmoothCompactSupportedOn Set.univ φ) (t : ℝ) (ξ' : Euc2) :
    𝓕 (slice0_hp (partialDerivReal k.castSucc φ) t) ξ' = blTau k ξ' * 𝓕 (slice0_hp φ t) ξ' := by
  have hcomp := comp_prodToHalf3_props_hp hφ
  have hfd : (fun p : ℝ × Euc2 ↦ fderiv ℝ (φ ∘ prodToHalf3) p (0, EuclideanSpace.single k 1)) =
      partialDerivReal k.castSucc φ ∘ prodToHalf3 := funext fun p ↦ by
    have h1 : HasFDerivAt prodToHalf3 half3ToProdEquiv.symm.toContinuousLinearMap p := by
      simpa [prodToHalf3_eq_symm_bt] using half3ToProdEquiv.symm.hasFDerivAt (x := p)
    rw [(((hφ.2.1.differentiable (by simp) _).hasFDerivAt).comp p h1).fderiv,
      ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      ← prodToHalf3_eq_symm_bt, prodToHalf3_tang_single_bt k]; rfl
  have h := fourier_horizSlice_lineDeriv hcomp.1 hcomp.2 (EuclideanSpace.single k 1) t ξ'
  rw [hfd] at h; rw [h, blTau_apply]; simp [EuclideanSpace.inner_single_right]
private lemma memLp_proj (k : Fin 3) {f : Euclid3 → Vec3C} (hf : MemLp f (pQ3 2) μHs3) :
    MemLp (fun x ↦ f x k) (pQ3 2) μHs3 := (EuclideanSpace.proj (𝕜 := ℂ) k).comp_memLp' hf
private lemma integral_ofReal_hp {α : Type*} [MeasurableSpace α] {μ : Measure α} (g : α → ℝ) :
    ∫ x, (g x : ℂ) ∂μ = ((∫ x, g x ∂μ : ℝ) : ℂ) := by simpa using integral_ofReal (𝕜 := ℂ)
private lemma classicalGradScalar3C_re_im (f : Euclid3 → ℂ) (hf_cd : ContDiff ℝ ∞ f)
    (k : Fin 3) (x : Euclid3) :
    classicalGradScalar3C f x k = (partialDerivReal k (fun y ↦ (f y).re) x : ℂ) +
      Complex.I * (partialDerivReal k (fun y ↦ (f y).im) x : ℂ) := by
  rw [classicalGradScalar3C_apply, partialDerivComplex_eq_re_add_I_im hf_cd]
private lemma memLp_cc_univ_two {f : Euclid3 → ℂ} (hf : IsSmoothCompactComplexTestOn Set.univ f) :
    MemLp f (pQ3 2) μHs3 ∧
      ∀ j : Fin 3, MemLp (fun x ↦ classicalGradScalar3C f x j) (pQ3 2) μHs3 := by
  obtain ⟨hfr, hfi⟩ := isSmoothCompactComplexTestOn_iff.mp hf
  have hm_r : ∀ {g : Euclid3 → ℝ}, IsSmoothCompactSupportedOn Set.univ g →
      MemLp (fun x ↦ (g x : ℂ)) (pQ3 2) μHs3 := fun {g} hg ↦
    ((Complex.continuous_ofReal.comp hg.2.1.continuous).memLp_of_hasCompactSupport
      (hg.1.comp_left Complex.ofReal_zero)).restrict halfSpace3
  refine ⟨?_, fun j ↦ ?_⟩
  · rw [show f = fun x ↦ ((f x).re : ℂ) + Complex.I * ((f x).im : ℂ) by
      ext x; simpa [mul_comm] using (Complex.re_add_im (f x)).symm]
    exact (hm_r hfr).add ((hm_r hfi).const_mul Complex.I)
  · rw [show (fun x ↦ classicalGradScalar3C f x j) =
        fun x ↦ (partialDerivReal j (fun y ↦ (f y).re) x : ℂ) +
          Complex.I * (partialDerivReal j (fun y ↦ (f y).im) x : ℂ) from
      funext fun x ↦
        classicalGradScalar3C_re_im f (contDiff_of_isSmoothCompactComplexTestOn hf) j x]
    exact (hm_r (hfr.partialDerivReal j)).add ((hm_r (hfi.partialDerivReal j)).const_mul Complex.I)
private lemma lpNorm_two_add_le_hp {a b : Euclid3 → ℂ}
    (ha : MemLp a (pQ3 2) μHs3) (hb : MemLp b (pQ3 2) μHs3) :
    lpNorm (fun x ↦ a x + b x) (pQ3 2) μHs3 ≤ lpNorm a (pQ3 2) μHs3 + lpNorm b (pQ3 2) μHs3 := by
  have h2 : pQ3 2 = 2 := pQ3_two
  simp only [lpNorm, h2]
  have hne1 := (h2 ▸ ha).eLpNorm_ne_top; have hne2 := (h2 ▸ hb).eLpNorm_ne_top
  rw [← ENNReal.toReal_add hne1 hne2]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hne1, hne2⟩) (eLpNorm_add_le (by norm_num))
private lemma tendsto_integral_mul_w12_hp {w : Euclid3 → ℂ} {M : ℝ} (hM : 0 ≤ M)
    (hw_cont : Continuous w) (hw_bd : ∀ x, ‖w x‖ ≤ M)
    {a b : ℕ → Euclid3 → ℂ} {a₀ b₀ : Euclid3 → ℂ}
    (ha : ∀ n, MemLp (a n) (pQ3 2) μHs3) (hb : ∀ n, MemLp (b n) (pQ3 2) μHs3)
    (ha₀ : MemLp a₀ (pQ3 2) μHs3) (hb₀ : MemLp b₀ (pQ3 2) μHs3)
    (hla : Tendsto (fun n ↦ lpNorm (fun x ↦ a n x - a₀ x) (pQ3 2) μHs3) atTop (𝓝 0))
    (hlb : Tendsto (fun n ↦ lpNorm (fun x ↦ b n x - b₀ x) (pQ3 2) μHs3) atTop (𝓝 0)) :
    Tendsto (fun n ↦ ∫ x in halfSpace3, a n x * (b n x * w x)) atTop
      (𝓝 (∫ x in halfSpace3, a₀ x * (b₀ x * w x))) := by
  have h2 : pQ3 2 = 2 := pQ3_two
  have hmem_bw : ∀ {g : Euclid3 → ℂ}, MemLp g (pQ3 2) μHs3 →
      MemLp (fun x ↦ g x * w x) (pQ3 2) μHs3 := fun {g} hg ↦ by
    rw [h2] at hg ⊢
    refine (hg.const_mul (M : ℂ)).mono (hg.aestronglyMeasurable.mul hw_cont.aestronglyMeasurable)
      (Eventually.of_forall fun x ↦ ?_)
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hM, mul_comm]
    exact mul_le_mul_of_nonneg_right (hw_bd x) (norm_nonneg _)
  have hlp_bw : ∀ {g : Euclid3 → ℂ}, MemLp g (pQ3 2) μHs3 →
      lpNorm (fun x ↦ g x * w x) (pQ3 2) μHs3 ≤ M * lpNorm g (pQ3 2) μHs3 := fun {g} hg ↦ by
    have hle : eLpNorm (fun x ↦ g x * w x) 2 μHs3 ≤ ENNReal.ofReal M * eLpNorm g 2 μHs3 := by
      calc eLpNorm (fun x ↦ g x * w x) 2 μHs3
          ≤ eLpNorm ((M : ℂ) • g) 2 μHs3 :=
            eLpNorm_mono_eNorm (hg.aestronglyMeasurable.mul hw_cont.aestronglyMeasurable)
              fun x ↦ by
              rw [← ofReal_norm, ← ofReal_norm]
              refine ENNReal.ofReal_le_ofReal ?_
              simp only [Pi.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real,
                Real.norm_of_nonneg hM]
              rw [mul_comm]
              exact mul_le_mul_of_nonneg_right (hw_bd x) (norm_nonneg _)
        _ = ENNReal.ofReal M * eLpNorm g 2 μHs3 := by
            rw [eLpNorm_const_smul, ← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg hM]
    simp only [lpNorm, h2]
    rw [← ENNReal.toReal_ofReal hM, ← ENNReal.toReal_mul]
    exact ENNReal.toReal_mono
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (h2 ▸ hg).eLpNorm_ne_top) hle
  have hlb' : Tendsto (fun n ↦ lpNorm (fun x ↦ b n x * w x - b₀ x * w x) (pQ3 2) μHs3)
      atTop (𝓝 0) :=
    squeeze_zero (g := fun n ↦ M * lpNorm (fun x ↦ b n x - b₀ x) (pQ3 2) μHs3)
      (fun _ ↦ ENNReal.toReal_nonneg) (fun n ↦ by
        have heq : (fun x ↦ b n x * w x - b₀ x * w x) = fun x ↦ (b n x - b₀ x) * w x := by
          ext x; ring
        have hsub : MemLp (fun x ↦ b n x - b₀ x) (pQ3 2) μHs3 := (hb n).sub hb₀
        rw [heq]; exact hlp_bw hsub)
      (by simpa only [mul_zero] using hlb.const_mul M)
  have hdiff : ∀ n, ‖(∫ x in halfSpace3, a n x * (b n x * w x)) -
        ∫ x in halfSpace3, a₀ x * (b₀ x * w x)‖ ≤
      lpNorm (fun x ↦ a n x - a₀ x) (pQ3 2) μHs3 *
        (lpNorm (fun x ↦ b n x * w x - b₀ x * w x) (pQ3 2) μHs3 +
          lpNorm (fun x ↦ b₀ x * w x) (pQ3 2) μHs3) +
      lpNorm a₀ (pQ3 2) μHs3 *
        lpNorm (fun x ↦ b n x * w x - b₀ x * w x) (pQ3 2) μHs3 := fun n ↦ by
    rw [← integral_sub (integrable_mul_of_memLp_two_hl (ha n) (hmem_bw (hb n)))
      (integrable_mul_of_memLp_two_hl ha₀ (hmem_bw hb₀))]
    have hsp : (fun x ↦ a n x * (b n x * w x) - a₀ x * (b₀ x * w x)) =
        fun x ↦ (a n x - a₀ x) * (b n x * w x) + a₀ x * (b n x * w x - b₀ x * w x) := by
      ext x; ring
    have hsub_bw : MemLp (fun x ↦ b n x * w x - b₀ x * w x) (pQ3 2) μHs3 :=
      (hmem_bw (hb n)).sub (hmem_bw hb₀)
    have hi1 : Integrable (fun x ↦ (a n x - a₀ x) * (b n x * w x)) μHs3 :=
      integrable_mul_of_memLp_two_hl ((ha n).sub ha₀) (hmem_bw (hb n))
    have hi2 : Integrable (fun x ↦ a₀ x * (b n x * w x - b₀ x * w x)) μHs3 :=
      integrable_mul_of_memLp_two_hl ha₀ hsub_bw
    rw [hsp, integral_add hi1 hi2]
    have htri : lpNorm (fun x ↦ b n x * w x) (pQ3 2) μHs3 ≤
        lpNorm (fun x ↦ b n x * w x - b₀ x * w x) (pQ3 2) μHs3 +
          lpNorm (fun x ↦ b₀ x * w x) (pQ3 2) μHs3 := by
      have heq : (fun x ↦ b n x * w x) =
          fun x ↦ (b n x * w x - b₀ x * w x) + b₀ x * w x := by ext x; ring
      simpa [← heq] using lpNorm_two_add_le_hp hsub_bw (hmem_bw hb₀)
    refine (norm_add_le _ _).trans ?_
    refine add_le_add ?_ (norm_integral_mul_le_lpNorm_two_hp ha₀ hsub_bw)
    exact (norm_integral_mul_le_lpNorm_two_hp ((ha n).sub ha₀) (hmem_bw (hb n))).trans
      (mul_le_mul_of_nonneg_left htri ENNReal.toReal_nonneg)
  refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _) hdiff ?_)
  simpa using (hla.mul (hlb'.add tendsto_const_nhds)).add (tendsto_const_nhds.mul hlb')
private lemma integral_partialDerivReal_tang_eq_zero {ψ : Euclid3 → ℝ}
    (hψ : IsSmoothCompactSupportedOn Set.univ ψ) (k : Fin 2) :
    ∫ x in halfSpace3, partialDerivReal k.castSucc ψ x = 0 := by
  rw [setIntegral_halfSpace3_eq_prod_hp]; change ∫ z, _ ∂((volume.restrict _).prod _) = _
  have hint_prod : Integrable (fun z : ℝ × Euc2 ↦
      partialDerivReal k.castSucc ψ (prodToHalf3 z))
      ((volume.restrict (Ioi (0 : ℝ))).prod volume) :=
    measurePreserving_prodToHalf3_hs.integrable_comp_of_integrable
      ((hψ.partialDerivReal k.castSucc).2.1.continuous.integrable_of_hasCompactSupport
        (hψ.partialDerivReal k.castSucc).1).integrableOn
  rw [integral_prod _ hint_prod]
  refine setIntegral_eq_zero_of_forall_eq_zero fun t _ ↦ ?_
  have hF0 := fourier_slice0_partialDerivReal_hp k hψ t 0
  have htau0 : blTau k (0 : Euc2) = 0 := by rw [blTau_apply]; simp
  rw [htau0, zero_mul] at hF0
  have hval : 𝓕 (slice0_hp (partialDerivReal k.castSucc ψ) t) 0 =
      ((∫ x' : Euc2, partialDerivReal k.castSucc ψ (prodToHalf3 (t, x')) : ℝ) : ℂ) := by
    rw [Real.fourier_eq']; simp [slice0_hp, horizSlice_apply, integral_ofReal_hp]
  rw [hval] at hF0
  exact Complex.ofReal_eq_zero.mp hF0

private lemma integral_complex_split_hp {f₁ f₂ f₃ f₄ : Euclid3 → ℝ}
    (h1 : Integrable f₁ μHs3) (h2 : Integrable f₂ μHs3)
    (h3 : Integrable f₃ μHs3) (h4 : Integrable f₄ μHs3) {g : Euclid3 → ℂ}
    (hg : ∀ x, g x = (f₁ x : ℂ) - (f₂ x : ℂ) + Complex.I * ((f₃ x : ℂ) + (f₄ x : ℂ))) :
    ∫ x in halfSpace3, g x =
      ((∫ x in halfSpace3, f₁ x : ℝ) : ℂ) - ((∫ x in halfSpace3, f₂ x : ℝ) : ℂ) +
      Complex.I * (((∫ x in halfSpace3, f₃ x : ℝ) : ℂ) + ((∫ x in halfSpace3, f₄ x : ℝ) : ℂ)) := by
  have hc {f : Euclid3 → ℝ} (hf : Integrable f μHs3) : Integrable (fun x ↦ (f x : ℂ)) μHs3 :=
    Complex.ofRealCLM.integrable_comp hf
  have h1' := hc h1; have h2' := hc h2; have h3' := hc h3; have h4' := hc h4
  have h12 : Integrable (fun x ↦ (f₁ x : ℂ) - (f₂ x : ℂ)) μHs3 := h1'.sub h2'
  have h34 : Integrable (fun x ↦ Complex.I * ((f₃ x : ℂ) + (f₄ x : ℂ))) μHs3 :=
    (h3'.add h4').const_mul _
  rw [setIntegral_congr_fun isOpen_halfSpace3.measurableSet (fun x _ ↦ hg x),
    integral_add h12 h34, integral_sub h1' h2', integral_const_mul, integral_add h3' h4']
  simp_rw [integral_ofReal_hp]

/-- Tangential integration by parts on `halfSpace3` for any $u, v \in H^1(\mathbb{R}^3_+)$. -/
theorem ibp_tang_w12_halfSpace3 {u v : Euclid3 → ℂ} {Du Dv : Euclid3 → Vec3C}
    (hu : MemLp u (pQ3 2) μHs3) (hDu : MemLp Du (pQ3 2) μHs3)
    (hgradu : HasWeakGradScalarOn halfSpace3 u Du)
    (hv : MemLp v (pQ3 2) μHs3) (hDv : MemLp Dv (pQ3 2) μHs3)
    (hgradv : HasWeakGradScalarOn halfSpace3 v Dv) (k : Fin 2) :
    ∫ x in halfSpace3, u x * Dv x k.castSucc = -∫ x in halfSpace3, Du x k.castSucc * v x := by
  have h12 : (1 : ℝ) < 2 := by norm_num
  obtain ⟨useq, hu_cc, hu_lim, hDu_lim⟩ :=
    exists_seq_cc_univ_tendsto_w1q_halfSpace3 h12 hu hDu hgradu
  obtain ⟨vseq, hv_cc, hv_lim, hDv_lim⟩ :=
    exists_seq_cc_univ_tendsto_w1q_halfSpace3 h12 hv hDv hgradv
  have hpair : ∀ n : ℕ,
      ∫ x in halfSpace3, useq n x * classicalGradScalar3C (vseq n) x k.castSucc =
        -∫ x in halfSpace3, classicalGradScalar3C (useq n) x k.castSucc * vseq n x := fun n ↦ by
    obtain ⟨hur, hui⟩ := isSmoothCompactComplexTestOn_iff.mp (hu_cc n)
    obtain ⟨hvr, hvi⟩ := isSmoothCompactComplexTestOn_iff.mp (hv_cc n)
    have hu_cd := contDiff_of_isSmoothCompactComplexTestOn (hu_cc n)
    have hv_cd := contDiff_of_isSmoothCompactComplexTestOn (hv_cc n)
    have hprod_zero : ∀ {f g : Euclid3 → ℝ}, IsSmoothCompactSupportedOn Set.univ f →
        IsSmoothCompactSupportedOn Set.univ g →
        ∫ x in halfSpace3, f x * partialDerivReal k.castSucc g x =
          -∫ x in halfSpace3, partialDerivReal k.castSucc f x * g x := fun {f g} hf hg ↦ by
      have hfg : IsSmoothCompactSupportedOn Set.univ (fun x ↦ f x * g x) :=
        ⟨hf.1.mul_right, hf.2.1.mul hg.2.1, subset_univ _⟩
      have h0 := integral_partialDerivReal_tang_eq_zero hfg k
      have hrule : ∀ x, partialDerivReal k.castSucc (fun y ↦ f y * g y) x =
          f x * partialDerivReal k.castSucc g x +
            partialDerivReal k.castSucc f x * g x := fun x ↦ by
        have h1 := (hf.2.1.differentiable (by simp) x).hasFDerivAt
        have h2 := (hg.2.1.differentiable (by simp) x).hasFDerivAt
        change fderiv ℝ (f * g) x (EuclideanSpace.single k.castSucc 1) = _
        rw [(h1.mul h2).fderiv]
        simp only [add_apply, smul_apply, smul_eq_mul, ← partialDerivReal_apply]; ring
      have hi1 : Integrable (fun x ↦ f x * partialDerivReal k.castSucc g x) μHs3 :=
        (hf.2.1.continuous.mul
          (hg.partialDerivReal k.castSucc).2.1.continuous).integrable_of_hasCompactSupport
          hf.1.mul_right |>.integrableOn
      have hi2 : Integrable (fun x ↦ partialDerivReal k.castSucc f x * g x) μHs3 :=
        ((hf.partialDerivReal k.castSucc).2.1.continuous.mul
          hg.2.1.continuous).integrable_of_hasCompactSupport hg.1.mul_left |>.integrableOn
      rw [setIntegral_congr_fun isOpen_halfSpace3.measurableSet (fun x _ ↦ hrule x),
        integral_add hi1 hi2] at h0
      linarith
    have hmul_int : ∀ {f g : Euclid3 → ℝ}, IsSmoothCompactSupportedOn Set.univ f →
        IsSmoothCompactSupportedOn Set.univ g → Integrable (fun x ↦ f x * g x) μHs3 :=
      fun {f g} hf hg ↦
        (hf.2.1.continuous.mul hg.2.1.continuous).integrable_of_hasCompactSupport
          hf.1.mul_right |>.integrableOn
    have hL := integral_complex_split_hp
      (hmul_int hur (hvr.partialDerivReal k.castSucc))
      (hmul_int hui (hvi.partialDerivReal k.castSucc))
      (hmul_int hur (hvi.partialDerivReal k.castSucc))
      (hmul_int hui (hvr.partialDerivReal k.castSucc))
      (g := fun x ↦ useq n x * classicalGradScalar3C (vseq n) x k.castSucc)
      fun x ↦ by rw [classicalGradScalar3C_re_im _ hv_cd]; apply Complex.ext <;> simp
    have hR := integral_complex_split_hp
      (hmul_int (hur.partialDerivReal k.castSucc) hvr)
      (hmul_int (hui.partialDerivReal k.castSucc) hvi)
      (hmul_int (hur.partialDerivReal k.castSucc) hvi)
      (hmul_int (hui.partialDerivReal k.castSucc) hvr)
      (g := fun x ↦ classicalGradScalar3C (useq n) x k.castSucc * vseq n x)
      fun x ↦ by rw [classicalGradScalar3C_re_im _ hu_cd]; apply Complex.ext <;> simp
    rw [hL, hR, hprod_zero hur hvr, hprod_zero hur hvi, hprod_zero hui hvr, hprod_zero hui hvi]
    push_cast; ring
  have hL_tend := tendsto_integral_mul_w12_hp (w := fun _ ↦ (1 : ℂ)) zero_le_one continuous_const
    (fun _ ↦ by simp) (fun n ↦ (memLp_cc_univ_two (hu_cc n)).1)
    (fun n ↦ (memLp_cc_univ_two (hv_cc n)).2 k.castSucc)
    hu (memLp_proj k.castSucc hDv) hu_lim (hDv_lim k.castSucc)
  have hR_tend := (tendsto_integral_mul_w12_hp (w := fun _ ↦ (1 : ℂ)) zero_le_one continuous_const
    (fun _ ↦ by simp) (fun n ↦ (memLp_cc_univ_two (hu_cc n)).2 k.castSucc)
    (fun n ↦ (memLp_cc_univ_two (hv_cc n)).1)
    (memLp_proj k.castSucc hDu) hv (hDu_lim k.castSucc) hv_lim).neg
  simp only [mul_one] at hL_tend hR_tend
  exact tendsto_nhds_unique hL_tend (hR_tend.congr fun n ↦ (hpair n).symm)
private lemma integral_partialDerivReal_norm_eq_zero_hp {w : Euclid3 → ℝ}
    (hw_cc : IsSmoothCompactSupportedOn halfSpace3 w) :
    ∫ x in halfSpace3, partialDerivReal 2 w x = 0 := by
  rw [setIntegral_halfSpace3_eq_prod_hp]; change ∫ z, _ ∂((volume.restrict _).prod _) = _
  have hint_w : Integrable (fun z : ℝ × Euc2 ↦ partialDerivReal 2 w (prodToHalf3 z))
      ((volume.restrict (Ioi (0 : ℝ))).prod volume) :=
    measurePreserving_prodToHalf3_hs.integrable_comp_of_integrable
      ((hw_cc.partialDerivReal 2).2.1.continuous.integrable_of_hasCompactSupport
        (hw_cc.partialDerivReal 2).1).integrableOn
  rw [integral_prod _ hint_w, integral_integral_swap hint_w]
  suffices h0 : ∀ x' : Euc2,
      ∫ t in Ioi (0 : ℝ), partialDerivReal 2 w (prodToHalf3 (t, x')) = 0 by
    simp_rw [h0]; simp
  intro x'
  obtain ⟨R, hR⟩ := hw_cc.1.isCompact.isBounded.subset_closedBall (0 : Euclid3)
  let R' : ℝ := max R 0 + 1
  have hR'_pos : 0 < R' := by positivity
  have hsupp_t : ∀ t : ℝ, t ∉ Icc (0 : ℝ) R' →
      partialDerivReal 2 w (prodToHalf3 (t, x')) = 0 := fun t ht ↦ by
    by_contra hne
    have hsub_t : tsupport (partialDerivReal 2 w) ⊆ tsupport w :=
      closure_minimal (fun y hy ↦ by
        by_contra h0
        have hev : w =ᶠ[𝓝 y] 0 := by
          filter_upwards [(isClosed_tsupport w).isOpen_compl.mem_nhds h0] with z hz
          exact image_eq_zero_of_notMem_tsupport hz
        exact hy (by rw [partialDerivReal_apply, hev.fderiv_eq]; simp))
        (isClosed_tsupport w)
    have hw_mem := hsub_t (subset_tsupport _ hne)
    have hpos : 0 < t := by
      have hhs : prodToHalf3 (t, x') ∈ halfSpace3 := hw_cc.2.2 hw_mem
      rw [mem_halfSpace3_iff, prodToHalf3_fst_hp] at hhs; exact hhs
    have hnr : ‖prodToHalf3 (t, x')‖ ≤ R := by simpa [mem_closedBall_zero_iff] using hR hw_mem
    have ht_le : |t| ≤ ‖prodToHalf3 (t, x')‖ := by
      simpa [prodToHalf3_fst_hp, Real.norm_eq_abs] using
        PiLp.norm_apply_le (prodToHalf3 (t, x')) (2 : Fin 3)
    exact ht ⟨hpos.le,
      (le_abs_self t).trans (ht_le.trans (hnr.trans ((le_max_left R 0).trans (by linarith))))⟩
  have hIoi_eq : ∫ t in Ioi (0 : ℝ), partialDerivReal 2 w (prodToHalf3 (t, x')) =
      ∫ t in (0 : ℝ)..R', partialDerivReal 2 w (prodToHalf3 (t, x')) := by
    rw [intervalIntegral.integral_of_le hR'_pos.le, setIntegral_congr_set Ioc_ae_eq_Icc,
      ← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Icc]
    refine integral_congr_ae ?_
    filter_upwards [Measure.ae_ne (volume : Measure ℝ) 0] with t ht0
    by_cases ht1 : t ∈ Icc (0 : ℝ) R'
    · rw [indicator_of_mem (lt_of_le_of_ne ht1.1 ht0.symm), indicator_of_mem ht1]
    · rw [indicator_of_notMem ht1]
      by_cases hpos : t ∈ Ioi (0 : ℝ)
      · rw [indicator_of_mem hpos, hsupp_t t ht1]
      · rw [indicator_of_notMem hpos]
  rw [hIoi_eq]
  have hd_t : ∀ t ∈ uIcc (0 : ℝ) R',
      HasDerivAt (fun s : ℝ ↦ w (prodToHalf3 (s, x')))
        (partialDerivReal 2 w (prodToHalf3 (t, x'))) t := fun t _ ↦ by
    have hlin : HasDerivAt (fun s : ℝ ↦ prodToHalf3 (s, x')) (EuclideanSpace.single 2 1) t := by
      have heq : (fun s : ℝ ↦ prodToHalf3 (s, x')) =
          fun s : ℝ ↦ s • EuclideanSpace.single (2 : Fin 3) 1 + prodToHalf3 (0, x') := by
        ext s; rw [← prodToHalf3_norm_unit_bt, prodToHalf3_eq_symm_bt, ← map_smul, ← map_add]; simp
      rw [heq]
      simpa using ((hasDerivAt_id t).smul_const
        (EuclideanSpace.single (2 : Fin 3) (1 : ℝ))).add_const (prodToHalf3 (0, x'))
    rw [partialDerivReal_apply]
    exact (hw_cc.2.1.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t hlin
  have hint_t : IntervalIntegrable (fun t : ℝ ↦ partialDerivReal 2 w (prodToHalf3 (t, x')))
      volume 0 R' := by
    rw [show (fun t : ℝ ↦ partialDerivReal 2 w (prodToHalf3 (t, x'))) =
        fun t : ℝ ↦ partialDerivReal 2 w (half3ToProdEquiv.symm (t, x')) by
      ext t; rw [prodToHalf3_eq_symm_bt]]
    exact ((hw_cc.partialDerivReal 2).2.1.continuous.comp
      (half3ToProdEquiv.symm.continuous.comp
        (continuous_id.prodMk continuous_const))).intervalIntegrable 0 R'
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd_t hint_t]
  have hw0 : w (prodToHalf3 (0, x')) = 0 := by
    by_contra hne
    have hhs := hw_cc.2.2 (subset_tsupport _ hne)
    rw [mem_halfSpace3_iff, prodToHalf3_fst_hp] at hhs; exact lt_irrefl 0 hhs
  have hwR : w (prodToHalf3 (R', x')) = 0 := by
    by_contra hne
    have hnr : ‖prodToHalf3 (R', x')‖ ≤ R := by
      simpa [mem_closedBall_zero_iff] using hR (subset_tsupport _ hne)
    have hle : R' ≤ ‖prodToHalf3 (R', x')‖ := by
      simpa [prodToHalf3_fst_hp, Real.norm_of_nonneg hR'_pos.le] using
        PiLp.norm_apply_le (prodToHalf3 (R', x')) (2 : Fin 3)
    linarith [le_max_left R 0]
  rw [hw0, hwR, sub_self]

/-- Normal integration by parts on `halfSpace3` for $u, v \in H^1(\mathbb{R}^3_+)$ when $v$
vanishes at $\{x_3 = 0\}$ in the strip-$L^2$ sense `‖v * ∂₂ η_ε‖_{L²} → 0`. -/
theorem ibp_norm_w12_halfSpace3_of_vanish {u v : Euclid3 → ℂ} {Du Dv : Euclid3 → Vec3C}
    (hu : MemLp u (pQ3 2) μHs3) (hDu : MemLp Du (pQ3 2) μHs3)
    (hgradu : HasWeakGradScalarOn halfSpace3 u Du)
    (hv : MemLp v (pQ3 2) μHs3) (hDv : MemLp Dv (pQ3 2) μHs3)
    (hgradv : HasWeakGradScalarOn halfSpace3 v Dv)
    (hvanish : Tendsto (fun ε : ℝ ↦
      lpNorm (fun x ↦ v x * (normalCutoffDeriv1D ε (x 2) : ℂ)) (pQ3 2) μHs3)
      (𝓝[>] 0) (𝓝 0)) :
    ∫ x in halfSpace3, (u x * Dv x 2 + Du x 2 * v x) = 0 := by
  have h12 : (1 : ℝ) < 2 := by norm_num
  obtain ⟨useq, hu_cc, hu_lim, hDu_lim⟩ :=
    exists_seq_cc_univ_tendsto_w1q_halfSpace3 h12 hu hDu hgradu
  obtain ⟨vseq, hv_cc, hv_lim, hDv_lim⟩ :=
    exists_seq_cc_univ_tendsto_w1q_halfSpace3 h12 hv hDv hgradv
  obtain ⟨L, hL⟩ := Real.smoothTransition.exists_forall_norm_deriv_le
  have hL_nn : 0 ≤ L := (norm_nonneg _).trans (hL 0)
  have hε_eq : ∀ ε > 0,
      ∫ x in halfSpace3, (normalCutoff ε x : ℂ) * (u x * Dv x 2 + Du x 2 * v x) =
        -∫ x in halfSpace3, u x * (v x * (normalCutoffDeriv1D ε (x 2) : ℂ)) := fun ε hε ↦ by
    have hnc_c : Continuous (normalCutoff ε) := (normalCutoff_contDiff ε).continuous
    have hnd_c : Continuous (fun x : Euclid3 ↦ normalCutoffDeriv1D ε (x 2)) :=
      (normalCutoffDeriv1D_contDiff ε).continuous.comp (EuclideanSpace.proj (2 : Fin 3)).continuous
    have hsmooth : ∀ n : ℕ,
        ∫ x in halfSpace3, (normalCutoff ε x : ℂ) *
            (useq n x * classicalGradScalar3C (vseq n) x 2 +
              classicalGradScalar3C (useq n) x 2 * vseq n x) =
          -∫ x in halfSpace3,
            useq n x * (vseq n x * (normalCutoffDeriv1D ε (x 2) : ℂ)) := fun n ↦ by
      obtain ⟨hur, hui⟩ := isSmoothCompactComplexTestOn_iff.mp (hu_cc n)
      obtain ⟨hvr, hvi⟩ := isSmoothCompactComplexTestOn_iff.mp (hv_cc n)
      have hu_cd := contDiff_of_isSmoothCompactComplexTestOn (hu_cc n)
      have hv_cd := contDiff_of_isSmoothCompactComplexTestOn (hv_cc n)
      have hreal : ∀ {f g : Euclid3 → ℝ}, IsSmoothCompactSupportedOn Set.univ f →
          IsSmoothCompactSupportedOn Set.univ g →
          ∫ x in halfSpace3, normalCutoff ε x *
              (f x * partialDerivReal 2 g x + partialDerivReal 2 f x * g x) =
            -∫ x in halfSpace3, f x * (g x * normalCutoffDeriv1D ε (x 2)) := fun {f g} hf hg ↦ by
        let w : Euclid3 → ℝ := fun x ↦ normalCutoff ε x * (f x * g x)
        have hw_zero := integral_partialDerivReal_norm_eq_zero_hp
          (normalCutoff_mul_isSmoothCompactSupportedOn hε
            ⟨hf.1.mul_right, hf.2.1.mul hg.2.1, subset_univ _⟩)
        have hrule : ∀ x, partialDerivReal 2 w x =
            normalCutoff ε x * (f x * partialDerivReal 2 g x + partialDerivReal 2 f x * g x) +
              f x * (g x * normalCutoffDeriv1D ε (x 2)) := fun x ↦ by
          have h1 := ((normalCutoff_contDiff ε).differentiable (by simp) x).hasFDerivAt
          have h2 := ((hf.2.1.mul hg.2.1).differentiable (by simp) x).hasFDerivAt
          have h2a := (hf.2.1.differentiable (by simp) x).hasFDerivAt
          have h2b := (hg.2.1.differentiable (by simp) x).hasFDerivAt
          have hw_eq : w = normalCutoff ε * (fun y ↦ f y * g y) := rfl
          rw [hw_eq, partialDerivReal_apply, (h1.mul h2).fderiv]
          simp only [add_apply, smul_apply, smul_eq_mul]
          have hfgd : fderiv ℝ (fun y ↦ f y * g y) x (EuclideanSpace.single 2 1) =
              f x * partialDerivReal 2 g x + g x * partialDerivReal 2 f x := by
            change fderiv ℝ (f * g) x (EuclideanSpace.single 2 1) = _
            rw [(h2a.mul h2b).fderiv]; simp [partialDerivReal_apply]
          have hnc := partialDerivReal_normalCutoff ε 2 x
          simp only [↓reduceIte] at hnc
          rw [hfgd, ← partialDerivReal_apply, hnc]; ring
        have hi1 : Integrable (fun x ↦ normalCutoff ε x *
            (f x * partialDerivReal 2 g x + partialDerivReal 2 f x * g x)) μHs3 :=
          ((hnc_c.mul ((hf.2.1.continuous.mul (hg.partialDerivReal 2).2.1.continuous).add
            ((hf.partialDerivReal 2).2.1.continuous.mul
              hg.2.1.continuous))).integrable_of_hasCompactSupport
            ((hf.1.mul_right.add hg.1.mul_left).mul_left)).integrableOn
        have hi2 : Integrable (fun x ↦ f x * (g x * normalCutoffDeriv1D ε (x 2))) μHs3 :=
          (hf.2.1.continuous.mul (hg.2.1.continuous.mul hnd_c)).integrable_of_hasCompactSupport
            hf.1.mul_right |>.integrableOn
        change ∫ x in halfSpace3, partialDerivReal 2 w x = 0 at hw_zero
        rw [setIntegral_congr_fun isOpen_halfSpace3.measurableSet (fun x _ ↦ hrule x),
          integral_add hi1 hi2] at hw_zero
        linarith
      have htermL : ∀ {f g : Euclid3 → ℝ}, IsSmoothCompactSupportedOn Set.univ f →
          IsSmoothCompactSupportedOn Set.univ g →
          Integrable (fun x ↦ normalCutoff ε x *
            (f x * partialDerivReal 2 g x + partialDerivReal 2 f x * g x)) μHs3 :=
        fun {f g} hf hg ↦
          (hnc_c.mul ((hf.2.1.continuous.mul (hg.partialDerivReal 2).2.1.continuous).add
            ((hf.partialDerivReal 2).2.1.continuous.mul
              hg.2.1.continuous))).integrable_of_hasCompactSupport
            ((hf.1.mul_right.add hg.1.mul_left).mul_left) |>.integrableOn
      have htermR : ∀ {f g : Euclid3 → ℝ}, IsSmoothCompactSupportedOn Set.univ f →
          IsSmoothCompactSupportedOn Set.univ g →
          Integrable (fun x ↦ f x * (g x * normalCutoffDeriv1D ε (x 2))) μHs3 :=
        fun {f g} hf hg ↦
          (hf.2.1.continuous.mul (hg.2.1.continuous.mul hnd_c)).integrable_of_hasCompactSupport
            hf.1.mul_right |>.integrableOn
      have hL := integral_complex_split_hp
        (htermL hur hvr) (htermL hui hvi) (htermL hur hvi) (htermL hui hvr)
        (g := fun x ↦ (normalCutoff ε x : ℂ) *
          (useq n x * classicalGradScalar3C (vseq n) x 2 +
            classicalGradScalar3C (useq n) x 2 * vseq n x))
        fun x ↦ by
          rw [classicalGradScalar3C_re_im _ hv_cd, classicalGradScalar3C_re_im _ hu_cd]
          apply Complex.ext <;> simp <;> ring
      have hR := integral_complex_split_hp
        (htermR hur hvr) (htermR hui hvi) (htermR hur hvi) (htermR hui hvr)
        (g := fun x ↦ useq n x * (vseq n x * (normalCutoffDeriv1D ε (x 2) : ℂ)))
        fun x ↦ by apply Complex.ext <;> simp
      rw [hL, hR, hreal hur hvr, hreal hur hvi, hreal hui hvr, hreal hui hvi]; push_cast; ring
    have hw1_c : Continuous (fun x : Euclid3 ↦ (normalCutoff ε x : ℂ)) :=
      Complex.continuous_ofReal.comp hnc_c
    have hw1_bd : ∀ x : Euclid3, ‖(normalCutoff ε x : ℂ)‖ ≤ 1 := fun x ↦ by
      rw [Complex.norm_real, Real.norm_eq_abs]; exact abs_normalCutoff_le_one ε x
    have hw2_c : Continuous (fun x : Euclid3 ↦ (normalCutoffDeriv1D ε (x 2) : ℂ)) :=
      Complex.continuous_ofReal.comp hnd_c
    have hw2_bd : ∀ x : Euclid3, ‖(normalCutoffDeriv1D ε (x 2) : ℂ)‖ ≤ (2 / ε) * L := fun x ↦ by
      rw [Complex.norm_real, Real.norm_of_nonneg (normalCutoffDeriv1D_nonneg hε _)]
      exact norm_normalCutoffDeriv1D_le hε hL (x 2)
    have hmem_nc : ∀ {g : Euclid3 → ℂ}, MemLp g (pQ3 2) μHs3 →
        MemLp (fun x ↦ g x * (normalCutoff ε x : ℂ)) (pQ3 2) μHs3 := fun {g} hg ↦ by
      have h2 : pQ3 2 = 2 := pQ3_two
      rw [h2] at hg ⊢
      exact hg.mono (hg.aestronglyMeasurable.mul hw1_c.aestronglyMeasurable)
        (Eventually.of_forall fun x ↦ by
          rw [norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) (hw1_bd x))
    have hL1 := tendsto_integral_mul_w12_hp zero_le_one hw1_c hw1_bd
      (fun n ↦ (memLp_cc_univ_two (hu_cc n)).1) (fun n ↦ (memLp_cc_univ_two (hv_cc n)).2 2)
      hu (memLp_proj 2 hDv) hu_lim (hDv_lim 2)
    have hL2 := tendsto_integral_mul_w12_hp zero_le_one hw1_c hw1_bd
      (fun n ↦ (memLp_cc_univ_two (hu_cc n)).2 2) (fun n ↦ (memLp_cc_univ_two (hv_cc n)).1)
      (memLp_proj 2 hDu) hv (hDu_lim 2) hv_lim
    have hR := (tendsto_integral_mul_w12_hp (by positivity) hw2_c hw2_bd
      (fun n ↦ (memLp_cc_univ_two (hu_cc n)).1) (fun n ↦ (memLp_cc_univ_two (hv_cc n)).1)
      hu hv hu_lim hv_lim).neg
    have hL_tot : Tendsto (fun n ↦ ∫ x in halfSpace3, (normalCutoff ε x : ℂ) *
          (useq n x * classicalGradScalar3C (vseq n) x 2 +
            classicalGradScalar3C (useq n) x 2 * vseq n x)) atTop
        (𝓝 (∫ x in halfSpace3, (normalCutoff ε x : ℂ) * (u x * Dv x 2 + Du x 2 * v x))) := by
      have hadd := hL1.add hL2
      have hlim_eq : (∫ x in halfSpace3, u x * (Dv x 2 * (normalCutoff ε x : ℂ))) +
          (∫ x in halfSpace3, Du x 2 * (v x * (normalCutoff ε x : ℂ))) =
          ∫ x in halfSpace3, (normalCutoff ε x : ℂ) * (u x * Dv x 2 + Du x 2 * v x) := by
        rw [← integral_add (integrable_mul_of_memLp_two_hl hu (hmem_nc (memLp_proj 2 hDv)))
          (integrable_mul_of_memLp_two_hl (memLp_proj 2 hDu) (hmem_nc hv))]
        refine setIntegral_congr_fun isOpen_halfSpace3.measurableSet fun x _ ↦ by ring
      rw [hlim_eq] at hadd
      refine hadd.congr fun n ↦ ?_
      rw [← integral_add
        (integrable_mul_of_memLp_two_hl (memLp_cc_univ_two (hu_cc n)).1
          (hmem_nc ((memLp_cc_univ_two (hv_cc n)).2 2)))
        (integrable_mul_of_memLp_two_hl ((memLp_cc_univ_two (hu_cc n)).2 2)
          (hmem_nc (memLp_cc_univ_two (hv_cc n)).1))]
      refine setIntegral_congr_fun isOpen_halfSpace3.measurableSet fun x _ ↦ by ring
    exact tendsto_nhds_unique hL_tot (hR.congr fun n ↦ (hsmooth n).symm)
  have hint_sum : Integrable (fun x ↦ u x * Dv x 2 + Du x 2 * v x) μHs3 :=
    (integrable_mul_of_memLp_two_hl hu (memLp_proj 2 hDv)).add
      (integrable_mul_of_memLp_two_hl (memLp_proj 2 hDu) hv)
  have hLHS_tend : Tendsto (fun ε : ℝ ↦
      ∫ x in halfSpace3, (normalCutoff ε x : ℂ) * (u x * Dv x 2 + Du x 2 * v x))
      (𝓝[>] 0) (𝓝 (∫ x in halfSpace3, (u x * Dv x 2 + Du x 2 * v x))) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun x ↦ ‖u x * Dv x 2 + Du x 2 * v x‖)
      (Eventually.of_forall fun ε ↦
        (Complex.continuous_ofReal.comp
          (normalCutoff_contDiff ε).continuous).aestronglyMeasurable.mul
            hint_sum.aestronglyMeasurable)
      (Eventually.of_forall fun ε ↦ Eventually.of_forall fun x ↦ by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_of_le_one_left (norm_nonneg _) (abs_normalCutoff_le_one ε x))
      hint_sum.norm ?_
    filter_upwards [ae_restrict_mem isOpen_halfSpace3.measurableSet] with x hx
    have hx2 : 0 < x 2 := (mem_halfSpace3_iff x).mp hx
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hx2] with ε hε
    rw [normalCutoff_eq_one_of_ge hε.1 hε.2.le, Complex.ofReal_one, one_mul]
  have hRHS_tend : Tendsto (fun ε : ℝ ↦
      -∫ x in halfSpace3, u x * (v x * (normalCutoffDeriv1D ε (x 2) : ℂ)))
      (𝓝[>] 0) (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero'
      (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
      (by simpa only [mul_zero] using hvanish.const_mul (lpNorm u (pQ3 2) μHs3)))
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    rw [norm_neg]
    have hvw_mem : MemLp (fun x ↦ v x * (normalCutoffDeriv1D ε (x 2) : ℂ)) (pQ3 2) μHs3 := by
      have h2 : pQ3 2 = 2 := pQ3_two
      rw [h2]
      refine ((h2 ▸ hv).const_mul (((2 / ε) * L : ℝ) : ℂ)).mono
        (hv.aestronglyMeasurable.mul (Complex.continuous_ofReal.comp
          ((normalCutoffDeriv1D_contDiff ε).continuous.comp
            (EuclideanSpace.proj (2 : Fin 3)).continuous)).aestronglyMeasurable)
        (Eventually.of_forall fun x ↦ ?_)
      rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg (normalCutoffDeriv1D_nonneg hε _), Real.norm_of_nonneg (by positivity),
        mul_comm]
      exact mul_le_mul_of_nonneg_right (norm_normalCutoffDeriv1D_le hε hL (x 2)) (norm_nonneg _)
    exact norm_integral_mul_le_lpNorm_two_hp hu hvw_mem
  exact tendsto_nhds_unique hLHS_tend (hRHS_tend.congr' (by
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    exact (hε_eq ε hε).symm))

/-- Strip-vanishing criterion: if each horizontal slice `t > 0` satisfies
`∫⁻ x', ‖v(t, x')‖ₑ ^ 2 ≤ C * t ^ 2`, then `‖v * ∂₂ η_ε‖_{L²(ℝ³_+)} → 0` as `ε → 0+`. -/
lemma strip_vanish_of_slice_l2_le {v : Euclid3 → ℂ} (hv : AEStronglyMeasurable v μHs3)
    {C : ℝ} (hC : 0 ≤ C)
    (hslice : ∀ t > 0, ∫⁻ x' : Euc2, ‖v (prodToHalf3 (t, x'))‖ₑ ^ (2 : ℝ) ≤
      ENNReal.ofReal (C * t ^ 2)) :
    Tendsto (fun ε : ℝ ↦
      lpNorm (fun x ↦ v x * (normalCutoffDeriv1D ε (x 2) : ℂ)) (pQ3 2) μHs3)
      (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨L, hL⟩ := Real.smoothTransition.exists_forall_norm_deriv_le
  have hL_nn : 0 ≤ L := (norm_nonneg _).trans (hL 0)
  have h2 : pQ3 2 = 2 := pQ3_two
  have hbd : ∀ ε > 0,
      lpNorm (fun x ↦ v x * (normalCutoffDeriv1D ε (x 2) : ℂ)) (pQ3 2) μHs3 ≤
        Real.sqrt (2 * L ^ 2 * C * ε) := fun ε hε ↦ by
    have hmeas_v : AEStronglyMeasurable (fun x ↦ v x * (normalCutoffDeriv1D ε (x 2) : ℂ)) μHs3 :=
      hv.mul (Complex.continuous_ofReal.comp
        ((normalCutoffDeriv1D_contDiff ε).continuous.comp
          (EuclideanSpace.proj (2 : Fin 3)).continuous)).aestronglyMeasurable
    have hmeas_prod : AEStronglyMeasurable (fun z : ℝ × Euc2 ↦
        v (prodToHalf3 z) * (normalCutoffDeriv1D ε z.1 : ℂ)) (μHalf Euc2) :=
      (hv.comp_measurePreserving measurePreserving_prodToHalf3_hs).mul
        (Complex.continuous_ofReal.comp
          ((normalCutoffDeriv1D_contDiff ε).continuous.comp continuous_fst)).aestronglyMeasurable
    have hlint : ∫⁻ x in halfSpace3, ‖v x * (normalCutoffDeriv1D ε (x 2) : ℂ)‖ₑ ^ (2 : ℝ) ≤
        ENNReal.ofReal (2 * L ^ 2 * C * ε) := by
      rw [← measurePreserving_prodToHalf3_hs.lintegral_comp_emb measurableEmbedding_prodToHalf3_hp
        (fun x ↦ ‖v x * (normalCutoffDeriv1D ε (x 2) : ℂ)‖ₑ ^ (2 : ℝ))]
      have heq_f : (fun z : ℝ × Euc2 ↦
            ‖v (prodToHalf3 z) * (normalCutoffDeriv1D ε (prodToHalf3 z 2) : ℂ)‖ₑ ^ (2 : ℝ)) =
          fun z : ℝ × Euc2 ↦
            ‖v (prodToHalf3 z) * (normalCutoffDeriv1D ε z.1 : ℂ)‖ₑ ^ (2 : ℝ) := by
        ext ⟨t, x'⟩; rw [prodToHalf3_fst_hp]
      rw [μHalf] at hmeas_prod
      rw [heq_f, μHalf, lintegral_prod _ (hmeas_prod.eNorm.pow_const (2 : ℝ))]
      calc ∫⁻ t in Ioi (0 : ℝ), ∫⁻ x' : Euc2,
              ‖v (prodToHalf3 (t, x')) * (normalCutoffDeriv1D ε t : ℂ)‖ₑ ^ (2 : ℝ)
          = ∫⁻ t in Ioi (0 : ℝ),
              ENNReal.ofReal ((normalCutoffDeriv1D ε t) ^ 2) *
                ∫⁻ x' : Euc2, ‖v (prodToHalf3 (t, x'))‖ₑ ^ (2 : ℝ) := by
            refine setLIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
            have hfac : ∀ x' : Euc2,
                ‖v (prodToHalf3 (t, x')) * (normalCutoffDeriv1D ε t : ℂ)‖ₑ ^ (2 : ℝ) =
                  ENNReal.ofReal ((normalCutoffDeriv1D ε t) ^ 2) *
                    ‖v (prodToHalf3 (t, x'))‖ₑ ^ (2 : ℝ) := fun x' ↦ by
              rw [eNorm_mul, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2),
                mul_comm, ← ofReal_norm, Complex.norm_real,
                Real.norm_of_nonneg (normalCutoffDeriv1D_nonneg hε t),
                ENNReal.ofReal_rpow_of_nonneg (normalCutoffDeriv1D_nonneg hε t)
                  (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_two]
            simp_rw [hfac]
            rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        _ ≤ ∫⁻ t in Ioi (0 : ℝ), (Icc (ε / 2) ε).indicator
              (fun _ ↦ ENNReal.ofReal (4 * L ^ 2 * C)) t := by
            refine setLIntegral_mono_ae' measurableSet_Ioi (Eventually.of_forall fun t ht ↦ ?_)
            by_cases hmem : t ∈ Icc (ε / 2) ε
            · rw [indicator_of_mem hmem]
              calc ENNReal.ofReal ((normalCutoffDeriv1D ε t) ^ 2) *
                    ∫⁻ x' : Euc2, ‖v (prodToHalf3 (t, x'))‖ₑ ^ (2 : ℝ)
                  ≤ ENNReal.ofReal (((2 / ε) * L) ^ 2) * ENNReal.ofReal (C * t ^ 2) :=
                    mul_le_mul' (ENNReal.ofReal_le_ofReal
                      (pow_le_pow_left₀ (normalCutoffDeriv1D_nonneg hε t)
                        (norm_normalCutoffDeriv1D_le hε hL t) 2)) (hslice t ht)
                _ = ENNReal.ofReal ((((2 / ε) * L) ^ 2) * (C * t ^ 2)) :=
                    (ENNReal.ofReal_mul (by positivity)).symm
                _ ≤ ENNReal.ofReal (4 * L ^ 2 * C) := by
                    refine ENNReal.ofReal_le_ofReal ?_
                    have ht2 : t ^ 2 ≤ ε ^ 2 := pow_le_pow_left₀ (by linarith [hmem.1]) hmem.2 2
                    have heq : ((2 / ε) * L) ^ 2 * (C * ε ^ 2) = 4 * L ^ 2 * C := by
                      field_simp [hε.ne']; ring
                    calc ((2 / ε) * L) ^ 2 * (C * t ^ 2)
                        ≤ ((2 / ε) * L) ^ 2 * (C * ε ^ 2) := by gcongr
                      _ = 4 * L ^ 2 * C := heq
            · rw [indicator_of_notMem hmem]
              rw [mem_Icc, not_and_or, not_le, not_le] at hmem
              rcases hmem with h | h
              · rw [normalCutoffDeriv1D_eq_zero_of_lt_half hε h]; simp
              · rw [normalCutoffDeriv1D_eq_zero_of_gt hε h]; simp
        _ = ENNReal.ofReal (2 * L ^ 2 * C * ε) := by
            rw [lintegral_indicator measurableSet_Icc, Measure.restrict_restrict measurableSet_Icc]
            have hinter : Icc (ε / 2) ε ∩ Ioi (0 : ℝ) = Icc (ε / 2) ε :=
              inter_eq_left.mpr fun t ht ↦ lt_of_lt_of_le (by linarith) ht.1
            rw [hinter, setLIntegral_const, Real.volume_Icc, ← ENNReal.ofReal_mul (by positivity)]
            congr 1; ring
    simp only [lpNorm, h2, eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num : (2 : ℝ≥0∞) ≠ 0)
      ENNReal.ofNat_ne_top hmeas_v, ENNReal.toReal_ofNat]
    have h1 := ENNReal.rpow_le_rpow hlint (by norm_num : (0 : ℝ) ≤ 1 / 2)
    rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num : (0 : ℝ) ≤ 1 / 2),
      ← Real.sqrt_eq_rpow] at h1
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top h1).trans
      (le_of_eq (ENNReal.toReal_ofReal (Real.sqrt_nonneg _)))
  have hsqrt : Tendsto (fun ε : ℝ ↦ Real.sqrt (2 * L ^ 2 * C * ε)) (𝓝[>] 0) (𝓝 0) := by
    have hcont : Continuous (fun ε : ℝ ↦ Real.sqrt (2 * L ^ 2 * C * ε)) :=
      Real.continuous_sqrt.comp (continuous_const.mul continuous_id)
    exact (by simpa only [mul_zero, Real.sqrt_zero] using hcont.tendsto 0 :
      Tendsto (fun ε : ℝ ↦ Real.sqrt (2 * L ^ 2 * C * ε)) (𝓝 0) (𝓝 0)).mono_left nhdsWithin_le_nhds
  exact squeeze_zero' (Eventually.of_forall fun _ ↦ ENNReal.toReal_nonneg)
    (by filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε); exact hbd ε hε) hsqrt
private lemma integrable_norm_inv_mul_decay_euclid2 {n : ℕ} (hn : 4 ≤ n) :
    Integrable (fun ξ' : Euc2 ↦ ‖ξ'‖⁻¹ / (1 + ‖ξ'‖ ^ 2) ^ n) (volume : Measure Euc2) := by
  have hm : AEStronglyMeasurable (fun ξ' : Euc2 ↦ ‖ξ'‖⁻¹ / (1 + ‖ξ'‖ ^ 2) ^ n) volume :=
    ((continuous_norm.measurable.inv).div
      ((continuous_const.add (continuous_norm.pow 2)).pow n).measurable).aestronglyMeasurable
  have hball : IntegrableOn (fun ξ' : Euc2 ↦ ‖ξ'‖⁻¹ / (1 + ‖ξ'‖ ^ 2) ^ n)
      (ball (0 : Euc2) 1) volume := by
    have h1 : IntegrableOn (fun ξ' : Euc2 ↦ ‖ξ'‖ ^ (-1 : ℝ)) (ball (0 : Euc2) 1) volume :=
      TauCeti.integrableOn_norm_rpow_ball (by rw [finrank_euclideanSpace_fin]; norm_num)
    refine h1.mono' hm.restrict ?_
    filter_upwards [ae_restrict_mem measurableSet_ball] with ξ' _
    rw [Real.norm_of_nonneg (by positivity), Real.rpow_neg_one]
    exact div_le_self (by positivity) (one_le_pow₀ (by nlinarith [sq_nonneg ‖ξ'‖]))
  have hcompl : IntegrableOn (fun ξ' : Euc2 ↦ ‖ξ'‖⁻¹ / (1 + ‖ξ'‖ ^ 2) ^ n)
      (ball (0 : Euc2) 1)ᶜ volume := by
    refine (int_inv_pow_hp (n := n) (by omega)).integrableOn.mono'
      hm.restrict ?_
    filter_upwards [ae_restrict_mem measurableSet_ball.compl] with ξ' hξ'
    rw [Real.norm_of_nonneg (by positivity), div_eq_mul_inv]
    exact mul_le_of_le_one_left (by positivity)
      (inv_le_one_of_one_le₀ (by simpa [mem_ball_zero_iff, not_lt] using hξ'))
  exact integrableOn_univ.mp
    (by rw [← union_compl_self (ball (0 : Euc2) 1)]; exact hball.union hcompl)
private lemma norm_blTau_le_hp (k : Fin 2) (ξ' : Euc2) :
    ‖blTau k ξ'‖ ≤ 2 * Real.pi * ‖ξ'‖ := by
  rw [blTau_apply]
  simp only [norm_mul, Complex.norm_ofNat, Complex.norm_real, Complex.norm_I, mul_one,
    Real.norm_of_nonneg Real.pi_pos.le, Real.norm_eq_abs]
  have hk : |ξ' k| ≤ ‖ξ'‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le ξ' k
  nlinarith [Real.pi_pos]
private lemma measurable_blTau_hp (k : Fin 2) : Measurable (blTau k) := by
  rw [show blTau k = fun ξ' : Euc2 ↦ 2 * Real.pi * Complex.I * ((ξ' k : ℝ) : ℂ) from
    funext (blTau_apply k)]
  exact (continuous_const.mul (Complex.continuous_ofReal.comp
    (EuclideanSpace.proj k).continuous)).measurable

/-- Regularity of exponential-decay 2D Fourier lifts
`Φ(t, x') = invFourierFun (ξ' ↦ h ξ' * exp(-t * ρ ξ') * 𝓕(slice0_hp φ 0) ξ') x'`:
`Φ ∈ H^1(\mathbb{R}^3_+)` with explicit gradient multiplier `(blTau 0, blTau 1, -ρ)`. -/
theorem invFourier2D_exp_neg_props {h ρ : Euc2 → ℂ}
    (hh_meas : Measurable h) (hρ_meas : Measurable ρ)
    {M_h c_ρ C_ρ : ℝ} (hMh : 0 ≤ M_h) (hcρ : 0 < c_ρ) (hCρ : 0 ≤ C_ρ)
    (hh_bd : ∀ ξ' : Euc2, ξ' ≠ 0 → ‖h ξ'‖ ≤ M_h)
    (hρ_pos : ∀ ξ' : Euc2, ξ' ≠ 0 → 0 < (ρ ξ').re)
    (hρ_low : ∀ ξ' : Euc2, ξ' ≠ 0 → c_ρ * ‖ξ'‖ ≤ (ρ ξ').re)
    (hρ_up : ∀ ξ' : Euc2, ξ' ≠ 0 → ‖ρ ξ'‖ ≤ C_ρ * (1 + ‖ξ'‖))
    {φ : Euclid3 → ℝ} (hφ : IsSmoothCompactSupportedOn Set.univ φ) :
    let Φ : Euclid3 → ℂ := invFourier2D (fun t ξ' ↦ h ξ' * Complex.exp (-(t : ℂ) * ρ ξ')) φ
    let DΦ : Euclid3 → Vec3C := fun z ↦ WithLp.toLp 2 fun k : Fin 3 ↦
      match k with
      | ⟨0, _⟩ => invFourier2D (fun t ξ' ↦ blTau 0 ξ' * h ξ' * Complex.exp (-(t : ℂ) * ρ ξ')) φ z
      | ⟨1, _⟩ => invFourier2D (fun t ξ' ↦ blTau 1 ξ' * h ξ' * Complex.exp (-(t : ℂ) * ρ ξ')) φ z
      | ⟨2, _⟩ => invFourier2D (fun t ξ' ↦ -ρ ξ' * h ξ' * Complex.exp (-(t : ℂ) * ρ ξ')) φ z
    MemLp Φ (pQ3 2) μHs3 ∧ MemLp DΦ (pQ3 2) μHs3 ∧ HasWeakGradScalarOn halfSpace3 Φ DΦ := by
  intro Φ DΦ
  obtain ⟨Cφ, hCφ_nn, hφ_dec, _⟩ := slice0_decay_hp hφ
  have hF0_cont : Continuous (fun ξ' : Euc2 ↦ 𝓕 (slice0_hp φ 0) ξ') := by
    let S0 := horizSliceSchwartz (comp_prodToHalf3_props_hp hφ).1 (comp_prodToHalf3_props_hp hφ).2 0
    rw [show slice0_hp φ 0 = ⇑S0 from funext fun x' ↦ (horizSliceSchwartz_apply _ _ 0 x').symm,
      ← SchwartzMap.fourier_coe S0]; exact (𝓕 S0 : 𝓢(Euc2, ℂ)).continuous
  have hmem_lift : ∀ {a : Euc2 → ℂ} {Ca : ℝ}, 0 ≤ Ca → Measurable a →
      (∀ ξ' : Euc2, ξ' ≠ 0 → ‖a ξ'‖ ≤ Ca * (1 + ‖ξ'‖)) →
      MemLp (invFourier2D (fun t ξ' ↦ a ξ' * Complex.exp (-(t : ℂ) * ρ ξ')) φ) (pQ3 2) μHs3 :=
    fun {a Ca} hCa ha_meas ha_bd ↦ by
      have h2 : pQ3 2 = 2 := pQ3_two
      rw [h2]
      let g : ℝ × Euc2 → ℂ := fun p ↦
        a p.2 * Complex.exp (-(p.1 : ℂ) * ρ p.2) * 𝓕 (slice0_hp φ 0) p.2
      have hg_meas : Measurable g :=
        ((ha_meas.comp measurable_snd).mul (Complex.continuous_exp.measurable.comp
          ((Complex.continuous_ofReal.measurable.comp measurable_fst).neg.mul
            (hρ_meas.comp measurable_snd)))).mul (hF0_cont.measurable.comp measurable_snd)
      have hL_meas : StronglyMeasurable
          (invFourier2D (fun t ξ' ↦ a ξ' * Complex.exp (-(t : ℂ) * ρ ξ')) φ) := by
        have h1 : StronglyMeasurable (fun q : (ℝ × Euc2) × Euc2 ↦
            Complex.exp (2 * Real.pi * Complex.I * (⟪q.1.2, q.2⟫_ℝ : ℂ)) * g (q.1.1, q.2)) :=
          ((Complex.continuous_exp.comp (continuous_const.mul
            (Complex.continuous_ofReal.comp
              (continuous_inner.comp
                ((continuous_snd.comp continuous_fst).prodMk continuous_snd))))).measurable.mul
            (hg_meas.comp
              ((measurable_fst.comp measurable_fst).prodMk measurable_snd))).stronglyMeasurable
        have h3 : invFourier2D (fun t ξ' ↦ a ξ' * Complex.exp (-(t : ℂ) * ρ ξ')) φ =
            fun x ↦ invFourierFun (fun ξ' ↦ g ((half3ToProdEquiv x).1, ξ'))
              (half3ToProdEquiv x).2 := by
          ext x; simp [invFourier2D_apply, g, half3ToProd_fst, half3ToProdEquiv_apply]
        rw [h3]
        exact h1.integral_prod_right'.comp_measurable half3ToProdEquiv.continuous.measurable
      rw [memLp_iff, eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num : (2 : ℝ≥0∞) ≠ 0)
        ENNReal.ofNat_ne_top hL_meas.aestronglyMeasurable]
      refine ENNReal.rpow_lt_top_of_nonneg (by positivity) (ne_of_lt ?_)
      simp only [ENNReal.toReal_ofNat]
      have hLp_meas : AEMeasurable (fun z : ℝ × Euc2 ↦
          ‖invFourier2D (fun t ξ' ↦ a ξ' * Complex.exp (-(t : ℂ) * ρ ξ')) φ
            (prodToHalf3 z)‖ₑ ^ (2 : ℝ)) ((volume.restrict (Ioi (0 : ℝ))).prod volume) :=
        ((hL_meas.comp_measurable measurableEmbedding_prodToHalf3_hp.measurable).eNorm.pow_const
          (2 : ℝ)).aemeasurable
      rw [← measurePreserving_prodToHalf3_hs.lintegral_comp_emb measurableEmbedding_prodToHalf3_hp,
        μHalf, lintegral_prod _ hLp_meas]
      have hslice_eq : ∀ t > 0,
          (∫⁻ x' : Euc2,
              ‖invFourier2D (fun s ξ' ↦ a ξ' * Complex.exp (-(s : ℂ) * ρ ξ')) φ
                (prodToHalf3 (t, x'))‖ₑ ^ (2 : ℝ)) =
            ∫⁻ ξ' : Euc2, ‖g (t, ξ')‖ₑ ^ (2 : ℝ) := fun t ht ↦ by
        have hge : ∀ x' : Euc2, invFourier2D (fun s ξ' ↦ a ξ' * Complex.exp (-(s : ℂ) * ρ ξ')) φ
              (prodToHalf3 (t, x')) = invFourierFun (fun ξ' ↦ g (t, ξ')) x' := fun x' ↦ by
          simp [invFourier2D_apply, g, prodToHalf3_fst_hp, half3ToProd_prodToHalf3]
        simp_rw [hge]
        have hg_dom : ∀ ξ' : Euc2, ξ' ≠ 0 →
            ‖g (t, ξ')‖ ≤ (2 * Ca * Cφ) * ((1 + ‖ξ'‖ ^ 2) ^ 3)⁻¹ := fun ξ' hξ' ↦ by
          have hexp : ‖Complex.exp (-(t : ℂ) * ρ ξ')‖ ≤ 1 := by
            rw [Complex.norm_exp, show (-(t : ℂ) * ρ ξ').re = -(t * (ρ ξ').re) by simp]
            exact Real.exp_le_one_iff.mpr (by nlinarith [hρ_pos ξ' hξ'])
          have h1 : 1 + ‖ξ'‖ ≤ 2 * (1 + ‖ξ'‖ ^ 2) := by nlinarith [sq_nonneg (‖ξ'‖ - 1)]
          have hne : (1 + ‖ξ'‖ ^ 2) ≠ 0 := by positivity
          calc ‖g (t, ξ')‖
              = ‖a ξ'‖ * ‖Complex.exp (-(t : ℂ) * ρ ξ')‖ * ‖𝓕 (slice0_hp φ 0) ξ'‖ := by
                simp only [g, norm_mul]
            _ ≤ (Ca * (1 + ‖ξ'‖)) * 1 * (Cφ / (1 + ‖ξ'‖ ^ 2) ^ 4) := by
                gcongr
                · exact ha_bd ξ' hξ'
                · exact hφ_dec 0 ξ'
            _ ≤ (Ca * (2 * (1 + ‖ξ'‖ ^ 2))) * 1 * (Cφ / (1 + ‖ξ'‖ ^ 2) ^ 4) := by gcongr
            _ = (2 * Ca * Cφ) * ((1 + ‖ξ'‖ ^ 2) ^ 3)⁻¹ := by field_simp [hne]
        have hg1 : Integrable (fun ξ' ↦ g (t, ξ')) volume := by
          refine ((int_inv_pow_hp (n := 3) (by norm_num)).const_mul
            (2 * Ca * Cφ)).mono'
            (hg_meas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable ?_
          filter_upwards [Measure.ae_ne volume 0] with ξ' hξ'
          exact hg_dom ξ' hξ'
        have hg2 : MemLp (fun ξ' ↦ g (t, ξ')) 2 volume := by
          have hg_am : AEStronglyMeasurable (fun ξ' ↦ g (t, ξ')) volume :=
            (hg_meas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
          rw [memLp_iff, eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num : (2 : ℝ≥0∞) ≠ 0)
            ENNReal.ofNat_ne_top hg_am]
          refine ENNReal.rpow_lt_top_of_nonneg (by positivity) (ne_of_lt ?_)
          have hle : ∀ᵐ ξ' : Euc2 ∂volume, ‖g (t, ξ')‖ₑ ^ (2 : ℝ) ≤
              ENNReal.ofReal ((2 * Ca * Cφ) ^ 2 * ((1 + ‖ξ'‖ ^ 2) ^ 6)⁻¹) := by
            filter_upwards [Measure.ae_ne volume 0] with ξ' hξ'
            rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _)
              (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_two]
            refine ENNReal.ofReal_le_ofReal ?_
            have := pow_le_pow_left₀ (norm_nonneg _) (hg_dom ξ' hξ') 2
            simpa [mul_pow, inv_pow, ← pow_mul] using this
          exact (lintegral_mono_ae hle).trans_lt
            ((hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ ↦ by positivity)).mp
              ((int_inv_pow_hp (n := 6) (by norm_num)).const_mul
                _).hasFiniteIntegral)
        exact (plancherel_invFourier hg1 hg2).2
      rw [setLIntegral_congr_fun measurableSet_Ioi hslice_eq,
        lintegral_lintegral_swap (hg_meas.eNorm.pow_const (2 : ℝ)).aemeasurable]
      have hξ_le : ∀ᵐ ξ' : Euc2 ∂volume,
          (∫⁻ t in Ioi (0 : ℝ), ‖g (t, ξ')‖ₑ ^ (2 : ℝ)) ≤
            ENNReal.ofReal ((Ca ^ 2 * Cφ ^ 2 / c_ρ) *
              (‖ξ'‖⁻¹ / (1 + ‖ξ'‖ ^ 2) ^ 7)) := by
        filter_upwards [Measure.ae_ne volume 0] with ξ' hξ'
        have hfac : ∀ t : ℝ, ‖g (t, ξ')‖ₑ ^ (2 : ℝ) =
            ENNReal.ofReal ((‖a ξ'‖ ^ 2 * ‖𝓕 (slice0_hp φ 0) ξ'‖ ^ 2) *
              Real.exp (-(2 * (ρ ξ').re) * t)) := fun t ↦ by
          rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _)
            (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_two]
          congr 1
          simp only [g, norm_mul, Complex.norm_exp, mul_pow]
          have hre : (-(t : ℂ) * ρ ξ').re = -(t * (ρ ξ').re) := by simp
          rw [hre, ← Real.exp_nat_mul]; push_cast; ring_nf
        simp_rw [hfac]
        have hneg_r : -(2 * (ρ ξ').re) < 0 := by linarith [hρ_pos ξ' hξ']
        have hexp_int : IntegrableOn (fun t : ℝ ↦ Real.exp (-(2 * (ρ ξ').re) * t))
            (Ioi (0 : ℝ)) volume := integrableOn_exp_mul_Ioi hneg_r 0
        have hexp_val : ∫ t in Ioi (0 : ℝ), Real.exp (-(2 * (ρ ξ').re) * t) =
            (2 * (ρ ξ').re)⁻¹ := by
          simpa [Real.exp_zero, neg_inv] using integral_exp_mul_Ioi hneg_r 0
        rw [← ofReal_integral_eq_lintegral_ofReal (hexp_int.const_mul _)
          (Eventually.of_forall fun _ ↦ by positivity), integral_const_mul, hexp_val]
        refine ENNReal.ofReal_le_ofReal ?_
        have hF2 : ‖𝓕 (slice0_hp φ 0) ξ'‖ ^ 2 ≤ Cφ ^ 2 / (1 + ‖ξ'‖ ^ 2) ^ 8 := by
          have := pow_le_pow_left₀ (norm_nonneg _) (hφ_dec 0 ξ') 2
          simpa [div_pow, ← pow_mul] using this
        have ha2 : ‖a ξ'‖ ^ 2 ≤ 2 * Ca ^ 2 * (1 + ‖ξ'‖ ^ 2) := by
          have h1 := pow_le_pow_left₀ (norm_nonneg _) (ha_bd ξ' hξ') 2
          have h2' : (1 + ‖ξ'‖) ^ 2 ≤ 2 * (1 + ‖ξ'‖ ^ 2) := by nlinarith [sq_nonneg (‖ξ'‖ - 1)]
          calc ‖a ξ'‖ ^ 2 ≤ (Ca * (1 + ‖ξ'‖)) ^ 2 := h1
            _ = Ca ^ 2 * (1 + ‖ξ'‖) ^ 2 := mul_pow _ _ _
            _ ≤ Ca ^ 2 * (2 * (1 + ‖ξ'‖ ^ 2)) := by gcongr
            _ = 2 * Ca ^ 2 * (1 + ‖ξ'‖ ^ 2) := by ring
        have hr_inv : (2 * (ρ ξ').re)⁻¹ ≤ (2 * c_ρ * ‖ξ'‖)⁻¹ :=
          inv_anti₀ (by positivity) (by nlinarith [hρ_low ξ' hξ'])
        have hne : (1 + ‖ξ'‖ ^ 2) ≠ 0 := by positivity
        have hξn : ‖ξ'‖ ≠ 0 := norm_ne_zero_iff.mpr hξ'
        have hinv_nn : 0 ≤ (2 * (ρ ξ').re)⁻¹ := inv_nonneg.mpr (by linarith [hρ_pos ξ' hξ'])
        calc ‖a ξ'‖ ^ 2 * ‖𝓕 (slice0_hp φ 0) ξ'‖ ^ 2 * (2 * (ρ ξ').re)⁻¹
            ≤ (2 * Ca ^ 2 * (1 + ‖ξ'‖ ^ 2)) * (Cφ ^ 2 / (1 + ‖ξ'‖ ^ 2) ^ 8) *
                (2 * c_ρ * ‖ξ'‖)⁻¹ := by gcongr
          _ = (Ca ^ 2 * Cφ ^ 2 / c_ρ) * (‖ξ'‖⁻¹ / (1 + ‖ξ'‖ ^ 2) ^ 7) := by
              field_simp [hne, hξn, hcρ.ne']
      refine (lintegral_mono_ae hξ_le).trans_lt ?_
      exact (hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ ↦ by positivity)).mp
        ((integrable_norm_inv_mul_decay_euclid2 (n := 7) (by norm_num)).const_mul
          _).hasFiniteIntegral
  have htau_bd : ∀ (j : Fin 2) (ξ' : Euc2), ξ' ≠ 0 →
      ‖blTau j ξ' * h ξ'‖ ≤ (2 * Real.pi * M_h) * (1 + ‖ξ'‖) := fun j ξ' hξ' ↦ by
    calc ‖blTau j ξ' * h ξ'‖ = ‖blTau j ξ'‖ * ‖h ξ'‖ := norm_mul _ _
      _ ≤ (2 * Real.pi * ‖ξ'‖) * M_h :=
          mul_le_mul (norm_blTau_le_hp j ξ') (hh_bd ξ' hξ') (norm_nonneg _) (by positivity)
      _ ≤ (2 * Real.pi * M_h) * (1 + ‖ξ'‖) := by nlinarith [Real.pi_pos]
  have hΦ_mem : MemLp Φ (pQ3 2) μHs3 :=
    hmem_lift hMh hh_meas fun ξ' hξ' ↦
      (hh_bd ξ' hξ').trans (le_mul_of_one_le_right hMh (by linarith [norm_nonneg ξ']))
  have hDΦ_k_mem : ∀ k : Fin 3, MemLp (fun z ↦ DΦ z k) (pQ3 2) μHs3 := fun k ↦ by
    fin_cases k
    · exact hmem_lift (mul_nonneg (by positivity) hMh)
        ((measurable_blTau_hp 0).mul hh_meas) (htau_bd 0)
    · exact hmem_lift (mul_nonneg (by positivity) hMh)
        ((measurable_blTau_hp 1).mul hh_meas) (htau_bd 1)
    · refine hmem_lift (mul_nonneg hCρ hMh) (hρ_meas.neg.mul hh_meas) fun ξ' hξ' ↦ ?_
      calc ‖-ρ ξ' * h ξ'‖ = ‖ρ ξ'‖ * ‖h ξ'‖ := by rw [norm_mul, norm_neg]
        _ ≤ (C_ρ * (1 + ‖ξ'‖)) * M_h :=
            mul_le_mul (hρ_up ξ' hξ') (hh_bd ξ' hξ') (norm_nonneg _) (by positivity)
        _ = (C_ρ * M_h) * (1 + ‖ξ'‖) := by ring
  have hDΦ_mem : MemLp DΦ (pQ3 2) μHs3 := by
    have hsum : DΦ = fun z ↦
        (toSpanSingleton ℂ (EuclideanSpace.single (0 : Fin 3) (1 : ℂ))) (DΦ z 0) +
        (toSpanSingleton ℂ (EuclideanSpace.single (1 : Fin 3) (1 : ℂ))) (DΦ z 1) +
        (toSpanSingleton ℂ (EuclideanSpace.single (2 : Fin 3) (1 : ℂ))) (DΦ z 2) := by
      ext z k; fin_cases k <;> simp
    rw [hsum]
    exact (((toSpanSingleton ℂ _).comp_memLp' (hDΦ_k_mem 0)).add
      ((toSpanSingleton ℂ _).comp_memLp' (hDΦ_k_mem 1))).add
      ((toSpanSingleton ℂ _).comp_memLp' (hDΦ_k_mem 2))
  have hgrad : HasWeakGradScalarOn halfSpace3 Φ DΦ := fun k ↦
    hasComplexWeakDeriv_of_setIntegral_bt (q := 2) (by norm_num) hΦ_mem (hDΦ_k_mem k) fun ψ hψ ↦ by
    have hψ_univ : IsSmoothCompactSupportedOn Set.univ ψ := ⟨hψ.1, hψ.2.1, subset_univ _⟩
    have hswap : ∀ {a : Euc2 → ℂ} {Ca : ℝ} (hCa : 0 ≤ Ca) (ha_meas : Measurable a)
        (ha_bd : ∀ ξ' : Euc2, ξ' ≠ 0 → ‖a ξ'‖ ≤ Ca * (1 + ‖ξ'‖))
        {η : Euclid3 → ℝ} (hη : IsSmoothCompactSupportedOn halfSpace3 η),
        ∫ x in halfSpace3,
            invFourier2D (fun t ξ' ↦ a ξ' * Complex.exp (-(t : ℂ) * ρ ξ')) φ x * (η x : ℂ) =
          ∫ ξ' : Euc2, a ξ' * 𝓕 (slice0_hp φ 0) ξ' *
            ∫ t in Ioi (0 : ℝ), Complex.exp (-(t : ℂ) * ρ ξ') *
              ∫ x' : Euc2, Complex.exp (2 * Real.pi * Complex.I * (⟪x', ξ'⟫_ℝ : ℂ)) *
                (η (prodToHalf3 (t, x')) : ℂ) :=
      fun {a Ca} hCa ha_meas ha_bd {η} hη ↦ by
        rw [setIntegral_halfSpace3_eq_prod_hp]
        have hη_int : Integrable (fun z : ℝ × Euc2 ↦ ‖η (prodToHalf3 z)‖) (μHalf Euc2) :=
          measurePreserving_prodToHalf3_hs.integrable_comp_of_integrable
            (hη.2.1.continuous.integrable_of_hasCompactSupport hη.1).norm.integrableOn
        let K : (ℝ × Euc2) × Euc2 → ℂ := fun q ↦
          Complex.exp (2 * Real.pi * Complex.I * (⟪q.1.2, q.2⟫_ℝ : ℂ)) *
            (a q.2 * Complex.exp (-(q.1.1 : ℂ) * ρ q.2) * 𝓕 (slice0_hp φ 0) q.2) *
            (η (prodToHalf3 q.1) : ℂ)
        have hK_int : Integrable K ((μHalf Euc2).prod volume) := by
          have hη_cont : Continuous (fun z : ℝ × Euc2 ↦ (η (prodToHalf3 z) : ℂ)) := by
            rw [show (fun z : ℝ × Euc2 ↦ (η (prodToHalf3 z) : ℂ)) =
                fun z ↦ (η (half3ToProdEquiv.symm z) : ℂ) by
              ext z; rw [prodToHalf3_eq_symm_bt]]
            exact Complex.continuous_ofReal.comp
              (hη.2.1.continuous.comp half3ToProdEquiv.symm.continuous)
          have hK_meas : Measurable K :=
            (((Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
              (continuous_inner.comp
                ((continuous_snd.comp continuous_fst).prodMk continuous_snd))))).measurable.mul
              (((ha_meas.comp measurable_snd).mul (Complex.continuous_exp.measurable.comp
                ((Complex.continuous_ofReal.measurable.comp
                  (measurable_fst.comp measurable_fst)).neg.mul
                  (hρ_meas.comp measurable_snd)))).mul
                (hF0_cont.measurable.comp measurable_snd))).mul
              (hη_cont.measurable.comp measurable_fst))
          have hdom : Integrable (fun q : (ℝ × Euc2) × Euc2 ↦
              ‖η (prodToHalf3 q.1)‖ * (2 * Ca * Cφ * ((1 + ‖q.2‖ ^ 2) ^ 3)⁻¹))
              ((μHalf Euc2).prod volume) :=
            hη_int.mul_prod
              ((int_inv_pow_hp (n := 3) (by norm_num)).const_mul _)
          refine hdom.mono' hK_meas.aestronglyMeasurable ?_
          have hae1 : ∀ᵐ z ∂(μHalf Euc2), 0 < z.1 := by
            rw [μHalf]
            exact Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioi)
          have hae_p : ∀ᵐ q : (ℝ × Euc2) × Euc2 ∂((μHalf Euc2).prod volume),
              0 < q.1.1 ∧ q.2 ≠ 0 :=
            (Measure.quasiMeasurePreserving_fst.ae hae1).and
              (Measure.quasiMeasurePreserving_snd.ae (Measure.ae_ne volume 0))
          filter_upwards [hae_p] with ⟨⟨t, x'⟩, ξ'⟩ ⟨ht, hξ'⟩
          have hexp : ‖Complex.exp (-(t : ℂ) * ρ ξ')‖ ≤ 1 := by
            rw [Complex.norm_exp, show (-(t : ℂ) * ρ ξ').re = -(t * (ρ ξ').re) by simp]
            exact Real.exp_le_one_iff.mpr (by nlinarith [hρ_pos ξ' hξ'])
          have h1 : 1 + ‖ξ'‖ ≤ 2 * (1 + ‖ξ'‖ ^ 2) := by nlinarith [sq_nonneg (‖ξ'‖ - 1)]
          have hne : (1 + ‖ξ'‖ ^ 2) ≠ 0 := by positivity
          have hbd1 : Ca * Cφ * (1 + ‖ξ'‖) / (1 + ‖ξ'‖ ^ 2) ^ 4 ≤
              2 * Ca * Cφ * ((1 + ‖ξ'‖ ^ 2) ^ 3)⁻¹ := by
            rw [div_le_iff₀ (by positivity)]
            calc Ca * Cφ * (1 + ‖ξ'‖) ≤ Ca * Cφ * (2 * (1 + ‖ξ'‖ ^ 2)) := by gcongr
              _ = 2 * Ca * Cφ * ((1 + ‖ξ'‖ ^ 2) ^ 3)⁻¹ * (1 + ‖ξ'‖ ^ 2) ^ 4 := by
                  field_simp [hne]
          simp only [K, norm_mul, norm_exp_two_pi_I_inner, one_mul, Complex.norm_real]
          calc ‖a ξ'‖ * ‖Complex.exp (-(t : ℂ) * ρ ξ')‖ * ‖𝓕 (slice0_hp φ 0) ξ'‖ *
                ‖η (prodToHalf3 (t, x'))‖
              ≤ (Ca * (1 + ‖ξ'‖)) * 1 * (Cφ / (1 + ‖ξ'‖ ^ 2) ^ 4) *
                  ‖η (prodToHalf3 (t, x'))‖ := by
                gcongr
                · exact ha_bd ξ' hξ'
                · exact hφ_dec 0 ξ'
            _ = ‖η (prodToHalf3 (t, x'))‖ * (Ca * Cφ * (1 + ‖ξ'‖) / (1 + ‖ξ'‖ ^ 2) ^ 4) := by ring
            _ ≤ ‖η (prodToHalf3 (t, x'))‖ * (2 * Ca * Cφ * ((1 + ‖ξ'‖ ^ 2) ^ 3)⁻¹) := by gcongr
        have hLHS_eq : ∫ z, invFourier2D (fun t ξ' ↦ a ξ' * Complex.exp (-(t : ℂ) * ρ ξ')) φ
              (prodToHalf3 z) * (η (prodToHalf3 z) : ℂ) ∂(μHalf Euc2) =
            ∫ z, ∫ ξ' : Euc2, K (z, ξ') ∂volume ∂(μHalf Euc2) := by
          refine integral_congr_ae (Eventually.of_forall fun ⟨t, x'⟩ ↦ ?_)
          simp only [invFourier2D_apply, invFourierFun_apply, prodToHalf3_fst_hp,
            half3ToProd_prodToHalf3, K]
          rw [← integral_mul_const]
        rw [hLHS_eq, integral_integral_swap hK_int]
        refine integral_congr_ae ?_
        filter_upwards [Measure.ae_ne volume 0] with ξ' hξ'
        have hsub_int : Integrable (fun z : ℝ × Euc2 ↦
            Complex.exp (-(z.1 : ℂ) * ρ ξ') *
              (Complex.exp (2 * Real.pi * Complex.I * (⟪z.2, ξ'⟫_ℝ : ℂ)) *
                (η (prodToHalf3 z) : ℂ))) (μHalf Euc2) := by
          have hη_cont : Continuous (fun z : ℝ × Euc2 ↦ (η (prodToHalf3 z) : ℂ)) := by
            rw [show (fun z : ℝ × Euc2 ↦ (η (prodToHalf3 z) : ℂ)) =
                fun z ↦ (η (half3ToProdEquiv.symm z) : ℂ) from
              funext fun z ↦ by rw [prodToHalf3_eq_symm_bt]]
            exact Complex.continuous_ofReal.comp
              (hη.2.1.continuous.comp half3ToProdEquiv.symm.continuous)
          have hm1 : Continuous (fun z : ℝ × Euc2 ↦
              Complex.exp (-(z.1 : ℂ) * ρ ξ') *
                (Complex.exp (2 * Real.pi * Complex.I * (⟪z.2, ξ'⟫_ℝ : ℂ)) *
                  (η (prodToHalf3 z) : ℂ))) :=
            (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp continuous_fst).neg.mul
              continuous_const)).mul ((Complex.continuous_exp.comp (continuous_const.mul
              (Complex.continuous_ofReal.comp
                (continuous_inner.comp (continuous_snd.prodMk continuous_const))))).mul hη_cont)
          refine hη_int.mono' hm1.aestronglyMeasurable ?_
          rw [μHalf]
          filter_upwards [Measure.quasiMeasurePreserving_fst.ae
            (ae_restrict_mem measurableSet_Ioi)] with ⟨t, x'⟩ ht
          have ht' : 0 < t := ht
          have hexp : ‖Complex.exp (-(t : ℂ) * ρ ξ')‖ ≤ 1 := by
            rw [Complex.norm_exp, show (-(t : ℂ) * ρ ξ').re = -(t * (ρ ξ').re) by simp]
            exact Real.exp_le_one_iff.mpr (by nlinarith [ht', hρ_pos ξ' hξ'])
          rw [norm_mul, norm_mul, norm_exp_two_pi_I_inner, one_mul, Complex.norm_real]
          exact mul_le_of_le_one_left (norm_nonneg _) hexp
        have hpull : ∫ z, K (z, ξ') ∂(μHalf Euc2) = a ξ' * 𝓕 (slice0_hp φ 0) ξ' *
            ∫ z, Complex.exp (-(z.1 : ℂ) * ρ ξ') *
              (Complex.exp (2 * Real.pi * Complex.I * (⟪z.2, ξ'⟫_ℝ : ℂ)) *
                (η (prodToHalf3 z) : ℂ)) ∂(μHalf Euc2) := by
          rw [← integral_const_mul]
          refine integral_congr_ae (Eventually.of_forall fun z ↦ by simp only [K]; ring)
        rw [hpull, μHalf, integral_prod _ hsub_int]
        congr 1
        refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
        dsimp only; rw [integral_const_mul]
    have htang_step : ∀ j : Fin 2,
        ∫ x in halfSpace3, Φ x * (partialDerivReal j.castSucc ψ x : ℂ) =
          -∫ x in halfSpace3,
            invFourier2D (fun t ξ' ↦ blTau j ξ' * h ξ' * Complex.exp (-(t : ℂ) * ρ ξ')) φ x *
              (ψ x : ℂ) := fun j ↦ by
      rw [hswap hMh hh_meas
        (fun ξ' hξ' ↦
          (hh_bd ξ' hξ').trans (le_mul_of_one_le_right hMh (by linarith [norm_nonneg ξ'])))
        (hψ.partialDerivReal j.castSucc),
        hswap (a := fun ξ' ↦ blTau j ξ' * h ξ') (mul_nonneg (by positivity) hMh)
          ((measurable_blTau_hp j).mul hh_meas) (htau_bd j) hψ, ← integral_neg]
      refine integral_congr_ae (Eventually.of_forall fun ξ' ↦ ?_)
      have ht_eq : ∀ t : ℝ,
          ∫ x' : Euc2, Complex.exp (2 * Real.pi * Complex.I * (⟪x', ξ'⟫_ℝ : ℂ)) *
              (partialDerivReal j.castSucc ψ (prodToHalf3 (t, x')) : ℂ) =
            -(blTau j ξ') * ∫ x' : Euc2,
              Complex.exp (2 * Real.pi * Complex.I * (⟪x', ξ'⟫_ℝ : ℂ)) *
                (ψ (prodToHalf3 (t, x')) : ℂ) := fun t ↦ by
        have hF := fourier_slice0_partialDerivReal_hp j hψ_univ t (-ξ')
        have h1 : ∀ {η : Euclid3 → ℝ},
            ∫ x' : Euc2, Complex.exp (2 * Real.pi * Complex.I * (⟪x', ξ'⟫_ℝ : ℂ)) *
              (η (prodToHalf3 (t, x')) : ℂ) = 𝓕 (slice0_hp η t) (-ξ') := fun {η} ↦ by
          rw [Real.fourier_eq']
          refine integral_congr_ae (Eventually.of_forall fun x' ↦ ?_)
          simp only [slice0_hp, horizSlice_apply, Function.comp_apply, inner_neg_right, smul_eq_mul]
          congr 2; push_cast; ring
        rw [h1, h1, hF]
        have htn : blTau j (-ξ') = -blTau j ξ' := by rw [blTau_apply, blTau_apply]; simp
        rw [htn]
      simp_rw [ht_eq, show ∀ t : ℝ, Complex.exp (-(t : ℂ) * ρ ξ') * (-(blTau j ξ') *
          ∫ x' : Euc2, Complex.exp (2 * Real.pi * Complex.I * (⟪x', ξ'⟫_ℝ : ℂ)) *
            (ψ (prodToHalf3 (t, x')) : ℂ)) = -(blTau j ξ') * (Complex.exp (-(t : ℂ) * ρ ξ') *
          ∫ x' : Euc2, Complex.exp (2 * Real.pi * Complex.I * (⟪x', ξ'⟫_ℝ : ℂ)) *
            (ψ (prodToHalf3 (t, x')) : ℂ)) by intro t; ring, integral_const_mul]
      ring
    fin_cases k
    · exact htang_step 0
    · exact htang_step 1
    · change ∫ x in halfSpace3, Φ x * (partialDerivReal 2 ψ x : ℂ) =
        -∫ x in halfSpace3, DΦ x 2 * (ψ x : ℂ)
      rw [hswap hMh hh_meas
        (fun ξ' hξ' ↦
          (hh_bd ξ' hξ').trans (le_mul_of_one_le_right hMh (by linarith [norm_nonneg ξ'])))
        (hψ.partialDerivReal 2)]
      have hR := hswap (a := fun ξ' ↦ -ρ ξ' * h ξ') (mul_nonneg hCρ hMh)
        (hρ_meas.neg.mul hh_meas)
        (fun ξ' hξ' ↦ by
          calc ‖-ρ ξ' * h ξ'‖ = ‖ρ ξ'‖ * ‖h ξ'‖ := by rw [norm_mul, norm_neg]
            _ ≤ (C_ρ * (1 + ‖ξ'‖)) * M_h :=
                mul_le_mul (hρ_up ξ' hξ') (hh_bd ξ' hξ') (norm_nonneg _) (by positivity)
            _ = (C_ρ * M_h) * (1 + ‖ξ'‖) := by ring) hψ
      change _ = -∫ x in halfSpace3,
        invFourier2D (fun t ξ' ↦ -ρ ξ' * h ξ' * Complex.exp (-(t : ℂ) * ρ ξ')) φ x * (ψ x : ℂ)
      rw [hR, ← integral_neg]
      refine integral_congr_ae (Eventually.of_forall fun ξ' ↦ ?_)
      obtain ⟨R, hR_ball⟩ := hψ.1.isCompact.isBounded.subset_closedBall (0 : Euclid3)
      let R' : ℝ := max R 0 + 1
      have hR'_pos : 0 < R' := by positivity
      have hψ_supp_t : ∀ {η : Euclid3 → ℝ}, IsSmoothCompactSupportedOn halfSpace3 η →
          tsupport η ⊆ tsupport ψ → ∀ t : ℝ, t ∉ Icc (0 : ℝ) R' →
          ∀ x' : Euc2, η (prodToHalf3 (t, x')) = 0 := fun {η} _ hsub t ht x' ↦ by
        by_contra hne
        have hmem : prodToHalf3 (t, x') ∈ tsupport ψ := hsub (subset_tsupport _ hne)
        have hpos : 0 < t := by
          have hhs := hψ.2.2 hmem
          rw [mem_halfSpace3_iff, prodToHalf3_fst_hp] at hhs; exact hhs
        have hnr : ‖prodToHalf3 (t, x')‖ ≤ R := by
          simpa [mem_closedBall_zero_iff] using hR_ball hmem
        have ht_le : |t| ≤ ‖prodToHalf3 (t, x')‖ := by
          have := PiLp.norm_apply_le (prodToHalf3 (t, x')) (2 : Fin 3)
          simpa [prodToHalf3_fst_hp, Real.norm_eq_abs] using this
        exact ht ⟨hpos.le,
          (le_abs_self t).trans (ht_le.trans (hnr.trans ((le_max_left R 0).trans (by linarith))))⟩
      have hdψ_sub : tsupport (partialDerivReal 2 ψ) ⊆ tsupport ψ :=
        closure_minimal (fun y hy ↦ by
          by_contra h0
          have hev : ψ =ᶠ[𝓝 y] 0 := by
            filter_upwards [(isClosed_tsupport ψ).isOpen_compl.mem_nhds h0] with z hz
            exact image_eq_zero_of_notMem_tsupport hz
          exact hy (by rw [partialDerivReal_apply, hev.fderiv_eq]; simp))
          (isClosed_tsupport ψ)
      have hswap_t : ∀ {η : Euclid3 → ℝ} (hη : IsSmoothCompactSupportedOn halfSpace3 η),
          tsupport η ⊆ tsupport ψ →
          ∫ t in Ioi (0 : ℝ), Complex.exp (-(t : ℂ) * ρ ξ') *
              ∫ x' : Euc2, Complex.exp (2 * Real.pi * Complex.I * (⟪x', ξ'⟫_ℝ : ℂ)) *
                (η (prodToHalf3 (t, x')) : ℂ) =
            ∫ x' : Euc2, Complex.exp (2 * Real.pi * Complex.I * (⟪x', ξ'⟫_ℝ : ℂ)) *
              ∫ t in (0 : ℝ)..R', Complex.exp (-(t : ℂ) * ρ ξ') *
                (η (prodToHalf3 (t, x')) : ℂ) := fun {η} hη hsub ↦ by
        have hF_int : Integrable (fun z : ℝ × Euc2 ↦
            Complex.exp (-(z.1 : ℂ) * ρ ξ') *
              (Complex.exp (2 * Real.pi * Complex.I * (⟪z.2, ξ'⟫_ℝ : ℂ)) *
                (η (prodToHalf3 z) : ℂ)))
            ((volume.restrict (Ioi (0 : ℝ))).prod volume) := by
          have hη_cont : Continuous (fun z : ℝ × Euc2 ↦ (η (prodToHalf3 z) : ℂ)) := by
            rw [show (fun z : ℝ × Euc2 ↦ (η (prodToHalf3 z) : ℂ)) =
                fun z ↦ (η (half3ToProdEquiv.symm z) : ℂ) by
              ext z; rw [prodToHalf3_eq_symm_bt]]
            exact Complex.continuous_ofReal.comp
              (hη.2.1.continuous.comp half3ToProdEquiv.symm.continuous)
          have hc : Continuous (fun z : ℝ × Euc2 ↦
              Complex.exp (-(z.1 : ℂ) * ρ ξ') *
                (Complex.exp (2 * Real.pi * Complex.I * (⟪z.2, ξ'⟫_ℝ : ℂ)) *
                  (η (prodToHalf3 z) : ℂ))) :=
            (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp continuous_fst).neg.mul
              continuous_const)).mul ((Complex.continuous_exp.comp (continuous_const.mul
              (Complex.continuous_ofReal.comp
                (continuous_inner.comp (continuous_snd.prodMk continuous_const))))).mul hη_cont)
          have hcsη : HasCompactSupport (fun z : ℝ × Euc2 ↦ (η (prodToHalf3 z) : ℂ)) := by
            rw [show (fun z : ℝ × Euc2 ↦ (η (prodToHalf3 z) : ℂ)) =
                fun z ↦ (η (half3ToProdEquiv.symm z) : ℂ) from
              funext fun z ↦ by rw [prodToHalf3_eq_symm_bt]]
            exact (hη.1.comp_left Complex.ofReal_zero).comp_homeomorph
              half3ToProdEquiv.symm.toHomeomorph
          exact (hc.integrable_of_hasCompactSupport
            (μ := (volume : Measure (ℝ × Euc2))) hcsη.mul_left.mul_left).mono_measure (by
            rw [Measure.volume_eq_prod]
            exact Measure.prod_mono Measure.restrict_le_self le_rfl)
        have h1 : (∫ t in Ioi (0 : ℝ), Complex.exp (-(t : ℂ) * ρ ξ') *
              ∫ x' : Euc2, Complex.exp (2 * Real.pi * Complex.I * (⟪x', ξ'⟫_ℝ : ℂ)) *
                (η (prodToHalf3 (t, x')) : ℂ)) =
            ∫ t in Ioi (0 : ℝ), ∫ x' : Euc2,
              Complex.exp (-(t : ℂ) * ρ ξ') *
                (Complex.exp (2 * Real.pi * Complex.I * (⟪x', ξ'⟫_ℝ : ℂ)) *
                  (η (prodToHalf3 (t, x')) : ℂ)) :=
          setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ (integral_const_mul _ _).symm
        rw [h1, integral_integral_swap hF_int]
        refine integral_congr_ae (Eventually.of_forall fun x' ↦ ?_)
        dsimp only
        have hpull : (∫ t in Ioi (0 : ℝ), Complex.exp (-(t : ℂ) * ρ ξ') *
              (Complex.exp (2 * Real.pi * Complex.I * (⟪x', ξ'⟫_ℝ : ℂ)) *
                (η (prodToHalf3 (t, x')) : ℂ))) =
            Complex.exp (2 * Real.pi * Complex.I * (⟪x', ξ'⟫_ℝ : ℂ)) *
              ∫ t in Ioi (0 : ℝ), Complex.exp (-(t : ℂ) * ρ ξ') *
                (η (prodToHalf3 (t, x')) : ℂ) := by
          rw [← integral_const_mul]
          refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by ring
        rw [hpull]
        congr 1
        rw [intervalIntegral.integral_of_le hR'_pos.le, setIntegral_congr_set Ioc_ae_eq_Icc,
          ← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Icc]
        refine integral_congr_ae ?_
        filter_upwards [Measure.ae_ne (volume : Measure ℝ) 0] with t ht0
        by_cases ht1 : t ∈ Icc (0 : ℝ) R'
        · rw [indicator_of_mem (lt_of_le_of_ne ht1.1 ht0.symm), indicator_of_mem ht1]
        · rw [indicator_of_notMem ht1]
          by_cases hpos : t ∈ Ioi (0 : ℝ)
          · rw [indicator_of_mem hpos, hψ_supp_t hη hsub t ht1 x', Complex.ofReal_zero, mul_zero]
          · rw [indicator_of_notMem hpos]
      dsimp only
      rw [hswap_t (hψ.partialDerivReal 2) hdψ_sub, hswap_t hψ subset_rfl]
      have h1d : ∀ x' : Euc2,
          ∫ t in (0 : ℝ)..R', Complex.exp (-(t : ℂ) * ρ ξ') *
              (partialDerivReal 2 ψ (prodToHalf3 (t, x')) : ℂ) =
            ρ ξ' * ∫ t in (0 : ℝ)..R', Complex.exp (-(t : ℂ) * ρ ξ') *
              (ψ (prodToHalf3 (t, x')) : ℂ) := fun x' ↦ by
        have hu_d : ∀ t ∈ uIcc (0 : ℝ) R',
            HasDerivAt (fun s : ℝ ↦ Complex.exp (-(s : ℂ) * ρ ξ'))
              (-ρ ξ' * Complex.exp (-(t : ℂ) * ρ ξ')) t := fun t _ ↦ by
          have h1 : HasDerivAt (fun s : ℝ ↦ -(s : ℂ) * ρ ξ') (-ρ ξ') t := by
            simpa using ((Complex.ofRealCLM.hasDerivAt (x := t)).neg.mul_const (ρ ξ'))
          simpa [mul_comm] using h1.cexp
        have hv_d : ∀ t ∈ uIcc (0 : ℝ) R',
            HasDerivAt (fun s : ℝ ↦ (ψ (prodToHalf3 (s, x')) : ℂ))
              (partialDerivReal 2 ψ (prodToHalf3 (t, x')) : ℂ) t := fun t _ ↦ by
          have hlin : HasDerivAt (fun s : ℝ ↦ prodToHalf3 (s, x'))
              (EuclideanSpace.single 2 1) t := by
            have heq : (fun s : ℝ ↦ prodToHalf3 (s, x')) =
                fun s : ℝ ↦ s • EuclideanSpace.single (2 : Fin 3) 1 + prodToHalf3 (0, x') := by
              ext s; rw [← prodToHalf3_norm_unit_bt, prodToHalf3_eq_symm_bt, ← map_smul, ← map_add]
              simp
            rw [heq]
            simpa using ((hasDerivAt_id t).smul_const
              (EuclideanSpace.single (2 : Fin 3) (1 : ℝ))).add_const (prodToHalf3 (0, x'))
          rw [partialDerivReal_apply]
          exact Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t
            ((hψ.2.1.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t hlin)
        have hcu' : IntervalIntegrable (fun t : ℝ ↦ -ρ ξ' * Complex.exp (-(t : ℂ) * ρ ξ'))
            volume 0 R' :=
          (continuous_const.mul (Complex.continuous_exp.comp
            ((Complex.continuous_ofReal.neg).mul continuous_const))).intervalIntegrable 0 R'
        have hcv' : IntervalIntegrable
            (fun t : ℝ ↦ (partialDerivReal 2 ψ (prodToHalf3 (t, x')) : ℂ)) volume 0 R' := by
          rw [show (fun t : ℝ ↦ (partialDerivReal 2 ψ (prodToHalf3 (t, x')) : ℂ)) =
              fun t ↦ (partialDerivReal 2 ψ (half3ToProdEquiv.symm (t, x')) : ℂ) by
            ext t; rw [prodToHalf3_eq_symm_bt]]
          exact (Complex.continuous_ofReal.comp ((hψ.partialDerivReal 2).2.1.continuous.comp
            (half3ToProdEquiv.symm.continuous.comp
              (continuous_id.prodMk continuous_const)))).intervalIntegrable 0 R'
        have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu_d hv_d hcu' hcv'
        have hψ0 : ψ (prodToHalf3 (0, x')) = 0 := by
          by_contra hne
          have hhs := hψ.2.2 (subset_tsupport _ hne)
          rw [mem_halfSpace3_iff, prodToHalf3_fst_hp] at hhs
          exact lt_irrefl 0 hhs
        have hψR : ψ (prodToHalf3 (R', x')) = 0 := by
          by_contra hne
          have hnr : ‖prodToHalf3 (R', x')‖ ≤ R := by
            simpa [mem_closedBall_zero_iff] using hR_ball (subset_tsupport _ hne)
          have hle : R' ≤ ‖prodToHalf3 (R', x')‖ := by
            have := PiLp.norm_apply_le (prodToHalf3 (R', x')) (2 : Fin 3)
            simpa [prodToHalf3_fst_hp, Real.norm_of_nonneg hR'_pos.le] using this
          linarith [le_max_left R 0]
        rw [hψ0, hψR, Complex.ofReal_zero, mul_zero, mul_zero, sub_self, zero_sub] at hibp
        rw [hibp, show (fun t : ℝ ↦ -ρ ξ' * Complex.exp (-(t : ℂ) * ρ ξ') *
            (ψ (prodToHalf3 (t, x')) : ℂ)) = fun t : ℝ ↦ (-ρ ξ') *
            (Complex.exp (-(t : ℂ) * ρ ξ') * (ψ (prodToHalf3 (t, x')) : ℂ)) by ext t; ring,
          intervalIntegral.integral_const_mul]
        ring
      simp_rw [h1d, show ∀ x' : Euc2, Complex.exp (2 * Real.pi * Complex.I * (⟪x', ξ'⟫_ℝ : ℂ)) *
          (ρ ξ' * ∫ t in (0 : ℝ)..R', Complex.exp (-(t : ℂ) * ρ ξ') *
            (ψ (prodToHalf3 (t, x')) : ℂ)) = ρ ξ' *
          (Complex.exp (2 * Real.pi * Complex.I * (⟪x', ξ'⟫_ℝ : ℂ)) *
            ∫ t in (0 : ℝ)..R', Complex.exp (-(t : ℂ) * ρ ξ') *
              (ψ (prodToHalf3 (t, x')) : ℂ)) by intro x'; ring, integral_const_mul]
      ring
  exact ⟨hΦ_mem, hDΦ_mem, hgrad⟩
private lemma norm_exp_neg_sub_one_le_hp {z : ℂ} (hz : 0 ≤ z.re) :
    ‖Complex.exp (-z) - 1‖ ≤ ‖z‖ := by
  have hd : ∀ t ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun s : ℝ ↦ Complex.exp (-(s : ℂ) * z)) (-z * Complex.exp (-(t : ℂ) * z)) t :=
    fun t _ ↦ by
      have h1 : HasDerivAt (fun s : ℝ ↦ -(s : ℂ) * z) (-z) t := by
        simpa using ((Complex.ofRealCLM.hasDerivAt (x := t)).neg.mul_const z)
      simpa [mul_comm] using h1.cexp
  have hcont : IntervalIntegrable (fun t : ℝ ↦ -z * Complex.exp (-(t : ℂ) * z)) volume 0 1 :=
    (continuous_const.mul (Complex.continuous_exp.comp
      ((Complex.continuous_ofReal.neg).mul continuous_const))).intervalIntegrable 0 1
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hcont
  have hftc' : ∫ t in (0 : ℝ)..1, -z * Complex.exp (-(t : ℂ) * z) = Complex.exp (-z) - 1 := by
    simpa only [Complex.ofReal_one, Complex.ofReal_zero, neg_zero, zero_mul, Complex.exp_zero,
      neg_mul, one_mul] using hftc
  rw [← hftc']
  calc ‖∫ t in (0 : ℝ)..1, -z * Complex.exp (-(t : ℂ) * z)‖
      ≤ ∫ t in (0 : ℝ)..1, ‖-z * Complex.exp (-(t : ℂ) * z)‖ :=
        intervalIntegral.norm_integral_le_integral_norm zero_le_one
    _ ≤ ∫ _t in (0 : ℝ)..1, ‖z‖ := by
        refine intervalIntegral.integral_mono_on zero_le_one hcont.norm intervalIntegrable_const
          fun t ht ↦ ?_
        rw [norm_mul, norm_neg, Complex.norm_exp, show (-(t : ℂ) * z).re = -(t * z.re) by simp]
        exact mul_le_of_le_one_right (norm_nonneg _)
          (Real.exp_le_one_iff.mpr (by nlinarith [ht.1]))
    _ = ‖z‖ := by simp
private lemma invFourierFun_sub_hp {g₁ g₂ : Euc2 → ℂ}
    (hg₁ : Integrable g₁ (volume : Measure Euc2))
    (hg₂ : Integrable g₂ (volume : Measure Euc2)) (x' : Euc2) :
    invFourierFun g₁ x' - invFourierFun g₂ x' =
      invFourierFun (fun ξ' ↦ g₁ ξ' - g₂ ξ') x' := by
  have hmul : ∀ {g : Euc2 → ℂ}, Integrable g volume →
      Integrable (fun ξ' ↦ Complex.exp (2 * Real.pi * Complex.I * (⟪x', ξ'⟫_ℝ : ℂ)) * g ξ')
        volume := fun {g} hg ↦
    hg.norm.mono' ((Complex.continuous_exp.comp (continuous_const.mul
      (Complex.continuous_ofReal.comp (innerSL ℝ x').continuous))).aestronglyMeasurable.mul
      hg.aestronglyMeasurable)
      (Eventually.of_forall fun ξ' ↦ by rw [norm_mul, norm_exp_two_pi_I_inner, one_mul])
  rw [invFourierFun_apply, invFourierFun_apply, invFourierFun_apply,
    ← integral_sub (hmul hg₁) (hmul hg₂)]
  refine integral_congr_ae (Eventually.of_forall fun ξ' ↦ by ring)
private lemma integrable_memLp_exp_neg_hp {h ρ : Euc2 → ℂ} (hh_meas : Measurable h)
    (hρ_meas : Measurable ρ) {M_h : ℝ} (hMh : 0 ≤ M_h)
    (hh_bd : ∀ ξ' : Euc2, ξ' ≠ 0 → ‖h ξ'‖ ≤ M_h)
    (hρ_pos : ∀ ξ' : Euc2, ξ' ≠ 0 → 0 ≤ (ρ ξ').re)
    {φ : Euclid3 → ℝ} (hφ : IsSmoothCompactSupportedOn Set.univ φ) {t : ℝ} (ht : 0 < t) :
    Integrable (fun ξ' ↦ h ξ' * Complex.exp (-(t : ℂ) * ρ ξ') * 𝓕 (slice0_hp φ 0) ξ') volume ∧
      MemLp (fun ξ' ↦ h ξ' * Complex.exp (-(t : ℂ) * ρ ξ') * 𝓕 (slice0_hp φ 0) ξ') 2 volume := by
  obtain ⟨Cφ, hCφ_nn, hφ_dec, _⟩ := slice0_decay_hp hφ
  have hF0_cont : Continuous (fun ξ' : Euc2 ↦ 𝓕 (slice0_hp φ 0) ξ') := by
    let S0 := horizSliceSchwartz (comp_prodToHalf3_props_hp hφ).1 (comp_prodToHalf3_props_hp hφ).2 0
    rw [show slice0_hp φ 0 = ⇑S0 from funext fun x' ↦ (horizSliceSchwartz_apply _ _ 0 x').symm,
      ← SchwartzMap.fourier_coe S0]; exact (𝓕 S0 : 𝓢(Euc2, ℂ)).continuous
  have hm : Measurable (fun ξ' ↦ h ξ' * Complex.exp (-(t : ℂ) * ρ ξ') * 𝓕 (slice0_hp φ 0) ξ') :=
    (hh_meas.mul (Complex.continuous_exp.measurable.comp (measurable_const.mul hρ_meas))).mul
      hF0_cont.measurable
  have hbd : ∀ ξ' ≠ 0, ‖h ξ' * Complex.exp (-(t : ℂ) * ρ ξ') * 𝓕 (slice0_hp φ 0) ξ'‖ ≤
      M_h * Cφ * ((1 + ‖ξ'‖ ^ 2) ^ 4)⁻¹ := fun ξ' hξ' ↦ by
    have hexp : ‖Complex.exp (-(t : ℂ) * ρ ξ')‖ ≤ 1 := by
      rw [Complex.norm_exp, show (-(t : ℂ) * ρ ξ').re = -(t * (ρ ξ').re) by simp]
      exact Real.exp_le_one_iff.mpr (by nlinarith [hρ_pos ξ' hξ'])
    rw [norm_mul, norm_mul]
    calc ‖h ξ'‖ * ‖Complex.exp (-(t : ℂ) * ρ ξ')‖ * ‖𝓕 (slice0_hp φ 0) ξ'‖
        ≤ M_h * 1 * (Cφ / (1 + ‖ξ'‖ ^ 2) ^ 4) := by gcongr; exacts [hh_bd ξ' hξ', hφ_dec 0 ξ']
      _ = M_h * Cφ * ((1 + ‖ξ'‖ ^ 2) ^ 4)⁻¹ := by ring
  refine ⟨((int_inv_pow_hp (n := 4) (by norm_num)).const_mul _).mono' hm.aestronglyMeasurable
    (by filter_upwards [Measure.ae_ne volume 0] with ξ' hξ'; exact hbd ξ' hξ'), ?_⟩
  rw [memLp_iff, eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num : (2 : ℝ≥0∞) ≠ 0)
    ENNReal.ofNat_ne_top hm.aestronglyMeasurable]
  refine ENNReal.rpow_lt_top_of_nonneg (by positivity) (ne_of_lt ?_)
  have hle : ∀ᵐ ξ' : Euc2 ∂volume,
      ‖h ξ' * Complex.exp (-(t : ℂ) * ρ ξ') * 𝓕 (slice0_hp φ 0) ξ'‖ₑ ^ (2 : ℝ) ≤
        ENNReal.ofReal ((M_h * Cφ) ^ 2 * ((1 + ‖ξ'‖ ^ 2) ^ 8)⁻¹) := by
    filter_upwards [Measure.ae_ne volume 0] with ξ' hξ'
    rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _)
      (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_two]
    refine ENNReal.ofReal_le_ofReal ?_
    simpa [mul_pow, inv_pow, ← pow_mul] using pow_le_pow_left₀ (norm_nonneg _) (hbd ξ' hξ') 2
  exact (lintegral_mono_ae hle).trans_lt
    ((hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ ↦ by positivity)).mp
      ((int_inv_pow_hp (n := 8) (by norm_num)).const_mul _).hasFiniteIntegral)

/-- Horizontal slice $L^2$ bound `∫⁻ x', ‖(Φ₁ - Φ₂)(t, x')‖ₑ ^ 2 ≤ C * t ^ 2` for two
exponential-decay `invFourier2D` lifts sharing the same boundary multiplier `h`. -/
lemma invFourier2D_exp_neg_sub_slice_l2_le {h ρ₁ ρ₂ : Euc2 → ℂ}
    (hh_meas : Measurable h) (hρ₁_meas : Measurable ρ₁) (hρ₂_meas : Measurable ρ₂)
    {M_h C_ρ : ℝ} (hMh : 0 ≤ M_h) (hCρ : 0 ≤ C_ρ)
    (hh_bd : ∀ ξ' : Euc2, ξ' ≠ 0 → ‖h ξ'‖ ≤ M_h)
    (hρ₁_pos : ∀ ξ' : Euc2, ξ' ≠ 0 → 0 ≤ (ρ₁ ξ').re)
    (hρ₂_pos : ∀ ξ' : Euc2, ξ' ≠ 0 → 0 ≤ (ρ₂ ξ').re)
    (hρ₁_up : ∀ ξ' : Euc2, ξ' ≠ 0 → ‖ρ₁ ξ'‖ ≤ C_ρ * (1 + ‖ξ'‖))
    (hρ₂_up : ∀ ξ' : Euc2, ξ' ≠ 0 → ‖ρ₂ ξ'‖ ≤ C_ρ * (1 + ‖ξ'‖))
    {φ : Euclid3 → ℝ} (hφ : IsSmoothCompactSupportedOn Set.univ φ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t > 0,
      ∫⁻ x' : Euc2,
        ‖invFourier2D (fun s ξ' ↦ h ξ' * Complex.exp (-(s : ℂ) * ρ₁ ξ')) φ (prodToHalf3 (t, x')) -
          invFourier2D (fun s ξ' ↦ h ξ' * Complex.exp (-(s : ℂ) * ρ₂ ξ')) φ
            (prodToHalf3 (t, x'))‖ₑ ^ (2 : ℝ) ≤ ENNReal.ofReal (C * t ^ 2) := by
  obtain ⟨Cφ, hCφ_nn, hφ_dec, _⟩ := slice0_decay_hp hφ
  let I : ℝ := ∫ ξ' : Euc2, ((1 + ‖ξ'‖ ^ 2) ^ 6)⁻¹
  have hI_int : Integrable (fun ξ' : Euc2 ↦ ((1 + ‖ξ'‖ ^ 2) ^ 6)⁻¹) volume :=
    int_inv_pow_hp (n := 6) (by norm_num)
  refine ⟨(4 * M_h * C_ρ * Cφ) ^ 2 * I, mul_nonneg (sq_nonneg _)
    (integral_nonneg fun _ ↦ by positivity), fun t ht ↦ ?_⟩
  let g₁ : Euc2 → ℂ := fun ξ' ↦ h ξ' * Complex.exp (-(t : ℂ) * ρ₁ ξ') * 𝓕 (slice0_hp φ 0) ξ'
  let g₂ : Euc2 → ℂ := fun ξ' ↦ h ξ' * Complex.exp (-(t : ℂ) * ρ₂ ξ') * 𝓕 (slice0_hp φ 0) ξ'
  obtain ⟨hg₁1, hg₁2⟩ := integrable_memLp_exp_neg_hp hh_meas hρ₁_meas hMh hh_bd hρ₁_pos hφ ht
  obtain ⟨hg₂1, hg₂2⟩ := integrable_memLp_exp_neg_hp hh_meas hρ₂_meas hMh hh_bd hρ₂_pos hφ ht
  have heq : ∀ x' : Euc2,
      invFourier2D (fun s ξ' ↦ h ξ' * Complex.exp (-(s : ℂ) * ρ₁ ξ')) φ (prodToHalf3 (t, x')) -
        invFourier2D (fun s ξ' ↦ h ξ' * Complex.exp (-(s : ℂ) * ρ₂ ξ')) φ (prodToHalf3 (t, x')) =
      invFourierFun (fun ξ' ↦ g₁ ξ' - g₂ ξ') x' := fun x' ↦ by
    simp only [invFourier2D_apply, prodToHalf3_fst_hp, half3ToProd_prodToHalf3]
    exact invFourierFun_sub_hp hg₁1 hg₂1 x'
  have hsub1 : Integrable (fun ξ' ↦ g₁ ξ' - g₂ ξ') volume := hg₁1.sub hg₂1
  have hsub2 : MemLp (fun ξ' ↦ g₁ ξ' - g₂ ξ') 2 volume := hg₁2.sub hg₂2
  simp_rw [heq]
  rw [(plancherel_invFourier hsub1 hsub2).2]
  have hle : ∀ᵐ ξ' : Euc2 ∂volume, ‖g₁ ξ' - g₂ ξ'‖ₑ ^ (2 : ℝ) ≤
      ENNReal.ofReal ((4 * M_h * C_ρ * Cφ) ^ 2 * t ^ 2 * ((1 + ‖ξ'‖ ^ 2) ^ 6)⁻¹) := by
    filter_upwards [Measure.ae_ne volume 0] with ξ' hξ'
    rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _)
      (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_two]
    refine ENNReal.ofReal_le_ofReal ?_
    have hdiff_exp : ‖Complex.exp (-(t : ℂ) * ρ₁ ξ') - Complex.exp (-(t : ℂ) * ρ₂ ξ')‖ ≤
        2 * C_ρ * t * (1 + ‖ξ'‖) := by
      have h1 : Complex.exp (-(t : ℂ) * ρ₁ ξ') - Complex.exp (-(t : ℂ) * ρ₂ ξ') =
          (Complex.exp (-((t : ℂ) * ρ₁ ξ')) - 1) - (Complex.exp (-((t : ℂ) * ρ₂ ξ')) - 1) := by
        simp only [neg_mul]; ring
      rw [h1]
      have hb1 := norm_exp_neg_sub_one_le_hp (z := (t : ℂ) * ρ₁ ξ')
        (by simp [mul_nonneg ht.le (hρ₁_pos ξ' hξ')])
      have hb2 := norm_exp_neg_sub_one_le_hp (z := (t : ℂ) * ρ₂ ξ')
        (by simp [mul_nonneg ht.le (hρ₂_pos ξ' hξ')])
      have hn1 : ‖(t : ℂ) * ρ₁ ξ'‖ ≤ t * (C_ρ * (1 + ‖ξ'‖)) := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.le]
        exact mul_le_mul_of_nonneg_left (hρ₁_up ξ' hξ') ht.le
      have hn2 : ‖(t : ℂ) * ρ₂ ξ'‖ ≤ t * (C_ρ * (1 + ‖ξ'‖)) := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.le]
        exact mul_le_mul_of_nonneg_left (hρ₂_up ξ' hξ') ht.le
      calc ‖(Complex.exp (-((t : ℂ) * ρ₁ ξ')) - 1) - (Complex.exp (-((t : ℂ) * ρ₂ ξ')) - 1)‖
          ≤ ‖Complex.exp (-((t : ℂ) * ρ₁ ξ')) - 1‖ + ‖Complex.exp (-((t : ℂ) * ρ₂ ξ')) - 1‖ :=
            norm_sub_le _ _
        _ ≤ t * (C_ρ * (1 + ‖ξ'‖)) + t * (C_ρ * (1 + ‖ξ'‖)) :=
            add_le_add (hb1.trans hn1) (hb2.trans hn2)
        _ = 2 * C_ρ * t * (1 + ‖ξ'‖) := by ring
    have hnorm : ‖g₁ ξ' - g₂ ξ'‖ ≤ (4 * M_h * C_ρ * Cφ) * t * ((1 + ‖ξ'‖ ^ 2) ^ 3)⁻¹ := by
      have hfac : g₁ ξ' - g₂ ξ' = h ξ' * (Complex.exp (-(t : ℂ) * ρ₁ ξ') -
          Complex.exp (-(t : ℂ) * ρ₂ ξ')) * 𝓕 (slice0_hp φ 0) ξ' := by simp only [g₁, g₂]; ring
      rw [hfac, norm_mul, norm_mul]
      have h1 : 1 + ‖ξ'‖ ≤ 2 * (1 + ‖ξ'‖ ^ 2) := by nlinarith [sq_nonneg (‖ξ'‖ - 1)]
      have hne : (1 + ‖ξ'‖ ^ 2) ≠ 0 := by positivity
      calc ‖h ξ'‖ * ‖Complex.exp (-(t : ℂ) * ρ₁ ξ') - Complex.exp (-(t : ℂ) * ρ₂ ξ')‖ *
            ‖𝓕 (slice0_hp φ 0) ξ'‖
          ≤ M_h * (2 * C_ρ * t * (1 + ‖ξ'‖)) * (Cφ / (1 + ‖ξ'‖ ^ 2) ^ 4) := by
            gcongr
            · exact hh_bd ξ' hξ'
            · exact hφ_dec 0 ξ'
        _ ≤ M_h * (2 * C_ρ * t * (2 * (1 + ‖ξ'‖ ^ 2))) * (Cφ / (1 + ‖ξ'‖ ^ 2) ^ 4) := by gcongr
        _ = (4 * M_h * C_ρ * Cφ) * t * ((1 + ‖ξ'‖ ^ 2) ^ 3)⁻¹ := by field_simp [hne]; ring
    simpa [mul_pow, inv_pow, ← pow_mul] using pow_le_pow_left₀ (norm_nonneg _) hnorm 2
  refine (lintegral_mono_ae hle).trans ?_
  rw [← ofReal_integral_eq_lintegral_ofReal (hI_int.const_mul _)
    (Eventually.of_forall fun _ ↦ by positivity), integral_const_mul]
  exact ENNReal.ofReal_le_ofReal (le_of_eq (by dsimp only [I]; ring))

/-- Horizontal slice $L^2$ bound `∫⁻ x', ‖Θ(t, x') - φ(t, x')‖ₑ ^ 2 ≤ C * t ^ 2` for
`Θ(t, x') = invFourier2D (s, ξ' ↦ exp(-s * ρ ξ')) φ (t, x')` and smooth compactly supported `φ`. -/
lemma invFourier2D_exp_neg_sub_phi_slice_l2_le {ρ : Euc2 → ℂ} (hρ_meas : Measurable ρ)
    {C_ρ : ℝ} (hCρ : 0 ≤ C_ρ)
    (hρ_pos : ∀ ξ' : Euc2, ξ' ≠ 0 → 0 ≤ (ρ ξ').re)
    (hρ_up : ∀ ξ' : Euc2, ξ' ≠ 0 → ‖ρ ξ'‖ ≤ C_ρ * (1 + ‖ξ'‖))
    {φ : Euclid3 → ℝ} (hφ : IsSmoothCompactSupportedOn Set.univ φ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t > 0,
      ∫⁻ x' : Euc2,
        ‖invFourier2D (fun s ξ' ↦ Complex.exp (-(s : ℂ) * ρ ξ')) φ (prodToHalf3 (t, x')) -
          (φ (prodToHalf3 (t, x')) : ℂ)‖ₑ ^ (2 : ℝ) ≤ ENNReal.ofReal (C * t ^ 2) := by
  obtain ⟨Cφ, hCφ_nn, hφ_dec, hφ_lip⟩ := slice0_decay_hp hφ
  let I : ℝ := ∫ ξ' : Euc2, ((1 + ‖ξ'‖ ^ 2) ^ 6)⁻¹
  have hI_int : Integrable (fun ξ' : Euc2 ↦ ((1 + ‖ξ'‖ ^ 2) ^ 6)⁻¹) volume :=
    int_inv_pow_hp (n := 6) (by norm_num)
  refine ⟨((2 * C_ρ + 1) * Cφ) ^ 2 * I, mul_nonneg (sq_nonneg _)
    (integral_nonneg fun _ ↦ by positivity), fun t ht ↦ ?_⟩
  let g₁ : Euc2 → ℂ := fun ξ' ↦ Complex.exp (-(t : ℂ) * ρ ξ') * 𝓕 (slice0_hp φ 0) ξ'
  let g₂ : Euc2 → ℂ := fun ξ' ↦ 𝓕 (slice0_hp φ t) ξ'
  obtain ⟨hg₁1, hg₁2⟩ := by
    have h := integrable_memLp_exp_neg_hp (h := fun _ ↦ (1 : ℂ)) measurable_const hρ_meas
      zero_le_one (fun _ _ ↦ by simp) hρ_pos hφ ht
    simpa only [one_mul] using h
  let St := horizSliceSchwartz (comp_prodToHalf3_props_hp hφ).1 (comp_prodToHalf3_props_hp hφ).2 t
  have hSt : slice0_hp φ t = ⇑St := funext fun x' ↦ (horizSliceSchwartz_apply _ _ t x').symm
  have hg₂_eq : g₂ = ⇑(𝓕 St : 𝓢(Euc2, ℂ)) := by
    dsimp only [g₂]; rw [hSt, ← SchwartzMap.fourier_coe St]
  have hg₂1 : Integrable g₂ volume := hg₂_eq ▸ (𝓕 St : 𝓢(Euc2, ℂ)).integrable
  have hg₂2 : MemLp g₂ 2 volume := hg₂_eq ▸ (𝓕 St : 𝓢(Euc2, ℂ)).memLp 2 volume
  have heq : ∀ x' : Euc2,
      invFourier2D (fun s ξ' ↦ Complex.exp (-(s : ℂ) * ρ ξ')) φ (prodToHalf3 (t, x')) -
        (φ (prodToHalf3 (t, x')) : ℂ) = invFourierFun (fun ξ' ↦ g₁ ξ' - g₂ ξ') x' := fun x' ↦ by
    change _ - horizSlice (φ ∘ prodToHalf3) t x' = _
    have hcp := comp_prodToHalf3_props_hp hφ
    rw [(invFourierFun_fourier_horizSlice hcp.1 hcp.2 t x').symm]
    simp only [invFourier2D_apply, prodToHalf3_fst_hp, half3ToProd_prodToHalf3]
    exact invFourierFun_sub_hp hg₁1 hg₂1 x'
  have hsub1 : Integrable (fun ξ' ↦ g₁ ξ' - g₂ ξ') volume := hg₁1.sub hg₂1
  have hsub2 : MemLp (fun ξ' ↦ g₁ ξ' - g₂ ξ') 2 volume := hg₁2.sub hg₂2
  simp_rw [heq]
  rw [(plancherel_invFourier hsub1 hsub2).2]
  have hle : ∀ᵐ ξ' : Euc2 ∂volume, ‖g₁ ξ' - g₂ ξ'‖ₑ ^ (2 : ℝ) ≤
      ENNReal.ofReal (((2 * C_ρ + 1) * Cφ) ^ 2 * t ^ 2 * ((1 + ‖ξ'‖ ^ 2) ^ 6)⁻¹) := by
    filter_upwards [Measure.ae_ne volume 0] with ξ' hξ'
    rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _)
      (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_two]
    refine ENNReal.ofReal_le_ofReal ?_
    have hsp : g₁ ξ' - g₂ ξ' = (Complex.exp (-((t : ℂ) * ρ ξ')) - 1) * 𝓕 (slice0_hp φ 0) ξ' +
        (𝓕 (slice0_hp φ 0) ξ' - 𝓕 (slice0_hp φ t) ξ') := by simp only [g₁, g₂, neg_mul]; ring
    have hb1 := norm_exp_neg_sub_one_le_hp (z := (t : ℂ) * ρ ξ')
      (by simp [mul_nonneg ht.le (hρ_pos ξ' hξ')])
    have hn1 : ‖(t : ℂ) * ρ ξ'‖ ≤ C_ρ * t * (1 + ‖ξ'‖) := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.le]
      calc t * ‖ρ ξ'‖ ≤ t * (C_ρ * (1 + ‖ξ'‖)) := mul_le_mul_of_nonneg_left (hρ_up ξ' hξ') ht.le
        _ = C_ρ * t * (1 + ‖ξ'‖) := by ring
    have h1 : 1 + ‖ξ'‖ ≤ 2 * (1 + ‖ξ'‖ ^ 2) := by nlinarith [sq_nonneg (‖ξ'‖ - 1)]
    have hne : (1 + ‖ξ'‖ ^ 2) ≠ 0 := by positivity
    have hnorm : ‖g₁ ξ' - g₂ ξ'‖ ≤ ((2 * C_ρ + 1) * Cφ) * t * ((1 + ‖ξ'‖ ^ 2) ^ 3)⁻¹ := by
      rw [hsp]
      have ht1 : ‖(Complex.exp (-((t : ℂ) * ρ ξ')) - 1) * 𝓕 (slice0_hp φ 0) ξ'‖ ≤
          (2 * C_ρ * Cφ) * t * ((1 + ‖ξ'‖ ^ 2) ^ 3)⁻¹ := by
        rw [norm_mul]
        calc ‖Complex.exp (-((t : ℂ) * ρ ξ')) - 1‖ * ‖𝓕 (slice0_hp φ 0) ξ'‖
            ≤ (C_ρ * t * (1 + ‖ξ'‖)) * (Cφ / (1 + ‖ξ'‖ ^ 2) ^ 4) :=
              mul_le_mul (hb1.trans hn1) (hφ_dec 0 ξ') (norm_nonneg _) (by positivity)
          _ ≤ (C_ρ * t * (2 * (1 + ‖ξ'‖ ^ 2))) * (Cφ / (1 + ‖ξ'‖ ^ 2) ^ 4) := by gcongr
          _ = (2 * C_ρ * Cφ) * t * ((1 + ‖ξ'‖ ^ 2) ^ 3)⁻¹ := by field_simp [hne]
      have ht2 : ‖𝓕 (slice0_hp φ 0) ξ' - 𝓕 (slice0_hp φ t) ξ'‖ ≤
          Cφ * t * ((1 + ‖ξ'‖ ^ 2) ^ 3)⁻¹ := by
        calc ‖𝓕 (slice0_hp φ 0) ξ' - 𝓕 (slice0_hp φ t) ξ'‖
            ≤ Cφ * |0 - t| / (1 + ‖ξ'‖ ^ 2) ^ 4 := hφ_lip 0 t ξ'
          _ = Cφ * t / (1 + ‖ξ'‖ ^ 2) ^ 4 := by rw [zero_sub, abs_neg, abs_of_pos ht]
          _ ≤ Cφ * t / (1 + ‖ξ'‖ ^ 2) ^ 3 :=
              div_le_div_of_nonneg_left (by positivity) (by positivity)
                (pow_le_pow_right₀ (by nlinarith [sq_nonneg ‖ξ'‖]) (by norm_num))
          _ = Cφ * t * ((1 + ‖ξ'‖ ^ 2) ^ 3)⁻¹ := by ring
      exact (norm_add_le _ _).trans (by linarith)
    simpa [mul_pow, inv_pow, ← pow_mul] using pow_le_pow_left₀ (norm_nonneg _) hnorm 2
  refine (lintegral_mono_ae hle).trans ?_
  rw [← ofReal_integral_eq_lintegral_ofReal (hI_int.const_mul _)
    (Eventually.of_forall fun _ ↦ by positivity), integral_const_mul]
  exact ENNReal.ofReal_le_ofReal (le_of_eq (by dsimp only [I]; ring))
end TauCeti.PDE
