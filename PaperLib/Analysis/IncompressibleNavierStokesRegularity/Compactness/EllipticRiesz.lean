module

public import PaperLib.Analysis.IncompressibleNavierStokesRegularity.Defs
public import Mathlib.Analysis.Convolution
public import TauCeti.Analysis.PDE.FundamentalSolution.Euclidean.Basic

import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import TauCeti.Analysis.Calculus.ContDiff.Convolution
import TauCeti.Analysis.Convolution.Young
import TauCeti.Analysis.PDE.FundamentalSolution.Euclidean.Distribution
import TauCeti.Analysis.PDE.FundamentalSolution.Euclidean.DistributionalLaplacian
import TauCeti.Analysis.PDE.FundamentalSolution.Euclidean.FourierMultiplier
import TauCeti.Analysis.PDE.FundamentalSolution.Euclidean.Potential
import TauCeti.Analysis.PDE.Regularity.Hessian.Lp
import TauCeti.Analysis.Sobolev.WeakDeriv.Basic
import TauCeti.Analysis.Sobolev.WeakDeriv.Classical

/-!
# Three-Dimensional Newtonian Potential Riesz and Young Estimates

Spatial elliptic estimates for the 3D Newtonian potential $G_3 \star \varphi$ at exponent
$p = 9/8$: Calderón–Zygmund $L^{9/8}$ bounds for second derivatives, local Young $L^{9/8}$ bounds
for first derivatives, smooth-mollifier associativity, and the distributional Poisson pairing
$\int p \Delta \theta = \int \langle f, \nabla \theta \rangle$ for
$p = \sum_j \partial_j (G_3 \star f_j)$.

## Main declarations
* `IncompressibleNavierStokes.exists_eLpNorm_fderiv_fderiv_newtonianKernel_convolution_le`
* `IncompressibleNavierStokes.fderiv_newtonianKernel_convolution_eq_fderiv_convolution`
* `IncompressibleNavierStokes.exists_eLpNorm_fderiv_newtonianKernel_convolution_ball_le`
* `IncompressibleNavierStokes.newtonianKernel_convolution_assoc`
* `IncompressibleNavierStokes.integral_divNewtonian_mul_laplacian_eq_integral_inner_gradient`
-/

@[expose] public section

noncomputable section

namespace IncompressibleNavierStokes

open ContinuousLinearMap EuclideanSpace MeasureTheory Metric Set Filter TopologicalSpace
open scoped ContDiff Convolution Distributions ENNReal Gradient Laplacian RealInnerProductSpace
  Topology

private lemma locallyIntegrable_comp_sub_left {f : Vec3 → ℝ} (hf : LocallyIntegrable f volume)
    (x : Vec3) : LocallyIntegrable (fun y ↦ f (x - y)) volume := by
  rw [locallyIntegrable_iff]
  intro K hK
  have hmp : MeasurePreserving (fun y : Vec3 ↦ x - y) volume volume := by
    have h := (measurePreserving_add_left (volume : Measure Vec3) x).comp
      (Measure.measurePreserving_neg (volume : Measure Vec3))
    convert h using 1
    funext y; exact sub_eq_add_neg x y
  have hpre : (fun y : Vec3 ↦ x - y) ⁻¹' ((Homeomorph.subLeft x) '' K) = K :=
    Set.preimage_image_eq K (Homeomorph.subLeft x).injective
  have hint := (hmp.integrableOn_comp_preimage (Homeomorph.subLeft x).measurableEmbedding).mpr
    (hf.integrableOn_isCompact (hK.image (Homeomorph.subLeft x).continuous))
  rwa [hpre] at hint

private lemma locallyIntegrable_comp_sub_right {f : Vec3 → ℝ} (hf : LocallyIntegrable f volume)
    (y : Vec3) : LocallyIntegrable (fun x ↦ f (x - y)) volume := by
  rw [locallyIntegrable_iff]
  intro K hK
  have hmp := measurePreserving_sub_right (volume : Measure Vec3) y
  have hpre : (fun x : Vec3 ↦ x - y) ⁻¹' ((Homeomorph.subRight y) '' K) = K :=
    Set.preimage_image_eq K (Homeomorph.subRight y).injective
  have hint := (hmp.integrableOn_comp_preimage (Homeomorph.subRight y).measurableEmbedding).mpr
    (hf.integrableOn_isCompact (hK.image (Homeomorph.subRight y).continuous))
  rwa [hpre] at hint

/-! ### Calderón–Zygmund $L^{9/8}$ estimate for second derivatives of $G_3 \star \varphi$ -/

private lemma newtonianKernel_convolution_ofReal {φ : Vec3 → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hc : HasCompactSupport φ) :
    TauCeti.newtonianKernel 3 ⋆ (fun x ↦ (φ x : ℂ)) =
      fun x ↦ ((TauCeti.newtonianKernel 3 ⋆ φ) x : ℂ) := by
  ext x
  change ∫ y, TauCeti.newtonianKernel 3 y • ((φ (x - y) : ℂ)) =
    Complex.ofRealCLM (∫ y, TauCeti.newtonianKernel 3 y • φ (x - y))
  have hint : Integrable (fun y ↦ TauCeti.newtonianKernel 3 y • φ (x - y)) volume := by
    have hcomp : HasCompactSupport (fun y ↦ φ (x - y)) :=
      hc.comp_homeomorph (Homeomorph.subLeft x)
    exact (TauCeti.locallyIntegrable_newtonianKernel 3).integrable_smul_right_of_hasCompactSupport
      (hφ.continuous.comp (continuous_const.sub continuous_id)) hcomp
  rw [← Complex.ofRealCLM.integral_comp_comm hint]
  refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
  simp [Complex.real_smul]

/-- Universal Calderón–Zygmund $L^{9/8}(\mathbb{R}^3)$ bound for coordinate second derivatives of
the 3D Newtonian potential $G_3 \star \varphi$ on smooth compactly supported scalar functions. -/
theorem exists_eLpNorm_fderiv_fderiv_newtonianKernel_convolution_le :
    ∃ C : ℝ, 0 < C ∧ ∀ (i j : Fin 3) (φ : Vec3 → ℝ),
      ContDiff ℝ ∞ φ → HasCompactSupport φ →
        eLpNorm (fun x ↦ fderiv ℝ (fun y ↦ fderiv ℝ (TauCeti.newtonianKernel 3 ⋆ φ) y
            (single j 1)) x (single i 1)) (ENNReal.ofReal (9 / 8)) volume ≤
          ENNReal.ofReal C * eLpNorm φ (ENNReal.ofReal (9 / 8)) volume := by
  have hp1 : (1 : ℝ≥0∞) < ENNReal.ofReal (9 / 8) := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_lt_ofReal_iff (by norm_num) |>.mpr (by norm_num)
  have hcz (i j : Fin 3) := TauCeti.exists_eLpNorm_fourierMultiplierCLM_hessianSymbolLp_le
    (F := ℂ) (n := 3) (by norm_num) (single i 1) (single j 1) hp1 ENNReal.ofReal_ne_top
  choose Cij hCij using hcz
  refine ⟨(∑ i : Fin 3, ∑ j : Fin 3, (Cij i j : ℝ)) + 1, by positivity,
    fun i j φ hφ hc ↦ ?_⟩
  let φc : Vec3 → ℂ := fun x ↦ (φ x : ℂ)
  have hφc_cd : ContDiff ℝ ∞ φc := Complex.ofRealCLM.contDiff.comp hφ
  have hφc_cs : HasCompactSupport φc := hc.comp_left (g := Complex.ofRealCLM) (map_zero _)
  have hmem2 : MemLp φc 2 volume :=
    hφc_cd.continuous.memLp_of_hasCompactSupport (μ := volume) (p := 2) hφc_cs
  have hmult := TauCeti.coeFn_fourierMultiplierCLM_hessianSymbolLp_toLp (F := ℂ) (n := 3)
    (by norm_num) hφc_cd hφc_cs (single i 1) (single j 1)
  have hbd := hCij i j (hmem2.toLp φc)
  have hu : ContDiff ℝ 2 (TauCeti.newtonianKernel 3 ⋆ φ) :=
    TauCeti.contDiff_newtonianKernel_convolution (hφ.of_le (by simp)) hc
  have hcomp_eq : TauCeti.newtonianKernel 3 ⋆ φc =
      Complex.ofRealCLM ∘ (TauCeti.newtonianKernel 3 ⋆ φ) :=
    newtonianKernel_convolution_ofReal hφ hc
  have hiter_eq : ∀ x,
      iteratedFDeriv ℝ 2 (TauCeti.newtonianKernel 3 ⋆ φc) x ![single i 1, single j 1] =
        (fderiv ℝ (fun y ↦ fderiv ℝ (TauCeti.newtonianKernel 3 ⋆ φ) y (single j 1)) x
          (single i 1) : ℂ) := fun x ↦ by
    have hfd1 : ∀ y, fderiv ℝ (TauCeti.newtonianKernel 3 ⋆ φc) y (single j 1) =
        Complex.ofRealCLM (fderiv ℝ (TauCeti.newtonianKernel 3 ⋆ φ) y (single j 1)) :=
      fun y ↦ by
        rw [hcomp_eq, (Complex.ofRealCLM.hasFDerivAt.comp y
          (hu.differentiable (by norm_num) y).hasFDerivAt).fderiv,
          ContinuousLinearMap.comp_apply]
    have hdiff1 : DifferentiableAt ℝ
        (fun y ↦ fderiv ℝ (TauCeti.newtonianKernel 3 ⋆ φ) y (single j 1)) x :=
      ((hu.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const).differentiable
        one_ne_zero x
    have hfd2 : fderiv ℝ
        (fun y ↦ fderiv ℝ (TauCeti.newtonianKernel 3 ⋆ φc) y (single j 1)) x
        (single i 1) = Complex.ofRealCLM
          (fderiv ℝ (fun y ↦ fderiv ℝ (TauCeti.newtonianKernel 3 ⋆ φ) y (single j 1)) x
            (single i 1)) := by
      have hfun : (fun y ↦ fderiv ℝ (TauCeti.newtonianKernel 3 ⋆ φc) y (single j 1)) =
          Complex.ofRealCLM ∘
            (fun y ↦ fderiv ℝ (TauCeti.newtonianKernel 3 ⋆ φ) y (single j 1)) :=
        funext hfd1
      rw [hfun, (Complex.ofRealCLM.hasFDerivAt.comp x hdiff1.hasFDerivAt).fderiv,
        ContinuousLinearMap.comp_apply]
    have huc : ContDiff ℝ 2 (TauCeti.newtonianKernel 3 ⋆ φc) :=
      TauCeti.contDiff_newtonianKernel_convolution (hφc_cd.of_le (by simp)) hφc_cs
    let ev : (Vec3 →L[ℝ] ℂ) →L[ℝ] ℂ := ContinuousLinearMap.apply ℝ ℂ (single j 1)
    have hfd_ev : HasFDerivAt
        (fun y ↦ fderiv ℝ (TauCeti.newtonianKernel 3 ⋆ φc) y (single j 1))
        (ev.comp (fderiv ℝ (fderiv ℝ (TauCeti.newtonianKernel 3 ⋆ φc)) x)) x :=
      ev.hasFDerivAt.comp x
        ((huc.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero x).hasFDerivAt
    have hev_eq := congrArg (fun L : Vec3 →L[ℝ] ℂ ↦ L (single i 1)) hfd_ev.fderiv
    rw [iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    exact hev_eq.symm.trans hfd2
  have hLHS_eq : eLpNorm (fun x ↦ fderiv ℝ
        (fun y ↦ fderiv ℝ (TauCeti.newtonianKernel 3 ⋆ φ) y (single j 1))
        x (single i 1)) (ENNReal.ofReal (9 / 8)) volume =
      eLpNorm (Lp.fourierMultiplierCLM ℂ
        (TauCeti.hessianSymbolLp (single i 1) (single j 1)) (hmem2.toLp φc))
        (ENNReal.ofReal (9 / 8)) volume := by
    rw [eLpNorm_congr_ae hmult]
    have hcont_l : Continuous (fun x ↦ fderiv ℝ (fun y ↦ fderiv ℝ
        (TauCeti.newtonianKernel 3 ⋆ φ) y (single j 1)) x (single i 1)) :=
      (((hu.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const).continuous_fderiv
        one_ne_zero).clm_apply continuous_const
    have hcont_r : Continuous (fun x ↦ -iteratedFDeriv ℝ 2
        (TauCeti.newtonianKernel 3 ⋆ φc) x ![single i 1, single j 1]) := by
      simp_rw [hiter_eq]
      exact (Complex.ofRealCLM.continuous.comp hcont_l).neg
    refine eLpNorm_congr_norm_ae hcont_l.aestronglyMeasurable hcont_r.aestronglyMeasurable
      (Eventually.of_forall fun x ↦ ?_)
    rw [norm_neg, hiter_eq x, Complex.norm_real]
  have hRHS_eq : eLpNorm (hmem2.toLp φc) (ENNReal.ofReal (9 / 8)) volume =
      eLpNorm φ (ENNReal.ofReal (9 / 8)) volume := by
    rw [eLpNorm_congr_ae hmem2.coeFn_toLp]
    refine eLpNorm_congr_norm_ae hφc_cd.continuous.aestronglyMeasurable
      hφ.continuous.aestronglyMeasurable (Eventually.of_forall fun x ↦ ?_)
    exact Complex.norm_real (φ x)
  have hC_le : (Cij i j : ℝ≥0∞) ≤ ENNReal.ofReal ((∑ i' : Fin 3, ∑ j' : Fin 3,
      (Cij i' j' : ℝ)) + 1) := by
    rw [← ENNReal.ofReal_coe_nnreal]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 : (Cij i j : ℝ) ≤ ∑ j' : Fin 3, (Cij i j' : ℝ) :=
      Finset.single_le_sum (fun _ _ ↦ NNReal.coe_nonneg _) (Finset.mem_univ j)
    have h2 : ∑ j' : Fin 3, (Cij i j' : ℝ) ≤
        ∑ i' : Fin 3, ∑ j' : Fin 3, (Cij i' j' : ℝ) :=
      Finset.single_le_sum (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ NNReal.coe_nonneg _)
        (Finset.mem_univ i)
    linarith
  rw [hLHS_eq, ← hRHS_eq]
  exact hbd.trans (mul_le_mul_of_nonneg_right hC_le zero_le)

/-! ### First derivative identity and local Young $L^{9/8}$ bound -/

/-- Directional derivative of $G_3 \star \varphi$ equals $(\partial_v G_3) \star \varphi$ for
smooth compactly supported $\varphi : \mathbb{R}^3 \to \mathbb{R}$. -/
theorem fderiv_newtonianKernel_convolution_eq_fderiv_convolution {φ : Vec3 → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (v x : Vec3) :
    fderiv ℝ (TauCeti.newtonianKernel 3 ⋆ φ) x v =
      ((fun y ↦ fderiv ℝ (TauCeti.newtonianKernel 3) y v) ⋆ φ) x := by
  rw [hc.fderiv_convolution_right_apply (lsmul ℝ ℝ)
    (TauCeti.locallyIntegrable_newtonianKernel 3) (hφ.of_le (by simp)) x v]
  change ∫ y, TauCeti.newtonianKernel 3 y * fderiv ℝ φ (x - y) v =
    ∫ y, fderiv ℝ (TauCeti.newtonianKernel 3) y v * φ (x - y)
  let g : Vec3 → ℝ := fun y ↦ φ (x - y)
  have hg_cd : ContDiff ℝ 1 g := (hφ.of_le (by simp)).comp (contDiff_const.sub contDiff_id)
  have hg_cs : HasCompactSupport g := hc.comp_homeomorph (Homeomorph.subLeft x)
  have hg_fd : ∀ y, fderiv ℝ g y v = -fderiv ℝ φ (x - y) v := fun y ↦ by
    have hd1 : HasFDerivAt (fun u : Vec3 ↦ x - u) (-ContinuousLinearMap.id ℝ Vec3) y :=
      (hasFDerivAt_id (𝕜 := ℝ) y).const_sub x
    have hd2 : HasFDerivAt φ (fderiv ℝ φ (x - y)) (x - y) :=
      ((hφ.of_le (by simp)).differentiable one_ne_zero (x - y)).hasFDerivAt
    have hcomp :
        HasFDerivAt g ((fderiv ℝ φ (x - y)).comp (-ContinuousLinearMap.id ℝ Vec3)) y :=
      hd2.comp y hd1
    simpa using congrArg (fun L : Vec3 →L[ℝ] ℝ ↦ L v) hcomp.fderiv
  have hibp := TauCeti.integral_newtonianKernel_mul_fderiv_eq_neg_fderiv_mul (n := 3)
    hg_cd hg_cs v
  simp_rw [hg_fd, mul_neg, integral_neg] at hibp
  exact neg_injective hibp

/-- Local Young $L^{9/8}(B_R)$ estimate for first derivatives of $G_3 \star \varphi$ when
$\mathrm{supp}\, \varphi \subseteq B_R$. -/
theorem exists_eLpNorm_fderiv_newtonianKernel_convolution_ball_le (R : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (v : Vec3), ‖v‖ = 1 → ∀ (φ : Vec3 → ℝ),
      ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ ball 0 R →
        eLpNorm (fun x ↦ fderiv ℝ (TauCeti.newtonianKernel 3 ⋆ φ) x v)
            (ENNReal.ofReal (9 / 8)) (volume.restrict (ball 0 R)) ≤
          ENNReal.ofReal C * eLpNorm φ (ENNReal.ofReal (9 / 8)) volume := by
  have hint_ball : IntegrableOn (fun y ↦ fderiv ℝ (TauCeti.newtonianKernel 3) y)
      (ball 0 (2 * R)) volume :=
    (LocallyIntegrable.integrableOn_isCompact
      (TauCeti.locallyIntegrable_fderiv_newtonianKernel 3)
      (isCompact_closedBall 0 (2 * R))).mono_set ball_subset_closedBall
  refine ⟨∫ y in ball 0 (2 * R), ‖fderiv ℝ (TauCeti.newtonianKernel 3) y‖,
    setIntegral_nonneg measurableSet_ball fun _ _ ↦ norm_nonneg _,
    fun v hv φ hφ hc hsub ↦ ?_⟩
  let K : Vec3 → ℝ :=
    (ball 0 (2 * R)).indicator (fun y ↦ fderiv ℝ (TauCeti.newtonianKernel 3) y v)
  have hK_int : Integrable K volume := by
    have h1 : IntegrableOn (fun y ↦ fderiv ℝ (TauCeti.newtonianKernel 3) y v)
        (ball 0 (2 * R)) volume :=
      (ContinuousLinearMap.apply ℝ ℝ v).integrable_comp hint_ball
    exact h1.integrable_indicator measurableSet_ball
  have hK_eLp : eLpNorm K 1 volume ≤
      ENNReal.ofReal (∫ y in ball 0 (2 * R), ‖fderiv ℝ (TauCeti.newtonianKernel 3) y‖) := by
    rw [eLpNorm_one_eq_lintegral_eNorm hK_int.aestronglyMeasurable,
      ← ofReal_integral_norm_eq_lintegral_eNorm hK_int]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := ball 0 (2 * R))
      fun y hy ↦ by simp [K, indicator_of_notMem hy]]
    refine setIntegral_mono_on hK_int.norm.integrableOn hint_ball.norm measurableSet_ball
      fun y hy ↦ ?_
    simp only [K, indicator_of_mem hy]
    calc ‖fderiv ℝ (TauCeti.newtonianKernel 3) y v‖
        ≤ ‖fderiv ℝ (TauCeti.newtonianKernel 3) y‖ * ‖v‖ :=
          ContinuousLinearMap.le_opNorm _ v
      _ = ‖fderiv ℝ (TauCeti.newtonianKernel 3) y‖ := by rw [hv, mul_one]
  have heq_on : ∀ x ∈ ball 0 R,
      fderiv ℝ (TauCeti.newtonianKernel 3 ⋆ φ) x v = (K ⋆ φ) x := fun x hx ↦ by
    rw [fderiv_newtonianKernel_convolution_eq_fderiv_convolution hφ hc v x]
    change ∫ y, fderiv ℝ (TauCeti.newtonianKernel 3) y v * φ (x - y) = ∫ y, K y * φ (x - y)
    refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    by_cases hy : y ∈ ball 0 (2 * R)
    · simp [K, indicator_of_mem hy]
    · have hφ0 : φ (x - y) = 0 := by
        refine image_eq_zero_of_notMem_tsupport fun hm ↦ hy ?_
        have hxy : ‖x - y‖ < R := by simpa [mem_ball, dist_zero_right] using hsub hm
        have hx' : ‖x‖ < R := by simpa [mem_ball, dist_zero_right] using hx
        rw [mem_ball, dist_zero_right]
        calc ‖y‖ = ‖x - (x - y)‖ := by rw [sub_sub_cancel]
          _ ≤ ‖x‖ + ‖x - y‖ := norm_sub_le x (x - y)
          _ < 2 * R := by linarith
      simp [K, indicator_of_notMem hy, hφ0]
  have hrestr : eLpNorm (fun x ↦ fderiv ℝ (TauCeti.newtonianKernel 3 ⋆ φ) x v)
        (ENNReal.ofReal (9 / 8)) (volume.restrict (ball 0 R)) =
      eLpNorm (K ⋆ φ) (ENNReal.ofReal (9 / 8)) (volume.restrict (ball 0 R)) :=
    eLpNorm_congr_ae ((ae_restrict_mem measurableSet_ball).mono heq_on)
  have hp1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (9 / 8) := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (by norm_num)
  have hyoung := MeasureTheory.eLpNorm_convolution_le_of_inv_add_inv_eq
    (μ := (volume : Measure Vec3)) (lsmul ℝ ℝ) (p := 1) (q := ENNReal.ofReal (9 / 8))
    (r := ENNReal.ofReal (9 / 8)) le_rfl hp1 (by simp)
    hK_int.aestronglyMeasurable hφ.continuous.aestronglyMeasurable
  have hlsmul : ‖(lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ)‖ₑ ≤ 1 :=
    ContinuousLinearMap.opENorm_lsmul_le
  calc eLpNorm (fun x ↦ fderiv ℝ (TauCeti.newtonianKernel 3 ⋆ φ) x v)
        (ENNReal.ofReal (9 / 8)) (volume.restrict (ball 0 R))
      = eLpNorm (K ⋆ φ) (ENNReal.ofReal (9 / 8)) (volume.restrict (ball 0 R)) := hrestr
    _ ≤ eLpNorm (K ⋆ φ) (ENNReal.ofReal (9 / 8)) volume :=
        eLpNorm_mono_measure _ Measure.restrict_le_self
    _ ≤ ‖(lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ)‖ₑ * eLpNorm K 1 volume *
          eLpNorm φ (ENNReal.ofReal (9 / 8)) volume := hyoung
    _ ≤ 1 * ENNReal.ofReal (∫ y in ball 0 (2 * R),
          ‖fderiv ℝ (TauCeti.newtonianKernel 3) y‖) *
          eLpNorm φ (ENNReal.ofReal (9 / 8)) volume := by gcongr
    _ = ENNReal.ofReal (∫ y in ball 0 (2 * R), ‖fderiv ℝ (TauCeti.newtonianKernel 3) y‖) *
          eLpNorm φ (ENNReal.ofReal (9 / 8)) volume := by rw [one_mul]

/-! ### Smooth-mollifier associativity with $G_3$ and Poisson pairing -/

/-- Associativity $G_3 \star (h \star f) = (G_3 \star h) \star f$ for smooth compactly supported
$h$ and integrable compactly supported $f$. -/
theorem newtonianKernel_convolution_assoc {h f : Vec3 → ℝ} (hh : ContDiff ℝ ∞ h)
    (hhc : HasCompactSupport h) (hf : Integrable f volume) {R : ℝ}
    (hf_supp : Function.support f ⊆ closedBall 0 R) (x : Vec3) :
    (TauCeti.newtonianKernel 3 ⋆ (h ⋆ f)) x = ((TauCeti.newtonianKernel 3 ⋆ h) ⋆ f) x := by
  obtain ⟨Rh, hRh_pos, hRh⟩ : ∃ Rh : ℝ, 0 < Rh ∧ tsupport h ⊆ closedBall 0 Rh := by
    obtain ⟨Rh, hRh⟩ := hhc.isBounded.subset_closedBall (0 : Vec3)
    exact ⟨max Rh 1, by positivity, hRh.trans (closedBall_subset_closedBall (le_max_left _ _))⟩
  obtain ⟨M, hM⟩ : ∃ M : ℝ, ∀ u, ‖h u‖ ≤ M := by
    obtain ⟨M, hM⟩ := hhc.exists_bound_of_continuous hh.continuous
    exact ⟨M, hM⟩
  have hM_nn : 0 ≤ M := (norm_nonneg (h 0)).trans (hM 0)
  let Rtot : ℝ := max R 0 + Rh
  have hG_int_ball : IntegrableOn (fun y ↦ TauCeti.newtonianKernel 3 (x - y))
      (closedBall 0 Rtot) volume := by
    have hloc : LocallyIntegrable (fun y ↦ TauCeti.newtonianKernel 3 (x - y)) volume :=
      locallyIntegrable_comp_sub_left (TauCeti.locallyIntegrable_newtonianKernel 3) x
    exact hloc.integrableOn_isCompact (isCompact_closedBall 0 Rtot)
  have hprod_int : Integrable (fun p : Vec3 × Vec3 ↦
      TauCeti.newtonianKernel 3 (x - p.1) * (h (p.1 - p.2) * f p.2))
      (volume.prod volume) := by
    have hG_sub_meas : AEStronglyMeasurable (fun y : Vec3 ↦ TauCeti.newtonianKernel 3 (x - y))
        volume :=
      (locallyIntegrable_comp_sub_left (TauCeti.locallyIntegrable_newtonianKernel 3)
        x).aestronglyMeasurable
    have hm1 : AEStronglyMeasurable (fun p : Vec3 × Vec3 ↦
        TauCeti.newtonianKernel 3 (x - p.1)) (volume.prod volume) :=
      hG_sub_meas.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst
    have hm2 : AEStronglyMeasurable (fun p : Vec3 × Vec3 ↦ h (p.1 - p.2)) (volume.prod volume) :=
      (hh.continuous.comp (continuous_fst.sub continuous_snd)).aestronglyMeasurable
    have hm3 : AEStronglyMeasurable (fun p : Vec3 × Vec3 ↦ f p.2) (volume.prod volume) :=
      hf.aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd
    have hm : AEStronglyMeasurable (fun p : Vec3 × Vec3 ↦
        TauCeti.newtonianKernel 3 (x - p.1) * (h (p.1 - p.2) * f p.2)) (volume.prod volume) :=
      hm1.mul (hm2.mul hm3)
    rw [integrable_prod_iff' hm]
    have hpt : ∀ z y : Vec3, ‖TauCeti.newtonianKernel 3 (x - y) * (h (y - z) * f z)‖ ≤
        ((closedBall 0 Rtot).indicator (fun u ↦ ‖TauCeti.newtonianKernel 3 (x - u)‖) y) *
          (M * ‖f z‖) := fun z y ↦ by
      by_cases hfz : f z = 0
      · simp only [hfz, mul_zero, norm_zero, le_refl]
      · by_cases hyz : h (y - z) = 0
        · simp only [hyz, zero_mul, mul_zero, norm_zero]
          exact mul_nonneg (indicator_nonneg (fun _ _ ↦ norm_nonneg _) _) (by positivity)
        · have hz_mem : z ∈ closedBall 0 R := hf_supp hfz
          have hyz_mem : y - z ∈ closedBall 0 Rh := hRh (subset_tsupport h hyz)
          have hy_mem : y ∈ closedBall 0 Rtot := by
            rw [mem_closedBall_zero_iff] at hz_mem hyz_mem ⊢
            calc ‖y‖ = ‖(y - z) + z‖ := by rw [sub_add_cancel]
              _ ≤ ‖y - z‖ + ‖z‖ := norm_add_le _ _
              _ ≤ Rh + R := add_le_add hyz_mem hz_mem
              _ ≤ Rtot := by dsimp only [Rtot]; linarith [le_max_left R 0]
          rw [indicator_of_mem hy_mem, norm_mul, norm_mul]
          gcongr
          exact hM (y - z)
    have hK_int : Integrable ((closedBall 0 Rtot).indicator
        (fun u ↦ ‖TauCeti.newtonianKernel 3 (x - u)‖)) volume :=
      IntegrableOn.integrable_indicator hG_int_ball.norm measurableSet_closedBall
    have hslice_int (z : Vec3) : Integrable (fun y ↦
        TauCeti.newtonianKernel 3 (x - y) * (h (y - z) * f z)) volume := by
      refine (hK_int.mul_const (M * ‖f z‖)).mono' ?_ (Eventually.of_forall fun y ↦ hpt z y)
      exact hG_sub_meas.mul
        (((hh.continuous.comp (continuous_id.sub continuous_const)).aestronglyMeasurable).mul
          aestronglyMeasurable_const)
    refine ⟨Eventually.of_forall hslice_int, ?_⟩
    refine (hf.norm.const_mul ((∫ y, (closedBall 0 Rtot).indicator
          (fun u ↦ ‖TauCeti.newtonianKernel 3 (x - u)‖) y) * M)).mono'
      hm.prod_swap.norm.integral_prod_right' (Eventually.of_forall fun z ↦ ?_)
    rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
    calc ∫ y, ‖TauCeti.newtonianKernel 3 (x - y) * (h (y - z) * f z)‖
        ≤ ∫ y, ((closedBall 0 Rtot).indicator
            (fun u ↦ ‖TauCeti.newtonianKernel 3 (x - u)‖) y) * (M * ‖f z‖) :=
          integral_mono (hslice_int z).norm (hK_int.mul_const (M * ‖f z‖)) (hpt z)
      _ = (∫ y, (closedBall 0 Rtot).indicator
            (fun u ↦ ‖TauCeti.newtonianKernel 3 (x - u)‖) y) * M * ‖f z‖ := by
          rw [integral_mul_const, mul_assoc]
  have hLHS : (TauCeti.newtonianKernel 3 ⋆ (h ⋆ f)) x =
      ∫ y, ∫ z, TauCeti.newtonianKernel 3 (x - y) * (h (y - z) * f z) := by
    change ∫ t, TauCeti.newtonianKernel 3 t * (h ⋆ f) (x - t) = _
    rw [← integral_sub_left_eq_self (fun t ↦ TauCeti.newtonianKernel 3 t * (h ⋆ f) (x - t))
      volume x]
    refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    dsimp only
    rw [sub_sub_cancel]
    change TauCeti.newtonianKernel 3 (x - y) * (∫ t, h t * f (y - t)) = _
    rw [← integral_sub_left_eq_self (fun t ↦ h t * f (y - t)) volume y, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
    dsimp only
    rw [sub_sub_cancel]
  have hRHS : ((TauCeti.newtonianKernel 3 ⋆ h) ⋆ f) x =
      ∫ z, ∫ y, TauCeti.newtonianKernel 3 (x - y) * (h (y - z) * f z) := by
    change ∫ t, (TauCeti.newtonianKernel 3 ⋆ h) t * f (x - t) = _
    rw [← integral_sub_left_eq_self
      (fun t ↦ (TauCeti.newtonianKernel 3 ⋆ h) t * f (x - t)) volume x]
    refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
    dsimp only
    rw [sub_sub_cancel]
    change (∫ u, TauCeti.newtonianKernel 3 u * h ((x - z) - u)) * f z = _
    rw [← integral_sub_left_eq_self
      (fun u ↦ TauCeti.newtonianKernel 3 u * h ((x - z) - u)) volume (x - z),
      ← integral_mul_const, ← integral_add_right_eq_self _ (-z)]
    refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    dsimp only
    have hsub1 : x - z - (y + -z) = x - y := by abel
    have hsub2 : y + -z = y - z := by abel
    rw [sub_sub_cancel, hsub1, hsub2, mul_assoc]
  rw [hLHS, hRHS, integral_integral_swap hprod_int]

/-- Distributional Poisson pairing for $p(x) = \sum_j \partial_j (G_3 \star f_j)(x)$:
$\int p \Delta \theta = \int \langle f, \nabla \theta \rangle$ for smooth compactly supported
$f : \mathbb{R}^3 \to \mathbb{R}^3$ and $\theta : \mathbb{R}^3 \to \mathbb{R}$. -/
theorem integral_divNewtonian_mul_laplacian_eq_integral_inner_gradient {f : Vec3 → Vec3}
    (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f) {θ : Vec3 → ℝ}
    (hθ : ContDiff ℝ ∞ θ) (hθc : HasCompactSupport θ) :
    ∫ x, (∑ j : Fin 3,
          fderiv ℝ (TauCeti.newtonianKernel 3 ⋆ fun y ↦ f y j) x (single j 1)) *
        Δ θ x =
      ∫ x, ⟪f x, ∇ θ x⟫ := by
  have hfj_cd (j : Fin 3) : ContDiff ℝ ∞ (fun y ↦ f y j) :=
    (proj j : Vec3 →L[ℝ] ℝ).contDiff.comp hf
  have hfj_cs (j : Fin 3) : HasCompactSupport (fun y ↦ f y j) :=
    hfc.comp_left (g := fun v : Vec3 ↦ v j) rfl
  have hterm (j : Fin 3) :
      ∫ x, fderiv ℝ (TauCeti.newtonianKernel 3 ⋆ fun y ↦ f y j) x (single j 1) * Δ θ x =
        ∫ y, f y j * ∇ θ y j := by
    let g : Vec3 → ℝ := fun y ↦ fderiv ℝ (fun u ↦ f u j) y (single j 1)
    have hg_cd : ContDiff ℝ ∞ g :=
      ((hfj_cd j).fderiv_right (by simp)).clm_apply contDiff_const
    have hg_cs : HasCompactSupport g :=
      ((hfj_cs j).fderiv ℝ).comp_left (g := fun L : Vec3 →L[ℝ] ℝ ↦ L (single j 1)) rfl
    have hfd_eq : ∀ x, fderiv ℝ (TauCeti.newtonianKernel 3 ⋆ fun y ↦ f y j) x (single j 1) =
        (TauCeti.newtonianKernel 3 ⋆ g) x := fun x ↦
      (hfj_cs j).fderiv_convolution_right_apply (lsmul ℝ ℝ)
        (TauCeti.locallyIntegrable_newtonianKernel 3) ((hfj_cd j).of_le (by simp)) x (single j 1)
    simp_rw [hfd_eq]
    have hΔθ_cont : Continuous (Δ θ) := (hθ.laplacian (m := 0) (by simp)).continuous
    have hΔθ_cs : HasCompactSupport (Δ θ) := hθc.laplacian
    obtain ⟨Rθ, hRθ⟩ := hΔθ_cs.isBounded.subset_closedBall (0 : Vec3)
    obtain ⟨Rg, hRg⟩ := hg_cs.isBounded.subset_closedBall (0 : Vec3)
    obtain ⟨Mθ, hMθ⟩ := hΔθ_cs.exists_bound_of_continuous hΔθ_cont
    obtain ⟨Mg, hMg⟩ := hg_cs.exists_bound_of_continuous hg_cd.continuous
    have hprod_int : Integrable (fun p : Vec3 × Vec3 ↦
        (TauCeti.newtonianKernel 3 (p.1 - p.2) * g p.2) * Δ θ p.1) (volume.prod volume) := by
      have hG_meas : AEStronglyMeasurable (fun p : Vec3 × Vec3 ↦
          TauCeti.newtonianKernel 3 (p.1 - p.2)) (volume.prod volume) := by
        have h1 := (TauCeti.locallyIntegrable_newtonianKernel 3).aestronglyMeasurable
        have hsub : MeasurePreserving (fun p : Vec3 × Vec3 ↦ (p.1 - p.2, p.2))
            (volume.prod volume) (volume.prod volume) :=
          measurePreserving_sub_prod volume volume
        exact (h1.comp_quasiMeasurePreserving
          Measure.quasiMeasurePreserving_fst).comp_measurePreserving hsub
      have hm : AEStronglyMeasurable (fun p : Vec3 × Vec3 ↦
          (TauCeti.newtonianKernel 3 (p.1 - p.2) * g p.2) * Δ θ p.1) (volume.prod volume) :=
        (hG_meas.mul (hg_cd.continuous.comp continuous_snd).aestronglyMeasurable).mul
          (hΔθ_cont.comp continuous_fst).aestronglyMeasurable
      rw [integrable_prod_iff' hm]
      have hloc : LocallyIntegrable (TauCeti.newtonianKernel 3) volume :=
        TauCeti.locallyIntegrable_newtonianKernel 3
      let Rsum : ℝ := max Rθ 0 + max Rg 0
      have hG_ball : IntegrableOn (TauCeti.newtonianKernel 3) (closedBall 0 Rsum) volume :=
        hloc.integrableOn_isCompact (isCompact_closedBall 0 Rsum)
      refine ⟨Eventually.of_forall fun y ↦ ?_, ?_⟩
      · have hint_x : Integrable (fun x ↦ TauCeti.newtonianKernel 3 (x - y) * Δ θ x) volume :=
          (locallyIntegrable_comp_sub_right hloc y).integrable_smul_right_of_hasCompactSupport
            hΔθ_cont hΔθ_cs
        simpa [mul_comm, mul_left_comm, mul_assoc] using hint_x.const_mul (g y)
      · have hconst_int : Integrable (fun y ↦
            (∫ u in closedBall 0 Rsum, ‖TauCeti.newtonianKernel 3 u‖) *
              Mθ * ‖g y‖) volume :=
          (hg_cd.continuous.integrable_of_hasCompactSupport hg_cs).norm.const_mul _
        refine hconst_int.mono' hm.prod_swap.norm.integral_prod_right'
          (Eventually.of_forall fun y ↦ ?_)
        rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
        have hle_y : ∫ x, ‖(TauCeti.newtonianKernel 3 (x - y) * g y) * Δ θ x‖ ≤
            (∫ u in closedBall 0 Rsum, ‖TauCeti.newtonianKernel 3 u‖) * Mθ * ‖g y‖ := by
          by_cases hgy : g y = 0
          · simp only [hgy, mul_zero, zero_mul, norm_zero, integral_zero, le_refl]
          · have hy_mem : y ∈ closedBall 0 Rg := hRg (subset_tsupport g hgy)
            have hpt : ∀ x, ‖(TauCeti.newtonianKernel 3 (x - y) * g y) * Δ θ x‖ ≤
                ((closedBall 0 Rsum).indicator
                  (fun u ↦ ‖TauCeti.newtonianKernel 3 u‖) (x - y)) *
                  (Mθ * ‖g y‖) := fun x ↦ by
              by_cases hΔ0 : Δ θ x = 0
              · simp only [hΔ0, mul_zero, norm_zero]
                exact mul_nonneg (indicator_nonneg (fun _ _ ↦ norm_nonneg _) _)
                  (mul_nonneg ((norm_nonneg (Δ θ 0)).trans (hMθ 0)) (norm_nonneg _))
              · have hx_mem : x ∈ closedBall 0 Rθ := hRθ (subset_tsupport (Δ θ) hΔ0)
                have hxy_mem : x - y ∈ closedBall 0 Rsum := by
                  rw [mem_closedBall_zero_iff] at hx_mem hy_mem ⊢
                  calc ‖x - y‖ ≤ ‖x‖ + ‖y‖ := norm_sub_le x y
                    _ ≤ Rθ + Rg := add_le_add hx_mem hy_mem
                    _ ≤ Rsum := by
                      dsimp only [Rsum]; linarith [le_max_left Rθ 0, le_max_left Rg 0]
                rw [indicator_of_mem hxy_mem, norm_mul, norm_mul]
                calc ‖TauCeti.newtonianKernel 3 (x - y)‖ * ‖g y‖ * ‖Δ θ x‖
                    = ‖TauCeti.newtonianKernel 3 (x - y)‖ *
                        (‖Δ θ x‖ * ‖g y‖) := by ring
                  _ ≤ ‖TauCeti.newtonianKernel 3 (x - y)‖ * (Mθ * ‖g y‖) := by
                      gcongr; exact hMθ x
            have hdom : Integrable (fun x ↦ ((closedBall 0 Rsum).indicator
                (fun u ↦ ‖TauCeti.newtonianKernel 3 u‖) (x - y)) *
                (Mθ * ‖g y‖)) volume :=
              ((IntegrableOn.integrable_indicator hG_ball.norm
                measurableSet_closedBall).comp_sub_right y).mul_const _
            have hact : Integrable (fun x ↦
                ‖(TauCeti.newtonianKernel 3 (x - y) * g y) * Δ θ x‖) volume := by
              have hint_x : Integrable (fun x ↦ TauCeti.newtonianKernel 3 (x - y) * Δ θ x)
                  volume :=
                (locallyIntegrable_comp_sub_right hloc y).integrable_smul_right_of_hasCompactSupport
                  hΔθ_cont hΔθ_cs
              simpa [mul_comm, mul_left_comm, mul_assoc] using (hint_x.const_mul (g y)).norm
            calc ∫ x, ‖(TauCeti.newtonianKernel 3 (x - y) * g y) * Δ θ x‖
                ≤ ∫ x, ((closedBall 0 Rsum).indicator
                    (fun u ↦ ‖TauCeti.newtonianKernel 3 u‖) (x - y)) * (Mθ * ‖g y‖) :=
                  integral_mono hact hdom hpt
              _ = (∫ u, (closedBall 0 Rsum).indicator
                    (fun u ↦ ‖TauCeti.newtonianKernel 3 u‖) u) * (Mθ * ‖g y‖) := by
                  rw [integral_mul_const, integral_sub_right_eq_self]
              _ = (∫ u in closedBall 0 Rsum, ‖TauCeti.newtonianKernel 3 u‖) *
                    Mθ * ‖g y‖ := by
                  rw [integral_indicator measurableSet_closedBall, mul_assoc]
        exact hle_y
    have hFub : ∫ x, (TauCeti.newtonianKernel 3 ⋆ g) x * Δ θ x =
        ∫ y, (-θ y) * g y := by
      have h1 : ∫ x, (TauCeti.newtonianKernel 3 ⋆ g) x * Δ θ x =
          ∫ x, ∫ y, (TauCeti.newtonianKernel 3 (x - y) * g y) * Δ θ x := by
        refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
        change (∫ t, TauCeti.newtonianKernel 3 t * g (x - t)) * Δ θ x = _
        rw [← integral_sub_left_eq_self (fun t ↦ TauCeti.newtonianKernel 3 t * g (x - t))
          volume x, ← integral_mul_const]
        refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
        dsimp only
        rw [sub_sub_cancel]
      rw [h1, integral_integral_swap hprod_int]
      refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
      dsimp only
      have hinner : ∫ x, (TauCeti.newtonianKernel 3 (x - y) * g y) * Δ θ x =
          (∫ x, Δ θ x * TauCeti.newtonianKernel 3 (x - y)) * g y := by
        rw [← integral_mul_const]
        refine integral_congr_ae (Eventually.of_forall fun x ↦ by ring)
      rw [hinner, TauCeti.integral_laplacian_mul_newtonianKernel_sub (n := 3)
        (by norm_num) (by norm_num) (hθ.of_le (by simp)) hθc y]
    rw [hFub]
    have hweak : TauCeti.HasWeakLineDerivOn volume ⊤ (fun y ↦ f y j) g (single j 1) := by
      have hcl := TauCeti.hasWeakFDerivOn_of_differentiableOn
        (μ := volume) (Ω := (⊤ : Opens Vec3))
        (((hfj_cd j).continuous_fderiv (by simp)).locallyIntegrable.locallyIntegrableOn _)
        fun x _ ↦ ((hfj_cd j).differentiable (by simp)) x
      exact hcl.hasWeakLineDerivOn (single j 1)
    let θ_tf : 𝓓((⊤ : Opens Vec3), ℝ) := ⟨θ, hθ, hθc, subset_univ _⟩
    have hibp := hweak.integral_lineDeriv_smul_eq_neg_integral_smul θ_tf
    have hptL : (fun y ↦ lineDeriv ℝ (θ_tf : Vec3 → ℝ) y (single j 1) • f y j) =
        fun y ↦ f y j * ∇ θ y j := funext fun y ↦ by
      change lineDeriv ℝ θ y (single j 1) * f y j = f y j * ∇ θ y j
      rw [((hθ.differentiable (by simp)) y).lineDeriv_eq_fderiv, ← inner_gradient_left,
        PiLp.inner_apply]; simp [mul_comm]
    rw [hptL] at hibp
    have hneg_eq : ∫ y, (-θ y) * g y = -∫ y, (θ_tf : Vec3 → ℝ) y • g y := by
      simp only [neg_mul, integral_neg, θ_tf, TestFunction.coe_mk, smul_eq_mul]
    rw [hneg_eq, ← hibp]
  have hint_j (j : Fin 3) : Integrable (fun x ↦
      fderiv ℝ (TauCeti.newtonianKernel 3 ⋆ fun y ↦ f y j) x (single j 1) *
        Δ θ x) volume := by
    have hcont : Continuous (fun x ↦
        fderiv ℝ (TauCeti.newtonianKernel 3 ⋆ fun y ↦ f y j) x (single j 1)) :=
      ((TauCeti.contDiff_newtonianKernel_convolution ((hfj_cd j).of_le (by simp))
        (hfj_cs j)).continuous_fderiv one_ne_zero).clm_apply continuous_const
    exact (hcont.mul (hθ.laplacian (m := 0) (by simp)).continuous).integrable_of_hasCompactSupport
      hθc.laplacian.mul_left
  have hint_r (j : Fin 3) : Integrable (fun y ↦ f y j * ∇ θ y j) volume := by
    have hcont_g : Continuous (fun y ↦ ∇ θ y j) :=
      ((proj j : Vec3 →L[ℝ] ℝ).continuous).comp
        ((InnerProductSpace.toDual ℝ Vec3).symm.continuous.comp
          (hθ.continuous_fderiv (by simp)))
    exact ((hfj_cd j).continuous.mul hcont_g).integrable_of_hasCompactSupport
      (hfj_cs j).mul_right
  calc ∫ x, (∑ j : Fin 3,
          fderiv ℝ (TauCeti.newtonianKernel 3 ⋆ fun y ↦ f y j) x (single j 1)) *
        Δ θ x
      = ∫ x, ∑ j : Fin 3,
          fderiv ℝ (TauCeti.newtonianKernel 3 ⋆ fun y ↦ f y j) x (single j 1) * Δ θ x := by
        simp only [Finset.sum_mul]
    _ = ∑ j : Fin 3, ∫ x,
          fderiv ℝ (TauCeti.newtonianKernel 3 ⋆ fun y ↦ f y j) x (single j 1) * Δ θ x :=
        integral_finsetSum _ fun j _ ↦ hint_j j
    _ = ∑ j : Fin 3, ∫ y, f y j * ∇ θ y j := Finset.sum_congr rfl fun j _ ↦ hterm j
    _ = ∫ y, ∑ j : Fin 3, f y j * ∇ θ y j := (integral_finsetSum _ fun j _ ↦ hint_r j).symm
    _ = ∫ y, ⟪f y, ∇ θ y⟫ := by
        refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
        dsimp only; rw [PiLp.inner_apply]; simp [mul_comm]

/-- Scalar Newtonian divergence potential $\sum_j \partial_j (N_3 * f_j)$ of a vector field $f$. -/
def divNewtonian (f : Vec3 → Vec3) (x : Vec3) : ℝ :=
  ∑ j : Fin 3, fderiv ℝ (TauCeti.newtonianKernel 3 ⋆ fun y ↦ f y j) x (single j 1)

/-- Gradient $\nabla (\mathrm{div}(N_3 * f))$ of the Newtonian divergence potential. -/
def gradDivNewtonian (f : Vec3 → Vec3) (x : Vec3) : Vec3 :=
  WithLp.toLp 2 fun i ↦ ∑ j : Fin 3,
    fderiv ℝ (fun u ↦ fderiv ℝ (TauCeti.newtonianKernel 3 ⋆ fun y ↦ f y j) u (single j 1))
      x (single i 1)

lemma gradDivNewtonian_apply (f : Vec3 → Vec3) (x : Vec3) (i : Fin 3) :
    gradDivNewtonian f x i = ∑ j : Fin 3,
      fderiv ℝ (fun u ↦ fderiv ℝ (TauCeti.newtonianKernel 3 ⋆ fun y ↦ f y j) u (single j 1))
        x (single i 1) := rfl

theorem contDiff_divNewtonian {f : Vec3 → Vec3} (hf : ContDiff ℝ ∞ f)
    (hfc : HasCompactSupport f) : ContDiff ℝ 1 (divNewtonian f) :=
  ContDiff.sum fun j _ ↦
    ((TauCeti.contDiff_newtonianKernel_convolution (n := 3) (k := 2)
      (((proj j : Vec3 →L[ℝ] ℝ).contDiff.comp hf).of_le (by simp))
      (hfc.comp_left (g := fun v : Vec3 ↦ v j) rfl)).fderiv_right (m := 1)
      (by norm_num)).clm_apply contDiff_const

theorem continuous_gradDivNewtonian {f : Vec3 → Vec3} (hf : ContDiff ℝ ∞ f)
    (hfc : HasCompactSupport f) : Continuous (gradDivNewtonian f) := by
  refine (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 3 ↦ ℝ).symm.continuous.comp
    (continuous_pi fun i ↦ continuous_finsetSum _ fun j _ ↦ ?_)
  exact ((((TauCeti.contDiff_newtonianKernel_convolution (n := 3) (k := 2)
    (((proj j : Vec3 →L[ℝ] ℝ).contDiff.comp hf).of_le (by simp))
    (hfc.comp_left (g := fun v : Vec3 ↦ v j) rfl)).fderiv_right (m := 1)
    (by norm_num)).clm_apply contDiff_const).continuous_fderiv one_ne_zero).clm_apply
    continuous_const

private lemma newtonianKernel_conv_sub {f₁ f₂ : Vec3 → ℝ} (hf₁ : ContDiff ℝ ∞ f₁)
    (hfc₁ : HasCompactSupport f₁) (hf₂ : ContDiff ℝ ∞ f₂)
    (hfc₂ : HasCompactSupport f₂) :
    (TauCeti.newtonianKernel 3 ⋆ fun y ↦ f₁ y - f₂ y) =
      (TauCeti.newtonianKernel 3 ⋆ f₁) - (TauCeti.newtonianKernel 3 ⋆ f₂) :=
  funext fun u ↦ by
    change ∫ y, TauCeti.newtonianKernel 3 y * (f₁ (u - y) - f₂ (u - y)) =
      (∫ y, TauCeti.newtonianKernel 3 y * f₁ (u - y)) -
        ∫ y, TauCeti.newtonianKernel 3 y * f₂ (u - y)
    have hi1 := (TauCeti.locallyIntegrable_newtonianKernel
      3).integrable_smul_right_of_hasCompactSupport
      (hf₁.continuous.comp (continuous_const.sub continuous_id))
      (hfc₁.comp_homeomorph (Homeomorph.subLeft u))
    have hi2 := (TauCeti.locallyIntegrable_newtonianKernel
      3).integrable_smul_right_of_hasCompactSupport
      (hf₂.continuous.comp (continuous_const.sub continuous_id))
      (hfc₂.comp_homeomorph (Homeomorph.subLeft u))
    simpa [mul_sub] using integral_sub hi1 hi2

theorem divNewtonian_sub {f₁ f₂ : Vec3 → Vec3} (hf₁ : ContDiff ℝ ∞ f₁)
    (hfc₁ : HasCompactSupport f₁) (hf₂ : ContDiff ℝ ∞ f₂)
    (hfc₂ : HasCompactSupport f₂) (x : Vec3) :
    divNewtonian (f₁ - f₂) x = divNewtonian f₁ x - divNewtonian f₂ x := by
  simp only [divNewtonian, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have h1 : ContDiff ℝ ∞ (fun y ↦ f₁ y j) :=
    (proj j : Vec3 →L[ℝ] ℝ).contDiff.comp hf₁
  have h2 : ContDiff ℝ ∞ (fun y ↦ f₂ y j) :=
    (proj j : Vec3 →L[ℝ] ℝ).contDiff.comp hf₂
  have hc1 : HasCompactSupport (fun y ↦ f₁ y j) :=
    hfc₁.comp_left (g := fun v : Vec3 ↦ v j) rfl
  have hc2 : HasCompactSupport (fun y ↦ f₂ y j) :=
    hfc₂.comp_left (g := fun v : Vec3 ↦ v j) rfl
  have hconv : (TauCeti.newtonianKernel 3 ⋆ fun y ↦ (f₁ - f₂) y j) =
      (TauCeti.newtonianKernel 3 ⋆ fun y ↦ f₁ y j) -
        (TauCeti.newtonianKernel 3 ⋆ fun y ↦ f₂ y j) :=
    newtonianKernel_conv_sub h1 hc1 h2 hc2
  rw [hconv]
  have hd1 := ((TauCeti.contDiff_newtonianKernel_convolution (n := 3) (k := 1)
    (h1.of_le (by simp)) hc1).differentiable one_ne_zero x).hasFDerivAt
  have hd2 := ((TauCeti.contDiff_newtonianKernel_convolution (n := 3) (k := 1)
    (h2.of_le (by simp)) hc2).differentiable one_ne_zero x).hasFDerivAt
  rw [(hd1.sub hd2).fderiv, sub_apply]

theorem gradDivNewtonian_sub {f₁ f₂ : Vec3 → Vec3} (hf₁ : ContDiff ℝ ∞ f₁)
    (hfc₁ : HasCompactSupport f₁) (hf₂ : ContDiff ℝ ∞ f₂)
    (hfc₂ : HasCompactSupport f₂) (x : Vec3) :
    gradDivNewtonian (f₁ - f₂) x = gradDivNewtonian f₁ x - gradDivNewtonian f₂ x := by
  ext i
  simp only [gradDivNewtonian, PiLp.sub_apply, WithLp.ofLp_toLp, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have h1 : ContDiff ℝ ∞ (fun y ↦ f₁ y j) :=
    (proj j : Vec3 →L[ℝ] ℝ).contDiff.comp hf₁
  have h2 : ContDiff ℝ ∞ (fun y ↦ f₂ y j) :=
    (proj j : Vec3 →L[ℝ] ℝ).contDiff.comp hf₂
  have hc1 : HasCompactSupport (fun y ↦ f₁ y j) :=
    hfc₁.comp_left (g := fun v : Vec3 ↦ v j) rfl
  have hc2 : HasCompactSupport (fun y ↦ f₂ y j) :=
    hfc₂.comp_left (g := fun v : Vec3 ↦ v j) rfl
  have hfd1_sub :
      (fun u ↦ fderiv ℝ (TauCeti.newtonianKernel 3 ⋆ fun y ↦ (f₁ - f₂) y j) u
        (single j 1)) =
      (fun u ↦ fderiv ℝ (TauCeti.newtonianKernel 3 ⋆ fun y ↦ f₁ y j) u (single j 1)) -
        fun u ↦ fderiv ℝ (TauCeti.newtonianKernel 3 ⋆ fun y ↦ f₂ y j) u (single j 1) :=
    funext fun u ↦ by
      have hconv : (TauCeti.newtonianKernel 3 ⋆ fun y ↦ (f₁ - f₂) y j) =
          (TauCeti.newtonianKernel 3 ⋆ fun y ↦ f₁ y j) -
            (TauCeti.newtonianKernel 3 ⋆ fun y ↦ f₂ y j) :=
        newtonianKernel_conv_sub h1 hc1 h2 hc2
      rw [hconv]
      have hd1 := ((TauCeti.contDiff_newtonianKernel_convolution (n := 3) (k := 2)
        (h1.of_le (by simp)) hc1).differentiable (by norm_num) u).hasFDerivAt
      have hd2 := ((TauCeti.contDiff_newtonianKernel_convolution (n := 3) (k := 2)
        (h2.of_le (by simp)) hc2).differentiable (by norm_num) u).hasFDerivAt
      rw [(hd1.sub hd2).fderiv, sub_apply]; rfl
  rw [hfd1_sub]
  have hd1 := ((((TauCeti.contDiff_newtonianKernel_convolution (n := 3) (k := 2)
    (h1.of_le (by simp)) hc1).fderiv_right (m := 1) (by norm_num)).clm_apply
    (contDiff_const (c := single j 1))).differentiable one_ne_zero x).hasFDerivAt
  have hd2 := ((((TauCeti.contDiff_newtonianKernel_convolution (n := 3) (k := 2)
    (h2.of_le (by simp)) hc2).fderiv_right (m := 1) (by norm_num)).clm_apply
    (contDiff_const (c := single j 1))).differentiable one_ne_zero x).hasFDerivAt
  rw [(hd1.sub hd2).fderiv, sub_apply]

theorem eLpNorm_divNewtonian_le {R C_Y : ℝ} (hCY : ∀ (v : Vec3), ‖v‖ = 1 →
      ∀ f : Vec3 → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f →
        tsupport f ⊆ ball 0 R →
        eLpNorm (fun x ↦ fderiv ℝ (TauCeti.newtonianKernel 3 ⋆ f) x v)
          (ENNReal.ofReal (9 / 8)) (volume.restrict (ball 0 R)) ≤
        ENNReal.ofReal C_Y * eLpNorm f (ENNReal.ofReal (9 / 8)) volume)
    {f : Vec3 → Vec3} (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f)
    (hsub : tsupport f ⊆ ball 0 R) :
    eLpNorm (divNewtonian f) (ENNReal.ofReal (9 / 8)) (volume.restrict (ball 0 R)) ≤
      ENNReal.ofReal (3 * C_Y) * eLpNorm f (ENNReal.ofReal (9 / 8)) volume := by
  have hp1 : (1 : ENNReal) ≤ ENNReal.ofReal (9 / 8) := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by norm_num)
  have hterm_bd (j : Fin 3) : eLpNorm (fun x ↦
        fderiv ℝ (TauCeti.newtonianKernel 3 ⋆ fun y ↦ f y j) x (single j 1))
        (ENNReal.ofReal (9 / 8)) (volume.restrict (ball 0 R)) ≤
      ENNReal.ofReal C_Y * eLpNorm f (ENNReal.ofReal (9 / 8)) volume := by
    have hfj_cd : ContDiff ℝ ∞ (fun y ↦ f y j) :=
      (proj j : Vec3 →L[ℝ] ℝ).contDiff.comp hf
    have hfj_cs : HasCompactSupport (fun y ↦ f y j) :=
      hfc.comp_left (g := fun v : Vec3 ↦ v j) rfl
    have hfj_sub : tsupport (fun y ↦ f y j) ⊆ ball 0 R :=
      (tsupport_comp_subset (g := fun v : Vec3 ↦ v j) rfl f).trans hsub
    have hv1 : ‖(single j (1 : ℝ) : Vec3)‖ = 1 := EuclideanSpace.orthonormal_single.1 j
    refine (hCY (single j 1) hv1 _ hfj_cd hfj_cs hfj_sub).trans ?_
    gcongr; exact eLpNorm_mono hfj_cd.continuous.aestronglyMeasurable
      fun x ↦ PiLp.norm_apply_le (f x) j
  have hsum_eq : divNewtonian f = ∑ j : Fin 3, fun x ↦
      fderiv ℝ (TauCeti.newtonianKernel 3 ⋆ fun y ↦ f y j) x (single j 1) := by
    funext x; simp [divNewtonian]
  calc eLpNorm (divNewtonian f) (ENNReal.ofReal (9 / 8)) (volume.restrict (ball 0 R))
      = eLpNorm (∑ j : Fin 3, fun x ↦
          fderiv ℝ (TauCeti.newtonianKernel 3 ⋆ fun y ↦ f y j) x (single j 1))
          (ENNReal.ofReal (9 / 8)) (volume.restrict (ball 0 R)) := by rw [hsum_eq]
    _ ≤ ∑ j : Fin 3, eLpNorm (fun x ↦
          fderiv ℝ (TauCeti.newtonianKernel 3 ⋆ fun y ↦ f y j) x (single j 1))
          (ENNReal.ofReal (9 / 8)) (volume.restrict (ball 0 R)) := eLpNorm_sum_le hp1
    _ ≤ ∑ _j : Fin 3, ENNReal.ofReal C_Y * eLpNorm f (ENNReal.ofReal (9 / 8)) volume :=
        Finset.sum_le_sum fun j _ ↦ hterm_bd j
    _ = ENNReal.ofReal (3 * C_Y) * eLpNorm f (ENNReal.ofReal (9 / 8)) volume := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          Nat.cast_ofNat, ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 3),
          ENNReal.ofReal_ofNat, mul_assoc]

theorem eLpNorm_gradDivNewtonian_le {R C_CZ : ℝ}
    (hCCZ : ∀ (i j : Fin 3) (f : Vec3 → ℝ), ContDiff ℝ ∞ f → HasCompactSupport f →
      eLpNorm (fun x ↦ fderiv ℝ (fun y ↦
          fderiv ℝ (TauCeti.newtonianKernel 3 ⋆ f) y (single j 1))
          x (single i 1)) (ENNReal.ofReal (9 / 8)) volume ≤
        ENNReal.ofReal C_CZ * eLpNorm f (ENNReal.ofReal (9 / 8)) volume)
    {f : Vec3 → Vec3} (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f) :
    eLpNorm (gradDivNewtonian f) (ENNReal.ofReal (9 / 8)) (volume.restrict (ball 0 R)) ≤
      ENNReal.ofReal (9 * C_CZ) * eLpNorm f (ENNReal.ofReal (9 / 8)) volume := by
  have hp1 : (1 : ENNReal) ≤ ENNReal.ofReal (9 / 8) := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by norm_num)
  have hnorm_le : ∀ x, ‖gradDivNewtonian f x‖ ≤ ∑ i : Fin 3, ∑ j : Fin 3,
      ‖fderiv ℝ (fun u ↦ fderiv ℝ
        (TauCeti.newtonianKernel 3 ⋆ fun y ↦ f y j) u (single j 1))
        x (single i 1)‖ := fun x ↦ by
    have hvec : ‖gradDivNewtonian f x‖ ≤ ∑ i : Fin 3, ‖gradDivNewtonian f x i‖ := by
      rw [EuclideanSpace.norm_eq]
      refine Real.sqrt_le_iff.mpr ⟨Finset.sum_nonneg fun _ _ ↦ norm_nonneg _, ?_⟩
      have hle : ∀ i ∈ (Finset.univ : Finset (Fin 3)),
          ‖gradDivNewtonian f x i‖ ^ 2 ≤
            ‖gradDivNewtonian f x i‖ *
              ∑ k : Fin 3, ‖gradDivNewtonian f x k‖ := fun i _ ↦ by
        rw [sq]; gcongr; exact Finset.single_le_sum (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ i)
      exact (Finset.sum_le_sum hle).trans_eq (by rw [← Finset.sum_mul, sq])
    refine hvec.trans (Finset.sum_le_sum fun i _ ↦ ?_)
    dsimp only [gradDivNewtonian, WithLp.ofLp_toLp]
    exact norm_sum_le _ _
  have hsum_eq : (fun x ↦ ∑ i : Fin 3, ∑ j : Fin 3, ‖fderiv ℝ (fun u ↦ fderiv ℝ
        (TauCeti.newtonianKernel 3 ⋆ fun y ↦ f y j) u (single j 1)) x (single i 1)‖) =
      ∑ i : Fin 3, ∑ j : Fin 3, fun x ↦ ‖fderiv ℝ (fun u ↦ fderiv ℝ
        (TauCeti.newtonianKernel 3 ⋆ fun y ↦ f y j) u (single j 1)) x (single i 1)‖ := by
    funext x; simp only [Finset.sum_apply]
  calc eLpNorm (gradDivNewtonian f) (ENNReal.ofReal (9 / 8)) (volume.restrict (ball 0 R))
      ≤ eLpNorm (fun x ↦ ∑ i : Fin 3, ∑ j : Fin 3, ‖fderiv ℝ (fun u ↦ fderiv ℝ
          (TauCeti.newtonianKernel 3 ⋆ fun y ↦ f y j) u (single j 1)) x (single i 1)‖)
          (ENNReal.ofReal (9 / 8)) (volume.restrict (ball 0 R)) :=
        eLpNorm_mono (continuous_gradDivNewtonian hf hfc).aestronglyMeasurable fun x ↦ by
          rw [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
            norm_nonneg _)]
          exact hnorm_le x
    _ ≤ eLpNorm (fun x ↦ ∑ i : Fin 3, ∑ j : Fin 3, ‖fderiv ℝ (fun u ↦ fderiv ℝ
          (TauCeti.newtonianKernel 3 ⋆ fun y ↦ f y j) u (single j 1)) x (single i 1)‖)
          (ENNReal.ofReal (9 / 8)) volume :=
        eLpNorm_mono_measure _ Measure.restrict_le_self
    _ ≤ ∑ i : Fin 3, ∑ j : Fin 3, eLpNorm (fun x ↦ ‖fderiv ℝ (fun u ↦ fderiv ℝ
          (TauCeti.newtonianKernel 3 ⋆ fun y ↦ f y j) u (single j 1)) x (single i 1)‖)
          (ENNReal.ofReal (9 / 8)) volume := by
        rw [hsum_eq]
        exact (eLpNorm_sum_le hp1).trans (Finset.sum_le_sum fun i _ ↦ eLpNorm_sum_le hp1)
    _ ≤ ∑ _i : Fin 3, ∑ _j : Fin 3, ENNReal.ofReal C_CZ *
          eLpNorm f (ENNReal.ofReal (9 / 8)) volume := by
        refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
        have hfj_cd : ContDiff ℝ ∞ (fun y ↦ f y j) :=
          (proj j : Vec3 →L[ℝ] ℝ).contDiff.comp hf
        have hfj_cs : HasCompactSupport (fun y ↦ f y j) :=
          hfc.comp_left (g := fun v : Vec3 ↦ v j) rfl
        have hcont : Continuous (fun x ↦ fderiv ℝ (fun u ↦ fderiv ℝ
            (TauCeti.newtonianKernel 3 ⋆ fun y ↦ f y j) u (single j 1)) x (single i 1)) :=
          ((((TauCeti.contDiff_newtonianKernel_convolution (n := 3) (k := 2)
            (hfj_cd.of_le (by simp)) hfj_cs).fderiv_right (m := 1)
            (by norm_num)).clm_apply (contDiff_const (c := single j 1))).continuous_fderiv
            one_ne_zero).clm_apply continuous_const
        rw [eLpNorm_norm _ hcont.aestronglyMeasurable]
        refine (hCCZ i j _ hfj_cd hfj_cs).trans ?_
        gcongr
        exact eLpNorm_mono hfj_cd.continuous.aestronglyMeasurable
          fun x ↦ PiLp.norm_apply_le (f x) j
    _ = ENNReal.ofReal (9 * C_CZ) * eLpNorm f (ENNReal.ofReal (9 / 8)) volume := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          Nat.cast_ofNat, ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 9), ENNReal.ofReal_ofNat]
        ring

end IncompressibleNavierStokes

end
