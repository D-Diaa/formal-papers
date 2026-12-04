module

public import PaperLib.Analysis.LipschitzMaxwellRegularity.ChartLocalization
public import PaperLib.Analysis.LipschitzMaxwellRegularity.FlatteningMetric
public import PaperLib.Analysis.LipschitzMaxwellRegularity.RademacherMultiplier

import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.MeasureTheory.Function.Jacobian
import TauCeti.Analysis.Sobolev.Mollification.Basic
import TauCeti.MeasureTheory.Function.Lp.ApproximateIdentity

/-!
# Contravariant and Covariant Piola Transport under $C^{1,1}$ Orthogonal Flattening

Given a globally $C^{1,1}$ boundary graph profile $\varphi : \mathbb{R}^2 \to \mathbb{R}$ with
bound $M > 0$ and the orthogonal flattening diffeomorphism
$\Psi = \mathrm{orthoFlattenMap}\,\varphi\,(\mathrm{orthoFlattenDelta}\,M)$ mapping the upper
half-space $\mathbb{R}^3_+$ onto the epigraph $\Omega_\varphi = \{x_3 > \varphi(x')\}$ with
Jacobian matrix $J(y) = D\Psi(y)$:

* **Contravariant Piola transport** (`contravariant_piola_zeroNormalTrace`): sends
  `HasRealZeroNormalTraceOn Ω_φ u g` to `HasRealZeroNormalTraceOn (euclideanUpperHalfSpace 3) V G`
  for $V(y) = (\det J(y))\,J(y)^{-1} u(\Psi(y))$ and $G(y) = (\det J(y))\,g(\Psi(y))$.
* **Covariant Piola transport** (`covariant_piola_weakCurl`): sends
  `HasRealWeakCurlOn Ω_φ u w` to `HasRealWeakCurlOn (euclideanUpperHalfSpace 3) W H` for
  $W(y) = J(y)^\top u(\Psi(y))$ and $H(y) = (\det J(y))\,J(y)^{-1} w(\Psi(y))$, using weak
  second-derivative symmetry of the $C^{1,1}$ inverse $\Theta = \Psi^{-1}$ and mollification
  approximation.
-/

noncomputable section

namespace MeasureTheory

open ContinuousLinearMap Filter Metric Set Topology
open scoped ContDiff Convolution ENNReal InnerProductSpace Matrix Pointwise

section MatrixAndJacobianHelpers

private abbrev topEuclid3P : TopologicalSpace.Opens Euclid3 := ⊤

public lemma norm_mulVec_le_of_entry_le {A : Matrix (Fin 3) (Fin 3) ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hA : ∀ i j, |A i j| ≤ C) (v : Euclid3) :
    ‖WithLp.toLp 2 (A *ᵥ WithLp.ofLp v)‖ ≤ 3 * C * ‖v‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), mul_pow, mul_pow, EuclideanSpace.norm_sq_eq]
  have hrow (i : Fin 3) : ‖(A *ᵥ WithLp.ofLp v) i‖ ^ 2 ≤ 3 * C ^ 2 * ‖v‖ ^ 2 := by
    rw [Real.norm_eq_abs, sq_abs, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    have hcs : (A i 0 * v 0 + A i 1 * v 1 + A i 2 * v 2) ^ 2 ≤
        (A i 0 ^ 2 + A i 1 ^ 2 + A i 2 ^ 2) * (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2) := by
      have hsq : 0 ≤ (A i 0 * v 1 - A i 1 * v 0) ^ 2 + (A i 0 * v 2 - A i 2 * v 0) ^ 2 +
          (A i 1 * v 2 - A i 2 * v 1) ^ 2 := by positivity
      linarith
    have ha2 : A i 0 ^ 2 + A i 1 ^ 2 + A i 2 ^ 2 ≤ 3 * C ^ 2 := by
      have h0 : A i 0 ^ 2 ≤ C ^ 2 := by
        rw [← sq_abs]; exact sq_le_sq' (by linarith [abs_nonneg (A i 0)]) (hA i 0)
      have h1 : A i 1 ^ 2 ≤ C ^ 2 := by
        rw [← sq_abs]; exact sq_le_sq' (by linarith [abs_nonneg (A i 1)]) (hA i 1)
      have h2 : A i 2 ^ 2 ≤ C ^ 2 := by
        rw [← sq_abs]; exact sq_le_sq' (by linarith [abs_nonneg (A i 2)]) (hA i 2)
      linarith
    have hv2 : v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 = ‖v‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
      simp only [Real.norm_eq_abs, sq_abs]
    rw [hv2] at hcs
    exact hcs.trans (mul_le_mul_of_nonneg_right ha2 (sq_nonneg _))
  rw [Fin.sum_univ_three]
  have := add_le_add (add_le_add (hrow 0) (hrow 1)) (hrow 2)
  linarith

public lemma inner_mulVec_transpose_right (A : Matrix (Fin 3) (Fin 3) ℝ) (u v : Euclid3) :
    ⟪u, WithLp.toLp 2 (Aᵀ *ᵥ WithLp.ofLp v)⟫_ℝ =
      ⟪WithLp.toLp 2 (A *ᵥ WithLp.ofLp u), v⟫_ℝ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.mulVec, dotProduct,
    Matrix.transpose_apply, Fin.sum_univ_three]
  ring

public lemma adjugate_inv_of_isUnit_det {J : Matrix (Fin 3) (Fin 3) ℝ} (hJ : IsUnit J.det) :
    J⁻¹.adjugate = (J.det)⁻¹ • J := by
  have h1 := Matrix.mul_adjugate J⁻¹
  rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv'] at h1
  have h2 := congrArg (J * ·) h1
  rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv J hJ, Matrix.one_mul, Matrix.mul_smul,
    Matrix.mul_one] at h2
  exact h2

public lemma fderiv_orthoFlattenMap_det (φ : Eucl2D → ℝ) (δ : ℝ) (y : Euclid3) :
    (fderiv ℝ (orthoFlattenMap φ δ) y).det = (orthoFlattenJacMatrix φ δ y).det := by
  let B := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  have hmat : LinearMap.toMatrix B B (fderiv ℝ (orthoFlattenMap φ δ) y).toLinearMap =
      orthoFlattenJacMatrix φ δ y := by
    ext i j
    rw [LinearMap.toMatrix_apply, orthoFlattenJacMatrix_apply]
    simp [B]
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix B, hmat]

private lemma invJacMatrix_eq_inv {φ : Eucl2D → ℝ} {M : ℝ} (hM : 0 < M)
    (hφ_cd : ContDiff ℝ 1 φ) (hφ_bd : ∀ y', ‖fderiv ℝ φ y'‖ ≤ M)
    (hφ_lip : ∀ a b, ‖fderiv ℝ φ a - fderiv ℝ φ b‖ ≤ M * ‖a - b‖)
    {Θ : Euclid3 → Euclid3}
    (hcomp_left : ∀ y, (fderiv ℝ Θ (orthoFlattenMap φ (orthoFlattenDelta M) y)).comp
      (fderiv ℝ (orthoFlattenMap φ (orthoFlattenDelta M)) y) =
      ContinuousLinearMap.id ℝ Euclid3) (y : Euclid3) :
    (Matrix.of fun i j ↦
        fderiv ℝ Θ (orthoFlattenMap φ (orthoFlattenDelta M) y) (EuclideanSpace.single j 1) i) =
      (orthoFlattenJacMatrix φ (orthoFlattenDelta M) y)⁻¹ := by
  let δ := orthoFlattenDelta M
  let K : Matrix (Fin 3) (Fin 3) ℝ :=
    Matrix.of fun i j ↦ fderiv ℝ Θ (orthoFlattenMap φ δ y) (EuclideanSpace.single j 1) i
  have hKJ : K * orthoFlattenJacMatrix φ δ y = 1 := by
    ext i j
    have h1 := congrArg (fun T : Euclid3 →L[ℝ] Euclid3 ↦ T (EuclideanSpace.single j 1) i)
      (hcomp_left y)
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at h1
    have hde : fderiv ℝ (orthoFlattenMap φ δ) y (EuclideanSpace.single j 1) =
        ∑ k : Fin 3, orthoFlattenJacMatrix φ δ y k j • EuclideanSpace.single k 1 := by
      ext m; fin_cases m <;> simp [Fin.sum_univ_three, orthoFlattenJacMatrix_apply]
    rw [hde, map_sum] at h1
    have hsum : (K * orthoFlattenJacMatrix φ δ y) i j =
        (∑ k : Fin 3, fderiv ℝ Θ (orthoFlattenMap φ δ y)
          (orthoFlattenJacMatrix φ δ y k j • EuclideanSpace.single k 1)) i := by
      simp only [Matrix.mul_apply, K, Matrix.of_apply, map_smul, Fin.sum_univ_three,
        PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      ring
    rw [hsum, h1]
    fin_cases i <;> fin_cases j <;> simp
  have hdet_pos : 0 < (orthoFlattenJacMatrix φ δ y).det :=
    lt_of_lt_of_le (by norm_num) (det_orthoFlattenJacMatrix_ge hM hφ_cd hφ_bd hφ_lip y)
  have hunit : IsUnit (orthoFlattenJacMatrix φ δ y).det := isUnit_iff_ne_zero.mpr hdet_pos.ne'
  calc K = K * 1 := (Matrix.mul_one K).symm
    _ = K * (orthoFlattenJacMatrix φ δ y * (orthoFlattenJacMatrix φ δ y)⁻¹) := by
        rw [Matrix.mul_nonsing_inv _ hunit]
    _ = (K * orthoFlattenJacMatrix φ δ y) * (orthoFlattenJacMatrix φ δ y)⁻¹ :=
        (Matrix.mul_assoc _ _ _).symm
    _ = (orthoFlattenJacMatrix φ δ y)⁻¹ := by rw [hKJ, Matrix.one_mul]

private lemma fderiv_mulVec_of_clm (T : Euclid3 →L[ℝ] Euclid3) (v : Euclid3) :
    (Matrix.of fun i j ↦ T (EuclideanSpace.single j 1) i) *ᵥ WithLp.ofLp v =
      WithLp.ofLp (T v) := by
  ext i
  have hv : v = ∑ j : Fin 3, v j • EuclideanSpace.single j (1 : ℝ) := by
    ext k; fin_cases k <;> simp [Fin.sum_univ_three]
  conv_rhs => rw [hv, map_sum]
  simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, map_smul, Fin.sum_univ_three,
    PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

private lemma continuous_tangentialCoord3 : Continuous (tangentialCoord : Euclid3 → Eucl2D) :=
  (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦
    ((EuclideanSpace.proj (⟨i.1, by omega⟩ : Fin 3) : Euclid3 →L[ℝ] ℝ).continuous).congr
      fun a ↦ (tangentialCoord_apply a i).symm)

private lemma epigraph_isOpen {φ : Eucl2D → ℝ} (hφ : Continuous φ) :
    IsOpen {x : Euclid3 | φ (tangentialCoord x) < verticalCoord x} :=
  isOpen_lt (hφ.comp continuous_tangentialCoord3) (continuous_verticalCoord 3)

public lemma memLp_and_lpNorm_comp_orthoFlattenMap {E : Type*} [NormedAddCommGroup E]
    {φ : Eucl2D → ℝ} {M : ℝ} (hM : 0 < M)
    (hφ_cd : ContDiff ℝ 1 φ) (hφ_bd : ∀ y', ‖fderiv ℝ φ y'‖ ≤ M)
    (hφ_lip : ∀ a b, ‖fderiv ℝ φ a - fderiv ℝ φ b‖ ≤ M * ‖a - b‖)
    {s : Set Euclid3} (hs : MeasurableSet s) {f : Euclid3 → E}
    (hf : MemLp f 2 (volume.restrict (orthoFlattenMap φ (orthoFlattenDelta M) '' s))) :
    MemLp (fun y ↦ f (orthoFlattenMap φ (orthoFlattenDelta M) y)) 2 (volume.restrict s) ∧
      lpNorm (fun y ↦ f (orthoFlattenMap φ (orthoFlattenDelta M) y)) 2 (volume.restrict s) ≤
        2 * lpNorm f 2 (volume.restrict (orthoFlattenMap φ (orthoFlattenDelta M) '' s)) := by
  let δ := orthoFlattenDelta M
  let Ψ := orthoFlattenMap φ δ
  have hδ := orthoFlattenDelta_pos hM
  have hΨ_cd : ContDiff ℝ 1 Ψ := contDiff_orthoFlattenMap hM hφ_cd hφ_bd hφ_lip hδ
  obtain ⟨Θ, hΘΨ, _, _, _, _, _, _, _⟩ := exists_orthoFlattenInv hM hφ_cd hφ_bd hφ_lip
  have hΨ_inj : InjOn Ψ s := fun y₁ _ y₂ _ hy ↦ by
    have := congrArg Θ hy; rwa [hΘΨ, hΘΨ] at this
  have hΨ_fd : ∀ y ∈ s, HasFDerivWithinAt Ψ (fderiv ℝ Ψ y) s y := fun y _ ↦
    (hΨ_cd.differentiable one_ne_zero y).hasFDerivAt.hasFDerivWithinAt
  have hdet_ge : ∀ y, (1 / 4 : ℝ) ≤ |(fderiv ℝ Ψ y).det| := fun y ↦ by
    rw [fderiv_orthoFlattenMap_det]
    have hge := det_orthoFlattenJacMatrix_ge hM hφ_cd hφ_bd hφ_lip y
    rw [abs_of_pos (by linarith)]
    exact hge
  have hdet_cont : Continuous fun y ↦ ENNReal.ofReal |(fderiv ℝ Ψ y).det| := by
    have hcont_det : Continuous fun y ↦ (orthoFlattenJacMatrix φ δ y).det := by
      obtain ⟨_, L_det, _, hLdet, _, hdet_lip⟩ :=
        det_orthoFlattenJacMatrix_bounds_and_lipschitz hM hφ_cd hφ_bd hφ_lip
      exact (LipschitzWith.of_dist_le_mul (K := L_det.toNNReal) fun a b ↦ by
        rw [Real.coe_toNNReal L_det hLdet.le]
        simpa [Real.dist_eq, dist_eq_norm, δ] using hdet_lip a b).continuous
    exact ENNReal.continuous_ofReal.comp
      ((continuous_abs.comp hcont_det).congr fun y ↦ by
        dsimp only [Function.comp_def]; rw [fderiv_orthoFlattenMap_det])
  have hmeas : AEStronglyMeasurable (fun y ↦ f (Ψ y)) (volume.restrict s) := by
    let g := hf.aestronglyMeasurable.mk f
    have hg_sm : StronglyMeasurable g := hf.aestronglyMeasurable.stronglyMeasurable_mk
    have hfg : f =ᵐ[volume.restrict (Ψ '' s)] g := hf.aestronglyMeasurable.ae_eq_mk
    let N : Set Euclid3 := toMeasurable (volume.restrict (Ψ '' s)) {x | f x ≠ g x}
    have hN_meas : MeasurableSet N := measurableSet_toMeasurable _ _
    have hN_sub : {x | f x ≠ g x} ⊆ N := subset_toMeasurable _ _
    have hN_vol : volume.restrict (Ψ '' s) N = 0 := by
      rw [measure_toMeasurable]
      exact ae_iff.mp hfg
    refine (hg_sm.comp_measurable hΨ_cd.continuous.measurable).aestronglyMeasurable.congr ?_
    have hnull : ∫⁻ x in Ψ '' s, N.indicator (fun _ ↦ (1 : ℝ≥0∞)) x ∂volume = 0 := by
      rw [lintegral_indicator hN_meas, setLIntegral_const, one_mul, hN_vol]
    have hchg := lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hs hΨ_fd hΨ_inj
      (N.indicator (fun _ ↦ (1 : ℝ≥0∞)))
    rw [hnull] at hchg
    have hzero : (fun y ↦ ENNReal.ofReal |(fderiv ℝ Ψ y).det| *
        N.indicator (fun _ ↦ (1 : ℝ≥0∞)) (Ψ y)) =ᵐ[volume.restrict s] 0 := by
      refine (lintegral_eq_zero_iff' ?_).mp hchg.symm
      exact (hdet_cont.measurable.mul
        ((measurable_const.indicator hN_meas).comp hΨ_cd.continuous.measurable)).aemeasurable
    filter_upwards [hzero] with y hy
    by_contra hne
    have hmem : Ψ y ∈ N := hN_sub (Ne.symm hne)
    have hpos : ENNReal.ofReal |(fderiv ℝ Ψ y).det| ≠ 0 := by
      rw [ne_eq, ENNReal.ofReal_eq_zero]
      linarith [hdet_ge y]
    simp [hmem, hpos] at hy
  have hlint : ∫⁻ y in s, ‖f (Ψ y)‖ₑ ^ (2 : ℝ) ∂volume ≤
      4 * ∫⁻ x in Ψ '' s, ‖f x‖ₑ ^ (2 : ℝ) ∂volume := by
    have hchg := lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hs hΨ_fd hΨ_inj
      (fun x ↦ ‖f x‖ₑ ^ (2 : ℝ))
    rw [hchg, ← lintegral_const_mul' (4 : ℝ≥0∞) _ (by norm_num)]
    refine lintegral_mono fun y ↦ ?_
    rw [← mul_assoc]
    have h1 : (1 : ℝ≥0∞) ≤ 4 * ENNReal.ofReal |(fderiv ℝ Ψ y).det| := by
      have h4 : (4 : ℝ≥0∞) = ENNReal.ofReal 4 := by norm_num
      rw [h4, ← ENNReal.ofReal_mul (by norm_num)]
      have hge1 : (1 : ℝ) ≤ 4 * |(fderiv ℝ Ψ y).det| := by linarith [hdet_ge y]
      simpa using ENNReal.ofReal_le_ofReal hge1
    calc ‖f (Ψ y)‖ₑ ^ (2 : ℝ)
        = 1 * ‖f (Ψ y)‖ₑ ^ (2 : ℝ) := (one_mul _).symm
      _ ≤ (4 * ENNReal.ofReal |(fderiv ℝ Ψ y).det|) * ‖f (Ψ y)‖ₑ ^ (2 : ℝ) :=
          mul_le_mul_of_nonneg_right h1 zero_le
  have help : eLpNorm (fun y ↦ f (Ψ y)) 2 (volume.restrict s) ≤
      2 * eLpNorm f 2 (volume.restrict (Ψ '' s)) := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) hmeas,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) hf.aestronglyMeasurable]
    simp only [ENNReal.toReal_ofNat, one_div]
    have hpow := ENNReal.rpow_le_rpow hlint (by norm_num : (0 : ℝ) ≤ 2⁻¹)
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)] at hpow
    have h4 : (4 : ℝ≥0∞) ^ (2⁻¹ : ℝ) = 2 := by
      rw [show (4 : ℝ≥0∞) = (2 : ℝ≥0∞) ^ (2 : ℝ) by norm_num, ← ENNReal.rpow_mul]
      norm_num
    rwa [h4] at hpow
  have hmem : MemLp (fun y ↦ f (Ψ y)) 2 (volume.restrict s) :=
    lt_of_le_of_lt help (ENNReal.mul_lt_top ENNReal.ofNat_lt_top hf.eLpNorm_lt_top)
  refine ⟨hmem, ?_⟩
  rw [← toReal_eLpNorm, ← toReal_eLpNorm]
  have htr := ENNReal.toReal_mono (ENNReal.mul_ne_top (by norm_num) hf.eLpNorm_ne_top) help
  simpa [ENNReal.toReal_mul] using htr

private lemma lpNorm_le_const_mul_pointwise {E F : Type*} [NormedAddCommGroup E]
    [NormedAddCommGroup F] {μ : Measure Euclid3} {f : Euclid3 → E} {g : Euclid3 → F}
    {C : ℝ} (hC : 0 ≤ C) (hf_meas : AEStronglyMeasurable f μ) (hg : MemLp g 2 μ)
    (hpt : ∀ x, ‖f x‖ ≤ C * ‖g x‖) :
    MemLp f 2 μ ∧ lpNorm f 2 μ ≤ C * lpNorm g 2 μ := by
  have hf : MemLp f 2 μ := (hg.norm.const_mul C).mono' hf_meas (Eventually.of_forall hpt)
  refine ⟨hf, ?_⟩
  rw [← toReal_eLpNorm, ← toReal_eLpNorm]
  have hle : eLpNorm f 2 μ ≤ eLpNorm (C • (fun x ↦ ‖g x‖)) 2 μ :=
    eLpNorm_mono_ae hf_meas (Eventually.of_forall fun x ↦ by
      simp only [Pi.smul_apply, norm_smul, Real.norm_eq_abs, abs_of_nonneg hC,
        abs_of_nonneg (norm_nonneg _)]
      exact hpt x)
  have hCgn : MemLp (C • (fun x ↦ ‖g x‖)) 2 μ := hg.norm.const_smul C
  have h1 := ENNReal.toReal_mono hCgn.eLpNorm_ne_top hle
  rw [toReal_eLpNorm, toReal_eLpNorm, lpNorm_const_smul C (fun x ↦ ‖g x‖) μ (p := 2),
    Real.nnNorm_of_nonneg hC, NNReal.coe_mk] at h1
  have hgn : lpNorm (fun x ↦ ‖g x‖) 2 μ = lpNorm g 2 μ := by
    rw [← toReal_eLpNorm, ← toReal_eLpNorm]
    exact congrArg ENNReal.toReal (eLpNorm_norm g hg.aestronglyMeasurable)
  rw [toReal_eLpNorm, toReal_eLpNorm]
  rwa [hgn] at h1

end MatrixAndJacobianHelpers

section MollificationHelpers

private def stdBump (n : ℕ) : ContDiffBump (0 : Euclid3) where
  rIn := 1 / (2 * ((n : ℝ) + 1))
  rOut := 1 / ((n : ℝ) + 1)
  rIn_pos := by positivity
  rIn_lt_rOut := by
    have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    rw [one_div_lt_one_div (by positivity) hn]
    linarith

private lemma tendsto_stdBump_rOut :
    Tendsto (fun n : ℕ ↦ (stdBump n).rOut) atTop (nhds 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

private lemma hasWeakLineDerivOn_partialDerivReal_of_contDiff1 {f : Euclid3 → ℝ}
    (hf : ContDiff ℝ 1 f) (j : Fin 3) :
    TauCeti.HasWeakLineDerivOn volume topEuclid3P f (partialDerivReal j f)
      (EuclideanSpace.single j 1) := by
  have hfd : TauCeti.HasWeakFDerivOn volume topEuclid3P f (fderiv ℝ f) :=
    TauCeti.hasWeakFDerivOn_of_differentiableOn
      ((hf.continuous_fderiv one_ne_zero).locallyIntegrable.locallyIntegrableOn _)
      fun x _ ↦ hf.differentiable one_ne_zero x
  exact (hfd.hasWeakLineDerivOn (EuclideanSpace.single j 1)).congr_ae_deriv
    (Eventually.of_forall fun x ↦ (partialDerivReal_apply j f x).symm)

private lemma partialDerivReal_stdBump_convolution {f g : Euclid3 → ℝ} {j : Fin 3}
    (hwd : TauCeti.HasWeakLineDerivOn volume topEuclid3P f g (EuclideanSpace.single j 1))
    (hf_loc : LocallyIntegrable f volume) (n : ℕ) (x : Euclid3) :
    partialDerivReal j ((stdBump n).normed volume ⋆[lsmul ℝ ℝ, volume] f) x =
      ((stdBump n).normed volume ⋆[lsmul ℝ ℝ, volume] g) x := by
  let ρ := (stdBump n).normed volume
  have hρ_cd : ContDiff ℝ ∞ ρ := (stdBump n).contDiff_normed
  have hρ_cs : HasCompactSupport ρ := (stdBump n).hasCompactSupport_normed
  have hcd : ContDiff ℝ ∞ (ρ ⋆[lsmul ℝ ℝ, volume] f) :=
    hρ_cs.contDiff_convolution_left (lsmul ℝ ℝ) hρ_cd hf_loc
  have hflip_f : ρ ⋆[lsmul ℝ ℝ, volume] f = f ⋆[(lsmul ℝ ℝ).flip, volume] ρ :=
    (convolution_flip (L := lsmul ℝ ℝ)).symm
  have hflip_g : ρ ⋆[lsmul ℝ ℝ, volume] g = g ⋆[(lsmul ℝ ℝ).flip, volume] ρ :=
    (convolution_flip (L := lsmul ℝ ℝ)).symm
  rw [partialDerivReal_apply, ← (hcd.differentiable (by simp) x).lineDeriv_eq_fderiv, hflip_f,
    hflip_g]
  exact hwd.lineDeriv_convolution_right hf_loc ρ hρ_cd hρ_cs x fun _ _ ↦ trivial

private lemma tendsto_setIntegral_mul_stdBump_convolution {Ω : Set Euclid3} (hΩ : MeasurableSet Ω)
    {a f : Euclid3 → ℝ} (ha : MemLp a 2 (volume.restrict Ω)) (hf : MemLp f 2 volume) :
    Tendsto (fun n : ℕ ↦
        ∫ x in Ω, a x * ((stdBump n).normed volume ⋆[lsmul ℝ ℝ, volume] f) x)
      atTop (nhds (∫ x in Ω, a x * f x)) := by
  let a_ext : Euclid3 → ℝ := Ω.indicator a
  have ha_ext : MemLp a_ext 2 volume :=
    (memLp_indicator_iff_restrict hΩ.nullMeasurableSet).mpr ha
  have hlim := TauCeti.tendsto_integral_smul_normed_convolution (p := 2) (q := 2)
    tendsto_stdBump_rOut ha_ext hf
  have hrew : ∀ h : Euclid3 → ℝ,
      (∫ x, a_ext x • h x) = ∫ x in Ω, a x * h x := fun h ↦ by
    rw [← integral_indicator hΩ]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    by_cases hx : x ∈ Ω <;> simp [a_ext, hx]
  simpa only [hrew] using hlim

private lemma eventually_tsupport_stdBump_convolution_subset {Ω : Set Euclid3} (hΩ : IsOpen Ω)
    {f : Euclid3 → ℝ} (hf_cs : HasCompactSupport f) (hf_ts : tsupport f ⊆ Ω) :
    ∀ᶠ n : ℕ in atTop,
      tsupport ((stdBump n).normed volume ⋆[lsmul ℝ ℝ, volume] f) ⊆ Ω := by
  have hK : IsCompact (tsupport f) := hf_cs
  have hpos : ∃ ε : ℝ, 0 < ε ∧ ∀ x ∈ tsupport f, Metric.closedBall x ε ⊆ Ω := by
    by_cases hne : (tsupport f).Nonempty
    · have hsep : ∀ x ∈ tsupport f, ∃ r : ℝ, 0 < r ∧ Metric.closedBall x (2 * r) ⊆ Ω := by
        intro x hx
        obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hΩ x (hf_ts hx)
        refine ⟨δ / 3, by linarith, fun z hz ↦ hball ?_⟩
        rw [Metric.mem_ball]
        exact lt_of_le_of_lt (Metric.mem_closedBall.mp hz) (by linarith)
      choose r hr_pos hr_sub using hsep
      have hcov : tsupport f ⊆ ⋃ x : tsupport f, Metric.ball x.1 (r x.1 x.2) := fun x hx ↦
        mem_iUnion.mpr ⟨⟨x, hx⟩, Metric.mem_ball_self (hr_pos x hx)⟩
      obtain ⟨t, ht⟩ := hK.elim_finite_subcover (fun x : tsupport f ↦ Metric.ball x.1 (r x.1 x.2))
        (fun _ ↦ Metric.isOpen_ball) hcov
      have ht_ne : t.Nonempty := by
        obtain ⟨x₀, hx₀⟩ := hne
        obtain ⟨y, hy, _⟩ := mem_iUnion₂.mp (ht hx₀)
        exact ⟨y, hy⟩
      let ε := t.inf' ht_ne fun y ↦ r y.1 y.2
      have hε_pos : 0 < ε := (Finset.lt_inf'_iff ht_ne).mpr fun y _ ↦ hr_pos y.1 y.2
      refine ⟨ε, hε_pos, fun x hx z hz ↦ ?_⟩
      obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.mp (ht hx)
      have hε_le : ε ≤ r y.1 y.2 := Finset.inf'_le _ hy
      refine hr_sub y.1 y.2 ?_
      rw [Metric.mem_closedBall] at hz ⊢
      have h1 : dist z y.1 ≤ dist z x + dist x y.1 := dist_triangle z x y.1
      have h2 : dist x y.1 < r y.1 y.2 := Metric.mem_ball.mp hxy
      linarith
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      exact ⟨1, zero_lt_one, fun x hx ↦ by rw [hne] at hx; exact hx.elim⟩
  obtain ⟨ε, hε, hcb⟩ := hpos
  filter_upwards [tendsto_stdBump_rOut.eventually (Iio_mem_nhds hε)] with n hn
  have hsub_supp : tsupport ((stdBump n).normed volume ⋆[lsmul ℝ ℝ, volume] f) ⊆
      tsupport f + tsupport ((stdBump n).normed volume) :=
    closure_minimal
      ((support_convolution_subset_swap (lsmul ℝ ℝ)).trans <|
        add_subset_add subset_closure subset_closure)
      (hf_cs.isCompact.add (stdBump n).hasCompactSupport_normed).isClosed
  refine hsub_supp.trans fun z hz ↦ ?_
  rcases Set.mem_add.mp hz with ⟨x, hx, y, hy, rfl⟩
  rw [(stdBump n).tsupport_normed_eq, Metric.mem_closedBall, dist_zero_right] at hy
  refine hcb x hx ?_
  rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left]
  exact hy.trans hn.le

private lemma partialDerivReal_comm_contDiffP (i j : Fin 3) {φ : Euclid3 → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (x : Euclid3) :
    partialDerivReal i (partialDerivReal j φ) x = partialDerivReal j (partialDerivReal i φ) x := by
  have hd : DifferentiableAt ℝ (fderiv ℝ φ) x :=
    ((hφ.contDiffAt (x := x)).fderiv_right (m := 1) (by simp)).differentiableAt (by simp)
  have hstep : ∀ a b : Fin 3, partialDerivReal a (partialDerivReal b φ) x =
      fderiv ℝ (fderiv ℝ φ) x (EuclideanSpace.single a 1) (EuclideanSpace.single b 1) := by
    intro a b
    have hb : partialDerivReal b φ = fun y ↦ fderiv ℝ φ y (EuclideanSpace.single b 1) :=
      funext fun y ↦ partialDerivReal_apply b φ y
    rw [partialDerivReal_apply, hb, fderiv_clm_apply hd (differentiableAt_const _)]
    simp
  rw [hstep i j, hstep j i]
  exact ((hφ.contDiffAt (x := x)).isSymmSndFDerivAt (by simp)).eq _ _

private lemma weakSecondDeriv_symm_of_c1_lipschitz {f : Euclid3 → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (hf_cd : ContDiff ℝ 1 f)
    (hf_lip : ∀ x₁ x₂, ‖fderiv ℝ f x₁ - fderiv ℝ f x₂‖ ≤ L * ‖x₁ - x₂‖)
    (i j : Fin 3) :
    partialDerivReal j (partialDerivReal i f) =ᵐ[volume]
      partialDerivReal i (partialDerivReal j f) := by
  have hlip_pd (k : Fin 3) : ∀ x₁ ∈ (Set.univ : Set Euclid3), ∀ x₂ ∈ (Set.univ : Set Euclid3),
      |partialDerivReal k f x₁ - partialDerivReal k f x₂| ≤ L * ‖x₁ - x₂‖ := fun x₁ _ x₂ _ ↦ by
    rw [partialDerivReal_apply, partialDerivReal_apply]
    have hsub : fderiv ℝ f x₁ (EuclideanSpace.single k 1) -
        fderiv ℝ f x₂ (EuclideanSpace.single k 1) =
        (fderiv ℝ f x₁ - fderiv ℝ f x₂) (EuclideanSpace.single k 1) := rfl
    rw [hsub, ← Real.norm_eq_abs]
    calc ‖(fderiv ℝ f x₁ - fderiv ℝ f x₂) (EuclideanSpace.single k 1)‖
        ≤ ‖fderiv ℝ f x₁ - fderiv ℝ f x₂‖ * ‖(EuclideanSpace.single k (1 : ℝ) : Euclid3)‖ :=
          le_opNorm _ _
      _ = ‖fderiv ℝ f x₁ - fderiv ℝ f x₂‖ := by simp
      _ ≤ L * ‖x₁ - x₂‖ := hf_lip x₁ x₂
  obtain ⟨hwd_ji, htop_ji, hbd_ji⟩ :=
    hasMultiIndexWeakDeriv_partialDerivReal_of_lipschitzOn isOpen_univ hL (hlip_pd i) j
  obtain ⟨hwd_ij, htop_ij, hbd_ij⟩ :=
    hasMultiIndexWeakDeriv_partialDerivReal_of_lipschitzOn isOpen_univ hL (hlip_pd j) i
  have hloc_ji : LocallyIntegrable (partialDerivReal j (partialDerivReal i f)) volume := by
    have htop : MemLp (partialDerivReal j (partialDerivReal i f)) ∞ volume := by
      simpa [Measure.restrict_univ] using htop_ji
    exact htop.locallyIntegrable le_top
  have hloc_ij : LocallyIntegrable (partialDerivReal i (partialDerivReal j f)) volume := by
    have htop : MemLp (partialDerivReal i (partialDerivReal j f)) ∞ volume := by
      simpa [Measure.restrict_univ] using htop_ij
    exact htop.locallyIntegrable le_top
  have hdiff_zero : ∀ᵐ x ∂volume,
      partialDerivReal j (partialDerivReal i f) x -
        partialDerivReal i (partialDerivReal j f) x = 0 := by
    refine ae_eq_zero_of_integral_contDiff_smul_eq_zero (hloc_ji.sub hloc_ij)
      fun η hη_cd hη_cs ↦ ?_
    have hη_test : IsSmoothCompactSupportedOn Set.univ η := ⟨hη_cs, hη_cd, subset_univ _⟩
    have hηj_test : IsSmoothCompactSupportedOn Set.univ (partialDerivReal j η) :=
      ⟨hasCompactSupport_partialDerivReal j hη_cs, contDiff_partialDerivReal j hη_cd, subset_univ _⟩
    have hηi_test : IsSmoothCompactSupportedOn Set.univ (partialDerivReal i η) :=
      ⟨hasCompactSupport_partialDerivReal i hη_cs, contDiff_partialDerivReal i hη_cd, subset_univ _⟩
    have hf_wd (k : Fin 3) : HasMultiIndexWeakDeriv Set.univ (unitMultiIndex k) f
        (partialDerivReal k f) :=
      (hasMultiIndexWeakDeriv_unitMultiIndex_iff_hasWeakLineDerivOn isOpen_univ k).mpr
        (hasWeakLineDerivOn_partialDerivReal_of_contDiff1 hf_cd k)
    have h1 := hwd_ji.2.2 η hη_test
    have h2 := hwd_ij.2.2 η hη_test
    have h3 := (hf_wd i).2.2 (partialDerivReal j η) hηj_test
    have h4 := (hf_wd j).2.2 (partialDerivReal i η) hηi_test
    simp only [Measure.restrict_univ, multiIndexAbs_unitMultiIndex, pow_one, neg_mul, one_mul,
      multiIndexPartialDeriv_unitMultiIndex] at h1 h2 h3 h4
    have hcomm : (∫ x, f x * partialDerivReal i (partialDerivReal j η) x) =
        ∫ x, f x * partialDerivReal j (partialDerivReal i η) x :=
      integral_congr_ae (Eventually.of_forall fun x ↦ by
        dsimp only; rw [partialDerivReal_comm_contDiffP i j hη_cd x])
    have hη_int : Integrable (fun x ↦ ‖η x‖ * L) volume :=
      (hη_cd.continuous.integrable_of_hasCompactSupport hη_cs).norm.mul_const L
    have hint1 : Integrable (fun x ↦ η x * partialDerivReal j (partialDerivReal i f) x) volume :=
      hη_int.mono' (hη_cd.continuous.aestronglyMeasurable.mul hloc_ji.aestronglyMeasurable)
        (Eventually.of_forall fun x ↦ by
          rw [Real.norm_eq_abs, abs_mul, ← Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_left (hbd_ji x (mem_univ x)) (norm_nonneg _))
    have hint2 : Integrable (fun x ↦ η x * partialDerivReal i (partialDerivReal j f) x) volume :=
      hη_int.mono' (hη_cd.continuous.aestronglyMeasurable.mul hloc_ij.aestronglyMeasurable)
        (Eventually.of_forall fun x ↦ by
          rw [Real.norm_eq_abs, abs_mul, ← Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_left (hbd_ij x (mem_univ x)) (norm_nonneg _))
    have hsub_int : (∫ x, η x • (partialDerivReal j (partialDerivReal i f) x -
          partialDerivReal i (partialDerivReal j f) x)) =
        (∫ x, partialDerivReal j (partialDerivReal i f) x * η x) -
        ∫ x, partialDerivReal i (partialDerivReal j f) x * η x := by
      have hL1 : (∫ x, partialDerivReal j (partialDerivReal i f) x * η x) =
          ∫ x, η x * partialDerivReal j (partialDerivReal i f) x :=
        integral_congr_ae (Eventually.of_forall fun x ↦ mul_comm _ _)
      have hL2 : (∫ x, partialDerivReal i (partialDerivReal j f) x * η x) =
          ∫ x, η x * partialDerivReal i (partialDerivReal j f) x :=
        integral_congr_ae (Eventually.of_forall fun x ↦ mul_comm _ _)
      rw [hL1, hL2, ← integral_sub hint1 hint2]
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      simp only [smul_eq_mul]; ring
    linarith
  filter_upwards [hdiff_zero] with x hx
  linarith

end MollificationHelpers

private lemma aestronglyMeasurable_euclid3_of_coords {μ : Measure Euclid3}
    {f : Euclid3 → Euclid3} (hf : ∀ i : Fin 3, AEStronglyMeasurable (fun x ↦ f x i) μ) :
    AEStronglyMeasurable f μ := by
  have hsum : f = fun x ↦ (f x 0 • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) +
      f x 1 • EuclideanSpace.single (1 : Fin 3) (1 : ℝ)) +
      f x 2 • EuclideanSpace.single (2 : Fin 3) (1 : ℝ) := by
    ext x k; fin_cases k <;> simp
  rw [hsum]
  exact (((hf 0).smul aestronglyMeasurable_const).add
    ((hf 1).smul aestronglyMeasurable_const)).add ((hf 2).smul aestronglyMeasurable_const)

private lemma setIntegral_inner_euclid3_eq_sum {s : Set Euclid3} {f g : Euclid3 → Euclid3}
    (hi : ∀ i : Fin 3, Integrable (fun x ↦ f x i * g x i) (volume.restrict s)) :
    (∫ x in s, ⟪f x, g x⟫_ℝ) =
      ((∫ x in s, f x 0 * g x 0) + ∫ x in s, f x 1 * g x 1) + ∫ x in s, f x 2 * g x 2 := by
  have h01 : (∫ x in s, f x 0 * g x 0) + ∫ x in s, f x 1 * g x 1 =
      ∫ x in s, (f x 0 * g x 0 + f x 1 * g x 1) := (integral_add (hi 0) (hi 1)).symm
  have h012 : (∫ x in s, (f x 0 * g x 0 + f x 1 * g x 1)) + ∫ x in s, f x 2 * g x 2 =
      ∫ x in s, ((f x 0 * g x 0 + f x 1 * g x 1) + f x 2 * g x 2) :=
    (integral_add ((hi 0).add (hi 1)) (hi 2)).symm
  rw [h01, h012]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_three]
  ring

section ContravariantAndCovariantPiola

private lemma orthoFlatten_setup {φ : Eucl2D → ℝ} {M : ℝ} (hM : 0 < M)
    (hφ_cd : ContDiff ℝ 1 φ) (hφ_bd : ∀ y', ‖fderiv ℝ φ y'‖ ≤ M)
    (hφ_lip : ∀ a b, ‖fderiv ℝ φ a - fderiv ℝ φ b‖ ≤ M * ‖a - b‖) :
    0 < orthoFlattenDelta M ∧
    ContDiff ℝ 1 (orthoFlattenMap φ (orthoFlattenDelta M)) ∧
    IsOpen {x : Euclid3 | φ (tangentialCoord x) < verticalCoord x} ∧
    IsOpen (euclideanUpperHalfSpace 3) := by
  have hδ := orthoFlattenDelta_pos hM
  exact ⟨hδ, contDiff_orthoFlattenMap hM hφ_cd hφ_bd hφ_lip hδ,
    epigraph_isOpen hφ_cd.continuous, isOpen_euclideanUpperHalfSpace 3⟩

/-- **Contravariant Piola transport** of real homogeneous normal trace from the $C^{1,1}$ epigraph
$\Omega_\varphi = \{x_3 > \varphi(x')\}$ to the upper half-space $\mathbb{R}^3_+$, via
$V(y) = (\det J(y))\,J(y)^{-1} u(\Psi(y))$ and $G(y) = (\det J(y))\,g(\Psi(y))$, with uniform
$L^2$ bounds depending only on $(\varphi, M)$. -/
public theorem contravariant_piola_zeroNormalTrace {φ : Eucl2D → ℝ} {M : ℝ} (hM : 0 < M)
    (hφ_cd : ContDiff ℝ 1 φ) (hφ_bd : ∀ y', ‖fderiv ℝ φ y'‖ ≤ M)
    (hφ_lip : ∀ a b, ‖fderiv ℝ φ a - fderiv ℝ φ b‖ ≤ M * ‖a - b‖) :
    let δ := orthoFlattenDelta M
    let Ψ := orthoFlattenMap φ δ
    let J := orthoFlattenJacMatrix φ δ
    let Ω_φ : Set Euclid3 := {x | φ (tangentialCoord x) < verticalCoord x}
    ∃ C_V C_G : ℝ, 0 < C_V ∧ 0 < C_G ∧
      ∀ (u : Euclid3 → Euclid3) (g : Euclid3 → ℝ),
        HasRealZeroNormalTraceOn Ω_φ u g →
        let V : Euclid3 → Euclid3 :=
          fun y ↦ WithLp.toLp 2 ((J y).det • ((J y)⁻¹ *ᵥ WithLp.ofLp (u (Ψ y))))
        let G : Euclid3 → ℝ := fun y ↦ (J y).det * g (Ψ y)
        HasRealZeroNormalTraceOn (euclideanUpperHalfSpace 3) V G ∧
        lpNorm V 2 (volume.restrict (euclideanUpperHalfSpace 3)) ≤
          C_V * lpNorm u 2 (volume.restrict Ω_φ) ∧
        lpNorm G 2 (volume.restrict (euclideanUpperHalfSpace 3)) ≤
          C_G * lpNorm g 2 (volume.restrict Ω_φ) := by
  dsimp only
  obtain ⟨hδ, hΨ_cd, hΩ_open, hH_open⟩ := orthoFlatten_setup hM hφ_cd hφ_bd hφ_lip
  let δ := orthoFlattenDelta M
  let Ψ := orthoFlattenMap φ δ
  let J := orthoFlattenJacMatrix φ δ
  let Ω_φ : Set Euclid3 := {x | φ (tangentialCoord x) < verticalCoord x}
  let Hpos : Set Euclid3 := euclideanUpperHalfSpace 3
  obtain ⟨Θ, hΘΨ, hΨΘ, hΘ_cd, ⟨C_Θ, hCΘ, hΘ_bd⟩, _, _, hcomp_left, himg⟩ :=
    exists_orthoFlattenInv hM hφ_cd hφ_bd hφ_lip
  have himg' : Ψ '' Hpos = Ω_φ := himg
  obtain ⟨C_det, L_det, hCdet, hLdet, hdet_bd, hdet_lip⟩ :=
    det_orthoFlattenJacMatrix_bounds_and_lipschitz hM hφ_cd hφ_bd hφ_lip
  obtain ⟨C_inv, L_inv, hCinv, hLinv, hinv_bd, hinv_lip⟩ :=
    inv_orthoFlattenJacMatrix_bounds_and_lipschitz hM hφ_cd hφ_bd hφ_lip
  let hΨ_homeo : Euclid3 ≃ₜ Euclid3 :=
    { toFun := Ψ, invFun := Θ, left_inv := hΘΨ, right_inv := hΨΘ,
      continuous_toFun := hΨ_cd.continuous, continuous_invFun := hΘ_cd.continuous }
  have hdet_cont : Continuous fun y ↦ (J y).det :=
    (LipschitzWith.of_dist_le_mul (K := L_det.toNNReal) fun a b ↦ by
      rw [Real.coe_toNNReal L_det hLdet.le]
      simpa [Real.dist_eq, dist_eq_norm, J, δ] using hdet_lip a b).continuous
  have hinv_cont (i j : Fin 3) : Continuous fun y ↦ (J y)⁻¹ i j :=
    (LipschitzWith.of_dist_le_mul (K := L_inv.toNNReal) fun a b ↦ by
      rw [Real.coe_toNNReal L_inv hLinv.le]
      simpa [Real.dist_eq, dist_eq_norm, J, δ] using hinv_lip a b i j).continuous
  have hK_eq : ∀ y,
      (Matrix.of fun i j ↦ fderiv ℝ Θ (Ψ y) (EuclideanSpace.single j 1) i) = (J y)⁻¹ :=
    invJacMatrix_eq_inv hM hφ_cd hφ_bd hφ_lip hcomp_left
  refine ⟨6 * C_det * C_inv, 2 * C_det, by positivity, by positivity, fun u g hnt ↦ ?_⟩
  let V : Euclid3 → Euclid3 :=
    fun y ↦ WithLp.toLp 2 ((J y).det • ((J y)⁻¹ *ᵥ WithLp.ofLp (u (Ψ y))))
  let G : Euclid3 → ℝ := fun y ↦ (J y).det * g (Ψ y)
  have hu_mem : MemLp u 2 (volume.restrict (Ψ '' Hpos)) := by rw [himg']; exact hnt.1
  have hg_mem : MemLp g 2 (volume.restrict (Ψ '' Hpos)) := by rw [himg']; exact hnt.2.1
  obtain ⟨huΨ_mem, huΨ_bd⟩ :=
    memLp_and_lpNorm_comp_orthoFlattenMap hM hφ_cd hφ_bd hφ_lip hH_open.measurableSet hu_mem
  obtain ⟨hgΨ_mem, hgΨ_bd⟩ :=
    memLp_and_lpNorm_comp_orthoFlattenMap hM hφ_cd hφ_bd hφ_lip hH_open.measurableSet hg_mem
  change lpNorm (fun y ↦ u (Ψ y)) 2 (volume.restrict Hpos) ≤
    2 * lpNorm u 2 (volume.restrict (Ψ '' Hpos)) at huΨ_bd
  change lpNorm (fun y ↦ g (Ψ y)) 2 (volume.restrict Hpos) ≤
    2 * lpNorm g 2 (volume.restrict (Ψ '' Hpos)) at hgΨ_bd
  rw [himg'] at huΨ_bd hgΨ_bd
  have hV_meas : AEStronglyMeasurable V (volume.restrict Hpos) := by
    have hmv : AEStronglyMeasurable (fun y ↦ WithLp.toLp 2 ((J y)⁻¹ *ᵥ WithLp.ofLp (u (Ψ y))))
        (volume.restrict Hpos) := by
      refine aestronglyMeasurable_euclid3_of_coords fun i ↦ ?_
      have hcoord (j : Fin 3) : AEStronglyMeasurable (fun y ↦ u (Ψ y) j) (volume.restrict Hpos) :=
        (EuclideanSpace.proj j : Euclid3 →L[ℝ] ℝ).continuous.comp_aestronglyMeasurable
          huΨ_mem.aestronglyMeasurable
      have hsum : (fun y ↦ ((J y)⁻¹ *ᵥ WithLp.ofLp (u (Ψ y))) i) =
          fun y ↦ ((J y)⁻¹ i 0 * u (Ψ y) 0 + (J y)⁻¹ i 1 * u (Ψ y) 1) +
            (J y)⁻¹ i 2 * u (Ψ y) 2 := by
        ext y; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      change AEStronglyMeasurable (fun y ↦ ((J y)⁻¹ *ᵥ WithLp.ofLp (u (Ψ y))) i) _
      rw [hsum]
      exact (((hinv_cont i 0).aestronglyMeasurable.mul (hcoord 0)).add
        ((hinv_cont i 1).aestronglyMeasurable.mul (hcoord 1))).add
        ((hinv_cont i 2).aestronglyMeasurable.mul (hcoord 2))
    have hsm : V = fun y ↦ (J y).det • WithLp.toLp 2 ((J y)⁻¹ *ᵥ WithLp.ofLp (u (Ψ y))) := by
      ext y i; simp [V]
    rw [hsm]
    exact hdet_cont.aestronglyMeasurable.smul hmv
  have hG_meas : AEStronglyMeasurable G (volume.restrict Hpos) :=
    hdet_cont.aestronglyMeasurable.mul hgΨ_mem.aestronglyMeasurable
  obtain ⟨hV_mem, hV_bd1⟩ := lpNorm_le_const_mul_pointwise (C := 3 * C_det * C_inv) (by positivity)
    hV_meas huΨ_mem fun y ↦ by
      have hdet_pos : 0 < (J y).det := by linarith [(hdet_bd y).1]
      have hsm : V y = (J y).det • WithLp.toLp 2 ((J y)⁻¹ *ᵥ WithLp.ofLp (u (Ψ y))) := by
        ext i; simp [V]
      rw [hsm, norm_smul, Real.norm_eq_abs, abs_of_pos hdet_pos]
      calc (J y).det * ‖WithLp.toLp 2 ((J y)⁻¹ *ᵥ WithLp.ofLp (u (Ψ y)))‖
          ≤ C_det * (3 * C_inv * ‖u (Ψ y)‖) := mul_le_mul (hdet_bd y).2
            (norm_mulVec_le_of_entry_le hCinv.le (hinv_bd y) _) (norm_nonneg _) hCdet.le
        _ = 3 * C_det * C_inv * ‖u (Ψ y)‖ := by ring
  obtain ⟨hG_mem, hG_bd1⟩ := lpNorm_le_const_mul_pointwise (C := C_det) hCdet.le
    hG_meas hgΨ_mem fun y ↦ by
      have hdet_pos : 0 < (J y).det := by linarith [(hdet_bd y).1]
      dsimp only [G]
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos hdet_pos, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (hdet_bd y).2 (abs_nonneg _)
  have hV_bd : lpNorm V 2 (volume.restrict Hpos) ≤
      6 * C_det * C_inv * lpNorm u 2 (volume.restrict Ω_φ) :=
    calc lpNorm V 2 (volume.restrict Hpos)
        ≤ 3 * C_det * C_inv * lpNorm (fun y ↦ u (Ψ y)) 2 (volume.restrict Hpos) := hV_bd1
      _ ≤ 3 * C_det * C_inv * (2 * lpNorm u 2 (volume.restrict Ω_φ)) :=
          mul_le_mul_of_nonneg_left huΨ_bd (by positivity)
      _ = 6 * C_det * C_inv * lpNorm u 2 (volume.restrict Ω_φ) := by ring
  have hG_bd : lpNorm G 2 (volume.restrict Hpos) ≤ 2 * C_det * lpNorm g 2 (volume.restrict Ω_φ) :=
    calc lpNorm G 2 (volume.restrict Hpos)
        ≤ C_det * lpNorm (fun y ↦ g (Ψ y)) 2 (volume.restrict Hpos) := hG_bd1
      _ ≤ C_det * (2 * lpNorm g 2 (volume.restrict Ω_φ)) :=
          mul_le_mul_of_nonneg_left hgΨ_bd hCdet.le
      _ = 2 * C_det * lpNorm g 2 (volume.restrict Ω_φ) := by ring
  refine ⟨⟨hV_mem, hG_mem, fun ψ hψ_cs hψ_cd ↦ ?_⟩, hV_bd, hG_bd⟩
  let φ_push : Euclid3 → ℝ := fun x ↦ ψ (Θ x)
  have hφp_cd : ContDiff ℝ 1 φ_push := (hψ_cd.of_le (by simp)).comp hΘ_cd
  have hφp_cs : HasCompactSupport φ_push := by
    simpa [Function.comp_def, hΨ_homeo, φ_push] using hψ_cs.comp_homeomorph hΨ_homeo.symm
  have hφp_mem : MemLp φ_push 2 volume :=
    hφp_cd.continuous.memLp_of_hasCompactSupport (p := 2) hφp_cs
  have hpd_mem (j : Fin 3) : MemLp (partialDerivReal j φ_push) 2 volume := by
    have hcont : Continuous (partialDerivReal j φ_push) :=
      ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j 1)).continuous.comp
        (hφp_cd.continuous_fderiv one_ne_zero)).congr fun x ↦ (partialDerivReal_apply j _ x).symm
    exact hcont.memLp_of_hasCompactSupport (p := 2) (hasCompactSupport_partialDerivReal j hφp_cs)
  have hgrad_push (x : Euclid3) :
      classicalGradReal φ_push x =
        WithLp.toLp 2 ((Matrix.of fun i j ↦ fderiv ℝ Θ x (EuclideanSpace.single j 1) i)ᵀ *ᵥ
          WithLp.ofLp (classicalGradReal ψ (Θ x))) := by
    have hfd : HasFDerivAt φ_push ((fderiv ℝ ψ (Θ x)).comp (fderiv ℝ Θ x)) x :=
      ((hψ_cd.of_le (by simp)).differentiable one_ne_zero (Θ x)).hasFDerivAt.comp x
        (hΘ_cd.differentiable one_ne_zero x).hasFDerivAt
    ext j
    rw [classicalGradReal_apply, partialDerivReal_apply, hfd.fderiv,
      ContinuousLinearMap.comp_apply]
    have hexp : fderiv ℝ Θ x (EuclideanSpace.single j 1) =
        ∑ i : Fin 3, (fderiv ℝ Θ x (EuclideanSpace.single j 1) i) •
          EuclideanSpace.single i (1 : ℝ) := by
      ext m; fin_cases m <;> simp [Fin.sum_univ_three]
    rw [hexp, map_sum]
    simp only [map_smul, smul_eq_mul, ← partialDerivReal_apply, Matrix.mulVec, dotProduct,
      Matrix.transpose_apply, Matrix.of_apply, classicalGradReal_apply, Fin.sum_univ_three]
  have heq_n : ∀ n : ℕ,
      (∫ x in Ω_φ, ⟪u x, classicalGradReal ((stdBump n).normed volume ⋆[lsmul ℝ ℝ, volume] φ_push)
          x⟫_ℝ) +
      ∫ x in Ω_φ, g x * ((stdBump n).normed volume ⋆[lsmul ℝ ℝ, volume] φ_push) x = 0 := by
    intro n
    let φ_n := (stdBump n).normed volume ⋆[lsmul ℝ ℝ, volume] φ_push
    have hφn_cs : HasCompactSupport φ_n :=
      (stdBump n).hasCompactSupport_normed.convolution (lsmul ℝ ℝ) hφp_cs
    have hφn_cd : ContDiff ℝ ∞ φ_n :=
      (stdBump n).hasCompactSupport_normed.contDiff_convolution_left (lsmul ℝ ℝ)
        (stdBump n).contDiff_normed hφp_cd.continuous.locallyIntegrable
    exact hnt.2.2 φ_n hφn_cs hφn_cd
  have hlim_g : Tendsto (fun n : ℕ ↦
        ∫ x in Ω_φ, g x * ((stdBump n).normed volume ⋆[lsmul ℝ ℝ, volume] φ_push) x)
      atTop (nhds (∫ x in Ω_φ, g x * φ_push x)) :=
    tendsto_setIntegral_mul_stdBump_convolution hΩ_open.measurableSet hnt.2.1 hφp_mem
  have hlim_j (j : Fin 3) : Tendsto (fun n : ℕ ↦
        ∫ x in Ω_φ, u x j * partialDerivReal j
          ((stdBump n).normed volume ⋆[lsmul ℝ ℝ, volume] φ_push) x)
      atTop (nhds (∫ x in Ω_φ, u x j * partialDerivReal j φ_push x)) := by
    have huj : MemLp (fun x ↦ u x j) 2 (volume.restrict Ω_φ) :=
      (EuclideanSpace.proj j : Euclid3 →L[ℝ] ℝ).comp_memLp' hnt.1
    have hlim := tendsto_setIntegral_mul_stdBump_convolution hΩ_open.measurableSet huj (hpd_mem j)
    refine hlim.congr fun n ↦ setIntegral_congr_fun hΩ_open.measurableSet fun x _ ↦ ?_
    rw [partialDerivReal_stdBump_convolution
      (hasWeakLineDerivOn_partialDerivReal_of_contDiff1 hφp_cd j)
      hφp_cd.continuous.locallyIntegrable n x]
  have hlim_u : Tendsto (fun n : ℕ ↦
        ∫ x in Ω_φ, ⟪u x, classicalGradReal ((stdBump n).normed volume ⋆[lsmul ℝ ℝ, volume] φ_push)
          x⟫_ℝ)
      atTop (nhds (∫ x in Ω_φ, ⟪u x, classicalGradReal φ_push x⟫_ℝ)) := by
    have hsum := ((hlim_j 0).add (hlim_j 1)).add (hlim_j 2)
    have hrhs : (∫ x in Ω_φ, ⟪u x, classicalGradReal φ_push x⟫_ℝ) =
        ((∫ x in Ω_φ, u x 0 * partialDerivReal 0 φ_push x) +
         ∫ x in Ω_φ, u x 1 * partialDerivReal 1 φ_push x) +
        ∫ x in Ω_φ, u x 2 * partialDerivReal 2 φ_push x :=
      setIntegral_inner_euclid3_eq_sum (f := u) (g := classicalGradReal φ_push) fun j ↦
        ((EuclideanSpace.proj j : Euclid3 →L[ℝ] ℝ).comp_memLp' hnt.1).integrable_mul
          ((hpd_mem j).mono_measure Measure.restrict_le_self)
    rw [hrhs]
    refine hsum.congr fun n ↦ ?_
    let φ_n := (stdBump n).normed volume ⋆[lsmul ℝ ℝ, volume] φ_push
    have hφn_cs : HasCompactSupport φ_n :=
      (stdBump n).hasCompactSupport_normed.convolution (lsmul ℝ ℝ) hφp_cs
    have hφn_cd : ContDiff ℝ ∞ φ_n :=
      (stdBump n).hasCompactSupport_normed.contDiff_convolution_left (lsmul ℝ ℝ)
        (stdBump n).contDiff_normed hφp_cd.continuous.locallyIntegrable
    exact (setIntegral_inner_euclid3_eq_sum (f := u) (g := classicalGradReal φ_n) fun j ↦
      ((EuclideanSpace.proj j : Euclid3 →L[ℝ] ℝ).comp_memLp' hnt.1).integrable_mul
        (((contDiff_partialDerivReal j hφn_cd).continuous.memLp_of_hasCompactSupport (p := 2)
          (hasCompactSupport_partialDerivReal j hφn_cs)).mono_measure
            Measure.restrict_le_self)).symm
  have hpush_eq : (∫ x in Ω_φ, ⟪u x, classicalGradReal φ_push x⟫_ℝ) +
      ∫ x in Ω_φ, g x * φ_push x = 0 :=
    tendsto_nhds_unique (hlim_u.add hlim_g) (by simp only [heq_n]; exact tendsto_const_nhds)
  have hΨ_inj : InjOn Ψ Hpos := fun y₁ _ y₂ _ hy ↦ by
    have := congrArg Θ hy; rwa [hΘΨ, hΘΨ] at this
  have hΨ_fd : ∀ y ∈ Hpos, HasFDerivWithinAt Ψ (fderiv ℝ Ψ y) Hpos y := fun y _ ↦
    (hΨ_cd.differentiable one_ne_zero y).hasFDerivAt.hasFDerivWithinAt
  have hchg_u : (∫ x in Ω_φ, ⟪u x, classicalGradReal φ_push x⟫_ℝ) =
      ∫ y in Hpos, ⟪V y, classicalGradReal ψ y⟫_ℝ := by
    rw [← himg', integral_image_eq_integral_abs_det_fderiv_smul volume hH_open.measurableSet
      hΨ_fd hΨ_inj]
    refine setIntegral_congr_fun hH_open.measurableSet fun y _ ↦ ?_
    have hdet_pos : 0 < (J y).det := by linarith [(hdet_bd y).1]
    rw [fderiv_orthoFlattenMap_det, abs_of_pos hdet_pos, smul_eq_mul, hgrad_push (Ψ y),
      hK_eq y, hΘΨ y, inner_mulVec_transpose_right]
    have hsm : V y = (J y).det • WithLp.toLp 2 ((J y)⁻¹ *ᵥ WithLp.ofLp (u (Ψ y))) := by
      ext i; simp [V]
    rw [hsm, inner_smul_left, conj_trivial]
  have hchg_g : (∫ x in Ω_φ, g x * φ_push x) = ∫ y in Hpos, G y * ψ y := by
    rw [← himg', integral_image_eq_integral_abs_det_fderiv_smul volume hH_open.measurableSet
      hΨ_fd hΨ_inj]
    refine setIntegral_congr_fun hH_open.measurableSet fun y _ ↦ ?_
    have hdet_pos : 0 < (J y).det := by linarith [(hdet_bd y).1]
    have hΘ_y : Θ (Ψ y) = y := hΘΨ y
    rw [fderiv_orthoFlattenMap_det, abs_of_pos hdet_pos, smul_eq_mul]
    simp only [φ_push, G, hΘ_y]
    ring
  rw [← hchg_u, ← hchg_g]
  exact hpush_eq

private lemma covariant_piola_weakCurl_identity {φ : Eucl2D → ℝ} {M L_Θ : ℝ} (hM : 0 < M)
    (hφ_cd : ContDiff ℝ 1 φ) (hφ_bd : ∀ y', ‖fderiv ℝ φ y'‖ ≤ M)
    (hφ_lip : ∀ a b, ‖fderiv ℝ φ a - fderiv ℝ φ b‖ ≤ M * ‖a - b‖)
    {Θ : Euclid3 → Euclid3}
    (hΘΨ : ∀ y, Θ (orthoFlattenMap φ (orthoFlattenDelta M) y) = y)
    (hΨΘ : ∀ x, orthoFlattenMap φ (orthoFlattenDelta M) (Θ x) = x)
    (hΘ_cd : ContDiff ℝ 1 Θ) (hLΘ : 0 ≤ L_Θ)
    (himg : orthoFlattenMap φ (orthoFlattenDelta M) '' euclideanUpperHalfSpace 3 =
      {x | φ (tangentialCoord x) < verticalCoord x})
    (hdet_bd : ∀ y, (1 / 4 : ℝ) ≤ (orthoFlattenJacMatrix φ (orthoFlattenDelta M) y).det)
    {K : Euclid3 → Matrix (Fin 3) (Fin 3) ℝ}
    (hK_def : ∀ x i j, K x i j = fderiv ℝ Θ x (EuclideanSpace.single j 1) i)
    (hK_eq : ∀ y, K (orthoFlattenMap φ (orthoFlattenDelta M) y) =
      (orthoFlattenJacMatrix φ (orthoFlattenDelta M) y)⁻¹)
    (hK_cont : ∀ i j : Fin 3, Continuous fun x ↦ K x i j)
    (hK_lip : ∀ k i : Fin 3, ∀ x₁ ∈ (Set.univ : Set Euclid3), ∀ x₂ ∈ (Set.univ : Set Euclid3),
      |K x₁ k i - K x₂ k i| ≤ L_Θ * ‖x₁ - x₂‖)
    (hK_symm : ∀ k i j : Fin 3,
      partialDerivReal j (fun x ↦ K x k i) =ᵐ[volume] partialDerivReal i (fun x ↦ K x k j))
    {u w : Euclid3 → Euclid3}
    (hcurl : HasRealWeakCurlOn {x | φ (tangentialCoord x) < verticalCoord x} u w)
    {Φ : Euclid3 → Euclid3} (hΦ : IsSmoothCompactRealVec3TestOn (euclideanUpperHalfSpace 3) Φ) :
    let δ := orthoFlattenDelta M
    let Ψ := orthoFlattenMap φ δ
    let J := orthoFlattenJacMatrix φ δ
    let W : Euclid3 → Euclid3 := fun y ↦ WithLp.toLp 2 ((J y)ᵀ *ᵥ WithLp.ofLp (u (Ψ y)))
    let H : Euclid3 → Euclid3 :=
      fun y ↦ WithLp.toLp 2 ((J y).det • ((J y)⁻¹ *ᵥ WithLp.ofLp (w (Ψ y))))
    (∫ y in euclideanUpperHalfSpace 3, ⟪W y, classicalCurlReal Φ y⟫_ℝ) =
      ∫ y in euclideanUpperHalfSpace 3, ⟪H y, Φ y⟫_ℝ := by
  dsimp only
  obtain ⟨_, hΨ_cd, hΩ_open, hH_open⟩ := orthoFlatten_setup hM hφ_cd hφ_bd hφ_lip
  let Ψ := orthoFlattenMap φ (orthoFlattenDelta M)
  let J := orthoFlattenJacMatrix φ (orthoFlattenDelta M)
  let Ω_φ : Set Euclid3 := {x | φ (tangentialCoord x) < verticalCoord x}
  let Hpos : Set Euclid3 := euclideanUpperHalfSpace 3
  let W : Euclid3 → Euclid3 := fun y ↦ WithLp.toLp 2 ((J y)ᵀ *ᵥ WithLp.ofLp (u (Ψ y)))
  let H : Euclid3 → Euclid3 :=
    fun y ↦ WithLp.toLp 2 ((J y).det • ((J y)⁻¹ *ᵥ WithLp.ofLp (w (Ψ y))))
  have himg' : Ψ '' Hpos = Ω_φ := himg
  let hΨ_homeo : Euclid3 ≃ₜ Euclid3 :=
    { toFun := Ψ, invFun := Θ, left_inv := hΘΨ, right_inv := hΨΘ,
      continuous_toFun := hΨ_cd.continuous, continuous_invFun := hΘ_cd.continuous }
  let Φ_push : Euclid3 → Euclid3 := fun x ↦ WithLp.toLp 2 ((K x)ᵀ *ᵥ WithLp.ofLp (Φ (Θ x)))
  let M_Φ : Euclid3 → Matrix (Fin 3) (Fin 3) ℝ :=
    fun y ↦ Matrix.of fun k m ↦ partialDerivReal m (fun z ↦ Φ z k) y
  let C_push : Euclid3 → Euclid3 :=
    fun x ↦ WithLp.toLp 2 ((K x).adjugate *ᵥ WithLp.ofLp (classicalCurlReal Φ (Θ x)))
  have hΦk_comp (k : Fin 3) :
      ContDiff ℝ 1 (fun x ↦ Φ (Θ x) k) ∧ HasCompactSupport (fun x ↦ Φ (Θ x) k) ∧
        tsupport (fun x ↦ Φ (Θ x) k) ⊆ Ω_φ := by
    refine ⟨((hΦ k).2.1.of_le (by simp)).comp hΘ_cd, ?_, ?_⟩
    · simpa [Function.comp_def, hΨ_homeo] using (hΦ k).1.comp_homeomorph hΨ_homeo.symm
    · refine (tsupport_comp_subset_preimage (fun y ↦ Φ y k) hΘ_cd.continuous).trans fun x hx ↦ ?_
      rw [← himg']
      exact ⟨Θ x, (hΦ k).2.2 hx, hΨΘ x⟩
  have hΦp_comp (i : Fin 3) :
      Continuous (fun x ↦ Φ_push x i) ∧ HasCompactSupport (fun x ↦ Φ_push x i) ∧
        tsupport (fun x ↦ Φ_push x i) ⊆ Ω_φ := by
    have hexp : (fun x ↦ Φ_push x i) =
        fun x ↦ (K x 0 i * Φ (Θ x) 0 + K x 1 i * Φ (Θ x) 1) + K x 2 i * Φ (Θ x) 2 := by
      ext x; simp [Φ_push, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Fin.sum_univ_three]
    have htm (k : Fin 3) : Continuous (fun x ↦ K x k i * Φ (Θ x) k) ∧
        HasCompactSupport (fun x ↦ K x k i * Φ (Θ x) k) ∧
        tsupport (fun x ↦ K x k i * Φ (Θ x) k) ⊆ Ω_φ :=
      ⟨(hK_cont k i).mul (hΦk_comp k).1.continuous, (hΦk_comp k).2.1.mul_left,
        (tsupport_mul_subset_right (f := fun x ↦ K x k i)
          (g := fun x ↦ Φ (Θ x) k)).trans (hΦk_comp k).2.2⟩
    rw [hexp]
    refine ⟨((htm 0).1.add (htm 1).1).add (htm 2).1,
      ((htm 0).2.1.add (htm 1).2.1).add (htm 2).2.1, ?_⟩
    exact (tsupport_add _ _).trans (union_subset
      ((tsupport_add _ _).trans (union_subset (htm 0).2.2 (htm 1).2.2)) (htm 2).2.2)
  have hΦp_mem (i : Fin 3) : MemLp (fun x ↦ Φ_push x i) 2 volume :=
    (hΦp_comp i).1.memLp_of_hasCompactSupport (p := 2) (hΦp_comp i).2.1
  let D_push (i j : Fin 3) (x : Euclid3) : ℝ :=
    ∑ k : Fin 3, (partialDerivReal j (fun z ↦ K z k i) x * Φ (Θ x) k +
      K x k i * partialDerivReal j (fun z ↦ Φ (Θ z) k) x)
  have hD_wd (i j : Fin 3) :
      TauCeti.HasWeakLineDerivOn volume topEuclid3P (fun x ↦ Φ_push x i) (D_push i j)
        (EuclideanSpace.single j 1) := by
    have htm_wd (k : Fin 3) : HasMultiIndexWeakDeriv Set.univ (unitMultiIndex j)
        (fun x ↦ K x k i * Φ (Θ x) k)
        (fun x ↦ partialDerivReal j (fun z ↦ K z k i) x * Φ (Θ x) k +
          K x k i * partialDerivReal j (fun z ↦ Φ (Θ z) k) x) :=
      hasMultiIndexWeakDeriv_mul_of_lipschitzOn isOpen_univ j hLΘ (hK_lip k i)
        ((hasMultiIndexWeakDeriv_unitMultiIndex_iff_hasWeakLineDerivOn isOpen_univ j).mpr
          (hasWeakLineDerivOn_partialDerivReal_of_contDiff1 (hΦk_comp k).1 j))
    have hexp : (fun x ↦ Φ_push x i) =
        fun x ↦ (K x 0 i * Φ (Θ x) 0 + K x 1 i * Φ (Θ x) 1) + K x 2 i * Φ (Θ x) 2 := by
      ext x; simp [Φ_push, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Fin.sum_univ_three]
    have hdexp : D_push i j = fun x ↦
        ((partialDerivReal j (fun z ↦ K z 0 i) x * Φ (Θ x) 0 +
            K x 0 i * partialDerivReal j (fun z ↦ Φ (Θ z) 0) x) +
          (partialDerivReal j (fun z ↦ K z 1 i) x * Φ (Θ x) 1 +
            K x 1 i * partialDerivReal j (fun z ↦ Φ (Θ z) 1) x)) +
          (partialDerivReal j (fun z ↦ K z 2 i) x * Φ (Θ x) 2 +
            K x 2 i * partialDerivReal j (fun z ↦ Φ (Θ z) 2) x) := by
      ext x; simp [D_push, Fin.sum_univ_three]
    rw [hexp, hdexp]
    exact (hasMultiIndexWeakDeriv_unitMultiIndex_iff_hasWeakLineDerivOn isOpen_univ j).mp
      (((htm_wd 0).add (htm_wd 1)).add (htm_wd 2))
  have hpd_chain (k j : Fin 3) (x : Euclid3) :
      partialDerivReal j (fun z ↦ Φ (Θ z) k) x =
        ∑ m : Fin 3, M_Φ (Θ x) k m * K x m j := by
    have hfd : HasFDerivAt (fun z ↦ Φ (Θ z) k)
        ((fderiv ℝ (fun y ↦ Φ y k) (Θ x)).comp (fderiv ℝ Θ x)) x :=
      (((hΦ k).2.1.of_le (by simp)).differentiable one_ne_zero (Θ x)).hasFDerivAt.comp x
        (hΘ_cd.differentiable one_ne_zero x).hasFDerivAt
    rw [partialDerivReal_apply, hfd.fderiv, ContinuousLinearMap.comp_apply]
    have hexp : fderiv ℝ Θ x (EuclideanSpace.single j 1) =
        ∑ m : Fin 3, (K x m j) • EuclideanSpace.single m (1 : ℝ) := by
      ext r; fin_cases r <;> simp [hK_def, Fin.sum_univ_three]
    rw [hexp, map_sum]
    simp only [map_smul, smul_eq_mul, ← partialDerivReal_apply, M_Φ, Matrix.of_apply,
      Fin.sum_univ_three]
    ring
  have hC_ae (i j l : Fin 3) (hijl : ∀ M : Matrix (Fin 3) (Fin 3) ℝ,
      matrixCurlVec M l = M i j - M j i) :
      (fun x ↦ D_push i j x - D_push j i x) =ᵐ[volume] fun x ↦ C_push x l := by
    filter_upwards [hK_symm 0 i j, hK_symm 1 i j, hK_symm 2 i j] with x hx0 hx1 hx2
    have hA : (∑ k : Fin 3, partialDerivReal j (fun z ↦ K z k i) x * Φ (Θ x) k) =
        ∑ k : Fin 3, partialDerivReal i (fun z ↦ K z k j) x * Φ (Θ x) k := by
      simp only [Fin.sum_univ_three, hx0, hx1, hx2]
    have hB (a b : Fin 3) :
        (∑ k : Fin 3, K x k a * partialDerivReal b (fun z ↦ Φ (Θ z) k) x) =
          ((K x)ᵀ * M_Φ (Θ x) * K x) a b := by
      simp only [hpd_chain, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three]
      ring
    have hD_sub : D_push i j x - D_push j i x =
        ((K x)ᵀ * M_Φ (Θ x) * K x) i j - ((K x)ᵀ * M_Φ (Θ x) * K x) j i := by
      simp only [D_push, Finset.sum_add_distrib, hA, hB]
      ring
    rw [hD_sub, ← hijl ((K x)ᵀ * M_Φ (Θ x) * K x),
      matrixCurlVec_transpose_mul_mul (K x) (M_Φ (Θ x))]
    have hcl : matrixCurlVec (M_Φ (Θ x)) = classicalCurlReal Φ (Θ x) :=
      (classicalCurlReal_eq_matrixCurlVec Φ (Θ x)).symm
    rw [hcl]
  have hC_cont (l : Fin 3) : Continuous (fun x ↦ C_push x l) := by
    have hadj_cont (a b : Fin 3) : Continuous fun x ↦ (K x).adjugate a b := by
      fin_cases a <;> fin_cases b <;>
        simp only [Matrix.adjugate_fin_three, Matrix.of_apply, Matrix.cons_val',
          Matrix.cons_val_fin_one, Fin.isValue] <;>
        fun_prop
    have hcl_cont (m : Fin 3) : Continuous fun x ↦ classicalCurlReal Φ (Θ x) m := by
      have hc (a b : Fin 3) : Continuous fun x ↦ partialDerivReal a (fun y ↦ Φ y b) (Θ x) :=
        (contDiff_partialDerivReal a (hΦ b).2.1).continuous.comp hΘ_cd.continuous
      fin_cases m
      · exact (hc 1 2).sub (hc 2 1)
      · exact (hc 2 0).sub (hc 0 2)
      · exact (hc 0 1).sub (hc 1 0)
    have hexp : (fun x ↦ C_push x l) = fun x ↦
        ((K x).adjugate l 0 * classicalCurlReal Φ (Θ x) 0 +
          (K x).adjugate l 1 * classicalCurlReal Φ (Θ x) 1) +
        (K x).adjugate l 2 * classicalCurlReal Φ (Θ x) 2 := by
      ext x; simp [C_push, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    rw [hexp]
    exact (((hadj_cont l 0).mul (hcl_cont 0)).add ((hadj_cont l 1).mul (hcl_cont 1))).add
      ((hadj_cont l 2).mul (hcl_cont 2))
  have hC_cs (l : Fin 3) : HasCompactSupport (fun x ↦ C_push x l) := by
    have hcl_cs (m : Fin 3) : HasCompactSupport fun x ↦ classicalCurlReal Φ (Θ x) m := by
      have hc (a b : Fin 3) :
          HasCompactSupport fun x ↦ partialDerivReal a (fun y ↦ Φ y b) (Θ x) := by
        simpa [Function.comp_def, hΨ_homeo] using
          (hasCompactSupport_partialDerivReal a (hΦ b).1).comp_homeomorph hΨ_homeo.symm
      fin_cases m
      · exact (hc 1 2).sub (hc 2 1)
      · exact (hc 2 0).sub (hc 0 2)
      · exact (hc 0 1).sub (hc 1 0)
    have hexp : (fun x ↦ C_push x l) = fun x ↦
        ((K x).adjugate l 0 * classicalCurlReal Φ (Θ x) 0 +
          (K x).adjugate l 1 * classicalCurlReal Φ (Θ x) 1) +
        (K x).adjugate l 2 * classicalCurlReal Φ (Θ x) 2 := by
      ext x; simp [C_push, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    rw [hexp]
    exact (((hcl_cs 0).mul_left).add ((hcl_cs 1).mul_left)).add ((hcl_cs 2).mul_left)
  have hC_mem (l : Fin 3) : MemLp (fun x ↦ C_push x l) 2 volume :=
    (hC_cont l).memLp_of_hasCompactSupport (p := 2) (hC_cs l)
  let φ_conv (n : ℕ) (i : Fin 3) : Euclid3 → ℝ :=
    (stdBump n).normed volume ⋆[lsmul ℝ ℝ, volume] (fun z ↦ Φ_push z i)
  let Φ_n (n : ℕ) (x : Euclid3) : Euclid3 := WithLp.toLp 2 fun i ↦ φ_conv n i x
  have hΦn_apply (n : ℕ) (i : Fin 3) : (fun x ↦ Φ_n n x i) = φ_conv n i := rfl
  have hΦn_curl_eq (n : ℕ) (x : Euclid3) (l : Fin 3) :
      classicalCurlReal (Φ_n n) x l =
        ((stdBump n).normed volume ⋆[lsmul ℝ ℝ, volume] (fun z ↦ C_push z l)) x := by
    let ρ := (stdBump n).normed volume
    have hconv_sub (i j : Fin 3) (hijl : ∀ M : Matrix (Fin 3) (Fin 3) ℝ,
        matrixCurlVec M l = M i j - M j i) :
        partialDerivReal j (fun y ↦ Φ_n n y i) x - partialDerivReal i (fun y ↦ Φ_n n y j) x =
          (ρ ⋆[lsmul ℝ ℝ, volume] (fun z ↦ C_push z l)) x := by
      have h1 := partialDerivReal_stdBump_convolution (hD_wd i j) (hΦp_comp i).1.locallyIntegrable
        n x
      have h2 := partialDerivReal_stdBump_convolution (hD_wd j i) (hΦp_comp j).1.locallyIntegrable
        n x
      have hD_loc (a b : Fin 3) : LocallyIntegrable (D_push a b) volume := by
        have hloc := (hD_wd a b).locallyIntegrableOn_deriv
        rwa [topEuclid3P, TopologicalSpace.Opens.coe_top, locallyIntegrableOn_univ] at hloc
      have hint1 := ((stdBump n).hasCompactSupport_normed (μ := volume) |>.convolutionExists_left
        (lsmul ℝ ℝ) ((stdBump n).continuous_normed (μ := volume)) (hD_loc i j) x).integrable
      have hint2 := ((stdBump n).hasCompactSupport_normed (μ := volume) |>.convolutionExists_left
        (lsmul ℝ ℝ) ((stdBump n).continuous_normed (μ := volume)) (hD_loc j i) x).integrable
      rw [hΦn_apply, hΦn_apply]
      change partialDerivReal j (ρ ⋆[lsmul ℝ ℝ, volume] (fun z ↦ Φ_push z i)) x -
          partialDerivReal i (ρ ⋆[lsmul ℝ ℝ, volume] (fun z ↦ Φ_push z j)) x = _
      rw [h1, h2, convolution_def, convolution_def, convolution_def, ← integral_sub hint1 hint2]
      have hae_shift : ∀ᵐ t ∂volume,
          D_push i j (x - t) - D_push j i (x - t) = C_push (x - t) l :=
        (Measure.measurePreserving_sub_left volume x).quasiMeasurePreserving.ae (hC_ae i j l hijl)
      refine integral_congr_ae ?_
      filter_upwards [hae_shift] with t ht
      simp only [lsmul_apply, smul_eq_mul, ← mul_sub, ht, ρ]
    match l with
    | 0 => exact hconv_sub 2 1 fun _ ↦ rfl
    | 1 => exact hconv_sub 0 2 fun _ ↦ rfl
    | 2 => exact hconv_sub 1 0 fun _ ↦ rfl
  have hΦn_ev : ∀ᶠ n : ℕ in atTop, IsSmoothCompactRealVec3TestOn Ω_φ (Φ_n n) := by
    have h0 := eventually_tsupport_stdBump_convolution_subset hΩ_open (hΦp_comp 0).2.1
      (hΦp_comp 0).2.2
    have h1 := eventually_tsupport_stdBump_convolution_subset hΩ_open (hΦp_comp 1).2.1
      (hΦp_comp 1).2.2
    have h2 := eventually_tsupport_stdBump_convolution_subset hΩ_open (hΦp_comp 2).2.1
      (hΦp_comp 2).2.2
    filter_upwards [h0, h1, h2] with n hn0 hn1 hn2 i
    rw [hΦn_apply]
    have hcs : HasCompactSupport (φ_conv n i) :=
      (stdBump n).hasCompactSupport_normed.convolution (lsmul ℝ ℝ) (hΦp_comp i).2.1
    have hcd : ContDiff ℝ ∞ (φ_conv n i) :=
      (stdBump n).hasCompactSupport_normed.contDiff_convolution_left (lsmul ℝ ℝ)
        (stdBump n).contDiff_normed (hΦp_comp i).1.locallyIntegrable
    refine ⟨hcs, hcd, ?_⟩
    fin_cases i
    · exact hn0
    · exact hn1
    · exact hn2
  have hev_eq : ∀ᶠ n : ℕ in atTop,
      (∫ x in Ω_φ, ⟪u x, classicalCurlReal (Φ_n n) x⟫_ℝ) = ∫ x in Ω_φ, ⟪w x, Φ_n n x⟫_ℝ :=
    hΦn_ev.mono fun n hn ↦ hcurl.2.2 (Φ_n n) hn
  have hlim_L : Tendsto (fun n : ℕ ↦ ∫ x in Ω_φ, ⟪u x, classicalCurlReal (Φ_n n) x⟫_ℝ)
      atTop (nhds (∫ x in Ω_φ, ⟪u x, C_push x⟫_ℝ)) := by
    have hcomp (l : Fin 3) : Tendsto (fun n : ℕ ↦
          ∫ x in Ω_φ, u x l * classicalCurlReal (Φ_n n) x l)
        atTop (nhds (∫ x in Ω_φ, u x l * C_push x l)) := by
      have hul : MemLp (fun x ↦ u x l) 2 (volume.restrict Ω_φ) :=
        (EuclideanSpace.proj l : Euclid3 →L[ℝ] ℝ).comp_memLp' hcurl.1
      exact (tendsto_setIntegral_mul_stdBump_convolution hΩ_open.measurableSet hul
        (hC_mem l)).congr fun n ↦
        setIntegral_congr_fun hΩ_open.measurableSet fun x _ ↦ by rw [hΦn_curl_eq n x l]
    have hsum := ((hcomp 0).add (hcomp 1)).add (hcomp 2)
    have hrhs := setIntegral_inner_euclid3_eq_sum (s := Ω_φ) (f := u) (g := C_push) fun l ↦
      ((EuclideanSpace.proj l : Euclid3 →L[ℝ] ℝ).comp_memLp' hcurl.1).integrable_mul
        ((hC_mem l).mono_measure Measure.restrict_le_self)
    rw [hrhs]
    refine hsum.congr fun n ↦ (setIntegral_inner_euclid3_eq_sum (s := Ω_φ) (f := u)
        (g := classicalCurlReal (Φ_n n)) fun l ↦ ?_).symm
    have hconv_mem : MemLp (fun x ↦ classicalCurlReal (Φ_n n) x l) 2 volume := by
      have hconv_eq : (fun x ↦ classicalCurlReal (Φ_n n) x l) =
          (stdBump n).normed volume ⋆[lsmul ℝ ℝ, volume] (fun z ↦ C_push z l) :=
        funext fun x ↦ hΦn_curl_eq n x l
      rw [hconv_eq]
      exact (((stdBump n).hasCompactSupport_normed.contDiff_convolution_left (lsmul ℝ ℝ)
        ((stdBump n).contDiff_normed (n := (0 : ℕ∞)))
        (hC_cont l).locallyIntegrable).continuous).memLp_of_hasCompactSupport (p := 2)
          ((stdBump n).hasCompactSupport_normed.convolution (lsmul ℝ ℝ) (hC_cs l))
    exact ((EuclideanSpace.proj l : Euclid3 →L[ℝ] ℝ).comp_memLp' hcurl.1).integrable_mul
      (hconv_mem.mono_measure Measure.restrict_le_self)
  have hlim_R : Tendsto (fun n : ℕ ↦ ∫ x in Ω_φ, ⟪w x, Φ_n n x⟫_ℝ)
      atTop (nhds (∫ x in Ω_φ, ⟪w x, Φ_push x⟫_ℝ)) := by
    have hcomp (i : Fin 3) : Tendsto (fun n : ℕ ↦ ∫ x in Ω_φ, w x i * Φ_n n x i)
        atTop (nhds (∫ x in Ω_φ, w x i * Φ_push x i)) := by
      have hwi : MemLp (fun x ↦ w x i) 2 (volume.restrict Ω_φ) :=
        (EuclideanSpace.proj i : Euclid3 →L[ℝ] ℝ).comp_memLp' hcurl.2.1
      exact tendsto_setIntegral_mul_stdBump_convolution hΩ_open.measurableSet hwi (hΦp_mem i)
    have hsum := ((hcomp 0).add (hcomp 1)).add (hcomp 2)
    have hrhs := setIntegral_inner_euclid3_eq_sum (s := Ω_φ) (f := w) (g := Φ_push) fun i ↦
      ((EuclideanSpace.proj i : Euclid3 →L[ℝ] ℝ).comp_memLp' hcurl.2.1).integrable_mul
        ((hΦp_mem i).mono_measure Measure.restrict_le_self)
    rw [hrhs]
    refine hsum.congr fun n ↦ (setIntegral_inner_euclid3_eq_sum (s := Ω_φ) (f := w) (g := Φ_n n)
        fun i ↦ ?_).symm
    have hm : MemLp (φ_conv n i) 2 volume :=
      (((stdBump n).hasCompactSupport_normed.contDiff_convolution_left (lsmul ℝ ℝ)
        ((stdBump n).contDiff_normed (n := (0 : ℕ∞)))
        (hΦp_comp i).1.locallyIntegrable).continuous).memLp_of_hasCompactSupport (p := 2)
          ((stdBump n).hasCompactSupport_normed.convolution (lsmul ℝ ℝ) (hΦp_comp i).2.1)
    exact ((EuclideanSpace.proj i : Euclid3 →L[ℝ] ℝ).comp_memLp' hcurl.2.1).integrable_mul
      (hm.mono_measure Measure.restrict_le_self)
  have hpush_eq : (∫ x in Ω_φ, ⟪u x, C_push x⟫_ℝ) = ∫ x in Ω_φ, ⟪w x, Φ_push x⟫_ℝ :=
    tendsto_nhds_unique (hlim_L.congr' hev_eq) hlim_R
  have hΨ_inj : InjOn Ψ Hpos := fun y₁ _ y₂ _ hy ↦ by
    have := congrArg Θ hy; rwa [hΘΨ, hΘΨ] at this
  have hΨ_fd : ∀ y ∈ Hpos, HasFDerivWithinAt Ψ (fderiv ℝ Ψ y) Hpos y := fun y _ ↦
    (hΨ_cd.differentiable one_ne_zero y).hasFDerivAt.hasFDerivWithinAt
  have hchg_L : (∫ x in Ω_φ, ⟪u x, C_push x⟫_ℝ) =
      ∫ y in Hpos, ⟪W y, classicalCurlReal Φ y⟫_ℝ := by
    rw [← himg', integral_image_eq_integral_abs_det_fderiv_smul volume hH_open.measurableSet
      hΨ_fd hΨ_inj]
    refine setIntegral_congr_fun hH_open.measurableSet fun y _ ↦ ?_
    have hdet_pos : 0 < (J y).det := by linarith [hdet_bd y]
    have hunit : IsUnit (J y).det := isUnit_iff_ne_zero.mpr hdet_pos.ne'
    have hK_y : K (Ψ y) = (J y)⁻¹ := hK_eq y
    have hΘ_y : Θ (Ψ y) = y := hΘΨ y
    rw [fderiv_orthoFlattenMap_det, abs_of_pos hdet_pos, smul_eq_mul]
    simp only [C_push, hK_y, hΘ_y, adjugate_inv_of_isUnit_det hunit, Matrix.smul_mulVec]
    have hsm : WithLp.toLp 2 ((J y).det⁻¹ • (J y *ᵥ WithLp.ofLp (classicalCurlReal Φ y))) =
        (J y).det⁻¹ • WithLp.toLp 2 (J y *ᵥ WithLp.ofLp (classicalCurlReal Φ y)) := by
      ext i; simp
    rw [hsm, inner_smul_right, ← mul_assoc, mul_inv_cancel₀ hdet_pos.ne', one_mul]
    have htr := inner_mulVec_transpose_right (J y)ᵀ (u (Ψ y)) (classicalCurlReal Φ y)
    rwa [Matrix.transpose_transpose] at htr
  have hchg_R : (∫ x in Ω_φ, ⟪w x, Φ_push x⟫_ℝ) = ∫ y in Hpos, ⟪H y, Φ y⟫_ℝ := by
    rw [← himg', integral_image_eq_integral_abs_det_fderiv_smul volume hH_open.measurableSet
      hΨ_fd hΨ_inj]
    refine setIntegral_congr_fun hH_open.measurableSet fun y _ ↦ ?_
    have hdet_pos : 0 < (J y).det := by linarith [hdet_bd y]
    have hK_y : K (Ψ y) = (J y)⁻¹ := hK_eq y
    have hΘ_y : Θ (Ψ y) = y := hΘΨ y
    rw [fderiv_orthoFlattenMap_det, abs_of_pos hdet_pos, smul_eq_mul]
    simp only [Φ_push, hK_y, hΘ_y, inner_mulVec_transpose_right]
    have hsm : H y = (J y).det • WithLp.toLp 2 ((J y)⁻¹ *ᵥ WithLp.ofLp (w (Ψ y))) := by
      ext i; simp [H]
    rw [hsm, inner_smul_left, conj_trivial]
  rw [← hchg_L, ← hchg_R]
  exact hpush_eq

/-- **Covariant Piola transport** of real weak curl from the $C^{1,1}$ epigraph
$\Omega_\varphi = \{x_3 > \varphi(x')\}$ to the upper half-space $\mathbb{R}^3_+$, via
$W(y) = J(y)^\top u(\Psi(y))$ and $H(y) = (\det J(y))\,J(y)^{-1} w(\Psi(y))$, with uniform
$L^2$ bounds depending only on $(\varphi, M)$. -/
public theorem covariant_piola_weakCurl {φ : Eucl2D → ℝ} {M : ℝ} (hM : 0 < M)
    (hφ_cd : ContDiff ℝ 1 φ) (hφ_bd : ∀ y', ‖fderiv ℝ φ y'‖ ≤ M)
    (hφ_lip : ∀ a b, ‖fderiv ℝ φ a - fderiv ℝ φ b‖ ≤ M * ‖a - b‖) :
    let δ := orthoFlattenDelta M
    let Ψ := orthoFlattenMap φ δ
    let J := orthoFlattenJacMatrix φ δ
    let Ω_φ : Set Euclid3 := {x | φ (tangentialCoord x) < verticalCoord x}
    ∃ C_W C_H : ℝ, 0 < C_W ∧ 0 < C_H ∧
      ∀ (u w : Euclid3 → Euclid3),
        HasRealWeakCurlOn Ω_φ u w →
        let W : Euclid3 → Euclid3 := fun y ↦ WithLp.toLp 2 ((J y)ᵀ *ᵥ WithLp.ofLp (u (Ψ y)))
        let H : Euclid3 → Euclid3 :=
          fun y ↦ WithLp.toLp 2 ((J y).det • ((J y)⁻¹ *ᵥ WithLp.ofLp (w (Ψ y))))
        HasRealWeakCurlOn (euclideanUpperHalfSpace 3) W H ∧
        lpNorm W 2 (volume.restrict (euclideanUpperHalfSpace 3)) ≤
          C_W * lpNorm u 2 (volume.restrict Ω_φ) ∧
        lpNorm H 2 (volume.restrict (euclideanUpperHalfSpace 3)) ≤
          C_H * lpNorm w 2 (volume.restrict Ω_φ) := by
  dsimp only
  obtain ⟨_, _, _, hH_open⟩ := orthoFlatten_setup hM hφ_cd hφ_bd hφ_lip
  let δ := orthoFlattenDelta M
  let Ψ := orthoFlattenMap φ δ
  let J := orthoFlattenJacMatrix φ δ
  let Ω_φ : Set Euclid3 := {x | φ (tangentialCoord x) < verticalCoord x}
  let Hpos : Set Euclid3 := euclideanUpperHalfSpace 3
  obtain ⟨Θ, hΘΨ, hΨΘ, hΘ_cd, ⟨C_Θ, hCΘ, hΘ_bd⟩, ⟨L_Θ, hLΘ, hΘ_lip⟩, _, hcomp_left, himg⟩ :=
    exists_orthoFlattenInv hM hφ_cd hφ_bd hφ_lip
  obtain ⟨C_J, L_J, hCJ, hLJ, hJ_bd, hJ_lip⟩ :=
    orthoFlattenJacMatrix_bounds_and_lipschitz hM hφ_cd hφ_bd hφ_lip
  obtain ⟨C_det, L_det, hCdet, hLdet, hdet_bd, hdet_lip⟩ :=
    det_orthoFlattenJacMatrix_bounds_and_lipschitz hM hφ_cd hφ_bd hφ_lip
  obtain ⟨C_inv, L_inv, hCinv, hLinv, hinv_bd, hinv_lip⟩ :=
    inv_orthoFlattenJacMatrix_bounds_and_lipschitz hM hφ_cd hφ_bd hφ_lip
  have hJ_cont (i j : Fin 3) : Continuous fun y ↦ J y i j :=
    (LipschitzWith.of_dist_le_mul (K := L_J.toNNReal) fun a b ↦ by
      rw [Real.coe_toNNReal L_J hLJ.le]
      simpa [Real.dist_eq, dist_eq_norm, J, δ] using hJ_lip a b i j).continuous
  have hdet_cont : Continuous fun y ↦ (J y).det :=
    (LipschitzWith.of_dist_le_mul (K := L_det.toNNReal) fun a b ↦ by
      rw [Real.coe_toNNReal L_det hLdet.le]
      simpa [Real.dist_eq, dist_eq_norm, J, δ] using hdet_lip a b).continuous
  have hinv_cont (i j : Fin 3) : Continuous fun y ↦ (J y)⁻¹ i j :=
    (LipschitzWith.of_dist_le_mul (K := L_inv.toNNReal) fun a b ↦ by
      rw [Real.coe_toNNReal L_inv hLinv.le]
      simpa [Real.dist_eq, dist_eq_norm, J, δ] using hinv_lip a b i j).continuous
  let K : Euclid3 → Matrix (Fin 3) (Fin 3) ℝ :=
    fun x ↦ Matrix.of fun i j ↦ fderiv ℝ Θ x (EuclideanSpace.single j 1) i
  have hK_eq : ∀ y, K (Ψ y) = (J y)⁻¹ := invJacMatrix_eq_inv hM hφ_cd hφ_bd hφ_lip hcomp_left
  have hK_cont (i j : Fin 3) : Continuous fun x ↦ K x i j := by
    have h1 : Continuous fun x ↦ fderiv ℝ Θ x (EuclideanSpace.single j 1) :=
      (ContinuousLinearMap.apply ℝ Euclid3 (EuclideanSpace.single j 1)).continuous.comp
        (hΘ_cd.continuous_fderiv one_ne_zero)
    exact (EuclideanSpace.proj i : Euclid3 →L[ℝ] ℝ).continuous.comp h1
  have hK_lip (k i : Fin 3) : ∀ x₁ ∈ (Set.univ : Set Euclid3), ∀ x₂ ∈ (Set.univ : Set Euclid3),
      |K x₁ k i - K x₂ k i| ≤ L_Θ * ‖x₁ - x₂‖ := fun x₁ _ x₂ _ ↦ by
    have hsub : K x₁ k i - K x₂ k i =
        ((fderiv ℝ Θ x₁ - fderiv ℝ Θ x₂) (EuclideanSpace.single i 1)) k := rfl
    rw [hsub, ← Real.norm_eq_abs]
    calc ‖((fderiv ℝ Θ x₁ - fderiv ℝ Θ x₂) (EuclideanSpace.single i 1)) k‖
        ≤ ‖(fderiv ℝ Θ x₁ - fderiv ℝ Θ x₂) (EuclideanSpace.single i 1)‖ :=
          PiLp.norm_apply_le _ k
      _ ≤ ‖fderiv ℝ Θ x₁ - fderiv ℝ Θ x₂‖ * ‖(EuclideanSpace.single i (1 : ℝ) : Euclid3)‖ :=
          le_opNorm _ _
      _ = ‖fderiv ℝ Θ x₁ - fderiv ℝ Θ x₂‖ := by simp
      _ ≤ L_Θ * ‖x₁ - x₂‖ := hΘ_lip x₁ x₂
  have hK_symm (k i j : Fin 3) :
      partialDerivReal j (fun x ↦ K x k i) =ᵐ[volume]
        partialDerivReal i (fun x ↦ K x k j) := by
    have hΘk_cd : ContDiff ℝ 1 (fun x ↦ Θ x k) :=
      (EuclideanSpace.proj k : Euclid3 →L[ℝ] ℝ).contDiff.comp hΘ_cd
    have hΘk_lip : ∀ x₁ x₂, ‖fderiv ℝ (fun x ↦ Θ x k) x₁ - fderiv ℝ (fun x ↦ Θ x k) x₂‖ ≤
        L_Θ * ‖x₁ - x₂‖ := fun x₁ x₂ ↦ by
      have hfd (x : Euclid3) : fderiv ℝ (fun z ↦ Θ z k) x =
          (EuclideanSpace.proj k : Euclid3 →L[ℝ] ℝ).comp (fderiv ℝ Θ x) :=
        ((EuclideanSpace.proj k : Euclid3 →L[ℝ] ℝ).hasFDerivAt.comp x
          (hΘ_cd.differentiable one_ne_zero x).hasFDerivAt).fderiv
      rw [hfd x₁, hfd x₂, ← ContinuousLinearMap.comp_sub]
      calc ‖(EuclideanSpace.proj k : Euclid3 →L[ℝ] ℝ).comp (fderiv ℝ Θ x₁ - fderiv ℝ Θ x₂)‖
          ≤ ‖(EuclideanSpace.proj k : Euclid3 →L[ℝ] ℝ)‖ * ‖fderiv ℝ Θ x₁ - fderiv ℝ Θ x₂‖ :=
            opNorm_comp_le _ _
        _ ≤ 1 * (L_Θ * ‖x₁ - x₂‖) := mul_le_mul
            (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by
              simpa using PiLp.norm_apply_le v k)
            (hΘ_lip x₁ x₂) (norm_nonneg _) zero_le_one
        _ = L_Θ * ‖x₁ - x₂‖ := one_mul _
    have hK_as_pd (m : Fin 3) : (fun x ↦ K x k m) = partialDerivReal m (fun x ↦ Θ x k) := by
      ext x
      have hfd : HasFDerivAt (fun z ↦ Θ z k)
          ((EuclideanSpace.proj k : Euclid3 →L[ℝ] ℝ).comp (fderiv ℝ Θ x)) x :=
        (EuclideanSpace.proj k : Euclid3 →L[ℝ] ℝ).hasFDerivAt.comp x
          (hΘ_cd.differentiable one_ne_zero x).hasFDerivAt
      rw [partialDerivReal_apply, hfd.fderiv]
      rfl
    rw [hK_as_pd i, hK_as_pd j]
    exact weakSecondDeriv_symm_of_c1_lipschitz hLΘ.le hΘk_cd hΘk_lip i j
  refine ⟨6 * C_J, 6 * C_det * C_inv, by positivity, by positivity, fun u w hcurl ↦ ?_⟩
  have himg' : Ψ '' Hpos = Ω_φ := himg
  let W : Euclid3 → Euclid3 := fun y ↦ WithLp.toLp 2 ((J y)ᵀ *ᵥ WithLp.ofLp (u (Ψ y)))
  let H : Euclid3 → Euclid3 :=
    fun y ↦ WithLp.toLp 2 ((J y).det • ((J y)⁻¹ *ᵥ WithLp.ofLp (w (Ψ y))))
  have hu_mem : MemLp u 2 (volume.restrict (Ψ '' Hpos)) := by rw [himg']; exact hcurl.1
  have hw_mem : MemLp w 2 (volume.restrict (Ψ '' Hpos)) := by rw [himg']; exact hcurl.2.1
  obtain ⟨huΨ_mem, huΨ_bd⟩ :=
    memLp_and_lpNorm_comp_orthoFlattenMap hM hφ_cd hφ_bd hφ_lip hH_open.measurableSet hu_mem
  obtain ⟨hwΨ_mem, hwΨ_bd⟩ :=
    memLp_and_lpNorm_comp_orthoFlattenMap hM hφ_cd hφ_bd hφ_lip hH_open.measurableSet hw_mem
  change lpNorm (fun y ↦ u (Ψ y)) 2 (volume.restrict Hpos) ≤
    2 * lpNorm u 2 (volume.restrict (Ψ '' Hpos)) at huΨ_bd
  change lpNorm (fun y ↦ w (Ψ y)) 2 (volume.restrict Hpos) ≤
    2 * lpNorm w 2 (volume.restrict (Ψ '' Hpos)) at hwΨ_bd
  rw [himg'] at huΨ_bd hwΨ_bd
  have hW_meas : AEStronglyMeasurable W (volume.restrict Hpos) := by
    refine aestronglyMeasurable_euclid3_of_coords fun i ↦ ?_
    have hcoord (j : Fin 3) : AEStronglyMeasurable (fun y ↦ u (Ψ y) j) (volume.restrict Hpos) :=
      (EuclideanSpace.proj j : Euclid3 →L[ℝ] ℝ).continuous.comp_aestronglyMeasurable
        huΨ_mem.aestronglyMeasurable
    have hsum : (fun y ↦ ((J y)ᵀ *ᵥ WithLp.ofLp (u (Ψ y))) i) =
        fun y ↦ (J y 0 i * u (Ψ y) 0 + J y 1 i * u (Ψ y) 1) + J y 2 i * u (Ψ y) 2 := by
      ext y; simp [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Fin.sum_univ_three]
    change AEStronglyMeasurable (fun y ↦ ((J y)ᵀ *ᵥ WithLp.ofLp (u (Ψ y))) i) _
    rw [hsum]
    exact (((hJ_cont 0 i).aestronglyMeasurable.mul (hcoord 0)).add
      ((hJ_cont 1 i).aestronglyMeasurable.mul (hcoord 1))).add
      ((hJ_cont 2 i).aestronglyMeasurable.mul (hcoord 2))
  have hH_meas : AEStronglyMeasurable H (volume.restrict Hpos) := by
    have hmv : AEStronglyMeasurable (fun y ↦ WithLp.toLp 2 ((J y)⁻¹ *ᵥ WithLp.ofLp (w (Ψ y))))
        (volume.restrict Hpos) := by
      refine aestronglyMeasurable_euclid3_of_coords fun i ↦ ?_
      have hcoord (j : Fin 3) : AEStronglyMeasurable (fun y ↦ w (Ψ y) j) (volume.restrict Hpos) :=
        (EuclideanSpace.proj j : Euclid3 →L[ℝ] ℝ).continuous.comp_aestronglyMeasurable
          hwΨ_mem.aestronglyMeasurable
      have hsum : (fun y ↦ ((J y)⁻¹ *ᵥ WithLp.ofLp (w (Ψ y))) i) =
          fun y ↦ ((J y)⁻¹ i 0 * w (Ψ y) 0 + (J y)⁻¹ i 1 * w (Ψ y) 1) +
            (J y)⁻¹ i 2 * w (Ψ y) 2 := by
        ext y; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      change AEStronglyMeasurable (fun y ↦ ((J y)⁻¹ *ᵥ WithLp.ofLp (w (Ψ y))) i) _
      rw [hsum]
      exact (((hinv_cont i 0).aestronglyMeasurable.mul (hcoord 0)).add
        ((hinv_cont i 1).aestronglyMeasurable.mul (hcoord 1))).add
        ((hinv_cont i 2).aestronglyMeasurable.mul (hcoord 2))
    have hsm : H = fun y ↦ (J y).det • WithLp.toLp 2 ((J y)⁻¹ *ᵥ WithLp.ofLp (w (Ψ y))) := by
      ext y i; simp [H]
    rw [hsm]
    exact hdet_cont.aestronglyMeasurable.smul hmv
  obtain ⟨hW_mem, hW_bd1⟩ := lpNorm_le_const_mul_pointwise (C := 3 * C_J) (by positivity)
    hW_meas huΨ_mem fun y ↦
      norm_mulVec_le_of_entry_le hCJ.le (fun i j ↦ hJ_bd y j i) (u (Ψ y))
  obtain ⟨hH_mem, hH_bd1⟩ := lpNorm_le_const_mul_pointwise (C := 3 * C_det * C_inv) (by positivity)
    hH_meas hwΨ_mem fun y ↦ by
      have hdet_pos : 0 < (J y).det := by linarith [(hdet_bd y).1]
      have hsm : H y = (J y).det • WithLp.toLp 2 ((J y)⁻¹ *ᵥ WithLp.ofLp (w (Ψ y))) := by
        ext i; simp [H]
      rw [hsm, norm_smul, Real.norm_eq_abs, abs_of_pos hdet_pos]
      calc (J y).det * ‖WithLp.toLp 2 ((J y)⁻¹ *ᵥ WithLp.ofLp (w (Ψ y)))‖
          ≤ C_det * (3 * C_inv * ‖w (Ψ y)‖) := mul_le_mul (hdet_bd y).2
            (norm_mulVec_le_of_entry_le hCinv.le (hinv_bd y) _) (norm_nonneg _) hCdet.le
        _ = 3 * C_det * C_inv * ‖w (Ψ y)‖ := by ring
  have hW_bd : lpNorm W 2 (volume.restrict Hpos) ≤ 6 * C_J * lpNorm u 2 (volume.restrict Ω_φ) :=
    calc lpNorm W 2 (volume.restrict Hpos)
        ≤ 3 * C_J * lpNorm (fun y ↦ u (Ψ y)) 2 (volume.restrict Hpos) := hW_bd1
      _ ≤ 3 * C_J * (2 * lpNorm u 2 (volume.restrict Ω_φ)) :=
          mul_le_mul_of_nonneg_left huΨ_bd (by positivity)
      _ = 6 * C_J * lpNorm u 2 (volume.restrict Ω_φ) := by ring
  have hH_bd : lpNorm H 2 (volume.restrict Hpos) ≤
      6 * C_det * C_inv * lpNorm w 2 (volume.restrict Ω_φ) :=
    calc lpNorm H 2 (volume.restrict Hpos)
        ≤ 3 * C_det * C_inv * lpNorm (fun y ↦ w (Ψ y)) 2 (volume.restrict Hpos) := hH_bd1
      _ ≤ 3 * C_det * C_inv * (2 * lpNorm w 2 (volume.restrict Ω_φ)) :=
          mul_le_mul_of_nonneg_left hwΨ_bd (by positivity)
      _ = 6 * C_det * C_inv * lpNorm w 2 (volume.restrict Ω_φ) := by ring
  refine ⟨⟨hW_mem, hH_mem, fun Φ hΦ ↦ ?_⟩, hW_bd, hH_bd⟩
  exact covariant_piola_weakCurl_identity hM hφ_cd hφ_bd hφ_lip hΘΨ hΨΘ hΘ_cd hLΘ.le himg
    (fun y ↦ (hdet_bd y).1) (fun _ _ _ ↦ rfl) hK_eq hK_cont hK_lip hK_symm hcurl hΦ

end ContravariantAndCovariantPiola

end MeasureTheory
