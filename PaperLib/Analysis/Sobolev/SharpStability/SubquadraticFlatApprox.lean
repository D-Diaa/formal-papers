module

public import PaperLib.Analysis.Sobolev.SharpStability.RadialHardyWeights
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.Calculus.BumpFunction.Normed
public import Mathlib.Analysis.Convolution

import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Convolution.Jensen
import TauCeti.Analysis.Sobolev.Mollification.Basic
import TauCeti.Analysis.Sobolev.Poincare.Wirtinger.W1p
import TauCeti.MeasureTheory.Function.Holder
import TauCeti.MeasureTheory.Function.Lp.ApproximateIdentity
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Integral.Average
import TauCeti.MeasureTheory.Integral.NormRpow
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Subquadratic Flat-Origin Approximation Helpers (`1 < p ≤ 2`, `2 < p*`)

This module provides the foundational convolution, weighted Fubini–Jensen, interior
Poincaré–Wirtinger, doubly-truncated `C_c^∞` profile, `L^q` truncation error, and local
`L^p`-to-weighted-`L²` convergence lemmas used to approximate functions in `D^{1,p}_0(ℝⁿ)` and pass
linearized mass to the limit (`1 < p ≤ 2`, `2 < sobolevConjugate n p`).

## Main declarations

* `TauCeti.gradient_normed_convolution_d1p0`:
  smooth mollification `b.normed volume ⋆ fw` of `w ∈ D^{1,p}_0(ℝⁿ)` with gradient
  `b.normed volume ⋆ w.1`.
* `TauCeti.setLIntegral_weight_normed_convolution_sq_le`:
  weighted Fubini–Jensen bound for normalized bump convolutions on shifted domains.
* `TauCeti.flatOrigin_doubly_truncated_props`:
  membership in `flatOriginSubmodule n` and gradient formula for the doubly-truncated profile
  `χ_R * u - χ_r * (u - c)`.
* `TauCeti.eLpNorm_doubly_truncated_sub_le`:
  `L^q(ℝⁿ)` approximation bound for the doubly-truncated profile (`1 ≤ q`).
* `TauCeti.integral_mul_sq_le_eLpNorm_mul`:
  weighted `L²(W)` integrability and Hölder bound for `W ∈ L^{q/(q-2)}` and `g ∈ L^q` (`2 < q`).
* `TauCeti.tendsto_talentiLinMass_of_local_lp_d1p0`:
  convergence of `talentiLinMass` along bounded sequences in `D^{1,p}_0(ℝⁿ)` converging locally
  in `L^p(K)`.
-/

public section

noncomputable section

open ContinuousLinearMap Filter InnerProductSpace MeasureTheory Metric Module Real Set
  TopologicalSpace Topology
open scoped BigOperators ContDiff Convolution Distributions ENNReal Gradient NNReal
  RealInnerProductSpace

namespace TauCeti

private lemma volume_le_restrict_top_sub {n : ℕ} :
    (volume : Measure (EuclideanSpace ℝ (Fin n))) ≤
      (volume : Measure (EuclideanSpace ℝ (Fin n))).restrict
        ((⊤ : Opens (EuclideanSpace ℝ (Fin n))) : Set (EuclideanSpace ℝ (Fin n))) := by
  rw [Opens.coe_top, Measure.restrict_univ]

/-- Smooth mollification `b.normed volume ⋆ fw` of `w ∈ D^{1,p}_0(ℝⁿ)`:
gives `C^∞` functions in `L^{p*}(ℝⁿ)` with pointwise gradient `b.normed volume ⋆ w.1`. -/
theorem gradient_normed_convolution_d1p0 {n : ℕ} {p : ℝ}
    (hp : 1 < p) (hpn : p < n) [Fact ((1 : ℝ≥0∞) ≤ ENNReal.ofReal p)]
    (w : D1p0 (volume : Measure (EuclideanSpace ℝ (Fin n))) ⊤ (ENNReal.ofReal p))
    (b : ContDiffBump (0 : EuclideanSpace ℝ (Fin n))) :
    let E := EuclideanSpace ℝ (Fin n)
    let hexp := sobolevConjugate_inv_add_finrank_inv_of_pos (zero_lt_one.trans hp) hpn
    let fw : E → ℝ := D1p0.sobolevEmbeddingL hexp w
    let gw : E → E := w.1
    ContDiff ℝ ∞ (b.normed volume ⋆[lsmul ℝ ℝ, volume] fw) ∧
    MemLp (b.normed volume ⋆[lsmul ℝ ℝ, volume] fw)
      (ENNReal.ofReal (sobolevConjugate n p)) volume ∧
    ∀ x : E, gradient (b.normed volume ⋆[lsmul ℝ ℝ, volume] fw) x =
      (b.normed volume ⋆[lsmul ℝ ℝ, volume] gw) x := by
  intro E hexp fw gw
  have _ : Fact ((1 : ℝ≥0∞) ≤ ENNReal.ofReal (sobolevConjugate n p)) :=
    ⟨one_le_ofReal_sobolevConjugate hp hpn⟩
  have hfw_mem : MemLp fw (ENNReal.ofReal (sobolevConjugate n p)) volume :=
    (Lp.memLp (D1p0.sobolevEmbeddingL hexp w)).mono_measure volume_le_restrict_top_sub
  have hgw_mem : MemLp gw (ENNReal.ofReal p) volume :=
    (Lp.memLp w.1).mono_measure volume_le_restrict_top_sub
  have hfw_loc : LocallyIntegrable fw volume := hfw_mem.locallyIntegrable Fact.out
  have hgw_loc : LocallyIntegrable gw volume := hgw_mem.locallyIntegrable Fact.out
  have hsmooth : ContDiff ℝ ∞ (b.normed volume ⋆[lsmul ℝ ℝ, volume] fw) :=
    b.hasCompactSupport_normed.contDiff_convolution_left (lsmul ℝ ℝ) b.contDiff_normed hfw_loc
  have hconv_mem : MemLp (b.normed volume ⋆[lsmul ℝ ℝ, volume] fw)
      (ENNReal.ofReal (sobolevConjugate n p)) volume :=
    (Lp.memLp (normedBumpLp ENNReal.ofReal_ne_top b volume (hfw_mem.toLp fw))).ae_eq
      (normedBumpLp_ae_eq_convolution ENNReal.ofReal_ne_top b hfw_mem)
  refine ⟨hsmooth, hconv_mem, fun x ↦ ?_⟩
  have hwfd0 := D1p0.hasWeakFDerivOn_sobolevEmbeddingL ENNReal.ofReal_ne_top hexp w
  let toDualCLM : E →L[ℝ] StrongDual ℝ E :=
    (InnerProductSpace.toDual ℝ E).toContinuousLinearEquiv.toContinuousLinearMap
  have hU_mem : MemLp (fun y : E ↦ innerSL ℝ (gw y)) (ENNReal.ofReal p) volume :=
    hgw_mem.continuousLinearMap_comp (innerSL ℝ)
  have hU_loc : LocallyIntegrable (fun y : E ↦ innerSL ℝ (gw y)) volume :=
    hU_mem.locallyIntegrable Fact.out
  have hflip : (b.normed volume ⋆[lsmul ℝ ℝ, volume] fw) =
      (fw ⋆[(lsmul ℝ ℝ (E := ℝ)).flip, volume] b.normed volume) := by
    ext1 z; rw [convolution_flip]
  have hfd := hwfd0.fderiv_convolution_right hfw_loc hU_loc (b.normed volume)
    b.contDiff_normed b.hasCompactSupport_normed x (fun _ _ ↦ trivial)
  rw [← hflip] at hfd
  apply (InnerProductSpace.toDual ℝ E).injective
  rw [toDual_gradient, hfd, convolution_flip]
  have hInt := (b.hasCompactSupport_normed.convolutionExists_left (lsmul ℝ ℝ)
    (b.continuous_normed (μ := volume)) hgw_loc x).integrable
  simp only [convolution_def]
  have hcomm := toDualCLM.integral_comp_comm hInt
  dsimp only [toDualCLM, ContinuousLinearEquiv.coe_coe,
    LinearIsometryEquiv.coe_toContinuousLinearEquiv, Function.comp_def] at hcomm
  rw [← hcomm]
  refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
  ext v
  simp only [lsmul_apply, smul_apply, innerSL_apply_apply, map_smul]
  rw [InnerProductSpace.toDual_apply_apply]

/-- Pointwise Jensen inequality for the squared norm of a probability-bump convolution:
for `ρ = b.normed volume`, `‖(ρ ⋆ g) y‖² ≤ ∫ z, ρ z * ‖g (y - z)‖²`. -/
private lemma sq_norm_normed_convolution_le {n : ℕ}
    (b : ContDiffBump (0 : EuclideanSpace ℝ (Fin n)))
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hg : AEStronglyMeasurable g volume) (y : EuclideanSpace ℝ (Fin n)) :
    ENNReal.ofReal (‖(b.normed volume ⋆[lsmul ℝ ℝ, volume] g) y‖ ^ 2) ≤
      ∫⁻ z : EuclideanSpace ℝ (Fin n),
        ENNReal.ofReal (b.normed volume z) * ENNReal.ofReal (‖g (y - z)‖ ^ 2) := by
  have hconv : ConvexOn ℝ (Ici (0 : ℝ)) (fun t : ℝ ↦ t ^ 2) :=
    (convexOn_pow 2).subset (Ici_subset_Ici.mpr le_rfl) (convex_Ici 0)
  have hmono : MonotoneOn (fun t : ℝ ↦ t ^ 2) (Ici (0 : ℝ)) :=
    fun a ha c _ hac ↦ pow_le_pow_left₀ ha hac 2
  exact hconv.ofReal_map_norm_convolution_le_lintegral hmono
    (ae_of_all _ b.nonneg_normed) b.integral_normed hg y

/-- Unweighted `L²` Poincaré–Wirtinger inequality on `ball 0 s` (`0 < s`) for `C¹` functions:
`∫_{ball 0 s} (u - ⨍_{ball 0 s} u)^2 ≤ (2^(n + 1) * s)^2 * ∫_{ball 0 s} ‖∇u‖^2`. -/
theorem setIntegral_ball_sub_setAverage_sq_le {n : ℕ} {s : ℝ} (hs : 0 < s)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu_c1 : ContDiff ℝ 1 u) :
    ∫ y in ball (0 : EuclideanSpace ℝ (Fin n)) s,
        (u y - ⨍ z in ball (0 : EuclideanSpace ℝ (Fin n)) s, u z ∂volume) ^ 2 ≤
      (2 ^ (n + 1) * s) ^ 2 *
        ∫ y in ball (0 : EuclideanSpace ℝ (Fin n)) s, ‖gradient u y‖ ^ 2 := by
  let E := EuclideanSpace ℝ (Fin n)
  have hB_ne0 : (volume : Measure E) (ball 0 s) ≠ 0 := (measure_ball_pos volume 0 hs).ne'
  have hpw := setIntegral_norm_sub_setAverage_sq_le_of_convex (μ := volume)
    (convex_ball 0 s) isBounded_ball hu_c1 subset_rfl hB_ne0
  have hconst_le : ((volume : Measure E).real (ball 0 1) *
      diam (ball (0 : E) s) ^ (finrank ℝ E + 1) /
      (volume : Measure E).real (ball 0 s)) ≤ 2 ^ (n + 1) * s := by
    refine ((volume : Measure E).addHaar_real_ball_mul_diam_ball_pow_div_le (0 : E) hs).trans_eq ?_
    dsimp only [E]
    rw [finrank_euclideanSpace_fin]
  have hconst_nn : 0 ≤ (volume : Measure E).real (ball 0 1) *
      diam (ball (0 : E) s) ^ (finrank ℝ E + 1) /
      (volume : Measure E).real (ball 0 s) :=
    div_nonneg (mul_nonneg measureReal_nonneg (pow_nonneg diam_nonneg _)) measureReal_nonneg
  have h1 : ∫ y in ball (0 : E) s, (u y - ⨍ z in ball (0 : E) s, u z ∂volume) ^ 2 =
      ∫ y in ball (0 : E) s, ‖u y - ⨍ z in ball (0 : E) s, u z ∂volume‖ ^ 2 :=
    setIntegral_congr_fun measurableSet_ball fun y _ ↦ by rw [Real.norm_eq_abs, sq_abs]
  have h2 : ∫ y in ball (0 : E) s, ‖fderiv ℝ u y‖ ^ 2 =
      ∫ y in ball (0 : E) s, ‖gradient u y‖ ^ 2 :=
    setIntegral_congr_fun measurableSet_ball fun y _ ↦ by
      rw [← (InnerProductSpace.toDual ℝ E).norm_map, toDual_gradient]
  rw [h1]
  refine hpw.trans ?_
  rw [h2]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hconst_nn hconst_le 2)
    (integral_nonneg fun _ ↦ sq_nonneg _)

/-- Weighted Fubini–Jensen bound for a normalized bump convolution on a domain `S` with shifted
target domain `T`: if `w` is nonnegative measurable, `g` is a.e. strongly measurable, and for all
`y ∈ S` and `z ∈ ball 0 b.rOut` one has `y - z ∈ T` and `w y ≤ K * W (y - z)`, then
`∫⁻ y in S, w y * ‖(b.normed volume ⋆ g) y‖² ≤ K * ∫⁻ x in T, W x * ‖g x‖²`. -/
theorem setLIntegral_weight_normed_convolution_sq_le {n : ℕ}
    (b : ContDiffBump (0 : EuclideanSpace ℝ (Fin n)))
    {S T : Set (EuclideanSpace ℝ (Fin n))} (hS : MeasurableSet S) (hT : MeasurableSet T)
    {w W : EuclideanSpace ℝ (Fin n) → ℝ≥0∞} (hW : Measurable W)
    {K : ℝ≥0∞}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hg : AEStronglyMeasurable g volume)
    (hshift : ∀ y ∈ S, ∀ z ∈ ball (0 : EuclideanSpace ℝ (Fin n)) b.rOut,
      y - z ∈ T ∧ w y ≤ K * W (y - z)) :
    ∫⁻ y in S, w y * ENNReal.ofReal (‖(b.normed volume ⋆[lsmul ℝ ℝ, volume] g) y‖ ^ 2) ≤
      K * ∫⁻ x in T, W x * ENNReal.ofReal (‖g x‖ ^ 2) := by
  let E := EuclideanSpace ℝ (Fin n)
  let F : E → ℝ≥0∞ := T.indicator fun x ↦ W x * ENNReal.ofReal (‖g x‖ ^ 2)
  have hF_meas : AEMeasurable F volume :=
    (hW.aemeasurable.mul ((hg.norm.pow 2).aemeasurable.ennreal_ofReal)).indicator hT
  have hprod_meas : AEMeasurable
      (Function.uncurry fun (y z : E) ↦ ENNReal.ofReal (b.normed volume z) * F (y - z))
      (volume.prod volume) :=
    ((b.continuous_normed.measurable.ennreal_ofReal.comp measurable_snd).aemeasurable).mul
      (hF_meas.comp_quasiMeasurePreserving
        (quasiMeasurePreserving_sub_of_right_invariant volume volume))
  have hpt : ∀ y ∈ S, w y * ENNReal.ofReal (‖(b.normed volume ⋆[lsmul ℝ ℝ, volume] g) y‖ ^ 2) ≤
      K * ∫⁻ z : E, ENNReal.ofReal (b.normed volume z) * F (y - z) := fun y hy ↦ by
    calc w y * ENNReal.ofReal (‖(b.normed volume ⋆[lsmul ℝ ℝ, volume] g) y‖ ^ 2)
        ≤ w y * ∫⁻ z : E, ENNReal.ofReal (b.normed volume z) *
            ENNReal.ofReal (‖g (y - z)‖ ^ 2) :=
          mul_le_mul_of_nonneg_left (sq_norm_normed_convolution_le b hg y) zero_le
      _ = ∫⁻ z : E, w y * (ENNReal.ofReal (b.normed volume z) *
            ENNReal.ofReal (‖g (y - z)‖ ^ 2)) :=
          (lintegral_const_mul'' (w y)
            ((b.continuous_normed.measurable.ennreal_ofReal.aemeasurable).mul
              (((hg.norm.pow 2).aemeasurable.ennreal_ofReal).comp_quasiMeasurePreserving
                (quasiMeasurePreserving_sub_left_of_right_invariant volume y)))).symm
      _ ≤ ∫⁻ z : E, K * (ENNReal.ofReal (b.normed volume z) * F (y - z)) := by
          refine lintegral_mono fun z ↦ ?_
          by_cases hz : z ∈ ball (0 : E) b.rOut
          · obtain ⟨hyzT, hwy⟩ := hshift y hy z hz
            dsimp only [F]
            rw [indicator_of_mem hyzT]
            calc w y * (ENNReal.ofReal (b.normed volume z) * ENNReal.ofReal (‖g (y - z)‖ ^ 2))
                = ENNReal.ofReal (b.normed volume z) *
                    (w y * ENNReal.ofReal (‖g (y - z)‖ ^ 2)) := by ring
              _ ≤ ENNReal.ofReal (b.normed volume z) *
                    ((K * W (y - z)) * ENNReal.ofReal (‖g (y - z)‖ ^ 2)) :=
                  mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hwy zero_le) zero_le
              _ = K * (ENNReal.ofReal (b.normed volume z) *
                    (W (y - z) * ENNReal.ofReal (‖g (y - z)‖ ^ 2))) := by ring
          · have h0 : b.normed volume z = 0 := by
              by_contra hne
              exact hz (by rwa [← b.support_normed_eq (μ := volume)])
            rw [h0, ENNReal.ofReal_zero, zero_mul, mul_zero]; exact zero_le
      _ = K * ∫⁻ z : E, ENNReal.ofReal (b.normed volume z) * F (y - z) :=
          lintegral_const_mul'' K ((b.continuous_normed.measurable.ennreal_ofReal.aemeasurable).mul
            (hF_meas.comp_quasiMeasurePreserving
              (quasiMeasurePreserving_sub_left_of_right_invariant volume y)))
  have hswap : ∫⁻ y : E, (∫⁻ z : E, ENNReal.ofReal (b.normed volume z) * F (y - z)) =
      ∫⁻ x : E, F x := by
    rw [lintegral_lintegral_swap hprod_meas]
    have hstep (z : E) : ∫⁻ y : E, ENNReal.ofReal (b.normed volume z) * F (y - z) =
        ENNReal.ofReal (b.normed volume z) * ∫⁻ x : E, F x := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_sub_right_eq_self F z]
    simp_rw [hstep]
    rw [lintegral_mul_const'' _ b.continuous_normed.measurable.ennreal_ofReal.aemeasurable,
      ← ofReal_integral_eq_lintegral_ofReal b.integrable_normed (ae_of_all _ b.nonneg_normed),
      b.integral_normed, ENNReal.ofReal_one, one_mul]
  calc ∫⁻ y in S, w y * ENNReal.ofReal (‖(b.normed volume ⋆[lsmul ℝ ℝ, volume] g) y‖ ^ 2)
      ≤ ∫⁻ y in S, K * ∫⁻ z : E, ENNReal.ofReal (b.normed volume z) * F (y - z) :=
        setLIntegral_mono' hS hpt
    _ ≤ ∫⁻ y : E, K * ∫⁻ z : E, ENNReal.ofReal (b.normed volume z) * F (y - z) :=
        setLIntegral_le_lintegral _ _
    _ = K * ∫⁻ y : E, ∫⁻ z : E, ENNReal.ofReal (b.normed volume z) * F (y - z) :=
        lintegral_const_mul'' K hprod_meas.lintegral_prod_right'
    _ = K * ∫⁻ x : E, F x := by rw [hswap]
    _ = K * ∫⁻ x in T, W x * ENNReal.ofReal (‖g x‖ ^ 2) := by
        dsimp only [F]; rw [lintegral_indicator hT]

/-- Pointwise gradient formula and support/flatness properties of the doubly-truncated profile
`φ y = χ_R y * u y - χ_r y * (u y - c)` (`0 < r`, `2 * r < R`). -/
theorem flatOrigin_doubly_truncated_props {n : ℕ} {r R c : ℝ}
    (hr : 0 < r) (hrR : 2 * r < R)
    {χ_r χ_R u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hχr_smooth : ContDiff ℝ ∞ χ_r) (hχR_smooth : ContDiff ℝ ∞ χ_R)
    (hu_smooth : ContDiff ℝ ∞ u)
    (hχr_one : EqOn χ_r 1 (closedBall 0 r))
    (hχr_supp : tsupport χ_r ⊆ closedBall 0 (2 * r))
    (hχR_one : EqOn χ_R 1 (closedBall 0 R))
    (hχR_supp : tsupport χ_R ⊆ closedBall 0 (2 * R)) :
    let φ : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ χ_R y * u y - χ_r y * (u y - c)
    φ ∈ flatOriginSubmodule n ∧
    (∀ y : EuclideanSpace ℝ (Fin n),
      gradient φ y =
        (χ_R y - χ_r y) • gradient u y + u y • gradient χ_R y - (u y - c) • gradient χ_r y) ∧
    (∀ y ∉ closedBall (0 : EuclideanSpace ℝ (Fin n)) (2 * r) \ ball 0 r, gradient χ_r y = 0) ∧
    (∀ y ∉ closedBall (0 : EuclideanSpace ℝ (Fin n)) (2 * R) \ ball 0 R, gradient χ_R y = 0) := by
  let E := EuclideanSpace ℝ (Fin n)
  intro φ
  have hφ_smooth : ContDiff ℝ ∞ φ :=
    (hχR_smooth.mul hu_smooth).sub (hχr_smooth.mul (hu_smooth.sub contDiff_const))
  have hφ_cpt : HasCompactSupport φ := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 (2 * R)) ?_
    intro y hy
    by_contra hnot
    have hR0 : χ_R y = 0 := image_eq_zero_of_notMem_tsupport fun hts ↦ hnot (hχR_supp hts)
    have hr0 : χ_r y = 0 := image_eq_zero_of_notMem_tsupport fun hts ↦ hnot <|
      closedBall_subset_closedBall (by linarith) (hχr_supp hts)
    exact hy (by dsimp [φ]; rw [hR0, hr0]; ring)
  have hgrad_zero_shell : ∀ {ψ : E → ℝ} {a b : ℝ},
      EqOn ψ 1 (closedBall 0 a) → tsupport ψ ⊆ closedBall 0 b →
      ∀ y ∉ closedBall (0 : E) b \ ball 0 a, gradient ψ y = 0 := by
    intro ψ a b hone hsupp y hy
    by_cases hya : y ∈ ball (0 : E) a
    · have heq : ψ =ᶠ[𝓝 y] fun _ ↦ (1 : ℝ) :=
        Filter.eventually_of_mem (isOpen_ball.mem_nhds hya) fun z hz ↦
          hone (ball_subset_closedBall hz)
      simp [_root_.gradient, heq.fderiv_eq]
    · have hyb : y ∉ closedBall (0 : E) b := fun hb ↦ hy ⟨hb, hya⟩
      have heq : ψ =ᶠ[𝓝 y] fun _ ↦ (0 : ℝ) :=
        Filter.eventually_of_mem (isClosed_closedBall.isOpen_compl.mem_nhds hyb) fun z hz ↦
          image_eq_zero_of_notMem_tsupport fun hts ↦ hz (hsupp hts)
      simp [_root_.gradient, heq.fderiv_eq]
  have hφ_flat : ∀ y ∈ ball (0 : E) r, gradient φ y = 0 := fun y hy ↦ by
    have heq : φ =ᶠ[𝓝 y] fun _ ↦ c := by
      filter_upwards [isOpen_ball.mem_nhds hy] with z hz
      have hzr : z ∈ closedBall (0 : E) r := ball_subset_closedBall hz
      have hzR : z ∈ closedBall (0 : E) R := closedBall_subset_closedBall (by linarith) hzr
      have h1r : χ_r z = 1 := hχr_one hzr
      have h1R : χ_R z = 1 := hχR_one hzR
      dsimp only [φ]
      rw [h1R, h1r]; ring
    simp [_root_.gradient, heq.fderiv_eq]
  refine ⟨⟨hφ_smooth.of_le (by simp), hφ_cpt, r, hr, hφ_flat⟩, fun y ↦ ?_,
    hgrad_zero_shell hχr_one hχr_supp, hgrad_zero_shell hχR_one hχR_supp⟩
  have hdR : DifferentiableAt ℝ χ_R y := hχR_smooth.differentiable (by simp) y
  have hdr : DifferentiableAt ℝ χ_r y := hχr_smooth.differentiable (by simp) y
  have hdu : DifferentiableAt ℝ u y := hu_smooth.differentiable (by simp) y
  have hduc : DifferentiableAt ℝ (fun z ↦ u z - c) y := hdu.sub (differentiableAt_const c)
  apply (InnerProductSpace.toDual ℝ E).injective
  rw [toDual_gradient, map_sub, map_add, map_smul, map_smul, map_smul,
    toDual_gradient, toDual_gradient, toDual_gradient]
  have hf1 : fderiv ℝ φ y = fderiv ℝ (fun z ↦ χ_R z * u z) y -
      fderiv ℝ (fun z ↦ χ_r z * (u z - c)) y :=
    fderiv_fun_sub (hdR.mul hdu) (hdr.mul hduc)
  have hf2 := fderiv_fun_mul hdR hdu
  have hf3 := fderiv_fun_mul hdr hduc
  have hf4 : fderiv ℝ (fun z ↦ u z - c) y = fderiv ℝ u y := by
    simpa using fderiv_fun_sub hdu (differentiableAt_const c)
  rw [hf1, hf2, hf3, hf4]
  ext v; simp [sub_smul]; ring

/-- Auxiliary bound for `eLpNorm (c * χ_r) qE volume` where `c = ⨍_{ball 0 (3r)} u`. -/
private lemma eLpNorm_const_mul_cutoff_le {n : ℕ} {q r η : ℝ}
    (hq1 : 1 ≤ q) (hr : 0 < r)
    {χ_r u fw : EuclideanSpace ℝ (Fin n) → ℝ}
    (hχr_cont : Continuous χ_r) (hχr_range : range χ_r ⊆ Icc 0 1)
    (hχr_supp : tsupport χ_r ⊆ closedBall 0 (2 * r))
    (hu_fw : eLpNorm (u - fw) (ENNReal.ofReal q) volume ≤ ENNReal.ofReal η)
    (hfw_in : eLpNorm fw (ENNReal.ofReal q) (volume.restrict (ball 0 (4 * r))) ≤ ENNReal.ofReal η) :
    let c := ⨍ z in ball (0 : EuclideanSpace ℝ (Fin n)) (3 * r), u z ∂volume
    eLpNorm (fun y ↦ c * χ_r y) (ENNReal.ofReal q) volume ≤ 2 * ENNReal.ofReal η := by
  let E := EuclideanSpace ℝ (Fin n)
  intro c
  let qE : ℝ≥0∞ := ENNReal.ofReal q
  have hq_pos : 0 < q := zero_lt_one.trans_le hq1
  have hqE_one : 1 ≤ qE := ENNReal.one_le_ofReal.mpr hq1
  have hqE_pos : qE ≠ 0 := (ENNReal.ofReal_pos.mpr hq_pos).ne'
  have hqE_top : qE ≠ ⊤ := ENNReal.ofReal_ne_top
  have h3r_pos : 0 < 3 * r := by positivity
  have hB3_pos : 0 < (volume : Measure E) (ball 0 (3 * r)) := measure_ball_pos volume 0 h3r_pos
  have hB3_fin : (volume : Measure E) (ball 0 (3 * r)) ≠ ⊤ :=
    (isBounded_ball (x := (0 : E)) (r := 3 * r)).measure_lt_top.ne
  have hd4_m : AEStronglyMeasurable (fun y : E ↦ c * χ_r y) volume :=
    (continuous_const.mul hχr_cont).aestronglyMeasurable
  have hd4_ind : eLpNorm (fun y : E ↦ c * χ_r y) qE volume ≤
      eLpNorm (fun _ : E ↦ c) qE (volume.restrict (ball 0 (3 * r))) := by
    rw [← eLpNorm_indicator_eq_eLpNorm_restrict measurableSet_ball.nullMeasurableSet]
    refine eLpNorm_mono_eNorm hd4_m fun y ↦ ?_
    have hr_in := hχr_range (mem_range_self y)
    by_cases hyr : y ∈ ball (0 : E) (3 * r)
    · rw [Set.indicator_of_mem hyr, Real.eNorm_eq_ofReal_abs, Real.eNorm_eq_ofReal_abs,
        abs_mul, abs_of_nonneg hr_in.1]
      exact ENNReal.ofReal_le_ofReal (mul_le_of_le_one_right (abs_nonneg _) hr_in.2)
    · have h0 : χ_r y = 0 := image_eq_zero_of_notMem_tsupport fun hts ↦ hyr <|
        (closedBall_subset_ball (by linarith : 2 * r < 3 * r)) (hχr_supp hts)
      rw [h0, mul_zero, eNorm_zero]; exact zero_le
  have hres_ne : (volume : Measure E).restrict (ball 0 (3 * r)) ≠ 0 := by
    intro h0
    have := congrArg (fun μ : Measure E ↦ μ univ) h0
    rw [Measure.restrict_apply_univ, FunLike.coe_zero, Pi.zero_apply] at this
    exact hB3_pos.ne' this
  have hc_bound := enorm_setAverage_le (mu := volume) (f := u) (s := ball 0 (3 * r))
    (p := qE) hqE_one hqE_top
  rw [eLpNorm_const _ hqE_pos hres_ne, Measure.restrict_apply_univ] at hd4_ind
  have hexp_cancel : ‖c‖ₑ * (volume : Measure E) (ball 0 (3 * r)) ^ (1 / qE.toReal) ≤
      eLpNorm u qE (volume.restrict (ball 0 (3 * r))) := by
    calc ‖c‖ₑ * (volume : Measure E) (ball 0 (3 * r)) ^ (1 / qE.toReal)
        ≤ ((volume : Measure E) (ball 0 (3 * r)) ^ (-(qE.toReal)⁻¹) *
            eLpNorm u qE (volume.restrict (ball 0 (3 * r)))) *
            (volume : Measure E) (ball 0 (3 * r)) ^ (1 / qE.toReal) :=
          mul_le_mul_of_nonneg_right hc_bound zero_le
      _ = ((volume : Measure E) (ball 0 (3 * r)) ^ (-(qE.toReal)⁻¹) *
            (volume : Measure E) (ball 0 (3 * r)) ^ (qE.toReal)⁻¹) *
            eLpNorm u qE (volume.restrict (ball 0 (3 * r))) := by
          rw [one_div]; ring
      _ = eLpNorm u qE (volume.restrict (ball 0 (3 * r))) := by
          rw [← ENNReal.rpow_add _ _ hB3_pos.ne' hB3_fin, neg_add_cancel, ENNReal.rpow_zero,
            one_mul]
  have hu_B3 : eLpNorm u qE (volume.restrict (ball 0 (3 * r))) ≤ 2 * ENNReal.ofReal η := by
    have hrew : u = (u - fw) + fw := by ext y; simp
    calc eLpNorm u qE (volume.restrict (ball 0 (3 * r)))
        = eLpNorm ((u - fw) + fw) qE (volume.restrict (ball 0 (3 * r))) := by rw [← hrew]
      _ ≤ eLpNorm (u - fw) qE (volume.restrict (ball 0 (3 * r))) +
            eLpNorm fw qE (volume.restrict (ball 0 (3 * r))) :=
          eLpNorm_add_le hqE_one
      _ ≤ eLpNorm (u - fw) qE volume +
            eLpNorm fw qE (volume.restrict (ball 0 (4 * r))) :=
          add_le_add (eLpNorm_mono_measure _ Measure.restrict_le_self)
            (eLpNorm_mono_measure _
              (Measure.restrict_mono (ball_subset_ball (by linarith)) le_rfl))
      _ ≤ ENNReal.ofReal η + ENNReal.ofReal η := add_le_add hu_fw hfw_in
      _ = 2 * ENNReal.ofReal η := (two_mul _).symm
  exact hd4_ind.trans (hexp_cancel.trans hu_B3)

private lemma eLpNorm_one_sub_cutoff_mul_le {n : ℕ} {q R η : ℝ}
    {χ_R fw : EuclideanSpace ℝ (Fin n) → ℝ}
    (hχR_cont : Continuous χ_R) (hχR_range : range χ_R ⊆ Icc 0 1)
    (hχR_one : EqOn χ_R 1 (closedBall 0 R))
    (hfw_mem : MemLp fw (ENNReal.ofReal q) volume)
    (hfw_out : eLpNorm fw (ENNReal.ofReal q) (volume.restrict (closedBall 0 R)ᶜ) ≤
      ENNReal.ofReal η) :
    eLpNorm (fun y ↦ (1 - χ_R y) * fw y) (ENNReal.ofReal q) volume ≤ ENNReal.ofReal η := by
  let E := EuclideanSpace ℝ (Fin n)
  let qE : ℝ≥0∞ := ENNReal.ofReal q
  have hm : AEStronglyMeasurable (fun y : E ↦ (1 - χ_R y) * fw y) volume :=
    (continuous_const.sub hχR_cont).aestronglyMeasurable.mul hfw_mem.aestronglyMeasurable
  have hind : eLpNorm ((closedBall (0 : E) R)ᶜ.indicator fw) qE volume ≤ ENNReal.ofReal η := by
    rw [eLpNorm_indicator_eq_eLpNorm_restrict
      isClosed_closedBall.measurableSet.compl.nullMeasurableSet]
    exact hfw_out
  refine (eLpNorm_mono_eNorm hm fun y ↦ ?_).trans hind
  have hR_in := hχR_range (mem_range_self y)
  by_cases hyR : y ∈ closedBall (0 : E) R
  · have hR1 : χ_R y = 1 := hχR_one hyR
    rw [hR1, sub_self, zero_mul, eNorm_zero]; exact zero_le
  · rw [Set.indicator_of_mem (mem_compl hyR), Real.eNorm_eq_ofReal_abs,
      Real.eNorm_eq_ofReal_abs, abs_mul, abs_of_nonneg (sub_nonneg.mpr hR_in.2)]
    exact ENNReal.ofReal_le_ofReal (mul_le_of_le_one_left (abs_nonneg _) (by linarith [hR_in.1]))

private lemma eLpNorm_cutoff_mul_le {n : ℕ} {q r η : ℝ} (hr : 0 < r)
    {χ_r fw : EuclideanSpace ℝ (Fin n) → ℝ}
    (hχr_cont : Continuous χ_r) (hχr_range : range χ_r ⊆ Icc 0 1)
    (hχr_supp : tsupport χ_r ⊆ closedBall 0 (2 * r))
    (hfw_mem : MemLp fw (ENNReal.ofReal q) volume)
    (hfw_in : eLpNorm fw (ENNReal.ofReal q) (volume.restrict (ball 0 (4 * r))) ≤
      ENNReal.ofReal η) :
    eLpNorm (fun y ↦ χ_r y * fw y) (ENNReal.ofReal q) volume ≤ ENNReal.ofReal η := by
  let E := EuclideanSpace ℝ (Fin n)
  let qE : ℝ≥0∞ := ENNReal.ofReal q
  have hm : AEStronglyMeasurable (fun y : E ↦ χ_r y * fw y) volume :=
    hχr_cont.aestronglyMeasurable.mul hfw_mem.aestronglyMeasurable
  have hind : eLpNorm ((ball (0 : E) (4 * r)).indicator fw) qE volume ≤ ENNReal.ofReal η := by
    rw [eLpNorm_indicator_eq_eLpNorm_restrict measurableSet_ball.nullMeasurableSet]
    exact hfw_in
  refine (eLpNorm_mono_eNorm hm fun y ↦ ?_).trans hind
  have hr_in := hχr_range (mem_range_self y)
  by_cases hyr : y ∈ ball (0 : E) (4 * r)
  · rw [Set.indicator_of_mem hyr, Real.eNorm_eq_ofReal_abs, Real.eNorm_eq_ofReal_abs,
      abs_mul, abs_of_nonneg hr_in.1]
    exact ENNReal.ofReal_le_ofReal (mul_le_of_le_one_left (abs_nonneg _) hr_in.2)
  · have h0 : χ_r y = 0 := image_eq_zero_of_notMem_tsupport fun hts ↦ hyr <|
      (closedBall_subset_ball (by linarith : 2 * r < 4 * r)) (hχr_supp hts)
    rw [h0, zero_mul, eNorm_zero]; exact zero_le

private lemma ofReal_five_mul_eq {η : ℝ} (hη : 0 ≤ η) :
    ENNReal.ofReal η + ENNReal.ofReal η + ENNReal.ofReal η + 2 * ENNReal.ofReal η =
      ENNReal.ofReal (5 * η) := by
  rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul zero_le_two,
    ← ENNReal.ofReal_add hη hη,
    ← ENNReal.ofReal_add (by positivity) hη,
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1; ring

/-- Auxiliary `L^q(ℝⁿ)` error bound (`q ≥ 1`) for the doubly-truncated profile
`φ y = χ_R y * u y - χ_r y * (u y - c)` where `c = ⨍_{ball 0 (3r)} u`. -/
theorem eLpNorm_doubly_truncated_sub_le {n : ℕ} {q r R η : ℝ}
    (hq1 : 1 ≤ q) (hr : 0 < r) (_hrR : 2 * r < R) (hη : 0 < η)
    {χ_r χ_R u fw : EuclideanSpace ℝ (Fin n) → ℝ}
    (hχr_cont : Continuous χ_r) (hχr_range : range χ_r ⊆ Icc 0 1)
    (hχr_supp : tsupport χ_r ⊆ closedBall 0 (2 * r))
    (hχR_cont : Continuous χ_R) (hχR_range : range χ_R ⊆ Icc 0 1)
    (hχR_one : EqOn χ_R 1 (closedBall 0 R))
    (hu_mem : MemLp u (ENNReal.ofReal q) volume)
    (hfw_mem : MemLp fw (ENNReal.ofReal q) volume)
    (hu_fw : eLpNorm (u - fw) (ENNReal.ofReal q) volume ≤ ENNReal.ofReal η)
    (hfw_in : eLpNorm fw (ENNReal.ofReal q) (volume.restrict (ball 0 (4 * r))) ≤ ENNReal.ofReal η)
    (hfw_out : eLpNorm fw (ENNReal.ofReal q) (volume.restrict (closedBall 0 R)ᶜ) ≤
      ENNReal.ofReal η) :
    let c := ⨍ z in ball (0 : EuclideanSpace ℝ (Fin n)) (3 * r), u z ∂volume
    eLpNorm (fun y ↦ (χ_R y * u y - χ_r y * (u y - c)) - fw y) (ENNReal.ofReal q) volume ≤
      ENNReal.ofReal (5 * η) := by
  let E := EuclideanSpace ℝ (Fin n)
  intro c
  let qE : ℝ≥0∞ := ENNReal.ofReal q
  have hqE_one : 1 ≤ qE := ENNReal.one_le_ofReal.mpr hq1
  let d1 : E → ℝ := fun y ↦ (χ_R y - χ_r y) * (u y - fw y)
  let d2 : E → ℝ := fun y ↦ (1 - χ_R y) * fw y
  let d3 : E → ℝ := fun y ↦ χ_r y * fw y
  let d4 : E → ℝ := fun y ↦ c * χ_r y
  have hdecomp : (fun y ↦ (χ_R y * u y - χ_r y * (u y - c)) - fw y) = d1 - d2 - d3 + d4 := by
    ext y; dsimp [d1, d2, d3, d4]; ring
  have hd1_m : AEStronglyMeasurable d1 volume :=
    (hχR_cont.sub hχr_cont).aestronglyMeasurable.mul
      (hu_mem.aestronglyMeasurable.sub hfw_mem.aestronglyMeasurable)
  have hd1_le : eLpNorm d1 qE volume ≤ ENNReal.ofReal η := by
    refine (eLpNorm_mono_eNorm hd1_m fun y ↦ ?_).trans hu_fw
    dsimp [d1]
    have hR_in := hχR_range (mem_range_self y)
    have hr_in := hχr_range (mem_range_self y)
    have h1 : |χ_R y - χ_r y| ≤ 1 := abs_le.mpr ⟨by linarith [hR_in.1, hr_in.2],
      by linarith [hR_in.2, hr_in.1]⟩
    rw [Real.eNorm_eq_ofReal_abs, Real.eNorm_eq_ofReal_abs, abs_mul]
    exact ENNReal.ofReal_le_ofReal (mul_le_of_le_one_left (abs_nonneg _) h1)
  have hd2_le : eLpNorm d2 qE volume ≤ ENNReal.ofReal η :=
    eLpNorm_one_sub_cutoff_mul_le hχR_cont hχR_range hχR_one hfw_mem hfw_out
  have hd3_le : eLpNorm d3 qE volume ≤ ENNReal.ofReal η :=
    eLpNorm_cutoff_mul_le hr hχr_cont hχr_range hχr_supp hfw_mem hfw_in
  have hd4_le : eLpNorm d4 qE volume ≤ 2 * ENNReal.ofReal η :=
    eLpNorm_const_mul_cutoff_le hq1 hr hχr_cont hχr_range hχr_supp hu_fw hfw_in
  have h12 : eLpNorm (d1 - d2) qE volume ≤ eLpNorm d1 qE volume + eLpNorm d2 qE volume :=
    eLpNorm_sub_le hqE_one
  have h123 : eLpNorm (d1 - d2 - d3) qE volume ≤
      eLpNorm (d1 - d2) qE volume + eLpNorm d3 qE volume :=
    eLpNorm_sub_le hqE_one
  have h1234 : eLpNorm (d1 - d2 - d3 + d4) qE volume ≤
      eLpNorm (d1 - d2 - d3) qE volume + eLpNorm d4 qE volume :=
    eLpNorm_add_le hqE_one
  rw [hdecomp]
  calc eLpNorm (d1 - d2 - d3 + d4) qE volume
      ≤ eLpNorm (d1 - d2 - d3) qE volume + eLpNorm d4 qE volume := h1234
    _ ≤ eLpNorm (d1 - d2) qE volume + eLpNorm d3 qE volume + eLpNorm d4 qE volume :=
        add_le_add h123 le_rfl
    _ ≤ eLpNorm d1 qE volume + eLpNorm d2 qE volume + eLpNorm d3 qE volume +
          eLpNorm d4 qE volume :=
        add_le_add (add_le_add h12 le_rfl) le_rfl
    _ ≤ ENNReal.ofReal η + ENNReal.ofReal η + ENNReal.ofReal η + 2 * ENNReal.ofReal η :=
        add_le_add (add_le_add (add_le_add hd1_le hd2_le) hd3_le) hd4_le
    _ = ENNReal.ofReal (5 * η) := ofReal_five_mul_eq hη.le

/-- `eLpNorm` of `f^2` in `L^{r/2}` is bounded by `(eLpNorm f r)^2` for `2 ≤ r`. -/
private lemma eLpNorm_sq_le_sq_eLpNorm {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {r : ℝ} (hr2 : 2 ≤ r) {f : α → ℝ} (hf : MemLp f (ENNReal.ofReal r) μ) :
    MemLp (fun y ↦ f y ^ 2) (ENNReal.ofReal (r / 2)) μ ∧
      (eLpNorm (fun y ↦ f y ^ 2) (ENNReal.ofReal (r / 2)) μ).toReal ≤
        (eLpNorm f (ENNReal.ofReal r) μ).toReal ^ 2 := by
  have hr0 : 0 < r := by linarith
  have hs0 : 0 < r / 2 := by linarith
  have hfact : Fact ((1 : ℝ≥0∞) ≤ ENNReal.ofReal (r / 2)) :=
    ⟨ENNReal.one_le_ofReal.mpr ((le_div_iff₀ two_pos).mpr (by linarith))⟩
  have htriple : ENNReal.HolderTriple (ENNReal.ofReal r) (ENNReal.ofReal r)
      (ENNReal.ofReal (r / 2)) := by
    refine ⟨?_⟩
    rw [← ENNReal.ofReal_inv_of_pos hr0, ← ENNReal.ofReal_inv_of_pos hs0,
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1; field_simp [hr0.ne']; ring
  have _ : Fact ((1 : ℝ≥0∞) ≤ ENNReal.ofReal r) := ⟨ENNReal.one_le_ofReal.mpr (by linarith)⟩
  let B := ContinuousLinearMap.mul ℝ ℝ
  let H : Lp ℝ (ENNReal.ofReal (r / 2)) μ :=
    B.holder (ENNReal.ofReal (r / 2)) (hf.toLp f) (hf.toLp f)
  have hH_ae : (H : α → ℝ) =ᵐ[μ] fun y ↦ f y ^ 2 := by
    filter_upwards [B.coeFn_holder (r := ENNReal.ofReal (r / 2)) (hf.toLp f) (hf.toLp f),
      hf.coeFn_toLp] with y hy1 hy2
    rw [hy1, ContinuousLinearMap.mul_apply', hy2, sq]
  refine ⟨(Lp.memLp H).ae_eq hH_ae, ?_⟩
  rw [← eLpNorm_congr_ae hH_ae, ← Lp.norm_def, ← Lp.norm_toLp f hf]
  have hB1 : ‖B‖ ≤ 1 := ContinuousLinearMap.opNorm_mul_le ℝ ℝ
  calc ‖H‖ ≤ ‖B‖ * ‖hf.toLp f‖ * ‖hf.toLp f‖ :=
        B.norm_holder_apply_apply_le (r := ENNReal.ofReal (r / 2)) (hf.toLp f) (hf.toLp f)
    _ ≤ 1 * ‖hf.toLp f‖ * ‖hf.toLp f‖ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hB1 (norm_nonneg _)) (norm_nonneg _)
    _ = ‖hf.toLp f‖ ^ 2 := by ring

/-- Weighted `L^2(W)` integrability and Hölder bound for `W ∈ L^{q/(q-2)}(μ)` and
`g ∈ L^q(μ)` (`2 < q`). -/
theorem integral_mul_sq_le_eLpNorm_mul {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {q : ℝ} (hq2 : 2 < q) {W g : α → ℝ}
    (hW : MemLp W (ENNReal.ofReal (q / (q - 2))) μ) (hg : MemLp g (ENNReal.ofReal q) μ) :
    Integrable (fun y ↦ W y * g y ^ 2) μ ∧
      ‖∫ y, W y * g y ^ 2 ∂μ‖ ≤
        (eLpNorm W (ENNReal.ofReal (q / (q - 2))) μ).toReal *
          (eLpNorm g (ENNReal.ofReal q) μ).toReal ^ 2 := by
  have hq0 : 0 < q := by linarith
  have hq_sub : 0 < q - 2 := sub_pos.mpr hq2
  have hr_pos : 0 < q / (q - 2) := div_pos hq0 hq_sub
  have hs_pos : 0 < q / 2 := div_pos hq0 two_pos
  have hr_fact : Fact ((1 : ℝ≥0∞) ≤ ENNReal.ofReal (q / (q - 2))) :=
    ⟨ENNReal.one_le_ofReal.mpr ((le_div_iff₀ hq_sub).mpr (by linarith))⟩
  have hs_fact : Fact ((1 : ℝ≥0∞) ≤ ENNReal.ofReal (q / 2)) :=
    ⟨ENNReal.one_le_ofReal.mpr ((le_div_iff₀ two_pos).mpr (by linarith))⟩
  have hconj : (ENNReal.ofReal (q / (q - 2))).HolderConjugate (ENNReal.ofReal (q / 2)) := by
    refine ENNReal.holderConjugate_iff.mpr ?_
    rw [← ENNReal.ofReal_inv_of_pos hr_pos, ← ENNReal.ofReal_inv_of_pos hs_pos,
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    have hsum : (q / (q - 2))⁻¹ + (q / 2)⁻¹ = 1 := by field_simp [hq0.ne', hq_sub.ne']; ring
    rw [hsum, ENNReal.ofReal_one]
  obtain ⟨hg2_mem, hg2_norm⟩ := eLpNorm_sq_le_sq_eLpNorm hq2.le hg
  let B := ContinuousLinearMap.mul ℝ ℝ
  have hint : Integrable (fun y ↦ W y * g y ^ 2) μ := by
    have hh := L1.integrable_coeFn (B.holderL μ (ENNReal.ofReal (q / (q - 2)))
      (ENNReal.ofReal (q / 2)) 1 (hW.toLp _) (hg2_mem.toLp _))
      |>.congr (B.coeFn_holder (hW.toLp _) (hg2_mem.toLp _))
    refine hh.congr ?_
    filter_upwards [hW.coeFn_toLp, hg2_mem.coeFn_toLp] with y hy1 hy2
    rw [ContinuousLinearMap.mul_apply', hy1, hy2]
  refine ⟨hint, ?_⟩
  have hen := enorm_integral_smul_le (𝕜 := ℝ) (F := ℝ) (μ := μ)
    (p := ENNReal.ofReal (q / (q - 2))) (q := ENNReal.ofReal (q / 2)) (a := W)
    (f := fun y ↦ g y ^ 2)
  have hfin := ENNReal.mul_ne_top hW.eLpNorm_ne_top hg2_mem.eLpNorm_ne_top
  have htoReal := ENNReal.toReal_mono hfin hen
  rw [toReal_eNorm, ENNReal.toReal_mul] at htoReal
  exact htoReal.trans (mul_le_mul_of_nonneg_left hg2_norm ENNReal.toReal_nonneg)

/-- Local `L^2(K)` convergence from `L^p(K) → 0` and `L^q(K)` boundedness (`1 ≤ p ≤ 2 < q`). -/
private lemma tendsto_setIntegral_sq_of_tendsto_eLpNorm_of_bounded {E : Type*} [MeasurableSpace E]
    {μ : Measure E} {K : Set E} (hK_meas : MeasurableSet K) (hK_fin : μ K < (∞ : ℝ≥0∞))
    {p q M : ℝ} (hp1 : 1 ≤ p) (hp2 : p ≤ 2) (hq2 : 2 < q)
    {d : ℕ → E → ℝ} (hd_q : ∀ k, MemLp (d k) (ENNReal.ofReal q) (μ.restrict K))
    (hd_ub : ∀ k, (eLpNorm (d k) (ENNReal.ofReal q) (μ.restrict K)).toReal ≤ M)
    (hd_p : Tendsto (fun k ↦ eLpNorm (d k) (ENNReal.ofReal p) (μ.restrict K)) atTop (𝓝 0)) :
    Tendsto (fun k ↦ ∫ y in K, (d k y) ^ 2 ∂μ) atTop (𝓝 0) := by
  have : IsFiniteMeasure (μ.restrict K) := ⟨by rwa [Measure.restrict_apply_univ]⟩
  have hp0 : 0 < p := by linarith
  have hq0 : 0 < q := by linarith
  have _ : Fact ((1 : ℝ≥0∞) ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr hp1⟩
  have _ : Fact ((1 : ℝ≥0∞) ≤ ENNReal.ofReal q) := ⟨ENNReal.one_le_ofReal.mpr (by linarith)⟩
  have hloc_toReal : Tendsto (fun k ↦
      (eLpNorm (d k) (ENNReal.ofReal p) (μ.restrict K)).toReal) atTop (𝓝 0) := by
    have h := (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp hd_p
    simpa [Function.comp_def] using h
  rcases eq_or_lt_of_le hp2 with rfl | hp2_lt
  · have hsq := hloc_toReal.pow 2
    rw [zero_pow (by norm_num)] at hsq
    refine hsq.congr fun k ↦ ?_
    have h2K : MemLp (d k) 2 (μ.restrict K) :=
      (hd_q k).mono_exponent
        (by rw [← ENNReal.ofReal_ofNat 2]; exact ENNReal.ofReal_le_ofReal hq2.le)
    rw [show ENNReal.ofReal 2 = 2 from ENNReal.ofReal_ofNat 2, ← Lp.norm_toLp _ h2K,
      ← Lp.integral_norm_sq_eq_norm_sq (h2K.toLp (d k))]
    refine integral_congr_ae (h2K.coeFn_toLp.mono fun y hy ↦ ?_)
    dsimp only; rw [hy, Real.norm_eq_abs, sq_abs]
  · have hqp : 0 < q - p := by linarith
    have h2p : 0 < 2 - p := sub_pos.mpr hp2_lt
    let θ : ℝ := p * (q - 2) / (q - p)
    have hθ_pos : 0 < θ := div_pos (mul_pos hp0 (sub_pos.mpr hq2)) hqp
    have h2θ_pos : 0 < 2 - θ := by
      have : 2 - θ = q * (2 - p) / (q - p) := by dsimp [θ]; field_simp [hqp.ne']; ring
      rw [this]; exact div_pos (mul_pos hq0 h2p) hqp
    have hconj : (p / θ).HolderConjugate (q / (2 - θ)) := by
      refine Real.holderConjugate_iff.mpr ⟨?_, ?_⟩
      · rw [lt_div_iff₀ hθ_pos, one_mul]; dsimp [θ]; rw [div_lt_iff₀ hqp]; nlinarith
      · rw [inv_div, inv_div]; dsimp [θ]; field_simp [hp0.ne', hq0.ne', hqp.ne']; ring
    have hbound_lim : Tendsto (fun k ↦
        (eLpNorm (d k) (ENNReal.ofReal p) (μ.restrict K)).toReal ^ θ * M ^ (2 - θ))
        atTop (𝓝 0) := by
      have h1 := (Real.continuous_rpow_const hθ_pos.le).continuousAt.tendsto.comp hloc_toReal
      rw [Function.comp_def, Real.zero_rpow hθ_pos.ne'] at h1
      simpa using h1.mul_const (M ^ (2 - θ))
    refine squeeze_zero (fun _ ↦ setIntegral_nonneg hK_meas fun _ _ ↦ sq_nonneg _)
      (fun k ↦ ?_) hbound_lim
    have hd_pK : MemLp (d k) (ENNReal.ofReal p) (μ.restrict K) :=
      (hd_q k).mono_exponent (ENNReal.ofReal_le_ofReal (by linarith))
    let Fk : E → ℝ := fun y ↦ |d k y| ^ θ
    let Gk : E → ℝ := fun y ↦ |d k y| ^ (2 - θ)
    have hpθ_pos : 0 < p / θ := div_pos hp0 hθ_pos
    have hqθ_pos : 0 < q / (2 - θ) := div_pos hq0 h2θ_pos
    have hFk_mem : MemLp Fk (ENNReal.ofReal (p / θ)) (μ.restrict K) := by
      have hm : AEStronglyMeasurable Fk (μ.restrict K) :=
        (Real.continuous_rpow_const hθ_pos.le).comp_aestronglyMeasurable
          hd_pK.aestronglyMeasurable.norm
      rw [← integrable_norm_rpow_iff hm (ENNReal.ofReal_pos.mpr hpθ_pos).ne'
        ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hpθ_pos.le]
      have hi := hd_pK.integrable_norm_rpow (ENNReal.ofReal_pos.mpr hp0).ne' ENNReal.ofReal_ne_top
      rw [ENNReal.toReal_ofReal hp0.le] at hi
      exact hi.congr (ae_of_all _ fun y ↦ by
        dsimp only [Fk]
        rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),
          ← Real.rpow_mul (abs_nonneg _), mul_div_cancel₀ _ hθ_pos.ne', Real.norm_eq_abs])
    have hGk_mem : MemLp Gk (ENNReal.ofReal (q / (2 - θ))) (μ.restrict K) := by
      have hm : AEStronglyMeasurable Gk (μ.restrict K) :=
        (Real.continuous_rpow_const h2θ_pos.le).comp_aestronglyMeasurable
          (hd_q k).aestronglyMeasurable.norm
      rw [← integrable_norm_rpow_iff hm (ENNReal.ofReal_pos.mpr hqθ_pos).ne'
        ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hqθ_pos.le]
      have hi := (hd_q k).integrable_norm_rpow (ENNReal.ofReal_pos.mpr hq0).ne'
        ENNReal.ofReal_ne_top
      rw [ENNReal.toReal_ofReal hq0.le] at hi
      exact hi.congr (ae_of_all _ fun y ↦ by
        dsimp only [Gk]
        rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),
          ← Real.rpow_mul (abs_nonneg _), mul_div_cancel₀ _ h2θ_pos.ne', Real.norm_eq_abs])
    have hhold := MeasureTheory.integral_mul_norm_le_Lp_mul_Lq hconj hFk_mem hGk_mem
    have hlhs : ∫ y in K, (d k y) ^ 2 ∂μ = ∫ y in K, ‖Fk y‖ * ‖Gk y‖ ∂μ := by
      refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
      dsimp only [Fk, Gk]
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),
        Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
      rcases eq_or_ne (d k y) 0 with h0 | hne
      · simp [h0, Real.zero_rpow hθ_pos.ne', Real.zero_rpow h2θ_pos.ne']
      · rw [← Real.rpow_add (abs_pos.mpr hne), add_sub_cancel, Real.rpow_two, sq_abs]
    have hr1 : (∫ y in K, ‖Fk y‖ ^ (p / θ) ∂μ) ^ (1 / (p / θ)) =
        (eLpNorm (d k) (ENNReal.ofReal p) (μ.restrict K)).toReal ^ θ := by
      rw [← Lp.norm_toLp (d k) hd_pK]
      have h1 := Lp.integral_norm_rpow_eq_norm_rpow (ENNReal.ofReal_pos.mpr hp0).ne'
        ENNReal.ofReal_ne_top (hd_pK.toLp (d k))
      rw [ENNReal.toReal_ofReal hp0.le] at h1
      have h2 : ∫ y in K, ‖Fk y‖ ^ (p / θ) ∂μ = ‖hd_pK.toLp (d k)‖ ^ p := by
        refine (integral_congr_ae (hd_pK.coeFn_toLp.mono fun y hy ↦ ?_)).trans h1
        dsimp only [Fk]
        rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),
          ← Real.rpow_mul (abs_nonneg _), mul_div_cancel₀ _ hθ_pos.ne', ← Real.norm_eq_abs, hy]
      rw [h2, ← Real.rpow_mul (norm_nonneg (hd_pK.toLp (d k)))]
      congr 1; field_simp [hp0.ne', hθ_pos.ne']
    have hr2 : (∫ y in K, ‖Gk y‖ ^ (q / (2 - θ)) ∂μ) ^ (1 / (q / (2 - θ))) ≤ M ^ (2 - θ) := by
      have h1 := Lp.integral_norm_rpow_eq_norm_rpow (ENNReal.ofReal_pos.mpr hq0).ne'
        ENNReal.ofReal_ne_top ((hd_q k).toLp (d k))
      rw [ENNReal.toReal_ofReal hq0.le] at h1
      have h2 : ∫ y in K, ‖Gk y‖ ^ (q / (2 - θ)) ∂μ = ‖(hd_q k).toLp (d k)‖ ^ q := by
        refine (integral_congr_ae ((hd_q k).coeFn_toLp.mono fun y hy ↦ ?_)).trans h1
        dsimp only [Gk]
        rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),
          ← Real.rpow_mul (abs_nonneg _), mul_div_cancel₀ _ h2θ_pos.ne', ← Real.norm_eq_abs, hy]
      have hexp2 : q * (1 / (q / (2 - θ))) = 2 - θ := by field_simp [hq0.ne', h2θ_pos.ne']
      rw [h2, ← Real.rpow_mul (norm_nonneg ((hd_q k).toLp (d k))), hexp2, Lp.norm_toLp]
      exact Real.rpow_le_rpow ENNReal.toReal_nonneg (hd_ub k) h2θ_pos.le
    rw [hlhs]
    exact hhold.trans (by rw [hr1]; exact mul_le_mul_of_nonneg_left hr2 (by positivity))

/-- Weighted `L²(V^{p*-2})` difference `∫ V^{p*-2} d_k² → 0` when `d_k → 0` locally in `L^p(K)`
and stays bounded in `L^{p*}`. -/
private lemma tendsto_integral_mul_sub_sq_zero {n : ℕ} {p M : ℝ}
    (hp1 : 1 < p) (hp2 : p ≤ 2) (hpn : p < n) (hps2 : 2 < sobolevConjugate n p)
    {d : ℕ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hd_mem : ∀ k, MemLp (d k) (ENNReal.ofReal (sobolevConjugate n p)) volume)
    (hd_ub : ∀ k, (eLpNorm (d k) (ENNReal.ofReal (sobolevConjugate n p)) volume).toReal ≤ M)
    (hd_loc : ∀ K : Set (EuclideanSpace ℝ (Fin n)), IsCompact K →
      Tendsto (fun k ↦ eLpNorm (d k) (ENNReal.ofReal p) (volume.restrict K)) atTop (𝓝 0)) :
    Tendsto (fun k ↦ ∫ y : EuclideanSpace ℝ (Fin n),
      talentiProfile p y ^ (sobolevConjugate n p - 2) * (d k y) ^ 2) atTop (𝓝 0) := by
  let E := EuclideanSpace ℝ (Fin n)
  have hp0 : 0 < p := zero_lt_one.trans hp1
  let q : ℝ := sobolevConjugate n p
  have hq2 : 0 < q - 2 := sub_pos.mpr hps2
  have hq_pos : 0 < q := by linarith
  have hr_pos : 0 < q / (q - 2) := div_pos hq_pos hq2
  have _ : Fact ((1 : ℝ≥0∞) ≤ ENNReal.ofReal (q / (q - 2))) :=
    ⟨ENNReal.one_le_ofReal.mpr ((le_div_iff₀ hq2).mpr (by linarith))⟩
  let Wq : E → ℝ := fun y ↦ talentiProfile p y ^ (q - 2)
  have hWq_nn (y : E) : 0 ≤ Wq y := Real.rpow_nonneg (talentiProfile_nonneg hp1 hpn y) _
  have hWq_cont : Continuous Wq :=
    (contDiff_talentiProfile hp1).continuous.rpow_const fun _ ↦ Or.inr hq2.le
  have hWq_mem : MemLp Wq (ENNReal.ofReal (q / (q - 2))) volume := by
    rw [← integrable_norm_rpow_iff hWq_cont.aestronglyMeasurable
      (ENNReal.ofReal_pos.mpr hr_pos).ne' ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hr_pos.le]
    refine (integrable_talentiProfile_rpow_sobolevConjugate hp1 hpn).congr (ae_of_all _ fun y ↦ ?_)
    dsimp only [Wq]
    have hV_nn := talentiProfile_nonneg hp1 hpn y
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hV_nn _), ← Real.rpow_mul hV_nn,
      mul_div_cancel₀ _ hq2.ne']
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hext_anti : Antitone (fun m : ℕ ↦ (closedBall (0 : E) ((m : ℝ) + 1))ᶜ) := fun i j hij ↦
    compl_subset_compl.mpr
      (closedBall_subset_closedBall (by exact_mod_cast Nat.add_le_add_right hij 1))
  have hext_inter : (⋂ m : ℕ, (closedBall (0 : E) ((m : ℝ) + 1))ᶜ) = ∅ := by
    ext y; simp only [mem_iInter, mem_compl_iff, mem_closedBall_zero_iff, not_le,
      mem_empty_iff_false, iff_false, not_forall, not_lt]
    obtain ⟨m, hm⟩ := exists_nat_ge ‖y‖
    exact ⟨m, hm.trans (by linarith)⟩
  have hext_Vq_lim : Tendsto (fun m : ℕ ↦
      ∫ y in (closedBall (0 : E) ((m : ℝ) + 1))ᶜ, talentiProfile p y ^ q) atTop (𝓝 0) := by
    have h := hext_anti.tendsto_setIntegral (fun _ ↦ isClosed_closedBall.measurableSet.compl)
      (integrable_talentiProfile_rpow_sobolevConjugate hp1 hpn).integrableOn
    rwa [hext_inter, Measure.restrict_empty, integral_zero_measure] at h
  have hext_rpow_lim : Tendsto (fun m : ℕ ↦
      (∫ y in (closedBall (0 : E) ((m : ℝ) + 1))ᶜ, talentiProfile p y ^ q) ^
        ((q - 2) / q) * M ^ 2) atTop (𝓝 0) := by
    have h1 := (Real.continuous_rpow_const (div_pos hq2 hq_pos).le).continuousAt.tendsto.comp
      hext_Vq_lim
    rw [Function.comp_def, Real.zero_rpow (div_pos hq2 hq_pos).ne'] at h1
    simpa using h1.mul_const (M ^ 2)
  obtain ⟨m_R, hm_R⟩ := (hext_rpow_lim.eventually (gt_mem_nhds (half_pos hε))).exists
  let R : ℝ := (m_R : ℝ) + 1
  let K : Set E := closedBall 0 R
  have hK_cpt : IsCompact K := isCompact_closedBall 0 R
  obtain ⟨M_W, hMW_ub⟩ := hK_cpt.exists_bound_of_continuousOn hWq_cont.continuousOn
  let M_W' : ℝ := max M_W 1
  have hint_K_lim : Tendsto (fun k ↦ ∫ y in K, (d k y) ^ 2) atTop (𝓝 0) :=
    tendsto_setIntegral_sq_of_tendsto_eLpNorm_of_bounded hK_cpt.isClosed.measurableSet
      hK_cpt.isBounded.measure_lt_top hp1.le hp2 hps2
      (fun k ↦ (hd_mem k).mono_measure Measure.restrict_le_self)
      (fun k ↦ (ENNReal.toReal_mono (hd_mem k).eLpNorm_ne_top
        (eLpNorm_mono_measure _ Measure.restrict_le_self)).trans (hd_ub k))
      (hd_loc K hK_cpt)
  have hK_ev : ∀ᶠ k in atTop, M_W' * ∫ y in K, (d k y) ^ 2 < ε / 2 := by
    have h1 : Tendsto (fun k ↦ M_W' * ∫ y in K, (d k y) ^ 2) atTop (𝓝 0) := by
      simpa using hint_K_lim.const_mul M_W'
    exact h1.eventually (gt_mem_nhds (half_pos hε))
  filter_upwards [hK_ev] with k hk_K
  obtain ⟨hint_dk, -⟩ := integral_mul_sq_le_eLpNorm_mul hps2 hWq_mem (hd_mem k)
  rw [Real.dist_eq, sub_zero,
    abs_of_nonneg (integral_nonneg fun y ↦ mul_nonneg (hWq_nn y) (sq_nonneg _)),
    ← integral_add_compl hK_cpt.isClosed.measurableSet hint_dk]
  have hK_le : ∫ y in K, Wq y * (d k y) ^ 2 < ε / 2 := by
    have : IsFiniteMeasure (volume.restrict K) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact hK_cpt.isBounded.measure_lt_top⟩
    have h2K : MemLp (d k) 2 (volume.restrict K) :=
      ((hd_mem k).mono_measure Measure.restrict_le_self).mono_exponent
        (by rw [← ENNReal.ofReal_ofNat 2]; exact ENNReal.ofReal_le_ofReal hps2.le)
    have hdk2_K : IntegrableOn (fun y : E ↦ (d k y) ^ 2) K volume :=
      (h2K.integrable_norm_pow (by norm_num)).congr (ae_of_all _ fun y ↦ by
        dsimp only; rw [Real.norm_eq_abs, sq_abs])
    have h1 : ∫ y in K, Wq y * (d k y) ^ 2 ≤ M_W' * ∫ y in K, (d k y) ^ 2 := by
      rw [← integral_const_mul]
      refine setIntegral_mono_on hint_dk.integrableOn (hdk2_K.const_mul _)
        hK_cpt.isClosed.measurableSet fun y hy ↦ ?_
      have hb := hMW_ub y hy
      rw [Real.norm_of_nonneg (hWq_nn y)] at hb
      exact mul_le_mul_of_nonneg_right (hb.trans (le_max_left _ _)) (sq_nonneg _)
    exact h1.trans_lt hk_K
  have hKc_le : ∫ y in Kᶜ, Wq y * (d k y) ^ 2 < ε / 2 := by
    have hW_Kc : MemLp Wq (ENNReal.ofReal (q / (q - 2))) (volume.restrict Kᶜ) :=
      hWq_mem.mono_measure Measure.restrict_le_self
    obtain ⟨-, hbound⟩ := integral_mul_sq_le_eLpNorm_mul hps2 hW_Kc
      ((hd_mem k).mono_measure Measure.restrict_le_self)
    have hnn_int : 0 ≤ ∫ y in Kᶜ, Wq y * (d k y) ^ 2 :=
      setIntegral_nonneg hK_cpt.isClosed.measurableSet.compl fun y _ ↦
        mul_nonneg (hWq_nn y) (sq_nonneg _)
    rw [Real.norm_of_nonneg hnn_int] at hbound
    have hw_norm : (eLpNorm Wq (ENNReal.ofReal (q / (q - 2))) (volume.restrict Kᶜ)).toReal =
        (∫ y in Kᶜ, talentiProfile p y ^ q) ^ ((q - 2) / q) := by
      rw [← Lp.norm_toLp Wq hW_Kc]
      have h1 := Lp.integral_norm_rpow_eq_norm_rpow (ENNReal.ofReal_pos.mpr hr_pos).ne'
        ENNReal.ofReal_ne_top (hW_Kc.toLp Wq)
      rw [ENNReal.toReal_ofReal hr_pos.le] at h1
      have h2 : ‖hW_Kc.toLp Wq‖ ^ (q / (q - 2)) = ∫ y in Kᶜ, talentiProfile p y ^ q := by
        rw [← h1]
        refine integral_congr_ae (hW_Kc.coeFn_toLp.mono fun y hy ↦ ?_)
        dsimp only; rw [hy]; dsimp only [Wq]
        have hV_nn := talentiProfile_nonneg hp1 hpn y
        rw [Real.norm_of_nonneg (Real.rpow_nonneg hV_nn _), ← Real.rpow_mul hV_nn,
          mul_div_cancel₀ _ hq2.ne']
      rw [← Real.rpow_rpow_inv (norm_nonneg (hW_Kc.toLp Wq)) hr_pos.ne', h2, inv_div]
    have hdk_norm : (eLpNorm (d k) (ENNReal.ofReal q) (volume.restrict Kᶜ)).toReal ≤ M :=
      (ENNReal.toReal_mono (hd_mem k).eLpNorm_ne_top
        (eLpNorm_mono_measure _ Measure.restrict_le_self)).trans (hd_ub k)
    calc ∫ y in Kᶜ, Wq y * (d k y) ^ 2
        ≤ (eLpNorm Wq (ENNReal.ofReal (q / (q - 2))) (volume.restrict Kᶜ)).toReal *
            (eLpNorm (d k) (ENNReal.ofReal q) (volume.restrict Kᶜ)).toReal ^ 2 := hbound
      _ ≤ (∫ y in Kᶜ, talentiProfile p y ^ q) ^ ((q - 2) / q) * M ^ 2 := by
          rw [hw_norm]
          have hint_nn : 0 ≤ ∫ y in Kᶜ, talentiProfile p y ^ q :=
            setIntegral_nonneg hK_cpt.isClosed.measurableSet.compl fun y _ ↦
              Real.rpow_nonneg (talentiProfile_nonneg hp1 hpn y) _
          exact mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ ENNReal.toReal_nonneg hdk_norm 2)
            (Real.rpow_nonneg hint_nn _)
      _ < ε / 2 := hm_R
  exact add_lt_add hK_le hKc_le |>.trans_eq (add_halves ε)

/-- Cauchy–Schwarz difference bound for `∫ V^{p*-2} (f₁² - f₀²)` in terms of `∫ V^{p*-2} (f₁ - f₀)²`
and `‖f₁ + f₀‖_{L^{p*}}`. -/
private lemma abs_integral_mul_sq_sub_le {n : ℕ} {p : ℝ}
    (hp1 : 1 < p) (hpn : p < n) (hps2 : 2 < sobolevConjugate n p)
    {f₁ f₀ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf₁ : MemLp f₁ (ENNReal.ofReal (sobolevConjugate n p)) volume)
    (hf₀ : MemLp f₀ (ENNReal.ofReal (sobolevConjugate n p)) volume)
    {C : ℝ}
    (hsum_ub : (eLpNorm (f₁ + f₀) (ENNReal.ofReal (sobolevConjugate n p)) volume).toReal ≤ C) :
    let Wq : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦
      talentiProfile p y ^ (sobolevConjugate n p - 2)
    |(∫ y, Wq y * f₁ y ^ 2) - (∫ y, Wq y * f₀ y ^ 2)| ≤
      Real.sqrt (∫ y, Wq y * (f₁ y - f₀ y) ^ 2) *
        Real.sqrt ((eLpNorm Wq (ENNReal.ofReal
          (sobolevConjugate n p / (sobolevConjugate n p - 2))) volume).toReal * C ^ 2) := by
  intro Wq
  let E := EuclideanSpace ℝ (Fin n)
  let q : ℝ := sobolevConjugate n p
  have hq2 : 0 < q - 2 := sub_pos.mpr hps2
  have hq_pos : 0 < q := by linarith
  have hr_pos : 0 < q / (q - 2) := div_pos hq_pos hq2
  have hWq_nn (y : E) : 0 ≤ Wq y := Real.rpow_nonneg (talentiProfile_nonneg hp1 hpn y) _
  have hWq_cont : Continuous Wq :=
    (contDiff_talentiProfile hp1).continuous.rpow_const fun _ ↦ Or.inr hq2.le
  have hWq_mem : MemLp Wq (ENNReal.ofReal (q / (q - 2))) volume := by
    rw [← integrable_norm_rpow_iff hWq_cont.aestronglyMeasurable
      (ENNReal.ofReal_pos.mpr hr_pos).ne' ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hr_pos.le]
    refine (integrable_talentiProfile_rpow_sobolevConjugate hp1 hpn).congr (ae_of_all _ fun y ↦ ?_)
    dsimp only [Wq]
    have hV_nn := talentiProfile_nonneg hp1 hpn y
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hV_nn _), ← Real.rpow_mul hV_nn,
      mul_div_cancel₀ _ hq2.ne']
  obtain ⟨hint_1, -⟩ := integral_mul_sq_le_eLpNorm_mul hps2 hWq_mem hf₁
  obtain ⟨hint_0, -⟩ := integral_mul_sq_le_eLpNorm_mul hps2 hWq_mem hf₀
  obtain ⟨hint_d, -⟩ := integral_mul_sq_le_eLpNorm_mul hps2 hWq_mem (hf₁.sub hf₀)
  obtain ⟨hint_s, hsum_le⟩ := integral_mul_sq_le_eLpNorm_mul hps2 hWq_mem (hf₁.add hf₀)
  let g₁ : E → ℝ := fun y ↦ Real.sqrt (Wq y) * ‖(f₁ - f₀) y‖
  let g₂ : E → ℝ := fun y ↦ Real.sqrt (Wq y) * ‖(f₁ + f₀) y‖
  have hg₁_mem : MemLp g₁ (ENNReal.ofReal 2) volume := by
    rw [ENNReal.ofReal_ofNat 2]
    refine (memLp_two_iff_integrable_sq_norm (hWq_cont.sqrt.aestronglyMeasurable.mul
      (hf₁.sub hf₀).aestronglyMeasurable.norm)).mpr
      (hint_d.congr (ae_of_all _ fun y ↦ ?_))
    dsimp only [g₁]
    change _ = ‖Real.sqrt (Wq y) * ‖(f₁ - f₀) y‖‖ ^ 2
    rw [Real.norm_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)), mul_pow,
      Real.sq_sqrt (hWq_nn y), Real.norm_eq_abs, sq_abs]
  have hg₂_mem : MemLp g₂ (ENNReal.ofReal 2) volume := by
    rw [ENNReal.ofReal_ofNat 2]
    refine (memLp_two_iff_integrable_sq_norm (hWq_cont.sqrt.aestronglyMeasurable.mul
      (hf₁.add hf₀).aestronglyMeasurable.norm)).mpr
      (hint_s.congr (ae_of_all _ fun y ↦ ?_))
    dsimp only [g₂]
    change _ = ‖Real.sqrt (Wq y) * ‖(f₁ + f₀) y‖‖ ^ 2
    rw [Real.norm_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)), mul_pow,
      Real.sq_sqrt (hWq_nn y), Real.norm_eq_abs, sq_abs]
  have hhold2 := MeasureTheory.integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two
    hg₁_mem hg₂_mem
  have hpt (y : E) : |Wq y * f₁ y ^ 2 - Wq y * f₀ y ^ 2| = ‖g₁ y‖ * ‖g₂ y‖ := by
    dsimp only [g₁, g₂, Pi.sub_apply, Pi.add_apply]
    rw [Real.norm_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)),
      Real.norm_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)),
      Real.norm_eq_abs, Real.norm_eq_abs,
      show Wq y * f₁ y ^ 2 - Wq y * f₀ y ^ 2 = Wq y * ((f₁ y - f₀ y) * (f₁ y + f₀ y)) by ring,
      abs_mul, abs_of_nonneg (hWq_nn y), abs_mul]
    have hsq := Real.mul_self_sqrt (hWq_nn y)
    linear_combination |f₁ y - f₀ y| * |f₁ y + f₀ y| * hsq.symm
  have hr1 : (∫ y : E, ‖g₁ y‖ ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) =
      Real.sqrt (∫ y : E, Wq y * (f₁ y - f₀ y) ^ 2) := by
    rw [← Real.sqrt_eq_rpow]
    congr 1; refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    dsimp only [g₁, Pi.sub_apply]
    rw [Real.rpow_two, Real.norm_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)),
      mul_pow, Real.sq_sqrt (hWq_nn y), Real.norm_eq_abs, sq_abs]
  have hr2 : (∫ y : E, ‖g₂ y‖ ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) ≤
      Real.sqrt ((eLpNorm Wq (ENNReal.ofReal (q / (q - 2))) volume).toReal * C ^ 2) := by
    rw [← Real.sqrt_eq_rpow]; refine Real.sqrt_le_sqrt ?_
    have heq : ∫ y : E, ‖g₂ y‖ ^ (2 : ℝ) = ∫ y : E, Wq y * (f₁ + f₀) y ^ 2 :=
      integral_congr_ae (ae_of_all _ fun y ↦ by
        dsimp only [g₂, Pi.add_apply]
        rw [Real.rpow_two, Real.norm_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)),
          mul_pow, Real.sq_sqrt (hWq_nn y), Real.norm_eq_abs, sq_abs])
    rw [heq]
    have hnn_int : 0 ≤ ∫ y : E, Wq y * (f₁ + f₀) y ^ 2 :=
      integral_nonneg fun y ↦ mul_nonneg (hWq_nn y) (sq_nonneg _)
    rw [Real.norm_of_nonneg hnn_int] at hsum_le
    exact hsum_le.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ ENNReal.toReal_nonneg hsum_ub 2) ENNReal.toReal_nonneg)
  rw [← integral_sub hint_1 hint_0]
  calc |∫ y : E, (Wq y * f₁ y ^ 2 - Wq y * f₀ y ^ 2)|
      ≤ ∫ y : E, |Wq y * f₁ y ^ 2 - Wq y * f₀ y ^ 2| := abs_integral_le_integral_abs
    _ = ∫ y : E, ‖g₁ y‖ * ‖g₂ y‖ := integral_congr_ae (ae_of_all _ hpt)
    _ ≤ (∫ y : E, ‖g₁ y‖ ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) *
          (∫ y : E, ‖g₂ y‖ ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) := hhold2
    _ ≤ _ := by rw [hr1]; exact mul_le_mul_of_nonneg_left hr2 (Real.sqrt_nonneg _)

/-- Along a bounded sequence in `D^{1,p}_0(ℝⁿ)` (`1 < p ≤ 2 < p*`) whose Sobolev embeddings converge
locally in `L^p(K)` on compact sets, `talentiLinMass n p (fw_k) → talentiLinMass n p (fw₀)`. -/
theorem tendsto_talentiLinMass_of_local_lp_d1p0 {n : ℕ} {p : ℝ}
    (hp1 : 1 < p) (hp2 : p ≤ 2) (hpn : p < n) (hps2 : 2 < sobolevConjugate n p)
    [Fact ((1 : ℝ≥0∞) ≤ ENNReal.ofReal p)]
    {w : ℕ → D1p0 (volume : Measure (EuclideanSpace ℝ (Fin n))) ⊤ (ENNReal.ofReal p)}
    {w₀ : D1p0 (volume : Measure (EuclideanSpace ℝ (Fin n))) ⊤ (ENNReal.ofReal p)}
    (hw_bdd : ∀ k, ‖w k‖ ≤ 1)
    (hloc : ∀ K : Set (EuclideanSpace ℝ (Fin n)), IsCompact K →
      Tendsto (fun k ↦ eLpNorm
        ((D1p0.sobolevEmbeddingL
            (sobolevConjugate_inv_add_finrank_inv_of_pos (zero_lt_one.trans hp1) hpn) (w k) :
            EuclideanSpace ℝ (Fin n) → ℝ) -
          (D1p0.sobolevEmbeddingL
            (sobolevConjugate_inv_add_finrank_inv_of_pos (zero_lt_one.trans hp1) hpn) w₀ :
            EuclideanSpace ℝ (Fin n) → ℝ))
        (ENNReal.ofReal p) (volume.restrict K)) atTop (𝓝 0)) :
    Tendsto (fun k ↦ talentiLinMass n p
      (D1p0.sobolevEmbeddingL
        (sobolevConjugate_inv_add_finrank_inv_of_pos (zero_lt_one.trans hp1) hpn) (w k)))
      atTop
      (𝓝 (talentiLinMass n p
        (D1p0.sobolevEmbeddingL
          (sobolevConjugate_inv_add_finrank_inv_of_pos (zero_lt_one.trans hp1) hpn) w₀))) := by
  let E := EuclideanSpace ℝ (Fin n)
  have hp0 : 0 < p := zero_lt_one.trans hp1
  let q : ℝ := sobolevConjugate n p
  have _ : Fact ((1 : ℝ≥0∞) ≤ ENNReal.ofReal q) := ⟨one_le_ofReal_sobolevConjugate hp1 hpn⟩
  let hexp := sobolevConjugate_inv_add_finrank_inv_of_pos hp0 hpn
  let fw : ℕ → E → ℝ := fun k ↦ D1p0.sobolevEmbeddingL hexp (w k)
  let fw₀ : E → ℝ := D1p0.sobolevEmbeddingL hexp w₀
  let S_op : ℝ := ‖D1p0.sobolevEmbeddingL (mu := volume) (Omega := ⊤) (p := ENNReal.ofReal p) hexp‖
  have hfw_mem (k : ℕ) : MemLp (fw k) (ENNReal.ofReal q) volume :=
    (Lp.memLp (D1p0.sobolevEmbeddingL hexp (w k))).mono_measure volume_le_restrict_top_sub
  have hfw₀_mem : MemLp fw₀ (ENNReal.ofReal q) volume :=
    (Lp.memLp (D1p0.sobolevEmbeddingL hexp w₀)).mono_measure volume_le_restrict_top_sub
  let M_lp : ℝ := S_op * (1 + ‖w₀‖) + 1
  have hcomb_lp (c : ℝ) (hc : |c| = 1) (k : ℕ) :
      (eLpNorm (fw k + c • fw₀) (ENNReal.ofReal q) volume).toReal ≤ M_lp := by
    have hmap : (D1p0.sobolevEmbeddingL hexp (w k + c • w₀) : E → ℝ) =ᵐ[volume] fw k + c • fw₀ := by
      have h1 := Lp.coeFn_add (D1p0.sobolevEmbeddingL hexp (w k))
        (D1p0.sobolevEmbeddingL hexp (c • w₀))
      have h2 := Lp.coeFn_smul c (D1p0.sobolevEmbeddingL hexp w₀)
      have hae1 := (ae_restrict_iff' MeasurableSet.univ).mp h1 |>.mono fun _ hx ↦ hx trivial
      have hae2 := (ae_restrict_iff' MeasurableSet.univ).mp h2 |>.mono fun _ hx ↦ hx trivial
      filter_upwards [hae1, hae2] with y hy1 hy2
      rw [map_add, hy1, Pi.add_apply, map_smul, hy2]; rfl
    have heq : (eLpNorm (fw k + c • fw₀) (ENNReal.ofReal q) volume).toReal =
        ‖D1p0.sobolevEmbeddingL hexp (w k + c • w₀)‖ := by
      rw [← eLpNorm_congr_ae hmap, Lp.norm_def]
      exact congrArg ENNReal.toReal (by congr 1; exact Measure.restrict_univ.symm)
    rw [heq]
    calc ‖D1p0.sobolevEmbeddingL hexp (w k + c • w₀)‖
        ≤ S_op * ‖w k + c • w₀‖ := (D1p0.sobolevEmbeddingL hexp).le_opNorm _
      _ ≤ S_op * (‖w k‖ + ‖c • w₀‖) := mul_le_mul_of_nonneg_left (norm_add_le _ _) (norm_nonneg _)
      _ = S_op * (‖w k‖ + ‖w₀‖) := by rw [norm_smul, Real.norm_eq_abs, hc, one_mul]
      _ ≤ S_op * (1 + ‖w₀‖) :=
          mul_le_mul_of_nonneg_left (add_le_add (hw_bdd k) le_rfl) (norm_nonneg _)
      _ ≤ M_lp := by dsimp [M_lp]; linarith
  have hdiff_lp (k : ℕ) : (eLpNorm (fw k - fw₀) (ENNReal.ofReal q) volume).toReal ≤ M_lp := by
    simpa [sub_eq_add_neg, neg_one_smul] using hcomb_lp (-1) (by norm_num) k
  have hadd_lp (k : ℕ) : (eLpNorm (fw k + fw₀) (ENNReal.ofReal q) volume).toReal ≤ M_lp := by
    simpa using hcomb_lp 1 (by norm_num) k
  let Wq : E → ℝ := fun y ↦ talentiProfile p y ^ (q - 2)
  have hdiff_sq_lim : Tendsto (fun k ↦ ∫ y : E, Wq y * (fw k y - fw₀ y) ^ 2) atTop (𝓝 0) :=
    tendsto_integral_mul_sub_sq_zero hp1 hp2 hpn hps2
      (fun k ↦ (hfw_mem k).sub hfw₀_mem) hdiff_lp hloc
  rw [tendsto_iff_norm_sub_tendsto_zero]
  let C_add : ℝ := (eLpNorm Wq (ENNReal.ofReal (q / (q - 2))) volume).toReal * M_lp ^ 2
  have hcs_lim : Tendsto (fun k ↦ sharpSobolevConst n p ^ (-p) *
      (Real.sqrt (∫ y : E, Wq y * (fw k y - fw₀ y) ^ 2) * Real.sqrt C_add)) atTop (𝓝 0) := by
    have h1 := Real.continuous_sqrt.continuousAt.tendsto.comp hdiff_sq_lim
    rw [Function.comp_def, Real.sqrt_zero] at h1
    simpa using (h1.mul_const (Real.sqrt C_add)).const_mul (sharpSobolevConst n p ^ (-p))
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) hcs_lim
  have hS_pos : 0 < sharpSobolevConst n p ^ (-p) :=
    Real.rpow_pos_of_pos (sharpSobolevConst_pos hp1 hpn) _
  rw [Real.norm_eq_abs, talentiLinMass_def, talentiLinMass_def, ← mul_sub,
    abs_mul, abs_of_pos hS_pos]
  exact mul_le_mul_of_nonneg_left
    (abs_integral_mul_sq_sub_le hp1 hpn hps2 (hfw_mem k) hfw₀_mem (hadd_lp k)) hS_pos.le

end TauCeti
