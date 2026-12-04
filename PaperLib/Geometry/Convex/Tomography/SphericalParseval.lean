module

public import PaperLib.Geometry.Convex.Tomography.HomogeneousFourier

import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Distribution.SchwartzSpace.CompactSupport
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import Mathlib.MeasureTheory.Measure.Prod
import TauCeti.Analysis.Calculus.BumpFunction.Convolution
import TauCeti.Analysis.Distribution.SchwartzSpace.Fourier
import TauCeti.MeasureTheory.Constructions.HaarToSphere

/-!
# Polar Sphere Measures and Koldobsky's Spherical Parseval Formula

Theory of polar sphere measures representing the distributional Fourier transform of
positive-definite homogeneous distributions of degree $-1$, Koldobsky's spherical Parseval
identity on the unit sphere, and explicit three-dimensional positive and negative definiteness
benchmarks, proved under standard Lean axioms.

## Main declarations

* Ray integrability and polar sphere measures:
  `Convex.integrableOn_Ioi_ray_schwartz`,
  `Convex.exists_sphereMeasure_of_isPositiveDefinite_degree_neg_one`,
  `Convex.exists_angularSphereMeasure_of_isPositiveDefinite_degree_neg_one`.
* Koldobsky's spherical Parseval formula:
  `Convex.spherical_parseval_fourier`,
  `Convex.spherical_parseval`.
* Three-dimensional benchmarks:
  `Convex.isPositiveDefinite_const_one_degree_neg_one_fin_three`,
  `Convex.not_isPositiveDefinite_const_neg_one_degree_neg_one_fin_three`.
-/

public section

open MeasureTheory Metric Set Filter SchwartzMap ContinuousLinearMap FourierTransform
open scoped InnerProductSpace Topology ENNReal ContDiff CompactlySupported Convolution Pointwise

namespace Convex

section PolarSphereMeasure

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Every Schwartz function on $E$ is Lebesgue integrable along every open ray
$r \mapsto r \theta$ ($r > 0$, $\theta \in S(E)$). -/
theorem integrableOn_Ioi_ray_schwartz {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (φ : 𝓢(E, F)) (θ : sphere (0 : E) 1) :
    IntegrableOn (fun r : ℝ ↦ φ (r • θ.1)) (Ioi (0 : ℝ)) volume := by
  set M := ((Finset.Iic (2, 0)).sup fun m ↦ SchwartzMap.seminorm ℝ m.1 m.2) φ
  have hbound : ∀ x : E, (1 + ‖x‖) ^ 2 * ‖φ x‖ ≤ 2 ^ 2 * M := fun x ↦ by
    simpa [norm_iteratedFDeriv_zero] using
      SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (2, 0)) (k := 2) (n := 0)
        le_rfl le_rfl φ x
  have hdom : IntegrableOn (fun r : ℝ ↦ 2 ^ 2 * M * (1 + |r|) ^ (-(2 : ℝ)))
      (Ioi (0 : ℝ)) volume := by
    simpa [Real.norm_eq_abs] using
      ((integrable_one_add_norm (E := ℝ) (r := (2 : ℝ))
        (by rw [Module.finrank_self]; norm_num)).const_mul (2 ^ 2 * M)).integrableOn
  refine hdom.mono'
    (φ.continuous.comp (continuous_id.smul continuous_const)).aestronglyMeasurable.restrict
    (ae_restrict_of_forall_mem measurableSet_Ioi fun r _ ↦ ?_)
  have hr_norm : ‖r • θ.1‖ = |r| := by
    rw [norm_smul, norm_eq_of_mem_sphere, mul_one, Real.norm_eq_abs]
  have hpos : 0 < (1 + |r|) ^ 2 := by positivity
  rw [← hr_norm] at hpos ⊢
  calc ‖φ (r • θ.1)‖
    _ = (1 + ‖r • θ.1‖) ^ 2 * ‖φ (r • θ.1)‖ * ((1 + ‖r • θ.1‖) ^ 2)⁻¹ := by
      field_simp [hpos.ne']
    _ ≤ 2 ^ 2 * M * ((1 + ‖r • θ.1‖) ^ 2)⁻¹ :=
      mul_le_mul_of_nonneg_right (hbound (r • θ.1)) (inv_nonneg.mpr hpos.le)
    _ = 2 ^ 2 * M * (1 + ‖r • θ.1‖) ^ (-(2 : ℝ)) := by
      rw [Real.rpow_neg (by positivity), Real.rpow_two]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma setIntegral_Ioi_smul_ray {c : ℝ} (hc : 0 < c) (φ : 𝓢(E, ℂ)) (v : E) :
    ∫ r in Ioi (0 : ℝ), φ ((c * r) • v) =
      ((c⁻¹ : ℝ) : ℂ) * ∫ s in Ioi (0 : ℝ), φ (s • v) := by
  have hemb : MeasurableEmbedding (fun r : ℝ ↦ c • r) :=
    (Homeomorph.smulOfNeZero c hc.ne').measurableEmbedding
  let h_ind : ℝ → ℂ := (Ioi (0 : ℝ)).indicator (fun s ↦ φ (s • v))
  calc ∫ r in Ioi (0 : ℝ), φ ((c * r) • v)
    _ = ∫ r : ℝ, h_ind (c • r) := by
      rw [← integral_indicator measurableSet_Ioi]
      refine integral_congr_ae (ae_of_all _ fun r ↦ ?_)
      dsimp only [h_ind, smul_eq_mul]
      by_cases hr : 0 < r
      · rw [indicator_of_mem (hr : r ∈ Ioi 0), indicator_of_mem (mul_pos hc hr : c * r ∈ Ioi 0)]
      · have hmr : c * r ∉ Ioi (0 : ℝ) := fun hm ↦ hr ((mul_pos_iff_of_pos_left hc).mp hm)
        rw [indicator_of_notMem (hr : r ∉ Ioi 0), indicator_of_notMem hmr]
    _ = ∫ s : ℝ, h_ind s ∂Measure.map (fun r : ℝ ↦ c • r) volume := (hemb.integral_map h_ind).symm
    _ = ((c⁻¹ : ℝ) : ℂ) * ∫ s in Ioi (0 : ℝ), φ (s • v) := by
      rw [Measure.map_addHaar_smul volume hc.ne', Module.finrank_self, pow_one,
        abs_of_pos (inv_pos.mpr hc), integral_smul_measure,
        ENNReal.toReal_ofReal (inv_nonneg.mpr hc.le), integral_indicator measurableSet_Ioi,
        Complex.real_smul]

private lemma fourier_comp_smul_pos {c : ℝ} (hc : 0 < c) (φ : 𝓢(E, ℂ)) :
    𝓕 (compCLMOfContinuousLinearEquiv ℂ
        (ContinuousLinearEquiv.smulLeft (Units.mk0 c hc.ne')) φ) =
      ((c ^ (-(Module.finrank ℝ E : ℝ)) : ℝ) : ℂ) •
        compCLMOfContinuousLinearEquiv ℂ
          (ContinuousLinearEquiv.smulLeft (Units.mk0 c⁻¹ (inv_ne_zero hc.ne'))) (𝓕 φ) := by
  set n := Module.finrank ℝ E
  ext ξ
  rw [smul_apply, compCLMOfContinuousLinearEquiv_apply, Function.comp_apply,
    SchwartzMap.fourier_coe, Real.fourier_eq', SchwartzMap.fourier_coe, Real.fourier_eq']
  have hemb : MeasurableEmbedding (fun x : E ↦ c • x) :=
    (Homeomorph.smulOfNeZero c hc.ne').measurableEmbedding
  have hnonneg : 0 ≤ (c ^ n)⁻¹ := inv_nonneg.mpr (pow_nonneg hc.le n)
  let G : E → ℂ := fun y ↦
    Complex.exp (((-2 * Real.pi * ⟪y, c⁻¹ • ξ⟫_ℝ : ℝ) : ℂ) * Complex.I) • φ y
  have hInt := hemb.integral_map G (μ := (volume : Measure E))
  rw [Measure.map_addHaar_smul volume hc.ne', abs_of_nonneg hnonneg,
    integral_smul_measure, ENNReal.toReal_ofReal hnonneg] at hInt
  have hcongr : (fun x : E ↦
      Complex.exp (((-2 * Real.pi * ⟪x, ξ⟫_ℝ : ℝ) : ℂ) * Complex.I) •
        (compCLMOfContinuousLinearEquiv ℂ
          (ContinuousLinearEquiv.smulLeft (Units.mk0 c hc.ne')) φ) x) =
      fun x ↦ G (c • x) := by
    ext x; dsimp only [G]
    have hinner : ⟪c • x, c⁻¹ • ξ⟫_ℝ = ⟪x, ξ⟫_ℝ := by
      rw [inner_smul_left, inner_smul_right, RCLike.conj_to_real, ← mul_assoc,
        mul_inv_cancel₀ hc.ne', one_mul]
    rw [hinner]; rfl
  rw [hcongr, ← hInt]
  change (((c ^ n)⁻¹ : ℝ) • ∫ x : E, G x) = ((c ^ (-(n : ℝ)) : ℝ) : ℂ) * ∫ x : E, G x
  rw [Complex.real_smul, ← Real.rpow_natCast c n, Real.rpow_neg hc.le]

private lemma fourier_homogeneous_neg_one_comp_smul_pos (hdim : 2 ≤ Module.finrank ℝ E)
    {w : sphere (0 : E) 1 → ℝ} (hw : Integrable w (volume : Measure E).toSphere)
    {c : ℝ} (hc : 0 < c) (φ : 𝓢(E, ℂ)) :
    𝓕 (homogeneousTemperedDistribution (-1) (neg_one_mem_Ioo_neg_finrank hdim) w hw)
      (compCLMOfContinuousLinearEquiv ℂ
        (ContinuousLinearEquiv.smulLeft (Units.mk0 c hc.ne')) φ) =
      ((c⁻¹ : ℝ) : ℂ) *
        𝓕 (homogeneousTemperedDistribution (-1) (neg_one_mem_Ioo_neg_finrank hdim) w hw) φ := by
  set n := Module.finrank ℝ E
  set T := homogeneousTemperedDistribution (-1) (neg_one_mem_Ioo_neg_finrank hdim) w hw
  rw [TemperedDistribution.fourier_apply, fourier_comp_smul_pos hc, map_smul,
    homogeneousTemperedDistribution_comp_smul_pos (neg_one_mem_Ioo_neg_finrank hdim) hw
      (inv_pos.mpr hc), ← TemperedDistribution.fourier_apply]
  change ((c ^ (-(n : ℝ)) : ℝ) : ℂ) *
      (((c⁻¹ ^ (-(n : ℝ) - (-1 : ℝ)) : ℝ) : ℂ) * (𝓕 T φ)) = ((c⁻¹ : ℝ) : ℂ) * (𝓕 T φ)
  rw [← mul_assoc, ← Complex.ofReal_mul]
  congr 2
  rw [Real.inv_rpow hc.le, ← Real.rpow_neg hc.le, ← Real.rpow_add hc,
    show -(n : ℝ) + -(-(n : ℝ) - (-1 : ℝ)) = -1 by ring, Real.rpow_neg_one]

private noncomputable def mollifyCc (f : C_c(E, ℝ)) (k : ℕ) : 𝓢(E, ℝ) :=
  let ρ := ContDiffBump.shrinking (c := (0 : E)) zero_lt_one k
  (ρ.hasCompactSupport_normed.convolution (lsmul ℝ ℝ) f.hasCompactSupport).toSchwartzMap
    (ρ.hasCompactSupport_normed.contDiff_convolution_left (lsmul ℝ ℝ)
      (ρ.contDiff_normed (μ := volume))
      (f.continuous.locallyIntegrable : LocallyIntegrable (f : E → ℝ) volume))

private lemma mollifyCc_apply (f : C_c(E, ℝ)) (k : ℕ) (x : E) :
    mollifyCc f k x =
      ((ContDiffBump.shrinking (c := (0 : E)) zero_lt_one k).normed volume ⋆[lsmul ℝ ℝ, volume]
        (f : E → ℝ)) x := by
  rw [mollifyCc, HasCompactSupport.toSchwartzMap_toFun]

private lemma mollifyCc_coe (f : C_c(E, ℝ)) (k : ℕ) :
    (mollifyCc f k : E → ℝ) =
      (ContDiffBump.shrinking (c := (0 : E)) zero_lt_one k).normed volume ⋆[lsmul ℝ ℝ, volume]
        (f : E → ℝ) :=
  funext (mollifyCc_apply f k)

private lemma tsupport_mollifyCc_subset (f : C_c(E, ℝ)) (k : ℕ) :
    tsupport (mollifyCc f k : E → ℝ) ⊆ closedBall (0 : E) 1 + tsupport (f : E → ℝ) := by
  let ρ := ContDiffBump.shrinking (c := (0 : E)) zero_lt_one k
  refine (mollifyCc_coe f k ▸ ρ.tsupport_normed_convolution_subset).trans
    (add_subset_add_right (closedBall_subset_closedBall ?_))
  rw [ContDiffBump.rOut_shrinking]
  exact div_le_one_of_le₀ (by linarith : (1 : ℝ) ≤ (k : ℝ) + 1) (by positivity)

private lemma exists_radius_tsupport_mollifyCc (f : C_c(E, ℝ)) :
    ∃ R : ℝ, 0 < R ∧ tsupport (f : E → ℝ) ⊆ closedBall (0 : E) R ∧
      ∀ k : ℕ, tsupport (mollifyCc f k : E → ℝ) ⊆ closedBall (0 : E) R := by
  obtain ⟨r, hr⟩ := ((isCompact_closedBall (0 : E) 1).add f.hasCompactSupport
    ).isBounded.subset_closedBall (0 : E)
  refine ⟨max r 1, by positivity, ?_, fun k ↦ (tsupport_mollifyCc_subset f k).trans
    (hr.trans (closedBall_subset_closedBall (le_max_left _ _)))⟩
  refine (subset_trans (fun x hx ↦ ?_) hr).trans (closedBall_subset_closedBall (le_max_left _ _))
  simpa using add_mem_add (mem_closedBall_self (x := (0 : E)) zero_le_one) hx

private lemma tendstoUniformly_mollifyCc (f : C_c(E, ℝ)) :
    TendstoUniformly (fun k x ↦ mollifyCc f k x) (f : E → ℝ) atTop := by
  rw [show (fun k x ↦ mollifyCc f k x) = _ from funext (mollifyCc_coe f)]
  exact ContDiffBump.tendstoUniformly_normed_convolution
    (ContDiffBump.tendsto_rOut_shrinking zero_lt_one)
    (f.hasCompactSupport.uniformContinuous_of_continuous f.continuous)

omit [MeasurableSpace E] [BorelSpace E] in
private lemma abs_re_sub_le_of_tsupport_closedBall {S : 𝓢'(E, ℂ)} (hpos : S.IsPositive)
    {R : ℝ} (hR : 0 < R) {G₁ G₂ : 𝓢(E, ℝ)}
    (h₁ : tsupport (G₁ : E → ℝ) ⊆ closedBall (0 : E) R)
    (h₂ : tsupport (G₂ : E → ℝ) ⊆ closedBall (0 : E) R)
    {ε : ℝ} (hε : 0 ≤ ε) (hdiff : ∀ x : E, |G₁ x - G₂ x| ≤ ε) :
    |(S (G₁.postcompCLM Complex.ofRealCLM)).re - (S (G₂.postcompCLM Complex.ofRealCLM)).re| ≤
      ε * (S (((ContDiffBump.mk R (R + 1) hR (by linarith) : ContDiffBump (0 : E)
        ).hasCompactSupport.toSchwartzMap
          (ContDiffBump.mk R (R + 1) hR (by linarith) : ContDiffBump (0 : E)).contDiff
            ).postcompCLM Complex.ofRealCLM)).re := by
  let χ : ContDiffBump (0 : E) := ⟨R, R + 1, hR, by linarith⟩
  let χ_S : 𝓢(E, ℝ) := χ.hasCompactSupport.toSchwartzMap χ.contDiff
  have hdom : ∀ x : E, |(G₁ - G₂) x| ≤ (ε • χ_S) x := fun x ↦ by
    rw [sub_apply, smul_apply, smul_eq_mul, HasCompactSupport.toSchwartzMap_toFun]
    by_cases hx : x ∈ closedBall (0 : E) R
    · rw [χ.one_of_mem_closedBall hx, mul_one]; exact hdiff x
    · rw [image_eq_zero_of_notMem_tsupport fun hm ↦ hx (h₁ hm),
        image_eq_zero_of_notMem_tsupport fun hm ↦ hx (h₂ hm), sub_self, abs_zero]
      exact mul_nonneg hε χ.nonneg
  have hpost : (ε • χ_S).postcompCLM Complex.ofRealCLM =
      (ε : ℂ) • (χ_S.postcompCLM Complex.ofRealCLM) := by ext x; simp [Complex.real_smul]
  have hre : (S (G₁.postcompCLM Complex.ofRealCLM)).re -
      (S (G₂.postcompCLM Complex.ofRealCLM)).re =
      (S ((G₁ - G₂).postcompCLM Complex.ofRealCLM)).re := by
    rw [map_sub, map_sub, Complex.sub_re]
  rw [hre]
  refine (hpos.abs_re_le_of_abs_le hdom).trans_eq ?_
  rw [hpost, map_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero]

private lemma cauchySeq_mollifyCc_eval {S : 𝓢'(E, ℂ)} (hpos : S.IsPositive) (f : C_c(E, ℝ)) :
    CauchySeq (fun k : ℕ ↦ (S ((mollifyCc f k).postcompCLM Complex.ofRealCLM)).re) := by
  obtain ⟨R, hR, _, hsupp⟩ := exists_radius_tsupport_mollifyCc f
  let χ : ContDiffBump (0 : E) := ⟨R, R + 1, hR, by linarith⟩
  let χ_S : 𝓢(E, ℝ) := χ.hasCompactSupport.toSchwartzMap χ.contDiff
  set C := (S (χ_S.postcompCLM Complex.ofRealCLM)).re
  have hC0 : 0 ≤ C := hpos.re_nonneg fun x ↦ by
    rw [HasCompactSupport.toSchwartzMap_toFun]; exact χ.nonneg
  rw [Metric.cauchySeq_iff]; intro δ hδ
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
    ((Metric.tendstoUniformly_iff.mp (tendstoUniformly_mollifyCc f)) (δ / (2 * (C + 1)))
      (div_pos hδ (by positivity)))
  refine ⟨N, fun k hk m hm ↦ ?_⟩
  rw [Real.dist_eq]
  have hdiff : ∀ x : E, |mollifyCc f k x - mollifyCc f m x| ≤ 2 * (δ / (2 * (C + 1))) := fun x ↦ by
    have hk' : |f x - mollifyCc f k x| < δ / (2 * (C + 1)) := Real.dist_eq _ _ ▸ hN k hk x
    have hm' : |f x - mollifyCc f m x| < δ / (2 * (C + 1)) := Real.dist_eq _ _ ▸ hN m hm x
    calc |mollifyCc f k x - mollifyCc f m x|
      _ = |(f x - mollifyCc f m x) - (f x - mollifyCc f k x)| := by ring_nf
      _ ≤ |f x - mollifyCc f m x| + |f x - mollifyCc f k x| := abs_sub _ _
      _ ≤ 2 * (δ / (2 * (C + 1))) := by linarith
  calc |(S ((mollifyCc f k).postcompCLM Complex.ofRealCLM)).re -
          (S ((mollifyCc f m).postcompCLM Complex.ofRealCLM)).re|
    _ ≤ 2 * (δ / (2 * (C + 1))) * C :=
      abs_re_sub_le_of_tsupport_closedBall hpos hR (hsupp k) (hsupp m) (by positivity) hdiff
    _ = δ * (C / (C + 1)) := by field_simp
    _ < δ * 1 := by gcongr; rw [div_lt_one (by positivity)]; linarith
    _ = δ := mul_one δ

private noncomputable def evalCcAux (S : 𝓢'(E, ℂ)) (f : C_c(E, ℝ)) : ℝ :=
  limUnder atTop (fun k : ℕ ↦ (S ((mollifyCc f k).postcompCLM Complex.ofRealCLM)).re)

private lemma tendsto_mollifyCc_evalCcAux {S : 𝓢'(E, ℂ)} (hpos : S.IsPositive) (f : C_c(E, ℝ)) :
    Tendsto (fun k : ℕ ↦ (S ((mollifyCc f k).postcompCLM Complex.ofRealCLM)).re)
      atTop (𝓝 (evalCcAux S f)) :=
  (cauchySeq_mollifyCc_eval hpos f).tendsto_limUnder

private lemma tendsto_eval_eq_evalCcAux {S : 𝓢'(E, ℂ)} (hpos : S.IsPositive) (f : C_c(E, ℝ))
    {R : ℝ} (hR : 0 < R) {G : ℕ → 𝓢(E, ℝ)}
    (hG_supp : ∀ k : ℕ, tsupport (G k : E → ℝ) ⊆ closedBall (0 : E) R)
    (hG_unif : TendstoUniformly (fun k x ↦ G k x) (f : E → ℝ) atTop) :
    Tendsto (fun k : ℕ ↦ (S ((G k).postcompCLM Complex.ofRealCLM)).re)
      atTop (𝓝 (evalCcAux S f)) := by
  obtain ⟨R', _, _, hF_supp⟩ := exists_radius_tsupport_mollifyCc f
  set R₀ := max R R'
  have hR₀ : 0 < R₀ := lt_max_of_lt_left hR
  have hG₀ : ∀ k, tsupport (G k : E → ℝ) ⊆ closedBall (0 : E) R₀ := fun k ↦
    (hG_supp k).trans (closedBall_subset_closedBall (le_max_left _ _))
  have hF₀ : ∀ k, tsupport (mollifyCc f k : E → ℝ) ⊆ closedBall (0 : E) R₀ := fun k ↦
    (hF_supp k).trans (closedBall_subset_closedBall (le_max_right _ _))
  let χ : ContDiffBump (0 : E) := ⟨R₀, R₀ + 1, hR₀, by linarith⟩
  let χ_S : 𝓢(E, ℝ) := χ.hasCompactSupport.toSchwartzMap χ.contDiff
  set C := (S (χ_S.postcompCLM Complex.ofRealCLM)).re
  have hC0 : 0 ≤ C := hpos.re_nonneg fun x ↦ by
    rw [HasCompactSupport.toSchwartzMap_toFun]; exact χ.nonneg
  have hsub : Tendsto (fun k : ℕ ↦
      (S ((G k).postcompCLM Complex.ofRealCLM)).re -
        (S ((mollifyCc f k).postcompCLM Complex.ofRealCLM)).re) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]; intro δ hδ
    obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp
      ((Metric.tendstoUniformly_iff.mp hG_unif) (δ / (2 * (C + 1))) (div_pos hδ (by positivity)))
    obtain ⟨N₂, hN₂⟩ := Filter.eventually_atTop.mp
      ((Metric.tendstoUniformly_iff.mp (tendstoUniformly_mollifyCc f)) (δ / (2 * (C + 1)))
        (div_pos hδ (by positivity)))
    refine ⟨max N₁ N₂, fun k hk ↦ ?_⟩
    rw [Real.dist_eq, sub_zero]
    have hdiff : ∀ x : E, |G k x - mollifyCc f k x| ≤ 2 * (δ / (2 * (C + 1))) := fun x ↦ by
      have h1 : |f x - G k x| < δ / (2 * (C + 1)) :=
        Real.dist_eq _ _ ▸ hN₁ k (le_of_max_le_left hk) x
      have h2 : |f x - mollifyCc f k x| < δ / (2 * (C + 1)) :=
        Real.dist_eq _ _ ▸ hN₂ k (le_of_max_le_right hk) x
      calc |G k x - mollifyCc f k x|
        _ = |(f x - mollifyCc f k x) - (f x - G k x)| := by ring_nf
        _ ≤ |f x - mollifyCc f k x| + |f x - G k x| := abs_sub _ _
        _ ≤ 2 * (δ / (2 * (C + 1))) := by linarith
    calc |(S ((G k).postcompCLM Complex.ofRealCLM)).re -
            (S ((mollifyCc f k).postcompCLM Complex.ofRealCLM)).re|
      _ ≤ 2 * (δ / (2 * (C + 1))) * C :=
        abs_re_sub_le_of_tsupport_closedBall hpos hR₀ (hG₀ k) (hF₀ k) (by positivity) hdiff
      _ = δ * (C / (C + 1)) := by field_simp
      _ < δ * 1 := by gcongr; rw [div_lt_one (by positivity)]; linarith
      _ = δ := mul_one δ
  simpa using hsub.add (tendsto_mollifyCc_evalCcAux hpos f)

private noncomputable def positiveLinearMapOfIsPositive {S : 𝓢'(E, ℂ)} (hpos : S.IsPositive) :
    C_c(E, ℝ) →ₚ[ℝ] ℝ :=
  PositiveLinearMap.mk₀
    { toFun := evalCcAux S
      map_add' := fun f g ↦ by
        have hadd : ∀ k : ℕ, mollifyCc (f + g) k = mollifyCc f k + mollifyCc g k := fun k ↦ by
          let ρ := ContDiffBump.shrinking (c := (0 : E)) zero_lt_one k
          ext x; rw [mollifyCc_apply, add_apply, mollifyCc_apply, mollifyCc_apply]
          exact congrFun ((ρ.hasCompactSupport_normed.convolutionExists_left (lsmul ℝ ℝ)
            (ρ.continuous_normed (μ := volume))
            (f.continuous.locallyIntegrable : LocallyIntegrable (f : E → ℝ) volume)).distrib_add
            (ρ.hasCompactSupport_normed.convolutionExists_left (lsmul ℝ ℝ)
              (ρ.continuous_normed (μ := volume))
              (g.continuous.locallyIntegrable : LocallyIntegrable (g : E → ℝ) volume))) x
        have heq : (fun k : ℕ ↦
            (S ((mollifyCc (f + g) k).postcompCLM Complex.ofRealCLM)).re) =
            fun k ↦ (S ((mollifyCc f k).postcompCLM Complex.ofRealCLM)).re +
              (S ((mollifyCc g k).postcompCLM Complex.ofRealCLM)).re := by
          ext k; rw [hadd k, map_add, map_add, Complex.add_re]
        exact tendsto_nhds_unique (tendsto_mollifyCc_evalCcAux hpos (f + g))
          (heq ▸ (tendsto_mollifyCc_evalCcAux hpos f).add (tendsto_mollifyCc_evalCcAux hpos g))
      map_smul' := fun c f ↦ by
        have hsm : ∀ k : ℕ, mollifyCc (c • f) k = c • mollifyCc f k := fun k ↦ by
          ext x; rw [mollifyCc_apply, smul_apply, smul_eq_mul, mollifyCc_apply]
          exact congrFun (MeasureTheory.convolution_smul (y := c)) x
        have heq : (fun k : ℕ ↦
            (S ((mollifyCc (c • f) k).postcompCLM Complex.ofRealCLM)).re) =
            fun k ↦ c * (S ((mollifyCc f k).postcompCLM Complex.ofRealCLM)).re := by
          ext k
          have hpost : (c • mollifyCc f k).postcompCLM Complex.ofRealCLM =
              (c : ℂ) • ((mollifyCc f k).postcompCLM Complex.ofRealCLM) := by
            ext x; simp [Complex.real_smul]
          rw [hsm k, hpost, map_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re,
            Complex.ofReal_im, zero_mul, sub_zero]
        exact tendsto_nhds_unique (tendsto_mollifyCc_evalCcAux hpos (c • f))
          (by rw [heq, smul_eq_mul]; exact (tendsto_mollifyCc_evalCcAux hpos f).const_mul c) }
    (fun f hf ↦ ge_of_tendsto' (tendsto_mollifyCc_evalCcAux hpos f) fun k ↦
      hpos.re_nonneg fun x ↦ by
        rw [mollifyCc_apply, MeasureTheory.convolution_def]
        exact integral_nonneg fun t ↦ mul_nonneg (ContDiffBump.nonneg_normed _ _) (hf (x - t)))

private lemma positiveLinearMapOfIsPositive_apply {S : 𝓢'(E, ℂ)} (hpos : S.IsPositive)
    (f : C_c(E, ℝ)) : positiveLinearMapOfIsPositive hpos f = evalCcAux S f := rfl

private lemma positiveLinearMapOfIsPositive_eq_on_compactSupport {S : 𝓢'(E, ℂ)}
    (hpos : S.IsPositive) (ψ : 𝓢(E, ℝ)) (hψ : HasCompactSupport (ψ : E → ℝ)) :
    positiveLinearMapOfIsPositive hpos ⟨⟨ψ, ψ.continuous⟩, hψ⟩ =
      (S (ψ.postcompCLM Complex.ofRealCLM)).re := by
  obtain ⟨r, hr⟩ := hψ.isBounded.subset_closedBall (0 : E)
  have ht := tendsto_eval_eq_evalCcAux hpos ⟨⟨ψ, ψ.continuous⟩, hψ⟩
    (by positivity : 0 < max r 1)
    (fun _ ↦ hr.trans (closedBall_subset_closedBall (le_max_left _ _)))
    (Metric.tendstoUniformly_iff.mpr fun ε hε ↦ Eventually.of_forall fun _ _ ↦ by simp [hε])
  exact tendsto_nhds_unique ht tendsto_const_nhds

private lemma rieszMeasure_smul_of_dil {S : 𝓢'(E, ℂ)} (hpos : S.IsPositive)
    (hdil : ∀ {c : ℝ} (hc : 0 < c) (φ : 𝓢(E, ℂ)),
      S (compCLMOfContinuousLinearEquiv ℂ
        (ContinuousLinearEquiv.smulLeft (Units.mk0 c hc.ne')) φ) = ((c⁻¹ : ℝ) : ℂ) * S φ)
    {t : ℝ} (ht : 0 < t) {A : Set E} (hA : MeasurableSet A) :
    RealRMK.rieszMeasure (positiveLinearMapOfIsPositive hpos) (t • A) =
      ENNReal.ofReal t * RealRMK.rieszMeasure (positiveLinearMapOfIsPositive hpos) A := by
  set Λ := positiveLinearMapOfIsPositive hpos
  set μ := RealRMK.rieszMeasure Λ
  have hc : 0 < t⁻¹ := inv_pos.mpr ht
  let e_inv : E ≃ₜ E := Homeomorph.smulOfNeZero t⁻¹ hc.ne'
  have hmap_eq : μ.map e_inv = ENNReal.ofReal t • μ := by
    have : (μ.map e_inv).Regular := Measure.Regular.map e_inv
    have : (ENNReal.ofReal t • μ).Regular := Measure.Regular.smul ENNReal.ofReal_ne_top
    refine Measure.ext_of_integral_eq_on_compactlySupported fun f ↦ ?_
    let f_c : C_c(E, ℝ) :=
      ⟨⟨fun x ↦ f (t⁻¹ • x), f.continuous.comp e_inv.continuous⟩,
        f.hasCompactSupport.comp_homeomorph e_inv⟩
    have hint_lhs : ∫ x : E, f (e_inv x) ∂μ = Λ f_c := RealRMK.integral_rieszMeasure Λ f_c
    rw [e_inv.measurableEmbedding.integral_map, hint_lhs, integral_smul_measure,
      ENNReal.toReal_ofReal ht.le, RealRMK.integral_rieszMeasure, smul_eq_mul,
      positiveLinearMapOfIsPositive_apply, positiveLinearMapOfIsPositive_apply]
    obtain ⟨R, hR, _, hsupp⟩ := exists_radius_tsupport_mollifyCc f
    let G : ℕ → 𝓢(E, ℝ) := fun k ↦ compCLMOfContinuousLinearEquiv ℝ
      (ContinuousLinearEquiv.smulLeft (Units.mk0 t⁻¹ hc.ne')) (mollifyCc f k)
    have hG_supp : ∀ k : ℕ, tsupport (G k : E → ℝ) ⊆ closedBall (0 : E) (t * R) := fun k x hx ↦ by
      have hmem := hsupp k (tsupport_comp_subset_preimage (mollifyCc f k : E → ℝ)
        e_inv.continuous hx)
      rw [mem_closedBall_zero_iff] at hmem ⊢
      dsimp only [e_inv] at hmem
      rw [Homeomorph.smulOfNeZero_apply] at hmem
      dsimp only at hmem
      rw [norm_smul, Real.norm_of_nonneg hc.le] at hmem
      linarith [(mul_inv_le_iff₀ ht).mp (by simpa [mul_comm] using hmem : ‖x‖ * t⁻¹ ≤ R)]
    have ht1 := tendsto_eval_eq_evalCcAux hpos f_c (mul_pos ht hR) hG_supp
      ((tendstoUniformly_mollifyCc f).comp e_inv)
    have heq : (fun k : ℕ ↦ (S ((G k).postcompCLM Complex.ofRealCLM)).re) =
        fun k ↦ t * (S ((mollifyCc f k).postcompCLM Complex.ofRealCLM)).re := by
      ext k
      have hpost : (G k).postcompCLM Complex.ofRealCLM =
          compCLMOfContinuousLinearEquiv ℂ (ContinuousLinearEquiv.smulLeft (Units.mk0 t⁻¹ hc.ne'))
            ((mollifyCc f k).postcompCLM Complex.ofRealCLM) := by ext x; rfl
      rw [hpost, hdil hc, inv_inv, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero]
    exact tendsto_nhds_unique ht1 (heq ▸ (tendsto_mollifyCc_evalCcAux hpos f).const_mul t)
  have hpre : e_inv ⁻¹' A = t • A := by
    ext x; simp [e_inv, mem_smul_set_iff_inv_smul_mem₀ ht.ne']
  have happ := congrArg (fun ν : Measure E ↦ ν A) hmap_eq
  rwa [Measure.map_apply e_inv.measurable hA, hpre, smul_apply, smul_eq_mul] at happ

private lemma rieszMeasure_singleton_zero_eq_zero {S : 𝓢'(E, ℂ)} (hpos : S.IsPositive)
    (hdil : ∀ {c : ℝ} (hc : 0 < c) (φ : 𝓢(E, ℂ)),
      S (compCLMOfContinuousLinearEquiv ℂ
        (ContinuousLinearEquiv.smulLeft (Units.mk0 c hc.ne')) φ) = ((c⁻¹ : ℝ) : ℂ) * S φ) :
    RealRMK.rieszMeasure (positiveLinearMapOfIsPositive hpos) {(0 : E)} = 0 := by
  set μ := RealRMK.rieszMeasure (positiveLinearMapOfIsPositive hpos)
  have hfin : μ {(0 : E)} ≠ ⊤ :=
    ((measure_mono (singleton_subset_iff.mpr (mem_closedBall_self zero_le_one))).trans_lt
      (isCompact_closedBall (0 : E) 1).measure_lt_top).ne
  have hhalf := rieszMeasure_smul_of_dil hpos hdil (t := (1 / 2 : ℝ)) (by positivity)
    (measurableSet_singleton (0 : E))
  rw [show (1 / 2 : ℝ) • ({(0 : E)} : Set E) = {(0 : E)} by simp] at hhalf
  by_contra hne
  have h1 : (1 : ℝ≥0∞) * μ {(0 : E)} = ENNReal.ofReal (1 / 2 : ℝ) * μ {(0 : E)} := by
    simpa using hhalf
  have h2 := (ENNReal.mul_left_inj hne hfin).mp h1
  have hlt : ENNReal.ofReal (1 / 2 : ℝ) < 1 :=
    ENNReal.ofReal_one ▸ (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr (by norm_num)
  exact hlt.ne h2.symm

private lemma integrable_and_norm_integral_schwartz_le {μ : Measure E} [μ.Regular]
    (hsmul : ∀ {t : ℝ}, 0 < t → ∀ {A : Set E}, MeasurableSet A → μ (t • A) = ENNReal.ofReal t * μ A)
    (φ : 𝓢(E, ℝ)) :
    Integrable (φ : E → ℝ) μ ∧ |∫ x, φ x ∂μ| ≤ 5 * μ.real (closedBall (0 : E) 1) *
      max (SchwartzMap.seminorm ℝ 0 0 φ) (SchwartzMap.seminorm ℝ 2 0 φ) := by
  set M := max (SchwartzMap.seminorm ℝ 0 0 φ) (SchwartzMap.seminorm ℝ 2 0 φ)
  have hM0 : 0 ≤ M := le_max_of_le_left (apply_nonneg _ _)
  have hball_smul : ∀ R : ℝ, 0 < R → μ (closedBall (0 : E) R) =
      ENNReal.ofReal R * μ (closedBall (0 : E) 1) := fun R hR ↦ by
    have heq : R • closedBall (0 : E) 1 = closedBall (0 : E) R := by
      ext x; rw [mem_smul_set_iff_inv_smul_mem₀ hR.ne', mem_closedBall_zero_iff,
        mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR.le),
        inv_mul_le_iff₀ hR, mul_one]
    rw [← heq, hsmul hR measurableSet_closedBall]
  let S : ℕ → Set E := fun m ↦
    closedBall (0 : E) ((2 : ℝ) ^ (m + 1)) \ closedBall (0 : E) ((2 : ℝ) ^ m)
  have hcover : (univ : Set E) ⊆ closedBall (0 : E) 1 ∪ ⋃ m : ℕ, S m := fun x _ ↦ by
    by_cases hx1 : ‖x‖ ≤ 1
    · exact Or.inl (mem_closedBall_zero_iff.mpr hx1)
    · push Not at hx1; right
      have hex : ∃ m : ℕ, ‖x‖ ≤ (2 : ℝ) ^ (m + 1) := by
        obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt ‖x‖ (by norm_num : (1 : ℝ) < 2)
        exact ⟨k, hk.le.trans (pow_le_pow_right₀ one_le_two (Nat.le_succ k))⟩
      classical
      let m := Nat.find hex
      have hm_gt : (2 : ℝ) ^ m < ‖x‖ := by
        rcases eq_or_ne m 0 with hm0 | hm0
        · rw [hm0]; simpa using hx1
        · obtain ⟨m', hm'⟩ := Nat.exists_eq_succ_of_ne_zero hm0
          have hnot := Nat.find_min hex (hm' ▸ Nat.lt_succ_self m')
          rw [hm']; exact not_le.mp hnot
      exact mem_iUnion.mpr ⟨m, mem_closedBall_zero_iff.mpr (Nat.find_spec hex),
        fun hmem ↦ hm_gt.not_ge (mem_closedBall_zero_iff.mp hmem)⟩
  have hlin_ball : ∫⁻ x in closedBall (0 : E) 1, ‖φ x‖ₑ ∂μ ≤
      ENNReal.ofReal M * μ (closedBall (0 : E) 1) := by
    refine (lintegral_mono fun x ↦ ?_).trans_eq (setLIntegral_const _ _)
    rw [eNorm_eq_nnNorm, ← ENNReal.ofReal_coe_nnreal, coe_nnNorm]
    exact ENNReal.ofReal_le_ofReal (le_max_of_le_left (SchwartzMap.norm_le_seminorm ℝ φ x))
  have hlin_shell : ∀ m : ℕ, ∫⁻ x in S m, ‖φ x‖ₑ ∂μ ≤
      ENNReal.ofReal (2 * M) * ((2⁻¹ : ℝ≥0∞) ^ m * μ (closedBall (0 : E) 1)) := fun m ↦ by
    have hshell_bound : ∀ x ∈ S m, ‖φ x‖ ≤ M * ((4 : ℝ)⁻¹) ^ m := fun x hx ↦ by
      have hx_gt : (2 : ℝ) ^ m < ‖x‖ := not_le.mp (mem_closedBall_zero_iff.not.mp hx.2)
      have h4pos : (0 : ℝ) < 4 ^ m := by positivity
      have hsq : (4 : ℝ) ^ m ≤ ‖x‖ ^ 2 := by
        calc (4 : ℝ) ^ m = ((2 : ℝ) ^ m) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
          _ ≤ ‖x‖ ^ 2 := (sq_le_sq₀ (by positivity) (by positivity)).mpr hx_gt.le
      have hsem : ‖x‖ ^ 2 * ‖φ x‖ ≤ M := by
        have hle : ‖x‖ ^ 2 * ‖iteratedFDeriv ℝ 0 φ x‖ ≤ M :=
          le_max_of_le_right (SchwartzMap.le_seminorm ℝ 2 0 φ x)
        simpa [norm_iteratedFDeriv_zero] using hle
      have h1 : (4 : ℝ) ^ m * ‖φ x‖ ≤ ‖x‖ ^ 2 * ‖φ x‖ :=
        mul_le_mul_of_nonneg_right hsq (norm_nonneg _)
      calc ‖φ x‖
        _ ≤ ‖x‖ ^ 2 * ‖φ x‖ * ((4 : ℝ) ^ m)⁻¹ :=
          (le_mul_inv_iff₀ h4pos).mpr (by simpa [mul_comm] using h1)
        _ ≤ M * ((4 : ℝ) ^ m)⁻¹ := mul_le_mul_of_nonneg_right hsem (inv_nonneg.mpr h4pos.le)
        _ = M * ((4 : ℝ)⁻¹) ^ m := by rw [inv_pow]
    calc ∫⁻ x in S m, ‖φ x‖ₑ ∂μ
      _ ≤ ∫⁻ _ in S m, ENNReal.ofReal (M * ((4 : ℝ)⁻¹) ^ m) ∂μ := by
        refine setLIntegral_mono' (measurableSet_closedBall.diff measurableSet_closedBall)
          fun x hx ↦ ?_
        rw [eNorm_eq_nnNorm, ← ENNReal.ofReal_coe_nnreal, coe_nnNorm]
        exact ENNReal.ofReal_le_ofReal (hshell_bound x hx)
      _ = ENNReal.ofReal (M * ((4 : ℝ)⁻¹) ^ m) * μ (S m) := setLIntegral_const _ _
      _ ≤ ENNReal.ofReal (M * ((4 : ℝ)⁻¹) ^ m) * μ (closedBall (0 : E) ((2 : ℝ) ^ (m + 1))) := by
        gcongr; exact sdiff_subset
      _ = ENNReal.ofReal (2 * M) * ((2⁻¹ : ℝ≥0∞) ^ m * μ (closedBall (0 : E) 1)) := by
        rw [hball_smul _ (by positivity), ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
        have h42 : ((4 : ℝ)⁻¹) ^ m * (2 : ℝ) ^ m = ((2 : ℝ)⁻¹) ^ m := by rw [← mul_pow]; norm_num
        have halg : M * ((4 : ℝ)⁻¹) ^ m * (2 : ℝ) ^ (m + 1) = 2 * M * ((2 : ℝ)⁻¹) ^ m := by
          rw [pow_succ]
          calc M * ((4 : ℝ)⁻¹) ^ m * ((2 : ℝ) ^ m * 2)
            _ = 2 * M * (((4 : ℝ)⁻¹) ^ m * (2 : ℝ) ^ m) := by ring
            _ = 2 * M * ((2 : ℝ)⁻¹) ^ m := by rw [h42]
        rw [halg, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by positivity),
          ENNReal.ofReal_inv_of_pos zero_lt_two, ENNReal.ofReal_ofNat, mul_assoc]
  have htsum_geom : ∑' m : ℕ, (2⁻¹ : ℝ≥0∞) ^ m = 2 := by
    rw [ENNReal.tsum_geometric, show (1 : ℝ≥0∞) - 2⁻¹ = 2⁻¹ by simp, inv_inv]
  have hlin_univ : ∫⁻ x, ‖φ x‖ₑ ∂μ ≤ 5 * ENNReal.ofReal M * μ (closedBall (0 : E) 1) := by
    calc ∫⁻ x, ‖φ x‖ₑ ∂μ
      _ = ∫⁻ x in univ, ‖φ x‖ₑ ∂μ := (setLIntegral_univ _).symm
      _ ≤ (∫⁻ x in closedBall (0 : E) 1, ‖φ x‖ₑ ∂μ) + ∫⁻ x in ⋃ m : ℕ, S m, ‖φ x‖ₑ ∂μ :=
        (lintegral_mono_set hcover).trans (lintegral_union_le _ _ _)
      _ ≤ ENNReal.ofReal M * μ (closedBall (0 : E) 1) +
          ∑' m : ℕ, ENNReal.ofReal (2 * M) * ((2⁻¹ : ℝ≥0∞) ^ m * μ (closedBall (0 : E) 1)) :=
        add_le_add hlin_ball ((lintegral_iUnion_le _ _).trans (tsum_le_tsum hlin_shell))
      _ = 5 * ENNReal.ofReal M * μ (closedBall (0 : E) 1) := by
        simp_rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_right]
        rw [htsum_geom, ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat]; ring
  have hB1 : μ (closedBall (0 : E) 1) < ⊤ := (isCompact_closedBall (0 : E) 1).measure_lt_top
  have htop : 5 * ENNReal.ofReal M * μ (closedBall (0 : E) 1) < ⊤ :=
    ENNReal.mul_lt_top (ENNReal.mul_lt_top (by simp) ENNReal.ofReal_lt_top) hB1
  have hint : Integrable (φ : E → ℝ) μ :=
    ⟨φ.continuous.aestronglyMeasurable, hlin_univ.trans_lt htop⟩
  refine ⟨hint, ?_⟩
  calc |∫ x, φ x ∂μ|
    _ ≤ ∫ x, ‖φ x‖ ∂μ := Real.norm_eq_abs _ ▸ norm_integral_le_integral_norm _
    _ = (∫⁻ x, ‖φ x‖ₑ ∂μ).toReal := integral_norm_eq_lintegral_eNorm hint.aestronglyMeasurable
    _ ≤ (5 * ENNReal.ofReal M * μ (closedBall (0 : E) 1)).toReal :=
      ENNReal.toReal_mono htop.ne hlin_univ
    _ = 5 * μ.real (closedBall (0 : E) 1) * M := by
      rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofNat,
        ENNReal.toReal_ofReal hM0, measureReal_def]; ring

private lemma exists_radonMeasure_of_isPositive_dil {S : 𝓢'(E, ℂ)} (hpos : S.IsPositive)
    (hdil : ∀ {c : ℝ} (hc : 0 < c) (φ : 𝓢(E, ℂ)),
      S (compCLMOfContinuousLinearEquiv ℂ
        (ContinuousLinearEquiv.smulLeft (Units.mk0 c hc.ne')) φ) = ((c⁻¹ : ℝ) : ℂ) * S φ) :
    ∃ μ : Measure E, μ.Regular ∧ μ {(0 : E)} = 0 ∧
      (∀ {t : ℝ}, 0 < t → ∀ {A : Set E}, MeasurableSet A → μ (t • A) = ENNReal.ofReal t * μ A) ∧
      ∀ φ : 𝓢(E, ℂ), Integrable (φ : E → ℂ) μ ∧ S φ = ∫ x, φ x ∂μ := by
  set Λ := positiveLinearMapOfIsPositive hpos
  set μ := RealRMK.rieszMeasure Λ
  have hsmul : ∀ {t : ℝ}, 0 < t → ∀ {A : Set E}, MeasurableSet A →
      μ (t • A) = ENNReal.ofReal t * μ A :=
    fun {t} ht {A} hA ↦ rieszMeasure_smul_of_dil hpos hdil ht hA
  have hreal_eq : ∀ φ : 𝓢(E, ℝ), Integrable (φ : E → ℝ) μ ∧
      ∫ x, φ x ∂μ = (S (φ.postcompCLM Complex.ofRealCLM)).re := by
    let L_int : 𝓢(E, ℝ) →ₗ[ℝ] ℝ :=
      { toFun := fun φ ↦ ∫ x, φ x ∂μ
        map_add' := fun φ ψ ↦ integral_add
          (integrable_and_norm_integral_schwartz_le hsmul φ).1
          (integrable_and_norm_integral_schwartz_le hsmul ψ).1
        map_smul' := fun c φ ↦ by simp [integral_const_mul] }
    have hL_cont : Continuous L_int := by
      refine continuous_of_continuousAt_zero L_int.toAddMonoidHom ?_
      rw [ContinuousAt, map_zero]
      let g : 𝓢(E, ℝ) → ℝ := fun φ ↦ 5 * μ.real (closedBall (0 : E) 1) *
        max (SchwartzMap.seminorm ℝ 0 0 φ) (SchwartzMap.seminorm ℝ 2 0 φ)
      have hg_cont : Continuous g := continuous_const.mul
        (((schwartz_withSeminorms ℝ E ℝ).continuous_seminorm (0, 0)).max
          ((schwartz_withSeminorms ℝ E ℝ).continuous_seminorm (2, 0)))
      exact squeeze_zero_norm
        (fun φ ↦ by simpa [L_int, g, Real.norm_eq_abs] using
          (integrable_and_norm_integral_schwartz_le hsmul φ).2)
        (hg_cont.tendsto' 0 0 (by simp [g]))
    have hS_cont : Continuous (fun φ : 𝓢(E, ℝ) ↦ (S (φ.postcompCLM Complex.ofRealCLM)).re) :=
      Complex.continuous_re.comp
        (S.continuous.comp (SchwartzMap.postcompCLM (𝕜 := ℝ) Complex.ofRealCLM).continuous)
    have heq_fn : (L_int : 𝓢(E, ℝ) → ℝ) = fun φ ↦ (S (φ.postcompCLM Complex.ofRealCLM)).re :=
      Continuous.ext_on (SchwartzMap.dense_hasCompactSupport (E := E) (F := ℝ)) hL_cont hS_cont
        fun ψ hψ ↦ (RealRMK.integral_rieszMeasure Λ ⟨⟨ψ, ψ.continuous⟩, hψ⟩).trans
          (positiveLinearMapOfIsPositive_eq_on_compactSupport hpos ψ hψ)
    exact fun φ ↦ ⟨(integrable_and_norm_integral_schwartz_le hsmul φ).1, congrFun heq_fn φ⟩
  refine ⟨μ, inferInstance, rieszMeasure_singleton_zero_eq_zero hpos hdil, hsmul, fun φ ↦ ?_⟩
  let φ_re : 𝓢(E, ℝ) := φ.postcompCLM Complex.reCLM
  let φ_im : 𝓢(E, ℝ) := φ.postcompCLM Complex.imCLM
  have hre := hreal_eq φ_re
  have him := hreal_eq φ_im
  have hdecomp_fn : (φ : E → ℂ) = fun x ↦ (φ_re x : ℂ) + Complex.I * (φ_im x : ℂ) := by
    ext x; change φ x = ((φ x).re : ℂ) + Complex.I * ((φ x).im : ℂ); simp [mul_comm Complex.I]
  have hi1 : Integrable (fun x : E ↦ (φ_re x : ℂ)) μ := hre.1.ofReal
  have hi2 : Integrable (fun x : E ↦ Complex.I * (φ_im x : ℂ)) μ :=
    him.1.ofReal.const_mul Complex.I
  refine ⟨hdecomp_fn ▸ hi1.add hi2, ?_⟩
  have hdecomp_S : φ = φ_re.postcompCLM Complex.ofRealCLM +
      Complex.I • φ_im.postcompCLM Complex.ofRealCLM := by
    ext x; change φ x = ((φ x).re : ℂ) + Complex.I * ((φ x).im : ℂ); simp [mul_comm Complex.I]
  calc S φ
    _ = S (φ_re.postcompCLM Complex.ofRealCLM) +
        Complex.I * S (φ_im.postcompCLM Complex.ofRealCLM) := by
      conv_lhs => rw [hdecomp_S]
      rw [map_add, map_smul, smul_eq_mul]
    _ = ((∫ x, φ_re x ∂μ : ℝ) : ℂ) + Complex.I * ((∫ x, φ_im x ∂μ : ℝ) : ℂ) := by
      rw [hpos.apply_postcomp_ofReal_eq_re φ_re, hpos.apply_postcomp_ofReal_eq_re φ_im,
        hre.2, him.2]
    _ = ∫ x, φ x ∂μ := by
      rw [← integral_complex_ofReal, ← integral_complex_ofReal, ← integral_const_mul,
        ← integral_add hi1 hi2]
      exact integral_congr_ae (ae_of_all _ fun x ↦ (congrFun hdecomp_fn x).symm)

/-- Polar sphere measure representation of the Fourier transform of a positive-definite
homogeneous distribution of degree $-1$ (Koldobsky, *Fourier Analysis in Convex Geometry*,
Lemma 2.24): there exists a finite Borel measure $\mu_0$ on the unit sphere $S(E)$ such that
$(\mathcal{F}(E_{-1} w))(\varphi) = \int_{S(E)} \left(\int_0^\infty \varphi(r \theta)\,dr\right)
d\mu_0(\theta)$ for every Schwartz function $\varphi \in \mathcal{S}(E, \mathbb{C})$. -/
theorem exists_sphereMeasure_of_isPositiveDefinite_degree_neg_one
    (hdim : 2 ≤ Module.finrank ℝ E) {w : sphere (0 : E) 1 → ℝ}
    (hw : Integrable w (volume : Measure E).toSphere)
    (hpd : (homogeneousTemperedDistribution (-1)
      (neg_one_mem_Ioo_neg_finrank hdim) w hw).IsPositiveDefinite) :
    ∃ μ₀ : Measure (sphere (0 : E) 1), IsFiniteMeasure μ₀ ∧
      ∀ φ : 𝓢(E, ℂ),
        (∀ θ : sphere (0 : E) 1,
          IntegrableOn (fun r : ℝ ↦ φ (r • θ.1)) (Ioi (0 : ℝ)) volume) ∧
        Integrable (fun θ : sphere (0 : E) 1 ↦ ∫ r in Ioi (0 : ℝ), φ (r • θ.1)) μ₀ ∧
        𝓕 (homogeneousTemperedDistribution (-1)
          (neg_one_mem_Ioo_neg_finrank hdim) w hw) φ =
          ∫ θ : sphere (0 : E) 1, (∫ r in Ioi (0 : ℝ), φ (r • θ.1)) ∂μ₀ := by
  set n := Module.finrank ℝ E
  have hn_pos : 0 < n := by omega
  have : Nontrivial E := Module.nontrivial_of_finrank_pos hn_pos
  set S := 𝓕 (homogeneousTemperedDistribution (-1) (neg_one_mem_Ioo_neg_finrank hdim) w hw)
  obtain ⟨μ, _, hμ0, hsmul, hS_eq⟩ := exists_radonMeasure_of_isPositive_dil
    (TemperedDistribution.isPositiveDefinite_iff.mp hpd)
    (fun hc φ ↦ fourier_homogeneous_neg_one_comp_smul_pos hdim hw hc φ)
  set μ₀ : Measure (sphere (0 : E) 1) := ((n : ℝ≥0∞))⁻¹ • μ.toSphere
  have hμ₀_apply : ∀ {s : Set (sphere (0 : E) 1)}, MeasurableSet s →
      μ₀ s = μ (Ioo (0 : ℝ) 1 • (((↑) : sphere (0 : E) 1 → E) '' s)) := fun hs ↦ by
    rw [smul_apply, μ.toSphere_apply' hs, smul_eq_mul, ← mul_assoc,
      ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr hn_pos.ne') (ENNReal.natCast_ne_top n), one_mul]
  have hμ₀_fin : IsFiniteMeasure μ₀ := by
    refine ⟨?_⟩
    rw [hμ₀_apply MeasurableSet.univ, image_univ, Subtype.range_coe]
    refine (measure_mono ?_).trans_lt (isCompact_closedBall (0 : E) 1).measure_lt_top
    rintro _ ⟨r, hr, u, hu, rfl⟩
    rw [mem_closedBall_zero_iff, norm_smul, mem_sphere_zero_iff_norm.mp hu, mul_one,
      Real.norm_of_nonneg hr.1.le]
    exact hr.2.le
  have hmp : MeasurePreserving (homeomorphUnitSphereProd E) (μ.comap Subtype.val)
      (μ₀.prod (Measure.volumeIoiPow 0)) := by
    refine ⟨(homeomorphUnitSphereProd E).measurable, .symm ?_⟩
    refine Measure.prod_eq_generateFrom MeasurableSpace.generateFrom_measurableSet
      ((borel_eq_generateFrom_Iio _).symm.trans BorelSpace.measurable_eq.symm)
      MeasurableSpace.isPiSystem_measurableSet isPiSystem_Iio
      μ₀.toFiniteSpanningSetsIn (Measure.finiteSpanningSetsIn_volumeIoiPow_range_Iio 0)
      fun s hs ↦ forall_mem_range.2 fun r ↦ ?_
    have hs_m : MeasurableSet s := hs.out
    have hIoo : Ioo (0 : ℝ) r.1 = r.1 • Ioo (0 : ℝ) 1 := by
      ext t
      rw [mem_smul_set_iff_inv_smul_mem₀ r.2.out.ne', smul_eq_mul, Set.mem_Ioo, Set.mem_Ioo]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨mul_pos (inv_pos.mpr r.2.out) h1,
          (inv_mul_lt_iff₀ r.2.out).mpr (by linarith)⟩,
        fun ⟨h1, h2⟩ ↦ ⟨(mul_pos_iff_of_pos_left (inv_pos.mpr r.2.out)).mp h1,
          by linarith [(inv_mul_lt_iff₀ r.2.out).mp h2]⟩⟩
    have hmeas_sec : MeasurableSet (Ioo (0 : ℝ) 1 • (((↑) : sphere (0 : E) 1 → E) '' s)) := by
      let r1 : Ioi (0 : ℝ) := ⟨1, mem_Ioi.mpr zero_lt_one⟩
      have heq_sec : Ioo (0 : ℝ) 1 • (((↑) : sphere (0 : E) 1 → E) '' s) =
          (↑) '' (homeomorphUnitSphereProd E ⁻¹' (s ×ˢ Iio r1)) := by
        change Ioo (0 : ℝ) r1.1 • (((↑) : sphere (0 : E) 1 → E) '' s) = _
        rw [← image2_smul, image2_image_right, ← Homeomorph.image_symm, image_image,
          ← image_subtype_val_Ioi_Iio, image2_image_left, image2_swap, ← image_prod]; rfl
      rw [heq_sec]
      exact (MeasurableEmbedding.subtype_coe
        (measurableSet_singleton (0 : E)).compl).measurableSet_image.mpr
        ((homeomorphUnitSphereProd E).measurable (hs_m.prod measurableSet_Iio))
    rw [(homeomorphUnitSphereProd E).measurableEmbedding.map_apply (μ.comap Subtype.val)
        (s ×ˢ Iio r),
      (MeasurableEmbedding.subtype_coe (measurableSet_singleton (0 : E)).compl).comap_apply,
      μ.toSphere_apply_aux s r, hIoo, smul_assoc, hsmul r.2.out hmeas_sec, hμ₀_apply hs_m,
      Measure.volumeIoiPow_apply_Iio 0 r]
    simp [mul_comm]
  refine ⟨μ₀, hμ₀_fin, fun φ ↦ ⟨fun θ ↦ integrableOn_Ioi_ray_schwartz φ θ, ?_⟩⟩
  obtain ⟨hint_μ, hS_int⟩ := hS_eq φ
  have hemb := (homeomorphUnitSphereProd E).measurableEmbedding
  let g : sphere (0 : E) 1 × Ioi (0 : ℝ) → ℂ := fun p ↦ φ ((p.2 : ℝ) • (p.1 : E))
  have hg_comp : g ∘ homeomorphUnitSphereProd E = (φ : E → ℂ) ∘ Subtype.val :=
    funext fun x ↦ congrArg (φ : E → ℂ) (TauCeti.homeomorphUnitSphereProd_snd_smul_fst x)
  have hint_prod : Integrable g (μ₀.prod (Measure.volumeIoiPow 0)) := by
    rw [← hmp.integrable_comp_emb hemb, hg_comp,
      ← integrableOn_iff_comap_subtypeVal (measurableSet_singleton (0 : E)).compl]
    exact hint_μ.integrableOn
  have hray_eq : ∀ θ : sphere (0 : E) 1,
      ∫ r : Ioi (0 : ℝ), g (θ, r) ∂Measure.volumeIoiPow 0 =
        ∫ r in Ioi (0 : ℝ), φ (r • θ.1) := fun θ ↦ by
    simpa [g] using TauCeti.integral_volumeIoiPow 0 (fun r : ℝ ↦ φ (r • θ.1))
  refine ⟨by simpa only [hray_eq] using hint_prod.integral_prod_left, ?_⟩
  have hrest : μ.restrict ({(0 : E)}ᶜ) = μ :=
    Measure.restrict_eq_self_of_ae_mem (by rw [ae_iff]; simpa using hμ0)
  calc S φ
    _ = ∫ x : ({(0 : E)}ᶜ : Set E), φ x ∂(μ.comap Subtype.val) := by
      rw [hS_int, integral_subtype_comap (measurableSet_singleton (0 : E)).compl (φ : E → ℂ), hrest]
    _ = ∫ p, g p ∂(μ₀.prod (Measure.volumeIoiPow 0)) := by
      rw [← hmp.integral_comp hemb g]
      exact integral_congr_ae (ae_of_all _ fun x ↦ (congrFun hg_comp x).symm)
    _ = ∫ θ : sphere (0 : E) 1, (∫ r in Ioi (0 : ℝ), φ (r • θ.1)) ∂μ₀ :=
      (integral_prod g hint_prod).trans (integral_congr_ae (ae_of_all _ hray_eq))

/-- Polar sphere measure representation under Koldobsky's angular Fourier transform
`TemperedDistribution.angularFourier` for a positive-definite homogeneous distribution of
degree $-1$: there exists a finite Borel measure $\gamma_0$ on $S(E)$ such that
$\langle \widehat{E_{-1} w}, \varphi \rangle =
\int_{S(E)} \left(\int_0^\infty \varphi(r \theta)\,dr\right) d\gamma_0(\theta)$ for every
$\varphi \in \mathcal{S}(E, \mathbb{C})$. -/
theorem exists_angularSphereMeasure_of_isPositiveDefinite_degree_neg_one
    (hdim : 2 ≤ Module.finrank ℝ E) {w : sphere (0 : E) 1 → ℝ}
    (hw : Integrable w (volume : Measure E).toSphere)
    (hpd : (homogeneousTemperedDistribution (-1)
      (neg_one_mem_Ioo_neg_finrank hdim) w hw).IsPositiveDefinite) :
    ∃ γ₀ : Measure (sphere (0 : E) 1), IsFiniteMeasure γ₀ ∧
      ∀ φ : 𝓢(E, ℂ),
        (∀ θ : sphere (0 : E) 1,
          IntegrableOn (fun r : ℝ ↦ φ (r • θ.1)) (Ioi (0 : ℝ)) volume) ∧
        Integrable (fun θ : sphere (0 : E) 1 ↦ ∫ r in Ioi (0 : ℝ), φ (r • θ.1)) γ₀ ∧
        TemperedDistribution.angularFourier
          (homogeneousTemperedDistribution (-1)
            (neg_one_mem_Ioo_neg_finrank hdim) w hw) φ =
          ∫ θ : sphere (0 : E) 1, (∫ r in Ioi (0 : ℝ), φ (r • θ.1)) ∂γ₀ := by
  obtain ⟨μ₀, hμ₀_fin, hμ₀⟩ :=
    exists_sphereMeasure_of_isPositiveDefinite_degree_neg_one hdim hw hpd
  set n := Module.finrank ℝ E
  have h2pi : 0 < 2 * Real.pi := by positivity
  set c : ℝ := (2 * Real.pi) ^ (n - 1)
  have hc_pos : 0 < c := by positivity
  set γ₀ : Measure (sphere (0 : E) 1) := ENNReal.ofReal c • μ₀
  have hγ₀_fin : IsFiniteMeasure γ₀ :=
    ⟨by rw [smul_apply, smul_eq_mul]
        exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top μ₀ univ)⟩
  refine ⟨γ₀, hγ₀_fin, fun φ ↦ ⟨fun θ ↦ integrableOn_Ioi_ray_schwartz φ θ,
    (hμ₀ φ).2.1.smul_measure ENNReal.ofReal_ne_top, ?_⟩⟩
  let φ_dil : 𝓢(E, ℂ) :=
    compCLMOfContinuousLinearEquiv ℂ
      (ContinuousLinearEquiv.smulLeft (Units.mk0 (2 * Real.pi) h2pi.ne')) φ
  rw [TemperedDistribution.angularFourier_apply,
    TemperedDistribution.angularFourierSchwartz_eq_smul_fourier_comp, map_smul,
    ← TemperedDistribution.fourier_apply, (hμ₀ φ_dil).2.2]
  have hray_dil : ∀ θ : sphere (0 : E) 1,
      ∫ r in Ioi (0 : ℝ), φ_dil (r • θ.1) =
        (((2 * Real.pi)⁻¹ : ℝ) : ℂ) * ∫ s in Ioi (0 : ℝ), φ (s • θ.1) := fun θ ↦ by
    have hcongr : (fun r : ℝ ↦ φ_dil (r • θ.1)) = fun r ↦ φ (((2 * Real.pi) * r) • θ.1) := by
      ext r; change φ ((2 * Real.pi) • (r • θ.1)) = _; rw [smul_smul]
    rw [hcongr, setIntegral_Ioi_smul_ray h2pi φ θ.1]
  simp_rw [hray_dil]
  rw [integral_const_mul, integral_smul_measure, ENNReal.toReal_ofReal hc_pos.le,
    Complex.real_smul]
  change (((2 * Real.pi) ^ n : ℝ) : ℂ) *
      ((((2 * Real.pi)⁻¹ : ℝ) : ℂ) *
        ∫ θ : sphere (0 : E) 1, (∫ s in Ioi (0 : ℝ), φ (s • θ.1)) ∂μ₀) =
    (c : ℂ) * ∫ θ : sphere (0 : E) 1, (∫ r in Ioi (0 : ℝ), φ (r • θ.1)) ∂μ₀
  rw [← mul_assoc, ← Complex.ofReal_mul]
  congr 2
  have hn1 : n - 1 + 1 = n := by omega
  rw [← hn1, pow_succ, mul_inv_cancel_right₀ h2pi.ne']

end PolarSphereMeasure

section SphericalParseval

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private noncomputable def schwartzRadialProfile (Ψ : 𝓢(E, ℝ)) (v : sphere (0 : E) 1) : ℝ :=
  ∫ r in Ioi (0 : ℝ), r ^ (Module.finrank ℝ E - 2) * Ψ (r • v.1)

private lemma integral_univ_eq_two_mul_Ioi_of_even {h : ℝ → ℂ} (hh : Integrable h volume)
    (heven : ∀ r : ℝ, h (-r) = h r) :
    ∫ t : ℝ, h t = 2 * ∫ r in Ioi (0 : ℝ), h r := by
  have hnull : (volume : Measure ℝ) ((Ioi (0 : ℝ) ∪ Iio (0 : ℝ))ᶜ) = 0 := by
    have hcompl : (Ioi (0 : ℝ) ∪ Iio (0 : ℝ))ᶜ = {(0 : ℝ)} := by
      ext x; simp only [mem_compl_iff, mem_union, mem_Ioi, mem_Iio, not_or, not_lt,
        mem_singleton_iff]
      exact ⟨fun ⟨h1, h2⟩ ↦ le_antisymm h1 h2, fun hx ↦ ⟨hx.le, hx.ge⟩⟩
    rw [hcompl, Real.volume_singleton]
  have hae : (Ioi (0 : ℝ) ∪ Iio (0 : ℝ) : Set ℝ) =ᵐ[volume] univ := by
    filter_upwards [compl_mem_ae_iff.mpr hnull] with x hx
    rw [compl_compl] at hx; exact iff_of_true hx (mem_univ x)
  rw [← setIntegral_univ, ← setIntegral_congr_set hae,
    setIntegral_union (disjoint_iff_inf_le.mpr fun x hx ↦ (lt_asymm hx.1 hx.2).elim)
      measurableSet_Iio hh.integrableOn hh.integrableOn]
  have hemb : MeasurableEmbedding (Neg.neg : ℝ → ℝ) := (Homeomorph.neg ℝ).measurableEmbedding
  have hneg_int : ∫ r in Iio (0 : ℝ), h r = ∫ r in Ioi (0 : ℝ), h r := by
    calc ∫ r in Iio (0 : ℝ), h r
      _ = ∫ r, (Iio (0 : ℝ)).indicator h r ∂Measure.map Neg.neg volume := by
        rw [Measure.map_neg_eq_self volume, integral_indicator measurableSet_Iio]
      _ = ∫ r, (Iio (0 : ℝ)).indicator h (-r) := hemb.integral_map _
      _ = ∫ r in Ioi (0 : ℝ), h r := by
        rw [← integral_indicator measurableSet_Ioi]
        refine integral_congr_ae (ae_of_all _ fun r ↦ ?_)
        dsimp only
        by_cases hr : 0 < r
        · have hnr : -r ∈ Iio (0 : ℝ) := neg_lt_zero.mpr hr
          have hpr : r ∈ Ioi (0 : ℝ) := hr
          rw [indicator_of_mem hnr, indicator_of_mem hpr, heven r]
        · have hnr : -r ∉ Iio (0 : ℝ) := fun hm ↦ hr (neg_lt_zero.mp hm)
          have hpr : r ∉ Ioi (0 : ℝ) := hr
          rw [indicator_of_notMem hnr, indicator_of_notMem hpr]
  rw [hneg_int, two_mul]

private lemma spherical_parseval_fourier_schwartzRadialProfile (hdim : 2 ≤ Module.finrank ℝ E)
    {w : sphere (0 : E) 1 → ℝ} (hw : Integrable w (volume : Measure E).toSphere)
    {μ₀ : Measure (sphere (0 : E) 1)}
    (hμ₀ : ∀ φ : 𝓢(E, ℂ),
      𝓕 (homogeneousTemperedDistribution (-1) (neg_one_mem_Ioo_neg_finrank hdim) w hw) φ =
        ∫ θ : sphere (0 : E) 1, (∫ r in Ioi (0 : ℝ), φ (r • θ.1)) ∂μ₀)
    (Ψ : 𝓢(E, ℝ)) (hΨ_even : ∀ x : E, Ψ (-x) = Ψ x) :
    ∫ θ : sphere (0 : E) 1, (1 / 2 : ℝ) * funkTransform (schwartzRadialProfile Ψ) θ ∂μ₀ =
      ∫ v : sphere (0 : E) 1,
        schwartzRadialProfile Ψ v * w v ∂(volume : Measure E).toSphere := by
  set n := Module.finrank ℝ E
  let Ψ_c : 𝓢(E, ℂ) := Ψ.postcompCLM Complex.ofRealCLM
  have hFF : 𝓕 (𝓕 Ψ_c) = Ψ_c := by
    ext x
    have h1 := SchwartzMap.fourierInv_apply_eq_fourier_neg (𝓕 Ψ_c) (-x)
    rw [neg_neg, FourierTransform.fourierInv_fourier_eq] at h1
    exact h1.symm.trans (congrArg Complex.ofReal (hΨ_even x))
  have hF_even : ∀ x : E, 𝓕 Ψ_c (-x) = 𝓕 Ψ_c x := fun x ↦ by
    rw [← SchwartzMap.fourierInv_apply_eq_fourier_neg]
    conv_lhs => rw [← hFF]
    rw [FourierTransform.fourierInv_fourier_eq]
  have hray_eq : ∀ θ : sphere (0 : E) 1,
      ∫ r in Ioi (0 : ℝ), 𝓕 Ψ_c (r • θ.1) =
        (((1 / 2 : ℝ) * funkTransform (schwartzRadialProfile Ψ) θ : ℝ) : ℂ) := fun θ ↦ by
    have htwo := integral_univ_eq_two_mul_Ioi_of_even
      (integrable_line_fourier_schwartz Ψ_c θ) (fun r ↦ by rw [neg_smul, hF_even])
    have hfin_orth : Module.finrank ℝ (ℝ ∙ (θ : E))ᗮ = n - 1 := by
      have h1 := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ (θ : E))
      have hθ_ne : (θ : E) ≠ 0 := fun h0 ↦ by
        have := norm_eq_of_mem_sphere θ; rw [h0, norm_zero] at this; exact zero_ne_one this
      rw [finrank_span_singleton hθ_ne] at h1; omega
    have hnt_orth : Nontrivial (ℝ ∙ (θ : E))ᗮ :=
      Module.nontrivial_of_finrank_pos (by rw [hfin_orth]; omega)
    have hint_orth : Integrable (fun y : (ℝ ∙ (θ : E))ᗮ ↦ Ψ y.1) volume := by
      set M := ((Finset.Iic (n, 0)).sup fun m ↦ SchwartzMap.seminorm ℝ m.1 m.2) Ψ
      have hdom : Integrable (fun y : (ℝ ∙ (θ : E))ᗮ ↦
          (2 : ℝ) ^ n * M * (1 + ‖y‖) ^ (-(n : ℝ))) volume :=
        (integrable_one_add_norm
          (by rw [hfin_orth]; exact_mod_cast (by omega : n - 1 < n))).const_mul _
      refine hdom.mono' (Ψ.continuous.comp continuous_subtype_val).aestronglyMeasurable
        (ae_of_all _ fun y ↦ ?_)
      have hb : (1 + ‖y.1‖) ^ n * ‖Ψ y.1‖ ≤ 2 ^ n * M := by
        simpa [norm_iteratedFDeriv_zero] using
          SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (n, 0)) (k := n) (n := 0)
            le_rfl le_rfl Ψ y.1
      have hp : 0 < (1 + ‖y.1‖) ^ n := by positivity
      calc ‖Ψ y.1‖
        _ = (1 + ‖y.1‖) ^ n * ‖Ψ y.1‖ * ((1 + ‖y.1‖) ^ n)⁻¹ := by field_simp [hp.ne']
        _ ≤ 2 ^ n * M * ((1 + ‖y.1‖) ^ n)⁻¹ :=
          mul_le_mul_of_nonneg_right hb (inv_nonneg.mpr hp.le)
        _ = 2 ^ n * M * (1 + ‖y‖) ^ (-(n : ℝ)) := by
          rw [Submodule.norm_coe, Real.rpow_neg (by positivity), Real.rpow_natCast]
    have hslice : ∫ t : ℝ, 𝓕 Ψ_c (t • θ.1) =
        ((funkTransform (schwartzRadialProfile Ψ) θ : ℝ) : ℂ) := by
      rw [integral_line_fourier_schwartz_eq_hyperplane Ψ_c θ]
      change (∫ y : (ℝ ∙ (θ : E))ᗮ, (Ψ y.1 : ℂ)) = _
      rw [integral_complex_ofReal,
        TauCeti.integral_eq_integral_toSphere_integral_Ioi
          (fun y : (ℝ ∙ (θ : E))ᗮ ↦ Ψ y.1) hint_orth,
        hfin_orth, show n - 1 - 1 = n - 2 by omega, funkTransform_def]
      rfl
    rw [hslice] at htwo
    calc ∫ r in Ioi (0 : ℝ), 𝓕 Ψ_c (r • θ.1)
      _ = (2 : ℂ)⁻¹ * (2 * ∫ r in Ioi (0 : ℝ), 𝓕 Ψ_c (r • θ.1)) := by field_simp
      _ = (((1 / 2 : ℝ) * funkTransform (schwartzRadialProfile Ψ) θ : ℝ) : ℂ) := by
        rw [← htwo]; push_cast; ring
  have hid := hμ₀ (𝓕 Ψ_c)
  rw [TemperedDistribution.fourier_apply, hFF,
    homogeneousTemperedDistribution_eq_integral_toSphere] at hid
  have hexp : ((n - 1 : ℕ) : ℝ) + (-1 : ℝ) = ((n - 2 : ℕ) : ℝ) := by
    have hn1 : 1 ≤ n := by omega
    rw [Nat.cast_sub hn1, Nat.cast_sub hdim, Nat.cast_one]; norm_num; ring
  have hlhs : ∫ v : sphere (0 : E) 1, (w v : ℂ) *
      (∫ r in Ioi (0 : ℝ), ((r ^ (((n - 1 : ℕ) : ℝ) + (-1 : ℝ)) : ℝ) : ℂ) * Ψ_c (r • v.1))
        ∂(volume : Measure E).toSphere =
      ((∫ v : sphere (0 : E) 1, schwartzRadialProfile Ψ v * w v
        ∂(volume : Measure E).toSphere : ℝ) : ℂ) := by
    have hcongr : (fun v : sphere (0 : E) 1 ↦ (w v : ℂ) *
        ∫ r in Ioi (0 : ℝ), ((r ^ (((n - 1 : ℕ) : ℝ) + (-1 : ℝ)) : ℝ) : ℂ) * Ψ_c (r • v.1)) =
        fun v ↦ ((schwartzRadialProfile Ψ v * w v : ℝ) : ℂ) := by
      ext v; rw [hexp]
      have h1 : (fun r : ℝ ↦ ((r ^ ((n - 2 : ℕ) : ℝ) : ℝ) : ℂ) * Ψ_c (r • v.1)) =
          fun r ↦ ((r ^ (n - 2) * Ψ (r • v.1) : ℝ) : ℂ) := by
        ext r; rw [Real.rpow_natCast]; simp [Ψ_c]
      simp_rw [h1]; rw [integral_complex_ofReal, schwartzRadialProfile]; push_cast; ring
    rw [integral_congr_ae (ae_of_all _ (congrFun hcongr)), integral_complex_ofReal]
  have hrhs : ∫ θ : sphere (0 : E) 1, (∫ r in Ioi (0 : ℝ), 𝓕 Ψ_c (r • θ.1)) ∂μ₀ =
      ((∫ θ : sphere (0 : E) 1, (1 / 2 : ℝ) * funkTransform (schwartzRadialProfile Ψ) θ
        ∂μ₀ : ℝ) : ℂ) := by
    simp_rw [hray_eq]; exact integral_complex_ofReal
  rw [hlhs, hrhs] at hid
  exact Complex.ofReal_injective hid.symm

/-- Koldobsky's spherical Parseval identity under Mathlib's unitary Fourier normalization
(Koldobsky, *Fourier Analysis in Convex Geometry*, Corollary 3.23): if $\mu_0$ is a finite
Borel measure on $S(E)$ representing $\mathcal{F}(E_{-1} w)$ in polar coordinates, then for
every even continuous function $u : S(E) \to \mathbb{R}$,
$\int_{S(E)} \frac{1}{2}\,(\mathcal{R} u)(\theta)\,d\mu_0(\theta) =
\int_{S(E)} u(v)\,w(v)\,d\sigma(v)$. -/
theorem spherical_parseval_fourier (hdim : 2 ≤ Module.finrank ℝ E)
    {w : sphere (0 : E) 1 → ℝ} (hw : Integrable w (volume : Measure E).toSphere)
    {μ₀ : Measure (sphere (0 : E) 1)} [IsFiniteMeasure μ₀]
    (hμ₀ : ∀ φ : 𝓢(E, ℂ),
      𝓕 (homogeneousTemperedDistribution (-1)
        (neg_one_mem_Ioo_neg_finrank hdim) w hw) φ =
        ∫ θ : sphere (0 : E) 1, (∫ r in Ioi (0 : ℝ), φ (r • θ.1)) ∂μ₀)
    {u : sphere (0 : E) 1 → ℝ} (hu : Continuous u) (heven : ∀ v, u (-v) = u v) :
    ∫ θ : sphere (0 : E) 1, (1 / 2 : ℝ) * funkTransform u θ ∂μ₀ =
      ∫ v : sphere (0 : E) 1, u v * w v ∂(volume : Measure E).toSphere := by
  set n := Module.finrank ℝ E
  have : CompactSpace (sphere (0 : E) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_sphere (0 : E) 1)
  let β₀ : ContDiffBump (2 : ℝ) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  have hβ_int : Integrable (fun r : ℝ ↦ r ^ (n - 2) * β₀ r) volume :=
    ((continuous_pow (n - 2)).mul β₀.continuous).integrable_of_hasCompactSupport
      β₀.hasCompactSupport.mul_left
  set Z : ℝ := ∫ r in Ioi (0 : ℝ), r ^ (n - 2) * β₀ r
  have hZ_pos : 0 < Z := by
    have hsub : Set.Ioo (3 / 2 : ℝ) (5 / 2) ⊆ Ioi (0 : ℝ) := fun r hr ↦ by
      rw [Set.mem_Ioo] at hr; exact mem_Ioi.mpr (by linarith [hr.1])
    have hle1 : ∫ r in Set.Ioo (3 / 2 : ℝ) (5 / 2), r ^ (n - 2) * β₀ r ≤ Z :=
      setIntegral_mono_set hβ_int.integrableOn
        (ae_restrict_of_forall_mem measurableSet_Ioi fun r hr ↦
          mul_nonneg (pow_nonneg hr.out.le _) β₀.nonneg)
        (Eventually.of_forall hsub)
    have hle2 : ∫ _ in Set.Ioo (3 / 2 : ℝ) (5 / 2), (1 : ℝ) ≤
        ∫ r in Set.Ioo (3 / 2 : ℝ) (5 / 2), r ^ (n - 2) * β₀ r := by
      refine setIntegral_mono_on (integrableOn_const (C := (1 : ℝ)) (hs := by simp))
        hβ_int.integrableOn measurableSet_Ioo fun r hr ↦ ?_
      rw [Set.mem_Ioo] at hr
      have hmem : r ∈ closedBall (2 : ℝ) (1 / 2) := by
        rw [Metric.mem_closedBall, Real.dist_eq, abs_le]
        exact ⟨by linarith [hr.1], by linarith [hr.2]⟩
      rw [β₀.one_of_mem_closedBall hmem, mul_one]
      exact one_le_pow₀ (by linarith [hr.1])
    have hint1 : ∫ _ in Set.Ioo (3 / 2 : ℝ) (5 / 2), (1 : ℝ) = 1 := by
      rw [setIntegral_const, smul_eq_mul, mul_one, Real.volume_real_Ioo, max_eq_left (by norm_num)]
      norm_num
    linarith
  let H : E → ℝ := fun x ↦ Z⁻¹ * β₀ ‖x‖ * sphereHomogeneousExt 0 u x
  have hH_even : ∀ x : E, H (-x) = H x := fun x ↦ by
    dsimp only [H]; rw [norm_neg, sphereHomogeneousExt_neg 0 heven]
  have hH_le_one : ∀ x : E, ‖x‖ ≤ 1 → H x = 0 := fun x hx ↦ by
    have h0 : β₀ ‖x‖ = 0 := β₀.zero_of_le_dist (by
      change (1 : ℝ) ≤ dist ‖x‖ 2; rw [Real.dist_eq]; exact le_abs.mpr (Or.inr (by linarith)))
    simp [H, h0]
  have hH_ge_three : ∀ x : E, 3 ≤ ‖x‖ → H x = 0 := fun x hx ↦ by
    have h0 : β₀ ‖x‖ = 0 := β₀.zero_of_le_dist (by
      change (1 : ℝ) ≤ dist ‖x‖ 2; rw [Real.dist_eq]; exact le_abs.mpr (Or.inl (by linarith)))
    simp [H, h0]
  have hH_cont : Continuous H := by
    rw [continuous_iff_continuousAt]
    intro x
    by_cases hx0 : x = 0
    · subst hx0
      refine ContinuousAt.congr (continuousAt_const (y := (0 : ℝ))) ?_
      filter_upwards [ball_mem_nhds (0 : E) zero_lt_one] with y hy
      exact (hH_le_one y (mem_ball_zero_iff.mp hy).le).symm
    · have hcompl_open : IsOpen ({(0 : E)}ᶜ : Set E) := isOpen_compl_singleton
      have hcont_sub : Continuous (({(0 : E)}ᶜ : Set E).domRestrict H) := by
        have heq_sub : (({(0 : E)}ᶜ : Set E).domRestrict H) =
            fun z ↦ Z⁻¹ * β₀ ‖z.1‖ * u (homeomorphUnitSphereProd E z).1 := by
          ext z; dsimp only [Set.domRestrict, H]
          congr 1
          conv_lhs => rw [← TauCeti.homeomorphUnitSphereProd_snd_smul_fst z]
          rw [sphereHomogeneousExt_smul_pos 0 u (homeomorphUnitSphereProd E z).2.2.out,
            sphereHomogeneousExt_coe_sphere, Real.rpow_zero, one_mul]
        rw [heq_sub]
        exact (continuous_const.mul (β₀.continuous.comp (continuous_norm.comp
          continuous_subtype_val))).mul
          (hu.comp (continuous_fst.comp (homeomorphUnitSphereProd E).continuous))
      exact (continuousOn_iff_continuous_domRestrict.mpr hcont_sub).continuousAt
        (hcompl_open.mem_nhds hx0)
  have hH_supp : tsupport H ⊆ closedBall (0 : E) 3 :=
    closure_minimal (fun x hx ↦ mem_closedBall_zero_iff.mpr
      (le_of_not_gt fun hgt ↦ hx (hH_ge_three x hgt.le))) isClosed_closedBall
  let H_cc : C_c(E, ℝ) :=
    ⟨⟨H, hH_cont⟩, IsCompact.of_isClosed_subset (isCompact_closedBall 0 3)
      (isClosed_tsupport H) hH_supp⟩
  let Ψ : ℕ → 𝓢(E, ℝ) := mollifyCc H_cc
  have hΨ_even : ∀ (k : ℕ) (x : E), Ψ k (-x) = Ψ k x := fun k x ↦ by
    let ρ := ContDiffBump.shrinking (c := (0 : E)) zero_lt_one k
    rw [mollifyCc_apply, mollifyCc_apply, MeasureTheory.convolution_def,
      MeasureTheory.convolution_def]
    have hemb : MeasurableEmbedding (Neg.neg : E → E) := (Homeomorph.neg E).measurableEmbedding
    calc ∫ t : E, lsmul ℝ ℝ (ρ.normed volume t) (H (-x - t))
      _ = ∫ t : E, lsmul ℝ ℝ (ρ.normed volume t) (H (-x - t)) ∂Measure.map Neg.neg volume := by
        rw [Measure.map_neg_eq_self volume]
      _ = ∫ t : E, lsmul ℝ ℝ (ρ.normed volume (-t)) (H (-x - -t)) := hemb.integral_map _
      _ = ∫ t : E, lsmul ℝ ℝ (ρ.normed volume t) (H (x - t)) := by
        refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
        dsimp only; rw [ρ.normed_neg, show -x - -t = -(x - t) by abel, hH_even]
  have hΨ_supp : ∀ k : ℕ, tsupport (Ψ k : E → ℝ) ⊆ closedBall (0 : E) 4 := fun k x hx ↦ by
    obtain ⟨a, ha, b, hb, rfl⟩ := Set.mem_add.mp (tsupport_mollifyCc_subset H_cc k hx)
    rw [mem_closedBall_zero_iff]
    exact (norm_add_le a b).trans
      (by linarith [mem_closedBall_zero_iff.mp ha, mem_closedBall_zero_iff.mp (hH_supp hb)])
  have hH_ray : ∀ v : sphere (0 : E) 1,
      ∫ r in Set.Ioc (0 : ℝ) 4, r ^ (n - 2) * H (r • v.1) = u v := fun v ↦ by
    have hIoi_eq : ∫ r in Ioi (0 : ℝ), r ^ (n - 2) * H (r • v.1) =
        ∫ r in Set.Ioc (0 : ℝ) 4, r ^ (n - 2) * H (r • v.1) :=
      setIntegral_eq_of_subset_of_ae_sdiff_eq_zero measurableSet_Ioi.nullMeasurableSet
        Set.Ioc_subset_Ioi_self (ae_of_all _ fun r hr ↦ by
          have hr0 : 0 < r := hr.1
          have hr4 : 4 < r := not_le.mp fun hle ↦ hr.2 (Set.mem_Ioc.mpr ⟨hr0, hle⟩)
          have hnorm_rv : 3 ≤ ‖r • v.1‖ := by
            rw [norm_smul, norm_eq_of_mem_sphere, mul_one, Real.norm_of_nonneg hr0.le]; linarith
          simp [hH_ge_three _ hnorm_rv])
    rw [← hIoi_eq]
    have hcongr : ∀ r ∈ Ioi (0 : ℝ),
        r ^ (n - 2) * H (r • v.1) = Z⁻¹ * u v * (r ^ (n - 2) * β₀ r) := fun r hr ↦ by
      have hr_pos : 0 < r := hr
      dsimp only [H]
      rw [show ‖r • v.1‖ = r by
          rw [norm_smul, norm_eq_of_mem_sphere, mul_one, Real.norm_of_nonneg hr_pos.le],
        sphereHomogeneousExt_smul_pos 0 u hr_pos v.1, sphereHomogeneousExt_coe_sphere,
        Real.rpow_zero, one_mul]; ring
    rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_const_mul]
    change Z⁻¹ * u v * Z = u v; field_simp [hZ_pos.ne']
  have hΨ_ray_eq : ∀ (k : ℕ) (v : sphere (0 : E) 1),
      schwartzRadialProfile (Ψ k) v =
        ∫ r in Set.Ioc (0 : ℝ) 4, r ^ (n - 2) * Ψ k (r • v.1) := fun k v ↦
    setIntegral_eq_of_subset_of_ae_sdiff_eq_zero measurableSet_Ioi.nullMeasurableSet
      Set.Ioc_subset_Ioi_self (ae_of_all _ fun r hr ↦ by
        have hr0 : 0 < r := hr.1
        have hr4 : 4 < r := not_le.mp fun hle ↦ hr.2 (Set.mem_Ioc.mpr ⟨hr0, hle⟩)
        have hnot : r • v.1 ∉ tsupport (Ψ k : E → ℝ) := fun hm ↦ by
          have hb := mem_closedBall_zero_iff.mp (hΨ_supp k hm)
          rw [norm_smul, norm_eq_of_mem_sphere, mul_one, Real.norm_of_nonneg hr0.le] at hb
          linarith
        simp [image_eq_zero_of_notMem_tsupport hnot])
  let u_seq : ℕ → sphere (0 : E) 1 → ℝ := fun k ↦ schwartzRadialProfile (Ψ k)
  have hu_seq_cont : ∀ k : ℕ, Continuous (u_seq k) := fun k ↦ by
    rw [show u_seq k = fun v ↦ ∫ r in Set.Ioc (0 : ℝ) 4, r ^ (n - 2) * Ψ k (r • v.1) from
      funext (hΨ_ray_eq k)]
    set Ck := (4 : ℝ) ^ (n - 2) * SchwartzMap.seminorm ℝ 0 0 (Ψ k)
    refine continuous_of_dominated
      (fun v ↦ ((continuous_pow (n - 2)).mul ((Ψ k).continuous.comp
        (continuous_id.smul continuous_const))).aestronglyMeasurable.restrict)
      (fun v ↦ ae_restrict_of_forall_mem measurableSet_Ioc fun r hr ↦ ?_)
      (integrableOn_const (C := Ck) (hs := by simp))
      (ae_restrict_of_forall_mem measurableSet_Ioc fun r _ ↦
        continuous_const.mul ((Ψ k).continuous.comp (continuous_const.smul continuous_subtype_val)))
    rw [Set.mem_Ioc] at hr
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hr.1.le _)]
    exact mul_le_mul (pow_le_pow_left₀ hr.1.le hr.2 _)
      (by simpa [Real.norm_eq_abs] using SchwartzMap.norm_le_seminorm ℝ (Ψ k) (r • v.1))
      (abs_nonneg _) (by positivity)
  have hu_unif : TendstoUniformly u_seq u atTop := by
    rw [Metric.tendstoUniformly_iff]
    intro ε hε
    set K4 : ℝ := 4 * (4 : ℝ) ^ (n - 2) + 1
    have hK4 : 0 < K4 := by positivity
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
      ((Metric.tendstoUniformly_iff.mp (tendstoUniformly_mollifyCc H_cc)) (ε / K4) (div_pos hε hK4))
    refine Filter.eventually_atTop.mpr ⟨N, fun k hk v ↦ ?_⟩
    rw [Real.dist_eq, abs_sub_comm]
    have h1 : IntegrableOn (fun r : ℝ ↦ r ^ (n - 2) * Ψ k (r • v.1)) (Set.Ioc 0 4) volume :=
      ((continuous_pow (n - 2)).mul
        ((Ψ k).continuous.comp (continuous_id.smul continuous_const))).integrableOn_Ioc
    have h2 : IntegrableOn (fun r : ℝ ↦ r ^ (n - 2) * H (r • v.1)) (Set.Ioc 0 4) volume :=
      ((continuous_pow (n - 2)).mul
        (hH_cont.comp (continuous_id.smul continuous_const))).integrableOn_Ioc
    have hsub_eq : u_seq k v - u v =
        ∫ r in Set.Ioc (0 : ℝ) 4, r ^ (n - 2) * (Ψ k (r • v.1) - H (r • v.1)) := by
      dsimp only [u_seq]
      rw [hΨ_ray_eq k v, ← hH_ray v, ← integral_sub h1 h2]
      exact setIntegral_congr_fun measurableSet_Ioc fun r _ ↦ (mul_sub _ _ _).symm
    rw [hsub_eq, ← Real.norm_eq_abs]
    have hpt : ∀ r ∈ Set.Ioc (0 : ℝ) 4,
        ‖r ^ (n - 2) * (Ψ k (r • v.1) - H (r • v.1))‖ ≤ (4 : ℝ) ^ (n - 2) * (ε / K4) := by
      intro r hr; rw [Set.mem_Ioc] at hr
      have hd' : dist (mollifyCc H_cc k (r • v.1)) (H_cc (r • v.1)) < ε / K4 := by
        rw [dist_comm]; exact hN k hk (r • v.1)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hr.1.le _)]
      exact mul_le_mul (pow_le_pow_left₀ hr.1.le hr.2 _) (Real.dist_eq _ _ ▸ hd').le
        (abs_nonneg _) (by positivity)
    calc ‖∫ r in Set.Ioc (0 : ℝ) 4, r ^ (n - 2) * (Ψ k (r • v.1) - H (r • v.1))‖
      _ ≤ ((4 : ℝ) ^ (n - 2) * (ε / K4)) * volume.real (Set.Ioc (0 : ℝ) 4) :=
        norm_setIntegral_le_of_norm_le_const measure_Ioc_lt_top hpt
      _ = ε * ((4 * (4 : ℝ) ^ (n - 2)) / K4) := by
        rw [Real.volume_real_Ioc, max_eq_left (by norm_num)]; ring
      _ < ε * 1 := by gcongr; rw [div_lt_one hK4]; linarith
      _ = ε := mul_one ε
  have hident : ∀ k : ℕ,
      ∫ θ : sphere (0 : E) 1, (1 / 2 : ℝ) * funkTransform (u_seq k) θ ∂μ₀ =
        ∫ v : sphere (0 : E) 1, u_seq k v * w v ∂(volume : Measure E).toSphere :=
    fun k ↦ spherical_parseval_fourier_schwartzRadialProfile hdim hw hμ₀ (Ψ k) (hΨ_even k)
  have ht_lhs : Tendsto (fun k : ℕ ↦
      ∫ θ : sphere (0 : E) 1, (1 / 2 : ℝ) * funkTransform (u_seq k) θ ∂μ₀)
      atTop (𝓝 (∫ θ : sphere (0 : E) 1, (1 / 2 : ℝ) * funkTransform u θ ∂μ₀)) := by
    obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn
      (continuous_funkTransform_of_continuous (E := E)
        (continuous_const (y := (1 : ℝ)))).continuousOn
    set B₀ := max B 0 + 1
    have hB₀ : 0 < B₀ := by positivity
    rw [Metric.tendsto_atTop]
    intro ε hε
    set Cμ := μ₀.real univ + 1
    have hCμ : 0 < Cμ := by positivity
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
      ((Metric.tendstoUniformly_iff.mp hu_unif) (ε / (B₀ * Cμ)) (div_pos hε (by positivity)))
    refine ⟨N, fun k hk ↦ ?_⟩
    rw [Real.dist_eq]
    have hi_k : Integrable (fun θ : sphere (0 : E) 1 ↦
        (1 / 2 : ℝ) * funkTransform (u_seq k) θ) μ₀ :=
      (continuous_const.mul (continuous_funkTransform_of_continuous (hu_seq_cont k))
        ).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hi_u : Integrable (fun θ : sphere (0 : E) 1 ↦ (1 / 2 : ℝ) * funkTransform u θ) μ₀ :=
      (continuous_const.mul (continuous_funkTransform_of_continuous hu)
        ).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    rw [← integral_sub hi_k hi_u, ← Real.norm_eq_abs]
    have hpt_θ : ∀ θ : sphere (0 : E) 1,
        ‖(1 / 2 : ℝ) * funkTransform (u_seq k) θ - (1 / 2 : ℝ) * funkTransform u θ‖ ≤
          (ε / Cμ) := fun θ ↦ by
      rw [← mul_sub, ← funkTransform_sub (hu_seq_cont k) hu θ, funkTransform_def,
        Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / 2),
        ← Real.norm_eq_abs]
      have hpt_z : ∀ z ∈ (univ : Set (sphere (0 : (ℝ ∙ (θ : E))ᗮ) 1)),
          ‖(u_seq k - u) (orthoSphereIncl θ z)‖ ≤ ε / (B₀ * Cμ) := fun z _ ↦ by
        rw [Pi.sub_apply, Real.norm_eq_abs, abs_sub_comm]
        exact (Real.dist_eq _ _ ▸ hN k hk (orthoSphereIncl θ z)).le
      have hmeas_univ := norm_setIntegral_le_of_norm_le_const
        (measure_lt_top (volume : Measure (ℝ ∙ (θ : E))ᗮ).toSphere univ) hpt_z
      rw [setIntegral_univ] at hmeas_univ
      have hvol_le : (volume : Measure (ℝ ∙ (θ : E))ᗮ).toSphere.real univ ≤ B₀ := by
        have hb1 := hB θ (mem_univ θ)
        rw [Real.norm_eq_abs, funkTransform_const (1 : ℝ) θ, mul_one,
          abs_of_nonneg measureReal_nonneg] at hb1
        exact hb1.trans ((le_max_left B 0).trans (by linarith))
      calc (1 / 2 : ℝ) * ‖∫ z : sphere (0 : (ℝ ∙ (θ : E))ᗮ) 1,
              (u_seq k (orthoSphereIncl θ z) - u (orthoSphereIncl θ z))
                ∂(volume : Measure (ℝ ∙ (θ : E))ᗮ).toSphere‖
        _ ≤ (1 / 2 : ℝ) * ((ε / (B₀ * Cμ)) * B₀) :=
          mul_le_mul_of_nonneg_left
            (hmeas_univ.trans (mul_le_mul_of_nonneg_left hvol_le (by positivity))) (by positivity)
        _ = (1 / 2 : ℝ) * (ε / Cμ) := by field_simp [hB₀.ne']
        _ ≤ ε / Cμ := by linarith [div_pos hε hCμ]
    have hbd := norm_setIntegral_le_of_norm_le_const (measure_lt_top μ₀ univ)
      (fun θ _ ↦ hpt_θ θ)
    rw [setIntegral_univ] at hbd
    calc ‖∫ θ : sphere (0 : E) 1,
          ((1 / 2 : ℝ) * funkTransform (u_seq k) θ - (1 / 2 : ℝ) * funkTransform u θ) ∂μ₀‖
      _ ≤ ε * (μ₀.real univ / Cμ) := hbd.trans_eq (by ring)
      _ < ε * 1 := by
        gcongr; rw [div_lt_one hCμ]; linarith [measureReal_nonneg (μ := μ₀) (s := univ)]
      _ = ε := mul_one ε
  have ht_rhs : Tendsto (fun k : ℕ ↦
      ∫ v : sphere (0 : E) 1, u_seq k v * w v ∂(volume : Measure E).toSphere)
      atTop (𝓝 (∫ v : sphere (0 : E) 1, u v * w v ∂(volume : Measure E).toSphere)) := by
    set Cw := (∫ v : sphere (0 : E) 1, ‖w v‖ ∂(volume : Measure E).toSphere) + 1
    have hCw : 0 < Cw := by
      have h0 : 0 ≤ ∫ v : sphere (0 : E) 1, ‖w v‖ ∂(volume : Measure E).toSphere :=
        integral_nonneg fun _ ↦ norm_nonneg _
      linarith
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
      ((Metric.tendstoUniformly_iff.mp hu_unif) (ε / Cw) (div_pos hε hCw))
    refine ⟨N, fun k hk ↦ ?_⟩
    rw [Real.dist_eq]
    have hwk : Integrable (fun v : sphere (0 : E) 1 ↦ u_seq k v * w v)
        (volume : Measure E).toSphere := by
      obtain ⟨M_k, hMk⟩ := isCompact_univ.exists_bound_of_continuousOn (hu_seq_cont k).continuousOn
      exact (hw.norm.const_mul M_k).mono'
        ((hu_seq_cont k).aestronglyMeasurable.mul hw.aestronglyMeasurable)
        (ae_of_all _ fun v ↦ by
          rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hMk v (mem_univ v)) (norm_nonneg _))
    have hwu : Integrable (fun v : sphere (0 : E) 1 ↦ u v * w v)
        (volume : Measure E).toSphere := by
      obtain ⟨M_u, hMu⟩ := isCompact_univ.exists_bound_of_continuousOn hu.continuousOn
      exact (hw.norm.const_mul M_u).mono' (hu.aestronglyMeasurable.mul hw.aestronglyMeasurable)
        (ae_of_all _ fun v ↦ by
          rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hMu v (mem_univ v)) (norm_nonneg _))
    rw [← integral_sub hwk hwu, ← Real.norm_eq_abs]
    calc ‖∫ v : sphere (0 : E) 1, (u_seq k v * w v - u v * w v) ∂(volume : Measure E).toSphere‖
      _ ≤ ∫ v : sphere (0 : E) 1, ‖u_seq k v * w v - u v * w v‖ ∂(volume : Measure E).toSphere :=
        norm_integral_le_integral_norm _
      _ ≤ ∫ v : sphere (0 : E) 1, (ε / Cw) * ‖w v‖ ∂(volume : Measure E).toSphere := by
        refine integral_mono (hwk.sub hwu).norm (hw.norm.const_mul (ε / Cw)) fun v ↦ ?_
        rw [← sub_mul, norm_mul, Real.norm_eq_abs, abs_sub_comm]
        exact mul_le_mul_of_nonneg_right (Real.dist_eq _ _ ▸ (hN k hk v).le) (norm_nonneg _)
      _ = ε * ((∫ v : sphere (0 : E) 1, ‖w v‖ ∂(volume : Measure E).toSphere) / Cw) := by
        rw [integral_const_mul]; ring
      _ < ε * 1 := by gcongr; rw [div_lt_one hCw]; linarith
      _ = ε := mul_one ε
  exact tendsto_nhds_unique (by simpa only [hident] using ht_lhs) ht_rhs

/-- Koldobsky's spherical Parseval identity under the angular Fourier transform
(Koldobsky, *Fourier Analysis in Convex Geometry*, Corollary 3.23): if $\gamma_0$ is a finite
Borel measure on $S(E)$ representing $\widehat{E_{-1} w}$ in polar coordinates, then for every
even continuous function $u : S(E) \to \mathbb{R}$,
$\int_{S(E)} \pi\,(\mathcal{R} u)(\theta)\,d\gamma_0(\theta) =
(2\pi)^{\dim_{\mathbb{R}} E} \int_{S(E)} u(v)\,w(v)\,d\sigma(v)$. -/
theorem spherical_parseval (hdim : 2 ≤ Module.finrank ℝ E)
    {w : sphere (0 : E) 1 → ℝ} (hw : Integrable w (volume : Measure E).toSphere)
    {γ₀ : Measure (sphere (0 : E) 1)} [IsFiniteMeasure γ₀]
    (hγ₀ : ∀ φ : 𝓢(E, ℂ),
      TemperedDistribution.angularFourier
        (homogeneousTemperedDistribution (-1)
          (neg_one_mem_Ioo_neg_finrank hdim) w hw) φ =
        ∫ θ : sphere (0 : E) 1, (∫ r in Ioi (0 : ℝ), φ (r • θ.1)) ∂γ₀)
    {u : sphere (0 : E) 1 → ℝ} (hu : Continuous u) (heven : ∀ v, u (-v) = u v) :
    ∫ θ : sphere (0 : E) 1, Real.pi * funkTransform u θ ∂γ₀ =
      (2 * Real.pi) ^ Module.finrank ℝ E *
        ∫ v : sphere (0 : E) 1, u v * w v ∂(volume : Measure E).toSphere := by
  set n := Module.finrank ℝ E
  have h2pi : 0 < 2 * Real.pi := by positivity
  set c : ℝ := (2 * Real.pi) ^ (n - 1)
  have hc_pos : 0 < c := by positivity
  set μ₀ : Measure (sphere (0 : E) 1) := ENNReal.ofReal c⁻¹ • γ₀
  have : IsFiniteMeasure μ₀ :=
    ⟨by rw [smul_apply, smul_eq_mul]
        exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top γ₀ univ)⟩
  have hn1 : n - 1 + 1 = n := by omega
  have hμ₀ : ∀ φ : 𝓢(E, ℂ),
      𝓕 (homogeneousTemperedDistribution (-1) (neg_one_mem_Ioo_neg_finrank hdim) w hw) φ =
        ∫ θ : sphere (0 : E) 1, (∫ r in Ioi (0 : ℝ), φ (r • θ.1)) ∂μ₀ := fun φ ↦ by
    set T := homogeneousTemperedDistribution (-1) (neg_one_mem_Ioo_neg_finrank hdim) w hw
    let ψ : 𝓢(E, ℂ) := compCLMOfContinuousLinearEquiv ℂ
      (ContinuousLinearEquiv.smulLeft (Units.mk0 (2 * Real.pi)⁻¹ (inv_ne_zero h2pi.ne'))) φ
    have hcomp_id : compCLMOfContinuousLinearEquiv ℂ
        (ContinuousLinearEquiv.smulLeft (Units.mk0 (2 * Real.pi) h2pi.ne')) ψ = φ := by
      ext x; change φ ((2 * Real.pi)⁻¹ • ((2 * Real.pi) • x)) = φ x; rw [inv_smul_smul₀ h2pi.ne']
    have hang := hγ₀ ψ
    rw [TemperedDistribution.angularFourier_apply,
      TemperedDistribution.angularFourierSchwartz_eq_smul_fourier_comp, hcomp_id,
      map_smul, ← TemperedDistribution.fourier_apply] at hang
    have hray_dil : ∀ θ : sphere (0 : E) 1,
        ∫ r in Ioi (0 : ℝ), ψ (r • θ.1) =
          ((2 * Real.pi : ℝ) : ℂ) * ∫ s in Ioi (0 : ℝ), φ (s • θ.1) := fun θ ↦ by
      have hcongr : (fun r : ℝ ↦ ψ (r • θ.1)) = fun r ↦ φ (((2 * Real.pi)⁻¹ * r) • θ.1) := by
        ext r; change φ ((2 * Real.pi)⁻¹ • (r • θ.1)) = _; rw [smul_smul]
      rw [hcongr, setIntegral_Ioi_smul_ray (inv_pos.mpr h2pi) φ θ.1, inv_inv]
    simp_rw [hray_dil] at hang
    rw [integral_const_mul] at hang
    rw [integral_smul_measure, ENNReal.toReal_ofReal (inv_nonneg.mpr hc_pos.le), Complex.real_smul]
    apply mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (by positivity : (2 * Real.pi) ^ n ≠ 0))
    have hmul : (((2 * Real.pi) ^ n : ℝ) : ℂ) * ((c⁻¹ : ℝ) : ℂ) = ((2 * Real.pi : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul]; congr 1
      calc (2 * Real.pi) ^ n * c⁻¹
        _ = (2 * Real.pi) * (c * c⁻¹) := by rw [← hn1, pow_succ]; ring
        _ = 2 * Real.pi := by rw [mul_inv_cancel₀ hc_pos.ne', mul_one]
    calc (((2 * Real.pi) ^ n : ℝ) : ℂ) * (𝓕 T φ)
      _ = ((2 * Real.pi : ℝ) : ℂ) *
          ∫ θ : sphere (0 : E) 1, (∫ s in Ioi (0 : ℝ), φ (s • θ.1)) ∂γ₀ := hang
      _ = (((2 * Real.pi) ^ n : ℝ) : ℂ) *
          (((c⁻¹ : ℝ) : ℂ) * ∫ θ : sphere (0 : E) 1, (∫ s in Ioi (0 : ℝ), φ (s • θ.1)) ∂γ₀) := by
        rw [← mul_assoc, hmul]
  have hparseval := spherical_parseval_fourier hdim hw hμ₀ hu heven
  rw [integral_smul_measure, ENNReal.toReal_ofReal (inv_nonneg.mpr hc_pos.le), smul_eq_mul,
    integral_const_mul] at hparseval
  have hpi_eq : ∫ θ : sphere (0 : E) 1, Real.pi * funkTransform u θ ∂γ₀ =
      (2 * Real.pi) * ((1 / 2 : ℝ) * ∫ θ : sphere (0 : E) 1, funkTransform u θ ∂γ₀) := by
    rw [← integral_const_mul, ← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun _ ↦ by ring)
  calc ∫ θ : sphere (0 : E) 1, Real.pi * funkTransform u θ ∂γ₀
    _ = (2 * Real.pi) * c *
        (c⁻¹ * ((1 / 2 : ℝ) * ∫ θ : sphere (0 : E) 1, funkTransform u θ ∂γ₀)) := by
      rw [hpi_eq]; field_simp [hc_pos.ne']
    _ = (2 * Real.pi) * c * ∫ v : sphere (0 : E) 1, u v * w v ∂(volume : Measure E).toSphere := by
      rw [hparseval]
    _ = (2 * Real.pi) ^ n * ∫ v : sphere (0 : E) 1, u v * w v ∂(volume : Measure E).toSphere := by
      congr 1; rw [← hn1, pow_succ, mul_comm]

end SphericalParseval

section Benchmarks

private lemma fourier_const_one_degree_neg_one_fin_three :
    𝓕 (homogeneousTemperedDistribution (-1)
      (neg_one_mem_Ioo_neg_finrank
        (by rw [finrank_euclideanSpace, Fintype.card_fin]; norm_num :
          2 ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin 3))))
      (fun _ : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦ (1 : ℝ))
      (integrable_toSphere_of_continuous continuous_const)) =
      ((Real.pi⁻¹ : ℝ) : ℂ) •
        homogeneousTemperedDistribution
          (1 - (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) : ℝ))
          (one_sub_finrank_mem_Ioo
            (by rw [finrank_euclideanSpace, Fintype.card_fin]; norm_num :
              2 ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin 3))))
          (fun _ : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦ (1 : ℝ))
          (integrable_toSphere_of_continuous continuous_const) := by
  have hdim3 : 2 ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) := by
    rw [finrank_euclideanSpace, Fintype.card_fin]; norm_num
  let u₁ : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → ℝ := fun _ ↦ 1
  have hrf := fourier_sphereHomogeneousExt_one_sub_finrank hdim3
    (u := u₁) continuous_const (fun _ ↦ rfl)
  set T₂ := homogeneousTemperedDistribution
    (1 - (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) : ℝ))
    (one_sub_finrank_mem_Ioo hdim3) u₁ (integrable_toSphere_of_continuous continuous_const)
  set T₁ := homogeneousTemperedDistribution (-1)
    (neg_one_mem_Ioo_neg_finrank hdim3) u₁ (integrable_toSphere_of_continuous continuous_const)
  have hfunk_eq : ((1 / 2 : ℝ) : ℂ) • homogeneousTemperedDistribution (-1)
      (neg_one_mem_Ioo_neg_finrank hdim3) (funkTransform u₁)
      (integrable_toSphere_of_continuous (continuous_funkTransform_of_continuous
        continuous_const)) = (Real.pi : ℂ) • T₁ := by
    ext φ
    rw [smul_apply, smul_apply, homogeneousTemperedDistribution_apply,
      homogeneousTemperedDistribution_apply]
    have hf3 : funkTransform u₁ = fun _ ↦ 2 * Real.pi := funext funkTransform_const_one_fin_three
    have hcongr : (fun x : EuclideanSpace ℝ (Fin 3) ↦
        φ x * (sphereHomogeneousExt (-1) (funkTransform u₁) x : ℂ)) =
        fun x ↦ ((2 * Real.pi : ℝ) : ℂ) * (φ x * (sphereHomogeneousExt (-1) u₁ x : ℂ)) := by
      ext x
      by_cases hx : x = 0
      · simp [hx]
      · rw [sphereHomogeneousExt_of_ne_zero _ _ hx, sphereHomogeneousExt_of_ne_zero _ _ hx, hf3]
        dsimp only [u₁]; push_cast; ring
    rw [hcongr, integral_const_mul]
    change ((1 / 2 : ℝ) : ℂ) * (((2 * Real.pi : ℝ) : ℂ) * _) = (Real.pi : ℂ) * _
    rw [← mul_assoc, ← Complex.ofReal_mul]; congr 2; ring
  rw [hfunk_eq] at hrf
  have hFF_T₂ : ∀ φ : 𝓢(EuclideanSpace ℝ (Fin 3), ℂ), T₂ (𝓕 (𝓕 φ)) = T₂ φ := fun φ ↦ by
    rw [homogeneousTemperedDistribution_apply, homogeneousTemperedDistribution_apply]
    have hFF_φ : ∀ x : EuclideanSpace ℝ (Fin 3), 𝓕 (𝓕 φ) x = φ (-x) := fun x ↦ by
      have h1 := SchwartzMap.fourierInv_apply_eq_fourier_neg (𝓕 φ) (-x)
      rw [neg_neg, FourierTransform.fourierInv_fourier_eq] at h1; exact h1.symm
    simp_rw [hFF_φ]
    have hemb : MeasurableEmbedding (Neg.neg : EuclideanSpace ℝ (Fin 3) → _) :=
      (Homeomorph.neg (EuclideanSpace ℝ (Fin 3))).measurableEmbedding
    calc ∫ x, φ (-x) *
          (sphereHomogeneousExt (1 - (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) : ℝ)) u₁ x : ℂ)
      _ = ∫ x, φ (-x) *
          (sphereHomogeneousExt (1 - (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) : ℝ)) u₁ x : ℂ)
          ∂Measure.map Neg.neg volume := by rw [Measure.map_neg_eq_self volume]
      _ = ∫ x, φ (- -x) *
          (sphereHomogeneousExt (1 - (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) : ℝ)) u₁ (-x) :
            ℂ) := hemb.integral_map _
      _ = ∫ x, φ x *
          (sphereHomogeneousExt (1 - (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) : ℝ)) u₁ x :
            ℂ) := by
        refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
        dsimp only; rw [neg_neg, sphereHomogeneousExt_neg _ (fun _ ↦ rfl)]
  ext φ
  rw [TemperedDistribution.fourier_apply, smul_apply, smul_eq_mul]
  have happ := congrArg (fun S : 𝓢'(EuclideanSpace ℝ (Fin 3), ℂ) ↦ S (𝓕 φ)) hrf
  rw [TemperedDistribution.fourier_apply, smul_apply, smul_eq_mul, hFF_T₂ φ] at happ
  calc T₁ (𝓕 φ)
    _ = ((Real.pi⁻¹ : ℝ) : ℂ) * ((Real.pi : ℂ) * T₁ (𝓕 φ)) := by
      rw [← mul_assoc, ← Complex.ofReal_mul, inv_mul_cancel₀ Real.pi_ne_zero,
        Complex.ofReal_one, one_mul]
    _ = ((Real.pi⁻¹ : ℝ) : ℂ) * T₂ φ := by rw [← happ]

/-- Positive-definiteness benchmark in $\mathbb{R}^3$: the homogeneous extension $E_{-1}(1) =
\|x\|^{-1}$ of the constant function $1$ on $S^2$ defines a positive-definite tempered
distribution on $\mathbb{R}^3$. -/
theorem isPositiveDefinite_const_one_degree_neg_one_fin_three :
    (homogeneousTemperedDistribution (-1)
      (neg_one_mem_Ioo_neg_finrank
        (by rw [finrank_euclideanSpace, Fintype.card_fin]; norm_num :
          2 ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin 3))))
      (fun _ : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦ (1 : ℝ))
      (integrable_toSphere_of_continuous continuous_const)).IsPositiveDefinite := by
  rw [TemperedDistribution.isPositiveDefinite_iff, fourier_const_one_degree_neg_one_fin_three]
  exact (isPositive_homogeneousTemperedDistribution _ _ fun _ ↦ zero_le_one).smul_of_nonneg
    (inv_nonneg.mpr Real.pi_pos.le)

/-- Negative-definiteness counterexample in $\mathbb{R}^3$: the homogeneous extension
$E_{-1}(-1) = -\|x\|^{-1}$ of the constant function $-1$ on $S^2$ is not positive-definite. -/
theorem not_isPositiveDefinite_const_neg_one_degree_neg_one_fin_three :
    ¬ (homogeneousTemperedDistribution (-1)
      (neg_one_mem_Ioo_neg_finrank
        (by rw [finrank_euclideanSpace, Fintype.card_fin]; norm_num :
          2 ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin 3))))
      (fun _ : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦ (-1 : ℝ))
      (integrable_toSphere_of_continuous continuous_const)).IsPositiveDefinite := by
  have hdim3 : 2 ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) := by
    rw [finrank_euclideanSpace, Fintype.card_fin]; norm_num
  set T_neg := homogeneousTemperedDistribution (-1) (neg_one_mem_Ioo_neg_finrank hdim3)
    (fun _ : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦ (-1 : ℝ))
    (integrable_toSphere_of_continuous continuous_const)
  set T₁ := homogeneousTemperedDistribution (-1) (neg_one_mem_Ioo_neg_finrank hdim3)
    (fun _ : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦ (1 : ℝ))
    (integrable_toSphere_of_continuous continuous_const)
  set T₂ := homogeneousTemperedDistribution
    (1 - (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) : ℝ))
    (one_sub_finrank_mem_Ioo hdim3)
    (fun _ : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦ (1 : ℝ))
    (integrable_toSphere_of_continuous continuous_const)
  intro hpd
  let χ : ContDiffBump (0 : EuclideanSpace ℝ (Fin 3)) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  let χ_S : 𝓢(EuclideanSpace ℝ (Fin 3), ℝ) := χ.hasCompactSupport.toSchwartzMap χ.contDiff
  have hre_nonneg := (TemperedDistribution.isPositiveDefinite_iff.mp hpd).re_nonneg fun x ↦ by
    rw [show χ_S x = χ x from HasCompactSupport.toSchwartzMap_toFun _ _ _]; exact χ.nonneg
  have hneg_eq : T_neg = -T₁ := by
    ext φ
    rw [neg_apply, homogeneousTemperedDistribution_apply, homogeneousTemperedDistribution_apply,
      ← integral_neg]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only
    by_cases hx : x = 0
    · simp [hx]
    · rw [sphereHomogeneousExt_of_ne_zero _ _ hx, sphereHomogeneousExt_of_ne_zero _ _ hx]
      push_cast; ring
  have hF_neg : 𝓕 T_neg (χ_S.postcompCLM Complex.ofRealCLM) =
      -(𝓕 T₁ (χ_S.postcompCLM Complex.ofRealCLM)) := by
    rw [hneg_eq, TemperedDistribution.fourier_apply, neg_apply, TemperedDistribution.fourier_apply]
  rw [hF_neg, fourier_const_one_degree_neg_one_fin_three, smul_apply, smul_eq_mul, Complex.neg_re,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at hre_nonneg
  have hT₂_pos : 0 < (T₂ (χ_S.postcompCLM Complex.ofRealCLM)).re := by
    let p : ℝ := 1 - (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) : ℝ)
    let f_real : EuclideanSpace ℝ (Fin 3) → ℝ := fun x ↦
      χ x * sphereHomogeneousExt p (fun _ ↦ 1) x
    have hf_int_c := integrable_schwartz_mul_sphereHomogeneousExt
      (one_sub_finrank_mem_Ioo hdim3)
      (u := fun _ ↦ (1 : ℝ))
      (integrable_toSphere_of_continuous (E := EuclideanSpace ℝ (Fin 3)) continuous_const)
      (χ_S.postcompCLM Complex.ofRealCLM)
    have hf_eq : (fun x ↦ (χ_S.postcompCLM Complex.ofRealCLM) x *
        (sphereHomogeneousExt p (fun _ ↦ 1) x : ℂ)) = fun x ↦ (f_real x : ℂ) := by
      ext x; simp [f_real, χ_S, HasCompactSupport.toSchwartzMap_toFun]
    have hf_int : Integrable f_real volume := by
      simpa using (hf_eq ▸ hf_int_c : Integrable (fun x ↦ (f_real x : ℂ)) volume).re
    rw [homogeneousTemperedDistribution_apply, hf_eq, integral_complex_ofReal, Complex.ofReal_re]
    let U : Set (EuclideanSpace ℝ (Fin 3)) := ball 0 (1 / 2) \ closedBall 0 (1 / 4)
    have hU_open : IsOpen U := isOpen_ball.sdiff isClosed_closedBall
    have : Nontrivial (EuclideanSpace ℝ (Fin 3)) :=
      Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
    have hU_ne : U.Nonempty := by
      obtain ⟨v₀, hv₀⟩ :=
        exists_norm_eq (EuclideanSpace ℝ (Fin 3)) (by norm_num : (0 : ℝ) ≤ 3 / 8)
      exact ⟨v₀, mem_ball_zero_iff.mpr (by linarith),
        fun hm ↦ by linarith [mem_closedBall_zero_iff.mp hm]⟩
    have hU_fin : volume U < ⊤ := (measure_mono sdiff_subset).trans_lt measure_ball_lt_top
    have hU_pos : 0 < volume.real U :=
      ENNReal.toReal_pos (hU_open.measure_pos volume hU_ne).ne' hU_fin.ne
    have hle1 : ∫ _ in U, (1 : ℝ) ≤ ∫ x in U, f_real x := by
      refine setIntegral_mono_on (integrableOn_const (C := (1 : ℝ)) (hs := hU_fin.ne))
        hf_int.integrableOn hU_open.measurableSet fun x hx ↦ ?_
      have hx_lt : ‖x‖ < 1 / 2 := mem_ball_zero_iff.mp hx.1
      have hx_gt : 1 / 4 < ‖x‖ := not_le.mp (mem_closedBall_zero_iff.not.mp hx.2)
      have hx_ne : x ≠ 0 := norm_pos_iff.mp (by linarith)
      dsimp only [f_real]
      rw [χ.one_of_mem_closedBall (mem_closedBall_zero_iff.mpr hx_lt.le), one_mul,
        sphereHomogeneousExt_of_ne_zero _ _ hx_ne, mul_one]
      have hp_eq : p = -2 := by
        dsimp only [p]; rw [finrank_euclideanSpace, Fintype.card_fin]; norm_num
      rw [hp_eq, Real.rpow_neg (by positivity)]
      exact (one_le_inv₀ (Real.rpow_pos_of_pos (by linarith) 2)).mpr
        (by rw [Real.rpow_two]; nlinarith)
    have hle2 : ∫ x in U, f_real x ≤ ∫ x, f_real x := by
      refine setIntegral_le_integral hf_int (ae_of_all _ fun x ↦ ?_)
      dsimp only [f_real]
      refine mul_nonneg χ.nonneg ?_
      by_cases hx : x = 0
      · simp [hx]
      · rw [sphereHomogeneousExt_of_ne_zero _ _ hx, mul_one]
        exact Real.rpow_nonneg (norm_nonneg x) _
    rw [setIntegral_const, smul_eq_mul, mul_one] at hle1
    linarith
  linarith [mul_pos (inv_pos.mpr Real.pi_pos) hT₂_pos]

end Benchmarks

end Convex
