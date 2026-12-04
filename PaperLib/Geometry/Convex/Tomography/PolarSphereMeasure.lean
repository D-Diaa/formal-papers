module

public import PaperLib.Geometry.Convex.Tomography.HomogeneousFourier

import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Distribution.SchwartzSpace.CompactSupport
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import Mathlib.MeasureTheory.Measure.Prod
import TauCeti.Analysis.Calculus.BumpFunction.Convolution
import TauCeti.Analysis.Distribution.SchwartzSpace.Fourier
import TauCeti.MeasureTheory.Constructions.HaarToSphere

/-!
# General-Degree Polar Sphere Measures

Weighted ray integrability for Schwartz functions and polar sphere measure representations for
positive-definite homogeneous tempered distributions of general degree
$q \in (-\dim_{\mathbb{R}} E, 0)$ (Koldobsky, *Fourier Analysis in Convex Geometry*, Lemma 2.24),
proved under standard Lean axioms.

## Main declarations

* `Convex.integrableOn_Ioi_rpow_mul_ray_schwartz`: weighted ray integrability of
  $r \mapsto r^\alpha \varphi(r \theta)$ on $(0, \infty)$ for $\alpha > -1$.
* `Convex.exists_sphereMeasure_of_isPositiveDefinite`: polar sphere measure representation of
  $\mathcal{F}(E_q w)$ with radial density $r^{-q - 1}$ for $q \in (-n, 0)$.
* `Convex.exists_angularSphereMeasure_of_isPositiveDefinite`: polar sphere measure representation
  of the angular Fourier transform $\widehat{E_q w}$ with radial density $r^{-q - 1}$ for
  $q \in (-n, 0)$.
-/

public section

open MeasureTheory Metric Set Filter SchwartzMap ContinuousLinearMap FourierTransform
open scoped InnerProductSpace Topology ENNReal ContDiff CompactlySupported Convolution Pointwise

namespace Convex

section RayIntegrability

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private noncomputable def rayBound {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (α : ℝ) (φ : 𝓢(E, F)) (r : ℝ) : ℝ :=
  (Ioc (0 : ℝ) 1).indicator (fun s ↦ s ^ α * SchwartzMap.seminorm ℝ 0 0 φ) r +
    (Ioi (1 : ℝ)).indicator (fun s ↦
      s ^ (α - ((Nat.ceil α + 2 : ℕ) : ℝ)) * SchwartzMap.seminorm ℝ (Nat.ceil α + 2) 0 φ) r

private lemma rayBound_nonneg {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (α : ℝ) (φ : 𝓢(E, F)) (r : ℝ) : 0 ≤ rayBound α φ r := by
  refine add_nonneg (indicator_nonneg (fun _ hs ↦ ?_) r) (indicator_nonneg (fun _ hs ↦ ?_) r)
  · exact mul_nonneg (Real.rpow_nonneg hs.1.le _) (apply_nonneg _ _)
  · exact mul_nonneg (Real.rpow_nonneg (zero_le_one.trans hs.out.le) _) (apply_nonneg _ _)

private lemma integrableOn_rayBound {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {α : ℝ} (hα : -1 < α) (φ : 𝓢(E, F)) :
    IntegrableOn (rayBound α φ) (Ioi (0 : ℝ)) volume := by
  have h1 := IntegrableOn.integrable_indicator
    (((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
      (intervalIntegral.intervalIntegrable_rpow' hα)).mul_const
      (SchwartzMap.seminorm ℝ 0 0 φ)) measurableSet_Ioc
  have hk : α - ((Nat.ceil α + 2 : ℕ) : ℝ) < -1 := by
    have hceil : α ≤ (Nat.ceil α : ℝ) := by
      by_cases h0 : 0 ≤ α
      · exact Nat.le_ceil α
      · exact (not_le.mp h0).le.trans (Nat.cast_nonneg _)
    push_cast; linarith
  have h2 := IntegrableOn.integrable_indicator
    ((integrableOn_Ioi_rpow_of_lt hk zero_lt_one).mul_const
      (SchwartzMap.seminorm ℝ (Nat.ceil α + 2) 0 φ)) measurableSet_Ioi
  exact (h1.add h2).integrableOn

private lemma norm_smul_ray_le_rayBound {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (α : ℝ) (φ : 𝓢(E, F)) (θ : sphere (0 : E) 1) {r : ℝ} (hr : 0 < r) :
    ‖r ^ α • φ (r • θ.1)‖ ≤ rayBound α φ r := by
  rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg hr.le _)]
  rcases le_or_gt r 1 with hr1 | hr1
  · have hbd : rayBound α φ r = r ^ α * SchwartzMap.seminorm ℝ 0 0 φ := by
      dsimp only [rayBound]
      rw [indicator_of_mem (⟨hr, hr1⟩ : r ∈ Ioc 0 1),
        indicator_of_notMem (not_lt.mpr hr1 : r ∉ Ioi 1), add_zero]
    exact hbd ▸ mul_le_mul_of_nonneg_left (φ.norm_le_seminorm ℝ _) (Real.rpow_nonneg hr.le _)
  · set k : ℕ := Nat.ceil α + 2
    have hbd : rayBound α φ r = r ^ (α - (k : ℝ)) * SchwartzMap.seminorm ℝ k 0 φ := by
      dsimp only [rayBound]
      rw [indicator_of_notMem (fun h ↦ hr1.not_ge h.2 : r ∉ Ioc 0 1),
        indicator_of_mem (hr1 : r ∈ Ioi 1), zero_add]
    have hsem := φ.le_seminorm ℝ k 0 (r • θ.1)
    rw [norm_iteratedFDeriv_zero, norm_smul, norm_eq_of_mem_sphere, mul_one,
      Real.norm_eq_abs, abs_of_pos hr] at hsem
    have hpow : r ^ α = r ^ (α - (k : ℝ)) * r ^ k := by
      rw [← Real.rpow_natCast r k, ← Real.rpow_add hr, sub_add_cancel]
    rw [hbd, hpow, mul_assoc]
    exact mul_le_mul_of_nonneg_left hsem (Real.rpow_nonneg hr.le _)

/-- Weighted ray integrability for Schwartz functions: for $\alpha > -1$, any Schwartz function
$\varphi \in \mathcal{S}(E, F)$ with values in a real normed space $F$, and any unit vector
$\theta \in S(E)$, the function $r \mapsto r^\alpha \varphi(r \theta)$ is Lebesgue integrable on
$(0, \infty)$. -/
theorem integrableOn_Ioi_rpow_mul_ray_schwartz {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {α : ℝ} (hα : -1 < α) (φ : 𝓢(E, F)) (θ : sphere (0 : E) 1) :
    IntegrableOn (fun r : ℝ ↦ r ^ α • φ (r • θ.1)) (Ioi (0 : ℝ)) volume :=
  (integrableOn_rayBound hα φ).mono'
    (((ContinuousOn.rpow_const continuousOn_id fun _ hr ↦ Or.inl hr.out.ne').smul
      (φ.continuous.comp (continuous_id.smul continuous_const)).continuousOn).aestronglyMeasurable
      measurableSet_Ioi)
    (ae_restrict_of_forall_mem measurableSet_Ioi fun _ hr ↦ norm_smul_ray_le_rayBound α φ θ hr.out)

end RayIntegrability

section GeneralPolarSphereMeasure

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private lemma image_Ioi_mul_left {c : ℝ} (hc : 0 < c) :
    (fun r : ℝ ↦ c * r) '' Ioi (0 : ℝ) = Ioi (0 : ℝ) := by
  ext s; exact ⟨fun ⟨_, hr, h⟩ ↦ h ▸ mul_pos hc hr,
    fun hs ↦ ⟨c⁻¹ * s, mul_pos (inv_pos.mpr hc) hs, by field_simp [hc.ne']⟩⟩

private lemma integral_Ioi_mul_left {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {c : ℝ} (hc : 0 < c) (g : ℝ → G) :
    ∫ s in Ioi (0 : ℝ), g s = ∫ r in Ioi (0 : ℝ), c • g (c * r) := by
  conv_lhs => rw [← image_Ioi_mul_left hc]
  rw [integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
    (fun r _ ↦ by simpa using ((hasDerivAt_id r).const_mul c).hasDerivWithinAt)
    (fun _ _ _ _ h ↦ mul_left_cancel₀ hc.ne' h) g]; simp only [abs_of_pos hc]

private lemma lintegral_Ioi_mul_left {c : ℝ} (hc : 0 < c) (g : ℝ → ℝ≥0∞) :
    ∫⁻ s in Ioi (0 : ℝ), g s = ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal c * g (c * r) := by
  conv_lhs => rw [← image_Ioi_mul_left hc]
  rw [lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioi
    (fun r _ ↦ by simpa using ((hasDerivAt_id r).const_mul c).hasDerivWithinAt)
    (fun _ _ _ _ h ↦ mul_left_cancel₀ hc.ne' h) g]; simp only [abs_of_pos hc]

private lemma integral_Ioi_inv {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (g : ℝ → G) : ∫ s in Ioi (0 : ℝ), g s = ∫ t in Ioi (0 : ℝ), (t ^ 2)⁻¹ • g t⁻¹ := by
  have himg : (Inv.inv : ℝ → ℝ) '' Ioi (0 : ℝ) = Ioi (0 : ℝ) := by
    ext s; exact ⟨fun ⟨_, ht, h⟩ ↦ h ▸ inv_pos.mpr ht, fun hs ↦ ⟨s⁻¹, inv_pos.mpr hs, inv_inv s⟩⟩
  conv_lhs => rw [← himg]
  rw [integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
    (fun t ht ↦ (hasDerivAt_inv ht.out.ne').hasDerivWithinAt) (fun _ _ _ _ h ↦ inv_inj.mp h) g]
  exact setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by
    rw [abs_neg, abs_of_nonneg (inv_nonneg.mpr (sq_nonneg t))]

private lemma fourier_homogeneous_comp_smul_pos {q : ℝ}
    (hq : q ∈ Ioo (-(Module.finrank ℝ E : ℝ)) 0) {w : sphere (0 : E) 1 → ℝ}
    (hw : Integrable w (volume : Measure E).toSphere) {c : ℝ} (hc : 0 < c) (φ : 𝓢(E, ℂ)) :
    𝓕 (homogeneousTemperedDistribution q hq w hw) (compCLMOfContinuousLinearEquiv ℂ
      (ContinuousLinearEquiv.smulLeft (Units.mk0 c hc.ne')) φ) =
      ((c ^ q : ℝ) : ℂ) * 𝓕 (homogeneousTemperedDistribution q hq w hw) φ := by
  set n := Module.finrank ℝ E
  set T := homogeneousTemperedDistribution q hq w hw
  have hf_dil : 𝓕 (compCLMOfContinuousLinearEquiv ℂ
      (ContinuousLinearEquiv.smulLeft (Units.mk0 c hc.ne')) φ) =
      ((c ^ (-(n : ℝ)) : ℝ) : ℂ) • compCLMOfContinuousLinearEquiv ℂ
        (ContinuousLinearEquiv.smulLeft (Units.mk0 c⁻¹ (inv_ne_zero hc.ne'))) (𝓕 φ) := by
    ext ξ; rw [smul_apply, compCLMOfContinuousLinearEquiv_apply, Function.comp_apply,
      SchwartzMap.fourier_coe, Real.fourier_eq', SchwartzMap.fourier_coe, Real.fourier_eq']
    let G : E → ℂ := fun y ↦
      Complex.exp (((-2 * Real.pi * ⟪y, c⁻¹ • ξ⟫_ℝ : ℝ) : ℂ) * Complex.I) • φ y
    have hcongr : (fun x : E ↦ Complex.exp (((-2 * Real.pi * ⟪x, ξ⟫_ℝ : ℝ) : ℂ) * Complex.I) •
        (compCLMOfContinuousLinearEquiv ℂ
          (ContinuousLinearEquiv.smulLeft (Units.mk0 c hc.ne')) φ) x) = fun x ↦ G (c • x) := by
      ext x; dsimp only [G]
      rw [show ⟪c • x, c⁻¹ • ξ⟫_ℝ = ⟪x, ξ⟫_ℝ by
        rw [inner_smul_left, inner_smul_right, RCLike.conj_to_real, ← mul_assoc,
          mul_inv_cancel₀ hc.ne', one_mul]]; rfl
    rw [hcongr, Measure.integral_comp_smul_of_nonneg (volume : Measure E) G c (hR := hc.le),
      Complex.real_smul, ← Real.rpow_natCast c n, ← Real.rpow_neg hc.le]; rfl
  rw [TemperedDistribution.fourier_apply, hf_dil, map_smul,
    homogeneousTemperedDistribution_comp_smul_pos hq hw (inv_pos.mpr hc),
    ← TemperedDistribution.fourier_apply]
  change ((c ^ (-(n : ℝ)) : ℝ) : ℂ) * (((c⁻¹ ^ (-(n : ℝ) - q) : ℝ) : ℂ) * 𝓕 T φ) =
    ((c ^ q : ℝ) : ℂ) * 𝓕 T φ
  rw [← mul_assoc, ← Complex.ofReal_mul]
  congr 2; rw [Real.inv_rpow hc.le, ← Real.rpow_neg hc.le, ← Real.rpow_add hc]; congr 1; ring

private noncomputable def mollifyCc (f : C_c(E, ℝ)) (k : ℕ) : 𝓢(E, ℝ) :=
  let ρ := ContDiffBump.shrinking (c := (0 : E)) zero_lt_one k
  (ρ.hasCompactSupport_normed.convolution (lsmul ℝ ℝ) f.hasCompactSupport).toSchwartzMap
    (ρ.hasCompactSupport_normed.contDiff_convolution_left (lsmul ℝ ℝ)
      (ρ.contDiff_normed (μ := volume))
      (f.continuous.locallyIntegrable : LocallyIntegrable _ volume))

private lemma mollifyCc_apply (f : C_c(E, ℝ)) (k : ℕ) (x : E) : mollifyCc f k x =
    ((ContDiffBump.shrinking (c := (0 : E)) zero_lt_one k).normed volume ⋆[lsmul ℝ ℝ, volume]
      (f : E → ℝ)) x := by rw [mollifyCc, HasCompactSupport.toSchwartzMap_toFun]

private lemma exists_radius_tsupport_mollifyCc (f : C_c(E, ℝ)) :
    ∃ R : ℝ, 0 < R ∧ ∀ k : ℕ, tsupport (mollifyCc f k : E → ℝ) ⊆ closedBall (0 : E) R := by
  obtain ⟨r, hr⟩ := ((isCompact_closedBall (0 : E) 1).add f.hasCompactSupport
    ).isBounded.subset_closedBall (0 : E)
  refine ⟨max r 1, by positivity, fun k ↦ ?_⟩
  let ρ := ContDiffBump.shrinking (c := (0 : E)) zero_lt_one k
  have hcoe : (mollifyCc f k : E → ℝ) = ρ.normed volume ⋆[lsmul ℝ ℝ, volume] (f : E → ℝ) :=
    funext (mollifyCc_apply f k)
  refine (hcoe ▸ ρ.tsupport_normed_convolution_subset).trans ((add_subset_add_right
    (closedBall_subset_closedBall ?_)).trans (hr.trans (closedBall_subset_closedBall
      (le_max_left _ _))))
  rw [ContDiffBump.rOut_shrinking]
  exact div_le_one_of_le₀ (by linarith : (1 : ℝ) ≤ (k : ℝ) + 1) (by positivity)

private lemma tendstoUniformly_mollifyCc (f : C_c(E, ℝ)) :
    TendstoUniformly (fun k x ↦ mollifyCc f k x) (f : E → ℝ) atTop := by
  rw [show (fun k x ↦ mollifyCc f k x) = _ from funext fun k ↦ funext (mollifyCc_apply f k)]
  exact ContDiffBump.tendstoUniformly_normed_convolution
    (ContDiffBump.tendsto_rOut_shrinking zero_lt_one)
    (f.hasCompactSupport.uniformContinuous_of_continuous f.continuous)

omit [MeasurableSpace E] [BorelSpace E] in
private noncomputable def ballBump (R : ℝ) (hR : 0 < R) : 𝓢(E, ℝ) :=
  let χ : ContDiffBump (0 : E) := ⟨R, R + 1, hR, by linarith⟩
  χ.hasCompactSupport.toSchwartzMap χ.contDiff

omit [MeasurableSpace E] [BorelSpace E] in
private lemma exists_nat_abs_re_sub_lt {S : 𝓢'(E, ℂ)} (hpos : S.IsPositive) (f : C_c(E, ℝ))
    {R : ℝ} (hR : 0 < R) {G₁ G₂ : ℕ → 𝓢(E, ℝ)}
    (h₁ : ∀ k, tsupport (G₁ k : E → ℝ) ⊆ closedBall (0 : E) R)
    (h₂ : ∀ k, tsupport (G₂ k : E → ℝ) ⊆ closedBall (0 : E) R)
    (hu₁ : TendstoUniformly (fun k x ↦ G₁ k x) (f : E → ℝ) atTop)
    (hu₂ : TendstoUniformly (fun k x ↦ G₂ k x) (f : E → ℝ) atTop) {δ : ℝ} (hδ : 0 < δ) :
    ∃ N : ℕ, ∀ k ≥ N, ∀ m ≥ N,
      |(S ((G₁ k).postcompCLM Complex.ofRealCLM)).re -
        (S ((G₂ m).postcompCLM Complex.ofRealCLM)).re| < δ := by
  let χ : ContDiffBump (0 : E) := ⟨R, R + 1, hR, by linarith⟩
  set χ_S := ballBump (E := E) R hR
  set C := (S (χ_S.postcompCLM Complex.ofRealCLM)).re
  have hC0 : 0 ≤ C := hpos.re_nonneg fun x ↦ by
    dsimp only [χ_S, ballBump]; rw [HasCompactSupport.toSchwartzMap_toFun]; exact χ.nonneg
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp
    ((Metric.tendstoUniformly_iff.mp hu₁) (δ / (2 * (C + 1))) (div_pos hδ (by positivity)))
  obtain ⟨N₂, hN₂⟩ := Filter.eventually_atTop.mp
    ((Metric.tendstoUniformly_iff.mp hu₂) (δ / (2 * (C + 1))) (div_pos hδ (by positivity)))
  refine ⟨max N₁ N₂, fun k hk m hm ↦ ?_⟩
  set ε : ℝ := δ / (C + 1)
  have hdom : ∀ x : E, |(G₁ k - G₂ m) x| ≤ (ε • χ_S) x := fun x ↦ by
    rw [sub_apply, smul_apply, smul_eq_mul]
    dsimp only [χ_S, ballBump]; rw [HasCompactSupport.toSchwartzMap_toFun]
    by_cases hx : x ∈ closedBall (0 : E) R
    · rw [χ.one_of_mem_closedBall hx, mul_one]
      have h1 : |f x - G₁ k x| < δ / (2 * (C + 1)) :=
        Real.dist_eq _ _ ▸ hN₁ k (le_of_max_le_left hk) x
      have h2 : |f x - G₂ m x| < δ / (2 * (C + 1)) :=
        Real.dist_eq _ _ ▸ hN₂ m (le_of_max_le_right hm) x
      have hε : δ / (2 * (C + 1)) + δ / (2 * (C + 1)) = ε := by dsimp only [ε]; field_simp; ring
      exact ((abs_sub_le (G₁ k x) (f x) (G₂ m x)).trans
        (by rw [abs_sub_comm (G₁ k x) (f x)]; exact (add_lt_add h1 h2).le)).trans_eq hε
    · rw [image_eq_zero_of_notMem_tsupport fun hm' ↦ hx (h₁ k hm'),
        image_eq_zero_of_notMem_tsupport fun hm' ↦ hx (h₂ m hm'), sub_self, abs_zero]
      exact mul_nonneg (by positivity) χ.nonneg
  have hpost : (ε • χ_S).postcompCLM Complex.ofRealCLM =
      (ε : ℂ) • (χ_S.postcompCLM Complex.ofRealCLM) := by ext x; simp [Complex.real_smul]
  rw [show (S ((G₁ k).postcompCLM Complex.ofRealCLM)).re -
      (S ((G₂ m).postcompCLM Complex.ofRealCLM)).re =
      (S (((G₁ k) - G₂ m).postcompCLM Complex.ofRealCLM)).re by
    rw [map_sub, map_sub, Complex.sub_re]]
  calc |(S (((G₁ k) - G₂ m).postcompCLM Complex.ofRealCLM)).re|
    _ ≤ (S ((ε • χ_S).postcompCLM Complex.ofRealCLM)).re := hpos.abs_re_le_of_abs_le hdom
    _ = δ * (C / (C + 1)) := by
      rw [hpost, map_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero]; dsimp only [ε]; ring
    _ < δ * 1 := by gcongr; rw [div_lt_one (by positivity)]; linarith
    _ = δ := mul_one δ

private lemma cauchySeq_mollifyCc_eval {S : 𝓢'(E, ℂ)} (hpos : S.IsPositive) (f : C_c(E, ℝ)) :
    CauchySeq (fun k : ℕ ↦ (S ((mollifyCc f k).postcompCLM Complex.ofRealCLM)).re) := by
  obtain ⟨R, hR, hsupp⟩ := exists_radius_tsupport_mollifyCc f
  rw [Metric.cauchySeq_iff]; intro δ hδ
  simpa only [Real.dist_eq] using exists_nat_abs_re_sub_lt hpos f hR hsupp hsupp
    (tendstoUniformly_mollifyCc f) (tendstoUniformly_mollifyCc f) hδ

private noncomputable def evalCcAux (S : 𝓢'(E, ℂ)) (f : C_c(E, ℝ)) : ℝ :=
  limUnder atTop (fun k : ℕ ↦ (S ((mollifyCc f k).postcompCLM Complex.ofRealCLM)).re)

private lemma tendsto_eval_eq_evalCcAux {S : 𝓢'(E, ℂ)} (hpos : S.IsPositive) (f : C_c(E, ℝ))
    {R : ℝ} (hR : 0 < R) {G : ℕ → 𝓢(E, ℝ)}
    (hG_supp : ∀ k : ℕ, tsupport (G k : E → ℝ) ⊆ closedBall (0 : E) R)
    (hG_unif : TendstoUniformly (fun k x ↦ G k x) (f : E → ℝ) atTop) :
    Tendsto (fun k : ℕ ↦ (S ((G k).postcompCLM Complex.ofRealCLM)).re)
      atTop (𝓝 (evalCcAux S f)) := by
  obtain ⟨_, _, hF_supp⟩ := exists_radius_tsupport_mollifyCc f
  have hsub : Tendsto (fun k : ℕ ↦ (S ((G k).postcompCLM Complex.ofRealCLM)).re -
      (S ((mollifyCc f k).postcompCLM Complex.ofRealCLM)).re) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]; intro δ hδ
    obtain ⟨N, hN⟩ := exists_nat_abs_re_sub_lt hpos f (lt_max_of_lt_left hR)
      (fun k ↦ (hG_supp k).trans (closedBall_subset_closedBall (le_max_left _ _)))
      (fun k ↦ (hF_supp k).trans (closedBall_subset_closedBall (le_max_right _ _)))
      hG_unif (tendstoUniformly_mollifyCc f) hδ
    exact ⟨N, fun k hk ↦ by simpa only [Real.dist_eq, sub_zero] using hN k hk k hk⟩
  have hlim : Tendsto (fun k : ℕ ↦ (S ((mollifyCc f k).postcompCLM Complex.ofRealCLM)).re)
      atTop (𝓝 (evalCcAux S f)) := (cauchySeq_mollifyCc_eval hpos f).tendsto_limUnder
  simpa only [sub_add_cancel, zero_add] using hsub.add hlim

private noncomputable def positiveLinearMapOfIsPositive {S : 𝓢'(E, ℂ)} (hpos : S.IsPositive) :
    C_c(E, ℝ) →ₚ[ℝ] ℝ :=
  PositiveLinearMap.mk₀
    { toFun := evalCcAux S
      map_add' := fun f g ↦ by
        have hadd : ∀ k : ℕ, mollifyCc (f + g) k = mollifyCc f k + mollifyCc g k := fun k ↦ by
          let ρ := ContDiffBump.shrinking (c := (0 : E)) zero_lt_one k
          ext x; rw [mollifyCc_apply, add_apply, mollifyCc_apply, mollifyCc_apply]
          exact congrFun ((ρ.hasCompactSupport_normed.convolutionExists_left (lsmul ℝ ℝ)
            (ρ.continuous_normed (μ := volume)) f.continuous.locallyIntegrable).distrib_add
            (ρ.hasCompactSupport_normed.convolutionExists_left (lsmul ℝ ℝ)
              (ρ.continuous_normed (μ := volume)) g.continuous.locallyIntegrable)) x
        have heq : (fun k ↦ (S ((mollifyCc (f + g) k).postcompCLM Complex.ofRealCLM)).re) =
            fun k ↦ (S ((mollifyCc f k).postcompCLM Complex.ofRealCLM)).re +
              (S ((mollifyCc g k).postcompCLM Complex.ofRealCLM)).re := by
          ext k; rw [hadd k, map_add, map_add, Complex.add_re]
        exact tendsto_nhds_unique (cauchySeq_mollifyCc_eval hpos (f + g)).tendsto_limUnder
          (heq ▸ (cauchySeq_mollifyCc_eval hpos f).tendsto_limUnder.add
            (cauchySeq_mollifyCc_eval hpos g).tendsto_limUnder)
      map_smul' := fun c f ↦ by
        have heq : (fun k ↦ (S ((mollifyCc (c • f) k).postcompCLM Complex.ofRealCLM)).re) =
            fun k ↦ c * (S ((mollifyCc f k).postcompCLM Complex.ofRealCLM)).re := by
          ext k
          have hsm : mollifyCc (c • f) k = c • mollifyCc f k := by
            ext x; rw [mollifyCc_apply, smul_apply, smul_eq_mul, mollifyCc_apply]
            exact congrFun (MeasureTheory.convolution_smul (y := c)) x
          have hpost : (c • mollifyCc f k).postcompCLM Complex.ofRealCLM =
              (c : ℂ) • ((mollifyCc f k).postcompCLM Complex.ofRealCLM) := by
            ext x; simp [Complex.real_smul]
          rw [hsm, hpost, map_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re,
            Complex.ofReal_im, zero_mul, sub_zero]
        exact tendsto_nhds_unique (cauchySeq_mollifyCc_eval hpos (c • f)).tendsto_limUnder
          (by rw [heq, smul_eq_mul]
              exact (cauchySeq_mollifyCc_eval hpos f).tendsto_limUnder.const_mul c) }
    (fun f hf ↦ ge_of_tendsto' (cauchySeq_mollifyCc_eval hpos f).tendsto_limUnder fun k ↦
      hpos.re_nonneg fun x ↦ by
        rw [mollifyCc_apply, MeasureTheory.convolution_def]
        exact integral_nonneg fun t ↦ mul_nonneg (ContDiffBump.nonneg_normed _ _) (hf (x - t)))

private lemma rieszMeasure_smul_of_homog_dil {S : 𝓢'(E, ℂ)} (hpos : S.IsPositive) {α : ℝ}
    (hdil : ∀ {c : ℝ} (hc : 0 < c) (φ : 𝓢(E, ℂ)),
      S (compCLMOfContinuousLinearEquiv ℂ
        (ContinuousLinearEquiv.smulLeft (Units.mk0 c hc.ne')) φ) =
        ((c ^ (-α) : ℝ) : ℂ) * S φ)
    {t : ℝ} (ht : 0 < t) {A : Set E} (hA : MeasurableSet A) :
    RealRMK.rieszMeasure (positiveLinearMapOfIsPositive hpos) (t • A) =
      ENNReal.ofReal (t ^ α) * RealRMK.rieszMeasure (positiveLinearMapOfIsPositive hpos) A := by
  set Λ := positiveLinearMapOfIsPositive hpos
  set μ := RealRMK.rieszMeasure Λ
  have hc : 0 < t⁻¹ := inv_pos.mpr ht
  let e_inv : E ≃ₜ E := Homeomorph.smulOfNeZero t⁻¹ hc.ne'
  have hmap_eq : μ.map e_inv = ENNReal.ofReal (t ^ α) • μ := by
    have : (μ.map e_inv).Regular := Measure.Regular.map e_inv
    have : (ENNReal.ofReal (t ^ α) • μ).Regular := Measure.Regular.smul ENNReal.ofReal_ne_top
    refine Measure.ext_of_integral_eq_on_compactlySupported fun f ↦ ?_
    let f_c : C_c(E, ℝ) := ⟨⟨fun x ↦ f (t⁻¹ • x), f.continuous.comp e_inv.continuous⟩,
      f.hasCompactSupport.comp_homeomorph e_inv⟩
    have hint_lhs : ∫ x : E, f (e_inv x) ∂μ = Λ f_c := RealRMK.integral_rieszMeasure Λ f_c
    rw [e_inv.measurableEmbedding.integral_map, hint_lhs, integral_smul_measure,
      ENNReal.toReal_ofReal (Real.rpow_nonneg ht.le α), RealRMK.integral_rieszMeasure, smul_eq_mul]
    obtain ⟨R, hR, hsupp⟩ := exists_radius_tsupport_mollifyCc f
    let G : ℕ → 𝓢(E, ℝ) := fun k ↦ compCLMOfContinuousLinearEquiv ℝ
      (ContinuousLinearEquiv.smulLeft (Units.mk0 t⁻¹ hc.ne')) (mollifyCc f k)
    have hG_supp : ∀ k : ℕ, tsupport (G k : E → ℝ) ⊆ closedBall (0 : E) (t * R) := fun k x hx ↦ by
      have hmem := hsupp k (tsupport_comp_subset_preimage (mollifyCc f k : E → ℝ)
        e_inv.continuous hx)
      rw [mem_closedBall_zero_iff] at hmem ⊢
      dsimp only [e_inv] at hmem; rw [Homeomorph.smulOfNeZero_apply] at hmem
      dsimp only at hmem; rw [norm_smul, Real.norm_of_nonneg hc.le] at hmem
      linarith [(mul_inv_le_iff₀ ht).mp (by simpa [mul_comm] using hmem : ‖x‖ * t⁻¹ ≤ R)]
    have heq : (fun k : ℕ ↦ (S ((G k).postcompCLM Complex.ofRealCLM)).re) =
        fun k ↦ t ^ α * (S ((mollifyCc f k).postcompCLM Complex.ofRealCLM)).re := by
      ext k
      have hpost : (G k).postcompCLM Complex.ofRealCLM =
          compCLMOfContinuousLinearEquiv ℂ (ContinuousLinearEquiv.smulLeft (Units.mk0 t⁻¹ hc.ne'))
            ((mollifyCc f k).postcompCLM Complex.ofRealCLM) := by ext x; rfl
      rw [hpost, hdil hc, Real.inv_rpow ht.le, ← Real.rpow_neg ht.le, neg_neg, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    exact tendsto_nhds_unique
      (tendsto_eval_eq_evalCcAux hpos f_c (mul_pos ht hR) hG_supp
        ((tendstoUniformly_mollifyCc f).comp e_inv))
      (heq ▸ (cauchySeq_mollifyCc_eval hpos f).tendsto_limUnder.const_mul (t ^ α))
  have hpre : e_inv ⁻¹' A = t • A := by
    ext x; simp [e_inv, mem_smul_set_iff_inv_smul_mem₀ ht.ne']
  have happ := congrArg (fun ν : Measure E ↦ ν A) hmap_eq
  rwa [Measure.map_apply e_inv.measurable hA, hpre, smul_apply, smul_eq_mul] at happ

private lemma rieszMeasure_singleton_zero_eq_zero_of_homog_dil {S : 𝓢'(E, ℂ)} (hpos : S.IsPositive)
    {α : ℝ} (hα : 0 < α)
    (hdil : ∀ {c : ℝ} (hc : 0 < c) (φ : 𝓢(E, ℂ)),
      S (compCLMOfContinuousLinearEquiv ℂ
        (ContinuousLinearEquiv.smulLeft (Units.mk0 c hc.ne')) φ) =
        ((c ^ (-α) : ℝ) : ℂ) * S φ) :
    RealRMK.rieszMeasure (positiveLinearMapOfIsPositive hpos) {(0 : E)} = 0 := by
  set μ := RealRMK.rieszMeasure (positiveLinearMapOfIsPositive hpos)
  have hfin : μ {(0 : E)} ≠ ⊤ :=
    ((measure_mono (singleton_subset_iff.mpr (mem_closedBall_self zero_le_one))).trans_lt
      (isCompact_closedBall (0 : E) 1).measure_lt_top).ne
  have hhalf := rieszMeasure_smul_of_homog_dil hpos hdil (t := (1 / 2 : ℝ)) (by positivity)
    (measurableSet_singleton (0 : E))
  rw [show (1 / 2 : ℝ) • ({(0 : E)} : Set E) = {(0 : E)} by simp] at hhalf
  by_contra hne
  have h1 : (1 : ℝ≥0∞) * μ {(0 : E)} = ENNReal.ofReal ((1 / 2 : ℝ) ^ α) * μ {(0 : E)} := by
    simpa using hhalf
  have hlt : ENNReal.ofReal ((1 / 2 : ℝ) ^ α) < 1 :=
    ENNReal.ofReal_one ▸ (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr
      (Real.rpow_lt_one (by norm_num) (by norm_num) hα)
  exact hlt.ne ((ENNReal.mul_left_inj hne hfin).mp h1).symm

private lemma integrable_and_norm_integral_schwartz_le_of_homog_dil {μ : Measure E} [μ.Regular]
    {α : ℝ} (hsmul : ∀ {t : ℝ}, 0 < t → ∀ {A : Set E}, MeasurableSet A →
      μ (t • A) = ENNReal.ofReal (t ^ α) * μ A) (φ : 𝓢(E, ℝ)) :
    Integrable (φ : E → ℝ) μ ∧ |∫ x, φ x ∂μ| ≤
      (1 + 2 * (2 : ℝ) ^ α) * μ.real (closedBall (0 : E) 1) *
        max (SchwartzMap.seminorm ℝ 0 0 φ) (SchwartzMap.seminorm ℝ (Nat.ceil α + 1) 0 φ) := by
  set k₀ : ℕ := Nat.ceil α + 1
  set M := max (SchwartzMap.seminorm ℝ 0 0 φ) (SchwartzMap.seminorm ℝ k₀ 0 φ)
  have hM0 : 0 ≤ M := le_max_of_le_left (apply_nonneg _ _)
  have hball_smul : ∀ R : ℝ, 0 < R → μ (closedBall (0 : E) R) =
      ENNReal.ofReal (R ^ α) * μ (closedBall (0 : E) 1) := fun R hR ↦ by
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
      obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt ‖x‖ (by norm_num : (1 : ℝ) < 2)
      have hex : ∃ m : ℕ, ‖x‖ ≤ (2 : ℝ) ^ (m + 1) :=
        ⟨k, hk.le.trans (pow_le_pow_right₀ one_le_two (Nat.le_succ k))⟩
      classical
      let m := Nat.find hex
      refine mem_iUnion.mpr ⟨m, mem_closedBall_zero_iff.mpr (Nat.find_spec hex), ?_⟩
      rcases eq_or_ne m 0 with hm0 | hm0
      · rw [mem_closedBall_zero_iff, hm0, pow_zero]; exact not_le.mpr hx1
      · obtain ⟨m', hm'⟩ := Nat.exists_eq_succ_of_ne_zero hm0
        rw [mem_closedBall_zero_iff, hm']; exact Nat.find_min hex (by omega : m' < m)
  have hlin_ball : ∫⁻ x in closedBall (0 : E) 1, ‖φ x‖ₑ ∂μ ≤
      ENNReal.ofReal M * μ (closedBall (0 : E) 1) :=
    (setLIntegral_mono_ae' measurableSet_closedBall (ae_of_all _ fun x _ ↦ by
      rw [eNorm_eq_nnNorm, ← ENNReal.ofReal_coe_nnreal, coe_nnNorm]
      exact ENNReal.ofReal_le_ofReal (le_max_of_le_left (φ.norm_le_seminorm ℝ x)))).trans_eq
      (setLIntegral_const _ _)
  have hratio_le : (2 : ℝ) ^ (α - (k₀ : ℝ)) ≤ 2⁻¹ :=
    (Real.rpow_le_rpow_of_exponent_le one_le_two (by
      have := Nat.le_ceil α; dsimp only [k₀]; push_cast; linarith)).trans_eq (Real.rpow_neg_one 2)
  have hlin_shell : ∀ m : ℕ, ∫⁻ x in S m, ‖φ x‖ₑ ∂μ ≤
      ENNReal.ofReal ((2 : ℝ) ^ α * M) * ((2⁻¹ : ℝ≥0∞) ^ m * μ (closedBall (0 : E) 1)) := fun m ↦ by
    have hshell_bound : ∀ x ∈ S m, ‖φ x‖ ≤ M * (((2 : ℝ) ^ k₀)⁻¹) ^ m := fun x hx ↦ by
      have hx_gt : (2 : ℝ) ^ m < ‖x‖ := not_le.mp (mem_closedBall_zero_iff.not.mp hx.2)
      have hpow : ((2 : ℝ) ^ k₀) ^ m ≤ ‖x‖ ^ k₀ := by
        rw [← pow_mul, mul_comm k₀ m, pow_mul]; exact pow_le_pow_left₀ (by positivity) hx_gt.le k₀
      have hsem := SchwartzMap.le_seminorm ℝ k₀ 0 φ x
      rw [norm_iteratedFDeriv_zero] at hsem
      rw [inv_pow]; exact (le_mul_inv_iff₀ (by positivity)).mpr
        (((mul_comm _ _).trans_le (mul_le_mul_of_nonneg_right hpow (norm_nonneg _))).trans
          (hsem.trans (le_max_right _ _)))
    have hle_real : M * (((2 : ℝ) ^ k₀)⁻¹) ^ m * ((2 : ℝ) ^ (m + 1)) ^ α ≤
        ((2 : ℝ) ^ α * M) * (2⁻¹ : ℝ) ^ m := by
      have h2pow : ((2 : ℝ) ^ (m + 1)) ^ α = (2 : ℝ) ^ α * ((2 : ℝ) ^ α) ^ m := by
        rw [pow_succ', Real.mul_rpow (by positivity) (by positivity),
          ← Real.rpow_natCast (2 : ℝ) m, ← Real.rpow_mul zero_le_two, mul_comm (m : ℝ) α,
          Real.rpow_mul zero_le_two, Real.rpow_natCast]
      have hgeom : (((2 : ℝ) ^ k₀)⁻¹) ^ m * ((2 : ℝ) ^ α) ^ m = ((2 : ℝ) ^ (α - (k₀ : ℝ))) ^ m := by
        rw [← mul_pow, Real.rpow_sub zero_lt_two, Real.rpow_natCast, div_eq_inv_mul]
      rw [h2pow, show M * (((2 : ℝ) ^ k₀)⁻¹) ^ m * ((2 : ℝ) ^ α * ((2 : ℝ) ^ α) ^ m) =
        ((2 : ℝ) ^ α * M) * ((((2 : ℝ) ^ k₀)⁻¹) ^ m * ((2 : ℝ) ^ α) ^ m) by ring, hgeom]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hratio_le m) (by positivity)
    calc ∫⁻ x in S m, ‖φ x‖ₑ ∂μ
      _ ≤ ∫⁻ _ in S m, ENNReal.ofReal (M * (((2 : ℝ) ^ k₀)⁻¹) ^ m) ∂μ :=
        setLIntegral_mono' (measurableSet_closedBall.diff measurableSet_closedBall) fun x hx ↦ by
          rw [eNorm_eq_nnNorm, ← ENNReal.ofReal_coe_nnreal, coe_nnNorm]
          exact ENNReal.ofReal_le_ofReal (hshell_bound x hx)
      _ = ENNReal.ofReal (M * (((2 : ℝ) ^ k₀)⁻¹) ^ m) * μ (S m) := setLIntegral_const _ _
      _ ≤ ENNReal.ofReal (M * (((2 : ℝ) ^ k₀)⁻¹) ^ m) *
          μ (closedBall (0 : E) ((2 : ℝ) ^ (m + 1))) := by gcongr; exact sdiff_subset
      _ = ENNReal.ofReal (M * (((2 : ℝ) ^ k₀)⁻¹) ^ m * ((2 : ℝ) ^ (m + 1)) ^ α) *
          μ (closedBall (0 : E) 1) := by
        rw [hball_smul _ (by positivity), ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
      _ ≤ ENNReal.ofReal (((2 : ℝ) ^ α * M) * (2⁻¹ : ℝ) ^ m) * μ (closedBall (0 : E) 1) := by gcongr
      _ = ENNReal.ofReal ((2 : ℝ) ^ α * M) * ((2⁻¹ : ℝ≥0∞) ^ m * μ (closedBall (0 : E) 1)) := by
        rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by positivity),
          ENNReal.ofReal_inv_of_pos zero_lt_two, ENNReal.ofReal_ofNat, mul_assoc]
  have htsum_geom : ∑' m : ℕ, (2⁻¹ : ℝ≥0∞) ^ m = 2 := by
    rw [ENNReal.tsum_geometric, show (1 : ℝ≥0∞) - 2⁻¹ = 2⁻¹ by simp, inv_inv]
  have hlin_univ : ∫⁻ x, ‖φ x‖ₑ ∂μ ≤
      ENNReal.ofReal ((1 + 2 * (2 : ℝ) ^ α) * M) * μ (closedBall (0 : E) 1) := by
    calc ∫⁻ x, ‖φ x‖ₑ ∂μ = ∫⁻ x in univ, ‖φ x‖ₑ ∂μ := (setLIntegral_univ _).symm
      _ ≤ (∫⁻ x in closedBall (0 : E) 1, ‖φ x‖ₑ ∂μ) + ∫⁻ x in ⋃ m : ℕ, S m, ‖φ x‖ₑ ∂μ :=
        (lintegral_mono_set hcover).trans (lintegral_union_le _ _ _)
      _ ≤ ENNReal.ofReal M * μ (closedBall (0 : E) 1) +
          ∑' m : ℕ, ENNReal.ofReal ((2 : ℝ) ^ α * M) *
            ((2⁻¹ : ℝ≥0∞) ^ m * μ (closedBall (0 : E) 1)) :=
        add_le_add hlin_ball ((lintegral_iUnion_le _ _).trans (tsum_le_tsum hlin_shell))
      _ = ENNReal.ofReal ((1 + 2 * (2 : ℝ) ^ α) * M) * μ (closedBall (0 : E) 1) := by
        simp_rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_right]
        rw [htsum_geom, add_mul, one_mul, mul_assoc (2 : ℝ) ((2 : ℝ) ^ α) M,
          ENNReal.ofReal_add hM0 (by positivity), ENNReal.ofReal_mul zero_le_two,
          ENNReal.ofReal_ofNat, add_mul]; ring
  have htop : ENNReal.ofReal ((1 + 2 * (2 : ℝ) ^ α) * M) * μ (closedBall (0 : E) 1) < ⊤ :=
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top (isCompact_closedBall (0 : E) 1).measure_lt_top
  have hint : Integrable (φ : E → ℝ) μ :=
    ⟨φ.continuous.aestronglyMeasurable, hlin_univ.trans_lt htop⟩
  refine ⟨hint, ?_⟩
  calc |∫ x, φ x ∂μ| ≤ ∫ x, ‖φ x‖ ∂μ := Real.norm_eq_abs _ ▸ norm_integral_le_integral_norm _
    _ = (∫⁻ x, ‖φ x‖ₑ ∂μ).toReal := integral_norm_eq_lintegral_eNorm hint.aestronglyMeasurable
    _ ≤ (ENNReal.ofReal ((1 + 2 * (2 : ℝ) ^ α) * M) * μ (closedBall (0 : E) 1)).toReal :=
      ENNReal.toReal_mono htop.ne hlin_univ
    _ = (1 + 2 * (2 : ℝ) ^ α) * μ.real (closedBall (0 : E) 1) * M := by
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (mul_nonneg (by positivity) hM0),
        measureReal_def]; ring

private lemma exists_radonMeasure_of_isPositive_homog_dil {S : 𝓢'(E, ℂ)} (hpos : S.IsPositive)
    {α : ℝ} (hα : 0 < α)
    (hdil : ∀ {c : ℝ} (hc : 0 < c) (φ : 𝓢(E, ℂ)),
      S (compCLMOfContinuousLinearEquiv ℂ
        (ContinuousLinearEquiv.smulLeft (Units.mk0 c hc.ne')) φ) =
        ((c ^ (-α) : ℝ) : ℂ) * S φ) :
    ∃ μ : Measure E, μ.Regular ∧ μ {(0 : E)} = 0 ∧
      (∀ {t : ℝ}, 0 < t → ∀ {A : Set E}, MeasurableSet A →
        μ (t • A) = ENNReal.ofReal (t ^ α) * μ A) ∧
      ∀ φ : 𝓢(E, ℂ), Integrable (φ : E → ℂ) μ ∧ S φ = ∫ x, φ x ∂μ := by
  set Λ := positiveLinearMapOfIsPositive hpos
  set μ := RealRMK.rieszMeasure Λ
  have hsmul : ∀ {t : ℝ}, 0 < t → ∀ {A : Set E}, MeasurableSet A →
      μ (t • A) = ENNReal.ofReal (t ^ α) * μ A :=
    fun {t} ht {A} hA ↦ rieszMeasure_smul_of_homog_dil hpos hdil ht hA
  have hreal_eq : ∀ φ : 𝓢(E, ℝ), Integrable (φ : E → ℝ) μ ∧
      ∫ x, φ x ∂μ = (S (φ.postcompCLM Complex.ofRealCLM)).re := by
    let L_int : 𝓢(E, ℝ) →ₗ[ℝ] ℝ :=
      { toFun := fun φ ↦ ∫ x, φ x ∂μ
        map_add' := fun φ ψ ↦ integral_add
          (integrable_and_norm_integral_schwartz_le_of_homog_dil hsmul φ).1
          (integrable_and_norm_integral_schwartz_le_of_homog_dil hsmul ψ).1
        map_smul' := fun c φ ↦ by simp [integral_const_mul] }
    have hL_cont : Continuous L_int := by
      refine continuous_of_continuousAt_zero L_int.toAddMonoidHom ?_
      rw [ContinuousAt, map_zero]
      let g : 𝓢(E, ℝ) → ℝ := fun φ ↦ (1 + 2 * (2 : ℝ) ^ α) * μ.real (closedBall (0 : E) 1) *
        max (SchwartzMap.seminorm ℝ 0 0 φ) (SchwartzMap.seminorm ℝ (Nat.ceil α + 1) 0 φ)
      have hg_cont : Continuous g := continuous_const.mul
        (((schwartz_withSeminorms ℝ E ℝ).continuous_seminorm (0, 0)).max
          ((schwartz_withSeminorms ℝ E ℝ).continuous_seminorm (Nat.ceil α + 1, 0)))
      exact squeeze_zero_norm
        (fun φ ↦ by simpa [L_int, g, Real.norm_eq_abs] using
          (integrable_and_norm_integral_schwartz_le_of_homog_dil hsmul φ).2)
        (hg_cont.tendsto' 0 0 (by simp [g]))
    have hS_cont : Continuous (fun φ : 𝓢(E, ℝ) ↦ (S (φ.postcompCLM Complex.ofRealCLM)).re) :=
      Complex.continuous_re.comp
        (S.continuous.comp (SchwartzMap.postcompCLM (𝕜 := ℝ) Complex.ofRealCLM).continuous)
    have heq_fn : (L_int : 𝓢(E, ℝ) → ℝ) = fun φ ↦ (S (φ.postcompCLM Complex.ofRealCLM)).re :=
      Continuous.ext_on (SchwartzMap.dense_hasCompactSupport (E := E) (F := ℝ)) hL_cont hS_cont
        fun ψ hψ ↦ by
          refine (RealRMK.integral_rieszMeasure Λ ⟨⟨ψ, ψ.continuous⟩, hψ⟩).trans ?_
          obtain ⟨r, hr⟩ := hψ.isBounded.subset_closedBall (0 : E)
          exact tendsto_nhds_unique (tendsto_eval_eq_evalCcAux hpos ⟨⟨ψ, ψ.continuous⟩, hψ⟩
            (by positivity : 0 < max r 1)
            (fun _ ↦ hr.trans (closedBall_subset_closedBall (le_max_left _ _)))
            (Metric.tendstoUniformly_iff.mpr fun _ hε ↦ Eventually.of_forall fun _ _ ↦ by
              simp [hε])) tendsto_const_nhds
    exact fun φ ↦
      ⟨(integrable_and_norm_integral_schwartz_le_of_homog_dil hsmul φ).1, congrFun heq_fn φ⟩
  refine ⟨μ, inferInstance, rieszMeasure_singleton_zero_eq_zero_of_homog_dil hpos hα hdil,
    hsmul, fun φ ↦ ?_⟩
  let φ_re : 𝓢(E, ℝ) := φ.postcompCLM Complex.reCLM
  let φ_im : 𝓢(E, ℝ) := φ.postcompCLM Complex.imCLM
  have hre := hreal_eq φ_re; have him := hreal_eq φ_im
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
      conv_lhs => rw [hdecomp_S]; rw [map_add, map_smul, smul_eq_mul]
    _ = ((∫ x, φ_re x ∂μ : ℝ) : ℂ) + Complex.I * ((∫ x, φ_im x ∂μ : ℝ) : ℂ) := by
      rw [hpos.apply_postcomp_ofReal_eq_re φ_re, hpos.apply_postcomp_ofReal_eq_re φ_im,
        hre.2, him.2]
    _ = ∫ x, φ x ∂μ := by
      rw [← integral_complex_ofReal, ← integral_complex_ofReal, ← integral_const_mul,
        ← integral_add hi1 hi2]
      exact integral_congr_ae (ae_of_all _ fun x ↦ (congrFun hdecomp_fn x).symm)

private noncomputable def radialIoiPow (α : ℝ) : Measure (Ioi (0 : ℝ)) :=
  (volume.comap Subtype.val).withDensity (fun r ↦ ENNReal.ofReal ((r : ℝ) ^ (α - 1)))

private lemma radialIoiPow_apply_Iio {α : ℝ} (hα : 0 < α) (x : Ioi (0 : ℝ)) :
    radialIoiPow α (Iio x) = ENNReal.ofReal (x.1 ^ α / α) := by
  rw [radialIoiPow, withDensity_apply _ measurableSet_Iio,
    setLIntegral_subtype measurableSet_Ioi _ fun a : ℝ ↦ ENNReal.ofReal (a ^ (α - 1)),
    image_subtype_val_Ioi_Iio, Measure.restrict_congr_set Ioo_ae_eq_Ioc,
    ← ofReal_integral_eq_lintegral_ofReal
      (intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < α - 1)).1,
    ← intervalIntegral.integral_of_le (le_of_lt x.2)]
  · rw [integral_rpow (Or.inl (by linarith : -1 < α - 1))]
    simp [sub_add_cancel, Real.zero_rpow hα.ne']
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
    exact Real.rpow_nonneg hy.1.le _

private noncomputable def finiteSpanningSets_radialIoiPow {α : ℝ} (hα : 0 < α) :
    Measure.FiniteSpanningSetsIn (radialIoiPow α) (range Iio) where
  set k := Iio ⟨(k : ℝ) + 1, mem_Ioi.2 k.cast_add_one_pos⟩
  set_mem _ := mem_range_self _
  finite k := by rw [radialIoiPow_apply_Iio hα]; exact ENNReal.ofReal_lt_top
  spanning := iUnion_eq_univ_iff.2 fun x ↦ ⟨⌊x.1⌋₊, Nat.lt_floor_add_one x.1⟩

private lemma integral_radialIoiPow {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (α : ℝ) (h : ℝ → G) :
    ∫ r : Ioi (0 : ℝ), h r ∂(radialIoiPow α) = ∫ r in Ioi (0 : ℝ), (r ^ (α - 1)) • h r := by
  have hmeas : Measurable (fun r : Ioi (0 : ℝ) ↦ ((r : ℝ) ^ (α - 1)).toNNReal) :=
    (Continuous.rpow_const continuous_subtype_val
      (fun r ↦ Or.inl r.2.out.ne')).measurable.real_toNNReal
  simp only [radialIoiPow, ENNReal.ofReal]
  rw [integral_withDensity_eq_integral_smul hmeas,
    integral_subtype_comap measurableSet_Ioi fun r ↦ Real.toNNReal (r ^ (α - 1)) • h r]
  exact setIntegral_congr_fun measurableSet_Ioi fun r hr ↦ by
    rw [NNReal.smul_def, Real.coe_toNNReal _ (Real.rpow_nonneg hr.out.le _)]

/-- General-degree polar sphere measure representation of the Fourier transform of a
positive-definite homogeneous distribution (Koldobsky, *Fourier Analysis in Convex Geometry*,
Lemma 2.24): for $q \in (-\dim_{\mathbb{R}} E, 0)$ and $w \in L^1(S(E))$, if $E_q w$ is
positive-definite, then there exists a finite Borel measure $\mu_0$ on $S(E)$ such that
$(\mathcal{F}(E_q w))(\varphi) =
\int_{S(E)} \left(\int_0^\infty r^{-q-1} \varphi(r \theta)\,dr\right) d\mu_0(\theta)$ for every
$\varphi \in \mathcal{S}(E, \mathbb{C})$. -/
theorem exists_sphereMeasure_of_isPositiveDefinite {q : ℝ}
    (hq : q ∈ Ioo (-(Module.finrank ℝ E : ℝ)) 0) {w : sphere (0 : E) 1 → ℝ}
    (hw : Integrable w (volume : Measure E).toSphere)
    (hpd : (homogeneousTemperedDistribution q hq w hw).IsPositiveDefinite) :
    ∃ μ₀ : Measure (sphere (0 : E) 1), IsFiniteMeasure μ₀ ∧
      ∀ φ : 𝓢(E, ℂ),
        (∀ θ : sphere (0 : E) 1,
          IntegrableOn (fun r : ℝ ↦ ((r ^ (-q - 1) : ℝ) : ℂ) * φ (r • θ.1))
            (Ioi (0 : ℝ)) volume) ∧
        Integrable (fun θ : sphere (0 : E) 1 ↦
          ∫ r in Ioi (0 : ℝ), ((r ^ (-q - 1) : ℝ) : ℂ) * φ (r • θ.1)) μ₀ ∧
        𝓕 (homogeneousTemperedDistribution q hq w hw) φ =
          ∫ θ : sphere (0 : E) 1,
            (∫ r in Ioi (0 : ℝ), ((r ^ (-q - 1) : ℝ) : ℂ) * φ (r • θ.1)) ∂μ₀ := by
  set n := Module.finrank ℝ E
  have hn_pos : 0 < n := by exact_mod_cast (show (0 : ℝ) < (n : ℝ) by linarith [hq.1, hq.2])
  have : Nontrivial E := Module.nontrivial_of_finrank_pos hn_pos
  have hnq : 0 < -q := neg_pos.mpr hq.2
  set S := 𝓕 (homogeneousTemperedDistribution q hq w hw)
  obtain ⟨μ, _, hμ0, hsmul, hS_eq⟩ := exists_radonMeasure_of_isPositive_homog_dil
    (TemperedDistribution.isPositiveDefinite_iff.mp hpd) hnq
    (fun hc φ ↦ by simpa only [neg_neg] using fourier_homogeneous_comp_smul_pos hq hw hc φ)
  set μ₀ : Measure (sphere (0 : E) 1) := (ENNReal.ofReal (-q) * ((n : ℝ≥0∞))⁻¹) • μ.toSphere
  have hμ₀_apply : ∀ {s : Set (sphere (0 : E) 1)}, MeasurableSet s →
      μ₀ s = ENNReal.ofReal (-q) * μ (Ioo (0 : ℝ) 1 • (((↑) : sphere (0 : E) 1 → E) '' s)) :=
    fun hs ↦ by
      rw [smul_apply, μ.toSphere_apply' hs, smul_eq_mul, mul_assoc, ← mul_assoc ((n : ℝ≥0∞))⁻¹,
        ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr hn_pos.ne') (ENNReal.natCast_ne_top n),
        one_mul]
  have hμ₀_fin : IsFiniteMeasure μ₀ := by
    refine ⟨?_⟩
    rw [hμ₀_apply MeasurableSet.univ, image_univ, Subtype.range_coe]
    refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      ((measure_mono ?_).trans_lt (isCompact_closedBall (0 : E) 1).measure_lt_top)
    rintro _ ⟨r, hr, u, hu, rfl⟩
    rw [mem_closedBall_zero_iff, norm_smul, mem_sphere_zero_iff_norm.mp hu, mul_one,
      Real.norm_of_nonneg hr.1.le]; exact hr.2.le
  have : SigmaFinite (radialIoiPow (-q)) := (finiteSpanningSets_radialIoiPow hnq).sigmaFinite
  have hmp : MeasurePreserving (homeomorphUnitSphereProd E) (μ.comap Subtype.val)
      (μ₀.prod (radialIoiPow (-q))) := by
    refine ⟨(homeomorphUnitSphereProd E).measurable, .symm ?_⟩
    refine Measure.prod_eq_generateFrom MeasurableSpace.generateFrom_measurableSet
      ((borel_eq_generateFrom_Iio _).symm.trans BorelSpace.measurable_eq.symm)
      MeasurableSpace.isPiSystem_measurableSet isPiSystem_Iio
      μ₀.toFiniteSpanningSetsIn (finiteSpanningSets_radialIoiPow hnq)
      fun s hs ↦ forall_mem_range.2 fun r ↦ ?_
    have hs_m : MeasurableSet s := hs.out
    have hIoo : Ioo (0 : ℝ) r.1 = r.1 • Ioo (0 : ℝ) 1 := by
      ext t; rw [mem_smul_set_iff_inv_smul_mem₀ r.2.out.ne', smul_eq_mul, Set.mem_Ioo, Set.mem_Ioo]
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
      radialIoiPow_apply_Iio hnq r, mul_right_comm, ← ENNReal.ofReal_mul hnq.le,
      mul_div_cancel₀ _ hnq.ne']
  refine ⟨μ₀, hμ₀_fin, fun φ ↦ ⟨fun θ ↦ ?_, ?_⟩⟩
  · simpa only [← Complex.real_smul] using
      integrableOn_Ioi_rpow_mul_ray_schwartz (by linarith [hq.2] : -1 < -q - 1) φ θ
  · obtain ⟨hint_μ, hS_int⟩ := hS_eq φ
    have hemb := (homeomorphUnitSphereProd E).measurableEmbedding
    let g : sphere (0 : E) 1 × Ioi (0 : ℝ) → ℂ := fun p ↦ φ ((p.2 : ℝ) • (p.1 : E))
    have hg_comp : g ∘ homeomorphUnitSphereProd E = (φ : E → ℂ) ∘ Subtype.val :=
      funext fun x ↦ congrArg (φ : E → ℂ) (TauCeti.homeomorphUnitSphereProd_snd_smul_fst x)
    have hint_prod : Integrable g (μ₀.prod (radialIoiPow (-q))) := by
      rw [← hmp.integrable_comp_emb hemb, hg_comp,
        ← integrableOn_iff_comap_subtypeVal (measurableSet_singleton (0 : E)).compl]
      exact hint_μ.integrableOn
    have hray_eq : ∀ θ : sphere (0 : E) 1,
        ∫ r : Ioi (0 : ℝ), g (θ, r) ∂(radialIoiPow (-q)) =
          ∫ r in Ioi (0 : ℝ), ((r ^ (-q - 1) : ℝ) : ℂ) * φ (r • θ.1) := fun θ ↦ by
      dsimp only [g]; rw [integral_radialIoiPow (-q) (fun r : ℝ ↦ φ (r • θ.1))]
      exact setIntegral_congr_fun measurableSet_Ioi fun r _ ↦ Complex.real_smul
    refine ⟨by simpa only [hray_eq] using hint_prod.integral_prod_left, ?_⟩
    have hrest : μ.restrict ({(0 : E)}ᶜ) = μ :=
      Measure.restrict_eq_self_of_ae_mem (by rw [ae_iff]; simpa using hμ0)
    calc S φ
      _ = ∫ x : ({(0 : E)}ᶜ : Set E), φ x ∂(μ.comap Subtype.val) := by
        rw [hS_int, integral_subtype_comap (measurableSet_singleton (0 : E)).compl (φ : E → ℂ),
          hrest]
      _ = ∫ p, g p ∂(μ₀.prod (radialIoiPow (-q))) := by
        rw [← hmp.integral_comp hemb g]
        exact integral_congr_ae (ae_of_all _ fun x ↦ (congrFun hg_comp x).symm)
      _ = ∫ θ : sphere (0 : E) 1,
            (∫ r in Ioi (0 : ℝ), ((r ^ (-q - 1) : ℝ) : ℂ) * φ (r • θ.1)) ∂μ₀ :=
        (integral_prod g hint_prod).trans (integral_congr_ae (ae_of_all _ hray_eq))

/-- General-degree polar sphere measure representation under Koldobsky's angular Fourier
transform `TemperedDistribution.angularFourier`: for $q \in (-\dim_{\mathbb{R}} E, 0)$ and
$w \in L^1(S(E))$, if $E_q w$ is positive-definite, then there exists a finite Borel measure
$\gamma_0$ on $S(E)$ such that
$\langle \widehat{E_q w}, \varphi \rangle =
\int_{S(E)} \left(\int_0^\infty r^{-q-1} \varphi(r \theta)\,dr\right) d\gamma_0(\theta)$ for
every $\varphi \in \mathcal{S}(E, \mathbb{C})$. -/
theorem exists_angularSphereMeasure_of_isPositiveDefinite {q : ℝ}
    (hq : q ∈ Ioo (-(Module.finrank ℝ E : ℝ)) 0) {w : sphere (0 : E) 1 → ℝ}
    (hw : Integrable w (volume : Measure E).toSphere)
    (hpd : (homogeneousTemperedDistribution q hq w hw).IsPositiveDefinite) :
    ∃ γ₀ : Measure (sphere (0 : E) 1), IsFiniteMeasure γ₀ ∧
      ∀ φ : 𝓢(E, ℂ),
        (∀ θ : sphere (0 : E) 1,
          IntegrableOn (fun r : ℝ ↦ ((r ^ (-q - 1) : ℝ) : ℂ) * φ (r • θ.1))
            (Ioi (0 : ℝ)) volume) ∧
        Integrable (fun θ : sphere (0 : E) 1 ↦
          ∫ r in Ioi (0 : ℝ), ((r ^ (-q - 1) : ℝ) : ℂ) * φ (r • θ.1)) γ₀ ∧
        TemperedDistribution.angularFourier (homogeneousTemperedDistribution q hq w hw) φ =
          ∫ θ : sphere (0 : E) 1,
            (∫ r in Ioi (0 : ℝ), ((r ^ (-q - 1) : ℝ) : ℂ) * φ (r • θ.1)) ∂γ₀ := by
  obtain ⟨μ₀, _, hμ₀⟩ := exists_sphereMeasure_of_isPositiveDefinite hq hw hpd
  set n := Module.finrank ℝ E
  have h2pi : 0 < 2 * Real.pi := by positivity
  set c : ℝ := (2 * Real.pi) ^ ((n : ℝ) + q)
  set γ₀ : Measure (sphere (0 : E) 1) := ENNReal.ofReal c • μ₀
  have hγ₀_fin : IsFiniteMeasure γ₀ := ⟨by
    rw [smul_apply, smul_eq_mul]; exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (measure_lt_top μ₀ univ)⟩
  refine ⟨γ₀, hγ₀_fin, fun φ ↦ ⟨(hμ₀ φ).1, (hμ₀ φ).2.1.smul_measure ENNReal.ofReal_ne_top, ?_⟩⟩
  let φ_dil : 𝓢(E, ℂ) := compCLMOfContinuousLinearEquiv ℂ
    (ContinuousLinearEquiv.smulLeft (Units.mk0 (2 * Real.pi) h2pi.ne')) φ
  rw [TemperedDistribution.angularFourier_apply,
    TemperedDistribution.angularFourierSchwartz_eq_smul_fourier_comp, map_smul,
    ← TemperedDistribution.fourier_apply, (hμ₀ φ_dil).2.2]
  have hray_dil : ∀ θ : sphere (0 : E) 1,
      ∫ r in Ioi (0 : ℝ), ((r ^ (-q - 1) : ℝ) : ℂ) * φ_dil (r • θ.1) =
        (((2 * Real.pi) ^ q : ℝ) : ℂ) *
          ∫ s in Ioi (0 : ℝ), ((s ^ (-q - 1) : ℝ) : ℂ) * φ (s • θ.1) := fun θ ↦ by
    have hsub := integral_Ioi_mul_left h2pi (fun s ↦ ((s ^ (-q - 1) : ℝ) : ℂ) * φ (s • θ.1))
    have hcongr_ae : ∫ r in Ioi (0 : ℝ), (2 * Real.pi) •
          ((((2 * Real.pi * r) ^ (-q - 1) : ℝ) : ℂ) * φ ((2 * Real.pi * r) • θ.1)) =
        (((2 * Real.pi) ^ (-q) : ℝ) : ℂ) *
          ∫ r in Ioi (0 : ℝ), ((r ^ (-q - 1) : ℝ) : ℂ) * φ_dil (r • θ.1) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
      have hsm : φ_dil (r • θ.1) = φ ((2 * Real.pi * r) • θ.1) := by
        change φ ((2 * Real.pi) • (r • θ.1)) = _; rw [smul_smul]
      have hpow : (2 * Real.pi) * (2 * Real.pi) ^ (-q - 1) = (2 * Real.pi) ^ (-q) := by
        conv_lhs => lhs; rw [← Real.rpow_one (2 * Real.pi)]
        rw [← Real.rpow_add h2pi]; congr 1; ring
      rw [hsm, Complex.real_smul, Real.mul_rpow h2pi.le hr.out.le,
        ← mul_assoc ((2 * Real.pi : ℝ) : ℂ), ← Complex.ofReal_mul,
        ← mul_assoc (2 * Real.pi), hpow, Complex.ofReal_mul, mul_assoc]
    rw [hsub, hcongr_ae, ← mul_assoc, ← Complex.ofReal_mul, ← Real.rpow_add h2pi, add_neg_cancel,
      Real.rpow_zero, Complex.ofReal_one, one_mul]
  simp_rw [hray_dil]
  rw [integral_const_mul, integral_smul_measure, ENNReal.toReal_ofReal (by positivity : 0 ≤ c),
    Complex.real_smul]
  change (((2 * Real.pi) ^ n : ℝ) : ℂ) * ((((2 * Real.pi) ^ q : ℝ) : ℂ) * _) = (c : ℂ) * _
  rw [← mul_assoc, ← Complex.ofReal_mul]; congr 2; rw [← Real.rpow_natCast (2 * Real.pi) n,
    ← Real.rpow_add h2pi]

end GeneralPolarSphereMeasure

end Convex
