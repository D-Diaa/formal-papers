module

public import PaperLib.Analysis.MvPolynomial.SphericalTranslationFun

import TauCeti.MeasureTheory.Integral.MinkowskiIntegral

/-!
# Spherical Translation Operators on $L^p$, Angular Integrals, and Moduli of Smoothness

On $\mathbb{S}^{n-1} \subset \mathbb{R}^n$ (`Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1`) with
polar surface measure `volume.toSphere` (`σₛ n`), we develop for $n \ge 3$ and $1 \le p \le \infty$:
1. **$L^p$ spherical translation operator $S_\theta$** (`sphericalTranslationLp`): bounded
   contraction on $L^p(\mathbb{S}^{n-1})$, identity at $\theta = 0$, even in $\theta$, harmonic
   eigenvalue $Y_j(S_\theta f) = P_j^n(\cos \theta) Y_j f$, and mutual commutativity with
   translations and zonal convolutions.
2. **Angular integral operator** (`sphericalAngularIntegralFun`, `sphericalAngularIntegralLp`):
   weighted angular average $\int_0^\pi w(\theta) S_\theta f\,d\theta$ for
   `IntervalIntegrable w volume 0 Real.pi`, Minkowski $L^p$ bound, spectral multiplier formula,
   commutativity, and exact bridge to `zonalConvLp`.
3. **Spherical differences $\Delta_\theta^r$ and modulus of smoothness $\omega^{2r}(f, t)_p$**
   (`sphericalDiffOp`, `sphericalModulusOfSmoothness`): algebraic and spectral properties,
   monotonicity, subadditivity, scaling, vanishing on constants, and exact witness on
   `firstCoordHarmonic`.

## Main declarations

* `MvPolynomial.sphericalTranslationLp`, `MvPolynomial.sphericalTranslationLp_coeFn`,
  `MvPolynomial.opNorm_sphericalTranslationLp_le`, `MvPolynomial.norm_sphericalTranslationLp_le`,
  `MvPolynomial.sphericalTranslationLp_zero`, `MvPolynomial.sphericalTranslationLp_neg`,
  `MvPolynomial.sphericalTranslationFun_of_mem_sphericalHarmonicSubmodule`,
  `MvPolynomial.sphericalTranslationLp_toLp_of_mem`,
  `MvPolynomial.zonalProjectionLp_sphericalTranslationLp`,
  `MvPolynomial.commute_sphericalTranslationLp`,
  `MvPolynomial.commute_sphericalTranslationLp_zonalConvLp`.
* `MvPolynomial.sphericalAngularIntegralFun`, `MvPolynomial.sphericalAngularIntegralFun_def`,
  `MvPolynomial.eLpNorm_sphericalAngularIntegralFun_le`,
  `MvPolynomial.memLp_sphericalAngularIntegralFun`,
  `MvPolynomial.sphericalAngularIntegralLp`,
  `MvPolynomial.sphericalAngularIntegralLp_coeFn`,
  `MvPolynomial.opNorm_sphericalAngularIntegralLp_le`,
  `MvPolynomial.norm_sphericalAngularIntegralLp_le`,
  `MvPolynomial.zonalProjectionLp_sphericalAngularIntegralLp`,
  `MvPolynomial.commute_sphericalAngularIntegralLp_sphericalTranslationLp`,
  `MvPolynomial.commute_sphericalAngularIntegralLp`,
  `MvPolynomial.sphericalAngularIntegralLp_eq_smul_zonalConvLp`.
* `MvPolynomial.sphericalDiffOp`, `MvPolynomial.sphericalDiffOp_def`,
  `MvPolynomial.sphericalDiffOp_zero`, `MvPolynomial.sphericalDiffOp_one`,
  `MvPolynomial.sphericalDiffOp_succ`, `MvPolynomial.sphericalDiffOp_at_zero`,
  `MvPolynomial.norm_sphericalDiffOp_le`,
  `MvPolynomial.zonalProjectionLp_sphericalDiffOp`, `MvPolynomial.commute_sphericalDiffOp`,
  `MvPolynomial.commute_sphericalAngularIntegralLp_sphericalDiffOp`,
  `MvPolynomial.sphericalDiffOp_eq_sum`, `MvPolynomial.sphericalDiffOp_toLp_of_mem`,
  `MvPolynomial.norm_sphericalDiffOp_firstCoordHarmonic`.
* `MvPolynomial.sphericalModulusOfSmoothness`, `MvPolynomial.sphericalModulusOfSmoothness_def`,
  `MvPolynomial.sphericalModulusOfSmoothness_of_nonpos`,
  `MvPolynomial.sphericalModulusOfSmoothness_nonneg`,
  `MvPolynomial.sphericalModulusOfSmoothness_mono`,
  `MvPolynomial.sphericalModulusOfSmoothness_le_two_pow_mul_norm`,
  `MvPolynomial.sphericalModulusOfSmoothness_le_iff`,
  `MvPolynomial.le_sphericalModulusOfSmoothness`,
  `MvPolynomial.sphericalModulusOfSmoothness_add_le`,
  `MvPolynomial.sphericalModulusOfSmoothness_smul`,
  `MvPolynomial.sphericalModulusOfSmoothness_of_mem_sphereConstLpSubmodule`.
-/

public section

open scoped RealInnerProductSpace ENNReal NNReal
open MeasureTheory Metric Set TauCeti TauCeti.Probability

namespace MvPolynomial

noncomputable section

local macro "𝔼 " n:term:arg : term => `(EuclideanSpace ℝ (Fin $n))
local macro "𝕊 " n:term:arg : term => `(sphere (0 : EuclideanSpace ℝ (Fin $n)) 1)
local macro "σₛ " n:term:arg : term =>
  `(MeasureTheory.Measure.toSphere (volume : Measure (EuclideanSpace ℝ (Fin $n))))

private lemma ae_uniformSphere_of_ae_toSphere {n : ℕ} (hn : 1 ≤ n) {P : (𝕊 n) → Prop}
    (h : ∀ᵐ x ∂(σₛ n), P x) : ∀ᵐ x ∂uniformSphereMeasure (𝔼 n), P x := by
  rw [toSphere_eq_smul_uniformSphereMeasure hn] at h
  exact (Measure.ae_ennreal_smul_measure_iff
    (ENNReal.ofReal_pos.mpr (sphereSurfaceArea_pos hn)).ne').mp h

private lemma integral_toSphere_eq_smul_uniformSphere {n : ℕ} (hn : 1 ≤ n) (f : (𝕊 n) → ℝ) :
    ∫ x : 𝕊 n, f x ∂(σₛ n) = sphereSurfaceArea n * ∫ x : 𝕊 n, f x ∂uniformSphereMeasure (𝔼 n) := by
  rw [toSphere_eq_smul_uniformSphereMeasure hn, integral_smul_measure,
    ENNReal.toReal_ofReal (sphereSurfaceArea_pos hn).le, smul_eq_mul]

section SphericalTranslationLp

/-- Spherical translation operator $S_\theta : L^p(\mathbb{S}^{n-1}) \to L^p(\mathbb{S}^{n-1})$
as a bounded linear contraction (`3 ≤ n`, `1 ≤ p ≤ ∞`). -/
def sphericalTranslationLp (n : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (hn : 3 ≤ n) (θ : ℝ) :
    Lp ℝ p (σₛ n) →L[ℝ] Lp ℝ p (σₛ n) :=
  LinearMap.mkContinuous
    { toFun := fun f ↦
        (memLp_sphericalTranslationFun (by omega) Fact.out θ (Lp.memLp f)).toLp
          (sphericalTranslationFun n θ f)
      map_add' := fun f g ↦ by
        have hn1 : 1 ≤ n := by omega
        have := nontrivial_euclideanSpace_of_one_le (by omega : 1 ≤ n - 1)
        have hgeo_m := measurable_geodesicPoint_fixed_theta hn1 θ
        have hqmp : QuasiMeasurePreserving (fun q : (𝕊 n) × (𝕊 (n - 1)) ↦
            geodesicPoint hn1 θ q.1 q.2)
            ((σₛ n).prod (uniformSphereMeasure (𝔼 (n - 1)))) (σₛ n) :=
          ⟨hgeo_m.aemeasurable, by rw [map_geodesicPoint_eq_toSphere (by omega) θ]⟩
        have h_ae_int (h : (𝕊 n) → ℝ) (hh : Integrable h (σₛ n)) :
            ∀ᵐ x ∂(σₛ n), Integrable (fun ξ : 𝕊 (n - 1) ↦ h (geodesicPoint hn1 θ x ξ))
              (uniformSphereMeasure (𝔼 (n - 1))) := by
          let h' : (𝕊 n) → ℝ := hh.aestronglyMeasurable.mk h
          have hh' : h =ᵐ[σₛ n] h' := hh.aestronglyMeasurable.ae_eq_mk
          have hh'_int : Integrable h' (σₛ n) := hh.congr hh'
          have hprod_int : Integrable (fun q : (𝕊 n) × (𝕊 (n - 1)) ↦
              h' (geodesicPoint hn1 θ q.1 q.2))
              ((σₛ n).prod (uniformSphereMeasure (𝔼 (n - 1)))) := by
            refine ⟨(hh.aestronglyMeasurable.stronglyMeasurable_mk.comp_measurable
              hgeo_m).aestronglyMeasurable, ?_⟩
            rw [HasFiniteIntegral,
              ← lintegral_map hh.aestronglyMeasurable.stronglyMeasurable_mk.eNorm hgeo_m,
              map_geodesicPoint_eq_toSphere (by omega) θ]
            exact hh'_int.2
          filter_upwards [hprod_int.prod_right_ae,
            Measure.ae_ae_of_ae_prod (hqmp.ae hh')] with x hx1 hx2
          exact hx1.congr (hx2.mono fun ξ hξ ↦ hξ.symm)
        have hadd_ae : sphericalTranslationFun n θ (⇑(f + g)) =ᵐ[σₛ n]
            sphericalTranslationFun n θ f + sphericalTranslationFun n θ g := by
          filter_upwards [Measure.ae_ae_of_ae_prod (hqmp.ae (Lp.coeFn_add f g)),
            h_ae_int f (integrable_toSphere_of_lp f),
            h_ae_int g (integrable_toSphere_of_lp g)] with x hxs hxf hxg
          dsimp only [Pi.add_apply]
          rw [sphericalTranslationFun_def hn1, sphericalTranslationFun_def hn1,
            sphericalTranslationFun_def hn1, ← integral_add hxf hxg]
          exact integral_congr_ae (hxs.mono fun ξ hξ ↦ by
            dsimp only [Pi.add_apply] at hξ ⊢; exact hξ)
        exact Lp.ext <| (MemLp.coeFn_toLp _).trans <| hadd_ae.trans <|
          ((MemLp.coeFn_toLp _).symm.add (MemLp.coeFn_toLp _).symm).trans
            (Lp.coeFn_add _ _).symm
      map_smul' := fun c f ↦ by
        have hn1 : 1 ≤ n := by omega
        have hgeo_m := measurable_geodesicPoint_fixed_theta hn1 θ
        have hqmp : QuasiMeasurePreserving (fun q : (𝕊 n) × (𝕊 (n - 1)) ↦
            geodesicPoint hn1 θ q.1 q.2)
            ((σₛ n).prod (uniformSphereMeasure (𝔼 (n - 1)))) (σₛ n) :=
          ⟨hgeo_m.aemeasurable, by rw [map_geodesicPoint_eq_toSphere (by omega) θ]⟩
        have hsmul_ae : sphericalTranslationFun n θ (⇑(c • f)) =ᵐ[σₛ n]
            c • sphericalTranslationFun n θ f := by
          filter_upwards [Measure.ae_ae_of_ae_prod (hqmp.ae (Lp.coeFn_smul c f))] with x hx
          dsimp only [Pi.smul_apply, smul_eq_mul]
          rw [sphericalTranslationFun_def hn1, sphericalTranslationFun_def hn1,
            ← integral_const_mul]
          exact integral_congr_ae (hx.mono fun ξ hξ ↦ by
            dsimp only [Pi.smul_apply, smul_eq_mul] at hξ ⊢; exact hξ)
        exact Lp.ext <| (MemLp.coeFn_toLp _).trans <| hsmul_ae.trans <|
          ((MemLp.coeFn_toLp _).symm.const_smul c).trans (Lp.coeFn_smul _ _).symm }
    1 fun f ↦ by
      change ‖(memLp_sphericalTranslationFun (by omega) Fact.out θ (Lp.memLp f)).toLp
        (sphericalTranslationFun n θ f)‖ ≤ 1 * ‖f‖
      rw [one_mul, Lp.norm_def, Lp.norm_def, ENNReal.toReal_le_toReal
        ((memLp_sphericalTranslationFun (by omega) Fact.out θ (Lp.memLp f)).ae_eq
          (MemLp.coeFn_toLp _).symm).ne (Lp.memLp f).ne]
      exact (eLpNorm_congr_ae (MemLp.coeFn_toLp _)).le.trans
        (eLpNorm_sphericalTranslationFun_le (by omega) Fact.out θ (Lp.aestronglyMeasurable f))

/-- Almost everywhere pointwise representation of `sphericalTranslationLp`. -/
theorem sphericalTranslationLp_coeFn {n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hn : 3 ≤ n) (θ : ℝ)
    (f : Lp ℝ p (σₛ n)) :
    (sphericalTranslationLp n p hn θ f : (𝕊 n) → ℝ) =ᵐ[σₛ n] sphericalTranslationFun n θ f :=
  MemLp.coeFn_toLp (memLp_sphericalTranslationFun (by omega) Fact.out θ (Lp.memLp f))

/-- Operator norm contraction bound `‖sphericalTranslationLp n p hn θ‖ ≤ 1`. -/
theorem opNorm_sphericalTranslationLp_le {n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hn : 3 ≤ n) (θ : ℝ) :
    ‖sphericalTranslationLp n p hn θ‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- Contraction bound `‖sphericalTranslationLp n p hn θ f‖ ≤ ‖f‖`. -/
theorem norm_sphericalTranslationLp_le {n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hn : 3 ≤ n) (θ : ℝ)
    (f : Lp ℝ p (σₛ n)) :
    ‖sphericalTranslationLp n p hn θ f‖ ≤ ‖f‖ :=
  (ContinuousLinearMap.le_opNorm _ f).trans
    (mul_le_of_le_one_left (norm_nonneg f) (opNorm_sphericalTranslationLp_le hn θ))

/-- Identity at `θ = 0`: `sphericalTranslationLp n p hn 0 = ContinuousLinearMap.id ℝ _`. -/
@[simp, grind =] theorem sphericalTranslationLp_zero {n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hn : 3 ≤ n) :
    sphericalTranslationLp n p hn 0 = ContinuousLinearMap.id ℝ (Lp ℝ p (σₛ n)) := by
  refine ContinuousLinearMap.ext fun f ↦ Lp.ext ((sphericalTranslationLp_coeFn hn 0 f).trans ?_)
  let g : (𝕊 n) → ℝ := (Lp.aestronglyMeasurable f).mk f
  have hfg : (f : (𝕊 n) → ℝ) =ᵐ[σₛ n] g := (Lp.aestronglyMeasurable f).ae_eq_mk
  have hgeo_m := measurable_geodesicPoint_fixed_theta (by omega : 1 ≤ n) 0
  have hqmp : QuasiMeasurePreserving (fun q : (𝕊 n) × (𝕊 (n - 1)) ↦
      geodesicPoint (by omega : 1 ≤ n) 0 q.1 q.2)
      ((σₛ n).prod (uniformSphereMeasure (𝔼 (n - 1)))) (σₛ n) :=
    ⟨hgeo_m.aemeasurable, by rw [map_geodesicPoint_eq_toSphere (by omega) 0]⟩
  have hSf_ae : sphericalTranslationFun n 0 f =ᵐ[σₛ n] sphericalTranslationFun n 0 g := by
    filter_upwards [Measure.ae_ae_of_ae_prod (hqmp.ae hfg)] with x hx
    rw [sphericalTranslationFun_def (by omega), sphericalTranslationFun_def (by omega)]
    exact integral_congr_ae (hx.mono fun ξ hξ ↦ hξ)
  refine hSf_ae.trans ?_
  filter_upwards [hfg] with x hx
  rw [sphericalTranslationFun_zero (by omega) g x]
  exact hx.symm

/-- Evenness in `θ`: `sphericalTranslationLp n p hn (-θ) = sphericalTranslationLp n p hn θ`. -/
@[simp, grind =] theorem sphericalTranslationLp_neg {n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hn : 3 ≤ n) (θ : ℝ) :
    sphericalTranslationLp n p hn (-θ) = sphericalTranslationLp n p hn θ := by
  refine ContinuousLinearMap.ext fun f ↦ Lp.ext ((sphericalTranslationLp_coeFn hn (-θ) f).trans ?_)
  let g : (𝕊 n) → ℝ := (Lp.aestronglyMeasurable f).mk f
  have hfg : (f : (𝕊 n) → ℝ) =ᵐ[σₛ n] g := (Lp.aestronglyMeasurable f).ae_eq_mk
  have hg_sm : StronglyMeasurable g := (Lp.aestronglyMeasurable f).stronglyMeasurable_mk
  have hae_eq (t : ℝ) : sphericalTranslationFun n t f =ᵐ[σₛ n] sphericalTranslationFun n t g := by
    have hqmp : QuasiMeasurePreserving (fun q : (𝕊 n) × (𝕊 (n - 1)) ↦
        geodesicPoint (by omega : 1 ≤ n) t q.1 q.2)
        ((σₛ n).prod (uniformSphereMeasure (𝔼 (n - 1)))) (σₛ n) :=
      ⟨(measurable_geodesicPoint_fixed_theta (by omega) t).aemeasurable,
        by rw [map_geodesicPoint_eq_toSphere (by omega) t]⟩
    filter_upwards [Measure.ae_ae_of_ae_prod (hqmp.ae hfg)] with x hx
    rw [sphericalTranslationFun_def (by omega), sphericalTranslationFun_def (by omega)]
    exact integral_congr_ae (hx.mono fun ξ hξ ↦ hξ)
  have hneg_ae : sphericalTranslationFun n (-θ) g =ᵐ[σₛ n] sphericalTranslationFun n θ g :=
    ae_of_all _ fun x ↦ sphericalTranslationFun_neg (by omega) θ hg_sm x
  exact (hae_eq (-θ)).trans <| hneg_ae.trans <|
    (hae_eq θ).symm.trans (sphericalTranslationLp_coeFn hn θ f).symm

/-- Pointwise eigenvalue identity on spherical harmonics: for any
`Y ∈ sphericalHarmonicSubmodule (Fin n) j`,
`sphericalTranslationFun n θ Y x = (sphericalLegendrePoly n j).eval (Real.cos θ) * Y x`
(`3 ≤ n`). -/
theorem sphericalTranslationFun_of_mem_sphericalHarmonicSubmodule {n j : ℕ} (hn : 3 ≤ n)
    (θ : ℝ) {Y : C(𝕊 n, ℝ)} (hY : Y ∈ sphericalHarmonicSubmodule (Fin n) j) (x : 𝕊 n) :
    sphericalTranslationFun n θ Y x =
      (sphericalLegendrePoly n j).eval (Real.cos θ) * Y x := by
  have hIcc : ∀ t ∈ Icc (0 : ℝ) Real.pi,
      sphericalTranslationFun n t Y x =
        (sphericalLegendrePoly n j).eval (Real.cos t) * Y x := by
    let h : ℝ → ℝ := fun t ↦
      sphericalTranslationFun n t Y x - (sphericalLegendrePoly n j).eval (Real.cos t) * Y x
    have hh : ContinuousOn h (Icc (0 : ℝ) Real.pi) :=
      (((continuous_sphericalTranslationFun_uncurry (by omega) Y.continuous).comp
        (continuous_id.prodMk continuous_const)).sub
          (((sphericalLegendrePoly n j).continuous.comp Real.continuous_cos).mul
            continuous_const)).continuousOn
    have hzero : ∀ K : ℝ → ℝ, ContinuousOn K (Icc (-1 : ℝ) 1) →
        ∫ t in (0 : ℝ)..Real.pi, h t * K (Real.cos t) * (Real.sin t) ^ (n - 2) = 0 :=
      fun K hK ↦ by
      have hK_cont : Continuous fun t : ℝ ↦ K (Real.cos t) :=
        hK.comp_continuous Real.continuous_cos fun t ↦ ⟨Real.neg_one_le_cos t, Real.cos_le_one t⟩
      have h1_cont : Continuous fun t : ℝ ↦
          sphericalTranslationFun n t Y x * K (Real.cos t) * (Real.sin t) ^ (n - 2) :=
        (((continuous_sphericalTranslationFun_uncurry (by omega) Y.continuous).comp
          (continuous_id.prodMk continuous_const)).mul hK_cont).mul
            (Real.continuous_sin.pow _)
      have h2_cont : Continuous fun t : ℝ ↦
          ((sphericalLegendrePoly n j).eval (Real.cos t) * Y x) * K (Real.cos t) *
            (Real.sin t) ^ (n - 2) :=
        ((((sphericalLegendrePoly n j).continuous.comp Real.continuous_cos).mul
          continuous_const).mul hK_cont).mul (Real.continuous_sin.pow _)
      have hfn : (fun t : ℝ ↦ h t * K (Real.cos t) * (Real.sin t) ^ (n - 2)) =
          fun t ↦ sphericalTranslationFun n t Y x * K (Real.cos t) * (Real.sin t) ^ (n - 2) -
            ((sphericalLegendrePoly n j).eval (Real.cos t) * Y x) * K (Real.cos t) *
              (Real.sin t) ^ (n - 2) :=
        funext fun t ↦ by dsimp only [h]; ring
      rw [hfn, intervalIntegral.integral_sub (h1_cont.intervalIntegrable 0 Real.pi)
        (h2_cont.intervalIntegrable 0 Real.pi)]
      have hF1 := integral_toSphere_mul_zonal_eq_intervalIntegral_sphericalTranslationFun
        (by omega : 2 ≤ n) x
        (Y.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)) hK
      have hF2 := integral_toSphere_funkHecke hn x hK ⟨Y, hY⟩
      have harea_pos : 0 < sphereSurfaceArea (n - 1) := sphereSurfaceArea_pos (by omega)
      have h2_eq : ∫ t in (0 : ℝ)..Real.pi,
            ((sphericalLegendrePoly n j).eval (Real.cos t) * Y x) * K (Real.cos t) *
              (Real.sin t) ^ (n - 2) =
          (sphereSurfaceArea (n - 1))⁻¹ *
            ∫ y : 𝕊 n, Y y * K ⟪(x : 𝔼 n), (y : 𝔼 n)⟫ ∂(σₛ n) := by
        have hpull : (fun t : ℝ ↦ ((sphericalLegendrePoly n j).eval (Real.cos t) * Y x) *
            K (Real.cos t) * (Real.sin t) ^ (n - 2)) =
            fun t ↦ (K (Real.cos t) * (sphericalLegendrePoly n j).eval (Real.cos t) *
              (Real.sin t) ^ (n - 2)) * Y x :=
          funext fun t ↦ by ring
        rw [hpull, intervalIntegral.integral_mul_const]
        have hcongr_y : ∫ y : 𝕊 n, Y y * K ⟪(x : 𝔼 n), (y : 𝔼 n)⟫ ∂(σₛ n) =
            ∫ y : 𝕊 n, K ⟪(x : 𝔼 n), (y : 𝔼 n)⟫ * Y y ∂(σₛ n) :=
          integral_congr_ae (ae_of_all _ fun y ↦ mul_comm _ _)
        rw [hcongr_y, hF2]
        field_simp [harea_pos.ne']
      rw [← hF1, h2_eq, sub_self]
    exact fun t ht ↦ sub_eq_zero.mp (eq_zero_of_integral_mul_cos_sin_pow_eq_zero hh hzero t ht)
  rw [sphericalTranslationFun_eq_arccos_cos (by omega) θ Y.continuous.stronglyMeasurable x]
  simpa only [Real.cos_arccos (Real.neg_one_le_cos θ) (Real.cos_le_one θ)] using
    hIcc (Real.arccos (Real.cos θ)) ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩

/-- Action of `sphericalTranslationLp` on a degree-`j` spherical harmonic embedded in $L^p$. -/
theorem sphericalTranslationLp_toLp_of_mem {n j : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hn : 3 ≤ n)
    (θ : ℝ) {Y : C(𝕊 n, ℝ)} (hY : Y ∈ sphericalHarmonicSubmodule (Fin n) j) :
    sphericalTranslationLp n p hn θ (ContinuousMap.toLp p (σₛ n) ℝ Y) =
      ((sphericalLegendrePoly n j).eval (Real.cos θ)) • ContinuousMap.toLp p (σₛ n) ℝ Y := by
  have hn1 : 1 ≤ n := by omega
  have hgeo_m := measurable_geodesicPoint_fixed_theta hn1 θ
  have hqmp : QuasiMeasurePreserving (fun q : (𝕊 n) × (𝕊 (n - 1)) ↦
      geodesicPoint hn1 θ q.1 q.2) ((σₛ n).prod (uniformSphereMeasure (𝔼 (n - 1)))) (σₛ n) :=
    ⟨hgeo_m.aemeasurable, by rw [map_geodesicPoint_eq_toSphere (by omega) θ]⟩
  have hS_ae : sphericalTranslationFun n θ (ContinuousMap.toLp p (σₛ n) ℝ Y) =ᵐ[σₛ n]
      sphericalTranslationFun n θ Y := by
    filter_upwards [Measure.ae_ae_of_ae_prod
      (hqmp.ae (ContinuousMap.coeFn_toLp (p := p) (σₛ n) (𝕜 := ℝ) Y))] with x hx
    rw [sphericalTranslationFun_def hn1, sphericalTranslationFun_def hn1]
    exact integral_congr_ae (hx.mono fun ξ hξ ↦ hξ)
  have heig_ae : sphericalTranslationFun n θ Y =ᵐ[σₛ n]
      ((sphericalLegendrePoly n j).eval (Real.cos θ)) • (Y : (𝕊 n) → ℝ) :=
    ae_of_all _ fun x ↦ sphericalTranslationFun_of_mem_sphericalHarmonicSubmodule hn θ hY x
  exact Lp.ext ((sphericalTranslationLp_coeFn hn θ _).trans <| hS_ae.trans <| heig_ae.trans <|
    ((Lp.coeFn_smul _ _).trans
      ((ContinuousMap.coeFn_toLp (p := p) (σₛ n) (𝕜 := ℝ) Y).const_smul _)).symm)

/-- **Harmonic eigenvalue identity on $L^p$** (`3 ≤ n`, `1 ≤ p ≤ ∞`):
`zonalProjectionLp n p hn j (sphericalTranslationLp n p hn θ f) =`
`((sphericalLegendrePoly n j).eval (Real.cos θ)) • zonalProjectionLp n p hn j f`. -/
theorem zonalProjectionLp_sphericalTranslationLp {n j : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hn : 3 ≤ n) (θ : ℝ) (f : Lp ℝ p (σₛ n)) :
    zonalProjectionLp n p hn j (sphericalTranslationLp n p hn θ f) =
      ((sphericalLegendrePoly n j).eval (Real.cos θ)) • zonalProjectionLp n p hn j f := by
  set lam_j : ℝ := (sphericalLegendrePoly n j).eval (Real.cos θ)
  have hf_int : Integrable f (σₛ n) := integrable_toSphere_of_lp f
  have hpt : (fun x : 𝕊 n ↦ ∫ y, (zonalHarmonic j x : C(𝕊 n, ℝ)) y *
        (sphericalTranslationLp n p hn θ f) y ∂uniformSphereMeasure (𝔼 n)) =ᵐ[σₛ n]
      lam_j • (fun x : 𝕊 n ↦ ∫ y, (zonalHarmonic j x : C(𝕊 n, ℝ)) y * f y
        ∂uniformSphereMeasure (𝔼 n)) := ae_of_all _ fun x ↦ by
    dsimp only [Pi.smul_apply, smul_eq_mul]
    have hpos := (sphereSurfaceArea_pos (n := n) (by omega)).ne'
    have hcongr1 : ∫ y, (zonalHarmonic j x : C(𝕊 n, ℝ)) y *
          (sphericalTranslationLp n p hn θ f) y ∂uniformSphereMeasure (𝔼 n) =
        ∫ y, sphericalTranslationFun n θ f y * (zonalHarmonic j x : C(𝕊 n, ℝ)) y
          ∂uniformSphereMeasure (𝔼 n) :=
      integral_congr_ae ((ae_uniformSphere_of_ae_toSphere (by omega)
        (sphericalTranslationLp_coeFn hn θ f)).mono fun y hy ↦ by
          dsimp only; rw [hy, mul_comm])
    have hcongr2 : ∫ y, (zonalHarmonic j x : C(𝕊 n, ℝ)) y * f y ∂uniformSphereMeasure (𝔼 n) =
        ∫ y, f y * (zonalHarmonic j x : C(𝕊 n, ℝ)) y ∂uniformSphereMeasure (𝔼 n) :=
      integral_congr_ae (ae_of_all _ fun y ↦ mul_comm _ _)
    obtain ⟨MZ, hMZ⟩ := isCompact_univ.exists_bound_of_continuousOn
      (zonalHarmonic j x : C(𝕊 n, ℝ)).continuous.continuousOn
    have hsym := integral_sphericalTranslationFun_mul_eq (by omega : 2 ≤ n) θ hf_int
      (zonalHarmonic j x : C(𝕊 n, ℝ)).continuous.aestronglyMeasurable
      ⟨MZ, ae_of_all _ fun y ↦ hMZ y (mem_univ _)⟩
    rw [integral_toSphere_eq_smul_uniformSphere (by omega),
      integral_toSphere_eq_smul_uniformSphere (by omega)] at hsym
    have hsym_unif := mul_left_cancel₀ hpos hsym
    have hZ_eig : ∀ y : 𝕊 n, sphericalTranslationFun n θ (zonalHarmonic j x : C(𝕊 n, ℝ)) y =
        lam_j * (zonalHarmonic j x : C(𝕊 n, ℝ)) y := fun y ↦
      sphericalTranslationFun_of_mem_sphericalHarmonicSubmodule hn θ (zonalHarmonic j x).2 y
    rw [hcongr1, hcongr2, hsym_unif]
    have hpull : (fun y : 𝕊 n ↦
          f y * sphericalTranslationFun n θ (zonalHarmonic j x : C(𝕊 n, ℝ)) y) =
        fun y ↦ lam_j * (f y * (zonalHarmonic j x : C(𝕊 n, ℝ)) y) :=
      funext fun y ↦ by rw [hZ_eig y]; ring
    rw [hpull, integral_const_mul]
  exact Lp.ext ((coeFn_zonalProjectionLp hn j _).trans <| hpt.trans
    ((Lp.coeFn_smul lam_j _).trans ((coeFn_zonalProjectionLp hn j f).const_smul lam_j)).symm)

/-- Commutativity of spherical translations on $L^p$:
`S_{θ₁} (S_{θ₂} f) = S_{θ₂} (S_{θ₁} f)`. -/
theorem commute_sphericalTranslationLp {n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hn : 3 ≤ n)
    (θ₁ θ₂ : ℝ) (f : Lp ℝ p (σₛ n)) :
    sphericalTranslationLp n p hn θ₁ (sphericalTranslationLp n p hn θ₂ f) =
      sphericalTranslationLp n p hn θ₂ (sphericalTranslationLp n p hn θ₁ f) := by
  refine sub_eq_zero.mp <| eq_zero_of_forall_zonalProjectionLp_eq_zero hn fun j ↦ ?_
  rw [map_sub, zonalProjectionLp_sphericalTranslationLp, zonalProjectionLp_sphericalTranslationLp,
    zonalProjectionLp_sphericalTranslationLp, zonalProjectionLp_sphericalTranslationLp,
    smul_smul, smul_smul, mul_comm, sub_self]

/-- Commutativity of `sphericalTranslationLp` with `zonalConvLp`. -/
theorem commute_sphericalTranslationLp_zonalConvLp {n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hn : 3 ≤ n)
    (θ : ℝ) {g : ℝ → ℝ} (hg : ContinuousOn g (Icc (-1 : ℝ) 1)) (f : Lp ℝ p (σₛ n)) :
    sphericalTranslationLp n p hn θ (zonalConvLp n p (by omega) g hg f) =
      zonalConvLp n p (by omega) g hg (sphericalTranslationLp n p hn θ f) := by
  refine sub_eq_zero.mp <| eq_zero_of_forall_zonalProjectionLp_eq_zero hn fun j ↦ ?_
  rw [map_sub, zonalProjectionLp_sphericalTranslationLp, zonalProjectionLp_zonalConvLp,
    zonalProjectionLp_zonalConvLp, zonalProjectionLp_sphericalTranslationLp,
    smul_smul, smul_smul, mul_comm, sub_self]

end SphericalTranslationLp

section AngularIntegralOperator

/-- Weighted angular integral operator $\int_0^\pi w(\theta) S_\theta f(x)\,d\theta$. -/
@[expose] def sphericalAngularIntegralFun (n : ℕ) (w : ℝ → ℝ) (f : (𝕊 n) → ℝ) (x : 𝕊 n) : ℝ :=
  ∫ θ in (0 : ℝ)..Real.pi, w θ * sphericalTranslationFun n θ f x

/-- Definitional unfolding of `MvPolynomial.sphericalAngularIntegralFun`. -/
theorem sphericalAngularIntegralFun_def (n : ℕ) (w : ℝ → ℝ) (f : (𝕊 n) → ℝ) (x : 𝕊 n) :
    sphericalAngularIntegralFun n w f x =
      ∫ θ in (0 : ℝ)..Real.pi, w θ * sphericalTranslationFun n θ f x := rfl

/-- Helper: joint strong measurability of `(θ, x) ↦ w θ * S_θ g x` when `g` is strongly
measurable and `w` is interval-integrable on `[0, π]`. -/
private lemma aestronglyMeasurable_angular_prod {n : ℕ} (hn : 1 ≤ n) {w : ℝ → ℝ}
    (hw : IntervalIntegrable w volume 0 Real.pi) {g : (𝕊 n) → ℝ} (hg : StronglyMeasurable g) :
    AEStronglyMeasurable (fun q : ℝ × (𝕊 n) ↦ w q.1 * sphericalTranslationFun n q.1 g q.2)
      ((volume.restrict (Ioc (0 : ℝ) Real.pi)).prod (σₛ n)) := by
  have hw_ae : AEStronglyMeasurable w (volume.restrict (Ioc (0 : ℝ) Real.pi)) :=
    hw.1.aestronglyMeasurable
  have hS_sm : StronglyMeasurable fun q : ℝ × (𝕊 n) ↦ sphericalTranslationFun n q.1 g q.2 :=
    stronglyMeasurable_sphericalTranslationFun_uncurry hn hg
  exact (hw_ae.comp_quasiMeasurePreserving
    (Measure.quasiMeasurePreserving_fst (μ := volume.restrict (Ioc (0 : ℝ) Real.pi))
      (ν := σₛ n))).mul hS_sm.aestronglyMeasurable

/-- Helper: for any null set `E` on `𝕊 n`, for a.e. `x` and a.e. `θ ∈ (0, π)`,
for a.e. `ξ ∈ 𝕊 (n - 1)` we have `geodesicPoint hn1 θ x ξ ∉ E`. -/
private lemma ae_ae_ae_geodesicPoint_notMem {n : ℕ} (hn : 2 ≤ n) {E : Set (𝕊 n)}
    (hEm : MeasurableSet E) (hE0 : (σₛ n) E = 0) :
    ∀ᵐ x ∂(σₛ n), ∀ᵐ θ ∂(volume.restrict (Ioc (0 : ℝ) Real.pi)),
      ∀ᵐ ξ ∂uniformSphereMeasure (𝔼 (n - 1)),
        geodesicPoint (by omega : 1 ≤ n) θ x ξ ∉ E := by
  have hn1 : 1 ≤ n := by omega
  have := nontrivial_euclideanSpace_of_one_le (by omega : 1 ≤ n - 1)
  let ν : Measure ℝ := volume.restrict (Ioc (0 : ℝ) Real.pi)
  let slice : ℝ → (𝕊 n) → ℝ≥0∞ := fun θ x ↦
    ∫⁻ ξ : 𝕊 (n - 1), E.indicator (1 : (𝕊 n) → ℝ≥0∞) (geodesicPoint hn1 θ x ξ)
      ∂uniformSphereMeasure (𝔼 (n - 1))
  have hm_slice : Measurable (Function.uncurry slice) :=
    ((measurable_const.indicator hEm).comp
      (measurable_geodesicPoint_uncurry hn1)).lintegral_prod_right'
  have hθ_zero : ∀ θ : ℝ, ∫⁻ x : 𝕊 n, slice θ x ∂(σₛ n) = 0 := fun θ ↦ by
    have hmθ : Measurable fun p : (𝕊 n) × (𝕊 (n - 1)) ↦
        E.indicator (1 : (𝕊 n) → ℝ≥0∞) (geodesicPoint hn1 θ p.1 p.2) :=
      (measurable_const.indicator hEm).comp (measurable_geodesicPoint_fixed_theta hn1 θ)
    have hmap := lintegral_map (μ := (σₛ n).prod (uniformSphereMeasure (𝔼 (n - 1))))
      (f := E.indicator (1 : (𝕊 n) → ℝ≥0∞)) (measurable_const.indicator hEm)
      (measurable_geodesicPoint_fixed_theta hn1 θ)
    rw [map_geodesicPoint_eq_toSphere hn θ, lintegral_indicator_one hEm, hE0] at hmap
    rw [← lintegral_prod _ hmθ.aemeasurable, ← hmap]
  have hswap0 : ∫⁻ x : 𝕊 n, ∫⁻ θ : ℝ, slice θ x ∂ν ∂(σₛ n) = 0 := by
    rw [← lintegral_lintegral_swap hm_slice.aemeasurable]
    simp_rw [hθ_zero]; simp
  have hae_x : ∀ᵐ x ∂(σₛ n), ∫⁻ θ : ℝ, slice θ x ∂ν = 0 :=
    (lintegral_eq_zero_iff (hm_slice.comp measurable_swap).lintegral_prod_right').mp hswap0
  filter_upwards [hae_x] with x hx
  have hae_θ := (lintegral_eq_zero_iff
    (hm_slice.comp (measurable_id.prodMk measurable_const))).mp hx
  filter_upwards [hae_θ] with θ hθ
  have hξ_ae := (lintegral_eq_zero_iff ((measurable_const.indicator hEm).comp
    (continuous_geodesicPoint_right hn1 θ x).measurable)).mp hθ
  filter_upwards [hξ_ae] with ξ hξ hmem
  simp [Set.indicator_of_mem hmem] at hξ

/-- Helper: a.e. equality `S_θ f x = S_θ g x` for a.e. `(θ, x)` in `(Ioc 0 π) × 𝕊 n` when
`f =ᵐ[σₛ n] g`. -/
private lemma sphericalTranslationFun_ae_eq_prod {n : ℕ} (hn : 2 ≤ n) {f g : (𝕊 n) → ℝ}
    (hfg : f =ᵐ[σₛ n] g) :
    ∀ᵐ x ∂(σₛ n), ∀ᵐ θ ∂(volume.restrict (Ioc (0 : ℝ) Real.pi)),
      sphericalTranslationFun n θ f x = sphericalTranslationFun n θ g x := by
  have hn1 : 1 ≤ n := by omega
  obtain ⟨E, hNE, hEm, hE0⟩ := exists_measurable_superset_of_null (ae_iff.mp hfg)
  filter_upwards [ae_ae_ae_geodesicPoint_notMem hn hEm hE0] with x hx
  filter_upwards [hx] with θ hθ
  rw [sphericalTranslationFun_def hn1, sphericalTranslationFun_def hn1]
  refine integral_congr_ae (hθ.mono fun ξ hξ ↦ ?_)
  by_contra hne
  exact hξ (hNE hne)

/-- Helper: strong measurability of `(x, θ) ↦ sphericalTranslationFun n θ g x`. -/
private lemma stronglyMeasurable_sphericalTranslationFun_swap {n : ℕ} (hn : 1 ≤ n)
    {g : (𝕊 n) → ℝ} (hg_sm : StronglyMeasurable g) :
    StronglyMeasurable fun q : (𝕊 n) × ℝ ↦ sphericalTranslationFun n q.2 g q.1 := by
  have hS : StronglyMeasurable fun p : ℝ × (𝕊 n) ↦ sphericalTranslationFun n p.1 g p.2 :=
    stronglyMeasurable_sphericalTranslationFun_uncurry hn hg_sm
  exact StronglyMeasurable.comp_measurable (f := fun p : ℝ × (𝕊 n) ↦
    sphericalTranslationFun n p.1 g p.2) (g := Prod.swap) hS measurable_swap

/-- Helper: strong measurability of `sphericalAngularIntegralFun n w g` when `g` is strongly
measurable and `w` is interval-integrable on `[0, π]`. -/
private lemma stronglyMeasurable_sphericalAngularIntegralFun {n : ℕ} (hn : 1 ≤ n) {w : ℝ → ℝ}
    (hw : IntervalIntegrable w volume 0 Real.pi) {g : (𝕊 n) → ℝ} (hg_sm : StronglyMeasurable g) :
    StronglyMeasurable (sphericalAngularIntegralFun n w g) := by
  let ν : Measure ℝ := volume.restrict (Ioc (0 : ℝ) Real.pi)
  let w' : ℝ → ℝ := hw.1.aestronglyMeasurable.mk w
  have hw' : w =ᵐ[ν] w' := hw.1.aestronglyMeasurable.ae_eq_mk
  have hw'_sm : StronglyMeasurable w' := hw.1.aestronglyMeasurable.stronglyMeasurable_mk
  have hsm_prod : StronglyMeasurable fun q : (𝕊 n) × ℝ ↦
      w' q.2 * sphericalTranslationFun n q.2 g q.1 :=
    (hw'_sm.comp_measurable measurable_snd).mul
      (stronglyMeasurable_sphericalTranslationFun_swap hn hg_sm)
  have hsm_int : StronglyMeasurable fun x : 𝕊 n ↦
      ∫ θ : ℝ, w' θ * sphericalTranslationFun n θ g x ∂ν :=
    hsm_prod.integral_prod_right'
  have hcongr : sphericalAngularIntegralFun n w g =
      fun x : 𝕊 n ↦ ∫ θ : ℝ, w' θ * sphericalTranslationFun n θ g x ∂ν := funext fun x ↦ by
    rw [sphericalAngularIntegralFun_def, intervalIntegral.integral_of_le Real.pi_pos.le]
    exact integral_congr_ae (hw'.mono fun θ hθ ↦ by dsimp only; rw [hθ])
  rw [hcongr]
  exact hsm_int

/-- Helper: joint integrability of `(θ, x) ↦ w θ * S_θ g x` when `g ∈ L^1(σₛ n)`. -/
private lemma integrable_angular_prod {n : ℕ} (hn : 2 ≤ n) {w : ℝ → ℝ}
    (hw : IntervalIntegrable w volume 0 Real.pi) {g : (𝕊 n) → ℝ} (hg_sm : StronglyMeasurable g)
    (hg_int : Integrable g (σₛ n)) :
    Integrable (fun q : ℝ × (𝕊 n) ↦ w q.1 * sphericalTranslationFun n q.1 g q.2)
      ((volume.restrict (Ioc (0 : ℝ) Real.pi)).prod (σₛ n)) := by
  let ν : Measure ℝ := volume.restrict (Ioc (0 : ℝ) Real.pi)
  have hprod_ae := aestronglyMeasurable_angular_prod (by omega) hw hg_sm
  refine ⟨hprod_ae, ?_⟩
  rw [HasFiniteIntegral, lintegral_prod _ hprod_ae.eNorm]
  have hL1 : ∀ θ : ℝ, ∫⁻ x : 𝕊 n, ‖sphericalTranslationFun n θ g x‖ₑ ∂(σₛ n) ≤
      ∫⁻ y : 𝕊 n, ‖g y‖ₑ ∂(σₛ n) := fun θ ↦ by
    have hcon := eLpNorm_sphericalTranslationFun_le hn (p := 1) le_rfl θ hg_sm.aestronglyMeasurable
    rw [eLpNorm_one_eq_lintegral_eNorm
        (aestronglyMeasurable_sphericalTranslationFun hn θ hg_sm.aestronglyMeasurable),
      eLpNorm_one_eq_lintegral_eNorm hg_sm.aestronglyMeasurable] at hcon
    exact hcon
  have hinner : ∀ θ : ℝ, ∫⁻ x : 𝕊 n, ‖w θ * sphericalTranslationFun n θ g x‖ₑ ∂(σₛ n) =
      ‖w θ‖ₑ * ∫⁻ x : 𝕊 n, ‖sphericalTranslationFun n θ g x‖ₑ ∂(σₛ n) := fun θ ↦ by
    simp only [eNorm_mul]
    exact lintegral_const_mul'' _
      (aestronglyMeasurable_sphericalTranslationFun hn θ hg_sm.aestronglyMeasurable).eNorm
  simp_rw [hinner]
  calc ∫⁻ θ : ℝ, ‖w θ‖ₑ * ∫⁻ x : 𝕊 n, ‖sphericalTranslationFun n θ g x‖ₑ ∂(σₛ n) ∂ν
      ≤ ∫⁻ θ : ℝ, ‖w θ‖ₑ * (∫⁻ y : 𝕊 n, ‖g y‖ₑ ∂(σₛ n)) ∂ν :=
        lintegral_mono fun θ ↦ mul_le_mul_of_nonneg_left (hL1 θ) zero_le
    _ = (∫⁻ θ : ℝ, ‖w θ‖ₑ ∂ν) * ∫⁻ y : 𝕊 n, ‖g y‖ₑ ∂(σₛ n) :=
        lintegral_mul_const'' _ hw.1.aestronglyMeasurable.eNorm
    _ < ∞ := ENNReal.mul_lt_top hw.1.2 hg_int.2

/-- Helper: `L^∞` bound for `sphericalAngularIntegralFun` on a strongly measurable function. -/
private lemma eLpNorm_top_sphericalAngularIntegralFun_le {n : ℕ} (hn : 2 ≤ n) {w : ℝ → ℝ}
    (hw : IntervalIntegrable w volume 0 Real.pi) {g : (𝕊 n) → ℝ} (hg_sm : StronglyMeasurable g) :
    eLpNorm (sphericalAngularIntegralFun n w g) ∞ (σₛ n) ≤
      (∫⁻ θ : ℝ, ‖w θ‖ₑ ∂volume.restrict (Ioc (0 : ℝ) Real.pi)) * eLpNorm g ∞ (σₛ n) := by
  have hn1 : 1 ≤ n := by omega
  have := nontrivial_euclideanSpace_of_one_le (by omega : 1 ≤ n - 1)
  let ν : Measure ℝ := volume.restrict (Ioc (0 : ℝ) Real.pi)
  have hsm_ang := stronglyMeasurable_sphericalAngularIntegralFun hn1 hw hg_sm
  rw [eLpNorm_exponent_top hsm_ang.aestronglyMeasurable,
    eLpNorm_exponent_top hg_sm.aestronglyMeasurable, eLpNormEssSup, eLpNormEssSup]
  set C : ℝ≥0∞ := essSup (fun y : 𝕊 n ↦ ‖g y‖ₑ) (σₛ n)
  have hle_g : ∀ᵐ y ∂(σₛ n), ‖g y‖ₑ ≤ C := ae_le_essSup (f := fun y : 𝕊 n ↦ ‖g y‖ₑ)
  obtain ⟨E, hNE, hEm, hE0⟩ := exists_measurable_superset_of_null (ae_iff.mp hle_g)
  have hbd_ae : ∀ᵐ x ∂(σₛ n), ∀ᵐ θ ∂ν, ‖sphericalTranslationFun n θ g x‖ₑ ≤ C := by
    filter_upwards [ae_ae_ae_geodesicPoint_notMem hn hEm hE0] with x hx
    filter_upwards [hx] with θ hθ
    rw [sphericalTranslationFun_def hn1]
    calc ‖∫ ξ : 𝕊 (n - 1), g (geodesicPoint hn1 θ x ξ) ∂uniformSphereMeasure (𝔼 (n - 1))‖ₑ
        ≤ ∫⁻ ξ : 𝕊 (n - 1), ‖g (geodesicPoint hn1 θ x ξ)‖ₑ ∂uniformSphereMeasure (𝔼 (n - 1)) :=
          eNorm_integral_le_lintegral_eNorm _
      _ ≤ ∫⁻ _ : 𝕊 (n - 1), C ∂uniformSphereMeasure (𝔼 (n - 1)) := by
          refine lintegral_mono_ae (hθ.mono fun ξ hξ ↦ ?_)
          by_contra hgt
          exact hξ (hNE hgt)
      _ = C := by simp
  refine essSup_le_of_ae_le _ ?_
  filter_upwards [hbd_ae] with x hx
  rw [sphericalAngularIntegralFun_def, intervalIntegral.integral_of_le Real.pi_pos.le]
  calc ‖∫ θ : ℝ, w θ * sphericalTranslationFun n θ g x ∂ν‖ₑ
      ≤ ∫⁻ θ : ℝ, ‖w θ * sphericalTranslationFun n θ g x‖ₑ ∂ν :=
        eNorm_integral_le_lintegral_eNorm _
    _ ≤ ∫⁻ θ : ℝ, ‖w θ‖ₑ * C ∂ν := by
        refine lintegral_mono_ae (hx.mono fun θ hθ ↦ ?_)
        rw [eNorm_mul]
        exact mul_le_mul_of_nonneg_left hθ zero_le
    _ = (∫⁻ θ : ℝ, ‖w θ‖ₑ ∂ν) * C := lintegral_mul_const'' _ hw.1.aestronglyMeasurable.eNorm

/-- Helper: `L^p` bound (`1 ≤ p < ∞`) for `sphericalAngularIntegralFun` on a strongly measurable
function. -/
private lemma eLpNorm_finite_sphericalAngularIntegralFun_le {n : ℕ} (hn : 2 ≤ n) {p : ℝ≥0∞}
    (hp : 1 ≤ p) (hpinf : p ≠ ∞) {w : ℝ → ℝ} (hw : IntervalIntegrable w volume 0 Real.pi)
    {g : (𝕊 n) → ℝ} (hg_sm : StronglyMeasurable g) :
    eLpNorm (sphericalAngularIntegralFun n w g) p (σₛ n) ≤
      (∫⁻ θ : ℝ, ‖w θ‖ₑ ∂volume.restrict (Ioc (0 : ℝ) Real.pi)) * eLpNorm g p (σₛ n) := by
  have hn1 : 1 ≤ n := by omega
  let ν : Measure ℝ := volume.restrict (Ioc (0 : ℝ) Real.pi)
  have hp0 : p ≠ 0 := (lt_of_lt_of_le zero_lt_one hp).ne'
  have hsm_ang := stronglyMeasurable_sphericalAngularIntegralFun hn1 hw hg_sm
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hpinf hsm_ang.aestronglyMeasurable,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hpinf hg_sm.aestronglyMeasurable]
  have hpr_ge : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono hpinf hp
  have hpr_pos : 0 < p.toReal := lt_of_lt_of_le zero_lt_one hpr_ge
  let F : (𝕊 n) → ℝ → ℝ≥0∞ := fun x θ ↦ ‖w θ‖ₑ * ‖sphericalTranslationFun n θ g x‖ₑ
  have hF_ae : AEMeasurable (Function.uncurry F) ((σₛ n).prod ν) := by
    have hw_ae : AEStronglyMeasurable (fun q : (𝕊 n) × ℝ ↦ w q.2) ((σₛ n).prod ν) :=
      hw.1.aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd
    have hS_ae : AEStronglyMeasurable (fun q : (𝕊 n) × ℝ ↦ sphericalTranslationFun n q.2 g q.1)
        ((σₛ n).prod ν) :=
      (stronglyMeasurable_sphericalTranslationFun_swap hn1 hg_sm).aestronglyMeasurable
    exact (hw_ae.mul hS_ae).eNorm.congr (ae_of_all _ fun q ↦ by
      simp [F, Function.uncurry, eNorm_mul])
  have hpt : ∀ x : 𝕊 n, ‖sphericalAngularIntegralFun n w g x‖ₑ ^ p.toReal ≤
      (∫⁻ θ : ℝ, F x θ ∂ν) ^ p.toReal := fun x ↦ by
    rw [sphericalAngularIntegralFun_def, intervalIntegral.integral_of_le Real.pi_pos.le]
    refine ENNReal.rpow_le_rpow ((eNorm_integral_le_lintegral_eNorm _).trans ?_) hpr_pos.le
    exact lintegral_mono fun θ ↦ by simp [F, eNorm_mul]
  have hmink := TauCeti.lintegral_Lp_lintegral_le hF_ae hpr_ge
  have hL : ∀ θ : ℝ, (∫⁻ x : 𝕊 n, F x θ ^ p.toReal ∂(σₛ n)) ^ (1 / p.toReal) ≤
      ‖w θ‖ₑ * (∫⁻ y : 𝕊 n, ‖g y‖ₑ ^ p.toReal ∂(σₛ n)) ^ (1 / p.toReal) := fun θ ↦ by
    have hSθ := aestronglyMeasurable_sphericalTranslationFun hn θ hg_sm.aestronglyMeasurable
    have hcongr : ∫⁻ x : 𝕊 n, F x θ ^ p.toReal ∂(σₛ n) =
        ‖w θ‖ₑ ^ p.toReal * ∫⁻ x : 𝕊 n, ‖sphericalTranslationFun n θ g x‖ₑ ^ p.toReal ∂(σₛ n) := by
      simp_rw [F, ENNReal.mul_rpow_of_nonneg _ _ hpr_pos.le]
      exact lintegral_const_mul'' _ (hSθ.eNorm.pow_const p.toReal)
    rw [hcongr, ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
      ← ENNReal.rpow_mul, mul_one_div_cancel hpr_pos.ne', ENNReal.rpow_one]
    have hcon := eLpNorm_sphericalTranslationFun_le hn hp θ hg_sm.aestronglyMeasurable
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hpinf hSθ,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hpinf hg_sm.aestronglyMeasurable] at hcon
    exact mul_le_mul_of_nonneg_left hcon zero_le
  calc (∫⁻ x : 𝕊 n, ‖sphericalAngularIntegralFun n w g x‖ₑ ^ p.toReal ∂(σₛ n)) ^ (1 / p.toReal)
      ≤ (∫⁻ x : 𝕊 n, (∫⁻ θ : ℝ, F x θ ∂ν) ^ p.toReal ∂(σₛ n)) ^ (1 / p.toReal) :=
        ENNReal.rpow_le_rpow (lintegral_mono hpt) (by positivity)
    _ ≤ ∫⁻ θ : ℝ, (∫⁻ x : 𝕊 n, F x θ ^ p.toReal ∂(σₛ n)) ^ (1 / p.toReal) ∂ν := hmink
    _ ≤ ∫⁻ θ : ℝ, ‖w θ‖ₑ * (∫⁻ y : 𝕊 n, ‖g y‖ₑ ^ p.toReal ∂(σₛ n)) ^ (1 / p.toReal) ∂ν :=
        lintegral_mono hL
    _ = (∫⁻ θ : ℝ, ‖w θ‖ₑ ∂ν) * (∫⁻ y : 𝕊 n, ‖g y‖ₑ ^ p.toReal ∂(σₛ n)) ^ (1 / p.toReal) :=
        lintegral_mul_const'' _ hw.1.aestronglyMeasurable.eNorm

/-- $L^p$ norm bound for `sphericalAngularIntegralFun` for ALL `1 ≤ p ≤ ∞` (`2 ≤ n`). -/
theorem eLpNorm_sphericalAngularIntegralFun_le {n : ℕ} (hn : 2 ≤ n) {p : ℝ≥0∞} (hp : 1 ≤ p)
    {w : ℝ → ℝ} (hw : IntervalIntegrable w volume 0 Real.pi) {f : (𝕊 n) → ℝ}
    (hf : MemLp f p (σₛ n)) :
    eLpNorm (sphericalAngularIntegralFun n w f) p (σₛ n) ≤
      ENNReal.ofReal (∫ θ in (0 : ℝ)..Real.pi, |w θ|) * eLpNorm f p (σₛ n) := by
  let ν : Measure ℝ := volume.restrict (Ioc (0 : ℝ) Real.pi)
  let g : (𝕊 n) → ℝ := hf.aestronglyMeasurable.mk f
  have hg_sm : StronglyMeasurable g := hf.aestronglyMeasurable.stronglyMeasurable_mk
  have hfg : f =ᵐ[σₛ n] g := hf.aestronglyMeasurable.ae_eq_mk
  have hS_eq_ae : sphericalAngularIntegralFun n w f =ᵐ[σₛ n]
      sphericalAngularIntegralFun n w g := by
    filter_upwards [sphericalTranslationFun_ae_eq_prod hn hfg] with x hx
    rw [sphericalAngularIntegralFun_def, sphericalAngularIntegralFun_def,
      intervalIntegral.integral_of_le Real.pi_pos.le,
      intervalIntegral.integral_of_le Real.pi_pos.le]
    exact integral_congr_ae (hx.mono fun θ hθ ↦ by dsimp only; rw [hθ])
  rw [eLpNorm_congr_ae hS_eq_ae, eLpNorm_congr_ae hfg]
  have hw_abs : ENNReal.ofReal (∫ θ in (0 : ℝ)..Real.pi, |w θ|) = ∫⁻ θ : ℝ, ‖w θ‖ₑ ∂ν := by
    rw [intervalIntegral.integral_of_le Real.pi_pos.le]
    have hnorm : (fun θ : ℝ ↦ |w θ|) = fun θ ↦ ‖w θ‖ := funext fun θ ↦ (Real.norm_eq_abs _).symm
    rw [hnorm, ofReal_integral_eq_lintegral_ofReal hw.1.norm (ae_of_all _ fun θ ↦ norm_nonneg _)]
    exact lintegral_congr fun θ ↦ ofReal_norm (w θ)
  rw [hw_abs]
  by_cases hpinf : p = ∞
  · subst hpinf
    exact eLpNorm_top_sphericalAngularIntegralFun_le hn hw hg_sm
  · exact eLpNorm_finite_sphericalAngularIntegralFun_le hn hp hpinf hw hg_sm

/-- `MemLp` preservation for `sphericalAngularIntegralFun` (`2 ≤ n`, `1 ≤ p ≤ ∞`). -/
theorem memLp_sphericalAngularIntegralFun {n : ℕ} (hn : 2 ≤ n) {p : ℝ≥0∞} (hp : 1 ≤ p)
    {w : ℝ → ℝ} (hw : IntervalIntegrable w volume 0 Real.pi) {f : (𝕊 n) → ℝ}
    (hf : MemLp f p (σₛ n)) :
    MemLp (sphericalAngularIntegralFun n w f) p (σₛ n) :=
  (eLpNorm_sphericalAngularIntegralFun_le hn hp hw hf).trans_lt
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf)

/-- Helper: for integrable strongly measurable `h`, for a.e. `x` and a.e. `θ ∈ (0, π)`,
`ξ ↦ h (geodesicPoint hn1 θ x ξ)` is integrable on `uniformSphereMeasure`. -/
private lemma ae_ae_integrable_geodesicPoint {n : ℕ} (hn : 2 ≤ n) {h : (𝕊 n) → ℝ}
    (hh_sm : StronglyMeasurable h) (hh_int : Integrable h (σₛ n)) :
    ∀ᵐ x ∂(σₛ n), ∀ᵐ θ ∂(volume.restrict (Ioc (0 : ℝ) Real.pi)),
      Integrable (fun ξ : 𝕊 (n - 1) ↦ h (geodesicPoint (by omega : 1 ≤ n) θ x ξ))
        (uniformSphereMeasure (𝔼 (n - 1))) := by
  have hn1 : 1 ≤ n := by omega
  have := nontrivial_euclideanSpace_of_one_le (by omega : 1 ≤ n - 1)
  let ν : Measure ℝ := volume.restrict (Ioc (0 : ℝ) Real.pi)
  let slice : ℝ → (𝕊 n) → ℝ≥0∞ := fun θ x ↦
    ∫⁻ ξ : 𝕊 (n - 1), ‖h (geodesicPoint hn1 θ x ξ)‖ₑ ∂uniformSphereMeasure (𝔼 (n - 1))
  have hm_slice : Measurable (Function.uncurry slice) :=
    (hh_sm.comp_measurable (measurable_geodesicPoint_uncurry hn1)).eNorm.lintegral_prod_right'
  have hθ_eq : ∀ θ : ℝ, ∫⁻ x : 𝕊 n, slice θ x ∂(σₛ n) = ∫⁻ y : 𝕊 n, ‖h y‖ₑ ∂(σₛ n) := fun θ ↦ by
    have hgeo_θ := measurable_geodesicPoint_fixed_theta hn1 θ
    have hmθ : Measurable fun p : (𝕊 n) × (𝕊 (n - 1)) ↦ ‖h (geodesicPoint hn1 θ p.1 p.2)‖ₑ :=
      (hh_sm.comp_measurable hgeo_θ).eNorm
    have hmap := lintegral_map (μ := (σₛ n).prod (uniformSphereMeasure (𝔼 (n - 1))))
      (f := fun y : 𝕊 n ↦ ‖h y‖ₑ) hh_sm.eNorm hgeo_θ
    rw [map_geodesicPoint_eq_toSphere hn θ] at hmap
    rw [← lintegral_prod _ hmθ.aemeasurable, ← hmap]
  have hfin : ∫⁻ x : 𝕊 n, ∫⁻ θ : ℝ, slice θ x ∂ν ∂(σₛ n) ≠ ∞ := by
    rw [← lintegral_lintegral_swap hm_slice.aemeasurable]
    simp_rw [hθ_eq]
    rw [lintegral_const]
    have hν_lt : ν univ < ∞ := by
      simp only [ν, Measure.restrict_apply_univ, Real.volume_Ioc]
      exact ENNReal.ofReal_lt_top
    exact (ENNReal.mul_lt_top hh_int.2 hν_lt).ne
  have hae_x := ae_lt_top (hm_slice.comp measurable_swap).lintegral_prod_right' hfin
  filter_upwards [hae_x] with x hx
  have hae_θ := ae_lt_top (hm_slice.comp (measurable_id.prodMk measurable_const)) hx.ne
  filter_upwards [hae_θ] with θ hθ
  exact ⟨(hh_sm.comp_measurable
    (continuous_geodesicPoint_right hn1 θ x).measurable).aestronglyMeasurable, hθ⟩

/-- Helper: for integrable strongly measurable `g`, for a.e. `x`,
`θ ↦ w θ * S_θ g x` is integrable on `volume.restrict (Ioc 0 π)`. -/
private lemma ae_integrable_angular_slice {n : ℕ} (hn : 2 ≤ n) {w : ℝ → ℝ}
    (hw : IntervalIntegrable w volume 0 Real.pi) {g : (𝕊 n) → ℝ} (hg_sm : StronglyMeasurable g)
    (hg_int : Integrable g (σₛ n)) :
    ∀ᵐ x ∂(σₛ n), Integrable (fun θ : ℝ ↦ w θ * sphericalTranslationFun n θ g x)
      (volume.restrict (Ioc (0 : ℝ) Real.pi)) := by
  let ν : Measure ℝ := volume.restrict (Ioc (0 : ℝ) Real.pi)
  have hprod := integrable_angular_prod hn hw hg_sm hg_int
  have hsm_sw : AEStronglyMeasurable
      (fun q : (𝕊 n) × ℝ ↦ w q.2 * sphericalTranslationFun n q.2 g q.1) ((σₛ n).prod ν) :=
    (hw.1.aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd).mul
      (stronglyMeasurable_sphericalTranslationFun_swap (by omega) hg_sm).aestronglyMeasurable
  have hswap : Integrable (fun q : (𝕊 n) × ℝ ↦ w q.2 * sphericalTranslationFun n q.2 g q.1)
      ((σₛ n).prod ν) := by
    refine ⟨hsm_sw, ?_⟩
    rw [HasFiniteIntegral, lintegral_prod _ hsm_sw.eNorm,
      ← lintegral_lintegral_swap hprod.aestronglyMeasurable.eNorm,
      ← lintegral_prod _ hprod.aestronglyMeasurable.eNorm]
    exact hprod.2
  exact hswap.prod_right_ae

/-- Helper: `sphericalAngularIntegralFun` acts linearly a.e. on `Lp ℝ p (σₛ n)` (`2 ≤ n`). -/
private lemma sphericalAngularIntegralFun_add_ae {n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hn : 2 ≤ n)
    {w : ℝ → ℝ} (hw : IntervalIntegrable w volume 0 Real.pi) (f₁ f₂ : Lp ℝ p (σₛ n)) :
    sphericalAngularIntegralFun n w (⇑(f₁ + f₂)) =ᵐ[σₛ n]
      sphericalAngularIntegralFun n w f₁ + sphericalAngularIntegralFun n w f₂ := by
  have hn1 : 1 ≤ n := by omega
  let ν : Measure ℝ := volume.restrict (Ioc (0 : ℝ) Real.pi)
  let g₁ : (𝕊 n) → ℝ := (Lp.aestronglyMeasurable f₁).mk f₁
  let g₂ : (𝕊 n) → ℝ := (Lp.aestronglyMeasurable f₂).mk f₂
  have hg₁_sm : StronglyMeasurable g₁ := (Lp.aestronglyMeasurable f₁).stronglyMeasurable_mk
  have hg₂_sm : StronglyMeasurable g₂ := (Lp.aestronglyMeasurable f₂).stronglyMeasurable_mk
  have hfg₁ : (f₁ : (𝕊 n) → ℝ) =ᵐ[σₛ n] g₁ := (Lp.aestronglyMeasurable f₁).ae_eq_mk
  have hfg₂ : (f₂ : (𝕊 n) → ℝ) =ᵐ[σₛ n] g₂ := (Lp.aestronglyMeasurable f₂).ae_eq_mk
  have hg₁_int : Integrable g₁ (σₛ n) := (integrable_toSphere_of_lp f₁).congr hfg₁
  have hg₂_int : Integrable g₂ (σₛ n) := (integrable_toSphere_of_lp f₂).congr hfg₂
  have hsum : (⇑(f₁ + f₂) : (𝕊 n) → ℝ) =ᵐ[σₛ n] g₁ + g₂ :=
    (Lp.coeFn_add f₁ f₂).trans (hfg₁.add hfg₂)
  filter_upwards [sphericalTranslationFun_ae_eq_prod hn hsum,
    sphericalTranslationFun_ae_eq_prod hn hfg₁,
    sphericalTranslationFun_ae_eq_prod hn hfg₂,
    ae_integrable_angular_slice hn hw hg₁_sm hg₁_int,
    ae_integrable_angular_slice hn hw hg₂_sm hg₂_int,
    ae_ae_integrable_geodesicPoint hn hg₁_sm hg₁_int,
    ae_ae_integrable_geodesicPoint hn hg₂_sm hg₂_int] with
    x hsum_x hg1_x hg2_x hi1 hi2 hSg1 hSg2
  dsimp only [Pi.add_apply]
  rw [sphericalAngularIntegralFun_def, sphericalAngularIntegralFun_def,
    sphericalAngularIntegralFun_def, intervalIntegral.integral_of_le Real.pi_pos.le,
    intervalIntegral.integral_of_le Real.pi_pos.le,
    intervalIntegral.integral_of_le Real.pi_pos.le]
  have hcongr1 : ∫ θ : ℝ, w θ * sphericalTranslationFun n θ f₁ x ∂ν =
      ∫ θ : ℝ, w θ * sphericalTranslationFun n θ g₁ x ∂ν :=
    integral_congr_ae (hg1_x.mono fun θ hθ ↦ by dsimp only; rw [hθ])
  have hcongr2 : ∫ θ : ℝ, w θ * sphericalTranslationFun n θ f₂ x ∂ν =
      ∫ θ : ℝ, w θ * sphericalTranslationFun n θ g₂ x ∂ν :=
    integral_congr_ae (hg2_x.mono fun θ hθ ↦ by dsimp only; rw [hθ])
  rw [hcongr1, hcongr2, ← integral_add hi1 hi2]
  refine integral_congr_ae ?_
  filter_upwards [hsum_x, hSg1, hSg2] with θ hθs h1θ h2θ
  change w θ * sphericalTranslationFun n θ (⇑(f₁ + f₂)) x =
    w θ * sphericalTranslationFun n θ g₁ x + w θ * sphericalTranslationFun n θ g₂ x
  rw [hθs, sphericalTranslationFun_def hn1, sphericalTranslationFun_def hn1,
    sphericalTranslationFun_def hn1]
  have hadd_ξ : ∫ ξ : 𝕊 (n - 1), (g₁ + g₂) (geodesicPoint hn1 θ x ξ)
      ∂uniformSphereMeasure (𝔼 (n - 1)) =
      (∫ ξ : 𝕊 (n - 1), g₁ (geodesicPoint hn1 θ x ξ) ∂uniformSphereMeasure (𝔼 (n - 1))) +
      ∫ ξ : 𝕊 (n - 1), g₂ (geodesicPoint hn1 θ x ξ) ∂uniformSphereMeasure (𝔼 (n - 1)) :=
    integral_add h1θ h2θ
  rw [hadd_ξ, mul_add]

/-- Helper: `sphericalAngularIntegralFun` scales linearly a.e. on `Lp ℝ p (σₛ n)` (`2 ≤ n`). -/
private lemma sphericalAngularIntegralFun_smul_ae {n : ℕ} {p : ℝ≥0∞} (hn : 2 ≤ n)
    {w : ℝ → ℝ} (c : ℝ) (f : Lp ℝ p (σₛ n)) :
    sphericalAngularIntegralFun n w (⇑(c • f)) =ᵐ[σₛ n]
      c • sphericalAngularIntegralFun n w f := by
  have hn1 : 1 ≤ n := by omega
  filter_upwards [sphericalTranslationFun_ae_eq_prod hn (Lp.coeFn_smul c f)] with x hx
  dsimp only [Pi.smul_apply, smul_eq_mul]
  rw [sphericalAngularIntegralFun_def, sphericalAngularIntegralFun_def,
    intervalIntegral.integral_of_le Real.pi_pos.le,
    intervalIntegral.integral_of_le Real.pi_pos.le, ← integral_const_mul]
  refine integral_congr_ae (hx.mono fun θ hθ ↦ ?_)
  dsimp only
  rw [hθ, sphericalTranslationFun_def hn1, sphericalTranslationFun_def hn1]
  have hsc : (fun ξ : 𝕊 (n - 1) ↦ (c • ⇑f) (geodesicPoint hn1 θ x ξ)) =
      fun ξ ↦ c * f (geodesicPoint hn1 θ x ξ) := rfl
  rw [hsc, integral_const_mul]; ring

/-- Helper: nonnegativity of `∫ θ in 0..π, |w θ|`. -/
private lemma integral_abs_nonneg (w : ℝ → ℝ) : 0 ≤ ∫ θ in (0 : ℝ)..Real.pi, |w θ| := by
  rw [intervalIntegral.integral_of_le Real.pi_pos.le]
  exact integral_nonneg fun _ ↦ abs_nonneg _

/-- Weighted angular integral operator
$\int_0^\pi w(\theta) S_\theta f\,d\theta : L^p(\mathbb{S}^{n-1}) \to L^p(\mathbb{S}^{n-1})$
as a bounded linear operator (`3 ≤ n`, `1 ≤ p ≤ ∞`). -/
def sphericalAngularIntegralLp (n : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (hn : 3 ≤ n) (w : ℝ → ℝ)
    (hw : IntervalIntegrable w volume 0 Real.pi) :
    Lp ℝ p (σₛ n) →L[ℝ] Lp ℝ p (σₛ n) :=
  LinearMap.mkContinuous
    { toFun := fun f ↦
        (memLp_sphericalAngularIntegralFun (by omega) Fact.out hw (Lp.memLp f)).toLp
          (sphericalAngularIntegralFun n w f)
      map_add' := fun f₁ f₂ ↦ Lp.ext <|
        (MemLp.coeFn_toLp _).trans <|
          (sphericalAngularIntegralFun_add_ae (by omega) hw f₁ f₂).trans <|
            ((MemLp.coeFn_toLp _).symm.add (MemLp.coeFn_toLp _).symm).trans
              (Lp.coeFn_add _ _).symm
      map_smul' := fun c f ↦ Lp.ext <|
        (MemLp.coeFn_toLp _).trans <|
          (sphericalAngularIntegralFun_smul_ae (by omega) c f).trans <|
            ((MemLp.coeFn_toLp _).symm.const_smul c).trans (Lp.coeFn_smul _ _).symm }
    (∫ θ in (0 : ℝ)..Real.pi, |w θ|) fun f ↦ by
      change ‖(memLp_sphericalAngularIntegralFun (by omega) Fact.out hw (Lp.memLp f)).toLp
        (sphericalAngularIntegralFun n w f)‖ ≤ (∫ θ in (0 : ℝ)..Real.pi, |w θ|) * ‖f‖
      rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae (MemLp.coeFn_toLp _)]
      refine (ENNReal.toReal_mono
        (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (Lp.eLpNorm_lt_top f)).ne
        (eLpNorm_sphericalAngularIntegralFun_le (by omega) Fact.out hw (Lp.memLp f))).trans_eq ?_
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (integral_abs_nonneg w)]

/-- Almost everywhere pointwise representation of `sphericalAngularIntegralLp`. -/
theorem sphericalAngularIntegralLp_coeFn {n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hn : 3 ≤ n)
    {w : ℝ → ℝ} (hw : IntervalIntegrable w volume 0 Real.pi) (f : Lp ℝ p (σₛ n)) :
    (sphericalAngularIntegralLp n p hn w hw f : (𝕊 n) → ℝ) =ᵐ[σₛ n]
      sphericalAngularIntegralFun n w f :=
  MemLp.coeFn_toLp (memLp_sphericalAngularIntegralFun (by omega) Fact.out hw (Lp.memLp f))

/-- Minkowski operator norm bound
`‖sphericalAngularIntegralLp n p hn w hw‖ ≤ ∫ θ in 0..π, |w θ|`. -/
theorem opNorm_sphericalAngularIntegralLp_le {n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hn : 3 ≤ n)
    {w : ℝ → ℝ} (hw : IntervalIntegrable w volume 0 Real.pi) :
    ‖sphericalAngularIntegralLp n p hn w hw‖ ≤ ∫ θ in (0 : ℝ)..Real.pi, |w θ| :=
  LinearMap.mkContinuous_norm_le _ (integral_abs_nonneg w) _

/-- Minkowski $L^p$ norm bound
`‖sphericalAngularIntegralLp n p hn w hw f‖ ≤ (∫ θ in 0..π, |w θ|) * ‖f‖`. -/
theorem norm_sphericalAngularIntegralLp_le {n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hn : 3 ≤ n)
    {w : ℝ → ℝ} (hw : IntervalIntegrable w volume 0 Real.pi) (f : Lp ℝ p (σₛ n)) :
    ‖sphericalAngularIntegralLp n p hn w hw f‖ ≤
      (∫ θ in (0 : ℝ)..Real.pi, |w θ|) * ‖f‖ :=
  (ContinuousLinearMap.le_opNorm _ f).trans
    (mul_le_mul_of_nonneg_right (opNorm_sphericalAngularIntegralLp_le hn hw) (norm_nonneg f))

/-- **Spectral multiplier formula for `sphericalAngularIntegralLp`** (`3 ≤ n`, `1 ≤ p ≤ ∞`):
`Y_j (∫_0^π w(θ) S_θ f dθ) = (∫_0^π w(θ) P_j^n(cos θ) dθ) • Y_j f`. -/
theorem zonalProjectionLp_sphericalAngularIntegralLp {n j : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hn : 3 ≤ n) {w : ℝ → ℝ} (hw : IntervalIntegrable w volume 0 Real.pi) (f : Lp ℝ p (σₛ n)) :
    zonalProjectionLp n p hn j (sphericalAngularIntegralLp n p hn w hw f) =
      (∫ θ in (0 : ℝ)..Real.pi, w θ * (sphericalLegendrePoly n j).eval (Real.cos θ)) •
        zonalProjectionLp n p hn j f := by
  set mu_j : ℝ := ∫ θ in (0 : ℝ)..Real.pi, w θ * (sphericalLegendrePoly n j).eval (Real.cos θ)
  let ν : Measure ℝ := volume.restrict (Ioc (0 : ℝ) Real.pi)
  let g : (𝕊 n) → ℝ := (Lp.aestronglyMeasurable f).mk f
  have hg_sm : StronglyMeasurable g := (Lp.aestronglyMeasurable f).stronglyMeasurable_mk
  have hfg : (f : (𝕊 n) → ℝ) =ᵐ[σₛ n] g := (Lp.aestronglyMeasurable f).ae_eq_mk
  have hg_int : Integrable g (σₛ n) := (integrable_toSphere_of_lp f).congr hfg
  have hang_ae : (sphericalAngularIntegralLp n p hn w hw f : (𝕊 n) → ℝ) =ᵐ[σₛ n]
      sphericalAngularIntegralFun n w g := by
    refine (sphericalAngularIntegralLp_coeFn hn hw f).trans ?_
    filter_upwards [sphericalTranslationFun_ae_eq_prod (by omega) hfg] with x hx
    rw [sphericalAngularIntegralFun_def, sphericalAngularIntegralFun_def,
      intervalIntegral.integral_of_le Real.pi_pos.le,
      intervalIntegral.integral_of_le Real.pi_pos.le]
    exact integral_congr_ae (hx.mono fun θ hθ ↦ by dsimp only; rw [hθ])
  have hint_prod := integrable_angular_prod (by omega) hw hg_sm hg_int
  have hpos := (sphereSurfaceArea_pos (n := n) (by omega)).ne'
  have hpt : (fun x : 𝕊 n ↦ ∫ y, (zonalHarmonic j x : C(𝕊 n, ℝ)) y *
        (sphericalAngularIntegralLp n p hn w hw f) y ∂uniformSphereMeasure (𝔼 n)) =ᵐ[σₛ n]
      mu_j • (fun x : 𝕊 n ↦ ∫ y, (zonalHarmonic j x : C(𝕊 n, ℝ)) y * f y
        ∂uniformSphereMeasure (𝔼 n)) := ae_of_all _ fun x ↦ by
    dsimp only [Pi.smul_apply, smul_eq_mul]
    let Z : C(𝕊 n, ℝ) := zonalHarmonic j x
    obtain ⟨MZ, hMZ⟩ := isCompact_univ.exists_bound_of_continuousOn Z.continuous.continuousOn
    have hLHS : ∫ y : 𝕊 n, Z y * (sphericalAngularIntegralLp n p hn w hw f) y
          ∂uniformSphereMeasure (𝔼 n) =
        (sphereSurfaceArea n)⁻¹ *
          ∫ y : 𝕊 n, sphericalAngularIntegralFun n w g y * Z y ∂(σₛ n) := by
      have hc : ∫ y : 𝕊 n, Z y * (sphericalAngularIntegralLp n p hn w hw f) y
            ∂uniformSphereMeasure (𝔼 n) =
          ∫ y : 𝕊 n, sphericalAngularIntegralFun n w g y * Z y ∂uniformSphereMeasure (𝔼 n) :=
        integral_congr_ae ((ae_uniformSphere_of_ae_toSphere (by omega) hang_ae).mono fun y hy ↦ by
          dsimp only; rw [hy, mul_comm])
      rw [hc, integral_toSphere_eq_smul_uniformSphere (by omega), inv_mul_cancel_left₀ hpos]
    have hRHS : ∫ y : 𝕊 n, Z y * f y ∂uniformSphereMeasure (𝔼 n) =
        (sphereSurfaceArea n)⁻¹ * ∫ y : 𝕊 n, g y * Z y ∂(σₛ n) := by
      have hc : ∫ y : 𝕊 n, Z y * f y ∂uniformSphereMeasure (𝔼 n) =
          ∫ y : 𝕊 n, g y * Z y ∂uniformSphereMeasure (𝔼 n) :=
        integral_congr_ae ((ae_uniformSphere_of_ae_toSphere (by omega) hfg).mono fun y hy ↦ by
          dsimp only; rw [hy, mul_comm])
      rw [hc, integral_toSphere_eq_smul_uniformSphere (by omega), inv_mul_cancel_left₀ hpos]
    rw [hLHS, hRHS]
    have hprod_Z : Integrable (fun q : ℝ × (𝕊 n) ↦
        (w q.1 * sphericalTranslationFun n q.1 g q.2) * Z q.2) (ν.prod (σₛ n)) := by
      refine (hint_prod.norm.mul_const (max MZ 0)).mono'
        (hint_prod.aestronglyMeasurable.mul
          (Z.continuous.stronglyMeasurable.comp_measurable measurable_snd).aestronglyMeasurable)
        (ae_of_all _ fun q ↦ ?_)
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left ((hMZ q.2 (mem_univ _)).trans (le_max_left _ _))
        (norm_nonneg _)
    have hswap : ∫ y : 𝕊 n, sphericalAngularIntegralFun n w g y * Z y ∂(σₛ n) =
        ∫ θ : ℝ, (∫ y : 𝕊 n, (w θ * sphericalTranslationFun n θ g y) * Z y ∂(σₛ n)) ∂ν := by
      have heq_y : ∀ y : 𝕊 n, sphericalAngularIntegralFun n w g y * Z y =
          ∫ θ : ℝ, (w θ * sphericalTranslationFun n θ g y) * Z y ∂ν := fun y ↦ by
        rw [sphericalAngularIntegralFun_def, intervalIntegral.integral_of_le Real.pi_pos.le,
          integral_mul_const]
      simp_rw [heq_y]
      exact (integral_integral_swap hprod_Z).symm
    have hinner : ∀ θ : ℝ, ∫ y : 𝕊 n, (w θ * sphericalTranslationFun n θ g y) * Z y ∂(σₛ n) =
        (w θ * (sphericalLegendrePoly n j).eval (Real.cos θ)) * ∫ y : 𝕊 n, g y * Z y ∂(σₛ n) :=
      fun θ ↦ by
      have hpull1 : (fun y : 𝕊 n ↦ (w θ * sphericalTranslationFun n θ g y) * Z y) =
          fun y ↦ w θ * (sphericalTranslationFun n θ g y * Z y) := funext fun _ ↦ by ring
      rw [hpull1, integral_const_mul,
        integral_sphericalTranslationFun_mul_eq (by omega) θ hg_int
          Z.continuous.aestronglyMeasurable ⟨MZ, ae_of_all _ fun y ↦ hMZ y (mem_univ _)⟩]
      have heig : (fun y : 𝕊 n ↦ g y * sphericalTranslationFun n θ Z y) =
          fun y ↦ (sphericalLegendrePoly n j).eval (Real.cos θ) * (g y * Z y) := funext fun y ↦ by
        rw [sphericalTranslationFun_of_mem_sphericalHarmonicSubmodule hn θ (zonalHarmonic j x).2 y]
        ring
      rw [heig, integral_const_mul]; ring
    rw [hswap]
    simp_rw [hinner]
    rw [integral_mul_const, ← intervalIntegral.integral_of_le Real.pi_pos.le]
    dsimp only [mu_j]; ring
  exact Lp.ext ((coeFn_zonalProjectionLp hn j _).trans <| hpt.trans
    ((Lp.coeFn_smul mu_j _).trans ((coeFn_zonalProjectionLp hn j f).const_smul mu_j)).symm)

/-- Commutativity of `sphericalAngularIntegralLp` with `sphericalTranslationLp`. -/
theorem commute_sphericalAngularIntegralLp_sphericalTranslationLp {n : ℕ} {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (hn : 3 ≤ n) {w : ℝ → ℝ} (hw : IntervalIntegrable w volume 0 Real.pi) (θ : ℝ) :
    Commute (sphericalAngularIntegralLp n p hn w hw) (sphericalTranslationLp n p hn θ) := by
  refine ContinuousLinearMap.ext fun f ↦ sub_eq_zero.mp <|
    eq_zero_of_forall_zonalProjectionLp_eq_zero hn fun j ↦ ?_
  change zonalProjectionLp n p hn j
    (sphericalAngularIntegralLp n p hn w hw (sphericalTranslationLp n p hn θ f) -
      sphericalTranslationLp n p hn θ (sphericalAngularIntegralLp n p hn w hw f)) = 0
  rw [map_sub, zonalProjectionLp_sphericalAngularIntegralLp,
    zonalProjectionLp_sphericalTranslationLp, zonalProjectionLp_sphericalTranslationLp,
    zonalProjectionLp_sphericalAngularIntegralLp, smul_smul, smul_smul, mul_comm, sub_self]

/-- Mutual commutativity of two `sphericalAngularIntegralLp` operators. -/
theorem commute_sphericalAngularIntegralLp {n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hn : 3 ≤ n)
    {w₁ w₂ : ℝ → ℝ} (hw₁ : IntervalIntegrable w₁ volume 0 Real.pi)
    (hw₂ : IntervalIntegrable w₂ volume 0 Real.pi) :
    Commute (sphericalAngularIntegralLp n p hn w₁ hw₁)
      (sphericalAngularIntegralLp n p hn w₂ hw₂) := by
  refine ContinuousLinearMap.ext fun f ↦ sub_eq_zero.mp <|
    eq_zero_of_forall_zonalProjectionLp_eq_zero hn fun j ↦ ?_
  change zonalProjectionLp n p hn j
    (sphericalAngularIntegralLp n p hn w₁ hw₁ (sphericalAngularIntegralLp n p hn w₂ hw₂ f) -
      sphericalAngularIntegralLp n p hn w₂ hw₂ (sphericalAngularIntegralLp n p hn w₁ hw₁ f)) = 0
  rw [map_sub, zonalProjectionLp_sphericalAngularIntegralLp,
    zonalProjectionLp_sphericalAngularIntegralLp, zonalProjectionLp_sphericalAngularIntegralLp,
    zonalProjectionLp_sphericalAngularIntegralLp, smul_smul, smul_smul, mul_comm, sub_self]

/-- Exact bridge between `sphericalAngularIntegralLp` and `zonalConvLp` (`3 ≤ n`, `1 ≤ p ≤ ∞`):
for any continuous profile `g` on `[-1, 1]`, the angular integral with weight
`θ ↦ g (cos θ) * sin θ ^ (n - 2)` equals `(sphereSurfaceArea (n - 1))⁻¹ • zonalConvLp ... g`. -/
theorem sphericalAngularIntegralLp_eq_smul_zonalConvLp {n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hn : 3 ≤ n) {g : ℝ → ℝ} (hg : ContinuousOn g (Icc (-1 : ℝ) 1)) :
    sphericalAngularIntegralLp n p hn
      (fun θ ↦ g (Real.cos θ) * (Real.sin θ) ^ (n - 2))
      (((hg.comp_continuous Real.continuous_cos
        fun θ ↦ ⟨Real.neg_one_le_cos θ, Real.cos_le_one θ⟩).mul
          (Real.continuous_sin.pow _)).intervalIntegrable (μ := volume) 0 Real.pi) =
      (sphereSurfaceArea (n - 1))⁻¹ • zonalConvLp n p (by omega) g hg := by
  set hw : IntervalIntegrable (fun θ ↦ g (Real.cos θ) * (Real.sin θ) ^ (n - 2)) volume 0 Real.pi :=
    ((hg.comp_continuous Real.continuous_cos
      fun θ ↦ ⟨Real.neg_one_le_cos θ, Real.cos_le_one θ⟩).mul
        (Real.continuous_sin.pow _)).intervalIntegrable (μ := volume) 0 Real.pi
  refine ContinuousLinearMap.ext fun f ↦ sub_eq_zero.mp <|
    eq_zero_of_forall_zonalProjectionLp_eq_zero hn fun j ↦ ?_
  have harea : sphereSurfaceArea (n - 1) ≠ 0 := (sphereSurfaceArea_pos (by omega)).ne'
  rw [map_sub, smul_apply, map_smul,
    zonalProjectionLp_sphericalAngularIntegralLp hn hw f,
    zonalProjectionLp_zonalConvLp hn hg f, smul_smul, inv_mul_cancel_left₀ harea]
  have hcongr : ∫ θ in (0 : ℝ)..Real.pi,
      (g (Real.cos θ) * (Real.sin θ) ^ (n - 2)) *
        (sphericalLegendrePoly n j).eval (Real.cos θ) =
      ∫ θ in (0 : ℝ)..Real.pi,
        g (Real.cos θ) * (sphericalLegendrePoly n j).eval (Real.cos θ) *
          (Real.sin θ) ^ (n - 2) :=
    intervalIntegral.integral_congr fun θ _ ↦ by ring
  rw [hcongr, sub_self]

end AngularIntegralOperator

section SphericalDiffOp

/-- Iterated spherical difference operator
$\Delta_\theta^r = (S_\theta - I)^r : L^p(\mathbb{S}^{n-1}) \to L^p(\mathbb{S}^{n-1})$
(`3 ≤ n`, `1 ≤ p ≤ ∞`). -/
@[expose] def sphericalDiffOp (n : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (hn : 3 ≤ n) (r : ℕ) (θ : ℝ) :
    Lp ℝ p (σₛ n) →L[ℝ] Lp ℝ p (σₛ n) :=
  (sphericalTranslationLp n p hn θ - ContinuousLinearMap.id ℝ (Lp ℝ p (σₛ n))) ^ r

/-- Definitional unfolding of `MvPolynomial.sphericalDiffOp`. -/
theorem sphericalDiffOp_def (n : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (hn : 3 ≤ n) (r : ℕ) (θ : ℝ) :
    sphericalDiffOp n p hn r θ =
      (sphericalTranslationLp n p hn θ - ContinuousLinearMap.id ℝ (Lp ℝ p (σₛ n))) ^ r := rfl

/-- Order `0` spherical difference is the identity operator. -/
@[simp, grind =] theorem sphericalDiffOp_zero {n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hn : 3 ≤ n)
    (θ : ℝ) :
    sphericalDiffOp n p hn 0 θ = ContinuousLinearMap.id ℝ (Lp ℝ p (σₛ n)) := by
  rw [sphericalDiffOp_def, pow_zero, ContinuousLinearMap.one_def]

/-- Order `1` spherical difference is `S_θ - I`. -/
@[simp, grind =] theorem sphericalDiffOp_one {n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hn : 3 ≤ n)
    (θ : ℝ) :
    sphericalDiffOp n p hn 1 θ =
      sphericalTranslationLp n p hn θ - ContinuousLinearMap.id ℝ (Lp ℝ p (σₛ n)) := by
  rw [sphericalDiffOp_def, pow_one]

/-- Inductive composition rule $\Delta_\theta^{r+1} = (S_\theta - I) \circ \Delta_\theta^r$. -/
theorem sphericalDiffOp_succ {n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hn : 3 ≤ n) (r : ℕ) (θ : ℝ) :
    sphericalDiffOp n p hn (r + 1) θ =
      (sphericalTranslationLp n p hn θ - ContinuousLinearMap.id ℝ (Lp ℝ p (σₛ n))).comp
        (sphericalDiffOp n p hn r θ) := by
  rw [sphericalDiffOp_def, sphericalDiffOp_def, pow_succ', ContinuousLinearMap.mul_def]

/-- At `θ = 0` and order `r ≥ 1`, `sphericalDiffOp n p hn r 0 = 0`. -/
@[simp] theorem sphericalDiffOp_at_zero {n r : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hn : 3 ≤ n)
    (hr : 1 ≤ r) :
    sphericalDiffOp n p hn r 0 = 0 := by
  rw [sphericalDiffOp_def, sphericalTranslationLp_zero hn, sub_self, zero_pow (by omega)]

/-- Uniform operator norm bound `‖sphericalDiffOp n p hn r θ f‖ ≤ (2 : ℝ) ^ r * ‖f‖`. -/
theorem norm_sphericalDiffOp_le {n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hn : 3 ≤ n) (r : ℕ) (θ : ℝ)
    (f : Lp ℝ p (σₛ n)) :
    ‖sphericalDiffOp n p hn r θ f‖ ≤ (2 : ℝ) ^ r * ‖f‖ := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [sphericalDiffOp_succ, ContinuousLinearMap.comp_apply, sub_apply,
      ContinuousLinearMap.id_apply]
    calc ‖sphericalTranslationLp n p hn θ (sphericalDiffOp n p hn r θ f) -
            sphericalDiffOp n p hn r θ f‖
        ≤ ‖sphericalTranslationLp n p hn θ (sphericalDiffOp n p hn r θ f)‖ +
            ‖sphericalDiffOp n p hn r θ f‖ := norm_sub_le _ _
      _ ≤ ‖sphericalDiffOp n p hn r θ f‖ + ‖sphericalDiffOp n p hn r θ f‖ :=
          add_le_add_left (norm_sphericalTranslationLp_le hn θ _) _
      _ = 2 * ‖sphericalDiffOp n p hn r θ f‖ := (two_mul _).symm
      _ ≤ 2 * ((2 : ℝ) ^ r * ‖f‖) := mul_le_mul_of_nonneg_left ih zero_le_two
      _ = (2 : ℝ) ^ (r + 1) * ‖f‖ := by rw [pow_succ']; ring

/-- **Spectral multiplier formula for `sphericalDiffOp`** (`3 ≤ n`, `1 ≤ p ≤ ∞`):
`Y_j (Δ_θ^r f) = (P_j^n(cos θ) - 1)^r • Y_j f`. -/
theorem zonalProjectionLp_sphericalDiffOp {n j : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hn : 3 ≤ n)
    (r : ℕ) (θ : ℝ) (f : Lp ℝ p (σₛ n)) :
    zonalProjectionLp n p hn j (sphericalDiffOp n p hn r θ f) =
      ((sphericalLegendrePoly n j).eval (Real.cos θ) - 1) ^ r • zonalProjectionLp n p hn j f := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [sphericalDiffOp_succ, ContinuousLinearMap.comp_apply, sub_apply,
      ContinuousLinearMap.id_apply, map_sub, zonalProjectionLp_sphericalTranslationLp, ih,
      smul_smul, ← sub_smul]
    congr 1; rw [pow_succ]; ring

/-- Mutual commutativity of `sphericalDiffOp` operators for any orders `r₁, r₂` and angles
`θ₁, θ₂`. -/
theorem commute_sphericalDiffOp {n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hn : 3 ≤ n) (r₁ r₂ : ℕ)
    (θ₁ θ₂ : ℝ) :
    Commute (sphericalDiffOp n p hn r₁ θ₁) (sphericalDiffOp n p hn r₂ θ₂) := by
  refine ContinuousLinearMap.ext fun f ↦ sub_eq_zero.mp <|
    eq_zero_of_forall_zonalProjectionLp_eq_zero hn fun j ↦ ?_
  change zonalProjectionLp n p hn j
    (sphericalDiffOp n p hn r₁ θ₁ (sphericalDiffOp n p hn r₂ θ₂ f) -
      sphericalDiffOp n p hn r₂ θ₂ (sphericalDiffOp n p hn r₁ θ₁ f)) = 0
  rw [map_sub, zonalProjectionLp_sphericalDiffOp, zonalProjectionLp_sphericalDiffOp,
    zonalProjectionLp_sphericalDiffOp, zonalProjectionLp_sphericalDiffOp,
    smul_smul, smul_smul, mul_comm, sub_self]

/-- Commutativity of `sphericalAngularIntegralLp` with `sphericalDiffOp`. -/
theorem commute_sphericalAngularIntegralLp_sphericalDiffOp {n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hn : 3 ≤ n) {w : ℝ → ℝ} (hw : IntervalIntegrable w volume 0 Real.pi) (r : ℕ) (θ : ℝ) :
    Commute (sphericalAngularIntegralLp n p hn w hw) (sphericalDiffOp n p hn r θ) := by
  rw [sphericalDiffOp_def, ← ContinuousLinearMap.one_def]
  exact ((commute_sphericalAngularIntegralLp_sphericalTranslationLp hn hw θ).sub_right
    (Commute.one_right _)).pow_right r

/-- Binomial expansion $\Delta_\theta^r = \sum_{i=0}^r (-1)^{r - i} \binom{r}{i} S_\theta^i$. -/
theorem sphericalDiffOp_eq_sum {n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hn : 3 ≤ n) (r : ℕ) (θ : ℝ) :
    sphericalDiffOp n p hn r θ =
      ∑ i ∈ Finset.range (r + 1),
        ((-1 : ℝ) ^ (r - i) * (r.choose i : ℝ)) • (sphericalTranslationLp n p hn θ) ^ i := by
  refine ContinuousLinearMap.ext fun f ↦ sub_eq_zero.mp <|
    eq_zero_of_forall_zonalProjectionLp_eq_zero hn fun j ↦ ?_
  have hpow : ∀ i : ℕ,
      zonalProjectionLp n p hn j (((sphericalTranslationLp n p hn θ) ^ i) f) =
        ((sphericalLegendrePoly n j).eval (Real.cos θ)) ^ i • zonalProjectionLp n p hn j f := by
    intro i
    induction i with
    | zero => simp
    | succ i ih =>
      rw [pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
        zonalProjectionLp_sphericalTranslationLp, ih, smul_smul, pow_succ']
  rw [map_sub, zonalProjectionLp_sphericalDiffOp, sum_apply, map_sum]
  simp_rw [smul_apply, map_smul, hpow, smul_smul]
  rw [← Finset.sum_smul, ← sub_smul]
  set lam : ℝ := (sphericalLegendrePoly n j).eval (Real.cos θ)
  have hbinom : (lam - 1) ^ r =
      ∑ i ∈ Finset.range (r + 1), ((-1 : ℝ) ^ (r - i) * (r.choose i : ℝ)) * lam ^ i := by
    rw [sub_eq_add_neg, add_pow]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  rw [hbinom, sub_self, zero_smul]

/-- Action of `sphericalDiffOp` on any degree-`j` spherical harmonic embedded in $L^p$. -/
theorem sphericalDiffOp_toLp_of_mem {n j : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hn : 3 ≤ n)
    (r : ℕ) (θ : ℝ) {Y : C(𝕊 n, ℝ)} (hY : Y ∈ sphericalHarmonicSubmodule (Fin n) j) :
    sphericalDiffOp n p hn r θ (ContinuousMap.toLp p (σₛ n) ℝ Y) =
      ((sphericalLegendrePoly n j).eval (Real.cos θ) - 1) ^ r •
        ContinuousMap.toLp p (σₛ n) ℝ Y := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [sphericalDiffOp_succ, ContinuousLinearMap.comp_apply, ih, map_smul, sub_apply,
      ContinuousLinearMap.id_apply, sphericalTranslationLp_toLp_of_mem hn θ hY, smul_sub,
      smul_smul, ← sub_smul]
    congr 1; rw [pow_succ]; ring

/-- Exact $L^p$ norm formula on `firstCoordHarmonic`:
`‖sphericalDiffOp n p hn r θ (toLp firstCoordHarmonic)‖ =`
`(1 - cos θ)^r * ‖toLp firstCoordHarmonic‖`. -/
theorem norm_sphericalDiffOp_firstCoordHarmonic {n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hn : 3 ≤ n)
    (r : ℕ) (θ : ℝ) :
    ‖sphericalDiffOp n p hn r θ
        (ContinuousMap.toLp p (σₛ n) ℝ (firstCoordHarmonic n (by omega)))‖ =
      (1 - Real.cos θ) ^ r *
        ‖ContinuousMap.toLp p (σₛ n) ℝ (firstCoordHarmonic n (by omega))‖ := by
  rw [sphericalDiffOp_toLp_of_mem hn r θ
      (firstCoordHarmonic_mem_sphericalHarmonicSubmodule (by omega)),
    sphericalLegendrePoly_one hn, Polynomial.eval_X, norm_smul, Real.norm_eq_abs, abs_pow,
    abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (Real.cos_le_one θ))]

end SphericalDiffOp

section SphericalModulusOfSmoothness

/-- Spherical modulus of smoothness of order $2r$ on $L^p(\mathbb{S}^{n-1})$
(`3 ≤ n`, `1 ≤ p ≤ ∞`): `ω^{2r}(f, t)_p = sSup {‖Δ_θ^r f‖ | θ ∈ Ioc 0 t}` for `0 < t`,
totalized to `0` for `t ≤ 0`. -/
@[expose] def sphericalModulusOfSmoothness (n : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (hn : 3 ≤ n) (r : ℕ)
    (f : Lp ℝ p (σₛ n)) (t : ℝ) : ℝ :=
  if 0 < t then sSup ((fun θ ↦ ‖sphericalDiffOp n p hn r θ f‖) '' Ioc 0 t) else 0

/-- Definitional unfolding of `MvPolynomial.sphericalModulusOfSmoothness`. -/
theorem sphericalModulusOfSmoothness_def (n : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (hn : 3 ≤ n) (r : ℕ)
    (f : Lp ℝ p (σₛ n)) (t : ℝ) :
    sphericalModulusOfSmoothness n p hn r f t =
      if 0 < t then sSup ((fun θ ↦ ‖sphericalDiffOp n p hn r θ f‖) '' Ioc 0 t) else 0 := rfl

/-- At `t ≤ 0`, `sphericalModulusOfSmoothness n p hn r f t = 0`. -/
@[simp] theorem sphericalModulusOfSmoothness_of_nonpos {n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hn : 3 ≤ n) (r : ℕ) (f : Lp ℝ p (σₛ n)) {t : ℝ} (ht : t ≤ 0) :
    sphericalModulusOfSmoothness n p hn r f t = 0 := by
  rw [sphericalModulusOfSmoothness_def, ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr ht)]

private lemma bddAbove_sphericalDiffOp_image {n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hn : 3 ≤ n)
    (r : ℕ) (f : Lp ℝ p (σₛ n)) (s : Set ℝ) :
    BddAbove ((fun θ ↦ ‖sphericalDiffOp n p hn r θ f‖) '' s) :=
  ⟨(2 : ℝ) ^ r * ‖f‖, by
    rintro _ ⟨θ, _, rfl⟩
    exact norm_sphericalDiffOp_le hn r θ f⟩

/-- Pointwise lower bound: for `0 < θ ≤ t`,
`‖sphericalDiffOp n p hn r θ f‖ ≤ sphericalModulusOfSmoothness n p hn r f t`. -/
theorem le_sphericalModulusOfSmoothness {n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hn : 3 ≤ n) (r : ℕ)
    (f : Lp ℝ p (σₛ n)) {θ t : ℝ} (hθ : θ ∈ Ioc 0 t) :
    ‖sphericalDiffOp n p hn r θ f‖ ≤ sphericalModulusOfSmoothness n p hn r f t := by
  have ht : 0 < t := lt_of_lt_of_le hθ.1 hθ.2
  rw [sphericalModulusOfSmoothness_def, ite_eq_left_iff.mpr fun h ↦ absurd ht h]
  exact le_csSup (bddAbove_sphericalDiffOp_image hn r f (Ioc 0 t)) ⟨θ, hθ, rfl⟩

/-- Least-upper-bound characterization of `sphericalModulusOfSmoothness` for `0 ≤ M`:
`sphericalModulusOfSmoothness n p hn r f t ≤ M ↔ ∀ θ ∈ Ioc 0 t, ‖sphericalDiffOp ... θ f‖ ≤ M`. -/
theorem sphericalModulusOfSmoothness_le_iff {n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hn : 3 ≤ n)
    (r : ℕ) (f : Lp ℝ p (σₛ n)) (t : ℝ) {M : ℝ} (hM : 0 ≤ M) :
    sphericalModulusOfSmoothness n p hn r f t ≤ M ↔
      ∀ θ ∈ Ioc 0 t, ‖sphericalDiffOp n p hn r θ f‖ ≤ M := by
  by_cases ht : 0 < t
  · rw [sphericalModulusOfSmoothness_def, ite_eq_left_iff.mpr fun h ↦ absurd ht h,
      csSup_le_iff (bddAbove_sphericalDiffOp_image hn r f (Ioc 0 t))
        (nonempty_Ioc.mpr ht |>.image _)]
    constructor
    · exact fun h θ hθ ↦ h _ ⟨θ, hθ, rfl⟩
    · rintro h _ ⟨θ, hθ, rfl⟩; exact h θ hθ
  · rw [sphericalModulusOfSmoothness_of_nonpos hn r f (le_of_not_gt ht)]
    simp only [hM, true_iff]
    intro θ hθ
    exact absurd (lt_of_lt_of_le hθ.1 hθ.2) ht

/-- Nonnegativity `0 ≤ sphericalModulusOfSmoothness n p hn r f t`. -/
theorem sphericalModulusOfSmoothness_nonneg {n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hn : 3 ≤ n)
    (r : ℕ) (f : Lp ℝ p (σₛ n)) (t : ℝ) :
    0 ≤ sphericalModulusOfSmoothness n p hn r f t := by
  by_cases ht : 0 < t
  · exact (norm_nonneg (sphericalDiffOp n p hn r t f)).trans
      (le_sphericalModulusOfSmoothness hn r f ⟨ht, le_rfl⟩)
  · rw [sphericalModulusOfSmoothness_of_nonpos hn r f (le_of_not_gt ht)]

/-- Monotonicity in `t`: for `t₁ ≤ t₂`,
`sphericalModulusOfSmoothness n p hn r f t₁ ≤ sphericalModulusOfSmoothness n p hn r f t₂`. -/
theorem sphericalModulusOfSmoothness_mono {n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hn : 3 ≤ n)
    (r : ℕ) (f : Lp ℝ p (σₛ n)) {t₁ t₂ : ℝ} (ht : t₁ ≤ t₂) :
    sphericalModulusOfSmoothness n p hn r f t₁ ≤ sphericalModulusOfSmoothness n p hn r f t₂ := by
  rw [sphericalModulusOfSmoothness_le_iff hn r f t₁ (sphericalModulusOfSmoothness_nonneg hn r f t₂)]
  exact fun θ hθ ↦ le_sphericalModulusOfSmoothness hn r f ⟨hθ.1, hθ.2.trans ht⟩

/-- Uniform upper bound `sphericalModulusOfSmoothness n p hn r f t ≤ (2 : ℝ) ^ r * ‖f‖`. -/
theorem sphericalModulusOfSmoothness_le_two_pow_mul_norm {n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hn : 3 ≤ n) (r : ℕ) (f : Lp ℝ p (σₛ n)) (t : ℝ) :
    sphericalModulusOfSmoothness n p hn r f t ≤ (2 : ℝ) ^ r * ‖f‖ := by
  rw [sphericalModulusOfSmoothness_le_iff hn r f t (by positivity)]
  exact fun θ _ ↦ norm_sphericalDiffOp_le hn r θ f

/-- Subadditivity `ω^{2r}(f + g, t)_p ≤ ω^{2r}(f, t)_p + ω^{2r}(g, t)_p`. -/
theorem sphericalModulusOfSmoothness_add_le {n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hn : 3 ≤ n)
    (r : ℕ) (f g : Lp ℝ p (σₛ n)) (t : ℝ) :
    sphericalModulusOfSmoothness n p hn r (f + g) t ≤
      sphericalModulusOfSmoothness n p hn r f t + sphericalModulusOfSmoothness n p hn r g t := by
  rw [sphericalModulusOfSmoothness_le_iff hn r (f + g) t
    (add_nonneg (sphericalModulusOfSmoothness_nonneg hn r f t)
      (sphericalModulusOfSmoothness_nonneg hn r g t))]
  intro θ hθ
  rw [map_add]
  exact (norm_add_le _ _).trans (add_le_add (le_sphericalModulusOfSmoothness hn r f hθ)
    (le_sphericalModulusOfSmoothness hn r g hθ))

/-- Absolute homogeneity `ω^{2r}(c • f, t)_p = |c| * ω^{2r}(f, t)_p`. -/
theorem sphericalModulusOfSmoothness_smul {n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hn : 3 ≤ n)
    (r : ℕ) (c : ℝ) (f : Lp ℝ p (σₛ n)) (t : ℝ) :
    sphericalModulusOfSmoothness n p hn r (c • f) t =
      |c| * sphericalModulusOfSmoothness n p hn r f t := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp only [zero_smul, abs_zero, zero_mul]
    exact le_antisymm
      ((sphericalModulusOfSmoothness_le_two_pow_mul_norm hn r 0 t).trans_eq (by simp))
      (sphericalModulusOfSmoothness_nonneg hn r 0 t)
  · refine le_antisymm ?_ ?_
    · rw [sphericalModulusOfSmoothness_le_iff hn r (c • f) t
        (mul_nonneg (abs_nonneg c) (sphericalModulusOfSmoothness_nonneg hn r f t))]
      intro θ hθ
      rw [map_smul, norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (le_sphericalModulusOfSmoothness hn r f hθ) (abs_nonneg c)
    · have hinv : sphericalModulusOfSmoothness n p hn r f t ≤
          |c⁻¹| * sphericalModulusOfSmoothness n p hn r (c • f) t := by
        rw [sphericalModulusOfSmoothness_le_iff hn r f t
          (mul_nonneg (abs_nonneg c⁻¹) (sphericalModulusOfSmoothness_nonneg hn r (c • f) t))]
        intro θ hθ
        have hf_eq : f = c⁻¹ • (c • f) := by rw [inv_smul_smul₀ hc]
        conv_lhs => rw [hf_eq]
        rw [map_smul, norm_smul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left (le_sphericalModulusOfSmoothness hn r (c • f) hθ)
          (abs_nonneg c⁻¹)
      calc |c| * sphericalModulusOfSmoothness n p hn r f t
          ≤ |c| * (|c⁻¹| * sphericalModulusOfSmoothness n p hn r (c • f) t) :=
            mul_le_mul_of_nonneg_left hinv (abs_nonneg c)
        _ = (|c| * |c|⁻¹) * sphericalModulusOfSmoothness n p hn r (c • f) t := by
            rw [abs_inv, mul_assoc]
        _ = sphericalModulusOfSmoothness n p hn r (c • f) t := by
            rw [mul_inv_cancel₀ (abs_ne_zero.mpr hc), one_mul]

/-- Vanishing on constant functions (`r ≥ 1`): for `f ∈ sphereConstLpSubmodule n p`,
`sphericalModulusOfSmoothness n p hn r f t = 0`. -/
theorem sphericalModulusOfSmoothness_of_mem_sphereConstLpSubmodule {n r : ℕ} {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (hn : 3 ≤ n) (hr : 1 ≤ r) {f : Lp ℝ p (σₛ n)}
    (hf : f ∈ sphereConstLpSubmodule n p) (t : ℝ) :
    sphericalModulusOfSmoothness n p hn r f t = 0 := by
  rcases mem_sphericalHarmonicLpSubmoduleP_iff.mp hf with ⟨Y, hY, rfl⟩
  refine le_antisymm ?_ (sphericalModulusOfSmoothness_nonneg hn r _ t)
  rw [sphericalModulusOfSmoothness_le_iff hn r _ t le_rfl]
  intro θ _
  rw [sphericalDiffOp_toLp_of_mem hn r θ hY, sphericalLegendrePoly_zero, Polynomial.eval_one,
    sub_self, zero_pow (by omega), zero_smul, norm_zero]

end SphericalModulusOfSmoothness

end

end MvPolynomial
