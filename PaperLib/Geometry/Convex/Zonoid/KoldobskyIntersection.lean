module

public import PaperLib.Geometry.Convex.Tomography.SphericalParseval
public import PaperLib.Geometry.Convex.Zonoid.IntersectionBody
public import Mathlib.Topology.MetricSpace.HausdorffDistance

import PaperLib.Geometry.Convex.OrthogonalGroup
import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Measure.Prod
import TauCeti.Analysis.Distribution.SchwartzSpace.Fourier
import TauCeti.MeasureTheory.Constructions.HaarToSphere
import TauCeti.Probability.Distributions.Uniform.Sphere.Coordinate

/-!
# Koldobsky's Fourier Characterization of Intersection Bodies

This module establishes Koldobsky's Fourier-analytic characterization of Gardner--Zhang
intersection bodies in finite-dimensional real inner product spaces of dimension $n \ge 2$
(A. Koldobsky, *Intersection bodies, positive definite distributions, and the Busemann--Petty
problem*, Amer. J. Math. 120 (1998), Theorem 1; *Fourier Analysis in Convex Geometry*, AMS,
2005, Theorem 4.1), proved under standard Lean axioms:

- **Hausdorff--radial comparison**: `StarBody.hausdorffDist_le_radialDist`.
- **Radial tempered distribution**: `StarBody.radialTemperedDistribution` ($E_{-1}(\rho_K)$,
  coinciding with $\|x\|_K^{-1}$ for origin-symmetric $K$).
- **Forward direction**: `StarBody.isPositiveDefinite_lutwakIntersectionBody` and
  `StarBody.IsIntersectionBody.isPositiveDefinite`.
- **Origin symmetry and converse**:
  `StarBody.isOriginSymmetric_of_isPositiveDefinite_radialTemperedDistribution`,
  `StarBody.isIntersectionBody_of_isPositiveDefinite`,
  `StarBody.isIntersectionBody_iff_isPositiveDefinite`, and
  `ConvexBody.isIntersectionBody_iff_isPositiveDefinite`.
- **Three-dimensional benchmarks**:
  `StarBody.isPositiveDefinite_radialTemperedDistribution_closedBall_fin_three`,
  `StarBody.not_isPositiveDefinite_radialTemperedDistribution_of_prolate_fin_three`, and
  `StarBody.exists_isOriginSymmetric_not_isPositiveDefinite_fin_three`.

## Main declarations

* `StarBody.hausdorffDist_le_radialDist`
* `StarBody.radialTemperedDistribution`, `StarBody.radialTemperedDistribution_def`,
  `StarBody.radialTemperedDistribution_apply`
* `StarBody.isPositiveDefinite_lutwakIntersectionBody`,
  `StarBody.IsIntersectionBody.isPositiveDefinite`
* `StarBody.isOriginSymmetric_of_isPositiveDefinite_radialTemperedDistribution`,
  `StarBody.isIntersectionBody_of_isPositiveDefinite`,
  `StarBody.isIntersectionBody_iff_isPositiveDefinite`,
  `ConvexBody.isIntersectionBody_iff_isPositiveDefinite`
* `StarBody.isPositiveDefinite_radialTemperedDistribution_closedBall_fin_three`,
  `StarBody.not_isPositiveDefinite_radialTemperedDistribution_of_prolate_fin_three`,
  `StarBody.exists_isOriginSymmetric_not_isPositiveDefinite_fin_three`
-/

public section

open Filter FourierTransform MeasureTheory Metric SchwartzMap Set
open scoped ContDiff InnerProductSpace NNReal Pointwise Topology

namespace StarBody

section HausdorffVsRadial

private lemma ne_zero_of_sphere_one_aux {F : Type*} [NormedAddCommGroup F]
    (u : sphere (0 : F) 1) : (u : F) ≠ 0 := fun h0 ↦ by
  have h1 := mem_sphere_zero_iff_norm.mp u.2
  simp [h0] at h1

private noncomputable def unitVec {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {x : F} (hx : x ≠ 0) : sphere (0 : F) 1 :=
  ⟨‖x‖⁻¹ • x, by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, Real.norm_eq_abs,
      abs_of_nonneg (norm_nonneg x), inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]⟩

private lemma norm_smul_unitVec {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {x : F} (hx : x ≠ 0) : ‖x‖ • (unitVec hx : F) = x := by
  dsimp only [unitVec]; rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hx), one_smul]

private lemma exists_mem_dist_le_radialDist {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (K M : StarBody F) {x : F} (hx : x ∈ K) :
    ∃ y ∈ (M : Set F), dist x y ≤ K.radialDist M := by
  by_cases hx0 : x = 0
  · subst hx0; exact ⟨0, M.zero_mem, by simpa using K.radialDist_nonneg M⟩
  · let u : sphere (0 : F) 1 := unitVec hx0
    have hxu : x = ‖x‖ • u.1 := (norm_smul_unitVec hx0).symm
    have hx_le : ‖x‖ ≤ Convex.radialFun (K : Set F) u.1 := by
      have hmem := (Convex.mem_iff_norm_le_radialFun K.isCompact K.starConvex hx0).mp hx
      simpa [u, unitVec] using hmem
    let t : ℝ := min ‖x‖ (Convex.radialFun (M : Set F) u.1)
    have ht0 : 0 ≤ t := le_min (norm_nonneg x) (Convex.radialFun_nonneg (M : Set F) u.1)
    have hy : t • u.1 ∈ (M : Set F) :=
      (Convex.smul_mem_iff_le_radialFun M.isCompact M.starConvex M.zero_mem
        (ne_zero_of_sphere_one_aux u) ht0).mpr (min_le_right _ _)
    refine ⟨t • u.1, hy, ?_⟩
    have hdist : dist x (t • u.1) = ‖x‖ - t := by
      have hdiff : x - t • u.1 = (‖x‖ - t) • u.1 := by
        rw [sub_smul]; exact congrArg (· - t • u.1) hxu
      rw [dist_eq_norm, hdiff, norm_smul, norm_eq_of_mem_sphere, mul_one,
        Real.norm_of_nonneg (sub_nonneg.mpr (min_le_left _ _))]
    rw [hdist]
    have hsub_le : ‖x‖ - t ≤
        |Convex.radialFun (K : Set F) u.1 - Convex.radialFun (M : Set F) u.1| := by
      rcases le_total ‖x‖ (Convex.radialFun (M : Set F) u.1) with hle | hle
      · rw [show t = ‖x‖ from min_eq_left hle, sub_self]; exact abs_nonneg _
      · rw [show t = Convex.radialFun (M : Set F) u.1 from min_eq_right hle]
        exact (sub_le_sub_right hx_le _).trans (le_abs_self _)
    exact hsub_le.trans (K.abs_radialFun_sub_le_radialDist M u)

/-- The Hausdorff distance between two star bodies in a real normed space is bounded above by
their radial distance: $d_H(K, M) \le d_r(K, M)$. -/
theorem hausdorffDist_le_radialDist {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (K M : StarBody F) : Metric.hausdorffDist (K : Set F) (M : Set F) ≤ K.radialDist M :=
  Metric.hausdorffDist_le_of_mem_dist (K.radialDist_nonneg M)
    (fun _ hx ↦ exists_mem_dist_le_radialDist K M hx)
    (fun _ hx ↦ by
      simpa only [K.radialDist_comm M] using exists_mem_dist_le_radialDist M K hx)

end HausdorffVsRadial

section RadialTemperedDistribution

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The degree-$(-1)$ homogeneous tempered distribution $E_{-1}(\rho_K)$
in $\mathcal{S}'(E, \mathbb{C})$ associated to a star body `K : StarBody E` in dimension `n ≥ 2`.
For origin-symmetric `K`, this equals $\|x\|_K^{-1}$ away from the origin. -/
noncomputable def radialTemperedDistribution (hdim : 2 ≤ Module.finrank ℝ E) (K : StarBody E) :
    𝓢'(E, ℂ) :=
  Convex.homogeneousTemperedDistribution (-1) (Convex.neg_one_mem_Ioo_neg_finrank hdim)
    (fun v ↦ Convex.radialFun (K : Set E) v.1)
    (Convex.integrable_toSphere_of_continuous K.isStarBody.continuous_radialFun)

/-- Unfolding characterization of `StarBody.radialTemperedDistribution` in terms of
`Convex.homogeneousTemperedDistribution`. -/
theorem radialTemperedDistribution_def (hdim : 2 ≤ Module.finrank ℝ E) (K : StarBody E) :
    K.radialTemperedDistribution hdim =
      Convex.homogeneousTemperedDistribution (-1) (Convex.neg_one_mem_Ioo_neg_finrank hdim)
        (fun v ↦ Convex.radialFun (K : Set E) v.1)
        (Convex.integrable_toSphere_of_continuous K.isStarBody.continuous_radialFun) := by
  rfl

/-- Evaluation of `StarBody.radialTemperedDistribution` on a Schwartz test function. -/
@[simp, grind =]
theorem radialTemperedDistribution_apply (hdim : 2 ≤ Module.finrank ℝ E) (K : StarBody E)
    (φ : 𝓢(E, ℂ)) :
    K.radialTemperedDistribution hdim φ =
      ∫ x : E, φ x * (Convex.sphereHomogeneousExt (-1)
        (fun v : sphere (0 : E) 1 ↦ Convex.radialFun (K : Set E) v.1) x : ℂ) := by
  rw [radialTemperedDistribution_def, Convex.homogeneousTemperedDistribution_apply]

end RadialTemperedDistribution

section ForwardDirection

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- For every star body `L : StarBody E` in dimension `n ≥ 2`, the radial tempered distribution of
Lutwak's intersection body `L.lutwakIntersectionBody hdim` is positive-definite. -/
theorem isPositiveDefinite_lutwakIntersectionBody (hdim : 2 ≤ Module.finrank ℝ E)
    (L : StarBody E) :
    ((L.lutwakIntersectionBody hdim).radialTemperedDistribution hdim).IsPositiveDefinite := by
  let n := Module.finrank ℝ E
  let L' : StarBody E := L.radialSymmetrize hdim
  have hL'_sym : L'.IsOriginSymmetric := L.isOriginSymmetric_radialSymmetrize hdim
  have hIL_eq : L'.lutwakIntersectionBody hdim = L.lutwakIntersectionBody hdim :=
    L.lutwakIntersectionBody_symmetrize hdim
  let u : sphere (0 : E) 1 → ℝ := fun θ ↦ Convex.radialFun (L' : Set E) θ.1 ^ (n - 1)
  have hu_cont : Continuous u := L'.isStarBody.continuous_radialFun.pow _
  have hu_even : ∀ θ : sphere (0 : E) 1, u (-θ) = u θ := fun θ ↦ by
    dsimp only [u]
    change Convex.radialFun (L' : Set E) (-θ.1) ^ (n - 1) =
      Convex.radialFun (L' : Set E) θ.1 ^ (n - 1)
    rw [hL'_sym.radialFun_neg θ.1]
  have hu_int := Convex.integrable_toSphere_of_continuous hu_cont
  have hfunk_int :=
    Convex.integrable_toSphere_of_continuous (Convex.continuous_funkTransform_of_continuous hu_cont)
  let T₂ : 𝓢'(E, ℂ) := Convex.homogeneousTemperedDistribution
    (1 - (n : ℝ)) (Convex.one_sub_finrank_mem_Ioo hdim) u hu_int
  let T₁ : 𝓢'(E, ℂ) := (L.lutwakIntersectionBody hdim).radialTemperedDistribution hdim
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hdim
    linarith
  have hc_pos : (0 : ℝ) < ((n : ℝ) - 1) / 2 := div_pos hn1_pos two_pos
  have hsmul_eq : (𝓕 T₂) = ((((n : ℝ) - 1) / 2 : ℝ) : ℂ) • T₁ := by
    rw [Convex.fourier_sphereHomogeneousExt_one_sub_finrank hdim hu_cont hu_even]
    ext φ
    rw [smul_apply, smul_apply, Convex.homogeneousTemperedDistribution_apply,
      radialTemperedDistribution_apply]
    have hcongr : (fun x : E ↦
        φ x * (Convex.sphereHomogeneousExt (-1) (Convex.funkTransform u) x : ℂ)) =
        fun x : E ↦ (((n : ℝ) - 1 : ℝ) : ℂ) *
          (φ x * (Convex.sphereHomogeneousExt (-1) (fun v : sphere (0 : E) 1 ↦
            Convex.radialFun (L.lutwakIntersectionBody hdim : Set E) v.1) x : ℂ)) := by
      ext x
      by_cases hx : x = 0
      · simp [hx]
      · rw [Convex.sphereHomogeneousExt_of_ne_zero _ _ hx,
          Convex.sphereHomogeneousExt_of_ne_zero _ _ hx]
        have hrad := StarBody.radialFun_lutwakIntersectionBody_eq_inv_mul_funkTransform
          hdim L' (unitVec hx)
        rw [hIL_eq] at hrad
        have hfv : Convex.funkTransform u (unitVec hx) = ((n : ℝ) - 1) *
            Convex.radialFun (L.lutwakIntersectionBody hdim : Set E) (unitVec hx).1 := by
          dsimp only [u, n]; rw [hrad, ← mul_assoc,
            mul_inv_cancel₀ (hn1_pos.ne' : (Module.finrank ℝ E : ℝ) - 1 ≠ 0), one_mul]
        change φ x * ((‖x‖ ^ (-1 : ℝ) * Convex.funkTransform u (unitVec hx) : ℝ) : ℂ) =
          (((n : ℝ) - 1 : ℝ) : ℂ) * (φ x * ((‖x‖ ^ (-1 : ℝ) *
            Convex.radialFun (L.lutwakIntersectionBody hdim : Set E) (unitVec hx).1 : ℝ) : ℂ))
        rw [hfv]; push_cast; ring
    rw [hcongr, integral_const_mul]
    change ((1 / 2 : ℝ) : ℂ) * ((((n : ℝ) - 1 : ℝ) : ℂ) * _) = ((((n : ℝ) - 1) / 2 : ℝ) : ℂ) * _
    rw [← mul_assoc, ← Complex.ofReal_mul]; congr 2; ring
  have hFF_T₂ : ∀ φ : 𝓢(E, ℂ), T₂ (𝓕 (𝓕 φ)) = T₂ φ := fun φ ↦ by
    rw [Convex.homogeneousTemperedDistribution_apply, Convex.homogeneousTemperedDistribution_apply]
    have hFF_φ : ∀ x : E, 𝓕 (𝓕 φ) x = φ (-x) := fun x ↦ by
      have h1 := SchwartzMap.fourierInv_apply_eq_fourier_neg (𝓕 φ) (-x)
      rw [neg_neg, FourierTransform.fourierInv_fourier_eq] at h1
      exact h1.symm
    simp_rw [hFF_φ]
    have hemb : MeasurableEmbedding (Neg.neg : E → E) := (Homeomorph.neg E).measurableEmbedding
    calc ∫ x : E, φ (-x) * (Convex.sphereHomogeneousExt (1 - (n : ℝ)) u x : ℂ)
      _ = ∫ x : E, φ (-x) * (Convex.sphereHomogeneousExt (1 - (n : ℝ)) u x : ℂ)
          ∂Measure.map Neg.neg volume := by rw [Measure.map_neg_eq_self volume]
      _ = ∫ x : E, φ (- -x) * (Convex.sphereHomogeneousExt (1 - (n : ℝ)) u (-x) : ℂ) :=
        hemb.integral_map _
      _ = ∫ x : E, φ x * (Convex.sphereHomogeneousExt (1 - (n : ℝ)) u x : ℂ) :=
        integral_congr_ae (ae_of_all _ fun x ↦ by
          dsimp only; rw [neg_neg, Convex.sphereHomogeneousExt_neg _ hu_even])
  have hFT₁ : 𝓕 T₁ = ((((((n : ℝ) - 1) / 2)⁻¹ : ℝ)) : ℂ) • T₂ := by
    ext φ
    rw [TemperedDistribution.fourier_apply, smul_apply, smul_eq_mul]
    have happ := congrArg (fun S : 𝓢'(E, ℂ) ↦ S (𝓕 φ)) hsmul_eq
    change (𝓕 T₂) (𝓕 φ) = ((((n : ℝ) - 1) / 2 : ℝ) : ℂ) * T₁ (𝓕 φ) at happ
    rw [TemperedDistribution.fourier_apply, hFF_T₂ φ] at happ
    calc T₁ (𝓕 φ)
      _ = (((((n : ℝ) - 1) / 2)⁻¹ : ℝ) : ℂ) * (((((n : ℝ) - 1) / 2 : ℝ) : ℂ) * T₁ (𝓕 φ)) := by
        rw [← mul_assoc, ← Complex.ofReal_mul, inv_mul_cancel₀ hc_pos.ne',
          Complex.ofReal_one, one_mul]
      _ = (((((n : ℝ) - 1) / 2)⁻¹ : ℝ) : ℂ) * T₂ φ := by rw [← happ]
  rw [TemperedDistribution.isPositiveDefinite_iff, hFT₁]
  exact (Convex.isPositive_homogeneousTemperedDistribution _ _ fun θ ↦
    pow_nonneg (Convex.radialFun_nonneg _ _) _).smul_of_nonneg (inv_nonneg.mpr hc_pos.le)

private lemma norm_radialTemperedDistribution_sub_le (hdim : 2 ≤ Module.finrank ℝ E)
    (K M : StarBody E) (φ : 𝓢(E, ℂ)) :
    ‖M.radialTemperedDistribution hdim φ - K.radialTemperedDistribution hdim φ‖ ≤
      K.radialDist M * ∫ x : E, ‖φ x * (Convex.sphereHomogeneousExt (-1)
        (fun _ : sphere (0 : E) 1 ↦ (1 : ℝ)) x : ℂ)‖ := by
  have hM_int := Convex.integrable_schwartz_mul_sphereHomogeneousExt
    (Convex.neg_one_mem_Ioo_neg_finrank hdim)
    (u := fun v : sphere (0 : E) 1 ↦ Convex.radialFun (M : Set E) v.1)
    (Convex.integrable_toSphere_of_continuous M.isStarBody.continuous_radialFun) φ
  have hK_int := Convex.integrable_schwartz_mul_sphereHomogeneousExt
    (Convex.neg_one_mem_Ioo_neg_finrank hdim)
    (u := fun v : sphere (0 : E) 1 ↦ Convex.radialFun (K : Set E) v.1)
    (Convex.integrable_toSphere_of_continuous K.isStarBody.continuous_radialFun) φ
  have h1_int := (Convex.integrable_schwartz_mul_sphereHomogeneousExt
    (Convex.neg_one_mem_Ioo_neg_finrank hdim) (u := fun _ : sphere (0 : E) 1 ↦ (1 : ℝ))
    (Convex.integrable_toSphere_of_continuous (E := E) continuous_const) φ).norm
  rw [radialTemperedDistribution_apply, radialTemperedDistribution_apply,
    ← integral_sub hM_int hK_int]
  refine (norm_integral_le_integral_norm _).trans ?_
  rw [← integral_const_mul]
  refine integral_mono (hM_int.sub hK_int).norm (h1_int.const_mul (K.radialDist M)) fun x ↦ ?_
  dsimp only
  by_cases hx : x = 0
  · simp [hx]
  · rw [Convex.sphereHomogeneousExt_of_ne_zero _ _ hx,
      Convex.sphereHomogeneousExt_of_ne_zero _ _ hx,
      Convex.sphereHomogeneousExt_of_ne_zero _ _ hx]
    let v : sphere (0 : E) 1 := unitVec hx
    change ‖φ x * ((‖x‖ ^ (-1 : ℝ) * Convex.radialFun (M : Set E) v.1 : ℝ) : ℂ) -
        φ x * ((‖x‖ ^ (-1 : ℝ) * Convex.radialFun (K : Set E) v.1 : ℝ) : ℂ)‖ ≤
      K.radialDist M * ‖φ x * ((‖x‖ ^ (-1 : ℝ) * (1 : ℝ) : ℝ) : ℂ)‖
    have hdiff : φ x * ((‖x‖ ^ (-1 : ℝ) * Convex.radialFun (M : Set E) v.1 : ℝ) : ℂ) -
        φ x * ((‖x‖ ^ (-1 : ℝ) * Convex.radialFun (K : Set E) v.1 : ℝ) : ℂ) =
        φ x * ((‖x‖ ^ (-1 : ℝ) * (Convex.radialFun (M : Set E) v.1 -
          Convex.radialFun (K : Set E) v.1) : ℝ) : ℂ) := by push_cast; ring
    rw [hdiff, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real]
    simp only [Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (Real.rpow_nonneg (norm_nonneg x) (-1)), mul_one]
    have hrad : |Convex.radialFun (M : Set E) v.1 - Convex.radialFun (K : Set E) v.1| ≤
        K.radialDist M := by
      rw [abs_sub_comm]; exact K.abs_radialFun_sub_le_radialDist M v
    calc ‖φ x‖ * (‖x‖ ^ (-1 : ℝ) *
          |Convex.radialFun (M : Set E) v.1 - Convex.radialFun (K : Set E) v.1|)
      _ ≤ ‖φ x‖ * (‖x‖ ^ (-1 : ℝ) * K.radialDist M) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hrad
          (Real.rpow_nonneg (norm_nonneg x) (-1))) (norm_nonneg _)
      _ = K.radialDist M * (‖φ x‖ * ‖x‖ ^ (-1 : ℝ)) := by ring

/-- Every Gardner--Zhang intersection body `K : StarBody E` in dimension `n ≥ 2` has a
positive-definite radial tempered distribution. -/
theorem IsIntersectionBody.isPositiveDefinite {hdim : 2 ≤ Module.finrank ℝ E}
    {K : StarBody E} (hK : K.IsIntersectionBody hdim) :
    (K.radialTemperedDistribution hdim).IsPositiveDefinite := by
  obtain ⟨_, L, _, hlim⟩ := (K.isIntersectionBody_iff_exists_seq hdim).mp hK
  let Fseq : ℕ → 𝓢'(E, ℂ) :=
    fun j ↦ ((L j).lutwakIntersectionBody hdim).radialTemperedDistribution hdim
  have htend_dist : Tendsto Fseq atTop (𝓝 (K.radialTemperedDistribution hdim)) := by
    rw [PointwiseConvergenceCLM.tendsto_iff_forall_tendsto]
    intro φ
    set Cφ := ∫ x : E, ‖φ x * (Convex.sphereHomogeneousExt (-1)
      (fun _ : sphere (0 : E) 1 ↦ (1 : ℝ)) x : ℂ)‖
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hlim' := hlim.mul_const Cφ
    rw [zero_mul] at hlim'
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim'
      (fun _ ↦ norm_nonneg _) fun j ↦
        norm_radialTemperedDistribution_sub_le hdim K ((L j).lutwakIntersectionBody hdim) φ
  have htend_F : Tendsto (fun j ↦ 𝓕 (Fseq j)) atTop
      (𝓝 (𝓕 (K.radialTemperedDistribution hdim))) := by
    rw [PointwiseConvergenceCLM.tendsto_iff_forall_tendsto]
    intro φ
    simp_rw [TemperedDistribution.fourier_apply]
    exact (PointwiseConvergenceCLM.tendsto_iff_forall_tendsto.mp htend_dist) (𝓕 φ)
  rw [TemperedDistribution.isPositiveDefinite_iff]
  exact TemperedDistribution.isPositive_of_tendsto
    (Eventually.of_forall fun j ↦ (TemperedDistribution.isPositiveDefinite_iff.mp
      (isPositiveDefinite_lutwakIntersectionBody hdim (L j)))) htend_F

end ForwardDirection

section OriginSymmetryFromPositiveDefinite

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private lemma integral_odd_schwartz_mul_sphereHomogeneousExt_eq_zero
    (hdim : 2 ≤ Module.finrank ℝ E) {K : StarBody E}
    (hpd : (K.radialTemperedDistribution hdim).IsPositiveDefinite)
    (η : 𝓢(E, ℝ)) (hη_odd : ∀ x : E, η (-x) = -η x) :
    ∫ x : E, η x * Convex.sphereHomogeneousExt (-1)
      (fun v : sphere (0 : E) 1 ↦ Convex.radialFun (K : Set E) v.1) x = 0 := by
  let T : 𝓢'(E, ℂ) := K.radialTemperedDistribution hdim
  let η_c : 𝓢(E, ℂ) := η.postcompCLM Complex.ofRealCLM
  let ψ : 𝓢(E, ℂ) := 𝓕 (Complex.I • η_c)
  have hψ_real : ∀ x : E, (ψ x).im = 0 := fun x ↦ by
    rw [← Complex.conj_eq_iff_im]
    dsimp only [ψ]
    rw [SchwartzMap.fourier_coe, Real.fourier_eq', ← integral_conj]
    have hemb : MeasurableEmbedding (Neg.neg : E → E) := (Homeomorph.neg E).measurableEmbedding
    calc ∫ ξ : E, starRingEnd ℂ
          (Complex.exp (((-2 * Real.pi * ⟪ξ, x⟫_ℝ : ℝ) : ℂ) * Complex.I) • (Complex.I • η_c) ξ)
      _ = ∫ ξ : E, starRingEnd ℂ
          (Complex.exp (((-2 * Real.pi * ⟪ξ, x⟫_ℝ : ℝ) : ℂ) * Complex.I) • (Complex.I • η_c) ξ)
          ∂Measure.map Neg.neg volume := by rw [Measure.map_neg_eq_self volume]
      _ = ∫ ξ : E, starRingEnd ℂ
          (Complex.exp (((-2 * Real.pi * ⟪-ξ, x⟫_ℝ : ℝ) : ℂ) * Complex.I) •
            (Complex.I • η_c) (-ξ)) := hemb.integral_map _
      _ = ∫ ξ : E,
          Complex.exp (((-2 * Real.pi * ⟪ξ, x⟫_ℝ : ℝ) : ℂ) * Complex.I) • (Complex.I • η_c) ξ :=
        integral_congr_ae (ae_of_all _ fun ξ ↦ by
          dsimp only
          rw [smul_eq_mul, smul_eq_mul, map_mul, ← Complex.exp_conj, map_mul,
            Complex.conj_ofReal, Complex.conj_I, smul_apply, smul_eq_mul,
            map_mul, Complex.conj_I, SchwartzMap.postcompCLM_apply, Complex.ofRealCLM_apply,
            Complex.conj_ofReal, hη_odd ξ, inner_neg_left,
            smul_apply, smul_eq_mul, SchwartzMap.postcompCLM_apply, Complex.ofRealCLM_apply]
          push_cast; ring)
  let φ : 𝓢(E, ℝ) := ψ.postcompCLM Complex.reCLM
  have hφ_c : φ.postcompCLM Complex.ofRealCLM = ψ := by
    ext x; apply Complex.ext
    · simp [φ]
    · simpa [φ] using (hψ_real x).symm
  have him_zero : ((𝓕 T) (φ.postcompCLM Complex.ofRealCLM)).im = 0 :=
    (TemperedDistribution.isPositiveDefinite_iff.mp hpd).im_eq_zero φ
  have hFF : 𝓕 (𝓕 (Complex.I • η_c)) = (-Complex.I) • η_c := by
    ext x
    have h1 := SchwartzMap.fourierInv_apply_eq_fourier_neg (𝓕 (Complex.I • η_c)) (-x)
    rw [neg_neg, FourierTransform.fourierInv_fourier_eq] at h1
    rw [← h1]
    change Complex.I * (η (-x) : ℂ) = (-Complex.I) * (η x : ℂ)
    rw [hη_odd x]; push_cast; ring
  rw [TemperedDistribution.fourier_apply, hφ_c] at him_zero
  change (T (𝓕 (𝓕 (Complex.I • η_c)))).im = 0 at him_zero
  rw [hFF, map_smul, smul_eq_mul, Complex.mul_im, Complex.neg_re, Complex.I_re, neg_zero,
    zero_mul, Complex.neg_im, Complex.I_im, neg_one_mul, zero_add] at him_zero
  have hT_re : (T η_c).re = ∫ x : E, η x * Convex.sphereHomogeneousExt (-1)
      (fun v : sphere (0 : E) 1 ↦ Convex.radialFun (K : Set E) v.1) x := by
    dsimp only [T]
    rw [radialTemperedDistribution_apply]
    have hcongr : (fun x : E ↦ η_c x * (Convex.sphereHomogeneousExt (-1)
        (fun v : sphere (0 : E) 1 ↦ Convex.radialFun (K : Set E) v.1) x : ℂ)) =
        fun x : E ↦ ((η x * Convex.sphereHomogeneousExt (-1)
          (fun v : sphere (0 : E) 1 ↦ Convex.radialFun (K : Set E) v.1) x : ℝ) : ℂ) := by
      ext x; simp [η_c]
    rw [hcongr, integral_complex_ofReal, Complex.ofReal_re]
  linarith

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma sphereHomogeneousExt_neg_one_radialFun_eq_of_ne_zero (K : StarBody E) {x : E}
    (hx : x ≠ 0) :
    Convex.sphereHomogeneousExt (-1)
      (fun v : sphere (0 : E) 1 ↦ Convex.radialFun (K : Set E) v.1) x =
      Convex.radialFun (K : Set E) x := by
  rw [Convex.sphereHomogeneousExt_of_ne_zero _ _ hx, Real.rpow_neg_one]
  dsimp only
  have hpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hsmul := Convex.radialFun_smul_pos (K : Set E) hpos (‖x‖⁻¹ • x)
  rw [smul_smul, mul_inv_cancel₀ hpos.ne', one_smul] at hsmul
  exact hsmul.symm

/-- If the radial tempered distribution `K.radialTemperedDistribution hdim` of a star body
`K : StarBody E` (`n ≥ 2`) is positive-definite, then `K` is automatically origin-symmetric. -/
theorem isOriginSymmetric_of_isPositiveDefinite_radialTemperedDistribution
    (hdim : 2 ≤ Module.finrank ℝ E) {K : StarBody E}
    (hpd : (K.radialTemperedDistribution hdim).IsPositiveDefinite) :
    K.IsOriginSymmetric := by
  by_contra hnot
  rw [isOriginSymmetric_iff_radialFun_neg] at hnot
  push Not at hnot
  obtain ⟨v₀, hv₀⟩ := hnot
  let v : sphere (0 : E) 1 :=
    if Convex.radialFun (K : Set E) (-v₀.1) < Convex.radialFun (K : Set E) v₀.1 then v₀ else -v₀
  have hv_pos : Convex.radialFun (K : Set E) (-v.1) < Convex.radialFun (K : Set E) v.1 := by
    by_cases hlt : Convex.radialFun (K : Set E) (-v₀.1) < Convex.radialFun (K : Set E) v₀.1
    · simp [v, hlt]
    · have hgt : Convex.radialFun (K : Set E) v₀.1 < Convex.radialFun (K : Set E) (-v₀.1) :=
        lt_of_le_of_ne (not_lt.mp hlt) hv₀.symm
      simpa [v, hlt] using hgt
  let radExt : E → ℝ := Convex.sphereHomogeneousExt (-1)
    (fun w : sphere (0 : E) 1 ↦ Convex.radialFun (K : Set E) w.1)
  let g : E → ℝ := fun x ↦ radExt x - radExt (-x)
  have hg_v : 0 < g v.1 := by
    have hv_neg_mem : (-v.1 : E) ∈ sphere (0 : E) 1 :=
      mem_sphere_zero_iff_norm.mpr (by rw [norm_neg, norm_eq_of_mem_sphere])
    have hg1 : radExt v.1 = Convex.radialFun (K : Set E) v.1 :=
      Convex.sphereHomogeneousExt_coe_sphere (-1) _ v
    have hg2 : radExt (-v.1) = Convex.radialFun (K : Set E) (-v.1) :=
      Convex.sphereHomogeneousExt_coe_sphere (-1) _ ⟨-v.1, hv_neg_mem⟩
    dsimp only [g]; rw [hg1, hg2]; linarith
  have hv_ne : (v : E) ≠ 0 := ne_zero_of_sphere_one_aux v
  have hg_cont : ContinuousAt g v.1 := by
    have hc1 : ContinuousAt (Convex.radialFun (K : Set E)) v.1 :=
      K.isStarBody.continuousOn_radialFun.continuousAt (isOpen_ne.mem_nhds hv_ne)
    have hc2 : ContinuousAt (fun x : E ↦ Convex.radialFun (K : Set E) (-x)) v.1 :=
      (K.isStarBody.continuousOn_radialFun.comp continuousOn_neg
        fun _ hx ↦ neg_ne_zero.mpr hx).continuousAt (isOpen_ne.mem_nhds hv_ne)
    refine (hc1.sub hc2).congr ?_
    filter_upwards [isOpen_ne.mem_nhds hv_ne] with x hx
    change Convex.radialFun (K : Set E) x - Convex.radialFun (K : Set E) (-x) =
      radExt x - radExt (-x)
    dsimp only [radExt]
    rw [sphereHomogeneousExt_neg_one_radialFun_eq_of_ne_zero K hx,
      sphereHomogeneousExt_neg_one_radialFun_eq_of_ne_zero K (neg_ne_zero.mpr hx)]
  have hnhds : ∀ᶠ x in 𝓝 v.1, g v.1 / 2 < g x :=
    hg_cont.eventually (Ioi_mem_nhds (half_lt_self hg_v))
  obtain ⟨r, hr_pos, hr_ball⟩ := Metric.nhds_basis_ball.eventually_iff.mp hnhds
  let χ : ContDiffBump v.1 := ⟨r / 2, r, half_pos hr_pos, half_lt_self hr_pos⟩
  let f : 𝓢(E, ℝ) := χ.hasCompactSupport.toSchwartzMap χ.contDiff
  let f_neg : 𝓢(E, ℝ) :=
    SchwartzMap.compCLMOfContinuousLinearEquiv ℝ (ContinuousLinearEquiv.neg ℝ) f
  let η : 𝓢(E, ℝ) := f - f_neg
  have hη_odd : ∀ x : E, η (-x) = -η x := fun x ↦ by
    change f (-x) - f (- -x) = -(f x - f (-x)); rw [neg_neg]; ring
  have hint_real : ∀ s : 𝓢(E, ℝ), Integrable (fun x : E ↦ s x * radExt x) volume := fun s ↦ by
    have hc := Convex.integrable_schwartz_mul_sphereHomogeneousExt
      (Convex.neg_one_mem_Ioo_neg_finrank hdim)
      (u := fun w : sphere (0 : E) 1 ↦ Convex.radialFun (K : Set E) w.1)
      (Convex.integrable_toSphere_of_continuous K.isStarBody.continuous_radialFun)
      (s.postcompCLM Complex.ofRealCLM)
    have heq : (fun x : E ↦ (s.postcompCLM Complex.ofRealCLM) x * (radExt x : ℂ)) =
        fun x ↦ ((s x * radExt x : ℝ) : ℂ) := by ext x; simp
    simpa [heq] using hc.re
  have hint_pos_f := hint_real f
  have hint_neg_f := hint_real f_neg
  have hemb : MeasurableEmbedding (Neg.neg : E → E) := (Homeomorph.neg E).measurableEmbedding
  have hint_refl : Integrable (fun x : E ↦ f x * radExt (-x)) volume := by
    have hint_map : Integrable (fun x : E ↦ f x * radExt (-x)) (Measure.map Neg.neg volume) :=
      (hemb.integrable_map_iff (μ := volume) (g := fun x ↦ f x * radExt (-x))).mpr <|
        hint_neg_f.congr (ae_of_all _ fun x ↦ by
          change f (-x) * radExt x = f (-x) * radExt (- -x); rw [neg_neg])
    rwa [Measure.map_neg_eq_self volume] at hint_map
  have hsub2 : (fun x : E ↦ f x * g x) = fun x ↦ f x * radExt x - f x * radExt (-x) := by
    ext x; dsimp only [g]; ring
  have hint_fg_eq : ∫ x : E, f x * g x = 0 := by
    have hη_eq := integral_odd_schwartz_mul_sphereHomogeneousExt_eq_zero hdim hpd η hη_odd
    have hswap : ∫ x : E, f_neg x * radExt x = ∫ x : E, f x * radExt (-x) := by
      calc ∫ x : E, f_neg x * radExt x
        _ = ∫ x : E, f (-x) * radExt x ∂Measure.map Neg.neg volume := by
          rw [Measure.map_neg_eq_self volume]; rfl
        _ = ∫ x : E, f (- -x) * radExt (-x) := hemb.integral_map _
        _ = ∫ x : E, f x * radExt (-x) :=
          integral_congr_ae (ae_of_all _ fun x ↦ by dsimp only; rw [neg_neg])
    have hsub1 : (fun x : E ↦ η x * radExt x) = fun x ↦ f x * radExt x - f_neg x * radExt x := by
      ext x; change (f x - f_neg x) * radExt x = _; ring
    rw [hsub1, integral_sub hint_pos_f hint_neg_f, hswap] at hη_eq
    rw [hsub2, integral_sub hint_pos_f hint_refl]
    exact hη_eq
  have hint_fg : Integrable (fun x : E ↦ f x * g x) volume := by
    rw [hsub2]; exact hint_pos_f.sub hint_refl
  have hfg_nonneg : ∀ x : E, 0 ≤ f x * g x := fun x ↦ by
    change 0 ≤ χ x * g x
    by_cases hx : x ∈ Metric.ball v.1 r
    · exact mul_nonneg χ.nonneg (by linarith [hr_ball hx])
    · have h0 : χ x = 0 := χ.zero_of_le_dist (by simpa [Metric.mem_ball, not_lt] using hx)
      simp [h0]
  have hfg_ball : ∀ x ∈ Metric.ball v.1 (r / 2), g v.1 / 2 ≤ f x * g x := fun x hx ↦ by
    have h1 : χ x = 1 := χ.one_of_mem_closedBall (Metric.ball_subset_closedBall hx)
    change χ x * g x ≥ _; rw [h1, one_mul]
    exact (hr_ball (Metric.ball_subset_ball (half_le_self hr_pos.le) hx)).le
  have hball_pos : 0 < volume.real (Metric.ball v.1 (r / 2)) :=
    ENNReal.toReal_pos (Metric.measure_ball_pos volume v.1 (half_pos hr_pos)).ne'
      measure_ball_lt_top.ne
  have hle1 :
      ∫ _ in Metric.ball v.1 (r / 2), g v.1 / 2 ≤ ∫ x in Metric.ball v.1 (r / 2), f x * g x :=
    setIntegral_mono_on (integrableOn_const measure_ball_lt_top.ne) hint_fg.integrableOn
      measurableSet_ball hfg_ball
  have hle2 : ∫ x in Metric.ball v.1 (r / 2), f x * g x ≤ ∫ x : E, f x * g x :=
    setIntegral_le_integral hint_fg (ae_of_all _ hfg_nonneg)
  rw [setIntegral_const, smul_eq_mul] at hle1
  nlinarith

end OriginSymmetryFromPositiveDefinite

section ConverseAndEquivalence

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private noncomputable def capKernel (δ t : ℝ) : ℝ := max 0 (|t| - (1 - δ))

private lemma continuous_capKernel (δ : ℝ) : Continuous (capKernel δ) :=
  continuous_const.max (continuous_abs.sub continuous_const)

private lemma capKernel_nonneg (δ t : ℝ) : 0 ≤ capKernel δ t := le_max_left _ _

private lemma capKernel_neg (δ t : ℝ) : capKernel δ (-t) = capKernel δ t := by
  simp [capKernel, abs_neg]

private lemma one_sub_lt_abs_of_capKernel_pos {δ t : ℝ} (ht : 0 < capKernel δ t) :
    1 - δ < |t| := by
  dsimp only [capKernel] at ht
  rcases lt_max_iff.mp ht with h0 | hgt <;> linarith

private noncomputable def capNorm (δ : ℝ) (θ₀ : sphere (0 : E) 1) : ℝ :=
  ∫ η : sphere (0 : E) 1, capKernel δ ⟪θ₀.1, η.1⟫_ℝ ∂(volume : Measure E).toSphere

private lemma capNorm_eq (δ : ℝ) (θ₀ θ₁ : sphere (0 : E) 1) :
    capNorm δ θ₀ = capNorm δ θ₁ := by
  let T : E ≃ₗᵢ[ℝ] E := (ℝ ∙ (θ₀.1 - θ₁.1))ᗮ.reflection
  have hTθ : T θ₀.1 = θ₁.1 := Submodule.reflection_sub_of_inner_comm
    (by rw [norm_eq_of_mem_sphere, norm_eq_of_mem_sphere]) (real_inner_comm _ _)
  have hinv := (Convex.toSphere_volume_isGroupInvariantMeasure (E := E)
    ⊤).integral_comp_toHomeomorphSphere (Subgroup.mem_top T)
    (fun η : sphere (0 : E) 1 ↦ capKernel δ ⟪θ₁.1, η.1⟫_ℝ)
  have hcongr : (fun η : sphere (0 : E) 1 ↦
        capKernel δ ⟪θ₁.1, (Convex.toHomeomorphSphere T η).1⟫_ℝ) =
      fun η ↦ capKernel δ ⟪θ₀.1, η.1⟫_ℝ := by
    ext η; change capKernel δ ⟪θ₁.1, T η.1⟫_ℝ = _; rw [← hTθ, T.inner_map_map]
  rw [hcongr] at hinv
  exact hinv

private lemma capNorm_pos {δ : ℝ} (hδ : 0 < δ) (θ₀ : sphere (0 : E) 1) :
    0 < capNorm δ θ₀ := by
  have hcont : Continuous (fun η : sphere (0 : E) 1 ↦ capKernel δ ⟪θ₀.1, η.1⟫_ℝ) :=
    (continuous_capKernel δ).comp (continuous_const.inner continuous_subtype_val)
  have hlt : (0 : ℝ) < capKernel δ ⟪θ₀.1, θ₀.1⟫_ℝ := by
    rw [real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere, one_pow]
    simpa [capKernel, max_eq_right hδ.le] using hδ
  simpa only [capNorm, integral_zero] using
    Convex.integral_toSphere_lt_of_continuous continuous_const hcont
      (fun η ↦ capKernel_nonneg δ _) ⟨θ₀, hlt⟩

private lemma continuous_integral_capKernel (δ : ℝ) (μ₀ : Measure (sphere (0 : E) 1))
    [IsFiniteMeasure μ₀] :
    Continuous (fun η : sphere (0 : E) 1 ↦
      ∫ θ : sphere (0 : E) 1, capKernel δ ⟪θ.1, η.1⟫_ℝ ∂μ₀) := by
  have : CompactSpace (sphere (0 : E) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_sphere (0 : E) 1)
  have hcont_joint : Continuous (fun p : sphere (0 : E) 1 × sphere (0 : E) 1 ↦
      capKernel δ ⟪p.1.1, p.2.1⟫_ℝ) :=
    (continuous_capKernel δ).comp
      ((continuous_subtype_val.comp continuous_fst).inner
        (continuous_subtype_val.comp continuous_snd))
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hcont_joint.continuousOn
  refine continuous_of_dominated (bound := fun _ ↦ C)
    (fun η ↦ ((continuous_capKernel δ).comp
      (continuous_subtype_val.inner continuous_const)).aestronglyMeasurable)
    (fun η ↦ ae_of_all _ fun θ ↦ hC (θ, η) (mem_univ _)) (integrable_const C)
    (ae_of_all _ fun θ ↦ (continuous_capKernel δ).comp
      (continuous_const.inner continuous_subtype_val))

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma abs_radialFun_sub_lt_of_capKernel_pos {K : StarBody E} (hK_sym : K.IsOriginSymmetric)
    {δ r t : ℝ} (hr : 0 < r) (hδ_r : 2 * δ < r ^ 2)
    (hr_uc : ∀ ⦃a b : sphere (0 : E) 1⦄, dist a b < r →
      dist (Convex.radialFun (K : Set E) a.1) (Convex.radialFun (K : Set E) b.1) < t)
    {v η : sphere (0 : E) 1} (hpos : 0 < capKernel δ ⟪v.1, η.1⟫_ℝ) :
    |Convex.radialFun (K : Set E) η.1 - Convex.radialFun (K : Set E) v.1| < t := by
  have hgt : 1 - δ < |⟪v.1, η.1⟫_ℝ| := one_sub_lt_abs_of_capKernel_pos hpos
  rcases le_total 0 ⟪v.1, η.1⟫_ℝ with hnn | hnp
  · rw [abs_of_nonneg hnn] at hgt
    have hdist_sq : dist η v ^ 2 < r ^ 2 := by
      rw [Subtype.dist_eq, dist_eq_norm, @norm_sub_sq_real, norm_eq_of_mem_sphere,
        norm_eq_of_mem_sphere]
      have hc : ⟪η.1, v.1⟫_ℝ = ⟪v.1, η.1⟫_ℝ := real_inner_comm _ _
      linarith
    simpa [Real.dist_eq] using hr_uc (lt_of_pow_lt_pow_left₀ 2 hr.le hdist_sq)
  · rw [abs_of_nonpos hnp] at hgt
    have hdist_sq : dist (-η) v ^ 2 < r ^ 2 := by
      rw [Subtype.dist_eq, dist_eq_norm]
      change ‖-η.1 - v.1‖ ^ 2 < r ^ 2
      rw [@norm_sub_sq_real, norm_neg, norm_eq_of_mem_sphere, norm_eq_of_mem_sphere, inner_neg_left]
      have hc : ⟪η.1, v.1⟫_ℝ = ⟪v.1, η.1⟫_ℝ := real_inner_comm _ _
      linarith
    have hu := hr_uc (lt_of_pow_lt_pow_left₀ 2 hr.le hdist_sq)
    rwa [Real.dist_eq, show ((-η : sphere (0 : E) 1) : E) = -η.1 from rfl,
      hK_sym.radialFun_neg η.1] at hu

/-- **Koldobsky's intersection-body characterization (converse)**: in dimension `n ≥ 2`, every
star body `K : StarBody E` whose radial tempered distribution `K.radialTemperedDistribution hdim`
is positive-definite is a Gardner--Zhang intersection body. -/
theorem isIntersectionBody_of_isPositiveDefinite (hdim : 2 ≤ Module.finrank ℝ E)
    {K : StarBody E} (hpd : (K.radialTemperedDistribution hdim).IsPositiveDefinite) :
    K.IsIntersectionBody hdim := by
  have hK_sym : K.IsOriginSymmetric :=
    isOriginSymmetric_of_isPositiveDefinite_radialTemperedDistribution hdim hpd
  rw [StarBody.isIntersectionBody_iff]
  refine ⟨hK_sym, fun ε hε ↦ ?_⟩
  have hK_cont : Continuous (fun v : sphere (0 : E) 1 ↦ Convex.radialFun (K : Set E) v.1) :=
    K.isStarBody.continuous_radialFun
  obtain ⟨μ₀, hμ₀_fin, hμ₀⟩ := Convex.exists_sphereMeasure_of_isPositiveDefinite_degree_neg_one
    hdim (Convex.integrable_toSphere_of_continuous hK_cont) hpd
  have : CompactSpace (sphere (0 : E) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_sphere (0 : E) 1)
  let e₀ : sphere (0 : E) 1 := ⟨(stdOrthonormalBasis ℝ E) ⟨0, by omega⟩, by
    rw [mem_sphere_zero_iff_norm, (stdOrthonormalBasis ℝ E).norm_eq_one]⟩
  obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn
    (Convex.continuous_funkTransform_of_continuous (E := E) (continuous_const (y := (1 : ℝ)))
      ).continuousOn
  set B₁ : ℝ := max B 1
  have hB₁_pos : 0 < B₁ := lt_of_lt_of_le zero_lt_one (le_max_right B 1)
  have hB_le : ∀ v : sphere (0 : E) 1, |Convex.funkTransform (fun _ ↦ (1 : ℝ)) v| ≤ B₁ :=
    fun v ↦ le_trans (by simpa [Real.norm_eq_abs] using hB v (mem_univ v)) (le_max_left B 1)
  obtain ⟨r, hr_pos, hr_uc⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous hK_cont) (ε / 3) (by positivity)
  set δ : ℝ := min (1 / 2) (min (r ^ 2 / 4) (ε / (3 * B₁)))
  have hδ_pos : 0 < δ := lt_min (by norm_num) (lt_min (by positivity) (by positivity))
  have hδ_r : 2 * δ < r ^ 2 := by
    have h1 : δ ≤ r ^ 2 / 4 := (min_le_right _ _).trans (min_le_left _ _)
    linarith [sq_pos_of_pos hr_pos]
  have hδ_B : (1 / 2 : ℝ) * δ * B₁ ≤ ε / 6 := by
    have h1 : δ ≤ ε / (3 * B₁) := (min_le_right _ _).trans (min_le_right _ _)
    calc (1 / 2 : ℝ) * δ * B₁
      _ ≤ (1 / 2 : ℝ) * (ε / (3 * B₁)) * B₁ := by gcongr
      _ = ε / 6 := by field_simp [hB₁_pos.ne']; norm_num
  set Z : ℝ := capNorm δ e₀
  have hZ_pos : 0 < Z := capNorm_pos hδ_pos e₀
  have hZ_eq : ∀ v : sphere (0 : E) 1, capNorm δ v = Z := fun v ↦ capNorm_eq δ v e₀
  let g : sphere (0 : E) 1 → ℝ := fun η ↦ ∫ θ : sphere (0 : E) 1, capKernel δ ⟪θ.1, η.1⟫_ℝ ∂μ₀
  have hg_cont : Continuous g := continuous_integral_capKernel δ μ₀
  let w : sphere (0 : E) 1 → ℝ := fun η ↦ δ + Z⁻¹ * g η
  have hw_cont : Continuous w := continuous_const.add (hg_cont.const_mul Z⁻¹)
  have hw_even : ∀ η : sphere (0 : E) 1, w (-η) = w η := fun η ↦ by
    dsimp only [w, g]; congr 2
    refine integral_congr_ae (ae_of_all _ fun θ ↦ ?_)
    change capKernel δ ⟪θ.1, -η.1⟫_ℝ = capKernel δ ⟪θ.1, η.1⟫_ℝ
    rw [inner_neg_right, capKernel_neg]
  have hw_pos : ∀ η : sphere (0 : E) 1, 0 < w η := fun η ↦ by
    have h1 : 0 ≤ Z⁻¹ * g η :=
      mul_nonneg (inv_nonneg.mpr hZ_pos.le) (integral_nonneg fun _ ↦ capKernel_nonneg δ _)
    linarith
  set n1 : ℝ := (Module.finrank ℝ E : ℝ) - 1
  have hn1_pos : 0 < n1 := by
    have : (2 : ℝ) ≤ (Module.finrank ℝ E : ℝ) := by exact_mod_cast hdim
    dsimp [n1]; linarith
  let fL : sphere (0 : E) 1 → ℝ := fun η ↦ (n1 * ((1 / 2 : ℝ) * w η)) ^ n1⁻¹
  have hfL_cont : Continuous fL :=
    ((hw_cont.const_mul (1 / 2 : ℝ)).const_mul n1).rpow_const
      fun _ ↦ Or.inr (inv_nonneg.mpr hn1_pos.le)
  have hfL_pos : ∀ η : sphere (0 : E) 1, 0 < fL η := fun η ↦
    Real.rpow_pos_of_pos (mul_pos hn1_pos (mul_pos (by norm_num) (hw_pos η))) _
  have hfL_even : ∀ η : sphere (0 : E) 1, fL (-η) = fL η := fun η ↦ by
    dsimp only [fL]; rw [hw_even η]
  let L : StarBody E :=
    ⟨Convex.starSetOfSphereFun fL, Convex.isStarBody_starSetOfSphereFun hfL_cont hfL_pos⟩
  refine ⟨L, StarBody.isOriginSymmetric_starSetOfSphereFun hfL_cont hfL_pos hfL_even, ?_⟩
  have hIL_rad : ∀ v : sphere (0 : E) 1,
      Convex.radialFun (L.lutwakIntersectionBody hdim : Set E) v.1 =
        (1 / 2 : ℝ) * Convex.funkTransform w v := fun v ↦ by
    rw [StarBody.radialFun_lutwakIntersectionBody_eq_inv_mul_funkTransform hdim L v]
    have hpow : (fun θ : sphere (0 : E) 1 ↦
          Convex.radialFun (L : Set E) θ.1 ^ (Module.finrank ℝ E - 1)) =
        fun θ ↦ n1 * ((1 / 2 : ℝ) * w θ) := by
      ext θ
      change Convex.radialFun (Convex.starSetOfSphereFun fL) θ.1 ^ (Module.finrank ℝ E - 1) = _
      rw [Convex.radialFun_starSetOfSphereFun (fun u ↦ (hfL_pos u).le) θ]
      dsimp only [fL]
      rw [← Real.rpow_natCast _ (Module.finrank ℝ E - 1),
        ← Real.rpow_mul (mul_pos hn1_pos (mul_pos (by norm_num) (hw_pos θ))).le,
        Nat.cast_sub (by omega : 1 ≤ Module.finrank ℝ E), Nat.cast_one,
        show n1⁻¹ * ((Module.finrank ℝ E : ℝ) - 1) = 1 from inv_mul_cancel₀ hn1_pos.ne',
        Real.rpow_one]
    rw [hpow, Convex.funkTransform_const_mul n1 (fun θ ↦ (1 / 2 : ℝ) * w θ) v, ← mul_assoc,
      inv_mul_cancel₀ hn1_pos.ne', one_mul, Convex.funkTransform_const_mul (1 / 2 : ℝ) w v]
  have hfunk_w : ∀ v : sphere (0 : E) 1,
      (1 / 2 : ℝ) * Convex.funkTransform w v =
        (1 / 2 : ℝ) * δ * Convex.funkTransform (fun _ ↦ (1 : ℝ)) v +
          Z⁻¹ * ∫ η : sphere (0 : E) 1,
            capKernel δ ⟪v.1, η.1⟫_ℝ * Convex.radialFun (K : Set E) η.1
            ∂(volume : Measure E).toSphere := fun v ↦ by
    have hsplit : Convex.funkTransform w v =
        δ * Convex.funkTransform (fun _ ↦ (1 : ℝ)) v + Z⁻¹ * Convex.funkTransform g v := by
      rw [show w = fun η ↦ δ + Z⁻¹ * g η from rfl,
        Convex.funkTransform_add continuous_const (hg_cont.const_mul Z⁻¹) v,
        Convex.funkTransform_const_mul Z⁻¹ g v,
        show Convex.funkTransform (fun _ : sphere (0 : E) 1 ↦ δ) v =
          δ * Convex.funkTransform (fun _ ↦ (1 : ℝ)) v by
          rw [Convex.funkTransform_const, Convex.funkTransform_const]; ring]
    have hg_swap : Convex.funkTransform g v =
        ∫ θ : sphere (0 : E) 1, Convex.funkTransform (fun u ↦ capKernel δ ⟪v.1, u.1⟫_ℝ) θ ∂μ₀ := by
      rw [Convex.funkTransform_def]
      have : CompactSpace (sphere (0 : (ℝ ∙ (v : E))ᗮ) 1) :=
        isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
      have hcont_joint : Continuous (Function.uncurry fun
          (z : sphere (0 : (ℝ ∙ (v : E))ᗮ) 1) (θ : sphere (0 : E) 1) ↦
            capKernel δ ⟪θ.1, (Convex.orthoSphereIncl v z).1⟫_ℝ) :=
        (continuous_capKernel δ).comp ((continuous_subtype_val.comp continuous_snd).inner
          (continuous_subtype_val.comp ((Convex.continuous_orthoSphereIncl v).comp continuous_fst)))
      rw [integral_integral_swap_of_hasCompactSupport hcont_joint
        (HasCompactSupport.of_compactSpace _)]
      refine integral_congr_ae (ae_of_all _ fun θ ↦ ?_)
      change Convex.funkTransform (fun u ↦ capKernel δ ⟪θ.1, u.1⟫_ℝ) v = _
      exact Convex.funkTransform_zonal_comm (capKernel δ) θ v
    let uv : sphere (0 : E) 1 → ℝ := fun η ↦ Z⁻¹ * capKernel δ ⟪v.1, η.1⟫_ℝ
    have huv_cont : Continuous uv :=
      ((continuous_capKernel δ).comp (continuous_const.inner continuous_subtype_val)).const_mul Z⁻¹
    have huv_even : ∀ η : sphere (0 : E) 1, uv (-η) = uv η := fun η ↦ by
      dsimp only [uv]; rw [show ((-η : sphere (0 : E) 1) : E) = -η.1 from rfl,
        inner_neg_right, capKernel_neg]
    have hparseval := Convex.spherical_parseval_fourier hdim
      (Convex.integrable_toSphere_of_continuous hK_cont) (fun φ ↦ (hμ₀ φ).2.2) huv_cont huv_even
    have hlhs_eq : (1 / 2 : ℝ) * (Z⁻¹ * Convex.funkTransform g v) =
        ∫ θ : sphere (0 : E) 1, (1 / 2 : ℝ) * Convex.funkTransform uv θ ∂μ₀ := by
      rw [hg_swap, ← integral_const_mul, ← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun θ ↦ ?_)
      have hfm : Convex.funkTransform uv θ =
          Z⁻¹ * Convex.funkTransform (fun u ↦ capKernel δ ⟪v.1, u.1⟫_ℝ) θ :=
        Convex.funkTransform_const_mul Z⁻¹ _ θ
      dsimp only; rw [hfm]
    have hrhs_eq : ∫ η : sphere (0 : E) 1, uv η * Convex.radialFun (K : Set E) η.1
        ∂(volume : Measure E).toSphere =
        Z⁻¹ * ∫ η : sphere (0 : E) 1,
          capKernel δ ⟪v.1, η.1⟫_ℝ * Convex.radialFun (K : Set E) η.1
          ∂(volume : Measure E).toSphere := by
      rw [← integral_const_mul]
      exact integral_congr_ae (ae_of_all _ fun η ↦ by dsimp only [uv]; ring)
    rw [hsplit, mul_add, hlhs_eq, hparseval, hrhs_eq]; ring
  have hdist_le : K.radialDist (L.lutwakIntersectionBody hdim) ≤ 2 * ε / 3 := by
    rw [K.radialDist_le_iff (by positivity)]
    intro v
    rw [hIL_rad v, hfunk_w v, abs_sub_comm]
    have hk_cont : Continuous (fun η : sphere (0 : E) 1 ↦ capKernel δ ⟪v.1, η.1⟫_ℝ) :=
      (continuous_capKernel δ).comp (continuous_const.inner continuous_subtype_val)
    have hZ_rad : Convex.radialFun (K : Set E) v.1 =
        Z⁻¹ * ∫ η : sphere (0 : E) 1,
          capKernel δ ⟪v.1, η.1⟫_ℝ * Convex.radialFun (K : Set E) v.1
          ∂(volume : Measure E).toSphere := by
      rw [integral_mul_const, ← mul_assoc]
      change _ = Z⁻¹ * capNorm δ v * Convex.radialFun (K : Set E) v.1
      rw [hZ_eq v, inv_mul_cancel₀ hZ_pos.ne', one_mul]
    have hdiff_eq : (1 / 2 : ℝ) * δ * Convex.funkTransform (fun _ ↦ (1 : ℝ)) v +
        Z⁻¹ * ∫ η : sphere (0 : E) 1,
          capKernel δ ⟪v.1, η.1⟫_ℝ * Convex.radialFun (K : Set E) η.1
          ∂(volume : Measure E).toSphere - Convex.radialFun (K : Set E) v.1 =
        (1 / 2 : ℝ) * δ * Convex.funkTransform (fun _ ↦ (1 : ℝ)) v +
          Z⁻¹ * ∫ η : sphere (0 : E) 1,
            capKernel δ ⟪v.1, η.1⟫_ℝ *
              (Convex.radialFun (K : Set E) η.1 - Convex.radialFun (K : Set E) v.1)
            ∂(volume : Measure E).toSphere := by
      conv_lhs => rhs; rw [hZ_rad]
      have hsub := integral_sub (μ := (volume : Measure E).toSphere)
        ((hk_cont.mul hK_cont).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _))
        ((hk_cont.mul (continuous_const (y := Convex.radialFun (K : Set E) v.1))
          ).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      dsimp only [Pi.mul_apply, Pi.sub_apply] at hsub
      rw [add_sub_assoc, ← mul_sub, ← hsub]
      congr 2; exact integral_congr_ae (ae_of_all _ fun η ↦ by dsimp only; ring)
    rw [hdiff_eq]
    have hpt : ∀ η : sphere (0 : E) 1,
        ‖capKernel δ ⟪v.1, η.1⟫_ℝ *
          (Convex.radialFun (K : Set E) η.1 - Convex.radialFun (K : Set E) v.1)‖ ≤
          capKernel δ ⟪v.1, η.1⟫_ℝ * (ε / 3) := fun η ↦ by
      rcases (capKernel_nonneg δ ⟪v.1, η.1⟫_ℝ).eq_or_lt with h0 | hpos
      · simp [← h0]
      · rw [Real.norm_eq_abs, abs_mul, abs_of_pos hpos]
        exact mul_le_mul_of_nonneg_left
          (abs_radialFun_sub_lt_of_capKernel_pos hK_sym hr_pos hδ_r hr_uc hpos).le hpos.le
    have hbd1 : |(1 / 2 : ℝ) * δ * Convex.funkTransform (fun _ ↦ (1 : ℝ)) v| ≤ ε / 6 := by
      rw [abs_mul, abs_of_nonneg (mul_nonneg (by positivity) hδ_pos.le)]
      exact (mul_le_mul_of_nonneg_left (hB_le v) (by positivity)).trans hδ_B
    have hbd2 : |Z⁻¹ * ∫ η : sphere (0 : E) 1, capKernel δ ⟪v.1, η.1⟫_ℝ *
          (Convex.radialFun (K : Set E) η.1 - Convex.radialFun (K : Set E) v.1)
          ∂(volume : Measure E).toSphere| ≤ ε / 3 := by
      rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr hZ_pos.le), ← Real.norm_eq_abs]
      have hmono :
          ‖∫ η : sphere (0 : E) 1, capKernel δ ⟪v.1, η.1⟫_ℝ *
            (Convex.radialFun (K : Set E) η.1 - Convex.radialFun (K : Set E) v.1)
            ∂(volume : Measure E).toSphere‖ ≤
          ∫ η : sphere (0 : E) 1, capKernel δ ⟪v.1, η.1⟫_ℝ * (ε / 3)
            ∂(volume : Measure E).toSphere :=
        (norm_integral_le_integral_norm _).trans (integral_mono
          ((hk_cont.mul (hK_cont.sub continuous_const)).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)).norm
          ((hk_cont.mul continuous_const).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)) hpt)
      rw [integral_mul_const] at hmono
      have hcap : ∫ η : sphere (0 : E) 1, capKernel δ ⟪v.1, η.1⟫_ℝ
          ∂(volume : Measure E).toSphere = Z := hZ_eq v
      calc Z⁻¹ * ‖∫ η : sphere (0 : E) 1, capKernel δ ⟪v.1, η.1⟫_ℝ *
            (Convex.radialFun (K : Set E) η.1 - Convex.radialFun (K : Set E) v.1)
            ∂(volume : Measure E).toSphere‖
        _ ≤ Z⁻¹ * (Z * (ε / 3)) := mul_le_mul_of_nonneg_left (hcap ▸ hmono)
          (inv_nonneg.mpr hZ_pos.le)
        _ = ε / 3 := by field_simp [hZ_pos.ne']
    exact (abs_add_le _ _).trans (by linarith)
  linarith

/-- **Koldobsky's theorem (1998, Theorem 1; 2005, Theorem 4.1)**: in dimension `n ≥ 2`, a star
body `K : StarBody E` is a Gardner--Zhang intersection body if and only if its radial tempered
distribution `K.radialTemperedDistribution hdim` is positive-definite. -/
theorem isIntersectionBody_iff_isPositiveDefinite (hdim : 2 ≤ Module.finrank ℝ E)
    (K : StarBody E) :
    K.IsIntersectionBody hdim ↔ (K.radialTemperedDistribution hdim).IsPositiveDefinite :=
  ⟨fun hK ↦ hK.isPositiveDefinite, fun hpd ↦ isIntersectionBody_of_isPositiveDefinite hdim hpd⟩

end ConverseAndEquivalence

end StarBody

namespace ConvexBody

/-- **Koldobsky's theorem for convex bodies**: in dimension `n ≥ 2`, a convex body `K` containing
`0` in its interior is a Gardner--Zhang intersection body if and only if the radial tempered
distribution `(K.toStarBody h0).radialTemperedDistribution hdim` is positive-definite. -/
theorem isIntersectionBody_iff_isPositiveDefinite {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (hdim : 2 ≤ Module.finrank ℝ E) (K : ConvexBody E) (h0 : (0 : E) ∈ interior (K : Set E)) :
    K.IsIntersectionBody hdim h0 ↔
      ((K.toStarBody h0).radialTemperedDistribution hdim).IsPositiveDefinite := by
  rw [ConvexBody.isIntersectionBody_iff, StarBody.isIntersectionBody_iff_isPositiveDefinite]

end ConvexBody

namespace StarBody

section Benchmarks

private lemma finrank_fin_three :
    2 ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) := by
  rw [finrank_euclideanSpace, Fintype.card_fin]; norm_num

private lemma toSphere_volume_univ_ne_zero {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (hd : 2 ≤ Module.finrank ℝ E) :
    (volume : Measure E).toSphere univ ≠ 0 ∧ (volume : Measure E).toSphere univ ≠ ⊤ := by
  rw [TauCeti.toSphere_volume_apply_univ]
  have hd_pos : 0 < (Module.finrank ℝ E : ℝ) / 2 := by
    have h1 : (2 : ℝ) ≤ Module.finrank ℝ E := Nat.ofNat_le_cast.mpr hd
    linarith
  have hc_pos : 0 < 2 * Real.pi ^ ((Module.finrank ℝ E : ℝ) / 2) /
      Real.Gamma ((Module.finrank ℝ E : ℝ) / 2) :=
    div_pos (mul_pos zero_lt_two (Real.rpow_pos_of_pos Real.pi_pos _))
      (Real.Gamma_pos_of_pos hd_pos)
  exact ⟨(ENNReal.ofReal_pos.mpr hc_pos).ne', ENNReal.ofReal_ne_top⟩

private lemma integral_pow_two_mul_inner_toSphere {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (hd : 2 ≤ Module.finrank ℝ E) (v : E) (k : ℕ) :
    ∫ u : sphere (0 : E) 1, ⟪v, (u : E)⟫_ℝ ^ (2 * k) ∂(volume : Measure E).toSphere =
      (volume : Measure E).toSphere.real univ * ‖v‖ ^ (2 * k) *
        ∏ i ∈ Finset.range k,
          ((1 : ℝ) / 2 + i) / ((1 : ℝ) / 2 + ((Module.finrank ℝ E : ℝ) - 1) / 2 + i) := by
  obtain ⟨hne0, hnetop⟩ := toSphere_volume_univ_ne_zero hd
  have hpos : 0 < ((volume : Measure E).toSphere univ).toReal := ENNReal.toReal_pos hne0 hnetop
  have hb_pos : 0 < ((Module.finrank ℝ E : ℝ) - 1) / 2 := by
    have h1 : (2 : ℝ) ≤ Module.finrank ℝ E := Nat.ofNat_le_cast.mpr hd
    linarith
  have hto : ∀ f : sphere (0 : E) 1 → ℝ,
      ∫ u : sphere (0 : E) 1, f u ∂(volume : Measure E).toSphere =
        (volume : Measure E).toSphere.real univ *
          ∫ u : sphere (0 : E) 1, f u ∂TauCeti.Probability.uniformSphereMeasure E := fun f ↦ by
    rw [TauCeti.Probability.uniformSphereMeasure_def, integral_smul_measure, smul_eq_mul,
      ENNReal.toReal_inv, Measure.real, ← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul]
  rw [hto]
  simp_rw [fun u : sphere (0 : E) 1 ↦ pow_mul ⟪v, (u : E)⟫_ℝ 2 k]
  have hm1 : AEMeasurable (fun u : sphere (0 : E) 1 ↦ ⟪v, (u : E)⟫_ℝ ^ 2)
      (TauCeti.Probability.uniformSphereMeasure E) :=
    ((continuous_const.inner continuous_subtype_val).pow 2).aemeasurable
  have hm2 : AEMeasurable (fun x : ℝ ↦ ‖v‖ ^ 2 * x)
      (ProbabilityTheory.betaMeasure (1 / 2) (((Module.finrank ℝ E : ℝ) - 1) / 2)) :=
    (continuous_const.mul continuous_id').aemeasurable
  rw [← integral_map hm1 ((continuous_pow k).aestronglyMeasurable),
    TauCeti.Probability.map_sq_inner_uniformSphereMeasure hd v,
    integral_map hm2 ((continuous_pow k).aestronglyMeasurable)]
  simp_rw [fun x : ℝ ↦ show (‖v‖ ^ 2 * x) ^ k = ‖v‖ ^ (2 * k) * x ^ k by rw [mul_pow, ← pow_mul]]
  rw [integral_const_mul,
    TauCeti.Probability.integral_pow_betaMeasure_eq_prod (by norm_num) hb_pos, mul_assoc]

private lemma funkTransform_coord_two_sq_fin_three (v : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    Convex.funkTransform (fun w : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦ (w.1 2) ^ 2) v =
      Real.pi * (1 - (v.1 2) ^ 2) := by
  let e₂ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single (2 : Fin 3) (1 : ℝ)
  have hfin : Module.finrank ℝ (ℝ ∙ (v : EuclideanSpace ℝ (Fin 3)))ᗮ = 2 := by
    have h1 := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ (v : EuclideanSpace ℝ (Fin 3)))
    rw [finrank_span_singleton (ne_zero_of_sphere_one_aux v), finrank_euclideanSpace_fin] at h1
    omega
  let w_proj : (ℝ ∙ (v : EuclideanSpace ℝ (Fin 3)))ᗮ :=
    ⟨e₂ - ⟪e₂, v.1⟫_ℝ • v.1, Submodule.mem_orthogonal_singleton_iff_inner_left.mpr <| by
      rw [inner_sub_left, inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq,
        mem_sphere_zero_iff_norm.mp v.2]; ring⟩
  have hcongr : ∀ u : sphere (0 : (ℝ ∙ (v : EuclideanSpace ℝ (Fin 3)))ᗮ) 1,
      ((Convex.orthoSphereIncl v u).1 2) ^ 2 =
        ⟪w_proj, (u : (ℝ ∙ (v : EuclideanSpace ℝ (Fin 3)))ᗮ)⟫_ℝ ^ (2 * 1) := fun u ↦ by
    have horth : ⟪v.1, (Convex.orthoSphereIncl v u).1⟫_ℝ = 0 := by
      rw [real_inner_comm]; exact Convex.inner_orthoSphereIncl_eq_zero v u
    have hinner : ⟪w_proj, (u : (ℝ ∙ (v : EuclideanSpace ℝ (Fin 3)))ᗮ)⟫_ℝ =
        ⟪e₂, (Convex.orthoSphereIncl v u).1⟫_ℝ := by
      change ⟪e₂ - ⟪e₂, v.1⟫_ℝ • v.1, (Convex.orthoSphereIncl v u).1⟫_ℝ = _
      rw [inner_sub_left, inner_smul_left, RCLike.conj_to_real, horth, mul_zero, sub_zero]
    rw [hinner]; simp [e₂, EuclideanSpace.inner_single_left]
  have hvol : (volume : Measure (ℝ ∙ (v : EuclideanSpace ℝ (Fin 3)))ᗮ).toSphere.real univ =
      2 * Real.pi := by
    have h1 := Convex.funkTransform_const (1 : ℝ) v
    rw [Convex.funkTransform_const_one_fin_three v, mul_one] at h1; exact h1.symm
  have hnorm : ‖w_proj‖ ^ (2 * 1) = 1 - (v.1 2) ^ 2 := by
    change ‖e₂ - ⟪e₂, v.1⟫_ℝ • v.1‖ ^ (2 * 1) = 1 - (v.1 2) ^ 2
    rw [mul_one, @norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
      mem_sphere_zero_iff_norm.mp v.2, one_pow, mul_one, inner_smul_right]
    simp [e₂, EuclideanSpace.inner_single_left]; ring
  rw [Convex.funkTransform_def]
  simp_rw [hcongr]
  rw [integral_pow_two_mul_inner_toSphere hfin.ge w_proj 1, hvol, hfin, hnorm]
  norm_num [Finset.prod_range_succ]; ring

private lemma integral_coord_two_pow_fin_three (k : ℕ) :
    ∫ v : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, (v.1 2) ^ (2 * k)
      ∂(volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere =
      (volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere.real univ *
        ∏ i ∈ Finset.range k, ((1 : ℝ) / 2 + i) / (3 / 2 + i) := by
  let e₂ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single (2 : Fin 3) (1 : ℝ)
  have hinner : ∀ v : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      (v.1 2) ^ (2 * k) = ⟪e₂, v.1⟫_ℝ ^ (2 * k) := fun v ↦ by
    simp [e₂, EuclideanSpace.inner_single_left]
  simp_rw [hinner]
  rw [integral_pow_two_mul_inner_toSphere finrank_fin_three e₂ k]
  have he₂ : ‖e₂‖ = 1 := by simp [e₂]
  rw [he₂, one_pow, mul_one, finrank_euclideanSpace_fin]
  norm_num [mul_assoc]

/-- Positive-definiteness benchmark in $\mathbb{R}^3$: the radial tempered distribution of the
unit closed ball $\overline{B}(0, 1) \subseteq \mathbb{R}^3$ is positive-definite. -/
theorem isPositiveDefinite_radialTemperedDistribution_closedBall_fin_three :
    ((StarBody.closedBall (E := EuclideanSpace ℝ (Fin 3)) 1
      zero_lt_one).radialTemperedDistribution
        (by rw [finrank_euclideanSpace, Fintype.card_fin]; norm_num)).IsPositiveDefinite :=
  (StarBody.isIntersectionBody_closedBall finrank_fin_three zero_lt_one).isPositiveDefinite

/-- Negative-definiteness benchmark in $\mathbb{R}^3$: any star body $K \subseteq \mathbb{R}^3$
with radial profile $\rho_K(v) = 1 + 6 v_2^2$ on $S^2$ fails to have a positive-definite radial
tempered distribution (and hence is not an intersection body). -/
theorem not_isPositiveDefinite_radialTemperedDistribution_of_prolate_fin_three
    (K : StarBody (EuclideanSpace ℝ (Fin 3)))
    (hK : ∀ v : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      Convex.radialFun (K : Set (EuclideanSpace ℝ (Fin 3))) v.1 = 1 + 6 * (v.1 2) ^ 2) :
    ¬ (K.radialTemperedDistribution
      (by rw [finrank_euclideanSpace, Fintype.card_fin]; norm_num)).IsPositiveDefinite := by
  intro hpd
  have hK_cont : Continuous (fun v : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
      Convex.radialFun (K : Set (EuclideanSpace ℝ (Fin 3))) v.1) :=
    K.isStarBody.continuous_radialFun
  obtain ⟨μ₀, _, hμ₀⟩ := Convex.exists_sphereMeasure_of_isPositiveDefinite_degree_neg_one
    finrank_fin_three (Convex.integrable_toSphere_of_continuous hK_cont) hpd
  let u : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → ℝ := fun ξ ↦ 1 - 2 * (ξ.1 2) ^ 2
  have hc2 : Continuous (fun ξ : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦ ξ.1 2) :=
    (PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) 2).comp continuous_subtype_val
  have hu_cont : Continuous u := continuous_const.sub ((hc2.pow 2).const_mul 2)
  have hu_even : ∀ ξ : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, u (-ξ) = u ξ := fun ξ ↦ by
    dsimp only [u]; simp
  have hfunk_u : ∀ θ : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      Convex.funkTransform u θ = 2 * Real.pi * (θ.1 2) ^ 2 := fun θ ↦ by
    dsimp only [u]
    rw [Convex.funkTransform_sub (f := fun _ ↦ (1 : ℝ))
        (g := fun ξ : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦ 2 * (ξ.1 2) ^ 2)
        continuous_const ((hc2.pow 2).const_mul 2) θ,
      Convex.funkTransform_const_one_fin_three θ,
      Convex.funkTransform_const_mul 2
        (fun ξ : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦ (ξ.1 2) ^ 2) θ,
      funkTransform_coord_two_sq_fin_three θ]
    ring
  have h_lhs_nonneg : 0 ≤ ∫ θ : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      (1 / 2 : ℝ) * Convex.funkTransform u θ ∂μ₀ :=
    integral_nonneg fun θ ↦ by rw [hfunk_u θ]; positivity
  have hparseval := Convex.spherical_parseval_fourier finrank_fin_three
    (Convex.integrable_toSphere_of_continuous hK_cont) (fun φ ↦ (hμ₀ φ).2.2) hu_cont hu_even
  rw [hparseval] at h_lhs_nonneg
  have h2 := integral_coord_two_pow_fin_three 1
  have h4 := integral_coord_two_pow_fin_three 2
  norm_num [Finset.prod_range_succ] at h2 h4
  have hi0 : Integrable (fun _ : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦ (1 : ℝ))
      (volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere :=
    Convex.integrable_toSphere_of_continuous continuous_const
  have hi2 : Integrable (fun v : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦ 4 * (v.1 2) ^ 2)
      (volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere :=
    (Convex.integrable_toSphere_of_continuous (hc2.pow 2)).const_mul 4
  have hi4 : Integrable (fun v : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦ (-12) * (v.1 2) ^ 4)
      (volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere :=
    (Convex.integrable_toSphere_of_continuous (hc2.pow 4)).const_mul (-12)
  have hi02 : Integrable (fun v : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
      1 + 4 * (v.1 2) ^ 2) (volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere :=
    hi0.add hi2
  have hrhs_eq : ∫ v : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      u v * Convex.radialFun (K : Set (EuclideanSpace ℝ (Fin 3))) v.1
      ∂(volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere =
      (-1 / 15 : ℝ) * (volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere.real univ := by
    have hcongr : (fun v : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
          u v * Convex.radialFun (K : Set (EuclideanSpace ℝ (Fin 3))) v.1) =
        fun v ↦ (1 + 4 * (v.1 2) ^ 2) + (-12) * (v.1 2) ^ 4 := by
      ext v; dsimp only [u]; rw [hK v]; ring
    rw [hcongr, integral_add hi02 hi4, integral_add hi0 hi2, integral_const_mul,
      integral_const_mul, integral_const, smul_eq_mul, mul_one, h2, h4,
      Measure.toSphere_real_apply_univ, finrank_euclideanSpace_fin]
    push_cast; ring
  have hvol_pos : 0 < (volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere.real univ :=
    Convex.toSphere_volume_real_univ_pos (by norm_num)
  linarith

/-- Explicit origin-symmetric smooth star body in $\mathbb{R}^3$ whose radial tempered
distribution is not positive-definite (and which is therefore not an intersection body). -/
theorem exists_isOriginSymmetric_not_isPositiveDefinite_fin_three :
    ∃ K : StarBody (EuclideanSpace ℝ (Fin 3)), K.IsOriginSymmetric ∧
      ¬ (K.radialTemperedDistribution
        (by rw [finrank_euclideanSpace, Fintype.card_fin]; norm_num)).IsPositiveDefinite := by
  let f : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → ℝ := fun v ↦ 1 + 6 * (v.1 2) ^ 2
  have hf_cont : Continuous f :=
    continuous_const.add (((((PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) 2).comp
      continuous_subtype_val).pow 2)).const_mul 6)
  have hf_pos : ∀ v, 0 < f v := fun v ↦ by dsimp only [f]; positivity
  have hf_even : ∀ v, f (-v) = f v := fun v ↦ by dsimp only [f]; simp
  let K : StarBody (EuclideanSpace ℝ (Fin 3)) :=
    ⟨Convex.starSetOfSphereFun f, Convex.isStarBody_starSetOfSphereFun hf_cont hf_pos⟩
  refine ⟨K, StarBody.isOriginSymmetric_starSetOfSphereFun hf_cont hf_pos hf_even,
    not_isPositiveDefinite_radialTemperedDistribution_of_prolate_fin_three K fun v ↦ ?_⟩
  exact Convex.radialFun_starSetOfSphereFun (fun u ↦ (hf_pos u).le) v

end Benchmarks

end StarBody
