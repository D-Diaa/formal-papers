module

public import PaperLib.Analysis.MvPolynomial.SphericalPolarSlice

import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real

/-!
# Pointwise Spherical Translation Operator

On $\mathbb{S}^{n-1} \subset \mathbb{R}^n$ (`Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1`) with
polar surface measure `volume.toSphere` (`σₛ n`) and uniform probability measure
`uniformSphereMeasure`, we define and establish the pointwise, $L^1$, and $L^p$ properties of the
**spherical translation operator $S_\theta$** (`sphericalTranslationFun`):
geodesic sphere average over $\{y \in \mathbb{S}^{n-1} : \langle x, y \rangle = \cos \theta\}$,
frame-independence and $O(n)$-equivariance, geodesic support property, continuity for continuous
functions, polar-slice integral identity, self-adjointness, and $L^p$ contraction for all
$1 \le p \le \infty$.

## Main declarations

* `MvPolynomial.sphericalTranslationFun`, `MvPolynomial.sphericalTranslationFun_def`,
  `MvPolynomial.sphericalTranslationFun_eq_of_isometry`,
  `MvPolynomial.sphericalTranslationFun_comp_isometry`,
  `MvPolynomial.sphericalTranslationFun_zero`, `MvPolynomial.sphericalTranslationFun_neg`,
  `MvPolynomial.sphericalTranslationFun_eq_zero_of_eq_zero_on_geodesicSphere`,
  `MvPolynomial.sphericalTranslationFun_eq_zero_on_cap`,
  `MvPolynomial.continuous_sphericalTranslationFun`,
  `MvPolynomial.integral_toSphere_mul_zonal_eq_intervalIntegral_sphericalTranslationFun`,
  `MvPolynomial.integral_sphericalTranslationFun_mul_eq`,
  `MvPolynomial.eLpNorm_sphericalTranslationFun_le`,
  `MvPolynomial.memLp_sphericalTranslationFun`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Metric Set TauCeti TauCeti.Probability Filter
open scoped ENNReal Nat RealInnerProductSpace Topology

namespace MvPolynomial

local macro "𝔼 " n:term:arg : term => `(EuclideanSpace ℝ (Fin $n))
local macro "𝕊 " n:term:arg : term => `(sphere (0 : EuclideanSpace ℝ (Fin $n)) 1)
local macro "σₛ " n:term:arg : term =>
  `(MeasureTheory.Measure.toSphere (volume : Measure (EuclideanSpace ℝ (Fin $n))))

/-! ### Section 1: Pointwise spherical translation operator $S_\theta$ -/

section SphericalTranslationFun

/-- The spherical translation operator $S_\theta f(x)$ on $\mathbb{S}^{n-1}$: the normalized
average of $f$ over $\{y \in \mathbb{S}^{n-1} : \langle x, y \rangle = \cos \theta\}$.
For $n = 0$ (degenerate), totalized to $0$. -/
def sphericalTranslationFun (n : ℕ) (θ : ℝ) (f : (𝕊 n) → ℝ) (x : 𝕊 n) : ℝ :=
  if hn : 1 ≤ n then
    ∫ ξ : 𝕊 (n - 1), f (geodesicPoint hn θ x ξ) ∂uniformSphereMeasure (𝔼 (n - 1))
  else 0

/-- Definitional unfolding of `MvPolynomial.sphericalTranslationFun` for `1 ≤ n`. -/
theorem sphericalTranslationFun_def {n : ℕ} (hn : 1 ≤ n) (θ : ℝ) (f : (𝕊 n) → ℝ) (x : 𝕊 n) :
    sphericalTranslationFun n θ f x =
      ∫ ξ : 𝕊 (n - 1), f (geodesicPoint hn θ x ξ) ∂uniformSphereMeasure (𝔼 (n - 1)) := by
  simp [sphericalTranslationFun, hn]

/-- Frame-independence of `sphericalTranslationFun`: any orthogonal map `U : 𝔼 n ≃ₗᵢ[ℝ] 𝔼 n`
sending `e_0` to `x` computes the exact same geodesic sphere average. -/
theorem sphericalTranslationFun_eq_of_isometry {n : ℕ} (hn : 1 ≤ n) (θ : ℝ) (x : 𝕊 n)
    (U : (𝔼 n) ≃ₗᵢ[ℝ] (𝔼 n)) (hU : U (northPoleS hn : 𝔼 n) = (x : 𝔼 n))
    {f : (𝕊 n) → ℝ} (hf : StronglyMeasurable f) :
    sphericalTranslationFun n θ f x =
      ∫ ξ : 𝕊 (n - 1), f ⟨Real.cos θ • (x : 𝔼 n) + Real.sin θ • U (tailEmbed hn (ξ : 𝔼 (n - 1))),
        mem_sphere_zero_iff_norm.mpr <| norm_cos_smul_add_sin_smul θ (x : 𝔼 n) _
          (norm_eq_of_mem_sphere x)
          (by rw [U.norm_map, (tailEmbed hn).norm_map, norm_eq_of_mem_sphere ξ])
          (by rw [← hU, U.inner_map_map, inner_northPoleS_tailEmbed])⟩
        ∂uniformSphereMeasure (𝔼 (n - 1)) := by
  rw [sphericalTranslationFun_def hn]
  let φU : 𝕊 (n - 1) → 𝕊 n := fun ξ ↦
    ⟨Real.cos θ • (x : 𝔼 n) + Real.sin θ • U (tailEmbed hn (ξ : 𝔼 (n - 1))),
      mem_sphere_zero_iff_norm.mpr <| norm_cos_smul_add_sin_smul θ (x : 𝔼 n) _
        (norm_eq_of_mem_sphere x)
        (by rw [U.norm_map, (tailEmbed hn).norm_map, norm_eq_of_mem_sphere ξ])
        (by rw [← hU, U.inner_map_map, inner_northPoleS_tailEmbed])⟩
  have hφU_meas : Measurable φU := by
    refine Continuous.measurable (Continuous.subtype_mk ?_ _)
    exact continuous_const.add (continuous_smul.comp (continuous_const.prodMk
      (U.continuous.comp ((tailEmbed hn).continuous.comp continuous_subtype_val))))
  rw [← integral_map (continuous_geodesicPoint_right hn θ x).measurable.aemeasurable
      hf.aestronglyMeasurable,
    map_geodesicPoint_eq_of_isometry hn θ x U hU,
    integral_map hφU_meas.aemeasurable hf.aestronglyMeasurable]

/-- $O(n)$-equivariance of `sphericalTranslationFun`: for any orthogonal map `Q : 𝔼 n ≃ₗᵢ[ℝ] 𝔼 n`,
`S_θ (f ∘ Q) x = S_θ f (Q x)`. -/
theorem sphericalTranslationFun_comp_isometry {n : ℕ} (hn : 1 ≤ n) (θ : ℝ)
    (Q : (𝔼 n) ≃ₗᵢ[ℝ] (𝔼 n)) {f : (𝕊 n) → ℝ} (hf : StronglyMeasurable f) (x : 𝕊 n) :
    sphericalTranslationFun n θ (fun y ↦ f ⟨Q (y : 𝔼 n), by simp⟩) x =
      sphericalTranslationFun n θ f ⟨Q (x : 𝔼 n), by simp⟩ := by
  let Qx : 𝕊 n := ⟨Q (x : 𝔼 n), by simp⟩
  let U : (𝔼 n) ≃ₗᵢ[ℝ] (𝔼 n) := (householderEquiv hn x).trans Q
  have hU : U (northPoleS hn : 𝔼 n) = (Qx : 𝔼 n) := by
    simp [U, Qx, householderEquiv_northPole]
  rw [sphericalTranslationFun_eq_of_isometry hn θ Qx U hU hf, sphericalTranslationFun_def hn]
  refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
  dsimp only
  congr 1; apply Subtype.ext
  change Q (Real.cos θ • (x : 𝔼 n) +
    Real.sin θ • householderEquiv hn x (tailEmbed hn (ξ : 𝔼 (n - 1)))) =
    Real.cos θ • Q (x : 𝔼 n) +
      Real.sin θ • Q (householderEquiv hn x (tailEmbed hn (ξ : 𝔼 (n - 1))))
  rw [map_add, map_smul, map_smul]

/-- At `θ = 0`, `sphericalTranslationFun n 0 f x = f x` (`2 ≤ n`). -/
@[simp, grind =] theorem sphericalTranslationFun_zero {n : ℕ} (hn : 2 ≤ n) (f : (𝕊 n) → ℝ)
    (x : 𝕊 n) : sphericalTranslationFun n 0 f x = f x := by
  have hn1 : 1 ≤ n := by omega
  have := nontrivial_euclideanSpace_of_one_le (by omega : 1 ≤ n - 1)
  rw [sphericalTranslationFun_def hn1]
  have hpt : ∀ ξ : 𝕊 (n - 1), geodesicPoint hn1 0 x ξ = x := fun ξ ↦ by
    apply Subtype.ext; simp [geodesicPoint_val]
  simp_rw [hpt]; simp

/-- Evenness in `θ`: `S_{-θ} f = S_θ f` (`1 ≤ n`). -/
@[simp, grind =] theorem sphericalTranslationFun_neg {n : ℕ} (hn : 1 ≤ n) (θ : ℝ)
    {f : (𝕊 n) → ℝ} (hf : StronglyMeasurable f) (x : 𝕊 n) :
    sphericalTranslationFun n (-θ) f x = sphericalTranslationFun n θ f x := by
  rw [sphericalTranslationFun_def hn, sphericalTranslationFun_def hn]
  let negL : 𝔼 (n - 1) ≃ₗᵢ[ℝ] 𝔼 (n - 1) := LinearIsometryEquiv.neg ℝ
  let negS : 𝕊 (n - 1) → 𝕊 (n - 1) := Subtype.map negL (fun ξ hξ ↦ by simpa using hξ)
  have hcomp : ∀ ξ : 𝕊 (n - 1), geodesicPoint hn (-θ) x ξ = geodesicPoint hn θ x (negS ξ) :=
    fun ξ ↦ Subtype.ext (by
      have hneg : ((negS ξ : 𝕊 (n - 1)) : 𝔼 (n - 1)) = -(ξ : 𝔼 (n - 1)) := rfl
      simp only [geodesicPoint_val, Real.cos_neg, Real.sin_neg, hneg, map_neg, smul_neg, neg_smul])
  simp_rw [hcomp]
  have hmeas_negS : Measurable negS := negL.continuous.measurable.subtype_map _
  have hmap := integral_map (μ := uniformSphereMeasure (𝔼 (n - 1))) hmeas_negS.aemeasurable
    (f := fun ξ ↦ f (geodesicPoint hn θ x ξ))
    (hf.comp_measurable (continuous_geodesicPoint_right hn θ x).measurable).aestronglyMeasurable
  rw [negL.map_uniformSphereMeasure] at hmap
  exact hmap.symm

/-- Geodesic sphere support property: if `f y = 0` for all `y ∈ 𝕊 n` with `⟪x, y⟫ = cos θ`,
then `sphericalTranslationFun n θ f x = 0`. -/
theorem sphericalTranslationFun_eq_zero_of_eq_zero_on_geodesicSphere {n : ℕ} (hn : 1 ≤ n)
    (θ : ℝ) {f : (𝕊 n) → ℝ} (x : 𝕊 n)
    (hzero : ∀ y : 𝕊 n, ⟪(x : 𝔼 n), (y : 𝔼 n)⟫ = Real.cos θ → f y = 0) :
    sphericalTranslationFun n θ f x = 0 := by
  rw [sphericalTranslationFun_def hn]
  have h0 : ∀ ξ : 𝕊 (n - 1), f (geodesicPoint hn θ x ξ) = 0 := fun ξ ↦
    hzero _ (inner_geodesicPoint hn θ x ξ)
  simp_rw [h0]; exact integral_zero _ _

/-- Spherical triangle inequality for geodesic distance `arccos ⟪·, ·⟫` on `𝕊 n`. -/
private lemma arccos_inner_le_add {n : ℕ} (x y z : 𝕊 n) :
    Real.arccos ⟪(x : 𝔼 n), (y : 𝔼 n)⟫ ≤
      Real.arccos ⟪(x : 𝔼 n), (z : 𝔼 n)⟫ + Real.arccos ⟪(z : 𝔼 n), (y : 𝔼 n)⟫ := by
  set a : ℝ := Real.arccos ⟪(x : 𝔼 n), (z : 𝔼 n)⟫
  set b : ℝ := Real.arccos ⟪(z : 𝔼 n), (y : 𝔼 n)⟫
  by_cases hab : a + b ≤ Real.pi
  · have hxz := inner_mem_Icc_of_mem_sphere x z
    have hzy := inner_mem_Icc_of_mem_sphere z y
    let u : 𝔼 n := (x : 𝔼 n) - ⟪(x : 𝔼 n), (z : 𝔼 n)⟫ • (z : 𝔼 n)
    let v : 𝔼 n := (y : 𝔼 n) - ⟪(z : 𝔼 n), (y : 𝔼 n)⟫ • (z : 𝔼 n)
    have hu_sq : ‖u‖ ^ 2 = 1 - ⟪(x : 𝔼 n), (z : 𝔼 n)⟫ ^ 2 := by
      simp only [u, norm_sub_sq_real, norm_eq_of_mem_sphere x, one_pow, inner_smul_right,
        norm_smul, norm_eq_of_mem_sphere z, mul_one, Real.norm_eq_abs, sq_abs]
      ring
    have hv_sq : ‖v‖ ^ 2 = 1 - ⟪(z : 𝔼 n), (y : 𝔼 n)⟫ ^ 2 := by
      simp only [v, norm_sub_sq_real, norm_eq_of_mem_sphere y, one_pow, inner_smul_right,
        real_inner_comm (y : 𝔼 n) (z : 𝔼 n), norm_smul, norm_eq_of_mem_sphere z, mul_one,
        Real.norm_eq_abs, sq_abs]
      ring
    have huv : ⟪u, v⟫ =
        ⟪(x : 𝔼 n), (y : 𝔼 n)⟫ - ⟪(x : 𝔼 n), (z : 𝔼 n)⟫ * ⟪(z : 𝔼 n), (y : 𝔼 n)⟫ := by
      simp only [u, v, inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
        real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere z, one_pow, mul_one,
        real_inner_comm (y : 𝔼 n) (z : 𝔼 n), RCLike.conj_to_real]
      ring
    have hcs : |⟪u, v⟫| ≤ Real.sin a * Real.sin b := by
      calc |⟪u, v⟫| ≤ ‖u‖ * ‖v‖ := abs_real_inner_le_norm u v
        _ = Real.sqrt (‖u‖ ^ 2) * Real.sqrt (‖v‖ ^ 2) := by
          rw [Real.sqrt_sq (norm_nonneg u), Real.sqrt_sq (norm_nonneg v)]
        _ = Real.sin a * Real.sin b := by rw [hu_sq, hv_sq, Real.sin_arccos, Real.sin_arccos]
    have hcos_le : Real.cos (a + b) ≤ ⟪(x : 𝔼 n), (y : 𝔼 n)⟫ := by
      rw [Real.cos_add, Real.cos_arccos hxz.1 hxz.2, Real.cos_arccos hzy.1 hzy.2]
      linarith [(abs_le.mp hcs).1, huv]
    rw [← Real.arccos_cos (add_nonneg (Real.arccos_nonneg _) (Real.arccos_nonneg _)) hab]
    exact Real.arccos_le_arccos hcos_le
  · exact (Real.arccos_le_pi _).trans (le_of_not_ge hab)

/-- Geodesic cap support property: if `f` vanishes on the geodesic ball `{y : arccos ⟪x, y⟫ ≤ R}`,
then `sphericalTranslationFun n θ f` vanishes on `{z : arccos ⟪x, z⟫ ≤ R - |θ|}`. -/
theorem sphericalTranslationFun_eq_zero_on_cap {n : ℕ} (hn : 1 ≤ n) (θ R : ℝ) {f : (𝕊 n) → ℝ}
    (x : 𝕊 n) (hzero : ∀ y : 𝕊 n, Real.arccos ⟪(x : 𝔼 n), (y : 𝔼 n)⟫ ≤ R → f y = 0)
    {z : 𝕊 n} (hz : Real.arccos ⟪(x : 𝔼 n), (z : 𝔼 n)⟫ ≤ R - |θ|) :
    sphericalTranslationFun n θ f z = 0 := by
  refine sphericalTranslationFun_eq_zero_of_eq_zero_on_geodesicSphere hn θ z fun y hy ↦ hzero y ?_
  have hcos_le : Real.arccos (Real.cos θ) ≤ |θ| := by
    rw [← Real.cos_abs]
    by_cases hpi : |θ| ≤ Real.pi
    · rw [Real.arccos_cos (abs_nonneg θ) hpi]
    · exact (Real.arccos_le_pi _).trans (le_of_not_ge hpi)
  have hzy : Real.arccos ⟪(z : 𝔼 n), (y : 𝔼 n)⟫ ≤ |θ| := by rw [hy]; exact hcos_le
  linarith [arccos_inner_le_add x y z]

/-- Joint continuity in `(θ, x)` of `sphericalTranslationFun n θ f x` for continuous `f`
(`2 ≤ n`). -/
theorem continuous_sphericalTranslationFun_uncurry {n : ℕ} (hn : 2 ≤ n)
    {f : (𝕊 n) → ℝ} (hf : Continuous f) :
    Continuous fun p : ℝ × (𝕊 n) ↦ sphericalTranslationFun n p.1 f p.2 := by
  have hn1 : 1 ≤ n := by omega
  have := nontrivial_euclideanSpace_of_one_le (by omega : 1 ≤ n - 1)
  rw [continuous_iff_continuousAt]
  intro ⟨θ₀, x₀⟩
  let e0 : 𝕊 n := northPoleS hn1
  let e0neg : 𝕊 n := ⟨-(e0 : 𝔼 n), by simp [e0]⟩
  obtain ⟨p, hp_ne, P, hP⟩ : ∃ (p : 𝕊 n), (x₀ : 𝔼 n) ≠ (p : 𝔼 n) ∧
      ∃ P : (𝔼 n) ≃ₗᵢ[ℝ] (𝔼 n), P (e0 : 𝔼 n) = (p : 𝔼 n) := by
    by_cases hx : (x₀ : 𝔼 n) = (e0 : 𝔼 n)
    · refine ⟨e0neg, ?_, LinearIsometryEquiv.neg ℝ, rfl⟩
      rw [hx]; intro h
      have h' : (e0 : 𝔼 n) = -(e0 : 𝔼 n) := h
      have h2 : (e0 : 𝔼 n) + (e0 : 𝔼 n) = 0 := by
        calc (e0 : 𝔼 n) + (e0 : 𝔼 n) = -(e0 : 𝔼 n) + (e0 : 𝔼 n) := congrArg (· + (e0 : 𝔼 n)) h'
          _ = 0 := neg_add_cancel _
      have h1 : (e0 : 𝔼 n) = 0 := by
        rw [← two_smul ℝ] at h2
        exact (smul_eq_zero.mp h2).resolve_left two_ne_zero
      have hnorm := norm_eq_of_mem_sphere e0
      rw [h1, norm_zero] at hnorm; norm_num at hnorm
    · exact ⟨e0, hx, LinearIsometryEquiv.refl ℝ (𝔼 n), rfl⟩
  let reflP : (𝕊 n) → (𝔼 n) ≃ₗᵢ[ℝ] (𝔼 n) := fun x ↦ (ℝ ∙ ((p : 𝔼 n) - (x : 𝔼 n)))ᗮ.reflection
  have hreflP_apply (x : 𝕊 n) (v : 𝔼 n) :
      reflP x v = v - (2 * ⟪(p : 𝔼 n) - (x : 𝔼 n), v⟫ / ‖(p : 𝔼 n) - (x : 𝔼 n)‖ ^ 2) •
        ((p : 𝔼 n) - (x : 𝔼 n)) := by
    set u : 𝔼 n := (p : 𝔼 n) - (x : 𝔼 n)
    have hrefl : (ℝ ∙ u)ᗮ.reflection v = 2 • (ℝ ∙ u)ᗮ.starProjection v - v := by
      simp [Submodule.reflection_apply]
    have hproj : (ℝ ∙ u)ᗮ.starProjection v = v - (ℝ ∙ u).starProjection v :=
      eq_sub_of_add_eq' (Submodule.starProjection_add_starProjection_orthogonal (K := ℝ ∙ u) v)
    have hspan : (ℝ ∙ u).starProjection v = (⟪u, v⟫ / ‖u‖ ^ 2) • u := by
      rw [Submodule.starProjection_singleton]; rfl
    rw [show reflP x v = (ℝ ∙ u)ᗮ.reflection v from rfl, hrefl, hproj, hspan]; module
  have hreflP_p (x : 𝕊 n) : reflP x (p : 𝔼 n) = (x : 𝔼 n) :=
    Submodule.reflection_sub ((norm_eq_of_mem_sphere p).trans (norm_eq_of_mem_sphere x).symm)
  let U : (𝕊 n) → (𝔼 n) ≃ₗᵢ[ℝ] (𝔼 n) := fun x ↦ P.trans (reflP x)
  have hU (x : 𝕊 n) : U x (e0 : 𝔼 n) = (x : 𝔼 n) := by simp [U, hP, hreflP_p]
  let F : ℝ × (𝕊 n) → (𝕊 (n - 1)) → ℝ := fun q ξ ↦
    f ⟨Real.cos q.1 • (q.2 : 𝔼 n) + Real.sin q.1 • U q.2 (tailEmbed hn1 (ξ : 𝔼 (n - 1))),
      mem_sphere_zero_iff_norm.mpr <| norm_cos_smul_add_sin_smul q.1 (q.2 : 𝔼 n) _
        (norm_eq_of_mem_sphere q.2)
        (by rw [(U q.2).norm_map, (tailEmbed hn1).norm_map, norm_eq_of_mem_sphere ξ])
        (by rw [← hU q.2, (U q.2).inner_map_map, inner_northPoleS_tailEmbed])⟩
  have hEq : (fun q : ℝ × (𝕊 n) ↦ sphericalTranslationFun n q.1 f q.2) =
      fun q ↦ ∫ ξ : 𝕊 (n - 1), F q ξ ∂uniformSphereMeasure (𝔼 (n - 1)) :=
    funext fun q ↦ sphericalTranslationFun_eq_of_isometry hn1 q.1 q.2 (U q.2) (hU q.2)
      hf.stronglyMeasurable
  rw [hEq]
  obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
  have hF_meas (q : ℝ × (𝕊 n)) : AEStronglyMeasurable (F q) (uniformSphereMeasure (𝔼 (n - 1))) := by
    refine (hf.comp (Continuous.subtype_mk ?_ _)).aestronglyMeasurable
    exact continuous_const.add (continuous_smul.comp (continuous_const.prodMk
      ((U q.2).continuous.comp ((tailEmbed hn1).continuous.comp continuous_subtype_val))))
  have hF_cont (ξ : 𝕊 (n - 1)) : ContinuousAt (fun q : ℝ × (𝕊 n) ↦ F q ξ) (θ₀, x₀) := by
    let v : 𝔼 n := P (tailEmbed hn1 (ξ : 𝔼 (n - 1)))
    have hden_ne : ‖(p : 𝔼 n) - (x₀ : 𝔼 n)‖ ^ 2 ≠ 0 :=
      pow_ne_zero 2 (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hp_ne.symm))
    have hcont_val : ContinuousAt (fun q : ℝ × (𝕊 n) ↦
        Real.cos q.1 • (q.2 : 𝔼 n) + Real.sin q.1 • (v - (2 * ⟪(p : 𝔼 n) - (q.2 : 𝔼 n), v⟫ /
          ‖(p : 𝔼 n) - (q.2 : 𝔼 n)‖ ^ 2) • ((p : 𝔼 n) - (q.2 : 𝔼 n)))) (θ₀, x₀) := by
      fun_prop (disch := exact hden_ne)
    have hcont_F : ContinuousAt (fun q : ℝ × (𝕊 n) ↦ (⟨Real.cos q.1 • (q.2 : 𝔼 n) +
        Real.sin q.1 • U q.2 (tailEmbed hn1 (ξ : 𝔼 (n - 1))),
        mem_sphere_zero_iff_norm.mpr <| norm_cos_smul_add_sin_smul q.1 (q.2 : 𝔼 n) _
          (norm_eq_of_mem_sphere q.2)
          (by rw [(U q.2).norm_map, (tailEmbed hn1).norm_map, norm_eq_of_mem_sphere ξ])
          (by rw [← hU q.2, (U q.2).inner_map_map,
            inner_northPoleS_tailEmbed])⟩ : 𝕊 n)) (θ₀, x₀) := by
      rw [ContinuousAt, tendsto_subtype_rng]
      exact hcont_val.congr (Eventually.of_forall fun q ↦ by
        change Real.cos q.1 • (q.2 : 𝔼 n) + Real.sin q.1 • (v - (2 * ⟪(p : 𝔼 n) - (q.2 : 𝔼 n), v⟫ /
            ‖(p : 𝔼 n) - (q.2 : 𝔼 n)‖ ^ 2) • ((p : 𝔼 n) - (q.2 : 𝔼 n))) =
          Real.cos q.1 • (q.2 : 𝔼 n) + Real.sin q.1 • reflP q.2 v
        rw [hreflP_apply q.2 v])
    exact hf.continuousAt.comp hcont_F
  exact MeasureTheory.continuousAt_of_dominated
    (Eventually.of_forall hF_meas)
    (Eventually.of_forall fun q ↦ ae_of_all _ fun ξ ↦ hM _ (mem_univ _))
    (integrable_const M)
    (ae_of_all _ hF_cont)

/-- Continuity of `sphericalTranslationFun n θ f` for continuous `f` (`2 ≤ n`). -/
theorem continuous_sphericalTranslationFun {n : ℕ} (hn : 2 ≤ n) (θ : ℝ)
    {f : (𝕊 n) → ℝ} (hf : Continuous f) :
    Continuous (sphericalTranslationFun n θ f) := by
  have h1 : Continuous fun x : 𝕊 n ↦ (θ, x) := continuous_const.prodMk continuous_id
  have h2 := continuous_sphericalTranslationFun_uncurry hn hf
  exact h2.comp (f := fun x : 𝕊 n ↦ (θ, x)) h1

/-- Joint measurability of `(θ, x) ↦ sphericalTranslationFun n θ f x` for strongly measurable
`f`. -/
theorem stronglyMeasurable_sphericalTranslationFun_uncurry {n : ℕ} (hn : 1 ≤ n)
    {f : (𝕊 n) → ℝ} (hf : StronglyMeasurable f) :
    StronglyMeasurable fun p : ℝ × (𝕊 n) ↦ sphericalTranslationFun n p.1 f p.2 := by
  have hfn : (fun p : ℝ × (𝕊 n) ↦ sphericalTranslationFun n p.1 f p.2) =
      fun p ↦ ∫ ξ : 𝕊 (n - 1), f (geodesicPoint hn p.1 p.2 ξ)
        ∂uniformSphereMeasure (𝔼 (n - 1)) :=
    funext fun p ↦ sphericalTranslationFun_def hn p.1 f p.2
  rw [hfn]
  exact (hf.comp_measurable (measurable_geodesicPoint_uncurry hn)).integral_prod_right'

/-- Polar-slice Bochner integral for a nonnegative strongly measurable integrable function. -/
private lemma integral_toSphere_eq_polarSlice_nonneg {n : ℕ} (hn : 2 ≤ n) (x : 𝕊 n)
    {h : (𝕊 n) → ℝ} (hh_sm : StronglyMeasurable h) (hh_int : Integrable h (σₛ n))
    (hh_nn : ∀ y, 0 ≤ h y) :
    IntegrableOn (fun θ : ℝ ↦ (Real.sin θ) ^ (n - 2) *
      ∫ ξ : 𝕊 (n - 1), h (geodesicPoint (by omega) θ x ξ) ∂uniformSphereMeasure (𝔼 (n - 1)))
      (Ioo (0 : ℝ) Real.pi) volume ∧
    (∀ᵐ θ ∂volume.restrict (Ioo (0 : ℝ) Real.pi),
      Integrable (fun ξ : 𝕊 (n - 1) ↦ h (geodesicPoint (by omega) θ x ξ))
        (uniformSphereMeasure (𝔼 (n - 1)))) ∧
    ∫ y : 𝕊 n, h y ∂(σₛ n) =
      sphereSurfaceArea (n - 1) * ∫ θ in Ioo (0 : ℝ) Real.pi,
        (Real.sin θ) ^ (n - 2) *
          ∫ ξ : 𝕊 (n - 1), h (geodesicPoint (by omega) θ x ξ)
            ∂uniformSphereMeasure (𝔼 (n - 1)) := by
  have hn1 : 1 ≤ n := by omega
  have harea_pos : 0 < sphereSurfaceArea (n - 1) := sphereSurfaceArea_pos (by omega)
  have := nontrivial_euclideanSpace_of_one_le (by omega : 1 ≤ n - 1)
  have hps :=
    lintegral_toSphere_eq_polarSlice hn x (ENNReal.measurable_ofReal.comp hh_sm.measurable)
  have hps' : ∫⁻ y : 𝕊 n, ENNReal.ofReal (h y) ∂(σₛ n) =
      ENNReal.ofReal (sphereSurfaceArea (n - 1)) *
        ∫⁻ θ in Ioo (0 : ℝ) Real.pi,
          ENNReal.ofReal ((Real.sin θ) ^ (n - 2)) *
            ∫⁻ ξ : 𝕊 (n - 1), ENNReal.ofReal (h (geodesicPoint hn1 θ x ξ))
              ∂uniformSphereMeasure (𝔼 (n - 1)) := hps
  have hL : ENNReal.ofReal (∫ y : 𝕊 n, h y ∂(σₛ n)) = ∫⁻ y : 𝕊 n, ENNReal.ofReal (h y) ∂(σₛ n) :=
    ofReal_integral_eq_lintegral_ofReal hh_int (ae_of_all _ hh_nn)
  have hI_ne_top : ∫⁻ θ in Ioo (0 : ℝ) Real.pi, ENNReal.ofReal ((Real.sin θ) ^ (n - 2)) *
      ∫⁻ ξ : 𝕊 (n - 1), ENNReal.ofReal (h (geodesicPoint hn1 θ x ξ))
        ∂uniformSphereMeasure (𝔼 (n - 1)) ≠ ∞ := by
    intro htop
    have hL_ne : ∫⁻ y : 𝕊 n, ENNReal.ofReal (h y) ∂(σₛ n) ≠ ∞ := by
      rw [← hL]; exact ENNReal.ofReal_ne_top
    rw [hps', htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr harea_pos).ne'] at hL_ne
    exact hL_ne rfl
  have hm_prod : Measurable fun q : ℝ × (𝕊 (n - 1)) ↦
      ENNReal.ofReal (h (geodesicPoint hn1 q.1 x q.2)) :=
    ENNReal.measurable_ofReal.comp
      (hh_sm.measurable.comp (continuous_geodesicPoint_fixed_x hn1 x).measurable)
  have hinner_int : ∀ᵐ θ ∂volume.restrict (Ioo (0 : ℝ) Real.pi),
      Integrable (fun ξ : 𝕊 (n - 1) ↦ h (geodesicPoint hn1 θ x ξ))
        (uniformSphereMeasure (𝔼 (n - 1))) := by
    have hae := ae_lt_top
      ((ENNReal.measurable_ofReal.comp ((Real.continuous_sin.pow _).measurable)).mul
        (hm_prod.lintegral_prod_right' (ν := uniformSphereMeasure (𝔼 (n - 1))))) hI_ne_top
    filter_upwards [ae_restrict_mem measurableSet_Ioo, hae] with θ hθ hlt
    have hsin_pos : 0 < (Real.sin θ) ^ (n - 2) :=
      pow_pos (Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2) _
    have hlt' : ENNReal.ofReal ((Real.sin θ) ^ (n - 2)) *
        ∫⁻ ξ : 𝕊 (n - 1), ENNReal.ofReal (h (geodesicPoint hn1 θ x ξ))
          ∂uniformSphereMeasure (𝔼 (n - 1)) < ∞ := hlt
    have hfin : ∫⁻ ξ : 𝕊 (n - 1), ENNReal.ofReal (h (geodesicPoint hn1 θ x ξ))
        ∂uniformSphereMeasure (𝔼 (n - 1)) ≠ ∞ := fun htop ↦ by
      rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hsin_pos).ne'] at hlt'
      exact lt_irrefl ∞ hlt'
    refine ⟨(hh_sm.comp_measurable
      (continuous_geodesicPoint_right hn1 θ x).measurable).aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    refine lt_of_le_of_lt (lintegral_mono fun ξ ↦ ?_) hfin.lt_top
    rw [← ofReal_norm, Real.norm_of_nonneg (hh_nn _)]
  have hinner_eq : ∀ᵐ θ ∂volume.restrict (Ioo (0 : ℝ) Real.pi),
      ENNReal.ofReal ((Real.sin θ) ^ (n - 2) *
        ∫ ξ : 𝕊 (n - 1), h (geodesicPoint hn1 θ x ξ) ∂uniformSphereMeasure (𝔼 (n - 1))) =
      ENNReal.ofReal ((Real.sin θ) ^ (n - 2)) *
        ∫⁻ ξ : 𝕊 (n - 1), ENNReal.ofReal (h (geodesicPoint hn1 θ x ξ))
          ∂uniformSphereMeasure (𝔼 (n - 1)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo, hinner_int] with θ hθ hintξ
    have hsin_nn : 0 ≤ (Real.sin θ) ^ (n - 2) :=
      pow_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hθ.1.le hθ.2.le) _
    rw [ENNReal.ofReal_mul hsin_nn,
      ofReal_integral_eq_lintegral_ofReal hintξ (ae_of_all _ fun ξ ↦ hh_nn _)]
  have houter_nn : ∀ᵐ θ ∂volume.restrict (Ioo (0 : ℝ) Real.pi),
      0 ≤ (Real.sin θ) ^ (n - 2) *
        ∫ ξ : 𝕊 (n - 1), h (geodesicPoint hn1 θ x ξ) ∂uniformSphereMeasure (𝔼 (n - 1)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with θ hθ
    exact mul_nonneg (pow_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hθ.1.le hθ.2.le) _)
      (integral_nonneg fun ξ ↦ hh_nn _)
  have houter_int : IntegrableOn (fun θ : ℝ ↦ (Real.sin θ) ^ (n - 2) *
      ∫ ξ : 𝕊 (n - 1), h (geodesicPoint hn1 θ x ξ) ∂uniformSphereMeasure (𝔼 (n - 1)))
      (Ioo (0 : ℝ) Real.pi) volume := by
    have hsm_int := (hh_sm.comp_measurable
      (continuous_geodesicPoint_fixed_x hn1 x).measurable).integral_prod_right'
      (ν := uniformSphereMeasure (𝔼 (n - 1)))
    refine ⟨(((Real.continuous_sin.pow _).stronglyMeasurable).mul hsm_int).aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    refine lt_of_le_of_lt (lintegral_mono_ae ?_) hI_ne_top.lt_top
    filter_upwards [houter_nn, hinner_eq] with θ hnn heq
    rw [← ofReal_norm, Real.norm_of_nonneg hnn, heq]
  refine ⟨houter_int, hinner_int, ?_⟩
  have hEqENN : ENNReal.ofReal (∫ y : 𝕊 n, h y ∂(σₛ n)) =
      ENNReal.ofReal (sphereSurfaceArea (n - 1) * ∫ θ in Ioo (0 : ℝ) Real.pi,
        (Real.sin θ) ^ (n - 2) *
          ∫ ξ : 𝕊 (n - 1), h (geodesicPoint hn1 θ x ξ) ∂uniformSphereMeasure (𝔼 (n - 1))) := by
    rw [hL, hps', ENNReal.ofReal_mul harea_pos.le,
      ofReal_integral_eq_lintegral_ofReal houter_int houter_nn, lintegral_congr_ae hinner_eq]
  exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg hh_nn)
    (mul_nonneg harea_pos.le (integral_nonneg_of_ae houter_nn))).mp hEqENN

/-- Polar-slice integral identity (Eq. 2.3): for `f ∈ L^1(𝕊 n)` and continuous `K` on `[-1, 1]`,
`(sphereSurfaceArea (n - 1))⁻¹ * ∫ y, f y * K ⟪x, y⟫ =`
`∫ θ in 0..π, S_θ f x * K (cos θ) * sin θ ^ (n - 2)`. -/
theorem integral_toSphere_mul_zonal_eq_intervalIntegral_sphericalTranslationFun
    {n : ℕ} (hn : 2 ≤ n) (x : 𝕊 n) {f : (𝕊 n) → ℝ} (hf : Integrable f (σₛ n))
    {K : ℝ → ℝ} (hK : ContinuousOn K (Icc (-1 : ℝ) 1)) :
    (sphereSurfaceArea (n - 1))⁻¹ * ∫ y : 𝕊 n, f y * K ⟪(x : 𝔼 n), (y : 𝔼 n)⟫ ∂(σₛ n) =
      ∫ θ in (0 : ℝ)..Real.pi,
        sphericalTranslationFun n θ f x * K (Real.cos θ) * (Real.sin θ) ^ (n - 2) := by
  have hn1 : 1 ≤ n := by omega
  have harea_pos : 0 < sphereSurfaceArea (n - 1) := sphereSurfaceArea_pos (by omega)
  let g : (𝕊 n) → ℝ := hf.aestronglyMeasurable.mk f
  have hg_sm : StronglyMeasurable g := hf.aestronglyMeasurable.stronglyMeasurable_mk
  have hfg : f =ᵐ[σₛ n] g := hf.aestronglyMeasurable.ae_eq_mk
  have hg_int : Integrable g (σₛ n) := hf.congr hfg
  let hfun : (𝕊 n) → ℝ := fun y ↦ g y * K ⟪(x : 𝔼 n), (y : 𝔼 n)⟫
  have hK_cont : Continuous fun y : 𝕊 n ↦ K ⟪(x : 𝔼 n), (y : 𝔼 n)⟫ :=
    hK.comp_continuous (by fun_prop) fun y ↦ inner_mem_Icc_of_mem_sphere x y
  have hfun_sm : StronglyMeasurable hfun := hg_sm.mul hK_cont.stronglyMeasurable
  obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn hK_cont.continuousOn
  have hfun_int : Integrable hfun (σₛ n) :=
    (hg_int.norm.const_mul (max M 0)).mono' hfun_sm.aestronglyMeasurable (ae_of_all _ fun y ↦ by
      rw [norm_mul, mul_comm]
      exact mul_le_mul_of_nonneg_right ((hM y (mem_univ _)).trans (le_max_left _ _))
        (norm_nonneg _))
  obtain ⟨hIp, hAep, hEqp⟩ := integral_toSphere_eq_polarSlice_nonneg hn x
    (hfun_sm.sup stronglyMeasurable_const) hfun_int.pos_part (fun y ↦ le_max_right _ _)
  obtain ⟨hIm, hAem, hEqm⟩ := integral_toSphere_eq_polarSlice_nonneg hn x
    (hfun_sm.neg.sup stronglyMeasurable_const) hfun_int.neg.pos_part (fun y ↦ le_max_right _ _)
  have hstrong : (sphereSurfaceArea (n - 1))⁻¹ * ∫ y : 𝕊 n, hfun y ∂(σₛ n) =
      ∫ θ in (0 : ℝ)..Real.pi,
        sphericalTranslationFun n θ g x * K (Real.cos θ) * (Real.sin θ) ^ (n - 2) := by
    have hsub_y : ∫ y : 𝕊 n, hfun y ∂(σₛ n) =
        (∫ y : 𝕊 n, (hfun ⊔ fun _ ↦ 0) y ∂(σₛ n)) - ∫ y : 𝕊 n, (-hfun ⊔ fun _ ↦ 0) y ∂(σₛ n) := by
      have hp_int : Integrable (hfun ⊔ fun _ ↦ (0 : ℝ)) (σₛ n) := hfun_int.pos_part
      have hm_int : Integrable (-hfun ⊔ fun _ ↦ (0 : ℝ)) (σₛ n) := hfun_int.neg.pos_part
      rw [← integral_sub hp_int hm_int]
      exact integral_congr_ae (ae_of_all _ fun y ↦ by
        change hfun y = max (hfun y) 0 - max (-hfun y) 0
        linarith [max_zero_sub_max_neg_zero_eq_self (hfun y)])
    rw [intervalIntegral.integral_of_le Real.pi_pos.le, ← restrict_Ioo_eq_restrict_Ioc,
      hsub_y, hEqp, hEqm, ← mul_sub, inv_mul_cancel_left₀ harea_pos.ne', ← integral_sub hIp hIm]
    refine integral_congr_ae ?_
    filter_upwards [hAep, hAem] with θ hθp hθm
    rw [← mul_sub, ← integral_sub hθp hθm, sphericalTranslationFun_def hn1]
    have hcongr : ∀ ξ : 𝕊 (n - 1),
        (hfun ⊔ fun _ ↦ 0) (geodesicPoint hn1 θ x ξ) -
          (-hfun ⊔ fun _ ↦ 0) (geodesicPoint hn1 θ x ξ) =
            g (geodesicPoint hn1 θ x ξ) * K (Real.cos θ) := fun ξ ↦ by
      have h1 : (hfun ⊔ fun _ ↦ 0) (geodesicPoint hn1 θ x ξ) -
          (-hfun ⊔ fun _ ↦ 0) (geodesicPoint hn1 θ x ξ) = hfun (geodesicPoint hn1 θ x ξ) := by
        change max (hfun (geodesicPoint hn1 θ x ξ)) 0 -
          max (-hfun (geodesicPoint hn1 θ x ξ)) 0 = hfun (geodesicPoint hn1 θ x ξ)
        linarith [max_zero_sub_max_neg_zero_eq_self (hfun (geodesicPoint hn1 θ x ξ))]
      rw [h1]; dsimp only [hfun]; rw [inner_geodesicPoint]
    simp_rw [hcongr, integral_mul_const]; ring
  have hLHS : ∫ y : 𝕊 n, f y * K ⟪(x : 𝔼 n), (y : 𝔼 n)⟫ ∂(σₛ n) =
      ∫ y : 𝕊 n, hfun y ∂(σₛ n) :=
    integral_congr_ae (hfg.mono fun y hy ↦ by dsimp only [hfun]; rw [hy])
  have hN_zero : (σₛ n) {y : 𝕊 n | f y ≠ g y} = 0 := ae_iff.mp hfg
  obtain ⟨E, hNE, hEm, hE0⟩ := exists_measurable_superset_of_null hN_zero
  have hE_ps := lintegral_toSphere_eq_polarSlice hn x
    (F := E.indicator (1 : (𝕊 n) → ℝ≥0∞)) (measurable_const.indicator hEm)
  rw [lintegral_indicator_one hEm, hE0] at hE_ps
  have hE_zero : ∫⁻ θ in Ioo (0 : ℝ) Real.pi, ENNReal.ofReal ((Real.sin θ) ^ (n - 2)) *
      ∫⁻ ξ : 𝕊 (n - 1), E.indicator (1 : (𝕊 n) → ℝ≥0∞) (geodesicPoint hn1 θ x ξ)
        ∂uniformSphereMeasure (𝔼 (n - 1)) = 0 :=
    (mul_eq_zero.mp hE_ps.symm).resolve_left (ENNReal.ofReal_pos.mpr harea_pos).ne'
  have hE_ae : ∀ᵐ θ ∂volume.restrict (Ioo (0 : ℝ) Real.pi),
      sphericalTranslationFun n θ f x = sphericalTranslationFun n θ g x := by
    have hm_ind : Measurable fun q : ℝ × (𝕊 (n - 1)) ↦
        E.indicator (1 : (𝕊 n) → ℝ≥0∞) (geodesicPoint hn1 q.1 x q.2) :=
      (measurable_const.indicator hEm).comp (continuous_geodesicPoint_fixed_x hn1 x).measurable
    have hae := (lintegral_eq_zero_iff
      ((ENNReal.measurable_ofReal.comp ((Real.continuous_sin.pow _).measurable)).mul
        (hm_ind.lintegral_prod_right' (ν := uniformSphereMeasure (𝔼 (n - 1)))))).mp hE_zero
    filter_upwards [ae_restrict_mem measurableSet_Ioo, hae] with θ hθ hzero
    have hsin_pos : 0 < (Real.sin θ) ^ (n - 2) :=
      pow_pos (Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2) _
    have hzero' : ENNReal.ofReal ((Real.sin θ) ^ (n - 2)) *
        ∫⁻ ξ : 𝕊 (n - 1), E.indicator (1 : (𝕊 n) → ℝ≥0∞) (geodesicPoint hn1 θ x ξ)
          ∂uniformSphereMeasure (𝔼 (n - 1)) = 0 := hzero
    have hξ0 : ∫⁻ ξ : 𝕊 (n - 1), E.indicator (1 : (𝕊 n) → ℝ≥0∞) (geodesicPoint hn1 θ x ξ)
        ∂uniformSphereMeasure (𝔼 (n - 1)) = 0 :=
      (mul_eq_zero.mp hzero').resolve_left (ENNReal.ofReal_pos.mpr hsin_pos).ne'
    have hξ_ae := (lintegral_eq_zero_iff ((measurable_const.indicator hEm).comp
      (continuous_geodesicPoint_right hn1 θ x).measurable)).mp hξ0
    rw [sphericalTranslationFun_def hn1, sphericalTranslationFun_def hn1]
    refine integral_congr_ae ?_
    filter_upwards [hξ_ae] with ξ hξ
    by_contra hne
    have hmem : geodesicPoint hn1 θ x ξ ∈ E := hNE hne
    simp [Set.indicator_of_mem hmem] at hξ
  rw [hLHS, hstrong, intervalIntegral.integral_of_le Real.pi_pos.le,
    intervalIntegral.integral_of_le Real.pi_pos.le, ← restrict_Ioo_eq_restrict_Ioc]
  exact integral_congr_ae (hE_ae.mono fun θ hθ ↦ by dsimp only; rw [hθ])

/-- Uniqueness of a continuous function on `[0, π]` tested against `K (cos θ) * sin θ ^ (n - 2)`
for all continuous `K` on `[-1, 1]`. -/
theorem eq_zero_of_integral_mul_cos_sin_pow_eq_zero {n : ℕ} {h : ℝ → ℝ}
    (hh : ContinuousOn h (Icc (0 : ℝ) Real.pi))
    (hzero : ∀ K : ℝ → ℝ, ContinuousOn K (Icc (-1 : ℝ) 1) →
      ∫ θ in (0 : ℝ)..Real.pi, h θ * K (Real.cos θ) * (Real.sin θ) ^ (n - 2) = 0) :
    ∀ θ ∈ Icc (0 : ℝ) Real.pi, h θ = 0 := by
  let K : ℝ → ℝ := fun t ↦ h (Real.arccos t)
  have hK : ContinuousOn K (Icc (-1 : ℝ) 1) :=
    hh.comp Real.continuous_arccos.continuousOn
      fun t _ ↦ ⟨Real.arccos_nonneg t, Real.arccos_le_pi t⟩
  have hcont : ContinuousOn (fun θ ↦ h θ ^ 2 * (Real.sin θ) ^ (n - 2)) (Icc (0 : ℝ) Real.pi) :=
    (hh.pow 2).mul ((Real.continuous_sin.pow _).continuousOn)
  have hint_sq : ∫ θ in (0 : ℝ)..Real.pi, h θ ^ 2 * (Real.sin θ) ^ (n - 2) = 0 := by
    have hcongr : ∫ θ in (0 : ℝ)..Real.pi, h θ ^ 2 * (Real.sin θ) ^ (n - 2) =
        ∫ θ in (0 : ℝ)..Real.pi, h θ * K (Real.cos θ) * (Real.sin θ) ^ (n - 2) :=
      intervalIntegral.integral_congr fun θ hθ ↦ by
        rw [uIcc_of_le Real.pi_pos.le] at hθ
        dsimp only [K]; rw [Real.arccos_cos hθ.1 hθ.2]; ring
    rw [hcongr, hzero K hK]
  have hnn : ∀ θ ∈ Icc (0 : ℝ) Real.pi, 0 ≤ h θ ^ 2 * (Real.sin θ) ^ (n - 2) := fun θ hθ ↦
    mul_nonneg (sq_nonneg _) (pow_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hθ.1 hθ.2) _)
  have hIoo : ∀ θ ∈ Ioo (0 : ℝ) Real.pi, h θ = 0 := by
    rw [intervalIntegral.integral_of_le Real.pi_pos.le, ← restrict_Ioo_eq_restrict_Ioc] at hint_sq
    have hint_on : IntegrableOn (fun θ ↦ h θ ^ 2 * (Real.sin θ) ^ (n - 2))
        (Ioo (0 : ℝ) Real.pi) volume :=
      (hcont.integrableOn_Icc).mono_set Ioo_subset_Icc_self
    have hae : (fun θ ↦ h θ ^ 2 * (Real.sin θ) ^ (n - 2)) =ᵐ[volume.restrict (Ioo (0 : ℝ) Real.pi)]
        0 :=
      (integral_eq_zero_iff_of_nonneg_ae (by
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with θ hθ
        exact hnn θ ⟨hθ.1.le, hθ.2.le⟩) hint_on).mp hint_sq
    intro θ hθ
    have h0 : h θ ^ 2 * (Real.sin θ) ^ (n - 2) = 0 := by
      by_contra hne
      have hpos : 0 < h θ ^ 2 * (Real.sin θ) ^ (n - 2) :=
        lt_of_le_of_ne (hnn θ ⟨hθ.1.le, hθ.2.le⟩) (Ne.symm hne)
      obtain ⟨δ, hδ, hball⟩ := Metric.continuousOn_iff.mp hcont θ ⟨hθ.1.le, hθ.2.le⟩
        (h θ ^ 2 * (Real.sin θ) ^ (n - 2) / 2) (half_pos hpos)
      let a : ℝ := max 0 (θ - δ / 2)
      let b : ℝ := min Real.pi (θ + δ / 2)
      have hab : a < b := by
        simp only [a, b, max_lt_iff, lt_min_iff]
        refine ⟨⟨Real.pi_pos, ?_⟩, ⟨?_, ?_⟩⟩ <;> linarith [hθ.1, hθ.2]
      have hsub : Ioo a b ⊆ Ioo (0 : ℝ) Real.pi := fun t ht ↦
        ⟨lt_of_le_of_lt (le_max_left _ _) ht.1, lt_of_lt_of_le ht.2 (min_le_left _ _)⟩
      have hnull : volume.restrict (Ioo (0 : ℝ) Real.pi) (Ioo a b) = 0 := by
        have hae' : volume.restrict (Ioo (0 : ℝ) Real.pi)
            {t | h t ^ 2 * (Real.sin t) ^ (n - 2) ≠ 0} = 0 := ae_iff.mp hae
        refine measure_mono_null (fun t ht ↦ ?_) hae'
        have hdist : dist t θ < δ := by
          rw [Real.dist_eq, abs_lt]
          exact ⟨by linarith [lt_of_le_of_lt (le_max_right 0 (θ - δ / 2)) ht.1],
            by linarith [lt_of_lt_of_le ht.2 (min_le_right Real.pi (θ + δ / 2))]⟩
        have hlt := hball t ⟨(hsub ht).1.le, (hsub ht).2.le⟩ hdist
        rw [Real.dist_eq, abs_lt] at hlt
        exact ne_of_gt (by linarith)
      rw [Measure.restrict_apply measurableSet_Ioo, inter_eq_left.mpr hsub,
        Real.volume_Ioo] at hnull
      exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)).ne' hnull
    have hsin : (Real.sin θ) ^ (n - 2) ≠ 0 :=
      pow_ne_zero _ (Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2).ne'
    exact sq_eq_zero_iff.mp ((mul_eq_zero.mp h0).resolve_right hsin)
  intro θ hθ
  have hmem : θ ∈ closure (Ioo (0 : ℝ) Real.pi) := by
    rw [closure_Ioo Real.pi_pos.ne]; exact hθ
  have : (𝓝[Ioo (0 : ℝ) Real.pi] θ).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hmem
  exact tendsto_nhds_unique
    ((hh θ hθ).mono_left (nhdsWithin_mono θ Ioo_subset_Icc_self))
    (tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun t ht ↦ (hIoo t ht).symm))

/-- Helper: continuity of `θ ↦ ∫ x, S_θ f x * g x` for continuous `f, g`. -/
private lemma continuous_integral_sphericalTranslationFun_mul {n : ℕ} (hn : 2 ≤ n)
    {f g : (𝕊 n) → ℝ} (hf : Continuous f) (hg : Continuous g) :
    Continuous fun θ : ℝ ↦ ∫ x : 𝕊 n, sphericalTranslationFun n θ f x * g x ∂(σₛ n) := by
  have hn1 : 1 ≤ n := by omega
  have := nontrivial_euclideanSpace_of_one_le (by omega : 1 ≤ n - 1)
  obtain ⟨Mf, hMf⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
  obtain ⟨Mg, hMg⟩ := isCompact_univ.exists_bound_of_continuousOn hg.continuousOn
  have hSf_cont := continuous_sphericalTranslationFun_uncurry hn hf
  refine MeasureTheory.continuous_of_dominated
    (fun θ ↦ ((continuous_sphericalTranslationFun hn θ hf).mul hg).aestronglyMeasurable)
    (fun θ ↦ ae_of_all _ fun x ↦ ?_)
    (integrable_const (max Mf 0 * max Mg 0))
    (ae_of_all _ fun x ↦
      (hSf_cont.comp (continuous_id.prodMk continuous_const)).mul continuous_const)
  rw [norm_mul]
  have hSbd : ‖sphericalTranslationFun n θ f x‖ ≤ max Mf 0 := by
    rw [sphericalTranslationFun_def hn1]
    calc ‖∫ ξ : 𝕊 (n - 1), f (geodesicPoint hn1 θ x ξ) ∂uniformSphereMeasure (𝔼 (n - 1))‖
        ≤ ∫ ξ : 𝕊 (n - 1), ‖f (geodesicPoint hn1 θ x ξ)‖ ∂uniformSphereMeasure (𝔼 (n - 1)) :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ _ : 𝕊 (n - 1), max Mf 0 ∂uniformSphereMeasure (𝔼 (n - 1)) :=
          integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _) (integrable_const _)
            (ae_of_all _ fun ξ ↦ (hMf _ (mem_univ _)).trans (le_max_left _ _))
      _ = max Mf 0 := by simp
  exact mul_le_mul hSbd ((hMg x (mem_univ _)).trans (le_max_left _ _)) (norm_nonneg _)
    (le_max_right _ _)

/-- Reduction of any real angle `θ` to `arccos (cos θ) ∈ [0, π]` for `sphericalTranslationFun`. -/
theorem sphericalTranslationFun_eq_arccos_cos {n : ℕ} (hn : 1 ≤ n) (θ : ℝ)
    {f : (𝕊 n) → ℝ} (hf : StronglyMeasurable f) (x : 𝕊 n) :
    sphericalTranslationFun n θ f x = sphericalTranslationFun n (Real.arccos (Real.cos θ)) f x := by
  set t : ℝ := Real.arccos (Real.cos θ)
  have hcos : Real.cos t = Real.cos θ := Real.cos_arccos (Real.neg_one_le_cos θ) (Real.cos_le_one θ)
  have hsin2 : Real.sin t ^ 2 = Real.sin θ ^ 2 := by
    have h1 := Real.cos_sq_add_sin_sq t
    have h2 := Real.cos_sq_add_sin_sq θ
    rw [hcos] at h1; linarith
  rcases eq_or_eq_neg_of_sq_eq_sq _ _ hsin2 with hsin | hsin
  · rw [sphericalTranslationFun_def hn, sphericalTranslationFun_def hn]
    refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
    dsimp only; congr 1; exact Subtype.ext (by simp [geodesicPoint_val, hcos, hsin])
  · rw [← sphericalTranslationFun_neg hn t hf x, sphericalTranslationFun_def hn,
      sphericalTranslationFun_def hn]
    refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
    dsimp only; congr 1
    exact Subtype.ext (by simp [geodesicPoint_val, Real.cos_neg, Real.sin_neg, hcos, hsin])

/-- Self-adjointness of `sphericalTranslationFun` for continuous functions (`2 ≤ n`). -/
private lemma integral_sphericalTranslationFun_mul_eq_of_continuous {n : ℕ} (hn : 2 ≤ n) (θ : ℝ)
    {f g : (𝕊 n) → ℝ} (hf : Continuous f) (hg : Continuous g) :
    ∫ x : 𝕊 n, sphericalTranslationFun n θ f x * g x ∂(σₛ n) =
      ∫ x : 𝕊 n, f x * sphericalTranslationFun n θ g x ∂(σₛ n) := by
  have hn1 : 1 ≤ n := by omega
  have hIcc : ∀ t ∈ Icc (0 : ℝ) Real.pi,
      ∫ x : 𝕊 n, sphericalTranslationFun n t f x * g x ∂(σₛ n) =
        ∫ x : 𝕊 n, f x * sphericalTranslationFun n t g x ∂(σₛ n) := by
    let D : ℝ → ℝ := fun t ↦
      (∫ x : 𝕊 n, sphericalTranslationFun n t f x * g x ∂(σₛ n)) -
        ∫ x : 𝕊 n, f x * sphericalTranslationFun n t g x ∂(σₛ n)
    have h1c : Continuous fun t : ℝ ↦ ∫ x : 𝕊 n, sphericalTranslationFun n t f x * g x ∂(σₛ n) :=
      continuous_integral_sphericalTranslationFun_mul hn hf hg
    have h2c : Continuous fun t : ℝ ↦ ∫ x : 𝕊 n, f x * sphericalTranslationFun n t g x ∂(σₛ n) :=
      (continuous_integral_sphericalTranslationFun_mul hn hg hf).congr fun t ↦
        integral_congr_ae (ae_of_all _ fun x ↦ mul_comm _ _)
    have hD0 : ∀ t ∈ Icc (0 : ℝ) Real.pi, D t = 0 :=
      eq_zero_of_integral_mul_cos_sin_pow_eq_zero (n := n) (h1c.sub h2c).continuousOn
        fun K hK ↦ by
        have hK_cont : Continuous fun p : (𝕊 n) × (𝕊 n) ↦ K ⟪(p.1 : 𝔼 n), (p.2 : 𝔼 n)⟫ :=
          hK.comp_continuous (by fun_prop) fun p ↦ inner_mem_Icc_of_mem_sphere p.1 p.2
        have hKcos : Continuous fun t : ℝ ↦ K (Real.cos t) :=
          hK.comp_continuous Real.continuous_cos fun t ↦ ⟨Real.neg_one_le_cos t, Real.cos_le_one t⟩
        have hFub (u v : (𝕊 n) → ℝ) (hu : Continuous u) (hv : Continuous v) :
            ∫ t in (0 : ℝ)..Real.pi,
                (∫ x : 𝕊 n, sphericalTranslationFun n t u x * v x ∂(σₛ n)) *
                  K (Real.cos t) * (Real.sin t) ^ (n - 2) =
              (sphereSurfaceArea (n - 1))⁻¹ *
                ∫ x : 𝕊 n, (∫ y : 𝕊 n, u y * K ⟪(x : 𝔼 n), (y : 𝔼 n)⟫ ∂(σₛ n)) * v x ∂(σₛ n) := by
          rw [intervalIntegral.integral_of_le Real.pi_pos.le]
          have hpull : ∀ t : ℝ,
              (∫ x : 𝕊 n, sphericalTranslationFun n t u x * v x ∂(σₛ n)) *
                K (Real.cos t) * (Real.sin t) ^ (n - 2) =
              ∫ x : 𝕊 n,
                (sphericalTranslationFun n t u x * K (Real.cos t) * (Real.sin t) ^ (n - 2)) *
                  v x ∂(σₛ n) := fun t ↦ by
            rw [← integral_mul_const, ← integral_mul_const]
            exact integral_congr_ae (ae_of_all _ fun x ↦ by ring)
          simp_rw [hpull]
          have hcont : Continuous fun p : ℝ × (𝕊 n) ↦
              (sphericalTranslationFun n p.1 u p.2 * K (Real.cos p.1) * (Real.sin p.1) ^ (n - 2)) *
                v p.2 :=
            (((continuous_sphericalTranslationFun_uncurry hn hu).mul
              (hKcos.comp continuous_fst)).mul
                ((Real.continuous_sin.pow _).comp continuous_fst)).mul (hv.comp continuous_snd)
          obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_univ).exists_bound_of_continuousOn
            hcont.continuousOn
          have hint_prod : Integrable (fun p : ℝ × (𝕊 n) ↦
              (sphericalTranslationFun n p.1 u p.2 * K (Real.cos p.1) * (Real.sin p.1) ^ (n - 2)) *
                v p.2) ((volume.restrict (Ioc (0 : ℝ) Real.pi)).prod (σₛ n)) := by
            refine (integrable_const (max C 0)).mono' hcont.aestronglyMeasurable ?_
            have hae : ∀ᵐ p ∂((volume.restrict (Ioc (0 : ℝ) Real.pi)).prod (σₛ n)),
                p.1 ∈ Ioc (0 : ℝ) Real.pi := by
              rw [Measure.ae_prod_iff_ae_ae (measurableSet_Ioc.preimage measurable_fst)]
              filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
              exact ae_of_all _ fun _ ↦ ht
            filter_upwards [hae] with p hp
            exact (hC p ⟨Ioc_subset_Icc_self hp, mem_univ _⟩).trans (le_max_left _ _)
          rw [integral_integral_swap hint_prod, ← integral_const_mul]
          refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
          dsimp only
          have hx_lhs : (∫ t : ℝ in Ioc 0 Real.pi,
                sphericalTranslationFun n t u x * K (Real.cos t) * (Real.sin t) ^ (n - 2) * v x) =
              (∫ t : ℝ in Ioc 0 Real.pi,
                sphericalTranslationFun n t u x * K (Real.cos t) * (Real.sin t) ^ (n - 2)) * v x :=
            integral_mul_const (v x) _
          have hx_rhs := integral_toSphere_mul_zonal_eq_intervalIntegral_sphericalTranslationFun
            hn x (hu.integrable_of_hasCompactSupport (.of_compactSpace _)) hK
          rw [intervalIntegral.integral_of_le Real.pi_pos.le] at hx_rhs
          rw [hx_lhs, ← hx_rhs]
          ring
        have hF1 := hFub f g hf hg
        have hF2 : ∫ t in (0 : ℝ)..Real.pi,
            (∫ x : 𝕊 n, f x * sphericalTranslationFun n t g x ∂(σₛ n)) *
              K (Real.cos t) * (Real.sin t) ^ (n - 2) =
            (sphereSurfaceArea (n - 1))⁻¹ *
              ∫ x : 𝕊 n, (∫ y : 𝕊 n, g y * K ⟪(x : 𝔼 n), (y : 𝔼 n)⟫ ∂(σₛ n)) * f x ∂(σₛ n) := by
          rw [← hFub g f hg hf]
          refine intervalIntegral.integral_congr fun t _ ↦ ?_
          congr 2; exact integral_congr_ae (ae_of_all _ fun x ↦ mul_comm _ _)
        have hsym : ∫ x : 𝕊 n, (∫ y : 𝕊 n, f y * K ⟪(x : 𝔼 n), (y : 𝔼 n)⟫ ∂(σₛ n)) * g x ∂(σₛ n) =
            ∫ x : 𝕊 n, (∫ y : 𝕊 n, g y * K ⟪(x : 𝔼 n), (y : 𝔼 n)⟫ ∂(σₛ n)) * f x ∂(σₛ n) := by
          have hint_xy : Integrable (fun p : (𝕊 n) × (𝕊 n) ↦
              f p.2 * g p.1 * K ⟪(p.1 : 𝔼 n), (p.2 : 𝔼 n)⟫) ((σₛ n).prod (σₛ n)) :=
            (((hf.comp continuous_snd).mul (hg.comp continuous_fst)).mul
              hK_cont).integrable_of_hasCompactSupport (.of_compactSpace _)
          have h1 : ∫ x : 𝕊 n, (∫ y : 𝕊 n, f y * K ⟪(x : 𝔼 n), (y : 𝔼 n)⟫ ∂(σₛ n)) * g x ∂(σₛ n) =
              ∫ x : 𝕊 n, ∫ y : 𝕊 n, f y * g x * K ⟪(x : 𝔼 n), (y : 𝔼 n)⟫ ∂(σₛ n) ∂(σₛ n) :=
            integral_congr_ae (ae_of_all _ fun x ↦ by
              dsimp only; rw [← integral_mul_const (g x)]
              exact integral_congr_ae (ae_of_all _ fun y ↦ by ring))
          have h2 : ∫ y : 𝕊 n, (∫ x : 𝕊 n, g x * K ⟪(y : 𝔼 n), (x : 𝔼 n)⟫ ∂(σₛ n)) * f y ∂(σₛ n) =
              ∫ y : 𝕊 n, ∫ x : 𝕊 n, f y * g x * K ⟪(x : 𝔼 n), (y : 𝔼 n)⟫ ∂(σₛ n) ∂(σₛ n) :=
            integral_congr_ae (ae_of_all _ fun y ↦ by
              dsimp only; rw [← integral_mul_const (f y)]
              exact integral_congr_ae (ae_of_all _ fun x ↦ by
                dsimp only; rw [real_inner_comm (y : 𝔼 n) (x : 𝔼 n)]; ring))
          rw [h1, h2, integral_integral_swap hint_xy]
        have hsub : ∫ t in (0 : ℝ)..Real.pi, D t * K (Real.cos t) * (Real.sin t) ^ (n - 2) =
            (∫ t in (0 : ℝ)..Real.pi,
              (∫ x : 𝕊 n, sphericalTranslationFun n t f x * g x ∂(σₛ n)) *
                K (Real.cos t) * (Real.sin t) ^ (n - 2)) -
            ∫ t in (0 : ℝ)..Real.pi,
              (∫ x : 𝕊 n, f x * sphericalTranslationFun n t g x ∂(σₛ n)) *
                K (Real.cos t) * (Real.sin t) ^ (n - 2) := by
          have hsub_fn : (fun t : ℝ ↦ D t * K (Real.cos t) * (Real.sin t) ^ (n - 2)) =
              (fun t ↦ (∫ x : 𝕊 n, sphericalTranslationFun n t f x * g x ∂(σₛ n)) *
                K (Real.cos t) * (Real.sin t) ^ (n - 2)) -
              (fun t ↦ (∫ x : 𝕊 n, f x * sphericalTranslationFun n t g x ∂(σₛ n)) *
                K (Real.cos t) * (Real.sin t) ^ (n - 2)) :=
            funext fun t ↦ by dsimp only [D, Pi.sub_apply]; ring
          rw [hsub_fn]
          exact intervalIntegral.integral_sub
            (((h1c.mul hKcos).mul (Real.continuous_sin.pow _)).intervalIntegrable 0 Real.pi)
            (((h2c.mul hKcos).mul (Real.continuous_sin.pow _)).intervalIntegrable 0 Real.pi)
        rw [hsub, hF1, hF2, hsym, sub_self]
    exact fun t ht ↦ sub_eq_zero.mp (hD0 t ht)
  simp_rw [sphericalTranslationFun_eq_arccos_cos hn1 θ hf.stronglyMeasurable,
    sphericalTranslationFun_eq_arccos_cos hn1 θ hg.stronglyMeasurable]
  exact hIcc _ ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩

/-- Measurability of `(x, ξ) ↦ (x, geodesicPoint hn θ x ξ)`. -/
private lemma measurable_geodesicPoint_pair_left {n : ℕ} (hn : 1 ≤ n) (θ : ℝ) :
    Measurable fun p : (𝕊 n) × (𝕊 (n - 1)) ↦ (p.1, geodesicPoint hn θ p.1 p.2) :=
  measurable_fst.prodMk (measurable_geodesicPoint_fixed_theta hn θ)

/-- Measurability of `(x, ξ) ↦ (geodesicPoint hn θ x ξ, x)`. -/
private lemma measurable_geodesicPoint_pair_right {n : ℕ} (hn : 1 ≤ n) (θ : ℝ) :
    Measurable fun p : (𝕊 n) × (𝕊 (n - 1)) ↦ (geodesicPoint hn θ p.1 p.2, p.1) :=
  (measurable_geodesicPoint_fixed_theta hn θ).prodMk measurable_fst

/-- Pushforward symmetry of `(σₛ n).prod (uniformSphereMeasure (𝔼 (n - 1)))` under
`(x, ξ) ↦ (x, geodesicPoint hn θ x ξ)`. -/
private lemma map_geodesicPoint_pair_symm {n : ℕ} (hn : 2 ≤ n) (θ : ℝ) :
    let hn1 : 1 ≤ n := by omega
    let μ := (σₛ n).prod (uniformSphereMeasure (𝔼 (n - 1)))
    μ.map (fun p ↦ (p.1, geodesicPoint hn1 θ p.1 p.2)) =
      μ.map (fun p ↦ (geodesicPoint hn1 θ p.1 p.2, p.1)) := by
  intro hn1 μ
  have := nontrivial_euclideanSpace_of_one_le (by omega : 1 ≤ n - 1)
  have hgeo_m := measurable_geodesicPoint_fixed_theta hn1 θ
  have hm1 := measurable_geodesicPoint_pair_left hn1 θ
  have hm2 := measurable_geodesicPoint_pair_right hn1 θ
  let μ1 := μ.map fun p ↦ (p.1, geodesicPoint hn1 θ p.1 p.2)
  let μ2 := μ.map fun p ↦ (geodesicPoint hn1 θ p.1 p.2, p.1)
  have : IsFiniteMeasure μ1 := Measure.isFiniteMeasure_map μ _
  have : IsFiniteMeasure μ2 := Measure.isFiniteMeasure_map μ _
  refine Measure.ext_of_integral_eq_on_compactlySupported fun F ↦ ?_
  have hprod_eq : ∀ (g f : C(𝕊 n, ℝ)),
      ∫ q : (𝕊 n) × (𝕊 n), g q.1 * f q.2 ∂μ1 = ∫ q : (𝕊 n) × (𝕊 n), g q.1 * f q.2 ∂μ2 := by
    intro g f
    have hgf_cont : Continuous fun q : (𝕊 n) × (𝕊 n) ↦ g q.1 * f q.2 :=
      (g.continuous.comp continuous_fst).mul (f.continuous.comp continuous_snd)
    rw [integral_map hm1.aemeasurable hgf_cont.aestronglyMeasurable,
      integral_map hm2.aemeasurable hgf_cont.aestronglyMeasurable]
    obtain ⟨Mg, hMg⟩ := isCompact_univ.exists_bound_of_continuousOn g.continuous.continuousOn
    obtain ⟨Mf, hMf⟩ := isCompact_univ.exists_bound_of_continuousOn f.continuous.continuousOn
    have h1 : Integrable (fun p : (𝕊 n) × (𝕊 (n - 1)) ↦
        g p.1 * f (geodesicPoint hn1 θ p.1 p.2)) μ :=
      (integrable_const (max Mg 0 * max Mf 0)).mono'
        ((g.continuous.comp continuous_fst).aestronglyMeasurable.mul
          (f.continuous.stronglyMeasurable.comp_measurable hgeo_m).aestronglyMeasurable)
        (ae_of_all _ fun p ↦ by
          rw [norm_mul]
          exact mul_le_mul ((hMg _ (mem_univ _)).trans (le_max_left _ _))
            ((hMf _ (mem_univ _)).trans (le_max_left _ _)) (norm_nonneg _) (le_max_right _ _))
    have h2 : Integrable (fun p : (𝕊 n) × (𝕊 (n - 1)) ↦
        g (geodesicPoint hn1 θ p.1 p.2) * f p.1) μ :=
      (integrable_const (max Mg 0 * max Mf 0)).mono'
        ((g.continuous.stronglyMeasurable.comp_measurable hgeo_m).aestronglyMeasurable.mul
          (f.continuous.comp continuous_fst).aestronglyMeasurable)
        (ae_of_all _ fun p ↦ by
          rw [norm_mul]
          exact mul_le_mul ((hMg _ (mem_univ _)).trans (le_max_left _ _))
            ((hMf _ (mem_univ _)).trans (le_max_left _ _)) (norm_nonneg _) (le_max_right _ _))
    rw [integral_prod _ h1, integral_prod _ h2]
    have hL : ∫ x : 𝕊 n, ∫ ξ : 𝕊 (n - 1), g x * f (geodesicPoint hn1 θ x ξ)
        ∂uniformSphereMeasure (𝔼 (n - 1)) ∂(σₛ n) =
        ∫ x : 𝕊 n, sphericalTranslationFun n θ f x * g x ∂(σₛ n) :=
      integral_congr_ae (ae_of_all _ fun x ↦ by
        dsimp only; rw [integral_const_mul, ← sphericalTranslationFun_def hn1, mul_comm])
    have hR : ∫ x : 𝕊 n, ∫ ξ : 𝕊 (n - 1), g (geodesicPoint hn1 θ x ξ) * f x
        ∂uniformSphereMeasure (𝔼 (n - 1)) ∂(σₛ n) =
        ∫ x : 𝕊 n, f x * sphericalTranslationFun n θ g x ∂(σₛ n) :=
      integral_congr_ae (ae_of_all _ fun x ↦ by
        dsimp only; rw [integral_mul_const, ← sphericalTranslationFun_def hn1, mul_comm])
    rw [hL, hR]
    exact integral_sphericalTranslationFun_mul_eq_of_continuous hn θ f.continuous g.continuous
  let S : Set C((𝕊 n) × (𝕊 n), ℝ) := {H | ∫ q, H q ∂μ1 = ∫ q, H q ∂μ2}
  have hcont_int (ν : Measure ((𝕊 n) × (𝕊 n))) [IsFiniteMeasure ν] :
      Continuous fun H : C((𝕊 n) × (𝕊 n), ℝ) ↦ ∫ q, H q ∂ν := by
    refine continuous_iff_continuousAt.mpr fun H₀ ↦ Metric.continuousAt_iff.mpr fun ε hε ↦ ?_
    have htot : (0 : ℝ) < ν.real univ + 1 :=
      add_pos_of_nonneg_of_pos ENNReal.toReal_nonneg zero_lt_one
    refine ⟨ε / (ν.real univ + 1), div_pos hε htot, fun H hH ↦ ?_⟩
    rw [Real.dist_eq, ← integral_sub
      (H.continuous.integrable_of_hasCompactSupport (.of_compactSpace _))
      (H₀.continuous.integrable_of_hasCompactSupport (.of_compactSpace _))]
    have hbd : ‖∫ q, (H q - H₀ q) ∂ν‖ ≤ dist H H₀ * ν.real univ := by
      calc ‖∫ q, (H q - H₀ q) ∂ν‖
          ≤ ∫ q, ‖H q - H₀ q‖ ∂ν := norm_integral_le_integral_norm _
        _ ≤ ∫ _, dist H H₀ ∂ν :=
            integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _) (integrable_const _)
              (ae_of_all _ fun q ↦ by
                dsimp only; rw [Real.norm_eq_abs, ← Real.dist_eq]
                exact ContinuousMap.dist_apply_le_dist (f := H) (g := H₀) q)
        _ = dist H H₀ * ν.real univ := by rw [integral_const, smul_eq_mul, mul_comm]
    calc |∫ q, (H q - H₀ q) ∂ν| = ‖∫ q, (H q - H₀ q) ∂ν‖ := rfl
      _ ≤ dist H H₀ * ν.real univ := hbd
      _ < (ε / (ν.real univ + 1)) * (ν.real univ + 1) := by
        nlinarith [dist_nonneg (x := H) (y := H₀), ENNReal.toReal_nonneg (a := ν univ)]
      _ = ε := div_mul_cancel₀ ε htot.ne'
  have hS_closed : IsClosed S := isClosed_eq (hcont_int μ1) (hcont_int μ2)
  let M : Set C((𝕊 n) × (𝕊 n), ℝ) :=
    {H | ∃ (g f : C(𝕊 n, ℝ)), H = (g.comp ContinuousMap.fst) * (f.comp ContinuousMap.snd)}
  let A : Subalgebra ℝ C((𝕊 n) × (𝕊 n), ℝ) := Algebra.adjoin ℝ M
  have hA_sub : (A : Set C((𝕊 n) × (𝕊 n), ℝ)) ⊆ S := by
    let Smod : Submodule ℝ C((𝕊 n) × (𝕊 n), ℝ) :=
      { carrier := S
        add_mem' := fun {H₁ H₂} h1 h2 ↦ by
          change ∫ q, (H₁ q + H₂ q) ∂μ1 = ∫ q, (H₁ q + H₂ q) ∂μ2
          rw [integral_add (H₁.continuous.integrable_of_hasCompactSupport (.of_compactSpace _))
              (H₂.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)),
            integral_add (H₁.continuous.integrable_of_hasCompactSupport (.of_compactSpace _))
              (H₂.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)), h1, h2]
        zero_mem' := by simp [S]
        smul_mem' := fun c {H} hH ↦ by
          change ∫ q, (c * H q) ∂μ1 = ∫ q, (c * H q) ∂μ2
          rw [integral_const_mul, integral_const_mul, hH] }
    have hM_mul : ∀ H₁ ∈ M, ∀ H₂ ∈ M, H₁ * H₂ ∈ M := by
      rintro _ ⟨g1, f1, rfl⟩ _ ⟨g2, f2, rfl⟩
      exact ⟨g1 * g2, f1 * f2, by ext q; simp; ring⟩
    have h1_mem : (1 : C((𝕊 n) × (𝕊 n), ℝ)) ∈ M := ⟨1, 1, by ext q; simp⟩
    have hclos_sub : (Submonoid.closure M : Set C((𝕊 n) × (𝕊 n), ℝ)) ⊆ M := fun x hx ↦
      Submonoid.closure_induction (fun _ hy ↦ hy) h1_mem (fun _ _ _ _ h1 h2 ↦ hM_mul _ h1 _ h2) hx
    have hA_le : A.toSubmodule ≤ Smod := by
      have hspan : A.toSubmodule = Submodule.span ℝ M :=
        Algebra.adjoin_eq_span_of_subset ℝ (hclos_sub.trans Submodule.subset_span)
      rw [hspan]
      exact Submodule.span_le.mpr (by rintro _ ⟨g, f, rfl⟩; exact hprod_eq g f)
    exact fun H hH ↦ hA_le hH
  have hA_sep : A.SeparatesPoints := by
    intro q1 q2 hne
    by_cases h1 : q1.1 ≠ q2.1
    · obtain ⟨i, hi⟩ : ∃ i : Fin n, (q1.1 : 𝔼 n) i ≠ (q2.1 : 𝔼 n) i := by
        by_contra hall; push Not at hall
        exact h1 (Subtype.ext (WithLp.ofLp_injective 2 (funext hall)))
      let g : C(𝕊 n, ℝ) := ⟨fun x ↦ (x : 𝔼 n) i,
        (PiLp.continuous_apply 2 _ i).comp continuous_subtype_val⟩
      let H : C((𝕊 n) × (𝕊 n), ℝ) :=
        (g.comp ContinuousMap.fst) * ((1 : C(𝕊 n, ℝ)).comp ContinuousMap.snd)
      have hH_mem : H ∈ A := Algebra.subset_adjoin (show H ∈ M from ⟨g, 1, rfl⟩)
      refine ⟨H, ⟨H, hH_mem, rfl⟩, ?_⟩
      simpa [H, g] using hi
    · push Not at h1
      have h2 : q1.2 ≠ q2.2 := fun h2 ↦ hne (Prod.ext h1 h2)
      obtain ⟨i, hi⟩ : ∃ i : Fin n, (q1.2 : 𝔼 n) i ≠ (q2.2 : 𝔼 n) i := by
        by_contra hall; push Not at hall
        exact h2 (Subtype.ext (WithLp.ofLp_injective 2 (funext hall)))
      let f : C(𝕊 n, ℝ) := ⟨fun x ↦ (x : 𝔼 n) i,
        (PiLp.continuous_apply 2 _ i).comp continuous_subtype_val⟩
      let H : C((𝕊 n) × (𝕊 n), ℝ) :=
        ((1 : C(𝕊 n, ℝ)).comp ContinuousMap.fst) * (f.comp ContinuousMap.snd)
      have hH_mem : H ∈ A := Algebra.subset_adjoin (show H ∈ M from ⟨1, f, rfl⟩)
      refine ⟨H, ⟨H, hH_mem, rfl⟩, ?_⟩
      simpa [H, f] using hi
  have htop := ContinuousMap.subalgebra_topologicalClosure_eq_top_of_separatesPoints A hA_sep
  have hmem : F.toContinuousMap ∈ closure (A : Set C((𝕊 n) × (𝕊 n), ℝ)) := by
    have : F.toContinuousMap ∈ A.topologicalClosure := by rw [htop]; trivial
    exact this
  exact (closure_minimal hA_sub hS_closed) hmem

/-- Marginal pushforward invariance: the pushforward of
`(σₛ n).prod (uniformSphereMeasure (𝔼 (n - 1)))` under `(x, ξ) ↦ geodesicPoint hn θ x ξ`
equals `σₛ n`. -/
theorem map_geodesicPoint_eq_toSphere {n : ℕ} (hn : 2 ≤ n) (θ : ℝ) :
    let hn1 : 1 ≤ n := by omega
    ((σₛ n).prod (uniformSphereMeasure (𝔼 (n - 1)))).map
        (fun p ↦ geodesicPoint hn1 θ p.1 p.2) = σₛ n := by
  intro hn1
  have := nontrivial_euclideanSpace_of_one_le (by omega : 1 ≤ n - 1)
  calc ((σₛ n).prod (uniformSphereMeasure (𝔼 (n - 1)))).map (fun p ↦ geodesicPoint hn1 θ p.1 p.2)
      = (((σₛ n).prod (uniformSphereMeasure (𝔼 (n - 1)))).map
          (fun p ↦ (geodesicPoint hn1 θ p.1 p.2, p.1))).map Prod.fst := by
        rw [Measure.map_map measurable_fst (measurable_geodesicPoint_pair_right hn1 θ)]; rfl
    _ = (((σₛ n).prod (uniformSphereMeasure (𝔼 (n - 1)))).map
          (fun p ↦ (p.1, geodesicPoint hn1 θ p.1 p.2))).map Prod.fst := by
        rw [map_geodesicPoint_pair_symm hn θ]
    _ = ((σₛ n).prod (uniformSphereMeasure (𝔼 (n - 1)))).map Prod.fst := by
        rw [Measure.map_map measurable_fst (measurable_geodesicPoint_pair_left hn1 θ)]; rfl
    _ = σₛ n := by rw [Measure.map_fst_prod, measure_univ, one_smul]

/-- Self-adjointness / symmetry of `sphericalTranslationFun` for integrable `f` and bounded
measurable `g` (in particular for `f ∈ L^1(𝕊 n)` and continuous `g`) (`2 ≤ n`). -/
theorem integral_sphericalTranslationFun_mul_eq {n : ℕ} (hn : 2 ≤ n) (θ : ℝ)
    {f g : (𝕊 n) → ℝ} (hf : Integrable f (σₛ n)) (hg : AEStronglyMeasurable g (σₛ n))
    (hgb : ∃ C, ∀ᵐ x ∂(σₛ n), ‖g x‖ ≤ C) :
    ∫ x : 𝕊 n, sphericalTranslationFun n θ f x * g x ∂(σₛ n) =
      ∫ x : 𝕊 n, f x * sphericalTranslationFun n θ g x ∂(σₛ n) := by
  have hn1 : 1 ≤ n := by omega
  have := nontrivial_euclideanSpace_of_one_le (by omega : 1 ≤ n - 1)
  let f' : (𝕊 n) → ℝ := hf.aestronglyMeasurable.mk f
  let g' : (𝕊 n) → ℝ := hg.mk g
  have hf'_sm : StronglyMeasurable f' := hf.aestronglyMeasurable.stronglyMeasurable_mk
  have hg'_sm : StronglyMeasurable g' := hg.stronglyMeasurable_mk
  have hff' : f =ᵐ[σₛ n] f' := hf.aestronglyMeasurable.ae_eq_mk
  have hgg' : g =ᵐ[σₛ n] g' := hg.ae_eq_mk
  have hgeo_m := measurable_geodesicPoint_fixed_theta hn1 θ
  have hm1 := measurable_geodesicPoint_pair_left hn1 θ
  have hm2 := measurable_geodesicPoint_pair_right hn1 θ
  let μ := (σₛ n).prod (uniformSphereMeasure (𝔼 (n - 1)))
  have hqmp : QuasiMeasurePreserving (fun p : (𝕊 n) × (𝕊 (n - 1)) ↦
      geodesicPoint hn1 θ p.1 p.2) μ (σₛ n) :=
    ⟨hgeo_m.aemeasurable, by rw [map_geodesicPoint_eq_toSphere hn θ]⟩
  have hSf_ae : sphericalTranslationFun n θ f =ᵐ[σₛ n] sphericalTranslationFun n θ f' := by
    filter_upwards [Measure.ae_ae_of_ae_prod (hqmp.ae hff')] with x hx
    rw [sphericalTranslationFun_def hn1, sphericalTranslationFun_def hn1]
    exact integral_congr_ae (hx.mono fun ξ hξ ↦ hξ)
  have hSg_ae : sphericalTranslationFun n θ g =ᵐ[σₛ n] sphericalTranslationFun n θ g' := by
    filter_upwards [Measure.ae_ae_of_ae_prod (hqmp.ae hgg')] with x hx
    rw [sphericalTranslationFun_def hn1, sphericalTranslationFun_def hn1]
    exact integral_congr_ae (hx.mono fun ξ hξ ↦ hξ)
  have hLHS_congr : ∫ x : 𝕊 n, sphericalTranslationFun n θ f x * g x ∂(σₛ n) =
      ∫ x : 𝕊 n, sphericalTranslationFun n θ f' x * g' x ∂(σₛ n) :=
    integral_congr_ae (hSf_ae.mul hgg')
  have hRHS_congr : ∫ x : 𝕊 n, f x * sphericalTranslationFun n θ g x ∂(σₛ n) =
      ∫ x : 𝕊 n, f' x * sphericalTranslationFun n θ g' x ∂(σₛ n) :=
    integral_congr_ae (hff'.mul hSg_ae)
  rw [hLHS_congr, hRHS_congr]
  rcases hgb with ⟨C, hC⟩
  have hC' : ∀ᵐ x ∂(σₛ n), ‖g' x‖ ≤ max C 0 := by
    filter_upwards [hC, hgg'] with x hx heq
    rw [← heq]; exact hx.trans (le_max_left _ _)
  have hf'_int : Integrable f' (σₛ n) := hf.congr hff'
  have h1_int : Integrable (fun p : (𝕊 n) × (𝕊 (n - 1)) ↦
      f' (geodesicPoint hn1 θ p.1 p.2) * g' p.1) μ := by
    refine ⟨((hf'_sm.comp_measurable hgeo_m).mul
      (hg'_sm.comp_measurable measurable_fst)).aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    have hbd : ∀ᵐ p ∂μ, ‖f' (geodesicPoint hn1 θ p.1 p.2) * g' p.1‖ₑ ≤
        ENNReal.ofReal (max C 0) * ‖f' (geodesicPoint hn1 θ p.1 p.2)‖ₑ := by
      have hae1 : ∀ᵐ p ∂μ, ‖g' p.1‖ ≤ max C 0 :=
        (measurePreserving_fst (μ := σₛ n)
          (ν := uniformSphereMeasure (𝔼 (n - 1)))).quasiMeasurePreserving.ae hC'
      filter_upwards [hae1] with p hp
      rw [eNorm_mul, mul_comm]
      exact mul_le_mul_of_nonneg_right
        ((ofReal_norm (g' p.1)).symm ▸ ENNReal.ofReal_le_ofReal hp) zero_le
    calc ∫⁻ p, ‖f' (geodesicPoint hn1 θ p.1 p.2) * g' p.1‖ₑ ∂μ
        ≤ ∫⁻ p, ENNReal.ofReal (max C 0) * ‖f' (geodesicPoint hn1 θ p.1 p.2)‖ₑ ∂μ :=
          lintegral_mono_ae hbd
      _ = ENNReal.ofReal (max C 0) * ∫⁻ p, ‖f' (geodesicPoint hn1 θ p.1 p.2)‖ₑ ∂μ :=
          lintegral_const_mul _ (hf'_sm.comp_measurable hgeo_m).eNorm
      _ = ENNReal.ofReal (max C 0) * ∫⁻ y, ‖f' y‖ₑ ∂(σₛ n) := by
          rw [← lintegral_map hf'_sm.eNorm hgeo_m, map_geodesicPoint_eq_toSphere hn θ]
      _ < ∞ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf'_int.2
  have h2_int : Integrable (fun p : (𝕊 n) × (𝕊 (n - 1)) ↦
      f' p.1 * g' (geodesicPoint hn1 θ p.1 p.2)) μ := by
    refine ⟨((hf'_sm.comp_measurable measurable_fst).mul
      (hg'_sm.comp_measurable hgeo_m)).aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    have hbd : ∀ᵐ p ∂μ, ‖f' p.1 * g' (geodesicPoint hn1 θ p.1 p.2)‖ₑ ≤
        ENNReal.ofReal (max C 0) * ‖f' p.1‖ₑ := by
      filter_upwards [hqmp.ae hC'] with p hp
      rw [eNorm_mul, mul_comm]
      exact mul_le_mul_of_nonneg_right
        ((ofReal_norm (g' _)).symm ▸ ENNReal.ofReal_le_ofReal hp) zero_le
    calc ∫⁻ p, ‖f' p.1 * g' (geodesicPoint hn1 θ p.1 p.2)‖ₑ ∂μ
        ≤ ∫⁻ p, ENNReal.ofReal (max C 0) * ‖f' p.1‖ₑ ∂μ := lintegral_mono_ae hbd
      _ = ENNReal.ofReal (max C 0) * ∫⁻ p, ‖f' p.1‖ₑ ∂μ :=
          lintegral_const_mul _ (hf'_sm.comp_measurable measurable_fst).eNorm
      _ = ENNReal.ofReal (max C 0) * ∫⁻ y, ‖f' y‖ₑ ∂(σₛ n) := by
          rw [← lintegral_map hf'_sm.eNorm measurable_fst, Measure.map_fst_prod, measure_univ,
            one_smul]
      _ < ∞ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf'_int.2
  have hL : ∫ x : 𝕊 n, sphericalTranslationFun n θ f' x * g' x ∂(σₛ n) =
      ∫ p, f' (geodesicPoint hn1 θ p.1 p.2) * g' p.1 ∂μ := by
    rw [integral_prod _ h1_int]
    exact integral_congr_ae (ae_of_all _ fun x ↦ by
      dsimp only; rw [integral_mul_const, sphericalTranslationFun_def hn1])
  have hR : ∫ x : 𝕊 n, f' x * sphericalTranslationFun n θ g' x ∂(σₛ n) =
      ∫ p, f' p.1 * g' (geodesicPoint hn1 θ p.1 p.2) ∂μ := by
    rw [integral_prod _ h2_int]
    exact integral_congr_ae (ae_of_all _ fun x ↦ by
      dsimp only; rw [integral_const_mul, sphericalTranslationFun_def hn1])
  rw [hL, hR]
  have hfg_sm : StronglyMeasurable fun q : (𝕊 n) × (𝕊 n) ↦ f' q.2 * g' q.1 :=
    (hf'_sm.comp_measurable measurable_snd).mul (hg'_sm.comp_measurable measurable_fst)
  calc ∫ p, f' (geodesicPoint hn1 θ p.1 p.2) * g' p.1 ∂μ
      = ∫ q, f' q.2 * g' q.1 ∂(μ.map fun p ↦ (p.1, geodesicPoint hn1 θ p.1 p.2)) :=
        (integral_map hm1.aemeasurable hfg_sm.aestronglyMeasurable).symm
    _ = ∫ q, f' q.2 * g' q.1 ∂(μ.map fun p ↦ (geodesicPoint hn1 θ p.1 p.2, p.1)) := by
        rw [map_geodesicPoint_pair_symm hn θ]
    _ = ∫ p, f' p.1 * g' (geodesicPoint hn1 θ p.1 p.2) ∂μ :=
        integral_map hm2.aemeasurable hfg_sm.aestronglyMeasurable

/-- `aestronglyMeasurable` preservation for `sphericalTranslationFun` (`2 ≤ n`). -/
theorem aestronglyMeasurable_sphericalTranslationFun {n : ℕ} (hn : 2 ≤ n) (θ : ℝ)
    {f : (𝕊 n) → ℝ} (hf : AEStronglyMeasurable f (σₛ n)) :
    AEStronglyMeasurable (sphericalTranslationFun n θ f) (σₛ n) := by
  have hn1 : 1 ≤ n := by omega
  have := nontrivial_euclideanSpace_of_one_le (by omega : 1 ≤ n - 1)
  let g : (𝕊 n) → ℝ := hf.mk f
  have hg_sm : StronglyMeasurable g := hf.stronglyMeasurable_mk
  have hgeo_m := measurable_geodesicPoint_fixed_theta hn1 θ
  have hqmp : QuasiMeasurePreserving (fun p : (𝕊 n) × (𝕊 (n - 1)) ↦
      geodesicPoint hn1 θ p.1 p.2) ((σₛ n).prod (uniformSphereMeasure (𝔼 (n - 1)))) (σₛ n) :=
    ⟨hgeo_m.aemeasurable, by rw [map_geodesicPoint_eq_toSphere hn θ]⟩
  have hS_ae : sphericalTranslationFun n θ g =ᵐ[σₛ n] sphericalTranslationFun n θ f := by
    filter_upwards [Measure.ae_ae_of_ae_prod (hqmp.ae hf.ae_eq_mk.symm)] with x hx
    rw [sphericalTranslationFun_def hn1, sphericalTranslationFun_def hn1]
    exact integral_congr_ae (hx.mono fun ξ hξ ↦ hξ)
  have hSg_sm : StronglyMeasurable (sphericalTranslationFun n θ g) := by
    have hfn : sphericalTranslationFun n θ g =
        fun x ↦ ∫ ξ : 𝕊 (n - 1), g (geodesicPoint hn1 θ x ξ)
          ∂uniformSphereMeasure (𝔼 (n - 1)) :=
      funext fun x ↦ sphericalTranslationFun_def hn1 θ g x
    rw [hfn]
    exact (hg_sm.comp_measurable hgeo_m).integral_prod_right'
  exact hSg_sm.aestronglyMeasurable.congr hS_ae

/-- $L^p$ contraction of `sphericalTranslationFun` for all `1 ≤ p ≤ ∞` (`2 ≤ n`). -/
theorem eLpNorm_sphericalTranslationFun_le {n : ℕ} (hn : 2 ≤ n) {p : ℝ≥0∞} (hp : 1 ≤ p) (θ : ℝ)
    {f : (𝕊 n) → ℝ} (hf : AEStronglyMeasurable f (σₛ n)) :
    eLpNorm (sphericalTranslationFun n θ f) p (σₛ n) ≤ eLpNorm f p (σₛ n) := by
  have hn1 : 1 ≤ n := by omega
  have := nontrivial_euclideanSpace_of_one_le (by omega : 1 ≤ n - 1)
  let g : (𝕊 n) → ℝ := hf.mk f
  have hg_sm : StronglyMeasurable g := hf.stronglyMeasurable_mk
  have hfg : f =ᵐ[σₛ n] g := hf.ae_eq_mk
  have hgeo_m := measurable_geodesicPoint_fixed_theta hn1 θ
  have hqmp : QuasiMeasurePreserving (fun p : (𝕊 n) × (𝕊 (n - 1)) ↦
      geodesicPoint hn1 θ p.1 p.2) ((σₛ n).prod (uniformSphereMeasure (𝔼 (n - 1)))) (σₛ n) :=
    ⟨hgeo_m.aemeasurable, by rw [map_geodesicPoint_eq_toSphere hn θ]⟩
  have hS_ae : sphericalTranslationFun n θ f =ᵐ[σₛ n] sphericalTranslationFun n θ g := by
    filter_upwards [Measure.ae_ae_of_ae_prod (hqmp.ae hfg)] with x hx
    rw [sphericalTranslationFun_def hn1, sphericalTranslationFun_def hn1]
    exact integral_congr_ae (hx.mono fun ξ hξ ↦ hξ)
  rw [eLpNorm_congr_ae hS_ae, eLpNorm_congr_ae hfg]
  have hp0 : p ≠ 0 := (lt_of_lt_of_le zero_lt_one hp).ne'
  have hSg_ae : AEStronglyMeasurable (sphericalTranslationFun n θ g) (σₛ n) :=
    aestronglyMeasurable_sphericalTranslationFun hn θ hg_sm.aestronglyMeasurable
  by_cases hpinf : p = ∞
  · subst hpinf
    rw [eLpNorm_exponent_top hSg_ae, eLpNorm_exponent_top hg_sm.aestronglyMeasurable,
      eLpNormEssSup, eLpNormEssSup]
    set C : ℝ≥0∞ := essSup (fun y : 𝕊 n ↦ ‖g y‖ₑ) (σₛ n)
    have hle_g : ∀ᵐ y ∂(σₛ n), ‖g y‖ₑ ≤ C := ae_le_essSup (f := fun y : 𝕊 n ↦ ‖g y‖ₑ)
    refine essSup_le_of_ae_le C ?_
    filter_upwards [Measure.ae_ae_of_ae_prod (hqmp.ae hle_g)] with x hx
    rw [sphericalTranslationFun_def hn1]
    have hx' : ∀ᵐ ξ ∂uniformSphereMeasure (𝔼 (n - 1)), ‖g (geodesicPoint hn1 θ x ξ)‖ₑ ≤ C := hx
    calc ‖∫ ξ : 𝕊 (n - 1), g (geodesicPoint hn1 θ x ξ) ∂uniformSphereMeasure (𝔼 (n - 1))‖ₑ
        ≤ ∫⁻ ξ : 𝕊 (n - 1), ‖g (geodesicPoint hn1 θ x ξ)‖ₑ ∂uniformSphereMeasure (𝔼 (n - 1)) :=
          eNorm_integral_le_lintegral_eNorm _
      _ ≤ ∫⁻ _ : 𝕊 (n - 1), C ∂uniformSphereMeasure (𝔼 (n - 1)) := lintegral_mono_ae hx'
      _ = C := by simp
  · rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hpinf hSg_ae,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hpinf hg_sm.aestronglyMeasurable]
    have hpr_ge : 1 ≤ p.toReal := by
      simpa using ENNReal.toReal_mono hpinf hp
    have hpr_pos : 0 < p.toReal := lt_of_lt_of_le zero_lt_one hpr_ge
    have hmeas_F : Measurable fun q : (𝕊 n) × (𝕊 (n - 1)) ↦ ‖g (geodesicPoint hn1 θ q.1 q.2)‖ₑ :=
      (hg_sm.comp_measurable hgeo_m).eNorm
    have hpt : ∀ x : 𝕊 n, ‖sphericalTranslationFun n θ g x‖ₑ ^ p.toReal ≤
        ∫⁻ ξ : 𝕊 (n - 1), ‖g (geodesicPoint hn1 θ x ξ)‖ₑ ^ p.toReal
          ∂uniformSphereMeasure (𝔼 (n - 1)) := fun x ↦ by
      rw [sphericalTranslationFun_def hn1]
      have h1 : ‖∫ ξ : 𝕊 (n - 1), g (geodesicPoint hn1 θ x ξ) ∂uniformSphereMeasure (𝔼 (n - 1))‖ₑ ≤
          ∫⁻ ξ : 𝕊 (n - 1), ‖g (geodesicPoint hn1 θ x ξ)‖ₑ ∂uniformSphereMeasure (𝔼 (n - 1)) :=
        eNorm_integral_le_lintegral_eNorm _
      have h2 : ∫⁻ ξ : 𝕊 (n - 1), ‖g (geodesicPoint hn1 θ x ξ)‖ₑ ∂uniformSphereMeasure (𝔼 (n - 1)) ≤
          (∫⁻ ξ : 𝕊 (n - 1), ‖g (geodesicPoint hn1 θ x ξ)‖ₑ ^ p.toReal
            ∂uniformSphereMeasure (𝔼 (n - 1))) ^ (1 / p.toReal) := by
        by_cases hp1 : p.toReal = 1
        · simp [hp1]
        · have hp_gt : 1 < p.toReal := lt_of_le_of_ne hpr_ge (Ne.symm hp1)
          have hq : p.toReal.HolderConjugate (p.toReal / (p.toReal - 1)) :=
            Real.holderConjugate_iff.mpr ⟨hp_gt, by
              have hsub : p.toReal - 1 ≠ 0 := sub_ne_zero.mpr hp_gt.ne'
              field_simp; ring⟩
          have hmeas_x : AEMeasurable (fun ξ : 𝕊 (n - 1) ↦ ‖g (geodesicPoint hn1 θ x ξ)‖ₑ)
              (uniformSphereMeasure (𝔼 (n - 1))) :=
            (hg_sm.comp_measurable
              (continuous_geodesicPoint_right hn1 θ x).measurable).eNorm.aemeasurable
          have hhol := ENNReal.lintegral_mul_le_Lp_mul_Lq (uniformSphereMeasure (𝔼 (n - 1))) hq
            (g := fun _ ↦ (1 : ℝ≥0∞)) hmeas_x aemeasurable_const
          simpa using hhol
      calc ‖∫ ξ : 𝕊 (n - 1), g (geodesicPoint hn1 θ x ξ) ∂uniformSphereMeasure (𝔼 (n - 1))‖ₑ ^
            p.toReal
          ≤ ((∫⁻ ξ : 𝕊 (n - 1), ‖g (geodesicPoint hn1 θ x ξ)‖ₑ ^ p.toReal
              ∂uniformSphereMeasure (𝔼 (n - 1))) ^ (1 / p.toReal)) ^ p.toReal :=
            ENNReal.rpow_le_rpow (h1.trans h2) hpr_pos.le
        _ = ∫⁻ ξ : 𝕊 (n - 1), ‖g (geodesicPoint hn1 θ x ξ)‖ₑ ^ p.toReal
              ∂uniformSphereMeasure (𝔼 (n - 1)) := by
            rw [← ENNReal.rpow_mul, one_div_mul_cancel hpr_pos.ne', ENNReal.rpow_one]
    have hprod : ∫⁻ x : 𝕊 n, ∫⁻ ξ : 𝕊 (n - 1), ‖g (geodesicPoint hn1 θ x ξ)‖ₑ ^ p.toReal
        ∂uniformSphereMeasure (𝔼 (n - 1)) ∂(σₛ n) =
        ∫⁻ y : 𝕊 n, ‖g y‖ₑ ^ p.toReal ∂(σₛ n) := by
      rw [← lintegral_prod _ (hmeas_F.pow_const p.toReal).aemeasurable,
        ← lintegral_map (hg_sm.eNorm.pow_const p.toReal) hgeo_m,
        map_geodesicPoint_eq_toSphere hn θ]
    calc (∫⁻ x : 𝕊 n, ‖sphericalTranslationFun n θ g x‖ₑ ^ p.toReal ∂(σₛ n)) ^ (1 / p.toReal)
        ≤ (∫⁻ x : 𝕊 n, ∫⁻ ξ : 𝕊 (n - 1), ‖g (geodesicPoint hn1 θ x ξ)‖ₑ ^ p.toReal
            ∂uniformSphereMeasure (𝔼 (n - 1)) ∂(σₛ n)) ^ (1 / p.toReal) :=
          ENNReal.rpow_le_rpow (lintegral_mono hpt) (by positivity)
      _ = (∫⁻ y : 𝕊 n, ‖g y‖ₑ ^ p.toReal ∂(σₛ n)) ^ (1 / p.toReal) := by rw [hprod]

/-- `MemLp` preservation for `sphericalTranslationFun` (`2 ≤ n`, `1 ≤ p ≤ ∞`). -/
theorem memLp_sphericalTranslationFun {n : ℕ} (hn : 2 ≤ n) {p : ℝ≥0∞} (hp : 1 ≤ p) (θ : ℝ)
    {f : (𝕊 n) → ℝ} (hf : MemLp f p (σₛ n)) :
    MemLp (sphericalTranslationFun n θ f) p (σₛ n) :=
  lt_of_le_of_lt (eLpNorm_sphericalTranslationFun_le hn hp θ hf.aestronglyMeasurable) hf

end SphericalTranslationFun

end MvPolynomial
