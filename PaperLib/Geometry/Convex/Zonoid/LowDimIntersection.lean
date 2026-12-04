module

public import PaperLib.Geometry.Convex.Zonoid.EllipsoidSandwich
public import PaperLib.Geometry.Convex.Zonoid.KoldobskyIntersection

import PaperLib.Geometry.Convex.PolarSection
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Measure.Prod
import TauCeti.Analysis.Convex.Gauge.Basic
import TauCeti.Analysis.Fourier.ChangeOfVariables
import TauCeti.Analysis.InnerProductSpace.Adjoint
import TauCeti.Analysis.InnerProductSpace.LinearIsometry
import TauCeti.Geometry.Euclidean.Volume.Sphere
import TauCeti.MeasureTheory.Integral.Dilation
import TauCeti.MeasureTheory.Integral.Exp.Decay
import TauCeti.MeasureTheory.Measure.Lebesgue.BrunnMinkowski.Section
import TauCeti.MeasureTheory.Measure.Lebesgue.OrthogonalSlices

/-!
# Intersection Bodies in Low Dimensions and Ellipsoids

This module proves three classical structural theorems and two non-tautology sharpness benchmarks
in the theory of Gardner–Zhang intersection bodies, all strictly under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):
- **Dimension `2`**: every origin-symmetric star body and convex body (`0 ∈ int(K)`) is an
  intersection body, realized as Lutwak's intersection body of a half-scale $90^\circ$-rotated
  copy.
- **Origin-centered ellipsoids (`dim ≥ 2`)**: every origin-centered ellipsoid is an intersection
  body, via linear change of variables in the Fourier transform and Koldobsky's characterization.
- **Dimension `2 ≤ dim ≤ 4`**: every origin-symmetric convex body with `0 ∈ int(K)` is an
  intersection body (Gardner 1994; Koldobsky 1998b; GKS 1999; Koldobsky 2005, Cor. 4.14), proved
  via damped Laplace–Fourier inversion, Brunn's concavity principle, layer-cake slicing, and
  explicit Laplace–sine integrals for $n \in \{3, 4\}$.
- **Three-dimensional benchmarks**: $\overline{B}(e_0, 2) \subseteq \mathbb{R}^3$ (`0 ∈ int`,
  non-symmetric) and a smooth origin-symmetric star body in $\mathbb{R}^3$ fail to be
  intersection bodies.

## Main declarations
* `StarBody.isIntersectionBody_of_finrank_eq_two`
* `ConvexBody.isIntersectionBody_of_finrank_eq_two`
* `ConvexBody.IsOriginEllipsoid.isIntersectionBody`
* `ConvexBody.isIntersectionBody_of_finrank_le_four`
* `ConvexBody.not_isIntersectionBody_shiftedClosedBall_fin_three`
* `StarBody.exists_isOriginSymmetric_not_isIntersectionBody_fin_three`
-/

public section

open Filter FourierTransform MeasureTheory Metric Module SchwartzMap Set
open scoped InnerProductSpace Pointwise Topology

/-! ### Section 1: Dimension Two -/

namespace StarBody

section DimTwo

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma orthonormal_fin2_inner (b : OrthonormalBasis (Fin 2) ℝ E) :
    ⟪b 0, b 0⟫_ℝ = 1 ∧ ⟪b 1, b 1⟫_ℝ = 1 ∧ ⟪b 0, b 1⟫_ℝ = 0 ∧ ⟪b 1, b 0⟫_ℝ = 0 :=
  ⟨by rw [real_inner_self_eq_norm_sq, b.orthonormal.1 0, one_pow],
   by rw [real_inner_self_eq_norm_sq, b.orthonormal.1 1, one_pow],
   b.orthonormal.2 (by decide), b.orthonormal.2 (by decide)⟩

omit [MeasurableSpace E] [BorelSpace E] in
private noncomputable def quarterTurn (hdim2 : Module.finrank ℝ E = 2) : E ≃ₗᵢ[ℝ] E :=
  let b : OrthonormalBasis (Fin 2) ℝ E := (stdOrthonormalBasis ℝ E).reindex (finCongr hdim2)
  let fwd : E →ₗ[ℝ] E := {
    toFun := fun x ↦ (-⟪b 1, x⟫_ℝ) • b 0 + ⟪b 0, x⟫_ℝ • b 1
    map_add' := fun x y ↦ by simp only [inner_add_right, neg_add, add_smul]; abel
    map_smul' := fun c x ↦ by
      simp only [RingHom.id_apply, inner_smul_right, smul_add, smul_smul]; congr 2; ring }
  let inv : E →ₗ[ℝ] E := {
    toFun := fun x ↦ ⟪b 1, x⟫_ℝ • b 0 + (-⟪b 0, x⟫_ℝ) • b 1
    map_add' := fun x y ↦ by simp only [inner_add_right, neg_add, add_smul]; abel
    map_smul' := fun c x ↦ by
      simp only [RingHom.id_apply, inner_smul_right, smul_add, smul_smul]; congr 2; ring }
  let eqv : E ≃ₗ[ℝ] E := by
    have hcomp : ∀ x : E, fwd (inv x) = x ∧ inv (fwd x) = x := fun x ↦ by
      obtain ⟨h00, h11, h01, h10⟩ := orthonormal_fin2_inner b
      dsimp only [fwd, inv, LinearMap.coe_mk, AddHom.coe_mk]
      constructor <;>
      · simp only [inner_add_right, inner_smul_right, h00, h11, h01, h10, mul_one, mul_zero,
          add_zero, zero_add, neg_neg]
        simpa [Fin.sum_univ_two] using b.sum_repr' x
    exact LinearEquiv.ofLinearMap fwd inv (by ext x; exact (hcomp x).1)
      (by ext x; exact (hcomp x).2)
  { toLinearEquiv := eqv
    norm_map' := fun x ↦ by
      rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← real_inner_self_eq_norm_sq,
        ← real_inner_self_eq_norm_sq]
      obtain ⟨h00, h11, h01, h10⟩ := orthonormal_fin2_inner b
      conv_rhs => rw [← b.sum_repr' x, Fin.sum_univ_two]
      change ⟪(-⟪b 1, x⟫_ℝ) • b 0 + ⟪b 0, x⟫_ℝ • b 1,
        (-⟪b 1, x⟫_ℝ) • b 0 + ⟪b 0, x⟫_ℝ • b 1⟫_ℝ = _
      simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
        RCLike.conj_to_real, h00, h11, h01, h10]; ring }

omit [MeasurableSpace E] [BorelSpace E] in
private lemma inner_quarterTurn_self (hdim2 : Module.finrank ℝ E = 2) (x : E) :
    ⟪x, quarterTurn hdim2 x⟫_ℝ = 0 := by
  let b : OrthonormalBasis (Fin 2) ℝ E := (stdOrthonormalBasis ℝ E).reindex (finCongr hdim2)
  change ⟪x, (-⟪b 1, x⟫_ℝ) • b 0 + ⟪b 0, x⟫_ℝ • b 1⟫_ℝ = 0
  rw [inner_add_right, inner_smul_right, inner_smul_right, real_inner_comm x (b 0),
    real_inner_comm x (b 1)]; ring

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma radialFun_smul_set_pos (S : Set E) {c : ℝ} (hc : 0 < c) (u : E) :
    Convex.radialFun (c • S) u = c * Convex.radialFun S u := by
  have hset : {d : ℝ | 0 ≤ d ∧ d • u ∈ c • S} = c • {t : ℝ | 0 ≤ t ∧ t • u ∈ S} := by
    ext d; simp only [mem_ofPred_eq, mem_smul_set, smul_eq_mul]
    exact ⟨fun ⟨hd, y, hy, hye⟩ ↦ ⟨c⁻¹ * d, ⟨mul_nonneg (inv_nonneg.mpr hc.le) hd, by
      rwa [mul_smul, ← hye, smul_smul, inv_mul_cancel₀ hc.ne', one_smul]⟩,
      mul_inv_cancel_left₀ hc.ne' d⟩, fun ⟨t, ⟨ht, htu⟩, h⟩ ↦
      ⟨h ▸ mul_nonneg hc.le ht, t • u, htu, by rw [← h, smul_smul, mul_comm]⟩⟩
  rw [Convex.radialFun_def, hset, Convex.radialFun_def]; exact Real.sSup_smul_of_nonneg hc.le _

private lemma toSphere_volume_real_univ_finrank_one {W : Type*} [NormedAddCommGroup W]
    [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] [MeasurableSpace W] [BorelSpace W]
    (hW : Module.finrank ℝ W = 1) : (volume : Measure W).toSphere.real univ = 2 := by
  rw [Measure.real, TauCeti.toSphere_volume_apply_univ, hW]
  norm_num [Real.Gamma_one_half_eq, ← Real.sqrt_eq_rpow]
  rw [mul_div_cancel_right₀ _ (Real.sqrt_pos.mpr Real.pi_pos).ne',
    ENNReal.toReal_ofReal zero_le_two]

/-- Every origin-symmetric star body in a two-dimensional real inner product space is a
Gardner–Zhang intersection body (realized directly as Lutwak's intersection body of a
half-scale $90^\circ$-rotated copy). -/
theorem isIntersectionBody_of_finrank_eq_two (hdim2 : Module.finrank ℝ E = 2)
    {K : StarBody E} (hK : K.IsOriginSymmetric) : K.IsIntersectionBody (by omega) := by
  have hdim : 2 ≤ Module.finrank ℝ E := by omega
  let J : E ≃ₗᵢ[ℝ] E := quarterTurn hdim2
  let L : StarBody E := ⟨(1 / 2 : ℝ) • (J '' (K : Set E)),
    (K.isStarBody.image_linearIsometryEquiv J).smul_pos (by norm_num)⟩
  have hKL : K = L.lutwakIntersectionBody hdim := by
    refine SetLike.coe_injective (K.isStarBody.eq_of_radialFun_eq
      (L.lutwakIntersectionBody hdim).isStarBody fun ξ ↦ ?_)
    rw [StarBody.radialFun_lutwakIntersectionBody_eq_inv_mul_funkTransform hdim L ξ, hdim2]
    norm_num only [Nat.cast_ofNat, pow_one]; rw [one_mul, Convex.funkTransform_def]
    have hW1 : Module.finrank ℝ (ℝ ∙ ξ.1)ᗮ = 1 := by
      have h := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ ξ.1)
      have hne : ξ.1 ≠ 0 := fun h0 ↦ by
        have h1 := mem_sphere_zero_iff_norm.mp ξ.2; simp [h0] at h1
      rw [finrank_span_singleton hne, hdim2] at h; omega
    let u₀ : (ℝ ∙ ξ.1)ᗮ := ⟨J ξ.1, Submodule.mem_orthogonal_singleton_iff_inner_left.mpr
      (by rw [real_inner_comm]; exact inner_quarterTurn_self hdim2 ξ.1)⟩
    have hu₀_norm : ‖u₀‖ = 1 := by
      change ‖J ξ.1‖ = 1; rw [J.norm_map, mem_sphere_zero_iff_norm.mp ξ.2]
    have hu₀_ne : u₀ ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hu₀_norm; exact zero_ne_one hu₀_norm
    have hspan_top : ℝ ∙ u₀ = ⊤ :=
      Submodule.eq_top_of_finrank_eq (by rw [finrank_span_singleton hu₀_ne, hW1])
    have hu_cases : ∀ u : sphere (0 : (ℝ ∙ ξ.1)ᗮ) 1, u.1 = u₀ ∨ u.1 = -u₀ := fun u ↦ by
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (by rw [hspan_top]; trivial : u.1 ∈ ℝ ∙ u₀)
      have hnorm : |c| = 1 := by
        have h1 := mem_sphere_zero_iff_norm.mp u.2
        rwa [← hc, norm_smul, Real.norm_eq_abs, hu₀_norm, mul_one] at h1
      rcases (abs_eq zero_le_one).mp hnorm with rfl | rfl <;>
        [exact Or.inl (by simpa using hc.symm); exact Or.inr (by simpa using hc.symm)]
    have hrad_const : ∀ u : sphere (0 : (ℝ ∙ ξ.1)ᗮ) 1,
        Convex.radialFun (L : Set E) (Convex.orthoSphereIncl ξ u).1 =
          (1 / 2 : ℝ) * Convex.radialFun (K : Set E) ξ.1 := fun u ↦ by
      change Convex.radialFun ((1 / 2 : ℝ) • (J '' (K : Set E))) (u.1 : E) = _
      rw [radialFun_smul_set_pos _ (by norm_num), Convex.radialFun_image_linearIsometryEquiv]
      rcases hu_cases u with hu | hu
      · rw [hu]; change (1 / 2 : ℝ) * Convex.radialFun (K : Set E) (J.symm (J ξ.1)) = _
        rw [J.symm_apply_apply]
      · rw [hu]; change (1 / 2 : ℝ) * Convex.radialFun (K : Set E) (J.symm (-(J ξ.1))) = _
        rw [map_neg, J.symm_apply_apply, hK.radialFun_neg]
    simp_rw [hrad_const]
    rw [integral_const, smul_eq_mul, toSphere_volume_real_univ_finrank_one hW1]; ring_nf; rfl
  rw [hKL]; exact StarBody.isIntersectionBody_lutwakIntersectionBody hdim L

end DimTwo

end StarBody

namespace ConvexBody

/-- Every origin-symmetric convex body containing `0` in its interior in a two-dimensional real
inner product space is a Gardner–Zhang intersection body. -/
theorem isIntersectionBody_of_finrank_eq_two {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (hdim2 : Module.finrank ℝ E = 2) {K : ConvexBody E} (hK : K.IsOriginSymmetric)
    (h0 : (0 : E) ∈ interior (K : Set E)) : K.IsIntersectionBody (by omega) h0 := by
  rw [ConvexBody.isIntersectionBody_iff]
  exact StarBody.isIntersectionBody_of_finrank_eq_two hdim2 (hK.toStarBody h0)

/-! ### Section 2: Origin-Centered Ellipsoids -/

section Ellipsoid

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private noncomputable def cleAdjoint (T : E ≃L[ℝ] E) : E ≃L[ℝ] E :=
  ContinuousLinearEquiv.equivOfInverse (T : E →L[ℝ] E).adjoint (T.symm : E →L[ℝ] E).adjoint
    (fun x ↦ by
      have h : (T.symm : E →L[ℝ] E).adjoint.comp (T : E →L[ℝ] E).adjoint =
          ContinuousLinearMap.id ℝ E := by
        rw [← ContinuousLinearMap.adjoint_comp, T.coe_comp_coe_symm,
          ContinuousLinearMap.adjoint_id]
      exact DFunLike.congr_fun h x)
    (fun x ↦ by
      have h : (T : E →L[ℝ] E).adjoint.comp (T.symm : E →L[ℝ] E).adjoint =
          ContinuousLinearMap.id ℝ E := by
        rw [← ContinuousLinearMap.adjoint_comp, T.coe_symm_comp_coe,
          ContinuousLinearMap.adjoint_id]
      exact DFunLike.congr_fun h x)

omit [MeasurableSpace E] [BorelSpace E] in
@[simp]
private lemma coe_cleAdjoint (T : E ≃L[ℝ] E) :
    (cleAdjoint T : E →L[ℝ] E) = (T : E →L[ℝ] E).adjoint := rfl

/-- Every origin-centered ellipsoid in a finite-dimensional real inner product space of dimension
`n ≥ 2` is a Gardner–Zhang intersection body. -/
theorem IsOriginEllipsoid.isIntersectionBody (hdim : 2 ≤ Module.finrank ℝ E)
    {ℰ : ConvexBody E} (hℰ : ℰ.IsOriginEllipsoid) :
    ℰ.IsIntersectionBody hdim hℰ.zero_mem_interior := by
  rw [ConvexBody.isIntersectionBody_iff_isPositiveDefinite hdim ℰ hℰ.zero_mem_interior]
  obtain ⟨T, hT⟩ := ConvexBody.isOriginEllipsoid_iff.mp hℰ
  let B₁ : ConvexBody E := closedBall (0 : E) 1 zero_le_one
  have hB₁_int : (0 : E) ∈ interior (B₁ : Set E) := zero_mem_interior_closedBall zero_lt_one
  have hB₁_pd : ((B₁.toStarBody hB₁_int).radialTemperedDistribution hdim).IsPositiveDefinite :=
    (ConvexBody.isIntersectionBody_iff_isPositiveDefinite hdim B₁ hB₁_int).mp
      (ConvexBody.isIntersectionBody_closedBall hdim zero_lt_one)
  let A : E ≃L[ℝ] E := (cleAdjoint T).symm
  have hA_symm_adj : ContinuousLinearMap.adjoint (A.symm : E →L[ℝ] E) = (T : E →L[ℝ] E) := by
    change ContinuousLinearMap.adjoint (cleAdjoint T : E →L[ℝ] E) = (T : E →L[ℝ] E)
    rw [coe_cleAdjoint, ContinuousLinearMap.adjoint_adjoint]
  have hdet_eq : |A.toLinearEquiv.toLinearMap.det|⁻¹ = |T.toLinearEquiv.toLinearMap.det| := by
    have hdet_adj : A.symm.toLinearEquiv.toLinearMap.det = T.toLinearEquiv.toLinearMap.det := by
      change (cleAdjoint T : E →L[ℝ] E).toLinearMap.det = _
      rw [coe_cleAdjoint]; exact (LinearMap.det_adjoint (T : E →ₗ[ℝ] E)).trans (star_trivial _)
    have hmul : A.toLinearEquiv.toLinearMap.det * A.symm.toLinearEquiv.toLinearMap.det = 1 := by
      rw [← LinearMap.det_comp, show A.toLinearEquiv.toLinearMap.comp
          A.symm.toLinearEquiv.toLinearMap = LinearMap.id from by ext x; simp, LinearMap.det_id]
    rw [← abs_inv, inv_eq_of_mul_eq_one_right (hdet_adj ▸ hmul)]
  have hrad_ext : ∀ x : E,
      Convex.sphereHomogeneousExt (-1)
        (fun v : sphere (0 : E) 1 ↦
          Convex.radialFun ((ℰ.toStarBody hℰ.zero_mem_interior : StarBody E) : Set E) v.1) x =
      Convex.sphereHomogeneousExt (-1)
        (fun v : sphere (0 : E) 1 ↦
          Convex.radialFun ((B₁.toStarBody hB₁_int : StarBody E) : Set E) v.1) (T.symm x) := by
    intro x; by_cases hx : x = 0
    · subst hx; simp
    · have hTx : T.symm x ≠ 0 := fun h0 ↦ hx (T.symm.map_eq_zero_iff.mp h0)
      have hsph : ∀ (S : StarBody E) {y : E} (hy : y ≠ 0),
          Convex.sphereHomogeneousExt (-1)
            (fun v : sphere (0 : E) 1 ↦ Convex.radialFun (S : Set E) v.1) y =
          Convex.radialFun (S : Set E) y := fun S {y} hy ↦ by
        rw [Convex.sphereHomogeneousExt_of_ne_zero _ _ hy, Real.rpow_neg_one]
        have hsmul := Convex.radialFun_smul_pos (S : Set E) (norm_pos_iff.mpr hy) (‖y‖⁻¹ • y)
        rw [smul_smul, mul_inv_cancel₀ (norm_pos_iff.mpr hy).ne', one_smul] at hsmul
        exact hsmul.symm
      rw [hsph (ℰ.toStarBody hℰ.zero_mem_interior) hx, hsph (B₁.toStarBody hB₁_int) hTx,
        coe_toStarBody, coe_toStarBody, hT, coe_map]
      exact PaperLib.Convex.radialFun_image_continuousLinearEquiv (B₁ : Set E) T x
  rw [TemperedDistribution.isPositiveDefinite_iff, TemperedDistribution.isPositive_iff]
  intro φ hφ
  let φ_c : 𝓢(E, ℂ) := φ.postcompCLM Complex.ofRealCLM
  let φA : 𝓢(E, ℝ) := SchwartzMap.compCLMOfContinuousLinearEquiv ℝ A φ
  let φA_c : 𝓢(E, ℂ) := φA.postcompCLM Complex.ofRealCLM
  have hFT_eq :
      (𝓕 ((ℰ.toStarBody hℰ.zero_mem_interior).radialTemperedDistribution hdim)) φ_c =
      (𝓕 ((B₁.toStarBody hB₁_int).radialTemperedDistribution hdim)) φA_c := by
    rw [TemperedDistribution.fourier_apply, TemperedDistribution.fourier_apply,
      StarBody.radialTemperedDistribution_apply, StarBody.radialTemperedDistribution_apply]
    simp_rw [hrad_ext]
    let radB₁ : E → ℝ := Convex.sphereHomogeneousExt (-1)
      (fun v : sphere (0 : E) 1 ↦
        Convex.radialFun ((B₁.toStarBody hB₁_int : StarBody E) : Set E) v.1)
    have hcov : ∫ x : E, (𝓕 φ_c) x * (radB₁ (T.symm x) : ℂ) =
        ((|T.toLinearEquiv.toLinearMap.det| : ℝ) : ℂ) *
          ∫ y : E, (𝓕 φ_c) (T y) * (radB₁ y : ℂ) := by
      let f : E → ℂ := fun x ↦ (𝓕 φ_c) x * (radB₁ (T.symm x) : ℂ)
      have hemb : MeasurableEmbedding (T : E → E) := T.toHomeomorph.measurableEmbedding
      have hmap := Measure.map_linearMap_addHaar_eq_smul_addHaar (volume : Measure E)
        T.toLinearEquiv.isUnit_det'.ne_zero
      have hInt : ∫ y : E, f (T y) = |(T.toLinearEquiv.toLinearMap.det)⁻¹| • ∫ x : E, f x := by
        rw [← hemb.integral_map f, show Measure.map (T : E → E) volume =
            ENNReal.ofReal |(T.toLinearEquiv.toLinearMap.det)⁻¹| • volume from by
            simpa [LinearEquiv.coe_coe] using hmap,
          integral_smul_measure, ENNReal.toReal_ofReal (abs_nonneg _)]
      rw [show (fun y : E ↦ f (T y)) = fun y ↦ (𝓕 φ_c) (T y) * (radB₁ y : ℂ) by
        ext y; simp [f]] at hInt
      rw [hInt, Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul, abs_inv,
        mul_inv_cancel₀ (abs_ne_zero.mpr T.toLinearEquiv.isUnit_det'.ne_zero),
        Complex.ofReal_one, one_mul]
    rw [hcov, ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
    have hF_A : (𝓕 φA_c) y = ((|T.toLinearEquiv.toLinearMap.det| : ℝ) : ℂ) * (𝓕 φ_c) (T y) := by
      rw [SchwartzMap.fourier_coe, show (φA_c : E → ℂ) = (φ_c : E → ℂ) ∘ A from by ext z; rfl,
        A.fourier_comp (φ_c : E → ℂ) y, hdet_eq, hA_symm_adj, Complex.real_smul,
        SchwartzMap.fourier_coe]; rfl
    dsimp only; rw [hF_A]; ring
  rw [hFT_eq]
  exact (TemperedDistribution.isPositive_iff.mp
    ((TemperedDistribution.isPositiveDefinite_iff.mp hB₁_pd))) φA fun x ↦ hφ (A x)

end Ellipsoid

/-! ### Section 3: Dimension at Most Four -/

section DimLeFour

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma sphereHomogeneousExt_neg_one_eq_inv_gauge {K : ConvexBody E}
    (h0 : (0 : E) ∈ interior (K : Set E)) {x : E} (hx : x ≠ 0) :
    Convex.sphereHomogeneousExt (-1)
      (fun v : sphere (0 : E) 1 ↦
        Convex.radialFun ((K.toStarBody h0 : StarBody E) : Set E) v.1) x =
      (gauge (K : Set E) x)⁻¹ := by
  rw [Convex.sphereHomogeneousExt_of_ne_zero _ _ hx, Real.rpow_neg_one]; dsimp only
  have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  rw [coe_toStarBody, ← Convex.radialFun_smul_pos (K : Set E) hx_pos (‖x‖⁻¹ • x),
    smul_smul, mul_inv_cancel₀ hx_pos.ne', one_smul, K.radialFun_eq_inv_gauge h0 hx]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma inv_smul_mem_iff_gauge_le {K : ConvexBody E}
    (h0 : (0 : E) ∈ interior (K : Set E)) {x : E} {t : ℝ} (ht : 0 < t) :
    t⁻¹ • x ∈ (K : Set E) ↔ gauge (K : Set E) x ≤ t := by
  rw [K.gauge_le_iff_mem_smul h0 ht, mem_smul_set_iff_inv_smul_mem₀ ht.ne']

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma eqOn_rpow_neg_two_indicator {K : ConvexBody E}
    (h0 : (0 : E) ∈ interior (K : Set E)) (x : E) :
    EqOn (fun t : ℝ ↦ t ^ (-2 : ℝ) * (K : Set E).indicator (fun _ ↦ (1 : ℝ)) (t⁻¹ • x))
      ((Ici (gauge (K : Set E) x)).indicator (fun t : ℝ ↦ t ^ (-2 : ℝ))) (Ioi (0 : ℝ)) := by
  intro t ht; dsimp only; by_cases hm : t⁻¹ • x ∈ (K : Set E)
  · rw [indicator_of_mem hm, indicator_of_mem ((inv_smul_mem_iff_gauge_le h0 ht.out).mp hm),
      mul_one]
  · rw [indicator_of_notMem hm,
      indicator_of_notMem (fun h ↦ hm ((inv_smul_mem_iff_gauge_le h0 ht.out).mpr h)), mul_zero]

private lemma integrableOn_indicator_Ici_rpow_neg_two {g : ℝ} (hg : 0 < g) :
    IntegrableOn ((Ici g).indicator (fun t : ℝ ↦ t ^ (-2 : ℝ))) (Ioi (0 : ℝ)) :=
  ((integrableOn_Ioi_rpow_of_lt (by norm_num) hg).congr_set_ae
    Ioi_ae_eq_Ici.symm).integrable_indicator measurableSet_Ici |>.integrableOn

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma integral_Ioi_rpow_neg_two_indicator_eq {K : ConvexBody E}
    (h0 : (0 : E) ∈ interior (K : Set E)) {x : E} (hx : x ≠ 0) :
    ∫ t in Ioi (0 : ℝ), t ^ (-2 : ℝ) * (K : Set E).indicator (fun _ ↦ (1 : ℝ)) (t⁻¹ • x) =
      (gauge (K : Set E) x)⁻¹ := by
  have hg_pos : 0 < gauge (K : Set E) x := (K.gauge_pos_iff h0).mpr hx
  rw [setIntegral_congr_fun measurableSet_Ioi (eqOn_rpow_neg_two_indicator h0 x),
    setIntegral_indicator measurableSet_Ici,
    show Ioi (0 : ℝ) ∩ Ici (gauge (K : Set E) x) = Ici (gauge (K : Set E) x) from
      inter_eq_right.mpr fun t ht ↦ hg_pos.trans_le ht,
    Measure.restrict_congr_set Ioi_ae_eq_Ici.symm, integral_Ioi_rpow_of_lt (by norm_num) hg_pos]
  norm_num; rw [Real.rpow_neg_one]

private lemma measurable_dampedRadial_t (K : ConvexBody E) (ε : ℝ) (x : E) :
    Measurable (fun t : ℝ ↦ Real.exp (-(ε * t)) * t ^ (-2 : ℝ) *
      (K : Set E).indicator (fun _ ↦ (1 : ℝ)) (t⁻¹ • x)) :=
  ((Real.continuous_exp.measurable.comp (measurable_const.mul measurable_id).neg).mul
    (measurable_id.pow_const (-2 : ℝ))).mul
    ((measurable_const.indicator K.isCompact.measurableSet).comp
      (measurable_inv.smul measurable_const))

private lemma dampedRadial_bounds {K : ConvexBody E} (h0 : (0 : E) ∈ interior (K : Set E))
    {x : E} (hx : x ≠ 0) {ε : ℝ} (hε : 0 < ε) :
    0 ≤ ∫ t in Ioi (0 : ℝ),
        Real.exp (-(ε * t)) * t ^ (-2 : ℝ) * (K : Set E).indicator (fun _ ↦ (1 : ℝ)) (t⁻¹ • x) ∧
      ∫ t in Ioi (0 : ℝ),
        Real.exp (-(ε * t)) * t ^ (-2 : ℝ) * (K : Set E).indicator (fun _ ↦ (1 : ℝ)) (t⁻¹ • x) ≤
          (gauge (K : Set E) x)⁻¹ := by
  have hbound := integrableOn_indicator_Ici_rpow_neg_two ((K.gauge_pos_iff h0).mpr hx)
  have hnonneg : ∀ t ∈ Ioi (0 : ℝ), 0 ≤
      Real.exp (-(ε * t)) * t ^ (-2 : ℝ) * (K : Set E).indicator (fun _ ↦ (1 : ℝ)) (t⁻¹ • x) :=
    fun t ht ↦ mul_nonneg (mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg ht.out.le _))
      (indicator_nonneg (fun _ _ ↦ zero_le_one) _)
  have hint : IntegrableOn (fun t : ℝ ↦
      Real.exp (-(ε * t)) * t ^ (-2 : ℝ) * (K : Set E).indicator (fun _ ↦ (1 : ℝ)) (t⁻¹ • x))
      (Ioi (0 : ℝ)) :=
    hbound.mono' (measurable_dampedRadial_t K ε x).aestronglyMeasurable.restrict
      (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦ by
        rw [Real.norm_of_nonneg (hnonneg t ht), ← eqOn_rpow_neg_two_indicator h0 x ht]; dsimp only
        exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (Real.rpow_nonneg ht.out.le _)
          (Real.exp_le_one_iff.mpr (by nlinarith [ht.out])))
          (indicator_nonneg (fun _ _ ↦ zero_le_one) _))
  refine ⟨setIntegral_nonneg measurableSet_Ioi hnonneg, ?_⟩
  rw [← integral_Ioi_rpow_neg_two_indicator_eq h0 hx]
  refine setIntegral_mono_on hint
    (hbound.congr_fun (fun s hs ↦ (eqOn_rpow_neg_two_indicator h0 x hs).symm) measurableSet_Ioi)
    measurableSet_Ioi fun t ht ↦ ?_
  simpa only [one_mul] using mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (Real.exp_le_one_iff.mpr (by nlinarith [ht.out])) (Real.rpow_nonneg ht.out.le _))
    (indicator_nonneg (fun _ _ ↦ zero_le_one) _)

private lemma tendsto_dampedRadial_nhdsWithin {K : ConvexBody E}
    (h0 : (0 : E) ∈ interior (K : Set E)) {x : E} (hx : x ≠ 0) :
    Tendsto (fun ε : ℝ ↦ ∫ t in Ioi (0 : ℝ),
        Real.exp (-(ε * t)) * t ^ (-2 : ℝ) * (K : Set E).indicator (fun _ ↦ (1 : ℝ)) (t⁻¹ • x))
      (𝓝[>] 0) (𝓝 ((gauge (K : Set E) x)⁻¹)) := by
  rw [← integral_Ioi_rpow_neg_two_indicator_eq h0 hx]
  refine tendsto_integral_filter_of_dominated_convergence
    ((Ici (gauge (K : Set E) x)).indicator (fun t : ℝ ↦ t ^ (-2 : ℝ)))
    (Eventually.of_forall fun ε ↦ (measurable_dampedRadial_t K ε x).aestronglyMeasurable.restrict)
    ?_ (integrableOn_indicator_Ici_rpow_neg_two ((K.gauge_pos_iff h0).mpr hx)) ?_
  · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
    rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (Real.exp_pos _).le
      (Real.rpow_nonneg ht.le _)) (indicator_nonneg (fun _ _ ↦ zero_le_one) _)),
      ← eqOn_rpow_neg_two_indicator h0 x (mem_Ioi.mpr ht)]; dsimp only
    exact mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_left (Real.rpow_nonneg ht.le _) (Real.exp_le_one_iff.mpr (by nlinarith)))
      (indicator_nonneg (fun _ _ ↦ zero_le_one) _)
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _
    have hlim : Tendsto (fun ε : ℝ ↦ Real.exp (-(ε * t))) (𝓝[>] 0) (𝓝 (Real.exp 0)) := by
      simpa [Function.comp_def] using (Real.continuous_exp.continuousAt.comp
        (continuousAt_id.mul continuousAt_const).neg :
        ContinuousAt (fun ε : ℝ ↦ Real.exp (-(ε * t))) 0).tendsto.mono_left nhdsWithin_le_nhds
    simpa using (hlim.mul_const (t ^ (-2 : ℝ))).mul_const
      ((K : Set E).indicator (fun _ ↦ (1 : ℝ)) (t⁻¹ • x))

private lemma ae_prod_fst_pos {α : Type*} [MeasurableSpace α] (ν : Measure α) [SFinite ν] :
    ∀ᵐ p : ℝ × α ∂(volume.restrict (Ioi (0 : ℝ))).prod ν, 0 < p.1 :=
  (Measure.ae_prod_iff_ae_ae (p := fun p : ℝ × α ↦ 0 < p.1)
    (measurableSet_lt measurable_const measurable_fst)).mpr
    ((ae_restrict_mem measurableSet_Ioi).mono fun _ ht ↦ ae_of_all _ fun _ ↦ ht.out)

private lemma integrable_dampedRadialKernel (hdim : 3 ≤ Module.finrank ℝ E)
    (K : ConvexBody E) {ε : ℝ} (hε : 0 < ε) (ψ : 𝓢(E, ℂ)) :
    Integrable (Function.uncurry fun (x : E) (t : ℝ) ↦
        ψ x * ((Real.exp (-(ε * t)) * t ^ (-2 : ℝ) *
          (K : Set E).indicator (fun _ ↦ (1 : ℝ)) (t⁻¹ • x) : ℝ) : ℂ))
      (volume.prod (volume.restrict (Ioi (0 : ℝ)))) := by
  let G : E → ℝ → ℂ := fun x t ↦ ψ x * ((Real.exp (-(ε * t)) * t ^ (-2 : ℝ) *
    (K : Set E).indicator (fun _ ↦ (1 : ℝ)) (t⁻¹ • x) : ℝ) : ℂ)
  have hmeas : Measurable (Function.uncurry G) :=
    (ψ.continuous.measurable.comp measurable_fst).mul (Complex.continuous_ofReal.measurable.comp
      (((Real.continuous_exp.measurable.comp (measurable_const.mul measurable_snd).neg).mul
        (measurable_snd.pow_const (-2 : ℝ))).mul
        ((measurable_const.indicator K.isCompact.measurableSet).comp
          ((measurable_inv.comp measurable_snd).smul measurable_fst))))
  refine ⟨hmeas.aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral, lintegral_prod_symm _ hmeas.eNorm.aemeasurable]
  let M : ℝ := ψ.seminorm ℂ 0 0
  have hM : ∀ x : E, ‖ψ x‖ ≤ M := fun x ↦ by simpa [M] using ψ.norm_le_seminorm ℂ x
  have hM0 : 0 ≤ M := (norm_nonneg (ψ 0)).trans (hM 0)
  let n : ℕ := Module.finrank ℝ E
  have hinner : ∀ t ∈ Ioi (0 : ℝ), (∫⁻ x : E, ‖G x t‖ₑ) ≤
      ENNReal.ofReal M * volume (K : Set E) *
        ENNReal.ofReal (t ^ (n - 2) * Real.exp (-(ε * t))) := fun t ht ↦ by
    have ht0 : 0 < t := ht.out
    have hle_x : ∀ x : E, ‖G x t‖ₑ ≤ ENNReal.ofReal (M * Real.exp (-(ε * t)) * t ^ (-2 : ℝ)) *
        (K : Set E).indicator (fun _ ↦ (1 : ENNReal)) (t⁻¹ • x) := fun x ↦ by
      dsimp only [G]
      rw [← ofReal_norm, norm_mul, Complex.norm_real, Real.norm_of_nonneg
        (mul_nonneg (mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg ht0.le _))
          (indicator_nonneg (fun _ _ ↦ zero_le_one) _))]
      by_cases hm : t⁻¹ • x ∈ (K : Set E)
      · rw [indicator_of_mem hm, indicator_of_mem hm, mul_one, mul_one]
        exact ENNReal.ofReal_le_ofReal (by
          rw [mul_assoc]; exact mul_le_mul_of_nonneg_right (hM x)
            (mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg ht0.le _)))
      · rw [indicator_of_notMem hm, indicator_of_notMem hm, mul_zero, mul_zero,
          ENNReal.ofReal_zero, mul_zero]
    have hlint : ∫⁻ x : E, (K : Set E).indicator (fun _ ↦ (1 : ENNReal)) (t⁻¹ • x) =
        ENNReal.ofReal (t ^ n) * volume (K : Set E) := by
      have hcomp := Measure.lintegral_comp_smul (μ := (volume : Measure E))
        (fun x : E ↦ (K : Set E).indicator (fun _ ↦ (1 : ENNReal)) (t⁻¹ • x)) ht0.ne'
      rw [show (fun y : E ↦ (K : Set E).indicator (fun _ ↦ (1 : ENNReal)) (t⁻¹ • (t • y))) =
          (K : Set E).indicator (fun _ ↦ (1 : ENNReal)) from funext fun y ↦ by
          rw [inv_smul_smul₀ ht0.ne'], lintegral_indicator K.isCompact.measurableSet,
          setLIntegral_const, one_mul, abs_of_pos (inv_pos.mpr (pow_pos ht0 n))] at hcomp
      have hm := congrArg (ENNReal.ofReal (t ^ n) * ·) hcomp
      rwa [← mul_assoc, ← ENNReal.ofReal_mul (pow_nonneg ht0.le n),
        mul_inv_cancel₀ (pow_pos ht0 n).ne', ENNReal.ofReal_one, one_mul, eq_comm] at hm
    have hmeas_ind : Measurable (fun x : E ↦
        (K : Set E).indicator (fun _ ↦ (1 : ENNReal)) (t⁻¹ • x)) :=
      (measurable_const.indicator K.isCompact.measurableSet).comp
        (measurable_const.smul measurable_id)
    have hrpow : t ^ (-2 : ℝ) * t ^ n = t ^ (n - 2) := by
      rw [← Real.rpow_natCast t n, ← Real.rpow_natCast t (n - 2), ← Real.rpow_add ht0]
      congr 1; rw [Nat.cast_sub (by omega : 2 ≤ n), Nat.cast_two]; ring
    refine (lintegral_mono hle_x).trans_eq ?_
    rw [lintegral_const_mul _ hmeas_ind, hlint, ← mul_assoc,
      mul_comm (ENNReal.ofReal (M * _ * _)) (ENNReal.ofReal (t ^ n)),
      ← ENNReal.ofReal_mul (pow_nonneg ht0.le n),
      show t ^ n * (M * Real.exp (-(ε * t)) * t ^ (-2 : ℝ)) =
        M * (t ^ (n - 2) * Real.exp (-(ε * t))) by rw [← hrpow]; ring,
      ENNReal.ofReal_mul hM0]; ring
  have hmeas_t : Measurable (fun t : ℝ ↦ ENNReal.ofReal (t ^ (n - 2) * Real.exp (-(ε * t)))) :=
    ((measurable_id.pow_const _).mul
      (Real.continuous_exp.measurable.comp (measurable_const.mul measurable_id).neg)).ennreal_ofReal
  refine (setLIntegral_mono' measurableSet_Ioi hinner).trans_lt ?_
  rw [lintegral_const_mul _ hmeas_t]
  refine ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top K.isCompact.measure_lt_top)
    (lt_of_eq_of_lt (setLIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_)
      (TauCeti.integrableOn_pow_mul_exp_neg_mul_Ioi (n - 2) hε).hasFiniteIntegral)
  rw [← ofReal_norm, Real.norm_of_nonneg (mul_nonneg (pow_nonneg ht.out.le _) (Real.exp_pos _).le)]

private lemma dampedIntegral_eq_integral_fourier_slice (hdim : 3 ≤ Module.finrank ℝ E)
    (K : ConvexBody E) {ε : ℝ} (hε : 0 < ε) (φ : 𝓢(E, ℝ)) :
    let ψ : 𝓢(E, ℂ) := 𝓕 (φ.postcompCLM Complex.ofRealCLM)
    Integrable (fun ξ : E ↦ (φ ξ : ℂ) * ∫ t in Ioi (0 : ℝ),
        ((Real.exp (-(ε * t)) * t ^ (Module.finrank ℝ E - 2 : ℕ) : ℝ) : ℂ) *
          ∫ y in (K : Set E),
            Complex.exp (((-2 * Real.pi * t * ⟪ξ, y⟫_ℝ : ℝ) : ℂ) * Complex.I)) ∧
      ∫ x : E, ψ x * ((∫ t in Ioi (0 : ℝ),
          Real.exp (-(ε * t)) * t ^ (-2 : ℝ) *
            (K : Set E).indicator (fun _ ↦ (1 : ℝ)) (t⁻¹ • x) : ℝ) : ℂ) =
        ∫ ξ : E, (φ ξ : ℂ) * ∫ t in Ioi (0 : ℝ),
          ((Real.exp (-(ε * t)) * t ^ (Module.finrank ℝ E - 2 : ℕ) : ℝ) : ℂ) *
            ∫ y in (K : Set E),
              Complex.exp (((-2 * Real.pi * t * ⟪ξ, y⟫_ℝ : ℝ) : ℂ) * Complex.I) := by
  intro ψ; let n : ℕ := Module.finrank ℝ E
  let G : E → ℝ → ℂ := fun x t ↦ ψ x * ((Real.exp (-(ε * t)) * t ^ (-2 : ℝ) *
    (K : Set E).indicator (fun _ ↦ (1 : ℝ)) (t⁻¹ • x) : ℝ) : ℂ)
  have hstep1 : ∫ x : E, ψ x * ((∫ t in Ioi (0 : ℝ), Real.exp (-(ε * t)) * t ^ (-2 : ℝ) *
        (K : Set E).indicator (fun _ ↦ (1 : ℝ)) (t⁻¹ • x) : ℝ) : ℂ) =
      ∫ t in Ioi (0 : ℝ), ∫ x : E, G x t := by
    simp_rw [← integral_complex_ofReal, ← integral_const_mul]
    exact integral_integral_swap (integrable_dampedRadialKernel hdim K hε ψ)
  let J : ℝ → E → ℂ := fun t ξ ↦ ∫ y in (K : Set E),
    Complex.exp (((-2 * Real.pi * t * ⟪ξ, y⟫_ℝ : ℝ) : ℂ) * Complex.I)
  have hJ_cont : Continuous (Function.uncurry J) :=
    continuous_of_dominated (μ := volume.restrict (K : Set E)) (bound := fun _ ↦ (1 : ℝ))
      (fun p ↦ (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
        (continuous_const.mul (continuous_const.inner continuous_id'))).mul
        continuous_const)).aestronglyMeasurable)
      (fun p ↦ ae_of_all _ fun y ↦ by rw [Complex.norm_exp_ofReal_mul_I])
      (integrableOn_const K.isCompact.measure_lt_top.ne)
      (ae_of_all _ fun y ↦ Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
        ((continuous_const.mul continuous_fst).mul (continuous_snd.inner continuous_const))).mul
        continuous_const))
  have hJ_bound : ∀ t ξ, ‖J t ξ‖ ≤ volume.real (K : Set E) := fun t ξ ↦
    (norm_integral_le_integral_norm _).trans (by
      simp_rw [Complex.norm_exp_ofReal_mul_I]; rw [setIntegral_const, smul_eq_mul, mul_one])
  have hstep2 : ∀ t ∈ Ioi (0 : ℝ),
      (∫ x : E, G x t) = ∫ ξ : E,
        ((Real.exp (-(ε * t)) * t ^ (n - 2) : ℝ) : ℂ) * ((φ ξ : ℂ) * J t ξ) := fun t ht ↦ by
    have ht0 : 0 < t := ht.out
    have hcov := Measure.integral_comp_smul (μ := (volume : Measure E)) (fun x : E ↦ G x t) t
    rw [abs_of_pos (inv_pos.mpr (pow_pos ht0 n))] at hcov
    have hsc : ∫ x : E, G x t = (t ^ n : ℝ) • ∫ y : E, G (t • y) t := by
      have hm := congrArg ((t ^ n : ℝ) • ·) hcov
      rwa [smul_smul, mul_inv_cancel₀ (pow_pos ht0 n).ne', one_smul, eq_comm] at hm
    have hG_smul : (fun y : E ↦ G (t • y) t) = fun y : E ↦
        ((Real.exp (-(ε * t)) * t ^ (-2 : ℝ) : ℝ) : ℂ) *
          (K : Set E).indicator (fun y ↦ ψ (t • y)) y := funext fun y ↦ by
      dsimp only [G]; rw [inv_smul_smul₀ ht0.ne']
      by_cases hy : y ∈ (K : Set E)
      · rw [indicator_of_mem hy, indicator_of_mem hy, mul_one]; push_cast; ring
      · rw [indicator_of_notMem hy, indicator_of_notMem hy, mul_zero, Complex.ofReal_zero,
          mul_zero, mul_zero]
    rw [hsc, hG_smul, integral_const_mul, integral_indicator K.isCompact.measurableSet,
      Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul,
      show t ^ n * (Real.exp (-(ε * t)) * t ^ (-2 : ℝ)) = Real.exp (-(ε * t)) * t ^ (n - 2) from
        by rw [← Real.rpow_natCast t n, ← Real.rpow_natCast t (n - 2), mul_left_comm,
          ← Real.rpow_add ht0]; congr 2; rw [Nat.cast_sub (by omega : 2 ≤ n), Nat.cast_two]; ring]
    have hKψ : ∫ y in (K : Set E), ψ (t • y) = ∫ ξ : E, (φ ξ : ℂ) * J t ξ := by
      simp_rw [show ∀ y : E, ψ (t • y) = ∫ ξ : E,
          (φ ξ : ℂ) * Complex.exp (((-2 * Real.pi * t * ⟪ξ, y⟫_ℝ : ℝ) : ℂ) * Complex.I) from
        fun y ↦ by
          dsimp only [ψ]; rw [SchwartzMap.fourier_coe, Real.fourier_eq']
          refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
          change Complex.exp (((-2 * Real.pi * ⟪ξ, t • y⟫_ℝ : ℝ) : ℂ) * Complex.I) * (φ ξ : ℂ) = _
          rw [inner_smul_right, ← mul_assoc, mul_comm]]
      let H : E → E → ℂ := fun y ξ ↦
        (φ ξ : ℂ) * Complex.exp (((-2 * Real.pi * t * ⟪ξ, y⟫_ℝ : ℝ) : ℂ) * Complex.I)
      have hH_int : Integrable (Function.uncurry H) ((volume.restrict (K : Set E)).prod volume) :=
        ((integrableOn_const (C := (1 : ℝ)) K.isCompact.measure_lt_top.ne).mul_prod
          φ.integrable.norm).mono'
          ((Complex.continuous_ofReal.comp (φ.continuous.comp continuous_snd)).mul
            (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
              (continuous_const.mul (continuous_snd.inner continuous_fst))).mul
              continuous_const))).aestronglyMeasurable (ae_of_all _ fun ⟨y, ξ⟩ ↦ by
            dsimp only [Function.uncurry, H]
            rw [norm_mul, Complex.norm_real, Complex.norm_exp_ofReal_mul_I, mul_one, one_mul])
      rw [integral_integral_swap hH_int]
      exact integral_congr_ae (ae_of_all _ fun ξ ↦ by dsimp only [H, J]; rw [integral_const_mul])
    rw [hKψ, integral_const_mul]
  let Kker : ℝ → E → ℂ := fun t ξ ↦
    ((Real.exp (-(ε * t)) * t ^ (n - 2) : ℝ) : ℂ) * ((φ ξ : ℂ) * J t ξ)
  have hKker_int : Integrable (Function.uncurry Kker)
      ((volume.restrict (Ioi (0 : ℝ))).prod volume) := by
    refine ((TauCeti.integrableOn_pow_mul_exp_neg_mul_Ioi (n - 2) hε).mul_prod
        (φ.integrable.norm.mul_const (volume.real (K : Set E)))).mono'
      (((Complex.continuous_ofReal.measurable.comp
        ((Real.continuous_exp.measurable.comp (measurable_const.mul measurable_fst).neg).mul
          (measurable_fst.pow_const _))).mul
        ((Complex.continuous_ofReal.comp (φ.continuous.comp continuous_snd)).measurable.mul
          hJ_cont.measurable)).aestronglyMeasurable) ?_
    filter_upwards [ae_prod_fst_pos (volume : Measure E)] with ⟨t, ξ⟩ ht
    dsimp only [Function.uncurry, Kker]
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (pow_nonneg ht.le _)),
      Real.norm_eq_abs, mul_comm (Real.exp (-(ε * t))) (t ^ (n - 2))]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (hJ_bound t ξ) (abs_nonneg (φ ξ)))
      (mul_nonneg (pow_nonneg ht.le _) (Real.exp_pos _).le)
  have houter_int : Integrable (fun ξ : E ↦ (φ ξ : ℂ) * ∫ t in Ioi (0 : ℝ),
      ((Real.exp (-(ε * t)) * t ^ (n - 2) : ℝ) : ℂ) * J t ξ) := by
    refine hKker_int.integral_prod_right.congr (ae_of_all _ fun ξ ↦ ?_)
    dsimp only; rw [← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by
      dsimp only [Function.uncurry, Kker]; ring
  refine ⟨houter_int, ?_⟩
  rw [hstep1, setIntegral_congr_fun measurableSet_Ioi hstep2, integral_integral_swap hKker_int]
  refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
  dsimp only; rw [← integral_const_mul]
  exact setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by
    dsimp only [Function.uncurry, Kker]; ring

private lemma hyperplaneSection_volume_real_even (K : ConvexBody E) (hK : K.IsOriginSymmetric)
    (u : E) (s : ℝ) :
    volume.real {y : (ℝ ∙ u)ᗮ | (y : E) + (-s) • u ∈ (K : Set E)} =
      volume.real {y : (ℝ ∙ u)ᗮ | (y : E) + s • u ∈ (K : Set E)} := by
  rw [Measure.real, Measure.real]; congr 1
  have hsym := ConvexBody.isOriginSymmetric_iff.mp hK
  have heq : {y : (ℝ ∙ u)ᗮ | (y : E) + (-s) • u ∈ (K : Set E)} =
      (Neg.neg : (ℝ ∙ u)ᗮ → (ℝ ∙ u)ᗮ) ⁻¹' {y : (ℝ ∙ u)ᗮ | (y : E) + s • u ∈ (K : Set E)} := by
    ext y; simp only [mem_preimage, mem_ofPred_eq, Submodule.coe_neg, neg_smul]
    rw [show (y : E) + -(s • u) = -(-(y : E) + s • u) by abel]
    exact ⟨fun h ↦ by simpa using hsym _ h, fun h ↦ hsym _ h⟩
  have hs_meas : MeasurableSet {y : (ℝ ∙ u)ᗮ | (y : E) + s • u ∈ (K : Set E)} :=
    K.isCompact.measurableSet.preimage (continuous_subtype_val.add continuous_const).measurable
  rw [heq, ← Measure.map_apply measurable_neg hs_meas, Measure.map_neg_eq_self]

private lemma hyperplaneSection_volume_real_properties (hdim : 3 ≤ Module.finrank ℝ E)
    (K : ConvexBody E) (hK : K.IsOriginSymmetric) (h0 : (0 : E) ∈ interior (K : Set E))
    {R : ℝ} (hR_pos : 0 < R) (hKR : (K : Set E) ⊆ Metric.closedBall (0 : E) R)
    {u : E} (hu : ‖u‖ = 1) :
    let A : ℝ → ℝ := fun s ↦ volume.real {y : (ℝ ∙ u)ᗮ | (y : E) + s • u ∈ (K : Set E)}
    Measurable A ∧ (∀ s, 0 ≤ A s) ∧ (∀ s, A (-s) = A s) ∧
      (∀ s, R < |s| → A s = 0) ∧ (∀ s, A s ≤ A 0) ∧ AntitoneOn A (Ici (0 : ℝ)) := by
  intro A
  have hmeas : Measurable A :=
    (TauCeti.measurable_volume_hyperplaneSection u hu K.isCompact.measurableSet).ennreal_toReal
  have hnonneg : ∀ s, 0 ≤ A s := fun _ ↦ ENNReal.toReal_nonneg
  have heven : ∀ s, A (-s) = A s := hyperplaneSection_volume_real_even K hK u
  have hsupp : ∀ s, R < |s| → A s = 0 := fun s hs ↦ by
    have hempty : {y : (ℝ ∙ u)ᗮ | (y : E) + s • u ∈ (K : Set E)} = ∅ := by
      ext y; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]; intro hyK
      have habs : |s| ≤ R := by
        rw [← sq_le_sq₀ (abs_nonneg _) hR_pos.le, sq_abs]
        linarith [TauCeti.norm_add_smul_sq u hu y s,
          pow_le_pow_left₀ (norm_nonneg _) (mem_closedBall_zero_iff.mp (hKR hyK)) 2, sq_nonneg ‖y‖]
      linarith
    dsimp only [A]; rw [hempty, measureReal_empty]
  have hp_pos : (0 : ℝ) < ((Module.finrank ℝ E - 1 : ℕ) : ℝ)⁻¹ :=
    inv_pos.mpr (by exact_mod_cast (by omega : 0 < Module.finrank ℝ E - 1))
  have hconc : ConcaveOn ℝ ((fun x : E ↦ ⟪u, x⟫_ℝ) '' (K : Set E))
      (fun t : ℝ ↦ A t ^ ((Module.finrank ℝ E - 1 : ℕ) : ℝ)⁻¹) :=
    K.convex.concaveOn_volume_real_hyperplaneSection_rpow hu
      (fun t ↦ (K.isBounded.volume_hyperplaneSection_lt_top u t).ne)
  let I : Set ℝ := (fun x : E ↦ ⟪u, x⟫_ℝ) '' (K : Set E)
  have h0I : (0 : ℝ) ∈ I := ⟨0, interior_subset h0, inner_zero_right u⟩
  have hnotI : ∀ t : ℝ, t ∉ I → A t = 0 := fun t ht ↦ by
    have hempty : {y : (ℝ ∙ u)ᗮ | (y : E) + t • u ∈ (K : Set E)} = ∅ := by
      ext y; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
      intro hyK; exact ht ⟨(y : E) + t • u, hyK, TauCeti.inner_add_smul u hu y t⟩
    dsimp only [A]; rw [hempty, measureReal_empty]
  have hle0 : ∀ s : ℝ, A s ≤ A 0 := fun s ↦ by
    by_cases hsI : s ∈ I
    · obtain ⟨x, hxK, rfl⟩ := hsI
      have hmid := hconc.2 ⟨x, hxK, rfl⟩ ⟨-x, (ConvexBody.isOriginSymmetric_iff.mp hK) x hxK,
        inner_neg_right u x⟩ (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num)
      simp only [smul_eq_mul] at hmid
      rw [show (1 / 2 : ℝ) * ⟪u, x⟫_ℝ + (1 / 2 : ℝ) * -⟪u, x⟫_ℝ = 0 by ring, heven] at hmid
      exact (Real.rpow_le_rpow_iff (hnonneg _) (hnonneg 0) hp_pos).mp (by linarith)
    · rw [hnotI s hsI]; exact hnonneg 0
  have hanti : AntitoneOn A (Ici (0 : ℝ)) := by
    intro s₁ hs₁ s₂ hs₂ hsle
    by_cases hs₂I : s₂ ∈ I
    · rcases (hs₁.out).eq_or_lt with rfl | hs₁_pos
      · exact hle0 s₂
      · have hs₂_pos : 0 < s₂ := hs₁_pos.trans_le hsle
        let a : ℝ := s₁ / s₂
        have ha1 : a ≤ 1 := (div_le_one hs₂_pos).mpr hsle
        have hcomb := hconc.2 h0I hs₂I (sub_nonneg.mpr ha1) (div_nonneg hs₁_pos.le hs₂_pos.le)
          (by ring)
        simp only [smul_eq_mul] at hcomb
        rw [show (1 - a) * 0 + a * s₂ = s₁ by dsimp only [a]; field_simp [hs₂_pos.ne']; ring]
          at hcomb
        have hstep := add_le_add_right (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (hnonneg s₂) (hle0 s₂) hp_pos.le) (sub_nonneg.mpr ha1))
          (a * (A s₂ ^ ((Module.finrank ℝ E - 1 : ℕ) : ℝ)⁻¹))
        have hrpow : A s₂ ^ ((Module.finrank ℝ E - 1 : ℕ) : ℝ)⁻¹ ≤
            A s₁ ^ ((Module.finrank ℝ E - 1 : ℕ) : ℝ)⁻¹ := by
          have hid : A s₂ ^ ((Module.finrank ℝ E - 1 : ℕ) : ℝ)⁻¹ =
              (1 - a) * (A s₂ ^ ((Module.finrank ℝ E - 1 : ℕ) : ℝ)⁻¹) +
                a * (A s₂ ^ ((Module.finrank ℝ E - 1 : ℕ) : ℝ)⁻¹) := by ring
          linarith
        exact (Real.rpow_le_rpow_iff (hnonneg s₂) (hnonneg s₁) hp_pos).mp hrpow
    · rw [hnotI s₂ hs₂I]; exact hnonneg s₁
  exact ⟨hmeas, hnonneg, heven, hsupp, hle0, hanti⟩

private lemma integral_cos_mul_antitone_even_eq_layercake {A : ℝ → ℝ} {R : ℝ} (hR : 0 < R)
    (hA_meas : Measurable A) (hA_nonneg : ∀ s, 0 ≤ A s) (hA_even : ∀ s, A (-s) = A s)
    (hA_anti : AntitoneOn A (Ici (0 : ℝ))) (hA_supp : ∀ s, R < |s| → A s = 0)
    (hA_le0 : ∀ s, A s ≤ A 0) :
    let B : ℝ := A 0 + 1
    let b : ℝ → ℝ := fun lam ↦ if lam ≤ 0 then R else sSup {s : ℝ | 0 ≤ s ∧ lam ≤ A s}
    Measurable b ∧ (∀ lam ∈ Ioc (0 : ℝ) B, 0 ≤ b lam ∧ b lam ≤ R) ∧
      ∀ α : ℝ, 0 < α →
        ∫ s : ℝ, Real.cos (α * s) * A s =
          ∫ lam in Ioc (0 : ℝ) B, 2 * Real.sin (α * b lam) / α := by
  intro B b
  have hbdd_mem : ∀ {lam : ℝ}, 0 < lam → ∀ s ∈ {s : ℝ | 0 ≤ s ∧ lam ≤ A s}, s ≤ R :=
    fun {lam} hlam s hs ↦ by
      by_contra hsR
      have h0 := hA_supp s (by rw [abs_of_nonneg hs.1]; exact not_le.mp hsR); linarith [hs.2]
  have hbdd : ∀ {lam : ℝ}, 0 < lam → BddAbove {s : ℝ | 0 ≤ s ∧ lam ≤ A s} :=
    fun hlam ↦ ⟨R, hbdd_mem hlam⟩
  have hb_anti : Antitone b := by
    intro lam₁ lam₂ hlam; dsimp only [b]; by_cases h2 : lam₂ ≤ 0
    · rw [ite_eq_left (hlam.trans h2), ite_eq_left h2]
    · have h2_pos : 0 < lam₂ := not_le.mp h2
      by_cases h1 : lam₁ ≤ 0
      · rw [ite_eq_left h1, ite_eq_right h2]
        by_cases hne : ({s : ℝ | 0 ≤ s ∧ lam₂ ≤ A s}).Nonempty
        · exact csSup_le hne (hbdd_mem h2_pos)
        · rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty]; exact hR.le
      · have h1_pos : 0 < lam₁ := not_le.mp h1
        rw [ite_eq_right h1, ite_eq_right h2]
        by_cases hne₂ : ({s : ℝ | 0 ≤ s ∧ lam₂ ≤ A s}).Nonempty
        · exact csSup_le_csSup (hbdd h1_pos) hne₂ fun s hs ↦ ⟨hs.1, hlam.trans hs.2⟩
        · rw [Set.not_nonempty_iff_eq_empty.mp hne₂, Real.sSup_empty]
          by_cases hne₁ : ({s : ℝ | 0 ≤ s ∧ lam₁ ≤ A s}).Nonempty
          · obtain ⟨s, hs⟩ := hne₁; exact hs.1.trans (le_csSup (hbdd h1_pos) hs)
          · rw [Set.not_nonempty_iff_eq_empty.mp hne₁, Real.sSup_empty]
  have hb_bd : ∀ lam ∈ Ioc (0 : ℝ) B, 0 ≤ b lam ∧ b lam ≤ R := fun lam hlam ↦ by
    dsimp only [b]; rw [ite_eq_right (not_le.mpr hlam.1)]
    by_cases hne : ({s : ℝ | 0 ≤ s ∧ lam ≤ A s}).Nonempty
    · obtain ⟨s, hs⟩ := hne
      exact ⟨hs.1.trans (le_csSup (hbdd hlam.1) hs), csSup_le ⟨s, hs⟩ (hbdd_mem hlam.1)⟩
    · rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty]; exact ⟨le_rfl, hR.le⟩
  refine ⟨hb_anti.measurable, hb_bd, fun α hα ↦ ?_⟩
  have hA_abs : ∀ s : ℝ, A s = A |s| := fun s ↦ by
    rcases le_total 0 s with hs0 | hs0 <;> [rw [abs_of_nonneg hs0]; rw [abs_of_nonpos hs0, hA_even]]
  have hslice : ∀ lam ∈ Ioc (0 : ℝ) B,
      Ioo (-b lam) (b lam) ⊆ {s : ℝ | lam ≤ A s} ∧
        {s : ℝ | lam ≤ A s} ⊆ Icc (-b lam) (b lam) := fun lam hlam ↦ by
    dsimp only [b]; rw [ite_eq_right (not_le.mpr hlam.1)]
    let S : Set ℝ := {s : ℝ | 0 ≤ s ∧ lam ≤ A s}
    constructor
    · intro s hs
      have habs : |s| < sSup S := abs_lt.mpr hs
      have hsSup_pos : 0 < sSup S := (abs_nonneg s).trans_lt habs
      have hne : S.Nonempty := by
        by_contra h; rw [Set.not_nonempty_iff_eq_empty.mp h, Real.sSup_empty] at hsSup_pos
        exact lt_irrefl _ hsSup_pos
      obtain ⟨s', hs'S, hs'⟩ := exists_lt_of_lt_csSup hne habs
      rw [mem_ofPred_eq, hA_abs s]; exact hs'S.2.trans (hA_anti (abs_nonneg s) hs'S.1 hs'.le)
    · intro s hs; exact abs_le.mp (le_csSup (hbdd hlam.1) ⟨abs_nonneg s, hA_abs s ▸ hs⟩)
  have hcos_supp : ∫ s : ℝ, Real.cos (α * s) * A s =
      ∫ s in Icc (-R) R, Real.cos (α * s) * A s := by
    rw [← integral_indicator measurableSet_Icc]; congr 1; ext s; by_cases hs : s ∈ Icc (-R) R
    · rw [indicator_of_mem hs]
    · have hgt : R < |s| := by
        rw [mem_Icc, not_and_or, not_le, not_le] at hs
        exact hs.elim (fun h ↦ lt_abs.mpr (Or.inr (by linarith))) (fun h ↦ lt_abs.mpr (Or.inl h))
      rw [indicator_of_notMem hs, hA_supp s hgt, mul_zero]
  have hA_layer : ∀ s : ℝ, A s =
      ∫ lam in Ioc (0 : ℝ) B, (if lam ≤ A s then (1 : ℝ) else 0) := fun s ↦ by
    have hsub : Ioc (0 : ℝ) (A s) ⊆ Ioc (0 : ℝ) B :=
      Ioc_subset_Ioc_right ((hA_le0 s).trans (by dsimp [B]; linarith))
    have hcongr : EqOn (fun lam : ℝ ↦ if lam ≤ A s then (1 : ℝ) else 0)
        ((Ioc (0 : ℝ) (A s)).indicator (fun _ ↦ (1 : ℝ))) (Ioc (0 : ℝ) B) := fun lam hlam ↦ by
      dsimp only; by_cases hla : lam ≤ A s
      · have hm : lam ∈ Ioc 0 (A s) := ⟨hlam.1, hla⟩; rw [ite_eq_left hla, indicator_of_mem hm]
      · have hn : lam ∉ Ioc 0 (A s) := fun h ↦ hla h.2
        rw [ite_eq_right hla, indicator_of_notMem hn]
    rw [setIntegral_congr_fun measurableSet_Ioc hcongr, setIntegral_indicator measurableSet_Ioc,
      inter_eq_right.mpr hsub, setIntegral_const, smul_eq_mul, mul_one,
      Real.volume_real_Ioc_of_le (hA_nonneg s), sub_zero]
  let F : ℝ → ℝ → ℝ := fun s lam ↦ if lam ≤ A s then Real.cos (α * s) else 0
  have hF_meas : Measurable (Function.uncurry F) :=
    Measurable.ite (measurableSet_le measurable_snd (hA_meas.comp measurable_fst))
      (Real.continuous_cos.measurable.comp (measurable_const.mul measurable_fst)) measurable_const
  have hF_int : Integrable (Function.uncurry F)
      ((volume.restrict (Icc (-R) R)).prod (volume.restrict (Ioc (0 : ℝ) B))) := by
    have : IsFiniteMeasure (volume.restrict (Icc (-R) R)) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact isCompact_Icc.measure_lt_top⟩
    have : IsFiniteMeasure (volume.restrict (Ioc (0 : ℝ) B)) :=
      ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
    refine Integrable.of_bound hF_meas.aestronglyMeasurable 1 (ae_of_all _ fun ⟨s, lam⟩ ↦ by
      dsimp only [Function.uncurry, F]; split_ifs
      exacts [Real.abs_cos_le_one _, by norm_num])
  have hswap : ∫ s in Icc (-R) R, Real.cos (α * s) * A s =
      ∫ lam in Ioc (0 : ℝ) B, ∫ s in Icc (-R) R, F s lam := by
    have hrow : ∀ s : ℝ, Real.cos (α * s) * A s = ∫ lam in Ioc (0 : ℝ) B, F s lam := fun s ↦ by
      rw [hA_layer s, ← integral_const_mul]
      exact setIntegral_congr_fun measurableSet_Ioc fun lam _ ↦ by
        dsimp only [F]; split_ifs <;> ring
    simp_rw [hrow]; exact integral_integral_swap hF_int
  rw [hcos_supp, hswap]
  refine setIntegral_congr_fun measurableSet_Ioc fun lam hlam ↦ ?_
  obtain ⟨hsub₁, hsub₂⟩ := hslice lam hlam; obtain ⟨hb0, hbR⟩ := hb_bd lam hlam
  have hIcc_sub : Icc (-b lam) (b lam) ⊆ Icc (-R) R := Icc_subset_Icc (neg_le_neg hbR) hbR
  have hae : (fun s : ℝ ↦ F s lam) =ᵐ[volume]
      (Icc (-b lam) (b lam)).indicator (fun s : ℝ ↦ Real.cos (α * s)) := by
    filter_upwards [ae_iff.mpr (by simp : volume {s : ℝ | ¬ s ≠ -b lam} = 0),
      ae_iff.mpr (by simp : volume {s : ℝ | ¬ s ≠ b lam} = 0)] with s hs1 hs2
    dsimp only [F]; by_cases hsIcc : s ∈ Icc (-b lam) (b lam)
    · have hmem : lam ≤ A s := hsub₁ ⟨lt_of_le_of_ne hsIcc.1 hs1.symm, lt_of_le_of_ne hsIcc.2 hs2⟩
      rw [ite_eq_left hmem, indicator_of_mem hsIcc]
    · have hnot : ¬ lam ≤ A s := fun h ↦ hsIcc (hsub₂ h)
      rw [ite_eq_right hnot, indicator_of_notMem hsIcc]
  rw [setIntegral_congr_ae measurableSet_Icc (hae.mono fun _ h _ ↦ h),
    setIntegral_indicator measurableSet_Icc, inter_eq_right.mpr hIcc_sub,
    Measure.restrict_congr_set Ioc_ae_eq_Icc.symm,
    ← intervalIntegral.integral_of_le (by linarith : -b lam ≤ b lam)]
  have hftc : ∫ s in (-b lam)..(b lam), Real.cos (α * s) =
      Real.sin (α * b lam) / α - Real.sin (α * (-b lam)) / α :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun s ↦ Real.sin (α * s) / α)
      (fun s _ ↦ by
        convert (by simpa using (hasDerivAt_id s).const_mul α :
          HasDerivAt (fun y : ℝ ↦ α * y) α s).sin.div_const α using 1
        rw [mul_div_cancel_right₀ _ hα.ne'])
      ((Real.continuous_cos.comp (continuous_const.mul continuous_id')).intervalIntegrable _ _)
  rw [hftc, mul_neg, Real.sin_neg]; ring

private lemma integral_hyperplane_exp_eq_cos_slice (K : ConvexBody E) (hK : K.IsOriginSymmetric)
    {u : E} (hu : ‖u‖ = 1) (r t : ℝ) :
    let A : ℝ → ℝ := fun s ↦ volume.real {y : (ℝ ∙ u)ᗮ | (y : E) + s • u ∈ (K : Set E)}
    ∫ y in (K : Set E),
        Complex.exp (((-2 * Real.pi * t * (r * ⟪u, y⟫_ℝ) : ℝ) : ℂ) * Complex.I) =
      ((∫ s : ℝ, Real.cos (2 * Real.pi * r * t * s) * A s : ℝ) : ℂ) := by
  intro A
  let f : E → ℂ := (K : Set E).indicator fun y ↦
    Complex.exp (((-2 * Real.pi * t * (r * ⟪u, y⟫_ℝ) : ℝ) : ℂ) * Complex.I)
  have hf_int : Integrable f volume := by
    refine (integrableOn_const (C := (1 : ℝ))
      K.isCompact.measure_lt_top.ne).integrable_indicator K.isCompact.measurableSet |>.mono'
      ((Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
        (continuous_const.mul (continuous_const.mul (continuous_const.inner
          continuous_id')))).mul continuous_const)).aestronglyMeasurable.indicator
        K.isCompact.measurableSet) (ae_of_all _ fun y ↦ by
      dsimp only [f]; by_cases hy : y ∈ (K : Set E)
      · rw [indicator_of_mem hy, indicator_of_mem hy, Complex.norm_exp_ofReal_mul_I]
      · rw [indicator_of_notMem hy, indicator_of_notMem hy, norm_zero])
  rw [← integral_indicator K.isCompact.measurableSet]; change ∫ y : E, f y = _
  have hmp := TauCeti.measurePreserving_orthogonalLineEquiv u hu
  have hemb : MeasurableEmbedding (TauCeti.orthogonalLineEquiv u hu) :=
    (TauCeti.orthogonalLineEquiv u hu).toHomeomorph.measurableEmbedding
  rw [← hmp.map_eq, hemb.integral_map]
  have hf_prod_int : Integrable (fun p : (ℝ ∙ u)ᗮ × ℝ ↦
      f (TauCeti.orthogonalLineEquiv u hu p)) (volume.prod volume) :=
    hmp.integrable_comp_of_integrable hf_int
  rw [integral_prod_symm _ hf_prod_int]
  have hinner_s : ∀ s : ℝ,
      (∫ z : (ℝ ∙ u)ᗮ, f (TauCeti.orthogonalLineEquiv u hu (z, s))) =
        Complex.exp (((-2 * Real.pi * t * (r * s) : ℝ) : ℂ) * Complex.I) * (A s : ℂ) := fun s ↦ by
    let ind : (ℝ ∙ u)ᗮ → ℝ := {y : (ℝ ∙ u)ᗮ | (y : E) + s • u ∈ (K : Set E)}.indicator 1
    have hcongr : (fun z : (ℝ ∙ u)ᗮ ↦ f (TauCeti.orthogonalLineEquiv u hu (z, s))) =
        fun z : (ℝ ∙ u)ᗮ ↦ Complex.exp (((-2 * Real.pi * t * (r * s) : ℝ) : ℂ) * Complex.I) *
          (ind z : ℂ) := funext fun z ↦ by
      rw [TauCeti.orthogonalLineEquiv_apply]; dsimp only [f, ind]
      by_cases hz : (z : E) + s • u ∈ (K : Set E)
      · rw [indicator_of_mem hz, indicator_of_mem (hz : z ∈ _),
          TauCeti.inner_add_smul u hu z s, Pi.one_apply, Complex.ofReal_one, mul_one]
      · rw [indicator_of_notMem hz, indicator_of_notMem (hz : z ∉ _), Complex.ofReal_zero, mul_zero]
    rw [hcongr, integral_const_mul, integral_complex_ofReal]; dsimp only [ind]
    have hs_meas : MeasurableSet {y : (ℝ ∙ u)ᗮ | (y : E) + s • u ∈ (K : Set E)} :=
      K.isCompact.measurableSet.preimage (continuous_subtype_val.add continuous_const).measurable
    rw [integral_indicator_one hs_meas]
  simp_rw [hinner_s]
  have hA_even : ∀ s : ℝ, A (-s) = A s := hyperplaneSection_volume_real_even K hK u
  have hg_int : Integrable (fun s : ℝ ↦
      Complex.exp (((-2 * Real.pi * t * (r * s) : ℝ) : ℂ) * Complex.I) * (A s : ℂ)) :=
    hf_prod_int.integral_prod_right.congr (ae_of_all _ hinner_s)
  have him_zero :
      (∫ s : ℝ, Complex.exp (((-2 * Real.pi * t * (r * s) : ℝ) : ℂ) * Complex.I) *
        (A s : ℂ)).im = 0 := by
    rw [← RCLike.im_to_complex, ← integral_im hg_int]
    have him_eq : (fun s : ℝ ↦ RCLike.im
          (Complex.exp (((-2 * Real.pi * t * (r * s) : ℝ) : ℂ) * Complex.I) * (A s : ℂ))) =
        fun s : ℝ ↦ -Real.sin (2 * Real.pi * r * t * s) * A s := funext fun s ↦ by
      rw [RCLike.im_to_complex, Complex.exp_ofReal_mul_I,
        show -2 * Real.pi * t * (r * s) = -(2 * Real.pi * r * t * s) by ring, Real.sin_neg]
      simp only [Complex.mul_im, Complex.add_re, Complex.add_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.mul_re, Complex.I_re, Complex.I_im, mul_one, mul_zero,
        sub_zero, add_zero, zero_add]
    rw [him_eq]
    have hneg : ∫ s : ℝ, (-Real.sin (2 * Real.pi * r * t * s) * A s) =
        -∫ s : ℝ, (-Real.sin (2 * Real.pi * r * t * s) * A s) := by
      have hembN : MeasurableEmbedding (Neg.neg : ℝ → ℝ) := (Homeomorph.neg ℝ).measurableEmbedding
      conv_lhs => rw [← Measure.map_neg_eq_self (volume : Measure ℝ), hembN.integral_map]
      rw [← integral_neg]; refine integral_congr_ae (ae_of_all _ fun s ↦ ?_); dsimp only
      rw [hA_even s, mul_neg, Real.sin_neg]; ring
    linarith
  have hre_eq :
      (∫ s : ℝ, Complex.exp (((-2 * Real.pi * t * (r * s) : ℝ) : ℂ) * Complex.I) *
        (A s : ℂ)).re =
      ∫ s : ℝ, Real.cos (2 * Real.pi * r * t * s) * A s := by
    rw [← RCLike.re_to_complex, ← integral_re hg_int]
    refine integral_congr_ae (ae_of_all _ fun s ↦ ?_); dsimp only
    rw [RCLike.re_to_complex, Complex.exp_ofReal_mul_I,
      show -2 * Real.pi * t * (r * s) = -(2 * Real.pi * r * t * s) by ring, Real.cos_neg]
    simp only [Complex.mul_re, Complex.add_re, Complex.add_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im, mul_one, mul_zero,
      sub_zero, add_zero, zero_add]
  exact Complex.ext (hre_eq.trans (Complex.ofReal_re _).symm)
    (him_zero.trans (Complex.ofReal_im _).symm)

private lemma integral_Ioi_exp_neg_mul_pow_mul_sin_nonneg {ε : ℝ} (hε : 0 < ε) {β : ℝ}
    (hβ : 0 ≤ β) {k : ℕ} (hk : k = 0 ∨ k = 1) :
    0 ≤ ∫ t in Ioi (0 : ℝ), Real.exp (-(ε * t)) * t ^ k * Real.sin (β * t) := by
  let z : ℂ := -(ε : ℂ) + (β : ℂ) * Complex.I
  have hz_re : z.re = -ε := by simp [z]
  have hz_im : z.im = β := by simp [z]
  have hz_ne : z ≠ 0 := fun h0 ↦ by rw [h0, Complex.zero_re] at hz_re; linarith
  have hc_int : IntegrableOn (fun t : ℝ ↦ (t : ℂ) ^ k * Complex.exp (z * (t : ℂ)))
      (Ioi (0 : ℝ)) :=
    (TauCeti.integrableOn_pow_mul_exp_neg_mul_Ioi k hε).mono'
      (((Complex.continuous_ofReal.pow k).mul (Complex.continuous_exp.comp
        (continuous_const.mul Complex.continuous_ofReal))).aestronglyMeasurable.restrict)
      (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦ by
        rw [norm_mul, norm_pow, Complex.norm_real, Complex.norm_exp, Complex.mul_re,
          Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, hz_re,
          Real.norm_of_nonneg ht.out.le, neg_mul])
  have him_eq : (∫ t in Ioi (0 : ℝ), Real.exp (-(ε * t)) * t ^ k * Real.sin (β * t)) =
      (∫ t in Ioi (0 : ℝ), (t : ℂ) ^ k * Complex.exp (z * (t : ℂ))).im := by
    rw [← RCLike.im_to_complex, ← integral_im hc_int]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    have hexp : Complex.exp (z * (t : ℂ)) =
        ((Real.exp (-(ε * t)) : ℝ) : ℂ) * (Real.cos (β * t) + Real.sin (β * t) * Complex.I) := by
      rw [show z * (t : ℂ) = ((-(ε * t) : ℝ) : ℂ) + ((β * t : ℝ) : ℂ) * Complex.I by
        dsimp only [z]; push_cast; ring, Complex.exp_add, Complex.exp_ofReal_mul_I,
        Complex.ofReal_exp, Complex.ofReal_cos, Complex.ofReal_sin]
    rw [RCLike.im_to_complex, hexp, ← Complex.ofReal_pow, ← mul_assoc, ← Complex.ofReal_mul]
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
      Complex.add_im, Complex.I_re, Complex.I_im, mul_one, mul_zero, zero_add]; ring
  rw [him_eq]; have hns_pos : 0 < Complex.normSq z := Complex.normSq_pos.mpr hz_ne
  rcases hk with rfl | rfl
  · let F₀ : ℝ → ℂ := fun t ↦ z⁻¹ * Complex.exp (z * (t : ℂ))
    have hderiv : ∀ t ∈ Ici (0 : ℝ), HasDerivAt F₀ ((t : ℂ) ^ 0 * Complex.exp (z * (t : ℂ))) t :=
      fun t _ ↦ by
        convert (by simpa using (hasDerivAt_id t).ofReal_comp.const_mul z :
          HasDerivAt (fun s : ℝ ↦ z * (s : ℂ)) z t).cexp.const_mul z⁻¹ using 1
        field_simp [hz_ne]
    have htend : Tendsto F₀ atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      simp_rw [show ∀ t : ℝ, ‖F₀ t‖ = ‖z⁻¹‖ * Real.exp (-(ε * t)) from fun t ↦ by
        dsimp only [F₀]; rw [norm_mul, Complex.norm_exp, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, mul_zero, sub_zero, hz_re, neg_mul]]
      simpa using (Real.tendsto_exp_atBot.comp (tendsto_neg_atBot_iff.mpr
        (tendsto_id.const_mul_atTop hε))).const_mul ‖z⁻¹‖
    rw [integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hc_int htend]; dsimp only [F₀]
    rw [Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one, zero_sub, Complex.neg_im,
      Complex.inv_im, hz_im, neg_div, neg_neg]
    exact div_nonneg hβ hns_pos.le
  · let F₁ : ℝ → ℂ := fun t ↦ ((t : ℂ) * z⁻¹ - z⁻¹ ^ 2) * Complex.exp (z * (t : ℂ))
    have hderiv : ∀ t ∈ Ici (0 : ℝ),
        HasDerivAt F₁ ((t : ℂ) ^ 1 * Complex.exp (z * (t : ℂ))) t := fun t _ ↦ by
      have ht_der : HasDerivAt (fun s : ℝ ↦ (s : ℂ) * z⁻¹ - z⁻¹ ^ 2) z⁻¹ t := by
        simpa using ((hasDerivAt_id t).ofReal_comp.mul_const z⁻¹).sub_const (z⁻¹ ^ 2)
      have he_der : HasDerivAt (fun s : ℝ ↦ Complex.exp (z * (s : ℂ)))
          (Complex.exp (z * (t : ℂ)) * z) t :=
        (by simpa using (hasDerivAt_id t).ofReal_comp.const_mul z :
          HasDerivAt (fun s : ℝ ↦ z * (s : ℂ)) z t).cexp
      convert ht_der.mul he_der using 1; field_simp [hz_ne]; ring
    have htend : Tendsto F₁ atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have h0 : Tendsto (fun t : ℝ ↦ (‖z⁻¹‖ * ε⁻¹) * ((ε * t) ^ 1 * Real.exp (-(ε * t))) +
          (‖z‖ ^ 2)⁻¹ * Real.exp (-(ε * t))) atTop (𝓝 0) := by
        simpa using (((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp
          (tendsto_id.const_mul_atTop hε)).const_mul (‖z⁻¹‖ * ε⁻¹)).add
          ((Real.tendsto_exp_atBot.comp (tendsto_neg_atBot_iff.mpr
            (tendsto_id.const_mul_atTop hε))).const_mul (‖z‖ ^ 2)⁻¹)
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h0
        (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht0
      dsimp only [F₁]
      rw [norm_mul, Complex.norm_exp, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        mul_zero, sub_zero, hz_re, neg_mul]
      have htri : ‖(t : ℂ) * z⁻¹ - z⁻¹ ^ 2‖ ≤ t * ‖z⁻¹‖ + (‖z‖ ^ 2)⁻¹ :=
        (norm_sub_le _ _).trans (by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht0, norm_pow, norm_inv, inv_pow])
      refine (mul_le_mul_of_nonneg_right htri (Real.exp_pos _).le).trans_eq ?_
      rw [pow_one]; field_simp [hε.ne']
    rw [integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hc_int htend]; dsimp only [F₁]
    rw [Complex.ofReal_zero, zero_mul, zero_sub, mul_zero, Complex.exp_zero, mul_one,
      zero_sub, neg_neg, pow_two, Complex.mul_im, Complex.inv_re, Complex.inv_im, hz_re, hz_im,
      show (-ε / Complex.normSq z) * (-β / Complex.normSq z) +
          (-β / Complex.normSq z) * (-ε / Complex.normSq z) =
        (2 * ε * β) / Complex.normSq z ^ 2 by ring]; positivity

private lemma slice_laplace_integral_nonneg (hdim3 : 3 ≤ Module.finrank ℝ E)
    (hdim4 : Module.finrank ℝ E ≤ 4) (K : ConvexBody E) (hK : K.IsOriginSymmetric)
    (h0 : (0 : E) ∈ interior (K : Set E)) {ε : ℝ} (hε : 0 < ε) (φ : 𝓢(E, ℝ))
    (hφ : ∀ x, 0 ≤ φ x) {ξ : E} (hξ : ξ ≠ 0) :
    0 ≤ ((φ ξ : ℂ) * ∫ t in Ioi (0 : ℝ),
        ((Real.exp (-(ε * t)) * t ^ (Module.finrank ℝ E - 2) : ℝ) : ℂ) *
          ∫ y in (K : Set E),
            Complex.exp (((-2 * Real.pi * t * ⟪ξ, y⟫_ℝ : ℝ) : ℂ) * Complex.I)).re ∧
      ((φ ξ : ℂ) * ∫ t in Ioi (0 : ℝ),
        ((Real.exp (-(ε * t)) * t ^ (Module.finrank ℝ E - 2) : ℝ) : ℂ) *
          ∫ y in (K : Set E),
            Complex.exp (((-2 * Real.pi * t * ⟪ξ, y⟫_ℝ : ℝ) : ℂ) * Complex.I)).im = 0 := by
  let r : ℝ := ‖ξ‖; have hr : 0 < r := norm_pos_iff.mpr hξ; let u : E := r⁻¹ • ξ
  have hu : ‖u‖ = 1 := by
    dsimp only [u, r]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le), inv_mul_cancel₀ hr.ne']
  obtain ⟨R₀, hR₀⟩ := K.isBounded.subset_closedBall (0 : E); let R : ℝ := max R₀ 1
  have hR_pos : 0 < R := zero_lt_one.trans_le (le_max_right R₀ 1)
  let A : ℝ → ℝ := fun s ↦ volume.real {y : (ℝ ∙ u)ᗮ | (y : E) + s • u ∈ (K : Set E)}
  obtain ⟨hA_meas, hA_nonneg, hA_even, hA_supp, hA_le0, hA_anti⟩ :=
    hyperplaneSection_volume_real_properties hdim3 K hK h0 hR_pos
      (hR₀.trans (Metric.closedBall_subset_closedBall (le_max_left R₀ 1))) hu
  have houter : ∀ t ∈ Ioi (0 : ℝ),
      ((Real.exp (-(ε * t)) * t ^ (Module.finrank ℝ E - 2) : ℝ) : ℂ) *
        ∫ y in (K : Set E),
          Complex.exp (((-2 * Real.pi * t * ⟪ξ, y⟫_ℝ : ℝ) : ℂ) * Complex.I) =
      ((Real.exp (-(ε * t)) * t ^ (Module.finrank ℝ E - 2) *
        ∫ s : ℝ, Real.cos (2 * Real.pi * r * t * s) * A s : ℝ) : ℂ) := fun t _ ↦ by
    simp_rw [show ∀ y : E, ⟪ξ, y⟫_ℝ = r * ⟪u, y⟫_ℝ from fun y ↦ by
      dsimp only [u]; rw [real_inner_smul_left, ← mul_assoc, mul_inv_cancel₀ hr.ne', one_mul]]
    rw [integral_hyperplane_exp_eq_cos_slice K hK hu r t, ← Complex.ofReal_mul]
  rw [setIntegral_congr_fun measurableSet_Ioi houter, integral_complex_ofReal,
    ← Complex.ofReal_mul, Complex.ofReal_re, Complex.ofReal_im]
  refine ⟨mul_nonneg (hφ ξ) ?_, rfl⟩
  let B : ℝ := A 0 + 1
  obtain ⟨hb_meas, hb_bd, hlayer⟩ := integral_cos_mul_antitone_even_eq_layercake hR_pos hA_meas
    hA_nonneg hA_even hA_anti hA_supp hA_le0
  let b : ℝ → ℝ := fun lam ↦ if lam ≤ 0 then R else sSup {s : ℝ | 0 ≤ s ∧ lam ≤ A s}
  have hpow_sub : ∀ t : ℝ, 0 < t →
      Real.exp (-(ε * t)) * t ^ (Module.finrank ℝ E - 2) *
        (∫ s : ℝ, Real.cos (2 * Real.pi * r * t * s) * A s) =
      ∫ lam in Ioc (0 : ℝ) B, (Real.pi * r)⁻¹ *
        (Real.exp (-(ε * t)) * t ^ (Module.finrank ℝ E - 3) *
          Real.sin (2 * Real.pi * r * b lam * t)) := fun t ht ↦ by
    rw [hlayer (2 * Real.pi * r * t) (by positivity), ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioc fun lam _ ↦ ?_
    rw [show t ^ (Module.finrank ℝ E - 2) = t ^ (Module.finrank ℝ E - 3) * t from by
        rw [← pow_succ, show Module.finrank ℝ E - 3 + 1 = Module.finrank ℝ E - 2 by omega],
      show 2 * Real.pi * r * t * b lam = 2 * Real.pi * r * b lam * t by ring]
    field_simp [Real.pi_ne_zero, hr.ne', ht.ne']
  let K_tl : ℝ → ℝ → ℝ := fun t lam ↦
    (Real.pi * r)⁻¹ * (Real.exp (-(ε * t)) * t ^ (Module.finrank ℝ E - 3) *
      Real.sin (2 * Real.pi * r * b lam * t))
  have hK_tl_int : Integrable (Function.uncurry K_tl)
      ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioc (0 : ℝ) B))) := by
    have : IsFiniteMeasure (volume.restrict (Ioc (0 : ℝ) B)) :=
      ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
    refine (((TauCeti.integrableOn_pow_mul_exp_neg_mul_Ioi (Module.finrank ℝ E - 3) hε).const_mul
        (Real.pi * r)⁻¹).mul_prod (integrableOn_const (C := (1 : ℝ))
          (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top.ne))).mono'
      ((measurable_const.mul (((Real.continuous_exp.measurable.comp
        (measurable_const.mul measurable_fst).neg).mul (measurable_fst.pow_const _)).mul
        (Real.continuous_sin.measurable.comp ((measurable_const.mul
          (hb_meas.comp measurable_snd)).mul measurable_fst)))).aestronglyMeasurable) ?_
    filter_upwards [ae_prod_fst_pos (volume.restrict (Ioc (0 : ℝ) B))] with ⟨t, lam⟩ ht
    dsimp only [Function.uncurry, K_tl]
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (by positivity),
      abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (pow_nonneg ht.le _)), mul_one,
      show (Real.pi * r)⁻¹ * (t ^ (Module.finrank ℝ E - 3) * Real.exp (-(ε * t))) =
        (Real.pi * r)⁻¹ * (Real.exp (-(ε * t)) * t ^ (Module.finrank ℝ E - 3) * 1) by ring]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _)
      (mul_nonneg (Real.exp_pos _).le (pow_nonneg ht.le _))) (by positivity)
  rw [setIntegral_congr_fun measurableSet_Ioi (fun t ht ↦ hpow_sub t ht.out),
    integral_integral_swap hK_tl_int]
  refine setIntegral_nonneg measurableSet_Ioc fun lam hlam ↦ ?_
  dsimp only [K_tl]; rw [integral_const_mul]
  exact mul_nonneg (by positivity) (integral_Ioi_exp_neg_mul_pow_mul_sin_nonneg hε
    (mul_nonneg (by positivity) (hb_bd lam hlam).1) (by omega))

/-- **Gardner–Koldobsky–Schlumprecht Theorem (Gardner 1994; Koldobsky 1998b; GKS 1999; Koldobsky
2005, Cor. 4.14)**: in dimension $2 \le \dim_{\mathbb{R}} E \le 4$, every origin-symmetric convex
body $K \subseteq E$ with $0 \in \mathrm{int}(K)$ is a Gardner–Zhang intersection body. -/
theorem isIntersectionBody_of_finrank_le_four (hdim : 2 ≤ Module.finrank ℝ E)
    (hle : Module.finrank ℝ E ≤ 4) {K : ConvexBody E} (hK : K.IsOriginSymmetric)
    (h0 : (0 : E) ∈ interior (K : Set E)) : K.IsIntersectionBody hdim h0 := by
  by_cases hdim2 : Module.finrank ℝ E = 2
  · exact isIntersectionBody_of_finrank_eq_two hdim2 hK h0
  have hdim3 : 3 ≤ Module.finrank ℝ E := by omega
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  rw [ConvexBody.isIntersectionBody_iff_isPositiveDefinite hdim K h0,
    TemperedDistribution.isPositiveDefinite_iff, TemperedDistribution.isPositive_iff]
  intro φ hφ; let ψ : 𝓢(E, ℂ) := 𝓕 (φ.postcompCLM Complex.ofRealCLM)
  change 0 ≤ ((K.toStarBody h0).radialTemperedDistribution hdim ψ).re ∧
    ((K.toStarBody h0).radialTemperedDistribution hdim ψ).im = 0
  rw [StarBody.radialTemperedDistribution_apply]
  let damped : ℝ → ℂ := fun ε ↦ ∫ x : E, ψ x * ((∫ t in Ioi (0 : ℝ),
    Real.exp (-(ε * t)) * t ^ (-2 : ℝ) *
      (K : Set E).indicator (fun _ ↦ (1 : ℝ)) (t⁻¹ • x) : ℝ) : ℂ)
  have hvol0 : volume ({(0 : E)} : Set E) = 0 := by
    rw [← Metric.closedBall_zero, InnerProductSpace.volume_closedBall,
      ENNReal.ofReal_zero, zero_pow (by omega), zero_mul]
  have hae_ne0 : ∀ᵐ x : E, x ≠ 0 := by rw [ae_iff]; simp [hvol0]
  have hdamped_tendsto : Tendsto damped (𝓝[>] 0)
      (𝓝 (∫ x : E, ψ x * (Convex.sphereHomogeneousExt (-1)
        (fun v : sphere (0 : E) 1 ↦
          Convex.radialFun ((K.toStarBody h0 : StarBody E) : Set E) v.1) x : ℂ))) := by
    let bound : E → ℝ := fun x ↦ ‖ψ x * (Convex.sphereHomogeneousExt (-1)
      (fun v : sphere (0 : E) 1 ↦
        Convex.radialFun ((K.toStarBody h0 : StarBody E) : Set E) v.1) x : ℂ)‖
    have hbound_int : Integrable bound volume :=
      (Convex.integrable_schwartz_mul_sphereHomogeneousExt (Convex.neg_one_mem_Ioo_neg_finrank hdim)
        (Convex.integrable_toSphere_of_continuous (K.toStarBody h0).isStarBody.continuous_radialFun)
        ψ).norm
    refine tendsto_integral_filter_of_dominated_convergence bound ?_ ?_ hbound_int ?_
    · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
      rw [show (fun x : E ↦ ψ x * ((∫ t in Ioi (0 : ℝ), Real.exp (-(ε * t)) * t ^ (-2 : ℝ) *
          (K : Set E).indicator (fun _ ↦ (1 : ℝ)) (t⁻¹ • x) : ℝ) : ℂ)) =
          fun x : E ↦ ∫ t in Ioi (0 : ℝ), ψ x * ((Real.exp (-(ε * t)) * t ^ (-2 : ℝ) *
          (K : Set E).indicator (fun _ ↦ (1 : ℝ)) (t⁻¹ • x) : ℝ) : ℂ) from funext fun x ↦ by
        rw [← integral_complex_ofReal, ← integral_const_mul]]
      exact (integrable_dampedRadialKernel hdim3 K hε ψ).integral_prod_left.aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
      filter_upwards [hae_ne0] with x hx
      obtain ⟨h0_le, hle_g⟩ := dampedRadial_bounds h0 hx hε; dsimp only [bound]
      rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
        sphereHomogeneousExt_neg_one_eq_inv_gauge h0 hx,
        Real.norm_of_nonneg h0_le, Real.norm_of_nonneg (inv_nonneg.mpr (gauge_nonneg x))]
      exact mul_le_mul_of_nonneg_left hle_g (norm_nonneg _)
    · filter_upwards [hae_ne0] with x hx
      rw [sphereHomogeneousExt_neg_one_eq_inv_gauge h0 hx]
      exact tendsto_const_nhds.mul (Complex.continuous_ofReal.continuousAt.tendsto.comp
        (tendsto_dampedRadial_nhdsWithin h0 hx))
  have hdamped_nonneg : ∀ ε > 0, 0 ≤ (damped ε).re ∧ (damped ε).im = 0 := fun ε hε ↦ by
    obtain ⟨houter_int, hslice_eq⟩ := dampedIntegral_eq_integral_fourier_slice hdim3 K hε φ
    dsimp only [damped]; rw [hslice_eq]
    refine ⟨?_, ?_⟩
    · rw [← RCLike.re_to_complex, ← integral_re houter_int]
      exact integral_nonneg_of_ae (hae_ne0.mono fun ξ hξ ↦
        (slice_laplace_integral_nonneg hdim3 hle K hK h0 hε φ hφ hξ).1)
    · rw [← RCLike.im_to_complex, ← integral_im houter_int]
      exact integral_eq_zero_of_ae (hae_ne0.mono fun ξ hξ ↦
        (slice_laplace_integral_nonneg hdim3 hle K hK h0 hε φ hφ hξ).2)
  refine ⟨ge_of_tendsto (Complex.continuous_re.continuousAt.tendsto.comp hdamped_tendsto)
      (mem_of_superset self_mem_nhdsWithin fun ε (hε : 0 < ε) ↦ (hdamped_nonneg ε hε).1),
    tendsto_nhds_unique (Complex.continuous_im.continuousAt.tendsto.comp hdamped_tendsto)
      (tendsto_const_nhds.congr'
        (mem_of_superset self_mem_nhdsWithin fun ε (hε : 0 < ε) ↦
          (hdamped_nonneg ε hε).2.symm))⟩

end DimLeFour

end ConvexBody

/-! ### Section 4: Benchmarks in Three Dimensions -/

namespace ConvexBody

/-- Non-tautology witness in $\mathbb{R}^3$: the shifted closed ball $\overline{B}(e_0, 2)$
contains `0` in its interior yet is not an intersection body (since it is not origin-symmetric). -/
theorem not_isIntersectionBody_shiftedClosedBall_fin_three :
    ¬ (ConvexBody.closedBall (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))
          _ (by norm_num : (0 : ℝ) ≤ 2)).IsIntersectionBody
        (by rw [finrank_euclideanSpace_fin]; norm_num)
        (mem_interior_iff_mem_nhds.mpr <| by
          rw [coe_closedBall]; exact Metric.closedBall_mem_nhds_of_mem
            (by rw [Metric.mem_ball, dist_zero_left]; simp)) := by
  intro h; let e₀ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single (0 : Fin 3) (1 : ℝ)
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  have hneg := (ConvexBody.isIntersectionBody_iff.mp h).isOriginSymmetric.neg_mem
    (x := (3 : ℝ) • e₀) (by
      rw [← SetLike.mem_coe, coe_toStarBody, coe_closedBall, Metric.mem_closedBall, dist_eq_norm,
        show (3 : ℝ) • e₀ - e₀ = (2 : ℝ) • e₀ by module, norm_smul, he₀]; norm_num)
  rw [← SetLike.mem_coe, coe_toStarBody, coe_closedBall, Metric.mem_closedBall, dist_eq_norm,
    show -((3 : ℝ) • e₀) - e₀ = (-4 : ℝ) • e₀ by module, norm_smul, he₀] at hneg
  norm_num at hneg

end ConvexBody

namespace StarBody

/-- Non-tautology benchmark in $\mathbb{R}^3$: there exists an origin-symmetric star body in
$\mathbb{R}^3$ that is not an intersection body (via the prolate spheroid benchmark of
`KoldobskyIntersection`). -/
theorem exists_isOriginSymmetric_not_isIntersectionBody_fin_three :
    ∃ K : StarBody (EuclideanSpace ℝ (Fin 3)), K.IsOriginSymmetric ∧
      ¬ K.IsIntersectionBody
        (by rw [finrank_euclideanSpace, Fintype.card_fin]; norm_num) := by
  obtain ⟨K, hK_sym, hnot_pd⟩ := exists_isOriginSymmetric_not_isPositiveDefinite_fin_three
  exact ⟨K, hK_sym, fun hK_int ↦
    hnot_pd ((isIntersectionBody_iff_isPositiveDefinite _ K).mp hK_int)⟩

end StarBody
