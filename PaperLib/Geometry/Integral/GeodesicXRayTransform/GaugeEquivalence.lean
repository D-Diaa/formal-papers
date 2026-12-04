module

public import PaperLib.Geometry.Integral.GeodesicXRayTransform.AttenuatedOperator
public import PaperLib.Geometry.Integral.GeodesicXRayTransform.EuclideanDomain

/-!
# Isotropic Attenuation Calculus, Exact-Potential Gauge Equivalence, and Anisotropic Uniqueness

Exact calculus of isotropic scalar lifts and directional-derivative coboundary attenuations for the
attenuated geodesic X-ray transform on smooth finite-dimensional Riemannian manifolds:
1. Algebraic linearity, footpoint optical-depth reduction, and linear / `(m - 1)`-power-law scaling
   for isotropic attenuations
   `PaperLib.Geometry.Integral.GeodesicXRayTransform.isotropicAttenuation`.
2. Exact-differential (potential) attenuations
   `PaperLib.Geometry.Integral.GeodesicXRayTransform.potentialAttenuation I ψ z =`
   `mvfderiv I ψ z.proj z.2`, their Riemannian gradient inner-product representation
   `⟪mgradient I ψ z.proj, z.2⟫_ℝ`, model-space evaluation, algebraic linearity on differentiable
   potentials, `C^1` continuity, and `C^∞` smoothness.
3. The fundamental theorem of calculus along active geodesic chords
   `PaperLib.Geometry.Integral.GeodesicXRayTransform.geodesicOpticalDepth_potentialAttenuation`,
   full-chord vanishing for boundary-zero potentials, coboundary optical-depth shift
   `PaperLib.Geometry.Integral.GeodesicXRayTransform.geodesicOpticalDepth_add_potentialAttenuation`,
   and the operator intertwining identity
   `attenuatedXRayTransform_add_potentialAttenuation`.
4. Explicit `L^∞` exponential gauge equivalence
   `PaperLib.Geometry.Integral.GeodesicXRayTransform.expGaugeEquiv` on Santaló geodesic ray
   bundles, proving gauge invariance of both `L^∞` injectivity
   `isAttenuatedXRayInjective_add_potentialAttenuation_iff` and microlocal kernel smoothness
   `hasSmoothAttenuatedXRayKernel_add_potentialAttenuation_iff`, together with planar anisotropic
   potential-attenuation witnesses.

Supporting analytic context for the dimensional dichotomy between `d ≥ 3` scattering layer
stripping on strictly convex foliations and `d = 2` fiber-holomorphic integrating factors on simple
surfaces (Salo–Uhlmann 2011; Paternain–Salo–Uhlmann 2012; Uhlmann–Vasy 2016).

## Main declarations

All declarations below live in `namespace PaperLib.Geometry.Integral.GeodesicXRayTransform`:

* `isotropicAttenuation_zero`, `isotropicAttenuation_add`, `isotropicAttenuation_neg`,
  `isotropicAttenuation_const_mul`, `isotropicAttenuation_smul`,
  `isotropicAttenuation_sub_one_mul`, `geodesicOpticalDepth_isotropicAttenuation`,
  `attenuatedXRayTransform_isotropicAttenuation`, `geodesicOpticalDepth_const_mul`,
  `attenuatedXRayTransform_isotropicAttenuation_const_mul`,
  `attenuatedXRayTransform_isotropicAttenuation_sub_one_mul`
* `potentialAttenuation`, `potentialAttenuation_eq_inner_mgradient`,
  `potentialAttenuation_model_space`, `potentialAttenuation_shiftedNormSq`,
  `contMDiff_potentialAttenuation`, `IsSmoothSphereAttenuation.potentialAttenuation`,
  `continuous_potentialAttenuation_of_contMDiff_one`
* `geodesicOpticalDepth_potentialAttenuation`,
  `geodesicOpticalDepth_potentialAttenuation_exitTime_eq_zero`,
  `geodesicOpticalDepth_add_potentialAttenuation`,
  `attenuatedXRayTransform_add_potentialAttenuation`,
  `attenuatedXRayTransform_potentialAttenuation`
* `memLp_top_exp_neg_mul`, `memLp_top_exp_neg_mul_iff`, `expGaugeEquiv`,
  `isAttenuatedXRayInjective_add_potentialAttenuation_iff`,
  `isAttenuatedXRayInjective_potentialAttenuation_iff`,
  `hasSmoothAttenuatedXRayKernel_add_potentialAttenuation_iff`,
  `hasSmoothAttenuatedXRayKernel_potentialAttenuation_iff`
* `exists_potentialAttenuation_nonzero_and_zero_euclidean2`

## References

* V. A. Sharafutdinov, *Integral Geometry of Tensor Fields*, De Gruyter, 1994.
* F. Natterer, *The Mathematics of Computerized Tomography*, SIAM, 2001.
* M. Salo and G. Uhlmann, *The attenuated ray transform on simple surfaces*,
  J. Differential Geom. **88** (2011), 161–187.
* G. P. Paternain, M. Salo, and G. Uhlmann, *Tensor tomography on surfaces*,
  Invent. Math. **193** (2013), 229–247.
* G. Uhlmann and A. Vasy, *The inverse problem for the local geodesic ray transform*,
  Invent. Math. **205** (2016), 83–120.
-/

public noncomputable section

open Bundle MeasureTheory Set TauCeti.Manifold
open scoped ContDiff InnerProductSpace Manifold Topology

namespace PaperLib.Geometry.Integral.GeodesicXRayTransform

/-! ### Isotropic Attenuation Calculus and Power-Law Scaling -/

section IsotropicAlgebra
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- The isotropic lift of the zero base function vanishes identically on `TangentBundle I M`. -/
@[simp]
theorem isotropicAttenuation_zero :
    isotropicAttenuation I (0 : M → ℝ) = 0 := by
  ext z
  simp

/-- Isotropic lifting preserves pointwise addition of scalar base functions. -/
@[simp]
theorem isotropicAttenuation_add (a₁ a₂ : M → ℝ) :
    isotropicAttenuation I (a₁ + a₂) = isotropicAttenuation I a₁ + isotropicAttenuation I a₂ := by
  ext z
  simp

/-- Isotropic lifting commutes with pointwise negation of scalar base functions. -/
@[simp]
theorem isotropicAttenuation_neg (a : M → ℝ) :
    isotropicAttenuation I (-a) = -isotropicAttenuation I a := by
  ext z
  simp

/-- Isotropic lifting commutes with real scalar multiplication `x ↦ c * a x`. -/
theorem isotropicAttenuation_const_mul (c : ℝ) (a : M → ℝ) :
    isotropicAttenuation I (fun x ↦ c * a x) = fun z ↦ c * isotropicAttenuation I a z := by
  ext z
  simp

/-- Isotropic lifting commutes with module scalar multiplication `c • a`. -/
@[simp]
theorem isotropicAttenuation_smul (c : ℝ) (a : M → ℝ) :
    isotropicAttenuation I (c • a) = c • isotropicAttenuation I a := by
  ext z
  simp

/-- Isotropic lifting commutes with power-law shifted scalar multiplication `x ↦ (m - 1) * a x`. -/
theorem isotropicAttenuation_sub_one_mul (m : ℝ) (a : M → ℝ) :
    isotropicAttenuation I (fun x ↦ (m - 1) * a x) =
      fun z ↦ (m - 1) * isotropicAttenuation I a z :=
  isotropicAttenuation_const_mul I (m - 1) a

end IsotropicAlgebra

section IsotropicOperators
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [MeasurableSpace M]
  {Θ : Type*} [MeasurableSpace Θ]

/-- **Footpoint optical-depth reduction.** For an isotropic attenuation `isotropicAttenuation I a`,
the optical depth along `R.geodesic q` depends only on the footpoint curve `r ↦ R.geodesic q r`. -/
@[simp]
theorem geodesicOpticalDepth_isotropicAttenuation (R : GeodesicRayBundle I M Θ) (a : M → ℝ)
    (q : Θ) (s : ℝ) :
    geodesicOpticalDepth I R (isotropicAttenuation I a) q s =
      ∫ r in Ioc 0 s, a (R.geodesic q r) := by
  simp

/-- **Footpoint formula for the isotropic attenuated geodesic X-ray transform.** -/
theorem attenuatedXRayTransform_isotropicAttenuation (R : GeodesicRayBundle I M Θ) (a S : M → ℝ)
    (q : Θ) :
    attenuatedXRayTransform I R (isotropicAttenuation I a) S q =
      ∫ s in Ioc 0 (R.exitTime q),
        Real.exp (-(∫ r in Ioc 0 s, a (R.geodesic q r))) * S (R.geodesic q s) := by
  simp

/-- At `a = 0`, the isotropic attenuated X-ray transform reduces to the unattenuated transform. -/
theorem attenuatedXRayTransform_isotropicAttenuation_zero (R : GeodesicRayBundle I M Θ)
    (S : M → ℝ) (q : Θ) :
    attenuatedXRayTransform I R (isotropicAttenuation I 0) S q =
      attenuatedXRayTransform I R 0 S q := by
  rw [isotropicAttenuation_zero]

/-- Optical depth scales linearly under constant multiplication `z ↦ c * atten z`. -/
theorem geodesicOpticalDepth_const_mul (R : GeodesicRayBundle I M Θ)
    (atten : TangentBundle I M → ℝ) (c : ℝ) (q : Θ) (s : ℝ) :
    geodesicOpticalDepth I R (fun z ↦ c * atten z) q s =
      c * geodesicOpticalDepth I R atten q s := by
  rw [geodesicOpticalDepth_apply, geodesicOpticalDepth_apply]
  exact integral_const_mul c _

/-- Linear scaling of optical depth for scaled isotropic attenuations `x ↦ c * a x`. -/
theorem geodesicOpticalDepth_isotropicAttenuation_const_mul (R : GeodesicRayBundle I M Θ)
    (a : M → ℝ) (c : ℝ) (q : Θ) (s : ℝ) :
    geodesicOpticalDepth I R (isotropicAttenuation I (fun x ↦ c * a x)) q s =
      c * geodesicOpticalDepth I R (isotropicAttenuation I a) q s := by
  rw [isotropicAttenuation_const_mul, geodesicOpticalDepth_const_mul]

/-- Power-law `(m - 1)` scaling of optical depth for `x ↦ (m - 1) * a x`. -/
theorem geodesicOpticalDepth_isotropicAttenuation_sub_one_mul (R : GeodesicRayBundle I M Θ)
    (a : M → ℝ) (m : ℝ) (q : Θ) (s : ℝ) :
    geodesicOpticalDepth I R (isotropicAttenuation I (fun x ↦ (m - 1) * a x)) q s =
      (m - 1) * geodesicOpticalDepth I R (isotropicAttenuation I a) q s :=
  geodesicOpticalDepth_isotropicAttenuation_const_mul I R a (m - 1) q s

/-- Operator identity `I_{ω_{c a}} = I_{c ω_a}` for real scalar multiples of isotropic lifts. -/
theorem attenuatedXRayTransform_isotropicAttenuation_const_mul (R : GeodesicRayBundle I M Θ)
    (a : M → ℝ) (c : ℝ) (S : M → ℝ) (q : Θ) :
    attenuatedXRayTransform I R (isotropicAttenuation I (fun x ↦ c * a x)) S q =
      attenuatedXRayTransform I R (fun z ↦ c * isotropicAttenuation I a z) S q := by
  rw [isotropicAttenuation_const_mul]

/-- Operator identity `I_{ω_{(m - 1)a}} = I_{(m - 1) ω_a}` for `(m - 1)`-power-law multiples. -/
theorem attenuatedXRayTransform_isotropicAttenuation_sub_one_mul (R : GeodesicRayBundle I M Θ)
    (a : M → ℝ) (m : ℝ) (S : M → ℝ) (q : Θ) :
    attenuatedXRayTransform I R (isotropicAttenuation I (fun x ↦ (m - 1) * a x)) S q =
      attenuatedXRayTransform I R (fun z ↦ (m - 1) * isotropicAttenuation I a z) S q := by
  rw [isotropicAttenuation_sub_one_mul]

end IsotropicOperators

section IsotropicSmoothness
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- Scalar multiplication `c • a` preserves `C^∞` smoothness of scalar functions `a : M → ℝ`. -/
theorem contMDiff_const_smul_scalar {a : M → ℝ} (ha : ContMDiff I 𝓘(ℝ, ℝ) ∞ a) (c : ℝ) :
    ContMDiff I 𝓘(ℝ, ℝ) ∞ (c • a) :=
  (contMDiff_const (I' := 𝓘(ℝ, ℝ)) (c := c)).smul ha

/-- Power-law shifted multiplication `(m - 1) • a` preserves `C^∞` smoothness on `M`. -/
theorem contMDiff_sub_one_smul_scalar {a : M → ℝ} (ha : ContMDiff I 𝓘(ℝ, ℝ) ∞ a) (m : ℝ) :
    ContMDiff I 𝓘(ℝ, ℝ) ∞ ((m - 1) • a) :=
  contMDiff_const_smul_scalar ha (m - 1)

variable [IsManifold I ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  {D : RiemannianBoundaryDomain M}

/-- For `a ∈ C^∞(M; ℝ)` and `c : ℝ`, `isotropicAttenuation I (fun x ↦ c * a x)` is a smooth
unit-sphere attenuation on `D`. -/
theorem IsSmoothSphereAttenuation.isotropicAttenuation_const_mul {a : M → ℝ}
    (ha : ContMDiff I 𝓘(ℝ, ℝ) ∞ a) (c : ℝ) :
    IsSmoothSphereAttenuation I D
      (PaperLib.Geometry.Integral.GeodesicXRayTransform.isotropicAttenuation I
        (fun x ↦ c * a x)) :=
  IsSmoothSphereAttenuation.isotropicAttenuation ((contMDiff_const (c := c)).mul ha)

/-- For `a ∈ C^∞(M; ℝ)` and `m : ℝ`, `isotropicAttenuation I (fun x ↦ (m - 1) * a x)` is a smooth
unit-sphere attenuation on `D`. -/
theorem IsSmoothSphereAttenuation.isotropicAttenuation_sub_one_mul {a : M → ℝ}
    (ha : ContMDiff I 𝓘(ℝ, ℝ) ∞ a) (m : ℝ) :
    IsSmoothSphereAttenuation I D
      (PaperLib.Geometry.Integral.GeodesicXRayTransform.isotropicAttenuation I
        (fun x ↦ (m - 1) * a x)) :=
  IsSmoothSphereAttenuation.isotropicAttenuation_const_mul ha (m - 1)

end IsotropicSmoothness

/-! ### Exact-Differential Potential Attenuations -/

section PotentialAttenuationDef
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- The **exact-differential (potential) attenuation** `(δψ)(z) = dψ_{z.proj}(z.2)` on
`TangentBundle I M` associated with a scalar potential `ψ : M → ℝ`. -/
@[expose] def potentialAttenuation (ψ : M → ℝ) (z : TangentBundle I M) : ℝ :=
  mvfderiv I ψ z.proj z.2

/-- Evaluation formula for `potentialAttenuation`. -/
@[simp, grind =]
theorem potentialAttenuation_apply (ψ : M → ℝ) (z : TangentBundle I M) :
    potentialAttenuation I ψ z = mvfderiv I ψ z.proj z.2 := rfl

/-- Constant potentials have identically zero `potentialAttenuation`. -/
@[simp]
theorem potentialAttenuation_const (c₀ : ℝ) :
    potentialAttenuation I (fun _ : M ↦ c₀) = 0 := by
  ext z
  simp [mvfderiv_const]

/-- The zero potential `0 : M → ℝ` has zero `potentialAttenuation`. -/
@[simp]
theorem potentialAttenuation_zero :
    potentialAttenuation I (0 : M → ℝ) = 0 :=
  potentialAttenuation_const I 0

/-- Pointwise additivity of `potentialAttenuation` at points where `ψ₁` and `ψ₂` are
differentiable. -/
theorem potentialAttenuation_add {ψ₁ ψ₂ : M → ℝ} {z : TangentBundle I M}
    (hψ₁ : MDifferentiableAt I 𝓘(ℝ, ℝ) ψ₁ z.proj)
    (hψ₂ : MDifferentiableAt I 𝓘(ℝ, ℝ) ψ₂ z.proj) :
    potentialAttenuation I (ψ₁ + ψ₂) z =
      potentialAttenuation I ψ₁ z + potentialAttenuation I ψ₂ z := by
  simp [mvfderiv_add hψ₁ hψ₂]

/-- Global additivity `δ(ψ₁ + ψ₂) = δψ₁ + δψ₂` for differentiable potentials on `M`. -/
theorem potentialAttenuation_add_fn {ψ₁ ψ₂ : M → ℝ}
    (hψ₁ : MDifferentiable I 𝓘(ℝ, ℝ) ψ₁) (hψ₂ : MDifferentiable I 𝓘(ℝ, ℝ) ψ₂) :
    potentialAttenuation I (ψ₁ + ψ₂) = potentialAttenuation I ψ₁ + potentialAttenuation I ψ₂ := by
  ext z
  exact potentialAttenuation_add I (hψ₁ z.proj) (hψ₂ z.proj)

/-- Negation equivariance `δ(-ψ) = -δψ` of `potentialAttenuation`. -/
@[simp]
theorem potentialAttenuation_neg (ψ : M → ℝ) :
    potentialAttenuation I (-ψ) = -potentialAttenuation I ψ := by
  ext z
  simp [mvfderiv_neg]

/-- Scalar-multiple equivariance `δ(c • ψ) = c • δψ` of `potentialAttenuation`. -/
@[simp]
theorem potentialAttenuation_smul (c : ℝ) (ψ : M → ℝ) :
    potentialAttenuation I (c • ψ) = c • potentialAttenuation I ψ := by
  ext z
  simp [TauCeti.mvfderiv_const_smul_field]

/-- Real constant-multiple equivariance `δ(x ↦ c * ψ x) = z ↦ c * δψ z`. -/
theorem potentialAttenuation_const_mul (c : ℝ) (ψ : M → ℝ) :
    potentialAttenuation I (fun x ↦ c * ψ x) = fun z ↦ c * potentialAttenuation I ψ z :=
  potentialAttenuation_smul I c ψ

/-- Power-law `(m - 1)` constant-multiple equivariance `δ(x ↦ (m - 1) * ψ x) = (m - 1) δψ`. -/
theorem potentialAttenuation_sub_one_mul (m : ℝ) (ψ : M → ℝ) :
    potentialAttenuation I (fun x ↦ (m - 1) * ψ x) =
      fun z ↦ (m - 1) * potentialAttenuation I ψ z :=
  potentialAttenuation_const_mul I (m - 1) ψ

/-- For every `C^1` potential `ψ : M → ℝ` on a `C^1` manifold, `potentialAttenuation I ψ` is
continuous on `TangentBundle I M`. -/
theorem continuous_potentialAttenuation_of_contMDiff_one [IsManifold I 1 M] {ψ : M → ℝ}
    (hψ : ContMDiff I 𝓘(ℝ, ℝ) 1 ψ) :
    Continuous (potentialAttenuation I ψ) :=
  (hψ.contMDiff_mvfderiv_apply (m := 0) (by simp)).continuous

end PotentialAttenuationDef

section PotentialAttenuationModelSpace
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- On a normed vector space `E`, `potentialAttenuation 𝓘(ℝ, E) ψ z` evaluates the Fréchet
derivative `fderiv ℝ ψ z.proj` on `NormedSpace.fromTangentSpace z.proj z.2`. -/
theorem potentialAttenuation_model_space (ψ : E → ℝ) (z : TangentBundle 𝓘(ℝ, E) E) :
    potentialAttenuation 𝓘(ℝ, E) ψ z =
      fderiv ℝ ψ z.proj (NormedSpace.fromTangentSpace z.proj z.2) := by
  rw [potentialAttenuation_apply, mvfderiv_eq_fderiv, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe]

/-- On a real inner product space `V`, the potential attenuation of `shiftedNormSq x₀ c` is
`2 * ⟪z.proj - x₀, NormedSpace.fromTangentSpace z.proj z.2⟫_ℝ`. -/
theorem potentialAttenuation_shiftedNormSq {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] (x₀ : V) (c : ℝ) (z : TangentBundle 𝓘(ℝ, V) V) :
    potentialAttenuation 𝓘(ℝ, V) (shiftedNormSq x₀ c) z =
      2 * ⟪z.proj - x₀, NormedSpace.fromTangentSpace z.proj z.2⟫_ℝ := by
  rw [potentialAttenuation_apply, mvfderiv_shiftedNormSq_apply]

end PotentialAttenuationModelSpace

section PotentialAttenuationRiemannian
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- **Riemannian gradient representation of `potentialAttenuation`.** On a `C^1` Riemannian
manifold, `potentialAttenuation I ψ z = ⟪mgradient I ψ z.proj, z.2⟫_ℝ`. -/
theorem potentialAttenuation_eq_inner_mgradient [IsManifold I 1 M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)] (ψ : M → ℝ) (z : TangentBundle I M) :
    potentialAttenuation I ψ z = ⟪mgradient I ψ z.proj, z.2⟫_ℝ :=
  (inner_mgradient z.2).symm

/-- **Smoothness of `potentialAttenuation`.** On a smooth Riemannian manifold, if `ψ ∈ C^∞(M; ℝ)`,
then `potentialAttenuation I ψ` is `C^∞` on `TangentBundle I M` via the metric pairing of
`mgradient I ψ` with fiber vectors. -/
theorem contMDiff_potentialAttenuation [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    {ψ : M → ℝ} (hψ : ContMDiff I 𝓘(ℝ, ℝ) ∞ ψ) :
    ContMDiff I.tangent 𝓘(ℝ, ℝ) ∞ (potentialAttenuation I ψ) := by
  let _ : IsManifold I ((∞ : ℕ∞ω) + 1) M := by
    simpa using (inferInstance : IsManifold I ∞ M)
  have hgrad : ContMDiff I I.tangent ∞
      (fun x : M ↦ (⟨x, mgradient I ψ x⟩ : TangentBundle I M)) :=
    contMDiff_mgradient (I := I) (n := ∞) (by simpa using hψ)
  have hgrad_tb : ContMDiff (I.prod 𝓘(ℝ, E)) (I.prod 𝓘(ℝ, E)) ∞
      (fun z : TangentBundle I M ↦
        TotalSpace.mk' E (E := TangentSpace I) z.proj (mgradient I ψ z.proj)) :=
    hgrad.comp (Bundle.contMDiff_proj (n := ∞) (IB := I) (F := E) (TangentSpace I))
  have hid : ContMDiff (I.prod 𝓘(ℝ, E)) (I.prod 𝓘(ℝ, E)) ∞
      (fun z : TangentBundle I M ↦ TotalSpace.mk' E (E := TangentSpace I) z.proj z.2) :=
    contMDiff_id.congr fun z ↦ (TotalSpace.eta z).symm
  have hinner : ContMDiff (I.prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞
      (fun z : TangentBundle I M ↦ ⟪mgradient I ψ z.proj, z.2⟫_ℝ) :=
    ContMDiff.inner_bundle (E := fun x : M ↦ TangentSpace I x) hgrad_tb hid
  exact hinner.congr fun z ↦ potentialAttenuation_eq_inner_mgradient I ψ z

/-- For `ψ ∈ C^∞(M; ℝ)` on a smooth Riemannian manifold, `potentialAttenuation I ψ` restricts to a
smooth unit-sphere attenuation on `D.unitSphereSet I`. -/
theorem IsSmoothSphereAttenuation.potentialAttenuation [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    {D : RiemannianBoundaryDomain M} {ψ : M → ℝ} (hψ : ContMDiff I 𝓘(ℝ, ℝ) ∞ ψ) :
    IsSmoothSphereAttenuation I D
      (PaperLib.Geometry.Integral.GeodesicXRayTransform.potentialAttenuation I ψ) :=
  (contMDiff_potentialAttenuation I hψ).contMDiffOn

end PotentialAttenuationRiemannian

/-! ### Fundamental Theorem of Calculus Along Geodesic Chords & Coboundary Intertwining -/

section ChordCalculus
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [MeasurableSpace M] [IsManifold I 2 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
  {Θ : Type*} [MeasurableSpace Θ]

/-- **Fundamental theorem of calculus for `potentialAttenuation` along geodesic chords.**
For every `C^1` potential `ψ : M → ℝ`, every active ray `q ∈ R.activeInwardSet`, and every
arclength parameter `s ∈ [0, R.exitTime q]`,
`geodesicOpticalDepth I R (potentialAttenuation I ψ) q s = ψ (R.geodesic q s) - ψ (R.geodesic q 0)`.
-/
theorem geodesicOpticalDepth_potentialAttenuation {R : GeodesicRayBundle I M Θ}
    (hR : IsBoundaryGeodesicRayBundle R) {ψ : M → ℝ} (hψ : ContMDiff I 𝓘(ℝ, ℝ) 1 ψ)
    {q : Θ} (hq : q ∈ R.activeInwardSet) {s : ℝ} (hs : s ∈ Icc 0 (R.exitTime q)) :
    geodesicOpticalDepth I R (potentialAttenuation I ψ) q s =
      ψ (R.geodesic q s) - ψ (R.geodesic q 0) := by
  let _ : IsManifold I 1 M := IsManifold.of_le (n := 2) one_le_two
  rcases eq_or_lt_of_le hs.1 with rfl | _
  · rw [geodesicOpticalDepth_apply, Ioc_self, Measure.restrict_empty, integral_zero_measure,
      sub_self]
  · obtain ⟨hpos, _, hgeo, _, _⟩ := hR.active_spec hq
    let T := R.exitTime q
    let γ := R.geodesic q
    let f' : ℝ → ℝ := fun r ↦
      potentialAttenuation I ψ (curveVelocityLiftWithin I γ (Icc 0 T) r)
    have hf'_cont : ContinuousOn f' (Icc 0 s) :=
      ((continuous_potentialAttenuation_of_contMDiff_one I hψ).comp_continuousOn
        (ContMDiffOn.continuousOn_curveVelocityLiftWithin
          (hgeo.isGeodesicCurveOn.contMDiffOn.of_le one_le_two)
          (uniqueDiffOn_Icc hpos).uniqueMDiffOn)).mono (Icc_subset_Icc_right hs.2)
    have hf_cont : ContinuousOn (ψ ∘ γ) (Icc 0 s) :=
      hψ.continuous.comp_continuousOn
        (hgeo.isGeodesicCurveOn.continuousOn.mono (Icc_subset_Icc_right hs.2))
    have hderiv : ∀ r ∈ Ioo 0 s, HasDerivAt (ψ ∘ γ) (f' r) r := by
      intro r hr
      have hrT : r ∈ Icc 0 T := ⟨hr.1.le, hr.2.le.trans hs.2⟩
      have hnhds : Icc 0 T ∈ 𝓝 r := Icc_mem_nhds hr.1 (hr.2.trans_le hs.2)
      have hγ_diff : MDifferentiableAt 𝓘(ℝ, ℝ) I γ r :=
        (hgeo.isGeodesicCurveOn.mdifferentiableOn r hrT).mdifferentiableAt hnhds
      have hψ_diff : MDifferentiableAt I 𝓘(ℝ, ℝ) ψ (γ r) :=
        (hψ (γ r)).mdifferentiableAt one_ne_zero
      have hd := hasDerivAt_comp_curve hψ_diff (hasMFDerivAt_curveVelocity hγ_diff)
      refine hd.congr_deriv ?_
      dsimp only [f']
      rw [potentialAttenuation_apply, curveVelocityLiftWithin_proj, curveVelocityLiftWithin_snd,
        curveVelocityWithin_of_mem_nhds hnhds]
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hs.1 hf_cont hderiv
      (hf'_cont.intervalIntegrable_of_Icc hs.1)
    rw [intervalIntegral.integral_of_le hs.1, ← setIntegral_congr_set Ioo_ae_eq_Ioc] at hftc
    change ∫ r in Ioo 0 s, f' r = ψ (R.geodesic q s) - ψ (R.geodesic q 0) at hftc
    rw [geodesicOpticalDepth_apply, ← setIntegral_congr_set Ioo_ae_eq_Ioc, ← hftc]
    refine setIntegral_congr_fun measurableSet_Ioo fun r hr ↦ ?_
    dsimp only [f']
    rw [potentialAttenuation_apply, potentialAttenuation_apply, curveVelocityLiftWithin_proj,
      curveVelocityLiftWithin_snd,
      curveVelocityWithin_of_mem_nhds (Icc_mem_nhds hr.1 (hr.2.trans_le hs.2))]

/-- **Full-chord vanishing of potential optical depth for boundary-zero potentials.**
If `ψ` vanishes on `R.domain.boundarySet` and `R.geodesic q 0 ∈ R.domain.boundarySet`, then the
optical depth of `potentialAttenuation I ψ` over the full chord `[0, R.exitTime q]` vanishes. -/
theorem geodesicOpticalDepth_potentialAttenuation_exitTime_eq_zero {R : GeodesicRayBundle I M Θ}
    (hR : IsBoundaryGeodesicRayBundle R) {ψ : M → ℝ} (hψ : ContMDiff I 𝓘(ℝ, ℝ) 1 ψ)
    (hbdy : EqOn ψ 0 R.domain.boundarySet) {q : Θ} (hq : q ∈ R.activeInwardSet)
    (hq0 : R.geodesic q 0 ∈ R.domain.boundarySet) :
    geodesicOpticalDepth I R (potentialAttenuation I ψ) q (R.exitTime q) = 0 := by
  obtain ⟨hpos, _, _, _, hqT⟩ := hR.active_spec hq
  have hT0 : ψ (R.geodesic q (R.exitTime q)) = 0 := hbdy hqT
  have h00 : ψ (R.geodesic q 0) = 0 := hbdy hq0
  rw [geodesicOpticalDepth_potentialAttenuation hR hψ hq ⟨hpos.le, le_rfl⟩, hT0, h00, sub_self]

/-- **Coboundary optical-depth shift.** Shifting a continuous sphere attenuation `atten` by an
exact potential attenuation `potentialAttenuation I ψ` shifts optical depth along active chords by
`ψ (R.geodesic q s) - ψ (R.geodesic q 0)`. -/
theorem geodesicOpticalDepth_add_potentialAttenuation {R : GeodesicRayBundle I M Θ}
    (hR : IsBoundaryGeodesicRayBundle R) {atten : TangentBundle I M → ℝ}
    (hatten : ContinuousOn atten (R.domain.unitSphereSet I))
    {ψ : M → ℝ} (hψ : ContMDiff I 𝓘(ℝ, ℝ) 1 ψ)
    {q : Θ} (hq : q ∈ R.activeInwardSet) {s : ℝ} (hs : s ∈ Icc 0 (R.exitTime q)) :
    geodesicOpticalDepth I R (atten + potentialAttenuation I ψ) q s =
      geodesicOpticalDepth I R atten q s + ψ (R.geodesic q s) - ψ (R.geodesic q 0) := by
  let _ : IsManifold I 1 M := IsManifold.of_le (n := 2) one_le_two
  have hint₁ := integrableOn_chord_of_continuousOn_unitSphere hR hatten hq hs
  have hint₂ := integrableOn_chord_of_continuousOn_unitSphere hR
    (continuous_potentialAttenuation_of_contMDiff_one I hψ).continuousOn hq hs
  rw [geodesicOpticalDepth_apply]
  simp_rw [Pi.add_apply]
  rw [integral_add hint₁ hint₂, ← geodesicOpticalDepth_apply, ← geodesicOpticalDepth_apply,
    geodesicOpticalDepth_potentialAttenuation hR hψ hq hs, add_sub_assoc]

/-- **Coboundary intertwining identity for the attenuated geodesic X-ray transform.**
For every continuous sphere attenuation `atten`, every `C^1` potential `ψ`, every active ray
`q ∈ R.activeInwardSet`, and every source `S : M → ℝ`,
`I_{atten + δψ} S (q) = exp(ψ(γ_q(0))) * I_atten (exp(-ψ) * S) (q)`. -/
theorem attenuatedXRayTransform_add_potentialAttenuation {R : GeodesicRayBundle I M Θ}
    (hR : IsBoundaryGeodesicRayBundle R) {atten : TangentBundle I M → ℝ}
    (hatten : ContinuousOn atten (R.domain.unitSphereSet I))
    {ψ : M → ℝ} (hψ : ContMDiff I 𝓘(ℝ, ℝ) 1 ψ)
    (S : M → ℝ) {q : Θ} (hq : q ∈ R.activeInwardSet) :
    attenuatedXRayTransform I R (atten + potentialAttenuation I ψ) S q =
      Real.exp (ψ (R.geodesic q 0)) *
        attenuatedXRayTransform I R atten (fun x ↦ Real.exp (-ψ x) * S x) q := by
  rw [attenuatedXRayTransform_apply, attenuatedXRayTransform_apply, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
  rw [geodesicOpticalDepth_add_potentialAttenuation hR hatten hψ hq (Ioc_subset_Icc_self hs)]
  have hexp :
      -(geodesicOpticalDepth I R atten q s + ψ (R.geodesic q s) - ψ (R.geodesic q 0)) =
        ψ (R.geodesic q 0) + (-geodesicOpticalDepth I R atten q s + -ψ (R.geodesic q s)) := by
    ring
  rw [hexp, Real.exp_add, Real.exp_add]
  ring

/-- **Intertwining of pure potential-attenuated and unattenuated geodesic X-ray transforms.** -/
theorem attenuatedXRayTransform_potentialAttenuation {R : GeodesicRayBundle I M Θ}
    (hR : IsBoundaryGeodesicRayBundle R) {ψ : M → ℝ} (hψ : ContMDiff I 𝓘(ℝ, ℝ) 1 ψ)
    (S : M → ℝ) {q : Θ} (hq : q ∈ R.activeInwardSet) :
    attenuatedXRayTransform I R (potentialAttenuation I ψ) S q =
      Real.exp (ψ (R.geodesic q 0)) *
        attenuatedXRayTransform I R 0 (fun x ↦ Real.exp (-ψ x) * S x) q := by
  simpa only [zero_add] using
    attenuatedXRayTransform_add_potentialAttenuation hR (atten := 0) continuousOn_const hψ S hq

end ChordCalculus

/-! ### Exponential Gauge Equivalence on Santaló Bundles -/

section GaugeEquivalence
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [MeasurableSpace M]
  [SecondCountableTopology M] [BorelSpace M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  {Θ : Type*} [MeasurableSpace Θ]

/-- On a Santaló geodesic ray bundle, multiplying an `L^∞` source `S` by `exp(-ψ)` for a continuous
potential `ψ` preserves `MemLp · ⊤ R.baseMeasure`. -/
theorem memLp_top_exp_neg_mul {R : GeodesicRayBundle I M Θ} (hR : IsSantaloRayBundle R)
    {ψ : M → ℝ} (hψ : Continuous ψ) {S : M → ℝ} (hS : MemLp S ⊤ R.baseMeasure) :
    MemLp (fun x ↦ Real.exp (-ψ x) * S x) ⊤ R.baseMeasure := by
  have hexp_cont : Continuous (fun x : M ↦ Real.exp (-ψ x)) :=
    Real.continuous_exp.comp hψ.neg
  obtain ⟨C, hC⟩ :=
    hR.isStrictConvexBoundaryDomain.isCompact_closureSet.exists_bound_of_continuousOn
      hexp_cont.continuousOn
  have hae_mem : ∀ᵐ x ∂R.baseMeasure, x ∈ R.domain.closureSet :=
    ae_iff.mpr (measure_mono_null (compl_subset_compl.mpr R.domain.interiorSet_subset_closureSet)
      hR.baseMeasure_compl_interiorSet)
  refine hS.of_le_mul (c := C) (hexp_cont.aestronglyMeasurable.mul hS.aestronglyMeasurable) ?_
  filter_upwards [hae_mem] with x hx
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (hC x hx) (norm_nonneg _)

/-- On a Santaló geodesic ray bundle, multiplication by `x ↦ Real.exp (-ψ x)` for `ψ ∈ C^1(M; ℝ)`
preserves `MemLp · ⊤ R.baseMeasure` in both directions. -/
theorem memLp_top_exp_neg_mul_iff {R : GeodesicRayBundle I M Θ} (hR : IsSantaloRayBundle R)
    {ψ : M → ℝ} (hψ : ContMDiff I 𝓘(ℝ, ℝ) 1 ψ) {S : M → ℝ} :
    MemLp (fun x ↦ Real.exp (-ψ x) * S x) ⊤ R.baseMeasure ↔ MemLp S ⊤ R.baseMeasure := by
  refine ⟨fun h ↦ ?_, memLp_top_exp_neg_mul hR hψ.continuous⟩
  have hback := memLp_top_exp_neg_mul hR hψ.neg.continuous h
  have heq : (fun x ↦ Real.exp (- -ψ x) * (Real.exp (-ψ x) * S x)) = S := by
    ext x
    rw [neg_neg, ← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
  rwa [heq] at hback

/-- Explicit **`L^∞` exponential gauge equivalence** `S ↦ exp(-ψ) * S` on
`{S : M → ℝ // MemLp S ⊤ R.baseMeasure}` for a `C^1` potential `ψ` on a Santaló ray bundle, with
explicit inverse `S ↦ exp(ψ) * S`. -/
@[expose] def expGaugeEquiv {R : GeodesicRayBundle I M Θ} (hR : IsSantaloRayBundle R)
    {ψ : M → ℝ} (hψ : ContMDiff I 𝓘(ℝ, ℝ) 1 ψ) :
    {S : M → ℝ // MemLp S ⊤ R.baseMeasure} ≃ {S : M → ℝ // MemLp S ⊤ R.baseMeasure} where
  toFun S := ⟨fun x ↦ Real.exp (-ψ x) * S.1 x, memLp_top_exp_neg_mul hR hψ.continuous S.2⟩
  invFun S := ⟨fun x ↦ Real.exp (ψ x) * S.1 x, by
    simpa only [neg_neg] using memLp_top_exp_neg_mul hR hψ.neg.continuous S.2⟩
  left_inv S := by
    ext x
    simp [← mul_assoc, ← Real.exp_add]
  right_inv S := by
    ext x
    simp [← mul_assoc, ← Real.exp_add]

@[simp, grind =]
theorem expGaugeEquiv_apply {R : GeodesicRayBundle I M Θ} (hR : IsSantaloRayBundle R)
    {ψ : M → ℝ} (hψ : ContMDiff I 𝓘(ℝ, ℝ) 1 ψ)
    (S : {S : M → ℝ // MemLp S ⊤ R.baseMeasure}) (x : M) :
    (expGaugeEquiv hR hψ S).1 x = Real.exp (-ψ x) * S.1 x := rfl

@[simp, grind =]
theorem expGaugeEquiv_symm_apply {R : GeodesicRayBundle I M Θ} (hR : IsSantaloRayBundle R)
    {ψ : M → ℝ} (hψ : ContMDiff I 𝓘(ℝ, ℝ) 1 ψ)
    (S : {S : M → ℝ // MemLp S ⊤ R.baseMeasure}) (x : M) :
    ((expGaugeEquiv hR hψ).symm S).1 x = Real.exp (ψ x) * S.1 x := rfl

private lemma attenuatedXRayTransform_add_potentialAttenuation_ae_zero_iff
    {R : GeodesicRayBundle I M Θ} (hR : IsSantaloRayBundle R)
    {atten : TangentBundle I M → ℝ} (hatten : ContinuousOn atten (R.domain.unitSphereSet I))
    {ψ : M → ℝ} (hψ : ContMDiff I 𝓘(ℝ, ℝ) 1 ψ) (S : M → ℝ) :
    (attenuatedXRayTransform I R (atten + potentialAttenuation I ψ) S =ᵐ[R.inwardMeasure] 0) ↔
      (attenuatedXRayTransform I R atten (fun x ↦ Real.exp (-ψ x) * S x)
        =ᵐ[R.inwardMeasure] 0) := by
  have hae_act : ∀ᵐ q ∂R.inwardMeasure, q ∈ R.activeInwardSet :=
    ae_iff.mpr hR.inwardMeasure_compl_activeInwardSet
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · filter_upwards [hae_act, h] with q hq hq0
    change attenuatedXRayTransform I R (atten + potentialAttenuation I ψ) S q = 0 at hq0
    rw [attenuatedXRayTransform_add_potentialAttenuation
      hR.isBoundaryGeodesicRayBundle hatten hψ S hq] at hq0
    exact (mul_eq_zero.mp hq0).resolve_left (Real.exp_ne_zero _)
  · filter_upwards [hae_act, h] with q hq hq0
    change attenuatedXRayTransform I R atten (fun x ↦ Real.exp (-ψ x) * S x) q = 0 at hq0
    change attenuatedXRayTransform I R (atten + potentialAttenuation I ψ) S q = 0
    rw [attenuatedXRayTransform_add_potentialAttenuation
      hR.isBoundaryGeodesicRayBundle hatten hψ S hq, hq0, mul_zero]

/-- **Gauge invariance of `L^∞` injectivity under exact-potential shifts.**
On a Santaló geodesic ray bundle, for every continuous sphere attenuation `atten` and `C^1`
potential `ψ`, `I_{atten + δψ}` is injective on `L^∞(R.baseMeasure)` if and only if `I_atten` is
injective on `L^∞(R.baseMeasure)`. -/
theorem isAttenuatedXRayInjective_add_potentialAttenuation_iff {R : GeodesicRayBundle I M Θ}
    (hR : IsSantaloRayBundle R) {atten : TangentBundle I M → ℝ}
    (hatten : ContinuousOn atten (R.domain.unitSphereSet I))
    {ψ : M → ℝ} (hψ : ContMDiff I 𝓘(ℝ, ℝ) 1 ψ) :
    IsAttenuatedXRayInjective I R (atten + potentialAttenuation I ψ) ↔
      IsAttenuatedXRayInjective I R atten := by
  have himp {a : TangentBundle I M → ℝ} (ha : ContinuousOn a (R.domain.unitSphereSet I))
      {φ : M → ℝ} (hφ : ContMDiff I 𝓘(ℝ, ℝ) 1 φ) (hinj : IsAttenuatedXRayInjective I R a) :
      IsAttenuatedXRayInjective I R (a + potentialAttenuation I φ) := by
    rw [isAttenuatedXRayInjective_iff] at hinj ⊢
    intro S hS hker
    rw [attenuatedXRayTransform_add_potentialAttenuation_ae_zero_iff hR ha hφ] at hker
    filter_upwards [hinj _ ((memLp_top_exp_neg_mul_iff hR hφ).mpr hS) hker] with x hx
    exact (mul_eq_zero.mp hx).resolve_left (Real.exp_ne_zero _)
  refine ⟨fun hinj ↦ ?_, himp hatten hψ⟩
  have hcont := hatten.add (continuous_potentialAttenuation_of_contMDiff_one I hψ).continuousOn
  simpa only [potentialAttenuation_neg, add_neg_cancel_right] using
    himp hcont (φ := -ψ) hψ.neg hinj

/-- **Equivalence of `L^∞` injectivity of `I_{δψ}` and unattenuated injectivity `I_0`.** -/
theorem isAttenuatedXRayInjective_potentialAttenuation_iff {R : GeodesicRayBundle I M Θ}
    (hR : IsSantaloRayBundle R) {ψ : M → ℝ} (hψ : ContMDiff I 𝓘(ℝ, ℝ) 1 ψ) :
    IsAttenuatedXRayInjective I R (potentialAttenuation I ψ) ↔
      IsAttenuatedXRayInjective I R 0 := by
  simpa only [zero_add] using
    isAttenuatedXRayInjective_add_potentialAttenuation_iff hR (atten := 0) continuousOn_const hψ

/-- **Gauge invariance of microlocal kernel smoothness under smooth exact-potential shifts.**
On a Santaló geodesic ray bundle, for every continuous sphere attenuation `atten` and smooth
potential `ψ ∈ C^∞(M; ℝ)`, `I_{atten + δψ}` has microlocal kernel smoothness on `L^∞` if and only
if `I_atten` has microlocal kernel smoothness on `L^∞`. -/
theorem hasSmoothAttenuatedXRayKernel_add_potentialAttenuation_iff {R : GeodesicRayBundle I M Θ}
    (hR : IsSantaloRayBundle R) {atten : TangentBundle I M → ℝ}
    (hatten : ContinuousOn atten (R.domain.unitSphereSet I))
    {ψ : M → ℝ} (hψ : ContMDiff I 𝓘(ℝ, ℝ) ∞ ψ) :
    HasSmoothAttenuatedXRayKernel I R (atten + potentialAttenuation I ψ) ↔
      HasSmoothAttenuatedXRayKernel I R atten := by
  have himp {a : TangentBundle I M → ℝ} (ha : ContinuousOn a (R.domain.unitSphereSet I))
      {φ : M → ℝ} (hφ : ContMDiff I 𝓘(ℝ, ℝ) ∞ φ)
      (hsm : HasSmoothAttenuatedXRayKernel I R a) :
      HasSmoothAttenuatedXRayKernel I R (a + potentialAttenuation I φ) := by
    have hφ1 : ContMDiff I 𝓘(ℝ, ℝ) 1 φ := hφ.of_le (by simp)
    rw [hasSmoothAttenuatedXRayKernel_iff] at hsm ⊢
    intro S hS hker
    rw [attenuatedXRayTransform_add_potentialAttenuation_ae_zero_iff hR ha hφ1] at hker
    obtain ⟨S₀, hS₀_sm, hS₀_ae⟩ := hsm _ ((memLp_top_exp_neg_mul_iff hR hφ1).mpr hS) hker
    refine ⟨fun x ↦ Real.exp (φ x) * S₀ x, (Real.contDiff_exp.comp_contMDiff hφ).mul hS₀_sm, ?_⟩
    filter_upwards [hS₀_ae] with x hx
    change Real.exp (-φ x) * S x = S₀ x at hx
    rw [← hx, ← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
  refine ⟨fun hsm ↦ ?_, himp hatten hψ⟩
  have hcont := hatten.add
    (continuous_potentialAttenuation_of_contMDiff_one I (hψ.of_le (by simp))).continuousOn
  simpa only [potentialAttenuation_neg, add_neg_cancel_right] using
    himp hcont (φ := -ψ) hψ.neg hsm

/-- **Equivalence of microlocal kernel smoothness of `I_{δψ}` and `I_0` for `ψ ∈ C^∞(M; ℝ)`.** -/
theorem hasSmoothAttenuatedXRayKernel_potentialAttenuation_iff {R : GeodesicRayBundle I M Θ}
    (hR : IsSantaloRayBundle R) {ψ : M → ℝ} (hψ : ContMDiff I 𝓘(ℝ, ℝ) ∞ ψ) :
    HasSmoothAttenuatedXRayKernel I R (potentialAttenuation I ψ) ↔
      HasSmoothAttenuatedXRayKernel I R 0 := by
  simpa only [zero_add] using
    hasSmoothAttenuatedXRayKernel_add_potentialAttenuation_iff hR (atten := 0) continuousOn_const hψ

end GaugeEquivalence

/-! ### Non-Vacuity and Anisotropy Witnesses on the Euclidean Plane -/

section Witnesses

/-- Non-vacuity and anisotropy witnesses for `potentialAttenuation` on `EuclideanSpace ℝ (Fin 2)`:
for `ψ₊(x) = 2⁻¹ * ‖x‖ ^ 2`, `potentialAttenuation 𝓘(ℝ, V) ψ₊ ⟨x, v⟩ = ⟪x, v⟫_ℝ` is a smooth
unit-sphere attenuation on `euclideanBallDomain 0 1` that takes opposite nonzero values `1 / 2` and
`-1 / 2` at `x = (1 / 2, 0)` in unit directions `±(1, 0)` (hence is genuinely anisotropic and
nonzero), whereas constant potentials have identically zero `potentialAttenuation`. -/
theorem exists_potentialAttenuation_nonzero_and_zero_euclidean2 :
    let V := EuclideanSpace ℝ (Fin 2)
    let ψPos : V → ℝ := fun x ↦ (2⁻¹ : ℝ) * ‖x‖ ^ 2
    let e₀ : V := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
    let x₀ : V := (2⁻¹ : ℝ) • e₀
    let zPos : TangentBundle 𝓘(ℝ, V) V := ⟨x₀, (NormedSpace.fromTangentSpace x₀).symm e₀⟩
    let zNeg : TangentBundle 𝓘(ℝ, V) V := ⟨x₀, (NormedSpace.fromTangentSpace x₀).symm (-e₀)⟩
    (∀ x : V, ∀ v : TangentSpace 𝓘(ℝ, V) x,
      potentialAttenuation 𝓘(ℝ, V) ψPos ⟨x, v⟩ = ⟪x, NormedSpace.fromTangentSpace x v⟫_ℝ) ∧
    IsSmoothSphereAttenuation 𝓘(ℝ, V) (euclideanBallDomain (0 : V) 1)
      (potentialAttenuation 𝓘(ℝ, V) ψPos) ∧
    zPos ∈ (euclideanBallDomain (0 : V) 1).unitSphereSet 𝓘(ℝ, V) ∧
    zNeg ∈ (euclideanBallDomain (0 : V) 1).unitSphereSet 𝓘(ℝ, V) ∧
    potentialAttenuation 𝓘(ℝ, V) ψPos zPos = 2⁻¹ ∧
    potentialAttenuation 𝓘(ℝ, V) ψPos zNeg = -(2⁻¹ : ℝ) ∧
    potentialAttenuation 𝓘(ℝ, V) ψPos zPos ≠ 0 ∧
    potentialAttenuation 𝓘(ℝ, V) ψPos zPos ≠ potentialAttenuation 𝓘(ℝ, V) ψPos zNeg ∧
    potentialAttenuation 𝓘(ℝ, V) (fun _ : V ↦ (1 : ℝ)) = 0 := by
  intro V ψPos e₀ x₀ zPos zNeg
  have hψ_eq : ψPos = fun x : V ↦ (2⁻¹ : ℝ) * shiftedNormSq (0 : V) 0 x := by
    ext x
    simp [ψPos]
  have hψ_eval : ∀ x : V, ∀ v : TangentSpace 𝓘(ℝ, V) x,
      potentialAttenuation 𝓘(ℝ, V) ψPos ⟨x, v⟩ = ⟪x, NormedSpace.fromTangentSpace x v⟫_ℝ := by
    intro x v
    rw [hψ_eq, potentialAttenuation_const_mul]
    dsimp only
    rw [potentialAttenuation_shiftedNormSq]
    simp only [sub_zero]
    ring
  have hψ_smooth : ContMDiff 𝓘(ℝ, V) 𝓘(ℝ, ℝ) ∞ ψPos := by
    rw [hψ_eq]
    exact (contMDiff_const (c := (2⁻¹ : ℝ))).mul (contMDiff_shiftedNormSq 0 0)
  have he₀_norm : ‖e₀‖ = 1 := by
    dsimp only [V, e₀]
    simp
  have hx₀_cl : x₀ ∈ (euclideanBallDomain (0 : V) 1).closureSet := by
    rw [euclideanBallDomain_closureSet 0 one_ne_zero, Metric.mem_closedBall, dist_zero_right]
    dsimp only [x₀]
    rw [norm_smul, Real.norm_eq_abs, he₀_norm, mul_one]
    norm_num
  have hzPos_mem : zPos ∈ (euclideanBallDomain (0 : V) 1).unitSphereSet 𝓘(ℝ, V) := by
    refine ⟨hx₀_cl, ?_⟩
    dsimp only [zPos]
    rw [norm_tangentSpace_vectorSpace, ContinuousLinearEquiv.apply_symm_apply]
    exact he₀_norm
  have hzNeg_mem : zNeg ∈ (euclideanBallDomain (0 : V) 1).unitSphereSet 𝓘(ℝ, V) := by
    refine ⟨hx₀_cl, ?_⟩
    dsimp only [zNeg]
    rw [norm_tangentSpace_vectorSpace, ContinuousLinearEquiv.apply_symm_apply, norm_neg]
    exact he₀_norm
  have he₀_inner : ⟪e₀, e₀⟫_ℝ = 1 := by
    rw [real_inner_self_eq_norm_sq, he₀_norm, one_pow]
  have hzPos_val : potentialAttenuation 𝓘(ℝ, V) ψPos zPos = 2⁻¹ := by
    dsimp only [zPos]
    rw [hψ_eval, ContinuousLinearEquiv.apply_symm_apply]
    dsimp only [x₀]
    rw [real_inner_smul_left, he₀_inner, mul_one]
  have hzNeg_val : potentialAttenuation 𝓘(ℝ, V) ψPos zNeg = -(2⁻¹ : ℝ) := by
    dsimp only [zNeg]
    rw [hψ_eval, ContinuousLinearEquiv.apply_symm_apply]
    dsimp only [x₀]
    rw [inner_neg_right, real_inner_smul_left, he₀_inner, mul_one]
  refine ⟨hψ_eval, IsSmoothSphereAttenuation.potentialAttenuation 𝓘(ℝ, V) hψ_smooth,
    hzPos_mem, hzNeg_mem, hzPos_val, hzNeg_val, ?_, ?_, potentialAttenuation_const 𝓘(ℝ, V) 1⟩
  · rw [hzPos_val]
    norm_num
  · rw [hzPos_val, hzNeg_val]
    norm_num

end Witnesses

end PaperLib.Geometry.Integral.GeodesicXRayTransform
