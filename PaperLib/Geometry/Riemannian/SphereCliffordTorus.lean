/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Riemannian.BiharmonicMap
public import PaperLib.Geometry.Riemannian.GeodesicSphere
public import PaperLib.Geometry.Riemannian.SecondFundamentalForm

import PaperLib.Geometry.Riemannian.SubmanifoldGeometry
import TauCeti.Geometry.Manifold.IsManifold.Basic
import TauCeti.Geometry.Manifold.Riemannian.Sphere.Geodesic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongCurve.Immersion

/-!
# Submanifold Witnesses: Geodesic Spheres and the Clifford Torus

Concrete non-degenerate submanifold witnesses complementing
`PaperLib.Geometry.Riemannian.SubmanifoldsGaussCodazzi` under standard Lean axioms:

* **Geodesic spheres in constant-curvature manifolds**: Gauss curvature equation
  `K^M = C_b(r')^2 + b` for geodesic spheres `S^d(S_b(r')) ↪ N` inside a normal ball of a
  constant-curvature `b` manifold, and an explicit witness inside `S^{d+1}` (`d ≥ 2`, `b = 1`)
  where `K^M - K^{S^{d+1}} = cot(r')^2 > 0`.
* **Clifford torus `T^2 = S^1(1/√2) × S^1(1/√2) ↪ S^3`**: smooth isometric embedding into `S^3`,
  intrinsic flatness (`R = 0`, `K = 0`), minimality (`τ = 0`, `H = 0`), and non-total-geodesicity
  (`‖II(e₁, e₁)‖ = 1`, `II(e₂, e₂) = -II(e₁, e₁)`, `II(e₁, e₂) = 0`).

## Main declarations

* `RiemannianGeometry.geodesicSphere_gauss_curvature_equation`: Gauss curvature equation and
  second-fundamental-form identity for geodesic spheres in constant-curvature ambient manifolds.
* `RiemannianGeometry.geodesicSphere_in_sphere_witness`: explicit curved-ambient geodesic sphere
  witness inside `S^{d+1}` (`d ≥ 2`).
* `RiemannianGeometry.cliffordTorusFactorMetric`, `RiemannianGeometry.cliffordTorusMetric`,
  `RiemannianGeometry.cliffordTorusFactorMetric_inner`,
  `RiemannianGeometry.cliffordTorusMetric_inner`, `RiemannianGeometry.CliffordTorus`:
  Riemannian metric structure of the flat Clifford torus `T^2 = S^1(1/√2) × S^1(1/√2)`.
* `RiemannianGeometry.cliffordTorusMap`, `RiemannianGeometry.cliffordTorusMap_coe`,
  `RiemannianGeometry.contMDiff_cliffordTorusMap`,
  `RiemannianGeometry.isIsometricEmbedding_cliffordTorusMap`,
  `RiemannianGeometry.isIsometricImmersion_cliffordTorusMap`: smooth isometric embedding
  `T^2 ↪ S^3`.
* `RiemannianGeometry.curvatureTensor_cliffordTorus_eq_zero`,
  `RiemannianGeometry.sectionalCurvature_cliffordTorus_eq_zero`: intrinsic flatness of `T^2`.
* `RiemannianGeometry.tensionField_cliffordTorusMap_eq_zero`,
  `RiemannianGeometry.meanCurvatureVector_cliffordTorusMap_eq_zero`,
  `RiemannianGeometry.cliffordTorus_nonTotallyGeodesic_witness`: minimality and nowhere
  total-geodesicity of `T^2 ↪ S^3`.
-/

public section

open Bundle CovariantDerivative FiberBundle Filter Function Manifold Metric Module
  Riemannian.Tensor Set TauCeti TauCeti.Manifold Topology VectorField
open PaperLib.Geometry.Riemannian
open scoped ContDiff InnerProductSpace Manifold RealInnerProductSpace Topology

noncomputable section

namespace RiemannianGeometry

private lemma mem_orthogonal_eq_smul_of_finrank_eq_one
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {K : Submodule ℝ V} (hdim : Module.finrank ℝ Kᗮ = 1)
    {ν : V} (hν : ν ∈ Kᗮ) (hν1 : ‖ν‖ = 1) {w : V} (hw : w ∈ Kᗮ) :
    w = inner ℝ ν w • ν := by
  obtain ⟨η, _, hη1, hspan⟩ := exists_smul_eq_of_finrank_orthogonal_eq_one hdim
  have h1 := hspan ν hν; have h2 := hspan w hw
  have hc : inner ℝ η ν ^ 2 = 1 := by
    have hn := congrArg norm h1
    rw [hν1, norm_smul, Real.norm_eq_abs, hη1, mul_one] at hn; nlinarith [sq_abs (inner ℝ η ν)]
  rw [h2, h1, real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq,
    hη1, one_pow, mul_one, smul_smul]
  congr 1; calc inner ℝ η w = inner ℝ η ν ^ 2 * inner ℝ η w := by rw [hc, one_mul]
    _ = _ := by ring

/-! ### 1. Geodesic spheres in constant-curvature ambient manifolds -/

section GeodesicSphereWitness

private abbrev EAmb (n : ℕ) := EuclideanSpace ℝ (Fin (n + 1))

private abbrev SUnit (n : ℕ) := Metric.sphere (0 : EAmb n) 1

/-- **Gauss equation for a geodesic sphere in constant curvature `b`**: the geodesic sphere
`S^d(S_b(r')) ↪ N` inside a normal ball of a constant-curvature `b` manifold has intrinsic
constant curvature `C_b(r')^2 + b` and second-fundamental-form Gauss combination `C_b(r')^2`. -/
theorem geodesicSphere_gauss_curvature_equation
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {G : Type*} [TopologicalSpace G] (J : ModelWithCorners ℝ F G) [J.Boundaryless]
    {N : Type*} [TopologicalSpace N] [T2Space N] [ChartedSpace G N]
    [RiemannianBundle (fun y : N ↦ TangentSpace J y)] [IsManifold J ∞ N]
    [IsContMDiffRiemannianBundle J ∞ F (fun y : N ↦ TangentSpace J y)]
    {d : ℕ} {b r r' : ℝ} {p : N}
    (e : EuclideanSpace ℝ (Fin (d + 1)) ≃ₗᵢ[ℝ] TangentSpace J p)
    (hK : (leviCivitaConnection J N).HasConstantSectionalCurvature
      (isMetricCompatible_leviCivitaConnection J) b)
    (hU : Manifold.IsNormalDomain J N p (Metric.ball 0 r)) (hrr' : r' < r)
    (hdom : InRadialComparisonDomain b r') :
    let _ : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (d + 1))) = d + 1) :=
      ⟨finrank_euclideanSpace_fin⟩
    let gS := sphereRoundMetricOfRadius (E := EuclideanSpace ℝ (Fin (d + 1))) (n := d)
      (curvatureSine b r') hdom.curvatureSine_pos
    let _ : RiemannianBundle (fun x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 ↦
      TangentSpace (𝓡 d) x) := ⟨gS.toRiemannianMetric⟩
    let _ : IsContMDiffRiemannianBundle (𝓡 d) ∞ (EuclideanSpace ℝ (Fin d))
        (fun x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 ↦ TangentSpace (𝓡 d) x) :=
      Bundle.instIsContMDiffRiemannianBundle gS
    let φ := geodesicSphereMap J N p e r'
    IsIsometricEmbedding (𝓡 d) J ∞ φ ∧
      (leviCivitaConnection (𝓡 d)
        (Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1)).HasConstantSectionalCurvature
        (isMetricCompatible_leviCivitaConnection (𝓡 d)) (curvatureCotangent b r' ^ 2 + b) ∧
      ∀ (q : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1)
        (u v : TangentSpace (𝓡 d) q), Orthonormal ℝ ![u, v] →
        inner ℝ (manifoldSecondFundamentalForm (𝓡 d) J φ q u u)
            (manifoldSecondFundamentalForm (𝓡 d) J φ q v v) -
          ‖manifoldSecondFundamentalForm (𝓡 d) J φ q u v‖ ^ 2 = curvatureCotangent b r' ^ 2 := by
  intro _ gS _ _ φ
  have hEmb : IsIsometricEmbedding (𝓡 d) J ∞ φ :=
    isIsometricEmbedding_geodesicSphereMap J N e hK hU hrr' hdom
  have hK_S : (leviCivitaConnection (𝓡 d) (SUnit d)).HasConstantSectionalCurvature
      (isMetricCompatible_leviCivitaConnection (𝓡 d)) (curvatureCotangent b r' ^ 2 + b) := by
    rw [← geodesicSphereSectionalCurvature_def]
    exact hasConstantSectionalCurvature_geodesicSphere d hdom
  refine ⟨hEmb, hK_S, fun q u v huv ↦ ?_⟩
  have hφ3 := hEmb.isIsometricImmersion.of_le (by norm_num : (3 : ℕ∞ω) ≤ ∞)
  have hgauss := sectionalCurvature_sub_ambient_eq_of_orthonormal hφ3 q huv
  have hsec_M : (leviCivitaConnection (𝓡 d) (SUnit d)).sectionalCurvature
      (isMetricCompatible_leviCivitaConnection (𝓡 d)) q u v = curvatureCotangent b r' ^ 2 + b :=
    (hK_S.hasSectionalCurvatureAt q).sectionalCurvature_eq u v huv.linearIndependent
  have hsec_N : (leviCivitaConnection J N).sectionalCurvature
      (isMetricCompatible_leviCivitaConnection J) (φ q)
      (mfderiv (𝓡 d) J φ q u) (mfderiv (𝓡 d) J φ q v) = b :=
    (hK.hasSectionalCurvatureAt (φ q)).sectionalCurvature_eq _ _
      (linearIndependent_mfderiv_pair_of_isIsometricImmersion hφ3 q huv.linearIndependent)
  rw [hsec_M, hsec_N] at hgauss; linarith

/-- **Concrete curved-ambient geodesic sphere witness**: inside `S^{d+1}` (`d ≥ 2`, constant
curvature `b = 1`), small geodesic spheres satisfy `K^M - K^{S^{d+1}} = cot(r')^2 > 0`. -/
theorem geodesicSphere_in_sphere_witness {d : ℕ} (hd : 2 ≤ d)
    (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 2))) 1) :
    ∃ (r r' : ℝ) (hdom : InRadialComparisonDomain 1 r')
      (e : EuclideanSpace ℝ (Fin (d + 1)) ≃ₗᵢ[ℝ] TangentSpace (𝓡 (d + 1)) p),
      Manifold.IsNormalDomain (𝓡 (d + 1))
        (Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 2))) 1) p (Metric.ball 0 r) ∧
        0 < r' ∧ r' < r ∧
        let _ : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (d + 1))) = d + 1) :=
          ⟨finrank_euclideanSpace_fin⟩
        let gS := sphereRoundMetricOfRadius (E := EuclideanSpace ℝ (Fin (d + 1))) (n := d)
          (curvatureSine 1 r') hdom.curvatureSine_pos
        let _ : RiemannianBundle
            (fun x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 ↦ TangentSpace (𝓡 d) x) :=
          ⟨gS.toRiemannianMetric⟩
        let _ : IsContMDiffRiemannianBundle (𝓡 d) ∞ (EuclideanSpace ℝ (Fin d))
            (fun x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 ↦ TangentSpace (𝓡 d) x) :=
          Bundle.instIsContMDiffRiemannianBundle gS
        let φ := geodesicSphereMap (𝓡 (d + 1))
          (Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 2))) 1) p e r'
        IsIsometricEmbedding (𝓡 d) (𝓡 (d + 1)) ∞ φ ∧
          (∃ (q : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1)
            (u v : TangentSpace (𝓡 d) q), Orthonormal ℝ ![u, v] ∧
            inner ℝ (manifoldSecondFundamentalForm (𝓡 d) (𝓡 (d + 1)) φ q u u)
                (manifoldSecondFundamentalForm (𝓡 d) (𝓡 (d + 1)) φ q v v) -
              ‖manifoldSecondFundamentalForm (𝓡 d) (𝓡 (d + 1)) φ q u v‖ ^ 2 =
                curvatureCotangent 1 r' ^ 2 ∧
            0 < curvatureCotangent 1 r' ^ 2) := by
  obtain ⟨r, hr, hU⟩ := exists_isNormalDomain_ball (I := 𝓡 (d + 1))
    (M := Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 2))) 1) p
  let r' : ℝ := min (r / 2) (Real.pi / 4)
  have hr'_pos : 0 < r' := lt_min (half_pos hr) (by positivity)
  have hrr' : r' < r := (min_le_left _ _).trans_lt (half_lt_self hr)
  have hr'_lt : r' < Real.pi / 2 :=
    (min_le_right (r / 2) (Real.pi / 4)).trans_lt (by linarith [Real.pi_pos])
  have hdom : InRadialComparisonDomain 1 r' := (inRadialComparisonDomain_iff 1 r').2 ⟨hr'_pos,
    fun _ ↦ by rw [Real.sqrt_one, mul_one]; exact hr'_lt⟩
  have hdim_tp : Module.finrank ℝ (TangentSpace (𝓡 (d + 1)) p) = d + 1 := by
    rw [TauCeti.finrank_tangentSpace, finrank_euclideanSpace_fin]
  let bTp := (stdOrthonormalBasis ℝ (TangentSpace (𝓡 (d + 1)) p)).reindex (finCongr hdim_tp)
  let e : EuclideanSpace ℝ (Fin (d + 1)) ≃ₗᵢ[ℝ] TangentSpace (𝓡 (d + 1)) p :=
    (EuclideanSpace.basisFun (Fin (d + 1)) ℝ).equiv bTp (Equiv.refl (Fin (d + 1)))
  have hK : (leviCivitaConnection (𝓡 (d + 1))
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 2))) 1)).HasConstantSectionalCurvature
      (isMetricCompatible_leviCivitaConnection (𝓡 (d + 1))) 1 := by
    let _ : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (d + 2))) = d + 1 + 1) :=
      ⟨finrank_euclideanSpace_fin⟩
    exact TauCeti.hasConstantSectionalCurvature_sphere
  refine ⟨r, r', hdom, e, hU, hr'_pos, hrr', ?_⟩
  intro _ gS _ _ φ
  obtain ⟨hEmb, _, hgauss⟩ :=
    geodesicSphere_gauss_curvature_equation (𝓡 (d + 1)) e hK hU hrr' hdom
  refine ⟨hEmb, ?_⟩
  have : Nontrivial (EuclideanSpace ℝ (Fin (d + 1))) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by simp)
  obtain ⟨q⟩ : Nonempty (Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) :=
    (NormedSpace.sphere_nonempty.2 zero_le_one).to_subtype
  have hdim_q : Module.finrank ℝ (TangentSpace (𝓡 d) q) = d := by
    rw [TauCeti.finrank_tangentSpace, finrank_euclideanSpace_fin]
  let bq := stdOrthonormalBasis ℝ (TangentSpace (𝓡 d) q)
  let u := bq ⟨0, by rw [hdim_q]; omega⟩; let v := bq ⟨1, by rw [hdim_q]; omega⟩
  have huv : Orthonormal ℝ ![u, v] := orthonormal_iff_ite.2 fun i j ↦ by
    fin_cases i <;> fin_cases j <;> simp [u, v, bq.orthonormal.1]
  exact ⟨q, u, v, huv, hgauss q u v huv, pow_pos hdom.curvatureCotangent_pos 2⟩

end GeodesicSphereWitness

/-! ### 2. Flat minimal non-totally-geodesic Clifford torus `T^2 ↪ S^3` -/

section CliffordTorusWitness

private abbrev E2 := EuclideanSpace ℝ (Fin 2)

private abbrev E4 := EuclideanSpace ℝ (Fin 4)

private abbrev S1 := Metric.sphere (0 : E2) 1

private abbrev S3 := Metric.sphere (0 : E4) 1

private abbrev I2 := ModelWithCorners.prod (𝓡 1) (𝓡 1)

private lemma instFactFinrankTwo : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 1 + 1) :=
  ⟨finrank_euclideanSpace_fin⟩

private lemma instFactFinrankFour : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
  ⟨finrank_euclideanSpace_fin⟩

attribute [local instance] instFactFinrankTwo instFactFinrankFour

/-- Factor round metric of radius `1 / √2` on the unit circle `S^1`. -/
def cliffordTorusFactorMetric :
    ContMDiffRiemannianMetric (𝓡 1) ∞ (EuclideanSpace ℝ (Fin 1))
      (fun x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦ TangentSpace (𝓡 1) x) :=
  TauCeti.sphereRoundMetricOfRadius (E := EuclideanSpace ℝ (Fin 2)) (n := 1)
    (1 / Real.sqrt 2) (by positivity)

/-- Product Riemannian metric on `S^1 × S^1` of two circles of radius `1 / √2`. -/
def cliffordTorusMetric :
    ContMDiffRiemannianMetric ((𝓡 1).prod (𝓡 1)) ∞
      (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1))
      (fun p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ×
          Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦
        TangentSpace ((𝓡 1).prod (𝓡 1)) p) :=
  cliffordTorusFactorMetric.prodTangentSpace cliffordTorusFactorMetric

/-- Inner product formula for `cliffordTorusFactorMetric` on `S^1`. -/
@[simp]
theorem cliffordTorusFactorMetric_inner
    (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) (v w : TangentSpace (𝓡 1) x) :
    cliffordTorusFactorMetric.inner x v w = (1 / Real.sqrt 2) ^ 2 * inner ℝ v w := by
  rw [cliffordTorusFactorMetric, TauCeti.sphereRoundMetricOfRadius_inner]

/-- Inner product formula for `cliffordTorusMetric` on `S^1 × S^1`. -/
@[simp]
theorem cliffordTorusMetric_inner
    (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ×
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)
    (v w : TangentSpace ((𝓡 1).prod (𝓡 1)) p) :
    cliffordTorusMetric.inner p v w =
      (1 / Real.sqrt 2) ^ 2 * inner ℝ (tangentSpaceProdEquiv p v).1
          (tangentSpaceProdEquiv p w).1 +
        (1 / Real.sqrt 2) ^ 2 * inner ℝ (tangentSpaceProdEquiv p v).2
          (tangentSpaceProdEquiv p w).2 := by
  rw [cliffordTorusMetric, Bundle.ContMDiffRiemannianMetric.prodTangentSpace_inner,
    cliffordTorusFactorMetric_inner, cliffordTorusFactorMetric_inner]

/-- The flat **Clifford torus** `T^2 = S^1(1/√2) × S^1(1/√2)` as a smooth Riemannian manifold. -/
abbrev CliffordTorus : Type := TauCeti.WithMetric cliffordTorusMetric

local instance instT2SpaceCliffordTorus : T2Space CliffordTorus :=
  (WithMetric.homeomorph cliffordTorusMetric).symm.t2Space

private noncomputable def cliffordLinearEmb : E2 × E2 →L[ℝ] E4 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun (a, b) ↦ WithLp.toLp 2 ![a 0, a 1, b 0, b 1]
      map_add' := fun _ _ ↦ by ext i; fin_cases i <;> simp
      map_smul' := fun _ _ ↦ by ext i; fin_cases i <;> simp }

private noncomputable def cliffordEmbL : E2 →L[ℝ] E4 :=
  ((1 / Real.sqrt 2) • cliffordLinearEmb).comp (.inl ℝ _ _)

private noncomputable def cliffordEmbR : E2 →L[ℝ] E4 :=
  ((1 / Real.sqrt 2) • cliffordLinearEmb).comp (.inr ℝ _ _)

private lemma inner_cliffordLinearEmb (a₁ b₁ a₂ b₂ : E2) :
    inner ℝ (cliffordLinearEmb (a₁, b₁)) (cliffordLinearEmb (a₂, b₂)) =
      inner ℝ a₁ a₂ + inner ℝ b₁ b₂ := by
  change inner ℝ (WithLp.toLp 2 ![a₁ 0, a₁ 1, b₁ 0, b₁ 1])
    (WithLp.toLp 2 ![a₂ 0, a₂ 1, b₂ 0, b₂ 1]) = _
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_four,
    Fin.sum_univ_two]
  norm_num [Matrix.vecHead, Matrix.vecTail]; ring

private lemma cliffordLinearEmb_injective : Injective cliffordLinearEmb := by
  rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h
  have hc (i : Fin 4) : (cliffordLinearEmb (a₁, b₁)) i = (cliffordLinearEmb (a₂, b₂)) i :=
    congrArg (fun z : E4 ↦ z i) h
  ext i <;> fin_cases i <;> [exact hc 0; exact hc 1; exact hc 2; exact hc 3]

private lemma cliffordTorus_mem_sphere (u v : S1) :
    (1 / Real.sqrt 2) • cliffordLinearEmb (u.1, v.1) ∈ S3 := by
  rw [mem_sphere_zero_iff_norm, norm_eq_sqrt_real_inner, real_inner_smul_left,
    real_inner_smul_right, inner_cliffordLinearEmb, real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq, mem_sphere_zero_iff_norm.mp u.2,
    mem_sphere_zero_iff_norm.mp v.2]
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  rw [show (1 / Real.sqrt 2) * ((1 / Real.sqrt 2) * (1 ^ 2 + 1 ^ 2)) = 1 by field_simp; linarith,
    Real.sqrt_one]

/-- Canonical minimal isometric embedding `cliffordTorusMap : T^2 ↪ S^3`. -/
def cliffordTorusMap (p : CliffordTorus) :
    Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  ⟨(1 / Real.sqrt 2) • cliffordLinearEmb (p.ofWithMetric.1.1, p.ofWithMetric.2.1),
    cliffordTorus_mem_sphere p.ofWithMetric.1 p.ofWithMetric.2⟩

/-- Ambient coordinate formula for `cliffordTorusMap`. -/
@[simp]
theorem cliffordTorusMap_coe (p : CliffordTorus) :
    (cliffordTorusMap p : EuclideanSpace ℝ (Fin 4)) =
      (1 / Real.sqrt 2) • WithLp.toLp 2
        ![p.ofWithMetric.1.1 0, p.ofWithMetric.1.1 1,
          p.ofWithMetric.2.1 0, p.ofWithMetric.2.1 1] := by
  simp only [cliffordTorusMap, cliffordLinearEmb]; rfl

private lemma cliffordTorusMap_coe_eq (p : CliffordTorus) :
    (cliffordTorusMap p : E4) =
      cliffordEmbL p.ofWithMetric.1.1 + cliffordEmbR p.ofWithMetric.2.1 := by
  change (1 / Real.sqrt 2) • cliffordLinearEmb (p.ofWithMetric.1.1, p.ofWithMetric.2.1) = _
  rw [show (p.ofWithMetric.1.1, p.ofWithMetric.2.1) =
    (p.ofWithMetric.1.1, 0) + (0, p.ofWithMetric.2.1) by simp, cliffordLinearEmb.map_add,
    smul_add]; rfl

private lemma contMDiff_coe_cliffordTorusMap :
    ContMDiff I2 𝓘(ℝ, E4) ∞ (fun p : CliffordTorus ↦ (cliffordTorusMap p : E4)) := by
  rw [show (fun p : CliffordTorus ↦ (cliffordTorusMap p : E4)) =
      fun p ↦ cliffordEmbL p.ofWithMetric.1.1 + cliffordEmbR p.ofWithMetric.2.1 from
    funext cliffordTorusMap_coe_eq]
  have hof : ContMDiff I2 I2 ∞ (WithMetric.ofWithMetric : CliffordTorus → _) :=
    WithMetric.contMDiff_ofWithMetric
  exact (cliffordEmbL.contDiff.contMDiff.comp ((contMDiff_coe_sphere.of_le le_top).comp
    (contMDiff_fst.comp hof))).add
    (cliffordEmbR.contDiff.contMDiff.comp ((contMDiff_coe_sphere.of_le le_top).comp
      (contMDiff_snd.comp hof)))

/-- Smoothness of `cliffordTorusMap : T^2 → S^3`. -/
theorem contMDiff_cliffordTorusMap :
    ContMDiff ((𝓡 1).prod (𝓡 1)) (𝓡 3) ∞ cliffordTorusMap :=
  contMDiff_coe_cliffordTorusMap.codRestrict_sphere _

private lemma mvfderiv_coe_cliffordTorusMap (p : CliffordTorus) (v : TangentSpace I2 p) :
    mvfderiv I2 (fun q : CliffordTorus ↦ (cliffordTorusMap q : E4)) p v =
      (1 / Real.sqrt 2) • cliffordLinearEmb
        (mvfderiv (𝓡 1) Subtype.val p.ofWithMetric.1
            (tangentSpaceProdEquiv p.ofWithMetric
              (mfderiv I2 I2 WithMetric.ofWithMetric p v)).1,
          mvfderiv (𝓡 1) Subtype.val p.ofWithMetric.2
            (tangentSpaceProdEquiv p.ofWithMetric
              (mfderiv I2 I2 WithMetric.ofWithMetric p v)).2) := by
  have hc := (contMDiff_coe_sphere (E := E2) (n := 1) (m := 1)).mdifferentiable one_ne_zero
  have hof := (WithMetric.hasMFDerivAt_ofWithMetric p).mdifferentiableAt
  have h1 : MDifferentiableAt I2 𝓘(ℝ, E2) (fun q : CliffordTorus ↦ (q.ofWithMetric.1 : E2)) p :=
    (hc _).comp p (mdifferentiableAt_fst.comp p hof)
  have h2 : MDifferentiableAt I2 𝓘(ℝ, E2) (fun q : CliffordTorus ↦ (q.ofWithMetric.2 : E2)) p :=
    (hc _).comp p (mdifferentiableAt_snd.comp p hof)
  have hd : HasMFDerivAt I2 𝓘(ℝ, E4)
      (fun q : CliffordTorus ↦ cliffordEmbL q.ofWithMetric.1.1 + cliffordEmbR q.ofWithMetric.2.1) p
      (cliffordEmbL.comp (mfderiv I2 𝓘(ℝ, E2) (fun q : CliffordTorus ↦ (q.ofWithMetric.1 : E2)) p) +
        cliffordEmbR.comp (mfderiv I2 𝓘(ℝ, E2)
          (fun q : CliffordTorus ↦ (q.ofWithMetric.2 : E2)) p)) :=
    (cliffordEmbL.hasMFDerivAt.comp p h1.hasMFDerivAt).add
      (cliffordEmbR.hasMFDerivAt.comp p h2.hasMFDerivAt)
  have hf : mfderiv I2 𝓘(ℝ, E2) (fun q : CliffordTorus ↦ (q.ofWithMetric.1 : E2)) p v =
      mvfderiv (𝓡 1) Subtype.val p.ofWithMetric.1
        (tangentSpaceProdEquiv p.ofWithMetric (mfderiv I2 I2 WithMetric.ofWithMetric p v)).1 := by
    change mfderiv I2 𝓘(ℝ, E2) ((Subtype.val ∘ Prod.fst) ∘ WithMetric.ofWithMetric) p v = _
    rw [WithMetric.mfderiv_comp_ofWithMetric, ContinuousLinearMap.comp_apply,
      mfderiv_comp_apply p.ofWithMetric (hc _) mdifferentiableAt_fst]
    have hfst : ∀ w : TangentSpace I2 p.ofWithMetric,
        mfderiv I2 (𝓡 1) Prod.fst p.ofWithMetric w = (tangentSpaceProdEquiv p.ofWithMetric w).1 :=
      fun w ↦ by rw [tangentSpaceProdEquiv_apply]; exact DFunLike.congr_fun mfderiv_fst w
    rw [hfst]; rfl
  have hs : mfderiv I2 𝓘(ℝ, E2) (fun q : CliffordTorus ↦ (q.ofWithMetric.2 : E2)) p v =
      mvfderiv (𝓡 1) Subtype.val p.ofWithMetric.2
        (tangentSpaceProdEquiv p.ofWithMetric (mfderiv I2 I2 WithMetric.ofWithMetric p v)).2 := by
    change mfderiv I2 𝓘(ℝ, E2) ((Subtype.val ∘ Prod.snd) ∘ WithMetric.ofWithMetric) p v = _
    rw [WithMetric.mfderiv_comp_ofWithMetric, ContinuousLinearMap.comp_apply,
      mfderiv_comp_apply p.ofWithMetric (hc _) mdifferentiableAt_snd]
    have hsnd : ∀ w : TangentSpace I2 p.ofWithMetric,
        mfderiv I2 (𝓡 1) Prod.snd p.ofWithMetric w = (tangentSpaceProdEquiv p.ofWithMetric w).2 :=
      fun w ↦ by rw [tangentSpaceProdEquiv_apply]; exact DFunLike.congr_fun mfderiv_snd w
    rw [hsnd]; rfl
  have hcL : (cliffordEmbL.comp (mfderiv I2 𝓘(ℝ, E2)
      (fun q : CliffordTorus ↦ (q.ofWithMetric.1 : E2)) p)) v =
      cliffordEmbL ((mfderiv I2 𝓘(ℝ, E2)
        (fun q : CliffordTorus ↦ (q.ofWithMetric.1 : E2)) p) v) := rfl
  have hcR : (cliffordEmbR.comp (mfderiv I2 𝓘(ℝ, E2)
      (fun q : CliffordTorus ↦ (q.ofWithMetric.2 : E2)) p)) v =
      cliffordEmbR ((mfderiv I2 𝓘(ℝ, E2)
        (fun q : CliffordTorus ↦ (q.ofWithMetric.2 : E2)) p) v) := rfl
  have hrhs : (cliffordEmbL.comp (mfderiv I2 𝓘(ℝ, E2)
          (fun q : CliffordTorus ↦ (q.ofWithMetric.1 : E2)) p) +
        cliffordEmbR.comp (mfderiv I2 𝓘(ℝ, E2)
          (fun q : CliffordTorus ↦ (q.ofWithMetric.2 : E2)) p)) v =
      (1 / Real.sqrt 2) • cliffordLinearEmb
        (mvfderiv (𝓡 1) Subtype.val p.ofWithMetric.1
            (tangentSpaceProdEquiv p.ofWithMetric
              (mfderiv I2 I2 WithMetric.ofWithMetric p v)).1,
          mvfderiv (𝓡 1) Subtype.val p.ofWithMetric.2
            (tangentSpaceProdEquiv p.ofWithMetric
              (mfderiv I2 I2 WithMetric.ofWithMetric p v)).2) := by
    rw [add_apply, hcL, hcR, hf, hs]
    simp only [cliffordEmbL, cliffordEmbR, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.inl_apply, ContinuousLinearMap.inr_apply, smul_apply, ← smul_add,
      ← map_add, Prod.mk_add_mk, add_zero, zero_add]
  rw [show (fun q : CliffordTorus ↦ (cliffordTorusMap q : E4)) =
      fun q ↦ cliffordEmbL q.ofWithMetric.1.1 + cliffordEmbR q.ofWithMetric.2.1 from
    funext cliffordTorusMap_coe_eq, mvfderiv_apply_eq_mfderiv_apply]
  exact (DFunLike.congr_fun hd.mfderiv v).trans hrhs

private lemma mvfderiv_coe_comp_clifford (q : CliffordTorus) (v : TangentSpace I2 q) :
    mvfderiv (𝓡 3) ((↑) : S3 → E4) (cliffordTorusMap q)
        (mfderiv I2 (𝓡 3) cliffordTorusMap q v) =
      mvfderiv I2 (fun r : CliffordTorus ↦ (cliffordTorusMap r : E4)) q v := by
  rw [mvfderiv_apply_eq_mfderiv_apply, ← mfderiv_comp_apply q
    ((contMDiff_coe_sphere (m := 1)).mdifferentiable one_ne_zero _)
    (contMDiff_cliffordTorusMap.mdifferentiable (by simp) q)]
  rfl

/-- **Isometric embedding of the Clifford torus**: `cliffordTorusMap : T^2 ↪ S^3` is `C^∞`. -/
theorem isIsometricEmbedding_cliffordTorusMap :
    IsIsometricEmbedding ((𝓡 1).prod (𝓡 1)) (𝓡 3) ∞ cliffordTorusMap := by
  have hinner : ∀ (p : CliffordTorus) (v w : TangentSpace I2 p),
      inner ℝ (mfderiv I2 (𝓡 3) cliffordTorusMap p v) (mfderiv I2 (𝓡 3) cliffordTorusMap p w) =
        inner ℝ v w := by
    intro p v w
    rw [TauCeti.inner_tangentSpace_sphere, mvfderiv_coe_comp_clifford, mvfderiv_coe_comp_clifford,
      mvfderiv_coe_cliffordTorusMap, mvfderiv_coe_cliffordTorusMap, real_inner_smul_left,
      real_inner_smul_right, inner_cliffordLinearEmb, WithMetric.inner_def,
      cliffordTorusMetric_inner, TauCeti.inner_tangentSpace_sphere,
      TauCeti.inner_tangentSpace_sphere]
    ring
  have hiso : IsIsometricImmersion I2 (𝓡 3) ∞ cliffordTorusMap :=
    (isIsometricImmersion_iff_contMDiff_inner_mfderiv (by simp)).2
      ⟨contMDiff_cliffordTorusMap, hinner⟩
  refine isIsometricEmbedding_of_isIsometricImmersion_of_injective hiso fun p q hpq ↦ ?_
  have hinj := cliffordLinearEmb_injective
    (smul_right_injective E4 (by positivity) (congrArg Subtype.val hpq))
  exact WithMetric.ofWithMetric_injective
    (Prod.ext (Subtype.ext (congrArg Prod.fst hinj)) (Subtype.ext (congrArg Prod.snd hinj)))

/-- `cliffordTorusMap : T^2 → S^3` is a `C^∞` isometric immersion. -/
theorem isIsometricImmersion_cliffordTorusMap :
    IsIsometricImmersion ((𝓡 1).prod (𝓡 1)) (𝓡 3) ∞ cliffordTorusMap :=
  isIsometricEmbedding_cliffordTorusMap.isIsometricImmersion

private abbrev CliffordFactor : Type := TauCeti.WithMetric cliffordTorusFactorMetric

local instance instT2SpaceCliffordFactor :
    T2Space (TauCeti.WithMetric cliffordTorusFactorMetric) :=
  (WithMetric.homeomorph cliffordTorusFactorMetric).symm.t2Space

private noncomputable def cliffordFactorProdDiffeomorph :
    CliffordTorus ≃ₘ^∞⟮I2, I2⟯ CliffordFactor × CliffordFactor where
  toFun q := (WithMetric.toWithMetric cliffordTorusFactorMetric q.ofWithMetric.1,
    WithMetric.toWithMetric cliffordTorusFactorMetric q.ofWithMetric.2)
  invFun r := WithMetric.toWithMetric cliffordTorusMetric (r.1.ofWithMetric, r.2.ofWithMetric)
  left_inv _ := rfl
  right_inv _ := rfl
  contMDiff_toFun :=
    ((WithMetric.contMDiff_toWithMetric (k := ∞)).comp
      (contMDiff_fst.comp WithMetric.contMDiff_ofWithMetric)).prodMk
      ((WithMetric.contMDiff_toWithMetric (k := ∞)).comp
        (contMDiff_snd.comp WithMetric.contMDiff_ofWithMetric))
  contMDiff_invFun :=
    (WithMetric.contMDiff_toWithMetric (k := ∞)).comp
      ((WithMetric.contMDiff_ofWithMetric.comp contMDiff_fst).prodMk
        (WithMetric.contMDiff_ofWithMetric.comp contMDiff_snd))

open scoped TauCeti in
private lemma mfderiv_ofWithMetric_cliffordFactorProdDiffeomorph_fst
    (q : CliffordTorus) (u : TangentSpace I2 q) :
    mfderiv (𝓡 1) (𝓡 1) WithMetric.ofWithMetric (cliffordFactorProdDiffeomorph q).1
        (tangentSpaceProdEquiv (cliffordFactorProdDiffeomorph q)
          (mfderiv I2 I2 cliffordFactorProdDiffeomorph q u)).1 =
      (tangentSpaceProdEquiv q.ofWithMetric
        (mfderiv I2 I2 WithMetric.ofWithMetric q u)).1 := by
  rw [tangentSpaceProdEquiv_apply, tangentSpaceProdEquiv_apply,
    show (mfderiv I2 I2 cliffordFactorProdDiffeomorph q u).1 =
        mfderiv I2 (𝓡 1) Prod.fst (cliffordFactorProdDiffeomorph q)
          (mfderiv I2 I2 cliffordFactorProdDiffeomorph q u) from
      (DFunLike.congr_fun mfderiv_fst _).symm,
    ← mfderiv_comp_apply (cliffordFactorProdDiffeomorph q)
      (WithMetric.hasMFDerivAt_ofWithMetric _).mdifferentiableAt mdifferentiableAt_fst,
    ← ContinuousLinearMap.comp_apply,
    ← Diffeomorph.mfderiv_comp_diffeomorph cliffordFactorProdDiffeomorph (by simp)]
  change mfderiv I2 (𝓡 1) (Prod.fst ∘ WithMetric.ofWithMetric) q u = _
  rw [WithMetric.mfderiv_comp_ofWithMetric, ContinuousLinearMap.comp_apply]
  exact DFunLike.congr_fun mfderiv_fst _

open scoped TauCeti in
private lemma mfderiv_ofWithMetric_cliffordFactorProdDiffeomorph_snd
    (q : CliffordTorus) (u : TangentSpace I2 q) :
    mfderiv (𝓡 1) (𝓡 1) WithMetric.ofWithMetric (cliffordFactorProdDiffeomorph q).2
        (tangentSpaceProdEquiv (cliffordFactorProdDiffeomorph q)
          (mfderiv I2 I2 cliffordFactorProdDiffeomorph q u)).2 =
      (tangentSpaceProdEquiv q.ofWithMetric
        (mfderiv I2 I2 WithMetric.ofWithMetric q u)).2 := by
  rw [tangentSpaceProdEquiv_apply, tangentSpaceProdEquiv_apply,
    show (mfderiv I2 I2 cliffordFactorProdDiffeomorph q u).2 =
        mfderiv I2 (𝓡 1) Prod.snd (cliffordFactorProdDiffeomorph q)
          (mfderiv I2 I2 cliffordFactorProdDiffeomorph q u) from
      (DFunLike.congr_fun mfderiv_snd _).symm,
    ← mfderiv_comp_apply (cliffordFactorProdDiffeomorph q)
      (WithMetric.hasMFDerivAt_ofWithMetric _).mdifferentiableAt mdifferentiableAt_snd,
    ← ContinuousLinearMap.comp_apply,
    ← Diffeomorph.mfderiv_comp_diffeomorph cliffordFactorProdDiffeomorph (by simp)]
  change mfderiv I2 (𝓡 1) (Prod.snd ∘ WithMetric.ofWithMetric) q u = _
  rw [WithMetric.mfderiv_comp_ofWithMetric, ContinuousLinearMap.comp_apply]
  exact DFunLike.congr_fun mfderiv_snd _

open scoped TauCeti in
private noncomputable def cliffordFactorProdIsometry :
    TauCeti.RiemannianIsometry I2 I2 CliffordTorus (CliffordFactor × CliffordFactor) where
  toDiffeomorph := cliffordFactorProdDiffeomorph
  inner_mfderiv' q v w := by
    have h1 : inner ℝ
        (tangentSpaceProdEquiv (cliffordFactorProdDiffeomorph q)
          (mfderiv I2 I2 cliffordFactorProdDiffeomorph q v)).1
        (tangentSpaceProdEquiv (cliffordFactorProdDiffeomorph q)
          (mfderiv I2 I2 cliffordFactorProdDiffeomorph q w)).1 =
        (1 / Real.sqrt 2) ^ 2 * inner ℝ
          (tangentSpaceProdEquiv q.ofWithMetric (mfderiv I2 I2 WithMetric.ofWithMetric q v)).1
          (tangentSpaceProdEquiv q.ofWithMetric (mfderiv I2 I2 WithMetric.ofWithMetric q w)).1 :=
      ((WithMetric.inner_def (cliffordFactorProdDiffeomorph q).1 _ _).trans
        (cliffordTorusFactorMetric_inner _ _ _)).trans
        (congrArg ((1 / Real.sqrt 2) ^ 2 * ·) (congrArg₂ (inner ℝ)
          (mfderiv_ofWithMetric_cliffordFactorProdDiffeomorph_fst q v)
          (mfderiv_ofWithMetric_cliffordFactorProdDiffeomorph_fst q w)))
    have h2 : inner ℝ
        (tangentSpaceProdEquiv (cliffordFactorProdDiffeomorph q)
          (mfderiv I2 I2 cliffordFactorProdDiffeomorph q v)).2
        (tangentSpaceProdEquiv (cliffordFactorProdDiffeomorph q)
          (mfderiv I2 I2 cliffordFactorProdDiffeomorph q w)).2 =
        (1 / Real.sqrt 2) ^ 2 * inner ℝ
          (tangentSpaceProdEquiv q.ofWithMetric (mfderiv I2 I2 WithMetric.ofWithMetric q v)).2
          (tangentSpaceProdEquiv q.ofWithMetric (mfderiv I2 I2 WithMetric.ofWithMetric q w)).2 :=
      ((WithMetric.inner_def (cliffordFactorProdDiffeomorph q).2 _ _).trans
        (cliffordTorusFactorMetric_inner _ _ _)).trans
        (congrArg ((1 / Real.sqrt 2) ^ 2 * ·) (congrArg₂ (inner ℝ)
          (mfderiv_ofWithMetric_cliffordFactorProdDiffeomorph_snd q v)
          (mfderiv_ofWithMetric_cliffordFactorProdDiffeomorph_snd q w)))
    exact ((TauCeti.Manifold.inner_tangentSpace_prod (cliffordFactorProdDiffeomorph q) _ _).trans
      (congrArg₂ (· + ·) h1 h2)).trans
      ((WithMetric.inner_def q v w).trans (cliffordTorusMetric_inner _ _ _)).symm

open scoped TauCeti in
/-- **Intrinsic flatness of the Clifford torus**: its Riemann curvature tensor vanishes. -/
theorem curvatureTensor_cliffordTorus_eq_zero (p : CliffordTorus) :
    (leviCivitaConnection ((𝓡 1).prod (𝓡 1)) CliffordTorus).curvatureTensor p = 0 := by
  have h0 (x : CliffordFactor) (a b c : TangentSpace (𝓡 1) x) :
      (leviCivitaConnection (𝓡 1) CliffordFactor).curvatureTensor x a b c = 0 :=
    congrArg (fun T ↦ T a b c)
      (CovariantDerivative.curvatureTensor_eq_zero_of_finrank_le_one _ x
        (by rw [TauCeti.finrank_tangentSpace, finrank_euclideanSpace_fin]))
  have hr (r : CliffordFactor × CliffordFactor) (u v w : TangentSpace I2 r) :
      (leviCivitaConnection I2 (CliffordFactor × CliffordFactor)).curvatureTensor r u v w = 0 :=
    (tangentSpaceProdEquiv (𝕜 := ℝ) (I := 𝓡 1) (J := 𝓡 1) r).injective
      (((tangentSpaceProdEquiv_curvatureTensor_leviCivitaConnection_prod
        (I := 𝓡 1) (J := 𝓡 1) r u v w).trans (Prod.ext (h0 r.1 _ _ _) (h0 r.2 _ _ _))).trans
        (map_zero (tangentSpaceProdEquiv (𝕜 := ℝ) (I := 𝓡 1) (J := 𝓡 1) r)).symm)
  have hΦ := cliffordFactorProdIsometry.isLocalRiemannianIsometry
  refine LinearMap.ext fun u ↦ LinearMap.ext fun v ↦ LinearMap.ext fun w ↦
    hΦ.mfderiv_injective p ?_
  exact ((hΦ.mfderiv_curvatureTensor p u v w).trans (hr _ _ _ _)).trans (map_zero _).symm

/-- Every tangent `2`-plane on the Clifford torus has sectional curvature `0`. -/
theorem sectionalCurvature_cliffordTorus_eq_zero (p : CliffordTorus)
    (u v : TangentSpace ((𝓡 1).prod (𝓡 1)) p) :
    (leviCivitaConnection ((𝓡 1).prod (𝓡 1)) CliffordTorus).sectionalCurvature
      (isMetricCompatible_leviCivitaConnection ((𝓡 1).prod (𝓡 1))) p u v = 0 := by
  rw [CovariantDerivative.sectionalCurvature_apply, curvatureTensor_cliffordTorus_eq_zero]; simp

private noncomputable def rot90 (a : E2) : E2 := WithLp.toLp 2 ![-a 1, a 0]

private lemma norm_rot90 (a : E2) : ‖rot90 a‖ = ‖a‖ := by
  rw [norm_eq_sqrt_real_inner, norm_eq_sqrt_real_inner]
  simp only [rot90, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one]; ring_nf

private lemma inner_self_rot90 (a : E2) : inner ℝ a (rot90 a) = 0 := by
  simp only [rot90, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one]; ring

private lemma sphereGreatCircle_rot90_mem (u : S1) : rot90 u.1 ∈ S1 := by
  rw [mem_sphere_zero_iff_norm, norm_rot90, mem_sphere_zero_iff_norm.mp u.2]

private noncomputable def cliffordGreatCircle (u : S1) (t : ℝ) : S1 :=
  TauCeti.sphereGreatCircle u ⟨rot90 u.1, sphereGreatCircle_rot90_mem u⟩ (inner_self_rot90 u.1) t

private noncomputable def cliffordLeg (b : Bool) (p : CliffordTorus) (t : ℝ) : CliffordTorus :=
  WithMetric.toWithMetric cliffordTorusMetric
    (if b then (cliffordGreatCircle p.ofWithMetric.1 t, p.ofWithMetric.2)
     else (p.ofWithMetric.1, cliffordGreatCircle p.ofWithMetric.2 t))

private lemma cliffordLeg_zero (b : Bool) (p : CliffordTorus) : cliffordLeg b p 0 = p := by
  apply WithMetric.ofWithMetric_injective; cases b <;> simp [cliffordLeg, cliffordGreatCircle]

private lemma contMDiff_cliffordLeg (b : Bool) (p : CliffordTorus) :
    ContMDiff 𝓘(ℝ) I2 ∞ (cliffordLeg b p) := by
  cases b
  · exact WithMetric.contMDiff_toWithMetric.comp
      (contMDiff_const.prodMk ((TauCeti.contMDiff_sphereGreatCircle _ _ _).of_le le_top))
  · exact WithMetric.contMDiff_toWithMetric.comp
      (((TauCeti.contMDiff_sphereGreatCircle _ _ _).of_le le_top).prodMk contMDiff_const)

private noncomputable def cliffordLegAmb (b : Bool) (p : CliffordTorus) (t : ℝ) : E4 :=
  if b then
    cliffordEmbL (-Real.sin t • p.ofWithMetric.1.1 + Real.cos t • rot90 p.ofWithMetric.1.1)
  else
    cliffordEmbR (-Real.sin t • p.ofWithMetric.2.1 + Real.cos t • rot90 p.ofWithMetric.2.1)

private noncomputable def cliffordLegAcc (b : Bool) (p : CliffordTorus) : E4 :=
  if b then cliffordEmbL (-p.ofWithMetric.1.1) else cliffordEmbR (-p.ofWithMetric.2.1)

private lemma mvfderiv_coe_cliffordLeg (b : Bool) (p : CliffordTorus) (t : ℝ) :
    mvfderiv I2 (fun q : CliffordTorus ↦ (cliffordTorusMap q : E4))
        (cliffordLeg b p t) (curveVelocity I2 (cliffordLeg b p) t) = cliffordLegAmb b p t := by
  have hcomp := hasDerivAt_comp_curve
    ((contMDiff_coe_cliffordTorusMap.mdifferentiable (by simp)) _)
    (hasMFDerivAt_curveVelocity ((contMDiff_cliffordLeg b p).mdifferentiable (by simp) t))
  have hgc (u : S1) : HasDerivAt (fun r ↦ Real.cos r • u.1 + Real.sin r • rot90 u.1)
      (-Real.sin t • u.1 + Real.cos t • rot90 u.1) t :=
    ((Real.hasDerivAt_cos t).smul_const _).fun_add ((Real.hasDerivAt_sin t).smul_const _)
  have hderiv : HasDerivAt (fun r ↦ (cliffordTorusMap (cliffordLeg b p r) : E4))
      (cliffordLegAmb b p t) t := by
    rw [show (fun r ↦ (cliffordTorusMap (cliffordLeg b p r) : E4)) = fun r ↦
        cliffordEmbL (cliffordLeg b p r).ofWithMetric.1.1 +
          cliffordEmbR (cliffordLeg b p r).ofWithMetric.2.1 from
      funext fun r ↦ cliffordTorusMap_coe_eq _]
    cases b
    · simpa [cliffordLeg, cliffordGreatCircle, cliffordLegAmb] using
        (hasDerivAt_const t (cliffordEmbL p.ofWithMetric.1.1)).fun_add
          (cliffordEmbR.hasFDerivAt.comp_hasDerivAt t (hgc p.ofWithMetric.2))
    · simpa [cliffordLeg, cliffordGreatCircle, cliffordLegAmb] using
        (cliffordEmbL.hasFDerivAt.comp_hasDerivAt t (hgc p.ofWithMetric.1)).fun_add
          (hasDerivAt_const t (cliffordEmbR p.ofWithMetric.2.1))
  exact hcomp.unique hderiv

private lemma hasDerivAt_cliffordLegAmb (b : Bool) (p : CliffordTorus) :
    HasDerivAt (cliffordLegAmb b p) (cliffordLegAcc b p) 0 := by
  have hv (u : S1) :
      HasDerivAt (fun r ↦ -Real.sin r • u.1 + Real.cos r • rot90 u.1) (-u.1) 0 := by
    simpa using ((Real.hasDerivAt_sin 0).neg.smul_const u.1).fun_add
      ((Real.hasDerivAt_cos 0).smul_const (rot90 u.1))
  cases b
  · exact cliffordEmbR.hasFDerivAt.comp_hasDerivAt 0 (hv p.ofWithMetric.2)
  · exact cliffordEmbL.hasFDerivAt.comp_hasDerivAt 0 (hv p.ofWithMetric.1)

private lemma cliffordAmbientImmersion_inner (q : CliffordTorus) (v w : TangentSpace I2 q) :
    inner ℝ v w =
      inner ℝ (mvfderiv I2 (fun r : CliffordTorus ↦ (cliffordTorusMap r : E4)) q v)
        (mvfderiv I2 (fun r : CliffordTorus ↦ (cliffordTorusMap r : E4)) q w) := by
  have h1 := isIsometricImmersion_cliffordTorusMap.inner_mfderiv q v w
  rw [TauCeti.inner_tangentSpace_sphere, mvfderiv_coe_comp_clifford,
    mvfderiv_coe_comp_clifford] at h1
  exact h1.symm

private lemma sectionCoord_curveVelocity_clifford (γ : ℝ → CliffordTorus)
    (hγ : ContMDiff 𝓘(ℝ) I2 ∞ γ) (t : ℝ) :
    DifferentiableAt ℝ
      (sectionCoord ℝ (F := EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1))
        γ (curveVelocity I2 γ) (γ t)) t :=
  differentiableAt_sectionCoord_curveVelocity γ (hγ.of_le (by simp)).contMDiffOn
    isOpen_univ (mem_univ t)

private lemma acceleration_cliffordLeg_zero (b : Bool) (p : CliffordTorus) :
    acceleration (leviCivitaConnection I2 CliffordTorus) (cliffordLeg b p) 0 = 0 := by
  have hγ := contMDiff_cliffordLeg b p
  have ha : HasDerivAt (fun r ↦ mvfderiv I2 (fun q : CliffordTorus ↦ (cliffordTorusMap q : E4))
      (cliffordLeg b p r) (curveVelocity I2 (cliffordLeg b p) r)) (cliffordLegAcc b p) 0 := by
    rw [show (fun r ↦ mvfderiv I2 (fun q : CliffordTorus ↦ (cliffordTorusMap q : E4))
        (cliffordLeg b p r) (curveVelocity I2 (cliffordLeg b p) r)) =
        cliffordLegAmb b p from funext (mvfderiv_coe_cliffordLeg b p)]
    exact hasDerivAt_cliffordLegAmb b p
  rw [acceleration_def]
  refine ext_inner_right ℝ fun w ↦ ?_
  rw [inner_zero_left,
    (isLeviCivitaConnection_leviCivitaConnection (I := I2)).inner_alongCurve_eq_inner
      (contMDiff_coe_cliffordTorusMap.contMDiffAt.of_le (by simp))
      cliffordAmbientImmersion_inner (hγ.mdifferentiable (by simp) 0)
      (sectionCoord_curveVelocity_clifford (cliffordLeg b p) hγ 0) ha w,
    mvfderiv_coe_cliffordTorusMap]
  cases b
  · simp only [cliffordLegAcc, Bool.false_eq_true, ↓reduceIte, cliffordEmbR,
      ContinuousLinearMap.comp_apply, smul_apply, ContinuousLinearMap.inr_apply,
      real_inner_smul_left, real_inner_smul_right, inner_cliffordLinearEmb, inner_zero_left,
      zero_add, inner_neg_left]
    rw [show p.ofWithMetric.2 = (cliffordLeg false p 0).ofWithMetric.2 by rw [cliffordLeg_zero],
      TauCeti.inner_coe_mvfderiv_subtypeVal_sphere]; ring
  · simp only [cliffordLegAcc, ↓reduceIte, cliffordEmbL,
      ContinuousLinearMap.comp_apply, smul_apply, ContinuousLinearMap.inl_apply,
      real_inner_smul_left, real_inner_smul_right, inner_cliffordLinearEmb, inner_zero_left,
      add_zero, inner_neg_left]
    rw [show p.ofWithMetric.1 = (cliffordLeg true p 0).ofWithMetric.1 by rw [cliffordLeg_zero],
      TauCeti.inner_coe_mvfderiv_subtypeVal_sphere]; ring

private lemma inner_secondFundamentalForm_cliffordLeg (b : Bool) (p : CliffordTorus)
    (z : TangentSpace (𝓡 3) (cliffordTorusMap (cliffordLeg b p 0))) :
    inner ℝ (manifoldSecondFundamentalForm I2 (𝓡 3) cliffordTorusMap (cliffordLeg b p 0)
        (curveVelocity I2 (cliffordLeg b p) 0) (curveVelocity I2 (cliffordLeg b p) 0)) z =
      inner ℝ (cliffordLegAcc b p) (mvfderiv (𝓡 3) ((↑) : S3 → E4)
        (cliffordTorusMap (cliffordLeg b p 0)) z) := by
  have hγ := contMDiff_cliffordLeg b p
  have hφ2 := isIsometricImmersion_cliffordTorusMap.of_le (by simp : (2 : ℕ∞ω) ≤ ∞)
  have hvel := sectionCoord_curveVelocity_clifford (cliffordLeg b p) hγ 0
  have hgauss := alongCurve_mfderiv_eq_mfderiv_alongCurve_add_secondFundamentalForm hφ2
    (hγ.mdifferentiable (by simp) 0) hvel
  have hacc : alongCurve (leviCivitaConnection I2 CliffordTorus)
      (cliffordLeg b p) (curveVelocity I2 (cliffordLeg b p)) 0 = 0 := by
    rw [← acceleration_def]; exact acceleration_cliffordLeg_zero b p
  rw [hacc, map_zero, zero_add] at hgauss; rw [← hgauss]
  have hV_coord : DifferentiableAt ℝ (sectionCoord ℝ (F := EuclideanSpace ℝ (Fin 3))
      (cliffordTorusMap ∘ cliffordLeg b p)
      (fun r ↦ mfderiv I2 (𝓡 3) cliffordTorusMap (cliffordLeg b p r)
        (curveVelocity I2 (cliffordLeg b p) r)) ((cliffordTorusMap ∘ cliffordLeg b p) 0)) 0 :=
    (hφ2.contMDiff.contMDiffAt).differentiableAt_sectionCoord_mfderiv le_rfl
      (hγ.mdifferentiable (by simp) 0) hvel
  have ha_S3 : HasDerivAt (fun r ↦ mvfderiv (𝓡 3) ((↑) : S3 → E4)
      (cliffordTorusMap (cliffordLeg b p r))
      (mfderiv I2 (𝓡 3) cliffordTorusMap (cliffordLeg b p r)
        (curveVelocity I2 (cliffordLeg b p) r))) (cliffordLegAcc b p) 0 := by
    rw [show (fun r ↦ mvfderiv (𝓡 3) ((↑) : S3 → E4) (cliffordTorusMap (cliffordLeg b p r))
        (mfderiv I2 (𝓡 3) cliffordTorusMap (cliffordLeg b p r)
          (curveVelocity I2 (cliffordLeg b p) r))) = cliffordLegAmb b p from
      funext fun r ↦ (mvfderiv_coe_comp_clifford _ _).trans (mvfderiv_coe_cliffordLeg b p r)]
    exact hasDerivAt_cliffordLegAmb b p
  exact (isLeviCivitaConnection_leviCivitaConnection (I := 𝓡 3)).inner_alongCurve_eq_inner
    (contMDiff_coe_sphere (m := 2) _) TauCeti.inner_tangentSpace_sphere
    ((contMDiff_cliffordTorusMap.mdifferentiable (by simp) _).comp 0
      (hγ.mdifferentiable (by simp) 0)) hV_coord ha_S3 z

private noncomputable def cliffordLegVel (b : Bool) (p : CliffordTorus) : TangentSpace I2 p :=
  Real.sqrt 2 • (tangentSpaceCast I2 (cliffordLeg b p 0) p (curveVelocity I2 (cliffordLeg b p) 0))

private noncomputable def cliffordOrthonormalPair (p : CliffordTorus) :
    OrthonormalBasis (Fin 2) ℝ (TangentSpace I2 p) :=
  let f : Fin 2 → TangentSpace I2 p := ![cliffordLegVel true p, cliffordLegVel false p]
  have hf_orth : Orthonormal ℝ f := by
    have hcast (q : CliffordTorus) (hq : q = p) (w : TangentSpace I2 q) :
        mvfderiv I2 (fun r : CliffordTorus ↦ (cliffordTorusMap r : E4)) p
            (tangentSpaceCast I2 q p w) =
          mvfderiv I2 (fun r : CliffordTorus ↦ (cliffordTorusMap r : E4)) q w := by
      subst hq; rfl
    have hamb (b : Bool) : mvfderiv I2 (fun r : CliffordTorus ↦ (cliffordTorusMap r : E4)) p
        (cliffordLegVel b p) =
        cliffordLinearEmb (if b then (rot90 p.ofWithMetric.1.1, 0)
          else (0, rot90 p.ofWithMetric.2.1)) := by
      dsimp only [cliffordLegVel]
      rw [map_smul, hcast _ (cliffordLeg_zero b p), mvfderiv_coe_cliffordLeg, cliffordLegAmb]
      cases b <;> simp [cliffordEmbL, cliffordEmbR, smul_smul]
    refine orthonormal_iff_ite.mpr fun i j ↦ ?_
    rw [cliffordAmbientImmersion_inner p (f i) (f j)]
    match i, j with
    | 0, 0 =>
      simp only [f, Matrix.cons_val_zero, hamb, ↓reduceIte]
      rw [inner_cliffordLinearEmb, inner_zero_left, add_zero, real_inner_self_eq_norm_sq,
        norm_rot90, mem_sphere_zero_iff_norm.mp p.ofWithMetric.1.2, one_pow]
    | 0, 1 =>
      simp only [f, Matrix.cons_val_zero, Matrix.cons_val_one, hamb, ↓reduceIte,
        Bool.false_eq_true, inner_cliffordLinearEmb, inner_zero_left, inner_zero_right, add_zero]
      rfl
    | 1, 0 =>
      simp only [f, Matrix.cons_val_zero, Matrix.cons_val_one, hamb, ↓reduceIte,
        Bool.false_eq_true, inner_cliffordLinearEmb, inner_zero_left, inner_zero_right, add_zero]
      rfl
    | 1, 1 =>
      simp only [f, Matrix.cons_val_zero, Matrix.cons_val_one, hamb, Bool.false_eq_true,
        ↓reduceIte]
      rw [inner_cliffordLinearEmb, inner_zero_left, zero_add, real_inner_self_eq_norm_sq,
        norm_rot90, mem_sphere_zero_iff_norm.mp p.ofWithMetric.2.2, one_pow]
  have hsp : ⊤ ≤ Submodule.span ℝ (Set.range f) :=
    le_of_eq (Submodule.eq_top_of_finrank_eq (by
      rw [finrank_span_eq_card hf_orth.linearIndependent, Fintype.card_fin,
        TauCeti.finrank_tangentSpace, Module.finrank_prod, finrank_euclideanSpace_fin])).symm
  OrthonormalBasis.mk hf_orth hsp

private lemma cliffordOrthonormalPair_apply (p : CliffordTorus) :
    cliffordOrthonormalPair p 0 = cliffordLegVel true p ∧
      cliffordOrthonormalPair p 1 = cliffordLegVel false p := by
  simp [cliffordOrthonormalPair]

private lemma inner_secondFundamentalForm_cliffordLeg_at_p (b : Bool) (p : CliffordTorus)
    (z : TangentSpace (𝓡 3) (cliffordTorusMap p)) :
    inner ℝ (manifoldSecondFundamentalForm I2 (𝓡 3) cliffordTorusMap p
        (cliffordLegVel b p) (cliffordLegVel b p)) z =
      inner ℝ ((2 : ℝ) • cliffordLegAcc b p)
        (mvfderiv (𝓡 3) ((↑) : S3 → E4) (cliffordTorusMap p) z) := by
  have hφ2p : ContMDiffAt I2 (𝓡 3) 2 cliffordTorusMap p :=
    contMDiff_cliffordTorusMap.contMDiffAt.of_le (by simp)
  have hcast : ∀ (q : CliffordTorus) (hq : q = p) (w : TangentSpace I2 q)
      (z' : TangentSpace (𝓡 3) (cliffordTorusMap q)), HEq z' z →
      inner ℝ (manifoldSecondFundamentalForm I2 (𝓡 3) cliffordTorusMap p
          (tangentSpaceCast I2 q p w) (tangentSpaceCast I2 q p w)) z =
        inner ℝ (manifoldSecondFundamentalForm I2 (𝓡 3) cliffordTorusMap q w w) z' ∧
      mvfderiv (𝓡 3) ((↑) : S3 → E4) (cliffordTorusMap q) z' =
        mvfderiv (𝓡 3) ((↑) : S3 → E4) (cliffordTorusMap p) z := by
    rintro q rfl w z' hz'; rcases heq_iff_eq.mp hz' with rfl; exact ⟨rfl, rfl⟩
  let z' : TangentSpace (𝓡 3) (cliffordTorusMap (cliffordLeg b p 0)) :=
    cast (by rw [cliffordLeg_zero b p]) z
  have hc := hcast _ (cliffordLeg_zero b p) (curveVelocity I2 (cliffordLeg b p) 0) z'
    (cast_heq _ _)
  dsimp only [cliffordLegVel]
  rw [manifoldSecondFundamentalForm_smul_left hφ2p, manifoldSecondFundamentalForm_smul_right hφ2p,
    smul_smul, Real.mul_self_sqrt (by norm_num), real_inner_smul_left, hc.1,
    inner_secondFundamentalForm_cliffordLeg b p z', hc.2, ← real_inner_smul_left]

/-- **Minimality of the Clifford torus in `S^3`**: its tension field vanishes identically. -/
theorem tensionField_cliffordTorusMap_eq_zero (p : CliffordTorus) :
    tensionField ((𝓡 1).prod (𝓡 1)) (𝓡 3) cliffordTorusMap p = 0 := by
  let b := cliffordOrthonormalPair p
  rw [tensionField_eq_sum_secondFundamentalForm
    (isIsometricImmersion_cliffordTorusMap.of_le (by simp)) p b, Fin.sum_univ_two,
    (cliffordOrthonormalPair_apply p).1, (cliffordOrthonormalPair_apply p).2]
  refine ext_inner_right ℝ fun z ↦ ?_
  rw [inner_add_left, inner_zero_left, inner_secondFundamentalForm_cliffordLeg_at_p true p z,
    inner_secondFundamentalForm_cliffordLeg_at_p false p z, ← inner_add_left]
  have hsum : (2 : ℝ) • cliffordLegAcc true p + (2 : ℝ) • cliffordLegAcc false p =
      (-2 : ℝ) • (cliffordTorusMap p : E4) := by
    rw [cliffordTorusMap_coe_eq]; simp [cliffordLegAcc, map_neg, smul_add, neg_smul]
  rw [hsum, real_inner_smul_left, TauCeti.inner_coe_mvfderiv_subtypeVal_sphere, mul_zero]

/-- **Mean curvature vector of the Clifford torus**: `H = 0` everywhere on `T^2 ↪ S^3`. -/
theorem meanCurvatureVector_cliffordTorusMap_eq_zero (p : CliffordTorus) :
    meanCurvatureVector ((𝓡 1).prod (𝓡 1)) (𝓡 3) cliffordTorusMap p = 0 := by
  rw [Manifold.meanCurvatureVector_def, tensionField_cliffordTorusMap_eq_zero, smul_zero]

/-- **Non-totally-geodesic witness for the Clifford torus**: at every point `p : T^2`, there
exists an orthonormal tangent basis `(e₁, e₂)` such that `‖II(e₁, e₁)‖ = 1` (in particular
`II(e₁, e₁) ≠ 0`), `II(e₂, e₂) = -II(e₁, e₁)`, and `II(e₁, e₂) = 0`. -/
theorem cliffordTorus_nonTotallyGeodesic_witness (p : CliffordTorus) :
    ∃ (e₁ e₂ : TangentSpace ((𝓡 1).prod (𝓡 1)) p), Orthonormal ℝ ![e₁, e₂] ∧
      manifoldSecondFundamentalForm ((𝓡 1).prod (𝓡 1)) (𝓡 3) cliffordTorusMap p e₁ e₁ ≠ 0 ∧
      ‖manifoldSecondFundamentalForm ((𝓡 1).prod (𝓡 1)) (𝓡 3) cliffordTorusMap p e₁ e₁‖ = 1 ∧
      manifoldSecondFundamentalForm ((𝓡 1).prod (𝓡 1)) (𝓡 3) cliffordTorusMap p e₂ e₂ =
        -manifoldSecondFundamentalForm ((𝓡 1).prod (𝓡 1)) (𝓡 3) cliffordTorusMap p e₁ e₁ ∧
      manifoldSecondFundamentalForm ((𝓡 1).prod (𝓡 1)) (𝓡 3) cliffordTorusMap p e₁ e₂ = 0 := by
  let b := cliffordOrthonormalPair p
  let e₁ := b 0; let e₂ := b 1
  have horth : Orthonormal ℝ ![e₁, e₂] := orthonormal_iff_ite.2 fun i j ↦ by
    fin_cases i <;> fin_cases j <;> simp [e₁, e₂, b.orthonormal.1]
  let n₀_amb : E4 :=
    (1 / Real.sqrt 2) • cliffordLinearEmb (-p.ofWithMetric.1.1, p.ofWithMetric.2.1)
  have hn₀_orth : inner ℝ (cliffordTorusMap p : E4) n₀_amb = 0 := by
    simp only [cliffordTorusMap, n₀_amb, real_inner_smul_left, real_inner_smul_right,
      inner_cliffordLinearEmb, inner_neg_right, real_inner_self_eq_norm_sq,
      mem_sphere_zero_iff_norm.mp p.ofWithMetric.1.2,
      mem_sphere_zero_iff_norm.mp p.ofWithMetric.2.2]; ring
  have hn₀_norm : ‖n₀_amb‖ = 1 := by
    rw [norm_eq_sqrt_real_inner, real_inner_smul_left, real_inner_smul_right,
      inner_cliffordLinearEmb, inner_neg_left, inner_neg_right, neg_neg,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
      mem_sphere_zero_iff_norm.mp p.ofWithMetric.1.2,
      mem_sphere_zero_iff_norm.mp p.ofWithMetric.2.2]
    have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hs : (1 / Real.sqrt 2) * ((1 / Real.sqrt 2) * (1 ^ 2 + 1 ^ 2)) = 1 := by
      field_simp; linarith
    rw [hs, Real.sqrt_one]
  let n₀ : TangentSpace (𝓡 3) (cliffordTorusMap p) :=
    (TauCeti.sphereTangentEquiv (cliffordTorusMap p)).symm ⟨n₀_amb,
      Submodule.mem_orthogonal_singleton_iff_inner_right.mpr hn₀_orth⟩
  have hn₀_coe : mvfderiv (𝓡 3) ((↑) : S3 → E4) (cliffordTorusMap p) n₀ = n₀_amb := by
    rw [mvfderiv_apply_eq_mfderiv_apply, ← TauCeti.coe_sphereTangentEquiv_apply,
      LinearIsometryEquiv.apply_symm_apply]
  have hn₀_unit : ‖n₀‖ = 1 := by rw [TauCeti.norm_tangentSpace_sphere, hn₀_coe, hn₀_norm]
  have hn₀_normal :
      n₀ ∈ (LinearMap.range (mfderiv I2 (𝓡 3) cliffordTorusMap p).toLinearMap)ᗮ := by
    rw [Submodule.mem_orthogonal]; rintro _ ⟨w, rfl⟩
    change inner ℝ (mfderiv I2 (𝓡 3) cliffordTorusMap p w) n₀ = 0
    rw [TauCeti.inner_tangentSpace_sphere, hn₀_coe, mvfderiv_coe_comp_clifford,
      mvfderiv_coe_cliffordTorusMap]
    simp only [n₀_amb, real_inner_smul_left, real_inner_smul_right, inner_cliffordLinearEmb,
      inner_neg_right]
    rw [real_inner_comm (p.ofWithMetric.1 : E2), real_inner_comm (p.ofWithMetric.2 : E2),
      TauCeti.inner_coe_mvfderiv_subtypeVal_sphere,
      TauCeti.inner_coe_mvfderiv_subtypeVal_sphere]; ring
  have hK_orth_dim : Module.finrank ℝ (LinearMap.range (mfderiv I2 (𝓡 3)
      cliffordTorusMap p).toLinearMap)ᗮ = 1 := by
    let K := LinearMap.range (mfderiv I2 (𝓡 3) cliffordTorusMap p).toLinearMap
    have hsum := K.finrank_add_finrank_orthogonal
    dsimp only [K] at hsum
    rw [LinearMap.finrank_range_of_inj
      (isIsometricImmersion_cliffordTorusMap.mfderiv_injective p)] at hsum
    simp only [TauCeti.finrank_tangentSpace, Module.finrank_prod, finrank_euclideanSpace_fin]
      at hsum
    omega
  have hII_sum : manifoldSecondFundamentalForm I2 (𝓡 3) cliffordTorusMap p e₁ e₁ +
      manifoldSecondFundamentalForm I2 (𝓡 3) cliffordTorusMap p e₂ e₂ = 0 := by
    have ht := tensionField_cliffordTorusMap_eq_zero p
    rw [tensionField_eq_sum_secondFundamentalForm
      (isIsometricImmersion_cliffordTorusMap.of_le (by simp)) p b, Fin.sum_univ_two] at ht
    exact ht
  have hII22 : manifoldSecondFundamentalForm I2 (𝓡 3) cliffordTorusMap p e₂ e₂ =
      -manifoldSecondFundamentalForm I2 (𝓡 3) cliffordTorusMap p e₁ e₁ :=
    eq_neg_of_add_eq_zero_right hII_sum
  have hinner11 : inner ℝ n₀
      (manifoldSecondFundamentalForm I2 (𝓡 3) cliffordTorusMap p e₁ e₁) = 1 := by
    rw [real_inner_comm]
    change inner ℝ (manifoldSecondFundamentalForm I2 (𝓡 3) cliffordTorusMap p (b 0) (b 0)) n₀ = 1
    rw [(cliffordOrthonormalPair_apply p).1,
      inner_secondFundamentalForm_cliffordLeg_at_p true p n₀, hn₀_coe]
    simp only [n₀_amb, cliffordLegAcc, ↓reduceIte, cliffordEmbL, ContinuousLinearMap.comp_apply,
      smul_apply, ContinuousLinearMap.inl_apply, real_inner_smul_left,
      real_inner_smul_right, inner_cliffordLinearEmb, inner_neg_left, inner_neg_right,
      inner_zero_left, add_zero, neg_neg, real_inner_self_eq_norm_sq,
      mem_sphere_zero_iff_norm.mp p.ofWithMetric.1.2]
    have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num); field_simp; linarith
  have hII11_eq : manifoldSecondFundamentalForm I2 (𝓡 3) cliffordTorusMap p e₁ e₁ = n₀ := by
    rw [mem_orthogonal_eq_smul_of_finrank_eq_one hK_orth_dim hn₀_normal hn₀_unit
      (Manifold.manifoldSecondFundamentalForm_mem_orthogonal _ _ _ _), hinner11, one_smul]
  have hII11_norm : ‖manifoldSecondFundamentalForm I2 (𝓡 3) cliffordTorusMap p e₁ e₁‖ = 1 := by
    rw [hII11_eq, hn₀_unit]
  have hII11_ne : manifoldSecondFundamentalForm I2 (𝓡 3) cliffordTorusMap p e₁ e₁ ≠ 0 :=
    fun h0 ↦ by rw [h0, norm_zero] at hII11_norm; norm_num at hII11_norm
  have h3 := isIsometricImmersion_cliffordTorusMap.of_le (by norm_num : (3 : ℕ∞ω) ≤ ∞)
  have hgauss := sectionalCurvature_sub_ambient_eq_of_orthonormal h3 p horth
  have hsec_T := sectionalCurvature_cliffordTorus_eq_zero p e₁ e₂
  have hsec_S : (leviCivitaConnection (𝓡 3) S3).sectionalCurvature
      (isMetricCompatible_leviCivitaConnection (𝓡 3)) (cliffordTorusMap p)
      (mfderiv I2 (𝓡 3) cliffordTorusMap p e₁) (mfderiv I2 (𝓡 3) cliffordTorusMap p e₂) = 1 :=
    (TauCeti.hasConstantSectionalCurvature_sphere.hasSectionalCurvatureAt
      (cliffordTorusMap p)).sectionalCurvature_eq _ _
      (linearIndependent_mfderiv_pair_of_isIsometricImmersion h3 p horth.linearIndependent)
  rw [hsec_T, hsec_S, hII22, hII11_eq, inner_neg_right, real_inner_self_eq_norm_sq,
    hn₀_unit, one_pow] at hgauss
  have hII12_sq0 : ‖manifoldSecondFundamentalForm I2 (𝓡 3) cliffordTorusMap p e₁ e₂‖ ^ 2 = 0 := by
    linarith
  have hII12_norm0 : ‖manifoldSecondFundamentalForm I2 (𝓡 3) cliffordTorusMap p e₁ e₂‖ = 0 :=
    sq_eq_zero_iff.mp hII12_sq0
  exact ⟨e₁, e₂, horth, hII11_ne, hII11_norm, hII22, norm_eq_zero.mp hII12_norm0⟩

end CliffordTorusWitness

end RiemannianGeometry

end
