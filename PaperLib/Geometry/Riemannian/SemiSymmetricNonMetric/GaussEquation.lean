module

public import PaperLib.Geometry.Riemannian.CodimOneGauss
public import PaperLib.Geometry.Riemannian.SemiSymmetricNonMetric.Submanifold

-- Only used for definitional access to `euclid3BasisVec` in the Euclidean witness proofs.
import all PaperLib.Geometry.Riemannian.SemiSymmetricConnection
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.VectorSpace

/-!
# Gauss and Ricci Equations for Submanifolds with Semi-Symmetric Non-Metric Connections

Pullback identity for the Agashe–Chafle `(0, 2)`-tensor `s`, curved-ambient and constant
sectional curvature Gauss equations, standard, opposite, and symmetrized Ricci contractions along
isometric immersions `φ : (M, g) → (N, ḡ)`, and concrete flat (`ℝ² ↪ ℝ³`) and curved spherical
(`S² ↪ ℝ³`) witnesses.

## Main declarations

* **Agashe–Chafle tensor pullback & Gauss / Ricci equations**:
  `CovariantDerivative.agasheChafleSTensor_pullback`,
  `CovariantDerivative.inner_curvatureTensor_ssnm_submanifold`,
  `CovariantDerivative.inner_curvatureTensor_ssnm_submanifold_of_normalProj_eq_zero`,
  `CovariantDerivative.inner_curvatureTensor_ssnm_of_hasSectionalCurvatureAt`,
  `CovariantDerivative.ricciTensor_ssnm_submanifold`,
  `CovariantDerivative.ricciTensor_ssnm_of_hasSectionalCurvatureAt`,
  `CovariantDerivative.oppositeRicciTensor_ssnm_of_hasSectionalCurvatureAt`,
  `CovariantDerivative.symmetrizedRicciTensor_ssnm_of_hasSectionalCurvatureAt`.
* **Concrete witnesses**:
  `CovariantDerivative.euclideanSpaceIncl_two_three_ssnm_witness`,
  `CovariantDerivative.sphere_two_ssnm_witness`.

## References

* N. S. Agashe and M. R. Chafle, *On submanifolds of a Riemannian manifold with a semi-symmetric
  non-metric connection*, Tensor (N.S.) 55 (1994), no. 2, 120–130.
* N. S. Agashe and M. R. Chafle, *A semi-symmetric non-metric connection on a Riemannian manifold*,
  Indian J. Pure Appl. Math. 23 (1992), 399–409.
-/

public section

open Bundle FiberBundle Function Metric Module Set TauCeti.Manifold VectorField
open PaperLib.Geometry.Riemannian
open scoped ContDiff InnerProductSpace Manifold Topology

noncomputable section

namespace CovariantDerivative

/-! ### Section 3: Pullback of the Agashe–Chafle tensor `s` and Gauss / Ricci equations -/

section GaussEquations

variable
  {E_M : Type*} [NormedAddCommGroup E_M] [NormedSpace ℝ E_M] [FiniteDimensional ℝ E_M]
  {H_M : Type*} [TopologicalSpace H_M] {I_M : ModelWithCorners ℝ E_M H_M}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H_M M] [T2Space M] [I_M.Boundaryless]
  [IsManifold I_M ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace I_M x)]
  [IsContMDiffRiemannianBundle I_M ∞ E_M (fun x : M ↦ TangentSpace I_M x)]
  {E_N : Type*} [NormedAddCommGroup E_N] [NormedSpace ℝ E_N] [FiniteDimensional ℝ E_N]
  {H_N : Type*} [TopologicalSpace H_N] {I_N : ModelWithCorners ℝ E_N H_N}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H_N N] [T2Space N]
  [IsManifold I_N ∞ N] [RiemannianBundle (fun y : N ↦ TangentSpace I_N y)]
  [IsContMDiffRiemannianBundle I_N ∞ E_N (fun y : N ↦ TangentSpace I_N y)]

omit [T2Space N] in
private lemma agasheChafleSTensor_pullback_hom
    {φ : C^∞⟮I_M, M; I_N, N⟯} (hφ : IsIsometricImmersion I_M I_N ∞ φ)
    {P : Π y : N, TangentSpace I_N y} (hP : CMDiff ∞ (T% P))
    (x : M) (u v : TangentSpace I_M x) :
    agasheChafleSTensor I_N N P (φ x) (mfderiv I_M I_N φ x u) (mfderiv I_M I_N φ x v) =
      agasheChafleSTensor I_M M (ssnmTangentialProj I_M I_N φ P) x u v -
        ⟪TauCeti.Manifold.manifoldSecondFundamentalForm I_M I_N φ x u v,
          ssnmNormalProj I_M I_N φ P x⟫_ℝ := by
  let _ : IsManifold I_M (∞ + 1) M := by simpa using ‹IsManifold I_M ∞ M›
  let _ : IsManifold I_N (∞ + 1) N := by simpa using ‹IsManifold I_N ∞ N›
  let _ : IsManifold I_M 2 M := IsManifold.of_le (m := 2) (n := ∞) (by simp)
  let _ : IsContMDiffRiemannianBundle I_M 1 E_M (fun y : M ↦ TangentSpace I_M y) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  let _ : IsManifold I_N 2 N := IsManifold.of_le (m := 2) (n := ∞) (by simp)
  let _ : IsContMDiffRiemannianBundle I_N 1 E_N (fun y : N ↦ TangentSpace I_N y) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  let _ : ContMDiffVectorBundle ∞ E_N (TangentSpace I_N : N → Type _) I_N :=
    TangentBundle.contMDiffVectorBundle
  let _ : ContMDiffVectorBundle ∞ E_N ((φ : M → N) *ᵖ (TangentSpace I_N : N → Type _)) I_M :=
    ContMDiffVectorBundle.pullback E_N (TangentSpace I_N : N → Type _) I_M φ
  let Ptop : Π y : M, TangentSpace I_M y := ssnmTangentialProj I_M I_N φ P
  let PperpPb : Π y : M, ((φ : M → N) *ᵖ (TangentSpace I_N : N → Type _)) y :=
    ssnmNormalProj I_M I_N φ P
  let Ppb : Π y : M, ((φ : M → N) *ᵖ (TangentSpace I_N : N → Type _)) y := fun y ↦ P (φ y)
  let s₁ : Π y : M, ((φ : M → N) *ᵖ (TangentSpace I_N : N → Type _)) y :=
    fun y ↦ mfderiv I_M I_N φ y (Ptop y)
  have hPtop : CMDiff ∞ (T% Ptop) := contMDiff_ssnmTangentialProj (by simpa using hφ.contMDiff) hP
  have hs₁_d : MDifferentiableAt I_M (I_M.prod 𝓘(ℝ, E_N))
      (fun y ↦ TotalSpace.mk' E_N (E := (φ : M → N) *ᵖ (TangentSpace I_N : N → Type _)) y
        (s₁ y)) x :=
    ((Bundle.Pullback.contMDiff_iff φ φ.contMDiff).mpr
      ⟨contMDiff_id, (φ.contMDiff.contMDiff_tangentMap (m := ∞) le_rfl).comp hPtop⟩ x
      ).mdifferentiableAt (by simp)
  have hs₂_d : MDifferentiableAt I_M (I_M.prod 𝓘(ℝ, E_N))
      (fun y ↦ TotalSpace.mk' E_N (E := (φ : M → N) *ᵖ (TangentSpace I_N : N → Type _)) y
        (PperpPb y)) x :=
    (contMDiff_ssnmNormalProj (by simpa using hφ) hP x).mdifferentiableAt (by simp)
  have hsplit : Ppb = s₁ + PperpPb :=
    funext fun y ↦ (mfderiv_ssnmTangentialProj_add_ssnmNormalProj hφ P y).symm
  have hcomp : leviCivitaConnection I_N N P (φ x) (mfderiv I_M I_N φ x u) =
      pullbackCovDeriv I_M I_N φ s₁ x u + pullbackCovDeriv I_M I_N φ PperpPb x u := by
    rw [← pullback_comp_apply (leviCivitaConnection I_N N) φ
      (φ.contMDiff.mdifferentiable (by simp) x) (hP.mdifferentiable (by simp) (φ x)) u,
      pullbackCovDeriv_def, pullbackCovDeriv_def]
    change (((leviCivitaConnection I_N N).pullback I_M φ) Ppb x u : TangentSpace I_N (φ x)) =
      (((leviCivitaConnection I_N N).pullback I_M φ) s₁ x u : TangentSpace I_N (φ x)) +
        (((leviCivitaConnection I_N N).pullback I_M φ) PperpPb x u : TangentSpace I_N (φ x))
    rw [hsplit, ((leviCivitaConnection I_N N).pullback I_M φ).isCovariantDerivativeOnUniv.add
      hs₁_d hs₂_d, add_apply]
  have hgauss := pullback_leviCivitaConnection_mfderiv_eq_add_manifoldSecondFundamentalForm
    (φ := φ) (hφ.of_le (by simp)) (hPtop.mdifferentiable (by simp) x) u
  have hwein := pullback_leviCivitaConnection_normal_eq_weingarten (φ := φ) hφ hs₂_d
    (Filter.Eventually.of_forall fun y ↦ ssnmNormalProj_mem_orthogonal φ P y) u
  rw [agasheChafleSTensor_apply, agasheChafleSTensor_apply, hcomp, hgauss, hwein,
    inner_add_left, inner_add_left, inner_add_left, inner_neg_left,
    hφ.inner_mfderiv, hφ.inner_mfderiv, inner_manifoldSecondFundamentalForm_mfderiv_eq_zero,
    inner_normalCovDeriv_mfderiv_eq_zero,
    inner_immersionShapeOperator_apply (hφ.contMDiff.contMDiffAt.of_le (by simp)),
    inner_ssnmTangentialProj, inner_ssnmTangentialProj]
  ring

omit [T2Space N] in
/-- **Pullback relation for the Agashe–Chafle `(0, 2)`-tensor**:
`s̄_{φ x}(dφ_x u, dφ_x v) = s_x(u, v) - ⟪II_φ(x)(u, v), P^⊥(x)⟫`. -/
theorem agasheChafleSTensor_pullback
    {φ : M → N} (hφ : IsIsometricImmersion I_M I_N ∞ φ)
    {P : Π y : N, TangentSpace I_N y} (hP : CMDiff ∞ (T% P))
    (x : M) (u v : TangentSpace I_M x) :
    agasheChafleSTensor I_N N P (φ x) (mfderiv I_M I_N φ x u) (mfderiv I_M I_N φ x v) =
      agasheChafleSTensor I_M M (ssnmTangentialProj I_M I_N φ P) x u v -
        ⟪TauCeti.Manifold.manifoldSecondFundamentalForm I_M I_N φ x u v,
          ssnmNormalProj I_M I_N φ P x⟫_ℝ :=
  agasheChafleSTensor_pullback_hom (φ := ⟨φ, hφ.contMDiff⟩) hφ hP x u v

/-- **Curved-ambient Gauss equation** for Agashe–Chafle semi-symmetric non-metric connections. -/
theorem inner_curvatureTensor_ssnm_submanifold
    {φ : M → N} (hφ : IsIsometricImmersion I_M I_N ∞ φ)
    {P : Π y : N, TangentSpace I_N y} (hP : CMDiff ∞ (T% P))
    [ContMDiffCovariantDerivative (semiSymmetricNonMetricConnection I_N N P) ∞]
    [ContMDiffCovariantDerivative
      (semiSymmetricNonMetricConnection I_M M (ssnmTangentialProj I_M I_N φ P)) ∞]
    (x : M) (u v w z : TangentSpace I_M x) :
    ⟪(semiSymmetricNonMetricConnection I_M M
          (ssnmTangentialProj I_M I_N φ P)).curvatureTensor x u v w, z⟫_ℝ =
      ⟪(semiSymmetricNonMetricConnection I_N N P).curvatureTensor (φ x)
            (mfderiv I_M I_N φ x u) (mfderiv I_M I_N φ x v) (mfderiv I_M I_N φ x w),
          mfderiv I_M I_N φ x z⟫_ℝ +
        ⟪TauCeti.Manifold.manifoldSecondFundamentalForm I_M I_N φ x v w,
          TauCeti.Manifold.manifoldSecondFundamentalForm I_M I_N φ x u z⟫_ℝ -
        ⟪TauCeti.Manifold.manifoldSecondFundamentalForm I_M I_N φ x u w,
          TauCeti.Manifold.manifoldSecondFundamentalForm I_M I_N φ x v z⟫_ℝ +
        ⟪TauCeti.Manifold.manifoldSecondFundamentalForm I_M I_N φ x u w,
          ssnmNormalProj I_M I_N φ P x⟫_ℝ *
          ⟪v, z⟫_ℝ -
        ⟪TauCeti.Manifold.manifoldSecondFundamentalForm I_M I_N φ x v w,
          ssnmNormalProj I_M I_N φ P x⟫_ℝ *
          ⟪u, z⟫_ℝ := by
  have : IsManifold I_M (∞ + 1) M := by simpa using ‹IsManifold I_M ∞ M›
  have hPtop : CMDiff ∞ (T% (ssnmTangentialProj I_M I_N φ P)) :=
    contMDiff_ssnmTangentialProj (by simpa using hφ.contMDiff) hP
  rw [inner_curvatureTensor_semiSymmetricNonMetricConnection hPtop x u v w z,
    inner_curvatureTensor_eq_ambient_add_secondFundamentalForm (hφ.of_le (by simp)) x u v w z,
    inner_curvatureTensor_semiSymmetricNonMetricConnection hP (φ x)
      (mfderiv I_M I_N φ x u) (mfderiv I_M I_N φ x v) (mfderiv I_M I_N φ x w)
      (mfderiv I_M I_N φ x z),
    agasheChafleSTensor_pullback hφ hP x u w, agasheChafleSTensor_pullback hφ hP x v w,
    hφ.inner_mfderiv x v z, hφ.inner_mfderiv x u z]
  ring

/-- **Tangential-generator case**: when `P^⊥(x) = 0`, the classical Gauss equation holds
unchanged for the Agashe–Chafle curvature tensors. -/
theorem inner_curvatureTensor_ssnm_submanifold_of_normalProj_eq_zero
    {φ : M → N} (hφ : IsIsometricImmersion I_M I_N ∞ φ)
    {P : Π y : N, TangentSpace I_N y} (hP : CMDiff ∞ (T% P))
    [ContMDiffCovariantDerivative (semiSymmetricNonMetricConnection I_N N P) ∞]
    [ContMDiffCovariantDerivative
      (semiSymmetricNonMetricConnection I_M M (ssnmTangentialProj I_M I_N φ P)) ∞]
    {x : M} (hperp : ssnmNormalProj I_M I_N φ P x = 0) (u v w z : TangentSpace I_M x) :
    ⟪(semiSymmetricNonMetricConnection I_M M
          (ssnmTangentialProj I_M I_N φ P)).curvatureTensor x u v w, z⟫_ℝ =
      ⟪(semiSymmetricNonMetricConnection I_N N P).curvatureTensor (φ x)
            (mfderiv I_M I_N φ x u) (mfderiv I_M I_N φ x v) (mfderiv I_M I_N φ x w),
          mfderiv I_M I_N φ x z⟫_ℝ +
        ⟪TauCeti.Manifold.manifoldSecondFundamentalForm I_M I_N φ x v w,
          TauCeti.Manifold.manifoldSecondFundamentalForm I_M I_N φ x u z⟫_ℝ -
        ⟪TauCeti.Manifold.manifoldSecondFundamentalForm I_M I_N φ x u w,
          TauCeti.Manifold.manifoldSecondFundamentalForm I_M I_N φ x v z⟫_ℝ := by
  rw [inner_curvatureTensor_ssnm_submanifold hφ hP x u v w z, hperp]; simp

/-- **Constant ambient sectional curvature Gauss equation** for Agashe–Chafle connections. -/
theorem inner_curvatureTensor_ssnm_of_hasSectionalCurvatureAt
    {φ : M → N} (hφ : IsIsometricImmersion I_M I_N ∞ φ)
    {P : Π y : N, TangentSpace I_N y} (hP : CMDiff ∞ (T% P))
    [ContMDiffCovariantDerivative
      (semiSymmetricNonMetricConnection I_M M (ssnmTangentialProj I_M I_N φ P)) ∞]
    {x : M} {c : ℝ}
    (hc : (leviCivitaConnection I_N N).HasSectionalCurvatureAt
      (isMetricCompatible_leviCivitaConnection I_N) (φ x) c)
    (u v w z : TangentSpace I_M x) :
    ⟪(semiSymmetricNonMetricConnection I_M M
          (ssnmTangentialProj I_M I_N φ P)).curvatureTensor x u v w, z⟫_ℝ =
      c * (⟪u, z⟫_ℝ * ⟪v, w⟫_ℝ - ⟪u, w⟫_ℝ * ⟪v, z⟫_ℝ) +
        agasheChafleSTensor I_M M (ssnmTangentialProj I_M I_N φ P) x u w * ⟪v, z⟫_ℝ -
        agasheChafleSTensor I_M M (ssnmTangentialProj I_M I_N φ P) x v w * ⟪u, z⟫_ℝ +
        ⟪TauCeti.Manifold.manifoldSecondFundamentalForm I_M I_N φ x v w,
          TauCeti.Manifold.manifoldSecondFundamentalForm I_M I_N φ x u z⟫_ℝ -
        ⟪TauCeti.Manifold.manifoldSecondFundamentalForm I_M I_N φ x u w,
          TauCeti.Manifold.manifoldSecondFundamentalForm I_M I_N φ x v z⟫_ℝ := by
  have : IsManifold I_M (∞ + 1) M := by simpa using ‹IsManifold I_M ∞ M›
  have hPtop : CMDiff ∞ (T% (ssnmTangentialProj I_M I_N φ P)) :=
    contMDiff_ssnmTangentialProj (by simpa using hφ.contMDiff) hP
  rw [inner_curvatureTensor_semiSymmetricNonMetricConnection hPtop x u v w z,
    inner_curvatureTensor_eq_ambient_add_secondFundamentalForm (hφ.of_le (by simp)) x u v w z,
    hc.curvatureTensor_eq_smul_inner_sub (torsion_leviCivitaConnection_eq_zero I_N)
      (mfderiv I_M I_N φ x u) (mfderiv I_M I_N φ x v) (mfderiv I_M I_N φ x w)]
  simp only [real_inner_smul_left, inner_sub_left, hφ.inner_mfderiv]
  ring

omit [T2Space N] in
private lemma sum_inner_secondFundamentalForm_diag {ι : Type*} [Fintype ι]
    {φ : M → N} (hφ : IsIsometricImmersion I_M I_N ∞ φ) (x : M)
    (b : OrthonormalBasis ι ℝ (TangentSpace I_M x)) (u v : TangentSpace I_M x) :
    (∑ i, ⟪TauCeti.Manifold.manifoldSecondFundamentalForm I_M I_N φ x u v,
        TauCeti.Manifold.manifoldSecondFundamentalForm I_M I_N φ x (b i) (b i)⟫_ℝ =
      ⟪∑ i, TauCeti.Manifold.manifoldSecondFundamentalForm I_M I_N φ x (b i) (b i),
        TauCeti.Manifold.manifoldSecondFundamentalForm I_M I_N φ x u v⟫_ℝ) ∧
    (∑ i, ⟪TauCeti.Manifold.manifoldSecondFundamentalForm I_M I_N φ x (b i) v,
        TauCeti.Manifold.manifoldSecondFundamentalForm I_M I_N φ x u (b i)⟫_ℝ =
      ∑ i, ⟪TauCeti.Manifold.manifoldSecondFundamentalForm I_M I_N φ x (b i) u,
        TauCeti.Manifold.manifoldSecondFundamentalForm I_M I_N φ x (b i) v⟫_ℝ) := by
  have hφ2 : ContMDiffAt I_M I_N 2 φ x := hφ.contMDiff.contMDiffAt.of_le (by simp)
  refine ⟨by rw [← inner_sum, real_inner_comm], Finset.sum_congr rfl fun i _ ↦ ?_⟩
  rw [TauCeti.Manifold.manifoldSecondFundamentalForm_symm hφ2 u (b i), real_inner_comm]

/-- **Standard Ricci contraction** for an isometric immersion into an ambient manifold carrying an
Agashe–Chafle connection, expanded in any orthonormal basis `b` of `T_x M`. -/
theorem ricciTensor_ssnm_submanifold {ι : Type*} [Fintype ι]
    {φ : M → N} (hφ : IsIsometricImmersion I_M I_N ∞ φ)
    {P : Π y : N, TangentSpace I_N y} (hP : CMDiff ∞ (T% P))
    [ContMDiffCovariantDerivative (semiSymmetricNonMetricConnection I_N N P) ∞]
    [ContMDiffCovariantDerivative
      (semiSymmetricNonMetricConnection I_M M (ssnmTangentialProj I_M I_N φ P)) ∞]
    (x : M) (b : OrthonormalBasis ι ℝ (TangentSpace I_M x)) (u v : TangentSpace I_M x) :
    (semiSymmetricNonMetricConnection I_M M
        (ssnmTangentialProj I_M I_N φ P)).ricciTensor x u v =
      ∑ i, ⟪(semiSymmetricNonMetricConnection I_N N P).curvatureTensor (φ x)
              (mfderiv I_M I_N φ x (b i)) (mfderiv I_M I_N φ x u) (mfderiv I_M I_N φ x v),
            mfderiv I_M I_N φ x (b i)⟫_ℝ +
        ⟪∑ i, TauCeti.Manifold.manifoldSecondFundamentalForm I_M I_N φ x (b i) (b i),
          TauCeti.Manifold.manifoldSecondFundamentalForm I_M I_N φ x u v⟫_ℝ -
        ∑ i, ⟪TauCeti.Manifold.manifoldSecondFundamentalForm I_M I_N φ x (b i) u,
          TauCeti.Manifold.manifoldSecondFundamentalForm I_M I_N φ x (b i) v⟫_ℝ -
        ((Module.finrank ℝ E_M : ℝ) - 1) *
          ⟪TauCeti.Manifold.manifoldSecondFundamentalForm I_M I_N φ x u v,
            ssnmNormalProj I_M I_N φ P x⟫_ℝ := by
  have hφ2 : ContMDiffAt I_M I_N 2 φ x := hφ.contMDiff.contMDiffAt.of_le (by simp)
  have hcard : (Fintype.card ι : ℝ) = Module.finrank ℝ E_M := by
    exact_mod_cast (Module.finrank_eq_card_basis b.toBasis).symm
  have hsum_II : ∑ i, ⟪TauCeti.Manifold.manifoldSecondFundamentalForm I_M I_N φ x (b i) v,
      ssnmNormalProj I_M I_N φ P x⟫_ℝ * ⟪u, b i⟫_ℝ =
      ⟪TauCeti.Manifold.manifoldSecondFundamentalForm I_M I_N φ x u v,
        ssnmNormalProj I_M I_N φ P x⟫_ℝ := by
    let L : TangentSpace I_M x →ₗ[ℝ] ℝ :=
      (innerₗ (TangentSpace I_N (φ x)) (ssnmNormalProj I_M I_N φ P x)).comp
        ((TauCeti.Manifold.manifoldSecondFundamentalFormBilin I_M I_N hφ2).flip v)
    calc ∑ i, ⟪TauCeti.Manifold.manifoldSecondFundamentalForm I_M I_N φ x (b i) v,
            ssnmNormalProj I_M I_N φ P x⟫_ℝ * ⟪u, b i⟫_ℝ
        = ∑ i, ⟪b i, u⟫_ℝ • L (b i) := Finset.sum_congr rfl fun i _ ↦ by
            simp only [L, LinearMap.comp_apply, LinearMap.flip_apply,
              TauCeti.Manifold.manifoldSecondFundamentalFormBilin_apply, innerₗ_apply_apply,
              real_inner_comm (ssnmNormalProj I_M I_N φ P x), smul_eq_mul,
              real_inner_comm u (b i)]
            ring
      _ = L (∑ i, ⟪b i, u⟫_ℝ • b i) := by simp only [map_sum, map_smul]
      _ = ⟪TauCeti.Manifold.manifoldSecondFundamentalForm I_M I_N φ x u v,
            ssnmNormalProj I_M I_N φ P x⟫_ℝ := by
          rw [b.sum_repr' u]; simp [L, real_inner_comm]
  obtain ⟨hsum_H, hsum_diag⟩ := sum_inner_secondFundamentalForm_diag hφ x b u v
  rw [(semiSymmetricNonMetricConnection I_M M
    (ssnmTangentialProj I_M I_N φ P)).ricciTensor_eq_sum_inner x b u v]
  have hterm (i : ι) :
      ⟪b i, (semiSymmetricNonMetricConnection I_M M
          (ssnmTangentialProj I_M I_N φ P)).curvatureTensor x (b i) u v⟫_ℝ =
        ⟪(semiSymmetricNonMetricConnection I_N N P).curvatureTensor (φ x)
            (mfderiv I_M I_N φ x (b i)) (mfderiv I_M I_N φ x u) (mfderiv I_M I_N φ x v),
          mfderiv I_M I_N φ x (b i)⟫_ℝ +
        ⟪TauCeti.Manifold.manifoldSecondFundamentalForm I_M I_N φ x u v,
          TauCeti.Manifold.manifoldSecondFundamentalForm I_M I_N φ x (b i) (b i)⟫_ℝ -
        ⟪TauCeti.Manifold.manifoldSecondFundamentalForm I_M I_N φ x (b i) v,
          TauCeti.Manifold.manifoldSecondFundamentalForm I_M I_N φ x u (b i)⟫_ℝ +
        ⟪TauCeti.Manifold.manifoldSecondFundamentalForm I_M I_N φ x (b i) v,
          ssnmNormalProj I_M I_N φ P x⟫_ℝ *
          ⟪u, b i⟫_ℝ -
        ⟪TauCeti.Manifold.manifoldSecondFundamentalForm I_M I_N φ x u v,
          ssnmNormalProj I_M I_N φ P x⟫_ℝ *
          ⟪b i, b i⟫_ℝ := by
    conv_lhs => rw [real_inner_comm]
    exact inner_curvatureTensor_ssnm_submanifold hφ hP x (b i) u v (b i)
  simp only [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, hsum_H, hsum_diag, hsum_II,
    real_inner_self_eq_norm_sq, b.orthonormal.1, one_pow, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, mul_one, hcard]
  ring

private theorem ricciTensor_leviCivitaConnection_of_hasSectionalCurvatureAt {ι : Type*} [Fintype ι]
    {φ : M → N} (hφ : IsIsometricImmersion I_M I_N ∞ φ) {x : M} {c : ℝ}
    (hc : (leviCivitaConnection I_N N).HasSectionalCurvatureAt
      (isMetricCompatible_leviCivitaConnection I_N) (φ x) c)
    (b : OrthonormalBasis ι ℝ (TangentSpace I_M x)) (u v : TangentSpace I_M x) :
    (leviCivitaConnection I_M M).ricciTensor x u v =
      ((Module.finrank ℝ E_M : ℝ) - 1) * c * ⟪u, v⟫_ℝ +
        ⟪∑ i, TauCeti.Manifold.manifoldSecondFundamentalForm I_M I_N φ x (b i) (b i),
          TauCeti.Manifold.manifoldSecondFundamentalForm I_M I_N φ x u v⟫_ℝ -
        ∑ i, ⟪TauCeti.Manifold.manifoldSecondFundamentalForm I_M I_N φ x (b i) u,
          TauCeti.Manifold.manifoldSecondFundamentalForm I_M I_N φ x (b i) v⟫_ℝ := by
  have hcard : (Fintype.card ι : ℝ) = Module.finrank ℝ E_M := by
    exact_mod_cast (Module.finrank_eq_card_basis b.toBasis).symm
  have hsum_uv : ∑ i, ⟪b i, v⟫_ℝ * ⟪u, b i⟫_ℝ = ⟪u, v⟫_ℝ := by
    simpa only [real_inner_comm u (b _), mul_comm] using b.sum_inner_mul_inner u v
  obtain ⟨hsum_H, hsum_diag⟩ := sum_inner_secondFundamentalForm_diag hφ x b u v
  rw [(leviCivitaConnection I_M M).ricciTensor_eq_sum_inner x b u v]
  have hterm (i : ι) :
      ⟪b i, (leviCivitaConnection I_M M).curvatureTensor x (b i) u v⟫_ℝ =
        c * (⟪b i, b i⟫_ℝ * ⟪u, v⟫_ℝ - ⟪b i, v⟫_ℝ * ⟪u, b i⟫_ℝ) +
        ⟪TauCeti.Manifold.manifoldSecondFundamentalForm I_M I_N φ x u v,
          TauCeti.Manifold.manifoldSecondFundamentalForm I_M I_N φ x (b i) (b i)⟫_ℝ -
        ⟪TauCeti.Manifold.manifoldSecondFundamentalForm I_M I_N φ x (b i) v,
          TauCeti.Manifold.manifoldSecondFundamentalForm I_M I_N φ x u (b i)⟫_ℝ := by
    conv_lhs => rw [real_inner_comm]
    rw [inner_curvatureTensor_eq_ambient_add_secondFundamentalForm (hφ.of_le (by simp)) x
        (b i) u v (b i),
      hc.curvatureTensor_eq_smul_inner_sub (torsion_leviCivitaConnection_eq_zero I_N)
        (mfderiv I_M I_N φ x (b i)) (mfderiv I_M I_N φ x u) (mfderiv I_M I_N φ x v)]
    simp only [real_inner_smul_left, inner_sub_left, hφ.inner_mfderiv]
    ring
  simp only [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    real_inner_self_eq_norm_sq, b.orthonormal.1, one_pow, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, hcard, hsum_uv, hsum_H, hsum_diag]
  ring

/-- **Standard Ricci tensor** of the induced Agashe–Chafle connection for an isometric immersion
into a manifold of sectional curvature `c` at `φ x`. -/
theorem ricciTensor_ssnm_of_hasSectionalCurvatureAt {ι : Type*} [Fintype ι]
    {φ : M → N} (hφ : IsIsometricImmersion I_M I_N ∞ φ)
    {P : Π y : N, TangentSpace I_N y} (hP : CMDiff ∞ (T% P))
    [ContMDiffCovariantDerivative
      (semiSymmetricNonMetricConnection I_M M (ssnmTangentialProj I_M I_N φ P)) ∞]
    {x : M} {c : ℝ}
    (hc : (leviCivitaConnection I_N N).HasSectionalCurvatureAt
      (isMetricCompatible_leviCivitaConnection I_N) (φ x) c)
    (b : OrthonormalBasis ι ℝ (TangentSpace I_M x)) (u v : TangentSpace I_M x) :
    (semiSymmetricNonMetricConnection I_M M
        (ssnmTangentialProj I_M I_N φ P)).ricciTensor x u v =
      ((Module.finrank ℝ E_M : ℝ) - 1) *
          (c * ⟪u, v⟫_ℝ - agasheChafleSTensor I_M M (ssnmTangentialProj I_M I_N φ P) x u v) +
        ⟪∑ i, TauCeti.Manifold.manifoldSecondFundamentalForm I_M I_N φ x (b i) (b i),
          TauCeti.Manifold.manifoldSecondFundamentalForm I_M I_N φ x u v⟫_ℝ -
        ∑ i, ⟪TauCeti.Manifold.manifoldSecondFundamentalForm I_M I_N φ x (b i) u,
          TauCeti.Manifold.manifoldSecondFundamentalForm I_M I_N φ x (b i) v⟫_ℝ := by
  have : IsManifold I_M (∞ + 1) M := by simpa using ‹IsManifold I_M ∞ M›
  have hPtop : CMDiff ∞ (T% (ssnmTangentialProj I_M I_N φ P)) :=
    contMDiff_ssnmTangentialProj (by simpa using hφ.contMDiff) hP
  rw [ricciTensor_ssnm_eq_sub_agasheChafleSTensor hPtop x u v,
    ricciTensor_leviCivitaConnection_of_hasSectionalCurvatureAt hφ hc b u v]
  ring

/-- **Opposite Ricci tensor** of the induced Agashe–Chafle connection for an isometric immersion
into a manifold of sectional curvature `c` at `φ x`. -/
theorem oppositeRicciTensor_ssnm_of_hasSectionalCurvatureAt {ι : Type*} [Fintype ι]
    {φ : M → N} (hφ : IsIsometricImmersion I_M I_N ∞ φ)
    {P : Π y : N, TangentSpace I_N y} (hP : CMDiff ∞ (T% P))
    [ContMDiffCovariantDerivative
      (semiSymmetricNonMetricConnection I_M M (ssnmTangentialProj I_M I_N φ P)) ∞]
    {x : M} {c : ℝ}
    (hc : (leviCivitaConnection I_N N).HasSectionalCurvatureAt
      (isMetricCompatible_leviCivitaConnection I_N) (φ x) c)
    (b : OrthonormalBasis ι ℝ (TangentSpace I_M x)) (u v : TangentSpace I_M x) :
    oppositeRicciTensor
        (semiSymmetricNonMetricConnection I_M M (ssnmTangentialProj I_M I_N φ P)) x u v =
      ((Module.finrank ℝ E_M : ℝ) - 1) * c * ⟪u, v⟫_ℝ +
        agasheChafleSTensor I_M M (ssnmTangentialProj I_M I_N φ P) x u v -
        agasheChafleSTensorTrace I_M M (ssnmTangentialProj I_M I_N φ P) x * ⟪u, v⟫_ℝ +
        ⟪∑ i, TauCeti.Manifold.manifoldSecondFundamentalForm I_M I_N φ x (b i) (b i),
          TauCeti.Manifold.manifoldSecondFundamentalForm I_M I_N φ x u v⟫_ℝ -
        ∑ i, ⟪TauCeti.Manifold.manifoldSecondFundamentalForm I_M I_N φ x (b i) u,
          TauCeti.Manifold.manifoldSecondFundamentalForm I_M I_N φ x (b i) v⟫_ℝ := by
  have : IsManifold I_M (∞ + 1) M := by simpa using ‹IsManifold I_M ∞ M›
  have hPtop : CMDiff ∞ (T% (ssnmTangentialProj I_M I_N φ P)) :=
    contMDiff_ssnmTangentialProj (by simpa using hφ.contMDiff) hP
  rw [oppositeRicciTensor_semiSymmetricNonMetricConnection hPtop x u v,
    ricciTensor_leviCivitaConnection_of_hasSectionalCurvatureAt hφ hc b u v]
  ring

/-- **Symmetrized Ricci tensor** of the induced Agashe–Chafle connection for an isometric immersion
into a manifold of sectional curvature `c` at `φ x`. -/
theorem symmetrizedRicciTensor_ssnm_of_hasSectionalCurvatureAt {ι : Type*} [Fintype ι]
    {φ : M → N} (hφ : IsIsometricImmersion I_M I_N ∞ φ)
    {P : Π y : N, TangentSpace I_N y} (hP : CMDiff ∞ (T% P))
    [ContMDiffCovariantDerivative
      (semiSymmetricNonMetricConnection I_M M (ssnmTangentialProj I_M I_N φ P)) ∞]
    {x : M} {c : ℝ}
    (hc : (leviCivitaConnection I_N N).HasSectionalCurvatureAt
      (isMetricCompatible_leviCivitaConnection I_N) (φ x) c)
    (b : OrthonormalBasis ι ℝ (TangentSpace I_M x)) (u v : TangentSpace I_M x) :
    symmetrizedRicciTensor
        (semiSymmetricNonMetricConnection I_M M (ssnmTangentialProj I_M I_N φ P)) x u v =
      ((Module.finrank ℝ E_M : ℝ) - 1) * c * ⟪u, v⟫_ℝ -
        (((Module.finrank ℝ E_M : ℝ) - 2) / 2) *
          agasheChafleSTensor I_M M (ssnmTangentialProj I_M I_N φ P) x u v -
        (1 / 2 : ℝ) * agasheChafleSTensorTrace I_M M (ssnmTangentialProj I_M I_N φ P) x *
          ⟪u, v⟫_ℝ +
        ⟪∑ i, TauCeti.Manifold.manifoldSecondFundamentalForm I_M I_N φ x (b i) (b i),
          TauCeti.Manifold.manifoldSecondFundamentalForm I_M I_N φ x u v⟫_ℝ -
        ∑ i, ⟪TauCeti.Manifold.manifoldSecondFundamentalForm I_M I_N φ x (b i) u,
          TauCeti.Manifold.manifoldSecondFundamentalForm I_M I_N φ x (b i) v⟫_ℝ := by
  rw [symmetrizedRicciTensor_apply,
    ricciTensor_ssnm_of_hasSectionalCurvatureAt hφ hP hc b u v,
    oppositeRicciTensor_ssnm_of_hasSectionalCurvatureAt hφ hP hc b u v]
  ring

end GaussEquations

/-! ### Section 4: Concrete flat and curved spherical witnesses -/

section ConcreteWitnesses

local notation "E2" => EuclideanSpace ℝ (Fin 2)
local notation "E3" => EuclideanSpace ℝ (Fin 3)

/-- Standard basis tangent vector `eᵢ` at `x` in `EuclideanSpace ℝ (Fin 2)`. -/
def euclid2BasisVec (x : E2) (i : Fin 2) : TangentSpace 𝓘(ℝ, E2) x :=
  (tangentSpaceCastModel 𝓘(ℝ, E2) x).symm (EuclideanSpace.single i (1 : ℝ))

/-- Formula for `euclid2BasisVec`. -/
theorem euclid2BasisVec_apply (x : E2) (i : Fin 2) :
    euclid2BasisVec x i =
      (tangentSpaceCastModel 𝓘(ℝ, E2) x).symm (EuclideanSpace.single i (1 : ℝ)) := by
  rfl

private theorem inner_euclid2BasisVec (x : E2) (i j : Fin 2) :
    ⟪euclid2BasisVec x i, euclid2BasisVec x j⟫_ℝ = if i = j then 1 else 0 := by
  change ⟪EuclideanSpace.single i (1 : ℝ), EuclideanSpace.single j (1 : ℝ)⟫_ℝ = _
  rw [EuclideanSpace.inner_single_left]; simp [PiLp.single_apply]

private theorem norm_sq_euclid2BasisVec (x : E2) (i : Fin 2) : ‖euclid2BasisVec x i‖ ^ 2 = 1 := by
  rw [← real_inner_self_eq_norm_sq, inner_euclid2BasisVec]; simp

private theorem inner_euclid3BasisVec (y : E3) (i j : Fin 3) :
    ⟪euclid3BasisVec y i, euclid3BasisVec y j⟫_ℝ = if i = j then 1 else 0 := by
  change ⟪EuclideanSpace.single i (1 : ℝ), EuclideanSpace.single j (1 : ℝ)⟫_ℝ = _
  rw [EuclideanSpace.inner_single_left]; simp [PiLp.single_apply]

/-- Constant ambient vector field `e₀ + e₂` on `ℝ³`, having nonzero tangential and normal
projections along `ℝ² ↪ ℝ³`. -/
def flatPlaneSSNMField : Π y : E3, TangentSpace 𝓘(ℝ, E3) y :=
  fun y ↦ euclid3BasisVec y 0 + euclid3BasisVec y 2

@[simp]
theorem flatPlaneSSNMField_apply (y : E3) :
    flatPlaneSSNMField y = euclid3BasisVec y 0 + euclid3BasisVec y 2 := by
  rfl

/-- Smoothness of `flatPlaneSSNMField`. -/
theorem contMDiff_flatPlaneSSNMField : CMDiff ∞ (T% flatPlaneSSNMField) :=
  (contMDiff_vectorSpace_iff_contDiff (n := ∞)).2
    (contDiff_const : ContDiff ℝ ∞ fun _ : E3 ↦
      EuclideanSpace.single (0 : Fin 3) (1 : ℝ) + EuclideanSpace.single 2 1)

/-- Smoothness of the induced SSNM connection on `ℝ²` from `flatPlaneSSNMField`. -/
instance instContMDiffCovariantDerivativeSSNMFlatPlane :
    ContMDiffCovariantDerivative
      (semiSymmetricNonMetricConnection 𝓘(ℝ, E2) E2
        (ssnmTangentialProj 𝓘(ℝ, E2) 𝓘(ℝ, E3)
          (PaperLib.Geometry.Riemannian.euclideanSpaceIncl 2 3) flatPlaneSSNMField)) ∞ :=
  contMDiffCovariantDerivative_ssnmTangentialProj
    (isIsometricEmbedding_euclideanSpaceIncl (by decide : 2 ≤ 3)).contMDiff
    contMDiff_flatPlaneSSNMField

/-- Smoothness of the ambient SSNM connection on `ℝ³` generated by `flatPlaneSSNMField`. -/
instance instContMDiffCovariantDerivativeSSNMEuclid3Flat :
    ContMDiffCovariantDerivative
      (semiSymmetricNonMetricConnection 𝓘(ℝ, E3) E3 flatPlaneSSNMField) ∞ :=
  contMDiffCovariantDerivative_semiSymmetricNonMetricConnection contMDiff_flatPlaneSSNMField

private def incl23CLM : E2 →L[ℝ] E3 :=
  LinearMap.toContinuousLinearMap
    { toFun := PaperLib.Geometry.Riemannian.euclideanSpaceIncl 2 3
      map_add' := fun a b ↦ by ext i; fin_cases i <;> simp
      map_smul' := fun (c : ℝ) a ↦ by ext i; fin_cases i <;> simp }

private theorem mfderiv_euclideanSpaceIncl_two_three (x : E2) (u : TangentSpace 𝓘(ℝ, E2) x) :
    mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E3) (PaperLib.Geometry.Riemannian.euclideanSpaceIncl 2 3) x u =
      (tangentSpaceCastModel 𝓘(ℝ, E3) (PaperLib.Geometry.Riemannian.euclideanSpaceIncl 2 3 x)).symm
        (incl23CLM (tangentSpaceCastModel 𝓘(ℝ, E2) x u)) := by
  rw [mfderiv_eq_fderiv, show euclideanSpaceIncl 2 3 = incl23CLM from rfl,
    incl23CLM.hasFDerivAt.fderiv]
  rfl

/-- For `ℝ² ↪ ℝ³` with `P = e₀ + e₂`, `P^⊤(x) = e₀`. -/
theorem ssnmTangentialProj_euclideanSpaceIncl_two_three (x : E2) :
    ssnmTangentialProj 𝓘(ℝ, E2) 𝓘(ℝ, E3)
        (PaperLib.Geometry.Riemannian.euclideanSpaceIncl 2 3) flatPlaneSSNMField x =
      euclid2BasisVec x 0 := by
  refine ext_inner_right ℝ fun u ↦ ?_
  rw [real_inner_comm, inner_ssnmTangentialProj, mfderiv_euclideanSpaceIncl_two_three]
  have hid : ⟪(tangentSpaceCastModel 𝓘(ℝ, E3) (euclideanSpaceIncl 2 3 x)).symm
        (incl23CLM (tangentSpaceCastModel 𝓘(ℝ, E2) x u)),
      flatPlaneSSNMField (PaperLib.Geometry.Riemannian.euclideanSpaceIncl 2 3 x)⟫_ℝ =
      ⟪incl23CLM (tangentSpaceCastModel 𝓘(ℝ, E2) x u),
        EuclideanSpace.single (0 : Fin 3) 1 + EuclideanSpace.single 2 1⟫_ℝ := rfl
  have h2 : ⟪euclid2BasisVec x 0, u⟫_ℝ =
      ⟪EuclideanSpace.single (0 : Fin 2) 1, tangentSpaceCastModel 𝓘(ℝ, E2) x u⟫_ℝ := rfl
  rw [hid, h2, inner_add_right, EuclideanSpace.inner_single_right,
    EuclideanSpace.inner_single_right, EuclideanSpace.inner_single_left]
  simp [incl23CLM]

/-- For `ℝ² ↪ ℝ³` with `P = e₀ + e₂`, `P^⊥(x) = e₂`. -/
theorem ssnmNormalProj_euclideanSpaceIncl_two_three (x : E2) :
    ssnmNormalProj 𝓘(ℝ, E2) 𝓘(ℝ, E3)
        (PaperLib.Geometry.Riemannian.euclideanSpaceIncl 2 3) flatPlaneSSNMField x =
      euclid3BasisVec (PaperLib.Geometry.Riemannian.euclideanSpaceIncl 2 3 x) 2 := by
  have hiso : IsIsometricImmersion 𝓘(ℝ, E2) 𝓘(ℝ, E3) ∞ (euclideanSpaceIncl 2 3) :=
    (isIsometricEmbedding_euclideanSpaceIncl (by decide : 2 ≤ 3)).isIsometricImmersion
  have hsplit := mfderiv_ssnmTangentialProj_add_ssnmNormalProj hiso flatPlaneSSNMField x
  rw [ssnmTangentialProj_euclideanSpaceIncl_two_three, mfderiv_euclideanSpaceIncl_two_three]
    at hsplit
  have hd0 : (tangentSpaceCastModel 𝓘(ℝ, E3) (euclideanSpaceIncl 2 3 x)).symm
      (incl23CLM (tangentSpaceCastModel 𝓘(ℝ, E2) x (euclid2BasisVec x 0))) =
      euclid3BasisVec (PaperLib.Geometry.Riemannian.euclideanSpaceIncl 2 3 x) 0 := by
    change incl23CLM (EuclideanSpace.single (0 : Fin 2) 1) = EuclideanSpace.single (0 : Fin 3) 1
    ext i; fin_cases i <;> simp [incl23CLM]
  rw [hd0, flatPlaneSSNMField] at hsplit
  exact add_left_cancel hsplit

/-- The coordinate inclusion `ℝ² ↪ ℝ³` is totally geodesic (`II = 0`). -/
theorem manifoldSecondFundamentalForm_euclideanSpaceIncl_two_three
    (x : E2) (u v : TangentSpace 𝓘(ℝ, E2) x) :
    TauCeti.Manifold.manifoldSecondFundamentalForm 𝓘(ℝ, E2) 𝓘(ℝ, E3)
        (PaperLib.Geometry.Riemannian.euclideanSpaceIncl 2 3) x u v = 0 := by
  set φ := PaperLib.Geometry.Riemannian.euclideanSpaceIncl 2 3
  have hφ : IsIsometricImmersion 𝓘(ℝ, E2) 𝓘(ℝ, E3) ∞ φ :=
    (isIsometricEmbedding_euclideanSpaceIncl (by decide : 2 ≤ 3)).isIsometricImmersion
  let V : Π y : E2, TangentSpace 𝓘(ℝ, E2) y := fun _ ↦ v
  have hV : MDiffAt (T% V) x :=
    ((contMDiffAt_vectorSpace_iff_contDiffAt (n := (1 : ℕ∞ω)) (V := V)).2
      contDiffAt_const).mdifferentiableAt one_ne_zero
  rw [show v = V x from rfl,
    TauCeti.Manifold.manifoldSecondFundamentalForm_eq_of_section
      ((hφ.contMDiff.of_le (by simp)) x) hV u]
  let cVec : E3 := incl23CLM (tangentSpaceCastModel 𝓘(ℝ, E2) x v)
  let C : Π y : E3, TangentSpace 𝓘(ℝ, E3) y := fun _ ↦ cVec
  set γ := maximalGeodesic 𝓘(ℝ, E2) E2 x u
  have hcurve_md : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E3) (φ ∘ γ) 0 :=
    (hφ.mdifferentiableAt (by simp) _).comp 0
      ((isGeodesicCurveOnFrom_maximalGeodesic (I := 𝓘(ℝ, E2)) x u).hasMFDerivAt_zero
        (isOpen_geodesicInterval.mem_nhds zero_mem_geodesicInterval)).mdifferentiableAt
  have hsec_md : MDiffAt (T% C) ((φ ∘ γ) 0) :=
    ((contMDiffAt_vectorSpace_iff_contDiffAt (n := (1 : ℕ∞ω)) (V := C)).2
      contDiffAt_const).mdifferentiableAt one_ne_zero
  have hamb : ambientCovDerivAlong 𝓘(ℝ, E2) 𝓘(ℝ, E3) φ V x u = 0 := by
    rw [ambientCovDerivAlong_def]
    have hfun : (fun t ↦ mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E3) φ (γ t) (V (γ t))) =
        fun t ↦ C ((φ ∘ γ) t) := funext fun t ↦ by
      rw [mfderiv_euclideanSpaceIncl_two_three]; rfl
    have h0 : alongCurve (leviCivitaConnection 𝓘(ℝ, E3) E3) (φ ∘ γ)
        (fun t ↦ C ((φ ∘ γ) t)) 0 = 0 := by
      rw [alongCurve_pullback (leviCivitaConnection 𝓘(ℝ, E3) E3) (φ ∘ γ) C
          (hasMFDerivAt_curveVelocity hcurve_md) hsec_md,
        leviCivitaConnection_const_model_space cVec ((φ ∘ γ) 0), zero_apply]
    change alongCurve (leviCivitaConnection 𝓘(ℝ, E3) E3) (φ ∘ γ) _ 0 = 0
    rwa [hfun]
  rw [hamb, map_zero]

/-- **Concrete flat submanifold witness** on `ℝ² ↪ ℝ³` with `P = e₀ + e₂`: both `P^⊤ = e₀` and
`P^⊥ = e₂` are nonzero, the induced SSNM connection is non-metric with nonzero torsion, `s` pulls
back identically (`II = 0`), `⟪R̃(e₀, e₁) e₀, e₁⟫ = -1`, and `Ric̃` vs `Ric̃*` separate. -/
theorem euclideanSpaceIncl_two_three_ssnm_witness (x : E2) :
    let φ := PaperLib.Geometry.Riemannian.euclideanSpaceIncl 2 3
    let Ptop := ssnmTangentialProj 𝓘(ℝ, E2) 𝓘(ℝ, E3) φ flatPlaneSSNMField
    let Pperp := ssnmNormalProj 𝓘(ℝ, E2) 𝓘(ℝ, E3) φ flatPlaneSSNMField
    let cov := semiSymmetricNonMetricConnection 𝓘(ℝ, E2) E2 Ptop
    Ptop x ≠ 0 ∧ Pperp x ≠ 0 ∧
      ¬ CovariantDerivative.IsMetricCompatible (V := fun y : E2 ↦ TangentSpace 𝓘(ℝ, E2) y) cov ∧
      cov.torsion x (euclid2BasisVec x 0) (euclid2BasisVec x 1) = -(euclid2BasisVec x 1) ∧
      agasheChafleSTensor 𝓘(ℝ, E3) E3 flatPlaneSSNMField (φ x)
          (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E3) φ x (euclid2BasisVec x 0))
          (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E3) φ x (euclid2BasisVec x 0)) = -1 ∧
      ⟪cov.curvatureTensor x (euclid2BasisVec x 0) (euclid2BasisVec x 1)
          (euclid2BasisVec x 0), euclid2BasisVec x 1⟫_ℝ = -1 ∧
      cov.ricciTensor x (euclid2BasisVec x 0) (euclid2BasisVec x 0) = 1 ∧
      oppositeRicciTensor cov x (euclid2BasisVec x 0) (euclid2BasisVec x 0) = 0 ∧
      cov.ricciTensor x (euclid2BasisVec x 1) (euclid2BasisVec x 1) = 0 ∧
      oppositeRicciTensor cov x (euclid2BasisVec x 1) (euclid2BasisVec x 1) = 1 := by
  intro φ Ptop Pperp cov
  have hiso : IsIsometricImmersion 𝓘(ℝ, E2) 𝓘(ℝ, E3) ∞ φ :=
    (isIsometricEmbedding_euclideanSpaceIncl (by decide : 2 ≤ 3)).isIsometricImmersion
  have hPtop_fun : Ptop = fun y ↦ euclid2BasisVec y 0 :=
    funext ssnmTangentialProj_euclideanSpaceIncl_two_three
  have hPtop_sm : CMDiff ∞ (T% Ptop) :=
    contMDiff_ssnmTangentialProj (by simpa using hiso.contMDiff) contMDiff_flatPlaneSSNMField
  have hne_top : Ptop x ≠ 0 := fun h0 ↦ by
    have h1 := inner_euclid2BasisVec x 0 0
    rw [← ssnmTangentialProj_euclideanSpaceIncl_two_three x] at h1
    change ⟪Ptop x, Ptop x⟫_ℝ = _ at h1; rw [h0, inner_zero_left] at h1; norm_num at h1
  have hne_perp : Pperp x ≠ 0 := fun h0 ↦ by
    have h1 := inner_euclid3BasisVec (φ x) 2 2
    rw [← ssnmNormalProj_euclideanSpaceIncl_two_three x] at h1
    change ⟪Pperp x, Pperp x⟫_ℝ = _ at h1; rw [h0, inner_zero_left] at h1; norm_num at h1
  have hLC_top : leviCivitaConnection 𝓘(ℝ, E2) E2 Ptop x = 0 := by
    rw [hPtop_fun]
    exact TauCeti.Manifold.leviCivitaConnection_const_model_space
      (EuclideanSpace.single (0 : Fin 2) 1) x
  have htr : agasheChafleSTensorTrace 𝓘(ℝ, E2) E2 Ptop x = -1 := by
    rw [agasheChafleSTensorTrace_eq_divergence_sub, TauCeti.Manifold.divergence_def, hLC_top,
      ContinuousLinearMap.toLinearMap_zero, map_zero, zero_sub, hPtop_fun,
      ← real_inner_self_eq_norm_sq, inner_euclid2BasisVec]
    norm_num
  have hs (i j : Fin 2) : agasheChafleSTensor 𝓘(ℝ, E2) E2 Ptop x
      (euclid2BasisVec x i) (euclid2BasisVec x j) = if i = 0 ∧ j = 0 then -1 else 0 := by
    rw [agasheChafleSTensor_apply, hLC_top, hPtop_fun]
    simp only [zero_apply, inner_zero_left, zero_sub, inner_euclid2BasisVec]
    fin_cases i <;> fin_cases j <;> simp
  have hfin2 : Module.finrank ℝ E2 = 2 := by simp
  have hcurv_amb :
      (leviCivitaConnection 𝓘(ℝ, E3) E3).HasSectionalCurvatureAt
        (isMetricCompatible_leviCivitaConnection 𝓘(ℝ, E3)) (φ x) 0 :=
    (hasConstantSectionalCurvature_zero_of_curvatureTensor_eq_zero _
      (isMetricCompatible_leviCivitaConnection 𝓘(ℝ, E3))
      TauCeti.Manifold.curvatureTensor_leviCivitaConnection_model_space).hasSectionalCurvatureAt
      (φ x)
  have hm1 := manifoldSecondFundamentalForm_euclideanSpaceIncl_two_three x
  refine ⟨hne_top, hne_perp,
    not_isMetricCompatible_semiSymmetricNonMetricConnection fun h0 ↦ hne_top (congrFun h0 x),
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [semiSymmetricNonMetricConnection_torsion, hPtop_fun]
    simp [inner_euclid2BasisVec, norm_sq_euclid2BasisVec]
  · rw [agasheChafleSTensor_pullback hiso contMDiff_flatPlaneSSNMField x, hm1, inner_zero_left,
      sub_zero]
    simpa using hs 0 0
  · rw [inner_curvatureTensor_ssnm_of_hasSectionalCurvatureAt hiso contMDiff_flatPlaneSSNMField
        hcurv_amb,
      hm1 _ _, hm1 _ _, hm1 _ _, hm1 _ _,
      show ssnmTangentialProj 𝓘(ℝ, E2) 𝓘(ℝ, E3) (euclideanSpaceIncl 2 3)
          flatPlaneSSNMField = Ptop from rfl,
      hs 0 0, hs 1 0, inner_euclid2BasisVec x 0 1, inner_euclid2BasisVec x 1 0,
      inner_euclid2BasisVec x 1 1]
    norm_num
  · rw [ricciTensor_ssnm_eq_sub_agasheChafleSTensor hPtop_sm x,
      TauCeti.Manifold.ricciTensor_leviCivitaConnection_model_space, hfin2, hs 0 0]; norm_num
  · rw [oppositeRicciTensor_semiSymmetricNonMetricConnection hPtop_sm x,
      TauCeti.Manifold.ricciTensor_leviCivitaConnection_model_space, hs 0 0, htr,
      inner_euclid2BasisVec]
    simp
  · rw [ricciTensor_ssnm_eq_sub_agasheChafleSTensor hPtop_sm x,
      TauCeti.Manifold.ricciTensor_leviCivitaConnection_model_space, hfin2, hs 1 1]; simp
  · rw [oppositeRicciTensor_semiSymmetricNonMetricConnection hPtop_sm x,
      TauCeti.Manifold.ricciTensor_leviCivitaConnection_model_space, hs 1 1, htr,
      inner_euclid2BasisVec]
    simp

/-- The radial vector field `y ↦ y` on `ℝ³`, extending `sphereOutwardNormal 2`. -/
def radialFieldEuclid3 : Π y : E3, TangentSpace 𝓘(ℝ, E3) y :=
  fun y ↦ (NormedSpace.fromTangentSpace y).symm y

@[simp]
theorem radialFieldEuclid3_apply (y : E3) :
    radialFieldEuclid3 y = (NormedSpace.fromTangentSpace y).symm y := by
  rfl

private theorem contMDiff_radialFieldEuclid3 : CMDiff ∞ (T% radialFieldEuclid3) :=
  (contMDiff_vectorSpace_iff_contDiff (n := ∞)).2 contDiff_id

/-- Smoothness of the ambient SSNM connection on `ℝ³` generated by `radialFieldEuclid3`. -/
instance instContMDiffCovariantDerivativeSSNMEuclid3Radial :
    ContMDiffCovariantDerivative
      (semiSymmetricNonMetricConnection 𝓘(ℝ, E3) E3 radialFieldEuclid3) ∞ :=
  contMDiffCovariantDerivative_semiSymmetricNonMetricConnection contMDiff_radialFieldEuclid3

/-- For `S² ↪ ℝ³` with radial generator `P(y) = y`, `P^⊤ = 0` everywhere. -/
theorem ssnmTangentialProj_sphere_two_radial (p : Metric.sphere (0 : E3) 1) :
    ssnmTangentialProj (𝓡 2) 𝓘(ℝ, E3)
        ((↑) : Metric.sphere (0 : E3) 1 → E3) radialFieldEuclid3 p = 0 := by
  rw [ssnmTangentialProj_eq_zero_iff]
  simpa only [radialFieldEuclid3, ← sphereOutwardNormal_def] using
    sphereOutwardNormal_mem_orthogonal 2 p

/-- Smoothness of the induced SSNM connection on `S²` from `radialFieldEuclid3`. -/
instance instContMDiffCovariantDerivativeSSNMSphereTwoRadial :
    ContMDiffCovariantDerivative
      (semiSymmetricNonMetricConnection (𝓡 2) (Metric.sphere (0 : E3) 1)
        (ssnmTangentialProj (𝓡 2) 𝓘(ℝ, E3)
          ((↑) : Metric.sphere (0 : E3) 1 → E3) radialFieldEuclid3)) ∞ := by
  have : Fact (Module.finrank ℝ E3 = 2 + 1) := ⟨finrank_euclideanSpace_fin⟩
  exact contMDiffCovariantDerivative_ssnmTangentialProj
    ((isIsometricEmbedding_coe_sphere_euclideanSpace 2).contMDiff.of_le le_top)
    contMDiff_radialFieldEuclid3

/-- For `S² ↪ ℝ³` with radial generator `P(y) = y`, `P^⊥(p) = sphereOutwardNormal 2 p`. -/
theorem ssnmNormalProj_sphere_two_radial (p : Metric.sphere (0 : E3) 1) :
    ssnmNormalProj (𝓡 2) 𝓘(ℝ, E3)
        ((↑) : Metric.sphere (0 : E3) 1 → E3) radialFieldEuclid3 p =
      sphereOutwardNormal 2 p := by
  simpa only [radialFieldEuclid3, ← sphereOutwardNormal_def] using
    ssnmNormalProj_eq_self_of_mem_orthogonal
      ((↑) : Metric.sphere (0 : E3) 1 → E3) radialFieldEuclid3
      (by simpa only [radialFieldEuclid3, ← sphereOutwardNormal_def] using
        sphereOutwardNormal_mem_orthogonal 2 p)

/-- On `S² ↪ ℝ³` with radial generator `P(y) = y`, the induced shape operator for `ν = p` is
`-2 • id`. -/
theorem ssnmShapeOperator_sphere_two_radial
    (p : Metric.sphere (0 : E3) 1) (u : TangentSpace (𝓡 2) p) :
    ssnmShapeOperator (𝓡 2) 𝓘(ℝ, E3)
        ((↑) : Metric.sphere (0 : E3) 1 → E3) radialFieldEuclid3 p
        (sphereOutwardNormal 2 p) u = (-2 : ℝ) • u := by
  have : Fact (Module.finrank ℝ E3 = 2 + 1) := ⟨finrank_euclideanSpace_fin⟩
  have hι2 : ContMDiffAt (𝓡 2) 𝓘(ℝ, E3) 2
      ((↑) : Metric.sphere (0 : E3) 1 → E3) p := contMDiff_coe_sphere (m := 2) p
  refine ext_inner_right ℝ fun w ↦ ?_
  rw [inner_ssnmShapeOperator_apply hι2, ssnmNormalProj_sphere_two_radial,
    real_inner_self_eq_norm_sq, norm_sphereOutwardNormal, one_pow, real_inner_smul_left]
  have hA : ⟪TauCeti.Manifold.manifoldSecondFundamentalForm (𝓡 2) 𝓘(ℝ, E3)
      ((↑) : Metric.sphere (0 : E3) 1 → E3) p u w, sphereOutwardNormal 2 p⟫_ℝ = -⟪u, w⟫_ℝ := by
    rw [← neg_neg ⟪TauCeti.Manifold.manifoldSecondFundamentalForm _ _ _ p u w,
        sphereOutwardNormal 2 p⟫_ℝ,
      ← scalarSecondFundamentalForm_def, scalarSecondFundamentalForm_sphere]
  rw [hA]; ring

/-- **Concrete curved spherical witness** on `S² ↪ ℝ³` with radial generator `P(y) = y`:
`P^⊤ = 0` (`s = 0` and induced connection equals Levi-Civita), yet `s̄_p(dι u, dι v) = ⟪u, v⟫`
and `R̃^{E3}` cancels `II ∧ II` so the `P^⊥` Gauss term produces `Ric_{S²} = g`. -/
theorem sphere_two_ssnm_witness (p : Metric.sphere (0 : E3) 1)
    (u v w z : TangentSpace (𝓡 2) p) :
    let ι : Metric.sphere (0 : E3) 1 → E3 := Subtype.val
    let Ptop := ssnmTangentialProj (𝓡 2) 𝓘(ℝ, E3) ι radialFieldEuclid3
    let cov := semiSymmetricNonMetricConnection (𝓡 2) (Metric.sphere (0 : E3) 1) Ptop
    cov = leviCivitaConnection (𝓡 2) (Metric.sphere (0 : E3) 1) ∧
      agasheChafleSTensor (𝓡 2) (Metric.sphere (0 : E3) 1) Ptop p u v = 0 ∧
      agasheChafleSTensor 𝓘(ℝ, E3) E3 radialFieldEuclid3 (p : E3)
        (mfderiv (𝓡 2) 𝓘(ℝ, E3) ι p u) (mfderiv (𝓡 2) 𝓘(ℝ, E3) ι p v) = ⟪u, v⟫_ℝ ∧
      ⟪(semiSymmetricNonMetricConnection 𝓘(ℝ, E3) E3 radialFieldEuclid3).curvatureTensor (p : E3)
          (mfderiv (𝓡 2) 𝓘(ℝ, E3) ι p u) (mfderiv (𝓡 2) 𝓘(ℝ, E3) ι p v)
          (mfderiv (𝓡 2) 𝓘(ℝ, E3) ι p w),
        mfderiv (𝓡 2) 𝓘(ℝ, E3) ι p z⟫_ℝ =
        ⟪u, w⟫_ℝ * ⟪v, z⟫_ℝ - ⟪v, w⟫_ℝ * ⟪u, z⟫_ℝ ∧
      cov.ricciTensor p u v = ⟪u, v⟫_ℝ ∧
      oppositeRicciTensor cov p u v = ⟪u, v⟫_ℝ := by
  intro ι Ptop cov
  have : Fact (Module.finrank ℝ E3 = 2 + 1) := ⟨finrank_euclideanSpace_fin⟩
  have hiso : IsIsometricImmersion (𝓡 2) 𝓘(ℝ, E3) ∞ ι :=
    (isIsometricEmbedding_coe_sphere_euclideanSpace 2).isIsometricImmersion.of_le le_top
  have hPtop0 : Ptop = 0 := funext ssnmTangentialProj_sphere_two_radial
  have hcov_eq : cov = leviCivitaConnection (𝓡 2) (Metric.sphere (0 : E3) 1) := by
    rw [semiSymmetricNonMetricConnection_ssnmTangentialProj_eq_leviCivita_iff]; exact hPtop0
  have hs_amb (a b : TangentSpace (𝓡 2) p) :
      agasheChafleSTensor 𝓘(ℝ, E3) E3 radialFieldEuclid3 (p : E3)
          (mfderiv (𝓡 2) 𝓘(ℝ, E3) ι p a) (mfderiv (𝓡 2) 𝓘(ℝ, E3) ι p b) = ⟪a, b⟫_ℝ := by
    rw [agasheChafleSTensor_pullback hiso contMDiff_radialFieldEuclid3 p,
      show ssnmTangentialProj (𝓡 2) 𝓘(ℝ, E3) ι radialFieldEuclid3 = 0 from hPtop0,
      agasheChafleSTensor_zero, LinearMap.zero_apply, LinearMap.zero_apply, zero_sub,
      ssnmNormalProj_sphere_two_radial,
      ← neg_neg ⟪TauCeti.Manifold.manifoldSecondFundamentalForm _ _ _ p a b,
        sphereOutwardNormal 2 p⟫_ℝ,
      ← scalarSecondFundamentalForm_def, scalarSecondFundamentalForm_sphere, neg_neg]
  have hPtop_sm : ContMDiff (𝓡 2) (𝓡 2).tangent ∞ (T% Ptop) :=
    contMDiff_ssnmTangentialProj (by simpa using hiso.contMDiff) contMDiff_radialFieldEuclid3
  have hric : cov.ricciTensor p u v = ⟪u, v⟫_ℝ := by
    rw [ricciTensor_ssnm_eq_sub_agasheChafleSTensor hPtop_sm p u v,
      _root_.TauCeti.ricciTensor_sphere, hPtop0, agasheChafleSTensor_zero]
    norm_num
  refine ⟨hcov_eq, ?_, hs_amb u v, ?_, hric, ?_⟩
  · rw [hPtop0, agasheChafleSTensor_zero]; simp
  · rw [inner_curvatureTensor_semiSymmetricNonMetricConnection
        contMDiff_radialFieldEuclid3 (p : E3),
      TauCeti.Manifold.curvatureTensor_leviCivitaConnection_model_space, LinearMap.zero_apply,
      LinearMap.zero_apply, LinearMap.zero_apply, inner_zero_left, zero_add,
      hs_amb u w, hs_amb v w, hiso.inner_mfderiv p v z, hiso.inner_mfderiv p u z]
  · rw [oppositeRicciTensor_eq_ricciTensor_of_isMetricCompatible cov
      (by rw [hcov_eq]; exact isMetricCompatible_leviCivitaConnection (𝓡 2)) p, hric]

end ConcreteWitnesses


end CovariantDerivative

end
