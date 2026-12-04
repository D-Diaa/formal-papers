module

public import PaperLib.Geometry.Contact.LegendrianSphere
public import TauCeti.AlgebraicTopology.Singular.BettiNumber
public import TauCeti.Geometry.Manifold.DeRham.HomologyPeriod
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Ricci

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Geometry.Manifold.DifferentialForm.VectorField
import TauCeti.Geometry.Manifold.MFDeriv.Inner
import TauCeti.Geometry.Manifold.Morse.Generic.Basic
import TauCeti.Geometry.Manifold.Morse.Inequalities
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Normal.Basic
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Normal.Frame.Basic
import TauCeti.Geometry.Manifold.Riemannian.Sphere.Curvature
import TauCeti.Geometry.Manifold.Riemannian.Sphere.Gradient
import TauCeti.Geometry.Manifold.VectorField.LieBracket

/-!
# Closedness, Potentials, Phase-Rotated Fields, and Curvature of Legendrian Submanifolds

Building on `PaperLib.Geometry.Contact.LegendrianSphere`, we prove closedness of the Legendrian
mean-curvature `1`-form `μ_φ`, construct its global smooth potential when `b₁(M; ℝ) = 0`, establish
the covariant derivative and covariance identities for phase-rotated ambient variation fields
`X_a = (e^{iη} a)^⊤`, derive the Gauss, partial-Ricci, and orthonormal `4`-frame isotropic
curvature formulas in terms of the symmetric cubic form `σ_φ`, and verify the standard totally
geodesic Legendrian sphere witness `Sⁿ ↪ S²ⁿ⁺¹`.

## Main declarations
- `TauCeti.Manifold.mextDeriv_legendrianMeanCurvatureForm`,
  `TauCeti.Manifold.homologyPeriodHom_eq_zero_of_bettiNumber_one_eq_zero`,
  `TauCeti.Manifold.exists_potential_legendrianMeanCurvatureForm`,
  `TauCeti.Manifold.exists_potential_legendrianMeanCurvatureForm_of_compact`: closedness `dμ_φ = 0`
  and global smooth potential `ϑ` (`dϑ = μ_φ`) when `b₁(M; ℝ) = 0`.
- `TauCeti.Manifold.isotropicCurvature4Frame`,
  `TauCeti.Manifold.isotropicCurvature4Frame_def`: isotropic curvature on a `4`-frame in `T_x M`.
- `TauCeti.Manifold.phaseRotate`, `TauCeti.Manifold.rotatedTangentField`,
  `TauCeti.Manifold.contMDiff_rotatedTangentField`,
  `TauCeti.Manifold.inner_leviCivitaConnection_rotatedTangentField`,
  `TauCeti.Manifold.sum_inner_mul_inner_rotatedTangentField`,
  `TauCeti.Manifold.sum_leviCivitaConnection_self_rotatedTangentField`: phase-rotated ambient
  variation fields and their connection and covariance identities.
- `TauCeti.Manifold.inner_curvatureTensor_legendrianSphere`,
  `TauCeti.Manifold.sum_ricciTensor_legendrianSphere`,
  `TauCeti.Manifold.isotropicCurvature4Frame_legendrianSphere`: Gauss curvature, partial-Ricci
  trace, and isotropic curvature on orthonormal `4`-frames in terms of `σ_φ`.
- `TauCeti.Manifold.stdRealSubspaceInclusion`,
  `TauCeti.Manifold.stdLegendrianSphereInclusion`,
  `TauCeti.Manifold.nontrivial_stdSphere`,
  `TauCeti.Manifold.isLegendrianEmbedding_stdLegendrianSphereInclusion`,
  `TauCeti.Manifold.manifoldSecondFundamentalForm_stdLegendrianSphereInclusion_eq_zero`: concrete
  `[Nontrivial]` totally geodesic Legendrian sphere inclusion `Sⁿ ↪ S²ⁿ⁺¹`.
-/

public section

open Bundle CovariantDerivative Function Manifold Metric Module Set VectorField
open PaperLib.Geometry.MinimalSurface
open PaperLib.Geometry.Riemannian
open scoped ContDiff InnerProductSpace Manifold Matrix Topology

noncomputable section

namespace TauCeti.Manifold

/-! ### 1. Closedness of `μ_φ` and Global Potential Under `b₁(M; ℝ) = 0` -/

section ClosedMeanCurvatureForm

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {n : ℕ} [Fact (Module.finrank ℝ E = (2 * n + 1) + 1)]
  (J₀ : E →ₗᵢ[ℝ] E) (hJ : ∀ v, J₀ (J₀ v) = -v)
  {E_M : Type*} [NormedAddCommGroup E_M] [InnerProductSpace ℝ E_M] [FiniteDimensional ℝ E_M]
  {H_M : Type*} [TopologicalSpace H_M] {I_M : ModelWithCorners ℝ E_M H_M} [I_M.Boundaryless]

local notation "ι" => ((↑) : Metric.sphere (0 : E) 1 → E)
local notation "dι" => mvfderiv (𝓡 (2 * n + 1)) ((↑) : Metric.sphere (0 : E) 1 → E)

/-- **Closedness of the Legendrian mean-curvature `1`-form (`dμ_φ = 0`).** -/
theorem mextDeriv_legendrianMeanCurvatureForm
    {M : Type*} [TopologicalSpace M] [ChartedSpace H_M M] [T2Space M] [IsManifold I_M ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I_M x)]
    [IsContMDiffRiemannianBundle I_M ∞ E_M (fun x : M ↦ TangentSpace I_M x)]
    (φ : M → Metric.sphere (0 : E) 1) :
    TauCeti.mextDeriv (legendrianMeanCurvatureForm (n := n) J₀ hJ I_M φ).1 = 0 := by
  classical
  have : IsManifold I_M (∞ + 1) M := by simpa using (inferInstance : IsManifold I_M ∞ M)
  have : IsManifold I_M (minSmoothness ℝ 2) M := by
    rw [minSmoothness_of_isRCLikeNormedField]; infer_instance
  let μ := legendrianMeanCurvatureForm (n := n) J₀ hJ I_M φ
  by_cases hcond : TauCeti.IsLegendrianImmersion I_M
      ((complexStructureSymplecticForm J₀ hJ).sphereContactForm (2 * n + 1)).kerDistribution φ ∧
      IsIsometricImmersion I_M (𝓡 (2 * n + 1)) ∞ φ
  · rcases hcond with ⟨hL, hiso⟩
    funext x₀; ext v
    rw [show v = ![v 0, v 1] from funext fun i ↦ by fin_cases i <;> rfl]
    change TauCeti.mextDeriv μ.1 x₀ ![v 0, v 1] = 0
    let V := FiberBundle.extend E_M (v 0); let W := FiberBundle.extend E_M (v 1)
    have hV_sm : CMDiffAt ∞ (T% V) x₀ := FiberBundle.contMDiffAt_extend (k := ∞) I_M E_M (v 0)
    have hW_sm : CMDiffAt ∞ (T% W) x₀ := FiberBundle.contMDiffAt_extend (k := ∞) I_M E_M (v 1)
    rw [← FiberBundle.extend_apply_self E_M (v 0), ← FiberBundle.extend_apply_self E_M (v 1),
      TauCeti.SmoothForm.mextDeriv_apply_one (φ := μ)
        (hV_sm.mdifferentiableAt (by simp)) (hW_sm.mdifferentiableAt (by simp))]
    have : FiniteDimensional ℝ (TangentSpace I_M x₀) :=
      VectorBundle.finiteDimensional ℝ E_M (TangentSpace I_M) x₀
    obtain ⟨r, -, hnorm⟩ := exists_isNormalDomain_ball (I := I_M) (M := M) x₀
    let b₀ := stdOrthonormalBasis ℝ (TangentSpace I_M x₀)
    let U_set := riemannianExp I_M M x₀ '' Metric.ball 0 r
    let e_fr := normalOrthonormalFrame I_M M x₀ (Metric.ball 0 r) b₀
    have hU_open : IsOpen U_set := hnorm.isOpen_image
    have hx₀U : x₀ ∈ U_set := hnorm.self_mem_image
    have hframe := hnorm.isLocalFrameOn_normalOrthonormalFrame b₀
    have horth : ∀ y ∈ U_set, Orthonormal ℝ (fun i ↦ e_fr i y) :=
      fun y hy ↦ hnorm.orthonormal_normalOrthonormalFrame b₀ hy
    let fi (i : Fin (Module.finrank ℝ (TangentSpace I_M x₀))) : M → E :=
      fun z ↦ mvfderiv I_M (ι ∘ φ) z (e_fr i z)
    have hfi_sm (i) : ContMDiffAt I_M 𝓘(ℝ, E) ∞ (fi i) x₀ :=
      ((contMDiff_coe_sphere.comp hiso.contMDiff).contMDiffOn.contMDiffOn_mvfderiv_apply hU_open
        (hframe.contMDiffOn i) (by simp)).contMDiffAt (hU_open.mem_nhds hx₀U)
    have heval (Z : Π y : M, TangentSpace I_M y) :
        (fun y ↦ μ.1 y ![Z y]) =ᶠ[𝓝 x₀]
          fun y ↦ ∑ i, inner ℝ (mvfderiv I_M (fi i) y (Z y)) (J₀ (fi i y)) := by
      filter_upwards [hU_open.mem_nhds hx₀U] with y hy
      exact legendrianMeanCurvatureForm_eq_sum_localFrame J₀ hJ hL hiso hframe horth hU_open
        hy (Z y)
    have hdir (Z₁ Z₂ : Π y : M, TangentSpace I_M y) (hZ₂ : CMDiffAt ∞ (T% Z₂) x₀) :
        mvfderiv I_M (fun y ↦ μ.1 y ![Z₂ y]) x₀ (Z₁ x₀) =
          ∑ i, (inner ℝ (mvfderiv I_M (fun y ↦ mvfderiv I_M (fi i) y (Z₂ y)) x₀ (Z₁ x₀))
              (J₀ (fi i x₀)) +
            inner ℝ (mvfderiv I_M (fi i) x₀ (Z₂ x₀))
              (J₀ (mvfderiv I_M (fi i) x₀ (Z₁ x₀)))) := by
      have hfi_sm2 (i) : ContMDiffAt I_M 𝓘(ℝ, E) 2 (fi i) x₀ := (hfi_sm i).of_le (by simp)
      have hterm_md (i) : MDiffAt (fun y ↦ mvfderiv I_M (fi i) y (Z₂ y)) x₀ :=
        TauCeti.mdifferentiableAt_mvfderiv_apply (hfi_sm2 i) (by simp)
          (hZ₂.mdifferentiableAt (by simp))
      have hJfi_md (i) : MDiffAt (fun y ↦ J₀ (fi i y)) x₀ :=
        J₀.toContinuousLinearMap.mdifferentiableAt.comp x₀ ((hfi_sm i).mdifferentiableAt (by simp))
      have hsum_d := TauCeti.mvfderiv_fun_sum (I := I_M) (u := Finset.univ)
        (f := fun i y ↦ inner ℝ (mvfderiv I_M (fi i) y (Z₂ y)) (J₀ (fi i y)))
        (fun i _ ↦ ((isBoundedBilinearMap_inner (𝕜 := ℝ) (E := E)).hasFDerivAt
          _).hasMFDerivAt.mdifferentiableAt.comp x₀ ((hterm_md i).prodMk_space (hJfi_md i)))
      rw [(heval Z₂).mvfderiv_eq, hsum_d, _root_.sum_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hJfi_d : mvfderiv I_M (fun y ↦ J₀ (fi i y)) x₀ (Z₁ x₀) =
          J₀ (mvfderiv I_M (fi i) x₀ (Z₁ x₀)) :=
        J₀.toContinuousLinearMap.mvfderiv_comp_apply ((hfi_sm i).mdifferentiableAt (by simp)) _
      rw [TauCeti.mvfderiv_inner_apply (𝕜 := ℝ) (hterm_md i) (hJfi_md i), hJfi_d]
    have hdfi (i) (u : TangentSpace I_M x₀) :
        mvfderiv I_M (fi i) x₀ u =
          dι (φ x₀) (manifoldSecondFundamentalForm I_M (𝓡 (2 * n + 1)) φ x₀ u (b₀ i)) -
            inner ℝ u (b₀ i) • (φ x₀ : E) := by
      have hsec := mvfderiv_mvfderiv_coe_sphere_comp_eq hiso
        (((hframe.contMDiffOn i).contMDiffAt (hU_open.mem_nhds hx₀U)).mdifferentiableAt (by simp)) u
      have hconn0 : leviCivitaConnection I_M M (e_fr i) x₀ u = 0 := by
        rw [hnorm.leviCivitaConnection_normalOrthonormalFrame_self b₀ i]; rfl
      rw [hconn0, hnorm.normalOrthonormalFrame_self b₀ i, map_zero, map_zero, zero_add] at hsec
      exact hsec
    have hcross (i) (u₁ u₂ : TangentSpace I_M x₀) :
        inner ℝ (mvfderiv I_M (fi i) x₀ u₁) (J₀ (mvfderiv I_M (fi i) x₀ u₂)) = 0 := by
      rw [inner_eq_legendrianSphere_parseval J₀ hJ hL hiso x₀ b₀]
      have htan (u : TangentSpace I_M x₀) (k) :
          inner ℝ (mvfderiv I_M (fi i) x₀ u)
            (dι (φ x₀) (mfderiv I_M (𝓡 (2 * n + 1)) φ x₀ (b₀ k))) = 0 := by
        rw [hdfi i u, inner_sub_left, real_inner_smul_left,
          inner_coe_mvfderiv_subtypeVal_sphere (n := 2 * n + 1) (φ x₀), mul_zero, sub_zero,
          ← inner_tangentSpace_sphere (n := 2 * n + 1), real_inner_comm]
        exact Submodule.inner_right_of_mem_orthogonal (LinearMap.mem_range_self _ (b₀ k))
          (manifoldSecondFundamentalForm_mem_orthogonal (I_M := I_M) (I_N := 𝓡 (2 * n + 1))
            φ x₀ u (b₀ i))
      have hJφ (u : TangentSpace I_M x₀) :
          inner ℝ (mvfderiv I_M (fi i) x₀ u) (J₀ (φ x₀ : E)) = 0 := by
        have hφJφ : inner ℝ (φ x₀ : E) (J₀ (φ x₀ : E)) = 0 := by
          rw [real_inner_comm]; exact inner_complexStructure_self J₀ hJ (φ x₀ : E)
        rw [hdfi i u, inner_sub_left, real_inner_smul_left,
          inner_secondFundamentalForm_reeb_eq_zero J₀ hJ hL hiso x₀ u (b₀ i), hφJφ, mul_zero,
          sub_zero]
      have hJtan2 (k) : inner ℝ (J₀ (dι (φ x₀) (mfderiv I_M (𝓡 (2 * n + 1)) φ x₀ (b₀ k))))
          (J₀ (mvfderiv I_M (fi i) x₀ u₂)) = 0 := by
        rw [J₀.inner_map_map, real_inner_comm]; exact htan u₂ k
      have hφ2 : inner ℝ (φ x₀ : E) (J₀ (mvfderiv I_M (fi i) x₀ u₂)) = 0 := by
        rw [real_inner_comm, inner_complexStructure_left J₀ hJ, hJφ u₂, neg_zero]
      simp only [htan, zero_mul, Finset.sum_const_zero, hJtan2, mul_zero, hφ2, hJφ, add_zero]
    rw [hdir V W hW_sm, hdir W V hV_sm,
      legendrianMeanCurvatureForm_eq_sum_localFrame J₀ hJ hL hiso hframe horth hU_open hx₀U _]
    simp only [hcross, add_zero]
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_eq_zero fun i _ ↦ by
      rw [_root_.mvfderiv_mlieBracket (hfi_sm i) (by simp)
        (hV_sm.mdifferentiableAt (by simp)) (hW_sm.mdifferentiableAt (by simp)),
        inner_sub_left, sub_self]
  · rw [legendrianMeanCurvatureForm_eq_zero_of_not J₀ hJ hcond, TauCeti.mextDeriv_zero]

private def intToRealSingularChain (X : TopCat.{0}) (k : ℕ) :
    ((TauCeti.singularChains ℤ).obj X).X k →ₗ[ℤ] ((TauCeti.singularChains ℝ).obj X).X k :=
  TauCeti.chainsDesc (k := ℤ) fun s ↦ TauCeti.simplexChain (k := ℝ) s (1 : ℝ)

private theorem intToRealSingularChain_d (X : TopCat.{0}) (k : ℕ)
    (c : ((TauCeti.singularChains ℤ).obj X).X (k + 1)) :
    ((TauCeti.singularChains ℝ).obj X).d (k + 1) k (intToRealSingularChain X (k + 1) c) =
      intToRealSingularChain X k (((TauCeti.singularChains ℤ).obj X).d (k + 1) k c) :=
  LinearMap.congr_fun (TauCeti.singularChains_linearMap_ext
    (L := (((TauCeti.singularChains ℝ).obj X).d (k + 1) k).hom.restrictScalars ℤ ∘ₗ
      intToRealSingularChain X (k + 1))
    (L' := intToRealSingularChain X k ∘ₗ
      (((TauCeti.singularChains ℤ).obj X).d (k + 1) k).hom) fun s ↦ by
      simp only [intToRealSingularChain, LinearMap.comp_apply, LinearMap.restrictScalars_apply,
        TauCeti.chainsDesc_simplexChain_one, TauCeti.singularChains_d_simplexChain, map_sum,
        map_zsmul]) c

omit [I_M.Boundaryless] in
private theorem chainsDesc_real_pathClassIntegral_d
    {M : Type} [TopologicalSpace M] [ChartedSpace H_M M] [T2Space M] [IsManifold I_M ∞ M]
    (α : TauCeti.RoughForm I_M M ℝ 1)
    (y : ((TauCeti.singularChains ℝ).obj (.of M)).X 2) :
    TauCeti.chainsDesc (k := ℝ)
        (fun s ↦ TauCeti.pathClassIntegral α (.mk (TauCeti.TopCat.path₁ s)))
        (((TauCeti.singularChains ℝ).obj (.of M)).d 2 1 y) = 0 :=
  LinearMap.congr_fun (TauCeti.singularChains_linearMap_ext
    (L := TauCeti.chainsDesc (k := ℝ)
        (fun s ↦ TauCeti.pathClassIntegral α (.mk (TauCeti.TopCat.path₁ s))) ∘ₗ
      (((TauCeti.singularChains ℝ).obj (.of M)).d 2 1).hom)
    (L' := 0) fun τ ↦ by
      have hZ := TauCeti.HurewiczOne.chainsDesc_path₁_d (X := .of M)
        (f := fun q ↦ TauCeti.pathClassIntegral α q)
        (fun p q ↦ TauCeti.pathClassIntegral_trans p q)
        (TauCeti.simplexChain (k := ℤ) τ (1 : ℤ))
      rw [TauCeti.singularChains_d_simplexChain (n := 1), map_sum] at hZ
      simp only [map_zsmul, TauCeti.chainsDesc_simplexChain_one] at hZ
      rw [LinearMap.comp_apply, LinearMap.zero_apply,
        TauCeti.singularChains_d_simplexChain (n := 1), map_sum]
      simpa only [map_zsmul, TauCeti.chainsDesc_simplexChain_one] using hZ) y

omit [I_M.Boundaryless] in
/-- **Vanishing of `homologyPeriodHom`** when `H₁(M; ℝ)` is finite-dimensional and `b₁(M; ℝ) = 0`.
-/
theorem homologyPeriodHom_eq_zero_of_bettiNumber_one_eq_zero
    {M : Type} [TopologicalSpace M] [ChartedSpace H_M M] [T2Space M] [IsManifold I_M ∞ M]
    [Module.Finite ℝ (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℝ) 1).obj
      (ModuleCat.of ℝ ℝ)).obj (TopCat.of M))]
    (hbetti : TauCeti.bettiNumber ℝ M 1 = 0) (α : TauCeti.RoughForm I_M M ℝ 1) :
    TauCeti.homologyPeriodHom α = 0 := by
  have hsub : Subsingleton (((TauCeti.singularChains ℝ).obj (.of M)).homology 1) := by
    rw [TauCeti.bettiNumber_def] at hbetti
    exact (finrank_zero_iff (R := ℝ) (M := ((AlgebraicTopology.singularHomologyFunctor
      (ModuleCat.{0} ℝ) 1).obj (ModuleCat.of ℝ ℝ)).obj (TopCat.of M))).mp hbetti
  refine TauCeti.HurewiczOne.homology_one_addMonoidHom_ext fun c ↦ ?_
  rw [TauCeti.homologyPeriodHom_H₁AddEquivHomology_mk, AddMonoidHom.zero_apply]
  let cR := intToRealSingularChain (.of M) 1 c.1
  have hcR : cR ∈ LinearMap.ker (((TauCeti.singularChains ℝ).obj (.of M)).d 1 0).hom := by
    rw [LinearMap.mem_ker, intToRealSingularChain_d (.of M) 0 c.1,
      TauCeti.HurewiczOne.mem_cycles₁_iff.mp c.2, map_zero]
  have hcl0 : ((TauCeti.singularChains ℝ).obj (.of M)).moduleCatHomologyClass
      (n := 1) (m := 0) (by simp) (Submodule.subtype _) (fun z ↦ LinearMap.mem_ker.mp z.2)
      ⟨cR, hcR⟩ = 0 := Subsingleton.elim _ _
  rw [HomologicalComplex.moduleCatHomologyClass_eq_zero_iff (p := 2) _ _ _ _ (by simp)] at hcl0
  obtain ⟨y, hy⟩ := hcl0
  let g : (TopCat.toSSet.obj (.of M)).obj (.op (SimplexCategory.mk 1)) → ℝ :=
    fun s ↦ TauCeti.pathClassIntegral α (.mk (TauCeti.TopCat.path₁ s))
  have hcomp : TauCeti.chainsDesc (k := ℤ) g c.1 = TauCeti.chainsDesc (k := ℝ) g cR :=
    LinearMap.congr_fun (TauCeti.singularChains_linearMap_ext
      (L := TauCeti.chainsDesc (k := ℤ) g)
      (L' := (TauCeti.chainsDesc (k := ℝ) g).restrictScalars ℤ ∘ₗ intToRealSingularChain (.of M) 1)
      fun s ↦ by simp [intToRealSingularChain]) c.1
  rw [hcomp, show cR = ((TauCeti.singularChains ℝ).obj (.of M)).d 2 1 y from hy.symm]
  exact chainsDesc_real_pathClassIntegral_d α y

/-- **Global smooth potential of `μ_φ` when `b₁(M; ℝ) = 0`** (and `H₁(M; ℝ)` is finite-dim). -/
theorem exists_potential_legendrianMeanCurvatureForm
    {M : Type} [TopologicalSpace M] [ChartedSpace H_M M] [T2Space M] [IsManifold I_M ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I_M x)]
    [IsContMDiffRiemannianBundle I_M ∞ E_M (fun x : M ↦ TangentSpace I_M x)]
    [Module.Finite ℝ (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℝ) 1).obj
      (ModuleCat.of ℝ ℝ)).obj (TopCat.of M))]
    (φ : M → Metric.sphere (0 : E) 1) (hbetti : TauCeti.bettiNumber ℝ M 1 = 0) :
    ∃ ϑ : M → ℝ, ContMDiff I_M 𝓘(ℝ) ∞ ϑ ∧
      TauCeti.mextDeriv (TauCeti.RoughForm.ofFunction I_M ϑ) =
        (legendrianMeanCurvatureForm (n := n) J₀ hJ I_M φ).1 ∧
      ∀ (x : M) (u : TangentSpace I_M x),
        mfderiv I_M 𝓘(ℝ) ϑ x u = (legendrianMeanCurvatureForm (n := n) J₀ hJ I_M φ).1 x ![u] := by
  let μ := legendrianMeanCurvatureForm (n := n) J₀ hJ I_M φ
  obtain ⟨ψ, hψ, hdψ⟩ := TauCeti.exists_mextDeriv_eq_of_homologyPeriodHom_eq_zero (r := ⊤) le_top
    μ.isSmoothForm (mextDeriv_legendrianMeanCurvatureForm J₀ hJ φ)
    (homologyPeriodHom_eq_zero_of_bettiNumber_one_eq_zero hbetti μ.1)
  let ϑ : M → ℝ := fun x ↦ ψ x 0
  have hψ_eq : ψ = TauCeti.RoughForm.ofFunction I_M ϑ := ψ.eq_ofFunction
  rw [hψ_eq, TauCeti.isSmoothForm_ofFunction_iff] at hψ; rw [hψ_eq] at hdψ
  exact ⟨ϑ, hψ, hdψ, fun x u ↦ by rw [← TauCeti.mextDeriv_ofFunction_apply ϑ x u, hdψ]⟩

/-- **Global smooth potential of `μ_φ` on a compact manifold with `b₁(M; ℝ) = 0`.** -/
theorem exists_potential_legendrianMeanCurvatureForm_of_compact
    {M : Type} [TopologicalSpace M] [ChartedSpace H_M M] [T2Space M] [CompactSpace M]
    [IsManifold I_M ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace I_M x)]
    [IsContMDiffRiemannianBundle I_M ∞ E_M (fun x : M ↦ TangentSpace I_M x)]
    (φ : M → Metric.sphere (0 : E) 1) (hbetti : TauCeti.bettiNumber ℝ M 1 = 0) :
    ∃ ϑ : M → ℝ, ContMDiff I_M 𝓘(ℝ) ∞ ϑ ∧
      TauCeti.mextDeriv (TauCeti.RoughForm.ofFunction I_M ϑ) =
        (legendrianMeanCurvatureForm (n := n) J₀ hJ I_M φ).1 ∧
      ∀ (x : M) (u : TangentSpace I_M x),
        mfderiv I_M 𝓘(ℝ) ϑ x u = (legendrianMeanCurvatureForm (n := n) J₀ hJ I_M φ).1 x ![u] := by
  obtain ⟨f, hf⟩ := TauCeti.exists_isMorse (I := I_M) (M := M)
  have : Module.Finite ℝ (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℝ) 1).obj
      (ModuleCat.of ℝ ℝ)).obj (TopCat.of M)) :=
    hf.finite_singularHomology (ModuleCat.of ℝ ℝ) 1
  exact exists_potential_legendrianMeanCurvatureForm J₀ hJ φ hbetti

end ClosedMeanCurvatureForm

/-! ### 2. Phase-Rotated Fields, Curvature Identities, and Totally Geodesic Witness -/

section IsotropicCurvature

variable {E_M : Type*} [NormedAddCommGroup E_M] [NormedSpace ℝ E_M] [FiniteDimensional ℝ E_M]
  {H_M : Type*} [TopologicalSpace H_M] (I_M : ModelWithCorners ℝ E_M H_M)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H_M M] [T2Space M] [IsManifold I_M ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I_M x)]
  [IsContMDiffRiemannianBundle I_M ∞ E_M (fun x : M ↦ TangentSpace I_M x)]

/-- **Isotropic curvature on a `4`-frame** `(e₀, e₁, e₂, e₃)` in `T_x M`:
`I(e₀, e₁, e₂, e₃) = R₀₂₀₂ + R₀₃₀₃ + R₁₂₁₂ + R₁₃₁₃ - 2 R₀₁₂₃`, where
`R_{ijkl} = ⟪R(e_i, e_j) e_l, e_k⟫` (matching `R_{1313} = 1` on the round unit sphere). -/
def isotropicCurvature4Frame (x : M) (e : Fin 4 → TangentSpace I_M x) : ℝ :=
  let R := (leviCivitaConnection I_M M).curvatureTensor x
  inner ℝ (R (e 0) (e 2) (e 2)) (e 0) + inner ℝ (R (e 0) (e 3) (e 3)) (e 0) +
    inner ℝ (R (e 1) (e 2) (e 2)) (e 1) + inner ℝ (R (e 1) (e 3) (e 3)) (e 1) -
    2 * inner ℝ (R (e 0) (e 1) (e 3)) (e 2)

theorem isotropicCurvature4Frame_def (x : M) (e : Fin 4 → TangentSpace I_M x) :
    isotropicCurvature4Frame I_M x e =
      inner ℝ ((leviCivitaConnection I_M M).curvatureTensor x (e 0) (e 2) (e 2)) (e 0) +
        inner ℝ ((leviCivitaConnection I_M M).curvatureTensor x (e 0) (e 3) (e 3)) (e 0) +
        inner ℝ ((leviCivitaConnection I_M M).curvatureTensor x (e 1) (e 2) (e 2)) (e 1) +
        inner ℝ ((leviCivitaConnection I_M M).curvatureTensor x (e 1) (e 3) (e 3)) (e 1) -
        2 * inner ℝ ((leviCivitaConnection I_M M).curvatureTensor x (e 0) (e 1) (e 3)) (e 2) := by
  rw [isotropicCurvature4Frame]

end IsotropicCurvature

section PhaseRotatedFieldsAndCurvature

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {n : ℕ} [Fact (Module.finrank ℝ E = (2 * n + 1) + 1)]
  (J₀ : E →ₗᵢ[ℝ] E) (hJ : ∀ v, J₀ (J₀ v) = -v)

local notation "ι" => ((↑) : Metric.sphere (0 : E) 1 → E)
local notation "dι" => mvfderiv (𝓡 (2 * n + 1)) ((↑) : Metric.sphere (0 : E) 1 → E)

omit [FiniteDimensional ℝ E] hJ in
/-- Ambient complex phase rotation `e^{iθ} a = cos θ • a + sin θ • J₀ a`. -/
def phaseRotate (θ : ℝ) (a : E) : E :=
  Real.cos θ • a + Real.sin θ • J₀ a

omit [FiniteDimensional ℝ E] hJ in
@[simp] theorem phaseRotate_apply (θ : ℝ) (a : E) :
    phaseRotate J₀ θ a = Real.cos θ • a + Real.sin θ • J₀ a := by
  rw [phaseRotate]

omit [FiniteDimensional ℝ E] in
include hJ in
/-- Ambient phase rotation `e^{iθ}` is an orthogonal transformation of `E`. -/
theorem inner_phaseRotate_phaseRotate (θ : ℝ) (a b : E) :
    inner ℝ (phaseRotate J₀ θ a) (phaseRotate J₀ θ b) = inner ℝ a b := by
  simp only [phaseRotate, inner_add_left, inner_add_right, real_inner_smul_left,
    real_inner_smul_right, J₀.inner_map_map]
  have hskew : inner ℝ (J₀ a) b + inner ℝ a (J₀ b) = 0 := by
    rw [inner_complexStructure_left J₀ hJ]; ring
  linear_combination inner ℝ a b * Real.cos_sq_add_sin_sq θ + Real.cos θ * Real.sin θ * hskew

omit [FiniteDimensional ℝ E] in
include hJ in
private theorem phaseRotate_neg_phaseRotate (θ : ℝ) (z : E) :
    phaseRotate J₀ θ (phaseRotate J₀ (-θ) z) = z := by
  simp only [phaseRotate, Real.cos_neg, Real.sin_neg, neg_smul, map_add, map_neg, map_smul, hJ,
    smul_neg, smul_add, smul_smul, neg_neg]
  have hc : Real.cos θ * Real.cos θ + Real.sin θ * Real.sin θ = 1 := by
    simpa [sq] using Real.cos_sq_add_sin_sq θ
  calc (Real.cos θ * Real.cos θ) • z + -((Real.cos θ * Real.sin θ) • J₀ z) +
        ((Real.sin θ * Real.cos θ) • J₀ z + (Real.sin θ * Real.sin θ) • z)
      = (Real.cos θ * Real.cos θ + Real.sin θ * Real.sin θ) • z := by module
    _ = z := by rw [hc, one_smul]

omit [FiniteDimensional ℝ E] in
include hJ in
private theorem sum_inner_phaseRotate_mul {ι_E : Type*} [Fintype ι_E]
    (a : OrthonormalBasis ι_E ℝ E) (θ : ℝ) (z₁ z₂ : E) :
    (∑ A, inner ℝ (phaseRotate J₀ θ (a A)) z₁ * inner ℝ (phaseRotate J₀ θ (a A)) z₂) =
      inner ℝ z₁ z₂ := by
  have hR (A : ι_E) (w : E) :
      inner ℝ (phaseRotate J₀ θ (a A)) w = inner ℝ (a A) (phaseRotate J₀ (-θ) w) := by
    have h1 := inner_phaseRotate_phaseRotate J₀ hJ θ (a A) (phaseRotate J₀ (-θ) w)
    rwa [phaseRotate_neg_phaseRotate J₀ hJ θ w] at h1
  simp_rw [hR]
  have hparseval : ∑ A, inner ℝ (a A) (phaseRotate J₀ (-θ) z₁) *
        inner ℝ (a A) (phaseRotate J₀ (-θ) z₂) =
      inner ℝ (phaseRotate J₀ (-θ) z₁) (phaseRotate J₀ (-θ) z₂) := by
    conv_rhs => rw [← a.sum_repr' (phaseRotate J₀ (-θ) z₁)]
    simp only [sum_inner, real_inner_smul_left]
  rw [hparseval, inner_phaseRotate_phaseRotate J₀ hJ]

section OnLegendrianManifold

variable {E_M : Type*} [NormedAddCommGroup E_M] [NormedSpace ℝ E_M] [FiniteDimensional ℝ E_M]
  {H_M : Type*} [TopologicalSpace H_M] {I_M : ModelWithCorners ℝ E_M H_M}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H_M M] [I_M.Boundaryless] [T2Space M]
  [IsManifold I_M ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace I_M x)]
  [IsContMDiffRiemannianBundle I_M ∞ E_M (fun x : M ↦ TangentSpace I_M x)]

local notation "σ" => legendrianCubicForm (n := n) J₀ I_M
local notation "μ" => legendrianMeanCurvatureForm (n := n) J₀ hJ I_M

omit [FiniteDimensional ℝ E] hJ [I_M.Boundaryless] [T2Space M]
  [IsContMDiffRiemannianBundle I_M ∞ E_M (fun x : M ↦ TangentSpace I_M x)] in
variable (I_M) in
/-- The **phase-rotated tangential projection field** `X_a = (e^{iη} a)^⊤` on `M` associated to an
ambient vector `a : E` and phase function `η : M → ℝ`, defined via fibrewise Riesz duality so that
`⟪X_a(x), w⟫ = ⟪e^{iη(x)} a, d(ι ∘ φ)_x w⟫`. -/
def rotatedTangentField (φ : M → Metric.sphere (0 : E) 1) (η : M → ℝ) (a : E) (x : M) :
    TangentSpace I_M x :=
  Riemannian.Tensor.rieszDual (I := I_M) x
    ((innerSL ℝ (phaseRotate J₀ (η x) a)).comp
      ((dι (φ x)).comp (mfderiv I_M (𝓡 (2 * n + 1)) φ x)))

omit [FiniteDimensional ℝ E] hJ [I_M.Boundaryless] [T2Space M]
  [IsContMDiffRiemannianBundle I_M ∞ E_M (fun x : M ↦ TangentSpace I_M x)] in
@[simp] theorem inner_rotatedTangentField (φ : M → Metric.sphere (0 : E) 1) (η : M → ℝ) (a : E)
    (x : M) (w : TangentSpace I_M x) :
    inner ℝ (rotatedTangentField (n := n) J₀ I_M φ η a x) w =
      inner ℝ (phaseRotate J₀ (η x) a) (dι (φ x) (mfderiv I_M (𝓡 (2 * n + 1)) φ x w)) :=
  Riemannian.Tensor.inner_rieszDual _ w

omit [FiniteDimensional ℝ E] hJ [I_M.Boundaryless] [T2Space M] in
/-- Smoothness of `rotatedTangentField` for smooth `φ : M → S²ⁿ⁺¹` and smooth `η : M → ℝ`. -/
theorem contMDiff_rotatedTangentField {φ : M → Metric.sphere (0 : E) 1} {η : M → ℝ}
    (hφ : ContMDiff I_M (𝓡 (2 * n + 1)) ∞ φ) (hη : ContMDiff I_M 𝓘(ℝ) ∞ η) (a : E) :
    CMDiff ∞ (T% (rotatedTangentField (n := n) J₀ I_M φ η a)) := by
  have : IsManifold I_M (∞ + 1) M := by simpa using (inferInstance : IsManifold I_M ∞ M)
  have hψ : ContMDiff I_M 𝓘(ℝ, E) ∞ (ι ∘ φ) := contMDiff_coe_sphere.comp hφ
  have hrot : ContMDiff I_M 𝓘(ℝ, E) ∞ (fun y ↦ phaseRotate J₀ (η y) a) :=
    ((Real.contDiff_cos.contMDiff.comp hη).smul contMDiff_const).add
      ((Real.contDiff_sin.contMDiff.comp hη).smul contMDiff_const)
  intro x
  refine Riemannian.Tensor.contMDiffAt_rieszDual (I := I_M) x (mem_chart_source H_M x) fun j ↦ ?_
  have hframe_on : ContMDiffOn I_M I_M.tangent ∞
      (fun y ↦ (TotalSpace.mk' E_M y (Riemannian.Tensor.chartLocalFrame (I := I_M) x j y) :
        TangentBundle I_M M)) (chartAt H_M x).source := by
    simpa only [TangentBundle.trivializationAt_baseSet] using
      Riemannian.Tensor.contMDiffOn_chartLocalFrame (I := I_M) (n := ∞) x j
  have hψF : ContMDiffAt I_M 𝓘(ℝ, E) ∞
      (fun y ↦ mvfderiv I_M (ι ∘ φ) y (Riemannian.Tensor.chartLocalFrame (I := I_M) x j y)) x :=
    (hψ.contMDiffOn.contMDiffOn_mvfderiv_apply (chartAt H_M x).open_source hframe_on
      (by simp)).contMDiffAt ((chartAt H_M x).open_source.mem_nhds (mem_chart_source H_M x))
  refine (isBoundedBilinearMap_inner.contDiff.comp_contMDiffAt
    ((hrot x).prodMk_space hψF)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦ ?_)
  dsimp only [Function.comp_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply]
  rw [mvfderiv_coe_sphere_comp_apply ((hφ y).mdifferentiableAt (by simp))]

/-- **Covariant derivative of the phase-rotated field**:
`⟪∇_u X_a, v⟫ = ∑ l, (σ_φ(u, v, b l) - (dη u) ⟪v, b l⟫) ⟪e^{iη(x)} a, J₀ d(ι ∘ φ)(b l)⟫ -
  ⟪u, v⟫ ⟪e^{iη(x)} a, φ x⟫`. -/
theorem inner_leviCivitaConnection_rotatedTangentField {φ : M → Metric.sphere (0 : E) 1} {η : M → ℝ}
    (hL : TauCeti.IsLegendrianImmersion I_M
      ((complexStructureSymplecticForm J₀ hJ).sphereContactForm (2 * n + 1)).kerDistribution φ)
    (hiso : IsIsometricImmersion I_M (𝓡 (2 * n + 1)) ∞ φ)
    (hη : ContMDiff I_M 𝓘(ℝ) ∞ η) (a : E)
    {ι_B : Type*} [Fintype ι_B] (x : M) (b : OrthonormalBasis ι_B ℝ (TangentSpace I_M x))
    (u v : TangentSpace I_M x) :
    inner ℝ (leviCivitaConnection I_M M (rotatedTangentField (n := n) J₀ I_M φ η a) x u) v =
      (∑ l, (σ φ x ![u, v, b l] - mvfderiv I_M η x u * inner ℝ v (b l)) *
        inner ℝ (phaseRotate J₀ (η x) a)
          (J₀ (dι (φ x) (mfderiv I_M (𝓡 (2 * n + 1)) φ x (b l))))) -
      inner ℝ u v * inner ℝ (phaseRotate J₀ (η x) a) (φ x : E) := by
  have : IsManifold I_M (minSmoothness ℝ 2) M := by
    rw [minSmoothness_of_isRCLikeNormedField]; infer_instance
  let X := rotatedTangentField (n := n) J₀ I_M φ η a
  let V := FiberBundle.extend E_M v
  have hX_md : MDiffAt (T% X) x :=
    (contMDiff_rotatedTangentField J₀ hiso.contMDiff hη a x).mdifferentiableAt (by simp)
  have hV_md : MDiffAt (T% V) x := FiberBundle.mdifferentiableAt_extend I_M E_M v
  have hVx : V x = v := FiberBundle.extend_apply_self E_M v
  have hψ_at : ContMDiffAt I_M 𝓘(ℝ, E) 2 (ι ∘ φ) x :=
    ((contMDiff_coe_sphere.comp hiso.contMDiff).of_le (by simp)).contMDiffAt
  have hψ_d (y : M) (w : TangentSpace I_M y) :=
    mvfderiv_coe_sphere_comp_apply (hiso.mdifferentiableAt (by simp) y) w
  have hmet := (CovariantDerivative.isMetricCompatible_leviCivitaConnection I_M).mvfderiv_inner_eq
    (FiberBundle.extend E_M u) hX_md hV_md
  dsimp only at hmet; rw [FiberBundle.extend_apply_self E_M u, hVx] at hmet
  have hfn : (fun y ↦ inner ℝ (X y) (V y)) =
      fun y ↦ inner ℝ (phaseRotate J₀ (η y) a) (mvfderiv I_M (ι ∘ φ) y (V y)) :=
    funext fun y ↦ by rw [inner_rotatedTangentField, hψ_d]
  have hrot_hasDeriv : HasDerivAt (fun t : ℝ ↦ phaseRotate J₀ t a)
      (J₀ (phaseRotate J₀ (η x) a)) (η x) := by
    have hd : HasDerivAt (fun t : ℝ ↦ Real.cos t • a + Real.sin t • J₀ a)
        (-Real.sin (η x) • a + Real.cos (η x) • J₀ a) (η x) :=
      ((Real.hasDerivAt_cos (η x)).smul_const a).add
        ((Real.hasDerivAt_sin (η x)).smul_const (J₀ a))
    have heq : J₀ (phaseRotate J₀ (η x) a) = -Real.sin (η x) • a + Real.cos (η x) • J₀ a := by
      simp only [phaseRotate, map_add, map_smul, hJ, smul_neg, neg_smul]; abel
    rwa [← heq] at hd
  have hrot_d : mvfderiv I_M (fun y ↦ phaseRotate J₀ (η y) a) x u =
      mvfderiv I_M η x u • J₀ (phaseRotate J₀ (η x) a) := by
    have hcomp := TauCeti.mvfderiv_comp_apply_of_differentiableAt (I := I_M)
      (φ := fun t : ℝ ↦ phaseRotate J₀ t a) (g := η) (x := x)
      hrot_hasDeriv.differentiableAt ((hη x).mdifferentiableAt (by simp)) u
    rw [hrot_hasDeriv.hasFDerivAt.fderiv, ContinuousLinearMap.toSpanSingleton_apply] at hcomp
    exact hcomp
  have hrot_md : MDiffAt (fun y ↦ phaseRotate J₀ (η y) a) x :=
    hrot_hasDeriv.differentiableAt.mdifferentiableAt.comp x ((hη x).mdifferentiableAt (by simp))
  have hd := TauCeti.mvfderiv_inner_apply (𝕜 := ℝ) hrot_md
    (TauCeti.mdifferentiableAt_mvfderiv_apply hψ_at (by simp) hV_md) u
  rw [hfn, hd, hrot_d, mvfderiv_mvfderiv_coe_sphere_comp_eq hiso hV_md u, hVx, hψ_d,
    inner_sub_right, inner_add_right, real_inner_smul_right, real_inner_smul_left] at hmet
  have hφ2 : ContMDiffAt I_M (𝓡 (2 * n + 1)) 2 φ x := (hiso.contMDiff.of_le (by simp)).contMDiffAt
  have hX_grad : inner ℝ (X x) (leviCivitaConnection I_M M V x u) =
      inner ℝ (phaseRotate J₀ (η x) a)
        (dι (φ x) (mfderiv I_M (𝓡 (2 * n + 1)) φ x (leviCivitaConnection I_M M V x u))) :=
    inner_rotatedTangentField (n := n) J₀ (I_M := I_M) φ η a x _
  have hterm1 : inner ℝ (J₀ (phaseRotate J₀ (η x) a))
      (dι (φ x) (mfderiv I_M (𝓡 (2 * n + 1)) φ x v)) =
      -∑ l, inner ℝ v (b l) * inner ℝ (phaseRotate J₀ (η x) a)
        (J₀ (dι (φ x) (mfderiv I_M (𝓡 (2 * n + 1)) φ x (b l)))) := by
    rw [inner_complexStructure_left J₀ hJ, ← neg_eq_iff_eq_neg, neg_neg]
    conv_lhs => rw [← b.sum_repr' v]
    simp only [map_sum, map_smul, inner_sum, real_inner_smul_right]
    exact Finset.sum_congr rfl fun l _ ↦ by rw [real_inner_comm (b l) v]
  have hterm2 : inner ℝ (phaseRotate J₀ (η x) a)
      (dι (φ x) (manifoldSecondFundamentalForm I_M (𝓡 (2 * n + 1)) φ x u v)) =
      ∑ l, σ φ x ![u, v, b l] * inner ℝ (phaseRotate J₀ (η x) a)
        (J₀ (dι (φ x) (mfderiv I_M (𝓡 (2 * n + 1)) φ x (b l)))) := by
    rw [inner_eq_legendrianSphere_parseval J₀ hJ hL hiso x b]
    have htan (l : ι_B) : inner ℝ (dι (φ x) (mfderiv I_M (𝓡 (2 * n + 1)) φ x (b l)))
        (dι (φ x) (manifoldSecondFundamentalForm I_M (𝓡 (2 * n + 1)) φ x u v)) = 0 := by
      rw [← inner_tangentSpace_sphere (n := 2 * n + 1)]
      exact Submodule.inner_right_of_mem_orthogonal (LinearMap.mem_range_self _ (b l))
        (manifoldSecondFundamentalForm_mem_orthogonal (I_M := I_M) (I_N := 𝓡 (2 * n + 1)) φ x u v)
    have hrad : inner ℝ (φ x : E)
        (dι (φ x) (manifoldSecondFundamentalForm I_M (𝓡 (2 * n + 1)) φ x u v)) = 0 :=
      inner_coe_mvfderiv_subtypeVal_sphere (n := 2 * n + 1) (φ x) _
    have hreeb : inner ℝ (J₀ (φ x : E))
        (dι (φ x) (manifoldSecondFundamentalForm I_M (𝓡 (2 * n + 1)) φ x u v)) = 0 := by
      rw [real_inner_comm]; exact inner_secondFundamentalForm_reeb_eq_zero J₀ hJ hL hiso x u v
    simp only [htan, mul_zero, Finset.sum_const_zero, zero_add, hrad, hreeb, add_zero]
    exact Finset.sum_congr rfl fun l _ ↦ by
      rw [legendrianCubicForm_apply J₀ hφ2, real_inner_comm (J₀ _) (dι (φ x) _), mul_comm]; rfl
  rw [hterm1, hterm2, hX_grad] at hmet
  simp_rw [sub_mul, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum]; linarith

omit [FiniteDimensional ℝ E] [I_M.Boundaryless] [T2Space M]
  [IsContMDiffRiemannianBundle I_M ∞ E_M (fun x : M ↦ TangentSpace I_M x)] in
include hJ in
/-- **Covariance identity for phase-rotated fields**: for any orthonormal basis `a` of `E`,
`∑ A, ⟪X_A(x), u⟫ ⟪X_A(x), v⟫ = ⟪u, v⟫`. -/
theorem sum_inner_mul_inner_rotatedTangentField {φ : M → Metric.sphere (0 : E) 1}
    (hiso : IsIsometricImmersion I_M (𝓡 (2 * n + 1)) ∞ φ) (η : M → ℝ)
    {ι_E : Type*} [Fintype ι_E] (a : OrthonormalBasis ι_E ℝ E)
    (x : M) (u v : TangentSpace I_M x) :
    (∑ A, inner ℝ (rotatedTangentField (n := n) J₀ I_M φ η (a A) x) u *
        inner ℝ (rotatedTangentField (n := n) J₀ I_M φ η (a A) x) v) =
      inner ℝ u v := by
  simp_rw [inner_rotatedTangentField]
  rw [sum_inner_phaseRotate_mul J₀ hJ a (η x), ← inner_tangentSpace_sphere (n := 2 * n + 1),
    hiso.inner_mfderiv]

/-- **Vanishing acceleration sum for phase-rotated fields**: `∑ A, ∇_{X_A} X_A = 0`. -/
theorem sum_leviCivitaConnection_self_rotatedTangentField {φ : M → Metric.sphere (0 : E) 1}
    (hL : TauCeti.IsLegendrianImmersion I_M
      ((complexStructureSymplecticForm J₀ hJ).sphereContactForm (2 * n + 1)).kerDistribution φ)
    (hiso : IsIsometricImmersion I_M (𝓡 (2 * n + 1)) ∞ φ)
    {η : M → ℝ} (hη : ContMDiff I_M 𝓘(ℝ) ∞ η)
    {ι_E : Type*} [Fintype ι_E] (a : OrthonormalBasis ι_E ℝ E) (x : M) :
    (∑ A, leviCivitaConnection I_M M (rotatedTangentField (n := n) J₀ I_M φ η (a A)) x
        (rotatedTangentField (n := n) J₀ I_M φ η (a A) x)) = 0 := by
  have : FiniteDimensional ℝ (TangentSpace I_M x) :=
    VectorBundle.finiteDimensional ℝ E_M (TangentSpace I_M) x
  let b := stdOrthonormalBasis ℝ (TangentSpace I_M x)
  refine ext_inner_right ℝ fun v ↦ ?_; rw [sum_inner, inner_zero_left]
  have hterm (A : ι_E) :
      inner ℝ (leviCivitaConnection I_M M (rotatedTangentField (n := n) J₀ I_M φ η (a A)) x
          (rotatedTangentField (n := n) J₀ I_M φ η (a A) x)) v =
        ∑ i, inner ℝ (rotatedTangentField (n := n) J₀ I_M φ η (a A) x) (b i) *
          inner ℝ (leviCivitaConnection I_M M (rotatedTangentField (n := n) J₀ I_M φ η (a A)) x
            (b i)) v := by
    conv_lhs => rw [← b.sum_repr' (rotatedTangentField (n := n) J₀ I_M φ η (a A) x)]
    simp only [map_sum, map_smul, sum_inner, real_inner_smul_left, real_inner_comm (b _)]
  simp_rw [hterm, inner_rotatedTangentField,
    inner_leviCivitaConnection_rotatedTangentField J₀ hJ hL hiso hη _ x b]
  rw [Finset.sum_comm]; refine Finset.sum_eq_zero fun i _ ↦ ?_
  simp_rw [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]; rw [Finset.sum_comm]
  have h1 : ∑ l, ∑ A, inner ℝ (phaseRotate J₀ (η x) (a A))
        (dι (φ x) (mfderiv I_M (𝓡 (2 * n + 1)) φ x (b i))) *
        ((σ φ x ![b i, v, b l] - mvfderiv I_M η x (b i) * inner ℝ v (b l)) *
          inner ℝ (phaseRotate J₀ (η x) (a A))
            (J₀ (dι (φ x) (mfderiv I_M (𝓡 (2 * n + 1)) φ x (b l))))) = 0 := by
    refine Finset.sum_eq_zero fun l _ ↦ ?_
    have hfac (A : ι_E) : inner ℝ (phaseRotate J₀ (η x) (a A))
          (dι (φ x) (mfderiv I_M (𝓡 (2 * n + 1)) φ x (b i))) *
          ((σ φ x ![b i, v, b l] - mvfderiv I_M η x (b i) * inner ℝ v (b l)) *
            inner ℝ (phaseRotate J₀ (η x) (a A))
              (J₀ (dι (φ x) (mfderiv I_M (𝓡 (2 * n + 1)) φ x (b l))))) =
        (σ φ x ![b i, v, b l] - mvfderiv I_M η x (b i) * inner ℝ v (b l)) *
          (inner ℝ (phaseRotate J₀ (η x) (a A))
              (dι (φ x) (mfderiv I_M (𝓡 (2 * n + 1)) φ x (b i))) *
            inner ℝ (phaseRotate J₀ (η x) (a A))
              (J₀ (dι (φ x) (mfderiv I_M (𝓡 (2 * n + 1)) φ x (b l))))) := by ring
    simp_rw [hfac, ← Finset.mul_sum, sum_inner_phaseRotate_mul J₀ hJ a (η x)]
    have hz : inner ℝ (dι (φ x) (mfderiv I_M (𝓡 (2 * n + 1)) φ x (b i)))
        (J₀ (dι (φ x) (mfderiv I_M (𝓡 (2 * n + 1)) φ x (b l)))) = 0 := by
      rw [real_inner_comm]; exact inner_complexStructure_mfderiv_legendrian_eq_zero J₀ hJ hL x _ _
    rw [hz, mul_zero]
  have h2 : ∑ A, inner ℝ (phaseRotate J₀ (η x) (a A))
        (dι (φ x) (mfderiv I_M (𝓡 (2 * n + 1)) φ x (b i))) *
        (inner ℝ (b i) v * inner ℝ (phaseRotate J₀ (η x) (a A)) (φ x : E)) = 0 := by
    have hfac (A : ι_E) : inner ℝ (phaseRotate J₀ (η x) (a A))
          (dι (φ x) (mfderiv I_M (𝓡 (2 * n + 1)) φ x (b i))) *
          (inner ℝ (b i) v * inner ℝ (phaseRotate J₀ (η x) (a A)) (φ x : E)) =
        inner ℝ (b i) v * (inner ℝ (phaseRotate J₀ (η x) (a A))
            (dι (φ x) (mfderiv I_M (𝓡 (2 * n + 1)) φ x (b i))) *
          inner ℝ (phaseRotate J₀ (η x) (a A)) (φ x : E)) := by ring
    simp_rw [hfac, ← Finset.mul_sum, sum_inner_phaseRotate_mul J₀ hJ a (η x)]
    have hz : inner ℝ (dι (φ x) (mfderiv I_M (𝓡 (2 * n + 1)) φ x (b i))) (φ x : E) = 0 := by
      rw [real_inner_comm]; exact inner_coe_mvfderiv_subtypeVal_sphere (n := 2 * n + 1) _ _
    rw [hz, mul_zero]
  rw [h1, h2, sub_self]

/-- **Gauss curvature equation for Legendrian submanifolds of `S²ⁿ⁺¹`** in terms of `σ_φ`. -/
theorem inner_curvatureTensor_legendrianSphere {φ : M → Metric.sphere (0 : E) 1}
    (hL : TauCeti.IsLegendrianImmersion I_M
      ((complexStructureSymplecticForm J₀ hJ).sphereContactForm (2 * n + 1)).kerDistribution φ)
    (hiso : IsIsometricImmersion I_M (𝓡 (2 * n + 1)) ∞ φ)
    {ι_B : Type*} [Fintype ι_B] (x : M) (b : OrthonormalBasis ι_B ℝ (TangentSpace I_M x))
    (u v w z : TangentSpace I_M x) :
    inner ℝ ((leviCivitaConnection I_M M).curvatureTensor x u v w) z =
      inner ℝ v w * inner ℝ u z - inner ℝ u w * inner ℝ v z +
        ∑ l, (σ φ x ![v, w, b l] * σ φ x ![u, z, b l] -
          σ φ x ![u, w, b l] * σ φ x ![v, z, b l]) := by
  have hφ2 : ContMDiffAt I_M (𝓡 (2 * n + 1)) 2 φ x := (hiso.contMDiff.of_le (by simp)).contMDiffAt
  rw [inner_curvatureTensor_eq_ambient_add_secondFundamentalForm (hiso.of_le (by simp)) x u v w z,
    TauCeti.curvatureTensor_sphere, inner_sub_left, real_inner_smul_left, real_inner_smul_left,
    hiso.inner_mfderiv, hiso.inner_mfderiv, hiso.inner_mfderiv, hiso.inner_mfderiv,
    inner_normal_reebOrtho_eq_sum J₀ hJ hL hiso x b
      (manifoldSecondFundamentalForm_mem_orthogonal (I_M := I_M) (I_N := 𝓡 (2 * n + 1)) φ x v w)
      (inner_secondFundamentalForm_reeb_eq_zero J₀ hJ hL hiso x v w),
    inner_normal_reebOrtho_eq_sum J₀ hJ hL hiso x b
      (manifoldSecondFundamentalForm_mem_orthogonal (I_M := I_M) (I_N := 𝓡 (2 * n + 1)) φ x u w)
      (inner_secondFundamentalForm_reeb_eq_zero J₀ hJ hL hiso x u w),
    add_sub_assoc, ← Finset.sum_sub_distrib]
  congr 1; exact Finset.sum_congr rfl fun l _ ↦ by simp [legendrianCubicForm_apply J₀ hφ2]

/-- **Partial-Ricci trace formula** for a Legendrian isometric immersion `φ : M → S²ⁿ⁺¹`. -/
theorem sum_ricciTensor_legendrianSphere {φ : M → Metric.sphere (0 : E) 1}
    (hL : TauCeti.IsLegendrianImmersion I_M
      ((complexStructureSymplecticForm J₀ hJ).sphereContactForm (2 * n + 1)).kerDistribution φ)
    (hiso : IsIsometricImmersion I_M (𝓡 (2 * n + 1)) ∞ φ)
    {ι_B : Type*} [Fintype ι_B] (x : M) (b : OrthonormalBasis ι_B ℝ (TangentSpace I_M x))
    (s : Finset ι_B) :
    (∑ i ∈ s, (leviCivitaConnection I_M M).ricciTensor x (b i) (b i)) =
      (s.card : ℝ) * ((n : ℝ) - 1) +
        (∑ i ∈ s, ∑ l, (μ φ).1 x ![b l] * σ φ x ![b i, b i, b l]) -
        ∑ i ∈ s, ∑ j, ∑ l, (σ φ x ![b i, b j, b l]) ^ 2 := by
  classical
  have hcard : (Fintype.card ι_B : ℝ) = (n : ℝ) := by
    exact_mod_cast (Module.finrank_eq_card_basis b.toBasis).symm.trans <|
      (TauCeti.finrank_tangentSpace x).trans
        ((isLegendrianImmersion_sphereContactForm_iff J₀ hJ φ).mp hL).2.1
  have hric (i : ι_B) : (leviCivitaConnection I_M M).ricciTensor x (b i) (b i) =
      ((n : ℝ) - 1) + (∑ l, (μ φ).1 x ![b l] * σ φ x ![b i, b i, b l]) -
        ∑ j, ∑ l, (σ φ x ![b i, b j, b l]) ^ 2 := by
    rw [CovariantDerivative.ricciTensor_eq_sum_inner _ x b]
    have hterm (j : ι_B) :
        inner ℝ (b j) ((leviCivitaConnection I_M M).curvatureTensor x (b j) (b i) (b i)) =
          (1 - if j = i then (1 : ℝ) else 0) +
            ∑ l, (σ φ x ![b i, b i, b l] * σ φ x ![b j, b j, b l] -
              (σ φ x ![b i, b j, b l]) ^ 2) := by
      rw [real_inner_comm, inner_curvatureTensor_legendrianSphere J₀ hJ hL hiso x b]
      have hji : inner ℝ (b j) (b i) = if j = i then 1 else 0 :=
        orthonormal_iff_ite.mp b.orthonormal j i
      have hij : inner ℝ (b i) (b j) = if j = i then 1 else 0 := by rw [real_inner_comm, hji]
      have hjj : inner ℝ (b j) (b j) = 1 := by simp
      have hii : inner ℝ (b i) (b i) = 1 := by simp
      have hsq_if : (if j = i then (1 : ℝ) else 0) * (if j = i then 1 else 0) =
          if j = i then 1 else 0 := by split_ifs <;> norm_num
      rw [hii, hjj, hji, hij, one_mul, hsq_if]
      congr 1; exact Finset.sum_congr rfl fun l _ ↦ by
        rw [legendrianCubicForm_swap_01 J₀ φ x (b j) (b i) (b l), sq]
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, mul_one, hcard, Finset.sum_ite_eq']
    simp only [Finset.mem_univ, ↓reduceIte]
    rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
      (f := fun j l ↦ σ φ x ![b i, b i, b l] * σ φ x ![b j, b j, b l])]
    have hμ : ∑ l, ∑ j, σ φ x ![b i, b i, b l] * σ φ x ![b j, b j, b l] =
        ∑ l, (μ φ).1 x ![b l] * σ φ x ![b i, b i, b l] :=
      Finset.sum_congr rfl fun l _ ↦ by
        rw [← Finset.mul_sum, ← legendrianMeanCurvatureForm_eq_sum_legendrianCubicForm J₀ hJ hL
          hiso x b (b l), mul_comm]
    rw [hμ]; ring
  simp_rw [hric, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]

/-- **Gauss formula for isotropic curvature of a Legendrian submanifold of `S²ⁿ⁺¹`** on any
orthonormal `4`-frame `e` in `T_x M`. -/
theorem isotropicCurvature4Frame_legendrianSphere {φ : M → Metric.sphere (0 : E) 1}
    (hL : TauCeti.IsLegendrianImmersion I_M
      ((complexStructureSymplecticForm J₀ hJ).sphereContactForm (2 * n + 1)).kerDistribution φ)
    (hiso : IsIsometricImmersion I_M (𝓡 (2 * n + 1)) ∞ φ)
    {ι_B : Type*} [Fintype ι_B] (x : M) (b : OrthonormalBasis ι_B ℝ (TangentSpace I_M x))
    (e : Fin 4 → TangentSpace I_M x) (he : Orthonormal ℝ e) :
    isotropicCurvature4Frame I_M x e =
      4 + ∑ l, ((σ φ x ![e 0, e 0, b l] + σ φ x ![e 1, e 1, b l]) *
          (σ φ x ![e 2, e 2, b l] + σ φ x ![e 3, e 3, b l]) -
        (σ φ x ![e 0, e 2, b l] + σ φ x ![e 1, e 3, b l]) ^ 2 -
        (σ φ x ![e 0, e 3, b l] - σ φ x ![e 1, e 2, b l]) ^ 2) := by
  have hσ := legendrianCubicForm_swap_01 (n := n) (I_M := I_M) J₀ φ x
  have horth (i j : Fin 4) : inner ℝ (e i) (e j) = if i = j then 1 else 0 :=
    orthonormal_iff_ite.mp he i j
  rw [isotropicCurvature4Frame_def,
    inner_curvatureTensor_legendrianSphere J₀ hJ hL hiso x b (e 0) (e 2) (e 2) (e 0),
    inner_curvatureTensor_legendrianSphere J₀ hJ hL hiso x b (e 0) (e 3) (e 3) (e 0),
    inner_curvatureTensor_legendrianSphere J₀ hJ hL hiso x b (e 1) (e 2) (e 2) (e 1),
    inner_curvatureTensor_legendrianSphere J₀ hJ hL hiso x b (e 1) (e 3) (e 3) (e 1),
    inner_curvatureTensor_legendrianSphere J₀ hJ hL hiso x b (e 0) (e 1) (e 3) (e 2)]
  simp only [horth, ↓reduceIte, Fin.reduceEq, mul_one, mul_zero, sub_zero, zero_add]
  rw [Finset.mul_sum]
  let S := fun (i j : Fin 4) (l : ι_B) ↦ σ φ x ![e i, e j, b l]
  have halg : (∑ l, (S 2 2 l * S 0 0 l - S 0 2 l * S 2 0 l)) +
      (∑ l, (S 3 3 l * S 0 0 l - S 0 3 l * S 3 0 l)) +
      (∑ l, (S 2 2 l * S 1 1 l - S 1 2 l * S 2 1 l)) +
      (∑ l, (S 3 3 l * S 1 1 l - S 1 3 l * S 3 1 l)) -
      (∑ l, 2 * (S 1 3 l * S 0 2 l - S 0 3 l * S 1 2 l)) =
      ∑ l, ((S 0 0 l + S 1 1 l) * (S 2 2 l + S 3 3 l) -
        (S 0 2 l + S 1 3 l) ^ 2 - (S 0 3 l - S 1 2 l) ^ 2) := by
    simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun l _ ↦ by
      simp only [S, hσ (e 2) (e 0) (b l), hσ (e 3) (e 0) (b l), hσ (e 2) (e 1) (b l),
        hσ (e 3) (e 1) (b l)]; ring
  change (1 + ∑ l, (S 2 2 l * S 0 0 l - S 0 2 l * S 2 0 l)) +
      (1 + ∑ l, (S 3 3 l * S 0 0 l - S 0 3 l * S 3 0 l)) +
      (1 + ∑ l, (S 2 2 l * S 1 1 l - S 1 2 l * S 2 1 l)) +
      (1 + ∑ l, (S 3 3 l * S 1 1 l - S 1 3 l * S 3 1 l)) -
      (∑ l, 2 * (S 1 3 l * S 0 2 l - S 0 3 l * S 1 2 l)) = _
  linarith [halg]

end OnLegendrianManifold

end PhaseRotatedFieldsAndCurvature

section StandardTotallyGeodesicWitness

attribute [local instance] TauCeti.finrank_euclideanSpace_fin_succ_fact

/-- The standard real linear isometric embedding `ℝⁿ⁺¹ ↪ ℝ²ⁿ⁺²` into the even coordinates
`(x₀, …, xₙ) ↦ (x₀, 0, x₁, 0, …, xₙ, 0)`. -/
def stdRealSubspaceInclusion (n : ℕ) :
    EuclideanSpace ℝ (Fin (n + 1)) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (2 * n + 2)) where
  toLinearMap :=
    { toFun v := WithLp.toLp 2 fun i : Fin (2 * n + 2) ↦
        if _ : i.1 % 2 = 0 then v ⟨i.1 / 2, by omega⟩ else 0
      map_add' u v := by ext i; simp only [PiLp.add_apply]; split_ifs <;> ring
      map_smul' c v := by
        ext i; simp only [PiLp.smul_apply, RingHom.id_apply, smul_eq_mul]; split_ifs <;> ring }
  norm_map' v := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]; congr 1
    let emb : Fin (n + 1) ↪ Fin (2 * n + 2) :=
      ⟨fun k ↦ ⟨2 * k.1, by omega⟩, fun k₁ k₂ h ↦ Fin.ext (by simpa using congrArg Fin.val h)⟩
    have hsum : (∑ i ∈ Finset.univ.map emb,
        ‖(if _ : i.1 % 2 = 0 then v ⟨i.1 / 2, by omega⟩ else 0)‖ ^ 2) =
        ∑ i : Fin (2 * n + 2), ‖(if _ : i.1 % 2 = 0 then v ⟨i.1 / 2, by omega⟩ else 0)‖ ^ 2 :=
      Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ by
        have hodd : i.1 % 2 ≠ 0 := fun hev ↦ hi (Finset.mem_map.mpr
          ⟨⟨i.1 / 2, by omega⟩, Finset.mem_univ _, Fin.ext (by change 2 * (i.1 / 2) = i.1; omega)⟩)
        simp [hodd]
    change ∑ i : Fin (2 * n + 2),
        ‖(if _ : i.1 % 2 = 0 then v ⟨i.1 / 2, by omega⟩ else 0)‖ ^ 2 = _
    rw [← hsum, Finset.sum_map]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hemb : (emb k).1 = 2 * k.1 := rfl
    have hev : (emb k).1 % 2 = 0 := by rw [hemb]; omega
    have hval : (if _ : (emb k).1 % 2 = 0 then v ⟨(emb k).1 / 2, by omega⟩ else 0) = v k := by
      rw [dite_eq_left hev]
      exact congrArg v (Fin.ext (show (emb k).1 / 2 = k.1 by rw [hemb]; omega))
    rw [hval]

@[simp] theorem stdRealSubspaceInclusion_apply (n : ℕ) (v : EuclideanSpace ℝ (Fin (n + 1)))
    (i : Fin (2 * n + 2)) :
    stdRealSubspaceInclusion n v i =
      if _ : i.1 % 2 = 0 then v ⟨i.1 / 2, by omega⟩ else 0 := by
  rw [stdRealSubspaceInclusion]; rfl

theorem inner_standardComplexStructure_stdRealSubspaceInclusion (n : ℕ)
    (u v : EuclideanSpace ℝ (Fin (n + 1))) :
    inner ℝ (standardComplexStructure n (stdRealSubspaceInclusion n u))
      (stdRealSubspaceInclusion n v) = 0 := by
  rw [PiLp.inner_apply]; refine Finset.sum_eq_zero fun i _ ↦ ?_
  simp only [standardComplexStructure_apply, stdRealSubspaceInclusion_apply]
  split_ifs with h1 h2 <;> simp_all; omega

/-- The canonical totally geodesic Legendrian sphere embedding `Sⁿ ↪ S²ⁿ⁺¹`. -/
def stdLegendrianSphereInclusion (n : ℕ) :
    Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 →
      Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 * n + 2))) 1 :=
  fun x ↦ ⟨stdRealSubspaceInclusion n (x : EuclideanSpace ℝ (Fin (n + 1))), by
    rw [mem_sphere_zero_iff_norm, (stdRealSubspaceInclusion n).norm_map, norm_eq_of_mem_sphere]⟩

@[simp] theorem coe_stdLegendrianSphereInclusion (n : ℕ)
    (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    (stdLegendrianSphereInclusion n x : EuclideanSpace ℝ (Fin (2 * n + 2))) =
      stdRealSubspaceInclusion n (x : EuclideanSpace ℝ (Fin (n + 1))) := by
  rw [stdLegendrianSphereInclusion]

/-- Non-vacuity witness: the domain `Sⁿ` of `stdLegendrianSphereInclusion n` is nontrivial. -/
theorem nontrivial_stdSphere (n : ℕ) :
    Nontrivial (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) := by
  let e₀ : EuclideanSpace ℝ (Fin (n + 1)) := EuclideanSpace.single 0 1
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  refine ⟨⟨⟨e₀, mem_sphere_zero_iff_norm.mpr he₀⟩, ⟨-e₀, by simp [he₀]⟩, fun h ↦ ?_⟩⟩
  have h1 : e₀ 0 = (-e₀) 0 :=
    congrArg (fun p : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 ↦ p.1 0) h
  simp [e₀] at h1; norm_num at h1

theorem contMDiff_stdLegendrianSphereInclusion (n : ℕ) :
    ContMDiff (𝓡 n) (𝓡 (2 * n + 1)) ∞ (stdLegendrianSphereInclusion n) :=
  ContMDiff.codRestrict_sphere
    ((stdRealSubspaceInclusion n).toContinuousLinearMap.contDiff.contMDiff.comp
      contMDiff_coe_sphere) _

private theorem mvfderiv_coe_stdLegendrianSphereInclusion (n : ℕ)
    (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)
    (u : TangentSpace (𝓡 n) x) :
    mvfderiv (𝓡 (2 * n + 1)) ((↑) : Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 * n + 2))) 1 → _)
        (stdLegendrianSphereInclusion n x)
        (mfderiv (𝓡 n) (𝓡 (2 * n + 1)) (stdLegendrianSphereInclusion n) x u) =
      stdRealSubspaceInclusion n
        (mvfderiv (𝓡 n) ((↑) : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → _) x u) := by
  rw [← mvfderiv_comp_apply x ((contMDiff_coe_sphere (m := 1) _).mdifferentiableAt one_ne_zero)
    ((contMDiff_stdLegendrianSphereInclusion n x).mdifferentiableAt (by simp)) u]
  exact (stdRealSubspaceInclusion n).toContinuousLinearMap.mvfderiv_comp_apply
    ((contMDiff_coe_sphere (m := 1) x).mdifferentiableAt one_ne_zero) u

/-- `stdLegendrianSphereInclusion n : Sⁿ ↪ S²ⁿ⁺¹` is a smooth isometric immersion. -/
theorem isIsometricImmersion_stdLegendrianSphereInclusion (n : ℕ) :
    IsIsometricImmersion (𝓡 n) (𝓡 (2 * n + 1)) ∞ (stdLegendrianSphereInclusion n) := by
  rw [isIsometricImmersion_iff_contMDiff_inner_mfderiv (by simp)]
  refine ⟨contMDiff_stdLegendrianSphereInclusion n, fun x u v ↦ ?_⟩
  rw [inner_tangentSpace_sphere (n := 2 * n + 1), mvfderiv_coe_stdLegendrianSphereInclusion,
    mvfderiv_coe_stdLegendrianSphereInclusion, (stdRealSubspaceInclusion n).inner_map_map,
    ← inner_tangentSpace_sphere (n := n)]

/-- `stdLegendrianSphereInclusion n : Sⁿ ↪ S²ⁿ⁺¹` is a Legendrian embedding for the standard
Sasakian contact structure on `S²ⁿ⁺¹`. -/
theorem isLegendrianEmbedding_stdLegendrianSphereInclusion (n : ℕ) :
    TauCeti.IsLegendrianEmbedding (𝓡 n)
      ((complexStructureSymplecticForm (standardComplexStructure n)
        (standardComplexStructure_sq n)).sphereContactForm (2 * n + 1)).kerDistribution
      (stdLegendrianSphereInclusion n) := by
  refine ⟨(isLegendrianImmersion_sphereContactForm_iff (standardComplexStructure n)
      (standardComplexStructure_sq n) (stdLegendrianSphereInclusion n)).mpr
    ⟨(isIsometricImmersion_stdLegendrianSphereInclusion n).isImmersion,
      finrank_euclideanSpace_fin, fun x u ↦ ?_⟩, ?_⟩
  · rw [coe_stdLegendrianSphereInclusion, mvfderiv_coe_stdLegendrianSphereInclusion]
    exact inner_standardComplexStructure_stdRealSubspaceInclusion n _ _
  · exact (Isometry.isEmbedding fun x y ↦ (stdRealSubspaceInclusion n).isometry x.1 y.1)

/-- `stdLegendrianSphereInclusion n` is **totally geodesic**: `II = 0`. -/
theorem manifoldSecondFundamentalForm_stdLegendrianSphereInclusion_eq_zero (n : ℕ)
    (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)
    (u v : TangentSpace (𝓡 n) x) :
    manifoldSecondFundamentalForm (𝓡 n) (𝓡 (2 * n + 1)) (stdLegendrianSphereInclusion n) x u v =
      0 := by
  let V := FiberBundle.extend (EuclideanSpace ℝ (Fin n)) v
  have hV : MDifferentiableAt (𝓡 n) (𝓡 n).tangent (T% V) x :=
    FiberBundle.mdifferentiableAt_extend (𝓡 n) (EuclideanSpace ℝ (Fin n)) v
  have hVx : V x = v := FiberBundle.extend_apply_self (EuclideanSpace ℝ (Fin n)) v
  have hsec := mvfderiv_mvfderiv_coe_sphere_comp_eq
    (isIsometricImmersion_stdLegendrianSphereInclusion n) hV u
  rw [hVx] at hsec
  have hcomp : (fun y ↦ mvfderiv (𝓡 n) (((↑) : Metric.sphere (0 : EuclideanSpace ℝ
      (Fin (2 * n + 2))) 1 → EuclideanSpace ℝ (Fin (2 * n + 2))) ∘
      stdLegendrianSphereInclusion n) y (V y)) =
      fun y ↦ stdRealSubspaceInclusion n (mvfderiv (𝓡 n) ((↑) : Metric.sphere (0 :
        EuclideanSpace ℝ (Fin (n + 1))) 1 → EuclideanSpace ℝ (Fin (n + 1))) y (V y)) :=
    funext fun y ↦ by
      rw [mvfderiv_coe_sphere_comp_apply
        ((contMDiff_stdLegendrianSphereInclusion n y).mdifferentiableAt (by simp)),
        mvfderiv_coe_stdLegendrianSphereInclusion]
  have : IsManifold (𝓡 n) (minSmoothness ℝ 2)
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) := by
    rw [minSmoothness_of_isRCLikeNormedField]; infer_instance
  have hL_deriv : mvfderiv (𝓡 n) (fun y ↦ mvfderiv (𝓡 n) (((↑) : Metric.sphere (0 :
      EuclideanSpace ℝ (Fin (2 * n + 2))) 1 → EuclideanSpace ℝ (Fin (2 * n + 2))) ∘
      stdLegendrianSphereInclusion n) y (V y)) x u =
      stdRealSubspaceInclusion n (mvfderiv (𝓡 n) (fun y ↦ mvfderiv (𝓡 n) ((↑) : Metric.sphere (0 :
        EuclideanSpace ℝ (Fin (n + 1))) 1 → EuclideanSpace ℝ (Fin (n + 1))) y (V y)) x u) := by
    rw [hcomp]
    exact (stdRealSubspaceInclusion n).toContinuousLinearMap.mvfderiv_comp_apply
      (TauCeti.mdifferentiableAt_mvfderiv_apply
        ((contMDiff_coe_sphere (m := 2)).contMDiffAt) (by simp) hV) u
  set B := manifoldSecondFundamentalForm (𝓡 n) (𝓡 (2 * n + 1))
    (stdLegendrianSphereInclusion n) x u v
  have hB_in_range : mvfderiv (𝓡 (2 * n + 1)) ((↑) : Metric.sphere (0 : EuclideanSpace ℝ
      (Fin (2 * n + 2))) 1 → EuclideanSpace ℝ (Fin (2 * n + 2)))
      (stdLegendrianSphereInclusion n x) B ∈
      LinearMap.range (stdRealSubspaceInclusion n).toLinearMap := by
    refine ⟨mvfderiv (𝓡 n) (fun y ↦ mvfderiv (𝓡 n) ((↑) : Metric.sphere (0 : EuclideanSpace ℝ
        (Fin (n + 1))) 1 → EuclideanSpace ℝ (Fin (n + 1))) y (V y)) x u -
      mvfderiv (𝓡 n) ((↑) : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 →
        EuclideanSpace ℝ (Fin (n + 1))) x (leviCivitaConnection (𝓡 n) _ V x u) +
      inner ℝ u v • (x : EuclideanSpace ℝ (Fin (n + 1))), ?_⟩
    simp only [LinearIsometry.coe_toLinearMap, map_add, map_sub, map_smul, ← hL_deriv,
      ← mvfderiv_coe_stdLegendrianSphereInclusion, ← coe_stdLegendrianSphereInclusion, hsec]; abel
  obtain ⟨a, ha⟩ := hB_in_range
  have ha_decomp : a = mvfderiv (𝓡 n) ((↑) : Metric.sphere (0 : EuclideanSpace ℝ
      (Fin (n + 1))) 1 → EuclideanSpace ℝ (Fin (n + 1))) x
        (mgradient (𝓡 n) (fun q : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 ↦
          inner ℝ a (q : EuclideanSpace ℝ (Fin (n + 1)))) x) +
      inner ℝ a (x : EuclideanSpace ℝ (Fin (n + 1))) • (x : EuclideanSpace ℝ (Fin (n + 1))) := by
    rw [TauCeti.mvfderiv_coe_mgradient_inner_coe_sphere, sub_add_cancel]
  have hzero : inner ℝ (mvfderiv (𝓡 (2 * n + 1)) ((↑) : Metric.sphere (0 : EuclideanSpace ℝ
      (Fin (2 * n + 2))) 1 → EuclideanSpace ℝ (Fin (2 * n + 2)))
        (stdLegendrianSphereInclusion n x) B)
      (mvfderiv (𝓡 (2 * n + 1)) ((↑) : Metric.sphere (0 : EuclideanSpace ℝ
        (Fin (2 * n + 2))) 1 → EuclideanSpace ℝ (Fin (2 * n + 2)))
        (stdLegendrianSphereInclusion n x) B) = 0 := by
    conv_rhs => rw [← zero_add (0 : ℝ)]
    conv_lhs => arg 2; rw [← ha, ha_decomp]
    simp only [LinearIsometry.coe_toLinearMap, map_add, map_smul,
      ← mvfderiv_coe_stdLegendrianSphereInclusion, ← coe_stdLegendrianSphereInclusion,
      inner_add_left, real_inner_smul_left]
    have h1 (w : TangentSpace (𝓡 n) x) : inner ℝ (mvfderiv (𝓡 (2 * n + 1)) ((↑) : Metric.sphere
        (0 : EuclideanSpace ℝ (Fin (2 * n + 2))) 1 → EuclideanSpace ℝ (Fin (2 * n + 2)))
          (stdLegendrianSphereInclusion n x)
          (mfderiv (𝓡 n) (𝓡 (2 * n + 1)) (stdLegendrianSphereInclusion n) x w))
        (mvfderiv (𝓡 (2 * n + 1)) ((↑) : Metric.sphere (0 : EuclideanSpace ℝ
          (Fin (2 * n + 2))) 1 → EuclideanSpace ℝ (Fin (2 * n + 2)))
          (stdLegendrianSphereInclusion n x) B) = 0 := by
      rw [← inner_tangentSpace_sphere (n := 2 * n + 1)]
      exact Submodule.inner_right_of_mem_orthogonal (LinearMap.mem_range_self _ w)
        (manifoldSecondFundamentalForm_mem_orthogonal (I_M := 𝓡 n) (I_N := 𝓡 (2 * n + 1))
          (stdLegendrianSphereInclusion n) x u v)
    have h2 : inner ℝ (stdLegendrianSphereInclusion n x : EuclideanSpace ℝ (Fin (2 * n + 2)))
        (mvfderiv (𝓡 (2 * n + 1)) ((↑) : Metric.sphere (0 : EuclideanSpace ℝ
          (Fin (2 * n + 2))) 1 → EuclideanSpace ℝ (Fin (2 * n + 2)))
          (stdLegendrianSphereInclusion n x) B) = 0 :=
      inner_coe_mvfderiv_subtypeVal_sphere (n := 2 * n + 1) _ B
    rw [h1, h2, mul_zero]
  exact injective_mvfderiv_subtypeVal_sphere (n := 2 * n + 1) (stdLegendrianSphereInclusion n x)
    (by rw [map_zero]; exact inner_self_eq_zero.mp hzero)

/-- `stdLegendrianSphereInclusion n` is minimal (`H = 0`), has `|B|² = 0`, `σ = 0`, and `μ = 0`. -/
theorem immersionMeanCurvature_stdLegendrianSphereInclusion_eq_zero (n : ℕ)
    (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    immersionMeanCurvature (𝓡 n) (𝓡 (2 * n + 1)) (stdLegendrianSphereInclusion n) x = 0 := by
  have hφ2 : ContMDiffAt (𝓡 n) (𝓡 (2 * n + 1)) 2 (stdLegendrianSphereInclusion n) x :=
    ((contMDiff_stdLegendrianSphereInclusion n).of_le (by simp)).contMDiffAt
  rw [immersionMeanCurvature_eq_sum_secondFundamentalForm (𝓡 n) (𝓡 (2 * n + 1)) hφ2
    (stdOrthonormalBasis ℝ (TangentSpace (𝓡 n) x))]
  exact Finset.sum_eq_zero fun i _ ↦
    manifoldSecondFundamentalForm_stdLegendrianSphereInclusion_eq_zero n x _ _

theorem secondFundamentalFormNormSq_stdLegendrianSphereInclusion_eq_zero (n : ℕ)
    (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    secondFundamentalFormNormSq (𝓡 n) (𝓡 (2 * n + 1)) (stdLegendrianSphereInclusion n) x = 0 := by
  rw [secondFundamentalFormNormSq_def]
  exact Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ by
    rw [manifoldSecondFundamentalForm_stdLegendrianSphereInclusion_eq_zero, norm_zero, zero_pow
      (by norm_num)]

theorem legendrianCubicForm_stdLegendrianSphereInclusion_eq_zero (n : ℕ)
    (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    legendrianCubicForm (n := n) (standardComplexStructure n) (𝓡 n)
      (stdLegendrianSphereInclusion n) x = 0 := by
  have hφ2 : ContMDiffAt (𝓡 n) (𝓡 (2 * n + 1)) 2 (stdLegendrianSphereInclusion n) x :=
    ((contMDiff_stdLegendrianSphereInclusion n).of_le (by simp)).contMDiffAt
  ext v
  rw [legendrianCubicForm_apply _ hφ2,
    manifoldSecondFundamentalForm_stdLegendrianSphereInclusion_eq_zero, map_zero,
    inner_zero_left, zero_apply]

theorem legendrianMeanCurvatureForm_stdLegendrianSphereInclusion_eq_zero (n : ℕ) :
    (legendrianMeanCurvatureForm (n := n) (standardComplexStructure n)
      (standardComplexStructure_sq n) (𝓡 n) (stdLegendrianSphereInclusion n)).1 = 0 := by
  funext x; ext v
  rw [show v = ![v 0] from funext fun i ↦ by fin_cases i; rfl,
    legendrianMeanCurvatureForm_apply _ _
      (isLegendrianEmbedding_stdLegendrianSphereInclusion n).toIsLegendrianImmersion
      (isIsometricImmersion_stdLegendrianSphereInclusion n),
    immersionMeanCurvature_stdLegendrianSphereInclusion_eq_zero, map_zero, inner_zero_left]; rfl

end StandardTotallyGeodesicWitness

end TauCeti.Manifold
