module

public import PaperLib.NumericalAnalysis.FiniteElement.MeshConditioning.LagrangeBasis
public import PaperLib.NumericalAnalysis.FiniteElement.MeshConditioning.Spectral

import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Johnson Mass–Stiffness Conditioning, Weighted Mass, and Cubic Tensor Bounds

Positive definiteness of the global simplicial Lagrange mass matrix, Johnson's two-sided mass and
inverse stiffness-to-mass and nodal stiffness Rayleigh bounds under quasi-uniformity and Ciarlet
shape-regularity, explicit Euclidean condition-number bounds for reaction–diffusion–stiffness
systems `c₁ • M + c₂ • M_w + c₃ • K`, nodal `L^∞` and cubic finite element tensor bounds, and exact
`P₁` mass-matrix invariants and condition number `4` on `{stdRefTriangle2D}`.

## Main declarations

* `FiniteElement.johnsonMassLowerConst`, `FiniteElement.johnsonUpperConst`,
  `FiniteElement.posDef_meshMassMatrix`, `FiniteElement.posSemidef_meshStiffnessMatrix`,
  `FiniteElement.johnson_mass_bounds`, `FiniteElement.l2CondNumber_meshMassMatrix_le`,
  `FiniteElement.johnson_stiffness_le_mass`, `FiniteElement.johnson_stiffness_le_nodal`.
* `FiniteElement.posSemidef_meshWeightedMassMatrix`, `FiniteElement.weighted_mass_bounds`,
  `FiniteElement.posDef_reactionDiffusionMatrix`,
  `FiniteElement.l2CondNumber_reactionDiffusionMatrix_le`, `FiniteElement.refBasisSupSum`,
  `FiniteElement.abs_lagrangeExpansion_le`, `FiniteElement.cubicMassConst`,
  `FiniteElement.abs_dotProduct_mulVec_meshWeightedMassMatrix_lagrangeExpansion_le`.
* `FiniteElement.isConformingTriangulation2D_singleton`,
  `FiniteElement.setIntegral_refLagrangeBasis_one_mul`,
  `FiniteElement.meshMassMatrix_singleton_stdRefTriangle2D_one_apply`,
  `FiniteElement.l2CondNumber_meshMassMatrix_singleton_stdRefTriangle2D_one`.
-/

public section

namespace FiniteElement

open MeasureTheory Set
open PaperLib.FiniteElement
open scoped InnerProductSpace Matrix

/-! ### 4. Johnson's Mass–Stiffness Conditioning, Weighted Mass, and Cubic Tensor Bounds -/

section JohnsonConditioning

private lemma integrable_sum_finset {ι : Type*} (s : Finset ι) {μ : Measure TaylorHood.Vec2}
    {f : ι → TaylorHood.Vec2 → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := by
  classical induction s using Finset.induction with
  | empty => simp
  | insert a t hat ih =>
    simp_rw [Finset.sum_insert hat]
    exact (hf a (Finset.mem_insert_self a t)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_sum_finset {ι : Type*} (s : Finset ι) {μ : Measure TaylorHood.Vec2}
    {f : ι → TaylorHood.Vec2 → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ x, (∑ i ∈ s, f i x) ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical induction s using Finset.induction with
  | empty => simp
  | insert a t hat ih =>
    simp_rw [Finset.sum_insert hat]
    rw [integral_add (hf a (Finset.mem_insert_self a t))
      (integrable_sum_finset t fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma dotProduct_mulVec_eq_integral {I : Type*} [Fintype I] {M : Matrix I I ℝ}
    {μ : Measure TaylorHood.Vec2} {B : I → I → TaylorHood.Vec2 → ℝ}
    (hM : ∀ i j, M i j = ∫ x, B i j x ∂μ) (hB : ∀ i j, Integrable (B i j) μ) (c : I → ℝ) :
    dotProduct c (M *ᵥ c) = ∫ x, (∑ i, ∑ j, c i * (c j * B i j x)) ∂μ := by
  let g : I → I → TaylorHood.Vec2 → ℝ := fun i j x ↦ c i * (c j * B i j x)
  have hg : ∀ i j, Integrable (g i j) μ := fun i j ↦ ((hB i j).const_mul (c j)).const_mul (c i)
  calc dotProduct c (M *ᵥ c)
      = ∑ i, ∑ j, ∫ x, g i j x ∂μ := by
        simp only [dotProduct, Matrix.mulVec, hM, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
          dsimp only [g]; rw [integral_const_mul, integral_const_mul]; ring
    _ = ∑ i, ∫ x, (∑ j, g i j x) ∂μ :=
        Finset.sum_congr rfl fun i _ ↦ (integral_sum_finset Finset.univ fun j _ ↦ hg i j).symm
    _ = ∫ x, (∑ i, ∑ j, g i j x) ∂μ :=
        (integral_sum_finset Finset.univ fun i _ ↦
          integrable_sum_finset Finset.univ fun j _ ↦ hg i j).symm


private lemma setIntegral_image_affineEquiv (A : TaylorHood.Vec2 ≃ᵃ[ℝ] TaylorHood.Vec2)
    {s : Set TaylorHood.Vec2} (hs : MeasurableSet s) (g : TaylorHood.Vec2 → ℝ) :
    ∫ x in A '' s, g x =
      |LinearMap.det (A.linear : TaylorHood.Vec2 →ₗ[ℝ] TaylorHood.Vec2)| * ∫ u in s, g (A u) := by
  let Ac := A.toContinuousAffineEquiv.toContinuousAffineMap
  have hAc : (A : TaylorHood.Vec2 → TaylorHood.Vec2) = Ac := rfl
  rw [hAc, MeasureTheory.integral_image_eq_integral_abs_det_fderiv_smul volume hs
    (fun _ _ ↦ Ac.hasFDerivWithinAt) A.injective.injOn g]
  simp_rw [show Ac.contLinear.det = LinearMap.det (A.linear : TaylorHood.Vec2 →ₗ[ℝ] TaylorHood.Vec2)
    from rfl, smul_eq_mul]
  rw [integral_const_mul]

private noncomputable def refPolyExpansion {r : ℕ}
    (a : MvPolynomial.PrincipalLattice 2 r → ℝ) (u : TaylorHood.Vec2) : ℝ :=
  ∑ α : MvPolynomial.PrincipalLattice 2 r, a α * refLagrangeBasis r α u

private lemma refPolyExpansion_mem_polyFunSubmodule {r : ℕ}
    (a : MvPolynomial.PrincipalLattice 2 r → ℝ) :
    refPolyExpansion a ∈ Module.polyFunSubmodule TaylorHood.Vec2 r := by
  rw [show refPolyExpansion a = ∑ α, a α • refLagrangeBasis r α by ext; simp [refPolyExpansion]]
  exact Submodule.sum_mem _ fun α _ ↦
    Submodule.smul_mem _ _ (refLagrangeBasis_mem_polyFunSubmodule r α)

private noncomputable def refMassMatrix (r : ℕ) :
    Matrix (MvPolynomial.PrincipalLattice 2 r) (MvPolynomial.PrincipalLattice 2 r) ℝ :=
  Matrix.of fun α β ↦
    ∫ u in stdRefTriangle2D.closedInterior, refLagrangeBasis r α u * refLagrangeBasis r β u

private lemma dotProduct_mulVec_refMassMatrix (r : ℕ) (a : MvPolynomial.PrincipalLattice 2 r → ℝ) :
    dotProduct a (refMassMatrix r *ᵥ a) =
      ∫ u in stdRefTriangle2D.closedInterior, (refPolyExpansion a u) ^ 2 := by
  have hint : ∀ α β : MvPolynomial.PrincipalLattice 2 r,
      IntegrableOn (fun u ↦ refLagrangeBasis r α u * refLagrangeBasis r β u)
        stdRefTriangle2D.closedInterior volume := fun α β ↦
    ((TaylorHood.continuous_of_mem_polyFunSubmodule (refLagrangeBasis_mem_polyFunSubmodule r α)).mul
      (TaylorHood.continuous_of_mem_polyFunSubmodule
        (refLagrangeBasis_mem_polyFunSubmodule r β))).continuousOn.integrableOn_compact
      isCompact_stdRefTriangle2D_closedInterior
  rw [dotProduct_mulVec_eq_integral (M := refMassMatrix r) (fun _ _ ↦ rfl) hint a]
  refine integral_congr_ae (Filter.Eventually.of_forall fun u ↦ ?_)
  simp only [refPolyExpansion, sq, Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma posDef_refMassMatrix (r : ℕ) : (refMassMatrix r).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (Matrix.isHermitian_iff_isSymm.mpr (Matrix.IsSymm.ext fun _ _ ↦ by
      simp only [refMassMatrix, Matrix.of_apply, mul_comm]))
    fun a ha ↦ ?_
  simp only [star_trivial, dotProduct_mulVec_refMassMatrix]
  let U := interior stdRefTriangle2D.closedInterior
  have hae : (U : Set TaylorHood.Vec2) =ᵐ[volume] stdRefTriangle2D.closedInterior :=
    ae_eq_set.mpr ⟨by simp [U, Set.sdiff_eq_empty.mpr interior_subset],
      volume_closedInterior_diff_interior stdRefTriangle2D⟩
  rw [← setIntegral_congr_set hae]
  have hp := refPolyExpansion_mem_polyFunSubmodule a
  have hcont : Continuous (fun y ↦ (refPolyExpansion a y) ^ 2) :=
    (TaylorHood.continuous_of_mem_polyFunSubmodule hp).pow 2
  have hint : IntegrableOn (fun u ↦ (refPolyExpansion a u) ^ 2) U volume :=
    (hcont.continuousOn.integrableOn_compact isCompact_stdRefTriangle2D_closedInterior).mono_set
      interior_subset
  refine lt_of_le_of_ne (setIntegral_nonneg isOpen_interior.measurableSet fun _ _ ↦ sq_nonneg _)
    fun hzero ↦ ha ?_
  have hae0 := (integral_eq_zero_iff_of_nonneg_ae
    (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _) hint).mp hzero.symm
  have hU_zero : ∀ u ∈ U, refPolyExpansion a u = 0 := fun u hu ↦ by
    by_contra hne0
    let S := {y : TaylorHood.Vec2 | (refPolyExpansion a y) ^ 2 ≠ 0}
    have hS_open : IsOpen S := isOpen_ne_fun hcont continuous_const
    have hV_pos : 0 < volume (U ∩ S) :=
      (isOpen_interior.inter hS_open).measure_pos volume ⟨u, hu, pow_ne_zero 2 hne0⟩
    have hres : (volume.restrict U) S = 0 := ae_iff.mp hae0
    rw [Measure.restrict_apply hS_open.measurableSet, inter_comm] at hres
    exact hV_pos.ne' hres
  have hU_ne : (interior U).Nonempty := by
    rw [interior_interior]
    exact ⟨TaylorHood.vec2 (1 / 4) (1 / 4),
      (mem_interior_stdRefTriangle2D_closedInterior_iff _).mpr ⟨by norm_num, by norm_num,
        by norm_num⟩⟩
  have hp0 : refPolyExpansion a = 0 := polyFunSubmodule_eq_zero_of_eqOn_zero hU_ne hp hU_zero
  ext β
  have hval := congrFun hp0 (stdRefTriangle2D.principalNode β)
  simp only [refPolyExpansion, Pi.zero_apply, refLagrangeBasis_principalNode, mul_ite, mul_one,
    mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hval
  exact hval

private noncomputable def refMassMinEig (r : ℕ) : ℝ :=
  (posDef_refMassMatrix r).isHermitian.isSymm.minEigenvalue

private noncomputable def refMassMaxEig (r : ℕ) : ℝ :=
  (posDef_refMassMatrix r).isHermitian.isSymm.maxEigenvalue

private lemma refMassMinEig_pos (r : ℕ) : 0 < refMassMinEig r :=
  (posDef_refMassMatrix r).isSymm_minEigenvalue_pos

private lemma refMassMaxEig_pos (r : ℕ) : 0 < refMassMaxEig r :=
  (posDef_refMassMatrix r).maxEigenvalue_pos

private noncomputable def refStiffnessMatrix (r : ℕ) :
    Matrix (MvPolynomial.PrincipalLattice 2 r) (MvPolynomial.PrincipalLattice 2 r) ℝ :=
  Matrix.of fun α β ↦ ∫ u in stdRefTriangle2D.closedInterior,
    ⟪TaylorHood.grad2D (refLagrangeBasis r α) u, TaylorHood.grad2D (refLagrangeBasis r β) u⟫_ℝ

private lemma isSymm_refStiffnessMatrix (r : ℕ) : (refStiffnessMatrix r).IsSymm :=
  Matrix.IsSymm.ext fun _ _ ↦ by simp only [refStiffnessMatrix, Matrix.of_apply, real_inner_comm]

private lemma dotProduct_mulVec_refStiffnessMatrix (r : ℕ)
    (a : MvPolynomial.PrincipalLattice 2 r → ℝ) :
    dotProduct a (refStiffnessMatrix r *ᵥ a) =
      ∫ u in stdRefTriangle2D.closedInterior, ‖TaylorHood.grad2D (refPolyExpansion a) u‖ ^ 2 := by
  have hint : ∀ α β : MvPolynomial.PrincipalLattice 2 r,
      IntegrableOn (fun u ↦ ⟪TaylorHood.grad2D (refLagrangeBasis r α) u,
        TaylorHood.grad2D (refLagrangeBasis r β) u⟫_ℝ) stdRefTriangle2D.closedInterior volume :=
    fun α β ↦ ((continuous_grad2D_of_mem_polyFunSubmodule
      (refLagrangeBasis_mem_polyFunSubmodule r α)).inner
      (continuous_grad2D_of_mem_polyFunSubmodule
        (refLagrangeBasis_mem_polyFunSubmodule r β))).continuousOn.integrableOn_compact
      isCompact_stdRefTriangle2D_closedInterior
  rw [dotProduct_mulVec_eq_integral (M := refStiffnessMatrix r) (fun _ _ ↦ rfl) hint a]
  refine integral_congr_ae (Filter.Eventually.of_forall fun u ↦ ?_)
  change _ = ‖TaylorHood.grad2D (fun y ↦ ∑ α, a α * refLagrangeBasis r α y) u‖ ^ 2
  rw [grad2D_sum_of_mem_polyFunSubmodule a (refLagrangeBasis_mem_polyFunSubmodule r) u,
    ← real_inner_self_eq_norm_sq, sum_inner]
  refine Finset.sum_congr rfl fun _ _ ↦ ?_
  rw [inner_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by
    rw [real_inner_smul_left, real_inner_smul_right]

private noncomputable def refStiffMaxEig (r : ℕ) : ℝ :=
  (isSymm_refStiffnessMatrix r).maxEigenvalue

private lemma refStiffMaxEig_nonneg (r : ℕ) : 0 ≤ refStiffMaxEig r := by
  let a : MvPolynomial.PrincipalLattice 2 r → ℝ := fun _ ↦ 1
  have ha_pos : 0 < dotProduct a a :=
    Finset.sum_pos (fun _ _ ↦ by simp [a]) ⟨default, Finset.mem_univ _⟩
  exact nonneg_of_mul_nonneg_left
    ((setIntegral_nonneg measurableSet_stdRefTriangle2D_closedInterior fun _ _ ↦ sq_nonneg _).trans
      ((dotProduct_mulVec_refStiffnessMatrix r a).symm.trans_le
        ((isSymm_refStiffnessMatrix r).dotProduct_mulVec_le_maxEigenvalue_mul a))) ha_pos

/-- Mesh-regularity lower constant `m̂₁(r) * η₂ * η₁ ^ 2` in Johnson's mass Rayleigh bound. -/
noncomputable def johnsonMassLowerConst (r : ℕ) (η₁ η₂ : ℝ) : ℝ :=
  refMassMinEig r * η₂ * η₁ ^ 2

/-- `johnsonMassLowerConst r η₁ η₂` is strictly positive whenever `0 < η₁` and `0 < η₂`. -/
theorem johnsonMassLowerConst_pos (r : ℕ) {η₁ η₂ : ℝ} (hη₁ : 0 < η₁) (hη₂ : 0 < η₂) :
    0 < johnsonMassLowerConst r η₁ η₂ :=
  mul_pos (mul_pos (refMassMinEig_pos r) hη₂) (sq_pos_of_pos hη₁)

/-- Unified mesh-regularity upper constant in Johnson's mass, inverse stiffness-to-mass, and nodal
stiffness Rayleigh bounds. -/
noncomputable def johnsonUpperConst (r : ℕ) (η₁ η₂ : ℝ) : ℝ :=
  max (8 * refMassMaxEig r / (η₂ * η₁ ^ 2))
    (max (2 * refStiffMaxEig r / (refMassMinEig r * η₂ ^ 2 * η₁ ^ 2))
      (16 * refStiffMaxEig r / (η₂ ^ 3 * η₁ ^ 2)))

/-- `johnsonUpperConst r η₁ η₂` is strictly positive whenever `0 < η₁` and `0 < η₂`. -/
theorem johnsonUpperConst_pos (r : ℕ) {η₁ η₂ : ℝ} (hη₁ : 0 < η₁) (hη₂ : 0 < η₂) :
    0 < johnsonUpperConst r η₁ η₂ :=
  lt_of_lt_of_le (div_pos (mul_pos (by norm_num) (refMassMaxEig_pos r))
    (mul_pos hη₂ (sq_pos_of_pos hη₁))) (le_max_left _ _)

private lemma continuousOn_lagrangeExpansion_sq {D : Set TaylorHood.Vec2}
    {mesh : Finset (Affine.Triangle ℝ TaylorHood.Vec2)}
    (hconf : TaylorHood.IsConformingTriangulation2D D mesh) {r : ℕ} (hr : 0 < r)
    (c : LagrangeNode mesh r → ℝ) :
    ContinuousOn (fun x ↦ (lagrangeExpansion mesh r c x) ^ 2) (meshDomain mesh) := by
  rw [meshDomain_eq_closure hconf]
  exact (lagrangeExpansion_mem_lagrangeFESubmodule hconf hr c).1.pow 2

private lemma elem_mass_pullback {D : Set TaylorHood.Vec2}
    {mesh : Finset (Affine.Triangle ℝ TaylorHood.Vec2)}
    (hconf : TaylorHood.IsConformingTriangulation2D D mesh) {r : ℕ} (hr : 0 < r)
    (c : LagrangeNode mesh r → ℝ) {K : Affine.Triangle ℝ TaylorHood.Vec2} (hK : K ∈ mesh) :
    ∫ x in interior K.closedInterior, (lagrangeExpansion mesh r c x) ^ 2 =
      |LinearMap.det ((triChart K).linear : TaylorHood.Vec2 →ₗ[ℝ] TaylorHood.Vec2)| *
        dotProduct (fun α ↦ c (localNode mesh r hK α))
          (refMassMatrix r *ᵥ fun α ↦ c (localNode mesh r hK α)) := by
  rw [setIntegral_congr_set (ae_eq_set.mpr ⟨by simp [Set.sdiff_eq_empty.mpr interior_subset],
      volume_closedInterior_diff_interior K⟩),
    ← triChart_image_closedInterior K,
    setIntegral_image_affineEquiv (triChart K) measurableSet_stdRefTriangle2D_closedInterior,
    dotProduct_mulVec_refMassMatrix]
  congr 1
  refine setIntegral_congr_fun measurableSet_stdRefTriangle2D_closedInterior fun u hu ↦ ?_
  rw [lagrangeExpansion_eq_sum_refLagrangeBasis hconf hr c hK
      (triChart_image_closedInterior K ▸ ⟨u, hu, rfl⟩),
    AffineEquiv.symm_apply_apply, refPolyExpansion]

private lemma meshMassMatrix_quad_eq_sum {D : Set TaylorHood.Vec2}
    {mesh : Finset (Affine.Triangle ℝ TaylorHood.Vec2)}
    (hconf : TaylorHood.IsConformingTriangulation2D D mesh) {r : ℕ} (hr : 0 < r)
    (c : LagrangeNode mesh r → ℝ) :
    dotProduct c (meshMassMatrix mesh r *ᵥ c) =
      ∑ K ∈ mesh.attach,
        ∫ x in interior K.1.closedInterior, (lagrangeExpansion mesh r c x) ^ 2 := by
  have hint : ∀ K ∈ mesh, IntegrableOn (fun x ↦ (lagrangeExpansion mesh r c x) ^ 2)
      (interior K.closedInterior) volume := fun K hK ↦
    ((continuousOn_lagrangeExpansion_sq hconf hr c).integrableOn_compact
      (isCompact_meshDomain mesh)).mono_set (interior_subset.trans (Set.subset_biUnion_of_mem hK))
  rw [dotProduct_mulVec_meshMassMatrix hconf hr c, setIntegral_meshDomain_eq_sum hconf hint,
    ← Finset.sum_attach mesh]

private lemma elem_stiffness_pullback_le {D : Set TaylorHood.Vec2}
    {mesh : Finset (Affine.Triangle ℝ TaylorHood.Vec2)}
    (hconf : TaylorHood.IsConformingTriangulation2D D mesh) {r : ℕ} (hr : 0 < r)
    (c : LagrangeNode mesh r → ℝ) {K : Affine.Triangle ℝ TaylorHood.Vec2} (hK : K ∈ mesh) :
    ∫ x in interior K.closedInterior, ‖TaylorHood.grad2D (lagrangeExpansion mesh r c) x‖ ^ 2 ≤
      |LinearMap.det ((triChart K).linear : TaylorHood.Vec2 →ₗ[ℝ] TaylorHood.Vec2)| *
        (2 / (2 * simplexInradius K) ^ 2) *
          dotProduct (fun α ↦ c (localNode mesh r hK α))
            (refStiffnessMatrix r *ᵥ fun α ↦ c (localNode mesh r hK α)) := by
  let cK : MvPolynomial.PrincipalLattice 2 r → ℝ := fun α ↦ c (localNode mesh r hK α)
  let qK : TaylorHood.Vec2 → ℝ := fun x ↦ refPolyExpansion cK ((triChart K).symm x)
  have hp := refPolyExpansion_mem_polyFunSubmodule cK
  have hq := polyFunSubmodule_comp_affineEquiv hp (triChart K).symm
  have hgrad_eq : ∀ x ∈ interior K.closedInterior,
      TaylorHood.grad2D (lagrangeExpansion mesh r c) x = TaylorHood.grad2D qK x := fun x hx ↦
    grad2D_eq_of_eventuallyEq (Filter.eventually_of_mem (isOpen_interior.mem_nhds hx) fun y hy ↦ by
      simpa [qK, refPolyExpansion, cK] using
        lagrangeExpansion_eq_sum_refLagrangeBasis hconf hr c hK (interior_subset hy))
  rw [setIntegral_congr_fun isOpen_interior.measurableSet fun x hx ↦ by rw [hgrad_eq x hx],
    setIntegral_congr_set (ae_eq_set.mpr ⟨by simp [Set.sdiff_eq_empty.mpr interior_subset],
      volume_closedInterior_diff_interior K⟩),
    ← triChart_image_closedInterior K,
    setIntegral_image_affineEquiv (triChart K) measurableSet_stdRefTriangle2D_closedInterior,
    dotProduct_mulVec_refStiffnessMatrix, mul_assoc,
    ← integral_const_mul (2 / (2 * simplexInradius K) ^ 2)]
  refine mul_le_mul_of_nonneg_left (setIntegral_mono_on
    ((((continuous_grad2D_of_mem_polyFunSubmodule hq).comp
      (triChart K).continuous_of_finiteDimensional).norm.pow 2).continuousOn.integrableOn_compact
      isCompact_stdRefTriangle2D_closedInterior)
    ((((continuous_grad2D_of_mem_polyFunSubmodule hp).norm.pow 2).continuousOn.integrableOn_compact
      isCompact_stdRefTriangle2D_closedInterior).const_mul _)
    measurableSet_stdRefTriangle2D_closedInterior fun u _ ↦ ?_) (abs_nonneg _)
  let Binv := (triChart K).toContinuousAffineEquiv.symm.toContinuousAffineMap
  have hfd : fderiv ℝ qK (triChart K u) =
      (fderiv ℝ (refPolyExpansion cK) u).comp Binv.contLinear := by
    have hbu : Binv (triChart K u) = u := (triChart K).symm_apply_apply u
    have hdiff_u : DifferentiableAt ℝ (refPolyExpansion cK) (Binv (triChart K u)) :=
      (differentiable_and_continuous_fderiv_of_mem_polyFunSubmodule hp).1 (Binv (triChart K u))
    have hcomp := (hdiff_u.hasFDerivAt.comp
      (triChart K u) (Binv.hasFDerivAt (x := triChart K u))).fderiv
    rw [hbu] at hcomp
    exact hcomp
  have hnorm_le : ‖TaylorHood.grad2D qK (triChart K u)‖ ≤
      (Real.sqrt 2 / (2 * simplexInradius K)) * ‖TaylorHood.grad2D (refPolyExpansion cK) u‖ := by
    rw [norm_grad2D_eq_norm_fderiv_of_mem_polyFunSubmodule hq, hfd,
      norm_grad2D_eq_norm_fderiv_of_mem_polyFunSubmodule hp, mul_comm]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul_of_nonneg_left (opNorm_triChart_symm_le K) (norm_nonneg _))
  calc ‖TaylorHood.grad2D qK (triChart K u)‖ ^ 2
      ≤ ((Real.sqrt 2 / (2 * simplexInradius K)) *
          ‖TaylorHood.grad2D (refPolyExpansion cK) u‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2
    _ = 2 / (2 * simplexInradius K) ^ 2 * ‖TaylorHood.grad2D (refPolyExpansion cK) u‖ ^ 2 := by
        rw [mul_pow, div_pow, Real.sq_sqrt zero_le_two]

private lemma dotProduct_le_sum_local_dotProduct (mesh : Finset (Affine.Triangle ℝ TaylorHood.Vec2))
    (r : ℕ) (c : LagrangeNode mesh r → ℝ) :
    dotProduct c c ≤ ∑ K ∈ mesh.attach,
      dotProduct (fun α ↦ c (localNode mesh r K.2 α)) (fun α ↦ c (localNode mesh r K.2 α)) := by
  have hτ : ∀ τ : LagrangeNode mesh r, c τ ^ 2 ≤ ∑ K ∈ mesh.attach,
      ∑ α : MvPolynomial.PrincipalLattice 2 r,
        if localNode mesh r K.2 α = τ then c τ ^ 2 else 0 := fun τ ↦ by
    obtain ⟨K₀, hK₀, α₀, hα₀⟩ := mem_lagrangeNodeFinset_iff.mp τ.2
    let fK : {T // T ∈ mesh} → ℝ := fun K ↦
      ∑ α : MvPolynomial.PrincipalLattice 2 r, if localNode mesh r K.2 α = τ then c τ ^ 2 else 0
    calc c τ ^ 2
        = if localNode mesh r hK₀ α₀ = τ then c τ ^ 2 else 0 := by
          simp [show localNode mesh r hK₀ α₀ = τ from Subtype.ext hα₀]
      _ ≤ fK ⟨K₀, hK₀⟩ := Finset.single_le_sum
            (f := fun α ↦ if localNode mesh r hK₀ α = τ then c τ ^ 2 else 0)
            (fun _ _ ↦ by split_ifs <;> positivity) (Finset.mem_univ α₀)
      _ ≤ ∑ K ∈ mesh.attach, fK K := Finset.single_le_sum (f := fK)
            (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> positivity)
            (Finset.mem_attach mesh ⟨K₀, hK₀⟩)
  calc dotProduct c c
      = ∑ τ : LagrangeNode mesh r, c τ ^ 2 := by simp [dotProduct, sq]
    _ ≤ ∑ τ, ∑ K ∈ mesh.attach, ∑ α, if localNode mesh r K.2 α = τ then c τ ^ 2 else 0 :=
        Finset.sum_le_sum fun τ _ ↦ hτ τ
    _ = ∑ K ∈ mesh.attach, dotProduct (fun α ↦ c (localNode mesh r K.2 α))
          (fun α ↦ c (localNode mesh r K.2 α)) := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ ↦ by rw [Finset.sum_comm]; simp [dotProduct, sq]

private lemma sum_local_dotProduct_le_valence {D : Set TaylorHood.Vec2}
    {mesh : Finset (Affine.Triangle ℝ TaylorHood.Vec2)}
    (hconf : TaylorHood.IsConformingTriangulation2D D mesh) (hne : mesh.Nonempty)
    {η₁ η₂ : ℝ} (hqu : IsQuasiUniformMesh2D mesh hne η₁)
    (hsr : IsShapeRegularMesh2D mesh η₂) (r : ℕ) (c : LagrangeNode mesh r → ℝ) :
    ∑ K ∈ mesh.attach, dotProduct (fun α ↦ c (localNode mesh r K.2 α))
        (fun α ↦ c (localNode mesh r K.2 α)) ≤ (8 / (η₂ * η₁ ^ 2)) * dotProduct c c := by
  classical
  have hcount : ∀ (K : {T // T ∈ mesh}) (τ : LagrangeNode mesh r),
      (∑ α : MvPolynomial.PrincipalLattice 2 r,
        if localNode mesh r K.2 α = τ then (1 : ℝ) else 0) ≤
      if τ.1 ∈ K.1.closedInterior then 1 else 0 := fun K τ ↦ by
    split_ifs with hmem
    · have hle1 : ((Finset.univ.filter (fun α : MvPolynomial.PrincipalLattice 2 r ↦
          localNode mesh r K.2 α = τ)).card : ℝ) ≤ 1 := by
        exact_mod_cast Finset.card_le_one.mpr fun _ h₁ _ h₂ ↦ localNode_injective mesh r K.2
          (Eq.trans (Finset.mem_filter.mp h₁).2 (Finset.mem_filter.mp h₂).2.symm)
      simpa [Finset.sum_boole] using hle1
    · exact le_of_eq (Finset.sum_eq_zero fun α _ ↦ ite_eq_right_iff.mpr fun heq ↦
        (hmem (heq ▸ K.1.principalNode_mem_closedInterior α)).elim)
  have hK_eq : ∀ K : {T // T ∈ mesh},
      dotProduct (fun α ↦ c (localNode mesh r K.2 α)) (fun α ↦ c (localNode mesh r K.2 α)) =
        ∑ τ : LagrangeNode mesh r,
          (∑ α, if localNode mesh r K.2 α = τ then (1 : ℝ) else 0) * c τ ^ 2 := fun _ ↦ by
    simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]; simp [dotProduct, sq, ite_mul]
  simp_rw [hK_eq]; rw [Finset.sum_comm]
  calc ∑ τ : LagrangeNode mesh r, ∑ K ∈ mesh.attach,
        (∑ α, if localNode mesh r K.2 α = τ then (1 : ℝ) else 0) * c τ ^ 2
      ≤ ∑ τ, ∑ K ∈ mesh.attach, (if τ.1 ∈ K.1.closedInterior then (1 : ℝ) else 0) * c τ ^ 2 :=
        Finset.sum_le_sum fun τ _ ↦ Finset.sum_le_sum fun K _ ↦
          mul_le_mul_of_nonneg_right (hcount K τ) (sq_nonneg _)
    _ = ∑ τ, (nodalValence mesh τ : ℝ) * c τ ^ 2 := Finset.sum_congr rfl fun τ _ ↦ by
        rw [← Finset.sum_mul, Finset.sum_attach mesh fun T ↦
          if τ.1 ∈ T.closedInterior then (1 : ℝ) else 0]
        rw [nodalValence_def]; simp [Finset.sum_boole]
    _ ≤ ∑ τ, (8 / (η₂ * η₁ ^ 2)) * c τ ^ 2 := Finset.sum_le_sum fun τ _ ↦
        mul_le_mul_of_nonneg_right (nodalValence_le hconf hne hqu hsr τ) (sq_nonneg _)
    _ = (8 / (η₂ * η₁ ^ 2)) * dotProduct c c := by rw [← Finset.mul_sum]; simp [dotProduct, sq]

/-- On any conforming triangulation (`0 < r`), `meshMassMatrix mesh r` is symmetric positive
definite. -/
theorem posDef_meshMassMatrix {D : Set TaylorHood.Vec2}
    {mesh : Finset (Affine.Triangle ℝ TaylorHood.Vec2)}
    (hconf : TaylorHood.IsConformingTriangulation2D D mesh) {r : ℕ} (hr : 0 < r) :
    (meshMassMatrix mesh r).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (Matrix.isHermitian_iff_isSymm.mpr (isSymm_meshMassMatrix mesh r)) fun c hc ↦ ?_
  obtain ⟨τ₀, hτ₀⟩ := Function.ne_iff.mp hc
  obtain ⟨K₀, hK₀, α₀, hα₀⟩ := mem_lagrangeNodeFinset_iff.mp τ₀.2
  have hloc : localNode mesh r hK₀ α₀ = τ₀ := Subtype.ext hα₀
  let cK₀ : MvPolynomial.PrincipalLattice 2 r → ℝ := fun α ↦ c (localNode mesh r hK₀ α)
  have hcK₀ : cK₀ ≠ 0 := fun h0 ↦ hτ₀ (by simpa [cK₀, hloc] using congrFun h0 α₀)
  change 0 < star c ⬝ᵥ meshMassMatrix mesh r *ᵥ c
  rw [star_trivial, meshMassMatrix_quad_eq_sum hconf hr c]
  have hpos₀ : 0 < ∫ x in interior K₀.closedInterior, (lagrangeExpansion mesh r c x) ^ 2 := by
    rw [elem_mass_pullback hconf hr c hK₀]
    have href_pos : 0 < cK₀ ⬝ᵥ refMassMatrix r *ᵥ cK₀ := by
      have h := (posDef_refMassMatrix r).dotProduct_mulVec_pos hcK₀
      rwa [star_trivial] at h
    exact mul_pos (by rw [abs_det_triChart_linear]; exact mul_pos zero_lt_two (triArea_pos K₀))
      href_pos
  let F : Affine.Triangle ℝ TaylorHood.Vec2 → ℝ := fun T ↦
    ∫ x in interior T.closedInterior, (lagrangeExpansion mesh r c x) ^ 2
  rw [Finset.sum_attach mesh F]
  exact lt_of_lt_of_le hpos₀ (Finset.single_le_sum (f := F)
    (fun _ _ ↦ setIntegral_nonneg isOpen_interior.measurableSet fun _ _ ↦ sq_nonneg _) hK₀)

/-- On any conforming triangulation (`0 < r`), `meshStiffnessMatrix mesh r` is symmetric positive
semidefinite. -/
theorem posSemidef_meshStiffnessMatrix {D : Set TaylorHood.Vec2}
    {mesh : Finset (Affine.Triangle ℝ TaylorHood.Vec2)}
    (hconf : TaylorHood.IsConformingTriangulation2D D mesh) {r : ℕ} (hr : 0 < r) :
    (meshStiffnessMatrix mesh r).PosSemidef :=
  Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (Matrix.isHermitian_iff_isSymm.mpr (isSymm_meshStiffnessMatrix mesh r)) fun c ↦ by
    simp only [star_trivial, dotProduct_mulVec_meshStiffnessMatrix hconf hr c]
    exact setIntegral_nonneg (measurableSet_meshDomain mesh) fun _ _ ↦ sq_nonneg _

/-- **Johnson's two-sided mass Rayleigh bounds**:
`johnsonMassLowerConst r η₁ η₂ * h ^ 2 * (c ⬝ᵥ c) ≤ c ⬝ᵥ (M *ᵥ c) ≤
johnsonUpperConst r η₁ η₂ * h ^ 2 * (c ⬝ᵥ c)`. -/
theorem johnson_mass_bounds {D : Set TaylorHood.Vec2}
    {mesh : Finset (Affine.Triangle ℝ TaylorHood.Vec2)}
    (hconf : TaylorHood.IsConformingTriangulation2D D mesh) (hne : mesh.Nonempty)
    {η₁ η₂ : ℝ} (hqu : IsQuasiUniformMesh2D mesh hne η₁)
    (hsr : IsShapeRegularMesh2D mesh η₂) {r : ℕ} (hr : 0 < r) (c : LagrangeNode mesh r → ℝ) :
    johnsonMassLowerConst r η₁ η₂ * (simplexMeshDiam mesh) ^ 2 * dotProduct c c ≤
        dotProduct c (meshMassMatrix mesh r *ᵥ c) ∧
      dotProduct c (meshMassMatrix mesh r *ᵥ c) ≤
        johnsonUpperConst r η₁ η₂ * (simplexMeshDiam mesh) ^ 2 * dotProduct c c := by
  let h := simplexMeshDiam mesh
  have hsum : dotProduct c (meshMassMatrix mesh r *ᵥ c) = ∑ K ∈ mesh.attach,
      |LinearMap.det ((triChart K.1).linear : TaylorHood.Vec2 →ₗ[ℝ] TaylorHood.Vec2)| *
        dotProduct (fun α ↦ c (localNode mesh r K.2 α))
          (refMassMatrix r *ᵥ fun α ↦ c (localNode mesh r K.2 α)) := by
    rw [meshMassMatrix_quad_eq_sum hconf hr c]
    exact Finset.sum_congr rfl fun K _ ↦ elem_mass_pullback hconf hr c K.2
  rw [hsum]; constructor
  · calc johnsonMassLowerConst r η₁ η₂ * h ^ 2 * dotProduct c c
        ≤ johnsonMassLowerConst r η₁ η₂ * h ^ 2 * ∑ K ∈ mesh.attach,
            dotProduct (fun α ↦ c (localNode mesh r K.2 α))
              (fun α ↦ c (localNode mesh r K.2 α)) :=
          mul_le_mul_of_nonneg_left (dotProduct_le_sum_local_dotProduct mesh r c)
            (mul_nonneg (johnsonMassLowerConst_pos r hqu.1 hsr.1).le (sq_nonneg _))
      _ = ∑ K ∈ mesh.attach, (johnsonMassLowerConst r η₁ η₂ * h ^ 2) *
            dotProduct (fun α ↦ c (localNode mesh r K.2 α))
              (fun α ↦ c (localNode mesh r K.2 α)) := Finset.mul_sum _ _ _
      _ ≤ _ := Finset.sum_le_sum fun K _ ↦ by
          let cK := fun α ↦ c (localNode mesh r K.2 α)
          calc (johnsonMassLowerConst r η₁ η₂ * h ^ 2) * dotProduct cK cK
              = (η₂ * η₁ ^ 2 * h ^ 2) * (refMassMinEig r * dotProduct cK cK) := by
                simp only [johnsonMassLowerConst]; ring
            _ ≤ |LinearMap.det ((triChart K.1).linear : TaylorHood.Vec2 →ₗ[ℝ] TaylorHood.Vec2)| *
                  dotProduct cK (refMassMatrix r *ᵥ cK) :=
                mul_le_mul (abs_det_triChart_ge hqu hsr K.2)
                  ((posDef_refMassMatrix r).isHermitian.isSymm.minEigenvalue_mul_dotProduct_le cK)
                  (mul_nonneg (refMassMinEig_pos r).le
                    (Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _))
                  (abs_nonneg _)
  · calc _ ≤ ∑ K ∈ mesh.attach, (refMassMaxEig r * h ^ 2) *
            dotProduct (fun α ↦ c (localNode mesh r K.2 α))
              (fun α ↦ c (localNode mesh r K.2 α)) := Finset.sum_le_sum fun K _ ↦ by
          let cK := fun α ↦ c (localNode mesh r K.2 α)
          calc |LinearMap.det ((triChart K.1).linear : TaylorHood.Vec2 →ₗ[ℝ] TaylorHood.Vec2)| *
                dotProduct cK (refMassMatrix r *ᵥ cK)
              ≤ h ^ 2 * (refMassMaxEig r * dotProduct cK cK) :=
                mul_le_mul ((abs_det_le_diam_sq K.1).trans
                    (pow_le_pow_left₀ (diam_closedInterior_pos K.1).le
                      (le_simplexMeshDiam K.2) 2))
                  ((posDef_refMassMatrix r).isHermitian.isSymm
                    |>.dotProduct_mulVec_le_maxEigenvalue_mul
                    cK)
                  (by simpa [star_trivial] using
                    (posDef_refMassMatrix r).posSemidef.dotProduct_mulVec_nonneg cK)
                  (sq_nonneg h)
            _ = (refMassMaxEig r * h ^ 2) * dotProduct cK cK := by ring
      _ = (refMassMaxEig r * h ^ 2) * ∑ K ∈ mesh.attach,
            dotProduct (fun α ↦ c (localNode mesh r K.2 α))
              (fun α ↦ c (localNode mesh r K.2 α)) := (Finset.mul_sum _ _ _).symm
      _ ≤ (refMassMaxEig r * h ^ 2) * ((8 / (η₂ * η₁ ^ 2)) * dotProduct c c) :=
          mul_le_mul_of_nonneg_left (sum_local_dotProduct_le_valence hconf hne hqu hsr r c)
            (mul_nonneg (refMassMaxEig_pos r).le (sq_nonneg h))
      _ = (8 * refMassMaxEig r / (η₂ * η₁ ^ 2)) * h ^ 2 * dotProduct c c := by ring
      _ ≤ johnsonUpperConst r η₁ η₂ * h ^ 2 * dotProduct c c :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg h))
            (Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _)

/-- Mesh-size-independent `L2Operator` condition number bound on `meshMassMatrix`. -/
theorem l2CondNumber_meshMassMatrix_le {D : Set TaylorHood.Vec2}
    {mesh : Finset (Affine.Triangle ℝ TaylorHood.Vec2)}
    (hconf : TaylorHood.IsConformingTriangulation2D D mesh) (hne : mesh.Nonempty)
    {η₁ η₂ : ℝ} (hqu : IsQuasiUniformMesh2D mesh hne η₁)
    (hsr : IsShapeRegularMesh2D mesh η₂) {r : ℕ} (hr : 0 < r) :
    (meshMassMatrix mesh r).l2CondNumber ≤
      johnsonUpperConst r η₁ η₂ / johnsonMassLowerConst r η₁ η₂ := by
  have : Nonempty (LagrangeNode mesh r) := LagrangeNode.nonempty hne r
  have hh := simplexMeshDiam_pos hne
  exact ((posDef_meshMassMatrix hconf hr).l2CondNumber_le_of_rayleigh_bounds
    (mul_pos (johnsonMassLowerConst_pos r hqu.1 hsr.1) (sq_pos_of_pos hh))
    (fun c ↦ (johnson_mass_bounds hconf hne hqu hsr hr c).1)
    (fun c ↦ (johnson_mass_bounds hconf hne hqu hsr hr c).2)).trans_eq
    (mul_div_mul_right _ _ (pow_ne_zero 2 hh.ne'))

private lemma dotProduct_mulVec_meshStiffnessMatrix_eq_sum {D : Set TaylorHood.Vec2}
    {mesh : Finset (Affine.Triangle ℝ TaylorHood.Vec2)}
    (hconf : TaylorHood.IsConformingTriangulation2D D mesh) {r : ℕ} (hr : 0 < r)
    (c : LagrangeNode mesh r → ℝ) :
    dotProduct c (meshStiffnessMatrix mesh r *ᵥ c) = ∑ K ∈ mesh.attach,
      ∫ x in interior K.1.closedInterior,
        ‖TaylorHood.grad2D (lagrangeExpansion mesh r c) x‖ ^ 2 := by
  have hint : ∀ K ∈ mesh, IntegrableOn
      (fun x ↦ ‖TaylorHood.grad2D (lagrangeExpansion mesh r c) x‖ ^ 2)
      (interior K.closedInterior) volume := fun K hK ↦ by
    let cK := fun α ↦ c (localNode mesh r hK α)
    let qK : TaylorHood.Vec2 → ℝ := fun x ↦ refPolyExpansion cK ((triChart K).symm x)
    exact ((((continuous_grad2D_of_mem_polyFunSubmodule
      (polyFunSubmodule_comp_affineEquiv (refPolyExpansion_mem_polyFunSubmodule cK)
        (triChart K).symm)).norm.pow 2).continuousOn.integrableOn_compact
      K.isCompact_closedInterior).mono_set interior_subset).congr_fun (fun x hx ↦ by
        have hge : TaylorHood.grad2D qK x =
            TaylorHood.grad2D (lagrangeExpansion mesh r c) x :=
          grad2D_eq_of_eventuallyEq (Filter.eventually_of_mem (isOpen_interior.mem_nhds hx)
            fun y hy ↦ by
              simpa [qK, refPolyExpansion, cK] using
                (lagrangeExpansion_eq_sum_refLagrangeBasis hconf hr c hK (interior_subset hy)).symm)
        dsimp only [Pi.pow_apply]
        rw [hge])
      isOpen_interior.measurableSet
  rw [dotProduct_mulVec_meshStiffnessMatrix hconf hr c,
    setIntegral_meshDomain_eq_sum hconf hint, ← Finset.sum_attach mesh]

/-- **Johnson's inverse stiffness-to-mass inequality**:
`c ⬝ᵥ (K *ᵥ c) ≤ johnsonUpperConst r η₁ η₂ * h⁻¹ ^ 2 * (c ⬝ᵥ (M *ᵥ c))`. -/
theorem johnson_stiffness_le_mass {D : Set TaylorHood.Vec2}
    {mesh : Finset (Affine.Triangle ℝ TaylorHood.Vec2)}
    (hconf : TaylorHood.IsConformingTriangulation2D D mesh) (hne : mesh.Nonempty)
    {η₁ η₂ : ℝ} (hqu : IsQuasiUniformMesh2D mesh hne η₁)
    (hsr : IsShapeRegularMesh2D mesh η₂) {r : ℕ} (hr : 0 < r) (c : LagrangeNode mesh r → ℝ) :
    dotProduct c (meshStiffnessMatrix mesh r *ᵥ c) ≤
      johnsonUpperConst r η₁ η₂ * (simplexMeshDiam mesh)⁻¹ ^ 2 *
        dotProduct c (meshMassMatrix mesh r *ᵥ c) := by
  let h := simplexMeshDiam mesh
  have hh := simplexMeshDiam_pos hne; have hη₁ := hqu.1; have hη₂ := hsr.1
  have hm₁ := refMassMinEig_pos r
  rw [dotProduct_mulVec_meshStiffnessMatrix_eq_sum hconf hr c,
    meshMassMatrix_quad_eq_sum hconf hr c]
  let C_inv := 2 * refStiffMaxEig r / (refMassMinEig r * η₂ ^ 2 * η₁ ^ 2)
  calc _ ≤ ∑ K ∈ mesh.attach, (C_inv * h⁻¹ ^ 2) *
          ∫ x in interior K.1.closedInterior, (lagrangeExpansion mesh r c x) ^ 2 :=
        Finset.sum_le_sum fun K _ ↦ by
          let cK := fun α ↦ c (localNode mesh r K.2 α)
          have hrho : η₂ * η₁ * h ≤ 2 * simplexInradius K.1 :=
            (show η₂ * η₁ * h ≤ η₂ * Metric.diam K.1.closedInterior by
              rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hqu.2 K.1 K.2) hη₂.le).trans
              (hsr.mul_diam_le K.2)
          have hdiv : 2 / (2 * simplexInradius K.1) ^ 2 ≤ 2 / (η₂ ^ 2 * η₁ ^ 2 * h ^ 2) := by
            rw [show η₂ ^ 2 * η₁ ^ 2 * h ^ 2 = (η₂ * η₁ * h) ^ 2 by ring]
            exact div_le_div_of_nonneg_left zero_le_two (sq_pos_of_pos (by positivity))
              (pow_le_pow_left₀ (by positivity) hrho 2)
          have hrefK : dotProduct cK (refStiffnessMatrix r *ᵥ cK) ≤
              (refStiffMaxEig r / refMassMinEig r) * dotProduct cK (refMassMatrix r *ᵥ cK) := by
            rw [div_eq_mul_inv, mul_assoc]
            exact ((isSymm_refStiffnessMatrix r).dotProduct_mulVec_le_maxEigenvalue_mul cK).trans
              (mul_le_mul_of_nonneg_left ((le_inv_mul_iff₀ hm₁).mpr
                ((posDef_refMassMatrix r).isHermitian.isSymm.minEigenvalue_mul_dotProduct_le cK))
                (refStiffMaxEig_nonneg r))
          have hrefK_nn : 0 ≤ dotProduct cK (refStiffnessMatrix r *ᵥ cK) := by
            rw [dotProduct_mulVec_refStiffnessMatrix]
            exact setIntegral_nonneg measurableSet_stdRefTriangle2D_closedInterior
              fun _ _ ↦ sq_nonneg _
          rw [elem_mass_pullback hconf hr c K.2]
          refine (elem_stiffness_pullback_le hconf hr c K.2).trans ?_
          calc |LinearMap.det ((triChart K.1).linear : TaylorHood.Vec2 →ₗ[ℝ] TaylorHood.Vec2)| *
                (2 / (2 * simplexInradius K.1) ^ 2) *
                  dotProduct cK (refStiffnessMatrix r *ᵥ cK)
              ≤ |LinearMap.det ((triChart K.1).linear : TaylorHood.Vec2 →ₗ[ℝ] TaylorHood.Vec2)| *
                  ((2 / (η₂ ^ 2 * η₁ ^ 2 * h ^ 2)) *
                    ((refStiffMaxEig r / refMassMinEig r) *
                      dotProduct cK (refMassMatrix r *ᵥ cK))) := by
                rw [mul_assoc]
                exact mul_le_mul_of_nonneg_left
                  (mul_le_mul hdiv hrefK hrefK_nn (by positivity)) (abs_nonneg _)
            _ = (C_inv * h⁻¹ ^ 2) *
                  (|LinearMap.det ((triChart K.1).linear : TaylorHood.Vec2 →ₗ[ℝ] TaylorHood.Vec2)| *
                    dotProduct cK (refMassMatrix r *ᵥ cK)) := by
                dsimp only [C_inv]; field_simp [hh.ne', hη₁.ne', hη₂.ne', hm₁.ne']
    _ = (C_inv * h⁻¹ ^ 2) * ∑ K ∈ mesh.attach,
          ∫ x in interior K.1.closedInterior, (lagrangeExpansion mesh r c x) ^ 2 :=
        (Finset.mul_sum _ _ _).symm
    _ ≤ (johnsonUpperConst r η₁ η₂ * h⁻¹ ^ 2) * ∑ K ∈ mesh.attach,
          ∫ x in interior K.1.closedInterior, (lagrangeExpansion mesh r c x) ^ 2 :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) (sq_nonneg _))
          (Finset.sum_nonneg fun _ _ ↦
            setIntegral_nonneg isOpen_interior.measurableSet fun _ _ ↦ sq_nonneg _)

/-- **Johnson's nodal stiffness Rayleigh bound**:
`c ⬝ᵥ (K *ᵥ c) ≤ johnsonUpperConst r η₁ η₂ * (c ⬝ᵥ c)`. -/
theorem johnson_stiffness_le_nodal {D : Set TaylorHood.Vec2}
    {mesh : Finset (Affine.Triangle ℝ TaylorHood.Vec2)}
    (hconf : TaylorHood.IsConformingTriangulation2D D mesh) (hne : mesh.Nonempty)
    {η₁ η₂ : ℝ} (hqu : IsQuasiUniformMesh2D mesh hne η₁)
    (hsr : IsShapeRegularMesh2D mesh η₂) {r : ℕ} (hr : 0 < r) (c : LagrangeNode mesh r → ℝ) :
    dotProduct c (meshStiffnessMatrix mesh r *ᵥ c) ≤
      johnsonUpperConst r η₁ η₂ * dotProduct c c := by
  have hη₁ := hqu.1; have hη₂ := hsr.1
  rw [dotProduct_mulVec_meshStiffnessMatrix_eq_sum hconf hr c]
  calc _ ≤ ∑ K ∈ mesh.attach, (2 * refStiffMaxEig r / η₂ ^ 2) *
          dotProduct (fun α ↦ c (localNode mesh r K.2 α))
            (fun α ↦ c (localNode mesh r K.2 α)) := Finset.sum_le_sum fun K _ ↦ by
        let cK := fun α ↦ c (localNode mesh r K.2 α)
        have hd_pos := diam_closedInterior_pos K.1
        have hgeom :
            |LinearMap.det ((triChart K.1).linear : TaylorHood.Vec2 →ₗ[ℝ] TaylorHood.Vec2)| *
            (2 / (2 * simplexInradius K.1) ^ 2) ≤ 2 / η₂ ^ 2 :=
          calc _ ≤ (Metric.diam K.1.closedInterior) ^ 2 *
                (2 / (η₂ * Metric.diam K.1.closedInterior) ^ 2) :=
                mul_le_mul (abs_det_le_diam_sq K.1)
                  (div_le_div_of_nonneg_left zero_le_two (sq_pos_of_pos (mul_pos hη₂ hd_pos))
                    (pow_le_pow_left₀ (by positivity) (hsr.mul_diam_le K.2) 2))
                  (by positivity) (sq_nonneg _)
            _ = 2 / η₂ ^ 2 := by field_simp [hd_pos.ne', hη₂.ne']
        have hrefK_nn : 0 ≤ dotProduct cK (refStiffnessMatrix r *ᵥ cK) := by
          rw [dotProduct_mulVec_refStiffnessMatrix]
          exact setIntegral_nonneg measurableSet_stdRefTriangle2D_closedInterior
            fun _ _ ↦ sq_nonneg _
        refine (elem_stiffness_pullback_le hconf hr c K.2).trans ?_
        calc _ ≤ (2 / η₂ ^ 2) * (refStiffMaxEig r * dotProduct cK cK) :=
              mul_le_mul hgeom
                ((isSymm_refStiffnessMatrix r).dotProduct_mulVec_le_maxEigenvalue_mul cK)
                hrefK_nn (by positivity)
          _ = (2 * refStiffMaxEig r / η₂ ^ 2) * dotProduct cK cK := by ring
    _ = (2 * refStiffMaxEig r / η₂ ^ 2) * ∑ K ∈ mesh.attach,
          dotProduct (fun α ↦ c (localNode mesh r K.2 α))
            (fun α ↦ c (localNode mesh r K.2 α)) := (Finset.mul_sum _ _ _).symm
    _ ≤ (2 * refStiffMaxEig r / η₂ ^ 2) * ((8 / (η₂ * η₁ ^ 2)) * dotProduct c c) :=
        mul_le_mul_of_nonneg_left (sum_local_dotProduct_le_valence hconf hne hqu hsr r c)
          (div_nonneg (mul_nonneg zero_le_two (refStiffMaxEig_nonneg r)) (sq_nonneg η₂))
    _ = (16 * refStiffMaxEig r / (η₂ ^ 3 * η₁ ^ 2)) * dotProduct c c := by ring
    _ ≤ johnsonUpperConst r η₁ η₂ * dotProduct c c :=
        mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _))
          (Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _)

/-- For a continuous nonnegative weight `w` on `meshDomain mesh` (`0 < r`),
`meshWeightedMassMatrix mesh r w` is symmetric positive semidefinite. -/
theorem posSemidef_meshWeightedMassMatrix {D : Set TaylorHood.Vec2}
    {mesh : Finset (Affine.Triangle ℝ TaylorHood.Vec2)}
    (hconf : TaylorHood.IsConformingTriangulation2D D mesh) {r : ℕ} (hr : 0 < r)
    {w : TaylorHood.Vec2 → ℝ} (hw : ContinuousOn w (meshDomain mesh))
    (hw_nn : ∀ x ∈ meshDomain mesh, 0 ≤ w x) : (meshWeightedMassMatrix mesh r w).PosSemidef :=
  Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (Matrix.isHermitian_iff_isSymm.mpr (isSymm_meshWeightedMassMatrix mesh r w)) fun c ↦ by
    simp only [star_trivial, dotProduct_mulVec_meshWeightedMassMatrix hconf hr hw c]
    exact setIntegral_nonneg (measurableSet_meshDomain mesh) fun x hx ↦
      mul_nonneg (hw_nn x hx) (sq_nonneg _)

/-- **Two-sided weighted mass Rayleigh bounds**: when `0 ≤ u_min` and `u_min ≤ w x ≤ u_max` on
`meshDomain mesh`,
`u_min * johnsonMassLowerConst r η₁ η₂ * h ^ 2 * (c ⬝ᵥ c) ≤ c ⬝ᵥ (M_w *ᵥ c) ≤
u_max * johnsonUpperConst r η₁ η₂ * h ^ 2 * (c ⬝ᵥ c)`. -/
theorem weighted_mass_bounds {D : Set TaylorHood.Vec2}
    {mesh : Finset (Affine.Triangle ℝ TaylorHood.Vec2)}
    (hconf : TaylorHood.IsConformingTriangulation2D D mesh) (hne : mesh.Nonempty)
    {η₁ η₂ : ℝ} (hqu : IsQuasiUniformMesh2D mesh hne η₁)
    (hsr : IsShapeRegularMesh2D mesh η₂) {r : ℕ} (hr : 0 < r)
    {w : TaylorHood.Vec2 → ℝ} (hw : ContinuousOn w (meshDomain mesh))
    {u_min u_max : ℝ} (hu_min : 0 ≤ u_min)
    (hw_bounds : ∀ x ∈ meshDomain mesh, u_min ≤ w x ∧ w x ≤ u_max) (c : LagrangeNode mesh r → ℝ) :
    u_min * johnsonMassLowerConst r η₁ η₂ * (simplexMeshDiam mesh) ^ 2 * dotProduct c c ≤
        dotProduct c (meshWeightedMassMatrix mesh r w *ᵥ c) ∧
      dotProduct c (meshWeightedMassMatrix mesh r w *ᵥ c) ≤
        u_max * johnsonUpperConst r η₁ η₂ * (simplexMeshDiam mesh) ^ 2 * dotProduct c c := by
  obtain ⟨K₀, hK₀⟩ := hne
  have hx₀ : K₀.points 0 ∈ meshDomain mesh :=
    mem_meshDomain_iff.mpr ⟨K₀, hK₀, K₀.point_mem_closedInterior 0⟩
  have hu_max : 0 ≤ u_max := hu_min.trans ((hw_bounds _ hx₀).1.trans (hw_bounds _ hx₀).2)
  have hsq_cont := continuousOn_lagrangeExpansion_sq hconf hr c
  have hint_sq : IntegrableOn (fun x ↦ (lagrangeExpansion mesh r c x) ^ 2)
      (meshDomain mesh) volume := hsq_cont.integrableOn_compact (isCompact_meshDomain mesh)
  have hint_w : IntegrableOn (fun x ↦ w x * (lagrangeExpansion mesh r c x) ^ 2)
      (meshDomain mesh) volume :=
    (hw.mul hsq_cont).integrableOn_compact (isCompact_meshDomain mesh)
  have hM := johnson_mass_bounds hconf ⟨K₀, hK₀⟩ hqu hsr hr c
  rw [dotProduct_mulVec_meshWeightedMassMatrix hconf hr hw c]; constructor
  · calc u_min * johnsonMassLowerConst r η₁ η₂ * (simplexMeshDiam mesh) ^ 2 * dotProduct c c
        = u_min * (johnsonMassLowerConst r η₁ η₂ * (simplexMeshDiam mesh) ^ 2 *
            dotProduct c c) := by ring
      _ ≤ u_min * dotProduct c (meshMassMatrix mesh r *ᵥ c) := mul_le_mul_of_nonneg_left hM.1 hu_min
      _ ≤ _ := by
          rw [dotProduct_mulVec_meshMassMatrix hconf hr c, ← integral_const_mul]
          exact setIntegral_mono_on (hint_sq.const_mul u_min) hint_w (measurableSet_meshDomain mesh)
            fun x hx ↦ mul_le_mul_of_nonneg_right (hw_bounds x hx).1 (sq_nonneg _)
  · calc _ ≤ u_max * dotProduct c (meshMassMatrix mesh r *ᵥ c) := by
          rw [dotProduct_mulVec_meshMassMatrix hconf hr c, ← integral_const_mul]
          exact setIntegral_mono_on hint_w (hint_sq.const_mul u_max) (measurableSet_meshDomain mesh)
            fun x hx ↦ mul_le_mul_of_nonneg_right (hw_bounds x hx).2 (sq_nonneg _)
      _ ≤ u_max * (johnsonUpperConst r η₁ η₂ * (simplexMeshDiam mesh) ^ 2 * dotProduct c c) :=
          mul_le_mul_of_nonneg_left hM.2 hu_max
      _ = u_max * johnsonUpperConst r η₁ η₂ * (simplexMeshDiam mesh) ^ 2 * dotProduct c c := by
          ring

/-- Positive definiteness of `c₁ • M + c₂ • M_w + c₃ • K` for `0 < c₁`, `0 ≤ c₂`, `0 ≤ c₃`, and
nonnegative weight `w`. -/
theorem posDef_reactionDiffusionMatrix {D : Set TaylorHood.Vec2}
    {mesh : Finset (Affine.Triangle ℝ TaylorHood.Vec2)}
    (hconf : TaylorHood.IsConformingTriangulation2D D mesh) {r : ℕ} (hr : 0 < r)
    {w : TaylorHood.Vec2 → ℝ} (hw : ContinuousOn w (meshDomain mesh))
    (hw_nn : ∀ x ∈ meshDomain mesh, 0 ≤ w x) {c₁ c₂ c₃ : ℝ}
    (hc₁ : 0 < c₁) (hc₂ : 0 ≤ c₂) (hc₃ : 0 ≤ c₃) :
    (c₁ • meshMassMatrix mesh r + c₂ • meshWeightedMassMatrix mesh r w +
      c₃ • meshStiffnessMatrix mesh r).PosDef :=
  (((posDef_meshMassMatrix hconf hr).smul hc₁).add_posSemidef
    ((posSemidef_meshWeightedMassMatrix hconf hr hw hw_nn).smul hc₂)).add_posSemidef
    ((posSemidef_meshStiffnessMatrix hconf hr).smul hc₃)

/-- **Reaction–diffusion–stiffness `L2Operator` condition number bound**: explicit `O(1 + c₃ h⁻²)`
upper bound on `(c₁ • M + c₂ • M_w + c₃ • K).l2CondNumber`. -/
theorem l2CondNumber_reactionDiffusionMatrix_le {D : Set TaylorHood.Vec2}
    {mesh : Finset (Affine.Triangle ℝ TaylorHood.Vec2)}
    (hconf : TaylorHood.IsConformingTriangulation2D D mesh) (hne : mesh.Nonempty)
    {η₁ η₂ : ℝ} (hqu : IsQuasiUniformMesh2D mesh hne η₁)
    (hsr : IsShapeRegularMesh2D mesh η₂) {r : ℕ} (hr : 0 < r)
    {w : TaylorHood.Vec2 → ℝ} (hw : ContinuousOn w (meshDomain mesh))
    {u_min u_max : ℝ} (hu_min : 0 ≤ u_min)
    (hw_bounds : ∀ x ∈ meshDomain mesh, u_min ≤ w x ∧ w x ≤ u_max)
    {c₁ c₂ c₃ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 ≤ c₂) (hc₃ : 0 ≤ c₃) :
    (c₁ • meshMassMatrix mesh r + c₂ • meshWeightedMassMatrix mesh r w +
      c₃ • meshStiffnessMatrix mesh r).l2CondNumber ≤
      (johnsonUpperConst r η₁ η₂ / johnsonMassLowerConst r η₁ η₂) *
        ((c₁ + c₂ * u_max) / (c₁ + c₂ * u_min)) +
      (c₃ * johnsonUpperConst r η₁ η₂) /
        ((c₁ + c₂ * u_min) * johnsonMassLowerConst r η₁ η₂ * (simplexMeshDiam mesh) ^ 2) := by
  have : Nonempty (LagrangeNode mesh r) := LagrangeNode.nonempty hne r
  let h := simplexMeshDiam mesh
  have hh := simplexMeshDiam_pos hne
  have hw_nn : ∀ x ∈ meshDomain mesh, 0 ≤ w x := fun x hx ↦ hu_min.trans (hw_bounds x hx).1
  rw [(posDef_reactionDiffusionMatrix hconf hr hw hw_nn hc₁ hc₂ hc₃).l2CondNumber_eq_spectralCond]
  refine ((posDef_meshMassMatrix hconf hr).spectralCond_weighted_add_posSemidef_le
    (posSemidef_meshWeightedMassMatrix hconf hr hw hw_nn) (posSemidef_meshStiffnessMatrix hconf hr)
    hc₁ hc₂ hc₃ (mul_pos (johnsonMassLowerConst_pos r hqu.1 hsr.1) (sq_pos_of_pos hh)) hu_min
    (fun x ↦ (johnson_mass_bounds hconf hne hqu hsr hr x).1)
    (fun x ↦ (johnson_mass_bounds hconf hne hqu hsr hr x).2)
    (fun x ↦ by simpa [mul_assoc] using (weighted_mass_bounds hconf hne hqu hsr hr hw hu_min
      hw_bounds x).1)
    (fun x ↦ by simpa [mul_assoc] using (weighted_mass_bounds hconf hne hqu hsr hr hw hu_min
      hw_bounds x).2)
    (fun x ↦ johnson_stiffness_le_nodal hconf hne hqu hsr hr x)).trans_eq ?_
  rw [mul_div_mul_right _ _ (pow_ne_zero 2 hh.ne'), mul_assoc (c₁ + c₂ * u_min)]

/-- Sum `∑ α, supNormOn stdRefTriangle2D.closedInterior (refLagrangeBasis r α)`. -/
noncomputable def refBasisSupSum (r : ℕ) : ℝ :=
  ∑ α : MvPolynomial.PrincipalLattice 2 r,
    supNormOn stdRefTriangle2D.closedInterior (refLagrangeBasis r α)

theorem refBasisSupSum_def (r : ℕ) :
    refBasisSupSum r = ∑ α : MvPolynomial.PrincipalLattice 2 r,
      supNormOn stdRefTriangle2D.closedInterior (refLagrangeBasis r α) := by rfl

/-- `1 ≤ refBasisSupSum r` for every polynomial degree `r : ℕ`. -/
theorem one_le_refBasisSupSum (r : ℕ) : 1 ≤ refBasisSupSum r := by
  have h0_mem : (0 : TaylorHood.Vec2) ∈ stdRefTriangle2D.closedInterior := by
    rw [← stdRefTriangle2D_points_two_eq_zero]; exact stdRefTriangle2D.point_mem_closedInterior 2
  calc (1 : ℝ) = |∑ α : MvPolynomial.PrincipalLattice 2 r, refLagrangeBasis r α 0| := by
        rw [sum_refLagrangeBasis, abs_one]
    _ ≤ ∑ α, |refLagrangeBasis r α 0| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ refBasisSupSum r := Finset.sum_le_sum fun α _ ↦ abs_apply_le_supNormOn
        (isCompact_stdRefTriangle2D_closedInterior.image
          ((TaylorHood.continuous_of_mem_polyFunSubmodule
            (refLagrangeBasis_mem_polyFunSubmodule r α)).abs)).bddAbove h0_mem

/-- **Nodal `L^∞` bound**: on any conforming triangulation (`0 < r`),
`|lagrangeExpansion mesh r d x| ≤ refBasisSupSum r * √(d ⬝ᵥ d)` for all `x ∈ meshDomain mesh`. -/
theorem abs_lagrangeExpansion_le {D : Set TaylorHood.Vec2}
    {mesh : Finset (Affine.Triangle ℝ TaylorHood.Vec2)}
    (hconf : TaylorHood.IsConformingTriangulation2D D mesh) {r : ℕ} (hr : 0 < r)
    (d : LagrangeNode mesh r → ℝ) {x : TaylorHood.Vec2} (hx : x ∈ meshDomain mesh) :
    |lagrangeExpansion mesh r d x| ≤ refBasisSupSum r * Real.sqrt (dotProduct d d) := by
  obtain ⟨K, hK, hxK⟩ := mem_meshDomain_iff.mp hx
  have hu : (triChart K).symm x ∈ stdRefTriangle2D.closedInterior := by
    obtain ⟨u, hu, rfl⟩ := triChart_image_closedInterior K ▸ hxK; simpa using hu
  have hd_le : ∀ τ : LagrangeNode mesh r, |d τ| ≤ Real.sqrt (dotProduct d d) := fun τ ↦ by
    have hle_sum : d τ ^ 2 ≤ dotProduct d d := by
      simpa [dotProduct, sq] using
        Finset.single_le_sum (f := fun σ ↦ d σ ^ 2) (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ τ)
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt hle_sum
  rw [lagrangeExpansion_eq_sum_refLagrangeBasis hconf hr d hK hxK]
  calc |∑ α, d (localNode mesh r hK α) * refLagrangeBasis r α ((triChart K).symm x)|
      ≤ ∑ α, |d (localNode mesh r hK α) * refLagrangeBasis r α ((triChart K).symm x)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ = ∑ α, |d (localNode mesh r hK α)| * |refLagrangeBasis r α ((triChart K).symm x)| :=
        Finset.sum_congr rfl fun _ _ ↦ abs_mul _ _
    _ ≤ ∑ α : MvPolynomial.PrincipalLattice 2 r, Real.sqrt (dotProduct d d) *
          supNormOn stdRefTriangle2D.closedInterior (refLagrangeBasis r α) :=
        Finset.sum_le_sum fun α _ ↦ mul_le_mul (hd_le (localNode mesh r hK α))
          (abs_apply_le_supNormOn (isCompact_stdRefTriangle2D_closedInterior.image
            ((TaylorHood.continuous_of_mem_polyFunSubmodule
              (refLagrangeBasis_mem_polyFunSubmodule r α)).abs)).bddAbove hu)
          (abs_nonneg _) (Real.sqrt_nonneg _)
    _ = refBasisSupSum r * Real.sqrt (dotProduct d d) := by
        rw [← Finset.mul_sum, mul_comm, ← refBasisSupSum_def]

/-- Mesh-regularity constant `refBasisSupSum r * johnsonUpperConst r η₁ η₂` in the cubic finite
element tensor bound. -/
noncomputable def cubicMassConst (r : ℕ) (η₁ η₂ : ℝ) : ℝ :=
  refBasisSupSum r * johnsonUpperConst r η₁ η₂

theorem cubicMassConst_def :
    cubicMassConst = fun r η₁ η₂ ↦ refBasisSupSum r * johnsonUpperConst r η₁ η₂ := by rfl

@[simp, grind =]
theorem cubicMassConst_apply (r : ℕ) (η₁ η₂ : ℝ) :
    cubicMassConst r η₁ η₂ = refBasisSupSum r * johnsonUpperConst r η₁ η₂ := by rfl

/-- `cubicMassConst r η₁ η₂` is strictly positive whenever `0 < η₁` and `0 < η₂`. -/
theorem cubicMassConst_pos (r : ℕ) {η₁ η₂ : ℝ} (hη₁ : 0 < η₁) (hη₂ : 0 < η₂) :
    0 < cubicMassConst r η₁ η₂ :=
  mul_pos (lt_of_lt_of_le zero_lt_one (one_le_refBasisSupSum r)) (johnsonUpperConst_pos r hη₁ hη₂)

/-- **Cubic finite element nodal tensor bound**: for `w = lagrangeExpansion mesh r d`,
`|c ⬝ᵥ (M_w *ᵥ c)| ≤ cubicMassConst r η₁ η₂ * h ^ 2 * √(d ⬝ᵥ d) * (c ⬝ᵥ c)`. -/
theorem abs_dotProduct_mulVec_meshWeightedMassMatrix_lagrangeExpansion_le
    {D : Set TaylorHood.Vec2} {mesh : Finset (Affine.Triangle ℝ TaylorHood.Vec2)}
    (hconf : TaylorHood.IsConformingTriangulation2D D mesh) (hne : mesh.Nonempty)
    {η₁ η₂ : ℝ} (hqu : IsQuasiUniformMesh2D mesh hne η₁)
    (hsr : IsShapeRegularMesh2D mesh η₂) {r : ℕ} (hr : 0 < r) (d c : LagrangeNode mesh r → ℝ) :
    |dotProduct c (meshWeightedMassMatrix mesh r (lagrangeExpansion mesh r d) *ᵥ c)| ≤
      cubicMassConst r η₁ η₂ * (simplexMeshDiam mesh) ^ 2 *
        Real.sqrt (dotProduct d d) * dotProduct c c := by
  have hw_cont : ContinuousOn (lagrangeExpansion mesh r d) (meshDomain mesh) := by
    rw [meshDomain_eq_closure hconf]; exact (lagrangeExpansion_mem_lagrangeFESubmodule hconf hr d).1
  have hc_cont := continuousOn_lagrangeExpansion_sq hconf hr c
  rw [dotProduct_mulVec_meshWeightedMassMatrix hconf hr hw_cont c]
  calc |∫ x in meshDomain mesh,
          lagrangeExpansion mesh r d x * (lagrangeExpansion mesh r c x) ^ 2|
      ≤ ∫ x in meshDomain mesh,
          |lagrangeExpansion mesh r d x * (lagrangeExpansion mesh r c x) ^ 2| := by
        simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
          (μ := volume.restrict (meshDomain mesh))
          (fun x ↦ lagrangeExpansion mesh r d x * (lagrangeExpansion mesh r c x) ^ 2)
    _ ≤ ∫ x in meshDomain mesh, (refBasisSupSum r * Real.sqrt (dotProduct d d)) *
          (lagrangeExpansion mesh r c x) ^ 2 :=
        setIntegral_mono_on
          (((hw_cont.mul hc_cont).abs).integrableOn_compact (isCompact_meshDomain mesh))
          ((hc_cont.integrableOn_compact (isCompact_meshDomain mesh)).const_mul _)
          (measurableSet_meshDomain mesh) fun x hx ↦ by
            rw [abs_mul, abs_of_nonneg (sq_nonneg (lagrangeExpansion mesh r c x))]
            exact mul_le_mul_of_nonneg_right (abs_lagrangeExpansion_le hconf hr d hx) (sq_nonneg _)
    _ = (refBasisSupSum r * Real.sqrt (dotProduct d d)) *
          dotProduct c (meshMassMatrix mesh r *ᵥ c) := by
        rw [integral_const_mul, dotProduct_mulVec_meshMassMatrix hconf hr c]
    _ ≤ (refBasisSupSum r * Real.sqrt (dotProduct d d)) *
          (johnsonUpperConst r η₁ η₂ * (simplexMeshDiam mesh) ^ 2 * dotProduct c c) :=
        mul_le_mul_of_nonneg_left (johnson_mass_bounds hconf hne hqu hsr hr c).2
          (mul_nonneg (zero_le_one.trans (one_le_refBasisSupSum r)) (Real.sqrt_nonneg _))
    _ = cubicMassConst r η₁ η₂ * (simplexMeshDiam mesh) ^ 2 *
          Real.sqrt (dotProduct d d) * dotProduct c c := by rw [cubicMassConst_apply]; ring

end JohnsonConditioning

/-! ### 5. Exact `P₁` Reference Mass Matrix and Condition Number on `{stdRefTriangle2D}` -/

section P1ReferenceMass

/-- Any single planar affine triangle `{T}` forms a conforming triangulation of `T.closedInterior`.
-/
theorem isConformingTriangulation2D_singleton (T : Affine.Triangle ℝ TaylorHood.Vec2) :
    TaylorHood.IsConformingTriangulation2D T.closedInterior {T} := by
  have hsing : ∀ T₁ ∈ ({T} : Finset _), ∀ T₂ ∈ ({T} : Finset _), T₁ ≠ T₂ → False :=
    fun _ h₁ _ h₂ hne ↦ hne ((Finset.mem_singleton.mp h₁).trans (Finset.mem_singleton.mp h₂).symm)
  exact ⟨by rw [Finset.set_biUnion_singleton, T.isCompact_closedInterior.isClosed.closure_eq],
    fun T₁ h₁ T₂ h₂ hne ↦ (hsing T₁ h₁ T₂ h₂ hne).elim,
    fun T₁ h₁ T₂ h₂ hne ↦ (hsing T₁ h₁ T₂ h₂ hne).elim⟩

private lemma setIntegral_stdRefTriangle2D_quad (c₀ c₁ c₂ c₃ c₄ c₅ : ℝ) :
    ∫ u in stdRefTriangle2D.closedInterior,
      (c₀ + c₁ * u 0 + c₂ * u 1 + c₃ * u 0 ^ 2 + c₄ * u 0 * u 1 + c₅ * u 1 ^ 2) =
      c₀ / 2 + c₁ / 6 + c₂ / 6 + c₃ / 12 + c₄ / 24 + c₅ / 12 := by
  let g : ℝ × ℝ → ℝ := fun p ↦
    c₀ + c₁ * p.1 + c₂ * p.2 + c₃ * p.1 ^ 2 + c₄ * p.1 * p.2 + c₅ * p.2 ^ 2
  have hg_cont : Continuous g := by fun_prop
  let e := (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans (MeasurableEquiv.finTwoArrow (α := ℝ))
  have he_mp : MeasurePreserving e (volume : Measure TaylorHood.Vec2) (volume.prod volume) :=
    (volume_preserving_finTwoArrow ℝ).comp
      (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2))
  let S : Set (ℝ × ℝ) := {p | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 + p.2 ≤ 1}
  have hpre : e ⁻¹' S = stdRefTriangle2D.closedInterior := by
    ext u; simp [e, S, mem_stdRefTriangle2D_closedInterior_iff]
  have hm : MeasurableSet S := (measurableSet_le measurable_const measurable_fst).inter
    ((measurableSet_le measurable_const measurable_snd).inter
      (measurableSet_le (measurable_fst.add measurable_snd) measurable_const))
  have hint : IntegrableOn g S (volume.prod volume) :=
    (hg_cont.continuousOn.integrableOn_compact
      ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod
        (isCompact_Icc (a := (0 : ℝ)) (b := 1)))).mono_set
      fun _ ⟨h0, h1, hsum⟩ ↦ ⟨⟨h0, by linarith⟩, ⟨h1, by linarith⟩⟩
  change ∫ u in stdRefTriangle2D.closedInterior, g (e u) = _
  rw [← hpre, he_mp.setIntegral_preimage_emb e.measurableEmbedding g S, ← integral_indicator hm,
    integral_prod _ ((integrable_indicator_iff hm).mpr hint)]
  let h : ℝ → ℝ := fun x ↦
    (c₀ + c₁ * x + c₃ * x ^ 2) * (1 - x) + (c₂ + c₄ * x) * ((1 - x) ^ 2 / 2) +
      c₅ * ((1 - x) ^ 3 / 3)
  have hslice : (fun x : ℝ ↦ ∫ y : ℝ, S.indicator g (x, y)) = (Icc (0 : ℝ) 1).indicator h := by
    ext x; by_cases hx : x ∈ Icc (0 : ℝ) 1
    · have hind : (fun y : ℝ ↦ S.indicator g (x, y)) =
          (Icc (0 : ℝ) (1 - x)).indicator (fun y ↦ g (x, y)) := by
        ext y; by_cases hy : y ∈ Icc (0 : ℝ) (1 - x)
        · rw [Set.indicator_of_mem hy, Set.indicator_of_mem (show (x, y) ∈ S from
            ⟨hx.1, hy.1, by linarith [hy.2]⟩)]
        · rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem (show (x, y) ∉ S from
            fun ⟨_, hy0, hxy⟩ ↦ hy ⟨hy0, by linarith⟩)]
      rw [Set.indicator_of_mem hx, hind, integral_indicator measurableSet_Icc,
        MeasureTheory.integral_Icc_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le (sub_nonneg.mpr hx.2),
        intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t : ℝ ↦
          (c₀ + c₁ * x + c₃ * x ^ 2) * t + (c₂ + c₄ * x) * (t ^ 2 / 2) + c₅ * (t ^ 3 / 3))
          (fun y _ ↦ ((((hasDerivAt_id y).const_mul _).add
            (((hasDerivAt_pow 2 y).div_const 2).const_mul _)).add
            (((hasDerivAt_pow 3 y).div_const 3).const_mul _)).congr_deriv (by dsimp [g]; ring))
          ((by fun_prop : Continuous fun y : ℝ ↦ g (x, y)).intervalIntegrable 0 (1 - x))]
      dsimp [h]; ring
    · rw [Set.indicator_of_notMem hx, show (fun y : ℝ ↦ S.indicator g (x, y)) = fun _ ↦ (0 : ℝ) by
        ext y; exact Set.indicator_of_notMem (show (x, y) ∉ S from
          fun ⟨hx0, hy0, hxy⟩ ↦ hx ⟨hx0, by linarith⟩) g, integral_zero]
  rw [hslice, integral_indicator measurableSet_Icc, MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (zero_le_one' ℝ)]
  let d₀ := c₀ + c₂ / 2 + c₅ / 3; let d₁ := c₁ - c₀ - c₂ + c₄ / 2 - c₅
  let d₂ := c₃ - c₁ + c₂ / 2 - c₄ + c₅; let d₃ := -c₃ + c₄ / 2 - c₅ / 3
  have hh_eq : ∀ x : ℝ, h x = d₀ + d₁ * x + d₂ * x ^ 2 + d₃ * x ^ 3 := fun x ↦ by
    dsimp [h, d₀, d₁, d₂, d₃]; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t : ℝ ↦
      d₀ * t + d₁ * (t ^ 2 / 2) + d₂ * (t ^ 3 / 3) + d₃ * (t ^ 4 / 4))
    (fun x _ ↦ (((((hasDerivAt_id x).const_mul d₀).add
      (((hasDerivAt_pow 2 x).div_const 2).const_mul d₁)).add
      (((hasDerivAt_pow 3 x).div_const 3).const_mul d₂)).add
      (((hasDerivAt_pow 4 x).div_const 4).const_mul d₃)).congr_deriv (by rw [hh_eq x]; ring))
    ((by fun_prop : Continuous h).intervalIntegrable 0 1)]
  dsimp [d₀, d₁, d₂, d₃]; ring

/-- Exact `L²` inner products of the `P₁` reference basis functions on `stdRefTriangle2D`:
`1 / 12` on the diagonal and `1 / 24` off the diagonal. -/
theorem setIntegral_refLagrangeBasis_one_mul (α β : MvPolynomial.PrincipalLattice 2 1) :
    ∫ u in stdRefTriangle2D.closedInterior, refLagrangeBasis 1 α u * refLagrangeBasis 1 β u =
      if α = β then 1 / 12 else 1 / 24 := by
  have hα : α.1 0 + α.1 1 ≤ 1 := by simpa [Fin.sum_univ_two] using α.2
  have hβ : β.1 0 + β.1 1 ≤ 1 := by simpa [Fin.sum_univ_two] using β.2
  have heq_iff : α = β ↔ α.1 0 = β.1 0 ∧ α.1 1 = β.1 1 :=
    ⟨fun h ↦ ⟨congrFun (congrArg Subtype.val h) 0, congrFun (congrArg Subtype.val h) 1⟩,
      fun ⟨h0, h1⟩ ↦ Subtype.ext (_root_.funext fun j ↦ by fin_cases j <;> assumption)⟩
  simp_rw [refLagrangeBasis_one_eq]; simp only [heq_iff]
  have hq := setIntegral_stdRefTriangle2D_quad
  rcases (by omega : (α.1 0 = 1 ∧ α.1 1 = 0) ∨ (α.1 0 = 0 ∧ α.1 1 = 1) ∨
      (α.1 0 = 0 ∧ α.1 1 = 0)) with ⟨ha0, ha1⟩ | ⟨ha0, ha1⟩ | ⟨ha0, ha1⟩ <;>
    rcases (by omega : (β.1 0 = 1 ∧ β.1 1 = 0) ∨ (β.1 0 = 0 ∧ β.1 1 = 1) ∨
      (β.1 0 = 0 ∧ β.1 1 = 0)) with ⟨hb0, hb1⟩ | ⟨hb0, hb1⟩ | ⟨hb0, hb1⟩ <;>
    rw [ha0, ha1, hb0, hb1] <;> norm_num
  · simpa [sq] using hq 0 0 0 1 0 0
  · simpa using hq 0 0 0 0 1 0
  · rw [show (fun u : TaylorHood.Vec2 ↦ u 0 * (1 - u 0 - u 1)) =
      fun u ↦ 0 + 1 * u 0 + 0 * u 1 + (-1) * u 0 ^ 2 + (-1) * u 0 * u 1 + 0 * u 1 ^ 2 by
      ext; ring, hq]; norm_num
  · rw [show (fun u : TaylorHood.Vec2 ↦ u 1 * u 0) =
      fun u ↦ 0 + 0 * u 0 + 0 * u 1 + 0 * u 0 ^ 2 + 1 * u 0 * u 1 + 0 * u 1 ^ 2 by
      ext; ring, hq]; norm_num
  · simpa [sq] using hq 0 0 0 0 0 1
  · rw [show (fun u : TaylorHood.Vec2 ↦ u 1 * (1 - u 0 - u 1)) =
      fun u ↦ 0 + 0 * u 0 + 1 * u 1 + 0 * u 0 ^ 2 + (-1) * u 0 * u 1 + (-1) * u 1 ^ 2 by
      ext; ring, hq]; norm_num
  · rw [show (fun u : TaylorHood.Vec2 ↦ (1 - u 0 - u 1) * u 0) =
      fun u ↦ 0 + 1 * u 0 + 0 * u 1 + (-1) * u 0 ^ 2 + (-1) * u 0 * u 1 + 0 * u 1 ^ 2 by
      ext; ring, hq]; norm_num
  · rw [show (fun u : TaylorHood.Vec2 ↦ (1 - u 0 - u 1) * u 1) =
      fun u ↦ 0 + 0 * u 0 + 1 * u 1 + 0 * u 0 ^ 2 + (-1) * u 0 * u 1 + (-1) * u 1 ^ 2 by
      ext; ring, hq]; norm_num
  · rw [show (fun u : TaylorHood.Vec2 ↦ (1 - u 0 - u 1) * (1 - u 0 - u 1)) =
      fun u ↦ 1 + (-2) * u 0 + (-2) * u 1 + 1 * u 0 ^ 2 + 2 * u 0 * u 1 + 1 * u 1 ^ 2 by
      ext; ring, hq]; norm_num

/-- Exact entries `1 / 12` (diagonal) and `1 / 24` (off-diagonal) of the global `P₁` mass matrix on
`{stdRefTriangle2D}`. -/
theorem meshMassMatrix_singleton_stdRefTriangle2D_one_apply
    (τ σ : LagrangeNode {stdRefTriangle2D} 1) :
    meshMassMatrix {stdRefTriangle2D} 1 τ σ = if τ = σ then 1 / 12 else 1 / 24 := by
  have hconf := isConformingTriangulation2D_singleton stdRefTriangle2D
  have hmem : stdRefTriangle2D ∈ ({stdRefTriangle2D} : Finset _) := Finset.mem_singleton_self _
  obtain ⟨K₁, hK₁, α, hα⟩ := mem_lagrangeNodeFinset_iff.mp τ.2
  obtain ⟨K₂, hK₂, β, hβ⟩ := mem_lagrangeNodeFinset_iff.mp σ.2
  rw [Finset.mem_singleton] at hK₁ hK₂; subst hK₁; subst hK₂
  have hinj := localNode_injective {stdRefTriangle2D} 1 hmem
  have hbasis : ∀ (γ : MvPolynomial.PrincipalLattice 2 1) {u : TaylorHood.Vec2},
      u ∈ stdRefTriangle2D.closedInterior →
        lagrangeBasis {stdRefTriangle2D} 1 (localNode {stdRefTriangle2D} 1 hmem γ) u =
          refLagrangeBasis 1 γ u := fun γ {u} hu ↦ by
    rw [lagrangeBasis_eq_sum_refLagrangeBasis hconf one_pos _ hmem hu]
    simp [hinj.eq_iff, triChart_stdRefTriangle2D]
  rw [← (show localNode {stdRefTriangle2D} 1 hmem α = τ from Subtype.ext hα),
    ← (show localNode {stdRefTriangle2D} 1 hmem β = σ from Subtype.ext hβ),
    meshMassMatrix_apply, show meshDomain {stdRefTriangle2D} = stdRefTriangle2D.closedInterior by
      rw [meshDomain_def]; simp,
    setIntegral_congr_fun measurableSet_stdRefTriangle2D_closedInterior fun u hu ↦ by
      rw [hbasis α hu, hbasis β hu],
    setIntegral_refLagrangeBasis_one_mul]
  simp [hinj.eq_iff]

/-- Exact `L2Operator` condition number `(meshMassMatrix {stdRefTriangle2D} 1).l2CondNumber = 4`
for the `P₁` reference mass matrix (`λ_max = 1 / 6`, `λ_min = 1 / 24`). -/
theorem l2CondNumber_meshMassMatrix_singleton_stdRefTriangle2D_one :
    (meshMassMatrix {stdRefTriangle2D} 1).l2CondNumber = 4 := by
  have hconf := isConformingTriangulation2D_singleton stdRefTriangle2D
  have hmem : stdRefTriangle2D ∈ ({stdRefTriangle2D} : Finset _) := Finset.mem_singleton_self _
  have : Nonempty (LagrangeNode {stdRefTriangle2D} 1) :=
    LagrangeNode.nonempty ⟨stdRefTriangle2D, hmem⟩ 1
  have hcard : Fintype.card (LagrangeNode {stdRefTriangle2D} 1) = 3 := by
    have hbij : Function.Bijective (localNode {stdRefTriangle2D} 1 hmem) :=
      ⟨localNode_injective {stdRefTriangle2D} 1 hmem, fun τ ↦ by
        obtain ⟨K, hK, α, hα⟩ := mem_lagrangeNodeFinset_iff.mp τ.2
        rw [Finset.mem_singleton] at hK; subst hK; exact ⟨α, Subtype.ext hα⟩⟩
    rw [← Fintype.card_of_bijective hbij, MvPolynomial.card_principalLattice]; decide
  let hM₀ := posDef_meshMassMatrix hconf one_pos
  have hmul : ∀ (c : LagrangeNode {stdRefTriangle2D} 1 → ℝ) τ,
      (meshMassMatrix {stdRefTriangle2D} 1 *ᵥ c) τ = (1 / 24) * c τ + (1 / 24) * ∑ σ, c σ :=
    fun c τ ↦ by
      rw [Matrix.mulVec, dotProduct]
      have hsplit : ∀ σ, meshMassMatrix {stdRefTriangle2D} 1 τ σ * c σ =
          (1 / 24) * (if σ = τ then c σ else 0) + (1 / 24) * c σ := fun σ ↦ by
        rw [meshMassMatrix_singleton_stdRefTriangle2D_one_apply]
        by_cases h : τ = σ
        · subst h; simp; ring
        · simp [h, Ne.symm h]
      simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.mul_sum]; simp
  have hquad : ∀ c : LagrangeNode {stdRefTriangle2D} 1 → ℝ,
      dotProduct c (meshMassMatrix {stdRefTriangle2D} 1 *ᵥ c) =
        (1 / 24) * dotProduct c c + (1 / 24) * (∑ τ, c τ) ^ 2 := fun c ↦ by
    simp only [dotProduct, hmul, mul_add, Finset.sum_add_distrib]
    rw [show ∑ τ, c τ * (1 / 24 * c τ) = 1 / 24 * ∑ τ, c τ * c τ by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring,
      show ∑ τ, c τ * (1 / 24 * ∑ σ, c σ) = 1 / 24 * (∑ τ, c τ) ^ 2 by
        rw [sq, ← Finset.sum_mul]; ring]
  let eFin := (Fintype.equivFin (LagrangeNode {stdRefTriangle2D} 1)).trans (finCongr hcard)
  have hmax_eq : hM₀.isHermitian.isSymm.maxEigenvalue = 1 / 6 := le_antisymm
    (hM₀.isHermitian.isSymm.maxEigenvalue_le_of_forall_le_dotProduct fun c ↦ by
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
        (fun _ : LagrangeNode {stdRefTriangle2D} 1 ↦ (1 : ℝ)) c
      simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul,
        Nat.cast_ofNat, mul_one] at hcs
      have hdot : ∑ τ, c τ ^ 2 = dotProduct c c := by simp [dotProduct, sq]
      rw [hquad c]; linarith)
    (hM₀.isHermitian.isSymm.eigenvalue_mem_Icc_of_mulVec_eq_smul
      (v := fun _ ↦ (1 : ℝ)) (fun h0 ↦ by simpa using congrFun h0 (eFin.symm 0))
      (by ext τ; rw [hmul _ τ, Pi.smul_apply, smul_eq_mul, Finset.sum_const, Finset.card_univ,
            hcard]; norm_num)).2
  let τ₀ := eFin.symm 0; let τ₁ := eFin.symm 1
  let vmin : LagrangeNode {stdRefTriangle2D} 1 → ℝ :=
    fun σ ↦ if σ = τ₀ then 1 else if σ = τ₁ then -1 else 0
  have hvmin_sum : ∑ σ, vmin σ = 0 := by
    rw [← eFin.symm.sum_comp, Fin.sum_univ_three]
    have hne : ∀ a b : Fin 3, a ≠ b → eFin.symm a ≠ eFin.symm b :=
      fun _ _ hab h ↦ hab (eFin.symm.injective h)
    simp [vmin, τ₀, τ₁, hne 1 0 (by decide), hne 2 0 (by decide), hne 2 1 (by decide)]
  have hmin_eq : hM₀.isHermitian.isSymm.minEigenvalue = 1 / 24 := le_antisymm
    (hM₀.isHermitian.isSymm.eigenvalue_mem_Icc_of_mulVec_eq_smul
      (v := vmin) (fun h0 ↦ by simpa [vmin] using congrFun h0 τ₀)
      (by ext τ; rw [hmul vmin τ, hvmin_sum]; simp)).1
    (hM₀.isHermitian.isSymm.le_minEigenvalue_of_forall_dotProduct_le fun c ↦ by
      rw [hquad c]; linarith [sq_nonneg (∑ τ, c τ)])
  rw [hM₀.l2CondNumber_eq_spectralCond, Matrix.PosDef.spectralCond_def, hmax_eq, hmin_eq]; norm_num

end P1ReferenceMass

end FiniteElement

end
