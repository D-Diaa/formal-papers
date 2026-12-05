module

public import PaperLib.NumericalAnalysis.FiniteElement.UniformTriangulation
public import PaperLib.NumericalAnalysis.SimplicialSobolev.HDivSpace
public import TauCeti.Analysis.Sobolev.LipschitzDomain.Basic
public import TauCeti.Analysis.Sobolev.Wkp.Basic

import PaperLib.Analysis.ConvexPolyhedronSobolev.ConvexLipschitzDomain
import PaperLib.Analysis.EllipticBoundarySystems.SobolevEmbeddingTools
import TauCeti.Analysis.PDE.Regularity.Interior
import TauCeti.Analysis.Sobolev.LipschitzDomain.Wkp.Morrey
import TauCeti.RingTheory.MvPolynomial.RestrictTotalDegree

/-!
# Planar Raviart–Thomas Direct Sum, Weak-Poisson Gradient Lifting, and Morrey Continuity

Completes the planar Raviart–Thomas polynomial algebra with its homogeneous radial complement and
divergence surjectivity, constructs the continuous weak-Poisson $H(\mathrm{div}; \Omega)$ right
inverse $\mathcal{L}_\Omega \colon L^2(\Omega) \to [W^{1,2}(\Omega)]^2 \subseteq
H(\mathrm{div}; \Omega)$ on any bounded open planar domain via interior $H^2$-regularity on an
enclosing ball and the Closed Graph Theorem, and establishes the bounded linear Morrey embedding
$W^{2,2}(\Omega) \to C(\overline{\Omega}, \mathbb{R})$ on bounded planar Lipschitz domains.

## Main declarations

* `FiniteElement.SimplicialSobolev.homogeneousRadialRTSpace`,
  `FiniteElement.SimplicialSobolev.homogeneousPolynomialEquivHomogeneousRadialRTSpace`,
  `FiniteElement.SimplicialSobolev.finrank_homogeneousRadialRTSpace`,
  `FiniteElement.SimplicialSobolev.disjoint_physicalBDMSpace_homogeneousRadialRTSpace`,
  `FiniteElement.SimplicialSobolev.physicalBDMSpace_sup_homogeneousRadialRTSpace`,
  `FiniteElement.SimplicialSobolev.divVec2RTSpaceLM_surjective`: homogeneous radial complement
  $\mathbf{x}\,\widetilde{\mathcal{P}}_k$ of dimension $k + 1$, internal direct-sum decomposition
  $\mathrm{RT}_k = [\mathcal{P}_k]^2 \oplus \mathbf{x}\,\widetilde{\mathcal{P}}_k$, and surjectivity
  of polynomial divergence $\mathrm{RT}_k \to \mathcal{P}_k(\mathbb{R}^2)$.
* `FiniteElement.SimplicialSobolev.coordGradW1pL`,
  `FiniteElement.SimplicialSobolev.smulConstW1pL`,
  `FiniteElement.SimplicialSobolev.gradWkpTwoHDiv2DL`: continuous linear coordinate first-derivative
  extractors $W^{2,2}(\Omega) \to W^{1,2}(\Omega)$ and gradient lifting into `HDiv2D Omega`.
* `FiniteElement.SimplicialSobolev.enclosingBall`,
  `FiniteElement.SimplicialSobolev.extendByZeroLpL`,
  `FiniteElement.SimplicialSobolev.weakPoissonPotentialL`,
  `FiniteElement.SimplicialSobolev.weakPoissonCoordL`,
  `FiniteElement.SimplicialSobolev.weakPoissonLiftingL`,
  `FiniteElement.SimplicialSobolev.div_weakPoissonLiftingL`: enclosing ball, $L^2$ zero-extension,
  Closed-Graph $W^{2,2}(\Omega)$ weak-Poisson potential operator, coordinate $W^{1,2}(\Omega)$
  partial-derivative operators, and bounded linear right inverse of `HDiv2D.div`.
* `FiniteElement.SimplicialSobolev.vec2SplitLIE`,
  `FiniteElement.SimplicialSobolev.IsLipschitzPlanarDomain`,
  `FiniteElement.SimplicialSobolev.isLipschitzPlanarDomain_of_convex`,
  `FiniteElement.SimplicialSobolev.isLipschitzPlanarDomain_unitSquareOpen`,
  `FiniteElement.SimplicialSobolev.morreyContinuousL`,
  `FiniteElement.SimplicialSobolev.eq_morreyContinuousL_of_ae_eq`,
  `FiniteElement.SimplicialSobolev.morreyContinuousL_eq_of_continuousOn`: planar coordinate-split
  linear isometry, Lipschitz planar domains (including bounded open convex sets and the open unit
  square), and the bounded linear Morrey continuous-representative operator
  $W^{2,2}(\Omega) \to C(\overline{\Omega}, \mathbb{R})$ with uniqueness and continuous evaluation.
-/

public section

namespace FiniteElement.SimplicialSobolev

open Bornology MeasureTheory Set TopologicalSpace
open FiniteElement.TaylorHood
open PaperLib.FiniteElement.TaylorHood
open scoped Distributions ENNReal Gradient InnerProductSpace NNReal BoundedContinuousFunction

/-! ### 1. Homogeneous Radial $\mathrm{RT}_k$ Complement and Divergence Surjectivity -/

section PlanarRTAlgebra

private lemma polyMulX_two_injective : Function.Injective (polyMulX (d := 2)) := fun _ _ hpq ↦
  mul_right_cancel₀ (MvPolynomial.X_ne_zero (0 : Fin 2))
    (by simpa only [polyMulX_apply] using congrFun hpq 0)

private lemma evalVec2LM_comp_polyMulX_injective :
    Function.Injective (evalVec2LM.comp (polyMulX (d := 2))) :=
  evalVec2LM_injective.comp polyMulX_two_injective

/-- Homogeneous degree-`k` radial polynomial subspace `\mathbf{x}\,\widetilde{\mathcal{P}}_k` of
`(Vec2 → Vec2)`, defined as the evaluation image of `(homogeneousSubmodule (Fin 2) ℝ k).map
polyMulX`. -/
noncomputable def homogeneousRadialRTSpace (k : ℕ) : Submodule ℝ (Vec2 → Vec2) :=
  ((MvPolynomial.homogeneousSubmodule (Fin 2) ℝ k).map polyMulX).map evalVec2LM

theorem homogeneousRadialRTSpace_def (k : ℕ) :
    homogeneousRadialRTSpace k =
      ((MvPolynomial.homogeneousSubmodule (Fin 2) ℝ k).map polyMulX).map evalVec2LM := by rfl

@[simp, grind =] theorem mem_homogeneousRadialRTSpace_iff {k : ℕ} {τ : Vec2 → Vec2} :
    τ ∈ homogeneousRadialRTSpace k ↔
      ∃ q : MvPolynomial (Fin 2) ℝ, q.IsHomogeneous k ∧ evalVec2LM (polyMulX q) = τ := by
  rw [homogeneousRadialRTSpace_def, Submodule.mem_map]
  constructor
  · rintro ⟨V, hV, rfl⟩
    rcases Submodule.mem_map.mp hV with ⟨q, hq, rfl⟩
    exact ⟨q, (MvPolynomial.mem_homogeneousSubmodule k q).mp hq, rfl⟩
  · rintro ⟨q, hq, rfl⟩
    exact ⟨polyMulX q,
      Submodule.mem_map.mpr ⟨q, (MvPolynomial.mem_homogeneousSubmodule k q).mpr hq, rfl⟩, rfl⟩

/-- Pointwise evaluation characterization of membership in `homogeneousRadialRTSpace k`. -/
theorem mem_homogeneousRadialRTSpace_iff_eval {k : ℕ} {τ : Vec2 → Vec2} :
    τ ∈ homogeneousRadialRTSpace k ↔
      ∃ q : MvPolynomial (Fin 2) ℝ, q.IsHomogeneous k ∧
        ∀ x : Vec2, τ x = MvPolynomial.eval x.ofLp q • x := by
  rw [mem_homogeneousRadialRTSpace_iff]
  refine ⟨fun ⟨q, hq, hτ⟩ ↦ ⟨q, hq, fun x ↦ by rw [← hτ, evalVec2LM_polyMulX]⟩,
    fun ⟨q, hq, hτ⟩ ↦ ⟨q, hq, funext fun x ↦ by rw [hτ x, evalVec2LM_polyMulX]⟩⟩

/-- Inclusion `homogeneousRadialRTSpace k ≤ physicalRTSpace k`. -/
theorem homogeneousRadialRTSpace_le_physicalRTSpace (k : ℕ) :
    homogeneousRadialRTSpace k ≤ physicalRTSpace k := by
  rw [homogeneousRadialRTSpace_def, physicalRTSpace_def, localRTSpace_def]
  exact Submodule.map_mono le_sup_right

/-- Linear isomorphism `MvPolynomial.homogeneousSubmodule (Fin 2) ℝ k ≃ₗ[ℝ]
homogeneousRadialRTSpace k` sending a homogeneous degree-`k` polynomial `q` to `x ↦ q(x) • x`. -/
noncomputable def homogeneousPolynomialEquivHomogeneousRadialRTSpace (k : ℕ) :
    MvPolynomial.homogeneousSubmodule (Fin 2) ℝ k ≃ₗ[ℝ] homogeneousRadialRTSpace k :=
  ((MvPolynomial.homogeneousSubmodule (Fin 2) ℝ k).equivMapOfInjective
    (evalVec2LM.comp (polyMulX (d := 2))) evalVec2LM_comp_polyMulX_injective).trans
    (LinearEquiv.ofEq _ _
      ((Submodule.map_comp _ _ _).trans (homogeneousRadialRTSpace_def k).symm))

@[simp, grind =] theorem coe_homogeneousPolynomialEquivHomogeneousRadialRTSpace_apply {k : ℕ}
    (q : MvPolynomial.homogeneousSubmodule (Fin 2) ℝ k) :
    (homogeneousPolynomialEquivHomogeneousRadialRTSpace k q : Vec2 → Vec2) =
      evalVec2LM (polyMulX q.1) := by
  simp [homogeneousPolynomialEquivHomogeneousRadialRTSpace]

/-- `homogeneousRadialRTSpace k` is finite-dimensional over `ℝ`. -/
instance instFiniteDimensionalHomogeneousRadialRTSpace (k : ℕ) :
    FiniteDimensional ℝ (homogeneousRadialRTSpace k) :=
  Module.Finite.equiv (homogeneousPolynomialEquivHomogeneousRadialRTSpace k)

/-- Exact dimension `Module.finrank ℝ (homogeneousRadialRTSpace k) = k + 1`. -/
theorem finrank_homogeneousRadialRTSpace (k : ℕ) :
    Module.finrank ℝ (homogeneousRadialRTSpace k) = k + 1 := by
  rw [← (homogeneousPolynomialEquivHomogeneousRadialRTSpace k).finrank_eq,
    TauCeti.finrank_homogeneousSubmodule_fin_two]

/-- `physicalBDMSpace k` and `homogeneousRadialRTSpace k` have trivial intersection. -/
theorem disjoint_physicalBDMSpace_homogeneousRadialRTSpace (k : ℕ) :
    Disjoint (physicalBDMSpace k) (homogeneousRadialRTSpace k) := by
  rw [disjoint_iff_inf_le]
  rintro τ ⟨hbdm, hrad⟩
  rw [physicalBDMSpace_eq_map_localBDMSpace] at hbdm
  rcases Submodule.mem_map.mp hbdm with ⟨P, hP, rfl⟩
  rcases mem_homogeneousRadialRTSpace_iff.mp hrad with ⟨q, hq, hq_eq⟩
  have hPq : polyMulX q = P := evalVec2LM_injective hq_eq
  have hq_zero : q = 0 := by
    ext s
    rw [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
    by_cases hs : s.degree = k
    · have hdeg : k < (s + Finsupp.single (0 : Fin 2) 1).degree := by
        rw [map_add, hs, Finsupp.degree_single]; omega
      have h0 : polyMulX q 0 ∈ MvPolynomial.restrictTotalDegree (Fin 2) ℝ k := by
        rw [hPq, MvPolynomial.mem_restrictTotalDegree]
        exact mem_localBDMSpace_iff.mp hP 0
      simpa only [polyMulX_apply, MvPolynomial.coeff_mul_X] using
        MvPolynomial.coeff_eq_zero_of_mem_restrictTotalDegree h0 hdeg
    · exact hq.coeff_eq_zero hs
  rw [← hPq, hq_zero, map_zero, map_zero]
  exact Submodule.zero_mem _

/-- Internal direct-sum decomposition `physicalBDMSpace k ⊔ homogeneousRadialRTSpace k =
physicalRTSpace k`. -/
theorem physicalBDMSpace_sup_homogeneousRadialRTSpace (k : ℕ) :
    physicalBDMSpace k ⊔ homogeneousRadialRTSpace k = physicalRTSpace k := by
  rw [physicalBDMSpace_eq_map_localBDMSpace, homogeneousRadialRTSpace_def, physicalRTSpace_def,
    localRTSpace_def, ← Submodule.map_sup]

private lemma exists_mem_localRTSpace_polyDiv_eq_monomial {k : ℕ} {s : Fin 2 →₀ ℕ}
    (hs : s.degree ≤ k) (c : ℝ) :
    ∃ P ∈ localRTSpace 2 k, polyDiv P = MvPolynomial.monomial s c := by
  rcases eq_or_lt_of_le hs with hs_eq | hs_lt
  · let m : MvPolynomial (Fin 2) ℝ := MvPolynomial.monomial s c
    have hm : m.IsHomogeneous k := MvPolynomial.isHomogeneous_monomial c hs_eq
    have hmem : polyMulX m ∈ localRTSpace 2 k :=
      mem_localRTSpace_iff.mpr ⟨0, Submodule.zero_mem _, m, hm, (zero_add _).symm⟩
    have hk2 : ((k + 2 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    refine ⟨((k + 2 : ℕ) : ℝ)⁻¹ • polyMulX m, Submodule.smul_mem _ _ hmem, ?_⟩
    rw [map_smul, polyDiv_polyMulX_of_isHomogeneous hm, smul_smul, inv_mul_cancel₀ hk2, one_smul]
  · let s' : Fin 2 →₀ ℕ := s + Finsupp.single (0 : Fin 2) 1
    have hs'_deg : s'.degree ≤ k := by
      rw [show s'.degree = (s + Finsupp.single (0 : Fin 2) 1).degree from rfl,
        map_add, Finsupp.degree_single]
      omega
    have hs0_ne : ((s 0 + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    let p₀ : MvPolynomial (Fin 2) ℝ := MvPolynomial.monomial s' (c / ((s 0 + 1 : ℕ) : ℝ))
    let P : Fin 2 → MvPolynomial (Fin 2) ℝ := ![p₀, 0]
    have hP_bdm : P ∈ localBDMSpace 2 k := by
      refine mem_localBDMSpace_iff.mpr fun i ↦ ?_
      fin_cases i
      · exact (MvPolynomial.mem_restrictTotalDegree _ _ _).mp
          (MvPolynomial.monomial_mem_restrictTotalDegree hs'_deg _)
      · change (0 : MvPolynomial (Fin 2) ℝ).totalDegree ≤ k
        simp
    refine ⟨P, localBDMSpace_le_localRTSpace 2 k hP_bdm, ?_⟩
    rw [polyDiv_apply, Fin.sum_univ_two]
    have hsub : s' - Finsupp.single (0 : Fin 2) 1 = s := add_tsub_cancel_right s _
    have happ : s' 0 = s 0 + 1 := by simp [s']
    simp only [P, Matrix.cons_val_zero, Matrix.cons_val_one, map_zero, add_zero, p₀,
      MvPolynomial.pderiv_monomial, hsub, happ, div_mul_cancel₀ c hs0_ne]

/-- Polynomial divergence maps `localRTSpace 2 k` surjectively onto
`MvPolynomial.restrictTotalDegree (Fin 2) ℝ k`. -/
theorem exists_mem_localRTSpace_polyDiv_eq {k : ℕ} {R : MvPolynomial (Fin 2) ℝ}
    (hR : R ∈ MvPolynomial.restrictTotalDegree (Fin 2) ℝ k) :
    ∃ P ∈ localRTSpace 2 k, polyDiv P = R := by
  have hdeg : ∀ s ∈ R.support, s.degree ≤ k := fun s hs ↦ by
    by_contra hgt
    exact (MvPolynomial.mem_support_iff.mp hs)
      (MvPolynomial.coeff_eq_zero_of_mem_restrictTotalDegree hR (Nat.lt_of_not_ge hgt))
  choose V hV_mem hV_div using fun s : R.support ↦
    exists_mem_localRTSpace_polyDiv_eq_monomial (hdeg s.1 s.2) (R.coeff s.1)
  refine ⟨∑ s : R.support, V s, Submodule.sum_mem _ fun s _ ↦ hV_mem s, ?_⟩
  rw [map_sum]
  conv_rhs => rw [R.as_sum]
  rw [← Finset.sum_coe_sort R.support]
  exact Finset.sum_congr rfl fun s _ ↦ hV_div s

/-- Classical divergence `divVec2RTSpaceLM k` maps `physicalRTSpace k` surjectively onto
`Module.polyFunSubmodule Vec2 k`. -/
theorem divVec2RTSpaceLM_surjective (k : ℕ) : Function.Surjective (divVec2RTSpaceLM k) := by
  intro r
  rcases Module.mem_polyFunSubmodule_euclidean_iff.mp r.2 with ⟨R, hR, hr_eval⟩
  rcases exists_mem_localRTSpace_polyDiv_eq hR with ⟨P, hP, hdivP⟩
  refine ⟨⟨evalVec2LM P, mem_physicalRTSpace_iff.mpr ⟨P, hP, rfl⟩⟩,
    Subtype.ext <| funext fun x ↦ ?_⟩
  rw [coe_divVec2RTSpaceLM_apply, divVec2_evalVec2LM, hdivP, hr_eval x]

end PlanarRTAlgebra

/-! ### 2. Coordinate Gradient Extractors on $W^{2,2}(\Omega)$ -/

section CoordGradW1p

private noncomputable def contractVec2CLM (v : Vec2) : (Vec2 →L[ℝ] Vec2) →L[ℝ] Vec2 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun A ↦ ContinuousLinearMap.adjoint A v
      map_add' := fun _ _ ↦ by simp
      map_smul' := fun _ _ ↦ by simp }

private lemma inner_contractVec2CLM (v : Vec2) (A : Vec2 →L[ℝ] Vec2) (h : Vec2) :
    ⟪contractVec2CLM v A, h⟫_ℝ = ⟪v, A h⟫_ℝ :=
  ContinuousLinearMap.adjoint_inner_left A h v

private noncomputable def coordGradValueCLM (Omega : Opens Vec2) (i : Fin 2) :
    TauCeti.Wkp volume Omega 2 2 →L[ℝ] Lp ℝ 2 (volume.restrict (Omega : Set Vec2)) :=
  ((innerSL ℝ (EuclideanSpace.single i (1 : ℝ))).compLpL 2
    (volume.restrict (Omega : Set Vec2))).comp
    (TauCeti.W1p.gradientL.comp (TauCeti.Wkp.firstOrderL 1))

private noncomputable def coordGradDerivCLM (Omega : Opens Vec2) (i : Fin 2) :
    TauCeti.Wkp volume Omega 2 2 →L[ℝ] Lp Vec2 2 (volume.restrict (Omega : Set Vec2)) :=
  ((contractVec2CLM (EuclideanSpace.single i (1 : ℝ))).compLpL 2
    (volume.restrict (Omega : Set Vec2))).comp (TauCeti.Wkp.iteratedGradientL 1)

private lemma coordGradValueCLM_apply (Omega : Opens Vec2) (i : Fin 2)
    (u : TauCeti.Wkp volume Omega 2 2) :
    coordGradValueCLM Omega i u =
      (innerSL ℝ (EuclideanSpace.single i (1 : ℝ))).compLpL 2
        (volume.restrict (Omega : Set Vec2))
        (TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 u)) := by
  change (innerSL ℝ (EuclideanSpace.single i (1 : ℝ))).compLpL 2
      (volume.restrict (Omega : Set Vec2))
      (TauCeti.W1p.gradientL (TauCeti.Wkp.firstOrderL 1 u)) = _
  rw [TauCeti.Wkp.firstOrderL_apply, TauCeti.W1p.gradientL_apply]

private lemma coordGradDerivCLM_apply (Omega : Opens Vec2) (i : Fin 2)
    (u : TauCeti.Wkp volume Omega 2 2) :
    coordGradDerivCLM Omega i u =
      (contractVec2CLM (EuclideanSpace.single i (1 : ℝ))).compLpL 2
        (volume.restrict (Omega : Set Vec2))
        (TauCeti.Wkp.iteratedGradient 1 u) := by
  change (contractVec2CLM (EuclideanSpace.single i (1 : ℝ))).compLpL 2
      (volume.restrict (Omega : Set Vec2))
      (TauCeti.Wkp.iteratedGradientL 1 u) = _
  rw [TauCeti.Wkp.iteratedGradientL_apply]

private lemma hasWeakFDerivOn_coordGradValueCLM (Omega : Opens Vec2) (i : Fin 2)
    (u : TauCeti.Wkp volume Omega 2 2) :
    TauCeti.HasWeakFDerivOn volume Omega (coordGradValueCLM Omega i u)
      (fun x ↦ innerSL ℝ (coordGradDerivCLM Omega i u x)) := by
  let v : Vec2 := EuclideanSpace.single i (1 : ℝ)
  have hH := TauCeti.Wkp.hasWeakFDerivOn_iteratedGradient 0 u
  rw [← TauCeti.Wkp.gradient_firstOrder_one] at hH
  have hv_eq : coordGradValueCLM Omega i u =
      (innerSL ℝ v).compLpL 2 (volume.restrict (Omega : Set Vec2))
        (TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 u)) :=
    coordGradValueCLM_apply Omega i u
  have hd_eq : coordGradDerivCLM Omega i u =
      (contractVec2CLM v).compLpL 2 (volume.restrict (Omega : Set Vec2))
        (TauCeti.Wkp.iteratedGradient 1 u) :=
    coordGradDerivCLM_apply Omega i u
  refine ((hH.clm_comp (innerSL ℝ v)).congr_ae ?_).congr_ae_deriv ?_
  · rw [hv_eq]
    filter_upwards [(innerSL ℝ v).coeFn_compLpL (p := 2)
      (μ := volume.restrict (Omega : Set Vec2))
      (TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 u))] with x hx
    exact hx.symm
  · rw [hd_eq]
    filter_upwards [(contractVec2CLM v).coeFn_compLpL (p := 2)
      (μ := volume.restrict (Omega : Set Vec2))
      (TauCeti.Wkp.iteratedGradient 1 u)] with x hx
    ext h
    rw [hx, innerSL_apply_apply, inner_contractVec2CLM, ContinuousLinearMap.comp_apply,
      innerSL_apply_apply]

private noncomputable def coordGradMk (Omega : Opens Vec2) (i : Fin 2)
    (u : TauCeti.Wkp volume Omega 2 2) : TauCeti.W1p volume Omega 2 :=
  TauCeti.W1p.mk (coordGradValueCLM Omega i u) (coordGradDerivCLM Omega i u)
    (hasWeakFDerivOn_coordGradValueCLM Omega i u)

private lemma value_coordGradMk (Omega : Opens Vec2) (i : Fin 2)
    (u : TauCeti.Wkp volume Omega 2 2) :
    TauCeti.W1p.value (coordGradMk Omega i u) = coordGradValueCLM Omega i u :=
  TauCeti.W1p.value_mk _ _ _

private lemma gradient_coordGradMk (Omega : Opens Vec2) (i : Fin 2)
    (u : TauCeti.Wkp volume Omega 2 2) :
    TauCeti.W1p.gradient (coordGradMk Omega i u) = coordGradDerivCLM Omega i u :=
  TauCeti.W1p.gradient_mk _ _ _

/-- Continuous linear operator extracting the `i`-th coordinate partial derivative
`∂_i u ∈ W^{1,2}(\Omega)` of any `u : TauCeti.Wkp volume Omega 2 2`. -/
noncomputable def coordGradW1pL (Omega : Opens Vec2) (i : Fin 2) :
    TauCeti.Wkp volume Omega 2 2 →L[ℝ] TauCeti.W1p volume Omega 2 :=
  LinearMap.mkContinuous
    { toFun := coordGradMk Omega i
      map_add' := fun u₁ u₂ ↦ TauCeti.W1p.ext_value <| by
        have hsum : TauCeti.W1p.value (coordGradMk Omega i u₁ + coordGradMk Omega i u₂) =
            TauCeti.W1p.value (coordGradMk Omega i u₁) +
              TauCeti.W1p.value (coordGradMk Omega i u₂) := by
          have hm := map_add TauCeti.W1p.valueL (coordGradMk Omega i u₁) (coordGradMk Omega i u₂)
          rwa [TauCeti.W1p.valueL_apply, TauCeti.W1p.valueL_apply, TauCeti.W1p.valueL_apply] at hm
        rw [hsum, value_coordGradMk, value_coordGradMk, value_coordGradMk, map_add]
      map_smul' := fun c u ↦ TauCeti.W1p.ext_value <| by
        have hsmul : TauCeti.W1p.value (c • coordGradMk Omega i u) =
            c • TauCeti.W1p.value (coordGradMk Omega i u) := by
          have hm := map_smul TauCeti.W1p.valueL c (coordGradMk Omega i u)
          rwa [TauCeti.W1p.valueL_apply, TauCeti.W1p.valueL_apply] at hm
        rw [RingHom.id_apply, hsmul, value_coordGradMk, value_coordGradMk, map_smul] }
    (‖coordGradValueCLM Omega i‖ + ‖coordGradDerivCLM Omega i‖)
    fun u ↦ by
      have hle := TauCeti.W1p.norm_le_norm_value_add_norm_gradient (coordGradMk Omega i u)
      rw [value_coordGradMk, gradient_coordGradMk] at hle
      calc ‖coordGradMk Omega i u‖
          ≤ ‖coordGradValueCLM Omega i u‖ + ‖coordGradDerivCLM Omega i u‖ := hle
        _ ≤ ‖coordGradValueCLM Omega i‖ * ‖u‖ + ‖coordGradDerivCLM Omega i‖ * ‖u‖ :=
            add_le_add ((coordGradValueCLM Omega i).le_opNorm u)
              ((coordGradDerivCLM Omega i).le_opNorm u)
        _ = (‖coordGradValueCLM Omega i‖ + ‖coordGradDerivCLM Omega i‖) * ‖u‖ :=
            (add_mul _ _ _).symm

/-- The `L²` value component of `coordGradW1pL Omega i u` is the `i`-th coordinate projection of
`W1p.gradient (Wkp.firstOrder 1 u)`. -/
@[grind =] theorem value_coordGradW1pL (Omega : Opens Vec2) (i : Fin 2)
    (u : TauCeti.Wkp volume Omega 2 2) :
    TauCeti.W1p.value (coordGradW1pL Omega i u) =
      (innerSL ℝ (EuclideanSpace.single i (1 : ℝ))).compLpL 2
        (volume.restrict (Omega : Set Vec2))
        (TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 u)) :=
  (value_coordGradMk Omega i u).trans (coordGradValueCLM_apply Omega i u)

/-- Almost everywhere on `Omega`, `coordGradW1pL Omega i u` evaluates to the `i`-th coordinate of
`W1p.gradient (Wkp.lowerOrder 1 u)`. -/
theorem value_coordGradW1pL_ae (Omega : Opens Vec2) (i : Fin 2)
    (u : TauCeti.Wkp volume Omega 2 2) :
    ∀ᵐ x ∂volume.restrict (Omega : Set Vec2),
      TauCeti.W1p.value (coordGradW1pL Omega i u) x =
        TauCeti.W1p.gradient (TauCeti.Wkp.lowerOrder 1 u) x i := by
  rw [value_coordGradW1pL, ← TauCeti.Wkp.firstOrder_one]
  filter_upwards [(innerSL ℝ (EuclideanSpace.single i (1 : ℝ))).coeFn_compLpL (p := 2)
      (μ := volume.restrict (Omega : Set Vec2))
      (TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 u))] with x hx
  rw [hx, innerSL_apply_apply, EuclideanSpace.inner_single_left]
  simp

/-- Almost everywhere on `Omega`, the inner product of `W1p.gradient (coordGradW1pL Omega i u)`
with `w` equals the `(i, w)`-entry of the weak Hessian `Wkp.iteratedGradient 1 u`. -/
theorem inner_gradient_coordGradW1pL_ae (Omega : Opens Vec2) (i : Fin 2)
    (u : TauCeti.Wkp volume Omega 2 2) (w : Vec2) :
    ∀ᵐ x ∂volume.restrict (Omega : Set Vec2),
      ⟪TauCeti.W1p.gradient (coordGradW1pL Omega i u) x, w⟫_ℝ =
        ⟪TauCeti.Wkp.iteratedGradient 1 u x w, EuclideanSpace.single i (1 : ℝ)⟫_ℝ := by
  have hg : TauCeti.W1p.gradient (coordGradW1pL Omega i u) =
      (contractVec2CLM (EuclideanSpace.single i (1 : ℝ))).compLpL 2
        (volume.restrict (Omega : Set Vec2)) (TauCeti.Wkp.iteratedGradient 1 u) :=
    (gradient_coordGradMk Omega i u).trans (coordGradDerivCLM_apply Omega i u)
  rw [hg]
  filter_upwards [(contractVec2CLM (EuclideanSpace.single i (1 : ℝ))).coeFn_compLpL (p := 2)
      (μ := volume.restrict (Omega : Set Vec2)) (TauCeti.Wkp.iteratedGradient 1 u)] with x hx
  rw [hx, inner_contractVec2CLM, real_inner_comm]

/-- Continuous linear map version of `FiniteElement.smulConstW1p` sending `w : W^{1,2}(\Omega)` to
`w • e ∈ HDiv2D Omega`. -/
noncomputable def smulConstW1pL (Omega : Opens Vec2) (e : Vec2) :
    TauCeti.W1p volume Omega 2 →L[ℝ] HDiv2D Omega :=
  let valCLM : TauCeti.W1p volume Omega 2 →L[ℝ] Lp Vec2 2 (volume.restrict (Omega : Set Vec2)) :=
    ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) e).compLpL 2
      (volume.restrict (Omega : Set Vec2))).comp TauCeti.W1p.valueL
  let divCLM : TauCeti.W1p volume Omega 2 →L[ℝ] Lp ℝ 2 (volume.restrict (Omega : Set Vec2)) :=
    ((innerSL ℝ e).compLpL 2 (volume.restrict (Omega : Set Vec2))).comp TauCeti.W1p.gradientL
  LinearMap.mkContinuous
    { toFun := fun w ↦ smulConstW1p w e
      map_add' := fun w₁ w₂ ↦ HDiv2D.ext_val <| by
        simp only [map_add, val_smulConstW1p, ← TauCeti.W1p.valueL_apply]
      map_smul' := fun c w ↦ HDiv2D.ext_val <| by
        simp only [map_smul, RingHom.id_apply, val_smulConstW1p, ← TauCeti.W1p.valueL_apply] }
    (‖valCLM‖ + ‖divCLM‖)
    fun w ↦ by
      have hv : HDiv2D.val (smulConstW1p w e) = valCLM w := by
        simp only [val_smulConstW1p, valCLM, ContinuousLinearMap.comp_apply,
          TauCeti.W1p.valueL_apply]
      have hd : HDiv2D.div (smulConstW1p w e) = divCLM w := by
        simp only [div_smulConstW1p, divCLM, ContinuousLinearMap.comp_apply,
          TauCeti.W1p.gradientL_apply]
      calc ‖smulConstW1p w e‖
          ≤ ‖HDiv2D.val (smulConstW1p w e)‖ + ‖HDiv2D.div (smulConstW1p w e)‖ :=
            HDiv2D.norm_le_norm_val_add_norm_div _
        _ = ‖valCLM w‖ + ‖divCLM w‖ := by rw [hv, hd]
        _ ≤ ‖valCLM‖ * ‖w‖ + ‖divCLM‖ * ‖w‖ := add_le_add (valCLM.le_opNorm w) (divCLM.le_opNorm w)
        _ = (‖valCLM‖ + ‖divCLM‖) * ‖w‖ := (add_mul _ _ _).symm

@[simp, grind =] theorem smulConstW1pL_apply (Omega : Opens Vec2) (e : Vec2)
    (w : TauCeti.W1p volume Omega 2) :
    smulConstW1pL Omega e w = smulConstW1p w e := by rfl

/-- Continuous linear gradient operator `W^{2,2}(\Omega) →L[ℝ] HDiv2D Omega` assembling
`(∂_0 u, ∂_1 u)` via `ofCoordW1p`. -/
noncomputable def gradWkpTwoHDiv2DL (Omega : Opens Vec2) :
    TauCeti.Wkp volume Omega 2 2 →L[ℝ] HDiv2D Omega :=
  (smulConstW1pL Omega (vec2 1 0)).comp (coordGradW1pL Omega 0) +
    (smulConstW1pL Omega (vec2 0 1)).comp (coordGradW1pL Omega 1)

theorem gradWkpTwoHDiv2DL_apply (Omega : Opens Vec2) (u : TauCeti.Wkp volume Omega 2 2) :
    gradWkpTwoHDiv2DL Omega u =
      ofCoordW1p (coordGradW1pL Omega 0 u) (coordGradW1pL Omega 1 u) :=
  (ofCoordW1p_def (coordGradW1pL Omega 0 u) (coordGradW1pL Omega 1 u)).symm

/-- `HDiv2D.val (gradWkpTwoHDiv2DL Omega u)` equals the weak gradient of `Wkp.firstOrder 1 u`. -/
@[grind =] theorem val_gradWkpTwoHDiv2DL (Omega : Opens Vec2)
    (u : TauCeti.Wkp volume Omega 2 2) :
    HDiv2D.val (gradWkpTwoHDiv2DL Omega u) =
      TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 u) := by
  apply Lp.ext
  filter_upwards [val_ofCoordW1p_ae (coordGradW1pL Omega 0 u) (coordGradW1pL Omega 1 u),
    value_coordGradW1pL_ae Omega 0 u, value_coordGradW1pL_ae Omega 1 u] with x hx h0 h1
  rw [gradWkpTwoHDiv2DL_apply, hx, h0, h1, ← TauCeti.Wkp.firstOrder_one, vec2_eta]

end CoordGradW1p

/-! ### 3. Weak-Poisson Gradient Lifting $\mathcal{L}_\Omega$ -/

section WeakPoissonLifting

/-- Radius `R > 1` of the canonical open ball `Metric.ball 0 R` containing `closure Omega`. -/
noncomputable def enclosingBallRadius (Omega : Opens Vec2)
    (hOb : IsBounded (Omega : Set Vec2)) : ℝ :=
  (hOb.closure.subset_ball_lt (1 : ℝ) (0 : Vec2)).choose

/-- Canonical open Euclidean disk `Metric.ball 0 R` strictly enclosing `closure Omega` for any
bounded open planar set `Omega`. -/
noncomputable def enclosingBall (Omega : Opens Vec2)
    (hOb : IsBounded (Omega : Set Vec2)) : Opens Vec2 :=
  ⟨Metric.ball (0 : Vec2) (enclosingBallRadius Omega hOb), Metric.isOpen_ball⟩

theorem enclosingBall_def (Omega : Opens Vec2) (hOb : IsBounded (Omega : Set Vec2)) :
    enclosingBall Omega hOb =
      ⟨Metric.ball (0 : Vec2) (enclosingBallRadius Omega hOb), Metric.isOpen_ball⟩ := by rfl

/-- The radius of `enclosingBall Omega hOb` is strictly greater than `1`. -/
theorem one_lt_enclosingBallRadius (Omega : Opens Vec2) (hOb : IsBounded (Omega : Set Vec2)) :
    1 < enclosingBallRadius Omega hOb :=
  (hOb.closure.subset_ball_lt (1 : ℝ) (0 : Vec2)).choose_spec.1

/-- `closure (Omega : Set Vec2)` is contained in `enclosingBall Omega hOb`. -/
theorem closure_subset_enclosingBall (Omega : Opens Vec2) (hOb : IsBounded (Omega : Set Vec2)) :
    closure (Omega : Set Vec2) ⊆ (enclosingBall Omega hOb : Set Vec2) :=
  (hOb.closure.subset_ball_lt (1 : ℝ) (0 : Vec2)).choose_spec.2

/-- Open-set inclusion `Omega ≤ enclosingBall Omega hOb`. -/
theorem le_enclosingBall (Omega : Opens Vec2) (hOb : IsBounded (Omega : Set Vec2)) :
    Omega ≤ enclosingBall Omega hOb :=
  SetLike.coe_subset_coe.mp (subset_closure.trans (closure_subset_enclosingBall Omega hOb))

/-- `enclosingBall Omega hOb` is bounded in `Vec2`. -/
theorem isBounded_enclosingBall (Omega : Opens Vec2) (hOb : IsBounded (Omega : Set Vec2)) :
    IsBounded (enclosingBall Omega hOb : Set Vec2) :=
  Metric.isBounded_ball

/-- Continuous linear extension-by-zero operator `L²(Omega) →L[ℝ] L²(Omega')` for
`Omega ≤ Omega'`. -/
noncomputable def extendByZeroLpL {Omega Omega' : Opens Vec2} (hsub : Omega ≤ Omega') :
    Lp ℝ 2 (volume.restrict (Omega : Set Vec2)) →L[ℝ]
      Lp ℝ 2 (volume.restrict (Omega' : Set Vec2)) :=
  (TauCeti.extendByZeroLpₗᵢ ℝ volume Omega.isOpen.nullMeasurableSet
    (SetLike.coe_subset_coe.mpr hsub)).toContinuousLinearMap

/-- `extendByZeroLpL hsub` preserves the `L²` norm isometrically. -/
@[simp] theorem norm_extendByZeroLpL {Omega Omega' : Opens Vec2} (hsub : Omega ≤ Omega')
    (f : Lp ℝ 2 (volume.restrict (Omega : Set Vec2))) :
    ‖extendByZeroLpL hsub f‖ = ‖f‖ :=
  (TauCeti.extendByZeroLpₗᵢ ℝ volume Omega.isOpen.nullMeasurableSet
    (SetLike.coe_subset_coe.mpr hsub)).norm_map f

/-- Almost everywhere on `Omega`, `extendByZeroLpL hsub f` agrees with `f`. -/
theorem extendByZeroLpL_ae_restrict {Omega Omega' : Opens Vec2} (hsub : Omega ≤ Omega')
    (f : Lp ℝ 2 (volume.restrict (Omega : Set Vec2))) :
    (extendByZeroLpL hsub f : Vec2 → ℝ) =ᵐ[volume.restrict (Omega : Set Vec2)] f :=
  TauCeti.coeFn_extendByZeroLpₗᵢ_restrict ℝ Omega.isOpen.nullMeasurableSet
    (SetLike.coe_subset_coe.mpr hsub) f

/-- Almost everywhere on `Omega'`, `extendByZeroLpL hsub f` vanishes outside `Omega`. -/
theorem extendByZeroLpL_ae_eq_zero_of_notMem {Omega Omega' : Opens Vec2} (hsub : Omega ≤ Omega')
    (f : Lp ℝ 2 (volume.restrict (Omega : Set Vec2))) :
    ∀ᵐ x ∂volume.restrict (Omega' : Set Vec2),
      x ∉ (Omega : Set Vec2) → extendByZeroLpL hsub f x = 0 :=
  TauCeti.ae_extendByZeroLpₗᵢ_eq_zero_of_notMem ℝ Omega.isOpen.nullMeasurableSet
    (SetLike.coe_subset_coe.mpr hsub) f

private lemma isWeakSolutionDirichlet_laplacian_iff_inner (B : Opens Vec2)
    (g : Lp ℝ 2 (volume.restrict (B : Set Vec2))) (u : TauCeti.W1p0 volume B 2) :
    TauCeti.PDE.IsWeakSolutionDirichlet (fun _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ)) 0 0 g u ↔
      ∀ v : TauCeti.W1p0 volume B 2,
        ⟪TauCeti.W1p.gradient (u : TauCeti.W1p volume B 2),
          TauCeti.W1p.gradient (v : TauCeti.W1p volume B 2)⟫_ℝ =
          ⟪g, TauCeti.W1p.value (v : TauCeti.W1p volume B 2)⟫_ℝ := by
  rw [TauCeti.PDE.isWeakSolutionDirichlet_iff (ι := Fin 2) (mu := volume) (Omega := B)]
  refine forall_congr' fun v ↦ ?_
  have hlhs := TauCeti.PDE.energyFormH1_one_zero_zero_eq_inner (ι := Fin 2) (mu := volume)
    (Omega := B) (u : TauCeti.W1p volume B 2) (v : TauCeti.W1p volume B 2)
  have hrhs := (TauCeti.PDE.dirichletForcing_apply_eq_setIntegral g v).symm.trans
    (TauCeti.PDE.dirichletForcing_apply g v)
  rw [hlhs, hrhs]

private lemma exists_laplacianWeakSol_enclosingBall (Omega : Opens Vec2)
    (hOb : IsBounded (Omega : Set Vec2))
    (g : Lp ℝ 2 (volume.restrict (enclosingBall Omega hOb : Set Vec2))) :
    ∃ u : TauCeti.W1p0 volume (enclosingBall Omega hOb) 2,
      TauCeti.PDE.IsWeakSolutionDirichlet (fun _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ)) 0 0 g u :=
  (TauCeti.PDE.existsUnique_isWeakSolutionDirichlet_laplacian_of_subset_ball
    (Subset.rfl : (enclosingBall Omega hOb : Set Vec2) ⊆
      Metric.ball (0 : Vec2) (enclosingBallRadius Omega hOb)) g).exists

private lemma unique_laplacianWeakSol_enclosingBall (Omega : Opens Vec2)
    (hOb : IsBounded (Omega : Set Vec2))
    {g : Lp ℝ 2 (volume.restrict (enclosingBall Omega hOb : Set Vec2))}
    {u₁ u₂ : TauCeti.W1p0 volume (enclosingBall Omega hOb) 2}
    (hu₁ : TauCeti.PDE.IsWeakSolutionDirichlet
      (fun _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ)) 0 0 g u₁)
    (hu₂ : TauCeti.PDE.IsWeakSolutionDirichlet
      (fun _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ)) 0 0 g u₂) :
    u₁ = u₂ :=
  (TauCeti.PDE.existsUnique_isWeakSolutionDirichlet_laplacian_of_subset_ball
    (Subset.rfl : (enclosingBall Omega hOb : Set Vec2) ⊆
      Metric.ball (0 : Vec2) (enclosingBallRadius Omega hOb)) g).unique hu₁ hu₂

private noncomputable def laplacianSolEnclosingBallFun (Omega : Opens Vec2)
    (hOb : IsBounded (Omega : Set Vec2))
    (f : Lp ℝ 2 (volume.restrict (Omega : Set Vec2))) :
    TauCeti.W1p0 volume (enclosingBall Omega hOb) 2 :=
  (exists_laplacianWeakSol_enclosingBall Omega hOb
    (extendByZeroLpL (le_enclosingBall Omega hOb) f)).choose

private lemma isWeakSol_laplacianSolEnclosingBallFun (Omega : Opens Vec2)
    (hOb : IsBounded (Omega : Set Vec2))
    (f : Lp ℝ 2 (volume.restrict (Omega : Set Vec2))) :
    TauCeti.PDE.IsWeakSolutionDirichlet (fun _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ)) 0 0
      (extendByZeroLpL (le_enclosingBall Omega hOb) f)
      (laplacianSolEnclosingBallFun Omega hOb f) :=
  (exists_laplacianWeakSol_enclosingBall Omega hOb
    (extendByZeroLpL (le_enclosingBall Omega hOb) f)).choose_spec

private lemma isWeakSol_add_enclosingBall (B : Opens Vec2)
    {g₁ g₂ : Lp ℝ 2 (volume.restrict (B : Set Vec2))}
    {u₁ u₂ : TauCeti.W1p0 volume B 2}
    (h₁ : TauCeti.PDE.IsWeakSolutionDirichlet
      (fun _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ)) 0 0 g₁ u₁)
    (h₂ : TauCeti.PDE.IsWeakSolutionDirichlet
      (fun _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ)) 0 0 g₂ u₂) :
    TauCeti.PDE.IsWeakSolutionDirichlet
      (fun _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ)) 0 0 (g₁ + g₂)
      ⟨(u₁ : TauCeti.W1p volume B 2) + (u₂ : TauCeti.W1p volume B 2),
        Submodule.add_mem _ u₁.2 u₂.2⟩ := by
  refine (isWeakSolutionDirichlet_laplacian_iff_inner B (g₁ + g₂) _).mpr fun v ↦ ?_
  have hv₁ := (isWeakSolutionDirichlet_laplacian_iff_inner B g₁ u₁).mp h₁ v
  have hv₂ := (isWeakSolutionDirichlet_laplacian_iff_inner B g₂ u₂).mp h₂ v
  have hg : TauCeti.W1p.gradient
      ((u₁ : TauCeti.W1p volume B 2) + (u₂ : TauCeti.W1p volume B 2)) =
      TauCeti.W1p.gradient (u₁ : TauCeti.W1p volume B 2) +
        TauCeti.W1p.gradient (u₂ : TauCeti.W1p volume B 2) :=
    TauCeti.W1p.gradient_add _ _
  change ⟪TauCeti.W1p.gradient
      ((u₁ : TauCeti.W1p volume B 2) + (u₂ : TauCeti.W1p volume B 2)),
      TauCeti.W1p.gradient (v : TauCeti.W1p volume B 2)⟫_ℝ = _
  rw [hg, inner_add_left, hv₁, hv₂, inner_add_left]

private lemma isWeakSol_smul_enclosingBall (B : Opens Vec2) (c : ℝ)
    {g : Lp ℝ 2 (volume.restrict (B : Set Vec2))}
    {u : TauCeti.W1p0 volume B 2}
    (h : TauCeti.PDE.IsWeakSolutionDirichlet
      (fun _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ)) 0 0 g u) :
    TauCeti.PDE.IsWeakSolutionDirichlet
      (fun _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ)) 0 0 (c • g)
      ⟨c • (u : TauCeti.W1p volume B 2), Submodule.smul_mem _ c u.2⟩ := by
  refine (isWeakSolutionDirichlet_laplacian_iff_inner B (c • g) _).mpr fun v ↦ ?_
  have hv := (isWeakSolutionDirichlet_laplacian_iff_inner B g u).mp h v
  have hg : TauCeti.W1p.gradient (c • (u : TauCeti.W1p volume B 2)) =
      c • TauCeti.W1p.gradient (u : TauCeti.W1p volume B 2) := by
    have hm := map_smul TauCeti.W1p.gradientL c (u : TauCeti.W1p volume B 2)
    rwa [TauCeti.W1p.gradientL_apply, TauCeti.W1p.gradientL_apply] at hm
  change ⟪TauCeti.W1p.gradient (c • (u : TauCeti.W1p volume B 2)),
      TauCeti.W1p.gradient (v : TauCeti.W1p volume B 2)⟫_ℝ = _
  rw [hg, real_inner_smul_left, hv, real_inner_smul_left]

private lemma norm_laplacianWeakSol_ball_le {B : Opens Vec2} {R : ℝ} (hR_pos : 0 < R)
    (hball : (B : Set Vec2) ⊆ Metric.ball (0 : Vec2) R)
    {g : Lp ℝ 2 (volume.restrict (B : Set Vec2))} {u : TauCeti.W1p0 volume B 2}
    (hu : TauCeti.PDE.IsWeakSolutionDirichlet
      (fun _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ)) 0 0 g u) :
    ‖(u : TauCeti.W1p volume B 2)‖ ≤ ((2 * R) ^ 2 + 1) * ‖g‖ := by
  have hp := TauCeti.W1p.norm_value_le_mul_norm_gradient_of_subset_ball hball u.2
  have hsq : ‖TauCeti.W1p.value (u : TauCeti.W1p volume B 2)‖ ^ 2 ≤
      (2 * R) ^ 2 * ‖TauCeti.W1p.gradient (u : TauCeti.W1p volume B 2)‖ ^ 2 := by
    have hm := mul_self_le_mul_self
      (norm_nonneg (TauCeti.W1p.value (u : TauCeti.W1p volume B 2))) hp
    nlinarith [hm]
  have hn := TauCeti.W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq
    (u : TauCeti.W1p volume B 2)
  have hself := (isWeakSolutionDirichlet_laplacian_iff_inner B g u).mp hu u
  rw [real_inner_self_eq_norm_sq] at hself
  have hcs : ⟪g, TauCeti.W1p.value (u : TauCeti.W1p volume B 2)⟫_ℝ ≤
      ‖g‖ * ‖(u : TauCeti.W1p volume B 2)‖ :=
    (real_inner_le_norm g (TauCeti.W1p.value (u : TauCeti.W1p volume B 2))).trans
      (mul_le_mul_of_nonneg_left
        (TauCeti.W1p.norm_value_le (u : TauCeti.W1p volume B 2)) (norm_nonneg g))
  have hkey : ‖(u : TauCeti.W1p volume B 2)‖ ^ 2 ≤
      ((2 * R) ^ 2 + 1) * (‖g‖ * ‖(u : TauCeti.W1p volume B 2)‖) := by
    have hden : 0 < (2 * R) ^ 2 + 1 := by positivity
    nlinarith [hn, hsq, hself.le.trans hcs, hR_pos, hden]
  rcases eq_or_lt_of_le (norm_nonneg (u : TauCeti.W1p volume B 2)) with h0 | hpos
  · rw [← h0]; positivity
  · nlinarith [hkey, hpos]

private lemma exists_enclosingBallPoissonSolW1pCLM (Omega : Opens Vec2)
    (hOb : IsBounded (Omega : Set Vec2)) :
    ∃ S : Lp ℝ 2 (volume.restrict (Omega : Set Vec2)) →L[ℝ]
        TauCeti.W1p volume (enclosingBall Omega hOb) 2,
      ∀ f : Lp ℝ 2 (volume.restrict (Omega : Set Vec2)),
        ∃ w : TauCeti.W1p0 volume (enclosingBall Omega hOb) 2,
          (w : TauCeti.W1p volume (enclosingBall Omega hOb) 2) = S f ∧
            TauCeti.PDE.IsWeakSolutionDirichlet (fun _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ)) 0 0
              (extendByZeroLpL (le_enclosingBall Omega hOb) f) w := by
  let B := enclosingBall Omega hOb
  let hsub := le_enclosingBall Omega hOb
  let solW1pLM : Lp ℝ 2 (volume.restrict (Omega : Set Vec2)) →ₗ[ℝ] TauCeti.W1p volume B 2 :=
    { toFun := fun f ↦ (laplacianSolEnclosingBallFun Omega hOb f : TauCeti.W1p volume B 2)
      map_add' := fun f₁ f₂ ↦ by
        have hsum_sol := isWeakSol_add_enclosingBall B
          (isWeakSol_laplacianSolEnclosingBallFun Omega hOb f₁)
          (isWeakSol_laplacianSolEnclosingBallFun Omega hOb f₂)
        rw [← (extendByZeroLpL hsub).map_add f₁ f₂] at hsum_sol
        exact congrArg Subtype.val
          (unique_laplacianWeakSol_enclosingBall Omega hOb
            (isWeakSol_laplacianSolEnclosingBallFun Omega hOb (f₁ + f₂)) hsum_sol)
      map_smul' := fun c f ↦ by
        rw [RingHom.id_apply]
        have hsmul_sol := isWeakSol_smul_enclosingBall B c
          (isWeakSol_laplacianSolEnclosingBallFun Omega hOb f)
        rw [← (extendByZeroLpL hsub).map_smul c f] at hsmul_sol
        exact congrArg Subtype.val
          (unique_laplacianWeakSol_enclosingBall Omega hOb
            (isWeakSol_laplacianSolEnclosingBallFun Omega hOb (c • f)) hsmul_sol) }
  let R := enclosingBallRadius Omega hOb
  have hR_pos : 0 < R := zero_lt_one.trans (one_lt_enclosingBallRadius Omega hOb)
  have hbound : ∀ f : Lp ℝ 2 (volume.restrict (Omega : Set Vec2)),
      ‖solW1pLM f‖ ≤ ((2 * R) ^ 2 + 1) * ‖f‖ := fun f ↦ by
    have hb := norm_laplacianWeakSol_ball_le hR_pos
      (Subset.rfl : (B : Set Vec2) ⊆ Metric.ball (0 : Vec2) R)
      (isWeakSol_laplacianSolEnclosingBallFun Omega hOb f)
    rwa [norm_extendByZeroLpL hsub f] at hb
  exact ⟨solW1pLM.mkContinuous ((2 * R) ^ 2 + 1) hbound, fun f ↦
    ⟨laplacianSolEnclosingBallFun Omega hOb f, rfl,
      isWeakSol_laplacianSolEnclosingBallFun Omega hOb f⟩⟩

private noncomputable def restrictedPoissonW1pCLM (Omega : Opens Vec2)
    (hOb : IsBounded (Omega : Set Vec2)) :
    Lp ℝ 2 (volume.restrict (Omega : Set Vec2)) →L[ℝ] TauCeti.W1p volume Omega 2 :=
  (TauCeti.W1p.restrictL (le_enclosingBall Omega hOb)).comp
    (exists_enclosingBallPoissonSolW1pCLM Omega hOb).choose

private lemma exists_wkpTwo_eq_restrictedPoissonW1pCLM (Omega : Opens Vec2)
    (hOb : IsBounded (Omega : Set Vec2)) (f : Lp ℝ 2 (volume.restrict (Omega : Set Vec2))) :
    ∃ U : TauCeti.Wkp volume Omega 2 2,
      TauCeti.Wkp.firstOrder 1 U = restrictedPoissonW1pCLM Omega hOb f := by
  have hA : ∀ ξ : Vec2,
      1 * ‖ξ‖ ^ 2 ≤ dotProduct ξ (Matrix.mulVec (1 : Matrix (Fin 2) (Fin 2) ℝ) ξ) :=
    fun ξ ↦ by
      rw [one_mul, Matrix.one_mulVec, ← real_inner_self_eq_norm_sq,
        EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
  obtain ⟨w, hw_eq, hw_sol⟩ := (exists_enclosingBallPoissonSolW1pCLM Omega hOb).choose_spec f
  have hsol := (TauCeti.PDE.isWeakSolutionDirichlet_iff
    (extendByZeroLpL (le_enclosingBall Omega hOb) f) w).mp hw_sol
  obtain ⟨U, hU⟩ := TauCeti.PDE.UniformlyEllipticOn.exists_lowerOrder_eq_restrictL zero_lt_one hA
    MemLp.zero MemLp.zero hsol hOb.isCompact_closure (closure_subset_enclosingBall Omega hOb)
  refine ⟨U, (TauCeti.Wkp.firstOrder_one U).trans (hU.trans ?_)⟩
  rw [hw_eq]
  rfl

private lemma value_wkpTwo_choose (Omega : Opens Vec2) (hOb : IsBounded (Omega : Set Vec2))
    (f : Lp ℝ 2 (volume.restrict (Omega : Set Vec2))) :
    TauCeti.Wkp.value 2 (exists_wkpTwo_eq_restrictedPoissonW1pCLM Omega hOb f).choose =
      (TauCeti.W1p.valueL.comp (restrictedPoissonW1pCLM Omega hOb)) f := by
  rw [ContinuousLinearMap.comp_apply, TauCeti.W1p.valueL_apply, ← TauCeti.Wkp.value_firstOrder 1]
  exact congrArg TauCeti.W1p.value
    (exists_wkpTwo_eq_restrictedPoissonW1pCLM Omega hOb f).choose_spec

private noncomputable def weakPoissonPotentialLM (Omega : Opens Vec2)
    (hOb : IsBounded (Omega : Set Vec2)) :
    Lp ℝ 2 (volume.restrict (Omega : Set Vec2)) →ₗ[ℝ] TauCeti.Wkp volume Omega 2 2 where
  toFun f := (exists_wkpTwo_eq_restrictedPoissonW1pCLM Omega hOb f).choose
  map_add' f₁ f₂ := by
    apply TauCeti.Wkp.ext 2
    rw [TauCeti.Wkp.value_add 2, value_wkpTwo_choose, value_wkpTwo_choose, value_wkpTwo_choose]
    exact map_add (TauCeti.W1p.valueL.comp (restrictedPoissonW1pCLM Omega hOb)) f₁ f₂
  map_smul' c f := by
    apply TauCeti.Wkp.ext 2
    rw [RingHom.id_apply, TauCeti.Wkp.value_smul 2, value_wkpTwo_choose, value_wkpTwo_choose]
    exact map_smul (TauCeti.W1p.valueL.comp (restrictedPoissonW1pCLM Omega hOb)) c f

private lemma isClosed_graph_weakPoissonPotentialLM (Omega : Opens Vec2)
    (hOb : IsBounded (Omega : Set Vec2)) :
    IsClosed ((weakPoissonPotentialLM Omega hOb).graph :
      Set (Lp ℝ 2 (volume.restrict (Omega : Set Vec2)) × TauCeti.Wkp volume Omega 2 2)) := by
  have hset : ((weakPoissonPotentialLM Omega hOb).graph :
      Set (Lp ℝ 2 (volume.restrict (Omega : Set Vec2)) × TauCeti.Wkp volume Omega 2 2)) =
      {p | TauCeti.Wkp.valueL 2 p.2 =
        (TauCeti.W1p.valueL.comp (restrictedPoissonW1pCLM Omega hOb)) p.1} := by
    ext ⟨f, U⟩
    rw [SetLike.mem_coe, LinearMap.mem_graph_iff, mem_ofPred_eq, TauCeti.Wkp.valueL_apply]
    have hval : TauCeti.Wkp.value 2 (weakPoissonPotentialLM Omega hOb f) =
        (TauCeti.W1p.valueL.comp (restrictedPoissonW1pCLM Omega hOb)) f :=
      value_wkpTwo_choose Omega hOb f
    rw [← hval]
    exact ⟨fun h ↦ congrArg (TauCeti.Wkp.value 2) h, TauCeti.Wkp.ext 2⟩
  rw [hset]
  exact isClosed_eq ((TauCeti.Wkp.valueL 2).continuous.comp continuous_snd)
    ((TauCeti.W1p.valueL.comp (restrictedPoissonW1pCLM Omega hOb)).continuous.comp continuous_fst)

private noncomputable def negWeakPoissonPotentialCLM (Omega : Opens Vec2)
    (hOb : IsBounded (Omega : Set Vec2)) :
    Lp ℝ 2 (volume.restrict (Omega : Set Vec2)) →L[ℝ] TauCeti.Wkp volume Omega 2 2 :=
  ContinuousLinearMap.ofIsClosedGraph (isClosed_graph_weakPoissonPotentialLM Omega hOb)

/-- Bounded linear weak-Poisson potential operator `L²(Omega) →L[ℝ] W^{2,2}(Omega)` obtained by
solving `-Δ w_f = -f̃` in `H¹₀(enclosingBall Omega hOb)`, restricting to `Omega` via interior
`H²`-regularity, and applying the Closed Graph Theorem. -/
noncomputable def weakPoissonPotentialL (Omega : Opens Vec2)
    (hOb : IsBounded (Omega : Set Vec2)) :
    Lp ℝ 2 (volume.restrict (Omega : Set Vec2)) →L[ℝ] TauCeti.Wkp volume Omega 2 2 :=
  -negWeakPoissonPotentialCLM Omega hOb

private lemma weakPoissonPotentialL_apply_eq (Omega : Opens Vec2)
    (hOb : IsBounded (Omega : Set Vec2)) (f : Lp ℝ 2 (volume.restrict (Omega : Set Vec2))) :
    weakPoissonPotentialL Omega hOb f = -weakPoissonPotentialLM Omega hOb f := rfl

private lemma firstOrder_weakPoissonPotentialL (Omega : Opens Vec2)
    (hOb : IsBounded (Omega : Set Vec2)) (f : Lp ℝ 2 (volume.restrict (Omega : Set Vec2))) :
    TauCeti.Wkp.firstOrder 1 (weakPoissonPotentialL Omega hOb f) =
      -restrictedPoissonW1pCLM Omega hOb f := by
  have h2 : TauCeti.Wkp.firstOrder 1 (-weakPoissonPotentialLM Omega hOb f) =
      -TauCeti.Wkp.firstOrder 1 (weakPoissonPotentialLM Omega hOb f) := by
    have hm := map_neg (TauCeti.Wkp.firstOrderL 1) (weakPoissonPotentialLM Omega hOb f)
    rwa [TauCeti.Wkp.firstOrderL_apply, TauCeti.Wkp.firstOrderL_apply] at hm
  rw [weakPoissonPotentialL_apply_eq, h2]
  exact congrArg Neg.neg (exists_wkpTwo_eq_restrictedPoissonW1pCLM Omega hOb f).choose_spec

/-- Coordinate `W^{1,2}(Omega)` partial-derivative operators `f ↦ ∂_i(w_f|_Omega)` of the
weak-Poisson potential on `Omega`. -/
noncomputable def weakPoissonCoordL (Omega : Opens Vec2)
    (hOb : IsBounded (Omega : Set Vec2)) (i : Fin 2) :
    Lp ℝ 2 (volume.restrict (Omega : Set Vec2)) →L[ℝ] TauCeti.W1p volume Omega 2 :=
  (coordGradW1pL Omega i).comp (weakPoissonPotentialL Omega hOb)

theorem weakPoissonCoordL_def (Omega : Opens Vec2) (hOb : IsBounded (Omega : Set Vec2))
    (i : Fin 2) :
    weakPoissonCoordL Omega hOb i =
      (coordGradW1pL Omega i).comp (weakPoissonPotentialL Omega hOb) := by rfl

/-- Almost everywhere on `Omega`, `weakPoissonCoordL Omega hOb i f` equals the `i`-th component of
`W1p.gradient (Wkp.lowerOrder 1 (weakPoissonPotentialL Omega hOb f))`. -/
theorem value_weakPoissonCoordL_ae (Omega : Opens Vec2) (hOb : IsBounded (Omega : Set Vec2))
    (i : Fin 2) (f : Lp ℝ 2 (volume.restrict (Omega : Set Vec2))) :
    ∀ᵐ x ∂volume.restrict (Omega : Set Vec2),
      TauCeti.W1p.value (weakPoissonCoordL Omega hOb i f) x =
        TauCeti.W1p.gradient
          (TauCeti.Wkp.firstOrder 1 (weakPoissonPotentialL Omega hOb f)) x i := by
  rw [TauCeti.Wkp.firstOrder_one]
  exact value_coordGradW1pL_ae Omega i (weakPoissonPotentialL Omega hOb f)

/-- Bounded linear weak-Poisson gradient lifting operator
`L²(Omega) →L[ℝ] HDiv2D Omega` assembled from `(weakPoissonCoordL Omega hOb 0,
weakPoissonCoordL Omega hOb 1)` via `ofCoordW1p`. -/
noncomputable def weakPoissonLiftingL (Omega : Opens Vec2)
    (hOb : IsBounded (Omega : Set Vec2)) :
    Lp ℝ 2 (volume.restrict (Omega : Set Vec2)) →L[ℝ] HDiv2D Omega :=
  (gradWkpTwoHDiv2DL Omega).comp (weakPoissonPotentialL Omega hOb)

theorem weakPoissonLiftingL_apply (Omega : Opens Vec2) (hOb : IsBounded (Omega : Set Vec2))
    (f : Lp ℝ 2 (volume.restrict (Omega : Set Vec2))) :
    weakPoissonLiftingL Omega hOb f =
      ofCoordW1p (weakPoissonCoordL Omega hOb 0 f) (weakPoissonCoordL Omega hOb 1 f) :=
  gradWkpTwoHDiv2DL_apply Omega (weakPoissonPotentialL Omega hOb f)

/-- `HDiv2D.val (weakPoissonLiftingL Omega hOb f)` coincides with `HDiv2D.val` of `ofCoordW1p`
applied to the two `W^{1,2}(Omega)` coordinate partial derivatives. -/
theorem val_weakPoissonLiftingL_eq_val_ofCoordW1p (Omega : Opens Vec2)
    (hOb : IsBounded (Omega : Set Vec2)) (f : Lp ℝ 2 (volume.restrict (Omega : Set Vec2))) :
    HDiv2D.val (weakPoissonLiftingL Omega hOb f) =
      HDiv2D.val (ofCoordW1p (weakPoissonCoordL Omega hOb 0 f)
        (weakPoissonCoordL Omega hOb 1 f)) :=
  congrArg HDiv2D.val (weakPoissonLiftingL_apply Omega hOb f)

/-- `HDiv2D.val (weakPoissonLiftingL Omega hOb f)` equals the weak gradient of the `W^{1,2}(Omega)`
part of `weakPoissonPotentialL Omega hOb f`. -/
@[simp, grind =] theorem val_weakPoissonLiftingL (Omega : Opens Vec2)
    (hOb : IsBounded (Omega : Set Vec2)) (f : Lp ℝ 2 (volume.restrict (Omega : Set Vec2))) :
    HDiv2D.val (weakPoissonLiftingL Omega hOb f) =
      TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 (weakPoissonPotentialL Omega hOb f)) :=
  val_gradWkpTwoHDiv2DL Omega (weakPoissonPotentialL Omega hOb f)

/-- **Right-inverse property of weak-Poisson gradient lifting**: for every bounded open planar set
`Omega` and every `f ∈ L²(Omega)`, `HDiv2D.div (weakPoissonLiftingL Omega hOb f) = f`. -/
@[simp, grind =] theorem div_weakPoissonLiftingL (Omega : Opens Vec2)
    (hOb : IsBounded (Omega : Set Vec2)) (f : Lp ℝ 2 (volume.restrict (Omega : Set Vec2))) :
    HDiv2D.div (weakPoissonLiftingL Omega hOb f) = f := by
  let B := enclosingBall Omega hOb
  have hsub : Omega ≤ B := le_enclosingBall Omega hOb
  have hsub_set : (Omega : Set Vec2) ⊆ (B : Set Vec2) := SetLike.coe_subset_coe.mpr hsub
  have hB_inter : (B : Set Vec2) ∩ (Omega : Set Vec2) = (Omega : Set Vec2) :=
    Set.inter_eq_right.mpr hsub_set
  obtain ⟨w, hw_eq, hw⟩ := (exists_enclosingBallPoissonSolW1pCLM Omega hOb).choose_spec f
  let g := extendByZeroLpL hsub f
  refine eq_of_forall_setIntegral_mul_testFunction_eq fun φ ↦ ?_
  let φB : 𝓓(B, ℝ) := ⟨φ, φ.contDiff, φ.hasCompactSupport, φ.tsupport_subset.trans hsub_set⟩
  have hφB_eq : (φB : Vec2 → ℝ) = (φ : Vec2 → ℝ) := rfl
  have htest := hw.energyFormH1_ofTestFunctionₗ φB
  have henergy := TauCeti.PDE.energyFormH1_one_zero_zero_eq_inner (ι := Fin 2) (mu := volume)
    (Omega := B) (w : TauCeti.W1p volume B 2) (TauCeti.W1p.ofTestFunctionₗ volume B 2 φB)
  rw [henergy, L2.inner_def] at htest
  have hval_grad : HDiv2D.val (weakPoissonLiftingL Omega hOb f) =
      -TauCeti.W1p.gradient (TauCeti.W1p.restrictL hsub (w : TauCeti.W1p volume B 2)) := by
    rw [val_weakPoissonLiftingL, firstOrder_weakPoissonPotentialL, TauCeti.W1p.gradient_neg]
    exact congrArg (fun u ↦ -TauCeti.W1p.gradient (TauCeti.W1p.restrictL hsub u)) hw_eq.symm
  let F_ind : Vec2 → ℝ := fun y ↦
    ⟪∇ (φ : Vec2 → ℝ) y, TauCeti.W1p.gradient (w : TauCeti.W1p volume B 2) y⟫_ℝ
  have hlhs : (∫ x in (B : Set Vec2),
      ⟪TauCeti.W1p.gradient (w : TauCeti.W1p volume B 2) x,
        TauCeti.W1p.gradient (TauCeti.W1p.ofTestFunctionₗ volume B 2 φB) x⟫_ℝ) =
      -∫ x in (Omega : Set Vec2),
        ⟪∇ (φ : Vec2 → ℝ) x, HDiv2D.val (weakPoissonLiftingL Omega hOb f) x⟫_ℝ := by
    have h1 : (∫ x in (B : Set Vec2),
        ⟪TauCeti.W1p.gradient (w : TauCeti.W1p volume B 2) x,
          TauCeti.W1p.gradient (TauCeti.W1p.ofTestFunctionₗ volume B 2 φB) x⟫_ℝ) =
        ∫ x in (B : Set Vec2), (Omega : Set Vec2).indicator F_ind x := by
      refine integral_congr_ae ?_
      rw [TauCeti.W1p.gradient_ofTestFunctionₗ]
      filter_upwards [TauCeti.gradientTestFunctionLp_apply_ae (mu := volume) (Omega := B) 2 φB]
        with x hx
      rw [hx, hφB_eq, real_inner_comm]
      by_cases hxΩ : x ∈ (Omega : Set Vec2)
      · rw [Set.indicator_of_mem hxΩ]
      · have hx_not : x ∉ tsupport (φ : Vec2 → ℝ) := fun hts ↦ hxΩ (φ.tsupport_subset hts)
        rw [Set.indicator_of_notMem hxΩ, TauCeti.gradient_of_notMem_tsupport hx_not,
          inner_zero_left]
    have h2 : (∫ x in (B : Set Vec2), (Omega : Set Vec2).indicator F_ind x) =
        ∫ x in (Omega : Set Vec2), F_ind x := by
      rw [setIntegral_indicator Omega.isOpen.measurableSet, hB_inter]
    refine h1.trans (h2.trans ?_)
    rw [hval_grad, ← integral_neg]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_neg
        (TauCeti.W1p.gradient (TauCeti.W1p.restrictL hsub (w : TauCeti.W1p volume B 2))),
      TauCeti.W1p.gradient_restrictL_ae hsub (w : TauCeti.W1p volume B 2)] with x hneg hx
    change F_ind x = -⟪∇ (φ : Vec2 → ℝ) x, _⟫_ℝ
    rw [hneg, Pi.neg_apply, inner_neg_right, neg_neg, hx]
  have hrhs : (∫ x in (B : Set Vec2), g x * φB x) =
      ∫ x in (Omega : Set Vec2), f x * φ x := by
    have h2 : (∫ x in (B : Set Vec2), g x * φB x) =
        ∫ x in (B : Set Vec2), (Omega : Set Vec2).indicator (fun y ↦ g y * φ y) x := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
      change g x * (φB : Vec2 → ℝ) x = (Omega : Set Vec2).indicator (fun y ↦ g y * φ y) x
      rw [hφB_eq]
      by_cases hxΩ : x ∈ (Omega : Set Vec2)
      · rw [Set.indicator_of_mem hxΩ]
      · have h0 : (φ : Vec2 → ℝ) x = 0 :=
          image_eq_zero_of_notMem_tsupport fun hts ↦ hxΩ (φ.tsupport_subset hts)
        rw [Set.indicator_of_notMem hxΩ, h0, mul_zero]
    have h3 : (∫ x in (B : Set Vec2), (Omega : Set Vec2).indicator (fun y ↦ g y * φ y) x) =
        ∫ x in (Omega : Set Vec2), g x * φ x := by
      rw [setIntegral_indicator Omega.isOpen.measurableSet, hB_inter]
    refine h2.trans (h3.trans ?_)
    refine integral_congr_ae ?_
    filter_upwards [extendByZeroLpL_ae_restrict hsub f] with x hres
    exact congrArg (· * φ x) hres
  have hibp := HDiv2D.integral_inner_gradient_eq_neg_integral_div_mul
    (weakPoissonLiftingL Omega hOb f) φ
  have h4 : -∫ x in (Omega : Set Vec2),
        ⟪∇ (φ : Vec2 → ℝ) x, HDiv2D.val (weakPoissonLiftingL Omega hOb f) x⟫_ℝ =
      ∫ x in (Omega : Set Vec2), f x * φ x := hlhs.symm.trans (htest.trans hrhs)
  linarith [hibp, h4]

/-- Operator-level right-inverse identity
`(HDiv2D.div).comp (weakPoissonLiftingL Omega hOb) = id`. -/
@[simp] theorem div_comp_weakPoissonLiftingL (Omega : Opens Vec2)
    (hOb : IsBounded (Omega : Set Vec2)) :
    (HDiv2D.div (Omega := Omega)).comp (weakPoissonLiftingL Omega hOb) =
      ContinuousLinearMap.id ℝ (Lp ℝ 2 (volume.restrict (Omega : Set Vec2))) := by
  ext f : 1
  simp

/-- Surjectivity of `HDiv2D.div : HDiv2D Omega →L[ℝ] L²(Omega)` on any bounded open planar set. -/
theorem div_surjective_of_isBounded {Omega : Opens Vec2} (hOb : IsBounded (Omega : Set Vec2)) :
    Function.Surjective (HDiv2D.div (Omega := Omega)) := fun f ↦
  ⟨weakPoissonLiftingL Omega hOb f, div_weakPoissonLiftingL Omega hOb f⟩

end WeakPoissonLifting

/-! ### 4. Planar Lipschitz Domains and $W^{2,2}(\Omega) \to C(\overline{\Omega}, \mathbb{R})$ -/

section MorreyRepresentative

/-- Canonical linear isometry equivalence splitting `Vec2 = EuclideanSpace ℝ (Fin 2)` into
`WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 1))`. -/
noncomputable def vec2SplitLIE : Vec2 ≃ₗᵢ[ℝ] WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 1)) where
  toFun x := WithLp.toLp 2 (x 0, WithLp.toLp 2 fun _ : Fin 1 ↦ x 1)
  invFun y := vec2 y.fst (y.snd 0)
  left_inv x := vec2_eta x
  right_inv y := WithLp.ofLp_injective 2 <| Prod.ext rfl (by ext i; fin_cases i; rfl)
  map_add' _ _ := WithLp.ofLp_injective 2 <| Prod.ext rfl (by ext i; rfl)
  map_smul' _ _ := WithLp.ofLp_injective 2 <| Prod.ext rfl (by ext i; rfl)
  norm_map' x := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), WithLp.prod_norm_sq_eq_of_L2,
      norm_sq_eq_coord_sum, Real.norm_eq_abs, sq_abs]
    congr 1
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs]
    rfl

@[simp, grind =] theorem vec2SplitLIE_fst (x : Vec2) : (vec2SplitLIE x).fst = x 0 := by rfl

@[simp, grind =] theorem vec2SplitLIE_snd_zero (x : Vec2) : (vec2SplitLIE x).snd 0 = x 1 := by rfl

@[simp, grind =] theorem vec2SplitLIE_symm_apply (y : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 1))) :
    vec2SplitLIE.symm y = vec2 y.fst (y.snd 0) := by rfl

private lemma finrank_splitPlane :
    Module.finrank ℝ (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 1))) = 2 := by
  rw [← vec2SplitLIE.toLinearEquiv.finrank_eq, finrank_euclideanSpace_fin]

/-- Predicate asserting that an open planar set `Omega : Opens Vec2` is a uniform Lipschitz domain
when transported to `WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 1))` via `vec2SplitLIE`. -/
def IsLipschitzPlanarDomain (Omega : Opens Vec2) : Prop :=
  ∃ L : NNReal, (vec2SplitLIE '' (Omega : Set Vec2)).IsLipschitzDomainWith L

theorem isLipschitzPlanarDomain_def (Omega : Opens Vec2) :
    IsLipschitzPlanarDomain Omega =
      ∃ L : NNReal, (vec2SplitLIE '' (Omega : Set Vec2)).IsLipschitzDomainWith L := by rfl

@[grind =] theorem isLipschitzPlanarDomain_iff {Omega : Opens Vec2} :
    IsLipschitzPlanarDomain Omega ↔
      ∃ L : NNReal, (vec2SplitLIE '' (Omega : Set Vec2)).IsLipschitzDomainWith L := Iff.rfl

/-- Every bounded open convex planar domain satisfies `IsLipschitzPlanarDomain`. -/
theorem isLipschitzPlanarDomain_of_convex {Omega : Opens Vec2}
    (hconv : Convex ℝ (Omega : Set Vec2)) (hOb : IsBounded (Omega : Set Vec2)) :
    IsLipschitzPlanarDomain Omega :=
  hconv.exists_isLipschitzDomainWith_image_of_isBounded Omega.isOpen hOb
    vec2SplitLIE.toAffineIsometryEquiv

/-- The open unit square `unitSquareOpen = (0, 1)²` is convex in `Vec2`. -/
theorem convex_unitSquareOpen : Convex ℝ unitSquareOpen := by
  have heq : unitSquareOpen =
      ((EuclideanSpace.proj (0 : Fin 2) : Vec2 →L[ℝ] ℝ).toLinearMap ⁻¹' Set.Ioo (0 : ℝ) 1) ∩
        ((EuclideanSpace.proj (1 : Fin 2) : Vec2 →L[ℝ] ℝ).toLinearMap ⁻¹' Set.Ioo (0 : ℝ) 1) := by
    ext x; rfl
  rw [heq]
  exact ((convex_Ioo 0 1).linear_preimage _).inter ((convex_Ioo 0 1).linear_preimage _)

/-- The open unit square `unitSquareOpen = (0, 1)²` is bounded in `Vec2`. -/
theorem isBounded_unitSquareOpen : IsBounded unitSquareOpen :=
  isCompact_unitSquareClosed.isBounded.subset (closure_unitSquareOpen ▸ subset_closure)

/-- The open unit square `unitSquareOpen = (0, 1)²` is nonempty. -/
theorem nonempty_unitSquareOpen : unitSquareOpen.Nonempty :=
  ⟨vec2 (1 / 2) (1 / 2),
    by simp only [mem_unitSquareOpen_iff, vec2_zero, vec2_one, mem_Ioo]; norm_num⟩

/-- The open unit square `⟨unitSquareOpen, isOpen_unitSquareOpen⟩` is a Lipschitz planar domain. -/
theorem isLipschitzPlanarDomain_unitSquareOpen :
    IsLipschitzPlanarDomain ⟨unitSquareOpen, isOpen_unitSquareOpen⟩ :=
  isLipschitzPlanarDomain_of_convex convex_unitSquareOpen isBounded_unitSquareOpen

private noncomputable def splitOpens (Omega : Opens Vec2) :
    Opens (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 1))) :=
  ⟨vec2SplitLIE '' (Omega : Set Vec2), vec2SplitLIE.toHomeomorph.isOpenMap _ Omega.isOpen⟩

private lemma preimage_splitOpens (Omega : Opens Vec2) :
    (Omega : Set Vec2) =
      vec2SplitLIE ⁻¹' (splitOpens Omega : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 1)))) := by
  ext x
  exact vec2SplitLIE.injective.mem_set_image.symm

private noncomputable def closureSplitMap (Omega : Opens Vec2)
    (z : closure (Omega : Set Vec2)) :
    closure (splitOpens Omega : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 1)))) :=
  ⟨vec2SplitLIE z.1, image_closure_subset_closure_image vec2SplitLIE.continuous ⟨z.1, z.2, rfl⟩⟩

private lemma lipschitzWith_closureSplitMap (Omega : Opens Vec2) :
    LipschitzWith 1 (closureSplitMap Omega) :=
  LipschitzWith.of_dist_le_mul fun (z₁ z₂ : closure (Omega : Set Vec2)) ↦ by
    rw [NNReal.coe_one, one_mul]
    exact (vec2SplitLIE.isometry.dist_eq z₁.1 z₂.1).le

private lemma exists_morreySplitCLM {Omega : Opens Vec2}
    (hLip : IsLipschitzPlanarDomain Omega) (hOb : IsBounded (Omega : Set Vec2)) :
    ∃ T : TauCeti.Wkp volume (splitOpens Omega) 2 2 →L[ℝ]
        TauCeti.HolderSpace
          (1 - (Module.finrank ℝ (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 1))) : ℝ≥0) / 4)
          (closure (splitOpens Omega : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 1))))) ℝ,
      ∀ v, ∀ᵐ y ∂volume,
        ∀ hy : y ∈ (splitOpens Omega : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 1)))),
          T v ⟨y, subset_closure hy⟩ = TauCeti.Wkp.value 2 v y := by
  have hq : (Module.finrank ℝ (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 1))) : ℝ≥0) < (4 : ℝ≥0) := by
    rw [finrank_splitPlane]; norm_num
  have hq₁ : (2 : ℝ≥0∞)⁻¹ ≤ ((4 : ℝ≥0) : ℝ≥0∞)⁻¹ +
      ((1 : ℕ) : ℝ≥0∞) *
        (Module.finrank ℝ (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 1))) : ℝ≥0∞)⁻¹ := by
    rw [finrank_splitPlane, Nat.cast_one, one_mul, Nat.cast_ofNat]
    exact le_add_self
  have hq₂ : ((4 : ℝ≥0) : ℝ≥0∞)⁻¹ ≤ (2 : ℝ≥0∞)⁻¹ := ENNReal.inv_le_inv.mpr (by norm_num)
  exact TauCeti.Wkp.exists_morreyEmbeddingL_of_isLipschitzDomainWith 1 hq hq₁ hq₂
    hLip.choose_spec (vec2SplitLIE.lipschitzWith.isBounded_image hOb)

private noncomputable def splitWkpSymmCLM (Omega : Opens Vec2) :
    TauCeti.Wkp volume Omega 2 2 →L[ℝ] TauCeti.Wkp volume (splitOpens Omega) 2 2 :=
  (TauCeti.PDE.wkpCompLIE vec2SplitLIE (preimage_splitOpens Omega)
    2).symm.toContinuousLinearEquiv.toContinuousLinearMap

private noncomputable def morreyHolderSplitCLM {Omega : Opens Vec2}
    (hLip : IsLipschitzPlanarDomain Omega) (hOb : IsBounded (Omega : Set Vec2)) :
    TauCeti.Wkp volume Omega 2 2 →L[ℝ]
      TauCeti.HolderSpace
        (1 - (Module.finrank ℝ (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 1))) : ℝ≥0) / 4)
        (closure (Omega : Set Vec2)) ℝ :=
  (TauCeti.HolderSpace.compLipschitzL (closureSplitMap Omega)
    (lipschitzWith_closureSplitMap Omega)).comp
    (((exists_morreySplitCLM hLip hOb).choose).comp (splitWkpSymmCLM Omega))

private lemma morreyHolderSplitCLM_eq_comp {Omega : Opens Vec2}
    (hLip : IsLipschitzPlanarDomain Omega) (hOb : IsBounded (Omega : Set Vec2))
    (u : TauCeti.Wkp volume Omega 2 2) :
    morreyHolderSplitCLM hLip hOb u =
      TauCeti.HolderSpace.compLipschitzL (closureSplitMap Omega)
        (lipschitzWith_closureSplitMap Omega)
        ((exists_morreySplitCLM hLip hOb).choose
          ((TauCeti.PDE.wkpCompLIE vec2SplitLIE (preimage_splitOpens Omega) 2).symm u)) := rfl

/-- Bounded linear Morrey embedding from `W^{2,2}(Omega)` into bounded continuous functions
`closure (Omega : Set Vec2) →ᵇ ℝ` on a bounded Lipschitz planar domain. -/
noncomputable def morreyBoundedContinuousL {Omega : Opens Vec2}
    (hLip : IsLipschitzPlanarDomain Omega) (hOb : IsBounded (Omega : Set Vec2)) :
    TauCeti.Wkp volume Omega 2 2 →L[ℝ] (closure (Omega : Set Vec2) →ᵇ ℝ) :=
  TauCeti.HolderSpace.toBoundedContinuousFunctionCLM.comp (morreyHolderSplitCLM hLip hOb)

private lemma morreyBoundedContinuousL_eq_comp {Omega : Opens Vec2}
    (hLip : IsLipschitzPlanarDomain Omega) (hOb : IsBounded (Omega : Set Vec2))
    (u : TauCeti.Wkp volume Omega 2 2) :
    morreyBoundedContinuousL hLip hOb u =
      TauCeti.HolderSpace.toBoundedContinuousFunctionCLM (morreyHolderSplitCLM hLip hOb u) := rfl

/-- Bounded linear Morrey continuous-representative operator
`W^{2,2}(Omega) →L[ℝ] C(closure (Omega : Set Vec2), ℝ)` on any bounded Lipschitz planar domain. -/
noncomputable def morreyContinuousL {Omega : Opens Vec2}
    (hLip : IsLipschitzPlanarDomain Omega) (hOb : IsBounded (Omega : Set Vec2)) :
    TauCeti.Wkp volume Omega 2 2 →L[ℝ] C(closure (Omega : Set Vec2), ℝ) :=
  let _ : CompactSpace (closure (Omega : Set Vec2)) :=
    isCompact_iff_compactSpace.mp hOb.isCompact_closure
  (ContinuousMap.linearIsometryBoundedOfCompact (closure (Omega : Set Vec2)) ℝ
    ℝ).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp (morreyBoundedContinuousL hLip hOb)

/-- Pointwise evaluation of `morreyContinuousL` coincides with `morreyBoundedContinuousL`. -/
@[grind =] theorem morreyContinuousL_apply_eq_morreyBoundedContinuousL {Omega : Opens Vec2}
    (hLip : IsLipschitzPlanarDomain Omega) (hOb : IsBounded (Omega : Set Vec2))
    (u : TauCeti.Wkp volume Omega 2 2) (z : closure (Omega : Set Vec2)) :
    morreyContinuousL hLip hOb u z = morreyBoundedContinuousL hLip hOb u z := by rfl

/-- Ambient almost-everywhere agreement of `morreyContinuousL hLip hOb u` with `Wkp.value 2 u` on
`Omega`. -/
theorem morreyContinuousL_apply_ae {Omega : Opens Vec2}
    (hLip : IsLipschitzPlanarDomain Omega) (hOb : IsBounded (Omega : Set Vec2))
    (u : TauCeti.Wkp volume Omega 2 2) :
    ∀ᵐ x ∂(volume : Measure Vec2), ∀ hx : x ∈ (Omega : Set Vec2),
      morreyContinuousL hLip hOb u ⟨x, subset_closure hx⟩ = TauCeti.Wkp.value 2 u x := by
  let v := (TauCeti.PDE.wkpCompLIE vec2SplitLIE (preimage_splitOpens Omega) 2).symm u
  have hT := (exists_morreySplitCLM hLip hOb).choose_spec v
  have hv_ae : ∀ᵐ y ∂(volume : Measure (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 1)))),
      y ∈ (splitOpens Omega : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 1)))) →
        TauCeti.Wkp.value 2 v y = TauCeti.Wkp.value 2 u (vec2SplitLIE.symm y) :=
    (ae_restrict_iff' (splitOpens Omega).isOpen.measurableSet).mp
      (TauCeti.PDE.value_wkpCompLIE_symm_ae vec2SplitLIE (preimage_splitOpens Omega) 2 u)
  have hcomb : ∀ᵐ y ∂(volume : Measure (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 1)))),
      ∀ hy : y ∈ (splitOpens Omega : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 1)))),
        (exists_morreySplitCLM hLip hOb).choose v ⟨y, subset_closure hy⟩ =
          TauCeti.Wkp.value 2 u (vec2SplitLIE.symm y) := by
    filter_upwards [hT, hv_ae] with y hy1 hy2 hy
    exact (hy1 hy).trans (hy2 hy)
  have hpull := vec2SplitLIE.measurePreserving.quasiMeasurePreserving.ae hcomb
  filter_upwards [hpull] with x hx hxΩ
  have hy : vec2SplitLIE x ∈
      (splitOpens Omega : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 1)))) := ⟨x, hxΩ, rfl⟩
  have heval : morreyContinuousL hLip hOb u ⟨x, subset_closure hxΩ⟩ =
      (exists_morreySplitCLM hLip hOb).choose v ⟨vec2SplitLIE x, subset_closure hy⟩ := by
    rw [morreyContinuousL_apply_eq_morreyBoundedContinuousL, morreyBoundedContinuousL_eq_comp,
      morreyHolderSplitCLM_eq_comp, TauCeti.HolderSpace.toBoundedContinuousFunctionCLM_apply,
      TauCeti.HolderSpace.toBoundedContinuousFunction_apply,
      TauCeti.HolderSpace.compLipschitzL_apply]
    rfl
  rw [heval, hx hy, LinearIsometryEquiv.symm_apply_apply]

/-- Restricted-measure almost-everywhere agreement of `morreyContinuousL hLip hOb u` with
`Wkp.value 2 u` on `Omega`. -/
theorem morreyContinuousL_apply_ae_restrict {Omega : Opens Vec2}
    (hLip : IsLipschitzPlanarDomain Omega) (hOb : IsBounded (Omega : Set Vec2))
    (u : TauCeti.Wkp volume Omega 2 2) :
    ∀ᵐ x ∂volume.restrict (Omega : Set Vec2), ∀ hx : x ∈ (Omega : Set Vec2),
      morreyContinuousL hLip hOb u ⟨x, subset_closure hx⟩ = TauCeti.Wkp.value 2 u x :=
  ae_restrict_of_ae (morreyContinuousL_apply_ae hLip hOb u)

/-- Uniform pointwise supremum bound `|morreyContinuousL hLip hOb u z| ≤ C * ‖u‖` across
`z : closure (Omega : Set Vec2)`. -/
theorem norm_morreyContinuousL_apply_le {Omega : Opens Vec2}
    (hLip : IsLipschitzPlanarDomain Omega) (hOb : IsBounded (Omega : Set Vec2))
    (u : TauCeti.Wkp volume Omega 2 2) (z : closure (Omega : Set Vec2)) :
    |morreyContinuousL hLip hOb u z| ≤ ‖morreyBoundedContinuousL hLip hOb‖ * ‖u‖ := by
  rw [morreyContinuousL_apply_eq_morreyBoundedContinuousL, ← Real.norm_eq_abs]
  exact ((morreyBoundedContinuousL hLip hOb u).norm_coe_le_norm z).trans
    ((morreyBoundedContinuousL hLip hOb).le_opNorm u)

/-- Uniqueness of continuous representatives on `closure (Omega : Set Vec2)` for any open set
`Omega : Opens Vec2`: two continuous maps agreeing almost everywhere on `Omega` are equal. -/
theorem continuousMap_closure_ext_of_ae_eq {Omega : Opens Vec2}
    {g₁ g₂ : C(closure (Omega : Set Vec2), ℝ)}
    (h : ∀ᵐ x ∂volume.restrict (Omega : Set Vec2), ∀ hx : x ∈ (Omega : Set Vec2),
      g₁ ⟨x, subset_closure hx⟩ = g₂ ⟨x, subset_closure hx⟩) :
    g₁ = g₂ := by
  have hae : ∀ᵐ x ∂(volume : Measure Vec2), ∀ hx : x ∈ (Omega : Set Vec2),
      g₁ ⟨x, subset_closure hx⟩ = g₂ ⟨x, subset_closure hx⟩ := by
    filter_upwards [(ae_restrict_iff' Omega.isOpen.measurableSet).mp h] with x hx hxΩ
    exact hx hxΩ hxΩ
  exact DFunLike.coe_injective (Omega.isOpen.ext_closure_of_ae_eq g₁.continuous g₂.continuous hae)

/-- **Uniqueness of the Morrey continuous representative**: any `g : C(closure Omega, ℝ)` agreeing
almost everywhere on `Omega` with `Wkp.value 2 u` equals `morreyContinuousL hLip hOb u`. -/
theorem eq_morreyContinuousL_of_ae_eq {Omega : Opens Vec2}
    (hLip : IsLipschitzPlanarDomain Omega) (hOb : IsBounded (Omega : Set Vec2))
    {u : TauCeti.Wkp volume Omega 2 2} {g : C(closure (Omega : Set Vec2), ℝ)}
    (hg : ∀ᵐ x ∂volume.restrict (Omega : Set Vec2), ∀ hx : x ∈ (Omega : Set Vec2),
      g ⟨x, subset_closure hx⟩ = TauCeti.Wkp.value 2 u x) :
    g = morreyContinuousL hLip hOb u := by
  refine continuousMap_closure_ext_of_ae_eq ?_
  filter_upwards [hg, morreyContinuousL_apply_ae_restrict hLip hOb u] with x hx1 hx2 hxΩ
  exact (hx1 hxΩ).trans (hx2 hxΩ).symm

/-- **Evaluation of `morreyContinuousL` on functions continuous on `closure Omega`**: if `u` agrees
almost everywhere on `Omega` with a function `g : Vec2 → ℝ` continuous on `closure Omega`, then
`morreyContinuousL hLip hOb u z = g z.1` for every `z ∈ closure Omega`. -/
theorem morreyContinuousL_eq_of_continuousOn {Omega : Opens Vec2}
    (hLip : IsLipschitzPlanarDomain Omega) (hOb : IsBounded (Omega : Set Vec2))
    {u : TauCeti.Wkp volume Omega 2 2} {g : Vec2 → ℝ}
    (hg : ContinuousOn g (closure (Omega : Set Vec2)))
    (hgu : ∀ᵐ x ∂volume.restrict (Omega : Set Vec2), TauCeti.Wkp.value 2 u x = g x)
    (z : closure (Omega : Set Vec2)) :
    morreyContinuousL hLip hOb u z = g z.1 := by
  let gC : C(closure (Omega : Set Vec2), ℝ) := ⟨(closure (Omega : Set Vec2)).domRestrict g,
    continuousOn_iff_continuous_domRestrict.mp hg⟩
  have heq : gC = morreyContinuousL hLip hOb u := by
    refine eq_morreyContinuousL_of_ae_eq hLip hOb ?_
    filter_upwards [hgu] with x hx _
    exact hx.symm
  exact (DFunLike.congr_fun heq z).symm

end MorreyRepresentative

/-! ### 5. Non-Vacuity Benchmarks on the Open Unit Square -/

section NonVacuity

/-- On the open unit square `(0, 1)²`, `weakPoissonLiftingL` maps nonzero `L²` data injectively to
nonzero `HDiv2D` fields. -/
theorem weakPoissonLiftingL_unitSquare_injective :
    Function.Injective
      (weakPoissonLiftingL ⟨unitSquareOpen, isOpen_unitSquareOpen⟩ isBounded_unitSquareOpen) :=
  Function.LeftInverse.injective
    (div_weakPoissonLiftingL ⟨unitSquareOpen, isOpen_unitSquareOpen⟩ isBounded_unitSquareOpen)

/-- Nontriviality of `HDiv2D ⟨unitSquareOpen, isOpen_unitSquareOpen⟩` witnessed via
`weakPoissonLiftingL` applied to the unit-norm constant function `1` on `(0, 1)²`. -/
theorem exists_ne_zero_weakPoissonLiftingL_unitSquare :
    ∃ f : Lp ℝ 2 (volume.restrict unitSquareOpen),
      weakPoissonLiftingL ⟨unitSquareOpen, isOpen_unitSquareOpen⟩ isBounded_unitSquareOpen f ≠ 0 ∧
        HDiv2D.div
          (weakPoissonLiftingL ⟨unitSquareOpen, isOpen_unitSquareOpen⟩
            isBounded_unitSquareOpen f) = f := by
  let Ω₀ : Opens Vec2 := ⟨unitSquareOpen, isOpen_unitSquareOpen⟩
  have hfin : Fact (volume (Ω₀ : Set Vec2) < ∞) := ⟨by simp [Ω₀]⟩
  let f : Lp ℝ 2 (volume.restrict (Ω₀ : Set Vec2)) :=
    Lp.const 2 (volume.restrict (Ω₀ : Set Vec2)) (1 : ℝ)
  have hf_ne : f ≠ 0 := by
    intro h0
    have hint1 : ∫ x in (Ω₀ : Set Vec2), f x = 1 := by
      have hc : (f : Vec2 → ℝ) =ᵐ[volume.restrict (Ω₀ : Set Vec2)] fun _ ↦ (1 : ℝ) :=
        Lp.coeFn_const 2 (volume.restrict (Ω₀ : Set Vec2)) (1 : ℝ)
      rw [integral_congr_ae hc]
      simp [Ω₀, Measure.real, volume_unitSquareOpen]
    have hint0 : ∫ x in (Ω₀ : Set Vec2), f x = 0 := by
      rw [h0]
      refine (integral_congr_ae (Lp.coeFn_zero ℝ 2 (volume.restrict (Ω₀ : Set Vec2)))).trans ?_
      simp
    linarith
  have hdiv := div_weakPoissonLiftingL Ω₀ isBounded_unitSquareOpen f
  refine ⟨f, fun hL ↦ hf_ne ?_, hdiv⟩
  rw [← hdiv, hL, map_zero]

end NonVacuity

end FiniteElement.SimplicialSobolev
