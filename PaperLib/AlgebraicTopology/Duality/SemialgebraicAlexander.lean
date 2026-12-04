/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.NoriConnectivityLefschetz.NeighborhoodCohomology
public import PaperLib.AlgebraicTopology.Duality.ReducedAlexander
public import Mathlib.Analysis.Convex.SimplicialComplex.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Dual.Defs
public import Mathlib.Topology.Connected.Basic
public import TauCeti.Geometry.RealAlgebraic.Semialgebraic.Basic
import PaperLib.AlgebraicGeometry.NoriConnectivityLefschetz.ComplementTriangulation
import PaperLib.AlgebraicGeometry.NoriConnectivityLefschetz.NbhdMayerVietoris
import PaperLib.AlgebraicGeometry.NoriConnectivityLefschetz.RegularNeighborhood
import Mathlib.Analysis.Convex.Topology
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Topology.Connected.LocallyPathConnected
import TauCeti.AlgebraicTopology.Cohomology.HomotopyInvariance
import TauCeti.AlgebraicTopology.Cohomology.Relative
import TauCeti.AlgebraicTopology.Cohomology.UniversalCoefficient.Field
import TauCeti.AlgebraicTopology.Singular.Reduced
import TauCeti.Geometry.RealAlgebraic.Semialgebraic.Components
import TauCeti.Geometry.RealAlgebraic.Semialgebraic.Image
import TauCeti.Topology.ConnectedComponents

/-!
# Natural Alexander Duality for Compact Semialgebraic Sets

This module establishes:
1. Semialgebraicity and compactness of the underlying space of a finite geometric simplicial
   complex in Euclidean space, via semialgebraicity of convex hulls of finite sets.
2. Identification of neighborhood cohomology with singular cohomology for compact semialgebraic
   subsets `A ⊆ EuclideanSpace ℝ (Fin n)`, both in Euclidean space and on its one-point
   sphere compactification `AlgebraicGeometry.SphereComp`.
3. Finite-dimensionality of `H~_0(Aᶜ; ℚ)` and `H_{n - 1}(A; ℚ)`, and a natural isomorphism
   `H_{n - 1}(A; ℚ) ≅ Dual ℚ (H~_0(Aᶜ; ℚ))` for `1 ≤ n` and compact semialgebraic `A`,
   natural with respect to inclusions `A' ⊆ A`.

All results are proved under standard Lean axioms.

## Main declarations

* `AlgebraicTopology.isSemialgebraic_convexHull_finset`
* `AlgebraicTopology.isSemialgebraic_preimage_toLp_simplicialComplex_space`
* `AlgebraicTopology.isCompact_simplicialComplex_space`
* `AlgebraicTopology.nbhdToSingularCohomology`
* `AlgebraicTopology.isIso_nbhdToSingularCohomology`
* `AlgebraicTopology.closedCompactifyNbhdToSingularIso`
* `AlgebraicTopology.finite_connectedComponents_compl_of_isSemialgebraic`
* `AlgebraicTopology.finiteDimensional_reducedSingularHomology_zero_compl`
* `AlgebraicTopology.finiteDimensional_singularHomology_of_isCompact_isSemialgebraic`
* `AlgebraicTopology.semialgebraicAlexanderDualityIso`
* `AlgebraicTopology.semialgebraicAlexanderDualityIso_naturality`
-/

public section

noncomputable section

open CategoryTheory Limits AlgebraicGeometry TopologicalSpace Topology

namespace AlgebraicTopology

/-! ### 1. Semialgebraicity and Compactness of Finite Geometric Simplicial Complexes -/

section SimplicialComplexSemialgebraic

/-- The convex hull of a finite set in `Fin n → ℝ` is semialgebraic. -/
theorem isSemialgebraic_convexHull_finset {n : ℕ} (s : Finset (Fin n → ℝ)) :
    TauCeti.IsSemialgebraic (convexHull ℝ (s : Set (Fin n → ℝ))) := by
  classical
  by_cases hs : s = ∅
  · subst hs
    simp [TauCeti.isSemialgebraic_empty]
  · let e : Fin s.card ≃ s := (Fintype.equivFinOfCardEq (Fintype.card_coe s)).symm
    let simplex : Set (Fin s.card → ℝ) :=
      (⋂ i : Fin s.card, {w : Fin s.card → ℝ | 0 ≤ MvPolynomial.eval w (MvPolynomial.X i)}) ∩
      {w : Fin s.card → ℝ |
        MvPolynomial.eval w (∑ i : Fin s.card, MvPolynomial.X i) = MvPolynomial.eval w 1}
    have hsimplex : TauCeti.IsSemialgebraic simplex :=
      (TauCeti.IsSemialgebraic.iInter fun i ↦
        TauCeti.isSemialgebraic_eval_nonneg (MvPolynomial.X i)).inter
      (TauCeti.isSemialgebraic_eval_eq (∑ i : Fin s.card, MvPolynomial.X i) 1)
    let p : Fin n → MvPolynomial (Fin s.card) ℝ := fun j ↦
      ∑ i : Fin s.card, MvPolynomial.C ((e i : Fin n → ℝ) j) * MvPolynomial.X i
    have himg : TauCeti.IsSemialgebraic ((fun w j ↦ MvPolynomial.eval w (p j)) '' simplex) :=
      hsimplex.image_eval p
    suffices hEq : (fun w j ↦ MvPolynomial.eval w (p j)) '' simplex =
        convexHull ℝ (s : Set (Fin n → ℝ)) by
      rwa [← hEq]
    ext x
    rw [Finset.convexHull_eq]
    constructor
    · rintro ⟨w, ⟨hw0, hw1⟩, rfl⟩
      have hsum : ∑ y ∈ s, (if hy : y ∈ s then w (e.symm ⟨y, hy⟩) else 0) =
          ∑ i : Fin s.card, w i := by
        rw [← Finset.sum_attach s]
        refine Finset.sum_equiv e.symm (fun _ ↦ by simp) (fun y _ ↦ ?_)
        simp [y.2]
      have hsum1 : ∑ y ∈ s, (if hy : y ∈ s then w (e.symm ⟨y, hy⟩) else 0) = 1 := by
        rw [hsum]
        simpa [map_sum] using hw1
      refine ⟨fun y ↦ if hy : y ∈ s then w (e.symm ⟨y, hy⟩) else 0, ?_, hsum1, ?_⟩
      · intro y hy
        simp only [hy, dite_true]
        simpa using Set.mem_iInter.mp hw0 (e.symm ⟨y, hy⟩)
      · ext j
        simp only [Finset.centerMass_eq_of_sum_1 _ _ hsum1, Finset.sum_apply, Pi.smul_apply,
          smul_eq_mul, id_eq, p, map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X]
        rw [← Finset.sum_attach s]
        refine Finset.sum_equiv e.symm (fun _ ↦ by simp) (fun y _ ↦ ?_)
        simp [y.2, mul_comm]
    · rintro ⟨w, hw0, hw1, rfl⟩
      refine ⟨fun i ↦ w (e i), ⟨?_, ?_⟩, ?_⟩
      · refine Set.mem_iInter.mpr fun i ↦ ?_
        simpa using hw0 (e i) (e i).2
      · simp only [Set.mem_ofPred, map_sum, MvPolynomial.eval_X, map_one]
        rw [← hw1, ← Finset.sum_attach s]
        exact Finset.sum_equiv e (fun _ ↦ by simp) (fun _ _ ↦ rfl)
      · ext j
        simp only [p, map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X,
          Finset.centerMass_eq_of_sum_1 _ _ hw1, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
          id_eq]
        rw [← Finset.sum_attach s]
        exact Finset.sum_equiv e (fun _ ↦ by simp) (fun i _ ↦ mul_comm _ _)

/-- The coordinate preimage of the underlying space of a finite geometric simplicial complex in
`EuclideanSpace ℝ (Fin n)` is semialgebraic. -/
theorem isSemialgebraic_preimage_toLp_simplicialComplex_space {n : ℕ}
    (K : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin n))) (hfin : K.faces.Finite) :
    TauCeti.IsSemialgebraic (WithLp.toLp 2 ⁻¹' K.space) := by
  classical
  have hspace : WithLp.toLp 2 ⁻¹' K.space =
      ⋃ s ∈ K.faces,
        convexHull ℝ ((s.image WithLp.ofLp : Finset (Fin n → ℝ)) : Set (Fin n → ℝ)) := by
    ext x
    simp only [Set.mem_preimage, Geometry.SimplicialComplex.mem_space_iff, Set.mem_iUnion,
      exists_prop, Finset.coe_image]
    constructor
    · rintro ⟨s, hs, hx⟩
      refine ⟨s, hs, ?_⟩
      have hlin : (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).toLinearMap ''
          convexHull ℝ (s : Set (EuclideanSpace ℝ (Fin n))) =
          convexHull ℝ ((WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).toLinearMap '' (s : Set _)) :=
        LinearMap.image_convexHull _ _
      have hx' : x ∈ (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).toLinearMap ''
          convexHull ℝ (s : Set (EuclideanSpace ℝ (Fin n))) :=
        ⟨WithLp.toLp 2 x, hx, rfl⟩
      rwa [hlin] at hx'
    · rintro ⟨s, hs, hx⟩
      refine ⟨s, hs, ?_⟩
      have hlin : (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm.toLinearMap ''
          convexHull ℝ (WithLp.ofLp '' (s : Set (EuclideanSpace ℝ (Fin n)))) =
          convexHull ℝ ((WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm.toLinearMap ''
            (WithLp.ofLp '' (s : Set (EuclideanSpace ℝ (Fin n))))) :=
        LinearMap.image_convexHull _ _
      have hset : (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm.toLinearMap ''
          (WithLp.ofLp '' (s : Set (EuclideanSpace ℝ (Fin n)))) = (s : Set _) := by
        ext y
        simp
      have hx' : WithLp.toLp 2 x ∈ (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm.toLinearMap ''
          convexHull ℝ (WithLp.ofLp '' (s : Set (EuclideanSpace ℝ (Fin n)))) :=
        ⟨x, hx, rfl⟩
      rwa [hlin, hset] at hx'
  rw [hspace]
  exact TauCeti.IsSemialgebraic.biUnion hfin fun s _ ↦
    isSemialgebraic_convexHull_finset (s.image WithLp.ofLp)

/-- The underlying space of a finite geometric simplicial complex in a real normed space is
compact. -/
theorem isCompact_simplicialComplex_space {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (K : Geometry.SimplicialComplex ℝ E) (hfin : K.faces.Finite) :
    IsCompact K.space := by
  have hspace : K.space = ⋃ s ∈ K.faces, convexHull ℝ (s : Set E) := by
    ext x
    simp [Geometry.SimplicialComplex.mem_space_iff]
  rw [hspace]
  exact hfin.isCompact_biUnion fun s _ ↦ s.finite_toSet.isCompact_convexHull (𝕜 := ℝ)

end SimplicialComplexSemialgebraic

/-! ### 2. Neighborhood Cohomology Equals Singular Cohomology for Compact Semialgebraic Sets -/

section NbhdToSingular

/-- The canonical restriction morphism from neighborhood cohomology `ℋ^q(X; A, ∅)` to singular
cohomology `H^q(A; ℚ)`. -/
def nbhdToSingularCohomology {X : TopCat.{0}} (A : Set X) (q : ℕ) :
    nbhdCohomology X A ∅ q ⟶ (TopCat.of ↥A).singularCohomology ratMod ℚ ratMod q :=
  nbhdCohomologyDesc
    (fun P ↦ (TopPair.ofInclusion P.V_subset_U).singularCohomologyπ ratMod ℚ ratMod q ≫
      TopCat.singularCohomologyMap (TopCat.ofHom (ContinuousMap.inclusion P.subset_U)) q)
    (fun P Q h ↦ by
      have hnat : TopPair.singularCohomologyMap (R := ratMod) (k := ℚ) (M := ratMod)
            (OpenNhdPair.inclMap h) q ≫
          (TopPair.ofInclusion Q.V_subset_U).singularCohomologyπ ratMod ℚ ratMod q =
          (TopPair.ofInclusion P.V_subset_U).singularCohomologyπ ratMod ℚ ratMod q ≫
          TopCat.singularCohomologyMap (R := ratMod) (k := ℚ) (M := ratMod)
            (TopPair.Hom.fst (OpenNhdPair.inclMap h)) q :=
        (TopPair.singularCohomologyπ_naturality (OpenNhdPair.inclMap h) q).symm
      have hmap :
          (TopCat.ofHom (ContinuousMap.inclusion Q.subset_U) :
              TopCat.of ↥A ⟶ (TopPair.ofInclusion Q.V_subset_U).fst) ≫
            TopPair.Hom.fst (OpenNhdPair.inclMap h) =
          (TopCat.ofHom (ContinuousMap.inclusion P.subset_U) :
              TopCat.of ↥A ⟶ (TopPair.ofInclusion P.V_subset_U).fst) := by
        apply TopCat.ext
        intro x
        apply Subtype.ext
        exact OpenNhdPair.inclMap_fst_apply h ⟨x.1, Q.subset_U x.2⟩
      have hcomp :
          TopCat.singularCohomologyMap (R := ratMod) (k := ℚ) (M := ratMod)
              (TopPair.Hom.fst (OpenNhdPair.inclMap h)) q ≫
            TopCat.singularCohomologyMap (R := ratMod) (k := ℚ) (M := ratMod)
              (TopCat.ofHom (ContinuousMap.inclusion Q.subset_U) :
                TopCat.of ↥A ⟶ (TopPair.ofInclusion Q.V_subset_U).fst) q =
          TopCat.singularCohomologyMap (R := ratMod) (k := ℚ) (M := ratMod)
            (TopCat.ofHom (ContinuousMap.inclusion P.subset_U) :
              TopCat.of ↥A ⟶ (TopPair.ofInclusion P.V_subset_U).fst) q :=
        (TopCat.singularCohomologyMap_comp (R := ratMod) (k := ℚ) (M := ratMod)
            (X := TopCat.of ↥A) (Y := (TopPair.ofInclusion Q.V_subset_U).fst)
            (Z := (TopPair.ofInclusion P.V_subset_U).fst)
            (TopCat.ofHom (ContinuousMap.inclusion Q.subset_U))
            (TopPair.Hom.fst (OpenNhdPair.inclMap h)) q).symm.trans
          (congrArg (fun f ↦ TopCat.singularCohomologyMap (R := ratMod) (k := ℚ) (M := ratMod)
            f q) hmap)
      exact (Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ _) hnat).trans ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) hcomp))))

@[reassoc (attr := simp)]
lemma nbhdCohomologyι_comp_nbhdToSingularCohomology {X : TopCat.{0}} (A : Set X) (q : ℕ)
    (P : OpenNhdPair X A ∅) :
    nbhdCohomologyι q P ≫ nbhdToSingularCohomology A q =
      (TopPair.ofInclusion P.V_subset_U).singularCohomologyπ ratMod ℚ ratMod q ≫
        TopCat.singularCohomologyMap (TopCat.ofHom (ContinuousMap.inclusion P.subset_U)) q :=
  nbhdCohomologyι_desc _ _ P

/-- Naturality of `nbhdToSingularCohomology` under subset inclusions `A' ⊆ A`. -/
@[reassoc]
lemma nbhdCohomologyRes_comp_nbhdToSingularCohomology {X : TopCat.{0}} {A' A : Set X}
    (hsub : A' ⊆ A) (q : ℕ) :
    nbhdCohomologyRes hsub Set.Subset.rfl q ≫ nbhdToSingularCohomology A' q =
      nbhdToSingularCohomology A q ≫
        TopCat.singularCohomologyMap (TopCat.ofHom (ContinuousMap.inclusion hsub)) q := by
  apply nbhdCohomology_hom_ext
  intro P
  rw [nbhdCohomologyι_res_assoc, nbhdCohomologyι_comp_nbhdToSingularCohomology,
    nbhdCohomologyι_comp_nbhdToSingularCohomology_assoc]
  have hcomp :
      TopCat.singularCohomologyMap (R := ratMod) (k := ℚ) (M := ratMod)
          (TopCat.ofHom (ContinuousMap.inclusion P.subset_U)) q ≫
        TopCat.singularCohomologyMap (R := ratMod) (k := ℚ) (M := ratMod)
          (TopCat.ofHom (ContinuousMap.inclusion hsub)) q =
      TopCat.singularCohomologyMap (R := ratMod) (k := ℚ) (M := ratMod)
        (TopCat.ofHom (ContinuousMap.inclusion (hsub.trans P.subset_U))) q := by
    rw [← TopCat.singularCohomologyMap_comp]
    rfl
  exact ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) hcomp)).symm

private lemma isIso_nbhdToSingularCohomology_of_cofinal {X : TopCat.{0}} {A : Set X} {q : ℕ}
    (hcof : ∀ P : OpenNhdPair X A ∅, ∃ Q : OpenNhdPair X A ∅, P ≤ Q ∧
      IsIso (nbhdCohomologyι q Q ≫ nbhdToSingularCohomology A q)) :
    IsIso (nbhdToSingularCohomology A q) := by
  have hbij : Function.Bijective (nbhdToSingularCohomology A q).hom := by
    constructor
    · intro x₁ x₂ h
      have h0 : nbhdToSingularCohomology A q (x₁ - x₂) = 0 := by
        rw [map_sub, show nbhdToSingularCohomology A q x₁ = nbhdToSingularCohomology A q x₂ from h,
          sub_self]
      suffices x₁ - x₂ = 0 from sub_eq_zero.mp this
      obtain ⟨P, _, y, hy⟩ := exists_nbhdCohomologyι_eq (x₁ - x₂) ⊥
      obtain ⟨Q, hPQ, hQiso⟩ := hcof P
      let y' := TopPair.singularCohomologyMap (OpenNhdPair.inclMap hPQ) q y
      have hy' : nbhdCohomologyι q Q y' = x₁ - x₂ := by
        rw [← hy]
        exact ConcreteCategory.congr_hom (singularCohomologyMap_comp_nbhdCohomologyι q hPQ) y
      have hfy' : (nbhdCohomologyι q Q ≫ nbhdToSingularCohomology A q) y' = 0 := by
        change nbhdToSingularCohomology A q (nbhdCohomologyι q Q y') = 0
        rw [hy', h0]
      have hy'0 : y' = 0 := by
        have hinj : Function.Injective (nbhdCohomologyι q Q ≫ nbhdToSingularCohomology A q) :=
          (ConcreteCategory.bijective_of_isIso _).1
        exact hinj (by rw [hfy', map_zero])
      rw [← hy', hy'0, map_zero]
    · intro z
      obtain ⟨Q, _, hQiso⟩ := hcof ⊥
      let f := asIso (nbhdCohomologyι q Q ≫ nbhdToSingularCohomology A q)
      refine ⟨nbhdCohomologyι q Q (f.inv z), ?_⟩
      change (nbhdCohomologyι q Q ≫ nbhdToSingularCohomology A q) (f.inv z) = z
      exact ConcreteCategory.congr_hom f.inv_hom_id z
  let e := (LinearEquiv.ofBijective (nbhdToSingularCohomology A q).hom hbij).toModuleIso
  exact ⟨e.inv, e.hom_inv_id, e.inv_hom_id⟩

private lemma isSemialgebraic_closedCube {n : ℕ} (R : ℝ) :
    TauCeti.IsSemialgebraic (Set.pi Set.univ fun _ : Fin n ↦ Set.Icc (-R) R) := by
  have hEq : (Set.pi Set.univ fun _ : Fin n ↦ Set.Icc (-R) R) =
      ⋂ i : Fin n,
        ({x : Fin n → ℝ | 0 ≤ MvPolynomial.eval x (MvPolynomial.X i + MvPolynomial.C R)} ∩
          {x : Fin n → ℝ | 0 ≤ MvPolynomial.eval x (MvPolynomial.C R - MvPolynomial.X i)}) := by
    ext x
    simp only [Set.mem_univ_pi, Set.mem_Icc, Set.mem_iInter, Set.mem_inter_iff, Set.mem_ofPred,
      map_add, map_sub, MvPolynomial.eval_X, MvPolynomial.eval_C]
    constructor <;> intro h i <;> constructor <;> linarith [(h i).1, (h i).2]
  rw [hEq]
  exact TauCeti.IsSemialgebraic.iInter fun i ↦
    (TauCeti.isSemialgebraic_eval_nonneg _).inter (TauCeti.isSemialgebraic_eval_nonneg _)

private lemma exists_ndr_on_closedCube {n : ℕ} {A₀ : Set (Fin n → ℝ)}
    (hA₀comp : IsCompact A₀) (hsa : TauCeti.IsSemialgebraic A₀) :
    ∃ (R : ℝ), 0 < R ∧
      A₀ ⊆ (Set.pi Set.univ fun _ : Fin n ↦ Set.Ioo (-R) R) ∧
      Nonempty (AlgebraicGeometry.RegularNeighborhood.FiberPreservingNDR
        (Set.pi Set.univ fun _ : Fin n ↦ Set.Icc (-R) R)
        {x : (Set.pi Set.univ fun _ : Fin n ↦ Set.Icc (-R) R) | x.1 ∈ A₀}) := by
  classical
  obtain ⟨r, hr⟩ := hA₀comp.isBounded.subset_ball (0 : Fin n → ℝ)
  let R : ℝ := max r 1
  have hRpos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right r 1)
  let B : Set (Fin n → ℝ) := Set.pi Set.univ fun _ : Fin n ↦ Set.Icc (-R) R
  let Bopen : Set (Fin n → ℝ) := Set.pi Set.univ fun _ : Fin n ↦ Set.Ioo (-R) R
  have hBcomp : IsCompact B := isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hBsa : TauCeti.IsSemialgebraic B := isSemialgebraic_closedCube R
  have hA₀subBopen : A₀ ⊆ Bopen := by
    intro x hx i _
    have hdist : dist x 0 < r := hr hx
    have hnorm : ‖x i‖ < R := by
      have h1 : ‖x i‖ ≤ ‖x‖ := norm_le_pi_norm x i
      have h2 : ‖x‖ < r := by simpa [dist_zero_right] using hdist
      exact lt_of_le_of_lt h1 (lt_of_lt_of_le h2 (le_max_left r 1))
    rw [Real.norm_eq_abs, abs_lt] at hnorm
    exact hnorm
  open SemialgebraicTriangulation in
  obtain ⟨K, Φ, hKfin, hcompat⟩ :=
    exists_finite_simplicialComplex_homeomorph_of_isCompact_isSemialgebraic
      hBcomp hBsa (fun _ : Fin 1 ↦ A₀) (fun _ ↦ hsa)
  let H_B : Set B := {x : B | x.1 ∈ A₀}
  let H_K : Set K.space := Φ ⁻¹' H_B
  have hH_Bclosed : IsClosed H_B := hA₀comp.isClosed.preimage continuous_subtype_val
  have hH_Kclosed : IsClosed H_K := hH_Bclosed.preimage Φ.continuous
  have hH_Kcompat : ∀ s ∈ K.faces,
      ({x : K.space | x.1 ∈ intrinsicInterior ℝ (convexHull ℝ (s : Set (Fin n → ℝ)))} ⊆ H_K) ∨
      Disjoint {x : K.space | x.1 ∈ intrinsicInterior ℝ (convexHull ℝ (s : Set (Fin n → ℝ)))}
        H_K := by
    intro s hs
    rcases hcompat 0 s hs with hsub | hdisj
    · left
      intro x hx
      exact hsub ⟨Φ x, ⟨x, hx, rfl⟩, rfl⟩
    · right
      rw [Set.disjoint_left]
      intro x hx hxH
      exact (Set.disjoint_left.mp hdisj) ⟨Φ x, ⟨x, hx, rfl⟩, rfl⟩ hxH
  obtain ⟨d₀⟩ :=
    AlgebraicGeometry.RegularNeighborhood.exists_fiberPreservingNDR_of_finite_simplicialComplex
      K hKfin H_K hH_Kclosed hH_Kcompat
  exact ⟨R, hRpos, hA₀subBopen, ⟨d₀.transport Φ (Φ.image_preimage H_B)⟩⟩

private lemma exists_sublevel_subset_open {n : ℕ} {R : ℝ} {A₀ W : Set (Fin n → ℝ)}
    (d : AlgebraicGeometry.RegularNeighborhood.FiberPreservingNDR
      (Set.pi Set.univ fun _ : Fin n ↦ Set.Icc (-R) R)
      {x : (Set.pi Set.univ fun _ : Fin n ↦ Set.Icc (-R) R) | x.1 ∈ A₀})
    (hWopen : IsOpen W) (hA₀subW : A₀ ⊆ W)
    (hWsubBopen : W ⊆ Set.pi Set.univ fun _ : Fin n ↦ Set.Ioo (-R) R) :
    ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧ Subtype.val '' d.sublevel c ⊆ W ∧
      IsOpen (Subtype.val '' d.sublevel c) := by
  let B : Set (Fin n → ℝ) := Set.pi Set.univ fun _ : Fin n ↦ Set.Icc (-R) R
  let Bopen : Set (Fin n → ℝ) := Set.pi Set.univ fun _ : Fin n ↦ Set.Ioo (-R) R
  have hBcomp : IsCompact B := isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hBopen_open : IsOpen Bopen := isOpen_set_pi Set.finite_univ fun _ _ ↦ isOpen_Ioo
  have hBopen_sub : Bopen ⊆ B := fun _ hx i hi ↦ Set.Ioo_subset_Icc_self (hx i hi)
  let Kout : Set B := {x : B | x.1 ∉ W}
  have hKout_closed : IsClosed Kout := (hWopen.preimage continuous_subtype_val).isClosed_compl
  have : CompactSpace B := isCompact_iff_compactSpace.mp hBcomp
  have hKout_comp : IsCompact Kout := hKout_closed.isCompact
  have hc_exists : ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧ Subtype.val '' d.sublevel c ⊆ W := by
    by_cases hne : Kout.Nonempty
    · obtain ⟨x₀, hx₀K, hx₀min⟩ :=
        hKout_comp.exists_isMinOn hne (continuous_subtype_val.comp d.s.continuous).continuousOn
      have hx₀pos : 0 < (d.s x₀ : ℝ) := by
        have hne0 : d.s x₀ ≠ 0 := by
          intro h0
          have hx₀H : x₀ ∈ {x : B | x.1 ∈ A₀} := (d.s_eq_zero_iff x₀).mp h0
          exact hx₀K (hA₀subW hx₀H)
        exact lt_of_le_of_ne (d.s x₀).2.1 (fun h ↦ hne0 (Subtype.ext h.symm))
      refine ⟨min (d.s x₀ : ℝ) 1, lt_min hx₀pos zero_lt_one, min_le_right _ _, ?_⟩
      rintro _ ⟨x, hx, rfl⟩
      by_contra hxW
      have hle : (d.s x₀ : ℝ) ≤ (d.s x : ℝ) := hx₀min hxW
      have hlt : (d.s x : ℝ) < min (d.s x₀ : ℝ) 1 := (d.mem_sublevel _ x).mp hx
      linarith [min_le_left (d.s x₀ : ℝ) 1]
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      refine ⟨1, zero_lt_one, le_rfl, ?_⟩
      rintro _ ⟨x, _, rfl⟩
      by_contra hxW
      have : x ∈ Kout := hxW
      rw [hne] at this
      exact this
  obtain ⟨c, hc0, hc1, hsubW⟩ := hc_exists
  have hsubBopen : Subtype.val '' d.sublevel c ⊆ Bopen := hsubW.trans hWsubBopen
  have hopen_sub : IsOpen (Subtype.val '' d.sublevel c) := by
    obtain ⟨V, hVopen, hVeq⟩ := isOpen_induced_iff.mp (d.isOpen_sublevel c)
    have hEq : Subtype.val '' d.sublevel c = V ∩ Bopen := by
      ext y
      constructor
      · rintro ⟨x, hx, rfl⟩
        have hxV : x.1 ∈ V := by rwa [← hVeq] at hx
        exact ⟨hxV, hsubBopen ⟨x, hx, rfl⟩⟩
      · rintro ⟨hyV, hyBopen⟩
        refine ⟨⟨y, hBopen_sub hyBopen⟩, ?_, rfl⟩
        rw [← hVeq]
        exact hyV
    rw [hEq]
    exact hVopen.inter hBopen_open
  exact ⟨c, hc0, hc1, hsubW, hopen_sub⟩

private lemma isIso_singularCohomologyMap_of_ndr_sublevel {n : ℕ} {B : Set (Fin n → ℝ)}
    {A : Set (EuclideanSpace ℝ (Fin n))} (hA₀subB : WithLp.toLp 2 ⁻¹' A ⊆ B)
    (d : AlgebraicGeometry.RegularNeighborhood.FiberPreservingNDR B
      {x : B | x.1 ∈ WithLp.toLp 2 ⁻¹' A})
    {c : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1)
    {Uc : Set (EuclideanSpace ℝ (Fin n))}
    (hUc_eq : Uc = (EuclideanSpace.equiv (Fin n) ℝ).symm.toHomeomorph ''
      (Subtype.val '' d.sublevel c))
    (hA_sub_Uc : A ⊆ Uc) (q : ℕ) :
    IsIso (TopCat.singularCohomologyMap (R := ratMod) (k := ℚ) (M := ratMod)
      (TopCat.ofHom (ContinuousMap.inclusion hA_sub_Uc)) q) := by
  let eLp : (Fin n → ℝ) ≃ₜ EuclideanSpace ℝ (Fin n) :=
    (EuclideanSpace.equiv (Fin n) ℝ).symm.toHomeomorph
  have heLp_apply : ∀ x, eLp x = WithLp.toLp 2 x := fun _ ↦ rfl
  let H_B : Set B := {x : B | x.1 ∈ WithLp.toLp 2 ⁻¹' A}
  have hmem : ∀ y : ↥A, eLp.symm y.1 ∈ WithLp.toLp 2 ⁻¹' A := fun y ↦ by
    change WithLp.toLp 2 (eLp.symm y.1) ∈ A
    rw [← heLp_apply, eLp.apply_symm_apply]
    exact y.2
  let eH : H_B ≃ₜ ↥A :=
    { toFun := fun x ↦ ⟨eLp x.1.1, x.2⟩
      invFun := fun y ↦ ⟨⟨eLp.symm y.1, hA₀subB (hmem y)⟩, hmem y⟩
      left_inv := fun x ↦ Subtype.ext (Subtype.ext (eLp.symm_apply_apply x.1.1))
      right_inv := fun y ↦ Subtype.ext (eLp.apply_symm_apply y.1)
      continuous_toFun := (eLp.continuous.comp
        (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _
      continuous_invFun :=
        ((eLp.symm.continuous.comp continuous_subtype_val).subtype_mk _).subtype_mk _ }
  let eU : d.sublevel c ≃ₜ ↥Uc :=
    { toFun := fun x ↦ ⟨eLp x.1.1, by rw [hUc_eq]; exact ⟨x.1.1, ⟨x.1, x.2, rfl⟩, rfl⟩⟩
      invFun := fun y ↦
        ⟨⟨eLp.symm y.1, by
            have hy : y.1 ∈ eLp '' (Subtype.val '' d.sublevel c) := hUc_eq ▸ y.2
            rcases hy with ⟨z, ⟨w, hw, rfl⟩, hzy⟩
            have hzw : eLp.symm y.1 = w.1 := by rw [← hzy, eLp.symm_apply_apply]
            rw [hzw]
            exact w.2⟩,
          by
            have hy : y.1 ∈ eLp '' (Subtype.val '' d.sublevel c) := hUc_eq ▸ y.2
            rcases hy with ⟨z, ⟨w, hw, rfl⟩, hzy⟩
            have hzw : eLp.symm y.1 = w.1 := by rw [← hzy, eLp.symm_apply_apply]
            have hEq : (⟨eLp.symm y.1, by rw [hzw]; exact w.2⟩ : B) = w := Subtype.ext hzw
            rwa [hEq]⟩
      left_inv := fun x ↦ Subtype.ext (Subtype.ext (eLp.symm_apply_apply x.1.1))
      right_inv := fun y ↦ Subtype.ext (eLp.apply_symm_apply y.1)
      continuous_toFun := continuous_induced_rng.mpr
        (eLp.continuous.comp (continuous_subtype_val.comp continuous_subtype_val))
      continuous_invFun := continuous_induced_rng.mpr
        (continuous_induced_rng.mpr (eLp.symm.continuous.comp continuous_subtype_val)) }
  have hcomm :
      TopCat.ofHom (ContinuousMap.inclusion hA_sub_Uc) =
        TopCat.ofHom eH.symm.toHomotopyEquiv.toFun ≫
          TopCat.ofHom (d.inclSublevel hc0) ≫ TopCat.ofHom eU.toHomotopyEquiv.toFun := by
    apply TopCat.ext
    intro y
    apply Subtype.ext
    change y.1 = eLp (d.inclSublevel hc0 (eH.symm y)).1.1
    rw [d.coe_inclSublevel hc0]
    exact (eLp.apply_symm_apply y.1).symm
  rw [hcomm, TopCat.singularCohomologyMap_comp, TopCat.singularCohomologyMap_comp]
  have : IsIso (TopCat.singularCohomologyMap (R := ratMod) (k := ℚ) (M := ratMod)
      (TopCat.ofHom eU.toHomotopyEquiv.toFun) q) :=
    eU.toHomotopyEquiv.isIso_singularCohomologyMap ratMod ℚ ratMod q
  have : IsIso (TopCat.singularCohomologyMap (R := ratMod) (k := ℚ) (M := ratMod)
      (TopCat.ofHom (d.inclSublevel hc0)) q) :=
    d.isIso_singularCohomologyMap_sublevel ratMod ℚ ratMod hc0 hc1 q
  have : IsIso (TopCat.singularCohomologyMap (R := ratMod) (k := ℚ) (M := ratMod)
      (TopCat.ofHom eH.symm.toHomotopyEquiv.toFun) q) :=
    eH.symm.toHomotopyEquiv.isIso_singularCohomologyMap ratMod ℚ ratMod q
  exact IsIso.comp_isIso

/-- For any compact semialgebraic subset `A ⊆ EuclideanSpace ℝ (Fin n)`, the restriction map
`ℋ^q(ℝⁿ; A, ∅) ⟶ H^q(A; ℚ)` is an isomorphism in every degree `q`. -/
theorem isIso_nbhdToSingularCohomology {n : ℕ} {A : Set (EuclideanSpace ℝ (Fin n))}
    (hcomp : IsCompact A) (hsa : TauCeti.IsSemialgebraic (WithLp.toLp 2 ⁻¹' A)) (q : ℕ) :
    IsIso (nbhdToSingularCohomology (X := TopCat.of (EuclideanSpace ℝ (Fin n))) A q) := by
  let eLp : (Fin n → ℝ) ≃ₜ EuclideanSpace ℝ (Fin n) :=
    (EuclideanSpace.equiv (Fin n) ℝ).symm.toHomeomorph
  have heLp_apply : ∀ x, eLp x = WithLp.toLp 2 x := fun _ ↦ rfl
  have hA₀comp : IsCompact (WithLp.toLp 2 ⁻¹' A) := eLp.isCompact_preimage.mpr hcomp
  obtain ⟨R, _, hA₀subBopen, ⟨d⟩⟩ := exists_ndr_on_closedCube hA₀comp hsa
  let Bopen : Set (Fin n → ℝ) := Set.pi Set.univ fun _ : Fin n ↦ Set.Ioo (-R) R
  have hBopen_open : IsOpen Bopen := isOpen_set_pi Set.finite_univ fun _ _ ↦ isOpen_Ioo
  have hA₀subB : WithLp.toLp 2 ⁻¹' A ⊆ Set.pi Set.univ fun _ : Fin n ↦ Set.Icc (-R) R :=
    hA₀subBopen.trans (fun _ hx i hi ↦ Set.Ioo_subset_Icc_self (hx i hi))
  refine isIso_nbhdToSingularCohomology_of_cofinal fun P ↦ ?_
  let W : Set (Fin n → ℝ) := (eLp ⁻¹' P.U) ∩ Bopen
  have hWopen : IsOpen W := (P.isOpen_U.preimage eLp.continuous).inter hBopen_open
  have hA₀subW : WithLp.toLp 2 ⁻¹' A ⊆ W := fun x hx ↦ ⟨P.subset_U hx, hA₀subBopen hx⟩
  obtain ⟨c, hc0, hc1, hsubW, hopen_sub⟩ :=
    exists_sublevel_subset_open d hWopen hA₀subW Set.inter_subset_right
  let Uc : Set (EuclideanSpace ℝ (Fin n)) := eLp '' (Subtype.val '' d.sublevel c)
  have hUc_open : IsOpen Uc := eLp.isOpenMap _ hopen_sub
  have hA_sub_Uc : A ⊆ Uc := by
    intro y hy
    have hy₀ : eLp.symm y ∈ WithLp.toLp 2 ⁻¹' A := by
      change WithLp.toLp 2 (eLp.symm y) ∈ A
      rw [← heLp_apply, eLp.apply_symm_apply]
      exact hy
    refine ⟨eLp.symm y, ⟨⟨eLp.symm y, hA₀subB hy₀⟩, d.subset_sublevel hc0 hy₀, rfl⟩,
      eLp.apply_symm_apply y⟩
  have hUc_sub_PU : Uc ⊆ P.U := by
    rintro _ ⟨x, hx, rfl⟩
    exact (hsubW.trans Set.inter_subset_left) hx
  let Q : OpenNhdPair (TopCat.of (EuclideanSpace ℝ (Fin n))) A ∅ :=
    ⟨Uc, ∅, hUc_open, isOpen_empty, hA_sub_Uc, Set.Subset.rfl, Set.empty_subset _⟩
  refine ⟨Q, ⟨hUc_sub_PU, Set.empty_subset _⟩, ?_⟩
  rw [nbhdCohomologyι_comp_nbhdToSingularCohomology]
  have : IsEmpty (TopPair.ofInclusion Q.V_subset_U).snd := by
    change IsEmpty ↥(∅ : Set (EuclideanSpace ℝ (Fin n)))
    infer_instance
  have hπ : IsIso ((TopPair.ofInclusion Q.V_subset_U).singularCohomologyπ ratMod ℚ ratMod q) :=
    inferInstance
  have hincl : IsIso (TopCat.singularCohomologyMap (R := ratMod) (k := ℚ) (M := ratMod)
      (TopCat.ofHom (ContinuousMap.inclusion hA_sub_Uc)) q) :=
    isIso_singularCohomologyMap_of_ndr_sublevel hA₀subB d hc0 hc1 rfl hA_sub_Uc q
  exact @IsIso.comp_isIso _ _ _ _ _ _ _ hπ hincl

/-- Stereographic inclusion maps any subset `A ⊆ E` into its sphere compactification
`closedCompactify E A`. -/
lemma mapsTo_stereoIncl_closedCompactify {E : Type 0} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (A : Set E) :
    Set.MapsTo (stereoIncl E) A (closedCompactify E A) :=
  fun _ hx ↦ (mem_closedCompactify E).mpr (Or.inl (Set.mem_image_of_mem _ hx))

private lemma isIso_nbhdCohomologyMap_stereoIncl_closedCompactify {E : Type 0}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A : Set E} (hcomp : IsCompact A) (q : ℕ) :
    IsIso (nbhdCohomologyMap (stereoIncl E) (mapsTo_stereoIncl_closedCompactify A)
      (Set.mapsTo_empty _ ({sphereInfty E} : Set (SphereComp E))) q) := by
  have hclA : IsClosed (stereoIncl E '' A) :=
    (hcomp.image (stereoIncl E).hom.continuous).isClosed
  have hdisj : stereoIncl E '' A ∩ {sphereInfty E} ⊆ (∅ : Set (SphereComp E)) := by
    rintro _ ⟨⟨x, _, rfl⟩, hinf⟩
    exact stereoIncl_ne_infty E x hinf
  have hexc : IsIso (nbhdCohomologyRes (X := TopCat.of (SphereComp E))
      (A := stereoIncl E '' A) (B := ∅)
      (A' := stereoIncl E '' A ∪ {sphereInfty E}) (B' := ∅ ∪ {sphereInfty E})
      Set.subset_union_left Set.subset_union_left q) :=
    isIso_nbhdCohomologyMap_excision hclA isClosed_empty isClosed_singleton
      (Set.empty_subset _) hdisj q
  have hcl_eq : closedCompactify E A = stereoIncl E '' A ∪ {sphereInfty E} := by
    ext p
    simp only [mem_closedCompactify, Set.mem_union, Set.mem_singleton_iff]
  have hres_iso : IsIso (nbhdCohomologyRes (X := TopCat.of (SphereComp E))
      (A := stereoIncl E '' A) (B := stereoIncl E '' ∅)
      (A' := closedCompactify E A) (B' := {sphereInfty E})
      (by rw [hcl_eq]; exact Set.subset_union_left)
      (by simp) q) := by
    have heq1 : nbhdCohomologyRes (X := TopCat.of (SphereComp E))
        (A := stereoIncl E '' A) (B := stereoIncl E '' ∅)
        (A' := closedCompactify E A) (B' := {sphereInfty E})
        (by rw [hcl_eq]; exact Set.subset_union_left) (by simp) q =
        nbhdCohomologyRes hcl_eq.ge (Set.empty_union _).le q ≫
          nbhdCohomologyRes (X := TopCat.of (SphereComp E))
            (A := stereoIncl E '' A) (B := ∅)
            (A' := stereoIncl E '' A ∪ {sphereInfty E}) (B' := ∅ ∪ {sphereInfty E})
            Set.subset_union_left Set.subset_union_left q ≫
          nbhdCohomologyRes Set.Subset.rfl (Set.image_empty (stereoIncl E)).le q := by
      rw [nbhdCohomologyRes_comp, nbhdCohomologyRes_comp]
    rw [heq1]
    have : IsIso (nbhdCohomologyRes (X := TopCat.of (SphereComp E))
        hcl_eq.ge (Set.empty_union {sphereInfty E}).le q) :=
      ⟨nbhdCohomologyRes hcl_eq.le (Set.empty_union _).ge q,
        by rw [nbhdCohomologyRes_comp, nbhdCohomologyRes_self],
        by rw [nbhdCohomologyRes_comp, nbhdCohomologyRes_self]⟩
    have : IsIso (nbhdCohomologyRes (X := TopCat.of (SphereComp E))
        (A := stereoIncl E '' A) (A' := stereoIncl E '' A)
        Set.Subset.rfl (Set.image_empty (stereoIncl E)).le q) :=
      ⟨nbhdCohomologyRes Set.Subset.rfl (Set.image_empty (stereoIncl E)).ge q,
        by rw [nbhdCohomologyRes_comp, nbhdCohomologyRes_self],
        by rw [nbhdCohomologyRes_comp, nbhdCohomologyRes_self]⟩
    exact IsIso.comp_isIso
  have hopen : IsIso (nbhdCohomologyMap (stereoIncl E) (Set.mapsTo_image (stereoIncl E) A)
      (Set.mapsTo_image (stereoIncl E) ∅) q) :=
    isIso_nbhdCohomologyMap_of_isOpenEmbedding (stereoIncl E) (isOpenEmbedding_stereoIncl E) q
  have hfac : nbhdCohomologyMap (stereoIncl E) (mapsTo_stereoIncl_closedCompactify A)
      (Set.mapsTo_empty _ ({sphereInfty E} : Set (SphereComp E))) q =
      nbhdCohomologyRes (X := TopCat.of (SphereComp E))
        (A := stereoIncl E '' A) (B := stereoIncl E '' ∅)
        (A' := closedCompactify E A) (B' := {sphereInfty E})
        (by rw [hcl_eq]; exact Set.subset_union_left) (by simp) q ≫
      nbhdCohomologyMap (stereoIncl E) (Set.mapsTo_image (stereoIncl E) A)
        (Set.mapsTo_image (stereoIncl E) ∅) q :=
    (nbhdCohomologyRes_comp_map _ _ _ _ _ q).symm
  rw [hfac]
  exact IsIso.comp_isIso

/-- Canonical isomorphism `ℋ^q(SphereComp ℝⁿ; closedCompactify A, {∞}) ≅ H^q(A; ℚ)` for a
compact semialgebraic subset `A ⊆ EuclideanSpace ℝ (Fin n)`. -/
def closedCompactifyNbhdToSingularIso {n : ℕ} {A : Set (EuclideanSpace ℝ (Fin n))}
    (hcomp : IsCompact A) (hsa : TauCeti.IsSemialgebraic (WithLp.toLp 2 ⁻¹' A)) (q : ℕ) :
    nbhdCohomology (TopCat.of (SphereComp (EuclideanSpace ℝ (Fin n))))
        (closedCompactify (EuclideanSpace ℝ (Fin n)) A)
        {sphereInfty (EuclideanSpace ℝ (Fin n))} q ≅
      (TopCat.of ↥A).singularCohomology ratMod ℚ ratMod q :=
  have := isIso_nbhdCohomologyMap_stereoIncl_closedCompactify hcomp q
  have := isIso_nbhdToSingularCohomology hcomp hsa q
  asIso (nbhdCohomologyMap (stereoIncl (EuclideanSpace ℝ (Fin n)))
      (mapsTo_stereoIncl_closedCompactify A)
      (Set.mapsTo_empty _ ({sphereInfty (EuclideanSpace ℝ (Fin n))} :
        Set (SphereComp (EuclideanSpace ℝ (Fin n))))) q ≫
    nbhdToSingularCohomology (X := TopCat.of (EuclideanSpace ℝ (Fin n))) A q)

lemma closedCompactifyNbhdToSingularIso_hom {n : ℕ} {A : Set (EuclideanSpace ℝ (Fin n))}
    (hcomp : IsCompact A) (hsa : TauCeti.IsSemialgebraic (WithLp.toLp 2 ⁻¹' A)) (q : ℕ) :
    (closedCompactifyNbhdToSingularIso hcomp hsa q).hom =
      nbhdCohomologyMap (stereoIncl (EuclideanSpace ℝ (Fin n)))
        (mapsTo_stereoIncl_closedCompactify A)
        (Set.mapsTo_empty _ ({sphereInfty (EuclideanSpace ℝ (Fin n))} :
          Set (SphereComp (EuclideanSpace ℝ (Fin n))))) q ≫
      nbhdToSingularCohomology (X := TopCat.of (EuclideanSpace ℝ (Fin n))) A q := by
  simp [closedCompactifyNbhdToSingularIso]

/-- Naturality of `closedCompactifyNbhdToSingularIso` under subset inclusions `A' ⊆ A`. -/
@[reassoc]
theorem closedCompactifyNbhdToSingularIso_hom_naturality {n : ℕ}
    {A' A : Set (EuclideanSpace ℝ (Fin n))}
    (hcompA' : IsCompact A') (hsaA' : TauCeti.IsSemialgebraic (WithLp.toLp 2 ⁻¹' A'))
    (hcompA : IsCompact A) (hsaA : TauCeti.IsSemialgebraic (WithLp.toLp 2 ⁻¹' A))
    (hsub : A' ⊆ A) (q : ℕ) :
    nbhdCohomologyRes (closedCompactify_mono (EuclideanSpace ℝ (Fin n)) hsub) Set.Subset.rfl q ≫
        (closedCompactifyNbhdToSingularIso hcompA' hsaA' q).hom =
      (closedCompactifyNbhdToSingularIso hcompA hsaA q).hom ≫
        TopCat.singularCohomologyMap (TopCat.ofHom (ContinuousMap.inclusion hsub)) q := by
  rw [closedCompactifyNbhdToSingularIso_hom, closedCompactifyNbhdToSingularIso_hom,
    ← Category.assoc, nbhdCohomologyRes_comp_map,
    ← nbhdCohomologyMap_comp_res _ (mapsTo_stereoIncl_closedCompactify A)
      (Set.mapsTo_empty _ ({sphereInfty (EuclideanSpace ℝ (Fin n))} :
        Set (SphereComp (EuclideanSpace ℝ (Fin n))))) hsub Set.Subset.rfl q,
    Category.assoc, nbhdCohomologyRes_comp_nbhdToSingularCohomology, Category.assoc]

end NbhdToSingular

/-! ### 3. Finiteness and Natural Semialgebraic Alexander Duality -/

section SemialgebraicAlexander

/-- The complement of a semialgebraic subset of `EuclideanSpace ℝ (Fin n)` has finitely many
connected components. -/
theorem finite_connectedComponents_compl_of_isSemialgebraic {n : ℕ}
    {A : Set (EuclideanSpace ℝ (Fin n))} (hsa : TauCeti.IsSemialgebraic (WithLp.toLp 2 ⁻¹' A)) :
    Finite (ConnectedComponents ↥Aᶜ) := by
  let s : Set (Fin n → ℝ) := (WithLp.toLp 2 ⁻¹' A)ᶜ
  have hs : TauCeti.IsSemialgebraic s := hsa.compl
  have hfin_img : (connectedComponentIn s '' s).Finite := hs.finite_image_connectedComponentIn
  have hfin_s : Finite (ConnectedComponents ↥s) := by
    have : Finite ↥(connectedComponentIn s '' s) := hfin_img.to_subtype
    refine Finite.of_injective
      (fun c : ConnectedComponents ↥s ↦ (⟨c.carrierIn, ?_⟩ : ↥(connectedComponentIn s '' s))) ?_
    · obtain ⟨x, hx⟩ := c.carrierIn_nonempty
      exact ⟨x, c.carrierIn_subset hx, (c.carrierIn_eq_connectedComponentIn hx).symm⟩
    · intro c₁ c₂ h
      exact ConnectedComponents.carrierIn_injective (congrArg Subtype.val h)
  let eLp : (Fin n → ℝ) ≃ₜ EuclideanSpace ℝ (Fin n) :=
    (EuclideanSpace.equiv (Fin n) ℝ).symm.toHomeomorph
  let eCompl : ↥s ≃ₜ ↥Aᶜ :=
    { toFun := fun x ↦ ⟨eLp x.1, x.2⟩
      invFun := fun y ↦ ⟨eLp.symm y.1, y.2⟩
      left_inv := fun x ↦ Subtype.ext (eLp.symm_apply_apply x.1)
      right_inv := fun y ↦ Subtype.ext (eLp.apply_symm_apply y.1)
      continuous_toFun := (eLp.continuous.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (eLp.symm.continuous.comp continuous_subtype_val).subtype_mk _ }
  let f : ConnectedComponents ↥s → ConnectedComponents ↥Aᶜ :=
    Quotient.lift (fun x : ↥s ↦ ConnectedComponents.mk (eCompl x))
      (fun x y (h : connectedComponent x = connectedComponent y) ↦ by
        apply Quotient.sound
        change connectedComponent (eCompl x) = connectedComponent (eCompl y)
        rw [← eCompl.image_connectedComponent x, ← eCompl.image_connectedComponent y, h])
  have hsurj : Function.Surjective f := by
    intro c
    induction c using Quotient.ind with
    | _ y =>
      refine ⟨ConnectedComponents.mk (eCompl.symm y), ?_⟩
      change ConnectedComponents.mk (eCompl (eCompl.symm y)) = ConnectedComponents.mk y
      rw [eCompl.apply_symm_apply]
  exact Finite.of_surjective f hsurj

/-- For a compact semialgebraic subset `A ⊆ EuclideanSpace ℝ (Fin n)`, the reduced 0th rational
singular homology of its complement `Aᶜ` is finite-dimensional. -/
theorem finiteDimensional_reducedSingularHomology_zero_compl {n : ℕ}
    {A : Set (EuclideanSpace ℝ (Fin n))} (hcomp : IsCompact A)
    (hsa : TauCeti.IsSemialgebraic (WithLp.toLp 2 ⁻¹' A)) :
    FiniteDimensional ℚ
      ((TauCeti.reducedSingularHomologyFunctor ratMod 0).obj (TopCat.of ↥Aᶜ)) := by
  by_cases hne : Nonempty ↥Aᶜ
  · obtain ⟨x⟩ := hne
    have : LocallyPathConnectedSpace ↥Aᶜ :=
      hcomp.isClosed.isOpen_compl.locallyPathConnectedSpace
    have : Finite (ConnectedComponents ↥Aᶜ) :=
      finite_connectedComponents_compl_of_isSemialgebraic hsa
    have : Finite (ZerothHomotopy ↥Aᶜ) :=
      Finite.of_equiv (ConnectedComponents ↥Aᶜ) connectedComponentsEquivZerothHomotopy
    have hrank :
        Module.rank ℚ ((TauCeti.reducedSingularHomologyFunctor ratMod 0).obj (TopCat.of ↥Aᶜ)) =
          Cardinal.mk {c : ZerothHomotopy ↥Aᶜ // c ≠ ZerothHomotopy.mk x} :=
      TauCeti.rank_reducedSingularHomologyFunctor_zero (K := ℚ) (X := TopCat.of ↥Aᶜ) x
    exact Module.rank_lt_aleph0_iff.mp (by rw [hrank]; exact Cardinal.lt_aleph0_of_finite _)
  · rw [not_nonempty_iff] at hne
    have : Subsingleton ((TauCeti.reducedSingularHomologyFunctor ratMod 0).obj (TopCat.of ↥Aᶜ)) :=
      ModuleCat.subsingleton_of_isZero
        (TauCeti.isZero_reducedSingularHomologyFunctor_of_isEmpty ratMod (TopCat.of ↥Aᶜ) 0)
    infer_instance

private lemma reducedAlexanderDualityIsoOfAdd_hom_naturality
    {E : Type 0} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {U' U : Set E} (hU' : IsOpen U') (hU : IsOpen U) (hU'U : U' ⊆ U)
    {p q : ℕ} (hpq : (p + 1) + q = Module.finrank ℝ E) :
    (reducedAlexanderDualityIsoOfAdd hU' hpq).hom ≫
        (TauCeti.reducedSingularHomologyFunctor ratMod q).map
          (TopCat.ofHom (ContinuousMap.inclusion hU'U)) =
      nbhdCohomologyRes (closedCompactify_mono E (Set.compl_subset_compl.2 hU'U))
          Set.Subset.rfl p ≫
        (reducedAlexanderDualityIsoOfAdd hU hpq).hom := by
  have hq : q = Module.finrank ℝ E - p - 1 := by omega
  subst hq
  exact reducedAlexanderDualityIso_hom_naturality hU' hU hU'U (by omega)

private def complComplNbhdIso {E : Type 0} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : Set E) (p : ℕ) :
    nbhdCohomology (TopCat.of (SphereComp E)) (closedCompactify E A) {sphereInfty E} p ≅
      nbhdCohomology (TopCat.of (SphereComp E)) (closedCompactify E Aᶜᶜ) {sphereInfty E} p :=
  { hom := nbhdCohomologyRes (closedCompactify_mono E (compl_compl A).le) Set.Subset.rfl p
    inv := nbhdCohomologyRes (closedCompactify_mono E (compl_compl A).ge) Set.Subset.rfl p
    hom_inv_id := by rw [nbhdCohomologyRes_comp, nbhdCohomologyRes_self]
    inv_hom_id := by rw [nbhdCohomologyRes_comp, nbhdCohomologyRes_self] }

private def dualAlexanderIso {n : ℕ} (hn : 1 ≤ n) {A : Set (EuclideanSpace ℝ (Fin n))}
    (hcomp : IsCompact A) (hsa : TauCeti.IsSemialgebraic (WithLp.toLp 2 ⁻¹' A)) :
    (TauCeti.reducedSingularHomologyFunctor ratMod 0).obj (TopCat.of ↥Aᶜ) ≅
      ModuleCat.of ℚ (Module.Dual ℚ
        (((singularHomologyFunctor (ModuleCat.{0} ℚ) (n - 1)).obj ratMod).obj (TopCat.of ↥A))) :=
  have hp0 : ((n - 1) + 1) + 0 = Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) := by
    simpa [finrank_euclideanSpace_fin] using (by omega : (n - 1) + 1 + 0 = n)
  ((complComplNbhdIso A (n - 1)) ≪≫
    reducedAlexanderDualityIsoOfAdd hcomp.isClosed.isOpen_compl hp0).symm ≪≫
    closedCompactifyNbhdToSingularIso hcomp hsa (n - 1) ≪≫
    (TopCat.singularCohomologyDualEquiv (k := ℚ) (X := TopCat.of ↥A) (n - 1)).toModuleIso

private lemma dualAlexanderIso_hom_naturality {n : ℕ} (hn : 1 ≤ n)
    {A' A : Set (EuclideanSpace ℝ (Fin n))}
    (hcompA' : IsCompact A') (hsaA' : TauCeti.IsSemialgebraic (WithLp.toLp 2 ⁻¹' A'))
    (hcompA : IsCompact A) (hsaA : TauCeti.IsSemialgebraic (WithLp.toLp 2 ⁻¹' A))
    (hsub : A' ⊆ A) :
    ((TauCeti.reducedSingularHomologyFunctor ratMod 0).map
          (TopCat.ofHom (ContinuousMap.inclusion (Set.compl_subset_compl.mpr hsub)))) ≫
        (dualAlexanderIso hn hcompA' hsaA').hom =
      (dualAlexanderIso hn hcompA hsaA).hom ≫
        ModuleCat.ofHom (Module.Dual.transpose
          ((((singularHomologyFunctor (ModuleCat.{0} ℚ) (n - 1)).obj ratMod).map
            (TopCat.ofHom (ContinuousMap.inclusion hsub))).hom)) := by
  have hp0 : ((n - 1) + 1) + 0 = Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) := by
    simpa [finrank_euclideanSpace_fin] using (by omega : (n - 1) + 1 + 0 = n)
  let rA := complComplNbhdIso A (n - 1) ≪≫
    reducedAlexanderDualityIsoOfAdd hcompA.isClosed.isOpen_compl hp0
  let rA' := complComplNbhdIso A' (n - 1) ≪≫
    reducedAlexanderDualityIsoOfAdd hcompA'.isClosed.isOpen_compl hp0
  have hr_nat :
      rA.hom ≫ (TauCeti.reducedSingularHomologyFunctor ratMod 0).map
          (TopCat.ofHom (ContinuousMap.inclusion (Set.compl_subset_compl.mpr hsub))) =
        nbhdCohomologyRes (closedCompactify_mono (EuclideanSpace ℝ (Fin n)) hsub)
            Set.Subset.rfl (n - 1) ≫ rA'.hom := by
    dsimp [rA, rA', complComplNbhdIso]
    rw [Category.assoc,
      reducedAlexanderDualityIsoOfAdd_hom_naturality hcompA.isClosed.isOpen_compl
        hcompA'.isClosed.isOpen_compl (Set.compl_subset_compl.mpr hsub) hp0,
      ← Category.assoc, ← Category.assoc, nbhdCohomologyRes_comp, nbhdCohomologyRes_comp]
  have hr_inv_nat :
      ((TauCeti.reducedSingularHomologyFunctor ratMod 0).map
          (TopCat.ofHom (ContinuousMap.inclusion (Set.compl_subset_compl.mpr hsub)))) ≫ rA'.inv =
        rA.inv ≫ nbhdCohomologyRes (closedCompactify_mono (EuclideanSpace ℝ (Fin n)) hsub)
          Set.Subset.rfl (n - 1) := by
    rw [Iso.comp_inv_eq, Category.assoc, ← hr_nat, Iso.inv_hom_id_assoc]
  have huct_nat :
      TopCat.singularCohomologyMap (R := ratMod) (k := ℚ) (M := ratMod)
          (TopCat.ofHom (ContinuousMap.inclusion hsub)) (n - 1) ≫
        (TopCat.singularCohomologyDualEquiv (k := ℚ) (X := TopCat.of ↥A') (n - 1)).toModuleIso.hom =
      (TopCat.singularCohomologyDualEquiv (k := ℚ) (X := TopCat.of ↥A) (n - 1)).toModuleIso.hom ≫
        ModuleCat.ofHom (Module.Dual.transpose
          ((((singularHomologyFunctor (ModuleCat.{0} ℚ) (n - 1)).obj ratMod).map
            (TopCat.ofHom (ContinuousMap.inclusion hsub))).hom)) := by
    ext α x
    exact congrArg (fun φ ↦ φ x)
      (TopCat.singularCohomologyDualEquiv_singularCohomologyMap
        (TopCat.ofHom (ContinuousMap.inclusion hsub)) (n - 1) α)
  dsimp [dualAlexanderIso]
  change ((TauCeti.reducedSingularHomologyFunctor ratMod 0).map _) ≫
      rA'.inv ≫ (closedCompactifyNbhdToSingularIso hcompA' hsaA' (n - 1)).hom ≫ _ =
    rA.inv ≫ (closedCompactifyNbhdToSingularIso hcompA hsaA (n - 1)).hom ≫ _ ≫ _
  rw [← Category.assoc, ← Category.assoc, hr_inv_nat, Category.assoc, Category.assoc,
    closedCompactifyNbhdToSingularIso_hom_naturality_assoc hcompA' hsaA' hcompA hsaA hsub (n - 1),
    huct_nat]
  rfl

/-- For `1 ≤ n` and a compact semialgebraic subset `A ⊆ EuclideanSpace ℝ (Fin n)`, the
`(n - 1)`-th rational singular homology of `A` is finite-dimensional. -/
theorem finiteDimensional_singularHomology_of_isCompact_isSemialgebraic {n : ℕ} (hn : 1 ≤ n)
    {A : Set (EuclideanSpace ℝ (Fin n))} (hcomp : IsCompact A)
    (hsa : TauCeti.IsSemialgebraic (WithLp.toLp 2 ⁻¹' A)) :
    FiniteDimensional ℚ
      (((singularHomologyFunctor (ModuleCat.{0} ℚ) (n - 1)).obj ratMod).obj (TopCat.of ↥A)) := by
  have : FiniteDimensional ℚ
      ((TauCeti.reducedSingularHomologyFunctor ratMod 0).obj (TopCat.of ↥Aᶜ)) :=
    finiteDimensional_reducedSingularHomology_zero_compl hcomp hsa
  have hp0 : ((n - 1) + 1) + 0 = Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) := by
    simpa [finrank_euclideanSpace_fin] using (by omega : (n - 1) + 1 + 0 = n)
  let e : ((TauCeti.reducedSingularHomologyFunctor ratMod 0).obj (TopCat.of ↥Aᶜ)) ≅
      (TopCat.of ↥A).singularCohomology ratMod ℚ ratMod (n - 1) :=
    ((complComplNbhdIso A (n - 1)) ≪≫
      reducedAlexanderDualityIsoOfAdd hcomp.isClosed.isOpen_compl hp0).symm ≪≫
      closedCompactifyNbhdToSingularIso hcomp hsa (n - 1)
  have hfinCoh : Module.Finite ℚ ((TopCat.of ↥A).singularCohomology ratMod ℚ ratMod (n - 1)) :=
    Module.Finite.equiv e.toLinearEquiv
  exact (TopCat.finite_singularCohomology_iff (k := ℚ) (X := TopCat.of ↥A) (n - 1)).mp hfinCoh

/-- **Natural Semialgebraic Alexander Duality**: for `1 ≤ n` and a compact semialgebraic subset
`A ⊆ EuclideanSpace ℝ (Fin n)`, there is a canonical isomorphism
`H_{n - 1}(A; ℚ) ≅ Dual ℚ (H~_0(Aᶜ; ℚ))`. -/
def semialgebraicAlexanderDualityIso {n : ℕ} (hn : 1 ≤ n) {A : Set (EuclideanSpace ℝ (Fin n))}
    (hcomp : IsCompact A) (hsa : TauCeti.IsSemialgebraic (WithLp.toLp 2 ⁻¹' A)) :
    (((singularHomologyFunctor (ModuleCat.{0} ℚ) (n - 1)).obj ratMod).obj (TopCat.of ↥A)) ≅
      ModuleCat.of ℚ
        (Module.Dual ℚ ((TauCeti.reducedSingularHomologyFunctor ratMod 0).obj (TopCat.of ↥Aᶜ))) :=
  have : FiniteDimensional ℚ
      (((singularHomologyFunctor (ModuleCat.{0} ℚ) (n - 1)).obj ratMod).obj (TopCat.of ↥A)) :=
    finiteDimensional_singularHomology_of_isCompact_isSemialgebraic hn hcomp hsa
  ((Module.evalEquiv ℚ _).trans (dualAlexanderIso hn hcomp hsa).toLinearEquiv.dualMap).toModuleIso

/-- **Naturality of Semialgebraic Alexander Duality**: for compact semialgebraic subsets
`A' ⊆ A ⊆ EuclideanSpace ℝ (Fin n)` (`1 ≤ n`), `semialgebraicAlexanderDualityIso` intertwines
`H_{n - 1}(A' ↪ A; ℚ)` with the dual transpose of `H~_0(Aᶜ ↪ A'ᶜ; ℚ)`. -/
theorem semialgebraicAlexanderDualityIso_naturality {n : ℕ} (hn : 1 ≤ n)
    {A' A : Set (EuclideanSpace ℝ (Fin n))}
    (hcompA' : IsCompact A') (hsaA' : TauCeti.IsSemialgebraic (WithLp.toLp 2 ⁻¹' A'))
    (hcompA : IsCompact A) (hsaA : TauCeti.IsSemialgebraic (WithLp.toLp 2 ⁻¹' A))
    (hsub : A' ⊆ A) :
    (((singularHomologyFunctor (ModuleCat.{0} ℚ) (n - 1)).obj ratMod).map
          (TopCat.ofHom (ContinuousMap.inclusion hsub))) ≫
        (semialgebraicAlexanderDualityIso hn hcompA hsaA).hom =
      (semialgebraicAlexanderDualityIso hn hcompA' hsaA').hom ≫
        ModuleCat.ofHom (Module.Dual.transpose
          (((TauCeti.reducedSingularHomologyFunctor ratMod 0).map
            (TopCat.ofHom (ContinuousMap.inclusion (Set.compl_subset_compl.mpr hsub)))).hom)) := by
  ext x u
  have hnat := ConcreteCategory.congr_hom
    (dualAlexanderIso_hom_naturality hn hcompA' hsaA' hcompA hsaA hsub) u
  have hnat_x := congrArg (fun φ ↦ φ x) hnat
  simp only [semialgebraicAlexanderDualityIso, ModuleCat.hom_comp, LinearMap.comp_apply,
    LinearEquiv.toModuleIso_hom, ModuleCat.hom_ofHom, LinearEquiv.coe_coe,
    LinearEquiv.trans_apply, Module.evalEquiv_apply, Module.Dual.eval_apply,
    LinearEquiv.dualMap_apply, Module.Dual.transpose_apply,
    Iso.toLinearEquiv]
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_ofHom,
    Module.Dual.transpose_apply] at hnat_x
  exact hnat_x.symm

end SemialgebraicAlexander

/-! ### 4. Concrete Witnesses -/

section Witnesses

/-- Concrete witness of `semialgebraicAlexanderDualityIso` on the empty set in `ℝ²`. -/
theorem nonempty_semialgebraicAlexanderDualityIso_empty_finTwo :
    Nonempty ((((singularHomologyFunctor (ModuleCat.{0} ℚ) (2 - 1)).obj ratMod).obj
        (TopCat.of ↥(∅ : Set (EuclideanSpace ℝ (Fin 2))))) ≅
      ModuleCat.of ℚ (Module.Dual ℚ
        ((TauCeti.reducedSingularHomologyFunctor ratMod 0).obj
          (TopCat.of ↥((∅ : Set (EuclideanSpace ℝ (Fin 2)))ᶜ))))) :=
  ⟨semialgebraicAlexanderDualityIso (n := 2) (by omega) isCompact_empty
    (by simp [TauCeti.isSemialgebraic_empty])⟩

/-- Concrete witness of `semialgebraicAlexanderDualityIso` on the closed unit disk in `ℝ²`. -/
theorem nonempty_semialgebraicAlexanderDualityIso_closedBall_finTwo :
    Nonempty ((((singularHomologyFunctor (ModuleCat.{0} ℚ) (2 - 1)).obj ratMod).obj
        (TopCat.of ↥(Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1))) ≅
      ModuleCat.of ℚ (Module.Dual ℚ
        ((TauCeti.reducedSingularHomologyFunctor ratMod 0).obj
          (TopCat.of ↥((Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)ᶜ))))) := by
  have hsa : TauCeti.IsSemialgebraic
      (WithLp.toLp 2 ⁻¹' Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) := by
    have hEq : (WithLp.toLp 2 ⁻¹' Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) =
        {x : Fin 2 → ℝ | 0 ≤ MvPolynomial.eval x
          (1 - ∑ i : Fin 2, MvPolynomial.X i ^ 2)} := by
      ext x
      simp only [Set.mem_preimage, Metric.mem_closedBall, dist_zero_right, Set.mem_ofPred,
        map_sub, map_one, map_sum, map_pow, MvPolynomial.eval_X, sub_nonneg]
      rw [EuclideanSpace.norm_eq, Real.sqrt_le_one]
      simp [Real.norm_eq_abs, sq_abs]
    rw [hEq]
    exact TauCeti.isSemialgebraic_eval_nonneg _
  exact ⟨semialgebraicAlexanderDualityIso (n := 2) (by omega)
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) hsa⟩

end Witnesses

end AlgebraicTopology
