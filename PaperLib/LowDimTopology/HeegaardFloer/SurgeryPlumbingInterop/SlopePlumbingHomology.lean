/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.LowDimTopology.DehnSurgery.Homology
public import PaperLib.LowDimTopology.DehnSurgery.UnknotCosmetic
public import PaperLib.LowDimTopology.Plumbing.DiscriminantGroup.Basic
public import TauCeti.LinearAlgebra.Matrix.Signature
public import TauCeti.LowDimTopology.Heegaard.CurveHomology
public import TauCeti.LowDimTopology.Plumbing.EdgeBlowUp

import TauCeti.LowDimTopology.Heegaard.CircleTimesSphere
import TauCeti.LowDimTopology.Plumbing.DiagonalDominance

/-!
# Modular Slope Distance, Plumbing Edge Blow-Up, and Heegaard Cycle Exactness

This module establishes three algebraic and topological bridges across Dehn surgery, `4`-manifold
plumbing calculus, and combinatorial Heegaard Floer homology under standard Lean axioms:

1. **Modular action, Farey distance, and unknot lens-space homology**: invariance of
   `TauCeti.Slope.distance` under `SL(2, ℤ)` and `GL(2, ℤ)`, Möbius equivariance under
   `TauCeti.glMobius`, transitive `SL(2, ℤ)` characterization of Farey neighbors
   `Slope.distance s₁ s₂ = 1`, framing-torus distance identities, and first-homology
   identifications for unknot and rational lens-space fillings.
2. **Plumbing edge blow-up congruence, signature, and boundary `H₁`**: explicit unimodular
   block-shear congruence between `(P.blowUpEdge u v h).intersectionMatrix` and
   `Matrix.fromBlocks P.intersectionMatrix 0 0 !![-1]`, determinant negation, `|det|` preservation,
   signature shift `σ(P') = σ(P) - 1`, negative-definiteness equivalence, and an explicit
   `ℤ`-linear isomorphism `(P.blowUpEdge u v h).BoundaryH1 ≃ₗ[ℤ] P.BoundaryH1`.
3. **Heegaard periodic domains, arc cycles, and curve homology exactness**: exact
   characterization of `H.periodicDomains`, `H.domainBoundary`, `H.curveCycles`, `H.arcCycles`,
   `H.arcRelations = H.curveCycles ⊔ H.domainBoundary.range`, and `H.CurveHomology` for both
   multi-pointed and singly-pointed Heegaard region systems.

## Main definitions

* `PaperLib.LowDimTopology.SurgeryPlumbingInterop.optionEquivSumFinOne`: canonical bijection
  `Option V ≃ V ⊕ Fin 1` placing the exceptional vertex `none` in the second block.
* `PaperLib.LowDimTopology.SurgeryPlumbingInterop.blowUpEdgeCongrShear`: unimodular lower block
  shear matrix `(1, 0; L_{u,v}, 1)` on `V ⊕ Fin 1` realizing the total-transform basis change of
  an edge blow-up.
* `PaperLib.LowDimTopology.SurgeryPlumbingInterop.boundaryH1BlowUpEdgeEquiv`: explicit `ℤ`-linear
  isomorphism `(P.blowUpEdge u v h).BoundaryH1 ≃ₗ[ℤ] P.BoundaryH1`.
* `PaperLib.LowDimTopology.SurgeryPlumbingInterop.basepointEval`: basepoint evaluation homomorphism
  `(Region → ℤ) →+ (Basepoint → ℤ)` on `2`-chains of a `HeegaardRegionSystem`.

## Main results

* `PaperLib.LowDimTopology.SurgeryPlumbingInterop.slope_glAction_fareyDistance`,
  `PaperLib.LowDimTopology.SurgeryPlumbingInterop.fareyDistance_eq_one_iff_exists_sl2Z`,
  `PaperLib.LowDimTopology.SurgeryPlumbingInterop.slope_modularAction_fareyDistance`: `GL(2, ℤ)`
  and `SL(2, ℤ)` invariance of geometric slope distance, Möbius equivariance, and Farey-edge
  transitivity.
* `PaperLib.LowDimTopology.SurgeryPlumbingInterop.framedBoundaryTorus_distance_shiftLongitude_eq`,
  `PaperLib.LowDimTopology.SurgeryPlumbingInterop.lensSpace_unknotRat_firstHomology`,
  `PaperLib.LowDimTopology.SurgeryPlumbingInterop.lensSpace_firstHomology_order_of_slope`, and
  `natCard_firstHomology_eq_distance_preferredLongitude`: order, finiteness, and cyclic-group
  presentation of `H₁(Y; ℤ)` for knot exteriors and rational unknot lens-space fillings.
* `PaperLib.LowDimTopology.SurgeryPlumbingInterop.blowUpEdge_intersectionMatrix_congr`,
  `PaperLib.LowDimTopology.SurgeryPlumbingInterop.plumbingBlowUp_det_signature_invariance`,
  `PaperLib.LowDimTopology.SurgeryPlumbingInterop.mem_intersectionRange_blowUpEdge_iff`,
  `PaperLib.LowDimTopology.SurgeryPlumbingInterop.plumbingBlowUp_boundaryH1_iso`: block-shear
  congruence, determinant, signature, negative-definiteness, boundary `H₁`, unimodularity, and
  discriminant-group invariance under plumbing edge blow-ups.
* `PaperLib.LowDimTopology.SurgeryPlumbingInterop.heegaardDomain_periodicCycle_exact`,
  `PaperLib.LowDimTopology.SurgeryPlumbingInterop.heegaardDomain_periodicCycle_exact_singleton`:
  exactness relating periodic domains, basepoint evaluation, domain boundaries, curve cycles,
  and curve homology for general and singly-pointed Heegaard diagrams.

## References

* W. D. Neumann, *A calculus for plumbing applied to the topology of complex surface singularities
  and degenerating complex curves* (1981), Transactions of the American Mathematical Society 268(2),
  299-344, Section 2, doi:10.1090/s0002-9947-1981-0632532-8.
* P. Ozsváth and Z. Szabó, *Holomorphic disks and topological invariants for closed three-manifolds*
  (2004), Annals of Mathematics 159(3), 1027-1158, Section 2.4, doi:10.4007/annals.2004.159.1027.
* D. Rolfsen, *Knots and Links* (1976), Mathematics Lecture Series 7, Chapter 9, ISBN 0-914098-16-0.
* R. E. Gompf and A. I. Stipsicz, *4-Manifolds and Kirby Calculus* (1999), Graduate Studies in
  Mathematics 20, Chapter 5, Sections 5.3-5.4, doi:10.1090/gsm/020, ISBN 0-8218-0994-6.

## Tags

Dehn surgery, Farey distance, lens space, plumbing calculus, edge blow-up, Heegaard diagram,
periodic domain, curve homology
-/

public section

namespace PaperLib.LowDimTopology.SurgeryPlumbingInterop

open TauCeti

open scoped Matrix OnePoint

/-! ### 1. Modular Action, Farey Distance, and Unknot / Lens-Space Homology -/

section ModularFarey

private lemma slopeOfValue_zero :
    slopeOfValue (0 : ℚ) = Slope.mk (0, 1) isPrimitive_prod_zero_one := by
  rw [slopeOfValue_coe]
  exact Slope.mk_eq_mk _ _ (Or.inl (Prod.ext (by norm_num) (by norm_num)))

private lemma glProdEquiv_toGL_one_zero (A : Matrix.SpecialLinearGroup (Fin 2) ℤ) :
    glProdEquiv (Matrix.SpecialLinearGroup.toGL A) (1, 0) =
      ((A : Matrix (Fin 2) (Fin 2) ℤ) 0 0, (A : Matrix (Fin 2) (Fin 2) ℤ) 1 0) := by
  ext <;>
    simp [glProdEquiv_apply, Matrix.SpecialLinearGroup.coe_GL_coe_matrix]

private lemma glProdEquiv_toGL_zero_one (A : Matrix.SpecialLinearGroup (Fin 2) ℤ) :
    glProdEquiv (Matrix.SpecialLinearGroup.toGL A) (0, 1) =
      ((A : Matrix (Fin 2) (Fin 2) ℤ) 0 1, (A : Matrix (Fin 2) (Fin 2) ℤ) 1 1) := by
  ext <;>
    simp [glProdEquiv_apply, Matrix.SpecialLinearGroup.coe_GL_coe_matrix]

/-- The `GL(2, ℤ)` action preserves geometric slope distance on `Slope (ℤ × ℤ)` and intertwines
`slopeEquivStd` with the Möbius action `glMobius`. -/
theorem slope_glAction_fareyDistance (A : GL (Fin 2) ℤ) (s₁ s₂ : Slope (ℤ × ℤ)) :
    Slope.distance (A • s₁) (A • s₂) = Slope.distance s₁ s₂ ∧
      slopeEquivStd (A • s₁) = glMobius A (slopeEquivStd s₁) :=
  ⟨Slope.distance_smul A s₁ s₂, slopeEquivStd_smul A s₁⟩

/-- **Farey-edge transitivity over `SL(2, ℤ)`.** Two slopes on `ℤ × ℤ` have geometric
intersection distance `1` if and only if some `A : Matrix.SpecialLinearGroup (Fin 2) ℤ` carries
`(∞, 0)` to `(s₁, s₂)`. -/
theorem fareyDistance_eq_one_iff_exists_sl2Z (s₁ s₂ : Slope (ℤ × ℤ)) :
    Slope.distance s₁ s₂ = 1 ↔
      ∃ A : Matrix.SpecialLinearGroup (Fin 2) ℤ,
        Matrix.SpecialLinearGroup.toGL A • slopeOfValue ∞ = s₁ ∧
          Matrix.SpecialLinearGroup.toGL A • slopeOfValue (0 : ℚ) = s₂ := by
  induction s₁ using Slope.induction_on with | h v₁ hv₁ =>
  induction s₂ using Slope.induction_on with | h v₂ hv₂ =>
  rw [Slope.distance_mk, slopeOfValue_infty, slopeOfValue_zero]
  constructor
  · intro hdist
    have hcases := Int.natAbs_eq_iff.mp hdist
    have hcol : ∃ w : ℤ × ℤ, (w = v₂ ∨ w = -v₂) ∧ symplecticProd v₁ w = 1 := by
      rcases hcases with hpos | hneg
      · exact ⟨v₂, Or.inl rfl, hpos⟩
      · refine ⟨-v₂, Or.inr rfl, ?_⟩
        rw [symplecticProd_neg_right, hneg]
        norm_num
    rcases hcol with ⟨w, hw_rel, hsym⟩
    let M : Matrix (Fin 2) (Fin 2) ℤ := !![v₁.1, w.1; v₁.2, w.2]
    have hMdet : M.det = 1 := by
      rw [Matrix.det_fin_two]
      change v₁.1 * w.2 - w.1 * v₁.2 = 1
      have hsym' : v₁.1 * w.2 - v₁.2 * w.1 = 1 := by simpa [symplecticProd_def] using hsym
      linear_combination hsym'
    let A : Matrix.SpecialLinearGroup (Fin 2) ℤ := ⟨M, hMdet⟩
    refine ⟨A, ?_, ?_⟩
    · rw [Slope.smul_mk]
      exact Slope.mk_eq_mk _ _ (Or.inl (glProdEquiv_toGL_one_zero A))
    · rw [Slope.smul_mk]
      refine Slope.mk_eq_mk _ _ ?_
      rw [glProdEquiv_toGL_zero_one A]
      exact hw_rel
  · rintro ⟨A, hs₁, hs₂⟩
    have hd := Slope.distance_smul (Matrix.SpecialLinearGroup.toGL A)
      (Slope.mk (1, 0) isPrimitive_prod_one_zero) (Slope.mk (0, 1) isPrimitive_prod_zero_one)
    rw [hs₁, hs₂, Slope.distance_mk, Slope.distance_mk] at hd
    rw [hd]
    simp [symplecticProd_def]

/-- **Modular invariance and Farey-edge equivariance.** The projective action of `SL(2, ℤ)`
(via `Matrix.SpecialLinearGroup.toGL`) preserves `TauCeti.Slope.distance`, intertwines
`slopeEquivStd` with `glMobius`, and acts transitively on Farey edges `Slope.distance s₁ s₂ = 1`.
-/
theorem slope_modularAction_fareyDistance (A : Matrix.SpecialLinearGroup (Fin 2) ℤ)
    (s₁ s₂ : Slope (ℤ × ℤ)) :
    Slope.distance ((Matrix.SpecialLinearGroup.toGL A) • s₁)
        ((Matrix.SpecialLinearGroup.toGL A) • s₂) = Slope.distance s₁ s₂ ∧
      slopeEquivStd ((Matrix.SpecialLinearGroup.toGL A) • s₁) =
        glMobius (Matrix.SpecialLinearGroup.toGL A) (slopeEquivStd s₁) ∧
      (Slope.distance s₁ s₂ = 1 ↔
        ∃ B : Matrix.SpecialLinearGroup (Fin 2) ℤ,
          Matrix.SpecialLinearGroup.toGL B • slopeOfValue ∞ = s₁ ∧
            Matrix.SpecialLinearGroup.toGL B • slopeOfValue (0 : ℚ) = s₂) :=
  ⟨Slope.distance_smul (Matrix.SpecialLinearGroup.toGL A) s₁ s₂,
    slopeEquivStd_smul (Matrix.SpecialLinearGroup.toGL A) s₁,
    fareyDistance_eq_one_iff_exists_sl2Z s₁ s₂⟩

/-- Framing-torus distance to the preferred longitude equals `preferredMeridianOrder` and is
invariant under longitudinal framing twists `T.shiftLongitude n`. -/
theorem framedBoundaryTorus_distance_shiftLongitude_eq
    {X : Type} [TopologicalSpace X] [T2Space X] {f : Circle → X} {Φ : SolidTorus → X}
    (h₁ : CategoryTheory.Limits.IsZero
      ((reducedSingularHomologyFunctor (ModuleCat.of ℤ ℤ) 1).obj (TopCat.of X)))
    (h₂ : CategoryTheory.Limits.IsZero
      ((reducedSingularHomologyFunctor (ModuleCat.of ℤ ℤ) 2).obj (TopCat.of X)))
    (h : IsSolidTorusNeighborhood f Φ) (n : ℤ) (s : Slope h.framedBoundaryTorus.H) :
    h.preferredMeridianOrder h₁ h₂ s =
        (h.preferredFramedBoundaryTorus h₁ h₂).distance s
          (h.preferredFramedBoundaryTorus h₁ h₂).longitude ∧
      ((h.preferredFramedBoundaryTorus h₁ h₂).shiftLongitude n).distance s
          (h.preferredFramedBoundaryTorus h₁ h₂).longitude =
        (h.preferredFramedBoundaryTorus h₁ h₂).distance s
          (h.preferredFramedBoundaryTorus h₁ h₂).longitude :=
  ⟨h.preferredMeridianOrder_eq_distance_longitude h₁ h₂ s,
    FramedBoundaryTorus.distance_shiftLongitude (h.preferredFramedBoundaryTorus h₁ h₂) n s
      (h.preferredFramedBoundaryTorus h₁ h₂).longitude⟩

/-- For any knot exterior `IsSolidTorusNeighborhood f Φ` in a homology `3`-sphere `X`,
`Nat.card H₁(Y; ℤ)` equals the slope distance from `s` to the preferred longitude. -/
theorem natCard_firstHomology_eq_distance_preferredLongitude
    {X : Type} [TopologicalSpace X] [T2Space X] {f : Circle → X} {Φ : SolidTorus → X}
    (h₁ : CategoryTheory.Limits.IsZero
      ((reducedSingularHomologyFunctor (ModuleCat.of ℤ ℤ) 1).obj (TopCat.of X)))
    (h₂ : CategoryTheory.Limits.IsZero
      ((reducedSingularHomologyFunctor (ModuleCat.of ℤ ℤ) 2).obj (TopCat.of X)))
    {h : IsSolidTorusNeighborhood f Φ} {s : Slope h.framedBoundaryTorus.H}
    {Y : Type} [TopologicalSpace Y] [T2Space Y] (F : DehnFilling h s Y) :
    Nat.card (((singularChains ℤ).obj (TopCat.of Y)).homology 1) =
        (h.preferredFramedBoundaryTorus h₁ h₂).distance s
          (h.preferredFramedBoundaryTorus h₁ h₂).longitude ∧
      (Finite (((singularChains ℤ).obj (TopCat.of Y)).homology 1) ↔
        s ≠ (h.preferredFramedBoundaryTorus h₁ h₂).longitude) :=
  ⟨(F.natCard_firstHomology h₁ h₂).trans (h.preferredMeridianOrder_eq_distance_longitude h₁ h₂ s),
    F.finite_firstHomology_iff h₁ h₂⟩

/-- For any rational `r ≠ 0`, the concrete lens-space Dehn filling `unknotRatLensDehnFilling r`
has `H₁(L(|p|, -sgn(p) q); ℤ)` isomorphic to `ℤ ⧸ (|r.num|)` and `ZMod r.num.natAbs`, with
cardinality `r.num.natAbs`. -/
theorem lensSpace_unknotRat_firstHomology
    {r : ℚ} (hr : r ≠ 0) [NeZero r.num.natAbs] (ℓ₀ : (ZMod r.num.natAbs)ˣ) :
    let L := LensSpace r.num.natAbs (unknotRatLensWeights r hr ℓ₀)
    Nat.card (((singularChains ℤ).obj (TopCat.of L)).homology 1) = r.num.natAbs ∧
      Nonempty (((singularChains ℤ).obj (TopCat.of L)).homology 1 ≃ₗ[ℤ]
        ℤ ⧸ Ideal.span {(r.num.natAbs : ℤ)}) ∧
      Nonempty (((singularChains ℤ).obj (TopCat.of L)).homology 1 ≃ₗ[ℤ] ZMod r.num.natAbs) := by
  have h₁ : CategoryTheory.Limits.IsZero
      ((reducedSingularHomologyFunctor (ModuleCat.of ℤ ℤ) 1).obj
        (TopCat.of (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))) :=
    isZero_reducedSingularHomologyFunctor_one_sphere_euclideanSpace_fin_four _
  have h₂ : CategoryTheory.Limits.IsZero
      ((reducedSingularHomologyFunctor (ModuleCat.of ℤ ℤ) 2).obj
        (TopCat.of (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))) :=
    isZero_reducedSingularHomologyFunctor_two_sphere_euclideanSpace_fin_four _
  let F := unknotRatLensDehnFilling r hr ℓ₀
  let s : Slope isSolidTorusNeighborhood_unknotSolidTorus.framedBoundaryTorus.H :=
    isSolidTorusNeighborhood_unknotSolidTorus.framedBoundaryTorus.slopeEquiv.symm (r : OnePoint ℚ)
  have hord : isSolidTorusNeighborhood_unknotSolidTorus.preferredMeridianOrder h₁ h₂ s =
      r.num.natAbs := by
    rw [IsSolidTorusNeighborhood.preferredMeridianOrder_def,
      preferredFramedBoundaryTorus_unknotSolidTorus_value]
    have hval : isSolidTorusNeighborhood_unknotSolidTorus.framedBoundaryTorus.value s =
        (r : OnePoint ℚ) := by
      dsimp only [s]
      rw [← FramedBoundaryTorus.slopeEquiv_apply]
      exact
        isSolidTorusNeighborhood_unknotSolidTorus.framedBoundaryTorus.slopeEquiv.apply_symm_apply
          (r : OnePoint ℚ)
    rw [hval]
  have heq : (((singularChains ℤ).obj
      (TopCat.of (LensSpace r.num.natAbs (unknotRatLensWeights r hr ℓ₀)))).homology 1) ≃ₗ[ℤ]
      ℤ ⧸ Ideal.span {(r.num.natAbs : ℤ)} :=
    (F.firstHomologyEquiv h₁ h₂).trans (Submodule.quotEquivOfEq _ _ (by rw [hord]))
  have hzmod : (((singularChains ℤ).obj
      (TopCat.of (LensSpace r.num.natAbs (unknotRatLensWeights r hr ℓ₀)))).homology 1) ≃ₗ[ℤ]
      ZMod r.num.natAbs :=
    heq.trans (Int.quotientSpanNatEquivZMod r.num.natAbs).toAddEquiv.toIntLinearEquiv
  exact ⟨(F.natCard_firstHomology h₁ h₂).trans hord, ⟨heq⟩, ⟨hzmod⟩⟩

/-- **First homology order of unknot and rational lens-space fillings.** For any unknot Dehn
filling `F : DehnFilling isSolidTorusNeighborhood_unknotSolidTorus s Y`, `Nat.card H₁(Y; ℤ)` equals
both `preferredMeridianOrder` and the distance from `s` to `framedBoundaryTorus.longitude`, with
`Finite H₁(Y; ℤ) ↔ s ≠ framedBoundaryTorus.longitude`; moreover, for every `r ≠ 0` in `ℚ`,
`H₁(L(|r.num|, -sgn(r) r.den); ℤ) ≃ₗ[ℤ] ℤ ⧸ (|r.num|)` of order `r.num.natAbs`. -/
theorem lensSpace_firstHomology_order_of_slope
    {s : Slope isSolidTorusNeighborhood_unknotSolidTorus.framedBoundaryTorus.H}
    {Y : Type} [TopologicalSpace Y] [T2Space Y]
    (F : DehnFilling isSolidTorusNeighborhood_unknotSolidTorus s Y) :
    (Nat.card (((singularChains ℤ).obj (TopCat.of Y)).homology 1) =
        isSolidTorusNeighborhood_unknotSolidTorus.preferredMeridianOrder
          (isZero_reducedSingularHomologyFunctor_one_sphere_euclideanSpace_fin_four _)
          (isZero_reducedSingularHomologyFunctor_two_sphere_euclideanSpace_fin_four _) s ∧
      Nat.card (((singularChains ℤ).obj (TopCat.of Y)).homology 1) =
        isSolidTorusNeighborhood_unknotSolidTorus.framedBoundaryTorus.distance s
          isSolidTorusNeighborhood_unknotSolidTorus.framedBoundaryTorus.longitude ∧
      (Finite (((singularChains ℤ).obj (TopCat.of Y)).homology 1) ↔
        s ≠ isSolidTorusNeighborhood_unknotSolidTorus.framedBoundaryTorus.longitude)) ∧
    (∀ {r : ℚ} (hr : r ≠ 0) [NeZero r.num.natAbs] (ℓ₀ : (ZMod r.num.natAbs)ˣ),
      let L := LensSpace r.num.natAbs (unknotRatLensWeights r hr ℓ₀)
      Nat.card (((singularChains ℤ).obj (TopCat.of L)).homology 1) = r.num.natAbs ∧
      Nonempty (((singularChains ℤ).obj (TopCat.of L)).homology 1 ≃ₗ[ℤ]
        ℤ ⧸ Ideal.span {(r.num.natAbs : ℤ)}) ∧
      Nonempty (((singularChains ℤ).obj (TopCat.of L)).homology 1 ≃ₗ[ℤ] ZMod r.num.natAbs)) := by
  have h₁ : CategoryTheory.Limits.IsZero
      ((reducedSingularHomologyFunctor (ModuleCat.of ℤ ℤ) 1).obj
        (TopCat.of (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))) :=
    isZero_reducedSingularHomologyFunctor_one_sphere_euclideanSpace_fin_four _
  have h₂ : CategoryTheory.Limits.IsZero
      ((reducedSingularHomologyFunctor (ModuleCat.of ℤ ℤ) 2).obj
        (TopCat.of (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))) :=
    isZero_reducedSingularHomologyFunctor_two_sphere_euclideanSpace_fin_four _
  have h1 := F.natCard_firstHomology h₁ h₂
  have h2 : Nat.card (((singularChains ℤ).obj (TopCat.of Y)).homology 1) =
      isSolidTorusNeighborhood_unknotSolidTorus.framedBoundaryTorus.distance s
        isSolidTorusNeighborhood_unknotSolidTorus.framedBoundaryTorus.longitude := by
    have h2' := (natCard_firstHomology_eq_distance_preferredLongitude h₁ h₂ F).1
    have heq_dist :
        (isSolidTorusNeighborhood_unknotSolidTorus.preferredFramedBoundaryTorus h₁ h₂).distance s
            (isSolidTorusNeighborhood_unknotSolidTorus.preferredFramedBoundaryTorus h₁
              h₂).longitude =
          isSolidTorusNeighborhood_unknotSolidTorus.framedBoundaryTorus.distance s
            isSolidTorusNeighborhood_unknotSolidTorus.framedBoundaryTorus.longitude := by
      rw [FramedBoundaryTorus.distance_def, FramedBoundaryTorus.distance_def,
        FramedBoundaryTorus.congr_coord_eq_slopeOfValue,
        FramedBoundaryTorus.congr_coord_eq_slopeOfValue,
        FramedBoundaryTorus.congr_coord_eq_slopeOfValue,
        FramedBoundaryTorus.congr_coord_eq_slopeOfValue,
        preferredFramedBoundaryTorus_unknotSolidTorus_value,
        FramedBoundaryTorus.value_longitude, FramedBoundaryTorus.value_longitude]
    exact h2'.trans heq_dist
  have h3 := F.finite_firstHomology_iff h₁ h₂
  rw [preferredFramedBoundaryTorus_unknotSolidTorus_longitude] at h3
  exact ⟨⟨h1, h2, h3⟩, fun {r} hr _ ℓ₀ ↦ lensSpace_unknotRat_firstHomology hr ℓ₀⟩

end ModularFarey

/-! ### 2. Plumbing Edge Blow-Up Congruence, Signature, and Boundary `H₁` -/

section PlumbingBlowUp

/-- Explicit reindexing equivalence between `Option V` and `V ⊕ Fin 1`, placing the exceptional
vertex `none` in the second block `Sum.inr 0`. -/
def optionEquivSumFinOne (V : Type*) : Option V ≃ V ⊕ Fin 1 where
  toFun
    | some w => Sum.inl w
    | none => Sum.inr 0
  invFun
    | Sum.inl w => some w
    | Sum.inr _ => none
  left_inv x := by cases x <;> rfl
  right_inv x := by
    rcases x with w | j
    · rfl
    · simp [Fin.eq_zero j]

/-- `optionEquivSumFinOne` sends `some w` to `Sum.inl w`. -/
@[simp]
theorem optionEquivSumFinOne_some {V : Type*} (w : V) :
    optionEquivSumFinOne V (some w) = Sum.inl w := by rfl

/-- `optionEquivSumFinOne` sends `none` to `Sum.inr 0`. -/
@[simp]
theorem optionEquivSumFinOne_none (V : Type*) :
    optionEquivSumFinOne V none = Sum.inr 0 := by rfl

/-- `optionEquivSumFinOne.symm` sends `Sum.inl w` to `some w`. -/
@[simp]
theorem optionEquivSumFinOne_symm_inl {V : Type*} (w : V) :
    (optionEquivSumFinOne V).symm (Sum.inl w) = some w := by rfl

/-- `optionEquivSumFinOne.symm` sends `Sum.inr j` to `none`. -/
@[simp]
theorem optionEquivSumFinOne_symm_inr {V : Type*} (j : Fin 1) :
    (optionEquivSumFinOne V).symm (Sum.inr j) = none := by rfl

/-- The unimodular lower block shear matrix `(1, 0; L_{u,v}, 1)` on `V ⊕ Fin 1` realizing the
total-transform basis change `blowUpEdgeEquiv u v` of an edge blow-up. -/
def blowUpEdgeCongrShear {V : Type*} [DecidableEq V] (u v : V) :
    Matrix (V ⊕ Fin 1) (V ⊕ Fin 1) ℤ :=
  Matrix.fromBlocks 1 0
    (Matrix.of fun (_ : Fin 1) (w : V) ↦ if w = u ∨ w = v then (1 : ℤ) else 0) 1

/-- Upper-left block entries of `blowUpEdgeCongrShear u v` form the identity matrix on `V`. -/
@[simp]
theorem blowUpEdgeCongrShear_inl_inl {V : Type*} [DecidableEq V] (u v w w' : V) :
    blowUpEdgeCongrShear u v (Sum.inl w) (Sum.inl w') = if w = w' then 1 else 0 := by
  simp [blowUpEdgeCongrShear, Matrix.one_apply]

/-- Upper-right block entries of `blowUpEdgeCongrShear u v` vanish. -/
@[simp]
theorem blowUpEdgeCongrShear_inl_inr {V : Type*} [DecidableEq V] (u v w : V) (j : Fin 1) :
    blowUpEdgeCongrShear u v (Sum.inl w) (Sum.inr j) = 0 := by
  simp [blowUpEdgeCongrShear]

/-- Lower-left block entries of `blowUpEdgeCongrShear u v` indicate `{u, v}`. -/
@[simp]
theorem blowUpEdgeCongrShear_inr_inl {V : Type*} [DecidableEq V] (u v w : V) (i : Fin 1) :
    blowUpEdgeCongrShear u v (Sum.inr i) (Sum.inl w) = if w = u ∨ w = v then 1 else 0 := by
  simp [blowUpEdgeCongrShear]

/-- Lower-right block entry of `blowUpEdgeCongrShear u v` equals `1`. -/
@[simp]
theorem blowUpEdgeCongrShear_inr_inr {V : Type*} [DecidableEq V] (u v : V) (i j : Fin 1) :
    blowUpEdgeCongrShear u v (Sum.inr i) (Sum.inr j) = 1 := by
  simp [blowUpEdgeCongrShear, Fin.eq_zero i, Fin.eq_zero j]

/-- The lower block shear `blowUpEdgeCongrShear u v` has determinant `1`. -/
@[simp]
theorem det_blowUpEdgeCongrShear {V : Type*} [Fintype V] [DecidableEq V] (u v : V) :
    (blowUpEdgeCongrShear u v).det = 1 := by
  rw [blowUpEdgeCongrShear, Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, Matrix.det_one, mul_one]

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Exact congruence identity for plumbing edge blow-up.** Conjugating the reindexed
intersection matrix of `P.blowUpEdge u v h` by `(blowUpEdgeCongrShear u v)ᵀ` splits off the
rank-one `⟨-1⟩` block cleanly as `Matrix.fromBlocks P.intersectionMatrix 0 0 !![(-1 : ℤ)]`. -/
theorem blowUpEdge_intersectionMatrix_congr (P : PlumbingGraph V) {u v : V}
    (h : P.toSimpleGraph.Adj u v) :
    (blowUpEdgeCongrShear u v)ᵀ *
        ((P.blowUpEdge u v h).intersectionMatrix.submatrix
          (optionEquivSumFinOne V).symm (optionEquivSumFinOne V).symm) *
        blowUpEdgeCongrShear u v =
      Matrix.fromBlocks P.intersectionMatrix 0 0 (!![(-1 : ℤ)]) := by
  let L : Matrix (Fin 1) V ℤ := Matrix.of fun _ w ↦ if w = u ∨ w = v then (1 : ℤ) else 0
  let M : Matrix (V ⊕ Fin 1) (V ⊕ Fin 1) ℤ :=
    (P.blowUpEdge u v h).intersectionMatrix.submatrix
      (optionEquivSumFinOne V).symm (optionEquivSumFinOne V).symm
  have hM : M = Matrix.fromBlocks (P.intersectionMatrix - Lᵀ * L) Lᵀ L (!![(-1 : ℤ)]) := by
    ext i j
    rcases i with w | i0 <;> rcases j with w' | j0
    · change (P.blowUpEdge u v h).intersectionMatrix (some w) (some w') = _
      rw [PlumbingGraph.blowUpEdge_intersectionMatrix_some_some]
      simp only [Matrix.fromBlocks_apply₁₁, Matrix.sub_apply, Matrix.mul_apply,
        Matrix.transpose_apply, Fin.sum_univ_one, L, Matrix.of_apply]
    · change (P.blowUpEdge u v h).intersectionMatrix (some w) none = _
      rw [PlumbingGraph.blowUpEdge_intersectionMatrix_some_none]
      simp [L]
    · change (P.blowUpEdge u v h).intersectionMatrix none (some w') = _
      rw [PlumbingGraph.blowUpEdge_intersectionMatrix_none_some]
      simp [L]
    · change (P.blowUpEdge u v h).intersectionMatrix none none = _
      rw [PlumbingGraph.blowUpEdge_intersectionMatrix_none_none]
      simp [Fin.eq_zero i0, Fin.eq_zero j0]
  have hshears : blowUpEdgeCongrShear u v = Matrix.fromBlocks 1 0 L 1 := rfl
  change (blowUpEdgeCongrShear u v)ᵀ * M * blowUpEdgeCongrShear u v = _
  rw [hshears, Matrix.fromBlocks_transpose, Matrix.transpose_one, Matrix.transpose_zero, hM,
    Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
  ext i j
  rcases i with w | i0 <;> rcases j with w' | j0 <;>
    simp [Matrix.fromBlocks, Matrix.add_apply, Matrix.mul_apply, Matrix.vecMul, dotProduct,
      Matrix.one_mul, Matrix.mul_one, Fin.eq_zero]

/-- **Determinant, signature, and definiteness invariance under edge blow-up.** For any plumbing
`P` and edge `h : P.toSimpleGraph.Adj u v`, blowing up `h`:
1. negates the determinant of the intersection matrix and preserves its absolute value,
2. shifts the matrix signature by `-1` over any linearly ordered field `𝕜`, and
3. preserves and reflects negative-definiteness (`IsNegativeDefinite`). -/
theorem plumbingBlowUp_det_signature_invariance (P : PlumbingGraph V) {u v : V}
    (h : P.toSimpleGraph.Adj u v) (𝕜 : Type*) [Field 𝕜] [LinearOrder 𝕜]
    [IsStrictOrderedRing 𝕜] :
    (P.blowUpEdge u v h).intersectionMatrix.det = -P.intersectionMatrix.det ∧
      (P.blowUpEdge u v h).intersectionMatrix.det.natAbs = P.intersectionMatrix.det.natAbs ∧
      Matrix.signature ((P.blowUpEdge u v h).intersectionMatrix.map (Int.castRingHom 𝕜)) =
        Matrix.signature (P.intersectionMatrix.map (Int.castRingHom 𝕜)) - 1 ∧
      ((P.blowUpEdge u v h).IsNegativeDefinite ↔ P.IsNegativeDefinite) := by
  let R : Matrix (V ⊕ Fin 1) (V ⊕ Fin 1) ℤ := (blowUpEdgeCongrShear u v)ᵀ
  have hcongr' :
      R *
          ((P.blowUpEdge u v h).intersectionMatrix.submatrix
            (optionEquivSumFinOne V).symm (optionEquivSumFinOne V).symm) *
          Rᵀ =
        Matrix.fromBlocks P.intersectionMatrix 0 0 (!![(-1 : ℤ)]) := by
    simpa [R, Matrix.transpose_transpose] using blowUpEdge_intersectionMatrix_congr P h
  have hRdet : R.det = 1 := by
    change (blowUpEdgeCongrShear u v)ᵀ.det = 1
    rw [Matrix.det_transpose, det_blowUpEdgeCongrShear]
  have hRTdet : Rᵀ.det = 1 := (Matrix.det_transpose R).trans hRdet
  have hdet : (P.blowUpEdge u v h).intersectionMatrix.det = -P.intersectionMatrix.det := by
    have hmul := congrArg Matrix.det hcongr'
    rw [Matrix.det_mul, Matrix.det_mul, hRdet, hRTdet, one_mul, mul_one,
      Matrix.det_submatrix_equiv_self, Matrix.det_fromBlocks_zero₁₂] at hmul
    have hm1 : (!![(-1 : ℤ)] : Matrix (Fin 1) (Fin 1) ℤ).det = -1 := by
      rw [Matrix.det_fin_one]
      rfl
    rw [hm1, mul_neg_one] at hmul
    exact hmul
  have hnatAbs :
      (P.blowUpEdge u v h).intersectionMatrix.det.natAbs = P.intersectionMatrix.det.natAbs := by
    rw [hdet, Int.natAbs_neg]
  have hsig :
      Matrix.signature ((P.blowUpEdge u v h).intersectionMatrix.map (Int.castRingHom 𝕜)) =
        Matrix.signature (P.intersectionMatrix.map (Int.castRingHom 𝕜)) - 1 := by
    let f : ℤ →+* 𝕜 := Int.castRingHom 𝕜
    have hcongr_k :
        (R.map f) *
            (((P.blowUpEdge u v h).intersectionMatrix.map f).submatrix
              (optionEquivSumFinOne V).symm (optionEquivSumFinOne V).symm) *
            (R.map f)ᵀ =
          Matrix.fromBlocks (P.intersectionMatrix.map f) 0 0
            (Matrix.diagonal (fun _ : Fin 1 ↦ (-1 : 𝕜))) := by
      have hmap := congrArg (fun M : Matrix (V ⊕ Fin 1) (V ⊕ Fin 1) ℤ ↦ M.map f) hcongr'
      have hsub :
          ((P.blowUpEdge u v h).intersectionMatrix.submatrix
              (optionEquivSumFinOne V).symm (optionEquivSumFinOne V).symm).map f =
            ((P.blowUpEdge u v h).intersectionMatrix.map f).submatrix
              (optionEquivSumFinOne V).symm (optionEquivSumFinOne V).symm := by
        ext i j; rfl
      have hm1k : (!![(-1 : ℤ)] : Matrix (Fin 1) (Fin 1) ℤ).map f =
          Matrix.diagonal (fun _ : Fin 1 ↦ (-1 : 𝕜)) := by
        ext i j
        simp [Fin.eq_zero i, Fin.eq_zero j, f]
      have hz1 : (0 : Matrix V (Fin 1) ℤ).map f = 0 := Matrix.map_zero f (map_zero f)
      have hz2 : (0 : Matrix (Fin 1) V ℤ).map f = 0 := Matrix.map_zero f (map_zero f)
      rw [Matrix.map_mul, Matrix.map_mul, hsub, Matrix.transpose_map, Matrix.fromBlocks_map,
        hz1, hz2, hm1k] at hmap
      exact hmap
    have hunit : IsUnit (R.map f).det := by
      rw [← RingHom.mapMatrix_apply f R, ← RingHom.map_det f R, hRdet, map_one]
      exact isUnit_one
    have hs := congrArg Matrix.signature hcongr_k
    rw [Matrix.signature_congr hunit, Matrix.signature_submatrix_equiv_self,
      Matrix.signature_fromBlocks_zero, Matrix.signature_diagonal] at hs
    have hsum1 : (∑ i : Fin 1,
      if (0 : 𝕜) < (-1 : 𝕜) then (1 : ℤ) else if (-1 : 𝕜) < 0 then -1 else 0) = -1 := by
      have hlt : (-1 : 𝕜) < 0 := by norm_num
      have hnot : ¬ (0 : 𝕜) < (-1 : 𝕜) := not_lt.mpr hlt.le
      simp [hnot, hlt]
    rw [hsum1] at hs
    linarith
  exact ⟨hdet, hnatAbs, hsig, PlumbingGraph.isNegativeDefinite_blowUpEdge_iff P u v h⟩

private lemma intersectionForm_eq_sum_mulVec {W : Type*} [Fintype W] [DecidableEq W]
    (Q : PlumbingGraph W) (y x : W → ℤ) :
    Q.intersectionForm y x = ∑ i : W, (Q.intersectionMatrix *ᵥ x) i * y i := by
  rw [Q.intersectionForm_apply]
  calc
    ∑ i, ∑ j, (y i * Q.intersectionMatrix i j * x j)
      = ∑ i, (∑ j, Q.intersectionMatrix i j * x j) * y i := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        ring
    _ = ∑ i, (Q.intersectionMatrix *ᵥ x) i * y i := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Matrix.mulVec_apply_eq_sum]

private lemma blowUpEdgeCovectorEquiv_symm_mulVec (P : PlumbingGraph V) {u v : V}
    (h : P.toSimpleGraph.Adj u v) (x : V → ℤ) (s : ℤ) :
    (PlumbingGraph.blowUpEdgeCovectorEquiv u v).symm
        ((P.blowUpEdge u v h).intersectionMatrix *ᵥ PlumbingGraph.blowUpEdgeEquiv u v (x, s)) =
      (P.intersectionMatrix *ᵥ x, -s) := by
  ext w
  · -- Step 1: Identify the `V`-component by pairing against basis vectors `Pi.single w 1`.
    have hdot : ∀ y t,
        ∑ a : Option V,
          ((P.blowUpEdge u v h).intersectionMatrix *ᵥ PlumbingGraph.blowUpEdgeEquiv u v (x, s)) a *
            PlumbingGraph.blowUpEdgeEquiv u v (y, t) a =
          (∑ w' : V, (P.intersectionMatrix *ᵥ x) w' * y w') + (-s) * t := by
      intro y t
      have hf := P.intersectionForm_blowUpEdgeEquiv u v h y x t s
      rw [intersectionForm_eq_sum_mulVec, intersectionForm_eq_sum_mulVec] at hf
      linarith
    let c := (PlumbingGraph.blowUpEdgeCovectorEquiv u v).symm
      ((P.blowUpEdge u v h).intersectionMatrix *ᵥ PlumbingGraph.blowUpEdgeEquiv u v (x, s))
    have hc : PlumbingGraph.blowUpEdgeCovectorEquiv u v c =
        (P.blowUpEdge u v h).intersectionMatrix *ᵥ PlumbingGraph.blowUpEdgeEquiv u v (x, s) :=
      (PlumbingGraph.blowUpEdgeCovectorEquiv u v).apply_symm_apply _
    let ew : V → ℤ := Pi.single w 1
    have hdual :=
      PlumbingGraph.sum_blowUpEdgeCovectorEquiv_mul_blowUpEdgeEquiv u v h.ne c.1 ew c.2 0
    have hdotw := hdot ew 0
    rw [← hc] at hdotw
    rw [hdotw] at hdual
    have hL : (∑ w' : V, (P.intersectionMatrix *ᵥ x) w' * ew w') + (-s) * 0 =
        (P.intersectionMatrix *ᵥ x) w := by
      simp [ew, Pi.single_apply]
    have hR : (∑ w' : V, c.1 w' * ew w') + c.2 * 0 = c.1 w := by
      simp [ew, Pi.single_apply]
    rw [hL, hR] at hdual
    exact hdual.symm
  · -- Step 2: Evaluate the exceptional-vertex component against `(0, 1)`.
    simp only [PlumbingGraph.blowUpEdgeCovectorEquiv_symm_apply]
    have hf := P.intersectionForm_blowUpEdgeEquiv u v h 0 x 1 s
    have hlhs :
        (P.blowUpEdge u v h).intersectionForm (PlumbingGraph.blowUpEdgeEquiv u v (0, 1))
            (PlumbingGraph.blowUpEdgeEquiv u v (x, s)) =
          ((P.blowUpEdge u v h).intersectionMatrix *ᵥ
            PlumbingGraph.blowUpEdgeEquiv u v (x, s)) none := by
      rw [PlumbingGraph.blowUpEdgeEquiv_zero_one, (P.blowUpEdge u v h).intersectionForm_isSymm.eq,
        ← PlumbingGraph.intersectionForm_single_right_eq_mulVec_apply]
    have hrhs : P.intersectionForm 0 x = 0 := by simp
    linarith

/-- A covector `y : Option V → ℤ` lies in `(P.blowUpEdge u v h).intersectionRange` if and only
if its dual total-transform projection `((blowUpEdgeCovectorEquiv u v).symm y).1` lies in
`P.intersectionRange`. -/
theorem mem_intersectionRange_blowUpEdge_iff (P : PlumbingGraph V) {u v : V}
    (h : P.toSimpleGraph.Adj u v) (y : Option V → ℤ) :
    y ∈ (P.blowUpEdge u v h).intersectionRange ↔
      ((PlumbingGraph.blowUpEdgeCovectorEquiv u v).symm y).1 ∈ P.intersectionRange := by
  rw [PlumbingGraph.mem_intersectionRange_iff, PlumbingGraph.mem_intersectionRange_iff]
  constructor
  · rintro ⟨z, rfl⟩
    obtain ⟨⟨x, s⟩, hz⟩ := (PlumbingGraph.blowUpEdgeEquiv u v).surjective z
    rw [← hz, blowUpEdgeCovectorEquiv_symm_mulVec P h x s]
    exact ⟨x, rfl⟩
  · rintro ⟨x, hx⟩
    let s : ℤ := -((PlumbingGraph.blowUpEdgeCovectorEquiv u v).symm y).2
    refine ⟨PlumbingGraph.blowUpEdgeEquiv u v (x, s), ?_⟩
    apply (PlumbingGraph.blowUpEdgeCovectorEquiv u v).symm.injective
    rw [blowUpEdgeCovectorEquiv_symm_mulVec P h x s]
    ext w
    · exact congrFun hx w
    · simp [s]

omit [Fintype V] in
private def blowUpEdgeBoundaryProj (u v : V) : (Option V → ℤ) →ₗ[ℤ] (V → ℤ) :=
  (LinearMap.fst ℤ (V → ℤ) ℤ).comp (PlumbingGraph.blowUpEdgeCovectorEquiv u v).symm.toLinearMap

omit [Fintype V] in
private def blowUpEdgeBoundarySec (u v : V) : (V → ℤ) →ₗ[ℤ] (Option V → ℤ) :=
  (PlumbingGraph.blowUpEdgeCovectorEquiv u v).toLinearMap.comp (LinearMap.inl ℤ (V → ℤ) ℤ)

omit [Fintype V] in
private lemma blowUpEdgeBoundaryProj_apply (u v : V) (y : Option V → ℤ) :
    blowUpEdgeBoundaryProj u v y =
      fun w ↦ y (some w) + (if w = u ∨ w = v then y none else 0) := by
  change ((PlumbingGraph.blowUpEdgeCovectorEquiv u v).symm y).1 = _
  rw [PlumbingGraph.blowUpEdgeCovectorEquiv_symm_apply]

omit [Fintype V] in
private lemma blowUpEdgeBoundarySec_apply (u v : V) (x : V → ℤ) :
    blowUpEdgeBoundarySec u v x = PlumbingGraph.blowUpEdgeCovectorEquiv u v (x, 0) :=
  rfl

private def blowUpEdgeBoundaryFwd (P : PlumbingGraph V) (u v : V)
    (h : P.toSimpleGraph.Adj u v) :
    (P.blowUpEdge u v h).BoundaryH1 →ₗ[ℤ] P.BoundaryH1 :=
  (P.blowUpEdge u v h).intersectionRange.liftQ
    (P.mkBoundaryH1.comp (blowUpEdgeBoundaryProj u v))
    (fun y hy ↦ by
      rw [LinearMap.mem_ker, LinearMap.comp_apply, PlumbingGraph.mkBoundaryH1_eq_zero_iff]
      exact (mem_intersectionRange_blowUpEdge_iff P h y).mp hy)

private def blowUpEdgeBoundaryInv (P : PlumbingGraph V) (u v : V)
    (h : P.toSimpleGraph.Adj u v) :
    P.BoundaryH1 →ₗ[ℤ] (P.blowUpEdge u v h).BoundaryH1 :=
  P.intersectionRange.liftQ
    ((P.blowUpEdge u v h).mkBoundaryH1.comp (blowUpEdgeBoundarySec u v))
    (fun x hx ↦ by
      rw [LinearMap.mem_ker, LinearMap.comp_apply, PlumbingGraph.mkBoundaryH1_eq_zero_iff,
        mem_intersectionRange_blowUpEdge_iff P h]
      simpa [blowUpEdgeBoundarySec_apply] using hx)

private lemma blowUpEdgeBoundaryFwd_apply_mk (P : PlumbingGraph V) (u v : V)
    (h : P.toSimpleGraph.Adj u v) (y : Option V → ℤ) :
    blowUpEdgeBoundaryFwd P u v h ((P.blowUpEdge u v h).mkBoundaryH1 y) =
      P.mkBoundaryH1 (blowUpEdgeBoundaryProj u v y) := by
  dsimp only [blowUpEdgeBoundaryFwd]
  have hmk : (P.blowUpEdge u v h).mkBoundaryH1 y =
      Submodule.Quotient.mk (p := (P.blowUpEdge u v h).intersectionRange) y := by
    rw [PlumbingGraph.mkBoundaryH1_def, Submodule.mkQ_apply]
  rw [hmk, Submodule.liftQ_apply, LinearMap.comp_apply]

private lemma blowUpEdgeBoundaryInv_apply_mk (P : PlumbingGraph V) (u v : V)
    (h : P.toSimpleGraph.Adj u v) (x : V → ℤ) :
    blowUpEdgeBoundaryInv P u v h (P.mkBoundaryH1 x) =
      (P.blowUpEdge u v h).mkBoundaryH1 (blowUpEdgeBoundarySec u v x) := by
  dsimp only [blowUpEdgeBoundaryInv]
  have hmk : P.mkBoundaryH1 x = Submodule.Quotient.mk (p := P.intersectionRange) x := by
    rw [PlumbingGraph.mkBoundaryH1_def, Submodule.mkQ_apply]
  rw [hmk, Submodule.liftQ_apply, LinearMap.comp_apply]

private lemma blowUpEdgeBoundaryFwd_inv (P : PlumbingGraph V) (u v : V)
    (h : P.toSimpleGraph.Adj u v) :
    (blowUpEdgeBoundaryFwd P u v h).comp (blowUpEdgeBoundaryInv P u v h) = LinearMap.id := by
  apply Submodule.linearMap_qext
  apply LinearMap.ext
  intro x
  simp only [LinearMap.comp_apply, LinearMap.id_apply]
  rw [← P.mkBoundaryH1_def, blowUpEdgeBoundaryInv_apply_mk, blowUpEdgeBoundaryFwd_apply_mk]
  have hcomp : blowUpEdgeBoundaryProj u v (blowUpEdgeBoundarySec u v x) = x := by
    change ((PlumbingGraph.blowUpEdgeCovectorEquiv u v).symm
      (PlumbingGraph.blowUpEdgeCovectorEquiv u v (x, 0))).1 = x
    rw [LinearEquiv.symm_apply_apply]
  rw [hcomp]

private lemma blowUpEdgeBoundaryInv_fwd (P : PlumbingGraph V) (u v : V)
    (h : P.toSimpleGraph.Adj u v) :
    (blowUpEdgeBoundaryInv P u v h).comp (blowUpEdgeBoundaryFwd P u v h) = LinearMap.id := by
  apply Submodule.linearMap_qext
  apply LinearMap.ext
  intro y
  simp only [LinearMap.comp_apply, LinearMap.id_apply]
  rw [← (P.blowUpEdge u v h).mkBoundaryH1_def, blowUpEdgeBoundaryFwd_apply_mk,
    blowUpEdgeBoundaryInv_apply_mk, PlumbingGraph.mkBoundaryH1_eq_iff,
    mem_intersectionRange_blowUpEdge_iff P h, map_sub, Prod.fst_sub]
  have h1 :
      ((PlumbingGraph.blowUpEdgeCovectorEquiv u v).symm
        (blowUpEdgeBoundarySec u v (blowUpEdgeBoundaryProj u v y))).1 =
        blowUpEdgeBoundaryProj u v y := by
    rw [blowUpEdgeBoundarySec_apply, LinearEquiv.symm_apply_apply]
  have h2 :
      ((PlumbingGraph.blowUpEdgeCovectorEquiv u v).symm y).1 =
        blowUpEdgeBoundaryProj u v y := rfl
  rw [h1, h2, sub_self]
  exact Submodule.zero_mem _

/-- Explicit `ℤ`-linear equivalence `(P.blowUpEdge u v h).BoundaryH1 ≃ₗ[ℤ] P.BoundaryH1`
induced by dual total-transform projection `y ↦ (w ↦ y (some w) + [w ∈ {u, v}] y none)`. -/
def boundaryH1BlowUpEdgeEquiv (P : PlumbingGraph V) (u v : V)
    (h : P.toSimpleGraph.Adj u v) :
    (P.blowUpEdge u v h).BoundaryH1 ≃ₗ[ℤ] P.BoundaryH1 :=
  LinearEquiv.ofLinearMap
    (blowUpEdgeBoundaryFwd P u v h)
    (blowUpEdgeBoundaryInv P u v h)
    (blowUpEdgeBoundaryFwd_inv P u v h)
    (blowUpEdgeBoundaryInv_fwd P u v h)

/-- Action of `boundaryH1BlowUpEdgeEquiv` on a quotient generator `mkBoundaryH1 y`. -/
@[simp]
theorem boundaryH1BlowUpEdgeEquiv_mk (P : PlumbingGraph V) (u v : V)
    (h : P.toSimpleGraph.Adj u v) (y : Option V → ℤ) :
    boundaryH1BlowUpEdgeEquiv P u v h ((P.blowUpEdge u v h).mkBoundaryH1 y) =
      P.mkBoundaryH1 (fun w ↦ y (some w) + if w = u ∨ w = v then y none else 0) := by
  change blowUpEdgeBoundaryFwd P u v h ((P.blowUpEdge u v h).mkBoundaryH1 y) = _
  rw [blowUpEdgeBoundaryFwd_apply_mk, blowUpEdgeBoundaryProj_apply]

/-- Action of `(boundaryH1BlowUpEdgeEquiv P u v h).symm` on a quotient generator `mkBoundaryH1 x`.
-/
@[simp]
theorem boundaryH1BlowUpEdgeEquiv_symm_mk (P : PlumbingGraph V) (u v : V)
    (h : P.toSimpleGraph.Adj u v) (x : V → ℤ) :
    (boundaryH1BlowUpEdgeEquiv P u v h).symm (P.mkBoundaryH1 x) =
      (P.blowUpEdge u v h).mkBoundaryH1 (PlumbingGraph.blowUpEdgeCovectorEquiv u v (x, 0)) := by
  change blowUpEdgeBoundaryInv P u v h (P.mkBoundaryH1 x) = _
  rw [blowUpEdgeBoundaryInv_apply_mk, blowUpEdgeBoundarySec_apply]

/-- **Boundary `H₁` and discriminant invariance under plumbing edge blow-up.** An edge blow-up
`P.blowUpEdge u v h` induces an explicit `ℤ`-linear equivalence of boundary homology groups
`BoundaryH1`, preserves `Nat.card BoundaryH1` and `IsUnimodular`, and when
`P.intersectionMatrix.det ≠ 0` identifies the discriminant groups of the negated plumbing
lattices. -/
theorem plumbingBlowUp_boundaryH1_iso (P : PlumbingGraph V) {u v : V}
    (h : P.toSimpleGraph.Adj u v) :
    Nonempty ((P.blowUpEdge u v h).BoundaryH1 ≃ₗ[ℤ] P.BoundaryH1) ∧
      Nat.card (P.blowUpEdge u v h).BoundaryH1 = Nat.card P.BoundaryH1 ∧
      ((P.blowUpEdge u v h).IsUnimodular ↔ P.IsUnimodular) ∧
      (P.intersectionMatrix.det ≠ 0 →
        Nonempty ((P.blowUpEdge u v h).negatedIntegralLattice.DiscriminantGroup ≃ₗ[ℤ]
          P.negatedIntegralLattice.DiscriminantGroup)) := by
  have heq := boundaryH1BlowUpEdgeEquiv P u v h
  have hcard : Nat.card (P.blowUpEdge u v h).BoundaryH1 = Nat.card P.BoundaryH1 :=
    Nat.card_congr heq.toEquiv
  have hdet := (plumbingBlowUp_det_signature_invariance P h ℝ).1
  have huni : (P.blowUpEdge u v h).IsUnimodular ↔ P.IsUnimodular := by
    rw [PlumbingGraph.isUnimodular_iff_natAbs_det_eq_one,
      PlumbingGraph.isUnimodular_iff_natAbs_det_eq_one, hdet, Int.natAbs_neg]
  refine ⟨⟨heq⟩, hcard, huni, fun hdet0 ↦ ?_⟩
  have hdet' : (P.blowUpEdge u v h).intersectionMatrix.det ≠ 0 := by
    rw [hdet, neg_ne_zero]
    exact hdet0
  exact ⟨((P.blowUpEdge u v h).boundaryH1LinearEquivDiscriminantGroup hdet').symm.trans
    (heq.trans (P.boundaryH1LinearEquivDiscriminantGroup hdet0))⟩

end PlumbingBlowUp

/-! ### 3. Exactness of Heegaard Periodic Domains, Arc Cycles, and Curve Homology -/

section HeegaardExactness

variable {n : ℕ} {Point : Type*} {Region : Type*} {Basepoint : Type*}

/-- Basepoint evaluation homomorphism `D ↦ (z ↦ D (H.basepoint z))` on `2`-chains of a
`HeegaardRegionSystem`. -/
def basepointEval (H : HeegaardRegionSystem n Point Region Basepoint) :
    (Region → ℤ) →+ (Basepoint → ℤ) where
  toFun D z := D (H.basepoint z)
  map_zero' := rfl
  map_add' _ _ := rfl

/-- Evaluating `basepointEval H` on a `2`-chain `D` at basepoint `z` returns `D (H.basepoint z)`.
-/
@[simp]
theorem basepointEval_apply (H : HeegaardRegionSystem n Point Region Basepoint)
    (D : Region → ℤ) (z : Basepoint) :
    basepointEval H D z = D (H.basepoint z) := by rfl

/-- **Periodic-domain and curve-cycle exactness (general basepoints).** For any
`HeegaardRegionSystem H`:
1. `P ∈ H.periodicDomains ↔ P ∈ (basepointEval H).ker ∧ H.domainBoundary P ∈ H.curveCycles`;
2. `H.domainBoundary.range ≤ H.arcCycles` and
   `H.arcRelations = H.curveCycles ⊔ H.domainBoundary.range`;
3. `CurveHomology.mk H c = 0 ↔`
   `(c : (Point → ℤ) × (Point → ℤ)) ∈ H.curveCycles ⊔ H.domainBoundary.range`;
4. `P ∈ H.periodicDomains` iff `P ∈ (basepointEval H).ker` and `H.domainBoundary P` vanishes in
   `H.arcCycles ⧸ H.curveCycles.addSubgroupOf H.arcCycles`. -/
theorem heegaardDomain_periodicCycle_exact (H : HeegaardRegionSystem n Point Region Basepoint) :
    (∀ P : Region → ℤ,
      P ∈ H.periodicDomains ↔
        P ∈ (basepointEval H).ker ∧ H.domainBoundary P ∈ H.curveCycles) ∧
    H.domainBoundary.range ≤ H.arcCycles ∧
    H.arcRelations = H.curveCycles ⊔ H.domainBoundary.range ∧
    (∀ c : H.arcCycles,
      HeegaardRegionSystem.CurveHomology.mk H c = 0 ↔
        (c : (Point → ℤ) × (Point → ℤ)) ∈ H.curveCycles ⊔ H.domainBoundary.range) ∧
    (∀ P : (basepointEval H).ker,
      (P : Region → ℤ) ∈ H.periodicDomains ↔
        QuotientAddGroup.mk' (H.curveCycles.addSubgroupOf H.arcCycles)
          ⟨H.domainBoundary P, by
            rw [HeegaardRegionSystem.mem_arcCycles_iff]
            simpa using H.boundary_boundary_eq_zero P⟩ = 0) := by
  have hper : ∀ P : Region → ℤ,
      P ∈ H.periodicDomains ↔
        P ∈ (basepointEval H).ker ∧ H.domainBoundary P ∈ H.curveCycles := by
    intro P
    rw [HeegaardRegionSystem.mem_periodicDomains_iff, AddMonoidHom.mem_ker,
      HeegaardRegionSystem.mem_curveCycles_iff, HeegaardRegionSystem.domainBoundary_apply]
    conv_rhs =>
      lhs
      rw [funext_iff]
      simp only [basepointEval_apply, Pi.zero_apply]
  have hdom_le : H.domainBoundary.range ≤ H.arcCycles := by
    rintro _ ⟨D, rfl⟩
    rw [HeegaardRegionSystem.mem_arcCycles_iff, HeegaardRegionSystem.domainBoundary_apply]
    exact H.boundary_boundary_eq_zero D
  have harcRel : H.arcRelations = H.curveCycles ⊔ H.domainBoundary.range := by
    ext c
    rw [HeegaardRegionSystem.mem_arcRelations_iff, AddSubgroup.mem_sup]
    constructor
    · rintro ⟨D, hD⟩
      exact ⟨c - H.domainBoundary D, hD, H.domainBoundary D, ⟨D, rfl⟩, sub_add_cancel _ _⟩
    · rintro ⟨e, he, _, ⟨D, rfl⟩, rfl⟩
      exact ⟨D, by simpa only [add_sub_cancel_right] using he⟩
  have hmk : ∀ c : H.arcCycles,
      HeegaardRegionSystem.CurveHomology.mk H c = 0 ↔
        (c : (Point → ℤ) × (Point → ℤ)) ∈ H.curveCycles ⊔ H.domainBoundary.range := by
    intro c
    rw [HeegaardRegionSystem.CurveHomology.mk_eq_zero_iff, harcRel]
  refine ⟨hper, hdom_le, harcRel, hmk, fun P ↦ ?_⟩
  change (P : Region → ℤ) ∈ H.periodicDomains ↔
    (QuotientAddGroup.mk ⟨H.domainBoundary P, _⟩ :
      H.arcCycles ⧸ H.curveCycles.addSubgroupOf H.arcCycles) = 0
  rw [QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_addSubgroupOf]
  simp only [hper P, P.property, true_and]

/-- **Exactness for singly-pointed Heegaard diagrams.** When
`[Nonempty Basepoint] [Subsingleton Basepoint]`, subtracting `D (H.basepoint z₀) • 1` preserves
`H.domainBoundary`, so pointed `2`-chains `(basepointEval H).ker` have the exact same boundary
image as all `2`-chains, `H.periodicDomains` equals the kernel of `domainBoundary` into
`H.arcCycles ⧸ H.curveCycles`, and `Subsingleton H.CurveHomology` holds iff
`H.arcCycles = H.curveCycles ⊔ H.domainBoundary.range`. -/
theorem heegaardDomain_periodicCycle_exact_singleton
    (H : HeegaardRegionSystem n Point Region Basepoint)
    [Nonempty Basepoint] [Subsingleton Basepoint] :
    (∀ D : Region → ℤ, ∃ D₀ ∈ (basepointEval H).ker, H.domainBoundary D₀ = H.domainBoundary D) ∧
    (H.domainBoundary.comp (basepointEval H).ker.subtype).range = H.domainBoundary.range ∧
    H.periodicDomains =
      AddSubgroup.comap H.domainBoundary H.curveCycles ⊓ (basepointEval H).ker ∧
    (Subsingleton H.CurveHomology ↔
      H.arcCycles = H.curveCycles ⊔ H.domainBoundary.range) := by
  have hlift : ∀ D : Region → ℤ,
      ∃ D₀ ∈ (basepointEval H).ker, H.domainBoundary D₀ = H.domainBoundary D := by
    intro D
    obtain ⟨z₀⟩ := ‹Nonempty Basepoint›
    refine ⟨D - D (H.basepoint z₀) • 1, ?_, ?_⟩
    · rw [AddMonoidHom.mem_ker, funext_iff]
      intro z
      simp [Subsingleton.elim z z₀]
    · have h1 : H.domainBoundary (1 : Region → ℤ) = 0 := by
        rw [HeegaardRegionSystem.domainBoundary_apply, H.alphaBoundary_one, H.betaBoundary_one]
        rfl
      rw [map_sub, map_zsmul, h1, smul_zero, sub_zero]
  have hrange : (H.domainBoundary.comp (basepointEval H).ker.subtype).range =
      H.domainBoundary.range := by
    apply le_antisymm
    · rintro _ ⟨⟨D, hD⟩, rfl⟩
      exact ⟨D, rfl⟩
    · rintro _ ⟨D, rfl⟩
      obtain ⟨D₀, hD₀, hEq⟩ := hlift D
      exact ⟨⟨D₀, hD₀⟩, hEq⟩
  have hper : H.periodicDomains =
      AddSubgroup.comap H.domainBoundary H.curveCycles ⊓ (basepointEval H).ker := by
    ext P
    rw [AddSubgroup.mem_inf, AddSubgroup.mem_comap]
    have h1 := (heegaardDomain_periodicCycle_exact H).1 P
    tauto
  have hsub : Subsingleton H.CurveHomology ↔
      H.arcCycles = H.curveCycles ⊔ H.domainBoundary.range := by
    have hrel := (heegaardDomain_periodicCycle_exact H).2.2.1
    rw [← hrel]
    constructor
    · intro hS
      apply le_antisymm _ H.arcRelations_le_arcCycles
      intro c hc
      have h0 : HeegaardRegionSystem.CurveHomology.mk H ⟨c, hc⟩ = 0 := Subsingleton.elim _ _
      exact (HeegaardRegionSystem.CurveHomology.mk_eq_zero_iff H).mp h0
    · intro heq
      refine ⟨fun x y ↦ ?_⟩
      obtain ⟨c, rfl⟩ := HeegaardRegionSystem.CurveHomology.mk_surjective H x
      obtain ⟨d, rfl⟩ := HeegaardRegionSystem.CurveHomology.mk_surjective H y
      rw [HeegaardRegionSystem.CurveHomology.mk_eq_mk_iff, ← heq]
      exact H.arcCycles.sub_mem c.2 d.2
  exact ⟨hlift, hrange, hper, hsub⟩

end HeegaardExactness

/-! ### 4. Concrete Non-Degenerate Witnesses -/

section Witnesses

private lemma a2Plumbing_adj_zero_one : a2Plumbing.toSimpleGraph.Adj (0 : Fin 2) 1 := by
  have h : a2Plumbing.intersectionMatrix 0 1 = 1 := by
    rw [a2Plumbing_intersectionMatrix]
    rfl
  rw [PlumbingGraph.intersectionMatrix_apply_of_ne a2Plumbing (by decide : (0 : Fin 2) ≠ 1)] at h
  by_contra hnot
  simp [hnot] at h

private theorem a2Plumbing_blowUpEdge_witness :
    ∃ h : a2Plumbing.toSimpleGraph.Adj (0 : Fin 2) 1,
      (a2Plumbing.blowUpEdge 0 1 h).IsNegativeDefinite ∧
      (a2Plumbing.blowUpEdge 0 1 h).intersectionMatrix.det = -3 ∧
      Matrix.signature
        ((a2Plumbing.blowUpEdge 0 1 h).intersectionMatrix.map (Int.castRingHom ℝ)) = -3 ∧
      Nat.card (a2Plumbing.blowUpEdge 0 1 h).BoundaryH1 = 3 ∧
      ¬ (a2Plumbing.blowUpEdge 0 1 h).IsUnimodular := by
  have h := a2Plumbing_adj_zero_one
  have ha2_det : a2Plumbing.intersectionMatrix.det = 3 := by
    rw [a2Plumbing_intersectionMatrix, Matrix.det_fin_two]
    norm_num
  have ha2_sig : Matrix.signature (a2Plumbing.intersectionMatrix.map (Int.castRingHom ℝ)) = -2 := by
    let C : Matrix (Fin 2) (Fin 2) ℝ := !![(1 : ℝ), 0; (1 / 2 : ℝ), 1]
    have hdiag :
        C * (a2Plumbing.intersectionMatrix.map (Int.castRingHom ℝ)) * Cᵀ =
          Matrix.diagonal ![(-2 : ℝ), (-3 / 2 : ℝ)] := by
      rw [a2Plumbing_intersectionMatrix]
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [C, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
      norm_num
    have hunit : IsUnit C.det := by
      rw [Matrix.det_fin_two]
      norm_num [C]
    rw [Matrix.signature_eq_of_congr_diagonal hunit hdiag, Fin.sum_univ_two]
    norm_num
  have hinv := plumbingBlowUp_det_signature_invariance a2Plumbing h ℝ
  have hiso := plumbingBlowUp_boundaryH1_iso a2Plumbing h
  have hcardA2 : Nat.card a2Plumbing.BoundaryH1 = 3 := by
    rw [PlumbingGraph.IsNegativeDefinite.natCard_boundaryH1 a2Plumbing_isNegativeDefinite,
      ha2_det]
    decide
  have hnotUni : ¬ a2Plumbing.IsUnimodular := by
    rw [PlumbingGraph.isUnimodular_iff_natAbs_det_eq_one, ha2_det]
    decide
  refine ⟨h, hinv.2.2.2.mpr a2Plumbing_isNegativeDefinite, ?_, ?_, ?_, ?_⟩
  · rw [hinv.1, ha2_det]
  · rw [hinv.2.2.1, ha2_sig]; norm_num
  · rw [hiso.2.1, hcardA2]
  · rw [hiso.2.2.1]; exact hnotUni

private theorem circleTimesSphere_periodicCycle_witness :
    (Pi.single (1 : Fin 3) (1 : ℤ) - Pi.single (2 : Fin 3) (1 : ℤ)) ∈
        (HeegaardRegionSystem.circleTimesSphere 0).periodicDomains ∧
      (Pi.single (1 : Fin 3) (1 : ℤ) - Pi.single (2 : Fin 3) (1 : ℤ)) ∈
        (basepointEval (HeegaardRegionSystem.circleTimesSphere 0)).ker ∧
      (HeegaardRegionSystem.circleTimesSphere 0).domainBoundary
          (Pi.single (1 : Fin 3) (1 : ℤ) - Pi.single (2 : Fin 3) (1 : ℤ)) ∈
        (HeegaardRegionSystem.circleTimesSphere 0).curveCycles ∧
      (![1, 0, 2] : Fin 3 → ℤ) ∈ (HeegaardRegionSystem.circleTimesSphere 1).periodicDomains ∧
      (![1, 0, 2] : Fin 3 → ℤ) ∈
        (basepointEval (HeegaardRegionSystem.circleTimesSphere 1)).ker ∧
      (HeegaardRegionSystem.circleTimesSphere 1).domainBoundary (![1, 0, 2] : Fin 3 → ℤ) ∈
        (HeegaardRegionSystem.circleTimesSphere 1).curveCycles := by
  have hp0 : (Pi.single (1 : Fin 3) (1 : ℤ) - Pi.single (2 : Fin 3) (1 : ℤ)) ∈
      (HeegaardRegionSystem.circleTimesSphere 0).periodicDomains := by
    rw [HeegaardRegionSystem.periodicDomains_circleTimesSphere_zero]
    exact AddSubgroup.mem_zmultiples _
  have hp1 : (![1, 0, 2] : Fin 3 → ℤ) ∈
      (HeegaardRegionSystem.circleTimesSphere 1).periodicDomains := by
    rw [HeegaardRegionSystem.periodicDomains_circleTimesSphere_one]
    exact AddSubgroup.mem_zmultiples _
  have h0 := (heegaardDomain_periodicCycle_exact (HeegaardRegionSystem.circleTimesSphere 0)).1
    (Pi.single (1 : Fin 3) (1 : ℤ) - Pi.single (2 : Fin 3) (1 : ℤ))
  have h1 := (heegaardDomain_periodicCycle_exact (HeegaardRegionSystem.circleTimesSphere 1)).1
    (![1, 0, 2] : Fin 3 → ℤ)
  exact ⟨hp0, (h0.mp hp0).1, (h0.mp hp0).2, hp1, (h1.mp hp1).1, (h1.mp hp1).2⟩

private theorem unknotThreeHalves_lensSpace_witness :
    let r : ℚ := 3 / 2
    have hr : r ≠ 0 := by norm_num
    have _ : NeZero r.num.natAbs := ⟨by norm_num [r]⟩
    let ℓ₀ : (ZMod r.num.natAbs)ˣ := 1
    let L := LensSpace r.num.natAbs (unknotRatLensWeights r hr ℓ₀)
    Nat.card (((singularChains ℤ).obj (TopCat.of L)).homology 1) = 3 ∧
      Nonempty (((singularChains ℤ).obj (TopCat.of L)).homology 1 ≃ₗ[ℤ] ZMod 3) := by
  let r : ℚ := 3 / 2
  have hr : r ≠ 0 := by norm_num
  have hnum : r.num.natAbs = 3 := by norm_num [r]
  have _ : NeZero r.num.natAbs := ⟨by rw [hnum]; decide⟩
  have hw := lensSpace_unknotRat_firstHomology hr (1 : (ZMod r.num.natAbs)ˣ)
  refine ⟨hw.1.trans hnum, ?_⟩
  rcases hw.2.2 with ⟨φ⟩
  exact ⟨φ.trans ((ZMod.ringEquivCongr hnum).toAddEquiv.toIntLinearEquiv)⟩

private theorem fareyEdge_two_thirds_three_fifths_witness :
    let M : Matrix (Fin 2) (Fin 2) ℤ := !![2, 3; 3, 5]
    ∃ A : Matrix.SpecialLinearGroup (Fin 2) ℤ,
      (A : Matrix (Fin 2) (Fin 2) ℤ) = M ∧
      Matrix.SpecialLinearGroup.toGL A • slopeOfValue ∞ = slopeOfValue ((2 / 3 : ℚ) : OnePoint ℚ) ∧
      Matrix.SpecialLinearGroup.toGL A • slopeOfValue (0 : ℚ) =
        slopeOfValue ((3 / 5 : ℚ) : OnePoint ℚ) ∧
      Slope.distance (slopeOfValue ((2 / 3 : ℚ) : OnePoint ℚ))
        (slopeOfValue ((3 / 5 : ℚ) : OnePoint ℚ)) = 1 := by
  let M : Matrix (Fin 2) (Fin 2) ℤ := !![2, 3; 3, 5]
  have hdet : M.det = 1 := by rw [Matrix.det_fin_two]; norm_num [M]
  let A : Matrix.SpecialLinearGroup (Fin 2) ℤ := ⟨M, hdet⟩
  have hs1 : Matrix.SpecialLinearGroup.toGL A • slopeOfValue ∞ =
      slopeOfValue ((2 / 3 : ℚ) : OnePoint ℚ) := by
    rw [slopeOfValue_infty, Slope.smul_mk, slopeOfValue_coe]
    refine Slope.mk_eq_mk _ _ (Or.inl ?_)
    rw [glProdEquiv_toGL_one_zero A]
    ext <;> norm_num [A, M]
  have hs2 : Matrix.SpecialLinearGroup.toGL A • slopeOfValue (0 : ℚ) =
      slopeOfValue ((3 / 5 : ℚ) : OnePoint ℚ) := by
    rw [slopeOfValue_zero, Slope.smul_mk, slopeOfValue_coe]
    refine Slope.mk_eq_mk _ _ (Or.inl ?_)
    rw [glProdEquiv_toGL_zero_one A]
    ext <;> norm_num [A, M]
  exact ⟨A, rfl, hs1, hs2, distance_two_thirds_three_fifths⟩

end Witnesses

end PaperLib.LowDimTopology.SurgeryPlumbingInterop
