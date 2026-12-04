/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicTopology.SimplicialComplex.BarycentricHomotopy

/-!
# Barycentric Subdivision Chain Homotopy (General Order) and Natural Cohomology Invariance

Transports the combinatorial barycentric subdivision chain map `sd` and chain homotopy `T` from
`orderedBarycentricSubdivision K` to `TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision K`
equipped with any `LinearOrder` on `TauCeti.SetLike.Face K`, and dualizes to produce a canonical
`R`-linear cohomology isomorphism `H^n(K; R) ≃ₗ[R] H^n(barycentricSubdivision K; R)` whose
underlying linear map is the pullback along `maxVertexMapOnVertexComplex`, making it strictly
natural with respect to subcomplex inclusions `K' ≤ K`. All results are proved unconditionally
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `PreAbstractSimplicialComplex.subdivisionChainMap`: transported subdivision chain map for any
  `LinearOrder` on `TauCeti.SetLike.Face K`.
* `PreAbstractSimplicialComplex.subdivisionChainHomotopy`: transported subdivision chain homotopy
  for any `LinearOrder` on `TauCeti.SetLike.Face K`.
* `PreAbstractSimplicialComplex.cohomologyEquivOrderedBarycentric`: canonical `R`-linear
  cohomology isomorphism
  `SimplicialCohomology K R n ≃ₗ[R] (orderedBarycentricSubdivision K).SimplicialCohomology R n`.
* `PreAbstractSimplicialComplex.cohomologyEquivBarycentric`: canonical `R`-linear cohomology
  isomorphism for any `LinearOrder` on `TauCeti.SetLike.Face K`.
* `PreAbstractSimplicialComplex.barycentricSubdivisionInclusionOnVertexComplex`: active-vertex
  simplicial map on barycentric subdivisions induced by `K' ≤ K`.

## Main results

* `PreAbstractSimplicialComplex.boundary_comp_subdivisionChainMap`,
  `PreAbstractSimplicialComplex.map_maxVertexMap_comp_subdivisionChainMap`,
  `PreAbstractSimplicialComplex.subdivisionChainHomotopy_zero`,
  `PreAbstractSimplicialComplex.subdivisionChainHomotopy_succ`: chain-map, left-inverse, and
  chain-homotopy equations for an arbitrary linear order on faces.
* `PreAbstractSimplicialComplex.cohomologyEquivOrderedBarycentric_toLinearMap`,
  `PreAbstractSimplicialComplex.cohomologyEquivBarycentric_toLinearMap`: identification of the
  underlying linear maps with pullback along the max-vertex map.
* `PreAbstractSimplicialComplex.barycentricSubdivisionInclusionOnVertexComplex_apply`,
  `PreAbstractSimplicialComplex.cohomologyEquivBarycentric_natural`: strict naturality of
  `cohomologyEquivBarycentric` under subcomplex inclusions `K' ≤ K`.
* `PreAbstractSimplicialComplex.finrank_barycentricSubdivision_standardSuccSimplexBoundary_one`:
  `1`-dimensional first cohomology witness for `barycentricSubdivision (∂Δ²)`.

## References

* J. R. Munkres, *Elements of Algebraic Topology*, CRC Press, 2018,
  doi:10.1201/9780429493911.
* E. H. Spanier, *Algebraic Topology*, Springer, 1981,
  doi:10.1007/978-1-4684-9322-1.
* A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2002,
  ISBN 0-521-79540-0.

## Tags

simplicial complex, barycentric subdivision, chain homotopy, simplicial cohomology, naturality
-/

public section

noncomputable section

open AbstractSimplicialComplex

universe u v

namespace PreAbstractSimplicialComplex

private def redecMap {ι₁ ι₂ : Type*} {d₁ d₂ : DecidableEq ι₂}
    {A : PreAbstractSimplicialComplex ι₁} {B : PreAbstractSimplicialComplex ι₂}
    (f : @SimplicialMap ι₁ ι₂ d₁ A B) : @SimplicialMap ι₁ ι₂ d₂ A B :=
  Subsingleton.elim d₁ d₂ ▸ f

private theorem coe_redecMap {ι₁ ι₂ : Type*} {d₁ d₂ : DecidableEq ι₂}
    {A : PreAbstractSimplicialComplex ι₁} {B : PreAbstractSimplicialComplex ι₂}
    (f : @SimplicialMap ι₁ ι₂ d₁ A B) :
    ⇑(redecMap (d₂ := d₂) f) = ⇑f := by
  cases Subsingleton.elim d₁ d₂; rfl

/-! ### 1. General-Order Subdivision Chain Homotopy over Any Ring `R` -/

section GeneralOrderChainHomotopy

variable {α : Type u} [LinearOrder α]

private def toBaryMap (K : PreAbstractSimplicialComplex α)
    (lo : LinearOrder (TauCeti.SetLike.Face K)) :
    @SimplicialMap (OrderedFace K) (TauCeti.SetLike.Face K) lo.toDecidableEq
      (orderedBarycentricSubdivision K).toPreAbstractSimplicialComplex
      (TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision
        K).toPreAbstractSimplicialComplex :=
  @SimplicialEquiv.toSimplicialMap _ _ _ _ lo.toDecidableEq (orderedBarycentricSubdivisionEquiv K)

private def fromBaryMap (K : PreAbstractSimplicialComplex α) :
    SimplicialMap
      (TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision
        K).toPreAbstractSimplicialComplex
      (orderedBarycentricSubdivision K).toPreAbstractSimplicialComplex :=
  (orderedBarycentricSubdivisionEquiv K).symm.toSimplicialMap

private theorem toBaryMap_comp_fromBaryMap (K : PreAbstractSimplicialComplex α)
    (lo : LinearOrder (TauCeti.SetLike.Face K)) :
    @SimplicialMap.comp _ _ _ LinearOrder.toDecidableEq lo.toDecidableEq _ _ _
      (toBaryMap K lo) (fromBaryMap K) = @SimplicialMap.id _ lo.toDecidableEq _ := by
  apply DFunLike.ext; intro σ
  simp [toBaryMap, fromBaryMap, SimplicialEquiv.toSimplicialMap_apply]

private theorem maxVertexMapOrdered_comp_toBaryMap (K : PreAbstractSimplicialComplex α)
    (lo : LinearOrder (TauCeti.SetLike.Face K)) :
    @SimplicialMap.comp _ _ _ lo.toDecidableEq LinearOrder.toDecidableEq _ _ _
      (maxVertexMapOrdered K) (toBaryMap K lo) = orderedMaxVertexMap K := by
  apply DFunLike.ext; intro σ; apply Subtype.ext
  simp [toBaryMap, SimplicialEquiv.toSimplicialMap_apply]

private theorem orderedMaxVertexMap_comp_fromBaryMap (K : PreAbstractSimplicialComplex α) :
    @SimplicialMap.comp _ _ _ LinearOrder.toDecidableEq LinearOrder.toDecidableEq _ _ _
      (orderedMaxVertexMap K) (fromBaryMap K) = maxVertexMapOrdered K := by
  apply DFunLike.ext; intro σ; apply Subtype.ext
  simp [fromBaryMap, SimplicialEquiv.toSimplicialMap_apply]

/-- The combinatorial barycentric subdivision chain map landing in
`TauCeti.OrderedSimplicialChain (barycentricSubdivision K) R n` for any `LinearOrder` on
`TauCeti.SetLike.Face K`. -/
def subdivisionChainMap (K : PreAbstractSimplicialComplex α)
    (lo : LinearOrder (TauCeti.SetLike.Face K)) (R : Type v) [Ring R] (n : ℕ) :
    TauCeti.OrderedSimplicialChain K.vertexComplex R n →ₗ[R]
      @TauCeti.OrderedSimplicialChain (TauCeti.SetLike.Face K)
        (TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision K) R _ n :=
  (@TauCeti.OrderedSimplicialChain.map (OrderedFace K) _ _ (TauCeti.SetLike.Face K) lo _ R _
    (toBaryMap K lo) n).comp (orderedSubdivisionChainMap K R n)

/-- `subdivisionChainMap` commutes with the ordered simplicial boundary. -/
theorem boundary_comp_subdivisionChainMap (K : PreAbstractSimplicialComplex α)
    (lo : LinearOrder (TauCeti.SetLike.Face K)) (R : Type v) [Ring R] (n : ℕ) :
    (@TauCeti.OrderedSimplicialChain.boundary (TauCeti.SetLike.Face K) lo
        (TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision K) R _ n).comp
        (subdivisionChainMap K lo R (n + 1)) =
      (subdivisionChainMap K lo R n).comp (TauCeti.OrderedSimplicialChain.boundary R n) := by
  rw [subdivisionChainMap, subdivisionChainMap, ← LinearMap.comp_assoc,
    @TauCeti.OrderedSimplicialChain.boundary_comp_map _ _ _ _ lo _ R _ (toBaryMap K lo) n,
    LinearMap.comp_assoc, boundary_comp_orderedSubdivisionChainMap K R n, ← LinearMap.comp_assoc]

/-- `maxVertexMapOrdered K` is a strict left inverse to `subdivisionChainMap` on chains. -/
theorem map_maxVertexMap_comp_subdivisionChainMap (K : PreAbstractSimplicialComplex α)
    (lo : LinearOrder (TauCeti.SetLike.Face K)) (R : Type v) [Ring R] (n : ℕ) :
    (@TauCeti.OrderedSimplicialChain.map (TauCeti.SetLike.Face K) lo _ K.vertices _ _ R _
        (maxVertexMapOrdered K) n).comp (subdivisionChainMap K lo R n) = LinearMap.id := by
  let _ : LinearOrder (TauCeti.SetLike.Face K) := lo
  rw [subdivisionChainMap, ← LinearMap.comp_assoc,
    ← TauCeti.OrderedSimplicialChain.map_comp (R := R) (f := toBaryMap K lo)
      (maxVertexMapOrdered K) n,
    maxVertexMapOrdered_comp_toBaryMap]
  exact map_orderedMaxVertexMap_comp_orderedSubdivisionChainMap K R n

/-- Explicit chain homotopy on `TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision K`
for any `LinearOrder` on `TauCeti.SetLike.Face K`. -/
def subdivisionChainHomotopy (K : PreAbstractSimplicialComplex α)
    (lo : LinearOrder (TauCeti.SetLike.Face K)) (R : Type v) [Ring R] (n : ℕ) :
    @TauCeti.OrderedSimplicialChain (TauCeti.SetLike.Face K)
      (TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision K) R _ n →ₗ[R]
    @TauCeti.OrderedSimplicialChain (TauCeti.SetLike.Face K)
      (TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision K) R _ (n + 1) :=
  (@TauCeti.OrderedSimplicialChain.map _ _ _ _ lo _ R _ (toBaryMap K lo) (n + 1)).comp
    ((orderedSubdivisionChainHomotopy K R n).comp
      (@TauCeti.OrderedSimplicialChain.map _ lo _ _ _ _ R _ (fromBaryMap K) n))

/-- Degree-`0` chain homotopy equation on `barycentricSubdivision K`. -/
theorem subdivisionChainHomotopy_zero (K : PreAbstractSimplicialComplex α)
    (lo : LinearOrder (TauCeti.SetLike.Face K)) (R : Type v) [Ring R] :
    (@TauCeti.OrderedSimplicialChain.boundary _ lo
        (TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision K) R _ 0).comp
        (subdivisionChainHomotopy K lo R 0) =
      LinearMap.id -
        (subdivisionChainMap K lo R 0).comp
          (@TauCeti.OrderedSimplicialChain.map _ lo _ _ _ _ R _ (maxVertexMapOrdered K) 0) := by
  let _ : LinearOrder (TauCeti.SetLike.Face K) := lo
  let fT := TauCeti.OrderedSimplicialChain.map R (toBaryMap K lo) 0
  let fF := TauCeti.OrderedSimplicialChain.map R (fromBaryMap K) 0
  have h0 : (TauCeti.OrderedSimplicialChain.boundary R 0).comp
      (subdivisionChainHomotopy K lo R 0) =
      fT.comp ((TauCeti.OrderedSimplicialChain.boundary R 0 ∘ₗ
        orderedSubdivisionChainHomotopy K R 0).comp fF) := by
    rw [subdivisionChainHomotopy, ← LinearMap.comp_assoc,
      TauCeti.OrderedSimplicialChain.boundary_comp_map,
      LinearMap.comp_assoc, LinearMap.comp_assoc]
  rw [h0, orderedSubdivisionChainHomotopy_zero K R, LinearMap.sub_comp, LinearMap.comp_sub,
    LinearMap.id_comp,
    ← TauCeti.OrderedSimplicialChain.map_comp (R := R) (f := fromBaryMap K) (toBaryMap K lo) 0,
    toBaryMap_comp_fromBaryMap, TauCeti.OrderedSimplicialChain.map_id]
  congr 1
  simp only [subdivisionChainMap, fT, fF, LinearMap.comp_assoc]
  congr 2
  rw [← TauCeti.OrderedSimplicialChain.map_comp (R := R) (f := fromBaryMap K)
      (orderedMaxVertexMap K) 0,
    orderedMaxVertexMap_comp_fromBaryMap]

/-- Positive-degree chain homotopy equation on `barycentricSubdivision K`. -/
theorem subdivisionChainHomotopy_succ (K : PreAbstractSimplicialComplex α)
    (lo : LinearOrder (TauCeti.SetLike.Face K)) (R : Type v) [Ring R] (n : ℕ) :
    (@TauCeti.OrderedSimplicialChain.boundary _ lo
        (TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision K) R _ (n + 1)).comp
        (subdivisionChainHomotopy K lo R (n + 1)) +
      (subdivisionChainHomotopy K lo R n).comp
        (@TauCeti.OrderedSimplicialChain.boundary _ lo
          (TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision K) R _ n) =
      LinearMap.id -
        (subdivisionChainMap K lo R (n + 1)).comp
          (@TauCeti.OrderedSimplicialChain.map _ lo _ _ _ _ R _
            (maxVertexMapOrdered K) (n + 1)) := by
  let _ : LinearOrder (TauCeti.SetLike.Face K) := lo
  let fT := TauCeti.OrderedSimplicialChain.map R (toBaryMap K lo) (n + 1)
  let fF := TauCeti.OrderedSimplicialChain.map R (fromBaryMap K) (n + 1)
  have h1 : (TauCeti.OrderedSimplicialChain.boundary R (n + 1)).comp
      (subdivisionChainHomotopy K lo R (n + 1)) =
      fT.comp ((TauCeti.OrderedSimplicialChain.boundary R (n + 1) ∘ₗ
        orderedSubdivisionChainHomotopy K R (n + 1)).comp fF) := by
    rw [subdivisionChainHomotopy, ← LinearMap.comp_assoc,
      TauCeti.OrderedSimplicialChain.boundary_comp_map,
      LinearMap.comp_assoc, LinearMap.comp_assoc]
  have h2 : (subdivisionChainHomotopy K lo R n).comp
      (TauCeti.OrderedSimplicialChain.boundary R n) =
      fT.comp ((orderedSubdivisionChainHomotopy K R n ∘ₗ
        TauCeti.OrderedSimplicialChain.boundary R n).comp fF) := by
    rw [subdivisionChainHomotopy, LinearMap.comp_assoc, LinearMap.comp_assoc,
      ← TauCeti.OrderedSimplicialChain.boundary_comp_map]
    simp only [LinearMap.comp_assoc, fT, fF]
  rw [h1, h2, ← LinearMap.comp_add, ← LinearMap.add_comp,
    orderedSubdivisionChainHomotopy_succ K R n, LinearMap.sub_comp, LinearMap.comp_sub,
    LinearMap.id_comp,
    ← TauCeti.OrderedSimplicialChain.map_comp (R := R) (f := fromBaryMap K) (toBaryMap K lo)
      (n + 1),
    toBaryMap_comp_fromBaryMap, TauCeti.OrderedSimplicialChain.map_id]
  congr 1
  simp only [subdivisionChainMap, fT, fF, LinearMap.comp_assoc]
  congr 2
  rw [← TauCeti.OrderedSimplicialChain.map_comp (R := R) (f := fromBaryMap K)
      (orderedMaxVertexMap K) (n + 1),
    orderedMaxVertexMap_comp_fromBaryMap]

end GeneralOrderChainHomotopy

/-! ### 2. Natural Cohomology Isomorphism Under Barycentric Subdivision -/

section CohomologyInvariance

variable {α : Type u} [LinearOrder α]

private def orderedSubdivisionCohomologyKer (K : PreAbstractSimplicialComplex α)
    (R : Type v) [Ring R] (n : ℕ) :
    LinearMap.ker ((orderedBarycentricSubdivision K).orderedCoboundary R n) →ₗ[R]
      LinearMap.ker (K.vertexComplex.orderedCoboundary R n) :=
  (orderedSubdivisionCochainMap K R n).restrict fun y hy ↦ by
    rw [LinearMap.mem_ker] at hy ⊢
    have hc := LinearMap.congr_fun
      (orderedCoboundary_comp_orderedSubdivisionCochainMap K R n) y
    simp only [LinearMap.comp_apply] at hc
    rw [hc, hy, map_zero]

private def orderedSubdivisionCohomologyMap (K : PreAbstractSimplicialComplex α)
    (R : Type v) [Ring R] (n : ℕ) :
    (orderedBarycentricSubdivision K).SimplicialCohomology R n →ₗ[R]
      SimplicialCohomology K R n :=
  Submodule.mapQ _ _ (orderedSubdivisionCohomologyKer K R n) (by
    rintro ⟨y, hy⟩ hyb
    simp only [Submodule.mem_comap, Submodule.coe_subtype, LinearMap.mem_range] at hyb ⊢
    cases n with
    | zero =>
      obtain ⟨_, hu⟩ := hyb
      simp only [orderedInCoboundary_zero, LinearMap.zero_apply] at hu ⊢
      exact ⟨fun p ↦ PEmpty.elim p, by simp [orderedSubdivisionCohomologyKer, ← hu]⟩
    | succ m =>
      obtain ⟨u, hu⟩ := hyb
      let u' : (orderedBarycentricSubdivision K).OrderedSimplicialCochain R m := u
      have hu' : (orderedBarycentricSubdivision K).orderedCoboundary R m u' = y := hu
      refine ⟨orderedSubdivisionCochainMap K R m u', ?_⟩
      change K.vertexComplex.orderedCoboundary R m (orderedSubdivisionCochainMap K R m u') =
        orderedSubdivisionCochainMap K R (m + 1) y
      have hc := LinearMap.congr_fun
        (orderedCoboundary_comp_orderedSubdivisionCochainMap K R m) u'
      simp only [LinearMap.comp_apply] at hc
      rw [hc, hu'])

private theorem cohomologyMap_orderedMaxVertexMap_comp_subdivision
    (K : PreAbstractSimplicialComplex α) (R : Type v) [Ring R] (n : ℕ) :
    (AbstractSimplicialComplex.cohomologyMap R (orderedMaxVertexMap K) n).comp
        (orderedSubdivisionCohomologyMap K R n) = LinearMap.id := by
  apply Submodule.linearMap_qext; ext ⟨y, hy⟩
  change AbstractSimplicialComplex.cohomologyMap R (orderedMaxVertexMap K) n
      (orderedSubdivisionCohomologyMap K R n (Submodule.Quotient.mk ⟨y, hy⟩)) =
    Submodule.Quotient.mk ⟨y, hy⟩
  have hsd_mk : orderedSubdivisionCohomologyMap K R n (Submodule.Quotient.mk ⟨y, hy⟩) =
      Submodule.Quotient.mk (orderedSubdivisionCohomologyKer K R n ⟨y, hy⟩) := rfl
  rw [hsd_mk, AbstractSimplicialComplex.cohomologyMap_mk, Submodule.Quotient.eq]
  simp only [Submodule.mem_comap, Submodule.coe_subtype, Submodule.coe_sub, LinearMap.mem_range]
  cases n with
  | zero =>
    have h0 := LinearMap.congr_fun (orderedSubdivisionCochainHomotopy_zero K R) y
    simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply,
      LinearMap.mem_ker.mp hy, map_zero] at h0
    have heq : AbstractSimplicialComplex.cochainMap R (orderedMaxVertexMap K) 0
        (orderedSubdivisionCochainMap K R 0 y) - y = 0 := by
      rw [← neg_sub, h0.symm, neg_zero]
    exact ⟨fun p ↦ PEmpty.elim p,
      by simp [orderedInCoboundary_zero, orderedSubdivisionCohomologyKer, heq]⟩
  | succ m =>
    have hm := LinearMap.congr_fun (orderedSubdivisionCochainHomotopy_succ K R m) y
    simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.sub_apply,
      LinearMap.id_apply, LinearMap.mem_ker.mp hy, map_zero, zero_add] at hm
    refine ⟨-(orderedSubdivisionCochainHomotopy K R m y), ?_⟩
    change (orderedBarycentricSubdivision K).orderedCoboundary R m
      (-(orderedSubdivisionCochainHomotopy K R m y)) = _
    rw [map_neg, hm, neg_sub]
    rfl

private theorem subdivision_comp_cohomologyMap_orderedMaxVertexMap
    (K : PreAbstractSimplicialComplex α) (R : Type v) [Ring R] (n : ℕ) :
    (orderedSubdivisionCohomologyMap K R n).comp
        (AbstractSimplicialComplex.cohomologyMap R (orderedMaxVertexMap K) n) = LinearMap.id := by
  apply Submodule.linearMap_qext; ext ⟨x, hx⟩
  change orderedSubdivisionCohomologyMap K R n
      (AbstractSimplicialComplex.cohomologyMap R (orderedMaxVertexMap K) n
        (Submodule.Quotient.mk ⟨x, hx⟩)) = Submodule.Quotient.mk ⟨x, hx⟩
  rw [AbstractSimplicialComplex.cohomologyMap_mk]
  change Submodule.Quotient.mk (orderedSubdivisionCohomologyKer K R n _) =
    Submodule.Quotient.mk ⟨x, hx⟩
  congr 1; apply Subtype.ext
  simpa [orderedSubdivisionCohomologyKer, LinearMap.comp_apply] using
    LinearMap.congr_fun (orderedSubdivisionCochainMap_comp_cochainMap K R n) x

/-- Canonical `R`-linear cohomology isomorphism
`H^n(K; R) ≃ₗ[R] H^n(orderedBarycentricSubdivision K; R)`, whose underlying linear map is the
pullback along `orderedMaxVertexMap K`. -/
def cohomologyEquivOrderedBarycentric (K : PreAbstractSimplicialComplex α)
    (R : Type v) [Ring R] (n : ℕ) :
    SimplicialCohomology K R n ≃ₗ[R] (orderedBarycentricSubdivision K).SimplicialCohomology R n :=
  LinearEquiv.ofLinearMap
    (AbstractSimplicialComplex.cohomologyMap R (orderedMaxVertexMap K) n)
    (orderedSubdivisionCohomologyMap K R n)
    (cohomologyMap_orderedMaxVertexMap_comp_subdivision K R n)
    (subdivision_comp_cohomologyMap_orderedMaxVertexMap K R n)

/-- The underlying `R`-linear map of `cohomologyEquivOrderedBarycentric` is pullback along
`orderedMaxVertexMap`. -/
@[simp] theorem cohomologyEquivOrderedBarycentric_toLinearMap (K : PreAbstractSimplicialComplex α)
    (R : Type v) [Ring R] (n : ℕ) :
    (cohomologyEquivOrderedBarycentric K R n).toLinearMap =
      AbstractSimplicialComplex.cohomologyMap R (orderedMaxVertexMap K) n := by
  rfl

private def abstractCohomologyEquivOfInverseMaps
    {ι₁ ι₂ : Type*} [LinearOrder ι₁] [LinearOrder ι₂]
    {A : AbstractSimplicialComplex ι₁} {B : AbstractSimplicialComplex ι₂}
    (f : SimplicialMap B.toPreAbstractSimplicialComplex A.toPreAbstractSimplicialComplex)
    (g : SimplicialMap A.toPreAbstractSimplicialComplex B.toPreAbstractSimplicialComplex)
    (hgf : ∀ x, g (f x) = x) (hfg : ∀ y, f (g y) = y)
    (R : Type v) [Ring R] (n : ℕ) :
    A.SimplicialCohomology R n ≃ₗ[R] B.SimplicialCohomology R n :=
  LinearEquiv.ofLinearMap
    (AbstractSimplicialComplex.cohomologyMap R f n)
    (AbstractSimplicialComplex.cohomologyMap R g n)
    (by
      rw [← AbstractSimplicialComplex.cohomologyMap_comp]
      have hid : g.comp f = SimplicialMap.id B.toPreAbstractSimplicialComplex := by
        apply DFunLike.ext; intro x; simp [hgf x]
      rw [hid, AbstractSimplicialComplex.cohomologyMap_id])
    (by
      rw [← AbstractSimplicialComplex.cohomologyMap_comp]
      have hid : f.comp g = SimplicialMap.id A.toPreAbstractSimplicialComplex := by
        apply DFunLike.ext; intro y; simp [hfg y]
      rw [hid, AbstractSimplicialComplex.cohomologyMap_id])

private def toBaryVertEquiv (K : PreAbstractSimplicialComplex α)
    (lo : LinearOrder (TauCeti.SetLike.Face K)) :
    SimplicialEquiv (orderedBarycentricSubdivision K).toPreAbstractSimplicialComplex
      (@PreAbstractSimplicialComplex.vertexComplex (TauCeti.SetLike.Face K) lo.toDecidableEq
        (TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision
          K).toPreAbstractSimplicialComplex).toPreAbstractSimplicialComplex :=
  (orderedBarycentricSubdivisionEquiv K).trans
    (@AbstractSimplicialComplex.vertexComplexEquiv _ lo.toDecidableEq
      (TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision K))

/-- Canonical `R`-linear cohomology isomorphism
`H^n(K; R) ≃ₗ[R] H^n(barycentricSubdivision K; R)` for any `LinearOrder` on
`TauCeti.SetLike.Face K`, whose underlying linear map is `cohomologyMap` of
`maxVertexMapOnVertexComplex K lo`. -/
def cohomologyEquivBarycentric (K : PreAbstractSimplicialComplex α)
    (lo : LinearOrder (TauCeti.SetLike.Face K)) (R : Type v) [Ring R] (n : ℕ) :
    SimplicialCohomology K R n ≃ₗ[R]
      @SimplicialCohomology (TauCeti.SetLike.Face K) lo
        (TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision
          K).toPreAbstractSimplicialComplex R _ n :=
  let toMap := (toBaryVertEquiv K lo).symm.toSimplicialMap
  let fromMap := @SimplicialEquiv.toSimplicialMap _ _ _ _
    (@Subtype.instLinearOrder _ lo _).toDecidableEq (toBaryVertEquiv K lo)
  let eTrans : (orderedBarycentricSubdivision K).SimplicialCohomology R n ≃ₗ[R]
      @SimplicialCohomology (TauCeti.SetLike.Face K) lo
        (TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision
          K).toPreAbstractSimplicialComplex R _ n :=
    @abstractCohomologyEquivOfInverseMaps _ _ _ (@Subtype.instLinearOrder _ lo _) _ _
      toMap fromMap
      (fun v ↦ by simp [fromMap, toMap, SimplicialEquiv.toSimplicialMap_apply])
      (fun v ↦ by simp [fromMap, toMap, SimplicialEquiv.toSimplicialMap_apply])
      R _ n
  (cohomologyEquivOrderedBarycentric K R n).trans eTrans

/-- The underlying linear map of `cohomologyEquivBarycentric` is precisely the contravariant
cohomology map induced by `maxVertexMapOnVertexComplex K lo`. -/
theorem cohomologyEquivBarycentric_toLinearMap (K : PreAbstractSimplicialComplex α)
    (lo : LinearOrder (TauCeti.SetLike.Face K)) (R : Type v) [Ring R] (n : ℕ) :
    (cohomologyEquivBarycentric K lo R n).toLinearMap =
      @cohomologyMap (TauCeti.SetLike.Face K) α lo _
        (TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision
          K).toPreAbstractSimplicialComplex K R _
        (maxVertexMapOnVertexComplex K lo) n := by
  let _ : LinearOrder (TauCeti.SetLike.Face K) := lo
  let toMap := (toBaryVertEquiv K lo).symm.toSimplicialMap
  change (AbstractSimplicialComplex.cohomologyMap R toMap n).comp
      (AbstractSimplicialComplex.cohomologyMap R (orderedMaxVertexMap K) n) = _
  rw [← AbstractSimplicialComplex.cohomologyMap_comp]
  symm
  refine cohomologyMap_eq_abstract R (maxVertexMapOnVertexComplex K lo)
    (@SimplicialMap.comp _ _ _ LinearOrder.toDecidableEq LinearOrder.toDecidableEq _ _ _
      (orderedMaxVertexMap K) toMap) (fun v ↦ ?_) n
  have hv : toMap v = ⟨v.1⟩ := by
    have h1 : (toBaryVertEquiv K lo) (toMap v) = v := by
      simp [toMap, SimplicialEquiv.toSimplicialMap_apply]
    have h2 : (toBaryVertEquiv K lo) ⟨v.1⟩ = v := by
      apply Subtype.ext
      simp [toBaryVertEquiv, SimplicialEquiv.trans_apply]
    have h3 := congrArg (toBaryVertEquiv K lo).symm (h1.trans h2.symm)
    simpa [SimplicialEquiv.symm_apply_apply] using h3
  apply Subtype.ext
  simp [hv]

/-- Active-vertex simplicial map on barycentric subdivisions induced by a subcomplex inclusion
`h : K' ≤ K`, typed with arbitrary linear orders `lo` on `Face K` and `lo'` on `Face K'`. -/
def barycentricSubdivisionInclusionOnVertexComplex {K' K : PreAbstractSimplicialComplex α}
    (h : K' ≤ K) (lo : LinearOrder (TauCeti.SetLike.Face K))
    (lo' : LinearOrder (TauCeti.SetLike.Face K')) :
    @SimplicialMap
      (TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision
        K').toPreAbstractSimplicialComplex.vertices
      (TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision
        K).toPreAbstractSimplicialComplex.vertices
      (@Subtype.instDecidableEq _ _ lo.toDecidableEq)
      (@PreAbstractSimplicialComplex.vertexComplex _ lo'.toDecidableEq
        (TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision
          K').toPreAbstractSimplicialComplex).toPreAbstractSimplicialComplex
      (@PreAbstractSimplicialComplex.vertexComplex _ lo.toDecidableEq
        (TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision
          K).toPreAbstractSimplicialComplex).toPreAbstractSimplicialComplex :=
  @SimplicialMap.onVertexComplex _ _ lo'.toDecidableEq
    (TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision
      K').toPreAbstractSimplicialComplex
    (TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision
      K).toPreAbstractSimplicialComplex
    lo.toDecidableEq
    (redecMap (TauCeti.PreAbstractSimplicialComplex.SimplicialMap.barycentricSubdivisionMap
      (SimplicialMap.inclusion h)))

/-- Pointwise evaluation of `barycentricSubdivisionInclusionOnVertexComplex`. -/
@[simp] theorem barycentricSubdivisionInclusionOnVertexComplex_apply
    {K' K : PreAbstractSimplicialComplex α} (h : K' ≤ K)
    (lo : LinearOrder (TauCeti.SetLike.Face K)) (lo' : LinearOrder (TauCeti.SetLike.Face K'))
    (v : (TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision
      K').toPreAbstractSimplicialComplex.vertices) :
    (barycentricSubdivisionInclusionOnVertexComplex h lo lo' v).1 =
      TauCeti.PreAbstractSimplicialComplex.SimplicialMap.barycentricSubdivisionMap
        (SimplicialMap.inclusion h) v.1 := by
  simp only [barycentricSubdivisionInclusionOnVertexComplex, SimplicialMap.onVertexComplex_apply]
  exact congrFun (coe_redecMap _) v.1

/-- `cohomologyEquivBarycentric` is **strictly natural** with respect to subcomplex inclusions
`h : K' ≤ K`, for arbitrary linear orders `lo` on `Face K` and `lo'` on `Face K'`. -/
theorem cohomologyEquivBarycentric_natural {K' K : PreAbstractSimplicialComplex α} (h : K' ≤ K)
    (lo : LinearOrder (TauCeti.SetLike.Face K)) (lo' : LinearOrder (TauCeti.SetLike.Face K'))
    (R : Type v) [Ring R] (n : ℕ) :
    (@cohomologyMap (TauCeti.SetLike.Face K') (TauCeti.SetLike.Face K) lo' lo
        (TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision
          K').toPreAbstractSimplicialComplex
        (TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision
          K).toPreAbstractSimplicialComplex R _
        (barycentricSubdivisionInclusionOnVertexComplex h lo lo') n).comp
        (cohomologyEquivBarycentric K lo R n).toLinearMap =
      (cohomologyEquivBarycentric K' lo' R n).toLinearMap.comp (cohomologyRestrict R h n) := by
  rw [cohomologyEquivBarycentric_toLinearMap, cohomologyEquivBarycentric_toLinearMap,
    cohomologyRestrict_def, ← @cohomologyMap_comp _ _ _ lo' lo _ _ _ _ R _,
    ← @cohomologyMap_comp _ _ _ lo' _ _ _ _ _ R _]
  congr 1
  apply DFunLike.ext; intro v
  have hnat := DFunLike.congr_fun (maxVertexMap_natural h) v.1
  simp only [SimplicialMap.comp_apply, SimplicialMap.onVertexComplex_apply,
    maxVertexMapOnVertexComplex_apply,
    barycentricSubdivisionInclusionOnVertexComplex_apply] at hnat ⊢
  exact hnat.symm

end CohomologyInvariance

/-! ### 3. Concrete Finite Witness -/

section ConcreteWitness

/-- The first cohomology of the barycentric subdivision of the boundary of the `2`-simplex on
`Fin 3` is `1`-dimensional over any field `k`. -/
theorem finrank_barycentricSubdivision_standardSuccSimplexBoundary_one (k : Type v) [Field k] :
    Module.finrank k
      (@SimplicialCohomology _
        (sizeLexFaceOrder
          (AbstractSimplicialComplex.standardSuccSimplexBoundary 1).toPreAbstractSimplicialComplex)
        (TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision
          (AbstractSimplicialComplex.standardSuccSimplexBoundary
            1).toPreAbstractSimplicialComplex).toPreAbstractSimplicialComplex
        k _ 1) = 1 := by
  let A := AbstractSimplicialComplex.standardSuccSimplexBoundary 1
  let K := A.toPreAbstractSimplicialComplex
  rw [← (cohomologyEquivBarycentric K (sizeLexFaceOrder K) k 1).finrank_eq]
  let f : @SimplicialMap (Fin 3) K.vertices LinearOrder.toDecidableEq
      A.toPreAbstractSimplicialComplex K.vertexComplex.toPreAbstractSimplicialComplex :=
    redecMap A.vertexComplexEquiv.toSimplicialMap
  let g : SimplicialMap K.vertexComplex.toPreAbstractSimplicialComplex
      A.toPreAbstractSimplicialComplex := A.vertexComplexEquiv.symm.toSimplicialMap
  have heq : SimplicialCohomology K k 1 ≃ₗ[k] A.SimplicialCohomology k 1 :=
    abstractCohomologyEquivOfInverseMaps f g
      (fun v ↦ by
        have hf : f v = A.vertexComplexEquiv v := congrFun (coe_redecMap _) v
        simp [g, hf, SimplicialEquiv.toSimplicialMap_apply])
      (fun v ↦ by
        have hf : ∀ u, f u = A.vertexComplexEquiv u := fun u ↦ congrFun (coe_redecMap _) u
        simp [g, hf, SimplicialEquiv.toSimplicialMap_apply])
      k 1
  rw [heq.finrank_eq]
  exact finrank_simplicialCohomology_standardSuccSimplexBoundary_one k

end ConcreteWitness

end PreAbstractSimplicialComplex
