module

public import PaperLib.AlgebraicTopology.SimplicialComplex.ContiguityHomology
public import PaperLib.AlgebraicTopology.SimplicialComplex.LocallyFiniteHomology
public import PaperLib.AlgebraicTopology.SimplicialComplex.OrientedHomology.Homology

import Mathlib.Tactic.Abel

/-!
# Proper Maps and Prism Homotopies on Locally Finite Simplicial Homology

This module extends locally finite oriented simplicial chains and homology
$H_p^{\mathrm{LF}}(K; R)$ on locally finite abstract simplicial complexes with linearly ordered
vertices over arbitrary rings under standard Lean axioms:

1. **Ordered cell-function bridge**
   (`PaperLib.AbstractSimplicialComplex.locallyFiniteChainEquivCellFun`,
   `PaperLib.AbstractSimplicialComplex.locallyFiniteBoundary_equivCellFun`): identifies
   `K.LocallyFiniteChain R p` with unrestricted cell functions `K.RealizationCell p → R` and
   expresses `locallyFiniteBoundary` via `TauCeti.OrderedSimplicialChain.boundaryCell`.
2. **Proper cell-kernel operator engine**
   (`PaperLib.AbstractSimplicialComplex.LocallyFiniteChain.properKernelMap`,
   `PaperLib.AbstractSimplicialComplex.LocallyFiniteChain.locallyFiniteBoundary_properKernelMap`,
   and `locallyFiniteBoundary_properKernelHomotopy`):
   row-finite cell-kernel linear maps, chain-map commutation, and chain-homotopy identities on
   locally finite chains.
3. **Proper simplicial maps** (`PaperLib.AbstractSimplicialComplex.IsProperVertexMap`,
   `PaperLib.AbstractSimplicialComplex.LocallyFiniteChain.properMap`,
   `PaperLib.AbstractSimplicialComplex.locallyFiniteBoundary_properMap`,
   `PaperLib.AbstractSimplicialComplex.LocallyFiniteHomology.properMap`): functorial pushforward of
   locally finite chains and homology along proper (finite-fiber) simplicial maps, agreeing with
   `_root_.AbstractSimplicialComplex.LocallyFiniteChain.pushforward` on injective simplicial maps.
4. **Proper contiguous prism homotopies and infinite telescoping**
   (`PaperLib.AbstractSimplicialComplex.LocallyFiniteChain.properPrism`,
   `PaperLib.AbstractSimplicialComplex.locallyFiniteBoundary_properPrism`,
   `PaperLib.AbstractSimplicialComplex.exists_boundary_eq_properMap_sub_of_telescoping`,
   `PaperLib.AbstractSimplicialComplex.exists_boundary_eq_neg_properMap_of_escaping`,
   `PaperLib.AbstractSimplicialComplex.prism_single_apply_ne_zero_imp`): prism chain homotopies
   between proper contiguous maps, contiguity invariance on locally finite homology, and locally
   finite infinite telescoping homotopies for stabilizing or escaping sequences of contiguous proper
   maps.

## Main definitions

- `PaperLib.AbstractSimplicialComplex.locallyFiniteChainEquivCellFun`: canonical equivalence
  between locally finite oriented chains and unrestricted cell functions.
- `PaperLib.AbstractSimplicialComplex.LocallyFiniteChain.properKernelMap`,
  `PaperLib.AbstractSimplicialComplex.IsProperVertexMap`,
  `PaperLib.AbstractSimplicialComplex.LocallyFiniteChain.properMap`,
  `PaperLib.AbstractSimplicialComplex.LocallyFiniteHomology.properMap`,
  `PaperLib.AbstractSimplicialComplex.LocallyFiniteChain.properPrism`: proper cell-kernel
  operators, proper simplicial pushforwards, and proper prism homotopies.

## Main results

- `PaperLib.AbstractSimplicialComplex.LocallyFiniteChain.locallyFiniteBoundary_properKernelHomotopy`
  and
  `PaperLib.AbstractSimplicialComplex.LocallyFiniteChain.locallyFiniteBoundary_properKernelMap`,
  `PaperLib.AbstractSimplicialComplex.locallyFiniteBoundary_equivCellFun`:
  boundary formulas and chain-homotopy identities for row-finite cell kernels.
- `PaperLib.AbstractSimplicialComplex.locallyFiniteBoundary_properMap`,
  `PaperLib.AbstractSimplicialComplex.LocallyFiniteChain.properMap_eq_pushforward_of_injective`,
  `PaperLib.AbstractSimplicialComplex.locallyFiniteBoundary_properPrism`,
  `PaperLib.AbstractSimplicialComplex.LocallyFiniteHomology.properMap_eq_of_areContiguous`:
  functoriality and contiguity invariance on locally finite homology.
- `PaperLib.AbstractSimplicialComplex.exists_boundary_eq_properMap_sub_of_telescoping`,
  `PaperLib.AbstractSimplicialComplex.exists_boundary_eq_neg_properMap_of_escaping`:
  infinite telescoping prism homotopies for stabilizing and escaping proper map sequences.

## References

* E. H. Spanier, *Algebraic Topology* (1966), McGraw-Hill, Chapter 4, Section 4.1 (Simplicial
  homology and contiguous maps), ISBN 978-0-387-94426-5.
* W. S. Massey, *Homology and Cohomology Theory: An Approach Based on Alexander--Spanier Cochains*
  (1978), Marcel Dekker, Chapter 1 (Locally finite chains and proper maps), ISBN 0-8247-6662-8.
* A. Hatcher, *Algebraic Topology* (2002), Cambridge University Press, Chapter 2, Section 2.1,
  ISBN 0-521-79540-0.
-/

public section

open _root_.AbstractSimplicialComplex

namespace PaperLib.AbstractSimplicialComplex

universe u v w u'

/-! ### 1. Ordered cell-function bridge for locally finite chains -/

section CellFunBridge

variable {ι : Type u} [LinearOrder ι]

/-- Canonical `R`-linear equivalence identifying locally finite oriented `p`-chains on `K` with
arbitrary `R`-valued functions on `p`-cells, using the canonical orientation induced by the linear
order on `ι`. -/
noncomputable def locallyFiniteChainEquivCellFun (K : AbstractSimplicialComplex ι)
    (R : Type v) [Ring R] (p : ℕ) :
    K.LocallyFiniteChain R p ≃ₗ[R] (K.RealizationCell p → R) :=
  let ω := canonicalOrientationChoice K p
  { toFun := fun c d ↦ c (ω.simplex d)
    map_add' := fun _ _ ↦ rfl
    map_smul' := fun _ _ ↦ rfl
    invFun := fun f ↦
      { toFun := fun σ ↦ ((elementaryChain (ω.simplex σ.face)) σ) • f σ.face
        map_opposite' := fun {σ σ'} h ↦ by
          have hface : σ'.face = σ.face := h.1.symm
          rw [hface, (elementaryChain (ω.simplex σ.face)).map_opposite h, neg_smul] }
    left_inv := fun c ↦ by
      ext σ
      change ((elementaryChain (ω.simplex σ.face)) σ) • c (ω.simplex σ.face) = c σ
      rcases eq_or_isOpposite_orientationChoice_simplex ω σ with h | h
      · rw [← h, elementaryChain_apply_self, one_smul]
      · rw [elementaryChain_apply_of_isOpposite h.symm, neg_one_smul, c.map_opposite h.symm]
    right_inv := fun f ↦ by
      funext d
      change ((elementaryChain (ω.simplex (ω.simplex d).face)) (ω.simplex d)) •
        f (ω.simplex d).face = f d
      rw [OrientationChoice.simplex_face, elementaryChain_apply_self, one_smul] }

/-- Evaluating `locallyFiniteChainEquivCellFun` on a cell `d` returns the coefficient of the
canonically oriented simplex on `d`. -/
@[simp]
theorem locallyFiniteChainEquivCellFun_apply (K : AbstractSimplicialComplex ι)
    (R : Type v) [Ring R] (p : ℕ) (c : K.LocallyFiniteChain R p) (d : K.RealizationCell p) :
    locallyFiniteChainEquivCellFun K R p c d = c ((canonicalOrientationChoice K p).simplex d) := by
  rfl

/-- Evaluating `(locallyFiniteChainEquivCellFun K R p).symm f` on the canonically oriented simplex
of `d` recovers `f d`. -/
@[simp]
theorem locallyFiniteChainEquivCellFun_symm_apply_canonical (K : AbstractSimplicialComplex ι)
    (R : Type v) [Ring R] (p : ℕ) (f : K.RealizationCell p → R) (d : K.RealizationCell p) :
    (locallyFiniteChainEquivCellFun K R p).symm f ((canonicalOrientationChoice K p).simplex d) =
      f d := by
  change ((elementaryChain ((canonicalOrientationChoice K p).simplex
      ((canonicalOrientationChoice K p).simplex d).face))
      ((canonicalOrientationChoice K p).simplex d)) •
      f ((canonicalOrientationChoice K p).simplex d).face = f d
  rw [OrientationChoice.simplex_face, elementaryChain_apply_self, one_smul]

private theorem faceDelete_canonical_eq (K : AbstractSimplicialComplex ι) {p : ℕ}
    (c : K.RealizationCell (p + 1)) (i : Fin (p + 2)) :
    OrientedSimplex.faceDelete K c (canonicalOrdering c) i =
      (canonicalOrientationChoice K p).simplex (c.face i) := by
  have hmem : Finset.univ.map (c.face i).vertexEmbedding ∈ K := by
    rw [Finset.map_eq_image, RealizationCell.image_vertexEmbedding]
    exact (c.face i).1.2
  have hcan : (canonicalOrientationChoice K p).simplex (c.face i) =
      OrientedSimplex.ofMap K (c.face i).vertexEmbedding hmem := by
    change OrientedSimplex.ofOrdering K (c.face i) (canonicalOrdering (c.face i)) = _
    rw [ofOrdering_eq_ofMap, OrientedSimplex.ofMap_eq_ofMap_iff]
    exact ⟨1, Subgroup.one_mem _, rfl⟩
  rw [hcan, OrientedSimplex.faceDelete_def, OrientedSimplex.ofMap_eq_ofMap_iff]
  refine ⟨1, Subgroup.one_mem _, funext fun j ↦ ?_⟩
  simp only [Equiv.Perm.coe_one, Function.comp_id, OrientedSimplex.faceDeleteEmbedding_apply,
    canonicalOrdering_apply_val]
  exact (congrFun (RealizationCell.vertexEmbedding_face c i) j).symm

private theorem orientedBoundarySimplex_canonical_cast (K : AbstractSimplicialComplex ι)
    (R : Type v) [Ring R] {p : ℕ} (s : K.RealizationCell (p + 1)) (d : K.RealizationCell p) :
    (((orientedBoundarySimplex ((canonicalOrientationChoice K (p + 1)).simplex s))
      ((canonicalOrientationChoice K p).simplex d) : ℤ) : R) =
      TauCeti.OrderedSimplicialChain.boundaryCell R s d := by
  classical
  let ω₀ := canonicalOrientationChoice K p
  have hcell : (orientedBoundarySimplex ((canonicalOrientationChoice K (p + 1)).simplex s))
      (ω₀.simplex d) =
      ∑ j : Fin (p + 2), (-1 : ℤ) ^ (j : ℕ) * (if s.face j = d then (1 : ℤ) else 0) := by
    change (orientedBoundarySimplex (OrientedSimplex.ofOrdering K s (canonicalOrdering s)))
      (ω₀.simplex d) = _
    rw [orientedBoundarySimplex_ofOrdering, orientedBoundaryOrdering_def, OrientedChain.sum_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [OrientedChain.zsmul_apply, faceDelete_canonical_eq, zsmul_eq_mul]
    congr 1
    by_cases hjd : s.face j = d
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hjd h, hjd, elementaryChain_apply_self]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hjd]
      exact elementaryChain_apply_of_ne_face (fun h ↦ hjd h.symm)
  rw [hcell, TauCeti.OrderedSimplicialChain.boundaryCell_def, Finsupp.finsetSum_apply]
  push_cast
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Pi.smul_apply, Finsupp.single_apply, smul_eq_mul]

private theorem commute_boundaryCell {K : AbstractSimplicialComplex ι} (R : Type v) [Ring R]
    {p : ℕ} (s : K.RealizationCell (p + 1)) (d : K.RealizationCell p) (x : R) :
    Commute (TauCeti.OrderedSimplicialChain.boundaryCell R s d) x := by
  rw [← orientedBoundarySimplex_canonical_cast K R s d]
  exact Int.cast_comm _ x

/-- Expressing `locallyFiniteBoundary` in cell-function coordinates via
`TauCeti.OrderedSimplicialChain.boundaryCell`. -/
theorem locallyFiniteBoundary_equivCellFun {K : AbstractSimplicialComplex ι}
    (hK : K.IsLocallyFinite) (R : Type v) [Ring R] (p : ℕ)
    (c : K.LocallyFiniteChain R (p + 1)) (d : K.RealizationCell p) :
    locallyFiniteChainEquivCellFun K R p (locallyFiniteBoundary hK R p c) d =
      ∑ s ∈ (hK.finite_coboundaryCells ((canonicalOrientationChoice K p).simplex d)).toFinset,
        (TauCeti.OrderedSimplicialChain.boundaryCell R s d) *
          locallyFiniteChainEquivCellFun K R (p + 1) c s := by
  let ω₀ := canonicalOrientationChoice K p
  let ω₁ := canonicalOrientationChoice K (p + 1)
  rw [locallyFiniteChainEquivCellFun_apply, locallyFiniteBoundary_apply hK R ω₁ c (ω₀.simplex d)]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [zsmul_eq_mul]
  change (((orientedBoundarySimplex (ω₁.simplex s)) (ω₀.simplex d) : ℤ) : R) * c (ω₁.simplex s) = _
  rw [orientedBoundarySimplex_canonical_cast K R s d]
  rfl

/-- Evaluating `locallyFiniteBoundary` in cell-function coordinates over any finite superset `S` of
the coboundary cells of `d`. -/
theorem locallyFiniteBoundary_equivCellFun_of_subset {K : AbstractSimplicialComplex ι}
    (hK : K.IsLocallyFinite) (R : Type v) [Ring R] (p : ℕ)
    (c : K.LocallyFiniteChain R (p + 1)) (d : K.RealizationCell p)
    {S : Finset (K.RealizationCell (p + 1))}
    (hS : (hK.finite_coboundaryCells ((canonicalOrientationChoice K p).simplex d)).toFinset ⊆ S) :
    locallyFiniteChainEquivCellFun K R p (locallyFiniteBoundary hK R p c) d =
      ∑ s ∈ S, (TauCeti.OrderedSimplicialChain.boundaryCell R s d) *
        locallyFiniteChainEquivCellFun K R (p + 1) c s := by
  rw [locallyFiniteBoundary_equivCellFun]
  refine Finset.sum_subset hS fun s _ hnot ↦ ?_
  have hnsub : ¬ d.1.1 ⊆ s.1.1 := fun hsub ↦
    hnot ((hK.finite_coboundaryCells ((canonicalOrientationChoice K p).simplex d)).mem_toFinset.mpr
      hsub)
  rw [TauCeti.OrderedSimplicialChain.boundaryCell_apply_eq_zero_of_not_subset R s d hnsub,
    zero_mul]

end CellFunBridge

/-! ### 2. Proper cell-kernel operator engine on locally finite chains -/

section ProperKernel

namespace LocallyFiniteChain

variable {ι : Type u} {κ : Type w} [LinearOrder ι] [LinearOrder κ]
variable {K : AbstractSimplicialComplex ι} {L : AbstractSimplicialComplex κ}
variable {R : Type v} [Ring R]

/-- A row-finite cell-kernel linear operator between locally finite chain modules, defined by
`(T c)(d) = ∑_s c(s) * ker s d`. Multiplying `c(s)` on the left yields left `R`-linearity over an
arbitrary (possibly noncommutative) ring `R`. -/
noncomputable def properKernelMap {p q : ℕ}
    (ker : K.RealizationCell p → L.RealizationCell q → R)
    (hfin : ∀ d : L.RealizationCell q, {s : K.RealizationCell p | ker s d ≠ 0}.Finite) :
    K.LocallyFiniteChain R p →ₗ[R] L.LocallyFiniteChain R q where
  toFun c :=
    (locallyFiniteChainEquivCellFun L R q).symm fun d ↦
      ∑ s ∈ (hfin d).toFinset, locallyFiniteChainEquivCellFun K R p c s * ker s d
  map_add' c₁ c₂ := by
    rw [← map_add]
    congr 1
    funext d
    simp only [map_add, Pi.add_apply, add_mul, Finset.sum_add_distrib]
  map_smul' r c := by
    rw [RingHom.id_apply, ← map_smul]
    congr 1
    funext d
    simp only [map_smul, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]

/-- Evaluating `properKernelMap` in cell-function coordinates. -/
theorem properKernelMap_equivCellFun {p q : ℕ}
    (ker : K.RealizationCell p → L.RealizationCell q → R)
    (hfin : ∀ d : L.RealizationCell q, {s : K.RealizationCell p | ker s d ≠ 0}.Finite)
    (c : K.LocallyFiniteChain R p) (d : L.RealizationCell q) :
    locallyFiniteChainEquivCellFun L R q (properKernelMap ker hfin c) d =
      ∑ s ∈ (hfin d).toFinset, locallyFiniteChainEquivCellFun K R p c s * ker s d := by
  change locallyFiniteChainEquivCellFun L R q
    ((locallyFiniteChainEquivCellFun L R q).symm _) d = _
  rw [LinearEquiv.apply_symm_apply]

/-- Evaluating `properKernelMap` in cell-function coordinates over any finite superset `S` of the
nonzero kernel support at `d`. -/
theorem properKernelMap_equivCellFun_of_subset {p q : ℕ}
    (ker : K.RealizationCell p → L.RealizationCell q → R)
    (hfin : ∀ d : L.RealizationCell q, {s : K.RealizationCell p | ker s d ≠ 0}.Finite)
    (c : K.LocallyFiniteChain R p) (d : L.RealizationCell q)
    {S : Finset (K.RealizationCell p)} (hS : (hfin d).toFinset ⊆ S) :
    locallyFiniteChainEquivCellFun L R q (properKernelMap ker hfin c) d =
      ∑ s ∈ S, locallyFiniteChainEquivCellFun K R p c s * ker s d := by
  rw [properKernelMap_equivCellFun]
  refine Finset.sum_subset hS fun s _ hnot ↦ ?_
  have h0 : ker s d = 0 := by
    by_contra hne
    exact hnot ((hfin d).mem_toFinset.mpr hne)
  rw [h0, mul_zero]

private theorem boundary_properKernelMap_equivCellFun_eq (hL : L.IsLocallyFinite) {p q : ℕ}
    (ker : K.RealizationCell p → L.RealizationCell (q + 1) → R)
    (hfin : ∀ e : L.RealizationCell (q + 1), {s : K.RealizationCell p | ker s e ≠ 0}.Finite)
    (c : K.LocallyFiniteChain R p) (d : L.RealizationCell q)
    {S : Finset (K.RealizationCell p)}
    (hS : ∀ e ∈ (hL.finite_coboundaryCells ((canonicalOrientationChoice L q).simplex d)).toFinset,
      (hfin e).toFinset ⊆ S) :
    locallyFiniteChainEquivCellFun L R q
        (locallyFiniteBoundary hL R q (properKernelMap ker hfin c)) d =
      ∑ s ∈ S, locallyFiniteChainEquivCellFun K R p c s *
        (∑ e ∈ (hL.finite_coboundaryCells ((canonicalOrientationChoice L q).simplex d)).toFinset,
          (TauCeti.OrderedSimplicialChain.boundaryCell R e d) * ker s e) := by
  let E := (hL.finite_coboundaryCells ((canonicalOrientationChoice L q).simplex d)).toFinset
  rw [locallyFiniteBoundary_equivCellFun]
  calc
    ∑ e ∈ E, (TauCeti.OrderedSimplicialChain.boundaryCell R e d) *
        locallyFiniteChainEquivCellFun L R (q + 1) (properKernelMap ker hfin c) e
      = ∑ e ∈ E, ∑ s ∈ S,
          locallyFiniteChainEquivCellFun K R p c s *
            ((TauCeti.OrderedSimplicialChain.boundaryCell R e d) * ker s e) := by
        refine Finset.sum_congr rfl fun e he ↦ ?_
        rw [properKernelMap_equivCellFun_of_subset ker hfin c e (hS e he), Finset.mul_sum]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        rw [← mul_assoc, (commute_boundaryCell R e d _).eq, mul_assoc]
    _ = ∑ s ∈ S, ∑ e ∈ E,
          locallyFiniteChainEquivCellFun K R p c s *
            ((TauCeti.OrderedSimplicialChain.boundaryCell R e d) * ker s e) := Finset.sum_comm
    _ = ∑ s ∈ S, locallyFiniteChainEquivCellFun K R p c s *
          ∑ e ∈ E, (TauCeti.OrderedSimplicialChain.boundaryCell R e d) * ker s e := by
        refine Finset.sum_congr rfl fun s _ ↦ (Finset.mul_sum _ _ _).symm

omit [LinearOrder κ] in
private theorem sum_boundaryCell_mul_ker {p q : ℕ}
    (ker : K.RealizationCell p → L.RealizationCell q → R)
    (hfin : ∀ d : L.RealizationCell q, {t : K.RealizationCell p | ker t d ≠ 0}.Finite)
    (s : K.RealizationCell (p + 1)) (d : L.RealizationCell q) :
    ∑ t ∈ (hfin d).toFinset, (TauCeti.OrderedSimplicialChain.boundaryCell R s t) * ker t d =
      ∑ j : Fin (p + 2), ((-1 : R) ^ (j : ℕ)) * ker (s.face j) d := by
  classical
  let T := (hfin d).toFinset
  let F := Finset.univ.image s.face
  have h1 : ∑ t ∈ T, (TauCeti.OrderedSimplicialChain.boundaryCell R s t) * ker t d =
      ∑ t ∈ T ∪ F, (TauCeti.OrderedSimplicialChain.boundaryCell R s t) * ker t d := by
    refine Finset.sum_subset Finset.subset_union_left fun t _ hnot ↦ ?_
    have h0 : ker t d = 0 := by
      by_contra hne
      exact hnot ((hfin d).mem_toFinset.mpr hne)
    rw [h0, mul_zero]
  have h2 : ∑ t ∈ F, (TauCeti.OrderedSimplicialChain.boundaryCell R s t) * ker t d =
      ∑ t ∈ T ∪ F, (TauCeti.OrderedSimplicialChain.boundaryCell R s t) * ker t d := by
    refine Finset.sum_subset Finset.subset_union_right fun t _ hnot ↦ ?_
    have hnsub : ¬ t.1.1 ⊆ s.1.1 := by
      intro hsub
      obtain ⟨j, hj⟩ := (s.exists_face_eq_iff_subset t).mpr hsub
      exact hnot (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, hj⟩)
    rw [TauCeti.OrderedSimplicialChain.boundaryCell_apply_eq_zero_of_not_subset R s t hnsub,
      zero_mul]
  rw [h1, ← h2, Finset.sum_image (fun _ _ _ _ h ↦ s.face_injective h)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [TauCeti.OrderedSimplicialChain.boundaryCell_apply_face]

private theorem properKernelMap_boundary_equivCellFun_eq (hK : K.IsLocallyFinite) {p q : ℕ}
    (ker : K.RealizationCell p → L.RealizationCell q → R)
    (hfin : ∀ d : L.RealizationCell q, {t : K.RealizationCell p | ker t d ≠ 0}.Finite)
    (c : K.LocallyFiniteChain R (p + 1)) (d : L.RealizationCell q)
    {S : Finset (K.RealizationCell (p + 1))}
    (hS : ∀ t ∈ (hfin d).toFinset,
      (hK.finite_coboundaryCells ((canonicalOrientationChoice K p).simplex t)).toFinset ⊆ S) :
    locallyFiniteChainEquivCellFun L R q
        (properKernelMap ker hfin (locallyFiniteBoundary hK R p c)) d =
      ∑ s ∈ S, locallyFiniteChainEquivCellFun K R (p + 1) c s *
        (∑ j : Fin (p + 2), ((-1 : R) ^ (j : ℕ)) * ker (s.face j) d) := by
  let T := (hfin d).toFinset
  rw [properKernelMap_equivCellFun]
  calc
    ∑ t ∈ T, locallyFiniteChainEquivCellFun K R p (locallyFiniteBoundary hK R p c) t * ker t d
      = ∑ t ∈ T, ∑ s ∈ S,
          locallyFiniteChainEquivCellFun K R (p + 1) c s *
            ((TauCeti.OrderedSimplicialChain.boundaryCell R s t) * ker t d) := by
        refine Finset.sum_congr rfl fun t ht ↦ ?_
        rw [locallyFiniteBoundary_equivCellFun_of_subset hK R p c t (hS t ht), Finset.sum_mul]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        rw [(commute_boundaryCell R s t _).eq, mul_assoc]
    _ = ∑ s ∈ S, ∑ t ∈ T,
          locallyFiniteChainEquivCellFun K R (p + 1) c s *
            ((TauCeti.OrderedSimplicialChain.boundaryCell R s t) * ker t d) := Finset.sum_comm
    _ = ∑ s ∈ S, locallyFiniteChainEquivCellFun K R (p + 1) c s *
          ∑ t ∈ T, (TauCeti.OrderedSimplicialChain.boundaryCell R s t) * ker t d := by
        refine Finset.sum_congr rfl fun s _ ↦ (Finset.mul_sum _ _ _).symm
    _ = ∑ s ∈ S, locallyFiniteChainEquivCellFun K R (p + 1) c s *
          ∑ j : Fin (p + 2), ((-1 : R) ^ (j : ℕ)) * ker (s.face j) d := by
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        rw [sum_boundaryCell_mul_ker ker hfin s d]

/-- Chain-map commutation for proper cell-kernel operators on locally finite chains. -/
theorem locallyFiniteBoundary_properKernelMap (hK : K.IsLocallyFinite) (hL : L.IsLocallyFinite)
    {p : ℕ}
    (ker₁ : K.RealizationCell (p + 1) → L.RealizationCell (p + 1) → R)
    (hfin₁ : ∀ e : L.RealizationCell (p + 1),
      {s : K.RealizationCell (p + 1) | ker₁ s e ≠ 0}.Finite)
    (ker₀ : K.RealizationCell p → L.RealizationCell p → R)
    (hfin₀ : ∀ d : L.RealizationCell p, {t : K.RealizationCell p | ker₀ t d ≠ 0}.Finite)
    (hcomm : ∀ (s : K.RealizationCell (p + 1)) (d : L.RealizationCell p),
      ∑ e ∈ (hL.finite_coboundaryCells ((canonicalOrientationChoice L p).simplex d)).toFinset,
        (TauCeti.OrderedSimplicialChain.boundaryCell R e d) * ker₁ s e =
      ∑ j : Fin (p + 2), ((-1 : R) ^ (j : ℕ)) * ker₀ (s.face j) d)
    (c : K.LocallyFiniteChain R (p + 1)) :
    locallyFiniteBoundary hL R p (properKernelMap ker₁ hfin₁ c) =
      properKernelMap ker₀ hfin₀ (locallyFiniteBoundary hK R p c) := by
  classical
  apply (locallyFiniteChainEquivCellFun L R p).injective
  funext d
  let E := (hL.finite_coboundaryCells ((canonicalOrientationChoice L p).simplex d)).toFinset
  let T := (hfin₀ d).toFinset
  let S₁ := E.biUnion fun e ↦ (hfin₁ e).toFinset
  let S₂ := T.biUnion fun t ↦
    (hK.finite_coboundaryCells ((canonicalOrientationChoice K p).simplex t)).toFinset
  have hS₁ : ∀ e ∈ E, (hfin₁ e).toFinset ⊆ S₁ ∪ S₂ := fun e he ↦
    (Finset.subset_biUnion_of_mem (fun e ↦ (hfin₁ e).toFinset) he).trans Finset.subset_union_left
  have hS₂ : ∀ t ∈ T,
      (hK.finite_coboundaryCells ((canonicalOrientationChoice K p).simplex t)).toFinset ⊆
        S₁ ∪ S₂ := fun t ht ↦
    (Finset.subset_biUnion_of_mem
      (fun t ↦ (hK.finite_coboundaryCells ((canonicalOrientationChoice K p).simplex t)).toFinset)
      ht).trans Finset.subset_union_right
  rw [boundary_properKernelMap_equivCellFun_eq hL ker₁ hfin₁ c d hS₁,
    properKernelMap_boundary_equivCellFun_eq hK ker₀ hfin₀ c d hS₂]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [hcomm s d]

/-- Chain-homotopy identity for proper cell-kernel operators on locally finite chains in positive
degree `m + 1`. -/
theorem locallyFiniteBoundary_properKernelHomotopy (hK : K.IsLocallyFinite) (hL : L.IsLocallyFinite)
    {m : ℕ}
    (H₁ : K.RealizationCell (m + 1) → L.RealizationCell (m + 2) → R)
    (hfinH₁ : ∀ e : L.RealizationCell (m + 2),
      {s : K.RealizationCell (m + 1) | H₁ s e ≠ 0}.Finite)
    (H₀ : K.RealizationCell m → L.RealizationCell (m + 1) → R)
    (hfinH₀ : ∀ d : L.RealizationCell (m + 1),
      {t : K.RealizationCell m | H₀ t d ≠ 0}.Finite)
    (F : K.RealizationCell (m + 1) → L.RealizationCell (m + 1) → R)
    (hfinF : ∀ d : L.RealizationCell (m + 1),
      {s : K.RealizationCell (m + 1) | F s d ≠ 0}.Finite)
    (G : K.RealizationCell (m + 1) → L.RealizationCell (m + 1) → R)
    (hfinG : ∀ d : L.RealizationCell (m + 1),
      {s : K.RealizationCell (m + 1) | G s d ≠ 0}.Finite)
    (hhom : ∀ (s : K.RealizationCell (m + 1)) (d : L.RealizationCell (m + 1)),
      (∑ e ∈ (hL.finite_coboundaryCells
          ((canonicalOrientationChoice L (m + 1)).simplex d)).toFinset,
        (TauCeti.OrderedSimplicialChain.boundaryCell R e d) * H₁ s e) +
      (∑ j : Fin (m + 2), ((-1 : R) ^ (j : ℕ)) * H₀ (s.face j) d) =
        G s d - F s d)
    (c : K.LocallyFiniteChain R (m + 1)) :
    locallyFiniteBoundary hL R (m + 1) (properKernelMap H₁ hfinH₁ c) +
      properKernelMap H₀ hfinH₀ (locallyFiniteBoundary hK R m c) =
    properKernelMap G hfinG c - properKernelMap F hfinF c := by
  classical
  apply (locallyFiniteChainEquivCellFun L R (m + 1)).injective
  funext d
  let E := (hL.finite_coboundaryCells ((canonicalOrientationChoice L (m + 1)).simplex d)).toFinset
  let T := (hfinH₀ d).toFinset
  let S₁ := E.biUnion fun e ↦ (hfinH₁ e).toFinset
  let S₂ := T.biUnion fun t ↦
    (hK.finite_coboundaryCells ((canonicalOrientationChoice K m).simplex t)).toFinset
  let S := (S₁ ∪ S₂) ∪ ((hfinG d).toFinset ∪ (hfinF d).toFinset)
  have hSH₁ : ∀ e ∈ E, (hfinH₁ e).toFinset ⊆ S := fun e he ↦
    ((Finset.subset_biUnion_of_mem (fun e ↦ (hfinH₁ e).toFinset) he).trans
      Finset.subset_union_left).trans Finset.subset_union_left
  have hSH₀ : ∀ t ∈ T,
      (hK.finite_coboundaryCells ((canonicalOrientationChoice K m).simplex t)).toFinset ⊆ S :=
    fun t ht ↦ ((Finset.subset_biUnion_of_mem
      (fun t ↦ (hK.finite_coboundaryCells ((canonicalOrientationChoice K m).simplex t)).toFinset)
      ht).trans Finset.subset_union_right).trans Finset.subset_union_left
  have hSG : (hfinG d).toFinset ⊆ S :=
    Finset.subset_union_left.trans Finset.subset_union_right
  have hSF : (hfinF d).toFinset ⊆ S :=
    Finset.subset_union_right.trans Finset.subset_union_right
  simp only [map_add, map_sub, Pi.add_apply, Pi.sub_apply]
  rw [boundary_properKernelMap_equivCellFun_eq hL H₁ hfinH₁ c d hSH₁,
    properKernelMap_boundary_equivCellFun_eq hK H₀ hfinH₀ c d hSH₀,
    properKernelMap_equivCellFun_of_subset G hfinG c d hSG,
    properKernelMap_equivCellFun_of_subset F hfinF c d hSF,
    ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [← mul_add, ← mul_sub, hhom s d]

end LocallyFiniteChain

end ProperKernel

/-! ### 3. Proper simplicial maps and locally finite homology pushforward -/

section ProperSimplicialMap

/-- A vertex map `f : ι → κ` is **proper** if every singleton fiber `f ⁻¹' {w}` is finite. -/
@[expose]
def IsProperVertexMap {ι : Type u} {κ : Type w} (f : ι → κ) : Prop :=
  ∀ w : κ, (f ⁻¹' {w}).Finite

/-- Definitional characterization of `IsProperVertexMap`. -/
theorem isProperVertexMap_def {ι : Type u} {κ : Type w} (f : ι → κ) :
    IsProperVertexMap f = ∀ w : κ, (f ⁻¹' {w}).Finite := rfl

/-- Characterization of `IsProperVertexMap`. -/
theorem isProperVertexMap_iff {ι : Type u} {κ : Type w} {f : ι → κ} :
    IsProperVertexMap f ↔ ∀ w : κ, (f ⁻¹' {w}).Finite := Iff.rfl

/-- The identity vertex map is proper. -/
theorem isProperVertexMap_id {ι : Type u} : IsProperVertexMap (id : ι → ι) := fun w ↦ by
  simp

/-- Every injective vertex map is proper. -/
theorem isProperVertexMap_of_injective {ι : Type u} {κ : Type w} {f : ι → κ}
    (hf : Function.Injective f) : IsProperVertexMap f := fun w ↦
  (Set.finite_singleton w).preimage hf.injOn

/-- The preimage of any finite vertex set under a proper vertex map is finite. -/
theorem IsProperVertexMap.preimage_finite {ι : Type u} {κ : Type w} {f : ι → κ}
    (hf : IsProperVertexMap f) {s : Set κ} (hs : s.Finite) : (f ⁻¹' s).Finite :=
  (hs.biUnion fun w _ ↦ hf w).subset fun _ hx ↦ Set.mem_biUnion hx rfl

/-- Composition of proper vertex maps is proper. -/
theorem IsProperVertexMap.comp {ι : Type u} {κ : Type w} {τ : Type u'}
    {g : κ → τ} {f : ι → κ} (hg : IsProperVertexMap g) (hf : IsProperVertexMap f) :
    IsProperVertexMap (g ∘ f) := fun z ↦ by
  simpa [Set.preimage_comp] using hf.preimage_finite (hg z)

/-- The identity simplicial map has a proper underlying vertex map. -/
theorem isProperVertexMap_simplicialMap_id {ι : Type u} [DecidableEq ι]
    (K : AbstractSimplicialComplex ι) :
    IsProperVertexMap
      (PreAbstractSimplicialComplex.SimplicialMap.id K.toPreAbstractSimplicialComplex) := by
  rw [PreAbstractSimplicialComplex.SimplicialMap.coe_id]
  exact isProperVertexMap_id

/-- The composite of two proper simplicial maps has a proper underlying vertex map. -/
theorem IsProperVertexMap.simplicialMap_comp {ι : Type u} {κ : Type w} {τ : Type u'}
    [DecidableEq κ] [DecidableEq τ]
    {K : AbstractSimplicialComplex ι} {L : AbstractSimplicialComplex κ}
    {M : AbstractSimplicialComplex τ}
    {g : PreAbstractSimplicialComplex.SimplicialMap
      L.toPreAbstractSimplicialComplex M.toPreAbstractSimplicialComplex}
    {f : PreAbstractSimplicialComplex.SimplicialMap
      K.toPreAbstractSimplicialComplex L.toPreAbstractSimplicialComplex}
    (hg : IsProperVertexMap g) (hf : IsProperVertexMap f) :
    IsProperVertexMap (g.comp f) := by
  rw [PreAbstractSimplicialComplex.SimplicialMap.coe_comp]
  exact hg.comp hf

private theorem tupleChain_apply_ne_zero_imp {κ : Type w} [LinearOrder κ]
    {L : AbstractSimplicialComplex κ} {R : Type v} [Ring R] {n : ℕ}
    {g : Fin (n + 1) → κ} {d : L.RealizationCell n}
    (hne : TauCeti.OrderedSimplicialChain.tupleChain R g d ≠ 0) :
    Function.Injective g ∧ Finset.univ.image g = d.1.1 := by
  have hinj : Function.Injective g := by
    by_contra h
    rw [TauCeti.OrderedSimplicialChain.tupleChain_eq_zero_of_not_injective h] at hne
    exact hne rfl
  have hmem : Finset.univ.image g ∈ L := by
    by_contra h
    rw [TauCeti.OrderedSimplicialChain.tupleChain_eq_zero_of_image_notMem h] at hne
    exact hne rfl
  obtain ⟨c, σ, rfl⟩ := RealizationCell.exists_eq_vertexEmbedding_comp hinj hmem
  rw [TauCeti.OrderedSimplicialChain.tupleChain_vertexEmbedding_comp, Finsupp.smul_apply,
    Finsupp.single_apply] at hne
  have hcd : c = d := by
    by_contra h
    rw [ite_eq_right_iff.mpr fun h' ↦ absurd h' h, smul_zero] at hne
    exact hne rfl
  subst hcd
  refine ⟨hinj, ?_⟩
  rw [Finset.image_comp, Finset.image_univ_of_surjective σ.surjective,
    RealizationCell.image_vertexEmbedding]

private theorem finite_cells_subset_finite {ι : Type u} {K : AbstractSimplicialComplex ι} {p : ℕ}
    {A : Set ι} (hA : A.Finite) :
    {s : K.RealizationCell p | (s.1.1 : Set ι) ⊆ A}.Finite := by
  classical
  have hinj : Function.Injective (fun s : K.RealizationCell p ↦ s.1.1) :=
    fun _ _ h ↦ RealizationCell.ext h
  refine (hA.toFinset.powerset.finite_toSet.preimage hinj.injOn).subset fun s hs ↦ ?_
  rw [Set.mem_preimage, Finset.mem_coe, Finset.mem_powerset]
  intro v hv
  exact hA.mem_toFinset.mpr (hs hv)

/-- For a proper simplicial map `f : K → L`, only finitely many `p`-cells `s` of `K` have nonzero
ordered chain-map coefficient at a given `p`-cell `d` of `L`. -/
theorem finite_map_single_apply_ne_zero {ι : Type u} {κ : Type w}
    [LinearOrder ι] [LinearOrder κ]
    {K : AbstractSimplicialComplex ι} {L : AbstractSimplicialComplex κ}
    (f : PreAbstractSimplicialComplex.SimplicialMap
      K.toPreAbstractSimplicialComplex L.toPreAbstractSimplicialComplex)
    (hf : IsProperVertexMap f) (R : Type v) [Ring R] (p : ℕ) (d : L.RealizationCell p) :
    {s : K.RealizationCell p |
      TauCeti.OrderedSimplicialChain.map R f p (Finsupp.single s 1) d ≠ 0}.Finite := by
  refine (finite_cells_subset_finite (hf.preimage_finite d.1.1.finite_toSet)).subset fun s hs ↦ ?_
  change TauCeti.OrderedSimplicialChain.map R f p (Finsupp.single s 1) d ≠ 0 at hs
  rw [TauCeti.OrderedSimplicialChain.map_single, one_smul] at hs
  have himg := (tupleChain_apply_ne_zero_imp hs).2
  intro v hv
  have hv' : v ∈ Finset.univ.image s.vertexEmbedding := by
    rwa [RealizationCell.image_vertexEmbedding]
  obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp hv'
  have hfk : f (s.vertexEmbedding k) ∈ Finset.univ.image (f ∘ s.vertexEmbedding) :=
    Finset.mem_image.mpr ⟨k, Finset.mem_univ k, rfl⟩
  rw [himg] at hfk
  exact hfk

private theorem boundary_ordered_apply_eq_sum_coboundary {κ : Type w} [LinearOrder κ]
    {L : AbstractSimplicialComplex κ} (hL : L.IsLocallyFinite) (R : Type v) [Ring R] {p : ℕ}
    (x : TauCeti.OrderedSimplicialChain L R (p + 1)) (d : L.RealizationCell p) :
    (TauCeti.OrderedSimplicialChain.boundary R p x) d =
      ∑ e ∈ (hL.finite_coboundaryCells ((canonicalOrientationChoice L p).simplex d)).toFinset,
        (TauCeti.OrderedSimplicialChain.boundaryCell R e d) * x e := by
  classical
  have hx : x = ∑ e ∈ x.support, x e • Finsupp.single e (1 : R) := by
    conv_lhs => rw [← Finsupp.sum_single x]
    rw [Finsupp.sum]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    rw [Finsupp.smul_single, smul_eq_mul, mul_one]
  have h1 : (TauCeti.OrderedSimplicialChain.boundary R p x) d =
      ∑ e ∈ x.support, (TauCeti.OrderedSimplicialChain.boundaryCell R e d) * x e := by
    conv_lhs => rw [hx, map_sum]
    rw [Finsupp.finsetSum_apply]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    rw [map_smul, TauCeti.OrderedSimplicialChain.boundary_single_one, Finsupp.smul_apply,
      smul_eq_mul, (commute_boundaryCell R e d (x e)).eq]
  rw [h1]
  let E := (hL.finite_coboundaryCells ((canonicalOrientationChoice L p).simplex d)).toFinset
  have hA : ∑ e ∈ x.support, (TauCeti.OrderedSimplicialChain.boundaryCell R e d) * x e =
      ∑ e ∈ x.support ∪ E, (TauCeti.OrderedSimplicialChain.boundaryCell R e d) * x e := by
    refine Finset.sum_subset Finset.subset_union_left fun e _ hnot ↦ ?_
    rw [Finsupp.notMem_support_iff.mp hnot, mul_zero]
  have hB : ∑ e ∈ E, (TauCeti.OrderedSimplicialChain.boundaryCell R e d) * x e =
      ∑ e ∈ x.support ∪ E, (TauCeti.OrderedSimplicialChain.boundaryCell R e d) * x e := by
    refine Finset.sum_subset Finset.subset_union_right fun e _ hnot ↦ ?_
    have hnsub : ¬ d.1.1 ⊆ e.1.1 := fun hsub ↦
      hnot ((hL.finite_coboundaryCells
        ((canonicalOrientationChoice L p).simplex d)).mem_toFinset.mpr hsub)
    rw [TauCeti.OrderedSimplicialChain.boundaryCell_apply_eq_zero_of_not_subset R e d hnsub,
      zero_mul]
  rw [hA, ← hB]

namespace LocallyFiniteChain

/-- Pushforward of locally finite chains along a proper simplicial map `f : K → L`. -/
noncomputable def properMap {ι : Type u} {κ : Type w} [LinearOrder ι] [LinearOrder κ]
    {K : AbstractSimplicialComplex ι} {L : AbstractSimplicialComplex κ}
    (f : PreAbstractSimplicialComplex.SimplicialMap
      K.toPreAbstractSimplicialComplex L.toPreAbstractSimplicialComplex)
    (hf : IsProperVertexMap f) (R : Type v) [Ring R] (p : ℕ) :
    K.LocallyFiniteChain R p →ₗ[R] L.LocallyFiniteChain R p :=
  properKernelMap
    (fun s d ↦ TauCeti.OrderedSimplicialChain.map R f p (Finsupp.single s 1) d)
    (finite_map_single_apply_ne_zero f hf R p)

/-- Evaluating `LocallyFiniteChain.properMap` in cell-function coordinates. -/
theorem properMap_equivCellFun {ι : Type u} {κ : Type w} [LinearOrder ι] [LinearOrder κ]
    {K : AbstractSimplicialComplex ι} {L : AbstractSimplicialComplex κ}
    (f : PreAbstractSimplicialComplex.SimplicialMap
      K.toPreAbstractSimplicialComplex L.toPreAbstractSimplicialComplex)
    (hf : IsProperVertexMap f) (R : Type v) [Ring R] (p : ℕ)
    (c : K.LocallyFiniteChain R p) (d : L.RealizationCell p) :
    locallyFiniteChainEquivCellFun L R p (properMap f hf R p c) d =
      ∑ s ∈ (finite_map_single_apply_ne_zero f hf R p d).toFinset,
        locallyFiniteChainEquivCellFun K R p c s *
          TauCeti.OrderedSimplicialChain.map R f p (Finsupp.single s 1) d :=
  properKernelMap_equivCellFun _ _ c d

/-- The identity simplicial map induces the identity on locally finite chains. -/
theorem properMap_id {ι : Type u} [LinearOrder ι]
    (K : AbstractSimplicialComplex ι) (R : Type v) [Ring R] (p : ℕ)
    (c : K.LocallyFiniteChain R p) :
    properMap (PreAbstractSimplicialComplex.SimplicialMap.id K.toPreAbstractSimplicialComplex)
      (isProperVertexMap_simplicialMap_id K) R p c = c := by
  classical
  apply (locallyFiniteChainEquivCellFun K R p).injective
  funext d
  rw [properMap, properKernelMap_equivCellFun_of_subset _ _ c d (Finset.subset_insert d _)]
  rw [Finset.sum_eq_single d]
  · simp [TauCeti.OrderedSimplicialChain.map_id]
  · intro s _ hsd
    simp [TauCeti.OrderedSimplicialChain.map_id, hsd]
  · intro hd
    exact False.elim (hd (Finset.mem_insert_self d _))

/-- Pushforward of locally finite chains along proper simplicial maps is functorial under
composition. -/
theorem properMap_comp {ι : Type u} {κ : Type w} {τ : Type u'}
    [LinearOrder ι] [LinearOrder κ] [LinearOrder τ]
    {K : AbstractSimplicialComplex ι} {L : AbstractSimplicialComplex κ}
    {M : AbstractSimplicialComplex τ}
    (g : PreAbstractSimplicialComplex.SimplicialMap
      L.toPreAbstractSimplicialComplex M.toPreAbstractSimplicialComplex)
    (f : PreAbstractSimplicialComplex.SimplicialMap
      K.toPreAbstractSimplicialComplex L.toPreAbstractSimplicialComplex)
    (hg : IsProperVertexMap g) (hf : IsProperVertexMap f)
    (R : Type v) [Ring R] (p : ℕ) (c : K.LocallyFiniteChain R p) :
    properMap (g.comp f) (hg.simplicialMap_comp hf) R p c =
      properMap g hg R p (properMap f hf R p c) := by
  classical
  apply (locallyFiniteChainEquivCellFun M R p).injective
  funext d
  let E := (finite_map_single_apply_ne_zero g hg R p d).toFinset
  let S₁ := (finite_map_single_apply_ne_zero (g.comp f) (hg.simplicialMap_comp hf) R p d).toFinset
  let S₂ := E.biUnion fun e ↦ (finite_map_single_apply_ne_zero f hf R p e).toFinset
  have hSgf : S₁ ⊆ S₁ ∪ S₂ := Finset.subset_union_left
  have hSf : ∀ e ∈ E, (finite_map_single_apply_ne_zero f hf R p e).toFinset ⊆ S₁ ∪ S₂ :=
    fun e he ↦ (Finset.subset_biUnion_of_mem
      (fun e ↦ (finite_map_single_apply_ne_zero f hf R p e).toFinset) he).trans
        Finset.subset_union_right
  rw [properMap, properKernelMap_equivCellFun_of_subset _ _ c d hSgf,
    properMap, properKernelMap_equivCellFun]
  calc
    ∑ s ∈ S₁ ∪ S₂, locallyFiniteChainEquivCellFun K R p c s *
        TauCeti.OrderedSimplicialChain.map R (g.comp f) p (Finsupp.single s 1) d
      = ∑ s ∈ S₁ ∪ S₂, locallyFiniteChainEquivCellFun K R p c s *
          ∑ e ∈ E, TauCeti.OrderedSimplicialChain.map R f p (Finsupp.single s 1) e *
            TauCeti.OrderedSimplicialChain.map R g p (Finsupp.single e 1) d := by
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        congr 1
        have hcomp := DFunLike.congr_fun
          (LinearMap.congr_fun (TauCeti.OrderedSimplicialChain.map_comp f g p)
            (Finsupp.single s (1 : R))) d
        rw [hcomp, LinearMap.comp_apply]
        set x := TauCeti.OrderedSimplicialChain.map R f p (Finsupp.single s (1 : R))
        have hx : x = ∑ e ∈ x.support, x e • Finsupp.single e (1 : R) := by
          conv_lhs => rw [← Finsupp.sum_single x]
          rw [Finsupp.sum]
          refine Finset.sum_congr rfl fun e _ ↦ ?_
          rw [Finsupp.smul_single, smul_eq_mul, mul_one]
        have h1 : TauCeti.OrderedSimplicialChain.map R g p x d =
            ∑ e ∈ x.support, x e *
              TauCeti.OrderedSimplicialChain.map R g p (Finsupp.single e 1) d := by
          conv_lhs => rw [hx, map_sum]
          rw [Finsupp.finsetSum_apply]
          refine Finset.sum_congr rfl fun e _ ↦ ?_
          rw [map_smul, Finsupp.smul_apply, smul_eq_mul]
        rw [h1]
        have hA : ∑ e ∈ x.support, x e *
              TauCeti.OrderedSimplicialChain.map R g p (Finsupp.single e 1) d =
            ∑ e ∈ x.support ∪ E, x e *
              TauCeti.OrderedSimplicialChain.map R g p (Finsupp.single e 1) d := by
          refine Finset.sum_subset Finset.subset_union_left fun e _ hnot ↦ ?_
          rw [Finsupp.notMem_support_iff.mp hnot, zero_mul]
        have hB : ∑ e ∈ E, x e *
              TauCeti.OrderedSimplicialChain.map R g p (Finsupp.single e 1) d =
            ∑ e ∈ x.support ∪ E, x e *
              TauCeti.OrderedSimplicialChain.map R g p (Finsupp.single e 1) d := by
          refine Finset.sum_subset Finset.subset_union_right fun e _ hnot ↦ ?_
          have h0 : TauCeti.OrderedSimplicialChain.map R g p (Finsupp.single e 1) d = 0 := by
            by_contra hne
            exact hnot ((finite_map_single_apply_ne_zero g hg R p d).mem_toFinset.mpr hne)
          rw [h0, mul_zero]
        rw [hA, ← hB]
    _ = ∑ s ∈ S₁ ∪ S₂, ∑ e ∈ E,
          (locallyFiniteChainEquivCellFun K R p c s *
            TauCeti.OrderedSimplicialChain.map R f p (Finsupp.single s 1) e) *
            TauCeti.OrderedSimplicialChain.map R g p (Finsupp.single e 1) d := by
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun e _ ↦ (mul_assoc _ _ _).symm
    _ = ∑ e ∈ E, ∑ s ∈ S₁ ∪ S₂,
          (locallyFiniteChainEquivCellFun K R p c s *
            TauCeti.OrderedSimplicialChain.map R f p (Finsupp.single s 1) e) *
            TauCeti.OrderedSimplicialChain.map R g p (Finsupp.single e 1) d := Finset.sum_comm
    _ = ∑ e ∈ E, locallyFiniteChainEquivCellFun L R p (properMap f hf R p c) e *
          TauCeti.OrderedSimplicialChain.map R g p (Finsupp.single e 1) d := by
        refine Finset.sum_congr rfl fun e he ↦ ?_
        rw [← Finset.sum_mul, properMap, properKernelMap_equivCellFun_of_subset _ _ c e (hSf e he)]

/-- For an injective simplicial map, `LocallyFiniteChain.properMap` agrees with
`LocallyFiniteChain.pushforward`. -/
theorem properMap_eq_pushforward_of_injective {ι κ : Type u} [LinearOrder ι] [LinearOrder κ]
    {K : AbstractSimplicialComplex ι} {L : AbstractSimplicialComplex κ}
    (f : PreAbstractSimplicialComplex.SimplicialMap
      K.toPreAbstractSimplicialComplex L.toPreAbstractSimplicialComplex)
    (hf_inj : Function.Injective f)
    (hMap : ∀ s ∈ K.faces, Finset.map ⟨f, hf_inj⟩ s ∈ L.faces)
    (R : Type v) [Ring R] (p : ℕ) (c : K.LocallyFiniteChain R p) :
    properMap f (isProperVertexMap_of_injective hf_inj) R p c =
      _root_.AbstractSimplicialComplex.LocallyFiniteChain.pushforward hf_inj hMap R p c := by
  classical
  apply (locallyFiniteChainEquivCellFun L R p).injective
  funext d
  let ωK := canonicalOrientationChoice K p
  let ωL := canonicalOrientationChoice L p
  by_cases hex : ∃ s₀ : K.RealizationCell p, Finset.map ⟨f, hf_inj⟩ s₀.1.1 = d.1.1
  · obtain ⟨s₀, hs₀⟩ := hex
    rw [properMap, properKernelMap_equivCellFun_of_subset _ _ c d (Finset.subset_insert s₀ _)]
    rw [Finset.sum_eq_single s₀]
    · rw [locallyFiniteChainEquivCellFun_apply, locallyFiniteChainEquivCellFun_apply,
        TauCeti.OrderedSimplicialChain.map_single, one_smul]
      have hfg_inj : Function.Injective (f ∘ s₀.vertexEmbedding) :=
        hf_inj.comp s₀.vertexEmbedding.injective
      have hfg_img : Finset.univ.image (f ∘ s₀.vertexEmbedding) = d.1.1 := by
        rw [Finset.image_comp, RealizationCell.image_vertexEmbedding]
        rw [Finset.map_eq_image] at hs₀
        exact hs₀
      have hfg_mem : Finset.univ.image (f ∘ s₀.vertexEmbedding) ∈ L := hfg_img ▸ d.1.2
      obtain ⟨d', π, hπeq⟩ := RealizationCell.exists_eq_vertexEmbedding_comp hfg_inj hfg_mem
      have hd' : d' = d := by
        apply RealizationCell.ext
        have h1 : Finset.univ.image (d'.vertexEmbedding ∘ π) = d'.1.1 := by
          rw [Finset.image_comp, Finset.image_univ_of_surjective π.surjective,
            RealizationCell.image_vertexEmbedding]
        rw [← h1, ← hπeq, hfg_img]
      subst d'
      rw [hπeq, TauCeti.OrderedSimplicialChain.tupleChain_vertexEmbedding_comp,
        Finsupp.smul_apply, Finsupp.single_eq_same, Units.smul_def, zsmul_eq_mul, mul_one,
        ← Int.cast_comm, ← zsmul_eq_mul]
      have hmemK : Finset.univ.map s₀.vertexEmbedding ∈ K := by
        rw [Finset.map_eq_image, RealizationCell.image_vertexEmbedding]; exact s₀.1.2
      have hmemL : Finset.univ.map d.vertexEmbedding ∈ L := by
        rw [Finset.map_eq_image, RealizationCell.image_vertexEmbedding]; exact d.1.2
      have hcanK : ωK.simplex s₀ = OrientedSimplex.ofMap K s₀.vertexEmbedding hmemK := by
        change OrientedSimplex.ofOrdering K s₀ (canonicalOrdering s₀) = _
        rw [ofOrdering_eq_ofMap, OrientedSimplex.ofMap_eq_ofMap_iff]
        exact ⟨1, Subgroup.one_mem _, rfl⟩
      have hcanL : ωL.simplex d = OrientedSimplex.ofMap L d.vertexEmbedding hmemL := by
        change OrientedSimplex.ofOrdering L d (canonicalOrdering d) = _
        rw [ofOrdering_eq_ofMap, OrientedSimplex.ofMap_eq_ofMap_iff]
        exact ⟨1, Subgroup.one_mem _, rfl⟩
      have hmap_emb : OrientedSimplex.mapInjective (K₁ := K) (K₂ := L) hf_inj hMap
            (ωK.simplex s₀) =
          OrientedSimplex.ofMap L (s₀.vertexEmbedding.trans ⟨f, hf_inj⟩)
            (by rw [← Finset.map_map]; exact hMap _ hmemK) := by
        rw [hcanK, mapInjective_ofMap]
      by_cases hsign : Equiv.Perm.sign π = 1
      · have hπalt : π ∈ alternatingGroup (Fin (p + 1)) :=
          Equiv.Perm.mem_alternatingGroup.mpr hsign
        have heq_simplex : OrientedSimplex.mapInjective (K₁ := K) (K₂ := L) hf_inj hMap
            (ωK.simplex s₀) = ωL.simplex d := by
          rw [hmap_emb, hcanL, OrientedSimplex.ofMap_eq_ofMap_iff]
          exact ⟨π⁻¹, Subgroup.inv_mem _ hπalt, funext fun i ↦ by
            have := congrFun hπeq (π⁻¹ i)
            simpa [Function.comp_apply] using this⟩
        rw [hsign, Units.val_one, one_zsmul, ← heq_simplex,
          _root_.AbstractSimplicialComplex.LocallyFiniteChain.pushforward_apply_mapInjective]
      · have hsign_neg : Equiv.Perm.sign π = -1 :=
          (Int.units_eq_one_or (Equiv.Perm.sign π)).resolve_left hsign
        have hne_simplex : OrientedSimplex.mapInjective (K₁ := K) (K₂ := L) hf_inj hMap
            (ωK.simplex s₀) ≠ ωL.simplex d := by
          intro heq
          rw [hmap_emb, hcanL, OrientedSimplex.ofMap_eq_ofMap_iff] at heq
          obtain ⟨τ, hτ, hcomp⟩ := heq
          have hτeq : τ = π⁻¹ := Equiv.ext fun i ↦ by
            have h1 := congrFun hcomp i
            have h2 := congrFun hπeq (τ i)
            dsimp [Function.comp_apply] at h1 h2
            have h3 : π (τ i) = i := d.vertexEmbedding.injective (h2.symm.trans h1)
            calc
              τ i = π⁻¹ (π (τ i)) := (π.symm_apply_apply _).symm
              _ = π⁻¹ i := by rw [h3]
          have hπalt : π ∈ alternatingGroup (Fin (p + 1)) :=
            (Subgroup.inv_mem_iff (H := alternatingGroup (Fin (p + 1)))).mp (hτeq ▸ hτ)
          exact hsign (Equiv.Perm.mem_alternatingGroup.mp hπalt)
        have hface_eq : (OrientedSimplex.mapInjective (K₁ := K) (K₂ := L) hf_inj hMap
            (ωK.simplex s₀)).face = (ωL.simplex d).face := by
          apply RealizationCell.ext
          rw [mapInjective_face_val, OrientationChoice.simplex_face,
            OrientationChoice.simplex_face, hs₀]
        have hopp : (OrientedSimplex.mapInjective (K₁ := K) (K₂ := L) hf_inj hMap
            (ωK.simplex s₀)).IsOpposite (ωL.simplex d) :=
          (OrientedSimplex.isOpposite_iff _ _).mpr ⟨hface_eq, hne_simplex⟩
        rw [hsign_neg, Units.val_neg, Units.val_one, neg_one_zsmul,
          (_root_.AbstractSimplicialComplex.LocallyFiniteChain.pushforward
            hf_inj hMap R p c).map_opposite hopp,
          _root_.AbstractSimplicialComplex.LocallyFiniteChain.pushforward_apply_mapInjective]
    · intro s _ hne
      have h0 : TauCeti.OrderedSimplicialChain.map R f p (Finsupp.single s 1) d = 0 := by
        by_contra hnz
        rw [TauCeti.OrderedSimplicialChain.map_single, one_smul] at hnz
        have himg := (tupleChain_apply_ne_zero_imp hnz).2
        rw [Finset.image_comp, RealizationCell.image_vertexEmbedding] at himg
        have hmap_eq : Finset.map ⟨f, hf_inj⟩ s.1.1 = d.1.1 := by
          rw [Finset.map_eq_image]; exact himg
        exact hne (RealizationCell.ext (Finset.map_injective ⟨f, hf_inj⟩ (hmap_eq.trans hs₀.symm)))
      rw [h0, mul_zero]
    · intro hnot
      exact False.elim (hnot (Finset.mem_insert_self s₀ _))
  · rw [properMap, properKernelMap_equivCellFun, locallyFiniteChainEquivCellFun_apply]
    have hsum0 : ∑ s ∈ (finite_map_single_apply_ne_zero f
        (isProperVertexMap_of_injective hf_inj) R p d).toFinset,
        locallyFiniteChainEquivCellFun K R p c s *
          TauCeti.OrderedSimplicialChain.map R f p (Finsupp.single s 1) d = 0 := by
      refine Finset.sum_eq_zero fun s _ ↦ ?_
      have h0 : TauCeti.OrderedSimplicialChain.map R f p (Finsupp.single s 1) d = 0 := by
        by_contra hnz
        rw [TauCeti.OrderedSimplicialChain.map_single, one_smul] at hnz
        have himg := (tupleChain_apply_ne_zero_imp hnz).2
        rw [Finset.image_comp, RealizationCell.image_vertexEmbedding] at himg
        exact hex ⟨s, by rw [Finset.map_eq_image]; exact himg⟩
      rw [h0, mul_zero]
    have hnot : ¬ ∃ σ : K.OrientedSimplex p,
        OrientedSimplex.mapInjective (K₁ := K) (K₂ := L) hf_inj hMap σ = ωL.simplex d := by
      rintro ⟨σ, hσ⟩
      refine hex ⟨σ.face, ?_⟩
      have hv := congrArg (fun τ : L.OrientedSimplex p ↦ τ.face.1.1) hσ
      simpa [mapInjective_face_val, OrientationChoice.simplex_face] using hv
    rw [hsum0,
      _root_.AbstractSimplicialComplex.LocallyFiniteChain.pushforward_apply_of_not_exists
        hf_inj hMap c (ωL.simplex d) hnot]

end LocallyFiniteChain

/-- Pushforward of locally finite chains along a proper simplicial map commutes with
`locallyFiniteBoundary`. -/
theorem locallyFiniteBoundary_properMap {ι : Type u} {κ : Type w}
    [LinearOrder ι] [LinearOrder κ]
    {K : AbstractSimplicialComplex ι} {L : AbstractSimplicialComplex κ}
    (hK : K.IsLocallyFinite) (hL : L.IsLocallyFinite)
    (f : PreAbstractSimplicialComplex.SimplicialMap
      K.toPreAbstractSimplicialComplex L.toPreAbstractSimplicialComplex)
    (hf : IsProperVertexMap f) (R : Type v) [Ring R] (p : ℕ)
    (c : K.LocallyFiniteChain R (p + 1)) :
    locallyFiniteBoundary hL R p (LocallyFiniteChain.properMap f hf R (p + 1) c) =
      LocallyFiniteChain.properMap f hf R p (locallyFiniteBoundary hK R p c) := by
  refine LocallyFiniteChain.locallyFiniteBoundary_properKernelMap hK hL
    (fun s e ↦ TauCeti.OrderedSimplicialChain.map R f (p + 1) (Finsupp.single s 1) e)
    (finite_map_single_apply_ne_zero f hf R (p + 1))
    (fun t d ↦ TauCeti.OrderedSimplicialChain.map R f p (Finsupp.single t 1) d)
    (finite_map_single_apply_ne_zero f hf R p) ?_ c
  intro s d
  rw [← boundary_ordered_apply_eq_sum_coboundary hL R
    (TauCeti.OrderedSimplicialChain.map R f (p + 1) (Finsupp.single s 1)) d]
  have hcomm := DFunLike.congr_fun
    (LinearMap.congr_fun (TauCeti.OrderedSimplicialChain.boundary_comp_map f p)
      (Finsupp.single s (1 : R))) d
  simp only [LinearMap.comp_apply] at hcomm
  rw [hcomm, TauCeti.OrderedSimplicialChain.boundary_single, map_sum, Finsupp.finsetSum_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_smul, Finsupp.smul_apply, smul_eq_mul]

/-- Induced `R`-linear map on locally finite homology along a proper simplicial map. -/
noncomputable def LocallyFiniteHomology.properMap {ι : Type u} {κ : Type w}
    [LinearOrder ι] [LinearOrder κ]
    {K : AbstractSimplicialComplex ι} {L : AbstractSimplicialComplex κ}
    (hK : K.IsLocallyFinite) (hL : L.IsLocallyFinite)
    (f : PreAbstractSimplicialComplex.SimplicialMap
      K.toPreAbstractSimplicialComplex L.toPreAbstractSimplicialComplex)
    (hf : IsProperVertexMap f) (R : Type v) [Ring R] (p : ℕ) :
    LocallyFiniteHomology hK R p →ₗ[R] LocallyFiniteHomology hL R p :=
  Submodule.mapQ (locallyFiniteBoundaries hK R p) (locallyFiniteBoundaries hL R p)
    (LinearMap.restrict (LocallyFiniteChain.properMap f hf R p) fun c hc ↦ by
      cases p with
      | zero => trivial
      | succ m =>
        change locallyFiniteBoundary hL R m (LocallyFiniteChain.properMap f hf R (m + 1) c) = 0
        rw [locallyFiniteBoundary_properMap hK hL f hf R m c]
        have hc0 : locallyFiniteBoundary hK R m c = 0 := hc
        rw [hc0, map_zero])
    (by
      rintro ⟨c, hc⟩ hd
      change c ∈ LinearMap.range (locallyFiniteBoundary hK R p) at hd
      change LocallyFiniteChain.properMap f hf R p c ∈
        LinearMap.range (locallyFiniteBoundary hL R p)
      obtain ⟨w, rfl⟩ := hd
      exact ⟨LocallyFiniteChain.properMap f hf R (p + 1) w,
        locallyFiniteBoundary_properMap hK hL f hf R p w⟩)

/-- Evaluating `LocallyFiniteHomology.properMap` on a homology class represented by a cycle `z`. -/
@[simp]
theorem LocallyFiniteHomology.properMap_mk {ι : Type u} {κ : Type w}
    [LinearOrder ι] [LinearOrder κ]
    {K : AbstractSimplicialComplex ι} {L : AbstractSimplicialComplex κ}
    (hK : K.IsLocallyFinite) (hL : L.IsLocallyFinite)
    (f : PreAbstractSimplicialComplex.SimplicialMap
      K.toPreAbstractSimplicialComplex L.toPreAbstractSimplicialComplex)
    (hf : IsProperVertexMap f) (R : Type v) [Ring R] (p : ℕ)
    (z : locallyFiniteCycles hK R p) :
    LocallyFiniteHomology.properMap hK hL f hf R p (Submodule.Quotient.mk z) =
      Submodule.Quotient.mk ⟨LocallyFiniteChain.properMap f hf R p z.1, by
        cases p with
        | zero => trivial
        | succ m =>
          change locallyFiniteBoundary hL R m
            (LocallyFiniteChain.properMap f hf R (m + 1) z.1) = 0
          rw [locallyFiniteBoundary_properMap hK hL f hf R m z.1]
          have hz0 : locallyFiniteBoundary hK R m z.1 = 0 := z.2
          rw [hz0, map_zero]⟩ := by
  exact Submodule.mapQ_apply _ _ _ z

/-- The identity simplicial map induces the identity on locally finite homology. -/
theorem LocallyFiniteHomology.properMap_id {ι : Type u} [LinearOrder ι]
    {K : AbstractSimplicialComplex ι} (hK : K.IsLocallyFinite) (R : Type v) [Ring R] (p : ℕ) :
    LocallyFiniteHomology.properMap hK hK
      (PreAbstractSimplicialComplex.SimplicialMap.id K.toPreAbstractSimplicialComplex)
      (isProperVertexMap_simplicialMap_id K) R p = LinearMap.id := by
  change Submodule.mapQ _ _ _ _ = LinearMap.id
  rw [← Submodule.mapQ_id]
  congr 1
  refine LinearMap.ext fun ⟨c, _⟩ ↦ Subtype.ext ?_
  exact LocallyFiniteChain.properMap_id K R p c

/-- Functoriality of `LocallyFiniteHomology.properMap` under composition. -/
theorem LocallyFiniteHomology.properMap_comp {ι : Type u} {κ : Type w} {τ : Type u'}
    [LinearOrder ι] [LinearOrder κ] [LinearOrder τ]
    {K : AbstractSimplicialComplex ι} {L : AbstractSimplicialComplex κ}
    {M : AbstractSimplicialComplex τ}
    (hK : K.IsLocallyFinite) (hL : L.IsLocallyFinite) (hM : M.IsLocallyFinite)
    (g : PreAbstractSimplicialComplex.SimplicialMap
      L.toPreAbstractSimplicialComplex M.toPreAbstractSimplicialComplex)
    (f : PreAbstractSimplicialComplex.SimplicialMap
      K.toPreAbstractSimplicialComplex L.toPreAbstractSimplicialComplex)
    (hg : IsProperVertexMap g) (hf : IsProperVertexMap f) (R : Type v) [Ring R] (p : ℕ) :
    LocallyFiniteHomology.properMap hK hM (g.comp f) (hg.simplicialMap_comp hf) R p =
      (LocallyFiniteHomology.properMap hL hM g hg R p).comp
        (LocallyFiniteHomology.properMap hK hL f hf R p) := by
  change Submodule.mapQ _ _ _ _ = (Submodule.mapQ _ _ _ _).comp (Submodule.mapQ _ _ _ _)
  rw [← Submodule.mapQ_comp]
  congr 1
  refine LinearMap.ext fun ⟨c, _⟩ ↦ Subtype.ext ?_
  exact LocallyFiniteChain.properMap_comp g f hg hf R p c

end ProperSimplicialMap

/-! ### 4. Proper contiguous prism homotopy and infinite telescoping -/

section ProperPrism

variable {ι : Type u} {κ : Type w} [LinearOrder ι] [LinearOrder κ]
variable {K : AbstractSimplicialComplex ι} {L : AbstractSimplicialComplex κ}

/-- Support characterization for the ordered prism operator: if `e` appears with nonzero
coefficient in `prism R f g p (single s 1)`, then every vertex of `s` maps via `f` or `g` into
`e`, and at least one vertex `v ∈ s` satisfies `f v ≠ g v` with both `f v, g v ∈ e`. -/
theorem prism_single_apply_ne_zero_imp {R : Type v} [Ring R]
    (f g : PreAbstractSimplicialComplex.SimplicialMap
      K.toPreAbstractSimplicialComplex L.toPreAbstractSimplicialComplex)
    {p : ℕ} {s : K.RealizationCell p} {e : L.RealizationCell (p + 1)}
    (hne : prism R f g p (Finsupp.single s 1) e ≠ 0) :
    (∀ v ∈ s.1.1, f v ∈ e.1.1 ∨ g v ∈ e.1.1) ∧
      (∃ v ∈ s.1.1, f v ≠ g v ∧ f v ∈ e.1.1 ∧ g v ∈ e.1.1) := by
  rw [prism_single, one_smul, Finsupp.finsetSum_apply] at hne
  obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  rw [Finsupp.smul_apply, smul_eq_mul] at hi
  have htu : TauCeti.OrderedSimplicialChain.tupleChain R (prismTuple f g s i) e ≠ 0 := fun h0 ↦
    hi (by rw [h0, mul_zero])
  obtain ⟨hinj, himg⟩ := tupleChain_apply_ne_zero_imp htu
  refine ⟨fun v hv ↦ ?_, ?_⟩
  · have hv' : v ∈ Finset.univ.image s.vertexEmbedding := by
      rwa [RealizationCell.image_vertexEmbedding]
    obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp hv'
    by_cases hki : (k : ℕ) ≤ i
    · left
      have hmem : prismTuple f g s i k.castSucc ∈ Finset.univ.image (prismTuple f g s i) :=
        Finset.mem_image.mpr ⟨k.castSucc, Finset.mem_univ _, rfl⟩
      rw [himg, prismTuple_apply_le f g s i k.castSucc (by simpa using hki)] at hmem
      exact hmem
    · right
      have hgt : (i : ℕ) < (k.succ : ℕ) := by simp; omega
      have hmem : prismTuple f g s i k.succ ∈ Finset.univ.image (prismTuple f g s i) :=
        Finset.mem_image.mpr ⟨k.succ, Finset.mem_univ _, rfl⟩
      rw [himg, prismTuple_apply_gt f g s i k.succ hgt] at hmem
      simpa using hmem
  · refine ⟨s.vertexEmbedding i, s.vertexEmbedding_mem i, ?_, ?_, ?_⟩
    · intro heq
      have h1 : prismTuple f g s i i.castSucc = f (s.vertexEmbedding i) :=
        prismTuple_apply_le f g s i i.castSucc (by simp)
      have h2 : prismTuple f g s i i.succ = g (s.vertexEmbedding i) := by
        simpa using prismTuple_apply_gt f g s i i.succ (by simp)
      exact (Fin.castSucc_lt_succ (i := i)).ne (hinj (h1.trans (heq.trans h2.symm)))
    · have hmem : prismTuple f g s i i.castSucc ∈ Finset.univ.image (prismTuple f g s i) :=
        Finset.mem_image.mpr ⟨i.castSucc, Finset.mem_univ _, rfl⟩
      rw [himg, prismTuple_apply_le f g s i i.castSucc (by simp)] at hmem
      exact hmem
    · have hmem : prismTuple f g s i i.succ ∈ Finset.univ.image (prismTuple f g s i) :=
        Finset.mem_image.mpr ⟨i.succ, Finset.mem_univ _, rfl⟩
      rw [himg, prismTuple_apply_gt f g s i i.succ (by simp)] at hmem
      simpa using hmem

/-- For two proper simplicial maps `f, g : K → L`, only finitely many `p`-cells `s` of `K` have
nonzero prism coefficient at a given `(p + 1)`-cell `e` of `L`. -/
theorem finite_prism_single_apply_ne_zero
    (f g : PreAbstractSimplicialComplex.SimplicialMap
      K.toPreAbstractSimplicialComplex L.toPreAbstractSimplicialComplex)
    (hf : IsProperVertexMap f) (hg : IsProperVertexMap g)
    (R : Type v) [Ring R] (p : ℕ) (e : L.RealizationCell (p + 1)) :
    {s : K.RealizationCell p | prism R f g p (Finsupp.single s 1) e ≠ 0}.Finite := by
  have hfinA : ((f ⁻¹' (e.1.1 : Set κ)) ∪ (g ⁻¹' (e.1.1 : Set κ))).Finite :=
    (hf.preimage_finite e.1.1.finite_toSet).union (hg.preimage_finite e.1.1.finite_toSet)
  refine (finite_cells_subset_finite hfinA).subset fun s hs ↦ ?_
  intro v hv
  exact (prism_single_apply_ne_zero_imp f g hs).1 v hv

namespace LocallyFiniteChain

/-- The prism chain homotopy operator on locally finite chains induced by two proper contiguous
simplicial maps `f, g : K → L`. -/
noncomputable def properPrism
    (f g : PreAbstractSimplicialComplex.SimplicialMap
      K.toPreAbstractSimplicialComplex L.toPreAbstractSimplicialComplex)
    (hf : IsProperVertexMap f) (hg : IsProperVertexMap g)
    (_hfg : PreAbstractSimplicialComplex.AreContiguous f g)
    (R : Type v) [Ring R] (p : ℕ) :
    K.LocallyFiniteChain R p →ₗ[R] L.LocallyFiniteChain R (p + 1) :=
  properKernelMap
    (fun s e ↦ prism R f g p (Finsupp.single s 1) e)
    (finite_prism_single_apply_ne_zero f g hf hg R p)

/-- Evaluating `LocallyFiniteChain.properPrism` in cell-function coordinates. -/
theorem properPrism_equivCellFun
    (f g : PreAbstractSimplicialComplex.SimplicialMap
      K.toPreAbstractSimplicialComplex L.toPreAbstractSimplicialComplex)
    (hf : IsProperVertexMap f) (hg : IsProperVertexMap g)
    (hfg : PreAbstractSimplicialComplex.AreContiguous f g)
    (R : Type v) [Ring R] (p : ℕ)
    (c : K.LocallyFiniteChain R p) (e : L.RealizationCell (p + 1)) :
    locallyFiniteChainEquivCellFun L R (p + 1) (properPrism f g hf hg hfg R p c) e =
      ∑ s ∈ (finite_prism_single_apply_ne_zero f g hf hg R p e).toFinset,
        locallyFiniteChainEquivCellFun K R p c s * prism R f g p (Finsupp.single s 1) e :=
  properKernelMap_equivCellFun _ _ c e

end LocallyFiniteChain

/-- Degree-zero prism homotopy identity on locally finite chains:
`∂₀ (P₀ c) = g_* c - f_* c`. -/
theorem locallyFiniteBoundary_properPrism_zero (hL : L.IsLocallyFinite)
    (f g : PreAbstractSimplicialComplex.SimplicialMap
      K.toPreAbstractSimplicialComplex L.toPreAbstractSimplicialComplex)
    (hf : IsProperVertexMap f) (hg : IsProperVertexMap g)
    (hfg : PreAbstractSimplicialComplex.AreContiguous f g)
    (R : Type v) [Ring R] (c : K.LocallyFiniteChain R 0) :
    locallyFiniteBoundary hL R 0 (LocallyFiniteChain.properPrism f g hf hg hfg R 0 c) =
      LocallyFiniteChain.properMap g hg R 0 c - LocallyFiniteChain.properMap f hf R 0 c := by
  classical
  apply (locallyFiniteChainEquivCellFun L R 0).injective
  funext d
  let E := (hL.finite_coboundaryCells ((canonicalOrientationChoice L 0).simplex d)).toFinset
  let S₁ := E.biUnion fun e ↦ (finite_prism_single_apply_ne_zero f g hf hg R 0 e).toFinset
  let S₂ := (finite_map_single_apply_ne_zero g hg R 0 d).toFinset ∪
    (finite_map_single_apply_ne_zero f hf R 0 d).toFinset
  have hSP : ∀ e ∈ E, (finite_prism_single_apply_ne_zero f g hf hg R 0 e).toFinset ⊆ S₁ ∪ S₂ :=
    fun e he ↦ (Finset.subset_biUnion_of_mem
      (fun e ↦ (finite_prism_single_apply_ne_zero f g hf hg R 0 e).toFinset) he).trans
        Finset.subset_union_left
  have hSg : (finite_map_single_apply_ne_zero g hg R 0 d).toFinset ⊆ S₁ ∪ S₂ :=
    Finset.subset_union_left.trans Finset.subset_union_right
  have hSf : (finite_map_single_apply_ne_zero f hf R 0 d).toFinset ⊆ S₁ ∪ S₂ :=
    Finset.subset_union_right.trans Finset.subset_union_right
  simp only [map_sub, Pi.sub_apply]
  rw [LocallyFiniteChain.properPrism,
    LocallyFiniteChain.boundary_properKernelMap_equivCellFun_eq hL _ _ c d hSP,
    LocallyFiniteChain.properMap,
    LocallyFiniteChain.properKernelMap_equivCellFun_of_subset _ _ c d hSg,
    LocallyFiniteChain.properMap,
    LocallyFiniteChain.properKernelMap_equivCellFun_of_subset _ _ c d hSf,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [← mul_sub]
  congr 1
  rw [← boundary_ordered_apply_eq_sum_coboundary hL R
    (prism R f g 0 (Finsupp.single s 1)) d]
  have h0 := DFunLike.congr_fun
    (LinearMap.congr_fun (boundary_comp_prism_zero (R := R) hfg) (Finsupp.single s 1)) d
  simpa [LinearMap.comp_apply, LinearMap.sub_apply] using h0

/-- Full higher-degree prism chain-homotopy identity on locally finite chains:
`∂_{m+1} (P_{m+1} c) + P_m (∂_m c) = g_* c - f_* c`. -/
theorem locallyFiniteBoundary_properPrism_add_properPrism_boundary
    (hK : K.IsLocallyFinite) (hL : L.IsLocallyFinite)
    (f g : PreAbstractSimplicialComplex.SimplicialMap
      K.toPreAbstractSimplicialComplex L.toPreAbstractSimplicialComplex)
    (hf : IsProperVertexMap f) (hg : IsProperVertexMap g)
    (hfg : PreAbstractSimplicialComplex.AreContiguous f g)
    (R : Type v) [Ring R] (m : ℕ) (c : K.LocallyFiniteChain R (m + 1)) :
    locallyFiniteBoundary hL R (m + 1)
        (LocallyFiniteChain.properPrism f g hf hg hfg R (m + 1) c) +
      LocallyFiniteChain.properPrism f g hf hg hfg R m (locallyFiniteBoundary hK R m c) =
    LocallyFiniteChain.properMap g hg R (m + 1) c -
      LocallyFiniteChain.properMap f hf R (m + 1) c := by
  refine LocallyFiniteChain.locallyFiniteBoundary_properKernelHomotopy hK hL
    (fun s e ↦ prism R f g (m + 1) (Finsupp.single s 1) e)
    (finite_prism_single_apply_ne_zero f g hf hg R (m + 1))
    (fun t d ↦ prism R f g m (Finsupp.single t 1) d)
    (finite_prism_single_apply_ne_zero f g hf hg R m)
    (fun s d ↦ TauCeti.OrderedSimplicialChain.map R f (m + 1) (Finsupp.single s 1) d)
    (finite_map_single_apply_ne_zero f hf R (m + 1))
    (fun s d ↦ TauCeti.OrderedSimplicialChain.map R g (m + 1) (Finsupp.single s 1) d)
    (finite_map_single_apply_ne_zero g hg R (m + 1)) ?_ c
  intro s d
  rw [← boundary_ordered_apply_eq_sum_coboundary hL R
    (prism R f g (m + 1) (Finsupp.single s 1)) d]
  have hhom := DFunLike.congr_fun
    (LinearMap.congr_fun (boundary_comp_prism_add_prism_comp_boundary (R := R) hfg m)
      (Finsupp.single s 1)) d
  simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.sub_apply, Finsupp.add_apply,
    Finsupp.sub_apply, TauCeti.OrderedSimplicialChain.boundary_single, map_sum,
    Finsupp.finsetSum_apply] at hhom
  rw [← hhom]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_smul, Finsupp.smul_apply, smul_eq_mul]

/-- On a locally finite `(m + 1)`-cycle `c`, the boundary of the proper prism chain equals
`g_* c - f_* c`. -/
theorem locallyFiniteBoundary_properPrism (hK : K.IsLocallyFinite) (hL : L.IsLocallyFinite)
    (f g : PreAbstractSimplicialComplex.SimplicialMap
      K.toPreAbstractSimplicialComplex L.toPreAbstractSimplicialComplex)
    (hf : IsProperVertexMap f) (hg : IsProperVertexMap g)
    (hfg : PreAbstractSimplicialComplex.AreContiguous f g)
    (R : Type v) [Ring R] (m : ℕ) (c : K.LocallyFiniteChain R (m + 1))
    (hc : locallyFiniteBoundary hK R m c = 0) :
    locallyFiniteBoundary hL R (m + 1)
        (LocallyFiniteChain.properPrism f g hf hg hfg R (m + 1) c) =
      LocallyFiniteChain.properMap g hg R (m + 1) c -
        LocallyFiniteChain.properMap f hf R (m + 1) c := by
  have h := locallyFiniteBoundary_properPrism_add_properPrism_boundary hK hL f g hf hg hfg R m c
  rw [hc, map_zero, add_zero] at h
  exact h

/-- Two proper contiguous simplicial maps induce the same map on locally finite homology. -/
theorem LocallyFiniteHomology.properMap_eq_of_areContiguous
    (hK : K.IsLocallyFinite) (hL : L.IsLocallyFinite)
    (f g : PreAbstractSimplicialComplex.SimplicialMap
      K.toPreAbstractSimplicialComplex L.toPreAbstractSimplicialComplex)
    (hf : IsProperVertexMap f) (hg : IsProperVertexMap g)
    (hfg : PreAbstractSimplicialComplex.AreContiguous f g)
    (R : Type v) [Ring R] (p : ℕ) :
    LocallyFiniteHomology.properMap hK hL f hf R p =
      LocallyFiniteHomology.properMap hK hL g hg R p := by
  refine LinearMap.ext fun x ↦ ?_
  induction x using Submodule.Quotient.induction_on with
  | H z =>
    symm
    rw [LocallyFiniteHomology.properMap_mk, LocallyFiniteHomology.properMap_mk]
    change (Submodule.Quotient.mk _ :
      (locallyFiniteCycles hL R p) ⧸ (locallyFiniteBoundaries hL R p)) =
      Submodule.Quotient.mk _
    rw [Submodule.Quotient.eq]
    change LocallyFiniteChain.properMap g hg R p z.1 -
        LocallyFiniteChain.properMap f hf R p z.1 ∈
      LinearMap.range (locallyFiniteBoundary hL R p)
    cases p with
    | zero =>
      exact ⟨LocallyFiniteChain.properPrism f g hf hg hfg R 0 z.1,
        locallyFiniteBoundary_properPrism_zero hL f g hf hg hfg R z.1⟩
    | succ m =>
      exact ⟨LocallyFiniteChain.properPrism f g hf hg hfg R (m + 1) z.1,
        locallyFiniteBoundary_properPrism hK hL f g hf hg hfg R m z.1 z.2⟩

private noncomputable def telescopingPrismChain {R : Type v} [Ring R] {m : ℕ}
    (f : ℕ → PreAbstractSimplicialComplex.SimplicialMap
      K.toPreAbstractSimplicialComplex L.toPreAbstractSimplicialComplex)
    (hfin_prism : ∀ e : L.RealizationCell (m + 2),
      {x : ℕ × K.RealizationCell (m + 1) |
        prism R (f x.1) (f (x.1 + 1)) (m + 1) (Finsupp.single x.2 1) e ≠ 0}.Finite)
    (z : K.LocallyFiniteChain R (m + 1)) :
    L.LocallyFiniteChain R (m + 2) :=
  (locallyFiniteChainEquivCellFun L R (m + 2)).symm fun e ↦
    ∑ x ∈ (hfin_prism e).toFinset,
      locallyFiniteChainEquivCellFun K R (m + 1) z x.2 *
        prism R (f x.1) (f (x.1 + 1)) (m + 1) (Finsupp.single x.2 1) e

private theorem telescopingPrismChain_boundary_at_cell
    (hK : K.IsLocallyFinite) (hL : L.IsLocallyFinite) {R : Type v} [Ring R] {m : ℕ}
    (f : ℕ → PreAbstractSimplicialComplex.SimplicialMap
      K.toPreAbstractSimplicialComplex L.toPreAbstractSimplicialComplex)
    (hf : ∀ n, IsProperVertexMap (f n))
    (hcontig : ∀ n, PreAbstractSimplicialComplex.AreContiguous (f n) (f (n + 1)))
    (hfin_prism : ∀ e : L.RealizationCell (m + 2),
      {x : ℕ × K.RealizationCell (m + 1) |
        prism R (f x.1) (f (x.1 + 1)) (m + 1) (Finsupp.single x.2 1) e ≠ 0}.Finite)
    (z : K.LocallyFiniteChain R (m + 1))
    (hz : locallyFiniteBoundary hK R m z = 0)
    (d : L.RealizationCell (m + 1)) (N₀ : ℕ) :
    ∃ N ≥ N₀,
      locallyFiniteChainEquivCellFun L R (m + 1)
          (locallyFiniteBoundary hL R (m + 1) (telescopingPrismChain f hfin_prism z)) d =
        locallyFiniteChainEquivCellFun L R (m + 1)
          (LocallyFiniteChain.properMap (f N) (hf N) R (m + 1) z) d -
        locallyFiniteChainEquivCellFun L R (m + 1)
          (LocallyFiniteChain.properMap (f 0) (hf 0) R (m + 1) z) d := by
  classical
  let E := (hL.finite_coboundaryCells ((canonicalOrientationChoice L (m + 1)).simplex d)).toFinset
  let Mset : Finset ℕ := E.biUnion fun e ↦ (hfin_prism e).toFinset.image Prod.fst
  let N : ℕ := max N₀ (Mset.sup id + 1)
  refine ⟨N, le_max_left _ _, ?_⟩
  let partialPrism : L.LocallyFiniteChain R (m + 2) :=
    ∑ n ∈ Finset.range N,
      LocallyFiniteChain.properPrism (f n) (f (n + 1)) (hf n) (hf (n + 1)) (hcontig n) R (m + 1) z
  have hagree : ∀ e ∈ E,
      locallyFiniteChainEquivCellFun L R (m + 2) (telescopingPrismChain f hfin_prism z) e =
        locallyFiniteChainEquivCellFun L R (m + 2) partialPrism e := by
    intro e he
    let P := (hfin_prism e).toFinset
    let S_e := P.image Prod.snd
    have hPsub : P ⊆ Finset.range N ×ˢ S_e := by
      intro x hx
      rw [Finset.mem_product, Finset.mem_range]
      refine ⟨?_, Finset.mem_image.mpr ⟨x, hx, rfl⟩⟩
      have hxM : x.1 ∈ Mset := Finset.mem_biUnion.mpr ⟨e, he, Finset.mem_image.mpr ⟨x, hx, rfl⟩⟩
      have hle : x.1 ≤ Mset.sup id := Finset.le_sup (f := id) hxM
      exact Nat.lt_of_le_of_lt hle (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right _ _))
    have hLHS : locallyFiniteChainEquivCellFun L R (m + 2)
          (telescopingPrismChain f hfin_prism z) e =
        ∑ x ∈ Finset.range N ×ˢ S_e,
          locallyFiniteChainEquivCellFun K R (m + 1) z x.2 *
            prism R (f x.1) (f (x.1 + 1)) (m + 1) (Finsupp.single x.2 1) e := by
      change locallyFiniteChainEquivCellFun L R (m + 2)
        ((locallyFiniteChainEquivCellFun L R (m + 2)).symm _) e = _
      rw [LinearEquiv.apply_symm_apply]
      refine Finset.sum_subset hPsub fun x _ hnot ↦ ?_
      have h0 : prism R (f x.1) (f (x.1 + 1)) (m + 1) (Finsupp.single x.2 1) e = 0 := by
        by_contra hne
        exact hnot ((hfin_prism e).mem_toFinset.mpr hne)
      rw [h0, mul_zero]
    rw [hLHS, Finset.sum_product, map_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    have hsubn : (finite_prism_single_apply_ne_zero (f n) (f (n + 1)) (hf n) (hf (n + 1))
        R (m + 1) e).toFinset ⊆ S_e := by
      intro s hs
      have hne : prism R (f n) (f (n + 1)) (m + 1) (Finsupp.single s 1) e ≠ 0 :=
        (finite_prism_single_apply_ne_zero (f n) (f (n + 1)) (hf n) (hf (n + 1))
          R (m + 1) e).mem_toFinset.mp hs
      exact Finset.mem_image.mpr ⟨(n, s), (hfin_prism e).mem_toFinset.mpr hne, rfl⟩
    rw [LocallyFiniteChain.properPrism,
      LocallyFiniteChain.properKernelMap_equivCellFun_of_subset _ _ z e hsubn]
  have hbd_eq : locallyFiniteChainEquivCellFun L R (m + 1)
        (locallyFiniteBoundary hL R (m + 1) (telescopingPrismChain f hfin_prism z)) d =
      locallyFiniteChainEquivCellFun L R (m + 1)
        (locallyFiniteBoundary hL R (m + 1) partialPrism) d := by
    rw [locallyFiniteBoundary_equivCellFun, locallyFiniteBoundary_equivCellFun]
    refine Finset.sum_congr rfl fun e he ↦ ?_
    rw [hagree e he]
  rw [hbd_eq]
  have htel : locallyFiniteBoundary hL R (m + 1) partialPrism =
      LocallyFiniteChain.properMap (f N) (hf N) R (m + 1) z -
        LocallyFiniteChain.properMap (f 0) (hf 0) R (m + 1) z := by
    rw [map_sum]
    have hterm : ∀ n ∈ Finset.range N,
        locallyFiniteBoundary hL R (m + 1)
            (LocallyFiniteChain.properPrism (f n) (f (n + 1)) (hf n) (hf (n + 1))
              (hcontig n) R (m + 1) z) =
          LocallyFiniteChain.properMap (f (n + 1)) (hf (n + 1)) R (m + 1) z -
            LocallyFiniteChain.properMap (f n) (hf n) R (m + 1) z :=
      fun n _ ↦ locallyFiniteBoundary_properPrism hK hL (f n) (f (n + 1)) (hf n) (hf (n + 1))
        (hcontig n) R m z hz
    rw [Finset.sum_congr rfl hterm,
      Finset.sum_range_sub (fun n ↦ LocallyFiniteChain.properMap (f n) (hf n) R (m + 1) z)]
  rw [htel, map_sub, Pi.sub_apply]

/-- **Infinite telescoping prism homotopy (stabilizing limit)**: if a sequence of proper contiguous
simplicial maps `f n : K → L` has locally finite combined prism support and stabilizes on every
cell of `L` to a proper simplicial map `fLim`, then for any locally finite `(m + 1)`-cycle `z`,
`fLim_* z - (f 0)_* z` is a locally finite boundary. -/
theorem exists_boundary_eq_properMap_sub_of_telescoping
    (hK : K.IsLocallyFinite) (hL : L.IsLocallyFinite) {R : Type v} [Ring R] {m : ℕ}
    (f : ℕ → PreAbstractSimplicialComplex.SimplicialMap
      K.toPreAbstractSimplicialComplex L.toPreAbstractSimplicialComplex)
    (hf : ∀ n, IsProperVertexMap (f n))
    (hcontig : ∀ n, PreAbstractSimplicialComplex.AreContiguous (f n) (f (n + 1)))
    (fLim : PreAbstractSimplicialComplex.SimplicialMap
      K.toPreAbstractSimplicialComplex L.toPreAbstractSimplicialComplex)
    (hfLim : IsProperVertexMap fLim)
    (hfin_prism : ∀ e : L.RealizationCell (m + 2),
      {x : ℕ × K.RealizationCell (m + 1) |
        prism R (f x.1) (f (x.1 + 1)) (m + 1) (Finsupp.single x.2 1) e ≠ 0}.Finite)
    (hstab : ∀ d : L.RealizationCell (m + 1), ∃ N : ℕ, ∀ n ≥ N,
      ∀ s : K.RealizationCell (m + 1),
        TauCeti.OrderedSimplicialChain.map R (f n) (m + 1) (Finsupp.single s 1) d =
          TauCeti.OrderedSimplicialChain.map R fLim (m + 1) (Finsupp.single s 1) d)
    (z : K.LocallyFiniteChain R (m + 1))
    (hz : locallyFiniteBoundary hK R m z = 0) :
    ∃ w : L.LocallyFiniteChain R (m + 2),
      locallyFiniteBoundary hL R (m + 1) w =
        LocallyFiniteChain.properMap fLim hfLim R (m + 1) z -
          LocallyFiniteChain.properMap (f 0) (hf 0) R (m + 1) z := by
  classical
  refine ⟨telescopingPrismChain f hfin_prism z, ?_⟩
  apply (locallyFiniteChainEquivCellFun L R (m + 1)).injective
  funext d
  obtain ⟨N₀, hN₀⟩ := hstab d
  obtain ⟨N, hNge, hbd⟩ :=
    telescopingPrismChain_boundary_at_cell hK hL f hf hcontig hfin_prism z hz d N₀
  rw [hbd, map_sub, Pi.sub_apply]
  congr 1
  rw [LocallyFiniteChain.properMap,
    LocallyFiniteChain.properKernelMap_equivCellFun_of_subset _ _ z d Finset.subset_union_left,
    LocallyFiniteChain.properMap,
    LocallyFiniteChain.properKernelMap_equivCellFun_of_subset _ _ z d Finset.subset_union_right]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [hN₀ N hNge s]

/-- **Infinite telescoping prism homotopy (escaping sequence)**: if a sequence of proper contiguous
simplicial maps `f n : K → L` has locally finite combined prism support and eventually misses every
cell of `L`, then for any locally finite `(m + 1)`-cycle `z`, `- (f 0)_* z` is a locally finite
boundary. -/
theorem exists_boundary_eq_neg_properMap_of_escaping
    (hK : K.IsLocallyFinite) (hL : L.IsLocallyFinite) {R : Type v} [Ring R] {m : ℕ}
    (f : ℕ → PreAbstractSimplicialComplex.SimplicialMap
      K.toPreAbstractSimplicialComplex L.toPreAbstractSimplicialComplex)
    (hf : ∀ n, IsProperVertexMap (f n))
    (hcontig : ∀ n, PreAbstractSimplicialComplex.AreContiguous (f n) (f (n + 1)))
    (hfin_prism : ∀ e : L.RealizationCell (m + 2),
      {x : ℕ × K.RealizationCell (m + 1) |
        prism R (f x.1) (f (x.1 + 1)) (m + 1) (Finsupp.single x.2 1) e ≠ 0}.Finite)
    (hesc : ∀ d : L.RealizationCell (m + 1), ∃ N : ℕ, ∀ n ≥ N,
      ∀ s : K.RealizationCell (m + 1),
        TauCeti.OrderedSimplicialChain.map R (f n) (m + 1) (Finsupp.single s 1) d = 0)
    (z : K.LocallyFiniteChain R (m + 1))
    (hz : locallyFiniteBoundary hK R m z = 0) :
    ∃ w : L.LocallyFiniteChain R (m + 2),
      locallyFiniteBoundary hL R (m + 1) w =
        - LocallyFiniteChain.properMap (f 0) (hf 0) R (m + 1) z := by
  classical
  refine ⟨telescopingPrismChain f hfin_prism z, ?_⟩
  apply (locallyFiniteChainEquivCellFun L R (m + 1)).injective
  funext d
  obtain ⟨N₀, hN₀⟩ := hesc d
  obtain ⟨N, hNge, hbd⟩ :=
    telescopingPrismChain_boundary_at_cell hK hL f hf hcontig hfin_prism z hz d N₀
  rw [hbd, map_neg, Pi.neg_apply]
  have hzero : locallyFiniteChainEquivCellFun L R (m + 1)
      (LocallyFiniteChain.properMap (f N) (hf N) R (m + 1) z) d = 0 := by
    rw [LocallyFiniteChain.properMap_equivCellFun]
    refine Finset.sum_eq_zero fun s _ ↦ ?_
    rw [hN₀ N hNge s, mul_zero]
  rw [hzero, zero_sub]

end ProperPrism

end PaperLib.AbstractSimplicialComplex
