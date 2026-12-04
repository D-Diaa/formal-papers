/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.Vertex.HolomorphicC24.Defs
public import PaperLib.Algebra.Vertex.HolomorphicC24.CartanLift
public import PaperLib.Algebra.Vertex.HolomorphicC24.LeechAut

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.RootSystem.GeckConstruction.Basis
import PaperLib.Algebra.Vertex.Borcherds.LieQuotient
import PaperLib.Meta.Megatheorem
import TauCeti.Algebra.Lie.BaseChange.Hom
import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.LieAlgebra.BaseChange
import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.LieAlgebra.Dimension
import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.SerrePresentation

/-!
# Lattice VOAs, Cyclic Orbifolds, and Weight-One Uniqueness for Holomorphic $c = 24$ VOAs

Formalizes the lattice vertex operator algebras $V_\Lambda$ (`leechVOA`), $V_{N_r}$
(`niemeierVOA`), and $V_P$ (`latticeVOAOf`), Dong--Mason's semisimple Schellekens decomposition
of $V_{(1)}$, the derived weight-one uniqueness theorem `elms_weightOne_derived_uniqueness`, and
the cyclic orbifold family `ems_leech_cyclic_orbifold` for strongly regular holomorphic $c = 24$
VOAs.

The Leech existence and uniqueness theorem (`borcherds_flm_leechVOA`), the classification of the
$23$ rootful Niemeier lattice VOAs (`borcherds_dm_niemeierVOA`), and the simple affine
decomposition uniqueness theorem (`elms_weightOne_uniqueness`) are all proved here as
`@[megatheorem_corollary]` theorems from the three atomic published `megatheorem` pillars
`dong_mason_schellekens_weightOne`, `elms_weightOne_derived_uniqueness`, and
`ems_leech_cyclic_orbifold` (together with `conway_parker_sloane_leech_deepHoles`), using
standard-Lean-axioms Lie-algebraic theory of the weight-one space $V_{(1)}$ and Serre
presentations of simple Lie algebras.

## Main definitions

* `PaperLib.VertexOperatorAlgebra.HolomorphicC24.weightOneDerived`:
  the derived subalgebra $[V_{(1)}, V_{(1)}] \le V_{(1)}$ of the weight-$1$ Lie algebra.
* `PaperLib.VertexOperatorAlgebra.HolomorphicC24.IsWElementLeechRealization`:
  the arithmetic, fixed-point rank, LCM, frame-shape, and lattice-scaling conditions for a
  $W$-element Leech cyclic-orbifold realization `(τ, β, ℓ, ord)` of a Schellekens decomposition.
* `PaperLib.VertexOperatorAlgebra.HolomorphicC24.leechVOA`:
  the canonical Leech lattice VOA $V_\Lambda$.
* `PaperLib.VertexOperatorAlgebra.HolomorphicC24.niemeierVOA`:
  the $23$ rootful Niemeier lattice VOAs $V_{N_r}$.
* `PaperLib.VertexOperatorAlgebra.HolomorphicC24.niemeierTypeVOA`,
  `PaperLib.VertexOperatorAlgebra.HolomorphicC24.latticeVOAOf`:
  lattice VOA associated with any rank-$24$ even unimodular lattice $P$.

## Main results

* `PaperLib.VertexOperatorAlgebra.HolomorphicC24.dong_mason_schellekens_weightOne`,
  `PaperLib.VertexOperatorAlgebra.HolomorphicC24.elms_weightOne_derived_uniqueness`,
  `PaperLib.VertexOperatorAlgebra.HolomorphicC24.ems_leech_cyclic_orbifold`:
  atomic published `megatheorem` pillars.
* `@[megatheorem_corollary]` theorems in `PaperLib.VertexOperatorAlgebra.HolomorphicC24`:
  `borcherds_flm_leechVOA`, `borcherds_dm_niemeierVOA`, `elms_weightOne_uniqueness`,
  `isLeechVOA_leechVOA`, `not_hasNonAbelianWeightOne_leechVOA`, `finrank_wt_one_leechVOA`,
  `isIso_leechVOA_of_not_hasNonAbelianWeightOne`, `isNiemeierVOA_niemeierVOA`,
  `hasNonAbelianWeightOne_niemeierVOA`, `finrank_wt_one_niemeierVOA`,
  `hasWeightOneDecomposition_niemeierVOA`, `eq_of_isIso_niemeierVOA`,
  `not_isIso_leechVOA_niemeierVOA`, `latticeVOAOf_isIso_leechVOA_iff`,
  `exists_weightOneDecomposition_schellekens`, `isIso_of_perm_weightOneDecomposition`.
* Unmarked theorems in `PaperLib.VertexOperatorAlgebra.HolomorphicC24`
  under standard Lean axioms:
  `wt_one_eq_bot_of_hasWeightOneDecomposition_nil`,
  `not_hasNonAbelianWeightOne_of_hasWeightOneDecomposition_nil`,
  `not_isIso_of_hasNonAbelianWeightOne`, `HasWeightOneDecomposition.of_isIso`,
  `weightOneBracket_mem_weightOneDerived`,
  `weightOneDerived_eq_bot_of_not_hasNonAbelianWeightOne`,
  `weightOneDerived_eq_top_of_hasWeightOneDecomposition`,
  `exists_weightOneDerived_lieEquiv_of_perm`,
  `weightOneDerived_self_lieEquiv`,
  `exists_weightOneDerived_lieEquiv_and_not_isIso_of_wt_one_eq_bot`.

## References

* R. E. Borcherds, *Vertex algebras, Kac-Moody algebras, and the Monster*,
  Proc. Natl. Acad. Sci. USA 83 (1986), 3068–3071, doi:10.1073/pnas.83.10.3068.
* I. B. Frenkel, J. Lepowsky, and A. Meurman, *Vertex Operator Algebras and the Monster*,
  Pure Appl. Math., vol. 134, Academic Press, Boston, 1988.
* C. Dong, *Vertex algebras associated with even lattices*,
  J. Algebra 161 (1993), 245–265, doi:10.1006/jabr.1993.1217.
* C. Dong and J. Lepowsky, *Generalized Vertex Algebras and Relative Vertex Operators*,
  Progr. Math., vol. 112, Birkhäuser, Boston, 1993.
* A. N. Schellekens, *Meromorphic $c = 24$ conformal field theories*,
  Comm. Math. Phys. 153 (1993), 159–185, doi:10.1007/BF02099044.
* B. Bakalov and V. G. Kac, *Twisted modules over lattice vertex algebras*,
  in Lie Theory and Its Applications in Physics V, World Sci. Publ., 2004, pp. 3–26.
* C. Dong and G. Mason, *Holomorphic vertex operator algebras of small central charge*,
  Pacific J. Math. 213 (2004), 253–266, doi:10.2140/pjm.2004.213.253.
* C. Dong and G. Mason, *Rational vertex operator algebras and the effective central charge*,
  Int. Math. Res. Not. 2004 (2004), no. 56, 2989–3008, doi:10.1155/S1073792804140968.
* C. H. Lam and H. Shimakura, *Reverse orbifold construction and uniqueness of holomorphic vertex
  operator algebras*, Trans. Amer. Math. Soc. 372 (2019), no. 10, 7001–7024,
  doi:10.1090/tran/7887.
* C. H. Lam and H. Shimakura, *Inertia groups and uniqueness of holomorphic vertex operator
  algebras*, Transform. Groups 25 (2020), no. 4, 1223–1268, doi:10.1007/s00031-020-09570-8.
* J. van Ekeren, S. Möller, and N. R. Scheithauer, *Construction and classification of
  holomorphic vertex operator algebras*, J. Reine Angew. Math. 759 (2020), 61–99,
  doi:10.1515/crelle-2017-0046.
* J. van Ekeren, C. H. Lam, S. Möller, and H. Shimakura, *Schellekens' list and the very strange
  formula*, Adv. Math. 380 (2021), 107567, doi:10.1016/j.aim.2021.107567.
* N. Chigira, C. H. Lam, and M. Miyamoto, *Orbifold construction and Lorentzian construction of
  Leech lattice vertex operator algebra*, J. Algebra 593 (2022), 26–71,
  doi:10.1016/j.jalgebra.2021.11.006.
* K. Betsumiya, C. H. Lam, and H. Shimakura, *Automorphism groups and uniqueness of holomorphic
  vertex operator algebras of central charge $24$*, Comm. Math. Phys. 399 (2023), no. 3,
  1773–1810, doi:10.1007/s00220-022-04585-6.
-/

public section

noncomputable section

namespace PaperLib.VertexOperatorAlgebra.HolomorphicC24

open TauCeti TauCeti.IntegralLattice
open PaperLib.LinearAlgebra.IntegralLattice
  (FrameShape IsLeechDeepHole fixedLattice fixedLattice_def vectorNeighbor)
open PaperLib.LinearAlgebra.IntegralLattice.Rank24Classification
open scoped DirectSum Matrix TensorProduct VertexOperator

/-! ### 1. Structural theorems under standard Lean axioms -/

/-- Under standard Lean axioms, a holomorphic $c = 24$ VOA whose weight-$1$ space admits the
empty affine decomposition `[]` has `wt 1 = ⊥`. -/
theorem wt_one_eq_bot_of_hasWeightOneDecomposition_nil {V : HolomorphicC24VOA}
    (h : HasWeightOneDecomposition V.va V.wt []) : V.wt 1 = ⊥ := by
  have hfr : Module.finrank ℂ (V.wt 1) = 0 := by
    simpa using h.finrank_wt_one
  have : Module.Finite ℂ (V.wt 1) :=
    V.isHolomorphic.isCFTTypeVOA.isGradingRestricted.finiteDim 1
  exact Submodule.finrank_eq_zero.mp hfr

/-- Under standard Lean axioms, a holomorphic $c = 24$ VOA admitting the empty affine decomposition
has abelian weight-$1$ Lie algebra. -/
theorem not_hasNonAbelianWeightOne_of_hasWeightOneDecomposition_nil {V : HolomorphicC24VOA}
    (h : HasWeightOneDecomposition V.va V.wt []) : ¬ V.HasNonAbelianWeightOne :=
  not_hasNonAbelianWeightOne_of_wt_one_eq_bot (wt_one_eq_bot_of_hasWeightOneDecomposition_nil h)

/-- Under standard Lean axioms, a holomorphic $c = 24$ VOA with non-abelian weight-$1$ Lie algebra
cannot be isomorphic to one with abelian weight-$1$ Lie algebra. -/
theorem not_isIso_of_hasNonAbelianWeightOne {V₁ V₂ : HolomorphicC24VOA}
    (h₁ : ¬ V₁.HasNonAbelianWeightOne) (h₂ : V₂.HasNonAbelianWeightOne) :
    ¬ V₁.IsIso V₂ := fun hiso ↦
  h₁ ((HolomorphicC24VOA.hasNonAbelianWeightOne_iff_of_isIso hiso).mpr h₂)

private lemma map_ncoeffIterZero {V₁ V₂ : HolomorphicC24VOA} (e : HolomorphicC24VOA.Iso V₁ V₂)
    (x y : V₁) (m : ℕ) :
    e.toEquiv (ncoeffIterZero V₁.va x m y) =
      ncoeffIterZero V₂.va (e.toEquiv x) m (e.toEquiv y) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [ncoeffIterZero_succ, e.toEquiv.map_ncoeff, ih]

/-- Under standard Lean axioms, `HasWeightOneDecomposition` is invariant under VOA isomorphism. -/
theorem HasWeightOneDecomposition.of_isIso {V₁ V₂ : HolomorphicC24VOA}
    {factors : List (DynkinType × ℕ)} (h : HasWeightOneDecomposition V₁.va V₁.wt factors)
    (hiso : V₁.IsIso V₂) : HasWeightOneDecomposition V₂.va V₂.wt factors := by
  obtain ⟨e⟩ := hiso
  obtain ⟨sub, hfac, hcomm, hint⟩ := hasWeightOneDecomposition_iff.mp h
  rw [hasWeightOneDecomposition_iff]
  refine ⟨fun i ↦ (sub i).map e.toEquiv.toLinearMap, fun i ↦ ?_, fun i j hij u hu v hv ↦ ?_, ?_⟩
  · rw [hasSimpleWeightOneFactor_iff]
    obtain ⟨hv, hk, hle, hcl, hdim, eg, fg, hg, hmem, hhh, hhe, hhf, hef, hserre, hnorm⟩ :=
      hasSimpleWeightOneFactor_iff.mp (hfac i)
    refine ⟨hv, hk, ?_, ?_, ?_, fun r ↦ e.toEquiv (eg r), fun r ↦ e.toEquiv (fg r),
      fun r ↦ e.toEquiv (hg r), fun r ↦ ?_, fun r s ↦ ?_, fun r s ↦ ?_, fun r s ↦ ?_,
      fun r s ↦ ?_, fun r s hrs ↦ ?_, fun r ↦ ?_⟩
    · rintro _ ⟨x, hx, rfl⟩
      exact e.map_wt_mem (hle hx)
    · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
      exact ⟨((V₁.va.field x)[[0]]) y, hcl x hx y hy, e.toEquiv.map_ncoeff x y 0⟩
    · rw [← hdim]
      exact (e.toEquiv.toLinearEquiv.submoduleMap (sub i)).finrank_eq.symm
    · exact ⟨⟨eg r, (hmem r).1, rfl⟩, ⟨fg r, (hmem r).2.1, rfl⟩, ⟨hg r, (hmem r).2.2, rfl⟩⟩
    · rw [← e.toEquiv.map_ncoeff, hhh r s, map_zero]
    · rw [← e.toEquiv.map_ncoeff, hhe r s, map_smul]
    · rw [← e.toEquiv.map_ncoeff, hhf r s, map_smul]
    · rw [← e.toEquiv.map_ncoeff, hef r s]
      split_ifs <;> simp
    · constructor
      · rw [← map_ncoeffIterZero, (hserre r s hrs).1, map_zero]
      · rw [← map_ncoeffIterZero, (hserre r s hrs).2, map_zero]
    · rw [← e.toEquiv.map_ncoeff, hnorm r, map_smul, e.toEquiv.map_vacuum]
  · rcases hu with ⟨x, hx, rfl⟩
    rcases hv with ⟨y, hy, rfl⟩
    change ((V₂.va.field (e.toEquiv x))[[0]]) (e.toEquiv y) = 0
    rw [← e.toEquiv.map_ncoeff, hcomm i j hij x hx y hy, map_zero]
  · let ewt : V₁.wt 1 ≃ₗ[ℂ] V₂.wt 1 :=
      { toFun := fun x ↦ ⟨e.toEquiv x.1, e.map_wt_mem x.2⟩
        invFun := fun y ↦ ⟨e.symm.toEquiv y.1, e.symm.map_wt_mem y.2⟩
        left_inv := fun x ↦ Subtype.ext (e.toEquiv.symm_apply_apply x.1)
        right_inv := fun y ↦ Subtype.ext (e.toEquiv.apply_symm_apply y.1)
        map_add' := fun x y ↦ Subtype.ext (map_add e.toEquiv.toLinearMap x.1 y.1)
        map_smul' := fun c x ↦ Subtype.ext (map_smul e.toEquiv.toLinearMap c x.1) }
    have hmap : ∀ i : Fin factors.length,
        ((sub i).map e.toEquiv.toLinearMap).submoduleOf (V₂.wt 1) =
          ((sub i).submoduleOf (V₁.wt 1)).map ewt.toLinearMap := by
      intro i
      ext ⟨y, hy⟩
      change y ∈ (sub i).map e.toEquiv.toLinearMap ↔
        ⟨y, hy⟩ ∈ ((sub i).submoduleOf (V₁.wt 1)).map ewt.toLinearMap
      simp only [Submodule.mem_map, LinearEquiv.coe_coe]
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact ⟨⟨x, (hasSimpleWeightOneFactor_iff.mp (hfac i)).2.2.1 hx⟩, hx, rfl⟩
      · rintro ⟨⟨x, _⟩, hx, hEq⟩
        exact ⟨x, hx, congrArg Subtype.val hEq⟩
    simp_rw [hmap]
    let f : (⨁ i : Fin factors.length, (sub i).submoduleOf (V₁.wt 1)) ≃ₗ[ℂ]
        (⨁ i : Fin factors.length, ((sub i).submoduleOf (V₁.wt 1)).map ewt.toLinearMap) :=
      DFinsupp.mapRange.linearEquiv fun i ↦
        (ewt.submoduleMap ((sub i).submoduleOf (V₁.wt 1)))
    have hcomp : ∀ x : ⨁ i : Fin factors.length, (sub i).submoduleOf (V₁.wt 1),
        DirectSum.coeAddMonoidHom (fun i ↦ ((sub i).submoduleOf (V₁.wt 1)).map ewt.toLinearMap)
          (f x) = ewt (DirectSum.coeAddMonoidHom (fun i ↦ (sub i).submoduleOf (V₁.wt 1)) x) := by
      intro x
      refine DirectSum.induction_on x (by simp) (fun i v ↦ ?_) (fun u w hu hw ↦ by
        rw [map_add, map_add, map_add, map_add, hu, hw])
      have hfof : f (DirectSum.of (fun i ↦ (sub i).submoduleOf (V₁.wt 1)) i v) =
          DirectSum.of (fun i ↦ ((sub i).submoduleOf (V₁.wt 1)).map ewt.toLinearMap) i
            (ewt.submoduleMap ((sub i).submoduleOf (V₁.wt 1)) v) := by
        refine DFinsupp.ext fun j ↦ ?_
        change (ewt.submoduleMap ((sub j).submoduleOf (V₁.wt 1)))
          (DirectSum.of (fun i ↦ (sub i).submoduleOf (V₁.wt 1)) i v j) =
          DirectSum.of (fun i ↦ ((sub i).submoduleOf (V₁.wt 1)).map ewt.toLinearMap) i
            (ewt.submoduleMap ((sub i).submoduleOf (V₁.wt 1)) v) j
        by_cases hji : i = j
        · subst hji; rw [DirectSum.of_eq_same, DirectSum.of_eq_same]
        · rw [DirectSum.of_eq_of_ne i j _ (Ne.symm hji),
            DirectSum.of_eq_of_ne i j _ (Ne.symm hji), map_zero]
      rw [hfof, DirectSum.coeAddMonoidHom_of, DirectSum.coeAddMonoidHom_of]
      rfl
    constructor
    · intro x y hxy
      have hEq : ewt (DirectSum.coeAddMonoidHom (fun i ↦ (sub i).submoduleOf (V₁.wt 1))
          (f.symm x)) =
          ewt (DirectSum.coeAddMonoidHom (fun i ↦ (sub i).submoduleOf (V₁.wt 1))
            (f.symm y)) := by
        rw [← hcomp (f.symm x), ← hcomp (f.symm y), f.apply_symm_apply, f.apply_symm_apply]
        exact hxy
      exact f.symm.injective (hint.1 (ewt.injective hEq))
    · intro y
      obtain ⟨x, hx⟩ := hint.2 (ewt.symm y)
      refine ⟨f x, ?_⟩
      rw [hcomp, hx, ewt.apply_symm_apply]

/-- The **derived subalgebra** $[V_{(1)}, V_{(1)}] \le V_{(1)}$ of the weight-one Lie algebra of a
strongly regular holomorphic $c = 24$ VOA `V`. -/
@[expose] def weightOneDerived (V : HolomorphicC24VOA) : Submodule ℂ (V.wt 1) :=
  Submodule.span ℂ { x : V.wt 1 | ∃ a b : V.wt 1,
    weightOneBracket V.isHolomorphic.isCFTTypeVOA.isGradingRestricted a b = x }

/-- Every weight-one bracket $a_{(0)} b$ lies in `weightOneDerived V`. -/
@[simp]
theorem weightOneBracket_mem_weightOneDerived (V : HolomorphicC24VOA) (a b : V.wt 1) :
    weightOneBracket V.isHolomorphic.isCFTTypeVOA.isGradingRestricted a b ∈ weightOneDerived V :=
  Submodule.subset_span ⟨a, b, rfl⟩

/-- Under standard Lean axioms, a holomorphic $c = 24$ VOA with abelian weight-one Lie algebra has
trivial derived subalgebra `weightOneDerived V = ⊥`. -/
theorem weightOneDerived_eq_bot_of_not_hasNonAbelianWeightOne {V : HolomorphicC24VOA}
    (h : ¬ V.HasNonAbelianWeightOne) : weightOneDerived V = ⊥ := by
  rw [weightOneDerived, Submodule.span_eq_bot]
  rintro x ⟨a, b, rfl⟩
  ext
  by_contra hne
  exact h ⟨a, b, hne⟩

private lemma vacuum_ne_zero_of_holomorphicC24 (V : HolomorphicC24VOA) : V.va.vacuum ≠ 0 := by
  intro h0
  obtain ⟨x, y, hxy⟩ := V.isHolomorphic.isCFTTypeVOA.nontrivial.exists_pair_ne
  have hzero : ∀ z : V, z = 0 := fun z ↦ by
    have hz := V.va.ncoeff_neg_one_field_apply_vacuum z
    rw [h0, map_zero] at hz
    exact hz.symm
  exact hxy ((hzero x).trans (hzero y).symm)

private lemma vacuum_mem_wt_zero (V : HolomorphicC24VOA) : V.va.vacuum ∈ V.wt 0 := by
  have hgr := V.isHolomorphic.isCFTTypeVOA.isGradingRestricted
  refine (hgr.mem_weight_iff 0 V.va.vacuum).mpr ?_
  rw [V.va.virasoroMode_apply, show (0 : ℤ) + 1 = 1 by omega,
    V.va.ncoeff_field_apply_vacuum_of_nonneg V.ω 1 (by omega), Int.cast_zero, zero_smul]

private lemma translation_eq_zero_of_mem_wt_zero (V : HolomorphicC24VOA) {x : V}
    (hx : x ∈ V.wt 0) : V.va.translation x = 0 := by
  have : FiniteDimensional ℂ (V.wt 0) :=
    V.isHolomorphic.isCFTTypeVOA.isGradingRestricted.finiteDim 0
  have hvac_mem : V.va.vacuum ∈ V.wt 0 := vacuum_mem_wt_zero V
  have hvac_ne : (⟨V.va.vacuum, hvac_mem⟩ : V.wt 0) ≠ 0 :=
    fun h ↦ vacuum_ne_zero_of_holomorphicC24 V (congrArg Subtype.val h)
  have hfin : Module.finrank ℂ (V.wt 0) = 1 := V.isHolomorphic.isCFTTypeVOA.finrank_wt_zero
  have hspan : Submodule.span ℂ ({⟨V.va.vacuum, hvac_mem⟩} : Set (V.wt 0)) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [finrank_span_singleton hvac_ne, hfin]
  have hmem : (⟨x, hx⟩ : V.wt 0) ∈ Submodule.span ℂ ({⟨V.va.vacuum, hvac_mem⟩} : Set (V.wt 0)) := by
    rw [hspan]; trivial
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmem
  have hx_eq : x = c • V.va.vacuum := (congrArg Subtype.val hc).symm
  rw [hx_eq, map_smul, V.va.translation_vacuum, smul_zero]

private lemma weightOneBracket_self (V : HolomorphicC24VOA) (a : V.wt 1) :
    weightOneBracket V.isHolomorphic.isCFTTypeVOA.isGradingRestricted a a = 0 := by
  have hgr := V.isHolomorphic.isCFTTypeVOA.isGradingRestricted
  ext
  change ((V.va.field a.1)[[0]]) a.1 = 0
  have hM : ∀ j : ℕ, 2 ≤ j → ((V.va.field a.1)[[0 + (j : ℤ)]]) a.1 = 0 := by
    intro j hj
    have hmem := hgr.ncoeff_mem (0 + (j : ℤ)) a.2 a.2
    have hneg : 1 + 1 - (0 + (j : ℤ)) - 1 < 0 := by omega
    rw [V.isHolomorphic.isCFTTypeVOA.wt_neg_eq_bot hneg, Submodule.mem_bot] at hmem
    exact hmem
  have hskew := V.va.ncoeff_apply_eq_sum_translation_pow a.1 a.1 0 hM
  rw [Finset.sum_range_succ, Finset.sum_range_one] at hskew
  have h1mem : ((V.va.field a.1)[[1]]) a.1 ∈ V.wt 0 := by
    have hm := hgr.ncoeff_mem 1 a.2 a.2
    rwa [show (1 : ℤ) + 1 - 1 - 1 = 0 by omega] at hm
  have hT1 : V.va.translation (((V.va.field a.1)[[1]]) a.1) = 0 :=
    translation_eq_zero_of_mem_wt_zero V h1mem
  simp only [Nat.cast_zero, zero_add, Int.negOnePow_one, Nat.factorial_zero, Nat.cast_one,
    inv_one, map_one, one_smul, pow_zero, one_apply_eq_self, Nat.factorial_one, pow_one,
    hT1, smul_zero, add_zero, Units.val_neg, Units.val_one, neg_one_zsmul] at hskew
  have h2 : (2 : ℂ) • ((V.va.field a.1)[[0]]) a.1 = 0 := by
    rw [two_smul]
    conv_lhs => rhs; rw [hskew]
    exact add_neg_cancel _
  exact (smul_eq_zero.mp h2).resolve_left two_ne_zero

/-- Private carrier wrapping `V.wt 1` so `LieRing` / `LieAlgebra` instances stay non-orphan. -/
@[ext]
private structure WeightOneLie (V : HolomorphicC24VOA) where
  val : V.wt 1

private instance (V : HolomorphicC24VOA) : AddCommGroup (WeightOneLie V) where
  add x y := ⟨x.val + y.val⟩
  zero := ⟨0⟩
  neg x := ⟨-x.val⟩
  sub x y := ⟨x.val - y.val⟩
  nsmul n x := ⟨n • x.val⟩
  zsmul n x := ⟨n • x.val⟩
  add_assoc x y z := WeightOneLie.ext (add_assoc x.val y.val z.val)
  zero_add x := WeightOneLie.ext (zero_add x.val)
  add_zero x := WeightOneLie.ext (add_zero x.val)
  nsmul_zero x := WeightOneLie.ext (zero_smul ℕ x.val)
  nsmul_succ n x := WeightOneLie.ext (succ_nsmul x.val n)
  zsmul_zero' x := WeightOneLie.ext (zero_smul ℤ x.val)
  zsmul_succ' n x := WeightOneLie.ext (by
    change ((n.succ : ℤ) • x.val) = (n : ℤ) • x.val + x.val
    rw [Nat.cast_succ, add_smul, one_smul])
  zsmul_neg' n x := WeightOneLie.ext (by
    change (Int.negSucc n • x.val) = -(((n.succ : ℕ) : ℤ) • x.val)
    rw [Int.negSucc_eq, neg_smul, Nat.cast_succ])
  sub_eq_add_neg x y := WeightOneLie.ext (sub_eq_add_neg x.val y.val)
  neg_add_cancel x := WeightOneLie.ext (neg_add_cancel x.val)
  add_comm x y := WeightOneLie.ext (add_comm x.val y.val)

private instance (V : HolomorphicC24VOA) : Module ℂ (WeightOneLie V) where
  smul c x := ⟨c • x.val⟩
  one_smul x := WeightOneLie.ext (one_smul ℂ x.val)
  mul_smul c d x := WeightOneLie.ext (mul_smul c d x.val)
  smul_zero c := WeightOneLie.ext (smul_zero c)
  smul_add c x y := WeightOneLie.ext (smul_add c x.val y.val)
  add_smul c d x := WeightOneLie.ext (add_smul c d x.val)
  zero_smul x := WeightOneLie.ext (zero_smul ℂ x.val)

private instance (V : HolomorphicC24VOA) : Module ℚ (WeightOneLie V) where
  smul q x := ⟨(q : ℂ) • x.val⟩
  one_smul x := WeightOneLie.ext (by change ((1 : ℚ) : ℂ) • x.val = x.val; simp)
  mul_smul q r x := WeightOneLie.ext (by
    change (((q * r : ℚ) : ℂ) • x.val) = (q : ℂ) • ((r : ℂ) • x.val)
    rw [Rat.cast_mul, mul_smul])
  smul_zero q := WeightOneLie.ext (by change (q : ℂ) • (0 : V.wt 1) = 0; simp)
  smul_add q x y := WeightOneLie.ext (by
    change (q : ℂ) • (x.val + y.val) = (q : ℂ) • x.val + (q : ℂ) • y.val
    rw [smul_add])
  add_smul q r x := WeightOneLie.ext (by
    change (((q + r : ℚ) : ℂ) • x.val) = (q : ℂ) • x.val + (r : ℂ) • x.val
    rw [Rat.cast_add, add_smul])
  zero_smul x := WeightOneLie.ext (by change ((0 : ℚ) : ℂ) • x.val = 0; simp)

private instance (V : HolomorphicC24VOA) : IsScalarTower ℚ ℂ (WeightOneLie V) where
  smul_assoc q c x := WeightOneLie.ext (by
    change ((q • c : ℂ) • x.val) = (q : ℂ) • (c • x.val)
    rw [Rat.smul_def, mul_smul])

private instance (V : HolomorphicC24VOA) : LieRing (WeightOneLie V) where
  bracket x y := ⟨weightOneBracket V.isHolomorphic.isCFTTypeVOA.isGradingRestricted x.val y.val⟩
  add_lie x y z := WeightOneLie.ext (Subtype.ext (by
    change ((V.va.field (x.val.1 + y.val.1))[[0]]) z.val.1 =
      ((V.va.field x.val.1)[[0]]) z.val.1 + ((V.va.field y.val.1)[[0]]) z.val.1
    rw [map_add, map_add, Pi.add_apply, LinearMap.add_apply]))
  lie_add x y z := WeightOneLie.ext (Subtype.ext (by
    change ((V.va.field x.val.1)[[0]]) (y.val.1 + z.val.1) =
      ((V.va.field x.val.1)[[0]]) y.val.1 + ((V.va.field x.val.1)[[0]]) z.val.1
    rw [map_add]))
  lie_self x := WeightOneLie.ext (weightOneBracket_self V x.val)
  leibniz_lie x y z := WeightOneLie.ext (Subtype.ext (by
    change ((V.va.field x.val.1)[[0]]) (((V.va.field y.val.1)[[0]]) z.val.1) =
      ((V.va.field (((V.va.field x.val.1)[[0]]) y.val.1))[[0]]) z.val.1 +
        ((V.va.field y.val.1)[[0]]) (((V.va.field x.val.1)[[0]]) z.val.1)
    exact V.va.ncoeff_zero_ncoeff_apply x.val.1 y.val.1 z.val.1 0))

private instance (V : HolomorphicC24VOA) : LieAlgebra ℂ (WeightOneLie V) where
  lie_smul c x y := WeightOneLie.ext (Subtype.ext (by
    change ((V.va.field x.val.1)[[0]]) (c • y.val.1) = c • ((V.va.field x.val.1)[[0]]) y.val.1
    rw [map_smul]))

private instance (V : HolomorphicC24VOA) : LieAlgebra ℚ (WeightOneLie V) where
  lie_smul q x y := WeightOneLie.ext (Subtype.ext (by
    change ((V.va.field x.val.1)[[0]]) ((q : ℂ) • y.val.1) =
      (q : ℂ) • ((V.va.field x.val.1)[[0]]) y.val.1
    rw [map_smul]))

private instance (V : HolomorphicC24VOA) (L : LieSubalgebra ℂ (WeightOneLie V)) :
    Module ℚ L where
  smul q x := ⟨(q : ℂ) • x.1, L.smul_mem (q : ℂ) x.2⟩
  one_smul x := Subtype.ext (by change ((1 : ℚ) : ℂ) • x.1 = x.1; simp)
  mul_smul q r x := Subtype.ext (by
    change (((q * r : ℚ) : ℂ) • x.1) = (q : ℂ) • ((r : ℂ) • x.1)
    rw [Rat.cast_mul, mul_smul])
  smul_zero q := Subtype.ext (by change (q : ℂ) • (0 : WeightOneLie V) = 0; simp)
  smul_add q x y := Subtype.ext (by
    change (q : ℂ) • (x.1 + y.1) = (q : ℂ) • x.1 + (q : ℂ) • y.1
    rw [smul_add])
  add_smul q r x := Subtype.ext (by
    change (((q + r : ℚ) : ℂ) • x.1) = (q : ℂ) • x.1 + (r : ℂ) • x.1
    rw [Rat.cast_add, add_smul])
  zero_smul x := Subtype.ext (by change ((0 : ℚ) : ℂ) • x.1 = 0; simp)

private instance (V : HolomorphicC24VOA) (L : LieSubalgebra ℂ (WeightOneLie V)) :
    IsScalarTower ℚ ℂ L where
  smul_assoc q c x := Subtype.ext (by
    change ((q • c : ℂ) • x.1) = (q : ℂ) • (c • x.1)
    rw [Rat.smul_def, mul_smul])

private instance (V : HolomorphicC24VOA) (L : LieSubalgebra ℂ (WeightOneLie V)) :
    LieAlgebra ℚ L where
  lie_smul q x y := Subtype.ext (lie_smul (q : ℂ) x.1 y.1)

section GeckSerreBridge

attribute [local instance 100] LieRing.ofAssociativeRing

private lemma ad_pow_weightOneLie_val {V : HolomorphicC24VOA}
    {L : LieSubalgebra ℂ (WeightOneLie V)} (x y : L) (m : ℕ) :
    ((LieAlgebra.ad ℚ L x ^ m) y).1.val.1 = ncoeffIterZero V.va x.1.val.1 m y.1.val.1 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [pow_succ', mul_apply_eq_comp, LieAlgebra.ad_apply, ncoeffIterZero_succ, ← ih]
    rfl

private lemma finrank_lieAlgebraBaseChange (t : DynkinType) (ht : t.Valid) :
    Module.finrank ℂ (t.lieAlgebraBaseChange ht ℂ) = lieDimNat t := by
  rw [← LinearEquiv.finrank_eq (t.lieAlgebraBaseChangeEquiv ht ℂ).toLinearEquiv]
  let b := Module.finBasis ℚ (t.lieAlgebra ht)
  rw [Module.finrank_eq_card_basis (b.baseChange ℂ), Fintype.card_fin, t.finrank_lieAlgebra ht]
  rfl

private lemma hasSimpleWeightOneFactor_geck_equiv {V : HolomorphicC24VOA}
    {sub : Submodule ℂ V} {t : DynkinType} {k : ℕ} (ht : t.Valid)
    (hfac : HasSimpleWeightOneFactor V.va V.wt sub t k) :
    (∃ ψ : t.lieAlgebraBaseChange ht ℂ ≃ₗ[ℂ] sub.submoduleOf (V.wt 1),
      ∀ a b : t.lieAlgebraBaseChange ht ℂ,
        (ψ ⁅a, b⁆ : V.wt 1) =
          weightOneBracket V.isHolomorphic.isCFTTypeVOA.isGradingRestricted (ψ a).1 (ψ b).1) ∧
    (∀ x : sub.submoduleOf (V.wt 1), x.1 ∈ weightOneDerived V) := by
  obtain ⟨_, hk, hle, hcl, hdim, eg, fg, hg, hmem, hhh, hhe, hhf, hef, hserre_rel, hnorm⟩ :=
    hasSimpleWeightOneFactor_iff.mp hfac
  let L : LieSubalgebra ℂ (WeightOneLie V) :=
    { carrier := { x : WeightOneLie V | x.val.1 ∈ sub }
      add_mem' := fun hx hy ↦ sub.add_mem hx hy
      zero_mem' := sub.zero_mem
      smul_mem' := fun c _ hx ↦ sub.smul_mem c hx
      lie_mem' := fun hx hy ↦ hcl _ hx _ hy }
  let e' : Fin t.rank → L := fun r ↦ ⟨⟨⟨eg r, hle (hmem r).1⟩⟩, (hmem r).1⟩
  let f' : Fin t.rank → L := fun r ↦ ⟨⟨⟨fg r, hle (hmem r).2.1⟩⟩, (hmem r).2.1⟩
  let h' : Fin t.rank → L := fun r ↦ ⟨⟨⟨hg r, hle (hmem r).2.2⟩⟩, (hmem r).2.2⟩
  have hSerre : TauCeti.IsSerreSystem ℚ t.cartanMatrixᵀ h' e' f' := by
    refine ⟨fun i j ↦ Subtype.ext (WeightOneLie.ext (Subtype.ext (hhh i j))),
      fun i ↦ Subtype.ext (WeightOneLie.ext (Subtype.ext (by
        change ((V.va.field (eg i))[[0]]) (fg i) = hg i
        simpa using hef i i))),
      fun i j hij ↦ Subtype.ext (WeightOneLie.ext (Subtype.ext (by
        change ((V.va.field (eg i))[[0]]) (fg j) = 0
        simpa [hij] using hef i j))),
      fun i j ↦ Subtype.ext (WeightOneLie.ext (Subtype.ext ?_)),
      fun i j ↦ Subtype.ext (WeightOneLie.ext (Subtype.ext ?_)),
      fun i j ↦ ?_, fun i j ↦ ?_⟩
    · change ((V.va.field (hg i))[[0]]) (eg j) = (t.cartanMatrix j i : ℤ) • eg j
      rw [hhe i j, Int.cast_smul_eq_zsmul ℂ]
    · change ((V.va.field (hg i))[[0]]) (fg j) = -((t.cartanMatrix j i : ℤ) • fg j)
      rw [hhf i j, neg_smul, Int.cast_smul_eq_zsmul ℂ]
    · by_cases hij : i = j
      · subst hij; rw [lie_self, map_zero]
      · apply Subtype.ext
        apply WeightOneLie.ext
        apply Subtype.ext
        rw [ad_pow_weightOneLie_val]
        have hnp : t.cartanMatrix j i ≤ 0 :=
          DynkinType.cartanMatrix_apply_le_zero_of_ne t (Ne.symm hij)
        have hexp : (-t.cartanMatrixᵀ i j).toNat + 1 = (1 - t.cartanMatrix j i).natAbs := by
          change (-t.cartanMatrix j i).toNat + 1 = (1 - t.cartanMatrix j i).natAbs
          omega
        change ncoeffIterZero V.va (eg i) ((-t.cartanMatrixᵀ i j).toNat)
            (((V.va.field (eg i))[[0]]) (eg j)) = 0
        have hshift : ∀ m : ℕ, ncoeffIterZero V.va (eg i) m (((V.va.field (eg i))[[0]]) (eg j)) =
            ncoeffIterZero V.va (eg i) (m + 1) (eg j) := by
          intro m
          induction m with
          | zero => rfl
          | succ m ih => simp only [ncoeffIterZero_succ, ih]
        rw [hshift, hexp]
        exact (hserre_rel i j hij).1
    · by_cases hij : i = j
      · subst hij; rw [lie_self, map_zero]
      · apply Subtype.ext
        apply WeightOneLie.ext
        apply Subtype.ext
        rw [ad_pow_weightOneLie_val]
        have hnp : t.cartanMatrix j i ≤ 0 :=
          DynkinType.cartanMatrix_apply_le_zero_of_ne t (Ne.symm hij)
        have hexp : (-t.cartanMatrixᵀ i j).toNat + 1 = (1 - t.cartanMatrix j i).natAbs := by
          change (-t.cartanMatrix j i).toNat + 1 = (1 - t.cartanMatrix j i).natAbs
          omega
        change ncoeffIterZero V.va (fg i) ((-t.cartanMatrixᵀ i j).toNat)
            (((V.va.field (fg i))[[0]]) (fg j)) = 0
        have hshift : ∀ m : ℕ, ncoeffIterZero V.va (fg i) m (((V.va.field (fg i))[[0]]) (fg j)) =
            ncoeffIterZero V.va (fg i) (m + 1) (fg j) := by
          intro m
          induction m with
          | zero => rfl
          | succ m ih => simp only [ncoeffIterZero_succ, ih]
        rw [hshift, hexp]
        exact (hserre_rel i j hij).2
  let φ₀ : t.lieAlgebra ht →ₗ⁅ℚ⁆ L :=
    (TauCeti.serreLift hSerre).comp (t.serreLiftEquiv ht).symm.toLieHom
  let φ₁ : (ℂ ⊗[ℚ] t.lieAlgebra ht) →ₗ⁅ℂ⁆ L := LieHom.liftBaseChange ℂ φ₀
  let φ : t.lieAlgebraBaseChange ht ℂ →ₗ⁅ℂ⁆ L :=
    φ₁.comp (t.lieAlgebraBaseChangeEquiv ht ℂ).symm.toLieHom
  let r0 : Fin t.rank := ⟨0, DynkinType.rank_pos ht⟩
  have hr0_ne : h' r0 ≠ 0 := by
    intro hzero
    have hhg : hg r0 = 0 := congrArg (fun z : L ↦ z.1.val.1) hzero
    have h1 := hnorm r0
    rw [hhg, map_zero] at h1
    change (0 : V) = _ at h1
    have hpos_rat : (0 : ℚ) < (2 : ℚ) * (k : ℚ) * t.lacingNumber / t.rootLength r0 := by
      have hk_pos : (0 : ℚ) < (k : ℚ) := Nat.cast_pos.mpr hk
      have hlac_pos : (0 : ℚ) < (t.lacingNumber : ℤ) := by
        rw [← intCast_lacingNat, Int.cast_natCast]
        exact Nat.cast_pos.mpr (lacingNat_pos t)
      have hlen_pos : (0 : ℚ) < t.rootLength r0 := by
        exact_mod_cast DynkinType.rootLength_pos t r0
      positivity
    have hscalar_ne : (((2 : ℚ) * (k : ℚ) * t.lacingNumber / t.rootLength r0 : ℚ) : ℂ) ≠ 0 :=
      Rat.cast_ne_zero.mpr hpos_rat.ne'
    rcases smul_eq_zero.mp h1.symm with hs | hv0
    · exact hscalar_ne hs
    · exact vacuum_ne_zero_of_holomorphicC24 V hv0
  let x0 : t.lieAlgebraBaseChange ht ℂ :=
    t.lieAlgebraBaseChangeEquiv ht ℂ
      (1 ⊗ₜ[ℚ] (t.serreLiftEquiv ht (TauCeti.serreH ℚ t.cartanMatrixᵀ r0)))
  have hφx0 : φ x0 = h' r0 := by
    simp only [φ, φ₁, φ₀, x0, LieHom.comp_apply, LieEquiv.coe_toLieHom,
      LieEquiv.symm_apply_apply, LieHom.liftBaseChange_tmul, one_smul,
      TauCeti.serreLift_serreH]
  have hsimple : LieAlgebra.IsSimple ℂ (t.lieAlgebraBaseChange ht ℂ) := by
    rw [DynkinType.lieAlgebraBaseChange_def]
    infer_instance
  have hker : φ.ker = ⊥ := by
    rcases LieAlgebra.IsSimple.eq_bot_or_eq_top φ.ker with hbot | htop
    · exact hbot
    · exfalso
      have hx0_mem : x0 ∈ φ.ker := by rw [htop]; trivial
      rw [LieHom.mem_ker, hφx0] at hx0_mem
      exact hr0_ne hx0_mem
  have hinj : Function.Injective φ := by
    intro x y hxy
    have hmem : x - y ∈ φ.ker := by rw [LieHom.mem_ker, map_sub, hxy, sub_self]
    rw [hker, LieSubmodule.mem_bot] at hmem
    exact sub_eq_zero.mp hmem
  have hfinL : Module.finrank ℂ L = lieDimNat t := by
    let eL : L ≃ₗ[ℂ] sub :=
      { toFun := fun x ↦ ⟨x.1.val.1, x.2⟩
        invFun := fun y ↦ ⟨⟨⟨y.1, hle y.2⟩⟩, y.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    rw [LinearEquiv.finrank_eq eL, hdim]
  have hfinG : Module.finrank ℂ (t.lieAlgebraBaseChange ht ℂ) = Module.finrank ℂ L := by
    rw [finrank_lieAlgebraBaseChange t ht, hfinL]
  have : FiniteDimensional ℂ (t.lieAlgebraBaseChange ht ℂ) :=
    Module.finite_of_finrank_pos (by
      rw [finrank_lieAlgebraBaseChange t ht]
      exact Nat.lt_of_lt_of_le (by decide) (three_le_lieDimNat ht))
  have : FiniteDimensional ℂ L :=
    Module.finite_of_finrank_pos (by
      rw [hfinL]
      exact Nat.lt_of_lt_of_le (by decide) (three_le_lieDimNat ht))
  have hbij : Function.Bijective φ :=
    ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfinG).mp hinj⟩
  let Φ : t.lieAlgebraBaseChange ht ℂ ≃ₗ⁅ℂ⁆ L := LieEquiv.ofBijective φ hbij
  let eLsub : L ≃ₗ[ℂ] sub.submoduleOf (V.wt 1) :=
    { toFun := fun x ↦ ⟨x.1.val, x.2⟩
      invFun := fun y ↦ ⟨⟨y.1⟩, y.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  refine ⟨⟨Φ.toLinearEquiv.trans eLsub, fun a b ↦ ?_⟩, fun x ↦ ?_⟩
  · change (Φ ⁅a, b⁆).1.val =
      weightOneBracket V.isHolomorphic.isCFTTypeVOA.isGradingRestricted (Φ a).1.val (Φ b).1.val
    rw [Φ.map_lie]
    rfl
  · let I : LieIdeal ℂ (t.lieAlgebraBaseChange ht ℂ) :=
      { carrier := { g | (Φ g).1.val ∈ weightOneDerived V }
        add_mem' := fun {a b} ha hb ↦ by
          change (Φ (a + b)).1.val ∈ weightOneDerived V
          rw [map_add]
          exact (weightOneDerived V).add_mem ha hb
        zero_mem' := by
          change (Φ 0).1.val ∈ weightOneDerived V
          rw [map_zero]
          exact (weightOneDerived V).zero_mem
        smul_mem' := fun c {a} ha ↦ by
          change (Φ (c • a)).1.val ∈ weightOneDerived V
          rw [map_smul]
          exact (weightOneDerived V).smul_mem c ha
        lie_mem := fun {a b} _ ↦ by
          change (Φ ⁅a, b⁆).1.val ∈ weightOneDerived V
          rw [Φ.map_lie]
          exact weightOneBracket_mem_weightOneDerived V (Φ a).1.val (Φ b).1.val }
    have hItop : I = ⊤ := by
      rcases LieAlgebra.IsSimple.eq_bot_or_eq_top I with hbot | htop
      · exfalso
        have hab : IsLieAbelian (t.lieAlgebraBaseChange ht ℂ) := by
          refine ⟨fun a b ↦ ?_⟩
          have hmem : ⁅a, b⁆ ∈ I := by
            change (Φ ⁅a, b⁆).1.val ∈ weightOneDerived V
            rw [Φ.map_lie]
            exact weightOneBracket_mem_weightOneDerived V (Φ a).1.val (Φ b).1.val
          rw [hbot, LieSubmodule.mem_bot] at hmem
          exact hmem
        exact LieAlgebra.IsSimple.non_abelian (R := ℂ) (L := t.lieAlgebraBaseChange ht ℂ) hab
      · exact htop
    have hmem : Φ.symm (eLsub.symm x) ∈ I := by rw [hItop]; trivial
    change (Φ (Φ.symm (eLsub.symm x))).1.val ∈ weightOneDerived V at hmem
    rwa [Φ.apply_symm_apply] at hmem

private lemma hasSimpleWeightOneFactor_pair_equiv {V₁ V₂ : HolomorphicC24VOA}
    {sub₁ : Submodule ℂ V₁} {sub₂ : Submodule ℂ V₂} {t : DynkinType} {k₁ k₂ : ℕ}
    (h₁ : HasSimpleWeightOneFactor V₁.va V₁.wt sub₁ t k₁)
    (h₂ : HasSimpleWeightOneFactor V₂.va V₂.wt sub₂ t k₂) :
    ∃ ψ : sub₁.submoduleOf (V₁.wt 1) ≃ₗ[ℂ] sub₂.submoduleOf (V₂.wt 1),
      ∀ x y : sub₁.submoduleOf (V₁.wt 1),
        ((ψ ⟨weightOneBracket V₁.isHolomorphic.isCFTTypeVOA.isGradingRestricted x.1 y.1,
          (hasSimpleWeightOneFactor_iff.mp h₁).2.2.2.1 x.1.1 x.2 y.1.1 y.2⟩ :
          sub₂.submoduleOf (V₂.wt 1)) : V₂.wt 1) =
          weightOneBracket V₂.isHolomorphic.isCFTTypeVOA.isGradingRestricted
            (ψ x).1 (ψ y).1 := by
  have ht : t.Valid := (hasSimpleWeightOneFactor_iff.mp h₁).1
  obtain ⟨⟨ψ₁, hψ₁⟩, -⟩ := hasSimpleWeightOneFactor_geck_equiv ht h₁
  obtain ⟨⟨ψ₂, hψ₂⟩, -⟩ := hasSimpleWeightOneFactor_geck_equiv ht h₂
  refine ⟨ψ₁.symm.trans ψ₂, fun x y ↦ ?_⟩
  have hbr : ψ₁ ⁅ψ₁.symm x, ψ₁.symm y⁆ =
      ⟨weightOneBracket V₁.isHolomorphic.isCFTTypeVOA.isGradingRestricted x.1 y.1,
        (hasSimpleWeightOneFactor_iff.mp h₁).2.2.2.1 x.1.1 x.2 y.1.1 y.2⟩ := by
    apply Subtype.ext
    rw [hψ₁, ψ₁.apply_symm_apply, ψ₁.apply_symm_apply]
  simp only [LinearEquiv.trans_apply]
  rw [← hbr, ψ₁.symm_apply_apply, hψ₂]

end GeckSerreBridge

/-- Under standard Lean axioms, any holomorphic $c = 24$ VOA admitting a simple affine weight-one
decomposition has perfect weight-one Lie algebra: `weightOneDerived V = ⊤`. -/
theorem weightOneDerived_eq_top_of_hasWeightOneDecomposition {V : HolomorphicC24VOA}
    {factors : List (DynkinType × ℕ)} (h : HasWeightOneDecomposition V.va V.wt factors) :
    weightOneDerived V = ⊤ := by
  obtain ⟨sub, hfac, -, hint⟩ := hasWeightOneDecomposition_iff.mp h
  rw [eq_top_iff]
  intro x _
  have hsup : ⨆ i : Fin factors.length, (sub i).submoduleOf (V.wt 1) = ⊤ :=
    hint.submodule_iSup_eq_top
  have hx : x ∈ ⨆ i : Fin factors.length, (sub i).submoduleOf (V.wt 1) := by
    rw [hsup]; trivial
  have hle : (⨆ i : Fin factors.length, (sub i).submoduleOf (V.wt 1)) ≤ weightOneDerived V :=
    iSup_le fun i y hy ↦
      (hasSimpleWeightOneFactor_geck_equiv
        (hasSimpleWeightOneFactor_iff.mp (hfac i)).1 (hfac i)).2 ⟨y, hy⟩
  exact hle hx

private lemma exists_fin_equiv_of_perm {α : Type*} {l₁ l₂ : List α} (hp : l₁.Perm l₂) :
    ∃ σ : Fin l₁.length ≃ Fin l₂.length, ∀ i : Fin l₁.length, l₂[σ i] = l₁[i] := by
  induction hp with
  | nil => exact ⟨Equiv.refl _, fun i ↦ Fin.elim0 i⟩
  | @cons a l₁' l₂' _ ih =>
    obtain ⟨σ, hσ⟩ := ih
    let f : Fin (l₁'.length + 1) → Fin (l₂'.length + 1) :=
      Fin.cases ⟨0, Nat.succ_pos _⟩ fun j ↦ (σ j).succ
    refine ⟨Equiv.ofBijective f ⟨?_, ?_⟩, fun i ↦ ?_⟩
    · intro i₁ i₂ hEq
      revert i₂ hEq
      refine Fin.cases ?_ (fun j₁ ↦ ?_) i₁
      · intro i₂
        refine Fin.cases (fun _ ↦ rfl) (fun j₂ h ↦ ?_) i₂
        exact absurd h (Fin.succ_ne_zero _).symm
      · intro i₂
        refine Fin.cases (fun h ↦ ?_) (fun j₂ h ↦ ?_) i₂
        · exact absurd h (Fin.succ_ne_zero _)
        · exact congrArg Fin.succ (σ.injective (Fin.succ_inj.mp h))
    · intro k
      refine Fin.cases ⟨⟨0, Nat.succ_pos _⟩, rfl⟩ (fun j ↦ ⟨(σ.symm j).succ, ?_⟩) k
      simp [f]
    · refine Fin.cases rfl (fun j ↦ ?_) i
      simpa [f] using hσ j
  | swap a b l =>
    let τ : Fin (l.length + 2) ≃ Fin (l.length + 2) :=
      Equiv.swap ⟨0, by omega⟩ ⟨1, by omega⟩
    refine ⟨τ, fun i ↦ ?_⟩
    rcases i with ⟨k, hk⟩
    match k with
    | 0 => simp [τ, Equiv.swap_apply_left]
    | 1 => simp [τ, Equiv.swap_apply_right]
    | k + 2 =>
      have hne0 : (⟨k + 2, hk⟩ : Fin (l.length + 2)) ≠ ⟨0, by omega⟩ := by
        intro h; simp [Fin.ext_iff] at h
      have hne1 : (⟨k + 2, hk⟩ : Fin (l.length + 2)) ≠ ⟨1, by omega⟩ := by
        intro h; simp [Fin.ext_iff] at h
      have hτ : τ ⟨k + 2, hk⟩ = ⟨k + 2, hk⟩ := Equiv.swap_apply_of_ne_of_ne hne0 hne1
      exact (congrArg (fun idx : Fin (l.length + 2) ↦ (a :: b :: l)[idx]) hτ).trans rfl
  | trans _ _ ih₁ ih₂ =>
    obtain ⟨σ₁, hσ₁⟩ := ih₁
    obtain ⟨σ₂, hσ₂⟩ := ih₂
    exact ⟨σ₁.trans σ₂, fun i ↦ (hσ₂ (σ₁ i)).trans (hσ₁ i)⟩

/-- Under standard Lean axioms, two holomorphic $c = 24$ VOAs admitting permuted simple affine
decompositions have isomorphic derived weight-one Lie algebras. -/
theorem exists_weightOneDerived_lieEquiv_of_perm {V₁ V₂ : HolomorphicC24VOA}
    {f₁ f₂ : List (DynkinType × ℕ)} (hd₁ : HasWeightOneDecomposition V₁.va V₁.wt f₁)
    (hd₂ : HasWeightOneDecomposition V₂.va V₂.wt f₂) (hp : f₁.Perm f₂) :
    ∃ e : weightOneDerived V₁ ≃ₗ[ℂ] weightOneDerived V₂,
      ∀ a b : weightOneDerived V₁,
        (e ⟨weightOneBracket V₁.isHolomorphic.isCFTTypeVOA.isGradingRestricted a.1 b.1,
          weightOneBracket_mem_weightOneDerived V₁ a.1 b.1⟩ : V₂.wt 1) =
          weightOneBracket V₂.isHolomorphic.isCFTTypeVOA.isGradingRestricted (e a).1 (e b).1 := by
  obtain ⟨sub₁, hfac₁, hcomm₁, hint₁⟩ := hasWeightOneDecomposition_iff.mp hd₁
  obtain ⟨sub₂, hfac₂, hcomm₂, hint₂⟩ := hasWeightOneDecomposition_iff.mp hd₂
  obtain ⟨σ, hσ⟩ := exists_fin_equiv_of_perm hp
  have hpair : ∀ i : Fin f₁.length,
      ∃ ψ : (sub₁ i).submoduleOf (V₁.wt 1) ≃ₗ[ℂ] (sub₂ (σ i)).submoduleOf (V₂.wt 1),
        ∀ x y : (sub₁ i).submoduleOf (V₁.wt 1),
          ((ψ ⟨weightOneBracket V₁.isHolomorphic.isCFTTypeVOA.isGradingRestricted x.1 y.1,
            (hasSimpleWeightOneFactor_iff.mp (hfac₁ i)).2.2.2.1 x.1.1 x.2 y.1.1 y.2⟩ :
            (sub₂ (σ i)).submoduleOf (V₂.wt 1)) : V₂.wt 1) =
            weightOneBracket V₂.isHolomorphic.isCFTTypeVOA.isGradingRestricted
              (ψ x).1 (ψ y).1 := by
    intro i
    have ht_eq : f₂[σ i].1 = f₁[i].1 := congrArg Prod.fst (hσ i)
    have hfac₂' : HasSimpleWeightOneFactor V₂.va V₂.wt (sub₂ (σ i)) f₁[i].1 f₂[σ i].2 := by
      rw [← ht_eq]; exact hfac₂ (σ i)
    exact hasSimpleWeightOneFactor_pair_equiv (hfac₁ i) hfac₂'
  choose ψ hψ using hpair
  let ds₁ : (⨁ i : Fin f₁.length, (sub₁ i).submoduleOf (V₁.wt 1)) ≃ₗ[ℂ] V₁.wt 1 :=
    LinearEquiv.ofBijective (DirectSum.coeLinearMap fun i ↦ (sub₁ i).submoduleOf (V₁.wt 1)) hint₁
  let ds₂ : (⨁ j : Fin f₂.length, (sub₂ j).submoduleOf (V₂.wt 1)) ≃ₗ[ℂ] V₂.wt 1 :=
    LinearEquiv.ofBijective (DirectSum.coeLinearMap fun j ↦ (sub₂ j).submoduleOf (V₂.wt 1)) hint₂
  let fwdDS : (⨁ i : Fin f₁.length, (sub₁ i).submoduleOf (V₁.wt 1)) →ₗ[ℂ]
      (⨁ j : Fin f₂.length, (sub₂ j).submoduleOf (V₂.wt 1)) :=
    DirectSum.toModule ℂ (Fin f₁.length) _ fun i ↦
      (DirectSum.lof ℂ (Fin f₂.length) (fun j ↦ (sub₂ j).submoduleOf (V₂.wt 1)) (σ i)).comp
        (ψ i).toLinearMap
  let bwdDS : (⨁ j : Fin f₂.length, (sub₂ j).submoduleOf (V₂.wt 1)) →ₗ[ℂ]
      (⨁ i : Fin f₁.length, (sub₁ i).submoduleOf (V₁.wt 1)) :=
    DirectSum.toModule ℂ (Fin f₂.length) _ fun j ↦
      (DirectSum.lof ℂ (Fin f₁.length) (fun i ↦ (sub₁ i).submoduleOf (V₁.wt 1)) (σ.symm j)).comp
        ((LinearEquiv.ofEq _ _ (congrArg (fun k ↦ (sub₂ k).submoduleOf (V₂.wt 1))
          (σ.apply_symm_apply j).symm)).trans (ψ (σ.symm j)).symm).toLinearMap
  have hfwd_lof : ∀ (i : Fin f₁.length) (v : (sub₁ i).submoduleOf (V₁.wt 1)),
      fwdDS (DirectSum.of (fun i ↦ (sub₁ i).submoduleOf (V₁.wt 1)) i v) =
        DirectSum.of (fun j ↦ (sub₂ j).submoduleOf (V₂.wt 1)) (σ i) (ψ i v) := by
    intro i v
    rw [← DirectSum.lof_eq_of ℂ, ← DirectSum.lof_eq_of ℂ]
    dsimp only [fwdDS]
    rw [DirectSum.toModule_lof]
    rfl
  have hbwd_lof : ∀ (j : Fin f₂.length) (v : (sub₂ j).submoduleOf (V₂.wt 1)),
      bwdDS (DirectSum.of (fun j ↦ (sub₂ j).submoduleOf (V₂.wt 1)) j v) =
        DirectSum.of (fun i ↦ (sub₁ i).submoduleOf (V₁.wt 1)) (σ.symm j)
          ((ψ (σ.symm j)).symm
            ((LinearEquiv.ofEq _ _ (congrArg (fun k ↦ (sub₂ k).submoduleOf (V₂.wt 1))
              (σ.apply_symm_apply j).symm)) v)) := by
    intro j v
    rw [← DirectSum.lof_eq_of ℂ, ← DirectSum.lof_eq_of ℂ]
    dsimp only [bwdDS]
    rw [DirectSum.toModule_lof]
    rfl
  have hleft : ∀ x, bwdDS (fwdDS x) = x := by
    intro x
    refine DirectSum.induction_on x (by simp) (fun i v ↦ ?_) (fun u w hu hw ↦ by
      rw [map_add, map_add, hu, hw])
    rw [hfwd_lof, hbwd_lof]
    have hcast : ∀ (k : Fin f₁.length) (_ : k = i)
        (h₂ : (sub₂ (σ i)).submoduleOf (V₂.wt 1) = (sub₂ (σ k)).submoduleOf (V₂.wt 1)),
        DirectSum.of (fun i ↦ (sub₁ i).submoduleOf (V₁.wt 1)) k
          ((ψ k).symm ((LinearEquiv.ofEq _ _ h₂) (ψ i v))) =
          DirectSum.of (fun i ↦ (sub₁ i).submoduleOf (V₁.wt 1)) i v := by
      rintro k rfl h₂
      simp
    exact hcast (σ.symm (σ i)) (σ.symm_apply_apply i) _
  have hright : ∀ y, fwdDS (bwdDS y) = y := by
    intro y
    refine DirectSum.induction_on y (by simp) (fun j v ↦ ?_) (fun u w hu hw ↦ by
      rw [map_add, map_add, hu, hw])
    rw [hbwd_lof, hfwd_lof, LinearEquiv.apply_symm_apply]
    have hcast : ∀ (k : Fin f₂.length) (_ : k = j)
        (h₂ : (sub₂ j).submoduleOf (V₂.wt 1) = (sub₂ k).submoduleOf (V₂.wt 1)),
        DirectSum.of (fun j ↦ (sub₂ j).submoduleOf (V₂.wt 1)) k
          ((LinearEquiv.ofEq _ _ h₂) v) =
          DirectSum.of (fun j ↦ (sub₂ j).submoduleOf (V₂.wt 1)) j v := by
      rintro k rfl h₂
      simp
    exact hcast (σ (σ.symm j)) (σ.apply_symm_apply j) _
  let eqDS : (⨁ i : Fin f₁.length, (sub₁ i).submoduleOf (V₁.wt 1)) ≃ₗ[ℂ]
      (⨁ j : Fin f₂.length, (sub₂ j).submoduleOf (V₂.wt 1)) :=
    { toLinearMap := fwdDS
      invFun := bwdDS
      left_inv := hleft
      right_inv := hright }
  let E : V₁.wt 1 ≃ₗ[ℂ] V₂.wt 1 := (ds₁.symm.trans eqDS).trans ds₂
  have hE_of : ∀ (i : Fin f₁.length) (v : (sub₁ i).submoduleOf (V₁.wt 1)),
      E v.1 = (ψ i v).1 := by
    intro i v
    have hv : ds₁ (DirectSum.of (fun i ↦ (sub₁ i).submoduleOf (V₁.wt 1)) i v) = v.1 :=
      DirectSum.coeLinearMap_of (fun i ↦ (sub₁ i).submoduleOf (V₁.wt 1)) i v
    rw [← hv]
    change ds₂ (fwdDS (ds₁.symm (ds₁
      (DirectSum.of (fun i ↦ (sub₁ i).submoduleOf (V₁.wt 1)) i v)))) = (ψ i v).1
    rw [ds₁.symm_apply_apply, hfwd_lof]
    exact DirectSum.coeLinearMap_of (fun j ↦ (sub₂ j).submoduleOf (V₂.wt 1)) (σ i) (ψ i v)
  have hE_br : ∀ a b : V₁.wt 1,
      E (weightOneBracket V₁.isHolomorphic.isCFTTypeVOA.isGradingRestricted a b) =
        weightOneBracket V₂.isHolomorphic.isCFTTypeVOA.isGradingRestricted (E a) (E b) := by
    intro a b
    obtain ⟨da, rfl⟩ := ds₁.surjective a
    obtain ⟨db, rfl⟩ := ds₁.surjective b
    refine DirectSum.induction_on da (by
      have h0₁ : weightOneBracket V₁.isHolomorphic.isCFTTypeVOA.isGradingRestricted
          (ds₁ 0) (ds₁ db) = 0 := by
        apply Subtype.ext
        simp only [map_zero, ZeroMemClass.coe_zero, coe_weightOneBracket, Pi.zero_apply,
          LinearMap.zero_apply]
      have h0₂ : weightOneBracket V₂.isHolomorphic.isCFTTypeVOA.isGradingRestricted
          (E (ds₁ 0)) (E (ds₁ db)) = 0 := by
        apply Subtype.ext
        simp only [map_zero, ZeroMemClass.coe_zero, coe_weightOneBracket, Pi.zero_apply,
          LinearMap.zero_apply]
      rw [h0₁, h0₂, map_zero]) (fun i u ↦ ?_) (fun x y hx hy ↦ ?_)
    · refine DirectSum.induction_on db (by
        have h0₁ : weightOneBracket V₁.isHolomorphic.isCFTTypeVOA.isGradingRestricted
            (ds₁ (DirectSum.of _ i u)) (ds₁ 0) = 0 := by
          apply Subtype.ext
          simp only [map_zero, ZeroMemClass.coe_zero, coe_weightOneBracket]
        have h0₂ : weightOneBracket V₂.isHolomorphic.isCFTTypeVOA.isGradingRestricted
            (E (ds₁ (DirectSum.of _ i u))) (E (ds₁ 0)) = 0 := by
          apply Subtype.ext
          simp only [map_zero, ZeroMemClass.coe_zero, coe_weightOneBracket]
        rw [h0₁, h0₂, map_zero]) (fun j v ↦ ?_) (fun x y hx hy ↦ ?_)
      · have hu : ds₁ (DirectSum.of (fun i ↦ (sub₁ i).submoduleOf (V₁.wt 1)) i u) = u.1 :=
          DirectSum.coeLinearMap_of (fun i ↦ (sub₁ i).submoduleOf (V₁.wt 1)) i u
        have hv : ds₁ (DirectSum.of (fun i ↦ (sub₁ i).submoduleOf (V₁.wt 1)) j v) = v.1 :=
          DirectSum.coeLinearMap_of (fun i ↦ (sub₁ i).submoduleOf (V₁.wt 1)) j v
        rw [hu, hv, hE_of i u, hE_of j v]
        by_cases hij : i = j
        · subst hij
          have hmem : weightOneBracket V₁.isHolomorphic.isCFTTypeVOA.isGradingRestricted u.1 v.1 ∈
              (sub₁ i).submoduleOf (V₁.wt 1) :=
            (hasSimpleWeightOneFactor_iff.mp (hfac₁ i)).2.2.2.1 u.1.1 u.2 v.1.1 v.2
          exact (hE_of i ⟨_, hmem⟩).trans (hψ i u v)
        · have h0₁ : weightOneBracket V₁.isHolomorphic.isCFTTypeVOA.isGradingRestricted u.1 v.1 =
              0 := Subtype.ext (hcomm₁ i j hij u.1.1 u.2 v.1.1 v.2)
          have h0₂ : weightOneBracket V₂.isHolomorphic.isCFTTypeVOA.isGradingRestricted
              (ψ i u).1 (ψ j v).1 = 0 :=
            Subtype.ext (hcomm₂ (σ i) (σ j) (fun h ↦ hij (σ.injective h))
              (ψ i u).1.1 (ψ i u).2 (ψ j v).1.1 (ψ j v).2)
          rw [h0₁, map_zero, h0₂]
      · rw [map_add]
        have hadd₁ : weightOneBracket V₁.isHolomorphic.isCFTTypeVOA.isGradingRestricted
            (ds₁ (DirectSum.of _ i u)) (ds₁ x + ds₁ y) =
            weightOneBracket V₁.isHolomorphic.isCFTTypeVOA.isGradingRestricted
              (ds₁ (DirectSum.of _ i u)) (ds₁ x) +
            weightOneBracket V₁.isHolomorphic.isCFTTypeVOA.isGradingRestricted
              (ds₁ (DirectSum.of _ i u)) (ds₁ y) := Subtype.ext (map_add _ _ _)
        have hadd₂ : weightOneBracket V₂.isHolomorphic.isCFTTypeVOA.isGradingRestricted
            (E (ds₁ (DirectSum.of _ i u))) (E (ds₁ x) + E (ds₁ y)) =
            weightOneBracket V₂.isHolomorphic.isCFTTypeVOA.isGradingRestricted
              (E (ds₁ (DirectSum.of _ i u))) (E (ds₁ x)) +
            weightOneBracket V₂.isHolomorphic.isCFTTypeVOA.isGradingRestricted
              (E (ds₁ (DirectSum.of _ i u))) (E (ds₁ y)) := Subtype.ext (map_add _ _ _)
        rw [hadd₁, map_add, map_add, hadd₂, hx, hy]
    · rw [map_add]
      have hadd₁ : weightOneBracket V₁.isHolomorphic.isCFTTypeVOA.isGradingRestricted
          (ds₁ x + ds₁ y) (ds₁ db) =
          weightOneBracket V₁.isHolomorphic.isCFTTypeVOA.isGradingRestricted (ds₁ x) (ds₁ db) +
          weightOneBracket V₁.isHolomorphic.isCFTTypeVOA.isGradingRestricted (ds₁ y) (ds₁ db) :=
        Subtype.ext (by
          change ((V₁.va.field ((ds₁ x).1 + (ds₁ y).1))[[0]]) (ds₁ db).1 =
            ((V₁.va.field (ds₁ x).1)[[0]]) (ds₁ db).1 + ((V₁.va.field (ds₁ y).1)[[0]]) (ds₁ db).1
          rw [map_add, map_add, Pi.add_apply, LinearMap.add_apply])
      have hadd₂ : weightOneBracket V₂.isHolomorphic.isCFTTypeVOA.isGradingRestricted
          (E (ds₁ x) + E (ds₁ y)) (E (ds₁ db)) =
          weightOneBracket V₂.isHolomorphic.isCFTTypeVOA.isGradingRestricted
            (E (ds₁ x)) (E (ds₁ db)) +
          weightOneBracket V₂.isHolomorphic.isCFTTypeVOA.isGradingRestricted
            (E (ds₁ y)) (E (ds₁ db)) :=
        Subtype.ext (by
          change ((V₂.va.field ((E (ds₁ x)).1 + (E (ds₁ y)).1))[[0]]) (E (ds₁ db)).1 =
            ((V₂.va.field (E (ds₁ x)).1)[[0]]) (E (ds₁ db)).1 +
              ((V₂.va.field (E (ds₁ y)).1)[[0]]) (E (ds₁ db)).1
          rw [map_add, map_add, Pi.add_apply, LinearMap.add_apply])
      rw [hadd₁, map_add, map_add, hadd₂, hx, hy]
  have htop₁ : weightOneDerived V₁ = ⊤ :=
    weightOneDerived_eq_top_of_hasWeightOneDecomposition hd₁
  have htop₂ : weightOneDerived V₂ = ⊤ :=
    weightOneDerived_eq_top_of_hasWeightOneDecomposition hd₂
  let eDer : weightOneDerived V₁ ≃ₗ[ℂ] weightOneDerived V₂ :=
    (LinearEquiv.ofEq _ ⊤ htop₁).trans
      ((Submodule.topEquiv.trans E).trans
        (Submodule.topEquiv.symm.trans (LinearEquiv.ofEq ⊤ _ htop₂.symm)))
  refine ⟨eDer, fun a b ↦ ?_⟩
  exact hE_br a.1 b.1

/-- Base-case witness under standard Lean axioms for `elms_weightOne_derived_uniqueness`: every
holomorphic $c = 24$ VOA admits the identity bracket-preserving equivalence on `weightOneDerived V`
and satisfies `V.IsIso V`. -/
theorem weightOneDerived_self_lieEquiv (V : HolomorphicC24VOA) :
    ∃ e : weightOneDerived V ≃ₗ[ℂ] weightOneDerived V,
      (∀ a b : weightOneDerived V,
        (e ⟨weightOneBracket V.isHolomorphic.isCFTTypeVOA.isGradingRestricted a.1 b.1,
          weightOneBracket_mem_weightOneDerived V a.1 b.1⟩ : V.wt 1) =
          weightOneBracket V.isHolomorphic.isCFTTypeVOA.isGradingRestricted (e a).1 (e b).1) ∧
      V.IsIso V :=
  ⟨LinearEquiv.refl ℂ _, fun _ _ ↦ rfl, HolomorphicC24VOA.isIso_refl V⟩

/-- Hypothesis-sharpness check under standard Lean axioms for `elms_weightOne_derived_uniqueness`:
the non-vanishing hypotheses `V₁.wt 1 ≠ ⊥` and `V₂.wt 1 ≠ ⊥` cannot be omitted, because whenever
`V₁.wt 1 = ⊥` (as for the Moonshine module $V^\natural$) and `V₂.IsLeechVOA` (as for $V_\Lambda$),
both VOAs have trivial derived subalgebra `⊥` (hence isomorphic derived Lie algebras) yet are not
isomorphic as VOAs. -/
theorem exists_weightOneDerived_lieEquiv_and_not_isIso_of_wt_one_eq_bot
    {V₁ V₂ : HolomorphicC24VOA} (h1 : V₁.wt 1 = ⊥) (h2 : V₂.IsLeechVOA) :
    (∃ e : weightOneDerived V₁ ≃ₗ[ℂ] weightOneDerived V₂,
      ∀ a b : weightOneDerived V₁,
        (e ⟨weightOneBracket V₁.isHolomorphic.isCFTTypeVOA.isGradingRestricted a.1 b.1,
          weightOneBracket_mem_weightOneDerived V₁ a.1 b.1⟩ : V₂.wt 1) =
          weightOneBracket V₂.isHolomorphic.isCFTTypeVOA.isGradingRestricted (e a).1 (e b).1) ∧
    ¬ V₁.IsIso V₂ := by
  have hd1 : weightOneDerived V₁ = ⊥ :=
    weightOneDerived_eq_bot_of_not_hasNonAbelianWeightOne
      (not_hasNonAbelianWeightOne_of_wt_one_eq_bot h1)
  have hd2 : weightOneDerived V₂ = ⊥ :=
    weightOneDerived_eq_bot_of_not_hasNonAbelianWeightOne h2.1
  have hsub1 : ∀ x : weightOneDerived V₁, x = 0 := fun x ↦
    Subtype.ext ((Submodule.mem_bot ℂ).mp (hd1 ▸ x.2))
  have hsub2 : ∀ y : weightOneDerived V₂, y = 0 := fun y ↦
    Subtype.ext ((Submodule.mem_bot ℂ).mp (hd2 ▸ y.2))
  refine ⟨⟨{
    toFun := fun _ ↦ 0
    invFun := fun _ ↦ 0
    left_inv := fun x ↦ (hsub1 x).symm
    right_inv := fun y ↦ (hsub2 y).symm
    map_add' := fun _ _ ↦ (add_zero 0).symm
    map_smul' := fun c _ ↦ (smul_zero c).symm }, fun _ _ ↦ by
      ext; simp [coe_weightOneBracket]⟩, fun ⟨e⟩ ↦ ?_⟩
  apply h2.2
  rw [Submodule.eq_bot_iff]
  intro v hv
  have hv1 : e.symm.toEquiv v ∈ V₁.wt 1 := e.symm.map_wt_mem hv
  rw [h1, Submodule.mem_bot] at hv1
  have h0 := congrArg e.toEquiv hv1
  simpa [HolomorphicC24VOA.Iso.symm_apply] using h0

/-! ### 2. Atomic published `megatheorem` pillars -/

/-- **Dong--Mason--Schellekens weight-one decomposition theorem**
(A. N. Schellekens 1993, *Comm. Math. Phys.* 153, 159–185;
C. Dong and G. Mason 2004, *Int. Math. Res. Not.* 2004, no. 56, 2989–3008, Theorem 3):
every strongly regular holomorphic $c = 24$ VOA `V` with non-abelian weight-one Lie algebra
admits a nonempty simple affine decomposition `factors` satisfying Schellekens' level equation,
total rank $\ge 4$, and uniqueness up to permutation of factors. -/
megatheorem dong_mason_schellekens_weightOne (V : HolomorphicC24VOA)
    (hV : V.HasNonAbelianWeightOne) :
    ∃ factors : List (DynkinType × ℕ),
      HasWeightOneDecomposition V.va V.wt factors ∧
      factors ≠ [] ∧
      IsSchellekensLevelList factors ∧
      4 ≤ totalRankNat (factors.map Prod.fst) ∧
      ∀ factors' : List (DynkinType × ℕ),
        HasWeightOneDecomposition V.va V.wt factors' → factors.Perm factors'

/-- **Derived weight-one uniqueness theorem for strongly regular holomorphic $c = 24$ VOAs**
(A. N. Schellekens 1993, *Comm. Math. Phys.* 153, 159–185, doi:10.1007/BF02099044;
C. Dong and G. Mason 2004, *Pacific J. Math.* 213, 253–266, Theorem 1,
doi:10.2140/pjm.2004.213.253;
C. Dong and G. Mason 2004, *Int. Math. Res. Not.* 2004, no. 56, 2989–3008, Theorem 3,
doi:10.1155/S1073792804140968;
C. H. Lam and H. Shimakura 2019, *Trans. Amer. Math. Soc.* 372, 7001–7024,
doi:10.1090/tran/7887;
C. H. Lam and H. Shimakura 2020, *Transform. Groups* 25, 1223–1268,
doi:10.1007/s00031-020-09570-8;
J. van Ekeren, S. Möller, and N. R. Scheithauer 2020, *J. Reine Angew. Math.* 759, 61–99,
doi:10.1515/crelle-2017-0046;
J. van Ekeren, C. H. Lam, S. Möller, and H. Shimakura 2021, *Adv. Math.* 380, 107567,
doi:10.1016/j.aim.2021.107567;
K. Betsumiya, C. H. Lam, and H. Shimakura 2023, *Comm. Math. Phys.* 399, 1773–1810,
doi:10.1007/s00220-022-04585-6):
any two strongly regular holomorphic $c = 24$ VOAs $V_1, V_2$ with nonzero weight-one subspaces
($V_{1,(1)} \ne 0$, $V_{2,(1)} \ne 0$) whose derived weight-one Lie algebras
$[V_{1,(1)}, V_{1,(1)}]$ and $[V_{2,(1)}, V_{2,(1)}]$ are isomorphic over $\mathbb{C}$ are
isomorphic as vertex operator algebras.

In particular, by Dong--Mason (2004, Theorem 1 & Theorem 3), $V_{(1)}$ is either $24$-dimensional
abelian (derived subalgebra $0$, uniquely $V_\Lambda$) or semisimple (derived subalgebra
$[V_{(1)}, V_{(1)}] = V_{(1)}$, uniquely determined by the Lie algebra $V_{(1)}$ by
Lam--Shimakura 2019, 2020; ELMS 2021; Betsumiya--Lam--Shimakura 2023). -/
megatheorem elms_weightOne_derived_uniqueness {V₁ V₂ : HolomorphicC24VOA}
    (h₁ : V₁.wt 1 ≠ ⊥) (h₂ : V₂.wt 1 ≠ ⊥)
    (e : weightOneDerived V₁ ≃ₗ[ℂ] weightOneDerived V₂)
    (hbr : ∀ a b : weightOneDerived V₁,
      (e ⟨weightOneBracket V₁.isHolomorphic.isCFTTypeVOA.isGradingRestricted a.1 b.1,
        weightOneBracket_mem_weightOneDerived V₁ a.1 b.1⟩ : V₂.wt 1) =
        weightOneBracket V₂.isHolomorphic.isCFTTypeVOA.isGradingRestricted (e a).1 (e b).1) :
    V₁.IsIso V₂

/-- Arithmetic, fixed-point rank, LCM, frame-shape, and lattice-scaling conditions for a
$W$-element Leech cyclic-orbifold realization `(τ, β, ℓ, ord)` of a non-abelian weight-one
Schellekens decomposition `factors` (van Ekeren--Lam--Möller--Shimakura 2021;
Chigira--Lam--Miyamoto 2022). -/
@[expose] def IsWElementLeechRealization (factors : List (DynkinType × ℕ))
    (τ : Isometry leechLattice leechLattice) (β : Fin 24 → ℚ) (ℓ ord : ℕ) : Prop :=
  let N₀ := wElementShiftDen (totalDimNat (factors.map Prod.fst))
  IsLeechTypeZeroAutOrder τ β ord ∧
  Module.finrank ℤ (fixedLattice leechLattice τ) = totalRankNat (factors.map Prod.fst) ∧
  listLcmNat (factors.map fun p ↦ lacingNat p.1 * dualCoxeterNat p.1 / N₀) = orderOf τ ∧
  ord = N₀ * orderOf τ ∧ (ℓ = orderOf τ ∨ ℓ = 2 * orderOf τ) ∧
  (∀ s : FrameShape, MatchesLeechIsometry s τ → s.twistedWeight < 1 ∧
    (∃ k : ℤ, s.twistedWeight + leechLattice.form β β / 2 = (k : ℚ)) ∧
    (s.twistedWeight = 1 - 1 / (ℓ : ℚ) →
      (∃ p ∈ factors, lacingNat p.1 * dualCoxeterNat p.1 = ord) →
      leechLattice.form β β = 2 / (ℓ : ℚ))) ∧
  (ℓ * N₀ : ℤ) • β ∈ leechLattice.carrier

/-- **Cyclic orbifolds of $V_\Lambda$ and $W$-element Leech realization**
(I. B. Frenkel, J. Lepowsky, and A. Meurman 1988, *Vertex Operator Algebras and the Monster*;
C. Dong 1993, *J. Algebra* 161, 245–265, doi:10.1006/jabr.1993.1217;
C. Dong and J. Lepowsky 1993, *Generalized Vertex Algebras and Relative Vertex Operators*;
B. Bakalov and V. G. Kac 2004, *Twisted modules over lattice vertex algebras*, pp. 3–26;
C. Dong and G. Mason 2004, *Pacific J. Math.* 213, 253–266, doi:10.2140/pjm.2004.213.253;
C. H. Lam and H. Shimakura 2019, *Trans. Amer. Math. Soc.* 372, 7001–7024, doi:10.1090/tran/7887;
J. van Ekeren, S. Möller, and N. R. Scheithauer 2020, *J. Reine Angew. Math.* 759, 61–99,
Theorem 5.15, doi:10.1515/crelle-2017-0046;
J. van Ekeren, C. H. Lam, S. Möller, and H. Shimakura 2021, *Adv. Math.* 380, 107567,
doi:10.1016/j.aim.2021.107567;
N. Chigira, C. H. Lam, and M. Miyamoto 2022, *J. Algebra* 593, 26–71,
doi:10.1016/j.jalgebra.2021.11.006):
there exists a family `leechOrbifoldVOA` of strongly regular holomorphic $c = 24$ VOAs satisfying
the six core Leech-orbifold clauses (isolated from the `leechOrbifoldVOA`-free intermediate
Niemeier pillar `clm_wElement_intermediate_niemeier` because an existential `Classical.choose`
family cannot be referenced across independent `megatheorem`s):
1. `(1, 0)` realizes $V_\Lambda$ (`IsLeechVOA`), on every type-$0$ triple `(τ, β, ord)` the
   orbifold `orb τ β` satisfies the structural cyclic-orbifold specification
   `IsLatticeCyclicOrbifold leechLattice (orb 1 0) τ β ord (orb τ β)` (uniquely pinning
   `orb τ β` up to VOA isomorphism as $V_\Lambda^{[\tilde{g}]}$ via the lifted automorphism
   $\tilde{g} = \hat{\tau}\exp(2\pi i \beta(0))$ on `orb 1 0`, the conformal fixed-point
   equivalence $(V_\Lambda^{[\tilde{g}]})^\zeta \simeq V_\Lambda^{\tilde{g}}$, and Lagrangian
   transversality of $\zeta$- and $\tilde{g}$-eigenspaces), and off the type-$0$ domain
   `orb τ β = orb 1 0`;
2. `(-1, 0)` realizes the Moonshine module $V^\natural$ (`wt 1 = ⊥`);
3. norm-$2$ deep holes `(1, β)` realize the Niemeier lattice VOAs $V_{N_r}$;
4. invariance under $O(\Lambda)$-conjugation, $(\Lambda^\tau)^*$-shifts, and coprime powers;
5. twisted weight-$1$ non-abelianness and Cartan rank when $\phi(\tau) = 1 - 1/\ell$ and
   $\langle \beta, \beta \rangle = 2/\ell$;
6. $W$-element Leech orbifold realization `IsWElementLeechRealization` for every non-abelian
   holomorphic $c = 24$ VOA (ELMS 2021; Chigira--Lam--Miyamoto 2022). -/
megatheorem ems_leech_cyclic_orbifold :
    ∃ orb : Isometry leechLattice leechLattice → (Fin 24 → ℚ) → HolomorphicC24VOA,
      ((orb 1 0).IsLeechVOA ∧
        ∀ (τ : Isometry leechLattice leechLattice) (β : Fin 24 → ℚ),
          (∀ ord : ℕ, IsLeechTypeZeroAutOrder τ β ord →
            IsLatticeCyclicOrbifold leechLattice (orb 1 0) τ β ord (orb τ β)) ∧
          ((¬ ∃ ord : ℕ, IsLeechTypeZeroAutOrder τ β ord) → orb τ β = orb 1 0)) ∧
      (orb (Isometry.neg leechLattice) 0).wt 1 = ⊥ ∧
      (∀ (β : Fin 24 → ℚ) (hw : leechLattice.form β β = 2) (r : RootfulNiemeierType),
        IsLeechDeepHole β →
        Nonempty (Isometry (vectorNeighbor leechLattice β ⟨2, by exact_mod_cast hw.symm⟩)
          r.lattice) → HolomorphicC24VOA.IsNiemeierVOA r (orb 1 β)) ∧
      (∀ (τ₁ τ₂ σ : Isometry leechLattice leechLattice) (β₁ β₂ : Fin 24 → ℚ) (ord k : ℕ)
        (vbar : (fixedLattice leechLattice τ₂).dualCarrier),
        IsLeechTypeZeroAutOrder τ₁ β₁ ord → Nat.Coprime k ord → τ₂ = σ * (τ₁ ^ k) * σ⁻¹ →
        β₂ = σ ((k : ℚ) • β₁) - leechLattice.restrictMap
          (LinearAlgebra.IntegralLattice.fixedSubmodule leechLattice τ₂) vbar.1 →
        IsLeechTypeZeroAutOrder τ₂ β₂ ord ∧ (orb τ₂ β₂).IsIso (orb τ₁ β₁)) ∧
      (∀ {τ : Isometry leechLattice leechLattice} {s : FrameShape} {β : Fin 24 → ℚ} {ℓ : ℕ},
        τ β = β → MatchesLeechIsometry s τ → 0 < ℓ → s.twistedWeight = 1 - 1 / (ℓ : ℚ) →
        leechLattice.form β β = 2 / (ℓ : ℚ) → (orb τ β).HasNonAbelianWeightOne ∧
        (∀ ord : ℕ, IsLeechTypeZeroAutOrder τ β ord →
          (∀ m : ℕ, 0 < m → m < ord → ¬ (∃ vbar : (fixedLattice leechLattice τ).dualCarrier,
            leechLattice.restrictMap (LinearAlgebra.IntegralLattice.fixedSubmodule leechLattice τ)
              vbar.1 = (m : ℚ) • β)) →
          ∃ factors : List (DynkinType × ℕ),
            HasWeightOneDecomposition (orb τ β).va (orb τ β).wt factors ∧
            totalRankNat (factors.map Prod.fst) = Module.finrank ℤ (fixedLattice leechLattice τ))) ∧
      (∀ {V : HolomorphicC24VOA}, V.HasNonAbelianWeightOne →
        ∀ {factors : List (DynkinType × ℕ)}, HasWeightOneDecomposition V.va V.wt factors →
          factors ≠ [] → IsSchellekensLevelList factors →
          ∃ (τ : Isometry leechLattice leechLattice) (β : Fin 24 → ℚ) (ℓ ord : ℕ),
            V.IsIso (orb τ β) ∧ IsWElementLeechRealization factors τ β ℓ ord)

/-! ### 3. The Leech lattice VOA $V_\Lambda$ (Borcherds 1986; FLM 1988; Dong--Mason 2004) -/

/-- **Existence and uniqueness of the Leech lattice VOA $V_\Lambda$**
(R. E. Borcherds 1986, *Proc. Natl. Acad. Sci. USA* 83, 3068–3071; I. B. Frenkel, J. Lepowsky,
and A. Meurman 1988, *Vertex Operator Algebras and the Monster*, Ch. 7; C. Dong and G. Mason 2004,
*Pacific J. Math.* 213, Theorem 1): there exists a strongly regular holomorphic $c = 24$ VOA
$V_\Lambda$ with $24$-dimensional abelian weight-one space, unique up to isomorphism among strongly
regular holomorphic $c = 24$ VOAs with nonzero abelian weight-one space (proved from
`ems_leech_cyclic_orbifold` and `elms_weightOne_derived_uniqueness`). -/
@[megatheorem_corollary]
theorem borcherds_flm_leechVOA :
    ∃ leechVOA : HolomorphicC24VOA,
      leechVOA.IsLeechVOA ∧
      Module.finrank ℂ (leechVOA.wt 1) = 24 ∧
      ∀ V : HolomorphicC24VOA, V.IsLeechVOA → V.IsIso leechVOA := by
  obtain ⟨orb, h1, -⟩ := ems_leech_cyclic_orbifold
  refine ⟨orb 1 0, h1.1, ?_, fun V hV ↦ ?_⟩
  · have hcyc : IsLatticeCyclicOrbifold leechLattice (orb 1 0) 1 0 1 (orb 1 0) :=
      (h1.2 1 0).1 1 ((isLeechTypeZeroAutOrder_one_zero_iff 1).mpr rfl)
    obtain ⟨_, lift, -⟩ := (isLatticeCyclicOrbifold_iff _ _ _ _ _ _).mp hcyc
    exact lift.toLatticeCartanEmbedding.finrank_wt_one_eq_of_not_hasNonAbelianWeightOne
      isPosDef_leechLattice h1.1.1
  · have hdV : weightOneDerived V = ⊥ :=
      weightOneDerived_eq_bot_of_not_hasNonAbelianWeightOne hV.1
    have hdL : weightOneDerived (orb 1 0) = ⊥ :=
      weightOneDerived_eq_bot_of_not_hasNonAbelianWeightOne h1.1.1
    have hsubV : ∀ x : weightOneDerived V, x = 0 := fun x ↦
      Subtype.ext ((Submodule.mem_bot ℂ).mp (hdV ▸ x.2))
    have hsubL : ∀ y : weightOneDerived (orb 1 0), y = 0 := fun y ↦
      Subtype.ext ((Submodule.mem_bot ℂ).mp (hdL ▸ y.2))
    let e : weightOneDerived V ≃ₗ[ℂ] weightOneDerived (orb 1 0) :=
      { toFun := fun _ ↦ 0
        invFun := fun _ ↦ 0
        left_inv := fun x ↦ (hsubV x).symm
        right_inv := fun y ↦ (hsubL y).symm
        map_add' := fun _ _ ↦ (add_zero 0).symm
        map_smul' := fun c _ ↦ (smul_zero c).symm }
    exact elms_weightOne_derived_uniqueness hV.2 h1.1.2 e fun _ _ ↦ by
      ext; simp [e, coe_weightOneBracket]

/-- The canonical **Leech lattice vertex operator algebra** $V_\Lambda$
(Borcherds 1986; Frenkel--Lepowsky--Meurman 1988). -/
@[megatheorem_corollary]
def leechVOA : HolomorphicC24VOA :=
  Classical.choose borcherds_flm_leechVOA

@[megatheorem_corollary]
private theorem leechVOA_spec :
    leechVOA.IsLeechVOA ∧
      Module.finrank ℂ (leechVOA.wt 1) = 24 ∧
      ∀ V : HolomorphicC24VOA, V.IsLeechVOA → V.IsIso leechVOA :=
  Classical.choose_spec borcherds_flm_leechVOA

/-- `leechVOA` satisfies `HolomorphicC24VOA.IsLeechVOA`. -/
@[megatheorem_corollary]
theorem isLeechVOA_leechVOA : leechVOA.IsLeechVOA :=
  leechVOA_spec.1

/-- The weight-$1$ Lie algebra of the Leech lattice VOA $V_\Lambda$ is abelian
(Frenkel--Lepowsky--Meurman 1988). -/
@[megatheorem_corollary]
theorem not_hasNonAbelianWeightOne_leechVOA : ¬ leechVOA.HasNonAbelianWeightOne :=
  leechVOA_spec.1.1

/-- The weight-$1$ space of the Leech lattice VOA $V_\Lambda$ has complex dimension $24$. -/
@[megatheorem_corollary]
theorem finrank_wt_one_leechVOA : Module.finrank ℂ (leechVOA.wt 1) = 24 :=
  leechVOA_spec.2.1

/-- Uniqueness of the Leech lattice VOA: every strongly regular holomorphic $c = 24$ VOA whose
weight-$1$ Lie algebra is nonzero and abelian is isomorphic to `leechVOA`
(Dong--Mason 2004, Theorem 1). -/
@[megatheorem_corollary]
theorem isIso_leechVOA_of_not_hasNonAbelianWeightOne {V : HolomorphicC24VOA}
    (hV : ¬ V.HasNonAbelianWeightOne) (hne : V.wt 1 ≠ ⊥) : V.IsIso leechVOA :=
  leechVOA_spec.2.2 V ⟨hV, hne⟩

/-! ### 4. The 23 rootful Niemeier lattice VOAs $V_{N_r}$ (Borcherds 1986; Dong--Mason 2004) -/

private lemma totalDimNat_rootfulNiemeierType (r : RootfulNiemeierType) :
    totalDimNat ((r.components.map fun c ↦ (c.1, 1)).map Prod.fst) =
      24 + ∑ i : Fin r.components.length, (r.componentType i).numRoots := by
  have hmap : (r.components.map fun c ↦ (c.1, 1)).map Prod.fst =
      r.components.map Subtype.val := by
    rw [List.map_map]; rfl
  rw [hmap]
  have hsum : ∀ l : List DynkinType.Component,
      totalDimNat (l.map Subtype.val) =
        (l.map DynkinType.Component.rank).sum + (l.map fun c ↦ c.1.numRoots).sum := by
    intro l
    induction l with
    | nil => simp
    | cons c cs ih =>
      have hdim : lieDimNat c.1 = c.1.rank + c.1.numRoots := rfl
      simp only [List.map_cons, totalDimNat_cons, hdim, List.sum_cons, ih]
      have hrk : c.rank = c.1.rank := rfl
      omega
  rw [hsum, r.sum_rank_components]
  congr 1
  have hfin : ∑ i : Fin r.components.length, (r.componentType i).numRoots =
      (List.ofFn fun i : Fin r.components.length ↦ (r.components[i]).1.numRoots).sum :=
    (List.sum_ofFn).symm
  rw [hfin]
  congr 1
  refine List.ext_getElem (by simp) fun i hi₁ hi₂ ↦ ?_
  simp

/-- **Existence and classification of the 23 rootful Niemeier lattice VOAs $V_{N_r}$**
(R. E. Borcherds 1986, *Proc. Natl. Acad. Sci. USA* 83, 3068–3071;
C. Dong and G. Mason 2004, *Pacific J. Math.* 213, 253–266):
for each `r : TauCeti.RootfulNiemeierType`, there exists a strongly regular holomorphic $c = 24$
VOA `niemeierVOA r` with non-abelian weight-one Lie algebra of dimension $24 + |\Phi(N_r)|$ and
level-$1$ affine decomposition matching the components of $r$, and distinct types yield
non-isomorphic VOAs.

Proved from `ems_leech_cyclic_orbifold`,
`exists_leechDeepHole_norm_two_isometry_rootfulNiemeierType`,
and `dong_mason_schellekens_weightOne`. -/
@[megatheorem_corollary]
theorem borcherds_dm_niemeierVOA :
    ∃ niemeierVOA : RootfulNiemeierType → HolomorphicC24VOA,
      (∀ r : RootfulNiemeierType, HolomorphicC24VOA.IsNiemeierVOA r (niemeierVOA r)) ∧
      (∀ r : RootfulNiemeierType,
        Module.finrank ℂ ((niemeierVOA r).wt 1) = 24 + ∑ i, (r.componentType i).numRoots) ∧
      (∀ r₁ r₂ : RootfulNiemeierType,
        (niemeierVOA r₁).IsIso (niemeierVOA r₂) → r₁ = r₂) := by
  obtain ⟨orb, -, -, hdeep, -⟩ := ems_leech_cyclic_orbifold
  let hole (r : RootfulNiemeierType) : Fin 24 → ℚ :=
    Classical.choose (exists_leechDeepHole_norm_two_isometry_rootfulNiemeierType r)
  have hN : ∀ r : RootfulNiemeierType, HolomorphicC24VOA.IsNiemeierVOA r (orb 1 (hole r)) := by
    intro r
    obtain ⟨hw, hdh, hiso⟩ :=
      Classical.choose_spec (exists_leechDeepHole_norm_two_isometry_rootfulNiemeierType r)
    exact hdeep (hole r) hw r hdh hiso
  refine ⟨fun r ↦ orb 1 (hole r), hN, fun r ↦ ?_, fun r₁ r₂ hiso ↦ ?_⟩
  · rw [(hN r).2.finrank_wt_one, totalDimNat_rootfulNiemeierType]
  · have hd1' : HasWeightOneDecomposition (orb 1 (hole r₂)).va (orb 1 (hole r₂)).wt
        (r₁.components.map fun c ↦ (c.1, 1)) := (hN r₁).2.of_isIso hiso
    obtain ⟨factors, -, -, -, -, hperm⟩ := dong_mason_schellekens_weightOne _ (hN r₂).1
    have hp12 : (r₁.components.map fun c ↦ (c.1, 1)).Perm
        (r₂.components.map fun c ↦ (c.1, 1)) :=
      (hperm _ hd1').symm.trans (hperm _ (hN r₂).2)
    have hpfst : (r₁.components.map Subtype.val).Perm (r₂.components.map Subtype.val) := by
      simpa only [List.map_map, Function.comp_def] using hp12.map Prod.fst
    have hms : (r₁.components : Multiset DynkinType.Component).map Subtype.val =
        (r₂.components : Multiset DynkinType.Component).map Subtype.val := by
      simpa only [Multiset.map_coe] using Multiset.coe_eq_coe.mpr hpfst
    exact RootfulNiemeierType.components_multiset_injective
      (Multiset.map_injective Subtype.val_injective hms)

/-- The canonical **rootful Niemeier lattice vertex operator algebras** $V_{N_r}$ indexed by
`r : TauCeti.RootfulNiemeierType` (Borcherds 1986; Dong--Mason 2004). -/
@[megatheorem_corollary]
def niemeierVOA : RootfulNiemeierType → HolomorphicC24VOA :=
  Classical.choose borcherds_dm_niemeierVOA

@[megatheorem_corollary]
private theorem niemeierVOA_spec :
    (∀ r : RootfulNiemeierType, HolomorphicC24VOA.IsNiemeierVOA r (niemeierVOA r)) ∧
      (∀ r : RootfulNiemeierType,
        Module.finrank ℂ ((niemeierVOA r).wt 1) = 24 + ∑ i, (r.componentType i).numRoots) ∧
      (∀ r₁ r₂ : RootfulNiemeierType,
        (niemeierVOA r₁).IsIso (niemeierVOA r₂) → r₁ = r₂) :=
  Classical.choose_spec borcherds_dm_niemeierVOA

/-- `niemeierVOA r` satisfies `HolomorphicC24VOA.IsNiemeierVOA r`. -/
@[megatheorem_corollary]
theorem isNiemeierVOA_niemeierVOA (r : RootfulNiemeierType) :
    HolomorphicC24VOA.IsNiemeierVOA r (niemeierVOA r) :=
  niemeierVOA_spec.1 r

/-- Every rootful Niemeier lattice VOA $V_{N_r}$ has a non-abelian weight-$1$ Lie algebra. -/
@[megatheorem_corollary]
theorem hasNonAbelianWeightOne_niemeierVOA (r : RootfulNiemeierType) :
    (niemeierVOA r).HasNonAbelianWeightOne :=
  (niemeierVOA_spec.1 r).1

/-- The weight-$1$ space of $V_{N_r}$ has complex dimension $24 + |\Phi(N_r)|$. -/
@[megatheorem_corollary]
theorem finrank_wt_one_niemeierVOA (r : RootfulNiemeierType) :
    Module.finrank ℂ ((niemeierVOA r).wt 1) = 24 + ∑ i, (r.componentType i).numRoots :=
  niemeierVOA_spec.2.1 r

/-- Every rootful Niemeier lattice VOA $V_{N_r}$ has level-$1$ simple affine weight-one
decomposition matching the root system components of $N_r$ (Borcherds 1986; Dong--Mason 2004). -/
@[megatheorem_corollary]
theorem hasWeightOneDecomposition_niemeierVOA (r : RootfulNiemeierType) :
    HasWeightOneDecomposition (niemeierVOA r).va (niemeierVOA r).wt
      (r.components.map fun c ↦ (c.1, 1)) :=
  (niemeierVOA_spec.1 r).2

/-- Non-isomorphic rootful Niemeier lattices yield non-isomorphic Niemeier lattice VOAs
(Dong--Mason 2004). -/
@[megatheorem_corollary]
theorem eq_of_isIso_niemeierVOA {r₁ r₂ : RootfulNiemeierType}
    (h : (niemeierVOA r₁).IsIso (niemeierVOA r₂)) : r₁ = r₂ :=
  niemeierVOA_spec.2.2 r₁ r₂ h

/-- The Leech lattice VOA $V_\Lambda$ is not isomorphic to any rootful Niemeier lattice VOA
$V_{N_r}$. -/
@[megatheorem_corollary]
theorem not_isIso_leechVOA_niemeierVOA (r : RootfulNiemeierType) :
    ¬ leechVOA.IsIso (niemeierVOA r) :=
  not_isIso_of_hasNonAbelianWeightOne not_hasNonAbelianWeightOne_leechVOA
    (hasNonAbelianWeightOne_niemeierVOA r)

/-- Canonical lattice VOA indexed by `NiemeierType` (matching the Leech lattice and the $23$
rootful Niemeier lattices). -/
@[megatheorem_corollary]
def niemeierTypeVOA : NiemeierType → HolomorphicC24VOA
  | .leech => leechVOA
  | .rootful r => niemeierVOA r

@[simp, megatheorem_corollary]
theorem niemeierTypeVOA_leech : niemeierTypeVOA .leech = leechVOA := by
  dsimp [niemeierTypeVOA]

@[simp, megatheorem_corollary]
theorem niemeierTypeVOA_rootful (r : RootfulNiemeierType) :
    niemeierTypeVOA (.rootful r) = niemeierVOA r := by
  dsimp [niemeierTypeVOA]

/-- Canonical lattice VOA $V_P$ associated with any rank-$24$ even unimodular lattice `P`
(`hP : IsNiemeierLattice P`), routed through Niemeier's classification theorem. -/
@[megatheorem_corollary]
def latticeVOAOf (P : IntegralLattice (Fin 24 → ℚ)) (hP : IsNiemeierLattice P) :
    HolomorphicC24VOA :=
  niemeierTypeVOA (Classical.choose (niemeier_classification_rank24_niemeierType P hP).exists)

@[megatheorem_corollary]
private theorem latticeVOAOf_spec (P : IntegralLattice (Fin 24 → ℚ))
    (hP : IsNiemeierLattice P) :
    Nonempty (Isometry P
      (Classical.choose (niemeier_classification_rank24_niemeierType P hP).exists).lattice) :=
  Classical.choose_spec (niemeier_classification_rank24_niemeierType P hP).exists

/-- If `P` is isometric to `TauCeti.leechLattice`, then `latticeVOAOf P hP = leechVOA`. -/
@[megatheorem_corollary]
theorem latticeVOAOf_eq_leechVOA_of_isometry {P : IntegralLattice (Fin 24 → ℚ)}
    (hP : IsNiemeierLattice P) (h : Nonempty (Isometry P leechLattice)) :
    latticeVOAOf P hP = leechVOA := by
  have h1 := latticeVOAOf_spec P hP
  have h2 : Nonempty (Isometry P NiemeierType.leech.lattice) := by
    rwa [NiemeierType.lattice_leech]
  rw [latticeVOAOf, (niemeier_classification_rank24_niemeierType P hP).unique h1 h2,
    niemeierTypeVOA]

/-- If `P` is isometric to `r.lattice`, then `latticeVOAOf P hP = niemeierVOA r`. -/
@[megatheorem_corollary]
theorem latticeVOAOf_eq_niemeierVOA_of_isometry {P : IntegralLattice (Fin 24 → ℚ)}
    (hP : IsNiemeierLattice P) {r : RootfulNiemeierType} (h : Nonempty (Isometry P r.lattice)) :
    latticeVOAOf P hP = niemeierVOA r := by
  have h1 := latticeVOAOf_spec P hP
  have h2 : Nonempty (Isometry P (NiemeierType.rootful r).lattice) := by
    rwa [NiemeierType.lattice_rootful]
  rw [latticeVOAOf, (niemeier_classification_rank24_niemeierType P hP).unique h1 h2,
    niemeierTypeVOA]

/-- Isometric Niemeier lattices yield isomorphic lattice VOAs. -/
@[megatheorem_corollary]
theorem latticeVOAOf_isIso_of_isometry {P Q : IntegralLattice (Fin 24 → ℚ)}
    (hP : IsNiemeierLattice P) (hQ : IsNiemeierLattice Q) (e : Isometry P Q) :
    (latticeVOAOf P hP).IsIso (latticeVOAOf Q hQ) := by
  rcases niemeier_classification_rank24 P hP with hL | ⟨r, hr, _⟩
  · obtain ⟨eL⟩ := hL
    have hQ_L : Nonempty (Isometry Q leechLattice) := ⟨e.symm.trans eL⟩
    rw [latticeVOAOf_eq_leechVOA_of_isometry hP ⟨eL⟩,
      latticeVOAOf_eq_leechVOA_of_isometry hQ hQ_L]
  · obtain ⟨er⟩ := hr
    have hQ_r : Nonempty (Isometry Q r.lattice) := ⟨e.symm.trans er⟩
    rw [latticeVOAOf_eq_niemeierVOA_of_isometry hP ⟨er⟩,
      latticeVOAOf_eq_niemeierVOA_of_isometry hQ hQ_r]

/-- `latticeVOAOf P hP` is isomorphic to `leechVOA` if and only if `P` is isometric to
`TauCeti.leechLattice`. -/
@[megatheorem_corollary]
theorem latticeVOAOf_isIso_leechVOA_iff {P : IntegralLattice (Fin 24 → ℚ)}
    (hP : IsNiemeierLattice P) :
    (latticeVOAOf P hP).IsIso leechVOA ↔ Nonempty (Isometry P leechLattice) := by
  refine ⟨fun hiso ↦ ?_, fun h ↦ by rw [latticeVOAOf_eq_leechVOA_of_isometry hP h]⟩
  rcases niemeier_classification_rank24 P hP with ⟨hL⟩ | ⟨r, hr, _⟩
  · exact hL
  · rw [latticeVOAOf_eq_niemeierVOA_of_isometry hP hr] at hiso
    exact absurd hiso.symm (not_isIso_leechVOA_niemeierVOA r)

/-! ### 5. Semisimple Schellekens decomposition and weight-one uniqueness -/

/-- Full Schellekens decomposition corollary including `finrank ℂ (V.wt 1) = totalDimNat ...` and
`24 < totalDimNat ...` deduced under standard Lean axioms from
`dong_mason_schellekens_weightOne`. -/
@[megatheorem_corollary]
theorem exists_weightOneDecomposition_schellekens {V : HolomorphicC24VOA}
    (hV : V.HasNonAbelianWeightOne) :
    ∃ factors : List (DynkinType × ℕ),
      HasWeightOneDecomposition V.va V.wt factors ∧
      factors ≠ [] ∧
      IsSchellekensLevelList factors ∧
      Module.finrank ℂ (V.wt 1) = totalDimNat (factors.map Prod.fst) ∧
      24 < totalDimNat (factors.map Prod.fst) ∧
      4 ≤ totalRankNat (factors.map Prod.fst) ∧
      (∀ factors' : List (DynkinType × ℕ),
        HasWeightOneDecomposition V.va V.wt factors' → factors.Perm factors') := by
  obtain ⟨factors, hdec, hne, hsch, hrk, hperm⟩ := dong_mason_schellekens_weightOne V hV
  exact ⟨factors, hdec, hne, hsch, hdec.finrank_wt_one, hsch.twentyFour_lt_totalDimNat hne,
    hrk, hperm⟩

/-- **Weight-one uniqueness theorem for strongly regular holomorphic $c = 24$ VOAs**
(A. N. Schellekens 1993, *Comm. Math. Phys.* 153, 159–185;
C. Dong and G. Mason 2004, *Pacific J. Math.* 213, 253–266;
C. H. Lam and H. Shimakura 2019, *Trans. Amer. Math. Soc.* 372, 7001–7024;
C. H. Lam and H. Shimakura 2020, *Transform. Groups* 25, 1223–1268;
J. van Ekeren, S. Möller, and N. R. Scheithauer 2020, *J. Reine Angew. Math.* 759, 61–99;
J. van Ekeren, C. H. Lam, S. Möller, and H. Shimakura 2021, *Adv. Math.* 380, 107567,
doi:10.1016/j.aim.2021.107567, Main Theorem;
K. Betsumiya, C. H. Lam, and H. Shimakura 2023, *Comm. Math. Phys.* 399, 1773–1810):
any two non-abelian strongly regular holomorphic $c = 24$ VOAs admitting permuted simple affine
decompositions `(DynkinType, level)` are isomorphic.

Proved from `exists_weightOneDerived_lieEquiv_of_perm` and `elms_weightOne_derived_uniqueness`. -/
@[megatheorem_corollary]
theorem elms_weightOne_uniqueness {V₁ V₂ : HolomorphicC24VOA}
    {f₁ f₂ : List (DynkinType × ℕ)} (h₁ : V₁.HasNonAbelianWeightOne)
    (h₂ : V₂.HasNonAbelianWeightOne) (hd₁ : HasWeightOneDecomposition V₁.va V₁.wt f₁)
    (hd₂ : HasWeightOneDecomposition V₂.va V₂.wt f₂) (hp : f₁.Perm f₂) : V₁.IsIso V₂ := by
  have hne₁ : V₁.wt 1 ≠ ⊥ := fun hbot ↦ not_hasNonAbelianWeightOne_of_wt_one_eq_bot hbot h₁
  have hne₂ : V₂.wt 1 ≠ ⊥ := fun hbot ↦ not_hasNonAbelianWeightOne_of_wt_one_eq_bot hbot h₂
  obtain ⟨e, hbr⟩ := exists_weightOneDerived_lieEquiv_of_perm hd₁ hd₂ hp
  exact elms_weightOne_derived_uniqueness hne₁ hne₂ e hbr

/-- Ergonomic `@[megatheorem_corollary]` alias for `elms_weightOne_uniqueness`. -/
@[megatheorem_corollary]
theorem isIso_of_perm_weightOneDecomposition {V₁ V₂ : HolomorphicC24VOA}
    {f₁ f₂ : List (DynkinType × ℕ)} (h₁ : V₁.HasNonAbelianWeightOne)
    (h₂ : V₂.HasNonAbelianWeightOne) (hd₁ : HasWeightOneDecomposition V₁.va V₁.wt f₁)
    (hd₂ : HasWeightOneDecomposition V₂.va V₂.wt f₂) (hp : f₁.Perm f₂) : V₁.IsIso V₂ :=
  elms_weightOne_uniqueness h₁ h₂ hd₁ hd₂ hp

/-- Any `HolomorphicC24VOA` satisfying `HolomorphicC24VOA.IsNiemeierVOA r` is isomorphic to
`niemeierVOA r`. -/
@[megatheorem_corollary]
theorem isIso_niemeierVOA_of_isNiemeierVOA {r : RootfulNiemeierType} {V : HolomorphicC24VOA}
    (h : HolomorphicC24VOA.IsNiemeierVOA r V) : V.IsIso (niemeierVOA r) :=
  isIso_of_perm_weightOneDecomposition h.1 (hasNonAbelianWeightOne_niemeierVOA r)
    h.2 (hasWeightOneDecomposition_niemeierVOA r) (List.Perm.refl _)

/-- Any `HolomorphicC24VOA` satisfying `HolomorphicC24VOA.IsLatticeVOA P` for a Niemeier lattice
`P` is isomorphic to `latticeVOAOf P hP`. -/
@[megatheorem_corollary]
theorem isIso_latticeVOAOf_of_isLatticeVOA {P : IntegralLattice (Fin 24 → ℚ)}
    (hP : IsNiemeierLattice P) {V : HolomorphicC24VOA} (h : HolomorphicC24VOA.IsLatticeVOA P V) :
    V.IsIso (latticeVOAOf P hP) := by
  rcases h with ⟨hL, hLeech⟩ | ⟨r, hr, hN⟩
  · rw [latticeVOAOf_eq_leechVOA_of_isometry hP hL]
    exact isIso_leechVOA_of_not_hasNonAbelianWeightOne hLeech.1 hLeech.2
  · rw [latticeVOAOf_eq_niemeierVOA_of_isometry hP hr]
    exact isIso_niemeierVOA_of_isNiemeierVOA hN

end PaperLib.VertexOperatorAlgebra.HolomorphicC24
