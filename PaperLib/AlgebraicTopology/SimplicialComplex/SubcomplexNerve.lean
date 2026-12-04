/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicTopology.SimplicialComplex.ReducedSimplicialHomology.Basic
public import PaperLib.AlgebraicTopology.SimplicialComplex.ClosedConvexNerve.Homology
public import PaperLib.AlgebraicTopology.SimplicialComplex.NerveTheorem
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Cone
public import TauCeti.AlgebraicTopology.SimplicialComplex.Simplex.Basic
public import TauCeti.AlgebraicTopology.SimplicialComplex.Subdivision.Neighborhood

import Mathlib.Algebra.Field.ULift
import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Coordinates
import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Relabel.Basic
import TauCeti.AlgebraicTopology.Singular.Reduced

/-!
# Active Subcomplexes, Subcomplex Nerve Theorems, and One-Dimensional Betti Formulas

Develops active-vertex abstract simplicial complexes for simplicial precomplexes, indexed nerves of
set families, simplex-cover and subcomplex-cover nerve theorems via barycentric realizations and
open simplicial neighborhoods, and reduced Betti formulas for one-dimensional simplicial complexes
under standard Lean axioms.

## Main declarations

- `PreAbstractSimplicialComplex.ActiveVertex`, `PreAbstractSimplicialComplex.toActiveComplex`,
  `PreAbstractSimplicialComplex.toActiveComplex_def`,
  `PreAbstractSimplicialComplex.mem_toActiveComplex_iff`,
  `PreAbstractSimplicialComplex.mem_toActiveComplex_insert_of_isCone`,
  `PreAbstractSimplicialComplex.toActiveComplex_isCone_of_isCone`,
  `PreAbstractSimplicialComplex.toActiveComplexReducedHomologyEquiv`,
  `PreAbstractSimplicialComplex.toActiveComplex_orderFreeReducedBetti_eq_of_isAbstract`.
- `PreAbstractSimplicialComplex.indexedNerve`, `PreAbstractSimplicialComplex.indexedNerve_def`,
  `PreAbstractSimplicialComplex.mem_indexedNerve_iff`.
- `AbstractSimplicialComplex.simplexCoverHomotopyEquiv`,
  `AbstractSimplicialComplex.simplexCoverHomologyIso`,
  `AbstractSimplicialComplex.simplexCover_orderFreeReducedBetti_eq`.
- `AbstractSimplicialComplex.maxCoordVertices`,
  `AbstractSimplicialComplex.mem_maxCoordVertices_iff`,
  `AbstractSimplicialComplex.maxCoordVertices_nonempty`,
  `AbstractSimplicialComplex.mem_openSimplicialNeighborhood_iff_maxCoordVertices`,
  `AbstractSimplicialComplex.biInter_openSimplicialNeighborhood`,
  `AbstractSimplicialComplex.openSimplicialNeighborhoodHomotopyEquiv`,
  `AbstractSimplicialComplex.contractibleSpace_polyhedron_of_isCone`,
  `AbstractSimplicialComplex.subcomplexCoverHomologyIso`,
  `AbstractSimplicialComplex.subcomplexCover_orderFreeReducedBetti_eq`.
- `AbstractSimplicialComplex.orderFreeReducedBetti_one_add_card_of_oneDimensional`,
  `AbstractSimplicialComplex.orderFreeReducedBetti_one_of_oneDimensional`,
  `AbstractSimplicialComplex.orderFreeReducedBetti_one_of_connected_cycle`,
  `AbstractSimplicialComplex.orderFreeReducedBetti_one_of_tree`.
- `AbstractSimplicialComplex.simplexCover_fin3_triangle_witness`.
-/

public section

open CategoryTheory ContinuousMap Limits Set TauCeti TauCeti.SetLike
open scoped Topology

universe u v w

/-! ### 1. Active Subcomplexes and Indexed Precomplex Nerves -/

namespace PreAbstractSimplicialComplex

section ActiveComplex

variable {ι : Type*}

/-- The subtype of active vertices of a simplicial precomplex `P`, consisting of those ambient
vertices whose singleton belongs to `P`. -/
abbrev ActiveVertex (P : PreAbstractSimplicialComplex ι) : Type _ :=
  { v : ι // ({v} : Finset ι) ∈ P }

/-- The abstract simplicial complex on `P.ActiveVertex` whose faces are the nonempty finite sets
whose image in `ι` belongs to `P`. -/
@[expose] def toActiveComplex (P : PreAbstractSimplicialComplex ι) :
    AbstractSimplicialComplex P.ActiveVertex where
  faces := { σ : Finset P.ActiveVertex | σ.map ⟨Subtype.val, Subtype.val_injective⟩ ∈ P }
  isRelLowerSet_faces := fun {_} hσ ↦
    ⟨Finset.map_nonempty.mp (P.isRelLowerSet_faces hσ).1, fun {_} hτσ hτ ↦
      (P.isRelLowerSet_faces hσ).2 (Finset.map_subset_map.mpr hτσ) hτ.map⟩
  singleton_mem v := by rw [Set.mem_ofPred_eq, Finset.map_singleton]; exact v.2

/-- Definitional face set of `PreAbstractSimplicialComplex.toActiveComplex`. -/
theorem toActiveComplex_def (P : PreAbstractSimplicialComplex ι) :
    P.toActiveComplex.faces =
      { σ : Finset P.ActiveVertex | σ.map ⟨Subtype.val, Subtype.val_injective⟩ ∈ P } :=
  rfl

/-- Face membership characterization for `PreAbstractSimplicialComplex.toActiveComplex`. -/
@[simp, grind =]
theorem mem_toActiveComplex_iff {P : PreAbstractSimplicialComplex ι}
    {σ : Finset P.ActiveVertex} :
    σ ∈ P.toActiveComplex ↔ σ.map ⟨Subtype.val, Subtype.val_injective⟩ ∈ P :=
  Iff.rfl

/-- Adjoining the cone apex of `P` to any face of `P.toActiveComplex` yields a face of
`P.toActiveComplex`, for a given `DecidableEq P.ActiveVertex` instance. -/
theorem mem_toActiveComplex_insert_of_isCone [DecidableEq ι]
    {P : PreAbstractSimplicialComplex ι} {v₀ : ι} (h : IsCone P v₀)
    (d' : DecidableEq P.ActiveVertex) (σ : Finset P.ActiveVertex) (hσ : σ ∈ P.toActiveComplex) :
    @insert P.ActiveVertex (Finset P.ActiveVertex) (@Finset.instInsert P.ActiveVertex d')
      ⟨v₀, h.apex_mem⟩ σ ∈ P.toActiveComplex := by
  rw [mem_toActiveComplex_iff, Finset.map_insert]; exact h.insert_mem hσ

/-- If `P` is a cone with apex `v₀`, then `P.toActiveComplex` is a cone with apex
`⟨v₀, h.apex_mem⟩`. -/
theorem toActiveComplex_isCone_of_isCone [DecidableEq ι]
    {P : PreAbstractSimplicialComplex ι} {v₀ : ι} (h : IsCone P v₀) :
    IsCone P.toActiveComplex.toPreAbstractSimplicialComplex ⟨v₀, h.apex_mem⟩ where
  apex_mem := P.toActiveComplex.singleton_mem ⟨v₀, h.apex_mem⟩
  insert_mem σ hσ := mem_toActiveComplex_insert_of_isCone h _ σ hσ

/-- When every ambient vertex belongs to `P`, `P.toActiveComplex` has canonically isomorphic
reduced simplicial homology to `P.toAbstractSimplicialComplex ι hP`. -/
noncomputable def toActiveComplexReducedHomologyEquiv {ι : Type u} [LinearOrder ι]
    (P : PreAbstractSimplicialComplex ι) (hP : ∀ v : ι, ({v} : Finset ι) ∈ P)
    (R : Type v) [Ring R] (d : ℕ) :
    PaperLib.AbstractSimplicialComplex.ReducedSimplicialHomology P.toActiveComplex R d ≃ₗ[R]
      PaperLib.AbstractSimplicialComplex.ReducedSimplicialHomology
        (P.toAbstractSimplicialComplex ι hP) R d :=
  let : DecidableEq P.ActiveVertex := LinearOrder.toDecidableEq
  let f : SimplicialMap P.toActiveComplex.toPreAbstractSimplicialComplex
      (P.toAbstractSimplicialComplex ι hP).toPreAbstractSimplicialComplex :=
    { toFun := Subtype.val
      map_face' := fun σ hσ ↦ by
        change σ.image Subtype.val ∈ P; simpa [Finset.map_eq_image] using hσ }
  let g : SimplicialMap (P.toAbstractSimplicialComplex ι hP).toPreAbstractSimplicialComplex
      P.toActiveComplex.toPreAbstractSimplicialComplex :=
    { toFun := fun v ↦ ⟨v, hP v⟩
      map_face' := fun σ hσ ↦ by
        change (σ.image fun v ↦ (⟨v, hP v⟩ : P.ActiveVertex)).map
          ⟨Subtype.val, Subtype.val_injective⟩ ∈ P
        have heq : (σ.image fun v ↦ (⟨v, hP v⟩ : P.ActiveVertex)).map
            ⟨Subtype.val, Subtype.val_injective⟩ = σ := by ext x; simp
        rwa [heq] }
  PaperLib.AbstractSimplicialComplex.reducedSimplicialHomologyLinearEquivOfInv R f g
    (DFunLike.ext _ _ fun _ ↦ by simp [f, g]) (DFunLike.ext _ _ fun _ ↦ by simp [f, g]) d

/-- When every ambient vertex belongs to `P`, `P.toActiveComplex` has the same order-free reduced
Betti numbers as `P.toAbstractSimplicialComplex ι hP`. -/
theorem toActiveComplex_orderFreeReducedBetti_eq_of_isAbstract {ι : Type u}
    (P : PreAbstractSimplicialComplex ι) (hP : ∀ v : ι, ({v} : Finset ι) ∈ P)
    (𝔽 : Type v) [DivisionRing 𝔽] (d : ℕ) :
    PaperLib.AbstractSimplicialComplex.orderFreeReducedBetti P.toActiveComplex 𝔽 d =
      PaperLib.AbstractSimplicialComplex.orderFreeReducedBetti
        (P.toAbstractSimplicialComplex ι hP) 𝔽 d :=
  PaperLib.AbstractSimplicialComplex.orderFreeReducedBetti_eq_of_equiv
    { toFun := Subtype.val, invFun := fun v ↦ ⟨v, hP v⟩,
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
    (fun _ ↦ Iff.rfl) 𝔽 d

/-- The indexed nerve precomplex of an arbitrary family of sets `U : κ → Set α` (allowing empty
members): `σ : Finset κ` is a face iff `σ` is nonempty and `⋂ i ∈ σ, U i` is nonempty. -/
@[expose] def indexedNerve {κ α : Type*} (U : κ → Set α) : PreAbstractSimplicialComplex κ where
  faces := { σ : Finset κ | σ.Nonempty ∧ (⋂ i ∈ σ, U i).Nonempty }
  isRelLowerSet_faces := fun {_} ⟨hσ, x, hx⟩ ↦
    ⟨hσ, fun {_} hτσ hτ ↦ ⟨hτ, x, Set.mem_iInter₂.mpr fun i hi ↦ Set.mem_iInter₂.mp hx i (hτσ hi)⟩⟩

/-- Definitional face set of `PreAbstractSimplicialComplex.indexedNerve`. -/
theorem indexedNerve_def {κ α : Type*} (U : κ → Set α) :
    (indexedNerve U).faces = { σ : Finset κ | σ.Nonempty ∧ (⋂ i ∈ σ, U i).Nonempty } :=
  rfl

/-- Face membership characterization for `PreAbstractSimplicialComplex.indexedNerve`. -/
@[simp, grind =]
theorem mem_indexedNerve_iff {κ α : Type*} {U : κ → Set α} {σ : Finset κ} :
    σ ∈ indexedNerve U ↔ σ.Nonempty ∧ (⋂ i ∈ σ, U i).Nonempty :=
  Iff.rfl

end ActiveComplex

end PreAbstractSimplicialComplex

/-! ### 2. Universe Transport and Simplex-Cover Nerve Theorem -/

noncomputable section

namespace AbstractSimplicialComplex

section UniverseAndBettiHelpers

private def uliftComplex {ι : Type u} (K : AbstractSimplicialComplex ι) :
    AbstractSimplicialComplex (ULift.{w} ι) where
  faces := { σ : Finset (ULift.{w} ι) | σ.map Equiv.ulift.toEmbedding ∈ K }
  isRelLowerSet_faces := fun {_} hσ ↦
    ⟨Finset.map_nonempty.mp (K.isRelLowerSet_faces hσ).1, fun {_} hτσ hτ ↦
      (K.isRelLowerSet_faces hσ).2 (Finset.map_subset_map.mpr hτσ) hτ.map⟩
  singleton_mem v := by rw [Set.mem_ofPred_eq, Finset.map_singleton]; exact K.singleton_mem v.down

private lemma finite_uliftComplex {ι : Type u} [Finite ι] (_K : AbstractSimplicialComplex ι) :
    Finite (ULift.{w} ι) :=
  Finite.of_equiv ι Equiv.ulift.symm

private def uliftComplexRealizationHomeomorph {ι : Type u} (K : AbstractSimplicialComplex ι) :
    Realization K ≃ₜ Realization (uliftComplex.{u, w} K) := by
  classical
  let e := PreAbstractSimplicialComplex.realizationRelabelingHomeomorph
    (P := K.toPreAbstractSimplicialComplex) (L := uliftComplex.{u, w} K)
    (R := (uliftComplex.{u, w} K).toPreAbstractSimplicialComplex) Equiv.ulift.symm.toEmbedding
    (by
      apply PreAbstractSimplicialComplex.ext; ext τ
      simp only [uliftComplex, Set.mem_ofPred_eq, Equiv.coe_toEmbedding]
      refine ⟨fun ⟨σ, hσ, h⟩ ↦ ?_, fun hτ ↦ ⟨τ.map Equiv.ulift.toEmbedding, hτ, ?_⟩⟩
      · have heq : (σ.image Equiv.ulift.symm).map Equiv.ulift.toEmbedding = σ := by ext x; simp
        rw [← h, heq]; exact hσ
      · ext x; obtain ⟨y, rfl⟩ := Equiv.ulift.symm.surjective x; simp)
    rfl le_rfl
  exact e.trans ((Homeomorph.setCongr
    (s := { y : Realization (uliftComplex.{u, w} K) |
      y.1.support ∈ (uliftComplex.{u, w} K).toPreAbstractSimplicialComplex })
    (t := Set.univ)
    (Set.eq_univ_of_forall fun y ↦ support_mem (uliftComplex.{u, w} K) y)).trans
    (Homeomorph.Set.univ (Realization (uliftComplex.{u, w} K))))

private lemma orderFreeReducedBetti_eq_uliftComplex {ι : Type u}
    (K : AbstractSimplicialComplex ι) (𝔽 : Type v) [DivisionRing 𝔽] (d : ℕ) :
    PaperLib.AbstractSimplicialComplex.orderFreeReducedBetti K 𝔽 d =
      PaperLib.AbstractSimplicialComplex.orderFreeReducedBetti (uliftComplex.{u, w} K) 𝔽 d :=
  PaperLib.AbstractSimplicialComplex.orderFreeReducedBetti_eq_of_equiv Equiv.ulift.symm (fun σ ↦ by
    change (σ.map Equiv.ulift.symm.toEmbedding).map Equiv.ulift.toEmbedding ∈ K ↔ σ ∈ K
    have heq : (σ.map Equiv.ulift.symm.toEmbedding).map Equiv.ulift.toEmbedding = σ := by
      ext x; simp
    rw [heq]) 𝔽 d

private lemma orderFreeReducedBetti_eq_zero_of_isEmpty {ι : Type u} [IsEmpty ι]
    (K : AbstractSimplicialComplex ι) (𝔽 : Type v) [DivisionRing 𝔽] (d : ℕ) :
    PaperLib.AbstractSimplicialComplex.orderFreeReducedBetti K 𝔽 d = 0 := by
  let : LinearOrder ι := IsWellOrder.linearOrder WellOrderingRel
  rw [PaperLib.AbstractSimplicialComplex.orderFreeReducedBetti_eq_reducedBettiNumber,
    PaperLib.AbstractSimplicialComplex.reducedBettiNumber_def]
  have : IsEmpty (K.RealizationCell d) :=
    ⟨fun c ↦ (K.isRelLowerSet_faces c.1.2).1.elim fun v _ ↦ isEmptyElim v⟩
  have : Subsingleton (PaperLib.AbstractSimplicialComplex.AugmentedChain K 𝔽 (d + 1)) :=
    inferInstance
  have : Subsingleton (LinearMap.ker
      (PaperLib.AbstractSimplicialComplex.augmentedChainBoundary K 𝔽 d)) := inferInstance
  have : Subsingleton (PaperLib.AbstractSimplicialComplex.ReducedSimplicialHomology K 𝔽 d) :=
    (PaperLib.AbstractSimplicialComplex.reducedSimplicialHomologyEquivQuotient K 𝔽
      d).toEquiv.subsingleton
  exact Module.finrank_zero_of_subsingleton

private lemma isEmpty_of_singularHomology_zero_iso {ι κ : Type u}
    (K : AbstractSimplicialComplex ι) (L : AbstractSimplicialComplex κ)
    (e : ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} (ULift.{u} ℝ)) 0).obj
        (ModuleCat.of (ULift.{u} ℝ) (ULift.{u} ℝ))).obj (TopCat.of (Realization K)) ≅
      ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} (ULift.{u} ℝ)) 0).obj
        (ModuleCat.of (ULift.{u} ℝ) (ULift.{u} ℝ))).obj (TopCat.of (Realization L))) :
    IsEmpty ι ↔ IsEmpty κ := by
  let R' := ModuleCat.of (ULift.{u} ℝ) (ULift.{u} ℝ)
  have hdir : ∀ {α β : Type u} (A : AbstractSimplicialComplex α) (B : AbstractSimplicialComplex β),
      (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} (ULift.{u} ℝ)) 0).obj R').obj
          (TopCat.of (Realization A)) ≅
        ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} (ULift.{u} ℝ)) 0).obj R').obj
          (TopCat.of (Realization B))) →
      IsEmpty α → IsEmpty β := fun {α β} A B iso hα ↦ ⟨fun b ↦ by
    have : IsEmpty (TopCat.of (Realization A)) :=
      ⟨fun x ↦ (A.isRelLowerSet_faces (support_mem A x)).1.elim fun a _ ↦ hα.false a⟩
    have hzB := (TauCeti.isZero_singularHomologyFunctor_zero_of_isEmpty R'
      (TopCat.of (Realization A))).of_iso iso.symm
    let y : TopCat.of (Realization B) := B.vertex b
    have hid : (𝟙 R' : R' ⟶ R') = 0 := by
      rw [← TauCeti.singularHomology₀Section_singularHomology₀ε R' y,
        hzB.eq_of_tgt (TauCeti.singularHomology₀Section R' y) 0, Limits.zero_comp]
    exact one_ne_zero (congrArg ULift.down (ConcreteCategory.congr_hom hid ⟨1⟩))⟩
  exact ⟨hdir K L e, hdir L K e.symm⟩

private lemma orderFreeReducedBetti_eq_of_sameUniverse_singularHomologyIso {ι κ : Type u}
    [Finite ι] [Finite κ] (K : AbstractSimplicialComplex ι) (L : AbstractSimplicialComplex κ)
    (hiso : ∀ n : ℕ, Nonempty
      (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} (ULift.{u} ℝ)) n).obj
          (ModuleCat.of (ULift.{u} ℝ) (ULift.{u} ℝ))).obj (TopCat.of (Realization K)) ≅
        ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} (ULift.{u} ℝ)) n).obj
          (ModuleCat.of (ULift.{u} ℝ) (ULift.{u} ℝ))).obj (TopCat.of (Realization L))))
    (d : ℕ) :
    PaperLib.AbstractSimplicialComplex.orderFreeReducedBetti K ℝ d =
      PaperLib.AbstractSimplicialComplex.orderFreeReducedBetti L ℝ d := by
  obtain ⟨e0⟩ := hiso 0
  have hemp := isEmpty_of_singularHomology_zero_iso K L e0
  rcases isEmpty_or_nonempty ι with hι | hι
  · have : IsEmpty κ := hemp.mp hι
    rw [orderFreeReducedBetti_eq_zero_of_isEmpty K ℝ d,
      orderFreeReducedBetti_eq_zero_of_isEmpty L ℝ d]
  · have hκ : Nonempty κ := by
      by_contra hnot; exact (hemp.mpr (not_nonempty_iff.mp hnot)).elim (Classical.arbitrary ι)
    let : LinearOrder ι := IsWellOrder.linearOrder WellOrderingRel
    let : LinearOrder κ := IsWellOrder.linearOrder WellOrderingRel
    rw [PaperLib.AbstractSimplicialComplex.orderFreeReducedBetti_eq_of_ringEquiv K
        (ULift.ringEquiv.{0, u}).symm d,
      PaperLib.AbstractSimplicialComplex.orderFreeReducedBetti_eq_of_ringEquiv L
        (ULift.ringEquiv.{0, u}).symm d,
      PaperLib.AbstractSimplicialComplex.orderFreeReducedBetti_eq_reducedBettiNumber,
      PaperLib.AbstractSimplicialComplex.orderFreeReducedBetti_eq_reducedBettiNumber]
    have hbetti : ∀ k : ℕ, K.bettiNumber (ULift.{u} ℝ) k = L.bettiNumber (ULift.{u} ℝ) k :=
      fun k ↦ by
        obtain ⟨ek⟩ := hiso k
        rw [← K.finrank_orderedSimplicialChainComplex_homology (ULift.{u} ℝ) k,
          ← L.finrank_orderedSimplicialChainComplex_homology (ULift.{u} ℝ) k,
          (TauCeti.orderedSimplicialHomologyIsoSingularHomology K
            (ULift.{u} ℝ) k).toLinearEquiv.finrank_eq,
          (TauCeti.orderedSimplicialHomologyIsoSingularHomology L
            (ULift.{u} ℝ) k).toLinearEquiv.finrank_eq, ek.toLinearEquiv.finrank_eq]
    cases d with
    | zero =>
      have hK0 :=
        PaperLib.AbstractSimplicialComplex.reducedBettiNumber_zero_add_one K (ULift.{u} ℝ)
      have hL0 :=
        PaperLib.AbstractSimplicialComplex.reducedBettiNumber_zero_add_one L (ULift.{u} ℝ)
      have hb0 := hbetti 0; omega
    | succ m =>
      rw [PaperLib.AbstractSimplicialComplex.reducedBettiNumber_succ K (ULift.{u} ℝ) m,
        PaperLib.AbstractSimplicialComplex.reducedBettiNumber_succ L (ULift.{u} ℝ) m,
        hbetti (m + 1)]

end UniverseAndBettiHelpers

section SimplexCover

private lemma mem_iSup_precomplex_iff {ι κ : Type*} (P : κ → PreAbstractSimplicialComplex ι)
    {σ : Finset ι} :
    σ ∈ ⨆ i, P i ↔ ∃ i, σ ∈ P i := by
  change σ ∈ ⋃ K ∈ Set.range P, K.faces ↔ ∃ i, σ ∈ P i; rw [Set.mem_iUnion₂]
  exact ⟨fun ⟨_, ⟨i, rfl⟩, hi⟩ ↦ ⟨i, hi⟩, fun ⟨i, hi⟩ ↦ ⟨P i, ⟨i, rfl⟩, hi⟩⟩

private lemma mem_simplexCover_euclidean_iff {ι κ : Type*} [Finite ι]
    (K : AbstractSimplicialComplex ι) (V : κ → Finset ι)
    (hcov : K.toPreAbstractSimplicialComplex =
      ⨆ i, PreAbstractSimplicialComplex.simplex (V i))
    (w : EuclideanSpace ℝ ι) :
    EuclideanSpace.equiv ι ℝ w ∈ range (fun x : Realization K ↦ (x.1 : ι → ℝ)) ↔
      ∃ i, EuclideanSpace.equiv ι ℝ w ∈
        range (fun x : StandardSimplex (V i) ↦ (x.1 : ι → ℝ)) := by
  let : Fintype ι := Fintype.ofFinite ι
  let z : ι → ℝ := EuclideanSpace.equiv ι ℝ w
  rw [K.mem_range_realization_coe_iff]
  refine ⟨fun ⟨hnn, hsum, hsupp⟩ ↦ ?_, fun ⟨i, hi⟩ ↦ ?_⟩
  · have hsuppK : (Finsupp.equivFunOnFinite.symm z).support ∈
        K.toPreAbstractSimplicialComplex := hsupp
    rw [hcov, mem_iSup_precomplex_iff] at hsuppK; obtain ⟨i, hi⟩ := hsuppK
    rw [PreAbstractSimplicialComplex.mem_simplex] at hi
    refine ⟨i, (mem_range_standardSimplex_coe_iff (σ := V i)).mpr ⟨hnn, fun v hv ↦ ?_, hsum⟩⟩
    by_contra hv0; exact hv (hi.2 (Finsupp.mem_support_iff.mpr hv0))
  · obtain ⟨hnn, hzero, hsum⟩ := (mem_range_standardSimplex_coe_iff (σ := V i)).mp hi
    refine ⟨hnn, hsum, ?_⟩
    change (Finsupp.equivFunOnFinite.symm z).support ∈ K.toPreAbstractSimplicialComplex
    rw [hcov, mem_iSup_precomplex_iff]
    refine ⟨i, PreAbstractSimplicialComplex.mem_simplex.mpr ⟨?_, fun v hv ↦ ?_⟩⟩
    · by_contra hempty; rw [Finset.not_nonempty_iff_eq_empty] at hempty
      have hz0 : ∀ v, w.ofLp v = 0 := fun v ↦ by
        by_contra hv0
        have hvsupp : v ∈ (Finsupp.equivFunOnFinite.symm z).support :=
          Finsupp.mem_support_iff.mpr (by simp [z, hv0])
        rw [hempty] at hvsupp; exact Finset.notMem_empty v hvsupp
      simp [hz0] at hsum
    · by_contra hvV; exact Finsupp.mem_support_iff.mp hv (by simp [z, hzero v hvV])

private def preimageHomeomorphOfEquiv {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) (s : Set Y) : ↥(e ⁻¹' s) ≃ₜ ↥s where
  toFun x := ⟨e x.1, x.2⟩
  invFun y := ⟨e.symm y.1, by simp [y.2]⟩
  left_inv x := Subtype.ext (e.symm_apply_apply x.1)
  right_inv y := Subtype.ext (e.apply_symm_apply y.1)
  continuous_toFun := (e.continuous.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (e.symm.continuous.comp continuous_subtype_val).subtype_mk _

/-- **Simplex-Cover Nerve Homotopy Equivalence.** If a finite abstract simplicial complex `K` is
covered by a finite family of simplices `V : κ → Finset ι`, then `Realization K` is homotopy
equivalent to the realization of the nerve of `V`. -/
def simplexCoverHomotopyEquiv {ι : Type u} {κ : Type w} [Finite ι] [Finite κ]
    (K : AbstractSimplicialComplex ι) (V : κ → Finset ι) (hV : ∀ i, (V i).Nonempty)
    (hcov : K.toPreAbstractSimplicialComplex =
      ⨆ i, PreAbstractSimplicialComplex.simplex (V i)) :
    ContinuousMap.HomotopyEquiv (Realization K)
      (Realization (nerve (fun i : κ ↦ (V i : Set ι)) hV)) := by
  classical
  let : Fintype ι := Fintype.ofFinite ι
  let eEuc : EuclideanSpace ℝ ι ≃ₜ (ι → ℝ) := (EuclideanSpace.equiv ι ℝ).toHomeomorph
  let U : κ → Set (EuclideanSpace ℝ ι) := fun i ↦
    eEuc ⁻¹' range (fun x : StandardSimplex (V i) ↦ (x.1 : ι → ℝ))
  have hU : ∀ i, (U i).Nonempty := fun i ↦ by
    obtain ⟨v, hv⟩ := hV i; refine ⟨eEuc.symm (Pi.single v (1 : ℝ)), ?_⟩
    rw [Set.mem_preimage, eEuc.apply_symm_apply, mem_range_standardSimplex_coe_iff]
    refine ⟨fun u ↦ ?_, fun u hu ↦ Pi.single_eq_of_ne (by rintro rfl; exact hu hv) 1, by simp⟩
    by_cases huv : u = v <;> simp [huv, Pi.single_eq_of_ne]
  have hU_closed : ∀ i, IsClosed (U i) := fun i ↦
    (isCompact_range (f := fun x : StandardSimplex (V i) ↦ (x.1 : ι → ℝ))
      continuous_induced_dom).isClosed.preimage eEuc.continuous
  have hU_conv : ∀ i, Convex ℝ (U i) := fun i ↦
    (convex_range_standardSimplex_coe (V i)).linear_preimage
      (EuclideanSpace.equiv ι ℝ).toLinearMap
  have hUnion : (⋃ i, U i) =
      eEuc ⁻¹' range (fun x : Realization K ↦ (x.1 : ι → ℝ)) := by
    ext w; rw [Set.mem_iUnion, Set.mem_preimage]
    exact (mem_simplexCover_euclidean_iff K V hcov w).symm
  have hnerve : nerve U hU = nerve (fun i : κ ↦ (V i : Set ι)) hV := by
    refine AbstractSimplicialComplex.ext (Set.ext fun σ ↦ ?_)
    change (σ.Nonempty ∧ (⋂ i ∈ σ, U i).Nonempty) ↔
      (σ.Nonempty ∧ (⋂ i ∈ σ, (V i : Set ι)).Nonempty)
    refine and_congr_right fun hσ ↦ ⟨fun ⟨w, hw⟩ ↦ ?_, fun ⟨v, hv⟩ ↦ ?_⟩
    · obtain ⟨i₀, hi₀⟩ := hσ
      have hw0 := Set.mem_iInter₂.mp hw i₀ hi₀
      rw [Set.mem_preimage, mem_range_standardSimplex_coe_iff] at hw0
      obtain ⟨v, hv⟩ : ∃ v : ι, eEuc w v ≠ 0 := by
        by_contra hzero; push Not at hzero; simp [hzero] at hw0
      refine ⟨v, Set.mem_iInter₂.mpr fun i hi ↦ ?_⟩
      have hwi := Set.mem_iInter₂.mp hw i hi
      rw [Set.mem_preimage, mem_range_standardSimplex_coe_iff] at hwi
      by_contra hvV; exact hv (hwi.2.1 v hvV)
    · refine ⟨eEuc.symm (Pi.single v (1 : ℝ)), Set.mem_iInter₂.mpr fun i hi ↦ ?_⟩
      rw [Set.mem_preimage, eEuc.apply_symm_apply, mem_range_standardSimplex_coe_iff]
      have hvi : v ∈ V i := Set.mem_iInter₂.mp hv i hi
      refine ⟨fun u ↦ ?_, fun u hu ↦ Pi.single_eq_of_ne (by rintro rfl; exact hu hvi) 1, by simp⟩
      by_cases huv : u = v <;> simp [huv, Pi.single_eq_of_ne]
  let hRange : Realization K ≃ₜ ↥(⋃ i, U i) :=
    (K.realizationHomeomorphRange (Set.toFinite K.faces)).trans
      ((preimageHomeomorphOfEquiv eEuc _).symm.trans (Homeomorph.setCongr hUnion.symm))
  have hNerveHomeo : Realization (nerve U hU) ≃ₜ
      Realization (nerve (fun i : κ ↦ (V i : Set ι)) hV) := hnerve ▸ Homeomorph.refl _
  exact hRange.toHomotopyEquiv.trans
    ((nerveClosedConvexHomotopyEquiv U hU hU_closed hU_conv).trans hNerveHomeo.toHomotopyEquiv)

/-- **Homological Simplex-Cover Nerve Theorem.** Under a finite cover of `K` by simplices `V`,
`Realization K` and `Realization (nerve V hV)` have canonically isomorphic singular homology in
every degree. -/
def simplexCoverHomologyIso {ι κ : Type u} [Finite ι] [Finite κ]
    (K : AbstractSimplicialComplex ι) (V : κ → Finset ι) (hV : ∀ i, (V i).Nonempty)
    (hcov : K.toPreAbstractSimplicialComplex =
      ⨆ i, PreAbstractSimplicialComplex.simplex (V i))
    (C : Type w) [Category.{v} C] [HasCoproducts.{u} C] [Preadditive C] [CategoryWithHomology C]
    (R : C) (n : ℕ) :
    ((AlgebraicTopology.singularHomologyFunctor C n).obj R).obj (TopCat.of (Realization K)) ≅
      ((AlgebraicTopology.singularHomologyFunctor C n).obj R).obj
        (TopCat.of (Realization (nerve (fun i : κ ↦ (V i : Set ι)) hV))) :=
  (simplexCoverHomotopyEquiv K V hV hcov).singularHomologyIso R n

/-- **Reduced Betti Invariance for Simplex Covers.** If a finite complex `K` is covered by a
finite family of simplices `V`, then `K` and the nerve of `V` have the same order-free reduced
Betti numbers over `ℝ` in every degree. -/
theorem simplexCover_orderFreeReducedBetti_eq {ι : Type u} {κ : Type w} [Finite ι] [Finite κ]
    (K : AbstractSimplicialComplex ι) (V : κ → Finset ι) (hV : ∀ i, (V i).Nonempty)
    (hcov : K.toPreAbstractSimplicialComplex =
      ⨆ i, PreAbstractSimplicialComplex.simplex (V i))
    (d : ℕ) :
    PaperLib.AbstractSimplicialComplex.orderFreeReducedBetti K ℝ d =
      PaperLib.AbstractSimplicialComplex.orderFreeReducedBetti
        (nerve (fun i : κ ↦ (V i : Set ι)) hV) ℝ d := by
  let K' := uliftComplex.{u, w} K
  let L := nerve (fun i : κ ↦ (V i : Set ι)) hV
  let L' := uliftComplex.{w, u} L
  have : Finite (ULift.{w} ι) := finite_uliftComplex K
  have : Finite (ULift.{u} κ) := finite_uliftComplex L
  rw [orderFreeReducedBetti_eq_uliftComplex.{u, 0, w} K ℝ d,
    orderFreeReducedBetti_eq_uliftComplex.{w, 0, u} L ℝ d]
  refine orderFreeReducedBetti_eq_of_sameUniverse_singularHomologyIso K' L' (fun n ↦ ?_) d
  let he : ContinuousMap.HomotopyEquiv (Realization K') (Realization L') :=
    (uliftComplexRealizationHomeomorph.{u, w} K).symm.toHomotopyEquiv.trans
      ((simplexCoverHomotopyEquiv K V hV hcov).trans
        (uliftComplexRealizationHomeomorph.{w, u} L).toHomotopyEquiv)
  exact ⟨he.singularHomologyIso (ModuleCat.of (ULift.{max u w} ℝ) (ULift.{max u w} ℝ)) n⟩

end SimplexCover

/-! ### 3. General Subcomplex-Cover Homological Nerve Theorem -/

section SubcomplexCover

/-- The nonempty finite set of vertices at which `y : Realization K` attains its maximum
barycentric coordinate. -/
def maxCoordVertices {ι : Type*} (K : AbstractSimplicialComplex ι) (y : Realization K) :
    Finset ι := by
  classical
  exact y.1.support.filter fun v ↦ ∀ w ∈ y.1.support, y.1 w ≤ y.1 v

/-- A vertex belongs to `K.maxCoordVertices y` if and only if `y` attains its maximum barycentric
coordinate at `v`. -/
@[simp, grind =]
theorem mem_maxCoordVertices_iff {ι : Type*} {K : AbstractSimplicialComplex ι}
    {y : Realization K} {v : ι} :
    v ∈ K.maxCoordVertices y ↔ ∀ w, y.1 w ≤ y.1 v := by
  dsimp only [maxCoordVertices]; rw [Finset.mem_filter]
  refine ⟨fun ⟨_, hv⟩ w ↦ ?_, fun hv ↦ ?_⟩
  · by_cases hw : w ∈ y.1.support
    · exact hv w hw
    · rw [Finsupp.notMem_support_iff.mp hw]; exact Realization.nonneg K y v
  · obtain ⟨v₀, hv₀, _⟩ := Finset.exists_max_image y.1.support y.1
      (K.isRelLowerSet_faces (support_mem K y)).1
    exact ⟨Finsupp.mem_support_iff.mpr
      (lt_of_lt_of_le (Realization.pos_of_mem_support K y hv₀) (hv v₀)).ne', fun w _ ↦ hv w⟩

/-- Every point of `Realization K` attains its maximum barycentric coordinate on at least one
vertex. -/
theorem maxCoordVertices_nonempty {ι : Type*} (K : AbstractSimplicialComplex ι)
    (y : Realization K) : (K.maxCoordVertices y).Nonempty := by
  obtain ⟨v₀, _, hmax⟩ := Finset.exists_max_image y.1.support y.1
    (K.isRelLowerSet_faces (support_mem K y)).1
  refine ⟨v₀, (K.mem_maxCoordVertices_iff).mpr fun w ↦ ?_⟩
  by_cases hw : w ∈ y.1.support
  · exact hmax w hw
  · rw [Finsupp.notMem_support_iff.mp hw]; exact Realization.nonneg K y v₀

/-- `y` lies in `K.openSimplicialNeighborhood Q` if and only if its maximal-coordinate vertex set
is a face of `Q`. -/
theorem mem_openSimplicialNeighborhood_iff_maxCoordVertices {ι : Type*}
    (K : AbstractSimplicialComplex ι) (Q : PreAbstractSimplicialComplex ι) (y : Realization K) :
    y ∈ K.openSimplicialNeighborhood Q ↔ K.maxCoordVertices y ∈ Q := by
  rw [mem_openSimplicialNeighborhood_iff]
  refine ⟨fun ⟨σ, hσ, hchar⟩ ↦ ?_, fun hmax ↦
    ⟨K.maxCoordVertices y, hmax, fun _ ↦ K.mem_maxCoordVertices_iff⟩⟩
  have heq : K.maxCoordVertices y = σ :=
    Finset.ext fun v ↦ (K.mem_maxCoordVertices_iff).trans (hchar v).symm
  exact heq ▸ hσ

private lemma mem_finset_inf_of_nonempty {ι κ : Type*} (P : κ → PreAbstractSimplicialComplex ι)
    (s : Finset κ) {σ : Finset ι} (hσ : σ.Nonempty) :
    σ ∈ s.inf P ↔ ∀ i ∈ s, σ ∈ P i := by
  classical
  induction s using Finset.induction_on with
  | empty => change σ.Nonempty ↔ ∀ i : κ, i ∈ (∅ : Finset κ) → σ ∈ P i; simp [hσ]
  | insert a t _ ih =>
    rw [Finset.inf_insert, PreAbstractSimplicialComplex.mem_inf, ih, Finset.forall_mem_insert]

/-- Finite intersections commute with `AbstractSimplicialComplex.openSimplicialNeighborhood`. -/
theorem biInter_openSimplicialNeighborhood {ι κ : Type*} (K : AbstractSimplicialComplex ι)
    (P : κ → PreAbstractSimplicialComplex ι) (s : Finset κ) :
    (⋂ i ∈ s, K.openSimplicialNeighborhood (P i)) = K.openSimplicialNeighborhood (s.inf P) := by
  ext y; simp only [Set.mem_iInter, mem_openSimplicialNeighborhood_iff_maxCoordVertices]
  exact (mem_finset_inf_of_nonempty P s (K.maxCoordVertices_nonempty y)).symm

private lemma biInter_polyhedron {ι κ : Type*} (K : AbstractSimplicialComplex ι)
    (P : κ → PreAbstractSimplicialComplex ι) (s : Finset κ) :
    (⋂ i ∈ s, { y : Realization K | y.1.support ∈ P i }) =
      { y : Realization K | y.1.support ∈ s.inf P } := by
  ext y; simp only [Set.mem_iInter, Set.mem_ofPred_eq]
  exact (mem_finset_inf_of_nonempty P s (K.isRelLowerSet_faces (support_mem K y)).1).symm

/-- The polyhedron of a precomplex `Q` in `Realization K` is homotopy equivalent to its open
simplicial neighborhood `K.openSimplicialNeighborhood Q`. -/
def openSimplicialNeighborhoodHomotopyEquiv {ι : Type*} (K : AbstractSimplicialComplex ι)
    (Q : PreAbstractSimplicialComplex ι) :
    ContinuousMap.HomotopyEquiv
      ↥{ y : Realization K | y.1.support ∈ Q }
      ↥(K.openSimplicialNeighborhood Q) where
  toFun := ContinuousMap.inclusion (K.setOf_support_mem_subset_openSimplicialNeighborhood Q)
  invFun := K.openSimplicialNeighborhoodRetraction Q
  left_inv := by
    have heq : (K.openSimplicialNeighborhoodRetraction Q).comp
        (ContinuousMap.inclusion (K.setOf_support_mem_subset_openSimplicialNeighborhood Q)) =
        ContinuousMap.id _ :=
      ContinuousMap.ext fun y ↦
        Subtype.ext (congrArg Subtype.val (K.openSimplicialNeighborhoodRetraction_inclusion Q y))
    rw [heq]
  right_inv := ⟨(K.openSimplicialNeighborhoodDeformation Q).toHomotopy.symm⟩

private def activeComplexVertexComplexHomeomorph {ι : Type*} [DecidableEq ι]
    (P : PreAbstractSimplicialComplex ι) :
    Realization P.toActiveComplex ≃ₜ Realization P.vertexComplex := by
  classical
  let f : P.ActiveVertex ↪ ↑P.vertices :=
    ⟨fun v ↦ ⟨v.1, v.2⟩, fun _ _ h ↦ Subtype.ext (Subtype.ext_iff.mp h)⟩
  have hmap : P.toActiveComplex.toPreAbstractSimplicialComplex.map f =
      P.vertexComplex.toPreAbstractSimplicialComplex := by
    refine PreAbstractSimplicialComplex.ext (Set.ext fun τ ↦ ?_)
    change τ ∈ P.toActiveComplex.toPreAbstractSimplicialComplex.map f ↔
      τ ∈ P.vertexComplex.toPreAbstractSimplicialComplex
    rw [PreAbstractSimplicialComplex.mem_map_iff]
    change (∃ σ, σ ∈ P.toActiveComplex ∧ σ.image f = τ) ↔ τ.image Subtype.val ∈ P
    refine ⟨?_, ?_⟩
    · rintro ⟨σ, hσ, rfl⟩
      have heq : (σ.image f).image Subtype.val =
          σ.map ⟨Subtype.val, Subtype.val_injective⟩ := by
        refine Finset.ext fun x ↦ ?_
        simp only [Finset.mem_image, Finset.mem_map, Function.Embedding.coeFn_mk]
        exact ⟨fun ⟨_, ⟨a, ha, rfl⟩, hax⟩ ↦ ⟨a, ha, hax⟩,
          fun ⟨a, ha, hax⟩ ↦ ⟨f a, ⟨a, ha, rfl⟩, hax⟩⟩
      rw [heq]; exact hσ
    · intro hτ
      let σ : Finset P.ActiveVertex := τ.attach.map
        ⟨fun v ↦ ⟨v.1.1, v.1.2⟩, fun _ _ h ↦ Subtype.ext (Subtype.ext (Subtype.ext_iff.mp h))⟩
      have hσ_map : σ.map ⟨Subtype.val, Subtype.val_injective⟩ = τ.image Subtype.val := by
        refine Finset.ext fun x ↦ ?_
        simp only [σ, Finset.mem_map, Finset.mem_attach, Function.Embedding.coeFn_mk, true_and,
          Finset.mem_image]
        constructor
        · rintro ⟨_, ⟨⟨v, hv⟩, rfl⟩, hax⟩; exact ⟨v, hv, hax⟩
        · rintro ⟨v, hv, hvx⟩; exact ⟨⟨v.1, v.2⟩, ⟨⟨v, hv⟩, rfl⟩, hvx⟩
      have hσ_img : σ.image f = τ := by
        refine Finset.ext fun y ↦ ?_
        obtain ⟨x, hx⟩ := y
        simp only [σ, f, Finset.mem_image, Finset.mem_map]
        constructor
        · rintro ⟨_, ⟨v, _, rfl⟩, hv⟩; cases hv; exact v.2
        · intro h; refine ⟨⟨x, hx⟩, ⟨⟨⟨x, hx⟩, h⟩, Finset.mem_attach _ _, rfl⟩, rfl⟩
      exact ⟨σ, by rw [PreAbstractSimplicialComplex.mem_toActiveComplex_iff, hσ_map]; exact hτ,
        hσ_img⟩
  let e := PreAbstractSimplicialComplex.realizationRelabelingHomeomorph
    P.toActiveComplex.toPreAbstractSimplicialComplex f hmap rfl le_rfl
  exact e.trans ((Homeomorph.setCongr
    (s := { y : Realization P.vertexComplex |
      y.1.support ∈ P.vertexComplex.toPreAbstractSimplicialComplex })
    (t := Set.univ)
    (Set.eq_univ_of_forall fun y ↦ support_mem P.vertexComplex y)).trans
    (Homeomorph.Set.univ (Realization P.vertexComplex)))

/-- If `P` is a cone subcomplex of `K`, then its polyhedron
`{ y : Realization K | y.1.support ∈ P }` is contractible. -/
theorem contractibleSpace_polyhedron_of_isCone {ι : Type*} [DecidableEq ι]
    (K : AbstractSimplicialComplex ι) {P : PreAbstractSimplicialComplex ι}
    (hP : P ≤ K.toPreAbstractSimplicialComplex) {v₀ : ι}
    (hcone : PreAbstractSimplicialComplex.IsCone P v₀) :
    ContractibleSpace ↥{ y : Realization K | y.1.support ∈ P } := by
  have hhomeo : Realization P.toActiveComplex ≃ₜ { y : Realization K // y.1.support ∈ P } :=
    (activeComplexVertexComplexHomeomorph P).trans (subcomplexPolyhedronHomeomorph hP)
  have hcone' := PreAbstractSimplicialComplex.toActiveComplex_isCone_of_isCone hcone
  let : ContractibleSpace (Realization P.toActiveComplex) :=
    contractibleSpace_realization_of_isCone hcone'
  exact hhomeo.symm.contractibleSpace

/-- **General Subcomplex-Cover Homological Nerve Theorem.** If
`P : κ → PreAbstractSimplicialComplex ι` covers `K` by subcomplexes whose nonempty finite
intersections have contractible polyhedra in `Realization K`, then the nerve of their polyhedra
has the same singular homology as `Realization K` in every degree. -/
def subcomplexCoverHomologyIso {ι κ : Type u}
    (K : AbstractSimplicialComplex ι) (P : κ → PreAbstractSimplicialComplex ι)
    (_hP_le : ∀ i, P i ≤ K.toPreAbstractSimplicialComplex)
    (hP_cov : K.toPreAbstractSimplicialComplex ≤ ⨆ i, P i)
    (hP_ne : ∀ i, { y : Realization K | y.1.support ∈ P i }.Nonempty)
    (hP_good : ∀ s : Finset κ, s.Nonempty →
      (⋂ i ∈ s, { y : Realization K | y.1.support ∈ P i }).Nonempty →
      ContractibleSpace ↥(⋂ i ∈ s, { y : Realization K | y.1.support ∈ P i }))
    (R : Type u) [Ring R] (n : ℕ) :
    ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} R) n).obj
        (ModuleCat.of R R)).obj
      (TopCat.of (Realization
        (nerve (fun i : κ ↦ { y : Realization K | y.1.support ∈ P i }) hP_ne))) ≅
      ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} R) n).obj
        (ModuleCat.of R R)).obj (TopCat.of (Realization K)) := by
  let F : κ → Set (Realization K) := fun i ↦ { y : Realization K | y.1.support ∈ P i }
  let U : κ → Set (Realization K) := fun i ↦ K.openSimplicialNeighborhood (P i)
  have hopen : ∀ i, IsOpen (U i) := fun i ↦ K.isOpen_openSimplicialNeighborhood (P i)
  have hU : ∀ i, (U i).Nonempty := fun i ↦
    (hP_ne i).mono (K.setOf_support_mem_subset_openSimplicialNeighborhood (P i))
  have hinter_nonempty : ∀ s : Finset κ,
      (⋂ i ∈ s, U i).Nonempty ↔ (⋂ i ∈ s, F i).Nonempty := fun s ↦ by
    rw [biInter_openSimplicialNeighborhood, biInter_polyhedron]
    refine ⟨fun ⟨y, hy⟩ ↦ ?_, fun ⟨y, hy⟩ ↦
      ⟨y, K.setOf_support_mem_subset_openSimplicialNeighborhood (s.inf P) hy⟩⟩
    obtain ⟨z, hz⟩ := K.openSimplicialNeighborhoodRetraction (s.inf P) ⟨y, hy⟩; exact ⟨z, hz⟩
  have hgoodU : ∀ s : Finset κ, s.Nonempty → (⋂ i ∈ s, U i).Nonempty →
      ContractibleSpace ↥(⋂ i ∈ s, U i) := fun s hs hneU ↦ by
    have : ContractibleSpace ↥(⋂ i ∈ s, F i) := hP_good s hs ((hinter_nonempty s).mp hneU)
    have : ContractibleSpace ↥{ y : Realization K | y.1.support ∈ s.inf P } :=
      (Homeomorph.setCongr (biInter_polyhedron K P s).symm).contractibleSpace
    have : ContractibleSpace ↥(K.openSimplicialNeighborhood (s.inf P)) :=
      (K.openSimplicialNeighborhoodHomotopyEquiv (s.inf P)).symm.contractibleSpace
    exact (Homeomorph.setCongr (biInter_openSimplicialNeighborhood K P s)).contractibleSpace
  have hnerve : nerve F hP_ne = nerve U hU := by
    refine AbstractSimplicialComplex.ext (Set.ext fun σ ↦ ?_)
    change (σ.Nonempty ∧ (⋂ i ∈ σ, F i).Nonempty) ↔ (σ.Nonempty ∧ (⋂ i ∈ σ, U i).Nonempty)
    exact and_congr_right fun _ ↦ (hinter_nonempty σ).symm
  have hUnion : (⋃ i, U i) = Set.univ := by
    refine Set.eq_univ_of_forall fun y ↦ ?_
    obtain ⟨i, hi⟩ := (mem_iSup_precomplex_iff P).mp (hP_cov (support_mem K y))
    exact Set.mem_iUnion.mpr ⟨i, K.setOf_support_mem_subset_openSimplicialNeighborhood (P i) hi⟩
  have hNerveHomeo : Realization (nerve F hP_ne) ≃ₜ Realization (nerve U hU) :=
    hnerve ▸ Homeomorph.refl _
  have hUnionHomeo : ↥(⋃ i, U i) ≃ₜ Realization K :=
    (Homeomorph.setCongr hUnion).trans (Homeomorph.Set.univ (Realization K))
  exact (hNerveHomeo.toHomotopyEquiv.singularHomologyIso (ModuleCat.of R R) n) ≪≫
    nerveHomologyIsoUnion U hopen hU hgoodU R n ≪≫
    (hUnionHomeo.toHomotopyEquiv.singularHomologyIso (ModuleCat.of R R) n)

/-- **Reduced Betti Invariance for Subcomplex Covers.** Under a finite cover of a finite complex
`K` by subcomplexes with contractible finite intersections, `K` and the nerve of the cover have
the same order-free reduced Betti numbers over `ℝ` in every degree. -/
theorem subcomplexCover_orderFreeReducedBetti_eq {ι : Type u} {κ : Type w} [Finite ι] [Finite κ]
    (K : AbstractSimplicialComplex ι) (P : κ → PreAbstractSimplicialComplex ι)
    (hP_le : ∀ i, P i ≤ K.toPreAbstractSimplicialComplex)
    (hP_cov : K.toPreAbstractSimplicialComplex ≤ ⨆ i, P i)
    (hP_ne : ∀ i, { y : Realization K | y.1.support ∈ P i }.Nonempty)
    (hP_good : ∀ s : Finset κ, s.Nonempty →
      (⋂ i ∈ s, { y : Realization K | y.1.support ∈ P i }).Nonempty →
      ContractibleSpace ↥(⋂ i ∈ s, { y : Realization K | y.1.support ∈ P i }))
    (d : ℕ) :
    PaperLib.AbstractSimplicialComplex.orderFreeReducedBetti K ℝ d =
      PaperLib.AbstractSimplicialComplex.orderFreeReducedBetti
        (nerve (fun i : κ ↦ { y : Realization K | y.1.support ∈ P i }) hP_ne) ℝ d := by
  classical
  let K' := uliftComplex.{u, w} K
  let L := nerve (fun i : κ ↦ { y : Realization K | y.1.support ∈ P i }) hP_ne
  let L' := uliftComplex.{w, u} L
  have : Finite (ULift.{w} ι) := finite_uliftComplex K
  have : Finite (ULift.{u} κ) := finite_uliftComplex L
  rw [orderFreeReducedBetti_eq_uliftComplex.{u, 0, w} K ℝ d,
    orderFreeReducedBetti_eq_uliftComplex.{w, 0, u} L ℝ d]
  refine orderFreeReducedBetti_eq_of_sameUniverse_singularHomologyIso K' L' (fun n ↦ ?_) d
  let eK : Realization K ≃ₜ Realization K' := uliftComplexRealizationHomeomorph.{u, w} K
  have heK_supp : ∀ y : Realization K,
      (eK y).1.support = y.1.support.image Equiv.ulift.symm := fun y ↦ by
    have hval : (eK y).1 = Finsupp.mapDomain Equiv.ulift.symm y.1 :=
      PreAbstractSimplicialComplex.realizationRelabelingHomeomorph_val
        (P := K.toPreAbstractSimplicialComplex) (L := K')
        (R := K'.toPreAbstractSimplicialComplex) Equiv.ulift.symm.toEmbedding _ rfl le_rfl y
    simpa [hval, Finset.map_eq_image] using
      Finsupp.support_mapDomain_embedding Equiv.ulift.symm.toEmbedding y.1
  let P' : ULift.{u} κ → PreAbstractSimplicialComplex (ULift.{w} ι) :=
    fun j ↦ (P j.down).map Equiv.ulift.symm
  have hP'_mem_iff : ∀ (j : ULift.{u} κ) (y : Realization K),
      (eK y).1.support ∈ P' j ↔ y.1.support ∈ P j.down := fun j y ↦ by
    rw [heK_supp, PreAbstractSimplicialComplex.mem_map_iff]
    exact ⟨fun ⟨σ, hσ, heq⟩ ↦ (Finset.image_injective Equiv.ulift.symm.injective) heq ▸ hσ,
      fun hy ↦ ⟨y.1.support, hy, rfl⟩⟩
  have hP'_le : ∀ j, P' j ≤ K'.toPreAbstractSimplicialComplex := by
    rintro j τ hτ; obtain ⟨σ, hσ, rfl⟩ := (PreAbstractSimplicialComplex.mem_map_iff).mp hτ
    change (σ.image Equiv.ulift.symm).map Equiv.ulift.toEmbedding ∈ K
    have heq : (σ.image Equiv.ulift.symm).map Equiv.ulift.toEmbedding = σ := by ext x; simp
    rw [heq]; exact hP_le j.down hσ
  have hP'_cov : K'.toPreAbstractSimplicialComplex ≤ ⨆ j, P' j := by
    intro τ hτ; change τ.map Equiv.ulift.toEmbedding ∈ K at hτ
    obtain ⟨i, hi⟩ := (mem_iSup_precomplex_iff P).mp (hP_cov hτ)
    change τ ∈ ⨆ j, P' j; rw [mem_iSup_precomplex_iff]
    refine ⟨⟨i⟩, (PreAbstractSimplicialComplex.mem_map_iff).mpr
      ⟨τ.map Equiv.ulift.toEmbedding, hi, ?_⟩⟩
    ext x; obtain ⟨y, rfl⟩ := Equiv.ulift.symm.surjective x; simp
  have hP'_ne : ∀ j, { z : Realization K' | z.1.support ∈ P' j }.Nonempty := fun j ↦ by
    obtain ⟨y, hy⟩ := hP_ne j.down; exact ⟨eK y, (hP'_mem_iff j y).mpr hy⟩
  have hP'_good : ∀ s : Finset (ULift.{u} κ), s.Nonempty →
      (⋂ j ∈ s, { z : Realization K' | z.1.support ∈ P' j }).Nonempty →
      ContractibleSpace ↥(⋂ j ∈ s, { z : Realization K' | z.1.support ∈ P' j }) := by
    intro s hs hne
    let s₀ : Finset κ := s.image ULift.down
    have hset : (⋂ j ∈ s, { z : Realization K' | z.1.support ∈ P' j }) =
        eK '' (⋂ i ∈ s₀, { y : Realization K | y.1.support ∈ P i }) := by
      ext z; obtain ⟨y, rfl⟩ := eK.surjective z
      simp only [Set.mem_iInter, Set.mem_ofPred_eq, hP'_mem_iff, Set.mem_image,
        eK.injective.eq_iff, exists_eq_right, s₀, Finset.mem_image]
      exact ⟨fun h i ⟨j, hj, hij⟩ ↦ hij ▸ h j hj, fun h j hj ↦ h j.down ⟨j, hj, rfl⟩⟩
    have hhomeo : ↥(⋂ i ∈ s₀, { y : Realization K | y.1.support ∈ P i }) ≃ₜ
        ↥(⋂ j ∈ s, { z : Realization K' | z.1.support ∈ P' j }) :=
      (eK.image _).trans (Homeomorph.setCongr hset.symm)
    have hne₀ : (⋂ i ∈ s₀, { y : Realization K | y.1.support ∈ P i }).Nonempty := by
      obtain ⟨z, hz⟩ := hne; rw [hset] at hz; obtain ⟨y, hy, _⟩ := hz; exact ⟨y, hy⟩
    have : ContractibleSpace ↥(⋂ i ∈ s₀, { y : Realization K | y.1.support ∈ P i }) :=
      hP_good s₀ (hs.image ULift.down) hne₀
    exact hhomeo.symm.contractibleSpace
  let N' := nerve (fun j : ULift.{u} κ ↦ { z : Realization K' | z.1.support ∈ P' j }) hP'_ne
  have hN'_eq : L' = N' := by
    refine AbstractSimplicialComplex.ext (Set.ext fun s ↦ ?_)
    change ((s.map Equiv.ulift.toEmbedding).Nonempty ∧
        (⋂ i ∈ s.map Equiv.ulift.toEmbedding,
          { y : Realization K | y.1.support ∈ P i }).Nonempty) ↔
      (s.Nonempty ∧ (⋂ j ∈ s, { z : Realization K' | z.1.support ∈ P' j }).Nonempty)
    rw [Finset.map_nonempty]
    refine and_congr_right fun _ ↦ ⟨fun ⟨y, hy⟩ ↦ ⟨eK y, Set.mem_iInter₂.mpr fun j hj ↦ ?_⟩,
      fun ⟨z, hz⟩ ↦ ?_⟩
    · rw [Set.mem_ofPred_eq, hP'_mem_iff]
      exact Set.mem_iInter₂.mp hy j.down (Finset.mem_map.mpr ⟨j, hj, rfl⟩)
    · obtain ⟨y, rfl⟩ := eK.surjective z
      refine ⟨y, Set.mem_iInter₂.mpr fun i hi ↦ ?_⟩
      obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hi
      have hzj := Set.mem_iInter₂.mp hz j hj
      rw [Set.mem_ofPred_eq, hP'_mem_iff] at hzj; exact hzj
  have hL'N' : Realization L' ≃ₜ Realization N' := hN'_eq ▸ Homeomorph.refl _
  exact ⟨(subcomplexCoverHomologyIso K' P' hP'_le hP'_cov hP'_ne hP'_good
    (ULift.{max u w} ℝ) n).symm ≪≫
    (hL'N'.symm.toHomotopyEquiv.singularHomologyIso
      (ModuleCat.of (ULift.{max u w} ℝ) (ULift.{max u w} ℝ)) n)⟩

end SubcomplexCover

/-! ### 4. One-Dimensional Simplicial Complex Betti Calculation -/

section OneDimensionalBetti

/-- For any abstract simplicial complex `K` on `ι`, the `0`-dimensional face count `K.faceCount 0`
equals `Nat.card ι`. -/
private lemma faceCount_zero_eq_natCard {ι : Type*} (K : AbstractSimplicialComplex ι) :
    K.faceCount 0 = Nat.card ι := by
  have heq : { σ : Finset ι | σ ∈ K.toPreAbstractSimplicialComplex ∧ σ.card = 0 + 1 } =
      Set.range (fun v : ι ↦ ({v} : Finset ι)) := by
    ext σ
    simp only [Set.mem_ofPred_eq, Set.mem_range, mem_toPreAbstractSimplicialComplex]
    exact ⟨fun ⟨_, hc⟩ ↦ let ⟨v, hv⟩ := Finset.card_eq_one.mp hc; ⟨v, hv.symm⟩,
      fun ⟨v, hv⟩ ↦ hv ▸ ⟨K.singleton_mem v, Finset.card_singleton v⟩⟩
  rw [faceCount_def, PreAbstractSimplicialComplex.faceCount_def, heq,
    Set.ncard_range_of_injective Finset.singleton_injective]

/-- **One-Dimensional Reduced Betti Formula (Additive Form).** For a finite nonempty
one-dimensional abstract simplicial complex `K`,
`β̃₁(K; 𝔽) + |V| = β̃₀(K; 𝔽) + |E| + 1`. -/
theorem orderFreeReducedBetti_one_add_card_of_oneDimensional {ι : Type u}
    [Nonempty ι] [Finite ι] (K : AbstractSimplicialComplex ι)
    (𝔽 : Type v) [DivisionRing 𝔽] (hdim : ∀ σ ∈ K, σ.card ≤ 2) :
    PaperLib.AbstractSimplicialComplex.orderFreeReducedBetti K 𝔽 1 + Nat.card ι =
      PaperLib.AbstractSimplicialComplex.orderFreeReducedBetti K 𝔽 0 +
        Set.ncard { σ : Finset ι | σ ∈ K ∧ σ.card = 2 } + 1 := by
  have hKfin : K.faces.Finite := Set.toFinite K.faces
  have : Finite (TauCeti.SetLike.Face K) := hKfin
  have hbetti :=
    PaperLib.AbstractSimplicialComplex.reducedEulerChar_eq_sum_orderFreeReducedBetti
      (K := K) 𝔽 hdim
  have heuler := K.toPreAbstractSimplicialComplex.eulerChar_eq_sum_faceCount hKfin hdim
  rw [Finset.sum_range_succ, Finset.sum_range_one] at hbetti heuler
  have hred : K.reducedEulerChar = K.eulerChar - 1 := K.reducedEulerChar_eq_sub_one
  have hf0 : K.faceCount 0 = Nat.card ι := K.faceCount_zero_eq_natCard
  have hf1 : K.faceCount 1 = Set.ncard { σ : Finset ι | σ ∈ K ∧ σ.card = 2 } := by
    rw [faceCount_def, PreAbstractSimplicialComplex.faceCount_def]; rfl
  simp only [pow_zero, one_mul, pow_one, neg_one_mul] at hbetti heuler
  change K.toPreAbstractSimplicialComplex.eulerChar = _ at heuler
  rw [toPreAbstractSimplicialComplex_eulerChar, toPreAbstractSimplicialComplex_faceCount,
    toPreAbstractSimplicialComplex_faceCount, hf0, hf1] at heuler
  omega

/-- **One-Dimensional Reduced Betti Formula.** For a finite nonempty one-dimensional abstract
simplicial complex `K`, `β̃₁(K; 𝔽) = β̃₀(K; 𝔽) + |E| + 1 - |V|`. -/
theorem orderFreeReducedBetti_one_of_oneDimensional {ι : Type u}
    [Nonempty ι] [Finite ι] (K : AbstractSimplicialComplex ι)
    (𝔽 : Type v) [DivisionRing 𝔽] (hdim : ∀ σ ∈ K, σ.card ≤ 2) :
    PaperLib.AbstractSimplicialComplex.orderFreeReducedBetti K 𝔽 1 =
      PaperLib.AbstractSimplicialComplex.orderFreeReducedBetti K 𝔽 0 +
        Set.ncard { σ : Finset ι | σ ∈ K ∧ σ.card = 2 } + 1 - Nat.card ι := by
  have h := K.orderFreeReducedBetti_one_add_card_of_oneDimensional 𝔽 hdim
  omega

/-- **Connected 1-Cycles.** Any finite nonempty connected one-dimensional complex with
`|E| = |V|` has `β̃₁(K; 𝔽) = 1`. -/
theorem orderFreeReducedBetti_one_of_connected_cycle {ι : Type u}
    [Nonempty ι] [Finite ι] (K : AbstractSimplicialComplex ι)
    (𝔽 : Type v) [DivisionRing 𝔽] (hdim : ∀ σ ∈ K, σ.card ≤ 2)
    (hconn : K.oneSkeleton.Connected)
    (hedges : Set.ncard { σ : Finset ι | σ ∈ K ∧ σ.card = 2 } = Nat.card ι) :
    PaperLib.AbstractSimplicialComplex.orderFreeReducedBetti K 𝔽 1 = 1 := by
  have hcomp := PaperLib.AbstractSimplicialComplex.natCard_connectedComponent_oneSkeleton_eq K 𝔽
  have hcard1 : Nat.card K.oneSkeleton.ConnectedComponent = 1 :=
    SimpleGraph.card_connectedComponent_eq_one_iff.mpr hconn
  have hb0 : PaperLib.AbstractSimplicialComplex.orderFreeReducedBetti K 𝔽 0 = 0 := by omega
  have h := K.orderFreeReducedBetti_one_add_card_of_oneDimensional 𝔽 hdim
  omega

/-- **Trees and Paths.** Any finite nonempty connected one-dimensional complex with
`|E| + 1 = |V|` has `β̃₁(K; 𝔽) = 0`. -/
theorem orderFreeReducedBetti_one_of_tree {ι : Type u}
    [Nonempty ι] [Finite ι] (K : AbstractSimplicialComplex ι)
    (𝔽 : Type v) [DivisionRing 𝔽] (hdim : ∀ σ ∈ K, σ.card ≤ 2)
    (hconn : K.oneSkeleton.Connected)
    (hedges : Set.ncard { σ : Finset ι | σ ∈ K ∧ σ.card = 2 } + 1 = Nat.card ι) :
    PaperLib.AbstractSimplicialComplex.orderFreeReducedBetti K 𝔽 1 = 0 := by
  have hcomp := PaperLib.AbstractSimplicialComplex.natCard_connectedComponent_oneSkeleton_eq K 𝔽
  have hcard1 : Nat.card K.oneSkeleton.ConnectedComponent = 1 :=
    SimpleGraph.card_connectedComponent_eq_one_iff.mpr hconn
  have hb0 : PaperLib.AbstractSimplicialComplex.orderFreeReducedBetti K 𝔽 0 = 0 := by omega
  have h := K.orderFreeReducedBetti_one_add_card_of_oneDimensional 𝔽 hdim
  omega

/-- Concrete simplex-cover witness on `Fin 3`: covering `standardSuccSimplexBoundary 1` by its
three edges `{0, 1}`, `{1, 2}`, `{0, 2}` yields a nerve with `β̃₁ = 1` and `β̃₀ = 0`. -/
theorem simplexCover_fin3_triangle_witness :
    let V : Fin 3 → Finset (Fin 3) := ![{0, 1}, {1, 2}, {0, 2}]
    let hV : ∀ i, (V i).Nonempty := fun i ↦ by fin_cases i <;> simp [V]
    (standardSuccSimplexBoundary 1).toPreAbstractSimplicialComplex =
      (⨆ i, PreAbstractSimplicialComplex.simplex (V i)) ∧
    PaperLib.AbstractSimplicialComplex.orderFreeReducedBetti
      (nerve (fun i : Fin 3 ↦ (V i : Set (Fin 3))) hV) ℝ 1 = 1 ∧
    PaperLib.AbstractSimplicialComplex.orderFreeReducedBetti
      (nerve (fun i : Fin 3 ↦ (V i : Set (Fin 3))) hV) ℝ 0 = 0 := by
  intro V hV
  have hcov : (standardSuccSimplexBoundary 1).toPreAbstractSimplicialComplex =
      ⨆ i, PreAbstractSimplicialComplex.simplex (V i) := by
    refine SetLike.ext fun σ ↦ ?_
    rw [mem_toPreAbstractSimplicialComplex, mem_standardSuccSimplexBoundary_iff,
      mem_iSup_precomplex_iff]
    constructor
    · rintro ⟨hσ, hssub⟩
      rw [Finset.ssubset_iff_subset_ne] at hssub
      have hnot : ¬∀ x : Fin 3, x ∈ σ := fun hall ↦
        hssub.2 (Finset.eq_univ_iff_forall.mpr hall)
      push Not at hnot
      obtain ⟨x, hx⟩ := hnot
      fin_cases x
      · refine ⟨1, PreAbstractSimplicialComplex.mem_simplex.mpr ⟨hσ, fun y hy ↦ ?_⟩⟩
        fin_cases y
        · exact absurd hy hx
        · simp [V]
        · simp [V]
      · refine ⟨2, PreAbstractSimplicialComplex.mem_simplex.mpr ⟨hσ, fun y hy ↦ ?_⟩⟩
        fin_cases y
        · simp [V]
        · exact absurd hy hx
        · simp [V]
      · refine ⟨0, PreAbstractSimplicialComplex.mem_simplex.mpr ⟨hσ, fun y hy ↦ ?_⟩⟩
        fin_cases y
        · simp [V]
        · simp [V]
        · exact absurd hy hx
    · rintro ⟨i, hi⟩
      rw [PreAbstractSimplicialComplex.mem_simplex] at hi
      refine ⟨hi.1, (Finset.ssubset_iff_subset_ne).mpr ⟨Finset.subset_univ _, fun huniv ↦ ?_⟩⟩
      fin_cases i
      · have h2 : (2 : Fin 3) ∈ V 0 := hi.2 (huniv ▸ Finset.mem_univ 2); simp [V] at h2
      · have h0 : (0 : Fin 3) ∈ V 1 := hi.2 (huniv ▸ Finset.mem_univ 0); simp [V] at h0
      · have h1 : (1 : Fin 3) ∈ V 2 := hi.2 (huniv ▸ Finset.mem_univ 1); simp [V] at h1
  refine ⟨hcov, ?_, ?_⟩
  · rw [← simplexCover_orderFreeReducedBetti_eq (standardSuccSimplexBoundary 1) V hV hcov 1]
    exact
      PaperLib.AbstractSimplicialComplex.orderFreeReducedBetti_standardSuccSimplexBoundary_one_one
        ℝ
  · rw [← simplexCover_orderFreeReducedBetti_eq (standardSuccSimplexBoundary 1) V hV hcov 0]
    exact
      PaperLib.AbstractSimplicialComplex.orderFreeReducedBetti_standardSuccSimplexBoundary_one_zero
        ℝ

end OneDimensionalBetti

end AbstractSimplicialComplex

end
