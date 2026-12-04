module

public import PaperLib.Topology.Constructions.DoubleAlong
public import PaperLib.Topology.Homeomorph.CompactOpen
public import Mathlib.Topology.FiberBundle.IsHomeomorphicTrivialBundle
public import Mathlib.Topology.UnitInterval
public import TauCeti.Topology.FiberBundle.Associated.Map
public import TauCeti.Topology.FiberBundle.Associated.Principal
public import TauCeti.Topology.FiberBundle.Associated.Prod
public import TauCeti.Topology.FiberBundle.Associated.Pullback

import Mathlib.Algebra.Group.Action.Defs
import Mathlib.Algebra.Group.Opposite
import Mathlib.Algebra.Group.Units.Defs
import Mathlib.Analysis.Complex.Circle
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Set.Basic
import Mathlib.Data.Set.Image
import Mathlib.Data.Set.Insert
import Mathlib.Data.Set.Lattice.Bounded
import Mathlib.Data.Set.Lattice.Disjoint
import Mathlib.Data.Set.Lattice.Image
import Mathlib.Data.Set.Lattice.Indexed
import Mathlib.Data.Set.Lattice.Order
import Mathlib.GroupTheory.GroupAction.Basic
import Mathlib.GroupTheory.GroupAction.Hom
import Mathlib.Logic.Equiv.Defs
import Mathlib.Order.Directed
import Mathlib.Tactic.NormNum
import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Topology.Algebra.MulAction
import Mathlib.Topology.Basic
import Mathlib.Topology.CompactOpen
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Compactness.LocallyCompact
import Mathlib.Topology.Connected.Basic
import Mathlib.Topology.Connected.PathConnected
import Mathlib.Topology.Constructions.SumProd
import Mathlib.Topology.ContinuousMap.Basic
import Mathlib.Topology.FiberBundle.Basic
import Mathlib.Topology.FiberBundle.Constructions
import Mathlib.Topology.FiberBundle.Trivialization
import Mathlib.Topology.Homeomorph.Defs
import Mathlib.Topology.Maps.Basic
import Mathlib.Topology.Separation.Basic
import Mathlib.Topology.Separation.Hausdorff
import TauCeti.Topology.Constructions.DoubleAlong.Basic
import TauCeti.Topology.Constructions.DoubleAlong.Separation
import TauCeti.Topology.Continuum
import TauCeti.Topology.FiberBundle.Associated.Basic
import TauCeti.Topology.FiberBundle.Principal.Basic
import TauCeti.Topology.FiberBundle.Prod
import TauCeti.Topology.FiberBundle.Pullback
import TauCeti.Topology.FiberBundle.Trivialization
import TauCeti.Topology.Homeomorph.Congr

/-!
# Continuum, Compact-Open, and Associated-Bundle Pullback Interoperability for Topological Doubles

This module relates topological doubles (`TauCeti.DoubleAlong`), continuum preservation and
directed intersections (`TauCeti.isConnected_iInter_of_directed`), compact-open topologies on
homeomorphism spaces (`PaperLib.Topology.Homeomorph.CompactOpen`), and associated-bundle
pullbacks (`TauCeti.AssociatedBundle.pullbackHomeomorph`).

## Main declarations

- **Continuum and directed intersections**: `doubleAlong_compactConnected_univ`,
  `doubleAlong_compactConnected_continuum`, `doubleAlong_union_pair_compactConnected`, and
  `doubleAlong_iInter_compactConnected_of_directed`.
- **Compact-open and Arens coincidence**: `doubleAlong_swap_symm`,
  `doubleAlong_mapHomeomorph_trans`, `doubleAlong_bilateralCompactOpen_eq_forwardCompactOpen`,
  and `doubleAlong_isTopologicalGroup_forwardCompactOpen`.
- **Associated-bundle pullbacks and naturality**: `associatedBundle_pullbackHomeomorph_toContMap`,
  `pullbackFiberwiseHomeomorph`, `pullbackProdCommHomeomorph`, `pullbackAssociatedMapHomeomorph`,
  `pullbackHomeomorph_natural_homeomorph`, `pullbackHomeomorph_natural_prodHomeomorph`, and
  `pullbackHomeomorph_natural_assocHomeomorph`.
- **Trivial bundles, swap lift, and interval boundary**: `associatedBundleTrivialHomeomorph`,
  `pullbackTrivialAssociatedHomeomorph`, `doubleAlongFoldTrivialPullbackHomeomorph`,
  `doubleAlongFoldPullbackSwapLift`, `doubleAlongAssociatedBundleSwapLift`, `intervalBoundary`,
  and `intervalMidpoint`.
-/

public section

open Bundle MulOpposite Set Topology

universe u v w

namespace PaperLib.Topology.DoubleBundle

/-! ### 1. Continuum preservation, Hausdorffness, and directed intersections on `DoubleAlong` -/

section DoubleAlongContinuum

variable {X : Type u} [TopologicalSpace X]

/-- Doubling a compact connected space `X` along a nonempty subset `A` produces a compact
connected space with nonempty compact connected universe. -/
theorem doubleAlong_compactConnected_univ [CompactSpace X] [ConnectedSpace X] {A : Set X}
    (hA_ne : A.Nonempty) :
    CompactSpace (TauCeti.DoubleAlong A) ∧ ConnectedSpace (TauCeti.DoubleAlong A) ∧
      (Set.univ : Set (TauCeti.DoubleAlong A)).Nonempty ∧
      IsCompact (Set.univ : Set (TauCeti.DoubleAlong A)) ∧
      IsConnected (Set.univ : Set (TauCeti.DoubleAlong A)) := by
  have hconn := PaperLib.DoubleAlong.connectedSpace_iff.mpr hA_ne
  exact ⟨inferInstance, hconn, Set.univ_nonempty, isCompact_univ, isConnected_univ⟩

/-- Sharp characterization of when the universe of `TauCeti.DoubleAlong A` over a compact
connected space `X` is nonempty, compact, and connected. -/
theorem doubleAlong_compactConnected_univ_iff [CompactSpace X] [ConnectedSpace X] {A : Set X} :
    ((Set.univ : Set (TauCeti.DoubleAlong A)).Nonempty ∧
        IsCompact (Set.univ : Set (TauCeti.DoubleAlong A)) ∧
        IsConnected (Set.univ : Set (TauCeti.DoubleAlong A))) ↔ A.Nonempty :=
  ⟨fun ⟨_, _, hconn⟩ ↦
      PaperLib.DoubleAlong.connectedSpace_iff.mp (connectedSpace_iff_univ.mpr hconn),
    fun hne ↦ (doubleAlong_compactConnected_univ hne).2.2⟩

/-- Doubling a compact connected Hausdorff space `X` along a closed nonempty subset `A` yields a
compact connected Hausdorff continuum in which both sheet inclusions `inl A` and `inr A` are
closed embeddings. -/
theorem doubleAlong_compactConnected_continuum [CompactSpace X] [ConnectedSpace X] [T2Space X]
    {A : Set X} (hA_closed : IsClosed A) (hA_ne : A.Nonempty) :
    CompactSpace (TauCeti.DoubleAlong A) ∧ ConnectedSpace (TauCeti.DoubleAlong A) ∧
      T2Space (TauCeti.DoubleAlong A) ∧ (Set.univ : Set (TauCeti.DoubleAlong A)).Nonempty ∧
      IsCompact (Set.univ : Set (TauCeti.DoubleAlong A)) ∧
      IsConnected (Set.univ : Set (TauCeti.DoubleAlong A)) ∧
      IsClosedEmbedding (TauCeti.DoubleAlong.inl A) ∧
      IsClosedEmbedding (TauCeti.DoubleAlong.inr A) := by
  rcases doubleAlong_compactConnected_univ hA_ne with ⟨hcomp, hconn, hne, hkc, hcu⟩
  exact ⟨hcomp, hconn, TauCeti.DoubleAlong.t2Space A hA_closed, hne, hkc, hcu,
    TauCeti.DoubleAlong.isClosedEmbedding_inl A hA_closed,
    TauCeti.DoubleAlong.isClosedEmbedding_inr A hA_closed⟩

/-- Sharp characterization of when `TauCeti.DoubleAlong A` over a compact connected Hausdorff
space is a Hausdorff continuum: precisely when `A` is closed and nonempty. -/
theorem doubleAlong_compactConnected_continuum_iff [CompactSpace X] [ConnectedSpace X] [T2Space X]
    {A : Set X} :
    ((Set.univ : Set (TauCeti.DoubleAlong A)).Nonempty ∧
        IsCompact (Set.univ : Set (TauCeti.DoubleAlong A)) ∧
        IsConnected (Set.univ : Set (TauCeti.DoubleAlong A)) ∧
        T2Space (TauCeti.DoubleAlong A)) ↔ IsClosed A ∧ A.Nonempty :=
  ⟨fun ⟨hne, hkc, hcu, ht2⟩ ↦ ⟨((TauCeti.DoubleAlong.t2Space_iff A).mp ht2).2,
      doubleAlong_compactConnected_univ_iff.mp ⟨hne, hkc, hcu⟩⟩,
    fun ⟨hclosed, hne⟩ ↦ by
      rcases doubleAlong_compactConnected_univ hne with ⟨_, _, hu, hkc, hcu⟩
      exact ⟨hu, hkc, hcu, TauCeti.DoubleAlong.t2Space A hclosed⟩⟩

/-- The image of a nonempty compact connected subset `K ⊆ X` in the left sheet of
`TauCeti.DoubleAlong A` is nonempty, compact, and connected. -/
theorem doubleAlong_inl_compactConnected {A K : Set X}
    (hK : K.Nonempty ∧ IsCompact K ∧ IsConnected K) :
    (TauCeti.DoubleAlong.inl A '' K).Nonempty ∧ IsCompact (TauCeti.DoubleAlong.inl A '' K) ∧
      IsConnected (TauCeti.DoubleAlong.inl A '' K) :=
  ⟨hK.1.image _, hK.2.1.image (TauCeti.DoubleAlong.inl A).continuous,
    hK.2.2.image _ (TauCeti.DoubleAlong.inl A).continuous.continuousOn⟩

/-- The image of a nonempty compact connected subset `K ⊆ X` in the right sheet of
`TauCeti.DoubleAlong A` is nonempty, compact, and connected. -/
theorem doubleAlong_inr_compactConnected {A K : Set X}
    (hK : K.Nonempty ∧ IsCompact K ∧ IsConnected K) :
    (TauCeti.DoubleAlong.inr A '' K).Nonempty ∧ IsCompact (TauCeti.DoubleAlong.inr A '' K) ∧
      IsConnected (TauCeti.DoubleAlong.inr A '' K) :=
  ⟨hK.1.image _, hK.2.1.image (TauCeti.DoubleAlong.inr A).continuous,
    hK.2.2.image _ (TauCeti.DoubleAlong.inr A).continuous.continuousOn⟩

/-- If two nonempty compact connected subsets `K₁, K₂ ⊆ X` share a point in `A`, then the union
of their left and right sheet images is nonempty, compact, and connected in `DoubleAlong A`. -/
theorem doubleAlong_union_pair_compactConnected {A K₁ K₂ : Set X}
    (hK₁ : K₁.Nonempty ∧ IsCompact K₁ ∧ IsConnected K₁)
    (hK₂ : K₂.Nonempty ∧ IsCompact K₂ ∧ IsConnected K₂)
    (hmeet : (K₁ ∩ K₂ ∩ A).Nonempty) :
    (TauCeti.DoubleAlong.inl A '' K₁ ∪ TauCeti.DoubleAlong.inr A '' K₂).Nonempty ∧
      IsCompact (TauCeti.DoubleAlong.inl A '' K₁ ∪ TauCeti.DoubleAlong.inr A '' K₂) ∧
      IsConnected (TauCeti.DoubleAlong.inl A '' K₁ ∪ TauCeti.DoubleAlong.inr A '' K₂) := by
  have hl := doubleAlong_inl_compactConnected (A := A) hK₁
  have hr := doubleAlong_inr_compactConnected (A := A) hK₂
  rcases hmeet with ⟨a, ⟨ha₁, ha₂⟩, haA⟩
  have hmem_l : TauCeti.DoubleAlong.inl A a ∈ TauCeti.DoubleAlong.inl A '' K₁ := ⟨a, ha₁, rfl⟩
  have hmem_r : TauCeti.DoubleAlong.inl A a ∈ TauCeti.DoubleAlong.inr A '' K₂ :=
    ⟨a, ha₂, (TauCeti.DoubleAlong.inl_coe_eq_inr A ⟨a, haA⟩).symm⟩
  exact ⟨hl.1.inl, hl.2.1.union hr.2.1, ⟨TauCeti.DoubleAlong.inl A a, Or.inl hmem_l⟩,
    hl.2.2.isPreconnected.union (TauCeti.DoubleAlong.inl A a) hmem_l hmem_r hr.2.2.isPreconnected⟩

/-- The doubled image `inl A '' K ∪ inr A '' K` of any nonempty compact connected subset `K ⊆ X`
meeting `A` is nonempty, compact, and connected in `TauCeti.DoubleAlong A`. -/
theorem doubleAlong_union_compactConnected {A K : Set X}
    (hK : K.Nonempty ∧ IsCompact K ∧ IsConnected K) (hKA : (K ∩ A).Nonempty) :
    (TauCeti.DoubleAlong.inl A '' K ∪ TauCeti.DoubleAlong.inr A '' K).Nonempty ∧
      IsCompact (TauCeti.DoubleAlong.inl A '' K ∪ TauCeti.DoubleAlong.inr A '' K) ∧
      IsConnected (TauCeti.DoubleAlong.inl A '' K ∪ TauCeti.DoubleAlong.inr A '' K) :=
  doubleAlong_union_pair_compactConnected hK hK (by simpa only [Set.inter_self] using hKA)

/-- In the Hausdorff double `TauCeti.DoubleAlong A` of a Hausdorff space `X` along a closed
subset `A`, the intersection of a downward-directed nonempty family of compact connected nonempty
subsets is again nonempty, compact, and connected. -/
theorem doubleAlong_iInter_compactConnected_of_directed [T2Space X] {A : Set X} (hA : IsClosed A)
    {ι : Type*} [Nonempty ι] {C : ι → Set (TauCeti.DoubleAlong A)}
    (hC : ∀ i, (C i).Nonempty ∧ IsCompact (C i) ∧ IsConnected (C i))
    (hdir : Directed (· ⊇ ·) C) :
    (⋂ i, C i).Nonempty ∧ IsCompact (⋂ i, C i) ∧ IsConnected (⋂ i, C i) := by
  have : T2Space (TauCeti.DoubleAlong A) := TauCeti.DoubleAlong.t2Space A hA
  have hconn : IsConnected (⋂ i, C i) := TauCeti.isConnected_iInter_of_directed hdir
    (fun i ↦ (hC i).1) (fun i ↦ (hC i).2.1) (fun i ↦ (hC i).2.2.isPreconnected)
  exact ⟨hconn.nonempty, (hC (Classical.arbitrary ι)).2.1.of_isClosed_subset
    (isClosed_iInter fun i ↦ (hC i).2.1.isClosed) (Set.iInter_subset C _), hconn⟩

end DoubleAlongContinuum

/-! ### 2. Compact-open identities and Arens coincidence on `TauCeti.DoubleAlong` -/

section DoubleAlongCompactOpen

variable {X : Type u} {Y : Type v} {Z : Type w}
  [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

/-- The sheet-swapping involution `TauCeti.DoubleAlong.swap A` is its own inverse. -/
@[scoped simp]
theorem doubleAlong_swap_symm (A : Set X) :
    (TauCeti.DoubleAlong.swap A).symm = TauCeti.DoubleAlong.swap A := by
  ext z
  exact (TauCeti.DoubleAlong.swap A).symm_apply_eq.mpr (TauCeti.DoubleAlong.swap_swap A z).symm

/-- Composing `TauCeti.DoubleAlong.swap A` with itself yields `Homeomorph.refl`. -/
@[scoped simp]
theorem doubleAlong_swap_trans_swap (A : Set X) :
    (TauCeti.DoubleAlong.swap A).trans (TauCeti.DoubleAlong.swap A) =
      Homeomorph.refl (TauCeti.DoubleAlong A) := by
  ext z; exact TauCeti.DoubleAlong.swap_swap A z

/-- In `C(DoubleAlong A, DoubleAlong A)`, the underlying continuous map of `DoubleAlong.swap A`
squares to the identity map via `Homeomorph.toContinuousMap_trans`. -/
@[scoped simp]
theorem doubleAlong_swap_toContinuousMap_comp_self (A : Set X) :
    (TauCeti.DoubleAlong.swap A).toContinuousMap.comp
        (TauCeti.DoubleAlong.swap A).toContinuousMap =
      ContinuousMap.id (TauCeti.DoubleAlong A) := by
  rw [← Homeomorph.toContinuousMap_trans, doubleAlong_swap_trans_swap,
    Homeomorph.toContinuousMap_refl]

/-- The bilateral compact-open image of `TauCeti.DoubleAlong.swap A` lies in
`Homeomorph.mutualInverseSet`. -/
theorem doubleAlong_swap_bilateralEmbedding_mem_mutualInverseSet (A : Set X) :
    Homeomorph.bilateralEmbedding (TauCeti.DoubleAlong.swap A) ∈
      Homeomorph.mutualInverseSet (TauCeti.DoubleAlong A) (TauCeti.DoubleAlong A) := by
  rw [Homeomorph.mem_mutualInverseSet_iff]
  simp only [Homeomorph.bilateralEmbedding_fst, Homeomorph.bilateralEmbedding_snd,
    doubleAlong_swap_symm, doubleAlong_swap_toContinuousMap_comp_self, and_self]

/-- Functoriality of `PaperLib.DoubleAlong.mapHomeomorph` under `Homeomorph.trans`. -/
theorem doubleAlong_mapHomeomorph_trans (A : Set X) (B : Set Y) (C : Set Z)
    (e₁ : X ≃ₜ Y) (e₂ : Y ≃ₜ Z) (he₁ : e₁ '' A = B) (he₂ : e₂ '' B = C) :
    (PaperLib.DoubleAlong.mapHomeomorph A B e₁ he₁).trans
        (PaperLib.DoubleAlong.mapHomeomorph B C e₂ he₂) =
      PaperLib.DoubleAlong.mapHomeomorph A C (e₁.trans e₂)
        (by rw [← he₂, ← he₁, Set.image_image]; rfl) := by
  refine Homeomorph.ext fun z ↦ ?_
  refine TauCeti.DoubleAlong.induction_on A z (fun x ↦ ?_) (fun x ↦ ?_) <;> simp

/-- Compact-open functoriality of `PaperLib.DoubleAlong.mapHomeomorph`. -/
theorem doubleAlong_mapHomeomorph_toContinuousMap_trans (A : Set X) (B : Set Y) (C : Set Z)
    (e₁ : X ≃ₜ Y) (e₂ : Y ≃ₜ Z) (he₁ : e₁ '' A = B) (he₂ : e₂ '' B = C) :
    (PaperLib.DoubleAlong.mapHomeomorph A C (e₁.trans e₂)
        (by rw [← he₂, ← he₁, Set.image_image]; rfl)).toContinuousMap =
      (PaperLib.DoubleAlong.mapHomeomorph B C e₂ he₂).toContinuousMap.comp
        (PaperLib.DoubleAlong.mapHomeomorph A B e₁ he₁).toContinuousMap := by
  rw [← doubleAlong_mapHomeomorph_trans A B C e₁ e₂ he₁ he₂, Homeomorph.toContinuousMap_trans]

/-- Left mutual-inverse identity in `C(DoubleAlong A, DoubleAlong A)` for
`PaperLib.DoubleAlong.mapHomeomorph`. -/
theorem doubleAlong_mapHomeomorph_symm_toContinuousMap_comp (A : Set X) (B : Set Y)
    (e : X ≃ₜ Y) (he : e '' A = B) :
    (PaperLib.DoubleAlong.mapHomeomorph A B e he).symm.toContinuousMap.comp
        (PaperLib.DoubleAlong.mapHomeomorph A B e he).toContinuousMap =
      ContinuousMap.id (TauCeti.DoubleAlong A) := by
  rw [← Homeomorph.toContinuousMap_trans, Homeomorph.self_trans_symm,
    Homeomorph.toContinuousMap_refl]

/-- Right mutual-inverse identity in `C(DoubleAlong B, DoubleAlong B)` for
`PaperLib.DoubleAlong.mapHomeomorph`. -/
theorem doubleAlong_mapHomeomorph_toContinuousMap_comp_symm (A : Set X) (B : Set Y)
    (e : X ≃ₜ Y) (he : e '' A = B) :
    (PaperLib.DoubleAlong.mapHomeomorph A B e he).toContinuousMap.comp
        (PaperLib.DoubleAlong.mapHomeomorph A B e he).symm.toContinuousMap =
      ContinuousMap.id (TauCeti.DoubleAlong B) := by
  rw [← Homeomorph.toContinuousMap_trans, Homeomorph.symm_trans_self,
    Homeomorph.toContinuousMap_refl]

/-- Equivariance of `PaperLib.DoubleAlong.mapHomeomorph` with respect to `swap` expressed in
`C(DoubleAlong A, DoubleAlong B)`. -/
theorem doubleAlong_mapHomeomorph_swap_comm_toContinuousMap (A : Set X) (B : Set Y)
    (e : X ≃ₜ Y) (he : e '' A = B) :
    (TauCeti.DoubleAlong.swap B).toContinuousMap.comp
        (PaperLib.DoubleAlong.mapHomeomorph A B e he).toContinuousMap =
      (PaperLib.DoubleAlong.mapHomeomorph A B e he).toContinuousMap.comp
        (TauCeti.DoubleAlong.swap A).toContinuousMap := by
  refine ContinuousMap.ext fun z ↦ ?_
  simp only [ContinuousMap.comp_apply, Homeomorph.toContinuousMap_apply]
  exact PaperLib.DoubleAlong.swap_mapHomeomorph A B e he z

/-- Conjugating `TauCeti.DoubleAlong.swap A` by `mapHomeomorph A B e he` via
`Homeomorph.homeoCongr` yields `TauCeti.DoubleAlong.swap B`. -/
theorem doubleAlong_homeoCongr_mapHomeomorph_swap (A : Set X) (B : Set Y)
    (e : X ≃ₜ Y) (he : e '' A = B) :
    Homeomorph.homeoCongr (PaperLib.DoubleAlong.mapHomeomorph A B e he)
        (TauCeti.DoubleAlong.swap A) = TauCeti.DoubleAlong.swap B := by
  refine Homeomorph.ext fun w ↦ ?_
  refine TauCeti.DoubleAlong.induction_on B w (fun y ↦ ?_) (fun y ↦ ?_) <;>
    simp [Homeomorph.homeoCongr_apply_apply]

/-- Arens's coincidence theorem on topological doubles: when `X` is compact Hausdorff and `A` is
closed, the bilateral and forward compact-open topologies on
`TauCeti.DoubleAlong A ≃ₜ TauCeti.DoubleAlong A` coincide. -/
theorem doubleAlong_bilateralCompactOpen_eq_forwardCompactOpen [CompactSpace X] [T2Space X]
    {A : Set X} (hA : IsClosed A) :
    (Homeomorph.bilateralCompactOpen :
        TopologicalSpace (TauCeti.DoubleAlong A ≃ₜ TauCeti.DoubleAlong A)) =
      Homeomorph.forwardCompactOpen := by
  have : T2Space (TauCeti.DoubleAlong A) := TauCeti.DoubleAlong.t2Space A hA
  exact Homeomorph.bilateralCompactOpen_eq_forwardCompactOpen_of_compact_t2

/-- Arens's coincidence theorem from a compact double `TauCeti.DoubleAlong A` into any Hausdorff
codomain `Y`. -/
theorem doubleAlong_bilateralCompactOpen_eq_forwardCompactOpen_to [CompactSpace X] [T2Space Y]
    {A : Set X} :
    (Homeomorph.bilateralCompactOpen : TopologicalSpace (TauCeti.DoubleAlong A ≃ₜ Y)) =
      Homeomorph.forwardCompactOpen :=
  Homeomorph.bilateralCompactOpen_eq_forwardCompactOpen_of_compact_t2

/-- For compact Hausdorff `X` and closed `A`, the homeomorphism group of `TauCeti.DoubleAlong A`
equipped with `Homeomorph.forwardCompactOpen` is a topological group. -/
theorem doubleAlong_isTopologicalGroup_forwardCompactOpen [CompactSpace X] [T2Space X]
    {A : Set X} (hA : IsClosed A) :
    @IsTopologicalGroup (TauCeti.DoubleAlong A ≃ₜ TauCeti.DoubleAlong A)
      Homeomorph.forwardCompactOpen _ := by
  have : T2Space (TauCeti.DoubleAlong A) := TauCeti.DoubleAlong.t2Space A hA
  exact Homeomorph.isTopologicalGroup_forwardCompactOpen_of_compact_t2

/-- For compact Hausdorff `X` and closed `A`, the bilateral embedding of
`TauCeti.DoubleAlong A ≃ₜ TauCeti.DoubleAlong A` into the product of compact-open spaces is a
closed embedding. -/
theorem doubleAlong_isClosedEmbedding_bilateralEmbedding [CompactSpace X] [T2Space X]
    {A : Set X} (hA : IsClosed A) :
    IsClosedEmbedding
      (Homeomorph.bilateralEmbedding :
        (TauCeti.DoubleAlong A ≃ₜ TauCeti.DoubleAlong A) →
          C(TauCeti.DoubleAlong A, TauCeti.DoubleAlong A) ×
            C(TauCeti.DoubleAlong A, TauCeti.DoubleAlong A)) := by
  have : T2Space (TauCeti.DoubleAlong A) := TauCeti.DoubleAlong.t2Space A hA
  have : LocallyCompactPair (TauCeti.DoubleAlong A) (TauCeti.DoubleAlong A) := inferInstance
  exact Homeomorph.isClosedEmbedding_bilateralEmbedding

end DoubleAlongCompactOpen

/-! ### 3. Associated-bundle pullback homeomorphism and compact-open bridge -/

section AssociatedPullbackCompactOpen

variable {G B B' F : Type*} [TopologicalSpace B] [TopologicalSpace B']
  [Group G] [TopologicalSpace G] {P : B → Type*}
  [TopologicalSpace (TotalSpace G P)] [∀ b, TopologicalSpace (P b)]
  [FiberBundle G P] [∀ b, Nonempty (P b)]
  [∀ b, MulAction Gᵐᵒᵖ (P b)] [TauCeti.PrincipalBundle G P]
  [TopologicalSpace F] [MulAction G F] [ContinuousSMul G F]
  {K : Type*} [FunLike K B' B] [ContinuousMapClass K B' B]

/-- Evaluating `(TauCeti.AssociatedBundle.pullbackHomeomorph f).toContinuousMap` acts fiberwise
by `TauCeti.AssociatedBundle.pullbackEquiv f`. -/
theorem pullbackHomeomorph_toContinuousMap_apply (f : K)
    (z : TotalSpace F (TauCeti.AssociatedBundle G ((f : B' → B) *ᵖ P) F)) :
    (TauCeti.AssociatedBundle.pullbackHomeomorph (G := G) (P := P) (F := F) f).toContinuousMap z =
      ⟨z.proj, TauCeti.AssociatedBundle.pullbackEquiv f z.proj z.2⟩ := by
  rw [Homeomorph.toContinuousMap_apply]; exact TauCeti.AssociatedBundle.pullbackHomeomorph_apply f z

/-- Evaluating `(TauCeti.AssociatedBundle.pullbackHomeomorph f).symm.toContinuousMap` acts
fiberwise by `(TauCeti.AssociatedBundle.pullbackEquiv f).symm`. -/
theorem pullbackHomeomorph_symm_toContinuousMap_apply (f : K)
    (z : TotalSpace F ((f : B' → B) *ᵖ (TauCeti.AssociatedBundle G P F))) :
    (TauCeti.AssociatedBundle.pullbackHomeomorph
        (G := G) (P := P) (F := F) f).symm.toContinuousMap z =
      ⟨z.proj, (TauCeti.AssociatedBundle.pullbackEquiv f z.proj).symm z.2⟩ := by
  rw [Homeomorph.toContinuousMap_apply]
  exact TauCeti.AssociatedBundle.pullbackHomeomorph_symm_apply f z

/-- On associated classes, `(pullbackHomeomorph f).toContinuousMap` preserves `[p, v]`. -/
theorem pullbackHomeomorph_toContinuousMap_mk (f : K) (x : B') (p : P (f x)) (v : F) :
    (TauCeti.AssociatedBundle.pullbackHomeomorph (G := G) (P := P) (F := F) f).toContinuousMap
        ⟨x, TauCeti.AssociatedBundle.mk G (P := (f : B' → B) *ᵖ P) p v⟩ =
      ⟨x, TauCeti.AssociatedBundle.mk G (P := P) (F := F) p v⟩ := by
  rw [Homeomorph.toContinuousMap_apply]
  exact TauCeti.AssociatedBundle.pullbackHomeomorph_mk f x p v

/-- On associated classes, `(pullbackHomeomorph f).symm.toContinuousMap` preserves `[p, v]`. -/
theorem pullbackHomeomorph_symm_toContinuousMap_mk (f : K) (x : B') (p : P (f x)) (v : F) :
    (TauCeti.AssociatedBundle.pullbackHomeomorph
        (G := G) (P := P) (F := F) f).symm.toContinuousMap
        ⟨x, TauCeti.AssociatedBundle.mk G (P := P) (F := F) p v⟩ =
      ⟨x, TauCeti.AssociatedBundle.mk G (P := (f : B' → B) *ᵖ P) p v⟩ := by
  rw [Homeomorph.toContinuousMap_apply]
  exact TauCeti.AssociatedBundle.pullbackHomeomorph_symm_mk f x p v

/-- `(pullbackHomeomorph f).toContinuousMap` preserves the bundle projection. -/
theorem pullbackHomeomorph_toContinuousMap_proj (f : K)
    (z : TotalSpace F (TauCeti.AssociatedBundle G ((f : B' → B) *ᵖ P) F)) :
    ((TauCeti.AssociatedBundle.pullbackHomeomorph
        (G := G) (P := P) (F := F) f).toContinuousMap z).proj = z.proj := by
  rw [Homeomorph.toContinuousMap_apply]; exact TauCeti.AssociatedBundle.pullbackHomeomorph_proj f z

/-- `(pullbackHomeomorph f).symm.toContinuousMap` preserves the bundle projection. -/
theorem pullbackHomeomorph_symm_toContinuousMap_proj (f : K)
    (z : TotalSpace F ((f : B' → B) *ᵖ (TauCeti.AssociatedBundle G P F))) :
    ((TauCeti.AssociatedBundle.pullbackHomeomorph
        (G := G) (P := P) (F := F) f).symm.toContinuousMap z).proj = z.proj := by
  rw [Homeomorph.toContinuousMap_apply]
  exact TauCeti.AssociatedBundle.pullbackHomeomorph_symm_proj f z

/-- Left mutual-inverse identity for `TauCeti.AssociatedBundle.pullbackHomeomorph` in `C(_, _)`. -/
@[scoped simp]
theorem pullbackHomeomorph_symm_toContinuousMap_comp (f : K) :
    (TauCeti.AssociatedBundle.pullbackHomeomorph
        (G := G) (P := P) (F := F) f).symm.toContinuousMap.comp
        (TauCeti.AssociatedBundle.pullbackHomeomorph (G := G) (P := P) (F := F) f).toContinuousMap =
      ContinuousMap.id (TotalSpace F (TauCeti.AssociatedBundle G ((f : B' → B) *ᵖ P) F)) := by
  rw [← Homeomorph.toContinuousMap_trans, Homeomorph.self_trans_symm,
    Homeomorph.toContinuousMap_refl]

/-- Right mutual-inverse identity for `TauCeti.AssociatedBundle.pullbackHomeomorph` in `C(_, _)`. -/
@[scoped simp]
theorem pullbackHomeomorph_toContinuousMap_comp_symm (f : K) :
    (TauCeti.AssociatedBundle.pullbackHomeomorph (G := G) (P := P) (F := F) f).toContinuousMap.comp
        (TauCeti.AssociatedBundle.pullbackHomeomorph
          (G := G) (P := P) (F := F) f).symm.toContinuousMap =
      ContinuousMap.id (TotalSpace F ((f : B' → B) *ᵖ (TauCeti.AssociatedBundle G P F))) := by
  rw [← Homeomorph.toContinuousMap_trans, Homeomorph.symm_trans_self,
    Homeomorph.toContinuousMap_refl]

/-- Combined mutual-inverse composition, pointwise evaluation via `pullbackEquiv` and
`AssociatedBundle.mk`, and base-projection identities for
`(TauCeti.AssociatedBundle.pullbackHomeomorph f).toContinuousMap`. -/
theorem associatedBundle_pullbackHomeomorph_toContMap (f : K) :
    (TauCeti.AssociatedBundle.pullbackHomeomorph
        (G := G) (P := P) (F := F) f).symm.toContinuousMap.comp
        (TauCeti.AssociatedBundle.pullbackHomeomorph (G := G) (P := P) (F := F) f).toContinuousMap =
      ContinuousMap.id (TotalSpace F (TauCeti.AssociatedBundle G ((f : B' → B) *ᵖ P) F)) ∧
    (TauCeti.AssociatedBundle.pullbackHomeomorph (G := G) (P := P) (F := F) f).toContinuousMap.comp
        (TauCeti.AssociatedBundle.pullbackHomeomorph
          (G := G) (P := P) (F := F) f).symm.toContinuousMap =
      ContinuousMap.id (TotalSpace F ((f : B' → B) *ᵖ (TauCeti.AssociatedBundle G P F))) ∧
    (∀ z,
      (TauCeti.AssociatedBundle.pullbackHomeomorph (G := G) (P := P) (F := F) f).toContinuousMap z =
        ⟨z.proj, TauCeti.AssociatedBundle.pullbackEquiv f z.proj z.2⟩) ∧
    (∀ (x : B') (p : P (f x)) (v : F),
      (TauCeti.AssociatedBundle.pullbackHomeomorph (G := G) (P := P) (F := F) f).toContinuousMap
          ⟨x, TauCeti.AssociatedBundle.mk G (P := (f : B' → B) *ᵖ P) p v⟩ =
        ⟨x, TauCeti.AssociatedBundle.mk G (P := P) (F := F) p v⟩) ∧
    (∀ z,
      ((TauCeti.AssociatedBundle.pullbackHomeomorph
          (G := G) (P := P) (F := F) f).toContinuousMap z).proj = z.proj) :=
  ⟨pullbackHomeomorph_symm_toContinuousMap_comp f, pullbackHomeomorph_toContinuousMap_comp_symm f,
    pullbackHomeomorph_toContinuousMap_apply f, pullbackHomeomorph_toContinuousMap_mk f,
    pullbackHomeomorph_toContinuousMap_proj f⟩

/-- The bilateral compact-open image of `TauCeti.AssociatedBundle.pullbackHomeomorph f` lies in
`Homeomorph.mutualInverseSet`. -/
theorem pullbackHomeomorph_bilateralEmbedding_mem_mutualInverseSet (f : K) :
    Homeomorph.bilateralEmbedding
        (TauCeti.AssociatedBundle.pullbackHomeomorph (G := G) (P := P) (F := F) f) ∈
      Homeomorph.mutualInverseSet
        (TotalSpace F (TauCeti.AssociatedBundle G ((f : B' → B) *ᵖ P) F))
        (TotalSpace F ((f : B' → B) *ᵖ (TauCeti.AssociatedBundle G P F))) := by
  rw [Homeomorph.mem_mutualInverseSet_iff]
  simp only [Homeomorph.bilateralEmbedding_fst, Homeomorph.bilateralEmbedding_snd]
  exact ⟨pullbackHomeomorph_symm_toContinuousMap_comp (G := G) (P := P) (F := F) f,
    pullbackHomeomorph_toContinuousMap_comp_symm (G := G) (P := P) (F := F) f⟩

end AssociatedPullbackCompactOpen

/-! ### 4. Naturality with `homeomorph`, `prodHomeomorph`, and `assocHomeomorph` -/

section PullbackNaturality

variable {B B' : Type*} [TopologicalSpace B']

/-- Pullback of a fiberwise bundle homeomorphism `e : TotalSpace F E ≃ₜ TotalSpace F' E'` along
a base map `f : B' → B`. -/
def pullbackFiberwiseHomeomorph {F F' : Type*} {E : B → Type*} {E' : B → Type*}
    [TopologicalSpace (TotalSpace F E)] [TopologicalSpace (TotalSpace F' E')]
    (f : B' → B) (φ : ∀ b, E b ≃ E' b) (e : TotalSpace F E ≃ₜ TotalSpace F' E')
    (he : ∀ b v, e ⟨b, v⟩ = ⟨b, φ b v⟩)
    (he_symm : ∀ b v, e.symm ⟨b, v⟩ = ⟨b, (φ b).symm v⟩) :
    TotalSpace F (f *ᵖ E) ≃ₜ TotalSpace F' (f *ᵖ E') where
  toFun z := ⟨z.proj, φ (f z.proj) z.2⟩
  invFun z := ⟨z.proj, (φ (f z.proj)).symm z.2⟩
  left_inv z := congrArg (TotalSpace.mk z.proj) ((φ (f z.proj)).symm_apply_apply z.2)
  right_inv z := congrArg (TotalSpace.mk z.proj) ((φ (f z.proj)).apply_symm_apply z.2)
  continuous_toFun := by
    rw [Bundle.Pullback.continuous_iff]
    refine ⟨_root_.Pullback.continuous_proj F E f, ?_⟩
    have hlift : (fun z : TotalSpace F (f *ᵖ E) ↦
        Bundle.Pullback.lift f (⟨z.proj, φ (f z.proj) z.2⟩ : TotalSpace F' (f *ᵖ E'))) =
        fun z ↦ e (Bundle.Pullback.lift f z) := by
      funext ⟨x, v⟩; exact (he (f x) v).symm
    rw [hlift]; exact e.continuous.comp (_root_.Pullback.continuous_lift F E f)
  continuous_invFun := by
    rw [Bundle.Pullback.continuous_iff]
    refine ⟨_root_.Pullback.continuous_proj F' E' f, ?_⟩
    have hlift : (fun z : TotalSpace F' (f *ᵖ E') ↦
        Bundle.Pullback.lift f (⟨z.proj, (φ (f z.proj)).symm z.2⟩ : TotalSpace F (f *ᵖ E))) =
        fun z ↦ e.symm (Bundle.Pullback.lift f z) := by
      funext ⟨x, v⟩; exact (he_symm (f x) v).symm
    rw [hlift]; exact e.symm.continuous.comp (_root_.Pullback.continuous_lift F' E' f)

/-- Evaluating `pullbackFiberwiseHomeomorph` on a total-space point. -/
@[simp]
theorem pullbackFiberwiseHomeomorph_apply {F F' : Type*} {E : B → Type*} {E' : B → Type*}
    [TopologicalSpace (TotalSpace F E)] [TopologicalSpace (TotalSpace F' E')]
    (f : B' → B) (φ : ∀ b, E b ≃ E' b) (e : TotalSpace F E ≃ₜ TotalSpace F' E')
    (he : ∀ b v, e ⟨b, v⟩ = ⟨b, φ b v⟩) (he_symm : ∀ b v, e.symm ⟨b, v⟩ = ⟨b, (φ b).symm v⟩)
    (z : TotalSpace F (f *ᵖ E)) :
    pullbackFiberwiseHomeomorph f φ e he he_symm z = ⟨z.proj, φ (f z.proj) z.2⟩ := by
  rw [pullbackFiberwiseHomeomorph]; rfl

/-- Evaluating `(pullbackFiberwiseHomeomorph ...).symm` on a total-space point. -/
@[simp]
theorem pullbackFiberwiseHomeomorph_symm_apply {F F' : Type*} {E : B → Type*} {E' : B → Type*}
    [TopologicalSpace (TotalSpace F E)] [TopologicalSpace (TotalSpace F' E')]
    (f : B' → B) (φ : ∀ b, E b ≃ E' b) (e : TotalSpace F E ≃ₜ TotalSpace F' E')
    (he : ∀ b v, e ⟨b, v⟩ = ⟨b, φ b v⟩) (he_symm : ∀ b v, e.symm ⟨b, v⟩ = ⟨b, (φ b).symm v⟩)
    (z : TotalSpace F' (f *ᵖ E')) :
    (pullbackFiberwiseHomeomorph f φ e he he_symm).symm z = ⟨z.proj, (φ (f z.proj)).symm z.2⟩ := by
  rw [pullbackFiberwiseHomeomorph]; rfl

/-- Canonical homeomorphism commuting pullback with the fiberwise product of two fiber bundles. -/
def pullbackProdCommHomeomorph {F₁ F₂ : Type*} {E₁ E₂ : B → Type*}
    [TopologicalSpace (TotalSpace F₁ E₁)] [TopologicalSpace (TotalSpace F₂ E₂)] (f : B' → B) :
    TotalSpace (F₁ × F₂) ((f *ᵖ E₁) ×ᵇ (f *ᵖ E₂)) ≃ₜ TotalSpace (F₁ × F₂) (f *ᵖ (E₁ ×ᵇ E₂)) where
  toFun z := ⟨z.proj, z.2⟩
  invFun z := ⟨z.proj, z.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by
    rw [Bundle.Pullback.continuous_iff]
    have hdiag := FiberBundle.Prod.isInducing_diag F₁ (f *ᵖ E₁) F₂ (f *ᵖ E₂)
    have h₁ : Continuous (fun z : TotalSpace (F₁ × F₂) ((f *ᵖ E₁) ×ᵇ (f *ᵖ E₂)) ↦
        (⟨z.proj, z.2.1⟩ : TotalSpace F₁ (f *ᵖ E₁))) := continuous_fst.comp hdiag.continuous
    have h₂ : Continuous (fun z : TotalSpace (F₁ × F₂) ((f *ᵖ E₁) ×ᵇ (f *ᵖ E₂)) ↦
        (⟨z.proj, z.2.2⟩ : TotalSpace F₂ (f *ᵖ E₂))) := continuous_snd.comp hdiag.continuous
    refine ⟨(_root_.Pullback.continuous_proj F₁ E₁ f).comp h₁, ?_⟩
    rw [(FiberBundle.Prod.isInducing_diag F₁ E₁ F₂ E₂).continuous_iff]
    exact ((_root_.Pullback.continuous_lift F₁ E₁ f).comp h₁).prodMk
      ((_root_.Pullback.continuous_lift F₂ E₂ f).comp h₂)
  continuous_invFun := by
    rw [(FiberBundle.Prod.isInducing_diag F₁ (f *ᵖ E₁) F₂ (f *ᵖ E₂)).continuous_iff]
    have hproj : Continuous (fun z : TotalSpace (F₁ × F₂) (f *ᵖ (E₁ ×ᵇ E₂)) ↦ z.proj) :=
      _root_.Pullback.continuous_proj (F₁ × F₂) (E₁ ×ᵇ E₂) f
    have hlift : Continuous (fun z : TotalSpace (F₁ × F₂) (f *ᵖ (E₁ ×ᵇ E₂)) ↦
        Bundle.Pullback.lift f z) := _root_.Pullback.continuous_lift (F₁ × F₂) (E₁ ×ᵇ E₂) f
    have hdiagE := FiberBundle.Prod.isInducing_diag F₁ E₁ F₂ E₂
    refine Continuous.prodMk ?_ ?_
    · rw [Bundle.Pullback.continuous_iff]
      exact ⟨hproj, continuous_fst.comp (hdiagE.continuous.comp hlift)⟩
    · rw [Bundle.Pullback.continuous_iff]
      exact ⟨hproj, continuous_snd.comp (hdiagE.continuous.comp hlift)⟩

/-- Evaluating `pullbackProdCommHomeomorph` preserves base points and fiber pairs. -/
@[simp]
theorem pullbackProdCommHomeomorph_apply {F₁ F₂ : Type*} {E₁ E₂ : B → Type*}
    [TopologicalSpace (TotalSpace F₁ E₁)] [TopologicalSpace (TotalSpace F₂ E₂)] (f : B' → B)
    (z : TotalSpace (F₁ × F₂) ((f *ᵖ E₁) ×ᵇ (f *ᵖ E₂))) :
    pullbackProdCommHomeomorph f z = ⟨z.proj, z.2⟩ := by
  rw [pullbackProdCommHomeomorph]; rfl

section PrincipalNaturality

variable [TopologicalSpace B] {K : Type*} [FunLike K B' B] [ContinuousMapClass K B' B]
  {G : Type*} [Group G] [TopologicalSpace G] {P : B → Type*}
  [TopologicalSpace (TotalSpace G P)] [∀ b, TopologicalSpace (P b)]
  [FiberBundle G P] [∀ b, Nonempty (P b)]
  [∀ b, MulAction Gᵐᵒᵖ (P b)] [TauCeti.PrincipalBundle G P]

/-- Pullback of an equivariant fiber homeomorphism `φ : F ≃ₜ F'` on the associated bundle
`(f *ᵖ AssociatedBundle G P F)`. -/
noncomputable def pullbackAssociatedMapHomeomorph {F F' : Type*}
    [TopologicalSpace F] [MulAction G F] [ContinuousSMul G F]
    [TopologicalSpace F'] [MulAction G F'] [ContinuousSMul G F']
    (f : K) (φ : F ≃ₜ F') (hφ : ∀ (g : G) (v : F), φ (g • v) = g • φ v) :
    TotalSpace F ((f : B' → B) *ᵖ (TauCeti.AssociatedBundle G P F)) ≃ₜ
      TotalSpace F' ((f : B' → B) *ᵖ (TauCeti.AssociatedBundle G P F')) :=
  let m : F →[G] F' := ⟨φ, hφ⟩
  let mInv : F' →[G] F := m.inverse φ.symm φ.left_inv φ.right_inv
  have hlm : mInv.comp m = MulActionHom.id G := by ext v; exact φ.symm_apply_apply v
  have hrm : m.comp mInv = MulActionHom.id G := by ext v; exact φ.apply_symm_apply v
  let equivMap : ∀ b, TauCeti.AssociatedBundle G P F b ≃ TauCeti.AssociatedBundle G P F' b :=
    fun _ ↦
      { toFun := TauCeti.AssociatedBundle.map m
        invFun := TauCeti.AssociatedBundle.map mInv
        left_inv := fun v ↦ by
          rw [← TauCeti.AssociatedBundle.map_comp, hlm, TauCeti.AssociatedBundle.map_id]
        right_inv := fun v ↦ by
          rw [← TauCeti.AssociatedBundle.map_comp, hrm, TauCeti.AssociatedBundle.map_id] }
  pullbackFiberwiseHomeomorph (f : B' → B) equivMap
    (TauCeti.AssociatedBundle.homeomorph (P := P) φ hφ)
    (fun _ w ↦ by
      obtain ⟨p, v, rfl⟩ := TauCeti.AssociatedBundle.exists_mk w
      rw [TauCeti.AssociatedBundle.homeomorph_mk]; dsimp only [equivMap, Equiv.coe_fn_mk]
      rw [TauCeti.AssociatedBundle.map_mk]; rfl)
    (fun _ w ↦ by
      obtain ⟨p, v, rfl⟩ := TauCeti.AssociatedBundle.exists_mk w
      rw [TauCeti.AssociatedBundle.homeomorph_symm_mk]
      dsimp only [equivMap, Equiv.coe_fn_symm_mk]; rw [TauCeti.AssociatedBundle.map_mk]; rfl)

/-- Naturality of `TauCeti.AssociatedBundle.pullbackHomeomorph` with
`TauCeti.AssociatedBundle.homeomorph` as a `Homeomorph.trans` commuting square. -/
theorem pullbackHomeomorph_natural_homeomorph {F F' : Type*}
    [TopologicalSpace F] [MulAction G F] [ContinuousSMul G F]
    [TopologicalSpace F'] [MulAction G F'] [ContinuousSMul G F']
    (f : K) (φ : F ≃ₜ F') (hφ : ∀ (g : G) (v : F), φ (g • v) = g • φ v) :
    (TauCeti.AssociatedBundle.homeomorph (P := (f : B' → B) *ᵖ P) φ hφ).trans
        (TauCeti.AssociatedBundle.pullbackHomeomorph (G := G) (P := P) (F := F') f) =
      (TauCeti.AssociatedBundle.pullbackHomeomorph (G := G) (P := P) (F := F) f).trans
        (pullbackAssociatedMapHomeomorph (G := G) (P := P) f φ hφ) := by
  refine Homeomorph.ext fun ⟨x, w⟩ ↦ ?_
  obtain ⟨p, v, rfl⟩ := TauCeti.AssociatedBundle.exists_mk w
  let p' : P (f x) := p
  have h1 := TauCeti.AssociatedBundle.pullbackHomeomorph_mk
    (G := G) (P := P) (F := F') f x p' (φ v)
  have h2 := TauCeti.AssociatedBundle.pullbackHomeomorph_mk (G := G) (P := P) (F := F) f x p' v
  change (TauCeti.AssociatedBundle.pullbackHomeomorph f)
      ((TauCeti.AssociatedBundle.homeomorph (P := (f : B' → B) *ᵖ P) φ hφ)
        ⟨x, TauCeti.AssociatedBundle.mk G p v⟩) =
    pullbackAssociatedMapHomeomorph (G := G) (P := P) f φ hφ
      ((TauCeti.AssociatedBundle.pullbackHomeomorph f) ⟨x, TauCeti.AssociatedBundle.mk G p v⟩)
  rw [TauCeti.AssociatedBundle.homeomorph_mk, h1, pullbackAssociatedMapHomeomorph, h2,
    pullbackFiberwiseHomeomorph_apply]
  dsimp only [Equiv.coe_fn_mk]; rw [TauCeti.AssociatedBundle.map_mk]; rfl

/-- Compact-open naturality of `TauCeti.AssociatedBundle.pullbackHomeomorph` with
`TauCeti.AssociatedBundle.homeomorph`. -/
theorem pullbackHomeomorph_natural_homeomorph_toContinuousMap {F F' : Type*}
    [TopologicalSpace F] [MulAction G F] [ContinuousSMul G F]
    [TopologicalSpace F'] [MulAction G F'] [ContinuousSMul G F']
    (f : K) (φ : F ≃ₜ F') (hφ : ∀ (g : G) (v : F), φ (g • v) = g • φ v) :
    (TauCeti.AssociatedBundle.pullbackHomeomorph (G := G) (P := P) (F := F') f).toContinuousMap.comp
        (TauCeti.AssociatedBundle.homeomorph (P := (f : B' → B) *ᵖ P) φ hφ).toContinuousMap =
      (pullbackAssociatedMapHomeomorph (G := G) (P := P) f φ hφ).toContinuousMap.comp
        (TauCeti.AssociatedBundle.pullbackHomeomorph
          (G := G) (P := P) (F := F) f).toContinuousMap := by
  rw [← Homeomorph.toContinuousMap_trans, ← Homeomorph.toContinuousMap_trans,
    pullbackHomeomorph_natural_homeomorph]

/-- Fiberwise pair of `TauCeti.AssociatedBundle.pullbackHomeomorph` on a fiberwise product of two
associated bundles. -/
noncomputable def pullbackHomeomorphProdFactors {F₁ F₂ : Type*}
    [TopologicalSpace F₁] [TopologicalSpace F₂]
    [MulAction G F₁] [MulAction G F₂] [ContinuousSMul G F₁] [ContinuousSMul G F₂] (f : K) :
    TotalSpace (F₁ × F₂) (TauCeti.AssociatedBundle G ((f : B' → B) *ᵖ P) F₁ ×ᵇ
        TauCeti.AssociatedBundle G ((f : B' → B) *ᵖ P) F₂) ≃ₜ
      TotalSpace (F₁ × F₂) (((f : B' → B) *ᵖ (TauCeti.AssociatedBundle G P F₁)) ×ᵇ
        ((f : B' → B) *ᵖ (TauCeti.AssociatedBundle G P F₂))) where
  toFun z := ⟨z.proj, (TauCeti.AssociatedBundle.pullbackEquiv f z.proj z.2.1,
    TauCeti.AssociatedBundle.pullbackEquiv f z.proj z.2.2)⟩
  invFun z := ⟨z.proj, ((TauCeti.AssociatedBundle.pullbackEquiv f z.proj).symm z.2.1,
    (TauCeti.AssociatedBundle.pullbackEquiv f z.proj).symm z.2.2)⟩
  left_inv z := by simp
  right_inv z := by simp
  continuous_toFun := by
    have hsrc := FiberBundle.Prod.isInducing_diag F₁
      (TauCeti.AssociatedBundle G ((f : B' → B) *ᵖ P) F₁)
      F₂ (TauCeti.AssociatedBundle G ((f : B' → B) *ᵖ P) F₂)
    have htgt := FiberBundle.Prod.isInducing_diag F₁
      ((f : B' → B) *ᵖ (TauCeti.AssociatedBundle G P F₁))
      F₂ ((f : B' → B) *ᵖ (TauCeti.AssociatedBundle G P F₂))
    rw [htgt.continuous_iff]
    refine (((TauCeti.AssociatedBundle.pullbackHomeomorph f).continuous.comp
        (continuous_fst.comp hsrc.continuous)).prodMk
      ((TauCeti.AssociatedBundle.pullbackHomeomorph f).continuous.comp
        (continuous_snd.comp hsrc.continuous))).congr fun z ↦ Prod.ext
      (TauCeti.AssociatedBundle.pullbackHomeomorph_apply f ⟨z.proj, z.2.1⟩)
      (TauCeti.AssociatedBundle.pullbackHomeomorph_apply f ⟨z.proj, z.2.2⟩)
  continuous_invFun := by
    have hsrc := FiberBundle.Prod.isInducing_diag F₁
      ((f : B' → B) *ᵖ (TauCeti.AssociatedBundle G P F₁))
      F₂ ((f : B' → B) *ᵖ (TauCeti.AssociatedBundle G P F₂))
    have htgt := FiberBundle.Prod.isInducing_diag F₁
      (TauCeti.AssociatedBundle G ((f : B' → B) *ᵖ P) F₁)
      F₂ (TauCeti.AssociatedBundle G ((f : B' → B) *ᵖ P) F₂)
    rw [htgt.continuous_iff]
    refine (((TauCeti.AssociatedBundle.pullbackHomeomorph f).symm.continuous.comp
        (continuous_fst.comp hsrc.continuous)).prodMk
      ((TauCeti.AssociatedBundle.pullbackHomeomorph f).symm.continuous.comp
        (continuous_snd.comp hsrc.continuous))).congr fun z ↦ Prod.ext
      (TauCeti.AssociatedBundle.pullbackHomeomorph_symm_apply f ⟨z.proj, z.2.1⟩)
      (TauCeti.AssociatedBundle.pullbackHomeomorph_symm_apply f ⟨z.proj, z.2.2⟩)

@[simp]
private theorem pullbackHomeomorphProdFactors_apply {F₁ F₂ : Type*}
    [TopologicalSpace F₁] [TopologicalSpace F₂]
    [MulAction G F₁] [MulAction G F₂] [ContinuousSMul G F₁] [ContinuousSMul G F₂] (f : K)
    (z : TotalSpace (F₁ × F₂) (TauCeti.AssociatedBundle G ((f : B' → B) *ᵖ P) F₁ ×ᵇ
      TauCeti.AssociatedBundle G ((f : B' → B) *ᵖ P) F₂)) :
    pullbackHomeomorphProdFactors (G := G) (P := P) (F₁ := F₁) (F₂ := F₂) f z =
      ⟨z.proj, (TauCeti.AssociatedBundle.pullbackEquiv f z.proj z.2.1,
        TauCeti.AssociatedBundle.pullbackEquiv f z.proj z.2.2)⟩ := by
  rw [pullbackHomeomorphProdFactors]; rfl

/-- Pullback of `TauCeti.AssociatedBundle.prodHomeomorph G P F₁ F₂` along `f`. -/
noncomputable def pullbackAssociatedProdHomeomorph {F₁ F₂ : Type*}
    [TopologicalSpace F₁] [TopologicalSpace F₂]
    [MulAction G F₁] [MulAction G F₂] [ContinuousSMul G F₁] [ContinuousSMul G F₂] (f : K) :
    TotalSpace (F₁ × F₂) ((f : B' → B) *ᵖ (TauCeti.AssociatedBundle G P (F₁ × F₂))) ≃ₜ
      TotalSpace (F₁ × F₂)
        ((f : B' → B) *ᵖ (TauCeti.AssociatedBundle G P F₁ ×ᵇ TauCeti.AssociatedBundle G P F₂)) :=
  pullbackFiberwiseHomeomorph (f : B' → B)
    (TauCeti.AssociatedBundle.prodEquiv (G := G) (P := P) (F₁ := F₁) (F₂ := F₂))
    (TauCeti.AssociatedBundle.prodHomeomorph G P F₁ F₂)
    (fun _ w ↦ TauCeti.AssociatedBundle.prodHomeomorph_apply w)
    (fun _ w ↦ TauCeti.AssociatedBundle.prodHomeomorph_symm_apply w)

omit [ContinuousMapClass K B' B] [∀ b, Nonempty (P b)] in
@[simp]
private theorem pullbackAssociatedProdHomeomorph_apply {F₁ F₂ : Type*}
    [TopologicalSpace F₁] [TopologicalSpace F₂]
    [MulAction G F₁] [MulAction G F₂] [ContinuousSMul G F₁] [ContinuousSMul G F₂] (f : K)
    (z : TotalSpace (F₁ × F₂) ((f : B' → B) *ᵖ (TauCeti.AssociatedBundle G P (F₁ × F₂)))) :
    pullbackAssociatedProdHomeomorph f z =
      ⟨z.proj, TauCeti.AssociatedBundle.prodEquiv (f z.proj) z.2⟩ := by
  rw [pullbackAssociatedProdHomeomorph, pullbackFiberwiseHomeomorph_apply]

/-- Naturality of `TauCeti.AssociatedBundle.pullbackHomeomorph` with
`TauCeti.AssociatedBundle.prodHomeomorph` as a `Homeomorph.trans` commuting diagram. -/
theorem pullbackHomeomorph_natural_prodHomeomorph {F₁ F₂ : Type*}
    [TopologicalSpace F₁] [TopologicalSpace F₂]
    [MulAction G F₁] [MulAction G F₂] [ContinuousSMul G F₁] [ContinuousSMul G F₂] (f : K) :
    ((TauCeti.AssociatedBundle.prodHomeomorph G ((f : B' → B) *ᵖ P) F₁ F₂).trans
        (pullbackHomeomorphProdFactors f)).trans (pullbackProdCommHomeomorph (f : B' → B)) =
      (TauCeti.AssociatedBundle.pullbackHomeomorph f).trans
        (pullbackAssociatedProdHomeomorph f) := by
  refine Homeomorph.ext fun ⟨x, w⟩ ↦ ?_
  obtain ⟨p, ⟨v₁, v₂⟩, rfl⟩ := TauCeti.AssociatedBundle.exists_mk w
  let p' : P (f x) := p
  have h1 := TauCeti.AssociatedBundle.pullbackHomeomorph_mk
    (G := G) (P := P) (F := F₁ × F₂) f x p' (v₁, v₂)
  dsimp only [Homeomorph.trans_apply]
  rw [TauCeti.AssociatedBundle.prodHomeomorph_apply, TauCeti.AssociatedBundle.prodEquiv_mk,
    pullbackHomeomorphProdFactors_apply,
    TauCeti.AssociatedBundle.pullbackEquiv_mk (G := G) (P := P) (F := F₁) f x p' v₁,
    TauCeti.AssociatedBundle.pullbackEquiv_mk (G := G) (P := P) (F := F₂) f x p' v₂,
    pullbackProdCommHomeomorph_apply, h1, pullbackAssociatedProdHomeomorph_apply,
    TauCeti.AssociatedBundle.prodEquiv_mk]; dsimp only; rfl

/-- Compact-open naturality of `TauCeti.AssociatedBundle.pullbackHomeomorph` with
`TauCeti.AssociatedBundle.prodHomeomorph`. -/
theorem pullbackHomeomorph_natural_prodHomeomorph_toContinuousMap {F₁ F₂ : Type*}
    [TopologicalSpace F₁] [TopologicalSpace F₂]
    [MulAction G F₁] [MulAction G F₂] [ContinuousSMul G F₁] [ContinuousSMul G F₂] (f : K) :
    (pullbackProdCommHomeomorph (f : B' → B)).toContinuousMap.comp
        ((pullbackHomeomorphProdFactors (G := G) (P := P) (F₁ := F₁)
          (F₂ := F₂) f).toContinuousMap.comp
          (TauCeti.AssociatedBundle.prodHomeomorph
            G ((f : B' → B) *ᵖ P) F₁ F₂).toContinuousMap) =
      (pullbackAssociatedProdHomeomorph
          (G := G) (P := P) (F₁ := F₁) (F₂ := F₂) f).toContinuousMap.comp
        (TauCeti.AssociatedBundle.pullbackHomeomorph
          (G := G) (P := P) (F := F₁ × F₂) f).toContinuousMap := by
  rw [← Homeomorph.toContinuousMap_trans, ← Homeomorph.toContinuousMap_trans,
    ← Homeomorph.toContinuousMap_trans, pullbackHomeomorph_natural_prodHomeomorph]

/-- Pullback of `TauCeti.AssociatedBundle.assocHomeomorph` along `f`. -/
noncomputable def pullbackAssociatedAssocHomeomorph {H F : Type*}
    [Group H] [TopologicalSpace H] [MulAction G H] [ContinuousSMul G H]
    [SMulCommClass G Hᵐᵒᵖ H] [TopologicalSpace F] [MulAction H F] [ContinuousSMul H F]
    [MulAction G F] [ContinuousSMul G F] [IsScalarTower G H F] (f : K) :
    TotalSpace F
        ((f : B' → B) *ᵖ (TauCeti.AssociatedBundle H (TauCeti.AssociatedBundle G P H) F)) ≃ₜ
      TotalSpace F ((f : B' → B) *ᵖ (TauCeti.AssociatedBundle G P F)) :=
  pullbackFiberwiseHomeomorph (f : B' → B)
    (TauCeti.AssociatedBundle.assocEquiv (G := G) (P := P) (H := H) (F := F))
    (TauCeti.AssociatedBundle.assocHomeomorph (G := G) (P := P) (H := H) (F := F))
    (fun b w ↦ TauCeti.AssociatedBundle.assocHomeomorph_apply ⟨b, w⟩)
    (fun b w ↦ TauCeti.AssociatedBundle.assocHomeomorph_symm_apply ⟨b, w⟩)

/-- Equivariant comparison homeomorphism induced by `AssociatedBundle G (f *ᵖ P) H ≃
f *ᵖ AssociatedBundle G P H`. -/
noncomputable def pullbackPrincipalAssocChangeHomeomorph {H F : Type*}
    [Group H] [TopologicalSpace H] [ContinuousInv H] [MulAction G H] [ContinuousSMul G H]
    [SMulCommClass G Hᵐᵒᵖ H] [TopologicalSpace F] [MulAction H F] [ContinuousSMul H F]
    (f : K) :
    TotalSpace F
        (TauCeti.AssociatedBundle H (TauCeti.AssociatedBundle G ((f : B' → B) *ᵖ P) H) F) ≃ₜ
      TotalSpace F
        (TauCeti.AssociatedBundle H ((f : B' → B) *ᵖ (TauCeti.AssociatedBundle G P H)) F) :=
  TauCeti.AssociatedBundle.homeomorphOfEquivariant
    (G := H) (H := H) (P := TauCeti.AssociatedBundle G ((f : B' → B) *ᵖ P) H)
    (Q := (f : B' → B) *ᵖ (TauCeti.AssociatedBundle G P H)) (F := F) (MonoidHom.id H)
    (fun x ↦ TauCeti.AssociatedBundle.pullbackEquiv (G := G) (P := P) (F := H) f x)
    (fun x u h' ↦ by
      obtain ⟨p, h, rfl⟩ := TauCeti.AssociatedBundle.exists_mk u
      let p' : P (f x) := p
      change TauCeti.AssociatedBundle.pullbackEquiv f x
          (op h' • TauCeti.AssociatedBundle.mk G (P := (f : B' → B) *ᵖ P) p' h) =
        op h' • TauCeti.AssociatedBundle.pullbackEquiv f x
          (TauCeti.AssociatedBundle.mk G (P := (f : B' → B) *ᵖ P) p' h)
      rw [TauCeti.AssociatedBundle.smul_mk,
        TauCeti.AssociatedBundle.pullbackEquiv_mk (G := G) (P := P) (F := H) f x p' (h * h'),
        TauCeti.AssociatedBundle.pullbackEquiv_mk (G := G) (P := P) (F := H) f x p' h]
      exact (TauCeti.AssociatedBundle.smul_mk p' h h').symm)
    ((TauCeti.AssociatedBundle.pullbackHomeomorph (G := G) (P := P) (F := H) f).continuous.congr
      fun z ↦ TauCeti.AssociatedBundle.pullbackHomeomorph_apply f z)
    (fun _ _ ↦ rfl)

/-- Naturality of `TauCeti.AssociatedBundle.pullbackHomeomorph` with
`TauCeti.AssociatedBundle.assocHomeomorph` as a `Homeomorph.trans` commuting diagram. -/
theorem pullbackHomeomorph_natural_assocHomeomorph {H F : Type*}
    [Group H] [TopologicalSpace H] [ContinuousInv H] [MulAction G H] [ContinuousSMul G H]
    [SMulCommClass G Hᵐᵒᵖ H] [TopologicalSpace F] [MulAction H F] [ContinuousSMul H F]
    [MulAction G F] [ContinuousSMul G F] [IsScalarTower G H F] (f : K) :
    (TauCeti.AssociatedBundle.assocHomeomorph
        (G := G) (P := (f : B' → B) *ᵖ P) (H := H) (F := F)).trans
        (TauCeti.AssociatedBundle.pullbackHomeomorph (G := G) (P := P) (F := F) f) =
      ((pullbackPrincipalAssocChangeHomeomorph (G := G) (P := P) (H := H) (F := F) f).trans
          (TauCeti.AssociatedBundle.pullbackHomeomorph
            (G := H) (P := TauCeti.AssociatedBundle G P H) (F := F) f)).trans
        (pullbackAssociatedAssocHomeomorph (G := G) (P := P) (H := H) (F := F) f) := by
  refine Homeomorph.ext fun ⟨x, w⟩ ↦ ?_
  obtain ⟨u, v, rfl⟩ := TauCeti.AssociatedBundle.exists_mk w
  obtain ⟨p, h, rfl⟩ := TauCeti.AssociatedBundle.exists_mk u
  let p' : P (f x) := p
  have h1 := TauCeti.AssociatedBundle.pullbackHomeomorph_mk
    (G := G) (P := P) (F := F) f x p' (h • v)
  have h2 := TauCeti.AssociatedBundle.pullbackEquiv_mk (G := G) (P := P) (F := H) f x p' h
  have h3 := TauCeti.AssociatedBundle.pullbackHomeomorph_mk
    (G := H) (P := TauCeti.AssociatedBundle G P H) (F := F) f x
    (TauCeti.AssociatedBundle.mk G (P := P) (F := H) p' h) v
  dsimp only [Homeomorph.trans_apply]
  change (TauCeti.AssociatedBundle.pullbackHomeomorph f)
      ((TauCeti.AssociatedBundle.assocHomeomorph (G := G) (P := (f : B' → B) *ᵖ P))
        ⟨x, TauCeti.AssociatedBundle.mk H (TauCeti.AssociatedBundle.mk G p' h) v⟩) =
    pullbackAssociatedAssocHomeomorph f
      ((TauCeti.AssociatedBundle.pullbackHomeomorph
          (G := H) (P := TauCeti.AssociatedBundle G P H) (F := F) f)
        (pullbackPrincipalAssocChangeHomeomorph f
          ⟨x, TauCeti.AssociatedBundle.mk H (TauCeti.AssociatedBundle.mk G p' h) v⟩))
  rw [TauCeti.AssociatedBundle.assocHomeomorph_mk, h1, pullbackPrincipalAssocChangeHomeomorph,
    TauCeti.AssociatedBundle.homeomorphOfEquivariant_mk, h2]
  change _ = pullbackAssociatedAssocHomeomorph f
    ((TauCeti.AssociatedBundle.pullbackHomeomorph
        (G := H) (P := TauCeti.AssociatedBundle G P H) (F := F) f)
      ⟨x, TauCeti.AssociatedBundle.mk H (P := (f : B' → B) *ᵖ (TauCeti.AssociatedBundle G P H))
        (TauCeti.AssociatedBundle.mk G (P := P) (F := H) p' h) v⟩)
  rw [h3, pullbackAssociatedAssocHomeomorph, pullbackFiberwiseHomeomorph_apply,
    TauCeti.AssociatedBundle.assocEquiv_mk]

/-- Compact-open naturality of `TauCeti.AssociatedBundle.pullbackHomeomorph` with
`TauCeti.AssociatedBundle.assocHomeomorph`. -/
theorem pullbackHomeomorph_natural_assocHomeomorph_toContinuousMap {H F : Type*}
    [Group H] [TopologicalSpace H] [ContinuousInv H] [MulAction G H] [ContinuousSMul G H]
    [SMulCommClass G Hᵐᵒᵖ H] [TopologicalSpace F] [MulAction H F] [ContinuousSMul H F]
    [MulAction G F] [ContinuousSMul G F] [IsScalarTower G H F] (f : K) :
    (TauCeti.AssociatedBundle.pullbackHomeomorph (G := G) (P := P) (F := F) f).toContinuousMap.comp
        (TauCeti.AssociatedBundle.assocHomeomorph
          (G := G) (P := (f : B' → B) *ᵖ P) (H := H) (F := F)).toContinuousMap =
      (pullbackAssociatedAssocHomeomorph
          (G := G) (P := P) (H := H) (F := F) f).toContinuousMap.comp
        ((TauCeti.AssociatedBundle.pullbackHomeomorph
            (G := H) (P := TauCeti.AssociatedBundle G P H) (F := F) f).toContinuousMap.comp
          (pullbackPrincipalAssocChangeHomeomorph
            (G := G) (P := P) (H := H) (F := F) f).toContinuousMap) := by
  rw [← Homeomorph.toContinuousMap_trans, ← Homeomorph.toContinuousMap_trans,
    ← Homeomorph.toContinuousMap_trans, pullbackHomeomorph_natural_assocHomeomorph]

end PrincipalNaturality

end PullbackNaturality

/-! ### 5. Trivial associated bundles, fold pullbacks, and the sheet-swapping lift -/

section TrivialAndSwapLift

/-- Canonical global trivialization of the associated bundle of `Bundle.Trivial B G`. -/
noncomputable def associatedBundleTrivialHomeomorph (B G F : Type*)
    [TopologicalSpace B] [Group G] [TopologicalSpace G]
    [TopologicalSpace F] [MulAction G F] [ContinuousSMul G F] :
    TotalSpace F (TauCeti.AssociatedBundle G (Bundle.Trivial B G) F) ≃ₜ B × F where
  toFun z := (z.proj,
    (trivializationAt F (TauCeti.AssociatedBundle G (Bundle.Trivial B G) F) z.proj z).2)
  invFun x := ⟨x.1, TauCeti.AssociatedBundle.mk G (P := Bundle.Trivial B G) (F := F)
    (1 : Bundle.Trivial B G x.1) x.2⟩
  left_inv z := by
    rcases z with ⟨b, w⟩
    obtain ⟨g, v, rfl⟩ := TauCeti.AssociatedBundle.exists_mk w
    have hb : b ∈ (trivializationAt G (Bundle.Trivial B G) b).baseSet := trivial
    dsimp only; rw [TauCeti.AssociatedBundle.trivializationAt_mk_snd hb]
    have htriv : (trivializationAt G (Bundle.Trivial B G) b ⟨b, g⟩).2 = g := rfl
    have h1 : op g • (1 : Bundle.Trivial B G b) = g := by change (1 : G) * g = g; exact one_mul g
    exact congrArg (TotalSpace.mk b) (by rw [htriv, ← TauCeti.AssociatedBundle.mk_smul, h1])
  right_inv x := by
    rcases x with ⟨b, v⟩
    have hb : b ∈ (trivializationAt G (Bundle.Trivial B G) b).baseSet := trivial
    dsimp only; rw [TauCeti.AssociatedBundle.trivializationAt_mk_snd hb]
    have htriv : (trivializationAt G (Bundle.Trivial B G) b ⟨b, (1 : G)⟩).2 = 1 := rfl
    rw [htriv, one_smul]
  continuous_toFun := by
    refine continuous_iff_continuousAt.mpr fun z₀ ↦ ?_
    set e := trivializationAt F (TauCeti.AssociatedBundle G (Bundle.Trivial B G) F) z₀.proj
    have hmem : z₀ ∈ e.source := by
      rw [Trivialization.mem_source, TauCeti.AssociatedBundle.baseSet_trivializationAt]; trivial
    have heq : (fun z : TotalSpace F (TauCeti.AssociatedBundle G (Bundle.Trivial B G) F) ↦
        (z.proj,
          (trivializationAt F (TauCeti.AssociatedBundle G (Bundle.Trivial B G) F) z.proj z).2)) =
        fun z ↦ e z := by
      funext ⟨b, w⟩
      obtain ⟨g, v, rfl⟩ := TauCeti.AssociatedBundle.exists_mk w
      have hb0 : b ∈ (trivializationAt G (Bundle.Trivial B G) z₀.proj).baseSet := trivial
      have hbb : b ∈ (trivializationAt G (Bundle.Trivial B G) b).baseSet := trivial
      rw [TauCeti.AssociatedBundle.trivializationAt_mk hb0,
        TauCeti.AssociatedBundle.trivializationAt_mk_snd hbb]; rfl
    rw [heq]; exact e.continuousAt hmem
  continuous_invFun := by
    have hsec : Continuous (fun x : B × F ↦ TotalSpace.mk' G x.1 (1 : Bundle.Trivial B G x.1)) :=
      (Bundle.Trivial.homeomorphProd B G).symm.continuous.comp
        (continuous_fst.prodMk (continuous_const (y := (1 : G))))
    exact Continuous.totalSpaceMk_associatedBundleMk (G := G) (P := Bundle.Trivial B G)
      hsec continuous_snd

/-- First projection of `associatedBundleTrivialHomeomorph` is the bundle projection. -/
@[simp]
theorem associatedBundleTrivialHomeomorph_fst {B G F : Type*} [TopologicalSpace B] [Group G]
    [TopologicalSpace G] [TopologicalSpace F] [MulAction G F] [ContinuousSMul G F]
    (z : TotalSpace F (TauCeti.AssociatedBundle G (Bundle.Trivial B G) F)) :
    (associatedBundleTrivialHomeomorph B G F z).1 = z.proj := by
  rw [associatedBundleTrivialHomeomorph]; rfl

/-- Evaluating `associatedBundleTrivialHomeomorph` on `[g, v]` gives `(b, g • v)`. -/
@[simp]
theorem associatedBundleTrivialHomeomorph_mk {B G F : Type*} [TopologicalSpace B] [Group G]
    [TopologicalSpace G] [TopologicalSpace F] [MulAction G F] [ContinuousSMul G F]
    (b : B) (g : Bundle.Trivial B G b) (v : F) :
    associatedBundleTrivialHomeomorph B G F
        ⟨b, TauCeti.AssociatedBundle.mk G (P := Bundle.Trivial B G) (F := F) g v⟩ = (b, g • v) := by
  have hb : b ∈ (trivializationAt G (Bundle.Trivial B G) b).baseSet := trivial
  change (b, (trivializationAt F (TauCeti.AssociatedBundle G (Bundle.Trivial B G) F) b
    ⟨b, TauCeti.AssociatedBundle.mk G (P := Bundle.Trivial B G) (F := F) g v⟩).2) = (b, g • v)
  rw [TauCeti.AssociatedBundle.trivializationAt_mk_snd hb]; rfl

/-- Evaluating `(associatedBundleTrivialHomeomorph B G F).symm` sends `(b, v)` to `⟨b, [1, v]⟩`. -/
@[simp]
theorem associatedBundleTrivialHomeomorph_symm_apply {B G F : Type*} [TopologicalSpace B] [Group G]
    [TopologicalSpace G] [TopologicalSpace F] [MulAction G F] [ContinuousSMul G F] (x : B × F) :
    (associatedBundleTrivialHomeomorph B G F).symm x =
      ⟨x.1, TauCeti.AssociatedBundle.mk G (P := Bundle.Trivial B G) (F := F)
        (1 : Bundle.Trivial B G x.1) x.2⟩ := by
  rw [associatedBundleTrivialHomeomorph]; rfl

/-- Global triviality of the pullback of `AssociatedBundle G (Bundle.Trivial B G) F`. -/
noncomputable def pullbackTrivialAssociatedHomeomorph {B B' G F K : Type*}
    [TopologicalSpace B] [TopologicalSpace B'] [Group G] [TopologicalSpace G]
    [TopologicalSpace F] [MulAction G F] [ContinuousSMul G F]
    [FunLike K B' B] [ContinuousMapClass K B' B] (f : K) :
    TotalSpace F ((f : B' → B) *ᵖ (TauCeti.AssociatedBundle G (Bundle.Trivial B G) F)) ≃ₜ
      B' × F where
  toFun z := (z.proj,
    (associatedBundleTrivialHomeomorph B G F (Bundle.Pullback.lift (f : B' → B) z)).2)
  invFun p := ⟨p.1, TauCeti.AssociatedBundle.mk G (P := Bundle.Trivial B G) (F := F)
    (1 : Bundle.Trivial B G (f p.1)) p.2⟩
  left_inv z := by
    rcases z with ⟨x, w⟩
    have hact : ∀ (g : G) (v : F),
        TauCeti.AssociatedBundle.mk G (P := Bundle.Trivial B G) (F := F) (1 : G) (g • v) =
          TauCeti.AssociatedBundle.mk G (P := Bundle.Trivial B G) (F := F) g v := fun g v ↦ by
      have h1 : op g • (1 : Bundle.Trivial B G (f x)) = g := by
        change (1 : G) * g = g; exact one_mul g
      rw [← TauCeti.AssociatedBundle.mk_smul, h1]
    obtain ⟨g, v, hgw⟩ := TauCeti.AssociatedBundle.exists_mk (G := G) (P := Bundle.Trivial B G)
      (F := F) (b := f x) w
    change (⟨x, TauCeti.AssociatedBundle.mk G (P := Bundle.Trivial B G) (F := F)
      (1 : Bundle.Trivial B G (f x)) (associatedBundleTrivialHomeomorph B G F ⟨f x, w⟩).2⟩ :
        TotalSpace F ((f : B' → B) *ᵖ (TauCeti.AssociatedBundle G (Bundle.Trivial B G) F))) =
      ⟨x, w⟩
    rw [← hgw, associatedBundleTrivialHomeomorph_mk]
    exact congrArg (TotalSpace.mk x) (hact g v)
  right_inv p := by
    rcases p with ⟨x, v⟩
    change (x, (associatedBundleTrivialHomeomorph B G F ⟨f x, TauCeti.AssociatedBundle.mk G
      (P := Bundle.Trivial B G) (F := F) (1 : Bundle.Trivial B G (f x)) v⟩).2) = (x, v)
    rw [associatedBundleTrivialHomeomorph_mk, one_smul]
  continuous_toFun := (_root_.Pullback.continuous_proj F _ f).prodMk (continuous_snd.comp
    ((associatedBundleTrivialHomeomorph B G F).continuous.comp
      (_root_.Pullback.continuous_lift F _ f)))
  continuous_invFun := by
    rw [Bundle.Pullback.continuous_iff]
    refine ⟨continuous_fst, ?_⟩
    have hlift : (fun p : B' × F ↦ Bundle.Pullback.lift (f : B' → B)
        (⟨p.1, (TauCeti.AssociatedBundle.mk G (P := Bundle.Trivial B G) (F := F)
          (1 : Bundle.Trivial B G (f p.1)) p.2 :
            TauCeti.AssociatedBundle G (Bundle.Trivial B G) F (f p.1))⟩ : TotalSpace F
          ((f : B' → B) *ᵖ (TauCeti.AssociatedBundle G (Bundle.Trivial B G) F)))) =
        fun p ↦ (associatedBundleTrivialHomeomorph B G F).symm (f p.1, p.2) := by
      funext ⟨x, v⟩; rw [associatedBundleTrivialHomeomorph_symm_apply]; rfl
    rw [hlift]
    exact (associatedBundleTrivialHomeomorph B G F).symm.continuous.comp
      (((map_continuous f).comp continuous_fst).prodMk continuous_snd)

/-- Second coordinate of `pullbackTrivialAssociatedHomeomorph`. -/
@[simp]
theorem pullbackTrivialAssociatedHomeomorph_snd {B B' G F K : Type*} [TopologicalSpace B]
    [TopologicalSpace B'] [Group G] [TopologicalSpace G] [TopologicalSpace F] [MulAction G F]
    [ContinuousSMul G F] [FunLike K B' B] [ContinuousMapClass K B' B] (f : K)
    (z : TotalSpace F ((f : B' → B) *ᵖ (TauCeti.AssociatedBundle G (Bundle.Trivial B G) F))) :
    (pullbackTrivialAssociatedHomeomorph f z).2 =
      (associatedBundleTrivialHomeomorph B G F (Bundle.Pullback.lift (f : B' → B) z)).2 := by
  rw [pullbackTrivialAssociatedHomeomorph]; rfl

/-- Explicit global trivialization of the associated bundle pulled back from `Bundle.Trivial X G`
along `TauCeti.DoubleAlong.fold A`. -/
noncomputable def doubleAlongFoldTrivialPullbackHomeomorph {X : Type u} [TopologicalSpace X]
    (A : Set X) (G F : Type*) [Group G] [TopologicalSpace G] [TopologicalSpace F]
    [MulAction G F] [ContinuousSMul G F] :
    TotalSpace F (TauCeti.AssociatedBundle G
        ((TauCeti.DoubleAlong.fold A : TauCeti.DoubleAlong A → X) *ᵖ (Bundle.Trivial X G)) F) ≃ₜ
      TauCeti.DoubleAlong A × F :=
  (TauCeti.AssociatedBundle.pullbackHomeomorph
      (G := G) (P := Bundle.Trivial X G) (F := F) (TauCeti.DoubleAlong.fold A)).trans
    (pullbackTrivialAssociatedHomeomorph (B := X) (G := G) (F := F) (TauCeti.DoubleAlong.fold A))

/-- First projection of `doubleAlongFoldTrivialPullbackHomeomorph` is the bundle projection. -/
@[simp]
theorem doubleAlongFoldTrivialPullbackHomeomorph_fst {X : Type u} [TopologicalSpace X] (A : Set X)
    (G F : Type*) [Group G] [TopologicalSpace G] [TopologicalSpace F] [MulAction G F]
    [ContinuousSMul G F] (z : TotalSpace F (TauCeti.AssociatedBundle G
      ((TauCeti.DoubleAlong.fold A : TauCeti.DoubleAlong A → X) *ᵖ (Bundle.Trivial X G)) F)) :
    (doubleAlongFoldTrivialPullbackHomeomorph A G F z).1 = z.proj := by
  rw [doubleAlongFoldTrivialPullbackHomeomorph, Homeomorph.trans_apply]
  change (TauCeti.AssociatedBundle.pullbackHomeomorph
      (G := G) (P := Bundle.Trivial X G) (F := F) (TauCeti.DoubleAlong.fold A) z).proj = z.proj
  exact TauCeti.AssociatedBundle.pullbackHomeomorph_proj _ z

/-- Evaluating `doubleAlongFoldTrivialPullbackHomeomorph` on an associated class `[g, v]`. -/
@[simp]
theorem doubleAlongFoldTrivialPullbackHomeomorph_mk {X : Type u} [TopologicalSpace X] (A : Set X)
    (G F : Type*) [Group G] [TopologicalSpace G] [TopologicalSpace F] [MulAction G F]
    [ContinuousSMul G F] (z : TauCeti.DoubleAlong A)
    (g : Bundle.Trivial X G (TauCeti.DoubleAlong.fold A z)) (v : F) :
    doubleAlongFoldTrivialPullbackHomeomorph A G F ⟨z, TauCeti.AssociatedBundle.mk G
        (P := (TauCeti.DoubleAlong.fold A : TauCeti.DoubleAlong A → X) *ᵖ (Bundle.Trivial X G))
        (F := F) g v⟩ = (z, g • v) := by
  rw [doubleAlongFoldTrivialPullbackHomeomorph, Homeomorph.trans_apply,
    TauCeti.AssociatedBundle.pullbackHomeomorph_mk]
  change (z, (associatedBundleTrivialHomeomorph X G F
    ⟨TauCeti.DoubleAlong.fold A z,
      TauCeti.AssociatedBundle.mk G (P := Bundle.Trivial X G) (F := F) g v⟩).2) = (z, g • v)
  rw [associatedBundleTrivialHomeomorph_mk]

/-- Evaluating `(doubleAlongFoldTrivialPullbackHomeomorph A G F).symm`. -/
@[simp]
theorem doubleAlongFoldTrivialPullbackHomeomorph_symm_apply {X : Type u} [TopologicalSpace X]
    (A : Set X) (G F : Type*) [Group G] [TopologicalSpace G] [TopologicalSpace F]
    [MulAction G F] [ContinuousSMul G F] (p : TauCeti.DoubleAlong A × F) :
    (doubleAlongFoldTrivialPullbackHomeomorph A G F).symm p =
      ⟨p.1, TauCeti.AssociatedBundle.mk G
        (P := (TauCeti.DoubleAlong.fold A : TauCeti.DoubleAlong A → X) *ᵖ (Bundle.Trivial X G))
        (F := F) (1 : Bundle.Trivial X G (TauCeti.DoubleAlong.fold A p.1)) p.2⟩ := by
  apply (doubleAlongFoldTrivialPullbackHomeomorph A G F).injective
  rw [Homeomorph.apply_symm_apply, doubleAlongFoldTrivialPullbackHomeomorph_mk, one_smul]

/-- Compact-open factorization of `doubleAlongFoldTrivialPullbackHomeomorph`. -/
theorem doubleAlongFoldTrivialPullbackHomeomorph_toContinuousMap {X : Type u} [TopologicalSpace X]
    (A : Set X) (G F : Type*) [Group G] [TopologicalSpace G] [TopologicalSpace F]
    [MulAction G F] [ContinuousSMul G F] :
    (doubleAlongFoldTrivialPullbackHomeomorph A G F).toContinuousMap =
      (pullbackTrivialAssociatedHomeomorph
          (B := X) (G := G) (F := F) (TauCeti.DoubleAlong.fold A)).toContinuousMap.comp
        (TauCeti.AssociatedBundle.pullbackHomeomorph
          (G := G) (P := Bundle.Trivial X G) (F := F)
          (TauCeti.DoubleAlong.fold A)).toContinuousMap := by
  rw [doubleAlongFoldTrivialPullbackHomeomorph, Homeomorph.toContinuousMap_trans]

/-- The associated bundle pulled back from `Bundle.Trivial X G` along `TauCeti.DoubleAlong.fold A`
admits a global bundle-preserving homeomorphism onto `TauCeti.DoubleAlong A × F`. -/
theorem doubleAlongFoldTrivialPullback_isHomeomorphicTrivialBundle {X : Type u} [TopologicalSpace X]
    (A : Set X) (G F : Type*) [Group G] [TopologicalSpace G] [TopologicalSpace F]
    [MulAction G F] [ContinuousSMul G F] :
    IsHomeomorphicTrivialFiberBundle F (Bundle.TotalSpace.proj : TotalSpace F
      (TauCeti.AssociatedBundle G ((TauCeti.DoubleAlong.fold A :
        TauCeti.DoubleAlong A → X) *ᵖ (Bundle.Trivial X G)) F) → TauCeti.DoubleAlong A) :=
  ⟨doubleAlongFoldTrivialPullbackHomeomorph A G F,
    doubleAlongFoldTrivialPullbackHomeomorph_fst A G F⟩

/-- Canonical involutive sheet-swapping lift on the pullback of any fiber bundle `E → X` along
`TauCeti.DoubleAlong.fold A`, covering `TauCeti.DoubleAlong.swap A` and preserving
`Bundle.Pullback.lift (TauCeti.DoubleAlong.fold A)`. -/
noncomputable def doubleAlongFoldPullbackSwapLift {X : Type u} [TopologicalSpace X] (A : Set X)
    {F : Type*} (E : X → Type*) [TopologicalSpace (TotalSpace F E)] :
    TotalSpace F ((TauCeti.DoubleAlong.fold A : TauCeti.DoubleAlong A → X) *ᵖ E) ≃ₜ
      TotalSpace F ((TauCeti.DoubleAlong.fold A : TauCeti.DoubleAlong A → X) *ᵖ E) :=
  let toF : TotalSpace F ((TauCeti.DoubleAlong.fold A : TauCeti.DoubleAlong A → X) *ᵖ E) →
      TotalSpace F ((TauCeti.DoubleAlong.fold A : TauCeti.DoubleAlong A → X) *ᵖ E) :=
    fun w ↦ ⟨TauCeti.DoubleAlong.swap A w.proj,
      cast (congrArg E (TauCeti.DoubleAlong.fold_swap A w.proj).symm) w.2⟩
  have hlift : ∀ w,
      Bundle.Pullback.lift (TauCeti.DoubleAlong.fold A : TauCeti.DoubleAlong A → X) (toF w) =
        Bundle.Pullback.lift (TauCeti.DoubleAlong.fold A : TauCeti.DoubleAlong A → X) w :=
    fun w ↦ Bundle.TotalSpace.ext (TauCeti.DoubleAlong.fold_swap A w.proj)
      (cast_heq (congrArg E (TauCeti.DoubleAlong.fold_swap A w.proj).symm) w.2)
  have hinv : ∀ w, toF (toF w) = w := fun w ↦
    Bundle.Pullback.totalSpace_ext (TauCeti.DoubleAlong.swap_swap A w.proj) (by rw [hlift, hlift])
  have hcont : Continuous toF := by
    rw [Bundle.Pullback.continuous_iff]
    refine ⟨(TauCeti.DoubleAlong.swap A).continuous.comp (_root_.Pullback.continuous_proj F E _),
      ?_⟩
    simpa only [hlift] using _root_.Pullback.continuous_lift F E _
  { toFun := toF, invFun := toF, left_inv := hinv, right_inv := hinv,
    continuous_toFun := hcont, continuous_invFun := hcont }

/-- `doubleAlongFoldPullbackSwapLift` covers `TauCeti.DoubleAlong.swap A`. -/
@[simp]
theorem doubleAlongFoldPullbackSwapLift_proj {X : Type u} [TopologicalSpace X] (A : Set X)
    {F : Type*} (E : X → Type*) [TopologicalSpace (TotalSpace F E)]
    (w : TotalSpace F ((TauCeti.DoubleAlong.fold A : TauCeti.DoubleAlong A → X) *ᵖ E)) :
    (doubleAlongFoldPullbackSwapLift A E w).proj = TauCeti.DoubleAlong.swap A w.proj := by
  rw [doubleAlongFoldPullbackSwapLift]; rfl

/-- `doubleAlongFoldPullbackSwapLift` preserves `Bundle.Pullback.lift`. -/
@[simp]
theorem doubleAlongFoldPullbackSwapLift_lift {X : Type u} [TopologicalSpace X] (A : Set X)
    {F : Type*} (E : X → Type*) [TopologicalSpace (TotalSpace F E)]
    (w : TotalSpace F ((TauCeti.DoubleAlong.fold A : TauCeti.DoubleAlong A → X) *ᵖ E)) :
    Bundle.Pullback.lift (TauCeti.DoubleAlong.fold A : TauCeti.DoubleAlong A → X)
        (doubleAlongFoldPullbackSwapLift A E w) =
      Bundle.Pullback.lift (TauCeti.DoubleAlong.fold A : TauCeti.DoubleAlong A → X) w := by
  rw [doubleAlongFoldPullbackSwapLift]
  exact Bundle.TotalSpace.ext (TauCeti.DoubleAlong.fold_swap A w.proj)
    (cast_heq (congrArg E (TauCeti.DoubleAlong.fold_swap A w.proj).symm) w.2)

private theorem doubleAlongFoldPullbackSwapLift_invol {X : Type u} [TopologicalSpace X] (A : Set X)
    {F : Type*} (E : X → Type*) [TopologicalSpace (TotalSpace F E)]
    (w : TotalSpace F ((TauCeti.DoubleAlong.fold A : TauCeti.DoubleAlong A → X) *ᵖ E)) :
    doubleAlongFoldPullbackSwapLift A E (doubleAlongFoldPullbackSwapLift A E w) = w := by
  apply Bundle.Pullback.totalSpace_ext
  · rw [doubleAlongFoldPullbackSwapLift_proj, doubleAlongFoldPullbackSwapLift_proj,
      TauCeti.DoubleAlong.swap_swap]
  · rw [doubleAlongFoldPullbackSwapLift_lift, doubleAlongFoldPullbackSwapLift_lift]

/-- `doubleAlongFoldPullbackSwapLift` is its own inverse. -/
@[simp]
theorem doubleAlongFoldPullbackSwapLift_symm {X : Type u} [TopologicalSpace X] (A : Set X)
    {F : Type*} (E : X → Type*) [TopologicalSpace (TotalSpace F E)] :
    (doubleAlongFoldPullbackSwapLift (F := F) A E).symm =
      doubleAlongFoldPullbackSwapLift (F := F) A E :=
  Homeomorph.ext fun w ↦ (doubleAlongFoldPullbackSwapLift A E).symm_apply_eq.mpr
    (doubleAlongFoldPullbackSwapLift_invol A E w).symm

section SwapLiftAssociated

variable {X : Type u} [TopologicalSpace X] (A : Set X) {G F : Type*}
  [Group G] [TopologicalSpace G] (P : X → Type*) [TopologicalSpace (TotalSpace G P)]
  [∀ x, TopologicalSpace (P x)] [FiberBundle G P] [∀ x, Nonempty (P x)]
  [∀ x, MulAction Gᵐᵒᵖ (P x)] [TauCeti.PrincipalBundle G P]
  [TopologicalSpace F] [MulAction G F] [ContinuousSMul G F]

/-- Canonical involutive sheet-swapping lift on the associated bundle of `(fold A) *ᵖ P`. -/
noncomputable def doubleAlongAssociatedBundleSwapLift :
    TotalSpace F (TauCeti.AssociatedBundle G
        ((TauCeti.DoubleAlong.fold A : TauCeti.DoubleAlong A → X) *ᵖ P) F) ≃ₜ
      TotalSpace F (TauCeti.AssociatedBundle G
        ((TauCeti.DoubleAlong.fold A : TauCeti.DoubleAlong A → X) *ᵖ P) F) :=
  ((TauCeti.AssociatedBundle.pullbackHomeomorph
        (G := G) (P := P) (F := F) (TauCeti.DoubleAlong.fold A)).trans
      (doubleAlongFoldPullbackSwapLift A (TauCeti.AssociatedBundle G P F))).trans
    (TauCeti.AssociatedBundle.pullbackHomeomorph
        (G := G) (P := P) (F := F) (TauCeti.DoubleAlong.fold A)).symm

/-- `doubleAlongAssociatedBundleSwapLift` covers `TauCeti.DoubleAlong.swap A`. -/
@[simp]
theorem doubleAlongAssociatedBundleSwapLift_proj (w : TotalSpace F (TauCeti.AssociatedBundle G
      ((TauCeti.DoubleAlong.fold A : TauCeti.DoubleAlong A → X) *ᵖ P) F)) :
    (doubleAlongAssociatedBundleSwapLift A P (G := G) (F := F) w).proj =
      TauCeti.DoubleAlong.swap A w.proj := by
  dsimp only [doubleAlongAssociatedBundleSwapLift, Homeomorph.trans_apply]
  rw [TauCeti.AssociatedBundle.pullbackHomeomorph_symm_proj,
    doubleAlongFoldPullbackSwapLift_proj, TauCeti.AssociatedBundle.pullbackHomeomorph_proj]

/-- `doubleAlongAssociatedBundleSwapLift` is an involution under `Homeomorph.trans`. -/
@[simp]
theorem doubleAlongAssociatedBundleSwapLift_trans_self :
    (doubleAlongAssociatedBundleSwapLift A P (G := G) (F := F)).trans
        (doubleAlongAssociatedBundleSwapLift A P (G := G) (F := F)) = Homeomorph.refl _ := by
  refine Homeomorph.ext fun w ↦ ?_
  dsimp only [doubleAlongAssociatedBundleSwapLift, Homeomorph.trans_apply,
    Homeomorph.refl_apply, id_eq]
  simp only [Homeomorph.apply_symm_apply]
  exact (TauCeti.AssociatedBundle.pullbackHomeomorph
    (G := G) (P := P) (F := F) (TauCeti.DoubleAlong.fold A)).symm_apply_eq.mpr
    (doubleAlongFoldPullbackSwapLift_invol A (TauCeti.AssociatedBundle G P F) _)

/-- `doubleAlongAssociatedBundleSwapLift` is its own inverse. -/
@[simp]
theorem doubleAlongAssociatedBundleSwapLift_symm :
    (doubleAlongAssociatedBundleSwapLift A P (G := G) (F := F)).symm =
      doubleAlongAssociatedBundleSwapLift A P (G := G) (F := F) :=
  Homeomorph.ext fun w ↦
    (doubleAlongAssociatedBundleSwapLift A P (G := G) (F := F)).symm_apply_eq.mpr
      (DFunLike.congr_fun
        (doubleAlongAssociatedBundleSwapLift_trans_self A P (G := G) (F := F)) w).symm

/-- `(doubleAlongAssociatedBundleSwapLift A P).toContinuousMap` squares to `ContinuousMap.id`. -/
@[simp]
theorem doubleAlongAssociatedBundleSwapLift_toContinuousMap_comp_self :
    (doubleAlongAssociatedBundleSwapLift A P (G := G) (F := F)).toContinuousMap.comp
        (doubleAlongAssociatedBundleSwapLift A P (G := G) (F := F)).toContinuousMap =
      ContinuousMap.id _ := by
  rw [← Homeomorph.toContinuousMap_trans, doubleAlongAssociatedBundleSwapLift_trans_self,
    Homeomorph.toContinuousMap_refl]

/-- Compact-open intertwining between `doubleAlongAssociatedBundleSwapLift` and
`doubleAlongFoldPullbackSwapLift`. -/
theorem doubleAlongAssociatedBundleSwapLift_intertwines_pullbackHomeomorph :
    (TauCeti.AssociatedBundle.pullbackHomeomorph
          (G := G) (P := P) (F := F) (TauCeti.DoubleAlong.fold A)).toContinuousMap.comp
        (doubleAlongAssociatedBundleSwapLift A P (G := G) (F := F)).toContinuousMap =
      (doubleAlongFoldPullbackSwapLift A (TauCeti.AssociatedBundle G P F)).toContinuousMap.comp
        (TauCeti.AssociatedBundle.pullbackHomeomorph
          (G := G) (P := P) (F := F) (TauCeti.DoubleAlong.fold A)).toContinuousMap := by
  refine ContinuousMap.ext fun w ↦ ?_
  simp [doubleAlongAssociatedBundleSwapLift, Homeomorph.toContinuousMap_apply]

/-- Over the gluing locus `A`, `doubleAlongAssociatedBundleSwapLift` fixes every fiber point. -/
theorem doubleAlongAssociatedBundleSwapLift_fixed_of_mem {w : TotalSpace F
      (TauCeti.AssociatedBundle G ((TauCeti.DoubleAlong.fold A :
        TauCeti.DoubleAlong A → X) *ᵖ P) F)}
    (hw : TauCeti.DoubleAlong.fold A w.proj ∈ A) :
    doubleAlongAssociatedBundleSwapLift A P (G := G) (F := F) w = w := by
  apply (TauCeti.AssociatedBundle.pullbackHomeomorph
    (G := G) (P := P) (F := F) (TauCeti.DoubleAlong.fold A)).injective
  rw [doubleAlongAssociatedBundleSwapLift]
  simp only [Homeomorph.trans_apply, Homeomorph.apply_symm_apply]
  apply Bundle.Pullback.totalSpace_ext
  · simpa only [doubleAlongFoldPullbackSwapLift_proj,
      TauCeti.AssociatedBundle.pullbackHomeomorph_proj] using
      (TauCeti.DoubleAlong.swap_eq_self_iff A w.proj).mpr hw
  · exact doubleAlongFoldPullbackSwapLift_lift A (TauCeti.AssociatedBundle G P F) _

end SwapLiftAssociated

/-- Under `doubleAlongFoldTrivialPullbackHomeomorph`, the sheet-swapping lift on the pullback of
`Bundle.Trivial X G` acts as `(z, v) ↦ (swap A z, v)`. -/
theorem doubleAlongAssociatedBundleSwapLift_trivial_apply {X : Type u} [TopologicalSpace X]
    (A : Set X) (G F : Type*) [Group G] [TopologicalSpace G] [TopologicalSpace F]
    [MulAction G F] [ContinuousSMul G F] (w : TotalSpace F (TauCeti.AssociatedBundle G
      ((TauCeti.DoubleAlong.fold A : TauCeti.DoubleAlong A → X) *ᵖ (Bundle.Trivial X G)) F)) :
    doubleAlongFoldTrivialPullbackHomeomorph A G F
        (doubleAlongAssociatedBundleSwapLift A (Bundle.Trivial X G) (G := G) (F := F) w) =
      (TauCeti.DoubleAlong.swap A (doubleAlongFoldTrivialPullbackHomeomorph A G F w).1,
        (doubleAlongFoldTrivialPullbackHomeomorph A G F w).2) := by
  simp only [doubleAlongFoldTrivialPullbackHomeomorph, doubleAlongAssociatedBundleSwapLift,
    Homeomorph.trans_apply, Homeomorph.apply_symm_apply]
  refine Prod.ext rfl ?_
  rw [pullbackTrivialAssociatedHomeomorph_snd, pullbackTrivialAssociatedHomeomorph_snd,
    doubleAlongFoldPullbackSwapLift_lift]

end TrivialAndSwapLift

/-! ### 6. Non-degenerate witness on the doubled unit interval -/

section IntervalDoubleWitness

/-- The boundary `{0, 1}` of the closed unit interval `unitInterval`. -/
def intervalBoundary : Set unitInterval := {0, 1}

/-- Definitional unfolding of `intervalBoundary`. -/
theorem intervalBoundary_def : intervalBoundary = ({0, 1} : Set unitInterval) := by
  rw [intervalBoundary]

/-- Membership characterization for `intervalBoundary`. -/
@[simp]
theorem mem_intervalBoundary_iff {t : unitInterval} : t ∈ intervalBoundary ↔ t = 0 ∨ t = 1 :=
  Iff.rfl

/-- The boundary `{0, 1} ⊆ unitInterval` is closed. -/
theorem intervalBoundary_isClosed : IsClosed intervalBoundary :=
  (isClosed_singleton (x := (0 : unitInterval))).union isClosed_singleton

/-- The boundary `{0, 1} ⊆ unitInterval` is nonempty. -/
theorem intervalBoundary_nonempty : intervalBoundary.Nonempty := Set.insert_nonempty 0 {1}

/-- The midpoint `1 / 2` of `unitInterval`. -/
noncomputable def intervalMidpoint : unitInterval := ⟨(1 : ℝ) / 2, by norm_num, by norm_num⟩

/-- Real coercion of `intervalMidpoint`. -/
@[simp]
theorem coe_intervalMidpoint : (intervalMidpoint : ℝ) = (1 : ℝ) / 2 := by rw [intervalMidpoint]

/-- The midpoint `1 / 2` does not lie in `intervalBoundary = {0, 1}`. -/
theorem intervalMidpoint_not_mem_intervalBoundary : intervalMidpoint ∉ intervalBoundary := by
  rintro (h0 | h1)
  · have hval : ((1 : ℝ) / 2) = 0 := congrArg Subtype.val h0; norm_num at hval
  · have hval : ((1 : ℝ) / 2) = 1 := congrArg Subtype.val h1; norm_num at hval

/-- Non-degenerate gluing, separation, and nontrivial sheet-swap witness on the doubled unit
interval `TauCeti.DoubleAlong ({0, 1} : Set unitInterval)`. -/
private theorem intervalDouble_gluing_witness :
    TauCeti.DoubleAlong.inl ({0, 1} : Set unitInterval) 0 =
      TauCeti.DoubleAlong.inr ({0, 1} : Set unitInterval) 0 ∧
    TauCeti.DoubleAlong.inl ({0, 1} : Set unitInterval) 1 =
      TauCeti.DoubleAlong.inr ({0, 1} : Set unitInterval) 1 ∧
    TauCeti.DoubleAlong.inl ({0, 1} : Set unitInterval) intervalMidpoint ≠
      TauCeti.DoubleAlong.inr ({0, 1} : Set unitInterval) intervalMidpoint ∧
    TauCeti.DoubleAlong.swap ({0, 1} : Set unitInterval) ≠
      Homeomorph.refl (TauCeti.DoubleAlong ({0, 1} : Set unitInterval)) := by
  have h0 := (TauCeti.DoubleAlong.inl_eq_inr_iff ({0, 1} : Set unitInterval)).mpr ⟨rfl, Or.inl rfl⟩
  have h1 := (TauCeti.DoubleAlong.inl_eq_inr_iff ({0, 1} : Set unitInterval)).mpr ⟨rfl, Or.inr rfl⟩
  have hmid : TauCeti.DoubleAlong.inl ({0, 1} : Set unitInterval) intervalMidpoint ≠
      TauCeti.DoubleAlong.inr ({0, 1} : Set unitInterval) intervalMidpoint := fun heq ↦
    intervalMidpoint_not_mem_intervalBoundary
      ((TauCeti.DoubleAlong.inl_eq_inr_iff ({0, 1} : Set unitInterval)).mp heq).2
  refine ⟨h0, h1, hmid, fun heq ↦ ?_⟩
  have hpt := DFunLike.congr_fun heq
    (TauCeti.DoubleAlong.inl ({0, 1} : Set unitInterval) intervalMidpoint)
  rw [TauCeti.DoubleAlong.swap_inl, Homeomorph.refl_apply] at hpt
  exact hmid hpt.symm

/-- Concrete non-degenerate witness doubling `unitInterval` along its closed nonempty boundary
`{0, 1}` and pulling back the trivial principal `Circle`-bundle `Bundle.Trivial unitInterval Circle`
with fiber `Circle` along `TauCeti.DoubleAlong.fold ({0, 1} : Set unitInterval)`. -/
private theorem intervalDouble_trivialBundle_witness :
    let A : Set unitInterval := {0, 1}
    let foldA := TauCeti.DoubleAlong.fold A
    let ePull := TauCeti.AssociatedBundle.pullbackHomeomorph
      (G := Circle) (P := Bundle.Trivial unitInterval Circle) (F := Circle) foldA
    let eTriv := doubleAlongFoldTrivialPullbackHomeomorph A Circle Circle
    let eSwap := doubleAlongAssociatedBundleSwapLift A (Bundle.Trivial unitInterval Circle)
      (G := Circle) (F := Circle)
    (TauCeti.DoubleAlong.inl A 0 = TauCeti.DoubleAlong.inr A 0 ∧
      TauCeti.DoubleAlong.inl A 1 = TauCeti.DoubleAlong.inr A 1 ∧
      TauCeti.DoubleAlong.inl A intervalMidpoint ≠ TauCeti.DoubleAlong.inr A intervalMidpoint ∧
      TauCeti.DoubleAlong.swap A ≠ Homeomorph.refl (TauCeti.DoubleAlong A)) ∧
    (CompactSpace (TauCeti.DoubleAlong A) ∧ ConnectedSpace (TauCeti.DoubleAlong A) ∧
      T2Space (TauCeti.DoubleAlong A) ∧ (Set.univ : Set (TauCeti.DoubleAlong A)).Nonempty ∧
      IsCompact (Set.univ : Set (TauCeti.DoubleAlong A)) ∧
      IsConnected (Set.univ : Set (TauCeti.DoubleAlong A)) ∧
      IsClosedEmbedding (TauCeti.DoubleAlong.inl A) ∧
      IsClosedEmbedding (TauCeti.DoubleAlong.inr A)) ∧
    ((Homeomorph.bilateralCompactOpen :
        TopologicalSpace (TauCeti.DoubleAlong A ≃ₜ TauCeti.DoubleAlong A)) =
      Homeomorph.forwardCompactOpen) ∧
    IsHomeomorphicTrivialFiberBundle Circle
      (Bundle.TotalSpace.proj : TotalSpace Circle (TauCeti.AssociatedBundle Circle
        ((foldA : TauCeti.DoubleAlong A → unitInterval) *ᵖ
          (Bundle.Trivial unitInterval Circle)) Circle) → TauCeti.DoubleAlong A) ∧
    (ePull.symm.toContinuousMap.comp ePull.toContinuousMap = ContinuousMap.id _ ∧
      ePull.toContinuousMap.comp ePull.symm.toContinuousMap = ContinuousMap.id _ ∧
      eTriv.toContinuousMap =
        (pullbackTrivialAssociatedHomeomorph
            (B := unitInterval) (G := Circle) (F := Circle) foldA).toContinuousMap.comp
          ePull.toContinuousMap ∧
      eSwap.toContinuousMap.comp eSwap.toContinuousMap = ContinuousMap.id _ ∧
      eSwap ≠ Homeomorph.refl _) := by
  dsimp only
  refine ⟨intervalDouble_gluing_witness,
    doubleAlong_compactConnected_continuum intervalBoundary_isClosed intervalBoundary_nonempty,
    doubleAlong_bilateralCompactOpen_eq_forwardCompactOpen intervalBoundary_isClosed,
    doubleAlongFoldTrivialPullback_isHomeomorphicTrivialBundle
      ({0, 1} : Set unitInterval) Circle Circle,
    pullbackHomeomorph_symm_toContinuousMap_comp _,
    pullbackHomeomorph_toContinuousMap_comp_symm _,
    doubleAlongFoldTrivialPullbackHomeomorph_toContinuousMap
      ({0, 1} : Set unitInterval) Circle Circle,
    doubleAlongAssociatedBundleSwapLift_toContinuousMap_comp_self
      ({0, 1} : Set unitInterval) (Bundle.Trivial unitInterval Circle), ?_⟩
  intro hswap_eq
  let w0 := (doubleAlongFoldTrivialPullbackHomeomorph
    ({0, 1} : Set unitInterval) Circle Circle).symm
    (TauCeti.DoubleAlong.inl ({0, 1} : Set unitInterval) intervalMidpoint, (1 : Circle))
  have hpt := congrArg Bundle.TotalSpace.proj (DFunLike.congr_fun hswap_eq w0)
  have hw0 : w0.proj = TauCeti.DoubleAlong.inl ({0, 1} : Set unitInterval) intervalMidpoint := by
    simp [w0]
  simp only [doubleAlongAssociatedBundleSwapLift_proj, Homeomorph.refl_apply, id_eq, hw0,
    TauCeti.DoubleAlong.swap_inl] at hpt
  exact intervalDouble_gluing_witness.2.2.1 hpt.symm

end IntervalDoubleWitness

end PaperLib.Topology.DoubleBundle
