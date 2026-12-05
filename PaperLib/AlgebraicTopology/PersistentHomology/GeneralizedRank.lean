module

public import PaperLib.AlgebraicTopology.PersistentHomology.RankInvariant
public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import Mathlib.Algebra.Category.ModuleCat.Limits
public import Mathlib.CategoryTheory.Limits.Connected
public import Mathlib.CategoryTheory.Limits.Final

import PaperLib.AlgebraicTopology.PersistentHomology.FiberedBarcode
import Mathlib.CategoryTheory.Limits.Final.Connected
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dimension.LinearMap

/-!
# Generalized Rank Invariant, Initial/Final Fences, and Erosion Distance

This module formalizes the canonical limit-to-colimit morphism over connected indexing categories,
the Kim–Mémoli generalized rank invariant for multiparameter persistence modules over
poset-connected
subposets, initial/final fence reduction, categorical interleaving erosion factorization,
order-convex interval thickenings in ordered additive groups, the Kim–Mémoli erosion extended
pseudometric with interleaving stability, and explicit multiparameter separation witnesses, all
under standard Lean axioms.

## Main definitions

- `PaperLib.CategoryTheory.Limits.limitToColimit`: canonical morphism `limit F ⟶ colimit F` for a
  diagram `F : J ⥤ C` over a connected indexing category `J`.
- `PaperLib.CategoryTheory.subposetInclusion`, `PaperLib.CategoryTheory.subposetInclusionMono`:
  subposet inclusion functors `I ⥤ P` and `J ⥤ I` for `J ⊆ I ⊆ P`.
- `PaperLib.CategoryTheory.generalizedRank`, `PaperLib.CategoryTheory.generalizedRankFin`: cardinal
  and natural-number Kim–Mémoli generalized rank invariants over poset-connected subposets.
- `PaperLib.CategoryTheory.Preorder.intervalThickening`: order-convex `v`-thickening `I^v` in a
  partially ordered commutative additive group.
- `PaperLib.CategoryTheory.IsErosion`, `PaperLib.CategoryTheory.erosionDist`: `ε`-erosions and
  the Kim–Mémoli erosion distance `d_E(M, N) ∈ ℝ≥0∞` on `(ι → ℝ) ⥤ ModuleCat.{w} K`.

## Main results

- `PaperLib.CategoryTheory.Limits.limMap_comp_limitToColimit`,
  `PaperLib.CategoryTheory.Limits.limitToColimit_congr_iso`,
  `PaperLib.CategoryTheory.Limits.isIso_limitToColimit_const`,
  `PaperLib.CategoryTheory.Limits.limitToColimit_eq_pre`,
  `PaperLib.CategoryTheory.Limits.limitToColimit_eq_initial_final_hom`: naturality, constant
  diagrams, whiskering, and initial/final functor factorizations for `limitToColimit`.
- `PaperLib.Set.IsPosetConnected.isConnected`,
  `PaperLib.CategoryTheory.isConnected_subtype_iff_isPosetConnected`: equivalence between
  poset-connectedness and categorical connectedness of a subposet.
- `PaperLib.CategoryTheory.generalizedRank_congr_iso`,
  `PaperLib.CategoryTheory.generalizedRank_mono`,
  `PaperLib.CategoryTheory.generalizedRank_biprod`,
  `PaperLib.CategoryTheory.generalizedRank_intervalModule`: isomorphism invariance, antitonicity,
  direct-sum additivity, and interval-module indicator formula.
- `PaperLib.CategoryTheory.generalizedRank_eq_rankInvariant_of_least_greatest`,
  `PaperLib.CategoryTheory.generalizedRank_Icc`,
  `PaperLib.CategoryTheory.generalizedRank_eq_of_initial_of_final`,
  `PaperLib.CategoryTheory.generalizedRank_eq_of_initial_and_final`: agreement with
  `PaperLib.CategoryTheory.rankInvariant` on bounded subposets and initial/final fence reduction.
- `PaperLib.CategoryTheory.Limits.limitToColimit_factor_of_interleaving_maps`,
  `PaperLib.Set.IsPosetConnected.intervalThickening`,
  `PaperLib.CategoryTheory.generalizedRank_intervalThickening_le_of_interleaving`: categorical
  erosion factorization and ordered-group thickening erosion bounds.
- `PaperLib.CategoryTheory.erosionDist_eq_zero_of_iso`,
  `PaperLib.CategoryTheory.erosionDist_comm`, `PaperLib.CategoryTheory.erosionDist_triangle`,
  `PaperLib.CategoryTheory.erosionDist_le_diagInterleavingDist`: extended pseudometric axioms and
  Kim–Mémoli interleaving stability `erosionDist M N ≤ diagInterleavingDist M N`.
- `PaperLib.CategoryTheory.generalizedRank_threeLineModule_ne_biprod`,
  `PaperLib.CategoryTheory.erosionDist_intervalModule_Ici_add_diagShiftRay`,
  `PaperLib.CategoryTheory.erosionDist_intervalModule_Ici_empty`: multiparameter separation
  witnesses beyond the pairwise rank invariant and exact finite/infinite erosion distances.

## References

- Woojin Kim and Facundo Mémoli, *Generalized persistence diagrams for persistence modules over
  posets*, Journal of Applied and Computational Topology, 2021, doi:10.1007/s41468-021-00075-1,
  arXiv:1810.11517.
- Magnus Bakke Botnan and Michael Lesnick, *An introduction to multiparameter persistence*,
  EMS Series of Congress Reports, 2023, doi:10.4171/ecr/19/4, arXiv:2203.14289.
-/

public section
open scoped NNReal ENNReal
universe v₁ v₂ u₁ u₂ w u v
namespace PaperLib.CategoryTheory
open _root_.CategoryTheory _root_.CategoryTheory.Limits PaperLib.Set
namespace Limits

section ConnectedLimitToColimit
variable {J : Type v₁} [Category.{u₁} J] {C : Type u} [Category.{v} C]
private lemma limit_π_comp_colimit_ι_eq (F : J ⥤ C) [IsConnected J] [HasLimit F] [HasColimit F]
    (j₁ j₂ : J) : limit.π F j₁ ≫ colimit.ι F j₁ = limit.π F j₂ ≫ colimit.ι F j₂ :=
  constant_of_preserves_morphisms (fun j ↦ limit.π F j ≫ colimit.ι F j)
    (fun _ _ f ↦ by rw [← colimit.w F f, ← Category.assoc, limit.w]) j₁ j₂

/-- Canonical limit-to-colimit morphism `limit F ⟶ colimit F` over a connected shape `J`. -/
noncomputable def limitToColimit (F : J ⥤ C) [IsConnected J] [HasLimit F] [HasColimit F] :
    limit F ⟶ colimit F :=
  limit.π F (Classical.arbitrary J) ≫ colimit.ι F (Classical.arbitrary J)

/-- Definitional unfolding of `PaperLib.CategoryTheory.Limits.limitToColimit`. -/
lemma limitToColimit_def (F : J ⥤ C) [IsConnected J] [HasLimit F] [HasColimit F] :
    limitToColimit F =
      limit.π F (Classical.arbitrary J) ≫ colimit.ι F (Classical.arbitrary J) := by rfl

/-- Evaluation of `limitToColimit F` through any object `j : J`. -/
theorem limitToColimit_eq (F : J ⥤ C) [IsConnected J] [HasLimit F] [HasColimit F] (j : J) :
    limitToColimit F = limit.π F j ≫ colimit.ι F j :=
  limit_π_comp_colimit_ι_eq F (Classical.arbitrary J) j

/-- Naturality of `limitToColimit` with respect to natural transformations `α : F ⟶ G`. -/
@[reassoc] theorem limMap_comp_limitToColimit {F G : J ⥤ C} [IsConnected J]
    [HasLimit F] [HasColimit F] [HasLimit G] [HasColimit G] (α : F ⟶ G) :
    limMap α ≫ limitToColimit G = limitToColimit F ≫ colimMap α := by
  let j := Classical.arbitrary J
  rw [limitToColimit_eq G j, limitToColimit_eq F j, ← Category.assoc, limMap_π,
    Category.assoc, Category.assoc, ι_colimMap]

/-- Transport of `limitToColimit` along a natural isomorphism `e : F ≅ G`. -/
theorem limitToColimit_congr_iso {F G : J ⥤ C} [IsConnected J] [HasLimit F] [HasColimit F]
    [HasLimit G] [HasColimit G] (e : F ≅ G) :
    limitToColimit F = limMap e.hom ≫ limitToColimit G ≫ colimMap e.inv := by
  have hid : colimMap e.hom ≫ colimMap e.inv = 𝟙 (colimit F) := colimit.hom_ext fun j ↦ by
    rw [ι_colimMap_assoc, ι_colimMap, ← Category.assoc, ← NatTrans.comp_app, e.hom_inv_id,
      NatTrans.id_app, Category.id_comp, Category.comp_id]
  rw [← Category.assoc, limMap_comp_limitToColimit e.hom, Category.assoc, hid, Category.comp_id]

/-- Factorization of `limitToColimit ((Functor.const J).obj X)` through constant-cone isos. -/
theorem limitToColimit_const (J : Type v₁) [Category.{u₁} J] [IsConnected J] (X : C) :
    limitToColimit ((Functor.const J).obj X) =
      (IsLimit.conePointUniqueUpToIso (limit.isLimit _) (isLimitConstCone J X)).hom ≫
        (IsColimit.coconePointUniqueUpToIso (isColimitConstCocone J X)
          (colimit.isColimit _)).hom := by
  let j := Classical.arbitrary J
  have hπ := IsLimit.conePointUniqueUpToIso_hom_comp
    (limit.isLimit ((Functor.const J).obj X)) (isLimitConstCone J X) j
  have hι := IsColimit.comp_coconePointUniqueUpToIso_hom
    (isColimitConstCocone J X) (colimit.isColimit ((Functor.const J).obj X)) j
  simp only [limit.cone_π, constCone_pt, constCone_π, NatTrans.id_app,
    colimit.cocone_ι, constCocone_pt, constCocone_ι] at hπ hι
  dsimp at hπ hι; rw [Category.comp_id] at hπ; rw [Category.id_comp] at hι
  rw [limitToColimit_eq _ j, hπ, hι]

/-- For connected `J`, `limitToColimit ((Functor.const J).obj X)` is an isomorphism. -/
theorem isIso_limitToColimit_const (J : Type v₁) [Category.{u₁} J] [IsConnected J] (X : C) :
    IsIso (limitToColimit ((Functor.const J).obj X)) := by
  rw [limitToColimit_const J X]; infer_instance

/-- Whiskering functoriality along `G : K ⥤ J` between connected shapes. -/
theorem limitToColimit_eq_pre {K : Type v₂} [Category.{u₂} K] [IsConnected K] [IsConnected J]
    (G : K ⥤ J) (F : J ⥤ C) [HasLimit F] [HasColimit F] [HasLimit (G ⋙ F)] [HasColimit (G ⋙ F)] :
    limitToColimit F = limit.pre F G ≫ limitToColimit (G ⋙ F) ≫ colimit.pre F G := by
  let k := Classical.arbitrary K
  rw [limitToColimit_eq F (G.obj k), limitToColimit_eq (G ⋙ F) k, Category.assoc,
    colimit.ι_pre, ← Category.assoc, limit.pre_π]

/-- The domain of an initial functor into a connected category is connected. -/
theorem isConnected_of_initial {K : Type v₂} [Category.{u₂} K] [IsConnected J]
    (L : K ⥤ J) [Functor.Initial L] : IsConnected K :=
  (isConnected_iff_initial_of_unique
    (L ⋙ (Functor.const J).obj (Discrete.mk (PUnit.unit : PUnit.{1})))).mpr
    (Functor.initial_comp L _)

/-- The domain of a final functor into a connected category is connected. -/
theorem isConnected_of_final {K : Type v₂} [Category.{u₂} K] [IsConnected J]
    (U : K ⥤ J) [Functor.Final U] : IsConnected K :=
  (isConnected_iff_final_of_unique
    (U ⋙ (Functor.const J).obj (Discrete.mk (PUnit.unit : PUnit.{1})))).mpr
    (Functor.final_comp U _)

/-- If `L : K ⥤ J'` and `L ⋙ H : K ⥤ J` are initial, then `limit.pre F H` is an iso. -/
theorem isIso_limit_pre_of_initial_comp {K J' : Type*} [Category* K] [Category* J']
    (L : K ⥤ J') (H : J' ⥤ J) (F : J ⥤ C) [Functor.Initial L] [hLH : Functor.Initial (L ⋙ H)]
    [HasLimit F] [HasLimit (H ⋙ F)] : IsIso (limit.pre F H) := by
  have : IsIso (limit.pre F H ≫ limit.pre (H ⋙ F) L) := by rw [limit.pre_pre]; infer_instance
  exact IsIso.of_isIso_comp_right (limit.pre F H) (limit.pre (H ⋙ F) L)

/-- If `U : K ⥤ J'` and `U ⋙ H : K ⥤ J` are final, then `colimit.pre F H` is an iso. -/
theorem isIso_colimit_pre_of_final_comp {K J' : Type*} [Category* K] [Category* J']
    (U : K ⥤ J') (H : J' ⥤ J) (F : J ⥤ C) [Functor.Final U] [hUH : Functor.Final (U ⋙ H)]
    [HasColimit F] [HasColimit (H ⋙ F)] : IsIso (colimit.pre F H) := by
  have : IsIso (colimit.pre (H ⋙ F) U ≫ colimit.pre F H) := by rw [colimit.pre_pre]; infer_instance
  exact IsIso.of_isIso_comp_left (colimit.pre (H ⋙ F) U) (colimit.pre F H)

/-- Factorization of `limitToColimit F` through `Functor.Initial.limitIso` and `Final.colimitIso`.
-/
theorem limitToColimit_eq_initial_final_hom {K₁ K₂ : Type*} [Category* K₁] [Category* K₂]
    [IsConnected J] (L : K₁ ⥤ J) (U : K₂ ⥤ J) (F : J ⥤ C) [Functor.Initial L] [Functor.Final U]
    [HasLimit F] [HasColimit F] [HasLimit (L ⋙ F)] [HasColimit (U ⋙ F)]
    {l : K₁} {u : K₂} (f : L.obj l ⟶ U.obj u) :
    limitToColimit F = (Functor.Initial.limitIso L F).inv ≫
      (limit.π (L ⋙ F) l ≫ F.map f ≫ colimit.ι (U ⋙ F) u) ≫
      (Functor.Final.colimitIso U F).hom := by
  rw [limitToColimit_eq F (U.obj u)]
  simp only [Functor.Initial.limitIso_inv, Functor.Final.colimitIso_hom, Category.assoc,
    colimit.ι_pre, limit.pre_π_assoc, limit.w_assoc]
end ConnectedLimitToColimit
end Limits
end PaperLib.CategoryTheory

namespace PaperLib.Set
open _root_.CategoryTheory

/-- Every poset-connected subset `I : Set P` yields a connected subtype category `I`. -/
lemma IsPosetConnected.isConnected {P : Type v} [Preorder P] {I : Set P}
    (hI : IsPosetConnected I) : IsConnected I := by
  let _ : Nonempty I := ⟨⟨hI.nonempty.some, hI.nonempty.some_mem⟩⟩
  refine zigzag_isConnected fun a b ↦ ?_
  have haux : ∀ u v : I, Relation.EqvGen (fun p q : I ↦ (p : P) ≤ q) u v → Zigzag u v := by
    intro u v huv; induction huv with
    | rel _ _ hle => exact Zigzag.of_hom (homOfLE hle)
    | refl _ => exact Zigzag.refl _
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  exact haux a b (hI.eqvGen a.2 b.2)

end PaperLib.Set

namespace PaperLib.CategoryTheory
open _root_.CategoryTheory _root_.CategoryTheory.Limits PaperLib.Set PaperLib.CategoryTheory.Limits

section SubposetAndGeneralizedRank
variable {P : Type v} [Preorder P]
/-- Inclusion diagram functor `I ⥤ P` from a subposet `I : Set P` into `P`. -/
@[expose] def subposetInclusion (I : Set P) : Preorder.Diagram I P :=
  { obj := fun x ↦ x.1, map := fun h ↦ homOfLE h.le }

/-- Definitional unfolding of `PaperLib.CategoryTheory.subposetInclusion`. -/
lemma subposetInclusion_def (I : Set P) :
    subposetInclusion I = { obj := fun x ↦ x.1, map := fun h ↦ homOfLE h.le } := by rfl

/-- Object evaluation of `PaperLib.CategoryTheory.subposetInclusion`. -/
@[simp, grind =] lemma subposetInclusion_obj (I : Set P) (x : I) :
    (subposetInclusion I).obj x = x.1 := by rfl

/-- Morphism evaluation of `PaperLib.CategoryTheory.subposetInclusion`. -/
@[simp] lemma subposetInclusion_map (I : Set P) {x y : I} (h : x ⟶ y) :
    (subposetInclusion I).map h = homOfLE h.le := by rfl

/-- Inclusion diagram functor `J ⥤ I` between subposets `J ⊆ I` of `P`. -/
@[expose] def subposetInclusionMono {J I : Set P} (hJI : J ⊆ I) : Preorder.Diagram J I :=
  { obj := fun x ↦ ⟨x.1, hJI x.2⟩, map := fun h ↦ homOfLE h.le }

/-- Definitional unfolding of `PaperLib.CategoryTheory.subposetInclusionMono`. -/
lemma subposetInclusionMono_def {J I : Set P} (hJI : J ⊆ I) :
    subposetInclusionMono hJI =
      { obj := fun x ↦ ⟨x.1, hJI x.2⟩, map := fun h ↦ homOfLE h.le } := by rfl

/-- Object evaluation of `PaperLib.CategoryTheory.subposetInclusionMono`. -/
@[simp, grind =] lemma subposetInclusionMono_obj {J I : Set P} (hJI : J ⊆ I) (x : J) :
    (subposetInclusionMono hJI).obj x = ⟨x.1, hJI x.2⟩ := by rfl

/-- Morphism evaluation of `PaperLib.CategoryTheory.subposetInclusionMono`. -/
@[simp] lemma subposetInclusionMono_map {J I : Set P} (hJI : J ⊆ I) {x y : J} (h : x ⟶ y) :
    (subposetInclusionMono hJI).map h = homOfLE h.le := by rfl

/-- Composition coherence for `subposetInclusionMono` and `subposetInclusion`. -/
@[simp] lemma subposetInclusionMono_comp_subposetInclusion {J I : Set P} (hJI : J ⊆ I) :
    subposetInclusionMono hJI ⋙ subposetInclusion I = subposetInclusion J := by rfl

/-- Equivalence between categorical connectedness of `I` and `PaperLib.Set.IsPosetConnected I`. -/
theorem isConnected_subtype_iff_isPosetConnected (I : Set P) :
    IsConnected I ↔ IsPosetConnected I := by
  refine ⟨fun _ ↦ ?_, fun hI ↦ hI.isConnected⟩; rw [isPosetConnected_iff]
  refine ⟨⟨(Classical.arbitrary I).1, (Classical.arbitrary I).2⟩, fun x hx y hy ↦ ?_⟩
  have haux : ∀ u v : I, Zigzag u v → Relation.EqvGen (fun p q : I ↦ (p : P) ≤ q) u v := by
    intro u v huv; induction huv with
    | refl => exact Relation.EqvGen.refl _
    | tail _ hz ih =>
      rcases hz with ⟨⟨f⟩⟩ | ⟨⟨f⟩⟩
      · exact Relation.EqvGen.trans _ _ _ ih (Relation.EqvGen.rel _ _ f.le)
      · exact Relation.EqvGen.trans _ _ _ ih
          (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ f.le))
  exact haux ⟨x, hx⟩ ⟨y, hy⟩ (isPreconnected_zigzag _ _)

section RingVar
variable {R : Type u} [Ring R] (M : Preorder.Diagram P (ModuleCat.{w} R)) (I : Set P) [Small.{w} I]
/-- Kim–Mémoli cardinal generalized rank invariant of `M` over poset-connected `I : Set P`. -/
noncomputable def generalizedRank (hI : IsPosetConnected I) : Cardinal :=
  let _ : IsConnected I := hI.isConnected
  Module.rank R (LinearMap.range (limitToColimit (subposetInclusion I ⋙ M)).hom)

/-- Definitional unfolding of `PaperLib.CategoryTheory.generalizedRank`. -/
lemma generalizedRank_def (hI : IsPosetConnected I) : let _ : IsConnected I := hI.isConnected
    generalizedRank M I hI =
      Module.rank R (LinearMap.range (limitToColimit (subposetInclusion I ⋙ M)).hom) := by rfl

/-- Characterization of `generalizedRank` given an ambient `[IsConnected I]` instance. -/
theorem generalizedRank_eq_rank_limitToColimit [IsConnected I] :
    generalizedRank M I ((isConnected_subtype_iff_isPosetConnected I).mp ‹_›) =
      Module.rank R (LinearMap.range (limitToColimit (subposetInclusion I ⋙ M)).hom) := by rfl

/-- Natural-number generalized rank invariant `Cardinal.toNat (generalizedRank M I hI)`. -/
noncomputable def generalizedRankFin (hI : IsPosetConnected I) : ℕ :=
  Cardinal.toNat (generalizedRank M I hI)

/-- Definitional unfolding of `PaperLib.CategoryTheory.generalizedRankFin`. -/
lemma generalizedRankFin_def (hI : IsPosetConnected I) :
    generalizedRankFin M I hI = Cardinal.toNat (generalizedRank M I hI) := by rfl

/-- Identification of `generalizedRankFin` with `Module.finrank` of the limit-to-colimit image. -/
theorem generalizedRankFin_eq_finrank (hI : IsPosetConnected I) :
    let _ : IsConnected I := hI.isConnected
    generalizedRankFin M I hI =
      Module.finrank R (LinearMap.range (limitToColimit (subposetInclusion I ⋙ M)).hom) := by rfl

/-- For any `p ∈ I`, `generalizedRank M I hI ≤ Module.rank R (M.obj p)`. -/
theorem generalizedRank_le_rank_obj (hI : IsPosetConnected I) {p : P} (hp : p ∈ I) :
    generalizedRank M I hI ≤ Module.rank R (M.obj p) := by
  let _ : IsConnected I := hI.isConnected; rw [generalizedRank_def]
  have heq : (limitToColimit (subposetInclusion I ⋙ M)).hom =
      (colimit.ι (subposetInclusion I ⋙ M) ⟨p, hp⟩).hom.comp
        (limit.π (subposetInclusion I ⋙ M) ⟨p, hp⟩).hom := by
    rw [limitToColimit_eq _ ⟨p, hp⟩, ModuleCat.hom_comp]
  rw [heq]; exact (LinearMap.rank_comp_le_left _ _).trans (LinearMap.rank_le_domain _)
end RingVar

section DivRingVar
variable {K : Type u} [DivisionRing K] (M : Preorder.Diagram P (ModuleCat.{w} K))
  (I : Set P) [Small.{w} I] (hI : IsPosetConnected I)
/-- If `M.obj p` is finite-dimensional over `K` for some `p ∈ I`, then `generalizedRank < ℵ₀`. -/
theorem generalizedRank_lt_aleph0_of_finiteDimensional {p : P} (hp : p ∈ I)
    [FiniteDimensional K (M.obj p)] : generalizedRank M I hI < Cardinal.aleph0 :=
  (generalizedRank_le_rank_obj M I hI hp).trans_lt (Module.rank_lt_aleph0 K (M.obj p))

/-- Bridge between `generalizedRankFin` and `generalizedRank` for finite-dimensional stalks. -/
theorem natCast_generalizedRankFin_eq {p : P} (hp : p ∈ I) [FiniteDimensional K (M.obj p)] :
    (generalizedRankFin M I hI : Cardinal) = generalizedRank M I hI :=
  Cardinal.cast_toNat_of_lt_aleph0 (generalizedRank_lt_aleph0_of_finiteDimensional M I hI hp)

/-- For finite-dim `M.obj p` (`p ∈ I`), `generalizedRankFin M I hI ≤ finrank K (M.obj p)`. -/
theorem generalizedRankFin_le_finrank_obj {p : P} (hp : p ∈ I) [FiniteDimensional K (M.obj p)] :
    generalizedRankFin M I hI ≤ Module.finrank K (M.obj p) := by
  rw [← Nat.cast_le (α := Cardinal), natCast_generalizedRankFin_eq M I hI hp,
    Module.finrank, Cardinal.cast_toNat_of_lt_aleph0 (Module.rank_lt_aleph0 K (M.obj p))]
  exact generalizedRank_le_rank_obj M I hI hp
end DivRingVar
end SubposetAndGeneralizedRank

section GeneralizedRankProperties
variable {P : Type v} [Preorder P]
private lemma rank_range_factor_le {R : Type u} [Ring R] {V₁ V₂ W₁ W₂ : Type w}
    [AddCommGroup V₁] [Module R V₁] [AddCommGroup V₂] [Module R V₂]
    [AddCommGroup W₁] [Module R W₁] [AddCommGroup W₂] [Module R W₂]
    (α : V₁ →ₗ[R] W₁) (g : W₁ →ₗ[R] W₂) (β : W₂ →ₗ[R] V₂) :
    Module.rank R (LinearMap.range (β.comp (g.comp α))) ≤ Module.rank R (LinearMap.range g) :=
  (LinearMap.rank_comp_le_right (g.comp α) β).trans (LinearMap.rank_comp_le_left α g)

private lemma rank_range_congr_iso_moduleCat {R : Type u} [Ring R]
    {A B C D : ModuleCat.{w} R} (e₁ : A ≅ B) (e₂ : C ≅ D)
    {f : A ⟶ C} {g : B ⟶ D} (h : f = e₁.hom ≫ g ≫ e₂.inv) :
    Module.rank R (LinearMap.range f.hom) = Module.rank R (LinearMap.range g.hom) := by
  have hcomp : f.hom = (e₂.inv.hom.comp g.hom).comp e₁.hom.hom := by
    rw [h, ModuleCat.hom_comp, ModuleCat.hom_comp, LinearMap.comp_assoc]
  have htop : LinearMap.range e₁.hom.hom = ⊤ :=
    LinearMap.range_eq_top.mpr e₁.toLinearEquiv.surjective
  have hsub : (LinearMap.range g.hom).map e₂.inv.hom = LinearMap.range f.hom := by
    rw [hcomp, LinearMap.range_comp_of_range_eq_top (e₂.inv.hom.comp g.hom) htop,
      LinearMap.range_comp]
  rw [← hsub]; exact ((e₂.symm.toLinearEquiv.submoduleMap (LinearMap.range g.hom)).rank_eq).symm

/-- Natural isomorphism invariance of `PaperLib.CategoryTheory.generalizedRank` over any
ring `R`. -/
theorem generalizedRank_congr_iso {R : Type u} [Ring R]
    {M N : Preorder.Diagram P (ModuleCat.{w} R)} (e : M ≅ N)
    (I : Set P) [Small.{w} I] (hI : IsPosetConnected I) :
    generalizedRank M I hI = generalizedRank N I hI := by
  let _ : IsConnected I := hI.isConnected; rw [generalizedRank_def, generalizedRank_def]
  let ew := Functor.isoWhiskerLeft (subposetInclusion I) e
  exact rank_range_congr_iso_moduleCat (asIso (limMap ew.hom)) (asIso (colimMap ew.inv)).symm
    (by simpa using limitToColimit_congr_iso ew)

/-- Monotonicity: `J ⊆ I` gives `generalizedRank M I hI ≤ generalizedRank M J hJ`. -/
theorem generalizedRank_mono {R : Type u} [Ring R]
    (M : Preorder.Diagram P (ModuleCat.{w} R)) {J I : Set P} [Small.{w} I] [Small.{w} J]
    (hJI : J ⊆ I) (hJ : IsPosetConnected J) (hI : IsPosetConnected I) :
    generalizedRank M I hI ≤ generalizedRank M J hJ := by
  let _ : IsConnected I := hI.isConnected; let _ : IsConnected J := hJ.isConnected
  rw [generalizedRank_def, generalizedRank_def]
  have hcomp : (limitToColimit (subposetInclusion I ⋙ M)).hom =
      (colimit.pre (subposetInclusion I ⋙ M) (subposetInclusionMono hJI)).hom.comp
        ((limitToColimit (subposetInclusion J ⋙ M)).hom.comp
          (limit.pre (subposetInclusion I ⋙ M) (subposetInclusionMono hJI)).hom) := by
    rw [limitToColimit_eq_pre (subposetInclusionMono hJI) (subposetInclusion I ⋙ M),
      ModuleCat.hom_comp, ModuleCat.hom_comp]; rfl
  rw [hcomp]; exact rank_range_factor_le _ _ _

private noncomputable def biprodLimitToColimitRangeEquiv {K : Type u} [DivisionRing K]
    (M N : Preorder.Diagram P (ModuleCat.{w} K)) (I : Set P) [Small.{w} I] [IsConnected I] :
    LinearMap.range (limitToColimit (subposetInclusion I ⋙ (M ⊞ N))).hom ≃ₗ[K]
      LinearMap.range (limitToColimit (subposetInclusion I ⋙ M)).hom ×
        LinearMap.range (limitToColimit (subposetInclusion I ⋙ N)).hom := by
  let inc := subposetInclusion I; let F₁ := inc ⋙ M; let F₂ := inc ⋙ N; let F := inc ⋙ (M ⊞ N)
  let i₁ : F₁ ⟶ F := Functor.whiskerLeft inc biprod.inl
  let i₂ : F₂ ⟶ F := Functor.whiskerLeft inc biprod.inr
  let p₁ : F ⟶ F₁ := Functor.whiskerLeft inc biprod.fst
  let p₂ : F ⟶ F₂ := Functor.whiskerLeft inc biprod.snd
  have hcc : ∀ {A B D : I ⥤ ModuleCat.{w} K} (α : A ⟶ B) (β : B ⟶ D),
      colimMap α ≫ colimMap β = colimMap (α ≫ β) := fun α β ↦ colimit.hom_ext fun x ↦ by
    rw [← Category.assoc, ι_colimMap, Category.assoc, ι_colimMap, ← Category.assoc,
      ← NatTrans.comp_app, ← ι_colimMap]
  have hci : ∀ {A : I ⥤ ModuleCat.{w} K}, colimMap (𝟙 A) = 𝟙 (colimit A) :=
    colimit.hom_ext fun _ ↦ by simp
  have hcz : ∀ {A B : I ⥤ ModuleCat.{w} K}, colimMap (0 : A ⟶ B) = 0 :=
    fun {_ _} ↦ colimit.hom_ext fun _ ↦ by simp
  have hwz : ∀ {A B : P ⥤ ModuleCat.{w} K}, Functor.whiskerLeft inc (0 : A ⟶ B) = 0 :=
    fun {_ _} ↦ by ext x; simp
  have hi₁p₁ : colimMap i₁ ≫ colimMap p₁ = 𝟙 _ := by
    rw [hcc]; simp only [i₁, p₁, ← Functor.whiskerLeft_comp, biprod.inl_fst]; exact hci
  have hi₂p₂ : colimMap i₂ ≫ colimMap p₂ = 𝟙 _ := by
    rw [hcc]; simp only [i₂, p₂, ← Functor.whiskerLeft_comp, biprod.inr_snd]; exact hci
  have hi₁p₂ : colimMap i₁ ≫ colimMap p₂ = 0 := by
    rw [hcc]; simp only [i₁, p₂, ← Functor.whiskerLeft_comp, biprod.inl_snd, hwz]; exact hcz
  have hi₂p₁ : colimMap i₂ ≫ colimMap p₁ = 0 := by
    rw [hcc]; simp only [i₂, p₁, ← Functor.whiskerLeft_comp, biprod.inr_fst, hwz]; exact hcz
  have htot : colimMap p₁ ≫ colimMap i₁ + colimMap p₂ ≫ colimMap i₂ = 𝟙 (colimit F) := by
    refine colimit.hom_ext fun x ↦ ?_
    rw [Preadditive.comp_add, Category.comp_id, ← Category.assoc, ι_colimMap, Category.assoc,
      ι_colimMap, ← Category.assoc (colimit.ι F x), ι_colimMap, Category.assoc, ι_colimMap]
    have hx := congrArg (fun η : (M ⊞ N) ⟶ (M ⊞ N) ↦ η.app (inc.obj x)) biprod.total
    dsimp [F, p₁, i₁, p₂, i₂] at hx ⊢
    rw [← Category.assoc, ← Category.assoc, ← Preadditive.add_comp, hx, Category.id_comp]
  have hnat : ∀ {A B : I ⥤ ModuleCat.{w} K} [HasLimit A] [HasColimit A] [HasLimit B]
      [HasColimit B] (α : A ⟶ B) (x),
      (colimMap α).hom ((limitToColimit A).hom x) = (limitToColimit B).hom ((limMap α).hom x) :=
    fun α x ↦ by
      simpa [ModuleCat.hom_comp] using congrArg (·.hom x) (limMap_comp_limitToColimit α).symm
  refine
    { toFun := fun y ↦
        (⟨(colimMap p₁).hom y.1, let ⟨x, hx⟩ := y.2; ⟨_, (hnat p₁ x).symm.trans (congrArg _ hx)⟩⟩,
         ⟨(colimMap p₂).hom y.1, let ⟨x, hx⟩ := y.2; ⟨_, (hnat p₂ x).symm.trans (congrArg _ hx)⟩⟩)
      map_add' := fun _ _ ↦ by ext <;> simp
      map_smul' := fun _ _ ↦ by ext <;> simp
      invFun := fun z ↦ ⟨(colimMap i₁).hom z.1.1 + (colimMap i₂).hom z.2.1, by
        rcases z.1.2 with ⟨x₁, hx₁⟩; rcases z.2.2 with ⟨x₂, hx₂⟩
        exact ⟨(limMap i₁).hom x₁ + (limMap i₂).hom x₂,
          by rw [map_add, ← hnat i₁ x₁, ← hnat i₂ x₂, hx₁, hx₂]⟩⟩
      left_inv := fun y ↦ Subtype.ext <| by
        simpa [ModuleCat.hom_add, ModuleCat.hom_comp, ModuleCat.hom_id] using
          congrArg (·.hom y.1) htot
      right_inv := fun z ↦ by
        ext <;> dsimp <;> rw [map_add]
        · simpa [ModuleCat.hom_comp, ModuleCat.hom_id, ModuleCat.hom_zero] using
            congrArg₂ (· + ·) (congrArg (·.hom z.1.1) hi₁p₁) (congrArg (·.hom z.2.1) hi₂p₁)
        · simpa [ModuleCat.hom_comp, ModuleCat.hom_id, ModuleCat.hom_zero] using
            congrArg₂ (· + ·) (congrArg (·.hom z.1.1) hi₁p₂) (congrArg (·.hom z.2.1) hi₂p₂) }

/-- Direct-sum (biproduct) additivity of `generalizedRank` over a division ring `K`. -/
@[simp] theorem generalizedRank_biprod {K : Type u} [DivisionRing K]
    (M N : Preorder.Diagram P (ModuleCat.{w} K)) (I : Set P) [Small.{w} I]
    (hI : IsPosetConnected I) :
    generalizedRank (M ⊞ N) I hI = generalizedRank M I hI + generalizedRank N I hI := by
  let _ : IsConnected I := hI.isConnected
  rw [generalizedRank_def, generalizedRank_def, generalizedRank_def,
    (biprodLimitToColimitRangeEquiv M N I).rank_eq, rank_prod']

private noncomputable def intervalModuleSubposetIsoConst (K : Type u) [Ring K]
    {I J : Set P} [J.OrdConnected] (hIJ : I ⊆ J) :
    subposetInclusion I ⋙ intervalModule K J ≅ (Functor.const I).obj (ModuleCat.of K K) :=
  NatIso.ofComponents (fun x ↦ intervalModuleObjIso K (hIJ x.2)) fun {x y} f ↦ by
    apply ModuleCat.hom_ext; apply LinearMap.ext; intro g
    simp only [Functor.comp_map, subposetInclusion_map, Functor.const_obj_map, ModuleCat.hom_comp,
      LinearMap.comp_apply, intervalModuleObjIso_hom, ModuleCat.hom_ofHom,
      LinearEquiv.coe_toLinearMap]
    exact intervalModuleObjLinearEquiv_map_apply K (homOfLE f.le : x.1 ⟶ y.1)
      (hIJ x.2) (hIJ y.2) g

/-- Interval-module evaluation: if `I ⊆ J`, `generalizedRank (intervalModule K J) I hI = 1`. -/
theorem generalizedRank_intervalModule_eq_one_of_subset (K : Type u) [DivisionRing K]
    {I J : Set P} [Small.{u} I] [J.OrdConnected] (hI : IsPosetConnected I) (hIJ : I ⊆ J) :
    generalizedRank (intervalModule K J) I hI = 1 := by
  let _ : IsConnected I := hI.isConnected; rw [generalizedRank_def]
  let e := intervalModuleSubposetIsoConst K hIJ
  rw [rank_range_congr_iso_moduleCat (asIso (limMap e.hom)) (asIso (colimMap e.inv)).symm
    (by simpa using limitToColimit_congr_iso e)]
  have h1 := rank_range_congr_iso_moduleCat
    (IsLimit.conePointUniqueUpToIso (limit.isLimit ((Functor.const I).obj (ModuleCat.of K K)))
      (isLimitConstCone I (ModuleCat.of K K)))
    (IsColimit.coconePointUniqueUpToIso (isColimitConstCocone I (ModuleCat.of K K))
      (colimit.isColimit ((Functor.const I).obj (ModuleCat.of K K)))).symm
    (f := limitToColimit ((Functor.const I).obj (ModuleCat.of K K))) (g := 𝟙 (ModuleCat.of K K))
    (by rw [limitToColimit_const]; simp)
  refine h1.trans ?_
  change Module.rank K (LinearMap.range (LinearMap.id (R := K) (M := K))) = 1
  rw [LinearMap.range_id, rank_top, Module.rank_self]

/-- Interval-module evaluation: if `¬ I ⊆ J`, `generalizedRank (intervalModule K J) I hI = 0`. -/
theorem generalizedRank_intervalModule_eq_zero_of_not_subset (K : Type u) [DivisionRing K]
    {I J : Set P} [Small.{u} I] [J.OrdConnected] (hI : IsPosetConnected I) (hnot : ¬ I ⊆ J) :
    generalizedRank (intervalModule K J) I hI = 0 := by
  let _ : IsConnected I := hI.isConnected; rw [generalizedRank_def]
  obtain ⟨p, hpI, hpJ⟩ := Set.not_subset.mp hnot
  have hz : IsZero ((subposetInclusion I ⋙ intervalModule K J).obj ⟨p, hpI⟩) :=
    isZero_intervalModule_obj_of_notMem K hpJ
  have hzero : limitToColimit (subposetInclusion I ⋙ intervalModule K J) = 0 := by
    rw [limitToColimit_eq _ ⟨p, hpI⟩,
      hz.eq_of_tgt (limit.π (subposetInclusion I ⋙ intervalModule K J) ⟨p, hpI⟩) 0,
      zero_comp]
  rw [hzero, ModuleCat.hom_zero, LinearMap.range_zero, rank_subsingleton']

/-- Piecewise formula for `generalizedRank (intervalModule K J) I hI`: `1` if `I ⊆ J`, else `0`. -/
theorem generalizedRank_intervalModule (K : Type u) [DivisionRing K]
    (J : Set P) [J.OrdConnected] (I : Set P) [Small.{u} I] (hI : IsPosetConnected I) :
    generalizedRank (intervalModule K J) I hI =
      @ite Cardinal (I ⊆ J) (Classical.propDecidable _) 1 0 := by
  by_cases hIJ : I ⊆ J <;> simp only [hIJ, ↓reduceIte]
  · exact generalizedRank_intervalModule_eq_one_of_subset K hI hIJ
  · exact generalizedRank_intervalModule_eq_zero_of_not_subset K hI hIJ
end GeneralizedRankProperties

section RankInvariantAndFence
variable {P : Type v} [Preorder P]
private lemma isIso_limit_π_of_least {C : Type*} [Category* C] {I : Set P}
    (F : Preorder.Diagram I C) [HasLimit F] {p : P} (hp : p ∈ I) (hleast : ∀ x ∈ I, p ≤ x) :
    IsIso (limit.π F ⟨p, hp⟩) := by
  refine ⟨limit.lift F { pt := F.obj ⟨p, hp⟩, π :=
    { app := fun x ↦ F.map (homOfLE (hleast x.1 x.2))
      naturality := fun {x y} f ↦ by dsimp; rw [Category.id_comp, ← F.map_comp]; congr 1 } },
    limit.hom_ext fun x ↦ by
      rw [Category.assoc, limit.lift_π, Category.id_comp]; exact limit.w F _, ?_⟩
  rw [limit.lift_π]; change F.map (homOfLE (hleast p hp)) = 𝟙 _
  rw [Subsingleton.elim (homOfLE (hleast p hp) : (⟨p, hp⟩ : I) ⟶ ⟨p, hp⟩) (𝟙 _), F.map_id]

private lemma isIso_colimit_ι_of_greatest {C : Type*} [Category* C] {I : Set P}
    (F : Preorder.Diagram I C) [HasColimit F] {q : P} (hq : q ∈ I) (hgreat : ∀ x ∈ I, x ≤ q) :
    IsIso (colimit.ι F ⟨q, hq⟩) := by
  refine ⟨colimit.desc F { pt := F.obj ⟨q, hq⟩, ι :=
    { app := fun x ↦ F.map (homOfLE (hgreat x.1 x.2))
      naturality := fun {x y} f ↦ by dsimp; rw [Category.comp_id, ← F.map_comp]; congr 1 } },
    ?_, colimit.hom_ext fun x ↦ by
      rw [colimit.ι_desc_assoc, Category.comp_id]; exact colimit.w F _⟩
  rw [colimit.ι_desc]; change F.map (homOfLE (hgreat q hq)) = 𝟙 _
  rw [Subsingleton.elim (homOfLE (hgreat q hq) : (⟨q, hq⟩ : I) ⟶ ⟨q, hq⟩) (𝟙 _), F.map_id]

/-- Agreement with `PaperLib.CategoryTheory.rankInvariant` when `I` has least `p` and
greatest `q`. -/
theorem generalizedRank_eq_rankInvariant_of_least_greatest {R : Type u} [Ring R]
    (M : Preorder.Diagram P (ModuleCat.{u} R)) (I : Set P) [Small.{u} I]
    (hI : IsPosetConnected I) {p q : P} (hp : p ∈ I) (hq : q ∈ I)
    (hleast : ∀ x ∈ I, p ≤ x) (hgreat : ∀ x ∈ I, x ≤ q) (hpq : p ≤ q) :
    generalizedRank M I hI = rankInvariant M hpq := by
  let _ : IsConnected I := hI.isConnected; rw [generalizedRank_def, rankInvariant_def]
  have := isIso_limit_π_of_least (subposetInclusion I ⋙ M) hp hleast
  have := isIso_colimit_ι_of_greatest (subposetInclusion I ⋙ M) hq hgreat
  refine rank_range_congr_iso_moduleCat
    (asIso (limit.π (subposetInclusion I ⋙ M) ⟨p, hp⟩))
    (asIso (colimit.ι (subposetInclusion I ⋙ M) ⟨q, hq⟩)).symm ?_
  simp only [asIso_hom, Iso.symm_inv]; rw [limitToColimit_eq _ ⟨q, hq⟩]
  exact (limit.w_assoc (subposetInclusion I ⋙ M)
    (homOfLE hpq : (⟨p, hp⟩ : I) ⟶ ⟨q, hq⟩) _).symm

/-- Agreement with `PaperLib.CategoryTheory.rankInvariant` on every closed interval
`Set.Icc p q`. -/
theorem generalizedRank_Icc {R : Type u} [Ring R]
    (M : Preorder.Diagram P (ModuleCat.{u} R)) {p q : P} [Small.{u} (Set.Icc p q)]
    (hpq : p ≤ q) :
    generalizedRank M (Set.Icc p q) (isPosetConnected_Icc hpq) = rankInvariant M hpq :=
  generalizedRank_eq_rankInvariant_of_least_greatest M (Set.Icc p q)
    (isPosetConnected_Icc hpq) (Set.left_mem_Icc.mpr hpq) (Set.right_mem_Icc.mpr hpq)
    (fun _ hx ↦ hx.1) (fun _ hx ↦ hx.2) hpq

/-- On a singleton `{p}`, `generalizedRank M {p}` equals `Module.rank R (M.obj p)`. -/
theorem generalizedRank_singleton {R : Type u} [Ring R]
    (M : Preorder.Diagram P (ModuleCat.{u} R)) (p : P) :
    generalizedRank M {p} (isPosetConnected_singleton p) = Module.rank R (M.obj p) := by
  simpa using generalizedRank_eq_rankInvariant_of_least_greatest M {p}
    (isPosetConnected_singleton p) (Set.mem_singleton p) (Set.mem_singleton p)
    (fun _ hx ↦ by rw [Set.mem_singleton_iff.mp hx])
    (fun _ hx ↦ by rw [Set.mem_singleton_iff.mp hx]) (le_refl p)

private lemma generalizedRank_eq_of_isIso_pre {R : Type u} [Ring R]
    (M : Preorder.Diagram P (ModuleCat.{w} R)) {J I : Set P} [Small.{w} I] [Small.{w} J]
    (hJI : J ⊆ I) (hJ : IsPosetConnected J) (hI : IsPosetConnected I)
    (hlim : IsIso (limit.pre (subposetInclusion I ⋙ M) (subposetInclusionMono hJI)))
    (hcolim : IsIso (colimit.pre (subposetInclusion I ⋙ M) (subposetInclusionMono hJI))) :
    generalizedRank M I hI = generalizedRank M J hJ := by
  let _ : IsConnected I := hI.isConnected; let _ : IsConnected J := hJ.isConnected
  rw [generalizedRank_def, generalizedRank_def]
  have hrank := rank_range_congr_iso_moduleCat
    (asIso (limit.pre (subposetInclusion I ⋙ M) (subposetInclusionMono hJI)))
    (asIso (colimit.pre (subposetInclusion I ⋙ M) (subposetInclusionMono hJI))).symm
    (by simpa using limitToColimit_eq_pre (subposetInclusionMono hJI) (subposetInclusion I ⋙ M))
  let e : (subposetInclusionMono hJI ⋙ subposetInclusion I ⋙ M) ≅ (subposetInclusion J ⋙ M) :=
    NatIso.ofComponents (fun _ ↦ Iso.refl _) (fun _ ↦ by
      simp only [Functor.comp_map, subposetInclusionMono_map, subposetInclusion_map]; rfl)
  exact hrank.trans (rank_range_congr_iso_moduleCat (asIso (limMap e.hom))
    (asIso (colimMap e.inv)).symm (by simpa using limitToColimit_congr_iso e))

/-- Initial/final fence reduction: if `L ⊆ J ⊆ I` and `U ⊆ J ⊆ I` with `L ↪ J`, `L ↪ I` initial
and `U ↪ J`, `U ↪ I` final, then `generalizedRank M I hI = generalizedRank M J hJ`. -/
theorem generalizedRank_eq_of_initial_of_final {R : Type u} [Ring R]
    (M : Preorder.Diagram P (ModuleCat.{w} R)) {L U J I : Set P} [Small.{w} I] [Small.{w} J]
    (hLJ : L ⊆ J) (hUJ : U ⊆ J) (hJI : J ⊆ I)
    (hJ : IsPosetConnected J) (hI : IsPosetConnected I)
    [Functor.Initial (subposetInclusionMono hLJ)]
    [Functor.Initial (subposetInclusionMono (hLJ.trans hJI))]
    [Functor.Final (subposetInclusionMono hUJ)]
    [Functor.Final (subposetInclusionMono (hUJ.trans hJI))] :
    generalizedRank M I hI = generalizedRank M J hJ := by
  let _ : IsConnected I := hI.isConnected; let _ : IsConnected J := hJ.isConnected
  have hinit : Functor.Initial (subposetInclusionMono hLJ ⋙ subposetInclusionMono hJI) :=
    Functor.initial_of_natIso ((NatIso.ofComponents (fun _ ↦ Iso.refl _)
      (fun _ ↦ Subsingleton.elim _ _)) : subposetInclusionMono (hLJ.trans hJI) ≅ _)
  have hfin : Functor.Final (subposetInclusionMono hUJ ⋙ subposetInclusionMono hJI) :=
    Functor.final_of_natIso ((NatIso.ofComponents (fun _ ↦ Iso.refl _)
      (fun _ ↦ Subsingleton.elim _ _)) : subposetInclusionMono (hUJ.trans hJI) ≅ _)
  exact generalizedRank_eq_of_isIso_pre M hJI hJ hI
    (isIso_limit_pre_of_initial_comp (subposetInclusionMono hLJ) (subposetInclusionMono hJI)
      (subposetInclusion I ⋙ M) (hLH := hinit))
    (isIso_colimit_pre_of_final_comp (subposetInclusionMono hUJ) (subposetInclusionMono hJI)
      (subposetInclusion I ⋙ M) (hUH := hfin))

/-- Single-subposet specialization: if `J ⊆ I` is initial and final, `generalizedRank` agrees. -/
theorem generalizedRank_eq_of_initial_and_final {R : Type u} [Ring R]
    (M : Preorder.Diagram P (ModuleCat.{w} R)) {J I : Set P} [Small.{w} I] [Small.{w} J]
    (hJI : J ⊆ I) (hJ : IsPosetConnected J) (hI : IsPosetConnected I)
    [Functor.Initial (subposetInclusionMono hJI)] [Functor.Final (subposetInclusionMono hJI)] :
    generalizedRank M I hI = generalizedRank M J hJ := by
  let _ : IsConnected I := hI.isConnected; let _ : IsConnected J := hJ.isConnected
  exact generalizedRank_eq_of_isIso_pre M hJI hJ hI inferInstance inferInstance
end RankInvariantAndFence

section ErosionAndDistance
section InterleavingFactorization
variable {P : Type v} [AddCommMonoid P] [Preorder P] [IsOrderedAddMonoid P]
/-- Categorical erosion factorization: given `d : Interleaving F G hv` and monotone maps
`α, β : Preorder.Diagram I J` with `(α.obj q : P) + v ≤ q` and `q + v ≤ (β.obj q : P)`,
`limitToColimit (subposetInclusion J ⋙ F)` factors through
`limitToColimit (subposetInclusion I ⋙ G)`. -/
theorem Limits.limitToColimit_factor_of_interleaving_maps {C : Type*} [Category* C]
    {F G : Preorder.Diagram P C} {v : P} {hv : 0 ≤ v} (d : Interleaving F G hv)
    {I J : Set P} [IsConnected I] [IsConnected J]
    [HasLimit (subposetInclusion J ⋙ F)] [HasColimit (subposetInclusion J ⋙ F)]
    [HasLimit (subposetInclusion I ⋙ G)] [HasColimit (subposetInclusion I ⋙ G)]
    (α β : Preorder.Diagram I J)
    (hα : ∀ q : I, (α.obj q : P) + v ≤ (q : P)) (hβ : ∀ q : I, (q : P) + v ≤ (β.obj q : P)) :
    ∃ (Φ : limit (subposetInclusion J ⋙ F) ⟶ limit (subposetInclusion I ⋙ G))
      (Ψ : colimit (subposetInclusion I ⋙ G) ⟶ colimit (subposetInclusion J ⋙ F)),
      limitToColimit (subposetInclusion J ⋙ F) =
        Φ ≫ limitToColimit (subposetInclusion I ⋙ G) ≫ Ψ := by
  let πJ (x : J) : limit (subposetInclusion J ⋙ F) ⟶ F.obj x.1 :=
    limit.π (subposetInclusion J ⋙ F) x
  let ιJ (x : J) : F.obj x.1 ⟶ colimit (subposetInclusion J ⋙ F) :=
    colimit.ι (subposetInclusion J ⋙ F) x
  let πI (x : I) : limit (subposetInclusion I ⋙ G) ⟶ G.obj x.1 :=
    limit.π (subposetInclusion I ⋙ G) x
  let ιI (x : I) : G.obj x.1 ⟶ colimit (subposetInclusion I ⋙ G) :=
    colimit.ι (subposetInclusion I ⋙ G) x
  have hπJ_w : ∀ {x y : J} (h : (x : P) ≤ y), πJ x ≫ F.map (homOfLE h) = πJ y :=
    fun h ↦ limit.w (subposetInclusion J ⋙ F) (homOfLE h : _ ⟶ _)
  have hιJ_w : ∀ {x y : J} (h : (x : P) ≤ y), F.map (homOfLE h) ≫ ιJ y = ιJ x :=
    fun h ↦ colimit.w (subposetInclusion J ⋙ F) (homOfLE h : _ ⟶ _)
  let Φ : limit (subposetInclusion J ⋙ F) ⟶ limit (subposetInclusion I ⋙ G) :=
    limit.lift (subposetInclusion I ⋙ G)
      { pt := limit (subposetInclusion J ⋙ F), π :=
        { app := fun q ↦ πJ (α.obj q) ≫ d.φ (α.obj q).1 ≫ G.map (homOfLE (hα q))
          naturality := fun {q₁ q₂} hq ↦ by
            have h1 : πJ (α.obj q₂) ≫ d.φ (α.obj q₂).1 ≫ G.map (homOfLE (hα q₂)) =
                (πJ (α.obj q₁) ≫ d.φ (α.obj q₁).1 ≫ G.map (homOfLE (hα q₁))) ≫
                  G.map (homOfLE (show (q₁ : P) ≤ q₂ from hq.le)) := by
              rw [← hπJ_w (show (α.obj q₁ : P) ≤ α.obj q₂ from (α.map hq).le),
                Category.assoc, Category.assoc, d.naturality_φ_assoc]
              simp only [Category.assoc, ← G.map_comp, homOfLE_comp]
            exact (Category.id_comp _).trans h1 } }
  let Ψ : colimit (subposetInclusion I ⋙ G) ⟶ colimit (subposetInclusion J ⋙ F) :=
    colimit.desc (subposetInclusion I ⋙ G)
      { pt := colimit (subposetInclusion J ⋙ F), ι :=
        { app := fun q ↦ d.ψ q.1 ≫ F.map (homOfLE (hβ q)) ≫ ιJ (β.obj q)
          naturality := fun {q₁ q₂} hq ↦ by
            have hq' : (q₁ : P) ≤ q₂ := hq.le; have hb' : (β.obj q₁ : P) ≤ β.obj q₂ := (β.map hq).le
            have h1 : G.map (homOfLE hq') ≫
                d.ψ q₂.1 ≫ F.map (homOfLE (hβ q₂)) ≫ ιJ (β.obj q₂) =
                d.ψ q₁.1 ≫ F.map (homOfLE (hβ q₁)) ≫ ιJ (β.obj q₁) := by
              rw [d.naturality_ψ_assoc hq', ← F.map_comp_assoc, homOfLE_comp,
                Subsingleton.elim (homOfLE ((add_le_add_left hq' v).trans (hβ q₂)))
                  (homOfLE (hβ q₁) ≫ homOfLE hb'), F.map_comp, Category.assoc, hιJ_w hb']
            exact h1.trans (Category.comp_id _).symm } }
  refine ⟨Φ, Ψ, ?_⟩; let q := Classical.arbitrary I
  have hΦ : Φ ≫ πI q = πJ (α.obj q) ≫ d.φ (α.obj q).1 ≫ G.map (homOfLE (hα q)) := limit.lift_π _ q
  have hΨ : ιI q ≫ Ψ = d.ψ q.1 ≫ F.map (homOfLE (hβ q)) ≫ ιJ (β.obj q) := colimit.ι_desc _ q
  have hle : (α.obj q : P) ≤ (β.obj q : P) :=
    ((le_add_of_nonneg_right hv).trans (le_add_of_nonneg_right hv)).trans
      ((add_le_add_left (hα q) v).trans (hβ q))
  have hlimI : limitToColimit (subposetInclusion I ⋙ G) = πI q ≫ ιI q := limitToColimit_eq _ q
  have hlimJ : limitToColimit (subposetInclusion J ⋙ F) = πJ (β.obj q) ≫ ιJ (β.obj q) :=
    limitToColimit_eq _ (β.obj q)
  have hfinal : πJ (β.obj q) ≫ ιJ (β.obj q) = Φ ≫ (πI q ≫ ιI q) ≫ Ψ := by
    rw [← Category.assoc Φ, ← Category.assoc Φ, hΦ]; simp only [Category.assoc]
    rw [hΨ, ← Category.assoc (G.map (homOfLE (hα q))), d.naturality_ψ (hα q)]
    simp only [Category.assoc]
    rw [d.φ_ψ_assoc, ← F.map_comp_assoc, homOfLE_comp, ← F.map_comp_assoc, homOfLE_comp,
      ← Category.assoc (πJ _), hπJ_w hle]
  rw [← hlimI, ← hlimJ] at hfinal; exact hfinal

/-- General erosion inequality for `generalizedRank` under monotone sandwiching maps. -/
theorem generalizedRank_le_of_interleaving_maps {R : Type u} [Ring R]
    {M N : Preorder.Diagram P (ModuleCat.{w} R)} {v : P} {hv : 0 ≤ v} (d : Interleaving M N hv)
    {I J : Set P} [Small.{w} I] [Small.{w} J]
    (hI : IsPosetConnected I) (hJ : IsPosetConnected J) (α β : Preorder.Diagram I J)
    (hα : ∀ q : I, (α.obj q : P) + v ≤ (q : P)) (hβ : ∀ q : I, (q : P) + v ≤ (β.obj q : P)) :
    generalizedRank M J hJ ≤ generalizedRank N I hI := by
  let _ : IsConnected I := hI.isConnected; let _ : IsConnected J := hJ.isConnected
  rw [generalizedRank_def, generalizedRank_def]
  obtain ⟨Φ, Ψ, hfac⟩ := limitToColimit_factor_of_interleaving_maps d α β hα hβ
  have hcomp : (limitToColimit (subposetInclusion J ⋙ M)).hom =
      Ψ.hom.comp ((limitToColimit (subposetInclusion I ⋙ N)).hom.comp Φ.hom) := by
    rw [hfac, ModuleCat.hom_comp, ModuleCat.hom_comp]; rfl
  rw [hcomp]; exact rank_range_factor_le _ _ _
end InterleavingFactorization

section IntervalThickening
variable {G : Type v} [AddCommGroup G] [PartialOrder G]
/-- Order-convex `v`-thickening `I^v = {x ∈ G | ∃ a ∈ I, ∃ b ∈ I, a - v ≤ x ∧ x ≤ b + v}`. -/
def Preorder.intervalThickening (v : G) (I : Set G) : Set G :=
  {x : G | ∃ a ∈ I, ∃ b ∈ I, a - v ≤ x ∧ x ≤ b + v}

/-- Definitional unfolding of `PaperLib.CategoryTheory.Preorder.intervalThickening`. -/
lemma Preorder.intervalThickening_def (v : G) (I : Set G) :
    Preorder.intervalThickening v I =
      {x : G | ∃ a ∈ I, ∃ b ∈ I, a - v ≤ x ∧ x ≤ b + v} := by rfl

/-- Membership characterization for `PaperLib.CategoryTheory.Preorder.intervalThickening`. -/
@[grind =] lemma Preorder.mem_intervalThickening_iff (v : G) (I : Set G) (x : G) :
    x ∈ Preorder.intervalThickening v I ↔ ∃ a ∈ I, ∃ b ∈ I, a - v ≤ x ∧ x ≤ b + v := by rfl

/-- `Preorder.intervalThickening v I` is order-convex (`Set.OrdConnected`). -/
theorem Preorder.ordConnected_intervalThickening (v : G) (I : Set G) :
    (Preorder.intervalThickening v I).OrdConnected := ⟨fun _ hx _ hy _ hz ↦ by
  rcases (Preorder.mem_intervalThickening_iff v I _).mp hx with ⟨a, ha, _, _, hax, _⟩
  rcases (Preorder.mem_intervalThickening_iff v I _).mp hy with ⟨_, _, b, hb, _, hyb⟩
  exact (Preorder.mem_intervalThickening_iff v I _).mpr
    ⟨a, ha, b, hb, hax.trans hz.1, hz.2.trans hyb⟩⟩

/-- For order-convex `I : Set G`, `Preorder.intervalThickening 0 I = I`. -/
@[simp] theorem Preorder.intervalThickening_zero (I : Set G) [hI : I.OrdConnected] :
    Preorder.intervalThickening (0 : G) I = I := by
  ext x; simp only [Preorder.mem_intervalThickening_iff, sub_zero, add_zero]
  exact ⟨fun ⟨a, ha, b, hb, hax, hxb⟩ ↦ hI.out ha hb ⟨hax, hxb⟩,
    fun hx ↦ ⟨x, hx, x, hx, le_rfl, le_rfl⟩⟩
variable [IsOrderedAddMonoid G]
/-- Every subset `I ⊆ G` is contained in `intervalThickening v I` for `0 ≤ v`. -/
theorem Preorder.subset_intervalThickening {v : G} (hv : 0 ≤ v) (I : Set G) :
    I ⊆ Preorder.intervalThickening v I :=
  fun q hq ↦ ⟨q, hq, q, hq, sub_le_self q hv, le_add_of_nonneg_right hv⟩

/-- For `0 ≤ v` and `q ∈ I`, `q - v ∈ intervalThickening v I`. -/
theorem Preorder.sub_mem_intervalThickening {v : G} (hv : 0 ≤ v) {I : Set G} {q : G}
    (hq : q ∈ I) : q - v ∈ Preorder.intervalThickening v I :=
  ⟨q, hq, q, hq, le_rfl, (sub_le_self q hv).trans (le_add_of_nonneg_right hv)⟩

/-- For `0 ≤ v` and `q ∈ I`, `q + v ∈ intervalThickening v I`. -/
theorem Preorder.add_mem_intervalThickening {v : G} (hv : 0 ≤ v) {I : Set G} {q : G}
    (hq : q ∈ I) : q + v ∈ Preorder.intervalThickening v I :=
  ⟨q, hq, q, hq, (sub_le_self q hv).trans (le_add_of_nonneg_right hv), le_rfl⟩
end IntervalThickening
end ErosionAndDistance
end PaperLib.CategoryTheory

namespace PaperLib.Set
open PaperLib.CategoryTheory

private lemma eqvGen_subtype_map {P : Type v} [Preorder P] {I J : Set P} (hIJ : I ⊆ J) {u v : I}
    (huv : Relation.EqvGen (fun p q : I ↦ (p : P) ≤ q) u v) :
    Relation.EqvGen (fun p q : J ↦ (p : P) ≤ q) ⟨u.1, hIJ u.2⟩ ⟨v.1, hIJ v.2⟩ := by
  induction huv with
  | rel _ _ hle => exact Relation.EqvGen.rel _ _ hle
  | refl _ => exact Relation.EqvGen.refl _
  | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact Relation.EqvGen.trans _ _ _ ih₁ ih₂

/-- `Preorder.intervalThickening v I` preserves poset connectivity whenever `0 ≤ v`. -/
theorem IsPosetConnected.intervalThickening {G : Type v} [AddCommGroup G] [PartialOrder G]
    [IsOrderedAddMonoid G] {I : Set G} (hI : IsPosetConnected I) {v : G} (hv : 0 ≤ v) :
    IsPosetConnected (Preorder.intervalThickening v I) := by
  let J := Preorder.intervalThickening v I; have hsub := Preorder.subset_intervalThickening hv I
  let r : J → J → Prop := fun u w ↦ (u : G) ≤ w; rw [isPosetConnected_iff]
  refine ⟨⟨hI.nonempty.some, hsub hI.nonempty.some_mem⟩, fun x hx y hy ↦ ?_⟩
  obtain ⟨a₁, ha₁, _, _, ha₁x, _⟩ := id hx; obtain ⟨a₂, ha₂, _, _, ha₂y, _⟩ := id hy
  have hax : Relation.EqvGen r ⟨x, hx⟩ ⟨a₁, hsub ha₁⟩ :=
    Relation.EqvGen.trans _ ⟨a₁ - v, Preorder.sub_mem_intervalThickening hv ha₁⟩ _
      (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ ha₁x))
      (Relation.EqvGen.rel _ _ (sub_le_self a₁ hv))
  have hay : Relation.EqvGen r ⟨a₂, hsub ha₂⟩ ⟨y, hy⟩ :=
    Relation.EqvGen.trans _ ⟨a₂ - v, Preorder.sub_mem_intervalThickening hv ha₂⟩ _
      (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ (sub_le_self a₂ hv)))
      (Relation.EqvGen.rel _ _ ha₂y)
  exact Relation.EqvGen.trans _ _ _
    (Relation.EqvGen.trans _ _ _ hax (eqvGen_subtype_map hsub (hI.eqvGen ha₁ ha₂))) hay

end PaperLib.Set

namespace PaperLib.CategoryTheory
open _root_.CategoryTheory _root_.CategoryTheory.Limits PaperLib.Set PaperLib.CategoryTheory.Limits

section ErosionAndDistance
section IntervalThickening
variable {G : Type v} [AddCommGroup G] [PartialOrder G] [IsOrderedAddMonoid G]
/-- Subadditivity of iterated thickening: `(I^{v₂})^{v₁} ⊆ I^{v₁ + v₂}`. -/
theorem Preorder.intervalThickening_intervalThickening_subset (v₁ v₂ : G) (I : Set G) :
    Preorder.intervalThickening v₁ (Preorder.intervalThickening v₂ I) ⊆
      Preorder.intervalThickening (v₁ + v₂) I := by
  rintro x ⟨y₁, ⟨a, ha, _, _, hay₁, _⟩, y₂, ⟨_, _, b, hb, _, hy₂b⟩, hy₁x, hxy₂⟩
  exact ⟨a, ha, b, hb,
    (by rw [add_comm v₁ v₂, sub_add_eq_sub_sub] : a - (v₁ + v₂) = a - v₂ - v₁).trans_le
      ((sub_le_sub_right hay₁ v₁).trans hy₁x),
    (hxy₂.trans (add_le_add_left hy₂b v₁)).trans_eq (by rw [add_assoc, add_comm v₂ v₁])⟩

/-- For `a ≤ b`, `Preorder.intervalThickening v (Set.Icc a b) = Set.Icc (a - v) (b + v)`. -/
@[simp] theorem Preorder.intervalThickening_Icc {v a b : G} (hab : a ≤ b) :
    Preorder.intervalThickening v (Set.Icc a b) = Set.Icc (a - v) (b + v) := by
  ext x; simp only [Preorder.mem_intervalThickening_iff, Set.mem_Icc]
  exact ⟨fun ⟨_, ha, _, hb, hax, hxb⟩ ↦
      ⟨(sub_le_sub_right ha.1 v).trans hax, hxb.trans (add_le_add_left hb.2 v)⟩,
    fun hx ↦ ⟨a, ⟨le_rfl, hab⟩, b, ⟨hab, le_rfl⟩, hx.1, hx.2⟩⟩

/-- Ordered additive group erosion corollary: if `q - v, q + v ∈ J` for all `q ∈ I`, then
`d : Interleaving M N hv` gives `generalizedRank M J hJ ≤ generalizedRank N I hI`. -/
theorem generalizedRank_le_of_interleaving_sub_add {R : Type u} [Ring R]
    {M N : Preorder.Diagram G (ModuleCat.{w} R)} {v : G} {hv : 0 ≤ v} (d : Interleaving M N hv)
    {I J : Set G} [Small.{w} I] [Small.{w} J]
    (hI : IsPosetConnected I) (hJ : IsPosetConnected J)
    (hsub : ∀ q ∈ I, q - v ∈ J) (hadd : ∀ q ∈ I, q + v ∈ J) :
    generalizedRank M J hJ ≤ generalizedRank N I hI :=
  generalizedRank_le_of_interleaving_maps d hI hJ
    { obj := fun q ↦ ⟨q.1 - v, hsub q.1 q.2⟩
      map := fun {q₁ q₂} h ↦ homOfLE (sub_le_sub_right (show (q₁ : G) ≤ q₂ from h.le) v) }
    { obj := fun q ↦ ⟨q.1 + v, hadd q.1 q.2⟩
      map := fun {q₁ q₂} h ↦ homOfLE (add_le_add_left (show (q₁ : G) ≤ q₂ from h.le) v) }
    (fun q ↦ (sub_add_cancel q.1 v).le) (fun _ ↦ le_rfl)

/-- Thickening erosion corollary in an ordered additive commutative group. -/
theorem generalizedRank_intervalThickening_le_of_interleaving {R : Type u} [Ring R]
    {M N : Preorder.Diagram G (ModuleCat.{w} R)} {v : G} {hv : 0 ≤ v} (d : Interleaving M N hv)
    (I : Set G) [Small.{w} I] [Small.{w} (Preorder.intervalThickening v I)]
    (hI : IsPosetConnected I) :
    generalizedRank M (Preorder.intervalThickening v I) (hI.intervalThickening hv) ≤
      generalizedRank N I hI :=
  generalizedRank_le_of_interleaving_sub_add d hI (hI.intervalThickening hv)
    (fun _ hq ↦ Preorder.sub_mem_intervalThickening hv hq)
    (fun _ hq ↦ Preorder.add_mem_intervalThickening hv hq)
end IntervalThickening

section ErosionDistance
variable {ι : Type*} {K : Type u} [DivisionRing K] [Small.{w} (ι → ℝ)]
variable (M N L : Preorder.Diagram (ι → ℝ) (ModuleCat.{w} K))
/-- Predicate characterizing an `ε`-erosion between `M` and `N` on `ι → ℝ`. -/
def IsErosion (ε : ℝ≥0) : Prop :=
  ∀ I : Set (ι → ℝ), I.OrdConnected → (hI : IsPosetConnected I) →
    generalizedRank M (Preorder.intervalThickening (Preorder.diagShiftRay ι ε) I)
      (hI.intervalThickening (monotone_shift_nonneg (Preorder.monotone_diagShiftRay ι) ε)) ≤
        generalizedRank N I hI ∧
    generalizedRank N (Preorder.intervalThickening (Preorder.diagShiftRay ι ε) I)
      (hI.intervalThickening (monotone_shift_nonneg (Preorder.monotone_diagShiftRay ι) ε)) ≤
        generalizedRank M I hI

/-- Definitional unfolding of `PaperLib.CategoryTheory.IsErosion`. -/
lemma isErosion_def (ε : ℝ≥0) :
    IsErosion M N ε = (∀ I : Set (ι → ℝ), I.OrdConnected → (hI : IsPosetConnected I) →
      generalizedRank M (Preorder.intervalThickening (Preorder.diagShiftRay ι ε) I)
        (hI.intervalThickening (monotone_shift_nonneg (Preorder.monotone_diagShiftRay ι) ε)) ≤
          generalizedRank N I hI ∧
      generalizedRank N (Preorder.intervalThickening (Preorder.diagShiftRay ι ε) I)
        (hI.intervalThickening (monotone_shift_nonneg (Preorder.monotone_diagShiftRay ι) ε)) ≤
          generalizedRank M I hI) := by rfl

/-- Characterization of `PaperLib.CategoryTheory.IsErosion`. -/
lemma isErosion_iff (ε : ℝ≥0) :
    IsErosion M N ε ↔ ∀ I : Set (ι → ℝ), I.OrdConnected → (hI : IsPosetConnected I) →
      generalizedRank M (Preorder.intervalThickening (Preorder.diagShiftRay ι ε) I)
        (hI.intervalThickening (monotone_shift_nonneg (Preorder.monotone_diagShiftRay ι) ε)) ≤
          generalizedRank N I hI ∧
      generalizedRank N (Preorder.intervalThickening (Preorder.diagShiftRay ι ε) I)
        (hI.intervalThickening (monotone_shift_nonneg (Preorder.monotone_diagShiftRay ι) ε)) ≤
          generalizedRank M I hI := by rfl

/-- Kim–Mémoli erosion distance `d_E(M, N)` in `ℝ≥0∞` on `(ι → ℝ) ⥤ ModuleCat.{w} K`. -/
noncomputable def erosionDist : ℝ≥0∞ :=
  sInf ((fun ε : ℝ≥0 ↦ (ε : ℝ≥0∞)) '' {ε : ℝ≥0 | IsErosion M N ε})

/-- Definitional unfolding of `PaperLib.CategoryTheory.erosionDist`. -/
lemma erosionDist_def :
    erosionDist M N = sInf ((fun ε : ℝ≥0 ↦ (ε : ℝ≥0∞)) '' {ε : ℝ≥0 | IsErosion M N ε}) := by rfl

/-- Upper bound criterion for `PaperLib.CategoryTheory.erosionDist`. -/
theorem erosionDist_le_of_erosion {M N : Preorder.Diagram (ι → ℝ) (ModuleCat.{w} K)} {ε : ℝ≥0}
    (hε : IsErosion M N ε) : erosionDist M N ≤ (ε : ℝ≥0∞) := sInf_le ⟨ε, hε, rfl⟩

/-- Naturally isomorphic persistence modules `M ≅ N` have erosion distance `0`. -/
theorem erosionDist_eq_zero_of_iso {M N : Preorder.Diagram (ι → ℝ) (ModuleCat.{w} K)}
    (e : M ≅ N) : erosionDist M N = 0 := by
  refine nonpos_iff_eq_zero.mp ?_
  simpa only [ENNReal.coe_zero] using erosionDist_le_of_erosion (M := M) (N := N) (ε := 0)
    fun I _ hI ↦ by
      have heq : ∀ F : Preorder.Diagram (ι → ℝ) (ModuleCat.{w} K),
          generalizedRank F (Preorder.intervalThickening (Preorder.diagShiftRay ι 0) I)
            (hI.intervalThickening
              (monotone_shift_nonneg (Preorder.monotone_diagShiftRay ι) 0)) =
            generalizedRank F I hI := fun _ ↦ by
        congr 1; rw [map_zero]; exact Preorder.intervalThickening_zero I
      rw [heq M, heq N, generalizedRank_congr_iso e I hI]; exact ⟨le_rfl, le_rfl⟩

/-- Self-distance under `PaperLib.CategoryTheory.erosionDist` is `0`. -/
@[simp] theorem erosionDist_self : erosionDist M M = 0 := erosionDist_eq_zero_of_iso (Iso.refl M)

/-- Symmetry of the Kim–Mémoli erosion distance: `erosionDist M N = erosionDist N M`. -/
theorem erosionDist_comm : erosionDist M N = erosionDist N M := by
  rw [erosionDist_def, erosionDist_def]; congr 1; ext _
  simp only [Set.mem_image, Set.mem_ofPred_eq, isErosion_iff]
  exact ⟨fun ⟨ε, hε, he⟩ ↦ ⟨ε, fun I ho hI ↦ (hε I ho hI).symm, he⟩,
    fun ⟨ε, hε, he⟩ ↦ ⟨ε, fun I ho hI ↦ (hε I ho hI).symm, he⟩⟩

private lemma ennreal_le_add_sInf_grk {c a : ℝ≥0∞} {S : Set ℝ≥0∞}
    (h : ∀ b ∈ S, c ≤ a + b) : c ≤ a + sInf S := by
  by_contra! hlt; generalize hs₀ : sInf S = s₀ at hlt
  lift a to ℝ≥0 using ne_top_of_le_ne_top hlt.ne_top le_self_add
  lift s₀ to ℝ≥0 using ne_top_of_le_ne_top hlt.ne_top le_add_self
  obtain ⟨r, hr0, hr⟩ := ENNReal.lt_iff_exists_add_pos_lt.mp hlt
  obtain ⟨b, hbS, hb⟩ := sInf_lt_iff.mp (show sInf S < ((s₀ + r : ℝ≥0) : ℝ≥0∞) by
    rw [hs₀, ENNReal.coe_lt_coe]; exact lt_add_of_pos_right s₀ hr0)
  exact not_le_of_gt hr <| (h b hbS).trans <|
    (add_le_add_right hb.le _).trans_eq (by rw [ENNReal.coe_add, ← add_assoc])

/-- Triangle inequality for the Kim–Mémoli erosion distance in `ℝ≥0∞`. -/
theorem erosionDist_triangle : erosionDist M L ≤ erosionDist M N + erosionDist N L := by
  rw [erosionDist_def M N, erosionDist_def N L, add_comm]
  refine ennreal_le_add_sInf_grk fun x ⟨ε₁, hε₁, hx⟩ ↦ ?_; subst hx; rw [add_comm]
  refine ennreal_le_add_sInf_grk fun y ⟨ε₂, hε₂, hy⟩ ↦ ?_; subst hy; rw [← ENNReal.coe_add]
  refine erosionDist_le_of_erosion fun I hord hI ↦ ?_
  let v₁ := Preorder.diagShiftRay ι ε₁; let v₂ := Preorder.diagShiftRay ι ε₂
  have hv₁ := monotone_shift_nonneg (Preorder.monotone_diagShiftRay ι) ε₁
  have hv₂ := monotone_shift_nonneg (Preorder.monotone_diagShiftRay ι) ε₂
  have hv₁₂ := monotone_shift_nonneg (Preorder.monotone_diagShiftRay ι) (ε₁ + ε₂)
  have hsub₂₁ : Preorder.intervalThickening v₁ (Preorder.intervalThickening v₂ I) ⊆
      Preorder.intervalThickening (Preorder.diagShiftRay ι (ε₁ + ε₂)) I := by
    rw [map_add]; exact Preorder.intervalThickening_intervalThickening_subset v₁ v₂ I
  have hsub₁₂ : Preorder.intervalThickening v₂ (Preorder.intervalThickening v₁ I) ⊆
      Preorder.intervalThickening (Preorder.diagShiftRay ι (ε₁ + ε₂)) I := by
    rw [map_add, add_comm v₁ v₂]
    exact Preorder.intervalThickening_intervalThickening_subset v₂ v₁ I
  exact ⟨(generalizedRank_mono M hsub₂₁ ((hI.intervalThickening hv₂).intervalThickening hv₁)
        (hI.intervalThickening hv₁₂)).trans
      ((hε₁ _ (Preorder.ordConnected_intervalThickening v₂ I)
        (hI.intervalThickening hv₂)).1.trans (hε₂ I hord hI).1),
    (generalizedRank_mono L hsub₁₂ ((hI.intervalThickening hv₁).intervalThickening hv₂)
        (hI.intervalThickening hv₁₂)).trans
      ((hε₂ _ (Preorder.ordConnected_intervalThickening v₁ I)
        (hI.intervalThickening hv₁)).2.trans (hε₁ I hord hI).2)⟩

/-- Kim–Mémoli stability theorem: on `ι → ℝ`, `erosionDist M N ≤ diagInterleavingDist M N`. -/
theorem erosionDist_le_diagInterleavingDist : erosionDist M N ≤ diagInterleavingDist M N := by
  rw [diagInterleavingDist_def, interleavingDist_def, le_sInf_iff]; rintro _ ⟨ε, ⟨d⟩, rfl⟩
  exact erosionDist_le_of_erosion fun I _ hI ↦
    ⟨generalizedRank_intervalThickening_le_of_interleaving d I hI,
      generalizedRank_intervalThickening_le_of_interleaving d.symm I hI⟩
end ErosionDistance
end ErosionAndDistance

section ConcreteWitnesses
attribute [local instance 2000]
  _root_.Preorder.smallCategory _root_.CategoryTheory.Category.toCategoryStruct
/-- On `Fin 3 × Fin 3`, `threeLineModule K` has `generalizedRank` `0` on `threeLineInterval₁`. -/
theorem generalizedRank_threeLineModule_threeLineInterval₁ (K : Type u) [DivisionRing K] :
    generalizedRank (threeLineModule K) threeLineInterval₁ isPosetConnected_threeLineInterval₁ =
      0 := by
  let I := threeLineInterval₁; have hI := isPosetConnected_threeLineInterval₁
  let _ : IsConnected I := hI.isConnected; rw [generalizedRank_def]
  have hp₂₁ : ((2, 1) : Fin 3 × Fin 3) ∈ I := by simp [I]
  have hπ : limit.π (subposetInclusion I ⋙ threeLineModule K) ⟨(2, 1), hp₂₁⟩ = 0 := by
    apply ModuleCat.hom_ext; apply LinearMap.ext; intro x
    have hmem : ∀ p (hp : p ∈ I), p ≤ (2, 1) →
        ((limit.π (subposetInclusion I ⋙ threeLineModule K) ⟨(2, 1), hp₂₁⟩).hom x).1 ∈
          threeLineSubmodule K p := fun p hp hle ↦
      (congrArg (fun m ↦ (m.hom x).1) (limit.w (subposetInclusion I ⋙ threeLineModule K)
        (homOfLE hle : (⟨p, hp⟩ : I) ⟶ ⟨(2, 1), hp₂₁⟩))) ▸
        ((limit.π (subposetInclusion I ⋙ threeLineModule K) ⟨p, hp⟩).hom x).2
    have hmem₂₀ := hmem (2, 0) (by simp [I]) (by simp)
    have hmem₁₁ := hmem (1, 1) (by simp [I]) (by simp)
    rw [threeLineSubmodule_two_zero] at hmem₂₀; rw [threeLineSubmodule_one_one] at hmem₁₁
    rcases hmem₂₀ with ⟨a, ha⟩; rcases hmem₁₁ with ⟨b, hb⟩
    have hb0 : b = 0 := by simpa using (congrArg _root_.Prod.snd (ha.trans hb.symm)).symm
    exact Subtype.ext (by rw [← hb, hb0, map_zero]; rfl)
  rw [limitToColimit_eq _ ⟨(2, 1), hp₂₁⟩, hπ, zero_comp, ModuleCat.hom_zero,
    LinearMap.range_zero, rank_subsingleton']

/-- On `Fin 3 × Fin 3`, the interval biproduct has rank `1` on `threeLineInterval₁`. -/
theorem generalizedRank_threeLineBiprod_threeLineInterval₁ (K : Type u) [DivisionRing K] :
    generalizedRank (intervalModule K threeLineInterval₁ ⊞ intervalModule K threeLineInterval₂)
      threeLineInterval₁ isPosetConnected_threeLineInterval₁ = 1 := by
  rw [generalizedRank_biprod, generalizedRank_intervalModule_eq_one_of_subset K
      isPosetConnected_threeLineInterval₁ Set.Subset.rfl,
    generalizedRank_intervalModule_eq_zero_of_not_subset K isPosetConnected_threeLineInterval₁ ?_,
    add_zero]
  intro hsub; have h20 : ((2, 0) : Fin 3 × Fin 3) ∈ threeLineInterval₂ := hsub (by simp)
  exact (mem_threeLineInterval₂_iff.mp h20).2.1 rfl

/-- Separation witness distinguishing `threeLineModule K` from the interval biproduct. -/
theorem generalizedRank_threeLineModule_ne_biprod (K : Type u) [DivisionRing K] :
    generalizedRank (threeLineModule K) threeLineInterval₁ isPosetConnected_threeLineInterval₁ ≠
      generalizedRank (intervalModule K threeLineInterval₁ ⊞ intervalModule K threeLineInterval₂)
        threeLineInterval₁ isPosetConnected_threeLineInterval₁ := by
  rw [generalizedRank_threeLineModule_threeLineInterval₁,
    generalizedRank_threeLineBiprod_threeLineInterval₁]; exact zero_ne_one

private lemma not_isErosion_intervalModule_Ici_of_notMem (K : Type u) [DivisionRing K]
    (a : Fin 2 → ℝ) (J : Set (Fin 2 → ℝ)) [J.OrdConnected] (ε : ℝ≥0)
    (hnot : a + Preorder.diagShiftRay (Fin 2) ε ∉ J) :
    ¬ IsErosion (intervalModule K (Set.Ici a)) (intervalModule K J) ε := by
  intro hε; let p := a + Preorder.diagShiftRay (Fin 2) ε
  have hsub : Preorder.intervalThickening (Preorder.diagShiftRay (Fin 2) ε) {p} ⊆ Set.Ici a := by
    rintro x ⟨u, hu, _, _, hux, _⟩; rw [Set.mem_singleton_iff] at hu
    exact le_trans (by rw [hu, add_sub_cancel_right]) hux
  have hle := (hε {p} Set.ordConnected_singleton (isPosetConnected_singleton p)).1
  rw [generalizedRank_intervalModule_eq_one_of_subset K _ hsub,
    generalizedRank_intervalModule_eq_zero_of_not_subset K (isPosetConnected_singleton p)
      (fun hps ↦ hnot (hps (Set.mem_singleton p)))] at hle
  exact not_lt_of_ge hle zero_lt_one

/-- Exact finite separation witness on `Fin 2 → ℝ` for `erosionDist`. -/
theorem erosionDist_intervalModule_Ici_add_diagShiftRay (K : Type u) [DivisionRing K]
    (a : Fin 2 → ℝ) (c : ℝ≥0) :
    erosionDist (intervalModule K (Set.Ici a))
      (intervalModule K (Set.Ici (a + Preorder.diagShiftRay (Fin 2) c))) = (c : ℝ≥0∞) := by
  refine le_antisymm ((erosionDist_le_diagInterleavingDist _ _).trans_eq
    (diagInterleavingDist_intervalModule_Ici_add_diagShiftRay K a c)) ?_
  rw [erosionDist_def, le_sInf_iff]; rintro _ ⟨ε, hε, rfl⟩; rw [ENNReal.coe_le_coe]
  by_contra! hlt
  refine not_isErosion_intervalModule_Ici_of_notMem K a _ ε (fun hp ↦ ?_) hε
  have h0 := hp 0; simp only [Pi.add_apply, Preorder.diagShiftRay_apply] at h0
  linarith [NNReal.coe_lt_coe.mpr hlt]

/-- Infinite separation witness on `Fin 2 → ℝ` for `erosionDist`. -/
theorem erosionDist_intervalModule_Ici_empty (K : Type u) [DivisionRing K] (a : Fin 2 → ℝ) :
    erosionDist (intervalModule K (Set.Ici a)) (intervalModule K (∅ : Set (Fin 2 → ℝ))) = ⊤ := by
  rw [erosionDist_def, eq_top_iff, le_sInf_iff]; rintro _ ⟨ε, hε, rfl⟩; exfalso
  exact not_isErosion_intervalModule_Ici_of_notMem K a ∅ ε (Set.notMem_empty _) hε
end ConcreteWitnesses
end PaperLib.CategoryTheory
