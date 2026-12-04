/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.NoriConnectivityLefschetz.NeighborhoodCohomology
import PaperLib.AlgebraicGeometry.NoriConnectivityLefschetz.NbhdMayerVietoris
import Mathlib.Topology.Separation.Regular
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Normed.Module.Basic

/-!
# Relative convex-fiber Vietoris–Begle theorem

This module proves the absolute and relative convex-fiber Vietoris–Begle theorem in neighborhood
cohomology for the projection `Prod.fst : Y × K ⟶ Y`, where `Y` is compact Hausdorff and `K` is a
compact convex subset of a real normed vector space.

## Main declarations

* `AlgebraicGeometry.projFst`: the projection morphism `Y × K ⟶ Y` in `TopCat`.
* `AlgebraicGeometry.projFst_apply`: evaluation of `projFst` on a pair `(y, k)`.
* `AlgebraicGeometry.isIso_nbhdCohomologyMap_fst_convex`: absolute convex-fiber Vietoris–Begle
  theorem for closed `A ⊆ Y × K` over closed `C ⊆ Y`.
* `AlgebraicGeometry.isIso_nbhdCohomologyMap_fst_convex_rel`: relative convex-fiber Vietoris–Begle
  theorem for closed pairs `(A, B) ⊆ Y × K` over `(C, D) ⊆ Y`.
-/

public section

noncomputable section

open CategoryTheory Limits Opposite TopologicalSpace
open scoped Topology
open TauCeti

namespace AlgebraicGeometry

section VietorisBegle

/-- The projection morphism `Y × K ⟶ Y` in `TopCat`. -/
def projFst (Y : Type) [TopologicalSpace Y] {E : Type} [TopologicalSpace E] (K : Set E) :
    TopCat.of (Y × ↥K) ⟶ TopCat.of Y :=
  TopCat.ofHom ContinuousMap.fst

/-- Evaluation of `projFst Y K` on a pair `p : Y × K` returns its first coordinate `p.1`. -/
@[simp]
lemma projFst_apply {Y : Type} [TopologicalSpace Y] {E : Type} [TopologicalSpace E] (K : Set E)
    (p : Y × ↥K) : projFst Y K p = p.1 := by
  rfl

private lemma moduleCat_neg_apply {M N : ModuleCat.{0} ℚ} (f : M ⟶ N) (x : M) :
    (-f) x = -(f x) :=
  rfl

private lemma moduleCat_zero_apply {M N : ModuleCat.{0} ℚ} (x : M) :
    (0 : M ⟶ N) x = 0 :=
  rfl

private lemma biprod_decomp {M N : ModuleCat.{0} ℚ} (w : ↑(M ⊞ N)) :
    w = (biprod.inl : M ⟶ M ⊞ N) ((biprod.fst : M ⊞ N ⟶ M) w) +
      (biprod.inr : N ⟶ M ⊞ N) ((biprod.snd : M ⊞ N ⟶ N) w) := by
  have hid := ConcreteCategory.congr_hom (biprod.total (X := M) (Y := N)) w
  simpa only [ModuleCat.hom_add, LinearMap.add_apply, ConcreteCategory.comp_apply,
    ModuleCat.hom_id, LinearMap.id_apply] using hid.symm

private lemma biprod_eq_zero_of_fst_snd {M N : ModuleCat.{0} ℚ} {w : ↑(M ⊞ N)}
    (h1 : (biprod.fst : M ⊞ N ⟶ M) w = 0)
    (h2 : (biprod.snd : M ⊞ N ⟶ N) w = 0) : w = 0 := by
  rw [biprod_decomp w, h1, h2, map_zero, map_zero, add_zero]

private lemma isZero_eq {M : ModuleCat.{0} ℚ} (h : IsZero M) (a b : M) : a = b := by
  have h1 := ConcreteCategory.congr_hom (h.eq_of_tgt (𝟙 M) 0) a
  have h2 := ConcreteCategory.congr_hom (h.eq_of_tgt (𝟙 M) 0) b
  simp only [ModuleCat.hom_id, LinearMap.id_apply, ModuleCat.hom_zero,
    LinearMap.zero_apply] at h1 h2
  exact h1.trans h2.symm

private lemma mapsTo_empty_empty {X₁ Y₁ : TopCat.{0}} (f : X₁ ⟶ Y₁) :
    Set.MapsTo f (∅ : Set X₁) (∅ : Set Y₁) :=
  Set.mapsTo_empty f ∅

private def nbhdCohomologyEqIso {X : TopCat.{0}} {A A' B B' : Set X}
    (hA : A = A') (hB : B = B') (n : ℕ) :
    nbhdCohomology X A B n ≅ nbhdCohomology X A' B' n where
  hom := nbhdCohomologyRes hA.ge hB.ge n
  inv := nbhdCohomologyRes hA.le hB.le n
  hom_inv_id := by rw [nbhdCohomologyRes_comp, nbhdCohomologyRes_self]
  inv_hom_id := by rw [nbhdCohomologyRes_comp, nbhdCohomologyRes_self]

/-- Fiber slice `A ∩ fst⁻¹(C)` of `A ⊆ Y × K` over `C ⊆ Y`. -/
private abbrev fiberSlice {Y E : Type} {K : Set E} (A : Set (Y × ↥K)) (C : Set Y) :
    Set (Y × ↥K) :=
  A ∩ Prod.fst ⁻¹' C

private lemma fiberSlice_mono {Y E : Type} {K : Set E} (A : Set (Y × ↥K)) {S T : Set Y}
    (h : S ⊆ T) : fiberSlice A S ⊆ fiberSlice A T :=
  Set.inter_subset_inter_right A (Set.preimage_mono h)

private lemma isClosed_fiberSlice {Y E : Type} [TopologicalSpace Y] [TopologicalSpace E]
    {K : Set E} {A : Set (Y × ↥K)} {C : Set Y} (hA : IsClosed A) (hC : IsClosed C) :
    IsClosed (fiberSlice A C) :=
  hA.inter (hC.preimage continuous_fst)

private lemma mapsTo_fst_fiberSlice {Y E : Type} [TopologicalSpace Y] [TopologicalSpace E]
    {K : Set E} (A : Set (Y × ↥K)) (C : Set Y) :
    Set.MapsTo (projFst Y K) (fiberSlice A C) C :=
  fun _ hx ↦ hx.2

private lemma fiberSlice_union {Y E : Type} {K : Set E} (A : Set (Y × ↥K)) (S₁ S₂ : Set Y) :
    fiberSlice A (S₁ ∪ S₂) = fiberSlice A S₁ ∪ fiberSlice A S₂ := by
  ext p; simp [fiberSlice, and_or_left]

private lemma fiberSlice_inter {Y E : Type} {K : Set E} (A : Set (Y × ↥K)) (S₁ S₂ : Set Y) :
    fiberSlice A (S₁ ∩ S₂) = fiberSlice A S₁ ∩ fiberSlice A S₂ := by
  ext p; simp only [fiberSlice, Set.mem_inter_iff, Set.mem_preimage]; tauto

private lemma fiberSlice_singleton {Y E : Type} {K : Set E} (A : Set (Y × ↥K)) (y₀ : Y) :
    fiberSlice A {y₀} = ({y₀} : Set Y) ×ˢ {k : ↥K | (y₀, k) ∈ A} := by
  ext ⟨y, k⟩
  simp only [fiberSlice, Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff,
    Set.mem_prod, Set.mem_ofPred_eq]
  exact ⟨fun ⟨hA, h⟩ ↦ ⟨h, h ▸ hA⟩, fun ⟨h, hA⟩ ↦ ⟨h ▸ hA, h⟩⟩

private lemma map_res_comm {X₁ Y₁ : TopCat.{0}} {A B A₁ B₁ : Set X₁} {A' B' A₁' B₁' : Set Y₁}
    (f : X₁ ⟶ Y₁) (hfA : Set.MapsTo f A A') (hfB : Set.MapsTo f B B')
    (hfA₁ : Set.MapsTo f A₁ A₁') (hfB₁ : Set.MapsTo f B₁ B₁')
    (hA : A ⊆ A₁) (hB : B ⊆ B₁) (hA' : A' ⊆ A₁') (hB' : B' ⊆ B₁') (n : ℕ)
    (x : nbhdCohomology Y₁ A₁' B₁' n) :
    nbhdCohomologyMap f hfA hfB n (nbhdCohomologyRes hA' hB' n x) =
      nbhdCohomologyRes hA hB n (nbhdCohomologyMap f hfA₁ hfB₁ n x) := by
  rw [← ConcreteCategory.comp_apply, nbhdCohomologyRes_comp_map,
    ← ConcreteCategory.comp_apply, nbhdCohomologyMap_comp_res]

private lemma fst_inter_factor {Y E : Type} [TopologicalSpace Y] [TopologicalSpace E]
    {K : Set E} {A : Set (Y × ↥K)} (T₁ T₂ : Set Y) (m : ℕ) :
    nbhdCohomologyMap (projFst Y K)
        ((mapsTo_fst_fiberSlice A T₁).inter_inter (mapsTo_fst_fiberSlice A T₂))
        ((mapsTo_empty_empty (projFst Y K)).inter_inter (mapsTo_empty_empty (projFst Y K))) m =
      (nbhdCohomologyEqIso rfl (Set.inter_empty (∅ : Set Y)) m).hom ≫
        nbhdCohomologyMap (projFst Y K) (mapsTo_fst_fiberSlice A (T₁ ∩ T₂))
          (mapsTo_empty_empty (projFst Y K)) m ≫
        (nbhdCohomologyEqIso (fiberSlice_inter A T₁ T₂)
          (Set.inter_empty (∅ : Set (Y × ↥K))).symm m).hom := by
  simp only [nbhdCohomologyEqIso, nbhdCohomologyMap_comp_res, nbhdCohomologyRes_comp_map]

private lemma isIso_fst_inter {Y E : Type} [TopologicalSpace Y] [TopologicalSpace E]
    {K : Set E} {A : Set (Y × ↥K)} {T₁ T₂ : Set Y} {m : ℕ}
    (hiso : IsIso (nbhdCohomologyMap (projFst Y K) (mapsTo_fst_fiberSlice A (T₁ ∩ T₂))
      (mapsTo_empty_empty (projFst Y K)) m)) :
    IsIso (nbhdCohomologyMap (projFst Y K)
      ((mapsTo_fst_fiberSlice A T₁).inter_inter (mapsTo_fst_fiberSlice A T₂))
      ((mapsTo_empty_empty (projFst Y K)).inter_inter (mapsTo_empty_empty (projFst Y K))) m) := by
  rw [fst_inter_factor]; exact IsIso.comp_isIso

/-- Single-point fiber case: if `F ⊆ K` is nonempty compact convex, then
`fst^* : ℋ^n(Y; {y₀}, ∅) ⟶ ℋ^n(Y × K; {y₀} × F, ∅)` is an isomorphism. -/
private lemma isIso_nbhdCohomologyMap_fst_point {Y : Type} [TopologicalSpace Y]
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {K : Set E}
    (hK_conv : Convex ℝ K) (y₀ : Y) {F : Set ↥K}
    (hF_comp : IsCompact F) (hF_ne : F.Nonempty) (hF_conv : Convex ℝ (Subtype.val '' F)) (n : ℕ) :
    IsIso (nbhdCohomologyMap (projFst Y K)
      (show Set.MapsTo (projFst Y K) (({y₀} : Set Y) ×ˢ F) {y₀} from fun _ hx ↦ hx.1)
      (mapsTo_empty_empty (projFst Y K)) n) := by
  obtain ⟨k₀, hk₀⟩ := hF_ne
  let sec : TopCat.of Y ⟶ TopCat.of (Y × ↥K) := TopCat.ofHom ⟨fun y ↦ (y, k₀), by fun_prop⟩
  have hsecA : Set.MapsTo sec {y₀} (({y₀} : Set Y) ×ˢ F) := fun y hy ↦ ⟨hy, hk₀⟩
  refine ⟨nbhdCohomologyMap sec hsecA (mapsTo_empty_empty sec) n, ?_, ?_⟩
  · have hcomp : sec ≫ projFst Y K = 𝟙 (TopCat.of Y) := by ext y; rfl
    rw [nbhdCohomologyMap_comp,
      nbhdCohomologyMap_congr hcomp _ _ (Set.mapsTo_id {y₀}) (Set.mapsTo_id ∅) n,
      nbhdCohomologyMap_id]
  · rw [nbhdCohomologyMap_comp]
    let H : (projFst Y K ≫ sec).hom.Homotopy (ContinuousMap.id (Y × ↥K)) :=
      { toFun := fun p ↦ (p.2.1, ⟨(1 - (p.1 : ℝ)) • (k₀ : E) + (p.1 : ℝ) • (p.2.2 : E),
          hK_conv k₀.2 p.2.2.2 (sub_nonneg.2 p.1.2.2) p.1.2.1 (by ring)⟩)
        continuous_toFun := by fun_prop
        map_zero_left := fun ⟨_, _⟩ ↦ Prod.ext rfl (Subtype.ext (by simp [projFst, sec]))
        map_one_left := fun ⟨_, _⟩ ↦ Prod.ext rfl (Subtype.ext (by simp)) }
    have hHA : ∀ t : unitInterval, Set.MapsTo (fun p ↦ H (t, p)) (({y₀} : Set Y) ×ˢ F)
        (({y₀} : Set Y) ×ˢ F) := by
      rintro t ⟨y, k⟩ ⟨hy, hk⟩; refine ⟨hy, ?_⟩
      rcases hF_conv ⟨k₀, hk₀, rfl⟩ ⟨k, hk, rfl⟩ (sub_nonneg.2 t.2.2) t.2.1 (by ring) with
        ⟨k', hk', hEq⟩
      change (⟨(1 - (t : ℝ)) • (k₀ : E) + (t : ℝ) • (k : E), _⟩ : ↥K) ∈ F
      rwa [show (⟨(1 - (t : ℝ)) • (k₀ : E) + (t : ℝ) • (k : E),
        hK_conv k₀.2 k.2 (sub_nonneg.2 t.2.2) t.2.1 (by ring)⟩ : ↥K) = k' from
          Subtype.ext hEq.symm]
    exact (nbhdCohomologyMap_eq_of_homotopy (isCompact_singleton.prod hF_comp) isCompact_empty
      H hHA (fun _ ↦ Set.mapsTo_empty _ ∅) n).trans (nbhdCohomologyMap_id _ _ _ n)

/-- Fiber-slice version of `isIso_nbhdCohomologyMap_fst_point`. -/
private lemma isIso_nbhdCohomologyMap_fst_singleton {Y : Type} [TopologicalSpace Y]
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {K : Set E} [CompactSpace ↥K]
    (hK_conv : Convex ℝ K) {A : Set (Y × ↥K)} (hA : IsClosed A) (y₀ : Y)
    (hF_ne : ({k : ↥K | (y₀, k) ∈ A}).Nonempty)
    (hF_conv : Convex ℝ (Subtype.val '' {k : ↥K | (y₀, k) ∈ A})) (n : ℕ) :
    IsIso (nbhdCohomologyMap (projFst Y K) (mapsTo_fst_fiberSlice A {y₀})
      (mapsTo_empty_empty (projFst Y K)) n) := by
  have hF_cl : IsClosed {k : ↥K | (y₀, k) ∈ A} :=
    hA.preimage (continuous_const.prodMk continuous_id)
  have hpt := isIso_nbhdCohomologyMap_fst_point hK_conv y₀ hF_cl.isCompact hF_ne hF_conv n
  have hfac : nbhdCohomologyMap (projFst Y K) (mapsTo_fst_fiberSlice A {y₀})
        (mapsTo_empty_empty (projFst Y K)) n =
      nbhdCohomologyMap (projFst Y K)
        (show Set.MapsTo (projFst Y K) (({y₀} : Set Y) ×ˢ {k : ↥K | (y₀, k) ∈ A}) {y₀} from
          fun _ hx ↦ hx.1)
        (mapsTo_empty_empty (projFst Y K)) n ≫
        (nbhdCohomologyEqIso (fiberSlice_singleton A y₀) rfl n).inv := by
    simp only [nbhdCohomologyEqIso, nbhdCohomologyMap_comp_res]
  rw [hfac]; exact IsIso.comp_isIso

/-- If a class in `ℋ^n(Y; S, ∅)` vanishes at `y₀ ∈ S`, it vanishes on `S ∩ N` for some closed
neighborhood `N ∈ 𝓝 y₀`. -/
private lemma exists_closed_nhd_restrict_eq_zero_base {Y : Type} [TopologicalSpace Y]
    [CompactSpace Y] [T2Space Y] {S : Set Y} {y₀ : Y} (hy₀ : y₀ ∈ S) {n : ℕ}
    (x : nbhdCohomology (TopCat.of Y) S ∅ n)
    (hx0 : nbhdCohomologyRes (Set.singleton_subset_iff.2 hy₀) Set.Subset.rfl n x = 0) :
    ∃ N : Set Y, IsClosed N ∧ N ∈ 𝓝 y₀ ∧
      nbhdCohomologyRes (Set.inter_subset_left : S ∩ N ⊆ S) Set.Subset.rfl n x = 0 := by
  obtain ⟨P, -, y, rfl⟩ := exists_nbhdCohomologyι_eq x ⊥
  rw [← ConcreteCategory.comp_apply, nbhdCohomologyι_res, nbhdCohomologyι_eq_zero_iff] at hx0
  obtain ⟨Q, hPQ, hQ0⟩ := hx0
  obtain ⟨N, hN_nhd, hN_cl, hN_sub⟩ :=
    exists_mem_nhds_isClosed_subset (Q.isOpen_U.mem_nhds (Q.subset_U rfl))
  refine ⟨N, hN_cl, hN_nhd, ?_⟩
  rw [← ConcreteCategory.comp_apply, nbhdCohomologyι_res]
  let P₁ : OpenNhdPair (TopCat.of Y) (S ∩ N) ∅ :=
    ⟨P.U, P.V, P.isOpen_U, P.isOpen_V, Set.inter_subset_left.trans P.subset_U,
      Set.empty_subset _, P.V_subset_U⟩
  let Q₁ : OpenNhdPair (TopCat.of Y) (S ∩ N) ∅ :=
    ⟨Q.U, Q.V, Q.isOpen_U, Q.isOpen_V, Set.inter_subset_right.trans hN_sub,
      Set.empty_subset _, Q.V_subset_U⟩
  have hle : P₁ ≤ Q₁ := ⟨hPQ.1, hPQ.2⟩
  change nbhdCohomologyι n P₁ y = 0
  rw [← singularCohomologyMap_comp_nbhdCohomologyι_apply n hle]
  have hmap : OpenNhdPair.inclMap hle = OpenNhdPair.inclMap hPQ :=
    topPair_ofInclusion_hom_ext fun _ ↦ by
      rw [OpenNhdPair.inclMap_fst_apply, OpenNhdPair.inclMap_fst_apply]
  rw [hmap, hQ0, map_zero]

section TopoHelpers

variable {Y : Type} [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
  {E : Type} [TopologicalSpace E] {K : Set E} [CompactSpace ↥K]

/-- Tube lemma for a closed subset `A ⊆ Y × K`. -/
private lemma exists_closed_nhd_fiberSlice_subset {A U : Set (Y × ↥K)} (hA : IsClosed A)
    (hU : IsOpen U) (y₀ : Y) (hsub : fiberSlice A {y₀} ⊆ U) :
    ∃ N : Set Y, IsClosed N ∧ N ∈ 𝓝 y₀ ∧ fiberSlice A N ⊆ U := by
  have hW_cl : IsClosed (Prod.fst '' (A \ U)) :=
    ((hA.inter hU.isClosed_compl).isCompact.image continuous_fst).isClosed
  have hy₀ : y₀ ∉ Prod.fst '' (A \ U) := by
    rintro ⟨p, ⟨hpA, hpU⟩, rfl⟩; exact hpU (hsub ⟨hpA, rfl⟩)
  obtain ⟨N, hN_nhd, hN_cl, hN_sub⟩ :=
    exists_mem_nhds_isClosed_subset (hW_cl.isOpen_compl.mem_nhds hy₀)
  refine ⟨N, hN_cl, hN_nhd, fun p ⟨hpA, hpN⟩ ↦ by_contra fun hpU ↦ ?_⟩
  exact hN_sub hpN ⟨p, ⟨hpA, hpU⟩, rfl⟩

/-- If a class in `ℋ^n(Y × K; fiberSlice A S, ∅)` vanishes on the fiber over `y₀ ∈ S`, it vanishes
on `fiberSlice A (S ∩ N)` for some closed neighborhood `N ∈ 𝓝 y₀`. -/
private lemma exists_closed_nhd_restrict_eq_zero_total {A : Set (Y × ↥K)} (hA : IsClosed A)
    {S : Set Y} {y₀ : Y} (hy₀ : y₀ ∈ S) {n : ℕ}
    (x : nbhdCohomology (TopCat.of (Y × ↥K)) (fiberSlice A S) ∅ n)
    (hx0 : nbhdCohomologyRes (fiberSlice_mono A (Set.singleton_subset_iff.2 hy₀))
      Set.Subset.rfl n x = 0) :
    ∃ N : Set Y, IsClosed N ∧ N ∈ 𝓝 y₀ ∧
      nbhdCohomologyRes (fiberSlice_mono A (Set.inter_subset_left : S ∩ N ⊆ S))
        Set.Subset.rfl n x = 0 := by
  obtain ⟨P, -, y, rfl⟩ := exists_nbhdCohomologyι_eq x ⊥
  rw [← ConcreteCategory.comp_apply, nbhdCohomologyι_res, nbhdCohomologyι_eq_zero_iff] at hx0
  obtain ⟨Q, hPQ, hQ0⟩ := hx0
  obtain ⟨N, hN_cl, hN_nhd, hN_sub⟩ :=
    exists_closed_nhd_fiberSlice_subset hA Q.isOpen_U y₀ Q.subset_U
  refine ⟨N, hN_cl, hN_nhd, ?_⟩
  rw [← ConcreteCategory.comp_apply, nbhdCohomologyι_res]
  let P₁ : OpenNhdPair (TopCat.of (Y × ↥K)) (fiberSlice A (S ∩ N)) ∅ :=
    ⟨P.U, P.V, P.isOpen_U, P.isOpen_V, (fiberSlice_mono A Set.inter_subset_left).trans P.subset_U,
      Set.empty_subset _, P.V_subset_U⟩
  let Q₁ : OpenNhdPair (TopCat.of (Y × ↥K)) (fiberSlice A (S ∩ N)) ∅ :=
    ⟨Q.U, Q.V, Q.isOpen_U, Q.isOpen_V, (fiberSlice_mono A Set.inter_subset_right).trans hN_sub,
      Set.empty_subset _, Q.V_subset_U⟩
  have hle : P₁ ≤ Q₁ := ⟨hPQ.1, hPQ.2⟩
  change nbhdCohomologyι n P₁ y = 0
  rw [← singularCohomologyMap_comp_nbhdCohomologyι_apply n hle]
  have hmap : OpenNhdPair.inclMap hle = OpenNhdPair.inclMap hPQ :=
    topPair_ofInclusion_hom_ext fun _ ↦ by
      rw [OpenNhdPair.inclMap_fst_apply, OpenNhdPair.inclMap_fst_apply]
  rw [hmap, hQ0, map_zero]

section TopoMV

variable [T2Space E]

/-- Vanishing gluing for a fixed class `x ∈ ℋ^n(Y; S, ∅)` killed by `fst^*`: if `x` restricts to
`0` on closed `T₁, T₂ ⊆ S`, then `x` restricts to `0` on `T₁ ∪ T₂`. -/
private lemma restrict_union_eq_zero {A : Set (Y × ↥K)} {C : Set Y} (hA : IsClosed A) {n : ℕ}
    (ih : ∀ m < n, ∀ T : Set Y, IsClosed T → T ⊆ C →
      IsIso (nbhdCohomologyMap (projFst Y K) (mapsTo_fst_fiberSlice A T)
        (mapsTo_empty_empty (projFst Y K)) m))
    {S T₁ T₂ : Set Y} (hSC : S ⊆ C) (hT₁ : IsClosed T₁) (hT₂ : IsClosed T₂)
    (hT₁S : T₁ ⊆ S) (hT₂S : T₂ ⊆ S)
    {x : nbhdCohomology (TopCat.of Y) S ∅ n}
    (hx : nbhdCohomologyMap (projFst Y K) (mapsTo_fst_fiberSlice A S)
      (mapsTo_empty_empty (projFst Y K)) n x = 0)
    (h1 : nbhdCohomologyRes hT₁S Set.Subset.rfl n x = 0)
    (h2 : nbhdCohomologyRes hT₂S Set.Subset.rfl n x = 0) :
    nbhdCohomologyRes (Set.union_subset hT₁S hT₂S) Set.Subset.rfl n x = 0 := by
  let x' := nbhdCohomologyRes (Set.union_subset hT₁S hT₂S) Set.Subset.rfl n x
  have hmv0 : nbhdMVToBiprod (X := TopCat.of Y) (A₁ := T₁) (A₂ := T₂) (B₁ := ∅) (B₂ := ∅) n
      (nbhdCohomologyRes Set.Subset.rfl (Set.union_empty (∅ : Set Y)).le n x') = 0 := by
    refine biprod_eq_zero_of_fst_snd ?_ ?_
    · dsimp only [x']
      rw [← ConcreteCategory.comp_apply, nbhdMVToBiprod_fst, ← ConcreteCategory.comp_apply,
        nbhdCohomologyRes_comp, ← ConcreteCategory.comp_apply, nbhdCohomologyRes_comp]; exact h1
    · dsimp only [x']
      rw [← ConcreteCategory.comp_apply, nbhdMVToBiprod_snd, ← ConcreteCategory.comp_apply,
        nbhdCohomologyRes_comp, ← ConcreteCategory.comp_apply, nbhdCohomologyRes_comp]; exact h2
  have hres_iso : IsIso (nbhdCohomologyRes (X := TopCat.of Y) (A := T₁ ∪ T₂) (A' := T₁ ∪ T₂)
      (B := (∅ : Set Y) ∪ ∅) (B' := ∅) Set.Subset.rfl (Set.union_empty (∅ : Set Y)).le n) :=
    (nbhdCohomologyEqIso rfl (Set.union_empty (∅ : Set Y)).symm n).isIso_hom
  suffices h0 : nbhdCohomologyRes Set.Subset.rfl (Set.union_empty (∅ : Set Y)).le n x' = 0 by
    exact ((ConcreteCategory.isIso_iff_bijective _).1 hres_iso).1 (h0.trans (map_zero _).symm)
  cases n with
  | zero =>
    exact ((ModuleCat.mono_iff_injective _).1 mono_nbhdMVToBiprod_zero)
      (hmv0.trans (map_zero _).symm)
  | succ m =>
    obtain ⟨u, hu⟩ := (ShortComplex.moduleCat_exact_iff _).1
      (nbhdMV_exact₁ hT₁ hT₂ isClosed_empty isClosed_empty (Set.empty_subset _)
        (Set.empty_subset _) m (m + 1)) _ hmv0
    dsimp only [ShortComplex.mk] at u hu
    have hδ_nat := ConcreteCategory.congr_hom (nbhdMVδ_naturality
      (isClosed_fiberSlice hA hT₁) (isClosed_fiberSlice hA hT₂) isClosed_empty isClosed_empty
      (Set.empty_subset _) (Set.empty_subset _) hT₁ hT₂ isClosed_empty isClosed_empty
      (Set.empty_subset _) (Set.empty_subset _) (projFst Y K)
      (mapsTo_fst_fiberSlice A T₁) (mapsTo_fst_fiberSlice A T₂)
      (mapsTo_empty_empty (projFst Y K)) (mapsTo_empty_empty (projFst Y K)) m (m + 1)) u
    simp only [ConcreteCategory.comp_apply] at hδ_nat
    have hfx'0 : nbhdCohomologyMap (projFst Y K)
        ((mapsTo_fst_fiberSlice A T₁).union_union (mapsTo_fst_fiberSlice A T₂))
        ((mapsTo_empty_empty (projFst Y K)).union_union (mapsTo_empty_empty (projFst Y K))) (m + 1)
        (nbhdCohomologyRes Set.Subset.rfl (Set.union_empty (∅ : Set Y)).le (m + 1) x') = 0 := by
      dsimp only [x']
      have hres2 : nbhdCohomologyRes Set.Subset.rfl (Set.union_empty (∅ : Set Y)).le (m + 1)
          (nbhdCohomologyRes (Set.union_subset hT₁S hT₂S) (Set.empty_subset _) (m + 1) x) =
          nbhdCohomologyRes (Set.union_subset hT₁S hT₂S)
            (Set.union_empty (∅ : Set Y)).le (m + 1) x := by
        rw [← ConcreteCategory.comp_apply, nbhdCohomologyRes_comp]
      rw [hres2, map_res_comm (projFst Y K) _ _ (mapsTo_fst_fiberSlice A S)
        (mapsTo_empty_empty (projFst Y K))
        (Set.union_subset (fiberSlice_mono A hT₁S) (fiberSlice_mono A hT₂S))
        (Set.union_empty _).le _ _, hx, map_zero]
    rw [hu, hfx'0] at hδ_nat
    obtain ⟨v, hv⟩ := (ShortComplex.moduleCat_exact_iff _).1
      (nbhdMV_exact₃ (isClosed_fiberSlice hA hT₁) (isClosed_fiberSlice hA hT₂) isClosed_empty
        isClosed_empty (Set.empty_subset _) (Set.empty_subset _) m (m + 1)) _ hδ_nat.symm
    dsimp only [ShortComplex.mk] at v hv
    let N₁ := nbhdCohomology (TopCat.of (Y × ↥K)) (fiberSlice A T₁) ∅ m
    let N₂ := nbhdCohomology (TopCat.of (Y × ↥K)) (fiberSlice A T₂) ∅ m
    let M₁ := nbhdCohomology (TopCat.of Y) T₁ ∅ m
    let M₂ := nbhdCohomology (TopCat.of Y) T₂ ∅ m
    obtain ⟨w₁, hw₁⟩ := ((ConcreteCategory.isIso_iff_bijective _).1
      (ih m (Nat.lt_succ_self m) T₁ hT₁ (hT₁S.trans hSC))).2 ((biprod.fst : N₁ ⊞ N₂ ⟶ N₁) v)
    obtain ⟨w₂, hw₂⟩ := ((ConcreteCategory.isIso_iff_bijective _).1
      (ih m (Nat.lt_succ_self m) T₂ hT₂ (hT₂S.trans hSC))).2 ((biprod.snd : N₁ ⊞ N₂ ⟶ N₂) v)
    let w : ↑(M₁ ⊞ M₂) := (biprod.inl : M₁ ⟶ M₁ ⊞ M₂) w₁ + (biprod.inr : M₂ ⟶ M₁ ⊞ M₂) w₂
    have hfw : nbhdCohomologyMap (projFst Y K)
          ((mapsTo_fst_fiberSlice A T₁).inter_inter (mapsTo_fst_fiberSlice A T₂))
          ((mapsTo_empty_empty (projFst Y K)).inter_inter (mapsTo_empty_empty (projFst Y K))) m
          (nbhdMVFromBiprod (X := TopCat.of Y) (A₁ := T₁) (A₂ := T₂) (B₁ := ∅) (B₂ := ∅) m w) =
        nbhdCohomologyMap (projFst Y K)
          ((mapsTo_fst_fiberSlice A T₁).inter_inter (mapsTo_fst_fiberSlice A T₂))
          ((mapsTo_empty_empty (projFst Y K)).inter_inter (mapsTo_empty_empty (projFst Y K))) m
          u := by
      have hvw : nbhdMVFromBiprod (X := TopCat.of (Y × ↥K)) (A₁ := fiberSlice A T₁)
          (A₂ := fiberSlice A T₂) (B₁ := ∅) (B₂ := ∅) m v =
          nbhdCohomologyMap (projFst Y K)
            ((mapsTo_fst_fiberSlice A T₁).inter_inter (mapsTo_fst_fiberSlice A T₂))
            ((mapsTo_empty_empty (projFst Y K)).inter_inter
              (mapsTo_empty_empty (projFst Y K))) m u := hv
      rw [← hvw, biprod_decomp v, ← hw₁, ← hw₂]
      dsimp only [w]
      simp only [map_add]
      rw [← ConcreteCategory.comp_apply biprod.inl, ← ConcreteCategory.comp_apply biprod.inr,
        inl_nbhdMVFromBiprod, inr_nbhdMVFromBiprod,
        ← ConcreteCategory.comp_apply biprod.inl, ← ConcreteCategory.comp_apply biprod.inr,
        inl_nbhdMVFromBiprod, inr_nbhdMVFromBiprod, moduleCat_neg_apply, moduleCat_neg_apply,
        map_neg]
      rw [map_res_comm (projFst Y K) _ _ (mapsTo_fst_fiberSlice A T₁)
          (mapsTo_empty_empty (projFst Y K)) Set.inter_subset_left Set.inter_subset_left _ _,
        map_res_comm (projFst Y K) _ _ (mapsTo_fst_fiberSlice A T₂)
          (mapsTo_empty_empty (projFst Y K)) Set.inter_subset_right Set.inter_subset_right _ _]
    have hu_eq : nbhdMVFromBiprod (X := TopCat.of Y) (A₁ := T₁) (A₂ := T₂) (B₁ := ∅) (B₂ := ∅) m w =
        u :=
      ((ConcreteCategory.isIso_iff_bijective _).1
        (isIso_fst_inter (ih m (Nat.lt_succ_self m) (T₁ ∩ T₂) (hT₁.inter hT₂)
          (Set.inter_subset_left.trans (hT₁S.trans hSC))))).1 hfw
    rw [← hu, ← hu_eq, ← ConcreteCategory.comp_apply,
      nbhdMVFromBiprod_δ hT₁ hT₂ isClosed_empty isClosed_empty
        (Set.empty_subset _) (Set.empty_subset _) m (m + 1) rfl,
      moduleCat_zero_apply]

/-- Surjectivity gluing: if a class `z ∈ ℋ^n(Y × K; fiberSlice A S, ∅)` lifts over closed
`T₁, T₂ ⊆ S`, then it lifts over `T₁ ∪ T₂`. -/
private lemma exists_lift_union {A : Set (Y × ↥K)} {C : Set Y} (hA : IsClosed A) {n : ℕ}
    (ih : ∀ m < n, ∀ T : Set Y, IsClosed T → T ⊆ C →
      IsIso (nbhdCohomologyMap (projFst Y K) (mapsTo_fst_fiberSlice A T)
        (mapsTo_empty_empty (projFst Y K)) m))
    (hinj : ∀ T : Set Y, IsClosed T → T ⊆ C →
      Function.Injective (nbhdCohomologyMap (projFst Y K) (mapsTo_fst_fiberSlice A T)
        (mapsTo_empty_empty (projFst Y K)) n))
    {S T₁ T₂ : Set Y} (hSC : S ⊆ C) (hT₁ : IsClosed T₁) (hT₂ : IsClosed T₂)
    (hT₁S : T₁ ⊆ S) (hT₂S : T₂ ⊆ S)
    {z : nbhdCohomology (TopCat.of (Y × ↥K)) (fiberSlice A S) ∅ n}
    {w₁ : nbhdCohomology (TopCat.of Y) T₁ ∅ n} {w₂ : nbhdCohomology (TopCat.of Y) T₂ ∅ n}
    (hw₁ : nbhdCohomologyMap (projFst Y K) (mapsTo_fst_fiberSlice A T₁)
        (mapsTo_empty_empty (projFst Y K)) n w₁ =
      nbhdCohomologyRes (fiberSlice_mono A hT₁S) Set.Subset.rfl n z)
    (hw₂ : nbhdCohomologyMap (projFst Y K) (mapsTo_fst_fiberSlice A T₂)
        (mapsTo_empty_empty (projFst Y K)) n w₂ =
      nbhdCohomologyRes (fiberSlice_mono A hT₂S) Set.Subset.rfl n z) :
    ∃ w : nbhdCohomology (TopCat.of Y) (T₁ ∪ T₂) ∅ n,
      nbhdCohomologyMap (projFst Y K) (mapsTo_fst_fiberSlice A (T₁ ∪ T₂))
          (mapsTo_empty_empty (projFst Y K)) n w =
        nbhdCohomologyRes (fiberSlice_mono A (Set.union_subset hT₁S hT₂S)) Set.Subset.rfl n z := by
  let M₁ := nbhdCohomology (TopCat.of Y) T₁ ∅ n
  let M₂ := nbhdCohomology (TopCat.of Y) T₂ ∅ n
  let p : ↑(M₁ ⊞ M₂) := (biprod.inl : M₁ ⟶ M₁ ⊞ M₂) w₁ + (biprod.inr : M₂ ⟶ M₁ ⊞ M₂) w₂
  have hp0 :
      nbhdMVFromBiprod (X := TopCat.of Y) (A₁ := T₁) (A₂ := T₂) (B₁ := ∅) (B₂ := ∅) n p = 0 := by
    have hinj_I : Function.Injective (nbhdCohomologyMap (projFst Y K)
        ((mapsTo_fst_fiberSlice A T₁).inter_inter (mapsTo_fst_fiberSlice A T₂))
        ((mapsTo_empty_empty (projFst Y K)).inter_inter
          (mapsTo_empty_empty (projFst Y K))) n) := by
      rw [fst_inter_factor]
      have h1 := ((ConcreteCategory.isIso_iff_bijective _).1
        (nbhdCohomologyEqIso (X := TopCat.of Y) (A := T₁ ∩ T₂) (B := (∅ : Set Y) ∩ ∅)
          rfl (Set.inter_empty (∅ : Set Y)) n).isIso_hom).1
      have h2 := hinj (T₁ ∩ T₂) (hT₁.inter hT₂) (Set.inter_subset_left.trans (hT₁S.trans hSC))
      have h3 := ((ConcreteCategory.isIso_iff_bijective _).1
        (nbhdCohomologyEqIso (X := TopCat.of (Y × ↥K)) (fiberSlice_inter A T₁ T₂)
          (Set.inter_empty (∅ : Set (Y × ↥K))).symm n).isIso_hom).1
      exact (h3.comp h2).comp h1
    have hp_val : nbhdMVFromBiprod (X := TopCat.of Y) (A₁ := T₁) (A₂ := T₂) (B₁ := ∅) (B₂ := ∅) n
        p = nbhdCohomologyRes Set.inter_subset_left Set.inter_subset_left n w₁ +
          -(nbhdCohomologyRes Set.inter_subset_right Set.inter_subset_right n w₂) := by
      dsimp only [p]
      rw [map_add, ← ConcreteCategory.comp_apply biprod.inl,
        ← ConcreteCategory.comp_apply biprod.inr, inl_nbhdMVFromBiprod, inr_nbhdMVFromBiprod,
        moduleCat_neg_apply]
    apply hinj_I; rw [hp_val, map_zero, map_add, map_neg]
    rw [map_res_comm (projFst Y K) _ _ (mapsTo_fst_fiberSlice A T₁)
        (mapsTo_empty_empty (projFst Y K)) Set.inter_subset_left Set.inter_subset_left _ _,
      map_res_comm (projFst Y K) _ _ (mapsTo_fst_fiberSlice A T₂)
        (mapsTo_empty_empty (projFst Y K)) Set.inter_subset_right Set.inter_subset_right _ _,
      hw₁, hw₂, ← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply,
      nbhdCohomologyRes_comp, nbhdCohomologyRes_comp, add_neg_cancel]
  obtain ⟨w₀, hw₀⟩ := (ShortComplex.moduleCat_exact_iff _).1
    (nbhdMV_exact₂ hT₁ hT₂ isClosed_empty isClosed_empty (Set.empty_subset _)
      (Set.empty_subset _) n) p hp0
  dsimp only [ShortComplex.mk] at w₀ hw₀
  have hw₀_1 : nbhdCohomologyRes Set.subset_union_left Set.subset_union_left n w₀ = w₁ := by
    have h := congrArg (fun a ↦ (biprod.fst : M₁ ⊞ M₂ ⟶ M₁) a) hw₀
    rw [← ConcreteCategory.comp_apply, nbhdMVToBiprod_fst] at h
    dsimp only [p] at h
    rw [map_add, ← ConcreteCategory.comp_apply biprod.inl, ← ConcreteCategory.comp_apply biprod.inr,
      biprod.inl_fst, biprod.inr_fst] at h
    simpa using h
  have hw₀_2 : nbhdCohomologyRes Set.subset_union_right Set.subset_union_right n w₀ = w₂ := by
    have h := congrArg (fun a ↦ (biprod.snd : M₁ ⊞ M₂ ⟶ M₂) a) hw₀
    rw [← ConcreteCategory.comp_apply, nbhdMVToBiprod_snd] at h
    dsimp only [p] at h
    rw [map_add, ← ConcreteCategory.comp_apply biprod.inl, ← ConcreteCategory.comp_apply biprod.inr,
      biprod.inl_snd, biprod.inr_snd] at h
    simpa using h
  let e : nbhdCohomology (TopCat.of (Y × ↥K)) (fiberSlice A T₁ ∪ fiberSlice A T₂)
      ((∅ : Set (Y × ↥K)) ∪ ∅) n :=
    nbhdCohomologyRes (Set.union_subset (fiberSlice_mono A hT₁S) (fiberSlice_mono A hT₂S))
        (Set.union_empty (∅ : Set (Y × ↥K))).le n z -
      nbhdCohomologyMap (projFst Y K)
        ((mapsTo_fst_fiberSlice A T₁).union_union (mapsTo_fst_fiberSlice A T₂))
        ((mapsTo_empty_empty (projFst Y K)).union_union (mapsTo_empty_empty (projFst Y K))) n w₀
  have he0 : nbhdMVToBiprod (X := TopCat.of (Y × ↥K)) (A₁ := fiberSlice A T₁)
      (A₂ := fiberSlice A T₂) (B₁ := ∅) (B₂ := ∅) n e = 0 := by
    refine biprod_eq_zero_of_fst_snd ?_ ?_
    · rw [← ConcreteCategory.comp_apply, nbhdMVToBiprod_fst]; dsimp only [e]
      rw [map_sub, ← ConcreteCategory.comp_apply, nbhdCohomologyRes_comp,
        ← map_res_comm (projFst Y K) (mapsTo_fst_fiberSlice A T₁)
          (mapsTo_empty_empty (projFst Y K)) _ _ _ _ Set.subset_union_left Set.subset_union_left,
        hw₀_1, hw₁, sub_self]
    · rw [← ConcreteCategory.comp_apply, nbhdMVToBiprod_snd]; dsimp only [e]
      rw [map_sub, ← ConcreteCategory.comp_apply, nbhdCohomologyRes_comp,
        ← map_res_comm (projFst Y K) (mapsTo_fst_fiberSlice A T₂)
          (mapsTo_empty_empty (projFst Y K)) _ _ _ _ Set.subset_union_right Set.subset_union_right,
        hw₀_2, hw₂, sub_self]
  suffices hlift : ∃ w' : nbhdCohomology (TopCat.of Y) (T₁ ∪ T₂) ((∅ : Set Y) ∪ ∅) n,
      nbhdCohomologyMap (projFst Y K)
        ((mapsTo_fst_fiberSlice A T₁).union_union (mapsTo_fst_fiberSlice A T₂))
        ((mapsTo_empty_empty (projFst Y K)).union_union (mapsTo_empty_empty (projFst Y K))) n w' =
      nbhdCohomologyRes (Set.union_subset (fiberSlice_mono A hT₁S) (fiberSlice_mono A hT₂S))
        (Set.union_empty (∅ : Set (Y × ↥K))).le n z by
    obtain ⟨w', hw'⟩ := hlift
    refine ⟨nbhdCohomologyRes Set.Subset.rfl (Set.union_empty (∅ : Set Y)).ge n w', ?_⟩
    rw [← ConcreteCategory.comp_apply, nbhdCohomologyRes_comp_map]
    have hres := congrArg (nbhdCohomologyRes (fiberSlice_union A T₁ T₂).le
      (Set.union_empty (∅ : Set (Y × ↥K))).ge n) hw'
    rwa [← ConcreteCategory.comp_apply, nbhdCohomologyMap_comp_res,
      ← ConcreteCategory.comp_apply, nbhdCohomologyRes_comp] at hres
  cases n with
  | zero =>
    have he_eq : e = 0 :=
      ((ModuleCat.mono_iff_injective _).1 mono_nbhdMVToBiprod_zero) (he0.trans (map_zero _).symm)
    exact ⟨w₀, (sub_eq_zero.1 he_eq).symm⟩
  | succ m =>
    obtain ⟨u', hu'⟩ := (ShortComplex.moduleCat_exact_iff _).1
      (nbhdMV_exact₁ (isClosed_fiberSlice hA hT₁) (isClosed_fiberSlice hA hT₂) isClosed_empty
        isClosed_empty (Set.empty_subset _) (Set.empty_subset _) m (m + 1)) e he0
    dsimp only [ShortComplex.mk] at u' hu'
    obtain ⟨u, hu⟩ := ((ConcreteCategory.isIso_iff_bijective _).1
      (isIso_fst_inter (ih m (Nat.lt_succ_self m) (T₁ ∩ T₂) (hT₁.inter hT₂)
        (Set.inter_subset_left.trans (hT₁S.trans hSC))))).2 u'
    refine ⟨w₀ + (nbhdMVδ hT₁ hT₂ isClosed_empty isClosed_empty (Set.empty_subset _)
        (Set.empty_subset _) m (m + 1)) u, ?_⟩
    have hδ_nat := ConcreteCategory.congr_hom (nbhdMVδ_naturality
      (isClosed_fiberSlice hA hT₁) (isClosed_fiberSlice hA hT₂) isClosed_empty isClosed_empty
      (Set.empty_subset _) (Set.empty_subset _) hT₁ hT₂ isClosed_empty isClosed_empty
      (Set.empty_subset _) (Set.empty_subset _) (projFst Y K)
      (mapsTo_fst_fiberSlice A T₁) (mapsTo_fst_fiberSlice A T₂)
      (mapsTo_empty_empty (projFst Y K)) (mapsTo_empty_empty (projFst Y K)) m (m + 1)) u
    simp only [ConcreteCategory.comp_apply] at hδ_nat
    rw [map_add, hδ_nat, hu, hu']; dsimp only [e]; abel

end TopoMV

end TopoHelpers

section ConvexHelpers

variable {Y : Type} [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {K : Set E} [CompactSpace ↥K]

/-- Local lifting: any class in `ℋ^n(Y × K; fiberSlice A S, ∅)` lifts to `ℋ^n(Y; S ∩ N, ∅)` on
some closed neighborhood `N ∈ 𝓝 y₀` of any point `y₀ ∈ S`. -/
private lemma exists_closed_nhd_restrict_mem_range (hK_conv : Convex ℝ K)
    {A : Set (Y × ↥K)} {C : Set Y} (hA : IsClosed A)
    (hfib : ∀ y ∈ C, ({k : ↥K | (y, k) ∈ A}).Nonempty ∧
      Convex ℝ (Subtype.val '' {k : ↥K | (y, k) ∈ A}))
    {S : Set Y} (hSC : S ⊆ C) {y₀ : Y} (hy₀ : y₀ ∈ S) {n : ℕ}
    (z : nbhdCohomology (TopCat.of (Y × ↥K)) (fiberSlice A S) ∅ n) :
    ∃ (N : Set Y) (_ : IsClosed N) (_ : N ∈ 𝓝 y₀)
      (w : nbhdCohomology (TopCat.of Y) (S ∩ N) ∅ n),
      nbhdCohomologyMap (projFst Y K) (mapsTo_fst_fiberSlice A (S ∩ N))
          (mapsTo_empty_empty (projFst Y K)) n w =
        nbhdCohomologyRes (fiberSlice_mono A (Set.inter_subset_left : S ∩ N ⊆ S))
          Set.Subset.rfl n z := by
  have hy₀C := hSC hy₀
  have hpt := isIso_nbhdCohomologyMap_fst_singleton hK_conv hA y₀ (hfib y₀ hy₀C).1
    (hfib y₀ hy₀C).2 n
  obtain ⟨w₀, hw₀⟩ := ((ConcreteCategory.isIso_iff_bijective _).1 hpt).2
    (nbhdCohomologyRes (fiberSlice_mono A (Set.singleton_subset_iff.2 hy₀)) Set.Subset.rfl n z)
  obtain ⟨Q, -, u, rfl⟩ := exists_nbhdCohomologyι_eq w₀ ⊥
  obtain ⟨N₁, hN₁_nhd, hN₁_cl, hN₁_sub⟩ :=
    exists_mem_nhds_isClosed_subset (Q.isOpen_U.mem_nhds (Q.subset_U rfl))
  let Q₁ : OpenNhdPair (TopCat.of Y) (S ∩ N₁) ∅ :=
    ⟨Q.U, Q.V, Q.isOpen_U, Q.isOpen_V, Set.inter_subset_right.trans hN₁_sub,
      Set.empty_subset _, Q.V_subset_U⟩
  let w₁ : nbhdCohomology (TopCat.of Y) (S ∩ N₁) ∅ n := nbhdCohomologyι n Q₁ u
  have hy₀1 : y₀ ∈ S ∩ N₁ := ⟨hy₀, mem_of_mem_nhds hN₁_nhd⟩
  have hw₁_res : nbhdCohomologyRes (Set.singleton_subset_iff.2 hy₀1) Set.Subset.rfl n w₁ =
      nbhdCohomologyι n Q u := by
    dsimp only [w₁]; rw [← ConcreteCategory.comp_apply, nbhdCohomologyι_res]
  let d : nbhdCohomology (TopCat.of (Y × ↥K)) (fiberSlice A (S ∩ N₁)) ∅ n :=
    nbhdCohomologyMap (projFst Y K) (mapsTo_fst_fiberSlice A (S ∩ N₁))
      (mapsTo_empty_empty (projFst Y K)) n w₁ -
      nbhdCohomologyRes (fiberSlice_mono A Set.inter_subset_left) Set.Subset.rfl n z
  have hd0 : nbhdCohomologyRes (fiberSlice_mono A (Set.singleton_subset_iff.2 hy₀1))
      Set.Subset.rfl n d = 0 := by
    dsimp only [d]
    rw [map_sub, ← map_res_comm (projFst Y K) (mapsTo_fst_fiberSlice A {y₀})
        (mapsTo_empty_empty (projFst Y K)) _ _ _ _ (Set.singleton_subset_iff.2 hy₀1) Set.Subset.rfl,
      hw₁_res, hw₀, ← ConcreteCategory.comp_apply, nbhdCohomologyRes_comp, sub_self]
  obtain ⟨N₂, hN₂_cl, hN₂_nhd, hdN₂⟩ := exists_closed_nhd_restrict_eq_zero_total hA hy₀1 d hd0
  have hN_eq : S ∩ (N₁ ∩ N₂) = (S ∩ N₁) ∩ N₂ := (Set.inter_assoc S N₁ N₂).symm
  refine ⟨N₁ ∩ N₂, hN₁_cl.inter hN₂_cl, Filter.inter_mem hN₁_nhd hN₂_nhd,
    nbhdCohomologyRes (Set.inter_subset_inter_right S Set.inter_subset_left)
      Set.Subset.rfl n w₁, ?_⟩
  rw [← ConcreteCategory.comp_apply, nbhdCohomologyRes_comp_map]
  have h1 := congrArg (nbhdCohomologyRes (fiberSlice_mono A hN_eq.le) Set.Subset.rfl n) hdN₂
  rw [map_zero, ← ConcreteCategory.comp_apply, nbhdCohomologyRes_comp] at h1
  dsimp only [d] at h1
  rw [map_sub, ← ConcreteCategory.comp_apply (nbhdCohomologyMap _ _ _ n),
    nbhdCohomologyMap_comp_res, ← ConcreteCategory.comp_apply (nbhdCohomologyRes _ _ n),
    nbhdCohomologyRes_comp, sub_eq_zero] at h1
  exact h1

/-- Injectivity of `fst^*` at degree `n` on all closed `S ⊆ C`, given the inductive hypothesis for
degrees `< n`. -/
private lemma injective_fst_of_ih (hK_conv : Convex ℝ K) {A : Set (Y × ↥K)} {C : Set Y}
    (hA : IsClosed A)
    (hfib : ∀ y ∈ C, ({k : ↥K | (y, k) ∈ A}).Nonempty ∧
      Convex ℝ (Subtype.val '' {k : ↥K | (y, k) ∈ A}))
    {n : ℕ}
    (ih : ∀ m < n, ∀ T : Set Y, IsClosed T → T ⊆ C →
      IsIso (nbhdCohomologyMap (projFst Y K) (mapsTo_fst_fiberSlice A T)
        (mapsTo_empty_empty (projFst Y K)) m))
    {S : Set Y} (hS : IsClosed S) (hSC : S ⊆ C) :
    Function.Injective (nbhdCohomologyMap (projFst Y K) (mapsTo_fst_fiberSlice A S)
      (mapsTo_empty_empty (projFst Y K)) n) := by
  intro x₁ x₂ hEq; rw [← sub_eq_zero] at hEq ⊢; rw [← map_sub] at hEq; set x := x₁ - x₂
  have hloc : ∀ y ∈ S, ∃ N : Set Y, IsClosed N ∧ N ∈ 𝓝 y ∧
      nbhdCohomologyRes (Set.inter_subset_left : S ∩ N ⊆ S) Set.Subset.rfl n x = 0 := by
    intro y hy
    have hpt := isIso_nbhdCohomologyMap_fst_singleton hK_conv hA y (hfib y (hSC hy)).1
      (hfib y (hSC hy)).2 n
    have hy0 : nbhdCohomologyRes (Set.singleton_subset_iff.2 hy) Set.Subset.rfl n x = 0 := by
      apply ((ConcreteCategory.isIso_iff_bijective _).1 hpt).1
      rw [map_zero, map_res_comm (projFst Y K) _ _ (mapsTo_fst_fiberSlice A S)
        (mapsTo_empty_empty (projFst Y K))
        (fiberSlice_mono A (Set.singleton_subset_iff.2 hy)) Set.Subset.rfl _ _, hEq, map_zero]
    exact exists_closed_nhd_restrict_eq_zero_base hy x hy0
  choose N hN_cl hN_nhd hN_zero using hloc
  have hcov : S ⊆ ⋃ (y : S), interior (N y.1 y.2) := fun y hy ↦
    Set.mem_iUnion.2 ⟨⟨y, hy⟩, mem_interior_iff_mem_nhds.2 (hN_nhd y hy)⟩
  obtain ⟨t, ht⟩ := hS.isCompact.elim_finite_subcover (fun y : S ↦ interior (N y.1 y.2))
    (fun _ ↦ isOpen_interior) hcov
  have hU_sub : ∀ s : Finset S, (⋃ y ∈ s, S ∩ N y.1 y.2) ⊆ S := fun _ ↦
    Set.iUnion₂_subset fun _ _ ↦ Set.inter_subset_left
  have hU_cl : ∀ s : Finset S, IsClosed (⋃ y ∈ s, S ∩ N y.1 y.2) := fun s ↦
    isClosed_biUnion_finset fun y _ ↦ hS.inter (hN_cl y.1 y.2)
  have hfin : ∀ s : Finset S, nbhdCohomologyRes (hU_sub s) Set.Subset.rfl n x = 0 := by
    intro s
    refine Finset.cons_induction_on s ?_ ?_
    · have hZ : IsZero (nbhdCohomology (TopCat.of Y)
          (⋃ y ∈ (∅ : Finset S), S ∩ N y.1 y.2) ∅ n) := by
        simpa using isZero_nbhdCohomology_self (TopCat.of Y) ∅ n
      exact isZero_eq hZ _ 0
    · intro a s ha ihs
      have hset : (⋃ y ∈ s.cons a ha, S ∩ N y.1 y.2) =
          (S ∩ N a.1 a.2) ∪ (⋃ y ∈ s, S ∩ N y.1 y.2) := by
        ext y; simp [Finset.mem_cons]
      have hg := restrict_union_eq_zero hA ih hSC (hS.inter (hN_cl a.1 a.2)) (hU_cl s)
        Set.inter_subset_left (hU_sub s) hEq (hN_zero a.1 a.2) ihs
      have h1 := congrArg (nbhdCohomologyRes hset.le Set.Subset.rfl n) hg
      rwa [map_zero, ← ConcreteCategory.comp_apply, nbhdCohomologyRes_comp] at h1
  have hEqS : S = ⋃ y ∈ t, S ∩ N y.1 y.2 :=
    Set.Subset.antisymm (fun y hy ↦ by
      obtain ⟨z, hz, hyz⟩ := Set.mem_iUnion₂.1 (ht hy)
      exact Set.mem_iUnion₂.2 ⟨z, hz, hy, interior_subset hyz⟩) (hU_sub t)
  have hres := congrArg (nbhdCohomologyRes hEqS.le Set.Subset.rfl n) (hfin t)
  rwa [map_zero, ← ConcreteCategory.comp_apply, nbhdCohomologyRes_comp,
    nbhdCohomologyRes_self] at hres

/-- Strong-induction Vietoris–Begle for `fiberSlice A S` over any closed `S ⊆ C`. -/
private lemma isIso_nbhdCohomologyMap_fst_fiberSlice (hK_conv : Convex ℝ K)
    {A : Set (Y × ↥K)} {C : Set Y} (hA : IsClosed A)
    (hfib : ∀ y ∈ C, ({k : ↥K | (y, k) ∈ A}).Nonempty ∧
      Convex ℝ (Subtype.val '' {k : ↥K | (y, k) ∈ A})) :
    ∀ n : ℕ, ∀ S : Set Y, IsClosed S → S ⊆ C →
      IsIso (nbhdCohomologyMap (projFst Y K) (mapsTo_fst_fiberSlice A S)
        (mapsTo_empty_empty (projFst Y K)) n) := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    have hinj : ∀ T : Set Y, IsClosed T → T ⊆ C →
        Function.Injective (nbhdCohomologyMap (projFst Y K) (mapsTo_fst_fiberSlice A T)
          (mapsTo_empty_empty (projFst Y K)) n) :=
      fun T hT hTC ↦ injective_fst_of_ih hK_conv hA hfib ih hT hTC
    intro S hS hSC; rw [ConcreteCategory.isIso_iff_bijective]
    refine ⟨hinj S hS hSC, fun z ↦ ?_⟩
    have hloc : ∀ y ∈ S, ∃ (N : Set Y) (_ : IsClosed N) (_ : N ∈ 𝓝 y)
        (w : nbhdCohomology (TopCat.of Y) (S ∩ N) ∅ n),
        nbhdCohomologyMap (projFst Y K) (mapsTo_fst_fiberSlice A (S ∩ N))
            (mapsTo_empty_empty (projFst Y K)) n w =
          nbhdCohomologyRes (fiberSlice_mono A (Set.inter_subset_left : S ∩ N ⊆ S))
            Set.Subset.rfl n z :=
      fun y hy ↦ exists_closed_nhd_restrict_mem_range hK_conv hA hfib hSC hy z
    choose N hN_cl hN_nhd wN hwN using hloc
    have hcov : S ⊆ ⋃ (y : S), interior (N y.1 y.2) := fun y hy ↦
      Set.mem_iUnion.2 ⟨⟨y, hy⟩, mem_interior_iff_mem_nhds.2 (hN_nhd y hy)⟩
    obtain ⟨t, ht⟩ := hS.isCompact.elim_finite_subcover (fun y : S ↦ interior (N y.1 y.2))
      (fun _ ↦ isOpen_interior) hcov
    have hU_sub : ∀ s : Finset S, (⋃ y ∈ s, S ∩ N y.1 y.2) ⊆ S := fun _ ↦
      Set.iUnion₂_subset fun _ _ ↦ Set.inter_subset_left
    have hU_cl : ∀ s : Finset S, IsClosed (⋃ y ∈ s, S ∩ N y.1 y.2) := fun s ↦
      isClosed_biUnion_finset fun y _ ↦ hS.inter (hN_cl y.1 y.2)
    have hfin : ∀ s : Finset S,
        ∃ w : nbhdCohomology (TopCat.of Y) (⋃ y ∈ s, S ∩ N y.1 y.2) ∅ n,
          nbhdCohomologyMap (projFst Y K) (mapsTo_fst_fiberSlice A (⋃ y ∈ s, S ∩ N y.1 y.2))
              (mapsTo_empty_empty (projFst Y K)) n w =
            nbhdCohomologyRes (fiberSlice_mono A (hU_sub s)) Set.Subset.rfl n z := by
      intro s
      refine Finset.cons_induction_on s ?_ ?_
      · refine ⟨0, ?_⟩
        have hZ : IsZero (nbhdCohomology (TopCat.of (Y × ↥K))
            (fiberSlice A (⋃ y ∈ (∅ : Finset S), S ∩ N y.1 y.2)) ∅ n) := by
          simpa [fiberSlice] using isZero_nbhdCohomology_self (TopCat.of (Y × ↥K)) ∅ n
        exact isZero_eq hZ _ _
      · intro a s ha ⟨ws, hws⟩
        obtain ⟨wu, hwu⟩ := exists_lift_union hA ih hinj hSC (hS.inter (hN_cl a.1 a.2)) (hU_cl s)
          Set.inter_subset_left (hU_sub s) (hwN a.1 a.2) hws
        have hset : (⋃ y ∈ s.cons a ha, S ∩ N y.1 y.2) =
            (S ∩ N a.1 a.2) ∪ (⋃ y ∈ s, S ∩ N y.1 y.2) := by
          ext y; simp [Finset.mem_cons]
        refine ⟨nbhdCohomologyRes hset.le Set.Subset.rfl n wu, ?_⟩
        rw [← ConcreteCategory.comp_apply, nbhdCohomologyRes_comp_map]
        have h1 := congrArg (nbhdCohomologyRes (fiberSlice_mono A hset.le) Set.Subset.rfl n) hwu
        rwa [← ConcreteCategory.comp_apply, nbhdCohomologyMap_comp_res,
          ← ConcreteCategory.comp_apply, nbhdCohomologyRes_comp] at h1
    obtain ⟨wt, hwt⟩ := hfin t
    have hEqS : S = ⋃ y ∈ t, S ∩ N y.1 y.2 :=
      Set.Subset.antisymm (fun y hy ↦ by
        obtain ⟨y', hy', hyy'⟩ := Set.mem_iUnion₂.1 (ht hy)
        exact Set.mem_iUnion₂.2 ⟨y', hy', hy, interior_subset hyy'⟩) (hU_sub t)
    refine ⟨nbhdCohomologyRes hEqS.le Set.Subset.rfl n wt, ?_⟩
    rw [← ConcreteCategory.comp_apply, nbhdCohomologyRes_comp_map]
    have h1 := congrArg (nbhdCohomologyRes (fiberSlice_mono A hEqS.le) Set.Subset.rfl n) hwt
    rwa [← ConcreteCategory.comp_apply, nbhdCohomologyMap_comp_res,
      ← ConcreteCategory.comp_apply, nbhdCohomologyRes_comp, nbhdCohomologyRes_self] at h1

end ConvexHelpers

/-- **Absolute convex-fiber Vietoris–Begle theorem**: for compact Hausdorff `Y`, compact convex
`K ⊆ E`, closed `A ⊆ Y × K`, and closed `C ⊆ Y` with `A ⊆ fst⁻¹(C)` whose fibers over `C` are
nonempty and convex, `fst^* : ℋ^n(Y; C, ∅) ⟶ ℋ^n(Y × K; A, ∅)` is an isomorphism. -/
theorem isIso_nbhdCohomologyMap_fst_convex {Y : Type} [TopologicalSpace Y] [CompactSpace Y]
    [T2Space Y] {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : Set E} (hK_comp : IsCompact K) (hK_conv : Convex ℝ K)
    {A : Set (Y × ↥K)} {C : Set Y} (hA : IsClosed A) (hC : IsClosed C)
    (hsub : A ⊆ Prod.fst ⁻¹' C)
    (hfib : ∀ y ∈ C, ({k : ↥K | (y, k) ∈ A}).Nonempty ∧
      Convex ℝ (Subtype.val '' {k : ↥K | (y, k) ∈ A})) (n : ℕ) :
    IsIso (nbhdCohomologyMap (projFst Y K)
      (show Set.MapsTo (projFst Y K) A C from fun _ hx ↦ by rw [projFst_apply]; exact hsub hx)
      (Set.mapsTo_empty (projFst Y K) ∅) n) := by
  have : CompactSpace ↥K := isCompact_iff_compactSpace.1 hK_comp
  have hiso := isIso_nbhdCohomologyMap_fst_fiberSlice hK_conv hA hfib n C hC Set.Subset.rfl
  have hfac : nbhdCohomologyMap (projFst Y K)
        (show Set.MapsTo (projFst Y K) A C from fun _ hx ↦ by rw [projFst_apply]; exact hsub hx)
        (Set.mapsTo_empty (projFst Y K) ∅) n =
      nbhdCohomologyMap (projFst Y K) (mapsTo_fst_fiberSlice A C)
          (mapsTo_empty_empty (projFst Y K)) n ≫
        (nbhdCohomologyEqIso (Set.inter_eq_left.2 hsub) rfl n).hom := by
    simp only [nbhdCohomologyEqIso, nbhdCohomologyMap_comp_res]
  rw [hfac]; exact IsIso.comp_isIso

/-- **Relative convex-fiber Vietoris–Begle theorem**: for compact Hausdorff `Y`, compact convex
`K ⊆ E`, closed pairs `(A, B)` in `Y × K` and `(C, D)` in `Y` with `B ⊆ A`, `D ⊆ C`,
`A ⊆ fst⁻¹(C)`, `B ⊆ fst⁻¹(D)` whose fibers over `C` (resp. `D`) are nonempty and convex,
`fst^* : ℋ^n(Y; C, D) ⟶ ℋ^n(Y × K; A, B)` is an isomorphism in every degree `n`. -/
theorem isIso_nbhdCohomologyMap_fst_convex_rel {Y : Type} [TopologicalSpace Y] [CompactSpace Y]
    [T2Space Y] {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : Set E} (hK_comp : IsCompact K) (hK_conv : Convex ℝ K)
    {A B : Set (Y × ↥K)} {C D : Set Y}
    (hA : IsClosed A) (hB : IsClosed B) (hC : IsClosed C) (hD : IsClosed D)
    (hBA : B ⊆ A) (hDC : D ⊆ C) (hsubA : A ⊆ Prod.fst ⁻¹' C) (hsubB : B ⊆ Prod.fst ⁻¹' D)
    (hfibA : ∀ y ∈ C, ({k : ↥K | (y, k) ∈ A}).Nonempty ∧
      Convex ℝ (Subtype.val '' {k : ↥K | (y, k) ∈ A}))
    (hfibB : ∀ y ∈ D, ({k : ↥K | (y, k) ∈ B}).Nonempty ∧
      Convex ℝ (Subtype.val '' {k : ↥K | (y, k) ∈ B})) (n : ℕ) :
    IsIso (nbhdCohomologyMap (projFst Y K)
      (show Set.MapsTo (projFst Y K) A C from fun _ hx ↦ by rw [projFst_apply]; exact hsubA hx)
      (show Set.MapsTo (projFst Y K) B D from fun _ hx ↦ by rw [projFst_apply]; exact hsubB hx)
      n) :=
  isIso_nbhdCohomologyMap_outer_of_total_inner hBA (Set.empty_subset B) hDC (Set.empty_subset D)
    (projFst Y K) (fun _ hx ↦ by rw [projFst_apply]; exact hsubA hx)
    (fun _ hx ↦ by rw [projFst_apply]; exact hsubB hx) (Set.mapsTo_empty (projFst Y K) ∅)
    (fun k ↦ isIso_nbhdCohomologyMap_fst_convex hK_comp hK_conv hA hC hsubA hfibA k)
    (fun k ↦ isIso_nbhdCohomologyMap_fst_convex hK_comp hK_conv hB hD hsubB hfibB k) n

end VietorisBegle

end AlgebraicGeometry
