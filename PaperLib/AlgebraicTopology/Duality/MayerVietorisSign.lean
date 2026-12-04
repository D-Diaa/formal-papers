module

public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Geometry.Manifold.ChartedSpace
public import Mathlib.Geometry.Manifold.HasGroupoid
public import TauCeti.AlgebraicTopology.Cohomology.CompactSupport.Duality
public import TauCeti.AlgebraicTopology.Cohomology.CompactSupport.MayerVietoris
public import TauCeti.AlgebraicTopology.Singular.MayerVietoris.Basic

import PaperLib.AlgebraicTopology.Duality.MayerVietorisCochain
import TauCeti.AlgebraicTopology.Singular.Subdivision.Small.Relative
import TauCeti.AlgebraicTopology.Singular.Subdivision.Small.Subcomplex

/-!
# Mayer–Vietoris Compatibility for the Poincaré Duality Map

Proof of Square 3 in the Mayer–Vietoris five-lemma argument for Poincaré duality: for an oriented
topological $n$-manifold $M$ covered by open subsets $U, V$ with $U \cup V = M$, the duality map
$D_M \colon H^p_c(M; L) \to H_{q+1}(M; L)$ ($p + q + 1 = n$) intertwines the compactly supported
Mayer–Vietoris connecting morphism $\delta_c \colon H^p_c(M; L) \to H^{p+1}_c(U \cap V; L)$ with
the homology Mayer–Vietoris connecting morphism $\delta_H \colon H_{q+1}(M; L) \to H_q(U \cap V; L)$
up to the sign $(-1)^{p+1}$.

## Main results

In `PaperLib.AlgebraicTopology.Duality.MayerVietorisSign`:
- `dualityMap_comp_mayerVietorisδ`: the Square 3 compatibility identity
  $D_M \gg \delta_H = (-1)^{p+1} (\delta_c \gg D_{U \cap V})$.

## References

- A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, Section 3.3, Lemma 3.36,
  ISBN: `0-521-79540-0`.
-/

public section

noncomputable section

namespace PaperLib.AlgebraicTopology.Duality.MayerVietorisSign

open CategoryTheory Limits MonoidalCategory Module TopologicalSpace Topology Set Opens Simplicial
open TauCeti PaperLib.AlgebraicTopology.Duality.MayerVietorisCochain

section Square3

attribute [local instance] MonoidalPreadditive.monoidalLinearInt

/-- For an open cover `U ⊔ V = ⊤`, the underlying sets satisfy `U ∪ V = Set.univ`. -/
private lemma opens_sup_eq_top_union {X : Type} [TopologicalSpace X] {U V : Opens (TopCat.of X)}
    (hUV : U ⊔ V = ⊤) : (U : Set X) ∪ (V : Set X) = Set.univ := by
  rw [← Opens.coe_sup, hUV, Opens.coe_top]

/-- Part 2 of the small-chain decomposition: the `(U ∩ V)`-piece `z₁` projects to a relative cycle
representing the pulled-back fundamental class of `U ∩ V` along `N = (U ∩ V) ∩ (K ∩ B)`. -/
private lemma exists_small_chain_inter_cycle
    {M E : Type} [TopologicalSpace M] [T2Space M]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E M]
    {n : ℕ} (hn : Module.finrank ℝ E = n) (o : HomologicalOrientation M E n)
    (U V : Opens M) {K B : Set M} (hK : IsCompact K) (hB : IsCompact B)
    (N : Compacts ↥(U ⊓ V)) (hN : (Subtype.val : ↥(U ⊓ V) → M) '' (N : Set _) = K ∩ B)
    (z₀ : ((TopCat.toSSet.obj (TopCat.of ↥((U : Set (TopCat.of M)) \ B))).chainComplex
      (ModuleCat.of ℤ (ULift.{0} ℤ))).X n)
    (z₁ : ((TopCat.toSSet.obj (TopCat.of ↥(U ⊓ V))).chainComplex
      (ModuleCat.of ℤ (ULift.{0} ℤ))).X n)
    (z₂ : ((TopCat.toSSet.obj (TopCat.of ↥((V : Set (TopCat.of M)) \ K))).chainComplex
      (ModuleCat.of ℤ (ULift.{0} ℤ))).X n)
    (zRel : ((TopPair.ofSubset (X := TopCat.of M) (K ∪ B)ᶜ).singularChainComplex
      (ModuleCat.of ℤ (ULift.{0} ℤ))).cycles n)
    (hzRel_i : ((TopPair.ofSubset (X := TopCat.of M) (K ∪ B)ᶜ).singularChainComplex
        (ModuleCat.of ℤ (ULift.{0} ℤ))).iCycles n zRel =
      ((TopPair.ofSubset (X := TopCat.of M) (K ∪ B)ᶜ).singularChainComplexπ
        (ModuleCat.of ℤ (ULift.{0} ℤ))).f n
        ((SSet.chainComplexMap (TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.subtypeVal
            ((U : Set (TopCat.of M)) \ B)))) (ModuleCat.of ℤ (ULift.{0} ℤ))).f n z₀ +
          (SSet.chainComplexMap (TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.subtypeVal
            (U ⊓ V : Set (TopCat.of M))))) (ModuleCat.of ℤ (ULift.{0} ℤ))).f n z₁ +
          (SSet.chainComplexMap (TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.subtypeVal
            ((V : Set (TopCat.of M)) \ K)))) (ModuleCat.of ℤ (ULift.{0} ℤ))).f n z₂))
    (hzRel_π : ((TopPair.ofSubset (X := TopCat.of M) (K ∪ B)ᶜ).singularChainComplex
        (ModuleCat.of ℤ (ULift.{0} ℤ))).homologyπ n zRel = o.fundamentalClassOn hn (hK.union hB)) :
    let PN : TopPair.{0} := TopPair.ofSubset (X := TopCat.of ↥(U ⊓ V)) (N : Set ↥(U ⊓ V))ᶜ
    let R : ModuleCat.{0} ℤ := ModuleCat.of ℤ (ULift.{0} ℤ)
    ∃ zN : (PN.singularChainComplex R).cycles n,
      (PN.singularChainComplex R).iCycles n zN = (PN.singularChainComplexπ R).f n z₁ ∧
      (PN.singularChainComplex R).homologyπ n zN =
        (o.comap (U ⊓ V).isOpenEmbedding').fundamentalClassOn hn N.isCompact := by
  intro PN R
  let X : TopCat.{0} := TopCat.of M
  let j₀ : TopCat.of ↥((U : Set X) \ B) ⟶ X := TopCat.ofHom (ContinuousMap.subtypeVal _)
  let j₁ : TopCat.of ↥(U ⊓ V) ⟶ X := TopCat.ofHom (ContinuousMap.subtypeVal _)
  let j₂ : TopCat.of ↥((V : Set X) \ K) ⟶ X := TopCat.ofHom (ContinuousMap.subtypeVal _)
  let P : TopPair.{0} := TopPair.ofSubset (X := X) (K ∪ B)ᶜ
  let z : ((TopCat.toSSet.obj X).chainComplex R).X n :=
    (SSet.chainComplexMap (TopCat.toSSet.map j₀) R).f n z₀ +
    (SSet.chainComplexMap (TopCat.toSSet.map j₁) R).f n z₁ +
    (SSet.chainComplexMap (TopCat.toSSet.map j₂) R).f n z₂
  let PKB : TopPair.{0} := TopPair.ofSubset (X := X) (K ∩ B)ᶜ
  have hj₁_pre : j₁ ⁻¹' (K ∩ B)ᶜ = (N : Set _)ᶜ := by
    ext x; simp only [Set.mem_preimage, Set.mem_compl_iff, not_iff_not]
    change (x : M) ∈ K ∩ B ↔ x ∈ (N : Set _); rw [← hN, Subtype.val_injective.mem_set_image]
  let jPair : PN ⟶ PKB := TopPair.ofSubsetMap j₁ (fun _ hx ↦ hj₁_pre.symm.subset hx)
  have hjPair_mono : ∀ k, Mono ((TopPair.singularChainComplexMap jPair R).f k) := fun k ↦
    @IsSplitMono.mono _ _ _ _ _
      (isSplitMono_singularChainComplexMap_of_injective R j₁ Subtype.val_injective hj₁_pre k)
  have hπKB_zero {A : Set X} (hA : A ⊆ (K ∩ B)ᶜ)
      (x : ((TopCat.toSSet.obj (TopCat.of ↥A)).chainComplex R).X n) :
      ((PKB.singularChainComplexπ R).f n) ((SSet.chainComplexMap (TopCat.toSSet.map
        (TopCat.ofHom (ContinuousMap.subtypeVal A))) R).f n x) = 0 := by
    let inc : TopCat.of ↥A ⟶ PKB.snd := TopCat.ofHom (ContinuousMap.inclusion hA)
    have hfac : TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.subtypeVal A)) =
        TopCat.toSSet.map inc ≫ (TopPair.toSSetPair.obj PKB).hom :=
      (TopCat.toSSet.map_comp inc PKB.map).symm
    have h1 := SSet.chainComplexMap_f_comp (TopCat.toSSet.map inc)
      (TopPair.toSSetPair.obj PKB).hom R n
    rw [← hfac] at h1
    have hcomp : (SSet.chainComplexMap (TopCat.toSSet.map
          (TopCat.ofHom (ContinuousMap.subtypeVal A))) R).f n ≫
          (PKB.singularChainComplexπ R).f n = 0 :=
      (congrArg (· ≫ _) h1.symm).trans ((Category.assoc _ _ _).trans
        ((congrArg (_ ≫ ·) ((TopPair.toSSetPair.obj PKB).chainComplex_condition_f R n)).trans
          Limits.comp_zero))
    exact ConcreteCategory.congr_hom hcomp x
  have hπ_jPair : (TopPair.singularChainComplexMap jPair R).f n
        ((PN.singularChainComplexπ R).f n z₁) = (PKB.singularChainComplexπ R).f n z := by
    have hnat0 := TopPair.singularChainComplexπ_pair_naturality jPair R
    have hfst : TopPair.Hom.fst jPair = j₁ := TopPair.ofSubsetMap_fst _ _
    rw [hfst] at hnat0
    have hnat : (PKB.singularChainComplexπ R).f n
          ((SSet.chainComplexMap (TopCat.toSSet.map j₁) R).f n z₁) =
        (TopPair.singularChainComplexMap jPair R).f n ((PN.singularChainComplexπ R).f n z₁) :=
      ConcreteCategory.congr_hom (congrArg (fun m ↦ m.f n) hnat0) z₁
    let πf : ((TopCat.toSSet.obj X).chainComplex R).X n ⟶ (PKB.singularChainComplex R).X n :=
      (PKB.singularChainComplexπ R).f n
    change _ = πf ((SSet.chainComplexMap (TopCat.toSSet.map j₀) R).f n z₀ +
      (SSet.chainComplexMap (TopCat.toSSet.map j₁) R).f n z₁ +
      (SSet.chainComplexMap (TopCat.toSSet.map j₂) R).f n z₂)
    rw [map_add, map_add,
      show πf _ = 0 from
        hπKB_zero (show (U : Set X) \ B ⊆ (K ∩ B)ᶜ from fun _ hx hKB ↦ hx.2 hKB.2) z₀,
      show πf _ = 0 from
        hπKB_zero (show (V : Set X) \ K ⊆ (K ∩ B)ᶜ from fun _ hx hKB ↦ hx.2 hKB.1) z₂,
      zero_add, add_zero]
    exact hnat.symm
  let rPair : P ⟶ PKB := TopPair.ofSubsetMap (𝟙 X)
    (TopCat.mapsTo_id_compl (Set.inter_subset_left.trans Set.subset_union_left))
  let zKB : (PKB.singularChainComplex R).cycles n :=
    HomologicalComplex.cyclesMap (TopPair.singularChainComplexMap rPair R) n zRel
  have hzKB_i : (PKB.singularChainComplex R).iCycles n zKB =
      (PKB.singularChainComplexπ R).f n z := by
    have hi := ConcreteCategory.congr_hom
      (HomologicalComplex.cyclesMap_i (TopPair.singularChainComplexMap rPair R) n) zRel
    rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply] at hi
    have hnat0 := TopPair.singularChainComplexπ_pair_naturality rPair R
    have hfst : TopPair.Hom.fst rPair = 𝟙 X := TopPair.ofSubsetMap_fst _ _
    rw [hfst] at hnat0
    have hid : (SSet.chainComplexMap (TopCat.toSSet.map (𝟙 X)) R).f n = 𝟙 _ := by
      rw [TopCat.toSSet.map_id]
      exact congrArg (fun m ↦ m.f n)
        (((SSet.chainComplexFunctor (ModuleCat.{0} ℤ)).obj R).map_id (TopCat.toSSet.obj X))
    have hnat : (PKB.singularChainComplexπ R).f n z =
        (TopPair.singularChainComplexMap rPair R).f n ((P.singularChainComplexπ R).f n z) := by
      have h1 : (PKB.singularChainComplexπ R).f n
            ((SSet.chainComplexMap (TopCat.toSSet.map (𝟙 X)) R).f n z) =
          (TopPair.singularChainComplexMap rPair R).f n ((P.singularChainComplexπ R).f n z) :=
        ConcreteCategory.congr_hom (congrArg (fun m ↦ m.f n) hnat0) z
      simpa only [hid, ModuleCat.id_apply] using h1
    exact hi.trans (by rw [hzRel_i, ← hnat])
  have hd_z₁ : (PN.singularChainComplex R).d n ((ComplexShape.down ℕ).next n)
      ((PN.singularChainComplexπ R).f n z₁) = 0 := by
    apply (ModuleCat.mono_iff_injective _).mp (hjPair_mono _)
    rw [map_zero]
    have hcomm := ConcreteCategory.congr_hom
      ((TopPair.singularChainComplexMap jPair R).comm n ((ComplexShape.down ℕ).next n))
      ((PN.singularChainComplexπ R).f n z₁)
    simp only [ConcreteCategory.comp_apply] at hcomm
    rw [← hcomm, hπ_jPair, ← hzKB_i]
    exact (PKB.singularChainComplex R).moduleCat_d_iCycles_apply n _ zKB
  let zN : (PN.singularChainComplex R).cycles n :=
    (PN.singularChainComplex R).cyclesMk ((PN.singularChainComplexπ R).f n z₁) _ rfl hd_z₁
  have hzN_i : (PN.singularChainComplex R).iCycles n zN = (PN.singularChainComplexπ R).f n z₁ :=
    HomologicalComplex.i_cyclesMk (C := ModuleCat ℤ) (PN.singularChainComplex R) _ _ rfl hd_z₁
  refine ⟨zN, hzN_i, ?_⟩
  have hmap_cyc : HomologicalComplex.cyclesMap (TopPair.singularChainComplexMap jPair R) n zN =
      zKB := by
    apply (PKB.singularChainComplex R).moduleCat_iCycles_injective n
    have hi := ConcreteCategory.congr_hom
      (HomologicalComplex.cyclesMap_i (TopPair.singularChainComplexMap jPair R) n) zN
    rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply] at hi
    rw [hi, hzN_i, hπ_jPair, hzKB_i]
  have hH_jPair : (TopPair.singularHomologyMap jPair R n)
      ((PN.singularChainComplex R).homologyπ n zN) =
      o.fundamentalClassOn hn (hK.inter_right hB.isClosed) := by
    have hnat1 := ConcreteCategory.congr_hom
      (HomologicalComplex.homologyπ_naturality (TopPair.singularChainComplexMap jPair R) n) zN
    have hnat2 := ConcreteCategory.congr_hom
      (HomologicalComplex.homologyπ_naturality (TopPair.singularChainComplexMap rPair R) n) zRel
    rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply] at hnat1 hnat2
    change (HomologicalComplex.homologyMap (TopPair.singularChainComplexMap jPair R) n)
      ((PN.singularChainComplex R).homologyπ n zN) = _
    rw [hnat1, hmap_cyc, ← hnat2, hzRel_π]
    simpa only [TauCeti.localHomologyRestriction_def] using
      o.localHomologyRestriction_fundamentalClassOn_of_subset hn
        (hK.union hB) (hK.inter_right hB.isClosed)
        (Set.inter_subset_left.trans Set.subset_union_left)
  have hH_comap : (TopPair.singularHomologyMap jPair R n)
      ((o.comap (U ⊓ V).isOpenEmbedding').fundamentalClassOn hn N.isCompact) =
      o.fundamentalClassOn hn (hK.inter_right hB.isClosed) := by
    let j₁C : C(↥(U ⊓ V), M) := ⟨(Subtype.val : ↥(U ⊓ V) → M), continuous_subtype_val⟩
    have h1 := o.localHomologyMap_fundamentalClassOn_comap hn
      (j := j₁C) (U ⊓ V).isOpenEmbedding' N.isCompact
    have hsub : (Subtype.val : ↥(U ⊓ V) → M) '' (N : Set _) = K ∩ B := hN
    have h2 : TauCeti.localHomologyRestriction R hsub.ge n
        (o.fundamentalClassOn hn (N.isCompact.image continuous_subtype_val)) =
        o.fundamentalClassOn hn (hK.inter_right hB.isClosed) :=
      o.localHomologyRestriction_fundamentalClassOn_of_subset hn
        (N.isCompact.image continuous_subtype_val) (hK.inter_right hB.isClosed) hsub.ge
    rw [← h1] at h2
    rw [TauCeti.localHomologyMap_def, TauCeti.localHomologyRestriction_def,
      ← ConcreteCategory.comp_apply, ← TopPair.singularHomologyMap_comp] at h2
    have hpeq : TopPair.ofSubsetMap (B := (N : Set ↥(U ⊓ V))ᶜ)
          (B' := ((Subtype.val : ↥(U ⊓ V) → M) '' (N : Set _))ᶜ) (TopCat.ofHom j₁C)
          (fun x hx ⟨y, hy, hyx⟩ ↦ hx (Subtype.ext hyx ▸ hy)) ≫
        TopPair.ofSubsetMap (𝟙 X) (TopCat.mapsTo_id_compl hsub.ge) = jPair := by
      refine TopPair.hom_ext_of_fst _ ?_
      have h1 : TopPair.Hom.fst (TopPair.ofSubsetMap (B := (N : Set ↥(U ⊓ V))ᶜ)
            (B' := ((Subtype.val : ↥(U ⊓ V) → M) '' (N : Set _))ᶜ) (TopCat.ofHom j₁C)
            (fun x hx ⟨y, hy, hyx⟩ ↦ hx (Subtype.ext hyx ▸ hy))) = j₁ :=
        TopPair.ofSubsetMap_fst _ _
      have h2' : TopPair.Hom.fst (TopPair.ofSubsetMap (𝟙 X) (TopCat.mapsTo_id_compl hsub.ge)) =
          𝟙 X := TopPair.ofSubsetMap_fst _ _
      have h3 : TopPair.Hom.fst jPair = j₁ := TopPair.ofSubsetMap_fst _ _
      exact (TopPair.Hom.fst_comp _ _).trans
        ((congrArg₂ (· ≫ ·) h1 h2').trans ((Category.comp_id j₁).trans h3.symm))
    rw [hpeq] at h2; exact h2
  have hpre : (ContinuousMap.subtypeVal (U ⊓ V : Set M)) ⁻¹' (K ∩ B) = (N : Set _) := by
    ext x; simp only [Set.mem_preimage]; change (x : M) ∈ K ∩ B ↔ x ∈ (N : Set _)
    rw [← hN, Subtype.val_injective.mem_set_image]
  have hiso_loc0 := TauCeti.isIso_localHomologyMap R (ContinuousMap.subtypeVal (U ⊓ V : Set M))
    (U ⊓ V).isOpenEmbedding' hpre (hK.inter_right hB.isClosed).isClosed
    (by rw [← hN]; exact Set.image_subset_range _ _) n
  rw [TauCeti.localHomologyMap_def] at hiso_loc0
  have hjPair_eq : TopPair.ofSubsetMap (X := TopCat.of ↥(U ⊓ V)) (Y := X)
        (B := (N : Set _)ᶜ) (B' := (K ∩ B)ᶜ)
        (TopCat.ofHom (ContinuousMap.subtypeVal (U ⊓ V : Set M)))
        ((Set.mapsTo_preimage _ _).mono_left (Set.compl_subset_compl.2 hpre.subset)) = jPair :=
    TopPair.hom_ext_of_fst _
      ((TopPair.ofSubsetMap_fst _ _).trans (TopPair.ofSubsetMap_fst _ _).symm)
  have hiso_loc : IsIso (TopPair.singularHomologyMap jPair R n) := by
    rw [← hjPair_eq]; exact hiso_loc0
  exact ((ModuleCat.mono_iff_injective _).mp inferInstance) (hH_jPair.trans hH_comap.symm)

/-- Small-chain decomposition of the fundamental class along `K ∪ B` with respect to the open cover
`{U \ B, U ∩ V, V \ K}` of `M`. -/
private lemma exists_small_chain_decomposition
    {M E : Type} [TopologicalSpace M] [T2Space M]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E M]
    {n : ℕ} (hn : Module.finrank ℝ E = n) (o : HomologicalOrientation M E n)
    (U V : Opens M) (hUV : U ⊔ V = ⊤)
    {K B : Set M} (hK : IsCompact K) (hB : IsCompact B)
    (hKU : K ⊆ U) (hBV : B ⊆ V)
    (N : Compacts ↥(U ⊓ V))
    (hN : (Subtype.val : ↥(U ⊓ V) → M) '' (N : Set _) = K ∩ B) :
    let X : TopCat.{0} := TopCat.of M
    let R : ModuleCat.{0} ℤ := ModuleCat.of ℤ (ULift.{0} ℤ)
    let j₀ : TopCat.of ↥((U : Set X) \ B) ⟶ X :=
      TopCat.ofHom (ContinuousMap.subtypeVal ((U : Set X) \ B))
    let j₁ : TopCat.of ↥(U ⊓ V) ⟶ X := TopCat.ofHom (ContinuousMap.subtypeVal _)
    let j₂ : TopCat.of ↥((V : Set X) \ K) ⟶ X :=
      TopCat.ofHom (ContinuousMap.subtypeVal ((V : Set X) \ K))
    let P : TopPair.{0} := TopPair.ofSubset (X := X) (K ∪ B)ᶜ
    let PN : TopPair.{0} := TopPair.ofSubset (X := TopCat.of ↥(U ⊓ V)) (N : Set ↥(U ⊓ V))ᶜ
    ∃ (z₀ : ((TopCat.toSSet.obj (TopCat.of ↥((U : Set X) \ B))).chainComplex R).X n)
      (z₁ : ((TopCat.toSSet.obj (TopCat.of ↥(U ⊓ V))).chainComplex R).X n)
      (z₂ : ((TopCat.toSSet.obj (TopCat.of ↥((V : Set X) \ K))).chainComplex R).X n),
      let z : ((TopCat.toSSet.obj X).chainComplex R).X n :=
        (SSet.chainComplexMap (TopCat.toSSet.map j₀) R).f n z₀ +
        (SSet.chainComplexMap (TopCat.toSSet.map j₁) R).f n z₁ +
        (SSet.chainComplexMap (TopCat.toSSet.map j₂) R).f n z₂
      (∃ zRel : (P.singularChainComplex R).cycles n,
        (P.singularChainComplex R).iCycles n zRel = (P.singularChainComplexπ R).f n z ∧
        (P.singularChainComplex R).homologyπ n zRel = o.fundamentalClassOn hn (hK.union hB)) ∧
      (∃ zN : (PN.singularChainComplex R).cycles n,
        (PN.singularChainComplex R).iCycles n zN = (PN.singularChainComplexπ R).f n z₁ ∧
        (PN.singularChainComplex R).homologyπ n zN =
          (o.comap (U ⊓ V).isOpenEmbedding').fundamentalClassOn hn N.isCompact) := by
  classical
  intro X R j₀ j₁ j₂ P PN
  let W : Fin 3 → Set X := ![(U : Set X) \ B, (U : Set X) ∩ (V : Set X), (V : Set X) \ K]
  have hWopen : ∀ i, IsOpen (W i) := fun i ↦ by
    fin_cases i
    · exact U.isOpen.sdiff hB.isClosed
    · exact U.isOpen.inter V.isOpen
    · exact V.isOpen.sdiff hK.isClosed
  have hWcov : ⋃ i, W i = Set.univ := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    have hx : x ∈ (U : Set X) ∪ (V : Set X) := by
      rw [opens_sup_eq_top_union hUV]; trivial
    rcases hx with hxU | hxV
    · by_cases hxV' : x ∈ (V : Set X)
      · exact ⟨1, hxU, hxV'⟩
      · exact ⟨0, hxU, fun hxB ↦ hxV' (hBV hxB)⟩
    · by_cases hxU' : x ∈ (U : Set X)
      · exact ⟨1, hxU', hxV⟩
      · exact ⟨2, hxV, fun hxK ↦ hxU' (hKU hxK)⟩
  -- Apply the relative small-chain theorem to `P = (X, (K ∪ B)ᶜ)` with cover `W`.
  let S : (TopPair.toSSetPair.obj P).right.Subcomplex := P.smallSingularSubcomplex W
  let PSm := (TopPair.toSSetPair.obj P).restrict S
  let rι := (TopPair.toSSetPair.obj P).restrictι S
  have hIso : IsIso (SSetPair.homologyMap rι R n) :=
    TopPair.isIso_homologyMap_restrictι_smallSingularSubcomplex R P W hWopen hWcov n
  let eIso : PSm.homology R n ≅ (TopPair.toSSetPair.obj P).homology R n :=
    @asIso (ModuleCat.{0} ℤ) _ _ _ (SSetPair.homologyMap rι R n) hIso
  let μSm := eIso.inv (o.fundamentalClassOn hn (hK.union hB))
  have hμSm : (SSetPair.homologyMap rι R n) μSm = o.fundamentalClassOn hn (hK.union hB) :=
    ConcreteCategory.congr_hom eIso.inv_hom_id (o.fundamentalClassOn hn (hK.union hB))
  obtain ⟨ζSm, hζSm⟩ := HomologicalComplex.moduleCat_homologyπ_surjective (PSm.chainComplex R) n μSm
  have hπSm_surj : Function.Surjective ((PSm.chainComplexπ R).f n) :=
    (ModuleCat.epi_iff_surjective _).mp (inferInstanceAs (Epi ((PSm.chainComplexπ R).f n)))
  obtain ⟨zSm, hzSm⟩ := hπSm_surj ((PSm.chainComplex R).iCycles n ζSm)
  -- Split `C_n(S; R)` into the three pieces `U \ B`, `U ∩ V`, `V \ K`.
  let liftSimplex {A : Set X} (σ : (TopCat.toSSet.obj X) _⦋n⦌)
      (hσ : Set.range (X.toSSetObjEquiv _ σ) ⊆ A) : (TopCat.toSSet.obj (TopCat.of ↥A)) _⦋n⦌ :=
    (TopCat.toSSetObjEquiv (TopCat.of ↥A) _).symm
      ⟨fun t ↦ ⟨(X.toSSetObjEquiv _ σ) t, hσ ⟨t, rfl⟩⟩,
        (map_continuous (X.toSSetObjEquiv _ σ)).subtype_mk fun t ↦ hσ ⟨t, rfl⟩⟩
  have hlift_map {A : Set X} (σ : (TopCat.toSSet.obj X) _⦋n⦌)
      (hσ : Set.range (X.toSSetObjEquiv _ σ) ⊆ A) :
      (TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.subtypeVal A))).app _
        (liftSimplex σ hσ) = σ := by
    apply (X.toSSetObjEquiv _).injective
    ext t
    rfl
  let p₀ : ((S : SSet).chainComplex R).X n ⟶
      ((TopCat.toSSet.obj (TopCat.of ↥((U : Set X) \ B))).chainComplex R).X n :=
    Cofan.IsColimit.desc ((S : SSet).isColimitChainComplexXCofan R n) fun σ ↦
      if h0 : Set.range (X.toSSetObjEquiv _ σ.1) ⊆ (U : Set X) \ B then
        (TopCat.toSSet.obj (TopCat.of ↥((U : Set X) \ B))).ιChainComplex (liftSimplex σ.1 h0)
      else 0
  let p₁ : ((S : SSet).chainComplex R).X n ⟶
      ((TopCat.toSSet.obj (TopCat.of ↥(U ⊓ V))).chainComplex R).X n :=
    Cofan.IsColimit.desc ((S : SSet).isColimitChainComplexXCofan R n) fun σ ↦
      if ¬ Set.range (X.toSSetObjEquiv _ σ.1) ⊆ (U : Set X) \ B then
        if h1 : Set.range (X.toSSetObjEquiv _ σ.1) ⊆ ((U ⊓ V : Opens X) : Set X) then
          (TopCat.toSSet.obj (TopCat.of ↥(U ⊓ V))).ιChainComplex (liftSimplex σ.1 h1)
        else 0
      else 0
  let p₂ : ((S : SSet).chainComplex R).X n ⟶
      ((TopCat.toSSet.obj (TopCat.of ↥((V : Set X) \ K))).chainComplex R).X n :=
    Cofan.IsColimit.desc ((S : SSet).isColimitChainComplexXCofan R n) fun σ ↦
      if h0 : ¬ Set.range (X.toSSetObjEquiv _ σ.1) ⊆ (U : Set X) \ B then
        if h1 : ¬ Set.range (X.toSSetObjEquiv _ σ.1) ⊆ ((U ⊓ V : Opens X) : Set X) then
          have h2 : Set.range (X.toSSetObjEquiv _ σ.1) ⊆ (V : Set X) \ K := by
            obtain ⟨i, hi⟩ := (TopPair.mem_smallSingularSubcomplex_iff P W σ.1).mp σ.2
            fin_cases i
            · exact absurd hi h0
            · exact absurd hi h1
            · exact hi
          (TopCat.toSSet.obj (TopCat.of ↥((V : Set X) \ K))).ιChainComplex (liftSimplex σ.1 h2)
        else 0
      else 0
  have hp₀ : ∀ σ : (S : SSet) _⦋n⦌, (S : SSet).ιChainComplex σ ≫ p₀ =
      if h0 : Set.range (X.toSSetObjEquiv _ σ.1) ⊆ (U : Set X) \ B then
        (TopCat.toSSet.obj (TopCat.of ↥((U : Set X) \ B))).ιChainComplex (liftSimplex σ.1 h0)
      else 0 := fun σ ↦ Cofan.IsColimit.fac _ _ σ
  have hp₁ : ∀ σ : (S : SSet) _⦋n⦌, (S : SSet).ιChainComplex σ ≫ p₁ =
      if ¬ Set.range (X.toSSetObjEquiv _ σ.1) ⊆ (U : Set X) \ B then
        if h1 : Set.range (X.toSSetObjEquiv _ σ.1) ⊆ ((U ⊓ V : Opens X) : Set X) then
          (TopCat.toSSet.obj (TopCat.of ↥(U ⊓ V))).ιChainComplex (liftSimplex σ.1 h1)
        else 0
      else 0 := fun σ ↦ Cofan.IsColimit.fac _ _ σ
  have hp₂ : ∀ σ : (S : SSet) _⦋n⦌, (S : SSet).ιChainComplex σ ≫ p₂ =
      if h0 : ¬ Set.range (X.toSSetObjEquiv _ σ.1) ⊆ (U : Set X) \ B then
        if h1 : ¬ Set.range (X.toSSetObjEquiv _ σ.1) ⊆ ((U ⊓ V : Opens X) : Set X) then
          have h2 : Set.range (X.toSSetObjEquiv _ σ.1) ⊆ (V : Set X) \ K := by
            obtain ⟨i, hi⟩ := (TopPair.mem_smallSingularSubcomplex_iff P W σ.1).mp σ.2
            fin_cases i
            · exact absurd hi h0
            · exact absurd hi h1
            · exact hi
          (TopCat.toSSet.obj (TopCat.of ↥((V : Set X) \ K))).ιChainComplex (liftSimplex σ.1 h2)
        else 0
      else 0 := fun σ ↦ Cofan.IsColimit.fac _ _ σ
  have hsplit : p₀ ≫ (SSet.chainComplexMap (TopCat.toSSet.map j₀) R).f n +
      p₁ ≫ (SSet.chainComplexMap (TopCat.toSSet.map j₁) R).f n +
      p₂ ≫ (SSet.chainComplexMap (TopCat.toSSet.map j₂) R).f n =
      (SSet.chainComplexMap S.ι R).f n := by
    refine Cofan.IsColimit.hom_ext ((S : SSet).isColimitChainComplexXCofan R n) _ _ fun σ ↦ ?_
    change (S : SSet).ιChainComplex σ ≫
      (p₀ ≫ (SSet.chainComplexMap (TopCat.toSSet.map j₀) R).f n +
       p₁ ≫ (SSet.chainComplexMap (TopCat.toSSet.map j₁) R).f n +
       p₂ ≫ (SSet.chainComplexMap (TopCat.toSSet.map j₂) R).f n) =
      (S : SSet).ιChainComplex σ ≫ (SSet.chainComplexMap S.ι R).f n
    simp only [Preadditive.comp_add, ← Category.assoc, SSet.ι_chainComplexMap_f, hp₀, hp₁, hp₂]
    by_cases h0 : Set.range (X.toSSetObjEquiv _ σ.1) ⊆ (U : Set X) \ B
    · simp only [h0, ↓reduceDIte, not_true_eq_false, ↓reduceIte, Limits.zero_comp,
        add_zero, SSet.ι_chainComplexMap_f]
      exact congrArg (TopCat.toSSet.obj X).ιChainComplex (hlift_map σ.1 h0)
    · by_cases h1 : Set.range (X.toSSetObjEquiv _ σ.1) ⊆ ((U ⊓ V : Opens X) : Set X)
      · simp only [h0, ↓reduceDIte, not_false_eq_true, ↓reduceIte, h1, not_true_eq_false,
          Limits.zero_comp, zero_add, add_zero, SSet.ι_chainComplexMap_f]
        exact congrArg (TopCat.toSSet.obj X).ιChainComplex (hlift_map σ.1 h1)
      · simp only [h0, ↓reduceDIte, not_false_eq_true, ↓reduceIte, h1,
          Limits.zero_comp, zero_add, SSet.ι_chainComplexMap_f]
        exact congrArg (TopCat.toSSet.obj X).ιChainComplex (hlift_map σ.1 _)
  let z₀ := p₀ zSm
  let z₁ := p₁ zSm
  let z₂ := p₂ zSm
  let z : ((TopCat.toSSet.obj X).chainComplex R).X n :=
    (SSet.chainComplexMap (TopCat.toSSet.map j₀) R).f n z₀ +
    (SSet.chainComplexMap (TopCat.toSSet.map j₁) R).f n z₁ +
    (SSet.chainComplexMap (TopCat.toSSet.map j₂) R).f n z₂
  have hz : z = (SSet.chainComplexMap S.ι R).f n zSm := by
    have hcongr := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom hsplit) zSm
    simp only [ModuleCat.hom_add, ModuleCat.hom_comp] at hcongr
    exact hcongr
  let zRel : (P.singularChainComplex R).cycles n :=
    HomologicalComplex.cyclesMap (SSetPair.chainComplexMap rι R) n ζSm
  have hzRel_i : (P.singularChainComplex R).iCycles n zRel = (P.singularChainComplexπ R).f n z := by
    have hi := ConcreteCategory.congr_hom
      (HomologicalComplex.cyclesMap_i (SSetPair.chainComplexMap rι R) n) ζSm
    have hnat := ConcreteCategory.congr_hom
      (congrArg (fun m ↦ m.f n) (SSetPair.chainComplexπ_naturality R rι)) zSm
    rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply] at hi
    rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f, ConcreteCategory.comp_apply,
      ConcreteCategory.comp_apply, SSetPair.restrictι_right] at hnat
    exact hi.trans (by rw [← hzSm, ← hnat, hz]; rfl)
  have hzRel_π : (P.singularChainComplex R).homologyπ n zRel =
      o.fundamentalClassOn hn (hK.union hB) := by
    have hnat := ConcreteCategory.congr_hom
      (HomologicalComplex.homologyπ_naturality (SSetPair.chainComplexMap rι R) n) ζSm
    simp only [ConcreteCategory.comp_apply] at hnat
    exact hnat.symm.trans (by rw [hζSm]; exact hμSm)
  refine ⟨z₀, z₁, z₂, ⟨zRel, hzRel_i, hzRel_π⟩, ?_⟩
  exact exists_small_chain_inter_cycle hn o U V hK hB N hN z₀ z₁ z₂ zRel hzRel_i hzRel_π

/-- Naturality of the Alexander–Whitney cap chain along a morphism `f : Y ⟶ X` in `TopCat`. -/
private lemma capChain_nat_top {X Y : TopCat.{0}} (R L : ModuleCat.{0} ℤ) (f : Y ⟶ X)
    (p' q' n : ℕ) (h' : p' + q' = n)
    (η : ((TopCat.toSSet.obj X).chainComplex R).X p' ⟶ L) :
    TauCeti.ChainComplex.capChain ℤ (Y.alexanderWhitneyDiagonal (ρ_ R).inv)
      ((TopCat.toSSet.obj Y).chainComplexPairing (ρ_ L).hom) p' q' n h'
      ((SSet.chainComplexMap (TopCat.toSSet.map f) R).f p' ≫ η) ≫
      (SSet.chainComplexMap (TopCat.toSSet.map f) L).f q' =
    (SSet.chainComplexMap (TopCat.toSSet.map f) R).f n ≫
      TauCeti.ChainComplex.capChain ℤ (X.alexanderWhitneyDiagonal (ρ_ R).inv)
        ((TopCat.toSSet.obj X).chainComplexPairing (ρ_ L).hom) p' q' n h' η :=
  TauCeti.ChainComplex.capChain_naturality (k := ℤ)
    (X.alexanderWhitneyDiagonal (ρ_ R).inv)
    ((TopCat.toSSet.obj X).chainComplexPairing (ρ_ L).hom)
    (Y.alexanderWhitneyDiagonal (ρ_ R).inv)
    ((TopCat.toSSet.obj Y).chainComplexPairing (ρ_ L).hom)
    (SSet.chainComplexMap (TopCat.toSSet.map f) R)
    (SSet.chainComplexMap (TopCat.toSSet.map f) R)
    (SSet.chainComplexMap (TopCat.toSSet.map f) (𝟙_ (ModuleCat.{0} ℤ)))
    (SSet.chainComplexMap (TopCat.toSSet.map f) L)
    (TopCat.alexanderWhitneyDiagonal_naturality f (ρ_ R).inv)
    (SSet.chainComplexPairing_naturality (TopCat.toSSet.map f) (ρ_ L).hom).symm p' q' n h' η

/-- Unified boundary computation for the `U`- and `V`-side cap chains in the Mayer–Vietoris
sign theorem. -/
private lemma d_capChain_side {X XUV : TopCat.{0}} (L : ModuleCat.{0} ℤ)
    (j₁ : XUV ⟶ X) {W_s : Set X} (iW : TopCat.of ↥W_s ⟶ X) (tW : XUV ⟶ TopCat.of ↥W_s)
    (htW : tW ≫ iW = j₁) {K B : Set X} {p q n : ℕ} (h : p + (q + 1) = n)
    (hiW_mono : Mono ((SSet.chainComplexMap (TopCat.toSSet.map iW) L).f q))
    {A_rem A_other : Set X} (hOther_A : A_other ⊆ A_rem)
    {A_in : Set X}
    (z : ((TopCat.toSSet.obj X).chainComplex (ModuleCat.of ℤ (ULift.{0} ℤ))).X n)
    (z₁ : ((TopCat.toSSet.obj XUV).chainComplex (ModuleCat.of ℤ (ULift.{0} ℤ))).X n)
    (yW : ((TopCat.toSSet.obj (TopCat.of ↥W_s)).chainComplex (ModuleCat.of ℤ (ULift.{0} ℤ))).X n)
    (z_in : ((TopCat.toSSet.obj (TopCat.of ↥A_in)).chainComplex (ModuleCat.of ℤ (ULift.{0} ℤ))).X n)
    (z_other : ((TopCat.toSSet.obj (TopCat.of ↥A_other)).chainComplex
      (ModuleCat.of ℤ (ULift.{0} ℤ))).X n)
    (hyW_eq : (SSet.chainComplexMap (TopCat.toSSet.map iW) (ModuleCat.of ℤ (ULift.{0} ℤ))).f n yW =
      (SSet.chainComplexMap (TopCat.toSSet.map
        (TopCat.ofHom (ContinuousMap.subtypeVal A_in))) (ModuleCat.of ℤ (ULift.{0} ℤ))).f n z_in +
      (SSet.chainComplexMap (TopCat.toSSet.map j₁) (ModuleCat.of ℤ (ULift.{0} ℤ))).f n z₁)
    (hyW_sub : (SSet.chainComplexMap (TopCat.toSSet.map iW) (ModuleCat.of ℤ (ULift.{0} ℤ))).f n yW =
      z - (SSet.chainComplexMap (TopCat.toSSet.map
        (TopCat.ofHom (ContinuousMap.subtypeVal A_other)))
        (ModuleCat.of ℤ (ULift.{0} ℤ))).f n z_other)
    (ζ' : ((TopPair.ofSubset (K ∩ B)ᶜ).singularChainComplex
      (ModuleCat.of ℤ (ULift.{0} ℤ))).X (p + 1) ⟶ L)
    (hζ_vanish : (SSet.chainComplexMap (TopCat.toSSet.map
      (TopCat.ofHom (ContinuousMap.subtypeVal A_in))) (ModuleCat.of ℤ (ULift.{0} ℤ))).f (p + 1) ≫
      ((TopPair.ofSubset (K ∩ B)ᶜ).singularChainComplexπ
        (ModuleCat.of ℤ (ULift.{0} ℤ))).f (p + 1) ≫ ζ' = 0)
    (η : ((TopCat.toSSet.obj X).chainComplex (ModuleCat.of ℤ (ULift.{0} ℤ))).X p ⟶ L)
    (hηA : (SSet.chainComplexMap (TopCat.toSSet.map
      (TopCat.ofHom (ContinuousMap.subtypeVal A_rem))) (ModuleCat.of ℤ (ULift.{0} ℤ))).f p ≫ η = 0)
    (hdz_zero : (TauCeti.ChainComplex.capChain ℤ
      (X.alexanderWhitneyDiagonal (ρ_ (ModuleCat.of ℤ (ULift.{0} ℤ))).inv)
      ((TopCat.toSSet.obj X).chainComplexPairing (ρ_ L).hom) p q (p + q) rfl η)
      (((TopCat.toSSet.obj X).chainComplex (ModuleCat.of ℤ (ULift.{0} ℤ))).d n (p + q) z) = 0)
    (hdη : ((TopCat.toSSet.obj X).chainComplex (ModuleCat.of ℤ (ULift.{0} ℤ))).d (p + 1) p ≫ η =
      ((TopPair.ofSubset (K ∩ B)ᶜ).singularChainComplexπ
        (ModuleCat.of ℤ (ULift.{0} ℤ))).f (p + 1) ≫ ζ') :
    let u := (ρ_ (ModuleCat.of ℤ (ULift.{0} ℤ))).inv
    let μ := (ρ_ L).hom
    let ζUV : ((TopCat.toSSet.obj XUV).chainComplex (ModuleCat.of ℤ (ULift.{0} ℤ))).X (p + 1) ⟶ L :=
      (SSet.chainComplexMap (TopCat.toSSet.map j₁) (ModuleCat.of ℤ (ULift.{0} ℤ))).f (p + 1) ≫
        ((TopPair.ofSubset (K ∩ B)ᶜ).singularChainComplexπ
          (ModuleCat.of ℤ (ULift.{0} ℤ))).f (p + 1) ≫ ζ'
    let w₀ : ((TopCat.toSSet.obj XUV).chainComplex L).X q :=
      (TauCeti.ChainComplex.capChain ℤ (XUV.alexanderWhitneyDiagonal u)
        ((TopCat.toSSet.obj XUV).chainComplexPairing μ) (p + 1) q n (by omega) ζUV) z₁
    ((TopCat.toSSet.obj (TopCat.of ↥W_s)).chainComplex L).d (q + 1) q
      ((TauCeti.ChainComplex.capChain ℤ ((TopCat.of ↥W_s).alexanderWhitneyDiagonal u)
        ((TopCat.toSSet.obj (TopCat.of ↥W_s)).chainComplexPairing μ) p (q + 1) n h
        ((SSet.chainComplexMap (TopCat.toSSet.map iW)
          (ModuleCat.of ℤ (ULift.{0} ℤ))).f p ≫ η)) yW) =
      (SSet.chainComplexMap (TopCat.toSSet.map tW) L).f q (((-1 : ℤ) ^ (p + 1)) • w₀) := by
  let u := (ρ_ (ModuleCat.of ℤ (ULift.{0} ℤ))).inv
  let μ := (ρ_ L).hom
  let ζUV : ((TopCat.toSSet.obj XUV).chainComplex (ModuleCat.of ℤ (ULift.{0} ℤ))).X (p + 1) ⟶ L :=
    (SSet.chainComplexMap (TopCat.toSSet.map j₁) (ModuleCat.of ℤ (ULift.{0} ℤ))).f (p + 1) ≫
      ((TopPair.ofSubset (K ∩ B)ᶜ).singularChainComplexπ
        (ModuleCat.of ℤ (ULift.{0} ℤ))).f (p + 1) ≫ ζ'
  let w₀ : ((TopCat.toSSet.obj XUV).chainComplex L).X q :=
    (TauCeti.ChainComplex.capChain ℤ (XUV.alexanderWhitneyDiagonal u)
      ((TopCat.toSSet.obj XUV).chainComplexPairing μ) (p + 1) q n (by omega) ζUV) z₁
  let cW : ((TopCat.toSSet.obj (TopCat.of ↥W_s)).chainComplex L).X (q + 1) :=
    (TauCeti.ChainComplex.capChain ℤ ((TopCat.of ↥W_s).alexanderWhitneyDiagonal u)
      ((TopCat.toSSet.obj (TopCat.of ↥W_s)).chainComplexPairing μ) p (q + 1) n h
      ((SSet.chainComplexMap (TopCat.toSSet.map iW)
        (ModuleCat.of ℤ (ULift.{0} ℤ))).f p ≫ η)) yW
  apply (ModuleCat.mono_iff_injective _).mp hiW_mono
  have hcomm := ConcreteCategory.congr_hom
    ((SSet.chainComplexMap (TopCat.toSSet.map iW) L).comm (q + 1) q) cW
  have hnat := ConcreteCategory.congr_hom
    (capChain_nat_top (ModuleCat.of ℤ (ULift.{0} ℤ)) L iW p (q + 1) n h η) yW
  simp only [ConcreteCategory.comp_apply] at hcomm hnat
  change (SSet.chainComplexMap (TopCat.toSSet.map iW) L).f q
    (((TopCat.toSSet.obj (TopCat.of ↥W_s)).chainComplex L).d (q + 1) q cW) = _
  rw [← hcomm, hnat]
  have hbd' : ((TopCat.toSSet.obj X).chainComplex L).d (q + 1) q
      ((TauCeti.ChainComplex.capChain ℤ (X.alexanderWhitneyDiagonal u)
        ((TopCat.toSSet.obj X).chainComplexPairing μ) p (q + 1) n h η)
        ((SSet.chainComplexMap (TopCat.toSSet.map iW)
          (ModuleCat.of ℤ (ULift.{0} ℤ))).f n yW)) =
      ((-1 : ℤ) ^ p) • (
        (TauCeti.ChainComplex.capChain ℤ (X.alexanderWhitneyDiagonal u)
          ((TopCat.toSSet.obj X).chainComplexPairing μ) p q (p + q) rfl η)
          (((TopCat.toSSet.obj X).chainComplex (ModuleCat.of ℤ (ULift.{0} ℤ))).d n (p + q)
            ((SSet.chainComplexMap (TopCat.toSSet.map iW)
              (ModuleCat.of ℤ (ULift.{0} ℤ))).f n yW)) -
        (TauCeti.ChainComplex.capChain ℤ (X.alexanderWhitneyDiagonal u)
          ((TopCat.toSSet.obj X).chainComplexPairing μ) (p + 1) q n (by omega)
          (((TopCat.toSSet.obj X).chainComplex (ModuleCat.of ℤ (ULift.{0} ℤ))).d (p + 1) p ≫ η))
          ((SSet.chainComplexMap (TopCat.toSSet.map iW)
            (ModuleCat.of ℤ (ULift.{0} ℤ))).f n yW)) := by
    have hn' : p + q + 1 = n := by omega
    subst hn'
    have hbd := ConcreteCategory.congr_hom
      (TauCeti.ChainComplex.capChain_comp_d (k := ℤ) (X.alexanderWhitneyDiagonal u)
        ((TopCat.toSSet.obj X).chainComplexPairing μ) p q (p + q) rfl η)
      ((SSet.chainComplexMap (TopCat.toSSet.map iW)
        (ModuleCat.of ℤ (ULift.{0} ℤ))).f (p + q + 1) yW)
    exact hbd
  rw [hbd']
  have hterm1 : (TauCeti.ChainComplex.capChain ℤ (X.alexanderWhitneyDiagonal u)
      ((TopCat.toSSet.obj X).chainComplexPairing μ) p q (p + q) rfl η)
      (((TopCat.toSSet.obj X).chainComplex (ModuleCat.of ℤ (ULift.{0} ℤ))).d n (p + q)
        ((SSet.chainComplexMap (TopCat.toSSet.map iW)
          (ModuleCat.of ℤ (ULift.{0} ℤ))).f n yW)) = 0 := by
    rw [hyW_sub, map_sub, map_sub, hdz_zero, zero_sub, neg_eq_zero]
    have hcomm2 := ConcreteCategory.congr_hom
      ((SSet.chainComplexMap (TopCat.toSSet.map
        (TopCat.ofHom (ContinuousMap.subtypeVal A_other)))
        (ModuleCat.of ℤ (ULift.{0} ℤ))).comm n (p + q)) z_other
    simp only [ConcreteCategory.comp_apply] at hcomm2
    rw [hcomm2]
    exact capChain_comp_eq_zero_of_subset hOther_A L p q (p + q) rfl η hηA _
  have hterm2 : (TauCeti.ChainComplex.capChain ℤ (X.alexanderWhitneyDiagonal u)
      ((TopCat.toSSet.obj X).chainComplexPairing μ) (p + 1) q n (by omega)
      (((TopCat.toSSet.obj X).chainComplex (ModuleCat.of ℤ (ULift.{0} ℤ))).d (p + 1) p ≫ η))
      ((SSet.chainComplexMap (TopCat.toSSet.map iW)
        (ModuleCat.of ℤ (ULift.{0} ℤ))).f n yW) =
      (SSet.chainComplexMap (TopCat.toSSet.map iW) L).f q
        ((SSet.chainComplexMap (TopCat.toSSet.map tW) L).f q w₀) := by
    let ξ : ((TopCat.toSSet.obj X).chainComplex (ModuleCat.of ℤ (ULift.{0} ℤ))).X (p + 1) ⟶ L :=
      ((TopPair.ofSubset (K ∩ B)ᶜ).singularChainComplexπ
        (ModuleCat.of ℤ (ULift.{0} ℤ))).f (p + 1) ≫ ζ'
    have hstep1 : (TauCeti.ChainComplex.capChain ℤ (X.alexanderWhitneyDiagonal u)
        ((TopCat.toSSet.obj X).chainComplexPairing μ) (p + 1) q n (by omega)
        (((TopCat.toSSet.obj X).chainComplex (ModuleCat.of ℤ (ULift.{0} ℤ))).d (p + 1) p ≫ η))
        ((SSet.chainComplexMap (TopCat.toSSet.map iW)
          (ModuleCat.of ℤ (ULift.{0} ℤ))).f n yW) =
      (TauCeti.ChainComplex.capChain ℤ (X.alexanderWhitneyDiagonal u)
        ((TopCat.toSSet.obj X).chainComplexPairing μ) (p + 1) q n (by omega) ξ)
        ((SSet.chainComplexMap (TopCat.toSSet.map iW)
          (ModuleCat.of ℤ (ULift.{0} ℤ))).f n yW) :=
      congrArg (fun f ↦ (TauCeti.ChainComplex.capChain ℤ (X.alexanderWhitneyDiagonal u)
        ((TopCat.toSSet.obj X).chainComplexPairing μ) (p + 1) q n (by omega) f) _) hdη
    refine hstep1.trans ?_
    rw [hyW_eq, map_add]
    have hzero : (TauCeti.ChainComplex.capChain ℤ (X.alexanderWhitneyDiagonal u)
        ((TopCat.toSSet.obj X).chainComplexPairing μ) (p + 1) q n (by omega) ξ)
        ((SSet.chainComplexMap (TopCat.toSSet.map
          (TopCat.ofHom (ContinuousMap.subtypeVal A_in)))
          (ModuleCat.of ℤ (ULift.{0} ℤ))).f n z_in) = 0 :=
      capChain_comp_eq_zero_of_subset subset_rfl L (p + 1) q n (by omega) ξ hζ_vanish z_in
    rw [hzero, zero_add]
    have hnat1 := ConcreteCategory.congr_hom
      (capChain_nat_top (ModuleCat.of ℤ (ULift.{0} ℤ)) L j₁ (p + 1) q n (by omega) ξ) z₁
    simp only [ConcreteCategory.comp_apply] at hnat1
    refine hnat1.symm.trans ?_
    change (SSet.chainComplexMap (TopCat.toSSet.map j₁) L).f q w₀ = _
    rw [← htW, TopCat.toSSet.map_comp, ← SSet.chainComplexMap_f_comp, ConcreteCategory.comp_apply]
  change ((-1 : ℤ) ^ p) • _ =
    (SSet.chainComplexMap (TopCat.toSSet.map iW) L).f q
      ((SSet.chainComplexMap (TopCat.toSSet.map tW) L).f q (((-1 : ℤ) ^ (p + 1)) • w₀))
  rw [hterm1, zero_sub]
  refine (congrArg (fun v ↦ ((-1 : ℤ) ^ p) • (-v)) hterm2).trans ?_
  rw [map_zsmul, map_zsmul, pow_succ, mul_neg_one, neg_zsmul, zsmul_neg]

/-- Identifies the homology class of `w₁Cyc` in `H_q(U ∩ V; L)` with the signed right-hand side
`(-1)^{p+1} • D_{U ∩ V}(δ_c(ι_C α))`. -/
private lemma rhs_duality_eq_w1
    {M E : Type} [TopologicalSpace M] [T2Space M]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E M]
    {n : ℕ} (hn : Module.finrank ℝ E = n) (o : HomologicalOrientation M E n)
    (L : ModuleCat.{0} ℤ) (U V : Opens M) (hUV : U ⊔ V = ⊤)
    (p q : ℕ) (h : p + (q + 1) = n)
    (C : Compacts (TopCat.of M)) {K B : Set M} (hK : IsCompact K) (hB : IsCompact B)
    (hKU : K ⊆ U) (hBV : B ⊆ V) (hC : (C : Set M) ⊆ K ∪ B)
    (N : Compacts ↥(U ⊓ V))
    (hN_sub : K ∩ B ⊆ (N.map (Opens.inclusion' (X := TopCat.of M) (U ⊓ V))
      (Opens.inclusion' (X := TopCat.of M) (U ⊓ V)).hom.continuous : Set M))
    (α : (TopPair.ofSubset (X := TopCat.of M) (C : Set M)ᶜ).singularCohomology
      (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ L p)
    (ζ : ((TopPair.ofSubset (X := TopCat.of M) (K ∩ B)ᶜ).singularCochainComplex
      (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ L).cycles (p + 1))
    (ζ' : ((TopPair.ofSubset (X := TopCat.of M) (K ∩ B)ᶜ).singularChainComplex
      (ModuleCat.of ℤ (ULift.{0} ℤ))).X (p + 1) ⟶ L)
    (hζ' : ζ' = ((TopPair.ofSubset (X := TopCat.of M) (K ∩ B)ᶜ).singularCochainComplex
      (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ L).iCycles (p + 1) ζ)
    (hζ : ((TopPair.ofSubset (X := TopCat.of M) (K ∩ B)ᶜ).singularCochainComplex
      (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ L).homologyπ (p + 1) ζ =
      (TopCat.singularCohomologyComplMayerVietorisδ (X := TopCat.of M)
        (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ L hK.isClosed hB.isClosed p (p + 1) rfl)
        ((TopCat.singularCohomologyComplRestrict (X := TopCat.of M)
          (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ L hC p) α))
    (z₁ : ((TopCat.toSSet.obj (TopCat.of ↥(U ⊓ V))).chainComplex
      (ModuleCat.of ℤ (ULift.{0} ℤ))).X n)
    (zN : ((TopPair.ofSubset (X := TopCat.of ↥(U ⊓ V))
      (N : Set ↥(U ⊓ V))ᶜ).singularChainComplex (ModuleCat.of ℤ (ULift.{0} ℤ))).cycles n)
    (hzN_i : ((TopPair.ofSubset (X := TopCat.of ↥(U ⊓ V))
      (N : Set ↥(U ⊓ V))ᶜ).singularChainComplex (ModuleCat.of ℤ (ULift.{0} ℤ))).iCycles n zN =
      ((TopPair.ofSubset (X := TopCat.of ↥(U ⊓ V))
        (N : Set ↥(U ⊓ V))ᶜ).singularChainComplexπ (ModuleCat.of ℤ (ULift.{0} ℤ))).f n z₁)
    (hzN_π : ((TopPair.ofSubset (X := TopCat.of ↥(U ⊓ V))
      (N : Set ↥(U ⊓ V))ᶜ).singularChainComplex (ModuleCat.of ℤ (ULift.{0} ℤ))).homologyπ n zN =
      (o.comap (U ⊓ V).isOpenEmbedding').fundamentalClassOn hn N.isCompact)
    (w₁Cyc : ((TopCat.toSSet.obj (TopCat.of ↥(U ⊓ V))).chainComplex L).cycles q)
    (hw₁Cyc_i : ((TopCat.toSSet.obj (TopCat.of ↥(U ⊓ V))).chainComplex L).iCycles q w₁Cyc =
      ((-1 : ℤ) ^ (p + 1)) •
        (TauCeti.ChainComplex.capChain ℤ
          ((TopCat.of ↥(U ⊓ V)).alexanderWhitneyDiagonal (ρ_ (ModuleCat.of ℤ (ULift.{0} ℤ))).inv)
          ((TopCat.toSSet.obj (TopCat.of ↥(U ⊓ V))).chainComplexPairing (ρ_ L).hom)
          (p + 1) q n (by omega)
          ((SSet.chainComplexMap (TopCat.toSSet.map
            (TopCat.ofHom (ContinuousMap.subtypeVal (U ⊓ V : Set M))))
            (ModuleCat.of ℤ (ULift.{0} ℤ))).f (p + 1) ≫
            ((TopPair.ofSubset (X := TopCat.of M) (K ∩ B)ᶜ).singularChainComplexπ
              (ModuleCat.of ℤ (ULift.{0} ℤ))).f (p + 1) ≫ ζ')) z₁) :
    ((TopCat.toSSet.obj (TopCat.of ↥(U ⊓ V))).chainComplex L).homologyπ q w₁Cyc =
      ((-1 : ℤ) ^ (p + 1)) •
        ((o.comap (U ⊓ V).isOpenEmbedding').dualityMap hn L (p + 1) q (by omega)
          ((TopCat.compactSupportCohomologyMayerVietorisδ (X := TopCat.of M)
            (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ L U V hUV p (p + 1) rfl)
            ((TopCat.compactSupportCohomologyι p C) α))) := by
  let X : TopCat.{0} := TopCat.of M
  let XUV : TopCat.{0} := TopCat.of ↥(U ⊓ V)
  let R : ModuleCat.{0} ℤ := ModuleCat.of ℤ (ULift.{0} ℤ)
  let u := (ρ_ R).inv
  let μ := (ρ_ L).hom
  let j₁ : XUV ⟶ X := TopCat.ofHom (ContinuousMap.subtypeVal (U ⊓ V : Set M))
  let N' : Compacts ((Opens.toTopCat X).obj (U ⊓ V)) := ⟨N.1, N.2⟩
  have hδc := ConcreteCategory.congr_hom
    (TopCat.compactSupportCohomologyι_compactSupportCohomologyMayerVietorisδ R ℤ L U V hUV C
      hK hB hKU hBV hC N' hN_sub p (p + 1) rfl) α
  have hDUV := fun β ↦ ConcreteCategory.congr_hom
    ((o.comap (U ⊓ V).isOpenEmbedding').compactSupportCohomologyι_dualityMap
      hn L (p + 1) q (by omega) N) β
  simp only [ConcreteCategory.comp_apply] at hδc hDUV
  let PN : TopPair.{0} := TopPair.ofSubset (X := XUV) (N : Set _)ᶜ
  let PKB : TopPair.{0} := TopPair.ofSubset (X := X) (K ∩ B)ᶜ
  let β : (TopPair.ofSubset (X := (Opens.toTopCat X).obj (U ⊓ V)) (N' : Set _)ᶜ).singularCohomology
      R ℤ L (p + 1) :=
    (TopCat.singularCohomologyComplCompactsMap
      (f := Opens.inclusion' (X := X) (U ⊓ V))
      (Opens.isOpenEmbedding (X := X) (U ⊓ V)).injective N' (p + 1))
      ((TopCat.singularCohomologyComplRestrict R ℤ L hN_sub (p + 1))
        ((TopCat.singularCohomologyComplMayerVietorisδ R ℤ L hK.isClosed hB.isClosed p (p + 1) rfl)
          ((TopCat.singularCohomologyComplRestrict R ℤ L hC p) α)))
  let β' : PN.singularCohomology R ℤ L (p + 1) := β
  have hβ_ι : (TopCat.compactSupportCohomologyι (X := (Opens.toTopCat X).obj (U ⊓ V))
        (R := R) (k := ℤ) (M := L) (p + 1) N') β =
      (TopCat.compactSupportCohomologyι (X := XUV) (R := R) (k := ℤ) (M := L) (p + 1) N) β' := rfl
  have hRHS_eq : ((o.comap (U ⊓ V).isOpenEmbedding').dualityMap hn L (p + 1) q (by omega)
        ((TopCat.compactSupportCohomologyMayerVietorisδ (X := X) R ℤ L U V hUV p (p + 1) rfl)
          ((TopCat.compactSupportCohomologyι p C) α))) =
      (o.comap (U ⊓ V).isOpenEmbedding').capFundamentalClassOn hn L N.isCompact (p + 1) q
        (by omega) β' :=
    (congrArg ((o.comap (U ⊓ V).isOpenEmbedding').dualityMap hn L (p + 1) q (by omega))
      (hδc.trans hβ_ι)).trans (hDUV β')
  rw [hRHS_eq, HomologicalOrientation.capFundamentalClassOn_apply, ← hzN_π]
  let jPair : PN ⟶ PKB := TopPair.ofSubsetMap j₁ (fun x hx hKB ↦ hx (by
    have hmem : (x : M) ∈
        (N'.map (Opens.inclusion' (X := X) (U ⊓ V))
          (Opens.inclusion' (X := X) (U ⊓ V)).hom.continuous : Set M) := hN_sub hKB
    rcases hmem with ⟨y, hy, hyx⟩
    exact Subtype.ext hyx ▸ hy))
  have hclass_eq : β' =
      (PN.singularCochainComplex R ℤ L).homologyπ (p + 1)
        (HomologicalComplex.cyclesMap
          (TopPair.singularCochainComplexMap (R := R) (k := ℤ) (M := L) jPair) (p + 1) ζ) := by
    dsimp only [β', β]
    rw [← hζ]
    change TopPair.singularCohomologyMap _ (p + 1) (TopPair.singularCohomologyMap _ (p + 1) _) = _
    rw [← ConcreteCategory.comp_apply, ← TopPair.singularCohomologyMap_comp]
    have hpair_eq : TopPair.ofSubsetMap (Opens.inclusion' (X := X) (U ⊓ V))
          (TopCat.mapsTo_compl_compacts_map
            (Opens.isOpenEmbedding (X := X) (U ⊓ V)).injective N') ≫
        TopPair.ofSubsetMap (𝟙 X) (TopCat.mapsTo_id_compl hN_sub) = jPair := by
      refine TopPair.hom_ext_of_fst _ ?_
      have h1 := TopPair.ofSubsetMap_fst (Opens.inclusion' (X := X) (U ⊓ V))
        (TopCat.mapsTo_compl_compacts_map
          (Opens.isOpenEmbedding (X := X) (U ⊓ V)).injective N')
      have h2' := TopPair.ofSubsetMap_fst (𝟙 X) (TopCat.mapsTo_id_compl hN_sub)
      have h3 : TopPair.Hom.fst jPair = j₁ := TopPair.ofSubsetMap_fst j₁ _
      exact (TopPair.Hom.fst_comp _ _).trans
        ((congrArg₂ (· ≫ ·) h1 h2').trans ((Category.comp_id _).trans h3.symm))
    rw [hpair_eq]
    have hnat := ConcreteCategory.congr_hom
      (HomologicalComplex.homologyπ_naturality
        (TopPair.singularCochainComplexMap (R := R) (k := ℤ) (M := L) jPair) (p + 1)) ζ
    simp only [ConcreteCategory.comp_apply] at hnat
    exact hnat
  rw [hclass_eq]
  have hcapUV := ConcreteCategory.congr_hom (TopPair.singularCap_homologyπ PN ℤ u μ (p + 1) q n
    (by omega) (HomologicalComplex.cyclesMap
      (TopPair.singularCochainComplexMap (R := R) (k := ℤ) (M := L) jPair) (p + 1) ζ)) zN
  have hcapUV' : (PN.singularCap ℤ u μ (p + 1) q n (by omega)
        ((PN.singularCochainComplex R ℤ L).homologyπ (p + 1)
          (HomologicalComplex.cyclesMap
            (TopPair.singularCochainComplexMap (R := R) (k := ℤ) (M := L) jPair) (p + 1) ζ)))
        ((PN.singularChainComplex R).homologyπ n zN) =
      ((TopCat.toSSet.obj PN.fst).chainComplex L).homologyπ q
        ((TauCeti.ChainComplex.capCycles ℤ (PN.alexanderWhitneyDiagonal u)
          ((TopCat.toSSet.obj PN.fst).chainComplexPairing μ) (p + 1) q n (by omega)
          (HomologicalComplex.cyclesMap
            (TopPair.singularCochainComplexMap (R := R) (k := ℤ) (M := L) jPair)
            (p + 1) ζ)) zN) :=
    hcapUV
  refine (Eq.symm ?_).trans (congrArg (((-1 : ℤ) ^ (p + 1)) • ·) hcapUV').symm
  refine ((map_zsmul (((TopCat.toSSet.obj PN.fst).chainComplex L).homologyπ q).hom _ _).symm.trans
    ?_)
  refine congrArg (((TopCat.toSSet.obj PN.fst).chainComplex L).homologyπ q) ?_
  apply ((TopCat.toSSet.obj PN.fst).chainComplex L).moduleCat_iCycles_injective q
  rw [map_zsmul]
  refine (congrArg (((-1 : ℤ) ^ (p + 1)) • ·) ?_).trans hw₁Cyc_i.symm
  have hi := ConcreteCategory.congr_hom
    (TauCeti.ChainComplex.capCycles_i (PN.alexanderWhitneyDiagonal u)
      ((TopCat.toSSet.obj PN.fst).chainComplexPairing μ) (p + 1) q n (by omega)
      (HomologicalComplex.cyclesMap
        (TopPair.singularCochainComplexMap (R := R) (k := ℤ) (M := L) jPair) (p + 1) ζ)) zN
  have hrel := ConcreteCategory.congr_hom
    (TopPair.singularChainComplexπ_capChain_alexanderWhitneyDiagonal PN ℤ u μ (p + 1) q n
      (by omega) ((PN.singularCochainComplex R ℤ L).iCycles (p + 1)
        (HomologicalComplex.cyclesMap
          (TopPair.singularCochainComplexMap (R := R) (k := ℤ) (M := L) jPair) (p + 1) ζ))) z₁
  have hζ_pull : (PN.singularCochainComplex R ℤ L).iCycles (p + 1)
        (HomologicalComplex.cyclesMap
          (TopPair.singularCochainComplexMap (R := R) (k := ℤ) (M := L) jPair) (p + 1) ζ) =
      (TopPair.singularChainComplexMap jPair R).f (p + 1) ≫ ζ' := by
    have h := ConcreteCategory.congr_hom
      (HomologicalComplex.cyclesMap_i
        (TopPair.singularCochainComplexMap (R := R) (k := ℤ) (M := L) jPair) (p + 1)) ζ
    simp only [ConcreteCategory.comp_apply] at h
    exact h.trans (congrArg ((TopPair.singularCochainComplexMap
      (R := R) (k := ℤ) (M := L) jPair).f (p + 1)) hζ'.symm)
  have hπ_nat : (PN.singularChainComplexπ R).f (p + 1) ≫
        (TopPair.singularChainComplexMap jPair R).f (p + 1) =
      (SSet.chainComplexMap (TopCat.toSSet.map j₁) R).f (p + 1) ≫
        (PKB.singularChainComplexπ R).f (p + 1) := by
    have hnat0 := TopPair.singularChainComplexπ_pair_naturality jPair R
    have hfst : TopPair.Hom.fst jPair = j₁ := TopPair.ofSubsetMap_fst _ _
    rw [hfst] at hnat0
    exact (congrArg (fun m ↦ m.f (p + 1)) hnat0).symm
  simp only [ConcreteCategory.comp_apply] at hi hrel
  refine hi.trans ((congrArg _ hzN_i).trans (hrel.trans ?_))
  refine congrArg (fun η ↦ (TauCeti.ChainComplex.capChain ℤ (XUV.alexanderWhitneyDiagonal u)
    ((TopCat.toSSet.obj XUV).chainComplexPairing μ) (p + 1) q n (by omega) η) z₁) ?_
  exact (congrArg ((PN.singularChainComplexπ R).f (p + 1) ≫ ·) hζ_pull).trans
    ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ ζ') hπ_nat).trans (Category.assoc _ _ _)))

/-- **Compatibility of the Poincaré duality map with the Mayer–Vietoris connecting morphisms
(Square 3).** For an oriented $n$-manifold $M$ covered by open subsets $U, V$ with $U \cup V = M$,
and $p + (q + 1) = n$, the diagram formed by the compactly supported Mayer–Vietoris connecting map
$\delta_c \colon H^p_c(M; L) \to H^{p+1}_c(U \cap V; L)$, the homology Mayer–Vietoris connecting
map $\delta_H \colon H_{q+1}(M; L) \to H_q(U \cap V; L)$, and the duality maps $D_M$, $D_{U \cap V}$
commutes up to the sign $(-1)^{p+1}$. -/
theorem dualityMap_comp_mayerVietorisδ
    {M E : Type} [TopologicalSpace M] [T2Space M]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E M]
    {n : ℕ} (hn : Module.finrank ℝ E = n) (o : HomologicalOrientation M E n)
    (L : ModuleCat.{0} ℤ) (U V : Opens M) (hUV : U ⊔ V = ⊤)
    (p q : ℕ) (h : p + (q + 1) = n) :
    o.dualityMap hn L p (q + 1) h ≫
        TopCat.mayerVietorisδ L U.isOpen V.isOpen
          (show (U : Set M) ∪ (V : Set M) = Set.univ by rw [← Opens.coe_sup, hUV]; rfl)
          (q + 1) q rfl =
      ((-1 : ℤ) ^ (p + 1)) •
        (TopCat.compactSupportCohomologyMayerVietorisδ (X := TopCat.of M)
          (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ L U V hUV p (p + 1) rfl ≫
          (o.comap (U ⊓ V).isOpenEmbedding').dualityMap hn L (p + 1) q (by omega)) := by
  let X : TopCat.{0} := TopCat.of M
  let R : ModuleCat.{0} ℤ := ModuleCat.of ℤ (ULift.{0} ℤ)
  let u := (ρ_ R).inv
  let μ := (ρ_ L).hom
  refine TopCat.compactSupportCohomology_hom_ext fun C ↦ ?_
  obtain ⟨K, B, hK, hB, hKU, hBV, hCeq⟩ := C.isCompact.binary_compact_cover U.isOpen V.isOpen
    (fun x _ ↦ by
      have : x ∈ (U : Set X) ∪ (V : Set X) := by rw [opens_sup_eq_top_union hUV]; trivial
      exact this)
  have hC : (C : Set X) ⊆ K ∪ B := hCeq.subset
  let j₁ : TopCat.of ↥(U ⊓ V) ⟶ X := TopCat.ofHom (ContinuousMap.subtypeVal _)
  have hKB_sub : K ∩ B ⊆ Set.range (Subtype.val : ↥(U ⊓ V) → M) := by
    rintro x ⟨hxK, hxB⟩
    exact ⟨⟨x, hKU hxK, hBV hxB⟩, rfl⟩
  let N : Compacts ↥(U ⊓ V) :=
    ⟨(Subtype.val : ↥(U ⊓ V) → M) ⁻¹' (K ∩ B),
      ((U ⊓ V).isOpenEmbedding'.isCompact_preimage_iff hKB_sub).mpr
        (hK.inter_right hB.isClosed)⟩
  have hN_img : (Subtype.val : ↥(U ⊓ V) → M) '' (N : Set _) = K ∩ B :=
    Set.image_preimage_eq_iff.mpr hKB_sub
  have hN_sub : K ∩ B ⊆ (N.map (Opens.inclusion' (X := X) (U ⊓ V))
      (Opens.inclusion' (X := X) (U ⊓ V)).hom.continuous : Set X) := by
    rintro x hx
    exact ⟨⟨x, hKU hx.1, hBV hx.2⟩, hx, rfl⟩
  let j₀ : TopCat.of ↥((U : Set X) \ B) ⟶ X :=
    TopCat.ofHom (ContinuousMap.subtypeVal ((U : Set X) \ B))
  let j₂ : TopCat.of ↥((V : Set X) \ K) ⟶ X :=
    TopCat.ofHom (ContinuousMap.subtypeVal ((V : Set X) \ K))
  obtain ⟨z₀, z₁, z₂, ⟨zRel, hzRel_i, hzRel_π⟩, ⟨zN, hzN_i, hzN_π⟩⟩ :=
    exists_small_chain_decomposition hn o U V hUV hK hB hKU hBV N hN_img
  let z : ((TopCat.toSSet.obj X).chainComplex R).X n :=
    (SSet.chainComplexMap (TopCat.toSSet.map j₀) R).f n z₀ +
    (SSet.chainComplexMap (TopCat.toSSet.map j₁) R).f n z₁ +
    (SSet.chainComplexMap (TopCat.toSSet.map j₂) R).f n z₂
  refine ModuleCat.hom_ext (LinearMap.ext fun α ↦ ?_)
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply]
  let α' := TopCat.singularCohomologyComplRestrict R ℤ L hC p α
  obtain ⟨z₃, ζ, φ, ψ, hz₃, hζ, hφK, hψB, hφψ, hdφ, hdψ⟩ :=
    exists_cochain_lift_compl_mayerVietorisδ hK.isClosed hB.isClosed L p α'
  let XU : TopCat.{0} := TopCat.of ↥(U : Set X)
  let XV : TopCat.{0} := TopCat.of ↥(V : Set X)
  let XUV : TopCat.{0} := TopCat.of ↥(U ⊓ V)
  let iU : XU ⟶ X := TopCat.ofHom (ContinuousMap.subtypeVal (U : Set X))
  let iV : XV ⟶ X := TopCat.ofHom (ContinuousMap.subtypeVal (V : Set X))
  let tUV : XUV ⟶ XU := TopCat.ofHom (ContinuousMap.inclusion Set.inter_subset_left)
  let lUV : XUV ⟶ XV := TopCat.ofHom (ContinuousMap.inclusion Set.inter_subset_right)
  let u₀ : TopCat.of ↥((U : Set X) \ B) ⟶ XU :=
    TopCat.ofHom (ContinuousMap.inclusion Set.sdiff_subset)
  let v₂ : TopCat.of ↥((V : Set X) \ K) ⟶ XV :=
    TopCat.ofHom (ContinuousMap.inclusion Set.sdiff_subset)
  let sq := TopCat.isPushout_toSSet_inter_smallSingularSubcomplex (U : Set X) (V : Set X)
  let hS := SSet.shortExact_mayerVietorisShortComplex L sq
  let S := (sq.map ((SSet.chainComplexFunctor (ModuleCat.{0} ℤ)).obj L)).shortComplex
  let Sm : (TopCat.toSSet.obj X).Subcomplex := X.smallSingularSubcomplex ![(U : Set X), (V : Set X)]
  let CU := (TopCat.toSSet.obj XU).chainComplex L
  let CV := (TopCat.toSSet.obj XV).chainComplex L
  let yU : ((TopCat.toSSet.obj XU).chainComplex R).X n :=
    (SSet.chainComplexMap (TopCat.toSSet.map u₀) R).f n z₀ +
    (SSet.chainComplexMap (TopCat.toSSet.map tUV) R).f n z₁
  let yV : ((TopCat.toSSet.obj XV).chainComplex R).X n :=
    (SSet.chainComplexMap (TopCat.toSSet.map lUV) R).f n z₁ +
    (SSet.chainComplexMap (TopCat.toSSet.map v₂) R).f n z₂
  let φU : ((TopCat.toSSet.obj XU).chainComplex R).X p ⟶ L :=
    (SSet.chainComplexMap (TopCat.toSSet.map iU) R).f p ≫ φ
  let ψV : ((TopCat.toSSet.obj XV).chainComplex R).X p ⟶ L :=
    (SSet.chainComplexMap (TopCat.toSSet.map iV) R).f p ≫ ψ
  let cU : CU.X (q + 1) :=
    (TauCeti.ChainComplex.capChain ℤ (XU.alexanderWhitneyDiagonal u)
      ((TopCat.toSSet.obj XU).chainComplexPairing μ) p (q + 1) n h φU) yU
  let cV : CV.X (q + 1) :=
    -(TauCeti.ChainComplex.capChain ℤ (XV.alexanderWhitneyDiagonal u)
      ((TopCat.toSSet.obj XV).chainComplexPairing μ) p (q + 1) n h ψV) yV
  let x₂ : S.X₂.X (q + 1) :=
    ((biprod.inl (X := CU) (Y := CV)).f (q + 1)) cU +
    ((biprod.inr (X := CU) (Y := CV)).f (q + 1)) cV
  obtain ⟨z₃', hz₃'⟩ : ∃ m : ((TopPair.ofSubset (K ∪ B)ᶜ).singularChainComplex R).X p ⟶ L,
      m = ((TopPair.ofSubset (K ∪ B)ᶜ).singularCochainComplex R ℤ L).iCycles p z₃ := ⟨_, rfl⟩
  obtain ⟨ζ', hζ'⟩ : ∃ m : ((TopPair.ofSubset (K ∩ B)ᶜ).singularChainComplex R).X (p + 1) ⟶ L,
      m = ((TopPair.ofSubset (K ∩ B)ᶜ).singularCochainComplex R ℤ L).iCycles (p + 1) ζ := ⟨_, rfl⟩
  -- Compute `ι_*(S.g(x₂)) = z ⌢ (π_{(K ∪ B)ᶜ} ≫ z₃')` in `C_{q+1}(X; L)`.
  have hι_gx₂ : (SSet.chainComplexMap Sm.ι L).f (q + 1) ((S.g.f (q + 1)) x₂) =
      (TauCeti.ChainComplex.capChain ℤ (X.alexanderWhitneyDiagonal u)
        ((TopCat.toSSet.obj X).chainComplexPairing μ) p (q + 1) n h
        (((TopPair.ofSubset (K ∪ B)ᶜ).singularChainComplexπ R).f p ≫ z₃')) z := by
    have hSg_inl : ((biprod.inl (X := CU) (Y := CV)).f (q + 1)) ≫
        S.g.f (q + 1) ≫ (SSet.chainComplexMap Sm.ι L).f (q + 1) =
        (SSet.chainComplexMap (TopCat.toSSet.map iU) L).f (q + 1) := by
      have h1 : ((biprod.inl (X := CU) (Y := CV)).f (q + 1)) ≫ S.g.f (q + 1) =
          (SSet.chainComplexMap (TopCat.toSmallSingularSubcomplex ![(U : Set X), (V : Set X)]
            (Matrix.cons_val_zero (U : Set X) ![(V : Set X)]).superset) L).f (q + 1) :=
        congrArg (fun m : CU ⟶ S.X₃ ↦ m.f (q + 1)) (biprod.inl_desc _ _)
      exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h1).trans
        ((SSet.chainComplexMap_f_comp _ _ L (q + 1)).trans
          (congrArg (fun m ↦ (SSet.chainComplexMap m L).f (q + 1))
            (TopCat.toSmallSingularSubcomplex_ι _ _))))
    have hSg_inr : ((biprod.inr (X := CU) (Y := CV)).f (q + 1)) ≫
        S.g.f (q + 1) ≫ (SSet.chainComplexMap Sm.ι L).f (q + 1) =
        (SSet.chainComplexMap (TopCat.toSSet.map iV) L).f (q + 1) := by
      have h1 : ((biprod.inr (X := CU) (Y := CV)).f (q + 1)) ≫ S.g.f (q + 1) =
          (SSet.chainComplexMap (TopCat.toSmallSingularSubcomplex ![(U : Set X), (V : Set X)]
            ((Matrix.cons_val_one (U : Set X) ![(V : Set X)]).trans
              (Matrix.cons_val_zero (V : Set X) ![])).superset) L).f (q + 1) :=
        congrArg (fun m : CV ⟶ S.X₃ ↦ m.f (q + 1)) (biprod.inr_desc _ _)
      exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h1).trans
        ((SSet.chainComplexMap_f_comp _ _ L (q + 1)).trans
          (congrArg (fun m ↦ (SSet.chainComplexMap m L).f (q + 1))
            (TopCat.toSmallSingularSubcomplex_ι _ _))))
    have hU_push : (SSet.chainComplexMap (TopCat.toSSet.map iU) L).f (q + 1) cU =
        (TauCeti.ChainComplex.capChain ℤ (X.alexanderWhitneyDiagonal u)
          ((TopCat.toSSet.obj X).chainComplexPairing μ) p (q + 1) n h φ)
          ((SSet.chainComplexMap (TopCat.toSSet.map j₀) R).f n z₀ +
           (SSet.chainComplexMap (TopCat.toSSet.map j₁) R).f n z₁) := by
      have hnat := ConcreteCategory.congr_hom (capChain_nat_top R L iU p (q + 1) n h φ) yU
      simp only [ConcreteCategory.comp_apply] at hnat
      refine hnat.trans (congrArg _ ?_)
      simp only [yU, map_add, ← ConcreteCategory.comp_apply, SSet.chainComplexMap_f_comp,
        ← TopCat.toSSet.map_comp]; rfl
    have hV_push : (SSet.chainComplexMap (TopCat.toSSet.map iV) L).f (q + 1) cV =
        -(TauCeti.ChainComplex.capChain ℤ (X.alexanderWhitneyDiagonal u)
          ((TopCat.toSSet.obj X).chainComplexPairing μ) p (q + 1) n h ψ)
          ((SSet.chainComplexMap (TopCat.toSSet.map j₁) R).f n z₁ +
           (SSet.chainComplexMap (TopCat.toSSet.map j₂) R).f n z₂) := by
      rw [map_neg]; refine congrArg Neg.neg ?_
      have hnat := ConcreteCategory.congr_hom (capChain_nat_top R L iV p (q + 1) n h ψ) yV
      simp only [ConcreteCategory.comp_apply] at hnat
      refine hnat.trans (congrArg _ ?_)
      simp only [yV, map_add, ← ConcreteCategory.comp_apply, SSet.chainComplexMap_f_comp,
        ← TopCat.toSSet.map_comp]; rfl
    have hφ_j₂ : (TauCeti.ChainComplex.capChain ℤ (X.alexanderWhitneyDiagonal u)
          ((TopCat.toSSet.obj X).chainComplexPairing μ) p (q + 1) n h φ)
          ((SSet.chainComplexMap (TopCat.toSSet.map j₂) R).f n z₂) = 0 :=
      capChain_comp_eq_zero_of_subset (show (V : Set X) \ K ⊆ Kᶜ from fun _ hx ↦ hx.2)
        L p (q + 1) n h φ hφK z₂
    have hψ_j₀ : (TauCeti.ChainComplex.capChain ℤ (X.alexanderWhitneyDiagonal u)
          ((TopCat.toSSet.obj X).chainComplexPairing μ) p (q + 1) n h ψ)
          ((SSet.chainComplexMap (TopCat.toSSet.map j₀) R).f n z₀) = 0 :=
      capChain_comp_eq_zero_of_subset (show (U : Set X) \ B ⊆ Bᶜ from fun _ hx ↦ hx.2)
        L p (q + 1) n h ψ hψB z₀
    have hx₂_push : (SSet.chainComplexMap Sm.ι L).f (q + 1) ((S.g.f (q + 1)) x₂) =
        (SSet.chainComplexMap (TopCat.toSSet.map iU) L).f (q + 1) cU +
        (SSet.chainComplexMap (TopCat.toSSet.map iV) L).f (q + 1) cV := by
      let sg : (CU ⊞ CV).X (q + 1) ⟶ S.X₃.X (q + 1) := S.g.f (q + 1)
      let ιf : S.X₃.X (q + 1) ⟶ ((TopCat.toSSet.obj X).chainComplex L).X (q + 1) :=
        (SSet.chainComplexMap Sm.ι L).f (q + 1)
      have h1 : ιf (sg (((biprod.inl (X := CU) (Y := CV)).f (q + 1)) cU)) =
          (SSet.chainComplexMap (TopCat.toSSet.map iU) L).f (q + 1) cU :=
        ConcreteCategory.congr_hom hSg_inl cU
      have h2 : ιf (sg (((biprod.inr (X := CU) (Y := CV)).f (q + 1)) cV)) =
          (SSet.chainComplexMap (TopCat.toSSet.map iV) L).f (q + 1) cV :=
        ConcreteCategory.congr_hom hSg_inr cV
      exact (congrArg ιf (map_add sg.hom _ _)).trans
        ((map_add ιf.hom _ _).trans (congrArg₂ (· + ·) h1 h2))
    have hφψ' : φ - ψ = ((TopPair.ofSubset (K ∪ B)ᶜ).singularChainComplexπ R).f p ≫ z₃' :=
      hφψ.trans (by rw [hz₃'])
    have hcap_sub : (TauCeti.ChainComplex.capChain ℤ (X.alexanderWhitneyDiagonal u)
          ((TopCat.toSSet.obj X).chainComplexPairing μ) p (q + 1) n h (φ - ψ)) z =
        (TauCeti.ChainComplex.capChain ℤ (X.alexanderWhitneyDiagonal u)
          ((TopCat.toSSet.obj X).chainComplexPairing μ) p (q + 1) n h
          (((TopPair.ofSubset (K ∪ B)ᶜ).singularChainComplexπ R).f p ≫ z₃')) z :=
      congrArg (fun η ↦ (TauCeti.ChainComplex.capChain ℤ (X.alexanderWhitneyDiagonal u)
        ((TopCat.toSSet.obj X).chainComplexPairing μ) p (q + 1) n h η) z) hφψ'
    rw [hx₂_push, hU_push, hV_push, ← hcap_sub, map_sub]
    have hsub : ∀ (f g : ((TopCat.toSSet.obj X).chainComplex R).X n ⟶
          ((TopCat.toSSet.obj X).chainComplex L).X (q + 1)) (w), (f - g) w = f w - g w :=
      fun _ _ _ ↦ rfl
    rw [hsub]
    simp only [z, map_add, hφ_j₂, hψ_j₀, add_zero, zero_add]
    abel
  -- Build the cycle `zSmCyc` of `S.X₃` with `iCycles zSmCyc = S.g(x₂)`.
  have hgx₂_d : S.X₃.d (q + 1) ((ComplexShape.down ℕ).next (q + 1)) ((S.g.f (q + 1)) x₂) = 0 := by
    let ιd : S.X₃.X ((ComplexShape.down ℕ).next (q + 1)) ⟶
        ((TopCat.toSSet.obj X).chainComplex L).X ((ComplexShape.down ℕ).next (q + 1)) :=
      (SSet.chainComplexMap Sm.ι L).f ((ComplexShape.down ℕ).next (q + 1))
    have hmono : Mono ιd :=
      (inferInstance : Mono ((SSet.chainComplexMap Sm.ι L).f ((ComplexShape.down ℕ).next (q + 1))))
    apply (ModuleCat.mono_iff_injective ιd).mp hmono
    rw [map_zero]
    have hcomm : ιd (S.X₃.d (q + 1) ((ComplexShape.down ℕ).next (q + 1)) ((S.g.f (q + 1)) x₂)) =
        ((TopCat.toSSet.obj X).chainComplex L).d (q + 1) ((ComplexShape.down ℕ).next (q + 1))
          ((SSet.chainComplexMap Sm.ι L).f (q + 1) ((S.g.f (q + 1)) x₂)) :=
      (ConcreteCategory.congr_hom
        ((SSet.chainComplexMap Sm.ι L).comm (q + 1) ((ComplexShape.down ℕ).next (q + 1)))
        ((S.g.f (q + 1)) x₂)).symm
    rw [hcomm, hι_gx₂]
    have hrel : (TauCeti.ChainComplex.capChain ℤ (X.alexanderWhitneyDiagonal u)
          ((TopCat.toSSet.obj X).chainComplexPairing μ) p (q + 1) n h
          (((TopPair.ofSubset (K ∪ B)ᶜ).singularChainComplexπ R).f p ≫ z₃')) z =
        (TauCeti.ChainComplex.capChain ℤ ((TopPair.ofSubset (K ∪ B)ᶜ).alexanderWhitneyDiagonal u)
          ((TopCat.toSSet.obj X).chainComplexPairing μ) p (q + 1) n h z₃')
          (((TopPair.ofSubset (K ∪ B)ᶜ).singularChainComplexπ R).f n z) :=
      (ConcreteCategory.congr_hom
        (TopPair.singularChainComplexπ_capChain_alexanderWhitneyDiagonal
          (TopPair.ofSubset (K ∪ B)ᶜ) ℤ u μ p (q + 1) n h z₃') z).symm
    rw [hrel, ← hzRel_i, hz₃']
    have hc : ((TopCat.toSSet.obj X).chainComplex L).iCycles (q + 1)
          ((TauCeti.ChainComplex.capCycles ℤ
            ((TopPair.ofSubset (K ∪ B)ᶜ).alexanderWhitneyDiagonal u)
            ((TopCat.toSSet.obj X).chainComplexPairing μ) p (q + 1) n h z₃) zRel) =
        (TauCeti.ChainComplex.capChain ℤ ((TopPair.ofSubset (K ∪ B)ᶜ).alexanderWhitneyDiagonal u)
          ((TopCat.toSSet.obj X).chainComplexPairing μ) p (q + 1) n h
          (((TopPair.ofSubset (K ∪ B)ᶜ).singularCochainComplex R ℤ L).iCycles p z₃))
          (((TopPair.ofSubset (K ∪ B)ᶜ).singularChainComplex R).iCycles n zRel) :=
      ConcreteCategory.congr_hom
        (TauCeti.ChainComplex.capCycles_i ((TopPair.ofSubset (K ∪ B)ᶜ).alexanderWhitneyDiagonal u)
          ((TopCat.toSSet.obj X).chainComplexPairing μ) p (q + 1) n h z₃) zRel
    rw [← hc]
    exact ((TopCat.toSSet.obj X).chainComplex L).moduleCat_d_iCycles_apply (q + 1) _ _
  let zSmCyc : S.X₃.cycles (q + 1) := S.X₃.cyclesMk ((S.g.f (q + 1)) x₂) _ rfl hgx₂_d
  have hzSmCyc_i : S.X₃.iCycles (q + 1) zSmCyc = (S.g.f (q + 1)) x₂ :=
    HomologicalComplex.i_cyclesMk (C := ModuleCat ℤ) S.X₃ _ _ rfl hgx₂_d
  have hLHS_class : SSet.homologyMap Sm.ι L (q + 1) (S.X₃.homologyπ (q + 1) zSmCyc) =
      (o.dualityMap hn L p (q + 1) h) ((TopCat.compactSupportCohomologyι p C) α) := by
    have hnat : SSet.homologyMap Sm.ι L (q + 1) (S.X₃.homologyπ (q + 1) zSmCyc) =
        ((TopCat.toSSet.obj X).chainComplex L).homologyπ (q + 1)
          (HomologicalComplex.cyclesMap (SSet.chainComplexMap Sm.ι L) (q + 1) zSmCyc) :=
      ConcreteCategory.congr_hom
        (HomologicalComplex.homologyπ_naturality (SSet.chainComplexMap Sm.ι L) (q + 1)) zSmCyc
    have hD1 := ConcreteCategory.congr_hom
      (o.compactSupportCohomologyι_dualityMap hn L p (q + 1) h C) α
    have hD2 := ConcreteCategory.congr_hom
      (o.singularCohomologyMap_comp_capFundamentalClassOn hn L
        (show C ≤ ⟨K ∪ B, hK.union hB⟩ from hC) p (q + 1) h) α
    simp only [ConcreteCategory.comp_apply] at hD1 hD2
    rw [hD1, ← hD2]
    change _ = o.capFundamentalClassOn hn L (hK.union hB) p (q + 1) h α'
    rw [o.capFundamentalClassOn_apply, ← hz₃, ← hzRel_π]
    have hcap := ConcreteCategory.congr_hom (TopPair.singularCap_homologyπ
      (TopPair.ofSubset (K ∪ B)ᶜ) ℤ u μ p (q + 1) n h z₃) zRel
    simp only [ConcreteCategory.comp_apply] at hcap
    refine hnat.trans (Eq.trans ?_ hcap.symm)
    refine congrArg (((TopCat.toSSet.obj X).chainComplex L).homologyπ (q + 1)) ?_
    apply ((TopCat.toSSet.obj X).chainComplex L).moduleCat_iCycles_injective (q + 1)
    have hi1 : ((TopCat.toSSet.obj X).chainComplex L).iCycles (q + 1)
          (HomologicalComplex.cyclesMap (SSet.chainComplexMap Sm.ι L) (q + 1) zSmCyc) =
        (SSet.chainComplexMap Sm.ι L).f (q + 1) (S.X₃.iCycles (q + 1) zSmCyc) :=
      ConcreteCategory.congr_hom
        (HomologicalComplex.cyclesMap_i (SSet.chainComplexMap Sm.ι L) (q + 1)) zSmCyc
    have hi2 : ((TopCat.toSSet.obj X).chainComplex L).iCycles (q + 1)
          ((TauCeti.ChainComplex.capCycles ℤ
            ((TopPair.ofSubset (K ∪ B)ᶜ).alexanderWhitneyDiagonal u)
            ((TopCat.toSSet.obj X).chainComplexPairing μ) p (q + 1) n h z₃) zRel) =
        (TauCeti.ChainComplex.capChain ℤ ((TopPair.ofSubset (K ∪ B)ᶜ).alexanderWhitneyDiagonal u)
          ((TopCat.toSSet.obj X).chainComplexPairing μ) p (q + 1) n h z₃')
          (((TopPair.ofSubset (K ∪ B)ᶜ).singularChainComplex R).iCycles n zRel) :=
      (ConcreteCategory.congr_hom
        (TauCeti.ChainComplex.capCycles_i ((TopPair.ofSubset (K ∪ B)ᶜ).alexanderWhitneyDiagonal u)
          ((TopCat.toSSet.obj X).chainComplexPairing μ) p (q + 1) n h z₃) zRel).trans
        (congrArg (fun η ↦ (TauCeti.ChainComplex.capChain ℤ
          ((TopPair.ofSubset (K ∪ B)ᶜ).alexanderWhitneyDiagonal u)
          ((TopCat.toSSet.obj X).chainComplexPairing μ) p (q + 1) n h η)
          (((TopPair.ofSubset (K ∪ B)ᶜ).singularChainComplex R).iCycles n zRel)) hz₃'.symm)
    have hrel : (TauCeti.ChainComplex.capChain ℤ (X.alexanderWhitneyDiagonal u)
          ((TopCat.toSSet.obj X).chainComplexPairing μ) p (q + 1) n h
          (((TopPair.ofSubset (K ∪ B)ᶜ).singularChainComplexπ R).f p ≫ z₃')) z =
        (TauCeti.ChainComplex.capChain ℤ ((TopPair.ofSubset (K ∪ B)ᶜ).alexanderWhitneyDiagonal u)
          ((TopCat.toSSet.obj X).chainComplexPairing μ) p (q + 1) n h z₃')
          (((TopPair.ofSubset (K ∪ B)ᶜ).singularChainComplexπ R).f n z) :=
      (ConcreteCategory.congr_hom
        (TopPair.singularChainComplexπ_capChain_alexanderWhitneyDiagonal
          (TopPair.ofSubset (K ∪ B)ᶜ) ℤ u μ p (q + 1) n h z₃') z).symm
    exact hi1.trans ((congrArg ((SSet.chainComplexMap Sm.ι L).f (q + 1)) hzSmCyc_i).trans
      (hι_gx₂.trans (hrel.trans ((congrArg _ hzRel_i.symm).trans hi2.symm))))
  -- Define `w₁ = (-1)^(p+1) • w₀ ∈ C_q(U ∩ V; L)` and show `S.f(w₁) = d(x₂)`.
  let ζUV : ((TopCat.toSSet.obj XUV).chainComplex R).X (p + 1) ⟶ L :=
    (SSet.chainComplexMap (TopCat.toSSet.map j₁) R).f (p + 1) ≫
      ((TopPair.ofSubset (K ∩ B)ᶜ).singularChainComplexπ R).f (p + 1) ≫ ζ'
  let w₀ : ((TopCat.toSSet.obj XUV).chainComplex L).X q :=
    (TauCeti.ChainComplex.capChain ℤ (XUV.alexanderWhitneyDiagonal u)
      ((TopCat.toSSet.obj XUV).chainComplexPairing μ) (p + 1) q n (by omega) ζUV) z₁
  let w₁ : ((TopCat.toSSet.obj XUV).chainComplex L).X q := ((-1 : ℤ) ^ (p + 1)) • w₀
  have hdz_mem : ∃ b : ((TopCat.toSSet.obj (TopCat.of ↥((K ∪ B)ᶜ : Set X))).chainComplex R).X
        ((ComplexShape.down ℕ).next n),
      (SSet.chainComplexMap (TopPair.toSSetPair.obj (TopPair.ofSubset (K ∪ B)ᶜ)).hom R).f _ b =
        ((TopCat.toSSet.obj X).chainComplex R).d n ((ComplexShape.down ℕ).next n) z := by
    have hEx := ((TopPair.ofSubset (K ∪ B)ᶜ).shortExact_singularChainComplexShortComplex R).exact
    have hExDeg := hEx.map
      (HomologicalComplex.eval (ModuleCat.{0} ℤ) (ComplexShape.down ℕ)
        ((ComplexShape.down ℕ).next n))
    rw [ShortComplex.moduleCat_exact_iff] at hExDeg
    refine hExDeg _ ?_
    have hcomm : (((TopPair.ofSubset (K ∪ B)ᶜ).singularChainComplexπ R).f _)
          (((TopCat.toSSet.obj X).chainComplex R).d n ((ComplexShape.down ℕ).next n) z) =
        ((TopPair.ofSubset (K ∪ B)ᶜ).singularChainComplex R).d n ((ComplexShape.down ℕ).next n)
          (((TopPair.ofSubset (K ∪ B)ᶜ).singularChainComplexπ R).f n z) :=
      (ConcreteCategory.congr_hom
        (((TopPair.ofSubset (K ∪ B)ᶜ).singularChainComplexπ R).comm n
          ((ComplexShape.down ℕ).next n)) z).symm
    change (((TopPair.ofSubset (K ∪ B)ᶜ).singularChainComplexπ R).f _)
      (((TopCat.toSSet.obj X).chainComplex R).d n _ z) = 0
    rw [hcomm, ← hzRel_i]
    exact ((TopPair.ofSubset (K ∪ B)ᶜ).singularChainComplex R).moduleCat_d_iCycles_apply n _ zRel
  have hnext_n : (ComplexShape.down ℕ).next n = p + q :=
    (ComplexShape.down ℕ).next_eq' (show (p + q) + 1 = n by omega)
  have hdz_cap_zero (A : Set X) (hA : (K ∪ B)ᶜ ⊆ A)
      (η : ((TopCat.toSSet.obj X).chainComplex R).X p ⟶ L)
      (hη : (SSet.chainComplexMap (TopCat.toSSet.map
        (TopCat.ofHom (ContinuousMap.subtypeVal A))) R).f p ≫ η = 0) :
      (TauCeti.ChainComplex.capChain ℤ (X.alexanderWhitneyDiagonal u)
        ((TopCat.toSSet.obj X).chainComplexPairing μ) p q (p + q) rfl η)
        (((TopCat.toSSet.obj X).chainComplex R).d n (p + q) z) = 0 := by
    obtain ⟨b, hb⟩ := hdz_mem
    have hdz_eq : ∃ b' : ((TopCat.toSSet.obj (TopCat.of ↥((K ∪ B)ᶜ : Set X))).chainComplex R).X
          (p + q),
        (SSet.chainComplexMap (TopPair.toSSetPair.obj (TopPair.ofSubset (K ∪ B)ᶜ)).hom R).f
          (p + q) b' =
        ((TopCat.toSSet.obj X).chainComplex R).d n (p + q) z := by
      rw [← hnext_n]; exact ⟨b, hb⟩
    obtain ⟨b', hb'⟩ := hdz_eq; rw [← hb']
    exact capChain_comp_eq_zero_of_subset hA L p q (p + q) rfl η hη b'
  have hζ_vanish {A : Set X} (hA : A ⊆ (K ∩ B)ᶜ) :
      (SSet.chainComplexMap (TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.subtypeVal A))) R).f
        (p + 1) ≫ ((TopPair.ofSubset (K ∩ B)ᶜ).singularChainComplexπ R).f (p + 1) ≫ ζ' = 0 := by
    let inc : TopCat.of ↥A ⟶ TopCat.of ↥((K ∩ B)ᶜ : Set X) :=
      TopCat.ofHom (ContinuousMap.inclusion hA)
    have hfac : TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.subtypeVal A)) =
        TopCat.toSSet.map inc ≫ (TopPair.toSSetPair.obj (TopPair.ofSubset (K ∩ B)ᶜ)).hom :=
      (TopCat.toSSet.map_comp inc (TopPair.ofSubset (K ∩ B)ᶜ).map).symm
    have h1 := SSet.chainComplexMap_f_comp (TopCat.toSSet.map inc)
      (TopPair.toSSetPair.obj (TopPair.ofSubset (K ∩ B)ᶜ)).hom R (p + 1)
    rw [← hfac] at h1
    exact (congrArg (· ≫ _) h1.symm).trans ((Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ ζ')
        ((TopPair.toSSetPair.obj (TopPair.ofSubset (K ∩ B)ᶜ)).chainComplex_condition_f R
          (p + 1))).trans Limits.zero_comp))).trans Limits.comp_zero))
  -- Unified boundary computation for `U` and `V`.
  have hdcU : ((TopCat.toSSet.obj XU).chainComplex L).d (q + 1) q cU =
      (SSet.chainComplexMap (TopCat.toSSet.map tUV) L).f q w₁ :=
    d_capChain_side L j₁ iU tUV rfl h inferInstance
      (show (V : Set X) \ K ⊆ Kᶜ from fun _ hx ↦ hx.2)
      z z₁ yU z₀ z₂
      (by
        dsimp only [yU, R]
        simp only [map_add, ← ConcreteCategory.comp_apply, SSet.chainComplexMap_f_comp,
          ← TopCat.toSSet.map_comp]
        rfl)
      (by
        dsimp only [yU, z, R]
        simp only [map_add, ← ConcreteCategory.comp_apply, SSet.chainComplexMap_f_comp,
          ← TopCat.toSSet.map_comp]
        change (SSet.chainComplexMap (TopCat.toSSet.map j₀) (ModuleCat.of ℤ (ULift.{0} ℤ))).f n z₀ +
          (SSet.chainComplexMap (TopCat.toSSet.map j₁) (ModuleCat.of ℤ (ULift.{0} ℤ))).f n z₁ = _
        abel)
      ζ' (hζ_vanish (show (U : Set X) \ B ⊆ (K ∩ B)ᶜ from fun _ hx hKB ↦ hx.2 hKB.2))
      φ hφK (hdz_cap_zero Kᶜ (TopCat.mapsTo_id_compl Set.subset_union_left) φ hφK)
      (hdφ.trans (by rw [← hζ']))
  have hdcV : ((TopCat.toSSet.obj XV).chainComplex L).d (q + 1) q cV =
      -(SSet.chainComplexMap (TopCat.toSSet.map lUV) L).f q w₁ := by
    rw [show cV = -_ from rfl, map_neg]
    refine congrArg Neg.neg ?_
    exact d_capChain_side L j₁ iV lUV rfl h inferInstance
      (show (U : Set X) \ B ⊆ Bᶜ from fun _ hx ↦ hx.2)
      z z₁ yV z₂ z₀
      (by
        dsimp only [yV, R]
        simp only [map_add, ← ConcreteCategory.comp_apply, SSet.chainComplexMap_f_comp,
          ← TopCat.toSSet.map_comp]
        change (SSet.chainComplexMap (TopCat.toSSet.map j₁) (ModuleCat.of ℤ (ULift.{0} ℤ))).f n z₁ +
          (SSet.chainComplexMap (TopCat.toSSet.map j₂) (ModuleCat.of ℤ (ULift.{0} ℤ))).f n z₂ = _
        rw [add_comm])
      (by
        dsimp only [yV, z, R]
        simp only [map_add, ← ConcreteCategory.comp_apply, SSet.chainComplexMap_f_comp,
          ← TopCat.toSSet.map_comp]
        change (SSet.chainComplexMap (TopCat.toSSet.map j₁) (ModuleCat.of ℤ (ULift.{0} ℤ))).f n z₁ +
          (SSet.chainComplexMap (TopCat.toSSet.map j₂) (ModuleCat.of ℤ (ULift.{0} ℤ))).f n z₂ = _
        abel)
      ζ' (hζ_vanish (show (V : Set X) \ K ⊆ (K ∩ B)ᶜ from fun _ hx hKB ↦ hx.2 hKB.1))
      ψ hψB (hdz_cap_zero Bᶜ (TopCat.mapsTo_id_compl Set.subset_union_right) ψ hψB)
      (hdψ.trans (by rw [← hζ']))
  -- Assemble `S.f.f q w₁ = S.X₂.d (q + 1) q x₂`.
  have hSf_w₁ : (S.f.f q) w₁ = S.X₂.d (q + 1) q x₂ := by
    have hfst : ((biprod.fst (X := CU) (Y := CV)).f q) ((S.f.f q) w₁) =
        ((biprod.fst (X := CU) (Y := CV)).f q) (S.X₂.d (q + 1) q x₂) := by
      have h1 : ((biprod.fst (X := CU) (Y := CV)).f q) ((S.f.f q) w₁) =
          (SSet.chainComplexMap (TopCat.toSSet.map tUV) L).f q w₁ :=
        ConcreteCategory.congr_hom
          (congrArg (fun m : S.X₁ ⟶ CU ↦ m.f q) (biprod.lift_fst _ _)) w₁
      have h2 : ((biprod.fst (X := CU) (Y := CV)).f q) (S.X₂.d (q + 1) q x₂) =
          CU.d (q + 1) q (((biprod.fst (X := CU) (Y := CV)).f (q + 1)) x₂) :=
        (ConcreteCategory.congr_hom ((biprod.fst (X := CU) (Y := CV)).comm (q + 1) q) x₂).symm
      have hfst_x₂ : ((biprod.fst (X := CU) (Y := CV)).f (q + 1)) x₂ = cU := by
        have hif := congrArg (fun m ↦ m.f (q + 1)) (biprod.inl_fst (X := CU) (Y := CV))
        have hrf := congrArg (fun m ↦ m.f (q + 1)) (biprod.inr_fst (X := CU) (Y := CV))
        simp only [HomologicalComplex.comp_f, HomologicalComplex.id_f,
          HomologicalComplex.zero_f_apply] at hif hrf
        simp only [x₂, map_add, ← ConcreteCategory.comp_apply, hif, hrf,
          ModuleCat.id_apply, ModuleCat.hom_zero, LinearMap.zero_apply, add_zero]
      rw [h1, h2, hfst_x₂, hdcU]
    have hsnd : ((biprod.snd (X := CU) (Y := CV)).f q) ((S.f.f q) w₁) =
        ((biprod.snd (X := CU) (Y := CV)).f q) (S.X₂.d (q + 1) q x₂) := by
      have h1 : ((biprod.snd (X := CU) (Y := CV)).f q) ((S.f.f q) w₁) =
          -(SSet.chainComplexMap (TopCat.toSSet.map lUV) L).f q w₁ :=
        ConcreteCategory.congr_hom
          (congrArg (fun m : S.X₁ ⟶ CV ↦ m.f q) (biprod.lift_snd _ _)) w₁
      have h2 : ((biprod.snd (X := CU) (Y := CV)).f q) (S.X₂.d (q + 1) q x₂) =
          CV.d (q + 1) q (((biprod.snd (X := CU) (Y := CV)).f (q + 1)) x₂) :=
        (ConcreteCategory.congr_hom ((biprod.snd (X := CU) (Y := CV)).comm (q + 1) q) x₂).symm
      have hsnd_x₂ : ((biprod.snd (X := CU) (Y := CV)).f (q + 1)) x₂ = cV := by
        have his := congrArg (fun m ↦ m.f (q + 1)) (biprod.inl_snd (X := CU) (Y := CV))
        have hrs := congrArg (fun m ↦ m.f (q + 1)) (biprod.inr_snd (X := CU) (Y := CV))
        simp only [HomologicalComplex.comp_f, HomologicalComplex.id_f,
          HomologicalComplex.zero_f_apply] at his hrs
        simp only [x₂, map_add, ← ConcreteCategory.comp_apply, his, hrs,
          ModuleCat.id_apply, ModuleCat.hom_zero, LinearMap.zero_apply, zero_add]
      rw [h1, h2, hsnd_x₂, hdcV]
    have htot : (biprod.fst (X := CU) (Y := CV) ≫ biprod.inl +
        biprod.snd (X := CU) (Y := CV) ≫ biprod.inr) = 𝟙 (CU ⊞ CV) := biprod.total
    have htot_apply : ∀ y : (CU ⊞ CV).X q,
        ((biprod.inl (X := CU) (Y := CV)).f q) (((biprod.fst (X := CU) (Y := CV)).f q) y) +
        ((biprod.inr (X := CU) (Y := CV)).f q) (((biprod.snd (X := CU) (Y := CV)).f q) y) = y := by
      intro y
      have h := ConcreteCategory.congr_hom (congrArg (fun m ↦ m.f q) htot) y
      simpa only [HomologicalComplex.add_f_apply, HomologicalComplex.comp_f,
        HomologicalComplex.id_f, ModuleCat.hom_add, LinearMap.add_apply,
        ConcreteCategory.comp_apply, ModuleCat.id_apply] using h
    rw [← htot_apply ((S.f.f q) w₁), ← htot_apply (S.X₂.d (q + 1) q x₂), hfst, hsnd]
  have hw₁_d : S.X₁.d q ((ComplexShape.down ℕ).next q) w₁ = 0 :=
    hS.d_eq_zero_of_f_eq_d_apply (q + 1) q x₂ w₁ hSf_w₁ _
  let w₁Cyc : S.X₁.cycles q := S.X₁.cyclesMk w₁ _ rfl hw₁_d
  have hw₁Cyc_i : S.X₁.iCycles q w₁Cyc = w₁ :=
    HomologicalComplex.i_cyclesMk (C := ModuleCat ℤ) S.X₁ _ _ rfl hw₁_d
  have hδ_class : (TopCat.mayerVietorisδ L U.isOpen V.isOpen (opens_sup_eq_top_union hUV)
        (q + 1) q rfl)
        ((o.dualityMap hn L p (q + 1) h) ((TopCat.compactSupportCohomologyι p C) α)) =
      S.X₁.homologyπ q w₁Cyc := by
    rw [← hLHS_class]
    have hιδ : (TopCat.mayerVietorisδ L U.isOpen V.isOpen (opens_sup_eq_top_union hUV)
          (q + 1) q rfl) (SSet.homologyMap Sm.ι L (q + 1) (S.X₃.homologyπ (q + 1) zSmCyc)) =
        SSet.mayerVietorisδ L sq (q + 1) q rfl (S.X₃.homologyπ (q + 1) zSmCyc) :=
      ConcreteCategory.congr_hom
        (TopCat.homologyMap_ι_comp_mayerVietorisδ L U.isOpen V.isOpen
          (opens_sup_eq_top_union hUV) (q + 1) q rfl) (S.X₃.homologyπ (q + 1) zSmCyc)
    rw [hιδ, SSet.mayerVietorisδ_def L sq (q + 1) q rfl]
    exact hS.moduleCat_δ_homologyπ (q + 1) q rfl zSmCyc x₂ hzSmCyc_i.symm w₁Cyc
      (by rw [hw₁Cyc_i]; exact hSf_w₁)
  change (TopCat.mayerVietorisδ L U.isOpen V.isOpen (opens_sup_eq_top_union hUV)
        (q + 1) q rfl)
        ((o.dualityMap hn L p (q + 1) h) ((TopCat.compactSupportCohomologyι p C) α)) =
      ((-1 : ℤ) ^ (p + 1)) •
        ((o.comap (U ⊓ V).isOpenEmbedding').dualityMap hn L (p + 1) q (by omega)
          ((TopCat.compactSupportCohomologyMayerVietorisδ (X := X) R ℤ L U V hUV p (p + 1) rfl)
            ((TopCat.compactSupportCohomologyι p C) α)))
  rw [hδ_class]
  exact rhs_duality_eq_w1 hn o L U V hUV p q h C hK hB hKU hBV hC N hN_sub α ζ ζ' hζ' hζ
    z₁ zN hzN_i hzN_π w₁Cyc hw₁Cyc_i

end Square3

end PaperLib.AlgebraicTopology.Duality.MayerVietorisSign
