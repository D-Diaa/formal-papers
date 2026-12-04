/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.Motives.LefschetzEquivalence
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.AlgebraicGeometry.Morphisms.Immersion

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.FieldTheory.Finite.Basic

/-!
# Stratified Motivic Invariants, Piecewise-Trivial Fibrations, and Solid Echelon Towers

Stratified motivic invariants, genuine geometric stratifications, piecewise-trivial fibrations,
and solid echelon towers on finite-type $S$-schemes:

- **Grothendieck-ring sum decompositions vs. geometric stratifications**: `HasGrothendieckSum`
  records $[X] = \sum_i [X_i]$ in $K_0(\mathrm{Var}_S)$, whereas `IsLocallyClosedStratification`
  requires actual locally closed immersions $\iota_i : X_i \hookrightarrow X$ over $S$ partitioning
  $X$, and `ClosedFiltration` / `IsClosedFiltrationStratification` package descending closed chains
  $X \cong X_0 \supseteq \cdots \supseteq X_{m + 1} = \varnothing$ of open-closed scissor
  decompositions (`IsScissorDecomposition`).
- **Piecewise-trivial fibrations**: `IsPiecewiseTrivialOver f F` for an actual $S$-morphism
  $f : X \longrightarrow Y$ asserts that $Y$ admits a `ClosedFiltration` over whose locally closed
  strata $Y_j \hookrightarrow Y$ the base changes $X \times_Y Y_j$ are isomorphic over $Y_j$ to
  $Y_j \times_S F$; pulling back the filtration along $f$ yields `[X] = [Y] * [F]` and open
  subfibration multiplicativity `[U] = [Y] * [F_U]`.
- **Stratified motivic polynomials**: `stratifiedGrothendieckPoly` and `stratifiedMotivicPoly H`
  ($\sum_i H([X_i]) y^{d(i)} \in A[y]$), specializing to depth $0$ at $y = 0$ and $H([X])$ at
  $y = 1$, with fiber-product multiplicativity and `grothendieckRingLiftEquiv` compatibility.
- **Solid echelon towers & affine operators**: `IsSolidEchelonStep`, `IsSolidEchelonTower`,
  `affineEchelonOp` ($P \mapsto (a_0 + b_0 y) P + (a_1 y + b_1 y^2) \partial_y P$), conjugation
  `mul_X_affineEchelonOp`, and unique tower realization `affineEchelonSeq`.
- **Geometric realizations & witnesses**: projective cellular decompositions of
  $\mathbb{P}^n_K$, coordinate-hyperplane tower $\mathbb{A}^n_{\mathrm{Spec}\,A}$ with
  $((\mathbb{L} - 1) + y)^n$, and nontrivial witnesses.

## Main declarations

`PaperLib.AlgebraicGeometry.HasGrothendieckSum`,
`PaperLib.AlgebraicGeometry.IsLocallyClosedStratification`,
`PaperLib.AlgebraicGeometry.ClosedFiltration`,
`PaperLib.AlgebraicGeometry.IsClosedFiltrationStratification`,
`PaperLib.AlgebraicGeometry.IsPiecewiseTrivialOver`,
`PaperLib.AlgebraicGeometry.grothendieckClass_open_eq_mul_of_piecewiseTrivial`,
`PaperLib.AlgebraicGeometry.stratifiedGrothendieckPoly`,
`PaperLib.AlgebraicGeometry.stratifiedMotivicPoly`,
`PaperLib.AlgebraicGeometry.stratifiedMotivicPoly_pullbackObj`,
`PaperLib.AlgebraicGeometry.affineEchelonOp`, `PaperLib.AlgebraicGeometry.mul_X_affineEchelonOp`,
`PaperLib.AlgebraicGeometry.IsSolidEchelonStep`,
`PaperLib.AlgebraicGeometry.isSolidEchelonStep_of_fiberwise`,
`PaperLib.AlgebraicGeometry.isSolidEchelonStep_of_scissor_decomposition`,
`PaperLib.AlgebraicGeometry.isSolidEchelonStep_affine_iff`,
`PaperLib.AlgebraicGeometry.affineEchelonSeq`, `PaperLib.AlgebraicGeometry.IsSolidEchelonTower`,
`PaperLib.AlgebraicGeometry.IsSolidEchelonTower.stratifiedMotivicPoly_eq_affineEchelonSeq`,
`PaperLib.AlgebraicGeometry.projectiveCellularStrata`,
`PaperLib.AlgebraicGeometry.hasGrothendieckSum_projectiveSpace`,
`PaperLib.AlgebraicGeometry.coordHyperplaneStrata`,
`PaperLib.AlgebraicGeometry.isSolidEchelonTower_coordHyperplane`,
`PaperLib.AlgebraicGeometry.exists_not_isSolidEchelonStep`,
`PaperLib.AlgebraicGeometry.exists_not_isSolidEchelonTower`.
-/

public section

open CategoryTheory Limits Polynomial _root_.AlgebraicGeometry

universe u

namespace PaperLib.AlgebraicGeometry

/-! ### Grothendieck-Ring Sum Decompositions and Geometric Stratifications -/

section Stratifications
variable {S : Scheme.{u}}

/-- A finite family `(strata i)_{i : ι}` has Grothendieck sum `X` if
$[X] = \sum_{i \in \iota} [\mathrm{strata}(i)]$ in `GrothendieckRing S`. -/
@[expose]
def HasGrothendieckSum {ι : Type*} [Fintype ι] (X : FiniteTypeOver S)
    (strata : ι → FiniteTypeOver S) : Prop :=
  grothendieckClass X = ∑ i : ι, grothendieckClass (strata i)

@[grind =]
lemma hasGrothendieckSum_iff {ι : Type*} [Fintype ι] {X : FiniteTypeOver S}
    {strata : ι → FiniteTypeOver S} :
    HasGrothendieckSum X strata ↔
      grothendieckClass X = ∑ i : ι, grothendieckClass (strata i) := Iff.rfl

/-- Any finite-type $S$-scheme admits the trivial one-term Grothendieck sum decomposition. -/
theorem hasGrothendieckSum_singleton {ι : Type*} [Unique ι] (X : FiniteTypeOver S) :
    HasGrothendieckSum X (fun _ : ι ↦ X) := by simp [hasGrothendieckSum_iff]

section GrothendieckSumOps
variable {ι : Type*} [Fintype ι] {X Y : FiniteTypeOver S} {strata : ι → FiniteTypeOver S}

/-- Reindexing along `e : ι' ≃ ι` preserves `HasGrothendieckSum`. -/
theorem HasGrothendieckSum.reindex {ι' : Type*} [Fintype ι']
    (h : HasGrothendieckSum X strata) (e : ι' ≃ ι) : HasGrothendieckSum X (strata ∘ e) :=
  h.trans (Equiv.sum_comp e (fun i ↦ grothendieckClass (strata i))).symm

/-- The fiber product of two Grothendieck sum decompositions decomposes into pairwise products. -/
theorem HasGrothendieckSum.pullbackObj {κ : Type*} [Fintype κ]
    {strata₂ : κ → FiniteTypeOver S} (h₁ : HasGrothendieckSum X strata)
    (h₂ : HasGrothendieckSum Y strata₂) :
    HasGrothendieckSum (FiniteTypeOver.pullbackObj X Y)
      (fun p : ι × κ ↦ FiniteTypeOver.pullbackObj (strata p.1) (strata₂ p.2)) := by
  rw [hasGrothendieckSum_iff] at h₁ h₂ ⊢
  rw [grothendieckClass_pullbackObj, h₁, h₂, Fintype.sum_prod_type]
  exact (Fintype.sum_mul_sum _ _).trans <| Finset.sum_congr rfl fun i _ ↦
    Finset.sum_congr rfl fun j _ ↦ (grothendieckClass_pullbackObj (strata i) (strata₂ j)).symm

/-- Any motivic invariant $\mu : \mathrm{FiniteTypeOver}\,S \to R$ is additive over a Grothendieck
sum decomposition. -/
theorem HasGrothendieckSum.isMotivicInvariant_eq_sum {R : Type*} [CommRing R]
    (h : HasGrothendieckSum X strata) {μ : FiniteTypeOver S → R}
    (hμ : IsMotivicInvariant μ) : μ X = ∑ i : ι, μ (strata i) := by
  have hH := congrArg ((grothendieckRingLiftEquiv S R).symm ⟨μ, hμ⟩) h
  simpa only [map_sum, grothendieckRingLiftEquiv_symm_apply_grothendieckClass] using hH
end GrothendieckSumOps

/-- An open-closed scissor decomposition $Z \hookrightarrow X \hookleftarrow U$ yields the
two-term Grothendieck sum decomposition `![U, Z]` of $X$. -/
theorem hasGrothendieckSum_of_isScissorDecomposition {X Z U : FiniteTypeOver S}
    (i : Z ⟶ X) (j : U ⟶ X) (hscis : IsScissorDecomposition i.left j.left) :
    HasGrothendieckSum X ![U, Z] := by
  rw [hasGrothendieckSum_iff, grothendieckClass_eq_add_of_isScissorDecomposition i j hscis,
    Fin.sum_univ_two, add_comm]; rfl

/-- A finite family of $S$-morphisms `emb : ∀ i : ι, strata i ⟶ X` is a genuine *locally closed
stratification* of $X$ if every `emb i` is a locally closed immersion (`IsImmersion`) and the
set-theoretic images `Set.range (emb i).left` pairwise disjointly cover $X$. -/
@[expose]
def IsLocallyClosedStratification {ι : Type*} {X : FiniteTypeOver S}
    {strata : ι → FiniteTypeOver S} (emb : ∀ i : ι, strata i ⟶ X) : Prop :=
  Finite ι ∧ (∀ i : ι, IsImmersion (emb i).left) ∧
    Pairwise (fun i j ↦ Disjoint (Set.range (emb i).left) (Set.range (emb j).left)) ∧
    (⋃ i : ι, Set.range (emb i).left) = Set.univ

section LCSSection
variable {ι : Type*} {X : FiniteTypeOver S} {strata : ι → FiniteTypeOver S}
  {emb : ∀ i : ι, strata i ⟶ X}

@[grind =]
lemma isLocallyClosedStratification_iff :
    IsLocallyClosedStratification emb ↔ Finite ι ∧ (∀ i : ι, IsImmersion (emb i).left) ∧
      Pairwise (fun i j ↦ Disjoint (Set.range (emb i).left) (Set.range (emb j).left)) ∧
      (⋃ i : ι, Set.range (emb i).left) = Set.univ := Iff.rfl

/-- Every stratum morphism of a locally closed stratification is a locally closed immersion. -/
theorem IsLocallyClosedStratification.isImmersion
    (h : IsLocallyClosedStratification emb) (i : ι) : IsImmersion (emb i).left := h.2.1 i

/-- Distinct strata of a locally closed stratification have disjoint set-theoretic images. -/
theorem IsLocallyClosedStratification.pairwise_disjoint
    (h : IsLocallyClosedStratification emb) :
    Pairwise (fun i j ↦ Disjoint (Set.range (emb i).left) (Set.range (emb j).left)) := h.2.2.1

/-- The strata of a locally closed stratification cover the ambient scheme. -/
theorem IsLocallyClosedStratification.iUnion_range_eq_univ
    (h : IsLocallyClosedStratification emb) :
    (⋃ i : ι, Set.range (emb i).left) = Set.univ := h.2.2.2

/-- Any finite-type $S$-scheme admits the trivial one-stratum locally closed stratification via
`𝟙 X`. -/
theorem isLocallyClosedStratification_singleton {κ : Type*} [Unique κ] (Z : FiniteTypeOver S) :
    IsLocallyClosedStratification (fun _ : κ ↦ 𝟙 Z) :=
  ⟨inferInstance, fun _ ↦ inferInstance,
    fun i j hij ↦ absurd (Subsingleton.elim i j) hij, by ext x; simp⟩

/-- Reindexing along `e : ι' ≃ ι` preserves `IsLocallyClosedStratification`. -/
theorem IsLocallyClosedStratification.reindex {ι' : Type*}
    (h : IsLocallyClosedStratification emb) (e : ι' ≃ ι) :
    IsLocallyClosedStratification (fun i' : ι' ↦ emb (e i')) := by
  have := h.1
  refine ⟨Finite.of_equiv ι e.symm, fun i' ↦ h.2.1 (e i'),
    fun i' j' hij' ↦ h.2.2.1 (e.injective.ne hij'), ?_⟩
  apply Set.eq_univ_of_univ_subset; intro x _
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (h.2.2.2.symm ▸ Set.mem_univ x)
  rcases e.surjective i with ⟨i', rfl⟩; exact Set.mem_iUnion.mpr ⟨i', hi⟩
end LCSSection

/-- An open-closed scissor decomposition $Z \hookrightarrow X \hookleftarrow U$ defines a
two-stratum locally closed stratification of $X$. -/
theorem isLocallyClosedStratification_of_isScissorDecomposition {X Z U : FiniteTypeOver S}
    (i : Z ⟶ X) (j : U ⟶ X) (hscis : IsScissorDecomposition i.left j.left) :
    IsLocallyClosedStratification
      (fun k : Fin 2 ↦ match k with | ⟨0, _⟩ => j | ⟨1, _⟩ => i :
        ∀ k : Fin 2, ![U, Z] k ⟶ X) := by
  refine ⟨inferInstance, fun k ↦ ?_, fun k l hkl ↦ ?_, ?_⟩
  · fin_cases k
    · change IsImmersion j.left; have := hscis.isOpenImmersion; infer_instance
    · change IsImmersion i.left; have := hscis.isClosedImmersion; infer_instance
  · fin_cases k <;> fin_cases l <;>
      [exact absurd rfl hkl; exact hscis.disjoint_range.symm;
       exact hscis.disjoint_range; exact absurd rfl hkl]
  · apply Set.eq_univ_of_univ_subset; intro x _
    rcases (hscis.range_union_eq_univ.symm ▸ Set.mem_univ x) with ⟨z, rfl⟩ | ⟨u, rfl⟩
    · exact Set.mem_iUnion.mpr ⟨1, z, rfl⟩
    · exact Set.mem_iUnion.mpr ⟨0, u, rfl⟩

/-- Product of two $S$-morphisms `f : A ⟶ X` and `g : B ⟶ Y` on fiber products over `S`. -/
@[expose]
noncomputable def pullbackProdImmersion {X Y A B : FiniteTypeOver S}
    (f : A ⟶ X) (g : B ⟶ Y) :
    FiniteTypeOver.pullbackObj A B ⟶ FiniteTypeOver.pullbackObj X Y :=
  MorphismProperty.Over.homMk
    (pullback.map A.hom B.hom X.hom Y.hom f.left g.left (𝟙 S) (by simp) (by simp))
    (by
      change (pullback.map A.hom B.hom X.hom Y.hom f.left g.left (𝟙 S) _ _ ≫
          pullback.fst X.hom Y.hom) ≫ X.hom = pullback.fst A.hom B.hom ≫ A.hom
      rw [pullback.lift_fst, Category.assoc, MorphismProperty.Over.w])

private noncomputable def pullbackMapLeft {X Y A : FiniteTypeOver S} (f : A ⟶ X) :
    (FiniteTypeOver.pullbackObj A Y).left ⟶ (FiniteTypeOver.pullbackObj X Y).left :=
  pullback.map A.hom Y.hom X.hom Y.hom f.left (𝟙 Y.left) (𝟙 S) (by simp) (by simp)

private lemma isPullback_pullbackMapLeft {X Y A : FiniteTypeOver S} (f : A ⟶ X) :
    IsPullback (pullbackMapLeft f)
      (pullback.fst A.hom Y.hom) (pullback.fst X.hom Y.hom) f.left := by
  refine IsPullback.of_right ?_ (by simp [pullbackMapLeft])
    (IsPullback.of_hasPullback X.hom Y.hom).flip
  convert (IsPullback.of_hasPullback A.hom Y.hom).flip using 1; simp [pullbackMapLeft]

private noncomputable def pullbackMapRight {X Y B : FiniteTypeOver S} (g : B ⟶ Y) :
    (FiniteTypeOver.pullbackObj X B).left ⟶ (FiniteTypeOver.pullbackObj X Y).left :=
  pullback.map X.hom B.hom X.hom Y.hom (𝟙 X.left) g.left (𝟙 S) (by simp) (by simp)

private lemma isPullback_pullbackMapRight {X Y B : FiniteTypeOver S} (g : B ⟶ Y) :
    IsPullback (pullbackMapRight g)
      (pullback.snd X.hom B.hom) (pullback.snd X.hom Y.hom) g.left := by
  refine IsPullback.of_right ?_ (by simp [pullbackMapRight])
    (IsPullback.of_hasPullback X.hom Y.hom)
  convert IsPullback.of_hasPullback X.hom B.hom using 1; simp [pullbackMapRight]

/-- The fiber product of two locally closed stratifications is locally closed stratified by
pairwise product immersions. -/
theorem IsLocallyClosedStratification.pullbackObj {ι κ : Type*}
    {X Y : FiniteTypeOver S} {strata₁ : ι → FiniteTypeOver S} {strata₂ : κ → FiniteTypeOver S}
    {emb₁ : ∀ i : ι, strata₁ i ⟶ X} {emb₂ : ∀ j : κ, strata₂ j ⟶ Y}
    (h₁ : IsLocallyClosedStratification emb₁) (h₂ : IsLocallyClosedStratification emb₂) :
    IsLocallyClosedStratification
      (fun p : ι × κ ↦ pullbackProdImmersion (emb₁ p.1) (emb₂ p.2)) := by
  have := h₁.1; have := h₂.1
  have hm_eq (p : ι × κ) : (pullbackProdImmersion (emb₁ p.1) (emb₂ p.2)).left =
      pullbackMapLeft (emb₁ p.1) ≫ pullbackMapRight (emb₂ p.2) := by
    have hL₁ : (pullbackProdImmersion (emb₁ p.1) (emb₂ p.2)).left ≫ pullback.fst X.hom Y.hom =
        pullback.fst (strata₁ p.1).hom (strata₂ p.2).hom ≫ (emb₁ p.1).left :=
      pullback.lift_fst _ _ _
    have hL₂ : (pullbackProdImmersion (emb₁ p.1) (emb₂ p.2)).left ≫ pullback.snd X.hom Y.hom =
        pullback.snd (strata₁ p.1).hom (strata₂ p.2).hom ≫ (emb₂ p.2).left :=
      pullback.lift_snd _ _ _
    have hf₁ : pullbackMapLeft (emb₁ p.1) ≫ pullback.fst X.hom (strata₂ p.2).hom =
        pullback.fst (strata₁ p.1).hom (strata₂ p.2).hom ≫ (emb₁ p.1).left :=
      pullback.lift_fst _ _ _
    have hs₁ : pullbackMapLeft (emb₁ p.1) ≫ pullback.snd X.hom (strata₂ p.2).hom =
        pullback.snd (strata₁ p.1).hom (strata₂ p.2).hom ≫ 𝟙 (strata₂ p.2).left :=
      pullback.lift_snd _ _ _
    have hf₂ : pullbackMapRight (emb₂ p.2) ≫ pullback.fst X.hom Y.hom =
        pullback.fst X.hom (strata₂ p.2).hom ≫ 𝟙 X.left := pullback.lift_fst _ _ _
    have hs₂ : pullbackMapRight (emb₂ p.2) ≫ pullback.snd X.hom Y.hom =
        pullback.snd X.hom (strata₂ p.2).hom ≫ (emb₂ p.2).left := pullback.lift_snd _ _ _
    apply pullback.hom_ext
    · exact hL₁.trans (hf₁.symm.trans
        ((congrArg (pullbackMapLeft (emb₁ p.1) ≫ ·) (hf₂.trans (Category.comp_id _)).symm).trans
          (Category.assoc _ _ _).symm))
    · exact hL₂.trans
        ((congrArg (· ≫ (emb₂ p.2).left) (hs₁.trans (Category.comp_id _)).symm).trans
          ((Category.assoc _ _ _).trans
            ((congrArg (pullbackMapLeft (emb₁ p.1) ≫ ·) hs₂.symm).trans
              (Category.assoc _ _ _).symm)))
  refine ⟨inferInstance, fun p ↦ ?_, fun p q hpq ↦ ?_, ?_⟩
  · have := h₁.2.1 p.1; have := h₂.2.1 p.2
    have : IsImmersion (pullbackMapLeft (Y := strata₂ p.2) (emb₁ p.1)) :=
      MorphismProperty.of_isPullback (isPullback_pullbackMapLeft _).flip inferInstance
    have : IsImmersion (pullbackMapRight (X := X) (emb₂ p.2)) :=
      MorphismProperty.of_isPullback (isPullback_pullbackMapRight _).flip inferInstance
    rw [hm_eq p]; exact IsImmersion.comp _ _
  · refine Set.disjoint_left.mpr fun z ⟨a, ha⟩ ⟨b, hb⟩ ↦ ?_
    have hcomp {r : ι × κ} {c : ↥(FiniteTypeOver.pullbackObj (strata₁ r.1) (strata₂ r.2)).left}
        (hc : (pullbackProdImmersion (emb₁ r.1) (emb₂ r.2)).left c = z) :
        (emb₁ r.1).left (pullback.fst (strata₁ r.1).hom (strata₂ r.2).hom c) =
          pullback.fst X.hom Y.hom z ∧
        (emb₂ r.2).left (pullback.snd (strata₁ r.1).hom (strata₂ r.2).hom c) =
          pullback.snd X.hom Y.hom z := by
      have hf : (pullbackProdImmersion (emb₁ r.1) (emb₂ r.2)).left ≫ pullback.fst X.hom Y.hom =
          pullback.fst (strata₁ r.1).hom (strata₂ r.2).hom ≫ (emb₁ r.1).left :=
        pullback.lift_fst _ _ _
      have hs : (pullbackProdImmersion (emb₁ r.1) (emb₂ r.2)).left ≫ pullback.snd X.hom Y.hom =
          pullback.snd (strata₁ r.1).hom (strata₂ r.2).hom ≫ (emb₂ r.2).left :=
        pullback.lift_snd _ _ _
      refine ⟨((Scheme.Hom.comp_apply _ _ c).symm.trans (congrArg (fun k ↦ k c) hf.symm)).trans
        ((Scheme.Hom.comp_apply _ _ c).trans (congrArg _ hc)),
        ((Scheme.Hom.comp_apply _ _ c).symm.trans (congrArg (fun k ↦ k c) hs.symm)).trans
        ((Scheme.Hom.comp_apply _ _ c).trans (congrArg _ hc))⟩
    by_cases h1 : p.1 = q.1
    · exact Set.disjoint_left.mp (h₂.2.2.1 fun h2 ↦ hpq (Prod.ext h1 h2))
        ⟨_, (hcomp ha).2⟩ ⟨_, (hcomp hb).2⟩
    · exact Set.disjoint_left.mp (h₁.2.2.1 h1) ⟨_, (hcomp ha).1⟩ ⟨_, (hcomp hb).1⟩
  · refine Set.eq_univ_of_univ_subset fun (z : ↥(FiniteTypeOver.pullbackObj X Y).left) _ ↦ ?_
    obtain ⟨i, x, hx'⟩ :=
      Set.mem_iUnion.mp (h₁.2.2.2.symm ▸ Set.mem_univ (pullback.fst X.hom Y.hom z))
    obtain ⟨j, y, hy'⟩ :=
      Set.mem_iUnion.mp (h₂.2.2.2.symm ▸ Set.mem_univ (pullback.snd X.hom Y.hom z))
    obtain ⟨w, hw₁, _⟩ := Scheme.exists_preimage_of_isPullback
      (isPullback_pullbackMapRight (emb₂ j)) z y hy'.symm
    have hfst_eq : pullbackMapRight (emb₂ j) ≫ pullback.fst X.hom Y.hom =
        pullback.fst X.hom (strata₂ j).hom := by
      dsimp only [pullbackMapRight]; simp [pullback.map]
    have hwx : pullback.fst X.hom (strata₂ j).hom w = (emb₁ i).left x :=
      ((congrArg (fun (k : (FiniteTypeOver.pullbackObj X (strata₂ j)).left ⟶ X.left) ↦ k w)
        hfst_eq.symm).trans (Scheme.Hom.comp_apply (pullbackMapRight (emb₂ j))
        (pullback.fst X.hom Y.hom) w)).trans
        ((congrArg (pullback.fst X.hom Y.hom) hw₁).trans hx'.symm)
    obtain ⟨a, ha₁, _⟩ := Scheme.exists_preimage_of_isPullback
      (isPullback_pullbackMapLeft (emb₁ i)) w x hwx
    exact Set.mem_iUnion.mpr ⟨(i, j), a, by rw [hm_eq (i, j), Scheme.Hom.comp_apply, ha₁, hw₁]⟩

/-- Open-closed scissor decompositions are stable under arbitrary base change along a pair of
pullback squares. -/
theorem IsScissorDecomposition.of_isPullback {W' W Z' Z U' U : Scheme.{u}}
    {q : W' ⟶ W} {i : Z ⟶ W} {j : U ⟶ W} {i' : Z' ⟶ W'} {j' : U' ⟶ W'}
    {qZ : Z' ⟶ Z} {qU : U' ⟶ U} (hZ : IsPullback i' qZ q i) (hU : IsPullback j' qU q j)
    (hscis : IsScissorDecomposition i j) : IsScissorDecomposition i' j' := by
  have hri : Set.range i' = q ⁻¹' Set.range i := by
    ext x; refine ⟨fun ⟨z, hz⟩ ↦ ⟨qZ z, ?_⟩, fun ⟨z, hz⟩ ↦ ?_⟩
    · rw [← hz, ← Scheme.Hom.comp_apply, ← hZ.w, Scheme.Hom.comp_apply]
    · exact (Scheme.exists_preimage_of_isPullback hZ x z hz.symm).elim fun z' hz' ↦ ⟨z', hz'.1⟩
  have hrj : Set.range j' = q ⁻¹' Set.range j := by
    ext x; refine ⟨fun ⟨u, hu⟩ ↦ ⟨qU u, ?_⟩, fun ⟨u, hu⟩ ↦ ?_⟩
    · rw [← hu, ← Scheme.Hom.comp_apply, ← hU.w, Scheme.Hom.comp_apply]
    · exact (Scheme.exists_preimage_of_isPullback hU x u hu.symm).elim fun u' hu' ↦ ⟨u', hu'.1⟩
  refine ⟨MorphismProperty.of_isPullback hZ.flip hscis.isClosedImmersion,
    MorphismProperty.of_isPullback hU.flip hscis.isOpenImmersion, ?_, ?_⟩
  · rw [hri, hrj]; exact hscis.disjoint_range.preimage q
  · rw [hri, hrj, ← Set.preimage_union, hscis.range_union_eq_univ, Set.preimage_univ]

/-- A descending closed filtration of length `m` on a finite-type $S$-scheme `Y` with explicit
closed step immersions `closedStep j : closed j.succ ⟶ closed j.castSucc` and complementary open
strata `openStratum j : stratum j ⟶ closed j.castSucc`. -/
structure ClosedFiltration {S : Scheme.{u}} (m : ℕ) (Y : FiniteTypeOver S) where
  /-- Closed filtration pieces $Y \cong Y_0 \supseteq Y_1 \supseteq \cdots \supseteq Y_{m + 1}$.
  -/
  closed : Fin (m + 2) → FiniteTypeOver S
  /-- Open difference strata $Y_j^\circ = Y_j \setminus Y_{j + 1}$. -/
  stratum : Fin (m + 1) → FiniteTypeOver S
  /-- Identification of the top closed piece `closed 0` with `Y`. -/
  isoTop : closed 0 ≅ Y
  /-- Emptiness of the terminal closed piece `closed (Fin.last (m + 1))`. -/
  isEmptyLast : IsEmpty (closed (Fin.last (m + 1))).left
  /-- Closed step immersion `closed j.succ ⟶ closed j.castSucc`. -/
  closedStep : ∀ j : Fin (m + 1), closed j.succ ⟶ closed j.castSucc
  /-- Complementary open immersion `stratum j ⟶ closed j.castSucc`. -/
  openStratum : ∀ j : Fin (m + 1), stratum j ⟶ closed j.castSucc
  /-- Each step `(closedStep j, openStratum j)` is an open-closed scissor decomposition of
  `closed j.castSucc`. -/
  isScissor : ∀ j : Fin (m + 1),
    IsScissorDecomposition (closedStep j).left (openStratum j).left

section ClosedFiltrationOps
variable {m : ℕ} {Y : FiniteTypeOver S}

private noncomputable def closedToTopAux (C : ClosedFiltration m Y) :
    ∀ (n : ℕ) (hn : n < m + 2), C.closed ⟨n, hn⟩ ⟶ C.closed 0
  | 0, _ => 𝟙 (C.closed 0)
  | k + 1, hk => C.closedStep ⟨k, Nat.lt_of_lt_of_le (Nat.lt_succ_self k) (by omega)⟩ ≫
      closedToTopAux C k (Nat.lt_trans (Nat.lt_succ_self k) hk)

/-- The canonical closed immersion `C.closed k ⟶ Y` obtained by composing the step closed
immersions up to `C.closed 0 ≅ Y`. -/
noncomputable def ClosedFiltration.closedIncl (C : ClosedFiltration m Y)
    (k : Fin (m + 2)) : C.closed k ⟶ Y :=
  closedToTopAux C k.1 k.2 ≫ C.isoTop.hom

@[simp]
theorem ClosedFiltration.closedIncl_zero (C : ClosedFiltration m Y) :
    C.closedIncl 0 = C.isoTop.hom := by
  change closedToTopAux C 0 (Nat.zero_lt_succ _) ≫ C.isoTop.hom = _; simp [closedToTopAux]

@[simp]
theorem ClosedFiltration.closedIncl_succ (C : ClosedFiltration m Y) (j : Fin (m + 1)) :
    C.closedIncl j.succ = C.closedStep j ≫ C.closedIncl j.castSucc := by
  change closedToTopAux C (j.1 + 1) _ ≫ C.isoTop.hom =
    C.closedStep j ≫ closedToTopAux C j.1 _ ≫ C.isoTop.hom
  simp [closedToTopAux, Category.assoc]

/-- The canonical locally closed immersion `C.stratum j ⟶ Y` of the `j`-th stratum of `C`. -/
@[expose]
noncomputable def ClosedFiltration.stratumIncl (C : ClosedFiltration m Y)
    (j : Fin (m + 1)) : C.stratum j ⟶ Y :=
  C.openStratum j ≫ C.closedIncl j.castSucc

lemma ClosedFiltration.stratumIncl_def (C : ClosedFiltration m Y) (j : Fin (m + 1)) :
    C.stratumIncl j = C.openStratum j ≫ C.closedIncl j.castSucc := rfl

private lemma isClosedImmersion_closedToTopAux (C : ClosedFiltration m Y) :
    ∀ (n : ℕ) (hn : n < m + 2), IsClosedImmersion (closedToTopAux C n hn).left
  | 0, _ => by dsimp [closedToTopAux]; infer_instance
  | k + 1, hk => by
    dsimp [closedToTopAux]
    have := (C.isScissor ⟨k, Nat.lt_of_lt_of_le (Nat.lt_succ_self k) (by omega)⟩).isClosedImmersion
    have := isClosedImmersion_closedToTopAux C k (Nat.lt_trans (Nat.lt_succ_self k) hk)
    exact IsClosedImmersion.comp _ _

/-- Every inclusion `C.closedIncl k : C.closed k ⟶ Y` of a filtration piece is a closed
immersion. -/
theorem ClosedFiltration.isClosedImmersion_closedIncl (C : ClosedFiltration m Y)
    (k : Fin (m + 2)) : IsClosedImmersion (C.closedIncl k).left := by
  have := isClosedImmersion_closedToTopAux C k.1 k.2
  have : IsIso C.isoTop.hom.left :=
    ((MorphismProperty.Over.forget _ _ _).comp (Over.forget _)).map_isIso C.isoTop.hom
  exact IsClosedImmersion.comp _ _

/-- Every inclusion `C.stratumIncl j : C.stratum j ⟶ Y` of a filtration stratum is a locally
closed immersion. -/
theorem ClosedFiltration.isImmersion_stratumIncl (C : ClosedFiltration m Y)
    (j : Fin (m + 1)) : IsImmersion (C.stratumIncl j).left := by
  have := (C.isScissor j).isOpenImmersion; have := C.isClosedImmersion_closedIncl j.castSucc
  exact IsImmersion.comp (C.openStratum j).left (C.closedIncl j.castSucc).left

private lemma range_closedIncl_mono (C : ClosedFiltration m Y) {a b : Fin (m + 2)}
    (hab : a ≤ b) : Set.range (C.closedIncl b).left ⊆ Set.range (C.closedIncl a).left := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (Fin.le_iff_val_le_val.mp hab)
  induction d generalizing a b with
  | zero => obtain rfl : a = b := Fin.ext (by omega); exact Set.Subset.rfl
  | succ d ih =>
    have ha : a.1 + 1 < m + 2 := by have := b.2; omega
    let ja : Fin (m + 1) := ⟨a.1, Nat.lt_of_succ_lt_succ ha⟩
    have hstep : Set.range (C.closedIncl ⟨a.1 + 1, ha⟩).left ⊆
        Set.range (C.closedIncl a).left := by
      rintro y ⟨x, rfl⟩
      exact ⟨(C.closedStep ja).left x,
        (congrArg (fun h ↦ h.left x) (C.closedIncl_succ ja)).symm⟩
    exact (ih (Fin.le_iff_val_le_val.mpr (by dsimp; omega)) (by dsimp; omega)).trans hstep

private lemma range_closedIncl_subset_iUnion (C : ClosedFiltration m Y) :
    ∀ (d : ℕ) (k : Fin (m + 2)), m + 1 - k.1 = d →
      Set.range (C.closedIncl k).left ⊆ ⋃ j : Fin (m + 1), Set.range (C.stratumIncl j).left
  | 0, k, hk => by
    obtain rfl : k = Fin.last (m + 1) := Fin.ext (by have := k.2; simp; omega)
    exact fun y ⟨x, _⟩ ↦ False.elim (C.isEmptyLast.false x)
  | d + 1, k, hk => by
    let j : Fin (m + 1) := ⟨k.1, by omega⟩
    have ih := range_closedIncl_subset_iUnion C d j.succ (by dsimp [j]; omega)
    intro y ⟨x, hx⟩
    rcases ((C.isScissor j).range_union_eq_univ.symm ▸ Set.mem_univ x) with ⟨z, hz⟩ | ⟨u, hu⟩
    · refine ih ⟨z, ?_⟩
      have hsucc := congrArg (fun h ↦ h.left z) (C.closedIncl_succ j)
      change (C.closedIncl j.succ).left z = (C.closedIncl k).left ((C.closedStep j).left z) at hsucc
      rw [hsucc, hz, hx]
    · exact Set.mem_iUnion.mpr ⟨j, u, by rw [← hx, ← hu]; rfl⟩

/-- Every `ClosedFiltration` induces a genuine `IsLocallyClosedStratification` via its stratum
immersions `C.stratumIncl`. -/
theorem ClosedFiltration.isLocallyClosedStratification (C : ClosedFiltration m Y) :
    IsLocallyClosedStratification C.stratumIncl := by
  refine ⟨inferInstance, C.isImmersion_stratumIncl, fun i j hij ↦ ?_, ?_⟩
  · wlog hlt : i < j
    · exact (this C j i hij.symm (lt_of_le_of_ne (not_lt.mp hlt) hij.symm)).symm
    have := C.isClosedImmersion_closedIncl i.castSucc
    have hinj : Function.Injective (C.closedIncl i.castSucc).left :=
      (inferInstance : IsPreimmersion (C.closedIncl i.castSucc).left).isEmbedding.injective
    have hsub_j : Set.range (C.stratumIncl j).left ⊆
        Set.range ((C.closedStep i).left ≫ (C.closedIncl i.castSucc).left) := by
      have hsucc : (C.closedStep i).left ≫ (C.closedIncl i.castSucc).left =
          (C.closedIncl i.succ).left := (congrArg (·.left) (C.closedIncl_succ i)).symm
      rw [hsucc]; intro y ⟨u, hu⟩
      refine range_closedIncl_mono C
        (Fin.le_iff_val_le_val.mpr (by simp only [Fin.val_succ, Fin.val_castSucc]; omega))
        ⟨(C.openStratum j).left u, by simpa [ClosedFiltration.stratumIncl] using hu⟩
    rw [ClosedFiltration.stratumIncl]
    refine Disjoint.mono_right hsub_j (Set.disjoint_left.mpr fun y ⟨a, ha⟩ ⟨b, hb⟩ ↦ ?_)
    exact Set.disjoint_left.mp (C.isScissor i).disjoint_range
      ⟨b, hinj (by simpa [Scheme.Hom.comp_apply] using hb.trans ha.symm)⟩ ⟨a, rfl⟩
  · apply Set.eq_univ_of_univ_subset
    have h0 : Set.range (C.closedIncl 0).left = Set.univ := by
      rw [C.closedIncl_zero]
      have : IsIso C.isoTop.hom.left :=
        ((MorphismProperty.Over.forget _ _ _).comp (Over.forget _)).map_isIso C.isoTop.hom
      exact (Scheme.Hom.homeomorph C.isoTop.hom.left).surjective.range_eq
    rw [← h0]; exact range_closedIncl_subset_iUnion C (m + 1) 0 (by simp)
end ClosedFiltrationOps

/-- A descending closed filtration $X \cong X_0 \supseteq \cdots \supseteq X_{m + 1} = \varnothing$
whose consecutive steps are open-closed scissor decompositions with open strata `stratum j`. -/
@[expose]
def IsClosedFiltrationStratification {m : ℕ} (X : FiniteTypeOver S)
    (closed : Fin (m + 2) → FiniteTypeOver S)
    (stratum : Fin (m + 1) → FiniteTypeOver S) : Prop :=
  Nonempty (closed 0 ≅ X) ∧ IsEmpty (closed (Fin.last (m + 1))).left ∧
    ∀ j : Fin (m + 1), ∃ (i : closed j.succ ⟶ closed j.castSucc)
      (u : stratum j ⟶ closed j.castSucc), IsScissorDecomposition i.left u.left

private lemma telescope_closedFiltration {m : ℕ} (closed : Fin (m + 2) → FiniteTypeOver S)
    (stratum : Fin (m + 1) → FiniteTypeOver S)
    (hstep : ∀ j : Fin (m + 1), grothendieckClass (closed j.castSucc) =
      grothendieckClass (closed j.succ) + grothendieckClass (stratum j)) :
    grothendieckClass (closed 0) = grothendieckClass (closed (Fin.last (m + 1))) +
      ∑ j : Fin (m + 1), grothendieckClass (stratum j) := by
  induction m with | zero => simpa [Fin.sum_univ_one] using hstep 0 | succ m ih => ?_
  have h0 := hstep 0; rw [Fin.castSucc_zero] at h0
  have htail := ih (fun k ↦ closed k.succ) (fun k ↦ stratum k.succ) (fun j ↦ hstep j.succ)
  rw [Fin.succ_last] at htail; rw [Fin.sum_univ_succ, h0, htail]; ring

section CFS
variable {m : ℕ} {X : FiniteTypeOver S} {closed : Fin (m + 2) → FiniteTypeOver S}
  {stratum : Fin (m + 1) → FiniteTypeOver S}

@[grind =]
lemma isClosedFiltrationStratification_iff :
    IsClosedFiltrationStratification X closed stratum ↔
      Nonempty (closed 0 ≅ X) ∧ IsEmpty (closed (Fin.last (m + 1))).left ∧
        ∀ j : Fin (m + 1), ∃ (i : closed j.succ ⟶ closed j.castSucc)
          (u : stratum j ⟶ closed j.castSucc), IsScissorDecomposition i.left u.left := Iff.rfl

/-- Every bundled `ClosedFiltration` satisfies `IsClosedFiltrationStratification`. -/
theorem ClosedFiltration.isClosedFiltrationStratification {Y : FiniteTypeOver S}
    (C : ClosedFiltration m Y) : IsClosedFiltrationStratification Y C.closed C.stratum :=
  ⟨⟨C.isoTop⟩, C.isEmptyLast, fun j ↦ ⟨C.closedStep j, C.openStratum j, C.isScissor j⟩⟩

/-- Every `IsClosedFiltrationStratification` packages into a `ClosedFiltration`. -/
theorem IsClosedFiltrationStratification.exists_closedFiltration
    (h : IsClosedFiltrationStratification X closed stratum) :
    ∃ C : ClosedFiltration m X, C.closed = closed ∧ C.stratum = stratum := by
  rcases h with ⟨⟨e⟩, hempty, hstep⟩
  exact ⟨⟨closed, stratum, e, hempty, fun j ↦ (hstep j).choose,
    fun j ↦ (hstep j).choose_spec.choose, fun j ↦ (hstep j).choose_spec.choose_spec⟩, rfl, rfl⟩

/-- Every closed-filtration stratification telescopes into a Grothendieck sum decomposition. -/
theorem IsClosedFiltrationStratification.hasGrothendieckSum
    (h : IsClosedFiltrationStratification X closed stratum) : HasGrothendieckSum X stratum := by
  rcases h with ⟨⟨e⟩, hempty, hscis⟩
  rw [hasGrothendieckSum_iff, ← grothendieckClass_of_iso e,
    telescope_closedFiltration closed stratum fun j ↦
      let ⟨i, u, hiu⟩ := hscis j; grothendieckClass_eq_add_of_isScissorDecomposition i u hiu,
    grothendieckClass_of_isEmpty _ hempty, zero_add]

/-- Every bundled `ClosedFiltration` yields a Grothendieck sum decomposition of `Y`. -/
theorem ClosedFiltration.hasGrothendieckSum {Y : FiniteTypeOver S} (C : ClosedFiltration m Y) :
    HasGrothendieckSum Y C.stratum :=
  C.isClosedFiltrationStratification.hasGrothendieckSum

/-- Every closed-filtration stratification admits locally closed stratum immersions into `X`. -/
theorem IsClosedFiltrationStratification.exists_isLocallyClosedStratification
    (h : IsClosedFiltrationStratification X closed stratum) :
    ∃ emb : ∀ j : Fin (m + 1), stratum j ⟶ X, IsLocallyClosedStratification emb := by
  obtain ⟨C, _, hst⟩ := h.exists_closedFiltration
  cases hst; exact ⟨C.stratumIncl, C.isLocallyClosedStratification⟩
end CFS

private lemma isScissorDecomposition_of_isEmpty_left {E Z : Scheme.{u}} [IsEmpty E]
    (i : E ⟶ Z) {U : Scheme.{u}} (e : U ⟶ Z) [IsIso e] : IsScissorDecomposition i e :=
  ⟨inferInstance, inferInstance, Set.disjoint_left.mpr fun _ ⟨x, _⟩ _ ↦ ‹IsEmpty E›.false x,
    Set.eq_univ_of_univ_subset <| fun z _ ↦ Or.inr ((Scheme.Hom.homeomorph e).surjective z)⟩

/-- Any open-closed scissor decomposition $Z \hookrightarrow X \hookleftarrow U$ defines a
length-$1$ `ClosedFiltration` $X \supseteq Z \supseteq \varnothing$. -/
noncomputable def ClosedFiltration.ofScissorDecomposition {X Z U : FiniteTypeOver S}
    (i : Z ⟶ X) (j : U ⟶ X) (hscis : IsScissorDecomposition i.left j.left) :
    ClosedFiltration 1 X where
  closed := ![X, Z, FiniteTypeOver.empty S]
  stratum := ![U, Z]
  isoTop := Iso.refl X
  isEmptyLast := FiniteTypeOver.instIsEmptyLeftEmpty S
  closedStep k := match k with
    | ⟨0, _⟩ => i | ⟨1, _⟩ => MorphismProperty.Over.homMk (initial.to Z.left) (initial.hom_ext _ _)
  openStratum k := match k with | ⟨0, _⟩ => j | ⟨1, _⟩ => 𝟙 Z
  isScissor k := by
    fin_cases k <;>
      [exact hscis; exact isScissorDecomposition_of_isEmpty_left (initial.to Z.left) (𝟙 _)]

/-- Any open-closed scissor decomposition $Z \hookrightarrow X \hookleftarrow U$ defines a
length-$1$ closed-filtration stratification $X \supseteq Z \supseteq \varnothing$. -/
theorem isClosedFiltrationStratification_of_isScissorDecomposition {X Z U : FiniteTypeOver S}
    (i : Z ⟶ X) (j : U ⟶ X) (hscis : IsScissorDecomposition i.left j.left) :
    IsClosedFiltrationStratification X ![X, Z, FiniteTypeOver.empty S] ![U, Z] :=
  (ClosedFiltration.ofScissorDecomposition i j hscis).isClosedFiltrationStratification

private lemma isPullback_pullbackLift_right {B Z W X : Scheme.{u}}
    {f : X ⟶ W} {i : Z ⟶ W} {k : B ⟶ W} {m : B ⟶ Z} (hm : m ≫ i = k) :
    IsPullback (pullback.lift (pullback.fst f k) (pullback.snd f k ≫ m)
        (by rw [pullback.condition, Category.assoc, hm]))
      (pullback.snd f k) (pullback.snd f i) m := by
  refine IsPullback.of_right ?_ (by simp) (IsPullback.of_hasPullback f i)
  simpa [hm] using IsPullback.of_hasPullback f k

private noncomputable def closedFiltrationPullbackWith {X Y : FiniteTypeOver S} (f : X ⟶ Y)
    {m : ℕ} (C : ClosedFiltration m Y)
    (hqc : ∀ j : Fin (m + 1),
      QuasiCompact (pullback.fst f.left (C.stratumIncl j).left ≫ X.hom))
    (hlft : ∀ j : Fin (m + 1),
      LocallyOfFiniteType (pullback.fst f.left (C.stratumIncl j).left ≫ X.hom)) :
    ClosedFiltration m X where
  closed k :=
    have := C.isClosedImmersion_closedIncl k
    have : IsClosedImmersion (pullback.fst f.left (C.closedIncl k).left) := inferInstance
    FiniteTypeOver.mk' (pullback.fst f.left (C.closedIncl k).left ≫ X.hom)
  stratum j :=
    have := hqc j; have := hlft j
    FiniteTypeOver.mk' (pullback.fst f.left (C.stratumIncl j).left ≫ X.hom)
  isoTop :=
    have h0 : IsIso (C.closedIncl 0).left := by
      rw [C.closedIncl_zero]
      exact ((MorphismProperty.Over.forget _ _ _).comp (Over.forget _)).map_isIso C.isoTop.hom
    MorphismProperty.Over.isoMk (@asIso _ _ _ _ (pullback.fst f.left (C.closedIncl 0).left)
      (@pullback_fst_iso_of_right_iso _ _ _ _ _ f.left (C.closedIncl 0).left h0)) rfl
  isEmptyLast := ⟨fun x ↦ C.isEmptyLast.false
    (pullback.snd f.left (C.closedIncl (Fin.last (m + 1))).left x)⟩
  closedStep j :=
    let hsucc : (C.closedIncl j.succ).left =
        (C.closedStep j).left ≫ (C.closedIncl j.castSucc).left :=
      congrArg (·.left) (C.closedIncl_succ j)
    let φ := pullback.lift (pullback.fst f.left (C.closedIncl j.succ).left)
      (pullback.snd f.left (C.closedIncl j.succ).left ≫ (C.closedStep j).left)
      (by rw [pullback.condition, Category.assoc, ← hsucc])
    MorphismProperty.Over.homMk φ (by
      change φ ≫ (pullback.fst f.left (C.closedIncl j.castSucc).left ≫ X.hom) =
        pullback.fst f.left (C.closedIncl j.succ).left ≫ X.hom
      rw [← Category.assoc, pullback.lift_fst])
  openStratum j :=
    let hstr : (C.stratumIncl j).left = (C.openStratum j).left ≫ (C.closedIncl j.castSucc).left :=
      congrArg (·.left) (C.stratumIncl_def j)
    let φ := pullback.lift (pullback.fst f.left (C.stratumIncl j).left)
      (pullback.snd f.left (C.stratumIncl j).left ≫ (C.openStratum j).left)
      (by rw [pullback.condition, Category.assoc, ← hstr])
    MorphismProperty.Over.homMk φ (by
      change φ ≫ (pullback.fst f.left (C.closedIncl j.castSucc).left ≫ X.hom) =
        pullback.fst f.left (C.stratumIncl j).left ≫ X.hom
      rw [← Category.assoc, pullback.lift_fst])
  isScissor j := IsScissorDecomposition.of_isPullback
    (isPullback_pullbackLift_right (congrArg (·.left) (C.closedIncl_succ j)).symm)
    (isPullback_pullbackLift_right (congrArg (·.left) (C.stratumIncl_def j)).symm) (C.isScissor j)

/-- A morphism `f : X ⟶ Y` in `FiniteTypeOver S` is *piecewise trivial over `Y` with fiber `F`*
if `Y` admits a `ClosedFiltration` whose locally closed strata `C.stratumIncl j : C.stratum j ⟶ Y`
satisfy $X \times_Y \mathrm{stratum}(j) \cong \mathrm{stratum}(j) \times_S F$ over
`C.stratum j`. -/
@[expose]
def IsPiecewiseTrivialOver {X Y : FiniteTypeOver S} (f : X ⟶ Y) (F : FiniteTypeOver S) :
    Prop :=
  ∃ (m : ℕ) (C : ClosedFiltration m Y),
    ∀ j : Fin (m + 1),
      ∃ e : pullback f.left (C.stratumIncl j).left ≅
          (FiniteTypeOver.pullbackObj (C.stratum j) F).left,
        e.hom ≫ (FiniteTypeOver.pullbackFst (C.stratum j) F).left =
          pullback.snd f.left (C.stratumIncl j).left

@[grind =]
lemma isPiecewiseTrivialOver_iff {X Y : FiniteTypeOver S} {f : X ⟶ Y} {F : FiniteTypeOver S} :
    IsPiecewiseTrivialOver f F ↔
      ∃ (m : ℕ) (C : ClosedFiltration m Y),
        ∀ j : Fin (m + 1),
          ∃ e : pullback f.left (C.stratumIncl j).left ≅
              (FiniteTypeOver.pullbackObj (C.stratum j) F).left,
            e.hom ≫ (FiniteTypeOver.pullbackFst (C.stratum j) F).left =
              pullback.snd f.left (C.stratumIncl j).left := Iff.rfl

private noncomputable def closedFiltrationSingleton (Y : FiniteTypeOver S) :
    ClosedFiltration 0 Y where
  closed := ![Y, FiniteTypeOver.empty S]
  stratum _ := Y
  isoTop := Iso.refl Y
  isEmptyLast := FiniteTypeOver.instIsEmptyLeftEmpty S
  closedStep k := match k with
    | ⟨0, _⟩ => MorphismProperty.Over.homMk (initial.to Y.left) (initial.hom_ext _ _)
  openStratum k := match k with | ⟨0, _⟩ => 𝟙 Y
  isScissor k := by
    obtain rfl : k = 0 := Fin.eq_zero k
    exact isScissorDecomposition_of_isEmpty_left (initial.to Y.left) (𝟙 Y.left)

/-- The canonical projection $Y \times_S F \longrightarrow Y$ is piecewise trivial over $Y$ with
fiber $F$. -/
theorem isPiecewiseTrivialOver_pullbackFst (Y F : FiniteTypeOver S) :
    IsPiecewiseTrivialOver (FiniteTypeOver.pullbackFst Y F) F := by
  refine ⟨0, closedFiltrationSingleton Y, fun j ↦ ?_⟩
  obtain rfl : j = 0 := Fin.eq_zero j
  have hid : ((closedFiltrationSingleton Y).stratumIncl 0).left = 𝟙 Y.left := by
    simp [ClosedFiltration.stratumIncl_def, ClosedFiltration.closedIncl_zero,
      closedFiltrationSingleton]
  have hg : IsIso ((closedFiltrationSingleton Y).stratumIncl 0).left :=
    hid ▸ CategoryTheory.IsIso.id Y.left
  have hp : IsIso (pullback.fst (FiniteTypeOver.pullbackFst Y F).left
      ((closedFiltrationSingleton Y).stratumIncl 0).left) :=
    @pullback_fst_iso_of_right_iso _ _ _ _ _ _ _ hg
  refine ⟨@asIso _ _ _ _ _ hp, ?_⟩
  exact (congrArg (· ≫ (FiniteTypeOver.pullbackFst Y F).left) (asIso_hom _)).trans
    (pullback.condition.trans ((congrArg (fun (k : Y.left ⟶ Y.left) ↦
      pullback.snd (FiniteTypeOver.pullbackFst Y F).left
        ((closedFiltrationSingleton Y).stratumIncl 0).left ≫ k) hid).trans (Category.comp_id _)))

private noncomputable def schemeIsoOfOverIso {A B : FiniteTypeOver S} (e : A ≅ B) :
    A.left ≅ B.left :=
  ⟨e.hom.left, e.inv.left, congrArg (·.left) e.hom_inv_id, congrArg (·.left) e.inv_hom_id⟩

/-- Post-isomorphism invariance of `IsPiecewiseTrivialOver` on the source. -/
theorem IsPiecewiseTrivialOver.comp_iso_left {X' X Y : FiniteTypeOver S} (e : X' ≅ X)
    {f : X ⟶ Y} {F : FiniteTypeOver S} (h : IsPiecewiseTrivialOver f F) :
    IsPiecewiseTrivialOver (e.hom ≫ f) F := by
  obtain ⟨m, C, htriv⟩ := h; refine ⟨m, C, fun j ↦ ?_⟩; obtain ⟨ej, hej⟩ := htriv j
  let eL := schemeIsoOfOverIso e
  let epb : pullback (e.hom ≫ f).left (C.stratumIncl j).left ≅
      pullback f.left (C.stratumIncl j).left :=
    { hom := pullback.lift (pullback.fst _ _ ≫ eL.hom) (pullback.snd _ _)
        (by rw [Category.assoc]; exact pullback.condition)
      inv := pullback.lift (pullback.fst _ _ ≫ eL.inv) (pullback.snd _ _) (by
        change (pullback.fst _ _ ≫ eL.inv) ≫ eL.hom ≫ f.left = _
        rw [Category.assoc, ← Category.assoc eL.inv, eL.inv_hom_id, Category.id_comp,
          pullback.condition])
      hom_inv_id := by apply pullback.hom_ext <;> simp only [Category.assoc, pullback.lift_fst,
        pullback.lift_fst_assoc, pullback.lift_snd, Iso.hom_inv_id, Category.comp_id,
        Category.id_comp]
      inv_hom_id := by apply pullback.hom_ext <;> simp only [Category.assoc, pullback.lift_fst,
        pullback.lift_fst_assoc, pullback.lift_snd, Iso.inv_hom_id, Category.comp_id,
        Category.id_comp] }
  exact ⟨epb ≪≫ ej, by rw [Iso.trans_hom, Category.assoc, hej]; exact pullback.lift_snd _ _ _⟩

/-- Two-stratum piecewise-triviality criterion along an open-closed scissor decomposition
$Z \hookrightarrow Y \hookleftarrow U$ of the base. -/
theorem IsPiecewiseTrivialOver.of_isScissorDecomposition {X Y Z U F : FiniteTypeOver S}
    (f : X ⟶ Y) (i : Z ⟶ Y) (j : U ⟶ Y) (hscis : IsScissorDecomposition i.left j.left)
    (hZ : ∃ eZ : pullback f.left i.left ≅ (FiniteTypeOver.pullbackObj Z F).left,
      eZ.hom ≫ (FiniteTypeOver.pullbackFst Z F).left = pullback.snd f.left i.left)
    (hU : ∃ eU : pullback f.left j.left ≅ (FiniteTypeOver.pullbackObj U F).left,
      eU.hom ≫ (FiniteTypeOver.pullbackFst U F).left = pullback.snd f.left j.left) :
    IsPiecewiseTrivialOver f F := by
  let C := ClosedFiltration.ofScissorDecomposition i j hscis
  refine ⟨1, C, fun k ↦ ?_⟩
  have hmk {m : C.stratum k ⟶ Y} (hm : (C.stratumIncl k).left = m.left)
      (h : ∃ e : pullback f.left m.left ≅ (FiniteTypeOver.pullbackObj (C.stratum k) F).left,
        e.hom ≫ (FiniteTypeOver.pullbackFst (C.stratum k) F).left = pullback.snd f.left m.left) :
      ∃ e : pullback f.left (C.stratumIncl k).left ≅
          (FiniteTypeOver.pullbackObj (C.stratum k) F).left,
        e.hom ≫ (FiniteTypeOver.pullbackFst (C.stratum k) F).left =
          pullback.snd f.left (C.stratumIncl k).left := by
    obtain ⟨e, he⟩ := h
    exact ⟨pullback.congrHom rfl hm ≪≫ e, by rw [Iso.trans_hom, Category.assoc, he]; simp⟩
  fin_cases k
  · exact hmk (by simp [C, ClosedFiltration.stratumIncl_def, ClosedFiltration.closedIncl_zero,
      ClosedFiltration.ofScissorDecomposition]) hU
  · exact hmk (by simp [C, ClosedFiltration.stratumIncl_def, ClosedFiltration.closedIncl,
      closedToTopAux, ClosedFiltration.ofScissorDecomposition]) hZ

/-- Fiber-product multiplicativity in `GrothendieckRing S` for piecewise-trivial fibrations
$f : X \longrightarrow Y$ with fiber $F$. -/
theorem IsPiecewiseTrivialOver.grothendieckClass_eq_mul {X Y : FiniteTypeOver S} {f : X ⟶ Y}
    {F : FiniteTypeOver S} (h : IsPiecewiseTrivialOver f F) :
    grothendieckClass X = grothendieckClass Y * grothendieckClass F := by
  obtain ⟨m, C, htriv⟩ := h
  have hhom (j : Fin (m + 1)) (ej : pullback f.left (C.stratumIncl j).left ≅
      (FiniteTypeOver.pullbackObj (C.stratum j) F).left)
      (hej : ej.hom ≫ (FiniteTypeOver.pullbackFst (C.stratum j) F).left =
        pullback.snd f.left (C.stratumIncl j).left) :
      pullback.fst f.left (C.stratumIncl j).left ≫ X.hom =
        ej.hom ≫ (FiniteTypeOver.pullbackObj (C.stratum j) F).hom := by
    rw [← MorphismProperty.Over.w f, ← Category.assoc, pullback.condition, Category.assoc,
      MorphismProperty.Over.w, ← hej, Category.assoc]; rfl
  have hqc (j : Fin (m + 1)) :
      QuasiCompact (pullback.fst f.left (C.stratumIncl j).left ≫ X.hom) :=
    (htriv j).elim fun ej hej ↦ hhom j ej hej ▸ quasiCompact_comp _ _
  have hlft (j : Fin (m + 1)) :
      LocallyOfFiniteType (pullback.fst f.left (C.stratumIncl j).left ≫ X.hom) :=
    (htriv j).elim fun ej hej ↦ hhom j ej hej ▸ locallyOfFiniteType_comp _ _
  let CX := closedFiltrationPullbackWith f C hqc hlft
  rw [CX.hasGrothendieckSum, C.hasGrothendieckSum]
  refine (Finset.sum_congr rfl fun j _ ↦ ?_).trans
    (Finset.sum_mul Finset.univ (fun j ↦ grothendieckClass (C.stratum j))
      (grothendieckClass F)).symm
  obtain ⟨ej, hej⟩ := htriv j
  rw [grothendieckClass_of_iso (MorphismProperty.Over.isoMk ej (hhom j ej hej).symm :
    CX.stratum j ≅ FiniteTypeOver.pullbackObj (C.stratum j) F), grothendieckClass_pullbackObj]

/-- Any motivic invariant $\mu : \mathrm{FiniteTypeOver}\,S \to R$ is multiplicative on
piecewise-trivial fibrations $f : X \longrightarrow Y$ with fiber $F$. -/
theorem IsPiecewiseTrivialOver.isMotivicInvariant_eq_mul {R : Type*} [CommRing R]
    {X Y : FiniteTypeOver S} {f : X ⟶ Y} {F : FiniteTypeOver S}
    (h : IsPiecewiseTrivialOver f F) {μ : FiniteTypeOver S → R} (hμ : IsMotivicInvariant μ) :
    μ X = μ Y * μ F := by
  have hH := congrArg ((grothendieckRingLiftEquiv S R).symm ⟨μ, hμ⟩) h.grothendieckClass_eq_mul
  simpa only [map_mul, grothendieckRingLiftEquiv_symm_apply_grothendieckClass] using hH

/-- Motivic fiber multiplicativity for open subfibrations of piecewise-trivial fibrations:
$[U] = [Y] \cdot [F_U]$ in `GrothendieckRing S`. -/
theorem grothendieckClass_open_eq_mul_of_piecewiseTrivial
    {X Z U Y FX FZ FU : FiniteTypeOver S}
    (i : Z ⟶ X) (j : U ⟶ X) (hscis : IsScissorDecomposition i.left j.left)
    (iF : FZ ⟶ FX) (jF : FU ⟶ FX) (hscisF : IsScissorDecomposition iF.left jF.left)
    (fX : X ⟶ Y) (fZ : Z ⟶ Y)
    (hX : IsPiecewiseTrivialOver fX FX) (hZ : IsPiecewiseTrivialOver fZ FZ) :
    grothendieckClass U = grothendieckClass Y * grothendieckClass FU := by
  rw [eq_sub_of_add_eq' (grothendieckClass_eq_add_of_isScissorDecomposition i j hscis).symm,
    eq_sub_of_add_eq' (grothendieckClass_eq_add_of_isScissorDecomposition iF jF hscisF).symm,
    hX.grothendieckClass_eq_mul, hZ.grothendieckClass_eq_mul, mul_sub]
end Stratifications

/-! ### Universal and Realized Stratified Motivic Polynomials -/

section StratifiedPolynomial
variable {S : Scheme.{u}} {A : Type*} [Semiring A] {ι : Type*} [Fintype ι]

/-- Universal stratified Grothendieck polynomial
$\sum_{i \in \iota} [X_i]\, y^{d(i)} \in K_0(\mathrm{Var}_S)[y]$. -/
@[expose]
noncomputable def stratifiedGrothendieckPoly
    (strata : ι → FiniteTypeOver S) (depth : ι → ℕ) : (GrothendieckRing S)[X] :=
  ∑ i : ι, Polynomial.C (grothendieckClass (strata i)) * Polynomial.X ^ depth i

lemma stratifiedGrothendieckPoly_def (strata : ι → FiniteTypeOver S) (depth : ι → ℕ) :
    stratifiedGrothendieckPoly strata depth =
      ∑ i : ι, Polynomial.C (grothendieckClass (strata i)) * Polynomial.X ^ depth i := rfl

/-- Realized stratified motivic polynomial
$\mathbb{F}_X(y) = \sum_{i \in \iota} H([X_i])\, y^{d(i)} \in A[y]$. -/
@[expose]
noncomputable def stratifiedMotivicPoly (H : GrothendieckRing S →+* A)
    (strata : ι → FiniteTypeOver S) (depth : ι → ℕ) : A[X] :=
  (stratifiedGrothendieckPoly strata depth).map H

lemma stratifiedMotivicPoly_def (H : GrothendieckRing S →+* A)
    (strata : ι → FiniteTypeOver S) (depth : ι → ℕ) :
    stratifiedMotivicPoly H strata depth = (stratifiedGrothendieckPoly strata depth).map H := rfl

section PolyAPI
variable (H : GrothendieckRing S →+* A) (strata : ι → FiniteTypeOver S) (depth : ι → ℕ)

/-- Explicit finite-sum expansion of `stratifiedMotivicPoly`. -/
theorem stratifiedMotivicPoly_eq_sum :
    stratifiedMotivicPoly H strata depth =
      ∑ i : ι, Polynomial.C (H (grothendieckClass (strata i))) * Polynomial.X ^ depth i := by
  rw [stratifiedMotivicPoly_def, stratifiedGrothendieckPoly_def, Polynomial.map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by simp [Polynomial.map_mul, Polynomial.map_pow]

@[simp, grind =]
theorem stratifiedMotivicPoly_id :
    stratifiedMotivicPoly (RingHom.id (GrothendieckRing S)) strata depth =
      stratifiedGrothendieckPoly strata depth := Polynomial.map_id

/-- Functoriality of `stratifiedMotivicPoly` along $\varphi : A \to B$. -/
theorem stratifiedMotivicPoly_map {B : Type*} [Semiring B] (φ : A →+* B) :
    (stratifiedMotivicPoly H strata depth).map φ =
      stratifiedMotivicPoly (φ.comp H) strata depth := Polynomial.map_map _ _ _

/-- The $k$-th coefficient of `stratifiedMotivicPoly` sums $H([X_i])$ over depth-$k$ strata. -/
@[simp, grind =]
theorem coeff_stratifiedMotivicPoly (k : ℕ) :
    (stratifiedMotivicPoly H strata depth).coeff k =
      ∑ i ∈ Finset.univ.filter (fun i : ι ↦ depth i = k), H (grothendieckClass (strata i)) := by
  rw [stratifiedMotivicPoly_eq_sum, ← Polynomial.lcoeff_apply, map_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow]
  by_cases h : k = depth i <;> simp [h, Ne.symm]

@[simp, grind =]
theorem eval_one_stratifiedMotivicPoly :
    (stratifiedMotivicPoly H strata depth).eval 1 = ∑ i : ι, H (grothendieckClass (strata i)) := by
  rw [stratifiedMotivicPoly_eq_sum]
  induction (Finset.univ : Finset ι) using Finset.cons_induction with
  | empty => simp | cons _ _ _ ih => simp [Finset.sum_cons, ih]

/-- Evaluating `stratifiedMotivicPoly` at $0$ sums $H([X_i])$ over all depth-$0$ strata. -/
@[simp, grind =]
theorem eval_zero_stratifiedMotivicPoly :
    (stratifiedMotivicPoly H strata depth).eval 0 =
      ∑ i ∈ Finset.univ.filter (fun i : ι ↦ depth i = 0), H (grothendieckClass (strata i)) := by
  rw [← Polynomial.coeff_zero_eq_eval_zero, coeff_stratifiedMotivicPoly]

/-- Reindexing invariance of `stratifiedMotivicPoly` along `e : ι' ≃ ι`. -/
theorem stratifiedMotivicPoly_comp_equiv {ι' : Type*} [Fintype ι'] (e : ι' ≃ ι) :
    stratifiedMotivicPoly H (strata ∘ e) (depth ∘ e) = stratifiedMotivicPoly H strata depth :=
  congrArg (Polynomial.map H) <| Equiv.sum_comp e fun i ↦
    Polynomial.C (grothendieckClass (strata i)) * Polynomial.X ^ depth i
end PolyAPI

/-- Coefficient formula for a `Fin (m + 1)`-indexed stratification weighted by `Fin.val`. -/
theorem coeff_stratifiedMotivicPoly_fin {m : ℕ} (H : GrothendieckRing S →+* A)
    (strata : Fin (m + 1) → FiniteTypeOver S) (k : ℕ) :
    (stratifiedMotivicPoly H strata Fin.val).coeff k =
      if hk : k < m + 1 then H (grothendieckClass (strata ⟨k, hk⟩)) else 0 := by
  rw [coeff_stratifiedMotivicPoly]; split_ifs with hk
  · rw [show Finset.univ.filter (fun i : Fin (m + 1) ↦ i.1 = k) = {⟨k, hk⟩} by
      ext i; simp [Fin.ext_iff], Finset.sum_singleton]
  · exact Finset.sum_eq_zero fun i hi ↦ absurd (by simp at hi; omega) hk

/-- Evaluating `stratifiedMotivicPoly H` at $1$ on a Grothendieck sum decomposition gives
$H([X])$. -/
theorem HasGrothendieckSum.eval_one_stratifiedMotivicPoly {X : FiniteTypeOver S}
    {strata : ι → FiniteTypeOver S} (h : HasGrothendieckSum X strata)
    (H : GrothendieckRing S →+* A) (depth : ι → ℕ) :
    (stratifiedMotivicPoly H strata depth).eval 1 = H (grothendieckClass X) := by
  rw [PaperLib.AlgebraicGeometry.eval_one_stratifiedMotivicPoly, h, map_sum]

/-- Product multiplicativity of `stratifiedMotivicPoly` under fiber products with additive
depths. -/
theorem stratifiedMotivicPoly_pullbackObj {κ : Type*} [Fintype κ] (H : GrothendieckRing S →+* A)
    (strata₁ : ι → FiniteTypeOver S) (depth₁ : ι → ℕ)
    (strata₂ : κ → FiniteTypeOver S) (depth₂ : κ → ℕ) :
    stratifiedMotivicPoly H
        (fun p : ι × κ ↦ FiniteTypeOver.pullbackObj (strata₁ p.1) (strata₂ p.2))
        (fun p ↦ depth₁ p.1 + depth₂ p.2) =
      stratifiedMotivicPoly H strata₁ depth₁ * stratifiedMotivicPoly H strata₂ depth₂ := by
  simp only [stratifiedMotivicPoly_def, ← Polynomial.map_mul]; congr 1
  simp only [stratifiedGrothendieckPoly_def, Finset.sum_mul_sum, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
    rw [grothendieckClass_pullbackObj, map_mul, pow_add]; ring

/-- Compatibility of `stratifiedMotivicPoly` with `grothendieckRingLiftEquiv`. -/
theorem stratifiedMotivicPoly_liftEquiv_symm {R : Type*} [CommRing R]
    (μ : {μ : FiniteTypeOver S → R // IsMotivicInvariant μ})
    (strata : ι → FiniteTypeOver S) (depth : ι → ℕ) :
    stratifiedMotivicPoly ((grothendieckRingLiftEquiv S R).symm μ) strata depth =
      ∑ i : ι, Polynomial.C (μ.1 (strata i)) * Polynomial.X ^ depth i := by
  simp [stratifiedMotivicPoly_eq_sum]
end StratifiedPolynomial

/-! ### Affine Echelon Differential Operators, Solid Echelon Steps, and Echelon Towers -/

section AffineEchelonOperator
variable {A : Type*} [CommSemiring A]

/-- First-order $A$-linear differential operator
$P \mapsto (a_0 + b_0 X) P + (a_1 X + b_1 X^2) \partial P$ on $A[X]$ for affine-linear weights
$\alpha(k) = a_0 + a_1 k$ and $\beta(k) = b_0 + b_1 k$. -/
@[expose]
noncomputable def affineEchelonOp (a₀ a₁ b₀ b₁ : A) : A[X] →ₗ[A] A[X] where
  toFun P := (Polynomial.C a₀ + Polynomial.C b₀ * Polynomial.X) * P +
    (Polynomial.C a₁ * Polynomial.X + Polynomial.C b₁ * Polynomial.X ^ 2) * Polynomial.derivative P
  map_add' P Q := by rw [map_add]; ring
  map_smul' c P := by
    simp only [RingHom.id_apply, smul_eq_C_mul, Polynomial.derivative_C_mul]; ring

section OpAPI
variable (a₀ a₁ b₀ b₁ : A) (P : A[X])

@[simp, grind =]
lemma affineEchelonOp_apply : affineEchelonOp a₀ a₁ b₀ b₁ P =
    (Polynomial.C a₀ + Polynomial.C b₀ * Polynomial.X) * P +
      (Polynomial.C a₁ * Polynomial.X + Polynomial.C b₁ * Polynomial.X ^ 2) *
        Polynomial.derivative P := rfl

/-- Constant coefficient of `affineEchelonOp a₀ a₁ b₀ b₁ P`. -/
@[grind =]
theorem coeff_affineEchelonOp_zero :
    (affineEchelonOp a₀ a₁ b₀ b₁ P).coeff 0 = a₀ * P.coeff 0 := by
  rw [affineEchelonOp_apply, add_mul, add_mul]; simp [mul_assoc, sq]

/-- Positive-degree coefficient formula for `affineEchelonOp a₀ a₁ b₀ b₁ P`. -/
@[grind =]
theorem coeff_affineEchelonOp_succ (k : ℕ) :
    (affineEchelonOp a₀ a₁ b₀ b₁ P).coeff (k + 1) =
      (a₀ + a₁ * ((k + 1 : ℕ) : A)) * P.coeff (k + 1) + (b₀ + b₁ * (k : A)) * P.coeff k := by
  rw [affineEchelonOp_apply, add_mul, add_mul, Polynomial.coeff_add, Polynomial.coeff_add,
    Polynomial.coeff_add, mul_assoc, mul_assoc, mul_assoc, Polynomial.coeff_C_mul,
    Polynomial.coeff_C_mul, Polynomial.coeff_C_mul, Polynomial.coeff_C_mul, Polynomial.coeff_X_mul,
    Polynomial.coeff_X_mul, Polynomial.coeff_derivative]
  cases k with
  | zero => rw [Polynomial.coeff_X_pow_mul']; simp; ring
  | succ k' => rw [Polynomial.coeff_X_pow_mul, Polynomial.coeff_derivative]; push_cast; ring

/-- Exact coefficientwise characterization of $P_1 = \mathcal{D}_{a_0, a_1, b_0, b_1}(P_0)$. -/
theorem eq_affineEchelonOp_iff (P₁ : A[X]) :
    P₁ = affineEchelonOp a₀ a₁ b₀ b₁ P ↔
      P₁.coeff 0 = a₀ * P.coeff 0 ∧ ∀ k : ℕ, P₁.coeff (k + 1) =
        (a₀ + a₁ * ((k + 1 : ℕ) : A)) * P.coeff (k + 1) + (b₀ + b₁ * (k : A)) * P.coeff k := by
  refine ⟨fun h ↦ h ▸ ⟨coeff_affineEchelonOp_zero _ _ _ _ _,
    coeff_affineEchelonOp_succ _ _ _ _ _⟩, fun ⟨h0, hs⟩ ↦ ?_⟩
  ext k; cases k with | zero => rw [h0, coeff_affineEchelonOp_zero] | succ k => ?_
  rw [hs k, coeff_affineEchelonOp_succ]
end OpAPI

/-- Shifted-variable transformation law $X \cdot \mathcal{D}_{a_0, a_1, b_0, b_1}(P) =
\mathcal{D}_{a_0 - a_1, a_1, b_0 - b_1, b_1}(X \cdot P)$. -/
theorem mul_X_affineEchelonOp {R : Type*} [CommRing R] (a₀ a₁ b₀ b₁ : R) (P : R[X]) :
    Polynomial.X * affineEchelonOp a₀ a₁ b₀ b₁ P =
      affineEchelonOp (a₀ - a₁) a₁ (b₀ - b₁) b₁ (Polynomial.X * P) := by
  simp only [affineEchelonOp_apply, Polynomial.derivative_mul, Polynomial.derivative_X, one_mul,
    map_sub]; ring

section SeqAPI
variable (a₀ a₁ b₀ b₁ : ℕ → A) (n₀ : ℕ) (P₀ : A[X])

/-- Polynomial sequence generated from `P₀` at `n₀` by iterating `affineEchelonOp`. -/
@[expose]
noncomputable def affineEchelonSeq : ℕ → A[X] :=
  fun n ↦ Nat.rec P₀ (fun m ih ↦ affineEchelonOp (a₀ (n₀ + m)) (a₁ (n₀ + m))
    (b₀ (n₀ + m)) (b₁ (n₀ + m)) ih) (n - n₀)

lemma affineEchelonSeq_def (n : ℕ) :
    affineEchelonSeq a₀ a₁ b₀ b₁ n₀ P₀ n = Nat.rec P₀ (fun m ih ↦
      affineEchelonOp (a₀ (n₀ + m)) (a₁ (n₀ + m)) (b₀ (n₀ + m)) (b₁ (n₀ + m)) ih) (n - n₀) := rfl

@[simp, grind =]
theorem affineEchelonSeq_base : affineEchelonSeq a₀ a₁ b₀ b₁ n₀ P₀ n₀ = P₀ := by
  rw [affineEchelonSeq_def, Nat.sub_self]; rfl

/-- Recurrence step for `affineEchelonSeq` at every $n \ge n_0$. -/
theorem affineEchelonSeq_succ {n : ℕ} (hn : n₀ ≤ n) :
    affineEchelonSeq a₀ a₁ b₀ b₁ n₀ P₀ (n + 1) =
      affineEchelonOp (a₀ n) (a₁ n) (b₀ n) (b₁ n) (affineEchelonSeq a₀ a₁ b₀ b₁ n₀ P₀ n) := by
  rw [affineEchelonSeq_def, affineEchelonSeq_def, Nat.succ_sub hn]; simp only [Nat.add_sub_of_le hn]

/-- Uniqueness for affine echelon recurrences from initial value at $n_0$. -/
theorem eq_of_affineEchelonOp_recurrence {P Q : ℕ → A[X]} (h0 : P n₀ = Q n₀)
    (hP : ∀ n, n₀ ≤ n → P (n + 1) = affineEchelonOp (a₀ n) (a₁ n) (b₀ n) (b₁ n) (P n))
    (hQ : ∀ n, n₀ ≤ n → Q (n + 1) = affineEchelonOp (a₀ n) (a₁ n) (b₀ n) (b₁ n) (Q n))
    {n : ℕ} (hn : n₀ ≤ n) : P n = Q n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn; clear hn
  induction m with | zero => simpa using h0 | succ m ih => ?_
  rw [← add_assoc, hP _ (Nat.le_add_right n₀ m), hQ _ (Nat.le_add_right n₀ m), ih]
end SeqAPI
end AffineEchelonOperator

section SolidEchelonStep
variable {S : Scheme.{u}} {A : Type*} [Semiring A] {ι₀ ι₁ : Type*} [Fintype ι₀] [Fintype ι₁]

/-- A transition `(strata₀, depth₀) → (strata₁, depth₁)` is a *solid echelon step* under $H$
with weights $\alpha, \beta$ if $c_1(0) = \alpha(0) c_0(0)$ and
$c_1(k + 1) = \alpha(k + 1) c_0(k + 1) + \beta(k) c_0(k)$ for all $k \in \mathbb{N}$. -/
@[expose]
def IsSolidEchelonStep (H : GrothendieckRing S →+* A)
    (strata₀ : ι₀ → FiniteTypeOver S) (depth₀ : ι₀ → ℕ)
    (strata₁ : ι₁ → FiniteTypeOver S) (depth₁ : ι₁ → ℕ) (α β : ℕ → A) : Prop :=
  (stratifiedMotivicPoly H strata₁ depth₁).coeff 0 =
      α 0 * (stratifiedMotivicPoly H strata₀ depth₀).coeff 0 ∧
    ∀ k : ℕ, (stratifiedMotivicPoly H strata₁ depth₁).coeff (k + 1) =
      α (k + 1) * (stratifiedMotivicPoly H strata₀ depth₀).coeff (k + 1) +
        β k * (stratifiedMotivicPoly H strata₀ depth₀).coeff k

section StepAPI
variable {H : GrothendieckRing S →+* A}
variable {strata₀ : ι₀ → FiniteTypeOver S} {depth₀ : ι₀ → ℕ}
variable {strata₁ : ι₁ → FiniteTypeOver S} {depth₁ : ι₁ → ℕ} {α β : ℕ → A}

@[grind =]
lemma isSolidEchelonStep_iff :
    IsSolidEchelonStep H strata₀ depth₀ strata₁ depth₁ α β ↔
      (stratifiedMotivicPoly H strata₁ depth₁).coeff 0 =
          α 0 * (stratifiedMotivicPoly H strata₀ depth₀).coeff 0 ∧
        ∀ k : ℕ, (stratifiedMotivicPoly H strata₁ depth₁).coeff (k + 1) =
          α (k + 1) * (stratifiedMotivicPoly H strata₀ depth₀).coeff (k + 1) +
            β k * (stratifiedMotivicPoly H strata₀ depth₀).coeff k := Iff.rfl

/-- Explicit depth-slice sum characterization of `IsSolidEchelonStep`. -/
theorem isSolidEchelonStep_iff_sum :
    IsSolidEchelonStep H strata₀ depth₀ strata₁ depth₁ α β ↔
      (∑ i ∈ Finset.univ.filter (fun i : ι₁ ↦ depth₁ i = 0), H (grothendieckClass (strata₁ i))) =
        α 0 * (∑ j ∈ Finset.univ.filter (fun j : ι₀ ↦ depth₀ j = 0),
          H (grothendieckClass (strata₀ j))) ∧
      ∀ k : ℕ, (∑ i ∈ Finset.univ.filter (fun i : ι₁ ↦ depth₁ i = k + 1),
          H (grothendieckClass (strata₁ i))) =
        α (k + 1) * (∑ j ∈ Finset.univ.filter (fun j : ι₀ ↦ depth₀ j = k + 1),
          H (grothendieckClass (strata₀ j))) +
        β k * (∑ j ∈ Finset.univ.filter (fun j : ι₀ ↦ depth₀ j = k),
          H (grothendieckClass (strata₀ j))) := by
  simp only [isSolidEchelonStep_iff, coeff_stratifiedMotivicPoly]

/-- Functoriality of `IsSolidEchelonStep` along a ring homomorphism $\varphi : A \to B$. -/
theorem IsSolidEchelonStep.map {B : Type*} [Semiring B]
    (h : IsSolidEchelonStep H strata₀ depth₀ strata₁ depth₁ α β) (φ : A →+* B) :
    IsSolidEchelonStep (φ.comp H) strata₀ depth₀ strata₁ depth₁ (φ ∘ α) (φ ∘ β) :=
  ⟨by simpa only [← stratifiedMotivicPoly_map H _ _ φ, Polynomial.coeff_map, map_mul,
      Function.comp_apply] using congrArg φ h.1,
    fun k ↦ by simpa only [← stratifiedMotivicPoly_map H _ _ φ, Polynomial.coeff_map, map_add,
      map_mul, Function.comp_apply] using congrArg φ (h.2 k)⟩

/-- General polynomial identity for a solid echelon step with arbitrary weights $\alpha, \beta$. -/
theorem stratifiedMotivicPoly_eq_sum_of_isSolidEchelonStep
    (h : IsSolidEchelonStep H strata₀ depth₀ strata₁ depth₁ α β) :
    stratifiedMotivicPoly H strata₁ depth₁ =
      ∑ k ∈ (stratifiedMotivicPoly H strata₀ depth₀).support,
        (Polynomial.C (α k) + Polynomial.C (β k) * Polynomial.X) *
          Polynomial.C ((stratifiedMotivicPoly H strata₀ depth₀).coeff k) * Polynomial.X ^ k := by
  set P₀ := stratifiedMotivicPoly H strata₀ depth₀
  ext d; symm; rw [← Polynomial.lcoeff_apply, map_sum]
  have hsum (f : ℕ → A) (m : ℕ) :
      (∑ k ∈ P₀.support, if m = k then f k * P₀.coeff k else 0) = f m * P₀.coeff m := by
    rw [Finset.sum_ite_eq]; split_ifs with hm <;>
      [rfl; rw [Polynomial.notMem_support_iff.mp hm, mul_zero]]
  have hterm (k : ℕ) : Polynomial.lcoeff A d ((Polynomial.C (α k) + Polynomial.C (β k) *
      Polynomial.X) * Polynomial.C (P₀.coeff k) * Polynomial.X ^ k) =
      (if d = k then α k * P₀.coeff k else 0) + (if d = k + 1 then β k * P₀.coeff k else 0) := by
    rw [Polynomial.lcoeff_apply, show (Polynomial.C (α k) + Polynomial.C (β k) * Polynomial.X) *
      Polynomial.C (P₀.coeff k) * Polynomial.X ^ k = Polynomial.C (α k * P₀.coeff k) *
      Polynomial.X ^ k + Polynomial.C (β k * P₀.coeff k) * Polynomial.X ^ (k + 1) by
        simp only [add_mul, map_mul, pow_succ', mul_assoc, Polynomial.X_mul_C],
      Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_mul_X_pow]
  simp_rw [hterm, Finset.sum_add_distrib]
  cases d with
  | zero => rw [hsum α 0, Finset.sum_eq_zero (fun _ _ ↦ by simp), add_zero, h.1]
  | succ m =>
    rw [hsum α (m + 1), show (∑ k ∈ P₀.support, if m + 1 = k + 1 then β k * P₀.coeff k else 0) =
      β m * P₀.coeff m from by simpa only [Nat.succ.injEq] using hsum β m, h.2 m]

/-- A solid echelon step increases polynomial degree by at most $1$ (unconditionally). -/
theorem IsSolidEchelonStep.degree_le
    (h : IsSolidEchelonStep H strata₀ depth₀ strata₁ depth₁ α β) :
    (stratifiedMotivicPoly H strata₁ depth₁).degree ≤
      (stratifiedMotivicPoly H strata₀ depth₀).degree + 1 := by
  rcases h with ⟨h0, hsucc⟩
  set P₀ := stratifiedMotivicPoly H strata₀ depth₀
  set P₁ := stratifiedMotivicPoly H strata₁ depth₁
  rcases eq_or_ne P₀ 0 with hP0 | hP0
  · have hP1 : P₁ = 0 := by ext k; cases k <;> simp [h0, hsucc, hP0]
    simp [hP0, hP1]
  · rw [Polynomial.degree_eq_natDegree hP0]
    simpa only [Nat.cast_add, Nat.cast_one] using
      (Polynomial.degree_le_iff_coeff_zero P₁ (P₀.natDegree + 1 : ℕ)).mpr fun m hm ↦ by
        have hm' : P₀.natDegree + 1 < m := WithBot.coe_lt_coe.mp hm
        cases m with | zero => omega | succ k => ?_
        rw [hsucc k, Polynomial.coeff_eq_zero_of_natDegree_lt (by omega),
          Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), mul_zero, mul_zero, add_zero]
end StepAPI

/-- Geometric fiberwise sufficient condition for `IsSolidEchelonStep` from a stratum projection
`proj : ι₁ → ι₀` shifting depth by $0$ or $+1$ with fiberwise weights $\alpha, \beta$. -/
theorem isSolidEchelonStep_of_fiberwise [DecidableEq ι₀] (H : GrothendieckRing S →+* A)
    (strata₀ : ι₀ → FiniteTypeOver S) (depth₀ : ι₀ → ℕ)
    (strata₁ : ι₁ → FiniteTypeOver S) (depth₁ : ι₁ → ℕ) (proj : ι₁ → ι₀) (α β : ℕ → A)
    (hdepth : ∀ i : ι₁, depth₁ i = depth₀ (proj i) ∨ depth₁ i = depth₀ (proj i) + 1)
    (hsame : ∀ j : ι₀, (∑ i ∈ Finset.univ.filter (fun i : ι₁ ↦ proj i = j ∧ depth₁ i = depth₀ j),
        H (grothendieckClass (strata₁ i))) = α (depth₀ j) * H (grothendieckClass (strata₀ j)))
    (hnext : ∀ j : ι₀,
      (∑ i ∈ Finset.univ.filter (fun i : ι₁ ↦ proj i = j ∧ depth₁ i = depth₀ j + 1),
        H (grothendieckClass (strata₁ i))) = β (depth₀ j) * H (grothendieckClass (strata₀ j))) :
    IsSolidEchelonStep H strata₀ depth₀ strata₁ depth₁ α β := by
  classical
  rw [isSolidEchelonStep_iff_sum]
  let f : ι₁ → A := fun i ↦ H (grothendieckClass (strata₁ i))
  let g : ι₀ → A := fun j ↦ H (grothendieckClass (strata₀ j))
  have hfib (d₁ d₀ : ℕ) (w : ℕ → A) (hw : ∀ j, depth₀ j = d₀ →
      (∑ i ∈ Finset.univ.filter (fun i ↦ proj i = j ∧ depth₁ i = d₁), f i) = w d₀ * g j) :
      (∑ i ∈ Finset.univ.filter (fun i ↦ depth₁ i = d₁ ∧ depth₀ (proj i) = d₀), f i) =
        w d₀ * ∑ j ∈ Finset.univ.filter (fun j ↦ depth₀ j = d₀), g j := by
    let s := Finset.univ.filter (fun i : ι₁ ↦ depth₁ i = d₁ ∧ depth₀ (proj i) = d₀)
    have hmap : ∀ i ∈ s, proj i ∈ Finset.univ.filter (fun j ↦ depth₀ j = d₀) :=
      fun i hi ↦ by simpa [s] using (Finset.mem_filter.mp hi).2.2
    rw [← Finset.sum_fiberwise_of_maps_to hmap, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjd : depth₀ j = d₀ := (Finset.mem_filter.mp hj).2
    rw [show s.filter (fun i ↦ proj i = j) =
        Finset.univ.filter (fun i ↦ proj i = j ∧ depth₁ i = d₁) from Finset.ext fun i ↦ by
      simp only [s, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun ⟨⟨h1, _⟩, hp⟩ ↦ ⟨hp, h1⟩, fun ⟨hp, h1⟩ ↦ ⟨⟨h1, hp ▸ hjd⟩, hp⟩⟩, hw j hjd]
  have hf0 : Finset.univ.filter (fun i ↦ depth₁ i = 0) =
      Finset.univ.filter (fun i ↦ depth₁ i = 0 ∧ depth₀ (proj i) = 0) := Finset.ext fun i ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h ↦ ⟨h, by rcases hdepth i with h' | h' <;> omega⟩, And.left⟩
  have hfS (k : ℕ) : Finset.univ.filter (fun i ↦ depth₁ i = k + 1) =
      Finset.univ.filter (fun i ↦ depth₁ i = k + 1 ∧ depth₀ (proj i) = k + 1) ∪
      Finset.univ.filter (fun i ↦ depth₁ i = k + 1 ∧ depth₀ (proj i) = k) := Finset.ext fun i ↦ by
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun hi ↦ (hdepth i).elim (fun h ↦ Or.inl ⟨hi, by omega⟩) (fun h ↦ Or.inr ⟨hi, by omega⟩),
      fun h ↦ h.elim And.left And.left⟩
  exact ⟨hf0 ▸ hfib 0 0 α fun j hj ↦ by simpa only [hj] using hsame j,
    fun k ↦ by rw [hfS k, Finset.sum_union (Finset.disjoint_filter.mpr fun _ _ h₁ h₂ ↦ by omega),
      hfib (k + 1) (k + 1) α fun j hj ↦ by simpa only [hj] using hsame j,
      hfib (k + 1) k β fun j hj ↦ by simpa only [hj] using hnext j]⟩

/-- Geometric scissor-decomposition sufficient condition for `Fin`-indexed depth strata. -/
theorem isSolidEchelonStep_of_scissor_decomposition {m₀ m₁ : ℕ}
    (H : GrothendieckRing S →+* A) (strata₀ : Fin (m₀ + 1) → FiniteTypeOver S)
    (strata₁ : Fin (m₁ + 1) → FiniteTypeOver S) (α β : ℕ → A)
    (h0 : H (grothendieckClass (strata₁ 0)) = α 0 * H (grothendieckClass (strata₀ 0)))
    (hstep : ∀ (k : ℕ) (hk : k + 1 < m₁ + 1),
      ∃ (Z U : FiniteTypeOver S) (i : Z ⟶ strata₁ ⟨k + 1, hk⟩) (j : U ⟶ strata₁ ⟨k + 1, hk⟩),
        IsScissorDecomposition i.left j.left ∧
        H (grothendieckClass Z) =
          α (k + 1) * (stratifiedMotivicPoly H strata₀ Fin.val).coeff (k + 1) ∧
        H (grothendieckClass U) = β k * (stratifiedMotivicPoly H strata₀ Fin.val).coeff k)
    (htop : ∀ k : ℕ, m₁ + 1 ≤ k + 1 →
      α (k + 1) * (stratifiedMotivicPoly H strata₀ Fin.val).coeff (k + 1) +
        β k * (stratifiedMotivicPoly H strata₀ Fin.val).coeff k = 0) :
    IsSolidEchelonStep H strata₀ Fin.val strata₁ Fin.val α β := by
  refine ⟨by simp only [coeff_stratifiedMotivicPoly_fin, Nat.zero_lt_succ, ↓reduceDIte]; exact h0,
    fun k ↦ ?_⟩
  rw [coeff_stratifiedMotivicPoly_fin]; split_ifs with hk
  · obtain ⟨Z, U, i, j, hscis, hZ, hU⟩ := hstep k hk
    rw [grothendieckClass_eq_add_of_isScissorDecomposition i j hscis, map_add, hZ, hU]
  · exact (htop k (Nat.le_of_not_lt hk)).symm

/-- Differential-operator characterization of affine solid echelon steps. -/
theorem isSolidEchelonStep_affine_iff {R : Type*} [CommSemiring R] (H : GrothendieckRing S →+* R)
    (strata₀ : ι₀ → FiniteTypeOver S) (depth₀ : ι₀ → ℕ)
    (strata₁ : ι₁ → FiniteTypeOver S) (depth₁ : ι₁ → ℕ) (a₀ a₁ b₀ b₁ : R) :
    IsSolidEchelonStep H strata₀ depth₀ strata₁ depth₁
        (fun k ↦ a₀ + a₁ * (k : R)) (fun k ↦ b₀ + b₁ * (k : R)) ↔
      stratifiedMotivicPoly H strata₁ depth₁ =
        affineEchelonOp a₀ a₁ b₀ b₁ (stratifiedMotivicPoly H strata₀ depth₀) := by
  rw [eq_affineEchelonOp_iff, isSolidEchelonStep_iff]; simp only [Nat.cast_zero, mul_zero, add_zero]
end SolidEchelonStep

section SolidEchelonTower
variable {S : Scheme.{u}} {A : Type*} [Semiring A] {ι : ℕ → Type*} [∀ n, Fintype (ι n)]

/-- A sequence of families `(strata n, depth n)` for `X n` ($n \ge n_0$) forms a
*solid echelon tower* under $H$ with weights $\alpha, \beta$ if every level $n \ge n_0$ is a
Grothendieck sum decomposition of `X n` and every step $n \to n + 1$ ($n \ge n_0$) is a solid
echelon step. -/
@[expose]
def IsSolidEchelonTower (H : GrothendieckRing S →+* A) (n₀ : ℕ) (X : ℕ → FiniteTypeOver S)
    (strata : ∀ n, ι n → FiniteTypeOver S) (depth : ∀ n, ι n → ℕ)
    (α β : ℕ → ℕ → A) : Prop :=
  (∀ n, n₀ ≤ n → HasGrothendieckSum (X n) (strata n)) ∧ ∀ n, n₀ ≤ n →
    IsSolidEchelonStep H (strata n) (depth n) (strata (n + 1)) (depth (n + 1)) (α n) (β n)

section TowerAPI
variable {H : GrothendieckRing S →+* A} {n₀ : ℕ} {X : ℕ → FiniteTypeOver S}
variable {strata : ∀ n, ι n → FiniteTypeOver S} {depth : ∀ n, ι n → ℕ} {α β : ℕ → ℕ → A}

@[grind =]
lemma isSolidEchelonTower_iff :
    IsSolidEchelonTower H n₀ X strata depth α β ↔
      (∀ n, n₀ ≤ n → HasGrothendieckSum (X n) (strata n)) ∧ ∀ n, n₀ ≤ n →
        IsSolidEchelonStep H (strata n) (depth n) (strata (n + 1)) (depth (n + 1))
          (α n) (β n) := Iff.rfl

/-- Functoriality of `IsSolidEchelonTower` along a ring homomorphism $\varphi : A \to B$. -/
theorem IsSolidEchelonTower.map {B : Type*} [Semiring B]
    (h : IsSolidEchelonTower H n₀ X strata depth α β) (φ : A →+* B) :
    IsSolidEchelonTower (φ.comp H) n₀ X strata depth (fun n ↦ φ ∘ α n) (fun n ↦ φ ∘ β n) :=
  ⟨h.1, fun n hn ↦ (h.2 n hn).map φ⟩

/-- Evaluating the $n$-th stratified motivic polynomial of a solid echelon tower at $1$ gives
$H([X_n])$. -/
theorem IsSolidEchelonTower.eval_one_stratifiedMotivicPoly
    (h : IsSolidEchelonTower H n₀ X strata depth α β) {n : ℕ} (hn : n₀ ≤ n) :
    (stratifiedMotivicPoly H (strata n) (depth n)).eval 1 = H (grothendieckClass (X n)) :=
  (h.1 n hn).eval_one_stratifiedMotivicPoly H (depth n)

/-- Linear degree growth bound along a solid echelon tower. -/
theorem IsSolidEchelonTower.degree_stratifiedMotivicPoly_le
    (h : IsSolidEchelonTower H n₀ X strata depth α β) {n : ℕ} (hn : n₀ ≤ n) :
    (stratifiedMotivicPoly H (strata n) (depth n)).degree ≤
      (stratifiedMotivicPoly H (strata n₀) (depth n₀)).degree + ((n - n₀ : ℕ) : WithBot ℕ) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn; clear hn; rw [Nat.add_sub_cancel_left]
  induction m with | zero => simp | succ m ih => ?_
  rw [← add_assoc, Nat.cast_add, Nat.cast_one, ← add_assoc]
  exact (h.2 (n₀ + m) (Nat.le_add_right n₀ m)).degree_le.trans (add_le_add_left ih 1)
end TowerAPI

section CommTowerAPI
variable {R : Type*} [CommSemiring R] {H : GrothendieckRing S →+* R} {n₀ : ℕ}
variable {X : ℕ → FiniteTypeOver S} {strata : ∀ n, ι n → FiniteTypeOver S} {depth : ∀ n, ι n → ℕ}

/-- Product formula for the open (depth-$0$) stratum of a solid echelon tower. -/
theorem IsSolidEchelonTower.eval_zero_eq_prod {α β : ℕ → ℕ → R}
    (h : IsSolidEchelonTower H n₀ X strata depth α β) (m : ℕ) :
    (stratifiedMotivicPoly H (strata (n₀ + m)) (depth (n₀ + m))).eval 0 =
      (∏ j ∈ Finset.range m, α (n₀ + j) 0) *
        (stratifiedMotivicPoly H (strata n₀) (depth n₀)).eval 0 := by
  induction m with | zero => simp | succ m ih => ?_
  rw [← add_assoc, ← Polynomial.coeff_zero_eq_eval_zero, (h.2 (n₀ + m) (Nat.le_add_right n₀ m)).1,
    Polynomial.coeff_zero_eq_eval_zero, ih, Finset.prod_range_succ]; ring

/-- Differential recurrence for an affine solid echelon tower at every $n \ge n_0$. -/
theorem IsSolidEchelonTower.stratifiedMotivicPoly_succ_eq_affineEchelonOp
    {a₀ a₁ b₀ b₁ : ℕ → R}
    (h : IsSolidEchelonTower H n₀ X strata depth
      (fun n k ↦ a₀ n + a₁ n * (k : R)) (fun n k ↦ b₀ n + b₁ n * (k : R)))
    {n : ℕ} (hn : n₀ ≤ n) :
    stratifiedMotivicPoly H (strata (n + 1)) (depth (n + 1)) =
      affineEchelonOp (a₀ n) (a₁ n) (b₀ n) (b₁ n) (stratifiedMotivicPoly H (strata n) (depth n)) :=
  (isSolidEchelonStep_affine_iff H (strata n) (depth n) (strata (n + 1)) (depth (n + 1))
    (a₀ n) (a₁ n) (b₀ n) (b₁ n)).mp (h.2 n hn)

/-- Every affine solid echelon tower is uniquely determined for all $n \ge n_0$ by
`affineEchelonSeq` from its initial polynomial at $n_0$. -/
theorem IsSolidEchelonTower.stratifiedMotivicPoly_eq_affineEchelonSeq
    {a₀ a₁ b₀ b₁ : ℕ → R}
    (h : IsSolidEchelonTower H n₀ X strata depth
      (fun n k ↦ a₀ n + a₁ n * (k : R)) (fun n k ↦ b₀ n + b₁ n * (k : R)))
    {n : ℕ} (hn : n₀ ≤ n) :
    stratifiedMotivicPoly H (strata n) (depth n) =
      affineEchelonSeq a₀ a₁ b₀ b₁ n₀ (stratifiedMotivicPoly H (strata n₀) (depth n₀)) n :=
  eq_of_affineEchelonOp_recurrence a₀ a₁ b₀ b₁ n₀
    (P := fun k ↦ stratifiedMotivicPoly H (strata k) (depth k))
    (Q := affineEchelonSeq a₀ a₁ b₀ b₁ n₀ (stratifiedMotivicPoly H (strata n₀) (depth n₀)))
    (affineEchelonSeq_base a₀ a₁ b₀ b₁ n₀ _).symm
    (fun _ hk ↦ h.stratifiedMotivicPoly_succ_eq_affineEchelonOp hk)
    (fun _ hk ↦ affineEchelonSeq_succ a₀ a₁ b₀ b₁ n₀ _ hk) hn
end CommTowerAPI
end SolidEchelonTower

/-! ### Geometric Realizations and Non-Vacuity Witnesses -/

section GeometricRealizations
/-- Open affine-cell strata $\mathbb{A}^{n - j}_K$ ($0 \le j \le n$) of $\mathbb{P}^n_K$. -/
@[expose]
noncomputable def projectiveCellularStrata (K : Type u) [Field K] (n : ℕ) :
    Fin (n + 1) → FiniteTypeOver (Spec (.of K)) := fun j ↦
  FiniteTypeOver.affineSpace (n - j.1) (Spec (.of K))

/-- The affine-cell strata form a Grothendieck sum decomposition of $\mathbb{P}^n_K$ over any
field $K$. -/
theorem hasGrothendieckSum_projectiveSpace (K : Type u) [Field K] (n : ℕ) :
    HasGrothendieckSum (FiniteTypeOver.projectiveSpace K n) (projectiveCellularStrata K n) := by
  rw [hasGrothendieckSum_iff, grothendieckClass_projectiveSpace, projectiveLefschetzSum_def,
    ← Fin.sum_univ_eq_sum_range (fun k ↦ lefschetzClass (Spec (.of K)) ^ k) (n + 1),
    ← Equiv.sum_comp Fin.revPerm (fun k : Fin (n + 1) ↦ lefschetzClass (Spec (.of K)) ^ k.1)]
  exact Finset.sum_congr rfl fun j _ ↦ by
    simp [projectiveCellularStrata, grothendieckClass_affineSpace, Fin.val_rev]

/-- Universal stratified Grothendieck polynomial of $\mathbb{P}^n_K$:
$\sum_{j = 0}^n \mathbb{L}^{n - j}\, y^j$. -/
theorem stratifiedGrothendieckPoly_projectiveSpace (K : Type u) [Field K] (n : ℕ) :
    stratifiedGrothendieckPoly (projectiveCellularStrata K n) Fin.val =
      ∑ j : Fin (n + 1),
        Polynomial.C (lefschetzClass (Spec (.of K)) ^ (n - j.1)) * Polynomial.X ^ j.1 :=
  Finset.sum_congr rfl fun j _ ↦ by simp [projectiveCellularStrata, grothendieckClass_affineSpace]

/-- The $k$-fold iterated fiber product $X^{\times_S k}$ in `FiniteTypeOver S`. -/
@[expose]
noncomputable def iteratedPullback {S : Scheme.{u}} (X : FiniteTypeOver S) : ℕ → FiniteTypeOver S
  | 0 => FiniteTypeOver.base S
  | k + 1 => FiniteTypeOver.pullbackObj X (iteratedPullback X k)

@[simp, grind =]
theorem grothendieckClass_iteratedPullback {S : Scheme.{u}} (X : FiniteTypeOver S) (k : ℕ) :
    grothendieckClass (iteratedPullback X k) = grothendieckClass X ^ k := by
  induction k with | zero => exact grothendieckClass_base S | succ k ih => ?_
  rw [iteratedPullback, grothendieckClass_pullbackObj, ih, pow_succ']

/-- Coordinate-hyperplane torus strata $\mathbb{G}_{m, A}^{n - |J|}$ of
$\mathbb{A}^n_{\mathrm{Spec}\,A}$. -/
@[expose]
noncomputable def coordHyperplaneStrata (A : Type u) [CommRing A] (n : ℕ) :
    Finset (Fin n) → FiniteTypeOver (Spec (.of A)) := fun J ↦
  iteratedPullback (multiplicativeGroupOver A) (n - J.card)

/-- Coordinate-hyperplane torus strata form a Grothendieck sum decomposition of
$\mathbb{A}^n_{\mathrm{Spec}\,A}$. -/
theorem hasGrothendieckSum_coordHyperplane (A : Type u) [CommRing A] (n : ℕ) :
    HasGrothendieckSum (FiniteTypeOver.affineSpace n (Spec (.of A)))
      (coordHyperplaneStrata A n) := by
  rw [hasGrothendieckSum_iff, grothendieckClass_affineSpace,
    ← sum_pow_sub_one_stratification (lefschetzClass (Spec (.of A))) (le_refl n)]
  exact Finset.sum_congr rfl fun J _ ↦ by
    rw [coordHyperplaneStrata, grothendieckClass_iteratedPullback,
      grothendieckClass_multiplicativeGroupOver, Nat.sub_self, pow_zero, one_mul]

/-- Universal stratified Grothendieck polynomial of the coordinate-hyperplane decomposition of
$\mathbb{A}^n_{\mathrm{Spec}\,A}$: $((\mathbb{L}_{\mathrm{Spec}\,A} - 1) + X)^n$. -/
theorem stratifiedGrothendieckPoly_coordHyperplane (A : Type u) [CommRing A] (n : ℕ) :
    stratifiedGrothendieckPoly (coordHyperplaneStrata A n) Finset.card =
      (Polynomial.C (lefschetzClass (Spec (.of A)) - 1) + Polynomial.X) ^ n := by
  have hpow := Fintype.sum_pow_mul_eq_add_pow (Fin n)
    Polynomial.X (Polynomial.C (lefschetzClass (Spec (.of A)) - 1))
  rw [Fintype.card_fin, add_comm] at hpow; rw [stratifiedGrothendieckPoly_def, ← hpow]
  exact Finset.sum_congr rfl fun J _ ↦ by
    rw [coordHyperplaneStrata, grothendieckClass_iteratedPullback,
      grothendieckClass_multiplicativeGroupOver, map_pow, mul_comm]

/-- The affine spaces $\mathbb{A}^n_{\mathrm{Spec}\,A}$ with their coordinate-hyperplane torus
decompositions form a universal solid echelon tower with $\alpha = \mathbb{L} - 1$, $\beta = 1$.
-/
theorem isSolidEchelonTower_coordHyperplane (A : Type u) [CommRing A] :
    IsSolidEchelonTower (RingHom.id (GrothendieckRing (Spec (.of A)))) 0
      (fun n ↦ FiniteTypeOver.affineSpace n (Spec (.of A)))
      (coordHyperplaneStrata A) (fun _ ↦ Finset.card)
      (fun _ _ ↦ lefschetzClass (Spec (.of A)) - 1) (fun _ _ ↦ 1) := by
  refine ⟨fun n _ ↦ hasGrothendieckSum_coordHyperplane A n, fun n _ ↦ ?_⟩
  simpa only [zero_mul, add_zero] using (isSolidEchelonStep_affine_iff
    (RingHom.id (GrothendieckRing (Spec (.of A)))) (coordHyperplaneStrata A n) Finset.card
    (coordHyperplaneStrata A (n + 1)) Finset.card (lefschetzClass (Spec (.of A)) - 1) 0 1 0).mpr
    (by simp only [stratifiedMotivicPoly_id, stratifiedGrothendieckPoly_coordHyperplane,
      affineEchelonOp_apply, map_zero, zero_mul, add_zero, map_one, one_mul, pow_succ'])
end GeometricRealizations

section Witnesses
private lemma not_hasGrothendieckSum_base_finTwo :
    ¬ HasGrothendieckSum (FiniteTypeOver.base (Spec (.of ℤ)))
      (fun _ : Fin 2 ↦ FiniteTypeOver.base (Spec (.of ℤ))) := fun h ↦ by
  have hpt := congrArg (pointCountRingHom ℤ (ZMod 2)) h
  simp only [grothendieckClass_base, map_one, Fin.sum_univ_two, map_add] at hpt; omega

private lemma not_isSolidEchelonStep_jump (α β : ℕ → GrothendieckRing (Spec (.of ℤ))) :
    ¬ IsSolidEchelonStep (RingHom.id (GrothendieckRing (Spec (.of ℤ))))
      (fun _ : Fin 1 ↦ FiniteTypeOver.base (Spec (.of ℤ))) (fun _ ↦ 0)
      (fun _ : Fin 1 ↦ FiniteTypeOver.base (Spec (.of ℤ))) (fun _ ↦ 2) α β := fun h ↦ by
  have h2 := h.2 1
  simp only [coeff_stratifiedMotivicPoly, RingHom.id_apply, grothendieckClass_base] at h2
  simp at h2

/-- Positive and negative `[Nontrivial]` witnesses for `HasGrothendieckSum` over $\mathbb{Z}$. -/
theorem exists_hasGrothendieckSum_and_not_specInt :
    Nontrivial (GrothendieckRing (Spec (.of ℤ))) ∧
      (∃ (X : FiniteTypeOver (Spec (.of ℤ)))
        (strata : Finset (Fin 1) → FiniteTypeOver (Spec (.of ℤ))), HasGrothendieckSum X strata) ∧
      (∃ (X : FiniteTypeOver (Spec (.of ℤ)))
        (strata : Fin 2 → FiniteTypeOver (Spec (.of ℤ))), ¬ HasGrothendieckSum X strata) :=
  ⟨inferInstance, ⟨_, _, hasGrothendieckSum_coordHyperplane ℤ 1⟩,
    ⟨_, _, not_hasGrothendieckSum_base_finTwo⟩⟩

/-- Positive and negative `[Nontrivial]` witnesses for `IsLocallyClosedStratification`. -/
theorem exists_isLocallyClosedStratification_and_not :
    (∃ (X : FiniteTypeOver (Spec (.of (ZMod 2))))
      (strata : Fin 2 → FiniteTypeOver (Spec (.of (ZMod 2)))) (emb : ∀ j : Fin 2, strata j ⟶ X),
      Nontrivial (GrothendieckRing (Spec (.of (ZMod 2)))) ∧ IsLocallyClosedStratification emb) ∧
    (∃ (X : FiniteTypeOver (Spec (.of ℤ))) (strata : Fin 2 → FiniteTypeOver (Spec (.of ℤ)))
      (emb : ∀ j : Fin 2, strata j ⟶ X),
      Nontrivial (GrothendieckRing (Spec (.of ℤ))) ∧ ¬ IsLocallyClosedStratification emb) :=
  ⟨⟨_, _, _, inferInstance, isLocallyClosedStratification_of_isScissorDecomposition
      (projectiveHyperplaneImmersion (ZMod 2) 0) (projectiveLastChartImmersion (ZMod 2) 0)
      (isScissorDecomposition_projectiveHyperplane_lastChart (ZMod 2) 0)⟩,
   ⟨FiniteTypeOver.base (Spec (.of ℤ)), fun _ ↦ FiniteTypeOver.base _, fun _ ↦ 𝟙 _, inferInstance,
    fun h ↦ Set.disjoint_left.mp (h.pairwise_disjoint (show (0 : Fin 2) ≠ 1 by decide))
      ⟨(⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum ℤ), rfl⟩
      ⟨(⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum ℤ), rfl⟩⟩⟩

/-- Positive and negative `[Nontrivial]` witnesses for `IsClosedFiltrationStratification`. -/
theorem exists_isClosedFiltrationStratification_and_not :
    (∃ (X : FiniteTypeOver (Spec (.of (ZMod 2))))
      (closed : Fin 3 → FiniteTypeOver (Spec (.of (ZMod 2))))
      (stratum : Fin 2 → FiniteTypeOver (Spec (.of (ZMod 2)))),
      Nontrivial (GrothendieckRing (Spec (.of (ZMod 2)))) ∧
        IsClosedFiltrationStratification X closed stratum) ∧
    (∃ (X : FiniteTypeOver (Spec (.of ℤ))) (closed : Fin 3 → FiniteTypeOver (Spec (.of ℤ)))
      (stratum : Fin 2 → FiniteTypeOver (Spec (.of ℤ))),
      Nontrivial (GrothendieckRing (Spec (.of ℤ))) ∧
        ¬ IsClosedFiltrationStratification X closed stratum) :=
  ⟨⟨_, _, _, inferInstance, isClosedFiltrationStratification_of_isScissorDecomposition
      (projectiveHyperplaneImmersion (ZMod 2) 0) (projectiveLastChartImmersion (ZMod 2) 0)
      (isScissorDecomposition_projectiveHyperplane_lastChart (ZMod 2) 0)⟩,
   ⟨_, ![FiniteTypeOver.base _, FiniteTypeOver.base _, FiniteTypeOver.empty _],
    fun _ ↦ FiniteTypeOver.base _, inferInstance,
    fun h ↦ not_hasGrothendieckSum_base_finTwo h.hasGrothendieckSum⟩⟩

/-- Positive/negative `[Nontrivial]` witnesses for `IsPiecewiseTrivialOver` over $\mathbb{Z}$. -/
theorem exists_isPiecewiseTrivialOver_and_not_specInt :
    Nontrivial (GrothendieckRing (Spec (.of ℤ))) ∧
      (∃ (X Y F : FiniteTypeOver (Spec (.of ℤ))) (f : X ⟶ Y), IsPiecewiseTrivialOver f F) ∧
      (∃ (X Y F : FiniteTypeOver (Spec (.of ℤ))) (f : X ⟶ Y), ¬ IsPiecewiseTrivialOver f F) := by
  let S := Spec (.of ℤ); let A1 := FiniteTypeOver.affineSpace 1 S
  let fBad : A1 ⟶ FiniteTypeOver.base S := MorphismProperty.Over.homMk A1.hom (Category.comp_id _)
  refine ⟨inferInstance, ⟨_, _, _, FiniteTypeOver.pullbackFst A1 A1,
    isPiecewiseTrivialOver_pullbackFst A1 A1⟩,
    ⟨A1, FiniteTypeOver.base S, FiniteTypeOver.base S, fBad, fun h ↦ ?_⟩⟩
  have hpt := congrArg (pointCountRingHom ℤ (ZMod 2)) h.grothendieckClass_eq_mul
  simp only [A1, S, grothendieckClass_affineSpace, pow_one, pointCountRingHom_lefschetzClass,
    grothendieckClass_base, map_one, mul_one, Nat.card_eq_fintype_card, ZMod.card] at hpt; omega

/-- Negative `[Nontrivial]` witness for `IsSolidEchelonStep` over $\mathrm{Spec}\,\mathbb{Z}$. -/
theorem exists_not_isSolidEchelonStep :
    ∃ (strata₀ strata₁ : Fin 1 → FiniteTypeOver (Spec (.of ℤ))) (depth₀ depth₁ : Fin 1 → ℕ),
      Nontrivial (GrothendieckRing (Spec (.of ℤ))) ∧ ∀ α β : ℕ → GrothendieckRing (Spec (.of ℤ)),
        ¬ IsSolidEchelonStep (RingHom.id (GrothendieckRing (Spec (.of ℤ))))
          strata₀ depth₀ strata₁ depth₁ α β :=
  ⟨_, _, _, _, inferInstance, not_isSolidEchelonStep_jump⟩

/-- Negative `[Nontrivial]` witness for `IsSolidEchelonTower` over $\mathrm{Spec}\,\mathbb{Z}$. -/
theorem exists_not_isSolidEchelonTower :
    ∃ (X : ℕ → FiniteTypeOver (Spec (.of ℤ)))
      (strata : ∀ _n : ℕ, Fin 1 → FiniteTypeOver (Spec (.of ℤ))) (depth : ∀ _n : ℕ, Fin 1 → ℕ),
      Nontrivial (GrothendieckRing (Spec (.of ℤ))) ∧
      ∀ α β : ℕ → ℕ → GrothendieckRing (Spec (.of ℤ)),
        ¬ IsSolidEchelonTower (RingHom.id (GrothendieckRing (Spec (.of ℤ)))) 0
          X strata depth α β :=
  ⟨fun _ ↦ FiniteTypeOver.base _, fun _ _ ↦ FiniteTypeOver.base _,
    fun n _ ↦ if n = 0 then 0 else 2, inferInstance,
    fun α β h ↦ not_isSolidEchelonStep_jump (α 0) (β 0) (h.2 0 le_rfl)⟩
end Witnesses
end PaperLib.AlgebraicGeometry
