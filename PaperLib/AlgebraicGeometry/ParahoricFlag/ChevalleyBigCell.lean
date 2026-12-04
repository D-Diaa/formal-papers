module

public import PaperLib.AlgebraicGeometry.ParahoricFlag.PappasBruhat
public import Mathlib.RingTheory.Valuation.ValuationSubring

import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.FreeModule.Finite.CardQuotient
import Mathlib.LinearAlgebra.FreeModule.Int
import Mathlib.RingTheory.Polynomial.Basic
import TauCeti.Algebra.Lie.UniversalEnveloping.Kostant.RootSubgroup.Triangular
import TauCeti.LinearAlgebra.RootSystem.LongestElement
import TauCeti.LinearAlgebra.RootSystem.SimpleReflections
import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.LieAlgebra.Root.Positive
import TauCeti.LinearAlgebra.RootSystem.Weyl.Orbit.Basic

/-!
# Chevalley Big-Cell Cover, Iwasawa Decomposition, and Root-Operator GCD

For any valid Dynkin type `t` and Chevalley datum `D : t.ChevalleyDatum ht`, this module
establishes:

1. **Big-cell cover and minor characterization**:
   `bigCellSet D A = U⁻(A) · B(A)` covers `elementaryPoints D F` by Weyl-word translates
   (`exists_weylWord_mul_mem_bigCellSet`), and inside `elementaryPoints D F` is characterized by the
   invertibility of all leading weight-block minors
   (`mem_bigCellSet_iff_isUnit_leading_weight_minors`).
2. **Iwasawa decomposition**:
   for every valuation subring `V` of a field `F`, `elementaryPoints D F` factors as
   `D.borelSubgroup F * ι(elementaryPoints D V)` (`iwasawa_decomposition`).
3. **Integral root-operator GCD**:
   every prime dividing all entries of the integral root-operator matrix `rootOperatorMatrix D γ`
   divides `Nat.card ((Fin t.rank → ℤ) ⧸ D.weightLattice)`, yielding linear extractors
   `exists_rootParameter_linear_extractor` for every root parameter `u` up to a denominator dividing
   a power of the fundamental group order.
-/

public section

open Multiplicative
open scoped Pointwise
open TauCeti TauCeti.DynkinType TauCeti.UniversalEnvelopingAlgebra

namespace AlgebraicGeometry.Parahoric

universe v

attribute [local instance high] Algebra.toModule

section BigCellAndIwasawa

variable {t : DynkinType} {ht : t.Valid}

/-- The big-cell point subset `Ω(A) = U⁻(A) · B(A) = U⁻(A) · T_D(A) · U⁺(A) ⊆ D.points A`. -/
noncomputable def bigCellSet (D : t.ChevalleyDatum ht) (A : Type v) [CommRing A] :
    Set (D.points A) :=
  (negativePoints D A : Set (D.points A)) * (D.borelSubgroup A : Set (D.points A))

@[simp]
theorem bigCellSet_def (D : t.ChevalleyDatum ht) (A : Type v) [CommRing A] :
    bigCellSet D A =
      (negativePoints D A : Set (D.points A)) * (D.borelSubgroup A : Set (D.points A)) :=
  (rfl)

theorem mem_bigCellSet_iff (D : t.ChevalleyDatum ht) (A : Type v) [CommRing A] (g : D.points A) :
    g ∈ bigCellSet D A ↔
      ∃ v ∈ negativePoints D A, ∃ (s : Fin t.rank → Aˣ) (u : D.points A),
        u ∈ D.positivePoints A ∧ g = v * D.torusPoints A s * u := by
  constructor
  · rintro ⟨v, hv, b, hb, rfl⟩
    obtain ⟨u, hu, s, rfl⟩ := (D.mem_borelSubgroup_iff A).mp hb
    let u' : D.points A := (D.torusPoints A s)⁻¹ * u * D.torusPoints A s
    have hu' : u' ∈ D.positivePoints A :=
      (Subgroup.mem_normalizer_iff.mp
        (D.range_torusPoints_le_normalizer_positivePoints A (inv_mem ⟨s, rfl⟩)) u).mp hu
    exact ⟨v, hv, s, u', hu', by dsimp only [u']; group⟩
  · rintro ⟨v, hv, s, u, hu, rfl⟩
    refine ⟨v, hv, D.torusPoints A s * u,
      mul_mem (D.range_torusPoints_le_borelSubgroup A ⟨s, rfl⟩)
        (D.positivePoints_le_borelSubgroup A hu),
      by group⟩

/-- **Big-cell cover**: over any field `F`, every element of `elementaryPoints D F` lies in
`n_l * bigCellSet D F` for some word `l : List (Fin t.rank)` in the simple Weyl representatives. -/
theorem exists_weylWord_mul_mem_bigCellSet (D : t.ChevalleyDatum ht) (F : Type v) [Field F]
    {g : D.points F} (hg : g ∈ elementaryPoints D F) :
    ∃ l : List (Fin t.rank),
      ((l.map fun i => D.weylElement (t.simpleIndex ht i) F 1).prod)⁻¹ * g ∈ bigCellSet D F := by
  classical
  let T := finiteTitsSystem D F
  obtain ⟨n, hn⟩ := T.exists_mem_doubleCoset ⟨g, hg⟩
  rcases DoubleCoset.mem_doubleCoset.mp hn with ⟨b₁, hb₁, b₂, hb₂, hgb⟩
  rw [finiteTitsSystem_subgroupB] at hb₁ hb₂
  have hnN : n.1.1 ∈ D.weylSubgroup F :=
    (SetLike.ext_iff.mp (finiteTitsSystem_subgroupN D F) n.1).mp n.2
  have hgeq : g = b₁.1 * n.1.1 * b₂.1 := congrArg Subtype.val hgb
  obtain ⟨u, huU, s₁, hb₁eq⟩ := (D.mem_borelSubgroup_iff F).mp hb₁
  obtain ⟨s₂, l, hnl⟩ := exists_torusPoints_mul_weylWord_of_mem_weylSubgroup D F hnN
  let nl : D.points F := (l.map fun i => D.weylElement (t.simpleIndex ht i) F 1).prod
  have hnlN : nl ∈ D.weylSubgroup F := Subgroup.list_prod_mem _ fun _ hx => by
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx
    exact D.weylElement_mem_weylSubgroup F i
  let w : (t.simplyConnectedRootDatum ht).weylGroup := t.geckWeylWordProd ht l
  let S₁ : Finset (Fin t.numRoots) := (dynkinPosRootsFinset t ht).filter fun γ =>
    (t.simplyConnectedRootDatum ht).weylGroupToPerm w⁻¹ γ ∈
      negRoots (t.rationalRootSystem ht) (t.rationalBase ht)
  let S₂ : Finset (Fin t.numRoots) := (dynkinPosRootsFinset t ht).filter fun γ =>
    (t.simplyConnectedRootDatum ht).weylGroupToPerm w⁻¹ γ ∈
      posRoots (t.rationalRootSystem ht) (t.rationalBase ht)
  let l_pos := S₁.toList ++ S₂.toList
  have hdisj : Disjoint S₁ S₂ := by
    rw [Finset.disjoint_left]
    intro γ h1 h2
    have hn1 := (Finset.mem_filter.mp h1).2
    have hp2 := (Finset.mem_filter.mp h2).2
    exact (not_mem_posRoots_iff_mem_negRoots _ _ _).mpr hn1 hp2
  have hl_nodup : l_pos.Nodup := by
    rw [List.nodup_append]
    refine ⟨Finset.nodup_toList S₁, Finset.nodup_toList S₂, fun x hx y hy hxy => ?_⟩
    subst hxy
    exact Finset.disjoint_left.mp hdisj ((Finset.mem_toList (s := S₁)).mp hx)
      ((Finset.mem_toList (s := S₂)).mp hy)
  have hl_cover : ∀ γ, γ ∈ l_pos ↔
      γ ∈ posRoots (t.rationalRootSystem ht) (t.rationalBase ht) := by
    intro γ
    simp only [l_pos, List.mem_append, Finset.mem_toList, S₁, S₂, Finset.mem_filter,
      mem_dynkinPosRootsFinset]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro h
      by_cases hp : (t.simplyConnectedRootDatum ht).weylGroupToPerm w⁻¹ γ ∈
          posRoots (t.rationalRootSystem ht) (t.rationalBase ht)
      · exact Or.inr ⟨h, hp⟩
      · exact Or.inl ⟨h, (not_mem_posRoots_iff_mem_negRoots _ _ _).mp hp⟩
  obtain ⟨f, hf⟩ := (mem_positivePoints_iff_exists_list_prod D F hl_nodup hl_cover u).mp huU
  rw [List.map_append, List.prod_append] at hf
  let u₁ := (S₁.toList.map fun γ => D.rootSubgroupPoints γ F (ofAdd (f γ))).prod
  let u₂ := (S₂.toList.map fun γ => D.rootSubgroupPoints γ F (ofAdd (f γ))).prod
  have hwproj : D.weylProjection F ⟨nl, hnlN⟩ = w := weylProjection_weylWord D F l
  have hu₁_neg : nl⁻¹ * u₁ * nl ∈ negativePoints D F := by
    have hmap : nl⁻¹ * u₁ * nl =
        (S₁.toList.map fun γ => nl⁻¹ * D.rootSubgroupPoints γ F (ofAdd (f γ)) * nl).prod := by
      have := map_list_prod (MulAut.conj nl⁻¹).toMonoidHom
        (S₁.toList.map fun γ => D.rootSubgroupPoints γ F (ofAdd (f γ)))
      simpa [MulAut.conj_apply, List.map_map, Function.comp_def, u₁] using this
    rw [hmap]
    refine Subgroup.list_prod_mem _ fun x hx => ?_
    obtain ⟨γ, hγ, rfl⟩ := List.mem_map.mp hx
    obtain ⟨c, hc⟩ := prWeylSubgp_conj_rootSubgpPts D F ⟨nl, hnlN⟩⁻¹ γ
    have hconj := hc (f γ)
    simp only [Subgroup.coe_inv, inv_inv, map_inv, hwproj] at hconj
    rw [hconj]
    exact rootSubgroupPoints_mem_negativePoints D F
      (Finset.mem_filter.mp ((Finset.mem_toList (s := S₁)).mp hγ)).2 _
  have hu₂_pos : nl⁻¹ * u₂ * nl ∈ D.positivePoints F := by
    have hmap : nl⁻¹ * u₂ * nl =
        (S₂.toList.map fun γ => nl⁻¹ * D.rootSubgroupPoints γ F (ofAdd (f γ)) * nl).prod := by
      have := map_list_prod (MulAut.conj nl⁻¹).toMonoidHom
        (S₂.toList.map fun γ => D.rootSubgroupPoints γ F (ofAdd (f γ)))
      simpa [MulAut.conj_apply, List.map_map, Function.comp_def, u₂] using this
    rw [hmap]
    refine Subgroup.list_prod_mem _ fun x hx => ?_
    obtain ⟨γ, hγ, rfl⟩ := List.mem_map.mp hx
    obtain ⟨c, hc⟩ := prWeylSubgp_conj_rootSubgpPts D F ⟨nl, hnlN⟩⁻¹ γ
    have hconj := hc (f γ)
    simp only [Subgroup.coe_inv, inv_inv, map_inv, hwproj] at hconj
    rw [hconj]
    exact D.rootSubgroupPoints_mem_positivePoints F
      (Finset.mem_filter.mp ((Finset.mem_toList (s := S₂)).mp hγ)).2 _
  have htor_conj : nl⁻¹ * (D.torusPoints F s₁ * D.torusPoints F s₂) * nl ∈ D.borelSubgroup F := by
    have hmem := (Subgroup.mem_normalizer_iff.mp
      (D.weylSubgroup_le_normalizer_range_torusPoints F (inv_mem hnlN))
      (D.torusPoints F s₁ * D.torusPoints F s₂)).mp (mul_mem ⟨s₁, rfl⟩ ⟨s₂, rfl⟩)
    simpa only [inv_inv] using D.range_torusPoints_le_borelSubgroup F hmem
  refine ⟨l, nl⁻¹ * u₁ * nl, hu₁_neg,
    (nl⁻¹ * u₂ * nl) * (nl⁻¹ * (D.torusPoints F s₁ * D.torusPoints F s₂) * nl) * b₂.1,
    mul_mem (mul_mem (D.positivePoints_le_borelSubgroup F hu₂_pos) htor_conj) hb₂, ?_⟩
  rw [Subgroup.coe_subtype] at hb₁eq
  rw [hgeq, ← hb₁eq, hnl, ← hf]
  change (nl⁻¹ * u₁ * nl) * ((nl⁻¹ * u₂ * nl) *
      (nl⁻¹ * (D.torusPoints F s₁ * D.torusPoints F s₂) * nl) * b₂.1) =
    nl⁻¹ * (u₁ * u₂ * D.torusPoints F s₁ * (D.torusPoints F s₂ * nl) * b₂.1)
  group

private lemma exists_longestElement_weylWord (t : DynkinType) (ht : t.Valid) :
    ∃ l₀ : List (Fin t.rank),
      ∀ γ ∈ posRoots (t.rationalRootSystem ht) (t.rationalBase ht),
        (t.simplyConnectedRootDatum ht).weylGroupToPerm (t.geckWeylWordProd ht l₀) γ ∈
          negRoots (t.rationalRootSystem ht) (t.rationalBase ht) := by
  let P_Q := t.rationalRootSystem ht
  let b_Q := t.rationalBase ht
  let w₀ : P_Q.weylGroup := longestElement P_Q b_Q
  have hgen : w₀ ∈ Subgroup.closure
      (Set.range fun i : b_Q.support => RootPairing.weylGroup.ofIdx P_Q (i : Fin t.numRoots)) := by
    rw [← weylGroup_eq_closure_simple P_Q b_Q]
    trivial
  have hlift : ∀ w ∈ Subgroup.closure
      (Set.range fun i : b_Q.support => RootPairing.weylGroup.ofIdx P_Q (i : Fin t.numRoots)),
      ∃ l : List (Fin t.rank),
        (t.simplyConnectedRootDatum ht).weylGroupToPerm (t.geckWeylWordProd ht l) =
          P_Q.weylGroupToPerm w := by
    intro w hw
    induction hw using Subgroup.closure_induction with
    | mem x hx =>
      obtain ⟨⟨α, hα⟩, rfl⟩ := hx
      obtain ⟨i, rfl⟩ := exists_simpleIndex_eq_of_mem_support hα
      refine ⟨[i], ?_⟩
      ext γ
      simp [geckWeylWordProd_cons, geckWeylWordProd_nil, reflectionPerm_rationalRootSystem, P_Q]
    | one => exact ⟨[], by simp [geckWeylWordProd_nil]⟩
    | mul x y _ _ hx hy =>
      obtain ⟨l₁, hl₁⟩ := hx
      obtain ⟨l₂, hl₂⟩ := hy
      exact ⟨l₁ ++ l₂, by simp [geckWeylWordProd_append, map_mul, hl₁, hl₂]⟩
    | inv x _ hx =>
      obtain ⟨l, hl⟩ := hx
      refine ⟨l.reverse, ?_⟩
      have hrev : ∀ m : List (Fin t.rank),
          (t.simplyConnectedRootDatum ht).weylGroupToPerm (t.geckWeylWordProd ht m.reverse) =
            ((t.simplyConnectedRootDatum ht).weylGroupToPerm (t.geckWeylWordProd ht m))⁻¹ := by
        intro m
        induction m with
        | nil => simp [geckWeylWordProd_nil]; rfl
        | cons i m ihm =>
          rw [List.reverse_cons, geckWeylWordProd_append, geckWeylWordProd_cons,
            geckWeylWordProd_cons, geckWeylWordProd_nil, mul_one, map_mul, map_mul, mul_inv_rev,
            ihm]
          congr 1
          ext γ
          have hsq :
              (t.simplyConnectedRootDatum ht).weylGroupToPerm
                  (RootPairing.weylGroup.ofIdx _ (t.simpleIndex ht i)) *
                (t.simplyConnectedRootDatum ht).weylGroupToPerm
                  (RootPairing.weylGroup.ofIdx _ (t.simpleIndex ht i)) = 1 := by
            ext δ
            simp
          have hinv :
              ((t.simplyConnectedRootDatum ht).weylGroupToPerm
                  (RootPairing.weylGroup.ofIdx _ (t.simpleIndex ht i)))⁻¹ =
                (t.simplyConnectedRootDatum ht).weylGroupToPerm
                  (RootPairing.weylGroup.ofIdx _ (t.simpleIndex ht i)) :=
            inv_eq_of_mul_eq_one_right hsq
          rw [hinv]
      rw [hrev, hl, map_inv]
  obtain ⟨l₀, hl₀⟩ := hlift w₀ hgen
  refine ⟨l₀, fun γ hγ => ?_⟩
  rw [hl₀]
  exact mapsTo_posRoots_negRoots_longestElement P_Q b_Q hγ

/-- **Big-cell characterization by leading weight-block minors**: an element `g ∈ elementaryPoints
D F` lies in `bigCellSet D F` if and only if every leading weight-block minor of `g` is a unit in
`F`. -/
theorem mem_bigCellSet_iff_isUnit_leading_weight_minors (D : t.ChevalleyDatum ht)
    (F : Type v) [Field F] {g : D.points F} (hg : g ∈ elementaryPoints D F) :
    g ∈ bigCellSet D F ↔
      ∀ a : Fin (Fintype.card (Set.range D.weight)),
        IsUnit ((((g : Matrix.GeneralLinearGroup (Fin D.dim) F) :
          Matrix (Fin D.dim) (Fin D.dim) F).toSquareBlockProp
            (fun j => weightBlockRank D j ≤ a)).det) := by
  constructor
  · intro hgΩ a
    obtain ⟨v, hv, s, u, hu, rfl⟩ := (mem_bigCellSet_iff D F g).mp hgΩ
    have hL := blockUnitriangular_toDual_of_mem_negativePoints D F hv
    have hU := blockUnitriangular_of_mem_positivePoints D F hu
    have hD1 := prBlockTri_torusPoints D F s (weightBlockRank D)
    have hdet : IsUnit (((D.torusPoints F s : Matrix.GeneralLinearGroup (Fin D.dim) F) :
        Matrix (Fin D.dim) (Fin D.dim) F)).det :=
      (Matrix.isUnit_iff_isUnit_det _).mp
        ((D.torusPoints F s : Matrix.GeneralLinearGroup (Fin D.dim) F).isUnit)
    have hminor := Matrix.isUnit_det_toSquareBlockProp_mul_mul_iff
      (M := (1 : Matrix (Fin D.dim) (Fin D.dim) F))
      (hL := hL.blockTriangular)
      (hU := hD1.mul hU.blockTriangular)
      hL.isUnit_det (by rw [Matrix.det_mul]; exact hdet.mul hU.isUnit_det)
      (p := fun j => weightBlockRank D j ≤ a) (fun _ _ hji hi => hji.trans hi)
    have hmat : (((v * D.torusPoints F s * u : D.points F) :
        Matrix.GeneralLinearGroup (Fin D.dim) F) : Matrix (Fin D.dim) (Fin D.dim) F) =
        (((v : Matrix.GeneralLinearGroup (Fin D.dim) F) :
            Matrix (Fin D.dim) (Fin D.dim) F)) * 1 *
          ((((D.torusPoints F s : Matrix.GeneralLinearGroup (Fin D.dim) F) :
              Matrix (Fin D.dim) (Fin D.dim) F)) *
            (((u : Matrix.GeneralLinearGroup (Fin D.dim) F) :
              Matrix (Fin D.dim) (Fin D.dim) F))) := by
      simp [mul_assoc]
    rw [hmat, hminor]
    have h1 : (1 : Matrix (Fin D.dim) (Fin D.dim) F).toSquareBlockProp
        (fun j => weightBlockRank D j ≤ a) = 1 := by
      ext i j
      simp [Matrix.toSquareBlockProp, Matrix.one_apply, Subtype.ext_iff]
    rw [h1, Matrix.det_one]
    exact isUnit_one
  · intro hminors
    obtain ⟨l₀, hl₀⟩ := exists_longestElement_weylWord t ht
    let n₀ : D.points F := (l₀.map fun i => D.weylElement (t.simpleIndex ht i) F 1).prod
    have hn₀N : n₀ ∈ D.weylSubgroup F := Subgroup.list_prod_mem _ fun _ hx => by
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx
      exact D.weylElement_mem_weylSubgroup F i
    let T := finiteTitsSystem D F
    obtain ⟨n', hn'⟩ := T.exists_mem_doubleCoset
      ⟨n₀⁻¹ * g, mul_mem (inv_mem (weylSubgroup_le_elementaryPoints D F hn₀N)) hg⟩
    rcases DoubleCoset.mem_doubleCoset.mp hn' with ⟨b₁, hb₁, b₂, hb₂, hgb⟩
    rw [finiteTitsSystem_subgroupB] at hb₁ hb₂
    have hn'N : n'.1.1 ∈ D.weylSubgroup F :=
      (SetLike.ext_iff.mp (finiteTitsSystem_subgroupN D F) n'.1).mp n'.2
    have hgeq : g = (n₀ * b₁.1 * n₀⁻¹) * (n₀ * n'.1.1) * b₂.1 := by
      have h' : n₀⁻¹ * g = b₁.1 * n'.1.1 * b₂.1 := congrArg Subtype.val hgb
      calc g = n₀ * (n₀⁻¹ * g) := by group
        _ = n₀ * (b₁.1 * n'.1.1 * b₂.1) := by rw [h']
        _ = _ := by group
    obtain ⟨s', l, hnl⟩ := exists_torusPoints_mul_weylWord_of_mem_weylSubgroup D F
      (mul_mem hn₀N hn'N)
    have hconj_B : n₀ * b₁.1 * n₀⁻¹ ∈
        (negativePoints D F : Set (D.points F)) * ((D.torusPoints F).range : Set (D.points F)) := by
      obtain ⟨u₁, hu₁, s₁, hb₁eq⟩ := (D.mem_borelSubgroup_iff F).mp hb₁
      rw [Subgroup.coe_subtype] at hb₁eq
      rw [← hb₁eq]
      have hu₁_neg : n₀ * u₁ * n₀⁻¹ ∈ negativePoints D F := by
        have hle : (D.positivePoints F).map (MulAut.conj n₀).toMonoidHom ≤ negativePoints D F := by
          rw [Subgroup.map_le_iff_le_comap, D.positivePoints_le_iff]
          intro γ hγ c
          rw [Subgroup.mem_comap, MulEquiv.coe_toMonoidHom, MulAut.conj_apply, ← ofAdd_toAdd c]
          obtain ⟨ε, hε⟩ := weylWord_conj_rootSubgroupPoints D F l₀ γ
          rw [hε]
          exact rootSubgroupPoints_mem_negativePoints D F (hl₀ γ hγ) _
        exact hle ⟨u₁, hu₁, rfl⟩
      have ht₁ : n₀ * D.torusPoints F s₁ * n₀⁻¹ ∈ (D.torusPoints F).range :=
        (Subgroup.mem_normalizer_iff.mp
          (D.weylSubgroup_le_normalizer_range_torusPoints F hn₀N)
          (D.torusPoints F s₁)).mp ⟨s₁, rfl⟩
      exact ⟨n₀ * u₁ * n₀⁻¹, hu₁_neg, n₀ * D.torusPoints F s₁ * n₀⁻¹, ht₁, by group⟩
    rcases hconj_B with ⟨v₁, hv₁, _, ⟨s₁, rfl⟩, hnb₁⟩
    let L : D.points F := v₁ * D.torusPoints F (s₁ * s')
    have hL_tri : (((L : Matrix.GeneralLinearGroup (Fin D.dim) F) :
        Matrix (Fin D.dim) (Fin D.dim) F)).BlockTriangular
          (OrderDual.toDual ∘ weightBlockRank D) := by
      simpa [L] using (blockUnitriangular_toDual_of_mem_negativePoints D F hv₁).blockTriangular.mul
        (prBlockTri_torusPoints D F (s₁ * s') (OrderDual.toDual ∘ weightBlockRank D))
    have hL_det : IsUnit (((L : Matrix.GeneralLinearGroup (Fin D.dim) F) :
        Matrix (Fin D.dim) (Fin D.dim) F)).det :=
      (Matrix.isUnit_iff_isUnit_det _).mp
        ((L : Matrix.GeneralLinearGroup (Fin D.dim) F).isUnit)
    have hU_tri := blockTriangular_of_mem_borelSubgroup D F hb₂
    have hU_det : IsUnit (((b₂.1 : Matrix.GeneralLinearGroup (Fin D.dim) F) :
        Matrix (Fin D.dim) (Fin D.dim) F)).det :=
      (Matrix.isUnit_iff_isUnit_det _).mp
        ((b₂.1 : Matrix.GeneralLinearGroup (Fin D.dim) F).isUnit)
    have hg_LDU : g = L * (l.map fun i => D.weylElement (t.simpleIndex ht i) F 1).prod * b₂.1 := by
      rw [hgeq, ← hnb₁, hnl]
      simp only [L, map_mul]
      group
    have hw1 : t.geckWeylWordProd ht l = 1 := by
      have hp : (fun j => weightBlockEquiv D ⟨D.weight j, Set.mem_range_self j⟩) =
          weightBlockRank D := funext fun j => (weightBlockRank_apply D j).symm
      have hL_tri' : (((L : Matrix.GeneralLinearGroup (Fin D.dim) F) :
          Matrix (Fin D.dim) (Fin D.dim) F)).BlockTriangular
            (OrderDual.toDual ∘ fun j =>
              weightBlockEquiv D ⟨D.weight j, Set.mem_range_self j⟩) := by
        rwa [hp]
      have hU_tri' : (((b₂.1 : Matrix.GeneralLinearGroup (Fin D.dim) F) :
          Matrix (Fin D.dim) (Fin D.dim) F)).BlockTriangular
            (fun j => weightBlockEquiv D ⟨D.weight j, Set.mem_range_self j⟩) := by
        rwa [hp]
      rw [← D.isUnit_leading_weight_minors_mul_weylWord_mul_iff l F (weightBlockEquiv D)
        (((L : Matrix.GeneralLinearGroup (Fin D.dim) F) : Matrix (Fin D.dim) (Fin D.dim) F))
        (((b₂.1 : Matrix.GeneralLinearGroup (Fin D.dim) F) : Matrix (Fin D.dim) (Fin D.dim) F))
        hL_tri' hU_tri' hL_det hU_det]
      intro a
      have hmat : (((L : Matrix.GeneralLinearGroup (Fin D.dim) F) :
            Matrix (Fin D.dim) (Fin D.dim) F)) *
          ((((l.map fun i => D.weylElement (t.simpleIndex ht i) F 1).prod :
            Matrix.GeneralLinearGroup (Fin D.dim) F) : Matrix (Fin D.dim) (Fin D.dim) F)) *
          (((b₂.1 : Matrix.GeneralLinearGroup (Fin D.dim) F) :
            Matrix (Fin D.dim) (Fin D.dim) F)) =
          ((g : Matrix.GeneralLinearGroup (Fin D.dim) F) : Matrix (Fin D.dim) (Fin D.dim) F) := by
        rw [hg_LDU]
        rfl
      rw [hmat, Matrix.equiv_block_det _ (q := fun j => weightBlockRank D j ≤ a)
        (fun j => by rw [weightBlockRank_apply])]
      exact hminors a
    have hnlN : (l.map fun i => D.weylElement (t.simpleIndex ht i) F 1).prod ∈ D.weylSubgroup F :=
      Subgroup.list_prod_mem _ fun _ hx => by
        obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx
        exact D.weylElement_mem_weylSubgroup F i
    have hnlT : (l.map fun i => D.weylElement (t.simpleIndex ht i) F 1).prod ∈
        (D.torusPoints F).range :=
      (ker_weylProjection_eq_range_torusPoints D F ⟨_, hnlN⟩).mp
        ((weylProjection_weylWord D F l).trans hw1)
    refine ⟨v₁, hv₁, D.torusPoints F (s₁ * s') *
        (l.map fun i => D.weylElement (t.simpleIndex ht i) F 1).prod * b₂.1,
      mul_mem (mul_mem (D.range_torusPoints_le_borelSubgroup F ⟨_, rfl⟩)
        (D.range_torusPoints_le_borelSubgroup F hnlT)) hb₂, ?_⟩
    rw [hg_LDU]
    simp only [L]
    group

/-- **Iwasawa decomposition**: for any field `F` and valuation subring `V` of `F`, every element
of `elementaryPoints D F` factors as `b * k` with `b ∈ D.borelSubgroup F` and `k` in the image of
`elementaryPoints D V`. -/
theorem iwasawa_decomposition (D : t.ChevalleyDatum ht) (F : Type v) [Field F]
    (V : ValuationSubring F) {g : D.points F} (hg : g ∈ elementaryPoints D F) :
    ∃ b ∈ D.borelSubgroup F, ∃ k ∈ elementaryPoints D V,
      g = b * ((D.pointsPresentation V).map (D.pointsPresentation F) V.subtype k) := by
  let ι : D.points V →* D.points F :=
    (D.pointsPresentation V).map (D.pointsPresentation F) V.subtype
  let K : Subgroup (D.points F) := (elementaryPoints D V).map ι
  let BK : Set (D.points F) := (D.borelSubgroup F : Set (D.points F)) * (K : Set (D.points F))
  have hleftB : ∀ b ∈ D.borelSubgroup F, ∀ x ∈ BK, b * x ∈ BK := by
    rintro b hb _ ⟨b', hb', k, hk, rfl⟩
    exact ⟨b * b', mul_mem hb hb', k, hk, mul_assoc b b' k⟩
  have hleft_ni : ∀ i : Fin t.rank, ∀ x ∈ BK,
      D.weylElement (t.simpleIndex ht i) F 1 * x ∈ BK := by
    rintro i _ ⟨b, hb, k, hk, rfl⟩
    let αi := t.simpleIndex ht i
    let ni := D.weylElement αi F 1
    obtain ⟨u', hu', s, a, rfl⟩ := exists_positiveExcludingSimple_mul_torus_mul_simpleRoot D i F hb
    have h1 : ni * u' * ni⁻¹ ∈ D.borelSubgroup F :=
      D.positivePoints_le_borelSubgroup F (positiveExcludingSimple_le_positivePoints D i F
        (weylElement_conj_mem_positiveExcludingSimple D i F hu'))
    have h2 : ni * D.torusPoints F s * ni⁻¹ ∈ D.borelSubgroup F :=
      D.range_torusPoints_le_borelSubgroup F ((Subgroup.mem_normalizer_iff.mp
        (D.weylSubgroup_le_normalizer_range_torusPoints F (D.weylElement_mem_weylSubgroup F i))
        (D.torusPoints F s)).mp ⟨s, rfl⟩)
    have hniK : ni ∈ K :=
      ⟨D.weylElement αi V 1,
        weylSubgroup_le_elementaryPoints D V (D.weylElement_mem_weylSubgroup V i), by
          apply Subtype.ext
          rw [GeneralLinear.IntegralPointsPresentation.coe_map, D.map_weylElement, map_one]⟩
    have hmid : ni * D.rootSubgroupPoints αi F (ofAdd a) ∈ BK := by
      rcases V.mem_or_inv_mem a with haV | haInvV
      · refine ⟨1, one_mem _, ni * D.rootSubgroupPoints αi F (ofAdd a),
          mul_mem hniK ⟨D.rootSubgroupPoints αi V (ofAdd ⟨a, haV⟩),
            rootSubgroupPoints_mem_elementaryPoints D V αi _,
            by simp [ι, D.map_rootSubgroupPoints]⟩,
          one_mul _⟩
      · by_cases ha0 : a = 0
        · subst ha0
          exact ⟨1, one_mem _, ni, hniK, by simp⟩
        · let u : Fˣ := Units.mk0 a ha0
          have hrank1 := D.weylElement_mul_rootSubgroup_mul_weylElement i F u
          have hni_x : ni * D.rootSubgroupPoints αi F (ofAdd a) =
              (D.rootSubgroupPoints αi F (ofAdd (-((u⁻¹ : Fˣ) : F))) *
                D.simpleCorootPoints i F (-u⁻¹)) *
              (ni * D.rootSubgroupPoints αi F (ofAdd (-((u⁻¹ : Fˣ) : F))) * ni⁻¹) := by
            have h' := congrArg (· * ni⁻¹) hrank1
            simpa only [mul_assoc, mul_inv_cancel, mul_one, u, Units.val_mk0, ni, αi] using h'
          have hleft : D.rootSubgroupPoints αi F (ofAdd (-((u⁻¹ : Fˣ) : F))) *
              D.simpleCorootPoints i F (-u⁻¹) ∈ D.borelSubgroup F := by
            refine mul_mem ?_ ?_
            · exact D.positivePoints_le_borelSubgroup F (D.rootSubgroupPoints_mem_positivePoints F
                ((mem_posRoots _ _ _).mpr
                  (RootPairing.Base.isPos_of_mem_support (simpleIndex_mem_support i))) _)
            · rw [D.simpleCorootPoints_eq_torusPoints]
              exact D.range_torusPoints_le_borelSubgroup F ⟨_, rfl⟩
          have hnegInvV : -((u⁻¹ : Fˣ) : F) ∈ V := by
            have : ((u⁻¹ : Fˣ) : F) = a⁻¹ := by simp [u]
            rw [this]
            exact neg_mem haInvV
          have hright : ni * D.rootSubgroupPoints αi F (ofAdd (-((u⁻¹ : Fˣ) : F))) * ni⁻¹ ∈ K :=
            mul_mem (mul_mem hniK ⟨D.rootSubgroupPoints αi V (ofAdd ⟨_, hnegInvV⟩),
              rootSubgroupPoints_mem_elementaryPoints D V αi _,
              by simp [ι, D.map_rootSubgroupPoints]⟩) (inv_mem hniK)
          exact ⟨_, hleft, _, hright, hni_x.symm⟩
    have hprod : ni * (u' * D.torusPoints F s * D.rootSubgroupPoints αi F (ofAdd a)) * k =
        ((ni * u' * ni⁻¹) * (ni * D.torusPoints F s * ni⁻¹)) *
          ((ni * D.rootSubgroupPoints αi F (ofAdd a)) * k) := by group
    change ni * (u' * D.torusPoints F s * D.rootSubgroupPoints αi F (ofAdd a) * k) ∈ BK
    rw [← mul_assoc, hprod]
    rcases hmid with ⟨b₀, hb₀, k₀, hk₀, hbk₀⟩
    exact hleftB _ (mul_mem h1 h2) _ ⟨b₀, hb₀, k₀ * k, mul_mem hk₀ hk, by rw [← hbk₀]; group⟩
  let S : Subgroup (D.points F) :=
    { carrier := {x | (∀ y ∈ BK, x * y ∈ BK) ∧ (∀ y ∈ BK, x⁻¹ * y ∈ BK)}
      one_mem' := ⟨fun y hy => by simpa using hy, fun y hy => by simpa using hy⟩
      mul_mem' := fun hx hy =>
        ⟨fun z hz => by rw [mul_assoc]; exact hx.1 _ (hy.1 z hz),
         fun z hz => by rw [mul_inv_rev, mul_assoc]; exact hy.2 _ (hx.2 z hz)⟩
      inv_mem' := fun hx => ⟨hx.2, fun z hz => by simpa using hx.1 z hz⟩ }
  have hle : elementaryPoints D F ≤ S := by
    rw [elementaryPoints_def]
    refine sup_le ?_ ?_
    · intro b hb
      exact ⟨hleftB b hb, hleftB b⁻¹ (inv_mem hb)⟩
    · rw [D.weylSubgroup_def, Subgroup.closure_le]
      rintro x (⟨s, rfl⟩ | ⟨i, rfl⟩)
      · have hb := D.range_torusPoints_le_borelSubgroup F ⟨s, rfl⟩
        exact ⟨hleftB _ hb, hleftB _ (inv_mem hb)⟩
      · refine ⟨hleft_ni i, fun y hy => ?_⟩
        have hinv : (D.weylElement (t.simpleIndex ht i) F 1)⁻¹ =
            (D.simpleCorootPoints i F (-1))⁻¹ * D.weylElement (t.simpleIndex ht i) F 1 := by
          have hsq := D.weylElement_mul_self i F
          calc (D.weylElement (t.simpleIndex ht i) F 1)⁻¹
              = (D.weylElement (t.simpleIndex ht i) F 1 *
                  D.weylElement (t.simpleIndex ht i) F 1)⁻¹ *
                  D.weylElement (t.simpleIndex ht i) F 1 := by group
            _ = _ := by rw [hsq]
        rw [hinv, mul_assoc]
        have hcorB : (D.simpleCorootPoints i F (-1))⁻¹ ∈ D.borelSubgroup F := by
          rw [D.simpleCorootPoints_eq_torusPoints]
          exact inv_mem (D.range_torusPoints_le_borelSubgroup F ⟨_, rfl⟩)
        exact hleftB _ hcorB _ (hleft_ni i y hy)
  have h1BK : (1 : D.points F) ∈ BK := ⟨1, one_mem _, 1, one_mem _, mul_one 1⟩
  rcases (hle hg).1 1 h1BK with ⟨b, hb, _, ⟨k, hk, rfl⟩, hgb⟩
  rw [mul_one] at hgb
  exact ⟨b, hb, k, hk, hgb.symm⟩

private noncomputable def dividedPowerMatrix (D : t.ChevalleyDatum ht) (γ : Fin t.numRoots)
    (k : ℕ) : Matrix (Fin D.dim) (Fin D.dim) ℤ :=
  LinearMap.toMatrix D.basis D.basis
    (integralDividedPower
      (D.representation (_root_.UniversalEnvelopingAlgebra.ι ℚ (t.chevalleySystem ht γ)))
      D.lattice k
      (fun _ hv => dividedPower_apply_mem_of_kostantForm_apply_mem
        (t.chevalleySystem ht) (t.lieBasis ht).h D.representation
        (kostantForm_chevalleySystem_smul_mem D.representation D.lattice
          D.representation_mem_lattice D.isNilpotent_representation_rootGenerator) γ k hv))

/-- The integral root-operator matrix `M_γ` of `D.chevalleySystem ht γ` on `D.basis`. -/
noncomputable def rootOperatorMatrix (D : t.ChevalleyDatum ht) (γ : Fin t.numRoots) :
    Matrix (Fin D.dim) (Fin D.dim) ℤ :=
  dividedPowerMatrix D γ 1

private theorem coe_rootSubgroupPoints_eq_sum (D : t.ChevalleyDatum ht) (A : Type v) [CommRing A]
    (γ : Fin t.numRoots) (u : A) :
    ((D.rootSubgroupPoints γ A (ofAdd u) : Matrix.GeneralLinearGroup (Fin D.dim) A) :
        Matrix (Fin D.dim) (Fin D.dim) A) =
      ∑ k ∈ Finset.range (max 2 (nilpotencyClass
          (D.representation (_root_.UniversalEnvelopingAlgebra.ι ℚ (t.chevalleySystem ht γ))))),
        u ^ k • (dividedPowerMatrix D γ k).map (Int.cast : ℤ → A) := by
  let q := (AdditiveGroup.gaPointsMulEquiv (R := ℤ) (A := A)).symm (ofAdd u)
  have hsum := kostantRootSubgroupMatrix_eq_sum (t.chevalleySystem ht) (t.lieBasis ht).h
    D.representation D.lattice
    (kostantForm_chevalleySystem_smul_mem D.representation D.lattice
      D.representation_mem_lattice D.isNilpotent_representation_rootGenerator) γ
    (isNilpotent_apply_ι_chevalleySystem D.representation
      D.isNilpotent_representation_rootGenerator γ) D.basis
    (max 2 (nilpotencyClass
      (D.representation (_root_.UniversalEnvelopingAlgebra.ι ℚ (t.chevalleySystem ht γ)))))
    (dividedPowerMatrix D γ) (le_max_right _ _)
    (fun k _ s => by
      have hrepr := D.basis.sum_repr
        (integralDividedPower
          (D.representation (_root_.UniversalEnvelopingAlgebra.ι ℚ (t.chevalleySystem ht γ)))
          D.lattice k
          (fun _ hv => dividedPower_apply_mem_of_kostantForm_apply_mem
            (t.chevalleySystem ht) (t.lieBasis ht).h D.representation
            (kostantForm_chevalleySystem_smul_mem D.representation D.lattice
              D.representation_mem_lattice D.isNilpotent_representation_rootGenerator) γ k hv)
          (D.basis s))
      simpa only [dividedPowerMatrix, LinearMap.toMatrix_apply] using hrepr.symm) q
  have hga : Multiplicative.toAdd (AdditiveGroup.gaPointsMulEquiv q) = u := by
    simp [q]
  rw [coe_rootSubgroupPoints_eq_kostantRootSubgroupMatrix, hsum, hga]

/-- Any entry `(r, s)` of `rootOperatorMatrix D γ` with `D.weight r ≠ D.weight s + root γ` is
`0`. -/
theorem rootOperatorMatrix_apply_eq_zero_of_weight_ne (D : t.ChevalleyDatum ht) (γ : Fin t.numRoots)
    {r s : Fin D.dim} (hrs : D.weight r ≠ D.weight s + (t.simplyConnectedRootDatum ht).root γ) :
    rootOperatorMatrix D γ r s = 0 := by
  rw [rootOperatorMatrix, dividedPowerMatrix, LinearMap.toMatrix_apply]
  exact repr_integralDividedPower_eq_zero_of_weight_ne (t.chevalleySystem ht) (t.lieBasis ht).h
    D.representation D.lattice
    (kostantForm_chevalleySystem_smul_mem D.representation D.lattice
      D.representation_mem_lattice D.isNilpotent_representation_rootGenerator)
    D.basis D.weight D.isCartanWeightVector_basis (t.lie_lieBasis_h_chevalleySystem ht γ)
    (n := 1) (by simpa using hrs)

/-- Whenever `D.weight r = D.weight s + root γ`, the `(r, s)` entry of `D.rootSubgroupPoints γ A u`
is purely linear in `u`, equal to `(rootOperatorMatrix D γ r s : A) * u`. -/
theorem rootSubgroupPoints_apply_of_weight_eq_add (D : t.ChevalleyDatum ht) (A : Type v)
    [CommRing A] (γ : Fin t.numRoots) (u : A) {r s : Fin D.dim}
    (hrs : D.weight r = D.weight s + (t.simplyConnectedRootDatum ht).root γ) :
    (((D.rootSubgroupPoints γ A (ofAdd u) : Matrix.GeneralLinearGroup (Fin D.dim) A) :
        Matrix (Fin D.dim) (Fin D.dim) A) r s) =
      ((rootOperatorMatrix D γ r s : ℤ) : A) * u := by
  rw [coe_rootSubgroupPoints_eq_sum]
  simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul]
  rw [Finset.sum_eq_single 1]
  · rw [pow_one, mul_comm]
    rfl
  · intro k _ hk
    have hXk : dividedPowerMatrix D γ k r s = 0 := by
      rw [dividedPowerMatrix, LinearMap.toMatrix_apply]
      refine repr_integralDividedPower_eq_zero_of_weight_ne (t.chevalleySystem ht) (t.lieBasis ht).h
        D.representation D.lattice
        (kostantForm_chevalleySystem_smul_mem D.representation D.lattice
          D.representation_mem_lattice D.isNilpotent_representation_rootGenerator)
        D.basis D.weight D.isCartanWeightVector_basis (t.lie_lieBasis_h_chevalleySystem ht γ) ?_
      intro heq
      have hsub : ((k : ℤ) - 1) • (t.simplyConnectedRootDatum ht).root γ = 0 := by
        rw [sub_smul, one_smul, natCast_zsmul]
        have := hrs.symm.trans heq
        exact sub_eq_zero.mpr (add_left_cancel this).symm
      rcases smul_eq_zero.mp hsub with h0 | h0
      · exact hk (by omega)
      · exact (t.simplyConnectedRootDatum ht).ne_zero γ h0
    rw [hXk, Int.cast_zero, mul_zero]
  · intro h1
    exact absurd (Finset.mem_range.mpr (lt_of_lt_of_le (by decide : 1 < 2) (le_max_left _ _))) h1

@[simp]
theorem coeff_one_rootSubgroupPoints_X (D : t.ChevalleyDatum ht) (γ : Fin t.numRoots)
    (r s : Fin D.dim) :
    ((((D.rootSubgroupPoints γ (Polynomial ℤ) (ofAdd Polynomial.X) :
        Matrix.GeneralLinearGroup (Fin D.dim) (Polynomial ℤ)) :
        Matrix (Fin D.dim) (Fin D.dim) (Polynomial ℤ)) r s).coeff 1) =
      rootOperatorMatrix D γ r s := by
  rw [coe_rootSubgroupPoints_eq_sum]
  simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul]
  change (Polynomial.lcoeff ℤ 1) _ = _
  rw [map_sum]
  rw [Finset.sum_eq_single 1]
  · simp only [Polynomial.lcoeff_apply, pow_one, ← Polynomial.C_eq_intCast,
      Polynomial.coeff_mul_C, Polynomial.coeff_X_one, one_mul, Int.cast_id, rootOperatorMatrix]
  · intro k _ hk
    simp only [Polynomial.lcoeff_apply, Polynomial.coeff_X_pow_mul']
    split_ifs with h
    · have hlt : 1 - k ≠ 0 := by omega
      rw [← Polynomial.C_eq_intCast, Polynomial.coeff_C, ite_eq_right hlt]
    · rfl
  · intro h1
    exact absurd (Finset.mem_range.mpr (lt_of_lt_of_le (by decide : 1 < 2) (le_max_left _ _))) h1

private theorem weylElement_conj_rootOperatorMatrix (D : t.ChevalleyDatum ht)
    (i : Fin t.rank) (γ : Fin t.numRoots) :
    (((D.weylElement (t.simpleIndex ht i) ℤ 1 : Matrix.GeneralLinearGroup (Fin D.dim) ℤ) :
        Matrix (Fin D.dim) (Fin D.dim) ℤ)) *
      rootOperatorMatrix D γ *
      ((((D.weylElement (t.simpleIndex ht i) ℤ 1 : Matrix.GeneralLinearGroup (Fin D.dim) ℤ)⁻¹ :
        Matrix.GeneralLinearGroup (Fin D.dim) ℤ) : Matrix (Fin D.dim) (Fin D.dim) ℤ)) =
      (t.chevalleyWeylSign ht (t.simpleIndex ht i) γ : ℤ) •
        rootOperatorMatrix D
          ((t.simplyConnectedRootDatum ht).reflectionPerm (t.simpleIndex ht i) γ) := by
  let P : Matrix (Fin D.dim) (Fin D.dim) ℤ :=
    (D.weylElement (t.simpleIndex ht i) ℤ 1 : Matrix.GeneralLinearGroup (Fin D.dim) ℤ)
  let Q : Matrix (Fin D.dim) (Fin D.dim) ℤ :=
    ((D.weylElement (t.simpleIndex ht i) ℤ 1 : Matrix.GeneralLinearGroup (Fin D.dim) ℤ)⁻¹ :
      Matrix.GeneralLinearGroup (Fin D.dim) ℤ)
  have hconj := congrArg (fun x : D.points (Polynomial ℤ) =>
    ((x.1 : Matrix.GeneralLinearGroup (Fin D.dim) (Polynomial ℤ)) :
      Matrix (Fin D.dim) (Fin D.dim) (Polynomial ℤ)))
    (D.weylElement_conj_rootSubgroupPoints i γ (Polynomial ℤ) Polynomial.X)
  have hPmap : (((D.weylElement (t.simpleIndex ht i) (Polynomial ℤ) 1 :
      Matrix.GeneralLinearGroup (Fin D.dim) (Polynomial ℤ)) :
      Matrix (Fin D.dim) (Fin D.dim) (Polynomial ℤ))) = P.map Polynomial.C := by
    have h := congrArg Units.val (D.map_weylElement (Polynomial.C : ℤ →+* Polynomial ℤ)
      (t.simpleIndex ht i) 1)
    simpa [P, map_one, Matrix.GeneralLinearGroup.map_apply] using h.symm
  have hQmap : ((((D.weylElement (t.simpleIndex ht i) (Polynomial ℤ) 1 :
      Matrix.GeneralLinearGroup (Fin D.dim) (Polynomial ℤ))⁻¹ :
      Matrix.GeneralLinearGroup (Fin D.dim) (Polynomial ℤ)) :
      Matrix (Fin D.dim) (Fin D.dim) (Polynomial ℤ))) = Q.map Polynomial.C := by
    have h := congrArg (fun u : Matrix.GeneralLinearGroup (Fin D.dim) (Polynomial ℤ) =>
      ((u⁻¹ : Matrix.GeneralLinearGroup (Fin D.dim) (Polynomial ℤ)) :
        Matrix (Fin D.dim) (Fin D.dim) (Polynomial ℤ)))
      (D.map_weylElement (Polynomial.C : ℤ →+* Polynomial ℤ) (t.simpleIndex ht i) 1)
    simpa [Q, map_one, map_inv, Matrix.GeneralLinearGroup.map_apply] using h.symm
  ext r s
  have hentry := congrArg (fun M : Matrix (Fin D.dim) (Fin D.dim) (Polynomial ℤ) =>
    (M r s).coeff 1) hconj
  simp only [Subgroup.coe_mul, Subgroup.coe_inv, Units.val_mul, hPmap, hQmap] at hentry
  have hlhs : ((P.map Polynomial.C *
      (((D.rootSubgroupPoints γ (Polynomial ℤ) (ofAdd Polynomial.X) :
        Matrix.GeneralLinearGroup (Fin D.dim) (Polynomial ℤ)) :
        Matrix (Fin D.dim) (Fin D.dim) (Polynomial ℤ))) *
      Q.map Polynomial.C) r s).coeff 1 = (P * rootOperatorMatrix D γ * Q) r s := by
    simp only [Matrix.mul_apply, Matrix.map_apply]
    change (Polynomial.lcoeff ℤ 1) _ = _
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Polynomial.lcoeff_apply, Polynomial.coeff_mul_C]
    congr 1
    change (Polynomial.lcoeff ℤ 1) _ = _
    rw [map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, coeff_one_rootSubgroupPoints_X]
  have hrhs : ((((D.rootSubgroupPoints
      ((t.simplyConnectedRootDatum ht).reflectionPerm (t.simpleIndex ht i) γ) (Polynomial ℤ)
      (ofAdd ((t.chevalleyWeylSign ht (t.simpleIndex ht i) γ : Polynomial ℤ) * Polynomial.X)) :
        Matrix.GeneralLinearGroup (Fin D.dim) (Polynomial ℤ)) :
        Matrix (Fin D.dim) (Fin D.dim) (Polynomial ℤ))) r s).coeff 1 =
      (t.chevalleyWeylSign ht (t.simpleIndex ht i) γ : ℤ) *
        rootOperatorMatrix D
          ((t.simplyConnectedRootDatum ht).reflectionPerm (t.simpleIndex ht i) γ) r s := by
    let δ := (t.simplyConnectedRootDatum ht).reflectionPerm (t.simpleIndex ht i) γ
    let ε := (t.chevalleyWeylSign ht (t.simpleIndex ht i) γ : ℤ)
    let f : Polynomial ℤ →+* Polynomial ℤ :=
      (Polynomial.aeval (Polynomial.C ε * Polynomial.X)).toRingHom
    have hmap := congrArg (fun x : D.points (Polynomial ℤ) =>
      (((x.1 : Matrix.GeneralLinearGroup (Fin D.dim) (Polynomial ℤ)) :
        Matrix (Fin D.dim) (Fin D.dim) (Polynomial ℤ)) r s).coeff 1)
      (D.map_rootSubgroupPoints f δ (ofAdd Polynomial.X))
    have hfX : f Polynomial.X =
        (t.chevalleyWeylSign ht (t.simpleIndex ht i) γ : Polynomial ℤ) * Polynomial.X := by
      simp [f, ε]
    have hcoeff : ∀ p : Polynomial ℤ, (f p).coeff 1 = ε * p.coeff 1 := by
      intro p
      induction p using Polynomial.induction_on' with
      | add p₁ p₂ h₁ h₂ => simp [map_add, h₁, h₂, mul_add]
      | monomial n a =>
        have hfp : f (Polynomial.monomial n a) =
            Polynomial.C (a * ε ^ n) * Polynomial.X ^ n := by
          simp [f, Polynomial.aeval_monomial, mul_pow, map_mul, map_pow, mul_assoc]
        rw [hfp, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Polynomial.coeff_monomial]
        rcases eq_or_ne n 1 with rfl | hne
        · simp [mul_comm]
        · simp [Ne.symm hne]
    simp only [toAdd_ofAdd, hfX] at hmap
    rw [GeneralLinear.IntegralPointsPresentation.coe_map] at hmap
    change (f ((((D.rootSubgroupPoints δ (Polynomial ℤ) (ofAdd Polynomial.X) :
      Matrix.GeneralLinearGroup (Fin D.dim) (Polynomial ℤ)) :
      Matrix (Fin D.dim) (Fin D.dim) (Polynomial ℤ)) r s))).coeff 1 = _ at hmap
    rw [← hmap, hcoeff, coeff_one_rootSubgroupPoints_X]
  rw [← hlhs, hentry, hrhs, Matrix.smul_apply, smul_eq_mul]

/-- Every prime dividing all entries of `rootOperatorMatrix D γ` divides
`Nat.card ((Fin t.rank → ℤ) ⧸ D.weightLattice)`. -/
theorem prime_dvd_fundamentalGroupCard_of_dvd_rootOperatorMatrix (D : t.ChevalleyDatum ht)
    (γ : Fin t.numRoots) {p : ℕ} (hp : p.Prime)
    (hdvd : ∀ r s, (p : ℤ) ∣ rootOperatorMatrix D γ r s) :
    p ∣ Nat.card ((Fin t.rank → ℤ) ⧸ D.weightLattice) := by
  have hind : ∀ k : Fin t.numRoots,
      (∀ r s, (p : ℤ) ∣ rootOperatorMatrix D k r s) →
      p ∣ Nat.card ((Fin t.rank → ℤ) ⧸ D.weightLattice) := by
    intro k
    induction k using (t.rationalBase ht).induction_simple_reflect with
    | h₁ k hk =>
      obtain ⟨i, rfl⟩ := exists_simpleIndex_eq_of_mem_support hk
      intro hd
      let E := D.representation (_root_.UniversalEnvelopingAlgebra.ι ℚ
        ((t.lieBasis ht).rootGenerator (.inl i)))
      let Fop := D.representation (_root_.UniversalEnvelopingAlgebra.ι ℚ
        ((t.lieBasis ht).rootGenerator (.inr i)))
      let H := D.representation (_root_.UniversalEnvelopingAlgebra.ι ℚ ((t.lieBasis ht).h i))
      have hEmem : ∀ m ∈ D.lattice, E m ∈ D.lattice := fun m hm =>
        D.representation_mem_lattice _
          (UniversalEnvelopingAlgebra.rootVector_mem_kostantForm _ _ (.inl i)) m hm
      have hFmem : ∀ m ∈ D.lattice, Fop m ∈ D.lattice := fun m hm =>
        D.representation_mem_lattice _
          (UniversalEnvelopingAlgebra.rootVector_mem_kostantForm _ _ (.inr i)) m hm
      have hEp : ∀ m : D.lattice, ∃ m' : D.lattice, E m = (p : ℤ) • (m' : D.carrier) := by
        intro m
        have hm := D.basis.sum_repr m
        have hbasis : ∀ s : Fin D.dim, ∃ m' : D.lattice,
            E (D.basis s) = (p : ℤ) • (m' : D.carrier) := by
          intro s
          have hEeq : t.chevalleySystem ht (t.simpleIndex ht i) =
              (t.lieBasis ht).rootGenerator (.inl i) := by
            rw [t.chevalleySystem_simpleIndex ht i, LieAlgebra.Basis.rootGenerator_inl]
          let eL : D.lattice := ⟨E (D.basis s), hEmem _ (D.basis s).2⟩
          have heL_repr : ∀ r, D.basis.repr eL r =
              rootOperatorMatrix D (t.simpleIndex ht i) r s := by
            intro r
            rw [rootOperatorMatrix, dividedPowerMatrix, LinearMap.toMatrix_apply]
            congr 2
            apply Subtype.ext
            rw [coe_integralDividedPower_one_apply]
            simp [eL, E, hEeq]
          choose c hc using fun r => hd r s
          refine ⟨∑ r, c r • D.basis r, ?_⟩
          have hsum := D.basis.sum_repr eL
          have hval := congrArg (D.lattice.subtype : D.lattice →+ D.carrier) hsum
          simp only [map_sum, map_zsmul, AddSubgroup.coe_subtype] at hval
          change (eL : D.carrier) = (p : ℤ) • D.lattice.subtype (∑ r, c r • D.basis r)
          rw [← hval, map_sum]
          simp only [map_zsmul, AddSubgroup.coe_subtype, heL_repr, hc, mul_zsmul, ← Finset.smul_sum]
        choose f hf using hbasis
        refine ⟨∑ s, D.basis.repr m s • f s, ?_⟩
        have hval := congrArg (D.lattice.subtype : D.lattice →+ D.carrier) hm
        simp only [map_sum, map_zsmul, AddSubgroup.coe_subtype] at hval
        change E (m : D.carrier) = (p : ℤ) • D.lattice.subtype (∑ s, D.basis.repr m s • f s)
        rw [← hval, map_sum, map_sum]
        simp only [map_zsmul, AddSubgroup.coe_subtype]
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [hf s, zsmul_comm]
      have hH_eq : H = E * Fop - Fop * E := by
        let _ : LieRing (Module.End ℚ D.carrier) := LieRing.ofAssociativeRing
        have hsl2 := D.isSl2Triple_representation_rootGenerator i
        have hbr := hsl2.lie_e_f
        rw [Ring.lie_def] at hbr
        exact hbr.symm
      have hHp : ∀ j : Fin D.dim, (p : ℤ) ∣ D.weight j i := by
        intro j
        obtain ⟨m₁, hm₁⟩ := hEp ⟨Fop (D.basis j), hFmem _ (D.basis j).2⟩
        obtain ⟨m₂, hm₂⟩ := hEp (D.basis j)
        have hF2 : Fop (E (D.basis j)) = (p : ℤ) • (Fop m₂) := by
          rw [hm₂, map_zsmul]
        have hHj : H (D.basis j) = (D.weight j i : ℤ) • (D.basis j : D.carrier) := by
          have hwt := (UniversalEnvelopingAlgebra.isCartanWeightVector_iff (t.lieBasis ht).h
            D.representation).mp (D.isCartanWeightVector_basis j) i
          exact hwt.trans (Int.cast_smul_eq_zsmul ℚ (D.weight j i) (D.basis j : D.carrier))
        have hdiff : (D.weight j i : ℤ) • (D.basis j : D.carrier) =
            (p : ℤ) • ((m₁ : D.carrier) - Fop m₂) := by
          rw [← hHj, hH_eq, LinearMap.sub_apply, mul_apply_eq_comp, mul_apply_eq_comp,
            hm₁, hF2, smul_sub]
        let diffL : D.lattice := m₁ - ⟨Fop m₂, hFmem _ m₂.2⟩
        have hL : (D.weight j i : ℤ) • D.basis j = (p : ℤ) • diffL := by
          apply Subtype.ext
          simpa [diffL] using hdiff
        have hcoord := congrArg (fun x => D.basis.repr x j) hL
        simp only [map_zsmul, Finsupp.smul_apply, Module.Basis.repr_self, Finsupp.single_eq_same,
          smul_eq_mul, mul_one] at hcoord
        exact ⟨D.basis.repr diffL j, hcoord⟩
      let φ : (Fin t.rank → ℤ) →+ ZMod p :=
        (Int.castAddHom (ZMod p)).comp (Pi.evalAddMonoidHom (fun _ => ℤ) i)
      have hker : D.weightLattice.toAddSubgroup ≤ φ.ker := by
        intro x hx
        rw [D.weightLattice_def] at hx
        induction hx using Submodule.span_induction with
        | mem y hy =>
          obtain ⟨j, rfl⟩ := hy
          change ((D.weight j i : ℤ) : ZMod p) = 0
          exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr (hHp j)
        | zero => exact zero_mem _
        | add a b _ _ ha hb => exact add_mem ha hb
        | smul c a _ ha =>
          change φ (c • a) = 0
          rw [map_zsmul, ha, smul_zero]
      let ψ : ((Fin t.rank → ℤ) ⧸ D.weightLattice) →+ ZMod p :=
        QuotientAddGroup.lift D.weightLattice.toAddSubgroup φ hker
      have hψ_surj : Function.Surjective ψ := by
        intro z
        obtain ⟨n, rfl⟩ := ZMod.intCast_surjective z
        refine ⟨QuotientAddGroup.mk (Pi.single (M := fun _ => ℤ) i n), ?_⟩
        change ((Pi.single (M := fun _ => ℤ) i n i : ℤ) : ZMod p) = (n : ZMod p)
        simp
      have hfin : Finite ((Fin t.rank → ℤ) ⧸ D.weightLattice) := by
        have hne : D.weightLattice.toAddSubgroup.index ≠ 0 :=
          Int.submodule_toAddSubgroup_index_ne_zero_iff.mpr ⟨D.weightLatticeBasis.equivFun⟩
        have hcard : Nat.card ((Fin t.rank → ℤ) ⧸ D.weightLattice) =
            D.weightLattice.toAddSubgroup.index := by
          rw [← Submodule.natAbs_det_basis_change (Pi.basisFun ℤ (Fin t.rank)) D.weightLattice
            D.weightLatticeBasis, AddSubgroup.index_eq_natAbs_det (Pi.basisFun ℤ (Fin t.rank))
            D.weightLattice.toAddSubgroup D.weightLatticeBasis]
          rfl
        exact Nat.finite_of_card_ne_zero (hcard ▸ hne)
      have hne0 : NeZero p := ⟨hp.ne_zero⟩
      have heq := Nat.card_congr
        (QuotientAddGroup.quotientKerEquivOfSurjective ψ hψ_surj).toEquiv
      have hdvd_card : Nat.card (ZMod p) ∣ Nat.card ((Fin t.rank → ℤ) ⧸ D.weightLattice) := by
        rw [← heq]
        exact AddSubgroup.card_quotient_dvd_card ψ.ker
      simpa [Nat.card_zmod] using hdvd_card
    | h₂ k α ih hα =>
      obtain ⟨i, rfl⟩ := exists_simpleIndex_eq_of_mem_support hα
      rw [reflectionPerm_rationalRootSystem]
      intro hd
      apply ih
      intro r s
      let P : Matrix (Fin D.dim) (Fin D.dim) ℤ :=
        (D.weylElement (t.simpleIndex ht i) ℤ 1 : Matrix.GeneralLinearGroup (Fin D.dim) ℤ)
      let Q : Matrix (Fin D.dim) (Fin D.dim) ℤ :=
        ((D.weylElement (t.simpleIndex ht i) ℤ 1 : Matrix.GeneralLinearGroup (Fin D.dim) ℤ)⁻¹ :
          Matrix.GeneralLinearGroup (Fin D.dim) ℤ)
      have hPQ : Q * P = 1 := by simp [P, Q]
      have hconj := weylElement_conj_rootOperatorMatrix D i k
      have hback : rootOperatorMatrix D k =
          (t.chevalleyWeylSign ht (t.simpleIndex ht i) k : ℤ) •
            (Q * rootOperatorMatrix D
              ((t.simplyConnectedRootDatum ht).reflectionPerm (t.simpleIndex ht i) k) * P) := by
        calc rootOperatorMatrix D k
            = Q * (P * rootOperatorMatrix D k * Q) * P := by
              rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hPQ, Matrix.one_mul, Matrix.mul_assoc,
                hPQ, Matrix.mul_one]
          _ = Q * ((t.chevalleyWeylSign ht (t.simpleIndex ht i) k : ℤ) •
              rootOperatorMatrix D
                ((t.simplyConnectedRootDatum ht).reflectionPerm (t.simpleIndex ht i) k)) * P := by
              rw [hconj]
          _ = _ := by
              ext a b
              simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum,
                Finset.sum_mul]
              refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
              ring
      rw [hback, Matrix.smul_apply, smul_eq_mul]
      refine dvd_mul_of_dvd_right ?_ _
      simp only [Matrix.mul_apply]
      refine Finset.dvd_sum fun u _ => dvd_mul_of_dvd_left ?_ _
      refine Finset.dvd_sum fun v _ => dvd_mul_of_dvd_right (hd v u) _
  exact hind γ hdvd

/-- For every root `γ`, there exist a positive natural `d` whose prime factors all divide
`Nat.card ((Fin t.rank → ℤ) ⧸ D.weightLattice)` and integer coefficients `c r s` supported on
`D.weight r = D.weight s + root γ` such that over every commutative ring `A` and every `u : A`,
`∑ r, ∑ s, (c r s : A) * (x_γ(u))_{r, s} = (d : A) * u`. -/
theorem exists_rootParameter_linear_extractor (D : t.ChevalleyDatum ht) (γ : Fin t.numRoots) :
    ∃ (d : ℕ) (c : Fin D.dim → Fin D.dim → ℤ),
      0 < d ∧
      (∀ p : ℕ, p.Prime → p ∣ d → p ∣ Nat.card ((Fin t.rank → ℤ) ⧸ D.weightLattice)) ∧
      (∀ r s, D.weight r ≠ D.weight s + (t.simplyConnectedRootDatum ht).root γ → c r s = 0) ∧
      ∀ (A : Type v) [CommRing A] (u : A),
        ∑ r, ∑ s, (c r s : A) *
          (((D.rootSubgroupPoints γ A (ofAdd u) : Matrix.GeneralLinearGroup (Fin D.dim) A) :
            Matrix (Fin D.dim) (Fin D.dim) A) r s) = (d : A) * u := by
  classical
  let I : Ideal ℤ := Ideal.span (Set.range fun p : Fin D.dim × Fin D.dim =>
    rootOperatorMatrix D γ p.1 p.2)
  have hprinc := IsPrincipalIdealRing.principal I
  let g : ℤ := Submodule.IsPrincipal.generator I
  let d : ℕ := g.natAbs
  have hI_eq : I = Ideal.span {g} := Submodule.IsPrincipal.span_singleton_generator I |>.symm
  have hd_dvd_card : ∀ p : ℕ, p.Prime → p ∣ d →
      p ∣ Nat.card ((Fin t.rank → ℤ) ⧸ D.weightLattice) := by
    intro p hp hpd
    apply prime_dvd_fundamentalGroupCard_of_dvd_rootOperatorMatrix D γ hp
    intro r s
    have hmem : rootOperatorMatrix D γ r s ∈ Ideal.span {g} := by
      rw [← hI_eq]
      exact Ideal.subset_span ⟨(r, s), rfl⟩
    have hg_dvd : g ∣ rootOperatorMatrix D γ r s := Ideal.mem_span_singleton.mp hmem
    have hp_dvd_g : (p : ℤ) ∣ g := Int.natCast_dvd.mpr hpd
    exact hp_dvd_g.trans hg_dvd
  have hd_pos : 0 < d := by
    by_contra h0
    have hd0 : d = 0 := by omega
    have hcard_pos : 0 < Nat.card ((Fin t.rank → ℤ) ⧸ D.weightLattice) := by
      refine Nat.pos_of_ne_zero ?_
      have hne : D.weightLattice.toAddSubgroup.index ≠ 0 :=
        Int.submodule_toAddSubgroup_index_ne_zero_iff.mpr ⟨D.weightLatticeBasis.equivFun⟩
      have hcard : Nat.card ((Fin t.rank → ℤ) ⧸ D.weightLattice) =
          D.weightLattice.toAddSubgroup.index := by
        rw [← Submodule.natAbs_det_basis_change (Pi.basisFun ℤ (Fin t.rank)) D.weightLattice
          D.weightLatticeBasis, AddSubgroup.index_eq_natAbs_det (Pi.basisFun ℤ (Fin t.rank))
          D.weightLattice.toAddSubgroup D.weightLatticeBasis]
        rfl
      rwa [hcard]
    obtain ⟨p, hpgt, hp⟩ := Nat.exists_infinite_primes
      (Nat.card ((Fin t.rank → ℤ) ⧸ D.weightLattice) + 1)
    have hpdvd : p ∣ Nat.card ((Fin t.rank → ℤ) ⧸ D.weightLattice) :=
      hd_dvd_card p hp (by rw [hd0]; exact dvd_zero p)
    have hple := Nat.le_of_dvd hcard_pos hpdvd
    omega
  have hd_mem : (d : ℤ) ∈ I := by
    rw [hI_eq, Ideal.mem_span_singleton]
    exact Int.dvd_natAbs.mpr dvd_rfl
  rw [Ideal.mem_span_range_iff_exists_fun] at hd_mem
  obtain ⟨c₀, hc₀⟩ := hd_mem
  let c : Fin D.dim → Fin D.dim → ℤ := fun r s =>
    if D.weight r = D.weight s + (t.simplyConnectedRootDatum ht).root γ then c₀ (r, s) else 0
  have hc_sum : ∑ r, ∑ s, c r s * rootOperatorMatrix D γ r s = (d : ℤ) := by
    rw [← hc₀, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
    dsimp only [c]
    split_ifs with h
    · rfl
    · simp [rootOperatorMatrix_apply_eq_zero_of_weight_ne D γ h]
  refine ⟨d, c, hd_pos, hd_dvd_card, fun r s h => ite_eq_right h, fun A _ u => ?_⟩
  have hcast : ∑ r : Fin D.dim, ∑ s : Fin D.dim,
      (c r s : A) * (((D.rootSubgroupPoints γ A (ofAdd u) :
        Matrix.GeneralLinearGroup (Fin D.dim) A) : Matrix (Fin D.dim) (Fin D.dim) A) r s) =
      (∑ r : Fin D.dim, ∑ s : Fin D.dim, (c r s : A) * (rootOperatorMatrix D γ r s : A)) * u := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun s _ => ?_
    by_cases h : D.weight r = D.weight s + (t.simplyConnectedRootDatum ht).root γ
    · rw [rootSubgroupPoints_apply_of_weight_eq_add D A γ u h, mul_assoc]
    · simp [c, h]
  rw [hcast]
  have hsumA : ∑ r : Fin D.dim, ∑ s : Fin D.dim, (c r s : A) * (rootOperatorMatrix D γ r s : A) =
      (d : A) := by
    have := congrArg (Int.cast : ℤ → A) hc_sum
    simpa [Int.cast_sum, Int.cast_mul] using this
  rw [hsumA]

end BigCellAndIwasawa

end AlgebraicGeometry.Parahoric
