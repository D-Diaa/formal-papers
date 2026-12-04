module

public import PaperLib.AlgebraicTopology.Cohomology.Reduced
public import TauCeti.Topology.Homotopy.LusternikSchnirelmann.CupLength
public import TauCeti.Topology.WedgeSum

import PaperLib.AlgebraicTopology.SingularHomology.WedgeSum
import TauCeti.AlgebraicTopology.Cohomology.Additivity.Relative
import TauCeti.AlgebraicTopology.Cohomology.Excision

/-!
# Unconditional Wedge-Sum Products and Orthogonal Cup Structure in Singular Cohomology

Unlike singular homology—which requires Grothendieck's axiom `AB4` to commute homology with
infinite wedge sums—singular cohomology converts disjoint unions of pairs into products in
`ModuleCat.{v} k`, which are unconditionally exact over every ring `k`. Consequently, for any
`v`-small family `(X j, x j)` (`j : J`) of pointed spaces whose basepoints `{x j}` are closed and
admit open neighborhoods `U j` strong deformation retracting onto `{x j}`, the pointed pullbacks
along `TauCeti.WedgeSum.incl x j` form a limit fan in `ModuleCat.{v} k` in every degree `n : ℕ`
(including `n = 0` and empty `J`), yielding:

- categorical and concrete `k`-linear product decompositions
  `H̃ⁿ(⋁ j, X j; R, M) ≅ ∏ᶜ j, H̃ⁿ(X j; R, M)` and
  `H̃ⁿ(⋁ j, X j; R, M) ≃ₗ[k] ∀ j, H̃ⁿ(X j; R, M)`;
- positive-degree ordinary equivalences `H^{m+1}(⋁ j, X j; R, M) ≃ₗ[k] ∀ j, H^{m+1}(X j; R, M)`;
- coordinatewise cup products in positive degrees and vanishing of cross-summand cup products
  `p_{j₁}^*(a) ⌣ p_{j₂}^*(b) = 0` (`j₁ ≠ j₂`);
- the Lusternik–Schnirelmann cup-length supremum formula
  `lsCupLength (WedgeSum x) k = ⨆ j, lsCupLength (X j) k`.

## Main declarations

- `TauCeti.WedgeSum.isLimitFanReducedSingularCohomology`,
  `TauCeti.WedgeSum.reducedSingularCohomologyIso`,
  `TauCeti.WedgeSum.reducedSingularCohomologyPiEquiv`,
  `TauCeti.WedgeSum.singularCohomologySuccPiEquiv`: unconditional categorical limit fan, categorical
  product isomorphism, and `k`-linear product equivalences in all degrees `n ≥ 0` and positive
  ordinary degrees `m + 1`.
- `TauCeti.WedgeSum.reducedSingularCohomologyPiEquiv_singularCup`,
  `TauCeti.WedgeSum.singularCohomologySuccPiEquiv_singularCup`,
  `TauCeti.WedgeSum.singularCup_proj_eq_zero_of_ne`,
  `TauCeti.WedgeSum.lsCupLength_eq_iSup`: coordinatewise positive-degree cup products, cross-summand
  cup vanishing, and wedge-sum Lusternik–Schnirelmann cup-length supremum formula.
-/

public section

noncomputable section

open CategoryTheory Limits MonoidalCategory AlgebraicTopology Topology Set

universe w v u

namespace TauCeti

namespace WedgeSum

section ProductDecomposition

section CohomologyExcision

variable {C : Type u} [Category.{v} C] [HasCoproducts.{w} C] [Abelian C]
  (R : C) (k : Type*) [Ring k] [Linear k C] (M : C)
  {J : Type w} {X : J → Type w} [∀ j, TopologicalSpace (X j)] (x : ∀ j, X j)

private lemma isIso_singularCohomologyMap_ofSubset_of_homotopyEquiv
    {Y : TopCat.{w}} {B N : Set Y} (hBN : Set.MapsTo (𝟙 Y) B N)
    (e : ContinuousMap.HomotopyEquiv ↥B ↥N)
    (he : ∀ b : ↥B, (e.toFun b : Y) = b.1) (n : ℕ) :
    IsIso (TopPair.singularCohomologyMap (R := R) (k := k) (M := M)
      (TopPair.ofSubsetMap (𝟙 Y) hBN) n) := by
  let f := TopPair.ofSubsetMap (𝟙 Y) hBN
  have hfst (m : ℕ) : IsIso (TopCat.singularCohomologyMap (R := R) (k := k) (M := M)
      (TopPair.Hom.fst f) m) := by
    have hf1 : TopPair.Hom.fst f = 𝟙 Y := TopPair.ofSubsetMap_fst (𝟙 Y) hBN
    have hf_iso : IsIso (TopPair.Hom.fst f) := hf1 ▸ inferInstanceAs (IsIso (𝟙 Y))
    exact (TauCeti.singularCohomologyFunctor R k M m).map_isIso (TopPair.Hom.fst f).op
  have hsnd (m : ℕ) : IsIso (TopCat.singularCohomologyMap (R := R) (k := k) (M := M)
      (TopPair.Hom.snd f) m) := by
    have hf2 : TopPair.Hom.snd f = (TopCat.ofHom e.toFun :
        (TopPair.ofSubset B).snd ⟶ (TopPair.ofSubset N).snd) := by
      ext b
      exact Subtype.ext ((TopPair.ofSubsetMap_snd_apply (𝟙 Y) hBN b).trans (he b).symm)
    rw [hf2]
    exact e.isIso_singularCohomologyMap R k M m
  exact TopPair.isIso_singularCohomologyMap_of_forall_isIso f hfst hsnd n

private lemma isIso_singularCohomologyMap_wedgeQuot_nbhd
    (hclosed : ∀ j, IsClosed ({x j} : Set (X j)))
    {U : ∀ j, Set (X j)} (hUo : ∀ j, IsOpen (U j)) (hxU : ∀ j, x j ∈ U j) (n : ℕ) :
    IsIso (TopPair.singularCohomologyMap (R := R) (k := k) (M := M)
      (TopPair.ofSubsetMap (TopCat.ofHom (sigmaQuot x))
        (B := (sigmaNbhdSet U : Set (TopCat.of (Σ j, X j))))
        (B' := (Set.range (subtypeVal hxU) : Set (TopCat.of (WedgeSum x))))
        (mapsTo_sigmaQuot_sigmaNbhdSet x hxU)) n) := by
  let S : TopCat.{w} := TopCat.of (Σ j, X j)
  let W : TopCat.{w} := TopCat.of (WedgeSum x)
  let Bw : Set W := ({base x} : Set (WedgeSum x))
  let Vw : Set W := Set.range (subtypeVal hxU)
  let As : Set S := sigmaBaseSet x
  let Us : Set S := sigmaNbhdSet U
  have hqU : Set.MapsTo (TopCat.ofHom (sigmaQuot x)) Us Vw :=
    mapsTo_sigmaQuot_sigmaNbhdSet x hxU
  have hqAc : Set.MapsTo (TopCat.ofHom (sigmaQuot x)) Asᶜ Bwᶜ :=
    mapsTo_sigmaQuot_compl_sigmaBaseSet x
  have hexc_SX : IsIso (TopPair.singularCohomologyMap (R := R) (k := k) (M := M)
      (TopPair.excisionMap Asᶜ Us) n) :=
    TopPair.isIso_singularCohomologyMap_excisionMap_compl R k M Us As
      ((isClosed_sigmaBaseSet x hclosed).closure_eq.trans_subset
        ((sigmaBaseSet_subset_sigmaNbhdSet x hxU).trans_eq
          (isOpen_sigmaNbhdSet hUo).interior_eq.symm)) n
  have hexc_W : IsIso (TopPair.singularCohomologyMap (R := R) (k := k) (M := M)
      (TopPair.excisionMap Bwᶜ Vw) n) :=
    TopPair.isIso_singularCohomologyMap_excisionMap_compl R k M Vw Bw
      ((isClosed_singleton_base x hclosed).closure_eq.trans_subset
        ((Set.singleton_subset_iff.2 (base_mem_range_subtypeVal hxU)).trans_eq
          (isOpenEmbedding_subtypeVal hxU hUo).isOpen_range.interior_eq.symm)) n
  let q_exc := TopPair.interPairMap (TopCat.ofHom (sigmaQuot x)) hqAc hqU
  have : IsIso q_exc := isIso_interPairMap_sigmaQuot x hclosed hxU hqAc hqU
  have hq_exc_H : IsIso (TopPair.singularCohomologyMap (R := R) (k := k) (M := M) q_exc n) :=
    (TopPair.singularCohomologyFunctor R k M n).map_isIso q_exc.op
  have hsq_exc := congrArg (TopPair.singularCohomologyMap (R := R) (k := k) (M := M) · n)
    (TopPair.interPairMap_comp_excisionMap (TopCat.ofHom (sigmaQuot x)) hqAc hqU)
  simp only [TopPair.singularCohomologyMap_comp] at hsq_exc
  exact IsIso.of_isIso_fac_right hsq_exc.symm

private lemma isIso_singularCohomologyMap_wedgeQuot_base
    (hclosed : ∀ j, IsClosed ({x j} : Set (X j)))
    {U : ∀ j, Set (X j)} (hUo : ∀ j, IsOpen (U j)) (hxU : ∀ j, x j ∈ U j)
    (hU : ∀ j, Nonempty
      ((ContinuousMap.id (U j)).HomotopyRel (.const (U j) ⟨x j, hxU j⟩) {⟨x j, hxU j⟩}))
    (n : ℕ) :
    IsIso (TopPair.singularCohomologyMap (R := R) (k := k) (M := M)
      (TopPair.ofSubsetMap (TopCat.ofHom (sigmaQuot x))
        (B := (sigmaBaseSet x : Set (TopCat.of (Σ j, X j))))
        (B' := ({base x} : Set (TopCat.of (WedgeSum x))))
        (mapsTo_sigmaQuot_sigmaBaseSet x)) n) := by
  let S : TopCat.{w} := TopCat.of (Σ j, X j)
  let W : TopCat.{w} := TopCat.of (WedgeSum x)
  let Bw : Set W := ({base x} : Set (WedgeSum x))
  let Vw : Set W := Set.range (subtypeVal hxU)
  let As : Set S := sigmaBaseSet x
  let Us : Set S := sigmaNbhdSet U
  have hqA : Set.MapsTo (TopCat.ofHom (sigmaQuot x)) As Bw :=
    mapsTo_sigmaQuot_sigmaBaseSet x
  have hqU : Set.MapsTo (TopCat.ofHom (sigmaQuot x)) Us Vw :=
    mapsTo_sigmaQuot_sigmaNbhdSet x hxU
  have hAU : Set.MapsTo (𝟙 S) As Us := fun _ hp ↦ sigmaBaseSet_subset_sigmaNbhdSet x hxU hp
  have hBV : Set.MapsTo (𝟙 W) Bw Vw :=
    fun _ hp ↦ (Set.mem_singleton_iff.1 hp).symm ▸ base_mem_range_subtypeVal hxU
  have hq_UV := isIso_singularCohomologyMap_wedgeQuot_nbhd R k M x hclosed hUo hxU n
  have hinc_SX : IsIso (TopPair.singularCohomologyMap (R := R) (k := k) (M := M)
      (TopPair.ofSubsetMap (𝟙 S) hAU) n) :=
    isIso_singularCohomologyMap_ofSubset_of_homotopyEquiv R k M hAU
      (sigmaBaseSetHomotopyEquivNbhdSet x hxU hU)
      (sigmaBaseSetHomotopyEquivNbhdSet_toFun_val x hxU hU) n
  have hW_contr : ContractibleSpace (WedgeSum fun j ↦ (⟨x j, hxU j⟩ : U j)) :=
    contractibleSpace hU
  have hV_contr : ContractibleSpace ↥Vw :=
    (isOpenEmbedding_subtypeVal hxU hUo).isEmbedding.toHomeomorph.symm.contractibleSpace
  let eBV : ContinuousMap.HomotopyEquiv ↥Bw ↥Vw :=
    { toFun := ContinuousMap.inclusion fun _ hp ↦ hBV hp
      invFun := .const _ ⟨base x, rfl⟩
      left_inv := by
        have hc : (ContinuousMap.const _ (⟨base x, rfl⟩ : ↥Bw)).comp
            (ContinuousMap.inclusion fun _ hp ↦ hBV hp) = .id _ :=
          ContinuousMap.ext fun y ↦ Subtype.ext y.2.symm
        exact hc ▸ ContinuousMap.Homotopic.refl _
      right_inv := by
        obtain ⟨v₀, ⟨Hv⟩⟩ := id_nullhomotopic ↥Vw
        let γ := (PathConnectedSpace.joined v₀ ⟨base x, base_mem_range_subtypeVal hxU⟩).somePath
        let Hγ : (ContinuousMap.const ↥Vw v₀).Homotopy
            ((ContinuousMap.inclusion fun _ hp ↦ hBV hp).comp
              (ContinuousMap.const ↥Vw (⟨base x, rfl⟩ : ↥Bw))) :=
          { toFun := fun p ↦ γ p.1
            continuous_toFun := γ.continuous.comp continuous_fst
            map_zero_left := fun _ ↦ γ.source
            map_one_left := fun _ ↦ γ.target }
        exact ⟨(Hv.trans Hγ).symm⟩ }
  have hinc_W : IsIso (TopPair.singularCohomologyMap (R := R) (k := k) (M := M)
      (TopPair.ofSubsetMap (𝟙 W) hBV) n) :=
    isIso_singularCohomologyMap_ofSubset_of_homotopyEquiv R k M hBV eBV (fun _ ↦ rfl) n
  have hsq : TopPair.ofSubsetMap (TopCat.ofHom (sigmaQuot x)) hqA ≫ TopPair.ofSubsetMap (𝟙 W) hBV =
      TopPair.ofSubsetMap (𝟙 S) hAU ≫ TopPair.ofSubsetMap (TopCat.ofHom (sigmaQuot x)) hqU :=
    TopPair.ofSubsetMap_comp_ofSubsetMap_eq hqA hBV hAU hqU
      ((Category.comp_id (TopCat.ofHom (sigmaQuot x))).trans
        (Category.id_comp (TopCat.ofHom (sigmaQuot x))).symm)
  have hsq_H := congrArg (TopPair.singularCohomologyMap (R := R) (k := k) (M := M) · n) hsq
  simp only [TopPair.singularCohomologyMap_comp] at hsq_H
  exact IsIso.of_isIso_fac_left hsq_H

end CohomologyExcision

section CohomologyLimit

variable {C : Type u} [Category.{v} C] [HasCoproducts.{w} C] [Abelian C]
  (R : C) (k : Type*) [Ring k] [Linear k C] (M : C)
  {J : Type w} [Small.{v} J]
  {X : J → Type w} [∀ j, TopologicalSpace (X j)] (x : ∀ j, X j)

private def isLimitFanOfIso {D : Type*} [Category D] {ι : Type*}
    {F G : ι → D} {P Q : D} {p : ∀ i, P ⟶ F i} {q : ∀ i, Q ⟶ G i}
    (hl : IsLimit (Fan.mk P p)) (e₀ : P ≅ Q) (e : ∀ i, F i ≅ G i)
    (hw : ∀ i, p i ≫ (e i).hom = e₀.hom ≫ q i) :
    IsLimit (Fan.mk Q q) :=
  Fan.IsLimit.mk _
    (fun s ↦ hl.lift (Fan.mk s.pt fun i ↦ s.proj i ≫ (e i).inv) ≫ e₀.hom)
    (fun s i ↦ by
      have hfac : hl.lift (Fan.mk s.pt fun j ↦ s.proj j ≫ (e j).inv) ≫ p i =
          s.proj i ≫ (e i).inv :=
        hl.fac (Fan.mk s.pt fun j ↦ s.proj j ≫ (e j).inv) ⟨i⟩
      change (hl.lift (Fan.mk s.pt fun j ↦ s.proj j ≫ (e j).inv) ≫ e₀.hom) ≫ q i = s.proj i
      rw [Category.assoc, ← hw i, ← Category.assoc, hfac, Category.assoc,
        Iso.inv_hom_id, Category.comp_id])
    (fun s m hm ↦ by
      rw [← Iso.comp_inv_eq]
      refine hl.hom_ext fun ⟨i⟩ ↦ ?_
      have hfac : hl.lift (Fan.mk s.pt fun j ↦ s.proj j ≫ (e j).inv) ≫ p i =
          s.proj i ≫ (e i).inv :=
        hl.fac (Fan.mk s.pt fun j ↦ s.proj j ≫ (e j).inv) ⟨i⟩
      have hmi : m ≫ q i = s.proj i := hm i
      change (m ≫ e₀.inv) ≫ p i =
        hl.lift (Fan.mk s.pt fun j ↦ s.proj j ≫ (e j).inv) ≫ p i
      rw [hfac, Category.assoc, ← hmi, Category.assoc]
      congr 1
      rw [Iso.inv_comp_eq, ← Category.assoc, ← hw i, Category.assoc,
        Iso.hom_inv_id, Category.comp_id])

private def isLimitFanPairBaseSet (n : ℕ) :
    IsLimit (Fan.mk ((TopPair.ofSubset (X := TopCat.of (Σ j, X j))
        (sigmaBaseSet x)).singularCohomology R k M n)
      (fun j : J ↦ TopPair.singularCohomologyMap
        (TopPair.ofSubsetMap (TopCat.sigmaι (fun j ↦ TopCat.of (X j)) j)
          (mapsTo_sigmaι_sigmaBaseSet x j)) n) :
      Fan fun j : J ↦
        (TopPair.ofSubset ({x j} : Set (TopCat.of (X j)))).singularCohomology R k M n) := by
  let P : J → TopPair.{w} := fun j ↦ TopPair.ofSubset ({x j} : Set (TopCat.of (X j)))
  have : IsIso (sigmaPairToBaseSetPair x) := isIso_sigmaPairToBaseSetPair x
  have : IsIso (TopPair.singularCohomologyMap (R := R) (k := k) (M := M)
      (sigmaPairToBaseSetPair x) n) :=
    (TopPair.singularCohomologyFunctor R k M n).map_isIso (sigmaPairToBaseSetPair x).op
  exact isLimitFanOfIso (TauCeti.TopPair.isLimitFanSingularCohomology P C R k M n)
    (asIso (TopPair.singularCohomologyMap (R := R) (k := k) (M := M)
      (sigmaPairToBaseSetPair x) n)).symm
    (fun _ ↦ Iso.refl _)
    fun j ↦ by
      rw [Iso.refl_hom, Category.comp_id, Iso.symm_hom, asIso_inv, IsIso.eq_inv_comp,
        ← TopPair.singularCohomologyMap_comp,
        sigmaι_comp_sigmaPairToBaseSetPair x j (mapsTo_sigmaι_sigmaBaseSet x j)]

/-- **Unconditional categorical product decomposition of reduced singular cohomology on good wedge
sums.** Let `C` be any `k`-linear abelian category with `w`-small coproducts (requiring no `AB4`
exactness hypothesis on coproducts in `C`), and let `(X j, x j)` (`j : J`, with `[Small.{v} J]`) be
an indexed family of pointed spaces in which every singleton `{x j}` is closed and admits an open
neighborhood `U j` that strong deformation retracts onto `{x j}`. Then in every degree `n : ℕ`
(including `n = 0` and empty `J`), the pointed pullbacks along `WedgeSum.incl x j` exhibit
`H̃ⁿ(WedgeSum x; R, M)` as the categorical product of `(H̃ⁿ(X j; R, M))_{j : J}` in
`ModuleCat.{v} k`. -/
def isLimitFanReducedSingularCohomology
    (hclosed : ∀ j, IsClosed ({x j} : Set (X j)))
    {U : ∀ j, Set (X j)} (hUo : ∀ j, IsOpen (U j)) (hxU : ∀ j, x j ∈ U j)
    (hU : ∀ j, Nonempty
      ((ContinuousMap.id (U j)).HomotopyRel (.const (U j) ⟨x j, hxU j⟩) {⟨x j, hxU j⟩}))
    (n : ℕ) :
    IsLimit (Fan.mk ((TopCat.of (WedgeSum x)).reducedSingularCohomology R k M n)
      (fun j : J ↦ TopCat.reducedSingularCohomologyMap (TopCat.ofHom (incl x j)) n) :
      Fan fun j : J ↦ (TopCat.of (X j)).reducedSingularCohomology R k M n) := by
  have hqA : Set.MapsTo (TopCat.ofHom (sigmaQuot x))
      (sigmaBaseSet x : Set (TopCat.of (Σ j, X j)))
      ({base x} : Set (TopCat.of (WedgeSum x))) :=
    mapsTo_sigmaQuot_sigmaBaseSet x
  have hq_iso : IsIso (TopPair.singularCohomologyMap (R := R) (k := k) (M := M)
      (TopPair.ofSubsetMap (TopCat.ofHom (sigmaQuot x)) hqA) n) :=
    isIso_singularCohomologyMap_wedgeQuot_base R k M x hclosed hUo hxU hU n
  let hl_W : IsLimit (Fan.mk
      ((TopPair.ofSubset ({base x} : Set (TopCat.of (WedgeSum x)))).singularCohomology R k M n)
      (fun j : J ↦ TopPair.singularCohomologyMap
        (TopPair.ofSubsetMap (TopCat.ofHom (incl x j))
          (Set.mapsTo_singleton.2 (Set.mem_singleton_iff.2 (incl_apply_self j)))) n)) :=
    isLimitFanOfIso (isLimitFanPairBaseSet R k M x n)
      (asIso (TopPair.singularCohomologyMap (R := R) (k := k) (M := M)
        (TopPair.ofSubsetMap (TopCat.ofHom (sigmaQuot x)) hqA) n)).symm
      (fun _ ↦ Iso.refl _)
      fun j ↦ by
        rw [Iso.refl_hom, Category.comp_id, Iso.symm_hom, asIso_inv, IsIso.eq_inv_comp,
          ← TopPair.singularCohomologyMap_comp]
        congr 1
        apply TopPair.hom_ext_of_fst
        rw [TopPair.Hom.fst_comp, TopPair.ofSubsetMap_fst, TopPair.ofSubsetMap_fst,
          TopPair.ofSubsetMap_fst]
        exact TopCat.ext fun y ↦ sigmaQuot_apply x ⟨j, y⟩
  exact isLimitFanOfIso hl_W
    (reducedSingularCohomologyIsoOfSubsetSingleton R k M (base x) n)
    (fun j ↦ reducedSingularCohomologyIsoOfSubsetSingleton R k M (x j) n)
    fun j ↦ reducedSingularCohomologyIsoOfSubsetSingleton_hom_naturality R k M
      (incl x j) (incl_apply_self j) n

/-- **Categorical product isomorphism on reduced singular cohomology of a good wedge sum**:
`H̃ⁿ(WedgeSum x; R, M) ≅ ∏ᶜ j, H̃ⁿ(X j; R, M)` in `ModuleCat.{v} k`, valid unconditionally in every
degree `n : ℕ` (including `n = 0` and empty `J`). -/
def reducedSingularCohomologyIso
    (hclosed : ∀ j, IsClosed ({x j} : Set (X j)))
    {U : ∀ j, Set (X j)} (hUo : ∀ j, IsOpen (U j)) (hxU : ∀ j, x j ∈ U j)
    (hU : ∀ j, Nonempty
      ((ContinuousMap.id (U j)).HomotopyRel (.const (U j) ⟨x j, hxU j⟩) {⟨x j, hxU j⟩}))
    (n : ℕ) :
    (TopCat.of (WedgeSum x)).reducedSingularCohomology R k M n ≅
      ∏ᶜ fun j : J ↦ (TopCat.of (X j)).reducedSingularCohomology R k M n :=
  (limit.isoLimitCone ⟨_,
    isLimitFanReducedSingularCohomology R k M x hclosed hUo hxU hU n⟩).symm

/-- Projecting `TauCeti.WedgeSum.reducedSingularCohomologyIso` onto the `j`-th product factor
recovers the reduced cohomology pullback along `WedgeSum.incl x j`. -/
@[reassoc (attr := simp)]
theorem reducedSingularCohomologyIso_hom_π
    (hclosed : ∀ j, IsClosed ({x j} : Set (X j)))
    {U : ∀ j, Set (X j)} (hUo : ∀ j, IsOpen (U j)) (hxU : ∀ j, x j ∈ U j)
    (hU : ∀ j, Nonempty
      ((ContinuousMap.id (U j)).HomotopyRel (.const (U j) ⟨x j, hxU j⟩) {⟨x j, hxU j⟩}))
    (n : ℕ) (j : J) :
    (reducedSingularCohomologyIso R k M x hclosed hUo hxU hU n).hom ≫
        Pi.π (fun j : J ↦ (TopCat.of (X j)).reducedSingularCohomology R k M n) j =
      TopCat.reducedSingularCohomologyMap (TopCat.ofHom (incl x j)) n :=
  limit.isoLimitCone_inv_π
    ⟨_, isLimitFanReducedSingularCohomology R k M x hclosed hUo hxU hU n⟩ ⟨j⟩

/-- Following `(TauCeti.WedgeSum.reducedSingularCohomologyIso).inv` by pullback along
`WedgeSum.incl x j` recovers `Pi.π _ j`. -/
@[reassoc (attr := simp)]
theorem reducedSingularCohomologyIso_inv_incl
    (hclosed : ∀ j, IsClosed ({x j} : Set (X j)))
    {U : ∀ j, Set (X j)} (hUo : ∀ j, IsOpen (U j)) (hxU : ∀ j, x j ∈ U j)
    (hU : ∀ j, Nonempty
      ((ContinuousMap.id (U j)).HomotopyRel (.const (U j) ⟨x j, hxU j⟩) {⟨x j, hxU j⟩}))
    (n : ℕ) (j : J) :
    (reducedSingularCohomologyIso R k M x hclosed hUo hxU hU n).inv ≫
        TopCat.reducedSingularCohomologyMap (TopCat.ofHom (incl x j)) n =
      Pi.π (fun j : J ↦ (TopCat.of (X j)).reducedSingularCohomology R k M n) j :=
  limit.isoLimitCone_hom_π
    ⟨_, isLimitFanReducedSingularCohomology R k M x hclosed hUo hxU hU n⟩ ⟨j⟩

private def limitFanPiEquiv {Z : J → ModuleCat.{v} k} {P : ModuleCat.{v} k}
    {p : ∀ j, P ⟶ Z j} (hl : IsLimit (Fan.mk P p)) :
    P ≃ₗ[k] (∀ j, Z j) :=
  let eS : Shrink.{v} (∀ j, Z j) ≃ₗ[k] (∀ j, Z j) := Shrink.linearEquiv k (∀ j, Z j)
  let S : ModuleCat.{v} k := ModuleCat.of k (Shrink.{v} (∀ j, Z j))
  let q : ∀ j, S ⟶ Z j := fun j ↦ ModuleCat.ofHom ((LinearMap.proj j).comp eS.toLinearMap)
  LinearEquiv.ofLinearMap
    (LinearMap.pi fun j ↦ (p j).hom)
    ((hl.lift (Fan.mk S q)).hom.comp eS.symm.toLinearMap)
    (LinearMap.ext fun f ↦ funext fun j ↦ by
      have hfac := ConcreteCategory.congr_hom (hl.fac (Fan.mk S q) ⟨j⟩) (eS.symm f)
      have heq : (q j) (eS.symm f) = f j := congrFun (eS.apply_symm_apply f) j
      exact hfac.trans heq)
    (LinearMap.ext fun y ↦ by
      let g : P ⟶ S := ModuleCat.ofHom (eS.symm.toLinearMap.comp (LinearMap.pi fun j ↦ (p j).hom))
      have hg : g ≫ hl.lift (Fan.mk S q) = 𝟙 P := by
        refine hl.hom_ext fun ⟨j⟩ ↦ ?_
        rw [Category.assoc, hl.fac (Fan.mk S q) ⟨j⟩, Category.id_comp]
        ext z
        exact congrFun (eS.apply_symm_apply fun i ↦ p i z) j
      exact ConcreteCategory.congr_hom hg y)

/-- **Concrete `k`-linear product equivalence on reduced singular cohomology of a good wedge sum**:
`H̃ⁿ(WedgeSum x; R, M) ≃ₗ[k] ∀ j, H̃ⁿ(X j; R, M)` in every degree `n : ℕ` (including `n = 0` and
empty `J`), sending `α` to `fun j ↦ (incl x j)^*(α)`. -/
def reducedSingularCohomologyPiEquiv
    (hclosed : ∀ j, IsClosed ({x j} : Set (X j)))
    {U : ∀ j, Set (X j)} (hUo : ∀ j, IsOpen (U j)) (hxU : ∀ j, x j ∈ U j)
    (hU : ∀ j, Nonempty
      ((ContinuousMap.id (U j)).HomotopyRel (.const (U j) ⟨x j, hxU j⟩) {⟨x j, hxU j⟩}))
    (n : ℕ) :
    (TopCat.of (WedgeSum x)).reducedSingularCohomology R k M n ≃ₗ[k]
      (∀ j : J, (TopCat.of (X j)).reducedSingularCohomology R k M n) :=
  limitFanPiEquiv k (isLimitFanReducedSingularCohomology R k M x hclosed hUo hxU hU n)

/-- Coordinate evaluation of `TauCeti.WedgeSum.reducedSingularCohomologyPiEquiv` at `j : J`. -/
@[simp, grind =]
theorem reducedSingularCohomologyPiEquiv_apply
    (hclosed : ∀ j, IsClosed ({x j} : Set (X j)))
    {U : ∀ j, Set (X j)} (hUo : ∀ j, IsOpen (U j)) (hxU : ∀ j, x j ∈ U j)
    (hU : ∀ j, Nonempty
      ((ContinuousMap.id (U j)).HomotopyRel (.const (U j) ⟨x j, hxU j⟩) {⟨x j, hxU j⟩}))
    (n : ℕ) (α : (TopCat.of (WedgeSum x)).reducedSingularCohomology R k M n) (j : J) :
    reducedSingularCohomologyPiEquiv R k M x hclosed hUo hxU hU n α j =
      TopCat.reducedSingularCohomologyMap (TopCat.ofHom (incl x j)) n α :=
  (rfl)

/-- Pulling back `(reducedSingularCohomologyPiEquiv).symm f` along `WedgeSum.incl x j` recovers
`f j`. -/
@[simp, grind =]
theorem reducedSingularCohomologyMap_incl_piEquiv_symm
    (hclosed : ∀ j, IsClosed ({x j} : Set (X j)))
    {U : ∀ j, Set (X j)} (hUo : ∀ j, IsOpen (U j)) (hxU : ∀ j, x j ∈ U j)
    (hU : ∀ j, Nonempty
      ((ContinuousMap.id (U j)).HomotopyRel (.const (U j) ⟨x j, hxU j⟩) {⟨x j, hxU j⟩}))
    (n : ℕ) (f : ∀ j : J, (TopCat.of (X j)).reducedSingularCohomology R k M n) (j : J) :
    TopCat.reducedSingularCohomologyMap (TopCat.ofHom (incl x j)) n
        ((reducedSingularCohomologyPiEquiv R k M x hclosed hUo hxU hU n).symm f) = f j := by
  simpa using
    congrFun ((reducedSingularCohomologyPiEquiv R k M x hclosed hUo hxU hU n).apply_symm_apply f) j

/-- **Positive-degree `k`-linear product equivalence on ordinary singular cohomology of a good
wedge sum**: `H^{m+1}(WedgeSum x; R, M) ≃ₗ[k] ∀ j, H^{m+1}(X j; R, M)`. -/
def singularCohomologySuccPiEquiv
    (hclosed : ∀ j, IsClosed ({x j} : Set (X j)))
    {U : ∀ j, Set (X j)} (hUo : ∀ j, IsOpen (U j)) (hxU : ∀ j, x j ∈ U j)
    (hU : ∀ j, Nonempty
      ((ContinuousMap.id (U j)).HomotopyRel (.const (U j) ⟨x j, hxU j⟩) {⟨x j, hxU j⟩}))
    (m : ℕ) :
    (TopCat.of (WedgeSum x)).singularCohomology R k M (m + 1) ≃ₗ[k]
      (∀ j : J, (TopCat.of (X j)).singularCohomology R k M (m + 1)) :=
  reducedSingularCohomologyPiEquiv R k M x hclosed hUo hxU hU (m + 1)

/-- Coordinate evaluation of `TauCeti.WedgeSum.singularCohomologySuccPiEquiv` at `j : J`. -/
@[simp, grind =]
theorem singularCohomologySuccPiEquiv_apply
    (hclosed : ∀ j, IsClosed ({x j} : Set (X j)))
    {U : ∀ j, Set (X j)} (hUo : ∀ j, IsOpen (U j)) (hxU : ∀ j, x j ∈ U j)
    (hU : ∀ j, Nonempty
      ((ContinuousMap.id (U j)).HomotopyRel (.const (U j) ⟨x j, hxU j⟩) {⟨x j, hxU j⟩}))
    (m : ℕ) (α : (TopCat.of (WedgeSum x)).singularCohomology R k M (m + 1)) (j : J) :
    singularCohomologySuccPiEquiv R k M x hclosed hUo hxU hU m α j =
      TopCat.singularCohomologyMap (TopCat.ofHom (incl x j)) (m + 1) α :=
  (rfl)

/-- Pulling back `(singularCohomologySuccPiEquiv).symm f` along `WedgeSum.incl x j` recovers
`f j`. -/
@[simp, grind =]
theorem singularCohomologyMap_incl_succPiEquiv_symm
    (hclosed : ∀ j, IsClosed ({x j} : Set (X j)))
    {U : ∀ j, Set (X j)} (hUo : ∀ j, IsOpen (U j)) (hxU : ∀ j, x j ∈ U j)
    (hU : ∀ j, Nonempty
      ((ContinuousMap.id (U j)).HomotopyRel (.const (U j) ⟨x j, hxU j⟩) {⟨x j, hxU j⟩}))
    (m : ℕ) (f : ∀ j : J, (TopCat.of (X j)).singularCohomology R k M (m + 1)) (j : J) :
    TopCat.singularCohomologyMap (TopCat.ofHom (incl x j)) (m + 1)
        ((singularCohomologySuccPiEquiv R k M x hclosed hUo hxU hU m).symm f) = f j :=
  reducedSingularCohomologyMap_incl_piEquiv_symm R k M x
    hclosed hUo hxU hU (m + 1) f j

end CohomologyLimit

end ProductDecomposition

section CupStructure

variable {J : Type w} {X : J → Type w} [∀ j, TopologicalSpace (X j)] (x : ∀ j, X j)
  {k : Type w} [CommRing k]

/-- **Coordinatewise cup-product preservation under `reducedSingularCohomologyPiEquiv`** in positive
degrees `p ≠ 0`, `q ≠ 0` (`p + q = n`). -/
theorem reducedSingularCohomologyPiEquiv_singularCup
    (hclosed : ∀ j, IsClosed ({x j} : Set (X j)))
    {U : ∀ j, Set (X j)} (hUo : ∀ j, IsOpen (U j)) (hxU : ∀ j, x j ∈ U j)
    (hU : ∀ j, Nonempty
      ((ContinuousMap.id (U j)).HomotopyRel (.const (U j) ⟨x j, hxU j⟩) {⟨x j, hxU j⟩}))
    {p q n : ℕ} (hp : p ≠ 0) (hq : q ≠ 0) (h : p + q = n)
    (α : (TopCat.of (WedgeSum x)).singularCohomology
      (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) p)
    (β : (TopCat.of (WedgeSum x)).singularCohomology
      (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) q)
    (j : J) :
    reducedSingularCohomologyPiEquiv (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k))
        x hclosed hUo hxU hU n
        (((TopCat.of (WedgeSum x)).reducedSingularCohomologyπ _ k _ n)
          ((TopCat.of (WedgeSum x)).singularCup k (λ_ _).inv (λ_ _).hom p q n h α β)) j =
      ((TopCat.of (X j)).reducedSingularCohomologyπ _ k _ n)
        ((TopCat.of (X j)).singularCup k (λ_ _).inv (λ_ _).hom p q n h
          (TopCat.singularCohomologyMap (TopCat.ofHom (incl x j)) p α)
          (TopCat.singularCohomologyMap (TopCat.ofHom (incl x j)) q β)) := by
  obtain ⟨p', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp
  obtain ⟨q', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hq
  obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨p' + q' + 1, by omega⟩
  rw [reducedSingularCohomologyPiEquiv_apply, TopCat.reducedSingularCohomologyπ_succ,
    TopCat.reducedSingularCohomologyπ_succ, TopCat.reducedSingularCohomologyMap_succ]
  change TopCat.singularCohomologyMap (TopCat.ofHom (incl x j)) (n' + 1)
      ((TopCat.of (WedgeSum x)).singularCup k (λ_ _).inv (λ_ _).hom _ _ _ h α β) = _
  exact (TopCat.singularCup_naturality (TopCat.ofHom (incl x j)) k
    (λ_ _).inv (λ_ _).hom (p' + 1) (q' + 1) (n' + 1) h α β).symm

/-- **Coordinatewise cup-product preservation under `singularCohomologySuccPiEquiv`** for positive
degrees `p + 1` and `q + 1` (`(p + 1) + (q + 1) = m + 1`). -/
theorem singularCohomologySuccPiEquiv_singularCup
    (hclosed : ∀ j, IsClosed ({x j} : Set (X j)))
    {U : ∀ j, Set (X j)} (hUo : ∀ j, IsOpen (U j)) (hxU : ∀ j, x j ∈ U j)
    (hU : ∀ j, Nonempty
      ((ContinuousMap.id (U j)).HomotopyRel (.const (U j) ⟨x j, hxU j⟩) {⟨x j, hxU j⟩}))
    {p q m : ℕ} (h : (p + 1) + (q + 1) = m + 1)
    (α : (TopCat.of (WedgeSum x)).singularCohomology
      (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) (p + 1))
    (β : (TopCat.of (WedgeSum x)).singularCohomology
      (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) (q + 1))
    (j : J) :
    singularCohomologySuccPiEquiv (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k))
        x hclosed hUo hxU hU m
        ((TopCat.of (WedgeSum x)).singularCup k (λ_ _).inv (λ_ _).hom
          (p + 1) (q + 1) (m + 1) h α β) j =
      (TopCat.of (X j)).singularCup k (λ_ _).inv (λ_ _).hom (p + 1) (q + 1) (m + 1) h
        (singularCohomologySuccPiEquiv (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k))
          x hclosed hUo hxU hU p α j)
        (singularCohomologySuccPiEquiv (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k))
          x hclosed hUo hxU hU q β j) := by
  rw [singularCohomologySuccPiEquiv_apply, singularCohomologySuccPiEquiv_apply,
    singularCohomologySuccPiEquiv_apply]
  exact (TopCat.singularCup_naturality (TopCat.ofHom (incl x j)) k
    (λ_ _).inv (λ_ _).hom (p + 1) (q + 1) (m + 1) h α β).symm

/-- **Cross-summand cup-product vanishing on good wedge sums.** For distinct summands `j₁ ≠ j₂` and
any positive-degree cohomology classes `a ∈ Hᵖ(X j₁; k)` and `b ∈ H^q(X j₂; k)` (`hp : p ≠ 0`,
`hq : q ≠ 0`, `h : p + q = n`), the cup product of their pullbacks along the summand collapse
retractions `WedgeSum.proj x j₁` and `WedgeSum.proj x j₂` vanishes identically in
`Hⁿ(WedgeSum x; k)`. -/
theorem singularCup_proj_eq_zero_of_ne
    (hclosed : ∀ j, IsClosed ({x j} : Set (X j)))
    {U : ∀ j, Set (X j)} (hUo : ∀ j, IsOpen (U j)) (hxU : ∀ j, x j ∈ U j)
    (hU : ∀ j, Nonempty
      ((ContinuousMap.id (U j)).HomotopyRel (.const (U j) ⟨x j, hxU j⟩) {⟨x j, hxU j⟩}))
    {j₁ j₂ : J} (hne : j₁ ≠ j₂)
    {p q n : ℕ} (hp : p ≠ 0) (hq : q ≠ 0) (h : p + q = n)
    (a : (TopCat.of (X j₁)).singularCohomology
      (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) p)
    (b : (TopCat.of (X j₂)).singularCohomology
      (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) q) :
    (TopCat.of (WedgeSum x)).singularCup k (λ_ _).inv (λ_ _).hom p q n h
      (TopCat.singularCohomologyMap (TopCat.ofHom (proj x j₁)) p a)
      (TopCat.singularCohomologyMap (TopCat.ofHom (proj x j₂)) q b) = 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨p + q - 1, by omega⟩
  let eqv := singularCohomologySuccPiEquiv (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k))
    x hclosed hUo hxU hU m
  apply eqv.injective
  rw [map_zero]
  ext j
  rw [Pi.zero_apply, singularCohomologySuccPiEquiv_apply,
    ← TopCat.singularCup_naturality (TopCat.ofHom (incl x j)) k (λ_ _).inv (λ_ _).hom p q (m + 1) h,
    ← ConcreteCategory.comp_apply, ← TopCat.singularCohomologyMap_comp,
    ← ConcreteCategory.comp_apply, ← TopCat.singularCohomologyMap_comp]
  by_cases hj1 : j = j₁
  · have hj2 : j ≠ j₂ := fun h2 ↦ hne (hj1.symm.trans h2)
    have hconst : TopCat.ofHom (incl x j) ≫ TopCat.ofHom (proj x j₂) =
        TopCat.ofHom (ContinuousMap.const (X j) (x j₂)) :=
      TopCat.ext fun y ↦ proj_incl_of_ne hj2 y
    have hnull : (TopCat.ofHom (ContinuousMap.const (X j) (x j₂)) :
        TopCat.of (X j) ⟶ TopCat.of (X j₂)).hom.Nullhomotopic :=
      ⟨x j₂, ContinuousMap.Homotopic.refl _⟩
    have hz : (TopCat.singularCohomologyMap (R := 𝟙_ (ModuleCat.{w} k)) (k := k)
        (M := 𝟙_ (ModuleCat.{w} k))
        (TopCat.ofHom (incl x j) ≫ TopCat.ofHom (proj x j₂)) q) b = 0 := by
      rw [hconst, TopCat.singularCohomologyMap_eq_zero_of_nullhomotopic hnull hq]
      rfl
    rw [hz, map_zero]
  · have hconst : TopCat.ofHom (incl x j) ≫ TopCat.ofHom (proj x j₁) =
        TopCat.ofHom (ContinuousMap.const (X j) (x j₁)) :=
      TopCat.ext fun y ↦ proj_incl_of_ne hj1 y
    have hnull : (TopCat.ofHom (ContinuousMap.const (X j) (x j₁)) :
        TopCat.of (X j) ⟶ TopCat.of (X j₁)).hom.Nullhomotopic :=
      ⟨x j₁, ContinuousMap.Homotopic.refl _⟩
    have hz : (TopCat.singularCohomologyMap (R := 𝟙_ (ModuleCat.{w} k)) (k := k)
        (M := 𝟙_ (ModuleCat.{w} k))
        (TopCat.ofHom (incl x j) ≫ TopCat.ofHom (proj x j₁)) p) a = 0 := by
      rw [hconst, TopCat.singularCohomologyMap_eq_zero_of_nullhomotopic hnull hp]
      rfl
    rw [hz, map_zero, LinearMap.zero_apply]

/-- **Lusternik–Schnirelmann cup-length supremum formula on good wedge sums**: over any commutative
ring `k`, the cup length of a wedge sum of well-pointed spaces equals the supremum of the cup
lengths of its summands (`0` when `J` is empty). -/
theorem lsCupLength_eq_iSup
    (hclosed : ∀ j, IsClosed ({x j} : Set (X j)))
    {U : ∀ j, Set (X j)} (hUo : ∀ j, IsOpen (U j)) (hxU : ∀ j, x j ∈ U j)
    (hU : ∀ j, Nonempty
      ((ContinuousMap.id (U j)).HomotopyRel (.const (U j) ⟨x j, hxU j⟩) {⟨x j, hxU j⟩})) :
    lsCupLength (WedgeSum x) k = ⨆ j : J, lsCupLength (X j) k := by
  refine le_antisymm ?_ (iSup_le fun j ↦ ?_)
  · refine lsCupLength_le_iff.mpr fun m d c hc hc0 ↦ ?_
    obtain ⟨d', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hc.degree_ne_zero
    let eqv := singularCohomologySuccPiEquiv (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k))
      x hclosed hUo hxU hU d'
    have hne : eqv c ≠ 0 := fun h0 ↦ hc0 (eqv.injective (h0.trans (map_zero eqv).symm))
    have hex : ∃ j : J, TopCat.singularCohomologyMap (TopCat.ofHom (incl x j)) (d' + 1) c ≠ 0 := by
      by_contra! hall
      exact hne (funext fun j ↦ (singularCohomologySuccPiEquiv_apply _ k _
        x hclosed hUo hxU hU d' c j).trans (hall j))
    obtain ⟨j, hj⟩ := hex
    exact (le_lsCupLength (hc.map (incl x j)) hj).trans
      (le_iSup (fun j : J ↦ lsCupLength (X j) k) j)
  · refine lsCupLength_le_of_injective (proj x j) fun d _ u v huv ↦ ?_
    have hret : TopCat.ofHom (incl x j) ≫ TopCat.ofHom (proj x j) = 𝟙 (TopCat.of (X j)) :=
      TopCat.ext fun y ↦ proj_incl_self j y
    have hmap := TopCat.singularCohomologyMap_comp (R := 𝟙_ (ModuleCat.{w} k)) (k := k)
      (M := 𝟙_ (ModuleCat.{w} k)) (TopCat.ofHom (incl x j)) (TopCat.ofHom (proj x j)) d
    rw [hret, TopCat.singularCohomologyMap_id] at hmap
    have hu : u = TopCat.singularCohomologyMap (TopCat.ofHom (incl x j)) d
        (TopCat.singularCohomologyMap (TopCat.ofHom (proj x j)) d u) :=
      ConcreteCategory.congr_hom hmap u
    have hv : v = TopCat.singularCohomologyMap (TopCat.ofHom (incl x j)) d
        (TopCat.singularCohomologyMap (TopCat.ofHom (proj x j)) d v) :=
      ConcreteCategory.congr_hom hmap v
    exact hu.trans ((congrArg _ huv).trans hv.symm)

end CupStructure

end WedgeSum

end TauCeti
