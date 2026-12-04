/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Topology.Compactness.Paracompact
public import PaperLib.AlgebraicTopology.SimplicialComplex.OpenNerveHomotopy.OpenConvex

import Mathlib.Topology.PartitionOfUnity
import TauCeti.Topology.Category.TopCat.ClosedEmbedding
import TauCeti.Topology.Category.TopCat.Pushout

/-!
# Weak Simplicial Replacement Space for Open Covers

Constructs the weak simplicial replacement `AbstractSimplicialComplex.NerveReplacement U hU` of an
open cover `U : ι → TopologicalSpace.Opens X`, together with its coordinate projections `piX` and
`piK`, the coinduced face-inclusion topology `instTopologicalSpaceNerveReplacement`, homotopy
extension helpers for `Sigma.map` and product cofibrations, and the partition-of-unity homotopy
equivalence `piX_homotopyEquiv` for paracompact Hausdorff spaces. All results are proved under
standard Lean axioms.

## Main definitions

- `AbstractSimplicialComplex.OpenNerve`: nerve of an indexed cover `U : ι → Opens X` in `TopCat`.
- `AbstractSimplicialComplex.NerveReplacement`: weak simplicial replacement
  `{(x, y) ∈ X × |N(U)| | ∀ i ∈ supp(y), x ∈ U i}`.
- `AbstractSimplicialComplex.FaceOpen`: finite intersection `⋂ i ∈ σ, U i` as a subtype of `X`.
- `AbstractSimplicialComplex.faceIncl`: canonical piece inclusion
  `U_σ × Δ^σ → NerveReplacement U hU`.
- `AbstractSimplicialComplex.instTopologicalSpaceNerveReplacement`: topology on
  `NerveReplacement U hU` coinduced by the piece inclusions `faceIncl U hU σ`.
- `AbstractSimplicialComplex.piX`, `AbstractSimplicialComplex.piK`: continuous coordinate
  projections to `X` and to the geometric realization `Realization (OpenNerve U hU)`.

## Main results

- `AbstractSimplicialComplex.isClosed_in_closed_subspace_of_iSup_coinduced`: closedness criterion
  inside a closed subspace of a space carrying an `iSup`-coinduced topology.
- `AbstractSimplicialComplex.hasHomotopyExtensionProperty_prod_univ`,
  `AbstractSimplicialComplex.hasHomotopyExtensionProperty_range_sigmaMap`: preservation of the
  homotopy extension property under products with `Set.univ` and `TopCat` coproducts.
- `AbstractSimplicialComplex.mem_faceOpen_iff`, `AbstractSimplicialComplex.faceIncl_apply`,
  `AbstractSimplicialComplex.continuous_faceIncl`,
  `AbstractSimplicialComplex.continuous_iff_faceIncl`, `AbstractSimplicialComplex.piX_apply`,
  `AbstractSimplicialComplex.piK_apply`: basic membership, continuity, and projection API.
- `AbstractSimplicialComplex.piX_homotopyEquiv`: on a paracompact Hausdorff space covered by `U`,
  `piX U hU` is a homotopy equivalence.

## References

- Allen Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, ISBN `0-521-79540-0`,
  Section 4G.
- Graeme Segal, *Classifying spaces and spectral sequences*, Publ. Math. IHÉS **34** (1968),
  105--112, `doi:10.1007/bf02684591`.
- James R. Munkres, *Topology*, 2nd ed., Prentice Hall, 2000, ISBN `0-13-181629-2`.

## Tags

simplicial complex, open cover, nerve, simplicial replacement, homotopy equivalence, paracompact
-/

public section

noncomputable section

open CategoryTheory ContinuousMap Limits Set TauCeti TauCeti.SetLike
open scoped Topology

namespace AbstractSimplicialComplex

universe u

section CoinducedHelpers

/-- Closedness criterion inside a closed subspace of a colimit / `iSup`-coinduced topology. -/
theorem isClosed_in_closed_subspace_of_iSup_coinduced {Y : Type*} {J : Type*}
    {D : J → Type*} [∀ j, TopologicalSpace (D j)] (g : ∀ j, D j → Y)
    [tY : TopologicalSpace Y]
    (htY : tY = ⨆ j, TopologicalSpace.coinduced (g j) inferInstance)
    {S : Set Y} (hS : IsClosed S) {F : Set S}
    (hF : ∀ j, IsClosed ((fun x : g j ⁻¹' S ↦ (⟨g j x.1, x.2⟩ : S)) ⁻¹' F)) :
    IsClosed F := by
  have hS_emb : Topology.IsClosedEmbedding (Subtype.val : S → Y) := hS.isClosedEmbedding_subtypeVal
  rw [hS_emb.isClosed_iff_image_isClosed, htY, isClosed_iSup_iff]
  intro j
  rw [isClosed_coinduced]
  have hpre : g j ⁻¹' (Subtype.val '' F) =
      Subtype.val '' ((fun x : g j ⁻¹' S ↦ (⟨g j x.1, x.2⟩ : S)) ⁻¹' F) := by
    ext d
    constructor
    · rintro ⟨⟨y, hyS⟩, hyF, hyd⟩
      change y = g j d at hyd
      have hdS : d ∈ g j ⁻¹' S := by
        change g j d ∈ S
        rw [← hyd]
        exact hyS
      refine ⟨⟨d, hdS⟩, ?_, rfl⟩
      change (⟨g j d, hdS⟩ : S) ∈ F
      have hsub : (⟨g j d, hdS⟩ : S) = ⟨y, hyS⟩ := Subtype.ext hyd.symm
      rwa [hsub]
    · rintro ⟨⟨d, hdS⟩, hdF, rfl⟩
      exact ⟨⟨g j d, hdS⟩, hdF, rfl⟩
  rw [hpre]
  have hg_cont : Continuous (g j) := by
    rw [continuous_iff_coinduced_le, htY]
    exact le_iSup (fun k ↦ TopologicalSpace.coinduced (g k) inferInstance) j
  exact (hS.preimage hg_cont).isClosedEmbedding_subtypeVal.isClosedMap _ (hF j)

private lemma isCoherentWith_range_of_iSup_coinduced {Y : Type*} {J : Type*}
    {D : J → Type*} [∀ j, TopologicalSpace (D j)] (g : ∀ j, D j → Y)
    [tY : TopologicalSpace Y]
    (htY : tY = ⨆ j, TopologicalSpace.coinduced (g j) inferInstance) :
    Topology.IsCoherentWith (Set.range fun j ↦ Set.range (g j)) := by
  refine Topology.IsCoherentWith.of_continuous_prop fun f hf ↦ ?_
  have hg_cont : ∀ j, Continuous (g j) := fun j ↦
    continuous_iff_coinduced_le.mpr (htY ▸ le_iSup (fun k ↦
      TopologicalSpace.coinduced (g k) inferInstance) j)
  rw [continuous_iff_coinduced_le, htY, coinduced_iSup]
  refine iSup_le fun j ↦ ?_
  rw [coinduced_compose, ← continuous_iff_coinduced_le]
  exact (hf _ (Set.mem_range_self j)).comp_continuous (hg_cont j) Set.mem_range_self

/-- Product with `Set.univ` preserves the homotopy extension property for closed subsets. -/
theorem hasHomotopyExtensionProperty_prod_univ {X Y : Type u} [TopologicalSpace X]
    [TopologicalSpace Y] {A : Set Y} (hA_closed : IsClosed A)
    (hA : HasHomotopyExtensionProperty A) :
    HasHomotopyExtensionProperty ((Set.univ : Set X) ×ˢ A) := by
  obtain ⟨r, hr, hr'⟩ := hA.exists_retraction
  refine hasHomotopyExtensionProperty_of_retraction (isClosed_univ.prod hA_closed)
    (r := ⟨fun q ↦ ((r (q.1, q.2.2)).1, (q.2.1, (r (q.1, q.2.2)).2)), by fun_prop⟩)
    (fun q ↦ ?_) (fun q hq ↦ ?_)
  · obtain h0 | hmem := mem_cylinderExtensionDomain_iff.mp (hr (q.1, q.2.2))
    · exact mem_cylinderExtensionDomain_iff.mpr (Or.inl h0)
    · exact mem_cylinderExtensionDomain_iff.mpr (Or.inr ⟨trivial, hmem⟩)
  · have hq' : (q.1, q.2.2) ∈ cylinderExtensionDomain A := by
      obtain h0 | ⟨_, hy⟩ := mem_cylinderExtensionDomain_iff.mp hq
      · exact mem_cylinderExtensionDomain_iff.mpr (Or.inl h0)
      · exact mem_cylinderExtensionDomain_iff.mpr (Or.inr hy)
    have hreq := hr' (q.1, q.2.2) hq'
    change ((r (q.1, q.2.2)).1, (q.2.1, (r (q.1, q.2.2)).2)) = q
    rw [hreq]

/-- Coproducts of closed cofibrations in `TopCat` have the homotopy extension property. -/
theorem hasHomotopyExtensionProperty_range_sigmaMap {J : Type u} {X Y : J → TopCat.{u}}
    (j : ∀ c, X c ⟶ Y c) (hj_closed : ∀ c, IsClosed (Set.range (j c)))
    (hj_hep : ∀ c, HasHomotopyExtensionProperty (Set.range (j c))) :
    HasHomotopyExtensionProperty (Set.range (Limits.Sigma.map j)) := by
  have hmem : ∀ c {y : Y c}, y ∈ Set.range (j c) →
      Sigma.ι Y c y ∈ Set.range (Limits.Sigma.map j) := by
    rintro c y ⟨x, hx⟩
    exact ⟨Sigma.ι X c x, by
      rw [← ConcreteCategory.comp_apply, Sigma.ι_map]
      exact congrArg (Sigma.ι Y c) hx⟩
  rw [hasHomotopyExtensionProperty_iff]
  intro W _ f H hH
  have hG : ∀ c, ∃ Gc : C(unitInterval × Y c, W),
      (∀ y, Gc (0, y) = f (Sigma.ι Y c y)) ∧
      ∀ (t : unitInterval) (y : Y c) (hy : y ∈ Set.range (j c)),
        Gc (t, y) = H (t, ⟨Sigma.ι Y c y, hmem c hy⟩) := by
    intro c
    let Hc : C(unitInterval × Set.range (j c), W) :=
      H.comp ⟨fun q ↦ (q.1, ⟨Sigma.ι Y c q.2.1, hmem c q.2.2⟩), by fun_prop⟩
    obtain ⟨Gc, hGc0, hGc⟩ := (hj_hep c).exists_extension_of_isClosed (hj_closed c)
      (f.comp (Sigma.ι Y c).hom) Hc fun a ↦ by
        obtain ⟨x, hx⟩ := a.2
        have ha_mem : Sigma.ι Y c (j c x) ∈ Set.range (Limits.Sigma.map j) := hmem c ⟨x, rfl⟩
        have hsub : (⟨Sigma.ι Y c a.1, hmem c a.2⟩ : Set.range (Limits.Sigma.map j)) =
            ⟨Sigma.ι Y c (j c x), ha_mem⟩ :=
          Subtype.ext (congrArg (Sigma.ι Y c) hx.symm)
        calc
          Hc (0, a) = H (0, ⟨Sigma.ι Y c (j c x), ha_mem⟩) :=
            congrArg (fun z ↦ H (0, z)) hsub
          _ = f (Sigma.ι Y c (j c x)) := hH _
          _ = (f.comp (Sigma.ι Y c).hom) a.1 :=
            congrArg (fun y ↦ f (Sigma.ι Y c y)) hx
    exact ⟨Gc, hGc0, fun t y hy ↦ hGc t ⟨y, hy⟩⟩
  choose Gc hGc0 hGc using hG
  refine ⟨TopCat.sigmaCylinderDesc Gc, fun q ↦ ?_, fun t a ↦ ?_⟩
  · obtain ⟨c, y, rfl⟩ := TopCat.exists_sigma_ι_eq Y q
    rw [TopCat.sigmaCylinderDesc_ι]
    exact hGc0 c y
  · obtain ⟨q, hq⟩ := a.2
    obtain ⟨c, x, rfl⟩ := TopCat.exists_sigma_ι_eq X q
    have ha : a.1 = Sigma.ι Y c (j c x) := by
      rw [← hq, ← ConcreteCategory.comp_apply, Sigma.ι_map, ConcreteCategory.comp_apply]
    have ha_sub : a = ⟨Sigma.ι Y c (j c x), hmem c ⟨x, rfl⟩⟩ := Subtype.ext ha
    rw [ha_sub, TopCat.sigmaCylinderDesc_ι]
    exact hGc c t (j c x) ⟨x, rfl⟩

end CoinducedHelpers

section ReplacementSpace

/-- Partition-of-unity barycentric weight vector in `ι →₀ ℝ`. -/
@[reducible]
private def poUnityFinsupp {X : Type*} [TopologicalSpace X] {ι : Type*}
    (ρ : PartitionOfUnity ι X Set.univ) (x : X) : ι →₀ ℝ :=
  Finsupp.onFinset (ρ.finsupport x) (fun i ↦ ρ i x) fun i (hi : ρ i x ≠ 0) ↦
    (ρ.mem_finsupport x).mpr hi

@[simp]
private lemma poUnityFinsupp_apply {X : Type*} [TopologicalSpace X] {ι : Type*}
    (ρ : PartitionOfUnity ι X Set.univ) (x : X) (i : ι) :
    poUnityFinsupp ρ x i = ρ i x :=
  Finsupp.onFinset_apply

variable {X : Type u} [TopologicalSpace X] {ι : Type u} (U : ι → TopologicalSpace.Opens X)
  (hU : ∀ i, ((U i : TopologicalSpace.Opens X) : Set X).Nonempty)

/-- Nerve of an indexed open cover `U : ι → Opens X` in `TopCat`. -/
abbrev OpenNerve (U : ι → TopologicalSpace.Opens X)
    (hU : ∀ i, ((U i : TopologicalSpace.Opens X) : Set X).Nonempty) :=
  openCoverNerve (X := TopCat.of X) U hU

/-- Weak simplicial replacement `{(x, y) ∈ X × |N(U)| | x ∈ U_i for all i ∈ supp(y)}`. -/
@[expose]
def NerveReplacement : Type u :=
  { p : X × Realization (OpenNerve U hU) // ∀ i ∈ p.2.1.support, p.1 ∈ U i }

/-- Intersection of open sets indexed by `σ : Finset ι`. -/
abbrev FaceOpen (σ : Finset ι) : Type u :=
  ↥((σ.inf U : TopologicalSpace.Opens X) : Set X)

/-- Membership in `σ.inf U` is pointwise membership in `U i` for `i ∈ σ`. -/
theorem mem_faceOpen_iff {σ : Finset ι} {x : X} :
    x ∈ ((σ.inf U : TopologicalSpace.Opens X) : Set X) ↔ ∀ i ∈ σ, x ∈ U i := by
  rw [TopologicalSpace.Opens.coe_finset_inf]
  simp only [Finset.inf_eq_iInf, Set.iInf_eq_iInter, Set.mem_iInter, Function.comp_apply,
    SetLike.mem_coe]

/-- Canonical face inclusion `U_σ × Δ^σ → NerveReplacement U hU`. -/
@[expose]
def faceIncl (σ : Face (OpenNerve U hU)) :
    FaceOpen U σ.1 × StandardSimplex σ.1 → NerveReplacement U hU :=
  fun q ↦ ⟨(q.1.1, faceInclusion (OpenNerve U hU) σ q.2), fun i hi ↦ by
    have hiσ : i ∈ σ.1 := StandardSimplex.support_subset q.2 (by simpa using hi)
    exact (mem_faceOpen_iff U).mp q.1.2 i hiσ⟩

@[simp]
theorem faceIncl_apply (σ : Face (OpenNerve U hU))
    (q : FaceOpen U σ.1 × StandardSimplex σ.1) :
    (faceIncl U hU σ q).1 = (q.1.1, faceInclusion (OpenNerve U hU) σ q.2) := rfl

/-- Coinduced topology on `NerveReplacement U hU` from the pieces `U_σ × Δ^σ`. -/
@[expose, instance_reducible]
def instTopologicalSpaceNerveReplacement : TopologicalSpace (NerveReplacement U hU) :=
  ⨆ σ : Face (OpenNerve U hU), TopologicalSpace.coinduced (faceIncl U hU σ) inferInstance

attribute [local instance] instTopologicalSpaceNerveReplacement

/-- Continuity of each piece inclusion `faceIncl U hU σ`. -/
theorem continuous_faceIncl (σ : Face (OpenNerve U hU)) :
    Continuous (faceIncl U hU σ) :=
  continuous_iff_coinduced_le.2 (le_iSup (fun τ : Face (OpenNerve U hU) ↦
    TopologicalSpace.coinduced (faceIncl U hU τ) inferInstance) σ)

/-- Universal continuity criterion for maps out of `NerveReplacement U hU`. -/
theorem continuous_iff_faceIncl {Z : Type*} [TopologicalSpace Z]
    {f : NerveReplacement U hU → Z} :
    Continuous f ↔ ∀ σ : Face (OpenNerve U hU), Continuous (f ∘ faceIncl U hU σ) := by
  rw [continuous_iSup_dom]
  exact forall_congr' fun _ ↦ continuous_coinduced_dom

/-- First projection `NerveReplacement U hU → X`. -/
@[expose]
def piX : C(NerveReplacement U hU, X) where
  toFun p := p.1.1
  continuous_toFun := continuous_iff_faceIncl U hU |>.2 fun _ ↦
    continuous_subtype_val.comp continuous_fst

@[simp]
theorem piX_apply (p : NerveReplacement U hU) : piX U hU p = p.1.1 := rfl

/-- Second projection `NerveReplacement U hU → Realization (OpenNerve U hU)`. -/
@[expose]
def piK : C(NerveReplacement U hU, Realization (OpenNerve U hU)) where
  toFun p := p.1.2
  continuous_toFun := continuous_iff_faceIncl U hU |>.2 fun σ ↦
    (continuous_faceInclusion (OpenNerve U hU) σ).comp continuous_snd

@[simp]
theorem piK_apply (p : NerveReplacement U hU) : piK U hU p = p.1.2 := rfl

private lemma isEmbedding_faceIncl (σ : Face (OpenNerve U hU)) :
    Topology.IsEmbedding (faceIncl U hU σ) := by
  have hface_inj : Function.Injective (faceInclusion (OpenNerve U hU) σ) := fun a b h ↦
    Subtype.ext (by simpa [faceInclusion_val] using congrArg Subtype.val h)
  have hface_emb : Topology.IsEmbedding (faceInclusion (OpenNerve U hU) σ) :=
    ((continuous_faceInclusion (OpenNerve U hU) σ).isClosedEmbedding hface_inj).isEmbedding
  have hprod : Topology.IsEmbedding
      (fun q : FaceOpen U σ.1 × StandardSimplex σ.1 ↦
        (q.1.1, faceInclusion (OpenNerve U hU) σ q.2)) :=
    Topology.IsEmbedding.subtypeVal.prodMap hface_emb
  exact Topology.IsEmbedding.of_comp (continuous_faceIncl U hU σ)
    ((piX U hU).continuous.prodMk (piK U hU).continuous) hprod

private lemma iUnion_range_faceIncl :
    (⋃ σ : Face (OpenNerve U hU), Set.range (faceIncl U hU σ)) = Set.univ := by
  refine Set.eq_univ_of_forall fun p ↦ Set.mem_iUnion.mpr ?_
  let σ : Face (OpenNerve U hU) := ⟨p.1.2.1.support, support_mem (OpenNerve U hU) p.1.2⟩
  refine ⟨σ, ⟨⟨p.1.1, (mem_faceOpen_iff U).mpr p.2⟩,
    ⟨p.1.2.1, by simpa only [carrier_val] using mem_convexHull_carrier (OpenNerve U hU) p.1.2⟩⟩,
    Subtype.ext (Prod.ext rfl (Subtype.ext (by simp [faceIncl, faceInclusion_val])))⟩

private lemma isCoherentWith_nerveReplacement :
    Topology.IsCoherentWith (Set.range fun σ : Face (OpenNerve U hU) ↦
      Set.range (faceIncl U hU σ)) :=
  isCoherentWith_range_of_iSup_coinduced (faceIncl U hU) rfl

private lemma poUnityFinsupp_sum (ρ : PartitionOfUnity ι X Set.univ) (x : X) :
    (poUnityFinsupp ρ x).sum (fun _ r ↦ r) = 1 := by
  rw [Finsupp.sum_of_support_subset _ Finsupp.support_onFinset_subset (fun _ r ↦ r)
    (fun _ _ ↦ rfl)]
  simpa using ρ.sum_finsupport (Set.mem_univ x)

private lemma poUnityFinsupp_mem_convexHull [DecidableEq ι] (ρ : PartitionOfUnity ι X Set.univ)
    (x : X) {s : Finset ι} (hs : (poUnityFinsupp ρ x).support ⊆ s) :
    poUnityFinsupp ρ x ∈
      convexHull ℝ (s.image (fun v ↦ Finsupp.single v (1 : ℝ)) : Set (ι →₀ ℝ)) := by
  have hsim := mem_standardSimplex_iff.mpr
    ⟨fun i ↦ ρ.nonneg i x, poUnityFinsupp_sum ρ x, hs⟩
  convert hsim using 2
  convert Finset.coe_image

private lemma poUnityFinsupp_mem_realization (ρ : PartitionOfUnity ι X Set.univ)
    (hρ : ρ.IsSubordinate fun i ↦ (U i : Set X)) (x : X) :
    poUnityFinsupp ρ x ∈ (standardGeometricComplex (OpenNerve U hU)).space := by
  classical
  have hsum : (poUnityFinsupp ρ x).sum (fun _ r ↦ r) = 1 := poUnityFinsupp_sum ρ x
  have hsupp_ne : (poUnityFinsupp ρ x).support.Nonempty := by
    rw [Finsupp.support_nonempty_iff]
    intro h0
    rw [h0, Finsupp.sum_zero_index] at hsum
    norm_num at hsum
  have hsupp_mem : (poUnityFinsupp ρ x).support ∈ OpenNerve U hU := by
    refine (mem_openCoverNerve (X := TopCat.of X) (U := U) (hU := hU)).mpr ⟨hsupp_ne, x, ?_⟩
    rw [mem_faceOpen_iff]
    intro i hi
    rw [Finsupp.mem_support_iff, poUnityFinsupp_apply] at hi
    exact hρ i (subset_closure hi)
  refine mem_realization_iff.mpr ⟨(poUnityFinsupp ρ x).support, hsupp_mem, ?_⟩
  exact poUnityFinsupp_mem_convexHull ρ x Subset.rfl

private def poUnityReal (ρ : PartitionOfUnity ι X Set.univ)
    (hρ : ρ.IsSubordinate fun i ↦ (U i : Set X)) (x : X) :
    Realization (OpenNerve U hU) :=
  ⟨poUnityFinsupp ρ x, poUnityFinsupp_mem_realization U hU ρ hρ x⟩

private lemma poUnitySection_mem (ρ : PartitionOfUnity ι X Set.univ)
    (hρ : ρ.IsSubordinate fun i ↦ (U i : Set X)) (x : X)
    {i : ι} (hi : i ∈ (poUnityReal U hU ρ hρ x).1.support) : x ∈ U i := by
  rw [Finsupp.mem_support_iff] at hi
  change poUnityFinsupp ρ x i ≠ 0 at hi
  rw [poUnityFinsupp_apply] at hi
  exact hρ i (subset_closure hi)

private def poUnitySectionFun (ρ : PartitionOfUnity ι X Set.univ)
    (hρ : ρ.IsSubordinate fun i ↦ (U i : Set X)) (x : X) : NerveReplacement U hU :=
  ⟨(x, poUnityReal U hU ρ hρ x), fun _ hi ↦ poUnitySection_mem U hU ρ hρ x hi⟩

private lemma continuous_poUnitySection (ρ : PartitionOfUnity ι X Set.univ)
    (hρ : ρ.IsSubordinate fun i ↦ (U i : Set X)) :
    Continuous (poUnitySectionFun U hU ρ hρ) := by
  classical
  rw [continuous_iff_continuousAt]
  intro x₀
  obtain ⟨is, n, hn_nhds, hn_sub, hn_supp⟩ :=
    ρ.exists_finset_nhds_support_subset hρ (fun i ↦ (U i).isOpen) x₀
  have hx₀n : x₀ ∈ n := mem_of_mem_nhds hn_nhds
  have his_ne : is.Nonempty := by
    obtain ⟨i, hi⟩ := ρ.exists_pos (Set.mem_univ x₀)
    exact ⟨i, hn_supp x₀ hx₀n hi.ne'⟩
  have hx₀_inf : x₀ ∈ ((is.inf U : TopologicalSpace.Opens X) : Set X) :=
    (mem_faceOpen_iff U).mpr (Set.mem_iInter₂.mp (hn_sub hx₀n))
  let σ₀ : Face (OpenNerve U hU) :=
    ⟨is, (mem_openCoverNerve (X := TopCat.of X) (U := U) (hU := hU)).mpr ⟨his_ne, x₀, hx₀_inf⟩⟩
  let liftN : n → FaceOpen U σ₀.1 × StandardSimplex σ₀.1 :=
    fun z ↦ (⟨z.1, (mem_faceOpen_iff U).mpr (Set.mem_iInter₂.mp (hn_sub z.2))⟩,
      ⟨(poUnityReal U hU ρ hρ z.1).1, poUnityFinsupp_mem_convexHull ρ z.1 fun i hi ↦
        hn_supp z.1 z.2 (by simpa using hi)⟩)
  have hcont_liftN : Continuous liftN := by
    refine Continuous.prodMk (continuous_subtype_val.subtype_mk _) ?_
    rw [continuous_induced_rng]
    exact (continuous_pi fun i ↦ (ρ i).continuous.comp continuous_subtype_val).congr
      fun z ↦ by ext i; simp [poUnityReal]
  have hcomp : Continuous (faceIncl U hU σ₀ ∘ liftN) :=
    (continuous_faceIncl U hU σ₀).comp hcont_liftN
  have hOn : ContinuousOn (poUnitySectionFun U hU ρ hρ) n := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact hcomp.congr fun z ↦ by
      dsimp only [Function.comp_apply, Set.domRestrict_apply, faceIncl, liftN, poUnitySectionFun]
      exact Subtype.ext (Prod.ext rfl (Subtype.ext (by rw [faceInclusion_val])))
  exact hOn.continuousAt hn_nhds

private def poUnityHomotopyFun (ρ : PartitionOfUnity ι X Set.univ)
    (hρ : ρ.IsSubordinate fun i ↦ (U i : Set X))
    (q : unitInterval × NerveReplacement U hU) : NerveReplacement U hU := by
  classical
  refine ⟨(q.2.1.1, ⟨(1 - (q.1 : ℝ)) • (poUnityReal U hU ρ hρ q.2.1.1).1 +
      (q.1 : ℝ) • q.2.1.2.1, ?_⟩), fun i hi ↦ ?_⟩
  · let τ := (poUnityReal U hU ρ hρ q.2.1.1).1.support ∪ q.2.1.2.1.support
    have hτ_ne : τ.Nonempty :=
      Finset.Nonempty.mono Finset.subset_union_left
        ((OpenNerve U hU).isRelLowerSet_faces.prop_of_mem
          (support_mem (OpenNerve U hU) (poUnityReal U hU ρ hρ q.2.1.1)))
    have hτ_mem : τ ∈ OpenNerve U hU := by
      refine (mem_openCoverNerve (X := TopCat.of X) (U := U) (hU := hU)).mpr
        ⟨hτ_ne, q.2.1.1, ?_⟩
      rw [mem_faceOpen_iff]
      intro i hi
      rcases Finset.mem_union.mp hi with hi1 | hi2
      · exact poUnitySection_mem U hU ρ hρ q.2.1.1 hi1
      · exact q.2.2 i hi2
    exact PaperLib.AbstractSimplicialComplex.lineMap_realization_mem_of_subset (OpenNerve U hU)
      hτ_mem Finset.subset_union_left Finset.subset_union_right q.1
  · have hsub : ((1 - (q.1 : ℝ)) • (poUnityReal U hU ρ hρ q.2.1.1).1 +
        (q.1 : ℝ) • q.2.1.2.1).support ⊆
        (poUnityReal U hU ρ hρ q.2.1.1).1.support ∪ q.2.1.2.1.support :=
      (Finsupp.support_add).trans
        (Finset.union_subset_union Finsupp.support_smul Finsupp.support_smul)
    rcases Finset.mem_union.mp (hsub hi) with hi1 | hi2
    · exact poUnitySection_mem U hU ρ hρ q.2.1.1 hi1
    · exact q.2.2 i hi2

private lemma continuous_poUnityHomotopyFun_piece (ρ : PartitionOfUnity ι X Set.univ)
    (hρ : ρ.IsSubordinate fun i ↦ (U i : Set X)) (σ : Face (OpenNerve U hU)) :
    Continuous (fun q : unitInterval × (FaceOpen U σ.1 × StandardSimplex σ.1) ↦
      poUnityHomotopyFun U hU ρ hρ (q.1, faceIncl U hU σ q.2)) := by
  classical
  rw [continuous_iff_continuousAt]
  rintro ⟨t₀, ⟨x₀, y₀⟩⟩
  obtain ⟨is, n, hn_nhds, hn_sub, hn_supp⟩ :=
    ρ.exists_finset_nhds_support_subset hρ (fun i ↦ (U i).isOpen) x₀.1
  -- Step: form a common ambient face `τFace = σ ∪ is` and local neighborhood `W`.
  let τ := σ.1 ∪ is
  have hτ_ne : τ.Nonempty :=
    Finset.Nonempty.mono Finset.subset_union_left
      ((OpenNerve U hU).isRelLowerSet_faces.prop_of_mem σ.2)
  have hx₀τ : x₀.1 ∈ ((τ.inf U : TopologicalSpace.Opens X) : Set X) := by
    rw [mem_faceOpen_iff]
    intro i hi
    rcases Finset.mem_union.mp hi with hi1 | hi2
    · exact (mem_faceOpen_iff U).mp x₀.2 i hi1
    · exact Set.mem_iInter₂.mp (hn_sub (mem_of_mem_nhds hn_nhds)) i hi2
  let τFace : Face (OpenNerve U hU) :=
    ⟨τ, (mem_openCoverNerve (X := TopCat.of X) (U := U) (hU := hU)).mpr ⟨hτ_ne, x₀.1, hx₀τ⟩⟩
  let W : Set (unitInterval × (FaceOpen U σ.1 × StandardSimplex σ.1)) :=
    Set.univ ×ˢ ((Subtype.val ⁻¹' n) ×ˢ Set.univ)
  have hW_nhds : W ∈ 𝓝 (t₀, (x₀, y₀)) := by
    rw [nhds_prod_eq, nhds_prod_eq]
    exact Filter.prod_mem_prod Filter.univ_mem
      (Filter.prod_mem_prod (continuousAt_subtype_val.preimage_mem_nhds hn_nhds) Filter.univ_mem)
  have hxτ_mem : ∀ q ∈ W, q.2.1.1 ∈ ((τFace.1.inf U : TopologicalSpace.Opens X) : Set X) := by
    rintro ⟨t, ⟨x, y⟩⟩ ⟨_, hxn, _⟩
    rw [mem_faceOpen_iff]
    intro i hi
    rcases Finset.mem_union.mp hi with hi1 | hi2
    · exact (mem_faceOpen_iff U).mp x.2 i hi1
    · exact Set.mem_iInter₂.mp (hn_sub hxn) i hi2
  have hyτ_mem : ∀ q ∈ W,
      (1 - (q.1 : ℝ)) • (poUnityReal U hU ρ hρ q.2.1.1).1 + (q.1 : ℝ) • q.2.2.1 ∈
        convexHull ℝ (τFace.1.image (fun v ↦ Finsupp.single v (1 : ℝ)) : Set (ι →₀ ℝ)) := by
    rintro ⟨t, ⟨x, y⟩⟩ ⟨_, hxn, _⟩
    have h1 : (poUnityReal U hU ρ hρ x.1).1 ∈
        convexHull ℝ (τFace.1.image (fun v ↦ Finsupp.single v (1 : ℝ)) : Set (ι →₀ ℝ)) :=
      poUnityFinsupp_mem_convexHull ρ x.1 fun i hi ↦
        Finset.mem_union_right σ.1 (hn_supp x.1 hxn (by simpa using hi))
    have h2 : y.1 ∈
        convexHull ℝ (τFace.1.image (fun v ↦ Finsupp.single v (1 : ℝ)) : Set (ι →₀ ℝ)) :=
      convexHull_mono (Finset.coe_subset.mpr (Finset.image_mono _ Finset.subset_union_left))
        (by simpa only [Finset.coe_image] using y.2)
    exact (convex_convexHull ℝ _) h1 h2 (sub_nonneg.mpr t.2.2) t.2.1 (by ring)
  -- Step: lift the homotopy on `W` into `U_τ × Δ^τ` and compose with `faceIncl U hU τFace`.
  let liftW : W → FaceOpen U τFace.1 × StandardSimplex τFace.1 := fun q ↦
    (⟨q.1.2.1.1, hxτ_mem q.1 q.2⟩,
      ⟨(1 - (q.1.1 : ℝ)) • (poUnityReal U hU ρ hρ q.1.2.1.1).1 + (q.1.1 : ℝ) • q.1.2.2.1,
        hyτ_mem q.1 q.2⟩)
  have hcont_liftW : Continuous liftW := by
    refine Continuous.prodMk
      ((continuous_subtype_val.comp (continuous_fst.comp
        (continuous_snd.comp continuous_subtype_val))).subtype_mk _) ?_
    rw [continuous_induced_rng]
    refine continuous_pi fun i ↦ ?_
    have ht_c : Continuous fun q : W ↦ (q.1.1 : ℝ) :=
      continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)
    have hr_c : Continuous fun q : W ↦ ρ i q.1.2.1.1 :=
      (ρ i).continuous.comp (continuous_subtype_val.comp
        (continuous_fst.comp (continuous_snd.comp continuous_subtype_val)))
    have hy_c : Continuous fun q : W ↦ (faceInclusion (OpenNerve U hU) σ q.1.2.2).1 i :=
      (continuous_apply i).comp ((continuous_realization_coe (OpenNerve U hU)).comp
        ((continuous_faceInclusion (OpenNerve U hU) σ).comp
          (continuous_snd.comp (continuous_snd.comp continuous_subtype_val))))
    exact (((continuous_const (y := (1 : ℝ))).sub ht_c).mul hr_c).add (ht_c.mul hy_c) |>.congr
      fun _ ↦ by simp [poUnityReal, faceInclusion_val]
  have hOnW : ContinuousOn
      (fun q : unitInterval × (FaceOpen U σ.1 × StandardSimplex σ.1) ↦
        poUnityHomotopyFun U hU ρ hρ (q.1, faceIncl U hU σ q.2)) W := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact ((continuous_faceIncl U hU τFace).comp hcont_liftW).congr fun q ↦ by
      change faceIncl U hU τFace (liftW q) = (W.domRestrict
        (fun q : unitInterval × (FaceOpen U σ.1 × StandardSimplex σ.1) ↦
          poUnityHomotopyFun U hU ρ hρ (q.1, faceIncl U hU σ q.2)) q : NerveReplacement U hU)
      rw [Set.domRestrict_apply]
      exact Subtype.ext (Prod.ext rfl (Subtype.ext (by
        simp only [faceIncl, liftW, poUnityHomotopyFun, faceInclusion_val])))
  exact hOnW.continuousAt hW_nhds

private lemma continuous_poUnityHomotopyFun (ρ : PartitionOfUnity ι X Set.univ)
    (hρ : ρ.IsSubordinate fun i ↦ (U i : Set X)) :
    Continuous (poUnityHomotopyFun U hU ρ hρ) := by
  have hcoh := Topology.IsCoherentWith.univ_prod (Z := unitInterval)
    (isCoherentWith_nerveReplacement U hU) (iUnion_range_faceIncl U hU)
  rw [hcoh.continuous_iff]
  rintro _ ⟨σ, rfl⟩
  let eσ := (isEmbedding_faceIncl U hU σ).toHomeomorph
  let e : unitInterval × (FaceOpen U σ.1 × StandardSimplex σ.1) ≃ₜ
      ↥((Set.univ : Set unitInterval) ×ˢ Set.range (faceIncl U hU σ)) :=
    { toFun := fun q ↦ ⟨(q.1, eσ q.2), ⟨trivial, (eσ q.2).2⟩⟩
      invFun := fun q ↦ (q.1.1, eσ.symm ⟨q.1.2, q.2.2⟩)
      left_inv := fun q ↦ Prod.ext rfl (eσ.symm_apply_apply q.2)
      right_inv := fun q ↦ Subtype.ext (Prod.ext rfl (congrArg Subtype.val
        (eσ.apply_symm_apply ⟨q.1.2, q.2.2⟩)))
      continuous_toFun := (continuous_fst.prodMk
        (continuous_subtype_val.comp (eσ.continuous.comp continuous_snd))).subtype_mk _
      continuous_invFun := (continuous_fst.comp continuous_subtype_val).prodMk
        (eσ.symm.continuous.comp
          ((continuous_snd.comp continuous_subtype_val).subtype_mk _)) }
  rw [continuousOn_iff_continuous_domRestrict]
  exact ((continuous_poUnityHomotopyFun_piece U hU ρ hρ σ).comp e.symm.continuous).congr fun q ↦ by
    obtain ⟨⟨t, p⟩, htp⟩ := q
    have hep : faceIncl U hU σ (eσ.symm ⟨p, htp.2⟩) = p :=
      congrArg Subtype.val (eσ.apply_symm_apply ⟨p, htp.2⟩)
    exact congrArg (fun x ↦ poUnityHomotopyFun U hU ρ hρ (t, x)) hep

/-- On a paracompact Hausdorff space covered by `U`, `piX` is a homotopy equivalence. -/
theorem piX_homotopyEquiv [T2Space X] [ParacompactSpace X]
    (hcover : ⋃ i, (U i : Set X) = Set.univ) :
    ∃ e : ContinuousMap.HomotopyEquiv (NerveReplacement U hU) X, e.toFun = piX U hU := by
  obtain ⟨ρ, hρ⟩ := PartitionOfUnity.exists_isSubordinate isClosed_univ
    (fun i ↦ (U i : Set X)) (fun i ↦ (U i).isOpen) (by rw [hcover])
  let s : C(X, NerveReplacement U hU) :=
    ⟨poUnitySectionFun U hU ρ hρ, continuous_poUnitySection U hU ρ hρ⟩
  have hleft : (s.comp (piX U hU)).Homotopic (ContinuousMap.id (NerveReplacement U hU)) :=
    ⟨{
      toFun := poUnityHomotopyFun U hU ρ hρ
      continuous_toFun := continuous_poUnityHomotopyFun U hU ρ hρ
      map_zero_left := fun p ↦ Subtype.ext (Prod.ext rfl (Subtype.ext (by
        dsimp only [poUnityHomotopyFun, s, poUnitySectionFun, poUnityReal, piX]
        simp [poUnitySectionFun, poUnityReal])))
      map_one_left := fun p ↦ Subtype.ext (Prod.ext rfl (Subtype.ext (by
        dsimp only [poUnityHomotopyFun]
        simp)))
    }⟩
  have hright : ((piX U hU).comp s).Homotopic (ContinuousMap.id X) := by
    have heq : (piX U hU).comp s = ContinuousMap.id X := ContinuousMap.ext fun _ ↦ rfl
    exact heq ▸ ContinuousMap.Homotopic.refl (ContinuousMap.id X)
  exact ⟨⟨piX U hU, s, hleft, hright⟩, rfl⟩

end ReplacementSpace

end AbstractSimplicialComplex
