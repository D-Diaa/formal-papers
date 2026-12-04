module

public import PaperLib.AlgebraicTopology.SimplicialComplex.SectionalCategory
public import Mathlib.Topology.Order.UpperLowerSetTopology
public import TauCeti.AlgebraicTopology.SimplicialComplex.OrderComplex
public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Basic
public import TauCeti.Topology.Homotopy.LusternikSchnirelmann.Basic

import PaperLib.AlgebraicTopology.SimplicialComplex.ContiguityRealization
import TauCeti.Order.Chain

/-!
# Unreduced Simplicial LS-Category and Finite-Space Comparison Inequalities

This module develops the unreduced simplicial Lusternik--Schnirelmann category
`PaperLib.PreAbstractSimplicialComplex.unreducedSimplicialLSCat`
($\mathrm{scat}(K) \in \mathbb{N}_\infty$, equal to `0` on `⊥` and `K.simplicialLSCatENat + 1` on
nonempty complexes) and proves its comparison inequalities with the ordinary
Lusternik--Schnirelmann category `TauCeti.lsCategoryCount` on weak polyhedral realizations,
lower-set Alexandrov topologies `Topology.WithLowerSet P` of finite posets, and face posets
`Topology.WithLowerSet (Face K)`:

* $\mathrm{cat}(|K|) \le \mathrm{scat}(K)$, proved via the derived open simplicial neighborhood
  deformation retraction and contiguity-to-homotopy realization.
* Monotone inequality $f \le g$ out of a finite poset induces contiguity-class equivalence on order
  complexes, yielding $\mathrm{scat}(\mathcal{O}(P)) \le \mathrm{cat}(P)$ and
  $\mathrm{cat}(\mathrm{Face}(K)) \le \mathrm{scat}(K)$ in the lower-set Alexandrov topology.
* Order-complex strong collapsibility on a nontrivial finite poset forces an order-theoretic down
  or up beat point.

## Main declarations

- `PaperLib.PreAbstractSimplicialComplex.unreducedSimplicialLSCat` and its characterization API
  (`unreducedSimplicialLSCat_def`, `unreducedSimplicialLSCat_bot`,
  `unreducedSimplicialLSCat_of_ne_bot`, `unreducedSimplicialLSCat_eq_zero_iff`,
  `unreducedSimplicialLSCat_eq_one_iff`, `unreducedSimplicialLSCat_le_natCast_iff`,
  `unreducedSimplicialLSCat_le_succ_iff`,
  `unreducedSimplicialLSCat_le_two_of_cover_isStronglyCollapsible`,
  `unreducedSimplicialLSCat_eq_of_sameStrongHomotopyType`).
- In `PaperLib.AbstractSimplicialComplex`:
  `lsCategoryCount_realization_le_unreducedSimplicialLSCat`,
  `sameContiguityClass_orderComplexMap_of_le`,
  `unreducedSimplicialLSCat_orderComplex_le_lsCategoryCount_withLowerSet`,
  `lsCategoryCount_withLowerSet_face_le_unreducedSimplicialLSCat`,
  `exists_beat_of_isStronglyCollapsible_orderComplex`.
- Nontrivial positive and negative benchmark witnesses:
  `unreducedSimplicialLSCat_simplex_univ_fin_two`,
  `unreducedSimplicialLSCat_simplexBoundary_univ_fin_two`,
  `unreducedSimplicialLSCat_orderComplex_fin_two`, `exists_beat_fin_two`,
  `nontrivial_properSubsets_fin_three`,
  `not_isStronglyCollapsible_orderComplex_properSubsets_fin_three`.
-/

public section

noncomputable section

open Set TopologicalSpace Topology ContinuousMap TauCeti.SetLike

namespace PaperLib

/-! ### 1. Unreduced Simplicial Lusternik--Schnirelmann Category -/

namespace PreAbstractSimplicialComplex

open _root_.PreAbstractSimplicialComplex

section UnreducedLSCat

variable {α β : Type*} [DecidableEq α] [DecidableEq β]
variable {K : PreAbstractSimplicialComplex α} {L : PreAbstractSimplicialComplex β}

/-- The **unreduced simplicial Lusternik--Schnirelmann category** `scat(K) ∈ ℕ∞` of a pre-abstract
simplicial complex `K`, equal to `0` on the empty complex `⊥` and `K.simplicialLSCatENat + 1` on
nonempty complexes so that a strongly collapsible complex has category `1`. -/
noncomputable def unreducedSimplicialLSCat (K : PreAbstractSimplicialComplex α) : ℕ∞ :=
  @ite _ (K = ⊥) (Classical.propDecidable _) 0 (K.simplicialLSCatENat + 1)

/-- Unfolding equation for `unreducedSimplicialLSCat`. -/
theorem unreducedSimplicialLSCat_def (K : PreAbstractSimplicialComplex α) :
    unreducedSimplicialLSCat K =
      @ite _ (K = ⊥) (Classical.propDecidable _) 0 (K.simplicialLSCatENat + 1) := by
  unfold unreducedSimplicialLSCat; rfl

/-- The empty complex `⊥` has unreduced simplicial Lusternik--Schnirelmann category `0`. -/
@[simp, grind =] theorem unreducedSimplicialLSCat_bot :
    unreducedSimplicialLSCat (⊥ : PreAbstractSimplicialComplex α) = 0 := by
  simp [unreducedSimplicialLSCat_def]

/-- For a nonempty complex `K ≠ ⊥`, the unreduced simplicial Lusternik--Schnirelmann category is one
more than the reduced invariant `K.simplicialLSCatENat`. -/
theorem unreducedSimplicialLSCat_of_ne_bot (hK : K ≠ ⊥) :
    unreducedSimplicialLSCat K = K.simplicialLSCatENat + 1 := by
  simp [unreducedSimplicialLSCat_def, hK]

/-- The unreduced simplicial Lusternik--Schnirelmann category vanishes iff `K = ⊥`. -/
@[simp, grind =] theorem unreducedSimplicialLSCat_eq_zero_iff :
    unreducedSimplicialLSCat K = 0 ↔ K = ⊥ := by
  by_cases hK : K = ⊥ <;> simp [unreducedSimplicialLSCat_def, hK]

/-- A complex has unreduced simplicial Lusternik--Schnirelmann category `1` iff it is strongly
collapsible. -/
@[grind =] theorem unreducedSimplicialLSCat_eq_one_iff :
    unreducedSimplicialLSCat K = 1 ↔ K.IsStronglyCollapsible := by
  by_cases hK : K = ⊥
  · subst hK; exact ⟨by simp, fun h ↦ False.elim (h.isConnected.ne_bot rfl)⟩
  · have hne : K.vertices.Nonempty := vertices_nonempty_iff.mpr hK
    rw [unreducedSimplicialLSCat_of_ne_bot hK, ← simplicialLSCatENat_eq_zero_iff hne]
    cases hcat : K.simplicialLSCatENat with
    | top => simp
    | coe n => norm_cast; omega

/-- On `ℕ∞`, `unreducedSimplicialLSCat K ≤ n + 1` holds iff `K.HasLSCatCover n`. -/
theorem unreducedSimplicialLSCat_le_succ_iff {n : ℕ} :
    unreducedSimplicialLSCat K ≤ ((n + 1 : ℕ) : ℕ∞) ↔ K.HasLSCatCover n := by
  by_cases hK : K = ⊥
  · subst hK; simp [← simplicialLSCatENat_le_iff]
  · rw [unreducedSimplicialLSCat_of_ne_bot hK, ← simplicialLSCatENat_le_iff]
    cases hcat : K.simplicialLSCatENat with
    | top => simp
    | coe m => norm_cast; omega

/-- The unreduced simplicial Lusternik--Schnirelmann category of `K` is at most `n : ℕ` iff `K` can
be covered by `n` categorical subcomplexes. -/
theorem unreducedSimplicialLSCat_le_natCast_iff {n : ℕ} :
    unreducedSimplicialLSCat K ≤ (n : ℕ∞) ↔
      ∃ Ω : Fin n → PreAbstractSimplicialComplex α,
        (∀ σ ∈ K, ∃ i, σ ∈ Ω i) ∧ ∀ i, K.IsCategoricalSubcomplex (Ω i) := by
  cases n with
  | zero =>
    rw [Nat.cast_zero, nonpos_iff_eq_zero, unreducedSimplicialLSCat_eq_zero_iff]
    refine ⟨fun hK ↦ ?_, fun ⟨Ω, hcov, _⟩ ↦ ?_⟩
    · subst hK; exact ⟨Fin.elim0, fun _ hσ ↦ False.elim hσ, fun i ↦ i.elim0⟩
    · rw [← vertices_eq_empty_iff]
      exact eq_empty_iff_forall_notMem.mpr fun v hv ↦
        (hcov {v} (mem_vertices.mp hv)).choose.elim0
  | succ m => rw [unreducedSimplicialLSCat_le_succ_iff, hasLSCatCover_iff]

/-- If `K` is covered by two strongly collapsible subcomplexes `K₀, K₁ ≤ K`, then
`unreducedSimplicialLSCat K ≤ 2`. -/
theorem unreducedSimplicialLSCat_le_two_of_cover_isStronglyCollapsible
    {K₀ K₁ : PreAbstractSimplicialComplex α} (h₀ : K₀ ≤ K) (h₁ : K₁ ≤ K)
    (hcov : ∀ σ ∈ K, σ ∈ K₀ ∨ σ ∈ K₁) (hsc₀ : K₀.IsStronglyCollapsible)
    (hsc₁ : K₁.IsStronglyCollapsible) :
    unreducedSimplicialLSCat K ≤ 2 := by
  change unreducedSimplicialLSCat K ≤ ((2 : ℕ) : ℕ∞)
  rw [unreducedSimplicialLSCat_le_natCast_iff]
  refine ⟨![K₀, K₁], fun σ hσ ↦ (hcov σ hσ).elim (fun h ↦ ⟨0, h⟩) (fun h ↦ ⟨1, h⟩), fun i ↦ ?_⟩
  fin_cases i <;>
    first
    | exact isCategoricalSubcomplex_of_isStronglyCollapsible h₀ hsc₀
    | exact isCategoricalSubcomplex_of_isStronglyCollapsible h₁ hsc₁

private theorem eq_bot_iff_of_sameStrongHomotopyType (h : SameStrongHomotopyType K L) :
    K = ⊥ ↔ L = ⊥ := by
  obtain ⟨f, g, -, -⟩ := sameStrongHomotopyType_iff.mp h
  rw [← not_iff_not, ← Ne, ← Ne, ← vertices_nonempty_iff, ← vertices_nonempty_iff]
  exact ⟨fun ⟨v, hv⟩ ↦ ⟨f v, f.map_mem_vertices hv⟩, fun ⟨w, hw⟩ ↦ ⟨g w, g.map_mem_vertices hw⟩⟩

/-- Unreduced simplicial Lusternik--Schnirelmann category is invariant under strong homotopy
equivalence. -/
theorem unreducedSimplicialLSCat_eq_of_sameStrongHomotopyType (h : SameStrongHomotopyType K L) :
    unreducedSimplicialLSCat K = unreducedSimplicialLSCat L := by
  by_cases hK : K = ⊥
  · simp [hK, (eq_bot_iff_of_sameStrongHomotopyType h).mp hK]
  · rw [unreducedSimplicialLSCat_of_ne_bot hK,
      unreducedSimplicialLSCat_of_ne_bot (mt (eq_bot_iff_of_sameStrongHomotopyType h).mpr hK),
      simplicialLSCatENat_eq_of_sameStrongHomotopyType h]

end UnreducedLSCat

section UnreducedWitnesses

/-- The standard `1`-simplex on the nontrivial two-vertex type `Fin 2` has unreduced simplicial
Lusternik--Schnirelmann category `1`. -/
theorem unreducedSimplicialLSCat_simplex_univ_fin_two :
    unreducedSimplicialLSCat (simplex (Finset.univ : Finset (Fin 2))) = 1 :=
  unreducedSimplicialLSCat_eq_one_iff.mpr isStronglyCollapsible_simplex_univ_fin_two

/-- The discrete two-point complex on `Fin 2` is not strongly collapsible and has unreduced
simplicial Lusternik--Schnirelmann category `2`. -/
theorem unreducedSimplicialLSCat_simplexBoundary_univ_fin_two :
    unreducedSimplicialLSCat (simplexBoundary (Finset.univ : Finset (Fin 2))) = 2 := by
  have hne : simplexBoundary (Finset.univ : Finset (Fin 2)) ≠ ⊥ :=
    vertices_nonempty_iff.mp ⟨0, singleton_mem_simplexBoundary_univ_fin_two 0⟩
  rw [unreducedSimplicialLSCat_of_ne_bot hne, simplicialLSCatENat_simplexBoundary_univ_fin_two]
  rfl

end UnreducedWitnesses

end PreAbstractSimplicialComplex

/-! ### 2. Polyhedral Realization, Order Complex, Face Poset, and Beat-Point Comparisons -/

namespace AbstractSimplicialComplex

open _root_.AbstractSimplicialComplex _root_.PreAbstractSimplicialComplex
open PaperLib.PreAbstractSimplicialComplex

section PolyhedralBound

/-- **Polyhedral comparison inequality (`cat(|K|) ≤ scat(K)`)**: for any abstract simplicial complex
`K`, the Lusternik--Schnirelmann category of its weak polyhedral realization `Realization K` is at
most its unreduced simplicial Lusternik--Schnirelmann category. -/
theorem lsCategoryCount_realization_le_unreducedSimplicialLSCat {α : Type*} [DecidableEq α]
    (K : AbstractSimplicialComplex α) :
    TauCeti.lsCategoryCount (Realization K) Set.univ ≤
      unreducedSimplicialLSCat K.toPreAbstractSimplicialComplex := by
  cases hscat : unreducedSimplicialLSCat K.toPreAbstractSimplicialComplex with
  | top => exact le_top
  | coe n =>
    obtain ⟨Ω, hcov, hcat⟩ := unreducedSimplicialLSCat_le_natCast_iff.mp (le_of_eq hscat)
    suffices hcover : Nonempty (TauCeti.LSCategoricalCover (Realization K) Set.univ n) from
      hcover.elim TauCeti.LSCategoricalCover.lsCategoryCount_le
    refine ⟨{
      opens := fun i ↦ ⟨K.openSimplicialNeighborhood (Ω i), K.isOpen_openSimplicialNeighborhood _⟩
      subset_iUnion := fun x _ ↦ by
        obtain ⟨i, hi⟩ := hcov x.1.support (support_mem K x)
        exact mem_iUnion.mpr ⟨i, K.setOf_support_mem_subset_openSimplicialNeighborhood (Ω i) hi⟩
      nullhomotopic := fun i ↦ ?_ }⟩
    have hKne : K.toPreAbstractSimplicialComplex ≠ ⊥ := fun hbot ↦
      ((by simpa [hbot] using hscat.symm : n = 0) ▸ i).elim0
    obtain ⟨hΩ, hbot | ⟨v, hv, hcc⟩⟩ := isCategoricalSubcomplex_iff.mp (hcat i)
    · obtain ⟨v₀, -⟩ := vertices_nonempty_iff.mpr hKne
      refine TauCeti.nullhomotopic_subtypeVal_of_subset_singleton (x := vertex K v₀) fun y hy ↦ ?_
      obtain ⟨_, hσ, -⟩ := (K.mem_openSimplicialNeighborhood_iff (Ω i)).mp hy
      rw [hbot] at hσ; exact False.elim hσ
    · let W : Set (Realization K) := K.openSimplicialNeighborhood (Ω i)
      let P : Set (Realization K) := {z : Realization K | z.1.support ∈ Ω i}
      let inclW : C(P, W) :=
        ContinuousMap.inclusion (K.setOf_support_mem_subset_openSimplicialNeighborhood (Ω i))
      let rW : C(W, P) := K.openSimplicialNeighborhoodRetraction (Ω i)
      have hdef : (ContinuousMap.id W).Homotopic (inclW.comp rW) :=
        ⟨(K.openSimplicialNeighborhoodDeformation (Ω i)).toHomotopy⟩
      have hincl_eq : (subtypeVal W).comp (inclW.comp rW) = (subtypeVal P).comp rW :=
        ContinuousMap.ext fun _ ↦ rfl
      have hstep1 : (subtypeVal W).Homotopic ((subtypeVal P).comp rW) := by
        have hcomp := (Homotopic.refl (subtypeVal W)).comp hdef
        rwa [ContinuousMap.comp_id, hincl_eq] at hcomp
      let j : SimplicialMap (Ω i).vertexComplex.toPreAbstractSimplicialComplex (Ω i) :=
        ⟨Subtype.val, fun _ hσ ↦ mem_vertexComplex.mp hσ⟩
      have hj_incl : (SimplicialMap.inclusion hΩ).comp j = vertexComplexInclusion K hΩ :=
        DFunLike.ext _ _ fun _ ↦ by simp [j]
      have hj_const :
          (SimplicialMap.const (Ω i) K.toPreAbstractSimplicialComplex v (mem_vertices.mp hv)).comp
              j =
            SimplicialMap.const (Ω i).vertexComplex.toPreAbstractSimplicialComplex
              K.toPreAbstractSimplicialComplex v (K.singleton_mem v) :=
        DFunLike.ext _ _ fun _ ↦ by simp [j]
      have hcc_vc : SameContiguityClass (vertexComplexInclusion K hΩ)
          (SimplicialMap.const (Ω i).vertexComplex.toPreAbstractSimplicialComplex
            K.toPreAbstractSimplicialComplex v (K.singleton_mem v)) := by
        simpa only [hj_incl, hj_const] using hcc.comp_right j
      have hhom_vc : (vertexComplexInclusion K hΩ).realizationMap.Homotopic
          (ContinuousMap.const (Realization (Ω i).vertexComplex) (vertex K v)) := by
        simpa only [SimplicialMap.realizationMap_const] using hcc_vc.homotopic_realizationMap
      let toVC : C(W, Realization (Ω i).vertexComplex) :=
        ((subcomplexPolyhedronHomeomorph hΩ).symm : C(P, Realization (Ω i).vertexComplex)).comp rW
      have hfac : (subtypeVal P).comp rW =
          (vertexComplexInclusion K hΩ).realizationMap.comp toVC := by
        rw [← vertexComplexInclusion_realizationMap_comp_symm hΩ, ContinuousMap.comp_assoc]
      refine ⟨vertex K v, hstep1.trans ?_⟩
      rw [hfac]; simpa using hhom_vc.comp (Homotopic.refl toVC)

end PolyhedralBound

section OrderComplexContiguityAndComparisons

/-- Pointwise order inequality between continuous maps into `WithLowerSet α` induces a homotopy. -/
private theorem withLowerSet_homotopic_of_le {X α : Type*} [TopologicalSpace X] [Preorder α]
    {f g : C(X, Topology.WithLowerSet α)}
    (hfg : ∀ x, Topology.WithLowerSet.ofLowerSet (f x) ≤
      Topology.WithLowerSet.ofLowerSet (g x)) :
    f.Homotopic g := by
  classical
  have hcont : Continuous (fun p : unitInterval × X ↦ if p.1 = 1 then g p.2 else f p.2) := by
    rw [continuous_def]
    intro V hV
    have hVlow : IsLowerSet (Topology.WithLowerSet.toLowerSet ⁻¹' V) :=
      Topology.WithLowerSet.isLowerSet_toLowerSet_preimage.mpr hV
    have hpre : (fun p : unitInterval × X ↦ if p.1 = 1 then g p.2 else f p.2) ⁻¹' V =
        (Set.univ ×ˢ (g ⁻¹' V)) ∪ (({(1 : unitInterval)}ᶜ) ×ˢ (f ⁻¹' V)) := by
      ext ⟨t, x⟩
      simp only [mem_preimage, mem_union, mem_prod, mem_univ, true_and, mem_compl_iff,
        mem_singleton_iff]
      by_cases ht : t = 1
      · simp [ht]
      · simp only [ht, ↓reduceIte, not_false_eq_true, true_and]
        exact ⟨Or.inr, fun h ↦ h.elim (fun hgx ↦ hVlow (hfg x) hgx) id⟩
    rw [hpre]
    exact (isOpen_univ.prod (hV.preimage g.continuous)).union
      (isOpen_compl_singleton.prod (hV.preimage f.continuous))
  exact ⟨⟨⟨_, hcont⟩, fun _ ↦ by simp, fun _ ↦ by simp⟩⟩

/-- **Monotone inequality implies simplicial contiguity class**: if `P` is a finite poset and
`f ≤ g` are order-preserving maps `P →o Q` into a poset `Q`, then the induced simplicial maps
`orderComplexMap f` and `orderComplexMap g` lie in the same contiguity class. -/
theorem sameContiguityClass_orderComplexMap_of_le {P Q : Type*} [PartialOrder P] [Finite P]
    [PartialOrder Q] [DecidableEq Q] {f g : P →o Q} (hfg : f ≤ g) :
    PreAbstractSimplicialComplex.SameContiguityClass
      (TauCeti.AbstractSimplicialComplex.orderComplexMap f)
      (TauCeti.AbstractSimplicialComplex.orderComplexMap g) := by
  classical
  suffices hrec : ∀ (k : ℕ) (f : P →o Q), f ≤ g → ({x : P | f x ≠ g x}).ncard = k →
      SameContiguityClass (TauCeti.AbstractSimplicialComplex.orderComplexMap f)
        (TauCeti.AbstractSimplicialComplex.orderComplexMap g) from
    hrec _ f hfg rfl
  intro k
  induction k with
  | zero =>
    intro f _ hk
    have hemp : {x : P | f x ≠ g x} = ∅ := (Set.ncard_eq_zero (s := {x : P | f x ≠ g x})).mp hk
    have hfg_eq : f = g := OrderHom.ext _ _ (funext fun x ↦ by
      by_contra hne
      have hx : x ∈ ({x : P | f x ≠ g x} : Set P) := hne
      rw [hemp] at hx; exact hx)
    subst hfg_eq; exact .refl _
  | succ k ih =>
    intro f hfg hk
    let S : Set P := {x : P | f x ≠ g x}
    have hScard : S.ncard = k + 1 := hk
    obtain ⟨w, hwmax⟩ := (Set.toFinite S).exists_maximal (Set.nonempty_of_ncard_ne_zero (by omega))
    have hw_above : ∀ x : P, w < x → f x = g x := fun x hwx ↦ by
      by_contra hxS; exact hwx.not_ge (hwmax.le_of_ge hxS hwx.le)
    let f' : P →o Q :=
      { toFun := fun x ↦ if x = w then g w else f x
        monotone' := fun a b hab ↦ by
          by_cases haw : a = w <;> by_cases hbw : b = w
          · simp [haw, hbw]
          · subst haw
            simp only [↓reduceIte, hbw, hw_above b (lt_of_le_of_ne hab (Ne.symm hbw))]
            exact g.monotone hab
          · subst hbw; simp only [haw, ↓reduceIte]; exact (f.monotone hab).trans (hfg b)
          · simp only [haw, hbw, ↓reduceIte]; exact f.monotone hab }
    have hf'_apply (x : P) : f' x = if x = w then g w else f x := rfl
    have hf'g : f' ≤ g := fun x ↦ by
      rw [hf'_apply]
      by_cases hxw : x = w
      · subst hxw; simp only [↓reduceIte, le_rfl]
      · simp only [hxw, ↓reduceIte]; exact hfg x
    have hcontig : AreContiguous (TauCeti.AbstractSimplicialComplex.orderComplexMap f)
        (TauCeti.AbstractSimplicialComplex.orderComplexMap f') := by
      rw [areContiguous_iff]; intro σ hσ
      rw [mem_toPreAbstractSimplicialComplex,
        TauCeti.AbstractSimplicialComplex.mem_orderComplex_iff] at hσ
      rw [mem_toPreAbstractSimplicialComplex,
        TauCeti.AbstractSimplicialComplex.mem_orderComplex_iff']
      refine ⟨Finset.union_nonempty.mpr (Or.inl (Finset.image_nonempty.mpr hσ.1)), ?_⟩
      have hsub : σ.image (TauCeti.AbstractSimplicialComplex.orderComplexMap f) ∪
            σ.image (TauCeti.AbstractSimplicialComplex.orderComplexMap f') ⊆
          σ.image (fun x ↦ f x) ∪ (if w ∈ σ then ({g w} : Finset Q) else ∅) := by
        intro q hq
        simp only [Finset.mem_union, Finset.mem_image,
          TauCeti.AbstractSimplicialComplex.orderComplexMap_apply] at hq ⊢
        rcases hq with ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩
        · exact Or.inl ⟨x, hx, rfl⟩
        · rw [hf'_apply]
          by_cases hxw : x = w
          · subst hxw; simp only [↓reduceIte, hx, Finset.mem_singleton, or_true]
          · simp only [hxw, ↓reduceIte]; exact Or.inl ⟨x, hx, rfl⟩
      have hcomp_gw : w ∈ σ → ∀ x ∈ σ, f x ≤ g w ∨ g w ≤ f x := fun hwσ x hxσ ↦ by
        rcases hσ.2.total hwσ hxσ with hwx | hxw
        · by_cases hxw_eq : x = w
          · subst hxw_eq; exact Or.inl (hfg x)
          · rw [hw_above x (lt_of_le_of_ne hwx (Ne.symm hxw_eq))]; exact Or.inr (g.monotone hwx)
        · exact Or.inl ((f.monotone hxw).trans (hfg w))
      intro q₁ hq₁ q₂ hq₂
      have h₁ := hsub hq₁; have h₂ := hsub hq₂
      simp only [Finset.mem_union, Finset.mem_image] at h₁ h₂
      rcases h₁ with ⟨x₁, hx₁, rfl⟩ | h₁
      · rcases h₂ with ⟨x₂, hx₂, rfl⟩ | h₂
        · exact (hσ.2.total hx₁ hx₂).imp (fun h ↦ f.monotone h) (fun h ↦ f.monotone h)
        · split_ifs at h₂ with hwσ
          · rw [Finset.mem_singleton.mp h₂]; exact hcomp_gw hwσ x₁ hx₁
          · exact False.elim (Finset.notMem_empty _ h₂)
      · split_ifs at h₁ with hwσ
        · rw [Finset.mem_singleton.mp h₁]
          rcases h₂ with ⟨x₂, hx₂, rfl⟩ | h₂
          · exact (hcomp_gw hwσ x₂ hx₂).symm
          · simp only [hwσ, ↓reduceIte, Finset.mem_singleton] at h₂; rw [h₂]; exact Or.inl le_rfl
        · exact False.elim (Finset.notMem_empty _ h₁)
    have hS_eq : {x : P | f' x ≠ g x} = S \ {w} := by
      ext x
      simp only [mem_ofPred_eq, mem_sdiff, mem_singleton_iff, S, hf'_apply]
      by_cases hxw : x = w <;> simp [hxw]
    have hcard : ({x : P | f' x ≠ g x}).ncard = k := by
      rw [hS_eq, Set.ncard_sdiff_singleton_of_mem hwmax.prop, hScard]; omega
    exact (SameContiguityClass.of_areContiguous hcontig).trans (ih f' hf'g hcard)

private def sliceOrderHom {S P : Type*} [PartialOrder S] [PartialOrder P]
    (H : C(unitInterval × Topology.WithLowerSet S, Topology.WithLowerSet P))
    (t : unitInterval) : S →o P where
  toFun s := Topology.WithLowerSet.ofLowerSet (H (t, Topology.WithLowerSet.toLowerSet s))
  monotone' _ _ hab :=
    Topology.WithLowerSet.ofLowerSet_le_iff.mpr <|
      (Topology.IsLowerSet.monotone_iff_continuous.mpr
        (H.continuous.comp (continuous_const.prodMk continuous_id)))
        (Topology.WithLowerSet.toLowerSet_le_iff.mpr hab)

@[simp]
private theorem sliceOrderHom_apply {S P : Type*} [PartialOrder S] [PartialOrder P]
    (H : C(unitInterval × Topology.WithLowerSet S, Topology.WithLowerSet P))
    (t : unitInterval) (s : S) :
    sliceOrderHom H t s =
      Topology.WithLowerSet.ofLowerSet (H (t, Topology.WithLowerSet.toLowerSet s)) := rfl

/-- A continuous homotopy `unitInterval × WithLowerSet S → WithLowerSet P` from a finite poset `S`
connects its endpoint monotone maps by a finite fence of comparable monotone maps. -/
private theorem reflTransGen_comparable_of_homotopy {S P : Type*} [PartialOrder S] [Finite S]
    [PartialOrder P] (H : C(unitInterval × Topology.WithLowerSet S, Topology.WithLowerSet P)) :
    Relation.ReflTransGen (fun f₁ f₂ : S →o P ↦ f₁ ≤ f₂ ∨ f₂ ≤ f₁)
      (sliceOrderHom H 0) (sliceOrderHom H 1) := by
  let g := sliceOrderHom H
  let C : Set unitInterval := {t | Relation.ReflTransGen (fun a b ↦ a ≤ b ∨ b ≤ a) (g 0) (g t)}
  have hW_open : ∀ t : unitInterval, IsOpen {t' : unitInterval | g t' ≤ g t} := fun t ↦ by
    have hEq : {t' : unitInterval | g t' ≤ g t} =
        ⋂ s : S, (fun t' : unitInterval ↦ H (t', Topology.WithLowerSet.toLowerSet s)) ⁻¹'
          (Topology.WithLowerSet.ofLowerSet ⁻¹' Set.Iic (g t s)) := by
      ext t'; simp [OrderHom.le_def, g]
    rw [hEq]
    exact isOpen_iInter_of_finite fun s ↦
      (Topology.WithLowerSet.isOpen_ofLowerSet_preimage.mpr (IsLowerSet.Iic (g t s))).preimage
        (H.continuous.comp (continuous_id.prodMk continuous_const))
  have hopenC : IsOpen C := isOpen_iff_forall_mem_open.mpr fun t ht ↦
    ⟨{t' | g t' ≤ g t}, fun _ ht' ↦ ht.tail (Or.inr ht'), hW_open t, fun _ ↦ le_rfl⟩
  have hclosedC : IsClosed C := isOpen_compl_iff.mp <| isOpen_iff_forall_mem_open.mpr fun t ht ↦
    ⟨{t' | g t' ≤ g t}, fun _ ht' ht'C ↦ ht (ht'C.tail (Or.inl ht')), hW_open t, fun _ ↦ le_rfl⟩
  have hC_univ : C = Set.univ := IsClopen.eq_univ ⟨hclosedC, hopenC⟩ ⟨0, .refl⟩
  have h1 : (1 : unitInterval) ∈ C := hC_univ ▸ mem_univ 1
  exact h1

private theorem sameContiguityClass_of_reflTransGen_comparable {S P : Type*} [PartialOrder S]
    [Finite S] [PartialOrder P] [DecidableEq P] {f₁ f₂ : S →o P}
    (h : Relation.ReflTransGen (fun a b : S →o P ↦ a ≤ b ∨ b ≤ a) f₁ f₂) :
    SameContiguityClass
      (TauCeti.AbstractSimplicialComplex.orderComplexMap f₁)
      (TauCeti.AbstractSimplicialComplex.orderComplexMap f₂) := by
  induction h with
  | refl => exact .refl _
  | tail _ hstep ih =>
    exact ih.trans (hstep.elim sameContiguityClass_orderComplexMap_of_le
      fun hge ↦ (sameContiguityClass_orderComplexMap_of_le hge).symm)

/-- **Order-complex comparison inequality (`scat(𝒪(P)) ≤ cat(P)`)**: for any finite poset `P`,
the unreduced simplicial Lusternik--Schnirelmann category of `orderComplex P` is at most the
ordinary Lusternik--Schnirelmann category of `P` equipped with the lower-set topology. -/
theorem unreducedSimplicialLSCat_orderComplex_le_lsCategoryCount_withLowerSet
    (P : Type*) [PartialOrder P] [Finite P] [DecidableEq P] :
    unreducedSimplicialLSCat
        (TauCeti.AbstractSimplicialComplex.orderComplex P).toPreAbstractSimplicialComplex ≤
      TauCeti.lsCategoryCount (Topology.WithLowerSet P) Set.univ := by
  classical
  let K := (TauCeti.AbstractSimplicialComplex.orderComplex P).toPreAbstractSimplicialComplex
  cases hcat : TauCeti.lsCategoryCount (Topology.WithLowerSet P) Set.univ with
  | top => exact le_top
  | coe n =>
    obtain ⟨c⟩ := TauCeti.nonempty_lsCategoricalCover_of_lsCategoryCount_eq hcat
    rw [unreducedSimplicialLSCat_le_natCast_iff]
    let S : Fin n → Set P := fun i ↦ Topology.WithLowerSet.toLowerSet ⁻¹' (c.opens i : Set _)
    have hSlow : ∀ i, IsLowerSet (S i) := fun i ↦
      Topology.WithLowerSet.isLowerSet_toLowerSet_preimage.mpr (c.opens i).isOpen
    let Ω : Fin n → PreAbstractSimplicialComplex P := fun i ↦
      { faces := {σ | σ ∈ K ∧ (↑σ : Set P) ⊆ S i}
        isRelLowerSet_faces := fun {_} ⟨hσK, hσS⟩ ↦
          ⟨(K.isRelLowerSet_faces hσK).1, fun _ hτσ hτ ↦
            ⟨(K.isRelLowerSet_faces hσK).2 hτσ hτ, (Finset.coe_subset.mpr hτσ).trans hσS⟩⟩ }
    refine ⟨Ω, fun σ hσ ↦ ?_, fun i ↦ ?_⟩
    · have hσ' := TauCeti.AbstractSimplicialComplex.mem_orderComplex_iff.mp
        (mem_toPreAbstractSimplicialComplex.mp hσ)
      obtain ⟨m, _, hmmax⟩ := hσ'.2.exists_isGreatest σ.finite_toSet hσ'.1
      obtain ⟨i, hi⟩ := mem_iUnion.mp
        (c.subset_iUnion (mem_univ (Topology.WithLowerSet.toLowerSet m)))
      exact ⟨i, hσ, fun p hp ↦ hSlow i (hmmax hp) hi⟩
    · have hΩle : Ω i ≤ K := fun _ h ↦ h.1
      by_cases hSi : (S i).Nonempty
      · obtain ⟨s₀, hs₀⟩ := hSi
        obtain ⟨y₀, ⟨H⟩⟩ := c.nullhomotopic i
        let v₀ : P := Topology.WithLowerSet.ofLowerSet y₀
        let inclS : C(Topology.WithLowerSet (S i), (c.opens i : Set (Topology.WithLowerSet P))) :=
          ⟨fun x ↦ ⟨Topology.WithLowerSet.toLowerSet (Topology.WithLowerSet.ofLowerSet x).1,
            (Topology.WithLowerSet.ofLowerSet x).2⟩,
            (Topology.WithLowerSet.map ⟨Subtype.val, fun _ _ h ↦ h⟩).continuous.subtype_mk _⟩
        let H' : C(unitInterval × Topology.WithLowerSet (S i), Topology.WithLowerSet P) :=
          H.toContinuousMap.comp ((ContinuousMap.id unitInterval).prodMap inclS)
        have hfence := reflTransGen_comparable_of_homotopy H'
        let g₀ : S i →o P := OrderHom.Subtype.val (· ∈ S i)
        let g₁ : S i →o P := OrderHom.const (S i) v₀
        have hg0_eq : sliceOrderHom H' 0 = g₀ := OrderHom.ext _ _ (funext fun s ↦
          congrArg Topology.WithLowerSet.ofLowerSet
            (H.apply_zero ⟨Topology.WithLowerSet.toLowerSet s.1, s.2⟩))
        have hg1_eq : sliceOrderHom H' 1 = g₁ := OrderHom.ext _ _ (funext fun s ↦
          congrArg Topology.WithLowerSet.ofLowerSet
            (H.apply_one ⟨Topology.WithLowerSet.toLowerSet s.1, s.2⟩))
        rw [hg0_eq, hg1_eq] at hfence
        have hcc_ord := sameContiguityClass_of_reflTransGen_comparable hfence
        let π : SimplicialMap (Ω i)
            (TauCeti.AbstractSimplicialComplex.orderComplex (S i)).toPreAbstractSimplicialComplex :=
          { toFun := fun p ↦ if hp : p ∈ S i then ⟨p, hp⟩ else ⟨s₀, hs₀⟩
            map_face' := fun σ hσ ↦ by
              have hσ' := TauCeti.AbstractSimplicialComplex.mem_orderComplex_iff'.mp
                (mem_toPreAbstractSimplicialComplex.mp hσ.1)
              rw [mem_toPreAbstractSimplicialComplex,
                TauCeti.AbstractSimplicialComplex.mem_orderComplex_iff']
              refine ⟨Finset.image_nonempty.mpr hσ'.1, fun a ha b hb ↦ ?_⟩
              obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ha
              obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hb
              simp only [hσ.2 hx, hσ.2 hy, ↓reduceDIte, Subtype.mk_le_mk]
              exact hσ'.2 x hx y hy }
        have hv₀ : v₀ ∈ K.vertices :=
          mem_vertices.mpr ((TauCeti.AbstractSimplicialComplex.orderComplex P).singleton_mem v₀)
        have hincl : Set.EqOn ((TauCeti.AbstractSimplicialComplex.orderComplexMap g₀).comp π)
            (SimplicialMap.inclusion hΩle) (Ω i).vertices := fun p hp ↦ by
          simp [π, g₀, hp.2 (Finset.mem_singleton_self p)]
        have hconst : (TauCeti.AbstractSimplicialComplex.orderComplexMap g₁).comp π =
            SimplicialMap.const (Ω i) K v₀ (mem_vertices.mp hv₀) :=
          DFunLike.ext _ _ fun _ ↦ by simp [g₁]
        exact ⟨hΩle, Or.inr ⟨v₀, hv₀, (SameContiguityClass.of_eqOn hincl.symm).trans
          (hconst ▸ hcc_ord.comp_right π)⟩⟩
      · have hbot : Ω i = ⊥ := by
          rw [← vertices_eq_empty_iff]
          exact eq_empty_iff_forall_notMem.mpr fun p hp ↦
            hSi ⟨p, hp.2 (Finset.mem_singleton_self p)⟩
        exact hbot ▸ isCategoricalSubcomplex_bot K

private theorem isOpen_withLowerSet_subcomplexFaces {α : Type*}
    (K : AbstractSimplicialComplex α) (Ω : PreAbstractSimplicialComplex α) :
    IsOpen (Topology.WithLowerSet.ofLowerSet ⁻¹' {σ : Face K | σ.1 ∈ Ω}) :=
  Topology.WithLowerSet.isOpen_ofLowerSet_preimage.mpr fun _ τ hτσ hσΩ ↦
    (Ω.isRelLowerSet_faces hσΩ).2 hτσ (K.isRelLowerSet_faces τ.2).1

private def mkSubcomplexFaceContMap {α : Type*}
    (K : AbstractSimplicialComplex α) (Ω : PreAbstractSimplicialComplex α)
    (F : ∀ σ : Finset α, σ ∈ Ω → Face K)
    (hmono : ∀ ⦃σ τ : Finset α⦄ (hσ : σ ∈ Ω) (hτ : τ ∈ Ω), τ ⊆ σ → F τ hτ ≤ F σ hσ) :
    C((Topology.WithLowerSet.ofLowerSet ⁻¹' {σ : Face K | σ.1 ∈ Ω} :
        Set (Topology.WithLowerSet (Face K))),
      Topology.WithLowerSet (Face K)) where
  toFun u := Topology.WithLowerSet.toLowerSet (F (Topology.WithLowerSet.ofLowerSet u.1).1 u.2)
  continuous_toFun := continuous_def.mpr fun V hV ↦ by
    have hVlow : IsLowerSet (Topology.WithLowerSet.toLowerSet ⁻¹' V) :=
      Topology.WithLowerSet.isLowerSet_toLowerSet_preimage.mpr hV
    let W : Set (Face K) :=
      {σ : Face K | ∃ h : σ.1 ∈ Ω, F σ.1 h ∈ Topology.WithLowerSet.toLowerSet ⁻¹' V}
    have hWopen : IsOpen (Topology.WithLowerSet.ofLowerSet ⁻¹' W) :=
      Topology.WithLowerSet.isOpen_ofLowerSet_preimage.mpr fun _ τ hτσ ⟨hσ, hσV⟩ ↦
        ⟨(Ω.isRelLowerSet_faces hσ).2 hτσ (K.isRelLowerSet_faces τ.2).1,
          hVlow (hmono hσ _ hτσ) hσV⟩
    have hpre_eq :
        (fun u : (Topology.WithLowerSet.ofLowerSet ⁻¹' {σ : Face K | σ.1 ∈ Ω} :
            Set (Topology.WithLowerSet (Face K))) ↦
          Topology.WithLowerSet.toLowerSet (F (Topology.WithLowerSet.ofLowerSet u.1).1 u.2)) ⁻¹'
            V =
          Subtype.val ⁻¹' (Topology.WithLowerSet.ofLowerSet ⁻¹' W) := by
      ext u; exact ⟨fun hu ↦ ⟨u.2, hu⟩, fun ⟨_, hu⟩ ↦ hu⟩
    exact hpre_eq ▸ hWopen.preimage continuous_subtype_val

private def subcomplexFaceMap {α : Type*} [DecidableEq α]
    {K : AbstractSimplicialComplex α} {Ω : PreAbstractSimplicialComplex α}
    (f : SimplicialMap Ω K.toPreAbstractSimplicialComplex) :
    C((Topology.WithLowerSet.ofLowerSet ⁻¹' {σ : Face K | σ.1 ∈ Ω} :
        Set (Topology.WithLowerSet (Face K))),
      Topology.WithLowerSet (Face K)) :=
  mkSubcomplexFaceContMap K Ω (fun σ hσ ↦ ⟨σ.image f, f.map_face hσ⟩)
    (fun _ _ _ _ hτσ ↦ Finset.image_subset_image hτσ)

private theorem subcomplexFaceMap_homotopic_of_sameContiguityClass {α : Type*} [DecidableEq α]
    {K : AbstractSimplicialComplex α} {Ω : PreAbstractSimplicialComplex α}
    {f g : SimplicialMap Ω K.toPreAbstractSimplicialComplex} (hcc : SameContiguityClass f g) :
    (subcomplexFaceMap f).Homotopic (subcomplexFaceMap g) := by
  induction hcc with
  | refl => exact Homotopic.refl _
  | @tail b c _ hbc ih =>
    let mMap := mkSubcomplexFaceContMap K Ω
      (fun σ hσ ↦ ⟨σ.image b ∪ σ.image c, areContiguous_iff.mp hbc hσ⟩)
      (fun _ _ _ _ hτσ ↦ Finset.union_subset_union
        (Finset.image_mono b hτσ) (Finset.image_mono c hτσ))
    exact ih.trans <| (withLowerSet_homotopic_of_le (g := mMap) fun _ ↦ Finset.subset_union_left
      ).trans (withLowerSet_homotopic_of_le (g := mMap) fun _ ↦ Finset.subset_union_right).symm

/-- **Face-poset comparison inequality (`cat(Face(K)) ≤ scat(K)`)**: for any abstract simplicial
complex `K`, the Lusternik--Schnirelmann category of its face poset equipped with the lower-set
topology is at most its unreduced simplicial Lusternik--Schnirelmann category. -/
theorem lsCategoryCount_withLowerSet_face_le_unreducedSimplicialLSCat {α : Type*} [DecidableEq α]
    (K : AbstractSimplicialComplex α) :
    TauCeti.lsCategoryCount (Topology.WithLowerSet (Face K)) Set.univ ≤
      unreducedSimplicialLSCat K.toPreAbstractSimplicialComplex := by
  cases hscat : unreducedSimplicialLSCat K.toPreAbstractSimplicialComplex with
  | top => exact le_top
  | coe n =>
    obtain ⟨Ω, hcov, hcat⟩ := unreducedSimplicialLSCat_le_natCast_iff.mp (le_of_eq hscat)
    suffices hcover :
        Nonempty (TauCeti.LSCategoricalCover (Topology.WithLowerSet (Face K)) Set.univ n) from
      hcover.elim TauCeti.LSCategoricalCover.lsCategoryCount_le
    let U : Fin n → Opens (Topology.WithLowerSet (Face K)) := fun i ↦
      ⟨Topology.WithLowerSet.ofLowerSet ⁻¹' {σ : Face K | σ.1 ∈ Ω i},
        isOpen_withLowerSet_subcomplexFaces K (Ω i)⟩
    refine ⟨{
      opens := U
      subset_iUnion := fun x _ ↦ by
        obtain ⟨i, hi⟩ := hcov (Topology.WithLowerSet.ofLowerSet x).1
          (Topology.WithLowerSet.ofLowerSet x).2
        exact mem_iUnion.mpr ⟨i, hi⟩
      nullhomotopic := fun i ↦ ?_ }⟩
    have hKne : K.toPreAbstractSimplicialComplex ≠ ⊥ := fun hbot ↦ by
      have hn0 : n = 0 := by simpa [hbot] using hscat.symm
      exact (hn0 ▸ i).elim0
    obtain ⟨hΩ, hbot_or⟩ := isCategoricalSubcomplex_iff.mp (hcat i)
    rcases hbot_or with hbot | ⟨v, hv, hcc⟩
    · obtain ⟨v₀, -⟩ := vertices_nonempty_iff.mpr hKne
      refine TauCeti.nullhomotopic_subtypeVal_of_subset_singleton
        (x := Topology.WithLowerSet.toLowerSet (⟨{v₀}, K.singleton_mem v₀⟩ : Face K)) fun y hy ↦ ?_
      change (Topology.WithLowerSet.ofLowerSet y).1 ∈ Ω i at hy
      rw [hbot] at hy; exact False.elim hy
    · have hcc_hom := subcomplexFaceMap_homotopic_of_sameContiguityClass hcc
      have hincl_eq : subcomplexFaceMap (SimplicialMap.inclusion hΩ) =
          subtypeVal (U i : Set (Topology.WithLowerSet (Face K))) := by
        ext u
        have himg : (Topology.WithLowerSet.ofLowerSet u.1).1.image (SimplicialMap.inclusion hΩ) =
            (Topology.WithLowerSet.ofLowerSet u.1).1 := by simp
        exact congrArg Topology.WithLowerSet.toLowerSet (Subtype.ext himg)
      let τv : Face K := ⟨{v}, K.singleton_mem v⟩
      have hconst_eq :
          subcomplexFaceMap
              (SimplicialMap.const (Ω i) K.toPreAbstractSimplicialComplex v
                (mem_vertices.mp hv)) =
            ContinuousMap.const (U i : Set (Topology.WithLowerSet (Face K)))
              (Topology.WithLowerSet.toLowerSet τv) := by
        ext u
        have hne := (K.isRelLowerSet_faces (Topology.WithLowerSet.ofLowerSet u.1).2).1
        exact congrArg Topology.WithLowerSet.toLowerSet
          (Subtype.ext (by simp [τv, Finset.image_const hne v]))
      rw [hincl_eq, hconst_eq] at hcc_hom
      exact ⟨Topology.WithLowerSet.toLowerSet τv, hcc_hom⟩

end OrderComplexContiguityAndComparisons

section BeatPointsAndStrongCollapsibility

private theorem comparable_apply_of_areContiguous_id {P : Type*} [PartialOrder P] [DecidableEq P]
    {g : SimplicialMap
      (TauCeti.AbstractSimplicialComplex.orderComplex P).toPreAbstractSimplicialComplex
      (TauCeti.AbstractSimplicialComplex.orderComplex P).toPreAbstractSimplicialComplex}
    (hg : AreContiguous (SimplicialMap.id _) g) {v y : P} (hvy : v ≤ y ∨ y ≤ v) :
    g v ≤ y ∨ y ≤ g v := by
  have hface : ({v, y} : Finset P) ∈
      (TauCeti.AbstractSimplicialComplex.orderComplex P).toPreAbstractSimplicialComplex :=
    mem_toPreAbstractSimplicialComplex.mpr
      ((TauCeti.AbstractSimplicialComplex.pair_mem_orderComplex_iff v y).mpr hvy)
  have hunion : ({v, y} : Finset P).image (SimplicialMap.id _) ∪
      ({v, y} : Finset P).image g ∈ TauCeti.AbstractSimplicialComplex.orderComplex P :=
    mem_toPreAbstractSimplicialComplex.mp (areContiguous_iff.mp hg hface)
  exact TauCeti.AbstractSimplicialComplex.le_or_le_of_mem_orderComplex hunion
    (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨v, by simp, rfl⟩))
    (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨y, by simp, by simp⟩))

/-- **Order-complex strong collapsibility implies existence of a beat point**: if `P` is a
nontrivial finite poset whose order complex `orderComplex P` is strongly collapsible, then `P` has a
down beat point (`∃ m < x, ∀ y < x, y ≤ m`) or an up beat point (`∃ m > x, ∀ y > x, m ≤ y`). -/
theorem exists_beat_of_isStronglyCollapsible_orderComplex {P : Type*} [PartialOrder P] [Finite P]
    [DecidableEq P] [Nontrivial P]
    (h : (TauCeti.AbstractSimplicialComplex.orderComplex
      P).toPreAbstractSimplicialComplex.IsStronglyCollapsible) :
    ∃ x : P, (∃ m < x, ∀ y < x, y ≤ m) ∨ (∃ m > x, ∀ y > x, m ≤ y) := by
  let K := (TauCeti.AbstractSimplicialComplex.orderComplex P).toPreAbstractSimplicialComplex
  obtain ⟨v₀, hv₀, hcc⟩ := isStronglyCollapsible_iff.mp h
  have hstep_exists : ∃ (g : SimplicialMap K K) (v : P),
      AreContiguous (SimplicialMap.id K) g ∧ g v ≠ v := by
    have hid_ne : SimplicialMap.id K ≠ SimplicialMap.const K K v₀ (mem_vertices.mp hv₀) := by
      obtain ⟨u, hu⟩ := exists_ne v₀
      exact fun heq ↦ hu (by simpa using DFunLike.congr_fun heq u)
    have hrec : ∀ {f : SimplicialMap K K},
        Relation.ReflTransGen AreContiguous f (SimplicialMap.const K K v₀ (mem_vertices.mp hv₀)) →
        f = SimplicialMap.id K →
        ∃ (g : SimplicialMap K K) (v : P), AreContiguous (SimplicialMap.id K) g ∧ g v ≠ v := by
      intro f hpath
      induction hpath using Relation.ReflTransGen.head_induction_on with
      | refl => exact fun hfid ↦ False.elim (hid_ne hfid.symm)
      | @head a b hab _ ih =>
        intro ha
        by_cases hbid : b = SimplicialMap.id K
        · exact ih hbid
        · subst ha
          have hex : ∃ v : P, b v ≠ v := by
            by_contra hall; push Not at hall
            exact hbid (DFunLike.ext _ _ fun v ↦ by simpa using hall v)
          obtain ⟨v, hv⟩ := hex; exact ⟨b, v, hab, hv⟩
    exact hrec (sameContiguityClass_def.mp hcc) rfl
  obtain ⟨g, v, hg, hgv⟩ := hstep_exists
  let w : P := g v
  rcases comparable_apply_of_areContiguous_id hg (Or.inl (le_rfl : v ≤ v)) with hwv | hvw
  · have hlt : w < v := lt_of_le_of_ne hwv hgv
    let B : Set P := {u : P | w < u ∧ u ≤ v}
    obtain ⟨x, hxmin⟩ := (Set.toFinite B).exists_minimal ⟨v, hlt, le_rfl⟩
    refine ⟨x, Or.inl ⟨w, hxmin.prop.1, fun y hyx ↦ ?_⟩⟩
    have hyv : y ≤ v := hyx.le.trans hxmin.prop.2
    rcases comparable_apply_of_areContiguous_id hg (Or.inr hyv) with hwy | hyw
    · by_cases hyw_eq : y = w
      · exact hyw_eq.le
      · exact False.elim (hyx.not_ge
          (hxmin.le_of_le ⟨lt_of_le_of_ne hwy (Ne.symm hyw_eq), hyv⟩ hyx.le))
    · exact hyw
  · have hlt : v < w := lt_of_le_of_ne hvw (Ne.symm hgv)
    let A : Set P := {u : P | v ≤ u ∧ u < w}
    obtain ⟨x, hxmax⟩ := (Set.toFinite A).exists_maximal ⟨v, le_rfl, hlt⟩
    refine ⟨x, Or.inr ⟨w, hxmax.prop.2, fun y hxy ↦ ?_⟩⟩
    have hvy : v ≤ y := hxmax.prop.1.trans hxy.le
    rcases comparable_apply_of_areContiguous_id hg (Or.inl hvy) with hwy | hyw
    · exact hwy
    · by_cases hyw_eq : y = w
      · exact hyw_eq.symm.le
      · exact False.elim (hxy.not_ge (hxmax.le_of_ge ⟨hvy, lt_of_le_of_ne hyw hyw_eq⟩ hxy.le))

end BeatPointsAndStrongCollapsibility

section OrderComplexWitnesses

/-- Positive nontrivial poset witness: the two-element chain `Fin 2` (`0 < 1`) has strongly
collapsible order complex of unreduced simplicial Lusternik--Schnirelmann category `1`. -/
theorem unreducedSimplicialLSCat_orderComplex_fin_two :
    unreducedSimplicialLSCat
      (TauCeti.AbstractSimplicialComplex.orderComplex (Fin 2)).toPreAbstractSimplicialComplex =
        1 := by
  rw [TauCeti.AbstractSimplicialComplex.orderComplex_eq_top,
    top_toPreAbstractSimplicialComplex, unreducedSimplicialLSCat_eq_one_iff]
  have hcone : (⊤ : PreAbstractSimplicialComplex (Fin 2)).IsCone (0 : Fin 2) :=
    ⟨Finset.singleton_nonempty 0, fun _ _ ↦ Finset.insert_nonempty _ _⟩
  exact hcone.isStronglyCollapsible

/-- Positive beat-point witness on `Fin 2` deduced from strong collapsibility of `orderComplex`. -/
theorem exists_beat_fin_two :
    ∃ x : Fin 2, (∃ m < x, ∀ y < x, y ≤ m) ∨ (∃ m > x, ∀ y > x, m ≤ y) :=
  exists_beat_of_isStronglyCollapsible_orderComplex
    (unreducedSimplicialLSCat_eq_one_iff.mp unreducedSimplicialLSCat_orderComplex_fin_two)

/-- Nontriviality of the connected six-element poset of proper nonempty subsets of `Fin 3`. -/
theorem nontrivial_properSubsets_fin_three :
    Nontrivial {S : Finset (Fin 3) // S.card = 1 ∨ S.card = 2} :=
  ⟨⟨{0}, Or.inl rfl⟩, ⟨{1}, Or.inl rfl⟩, by decide⟩

/-- Negative nontrivial connected poset witness: the six-element poset of proper nonempty subsets of
`Fin 3` (`{S : Finset (Fin 3) // S.card = 1 ∨ S.card = 2}`) has no beat points, hence its order
complex is not strongly collapsible. -/
theorem not_isStronglyCollapsible_orderComplex_properSubsets_fin_three :
    ¬ (TauCeti.AbstractSimplicialComplex.orderComplex
        {S : Finset (Fin 3) // S.card = 1 ∨ S.card = 2}
      ).toPreAbstractSimplicialComplex.IsStronglyCollapsible := by
  intro hsc
  have : Nontrivial {S : Finset (Fin 3) // S.card = 1 ∨ S.card = 2} :=
    nontrivial_properSubsets_fin_three
  obtain ⟨x, ⟨m, hmx, hm⟩ | ⟨m, hxm, hm⟩⟩ := exists_beat_of_isStronglyCollapsible_orderComplex hsc
  · have hmx_ssub : m.1 ⊂ x.1 := hmx
    have hcard : m.1.card < x.1.card := Finset.card_lt_card hmx_ssub
    rcases x.2 with hx1 | hx2 <;> rcases m.2 with hm1 | hm2 <;> try omega
    have hd_card : (x.1 \ m.1).card = 1 := by
      rw [Finset.card_sdiff_of_subset hmx_ssub.subset, hx2, hm1]
    let y : {S : Finset (Fin 3) // S.card = 1 ∨ S.card = 2} := ⟨x.1 \ m.1, Or.inl hd_card⟩
    have hyx : y < x := by
      change x.1 \ m.1 ⊂ x.1
      exact ssubset_iff_subset_ne.mpr ⟨Finset.sdiff_subset, fun heq ↦ by
        have := congrArg Finset.card heq; omega⟩
    have hynle : ¬ y ≤ m := fun hle ↦ hmx_ssub.not_subset fun a ha ↦
      if ham : a ∈ m.1 then ham else hle (Finset.mem_sdiff.mpr ⟨ha, ham⟩)
    exact hynle (hm y hyx)
  · have hxm_ssub : x.1 ⊂ m.1 := hxm
    have hcard : x.1.card < m.1.card := Finset.card_lt_card hxm_ssub
    rcases x.2 with hx1 | hx2 <;> rcases m.2 with hm1 | hm2 <;> try omega
    have hc_card : (Finset.univ \ m.1).card = 1 := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_fin, hm2]
    have hdisj : Disjoint x.1 (Finset.univ \ m.1) :=
      Finset.disjoint_left.mpr fun _ hax hac ↦ (Finset.mem_sdiff.mp hac).2 (hxm_ssub.subset hax)
    have hu_card : (x.1 ∪ (Finset.univ \ m.1)).card = 2 := by
      rw [Finset.card_union_of_disjoint hdisj, hx1, hc_card]
    let y : {S : Finset (Fin 3) // S.card = 1 ∨ S.card = 2} :=
      ⟨x.1 ∪ (Finset.univ \ m.1), Or.inr hu_card⟩
    have hxy : x < y := by
      change x.1 ⊂ x.1 ∪ (Finset.univ \ m.1)
      exact ssubset_iff_subset_ne.mpr ⟨Finset.subset_union_left, fun heq ↦ by
        have := congrArg Finset.card heq; omega⟩
    have hmnle : ¬ m ≤ y := fun hle ↦ hxm_ssub.not_subset fun a ham ↦
      (Finset.mem_union.mp (hle ham)).elim id fun hac ↦
        False.elim ((Finset.mem_sdiff.mp hac).2 ham)
    exact hmnle (hm y hxy)

end OrderComplexWitnesses

end AbstractSimplicialComplex

end PaperLib
