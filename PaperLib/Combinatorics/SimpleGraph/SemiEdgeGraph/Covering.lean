/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.SimpleGraph.SemiEdgeGraph.Defs
import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Data.Fintype.Pi

/-!
# Covering Projections, Fiber Decompositions, and Diagonal Common Coverings

This module develops covering projections of generalized graphs with semi-edges
(`PaperLib.SemiEdgeGraph`), their correspondence with `SimpleGraph` coverings, edge-image and
fiber-preimage decompositions, and the Angluin--Gardiner--Gross diagonal common covering
constructions:

1. **Covering projections (`PaperLib.SemiEdgeGraph.CoveringMap`)**: surjective vertex maps paired
   with incidence- and `mate`-equivariant dart maps bijective on every dart neighborhood,
   composition, unconditional dart surjectivity, degree/regularity invariance, and
   `PaperLib.SemiEdgeGraph.CoveringMap.ofDartMap`.
2. **Simple-graph covering equivalence (`PaperLib.SemiEdgeGraph.CoveringMap.ofSimpleGraphMap`)**:
   equivalence between `PaperLib.SemiEdgeGraph.CoveringMap (ofSimpleGraph G) (ofSimpleGraph H)`
   and surjective, adjacency-preserving, neighborhood-bijective vertex maps, plus
   `PaperLib.SemiEdgeGraph.IsSimple.coveringMapOfSimpleGraphToSimpleGraph`.
3. **Edge images, reflection, and fiber preimages**: preservation of loop darts and semi-edges,
   reflection of `NoSemiEdges`, `Loopless`, `NoParallelEdges`, and `IsSimple`, and fiber maps
   `fiberEquivOfOrdinary`, `fiberPermOfLoop`, and `fiberInvolutionOfSemiEdge`.
4. **Cycle orientations and diagonal `(a, b)`-common coverings**: balanced cycle orientations
   `PaperLib.SemiEdgeGraph.IsCycleTwoFactor.exists_cycleOrientation`, binary common coverings
   `PaperLib.SemiEdgeGraph.exists_commonCovering_of_hasABFactorization`, and $n$-ary family common
   coverings `PaperLib.SemiEdgeGraph.exists_commonCovering_family_of_hasABFactorization`.
5. **Bipartite double covers and the Angluin--Gardiner theorem**:
   `PaperLib.SemiEdgeGraph.fstCoveringMapTensorProd`, bipartite $1$-factorization
   `PaperLib.SemiEdgeGraph.hasABFactorization_of_bool_bipartite`, $1$-factorizable common
   coverings, and `PaperLib.SemiEdgeGraph.exists_simpleGraph_commonCovering`.

## Main definitions

* `PaperLib.SemiEdgeGraph.CoveringMap`, `PaperLib.SemiEdgeGraph.CoveringMap.id`,
  `PaperLib.SemiEdgeGraph.CoveringMap.comp`, `PaperLib.SemiEdgeGraph.CoveringMap.dartSetEquiv`,
  `PaperLib.SemiEdgeGraph.CoveringMap.ofDartMap`,
  `PaperLib.SemiEdgeGraph.CoveringMap.ofSimpleGraphMap`,
  `PaperLib.SemiEdgeGraph.IsSimple.coveringMapOfSimpleGraphToSimpleGraph`: covering projections,
  composition, local neighborhood equivalence, and pure-dart / simple-graph constructors.
* `PaperLib.SemiEdgeGraph.CoveringMap.liftDart`,
  `PaperLib.SemiEdgeGraph.CoveringMap.fiberEquiv`,
  `PaperLib.SemiEdgeGraph.CoveringMap.fiberEquivOfOrdinary`,
  `PaperLib.SemiEdgeGraph.CoveringMap.fiberPermOfLoop`,
  `PaperLib.SemiEdgeGraph.CoveringMap.fiberInvolutionOfSemiEdge`: unique dart lifting and vertex
  fiber transport maps along ordinary edges, loops, and semi-edges.
* `PaperLib.SemiEdgeGraph.abModelGraph`, `PaperLib.SemiEdgeGraph.commonCoveringAB`,
  `PaperLib.SemiEdgeGraph.fstCoveringMapTensorProd`: explicit $(a, b)$-factorized model graphs,
  diagonal common coverings, and canonical tensor-product covering projections.

## Main results

* `PaperLib.SemiEdgeGraph.CoveringMap.dartMap_surjective`,
  `PaperLib.SemiEdgeGraph.CoveringMap.eDegree_eq`,
  `PaperLib.SemiEdgeGraph.CoveringMap.degree_eq`,
  `PaperLib.SemiEdgeGraph.CoveringMap.isRegularOfDegree_iff`: unconditional dart surjectivity and
  degree/regularity preservation and reflection.
* `PaperLib.SemiEdgeGraph.exists_coveringMap_ofSimpleGraph_iff`,
  `PaperLib.SemiEdgeGraph.CoveringMap.isLoopDart_dartMap`,
  `PaperLib.SemiEdgeGraph.CoveringMap.isSemiEdge_dartMap`,
  `PaperLib.SemiEdgeGraph.CoveringMap.isSimple_of_coveringMap`,
  `PaperLib.SemiEdgeGraph.CoveringMap.fiberInvolutionOfSemiEdge_involutive`: simple-graph covering
  characterization, edge-class preservation/reflection, and semi-edge fiber involutions.
* `PaperLib.SemiEdgeGraph.IsCycleTwoFactor.exists_cycleOrientation`,
  `PaperLib.SemiEdgeGraph.exists_commonCovering_of_hasABFactorization`,
  `PaperLib.SemiEdgeGraph.exists_commonCovering_family_of_hasABFactorization`: balanced cycle
  orientations and binary/$n$-ary diagonal $(a, b)$-common coverings.
* `PaperLib.SemiEdgeGraph.hasABFactorization_of_bool_bipartite`,
  `PaperLib.SemiEdgeGraph.exists_simpleGraph_commonCovering_of_hasOneFactorization`,
  `PaperLib.SemiEdgeGraph.exists_simpleGraph_commonCovering`: bipartite $1$-factorization and
  the Angluin--Gardiner finite common covering theorem for regular simple graphs.

## References

* Malnič, A., Nedela, R., & Škoviera, M. (2000). Lifting graph automorphisms by voltage
  assignments. *European Journal of Combinatorics*, 21(7), 927–947.
  DOI: `10.1006/eujc.2000.0390`.
* Mednykh, A., & Nedela, R. (2006). Enumeration of unrooted maps of a given genus. *Journal of
  Combinatorial Theory, Series B*, 96(5), 706–729. DOI: `10.1016/j.jctb.2006.01.005`.
* Angluin, D., & Gardiner, A. (1981). Finite common coverings of pairs of regular graphs.
  *Journal of Combinatorial Theory, Series B*, 30(2), 184–187.
  DOI: `10.1016/0095-8956(81)90062-9`.
* Gross, J. L. (1974). Voltage graphs. *Discrete Mathematics*, 9(3), 239–246.
-/

public section

namespace PaperLib

open scoped Function

universe u₁ v₁ u₂ v₂ u₃ v₃ u v

namespace SemiEdgeGraph

/-! ### 1. Covering maps, composition, degree invariance, and pure-dart constructor -/

/-- A covering projection $(\pi_V, \pi_D) : G \to H$ between generalized graphs, consisting of a
surjective vertex map `vertMap` and a dart map `dartMap` compatible with `inc` and `mate` that
restricts to a bijection on every vertex dart neighborhood. -/
@[ext]
structure CoveringMap {V₁ : Type u₁} {D₁ : Type v₁} {V₂ : Type u₂} {D₂ : Type v₂}
    (G : SemiEdgeGraph V₁ D₁) (H : SemiEdgeGraph V₂ D₂) : Type (max u₁ v₁ u₂ v₂) where
  /-- The surjective vertex projection $\pi_V : V_1 \to V_2$. -/
  vertMap : V₁ → V₂
  /-- The dart projection $\pi_D : D_1 \to D_2$. -/
  dartMap : D₁ → D₂
  /-- Surjectivity of $\pi_V$ onto $V_2$. -/
  vertMap_surjective : Function.Surjective vertMap
  /-- Incidence compatibility $\mathrm{inc}_H(\pi_D(d)) = \pi_V(\mathrm{inc}_G(d))$. -/
  inc_dartMap : ∀ d : D₁, H.inc (dartMap d) = vertMap (G.inc d)
  /-- Involution equivariance $\iota_H(\pi_D(d)) = \pi_D(\iota_G(d))$. -/
  mate_dartMap : ∀ d : D₁, H.mate (dartMap d) = dartMap (G.mate d)
  /-- Local bijectivity $\pi_D|_{\Gamma_G(v)} : \Gamma_G(v) \to \Gamma_H(\pi_V(v))$. -/
  bijOn_dartSet : ∀ v : V₁, Set.BijOn dartMap (G.dartSet v) (H.dartSet (vertMap v))

attribute [simp, grind =] CoveringMap.inc_dartMap CoveringMap.mate_dartMap

namespace CoveringMap

section Basic

variable {V₁ : Type u₁} {D₁ : Type v₁} {V₂ : Type u₂} {D₂ : Type v₂}
  {V₃ : Type u₃} {D₃ : Type v₃}
  {G : SemiEdgeGraph V₁ D₁} {H : SemiEdgeGraph V₂ D₂} {K : SemiEdgeGraph V₃ D₃}

/-- The identity covering map on a generalized graph `G`. -/
@[expose] def id (G : SemiEdgeGraph V₁ D₁) : CoveringMap G G where
  vertMap := _root_.id
  dartMap := _root_.id
  vertMap_surjective := Function.surjective_id
  inc_dartMap _ := rfl
  mate_dartMap _ := rfl
  bijOn_dartSet _ := Set.bijOn_id _

@[simp] theorem id_vertMap (G : SemiEdgeGraph V₁ D₁) :
    (CoveringMap.id G).vertMap = _root_.id := rfl

@[simp] theorem id_dartMap (G : SemiEdgeGraph V₁ D₁) :
    (CoveringMap.id G).dartMap = _root_.id := rfl

/-- Composition of covering maps. -/
@[expose] def comp (ρ : CoveringMap H K) (π : CoveringMap G H) : CoveringMap G K where
  vertMap := ρ.vertMap ∘ π.vertMap
  dartMap := ρ.dartMap ∘ π.dartMap
  vertMap_surjective := ρ.vertMap_surjective.comp π.vertMap_surjective
  inc_dartMap d := by simp
  mate_dartMap d := by simp
  bijOn_dartSet v := (ρ.bijOn_dartSet (π.vertMap v)).comp (π.bijOn_dartSet v)

@[simp] theorem comp_vertMap (ρ : CoveringMap H K) (π : CoveringMap G H) :
    (ρ.comp π).vertMap = ρ.vertMap ∘ π.vertMap := rfl

@[simp] theorem comp_dartMap (ρ : CoveringMap H K) (π : CoveringMap G H) :
    (ρ.comp π).dartMap = ρ.dartMap ∘ π.dartMap := rfl

@[simp] theorem id_comp (π : CoveringMap G H) : (CoveringMap.id H).comp π = π := by ext <;> rfl

@[simp] theorem comp_id (π : CoveringMap G H) : π.comp (CoveringMap.id G) = π := by ext <;> rfl

theorem mapsTo_dartSet (π : CoveringMap G H) (v : V₁) :
    Set.MapsTo π.dartMap (G.dartSet v) (H.dartSet (π.vertMap v)) := (π.bijOn_dartSet v).mapsTo

theorem injOn_dartSet (π : CoveringMap G H) (v : V₁) : Set.InjOn π.dartMap (G.dartSet v) :=
  (π.bijOn_dartSet v).injOn

theorem surjOn_dartSet (π : CoveringMap G H) (v : V₁) :
    Set.SurjOn π.dartMap (G.dartSet v) (H.dartSet (π.vertMap v)) := (π.bijOn_dartSet v).surjOn

/-- Every covering map is unconditionally surjective on darts. -/
theorem dartMap_surjective (π : CoveringMap G H) : Function.Surjective π.dartMap := fun e ↦
  let ⟨v, hv⟩ := π.vertMap_surjective (H.inc e)
  let ⟨d, _, hde⟩ := π.surjOn_dartSet v (mem_dartSet.mpr hv.symm)
  ⟨d, hde⟩

/-- Local neighborhood bijection induced by a covering map at vertex `v`. -/
noncomputable def dartSetEquiv (π : CoveringMap G H) (v : V₁) :
    G.dartSet v ≃ H.dartSet (π.vertMap v) := (π.bijOn_dartSet v).equiv π.dartMap

@[simp] theorem dartSetEquiv_apply_coe (π : CoveringMap G H) (v : V₁) (d : G.dartSet v) :
    ((π.dartSetEquiv v d : H.dartSet (π.vertMap v)) : D₂) = π.dartMap d.1 := by
  rw [dartSetEquiv]; rfl

/-- Covering maps preserve extended vertex degrees. -/
theorem eDegree_eq (π : CoveringMap G H) (v : V₁) :
    G.eDegree v = H.eDegree (π.vertMap v) := by
  rw [eDegree_def, eDegree_def, Set.encard, Set.encard]
  exact ENat.card_congr (π.dartSetEquiv v)

/-- Covering maps preserve natural vertex degrees. -/
theorem degree_eq (π : CoveringMap G H) (v : V₁) :
    G.degree v = H.degree (π.vertMap v) := by
  rw [degree_def, degree_def, Set.ncard_def, Set.ncard_def, ← eDegree_def, ← eDegree_def,
    π.eDegree_eq v]

/-- Covering maps both preserve and reflect `d`-regularity. -/
theorem isRegularOfDegree_iff (π : CoveringMap G H) {d : ℕ} :
    G.IsRegularOfDegree d ↔ H.IsRegularOfDegree d := by
  simp only [SemiEdgeGraph.isRegularOfDegree_iff, ← eDegree_def]
  refine ⟨fun hG w ↦ ?_, fun hH v ↦ by rw [π.eDegree_eq v, hH]⟩
  obtain ⟨v, rfl⟩ := π.vertMap_surjective w
  exact (π.eDegree_eq v).symm.trans (hG v)

/-- Pure-dart constructor for `CoveringMap` when neither `G` nor `H` has isolated vertices. -/
@[expose] noncomputable def ofDartMap (f : D₁ → D₂)
    (hG : ∀ v : V₁, (G.dartSet v).Nonempty) (hH : ∀ w : V₂, (H.dartSet w).Nonempty)
    (hf_surj : Function.Surjective f)
    (hf_inc : ∀ ⦃d₁ d₂ : D₁⦄, G.inc d₁ = G.inc d₂ → H.inc (f d₁) = H.inc (f d₂))
    (hf_mate : ∀ d : D₁, H.mate (f d) = f (G.mate d))
    (hf_bij : ∀ (v : V₁) (d : D₁), G.inc d = v →
      Set.BijOn f (G.dartSet v) (H.dartSet (H.inc (f d)))) :
    CoveringMap G H where
  vertMap v := H.inc (f (hG v).some)
  dartMap := f
  vertMap_surjective w := by
    obtain ⟨d, hd⟩ := hf_surj (hH w).some
    refine ⟨G.inc d, ?_⟩
    dsimp only
    rw [hf_inc (mem_dartSet.mp (hG (G.inc d)).some_mem), hd]
    exact mem_dartSet.mp (hH w).some_mem
  inc_dartMap d := hf_inc (mem_dartSet.mp (hG (G.inc d)).some_mem).symm
  mate_dartMap := hf_mate
  bijOn_dartSet v := hf_bij v (hG v).some (mem_dartSet.mp (hG v).some_mem)

@[simp] theorem ofDartMap_dartMap (f : D₁ → D₂) (hG : ∀ v : V₁, (G.dartSet v).Nonempty)
    (hH : ∀ w : V₂, (H.dartSet w).Nonempty) (hf_surj : Function.Surjective f)
    (hf_inc : ∀ ⦃d₁ d₂ : D₁⦄, G.inc d₁ = G.inc d₂ → H.inc (f d₁) = H.inc (f d₂))
    (hf_mate : ∀ d : D₁, H.mate (f d) = f (G.mate d))
    (hf_bij : ∀ (v : V₁) (d : D₁), G.inc d = v →
      Set.BijOn f (G.dartSet v) (H.dartSet (H.inc (f d)))) :
    (ofDartMap f hG hH hf_surj hf_inc hf_mate hf_bij).dartMap = f := rfl

end Basic

/-! ### 2. Equivalence with `SimpleGraph` covering maps -/

section SimpleGraphBridge

variable {V₁ : Type u₁} {V₂ : Type u₂} {G : SimpleGraph V₁} {H : SimpleGraph V₂}

private lemma ofSimpleGraph_dartMap_snd (π : CoveringMap (ofSimpleGraph G) (ofSimpleGraph H))
    (d : G.Dart) : (π.dartMap d).snd = π.vertMap d.snd :=
  calc
    (π.dartMap d).snd = (ofSimpleGraph H).inc ((ofSimpleGraph H).mate (π.dartMap d)) := rfl
    _ = (ofSimpleGraph H).inc (π.dartMap ((ofSimpleGraph G).mate d)) := by rw [π.mate_dartMap]
    _ = π.vertMap ((ofSimpleGraph G).inc ((ofSimpleGraph G).mate d)) := π.inc_dartMap _
    _ = π.vertMap d.snd := rfl

/-- The vertex map of a covering between simple graphs preserves adjacency. -/
theorem adj_vertMap_of_ofSimpleGraph (π : CoveringMap (ofSimpleGraph G) (ofSimpleGraph H))
    {x y : V₁} (h : G.Adj x y) : H.Adj (π.vertMap x) (π.vertMap y) := by
  let d : G.Dart := ⟨(x, y), h⟩
  simpa only [show (π.dartMap d).fst = π.vertMap x from π.inc_dartMap d,
    π.ofSimpleGraph_dartMap_snd d] using (π.dartMap d).adj

/-- A covering between simple graphs restricts to a bijection on every `SimpleGraph.neighborSet`. -/
theorem bijOn_neighborSet_of_ofSimpleGraph (π : CoveringMap (ofSimpleGraph G) (ofSimpleGraph H))
    (v : V₁) : Set.BijOn π.vertMap (G.neighborSet v) (H.neighborSet (π.vertMap v)) := by
  refine ⟨fun w hw ↦ π.adj_vertMap_of_ofSimpleGraph hw, ?_, ?_⟩
  · intro w₁ hw₁ w₂ hw₂ heq
    let d₁ : G.Dart := ⟨(v, w₁), hw₁⟩
    let d₂ : G.Dart := ⟨(v, w₂), hw₂⟩
    have hd : π.dartMap d₁ = π.dartMap d₂ := SimpleGraph.Dart.ext _ _ (Prod.ext
      ((π.inc_dartMap d₁).trans (π.inc_dartMap d₂).symm)
      ((π.ofSimpleGraph_dartMap_snd d₁).trans (heq.trans (π.ofSimpleGraph_dartMap_snd d₂).symm)))
    exact congrArg (fun d : G.Dart ↦ d.snd)
      (π.injOn_dartSet v (mem_dartSet.mpr rfl) (mem_dartSet.mpr rfl) hd)
  · intro z hz
    let e : H.Dart := ⟨(π.vertMap v, z), hz⟩
    obtain ⟨d, hdv, hde⟩ := π.surjOn_dartSet v
      (show e ∈ (ofSimpleGraph H).dartSet (π.vertMap v) from mem_dartSet.mpr rfl)
    exact ⟨d.snd, (mem_dartSet.mp hdv) ▸ d.adj,
      (π.ofSimpleGraph_dartMap_snd d).symm.trans (congrArg (fun x : H.Dart ↦ x.snd) hde)⟩

/-- Lift a surjective, adjacency-preserving, neighborhood-bijective vertex map between simple graphs
to a `CoveringMap (ofSimpleGraph G) (ofSimpleGraph H)`. -/
@[expose] def ofSimpleGraphMap (f : V₁ → V₂) (hf_surj : Function.Surjective f)
    (hf_adj : ∀ ⦃x y : V₁⦄, G.Adj x y → H.Adj (f x) (f y))
    (hf_bij : ∀ v : V₁, Set.BijOn f (G.neighborSet v) (H.neighborSet (f v))) :
    CoveringMap (ofSimpleGraph G) (ofSimpleGraph H) where
  vertMap := f
  dartMap d := ⟨(f d.fst, f d.snd), hf_adj d.adj⟩
  vertMap_surjective := hf_surj
  inc_dartMap _ := rfl
  mate_dartMap _ := rfl
  bijOn_dartSet v := by
    refine ⟨fun d hd ↦ by simpa using congrArg f (mem_dartSet.mp hd), ?_, ?_⟩
    · intro d₁ hd₁ d₂ hd₂ heq
      have hv₁ : d₁.fst = v := mem_dartSet.mp hd₁
      have hv₂ : d₂.fst = v := mem_dartSet.mp hd₂
      have hw : d₁.snd = d₂.snd := (hf_bij v).injOn (hv₁ ▸ d₁.adj) (hv₂ ▸ d₂.adj)
        (congrArg (fun e : H.Dart ↦ e.snd) heq)
      exact SimpleGraph.Dart.ext _ _ (Prod.ext (hv₁.trans hv₂.symm) hw)
    · intro e he
      have hefst : e.fst = f v := mem_dartSet.mp he
      obtain ⟨w, hw, hfw⟩ := (hf_bij v).surjOn (show e.snd ∈ H.neighborSet (f v) from hefst ▸ e.adj)
      exact ⟨⟨(v, w), hw⟩, mem_dartSet.mpr rfl,
        SimpleGraph.Dart.ext _ _ (Prod.ext hefst.symm hfw)⟩

@[simp] theorem ofSimpleGraphMap_vertMap (f : V₁ → V₂) (hf_surj : Function.Surjective f)
    (hf_adj : ∀ ⦃x y : V₁⦄, G.Adj x y → H.Adj (f x) (f y))
    (hf_bij : ∀ v : V₁, Set.BijOn f (G.neighborSet v) (H.neighborSet (f v))) :
    (ofSimpleGraphMap f hf_surj hf_adj hf_bij).vertMap = f := rfl

end SimpleGraphBridge

end CoveringMap

/-- Characterization of coverings between simple graphs in terms of vertex maps. -/
theorem exists_coveringMap_ofSimpleGraph_iff {V₁ : Type u₁} {V₂ : Type u₂}
    {G : SimpleGraph V₁} {H : SimpleGraph V₂} (f : V₁ → V₂) :
    (∃ π : CoveringMap (ofSimpleGraph G) (ofSimpleGraph H), π.vertMap = f) ↔
      Function.Surjective f ∧ (∀ ⦃x y : V₁⦄, G.Adj x y → H.Adj (f x) (f y)) ∧
        ∀ v : V₁, Set.BijOn f (G.neighborSet v) (H.neighborSet (f v)) :=
  ⟨fun ⟨π, h⟩ ↦ h ▸ ⟨π.vertMap_surjective, fun _ _ ha ↦ π.adj_vertMap_of_ofSimpleGraph ha,
    π.bijOn_neighborSet_of_ofSimpleGraph⟩,
    fun ⟨hs, ha, hb⟩ ↦ ⟨CoveringMap.ofSimpleGraphMap f hs ha hb, rfl⟩⟩

/-- For any simple generalized graph `G`, `ofSimpleGraph G.toSimpleGraph` covers `G` via the
identity on vertices. -/
noncomputable def IsSimple.coveringMapOfSimpleGraphToSimpleGraph {V : Type u} {D : Type v}
    {G : SemiEdgeGraph V D} (hS : G.IsSimple) :
    CoveringMap (ofSimpleGraph G.toSimpleGraph) G where
  vertMap := id
  dartMap e := ((hS.toSimpleGraph_adj).mp e.adj).choose
  vertMap_surjective := Function.surjective_id
  inc_dartMap e := ((hS.toSimpleGraph_adj).mp e.adj).choose_spec.1
  mate_dartMap e := by
    have he := ((hS.toSimpleGraph_adj).mp e.adj).choose_spec
    have hsym := ((hS.toSimpleGraph_adj).mp e.symm.adj).choose_spec
    refine hS.eq_of_inc_eq (he.2.trans hsym.1.symm) ?_
    rw [G.mate_mate, he.1]; exact hsym.2.symm
  bijOn_dartSet v := by
    refine ⟨fun e he ↦ mem_dartSet.mpr
      ((((hS.toSimpleGraph_adj).mp e.adj).choose_spec.1).trans (mem_dartSet.mp he)),
      fun e₁ _ e₂ _ h ↦ ?_, fun d hd ↦ ?_⟩
    · dsimp only at h
      have h₁ := ((hS.toSimpleGraph_adj).mp e₁.adj).choose_spec
      have h₂ := ((hS.toSimpleGraph_adj).mp e₂.adj).choose_spec
      exact SimpleGraph.Dart.ext _ _ (Prod.ext
        (h₁.1.symm.trans (h ▸ h₂.1)) (h₁.2.symm.trans (h ▸ h₂.2)))
    · have hdv : G.inc d = v := mem_dartSet.mp hd
      let e : G.toSimpleGraph.Dart :=
        ⟨(v, G.inc (G.mate d)), (hS.toSimpleGraph_adj).mpr ⟨d, hdv, rfl⟩⟩
      have he := ((hS.toSimpleGraph_adj).mp e.adj).choose_spec
      exact ⟨e, mem_dartSet.mpr rfl, hS.eq_of_inc_eq (he.1.trans hdv.symm) he.2⟩

@[simp] theorem IsSimple.coveringMapOfSimpleGraphToSimpleGraph_vertMap {V : Type u} {D : Type v}
    {G : SemiEdgeGraph V D} (hS : G.IsSimple) :
    hS.coveringMapOfSimpleGraphToSimpleGraph.vertMap = id := by
  rw [coveringMapOfSimpleGraphToSimpleGraph]

/-! ### 3. Edge images, property reflection, and fiber preimage structure -/

namespace CoveringMap

section EdgeAndFiber

variable {V₁ : Type u₁} {D₁ : Type v₁} {V₂ : Type u₂} {D₂ : Type v₂}
  {G : SemiEdgeGraph V₁ D₁} {H : SemiEdgeGraph V₂ D₂}

/-- The image of a loop dart under a covering map is a loop dart. -/
theorem isLoopDart_dartMap (π : CoveringMap G H) {d : D₁} (hd : G.IsLoopDart d) :
    H.IsLoopDart (π.dartMap d) := by
  obtain ⟨hne, hinc⟩ := isLoopDart_iff.mp hd
  rw [isLoopDart_iff, π.mate_dartMap, π.inc_dartMap, π.inc_dartMap, hinc]
  exact ⟨fun heq ↦ hne (π.injOn_dartSet (G.inc d) (mem_dartSet.mpr hinc) (G.inc_mem_dartSet d) heq),
    rfl⟩

/-- The image of a semi-edge under a covering map is a semi-edge. -/
theorem isSemiEdge_dartMap (π : CoveringMap G H) {d : D₁} (hd : G.IsSemiEdge d) :
    H.IsSemiEdge (π.dartMap d) := by
  rw [isSemiEdge_iff, π.mate_dartMap, isSemiEdge_iff.mp hd]

/-- The image of any dart under a covering map is an ordinary dart, a loop dart, or a semi-edge. -/
theorem image_isOrdinaryDart (π : CoveringMap G H) (d : D₁) :
    H.IsOrdinaryDart (π.dartMap d) ∨ H.IsLoopDart (π.dartMap d) ∨
      H.IsSemiEdge (π.dartMap d) :=
  (H.isSemiEdge_or_isLoopDart_or_isOrdinaryDart (π.dartMap d)).elim
    (fun hs ↦ Or.inr (Or.inr hs)) (fun h ↦ h.elim (fun hl ↦ Or.inr (Or.inl hl)) Or.inl)

/-- Any dart mapping to an ordinary dart under a covering map is itself an ordinary dart. -/
theorem isOrdinaryDart_of_dartMap (π : CoveringMap G H) {d : D₁}
    (he : H.IsOrdinaryDart (π.dartMap d)) : G.IsOrdinaryDart d :=
  isOrdinaryDart_iff.mpr fun hinc ↦ isOrdinaryDart_iff.mp he
    (by rw [π.mate_dartMap, π.inc_dartMap, π.inc_dartMap, hinc])

/-- Covering maps reflect `NoSemiEdges`. -/
theorem noSemiEdges_of_coveringMap (π : CoveringMap G H) (hH : H.NoSemiEdges) : G.NoSemiEdges :=
  noSemiEdges_iff.mpr fun d hd ↦ noSemiEdges_iff.mp hH (π.dartMap d) (π.isSemiEdge_dartMap hd)

/-- Covering maps reflect `Loopless`. -/
theorem loopless_of_coveringMap (π : CoveringMap G H) (hH : H.Loopless) : G.Loopless :=
  loopless_iff.mpr fun d hd ↦ loopless_iff.mp hH (π.dartMap d) (π.isLoopDart_dartMap hd)

/-- Covering maps reflect `NoParallelEdges` when the target has neither semi-edges nor loops. -/
theorem noParallelEdges_of_coveringMap (π : CoveringMap G H)
    (hNS : H.NoSemiEdges) (hL : H.Loopless) (hNP : H.NoParallelEdges) : G.NoParallelEdges := by
  rw [noParallelEdges_def] at hNP ⊢
  intro d₁ d₂ _ _ h₁ h₂
  have ho := isOrdinaryDart_of_noSemiEdges_of_loopless hNS hL
  exact π.injOn_dartSet (G.inc d₁) (G.inc_mem_dartSet d₁) (mem_dartSet.mpr h₁.symm)
    (hNP (ho _) (ho _) (by rw [π.inc_dartMap, π.inc_dartMap, h₁])
      (by rw [π.mate_dartMap, π.mate_dartMap, π.inc_dartMap, π.inc_dartMap, h₂]))

/-- Covering maps reflect simplicity: any covering of a simple graph is simple. -/
theorem isSimple_of_coveringMap (π : CoveringMap G H) (hH : H.IsSimple) : G.IsSimple :=
  isSimple_iff.mpr ⟨π.noSemiEdges_of_coveringMap hH.noSemiEdges,
    π.loopless_of_coveringMap hH.loopless,
    π.noParallelEdges_of_coveringMap hH.noSemiEdges hH.loopless hH.noParallelEdges⟩

/-- The unique lift of a target dart `e` (`H.inc e = π.vertMap v`) in `G.dartSet v`. -/
noncomputable def liftDart (π : CoveringMap G H) (v : V₁) {e : D₂} (he : H.inc e = π.vertMap v) :
    D₁ := (π.surjOn_dartSet v (mem_dartSet.mpr he)).choose

@[simp] theorem liftDart_inc (π : CoveringMap G H) (v : V₁) {e : D₂} (he : H.inc e = π.vertMap v) :
    G.inc (π.liftDart v he) = v :=
  mem_dartSet.mp (π.surjOn_dartSet v (mem_dartSet.mpr he)).choose_spec.1

@[simp] theorem dartMap_liftDart (π : CoveringMap G H) (v : V₁) {e : D₂}
    (he : H.inc e = π.vertMap v) : π.dartMap (π.liftDart v he) = e :=
  (π.surjOn_dartSet v (mem_dartSet.mpr he)).choose_spec.2

theorem liftDart_unique (π : CoveringMap G H) {v : V₁} {e : D₂} (he : H.inc e = π.vertMap v)
    {d : D₁} (hdv : G.inc d = v) (hde : π.dartMap d = e) : d = π.liftDart v he :=
  π.injOn_dartSet v (mem_dartSet.mpr hdv) (mem_dartSet.mpr (π.liftDart_inc v he))
    (hde.trans (π.dartMap_liftDart v he).symm)

private lemma liftDart_congr (π : CoveringMap G H) {v₁ v₂ : V₁} {e₁ e₂ : D₂}
    (hv : v₁ = v₂) (he : e₁ = e₂) (h₁ : H.inc e₁ = π.vertMap v₁) (h₂ : H.inc e₂ = π.vertMap v₂) :
    π.liftDart v₁ h₁ = π.liftDart v₂ h₂ := by subst hv; subst he; rfl

private lemma liftDart_mate_eq (π : CoveringMap G H) (v : V₁) {e : D₂}
    (he : H.inc e = π.vertMap v) :
    π.liftDart (G.inc (G.mate (π.liftDart v he)))
      (by rw [← π.inc_dartMap, ← π.mate_dartMap, π.dartMap_liftDart]) =
      G.mate (π.liftDart v he) :=
  (π.liftDart_unique _ rfl (by rw [← π.mate_dartMap, π.dartMap_liftDart])).symm

/-- Fiber transport bijection along any dart `e : D₂`. -/
noncomputable def fiberEquiv (π : CoveringMap G H) (e : D₂) :
    {x : V₁ // π.vertMap x = H.inc e} ≃ {y : V₁ // π.vertMap y = H.inc (H.mate e)} where
  toFun x := ⟨G.inc (G.mate (π.liftDart x.1 x.2.symm)),
    by rw [← π.inc_dartMap, ← π.mate_dartMap, π.dartMap_liftDart]⟩
  invFun y := ⟨G.inc (G.mate (π.liftDart y.1 y.2.symm)),
    by rw [← π.inc_dartMap, ← π.mate_dartMap, π.dartMap_liftDart, H.mate_mate]⟩
  left_inv x := Subtype.ext <| by
    dsimp only; rw [π.liftDart_mate_eq x.1 x.2.symm, G.mate_mate, π.liftDart_inc]
  right_inv y := Subtype.ext <| by
    dsimp only
    have hc := π.liftDart_congr (v₁ := G.inc (G.mate (π.liftDart y.1 y.2.symm)))
      (e₁ := e) (e₂ := H.mate (H.mate e)) rfl (H.mate_mate e).symm
      (by rw [← π.inc_dartMap, ← π.mate_dartMap, π.dartMap_liftDart, H.mate_mate])
      (by rw [← π.inc_dartMap, ← π.mate_dartMap, π.dartMap_liftDart])
    rw [hc, π.liftDart_mate_eq y.1 y.2.symm, G.mate_mate, π.liftDart_inc]

/-- Preimage matching bijection $\pi_V^{-1}(u) \simeq \pi_V^{-1}(v)$ induced by an ordinary dart
`e`. -/
noncomputable def fiberEquivOfOrdinary (π : CoveringMap G H) (e : D₂) :
    {x : V₁ // π.vertMap x = H.inc e} ≃ {y : V₁ // π.vertMap y = H.inc (H.mate e)} :=
  π.fiberEquiv e

/-- Every lift of an ordinary dart `e` at `x ∈ π_V⁻¹(H.inc e)` is an ordinary dart in `G`. -/
theorem isOrdinaryDart_liftDart_of_isOrdinaryDart (π : CoveringMap G H) {e : D₂}
    (he : H.IsOrdinaryDart e) (x : {x : V₁ // π.vertMap x = H.inc e}) :
    G.IsOrdinaryDart (π.liftDart x.1 x.2.symm) :=
  π.isOrdinaryDart_of_dartMap (by rwa [π.dartMap_liftDart])

/-- Cycle permutation on the vertex fiber $\pi_V^{-1}(u)$ induced by a loop dart `e`. -/
noncomputable def fiberPermOfLoop (π : CoveringMap G H) {e : D₂} (he : H.IsLoopDart e) :
    Equiv.Perm {x : V₁ // π.vertMap x = H.inc e} :=
  (π.fiberEquiv e).trans (Equiv.subtypeEquivRight fun _ ↦ by rw [(isLoopDart_iff.mp he).2])

/-- No lift of a loop dart `e` is a semi-edge in `G`. -/
theorem not_isSemiEdge_liftDart_of_isLoopDart (π : CoveringMap G H) {e : D₂}
    (he : H.IsLoopDart e) (x : {x : V₁ // π.vertMap x = H.inc e}) :
    ¬ G.IsSemiEdge (π.liftDart x.1 x.2.symm) := fun hs ↦
  (isLoopDart_iff.mp he).1 (by simpa [isSemiEdge_iff] using π.isSemiEdge_dartMap hs)

/-- Involution on the vertex fiber $\pi_V^{-1}(u)$ induced by a semi-edge `e`. -/
noncomputable def fiberInvolutionOfSemiEdge (π : CoveringMap G H) {e : D₂} (he : H.IsSemiEdge e) :
    Equiv.Perm {x : V₁ // π.vertMap x = H.inc e} :=
  (π.fiberEquiv e).trans (Equiv.subtypeEquivRight fun _ ↦ by rw [isSemiEdge_iff.mp he])

/-- The permutation induced on $\pi_V^{-1}(H.\mathrm{inc}(e))$ by a semi-edge `e` is involutive. -/
theorem fiberInvolutionOfSemiEdge_involutive (π : CoveringMap G H) {e : D₂}
    (he : H.IsSemiEdge e) : Function.Involutive (π.fiberInvolutionOfSemiEdge he) := fun x ↦ by
  apply Subtype.ext
  simp only [fiberInvolutionOfSemiEdge, fiberEquiv, Equiv.trans_apply,
    Equiv.subtypeEquivRight_apply_coe, Equiv.coe_fn_mk]
  have hc := π.liftDart_congr (v₁ := G.inc (G.mate (π.liftDart x.1 x.2.symm)))
    (e₁ := e) (e₂ := H.mate e) rfl (isSemiEdge_iff.mp he).symm
    (by rw [← π.inc_dartMap, ← π.mate_dartMap, π.dartMap_liftDart, isSemiEdge_iff.mp he])
    (by rw [← π.inc_dartMap, ← π.mate_dartMap, π.dartMap_liftDart])
  rw [hc, π.liftDart_mate_eq x.1 x.2.symm, G.mate_mate, π.liftDart_inc]

end EdgeAndFiber

end CoveringMap

/-! ### 4. Cycle-factor orientations and diagonal `(a, b)`-common coverings -/

section CommonCoveringAB

private lemma exists_involution_selector {α : Type*} (f : α → α)
    (hf_inv : Function.Involutive f) (hf_ne : ∀ x, f x ≠ x) :
    ∃ P : Set α, ∀ x, f x ∈ P ↔ x ∉ P := by
  let r : α → α → Prop := fun a b ↦ a = b ∨ a = f b
  have heq : Equivalence r :=
    { refl := fun _ ↦ Or.inl rfl
      symm := by rintro a b (rfl | rfl) <;> [exact Or.inl rfl; exact Or.inr (hf_inv _).symm]
      trans := by
        rintro a b c (rfl | rfl) (rfl | rfl) <;>
          [exact Or.inl rfl; exact Or.inr rfl; exact Or.inr rfl; exact Or.inl (hf_inv _)] }
  let s : Setoid α := ⟨r, heq⟩
  refine ⟨{x | (Quotient.mk s x).out = x}, fun x ↦ ?_⟩
  have hmk : Quotient.mk s (f x) = Quotient.mk s x := Quotient.sound (Or.inr rfl)
  have hout : r (Quotient.mk s x).out x :=
    @Quotient.exact α s (Quotient.mk s x).out x (Quotient.out_eq (Quotient.mk s x))
  simp only [Set.mem_ofPred, hmk]
  rcases hout with h1 | h2
  · exact ⟨fun hfx ↦ absurd (h1.symm.trans hfx).symm (hf_ne x), fun hx ↦ False.elim (hx h1)⟩
  · exact ⟨fun _ hx ↦ hf_ne x (h2.symm.trans hx), fun _ ↦ h2⟩

private lemma iterate_other_mate_ne {α : Type*} (m other : α → α)
    (hm_inv : Function.Involutive m) (ho_inv : Function.Involutive other)
    (hm_ne : ∀ x, m x ≠ x) (ho_ne : ∀ x, other x ≠ x) :
    ∀ (n : ℕ) (x : α), ((fun z ↦ other (m z))^[n]) x ≠ m x
  | 0, x => (hm_ne x).symm
  | 1, x => ho_ne (m x)
  | n + 2, x => by
    intro h
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply] at h
    have h1 : m (((fun z ↦ other (m z))^[n]) (other (m x))) = other (m x) := by
      have := congrArg other h; rwa [ho_inv] at this
    have h2 : ((fun z ↦ other (m z))^[n]) (other (m x)) = m (other (m x)) := by
      have := congrArg m h1; rwa [hm_inv] at this
    exact iterate_other_mate_ne m other hm_inv ho_inv hm_ne ho_ne n (other (m x)) h2

private lemma exists_simultaneous_involution_selector {α : Type*} (m other : α → α)
    (hm_inv : Function.Involutive m) (ho_inv : Function.Involutive other)
    (hm_ne : ∀ x, m x ≠ x) (ho_ne : ∀ x, other x ≠ x) :
    ∃ O : Set α, (∀ x, m x ∈ O ↔ x ∉ O) ∧ (∀ x, other x ∈ O ↔ x ∉ O) := by
  let s : α → α := fun x ↦ other (m x)
  have hs_inj : Function.Injective s := ho_inv.injective.comp hm_inv.injective
  have hs_rev : ∀ (n : ℕ) (x y : α), (s^[n]) x = y → (s^[n]) (m y) = m x := by
    intro n
    induction n with
    | zero => intro x y h; exact congrArg m h.symm
    | succ n ih =>
      intro x y h
      have h1 : s ((s^[n]) x) = y := by rwa [Function.iterate_succ_apply'] at h
      have hmy : s (m y) = m ((s^[n]) x) := by
        dsimp only [s]; rw [hm_inv, ← h1]; exact ho_inv (m ((s^[n]) x))
      rw [Function.iterate_succ_apply, hmy]
      exact ih x ((s^[n]) x) rfl
  let orb : α → α → Prop := fun x y ↦ (∃ n : ℕ, (s^[n]) x = y) ∨ (∃ n : ℕ, (s^[n]) y = x)
  have horb_eq : Equivalence orb :=
    { refl := fun _ ↦ Or.inl ⟨0, rfl⟩
      symm := Or.symm
      trans := by
        rintro x y z (⟨a, ha⟩ | ⟨a, ha⟩) (⟨b, hb⟩ | ⟨b, hb⟩)
        · exact Or.inl ⟨b + a, by rw [Function.iterate_add_apply, ha, hb]⟩
        · by_cases hle : a ≤ b
          · refine Or.inr ⟨b - a, hs_inj.iterate a ?_⟩
            rw [← Function.iterate_add_apply, Nat.add_sub_of_le hle, ha, hb]
          · refine Or.inl ⟨a - b, hs_inj.iterate b ?_⟩
            rw [← Function.iterate_add_apply,
              Nat.add_sub_of_le (Nat.le_of_lt (Nat.lt_of_not_ge hle)), hb, ha]
        · by_cases hle : a ≤ b
          · refine Or.inl ⟨b - a, ?_⟩
            rw [← ha, ← Function.iterate_add_apply, Nat.sub_add_cancel hle, hb]
          · refine Or.inr ⟨a - b, ?_⟩
            rw [← hb, ← Function.iterate_add_apply,
              Nat.sub_add_cancel (Nat.le_of_lt (Nat.lt_of_not_ge hle)), ha]
        · exact Or.inr ⟨a + b, by rw [Function.iterate_add_apply, hb, ha]⟩ }
  let so : Setoid α := ⟨orb, horb_eq⟩
  let mQ : Quotient so → Quotient so := Quotient.map m fun x y hxy ↦
    hxy.elim (fun ⟨n, hn⟩ ↦ Or.inr ⟨n, hs_rev n x y hn⟩)
      (fun ⟨n, hn⟩ ↦ Or.inl ⟨n, hs_rev n y x hn⟩)
  have hmQ_inv : Function.Involutive mQ := Quotient.ind fun x ↦ congrArg (Quotient.mk so) (hm_inv x)
  have hmQ_ne : ∀ q, mQ q ≠ q := Quotient.ind fun x hq ↦ by
    rcases Quotient.exact hq with ⟨n, hn⟩ | ⟨n, hn⟩
    · exact iterate_other_mate_ne m other hm_inv ho_inv hm_ne ho_ne n (m x) (by rwa [hm_inv])
    · exact iterate_other_mate_ne m other hm_inv ho_inv hm_ne ho_ne n x hn
  obtain ⟨PQ, hPQ⟩ := exists_involution_selector mQ hmQ_inv hmQ_ne
  let O : Set α := {x | Quotient.mk so x ∈ PQ}
  have hmO : ∀ x : α, m x ∈ O ↔ x ∉ O := fun x ↦ hPQ (Quotient.mk so x)
  have hsO : ∀ x : α, s x ∈ O ↔ x ∈ O := fun x ↦ by
    have hmk : Quotient.mk so (s x) = Quotient.mk so x := Quotient.sound (Or.inr ⟨1, rfl⟩)
    simp only [O, Set.mem_ofPred, hmk]
  refine ⟨O, hmO, fun x ↦ ?_⟩
  have hos : other x = s (m x) := by dsimp only [s]; rw [hm_inv]
  rw [hos, hsO, hmO]

/-- Every cycle $2$-factor `C` of a generalized graph `G` admits a balanced cycle orientation:
distinct outgoing and incoming darts `outDart v, inDart v ∈ C` partitioning `G.dartSet v ∩ C` at
every vertex `v`, together with a vertex permutation `perm` satisfying
`G.mate (outDart v) = inDart (perm v)`. -/
theorem IsCycleTwoFactor.exists_cycleOrientation {V : Type u} {D : Type v}
    {G : SemiEdgeGraph V D} {C : Set D} (hC : G.IsCycleTwoFactor C) :
    ∃ (outDart inDart : V → D) (perm : Equiv.Perm V),
      (∀ v, outDart v ∈ C ∧ inDart v ∈ C) ∧
      (∀ v, G.inc (outDart v) = v ∧ G.inc (inDart v) = v ∧ outDart v ≠ inDart v) ∧
      (∀ v, G.dartSet v ∩ C = {outDart v, inDart v}) ∧
      (∀ v, G.mate (outDart v) = inDart (perm v)) := by
  classical
  have hpair : ∀ v : V, ∃ a b : D, a ≠ b ∧ G.dartSet v ∩ C = {a, b} :=
    fun v ↦ Set.encard_eq_two.mp (hC.encard_dartSet_inter v)
  let fstD : V → D := fun v ↦ (hpair v).choose
  let sndD : V → D := fun v ↦ (hpair v).choose_spec.choose
  have hneD : ∀ v, fstD v ≠ sndD v := fun v ↦ (hpair v).choose_spec.choose_spec.1
  have heqD : ∀ v, G.dartSet v ∩ C = {fstD v, sndD v} :=
    fun v ↦ (hpair v).choose_spec.choose_spec.2
  have hfst_mem : ∀ v, fstD v ∈ G.dartSet v ∩ C := fun v ↦ by rw [heqD v]; exact Or.inl rfl
  have hsnd_mem : ∀ v, sndD v ∈ G.dartSet v ∩ C := fun v ↦ by rw [heqD v]; exact Or.inr rfl
  have hfst_inc : ∀ v, G.inc (fstD v) = v := fun v ↦ mem_dartSet.mp (hfst_mem v).1
  have hsnd_inc : ∀ v, G.inc (sndD v) = v := fun v ↦ mem_dartSet.mp (hsnd_mem v).1
  have hfstC : ∀ v, fstD v ∈ C := fun v ↦ (hfst_mem v).2
  have hsndC : ∀ v, sndD v ∈ C := fun v ↦ (hsnd_mem v).2
  let m : C → C := fun x ↦ ⟨G.mate x.1, hC.isMateClosed x.2⟩
  have hm_inv : Function.Involutive m := fun x ↦ Subtype.ext (G.mate_mate x.1)
  have hm_ne : ∀ x : C, m x ≠ x := fun x hx ↦
    hC.not_isSemiEdge x.2 (isSemiEdge_iff.mpr (congrArg Subtype.val hx))
  let other : C → C := fun x ↦
    if x.1 = fstD (G.inc x.1) then ⟨sndD (G.inc x.1), hsndC (G.inc x.1)⟩
    else ⟨fstD (G.inc x.1), hfstC (G.inc x.1)⟩
  have hx_or : ∀ x : C, x.1 = fstD (G.inc x.1) ∨ x.1 = sndD (G.inc x.1) := fun x ↦ by
    have hx : x.1 ∈ G.dartSet (G.inc x.1) ∩ C := ⟨G.inc_mem_dartSet x.1, x.2⟩
    rwa [heqD (G.inc x.1), Set.mem_insert_iff, Set.mem_singleton_iff] at hx
  have ho_inc : ∀ x : C, G.inc (other x).1 = G.inc x.1 := fun x ↦ by
    dsimp only [other]; split_ifs <;> [exact hsnd_inc _; exact hfst_inc _]
  have ho_ne : ∀ x : C, other x ≠ x := fun x h ↦ by
    have hval := congrArg Subtype.val h
    dsimp only [other] at hval
    split_ifs at hval with h1 <;> [exact hneD _ (h1.symm.trans hval.symm); exact h1 hval.symm]
  have ho_inv : Function.Involutive other := fun x ↦ Subtype.ext <| by
    dsimp only [other]
    split_ifs with h1 h2 h3 <;> dsimp only at *
    · rw [hsnd_inc] at h2; exact absurd h2.symm (hneD _)
    · rw [hsnd_inc, ← h1]
    · rw [hfst_inc]; exact ((hx_or x).resolve_left h1).symm
    · rw [hfst_inc] at h3; exact absurd rfl h3
  obtain ⟨O, hmO, hoO⟩ := exists_simultaneous_involution_selector m other hm_inv ho_inv hm_ne ho_ne
  let baseC : V → C := fun v ↦ ⟨fstD v, hfstC v⟩
  let outC : V → C := fun v ↦ if baseC v ∈ O then baseC v else other (baseC v)
  let inC : V → C := fun v ↦ if baseC v ∈ O then other (baseC v) else baseC v
  have houtO : ∀ v, outC v ∈ O := fun v ↦ by
    dsimp only [outC]; split_ifs with h <;> [exact h; exact (hoO _).mpr h]
  have hinO : ∀ v, inC v ∉ O := fun v ↦ by
    dsimp only [inC]; split_ifs with h <;> [exact fun ho ↦ ((hoO _).mp ho) h; exact h]
  have hout_inc : ∀ v, G.inc (outC v).1 = v := fun v ↦ by
    dsimp only [outC]; split_ifs <;> [exact hfst_inc v; exact (ho_inc (baseC v)).trans (hfst_inc v)]
  have hin_inc : ∀ v, G.inc (inC v).1 = v := fun v ↦ by
    dsimp only [inC]; split_ifs <;> [exact (ho_inc (baseC v)).trans (hfst_inc v); exact hfst_inc v]
  have hset_v : ∀ v, G.dartSet v ∩ C = {(outC v).1, (inC v).1} := fun v ↦ by
    have hob : (other (baseC v)).1 = sndD v := by
      dsimp only [other, baseC]; rw [hfst_inc v]
      split_ifs with h <;> [rfl; exact absurd rfl h]
    rw [heqD v]; dsimp only [outC, inC]
    split_ifs <;> [rw [hob]; rw [hob, Set.pair_comm]]
  have huniq : ∀ (z : C) (v : V), G.inc z.1 = v →
      (z ∈ O → z = outC v) ∧ (z ∉ O → z = inC v) := fun z v hzv ↦ by
    have hzmem : z.1 ∈ G.dartSet v ∩ C := ⟨mem_dartSet.mpr hzv, z.2⟩
    rw [hset_v v, Set.mem_insert_iff, Set.mem_singleton_iff] at hzmem
    refine ⟨fun hzO ↦ ?_, fun hzO ↦ ?_⟩
    · rcases hzmem with h1 | h2
      · exact Subtype.ext h1
      · exact False.elim (hinO v ((Subtype.ext h2 : z = inC v) ▸ hzO))
    · rcases hzmem with h1 | h2
      · exact False.elim (hzO ((Subtype.ext h1 : z = outC v) ▸ houtO v))
      · exact Subtype.ext h2
  have hm_out : ∀ v, m (outC v) = inC (G.inc (G.mate (outC v).1)) := fun v ↦
    (huniq (m (outC v)) _ rfl).2 fun hm ↦ (hmO (outC v)).mp hm (houtO v)
  have hm_in : ∀ w, m (inC w) = outC (G.inc (G.mate (inC w).1)) := fun w ↦
    (huniq (m (inC w)) _ rfl).1 ((hmO (inC w)).mpr (hinO w))
  let perm : Equiv.Perm V :=
    { toFun := fun v ↦ G.inc (G.mate (outC v).1)
      invFun := fun w ↦ G.inc (G.mate (inC w).1)
      left_inv := fun v ↦ by
        dsimp only
        have h := congrArg (fun z : C ↦ G.inc (G.mate z.1)) (hm_out v)
        simpa only [m, G.mate_mate, hout_inc v] using h.symm
      right_inv := fun w ↦ by
        dsimp only
        have h := congrArg (fun z : C ↦ G.inc (G.mate z.1)) (hm_in w)
        simpa only [m, G.mate_mate, hin_inc w] using h.symm }
  exact ⟨fun v ↦ (outC v).1, fun v ↦ (inC v).1, perm,
    fun v ↦ ⟨(outC v).2, (inC v).2⟩,
    fun v ↦ ⟨hout_inc v, hin_inc v, fun h ↦ hinO v ((Subtype.ext h : outC v = inC v) ▸ houtO v)⟩,
    hset_v, fun v ↦ congrArg Subtype.val (hm_out v)⟩

/-- Model generalized graph on vertex type `W` and dart type `W × (Fin a ⊕ (Fin b × Bool))` built
from `a` vertex involutions `f` and `b` vertex permutations `g`. -/
def abModelGraph {W : Type*} {a b : ℕ} (f : Fin a → Equiv.Perm W)
    (hf : ∀ i, Function.Involutive (f i)) (g : Fin b → Equiv.Perm W) :
    SemiEdgeGraph W (W × (Fin a ⊕ (Fin b × Bool))) where
  inc p := p.1
  mate :=
    { toFun := fun ⟨w, c⟩ ↦ match c with
        | .inl i => (f i w, .inl i)
        | .inr (j, false) => (g j w, .inr (j, true))
        | .inr (j, true) => ((g j).symm w, .inr (j, false))
      invFun := fun ⟨w, c⟩ ↦ match c with
        | .inl i => (f i w, .inl i)
        | .inr (j, false) => (g j w, .inr (j, true))
        | .inr (j, true) => ((g j).symm w, .inr (j, false))
      left_inv := by rintro ⟨w, i | ⟨j, _ | _⟩⟩ <;> [exact Prod.ext (hf i w) rfl; simp; simp]
      right_inv := by rintro ⟨w, i | ⟨j, _ | _⟩⟩ <;> [exact Prod.ext (hf i w) rfl; simp; simp] }
  mate_involutive := by rintro ⟨w, i | ⟨j, _ | _⟩⟩ <;> [exact Prod.ext (hf i w) rfl; simp; simp]

@[simp] theorem abModelGraph_inc {W : Type*} {a b : ℕ} (f : Fin a → Equiv.Perm W)
    (hf : ∀ i, Function.Involutive (f i)) (g : Fin b → Equiv.Perm W)
    (p : W × (Fin a ⊕ (Fin b × Bool))) : (abModelGraph f hf g).inc p = p.1 := by
  rw [abModelGraph]

@[simp] theorem abModelGraph_mate_inl {W : Type*} {a b : ℕ} (f : Fin a → Equiv.Perm W)
    (hf : ∀ i, Function.Involutive (f i)) (g : Fin b → Equiv.Perm W) (w : W) (i : Fin a) :
    (abModelGraph f hf g).mate (w, .inl i) = (f i w, .inl i) := by
  rw [abModelGraph]; rfl

@[simp] theorem abModelGraph_mate_inr_false {W : Type*} {a b : ℕ} (f : Fin a → Equiv.Perm W)
    (hf : ∀ i, Function.Involutive (f i)) (g : Fin b → Equiv.Perm W) (w : W) (j : Fin b) :
    (abModelGraph f hf g).mate (w, .inr (j, false)) = (g j w, .inr (j, true)) := by
  rw [abModelGraph]; rfl

@[simp] theorem abModelGraph_mate_inr_true {W : Type*} {a b : ℕ} (f : Fin a → Equiv.Perm W)
    (hf : ∀ i, Function.Involutive (f i)) (g : Fin b → Equiv.Perm W) (w : W) (j : Fin b) :
    (abModelGraph f hf g).mate (w, .inr (j, true)) = ((g j).symm w, .inr (j, false)) := by
  rw [abModelGraph]; rfl

private lemma isOneFactor_abModelGraph_inl {W : Type*} {a b : ℕ}
    (f : Fin a → Equiv.Perm W) (hf : ∀ i, Function.Involutive (f i))
    (g : Fin b → Equiv.Perm W) (i : Fin a) :
    (abModelGraph f hf g).IsOneFactor {p | p.2 = Sum.inl i} := by
  rw [isOneFactor_iff]
  refine ⟨?_, fun w ↦ ⟨(w, .inl i), ⟨rfl, rfl⟩, fun ⟨w', c⟩ ⟨hc, hw⟩ ↦ Prod.ext hw hc⟩⟩
  rintro ⟨w, _⟩ rfl; rfl

private lemma hasABFactorization_abModelGraph {W : Type*} {a b : ℕ}
    (f : Fin a → Equiv.Perm W) (hf : ∀ i, Function.Involutive (f i))
    (g : Fin b → Equiv.Perm W) : (abModelGraph f hf g).HasABFactorization a b := by
  rw [hasABFactorization_iff]
  let F : Fin a → Set (W × (Fin a ⊕ (Fin b × Bool))) := fun i ↦ {p | p.2 = .inl i}
  let C : Fin b → Set (W × (Fin a ⊕ (Fin b × Bool))) :=
    fun j ↦ {p | ∃ β : Bool, p.2 = .inr (j, β)}
  refine ⟨F, C, isOneFactor_abModelGraph_inl f hf g, fun j ↦ ?_, ?_, ?_, ?_, ?_⟩
  · rw [isCycleTwoFactor_iff]
    refine ⟨?_, ?_, fun w ↦ ?_⟩
    · rintro ⟨w, _⟩ ⟨_ | _, rfl⟩ <;> [exact ⟨true, rfl⟩; exact ⟨false, rfl⟩]
    · rintro ⟨w, _⟩ ⟨_ | _, rfl⟩ hs <;> simp at hs
    · have hset : (abModelGraph f hf g).dartSet w ∩ C j =
          {(w, .inr (j, false)), (w, .inr (j, true))} := by
        ext ⟨w', c⟩
        simp only [Set.mem_inter_iff, mem_dartSet, abModelGraph_inc, C, Set.mem_ofPred,
          Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq]
        exact ⟨by rintro ⟨rfl, _ | _, rfl⟩ <;> [exact Or.inl ⟨rfl, rfl⟩; exact Or.inr ⟨rfl, rfl⟩],
          by rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> [exact ⟨rfl, false, rfl⟩; exact ⟨rfl, true, rfl⟩]⟩
      rw [hset]; exact Set.encard_pair (by simp)
  · intro i₁ i₂ hne; rw [Function.onFun_apply, Set.disjoint_left]
    exact fun _ h₁ h₂ ↦ hne (Sum.inl.inj (h₁.symm.trans h₂))
  · intro j₁ j₂ hne; rw [Function.onFun_apply, Set.disjoint_left]
    rintro _ ⟨_, h₁⟩ ⟨_, h₂⟩; exact hne (congrArg Prod.fst (Sum.inr.inj (h₁.symm.trans h₂)))
  · intro i j; rw [Set.disjoint_left]; rintro _ h₁ ⟨_, h₂⟩; cases h₁.symm.trans h₂
  · ext ⟨w, i | ⟨j, β⟩⟩
    · exact ⟨fun _ ↦ trivial, fun _ ↦ Or.inl (Set.mem_iUnion.mpr ⟨i, rfl⟩)⟩
    · exact ⟨fun _ ↦ trivial, fun _ ↦ Or.inr (Set.mem_iUnion.mpr ⟨j, β, rfl⟩)⟩

private lemma noSemiEdges_abModelGraph_zero {W : Type*} {b : ℕ}
    (f : Fin 0 → Equiv.Perm W) (hf : ∀ i, Function.Involutive (f i))
    (g : Fin b → Equiv.Perm W) : (abModelGraph f hf g).NoSemiEdges := by
  rw [noSemiEdges_iff]
  rintro ⟨w, i | ⟨j, _ | _⟩⟩ hs <;> [exact i.elim0; simp at hs; simp at hs]

private lemma semiEdges_mem_abModelGraph_one {W : Type*} {b : ℕ}
    (f : Fin 1 → Equiv.Perm W) (hf : ∀ i, Function.Involutive (f i))
    (g : Fin b → Equiv.Perm W) :
    ∀ d, (abModelGraph f hf g).IsSemiEdge d →
      d ∈ {p : W × (Fin 1 ⊕ (Fin b × Bool)) | p.2 = .inl 0} := by
  rintro ⟨w, i | ⟨j, _ | _⟩⟩ hs <;>
    [exact congrArg Sum.inl (Subsingleton.elim i 0); simp at hs; simp at hs]

private structure FactorChoice {V : Type u} {D : Type v} (H : SemiEdgeGraph V D) (a b : ℕ) where
  F : Fin a → Set D
  C : Fin b → Set D
  hF : ∀ i, H.IsOneFactor (F i)
  outD : Fin b → V → D
  inD : Fin b → V → D
  g : Fin b → Equiv.Perm V
  out_in_mem : ∀ j v, outD j v ∈ C j ∧ inD j v ∈ C j
  out_in_inc : ∀ j v, H.inc (outD j v) = v ∧ H.inc (inD j v) = v ∧ outD j v ≠ inD j v
  inter_eq : ∀ j v, H.dartSet v ∩ C j = {outD j v, inD j v}
  mate_out : ∀ j v, H.mate (outD j v) = inD j (g j v)
  disjF : Pairwise (Disjoint on F)
  disjC : Pairwise (Disjoint on C)
  disjFC : ∀ i j, Disjoint (F i) (C j)
  union_univ : (⋃ i, F i) ∪ (⋃ j, C j) = Set.univ

private noncomputable def extractFactorChoice {V : Type u} {D : Type v} {H : SemiEdgeGraph V D}
    {a b : ℕ} (hH : H.HasABFactorization a b) : FactorChoice H a b :=
  let h := hasABFactorization_iff.mp hH
  let hspec := h.choose_spec.choose_spec
  let hcyc := fun j ↦ (hspec.2.1 j).exists_cycleOrientation
  { F := h.choose
    C := h.choose_spec.choose
    hF := hspec.1
    outD := fun j ↦ (hcyc j).choose
    inD := fun j ↦ (hcyc j).choose_spec.choose
    g := fun j ↦ (hcyc j).choose_spec.choose_spec.choose
    out_in_mem := fun j ↦ (hcyc j).choose_spec.choose_spec.choose_spec.1
    out_in_inc := fun j ↦ (hcyc j).choose_spec.choose_spec.choose_spec.2.1
    inter_eq := fun j ↦ (hcyc j).choose_spec.choose_spec.choose_spec.2.2.1
    mate_out := fun j ↦ (hcyc j).choose_spec.choose_spec.choose_spec.2.2.2
    disjF := hspec.2.2.1
    disjC := hspec.2.2.2.1
    disjFC := hspec.2.2.2.2.1
    union_univ := hspec.2.2.2.2.2 }

private noncomputable def coveringFromAbModel {W : Type*} {V : Type u} {D : Type v}
    {H : SemiEdgeGraph V D} {a b : ℕ}
    (fW : Fin a → Equiv.Perm W) (hfW : ∀ i, Function.Involutive (fW i))
    (gW : Fin b → Equiv.Perm W) (fc : FactorChoice H a b)
    (p : W → V) (hp : Function.Surjective p)
    (hpf : ∀ i w, p (fW i w) = (fc.hF i).vertPerm (p w))
    (hpg : ∀ j w, p (gW j w) = fc.g j (p w)) :
    CoveringMap (abModelGraph fW hfW gW) H where
  vertMap := p
  dartMap := fun ⟨w, c⟩ ↦ match c with
    | .inl i => (fc.hF i).dartAt (p w)
    | .inr (j, false) => fc.outD j (p w)
    | .inr (j, true) => fc.inD j (p w)
  vertMap_surjective := hp
  inc_dartMap := by
    rintro ⟨w, i | ⟨j, _ | _⟩⟩ <;>
      [exact (fc.hF i).dartAt_inc _; exact (fc.out_in_inc j _).1; exact (fc.out_in_inc j _).2.1]
  mate_dartMap := by
    rintro ⟨w, i | ⟨j, _ | _⟩⟩
    · rw [abModelGraph_mate_inl]; dsimp only; rw [hpf i w, (fc.hF i).dartAt_vertPerm]
    · rw [abModelGraph_mate_inr_false]; dsimp only; rw [hpg j w, fc.mate_out j (p w)]
    · rw [abModelGraph_mate_inr_true]; dsimp only
      have hsymm : p ((gW j).symm w) = (fc.g j).symm (p w) :=
        (fc.g j).injective (by rw [Equiv.apply_symm_apply, ← hpg j _, Equiv.apply_symm_apply])
      rw [hsymm]
      simpa only [H.mate_mate, Equiv.apply_symm_apply] using
        (congrArg H.mate (fc.mate_out j ((fc.g j).symm (p w)))).symm
  bijOn_dartSet w := by
    refine ⟨?_, ?_, ?_⟩
    · rintro ⟨w', i | ⟨j, _ | _⟩⟩ hw
      · exact mem_dartSet.mpr ((mem_dartSet.mp hw) ▸ (fc.hF i).dartAt_inc (p w))
      · exact mem_dartSet.mpr ((mem_dartSet.mp hw) ▸ (fc.out_in_inc j (p w)).1)
      · exact mem_dartSet.mpr ((mem_dartSet.mp hw) ▸ (fc.out_in_inc j (p w)).2.1)
    · rintro ⟨w₁, c₁⟩ hw₁ ⟨w₂, c₂⟩ hw₂ heq
      rw [show w₁ = w from mem_dartSet.mp hw₁, show w₂ = w from mem_dartSet.mp hw₂] at heq ⊢
      refine Prod.ext rfl ?_
      rcases c₁ with i₁ | ⟨j₁, _ | _⟩ <;> rcases c₂ with i₂ | ⟨j₂, _ | _⟩ <;> dsimp only at heq
      · by_contra hne
        exact Set.disjoint_left.mp (fc.disjF (Sum.inl.inj_iff.not.mp hne))
          ((fc.hF i₁).dartAt_mem (p w)) (heq ▸ (fc.hF i₂).dartAt_mem (p w))
      · exact False.elim (Set.disjoint_left.mp (fc.disjFC i₁ j₂)
          ((fc.hF i₁).dartAt_mem (p w)) (heq ▸ (fc.out_in_mem j₂ (p w)).1))
      · exact False.elim (Set.disjoint_left.mp (fc.disjFC i₁ j₂)
          ((fc.hF i₁).dartAt_mem (p w)) (heq ▸ (fc.out_in_mem j₂ (p w)).2))
      · exact False.elim (Set.disjoint_left.mp (fc.disjFC i₂ j₁)
          (heq.symm ▸ (fc.hF i₂).dartAt_mem (p w)) (fc.out_in_mem j₁ (p w)).1)
      · have hj : j₁ = j₂ := by_contra fun hne ↦ Set.disjoint_left.mp (fc.disjC hne)
          (fc.out_in_mem j₁ (p w)).1 (heq ▸ (fc.out_in_mem j₂ (p w)).1)
        exact congrArg (fun j ↦ Sum.inr (j, false)) hj
      · have hj : j₁ = j₂ := by_contra fun hne ↦ Set.disjoint_left.mp (fc.disjC hne)
          (fc.out_in_mem j₁ (p w)).1 (heq ▸ (fc.out_in_mem j₂ (p w)).2)
        subst hj; exact absurd heq (fc.out_in_inc j₁ (p w)).2.2
      · exact False.elim (Set.disjoint_left.mp (fc.disjFC i₂ j₁)
          (heq.symm ▸ (fc.hF i₂).dartAt_mem (p w)) (fc.out_in_mem j₁ (p w)).2)
      · have hj : j₁ = j₂ := by_contra fun hne ↦ Set.disjoint_left.mp (fc.disjC hne)
          (fc.out_in_mem j₁ (p w)).2 (heq ▸ (fc.out_in_mem j₂ (p w)).1)
        subst hj; exact absurd heq.symm (fc.out_in_inc j₁ (p w)).2.2
      · have hj : j₁ = j₂ := by_contra fun hne ↦ Set.disjoint_left.mp (fc.disjC hne)
          (fc.out_in_mem j₁ (p w)).2 (heq ▸ (fc.out_in_mem j₂ (p w)).2)
        exact congrArg (fun j ↦ Sum.inr (j, true)) hj
    · intro d hd
      rcases (fc.union_univ ▸ Set.mem_univ d : d ∈ (⋃ i, fc.F i) ∪ (⋃ j, fc.C j)) with hF | hC
      · obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hF
        exact ⟨(w, .inl i), mem_dartSet.mpr rfl,
          ((fc.hF i).dartAt_unique hi (mem_dartSet.mp hd)).symm⟩
      · obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hC
        have hdj : d ∈ H.dartSet (p w) ∩ fc.C j := ⟨hd, hj⟩
        rw [fc.inter_eq j (p w), Set.mem_insert_iff, Set.mem_singleton_iff] at hdj
        rcases hdj with rfl | rfl <;>
          [exact ⟨(w, .inr (j, false)), mem_dartSet.mpr rfl, rfl⟩;
            exact ⟨(w, .inr (j, true)), mem_dartSet.mpr rfl, rfl⟩]

/-- Explicit diagonal `(a, b)`-common covering graph on `V₁ × V₂` for two `(a, b)`-factorizable
generalized graphs `G₁` and `G₂`. -/
noncomputable def commonCoveringAB {V₁ : Type u₁} {D₁ : Type v₁} {V₂ : Type u₂} {D₂ : Type v₂}
    {G₁ : SemiEdgeGraph V₁ D₁} {G₂ : SemiEdgeGraph V₂ D₂} {a b : ℕ}
    (h₁ : G₁.HasABFactorization a b) (h₂ : G₂.HasABFactorization a b) :
    SemiEdgeGraph (V₁ × V₂) ((V₁ × V₂) × (Fin a ⊕ (Fin b × Bool))) :=
  let s₁ := (hasABFactorization_iff.mp h₁).choose_spec.choose_spec
  let s₂ := (hasABFactorization_iff.mp h₂).choose_spec.choose_spec
  let g₁ := fun j ↦ ((s₁.2.1 j).exists_cycleOrientation).choose_spec.choose_spec.choose
  let g₂ := fun j ↦ ((s₂.2.1 j).exists_cycleOrientation).choose_spec.choose_spec.choose
  abModelGraph
    (fun i ↦ ((s₁.1 i).vertPerm).prodCongr ((s₂.1 i).vertPerm))
    (fun i ⟨u, v⟩ ↦ Prod.ext ((s₁.1 i).vertPerm_involutive u) ((s₂.1 i).vertPerm_involutive v))
    (fun j ↦ (g₁ j).prodCongr (g₂ j))

/-- Diagonal common covering for two nonempty finite `(a, b)`-factorizable generalized graphs,
inheriting an `(a, b)`-factorization, `(a + 2 * b)`-regularity, simplicity if either factor is
simple, absence of semi-edges when `a = 0`, and a semi-edge-absorbing `1`-factor when `a = 1`. -/
theorem exists_commonCovering_of_hasABFactorization
    {V₁ : Type u₁} {D₁ : Type v₁} {V₂ : Type u₂} {D₂ : Type v₂}
    [Finite V₁] [Nonempty V₁] [Finite V₂] [Nonempty V₂]
    {G₁ : SemiEdgeGraph V₁ D₁} {G₂ : SemiEdgeGraph V₂ D₂} {a b : ℕ}
    (h₁ : G₁.HasABFactorization a b) (h₂ : G₂.HasABFactorization a b) :
    ∃ (D : Type (max u₁ u₂)) (_ : Fintype D) (G : SemiEdgeGraph (V₁ × V₂) D)
      (π₁ : CoveringMap G G₁) (π₂ : CoveringMap G G₂),
      π₁.vertMap = Prod.fst ∧ π₂.vertMap = Prod.snd ∧
      G.HasABFactorization a b ∧ G.IsRegularOfDegree (a + 2 * b) ∧
      (a = 0 → G.NoSemiEdges) ∧
      (a = 1 → ∃ M : Set D, G.IsOneFactor M ∧ ∀ d : D, G.IsSemiEdge d → d ∈ M) ∧
      (G₁.IsSimple ∨ G₂.IsSimple → G.IsSimple) := by
  have := Fintype.ofFinite V₁
  have := Fintype.ofFinite V₂
  let fc₁ := extractFactorChoice h₁
  let fc₂ := extractFactorChoice h₂
  let fW : Fin a → Equiv.Perm (V₁ × V₂) :=
    fun i ↦ ((fc₁.hF i).vertPerm).prodCongr ((fc₂.hF i).vertPerm)
  have hfW : ∀ i, Function.Involutive (fW i) :=
    fun i ⟨u, v⟩ ↦ Prod.ext ((fc₁.hF i).vertPerm_involutive u) ((fc₂.hF i).vertPerm_involutive v)
  let gW : Fin b → Equiv.Perm (V₁ × V₂) := fun j ↦ (fc₁.g j).prodCongr (fc₂.g j)
  let G := abModelGraph fW hfW gW
  let π₁ : CoveringMap G G₁ := coveringFromAbModel fW hfW gW fc₁ Prod.fst Prod.fst_surjective
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
  let π₂ : CoveringMap G G₂ := coveringFromAbModel fW hfW gW fc₂ Prod.snd Prod.snd_surjective
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
  have hAB : G.HasABFactorization a b := hasABFactorization_abModelGraph fW hfW gW
  refine ⟨(V₁ × V₂) × (Fin a ⊕ (Fin b × Bool)), inferInstance, G, π₁, π₂, rfl, rfl,
    hAB, hAB.isRegularOfDegree, ?_, ?_, ?_⟩
  · rintro rfl; exact noSemiEdges_abModelGraph_zero fW hfW gW
  · rintro rfl
    exact ⟨{p | p.2 = .inl 0}, isOneFactor_abModelGraph_inl fW hfW gW 0,
      semiEdges_mem_abModelGraph_one fW hfW gW⟩
  · rintro (hS₁ | hS₂) <;>
      [exact π₁.isSimple_of_coveringMap hS₁; exact π₂.isSimple_of_coveringMap hS₂]

/-- Iterated diagonal common covering on `∀ i : Fin n, V i` for any finite family of nonempty
finite `(a, b)`-factorizable generalized graphs. -/
theorem exists_commonCovering_family_of_hasABFactorization
    {n : ℕ} {V : Fin n → Type u} {D : Fin n → Type v}
    [∀ i, Finite (V i)] [∀ i, Nonempty (V i)]
    {G : ∀ i : Fin n, SemiEdgeGraph (V i) (D i)} {a b : ℕ}
    (hG : ∀ i : Fin n, (G i).HasABFactorization a b) :
    ∃ (D_tot : Type u) (_ : Fintype D_tot) (G_tot : SemiEdgeGraph (∀ i : Fin n, V i) D_tot),
      G_tot.HasABFactorization a b ∧
      G_tot.IsRegularOfDegree (a + 2 * b) ∧
      (∀ i : Fin n, ∃ π : CoveringMap G_tot (G i), π.vertMap = fun x ↦ x i) ∧
      (a = 0 → G_tot.NoSemiEdges) ∧
      (a = 1 → ∃ M : Set D_tot, G_tot.IsOneFactor M ∧ ∀ d : D_tot, G_tot.IsSemiEdge d → d ∈ M) ∧
      (∀ i₀ : Fin n, (G i₀).IsSimple → G_tot.IsSimple) := by
  classical
  have : ∀ i, Fintype (V i) := fun i ↦ Fintype.ofFinite (V i)
  let fc : ∀ k : Fin n, FactorChoice (G k) a b := fun k ↦ extractFactorChoice (hG k)
  let fW : Fin a → Equiv.Perm (∀ k : Fin n, V k) :=
    fun i ↦ Equiv.piCongrRight fun k ↦ ((fc k).hF i).vertPerm
  have hfW : ∀ i, Function.Involutive (fW i) :=
    fun i x ↦ funext fun k ↦ ((fc k).hF i).vertPerm_involutive (x k)
  let gW : Fin b → Equiv.Perm (∀ k : Fin n, V k) :=
    fun j ↦ Equiv.piCongrRight fun k ↦ (fc k).g j
  let G_tot := abModelGraph fW hfW gW
  have heval_surj : ∀ k₀ : Fin n, Function.Surjective (fun x : (∀ k, V k) ↦ x k₀) := fun k₀ v₀ ↦
    ⟨Function.update (fun k ↦ Classical.arbitrary (V k)) k₀ v₀, Function.update_self k₀ v₀ _⟩
  let π : ∀ k₀ : Fin n, CoveringMap G_tot (G k₀) := fun k₀ ↦
    coveringFromAbModel fW hfW gW (fc k₀) (fun x ↦ x k₀) (heval_surj k₀)
      (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
  have hAB : G_tot.HasABFactorization a b := hasABFactorization_abModelGraph fW hfW gW
  refine ⟨(∀ k : Fin n, V k) × (Fin a ⊕ (Fin b × Bool)), inferInstance, G_tot,
    hAB, hAB.isRegularOfDegree, fun k₀ ↦ ⟨π k₀, rfl⟩, ?_, ?_,
    fun i₀ hS ↦ (π i₀).isSimple_of_coveringMap hS⟩
  · rintro rfl; exact noSemiEdges_abModelGraph_zero fW hfW gW
  · rintro rfl
    exact ⟨{p | p.2 = .inl 0}, isOneFactor_abModelGraph_inl fW hfW gW 0,
      semiEdges_mem_abModelGraph_one fW hfW gW⟩

end CommonCoveringAB

/-! ### 5. Bipartite double covers and the Angluin--Gardiner theorem -/

section AngluinGardiner

/-- Canonical first-coordinate covering projection `G.tensorProd H → G` whenever `H` is nonempty and
`1`-regular (specializing to the bipartite double cover `G.tensorProd K₂ → G`). -/
@[expose] def fstCoveringMapTensorProd {V₁ : Type u₁} {D₁ : Type v₁} {V₂ : Type u₂} {D₂ : Type v₂}
    [Nonempty V₂] (G : SemiEdgeGraph V₁ D₁) {H : SemiEdgeGraph V₂ D₂}
    (hH : H.IsRegularOfDegree 1) : CoveringMap (G.tensorProd H) G where
  vertMap := Prod.fst
  dartMap := Prod.fst
  vertMap_surjective := Prod.fst_surjective
  inc_dartMap _ := rfl
  mate_dartMap _ := rfl
  bijOn_dartSet := fun ⟨u, v⟩ ↦ by
    have hv1 : (H.dartSet v).encard = 1 := by simpa using isRegularOfDegree_iff.mp hH v
    obtain ⟨e₂, he₂⟩ := Set.encard_eq_one.mp hv1
    rw [dartSet_tensorProd, he₂]
    refine ⟨fun p hp ↦ hp.1, ?_, fun d₁ hd₁ ↦ ⟨(d₁, e₂), ⟨hd₁, rfl⟩, rfl⟩⟩
    rintro ⟨a₁, b₁⟩ h₁ ⟨a₂, b₂⟩ h₂ ha
    exact Prod.ext ha (h₁.2.trans h₂.2.symm)

@[simp] theorem fstCoveringMapTensorProd_vertMap
    {V₁ : Type u₁} {D₁ : Type v₁} {V₂ : Type u₂} {D₂ : Type v₂}
    [Nonempty V₂] (G : SemiEdgeGraph V₁ D₁) {H : SemiEdgeGraph V₂ D₂}
    (hH : H.IsRegularOfDegree 1) : (fstCoveringMapTensorProd G hH).vertMap = Prod.fst := rfl

@[simp] theorem fstCoveringMapTensorProd_dartMap
    {V₁ : Type u₁} {D₁ : Type v₁} {V₂ : Type u₂} {D₂ : Type v₂}
    [Nonempty V₂] (G : SemiEdgeGraph V₁ D₁) {H : SemiEdgeGraph V₂ D₂}
    (hH : H.IsRegularOfDegree 1) : (fstCoveringMapTensorProd G hH).dartMap = Prod.fst := rfl

private lemma exists_isOneFactor_of_bool_bipartite {V : Type u} {D : Type v}
    [Finite V] [Finite D] {G : SemiEdgeGraph V D} {d : ℕ}
    (hreg : G.IsRegularOfDegree (d + 1)) (part : V → Bool)
    (hpart : ∀ e : D, part (G.inc (G.mate e)) = !part (G.inc e)) :
    ∃ F₀ : Set D, G.IsOneFactor F₀ := by
  classical
  have := Fintype.ofFinite V
  have := Fintype.ofFinite D
  let dartsAt : ∀ (c : Bool), Finset {v : V // part v = c} → Finset D :=
    fun _ U ↦ U.biUnion fun u ↦ Finset.univ.filter fun e : D ↦ G.inc e = u.1
  have hcard_dartsAt : ∀ (c : Bool) (U : Finset {v : V // part v = c}),
      (dartsAt c U).card = U.card * (d + 1) := fun c U ↦ by
    rw [Finset.card_biUnion]
    · have hfib : ∀ u : {v : V // part v = c},
          (Finset.univ.filter fun e : D ↦ G.inc e = u.1).card = d + 1 := fun u ↦ by
        rw [← hreg.degree_eq u.1, degree_def, Set.ncard_eq_toFinset_card']
        congr 1; ext e; simp
      simp [hfib]
    · intro u₁ _ u₂ _ hne
      rw [Function.onFun_apply, Finset.disjoint_left]
      exact fun e he₁ he₂ ↦ hne (Subtype.ext
        ((Finset.mem_filter.mp he₁).2.symm.trans (Finset.mem_filter.mp he₂).2))
  let nbhd : ∀ (b : Bool), {v : V // part v = b} → Finset {w : V // part w = !b} :=
    fun b u ↦ Finset.univ.filter fun w ↦ ∃ e : D, G.inc e = u.1 ∧ G.inc (G.mate e) = w.1
  have hhall : ∀ (b : Bool) (s : Finset {v : V // part v = b}),
      s.card ≤ (s.biUnion (nbhd b)).card := fun b s ↦ by
    have hsub : Finset.image G.mate (dartsAt b s) ⊆ dartsAt (!b) (s.biUnion (nbhd b)) := by
      intro e' he'
      obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp he'
      obtain ⟨u, hus, heu⟩ := Finset.mem_biUnion.mp he
      have heu' : G.inc e = u.1 := (Finset.mem_filter.mp heu).2
      have hwpart : part (G.inc (G.mate e)) = !b := by rw [hpart e, heu', u.2]
      let w : {w : V // part w = !b} := ⟨G.inc (G.mate e), hwpart⟩
      exact Finset.mem_biUnion.mpr ⟨w, Finset.mem_biUnion.mpr
        ⟨u, hus, Finset.mem_filter.mpr ⟨Finset.mem_univ w, e, heu', rfl⟩⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
    have hle := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ G.mate_injective, hcard_dartsAt, hcard_dartsAt] at hle
    exact Nat.le_of_mul_le_mul_right hle (Nat.succ_pos d)
  let L := {v : V // part v = false}
  let R := {w : V // part w = true}
  have hcardLR : Fintype.card L = Fintype.card R := le_antisymm
    (calc Fintype.card L = (Finset.univ : Finset L).card := Finset.card_univ.symm
      _ ≤ ((Finset.univ : Finset L).biUnion (nbhd false)).card := hhall false Finset.univ
      _ ≤ (Finset.univ : Finset R).card := Finset.card_le_univ _
      _ = Fintype.card R := Finset.card_univ)
    (calc Fintype.card R = (Finset.univ : Finset R).card := Finset.card_univ.symm
      _ ≤ ((Finset.univ : Finset R).biUnion (nbhd true)).card := hhall true Finset.univ
      _ ≤ (Finset.univ : Finset L).card := Finset.card_le_univ _
      _ = Fintype.card L := Finset.card_univ)
  obtain ⟨φ, hφ_inj, hφ_mem⟩ :=
    (Finset.all_card_le_biUnion_card_iff_existsInjective' (nbhd false)).mp (hhall false)
  have hφ_bij : Function.Bijective φ :=
    (Fintype.bijective_iff_injective_and_card φ).mpr ⟨hφ_inj, hcardLR⟩
  have hsel : ∀ u : L, ∃ e : D, G.inc e = u.1 ∧ G.inc (G.mate e) = (φ u).1 :=
    fun u ↦ (Finset.mem_filter.mp (hφ_mem u)).2
  let sel : L → D := fun u ↦ (hsel u).choose
  have hsel_u : ∀ u : L, G.inc (sel u) = u.1 := fun u ↦ (hsel u).choose_spec.1
  have hsel_φ : ∀ u : L, G.inc (G.mate (sel u)) = (φ u).1 := fun u ↦ (hsel u).choose_spec.2
  let F₀ : Set D := Set.range sel ∪ Set.range (fun u ↦ G.mate (sel u))
  refine ⟨F₀, isOneFactor_iff.mpr ⟨?_, fun v ↦ ?_⟩⟩
  · rintro _ (⟨u, rfl⟩ | ⟨u, rfl⟩) <;>
      [exact Or.inr ⟨u, rfl⟩; exact Or.inl ⟨u, (G.mate_mate (sel u)).symm⟩]
  · cases hv : part v
    · let u₀ : L := ⟨v, hv⟩
      refine ⟨sel u₀, ⟨Or.inl ⟨u₀, rfl⟩, hsel_u u₀⟩, ?_⟩
      rintro d ⟨⟨u, rfl⟩ | ⟨u, rfl⟩, hdv⟩
      · exact congrArg sel (Subtype.ext ((hsel_u u).symm.trans hdv))
      · have htrue : part v = true := by rw [← hdv, hsel_φ u]; exact (φ u).2
        exact absurd (hv.symm.trans htrue) Bool.false_ne_true
    · obtain ⟨u₀, hu₀⟩ := hφ_bij.surjective ⟨v, hv⟩
      have hu₀_val : (φ u₀).1 = v := congrArg Subtype.val hu₀
      refine ⟨G.mate (sel u₀), ⟨Or.inr ⟨u₀, rfl⟩, (hsel_φ u₀).trans hu₀_val⟩, ?_⟩
      rintro d ⟨⟨u, rfl⟩ | ⟨u, rfl⟩, hdv⟩
      · have hfalse : part v = false := by rw [← hdv, hsel_u u]; exact u.2
        exact absurd (hfalse.symm.trans hv) Bool.false_ne_true
      · have hφeq : φ u = φ u₀ := Subtype.ext ((hsel_φ u).symm.trans (hdv.trans hu₀_val.symm))
        exact congrArg (fun x ↦ G.mate (sel x)) (hφ_bij.injective hφeq)

/-- Kőnig's $1$-factorization theorem for finite $d$-regular `Bool`-bipartite generalized graphs. -/
theorem hasABFactorization_of_bool_bipartite {V : Type u} {D : Type v}
    [Finite V] [Finite D] {G : SemiEdgeGraph V D} {d : ℕ}
    (hreg : G.IsRegularOfDegree d) (part : V → Bool)
    (hpart : ∀ e : D, part (G.inc (G.mate e)) = !part (G.inc e)) :
    G.HasABFactorization d 0 := by
  classical
  induction d generalizing D with
  | zero =>
    rw [hasABFactorization_iff]
    refine ⟨Fin.elim0, Fin.elim0, fun i ↦ i.elim0, fun j ↦ j.elim0,
      fun i ↦ i.elim0, fun j ↦ j.elim0, fun i ↦ i.elim0, ?_⟩
    ext e; exfalso
    have h0 : (G.dartSet (G.inc e)).encard = 0 :=
      by simpa using isRegularOfDegree_iff.mp hreg (G.inc e)
    exact (Set.encard_eq_zero.mp h0 ▸ G.inc_mem_dartSet e : e ∈ (∅ : Set D))
  | succ d ih =>
    obtain ⟨F₀, hF₀⟩ := exists_isOneFactor_of_bool_bipartite hreg part hpart
    let G' := G.deleteDarts F₀ hF₀.isMateClosed
    have hreg' : G'.IsRegularOfDegree d := isRegularOfDegree_deleteDarts_of_isOneFactor hreg hF₀
    obtain ⟨F', C', hF', _, hdF', _, _, huniv'⟩ :=
      hasABFactorization_iff.mp (ih hreg' fun e ↦ hpart e.1)
    rw [hasABFactorization_iff]
    let F : Fin (d + 1) → Set D := Fin.cons F₀ fun i ↦ Subtype.val '' F' i
    refine ⟨F, Fin.elim0, Fin.forall_fin_succ.mpr ⟨hF₀, fun i ↦ ?_⟩, fun j ↦ j.elim0,
      ?_, fun j ↦ j.elim0, fun _ j ↦ j.elim0, ?_⟩
    · rw [isOneFactor_iff]
      refine ⟨?_, fun v ↦ ⟨((hF' i).dartAt v).1,
        ⟨⟨(hF' i).dartAt v, (hF' i).dartAt_mem v, rfl⟩, (hF' i).dartAt_inc v⟩, ?_⟩⟩
      · rintro _ ⟨e, he, rfl⟩; exact ⟨G'.mate e, (hF' i).isMateClosed he, rfl⟩
      · rintro _ ⟨⟨e, he, rfl⟩, hev⟩
        exact congrArg Subtype.val ((hF' i).dartAt_unique he hev)
    · intro i₁ i₂
      refine Fin.cases ?_ (fun i₁' ↦ ?_) i₁ <;> refine Fin.cases ?_ (fun i₂' ↦ ?_) i₂ <;> intro hne
      · exact absurd rfl hne
      · rw [Function.onFun_apply]; change Disjoint F₀ (Subtype.val '' F' i₂')
        rw [Set.disjoint_right]; rintro _ ⟨e, _, rfl⟩; exact e.2
      · rw [Function.onFun_apply]; change Disjoint (Subtype.val '' F' i₁') F₀
        rw [Set.disjoint_left]; rintro _ ⟨e, _, rfl⟩; exact e.2
      · rw [Function.onFun_apply]; change Disjoint (Subtype.val '' F' i₁') (Subtype.val '' F' i₂')
        exact Set.disjoint_image_of_injective Subtype.val_injective
          (hdF' fun h ↦ hne (congrArg Fin.succ h))
    · ext e
      refine ⟨fun _ ↦ trivial, fun _ ↦ Or.inl ?_⟩
      by_cases he : e ∈ F₀
      · exact Set.mem_iUnion.mpr ⟨0, he⟩
      · rcases (huniv' ▸ Set.mem_univ _ : (⟨e, he⟩ : ↥F₀ᶜ) ∈ (⋃ i, F' i) ∪ (⋃ j, C' j)) with h1 | h2
        · obtain ⟨i, hi⟩ := Set.mem_iUnion.mp h1
          exact Set.mem_iUnion.mpr ⟨i.succ, ⟨e, he⟩, hi, rfl⟩
        · obtain ⟨j, _⟩ := Set.mem_iUnion.mp h2; exact j.elim0

/-- **Angluin--Gardiner 1-factorizable common covering lemma**: two finite nonempty `d`-regular
simple graphs whose dart graphs admit `(d, 0)`-factorizations share a finite `d`-regular simple
common covering on `V₁ × V₂`. -/
theorem exists_simpleGraph_commonCovering_of_hasOneFactorization
    {V₁ : Type u₁} {V₂ : Type u₂} [Finite V₁] [Nonempty V₁] [Finite V₂] [Nonempty V₂]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} {d : ℕ}
    (h₁ : (ofSimpleGraph G₁).HasABFactorization d 0)
    (h₂ : (ofSimpleGraph G₂).HasABFactorization d 0) :
    ∃ (G : SimpleGraph (V₁ × V₂)) (_ : G.LocallyFinite),
      G.IsRegularOfDegree d ∧
      Nonempty (CoveringMap (ofSimpleGraph G) (ofSimpleGraph G₁)) ∧
      Nonempty (CoveringMap (ofSimpleGraph G) (ofSimpleGraph G₂)) := by
  classical
  have := Fintype.ofFinite V₁
  have := Fintype.ofFinite V₂
  obtain ⟨D, _, G_seg, π₁, π₂, _, _, _, hreg, _, _, hsimp⟩ :=
    exists_commonCovering_of_hasABFactorization h₁ h₂
  have hS : G_seg.IsSimple := hsimp (Or.inl (isSimple_ofSimpleGraph G₁))
  let G : SimpleGraph (V₁ × V₂) := G_seg.toSimpleGraph
  have hLF : G.LocallyFinite := inferInstance
  have hG_reg : G.IsRegularOfDegree d :=
    (hS.isRegularOfDegree_toSimpleGraph_iff (d := d)).mpr (by simpa using hreg)
  exact ⟨G, hLF, hG_reg,
    ⟨π₁.comp hS.coveringMapOfSimpleGraphToSimpleGraph⟩,
    ⟨π₂.comp hS.coveringMapOfSimpleGraphToSimpleGraph⟩⟩

/-- **Angluin--Gardiner finite common covering theorem**: any two finite nonempty `d`-regular simple
graphs share a finite nonempty `d`-regular simple common covering. -/
theorem exists_simpleGraph_commonCovering
    {V₁ : Type u₁} {V₂ : Type u₂} [Finite V₁] [Nonempty V₁] [Finite V₂] [Nonempty V₂]
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) [G₁.LocallyFinite] [G₂.LocallyFinite] {d : ℕ}
    (h₁ : G₁.IsRegularOfDegree d) (h₂ : G₂.IsRegularOfDegree d) :
    ∃ (W : Type (max u₁ u₂)) (_ : Fintype W) (_ : Nonempty W)
      (G : SimpleGraph W) (_ : G.LocallyFinite),
      G.IsRegularOfDegree d ∧
      Nonempty (CoveringMap (ofSimpleGraph G) (ofSimpleGraph G₁)) ∧
      Nonempty (CoveringMap (ofSimpleGraph G) (ofSimpleGraph G₂)) := by
  classical
  have := Fintype.ofFinite V₁
  have := Fintype.ofFinite V₂
  let K₂ := ofSimpleGraph (⊤ : SimpleGraph Bool)
  have hK₂_reg : K₂.IsRegularOfDegree 1 :=
    (isRegularOfDegree_ofSimpleGraph_iff (⊤ : SimpleGraph Bool) 1).mpr
      SimpleGraph.IsRegularOfDegree.top
  let B₁ := (ofSimpleGraph G₁).tensorProd K₂
  let B₂ := (ofSimpleGraph G₂).tensorProd K₂
  have hB₁_reg : B₁.IsRegularOfDegree d := mul_one d ▸ isRegularOfDegree_tensorProd
    ((isRegularOfDegree_ofSimpleGraph_iff G₁ d).mpr h₁) hK₂_reg
  have hB₂_reg : B₂.IsRegularOfDegree d := mul_one d ▸ isRegularOfDegree_tensorProd
    ((isRegularOfDegree_ofSimpleGraph_iff G₂ d).mpr h₂) hK₂_reg
  have hbool_not : ∀ e : (⊤ : SimpleGraph Bool).Dart, e.snd = !e.fst := by
    rintro ⟨⟨_ | _, _ | _⟩, hadj⟩ <;> simp at hadj ⊢
  have hB₁_ab : B₁.HasABFactorization d 0 :=
    hasABFactorization_of_bool_bipartite hB₁_reg Prod.snd fun ⟨_, e⟩ ↦ hbool_not e
  have hB₂_ab : B₂.HasABFactorization d 0 :=
    hasABFactorization_of_bool_bipartite hB₂_reg Prod.snd fun ⟨_, e⟩ ↦ hbool_not e
  obtain ⟨D_tot, _, G_seg, q₁, q₂, _, _, _, hreg_tot, _, _, hsimp_tot⟩ :=
    exists_commonCovering_of_hasABFactorization hB₁_ab hB₂_ab
  have hB₁_simp : B₁.IsSimple :=
    isSimple_tensorProd (isSimple_ofSimpleGraph G₁) (isSimple_ofSimpleGraph _)
  have hS : G_seg.IsSimple := hsimp_tot (Or.inl hB₁_simp)
  let G : SimpleGraph ((V₁ × Bool) × (V₂ × Bool)) := G_seg.toSimpleGraph
  have hLF : G.LocallyFinite := inferInstance
  have hG_reg : G.IsRegularOfDegree d :=
    (hS.isRegularOfDegree_toSimpleGraph_iff (d := d)).mpr (by simpa using hreg_tot)
  let p₁ : CoveringMap B₁ (ofSimpleGraph G₁) := fstCoveringMapTensorProd _ hK₂_reg
  let p₂ : CoveringMap B₂ (ofSimpleGraph G₂) := fstCoveringMapTensorProd _ hK₂_reg
  exact ⟨(V₁ × Bool) × (V₂ × Bool), inferInstance, inferInstance, G, hLF, hG_reg,
    ⟨(p₁.comp q₁).comp hS.coveringMapOfSimpleGraphToSimpleGraph⟩,
    ⟨(p₂.comp q₂).comp hS.coveringMapOfSimpleGraphToSimpleGraph⟩⟩

end AngluinGardiner

end SemiEdgeGraph

end PaperLib
