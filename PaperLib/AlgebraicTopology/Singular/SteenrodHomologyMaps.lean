module

public import PaperLib.AlgebraicTopology.SimplicialComplex.LocallyFiniteProper
public import PaperLib.AlgebraicTopology.Singular.SteenrodHomology

import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Regular Homology Invariance and Reductions for Steenrod Homology

This module establishes core invariance and reduction theorems for regular cycles in Steenrod
homology (`_root_.Metric.RegularCycle`, `_root_.Metric.RegularCycle.IsRegularlyHomologous`) over
arbitrary rings and pseudometric/metric spaces under standard Lean axioms:

1. **Asymptotically close regular maps**
   (`PaperLib.Metric.RegularCycle.isRegularlyHomologous_of_asymptoticallyClose`): two regular
   vertex maps `f₁, f₂ : V → X` with `dist (f₁ v) (f₂ v) → 0` off finite sets induce regularly
   homologous cycles from the same locally finite cycle `z`.
2. **Additivity on a shared complex**
   (`PaperLib.Metric.RegularCycle.isRegularlyHomologous_add_sameComplex`): summing two cycles on a
   shared complex `K` is regularly homologous to their disjoint-union sum `addCycle`.
3. **Proper simplicial mapping cylinder**
   (`PaperLib.Metric.isRegularVertexMap_comp_of_isProperVertexMap`,
   `PaperLib.Metric.RegularCycle.isRegularlyHomologous_of_properMap`): pushing a locally finite
   cycle forward along a proper simplicial map preserves regular homology class.
4. **Non-constant connected-component restriction** (`PaperLib.Metric.simplicialAdj`,
   `PaperLib.Metric.sameSimplicialComponent`, `PaperLib.Metric.nonConstComponentPred`,
   `PaperLib.Metric.inducedSubcomplex`, `PaperLib.Metric.countable_nonConstComponent`,
   `PaperLib.Metric.restrictChain`, `PaperLib.Metric.locallyFiniteBoundary_restrictChain`,
   `PaperLib.Metric.RegularCycle.restrictNonConst`,
   `PaperLib.Metric.RegularCycle.isRegularlyHomologous_restrictNonConst`): on a metric space, every
   regular cycle is regularly homologous to its restriction to connected components on which the
   vertex map is non-constant, and that restricted complex has a countable vertex set.

## Main definitions

- `PaperLib.Metric.simplicialAdj`, `PaperLib.Metric.sameSimplicialComponent`,
  `PaperLib.Metric.nonConstComponentPred`, `PaperLib.Metric.inducedSubcomplex`,
  `PaperLib.Metric.restrictChain`, `PaperLib.Metric.RegularCycle.restrictNonConst`: simplicial
  connected components, non-constant component restriction, and induced subcomplex chain maps.

## Main results

- `PaperLib.Metric.RegularCycle.isRegularlyHomologous_of_asymptoticallyClose`: invariance of
  regular homology under asymptotically close regular maps.
- `PaperLib.Metric.RegularCycle.isRegularlyHomologous_add_sameComplex`: additivity of regular
  cycles on a shared complex.
- `PaperLib.Metric.isRegularVertexMap_comp_of_isProperVertexMap`,
  `PaperLib.Metric.RegularCycle.isRegularlyHomologous_of_properMap`: proper simplicial mapping
  cylinder invariance.
- `PaperLib.Metric.countable_nonConstComponent`,
  `PaperLib.Metric.locallyFiniteBoundary_restrictChain`,
  `PaperLib.Metric.RegularCycle.isRegularlyHomologous_restrictNonConst`: countable non-constant
  component reduction on metric spaces.

## References

* N. E. Steenrod, *Regular cycles of compact metric spaces*, *Ann. of Math.* (2) **41** (1940),
  833--851, DOI: 10.2307/1968863.
* J. Milnor, *On the Steenrod homology theory*, in *Novikov Conjectures, Index Theorems and
  Rigidity*, Vol. 1, London Math. Soc. Lecture Note Ser. 226, Cambridge Univ. Press (1995), 79--96.
* M. Bestvina, *Local homology properties of boundaries of groups*, *Michigan Math. J.* **43**
  (1996), no. 1, 123--139, DOI: 10.1307/mmj/1029005393.
-/

public section

open _root_.Metric _root_.AbstractSimplicialComplex
open PaperLib.AbstractSimplicialComplex

namespace PaperLib.Metric

universe u u' v w

/-! ### Shared prism and order-free pushforward helpers -/

section SharedHelpers

private theorem exists_boundary_eq_pushforward_sub
    {V W : Type u} {K : AbstractSimplicialComplex V} {B : AbstractSimplicialComplex W}
    (hK : K.IsLocallyFinite) (hB : B.IsLocallyFinite)
    {R : Type v} [Ring R] {m : ℕ}
    {f g : V → W} (hf : Function.Injective f) (hg : Function.Injective g)
    (hMapf : ∀ s ∈ K.faces, Finset.map ⟨f, hf⟩ s ∈ B.faces)
    (hMapg : ∀ s ∈ K.faces, Finset.map ⟨g, hg⟩ s ∈ B.faces)
    (hfg : ∀ s ∈ K.faces, ∀ [DecidableEq W],
      Finset.map ⟨f, hf⟩ s ∪ Finset.map ⟨g, hg⟩ s ∈ B.faces)
    (z : K.LocallyFiniteChain R (m + 1)) (hz : locallyFiniteBoundary hK R m z = 0) :
    ∃ w : B.LocallyFiniteChain R (m + 2),
      locallyFiniteBoundary hB R (m + 1) w =
        LocallyFiniteChain.pushforward hf hMapf R (m + 1) z -
          LocallyFiniteChain.pushforward hg hMapg R (m + 1) z := by
  let _ : LinearOrder V := PreAbstractSimplicialComplex.wellOrderLinearOrder V
  let _ : LinearOrder W := PreAbstractSimplicialComplex.wellOrderLinearOrder W
  let φf : PreAbstractSimplicialComplex.SimplicialMap
      K.toPreAbstractSimplicialComplex B.toPreAbstractSimplicialComplex :=
    ⟨f, fun s hs ↦ by
      have heq : s.image f = Finset.map ⟨f, hf⟩ s := (Finset.map_eq_image ⟨f, hf⟩ s).symm
      rw [heq]; exact hMapf s hs⟩
  let φg : PreAbstractSimplicialComplex.SimplicialMap
      K.toPreAbstractSimplicialComplex B.toPreAbstractSimplicialComplex :=
    ⟨g, fun s hs ↦ by
      have heq : s.image g = Finset.map ⟨g, hg⟩ s := (Finset.map_eq_image ⟨g, hg⟩ s).symm
      rw [heq]; exact hMapg s hs⟩
  have hfp : IsProperVertexMap φf := isProperVertexMap_of_injective hf
  have hgp : IsProperVertexMap φg := isProperVertexMap_of_injective hg
  have hcontig : PreAbstractSimplicialComplex.AreContiguous φf φg := fun s hs ↦ by
    have heqf : s.image φf = Finset.map ⟨f, hf⟩ s := (Finset.map_eq_image ⟨f, hf⟩ s).symm
    have heqg : s.image φg = Finset.map ⟨g, hg⟩ s := (Finset.map_eq_image ⟨g, hg⟩ s).symm
    rw [heqf, heqg]
    exact hfg s hs
  refine ⟨-LocallyFiniteChain.properPrism φf φg hfp hgp hcontig R (m + 1) z, ?_⟩
  rw [map_neg, locallyFiniteBoundary_properPrism hK hB φf φg hfp hgp hcontig R m z hz, neg_sub,
    LocallyFiniteChain.properMap_eq_pushforward_of_injective φf hf hMapf R (m + 1) z,
    LocallyFiniteChain.properMap_eq_pushforward_of_injective φg hg hMapg R (m + 1) z]

private theorem exists_boundary_eq_pushforward_sub_properMap
    {V₁ V₂ W : Type u} [LinearOrder V₁] [LinearOrder V₂]
    {K₁ : AbstractSimplicialComplex V₁} {K₂ : AbstractSimplicialComplex V₂}
    {M : AbstractSimplicialComplex W}
    (hK₁ : K₁.IsLocallyFinite) (hM : M.IsLocallyFinite)
    {R : Type v} [Ring R] {m : ℕ}
    (φ : PreAbstractSimplicialComplex.SimplicialMap
      K₁.toPreAbstractSimplicialComplex K₂.toPreAbstractSimplicialComplex)
    (hφ : IsProperVertexMap φ)
    {ι₁ : V₁ → W} (hι₁ : Function.Injective ι₁)
    (hMap₁ : ∀ s ∈ K₁.faces, Finset.map ⟨ι₁, hι₁⟩ s ∈ M.faces)
    {ι₂ : V₂ → W} (hι₂ : Function.Injective ι₂)
    (hMap₂ : ∀ s ∈ K₂.faces, Finset.map ⟨ι₂, hι₂⟩ s ∈ M.faces)
    (hcontig : ∀ s ∈ K₁.faces, ∀ [DecidableEq W],
      Finset.map ⟨ι₁, hι₁⟩ s ∪ Finset.map ⟨ι₂, hι₂⟩ (s.image φ) ∈ M.faces)
    (z : K₁.LocallyFiniteChain R (m + 1)) (hz : locallyFiniteBoundary hK₁ R m z = 0) :
    ∃ w : M.LocallyFiniteChain R (m + 2),
      locallyFiniteBoundary hM R (m + 1) w =
        LocallyFiniteChain.pushforward hι₁ hMap₁ R (m + 1) z -
          LocallyFiniteChain.pushforward hι₂ hMap₂ R (m + 1)
            (LocallyFiniteChain.properMap φ hφ R (m + 1) z) := by
  let _ : LinearOrder W := PreAbstractSimplicialComplex.wellOrderLinearOrder W
  let f₀ : PreAbstractSimplicialComplex.SimplicialMap
      K₁.toPreAbstractSimplicialComplex M.toPreAbstractSimplicialComplex :=
    ⟨ι₁, fun s hs ↦ by
      have heq : s.image ι₁ = Finset.map ⟨ι₁, hι₁⟩ s := (Finset.map_eq_image ⟨ι₁, hι₁⟩ s).symm
      rw [heq]; exact hMap₁ s hs⟩
  let f₂ : PreAbstractSimplicialComplex.SimplicialMap
      K₂.toPreAbstractSimplicialComplex M.toPreAbstractSimplicialComplex :=
    ⟨ι₂, fun s hs ↦ by
      have heq : s.image ι₂ = Finset.map ⟨ι₂, hι₂⟩ s := (Finset.map_eq_image ⟨ι₂, hι₂⟩ s).symm
      rw [heq]; exact hMap₂ s hs⟩
  let f₁ := f₂.comp φ
  have hf₀p : IsProperVertexMap f₀ := isProperVertexMap_of_injective hι₁
  have hf₂p : IsProperVertexMap f₂ := isProperVertexMap_of_injective hι₂
  have hf₁p : IsProperVertexMap f₁ := hf₂p.simplicialMap_comp hφ
  have hfg : PreAbstractSimplicialComplex.AreContiguous f₀ f₁ := fun s hs ↦ by
    have heq₀ : s.image f₀ = Finset.map ⟨ι₁, hι₁⟩ s := (Finset.map_eq_image ⟨ι₁, hι₁⟩ s).symm
    have heq₁ : s.image f₁ = Finset.map ⟨ι₂, hι₂⟩ (s.image φ) := by
      have hcoe : (⇑f₁ : V₁ → W) = ι₂ ∘ ⇑φ :=
        PreAbstractSimplicialComplex.SimplicialMap.coe_comp f₂ φ
      rw [hcoe, ← Finset.image_image]
      exact (Finset.map_eq_image ⟨ι₂, hι₂⟩ (s.image φ)).symm
    rw [heq₀, heq₁]
    exact hcontig s hs
  refine ⟨-LocallyFiniteChain.properPrism f₀ f₁ hf₀p hf₁p hfg R (m + 1) z, ?_⟩
  rw [map_neg, locallyFiniteBoundary_properPrism hK₁ hM f₀ f₁ hf₀p hf₁p hfg R m z hz, neg_sub,
    LocallyFiniteChain.properMap_comp f₂ φ hf₂p hφ R (m + 1) z,
    LocallyFiniteChain.properMap_eq_pushforward_of_injective f₀ hι₁ hMap₁ R (m + 1) z,
    LocallyFiniteChain.properMap_eq_pushforward_of_injective f₂ hι₂ hMap₂ R (m + 1)]

private theorem map_single_ne_zero_image_eq {V₁ V₂ : Type u} [LinearOrder V₁] [LinearOrder V₂]
    {K₁ : AbstractSimplicialComplex V₁} {K₂ : AbstractSimplicialComplex V₂}
    {R : Type v} [Ring R]
    (f : PreAbstractSimplicialComplex.SimplicialMap
      K₁.toPreAbstractSimplicialComplex K₂.toPreAbstractSimplicialComplex)
    {p : ℕ} {s : K₁.RealizationCell p} {d : K₂.RealizationCell p}
    (hne : TauCeti.OrderedSimplicialChain.map R f p (Finsupp.single s 1) d ≠ 0) :
    s.1.1.image f = d.1.1 := by
  rw [TauCeti.OrderedSimplicialChain.map_single, one_smul] at hne
  have hinj : Function.Injective (f ∘ s.vertexEmbedding) := by
    by_contra h
    rw [TauCeti.OrderedSimplicialChain.tupleChain_eq_zero_of_not_injective h] at hne
    exact hne rfl
  have hmem : Finset.univ.image (f ∘ s.vertexEmbedding) ∈ K₂ := by
    by_contra h
    rw [TauCeti.OrderedSimplicialChain.tupleChain_eq_zero_of_image_notMem h] at hne
    exact hne rfl
  obtain ⟨c, σ, hσ⟩ := RealizationCell.exists_eq_vertexEmbedding_comp hinj hmem
  rw [hσ, TauCeti.OrderedSimplicialChain.tupleChain_vertexEmbedding_comp, Finsupp.smul_apply,
    Finsupp.single_apply] at hne
  have hcd : c = d := by
    by_contra h
    rw [ite_eq_right_iff.mpr fun h' ↦ absurd h' h, smul_zero] at hne
    exact hne rfl
  subst hcd
  have h1 : Finset.univ.image (c.vertexEmbedding ∘ σ) = c.1.1 := by
    rw [Finset.image_comp, Finset.image_univ_of_surjective σ.surjective,
      RealizationCell.image_vertexEmbedding]
  rw [← h1, ← hσ, Finset.image_comp, RealizationCell.image_vertexEmbedding]

private theorem exists_boundary_eq_neg_pushforward_of_escaping
    {V W : Type u} {K : AbstractSimplicialComplex V} {B : AbstractSimplicialComplex W}
    (hK : K.IsLocallyFinite) (hB : B.IsLocallyFinite)
    {R : Type v} [Ring R] {m : ℕ}
    (f : ℕ → V → W) (hf_inj : ∀ n, Function.Injective (f n))
    (hMap : ∀ n, ∀ s ∈ K.faces, Finset.map ⟨f n, hf_inj n⟩ s ∈ B.faces)
    (hcontig : ∀ n, ∀ s ∈ K.faces, ∀ [DecidableEq W],
      Finset.map ⟨f n, hf_inj n⟩ s ∪ Finset.map ⟨f (n + 1), hf_inj (n + 1)⟩ s ∈ B.faces)
    (hfin : ∀ e : Finset W,
      {x : ℕ × Finset V |
        x.2 ∈ K.faces ∧
        (∀ v ∈ x.2, f x.1 v ∈ e ∨ f (x.1 + 1) v ∈ e) ∧
        (∃ v ∈ x.2, f x.1 v ≠ f (x.1 + 1) v ∧ f x.1 v ∈ e ∧ f (x.1 + 1) v ∈ e)}.Finite)
    (hesc : ∀ d : Finset W, d.Nonempty → ∃ N : ℕ, ∀ n ≥ N, ∀ v : V, f n v ∉ d)
    (z : K.LocallyFiniteChain R (m + 1)) (hz : locallyFiniteBoundary hK R m z = 0) :
    ∃ w : B.LocallyFiniteChain R (m + 2),
      locallyFiniteBoundary hB R (m + 1) w =
        -LocallyFiniteChain.pushforward (hf_inj 0) (hMap 0) R (m + 1) z := by
  let _ : LinearOrder V := PreAbstractSimplicialComplex.wellOrderLinearOrder V
  let _ : LinearOrder W := PreAbstractSimplicialComplex.wellOrderLinearOrder W
  let fn : ℕ → PreAbstractSimplicialComplex.SimplicialMap
      K.toPreAbstractSimplicialComplex B.toPreAbstractSimplicialComplex := fun n ↦
    ⟨f n, fun s hs ↦ by
      have heq : s.image (f n) = Finset.map ⟨f n, hf_inj n⟩ s :=
        (Finset.map_eq_image ⟨f n, hf_inj n⟩ s).symm
      rw [heq]; exact hMap n s hs⟩
  have hfn_p : ∀ n, IsProperVertexMap (fn n) := fun n ↦ isProperVertexMap_of_injective (hf_inj n)
  have hfn_c : ∀ n, PreAbstractSimplicialComplex.AreContiguous (fn n) (fn (n + 1)) :=
    fun n s hs ↦ by
      have heq1 : s.image (fn n) = Finset.map ⟨f n, hf_inj n⟩ s :=
        (Finset.map_eq_image ⟨f n, hf_inj n⟩ s).symm
      have heq2 : s.image (fn (n + 1)) = Finset.map ⟨f (n + 1), hf_inj (n + 1)⟩ s :=
        (Finset.map_eq_image ⟨f (n + 1), hf_inj (n + 1)⟩ s).symm
      rw [heq1, heq2]; exact hcontig n s hs
  have hfin_prism : ∀ e : B.RealizationCell (m + 2),
      {x : ℕ × K.RealizationCell (m + 1) |
        prism R (fn x.1) (fn (x.1 + 1)) (m + 1) (Finsupp.single x.2 1) e ≠ 0}.Finite := by
    intro e
    have hinj : Function.Injective (fun x : ℕ × K.RealizationCell (m + 1) ↦ (x.1, x.2.1.1)) :=
      fun _ _ h ↦ Prod.ext (Prod.mk.inj h).1 (RealizationCell.ext (Prod.mk.inj h).2)
    refine ((hfin e.1.1).preimage hinj.injOn).subset ?_
    rintro ⟨n, s⟩ hne
    obtain ⟨hall, hex⟩ := prism_single_apply_ne_zero_imp (fn n) (fn (n + 1)) hne
    exact ⟨s.1.2, hall, hex⟩
  have hesc' : ∀ d : B.RealizationCell (m + 1), ∃ N : ℕ, ∀ n ≥ N,
      ∀ s : K.RealizationCell (m + 1),
        TauCeti.OrderedSimplicialChain.map R (fn n) (m + 1) (Finsupp.single s 1) d = 0 := by
    intro d
    obtain ⟨N, hN⟩ := hesc d.1.1 (B.isRelLowerSet_faces d.1.2).1
    refine ⟨N, fun n hn s ↦ ?_⟩
    by_contra hne
    have himg := map_single_ne_zero_image_eq (fn n) hne
    obtain ⟨v, hv⟩ := (K.isRelLowerSet_faces s.1.2).1
    exact hN n hn v (himg ▸ Finset.mem_image_of_mem (fn n) hv)
  obtain ⟨w, hw⟩ := exists_boundary_eq_neg_properMap_of_escaping hK hB fn hfn_p hfn_c
    hfin_prism hesc' z hz
  rw [LocallyFiniteChain.properMap_eq_pushforward_of_injective (fn 0) (hf_inj 0) (hMap 0)] at hw
  exact ⟨w, hw⟩

private def prodCylinderComplex {V : Type u} {α : Type*} [DecidableEq V]
    (K : AbstractSimplicialComplex V) : AbstractSimplicialComplex (V × α) where
  faces := {s : Finset (V × α) | s.Nonempty ∧ s.image Prod.fst ∈ K.faces}
  isRelLowerSet_faces := by
    rintro s ⟨-, hsK⟩
    refine ⟨(K.isRelLowerSet_faces hsK).1.of_image, fun t hts htne ↦ ⟨htne, ?_⟩⟩
    exact (K.isRelLowerSet_faces hsK).2 (Finset.image_subset_image hts) (htne.image Prod.fst)
  singleton_mem := fun ⟨v, a⟩ ↦ ⟨Finset.singleton_nonempty _, by simpa using K.singleton_mem v⟩

private theorem finite_finset_subset_prod_of_image_mem {V : Type u} {α : Type*} [DecidableEq V]
    [Finite α] {F : Set (Finset V)} (hF : F.Finite) :
    {s : Finset (V × α) | s.image Prod.fst ∈ F}.Finite := by
  classical
  have : Fintype α := Fintype.ofFinite α
  refine (hF.biUnion fun t _ ↦ (t ×ˢ (Finset.univ : Finset α)).powerset.finite_toSet).subset ?_
  intro s hs
  refine Set.mem_biUnion hs ?_
  rw [Finset.mem_coe, Finset.mem_powerset]
  intro p hp
  exact Finset.mem_product.mpr ⟨Finset.mem_image.mpr ⟨p, hp, rfl⟩, Finset.mem_univ _⟩

private theorem isLocallyFinite_prodCylinderComplex {V : Type u} {α : Type*} [DecidableEq V]
    [Finite α] {K : AbstractSimplicialComplex V} (hK : K.IsLocallyFinite) :
    (prodCylinderComplex (α := α) K).IsLocallyFinite := fun ⟨v, a⟩ ↦ by
  refine (finite_finset_subset_prod_of_image_mem (α := α) (hK v)).subset ?_
  rintro s ⟨⟨-, hsK⟩, hv⟩
  exact ⟨hsK, Finset.mem_image.mpr ⟨(v, a), hv, rfl⟩⟩

private theorem prodCylinder_map_mem {V : Type u} {α : Type*} [DecidableEq V]
    {K : AbstractSimplicialComplex V} (a : α) {s : Finset V} (hs : s ∈ K.faces) :
    Finset.map ⟨fun v ↦ (v, a), fun _ _ h ↦ (Prod.mk.inj h).1⟩ s ∈
      (prodCylinderComplex (α := α) K).faces := by
  refine ⟨(K.isRelLowerSet_faces hs).1.map, ?_⟩
  have himg :
      (Finset.map ⟨fun v ↦ (v, a), fun _ _ h ↦ (Prod.mk.inj h).1⟩ s).image Prod.fst = s := by
    ext x
    constructor
    · intro hx
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp hp
      exact hv
    · intro hx
      exact Finset.mem_image.mpr ⟨(x, a), Finset.mem_map.mpr ⟨x, hx, rfl⟩, rfl⟩
  rw [himg]; exact hs

private theorem prodCylinder_union_mem {V : Type u} {α : Type*} [DecidableEq V]
    [DecidableEq (V × α)] {K : AbstractSimplicialComplex V} (a b : α) {s : Finset V}
    (hs : s ∈ K.faces) :
    Finset.map ⟨fun v ↦ (v, a), fun _ _ h ↦ (Prod.mk.inj h).1⟩ s ∪
      Finset.map ⟨fun v ↦ (v, b), fun _ _ h ↦ (Prod.mk.inj h).1⟩ s ∈
      (prodCylinderComplex (α := α) K).faces := by
  refine ⟨(K.isRelLowerSet_faces hs).1.map.mono Finset.subset_union_left, ?_⟩
  have himg : (Finset.map ⟨fun v ↦ (v, a), fun _ _ h ↦ (Prod.mk.inj h).1⟩ s ∪
      Finset.map ⟨fun v ↦ (v, b), fun _ _ h ↦ (Prod.mk.inj h).1⟩ s).image Prod.fst = s := by
    ext x
    constructor
    · intro hx
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
      rcases Finset.mem_union.mp hp with h1 | h2
      · obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp h1; exact hv
      · obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp h2; exact hv
    · intro hx
      exact Finset.mem_image.mpr
        ⟨(x, a), Finset.mem_union_left _ (Finset.mem_map.mpr ⟨x, hx, rfl⟩), rfl⟩
  rw [himg]; exact hs

end SharedHelpers

/-! ### 1. Asymptotically close regular maps -/

section AsymptoticallyClose

/-- Two regular vertex maps `f₁, f₂ : V → X` whose pointwise distance tends to `0` outside finite
sets of vertices produce regularly homologous regular cycles from the same locally finite cycle. -/
theorem RegularCycle.isRegularlyHomologous_of_asymptoticallyClose
    {X : Type w} [PseudoMetricSpace X] {R : Type v} [Ring R] {m : ℕ}
    {V : Type u} {K : AbstractSimplicialComplex V} (hK : K.IsLocallyFinite)
    {f₁ f₂ : V → X} (hf₁ : K.IsRegularVertexMap f₁) (hf₂ : K.IsRegularVertexMap f₂)
    (hclose : ∀ ε : ℝ, 0 < ε → {v : V | ε ≤ dist (f₁ v) (f₂ v)}.Finite)
    (z : K.LocallyFiniteChain R (m + 1)) (hz : locallyFiniteBoundary hK R m z = 0) :
    ({ V := V, K := K, locallyFinite := hK, f := f₁, regular := hf₁, chain := z,
       isCycle := hz } : RegularCycle.{u, v, w} X R (m + 1)).IsRegularlyHomologous
    ({ V := V, K := K, locallyFinite := hK, f := f₂, regular := hf₂, chain := z,
       isCycle := hz } : RegularCycle.{u, v, w} X R (m + 1)) := by
  classical
  let B : AbstractSimplicialComplex (V × Bool) := prodCylinderComplex K
  have hB : B.IsLocallyFinite := isLocallyFinite_prodCylinderComplex hK
  let g : V × Bool → X := fun p ↦ if p.2 then f₂ p.1 else f₁ p.1
  have hg : B.IsRegularVertexMap g := by
    intro ε hε
    have hδ : 0 < ε / 3 := by linarith
    let BadK : Set (Finset V) :=
      {t ∈ K.faces | ¬ ∀ u ∈ t, ∀ v ∈ t, dist (f₁ u) (f₁ v) < ε / 3} ∪
      ({t ∈ K.faces | ¬ ∀ u ∈ t, ∀ v ∈ t, dist (f₂ u) (f₂ v) < ε / 3} ∪
        ⋃ v ∈ {v : V | ε / 3 ≤ dist (f₁ v) (f₂ v)}, {t ∈ K.faces | v ∈ t})
    have hBadK : BadK.Finite :=
      (hf₁ (ε / 3) hδ).union ((hf₂ (ε / 3) hδ).union ((hclose (ε / 3) hδ).biUnion fun v _ ↦ hK v))
    refine (finite_finset_subset_prod_of_image_mem (α := Bool) hBadK).subset ?_
    rintro s ⟨⟨-, hsK⟩, hbad⟩
    by_contra hnot
    have h1 : ∀ u ∈ s.image Prod.fst, ∀ v ∈ s.image Prod.fst, dist (f₁ u) (f₁ v) < ε / 3 := by
      by_contra h; exact hnot (Or.inl ⟨hsK, h⟩)
    have h3 : ∀ v ∈ s.image Prod.fst, dist (f₁ v) (f₂ v) < ε / 3 := by
      intro v hv
      by_contra hle
      exact hnot (Or.inr (Or.inr (Set.mem_biUnion (not_lt.mp hle) ⟨hsK, hv⟩)))
    apply hbad
    intro p hp q hq
    have hp1 : p.1 ∈ s.image Prod.fst := Finset.mem_image.mpr ⟨p, hp, rfl⟩
    have hq1 : q.1 ∈ s.image Prod.fst := Finset.mem_image.mpr ⟨q, hq, rfl⟩
    have hdp : dist (g p) (f₁ p.1) < ε / 3 := by
      cases hp2 : p.2
      · simp [g, hp2, hδ]
      · simp only [g, hp2, ↓reduceIte]; rw [dist_comm]; exact h3 p.1 hp1
    have hdq : dist (f₁ q.1) (g q) < ε / 3 := by
      cases hq2 : q.2
      · simp [g, hq2, hδ]
      · simp only [g, hq2, ↓reduceIte]; exact h3 q.1 hq1
    have hmid : dist (f₁ p.1) (f₁ q.1) < ε / 3 := h1 p.1 hp1 q.1 hq1
    linarith [dist_triangle (g p) (f₁ p.1) (f₁ q.1), dist_triangle (g p) (f₁ q.1) (g q)]
  have hι₁ : Function.Injective (fun v : V ↦ (v, false)) := fun _ _ h ↦ (Prod.mk.inj h).1
  have hι₂ : Function.Injective (fun v : V ↦ (v, true)) := fun _ _ h ↦ (Prod.mk.inj h).1
  have hMap₁ : ∀ s ∈ K.faces, Finset.map ⟨fun v ↦ (v, false), hι₁⟩ s ∈ B.faces :=
    fun _ hs ↦ prodCylinder_map_mem false hs
  have hMap₂ : ∀ s ∈ K.faces, Finset.map ⟨fun v ↦ (v, true), hι₂⟩ s ∈ B.faces :=
    fun _ hs ↦ prodCylinder_map_mem true hs
  obtain ⟨w, hw⟩ := exists_boundary_eq_pushforward_sub hK hB hι₁ hι₂ hMap₁ hMap₂
    (fun _ hs _ ↦ prodCylinder_union_mem false true hs) z hz
  exact ⟨V × Bool, B, hB, g, hg, _, hι₁, hMap₁, _, hι₂, hMap₂, w, fun _ ↦ rfl, fun _ ↦ rfl, hw⟩

end AsymptoticallyClose

/-! ### 2. Additivity on a shared complex -/

section SharedComplexAdditivity

/-- Summing two locally finite cycles on a shared regular complex is regularly homologous to their
disjoint-union sum `RegularCycle.addCycle`. -/
theorem RegularCycle.isRegularlyHomologous_add_sameComplex
    {X : Type w} [PseudoMetricSpace X] {R : Type v} [Ring R] {m : ℕ}
    {V : Type u} {K : AbstractSimplicialComplex V} (hK : K.IsLocallyFinite)
    {f : V → X} (hf : K.IsRegularVertexMap f)
    (z₁ z₂ : K.LocallyFiniteChain R (m + 1))
    (hz₁ : locallyFiniteBoundary hK R m z₁ = 0)
    (hz₂ : locallyFiniteBoundary hK R m z₂ = 0) :
    ({ V := V, K := K, locallyFinite := hK, f := f, regular := hf, chain := z₁ + z₂,
       isCycle := by
         change locallyFiniteBoundary hK R m (z₁ + z₂) = 0
         rw [map_add, hz₁, hz₂, add_zero] } :
      RegularCycle.{u, v, w} X R (m + 1)).IsRegularlyHomologous
    (({ V := V, K := K, locallyFinite := hK, f := f, regular := hf, chain := z₁,
        isCycle := hz₁ } : RegularCycle.{u, v, w} X R (m + 1)).addCycle
     ({ V := V, K := K, locallyFinite := hK, f := f, regular := hf, chain := z₂,
        isCycle := hz₂ } : RegularCycle.{u, v, w} X R (m + 1))) := by
  classical
  let B : AbstractSimplicialComplex (V × Fin 3) := prodCylinderComplex K
  have hB : B.IsLocallyFinite := isLocallyFinite_prodCylinderComplex hK
  let g : V × Fin 3 → X := fun p ↦ f p.1
  have hg : B.IsRegularVertexMap g := by
    intro ε hε
    refine (finite_finset_subset_prod_of_image_mem (α := Fin 3) (hf ε hε)).subset ?_
    rintro s ⟨⟨-, hsK⟩, hbad⟩
    refine ⟨hsK, fun hgood ↦ hbad fun p hp q hq ↦ ?_⟩
    exact hgood p.1 (Finset.mem_image.mpr ⟨p, hp, rfl⟩) q.1 (Finset.mem_image.mpr ⟨q, hq, rfl⟩)
  have hφ₀ : Function.Injective (fun v : V ↦ (v, (0 : Fin 3))) := fun _ _ h ↦ (Prod.mk.inj h).1
  have hφ₁ : Function.Injective (fun v : V ↦ (v, (1 : Fin 3))) := fun _ _ h ↦ (Prod.mk.inj h).1
  have hφ₂ : Function.Injective (fun v : V ↦ (v, (2 : Fin 3))) := fun _ _ h ↦ (Prod.mk.inj h).1
  have hM₀ : ∀ s ∈ K.faces, Finset.map ⟨fun v ↦ (v, (0 : Fin 3)), hφ₀⟩ s ∈ B.faces :=
    fun _ hs ↦ prodCylinder_map_mem (0 : Fin 3) hs
  have hM₁ : ∀ s ∈ K.faces, Finset.map ⟨fun v ↦ (v, (1 : Fin 3)), hφ₁⟩ s ∈ B.faces :=
    fun _ hs ↦ prodCylinder_map_mem (1 : Fin 3) hs
  have hM₂ : ∀ s ∈ K.faces, Finset.map ⟨fun v ↦ (v, (2 : Fin 3)), hφ₂⟩ s ∈ B.faces :=
    fun _ hs ↦ prodCylinder_map_mem (2 : Fin 3) hs
  let ι₂ : V ⊕ V → V × Fin 3 := Sum.elim (fun v ↦ (v, (1 : Fin 3))) (fun v ↦ (v, (2 : Fin 3)))
  have hι₂ : Function.Injective ι₂ := by
    rintro (v | v) (w | w) h
    · exact congrArg Sum.inl (hφ₁ h)
    · exfalso; have h2 := (Prod.mk.inj h).2; revert h2; decide
    · exfalso; have h2 := (Prod.mk.inj h).2; revert h2; decide
    · exact congrArg Sum.inr (hφ₂ h)
  have hMap₂ : ∀ s ∈ (disjointUnionComplex K K).faces, Finset.map ⟨ι₂, hι₂⟩ s ∈ B.faces := by
    rintro s (⟨s₁, hs₁, rfl⟩ | ⟨s₂, hs₂, rfl⟩)
    · rw [Finset.map_map]; exact hM₁ s₁ hs₁
    · rw [Finset.map_map]; exact hM₂ s₂ hs₂
  obtain ⟨w₁, hw₁⟩ := exists_boundary_eq_pushforward_sub hK hB hφ₀ hφ₁ hM₀ hM₁
    (fun _ hs _ ↦ prodCylinder_union_mem (0 : Fin 3) 1 hs) z₁ hz₁
  obtain ⟨w₂, hw₂⟩ := exists_boundary_eq_pushforward_sub hK hB hφ₀ hφ₂ hM₀ hM₂
    (fun _ hs _ ↦ prodCylinder_union_mem (0 : Fin 3) 2 hs) z₂ hz₂
  refine ⟨V × Fin 3, B, hB, g, hg, _, hφ₀, hM₀, ι₂, hι₂, hMap₂, w₁ + w₂,
    fun _ ↦ rfl, fun v ↦ by rcases v with v | v <;> rfl, ?_⟩
  rw [map_add, hw₁, hw₂]
  have hInl : ∀ s ∈ K.faces,
      Finset.map ⟨Sum.inl, Sum.inl_injective⟩ s ∈ (disjointUnionComplex K K).faces :=
    fun s hs ↦ Or.inl ⟨s, hs, rfl⟩
  have hInr : ∀ s ∈ K.faces,
      Finset.map ⟨Sum.inr, Sum.inr_injective⟩ s ∈ (disjointUnionComplex K K).faces :=
    fun s hs ↦ Or.inr ⟨s, hs, rfl⟩
  have hadd : LocallyFiniteChain.pushforward hι₂ hMap₂ R (m + 1)
      (LocallyFiniteChain.pushforward Sum.inl_injective hInl R (m + 1) z₁ +
        LocallyFiniteChain.pushforward Sum.inr_injective hInr R (m + 1) z₂) =
      LocallyFiniteChain.pushforward hφ₁ hM₁ R (m + 1) z₁ +
        LocallyFiniteChain.pushforward hφ₂ hM₂ R (m + 1) z₂ := by
    rw [map_add,
      LocallyFiniteChain.pushforward_comp Sum.inl_injective hι₂ hInl hMap₂ R (m + 1) z₁,
      LocallyFiniteChain.pushforward_comp Sum.inr_injective hι₂ hInr hMap₂ R (m + 1) z₂]
    rfl
  change _ = LocallyFiniteChain.pushforward hφ₀ hM₀ R (m + 1) (z₁ + z₂) -
    LocallyFiniteChain.pushforward hι₂ hMap₂ R (m + 1)
      (LocallyFiniteChain.pushforward Sum.inl_injective hInl R (m + 1) z₁ +
        LocallyFiniteChain.pushforward Sum.inr_injective hInr R (m + 1) z₂)
  rw [map_add, hadd]
  abel

end SharedComplexAdditivity

/-! ### 3. Proper simplicial mapping cylinder -/

section ProperMappingCylinder

/-- Pulling a regular vertex map back along a proper simplicial map yields a regular vertex map. -/
theorem isRegularVertexMap_comp_of_isProperVertexMap
    {X : Type w} [PseudoMetricSpace X] {V₁ : Type u} {V₂ : Type u'} [DecidableEq V₂]
    {K₁ : AbstractSimplicialComplex V₁} {K₂ : AbstractSimplicialComplex V₂}
    (φ : PreAbstractSimplicialComplex.SimplicialMap
      K₁.toPreAbstractSimplicialComplex K₂.toPreAbstractSimplicialComplex)
    (hφ : IsProperVertexMap φ) {g : V₂ → X} (hg : K₂.IsRegularVertexMap g) :
    K₁.IsRegularVertexMap (g ∘ φ) := by
  classical
  intro ε hε
  let Bad₂ : Set (Finset V₂) :=
    {t ∈ K₂.faces | ¬ ∀ u ∈ t, ∀ v ∈ t, dist (g u) (g v) < ε}
  have hBad₂ : Bad₂.Finite := hg ε hε
  have hV₁ : (φ ⁻¹' ⋃ t ∈ Bad₂, (t : Set V₂)).Finite :=
    hφ.preimage_finite (hBad₂.biUnion fun t _ ↦ t.finite_toSet)
  refine hV₁.toFinset.powerset.finite_toSet.subset ?_
  rintro s ⟨hs₁, hbad⟩
  rw [Finset.mem_coe, Finset.mem_powerset]
  have hs₂ : s.image φ ∈ Bad₂ := by
    refine ⟨φ.map_face hs₁, fun hgood ↦ hbad fun u hu v hv ↦ ?_⟩
    exact hgood (φ u) (Finset.mem_image_of_mem φ hu) (φ v) (Finset.mem_image_of_mem φ hv)
  intro v hv
  exact hV₁.mem_toFinset.mpr (Set.mem_biUnion hs₂ (Finset.mem_image_of_mem φ hv))

private def mappingCylinderComplex {V₁ V₂ : Type u} [DecidableEq V₁] [DecidableEq V₂]
    {K₁ : AbstractSimplicialComplex V₁} {K₂ : AbstractSimplicialComplex V₂}
    (φ : PreAbstractSimplicialComplex.SimplicialMap
      K₁.toPreAbstractSimplicialComplex K₂.toPreAbstractSimplicialComplex) :
    AbstractSimplicialComplex (V₁ ⊕ V₂) where
  faces :=
    {s : Finset (V₁ ⊕ V₂) | s.Nonempty ∧
      ((∃ s₂ ∈ K₂.faces, s = s₂.map ⟨Sum.inr, Sum.inr_injective⟩) ∨
       (∃ s₁ ∈ K₁.faces,
         s ⊆ s₁.map ⟨Sum.inl, Sum.inl_injective⟩ ∪
           (s₁.image φ).map ⟨Sum.inr, Sum.inr_injective⟩))}
  isRelLowerSet_faces := by
    rintro s ⟨hsne, hs⟩
    refine ⟨hsne, fun t hts htne ↦ ⟨htne, ?_⟩⟩
    rcases hs with ⟨s₂, hs₂, rfl⟩ | ⟨s₁, hs₁, hsub⟩
    · left
      let t₂ := s₂.filter fun v ↦ Sum.inr v ∈ t
      have ht₂eq : t = t₂.map ⟨Sum.inr, Sum.inr_injective⟩ := by
        ext x
        simp only [t₂, Finset.mem_map, Finset.mem_filter, Function.Embedding.coeFn_mk]
        constructor
        · intro hx
          obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp (hts hx)
          exact ⟨v, ⟨hv, hx⟩, rfl⟩
        · rintro ⟨v, ⟨_, hv⟩, rfl⟩; exact hv
      obtain ⟨x, hx⟩ := htne
      obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp (hts hx)
      exact ⟨t₂, (K₂.isRelLowerSet_faces hs₂).2 (Finset.filter_subset _ _)
        ⟨v, Finset.mem_filter.mpr ⟨hv, hx⟩⟩, ht₂eq⟩
    · right
      exact ⟨s₁, hs₁, hts.trans hsub⟩
  singleton_mem := by
    rintro (v₁ | v₂)
    · refine ⟨Finset.singleton_nonempty _, Or.inr ⟨{v₁}, K₁.singleton_mem v₁, ?_⟩⟩
      intro x hx
      rw [Finset.mem_singleton.mp hx]
      exact Finset.mem_union_left _ (Finset.mem_map.mpr ⟨v₁, Finset.mem_singleton_self _, rfl⟩)
    · refine ⟨Finset.singleton_nonempty _, Or.inl ⟨{v₂}, K₂.singleton_mem v₂, ?_⟩⟩
      simp

private theorem isLocallyFinite_mappingCylinderComplex {V₁ V₂ : Type u}
    [DecidableEq V₁] [DecidableEq V₂]
    {K₁ : AbstractSimplicialComplex V₁} {K₂ : AbstractSimplicialComplex V₂}
    (hK₁ : K₁.IsLocallyFinite) (hK₂ : K₂.IsLocallyFinite)
    (φ : PreAbstractSimplicialComplex.SimplicialMap
      K₁.toPreAbstractSimplicialComplex K₂.toPreAbstractSimplicialComplex)
    (hφ : IsProperVertexMap φ) :
    (mappingCylinderComplex φ).IsLocallyFinite := by
  have hCylFin : ∀ s₁ : Finset V₁,
      ((s₁.map ⟨Sum.inl, Sum.inl_injective⟩ ∪
        (s₁.image φ).map ⟨Sum.inr, Sum.inr_injective⟩).powerset : Set (Finset (V₁ ⊕ V₂))).Finite :=
    fun _ ↦ Finset.finite_toSet _
  rintro (v₁ | v₂)
  · refine ((hK₁ v₁).biUnion fun s₁ _ ↦ hCylFin s₁).subset ?_
    rintro s ⟨⟨-, ⟨s₂, -, rfl⟩ | ⟨s₁, hs₁, hsub⟩⟩, hmem⟩
    · simp at hmem
    · have hv₁ : v₁ ∈ s₁ := by
        rcases Finset.mem_union.mp (hsub hmem) with h1 | h2
        · simpa using h1
        · simp at h2
      exact Set.mem_biUnion ⟨hs₁, hv₁⟩ (Finset.mem_coe.mpr (Finset.mem_powerset.mpr hsub))
  · have hA := (hK₂ v₂).image (Finset.map ⟨(Sum.inr : V₂ → V₁ ⊕ V₂), Sum.inr_injective⟩)
    have hB := (hφ v₂).biUnion fun v₁ _ ↦ hK₁ v₁
    refine (hA.union (hB.biUnion fun s₁ _ ↦ hCylFin s₁)).subset ?_
    rintro s ⟨⟨-, ⟨s₂, hs₂, rfl⟩ | ⟨s₁, hs₁, hsub⟩⟩, hmem⟩
    · left
      exact ⟨s₂, ⟨hs₂, by simpa using hmem⟩, rfl⟩
    · right
      have hv₂ : v₂ ∈ s₁.image φ := by
        rcases Finset.mem_union.mp (hsub hmem) with h1 | h2
        · simp at h1
        · simpa using h2
      obtain ⟨v₁, hv₁s, hfv₁⟩ := Finset.mem_image.mp hv₂
      exact Set.mem_biUnion (Set.mem_biUnion (Set.mem_preimage.mpr (Set.mem_singleton_iff.mpr hfv₁))
        ⟨hs₁, hv₁s⟩) (Finset.mem_coe.mpr (Finset.mem_powerset.mpr hsub))

private theorem isRegularVertexMap_mappingCylinderComplex {X : Type w} [PseudoMetricSpace X]
    {V₁ V₂ : Type u} [DecidableEq V₁] [DecidableEq V₂]
    {K₁ : AbstractSimplicialComplex V₁} {K₂ : AbstractSimplicialComplex V₂}
    (φ : PreAbstractSimplicialComplex.SimplicialMap
      K₁.toPreAbstractSimplicialComplex K₂.toPreAbstractSimplicialComplex)
    (hφ : IsProperVertexMap φ) {g : V₂ → X} (hg : K₂.IsRegularVertexMap g) :
    (mappingCylinderComplex φ).IsRegularVertexMap (Sum.elim (g ∘ φ) g) := by
  classical
  intro ε hε
  let Bad₂ : Set (Finset V₂) :=
    {t ∈ K₂.faces | ¬ ∀ u ∈ t, ∀ v ∈ t, dist (g u) (g v) < ε}
  have hBad₂ : Bad₂.Finite := hg ε hε
  have hV₁ : (φ ⁻¹' ⋃ t ∈ Bad₂, (t : Set V₂)).Finite :=
    hφ.preimage_finite (hBad₂.biUnion fun t _ ↦ t.finite_toSet)
  let Bad₁ : Set (Finset V₁) := hV₁.toFinset.powerset
  have hBad₁ : Bad₁.Finite := Finset.finite_toSet _
  refine ((hBad₂.image (Finset.map ⟨Sum.inr, Sum.inr_injective⟩)).union
    (hBad₁.biUnion fun s₁ _ ↦
      (s₁.map ⟨Sum.inl, Sum.inl_injective⟩ ∪
        (s₁.image φ).map ⟨Sum.inr, Sum.inr_injective⟩).powerset.finite_toSet)).subset ?_
  rintro s ⟨⟨-, ⟨s₂, hs₂, rfl⟩ | ⟨s₁, hs₁, hsub⟩⟩, hbad⟩
  · left
    refine ⟨s₂, ⟨hs₂, fun hgood ↦ hbad fun x hx y hy ↦ ?_⟩, rfl⟩
    obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp hx
    obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp hy
    exact hgood u hu v hv
  · right
    have hs₂ : s₁.image φ ∈ Bad₂ := by
      refine ⟨φ.map_face hs₁, fun hgood ↦ hbad fun x hx y hy ↦ ?_⟩
      have hval : ∀ z ∈ s, ∃ w ∈ s₁.image φ, Sum.elim (g ∘ φ) g z = g w := fun z hz ↦ by
        rcases Finset.mem_union.mp (hsub hz) with h1 | h2
        · obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp h1
          exact ⟨φ u, Finset.mem_image_of_mem φ hu, rfl⟩
        · obtain ⟨w, hw, rfl⟩ := Finset.mem_map.mp h2
          exact ⟨w, hw, rfl⟩
      obtain ⟨wx, hwx, hgx⟩ := hval x hx
      obtain ⟨wy, hwy, hgy⟩ := hval y hy
      rw [hgx, hgy]
      exact hgood wx hwx wy hwy
    have hs₁Bad : s₁ ∈ Bad₁ := by
      rw [Finset.mem_coe, Finset.mem_powerset]
      intro v hv
      exact hV₁.mem_toFinset.mpr (Set.mem_biUnion hs₂ (Finset.mem_image_of_mem φ hv))
    exact Set.mem_biUnion hs₁Bad (Finset.mem_coe.mpr (Finset.mem_powerset.mpr hsub))

/-- Pushing a locally finite cycle forward along a proper simplicial map `φ : K₁ → K₂` preserves
its regular homology class. -/
theorem RegularCycle.isRegularlyHomologous_of_properMap
    {X : Type w} [PseudoMetricSpace X] {R : Type v} [Ring R] {m : ℕ}
    {V₁ V₂ : Type u} [LinearOrder V₁] [LinearOrder V₂]
    {K₁ : AbstractSimplicialComplex V₁} {K₂ : AbstractSimplicialComplex V₂}
    (hK₁ : K₁.IsLocallyFinite) (hK₂ : K₂.IsLocallyFinite)
    (φ : PreAbstractSimplicialComplex.SimplicialMap
      K₁.toPreAbstractSimplicialComplex K₂.toPreAbstractSimplicialComplex)
    (hφ : IsProperVertexMap φ) {g : V₂ → X} (hg : K₂.IsRegularVertexMap g)
    (z : K₁.LocallyFiniteChain R (m + 1)) (hz : locallyFiniteBoundary hK₁ R m z = 0) :
    ({ V := V₁, K := K₁, locallyFinite := hK₁, f := g ∘ φ,
       regular := isRegularVertexMap_comp_of_isProperVertexMap φ hφ hg, chain := z,
       isCycle := hz } : RegularCycle.{u, v, w} X R (m + 1)).IsRegularlyHomologous
    ({ V := V₂, K := K₂, locallyFinite := hK₂, f := g, regular := hg,
       chain := LocallyFiniteChain.properMap φ hφ R (m + 1) z,
       isCycle := by
         change locallyFiniteBoundary hK₂ R m
           (LocallyFiniteChain.properMap φ hφ R (m + 1) z) = 0
         rw [locallyFiniteBoundary_properMap hK₁ hK₂ φ hφ R m z, hz, map_zero] } :
      RegularCycle.{u, v, w} X R (m + 1)) := by
  let M : AbstractSimplicialComplex (V₁ ⊕ V₂) := mappingCylinderComplex φ
  have hM : M.IsLocallyFinite := isLocallyFinite_mappingCylinderComplex hK₁ hK₂ φ hφ
  have hgM : M.IsRegularVertexMap (Sum.elim (g ∘ φ) g) :=
    isRegularVertexMap_mappingCylinderComplex φ hφ hg
  have hMap₁ : ∀ s ∈ K₁.faces, Finset.map ⟨Sum.inl, Sum.inl_injective⟩ s ∈ M.faces := fun s hs ↦
    ⟨(K₁.isRelLowerSet_faces hs).1.map, Or.inr ⟨s, hs, Finset.subset_union_left⟩⟩
  have hMap₂ : ∀ s ∈ K₂.faces, Finset.map ⟨Sum.inr, Sum.inr_injective⟩ s ∈ M.faces := fun s hs ↦
    ⟨(K₂.isRelLowerSet_faces hs).1.map, Or.inl ⟨s, hs, rfl⟩⟩
  have hcontig : ∀ s ∈ K₁.faces, ∀ [DecidableEq (V₁ ⊕ V₂)],
      Finset.map ⟨Sum.inl, Sum.inl_injective⟩ s ∪
        Finset.map ⟨Sum.inr, Sum.inr_injective⟩ (s.image φ) ∈ M.faces := fun s hs dW ↦ by
    refine ⟨(K₁.isRelLowerSet_faces hs).1.map.mono Finset.subset_union_left,
      Or.inr ⟨s, hs, fun x hx ↦ ?_⟩⟩
    exact (@Finset.mem_union _ instDecidableEqSum _ _ _).mpr ((@Finset.mem_union _ dW _ _ _).mp hx)
  obtain ⟨w, hw⟩ := exists_boundary_eq_pushforward_sub_properMap hK₁ hM φ hφ
    Sum.inl_injective hMap₁ Sum.inr_injective hMap₂ hcontig z hz
  exact ⟨V₁ ⊕ V₂, M, hM, Sum.elim (g ∘ φ) g, hgM,
    Sum.inl, Sum.inl_injective, hMap₁, Sum.inr, Sum.inr_injective, hMap₂, w,
    fun _ ↦ rfl, fun _ ↦ rfl, hw⟩

end ProperMappingCylinder

/-! ### 4. Non-constant connected-component restriction -/

section NonConstRestriction

/-- Two vertices `u, v` of `K` are **simplicially adjacent** if they lie in a common face of `K`. -/
@[expose]
def simplicialAdj {V : Type u} (K : AbstractSimplicialComplex V) (u v : V) : Prop :=
  ∃ s ∈ K.faces, u ∈ s ∧ v ∈ s

/-- Definitional unfolding of `simplicialAdj`. -/
theorem simplicialAdj_def {V : Type u} (K : AbstractSimplicialComplex V) (u v : V) :
    simplicialAdj K u v = ∃ s ∈ K.faces, u ∈ s ∧ v ∈ s := rfl

/-- Characterization of `simplicialAdj`. -/
theorem simplicialAdj_iff {V : Type u} {K : AbstractSimplicialComplex V} {u v : V} :
    simplicialAdj K u v ↔ ∃ s ∈ K.faces, u ∈ s ∧ v ∈ s := Iff.rfl

/-- Simplicial adjacency is symmetric. -/
theorem simplicialAdj_symm {V : Type u} {K : AbstractSimplicialComplex V} {u v : V}
    (h : simplicialAdj K u v) : simplicialAdj K v u := by
  obtain ⟨s, hs, hu, hv⟩ := h
  exact ⟨s, hs, hv, hu⟩

/-- Two vertices belong to the same simplicial connected component of `K` if they are joined by a
finite chain of simplicially adjacent vertices. -/
@[expose]
def sameSimplicialComponent {V : Type u} (K : AbstractSimplicialComplex V) : V → V → Prop :=
  Relation.ReflTransGen (simplicialAdj K)

/-- Definitional unfolding of `sameSimplicialComponent`. -/
theorem sameSimplicialComponent_def {V : Type u} (K : AbstractSimplicialComplex V) :
    sameSimplicialComponent K = Relation.ReflTransGen (simplicialAdj K) := rfl

/-- Belonging to the same simplicial component is symmetric. -/
theorem sameSimplicialComponent_symm {V : Type u} {K : AbstractSimplicialComplex V} {u v : V}
    (h : sameSimplicialComponent K u v) : sameSimplicialComponent K v u := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hbc ih => exact Relation.ReflTransGen.head (simplicialAdj_symm hbc) ih

/-- Predicate selecting vertices whose connected component in `K` contains a non-constant edge
under `f`. -/
@[expose]
def nonConstComponentPred {X : Type w} {V : Type u}
    (K : AbstractSimplicialComplex V) (f : V → X) (v : V) : Prop :=
  ∃ u w : V, sameSimplicialComponent K v u ∧ simplicialAdj K u w ∧ f u ≠ f w

/-- Definitional unfolding of `nonConstComponentPred`. -/
theorem nonConstComponentPred_def {X : Type w} {V : Type u}
    (K : AbstractSimplicialComplex V) (f : V → X) (v : V) :
    nonConstComponentPred K f v =
      ∃ u w : V, sameSimplicialComponent K v u ∧ simplicialAdj K u w ∧ f u ≠ f w := rfl

/-- `nonConstComponentPred K f` is invariant along simplicial adjacency. -/
theorem nonConstComponentPred_iff_of_simplicialAdj {X : Type w} {V : Type u}
    {K : AbstractSimplicialComplex V} {f : V → X} {u v : V} (h : simplicialAdj K u v) :
    nonConstComponentPred K f u ↔ nonConstComponentPred K f v := by
  constructor
  · rintro ⟨a, b, hua, hab, hne⟩
    exact ⟨a, b, Relation.ReflTransGen.head (simplicialAdj_symm h) hua, hab, hne⟩
  · rintro ⟨a, b, hva, hab, hne⟩
    exact ⟨a, b, Relation.ReflTransGen.head h hva, hab, hne⟩

/-- The induced subcomplex of `K` on the subtype `{v : V // P v}`. -/
def inducedSubcomplex {V : Type u} (K : AbstractSimplicialComplex V) (P : V → Prop) :
    AbstractSimplicialComplex {v : V // P v} where
  faces := {s | s.map ⟨Subtype.val, Subtype.val_injective⟩ ∈ K.faces}
  isRelLowerSet_faces := by
    intro s hs
    refine ⟨?_, fun t hts htne ↦
      (K.isRelLowerSet_faces hs).2 (Finset.map_subset_map.mpr hts) htne.map⟩
    obtain ⟨x, hx⟩ := (K.isRelLowerSet_faces hs).1
    obtain ⟨v, hv, -⟩ := Finset.mem_map.mp hx
    exact ⟨v, hv⟩
  singleton_mem := fun v ↦ by
    change ({v} : Finset {v : V // P v}).map ⟨Subtype.val, Subtype.val_injective⟩ ∈ K.faces
    simpa using K.singleton_mem v.1

/-- Membership in the faces of `inducedSubcomplex K P`. -/
@[simp, grind =]
theorem mem_inducedSubcomplex_faces {V : Type u} (K : AbstractSimplicialComplex V) (P : V → Prop)
    (s : Finset {v : V // P v}) :
    s ∈ (inducedSubcomplex K P).faces ↔
      s.map ⟨Subtype.val, Subtype.val_injective⟩ ∈ K.faces := Iff.rfl

/-- Every induced subcomplex of a locally finite complex is locally finite. -/
theorem isLocallyFinite_inducedSubcomplex {V : Type u} {K : AbstractSimplicialComplex V}
    (hK : K.IsLocallyFinite) (P : V → Prop) : (inducedSubcomplex K P).IsLocallyFinite := fun v ↦ by
  refine ((hK v.1).preimage
    (Finset.map_injective ⟨Subtype.val, Subtype.val_injective⟩).injOn).subset ?_
  rintro s ⟨hs, hv⟩
  exact ⟨hs, Finset.mem_map.mpr ⟨v, hv, rfl⟩⟩

/-- Restricting a regular vertex map to an induced subcomplex preserves regularity. -/
theorem isRegularVertexMap_inducedSubcomplex {X : Type w} [PseudoMetricSpace X] {V : Type u}
    {K : AbstractSimplicialComplex V} {f : V → X} (hf : K.IsRegularVertexMap f) (P : V → Prop) :
    (inducedSubcomplex K P).IsRegularVertexMap (f ∘ Subtype.val) := fun ε hε ↦ by
  refine ((hf ε hε).preimage
    (Finset.map_injective ⟨Subtype.val, Subtype.val_injective⟩).injOn).subset ?_
  rintro s ⟨hs, hbad⟩
  refine ⟨hs, fun hgood ↦ hbad fun u hu v hv ↦ ?_⟩
  exact hgood u.1 (Finset.mem_map.mpr ⟨u, hu, rfl⟩) v.1 (Finset.mem_map.mpr ⟨v, hv, rfl⟩)

/-- On a metric space, the non-constant connected components of a locally finite regular complex
have countably many vertices. -/
theorem countable_nonConstComponent {X : Type w} [MetricSpace X] {V : Type u}
    {K : AbstractSimplicialComplex V} (hK : K.IsLocallyFinite)
    {f : V → X} (hf : K.IsRegularVertexMap f) :
    Countable {v : V // nonConstComponentPred K f v} := by
  have hcomp_cnt : ∀ u : V, {v : V | sameSimplicialComponent K u v}.Countable := by
    intro u
    let ball : ℕ → Set V := Nat.rec {u} fun _ prev ↦
      prev ∪ ⋃ x ∈ prev, {y : V | simplicialAdj K x y}
    have hadj_fin : ∀ x : V, {y : V | simplicialAdj K x y}.Finite := fun x ↦ by
      refine ((hK x).biUnion fun s _ ↦ s.finite_toSet).subset ?_
      rintro y ⟨s, hs, hx, hy⟩
      exact Set.mem_biUnion ⟨hs, hx⟩ hy
    have hball_fin : ∀ n : ℕ, (ball n).Finite := fun n ↦ by
      induction n with
      | zero => exact Set.finite_singleton u
      | succ n ih => exact ih.union (ih.biUnion fun x _ ↦ hadj_fin x)
    refine (Set.countable_iUnion fun n ↦ (hball_fin n).countable).mono ?_
    intro v hv
    induction hv with
    | refl => exact Set.mem_iUnion.mpr ⟨0, rfl⟩
    | tail _ hbc ih =>
      obtain ⟨n, hn⟩ := Set.mem_iUnion.mp ih
      exact Set.mem_iUnion.mpr ⟨n + 1, Or.inr (Set.mem_biUnion hn hbc)⟩
  let U : Set V := {u : V | ∃ w : V, simplicialAdj K u w ∧ f u ≠ f w}
  have hU_cnt : U.Countable := by
    let Un : ℕ → Set V := fun n ↦
      ⋃ s ∈ {s ∈ K.faces | ¬ ∀ a ∈ s, ∀ b ∈ s, dist (f a) (f b) < (1 : ℝ) / (n + 1)},
        (s : Set V)
    have hUn_fin : ∀ n : ℕ, (Un n).Finite := fun n ↦
      (hf ((1 : ℝ) / (n + 1)) (by positivity)).biUnion fun s _ ↦ s.finite_toSet
    refine (Set.countable_iUnion fun n ↦ (hUn_fin n).countable).mono ?_
    rintro u ⟨w, ⟨s, hs, hu, hw⟩, hne⟩
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (dist_pos.mpr hne)
    refine Set.mem_iUnion.mpr ⟨n, Set.mem_biUnion ⟨hs, fun hgood ↦ ?_⟩ hu⟩
    linarith [hgood u hu w hw]
  have hsub : {v : V | nonConstComponentPred K f v} ⊆
      ⋃ u ∈ U, {v : V | sameSimplicialComponent K u v} := by
    rintro v ⟨u, w, hvu, huw, hne⟩
    exact Set.mem_biUnion ⟨w, huw, hne⟩ (sameSimplicialComponent_symm hvu)
  exact ((hU_cnt.biUnion fun u _ ↦ hcomp_cnt u).mono hsub).to_subtype

private theorem mapInjective_isOpposite {V₁ V₂ : Type u}
    {K₁ : AbstractSimplicialComplex V₁} {K₂ : AbstractSimplicialComplex V₂}
    {f : V₁ → V₂} (hf : Function.Injective f)
    (hMap : ∀ s ∈ K₁.faces, Finset.map ⟨f, hf⟩ s ∈ K₂.faces) {p : ℕ}
    {σ σ' : K₁.OrientedSimplex p} (h : σ.IsOpposite σ') :
    (OrientedSimplex.mapInjective (K₁ := K₁) (K₂ := K₂) hf hMap σ).IsOpposite
      (OrientedSimplex.mapInjective (K₁ := K₁) (K₂ := K₂) hf hMap σ') := by
  rw [OrientedSimplex.isOpposite_iff]
  refine ⟨RealizationCell.ext ?_, fun heq ↦ h.2 ?_⟩
  · rw [mapInjective_face_val, mapInjective_face_val, h.1]
  · obtain ⟨o₁, ho₁⟩ := σ.exists_ofOrdering
    obtain ⟨o₂, ho₂⟩ := σ'.exists_ofOrdering
    rw [← ho₁, ← ho₂, ofOrdering_eq_ofMap, ofOrdering_eq_ofMap] at heq ⊢
    rw [mapInjective_ofMap, mapInjective_ofMap, OrientedSimplex.ofMap_eq_ofMap_iff] at heq
    obtain ⟨π, hπ, hcomp⟩ := heq
    rw [OrientedSimplex.ofMap_eq_ofMap_iff]
    exact ⟨π, hπ, funext fun i ↦ hf (congrFun hcomp i)⟩

/-- Restricting a locally finite chain on `K` to an induced subcomplex `inducedSubcomplex K P`. -/
noncomputable def restrictChain {V : Type u} {K : AbstractSimplicialComplex V} {P : V → Prop}
    (R : Type v) [Ring R] (p : ℕ) :
    K.LocallyFiniteChain R p →ₗ[R] (inducedSubcomplex K P).LocallyFiniteChain R p where
  toFun c :=
    { toFun := fun σ ↦
        c (OrientedSimplex.mapInjective (K₁ := inducedSubcomplex K P) (K₂ := K)
          Subtype.val_injective (fun s hs ↦ (mem_inducedSubcomplex_faces K P s).mp hs) σ)
      map_opposite' := fun h ↦ c.map_opposite (mapInjective_isOpposite Subtype.val_injective _ h) }
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Evaluating `restrictChain` on an oriented simplex of the induced subcomplex. -/
@[simp]
theorem restrictChain_apply {V : Type u} {K : AbstractSimplicialComplex V} {P : V → Prop}
    (R : Type v) [Ring R] (p : ℕ) (c : K.LocallyFiniteChain R p)
    (σ : (inducedSubcomplex K P).OrientedSimplex p) :
    restrictChain R p c σ =
      c (OrientedSimplex.mapInjective (K₁ := inducedSubcomplex K P) (K₂ := K)
        Subtype.val_injective (fun s hs ↦ (mem_inducedSubcomplex_faces K P s).mp hs) σ) := by
  rfl

/-- If `P` is a union of connected components of `K`, then `restrictChain` commutes with
`locallyFiniteBoundary`. -/
theorem locallyFiniteBoundary_restrictChain {V : Type u} {K : AbstractSimplicialComplex V}
    (hK : K.IsLocallyFinite) {P : V → Prop}
    (hP : ∀ u v, simplicialAdj K u v → (P u ↔ P v))
    (R : Type v) [Ring R] (p : ℕ) (c : K.LocallyFiniteChain R (p + 1)) :
    locallyFiniteBoundary (isLocallyFinite_inducedSubcomplex hK P) R p
      (restrictChain R (p + 1) c) =
    restrictChain R p (locallyFiniteBoundary hK R p c) := by
  let KP := inducedSubcomplex K P
  have hKP : KP.IsLocallyFinite := isLocallyFinite_inducedSubcomplex hK P
  have hMap : ∀ s ∈ KP.faces, Finset.map ⟨Subtype.val, Subtype.val_injective⟩ s ∈ K.faces :=
    fun _ hs ↦ hs
  let cP : K.LocallyFiniteChain R (p + 1) :=
    LocallyFiniteChain.pushforward Subtype.val_injective hMap R (p + 1)
      (restrictChain R (p + 1) c)
  ext τ
  rw [restrictChain_apply]
  have h1 : locallyFiniteBoundary hKP R p (restrictChain R (p + 1) c) τ =
      locallyFiniteBoundary hK R p cP
        (OrientedSimplex.mapInjective (K₁ := KP) (K₂ := K) Subtype.val_injective hMap τ) := by
    rw [locallyFiniteBoundary_pushforward Subtype.val_injective hMap hKP hK R p,
      LocallyFiniteChain.pushforward_apply_mapInjective]
  rw [h1]
  let ω := Classical.choice (K.nonempty_orientationChoice (p + 1))
  rw [locallyFiniteBoundary_apply hK R ω cP, locallyFiniteBoundary_apply hK R ω c]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  have hsub : (OrientedSimplex.mapInjective (K₁ := KP) (K₂ := K)
      Subtype.val_injective hMap τ).face.1.1 ⊆ s.1.1 :=
    (hK.finite_coboundaryCells _).mem_toFinset.mp hs
  obtain ⟨v₀, hv₀⟩ := (KP.isRelLowerSet_faces τ.face.1.2).1
  have hv₀s : v₀.1 ∈ s.1.1 := hsub (by
    rw [mapInjective_face_val]
    exact Finset.mem_map.mpr ⟨v₀, hv₀, rfl⟩)
  have hPs : ∀ x ∈ s.1.1, P x := fun x hx ↦
    (hP v₀.1 x ⟨s.1.1, s.1.2, hv₀s, hx⟩).mp v₀.2
  obtain ⟨o, ho⟩ := (⟨s, ω s⟩ : K.OrientedSimplex (p + 1)).exists_ofOrdering
  let g : Fin (p + 2) ↪ {v : V // P v} :=
    ⟨fun i ↦ ⟨(o i).1, hPs (o i).1 (o i).2⟩,
     fun _ _ h ↦ o.injective (Subtype.ext (congrArg (Subtype.val : {v : V // P v} → V) h))⟩
  have hgmem : Finset.univ.map g ∈ KP := by
    change (Finset.univ.map g).map ⟨Subtype.val, Subtype.val_injective⟩ ∈ K.faces
    rw [Finset.map_map]
    have heq : Finset.univ.map (g.trans ⟨Subtype.val, Subtype.val_injective⟩) = s.1.1 := by
      have : g.trans ⟨Subtype.val, Subtype.val_injective⟩ = embOfOrdering o := rfl
      rw [this, univ_map_embOfOrdering]
    rw [heq]; exact s.1.2
  let σ' : KP.OrientedSimplex (p + 1) := OrientedSimplex.ofMap KP g hgmem
  have hσ' : OrientedSimplex.mapInjective (K₁ := KP) (K₂ := K) Subtype.val_injective hMap σ' =
      ⟨s, ω s⟩ := by
    rw [← ho, ofOrdering_eq_ofMap, mapInjective_ofMap, OrientedSimplex.ofMap_eq_ofMap_iff]
    exact ⟨1, Subgroup.one_mem _, rfl⟩
  rw [← hσ', LocallyFiniteChain.pushforward_apply_mapInjective, restrictChain_apply]

/-- Restriction of a regular `(m + 1)`-cycle to the induced subcomplex of connected components on
which its vertex map is non-constant. -/
@[expose]
noncomputable def RegularCycle.restrictNonConst {X : Type w} [MetricSpace X]
    {R : Type v} [Ring R] {m : ℕ} (C : RegularCycle.{u, v, w} X R (m + 1)) :
    RegularCycle.{u, v, w} X R (m + 1) where
  V := {v : C.V // nonConstComponentPred C.K C.f v}
  K := inducedSubcomplex C.K (nonConstComponentPred C.K C.f)
  locallyFinite := isLocallyFinite_inducedSubcomplex C.locallyFinite _
  f := C.f ∘ Subtype.val
  regular := isRegularVertexMap_inducedSubcomplex C.regular _
  chain := restrictChain R (m + 1) C.chain
  isCycle := by
    change locallyFiniteBoundary _ R m (restrictChain R (m + 1) C.chain) = 0
    rw [locallyFiniteBoundary_restrictChain C.locallyFinite
      (fun _ _ h ↦ nonConstComponentPred_iff_of_simplicialAdj h) R m C.chain]
    have hc : locallyFiniteBoundary C.locallyFinite R m C.chain = 0 := C.isCycle
    rw [hc, map_zero]

private def natCylinderComplex {V : Type u} [DecidableEq V] (K : AbstractSimplicialComplex V) :
    AbstractSimplicialComplex (V × ℕ) where
  faces := {s : Finset (V × ℕ) |
    s.Nonempty ∧ s.image Prod.fst ∈ K.faces ∧ ∃ n : ℕ, ∀ p ∈ s, p.2 = n ∨ p.2 = n + 1}
  isRelLowerSet_faces := by
    rintro s ⟨-, hsK, n, hn⟩
    refine ⟨(K.isRelLowerSet_faces hsK).1.of_image, fun t hts htne ↦ ⟨htne, ?_, n, ?_⟩⟩
    · exact (K.isRelLowerSet_faces hsK).2 (Finset.image_subset_image hts) (htne.image Prod.fst)
    · exact fun p hp ↦ hn p (hts hp)
  singleton_mem := fun ⟨v, n⟩ ↦
    ⟨Finset.singleton_nonempty _, by simpa using K.singleton_mem v, n, by simp⟩

private theorem isLocallyFinite_natCylinderComplex {V : Type u} [DecidableEq V]
    {K : AbstractSimplicialComplex V} (hK : K.IsLocallyFinite) :
    (natCylinderComplex K).IsLocallyFinite := fun ⟨v, k⟩ ↦ by
  classical
  let Nset : Finset ℕ := {k - 1, k, k + 1}
  refine ((hK v).biUnion fun t _ ↦ (t ×ˢ Nset).powerset.finite_toSet).subset ?_
  rintro s ⟨⟨-, hsK, n, hn⟩, hvk⟩
  refine Set.mem_biUnion ⟨hsK, Finset.mem_image.mpr ⟨(v, k), hvk, rfl⟩⟩ ?_
  rw [Finset.mem_coe, Finset.mem_powerset]
  intro p hp
  refine Finset.mem_product.mpr ⟨Finset.mem_image.mpr ⟨p, hp, rfl⟩, ?_⟩
  have hk := hn (v, k) hvk
  have hp2 := hn p hp
  simp only [Nset, Finset.mem_insert, Finset.mem_singleton]
  omega

/-- On a metric space, every regular `(m + 1)`-cycle is regularly homologous to its restriction
`RegularCycle.restrictNonConst C` to non-constant connected components. -/
theorem RegularCycle.isRegularlyHomologous_restrictNonConst {X : Type w} [MetricSpace X]
    {R : Type v} [Ring R] {m : ℕ} (C : RegularCycle.{u, v, w} X R (m + 1)) :
    C.IsRegularlyHomologous (RegularCycle.restrictNonConst C) := by
  classical
  let P : C.V → Prop := nonConstComponentPred C.K C.f
  have hPadj : ∀ u v, simplicialAdj C.K u v → (P u ↔ P v) :=
    fun _ _ h ↦ nonConstComponentPred_iff_of_simplicialAdj h
  let V₀ := {v : C.V // P v}
  let Vc := {v : C.V // ¬ P v}
  let K₀ := inducedSubcomplex C.K P
  let Kc := inducedSubcomplex C.K (fun v ↦ ¬ P v)
  have hK₀ : K₀.IsLocallyFinite := isLocallyFinite_inducedSubcomplex C.locallyFinite P
  have hKc : Kc.IsLocallyFinite := isLocallyFinite_inducedSubcomplex C.locallyFinite _
  let Cyl : AbstractSimplicialComplex (Vc × ℕ) := natCylinderComplex Kc
  have hCyl : Cyl.IsLocallyFinite := isLocallyFinite_natCylinderComplex hKc
  have hregCyl : Cyl.IsRegularVertexMap (fun p : Vc × ℕ ↦ C.f p.1.1) := by
    intro ε hε
    refine Set.finite_empty.subset ?_
    rintro s ⟨⟨-, hsKc, -, -⟩, hbad⟩
    apply hbad
    intro p hp q hq
    have hp1 : p.1.1 ∈ (s.image Prod.fst).map ⟨Subtype.val, Subtype.val_injective⟩ :=
      Finset.mem_map.mpr ⟨p.1, Finset.mem_image.mpr ⟨p, hp, rfl⟩, rfl⟩
    have hq1 : q.1.1 ∈ (s.image Prod.fst).map ⟨Subtype.val, Subtype.val_injective⟩ :=
      Finset.mem_map.mpr ⟨q.1, Finset.mem_image.mpr ⟨q, hq, rfl⟩, rfl⟩
    have heq : C.f p.1.1 = C.f q.1.1 := by
      by_contra hne
      exact p.1.2 ⟨p.1.1, q.1.1, Relation.ReflTransGen.refl, ⟨_, hsKc, hp1, hq1⟩, hne⟩
    dsimp only
    rw [heq, dist_self]; exact hε
  let W := V₀ ⊕ (Vc × ℕ)
  let B := disjointUnionComplex K₀ Cyl
  have hB : B.IsLocallyFinite := isLocallyFinite_disjointUnionComplex hK₀ hCyl
  let g : W → X := Sum.elim (C.f ∘ Subtype.val) (fun p ↦ C.f p.1.1)
  have hg : B.IsRegularVertexMap g :=
    isRegularVertexMap_disjointUnionComplex (isRegularVertexMap_inducedSubcomplex C.regular P)
      hregCyl
  let ι₁ : C.V → W := fun v ↦
    if hv : P v then Sum.inl ⟨v, hv⟩ else Sum.inr (⟨v, hv⟩, 0)
  have hι₁ : Function.Injective ι₁ := by
    intro u v h
    by_cases hu : P u <;> by_cases hv : P v <;> simp only [ι₁, hu, hv, ↓reduceDIte] at h
    · exact congrArg (Subtype.val : V₀ → C.V) (Sum.inl.inj h)
    · cases h
    · cases h
    · exact congrArg (fun p : Vc × ℕ ↦ p.1.1) (Sum.inr.inj h)
  have hMap₁ : ∀ s ∈ C.K.faces, Finset.map ⟨ι₁, hι₁⟩ s ∈ B.faces := by
    intro s hs
    obtain ⟨v₀, hv₀⟩ := (C.K.isRelLowerSet_faces hs).1
    by_cases hPv₀ : P v₀
    · have hPall : ∀ v ∈ s, P v := fun v hv ↦ (hPadj v₀ v ⟨s, hs, hv₀, hv⟩).mp hPv₀
      let s₀ : Finset V₀ := s.attach.map
        ⟨fun x ↦ ⟨x.1, hPall x.1 x.2⟩,
         fun ⟨a, _⟩ ⟨b, _⟩ h ↦ Subtype.ext (by simpa using congrArg Subtype.val h)⟩
      have hs₀mem : s₀ ∈ K₀.faces := by
        change s₀.map ⟨Subtype.val, Subtype.val_injective⟩ ∈ C.K.faces
        have heq : s₀.map ⟨Subtype.val, Subtype.val_injective⟩ = s := by
          ext x
          constructor
          · intro hx
            obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hx
            obtain ⟨⟨a, ha⟩, -, rfl⟩ := Finset.mem_map.mp hy
            exact ha
          · intro hx
            exact Finset.mem_map.mpr
              ⟨⟨x, hPall x hx⟩, Finset.mem_map.mpr ⟨⟨x, hx⟩, Finset.mem_attach _ _, rfl⟩, rfl⟩
        rw [heq]; exact hs
      left
      refine ⟨s₀, hs₀mem, ?_⟩
      ext x
      constructor
      · intro hx
        obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hx
        obtain ⟨⟨a, ha⟩, -, rfl⟩ := Finset.mem_map.mp hy
        exact Finset.mem_map.mpr ⟨a, ha, by
          change ι₁ a = Sum.inl ⟨a, hPall a ha⟩; exact dite_eq_left (hPall a ha)⟩
      · intro hx
        obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hx
        exact Finset.mem_map.mpr ⟨⟨a, hPall a ha⟩,
          Finset.mem_map.mpr ⟨⟨a, ha⟩, Finset.mem_attach _ _, rfl⟩, by
          change Sum.inl ⟨a, hPall a ha⟩ = ι₁ a; symm; exact dite_eq_left (hPall a ha)⟩
    · have hPall : ∀ v ∈ s, ¬ P v := fun v hv ↦ mt (hPadj v₀ v ⟨s, hs, hv₀, hv⟩).mpr hPv₀
      let sc : Finset Vc := s.attach.map
        ⟨fun x ↦ ⟨x.1, hPall x.1 x.2⟩,
         fun ⟨a, _⟩ ⟨b, _⟩ h ↦ Subtype.ext (by simpa using congrArg Subtype.val h)⟩
      have hscmem : sc ∈ Kc.faces := by
        change sc.map ⟨Subtype.val, Subtype.val_injective⟩ ∈ C.K.faces
        have heq : sc.map ⟨Subtype.val, Subtype.val_injective⟩ = s := by
          ext x
          constructor
          · intro hx
            obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hx
            obtain ⟨⟨a, ha⟩, -, rfl⟩ := Finset.mem_map.mp hy
            exact ha
          · intro hx
            exact Finset.mem_map.mpr
              ⟨⟨x, hPall x hx⟩, Finset.mem_map.mpr ⟨⟨x, hx⟩, Finset.mem_attach _ _, rfl⟩, rfl⟩
        rw [heq]; exact hs
      let sc0 : Finset (Vc × ℕ) := sc.map ⟨fun v ↦ (v, 0), fun _ _ h ↦ (Prod.mk.inj h).1⟩
      have hsc0mem : sc0 ∈ Cyl.faces := by
        refine ⟨(Kc.isRelLowerSet_faces hscmem).1.map, ?_, 0, ?_⟩
        · have heq : sc0.image Prod.fst = sc := by
            ext x
            constructor
            · intro hx
              obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
              obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp hp
              exact hv
            · intro hx
              exact Finset.mem_image.mpr ⟨(x, 0), Finset.mem_map.mpr ⟨x, hx, rfl⟩, rfl⟩
          rw [heq]; exact hscmem
        · intro p hp; obtain ⟨v, _, rfl⟩ := Finset.mem_map.mp hp; exact Or.inl rfl
      right
      refine ⟨sc0, hsc0mem, ?_⟩
      ext x
      constructor
      · intro hx
        obtain ⟨p, hp, rfl⟩ := Finset.mem_map.mp hx
        obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hp
        obtain ⟨⟨a, ha⟩, -, rfl⟩ := Finset.mem_map.mp hy
        exact Finset.mem_map.mpr ⟨a, ha, by
          change ι₁ a = Sum.inr (⟨a, hPall a ha⟩, 0); exact dite_eq_right (hPall a ha)⟩
      · intro hx
        obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hx
        exact Finset.mem_map.mpr ⟨(⟨a, hPall a ha⟩, 0),
          Finset.mem_map.mpr ⟨⟨a, hPall a ha⟩,
            Finset.mem_map.mpr ⟨⟨a, ha⟩, Finset.mem_attach _ _, rfl⟩, rfl⟩, by
          change Sum.inr (⟨a, hPall a ha⟩, 0) = ι₁ a; symm; exact dite_eq_right (hPall a ha)⟩
  have hMap₂ : ∀ s ∈ K₀.faces, Finset.map ⟨Sum.inl, Sum.inl_injective⟩ s ∈ B.faces :=
    fun s hs ↦ Or.inl ⟨s, hs, rfl⟩
  have hInr : ∀ s ∈ Cyl.faces, Finset.map ⟨Sum.inr, Sum.inr_injective⟩ s ∈ B.faces :=
    fun s hs ↦ Or.inr ⟨s, hs, rfl⟩
  let f : ℕ → Vc → Vc × ℕ := fun n v ↦ (v, n)
  have hf_inj : ∀ n, Function.Injective (f n) := fun _ _ _ h ↦ (Prod.mk.inj h).1
  have hMapn : ∀ n, ∀ s ∈ Kc.faces, Finset.map ⟨f n, hf_inj n⟩ s ∈ Cyl.faces := by
    intro n s hs
    refine ⟨(Kc.isRelLowerSet_faces hs).1.map, ?_, n, ?_⟩
    · have heq : (Finset.map ⟨f n, hf_inj n⟩ s).image Prod.fst = s := by
        ext x
        constructor
        · intro hx
          obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
          obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp hp
          exact hv
        · intro hx
          exact Finset.mem_image.mpr ⟨(x, n), Finset.mem_map.mpr ⟨x, hx, rfl⟩, rfl⟩
      rw [heq]; exact hs
    · intro p hp; obtain ⟨v, _, rfl⟩ := Finset.mem_map.mp hp; exact Or.inl rfl
  have hcontig : ∀ n, ∀ s ∈ Kc.faces, ∀ [DecidableEq (Vc × ℕ)],
      Finset.map ⟨f n, hf_inj n⟩ s ∪ Finset.map ⟨f (n + 1), hf_inj (n + 1)⟩ s ∈ Cyl.faces := by
    intro n s hs _
    refine ⟨(Kc.isRelLowerSet_faces hs).1.map.mono Finset.subset_union_left, ?_, n, ?_⟩
    · have heq : (Finset.map ⟨f n, hf_inj n⟩ s ∪
          Finset.map ⟨f (n + 1), hf_inj (n + 1)⟩ s).image Prod.fst = s := by
        ext x
        constructor
        · intro hx
          obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
          rcases Finset.mem_union.mp hp with h1 | h2
          · obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp h1; exact hv
          · obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp h2; exact hv
        · intro hx
          exact Finset.mem_image.mpr
            ⟨(x, n), Finset.mem_union_left _ (Finset.mem_map.mpr ⟨x, hx, rfl⟩), rfl⟩
      rw [heq]; exact hs
    · intro p hp
      rcases Finset.mem_union.mp hp with h1 | h2
      · obtain ⟨v, _, rfl⟩ := Finset.mem_map.mp h1; exact Or.inl rfl
      · obtain ⟨v, _, rfl⟩ := Finset.mem_map.mp h2; exact Or.inr rfl
  have hfin : ∀ e : Finset (Vc × ℕ),
      {x : ℕ × Finset Vc |
        x.2 ∈ Kc.faces ∧
        (∀ v ∈ x.2, f x.1 v ∈ e ∨ f (x.1 + 1) v ∈ e) ∧
        (∃ v ∈ x.2, f x.1 v ≠ f (x.1 + 1) v ∧ f x.1 v ∈ e ∧ f (x.1 + 1) v ∈ e)}.Finite := by
    intro e
    refine ((e.image Prod.snd).finite_toSet.prod
      (e.image Prod.fst).powerset.finite_toSet).subset ?_
    rintro ⟨n, s⟩ ⟨-, hall, ⟨v, -, -, hv1, -⟩⟩
    refine ⟨Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨(v, n), hv1, rfl⟩),
      Finset.mem_coe.mpr (Finset.mem_powerset.mpr fun u hu ↦ ?_)⟩
    rcases hall u hu with h1 | h2
    · exact Finset.mem_image.mpr ⟨(u, n), h1, rfl⟩
    · exact Finset.mem_image.mpr ⟨(u, n + 1), h2, rfl⟩
  have hesc : ∀ d : Finset (Vc × ℕ), d.Nonempty → ∃ N : ℕ, ∀ n ≥ N, ∀ v : Vc, f n v ∉ d := by
    intro d _
    refine ⟨(d.image Prod.snd).sup id + 1, fun n hn v hv ↦ ?_⟩
    have hle : n ≤ (d.image Prod.snd).sup id :=
      Finset.le_sup (f := id) (Finset.mem_image.mpr ⟨(v, n), hv, rfl⟩)
    omega
  let zc : Kc.LocallyFiniteChain R (m + 1) := restrictChain R (m + 1) C.chain
  have hzc : locallyFiniteBoundary hKc R m zc = 0 := by
    rw [locallyFiniteBoundary_restrictChain C.locallyFinite
      (fun u v h ↦ not_congr (hPadj u v h)) R m C.chain]
    have hc : locallyFiniteBoundary C.locallyFinite R m C.chain = 0 := C.isCycle
    rw [hc, map_zero]
  obtain ⟨wc, hwc⟩ := exists_boundary_eq_neg_pushforward_of_escaping hKc hCyl f hf_inj
    hMapn hcontig hfin hesc zc hzc
  let w : B.LocallyFiniteChain R (m + 2) :=
    LocallyFiniteChain.pushforward Sum.inr_injective hInr R (m + 2) (-wc)
  refine ⟨W, B, hB, g, hg, ι₁, hι₁, hMap₁, Sum.inl, Sum.inl_injective, hMap₂, w,
    fun v ↦ by dsimp only [ι₁, g]; split_ifs <;> rfl, fun _ ↦ rfl, ?_⟩
  have hMapInr0 : ∀ s ∈ Kc.faces,
      Finset.map ⟨Sum.inr ∘ f 0, Sum.inr_injective.comp (hf_inj 0)⟩ s ∈ B.faces :=
    fun s hs ↦ by simpa [Finset.map_map] using hInr _ (hMapn 0 s hs)
  have hdw : locallyFiniteBoundary hB R (m + 1) w =
      LocallyFiniteChain.pushforward (Sum.inr_injective.comp (hf_inj 0)) hMapInr0 R (m + 1) zc := by
    rw [show w = _ from rfl, locallyFiniteBoundary_pushforward Sum.inr_injective hInr hCyl hB,
      map_neg, hwc, neg_neg, LocallyFiniteChain.pushforward_comp]
  rw [hdw]
  change LocallyFiniteChain.pushforward (Sum.inr_injective.comp (hf_inj 0)) hMapInr0 R (m + 1) zc =
    LocallyFiniteChain.pushforward hι₁ hMap₁ R (m + 1) C.chain -
      LocallyFiniteChain.pushforward Sum.inl_injective hMap₂ R (m + 1)
        (restrictChain R (m + 1) C.chain)
  ext τ
  rw [LocallyFiniteChain.sub_apply]
  have hMapVal₀ : ∀ s ∈ K₀.faces, Finset.map ⟨Subtype.val, Subtype.val_injective⟩ s ∈ C.K.faces :=
    fun _ hs ↦ hs
  have hMapValc : ∀ s ∈ Kc.faces, Finset.map ⟨Subtype.val, Subtype.val_injective⟩ s ∈ C.K.faces :=
    fun _ hs ↦ hs
  have hι₁_val₀ : ∀ σ₀ : K₀.OrientedSimplex (m + 1),
      OrientedSimplex.mapInjective (K₁ := C.K) (K₂ := B) hι₁ hMap₁
          (OrientedSimplex.mapInjective (K₁ := K₀) (K₂ := C.K) Subtype.val_injective hMapVal₀ σ₀) =
        OrientedSimplex.mapInjective (K₁ := K₀) (K₂ := B) Sum.inl_injective hMap₂ σ₀ := by
    intro σ₀
    obtain ⟨o, ho⟩ := σ₀.exists_ofOrdering
    rw [← ho, ofOrdering_eq_ofMap, mapInjective_ofMap, mapInjective_ofMap, mapInjective_ofMap,
      OrientedSimplex.ofMap_eq_ofMap_iff]
    refine ⟨1, Subgroup.one_mem _, funext fun i ↦ ?_⟩
    change ι₁ (o i).1.1 = Sum.inl (o i).1
    exact dite_eq_left (o i).1.2
  have hι₁_valc : ∀ σc : Kc.OrientedSimplex (m + 1),
      OrientedSimplex.mapInjective (K₁ := C.K) (K₂ := B) hι₁ hMap₁
          (OrientedSimplex.mapInjective (K₁ := Kc) (K₂ := C.K) Subtype.val_injective hMapValc σc) =
        OrientedSimplex.mapInjective (K₁ := Kc) (K₂ := B)
          (Sum.inr_injective.comp (hf_inj 0)) hMapInr0 σc := by
    intro σc
    obtain ⟨o, ho⟩ := σc.exists_ofOrdering
    rw [← ho, ofOrdering_eq_ofMap, mapInjective_ofMap, mapInjective_ofMap, mapInjective_ofMap,
      OrientedSimplex.ofMap_eq_ofMap_iff]
    refine ⟨1, Subgroup.one_mem _, funext fun i ↦ ?_⟩
    change ι₁ (o i).1.1 = Sum.inr ((o i).1, 0)
    exact dite_eq_right (o i).1.2
  rcases τ.face.1.2 with ⟨s₀, hs₀, hs₀eq⟩ | ⟨sc', hsc', hsc'eq⟩
  · obtain ⟨o, ho⟩ := τ.exists_ofOrdering
    have hex₀ : ∀ i : Fin (m + 2), ∃ x : V₀, Sum.inl x = (o i).1 := fun i ↦ by
      let y : W := (o i).1
      have hm : y ∈ τ.face.1.1 := (o i).2
      rw [← hs₀eq] at hm
      obtain ⟨x, -, hx⟩ := Finset.mem_map.mp hm
      exact ⟨x, hx⟩
    choose g₀ hg₀ using hex₀
    have hg₀_inj : Function.Injective g₀ := fun i j h ↦
      o.injective (Subtype.ext (by rw [← hg₀ i, ← hg₀ j, h]))
    have hg₀_mem : Finset.univ.map ⟨g₀, hg₀_inj⟩ ∈ K₀ := by
      have heq : (Finset.univ.map ⟨g₀, hg₀_inj⟩).map ⟨(Sum.inl : V₀ → W), Sum.inl_injective⟩ =
          s₀.map ⟨(Sum.inl : V₀ → W), Sum.inl_injective⟩ := by
        rw [hs₀eq, Finset.map_map]
        have : (⟨g₀, hg₀_inj⟩ : Fin (m + 2) ↪ V₀).trans ⟨(Sum.inl : V₀ → W), Sum.inl_injective⟩ =
            embOfOrdering o := Function.Embedding.ext hg₀
        rw [this, univ_map_embOfOrdering]
      rw [Finset.map_injective ⟨(Sum.inl : V₀ → W), Sum.inl_injective⟩ heq]; exact hs₀
    let σ₀ : K₀.OrientedSimplex (m + 1) := OrientedSimplex.ofMap K₀ ⟨g₀, hg₀_inj⟩ hg₀_mem
    have hτ : OrientedSimplex.mapInjective (K₁ := K₀) (K₂ := B) Sum.inl_injective hMap₂ σ₀ = τ := by
      rw [← ho, ofOrdering_eq_ofMap, mapInjective_ofMap, OrientedSimplex.ofMap_eq_ofMap_iff]
      exact ⟨1, Subgroup.one_mem _, funext hg₀⟩
    have hnot_inr : ¬ ∃ σc : Kc.OrientedSimplex (m + 1),
        OrientedSimplex.mapInjective (K₁ := Kc) (K₂ := B)
          (Sum.inr_injective.comp (hf_inj 0)) hMapInr0 σc = τ := by
      rintro ⟨σc, hσc⟩
      obtain ⟨v, hv⟩ := (Kc.isRelLowerSet_faces σc.face.1.2).1
      have hm : Sum.inr (f 0 v) ∈ τ.face.1.1 := by
        rw [← hσc, mapInjective_face_val]
        exact Finset.mem_map.mpr ⟨v, hv, rfl⟩
      rw [← hs₀eq] at hm
      simp at hm
    rw [LocallyFiniteChain.pushforward_apply_of_not_exists _ _ _ _ hnot_inr, ← hτ,
      LocallyFiniteChain.pushforward_apply_mapInjective, ← hι₁_val₀ σ₀,
      LocallyFiniteChain.pushforward_apply_mapInjective, restrictChain_apply, sub_self]
  · have hnot_inl : ¬ ∃ σ₀ : K₀.OrientedSimplex (m + 1),
        OrientedSimplex.mapInjective (K₁ := K₀) (K₂ := B) Sum.inl_injective hMap₂ σ₀ = τ := by
      rintro ⟨σ₀, hσ₀⟩
      obtain ⟨v, hv⟩ := (K₀.isRelLowerSet_faces σ₀.face.1.2).1
      have hm : Sum.inl v ∈ τ.face.1.1 := by
        rw [← hσ₀, mapInjective_face_val]
        exact Finset.mem_map.mpr ⟨v, hv, rfl⟩
      rw [← hsc'eq] at hm
      simp at hm
    rw [LocallyFiniteChain.pushforward_apply_of_not_exists _ _ _ _ hnot_inl, sub_zero]
    by_cases hex : ∃ σc : Kc.OrientedSimplex (m + 1),
        OrientedSimplex.mapInjective (K₁ := Kc) (K₂ := B)
          (Sum.inr_injective.comp (hf_inj 0)) hMapInr0 σc = τ
    · obtain ⟨σc, rfl⟩ := hex
      rw [LocallyFiniteChain.pushforward_apply_mapInjective, ← hι₁_valc σc,
        LocallyFiniteChain.pushforward_apply_mapInjective, restrictChain_apply]
    · have hnot₁ : ¬ ∃ σ : C.K.OrientedSimplex (m + 1),
          OrientedSimplex.mapInjective (K₁ := C.K) (K₂ := B) hι₁ hMap₁ σ = τ := by
        rintro ⟨σ, rfl⟩
        have hnotP : ∀ v ∈ σ.face.1.1, ¬ P v := fun v hv hPv ↦ by
          have hm : Sum.inl ⟨v, hPv⟩ ∈ (OrientedSimplex.mapInjective (K₁ := C.K) (K₂ := B)
              hι₁ hMap₁ σ).face.1.1 := by
            rw [mapInjective_face_val]
            exact Finset.mem_map.mpr ⟨v, hv, by simp [ι₁, hPv]⟩
          rw [← hsc'eq] at hm
          simp at hm
        obtain ⟨o, ho⟩ := σ.exists_ofOrdering
        let gc : Fin (m + 2) ↪ Vc :=
          ⟨fun i ↦ ⟨(o i).1, hnotP (o i).1 (o i).2⟩,
           fun _ _ h ↦ o.injective (Subtype.ext (congrArg (Subtype.val : Vc → C.V) h))⟩
        have hgc_mem : Finset.univ.map gc ∈ Kc := by
          change (Finset.univ.map gc).map ⟨Subtype.val, Subtype.val_injective⟩ ∈ C.K.faces
          rw [Finset.map_map]
          have : gc.trans ⟨Subtype.val, Subtype.val_injective⟩ = embOfOrdering o := rfl
          rw [this, univ_map_embOfOrdering]; exact σ.face.1.2
        refine hex ⟨OrientedSimplex.ofMap Kc gc hgc_mem, ?_⟩
        rw [← hι₁_valc, ← ho, ofOrdering_eq_ofMap, mapInjective_ofMap]
        rfl
      rw [LocallyFiniteChain.pushforward_apply_of_not_exists _ _ _ _ hex,
        LocallyFiniteChain.pushforward_apply_of_not_exists _ _ _ _ hnot₁]

end NonConstRestriction

end PaperLib.Metric
