/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.SimpleGraph.MorphismHomogeneity.Basic
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import TauCeti.Combinatorics.SimpleGraph.ExtensionProperty

import TauCeti.ModelTheory.Scott.RandomGraph

/-!
# Rusinov–Schweitzer Collapse, Complement Duality, and Rado Graph Bimorphisms

Foundational bridge between morphism-extension homogeneity classes (`MH`, `MB`, `HH`, `IA`),
complement duality, cone/co-cone properties `(△)` and `(∴)`, and bimorphisms with the Rado
graph `TauCeti.radoGraph` on `ℕ`, proved unconditionally under standard Lean axioms:

1. **Rusinov–Schweitzer collapse (`MH = HH`)**: every `MH`-homogeneous graph satisfies
   `Disjoint G.ageCones G.ageNoCones` and `IsUpperSet G.ageCones`; hence on countable vertex sets,
   `MH` and `HH` coincide and every `MB`-homogeneous graph is `HH`-homogeneous.
2. **Complement duality**: Coleman–Evans–Gray duality `Gᶜ.IsMBHomogeneous ↔ G.IsMBHomogeneous`,
   together with `IsIAHomogeneous` and `HasExtensionProperty` complement invariance and
   bridge lemmas to `HasConeProperty`, `HasCoConeProperty`, and countable `IsIAHomogeneous`.
3. **Rado graph bimorphisms and `(△) + (∴) ⇒ MB`**: for countable graphs `G`, a bimorphism
   `TauCeti.radoGraph →g G` exists iff `G.HasConeProperty`; `G.IsBimorphismEquiv TauCeti.radoGraph`
   holds iff `G.HasConeProperty ∧ G.HasCoConeProperty`; `(△) ∧ (∴)` implies `IsMBHomogeneous`;
   and `TauCeti.radoGraph` satisfies `(△)`, `(∴)`, `IA`-, `MB`-, and `HH`-homogeneity while
   embedding every countable (and finite) simple graph, contrasted with `cycleGraph 4`.

## Main results

- `PaperLib.SimpleGraph.IsMHHomogeneous.disjoint_ageCones_ageNoCones`,
  `PaperLib.SimpleGraph.IsMHHomogeneous.isUpperSet_ageCones`,
  `PaperLib.SimpleGraph.isMHHomogeneous_iff_isHHHomogeneous`,
  `PaperLib.SimpleGraph.IsMHHomogeneous.isHHHomogeneous`,
  `PaperLib.SimpleGraph.IsMBHomogeneous.isHHHomogeneous`: Rusinov–Schweitzer collapse `MH = HH`
  and `MB ⇒ HH` on countable graphs.
- `PaperLib.SimpleGraph.IsMBHomogeneous.compl`,
  `PaperLib.SimpleGraph.isMBHomogeneous_compl_iff`,
  `PaperLib.SimpleGraph.IsIAHomogeneous.compl`,
  `PaperLib.SimpleGraph.isIAHomogeneous_compl_iff`,
  `PaperLib.SimpleGraph.HasExtensionProperty.compl`,
  `PaperLib.SimpleGraph.hasExtensionProperty_compl_iff`,
  `PaperLib.SimpleGraph.HasExtensionProperty.hasConeProperty`,
  `PaperLib.SimpleGraph.HasExtensionProperty.hasCoConeProperty`,
  `PaperLib.SimpleGraph.HasExtensionProperty.isIAHomogeneous`: complement duality and extension
  property bridges.
- `PaperLib.SimpleGraph.HasConeProperty.exists_isBimorphism_from_radoGraph`,
  `PaperLib.SimpleGraph.exists_isBimorphism_from_radoGraph_iff_hasConeProperty`,
  `PaperLib.SimpleGraph.HasConeProperty.isBimorphismEquiv_radoGraph`,
  `PaperLib.SimpleGraph.isBimorphismEquiv_radoGraph_iff`,
  `PaperLib.SimpleGraph.IsMBHomogeneous.of_hasConeProperty_and_hasCoConeProperty`,
  `PaperLib.SimpleGraph.not_isHHHomogeneous_cycleGraph_four`: Rado bimorphism characterizations,
  `(△) ∧ (∴) ⇒ MB`, and failure of `HH`-homogeneity for `cycleGraph 4`.
- `PaperLib.SimpleGraph.hasConeProperty_radoGraph`,
  `PaperLib.SimpleGraph.hasCoConeProperty_radoGraph`,
  `PaperLib.SimpleGraph.isIAHomogeneous_radoGraph`,
  `PaperLib.SimpleGraph.isMBHomogeneous_radoGraph`,
  `PaperLib.SimpleGraph.isHHHomogeneous_radoGraph`,
  `PaperLib.SimpleGraph.nonempty_embedding_radoGraph_of_countable`,
  `PaperLib.SimpleGraph.nonempty_embedding_radoGraph`: homogeneity and countable/finite
  induced-subgraph universality of `TauCeti.radoGraph`.

## References

* Richard Rado, *Universal graphs and universal functions*, Acta Arith. 9 (1964), 331–340.
* Peter J. Cameron, *The random graph*, in *The Mathematics of Paul Erdős II*, Springer, 1997.
* [W. Hodges, *A Shorter Model Theory*][Hodges97] (1997), Cambridge University Press, ISBN
  0-521-58713-1.
* [K. Tent and M. Ziegler, *A Course in Model Theory*][Tent_Ziegler] (2012), Lecture Notes in Logic,
  doi:10.1017/cbo9781139015417.
* [R. Diestel, *Graph Theory*][diestel2025] (2025), Graduate Texts in Mathematics 173,
  doi:10.1007/978-3-662-70107-2.
-/

public section

namespace PaperLib

open _root_.SimpleGraph (Age Hom IsBimorphism IsBimorphismEquiv IsHHHomogeneous
  IsIAHomogeneous IsMBHomogeneous IsMHHomogeneous HasCoConeProperty HasConeProperty
  HasExtensionProperty compl_adj cycleGraph exists_isBimorphism_compl_of
  hasCoConeProperty_iff_hasConeProperty_compl hasExtensionProperty_def induce_adj
  isHHHomogeneous_iff_ageCones sameAtomicType_iff)

namespace SimpleGraph

/-! ### 1. Rusinov–Schweitzer Collapse `MH = HH` -/

section MHCollapse

variable {V : Type*}

private lemma exists_mono_hom_push_cone {G : SimpleGraph V} (hG : G.IsMHHomogeneous)
    {n₁ n₂ : ℕ} {H₁ : SimpleGraph (Fin n₁)} {H₂ : SimpleGraph (Fin n₂)}
    (e₁' : H₁ ↪g G) (h : H₁ →g H₂) (e₂ : H₂ ↪g G) (hsurj : Function.Surjective h)
    {c : V} (hc : c ∈ commonNeighborsOf G (Set.range e₁')) :
    ∃ c' : V, c' ∈ commonNeighborsOf G (Set.range e₂) := by
  classical
  -- Step 1: pick a section `s` of `h` and build an injective homomorphism on `e₁'[s[Fin n₂]]`.
  let s : Fin n₂ → Fin n₁ := Function.surjInv hsurj
  have hs_spec : ∀ j : Fin n₂, h (s j) = j := Function.surjInv_eq hsurj
  have hsinj : Function.Injective s := fun j₁ j₂ heq ↦ by
    simpa [hs_spec] using congrArg h heq
  let B : Finset V := Finset.univ.image fun j : Fin n₂ ↦ e₁' (s j)
  have hB_mem : ∀ x : B, ∃ j : Fin n₂, e₁' (s j) = x.1 := fun x ↦
    let ⟨j, _, hj⟩ := Finset.mem_image.mp x.2; ⟨j, hj⟩
  let idx (x : B) : Fin n₂ := Classical.choose (hB_mem x)
  have hidx_eq (x : B) : e₁' (s (idx x)) = x.1 := Classical.choose_spec (hB_mem x)
  let f : G.induce (B : Set V) →g G :=
    { toFun := fun x ↦ e₂ (idx x)
      map_rel' := fun {x y} hadj ↦ by
        have hadj' : G.Adj (e₁' (s (idx x))) (e₁' (s (idx y))) := by
          rw [hidx_eq x, hidx_eq y]; exact hadj
        exact e₂.map_adj_iff.mpr (by
          simpa [hs_spec] using h.map_adj (e₁'.map_adj_iff.mp hadj')) }
  have hfinj : Function.Injective f := fun x y hxy ↦ Subtype.ext <| by
    have hidx_eq' : idx x = idx y := e₂.injective hxy
    rw [← hidx_eq x, ← hidx_eq y, hidx_eq']
  -- Step 2: extend `f` to `F : G →g G` by `MH`-homogeneity and transport the cone `c`.
  obtain ⟨F, hF⟩ := hG B f hfinj
  refine ⟨F c, mem_commonNeighborsOf.mpr fun w ⟨j, hj⟩ ↦ ?_⟩
  let x : B := ⟨e₁' (s j), Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩⟩
  have hidx_j : idx x = j := hsinj (e₁'.injective (hidx_eq x))
  have hFx : F (e₁' (s j)) = e₂ j := by
    have hx := hF x
    simpa [f, x, hidx_j] using hx
  rw [← hj, ← hFx]
  exact F.map_adj (mem_commonNeighborsOf.mp hc (e₁' (s j)) ⟨s j, rfl⟩)

/-- In any `MH`-homogeneous graph, `G.ageCones` and `G.ageNoCones` are disjoint. -/
theorem IsMHHomogeneous.disjoint_ageCones_ageNoCones {G : SimpleGraph V}
    (hG : G.IsMHHomogeneous) : Disjoint G.ageCones G.ageNoCones := by
  refine Set.disjoint_left.mpr fun a ha₁ ha₂ ↦ ?_
  obtain ⟨_, _, e₁, rfl⟩ := Age.exists_rep a
  obtain ⟨e₁', c, hc⟩ := (Age.mk_mem_ageCones_iff e₁).mp ha₁
  obtain ⟨e₂', hemp⟩ := (Age.mk_mem_ageNoCones_iff e₁).mp ha₂
  obtain ⟨c', hc'⟩ := exists_mono_hom_push_cone hG e₁' Hom.id e₂' (fun x ↦ ⟨x, rfl⟩) hc
  rw [hemp] at hc'
  exact hc'

/-- In any `MH`-homogeneous graph, `G.ageCones` is upward closed in `G.Age`. -/
theorem IsMHHomogeneous.isUpperSet_ageCones {G : SimpleGraph V} (hG : G.IsMHHomogeneous) :
    IsUpperSet G.ageCones := by
  intro a b hab ha
  obtain ⟨_, _, e₁, rfl⟩ := Age.exists_rep a
  obtain ⟨_, _, e₂, rfl⟩ := Age.exists_rep b
  obtain ⟨e₁', c, hc⟩ := (Age.mk_mem_ageCones_iff e₁).mp ha
  obtain ⟨h, hsurj⟩ := (Age.mk_le_mk_iff e₁ e₂).mp hab
  exact (Age.mk_mem_ageCones_iff e₂).mpr ⟨e₂, exists_mono_hom_push_cone hG e₁' h e₂ hsurj hc⟩

/-- On a countable vertex set, a graph is `MH`-homogeneous if and only if it is
`HH`-homogeneous (Rusinov–Schweitzer collapse). -/
theorem isMHHomogeneous_iff_isHHHomogeneous [Countable V] {G : SimpleGraph V} :
    G.IsMHHomogeneous ↔ G.IsHHHomogeneous :=
  ⟨fun h ↦ isHHHomogeneous_iff_ageCones.mpr
      ⟨IsMHHomogeneous.disjoint_ageCones_ageNoCones h,
        IsMHHomogeneous.isUpperSet_ageCones h⟩,
    _root_.SimpleGraph.IsHHHomogeneous.isMHHomogeneous⟩

/-- Every `MH`-homogeneous graph on a countable vertex set is `HH`-homogeneous. -/
theorem IsMHHomogeneous.isHHHomogeneous [Countable V] {G : SimpleGraph V}
    (hG : G.IsMHHomogeneous) : G.IsHHHomogeneous :=
  isMHHomogeneous_iff_isHHHomogeneous.mp hG

/-- Every `MB`-homogeneous graph on a countable vertex set is `HH`-homogeneous. -/
theorem IsMBHomogeneous.isHHHomogeneous [Countable V] {G : SimpleGraph V}
    (hG : G.IsMBHomogeneous) : G.IsHHHomogeneous :=
  IsMHHomogeneous.isHHHomogeneous hG.isMHHomogeneous

end MHCollapse

/-! ### 2. Complement Duality and Extension Property Bridges -/

section ComplementDuality

variable {V : Type*}

private lemma isMBHomogeneous_compl_of {G : SimpleGraph V} (hG : G.IsMBHomogeneous) :
    Gᶜ.IsMBHomogeneous := by
  classical
  intro A f hfinj
  let B : Finset V := Finset.univ.image fun x : A ↦ f x
  have hB_mem : ∀ y : B, ∃ x : A, f x = y.1 := fun y ↦
    let ⟨x, _, hx⟩ := Finset.mem_image.mp y.2; ⟨x, hx⟩
  let invA (y : B) : A := Classical.choose (hB_mem y)
  have hinvA_eq (y : B) : f (invA y) = y.1 := Classical.choose_spec (hB_mem y)
  let g : G.induce (B : Set V) →g G :=
    { toFun := fun y ↦ (invA y).1
      map_rel' := fun {y₁ y₂} hadj ↦ by
        by_contra hnadj
        have hne_y : y₁ ≠ y₂ := fun heq ↦ G.loopless.irrefl y₁.1 (heq ▸ hadj)
        have hne_inv : invA y₁ ≠ invA y₂ := fun heq ↦
          hne_y (Subtype.ext (by rw [← hinvA_eq y₁, ← hinvA_eq y₂, heq]))
        have hcadj : (Gᶜ.induce (A : Set V)).Adj (invA y₁) (invA y₂) :=
          ⟨Subtype.coe_ne_coe.mpr hne_inv, hnadj⟩
        have hfc := f.map_adj hcadj
        rw [compl_adj, hinvA_eq y₁, hinvA_eq y₂] at hfc
        exact hfc.2 hadj }
  have hginj : Function.Injective g := fun y₁ y₂ hxy ↦ Subtype.ext <| by
    have hinv : invA y₁ = invA y₂ := Subtype.ext hxy
    rw [← hinvA_eq y₁, ← hinvA_eq y₂, hinv]
  obtain ⟨H, hHbij, hH⟩ := hG B g hginj
  let e : Equiv.Perm V := Equiv.ofBijective H hHbij
  refine ⟨⟨e.symm, fun {u v} hadj ↦ ?_⟩, e.symm.bijective, fun x ↦ ?_⟩
  · refine ⟨e.symm.injective.ne hadj.ne, fun hGH ↦ hadj.2 ?_⟩
    have he : G.Adj (H (e.symm u)) (H (e.symm v)) := H.map_adj hGH
    have hu : H (e.symm u) = u := e.apply_symm_apply u
    have hv : H (e.symm v) = v := e.apply_symm_apply v
    rwa [hu, hv] at he
  · let y : B := ⟨f x, Finset.mem_image.mpr ⟨x, Finset.mem_univ x, rfl⟩⟩
    have hinv_x : invA y = x := hfinj (hinvA_eq y)
    have hHy : H (f x) = x.1 := by
      have hg := hH y
      simpa [g, y, hinv_x] using hg
    exact e.symm_apply_eq.mpr hHy.symm

/-- A graph `G` is `MB`-homogeneous if and only if its complement `Gᶜ` is `MB`-homogeneous
(Coleman–Evans–Gray duality). -/
theorem isMBHomogeneous_compl_iff {G : SimpleGraph V} :
    Gᶜ.IsMBHomogeneous ↔ G.IsMBHomogeneous :=
  ⟨fun h ↦ by simpa only [compl_compl] using isMBHomogeneous_compl_of h,
    isMBHomogeneous_compl_of⟩

/-- The complement of an `MB`-homogeneous graph is `MB`-homogeneous. -/
theorem IsMBHomogeneous.compl {G : SimpleGraph V} (hG : G.IsMBHomogeneous) :
    Gᶜ.IsMBHomogeneous :=
  isMBHomogeneous_compl_iff.mpr hG

private lemma isIAHomogeneous_compl_of {G : SimpleGraph V} (hG : G.IsIAHomogeneous) :
    Gᶜ.IsIAHomogeneous := by
  intro A f
  let f' : G.induce (A : Set V) ↪g G :=
    ⟨f.toEmbedding, fun {x y} ↦ by
      by_cases hxy : x = y
      · subst hxy; simp
      · have hne_coe : x.1 ≠ y.1 := Subtype.coe_ne_coe.mpr hxy
        have hne_f : f x ≠ f y := f.injective.ne hxy
        have h := f.map_rel_iff' (a := x) (b := y)
        rw [compl_adj, induce_adj, compl_adj] at h
        refine ⟨fun hadj ↦ ?_, fun hadj ↦ ?_⟩
        · by_contra hnadj
          exact (h.mpr ⟨hne_coe, hnadj⟩).2 hadj
        · by_contra hnadj
          exact (h.mp ⟨hne_f, hnadj⟩).2 hadj⟩
  obtain ⟨F, hF⟩ := hG A f'
  refine ⟨⟨F.toEquiv, fun {u v} ↦ ?_⟩, hF⟩
  change ¬ F u = F v ∧ ¬ G.Adj (F u) (F v) ↔ ¬ u = v ∧ ¬ G.Adj u v
  exact and_congr (not_congr F.injective.eq_iff) (not_congr F.map_adj_iff)

/-- A graph `G` is `IA`-homogeneous if and only if its complement `Gᶜ` is `IA`-homogeneous. -/
theorem isIAHomogeneous_compl_iff {G : SimpleGraph V} :
    Gᶜ.IsIAHomogeneous ↔ G.IsIAHomogeneous :=
  ⟨fun h ↦ by simpa only [compl_compl] using isIAHomogeneous_compl_of h,
    isIAHomogeneous_compl_of⟩

/-- The complement of an `IA`-homogeneous graph is `IA`-homogeneous. -/
theorem IsIAHomogeneous.compl {G : SimpleGraph V} (hG : G.IsIAHomogeneous) :
    Gᶜ.IsIAHomogeneous :=
  isIAHomogeneous_compl_iff.mpr hG

/-- If `G` has the extension property, then so does its complement `Gᶜ`. -/
theorem HasExtensionProperty.compl {G : SimpleGraph V} (h : G.HasExtensionProperty) :
    Gᶜ.HasExtensionProperty := by
  rw [hasExtensionProperty_def] at h ⊢
  intro s t hst
  obtain ⟨z, hzs, hzt, hzns⟩ := h t s hst.symm
  refine ⟨z, fun hzt' ↦ G.loopless.irrefl z (hzt z hzt'),
    fun u hu ↦ ⟨fun hzu ↦ hzs (hzu ▸ hu), hzns u hu⟩,
    fun w hw hadj ↦ hadj.2 (hzt w hw)⟩

/-- `Gᶜ` has the extension property if and only if `G` has the extension property. -/
theorem hasExtensionProperty_compl_iff {G : SimpleGraph V} :
    Gᶜ.HasExtensionProperty ↔ G.HasExtensionProperty :=
  ⟨fun h ↦ by simpa only [compl_compl] using HasExtensionProperty.compl h,
    HasExtensionProperty.compl⟩

/-- Every graph with the extension property satisfies property `(△)`. -/
theorem HasExtensionProperty.hasConeProperty {G : SimpleGraph V} (h : G.HasExtensionProperty) :
    G.HasConeProperty := by
  intro S
  obtain ⟨z, _, hz, _⟩ := hasExtensionProperty_def.mp h S ∅ (Finset.disjoint_empty_right S)
  exact ⟨z, mem_commonNeighborsOf.mpr fun v hv ↦ (hz v hv).symm⟩

/-- Every graph with the extension property satisfies property `(∴)`. -/
theorem HasExtensionProperty.hasCoConeProperty {G : SimpleGraph V} (h : G.HasExtensionProperty) :
    G.HasCoConeProperty :=
  (hasCoConeProperty_iff_hasConeProperty_compl G).mpr
    (HasExtensionProperty.hasConeProperty (HasExtensionProperty.compl h))

open FirstOrder FirstOrder.Language in
/-- Every countable graph with the extension property is `IA`-homogeneous (ultrahomogeneous). -/
theorem HasExtensionProperty.isIAHomogeneous [Countable V] {G : SimpleGraph V}
    (h : G.HasExtensionProperty) : G.IsIAHomogeneous := by
  classical
  let := G.structure
  intro A f
  let eA : Fin A.card ≃ A := (Finset.equivFin A).symm
  let a : Fin A.card → V := fun i ↦ (eA i).1
  let b : Fin A.card → V := fun i ↦ f (eA i)
  have hsame : TauCeti.SameAtomicType (L := Language.graph) a b :=
    (sameAtomicType_iff G G a b).mpr
      ⟨fun i j ↦ ⟨fun hij ↦ by
          have : i = j := eA.injective (Subtype.ext hij); rw [this],
        fun hij ↦ by
          have : i = j := eA.injective (f.injective hij); rw [this]⟩,
      fun i j ↦ f.map_adj_iff.symm⟩
  obtain ⟨g, a', ha', hb', _⟩ := hsame.exists_fgEquiv
  obtain ⟨e, hle⟩ := TauCeti.exists_le_equiv_of_cg (S := Set.univ)
    (fun p _ m ↦ let ⟨q, hm, hpq⟩ := h.isExtensionPair G p m; ⟨q, Set.mem_univ q, hm, hpq⟩)
    (fun p _ n ↦ let ⟨q, hn, hpq⟩ := (h.isExtensionPair G).cod p n; ⟨q, Set.mem_univ q, hn, hpq⟩)
    (Set.mem_univ g) Structure.cg_of_countable Structure.cg_of_countable
  refine ⟨⟨e.toEquiv, fun {u v} ↦ e.map_rel Language.adj ![u, v]⟩, fun x ↦ ?_⟩
  let i : Fin A.card := Finset.equivFin A x
  have hai : a i = x.1 := by simp [a, eA, i]
  have hbi : b i = f x := by simp [b, eA, i]
  have hap : (e.toEmbedding.toPartialEquiv.toEquiv ⟨(a' i).1,
      FirstOrder.Language.PartialEquiv.dom_le_dom hle (a' i).2⟩ : V) = g.1.toEmbedding (a' i) :=
    FirstOrder.Language.PartialEquiv.toEquiv_apply_of_le hle (a' i).2
  change e.toEquiv x.1 = f x
  have he : e.toEquiv (a' i).1 = g.1.toEmbedding (a' i) := hap
  rw [← hai, ← ha' i, he, hb' i, hbi]

end ComplementDuality

/-! ### 3. Bimorphisms to the Rado Graph and Universal Models -/

section RadoBimorphisms

private lemma seq_mono_step {α : Type*} (D : ℕ → Finset α)
    (hsucc : ∀ n, D n ⊆ D (n + 1)) {m n : ℕ} (hmn : m ≤ n) : D m ⊆ D n := by
  induction hmn with
  | refl => exact Finset.Subset.rfl
  | @step k _ ih => exact ih.trans (hsucc k)

private lemma seq_agree_step {α β : Type*} (D : ℕ → Finset α) (g : ℕ → α → β)
    (hmono : ∀ {m n : ℕ}, m ≤ n → D m ⊆ D n)
    (hsucc : ∀ n x, x ∈ D n → g (n + 1) x = g n x)
    {m n : ℕ} (hmn : m ≤ n) (x : α) (hx : x ∈ D m) : g n x = g m x := by
  induction hmn with
  | refl => rfl
  | @step k hle ih => rw [hsucc k x (hmono hle hx), ih]

private lemma limit_eq_of_mem {α β : Type*} (D : ℕ → Finset α) (g : ℕ → α → β)
    (hagree : ∀ {m n : ℕ}, m ≤ n → ∀ x ∈ D m, g n x = g m x)
    (idx : α → ℕ) (hidx : ∀ x, x ∈ D (idx x)) (n : ℕ) (x : α) (hx : x ∈ D n) :
    g (idx x) x = g n x := by
  rcases le_total (idx x) n with hle | hle
  · exact (hagree hle x (hidx x)).symm
  · exact hagree hle x hx

private structure PartialMono {U W : Type*} (G₁ : SimpleGraph U) (G₂ : SimpleGraph W) where
  dom : Finset U
  toFun : U → W
  injOn : Set.InjOn toFun dom
  map_adj : ∀ i ∈ dom, ∀ j ∈ dom, G₁.Adj i j → G₂.Adj (toFun i) (toFun j)

private def PartialMono.addVertex {U W : Type*} [DecidableEq U]
    {G₁ : SimpleGraph U} {G₂ : SimpleGraph W}
    (st : PartialMono G₁ G₂) (u : U) (w : W) (hu : u ∉ st.dom)
    (hw : ∀ j ∈ st.dom, st.toFun j ≠ w)
    (hadj : ∀ j ∈ st.dom, G₁.Adj u j → G₂.Adj w (st.toFun j)) :
    PartialMono G₁ G₂ where
  dom := insert u st.dom
  toFun k := if k = u then w else st.toFun k
  injOn := by
    intro x hx y hy hxy
    rcases Finset.mem_insert.mp (Finset.mem_coe.mp hx) with rfl | hxD <;>
      rcases Finset.mem_insert.mp (Finset.mem_coe.mp hy) with rfl | hyD
    · rfl
    · simp only [↓reduceIte, show y ≠ x from fun h ↦ hu (h ▸ hyD)] at hxy
      exact absurd hxy.symm (hw y hyD)
    · simp only [↓reduceIte, show x ≠ y from fun h ↦ hu (h ▸ hxD)] at hxy
      exact absurd hxy (hw x hxD)
    · simp only [show x ≠ u from fun h ↦ hu (h ▸ hxD),
        show y ≠ u from fun h ↦ hu (h ▸ hyD), ↓reduceIte] at hxy
      exact st.injOn hxD hyD hxy
  map_adj := by
    intro i hi j hj hij
    rcases Finset.mem_insert.mp hi with rfl | hiD <;>
      rcases Finset.mem_insert.mp hj with rfl | hjD
    · exact False.elim (G₁.loopless.irrefl _ hij)
    · simp only [↓reduceIte, show j ≠ i from fun h ↦ hu (h ▸ hjD)]
      exact hadj j hjD hij
    · simp only [show i ≠ j from fun h ↦ hu (h ▸ hiD), ↓reduceIte]
      exact (hadj i hiD hij.symm).symm
    · simp only [show i ≠ u from fun h ↦ hu (h ▸ hiD),
        show j ≠ u from fun h ↦ hu (h ▸ hjD), ↓reduceIte]
      exact st.map_adj i hiD j hjD hij

private lemma PartialMono.subset_dom_addVertex {U W : Type*} [DecidableEq U]
    {G₁ : SimpleGraph U} {G₂ : SimpleGraph W}
    (st : PartialMono G₁ G₂) (u : U) (w : W) (hu : u ∉ st.dom)
    (hw : ∀ j ∈ st.dom, st.toFun j ≠ w)
    (hadj : ∀ j ∈ st.dom, G₁.Adj u j → G₂.Adj w (st.toFun j)) :
    st.dom ⊆ (st.addVertex u w hu hw hadj).dom :=
  Finset.subset_insert u st.dom

private lemma PartialMono.mem_dom_addVertex_self {U W : Type*} [DecidableEq U]
    {G₁ : SimpleGraph U} {G₂ : SimpleGraph W}
    (st : PartialMono G₁ G₂) (u : U) (w : W) (hu : u ∉ st.dom)
    (hw : ∀ j ∈ st.dom, st.toFun j ≠ w)
    (hadj : ∀ j ∈ st.dom, G₁.Adj u j → G₂.Adj w (st.toFun j)) :
    u ∈ (st.addVertex u w hu hw hadj).dom :=
  Finset.mem_insert_self u st.dom

private lemma PartialMono.addVertex_apply_self {U W : Type*} [DecidableEq U]
    {G₁ : SimpleGraph U} {G₂ : SimpleGraph W}
    (st : PartialMono G₁ G₂) (u : U) (w : W) (hu : u ∉ st.dom)
    (hw : ∀ j ∈ st.dom, st.toFun j ≠ w)
    (hadj : ∀ j ∈ st.dom, G₁.Adj u j → G₂.Adj w (st.toFun j)) :
    (st.addVertex u w hu hw hadj).toFun u = w := by
  simp [PartialMono.addVertex]

private lemma PartialMono.addVertex_apply_of_mem {U W : Type*} [DecidableEq U]
    {G₁ : SimpleGraph U} {G₂ : SimpleGraph W}
    (st : PartialMono G₁ G₂) (u : U) (w : W) (hu : u ∉ st.dom)
    (hw : ∀ j ∈ st.dom, st.toFun j ≠ w)
    (hadj : ∀ j ∈ st.dom, G₁.Adj u j → G₂.Adj w (st.toFun j))
    {k : U} (hk : k ∈ st.dom) :
    (st.addVertex u w hu hw hadj).toFun k = st.toFun k := by
  simp [PartialMono.addVertex, show k ≠ u from fun h ↦ hu (h ▸ hk)]

private noncomputable def PartialMono.extendDomCone {U W : Type*} [DecidableEq U] [DecidableEq W]
    {G₁ : SimpleGraph U} {G₂ : SimpleGraph W}
    (hG₂ : G₂.HasConeProperty) (st : PartialMono G₁ G₂) (u : U) : PartialMono G₁ G₂ :=
  if hu : u ∈ st.dom then st else
    let c := Classical.choose (hG₂ (st.dom.image st.toFun))
    have hc := Classical.choose_spec (hG₂ (st.dom.image st.toFun))
    have hne : ∀ j ∈ st.dom, st.toFun j ≠ c := fun j hj heq ↦ by
      have ha := mem_commonNeighborsOf.mp hc (st.toFun j) (Finset.mem_image_of_mem _ hj)
      rw [heq] at ha
      exact G₂.loopless.irrefl c ha
    st.addVertex u c hu hne fun j hj _ ↦
      (mem_commonNeighborsOf.mp hc (st.toFun j) (Finset.mem_image_of_mem _ hj)).symm

private lemma PartialMono.subset_dom_extendDomCone {U W : Type*} [DecidableEq U] [DecidableEq W]
    {G₁ : SimpleGraph U} {G₂ : SimpleGraph W}
    (hG₂ : G₂.HasConeProperty) (st : PartialMono G₁ G₂) (u : U) :
    st.dom ⊆ (st.extendDomCone hG₂ u).dom := by
  dsimp [PartialMono.extendDomCone]; split_ifs
  · exact Finset.Subset.rfl
  · exact PartialMono.subset_dom_addVertex _ _ _ _ _ _

private lemma PartialMono.mem_dom_extendDomCone {U W : Type*} [DecidableEq U] [DecidableEq W]
    {G₁ : SimpleGraph U} {G₂ : SimpleGraph W}
    (hG₂ : G₂.HasConeProperty) (st : PartialMono G₁ G₂) (u : U) :
    u ∈ (st.extendDomCone hG₂ u).dom := by
  dsimp [PartialMono.extendDomCone]; split_ifs with hu
  · exact hu
  · exact PartialMono.mem_dom_addVertex_self _ _ _ _ _ _

private lemma PartialMono.extendDomCone_apply_of_mem {U W : Type*}
    [DecidableEq U] [DecidableEq W] {G₁ : SimpleGraph U} {G₂ : SimpleGraph W}
    (hG₂ : G₂.HasConeProperty) (st : PartialMono G₁ G₂) (u k : U) (hk : k ∈ st.dom) :
    (st.extendDomCone hG₂ u).toFun k = st.toFun k := by
  dsimp [PartialMono.extendDomCone]; split_ifs
  · rfl
  · exact PartialMono.addVertex_apply_of_mem _ _ _ _ _ _ hk

private lemma exists_bimorphism_of_chain {U W : Type*} {G₁ : SimpleGraph U} {G₂ : SimpleGraph W}
    (seq : ℕ → PartialMono G₁ G₂)
    (hsucc_dom : ∀ n, (seq n).dom ⊆ (seq (n + 1)).dom)
    (hsucc_agree : ∀ n u, u ∈ (seq n).dom → (seq (n + 1)).toFun u = (seq n).toFun u)
    (hcover_dom : ∀ u : U, ∃ n, u ∈ (seq n).dom)
    (hcover_cod : ∀ w : W, ∃ n, ∃ u ∈ (seq n).dom, (seq n).toFun u = w) :
    ∃ F : G₁ →g G₂, IsBimorphism F ∧ ∀ n u, u ∈ (seq n).dom → F u = (seq n).toFun u := by
  classical
  have hmono : ∀ {m n : ℕ}, m ≤ n → (seq m).dom ⊆ (seq n).dom :=
    seq_mono_step (fun k ↦ (seq k).dom) hsucc_dom
  have hagree : ∀ {m n : ℕ}, m ≤ n → ∀ u ∈ (seq m).dom, (seq n).toFun u = (seq m).toFun u :=
    seq_agree_step (fun k ↦ (seq k).dom) (fun k ↦ (seq k).toFun) hmono hsucc_agree
  let Ffun : U → W := fun u ↦ (seq (Classical.choose (hcover_dom u))).toFun u
  have hF_eq : ∀ (n : ℕ) (u : U), u ∈ (seq n).dom → Ffun u = (seq n).toFun u :=
    limit_eq_of_mem (fun k ↦ (seq k).dom) (fun k ↦ (seq k).toFun) hagree
      (fun u ↦ Classical.choose (hcover_dom u)) (fun u ↦ Classical.choose_spec (hcover_dom u))
  let F : G₁ →g G₂ :=
    { toFun := Ffun
      map_rel' := fun {u v} hadj ↦ by
        let N := max (Classical.choose (hcover_dom u)) (Classical.choose (hcover_dom v))
        have huN : u ∈ (seq N).dom :=
          hmono (le_max_left _ _) (Classical.choose_spec (hcover_dom u))
        have hvN : v ∈ (seq N).dom :=
          hmono (le_max_right _ _) (Classical.choose_spec (hcover_dom v))
        rw [hF_eq N u huN, hF_eq N v hvN]
        exact (seq N).map_adj u huN v hvN hadj }
  refine ⟨F, ⟨fun u v huv ↦ ?_, fun w ↦ ?_⟩, hF_eq⟩
  · let N := max (Classical.choose (hcover_dom u)) (Classical.choose (hcover_dom v))
    have huN : u ∈ (seq N).dom := hmono (le_max_left _ _) (Classical.choose_spec (hcover_dom u))
    have hvN : v ∈ (seq N).dom := hmono (le_max_right _ _) (Classical.choose_spec (hcover_dom v))
    have huv' : Ffun u = Ffun v := huv
    rw [hF_eq N u huN, hF_eq N v hvN] at huv'
    exact (seq N).injOn huN hvN huv'
  · obtain ⟨n, u, hu_dom, hu_eq⟩ := hcover_cod w
    exact ⟨u, by change Ffun u = w; rw [hF_eq n u hu_dom, hu_eq]⟩

private lemma not_radoGraph_adj_two_pow_of_lt {D : Finset ℕ} {j : ℕ} (hj : j ∈ D) :
    ¬ TauCeti.radoGraph.Adj (2 ^ (D.sup id + 1)) j := by
  intro hadj
  rw [TauCeti.radoGraph_adj] at hadj
  have hj_lt : j < D.sup id + 1 := Nat.lt_succ_of_le (Finset.le_sup (f := id) hj)
  have h1 : (2 ^ (D.sup id + 1)).testBit j = false := by
    rw [Nat.testBit_two_pow]
    simp [hj_lt.ne']
  have h2 : j.testBit (2 ^ (D.sup id + 1)) = false := by
    apply Nat.testBit_lt_two_pow
    have hM : D.sup id + 1 < 2 ^ (D.sup id + 1) := Nat.lt_two_pow_self
    have hi : 2 ^ (D.sup id + 1) < 2 ^ (2 ^ (D.sup id + 1)) := Nat.lt_two_pow_self
    omega
  rcases hadj.2 with h | h <;> simp [h1, h2] at h

variable {V : Type*}

/-- Every countable graph `G` satisfying property `(△)` admits a bimorphism
`TauCeti.radoGraph →g G` (i.e. contains the Rado graph as a spanning subgraph). -/
theorem HasConeProperty.exists_isBimorphism_from_radoGraph [Countable V] {G : SimpleGraph V}
    (hG : G.HasConeProperty) : ∃ f : TauCeti.radoGraph →g G, IsBimorphism f := by
  classical
  have : Infinite V := hG.infinite_vertex
  obtain ⟨enum, henum⟩ := exists_surjective_nat V
  -- Step 1: define back-step codomain extension using `2 ^ (sup + 1)` non-adjacency in `radoGraph`.
  let stepCod (st : PartialMono TauCeti.radoGraph G) (v : V) : PartialMono TauCeti.radoGraph G :=
    if hv : ∃ j ∈ st.dom, st.toFun j = v then st else
      let i := 2 ^ (st.dom.sup id + 1)
      have hi : i ∉ st.dom := fun hi_mem ↦ by
        have hlt : i < st.dom.sup id + 1 := Nat.lt_succ_of_le (Finset.le_sup (f := id) hi_mem)
        have : st.dom.sup id + 1 < 2 ^ (st.dom.sup id + 1) := Nat.lt_two_pow_self
        omega
      st.addVertex i v hi (fun j hj heq ↦ hv ⟨j, hj, heq⟩)
        (fun j hj hadj ↦ False.elim (not_radoGraph_adj_two_pow_of_lt hj hadj))
  have hstepCod_sub : ∀ st v, st.dom ⊆ (stepCod st v).dom := fun st v ↦ by
    dsimp [stepCod]; split_ifs
    · exact Finset.Subset.rfl
    · exact PartialMono.subset_dom_addVertex _ _ _ _ _ _
  have hstepCod_agree : ∀ st v i, i ∈ st.dom → (stepCod st v).toFun i = st.toFun i :=
    fun st v i hi ↦ by
    dsimp [stepCod]; split_ifs
    · rfl
    · exact PartialMono.addVertex_apply_of_mem _ _ _ _ _ _ hi
  -- Step 2: build the alternating exhaustion sequence covering `ℕ` on even steps and `V` on odd.
  let seq : ℕ → PartialMono TauCeti.radoGraph G :=
    Nat.rec ⟨∅, fun _ ↦ enum 0, by simp, by simp⟩ fun n st ↦
      if n % 2 = 0 then st.extendDomCone hG (n / 2) else stepCod st (enum (n / 2))
  have hsucc_dom : ∀ n, (seq n).dom ⊆ (seq (n + 1)).dom := fun n ↦ by
    dsimp [seq]; split_ifs
    · exact PartialMono.subset_dom_extendDomCone _ _ _
    · exact hstepCod_sub _ _
  have hsucc_agree : ∀ n i, i ∈ (seq n).dom → (seq (n + 1)).toFun i = (seq n).toFun i :=
    fun n i hi ↦ by
    dsimp [seq]; split_ifs
    · exact PartialMono.extendDomCone_apply_of_mem _ _ _ _ hi
    · exact hstepCod_agree _ _ _ hi
  have hcover_dom : ∀ k : ℕ, ∃ n, k ∈ (seq n).dom := fun k ↦ ⟨2 * k + 1, by
    have hseq : seq (2 * k + 1) = (seq (2 * k)).extendDomCone hG k := by
      change (if (2 * k) % 2 = 0 then (seq (2 * k)).extendDomCone hG ((2 * k) / 2)
        else stepCod (seq (2 * k)) (enum ((2 * k) / 2))) = _
      split_ifs with h0
      · rw [show (2 * k) / 2 = k by omega]
      · omega
    rw [hseq]; exact PartialMono.mem_dom_extendDomCone _ _ _⟩
  have hcover_cod : ∀ v : V, ∃ n, ∃ j ∈ (seq n).dom, (seq n).toFun j = v := fun v ↦ by
    obtain ⟨k, rfl⟩ := henum v
    refine ⟨2 * k + 2, ?_⟩
    have hseq : seq (2 * k + 2) = stepCod (seq (2 * k + 1)) (enum k) := by
      change (if (2 * k + 1) % 2 = 0 then (seq (2 * k + 1)).extendDomCone hG ((2 * k + 1) / 2)
        else stepCod (seq (2 * k + 1)) (enum ((2 * k + 1) / 2))) = _
      split_ifs with h0
      · omega
      · rw [show (2 * k + 1) / 2 = k by omega]
    rw [hseq]; dsimp [stepCod]; split_ifs with hv
    · exact hv
    · exact ⟨2 ^ ((seq (2 * k + 1)).dom.sup id + 1),
        PartialMono.mem_dom_addVertex_self _ _ _ _ _ _,
        PartialMono.addVertex_apply_self _ _ _ _ _ _⟩
  -- Step 3: pass to the limit bimorphism.
  obtain ⟨F, hF, _⟩ := exists_bimorphism_of_chain seq hsucc_dom hsucc_agree hcover_dom hcover_cod
  exact ⟨F, hF⟩

/-- For a countable graph `G`, `G` admits a bimorphism from `TauCeti.radoGraph` if and only if
`G` satisfies property `(△)`. -/
theorem exists_isBimorphism_from_radoGraph_iff_hasConeProperty [Countable V] {G : SimpleGraph V} :
    (∃ f : TauCeti.radoGraph →g G, IsBimorphism f) ↔ G.HasConeProperty := by
  refine ⟨fun ⟨f, hf⟩ S ↦ ?_, HasConeProperty.exists_isBimorphism_from_radoGraph⟩
  classical
  let e : ℕ ≃ V := Equiv.ofBijective f hf
  obtain ⟨c, hc⟩ :=
    (HasExtensionProperty.hasConeProperty TauCeti.hasExtensionProperty_radoGraph)
      (S.map e.symm.toEmbedding)
  refine ⟨f c, mem_commonNeighborsOf.mpr fun v hv ↦ ?_⟩
  have hec := mem_commonNeighborsOf.mp hc (e.symm v) (Finset.mem_map.mpr ⟨v, hv, rfl⟩)
  have hadj : G.Adj (f (e.symm v)) (f c) := f.map_adj hec
  have he : f (e.symm v) = v := e.apply_symm_apply v
  rwa [he] at hadj

/-- Any countable graph satisfying both `(△)` and `(∴)` is bimorphism-equivalent to
`TauCeti.radoGraph`. -/
theorem HasConeProperty.isBimorphismEquiv_radoGraph [Countable V] {G : SimpleGraph V}
    (h₁ : G.HasConeProperty) (h₂ : G.HasCoConeProperty) :
    G.IsBimorphismEquiv TauCeti.radoGraph := by
  obtain ⟨f, hf⟩ := HasConeProperty.exists_isBimorphism_from_radoGraph h₁
  obtain ⟨g, hg⟩ := HasConeProperty.exists_isBimorphism_from_radoGraph
    ((hasCoConeProperty_iff_hasConeProperty_compl G).mp h₂)
  obtain ⟨g'c, hg'c⟩ := exists_isBimorphism_compl_of ⟨g, hg⟩
  let g' : G →g TauCeti.radoGraphᶜ :=
    ⟨g'c, fun {u v} hadj ↦ g'c.map_adj (by simpa only [compl_compl] using hadj)⟩
  have hg' : IsBimorphism g' := hg'c
  obtain ⟨e⟩ := (TauCeti.nonempty_iso_radoGraph_iff (G := TauCeti.radoGraphᶜ)).mpr
    (HasExtensionProperty.compl TauCeti.hasExtensionProperty_radoGraph)
  exact ⟨⟨e.toHom.comp g', e.bijective.comp hg'⟩, ⟨f, hf⟩⟩

/-- A countable graph is bimorphism-equivalent to `TauCeti.radoGraph` if and only if it
satisfies both `(△)` and `(∴)`. -/
theorem isBimorphismEquiv_radoGraph_iff [Countable V] {G : SimpleGraph V} :
    G.IsBimorphismEquiv TauCeti.radoGraph ↔ G.HasConeProperty ∧ G.HasCoConeProperty := by
  refine ⟨fun h ↦ ⟨exists_isBimorphism_from_radoGraph_iff_hasConeProperty.mp h.2, ?_⟩,
    fun ⟨h₁, h₂⟩ ↦ HasConeProperty.isBimorphismEquiv_radoGraph h₁ h₂⟩
  rw [hasCoConeProperty_iff_hasConeProperty_compl,
    ← exists_isBimorphism_from_radoGraph_iff_hasConeProperty]
  obtain ⟨g', hg'⟩ := exists_isBimorphism_compl_of h.1
  obtain ⟨e⟩ := (TauCeti.nonempty_iso_radoGraph_iff (G := TauCeti.radoGraphᶜ)).mpr
    (HasExtensionProperty.compl TauCeti.hasExtensionProperty_radoGraph)
  exact ⟨g'.comp e.symm.toHom, hg'.comp e.symm.bijective⟩

/-- Every countable graph satisfying both `(△)` and `(∴)` is `MB`-homogeneous. -/
theorem IsMBHomogeneous.of_hasConeProperty_and_hasCoConeProperty [Countable V] {G : SimpleGraph V}
    (h₁ : G.HasConeProperty) (h₂ : G.HasCoConeProperty) : G.IsMBHomogeneous := by
  classical
  have : Infinite V := h₁.infinite_vertex
  obtain ⟨enum, henum⟩ := exists_surjective_nat V
  intro A f hfinj
  -- Step 1: define back-step codomain extension using co-cones `(∴)`.
  let stepCod (st : PartialMono G G) (v : V) : PartialMono G G :=
    if hv : ∃ x ∈ st.dom, st.toFun x = v then st else
      let d := Classical.choose (h₂ st.dom)
      have hd := Classical.choose_spec (h₂ st.dom)
      st.addVertex d v hd.1 (fun x hx heq ↦ hv ⟨x, hx, heq⟩)
        (fun x hx hadj ↦ False.elim (hd.2 x hx hadj))
  have hstepCod_sub : ∀ st v, st.dom ⊆ (stepCod st v).dom := fun st v ↦ by
    dsimp [stepCod]; split_ifs
    · exact Finset.Subset.rfl
    · exact PartialMono.subset_dom_addVertex _ _ _ _ _ _
  have hstepCod_agree : ∀ st v x, x ∈ st.dom → (stepCod st v).toFun x = st.toFun x :=
    fun st v x hx ↦ by
    dsimp [stepCod]; split_ifs
    · rfl
    · exact PartialMono.addVertex_apply_of_mem _ _ _ _ _ _ hx
  -- Step 2: seed the back-and-forth chain at `(A, f)` and exhaust `V` on both sides.
  let g₀ : V → V := fun x ↦ if hx : x ∈ A then f ⟨x, hx⟩ else x
  have hg₀ : ∀ (x : V) (hx : x ∈ A), g₀ x = f ⟨x, hx⟩ := fun x hx ↦ by
    dsimp [g₀]; split_ifs; rfl
  let st₀ : PartialMono G G :=
    ⟨A, g₀,
      fun x hx y hy hxy ↦ by
        rw [hg₀ x (Finset.mem_coe.mp hx), hg₀ y (Finset.mem_coe.mp hy)] at hxy
        exact congrArg Subtype.val (hfinj hxy),
      fun x hx y hy hadj ↦ by
        rw [hg₀ x hx, hg₀ y hy]
        exact f.map_adj hadj⟩
  let seq : ℕ → PartialMono G G := Nat.rec st₀ fun n st ↦
    if n % 2 = 0 then st.extendDomCone h₁ (enum (n / 2)) else stepCod st (enum (n / 2))
  have hsucc_dom : ∀ n, (seq n).dom ⊆ (seq (n + 1)).dom := fun n ↦ by
    dsimp [seq]; split_ifs
    · exact PartialMono.subset_dom_extendDomCone _ _ _
    · exact hstepCod_sub _ _
  have hsucc_agree : ∀ n x, x ∈ (seq n).dom → (seq (n + 1)).toFun x = (seq n).toFun x :=
    fun n x hx ↦ by
    dsimp [seq]; split_ifs
    · exact PartialMono.extendDomCone_apply_of_mem _ _ _ _ hx
    · exact hstepCod_agree _ _ _ hx
  have hcover_dom : ∀ x : V, ∃ n, x ∈ (seq n).dom := fun x ↦ by
    obtain ⟨k, rfl⟩ := henum x
    refine ⟨2 * k + 1, ?_⟩
    have hseq : seq (2 * k + 1) = (seq (2 * k)).extendDomCone h₁ (enum k) := by
      change (if (2 * k) % 2 = 0 then (seq (2 * k)).extendDomCone h₁ (enum ((2 * k) / 2))
        else stepCod (seq (2 * k)) (enum ((2 * k) / 2))) = _
      split_ifs with h0
      · rw [show (2 * k) / 2 = k by omega]
      · omega
    rw [hseq]; exact PartialMono.mem_dom_extendDomCone _ _ _
  have hcover_cod : ∀ v : V, ∃ n, ∃ x ∈ (seq n).dom, (seq n).toFun x = v := fun v ↦ by
    obtain ⟨k, rfl⟩ := henum v
    refine ⟨2 * k + 2, ?_⟩
    have hseq : seq (2 * k + 2) = stepCod (seq (2 * k + 1)) (enum k) := by
      change (if (2 * k + 1) % 2 = 0 then
          (seq (2 * k + 1)).extendDomCone h₁ (enum ((2 * k + 1) / 2))
        else stepCod (seq (2 * k + 1)) (enum ((2 * k + 1) / 2))) = _
      split_ifs with h0
      · omega
      · rw [show (2 * k + 1) / 2 = k by omega]
    rw [hseq]; dsimp [stepCod]; split_ifs with hv
    · exact hv
    · exact ⟨Classical.choose (h₂ (seq (2 * k + 1)).dom),
        PartialMono.mem_dom_addVertex_self _ _ _ _ _ _,
        PartialMono.addVertex_apply_self _ _ _ _ _ _⟩
  -- Step 3: pass to the limit bimorphism, which agrees with `st₀` on `A`.
  obtain ⟨F, hF, hF_eq⟩ :=
    exists_bimorphism_of_chain seq hsucc_dom hsucc_agree hcover_dom hcover_cod
  refine ⟨F, hF, fun x ↦ ?_⟩
  rw [hF_eq 0 x.1 x.2]
  exact hg₀ x.1 (Finset.mem_coe.mp x.2)

end RadoBimorphisms

/-- Negative witness: the `4`-cycle `cycleGraph 4` is not `HH`-homogeneous. -/
theorem not_isHHHomogeneous_cycleGraph_four : ¬ (cycleGraph 4).IsHHHomogeneous := by
  intro h
  let C₄ := cycleGraph 4
  let A : Finset (Fin 4) := {0, 2}
  let f : C₄.induce (A : Set (Fin 4)) →g C₄ :=
    { toFun := fun x ↦ if x.1 = 0 then 0 else 1
      map_rel' := fun {x y} hadj ↦ by
        have hadj' : C₄.Adj x.1 y.1 := hadj
        have hx := x.2; have hy := y.2
        simp only [A, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx hy
        rcases hx with hx | hx <;> rcases hy with hy | hy <;>
          simp only [hx, hy] at hadj' <;>
          exact absurd hadj' (by decide) }
  obtain ⟨F, hF⟩ := h A f
  have h0 : F 0 = 0 := by simpa [f] using hF ⟨0, by simp [A]⟩
  have h2 : F 2 = 1 := by simpa [f] using hF ⟨2, by simp [A]⟩
  have ha0 : C₄.Adj (F 1) 0 := by
    have := F.map_adj (show C₄.Adj 1 0 by decide); rwa [h0] at this
  have ha2 : C₄.Adj (F 1) 1 := by
    have := F.map_adj (show C₄.Adj 1 2 by decide); rwa [h2] at this
  rcases (by decide : ∀ x : Fin 4, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3) (F 1) with
    h1 | h1 | h1 | h1 <;> (rw [h1] at ha0 ha2; exact absurd (And.intro ha0 ha2) (by decide))

/-! ### 4. Properties and Universality of `TauCeti.radoGraph` -/

section RadoUniversality

open TauCeti (radoGraph hasExtensionProperty_radoGraph)

/-- The Rado graph `TauCeti.radoGraph` satisfies property `(△)`. -/
theorem hasConeProperty_radoGraph : radoGraph.HasConeProperty :=
  HasExtensionProperty.hasConeProperty hasExtensionProperty_radoGraph

/-- The Rado graph `TauCeti.radoGraph` satisfies property `(∴)`. -/
theorem hasCoConeProperty_radoGraph : radoGraph.HasCoConeProperty :=
  HasExtensionProperty.hasCoConeProperty hasExtensionProperty_radoGraph

/-- The Rado graph `TauCeti.radoGraph` is `IA`-homogeneous (ultrahomogeneous). -/
theorem isIAHomogeneous_radoGraph : radoGraph.IsIAHomogeneous :=
  HasExtensionProperty.isIAHomogeneous hasExtensionProperty_radoGraph

/-- The Rado graph `TauCeti.radoGraph` is `MB`-homogeneous. -/
theorem isMBHomogeneous_radoGraph : radoGraph.IsMBHomogeneous :=
  IsMBHomogeneous.of_hasConeProperty_and_hasCoConeProperty
    hasConeProperty_radoGraph hasCoConeProperty_radoGraph

/-- The Rado graph `TauCeti.radoGraph` is `HH`-homogeneous. -/
theorem isHHHomogeneous_radoGraph : radoGraph.IsHHHomogeneous :=
  IsMBHomogeneous.isHHHomogeneous isMBHomogeneous_radoGraph

private structure PartialEmb {U W : Type*} (G₁ : SimpleGraph U) (G₂ : SimpleGraph W) where
  dom : Finset U
  toFun : U → W
  injOn : Set.InjOn toFun dom
  map_adj_iff : ∀ u ∈ dom, ∀ v ∈ dom, G₁.Adj u v ↔ G₂.Adj (toFun u) (toFun v)

private noncomputable def PartialEmb.extendRado {W : Type*} [DecidableEq W]
    (H : SimpleGraph W) (st : PartialEmb H radoGraph) (w : W) : PartialEmb H radoGraph :=
  if hw : w ∈ st.dom then st else
    let prev := st.dom.equivFin.symm
    let a : Fin st.dom.card → ℕ := fun i ↦ st.toFun (prev i).1
    let p : Fin st.dom.card → Prop := fun i ↦ H.Adj w (prev i).1
    have hp : ∀ i j, a i = a j → (p i ↔ p j) := fun i j hij ↦ by
      have hij' : (prev i).1 = (prev j).1 := st.injOn (prev i).2 (prev j).2 hij
      simp [p, hij']
    let ex := hasExtensionProperty_radoGraph.exists_adj_iff a p hp
    let z := Classical.choose ex
    have hz := Classical.choose_spec ex
    { dom := insert w st.dom
      toFun := fun x ↦ if x = w then z else st.toFun x
      injOn := by
        intro x hx y hy hxy
        rcases Finset.mem_insert.mp (Finset.mem_coe.mp hx) with rfl | hxS <;>
          rcases Finset.mem_insert.mp (Finset.mem_coe.mp hy) with rfl | hyS
        · rfl
        · simp only [↓reduceIte, show y ≠ x from fun h ↦ hw (h ▸ hyS)] at hxy
          let i := st.dom.equivFin ⟨y, hyS⟩
          exact absurd hxy.symm (by simpa [a, prev, i, z] using (hz.1 i).symm)
        · simp only [↓reduceIte, show x ≠ y from fun h ↦ hw (h ▸ hxS)] at hxy
          let i := st.dom.equivFin ⟨x, hxS⟩
          exact absurd hxy (by simpa [a, prev, i, z] using (hz.1 i).symm)
        · simp only [show x ≠ w from fun h ↦ hw (h ▸ hxS),
            show y ≠ w from fun h ↦ hw (h ▸ hyS), ↓reduceIte] at hxy
          exact st.injOn hxS hyS hxy
      map_adj_iff := by
        intro u hu v hv
        rcases Finset.mem_insert.mp hu with rfl | huS <;>
          rcases Finset.mem_insert.mp hv with rfl | hvS
        · simp
        · simp only [↓reduceIte, show v ≠ u from fun h ↦ hw (h ▸ hvS)]
          let i := st.dom.equivFin ⟨v, hvS⟩
          simpa [a, p, prev, i, z] using (hz.2 i).symm
        · simp only [show u ≠ v from fun h ↦ hw (h ▸ huS), ↓reduceIte]
          let i := st.dom.equivFin ⟨u, huS⟩
          have hadj := (hz.2 i).symm
          rw [radoGraph.adj_comm] at hadj
          simpa [a, p, prev, i, z, H.adj_comm] using hadj
        · simp only [show u ≠ w from fun h ↦ hw (h ▸ huS),
            show v ≠ w from fun h ↦ hw (h ▸ hvS), ↓reduceIte]
          exact st.map_adj_iff u huS v hvS }

/-- Every countable simple graph embeds into `TauCeti.radoGraph` as an induced subgraph. -/
theorem nonempty_embedding_radoGraph_of_countable {W : Type*} [Countable W]
    (H : SimpleGraph W) : Nonempty (H ↪g radoGraph) := by
  classical
  rcases isEmpty_or_nonempty W with hW | _
  · exact ⟨⟨Function.Embedding.ofIsEmpty, fun {a} ↦ isEmptyElim a⟩⟩
  obtain ⟨enum, henum⟩ := exists_surjective_nat W
  -- Step 1: iterate `PartialEmb.extendRado` along an enumeration `ℕ → W`.
  let seq : ℕ → PartialEmb H radoGraph :=
    Nat.rec ⟨∅, fun _ ↦ 0, by simp, by simp⟩ fun n st ↦ st.extendRado H (enum n)
  have hstep_sub : ∀ (st : PartialEmb H radoGraph) (w : W),
      st.dom ⊆ (st.extendRado H w).dom := fun st w ↦ by
    dsimp [PartialEmb.extendRado]; split_ifs
    · exact Finset.Subset.rfl
    · exact Finset.subset_insert w _
  have hstep_agree : ∀ (st : PartialEmb H radoGraph) (w x : W),
      x ∈ st.dom → (st.extendRado H w).toFun x = st.toFun x := fun st w x hx ↦ by
    dsimp [PartialEmb.extendRado]; split_ifs with hw
    · rfl
    · simp [show x ≠ w from fun h ↦ hw (h ▸ hx)]
  have hmono : ∀ {m n : ℕ}, m ≤ n → (seq m).dom ⊆ (seq n).dom :=
    seq_mono_step (fun k ↦ (seq k).dom) fun _ ↦ hstep_sub _ _
  have hagree : ∀ {m n : ℕ}, m ≤ n → ∀ x ∈ (seq m).dom,
      (seq n).toFun x = (seq m).toFun x :=
    seq_agree_step (fun k ↦ (seq k).dom) (fun k ↦ (seq k).toFun) hmono fun k x hx ↦
      hstep_agree (seq k) (enum k) x hx
  have hcover : ∀ w : W, ∃ n : ℕ, w ∈ (seq n).dom := fun w ↦ by
    obtain ⟨n, hn⟩ := henum w
    refine ⟨n + 1, ?_⟩
    change w ∈ ((seq n).extendRado H (enum n)).dom
    rw [hn]; dsimp [PartialEmb.extendRado]; split_ifs with hw
    · exact hw
    · exact Finset.mem_insert_self w _
  -- Step 2: take the limit embedding and verify injectivity and induced-edge equivalence.
  let embFun : W → ℕ := fun w ↦ (seq (Classical.choose (hcover w))).toFun w
  have hemb_eq : ∀ (n : ℕ) (w : W), w ∈ (seq n).dom → embFun w = (seq n).toFun w :=
    limit_eq_of_mem (fun n ↦ (seq n).dom) (fun n ↦ (seq n).toFun) hagree
      (fun w ↦ Classical.choose (hcover w)) (fun w ↦ Classical.choose_spec (hcover w))
  have hemb_inj : Function.Injective embFun := fun u v huv ↦ by
    let N := max (Classical.choose (hcover u)) (Classical.choose (hcover v))
    have huN : u ∈ (seq N).dom := hmono (le_max_left _ _) (Classical.choose_spec (hcover u))
    have hvN : v ∈ (seq N).dom := hmono (le_max_right _ _) (Classical.choose_spec (hcover v))
    rw [hemb_eq N u huN, hemb_eq N v hvN] at huv
    exact (seq N).injOn huN hvN huv
  refine ⟨⟨⟨embFun, hemb_inj⟩, fun {u v} ↦ ?_⟩⟩
  change radoGraph.Adj (embFun u) (embFun v) ↔ H.Adj u v
  let N := max (Classical.choose (hcover u)) (Classical.choose (hcover v))
  have huN : u ∈ (seq N).dom := hmono (le_max_left _ _) (Classical.choose_spec (hcover u))
  have hvN : v ∈ (seq N).dom := hmono (le_max_right _ _) (Classical.choose_spec (hcover v))
  rw [hemb_eq N u huN, hemb_eq N v hvN]
  exact ((seq N).map_adj_iff u huN v hvN).symm

/-- Every finite simple graph embeds into `TauCeti.radoGraph` as an induced subgraph. -/
theorem nonempty_embedding_radoGraph {n : ℕ} (H : SimpleGraph (Fin n)) :
    Nonempty (H ↪g radoGraph) :=
  nonempty_embedding_radoGraph_of_countable H

end RadoUniversality

end SimpleGraph

end PaperLib
