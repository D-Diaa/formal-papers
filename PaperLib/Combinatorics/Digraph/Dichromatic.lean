module

public import PaperLib.Combinatorics.Digraph.Copy
public import PaperLib.Combinatorics.Digraph.Domination
public import PaperLib.GroupTheory.GeometricGroupTheory.GraphMinor

import Mathlib.Data.Finset.Max

/-!
# Dichromatic Number, Greedy Dicoloring, Dipolar Sets, and Criticality

This module develops general structural and extremal theory for acyclic vertex colorings
(dicolorings) and the dichromatic number (`Digraph.echromaticNumber`, `Digraph.chromaticNumber`) on
canonical `Digraph V` carriers:

1. **Bidirected equivalence and Neumann-Lara's planar conjecture**:
   exact agreement `(G.toDigraph).echromaticNumber = G.chromaticNumber` for bidirected simple
   graphs; transfer from proper colorings of the inclusive underlying graph; and the open
   Neumann-Lara planar two-color conjecture (`Digraph.NeumannLaraPlanarConjecture`).
2. **Strong-component acyclicity, disjoint-union, union-subadditivity, and dipolar-set reductions**:
   characterization of acyclicity via strongly connected components
   (`Digraph.isAcyclic_iff_forall_scc`), disjoint-sum formulas
   (`Digraph.acyclicColorable_sum_iff`, `Digraph.echromaticNumber_sum`), binary union
   subadditivity (`Digraph.acyclicColorable_of_union`), and dipolar vertex sets
   (`Digraph.IsDipolarSet`, `Digraph.acyclicColorable_of_isDipolarSet`).
3. **One-vertex extension, degree invariants, greedy dicoloring, and dicriticality**:
   the source/sink one-vertex extension principle
   (`Digraph.acyclicColorable_of_induce_compl_singleton`), vertex degree extrema
   (`Digraph.minVertexDegree`, `Digraph.maxVertexDegree`, `Digraph.maxMinDegree`,
   `Digraph.maxMaxDegree`, `Digraph.IsOutInRegular`), greedy upper bounds
   `D.chromaticNumber ≤ D.maxMinDegree + 1 ≤ D.maxMaxDegree + 1`, the connected non-regular bound
   `Digraph.acyclicColorable_of_preconnected_exists_minVertexDegree_lt`, and arc-dicritical /
   vertex-dicritical digraphs (`Digraph.IsDicritical`, `Digraph.IsVertexDicritical`) with minimum
   outdegree and indegree lower bounds.

## Main declarations

- `SimpleGraph.isAcyclicColoring_toDigraph_iff`, `SimpleGraph.acyclicColorable_toDigraph_iff`,
  `SimpleGraph.echromaticNumber_toDigraph`, `SimpleGraph.chromaticNumber_toDigraph`,
  `Digraph.acyclicColorable_of_toSimpleGraphInclusive_colorable`,
  `Digraph.IsOrientationOf.acyclicColorable_of_colorable`
- `Digraph.NeumannLaraPlanarConjecture`, `Digraph.NeumannLaraPlanarConjecture.acyclicColorable_two`,
  `Digraph.NeumannLaraPlanarConjecture.chromaticNumber_le_two`
- `Digraph.isAcyclic_iff_forall_scc`,
  `Digraph.acyclicColorable_sum_iff`, `Digraph.echromaticNumber_sum`,
  `Digraph.acyclicColorable_of_union`,
  `Digraph.IsDipolarSet`, `Digraph.acyclicColorable_of_isDipolarSet`
- `Digraph.acyclicColorable_of_induce_compl_singleton`, `Digraph.minVertexDegree`,
  `Digraph.maxVertexDegree`, `Digraph.maxMinDegree`, `Digraph.maxMaxDegree`,
  `Digraph.IsOutInRegular`, `Digraph.acyclicColorable_maxMinDegree_add_one`,
  `Digraph.chromaticNumber_le_maxMinDegree_add_one`,
  `Digraph.chromaticNumber_le_maxMaxDegree_add_one`,
  `Digraph.acyclicColorable_induce_compl_of_preconnected`,
  `Digraph.acyclicColorable_of_preconnected_exists_minVertexDegree_lt`,
  `Digraph.chromaticNumber_le_maxMaxDegree_of_not_isOutInRegular`
- `Digraph.IsDicritical`, `Digraph.IsVertexDicritical`,
  `Digraph.IsVertexDicritical.le_outDegree_add_one`,
  `Digraph.IsVertexDicritical.le_inDegree_add_one`
-/

@[expose] public section

open Finset Function Relation

namespace SimpleGraph
section BidirectedDichromatic
variable {V : Type*}

/-- A vertex map `c : V → α` is an acyclic coloring of the bidirected digraph `G.toDigraph` if and
only if it assigns distinct colors to adjacent vertices of `G`. -/
theorem isAcyclicColoring_toDigraph_iff (G : SimpleGraph V) {α : Type*} (c : V → α) :
    G.toDigraph.IsAcyclicColoring c ↔ ∀ ⦃u v : V⦄, G.Adj u v → c u ≠ c v := by
  rw [Digraph.isAcyclicColoring_iff]
  constructor
  · intro hc u v hadj heq
    have h1 : (G.toDigraph.induce (c ⁻¹' {c u})).Adj ⟨u, rfl⟩ ⟨v, heq.symm⟩ :=
      Digraph.induce_adj.mpr hadj
    have h2 : (G.toDigraph.induce (c ⁻¹' {c u})).Adj ⟨v, heq.symm⟩ ⟨u, rfl⟩ :=
      Digraph.induce_adj.mpr hadj.symm
    exact hc (c u) ⟨u, rfl⟩ (.tail (.single h1) h2)
  · intro hproper a
    have hbot : G.toDigraph.induce (c ⁻¹' {a}) = ⊥ := by
      ext x y
      simp only [Digraph.induce_adj, toDigraph_adj, Digraph.bot_adj, iff_false]
      exact fun hadj ↦ hproper hadj (x.2.trans y.2.symm)
    rw [hbot]
    exact Digraph.isAcyclic_bot

/-- The bidirected digraph `G.toDigraph` is `n`-acyclically colorable if and only if `G` is
properly `n`-colorable. -/
@[simp]
theorem acyclicColorable_toDigraph_iff (G : SimpleGraph V) (n : ℕ) :
    G.toDigraph.AcyclicColorable n ↔ G.Colorable n := by
  rw [Digraph.acyclicColorable_iff]
  exact ⟨fun ⟨c, hc⟩ ↦ ⟨Coloring.mk c fun hadj ↦ (G.isAcyclicColoring_toDigraph_iff c).mp hc hadj⟩,
    fun ⟨c⟩ ↦ ⟨c, (G.isAcyclicColoring_toDigraph_iff c).mpr fun _ _ hadj ↦ c.valid hadj⟩⟩

/-- The extended dichromatic number of `G.toDigraph` equals the chromatic number of `G`. -/
@[simp]
theorem echromaticNumber_toDigraph (G : SimpleGraph V) :
    G.toDigraph.echromaticNumber = G.chromaticNumber := by
  apply le_antisymm
  · by_cases htop : G.chromaticNumber = ⊤
    · exact htop ▸ le_top
    · have hcol := SimpleGraph.colorable_of_chromaticNumber_ne_top htop
      rw [← ENat.natCast_toNat htop, Digraph.echromaticNumber_le_iff_acyclicColorable,
        G.acyclicColorable_toDigraph_iff]
      exact hcol
  · refine Digraph.le_echromaticNumber_iff_acyclicColorable.mpr fun n hn ↦ ?_
    exact ((G.acyclicColorable_toDigraph_iff n).mp hn).chromaticNumber_le

/-- The `ℕ`-valued dichromatic number of `G.toDigraph` equals `G.chromaticNumber.toNat`. -/
@[simp]
theorem chromaticNumber_toDigraph (G : SimpleGraph V) :
    G.toDigraph.chromaticNumber = G.chromaticNumber.toNat := by
  rw [Digraph.chromaticNumber_def, echromaticNumber_toDigraph]

end BidirectedDichromatic
end SimpleGraph

namespace Digraph
section UnderlyingAndPlanarConjecture
variable {V : Type*}

/-- Every proper `n`-coloring of the inclusive underlying simple graph of a loopless digraph `D`
yields an `n`-acyclic coloring of `D`. -/
theorem acyclicColorable_of_toSimpleGraphInclusive_colorable {D : Digraph V} (hD : D.IsLoopless)
    {n : ℕ} (hcol : D.toSimpleGraphInclusive.Colorable n) : D.AcyclicColorable n := by
  have hle : D ≤ D.toSimpleGraphInclusive.toDigraph := by
    have hle' := (toSimpleGraphInclusive_le_iff (D := D) (G := D.toSimpleGraphInclusive)).mp le_rfl
    rwa [isLoopless_iff_loopless_eq.mp hD] at hle'
  exact ((D.toSimpleGraphInclusive.acyclicColorable_toDigraph_iff n).mpr hcol).anti hle

/-- Every orientation `D` of an `n`-colorable simple graph `G` is `n`-acyclically colorable. -/
theorem IsOrientationOf.acyclicColorable_of_colorable {D : Digraph V} {G : SimpleGraph V}
    (hD : D.IsOrientationOf G) {n : ℕ} (hcol : G.Colorable n) : D.AcyclicColorable n :=
  acyclicColorable_of_toSimpleGraphInclusive_colorable hD.isLoopless
    (hD.toSimpleGraphInclusive_eq.symm ▸ hcol)

/-- **Neumann-Lara's Planar Two-Color Conjecture** (Neumann-Lara 1982): every orientation of a
finite Wagner-planar simple graph has dichromatic number at most `2` (`AcyclicColorable 2`). -/
def NeumannLaraPlanarConjecture : Prop :=
  ∀ (U : Type) [Finite U] (G : SimpleGraph U) (D : Digraph U),
    G.IsWagnerPlanar → D.IsOrientationOf G → D.AcyclicColorable 2

lemma neumannLaraPlanarConjecture_def :
    NeumannLaraPlanarConjecture =
      ∀ (U : Type) [Finite U] (G : SimpleGraph U) (D : Digraph U),
        G.IsWagnerPlanar → D.IsOrientationOf G → D.AcyclicColorable 2 := rfl

@[simp, grind =]
theorem neumannLaraPlanarConjecture_iff :
    NeumannLaraPlanarConjecture ↔
      ∀ (U : Type) [Finite U] (G : SimpleGraph U) (D : Digraph U),
        G.IsWagnerPlanar → D.IsOrientationOf G → D.AcyclicColorable 2 := .rfl

/-- Universe-polymorphic elimination of `Digraph.NeumannLaraPlanarConjecture` yielding
`D.AcyclicColorable 2` for any orientation `D` of a finite Wagner-planar graph `G`. -/
theorem NeumannLaraPlanarConjecture.acyclicColorable_two [Finite V]
    (hNL : NeumannLaraPlanarConjecture) {G : SimpleGraph V} {D : Digraph V}
    (hG : G.IsWagnerPlanar) (hD : D.IsOrientationOf G) : D.AcyclicColorable 2 := by
  let e : V ≃ Fin (Nat.card V) := Finite.equivFin V
  let G' : SimpleGraph (Fin (Nat.card V)) := G.comap e.symm
  let D' : Digraph (Fin (Nat.card V)) := D.mapEquiv e
  have hisoG : G' ≃g G := SimpleGraph.Iso.comap e.symm G
  have hG' : G'.IsWagnerPlanar := by
    refine ⟨fun h5 ↦ hG.1 ((SimpleGraph.Iso.isMinor_congr_right hisoG).mp h5),
      fun h33 ↦ hG.2 ((SimpleGraph.Iso.isMinor_congr_right hisoG).mp h33)⟩
  have hD'_or : D'.IsOriented := (D.isoMapEquiv e).isOriented_iff.mp hD.isOriented
  have hD'_ug : D'.toSimpleGraphInclusive = G' := by
    ext x y
    simp only [toSimpleGraphInclusive, SimpleGraph.fromRel_adj, D', G']
    rw [mapEquiv_adj, SimpleGraph.comap_adj]
    have hxy : e.symm x ≠ e.symm y ↔ x ≠ y := e.symm.injective.ne_iff
    rw [← hxy]
    exact (congrArg (fun H : SimpleGraph V ↦ H.Adj (e.symm x) (e.symm y))
      hD.toSimpleGraphInclusive_eq).to_iff
  have hcol' : D'.AcyclicColorable 2 := hNL (Fin (Nat.card V)) G' D' hG' ⟨hD'_or, hD'_ug⟩
  exact (D.isoMapEquiv e).acyclicColorable_iff.mpr hcol'

/-- Under `Digraph.NeumannLaraPlanarConjecture`, every orientation of a finite Wagner-planar graph
has dichromatic number at most `2`. -/
theorem NeumannLaraPlanarConjecture.chromaticNumber_le_two [Finite V]
    (hNL : NeumannLaraPlanarConjecture) {G : SimpleGraph V} {D : Digraph V}
    (hG : G.IsWagnerPlanar) (hD : D.IsOrientationOf G) : D.chromaticNumber ≤ 2 :=
  (chromaticNumber_le_iff_acyclicColorable hD.isLoopless).mpr (hNL.acyclicColorable_two hG hD)

end UnderlyingAndPlanarConjecture

section SCCSumAndDipolar
variable {V W : Type*}

private lemma not_transGen_self_of_forwardClosed {U : Type*} {H : Digraph U} {T : Set U}
    (hclosed : ∀ ⦃u v : U⦄, H.Adj u v → u ∈ T → v ∈ T)
    (hT : (H.induce T).IsAcyclic) {x : U} (hx : x ∈ T) : ¬ TransGen H.Adj x x := by
  intro htr
  have hlift : ∀ {b : U}, TransGen H.Adj x b →
      ∃ hb : b ∈ T, TransGen (H.induce T).Adj ⟨x, hx⟩ ⟨b, hb⟩ := by
    intro b h
    induction h with
    | single hadj => exact ⟨hclosed hadj hx, .single (induce_adj.mpr hadj)⟩
    | tail _ hadj ih =>
      obtain ⟨hy, hty⟩ := ih
      exact ⟨hclosed hadj hy, .tail hty (induce_adj.mpr hadj)⟩
  obtain ⟨_, htr'⟩ := hlift htr
  exact hT ⟨x, hx⟩ htr'

private lemma isAcyclic_of_forwardClosed_induce {U : Type*} {H : Digraph U} {T : Set U}
    (hclosed : ∀ ⦃u v : U⦄, H.Adj u v → u ∈ T → v ∈ T)
    (hT : (H.induce T).IsAcyclic) (hTc : (H.induce Tᶜ).IsAcyclic) : H.IsAcyclic := by
  intro x htr
  by_cases hx : x ∈ T
  · exact not_transGen_self_of_forwardClosed hclosed hT hx htr
  · have hclosed_rev : ∀ ⦃u v : U⦄, H.reverse.Adj u v → u ∈ Tᶜ → v ∈ Tᶜ :=
      fun _ _ hadj hu hv ↦ hu (hclosed hadj hv)
    have hTc_rev : (H.reverse.induce Tᶜ).IsAcyclic := by
      rw [← reverse_induce, isAcyclic_reverse_iff]; exact hTc
    exact not_transGen_self_of_forwardClosed hclosed_rev hTc_rev hx (transGen_reverse_iff.mpr htr)

/-- A digraph `D` is acyclic if and only if every strongly connected component of `D` induces an
acyclic subdigraph. -/
theorem isAcyclic_iff_forall_scc {D : Digraph V} :
    D.IsAcyclic ↔ ∀ C : D.SCC, (D.induce C.carrier).IsAcyclic := by
  refine ⟨fun hD C ↦ hD.induce C.carrier, fun h v hv ↦ ?_⟩
  let C : D.SCC := D.toSCC v
  have hvC : v ∈ C.carrier := SCC.mem_carrier_self D v
  have hlift : ∀ {b : V}, TransGen D.Adj v b → ReflTransGen D.Adj b v →
      (hb : b ∈ C.carrier) → TransGen (D.induce C.carrier).Adj ⟨v, hvC⟩ ⟨b, hb⟩ := by
    intro b hvb hbv hb
    induction hvb with
    | single hadj => exact .single (induce_adj.mpr hadj)
    | @tail y z hv_y hyz ih =>
      have hy_v : ReflTransGen D.Adj y v := .head hyz hbv
      have hyC : y ∈ C.carrier :=
        SCC.mem_carrier_of_reflTransGen_between hvC hvC hv_y.to_reflTransGen hy_v
      exact .tail (ih hy_v hyC) (induce_adj.mpr hyz)
  exact h C ⟨v, hvC⟩ (hlift hv .refl hvC)

/-- A disjoint sum `D₁.sum D₂` is `n`-acyclically colorable if and only if both summands are
`n`-acyclically colorable. -/
@[simp]
theorem acyclicColorable_sum_iff {D₁ : Digraph V} {D₂ : Digraph W} {n : ℕ} :
    (D₁.sum D₂).AcyclicColorable n ↔ D₁.AcyclicColorable n ∧ D₂.AcyclicColorable n := by
  refine ⟨fun ⟨c, hc⟩ ↦
    ⟨⟨c ∘ Sum.inl, fun i ↦ by
        let φ : (D₁.induce ((c ∘ Sum.inl) ⁻¹' {i})).Hom ((D₁.sum D₂).induce (c ⁻¹' {i})) :=
          ⟨fun x ↦ ⟨.inl x.1, x.2⟩,
            fun {a b} hadj ↦ induce_adj.mpr ((sum_adj_inl_inl D₁ D₂ _ _).mpr (induce_adj.mp hadj))⟩
        exact φ.isAcyclic_of_codomain (hc i)⟩,
     ⟨c ∘ Sum.inr, fun i ↦ by
        let φ : (D₂.induce ((c ∘ Sum.inr) ⁻¹' {i})).Hom ((D₁.sum D₂).induce (c ⁻¹' {i})) :=
          ⟨fun x ↦ ⟨.inr x.1, x.2⟩,
            fun {a b} hadj ↦ induce_adj.mpr ((sum_adj_inr_inr D₁ D₂ _ _).mpr (induce_adj.mp hadj))⟩
        exact φ.isAcyclic_of_codomain (hc i)⟩⟩,
    fun ⟨⟨c₁, hc₁⟩, ⟨c₂, hc₂⟩⟩ ↦ ⟨Sum.elim c₁ c₂, fun i ↦ ?_⟩⟩
  let H := (D₁.sum D₂).induce (Sum.elim c₁ c₂ ⁻¹' {i})
  let T : Set (Sum.elim c₁ c₂ ⁻¹' {i}) := {x | Sum.isLeft x.1 = true}
  refine isAcyclic_of_forwardClosed_induce (T := T)
    (fun x y hxy hx ↦ by
      rcases x with ⟨u | w, _⟩
      · rcases y with ⟨u' | w', _⟩
        · rfl
        · exact False.elim (sum_adj_inl_inr D₁ D₂ u w' (induce_adj.mp hxy))
      · simp [T] at hx) ?_ ?_
  · let φ : (H.induce T).Hom (D₁.induce (c₁ ⁻¹' {i})) :=
      ⟨fun z ↦ match h : z.1.1 with
        | .inl u => ⟨u, by have hz : Sum.elim c₁ c₂ z.1.1 = i := z.1.2; rw [h] at hz; exact hz⟩
        | .inr w => False.elim (by
            have ht : Sum.isLeft z.1.1 = true := z.2
            rw [h] at ht; cases ht),
        fun {a b} hadj ↦ by
          rcases a with ⟨⟨ua | wa, ha₁⟩, ha₂⟩
          · rcases b with ⟨⟨ub | wb, hb₁⟩, hb₂⟩
            · exact induce_adj.mpr ((sum_adj_inl_inl D₁ D₂ ua ub).mp
                (induce_adj.mp (induce_adj.mp hadj)))
            · simp [T] at hb₂
          · simp [T] at ha₂⟩
    exact φ.isAcyclic_of_codomain (hc₁ i)
  · let φ : (H.induce Tᶜ).Hom (D₂.induce (c₂ ⁻¹' {i})) :=
      ⟨fun z ↦ match h : z.1.1 with
        | .inr w => ⟨w, by have hz : Sum.elim c₁ c₂ z.1.1 = i := z.1.2; rw [h] at hz; exact hz⟩
        | .inl u => False.elim (by
            have ht : ¬ Sum.isLeft z.1.1 = true := z.2
            rw [h] at ht; exact ht rfl),
        fun {a b} hadj ↦ by
          rcases a with ⟨⟨ua | wa, ha₁⟩, ha₂⟩
          · simp [T] at ha₂
          · rcases b with ⟨⟨ub | wb, hb₁⟩, hb₂⟩
            · simp [T] at hb₂
            · exact induce_adj.mpr ((sum_adj_inr_inr D₁ D₂ wa wb).mp
                (induce_adj.mp (induce_adj.mp hadj)))⟩
    exact φ.isAcyclic_of_codomain (hc₂ i)

/-- The extended dichromatic number of a disjoint sum `D₁.sum D₂` is the maximum of the extended
dichromatic numbers of `D₁` and `D₂`. -/
@[simp]
theorem echromaticNumber_sum (D₁ : Digraph V) (D₂ : Digraph W) :
    (D₁.sum D₂).echromaticNumber = max D₁.echromaticNumber D₂.echromaticNumber := by
  apply le_antisymm
  · by_cases htop : max D₁.echromaticNumber D₂.echromaticNumber = ⊤
    · exact htop ▸ le_top
    · obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp htop
      rw [← hn, echromaticNumber_le_iff_acyclicColorable, acyclicColorable_sum_iff]
      have h1 : D₁.echromaticNumber ≤ n := hn ▸ le_max_left _ _
      have h2 : D₂.echromaticNumber ≤ n := hn ▸ le_max_right _ _
      exact ⟨echromaticNumber_le_iff_acyclicColorable.mp h1,
        echromaticNumber_le_iff_acyclicColorable.mp h2⟩
  · refine max_le ?_ ?_ <;>
      refine le_echromaticNumber_iff_acyclicColorable.mpr fun n hn ↦
        echromaticNumber_le_iff_acyclicColorable.mpr ?_
    · exact (acyclicColorable_sum_iff.mp hn).1
    · exact (acyclicColorable_sum_iff.mp hn).2

/-- Subadditivity of acyclic colorability over a binary vertex cover `A ∪ B = Set.univ`. -/
theorem acyclicColorable_of_union {D : Digraph V} {A B : Set V} {a b : ℕ}
    (hcov : ∀ v : V, v ∈ A ∨ v ∈ B) (hA : (D.induce A).AcyclicColorable a)
    (hB : (D.induce B).AcyclicColorable b) : D.AcyclicColorable (a + b) := by
  classical
  obtain ⟨cA, hcA⟩ := hA
  obtain ⟨cB, hcB⟩ := hB
  let c : V → Fin (a + b) := fun v ↦
    if hv : v ∈ A then Fin.castAdd b (cA ⟨v, hv⟩)
    else Fin.natAdd a (cB ⟨v, (hcov v).resolve_left hv⟩)
  refine ⟨c, fun k ↦ ?_⟩
  by_cases hk : k.1 < a
  · let k₀ : Fin a := ⟨k.1, hk⟩
    have hmemA : ∀ x : c ⁻¹' {k}, x.1 ∈ A := by
      intro x
      by_contra hxA
      have hck : c x.1 = k := x.2
      simp only [c, hxA, ↓reduceDIte] at hck
      have hge : a ≤ (Fin.natAdd a (cB ⟨x.1, (hcov x.1).resolve_left hxA⟩)).1 := by simp
      rw [hck] at hge; omega
    let φ : (D.induce (c ⁻¹' {k})).Hom ((D.induce A).induce (cA ⁻¹' {k₀})) :=
      ⟨fun x ↦ ⟨⟨x.1, hmemA x⟩, by
          have hck : c x.1 = k := x.2
          have hxA := hmemA x
          simp only [c, hxA, ↓reduceDIte] at hck
          have hv := congrArg Fin.val hck
          simp only [Fin.val_castAdd] at hv
          exact Fin.ext hv⟩,
        fun {p q} hadj ↦ by simp only [induce_adj] at hadj ⊢; exact hadj⟩
    exact φ.isAcyclic_of_codomain (hcA k₀)
  · have hk_lt : k.1 < a + b := k.2
    let k₁ : Fin b := ⟨k.1 - a, by omega⟩
    have hnotA : ∀ x : c ⁻¹' {k}, x.1 ∉ A := by
      intro x hxA
      have hck : c x.1 = k := x.2
      simp only [c, hxA, ↓reduceDIte] at hck
      have hlt : (Fin.castAdd b (cA ⟨x.1, hxA⟩)).1 < a := (cA ⟨x.1, hxA⟩).2
      rw [hck] at hlt; exact hk hlt
    let φ : (D.induce (c ⁻¹' {k})).Hom ((D.induce B).induce (cB ⁻¹' {k₁})) :=
      ⟨fun x ↦ ⟨⟨x.1, (hcov x.1).resolve_left (hnotA x)⟩, by
          have hck : c x.1 = k := x.2
          have hxA := hnotA x
          simp only [c, hxA, ↓reduceDIte] at hck
          have hv := congrArg Fin.val hck
          simp only [Fin.val_natAdd] at hv
          exact Fin.ext (by dsimp only [k₁]; omega)⟩,
        fun {p q} hadj ↦ by simp only [induce_adj] at hadj ⊢; exact hadj⟩
    exact φ.isAcyclic_of_codomain (hcB k₁)

/-- A vertex subset `S : Set V` of a digraph `D` is **dipolar** (Aboulker–Charbit–Naserasr 2021) if
for every vertex `x ∈ S`, either `D.outNeighborSet x ⊆ S` or `D.inNeighborSet x ⊆ S`. -/
def IsDipolarSet (D : Digraph V) (S : Set V) : Prop :=
  ∀ x ∈ S, D.outNeighborSet x ⊆ S ∨ D.inNeighborSet x ⊆ S

lemma isDipolarSet_def (D : Digraph V) (S : Set V) :
    D.IsDipolarSet S = ∀ x ∈ S, D.outNeighborSet x ⊆ S ∨ D.inNeighborSet x ⊆ S := rfl

@[simp, grind =]
theorem isDipolarSet_iff {D : Digraph V} {S : Set V} :
    D.IsDipolarSet S ↔ ∀ x ∈ S, D.outNeighborSet x ⊆ S ∨ D.inNeighborSet x ⊆ S := .rfl

/-- **Dipolar-set dicoloring extension** (Aboulker–Charbit–Naserasr 2021, Lemma 17): if `S` is a
dipolar set of `D` with `(D.induce S).AcyclicColorable c` and
`(D.induce Sᶜ).AcyclicColorable (2 * c)`, then `D.AcyclicColorable (2 * c)`. -/
theorem acyclicColorable_of_isDipolarSet {D : Digraph V} {S : Set V} {c : ℕ}
    (hS : D.IsDipolarSet S) (hcolS : (D.induce S).AcyclicColorable c)
    (hcolC : (D.induce Sᶜ).AcyclicColorable (2 * c)) : D.AcyclicColorable (2 * c) := by
  classical
  obtain ⟨fS, hfS⟩ := hcolS
  obtain ⟨fC, hfC⟩ := hcolC
  let S_in : Set V := {x ∈ S | D.inNeighborSet x ⊆ S}
  let g : V → Fin (2 * c) := fun v ↦
    if hv : v ∈ S then
      if v ∈ S_in then ⟨(fS ⟨v, hv⟩).1, by have := (fS ⟨v, hv⟩).2; omega⟩
      else ⟨c + (fS ⟨v, hv⟩).1, by have := (fS ⟨v, hv⟩).2; omega⟩
    else fC ⟨v, hv⟩
  refine ⟨g, fun k ↦ ?_⟩
  let H := D.induce (g ⁻¹' {k})
  by_cases hk : k.1 < c
  · let T : Set (g ⁻¹' {k}) := {x | x.1 ∉ S}
    refine isAcyclic_of_forwardClosed_induce (T := T)
      (fun u v huv hu hvS ↦ by
        have hvk : g v.1 = k := v.2
        have hv_in : v.1 ∈ S_in := by
          by_contra hnin
          simp only [g, hvS, ↓reduceDIte, hnin, ↓reduceIte] at hvk
          have hval := congrArg Fin.val hvk; dsimp at hval; omega
        exact hu (hv_in.2 (induce_adj.mp huv))) ?_ ?_
    · let φ : (H.induce T).Hom ((D.induce Sᶜ).induce (fC ⁻¹' {k})) :=
        ⟨fun z ↦ ⟨⟨z.1.1, z.2⟩, by
            change fC ⟨z.1.1, z.2⟩ = k
            have hgk : g z.1.1 = k := z.1.2
            have hnz : z.1.1 ∉ S := z.2
            simp only [g, hnz, ↓reduceDIte] at hgk
            exact hgk⟩,
          fun {a b} hadj ↦ by simp only [H, induce_adj] at hadj ⊢; exact hadj⟩
      exact φ.isAcyclic_of_codomain (hfC k)
    · let k₀ : Fin c := ⟨k.1, hk⟩
      let φ : (H.induce Tᶜ).Hom ((D.induce S).induce (fS ⁻¹' {k₀})) :=
        ⟨fun z ↦
          have hzS : z.1.1 ∈ S := not_not.mp z.2
          ⟨⟨z.1.1, hzS⟩, by
            change fS ⟨z.1.1, hzS⟩ = k₀
            have hgk : g z.1.1 = k := z.1.2
            by_cases hzin : z.1.1 ∈ S_in
            · simp only [g, hzS, ↓reduceDIte, hzin, ↓reduceIte] at hgk
              have hval := congrArg Fin.val hgk; dsimp at hval
              exact Fin.ext hval
            · simp only [g, hzS, ↓reduceDIte, hzin, ↓reduceIte] at hgk
              have hval := congrArg Fin.val hgk; dsimp at hval; omega⟩,
          fun {a b} hadj ↦ by simp only [H, induce_adj] at hadj ⊢; exact hadj⟩
      exact φ.isAcyclic_of_codomain (hfS k₀)
  · have hk_lt : k.1 < 2 * c := k.2
    let k₁ : Fin c := ⟨k.1 - c, by omega⟩
    let T : Set (g ⁻¹' {k}) := {x | x.1 ∈ S}
    refine isAcyclic_of_forwardClosed_induce (T := T)
      (fun u v huv huS ↦ by
        have huk : g u.1 = k := u.2
        have huS' : u.1 ∈ S := huS
        have hu_nin : u.1 ∉ S_in := by
          intro huin
          simp only [g, huS', ↓reduceDIte, huin, ↓reduceIte] at huk
          have hlt := (fS ⟨u.1, huS'⟩).2
          have hval := congrArg Fin.val huk; dsimp at hval; omega
        exact ((hS u.1 huS').resolve_right fun hin ↦ hu_nin ⟨huS', hin⟩) (induce_adj.mp huv)) ?_ ?_
    · let φ : (H.induce T).Hom ((D.induce S).induce (fS ⁻¹' {k₁})) :=
        ⟨fun z ↦ ⟨⟨z.1.1, z.2⟩, by
            change fS ⟨z.1.1, z.2⟩ = k₁
            have hgk : g z.1.1 = k := z.1.2
            have hzS : z.1.1 ∈ S := z.2
            by_cases hzin : z.1.1 ∈ S_in
            · simp only [g, hzS, ↓reduceDIte, hzin, ↓reduceIte] at hgk
              have hlt := (fS ⟨z.1.1, hzS⟩).2
              have hval := congrArg Fin.val hgk; dsimp at hval; omega
            · simp only [g, hzS, ↓reduceDIte, hzin, ↓reduceIte] at hgk
              have hval := congrArg Fin.val hgk; dsimp at hval
              exact Fin.ext (by dsimp only [k₁]; omega)⟩,
          fun {a b} hadj ↦ by simp only [H, induce_adj] at hadj ⊢; exact hadj⟩
      exact φ.isAcyclic_of_codomain (hfS k₁)
    · let φ : (H.induce Tᶜ).Hom ((D.induce Sᶜ).induce (fC ⁻¹' {k})) :=
        ⟨fun z ↦
          have hnz : z.1.1 ∉ S := z.2
          ⟨⟨z.1.1, hnz⟩, by
            change fC ⟨z.1.1, hnz⟩ = k
            have hgk : g z.1.1 = k := z.1.2
            simp only [g, hnz, ↓reduceDIte] at hgk
            exact hgk⟩,
          fun {a b} hadj ↦ by simp only [H, induce_adj] at hadj ⊢; exact hadj⟩
      exact φ.isAcyclic_of_codomain (hfC k)

end SCCSumAndDipolar

section GreedyDegreesAndCriticality
variable {V : Type*}

private lemma acyclicColorable_of_induce_compl_singleton_out {D : Digraph V} (hD : D.IsLoopless)
    {v₀ : V} {k : ℕ} (hcompl : (D.induce ({v₀}ᶜ : Set V)).AcyclicColorable k)
    (hfin_out : (D.outNeighborSet v₀).Finite) (hout_lt : (D.outNeighborSet v₀).ncard < k) :
    D.AcyclicColorable k := by
  classical
  obtain ⟨c', hc'⟩ := hcompl
  let N_sub : Set ({v₀}ᶜ : Set V) := {u | D.Adj v₀ u.1}
  have hfinN : N_sub.Finite := hfin_out.preimage Subtype.val_injective.injOn
  have hcardN : (c' '' N_sub).ncard < k := by
    refine (Set.ncard_image_le hfinN).trans_lt (lt_of_le_of_lt ?_ hout_lt)
    rw [← Set.ncard_image_of_injective N_sub Subtype.val_injective]
    exact Set.ncard_le_ncard (by rintro _ ⟨u, hu, rfl⟩; exact hu) hfin_out
  have hne_univ : (c' '' N_sub) ≠ Set.univ := by
    intro huniv
    rw [huniv, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin] at hcardN
    exact Nat.lt_irrefl k hcardN
  obtain ⟨a, ha_not⟩ := Set.nonempty_compl.mpr hne_univ
  let c : V → Fin k := fun v ↦ if hv : v = v₀ then a else c' ⟨v, hv⟩
  refine ⟨c, fun i ↦ ?_⟩
  let H := D.induce (c ⁻¹' {i})
  let T : Set (c ⁻¹' {i}) := {x | x.1 = v₀}
  refine isAcyclic_of_forwardClosed_induce (T := T)
    (fun p q hpq hp ↦ by
      exfalso
      have hadj : D.Adj v₀ q.1 := hp ▸ induce_adj.mp hpq
      have hneq : q.1 ≠ v₀ := (hD.ne_of_adj hadj).symm
      have hpi : c v₀ = i := hp ▸ p.2
      simp only [c, ↓reduceDIte] at hpi
      have hqi : c q.1 = i := q.2
      simp only [c, hneq, ↓reduceDIte] at hqi
      exact ha_not ⟨⟨q.1, hneq⟩, hadj, hqi.trans hpi.symm⟩) ?_ ?_
  · have hbot : H.induce T = ⊥ := by
      ext x y
      simp only [H, induce_adj, bot_adj, iff_false]
      intro hadj
      have hxy : x.1.1 = y.1.1 := x.2.trans y.2.symm
      exact hD.not_adj_self x.1.1 (hxy ▸ hadj)
    rw [hbot]; exact isAcyclic_bot
  · let φ : (H.induce Tᶜ).Hom ((D.induce ({v₀}ᶜ : Set V)).induce (c' ⁻¹' {i})) :=
      ⟨fun z ↦
        have hnz : z.1.1 ≠ v₀ := z.2
        ⟨⟨z.1.1, hnz⟩, by
          change c' ⟨z.1.1, hnz⟩ = i
          have hci : c z.1.1 = i := z.1.2
          simp only [c, hnz, ↓reduceDIte] at hci
          exact hci⟩,
        fun {x y} hadj ↦ by simp only [H, induce_adj] at hadj ⊢; exact hadj⟩
    exact φ.isAcyclic_of_codomain (hc' i)

/-- **One-vertex source/sink extension lemma**: if `D` is loopless, `D.induce {v₀}ᶜ` is
`k`-acyclically colorable, and `v₀` has either strictly fewer than `k` finite out-neighbors or
strictly fewer than `k` finite in-neighbors in `D`, then `D` is `k`-acyclically colorable. -/
theorem acyclicColorable_of_induce_compl_singleton {D : Digraph V} (hD : D.IsLoopless) {v₀ : V}
    {k : ℕ} (hcompl : (D.induce ({v₀}ᶜ : Set V)).AcyclicColorable k)
    (hdeg : ((D.outNeighborSet v₀).Finite ∧ (D.outNeighborSet v₀).ncard < k) ∨
      ((D.inNeighborSet v₀).Finite ∧ (D.inNeighborSet v₀).ncard < k)) :
    D.AcyclicColorable k := by
  rcases hdeg with ⟨hfin_out, hout_lt⟩ | ⟨hfin_in, hin_lt⟩
  · exact acyclicColorable_of_induce_compl_singleton_out hD hcompl hfin_out hout_lt
  · rw [← acyclicColorable_reverse_iff]
    have hcompl_rev : (D.reverse.induce ({v₀}ᶜ : Set V)).AcyclicColorable k := by
      rw [← reverse_induce, acyclicColorable_reverse_iff]; exact hcompl
    exact acyclicColorable_of_induce_compl_singleton_out (isLoopless_reverse_iff.mpr hD)
      hcompl_rev hfin_in hin_lt

/-- The minimum of the outdegree and indegree of a vertex `v` in a finite digraph `D`:
`d_min(v) = min(d^+(v), d^-(v))`. -/
noncomputable def minVertexDegree [Fintype V] (D : Digraph V) (v : V) : ℕ :=
  min (D.outDegree v) (D.inDegree v)

lemma minVertexDegree_def [Fintype V] (D : Digraph V) (v : V) :
    D.minVertexDegree v = min (D.outDegree v) (D.inDegree v) := rfl

@[simp]
theorem minVertexDegree_le_outDegree [Fintype V] (D : Digraph V) (v : V) :
    D.minVertexDegree v ≤ D.outDegree v := min_le_left _ _

@[simp]
theorem minVertexDegree_le_inDegree [Fintype V] (D : Digraph V) (v : V) :
    D.minVertexDegree v ≤ D.inDegree v := min_le_right _ _

/-- The maximum of the outdegree and indegree of a vertex `v` in a finite digraph `D`:
`d_max(v) = max(d^+(v), d^-(v))`. -/
noncomputable def maxVertexDegree [Fintype V] (D : Digraph V) (v : V) : ℕ :=
  max (D.outDegree v) (D.inDegree v)

lemma maxVertexDegree_def [Fintype V] (D : Digraph V) (v : V) :
    D.maxVertexDegree v = max (D.outDegree v) (D.inDegree v) := rfl

@[simp]
theorem outDegree_le_maxVertexDegree [Fintype V] (D : Digraph V) (v : V) :
    D.outDegree v ≤ D.maxVertexDegree v := le_max_left _ _

@[simp]
theorem inDegree_le_maxVertexDegree [Fintype V] (D : Digraph V) (v : V) :
    D.inDegree v ≤ D.maxVertexDegree v := le_max_right _ _

theorem minVertexDegree_le_maxVertexDegree [Fintype V] (D : Digraph V) (v : V) :
    D.minVertexDegree v ≤ D.maxVertexDegree v :=
  (min_le_left _ _).trans (le_max_left _ _)

/-- Maximum vertex min-degree `Δ_min(D) = sup_{v ∈ V} min(d^+(v), d^-(v))` (`0` on empty `V`). -/
noncomputable def maxMinDegree [Fintype V] (D : Digraph V) : ℕ :=
  Finset.univ.sup D.minVertexDegree

lemma maxMinDegree_def [Fintype V] (D : Digraph V) :
    D.maxMinDegree = Finset.univ.sup D.minVertexDegree := rfl

theorem minVertexDegree_le_maxMinDegree [Fintype V] (D : Digraph V) (v : V) :
    D.minVertexDegree v ≤ D.maxMinDegree :=
  Finset.le_sup (f := D.minVertexDegree) (Finset.mem_univ v)

/-- Maximum vertex max-degree `Δ_max(D) = sup_{v ∈ V} max(d^+(v), d^-(v))` (`0` on empty `V`). -/
noncomputable def maxMaxDegree [Fintype V] (D : Digraph V) : ℕ :=
  Finset.univ.sup D.maxVertexDegree

lemma maxMaxDegree_def [Fintype V] (D : Digraph V) :
    D.maxMaxDegree = Finset.univ.sup D.maxVertexDegree := rfl

theorem maxVertexDegree_le_maxMaxDegree [Fintype V] (D : Digraph V) (v : V) :
    D.maxVertexDegree v ≤ D.maxMaxDegree :=
  Finset.le_sup (f := D.maxVertexDegree) (Finset.mem_univ v)

theorem outDegree_le_maxMaxDegree [Fintype V] (D : Digraph V) (v : V) :
    D.outDegree v ≤ D.maxMaxDegree :=
  (D.outDegree_le_maxVertexDegree v).trans (D.maxVertexDegree_le_maxMaxDegree v)

theorem inDegree_le_maxMaxDegree [Fintype V] (D : Digraph V) (v : V) :
    D.inDegree v ≤ D.maxMaxDegree :=
  (D.inDegree_le_maxVertexDegree v).trans (D.maxVertexDegree_le_maxMaxDegree v)

theorem maxMinDegree_le_maxMaxDegree [Fintype V] (D : Digraph V) :
    D.maxMinDegree ≤ D.maxMaxDegree :=
  Finset.sup_le fun v _ ↦
    (D.minVertexDegree_le_maxVertexDegree v).trans (D.maxVertexDegree_le_maxMaxDegree v)

/-- A finite digraph `D` is `k`-out/in-regular (`d^+(v) = k` and `d^-(v) = k` for all `v`). -/
def IsOutInRegular [Fintype V] (D : Digraph V) (k : ℕ) : Prop :=
  ∀ v : V, D.outDegree v = k ∧ D.inDegree v = k

lemma isOutInRegular_def [Fintype V] (D : Digraph V) (k : ℕ) :
    D.IsOutInRegular k = ∀ v : V, D.outDegree v = k ∧ D.inDegree v = k := rfl

@[simp, grind =]
theorem isOutInRegular_iff [Fintype V] {D : Digraph V} {k : ℕ} :
    D.IsOutInRegular k ↔ ∀ v : V, D.outDegree v = k ∧ D.inDegree v = k := .rfl

/-- Every finite loopless digraph in which every induced subdigraph has `min(d^+, d^-) < k` at
every vertex is `k`-acyclically colorable. -/
theorem acyclicColorable_of_forall_minVertexDegree_lt [Finite V] {D : Digraph V}
    (hD : D.IsLoopless) {k : ℕ}
    (hsub : ∀ S : Set V, ∀ x : S,
      min ((D.induce S).outNeighborSet x).ncard ((D.induce S).inNeighborSet x).ncard < k) :
    D.AcyclicColorable k := by
  classical
  cases nonempty_fintype V
  suffices ∀ (n : ℕ) (S : Finset V), S.card = n → (D.induce (S : Set V)).AcyclicColorable k by
    have huniv := this (Fintype.card V) Finset.univ Finset.card_univ
    let U₀ : Set V := (Finset.univ : Finset V)
    let φ : D.Iso (D.induce U₀) :=
      ⟨⟨fun v ↦ (⟨v, Finset.mem_coe.mpr (Finset.mem_univ v)⟩ : U₀), Subtype.val,
        fun _ ↦ rfl, fun _ ↦ rfl⟩,
        by intro a b; simp [induce_adj]⟩
    exact φ.acyclicColorable_iff.mpr huniv
  intro n
  induction n with
  | zero =>
    intro S hcard
    have hEmpty : S = ∅ := Finset.card_eq_zero.mp hcard
    subst hEmpty
    have : IsEmpty (((∅ : Finset V) : Set V)) := by simp
    exact AcyclicColorable.of_isEmpty _ k
  | succ m ih =>
    intro S hcard
    have hpos : 0 < S.card := by omega
    obtain ⟨v₀, hv₀S⟩ := Finset.card_pos.mp hpos
    let S' : Finset V := S.erase v₀
    have hcard' : S'.card = m := by
      rw [Finset.card_erase_of_mem hv₀S, hcard]; rfl
    have hih : (D.induce (S' : Set V)).AcyclicColorable k := ih S' hcard'
    let x₀ : (S : Set V) := ⟨v₀, hv₀S⟩
    have hequiv : ((D.induce (S : Set V)).induce ({x₀}ᶜ : Set (S : Set V))).Iso
        (D.induce (S' : Set V)) :=
      ⟨⟨fun z ↦ ⟨z.1.1, Finset.mem_erase.mpr ⟨fun h ↦ z.2 (Subtype.ext h), z.1.2⟩⟩,
        fun z ↦ ⟨⟨z.1, Finset.erase_subset v₀ S z.2⟩,
          fun h ↦ (Finset.mem_erase.mp z.2).1 (congrArg Subtype.val h)⟩,
        fun _ ↦ rfl, fun _ ↦ rfl⟩,
        by intro a b; simp [induce_adj]⟩
    have hcompl : ((D.induce (S : Set V)).induce ({x₀}ᶜ : Set (S : Set V))).AcyclicColorable k :=
      hequiv.acyclicColorable_iff.mpr hih
    have hlt := hsub (S : Set V) x₀
    have hdeg : (((D.induce (S : Set V)).outNeighborSet x₀).Finite ∧
        ((D.induce (S : Set V)).outNeighborSet x₀).ncard < k) ∨
        (((D.induce (S : Set V)).inNeighborSet x₀).Finite ∧
          ((D.induce (S : Set V)).inNeighborSet x₀).ncard < k) := by
      rcases min_lt_iff.mp hlt with h1 | h2
      · exact .inl ⟨Set.toFinite _, h1⟩
      · exact .inr ⟨Set.toFinite _, h2⟩
    exact acyclicColorable_of_induce_compl_singleton (hD.induce (S : Set V)) hcompl hdeg

/-- **Greedy min-degree bound**: every finite loopless digraph `D` is `(D.maxMinDegree + 1)`-
acyclically colorable. -/
theorem acyclicColorable_maxMinDegree_add_one [Fintype V] {D : Digraph V} (hD : D.IsLoopless) :
    D.AcyclicColorable (D.maxMinDegree + 1) := by
  refine acyclicColorable_of_forall_minVertexDegree_lt hD fun S x ↦ ?_
  have hout : ((D.induce S).outNeighborSet x).ncard ≤ D.outDegree x.1 := by
    rw [outDegree_def, ← Set.ncard_image_of_injective _ Subtype.val_injective]
    exact Set.ncard_le_ncard (by rintro _ ⟨y, hy, rfl⟩; exact induce_adj.mp hy) (Set.toFinite _)
  have hin : ((D.induce S).inNeighborSet x).ncard ≤ D.inDegree x.1 := by
    rw [inDegree_def, ← Set.ncard_image_of_injective _ Subtype.val_injective]
    exact Set.ncard_le_ncard (by rintro _ ⟨y, hy, rfl⟩; exact induce_adj.mp hy) (Set.toFinite _)
  have hmin : min ((D.induce S).outNeighborSet x).ncard ((D.induce S).inNeighborSet x).ncard ≤
      D.minVertexDegree x.1 := min_le_min hout hin
  exact Nat.lt_succ_of_le (hmin.trans (D.minVertexDegree_le_maxMinDegree x.1))

/-- Every finite loopless digraph satisfies `D.chromaticNumber ≤ D.maxMinDegree + 1`. -/
theorem chromaticNumber_le_maxMinDegree_add_one [Fintype V] {D : Digraph V} (hD : D.IsLoopless) :
    D.chromaticNumber ≤ D.maxMinDegree + 1 :=
  (chromaticNumber_le_iff_acyclicColorable hD).mpr (acyclicColorable_maxMinDegree_add_one hD)

/-- Every finite loopless digraph satisfies `D.chromaticNumber ≤ D.maxMaxDegree + 1`. -/
theorem chromaticNumber_le_maxMaxDegree_add_one [Fintype V] {D : Digraph V} (hD : D.IsLoopless) :
    D.chromaticNumber ≤ D.maxMaxDegree + 1 :=
  (chromaticNumber_le_maxMinDegree_add_one hD).trans
    (Nat.add_le_add_right D.maxMinDegree_le_maxMaxDegree 1)

/-- **Connected complement greedy lemma**: in any finite loopless weakly connected digraph `D` with
`D.maxVertexDegree v ≤ k`, deleting any nonempty vertex set `U` yields a `k`-acyclically colorable
induced subdigraph `D.induce Uᶜ`. -/
theorem acyclicColorable_induce_compl_of_preconnected [Fintype V] {D : Digraph V}
    (hD : D.IsLoopless) (hconn : D.toSimpleGraphInclusive.Preconnected) {k : ℕ}
    (hmax : ∀ v : V, D.maxVertexDegree v ≤ k) {U : Set V} (hU : U.Nonempty) :
    (D.induce Uᶜ).AcyclicColorable k := by
  classical
  suffices ∀ (m : ℕ) (A : Finset V), A.Nonempty → (Finset.univ \ A).card = m →
      (D.induce ((A : Set V)ᶜ)).AcyclicColorable k by
    let A : Finset V := Finset.univ.filter (· ∈ U)
    have hA_coe : (A : Set V) = U := by ext v; simp [A]
    have hA_ne : A.Nonempty := by obtain ⟨u, hu⟩ := hU; exact ⟨u, by simp [A, hu]⟩
    have hres := this (Finset.univ \ A).card A hA_ne rfl
    rwa [hA_coe] at hres
  intro m
  induction m with
  | zero =>
    intro A _ hcard
    have hsdiff : Finset.univ \ A = ∅ := Finset.card_eq_zero.mp hcard
    have hcompl_empty : ((A : Set V)ᶜ) = ∅ := by
      ext v
      simp only [Set.mem_compl_iff, Finset.mem_coe, Set.mem_empty_iff_false, iff_false, not_not]
      by_contra hvA
      have hv : v ∈ Finset.univ \ A := Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hvA⟩
      rw [hsdiff] at hv
      exact Finset.notMem_empty v hv
    have : IsEmpty (((A : Set V)ᶜ : Set V)) :=
      hcompl_empty ▸ inferInstanceAs (IsEmpty (∅ : Set V))
    exact AcyclicColorable.of_isEmpty _ k
  | succ m ih =>
    intro A hA_ne hcard
    have hpos : 0 < (Finset.univ \ A).card := by omega
    have hne_univ : (A : Set V) ≠ Set.univ := by
      intro huniv
      obtain ⟨v, hv⟩ := Finset.card_pos.mp hpos
      exact (Finset.mem_sdiff.mp hv).2 (Finset.mem_coe.mp (huniv.symm ▸ Set.mem_univ v))
    obtain ⟨w, hwA, v, hvA, hadj_wv⟩ :=
      exists_adj_mem_notMem_of_preconnected hconn (Finset.coe_nonempty.mpr hA_ne) hne_univ
    let A' : Finset V := insert v A
    have hv_sdiff : v ∈ Finset.univ \ A := Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hvA⟩
    have hsdiff_eq : Finset.univ \ A' = (Finset.univ \ A).erase v := by
      ext x; simp [A']
    have hcard' : (Finset.univ \ A').card = m := by
      rw [hsdiff_eq, Finset.card_erase_of_mem hv_sdiff, hcard]; rfl
    have hih : (D.induce ((A' : Set V)ᶜ)).AcyclicColorable k :=
      ih A' (Finset.insert_nonempty v A) hcard'
    let S₀ : Set V := (A : Set V)ᶜ
    let v₀ : S₀ := ⟨v, hvA⟩
    have hequiv : ((D.induce S₀).induce ({v₀}ᶜ : Set S₀)).Iso (D.induce ((A' : Set V)ᶜ)) :=
      ⟨⟨fun z ↦ ⟨z.1.1, by
          simp only [A', Finset.coe_insert, Set.mem_compl_iff, Set.mem_insert_iff, not_or]
          exact ⟨fun h ↦ z.2 (Subtype.ext h), z.1.2⟩⟩,
        fun z ↦ ⟨⟨z.1, fun hxA ↦ z.2 (Finset.mem_coe.mpr (Finset.mem_insert_of_mem hxA))⟩,
          fun h ↦ z.2 (Finset.mem_coe.mpr (by
            have hzv : z.1 = v := congrArg (fun p : S₀ ↦ p.1) h
            exact hzv ▸ Finset.mem_insert_self v A))⟩,
        fun _ ↦ rfl, fun _ ↦ rfl⟩,
        by intro x y; simp [induce_adj]⟩
    have hcompl : ((D.induce S₀).induce ({v₀}ᶜ : Set S₀)).AcyclicColorable k :=
      hequiv.acyclicColorable_iff.mpr hih
    have hdeg : (((D.induce S₀).outNeighborSet v₀).Finite ∧
        ((D.induce S₀).outNeighborSet v₀).ncard < k) ∨
        (((D.induce S₀).inNeighborSet v₀).Finite ∧
          ((D.induce S₀).inNeighborSet v₀).ncard < k) := by
      rcases hadj_wv with hwv | hvw
      · right
        refine ⟨Set.toFinite _, ?_⟩
        have hsub : Subtype.val '' (D.induce S₀).inNeighborSet v₀ ⊆ D.inNeighborSet v \ {w} := by
          rintro _ ⟨u, hu, rfl⟩
          exact ⟨induce_adj.mp hu, fun huw ↦ u.2 (huw ▸ hwA)⟩
        have hlt : (D.inNeighborSet v \ {w}).ncard < D.inDegree v := by
          rw [inDegree_def]
          exact Set.ncard_sdiff_singleton_lt_of_mem hwv (Set.toFinite _)
        rw [← Set.ncard_image_of_injective _ Subtype.val_injective]
        exact (Set.ncard_le_ncard hsub (Set.toFinite _)).trans_lt
          (lt_of_lt_of_le hlt ((D.inDegree_le_maxVertexDegree v).trans (hmax v)))
      · left
        refine ⟨Set.toFinite _, ?_⟩
        have hsub : Subtype.val '' (D.induce S₀).outNeighborSet v₀ ⊆ D.outNeighborSet v \ {w} := by
          rintro _ ⟨u, hu, rfl⟩
          exact ⟨induce_adj.mp hu, fun huw ↦ u.2 (huw ▸ hwA)⟩
        have hlt : (D.outNeighborSet v \ {w}).ncard < D.outDegree v := by
          rw [outDegree_def]
          exact Set.ncard_sdiff_singleton_lt_of_mem hvw (Set.toFinite _)
        rw [← Set.ncard_image_of_injective _ Subtype.val_injective]
        exact (Set.ncard_le_ncard hsub (Set.toFinite _)).trans_lt
          (lt_of_lt_of_le hlt ((D.outDegree_le_maxVertexDegree v).trans (hmax v)))
    exact acyclicColorable_of_induce_compl_singleton (hD.induce S₀) hcompl hdeg

/-- **Connected non-regular greedy bound**: if `D` is a finite loopless weakly connected digraph
satisfying `D.maxVertexDegree v ≤ k` for every `v` and `D.minVertexDegree u₀ < k` at some vertex
`u₀` (in particular whenever `D` is connected and not `Δ_max(D)`-regular), then `D` is
`k`-acyclically colorable (`D.chromaticNumber ≤ k`). -/
theorem acyclicColorable_of_preconnected_exists_minVertexDegree_lt [Fintype V] {D : Digraph V}
    (hD : D.IsLoopless) (hconn : D.toSimpleGraphInclusive.Preconnected) {k : ℕ}
    (hmax : ∀ v : V, D.maxVertexDegree v ≤ k) {u₀ : V} (hu₀ : D.minVertexDegree u₀ < k) :
    D.AcyclicColorable k := by
  have hcompl : (D.induce ({u₀}ᶜ : Set V)).AcyclicColorable k :=
    acyclicColorable_induce_compl_of_preconnected hD hconn hmax ⟨u₀, Set.mem_singleton u₀⟩
  have hdeg : ((D.outNeighborSet u₀).Finite ∧ (D.outNeighborSet u₀).ncard < k) ∨
      ((D.inNeighborSet u₀).Finite ∧ (D.inNeighborSet u₀).ncard < k) := by
    rcases min_lt_iff.mp hu₀ with h1 | h2
    · exact .inl ⟨Set.toFinite _, outDegree_def D u₀ ▸ h1⟩
    · exact .inr ⟨Set.toFinite _, inDegree_def D u₀ ▸ h2⟩
  exact acyclicColorable_of_induce_compl_singleton hD hcompl hdeg

/-- If a finite loopless weakly connected digraph `D` is not `D.maxMaxDegree`-out/in-regular, then
`D.chromaticNumber ≤ D.maxMaxDegree`. -/
theorem chromaticNumber_le_maxMaxDegree_of_not_isOutInRegular [Fintype V] {D : Digraph V}
    (hD : D.IsLoopless) (hconn : D.toSimpleGraphInclusive.Preconnected)
    (hnreg : ¬ D.IsOutInRegular D.maxMaxDegree) :
    D.chromaticNumber ≤ D.maxMaxDegree := by
  rw [isOutInRegular_iff, not_forall] at hnreg
  obtain ⟨u₀, hu₀⟩ := hnreg
  have hlt : D.minVertexDegree u₀ < D.maxMaxDegree := by
    have hout := D.outDegree_le_maxMaxDegree u₀
    have hin := D.inDegree_le_maxMaxDegree u₀
    rw [minVertexDegree_def]
    by_contra hge
    have h1 : D.maxMaxDegree ≤ D.outDegree u₀ := (le_of_not_gt hge).trans (min_le_left _ _)
    have h2 : D.maxMaxDegree ≤ D.inDegree u₀ := (le_of_not_gt hge).trans (min_le_right _ _)
    exact hu₀ ⟨le_antisymm hout h1, le_antisymm hin h2⟩
  exact (chromaticNumber_le_iff_acyclicColorable hD).mpr
    (acyclicColorable_of_preconnected_exists_minVertexDegree_lt hD hconn
      D.maxVertexDegree_le_maxMaxDegree hlt)

/-- A digraph `D` is **`k`-dicritical** if `D.echromaticNumber = k`, every proper spanning
subdigraph `D' < D` satisfies `D'.echromaticNumber < k`, and every proper induced subdigraph
satisfies `(D.induce S).echromaticNumber < k`. -/
def IsDicritical (D : Digraph V) (k : ℕ) : Prop :=
  D.echromaticNumber = k ∧ (∀ ⦃D' : Digraph V⦄, D' < D → D'.echromaticNumber < k) ∧
    ∀ ⦃S : Set V⦄, S ≠ Set.univ → (D.induce S).echromaticNumber < k

lemma isDicritical_def (D : Digraph V) (k : ℕ) :
    D.IsDicritical k =
      (D.echromaticNumber = k ∧ (∀ ⦃D' : Digraph V⦄, D' < D → D'.echromaticNumber < k) ∧
        ∀ ⦃S : Set V⦄, S ≠ Set.univ → (D.induce S).echromaticNumber < k) := rfl

@[simp, grind =]
theorem isDicritical_iff {D : Digraph V} {k : ℕ} :
    D.IsDicritical k ↔
      D.echromaticNumber = k ∧ (∀ ⦃D' : Digraph V⦄, D' < D → D'.echromaticNumber < k) ∧
        ∀ ⦃S : Set V⦄, S ≠ Set.univ → (D.induce S).echromaticNumber < k := .rfl

/-- A digraph `D` is **`k`-vertex-dicritical** if `D.echromaticNumber = k` and every proper
induced subdigraph `D.induce S` (`S ≠ Set.univ`) has `echromaticNumber < k`. -/
def IsVertexDicritical (D : Digraph V) (k : ℕ) : Prop :=
  D.echromaticNumber = k ∧ ∀ ⦃S : Set V⦄, S ≠ Set.univ → (D.induce S).echromaticNumber < k

lemma isVertexDicritical_def (D : Digraph V) (k : ℕ) :
    D.IsVertexDicritical k =
      (D.echromaticNumber = k ∧ ∀ ⦃S : Set V⦄, S ≠ Set.univ → (D.induce S).echromaticNumber < k) :=
  rfl

@[simp, grind =]
theorem isVertexDicritical_iff {D : Digraph V} {k : ℕ} :
    D.IsVertexDicritical k ↔
      D.echromaticNumber = k ∧ ∀ ⦃S : Set V⦄, S ≠ Set.univ → (D.induce S).echromaticNumber < k :=
  .rfl

theorem IsDicritical.isVertexDicritical {D : Digraph V} {k : ℕ} (h : D.IsDicritical k) :
    D.IsVertexDicritical k := ⟨h.1, h.2.2⟩

/-- In a finite loopless `k`-vertex-dicritical digraph `D`, every vertex satisfies
`k ≤ D.outDegree v + 1`. -/
theorem IsVertexDicritical.le_outDegree_add_one [Fintype V] {D : Digraph V} (hD : D.IsLoopless)
    {k : ℕ} (hcrit : D.IsVertexDicritical k) (v : V) : k ≤ D.outDegree v + 1 := by
  rcases k with _ | m
  · exact Nat.zero_le _
  · by_contra hlt
    have hout : D.outDegree v < m := by omega
    have hne : ({v}ᶜ : Set V) ≠ Set.univ := fun huniv ↦
      (Set.mem_compl_singleton_iff.mp (huniv.symm ▸ Set.mem_univ v)) rfl
    have hlt_c : (D.induce ({v}ᶜ : Set V)).echromaticNumber < (m + 1 : ℕ) := hcrit.2 hne
    have hcol_c : (D.induce ({v}ᶜ : Set V)).AcyclicColorable m := by
      by_contra hn
      have hge : ((m + 1 : ℕ) : ℕ∞) ≤ (D.induce ({v}ᶜ : Set V)).echromaticNumber :=
        le_echromaticNumber_iff_acyclicColorable.mpr fun r hr ↦
          Nat.cast_le.mpr (by by_contra hrm; exact hn (hr.mono (by omega)))
      exact not_lt_of_ge hge hlt_c
    have hcolD : D.AcyclicColorable m :=
      acyclicColorable_of_induce_compl_singleton hD hcol_c
        (.inl ⟨Set.toFinite _, outDegree_def D v ▸ hout⟩)
    have hle := hcolD.echromaticNumber_le
    rw [hcrit.1] at hle
    norm_cast at hle
    omega

/-- In a finite loopless `k`-vertex-dicritical digraph `D`, every vertex satisfies
`k ≤ D.inDegree v + 1`. -/
theorem IsVertexDicritical.le_inDegree_add_one [Fintype V] {D : Digraph V} (hD : D.IsLoopless)
    {k : ℕ} (hcrit : D.IsVertexDicritical k) (v : V) : k ≤ D.inDegree v + 1 := by
  have hrev : D.reverse.IsVertexDicritical k := by
    refine ⟨by rw [echromaticNumber_reverse, hcrit.1], fun S hS ↦ ?_⟩
    rw [← reverse_induce, echromaticNumber_reverse]
    exact hcrit.2 hS
  simpa using hrev.le_outDegree_add_one (isLoopless_reverse_iff.mpr hD) v

/-- Concrete non-vacuity witness: the cyclic `3`-tournament `cycTournamentFinThree` is
`2`-vertex-dicritical (`echromaticNumber = 2`, while every proper subset of `Fin 3` has at most `2`
vertices and induces a transitive tournament of dichromatic number at most `1`). -/
theorem exists_fin_three_isVertexDicritical_two :
    cycTournamentFinThree.IsVertexDicritical 2 := by
  refine ⟨echromaticNumber_cycTournamentFinThree, fun S hS ↦ ?_⟩
  have hnot_all : ∃ i : Fin 3, i ∉ S := by
    by_contra hall; push Not at hall
    exact hS (Set.eq_univ_iff_forall.mpr hall)
  obtain ⟨i, hi⟩ := hnot_all
  have hacyc : (cycTournamentFinThree.induce S).IsAcyclic := by
    rw [(isTournament_cycTournamentFinThree.induce S).isAcyclic_iff_not_exists_isCyclicTriangle]
    rintro ⟨C', hC'⟩
    obtain ⟨u, v, w, huv, hvw, huw, hCeq, -, -, -⟩ :=
      isCyclicTriangle_iff.mp (isCyclicTriangle_induce_iff.mp hC')
    have huS : u ∈ S := by
      have : u ∈ Subtype.val '' C' := hCeq ▸ by simp
      obtain ⟨z, -, rfl⟩ := this; exact z.2
    have hvS : v ∈ S := by
      have : v ∈ Subtype.val '' C' := hCeq ▸ by simp
      obtain ⟨z, -, rfl⟩ := this; exact z.2
    have hwS : w ∈ S := by
      have : w ∈ Subtype.val '' C' := hCeq ▸ by simp
      obtain ⟨z, -, rfl⟩ := this; exact z.2
    have hui : u ≠ i := fun h ↦ hi (h ▸ huS)
    have hvi : v ≠ i := fun h ↦ hi (h ▸ hvS)
    have hwi : w ≠ i := fun h ↦ hi (h ▸ hwS)
    rcases u with ⟨u, hu_lt⟩; rcases v with ⟨v, hv_lt⟩
    rcases w with ⟨w, hw_lt⟩; rcases i with ⟨i, hi_lt⟩
    simp only [ne_eq, Fin.mk.injEq] at huv hvw huw hui hvi hwi
    omega
  calc
    (cycTournamentFinThree.induce S).echromaticNumber ≤ (1 : ℕ) :=
      echromaticNumber_le_iff_acyclicColorable.mpr (acyclicColorable_one_iff.mpr hacyc)
    _ < (2 : ℕ) := by norm_cast

end GreedyDegreesAndCriticality
end Digraph
