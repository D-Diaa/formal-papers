module

public import PaperLib.Combinatorics.ExtremalGraphTheory.GraphSaturation
public import PaperLib.Combinatorics.MinDegreeThreshold.ChromaticProfile
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Combinatorics.SimpleGraph.Extremal.Basic

import Mathlib.Combinatorics.SimpleGraph.Extremal.Turan

/-!
# Extremal Numbers, Extremal Graphs, and Chromatic Parameters of Forbidden Graph Families

This module develops the combinatorial extremal-number and chromatic-parameter API for forbidden
families of finite simple graphs built on `SimpleGraph.FamilyFree`, proved under standard Lean
axioms:

1. **Singleton isomorphism-class families** (`SimpleGraph.singletonFamily`): realization of the
   isomorphism class of any simple graph `H` inside `Set (Σ m : ℕ, SimpleGraph (Fin m))`,
   nonemptiness for finite `H`, and exact equivalence between `(singletonFamily H)`-freeness and
   `H.Free`.
2. **Family extremal numbers** (`SimpleGraph.familyExtremalNum`): $\mathrm{ex}(n, \mathcal{F})$ as
   the supremum edge count of `ℱ`-free simple graphs on `Fin n`, upper bounds via `edgeSet.ncard`
   and `#edgeFinset`, antitonicity in `ℱ`, attainment on `Fin n`, and exact agreement with
   `SimpleGraph.extremalNumber` on singleton families of nonempty-edge finite graphs.
3. **Extremal graph predicate** (`SimpleGraph.IsFamilyExtremal`): $\mathrm{EX}(n, \mathcal{F})$,
   definitional and edge-finset characterizations, isomorphism invariance, existence whenever an
   `ℱ`-free graph exists, and agreement with `SimpleGraph.IsExtremal H.Free` on singleton families.
4. **Chromatic number of singleton families**: exact evaluation of the canonical family chromatic
   number `SimpleGraph.familyChromaticNumber` on `SimpleGraph.singletonFamily L` for every finite
   graph `L`.
5. **Concrete witnesses**: `K₂`-freeness extremality of edgeless graphs (`ex(n, K₂) = 0`),
   `ex(4, K₃) = 4` attained by the `4`-cycle `cycleGraph 4`, and exact evaluations of
   `SimpleGraph.familyChromaticNumber` on `singletonFamily Kₙ` and `{K₃, K₄}`.

## Main declarations

- `SimpleGraph.singletonFamily`, `SimpleGraph.singletonFamily_def`,
  `SimpleGraph.mem_singletonFamily_iff`, `SimpleGraph.singletonFamily_nonempty`,
  `SimpleGraph.familyFree_singletonFamily`
- `SimpleGraph.familyExtremalNum`, `SimpleGraph.familyExtremalNum_def`,
  `SimpleGraph.ncard_edgeSet_le_familyExtremalNum`,
  `SimpleGraph.card_edgeFinset_le_familyExtremalNum`,
  `SimpleGraph.exists_familyFree_ncard_edgeSet_eq`,
  `SimpleGraph.exists_familyFree_card_edgeFinset_eq`,
  `SimpleGraph.familyExtremalNum_anti`, `SimpleGraph.familyExtremalNum_singletonFamily`
- `SimpleGraph.IsFamilyExtremal`, `SimpleGraph.isFamilyExtremal_def`,
  `SimpleGraph.isFamilyExtremal_iff`, `SimpleGraph.isFamilyExtremal_iff_card_edgeFinset`,
  `SimpleGraph.IsFamilyExtremal.familyFree`, `SimpleGraph.IsFamilyExtremal.ncard_edgeSet_eq`,
  `SimpleGraph.IsFamilyExtremal.card_edgeFinset_eq`, `SimpleGraph.Iso.isFamilyExtremal_iff`,
  `SimpleGraph.isFamilyExtremal_singletonFamily_iff`, `SimpleGraph.exists_isFamilyExtremal`
- `SimpleGraph.familyChromaticNumber_singletonFamily`
- `SimpleGraph.familyExtremalNum_singletonFamily_top_fin_two`,
  `SimpleGraph.isFamilyExtremal_singletonFamily_top_fin_two`,
  `SimpleGraph.familyExtremalNum_singletonFamily_top_fin_three_four`,
  `SimpleGraph.isFamilyExtremal_singletonFamily_top_fin_three_cycleGraph_four`,
  `SimpleGraph.familyChromaticNumber_singletonFamily_top`,
  `SimpleGraph.familyChromaticNumber_top_three_four`
-/

public section

namespace SimpleGraph

open scoped Finset

/-! ### 1. Singleton Isomorphism-Class Families -/

section SingletonFamily

private noncomputable def finModelOfFinite {W : Type*} [Finite W] (H : SimpleGraph W) :
    Σ m : ℕ, SimpleGraph (Fin m) :=
  let _ : Fintype W := Fintype.ofFinite W
  ⟨Fintype.card W, H.comap (Fintype.equivFin W).symm⟩

private noncomputable def finModelIso {W : Type*} [Finite W] (H : SimpleGraph W) :
    (finModelOfFinite H).2 ≃g H :=
  let _ : Fintype W := Fintype.ofFinite W
  { toEquiv := (Fintype.equivFin W).symm
    map_rel_iff' := Iff.rfl }

/-- The isomorphism class of a simple graph `H` realized on canonical finite vertex sets `Fin m`.
-/
def singletonFamily {W : Type*} (H : SimpleGraph W) : Set (Σ m : ℕ, SimpleGraph (Fin m)) :=
  {P | Nonempty (P.2 ≃g H)}

/-- Definitional unfolding of `SimpleGraph.singletonFamily`. -/
theorem singletonFamily_def {W : Type*} (H : SimpleGraph W) :
    singletonFamily H = {P | Nonempty (P.2 ≃g H)} := by
  rw [singletonFamily]

/-- Membership characterization for `SimpleGraph.singletonFamily`. -/
@[simp, grind =]
theorem mem_singletonFamily_iff {W : Type*} {H : SimpleGraph W}
    {P : Σ m : ℕ, SimpleGraph (Fin m)} :
    P ∈ singletonFamily H ↔ Nonempty (P.2 ≃g H) := by
  rw [singletonFamily]
  rfl

/-- Every finite simple graph has a representative in `SimpleGraph.singletonFamily`. -/
theorem singletonFamily_nonempty {W : Type*} [Finite W] (H : SimpleGraph W) :
    (singletonFamily H).Nonempty :=
  ⟨finModelOfFinite H, mem_singletonFamily_iff.mpr ⟨finModelIso H⟩⟩

/-- On a finite forbidden graph `H`, `(singletonFamily H)`-freeness is equivalent to
`H.Free G`. -/
theorem familyFree_singletonFamily {W : Type*} [Finite W] (H : SimpleGraph W)
    {V : Type*} (G : SimpleGraph V) :
    FamilyFree (singletonFamily H) G ↔ H.Free G := by
  rw [familyFree_iff]
  constructor
  · intro h
    have hmem : finModelOfFinite H ∈ singletonFamily H :=
      mem_singletonFamily_iff.mpr ⟨finModelIso H⟩
    exact (free_congr_left (finModelIso H)).mp (h (finModelOfFinite H) hmem)
  · intro hF P hP
    obtain ⟨e⟩ := mem_singletonFamily_iff.mp hP
    exact (free_congr_left e).mpr hF

end SingletonFamily

/-! ### 2. Family Extremal Numbers -/

section FamilyExtremalNum

private theorem ncard_edgeSet_eq_card_edgeFinset {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : G.edgeSet.ncard = #G.edgeFinset := by
  rw [← coe_edgeFinset, Set.ncard_coe_finset]

private theorem iso_ncard_edgeSet_eq {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : G.edgeSet.ncard = H.edgeSet.ncard := by
  simp only [← Nat.card_coe_set_eq]
  exact Nat.card_congr e.mapEdgeSet

private theorem bddAbove_familyExtremalSet (n : ℕ)
    (ℱ : Set (Σ m : ℕ, SimpleGraph (Fin m))) :
    BddAbove
      {e : ℕ | ∃ G : SimpleGraph (Fin n), FamilyFree ℱ G ∧ G.edgeSet.ncard = e} := by
  refine ⟨(⊤ : SimpleGraph (Fin n)).edgeSet.ncard, ?_⟩
  rintro _ ⟨G, _, rfl⟩
  exact Set.ncard_le_ncard (edgeSet_mono le_top) (Set.toFinite _)

/-- The extremal number $\mathrm{ex}(n, \mathcal{F})$ of a forbidden graph family `ℱ` on `n`
vertices, defined as the maximum edge count among `ℱ`-free simple graphs on `Fin n` (taking the
default value `0` if no `ℱ`-free graph on `Fin n` exists). -/
noncomputable def familyExtremalNum (n : ℕ) (ℱ : Set (Σ m : ℕ, SimpleGraph (Fin m))) : ℕ :=
  sSup {e : ℕ | ∃ G : SimpleGraph (Fin n), FamilyFree ℱ G ∧ G.edgeSet.ncard = e}

/-- Definitional unfolding of `SimpleGraph.familyExtremalNum`. -/
theorem familyExtremalNum_def (n : ℕ) (ℱ : Set (Σ m : ℕ, SimpleGraph (Fin m))) :
    familyExtremalNum n ℱ =
      sSup {e : ℕ | ∃ G : SimpleGraph (Fin n), FamilyFree ℱ G ∧ G.edgeSet.ncard = e} := by
  rw [familyExtremalNum]

/-- Every finite `ℱ`-free graph `G` satisfies `G.edgeSet.ncard ≤ familyExtremalNum |V| ℱ`. -/
theorem ncard_edgeSet_le_familyExtremalNum {ℱ : Set (Σ m : ℕ, SimpleGraph (Fin m))}
    {V : Type*} [Fintype V] {G : SimpleGraph V} (hG : FamilyFree ℱ G) :
    G.edgeSet.ncard ≤ familyExtremalNum (Fintype.card V) ℱ := by
  let G' : SimpleGraph (Fin (Fintype.card V)) := G.comap (Fintype.equivFin V).symm
  let e : G' ≃g G := { toEquiv := (Fintype.equivFin V).symm, map_rel_iff' := Iff.rfl }
  have hG' : FamilyFree ℱ G' := (familyFree_congr e).mpr hG
  rw [← iso_ncard_edgeSet_eq e, familyExtremalNum_def]
  exact le_csSup (bddAbove_familyExtremalSet _ _) ⟨G', hG', rfl⟩

/-- Every finite `ℱ`-free graph `G` satisfies `#G.edgeFinset ≤ familyExtremalNum |V| ℱ`. -/
theorem card_edgeFinset_le_familyExtremalNum {ℱ : Set (Σ m : ℕ, SimpleGraph (Fin m))}
    {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] (hG : FamilyFree ℱ G) :
    #G.edgeFinset ≤ familyExtremalNum (Fintype.card V) ℱ := by
  rw [← ncard_edgeSet_eq_card_edgeFinset]
  exact ncard_edgeSet_le_familyExtremalNum hG

/-- Whenever at least one `ℱ`-free graph exists on `Fin n`, `familyExtremalNum n ℱ` is attained
by an `ℱ`-free graph on `Fin n` (with edge count measured by `edgeSet.ncard`). -/
theorem exists_familyFree_ncard_edgeSet_eq {n : ℕ}
    {ℱ : Set (Σ m : ℕ, SimpleGraph (Fin m))}
    (h : ∃ G : SimpleGraph (Fin n), FamilyFree ℱ G) :
    ∃ G : SimpleGraph (Fin n), FamilyFree ℱ G ∧ G.edgeSet.ncard = familyExtremalNum n ℱ := by
  obtain ⟨G₀, hG₀⟩ := h
  let S : Set ℕ :=
    {e : ℕ | ∃ G : SimpleGraph (Fin n), FamilyFree ℱ G ∧ G.edgeSet.ncard = e}
  have hne : S.Nonempty := ⟨G₀.edgeSet.ncard, G₀, hG₀, rfl⟩
  obtain ⟨G, hG, hcard⟩ := Nat.sSup_mem hne (bddAbove_familyExtremalSet n ℱ)
  exact ⟨G, hG, hcard.trans (familyExtremalNum_def n ℱ).symm⟩

/-- Whenever at least one `ℱ`-free graph exists on `Fin n`, `familyExtremalNum n ℱ` is attained
by an `ℱ`-free graph on `Fin n`. -/
theorem exists_familyFree_card_edgeFinset_eq {n : ℕ}
    {ℱ : Set (Σ m : ℕ, SimpleGraph (Fin m))}
    (h : ∃ G : SimpleGraph (Fin n), FamilyFree ℱ G) :
    ∃ G : SimpleGraph (Fin n), ∃ _ : DecidableRel G.Adj,
      FamilyFree ℱ G ∧ #G.edgeFinset = familyExtremalNum n ℱ := by
  obtain ⟨G, hG, hcard⟩ := exists_familyFree_ncard_edgeSet_eq h
  let inst : DecidableRel G.Adj := Classical.decRel G.Adj
  refine ⟨G, inst, hG, ?_⟩
  rw [← ncard_edgeSet_eq_card_edgeFinset, hcard]

/-- Enlarging the forbidden family does not increase `familyExtremalNum`. -/
theorem familyExtremalNum_anti {n : ℕ} {ℱ₁ ℱ₂ : Set (Σ m : ℕ, SimpleGraph (Fin m))}
    (hsub : ℱ₁ ⊆ ℱ₂) :
    familyExtremalNum n ℱ₂ ≤ familyExtremalNum n ℱ₁ := by
  rw [familyExtremalNum_def, familyExtremalNum_def]
  let S₂ : Set ℕ := {e : ℕ | ∃ G : SimpleGraph (Fin n), FamilyFree ℱ₂ G ∧ G.edgeSet.ncard = e}
  rcases S₂.eq_empty_or_nonempty with hEmpty | hne
  · change sSup S₂ ≤ _
    rw [hEmpty]
    simp
  · refine csSup_le_csSup (bddAbove_familyExtremalSet n ℱ₁) hne ?_
    rintro e ⟨G, hG, rfl⟩
    exact ⟨G, familyFree_anti hsub hG, rfl⟩

/-- For a finite graph `H` with at least one edge, `familyExtremalNum n (singletonFamily H)`
agrees with `SimpleGraph.extremalNumber n H`. -/
theorem familyExtremalNum_singletonFamily {W : Type*} [Finite W] (n : ℕ)
    {H : SimpleGraph W} (hH : H ≠ ⊥) :
    familyExtremalNum n (singletonFamily H) = extremalNumber n H := by
  apply le_antisymm
  · have hbot : FamilyFree (singletonFamily H) (⊥ : SimpleGraph (Fin n)) :=
      (familyFree_singletonFamily H _).mpr (free_bot hH)
    obtain ⟨G, _, hG, hcard⟩ := exists_familyFree_card_edgeFinset_eq ⟨⊥, hbot⟩
    rw [familyFree_singletonFamily] at hG
    rw [← hcard]
    simpa using card_edgeFinset_le_extremalNumber hG
  · obtain ⟨G, _, hG⟩ := exists_isExtremal_free (V := Fin n) hH
    rw [isExtremal_free_iff, Fintype.card_fin] at hG
    have hfam : FamilyFree (singletonFamily H) G :=
      (familyFree_singletonFamily H G).mpr hG.1
    have hle := card_edgeFinset_le_familyExtremalNum hfam
    simpa [hG.2] using hle

end FamilyExtremalNum

/-! ### 3. Extremal Graph Predicate -/

section IsFamilyExtremal

/-- Membership in $\mathrm{EX}(n, \mathcal{F})$: `G` is `ℱ`-free and has
`familyExtremalNum (Fintype.card V) ℱ` edges. -/
def IsFamilyExtremal (ℱ : Set (Σ m : ℕ, SimpleGraph (Fin m))) {V : Type*} [Fintype V]
    (G : SimpleGraph V) : Prop :=
  FamilyFree ℱ G ∧ G.edgeSet.ncard = familyExtremalNum (Fintype.card V) ℱ

/-- Definitional unfolding of `SimpleGraph.IsFamilyExtremal`. -/
theorem isFamilyExtremal_def (ℱ : Set (Σ m : ℕ, SimpleGraph (Fin m))) {V : Type*} [Fintype V]
    (G : SimpleGraph V) :
    IsFamilyExtremal ℱ G =
      (FamilyFree ℱ G ∧ G.edgeSet.ncard = familyExtremalNum (Fintype.card V) ℱ) := by
  rw [IsFamilyExtremal]

/-- Characterization of `SimpleGraph.IsFamilyExtremal`. -/
@[simp, grind =]
theorem isFamilyExtremal_iff {ℱ : Set (Σ m : ℕ, SimpleGraph (Fin m))} {V : Type*} [Fintype V]
    {G : SimpleGraph V} :
    IsFamilyExtremal ℱ G ↔
      FamilyFree ℱ G ∧ G.edgeSet.ncard = familyExtremalNum (Fintype.card V) ℱ := by
  rw [IsFamilyExtremal]

/-- Characterization of `SimpleGraph.IsFamilyExtremal` via `#G.edgeFinset`. -/
theorem isFamilyExtremal_iff_card_edgeFinset {ℱ : Set (Σ m : ℕ, SimpleGraph (Fin m))}
    {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] :
    IsFamilyExtremal ℱ G ↔
      FamilyFree ℱ G ∧ #G.edgeFinset = familyExtremalNum (Fintype.card V) ℱ := by
  rw [isFamilyExtremal_iff, ncard_edgeSet_eq_card_edgeFinset]

/-- Every `ℱ`-extremal graph is `ℱ`-free. -/
theorem IsFamilyExtremal.familyFree {ℱ : Set (Σ m : ℕ, SimpleGraph (Fin m))}
    {V : Type*} [Fintype V] {G : SimpleGraph V} (hG : IsFamilyExtremal ℱ G) :
    FamilyFree ℱ G :=
  hG.1

/-- Every `ℱ`-extremal graph has `familyExtremalNum (Fintype.card V) ℱ` edges. -/
theorem IsFamilyExtremal.ncard_edgeSet_eq {ℱ : Set (Σ m : ℕ, SimpleGraph (Fin m))}
    {V : Type*} [Fintype V] {G : SimpleGraph V} (hG : IsFamilyExtremal ℱ G) :
    G.edgeSet.ncard = familyExtremalNum (Fintype.card V) ℱ :=
  hG.2

/-- Every `ℱ`-extremal graph has `#G.edgeFinset = familyExtremalNum (Fintype.card V) ℱ`. -/
theorem IsFamilyExtremal.card_edgeFinset_eq {ℱ : Set (Σ m : ℕ, SimpleGraph (Fin m))}
    {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : IsFamilyExtremal ℱ G) :
    #G.edgeFinset = familyExtremalNum (Fintype.card V) ℱ :=
  (isFamilyExtremal_iff_card_edgeFinset.mp hG).2

/-- Graph isomorphisms preserve `SimpleGraph.IsFamilyExtremal`. -/
theorem Iso.isFamilyExtremal_iff {ℱ : Set (Σ m : ℕ, SimpleGraph (Fin m))}
    {V W : Type*} [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) :
    IsFamilyExtremal ℱ G ↔ IsFamilyExtremal ℱ H := by
  rw [isFamilyExtremal_def, isFamilyExtremal_def, familyFree_congr e,
    iso_ncard_edgeSet_eq e, Fintype.card_congr e.toEquiv]

/-- On `singletonFamily H` with `H ≠ ⊥`, `IsFamilyExtremal` agrees with `G.IsExtremal H.Free`. -/
theorem isFamilyExtremal_singletonFamily_iff {W : Type*} [Finite W] {H : SimpleGraph W}
    (hH : H ≠ ⊥) {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] :
    IsFamilyExtremal (singletonFamily H) G ↔ G.IsExtremal H.Free := by
  rw [isFamilyExtremal_iff_card_edgeFinset, familyFree_singletonFamily,
    familyExtremalNum_singletonFamily _ hH, isExtremal_free_iff]

/-- Whenever at least one `ℱ`-free graph exists on `V`, there exists an `ℱ`-extremal graph on
`V`. -/
theorem exists_isFamilyExtremal {V : Type*} [Fintype V]
    {ℱ : Set (Σ m : ℕ, SimpleGraph (Fin m))} (h : ∃ G : SimpleGraph V, FamilyFree ℱ G) :
    ∃ G : SimpleGraph V, IsFamilyExtremal ℱ G := by
  obtain ⟨G₀, hG₀⟩ := h
  let eqv := Fintype.equivFin V
  let e₀ : G₀.map eqv.toEmbedding ≃g G₀ := (Iso.map eqv G₀).symm
  have hfin : ∃ G : SimpleGraph (Fin (Fintype.card V)), FamilyFree ℱ G :=
    ⟨G₀.map eqv.toEmbedding, (familyFree_congr e₀).mpr hG₀⟩
  obtain ⟨G₁, hG₁_free, hG₁_card⟩ := exists_familyFree_ncard_edgeSet_eq hfin
  let G : SimpleGraph V := G₁.map eqv.symm.toEmbedding
  let e : G₁ ≃g G := Iso.map eqv.symm G₁
  refine ⟨G, isFamilyExtremal_iff.mpr ?_⟩
  exact ⟨(familyFree_congr e).mp hG₁_free, (iso_ncard_edgeSet_eq e).symm.trans hG₁_card⟩

end IsFamilyExtremal

/-! ### 4. Chromatic Number of Singleton Families -/

section FamilyChromaticNumber

/-- On a finite graph `L`, `familyChromaticNumber (singletonFamily L)` equals
`L.chromaticNumber`. -/
@[simp]
theorem familyChromaticNumber_singletonFamily {W : Type*} [Finite W] (L : SimpleGraph W) :
    familyChromaticNumber (singletonFamily L) = L.chromaticNumber := by
  apply le_antisymm
  · have hmem : finModelOfFinite L ∈ singletonFamily L :=
      mem_singletonFamily_iff.mpr ⟨finModelIso L⟩
    calc
      familyChromaticNumber (singletonFamily L)
          ≤ (finModelOfFinite L).2.chromaticNumber := familyChromaticNumber_le_of_mem hmem
      _ = L.chromaticNumber := chromaticNumber_congr (finModelIso L)
  · rw [familyChromaticNumber_def]
    refine le_iInf₂ fun P hP ↦ ?_
    obtain ⟨e⟩ := mem_singletonFamily_iff.mp hP
    exact (chromaticNumber_congr e).ge

end FamilyChromaticNumber

/-! ### 5. Concrete Witnesses -/

section Witnesses

/-- For every `n : ℕ`, the extremal number of `K₂` (`⊤ : SimpleGraph (Fin 2)`) is `0`. -/
theorem familyExtremalNum_singletonFamily_top_fin_two (n : ℕ) :
    familyExtremalNum n (singletonFamily (⊤ : SimpleGraph (Fin 2))) = 0 := by
  have hne : (⊤ : SimpleGraph (Fin 2)) ≠ ⊥ := by
    intro h
    have hadj : (⊤ : SimpleGraph (Fin 2)).Adj 0 1 := by simp
    rw [h] at hadj
    simp at hadj
  rw [familyExtremalNum_singletonFamily n hne, extremalNumber_top, Fintype.card_fin]
  simp [turanGraph_one]

/-- On every finite vertex type `V`, the edgeless graph `⊥` is extremal for forbidding `K₂`. -/
theorem isFamilyExtremal_singletonFamily_top_fin_two {V : Type*} [Fintype V] :
    IsFamilyExtremal (singletonFamily (⊤ : SimpleGraph (Fin 2))) (⊥ : SimpleGraph V) := by
  have hne : (⊤ : SimpleGraph (Fin 2)) ≠ ⊥ := by
    intro h
    have hadj : (⊤ : SimpleGraph (Fin 2)).Adj 0 1 := by simp
    rw [h] at hadj
    simp at hadj
  rw [isFamilyExtremal_iff, familyFree_singletonFamily, edgeSet_bot, Set.ncard_empty,
    familyExtremalNum_singletonFamily_top_fin_two]
  exact ⟨free_bot hne, rfl⟩

/-- Turán's bound on `4` vertices: `ex(4, K₃) = 4`. -/
theorem familyExtremalNum_singletonFamily_top_fin_three_four :
    familyExtremalNum 4 (singletonFamily (⊤ : SimpleGraph (Fin 3))) = 4 := by
  have hne : (⊤ : SimpleGraph (Fin 3)) ≠ ⊥ := by
    intro h
    have hadj : (⊤ : SimpleGraph (Fin 3)).Adj 0 1 := by simp
    rw [h] at hadj
    simp at hadj
  rw [familyExtremalNum_singletonFamily 4 hne, extremalNumber_top, Fintype.card_fin]
  change turanNumber 4 2 = 4
  rw [turanNumber_two]
  norm_num

/-- The `4`-cycle `cycleGraph 4` is extremal for forbidding `K₃` on `4` vertices. -/
theorem isFamilyExtremal_singletonFamily_top_fin_three_cycleGraph_four :
    IsFamilyExtremal (singletonFamily (⊤ : SimpleGraph (Fin 3))) (cycleGraph 4) := by
  rw [isFamilyExtremal_iff_card_edgeFinset, familyFree_singletonFamily, Fintype.card_fin,
    familyExtremalNum_singletonFamily_top_fin_three_four]
  refine ⟨?_, by decide⟩
  rintro ⟨φ⟩
  have h : ∀ a b c : Fin 4, (cycleGraph 4).Adj a b → (cycleGraph 4).Adj b c →
      (cycleGraph 4).Adj a c → False := (by decide)
  exact h (φ 0) (φ 1) (φ 2) (φ.toHom.map_rel (by simp)) (φ.toHom.map_rel (by simp))
    (φ.toHom.map_rel (by simp))

/-- For every `n : ℕ`, `familyChromaticNumber (singletonFamily (⊤ : SimpleGraph (Fin n))) = n`.
-/
theorem familyChromaticNumber_singletonFamily_top (n : ℕ) :
    familyChromaticNumber (singletonFamily (⊤ : SimpleGraph (Fin n))) = n := by
  rw [familyChromaticNumber_singletonFamily, chromaticNumber_top, Fintype.card_fin]

/-- On the two-graph family `{K₃, K₄}`, `familyChromaticNumber` equals `3`. -/
theorem familyChromaticNumber_top_three_four :
    familyChromaticNumber
      ({⟨3, (⊤ : SimpleGraph (Fin 3))⟩, ⟨4, (⊤ : SimpleGraph (Fin 4))⟩} :
        Set (Σ m : ℕ, SimpleGraph (Fin m))) = 3 := by
  apply le_antisymm
  · have hle := familyChromaticNumber_le_of_mem
      (ℱ := ({⟨3, (⊤ : SimpleGraph (Fin 3))⟩, ⟨4, (⊤ : SimpleGraph (Fin 4))⟩} :
        Set (Σ m : ℕ, SimpleGraph (Fin m))))
      (H := ⟨3, (⊤ : SimpleGraph (Fin 3))⟩) (by simp)
    simpa [chromaticNumber_top] using hle
  · rw [familyChromaticNumber_def]
    refine le_iInf₂ fun P hP ↦ ?_
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hP
    rcases hP with rfl | rfl
    · simp [chromaticNumber_top]
    · simp only [chromaticNumber_top, Fintype.card_fin]
      norm_num

end Witnesses

end SimpleGraph
