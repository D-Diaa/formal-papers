module

public import PaperLib.Combinatorics.GirthRamseyTheory.RamseyArrows

import PaperLib.Combinatorics.GirthRamseyTheory.CycleGirth
import PaperLib.Combinatorics.GirthRamseyTheory.ErdosGirth
import PaperLib.Combinatorics.GirthRamseyTheory.ForestRamsey

/-!
# Arbitrary-Girth Vertex-Ramsey and Edge-Ramsey Dichotomies

This module combines constant-labeling extended-girth obstructions for Ramsey arrows, Erdős's 1959
high-girth high-chromatic theorem, and chromatic sum and product sufficiency criteria for forest
arrowing to prove exact arbitrary-girth dichotomies for vertex-Ramsey and edge-Ramsey relations on
finite simple graphs.

## Main declarations

- `SimpleGraph.exists_not_isAcyclic_and_girth_ge_and_isVertexRamsey`,
  `SimpleGraph.forall_exists_egirth_ge_isVertexRamsey_iff`,
  `SimpleGraph.forall_exists_not_isAcyclic_girth_ge_isVertexRamsey_iff`: arbitrary-girth
  vertex-Ramsey dichotomy.
- `SimpleGraph.exists_not_isAcyclic_and_girth_ge_and_isEdgeRamsey`,
  `SimpleGraph.forall_exists_egirth_ge_isEdgeRamsey_iff`,
  `SimpleGraph.forall_exists_not_isAcyclic_girth_ge_isEdgeRamsey_iff`,
  `SimpleGraph.forall_exists_egirth_ge_isEdgeRamsey₂_iff`,
  `SimpleGraph.forall_exists_not_isAcyclic_girth_ge_isEdgeRamsey₂_iff`: multicolor and two-color
  arbitrary-girth edge-Ramsey dichotomies.
- `SimpleGraph.exists_nontrivial_egirth_ge_isEdgeRamsey₂_separation`: nontrivial separation witness.
-/

public section

namespace SimpleGraph

universe u₀ u₁

private lemma not_colorable_of_add_one_le_chromaticNumber {V : Type*} {G : SimpleGraph V} {d : ℕ}
    (hχ : ((d + 1 : ℕ) : ℕ∞) ≤ G.chromaticNumber) : ¬ G.Colorable d := fun hc ↦ by
  have := Nat.cast_le.mp (hχ.trans (chromaticNumber_le_iff_colorable.mpr hc)); omega

/-! ### 1. Arbitrary-Girth Vertex-Ramsey Dichotomy -/

section VertexRamsey
variable {κ : Type*} [Finite κ] {W : κ → Type*} [∀ i, Finite (W i)] [∀ i, Nonempty (W i)]
  {H : ∀ i, SimpleGraph (W i)}

/-- For any finite palette `κ`, any `κ`-indexed family `H` of finite acyclic simple graphs on
nonempty vertex types `W i`, and any girth threshold `g : ℕ`, there exist `n : ℕ` and a non-acyclic
simple graph `G : SimpleGraph (Fin n)` with `g ≤ G.girth` that is vertex-Ramsey for `H`. -/
theorem exists_not_isAcyclic_and_girth_ge_and_isVertexRamsey (hacyc : ∀ i, (H i).IsAcyclic)
    (g : ℕ) : ∃ (n : ℕ) (G : SimpleGraph (Fin n)),
      ¬ G.IsAcyclic ∧ g ≤ G.girth ∧ G.IsVertexRamsey H := by
  have : Fintype κ := Fintype.ofFinite κ
  obtain ⟨n, G, hGacyc, hg, hχ⟩ := exists_not_isAcyclic_and_girth_ge_and_chromaticNumber_ge g
    ((∑ i : κ, (Nat.card (W i) - 1)) + 1)
  exact ⟨n, G, hGacyc, hg, isVertexRamsey_of_forall_isAcyclic_of_not_colorable_sum hacyc
    (not_colorable_of_add_one_le_chromaticNumber hχ)⟩

/-- **Arbitrary-girth vertex-Ramsey dichotomy (extended-girth form).** For a finite palette `κ` and
a `κ`-indexed family `H` of simple graphs on nonempty finite vertex types `W i`, there exists for
every `g : ℕ` a finite simple graph `G : SimpleGraph (Fin n)` with `(g : ℕ∞) ≤ G.egirth` and
`G.IsVertexRamsey H` if and only if every `H i` is acyclic. -/
theorem forall_exists_egirth_ge_isVertexRamsey_iff :
    (∀ g : ℕ, ∃ (n : ℕ) (G : SimpleGraph (Fin n)), (g : ℕ∞) ≤ G.egirth ∧ G.IsVertexRamsey H) ↔
      ∀ i : κ, (H i).IsAcyclic := by
  refine ⟨fun h i ↦ ?_, fun hacyc g ↦ ?_⟩
  · by_contra hni
    obtain ⟨n, G, hg, hR⟩ := h ((H i).girth + 1)
    have := Nat.cast_le.mp
      (hg.trans ((hR.egirth_le i).trans_eq (egirth_eq_coe_girth_of_not_isAcyclic hni))); omega
  · obtain ⟨n, G, hGacyc, hg, hR⟩ := exists_not_isAcyclic_and_girth_ge_and_isVertexRamsey hacyc g
    exact ⟨n, G, (Nat.cast_le.mpr hg).trans_eq (egirth_eq_coe_girth_of_not_isAcyclic hGacyc).symm,
      hR⟩

/-- **Arbitrary-girth vertex-Ramsey dichotomy (finite-girth form).** For a finite palette `κ` and a
`κ`-indexed family `H` of simple graphs on nonempty finite vertex types `W i`, there exists for
every `g : ℕ` a non-acyclic finite simple graph `G : SimpleGraph (Fin n)` with `g ≤ G.girth` and
`G.IsVertexRamsey H` if and only if every `H i` is acyclic. -/
theorem forall_exists_not_isAcyclic_girth_ge_isVertexRamsey_iff :
    (∀ g : ℕ, ∃ (n : ℕ) (G : SimpleGraph (Fin n)),
      ¬ G.IsAcyclic ∧ g ≤ G.girth ∧ G.IsVertexRamsey H) ↔ ∀ i : κ, (H i).IsAcyclic := by
  refine ⟨fun h ↦ forall_exists_egirth_ge_isVertexRamsey_iff.mp fun g ↦ ?_,
    exists_not_isAcyclic_and_girth_ge_and_isVertexRamsey⟩
  obtain ⟨n, G, hGacyc, hg, hR⟩ := h g
  exact ⟨n, G, (Nat.cast_le.mpr hg).trans_eq (egirth_eq_coe_girth_of_not_isAcyclic hGacyc).symm, hR⟩
end VertexRamsey

/-! ### 2. Arbitrary-Girth Edge-Ramsey Dichotomy -/

section EdgeRamsey
variable {κ : Type*} [Finite κ] {W : κ → Type*} [∀ i, Finite (W i)] {H : ∀ i, SimpleGraph (W i)}

/-- For any finite palette `κ`, any `κ`-indexed family `H` of finite acyclic simple graphs on
nonempty vertex types `W i`, and any girth threshold `g : ℕ`, there exist `n : ℕ` and a non-acyclic
simple graph `G : SimpleGraph (Fin n)` with `g ≤ G.girth` that is edge-Ramsey for `H`. -/
theorem exists_not_isAcyclic_and_girth_ge_and_isEdgeRamsey [∀ i, Nonempty (W i)]
    (hacyc : ∀ i, (H i).IsAcyclic) (g : ℕ) :
    ∃ (n : ℕ) (G : SimpleGraph (Fin n)), ¬ G.IsAcyclic ∧ g ≤ G.girth ∧ G.IsEdgeRamsey H := by
  have : Fintype κ := Fintype.ofFinite κ
  obtain ⟨n, G, hGacyc, hg, hχ⟩ := exists_not_isAcyclic_and_girth_ge_and_chromaticNumber_ge g
    ((∏ i : κ, (Nat.card (W i) - 1)) + 1)
  exact ⟨n, G, hGacyc, hg, isEdgeRamsey_of_forall_isAcyclic_of_not_colorable_prod hacyc
    (not_colorable_of_add_one_le_chromaticNumber hχ)⟩

private lemma nonempty_of_ne_bot {V : Type*} {G : SimpleGraph V} (hG : G ≠ ⊥) : Nonempty V :=
  not_isEmpty_iff.mp fun hempty ↦ hG (by ext u; exact hempty.elim u)

/-- **Arbitrary-girth edge-Ramsey dichotomy (extended-girth form).** For a finite palette `κ` and a
`κ`-indexed family `H` of finite simple graphs each having at least one edge (`H i ≠ ⊥`), there
exists for every `g : ℕ` a finite simple graph `G : SimpleGraph (Fin n)` with `(g : ℕ∞) ≤ G.egirth`
and `G.IsEdgeRamsey H` if and only if every `H i` is acyclic. -/
theorem forall_exists_egirth_ge_isEdgeRamsey_iff (hbot : ∀ i, H i ≠ ⊥) :
    (∀ g : ℕ, ∃ (n : ℕ) (G : SimpleGraph (Fin n)), (g : ℕ∞) ≤ G.egirth ∧ G.IsEdgeRamsey H) ↔
      ∀ i : κ, (H i).IsAcyclic := by
  refine ⟨fun h i ↦ ?_, fun hacyc g ↦ ?_⟩
  · by_contra hni
    obtain ⟨n, G, hg, hR⟩ := h ((H i).girth + 1)
    have := Nat.cast_le.mp
      (hg.trans ((hR.egirth_le hbot i).trans_eq (egirth_eq_coe_girth_of_not_isAcyclic hni))); omega
  · have : ∀ i, Nonempty (W i) := fun i ↦ nonempty_of_ne_bot (hbot i)
    obtain ⟨n, G, hGacyc, hg, hR⟩ := exists_not_isAcyclic_and_girth_ge_and_isEdgeRamsey hacyc g
    exact ⟨n, G, (Nat.cast_le.mpr hg).trans_eq (egirth_eq_coe_girth_of_not_isAcyclic hGacyc).symm,
      hR⟩

/-- **Arbitrary-girth edge-Ramsey dichotomy (finite-girth form).** For a finite palette `κ` and a
`κ`-indexed family `H` of finite simple graphs each having at least one edge (`H i ≠ ⊥`), there
exists for every `g : ℕ` a non-acyclic finite simple graph `G : SimpleGraph (Fin n)` with
`g ≤ G.girth` and `G.IsEdgeRamsey H` if and only if every `H i` is acyclic. -/
theorem forall_exists_not_isAcyclic_girth_ge_isEdgeRamsey_iff (hbot : ∀ i, H i ≠ ⊥) :
    (∀ g : ℕ, ∃ (n : ℕ) (G : SimpleGraph (Fin n)),
      ¬ G.IsAcyclic ∧ g ≤ G.girth ∧ G.IsEdgeRamsey H) ↔ ∀ i : κ, (H i).IsAcyclic := by
  refine ⟨fun h ↦ (forall_exists_egirth_ge_isEdgeRamsey_iff hbot).mp fun g ↦ ?_, fun hacyc g ↦ ?_⟩
  · obtain ⟨n, G, hGacyc, hg, hR⟩ := h g
    exact ⟨n, G, (Nat.cast_le.mpr hg).trans_eq (egirth_eq_coe_girth_of_not_isAcyclic hGacyc).symm,
      hR⟩
  · have : ∀ i, Nonempty (W i) := fun i ↦ nonempty_of_ne_bot (hbot i)
    exact exists_not_isAcyclic_and_girth_ge_and_isEdgeRamsey hacyc g
end EdgeRamsey

section TwoColorEdgeRamsey
private abbrev twoColorULiftVert (W₀ : Type u₀) (W₁ : Type u₁) : Fin 2 → Type (max u₀ u₁) :=
  Fin.cases (ULift.{u₁} W₀) (fun _ ↦ ULift.{u₀} W₁)

private abbrev twoColorULiftGraph {W₀ : Type u₀} {W₁ : Type u₁} (H₀ : SimpleGraph W₀)
    (H₁ : SimpleGraph W₁) : ∀ i, SimpleGraph (twoColorULiftVert W₀ W₁ i) :=
  Fin.cases (H₀.comap (Equiv.ulift : ULift.{u₁} W₀ ≃ W₀))
    (fun _ ↦ H₁.comap (Equiv.ulift : ULift.{u₀} W₁ ≃ W₁))

private instance instFiniteTwoColorULiftVert {W₀ : Type u₀} {W₁ : Type u₁}
    [Finite W₀] [Finite W₁] (i : Fin 2) : Finite (twoColorULiftVert W₀ W₁ i) :=
  Fin.cases (Finite.of_equiv W₀ Equiv.ulift.symm) (fun _ ↦ Finite.of_equiv W₁ Equiv.ulift.symm) i

variable {W₀ : Type u₀} {W₁ : Type u₁} {H₀ : SimpleGraph W₀} {H₁ : SimpleGraph W₁}

private lemma comap_ulift_ne_bot {U : Type u₀} {K : SimpleGraph U} (hK : K ≠ ⊥) :
    K.comap (Equiv.ulift : ULift.{u₁} U ≃ U) ≠ ⊥ := fun hc ↦
  hK (by ext x y; simpa using congr_arg (fun G ↦ G.Adj (.up x) (.up y)) hc)

private lemma twoColorULiftGraph_ne_bot (h₀ : H₀ ≠ ⊥) (h₁ : H₁ ≠ ⊥) :
    ∀ i, twoColorULiftGraph H₀ H₁ i ≠ ⊥ :=
  Fin.cases (comap_ulift_ne_bot h₀) (fun _ ↦ comap_ulift_ne_bot h₁)

private lemma twoColorULiftGraph_isAcyclic_iff :
    (∀ i, (twoColorULiftGraph H₀ H₁ i).IsAcyclic) ↔ H₀.IsAcyclic ∧ H₁.IsAcyclic :=
  Fin.forall_fin_two.trans (and_congr (Iso.comap Equiv.ulift H₀).isAcyclic_iff
    (Iso.comap Equiv.ulift H₁).isAcyclic_iff)

private lemma isEdgeRamsey_twoColorULiftGraph_iff {V : Type*} {G : SimpleGraph V} :
    G.IsEdgeRamsey (twoColorULiftGraph H₀ H₁) ↔ G.IsEdgeRamsey₂ H₀ H₁ := by
  let φ₀ : H₀.comap (Equiv.ulift : ULift.{u₁} W₀ ≃ W₀) ≃g H₀ := Iso.comap Equiv.ulift H₀
  let φ₁ : H₁.comap (Equiv.ulift : ULift.{u₀} W₁ ≃ W₁) ≃g H₁ := Iso.comap Equiv.ulift H₁
  exact (isEdgeRamsey_fin_two_iff (G := G) (H₀ := H₀.comap (Equiv.ulift : ULift.{u₁} W₀ ≃ W₀))
    (H₁ := H₁.comap (Equiv.ulift : ULift.{u₀} W₁ ≃ W₁))).trans
    ⟨fun h ↦ h.mono_target φ₀.symm.isContained φ₁.symm.isContained,
      fun h ↦ h.mono_target φ₀.isContained φ₁.isContained⟩

/-- **Two-color arbitrary-girth edge-Ramsey dichotomy (extended-girth form).** For finite simple
graphs `H₀` and `H₁` each having at least one edge (`H₀ ≠ ⊥` and `H₁ ≠ ⊥`), there exists for every
`g : ℕ` a finite simple graph `G : SimpleGraph (Fin n)` with `(g : ℕ∞) ≤ G.egirth` and
`G.IsEdgeRamsey₂ H₀ H₁` if and only if both `H₀` and `H₁` are acyclic. -/
theorem forall_exists_egirth_ge_isEdgeRamsey₂_iff [Finite W₀] [Finite W₁] (h₀ : H₀ ≠ ⊥)
    (h₁ : H₁ ≠ ⊥) : (∀ g : ℕ, ∃ (n : ℕ) (G : SimpleGraph (Fin n)),
      (g : ℕ∞) ≤ G.egirth ∧ G.IsEdgeRamsey₂ H₀ H₁) ↔ H₀.IsAcyclic ∧ H₁.IsAcyclic := by
  simp_rw [← isEdgeRamsey_twoColorULiftGraph_iff]
  exact (forall_exists_egirth_ge_isEdgeRamsey_iff (twoColorULiftGraph_ne_bot h₀ h₁)).trans
    twoColorULiftGraph_isAcyclic_iff

/-- **Two-color arbitrary-girth edge-Ramsey dichotomy (finite-girth form).** For finite simple
graphs `H₀` and `H₁` each having at least one edge (`H₀ ≠ ⊥` and `H₁ ≠ ⊥`), there exists for every
`g : ℕ` a non-acyclic finite simple graph `G : SimpleGraph (Fin n)` with `g ≤ G.girth` and
`G.IsEdgeRamsey₂ H₀ H₁` if and only if both `H₀` and `H₁` are acyclic. -/
theorem forall_exists_not_isAcyclic_girth_ge_isEdgeRamsey₂_iff [Finite W₀] [Finite W₁]
    (h₀ : H₀ ≠ ⊥) (h₁ : H₁ ≠ ⊥) : (∀ g : ℕ, ∃ (n : ℕ) (G : SimpleGraph (Fin n)),
      ¬ G.IsAcyclic ∧ g ≤ G.girth ∧ G.IsEdgeRamsey₂ H₀ H₁) ↔ H₀.IsAcyclic ∧ H₁.IsAcyclic := by
  simp_rw [← isEdgeRamsey_twoColorULiftGraph_iff]
  exact (forall_exists_not_isAcyclic_girth_ge_isEdgeRamsey_iff
    (twoColorULiftGraph_ne_bot h₀ h₁)).trans twoColorULiftGraph_isAcyclic_iff
end TwoColorEdgeRamsey

/-! ### 3. Nontrivial Separation Witnesses -/

private lemma pathGraph_add_two_ne_bot (m : ℕ) : pathGraph (m + 2) ≠ ⊥ := fun h ↦
  (bot_adj 0 1).mp (h ▸ pathGraph_adj.mpr (Or.inl rfl) : (⊥ : SimpleGraph (Fin (m + 2))).Adj 0 1)

private lemma cycleGraph_three_ne_bot : cycleGraph 3 ≠ ⊥ := fun h ↦
  (bot_adj 0 1).mp (h ▸ (by decide : (cycleGraph 3).Adj 0 1))

/-- Positive concrete witness on `Fin 3` and `Fin 4`: the acyclic path graphs `pathGraph 3` and
`pathGraph 4` admit two-color edge-Ramsey host graphs of arbitrarily large extended girth. -/
theorem forall_exists_egirth_ge_isEdgeRamsey₂_pathGraph_three_four :
    ∀ g : ℕ, ∃ (n : ℕ) (G : SimpleGraph (Fin n)),
      (g : ℕ∞) ≤ G.egirth ∧ G.IsEdgeRamsey₂ (pathGraph 3) (pathGraph 4) :=
  (forall_exists_egirth_ge_isEdgeRamsey₂_iff (pathGraph_add_two_ne_bot 1)
    (pathGraph_add_two_ne_bot 2)).mpr
    ⟨(isTree_pathGraph_add_one 2).isAcyclic, (isTree_pathGraph_add_one 3).isAcyclic⟩

/-- Negative concrete witness on `Fin 3`: because `cycleGraph 3` contains a triangle, the pair
`(cycleGraph 3, pathGraph 3)` does not admit two-color edge-Ramsey host graphs of arbitrarily large
extended girth. -/
theorem not_forall_exists_egirth_ge_isEdgeRamsey₂_cycleGraph_three_pathGraph_three :
    ¬ ∀ g : ℕ, ∃ (n : ℕ) (G : SimpleGraph (Fin n)),
      (g : ℕ∞) ≤ G.egirth ∧ G.IsEdgeRamsey₂ (cycleGraph 3) (pathGraph 3) := by
  rw [forall_exists_egirth_ge_isEdgeRamsey₂_iff cycleGraph_three_ne_bot
    (pathGraph_add_two_ne_bot 1), not_and]
  exact fun h ↦ absurd h (not_isAcyclic_cycleGraph (by decide))

/-- Nontrivial separation witness for the two-color arbitrary-girth edge-Ramsey dichotomy on
`Fin 3` and `Fin 4`. -/
theorem exists_nontrivial_egirth_ge_isEdgeRamsey₂_separation :
    Nontrivial (Fin 3) ∧ Nontrivial (Fin 4) ∧
      (∀ g : ℕ, ∃ (n : ℕ) (G : SimpleGraph (Fin n)),
        (g : ℕ∞) ≤ G.egirth ∧ G.IsEdgeRamsey₂ (pathGraph 3) (pathGraph 4)) ∧
      ¬ (∀ g : ℕ, ∃ (n : ℕ) (G : SimpleGraph (Fin n)),
        (g : ℕ∞) ≤ G.egirth ∧ G.IsEdgeRamsey₂ (cycleGraph 3) (pathGraph 3)) :=
  ⟨inferInstance, inferInstance, forall_exists_egirth_ge_isEdgeRamsey₂_pathGraph_three_four,
    not_forall_exists_egirth_ge_isEdgeRamsey₂_cycleGraph_three_pathGraph_three⟩

end SimpleGraph
end
