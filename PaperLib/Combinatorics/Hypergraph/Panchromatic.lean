module

public import PaperLib.Combinatorics.Hypergraph.BergePath

/-!
# Panchromatic and Bipanchromatic Hypergraph Colorings

This module develops vertex color classes, panchromatic and bipanchromatic `k`-colorings, the
panchromatic number `PaperLib.Hypergraph.panchromaticNumber`, the bipanchromatic number
`PaperLib.Hypergraph.bipanchromaticNumber`, unique colors `PaperLib.Hypergraph.IsUniqueColor`,
per-coloring unique color counts `PaperLib.Hypergraph.uniqueColorCount`, and the minimum
unique-color invariant `PaperLib.Hypergraph.minUniqueColors` on set-based undirected hypergraphs
(`Hypergraph V`).

For hypergraphs with finite vertex set `V(H)` we establish order and hyperedge-cardinality upper
bounds (`k ≤ H.order`, `k ≤ e.ncard`, `2 * k ≤ H.order`), extremal attainment of
`panchromaticNumber H`, `minUniqueColors H`, and positive `bipanchromaticNumber H` whenever
`H.HasNonemptyEdges`, coarsening stability along surjective palette maps `Fin k → Fin s`, full
invariance under hypergraph isomorphisms `Hypergraph.Iso`, and exact evaluations on the single-edge
`4`-vertex benchmark hypergraph `PaperLib.Hypergraph.singleEdgeFourHypergraph`.

## Main declarations

- `PaperLib.Hypergraph.colorClass`, `PaperLib.Hypergraph.mem_colorClass_iff`,
  `PaperLib.Hypergraph.pairwise_disjoint_colorClass`,
  `PaperLib.Hypergraph.iUnion_colorClass_eq_vertexSet`, `PaperLib.Hypergraph.colorClass_comp`:
  color classes `D_i(φ) ⊆ V(H)`, partition laws, and fiberwise union under palette composition.
- `PaperLib.Hypergraph.IsPanchromaticColoring`, `PaperLib.Hypergraph.IsBipanchromaticColoring`,
  `PaperLib.Hypergraph.AdmitsPanchromatic`, `PaperLib.Hypergraph.AdmitsBipanchromatic`,
  `PaperLib.Hypergraph.isPanchromaticColoring_iff_of_edgeSet_nonempty`,
  `PaperLib.Hypergraph.isBipanchromaticColoring_iff_two_le_ncard`: panchromatic and bipanchromatic
  `k`-colorings and `k`-colorability predicates.
- `PaperLib.Hypergraph.panchromaticNumber`, `PaperLib.Hypergraph.bipanchromaticNumber`,
  `PaperLib.Hypergraph.IsUniqueColor`, `PaperLib.Hypergraph.uniqueColorCount`,
  `PaperLib.Hypergraph.minUniqueColors`: extremal panchromatic and bipanchromatic numbers and
  optimal unique-color counts.
- `PaperLib.Hypergraph.admitsPanchromatic_panchromaticNumber`,
  `PaperLib.Hypergraph.exists_isPanchromaticColoring_uniqueColorCount_eq_minUniqueColors`,
  `PaperLib.Hypergraph.panchromaticNumber_le_order`,
  `PaperLib.Hypergraph.panchromaticNumber_le_ncard_of_mem_edgeSet`,
  `PaperLib.Hypergraph.two_mul_bipanchromaticNumber_le_order`,
  `PaperLib.Hypergraph.bipanchromaticNumber_le_panchromaticNumber`,
  `PaperLib.Hypergraph.minUniqueColors_le_panchromaticNumber`,
  `PaperLib.Hypergraph.add_one_div_two_le_panchromaticNumber`,
  `PaperLib.Hypergraph.admitsBipanchromatic_bipanchromaticNumber_of_pos`: finite attainment and
  cardinal inequalities.
- `PaperLib.Hypergraph.IsPanchromaticColoring.comp_surjective`,
  `PaperLib.Hypergraph.IsBipanchromaticColoring.comp_surjective`,
  `PaperLib.Hypergraph.AdmitsPanchromatic.of_le`,
  `PaperLib.Hypergraph.AdmitsBipanchromatic.of_le`: surjective palette coarsening and downward
  monotonicity.
- `PaperLib.Hypergraph.Iso.admitsPanchromatic_iff`,
  `PaperLib.Hypergraph.Iso.admitsBipanchromatic_iff`,
  `PaperLib.Hypergraph.Iso.panchromaticNumber_eq`,
  `PaperLib.Hypergraph.Iso.bipanchromaticNumber_eq`,
  `PaperLib.Hypergraph.Iso.minUniqueColors_eq`: isomorphism invariance of panchromatic invariants.
- `PaperLib.Hypergraph.singleEdgeFourHypergraph`,
  `PaperLib.Hypergraph.panchromaticNumber_singleEdgeFourHypergraph`,
  `PaperLib.Hypergraph.minUniqueColors_singleEdgeFourHypergraph`,
  `PaperLib.Hypergraph.bipanchromaticNumber_singleEdgeFourHypergraph`: exact evaluations on the
  `4`-vertex single-hyperedge benchmark.
-/

public section

namespace PaperLib.Hypergraph

open _root_.Hypergraph
open scoped Finset _root_.Hypergraph

section ColorClassesAndDefs

variable {V : Type*}

/-- The *color class* `D_i(φ) ⊆ V(H)` of color `i : Fin k` under a vertex coloring
`φ : V(H) → Fin k`. -/
def colorClass (H : Hypergraph V) {k : ℕ} (φ : V(H) → Fin k) (i : Fin k) : Set V :=
  Subtype.val '' (φ ⁻¹' {i})

/-- Definitional unfolding of `PaperLib.Hypergraph.colorClass`. -/
lemma colorClass_def (H : Hypergraph V) {k : ℕ} (φ : V(H) → Fin k) (i : Fin k) :
    colorClass H φ i = Subtype.val '' (φ ⁻¹' {i}) := by rfl

/-- Membership characterization for `PaperLib.Hypergraph.colorClass`. -/
@[grind =]
theorem mem_colorClass_iff {H : Hypergraph V} {k : ℕ} {φ : V(H) → Fin k} {i : Fin k} {v : V} :
    v ∈ colorClass H φ i ↔ ∃ hv : v ∈ V(H), φ ⟨v, hv⟩ = i := by
  simp [colorClass_def]

/-- Every color class `colorClass H φ i` is contained in `V(H)`. -/
theorem colorClass_subset_vertexSet (H : Hypergraph V) {k : ℕ} (φ : V(H) → Fin k) (i : Fin k) :
    colorClass H φ i ⊆ V(H) := by
  intro v hv
  exact (mem_colorClass_iff.mp hv).1

/-- Distinct colors have disjoint color classes in `V(H)`. -/
theorem pairwise_disjoint_colorClass (H : Hypergraph V) {k : ℕ} (φ : V(H) → Fin k) :
    Pairwise fun i j ↦ Disjoint (colorClass H φ i) (colorClass H φ j) := by
  intro i j hij
  rw [Set.disjoint_left]
  intro v hvi hvj
  obtain ⟨hv, hi⟩ := mem_colorClass_iff.mp hvi
  obtain ⟨_, hj⟩ := mem_colorClass_iff.mp hvj
  exact hij (hi.symm.trans hj)

/-- The color classes of any `φ : V(H) → Fin k` partition `V(H)`. -/
@[simp]
theorem iUnion_colorClass_eq_vertexSet (H : Hypergraph V) {k : ℕ} (φ : V(H) → Fin k) :
    ⋃ i : Fin k, colorClass H φ i = V(H) := by
  ext v
  simp only [Set.mem_iUnion, mem_colorClass_iff]
  exact ⟨fun ⟨_, hv, _⟩ ↦ hv, fun hv ↦ ⟨φ ⟨v, hv⟩, hv, rfl⟩⟩

/-- Composing a coloring `φ : V(H) → Fin k` with `g : Fin k → Fin s` merges the color classes over
each fiber `g ⁻¹' {c}`. -/
theorem colorClass_comp (H : Hypergraph V) {k s : ℕ} (φ : V(H) → Fin k) (g : Fin k → Fin s)
    (c : Fin s) :
    colorClass H (g ∘ φ) c = ⋃ i ∈ g ⁻¹' {c}, colorClass H φ i := by
  ext v
  simp only [mem_colorClass_iff, Function.comp_apply, Set.mem_iUnion, Set.mem_preimage,
    Set.mem_singleton_iff]
  exact ⟨fun ⟨hv, hg⟩ ↦ ⟨φ ⟨v, hv⟩, hg, hv, rfl⟩,
    fun ⟨_, hgi, hv, hφ⟩ ↦ ⟨hv, hφ.symm ▸ hgi⟩⟩

/-- A vertex coloring `φ : V(H) → Fin k` is a *panchromatic `k`-coloring* of `H` if `φ` is
surjective onto `Fin k` and every hyperedge `e ∈ E(H)` meets every color class `colorClass H φ i`.
-/
def IsPanchromaticColoring (H : Hypergraph V) {k : ℕ} (φ : V(H) → Fin k) : Prop :=
  Function.Surjective φ ∧ ∀ e ∈ E(H), ∀ i : Fin k, (e ∩ colorClass H φ i).Nonempty

/-- Definitional unfolding of `PaperLib.Hypergraph.IsPanchromaticColoring`. -/
lemma isPanchromaticColoring_def (H : Hypergraph V) {k : ℕ} (φ : V(H) → Fin k) :
    IsPanchromaticColoring H φ ↔
      Function.Surjective φ ∧ ∀ e ∈ E(H), ∀ i : Fin k, (e ∩ colorClass H φ i).Nonempty :=
  Iff.rfl

/-- Characterization of `PaperLib.Hypergraph.IsPanchromaticColoring` via surjectivity and
per-hyperedge color-class incidence. -/
@[grind =]
theorem isPanchromaticColoring_iff {H : Hypergraph V} {k : ℕ} {φ : V(H) → Fin k} :
    IsPanchromaticColoring H φ ↔
      Function.Surjective φ ∧ ∀ e ∈ E(H), ∀ i : Fin k, (e ∩ colorClass H φ i).Nonempty :=
  Iff.rfl

/-- Every panchromatic `k`-coloring `φ : V(H) → Fin k` is surjective. -/
theorem IsPanchromaticColoring.surjective {H : Hypergraph V} {k : ℕ} {φ : V(H) → Fin k}
    (hφ : IsPanchromaticColoring H φ) : Function.Surjective φ :=
  hφ.1

/-- Under a panchromatic `k`-coloring `φ`, every hyperedge `e ∈ E(H)` meets every color class
`colorClass H φ i`. -/
theorem IsPanchromaticColoring.inter_nonempty {H : Hypergraph V} {k : ℕ} {φ : V(H) → Fin k}
    (hφ : IsPanchromaticColoring H φ) {e : Set V} (he : e ∈ E(H)) (i : Fin k) :
    (e ∩ colorClass H φ i).Nonempty :=
  hφ.2 e he i

/-- Under a panchromatic `k`-coloring `φ`, every color class `colorClass H φ i` is nonempty. -/
theorem IsPanchromaticColoring.colorClass_nonempty {H : Hypergraph V} {k : ℕ} {φ : V(H) → Fin k}
    (hφ : IsPanchromaticColoring H φ) (i : Fin k) :
    (colorClass H φ i).Nonempty := by
  obtain ⟨x, hx⟩ := hφ.surjective i
  exact ⟨x.1, mem_colorClass_iff.mpr ⟨x.2, hx⟩⟩

/-- When `E(H)` is nonempty, `φ : V(H) → Fin k` is panchromatic if and only if every hyperedge
`e ∈ E(H)` meets every color class `colorClass H φ i`. -/
theorem isPanchromaticColoring_iff_of_edgeSet_nonempty {H : Hypergraph V} {k : ℕ}
    {φ : V(H) → Fin k} (hE : E(H).Nonempty) :
    IsPanchromaticColoring H φ ↔
      ∀ e ∈ E(H), ∀ i : Fin k, (e ∩ colorClass H φ i).Nonempty := by
  rw [isPanchromaticColoring_iff]
  refine ⟨fun h ↦ h.2, fun h ↦ ⟨fun i ↦ ?_, h⟩⟩
  obtain ⟨e, he⟩ := hE
  obtain ⟨v, -, hvi⟩ := h e he i
  obtain ⟨hv, hφv⟩ := mem_colorClass_iff.mp hvi
  exact ⟨⟨v, hv⟩, hφv⟩

/-- A vertex coloring `φ : V(H) → Fin k` is a *bipanchromatic `k`-coloring* of `H` if it is
panchromatic and every color class `colorClass H φ i` contains at least two distinct vertices. -/
def IsBipanchromaticColoring (H : Hypergraph V) {k : ℕ} (φ : V(H) → Fin k) : Prop :=
  IsPanchromaticColoring H φ ∧
    ∀ i : Fin k, ∃ u ∈ colorClass H φ i, ∃ v ∈ colorClass H φ i, u ≠ v

/-- Definitional unfolding of `PaperLib.Hypergraph.IsBipanchromaticColoring`. -/
lemma isBipanchromaticColoring_def (H : Hypergraph V) {k : ℕ} (φ : V(H) → Fin k) :
    IsBipanchromaticColoring H φ ↔
      IsPanchromaticColoring H φ ∧
        ∀ i : Fin k, ∃ u ∈ colorClass H φ i, ∃ v ∈ colorClass H φ i, u ≠ v :=
  Iff.rfl

/-- Characterization of `PaperLib.Hypergraph.IsBipanchromaticColoring`. -/
@[grind =]
theorem isBipanchromaticColoring_iff {H : Hypergraph V} {k : ℕ} {φ : V(H) → Fin k} :
    IsBipanchromaticColoring H φ ↔
      IsPanchromaticColoring H φ ∧
        ∀ i : Fin k, ∃ u ∈ colorClass H φ i, ∃ v ∈ colorClass H φ i, u ≠ v :=
  Iff.rfl

/-- Every bipanchromatic `k`-coloring is a panchromatic `k`-coloring. -/
theorem IsBipanchromaticColoring.isPanchromaticColoring {H : Hypergraph V} {k : ℕ}
    {φ : V(H) → Fin k} (hφ : IsBipanchromaticColoring H φ) :
    IsPanchromaticColoring H φ :=
  hφ.1

/-- When `V(H)` is finite, `φ` is bipanchromatic if and only if `φ` is panchromatic and every color
class has `Set.ncard` at least `2`. -/
theorem isBipanchromaticColoring_iff_two_le_ncard {H : Hypergraph V} {k : ℕ} {φ : V(H) → Fin k}
    (hfin : V(H).Finite) :
    IsBipanchromaticColoring H φ ↔
      IsPanchromaticColoring H φ ∧ ∀ i : Fin k, 2 ≤ (colorClass H φ i).ncard := by
  rw [isBipanchromaticColoring_iff]
  refine and_congr_right fun _ ↦ forall_congr' fun i ↦ ?_
  have hci : (colorClass H φ i).Finite := hfin.subset (colorClass_subset_vertexSet H φ i)
  constructor
  · rintro ⟨u, hu, v, hv, huv⟩
    have hsub : ({u, v} : Set V) ⊆ colorClass H φ i := by
      intro x hx
      rcases hx with rfl | rfl <;> assumption
    calc 2 = ({u, v} : Set V).ncard := (Set.ncard_pair huv).symm
      _ ≤ (colorClass H φ i).ncard := Set.ncard_le_ncard hsub hci
  · intro h2
    have hne : (colorClass H φ i).Nonempty := (Set.ncard_pos hci).mp (by omega)
    obtain ⟨u, hu⟩ := hne
    by_contra! hall
    have hsub : colorClass H φ i ⊆ {u} := fun v hv ↦ Set.mem_singleton_iff.mpr (hall u hu v hv).symm
    have hle : (colorClass H φ i).ncard ≤ ({u} : Set V).ncard :=
      Set.ncard_le_ncard hsub (Set.finite_singleton u)
    rw [Set.ncard_singleton] at hle
    omega

/-- A hypergraph `H` *admits a panchromatic `k`-coloring* if there exists `φ : V(H) → Fin k` with
`IsPanchromaticColoring H φ`. -/
def AdmitsPanchromatic (H : Hypergraph V) (k : ℕ) : Prop :=
  ∃ φ : V(H) → Fin k, IsPanchromaticColoring H φ

/-- Definitional unfolding of `PaperLib.Hypergraph.AdmitsPanchromatic`. -/
lemma admitsPanchromatic_def (H : Hypergraph V) (k : ℕ) :
    AdmitsPanchromatic H k ↔ ∃ φ : V(H) → Fin k, IsPanchromaticColoring H φ := Iff.rfl

/-- Characterization of `PaperLib.Hypergraph.AdmitsPanchromatic`. -/
@[grind =]
theorem admitsPanchromatic_iff {H : Hypergraph V} {k : ℕ} :
    AdmitsPanchromatic H k ↔ ∃ φ : V(H) → Fin k, IsPanchromaticColoring H φ := Iff.rfl

/-- A hypergraph `H` *admits a bipanchromatic `k`-coloring* if there exists `φ : V(H) → Fin k` with
`IsBipanchromaticColoring H φ`. -/
def AdmitsBipanchromatic (H : Hypergraph V) (k : ℕ) : Prop :=
  ∃ φ : V(H) → Fin k, IsBipanchromaticColoring H φ

/-- Definitional unfolding of `PaperLib.Hypergraph.AdmitsBipanchromatic`. -/
lemma admitsBipanchromatic_def (H : Hypergraph V) (k : ℕ) :
    AdmitsBipanchromatic H k ↔ ∃ φ : V(H) → Fin k, IsBipanchromaticColoring H φ := Iff.rfl

/-- Characterization of `PaperLib.Hypergraph.AdmitsBipanchromatic`. -/
@[grind =]
theorem admitsBipanchromatic_iff {H : Hypergraph V} {k : ℕ} :
    AdmitsBipanchromatic H k ↔ ∃ φ : V(H) → Fin k, IsBipanchromaticColoring H φ := Iff.rfl

/-- Every hypergraph admitting a bipanchromatic `k`-coloring also admits a panchromatic
`k`-coloring. -/
theorem AdmitsBipanchromatic.admitsPanchromatic {H : Hypergraph V} {k : ℕ}
    (h : AdmitsBipanchromatic H k) : AdmitsPanchromatic H k :=
  let ⟨φ, hφ⟩ := h; ⟨φ, hφ.isPanchromaticColoring⟩

/-- The empty hypergraph `⊥` admits a panchromatic `k`-coloring if and only if `k = 0`. -/
@[simp]
theorem bot_admitsPanchromatic_iff {k : ℕ} :
    AdmitsPanchromatic (⊥ : Hypergraph V) k ↔ k = 0 := by
  constructor
  · rintro ⟨φ, hφ⟩
    by_contra hk
    obtain ⟨x, -⟩ := hφ.surjective ⟨0, Nat.pos_of_ne_zero hk⟩
    exact x.2
  · rintro rfl
    exact ⟨fun x ↦ False.elim x.2, fun i ↦ Fin.elim0 i, fun _ he ↦ False.elim he⟩

/-- The empty hypergraph `⊥` admits a bipanchromatic `k`-coloring if and only if `k = 0`. -/
@[simp]
theorem bot_admitsBipanchromatic_iff {k : ℕ} :
    AdmitsBipanchromatic (⊥ : Hypergraph V) k ↔ k = 0 := by
  constructor
  · intro h
    exact bot_admitsPanchromatic_iff.mp h.admitsPanchromatic
  · rintro rfl
    refine ⟨fun x ↦ False.elim x.2, ?_, fun i ↦ Fin.elim0 i⟩
    exact ⟨fun i ↦ Fin.elim0 i, fun _ he ↦ False.elim he⟩

end ColorClassesAndDefs

section NumericalInvariants

variable {V : Type*}

/-- The *panchromatic number* `χ_p(H)`: the supremum in `ℕ` of all `k` such that `H` admits a
panchromatic `k`-coloring (`0` if the set of admissible `k` is empty or unbounded). -/
noncomputable def panchromaticNumber (H : Hypergraph V) : ℕ :=
  sSup {k : ℕ | AdmitsPanchromatic H k}

/-- Definitional unfolding of `PaperLib.Hypergraph.panchromaticNumber`. -/
lemma panchromaticNumber_def (H : Hypergraph V) :
    panchromaticNumber H = sSup {k : ℕ | AdmitsPanchromatic H k} := by rfl

/-- The *bipanchromatic number* `χ_p^2(H)`: the supremum in `ℕ` of all `k` such that `H` admits a
bipanchromatic `k`-coloring (`0` if the set of admissible `k` is empty or unbounded). -/
noncomputable def bipanchromaticNumber (H : Hypergraph V) : ℕ :=
  sSup {k : ℕ | AdmitsBipanchromatic H k}

/-- Definitional unfolding of `PaperLib.Hypergraph.bipanchromaticNumber`. -/
lemma bipanchromaticNumber_def (H : Hypergraph V) :
    bipanchromaticNumber H = sSup {k : ℕ | AdmitsBipanchromatic H k} := by rfl

/-- A color `i : Fin k` is a *unique color* of `φ : V(H) → Fin k` if its color class
`colorClass H φ i` has natural cardinality `1`. -/
def IsUniqueColor (H : Hypergraph V) {k : ℕ} (φ : V(H) → Fin k) (i : Fin k) : Prop :=
  (colorClass H φ i).ncard = 1

/-- Definitional unfolding of `PaperLib.Hypergraph.IsUniqueColor`. -/
lemma isUniqueColor_def (H : Hypergraph V) {k : ℕ} (φ : V(H) → Fin k) (i : Fin k) :
    IsUniqueColor H φ i ↔ (colorClass H φ i).ncard = 1 := Iff.rfl

/-- Characterization of `PaperLib.Hypergraph.IsUniqueColor` via
`(colorClass H φ i).ncard = 1`. -/
@[simp, grind =]
theorem isUniqueColor_iff {H : Hypergraph V} {k : ℕ} {φ : V(H) → Fin k} {i : Fin k} :
    IsUniqueColor H φ i ↔ (colorClass H φ i).ncard = 1 := Iff.rfl

/-- The *unique-color count* `u_H(φ)` of a vertex coloring `φ : V(H) → Fin k`: the number of colors
`i : Fin k` whose color class has `Set.ncard` equal to `1`. -/
noncomputable def uniqueColorCount (H : Hypergraph V) {k : ℕ} (φ : V(H) → Fin k) : ℕ :=
  {i : Fin k | IsUniqueColor H φ i}.ncard

/-- Definitional unfolding of `PaperLib.Hypergraph.uniqueColorCount`. -/
lemma uniqueColorCount_def (H : Hypergraph V) {k : ℕ} (φ : V(H) → Fin k) :
    uniqueColorCount H φ = {i : Fin k | IsUniqueColor H φ i}.ncard := by rfl

/-- The *minimum unique-color count* `α(H)`: the infimum of `uniqueColorCount H φ` over all
panchromatic `panchromaticNumber H`-colorings `φ` of `H`. -/
noncomputable def minUniqueColors (H : Hypergraph V) : ℕ :=
  sInf (uniqueColorCount H ''
    {φ : V(H) → Fin (panchromaticNumber H) | IsPanchromaticColoring H φ})

/-- Definitional unfolding of `PaperLib.Hypergraph.minUniqueColors`. -/
lemma minUniqueColors_def (H : Hypergraph V) :
    minUniqueColors H = sInf (uniqueColorCount H ''
      {φ : V(H) → Fin (panchromaticNumber H) | IsPanchromaticColoring H φ}) := by rfl

/-- The empty hypergraph `⊥` has panchromatic number `0`. -/
@[simp]
theorem bot_panchromaticNumber : panchromaticNumber (⊥ : Hypergraph V) = 0 := by
  have hset : {k : ℕ | AdmitsPanchromatic (⊥ : Hypergraph V) k} = {0} := by
    ext k
    simp
  rw [panchromaticNumber_def, hset, csSup_singleton]

/-- The empty hypergraph `⊥` has bipanchromatic number `0`. -/
@[simp]
theorem bot_bipanchromaticNumber : bipanchromaticNumber (⊥ : Hypergraph V) = 0 := by
  have hset : {k : ℕ | AdmitsBipanchromatic (⊥ : Hypergraph V) k} = {0} := by
    ext k
    simp
  rw [bipanchromaticNumber_def, hset, csSup_singleton]

/-- For any coloring `φ : V(H) → Fin k`, the unique-color count `uniqueColorCount H φ` is at most
`k`. -/
theorem uniqueColorCount_le (H : Hypergraph V) {k : ℕ} (φ : V(H) → Fin k) :
    uniqueColorCount H φ ≤ k := by
  rw [uniqueColorCount_def]
  calc {i : Fin k | IsUniqueColor H φ i}.ncard
      ≤ (Set.univ : Set (Fin k)).ncard := Set.ncard_le_ncard (Set.subset_univ _) Set.finite_univ
    _ = k := by simp

/-- The empty hypergraph `⊥` has minimum unique-color count `0`. -/
@[simp]
theorem bot_minUniqueColors : minUniqueColors (⊥ : Hypergraph V) = 0 := by
  rw [minUniqueColors_def, bot_panchromaticNumber]
  obtain ⟨φ, hφ⟩ : AdmitsPanchromatic (⊥ : Hypergraph V) 0 := by simp
  have hle : sInf (uniqueColorCount (⊥ : Hypergraph V) ''
      {φ : V(⊥) → Fin 0 | IsPanchromaticColoring (⊥ : Hypergraph V) φ}) ≤
      uniqueColorCount (⊥ : Hypergraph V) φ :=
    Nat.sInf_le ⟨φ, hφ, rfl⟩
  have hu : uniqueColorCount (⊥ : Hypergraph V) φ ≤ 0 :=
    uniqueColorCount_le (⊥ : Hypergraph V) φ
  omega

end NumericalInvariants

section FiniteBoundsAndAttainment

variable {V : Type*}

/-- When `V(H)` is finite, the sum of `(colorClass H φ i).ncard` over all colors `i : Fin k` equals
`H.order`. -/
theorem sum_ncard_colorClass_eq_order {H : Hypergraph V} {k : ℕ} (hfin : V(H).Finite)
    (φ : V(H) → Fin k) :
    ∑ i : Fin k, (colorClass H φ i).ncard = H.order := by
  classical
  let hc : ∀ i : Fin k, (colorClass H φ i).Finite :=
    fun i ↦ hfin.subset (colorClass_subset_vertexSet H φ i)
  have hdisj : ((Finset.univ : Finset (Fin k)) : Set (Fin k)).PairwiseDisjoint
      (fun i ↦ (hc i).toFinset) := by
    intro i _ j _ hij
    exact Finset.disjoint_left.mpr fun v hvi hvj ↦
      Set.disjoint_left.mp (pairwise_disjoint_colorClass H φ hij)
        ((hc i).mem_toFinset.mp hvi) ((hc j).mem_toFinset.mp hvj)
  have hbiU : (Finset.univ : Finset (Fin k)).biUnion (fun i ↦ (hc i).toFinset) =
      hfin.toFinset := by
    ext v
    simp only [Finset.mem_biUnion, Finset.mem_univ, Set.Finite.mem_toFinset, mem_colorClass_iff,
      true_and]
    exact ⟨fun ⟨_, hv, _⟩ ↦ hv, fun hv ↦ ⟨φ ⟨v, hv⟩, hv, rfl⟩⟩
  have hcard := congrArg Finset.card hbiU
  rw [Finset.card_biUnion hdisj] at hcard
  rw [order_def, Set.ncard_eq_toFinset_card V(H) hfin, ← hcard]
  exact Finset.sum_congr rfl fun i _ ↦ Set.ncard_eq_toFinset_card (colorClass H φ i) (hc i)

/-- Every panchromatic `k`-coloring of a hypergraph `H` with finite vertex set satisfies
`k ≤ H.order`. -/
theorem IsPanchromaticColoring.le_order {H : Hypergraph V} {k : ℕ} {φ : V(H) → Fin k}
    (hφ : IsPanchromaticColoring H φ) (hfin : V(H).Finite) :
    k ≤ H.order := by
  have h1 : ∀ i ∈ (Finset.univ : Finset (Fin k)), 1 ≤ (colorClass H φ i).ncard := fun i _ ↦
    (Set.ncard_pos (hfin.subset (colorClass_subset_vertexSet H φ i))).mpr (hφ.colorClass_nonempty i)
  calc k = ∑ _i : Fin k, 1 := by simp
    _ ≤ ∑ i : Fin k, (colorClass H φ i).ncard := Finset.sum_le_sum h1
    _ = H.order := sum_ncard_colorClass_eq_order hfin φ

/-- Every panchromatic `k`-coloring of a hypergraph `H` with finite vertex set satisfies
`k ≤ e.ncard` for every hyperedge `e ∈ E(H)`. -/
theorem IsPanchromaticColoring.le_ncard_of_mem_edgeSet {H : Hypergraph V} {k : ℕ}
    {φ : V(H) → Fin k} (hφ : IsPanchromaticColoring H φ) (hfin : V(H).Finite) {e : Set V}
    (he : e ∈ E(H)) :
    k ≤ e.ncard := by
  choose f hf using hφ.inter_nonempty he
  have hfinj : Function.Injective f := by
    intro i j hij
    by_contra hne
    exact Set.disjoint_left.mp (pairwise_disjoint_colorClass H φ hne) (hf i).2 (hij ▸ (hf j).2)
  have hsub : Set.range f ⊆ e := by
    rintro _ ⟨i, rfl⟩
    exact (hf i).1
  calc k = (Set.range f).ncard := by
        rw [Set.ncard_range_of_injective hfinj, Nat.card_fin]
    _ ≤ e.ncard := Set.ncard_le_ncard hsub (H.finite_of_mem_edgeSet hfin he)

/-- Every bipanchromatic `k`-coloring of a hypergraph `H` with finite vertex set satisfies
`2 * k ≤ H.order`. -/
theorem IsBipanchromaticColoring.two_mul_le_order {H : Hypergraph V} {k : ℕ} {φ : V(H) → Fin k}
    (hφ : IsBipanchromaticColoring H φ) (hfin : V(H).Finite) :
    2 * k ≤ H.order := by
  have h2 := (isBipanchromaticColoring_iff_two_le_ncard hfin).mp hφ |>.2
  calc 2 * k = ∑ _i : Fin k, 2 := by simp [mul_comm]
    _ ≤ ∑ i : Fin k, (colorClass H φ i).ncard := Finset.sum_le_sum fun i _ ↦ h2 i
    _ = H.order := sum_ncard_colorClass_eq_order hfin φ

/-- If `H` has finite vertex set and admits a panchromatic `k`-coloring, then `k ≤ H.order`. -/
theorem AdmitsPanchromatic.le_order {H : Hypergraph V} {k : ℕ} (h : AdmitsPanchromatic H k)
    (hfin : V(H).Finite) :
    k ≤ H.order :=
  let ⟨_, hφ⟩ := h; hφ.le_order hfin

/-- If `H` has finite vertex set and admits a panchromatic `k`-coloring, then `k ≤ e.ncard` for
every `e ∈ E(H)`. -/
theorem AdmitsPanchromatic.le_ncard_of_mem_edgeSet {H : Hypergraph V} {k : ℕ}
    (h : AdmitsPanchromatic H k) (hfin : V(H).Finite) {e : Set V} (he : e ∈ E(H)) :
    k ≤ e.ncard :=
  let ⟨_, hφ⟩ := h; hφ.le_ncard_of_mem_edgeSet hfin he

/-- If `H` has finite vertex set and admits a bipanchromatic `k`-coloring, then
`2 * k ≤ H.order`. -/
theorem AdmitsBipanchromatic.two_mul_le_order {H : Hypergraph V} {k : ℕ}
    (h : AdmitsBipanchromatic H k) (hfin : V(H).Finite) :
    2 * k ≤ H.order :=
  let ⟨_, hφ⟩ := h; hφ.two_mul_le_order hfin

/-- If `H` has finite vertex set and admits a bipanchromatic `k`-coloring, then `k ≤ H.order`. -/
theorem AdmitsBipanchromatic.le_order {H : Hypergraph V} {k : ℕ} (h : AdmitsBipanchromatic H k)
    (hfin : V(H).Finite) :
    k ≤ H.order :=
  h.admitsPanchromatic.le_order hfin

/-- If `H` has finite vertex set and admits a bipanchromatic `k`-coloring, then `k ≤ e.ncard` for
every `e ∈ E(H)`. -/
theorem AdmitsBipanchromatic.le_ncard_of_mem_edgeSet {H : Hypergraph V} {k : ℕ}
    (h : AdmitsBipanchromatic H k) (hfin : V(H).Finite) {e : Set V} (he : e ∈ E(H)) :
    k ≤ e.ncard :=
  h.admitsPanchromatic.le_ncard_of_mem_edgeSet hfin he

/-- When `V(H)` is finite, `{k : ℕ | AdmitsPanchromatic H k}` is bounded above. -/
theorem bddAbove_admitsPanchromatic {H : Hypergraph V} (hfin : V(H).Finite) :
    BddAbove {k : ℕ | AdmitsPanchromatic H k} :=
  ⟨H.order, fun _ hk ↦ hk.le_order hfin⟩

/-- When `V(H)` is finite, `{k : ℕ | AdmitsBipanchromatic H k}` is bounded above. -/
theorem bddAbove_admitsBipanchromatic {H : Hypergraph V} (hfin : V(H).Finite) :
    BddAbove {k : ℕ | AdmitsBipanchromatic H k} :=
  ⟨H.order, fun _ hk ↦ hk.le_order hfin⟩

/-- When `V(H)` is finite, any panchromatic palette size `k` is at most
`panchromaticNumber H`. -/
theorem le_panchromaticNumber_of_admitsPanchromatic {H : Hypergraph V} (hfin : V(H).Finite)
    {k : ℕ} (hk : AdmitsPanchromatic H k) :
    k ≤ panchromaticNumber H :=
  le_csSup (bddAbove_admitsPanchromatic hfin) hk

/-- When `V(H)` is finite, any bipanchromatic palette size `k` is at most
`bipanchromaticNumber H`. -/
theorem le_bipanchromaticNumber_of_admitsBipanchromatic {H : Hypergraph V} (hfin : V(H).Finite)
    {k : ℕ} (hk : AdmitsBipanchromatic H k) :
    k ≤ bipanchromaticNumber H :=
  le_csSup (bddAbove_admitsBipanchromatic hfin) hk

/-- When `V(H)` is finite, `panchromaticNumber H ≤ H.order`. -/
theorem panchromaticNumber_le_order {H : Hypergraph V} (hfin : V(H).Finite) :
    panchromaticNumber H ≤ H.order := by
  rcases {k : ℕ | AdmitsPanchromatic H k}.eq_empty_or_nonempty with hemp | hne
  · rw [panchromaticNumber_def, hemp, csSup_empty]
    exact Nat.zero_le _
  · exact csSup_le hne fun _ hk ↦ hk.le_order hfin

/-- When `V(H)` is finite, `panchromaticNumber H ≤ e.ncard` for every hyperedge `e ∈ E(H)`. -/
theorem panchromaticNumber_le_ncard_of_mem_edgeSet {H : Hypergraph V} (hfin : V(H).Finite)
    {e : Set V} (he : e ∈ E(H)) :
    panchromaticNumber H ≤ e.ncard := by
  rcases {k : ℕ | AdmitsPanchromatic H k}.eq_empty_or_nonempty with hemp | hne
  · rw [panchromaticNumber_def, hemp, csSup_empty]
    exact Nat.zero_le _
  · exact csSup_le hne fun _ hk ↦ hk.le_ncard_of_mem_edgeSet hfin he

/-- When `V(H)` is finite, `2 * bipanchromaticNumber H ≤ H.order`. -/
theorem two_mul_bipanchromaticNumber_le_order {H : Hypergraph V} (hfin : V(H).Finite) :
    2 * bipanchromaticNumber H ≤ H.order := by
  rcases {k : ℕ | AdmitsBipanchromatic H k}.eq_empty_or_nonempty with hemp | hne
  · rw [bipanchromaticNumber_def, hemp, csSup_empty]
    exact Nat.zero_le _
  · have hmem : bipanchromaticNumber H ∈ {k : ℕ | AdmitsBipanchromatic H k} :=
      Nat.sSup_mem hne (bddAbove_admitsBipanchromatic hfin)
    exact hmem.two_mul_le_order hfin

/-- When `V(H)` is finite, `bipanchromaticNumber H ≤ panchromaticNumber H`. -/
theorem bipanchromaticNumber_le_panchromaticNumber {H : Hypergraph V} (hfin : V(H).Finite) :
    bipanchromaticNumber H ≤ panchromaticNumber H := by
  rcases {k : ℕ | AdmitsBipanchromatic H k}.eq_empty_or_nonempty with hemp | hne
  · rw [bipanchromaticNumber_def, hemp, csSup_empty]
    exact Nat.zero_le _
  · exact csSup_le hne fun _ hk ↦
      le_panchromaticNumber_of_admitsPanchromatic hfin hk.admitsPanchromatic

/-- Every hypergraph with nonempty vertex set and nonempty hyperedges admits a panchromatic
`1`-coloring. -/
theorem admitsPanchromatic_one_of_nonempty {H : Hypergraph V} (hne_edges : H.HasNonemptyEdges)
    (hV : V(H).Nonempty) :
    AdmitsPanchromatic H 1 := by
  obtain ⟨v₀, hv₀⟩ := hV
  refine ⟨fun _ ↦ 0, fun i ↦ ⟨⟨v₀, hv₀⟩, Subsingleton.elim _ _⟩, fun e he i ↦ ?_⟩
  obtain ⟨v, hv⟩ := hne_edges e he
  exact ⟨v, hv, mem_colorClass_iff.mpr ⟨H.mem_vertexSet_of_mem_edgeSet he hv,
    Subsingleton.elim _ _⟩⟩

/-- Every hypergraph with finite vertex set and nonempty hyperedges admits a panchromatic
`panchromaticNumber H`-coloring. -/
theorem admitsPanchromatic_panchromaticNumber {H : Hypergraph V} (hfin : V(H).Finite)
    (hne_edges : H.HasNonemptyEdges) :
    AdmitsPanchromatic H (panchromaticNumber H) := by
  rcases V(H).eq_empty_or_nonempty with hV | hV
  · have hE : E(H) = ∅ := by
      ext e
      simp only [Set.mem_empty_iff_false, iff_false]
      intro he
      have hsub : e ⊆ ∅ := hV ▸ H.subset_vertexSet_of_mem_edgeSet he
      exact (hne_edges e he).ne_empty (Set.subset_empty_iff.mp hsub)
    have hbot : H = ⊥ := Hypergraph.ext hV hE
    subst hbot
    simp
  · have hne : {k : ℕ | AdmitsPanchromatic H k}.Nonempty :=
      ⟨1, admitsPanchromatic_one_of_nonempty hne_edges hV⟩
    exact Nat.sSup_mem hne (bddAbove_admitsPanchromatic hfin)

/-- Every hypergraph with finite nonempty vertex set and nonempty hyperedges satisfies
`1 ≤ panchromaticNumber H`. -/
theorem one_le_panchromaticNumber_of_nonempty {H : Hypergraph V} (hfin : V(H).Finite)
    (hne_edges : H.HasNonemptyEdges) (hV : V(H).Nonempty) :
    1 ≤ panchromaticNumber H :=
  le_panchromaticNumber_of_admitsPanchromatic hfin
    (admitsPanchromatic_one_of_nonempty hne_edges hV)

/-- When `V(H)` is finite and `H` has nonempty hyperedges, the infimum defining
`minUniqueColors H` is attained by some panchromatic `panchromaticNumber H`-coloring of `H`. -/
theorem exists_isPanchromaticColoring_uniqueColorCount_eq_minUniqueColors {H : Hypergraph V}
    (hfin : V(H).Finite) (hne_edges : H.HasNonemptyEdges) :
    ∃ φ : V(H) → Fin (panchromaticNumber H),
      IsPanchromaticColoring H φ ∧ uniqueColorCount H φ = minUniqueColors H := by
  obtain ⟨φ₀, hφ₀⟩ := admitsPanchromatic_panchromaticNumber hfin hne_edges
  have hne : (uniqueColorCount H ''
      {φ : V(H) → Fin (panchromaticNumber H) | IsPanchromaticColoring H φ}).Nonempty :=
    ⟨uniqueColorCount H φ₀, φ₀, hφ₀, rfl⟩
  exact Nat.sInf_mem hne

/-- For every panchromatic `panchromaticNumber H`-coloring `φ`, `minUniqueColors H` is at most
`uniqueColorCount H φ`. -/
theorem minUniqueColors_le_uniqueColorCount {H : Hypergraph V}
    {φ : V(H) → Fin (panchromaticNumber H)} (hφ : IsPanchromaticColoring H φ) :
    minUniqueColors H ≤ uniqueColorCount H φ :=
  Nat.sInf_le ⟨φ, hφ, rfl⟩

/-- When `V(H)` is finite and `H` has nonempty hyperedges,
`minUniqueColors H ≤ panchromaticNumber H`. -/
theorem minUniqueColors_le_panchromaticNumber {H : Hypergraph V} (hfin : V(H).Finite)
    (hne_edges : H.HasNonemptyEdges) :
    minUniqueColors H ≤ panchromaticNumber H := by
  obtain ⟨φ, -, hφ⟩ :=
    exists_isPanchromaticColoring_uniqueColorCount_eq_minUniqueColors hfin hne_edges
  rw [← hφ]
  exact uniqueColorCount_le H φ

/-- When `V(H)` is finite and `H` has nonempty hyperedges,
`(minUniqueColors H + 1) / 2 ≤ panchromaticNumber H`. -/
theorem add_one_div_two_le_panchromaticNumber {H : Hypergraph V} (hfin : V(H).Finite)
    (hne_edges : H.HasNonemptyEdges) :
    (minUniqueColors H + 1) / 2 ≤ panchromaticNumber H := by
  have h := minUniqueColors_le_panchromaticNumber hfin hne_edges
  omega

/-- When `V(H)` is finite and `0 < bipanchromaticNumber H`, `H` admits a bipanchromatic
`bipanchromaticNumber H`-coloring. -/
theorem admitsBipanchromatic_bipanchromaticNumber_of_pos {H : Hypergraph V} (hfin : V(H).Finite)
    (hpos : 0 < bipanchromaticNumber H) :
    AdmitsBipanchromatic H (bipanchromaticNumber H) := by
  have hne : {k : ℕ | AdmitsBipanchromatic H k}.Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    simp [bipanchromaticNumber_def, hemp] at hpos
  exact Nat.sSup_mem hne (bddAbove_admitsBipanchromatic hfin)

/-- Under a panchromatic `k`-coloring of a finite-vertex hypergraph `H` with `k = H.order`, every
color class is a singleton and `uniqueColorCount H φ = k`. -/
theorem IsPanchromaticColoring.uniqueColorCount_eq_of_eq_order {H : Hypergraph V} {k : ℕ}
    {φ : V(H) → Fin k} (hφ : IsPanchromaticColoring H φ) (hfin : V(H).Finite)
    (hk : k = H.order) :
    uniqueColorCount H φ = k := by
  have h1 : ∀ i ∈ (Finset.univ : Finset (Fin k)), 1 ≤ (colorClass H φ i).ncard := fun i _ ↦
    (Set.ncard_pos (hfin.subset (colorClass_subset_vertexSet H φ i))).mpr (hφ.colorClass_nonempty i)
  have hsum : ∑ _i : Fin k, 1 = ∑ i : Fin k, (colorClass H φ i).ncard := by
    rw [sum_ncard_colorClass_eq_order hfin φ, ← hk]
    simp
  have hall := (Finset.sum_eq_sum_iff_of_le h1).mp hsum
  have huniv : {i : Fin k | IsUniqueColor H φ i} = Set.univ := by
    ext i
    simp only [Set.mem_ofPred_eq, isUniqueColor_iff, Set.mem_univ, iff_true]
    exact (hall i (Finset.mem_univ i)).symm
  rw [uniqueColorCount_def, huniv]
  simp

end FiniteBoundsAndAttainment

section SurjectiveCoarsening

variable {V : Type*}

/-- Composing a panchromatic `k`-coloring `φ` with a surjective map `g : Fin k → Fin s` yields a
panchromatic `s`-coloring `g ∘ φ`. -/
theorem IsPanchromaticColoring.comp_surjective {H : Hypergraph V} {k s : ℕ}
    {φ : V(H) → Fin k} {g : Fin k → Fin s} (hφ : IsPanchromaticColoring H φ)
    (hg : Function.Surjective g) :
    IsPanchromaticColoring H (g ∘ φ) := by
  refine ⟨hg.comp hφ.surjective, fun e he c ↦ ?_⟩
  obtain ⟨i, rfl⟩ := hg c
  obtain ⟨v, hve, hvi⟩ := hφ.inter_nonempty he i
  refine ⟨v, hve, ?_⟩
  rw [colorClass_comp H φ g (g i)]
  exact Set.mem_iUnion₂.mpr ⟨i, rfl, hvi⟩

/-- Composing a bipanchromatic `k`-coloring `φ` with a surjective map `g : Fin k → Fin s` yields a
bipanchromatic `s`-coloring `g ∘ φ`. -/
theorem IsBipanchromaticColoring.comp_surjective {H : Hypergraph V} {k s : ℕ}
    {φ : V(H) → Fin k} {g : Fin k → Fin s} (hφ : IsBipanchromaticColoring H φ)
    (hg : Function.Surjective g) :
    IsBipanchromaticColoring H (g ∘ φ) := by
  refine ⟨hφ.isPanchromaticColoring.comp_surjective hg, fun c ↦ ?_⟩
  obtain ⟨i, rfl⟩ := hg c
  obtain ⟨u, hu, v, hv, huv⟩ := hφ.2 i
  have hsub : colorClass H φ i ⊆ colorClass H (g ∘ φ) (g i) := by
    intro x hx
    rw [colorClass_comp H φ g (g i)]
    exact Set.mem_iUnion₂.mpr ⟨i, rfl, hx⟩
  exact ⟨u, hsub hu, v, hsub hv, huv⟩

private lemma exists_surjective_fin_of_le {s k : ℕ} (hs : 1 ≤ s) (hsk : s ≤ k) :
    ∃ g : Fin k → Fin s, Function.Surjective g := by
  refine ⟨fun i ↦ ⟨min i.1 (s - 1), by omega⟩, fun c ↦ ?_⟩
  refine ⟨⟨c.1, Nat.lt_of_lt_of_le c.2 hsk⟩, ?_⟩
  ext
  simp
  omega

/-- Downward palette monotonicity of panchromatic colorability for `1 ≤ s ≤ k`. -/
theorem AdmitsPanchromatic.of_le {H : Hypergraph V} {s k : ℕ} (hk : AdmitsPanchromatic H k)
    (hs : 1 ≤ s) (hsk : s ≤ k) :
    AdmitsPanchromatic H s := by
  obtain ⟨φ, hφ⟩ := hk
  obtain ⟨g, hg⟩ := exists_surjective_fin_of_le hs hsk
  exact ⟨g ∘ φ, hφ.comp_surjective hg⟩

/-- Downward palette monotonicity of bipanchromatic colorability for `1 ≤ s ≤ k`. -/
theorem AdmitsBipanchromatic.of_le {H : Hypergraph V} {s k : ℕ} (hk : AdmitsBipanchromatic H k)
    (hs : 1 ≤ s) (hsk : s ≤ k) :
    AdmitsBipanchromatic H s := by
  obtain ⟨φ, hφ⟩ := hk
  obtain ⟨g, hg⟩ := exists_surjective_fin_of_le hs hsk
  exact ⟨g ∘ φ, hφ.comp_surjective hg⟩

end SurjectiveCoarsening

section IsomorphismInvariance

variable {V₁ V₂ : Type*} {H₁ : Hypergraph V₁} {H₂ : Hypergraph V₂}

private lemma mapSet_colorClass_comp (e : H₁.Iso H₂) {k : ℕ} (φ : V(H₂) → Fin k) (i : Fin k) :
    mapSet e.toEquiv (colorClass H₁ (φ ∘ e.toEquiv) i) = colorClass H₂ φ i := by
  ext y
  rw [mem_mapSet_iff, mem_colorClass_iff]
  constructor
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨hxV, hφx⟩ := mem_colorClass_iff.mp hx
    have hxeq : (⟨x.1, hxV⟩ : V(H₁)) = x := rfl
    rw [hxeq, Function.comp_apply] at hφx
    exact ⟨(e.toEquiv x).2, hφx⟩
  · rintro ⟨hy, hφy⟩
    refine ⟨e.toEquiv.symm ⟨y, hy⟩, ?_, ?_⟩
    · rw [mem_colorClass_iff]
      refine ⟨(e.toEquiv.symm ⟨y, hy⟩).2, ?_⟩
      simp [hφy]
    · exact congrArg Subtype.val (e.toEquiv.apply_symm_apply ⟨y, hy⟩)

private lemma isPanchromaticColoring_comp_toEquiv (e : H₁.Iso H₂) {k : ℕ} {φ : V(H₂) → Fin k}
    (hφ : IsPanchromaticColoring H₂ φ) :
    IsPanchromaticColoring H₁ (φ ∘ e.toEquiv) := by
  refine ⟨hφ.surjective.comp e.toEquiv.surjective, fun f₁ hf₁ i ↦ ?_⟩
  have hf₂ : mapSet e.toEquiv f₁ ∈ E(H₂) :=
    (e.mapSet_mem_edgeSet_iff (H₁.subset_vertexSet_of_mem_edgeSet hf₁)).mpr hf₁
  obtain ⟨y, hyf₂, hyi⟩ := hφ.inter_nonempty hf₂ i
  obtain ⟨x, hxf₁, rfl⟩ := (mem_mapSet_iff e.toEquiv).mp hyf₂
  rw [← mapSet_colorClass_comp e φ i, val_mem_mapSet_iff] at hyi
  exact ⟨x.1, hxf₁, hyi⟩

private lemma isBipanchromaticColoring_comp_toEquiv (e : H₁.Iso H₂) {k : ℕ} {φ : V(H₂) → Fin k}
    (hφ : IsBipanchromaticColoring H₂ φ) :
    IsBipanchromaticColoring H₁ (φ ∘ e.toEquiv) := by
  refine ⟨isPanchromaticColoring_comp_toEquiv e hφ.isPanchromaticColoring, fun i ↦ ?_⟩
  obtain ⟨u, hu, v, hv, huv⟩ := hφ.2 i
  rw [← mapSet_colorClass_comp e φ i] at hu hv
  obtain ⟨u', hu', rfl⟩ := (mem_mapSet_iff e.toEquiv).mp hu
  obtain ⟨v', hv', rfl⟩ := (mem_mapSet_iff e.toEquiv).mp hv
  refine ⟨u'.1, hu', v'.1, hv', fun h ↦ huv ?_⟩
  exact congrArg (fun z : V(H₁) ↦ (e.toEquiv z : V₂)) (Subtype.ext h)

private lemma uniqueColorCount_comp_toEquiv (e : H₁.Iso H₂) {k : ℕ} (φ : V(H₂) → Fin k) :
    uniqueColorCount H₁ (φ ∘ e.toEquiv) = uniqueColorCount H₂ φ := by
  rw [uniqueColorCount_def, uniqueColorCount_def]
  congr 1
  ext i
  simp only [Set.mem_ofPred_eq, isUniqueColor_iff, ← mapSet_colorClass_comp e φ i,
    ncard_mapSet e.toEquiv (colorClass_subset_vertexSet H₁ _ i)]

/-- Hypergraph isomorphisms preserve panchromatic `k`-colorability. -/
theorem Iso.admitsPanchromatic_iff (e : H₁.Iso H₂) {k : ℕ} :
    AdmitsPanchromatic H₁ k ↔ AdmitsPanchromatic H₂ k :=
  ⟨fun ⟨φ, hφ⟩ ↦ ⟨φ ∘ e.symm.toEquiv, isPanchromaticColoring_comp_toEquiv e.symm hφ⟩,
    fun ⟨φ, hφ⟩ ↦ ⟨φ ∘ e.toEquiv, isPanchromaticColoring_comp_toEquiv e hφ⟩⟩

/-- Hypergraph isomorphisms preserve bipanchromatic `k`-colorability. -/
theorem Iso.admitsBipanchromatic_iff (e : H₁.Iso H₂) {k : ℕ} :
    AdmitsBipanchromatic H₁ k ↔ AdmitsBipanchromatic H₂ k :=
  ⟨fun ⟨φ, hφ⟩ ↦ ⟨φ ∘ e.symm.toEquiv, isBipanchromaticColoring_comp_toEquiv e.symm hφ⟩,
    fun ⟨φ, hφ⟩ ↦ ⟨φ ∘ e.toEquiv, isBipanchromaticColoring_comp_toEquiv e hφ⟩⟩

/-- Isomorphic hypergraphs have equal panchromatic numbers. -/
theorem Iso.panchromaticNumber_eq (e : H₁.Iso H₂) :
    panchromaticNumber H₁ = panchromaticNumber H₂ := by
  have hset : {k : ℕ | AdmitsPanchromatic H₁ k} = {k : ℕ | AdmitsPanchromatic H₂ k} := by
    ext k
    exact Iso.admitsPanchromatic_iff e
  rw [panchromaticNumber_def, panchromaticNumber_def, hset]

/-- Isomorphic hypergraphs have equal bipanchromatic numbers. -/
theorem Iso.bipanchromaticNumber_eq (e : H₁.Iso H₂) :
    bipanchromaticNumber H₁ = bipanchromaticNumber H₂ := by
  have hset : {k : ℕ | AdmitsBipanchromatic H₁ k} = {k : ℕ | AdmitsBipanchromatic H₂ k} := by
    ext k
    exact Iso.admitsBipanchromatic_iff e
  rw [bipanchromaticNumber_def, bipanchromaticNumber_def, hset]

private lemma image_uniqueColorCount_eq (e : H₁.Iso H₂) (k : ℕ) :
    uniqueColorCount H₁ '' {φ : V(H₁) → Fin k | IsPanchromaticColoring H₁ φ} =
      uniqueColorCount H₂ '' {φ : V(H₂) → Fin k | IsPanchromaticColoring H₂ φ} := by
  ext m
  simp only [Set.mem_image, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨φ, hφ, rfl⟩
    exact ⟨φ ∘ e.symm.toEquiv, isPanchromaticColoring_comp_toEquiv e.symm hφ,
      uniqueColorCount_comp_toEquiv e.symm φ⟩
  · rintro ⟨φ, hφ, rfl⟩
    exact ⟨φ ∘ e.toEquiv, isPanchromaticColoring_comp_toEquiv e hφ,
      uniqueColorCount_comp_toEquiv e φ⟩

/-- Isomorphic hypergraphs have equal minimum unique-color counts. -/
theorem Iso.minUniqueColors_eq (e : H₁.Iso H₂) :
    minUniqueColors H₁ = minUniqueColors H₂ := by
  rw [minUniqueColors_def, minUniqueColors_def, Iso.panchromaticNumber_eq e,
    image_uniqueColorCount_eq e]

end IsomorphismInvariance

section SingleEdgeFourBenchmark

/-- The single-hyperedge `4`-vertex hypergraph `H_4` on `Fin 4` with `V(H_4) = Set.univ` and
`E(H_4) = {Set.univ}`. -/
def singleEdgeFourHypergraph : Hypergraph (Fin 4) where
  vertexSet := Set.univ
  edgeSet := {Set.univ}
  subset_vertexSet_of_mem_edgeSet' _ _ := Set.subset_univ _

/-- The vertex set of `PaperLib.Hypergraph.singleEdgeFourHypergraph` is `Set.univ`. -/
@[simp]
theorem singleEdgeFourHypergraph_vertexSet :
    V(singleEdgeFourHypergraph) = Set.univ := by rfl

/-- The hyperedge set of `PaperLib.Hypergraph.singleEdgeFourHypergraph` is `{Set.univ}`. -/
@[simp]
theorem singleEdgeFourHypergraph_edgeSet :
    E(singleEdgeFourHypergraph) = {Set.univ} := by rfl

/-- The order of `PaperLib.Hypergraph.singleEdgeFourHypergraph` is `4`. -/
@[simp]
theorem singleEdgeFourHypergraph_order :
    singleEdgeFourHypergraph.order = 4 := by
  simp [order_def]

/-- `PaperLib.Hypergraph.singleEdgeFourHypergraph` has nonempty hyperedges. -/
theorem hasNonemptyEdges_singleEdgeFourHypergraph :
    singleEdgeFourHypergraph.HasNonemptyEdges := by
  rw [hasNonemptyEdges_def]
  rintro e rfl
  exact ⟨0, Set.mem_univ 0⟩

/-- On the single-hyperedge `4`-vertex hypergraph `H_4`, `χ_p(H_4) = 4`. -/
theorem panchromaticNumber_singleEdgeFourHypergraph :
    panchromaticNumber singleEdgeFourHypergraph = 4 := by
  have hfin : V(singleEdgeFourHypergraph).Finite := Set.toFinite _
  have hle : panchromaticNumber singleEdgeFourHypergraph ≤ 4 := by
    simpa using panchromaticNumber_le_order hfin
  have hadm : AdmitsPanchromatic singleEdgeFourHypergraph 4 := by
    refine ⟨Subtype.val, fun i ↦ ⟨⟨i, Set.mem_univ i⟩, rfl⟩, ?_⟩
    rintro e rfl i
    exact ⟨i, Set.mem_univ i, mem_colorClass_iff.mpr ⟨Set.mem_univ i, rfl⟩⟩
  exact le_antisymm hle
    (le_panchromaticNumber_of_admitsPanchromatic hfin hadm)

/-- On the single-hyperedge `4`-vertex hypergraph `H_4`, `α(H_4) = 4`. -/
theorem minUniqueColors_singleEdgeFourHypergraph :
    minUniqueColors singleEdgeFourHypergraph = 4 := by
  have hfin : V(singleEdgeFourHypergraph).Finite := Set.toFinite _
  obtain ⟨φ, hφ, hmin⟩ :=
    exists_isPanchromaticColoring_uniqueColorCount_eq_minUniqueColors
      hfin hasNonemptyEdges_singleEdgeFourHypergraph
  have hk : panchromaticNumber singleEdgeFourHypergraph = singleEdgeFourHypergraph.order := by
    rw [panchromaticNumber_singleEdgeFourHypergraph, singleEdgeFourHypergraph_order]
  rw [← hmin, hφ.uniqueColorCount_eq_of_eq_order hfin hk,
    panchromaticNumber_singleEdgeFourHypergraph]

/-- On the single-hyperedge `4`-vertex hypergraph `H_4`, `χ_p^2(H_4) = 2`. -/
theorem bipanchromaticNumber_singleEdgeFourHypergraph :
    bipanchromaticNumber singleEdgeFourHypergraph = 2 := by
  have hfin : V(singleEdgeFourHypergraph).Finite := Set.toFinite _
  have h2le := two_mul_bipanchromaticNumber_le_order hfin
  rw [singleEdgeFourHypergraph_order] at h2le
  have hadm : AdmitsBipanchromatic singleEdgeFourHypergraph 2 := by
    let φ : V(singleEdgeFourHypergraph) → Fin 2 := fun x ↦ ⟨x.1.1 / 2, by omega⟩
    have hpan : IsPanchromaticColoring singleEdgeFourHypergraph φ := by
      rw [isPanchromaticColoring_iff_of_edgeSet_nonempty ⟨Set.univ, rfl⟩]
      rintro e rfl i
      fin_cases i
      · exact ⟨0, Set.mem_univ 0, mem_colorClass_iff.mpr ⟨Set.mem_univ 0, rfl⟩⟩
      · exact ⟨2, Set.mem_univ 2, mem_colorClass_iff.mpr ⟨Set.mem_univ 2, rfl⟩⟩
    refine ⟨φ, hpan, fun i ↦ ?_⟩
    fin_cases i
    · exact ⟨0, mem_colorClass_iff.mpr ⟨Set.mem_univ 0, rfl⟩,
        1, mem_colorClass_iff.mpr ⟨Set.mem_univ 1, rfl⟩, by decide⟩
    · exact ⟨2, mem_colorClass_iff.mpr ⟨Set.mem_univ 2, rfl⟩,
        3, mem_colorClass_iff.mpr ⟨Set.mem_univ 3, rfl⟩, by decide⟩
  have hge := le_bipanchromaticNumber_of_admitsBipanchromatic hfin hadm
  omega

end SingleEdgeFourBenchmark

end PaperLib.Hypergraph
