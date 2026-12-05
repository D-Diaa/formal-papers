module

public import PaperLib.Combinatorics.Digraph.Domination

import PaperLib.Combinatorics.Digraph.MetricGirth

/-!
# Directed Domination, Local Boundedness, and Tournament Chromatic Bounds

This module builds on `PaperLib.Combinatorics.Digraph.Domination` (`IsDominatingSet`,
`IsAbsorbingSet`, `outDominationNumber`, `absorbingNumber`, `arcNeighborSet`, and
`acyclicColorable_iff_forall_scc`) and `PaperLib.Combinatorics.Digraph.Boundary`
(`Iso.induce`) to develop tournament domination helpers, local boundedness, the Klingelhöfer–Newman
shortest-path `5t` betweenness lemma, and the 2025 Nguyen–Scott–Seymour out-neighborhood
conjecture:

1. **Finset domination helpers and tournament common-neighbor witnesses**: finset realizations and
   threshold equivalences for `Digraph.outDominationNumber` and `Digraph.absorbingNumber`,
   common in- and out-neighbor extraction below the domination and absorbing thresholds in
   tournaments (`IsTournament.exists_common_inNeighbor_of_card_lt_outDominationNumber`,
   `IsTournament.exists_common_outNeighbor_of_card_lt_absorbingNumber`), and exact `1`-domination
   for finite nonempty transitive tournaments
   (`IsTournament.outDominationNumber_eq_one_of_isTrans`).
2. **Betweenness neighborhoods and local boundedness (`betweenIn`, `IsOutBounded`, `IsInBounded`,
   `IsArcBounded`)**: two-arc betweenness sets `N^+(u) ∩ N^-(v)` (dual to `Digraph.arcNeighborSet`),
   local `t`-acyclic-colorability predicates with chromatic-number equivalences on finite loopless
   digraphs, monotonicity, induced inheritance, isomorphism invariance, and arc-reversal duality;
   plus finite SCC chromatic reduction (`Digraph.chromaticNumber_le_of_forall_scc`).
3. **Source insertion and domination–chromatic bounds**:
   `IsTournament.acyclicColorable_insert_source`,
   `IsTournament.acyclicColorable_mul_of_isDominatingSet`,
   `IsTournament.chromaticNumber_le_mul_outDominationNumber`, and
   `IsTournament.chromaticNumber_le_mul_absorbingNumber`.
4. **Klingelhöfer–Newman shortest-path `5t` lemma and neighborhood splitting**:
   `IsTournament.IsArcBounded.acyclicColorable_betweenIn_of_reflTransGen` and its
   `chromaticNumber` and `IsStronglyConnected` specializations, proved from scratch via
   shortest-path shortcut bounds and residue-modulo-`5` coloring; plus
   `IsTournament.chromaticNumber_le_one_add_outNeighbor_add_inNeighbor`.
5. **Nguyen–Scott–Seymour out-neighborhood conjecture and sharpness witnesses**: canonical `Prop`
   formulation `Digraph.NguyenScottSeymourOutNeighborhoodConjecture` (distinct from the 2023
   complete-pair conjecture `Digraph.NguyenScottSeymourConjecture` in
   `PaperLib.Combinatorics.Digraph.ElZaharErdos`), universe-polymorphic `Fintype` equivalence
   `Digraph.nguyenScottSeymourOutNeighborhoodConjecture_iff_fintype`, conditional linear bounds
   `2 * t + 1` and `3 * t`, unconditional `c = 1` base case, and `Fin 1`, `Fin 3`, and
   `Digraph.cycTournamentFinThree` witnesses.

### Boundary regimes (`\label{rem:digraph_local_boundedness_boundaries}`)
Every finite-valued `ℕ` domination or chromatic invariant projects from `ℕ∞` via `ENat.toNat`
(sending `⊤` to `0`), so `chromaticNumber` equivalences require `[Finite V]` and `IsLoopless`,
and finite domination thresholds require `[Finite V]`. On `Fin 1` and transitive `Fin 3`, the
case `t = 0` witnesses that `1 ≤ t` cannot be omitted in `t * outDominationNumber` or in the
`5t` betweenness bound, and omitting `ReflTransGen D.Adj v u` breaks the `t = 0` betweenness
bound even when `D.Adj u v` holds.

## Main declarations

- `Digraph.exists_isDominatingSet_finset_card_eq_outDominationNumber`,
  `Digraph.outDominationNumber_le_finset_iff`, `Digraph.le_outDominationNumber_finset_iff`,
  `Digraph.IsTournament.exists_common_inNeighbor_of_card_lt_outDominationNumber`,
  `Digraph.IsTournament.exists_common_outNeighbor_of_card_lt_absorbingNumber`,
  `Digraph.IsTournament.outDominationNumber_eq_one_of_isTrans`
- `Digraph.betweenIn`, `Digraph.Iso.image_arcNeighborSet`, `Digraph.Iso.image_betweenIn`,
  `Digraph.Iso.induceOutNeighborSet`, `Digraph.Iso.induceInNeighborSet`,
  `Digraph.IsOutBounded`, `Digraph.IsInBounded`, `Digraph.IsArcBounded`,
  `Digraph.isOutBounded_iff_forall_chromaticNumber_le`,
  `Digraph.isInBounded_iff_forall_chromaticNumber_le`,
  `Digraph.isArcBounded_iff_forall_chromaticNumber_le`,
  `Digraph.chromaticNumber_le_of_forall_scc`
- `Digraph.IsTournament.acyclicColorable_insert_source`,
  `Digraph.IsTournament.acyclicColorable_mul_of_isDominatingSet`,
  `Digraph.IsTournament.chromaticNumber_le_mul_outDominationNumber`,
  `Digraph.IsTournament.chromaticNumber_le_mul_absorbingNumber`
- `Digraph.IsTournament.IsArcBounded.one_le_of_adj_of_reflTransGen`,
  `Digraph.IsTournament.IsArcBounded.acyclicColorable_betweenIn_of_reflTransGen`,
  `Digraph.IsTournament.IsArcBounded.chromaticNumber_induce_betweenIn_le_of_reflTransGen`,
  `Digraph.IsTournament.IsArcBounded.acyclicColorable_betweenIn_of_isStronglyConnected`,
  `Digraph.IsTournament.IsArcBounded.chromaticNumber_induce_betweenIn_le_of_isStronglyConnected`,
  `Digraph.IsTournament.chromaticNumber_le_one_add_outNeighbor_add_inNeighbor`
- `Digraph.NguyenScottSeymourOutNeighborhoodConjecture`,
  `Digraph.nguyenScottSeymourOutNeighborhoodConjecture_iff_fintype`,
  `Digraph.IsTournament.chromaticNumber_le_of_nguyenScottSeymourOutNeighborhoodConjecture`,
  `IsTournament.chromaticNumber_le_three_mul_of_nguyenScottSeymourOutNeighborhoodConjecture`,
  `Digraph.IsTournament.exists_outNeighbor_one_le_chromaticNumber_of_two_le`
- `Digraph.exists_fin_one_isOutBounded_zero_sharpness`,
  `Digraph.exists_fin_three_transitive_betweenIn_sharpness`,
  `Digraph.cycTournamentFinThree_domination_and_boundedness`
-/

@[expose] public section

open Finset Function Relation

namespace Digraph

/-! ### 1. Finset Domination Helpers and Tournament Common-Neighbor Witnesses -/

section DominationHelpers
variable {V : Type*}

/-- Every finite dominating set `S : Finset V` satisfies `D.outDominationNumber ≤ S.card` (without
assuming `[Finite V]`). -/
theorem IsDominatingSet.outDominationNumber_le_card_finset {D : Digraph V} {S : Finset V}
    (hS : PaperLib.Digraph.IsDominatingSet D (S : Set V)) : D.outDominationNumber ≤ S.card := by
  have hle : D.edominationNumber ≤ (S.card : ℕ∞) := by
    simpa [Set.encard_coe_eq_coe_finsetCard] using edominationNumber_le_of_isDominatingSet hS
  exact ENat.toNat_le_of_le_natCast hle

/-- Every finite digraph admits a dominating finset realizing `D.outDominationNumber`. -/
theorem exists_isDominatingSet_finset_card_eq_outDominationNumber [Finite V] (D : Digraph V) :
    ∃ S : Finset V, PaperLib.Digraph.IsDominatingSet D (S : Set V) ∧
      S.card = D.outDominationNumber := by
  cases nonempty_fintype V
  simpa [outDominationNumber_eq_dominationNumber] using
    PaperLib.Digraph.exists_isDominatingSet_card_eq_dominationNumber D

/-- On a finite vertex type, `D.outDominationNumber ≤ n` iff `D` admits a dominating finset of
cardinality at most `n`. -/
theorem outDominationNumber_le_finset_iff [Finite V] {D : Digraph V} {n : ℕ} :
    D.outDominationNumber ≤ n ↔
      ∃ S : Finset V, PaperLib.Digraph.IsDominatingSet D (S : Set V) ∧ S.card ≤ n := by
  refine ⟨fun h ↦ ?_,
    fun ⟨S, hS, hc⟩ ↦ (IsDominatingSet.outDominationNumber_le_card_finset hS).trans hc⟩
  obtain ⟨S, hS, hc⟩ := exists_isDominatingSet_finset_card_eq_outDominationNumber D
  exact ⟨S, hS, hc.trans_le h⟩

/-- On a finite vertex type, `k ≤ D.outDominationNumber` iff every dominating finset has
cardinality at least `k`. -/
theorem le_outDominationNumber_finset_iff [Finite V] {D : Digraph V} {k : ℕ} :
    k ≤ D.outDominationNumber ↔
      ∀ S : Finset V, PaperLib.Digraph.IsDominatingSet D (S : Set V) → k ≤ S.card := by
  refine ⟨fun hk S hS ↦ hk.trans (IsDominatingSet.outDominationNumber_le_card_finset hS),
    fun h ↦ ?_⟩
  obtain ⟨S, hS, hc⟩ := exists_isDominatingSet_finset_card_eq_outDominationNumber D
  exact hc ▸ h S hS

/-- In any tournament `D`, every finset `S` of cardinality strictly less than
`D.outDominationNumber` admits a common in-neighbor `w` beating every vertex in `S`. -/
theorem IsTournament.exists_common_inNeighbor_of_card_lt_outDominationNumber {D : Digraph V}
    (hD : D.IsTournament) {S : Finset V} (hcard : S.card < D.outDominationNumber) :
    ∃ w : V, ∀ u ∈ S, D.Adj w u := by
  have hpos : 0 < D.outDominationNumber := lt_of_le_of_lt (Nat.zero_le _) hcard
  have hne_top : D.edominationNumber ≠ ⊤ := by
    intro htop; simp [outDominationNumber_def, htop] at hpos
  have hlt : (S.card : ℕ∞) < D.edominationNumber := by
    rw [← ENat.natCast_toNat hne_top]; exact Nat.cast_lt.mpr hcard
  have hnot : ¬ PaperLib.Digraph.IsDominatingSet D (S : Set V) := fun hdom ↦
    not_lt_of_ge (by simpa [Set.encard_coe_eq_coe_finsetCard] using
      edominationNumber_le_of_isDominatingSet hdom) hlt
  rw [PaperLib.Digraph.isDominatingSet_iff] at hnot; push Not at hnot
  obtain ⟨w, hwS, hno⟩ := hnot
  exact ⟨w, fun u hu ↦ (hD.adj_iff_not_adj (fun heq ↦ by rw [heq] at hwS; exact hwS hu)).mpr
    (hno u hu)⟩

/-- In any tournament `D`, every finset `S` of cardinality strictly less than
`D.absorbingNumber` admits a common out-neighbor `w` beaten by every vertex in `S`. -/
theorem IsTournament.exists_common_outNeighbor_of_card_lt_absorbingNumber {D : Digraph V}
    (hD : D.IsTournament) {S : Finset V} (hcard : S.card < D.absorbingNumber) :
    ∃ w : V, ∀ u ∈ S, D.Adj u w := by
  rw [← outDominationNumber_reverse] at hcard
  exact (isTournament_reverse_iff.mpr hD).exists_common_inNeighbor_of_card_lt_outDominationNumber
    hcard

/-- Every nonempty finite transitive tournament has out-domination number `1`. -/
theorem IsTournament.outDominationNumber_eq_one_of_isTrans [Finite V] [Nonempty V] {D : Digraph V}
    (hD : D.IsTournament) (htrans : IsTrans V D.Adj) : D.outDominationNumber = 1 := by
  obtain ⟨s, hs⟩ := (hD.isTrans_iff_isAcyclic.mp htrans).exists_isSource
  have hdom : PaperLib.Digraph.IsDominatingSet D (({s} : Finset V) : Set V) := fun v hv ↦
    ⟨s, by simp, (hD.adj_or_adj (fun heq ↦ hv (by simp [heq]))).resolve_right (hs v)⟩
  exact le_antisymm (by simpa using IsDominatingSet.outDominationNumber_le_card_finset hdom)
    (one_le_outDominationNumber_of_nonempty D)

end DominationHelpers

/-! ### 2. Betweenness Neighborhoods, Local Boundedness, and Finite SCC Reduction -/

section LocalBoundedness
variable {V W : Type*}

/-- Digraph isomorphisms map arc-neighborhoods to arc-neighborhoods. -/
theorem Iso.image_arcNeighborSet {D : Digraph V} {E : Digraph W} (φ : D.Iso E) (u v : V) :
    φ '' D.arcNeighborSet u v = E.arcNeighborSet (φ u) (φ v) := by
  ext y
  refine ⟨fun ⟨w, ⟨h1, h2⟩, hw⟩ ↦ ?_, fun ⟨h1, h2⟩ ↦ ?_⟩
  · rw [← hw]; exact ⟨φ.map_rel_iff.mpr h1, φ.map_rel_iff.mpr h2⟩
  · obtain ⟨w, hw⟩ := φ.surjective y
    exact ⟨w, ⟨φ.map_rel_iff.mp (hw ▸ h1), φ.map_rel_iff.mp (hw ▸ h2)⟩, hw⟩

/-- The set `D.outNeighborSet u ∩ D.inNeighborSet v` of vertices `w` lying on a two-step path
`u → w → v`. -/
def betweenIn (D : Digraph V) (u v : V) : Set V := D.outNeighborSet u ∩ D.inNeighborSet v

lemma betweenIn_def (D : Digraph V) (u v : V) :
    D.betweenIn u v = D.outNeighborSet u ∩ D.inNeighborSet v := rfl

@[simp, grind =] theorem mem_betweenIn_iff {D : Digraph V} {u v w : V} :
    w ∈ D.betweenIn u v ↔ D.Adj u w ∧ D.Adj w v := .rfl

theorem betweenIn_eq_arcNeighborSet_swap (D : Digraph V) (u v : V) :
    D.betweenIn u v = D.arcNeighborSet v u := rfl

@[simp] theorem betweenIn_reverse (D : Digraph V) (u v : V) :
    D.reverse.betweenIn u v = D.arcNeighborSet u v := by ext w; simp [and_comm]

@[simp] theorem betweenIn_bot (u v : V) : (⊥ : Digraph V).betweenIn u v = ∅ := by ext; simp

theorem betweenIn_mono {D₁ D₂ : Digraph V} (hle : D₁ ≤ D₂) (u v : V) :
    D₁.betweenIn u v ⊆ D₂.betweenIn u v := fun _ ⟨h₁, h₂⟩ ↦ ⟨hle h₁, hle h₂⟩

theorem Iso.image_betweenIn {D : Digraph V} {E : Digraph W} (φ : D.Iso E) (u v : V) :
    φ '' D.betweenIn u v = E.betweenIn (φ u) (φ v) := by
  simpa only [betweenIn_eq_arcNeighborSet_swap] using φ.image_arcNeighborSet v u

/-- Digraph isomorphism between induced out-neighborhoods `D.induce (D.outNeighborSet v)` and
`E.induce (E.outNeighborSet (φ v))`. -/
def Iso.induceOutNeighborSet {D : Digraph V} {E : Digraph W} (φ : D.Iso E) (v : V) :
    (D.induce (D.outNeighborSet v)).Iso (E.induce (E.outNeighborSet (φ v))) :=
  φ.induce (φ.outNeighborSet_apply v).symm

/-- Digraph isomorphism between induced in-neighborhoods `D.induce (D.inNeighborSet v)` and
`E.induce (E.inNeighborSet (φ v))`. -/
def Iso.induceInNeighborSet {D : Digraph V} {E : Digraph W} (φ : D.Iso E) (v : V) :
    (D.induce (D.inNeighborSet v)).Iso (E.induce (E.inNeighborSet (φ v))) :=
  φ.induce (φ.inNeighborSet_apply v).symm

/-- A digraph `D` is `t`-out-bounded if every out-neighborhood `D.outNeighborSet v` induces a
`t`-acyclically colorable subdigraph. -/
def IsOutBounded (D : Digraph V) (t : ℕ) : Prop :=
  ∀ v : V, (D.induce (D.outNeighborSet v)).AcyclicColorable t

lemma isOutBounded_def (D : Digraph V) (t : ℕ) :
    D.IsOutBounded t = ∀ v : V, (D.induce (D.outNeighborSet v)).AcyclicColorable t := rfl

@[grind =] theorem isOutBounded_iff {D : Digraph V} {t : ℕ} :
    D.IsOutBounded t ↔ ∀ v : V, (D.induce (D.outNeighborSet v)).AcyclicColorable t := .rfl

theorem IsOutBounded.mono {D : Digraph V} {t₁ t₂ : ℕ} (hle : t₁ ≤ t₂)
    (h : D.IsOutBounded t₁) : D.IsOutBounded t₂ := fun v ↦ (h v).mono hle

theorem IsOutBounded.induce {D : Digraph V} {t : ℕ} (h : D.IsOutBounded t) (S : Set V) :
    (D.induce S).IsOutBounded t := by
  intro x
  obtain ⟨c, hc⟩ := h x.1
  let f : ((D.induce S).outNeighborSet x) → (D.outNeighborSet x.1) :=
    fun y ↦ ⟨y.1.1, induce_adj.mp (mem_outNeighborSet_iff.mp y.2)⟩
  refine ⟨fun y ↦ c (f y), fun a ↦ ?_⟩
  let φ : (((D.induce S).induce ((D.induce S).outNeighborSet x)).induce
      ((fun y ↦ c (f y)) ⁻¹' {a})).Hom ((D.induce (D.outNeighborSet x.1)).induce (c ⁻¹' {a})) :=
    ⟨fun y ↦ ⟨f y.1, y.2⟩, fun hadj ↦ by
      have h0 := induce_adj.mp (induce_adj.mp (induce_adj.mp hadj))
      exact induce_adj.mpr (induce_adj.mpr h0)⟩
  exact φ.isAcyclic_of_codomain (hc a)

theorem Iso.isOutBounded_iff {D : Digraph V} {E : Digraph W} (φ : D.Iso E) {t : ℕ} :
    D.IsOutBounded t ↔ E.IsOutBounded t := by
  refine ⟨fun h w ↦ ?_, fun h v ↦ (φ.induceOutNeighborSet v).acyclicColorable_iff.mpr (h (φ v))⟩
  obtain ⟨v, rfl⟩ := φ.surjective w
  exact (φ.induceOutNeighborSet v).acyclicColorable_iff.mp (h v)

theorem isOutBounded_iff_forall_echromaticNumber_le {D : Digraph V} {t : ℕ} :
    D.IsOutBounded t ↔ ∀ v : V, (D.induce (D.outNeighborSet v)).echromaticNumber ≤ t :=
  forall_congr' fun _ ↦ echromaticNumber_le_iff_acyclicColorable.symm

theorem isOutBounded_iff_forall_chromaticNumber_le [Finite V] {D : Digraph V}
    (hD : D.IsLoopless) {t : ℕ} :
    D.IsOutBounded t ↔ ∀ v : V, (D.induce (D.outNeighborSet v)).chromaticNumber ≤ t :=
  forall_congr' fun _ ↦ (chromaticNumber_le_iff_acyclicColorable (hD.induce _)).symm

/-- A digraph `D` is `t`-in-bounded if every in-neighborhood `D.inNeighborSet v` induces a
`t`-acyclically colorable subdigraph. -/
def IsInBounded (D : Digraph V) (t : ℕ) : Prop :=
  ∀ v : V, (D.induce (D.inNeighborSet v)).AcyclicColorable t

lemma isInBounded_def (D : Digraph V) (t : ℕ) :
    D.IsInBounded t = ∀ v : V, (D.induce (D.inNeighborSet v)).AcyclicColorable t := rfl

@[grind =] theorem isInBounded_iff {D : Digraph V} {t : ℕ} :
    D.IsInBounded t ↔ ∀ v : V, (D.induce (D.inNeighborSet v)).AcyclicColorable t := .rfl

@[simp] theorem isOutBounded_reverse_iff {D : Digraph V} {t : ℕ} :
    D.reverse.IsOutBounded t ↔ D.IsInBounded t :=
  forall_congr' fun v ↦ by
    rw [outNeighborSet_reverse, ← reverse_induce, acyclicColorable_reverse_iff]

@[simp] theorem isInBounded_reverse_iff {D : Digraph V} {t : ℕ} :
    D.reverse.IsInBounded t ↔ D.IsOutBounded t :=
  forall_congr' fun v ↦ by
    rw [inNeighborSet_reverse, ← reverse_induce, acyclicColorable_reverse_iff]

theorem IsInBounded.mono {D : Digraph V} {t₁ t₂ : ℕ} (hle : t₁ ≤ t₂)
    (h : D.IsInBounded t₁) : D.IsInBounded t₂ := fun v ↦ (h v).mono hle

theorem IsInBounded.induce {D : Digraph V} {t : ℕ} (h : D.IsInBounded t) (S : Set V) :
    (D.induce S).IsInBounded t := by
  rw [← isOutBounded_reverse_iff, reverse_induce]
  exact (isOutBounded_reverse_iff.mpr h).induce S

theorem Iso.isInBounded_iff {D : Digraph V} {E : Digraph W} (φ : D.Iso E) {t : ℕ} :
    D.IsInBounded t ↔ E.IsInBounded t := by
  rw [← isOutBounded_reverse_iff, ← isOutBounded_reverse_iff]
  exact φ.reverse.isOutBounded_iff

theorem isInBounded_iff_forall_echromaticNumber_le {D : Digraph V} {t : ℕ} :
    D.IsInBounded t ↔ ∀ v : V, (D.induce (D.inNeighborSet v)).echromaticNumber ≤ t :=
  forall_congr' fun _ ↦ echromaticNumber_le_iff_acyclicColorable.symm

theorem isInBounded_iff_forall_chromaticNumber_le [Finite V] {D : Digraph V}
    (hD : D.IsLoopless) {t : ℕ} :
    D.IsInBounded t ↔ ∀ v : V, (D.induce (D.inNeighborSet v)).chromaticNumber ≤ t :=
  forall_congr' fun _ ↦ (chromaticNumber_le_iff_acyclicColorable (hD.induce _)).symm

/-- A digraph `D` is `t`-arc-bounded if for every arc `D.Adj u v`, the cyclic-triangle neighborhood
`D.arcNeighborSet u v` induces a `t`-acyclically colorable subdigraph. -/
def IsArcBounded (D : Digraph V) (t : ℕ) : Prop :=
  ∀ ⦃u v : V⦄, D.Adj u v → (D.induce (D.arcNeighborSet u v)).AcyclicColorable t

lemma isArcBounded_def (D : Digraph V) (t : ℕ) :
    D.IsArcBounded t =
      ∀ ⦃u v : V⦄, D.Adj u v → (D.induce (D.arcNeighborSet u v)).AcyclicColorable t :=
  rfl

@[grind =] theorem isArcBounded_iff {D : Digraph V} {t : ℕ} :
    D.IsArcBounded t ↔
      ∀ ⦃u v : V⦄, D.Adj u v → (D.induce (D.arcNeighborSet u v)).AcyclicColorable t :=
  .rfl

@[simp] theorem isArcBounded_reverse_iff {D : Digraph V} {t : ℕ} :
    D.reverse.IsArcBounded t ↔ D.IsArcBounded t := by
  refine ⟨fun h u v huv ↦ ?_, fun h u v huv ↦ ?_⟩
  · have h' := h (u := v) (v := u) ((reverse_adj D v u).mpr huv)
    rwa [arcNeighborSet_reverse, ← reverse_induce, acyclicColorable_reverse_iff] at h'
  · have h' := h ((reverse_adj D u v).mp huv)
    rw [arcNeighborSet_reverse, ← reverse_induce, acyclicColorable_reverse_iff]
    exact h'

theorem IsArcBounded.mono {D : Digraph V} {t₁ t₂ : ℕ} (hle : t₁ ≤ t₂)
    (h : D.IsArcBounded t₁) : D.IsArcBounded t₂ := fun _ _ huv ↦ (h huv).mono hle

theorem IsArcBounded.induce {D : Digraph V} {t : ℕ} (h : D.IsArcBounded t) (S : Set V) :
    (D.induce S).IsArcBounded t := by
  intro x y hxy
  obtain ⟨c, hc⟩ := h (induce_adj.mp hxy)
  let f : ((D.induce S).arcNeighborSet x y) → (D.arcNeighborSet x.1 y.1) := fun z ↦
    ⟨z.1.1, induce_adj.mp (mem_arcNeighborSet_iff.mp z.2).1,
      induce_adj.mp (mem_arcNeighborSet_iff.mp z.2).2⟩
  refine ⟨fun z ↦ c (f z), fun a ↦ ?_⟩
  let φ : (((D.induce S).induce ((D.induce S).arcNeighborSet x y)).induce
      ((fun z ↦ c (f z)) ⁻¹' {a})).Hom
      ((D.induce (D.arcNeighborSet x.1 y.1)).induce (c ⁻¹' {a})) :=
    ⟨fun z ↦ ⟨f z.1, z.2⟩, fun hadj ↦ by
      have h0 := induce_adj.mp (induce_adj.mp (induce_adj.mp hadj))
      exact induce_adj.mpr (induce_adj.mpr h0)⟩
  exact φ.isAcyclic_of_codomain (hc a)

theorem Iso.isArcBounded_iff {D : Digraph V} {E : Digraph W} (φ : D.Iso E) {t : ℕ} :
    D.IsArcBounded t ↔ E.IsArcBounded t := by
  refine ⟨fun h x y hxy ↦ ?_, fun h u v huv ↦ ?_⟩
  · obtain ⟨u, rfl⟩ := φ.surjective x
    obtain ⟨v, rfl⟩ := φ.surjective y
    exact (φ.induce (φ.image_arcNeighborSet u v)).acyclicColorable_iff.mp
      (h (φ.map_rel_iff.mp hxy))
  · exact (φ.induce (φ.image_arcNeighborSet u v)).acyclicColorable_iff.mpr
      (h (φ.map_rel_iff.mpr huv))

theorem IsOutBounded.isArcBounded {D : Digraph V} {t : ℕ} (h : D.IsOutBounded t) :
    D.IsArcBounded t := by
  intro u v _
  obtain ⟨c, hc⟩ := h v
  let f : D.arcNeighborSet u v → D.outNeighborSet v :=
    fun z ↦ ⟨z.1, (mem_arcNeighborSet_iff.mp z.2).1⟩
  refine ⟨fun z ↦ c (f z), fun a ↦ ?_⟩
  let φ : ((D.induce (D.arcNeighborSet u v)).induce ((fun z ↦ c (f z)) ⁻¹' {a})).Hom
      ((D.induce (D.outNeighborSet v)).induce (c ⁻¹' {a})) :=
    ⟨fun z ↦ ⟨f z.1, z.2⟩, fun hadj ↦ by
      have h0 := induce_adj.mp (induce_adj.mp hadj)
      exact induce_adj.mpr (induce_adj.mpr h0)⟩
  exact φ.isAcyclic_of_codomain (hc a)

theorem IsInBounded.isArcBounded {D : Digraph V} {t : ℕ} (h : D.IsInBounded t) :
    D.IsArcBounded t :=
  isArcBounded_reverse_iff.mp (isOutBounded_reverse_iff.mpr h).isArcBounded

theorem isArcBounded_iff_forall_echromaticNumber_le {D : Digraph V} {t : ℕ} :
    D.IsArcBounded t ↔
      ∀ ⦃u v : V⦄, D.Adj u v → (D.induce (D.arcNeighborSet u v)).echromaticNumber ≤ t :=
  forall₂_congr fun _ _ ↦ imp_congr_right fun _ ↦ echromaticNumber_le_iff_acyclicColorable.symm

theorem isArcBounded_iff_forall_chromaticNumber_le [Finite V] {D : Digraph V}
    (hD : D.IsLoopless) {t : ℕ} :
    D.IsArcBounded t ↔
      ∀ ⦃u v : V⦄, D.Adj u v → (D.induce (D.arcNeighborSet u v)).chromaticNumber ≤ t :=
  forall₂_congr fun _ _ ↦ imp_congr_right fun _ ↦
    (chromaticNumber_le_iff_acyclicColorable (hD.induce _)).symm

/-- **Finite SCC chromatic reduction**: for a finite loopless digraph `D`, if every strongly
connected component induces a subdigraph of chromatic number at most `k`, then
`D.chromaticNumber ≤ k`. -/
theorem chromaticNumber_le_of_forall_scc [Finite V] {D : Digraph V} (hD : D.IsLoopless) {k : ℕ}
    (h : ∀ C : D.SCC, (D.induce C.carrier).chromaticNumber ≤ k) : D.chromaticNumber ≤ k :=
  (chromaticNumber_le_iff_acyclicColorable hD).mpr (acyclicColorable_iff_forall_scc.mpr fun C ↦
    (chromaticNumber_le_iff_acyclicColorable (hD.induce C.carrier)).mp (h C))

end LocalBoundedness

/-! ### 3. Source Insertion and Out-Domination Chromatic Bounds -/

section DominationBounds
variable {V : Type*}

/-- **Source-insertion lemma**: in a tournament `D`, if `1 ≤ k`, `S ⊆ D.outNeighborSet v`, and
`D.induce S` is `k`-acyclically colorable, then `D.induce (insert v S)` is also `k`-acyclically
colorable. -/
theorem IsTournament.acyclicColorable_insert_source {D : Digraph V} (hD : D.IsTournament)
    {k : ℕ} (hk : 1 ≤ k) {v : V} {S : Set V} (hS : S ⊆ D.outNeighborSet v)
    (hcol : (D.induce S).AcyclicColorable k) :
    (D.induce (insert v S)).AcyclicColorable k := by
  classical
  obtain ⟨c, hc⟩ := hcol
  let c' : ↥(insert v S) → Fin k := fun x ↦
    if hx : x.1 = v then ⟨0, hk⟩ else c ⟨x.1, x.2.resolve_left hx⟩
  refine ⟨c', fun a z hz ↦ ?_⟩
  have hno_in : ∀ y : V, y ∈ insert v S → ¬ D.Adj y v := fun y hy hadj ↦ by
    rcases hy with hy_eq | hyS
    · exact hD.isLoopless.not_adj_self v (hy_eq ▸ hadj)
    · exact hD.isOriented.not_adj_symm (hS hyS) hadj
  have hnot_v : ∀ {x y : c' ⁻¹' {a}},
      ((D.induce (insert v S)).induce (c' ⁻¹' {a})).Adj x y → y.1.1 ≠ v := by
    intro x y hxy hy_eq
    have hadj : D.Adj x.1.1 y.1.1 := induce_adj.mp (induce_adj.mp hxy)
    rw [hy_eq] at hadj
    exact hno_in _ x.1.2 hadj
  have hz_ne : z.1.1 ≠ v := by
    obtain ⟨w, -, hwz⟩ := TransGen.tail'_iff.mp hz; exact hnot_v hwz
  have hlift : ∀ {x y : c' ⁻¹' {a}},
      TransGen ((D.induce (insert v S)).induce (c' ⁻¹' {a})).Adj x y → x.1.1 ≠ v →
      ∃ (hxS : x.1.1 ∈ S) (hyS : y.1.1 ∈ S)
        (hxc : c ⟨x.1.1, hxS⟩ = a) (hyc : c ⟨y.1.1, hyS⟩ = a),
        TransGen ((D.induce S).induce (c ⁻¹' {a})).Adj
          ⟨⟨x.1.1, hxS⟩, hxc⟩ ⟨⟨y.1.1, hyS⟩, hyc⟩ := by
    intro x y hxy
    induction hxy with
    | @single y hxy =>
      intro hx_ne
      have hy_ne : y.1.1 ≠ v := hnot_v hxy
      have hxS : x.1.1 ∈ S := x.1.2.resolve_left hx_ne
      have hyS : y.1.1 ∈ S := y.1.2.resolve_left hy_ne
      have hxc : c ⟨x.1.1, hxS⟩ = a := by
        have hxa : c' x.1 = a := x.2; simpa [c', hx_ne] using hxa
      have hyc : c ⟨y.1.1, hyS⟩ = a := by
        have hya : c' y.1 = a := y.2; simpa [c', hy_ne] using hya
      have h0 : D.Adj x.1.1 y.1.1 := induce_adj.mp (induce_adj.mp hxy)
      exact ⟨hxS, hyS, hxc, hyc, .single (induce_adj.mpr (induce_adj.mpr h0))⟩
    | @tail w y _ hwy ih =>
      intro hx_ne
      obtain ⟨hxS, _, hxc, _, hpath⟩ := ih hx_ne
      have hy_ne : y.1.1 ≠ v := hnot_v hwy
      have hyS : y.1.1 ∈ S := y.1.2.resolve_left hy_ne
      have hyc : c ⟨y.1.1, hyS⟩ = a := by
        have hya : c' y.1 = a := y.2; simpa [c', hy_ne] using hya
      have h0 : D.Adj w.1.1 y.1.1 := induce_adj.mp (induce_adj.mp hwy)
      exact ⟨hxS, hyS, hxc, hyc, hpath.tail (induce_adj.mpr (induce_adj.mpr h0))⟩
  obtain ⟨hzS, _, hzc, _, hzz⟩ := hlift hz hz_ne
  exact hc a ⟨⟨z.1.1, hzS⟩, hzc⟩ hzz

/-- In a tournament `D`, if `1 ≤ t`, `D.IsOutBounded t`, and `X : Finset V` is a dominating set,
then `D` is `(t * X.card)`-acyclically colorable. -/
theorem IsTournament.acyclicColorable_mul_of_isDominatingSet {D : Digraph V} (hD : D.IsTournament)
    {t : ℕ} (ht : 1 ≤ t) (hb : D.IsOutBounded t) {X : Finset V}
    (hX : PaperLib.Digraph.IsDominatingSet D (X : Set V)) : D.AcyclicColorable (t * X.card) := by
  classical
  have hcol_ins : ∀ x : X,
      (D.induce (insert x.1 (D.outNeighborSet x.1))).AcyclicColorable t :=
    fun x ↦ hD.acyclicColorable_insert_source ht Set.Subset.rfl (hb x.1)
  let col : ∀ x : X, ↥(insert x.1 (D.outNeighborSet x.1)) → Fin t :=
    fun x ↦ (hcol_ins x).choose
  have hcol : ∀ x : X,
      (D.induce (insert x.1 (D.outNeighborSet x.1))).IsAcyclicColoring (col x) :=
    fun x ↦ (hcol_ins x).choose_spec
  have hassign : ∀ v : V, ∃ x : X, v ∈ insert x.1 (D.outNeighborSet x.1) := fun v ↦ by
    by_cases hv : v ∈ X
    · exact ⟨⟨v, hv⟩, Set.mem_insert v _⟩
    · obtain ⟨u, hu, huv⟩ := hX v hv; exact ⟨⟨u, hu⟩, .inr huv⟩
  let dom : V → X := fun v ↦ (hassign v).choose
  have hdom : ∀ v : V, v ∈ insert (dom v).1 (D.outNeighborSet (dom v).1) :=
    fun v ↦ (hassign v).choose_spec
  let e : X ≃ Fin X.card := (Fintype.equivFin X).trans (finCongr (Fintype.card_coe X))
  let c : V → Fin (t * X.card) := fun v ↦
    finProdFinEquiv (col (dom v) ⟨v, hdom v⟩, e (dom v))
  refine ⟨c, fun a z hz ↦ ?_⟩
  let p := finProdFinEquiv.symm a
  let x₀ : X := e.symm p.2
  have hc_eq : ∀ {y : V}, c y = a → dom y = x₀ ∧
      ∃ hy : y ∈ insert x₀.1 (D.outNeighborSet x₀.1), col x₀ ⟨y, hy⟩ = p.1 := by
    intro y hy
    have hp : (col (dom y) ⟨y, hdom y⟩, e (dom y)) = p :=
      finProdFinEquiv.injective (hy.trans (finProdFinEquiv.apply_symm_apply a).symm)
    have hdom_eq : dom y = x₀ :=
      e.injective ((Prod.ext_iff.mp hp).2.trans (e.apply_symm_apply p.2).symm)
    have hcongr : ∀ x' : X, x' = x₀ → (hy' : y ∈ insert x'.1 (D.outNeighborSet x'.1)) →
        col x' ⟨y, hy'⟩ = p.1 →
        ∃ hy : y ∈ insert x₀.1 (D.outNeighborSet x₀.1), col x₀ ⟨y, hy⟩ = p.1 := by
      rintro _ rfl hy' h1; exact ⟨hy', h1⟩
    obtain ⟨hy', hcol'⟩ := hcongr (dom y) hdom_eq (hdom y) (Prod.ext_iff.mp hp).1
    exact ⟨hdom_eq, hy', hcol'⟩
  have hlift : ∀ {y w : c ⁻¹' {a}},
      TransGen (D.induce (c ⁻¹' {a})).Adj y w →
      ∃ (hy : y.1 ∈ insert x₀.1 (D.outNeighborSet x₀.1))
        (hw : w.1 ∈ insert x₀.1 (D.outNeighborSet x₀.1))
        (hyc : col x₀ ⟨y.1, hy⟩ = p.1) (hwc : col x₀ ⟨w.1, hw⟩ = p.1),
        TransGen ((D.induce (insert x₀.1 (D.outNeighborSet x₀.1))).induce
          (col x₀ ⁻¹' {p.1})).Adj ⟨⟨y.1, hy⟩, hyc⟩ ⟨⟨w.1, hw⟩, hwc⟩ := by
    intro y w hyw
    induction hyw with
    | @single w hyw =>
      obtain ⟨_, hy, hyc⟩ := hc_eq y.2; obtain ⟨_, hw, hwc⟩ := hc_eq w.2
      have h0 : D.Adj y.1 w.1 := induce_adj.mp hyw
      exact ⟨hy, hw, hyc, hwc, .single (induce_adj.mpr (induce_adj.mpr h0))⟩
    | @tail r w _ hrw ih =>
      obtain ⟨hy, _, hyc, _, hpath⟩ := ih; obtain ⟨_, hw, hwc⟩ := hc_eq w.2
      have h0 : D.Adj r.1 w.1 := induce_adj.mp hrw
      exact ⟨hy, hw, hyc, hwc, hpath.tail (induce_adj.mpr (induce_adj.mpr h0))⟩
  obtain ⟨hz_mem, _, hzc, _, hzz⟩ := hlift hz
  exact hcol x₀ p.1 ⟨⟨z.1, hz_mem⟩, hzc⟩ hzz

/-- **Out-domination chromatic bound**: for any finite tournament `D` and `1 ≤ t`, if
`D.IsOutBounded t`, then `D.chromaticNumber ≤ t * D.outDominationNumber`. -/
theorem IsTournament.chromaticNumber_le_mul_outDominationNumber [Finite V] {D : Digraph V}
    (hD : D.IsTournament) {t : ℕ} (ht : 1 ≤ t) (hb : D.IsOutBounded t) :
    D.chromaticNumber ≤ t * D.outDominationNumber := by
  obtain ⟨X, hX, hcard⟩ := D.exists_isDominatingSet_finset_card_eq_outDominationNumber
  rw [← hcard, hD.chromaticNumber_le_iff_acyclicColorable]
  exact hD.acyclicColorable_mul_of_isDominatingSet ht hb hX

/-- **Absorbing-number chromatic bound**: for any finite tournament `D` and `1 ≤ t`, if
`D.IsInBounded t`, then `D.chromaticNumber ≤ t * D.absorbingNumber`. -/
theorem IsTournament.chromaticNumber_le_mul_absorbingNumber [Finite V] {D : Digraph V}
    (hD : D.IsTournament) {t : ℕ} (ht : 1 ≤ t) (hb : D.IsInBounded t) :
    D.chromaticNumber ≤ t * D.absorbingNumber := by
  rw [← chromaticNumber_reverse, ← outDominationNumber_reverse]
  exact (isTournament_reverse_iff.mpr hD).chromaticNumber_le_mul_outDominationNumber ht
    (isOutBounded_reverse_iff.mpr hb)

end DominationBounds

/-! ### 4. Klingelhöfer–Newman Shortest-Path `5t` Lemma and Neighborhood Splitting -/

section KlingelhoeferNewman
variable {V : Type*}

private lemma isChain_take_append_drop {D : Digraph V} {L mid : List V} {v u : V} {k a b : ℕ}
    (hk : L.length = k + 1) (ha : a ≤ k) (hb : b ≤ k)
    (hL_chain : L.IsChain D.Adj) (hL_head : L.head? = some v) (hL_last : L.getLast? = some u)
    (hmid : ((L[a]'(by omega) :: mid) ++ [L[b]'(by omega)]).IsChain D.Adj) :
    let M := L.take (a + 1) ++ mid ++ L.drop b
    M.IsChain D.Adj ∧ M.head? = some v ∧ M.getLast? = some u ∧
      M.length = a + 1 + mid.length + (k + 1 - b) := by
  dsimp only
  have htake_ne : L.take (a + 1) ≠ [] := fun hnil ↦ by
    have hlen : (L.take (a + 1)).length = 0 := by simp [hnil]
    rw [List.length_take] at hlen; omega
  have hdrop_ne : L.drop b ≠ [] := fun hnil ↦ by
    have hlen : (L.drop b).length = 0 := by simp [hnil]
    rw [List.length_drop] at hlen; omega
  have htake_len : (L.take (a + 1)).length = a + 1 := by rw [List.length_take]; omega
  have htake_last : (L.take (a + 1)).getLast? = some (L[a]'(by omega)) := by
    rw [List.getLast?_eq_getElem?, htake_len, Nat.add_sub_cancel,
      List.getElem?_eq_getElem (by omega), List.getElem_take]
  have hdrop_head : (L.drop b).head? = some (L[b]'(by omega)) := by
    rw [List.head?_eq_getElem?, List.getElem?_drop,
      List.getElem?_eq_getElem (by omega)]; simp only [Nat.add_zero]
  have hmid_chain : (mid ++ L.drop b).IsChain D.Adj ∧
      ∀ x ∈ (L.take (a + 1)).getLast?, ∀ y ∈ (mid ++ L.drop b).head?, D.Adj x y := by
    cases mid with
    | nil =>
      simp only [List.nil_append] at hmid ⊢
      refine ⟨hL_chain.drop b, fun x hx y hy ↦ ?_⟩
      rw [htake_last] at hx; rw [hdrop_head] at hy
      cases hx; cases hy; exact (List.isChain_cons_cons.mp hmid).1
    | cons w₁ rest =>
      have h1 : D.Adj (L[a]'(by omega)) w₁ := (List.isChain_cons_cons.mp hmid).1
      have hrest_chain : ((w₁ :: rest) ++ [L[b]'(by omega)]).IsChain D.Adj :=
        (List.isChain_cons_cons.mp hmid).2
      have hconcat : ((w₁ :: rest) ++ L.drop b).IsChain D.Adj := by
        cases rest with
        | nil =>
          rw [List.singleton_append, List.isChain_cons]
          refine ⟨fun y hy ↦ ?_, hL_chain.drop b⟩
          rw [hdrop_head] at hy; cases hy; exact (List.isChain_cons_cons.mp hrest_chain).1
        | cons w₂ rest' =>
          have hsp := List.isChain_append.mp hrest_chain
          refine List.isChain_append.mpr ⟨hsp.1, hL_chain.drop b, fun z hz y hy ↦ ?_⟩
          rw [hdrop_head] at hy; cases hy
          exact hsp.2.2 z hz (L[b]'(by omega)) (by simp)
      refine ⟨hconcat, fun x hx y hy ↦ ?_⟩
      rw [htake_last] at hx
      simp only [List.cons_append, List.head?_cons, Option.mem_def, Option.some.injEq] at hy
      cases hx; rw [← hy]; exact h1
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [List.append_assoc]
    exact List.isChain_append.mpr ⟨hL_chain.take _, hmid_chain.1, hmid_chain.2⟩
  · rw [List.append_assoc, List.head?_append_of_ne_nil _ htake_ne]
    simpa [List.head?_take, htake_ne] using hL_head
  · rw [List.append_assoc, List.getLast?_append_of_ne_nil _ (by simp [hdrop_ne])]
    by_cases hmid_empty : mid = []
    · subst hmid_empty
      simp only [List.nil_append]
      rw [List.getLast?_drop, ite_eq_right_iff.mpr (fun h ↦ by omega)]; exact hL_last
    · rw [List.getLast?_append_of_ne_nil _ hdrop_ne, List.getLast?_drop,
        ite_eq_right_iff.mpr (fun h ↦ by omega)]
      exact hL_last
  · simp only [List.length_append, List.length_take, List.length_drop, hk]
    rw [Nat.min_eq_left (by omega)]

private lemma shortest_path_length_le_of_chain {D : Digraph V} {L mid : List V} {v u : V}
    {k a b : ℕ} (hk : L.length = k + 1) (ha : a ≤ k) (hb : b ≤ k)
    (hdist : D.edist v u = k) (hL_chain : L.IsChain D.Adj)
    (hL_head : L.head? = some v) (hL_last : L.getLast? = some u)
    (hmid : ((L[a]'(by omega) :: mid) ++ [L[b]'(by omega)]).IsChain D.Adj) :
    k ≤ a + mid.length + (k + 1 - b) := by
  obtain ⟨hM_chain, hM_head, hM_last, hM_len⟩ :=
    isChain_take_append_drop hk ha hb hL_chain hL_head hL_last hmid
  let q : TauCeti.ArrowWalk D.AdjHom v u :=
    (D.arrowWalkEquiv v u).symm ⟨_, hM_chain, hM_head, hM_last⟩
  have hqv : q.vertices = L.take (a + 1) ++ mid ++ L.drop b := vertices_arrowWalkEquiv_symm_apply _
  have hqlen : q.vertices.length = q.length + 1 :=
    @Quiver.Path.vertices_length V ⟨D.AdjHom⟩ v u q
  have hed : D.edist v u ≤ q.length := edist_le_length q
  rw [hdist, Nat.cast_le] at hed; rw [hqv, hM_len] at hqlen; omega

/-- In a `t`-arc-bounded tournament, the presence of an arc `D.Adj u v` together with a return
walk `ReflTransGen D.Adj v u` forces `1 ≤ t`. -/
theorem IsTournament.IsArcBounded.one_le_of_adj_of_reflTransGen {D : Digraph V}
    (hD : D.IsTournament) {t : ℕ} (hb : D.IsArcBounded t) {u v : V}
    (huv : D.Adj u v) (hvu : ReflTransGen D.Adj v u) : 1 ≤ t := by
  by_contra hlt
  have ht0 : t = 0 := by omega
  subst ht0
  have hnot_acyc : ¬ D.IsAcyclic := fun hacyc ↦ hacyc v (TransGen.tail' hvu huv)
  obtain ⟨_, a, b, w, -, -, -, -, hab, hbw, hwa⟩ :=
    not_not.mp ((hD.isAcyclic_iff_not_exists_isCyclicTriangle).not.mp hnot_acyc)
  have hcol0 : (D.induce (D.arcNeighborSet a b)).AcyclicColorable 0 := hb hab
  rw [acyclicColorable_zero_iff] at hcol0
  exact hcol0.false ⟨w, hbw, hwa⟩

private lemma transGen_induce_lift {V α β : Type*} {D : Digraph V} {S : Set V} {c : S → α}
    {T : Set V} {d : T → β} {a : α} {b : β} {z : c ⁻¹' {a}}
    (hz : TransGen ((D.induce S).induce (c ⁻¹' {a})).Adj z z)
    (hmem : ∀ {w : c ⁻¹' {a}},
      ReflTransGen ((D.induce S).induce (c ⁻¹' {a})).Adj z w →
      ReflTransGen ((D.induce S).induce (c ⁻¹' {a})).Adj w z →
      ∃ (hw : w.1.1 ∈ T), d ⟨w.1.1, hw⟩ = b) :
    ∃ (hzT : z.1.1 ∈ T) (hzd : d ⟨z.1.1, hzT⟩ = b),
      TransGen ((D.induce T).induce (d ⁻¹' {b})).Adj ⟨⟨z.1.1, hzT⟩, hzd⟩ ⟨⟨z.1.1, hzT⟩, hzd⟩ := by
  have haux : ∀ {x y : c ⁻¹' {a}},
      TransGen ((D.induce S).induce (c ⁻¹' {a})).Adj x y →
      ReflTransGen ((D.induce S).induce (c ⁻¹' {a})).Adj z x →
      ReflTransGen ((D.induce S).induce (c ⁻¹' {a})).Adj y z →
      ∃ (hxT : x.1.1 ∈ T) (hyT : y.1.1 ∈ T)
        (hxd : d ⟨x.1.1, hxT⟩ = b) (hyd : d ⟨y.1.1, hyT⟩ = b),
        TransGen ((D.induce T).induce (d ⁻¹' {b})).Adj
          ⟨⟨x.1.1, hxT⟩, hxd⟩ ⟨⟨y.1.1, hyT⟩, hyd⟩ := by
    intro x y hxy
    induction hxy with
    | @single y hxy =>
      intro hzx hyz
      obtain ⟨hxT, hxd⟩ := hmem hzx (.head hxy hyz)
      obtain ⟨hyT, hyd⟩ := hmem (hzx.tail hxy) hyz
      have h0 : D.Adj x.1.1 y.1.1 := induce_adj.mp (induce_adj.mp hxy)
      exact ⟨hxT, hyT, hxd, hyd, .single (induce_adj.mpr (induce_adj.mpr h0))⟩
    | @tail r y hxr hry ih =>
      intro hzx hyz
      obtain ⟨hxT, _, hxd, _, hpath⟩ := ih hzx (.head hry hyz)
      obtain ⟨hyT, hyd⟩ := hmem ((hzx.trans hxr.to_reflTransGen).tail hry) hyz
      have h0 : D.Adj r.1.1 y.1.1 := induce_adj.mp (induce_adj.mp hry)
      exact ⟨hxT, hyT, hxd, hyd, hpath.tail (induce_adj.mpr (induce_adj.mpr h0))⟩
  obtain ⟨hzT, _, hzd, _, hzz⟩ := haux hz .refl .refl
  exact ⟨hzT, hzd, hzz⟩

/-- **Klingelhöfer–Newman shortest-path `5t` lemma (`AcyclicColorable` form)**: in a
`t`-arc-bounded tournament `D`, if `D.Adj u v` and `ReflTransGen D.Adj v u` (which automatically
forces `1 ≤ t`), then `D.induce (D.betweenIn u v)` is `(5 * t)`-acyclically colorable (on
arbitrary, possibly infinite `V`). -/
theorem IsTournament.IsArcBounded.acyclicColorable_betweenIn_of_reflTransGen {D : Digraph V}
    (hD : D.IsTournament) {t : ℕ} (hb : D.IsArcBounded t) {u v : V}
    (huv : D.Adj u v) (hvu : ReflTransGen D.Adj v u) :
    (D.induce (D.betweenIn u v)).AcyclicColorable (5 * t) := by
  classical
  have hed_ne : D.edist v u ≠ ⊤ := edist_ne_top_iff_reflTransGen.mpr hvu
  let k : ℕ := (D.edist v u).toNat
  have hdist : D.edist v u = k := (ENat.natCast_toNat hed_ne).symm
  obtain ⟨p, -, hplen⟩ := exists_isPath_length_eq_of_edist_eq_coe hdist
  let L : List V := p.vertices
  have hL_len : L.length = k + 1 :=
    (@Quiver.Path.vertices_length V ⟨D.AdjHom⟩ v u p).trans (congrArg (· + 1) hplen)
  have hL_chain : L.IsChain D.Adj := D.isChain_vertices p
  have hL_ne : L ≠ [] := @Quiver.Path.vertices_ne_nil V ⟨D.AdjHom⟩ v u p
  have hL_head : L.head? = some v := @Quiver.Path.vertices_head? V ⟨D.AdjHom⟩ v u p
  have hL_last_opt : L.getLast? = some u := p.vertices_getLast?
  have hL_zero : L[0]'(by omega) = v := @Quiver.Path.getElem_vertices_zero V ⟨D.AdjHom⟩ v u p
  have hL_last : L[k]'(by omega) = u := by
    have hgl := @Quiver.Path.vertices_getLast V ⟨D.AdjHom⟩ v u p hL_ne
    rw [List.getLast_eq_getElem] at hgl
    have hgl' : L[p.length]'(by rw [hL_len, hplen]; omega) = u := by simpa [L] using hgl
    have hcongr : ∀ j (hj : j < L.length), j = k → L[j]'hj = u → L[k]'(by omega) = u := by
      rintro j hj rfl hval; exact hval
    exact hcongr p.length (by rw [hL_len, hplen]; omega) hplen hgl'
  have hk_pos : 1 ≤ k := by
    by_contra hlt
    have hk0 : k = 0 := by omega
    exact hD.isLoopless.not_adj_self u ((by simpa [hk0, hL_zero] using hL_last : v = u) ▸ huv)
  have hchain_step : ∀ {j : ℕ} (hj : j < k),
      D.Adj (L[j]'(by omega)) (L[j + 1]'(by omega)) := fun {j} hj ↦
    List.isChain_iff_getElem.mp hL_chain j (by omega)
  have hex_m : ∀ w : D.betweenIn u v, ∃ m : ℕ, ∃ hm : m ≤ k, D.Adj (L[m]'(by omega)) w.1 :=
    fun w ↦ ⟨k, le_rfl, hL_last.symm ▸ (mem_betweenIn_iff.mp w.2).1⟩
  let m : D.betweenIn u v → ℕ := fun w ↦ Nat.find (hex_m w)
  have hm_le : ∀ w : D.betweenIn u v, m w ≤ k := fun w ↦ (Nat.find_spec (hex_m w)).1
  have hm_lt : ∀ w : D.betweenIn u v, m w < L.length := fun w ↦ by
    have := hm_le w; omega
  have hm_adj : ∀ w : D.betweenIn u v, D.Adj (L[m w]'(hm_lt w)) w.1 :=
    fun w ↦ (Nat.find_spec (hex_m w)).2
  have hm_pos : ∀ w : D.betweenIn u v, 1 ≤ m w := fun w ↦ by
    by_contra hlt
    have hm0 : m w = 0 := by omega
    have hcongr : ∀ j (hj : j < L.length), j = 0 → D.Adj (L[j]'hj) w.1 → D.Adj v w.1 := by
      rintro j hj rfl hadj; simpa [hL_zero] using hadj
    exact hD.isOriented.not_adj_symm (hcongr (m w) (hm_lt w) hm0 (hm_adj w))
      (mem_betweenIn_iff.mp w.2).2
  let idx : D.betweenIn u v → ℕ := fun w ↦ m w - 1
  have hidx_lt : ∀ w : D.betweenIn u v, idx w < k := fun w ↦ by
    have h1 := hm_pos w; have h2 := hm_le w; dsimp [idx]; omega
  have hidx_len : ∀ w : D.betweenIn u v, idx w < L.length := fun w ↦ by
    have := hidx_lt w; omega
  have hidx_succ_len : ∀ w : D.betweenIn u v, idx w + 1 < L.length := fun w ↦ by
    have := hidx_lt w; omega
  have hidx_succ : ∀ w : D.betweenIn u v, idx w + 1 = m w := fun w ↦
    Nat.sub_add_cancel (hm_pos w)
  have hidx_adj_succ : ∀ w : D.betweenIn u v,
      D.Adj (L[idx w + 1]'(hidx_succ_len w)) w.1 := fun w ↦ by
    have hadj := hm_adj w; convert hadj using 2; exact hidx_succ w
  have hidx_adj_self : ∀ w : D.betweenIn u v,
      D.Adj w.1 (L[idx w]'(hidx_len w)) := fun w ↦ by
    have hnot : ¬ D.Adj (L[idx w]'(hidx_len w)) w.1 := fun hadj ↦ by
      have hle_m : m w ≤ idx w := Nat.find_min' (hex_m w) ⟨(hidx_lt w).le, hadj⟩
      have h1 := hm_pos w; dsimp [idx, m] at hle_m h1; omega
    have hne : w.1 ≠ L[idx w]'(hidx_len w) := fun heq ↦
      hD.isOriented.not_adj_symm (hchain_step (hidx_lt w)) (heq ▸ hidx_adj_succ w)
    exact (hD.adj_iff_not_adj hne).mpr hnot
  have htri_mem : ∀ w : D.betweenIn u v,
      w.1 ∈ D.arcNeighborSet (L[idx w]'(hidx_len w)) (L[idx w + 1]'(hidx_succ_len w)) := fun w ↦
    ⟨hidx_adj_succ w, hidx_adj_self w⟩
  have htri_col : ∀ j : ℕ, (hj : j < k) →
      (D.induce (D.arcNeighborSet (L[j]'(by omega)) (L[j + 1]'(by omega)))).AcyclicColorable t :=
    fun j hj ↦ hb (hchain_step hj)
  let col : ∀ j : ℕ, (hj : j < k) →
      D.arcNeighborSet (L[j]'(by omega)) (L[j + 1]'(by omega)) → Fin t :=
    fun j hj ↦ (htri_col j hj).choose
  have hcol : ∀ (j : ℕ) (hj : j < k),
      (D.induce (D.arcNeighborSet (L[j]'(by omega)) (L[j + 1]'(by omega)))).IsAcyclicColoring
        (col j hj) := fun j hj ↦ (htri_col j hj).choose_spec
  let c : D.betweenIn u v → Fin (5 * t) := fun w ↦
    (finProdFinEquiv (⟨idx w % 5, Nat.mod_lt _ (by decide)⟩,
      col (idx w) (hidx_lt w) ⟨w.1, htri_mem w⟩)).cast rfl
  have hidx_anti : ∀ {w₁ w₂ : D.betweenIn u v},
      c w₁ = c w₂ → D.Adj w₁.1 w₂.1 → idx w₂ ≤ idx w₁ := by
    intro w₁ w₂ hc_eq hw₁₂
    by_contra hlt
    have hmod : idx w₁ % 5 = idx w₂ % 5 :=
      congrArg Fin.val (Prod.ext_iff.mp (finProdFinEquiv.injective hc_eq)).1
    have hgt : idx w₁ < idx w₂ := lt_of_not_ge hlt
    have hgap : idx w₁ + 5 ≤ idx w₂ := by omega
    have h1 := hm_adj w₁
    have h2 := hidx_adj_self w₂
    have hchain_mid : ((L[m w₁]'(hm_lt w₁) :: [w₁.1, w₂.1]) ++
        [L[idx w₂]'(hidx_len w₂)]).IsChain D.Adj :=
      List.isChain_cons_cons.mpr ⟨h1, List.isChain_cons_cons.mpr ⟨hw₁₂,
        List.isChain_cons_cons.mpr ⟨h2, List.isChain_singleton _⟩⟩⟩
    have hlen := shortest_path_length_le_of_chain hL_len (hm_le w₁) (hidx_lt w₂).le
      hdist hL_chain hL_head hL_last_opt hchain_mid
    have hm1 : m w₁ = idx w₁ + 1 := (hidx_succ w₁).symm
    have hidx2 : idx w₂ ≤ k := (hidx_lt w₂).le
    simp only [List.length_cons, List.length_nil] at hlen; omega
  refine ⟨c, fun a z hz ↦ ?_⟩
  let j₀ : ℕ := idx z.1
  have hj₀_lt : j₀ < k := hidx_lt z.1
  have hj₀_len : j₀ < L.length := hidx_len z.1
  have hj₀_succ : j₀ + 1 < L.length := hidx_succ_len z.1
  have hcycle_const : ∀ {x y : c ⁻¹' {a}},
      ReflTransGen ((D.induce (D.betweenIn u v)).induce (c ⁻¹' {a})).Adj x y →
      idx y.1 ≤ idx x.1 := by
    intro x y hxy; induction hxy with
    | refl => exact le_rfl
    | @tail r s _ hrs ih =>
      exact (hidx_anti (r.2.trans s.2.symm) (induce_adj.mp (induce_adj.mp hrs))).trans ih
  let p_a := finProdFinEquiv.symm a
  have hmem_fiber : ∀ {w : c ⁻¹' {a}},
      ReflTransGen ((D.induce (D.betweenIn u v)).induce (c ⁻¹' {a})).Adj z w →
      ReflTransGen ((D.induce (D.betweenIn u v)).induce (c ⁻¹' {a})).Adj w z →
      ∃ (hw : w.1.1 ∈ D.arcNeighborSet (L[j₀]'hj₀_len) (L[j₀ + 1]'hj₀_succ)),
        col j₀ hj₀_lt ⟨w.1.1, hw⟩ = p_a.2 := by
    intro w hzw hwz
    have hw_j : idx w.1 = j₀ := le_antisymm (hcycle_const hzw) (hcycle_const hwz)
    have hwa : c w.1 = a := w.2
    have hp := congrArg finProdFinEquiv.symm hwa
    dsimp [c] at hp; rw [Equiv.symm_apply_apply] at hp
    have hcol_w : col (idx w.1) (hidx_lt w.1) ⟨w.1.1, htri_mem w.1⟩ = p_a.2 :=
      (Prod.ext_iff.mp hp).2
    have hcongr : ∀ j (hj : j < k) (hj1 : j < L.length) (hj2 : j + 1 < L.length)
        (hjeq : j = j₀) (hwm : w.1.1 ∈ D.arcNeighborSet (L[j]'hj1) (L[j + 1]'hj2)),
        col j hj ⟨w.1.1, hwm⟩ = p_a.2 →
        ∃ (hwm' : w.1.1 ∈ D.arcNeighborSet (L[j₀]'hj₀_len) (L[j₀ + 1]'hj₀_succ)),
          col j₀ hj₀_lt ⟨w.1.1, hwm'⟩ = p_a.2 := by
      rintro j hj hj1 hj2 rfl hwm hval; exact ⟨hwm, hval⟩
    exact hcongr (idx w.1) (hidx_lt w.1) (hidx_len w.1) (hidx_succ_len w.1)
      hw_j (htri_mem w.1) hcol_w
  obtain ⟨hz_mem, hz_col, hzz⟩ := transGen_induce_lift hz hmem_fiber
  exact hcol j₀ hj₀_lt p_a.2 ⟨⟨z.1.1, hz_mem⟩, hz_col⟩ hzz

/-- **Klingelhöfer–Newman shortest-path `5t` lemma (`chromaticNumber` form)**: in a
`t`-arc-bounded tournament `D`, if `D.Adj u v` and `ReflTransGen D.Adj v u`, then
`(D.induce (D.betweenIn u v)).chromaticNumber ≤ 5 * t`. -/
theorem IsTournament.IsArcBounded.chromaticNumber_induce_betweenIn_le_of_reflTransGen
    {D : Digraph V} (hD : D.IsTournament) {t : ℕ} (hb : D.IsArcBounded t) {u v : V}
    (huv : D.Adj u v) (hvu : ReflTransGen D.Adj v u) :
    (D.induce (D.betweenIn u v)).chromaticNumber ≤ 5 * t :=
  ENat.toNat_le_of_le_natCast
    (IsTournament.IsArcBounded.acyclicColorable_betweenIn_of_reflTransGen
      hD hb huv hvu).echromaticNumber_le

/-- Specialization of the Klingelhöfer–Newman `5t` lemma to strongly connected tournaments
(`AcyclicColorable` form). -/
theorem IsTournament.IsArcBounded.acyclicColorable_betweenIn_of_isStronglyConnected {D : Digraph V}
    (hD : D.IsTournament) {t : ℕ} (hb : D.IsArcBounded t) (hsc : D.IsStronglyConnected)
    {u v : V} (huv : D.Adj u v) : (D.induce (D.betweenIn u v)).AcyclicColorable (5 * t) :=
  IsTournament.IsArcBounded.acyclicColorable_betweenIn_of_reflTransGen hD hb huv (hsc v u)

/-- Specialization of the Klingelhöfer–Newman `5t` lemma to strongly connected tournaments
(`chromaticNumber` form). -/
theorem IsTournament.IsArcBounded.chromaticNumber_induce_betweenIn_le_of_isStronglyConnected
    {D : Digraph V} (hD : D.IsTournament) {t : ℕ} (hb : D.IsArcBounded t)
    (hsc : D.IsStronglyConnected) {u v : V} (huv : D.Adj u v) :
    (D.induce (D.betweenIn u v)).chromaticNumber ≤ 5 * t :=
  IsTournament.IsArcBounded.chromaticNumber_induce_betweenIn_le_of_reflTransGen hD hb huv (hsc v u)

/-- **Neighborhood-splitting chromatic bound (`AcyclicColorable` form)**: for any tournament `D`
and vertex `v : V`, if `D.induce (D.outNeighborSet v)` is `k₁`-acyclically colorable and
`D.induce (D.inNeighborSet v)` is `k₂`-acyclically colorable, then `D` is
`(1 + k₁ + k₂)`-acyclically colorable. -/
theorem IsTournament.acyclicColorable_union_outNeighbor_inNeighbor {D : Digraph V}
    (hD : D.IsTournament) (v : V) {k₁ k₂ : ℕ}
    (h₁ : (D.induce (D.outNeighborSet v)).AcyclicColorable k₁)
    (h₂ : (D.induce (D.inNeighborSet v)).AcyclicColorable k₂) :
    D.AcyclicColorable (1 + k₁ + k₂) := by
  classical
  obtain ⟨c₁, hc₁⟩ := h₁; obtain ⟨c₂, hc₂⟩ := h₂
  let c : V → Fin (1 + k₁ + k₂) := fun w ↦
    if hwv : w = v then ⟨0, by omega⟩
    else if hvw : D.Adj v w then ⟨1 + (c₁ ⟨w, hvw⟩).1, by omega⟩
    else ⟨1 + k₁ + (c₂ ⟨w, (hD.adj_iff_not_adj hwv).mpr hvw⟩).1, by omega⟩
  refine ⟨c, fun a z hz ↦ ?_⟩
  rcases eq_or_ne z.1 v with hzv | hzne
  · obtain ⟨w, hzw, -⟩ := TransGen.head'_iff.mp hz
    have hcw : (c w.1).1 = (c z.1).1 := congrArg Fin.val (w.2.trans z.2.symm)
    simp only [c, hzv, ↓reduceDIte, Fin.val_mk] at hcw
    have hwv : w.1 = v := by
      by_contra hne
      by_cases hvw : D.Adj v w.1
      · simp only [hne, hvw, ↓reduceDIte, Fin.val_mk] at hcw; omega
      · simp only [hne, hvw, ↓reduceDIte, Fin.val_mk] at hcw; omega
    have hadj : D.Adj z.1 w.1 := induce_adj.mp hzw
    rw [hzv, hwv] at hadj
    exact hD.isLoopless.not_adj_self v hadj
  · have haux : ∀ {S : Set V} {α : Type} {d : S → α} {b : α},
        (D.induce S).IsAcyclicColoring d →
        (∀ w : c ⁻¹' {a}, ∃ hw : w.1 ∈ S, d ⟨w.1, hw⟩ = b) → False := by
      intro S α d b hd hmem
      have hlift_univ : ∀ {x y : c ⁻¹' {a}}, TransGen (D.induce (c ⁻¹' {a})).Adj x y →
          TransGen ((D.induce Set.univ).induce ((fun u : Set.univ ↦ c u.1) ⁻¹' {a})).Adj
            ⟨⟨x.1, trivial⟩, x.2⟩ ⟨⟨y.1, trivial⟩, y.2⟩ := by
        intro x y hxy; induction hxy with
        | @single y hxy =>
          have h0 : D.Adj x.1 y.1 := induce_adj.mp hxy
          exact .single (induce_adj.mpr (induce_adj.mpr h0))
        | @tail w y _ hwy ih =>
          have h0 : D.Adj w.1 y.1 := induce_adj.mp hwy
          exact ih.tail (induce_adj.mpr (induce_adj.mpr h0))
      obtain ⟨hzS, hzd, hzz⟩ := transGen_induce_lift (hlift_univ hz)
        (fun {w} _ _ ↦ hmem ⟨w.1.1, w.2⟩)
      exact hd b ⟨⟨z.1, hzS⟩, hzd⟩ hzz
    by_cases hvz : D.Adj v z.1
    · have hza : a.1 = 1 + (c₁ ⟨z.1, hvz⟩).1 := by
        have hcz : c z.1 = a := z.2
        simpa [c, hzne, hvz] using (congrArg Fin.val hcz).symm
      refine haux hc₁ (b := c₁ ⟨z.1, hvz⟩) fun w ↦ ?_
      have hwa : (c w.1).1 = a.1 := congrArg Fin.val w.2
      have hw_ne : w.1 ≠ v := fun hweq ↦ by
        simp only [c, hweq, ↓reduceDIte, Fin.val_mk] at hwa; omega
      have hvw : D.Adj v w.1 := by
        by_contra hnot
        simp only [c, hw_ne, ↓reduceDIte, hnot] at hwa
        have : (c₁ ⟨z.1, hvz⟩).1 < k₁ := (c₁ ⟨z.1, hvz⟩).isLt
        omega
      refine ⟨hvw, Fin.ext ?_⟩
      simp only [c, hw_ne, ↓reduceDIte, hvw] at hwa; omega
    · have hzv_in : D.Adj z.1 v := (hD.adj_iff_not_adj hzne).mpr hvz
      have hza : a.1 = 1 + k₁ + (c₂ ⟨z.1, hzv_in⟩).1 := by
        have hcz : c z.1 = a := z.2
        simpa [c, hzne, hvz] using (congrArg Fin.val hcz).symm
      refine haux hc₂ (b := c₂ ⟨z.1, hzv_in⟩) fun w ↦ ?_
      have hwa : (c w.1).1 = a.1 := congrArg Fin.val w.2
      have hw_ne : w.1 ≠ v := fun hweq ↦ by
        simp only [c, hweq, ↓reduceDIte, Fin.val_mk] at hwa; omega
      have hnvw : ¬ D.Adj v w.1 := fun hvw ↦ by
        simp only [c, hw_ne, ↓reduceDIte, hvw] at hwa
        have : (c₁ ⟨w.1, hvw⟩).1 < k₁ := (c₁ ⟨w.1, hvw⟩).isLt; omega
      refine ⟨(hD.adj_iff_not_adj hw_ne).mpr hnvw, Fin.ext ?_⟩
      simp only [c, hw_ne, ↓reduceDIte, hnvw] at hwa; omega

/-- **Neighborhood-splitting chromatic bound (`chromaticNumber` form)**: for any finite tournament
`D` and vertex `v : V`, `D.chromaticNumber` is at most the sum of `1` plus the chromatic numbers
of `D.outNeighborSet v` and `D.inNeighborSet v`. -/
theorem IsTournament.chromaticNumber_le_one_add_outNeighbor_add_inNeighbor [Finite V]
    {D : Digraph V} (hD : D.IsTournament) (v : V) :
    D.chromaticNumber ≤
      1 + (D.induce (D.outNeighborSet v)).chromaticNumber +
        (D.induce (D.inNeighborSet v)).chromaticNumber := by
  rw [hD.chromaticNumber_le_iff_acyclicColorable]
  exact hD.acyclicColorable_union_outNeighbor_inNeighbor v
    ((hD.induce _).chromaticNumber_le_iff_acyclicColorable.mp le_rfl)
    ((hD.induce _).chromaticNumber_le_iff_acyclicColorable.mp le_rfl)

end KlingelhoeferNewman

/-! ### 5. Nguyen–Scott–Seymour Out-Neighborhood Conjecture -/

section NguyenScottSeymour

/-- The **Nguyen–Scott–Seymour out-neighborhood conjecture** (2025): for every `c ≥ 1` and every
finite tournament `T` with `2 * c ≤ T.chromaticNumber`, some vertex `v` has out-neighborhood
chromatic number at least `c`. Distinct from the 2023 complete-pair conjecture
`Digraph.NguyenScottSeymourConjecture` in `PaperLib.Combinatorics.Digraph.ElZaharErdos`. -/
def NguyenScottSeymourOutNeighborhoodConjecture : Prop :=
  ∀ (c : ℕ), 1 ≤ c → ∀ {n : ℕ} (T : Digraph (Fin n)),
    T.IsTournament → 2 * c ≤ T.chromaticNumber →
      ∃ v : Fin n, c ≤ (T.induce (T.outNeighborSet v)).chromaticNumber

lemma nguyenScottSeymourOutNeighborhoodConjecture_def :
    NguyenScottSeymourOutNeighborhoodConjecture =
      (∀ (c : ℕ), 1 ≤ c → ∀ {n : ℕ} (T : Digraph (Fin n)),
        T.IsTournament → 2 * c ≤ T.chromaticNumber →
          ∃ v : Fin n, c ≤ (T.induce (T.outNeighborSet v)).chromaticNumber) := rfl

/-- Universe-polymorphic `Fintype` equivalence for
`NguyenScottSeymourOutNeighborhoodConjecture`. -/
theorem nguyenScottSeymourOutNeighborhoodConjecture_iff_fintype.{u} :
    NguyenScottSeymourOutNeighborhoodConjecture ↔
      ∀ (c : ℕ), 1 ≤ c → ∀ {V : Type u} [Fintype V] (T : Digraph V),
        T.IsTournament → 2 * c ≤ T.chromaticNumber →
          ∃ v : V, c ≤ (T.induce (T.outNeighborSet v)).chromaticNumber := by
  constructor
  · intro hNSS c hc V _ T hT hchi
    let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
    let E : Digraph (Fin (Fintype.card V)) := ⟨fun i j ↦ T.Adj (e.symm i) (e.symm j)⟩
    let φ : T.Iso E := ⟨e, fun {x y} ↦ by simp [E]⟩
    obtain ⟨w, hw⟩ := hNSS c hc E (φ.isTournament_iff.mp hT) (φ.chromaticNumber_eq ▸ hchi)
    refine ⟨e.symm w, ?_⟩
    have hrew : e (e.symm w) = w := e.apply_symm_apply w
    have hiso : (T.induce (T.outNeighborSet (e.symm w))).Iso
        (E.induce (E.outNeighborSet w)) := by
      have h' := φ.induceOutNeighborSet (e.symm w)
      change (T.induce (T.outNeighborSet (e.symm w))).Iso
        (E.induce (E.outNeighborSet (e (e.symm w)))) at h'
      rwa [hrew] at h'
    rw [hiso.chromaticNumber_eq]; exact hw
  · intro h c hc n T hT hchi
    let e : ULift.{u} (Fin n) ≃ Fin n := Equiv.ulift
    let E : Digraph (ULift.{u} (Fin n)) := ⟨fun i j ↦ T.Adj (e i) (e j)⟩
    let φ : E.Iso T := ⟨e, fun {_ _} ↦ Iff.rfl⟩
    obtain ⟨w, hw⟩ := h c hc E (φ.isTournament_iff.mpr hT) (φ.chromaticNumber_eq.symm ▸ hchi)
    refine ⟨e w, ?_⟩
    have hiso : (E.induce (E.outNeighborSet w)).Iso (T.induce (T.outNeighborSet (e w))) :=
      φ.induceOutNeighborSet w
    rwa [← hiso.chromaticNumber_eq]

/-- **Conditional linear bound under `NguyenScottSeymourOutNeighborhoodConjecture`**: every finite
`t`-out-bounded tournament satisfies `D.chromaticNumber ≤ 2 * t + 1`. -/
theorem IsTournament.chromaticNumber_le_of_nguyenScottSeymourOutNeighborhoodConjecture
    (hNSS : NguyenScottSeymourOutNeighborhoodConjecture) {V : Type*} [Finite V] {D : Digraph V}
    (hD : D.IsTournament) {t : ℕ} (hb : D.IsOutBounded t) :
    D.chromaticNumber ≤ 2 * t + 1 := by
  cases nonempty_fintype V
  by_contra hlt
  have hge : 2 * (t + 1) ≤ D.chromaticNumber := by omega
  obtain ⟨v, hv⟩ :=
    (nguyenScottSeymourOutNeighborhoodConjecture_iff_fintype.mp hNSS) (t + 1) (by omega) D hD hge
  have hle : (D.induce (D.outNeighborSet v)).chromaticNumber ≤ t :=
    (isOutBounded_iff_forall_chromaticNumber_le hD.isLoopless).mp hb v
  omega

/-- **Conditional `3t` linear bound under `NguyenScottSeymourOutNeighborhoodConjecture`**: when
`1 ≤ t`, every finite `t`-out-bounded tournament satisfies `D.chromaticNumber ≤ 3 * t`. -/
theorem IsTournament.chromaticNumber_le_three_mul_of_nguyenScottSeymourOutNeighborhoodConjecture
    (hNSS : NguyenScottSeymourOutNeighborhoodConjecture) {V : Type*} [Finite V] {D : Digraph V}
    (hD : D.IsTournament) {t : ℕ} (ht : 1 ≤ t) (hb : D.IsOutBounded t) :
    D.chromaticNumber ≤ 3 * t :=
  (hD.chromaticNumber_le_of_nguyenScottSeymourOutNeighborhoodConjecture hNSS hb).trans (by omega)

/-- **Unconditional `c = 1` base case of the Nguyen–Scott–Seymour out-neighborhood conjecture**:
any finite tournament with `2 ≤ D.chromaticNumber` possesses a vertex `v` whose out-neighborhood
has chromatic number at least `1`. -/
theorem IsTournament.exists_outNeighbor_one_le_chromaticNumber_of_two_le
    {V : Type*} [Finite V] {D : Digraph V} (hD : D.IsTournament)
    (hchi : 2 ≤ D.chromaticNumber) :
    ∃ v : V, 1 ≤ (D.induce (D.outNeighborSet v)).chromaticNumber := by
  by_contra hno; push Not at hno
  have h0 : ∀ v : V, (D.induce (D.outNeighborSet v)).AcyclicColorable 0 := fun v ↦
    ((hD.induce _).chromaticNumber_le_iff_acyclicColorable).mp (Nat.lt_one_iff.mp (hno v)).le
  have hsub : Subsingleton V := ⟨fun u v ↦ by
    by_contra huv
    rcases hD.adj_or_adj huv with hadj | hadj
    · exact ((acyclicColorable_zero_iff).mp (h0 u)).false ⟨v, hadj⟩
    · exact ((acyclicColorable_zero_iff).mp (h0 v)).false ⟨u, hadj⟩⟩
  have hacyc : D.IsAcyclic := fun v hv ↦ by
    obtain ⟨w, hvw, -⟩ := TransGen.head'_iff.mp hv
    exact hD.isLoopless.not_adj_self v (Subsingleton.elim v w ▸ hvw)
  have hle1 : D.chromaticNumber ≤ 1 :=
    hD.chromaticNumber_le_iff_acyclicColorable.mpr (acyclicColorable_one_iff.mpr hacyc)
  omega

end NguyenScottSeymour

/-! ### 6. Positive and Sharpness Witnesses -/

section Witnesses

/-- Sharpness witness on `Fin 1`: `ofLinearOrder` is a `0`-out-bounded and `0`-arc-bounded
tournament with `outDominationNumber = 1` and `chromaticNumber = 1`, showing `1 ≤ t` cannot be
omitted in `IsTournament.chromaticNumber_le_mul_outDominationNumber`. -/
theorem exists_fin_one_isOutBounded_zero_sharpness :
    ∃ T : Digraph (Fin 1), T.IsTournament ∧ T.IsOutBounded 0 ∧ T.IsArcBounded 0 ∧
      T.outDominationNumber = 1 ∧ T.chromaticNumber = 1 ∧
      ¬ T.chromaticNumber ≤ 0 * T.outDominationNumber := by
  let T : Digraph (Fin 1) := ofLinearOrder inferInstance
  have hT : T.IsTournament := isTournament_ofLinearOrder _
  have hout0 : T.IsOutBounded 0 := fun v ↦ acyclicColorable_zero_iff.mpr
    ⟨fun ⟨w, hw⟩ ↦ hT.isLoopless.not_adj_self v (Subsingleton.elim v w ▸ hw)⟩
  have hdom : T.outDominationNumber = 1 :=
    hT.outDominationNumber_eq_one_of_isTrans (isTrans_ofLinearOrder _)
  have hchi : T.chromaticNumber = 1 :=
    hT.chromaticNumber_eq_one_of_isTrans (isTrans_ofLinearOrder _)
  exact ⟨T, hT, hout0, hout0.isArcBounded, hdom, hchi, by omega⟩

/-- Sharpness witness on transitive `Fin 3`: `T := ofLinearOrder` is `0`-arc-bounded with
`T.Adj 0 2` and `¬ ReflTransGen T.Adj 2 0`, yet `(T.induce (T.betweenIn 0 2)).chromaticNumber = 1`,
showing neither `1 ≤ t` (when `ReflTransGen` is absent) nor `ReflTransGen T.Adj v u` (at `t = 0`)
can be omitted in the `5t` betweenness bound. -/
theorem exists_fin_three_transitive_betweenIn_sharpness :
    ∃ T : Digraph (Fin 3), T.IsTournament ∧ T.IsOutBounded 1 ∧ T.IsArcBounded 0 ∧
      T.outDominationNumber = 1 ∧ T.absorbingNumber = 1 ∧
      T.Adj 0 2 ∧ ¬ ReflTransGen T.Adj 2 0 ∧
      (T.induce (T.betweenIn 0 2)).chromaticNumber = 1 ∧
      ¬ (T.induce (T.betweenIn 0 2)).AcyclicColorable (5 * 0) := by
  let T : Digraph (Fin 3) := ofLinearOrder inferInstance
  have hT : T.IsTournament := isTournament_ofLinearOrder _
  have htrans : IsTrans (Fin 3) T.Adj := isTrans_ofLinearOrder _
  have hacyc : T.IsAcyclic := hT.isTrans_iff_isAcyclic.mp htrans
  have hout1 : T.IsOutBounded 1 := fun _ ↦ acyclicColorable_one_iff.mpr (hacyc.induce _)
  have harc0 : T.IsArcBounded 0 := fun u v huv ↦ acyclicColorable_zero_iff.mpr
    ⟨fun ⟨w, hvw, hwu⟩ ↦ hT.isOriented.not_adj_symm (htrans.trans u v w huv hvw) hwu⟩
  have hdom_in : T.absorbingNumber = 1 := by
    rw [← outDominationNumber_reverse]
    exact (isTournament_reverse_iff.mpr hT).outDominationNumber_eq_one_of_isTrans
      ⟨fun a b c hab hbc ↦ htrans.trans c b a hbc hab⟩
  have hn20 : ¬ ReflTransGen T.Adj 2 0 := fun h ↦ by
    have hmono : ∀ a b : Fin 3, ReflTransGen T.Adj a b → a ≤ b := fun a b hab ↦ by
      induction hab with
      | refl => exact le_rfl
      | tail _ hxy ih => exact ih.trans (le_of_lt (by simpa [T] using hxy))
    have hge : (2 : Fin 3) ≤ 0 := hmono 2 0 h
    revert hge; decide
  have hne_bet : Nonempty (T.betweenIn 0 2) := ⟨⟨1, show T.Adj 0 1 by simp [T],
    show T.Adj 1 2 by simp [T]⟩⟩
  have hn0_bet : ¬ (T.induce (T.betweenIn 0 2)).AcyclicColorable (5 * 0) := by
    rw [Nat.mul_zero, acyclicColorable_zero_iff]; exact not_isEmpty_of_nonempty _
  exact ⟨T, hT, hout1, harc0, hT.outDominationNumber_eq_one_of_isTrans htrans, hdom_in,
    by simp [T], hn20, (hacyc.induce _).chromaticNumber_eq_one, hn0_bet⟩

/-- Positive witness on `cycTournamentFinThree`: `outDominationNumber = 2`,
`absorbingNumber = 2`, `IsOutBounded 1`, `IsInBounded 1`, `IsArcBounded 1`,
`chromaticNumber = 2`, and `0` witnesses the `c = 1` Nguyen–Scott–Seymour bound. -/
theorem cycTournamentFinThree_domination_and_boundedness :
    cycTournamentFinThree.outDominationNumber = 2 ∧
      cycTournamentFinThree.absorbingNumber = 2 ∧
      cycTournamentFinThree.IsOutBounded 1 ∧
      cycTournamentFinThree.IsInBounded 1 ∧
      cycTournamentFinThree.IsArcBounded 1 ∧
      cycTournamentFinThree.chromaticNumber = 2 ∧
      1 ≤ (cycTournamentFinThree.induce
        (cycTournamentFinThree.outNeighborSet 0)).chromaticNumber := by
  classical
  have hout1 : cycTournamentFinThree.IsOutBounded 1 := fun v ↦
    acyclicColorable_one_iff.mpr fun ⟨x, hx⟩ hxx ↦ by
      obtain ⟨⟨y, hy⟩, hxy, -⟩ := TransGen.head'_iff.mp hxx
      have hadj : cycTournamentFinThree.Adj x y := induce_adj.mp hxy
      simp only [mem_outNeighborSet_iff, cycTournamentFinThree_adj] at hx hy hadj
      fin_cases v <;> fin_cases x <;> fin_cases y <;> simp_all
  have hin1 : cycTournamentFinThree.IsInBounded 1 := fun v ↦
    acyclicColorable_one_iff.mpr fun ⟨x, hx⟩ hxx ↦ by
      obtain ⟨⟨y, hy⟩, hxy, -⟩ := TransGen.head'_iff.mp hxx
      have hadj : cycTournamentFinThree.Adj x y := induce_adj.mp hxy
      simp only [mem_inNeighborSet_iff, cycTournamentFinThree_adj] at hx hy hadj
      fin_cases v <;> fin_cases x <;> fin_cases y <;> simp_all
  have hout_dom : cycTournamentFinThree.outDominationNumber = 2 := by
    rw [outDominationNumber_eq_dominationNumber,
      PaperLib.Digraph.dominationNumber_cycTournamentFinThree]
  have hrev_iso : cycTournamentFinThree.reverse.Iso cycTournamentFinThree :=
    { toFun := fun x ↦ -x, invFun := fun x ↦ -x,
      left_inv := fun x ↦ by fin_cases x <;> decide,
      right_inv := fun x ↦ by fin_cases x <;> decide,
      map_rel_iff' := by
        intro u v; simp only [Equiv.coe_fn_mk, reverse_adj, cycTournamentFinThree_adj]
        fin_cases u <;> fin_cases v <;> decide }
  have hin_dom : cycTournamentFinThree.absorbingNumber = 2 := by
    rw [← outDominationNumber_reverse, hrev_iso.outDominationNumber_eq, hout_dom]
  have hne0 : Nonempty (cycTournamentFinThree.outNeighborSet 0) :=
    ⟨⟨1, mem_outNeighborSet_iff.mpr (by decide)⟩⟩
  have hchi0 :
      (cycTournamentFinThree.induce (cycTournamentFinThree.outNeighborSet 0)).chromaticNumber = 1 :=
    (acyclicColorable_one_iff.mp (hout1 0)).chromaticNumber_eq_one
  exact ⟨hout_dom, hin_dom, hout1, hin1, hout1.isArcBounded,
    chromaticNumber_cycTournamentFinThree, by omega⟩

end Witnesses

end Digraph
