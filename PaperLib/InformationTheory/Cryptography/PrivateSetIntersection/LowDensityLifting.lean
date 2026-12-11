module

public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import CslibFrontier.Probability.StatisticalDistance
public import CslibFrontier.Probability.PMF.Uniform

/-!
# Low-density lifting of separated fuzzy PSI

Fuzzy private set intersection (fuzzy PSI) lets a receiver holding `y` learn whether `y` lies in
some closed `δ`-ball around a sender center, `[∃ i, d y (X i) ≤ δ]`. Efficient protocols such as
structure-aware PSI with spatial hashing [GarimellaRS2022] and the fuzzy PSI constructions of
[vanBaarsenP2024] assume the sender's centers are `2δ`-separated, i.e. the `δ`-balls are pairwise
disjoint. Singh, Jia and Kate (*Fuzzy PSI for Real-World Datasets*, IACR ePrint 2026/441) remove
this assumption for `ρ`-low-density inputs, in which every center is `2δ`-close to at most `ρ`
others. This module formalizes that lifting over an arbitrary symmetric distance
`d : SymmDist α` under standard Lean axioms.

1. **Non-disjointness counterexamples.** Failure Mode A
   (`nonDisjoint_cellCollision_falseNegative`): with `δ = 1`, `w = 3` the centers `0, 1` share
   grid cell `0`, and no one-per-cell spatial-hashing protocol correct on all `2δ`-separated inputs
   is correct on `{0, 1}`. Failure Mode B (`nonDisjoint_multiplicity_leakage_eq_one`): `[0, 1]` and
   `[0, 10]` have the same ideal fuzzy intersection with `Y = {0}`, yet any multiplicity-revealing
   receiver view distinguishes them with advantage `1`. Both are packaged in
   `nonDisjoint_breaks_separated_fpsi`.
2. **Low density and greedy coloring.** The `2δ`-conflict graph `conflictGraph d δ X`,
   `IsLowDensity d δ ρ X`, the computable greedy coloring `lowDensityColoring` into `Fin (ρ + 1)`
   with `2δ`-separated classes (`exists_separated_coloring_of_lowDensity`), and optimality of
   `ρ + 1` colors (`chromatic_lower_bound_clique`).
3. **The `ρ`-lifting compiler.** A base protocol `SharedSepFPSI` for separated inputs with
   secret-shared output is run once per color class, each class padded to a public size `cap` with
   separated out-of-range dummies (`padClass`), and the `ρ + 1` shared match bits are combined by
   an oblivious OR (`SharedSepFPSI.liftOut`). All guarantees concern the single execution
   distribution `liftExec` built from the independent product `pmfPi`.
4. **Non-vacuity.** The ideal secret-shared base `idealShared` is perfectly correct and private,
   and `witness_sjk26_overlap_rho2` instantiates everything on `X = [0, 1, 2, 10]`.

## Main definitions

* `SymmDist`, `conflictGraph`, `IsLowDensity`, `IsSeparated`, `IsSeparatedColoring`.
* `mex`, `greedyColorNat`, `greedyColoring`, `lowDensityColoring`: computable greedy coloring.
* `fuzzyBit`, `fuzzyInter`, `matchCount`, `gridCell`, `IsSoundCellEncoder`, `IsCorrectOn`.
* `pmfPi`: independent product of finitely many PMFs.
* `SharedSepFPSI` with `Correct`, `SenderPrivate`, `ReceiverPrivate`, `liftOut`,
  `liftReceiverView`, `liftSenderView`; `classIdx`, `padClass`, `liftExec`, `liftSeparatedFPSI`,
  `idealShared`.

## Main results

* `nonDisjoint_cellCollision_falseNegative`, `nonDisjoint_multiplicity_leakage_eq_one`,
  `nonDisjoint_breaks_separated_fpsi`: the two failure modes of non-disjoint balls.
* `greedyColorNat_ne_of_adj`, `greedyColorNat_le_degree`: properness and the degree bound.
* `exists_separated_coloring_of_lowDensity`, `colorable_of_lowDensity`,
  `chromatic_lower_bound_clique`: `ρ + 1` separated classes suffice and can be necessary.
* `dist_pmfPi_le`, `pmfPi_toOuterMeasure_exists_le`: hybrid argument and union bound.
* `liftSeparatedFPSI_correct` (false positives `≤ (ρ + 1) * εfp`, false negatives `≤ εfn`),
  `liftSeparatedFPSI_liftOut_iff` (exact output over a perfect base),
  `liftSeparatedFPSI_sender_private` (`≤ (ρ + 1) * ε`, simulator sees only `y` and the output
  bit), `liftSeparatedFPSI_receiver_private` (`≤ (ρ + 1) * ε`), and
  `liftExec_receiverView_dist_le` (no multiplicity or class-size leakage).
* `witness_sjk26_overlap_rho2`: concrete non-vacuity witness with `δ = 1`, `ρ = 2`.

## Implementation notes

* Distances are `ℕ`-valued and only symmetry is assumed, so `conflictGraph` is a `SimpleGraph`.
* `greedyColoring` truncates colors with `min · ρ` so that it is total and computable without a
  degree proof; `greedyColoring_val` shows no truncation occurs under maximum degree `≤ ρ`.
* Base sender privacy is stated jointly with the reconstructed output bit, so the lifted
  simulator needs only the OR of the ideal per-class bits, which
  `decide_exists_fuzzyBit_padClass` identifies with `fuzzyBit d δ X y`.
* Multi-point receiver sets are handled by running the single-point protocol per point.

## References

* [J. Singh, Y. Jia, A. Kate, *Fuzzy PSI for Real-World Datasets*, IACR ePrint 2026/441]
* [G. Garimella, M. Rosulek, J. Singh, *Structure-Aware Private Set Intersection, with Applications
  to Fuzzy Matching*][GarimellaRS2022]
* [A. van Baarsen, S. Pu, *Fuzzy Private Set Intersection with Large Hyperballs*][vanBaarsenP2024]
-/

public section

open Cslib.Probability.PMF
open scoped ENNReal Cslib.Probability.PMF

namespace PaperLib.InformationTheory.Cryptography.PrivateSetIntersection.LowDensityLifting

/-! ### 1. Symmetric distances, conflict graphs and `ρ`-low density -/

/-- A symmetric `ℕ`-valued distance function on `α` (no triangle inequality is required). -/
structure SymmDist (α : Type*) where
  /-- The underlying distance function. -/
  toFun : α → α → ℕ
  /-- Symmetry of the distance. -/
  symm' : ∀ a b, toFun a b = toFun b a

namespace SymmDist

variable {α : Type*}

instance : CoeFun (SymmDist α) (fun _ ↦ α → α → ℕ) := ⟨SymmDist.toFun⟩

/-- Symmetry of a `SymmDist`. -/
theorem symm (d : SymmDist α) (a b : α) : d a b = d b a := d.symm' a b

/-- The absolute-difference distance `|a - b|` on `ℤ`. -/
@[expose] def intAbs : SymmDist ℤ :=
  ⟨fun a b ↦ (a - b).natAbs, fun a b ↦ by rw [← Int.natAbs_neg, neg_sub]⟩

/-- Unfolding `intAbs`. -/
theorem intAbs_apply (a b : ℤ) : intAbs a b = (a - b).natAbs := rfl

end SymmDist

section ConflictGraph

variable {α : Type*} {n : ℕ}

/-- The `2δ`-conflict graph of a family of centers `X`: distinct indices are adjacent iff their
centers are within distance `2 * δ` (i.e. their closed `δ`-balls may intersect). -/
@[expose] def conflictGraph (d : SymmDist α) (δ : ℕ) (X : Fin n → α) : SimpleGraph (Fin n) where
  Adj i j := i ≠ j ∧ d (X i) (X j) ≤ 2 * δ
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, d.symm (X _) (X _) ▸ h.2⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Adjacency in the conflict graph. -/
theorem conflictGraph_adj {d : SymmDist α} {δ : ℕ} {X : Fin n → α} {i j : Fin n} :
    (conflictGraph d δ X).Adj i j ↔ i ≠ j ∧ d (X i) (X j) ≤ 2 * δ := Iff.rfl

instance (d : SymmDist α) (δ : ℕ) (X : Fin n → α) : DecidableRel (conflictGraph d δ X).Adj :=
  fun i j ↦ inferInstanceAs (Decidable (i ≠ j ∧ d (X i) (X j) ≤ 2 * δ))

/-- `X` is `ρ`-low-density at radius `δ`: every center conflicts with at most `ρ` others. -/
def IsLowDensity (d : SymmDist α) (δ ρ : ℕ) (X : Fin n → α) : Prop :=
  ∀ i, (conflictGraph d δ X).degree i ≤ ρ

/-- `ρ`-low density in terms of explicit conflict counts. -/
theorem isLowDensity_iff {d : SymmDist α} {δ ρ : ℕ} {X : Fin n → α} :
    IsLowDensity d δ ρ X ↔
      ∀ i, (Finset.univ.filter fun j ↦ (conflictGraph d δ X).Adj i j).card ≤ ρ := by
  simp only [IsLowDensity, ← SimpleGraph.card_neighborFinset_eq_degree,
    SimpleGraph.neighborFinset_eq_filter]

/-- A family `S` of centers is `2δ`-separated: distinct centers are at distance `> 2 * δ`. -/
def IsSeparated (d : SymmDist α) (δ : ℕ) {m : ℕ} (S : Fin m → α) : Prop :=
  ∀ i j, i ≠ j → 2 * δ < d (S i) (S j)

/-- A coloring `c` of `X` is `2δ`-separated: every color class is `2δ`-separated. -/
def IsSeparatedColoring (d : SymmDist α) (δ : ℕ) (X : Fin n → α) {k : ℕ}
    (c : Fin n → Fin k) : Prop :=
  ∀ i j, i ≠ j → c i = c j → 2 * δ < d (X i) (X j)

/-- Separated colorings are exactly the proper colorings of the conflict graph. -/
theorem isSeparatedColoring_iff {d : SymmDist α} {δ : ℕ} {X : Fin n → α} {k : ℕ}
    {c : Fin n → Fin k} :
    IsSeparatedColoring d δ X c ↔ ∀ i j, (conflictGraph d δ X).Adj i j → c i ≠ c j := by
  refine ⟨fun h i j hij hc ↦ absurd (h i j hij.1 hc) (not_lt.2 hij.2), fun h i j hij hc ↦ ?_⟩
  by_contra hle
  exact h i j ⟨hij, not_lt.1 hle⟩ hc

end ConflictGraph

/-! ### 2. Computable greedy coloring -/

section Greedy

/-- The least natural number among `0, …, S.card` that is not in `S`. -/
@[expose] def mex (S : Finset ℕ) : ℕ :=
  ((List.range (S.card + 1)).find? fun m ↦ decide (m ∉ S)).getD 0

/-- `mex S` avoids `S` and is at most `S.card`. -/
theorem mex_spec (S : Finset ℕ) : mex S ∉ S ∧ mex S ≤ S.card := by
  have hex : ∃ m, m ∈ List.range (S.card + 1) ∧ decide (m ∉ S) = true := by
    by_contra h
    push Not at h
    have hsub : Finset.range (S.card + 1) ⊆ S := fun m hm ↦ by
      simpa using h m (List.mem_range.2 (Finset.mem_range.1 hm))
    simpa using Finset.card_le_card hsub
  obtain ⟨m, hm⟩ := Option.isSome_iff_exists.1 (List.find?_isSome.2 hex)
  have hmS : decide (m ∉ S) = true := List.find?_some (p := fun x ↦ decide (x ∉ S)) hm
  have hmr := List.mem_range.1 (List.mem_of_find?_eq_some hm)
  simp only [mex, hm, Option.getD_some]
  exact ⟨of_decide_eq_true hmS, Nat.lt_succ_iff.1 hmr⟩

variable {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]

/-- Colors `g j` of the earlier neighbors `j < i` of `i`. -/
@[expose] def usedColors (g : Fin n → ℕ) (i : Fin n) : Finset ℕ :=
  (Finset.univ.filter fun j ↦ j < i ∧ G.Adj j i).image g

/-- Stage `k` of the greedy coloring: vertices `< k` are colored, in index order, with the least
color unused by their earlier neighbors. -/
@[expose] def greedyStage : ℕ → Fin n → ℕ
  | 0 => fun _ ↦ 0
  | k + 1 => fun j ↦ if j.val = k then mex (usedColors G (greedyStage k) j) else greedyStage k j

/-- The greedy color of `i` (in `ℕ`). -/
@[expose] def greedyColorNat (i : Fin n) : ℕ := greedyStage G (i.val + 1) i

/-- Later stages never recolor a vertex. -/
theorem greedyStage_stable {k : ℕ} {j : Fin n} (h : j.val < k) :
    greedyStage G k j = greedyColorNat G j := by
  induction k with
  | zero => omega
  | succ k ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.1 h with h | h
    · simp [greedyStage, Nat.ne_of_lt h, ih h]
    · subst h
      rfl

/-- The greedy color of `i` is the `mex` of the colors of its earlier neighbors. -/
theorem greedyColorNat_eq (i : Fin n) :
    greedyColorNat G i = mex (usedColors G (greedyColorNat G) i) := by
  have hcongr : usedColors G (greedyStage G i.val) i = usedColors G (greedyColorNat G) i :=
    Finset.image_congr fun j hj ↦
      greedyStage_stable G (Fin.lt_def.1 (Finset.mem_filter.1 hj).2.1)
  rw [← hcongr]
  exact ite_eq_left rfl

/-- At most `degree i` colors are used by earlier neighbors. -/
theorem card_usedColors_le (g : Fin n → ℕ) (i : Fin n) : (usedColors G g i).card ≤ G.degree i := by
  refine Finset.card_image_le.trans ?_
  rw [← G.card_neighborFinset_eq_degree, G.neighborFinset_eq_filter]
  exact Finset.card_le_card fun j hj ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    exact G.adj_symm hj.2

/-- The greedy color of `i` is at most `degree i`. -/
theorem greedyColorNat_le_degree (i : Fin n) : greedyColorNat G i ≤ G.degree i := by
  rw [greedyColorNat_eq]
  exact (mex_spec _).2.trans (card_usedColors_le G _ i)

private theorem greedyColorNat_ne_of_lt {i j : Fin n} (hij : i < j) (h : G.Adj i j) :
    greedyColorNat G i ≠ greedyColorNat G j := by
  intro heq
  have hmem : greedyColorNat G i ∈ usedColors G (greedyColorNat G) j :=
    Finset.mem_image.2 ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, hij, h⟩, rfl⟩
  have hnot := (mex_spec (usedColors G (greedyColorNat G) j)).1
  rw [← greedyColorNat_eq, ← heq] at hnot
  exact hnot hmem

/-- The greedy coloring is proper. -/
theorem greedyColorNat_ne_of_adj {i j : Fin n} (h : G.Adj i j) :
    greedyColorNat G i ≠ greedyColorNat G j := by
  rcases lt_trichotomy i j with hij | rfl | hij
  · exact greedyColorNat_ne_of_lt G hij h
  · exact absurd h G.irrefl
  · exact (greedyColorNat_ne_of_lt G hij (G.adj_symm h)).symm

/-- The greedy coloring truncated into `Fin (ρ + 1)` (no truncation occurs when every degree is
at most `ρ`). -/
@[expose] def greedyColoring (ρ : ℕ) (i : Fin n) : Fin (ρ + 1) :=
  ⟨min (greedyColorNat G i) ρ, Nat.lt_succ_of_le (min_le_right _ _)⟩

/-- With maximum degree `≤ ρ`, `greedyColoring` is the untruncated greedy coloring. -/
theorem greedyColoring_val {ρ : ℕ} (hdeg : ∀ i, G.degree i ≤ ρ) (i : Fin n) :
    (greedyColoring G ρ i).val = greedyColorNat G i :=
  min_eq_left ((greedyColorNat_le_degree G i).trans (hdeg i))

/-- With maximum degree `≤ ρ`, `greedyColoring` is a proper `(ρ + 1)`-coloring. -/
theorem greedyColoring_ne_of_adj {ρ : ℕ} (hdeg : ∀ i, G.degree i ≤ ρ) {i j : Fin n}
    (h : G.Adj i j) : greedyColoring G ρ i ≠ greedyColoring G ρ j := fun heq ↦
  greedyColorNat_ne_of_adj G h (by
    rw [← greedyColoring_val G hdeg, ← greedyColoring_val G hdeg, heq])

end Greedy

/-! ### 3. Separated colorings of low-density sets and the clique lower bound -/

section LowDensity

variable {α : Type*} {n : ℕ} {d : SymmDist α} {δ ρ : ℕ} {X : Fin n → α}

/-- The greedy `(ρ + 1)`-coloring of the conflict graph of `X`. -/
@[expose] def lowDensityColoring (d : SymmDist α) (δ ρ : ℕ) (X : Fin n → α) :
    Fin n → Fin (ρ + 1) :=
  greedyColoring (conflictGraph d δ X) ρ

/-- On a `ρ`-low-density set the greedy coloring has `2δ`-separated color classes. -/
theorem lowDensityColoring_separated (h : IsLowDensity d δ ρ X) :
    IsSeparatedColoring d δ X (lowDensityColoring d δ ρ X) :=
  isSeparatedColoring_iff.2 fun _ _ hadj ↦ greedyColoring_ne_of_adj _ h hadj

/-- Every `ρ`-low-density set splits into `ρ + 1` `2δ`-separated classes (computably, by the
greedy coloring `lowDensityColoring`). -/
theorem exists_separated_coloring_of_lowDensity (h : IsLowDensity d δ ρ X) :
    ∃ c : Fin n → Fin (ρ + 1), IsSeparatedColoring d δ X c :=
  ⟨_, lowDensityColoring_separated h⟩

/-- The conflict graph of a `ρ`-low-density set is `(ρ + 1)`-colorable. -/
theorem colorable_of_lowDensity (h : IsLowDensity d δ ρ X) :
    (conflictGraph d δ X).Colorable (ρ + 1) :=
  ⟨SimpleGraph.Coloring.mk (lowDensityColoring d δ ρ X) fun hadj ↦
    greedyColoring_ne_of_adj _ h hadj⟩

/-- A `(ρ + 1)`-clique of mutually `2δ`-close centers rules out every `2δ`-separated
`ρ`-coloring, so `ρ + 1` classes are optimal. -/
theorem chromatic_lower_bound_clique {s : Finset (Fin n)}
    (hs : (conflictGraph d δ X).IsNClique (ρ + 1) s) :
    ¬ ∃ c : Fin n → Fin ρ, IsSeparatedColoring d δ X c := by
  rintro ⟨c, hc⟩
  obtain ⟨i, hi, j, hj, hij, hcij⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
    (s := s) (t := Finset.univ) (by simp [hs.card_eq]) (f := c)
    (fun _ _ ↦ Finset.mem_coe.2 (Finset.mem_univ _))
  exact absurd (hs.isClique (Finset.mem_coe.2 hi) (Finset.mem_coe.2 hj) hij).2
    (not_le.2 (hc i j hij hcij))

end LowDensity


/-! ### 4. Fuzzy matching and the non-disjointness counterexamples -/

section FuzzyMatching

variable {α : Type*}

/-- The fuzzy-membership bit `[∃ k, d y (S k) ≤ δ]`: whether `y` lies in some closed `δ`-ball
around a center of `S`. -/
@[expose] def fuzzyBit (d : SymmDist α) (δ : ℕ) {m : ℕ} (S : Fin m → α) (y : α) : Bool :=
  decide (∃ k, d y (S k) ≤ δ)

/-- Characterization of `fuzzyBit`. -/
theorem fuzzyBit_eq_true {d : SymmDist α} {δ m : ℕ} {S : Fin m → α} {y : α} :
    fuzzyBit d δ S y = true ↔ ∃ k, d y (S k) ≤ δ := decide_eq_true_iff

/-- The ideal fuzzy intersection: receiver points within distance `δ` of some sender center. -/
@[expose] def fuzzyInter (d : SymmDist α) (δ : ℕ) {m : ℕ} (S : Fin m → α) (Y : Finset α) :
    Finset α :=
  Y.filter fun y ↦ ∃ k, d y (S k) ≤ δ

/-- The match multiplicity of `y`: the number of sender balls containing `y`. -/
@[expose] def matchCount (d : SymmDist α) (δ : ℕ) {m : ℕ} (S : Fin m → α) (y : α) : ℕ :=
  (Finset.univ.filter fun k ↦ d y (S k) ≤ δ).card

end FuzzyMatching

section FailureModes

/-- The one-dimensional grid cell `⌊x / w⌋` (`Int.ediv`) of spatial hashing. -/
@[expose] def gridCell (w x : ℤ) : ℤ := x / w

/-- A one-per-cell spatial-hashing encoder of width `w`: the table `enc X` stores at each cell at
most one center, which must be a member of `X` lying in that cell. -/
def IsSoundCellEncoder (w : ℤ) (enc : Finset ℤ → ℤ → Option ℤ) : Prop :=
  ∀ X cell c, enc X cell = some c → c ∈ X ∧ gridCell w c = cell

/-- The receiver decoder `dec`, reading only the table `enc X`, computes exact fuzzy membership
for the sender set `X` at radius `δ` (absolute distance on `ℤ`). -/
def IsCorrectOn (enc : Finset ℤ → ℤ → Option ℤ) (dec : (ℤ → Option ℤ) → ℤ → Bool) (δ : ℕ)
    (X : Finset ℤ) : Prop :=
  ∀ y, dec (enc X) y = true ↔ ∃ x ∈ X, (y - x).natAbs ≤ δ

/-- A finite set of integers is `2δ`-separated. -/
def IsSeparatedFinset (δ : ℕ) (X : Finset ℤ) : Prop :=
  ∀ x ∈ X, ∀ x' ∈ X, x ≠ x' → 2 * δ < (x - x').natAbs

private theorem cellEnc_eq_none {enc : Finset ℤ → ℤ → Option ℤ}
    (hsound : IsSoundCellEncoder 3 enc) {X : Finset ℤ} (hX : X ⊆ {0, 1}) {c : ℤ} (hc : c ≠ 0) :
    enc X c = none := by
  cases h : enc X c with
  | none => rfl
  | some x =>
    obtain ⟨hx, hcell⟩ := hsound X c x h
    have hx01 : x = 0 ∨ x = 1 := by simpa using hX hx
    rcases hx01 with rfl | rfl <;> simp [gridCell] at hcell <;> exact absurd hcell.symm hc

private theorem cellEnc_ext {enc : Finset ℤ → ℤ → Option ℤ} (hsound : IsSoundCellEncoder 3 enc)
    {X X' : Finset ℤ} (hX : X ⊆ {0, 1}) (hX' : X' ⊆ {0, 1}) (h0 : enc X 0 = enc X' 0) :
    enc X = enc X' := by
  funext c
  by_cases hc : c = 0
  · subst hc
    exact h0
  · rw [cellEnc_eq_none hsound hX hc, cellEnc_eq_none hsound hX' hc]

private theorem close_iff_of_enc_eq {enc : Finset ℤ → ℤ → Option ℤ}
    {dec : (ℤ → Option ℤ) → ℤ → Bool} {δ : ℕ} {X X' : Finset ℤ} (h : enc X = enc X')
    (hX : IsCorrectOn enc dec δ X) (hX' : IsCorrectOn enc dec δ X') (y : ℤ) :
    (∃ x ∈ X, (y - x).natAbs ≤ δ) ↔ ∃ x ∈ X', (y - x).natAbs ≤ δ := by
  rw [← hX y, ← hX' y, h]

private theorem cellEnc_zero_cases {enc : Finset ℤ → ℤ → Option ℤ}
    (hsound : IsSoundCellEncoder 3 enc) (X : Finset ℤ) :
    enc X 0 = none ∨ ∃ x ∈ X, enc X 0 = some x := by
  cases h : enc X 0 with
  | none => exact Or.inl rfl
  | some x => exact Or.inr ⟨x, (hsound X 0 x h).1, rfl⟩

/-- **Failure Mode A (correctness break).** With `δ = 1` and grid width `w = 2δ + 1 = 3`, the
centers `0` and `1` share the grid cell `0`, so `{0, 1}` is not `2δ`-separated, and *no*
one-per-cell spatial-hashing protocol `(enc, dec)` that is correct on every `2δ`-separated input
can be correct on `{0, 1}`: the stored table coincides with that of `∅`, `{0}` or `{1}`, which
disagree with `{0, 1}` at `y = 0`, `y = 2`, `y = -1` or `y = 1`. -/
theorem nonDisjoint_cellCollision_falseNegative (enc : Finset ℤ → ℤ → Option ℤ)
    (dec : (ℤ → Option ℤ) → ℤ → Bool) (hsound : IsSoundCellEncoder 3 enc)
    (hsep : ∀ X, IsSeparatedFinset 1 X → IsCorrectOn enc dec 1 X) :
    gridCell 3 0 = 0 ∧ gridCell 3 1 = 0 ∧ ¬ IsSeparatedFinset 1 {0, 1} ∧
      ¬ IsCorrectOn enc dec 1 {0, 1} := by
  refine ⟨by decide, by decide, fun h ↦ absurd (h 0 (by simp) 1 (by simp) (by decide))
    (by decide), fun hc ↦ ?_⟩
  have h0 := hsep {0} (by simp [IsSeparatedFinset])
  have h1 := hsep {1} (by simp [IsSeparatedFinset])
  have he := hsep ∅ (by simp [IsSeparatedFinset])
  have hE : enc ∅ 0 = none := by
    rcases cellEnc_zero_cases hsound ∅ with h | ⟨x, hx, _⟩
    exacts [h, absurd hx (Finset.notMem_empty x)]
  have key := fun (X' : Finset ℤ) (hX' : X' ⊆ {0, 1}) (hc' : IsCorrectOn enc dec 1 X')
      (h0' : enc {0, 1} 0 = enc X' 0) ↦
    close_iff_of_enc_eq (cellEnc_ext hsound subset_rfl hX' h0') hc hc'
  have hS0 : ({0} : Finset ℤ) ⊆ {0, 1} := by simp
  have hS1 : ({1} : Finset ℤ) ⊆ {0, 1} := by simp
  have hSe : (∅ : Finset ℤ) ⊆ {0, 1} := Finset.empty_subset _
  rcases cellEnc_zero_cases hsound {0, 1} with h | ⟨x, hx, hx0⟩
  · exact absurd (key ∅ hSe he (h.trans hE.symm) 0) (by decide)
  have hx01 : x = 0 ∨ x = 1 := by simpa using hx
  rcases hx01 with rfl | rfl
  · rcases cellEnc_zero_cases hsound {0} with h' | ⟨x', hx', h'⟩
    · exact absurd (close_iff_of_enc_eq (cellEnc_ext hsound hS0 hSe (h'.trans hE.symm)) h0 he 0)
        (by decide)
    · rw [Finset.mem_singleton.1 hx'] at h'
      exact absurd (key {0} hS0 h0 (hx0.trans h'.symm) 2) (by decide)
  · rcases cellEnc_zero_cases hsound {1} with h' | ⟨x', hx', h'⟩
    · exact absurd (close_iff_of_enc_eq (cellEnc_ext hsound hS1 hSe (h'.trans hE.symm)) h1 he 1)
        (by decide)
    · rw [Finset.mem_singleton.1 hx'] at h'
      exact absurd (key {1} hS1 h1 (hx0.trans h'.symm) (-1)) (by decide)

/-- A view whose samples determine a statistic taking different values on two inputs is at
statistical distance one. -/
theorem dist_eq_one_of_reveals {V β : Type*} [Fintype V] {p q : PMF V} (f : V → β) {a b : β}
    (hab : a ≠ b) (hp : ∀ v ∈ p.support, f v = a) (hq : ∀ v ∈ q.support, f v = b) :
    dist p q = 1 :=
  dist_eq_one_of_disjoint_support
    (Set.disjoint_left.2 fun v hvp hvq ↦ hab ((hp v hvp).symm.trans (hq v hvq)))

/-- **Failure Mode B (privacy break: multiplicity leakage).** For `δ = 1` and `Y = {0}`, the
sender sets `X₁ = [0, 1]` and `X₂ = [0, 10]` have the same ideal fuzzy intersection `{0}`, yet the
match multiplicities are `2` and `1`. Hence any protocol whose receiver view `view X` reveals the
match multiplicity of `0` (e.g. per-ball tags or indicators) has distinguishing advantage `1` on
the event `{reveal = 2}` and statistical distance `1`, and no simulator given only the ideal output
achieves error below `1 / 2`. -/
theorem nonDisjoint_multiplicity_leakage_eq_one {V : Type*} [Fintype V]
    (view : (Fin 2 → ℤ) → PMF V) (reveal : V → ℕ)
    (hview : ∀ X, ∀ v ∈ (view X).support, reveal v = matchCount SymmDist.intAbs 1 X 0) :
    fuzzyInter SymmDist.intAbs 1 ![0, 1] {0} = {0} ∧
      fuzzyInter SymmDist.intAbs 1 ![0, 10] {0} = {0} ∧
      matchCount SymmDist.intAbs 1 ![0, 1] 0 = 2 ∧ matchCount SymmDist.intAbs 1 ![0, 10] 0 = 1 ∧
      (view ![0, 1]).toOuterMeasure {v | reveal v = 2} -
        (view ![0, 10]).toOuterMeasure {v | reveal v = 2} = 1 ∧
      dist (view ![0, 1]) (view ![0, 10]) = 1 ∧
      ∀ (sim : PMF V) (ε : ℝ), dist (view ![0, 1]) sim ≤ ε → dist (view ![0, 10]) sim ≤ ε →
        1 / 2 ≤ ε := by
  have h1 : matchCount SymmDist.intAbs 1 ![(0 : ℤ), 1] 0 = 2 := by decide
  have h2 : matchCount SymmDist.intAbs 1 ![(0 : ℤ), 10] 0 = 1 := by decide
  have hp : ∀ v ∈ (view ![0, 1]).support, reveal v = 2 := fun v hv ↦ (hview _ v hv).trans h1
  have hq : ∀ v ∈ (view ![0, 10]).support, reveal v = 1 := fun v hv ↦ (hview _ v hv).trans h2
  have hdist := dist_eq_one_of_reveals reveal (by decide : (2 : ℕ) ≠ 1) hp hq
  refine ⟨by decide, by decide, h1, h2, ?_, hdist, fun sim ε hs1 hs2 ↦ ?_⟩
  · rw [(PMF.toOuterMeasure_apply_eq_one_iff _ _).2 fun v hv ↦ (hp v hv :),
      (PMF.toOuterMeasure_apply_eq_zero_iff _ _).2
        (Set.disjoint_left.2 fun v hv (hv' : reveal v = 2) ↦ by have := hq v hv; omega),
      tsub_zero]
  · have := (dist_triangle_right (view ![0, 1]) (view ![0, 10]) sim).trans (add_le_add hs1 hs2)
    linarith

/-- **Non-disjointness breaks separated fuzzy PSI.** Both failure modes at once: (A) every
one-per-cell spatial-hashing protocol correct on separated inputs fails on the colliding input
`{0, 1}`; (B) every multiplicity-revealing receiver view separates two inputs with identical
ideal output at statistical distance `1`. -/
theorem nonDisjoint_breaks_separated_fpsi (enc : Finset ℤ → ℤ → Option ℤ)
    (dec : (ℤ → Option ℤ) → ℤ → Bool) (hsound : IsSoundCellEncoder 3 enc)
    (hsep : ∀ X, IsSeparatedFinset 1 X → IsCorrectOn enc dec 1 X) {V : Type*} [Fintype V]
    (view : (Fin 2 → ℤ) → PMF V) (reveal : V → ℕ)
    (hview : ∀ X, ∀ v ∈ (view X).support, reveal v = matchCount SymmDist.intAbs 1 X 0) :
    ¬ IsCorrectOn enc dec 1 {0, 1} ∧
      fuzzyInter SymmDist.intAbs 1 ![0, 1] {0} = fuzzyInter SymmDist.intAbs 1 ![0, 10] {0} ∧
      dist (view ![0, 1]) (view ![0, 10]) = 1 := by
  obtain ⟨-, -, -, hA⟩ := nonDisjoint_cellCollision_falseNegative enc dec hsound hsep
  obtain ⟨hB1, hB2, -, -, -, hB, -⟩ := nonDisjoint_multiplicity_leakage_eq_one view reveal hview
  exact ⟨hA, hB1.trans hB2.symm, hB⟩

end FailureModes

/-! ### 5. Independent products of finitely many PMFs -/

section ProductPMF

variable {β γ ζ : Type*}

/-- The independent product of `k` PMFs on a common type, built by `Fin.cons`. -/
@[expose] noncomputable def pmfPi : {k : ℕ} → (Fin k → PMF β) → PMF (Fin k → β)
  | 0, _ => PMF.pure Fin.elim0
  | k + 1, f => (f 0).bind fun b ↦
      (pmfPi fun t : Fin k ↦ f t.succ).map (Fin.cons (α := fun _ ↦ β) b)

/-- Unfolding `pmfPi` at a successor. -/
theorem pmfPi_succ {k : ℕ} (f : Fin (k + 1) → PMF β) :
    pmfPi f = (f 0).bind fun b ↦
      (pmfPi fun t : Fin k ↦ f t.succ).map (Fin.cons (α := fun _ ↦ β) b) := rfl

/-- Every coordinate of a sample of `pmfPi f` lies in the support of the corresponding factor. -/
theorem apply_mem_support_of_mem_support_pmfPi :
    ∀ {k : ℕ} {f : Fin k → PMF β} {v : Fin k → β}, v ∈ (pmfPi f).support →
      ∀ t, v t ∈ (f t).support
  | 0, _, _, _, t => t.elim0
  | k + 1, f, v, hv, t => by
    rw [pmfPi_succ, PMF.mem_support_bind_iff] at hv
    obtain ⟨b, hb, hv⟩ := hv
    rw [PMF.support_map] at hv
    obtain ⟨w, hw, rfl⟩ := hv
    refine Fin.cases ?_ (fun s ↦ ?_) t
    · simpa using hb
    · simpa using apply_mem_support_of_mem_support_pmfPi hw s

/-- The `t`-th marginal of `pmfPi f` is `f t`. -/
theorem pmfPi_map_eval : ∀ {k : ℕ} (f : Fin k → PMF β) (t : Fin k),
    (pmfPi f).map (fun v ↦ v t) = f t
  | 0, _, t => t.elim0
  | k + 1, f, t => by
    rw [pmfPi_succ, PMF.map_bind]
    refine Fin.cases ?_ (fun s ↦ ?_) t
    · have h0 : ∀ b, PMF.map (fun v ↦ v 0)
          ((pmfPi fun t : Fin k ↦ f t.succ).map (Fin.cons (α := fun _ ↦ β) b)) = PMF.pure b :=
        fun b ↦ by rw [PMF.map_comp]; exact PMF.map_const _ b
      simp only [h0]
      exact PMF.bind_pure _
    · have hs : ∀ b, PMF.map (fun v ↦ v s.succ)
          ((pmfPi fun t : Fin k ↦ f t.succ).map (Fin.cons (α := fun _ ↦ β) b)) = f s.succ :=
        fun b ↦ by rw [PMF.map_comp]; exact pmfPi_map_eval (fun t ↦ f t.succ) s
      simp only [hs]
      exact PMF.bind_const _ _

/-- Coordinatewise post-processing of `pmfPi f` is the product of the post-processed factors. -/
theorem pmfPi_map_pi : ∀ {k : ℕ} (f : Fin k → PMF β) (h : Fin k → β → γ),
    (pmfPi f).map (fun v t ↦ h t (v t)) = pmfPi fun t ↦ (f t).map (h t)
  | 0, _, _ => by
    rw [pmfPi, pmfPi, PMF.pure_map]
    exact congrArg _ (Subsingleton.elim _ _)
  | k + 1, f, h => by
    rw [pmfPi_succ, pmfPi_succ, PMF.map_bind, PMF.bind_map]
    refine congrArg _ (funext fun b ↦ ?_)
    rw [Function.comp_apply, PMF.map_comp, ← pmfPi_map_pi (fun t ↦ f t.succ)
      (fun t ↦ h t.succ), PMF.map_comp]
    exact congrArg (PMF.map · _) (funext fun w ↦ funext fun t ↦ Fin.cases rfl (fun _ ↦ rfl) t)

private theorem bind_map_comm (p : PMF β) (q : PMF γ) (F : β → γ → ζ) :
    (p.bind fun b ↦ q.map (F b)) = q.bind fun w ↦ p.map fun b ↦ F b w := by
  simp only [← PMF.bind_pure_comp, Function.comp_def]
  exact PMF.bind_comm _ _ _

/-- **Hybrid argument.** The statistical distance between two independent products is at most
the sum of the coordinatewise distances. -/
theorem dist_pmfPi_le [Fintype β] : ∀ {k : ℕ} (f g : Fin k → PMF β) (ε : Fin k → ℝ),
    (∀ t, dist (f t) (g t) ≤ ε t) → dist (pmfPi f) (pmfPi g) ≤ ∑ t, ε t
  | 0, f, g, ε, _ => by
    change dist (PMF.pure Fin.elim0) (PMF.pure Fin.elim0) ≤ _
    simp
  | k + 1, f, g, ε, h => by
    rw [pmfPi_succ, pmfPi_succ, Fin.sum_univ_succ]
    generalize hP : (pmfPi fun t : Fin k ↦ f t.succ) = P
    generalize hQ : (pmfPi fun t : Fin k ↦ g t.succ) = Q
    have hPQ : dist P Q ≤ ∑ t : Fin k, ε t.succ :=
      hP ▸ hQ ▸ dist_pmfPi_le _ _ _ fun t ↦ h t.succ
    have h1 := (dist_bind_le (f 0) (g 0) fun b ↦ P.map (Fin.cons (α := fun _ ↦ β) b)).trans (h 0)
    have h2 : dist ((g 0).bind fun b ↦ P.map (Fin.cons (α := fun _ ↦ β) b))
        ((g 0).bind fun b ↦ Q.map (Fin.cons (α := fun _ ↦ β) b)) ≤ ∑ t : Fin k, ε t.succ := by
      rw [bind_map_comm (g 0) P, bind_map_comm (g 0) Q]
      exact (dist_bind_le _ _ _).trans hPQ
    exact (dist_triangle _ _ _).trans (add_le_add h1 h2)
/-- The probability of a coordinate event under `pmfPi f` is its probability under `f t`. -/
theorem pmfPi_toOuterMeasure_eval {k : ℕ} (f : Fin k → PMF β) (t : Fin k) (E : Set β) :
    (pmfPi f).toOuterMeasure {v | v t ∈ E} = (f t).toOuterMeasure E := by
  rw [← pmfPi_map_eval f t, PMF.toOuterMeasure_map_apply]
  rfl

/-- **Union bound** over the coordinates of `pmfPi f`. -/
theorem pmfPi_toOuterMeasure_exists_le {k : ℕ} (f : Fin k → PMF β) (E : Fin k → Set β) :
    (pmfPi f).toOuterMeasure {v | ∃ t, v t ∈ E t} ≤ ∑ t, (f t).toOuterMeasure (E t) := by
  have hU : {v : Fin k → β | ∃ t, v t ∈ E t} = ⋃ t, {v | v t ∈ E t} := by
    ext v
    simp
  rw [hU]
  refine (MeasureTheory.measure_iUnion_fintype_le _ _).trans (le_of_eq ?_)
  exact Finset.sum_congr rfl fun t _ ↦ pmfPi_toOuterMeasure_eval f t (E t)

end ProductPMF


/-! ### 6. Secret-shared separated fuzzy PSI and the `ρ`-lifting compiler -/

/-- A separated fuzzy PSI protocol with secret-shared output on `cap`-point sender inputs:
`run S y` is the joint distribution of the sender's and receiver's views when the sender holds
the centers `S` and the receiver holds the point `y`; each view carries that party's XOR share of
the match bit. -/
structure SharedSepFPSI (α SV RV : Type*) (cap : ℕ) where
  /-- The execution distribution of (sender view, receiver view). -/
  run : (Fin cap → α) → α → PMF (SV × RV)
  /-- The sender's XOR share of the match bit. -/
  shareS : SV → Bool
  /-- The receiver's XOR share of the match bit. -/
  shareR : RV → Bool

namespace SharedSepFPSI

variable {α SV RV : Type*} {cap : ℕ} (P : SharedSepFPSI α SV RV cap)

/-- The reconstructed match bit `shareS ⊕ shareR`. -/
@[expose] def out (v : SV × RV) : Bool := xor (P.shareS v.1) (P.shareR v.2)

/-- Correctness on `2δ`-separated inputs: false positives occur with probability `≤ εfp` and
false negatives with probability `≤ εfn`. -/
def Correct (d : SymmDist α) (δ : ℕ) (εfp εfn : ℝ≥0∞) : Prop :=
  ∀ S : Fin cap → α, IsSeparated d δ S → ∀ y,
    (fuzzyBit d δ S y = false → (P.run S y).toOuterMeasure {v | P.out v = true} ≤ εfp) ∧
    (fuzzyBit d δ S y = true → (P.run S y).toOuterMeasure {v | P.out v = false} ≤ εfn)

/-- Sender privacy (against a semi-honest receiver) on `2δ`-separated inputs: the receiver's view
jointly with the reconstructed match bit is `ε`-close to a simulator that sees only `y`, paired
with the ideal match bit. -/
def SenderPrivate [Fintype RV] (d : SymmDist α) (δ : ℕ) (simR : α → PMF RV) (ε : ℝ) : Prop :=
  ∀ S : Fin cap → α, IsSeparated d δ S → ∀ y,
    dist ((P.run S y).map fun v ↦ (v.2, P.out v))
      ((simR y).map fun r ↦ (r, fuzzyBit d δ S y)) ≤ ε

/-- Receiver privacy (against a semi-honest sender) on `2δ`-separated inputs: the sender's view
is `ε`-close to a simulator that sees only the sender's input. -/
def ReceiverPrivate [Fintype SV] (d : SymmDist α) (δ : ℕ) (simS : (Fin cap → α) → PMF SV)
    (ε : ℝ) : Prop :=
  ∀ S : Fin cap → α, IsSeparated d δ S → ∀ y, dist ((P.run S y).map Prod.fst) (simS S) ≤ ε

/-- The receiver's output of `k` parallel instances under an ideal oblivious OR of the `k`
secret-shared match bits: `⋁ₜ (shareS ⊕ shareR)`. -/
@[expose] def liftOut {k : ℕ} (v : Fin k → SV × RV) : Bool := decide (∃ t, P.out (v t) = true)

/-- The sender's view in the lifted protocol (the oblivious OR delivers nothing to the sender). -/
@[expose] def liftSenderView {k : ℕ} (v : Fin k → SV × RV) : Fin k → SV := fun t ↦ (v t).1

/-- The receiver's view in the lifted protocol: its base views and the single OR output bit. -/
@[expose] def liftReceiverView {k : ℕ} (v : Fin k → SV × RV) : (Fin k → RV) × Bool :=
  (fun t ↦ (v t).2, P.liftOut v)

end SharedSepFPSI

section Lifting

variable {α : Type*} {n cap k : ℕ}

/-- The indices of color class `t`, in increasing order. -/
@[expose] def classIdx (c : Fin n → Fin k) (t : Fin k) : List (Fin n) :=
  (Finset.univ.filter fun i ↦ c i = t).sort (· ≤ ·)

/-- Color class `t` of `X`, padded to exactly `cap` slots with the dummies `dummy`. -/
@[expose] def padClass (X : Fin n → α) (c : Fin n → Fin k) (dummy : Fin cap → α) (t : Fin k) :
    Fin cap → α :=
  fun s ↦ ((classIdx c t).map X).getD s.val (dummy s)

variable {X : Fin n → α} {c : Fin n → Fin k} {dummy : Fin cap → α} {t : Fin k}

/-- Membership in `classIdx`. -/
theorem mem_classIdx {i : Fin n} : i ∈ classIdx c t ↔ c i = t := by
  simp [classIdx]

/-- The length of `classIdx` is the size of the color class. -/
theorem length_classIdx : (classIdx c t).length = (Finset.univ.filter fun i ↦ c i = t).card :=
  Finset.length_sort _

/-- Explicit form of a padded slot. -/
theorem padClass_apply (s : Fin cap) :
    padClass X c dummy t s =
      if h : s.val < (classIdx c t).length then X ((classIdx c t)[s.val]) else dummy s := by
  unfold padClass
  split_ifs with h
  · simp [List.getD_eq_getElem?_getD, h]
  · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (not_lt.1 h)]

variable {d : SymmDist α} {δ : ℕ}

/-- Padded color classes of a separated coloring are `2δ`-separated, provided the dummies are
`2δ`-separated from each other and from every center. -/
theorem padClass_separated (hc : IsSeparatedColoring d δ X c) (hdum : IsSeparated d δ dummy)
    (hdumX : ∀ s i, 2 * δ < d (dummy s) (X i)) (t : Fin k) :
    IsSeparated d δ (padClass X c dummy t) := by
  intro s s' hss'
  rw [padClass_apply, padClass_apply]
  split_ifs with h h'
  · refine hc _ _ (fun heq ↦ hss' (Fin.ext ?_)) ?_
    · exact (Finset.sort_nodup _ _).getElem_inj_iff.1 heq
    · rw [mem_classIdx.1 (List.getElem_mem h), mem_classIdx.1 (List.getElem_mem h')]
  · rw [d.symm]
    exact hdumX s' _
  · exact hdumX s _
  · exact hdum s s' hss'

/-- When every class fits in `cap` slots and `y` is far from all dummies, `y` is `δ`-close to
padded class `t` iff it is `δ`-close to a center of color `t`. -/
theorem padClass_close_iff (hcap : (Finset.univ.filter fun i ↦ c i = t).card ≤ cap) {y : α}
    (hy : ∀ s, δ < d y (dummy s)) :
    (∃ s, d y (padClass X c dummy t s) ≤ δ) ↔ ∃ i, c i = t ∧ d y (X i) ≤ δ := by
  constructor
  · rintro ⟨s, hs⟩
    rw [padClass_apply] at hs
    split_ifs at hs with h
    · exact ⟨_, mem_classIdx.1 (List.getElem_mem h), hs⟩
    · exact absurd hs (not_le.2 (hy s))
  · rintro ⟨i, hi, hd⟩
    obtain ⟨m, hm, hmi⟩ := List.mem_iff_getElem.1 (mem_classIdx.2 hi)
    refine ⟨⟨m, hm.trans_le (by rwa [length_classIdx])⟩, ?_⟩
    rw [padClass_apply, dite_eq_left hm, hmi]
    exact hd

/-- **Oblivious-OR deduplication identity.** The OR over the color classes of the per-class
fuzzy bits is exactly the fuzzy bit of `X`. -/
theorem decide_exists_fuzzyBit_padClass
    (hcap : ∀ t, (Finset.univ.filter fun i ↦ c i = t).card ≤ cap) {y : α}
    (hy : ∀ s, δ < d y (dummy s)) :
    decide (∃ t, fuzzyBit d δ (padClass X c dummy t) y = true) = fuzzyBit d δ X y := by
  rw [Bool.eq_iff_iff, decide_eq_true_iff, fuzzyBit_eq_true]
  simp only [fuzzyBit_eq_true, padClass_close_iff (hcap _) hy]
  exact ⟨fun ⟨_, i, _, h⟩ ↦ ⟨i, h⟩, fun ⟨i, h⟩ ↦ ⟨c i, i, rfl, h⟩⟩

variable {SV RV : Type*} (P : SharedSepFPSI α SV RV cap)

/-- The unified execution distribution of the lifted protocol: `k` independent base instances,
instance `t` run on the padded color class `t` against the receiver point `y`. Correctness,
sender privacy and receiver privacy are all statements about this single distribution. -/
noncomputable def liftExec (X : Fin n → α) (c : Fin n → Fin k) (dummy : Fin cap → α) (y : α) :
    PMF (Fin k → SV × RV) :=
  pmfPi fun t ↦ P.run (padClass X c dummy t) y

variable {P} {y : α}

/-- **Correctness of the lifted protocol.** False positives cost at most `k * εfp` (union bound
over the classes); false negatives cost at most `εfn` (the class of a matching center). -/
theorem liftExec_correct {εfp εfn : ℝ≥0∞} (hP : P.Correct d δ εfp εfn)
    (hc : IsSeparatedColoring d δ X c)
    (hcap : ∀ t, (Finset.univ.filter fun i ↦ c i = t).card ≤ cap) (hdum : IsSeparated d δ dummy)
    (hdumX : ∀ s i, 2 * δ < d (dummy s) (X i)) (hy : ∀ s, δ < d y (dummy s)) :
    (fuzzyBit d δ X y = false →
      (liftExec P X c dummy y).toOuterMeasure {v | P.liftOut v = true} ≤ k * εfp) ∧
    (fuzzyBit d δ X y = true →
      (liftExec P X c dummy y).toOuterMeasure {v | P.liftOut v = false} ≤ εfn) := by
  have hsep := padClass_separated hc hdum hdumX
  have hor := decide_exists_fuzzyBit_padClass (X := X) hcap hy
  refine ⟨fun hb ↦ ?_, fun hb ↦ ?_⟩
  · have hbt : ∀ t, fuzzyBit d δ (padClass X c dummy t) y = false := by
      simpa using hor.trans hb
    calc (liftExec P X c dummy y).toOuterMeasure {v | P.liftOut v = true}
        = (liftExec P X c dummy y).toOuterMeasure {v | ∃ t, v t ∈ {w | P.out w = true}} := by
          congr 1
          ext v
          simp [SharedSepFPSI.liftOut]
      _ ≤ ∑ t, (P.run (padClass X c dummy t) y).toOuterMeasure {w | P.out w = true} :=
          pmfPi_toOuterMeasure_exists_le _ _
      _ ≤ ∑ _t : Fin k, εfp := Finset.sum_le_sum fun t _ ↦ (hP _ (hsep t) y).1 (hbt t)
      _ = k * εfp := by simp
  · obtain ⟨i, hi⟩ := fuzzyBit_eq_true.1 hb
    have hbt : fuzzyBit d δ (padClass X c dummy (c i)) y = true :=
      fuzzyBit_eq_true.2 ((padClass_close_iff (hcap _) hy).2 ⟨i, rfl, hi⟩)
    calc (liftExec P X c dummy y).toOuterMeasure {v | P.liftOut v = false}
        ≤ (liftExec P X c dummy y).toOuterMeasure {v | v (c i) ∈ {w | P.out w = false}} :=
          MeasureTheory.measure_mono fun v hv ↦ by
            simp only [Set.mem_ofPred_eq, SharedSepFPSI.liftOut, decide_eq_false_iff_not,
              not_exists, Bool.not_eq_true] at hv ⊢
            exact hv _
      _ = (P.run (padClass X c dummy (c i)) y).toOuterMeasure {w | P.out w = false} :=
          pmfPi_toOuterMeasure_eval _ _ _
      _ ≤ εfn := (hP _ (hsep _) y).2 hbt

/-- With a perfectly correct base, every lifted execution outputs exactly
`[∃ i, d y (X i) ≤ δ]`. -/
theorem liftExec_liftOut_iff_of_perfect (hP : P.Correct d δ 0 0)
    (hc : IsSeparatedColoring d δ X c)
    (hcap : ∀ t, (Finset.univ.filter fun i ↦ c i = t).card ≤ cap) (hdum : IsSeparated d δ dummy)
    (hdumX : ∀ s i, 2 * δ < d (dummy s) (X i)) (hy : ∀ s, δ < d y (dummy s))
    {v : Fin k → SV × RV} (hv : v ∈ (liftExec P X c dummy y).support) :
    P.liftOut v = true ↔ ∃ i, d y (X i) ≤ δ := by
  obtain ⟨h1, h2⟩ := liftExec_correct hP hc hcap hdum hdumX hy
  rw [← fuzzyBit_eq_true]
  cases hb : fuzzyBit d δ X y
  · have h0 := (PMF.toOuterMeasure_apply_eq_zero_iff _ _).1
      (nonpos_iff_eq_zero.1 ((h1 hb).trans (by simp)))
    simpa using Set.disjoint_left.1 h0 hv
  · have h0 := (PMF.toOuterMeasure_apply_eq_zero_iff _ _).1 (nonpos_iff_eq_zero.1 (h2 hb))
    simpa using Set.disjoint_left.1 h0 hv

/-- **Sender privacy of the lifted protocol.** The receiver's lifted view is `k * ε`-close to a
simulator that sees only `y` and the single ideal output bit `[∃ i, d y (X i) ≤ δ]`: no match
multiplicity, class size or conflict-graph information leaks. -/
theorem liftExec_sender_private [Fintype RV] {simR : α → PMF RV} {ε : ℝ}
    (hP : P.SenderPrivate d δ simR ε) (hc : IsSeparatedColoring d δ X c)
    (hcap : ∀ t, (Finset.univ.filter fun i ↦ c i = t).card ≤ cap) (hdum : IsSeparated d δ dummy)
    (hdumX : ∀ s i, 2 * δ < d (dummy s) (X i)) (hy : ∀ s, δ < d y (dummy s)) :
    dist ((liftExec P X c dummy y).map P.liftReceiverView)
      ((pmfPi fun _ : Fin k ↦ simR y).map fun r ↦ (r, fuzzyBit d δ X y)) ≤ k * ε := by
  let g : (Fin k → RV × Bool) → (Fin k → RV) × Bool :=
    fun w ↦ (fun t ↦ (w t).1, decide (∃ t, (w t).2 = true))
  have hreal : (liftExec P X c dummy y).map P.liftReceiverView =
      (pmfPi fun t ↦ (P.run (padClass X c dummy t) y).map fun v ↦ (v.2, P.out v)).map g := by
    rw [← pmfPi_map_pi, PMF.map_comp]
    rfl
  have hsim : (pmfPi fun _ : Fin k ↦ simR y).map (fun r ↦ (r, fuzzyBit d δ X y)) =
      (pmfPi fun t ↦ (simR y).map fun r ↦ (r, fuzzyBit d δ (padClass X c dummy t) y)).map g := by
    rw [← pmfPi_map_pi, PMF.map_comp, ← decide_exists_fuzzyBit_padClass hcap hy]
    rfl
  rw [hreal, hsim]
  refine (dist_map_le _ _ g).trans ((dist_pmfPi_le _ _ (fun _ ↦ ε) fun t ↦
    hP _ (padClass_separated hc hdum hdumX t) y).trans (le_of_eq ?_))
  simp

/-- **Receiver privacy of the lifted protocol.** The sender's lifted view is `k * ε`-close to the
product of the base simulators on the padded classes (computable from the sender's input). -/
theorem liftExec_receiver_private [Fintype SV] {simS : (Fin cap → α) → PMF SV} {ε : ℝ}
    (hP : P.ReceiverPrivate d δ simS ε) (hc : IsSeparatedColoring d δ X c)
    (hdum : IsSeparated d δ dummy) (hdumX : ∀ s i, 2 * δ < d (dummy s) (X i)) :
    dist ((liftExec P X c dummy y).map SharedSepFPSI.liftSenderView)
      (pmfPi fun t ↦ simS (padClass X c dummy t)) ≤ k * ε := by
  have hreal : (liftExec P X c dummy y).map SharedSepFPSI.liftSenderView =
      pmfPi fun t ↦ (P.run (padClass X c dummy t) y).map Prod.fst :=
    pmfPi_map_pi _ fun _ ↦ Prod.fst
  rw [hreal]
  refine (dist_pmfPi_le _ _ (fun _ ↦ ε) fun t ↦
    hP _ (padClass_separated hc hdum hdumX t) y).trans (le_of_eq ?_)
  simp

/-- **No multiplicity leakage.** Two sender inputs (of possibly different sizes, conflict
graphs and class sizes) with the same ideal output at `y` induce receiver views within
`2 * (k * ε)` of each other. -/
theorem liftExec_receiverView_dist_le [Fintype RV] {simR : α → PMF RV} {ε : ℝ}
    (hP : P.SenderPrivate d δ simR ε) (hc : IsSeparatedColoring d δ X c)
    (hcap : ∀ t, (Finset.univ.filter fun i ↦ c i = t).card ≤ cap) (hdum : IsSeparated d δ dummy)
    (hdumX : ∀ s i, 2 * δ < d (dummy s) (X i)) (hy : ∀ s, δ < d y (dummy s))
    {n' : ℕ} {X' : Fin n' → α} {c' : Fin n' → Fin k} {dummy' : Fin cap → α}
    (hc' : IsSeparatedColoring d δ X' c')
    (hcap' : ∀ t, (Finset.univ.filter fun i ↦ c' i = t).card ≤ cap)
    (hdum' : IsSeparated d δ dummy') (hdumX' : ∀ s i, 2 * δ < d (dummy' s) (X' i))
    (hy' : ∀ s, δ < d y (dummy' s)) (hbit : fuzzyBit d δ X y = fuzzyBit d δ X' y) :
    dist ((liftExec P X c dummy y).map P.liftReceiverView)
      ((liftExec P X' c' dummy' y).map P.liftReceiverView) ≤ 2 * (k * ε) := by
  have h1 := liftExec_sender_private hP hc hcap hdum hdumX hy
  have h2 := liftExec_sender_private hP hc' hcap' hdum' hdumX' hy'
  rw [← hbit] at h2
  linarith [dist_triangle_right ((liftExec P X c dummy y).map P.liftReceiverView)
    ((liftExec P X' c' dummy' y).map P.liftReceiverView)
    ((pmfPi fun _ : Fin k ↦ simR y).map fun r ↦ (r, fuzzyBit d δ X y))]

end Lifting

/-! ### 7. The SJK '26 `ρ`-lifting compiler -/

section Compiler

variable {α SV RV : Type*} {n cap ρ : ℕ} {d : SymmDist α} {δ : ℕ} {X : Fin n → α}
  {dummy : Fin cap → α} {y : α}

/-- **The `ρ`-lifting compiler.** Greedily color the `ρ`-low-density sender set with `ρ + 1`
colors, pad each `2δ`-separated color class to the public size `cap`, run one base instance per
class, and combine the `ρ + 1` shared match bits by an oblivious OR (`SharedSepFPSI.liftOut`). -/
noncomputable def liftSeparatedFPSI (P : SharedSepFPSI α SV RV cap) (d : SymmDist α) (δ ρ : ℕ)
    (X : Fin n → α) (dummy : Fin cap → α) (y : α) : PMF (Fin (ρ + 1) → SV × RV) :=
  liftExec P X (lowDensityColoring d δ ρ X) dummy y

variable {P : SharedSepFPSI α SV RV cap}

/-- **Correctness of the compiler.** False positives `≤ (ρ + 1) * εfp`, false negatives `≤ εfn`
(in particular `≤ (ρ + 1) * εfn`, and `0` when the base has no false negatives). -/
theorem liftSeparatedFPSI_correct {εfp εfn : ℝ≥0∞} (hP : P.Correct d δ εfp εfn)
    (hlow : IsLowDensity d δ ρ X)
    (hcap : ∀ t, (Finset.univ.filter fun i ↦ lowDensityColoring d δ ρ X i = t).card ≤ cap)
    (hdum : IsSeparated d δ dummy) (hdumX : ∀ s i, 2 * δ < d (dummy s) (X i))
    (hy : ∀ s, δ < d y (dummy s)) :
    (fuzzyBit d δ X y = false → (liftSeparatedFPSI P d δ ρ X dummy y).toOuterMeasure
      {v | P.liftOut v = true} ≤ (ρ + 1) * εfp) ∧
    (fuzzyBit d δ X y = true → (liftSeparatedFPSI P d δ ρ X dummy y).toOuterMeasure
      {v | P.liftOut v = false} ≤ εfn) := by
  have h := liftExec_correct hP (lowDensityColoring_separated hlow) hcap hdum hdumX hy
  push_cast at h
  exact h

/-- **Exact output of the compiler** over a perfectly correct base: `y ∈ output ↔ ∃ i, d y (X i)
≤ δ` on every execution. -/
theorem liftSeparatedFPSI_liftOut_iff (hP : P.Correct d δ 0 0) (hlow : IsLowDensity d δ ρ X)
    (hcap : ∀ t, (Finset.univ.filter fun i ↦ lowDensityColoring d δ ρ X i = t).card ≤ cap)
    (hdum : IsSeparated d δ dummy) (hdumX : ∀ s i, 2 * δ < d (dummy s) (X i))
    (hy : ∀ s, δ < d y (dummy s)) {v : Fin (ρ + 1) → SV × RV}
    (hv : v ∈ (liftSeparatedFPSI P d δ ρ X dummy y).support) :
    P.liftOut v = true ↔ ∃ i, d y (X i) ≤ δ :=
  liftExec_liftOut_iff_of_perfect hP (lowDensityColoring_separated hlow) hcap hdum hdumX hy hv

/-- **Sender privacy of the compiler**: distance `≤ (ρ + 1) * ε` from a simulator that sees
only `y` and the ideal output bit. -/
theorem liftSeparatedFPSI_sender_private [Fintype RV] {simR : α → PMF RV} {ε : ℝ}
    (hP : P.SenderPrivate d δ simR ε) (hlow : IsLowDensity d δ ρ X)
    (hcap : ∀ t, (Finset.univ.filter fun i ↦ lowDensityColoring d δ ρ X i = t).card ≤ cap)
    (hdum : IsSeparated d δ dummy) (hdumX : ∀ s i, 2 * δ < d (dummy s) (X i))
    (hy : ∀ s, δ < d y (dummy s)) :
    dist ((liftSeparatedFPSI P d δ ρ X dummy y).map P.liftReceiverView)
      ((pmfPi fun _ : Fin (ρ + 1) ↦ simR y).map fun r ↦ (r, fuzzyBit d δ X y)) ≤
        (ρ + 1) * ε := by
  have h := liftExec_sender_private hP (lowDensityColoring_separated hlow) hcap hdum hdumX hy
  push_cast at h
  exact h

/-- **Receiver privacy of the compiler**: distance `≤ (ρ + 1) * ε` from the product of the base
sender simulators on the padded classes. -/
theorem liftSeparatedFPSI_receiver_private [Fintype SV] {simS : (Fin cap → α) → PMF SV} {ε : ℝ}
    (hP : P.ReceiverPrivate d δ simS ε) (hlow : IsLowDensity d δ ρ X)
    (hdum : IsSeparated d δ dummy) (hdumX : ∀ s i, 2 * δ < d (dummy s) (X i)) :
    dist ((liftSeparatedFPSI P d δ ρ X dummy y).map SharedSepFPSI.liftSenderView)
      (pmfPi fun t ↦ simS (padClass X (lowDensityColoring d δ ρ X) dummy t)) ≤ (ρ + 1) * ε := by
  have h := liftExec_receiver_private (y := y) hP (lowDensityColoring_separated hlow) hdum hdumX
  push_cast at h
  exact h

end Compiler

/-! ### 8. The ideal secret-shared base protocol -/

section IdealBase

variable {α : Type*}

/-- The ideal secret-shared separated FPSI: the sender receives a uniform bit `s` and the
receiver receives `s ⊕ [∃ k, d y (S k) ≤ δ]`. -/
noncomputable def idealShared (d : SymmDist α) (δ cap : ℕ) : SharedSepFPSI α Bool Bool cap where
  run S y := (uniformOfFintype Bool).map fun s ↦ (s, xor s (fuzzyBit d δ S y))
  shareS := id
  shareR := id

private theorem map_xor_uniform (b : Bool) :
    (uniformOfFintype Bool).map (fun s ↦ xor s b) = uniformOfFintype Bool := by
  cases b
  · simp only [Bool.xor_false]
    exact PMF.map_id _
  · ext x
    cases x <;> simp [PMF.map_apply, uniformOfFintype_apply]

variable {d : SymmDist α} {δ cap : ℕ}

/-- The ideal base protocol is perfectly correct. -/
theorem idealShared_correct : (idealShared (cap := cap) d δ).Correct d δ 0 0 := by
  intro S _ y
  refine ⟨fun hb ↦ le_of_eq ?_, fun hb ↦ le_of_eq ?_⟩ <;>
  · refine (PMF.toOuterMeasure_apply_eq_zero_iff _ _).2 (Set.disjoint_left.2 fun v hv hv' ↦ ?_)
    simp only [idealShared, PMF.support_map, Set.mem_image] at hv
    obtain ⟨s, -, rfl⟩ := hv
    simp [SharedSepFPSI.out, idealShared, hb] at hv'

/-- The ideal base protocol is perfectly sender-private (uniform receiver simulator). -/
theorem idealShared_senderPrivate :
    (idealShared (cap := cap) d δ).SenderPrivate d δ (fun _ ↦ uniformOfFintype Bool) 0 := by
  intro S _ y
  refine le_of_eq (dist_eq_zero.2 ?_)
  change PMF.map _ (PMF.map _ (uniformOfFintype Bool)) = _
  generalize fuzzyBit d δ S y = b
  have hf : (fun v : Bool × Bool ↦ (v.2, (idealShared (cap := cap) d δ).out v)) ∘
      (fun s ↦ (s, xor s b)) = (fun r ↦ (r, b)) ∘ (fun s ↦ xor s b) := by
    funext s
    cases s <;> cases b <;> rfl
  rw [PMF.map_comp, hf, ← PMF.map_comp, map_xor_uniform]

/-- The ideal base protocol is perfectly receiver-private (uniform sender simulator). -/
theorem idealShared_receiverPrivate :
    (idealShared (cap := cap) d δ).ReceiverPrivate d δ (fun _ ↦ uniformOfFintype Bool) 0 := by
  intro S _ y
  refine le_of_eq (dist_eq_zero.2 ?_)
  simp only [idealShared, PMF.map_comp]
  exact PMF.map_id _

end IdealBase

/-! ### 9. Concrete non-vacuity witness -/

/-- **Non-vacuity witness** for `X = [0, 1, 2, 10]` on `ℤ` with `δ = 1`, `ρ = 2`: `X` is
`2`-low-density, `{0, 1, 2}` is a `3`-clique of the conflict graph, the greedy coloring is
`[0, 1, 2, 0]` with separated classes of size `≤ cap = 2`, no separated `2`-coloring exists,
both failure modes are visible (`gridCell 3 0 = gridCell 3 1`, multiplicities `2` vs `1` with
equal ideal outputs), and the compiler over the ideal base with dummies `[100, 110]` outputs
exactly `[∃ i, |y - X i| ≤ 1]` with a perfectly simulatable receiver view for `|y| ≤ 50`. -/
theorem witness_sjk26_overlap_rho2 :
    IsLowDensity SymmDist.intAbs 1 2 ![0, 1, 2, 10] ∧
    (conflictGraph SymmDist.intAbs 1 ![0, 1, 2, 10]).IsNClique 3 {0, 1, 2} ∧
    lowDensityColoring SymmDist.intAbs 1 2 ![(0 : ℤ), 1, 2, 10] = ![0, 1, 2, 0] ∧
    IsSeparatedColoring SymmDist.intAbs 1 ![0, 1, 2, 10]
      (lowDensityColoring SymmDist.intAbs 1 2 ![(0 : ℤ), 1, 2, 10]) ∧
    (∀ t, (Finset.univ.filter fun i ↦
      lowDensityColoring SymmDist.intAbs 1 2 ![(0 : ℤ), 1, 2, 10] i = t).card ≤ 2) ∧
    (¬ ∃ c : Fin 4 → Fin 2, IsSeparatedColoring SymmDist.intAbs 1 ![0, 1, 2, 10] c) ∧
    gridCell 3 0 = gridCell 3 1 ∧
    fuzzyInter SymmDist.intAbs 1 ![0, 1] {0} = fuzzyInter SymmDist.intAbs 1 ![0, 10] {0} ∧
    matchCount SymmDist.intAbs 1 ![0, 1] 0 = 2 ∧ matchCount SymmDist.intAbs 1 ![0, 10] 0 = 1 ∧
    ∀ y : ℤ, y.natAbs ≤ 50 →
      (∀ v ∈ (liftSeparatedFPSI (idealShared SymmDist.intAbs 1 2) SymmDist.intAbs 1 2
          ![0, 1, 2, 10] ![100, 110] y).support,
        (idealShared SymmDist.intAbs 1 2).liftOut v = true ↔
          ∃ i, SymmDist.intAbs y (![0, 1, 2, 10] i) ≤ 1) ∧
      (liftSeparatedFPSI (idealShared SymmDist.intAbs 1 2) SymmDist.intAbs 1 2
          ![0, 1, 2, 10] ![100, 110] y).map (idealShared SymmDist.intAbs 1 2).liftReceiverView =
        (pmfPi fun _ : Fin 3 ↦ uniformOfFintype Bool).map
          fun r ↦ (r, fuzzyBit SymmDist.intAbs 1 ![0, 1, 2, 10] y) := by
  have hlow : IsLowDensity SymmDist.intAbs 1 2 ![(0 : ℤ), 1, 2, 10] :=
    isLowDensity_iff.2 (by decide)
  have hclq : (conflictGraph SymmDist.intAbs 1 ![(0 : ℤ), 1, 2, 10]).IsNClique 3 {0, 1, 2} := by
    decide
  have hcap : ∀ t, (Finset.univ.filter fun i ↦
      lowDensityColoring SymmDist.intAbs 1 2 ![(0 : ℤ), 1, 2, 10] i = t).card ≤ 2 := by decide
  have hdum : IsSeparated SymmDist.intAbs 1 ![(100 : ℤ), 110] := by
    unfold IsSeparated
    decide
  have hdumX : ∀ s i, 2 * 1 < SymmDist.intAbs (![(100 : ℤ), 110] s) (![0, 1, 2, 10] i) := by
    decide
  refine ⟨hlow, hclq, by decide, lowDensityColoring_separated hlow, hcap,
    chromatic_lower_bound_clique hclq, by decide, by decide, by decide, by decide,
    fun y hy ↦ ?_⟩
  have hyd : ∀ s, 1 < SymmDist.intAbs y (![(100 : ℤ), 110] s) := by
    intro s
    fin_cases s <;> simp [SymmDist.intAbs_apply] <;> omega
  refine ⟨fun v hv ↦ liftSeparatedFPSI_liftOut_iff idealShared_correct hlow hcap hdum hdumX hyd hv,
    dist_le_zero.1 ?_⟩
  have h := liftSeparatedFPSI_sender_private idealShared_senderPrivate hlow hcap hdum hdumX hyd
  simpa using h

end PaperLib.InformationTheory.Cryptography.PrivateSetIntersection.LowDensityLifting
