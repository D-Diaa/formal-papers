module

public import PaperLib.Combinatorics.ImpartialGame.Grundy

/-!
# Impartial Normal-Play Games with Blocking Maneuvers

This module extends the impartial normal-play game theory on `Digraph V` with `b`-blocking
maneuvers (Larsson's `k`-blocking impartial games `W^k` with `b = k - 1`). Before the next player
moves from position `s`, the previous player may declare a finite subset `B : Finset V` of at most
`b` options as forbidden for the upcoming turn; blocking maneuvers are forgotten on subsequent
turns.

1. **Blocking P- and N-positions**:
   - `Digraph.IsBlockingPPosition` and `Digraph.IsBlockingNPosition` defined by well-founded
     recursion along `flip G.Adj`, with `Digraph.isBlockingPPosition_iff`,
     `Digraph.isBlockingNPosition_iff_not_isBlockingPPosition`,
     `Digraph.isBlockingPPosition_of_isSink`, `Digraph.isBlockingPPosition_zero_iff` (recovering
     `Digraph.IsPPosition` at `b = 0`), and the cardinality characterization
     `Digraph.isBlockingPPosition_iff_card_filter_le` on out-locally finite digraphs.
2. **Blocking kernel characterization and non-redundancy**:
   - `Digraph.isBlockingPPosition_iff_of_invariant` and `Digraph.isBlockingPPosition_iff_of_kernel`,
     together with specialized `b = 1` and `b = 2` kernel criteria
     (`Digraph.isBlockingPPosition_one_iff_of_kernel`,
     `Digraph.isBlockingPPosition_two_iff_of_kernel`);
   - `Digraph.isBlockingPPosition_ne_of_exact_witness`: if an N-position `s` has at most `b + 1`
     blocking P-options, deleting any edge `s → q` into a blocking P-option strictly alters the
     set of blocking P-positions.
3. **Concrete non-vacuity and sharpness witnesses**:
   - Explicit 4-vertex game digraph witnessing `IsBlockingPPosition` for `b = 1` versus
     `IsBlockingNPosition` for `b = 0`, and non-redundancy sharpness across `b = 0` and `b = 1`.

## Main declarations

- `Digraph.IsBlockingPPosition`, `Digraph.IsBlockingNPosition`, `Digraph.isBlockingPPosition_iff`,
  `Digraph.isBlockingNPosition_iff_not_isBlockingPPosition`, `Digraph.isBlockingPPosition_zero_iff`,
  `Digraph.isBlockingPPosition_iff_card_filter_le`
- `Digraph.isBlockingPPosition_iff_of_invariant`, `Digraph.isBlockingPPosition_iff_of_kernel`,
  `Digraph.isBlockingPPosition_one_iff_of_kernel`, `Digraph.isBlockingPPosition_two_iff_of_kernel`
- `Digraph.isBlockingPPosition_ne_of_exact_witness`, `Digraph.Iso.isBlockingPPosition_iff`
-/

@[expose] public section

open Function Relation Set

namespace Digraph

section BlockingPositions
variable {V : Type*}

/-- A position `s` in an impartial game digraph `G` is a **`b`-blocking P-position** (losing for
the next player to move when the previous player may block at most `b` options) if there exists a
finite blocking set `B` of cardinality at most `b` such that every unblocked option `t` of `s` is
not a `b`-blocking P-position. -/
def IsBlockingPPosition (G : Digraph V) (hwf : WellFounded (flip G.Adj)) (b : ℕ) : V → Prop :=
  hwf.fix fun s f ↦ ∃ B : Finset V, B.card ≤ b ∧ ∀ t : V, (h : G.Adj s t) → t ∉ B → ¬ f t h

/-- Definitional unfolding of `Digraph.IsBlockingPPosition`. -/
lemma isBlockingPPosition_def (G : Digraph V) (hwf : WellFounded (flip G.Adj)) (b : ℕ) (s : V) :
    G.IsBlockingPPosition hwf b s =
      ∃ B : Finset V, B.card ≤ b ∧
        ∀ t : V, G.Adj s t → t ∉ B → ¬ G.IsBlockingPPosition hwf b t := by
  conv_lhs => rw [IsBlockingPPosition, WellFounded.fix_eq]
  rfl

/-- A position `s` is a `b`-blocking P-position if and only if some subset `B` of at most `b`
vertices leaves no unblocked `b`-blocking P-position option. -/
@[grind =] theorem isBlockingPPosition_iff {G : Digraph V} {hwf : WellFounded (flip G.Adj)}
    {b : ℕ} {s : V} :
    G.IsBlockingPPosition hwf b s ↔
      ∃ B : Finset V, B.card ≤ b ∧
        ∀ t : V, G.Adj s t → t ∉ B → ¬ G.IsBlockingPPosition hwf b t := by
  rw [isBlockingPPosition_def]

/-- `Digraph.IsBlockingPPosition` is independent of the well-foundedness proof witness. -/
theorem isBlockingPPosition_congr {G : Digraph V} {hwf₁ hwf₂ : WellFounded (flip G.Adj)}
    {b : ℕ} (s : V) : G.IsBlockingPPosition hwf₁ b s = G.IsBlockingPPosition hwf₂ b s := rfl

/-- A position `s` is a **`b`-blocking N-position** (winning for the next player to move) if for
every blocking set `B` of cardinality at most `b`, some unblocked option `t` of `s` is a
`b`-blocking P-position. -/
def IsBlockingNPosition (G : Digraph V) (hwf : WellFounded (flip G.Adj)) (b : ℕ) (s : V) : Prop :=
  ∀ B : Finset V, B.card ≤ b → ∃ t : V, G.Adj s t ∧ t ∉ B ∧ G.IsBlockingPPosition hwf b t

/-- Definitional unfolding of `Digraph.IsBlockingNPosition`. -/
lemma isBlockingNPosition_def (G : Digraph V) (hwf : WellFounded (flip G.Adj)) (b : ℕ) (s : V) :
    G.IsBlockingNPosition hwf b s =
      ∀ B : Finset V, B.card ≤ b →
        ∃ t : V, G.Adj s t ∧ t ∉ B ∧ G.IsBlockingPPosition hwf b t := rfl

/-- A position `s` is a `b`-blocking N-position if and only if every blocking set of size at most
`b` leaves an unblocked `b`-blocking P-position option. -/
@[grind =] theorem isBlockingNPosition_iff {G : Digraph V} {hwf : WellFounded (flip G.Adj)}
    {b : ℕ} {s : V} :
    G.IsBlockingNPosition hwf b s ↔
      ∀ B : Finset V, B.card ≤ b →
        ∃ t : V, G.Adj s t ∧ t ∉ B ∧ G.IsBlockingPPosition hwf b t := .rfl

/-- A position is a `b`-blocking N-position if and only if it is not a `b`-blocking P-position. -/
theorem isBlockingNPosition_iff_not_isBlockingPPosition {G : Digraph V}
    {hwf : WellFounded (flip G.Adj)} {b : ℕ} {s : V} :
    G.IsBlockingNPosition hwf b s ↔ ¬ G.IsBlockingPPosition hwf b s := by
  rw [isBlockingNPosition_iff, isBlockingPPosition_iff]
  push Not
  rfl

/-- Every sink (terminal position) is a `b`-blocking P-position for every blocking bound `b`. -/
theorem isBlockingPPosition_of_isSink {G : Digraph V} {hwf : WellFounded (flip G.Adj)}
    {b : ℕ} {s : V} (hs : G.IsSink s) : G.IsBlockingPPosition hwf b s :=
  isBlockingPPosition_iff.mpr ⟨∅, Nat.zero_le b, fun t hst _ ↦ (hs t hst).elim⟩

/- Note on monotonicity in `b`: increasing `b` helps the blocker at `s` but also helps the
opponent on subsequent moves; at `b = 0` vs `b = 1` parity can flip, whereas `b = 0` recovers
classical `Digraph.IsPPosition`. -/

/-- For `b = 0` (no blocking maneuvers permitted), `IsBlockingPPosition` coincides with
`Digraph.IsPPosition`. -/
@[simp] theorem isBlockingPPosition_zero_iff {G : Digraph V} {hwf : WellFounded (flip G.Adj)}
    {s : V} : G.IsBlockingPPosition hwf 0 s ↔ G.IsPPosition hwf s := by
  induction s using hwf.induction with
  | h s ih =>
    rw [isBlockingPPosition_iff, Digraph.isPPosition_iff]
    constructor
    · rintro ⟨B, hB, h⟩ t hst
      have hB0 : B = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hB)
      subst hB0
      exact (ih t hst).not.mp (h t hst (Finset.notMem_empty t))
    · intro h
      refine ⟨∅, le_rfl, fun t hst _ ↦ ?_⟩
      exact (ih t hst).not.mpr (h t hst)

/-- On an out-locally finite game digraph, `s` is a `b`-blocking P-position if and only if at
most `b` legal options of `s` are `b`-blocking P-positions. -/
theorem isBlockingPPosition_iff_card_filter_le {G : Digraph V} {hwf : WellFounded (flip G.Adj)}
    (hfin : G.IsOutLocallyFinite) {b : ℕ} {s : V} :
    G.IsBlockingPPosition hwf b s ↔
      @Finset.card V (@Finset.filter V (G.IsBlockingPPosition hwf b)
        (Classical.decPred _) (hfin s).toFinset) ≤ b := by
  classical
  rw [isBlockingPPosition_iff]
  set P : Finset V := (hfin s).toFinset.filter (G.IsBlockingPPosition hwf b)
  constructor
  · rintro ⟨B, hB, h⟩
    have hsub : P ⊆ B := by
      intro t ht
      rw [Finset.mem_filter, Set.Finite.mem_toFinset, mem_outNeighborSet_iff] at ht
      by_contra htB
      exact h t ht.1 htB ht.2
    exact (Finset.card_le_card hsub).trans hB
  · intro hcard
    refine ⟨P, hcard, fun t hst htP ↦ ?_⟩
    rw [Finset.mem_filter, Set.Finite.mem_toFinset, mem_outNeighborSet_iff] at htP
    push Not at htP
    exact htP hst

end BlockingPositions

/-- Digraph isomorphisms preserve and reflect `b`-blocking P-positions. -/
theorem Iso.isBlockingPPosition_iff {V W : Type*} {G : Digraph V} {H : Digraph W} (φ : G.Iso H)
    (hwfG : WellFounded (flip G.Adj)) (hwfH : WellFounded (flip H.Adj)) (b : ℕ) (s : V) :
    H.IsBlockingPPosition hwfH b (φ s) ↔ G.IsBlockingPPosition hwfG b s := by
  classical
  refine hwfG.induction
    (C := fun s ↦ H.IsBlockingPPosition hwfH b (φ s) ↔ G.IsBlockingPPosition hwfG b s)
    s fun s ih ↦ ?_
  rw [Digraph.isBlockingPPosition_iff, Digraph.isBlockingPPosition_iff]
  constructor
  · rintro ⟨B, hB, h⟩
    refine ⟨B.preimage φ.toEquiv φ.injective.injOn, ?_, fun t hst htB ↦ ?_⟩
    · exact (Finset.card_preimage _ _ _).le.trans ((Finset.card_filter_le _ _).trans hB)
    · have htB' : φ t ∉ B := fun hmem ↦ htB (Finset.mem_preimage.mpr hmem)
      exact (ih t hst).not.mp (h (φ t) (φ.map_rel_iff.mpr hst) htB')
  · rintro ⟨B, hB, h⟩
    refine ⟨B.map φ.toEmbedding, (Finset.card_map _).le.trans hB, fun u hsu huB ↦ ?_⟩
    obtain ⟨t, rfl⟩ := φ.surjective u
    have hst : G.Adj s t := φ.map_rel_iff.mp hsu
    have htB : t ∉ B := fun hmem ↦ huB (Finset.mem_map_of_mem _ hmem)
    exact (ih t hst).not.mpr (h t hst htB)

section BlockingKernel
variable {V : Type*}

/-- **Relative Blocking Kernel Characterization.** On a forward-invariant vertex set `D`, if a
predicate `K : V → Prop` is `b`-blocking stable (for every `s ∈ D` with `K s`, some set `B` of
size `≤ b` blocks all options of `s` satisfying `K`) and `b`-blocking absorbing (for every
`s ∈ D` with `¬ K s`, every set `B` of size `≤ b` leaves some unblocked option of `s` satisfying
`K`), then `G.IsBlockingPPosition hwf b` agrees with `K` on `D`. -/
theorem isBlockingPPosition_iff_of_invariant {G : Digraph V} (hwf : WellFounded (flip G.Adj))
    {D : Set V} {K : V → Prop} (b : ℕ)
    (hD : ∀ ⦃s t : V⦄, s ∈ D → G.Adj s t → t ∈ D)
    (hstab : ∀ ⦃s : V⦄, s ∈ D → K s →
      ∃ B : Finset V, B.card ≤ b ∧ ∀ t : V, G.Adj s t → t ∉ B → ¬ K t)
    (habsorb : ∀ ⦃s : V⦄, s ∈ D → ¬ K s →
      ∀ B : Finset V, B.card ≤ b → ∃ t : V, G.Adj s t ∧ t ∉ B ∧ K t)
    {s : V} (hs : s ∈ D) :
    G.IsBlockingPPosition hwf b s ↔ K s := by
  induction s using hwf.induction with
  | h s ih =>
    rw [isBlockingPPosition_iff]
    constructor
    · rintro ⟨B, hB, h⟩
      by_contra hns
      obtain ⟨t, hst, htB, hKt⟩ := habsorb hs hns B hB
      exact h t hst htB ((ih t hst (hD hs hst)).mpr hKt)
    · intro hKs
      obtain ⟨B, hB, h⟩ := hstab hs hKs
      refine ⟨B, hB, fun t hst htB hPt ↦ ?_⟩
      exact h t hst htB ((ih t hst (hD hs hst)).mp hPt)

/-- **Global Blocking Kernel Theorem.** If `K : V → Prop` is globally `b`-blocking stable and
`b`-blocking absorbing on `G`, then `G.IsBlockingPPosition hwf b s ↔ K s` for all `s : V`. -/
theorem isBlockingPPosition_iff_of_kernel {G : Digraph V} (hwf : WellFounded (flip G.Adj))
    {K : V → Prop} (b : ℕ)
    (hstab : ∀ s : V, K s →
      ∃ B : Finset V, B.card ≤ b ∧ ∀ t : V, G.Adj s t → t ∉ B → ¬ K t)
    (habsorb : ∀ s : V, ¬ K s →
      ∀ B : Finset V, B.card ≤ b → ∃ t : V, G.Adj s t ∧ t ∉ B ∧ K t)
    (s : V) :
    G.IsBlockingPPosition hwf b s ↔ K s :=
  isBlockingPPosition_iff_of_invariant hwf b (D := Set.univ) (fun _ _ _ _ ↦ Set.mem_univ _)
    (fun u _ ↦ hstab u) (fun u _ ↦ habsorb u) (Set.mem_univ s)

/-- Ergonomic `1`-blocking kernel criterion (for `W^2`, where at most one option is blocked):
`K` coincides with `IsBlockingPPosition G hwf 1` whenever every `K`-position has at most one
`K`-option and every non-`K`-position has at least two distinct `K`-options. -/
theorem isBlockingPPosition_one_iff_of_kernel {G : Digraph V} (hwf : WellFounded (flip G.Adj))
    {K : V → Prop}
    (hstab : ∀ s : V, K s → ∃ t₀ : V, ∀ t : V, G.Adj s t → K t → t = t₀)
    (habsorb : ∀ s : V, ¬ K s →
      ∃ t₁ t₂ : V, t₁ ≠ t₂ ∧ G.Adj s t₁ ∧ K t₁ ∧ G.Adj s t₂ ∧ K t₂)
    (s : V) :
    G.IsBlockingPPosition hwf 1 s ↔ K s := by
  classical
  refine isBlockingPPosition_iff_of_kernel hwf 1 (fun u hu ↦ ?_) (fun u hu B hB ↦ ?_) s
  · obtain ⟨t₀, ht₀⟩ := hstab u hu
    refine ⟨{t₀}, Finset.card_singleton t₀ ▸ le_rfl, fun t hut htB hKt ↦ ?_⟩
    exact htB (Finset.mem_singleton.mpr (ht₀ t hut hKt))
  · obtain ⟨t₁, t₂, hne, h1, hK1, h2, hK2⟩ := habsorb u hu
    by_cases ht₁ : t₁ ∈ B
    · have ht₂ : t₂ ∉ B := by
        intro hmem
        have hpair : ({t₁, t₂} : Finset V) ⊆ B := by
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> assumption
        have hcard : ({t₁, t₂} : Finset V).card ≤ B.card := Finset.card_le_card hpair
        rw [Finset.card_pair hne] at hcard
        omega
      exact ⟨t₂, h2, ht₂, hK2⟩
    · exact ⟨t₁, h1, ht₁, hK1⟩

/-- Ergonomic `2`-blocking kernel criterion (for `W^3`, where at most two options are blocked):
`K` coincides with `IsBlockingPPosition G hwf 2` whenever every `K`-position has at most two
`K`-options and every non-`K`-position has at least three pairwise distinct `K`-options. -/
theorem isBlockingPPosition_two_iff_of_kernel {G : Digraph V} (hwf : WellFounded (flip G.Adj))
    {K : V → Prop}
    (hstab : ∀ s : V, K s → ∃ t₁ t₂ : V, ∀ t : V, G.Adj s t → K t → t = t₁ ∨ t = t₂)
    (habsorb : ∀ s : V, ¬ K s →
      ∃ t₁ t₂ t₃ : V, t₁ ≠ t₂ ∧ t₁ ≠ t₃ ∧ t₂ ≠ t₃ ∧
        G.Adj s t₁ ∧ K t₁ ∧ G.Adj s t₂ ∧ K t₂ ∧ G.Adj s t₃ ∧ K t₃)
    (s : V) :
    G.IsBlockingPPosition hwf 2 s ↔ K s := by
  classical
  refine isBlockingPPosition_iff_of_kernel hwf 2 (fun u hu ↦ ?_) (fun u hu B hB ↦ ?_) s
  · obtain ⟨t₁, t₂, ht⟩ := hstab u hu
    refine ⟨{t₁, t₂}, Finset.card_le_two, fun t hut htB hKt ↦ ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at htB
    rcases ht t hut hKt with rfl | rfl
    · exact htB.1 rfl
    · exact htB.2 rfl
  · obtain ⟨t₁, t₂, t₃, h12, h13, h23, ha1, hK1, ha2, hK2, ha3, hK3⟩ := habsorb u hu
    by_cases ht₁ : t₁ ∈ B
    · by_cases ht₂ : t₂ ∈ B
      · have ht₃ : t₃ ∉ B := by
          intro hmem
          have hsub : ({t₁, t₂, t₃} : Finset V) ⊆ B := by
            intro x hx
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl | rfl <;> assumption
          have hcard : ({t₁, t₂, t₃} : Finset V).card ≤ B.card := Finset.card_le_card hsub
          have h3 : ({t₁, t₂, t₃} : Finset V).card = 3 := by
            rw [Finset.card_insert_of_notMem, Finset.card_pair h23]
            simp [h12, h13]
          omega
        exact ⟨t₃, ha3, ht₃, hK3⟩
      · exact ⟨t₂, ha2, ht₂, hK2⟩
    · exact ⟨t₁, ha1, ht₁, hK1⟩

/-- **Blocking Non-Redundancy Criterion.** Let `G'` be obtained from `G` by restricting legal
moves (`∀ u v, G'.Adj u v → G.Adj u v`). If a `b`-blocking N-position `s` of `G` has at most
`b + 1` options in `G.IsBlockingPPosition hwf b` (captured by a finite superset `B` of size
`≤ b + 1`), and at least one `q ∈ B` has its edge `s → q` removed in `G'` (`G.Adj s q` and
`¬ G'.Adj s q`), then removing those edges strictly changes the set of `b`-blocking
P-positions (`G.IsBlockingPPosition hwf b ≠ G'.IsBlockingPPosition hwf' b`). -/
theorem isBlockingPPosition_ne_of_exact_witness {G G' : Digraph V}
    (hwf : WellFounded (flip G.Adj)) (hwf' : WellFounded (flip G'.Adj))
    (hle : ∀ u v : V, G'.Adj u v → G.Adj u v) (b : ℕ) {s : V}
    (hsN : G.IsBlockingNPosition hwf b s)
    (hB : ∃ B : Finset V, B.card ≤ b + 1 ∧
      (∀ t : V, G.Adj s t → G.IsBlockingPPosition hwf b t → t ∈ B) ∧
      ∃ q ∈ B, G.Adj s q ∧ ¬ G'.Adj s q) :
    G.IsBlockingPPosition hwf b ≠ G'.IsBlockingPPosition hwf' b := by
  classical
  intro heq
  obtain ⟨B, hBcard, hBcov, q, hqB, _, hnq⟩ := hB
  have hPs' : G'.IsBlockingPPosition hwf' b s := by
    rw [isBlockingPPosition_iff]
    refine ⟨B.erase q, ?_, fun t hst' htB hPt' ↦ ?_⟩
    · have h1 : (B.erase q).card = B.card - 1 := Finset.card_erase_of_mem hqB
      omega
    · have htq : t ≠ q := fun h ↦ hnq (h ▸ hst')
      have htB0 : t ∉ B := fun hmem ↦ htB (Finset.mem_erase.mpr ⟨htq, hmem⟩)
      have hPt : G.IsBlockingPPosition hwf b t := heq ▸ hPt'
      exact htB0 (hBcov t (hle s t hst') hPt)
  have hPs : G.IsBlockingPPosition hwf b s := heq ▸ hPs'
  exact (isBlockingNPosition_iff_not_isBlockingPPosition.mp hsN) hPs

end BlockingKernel

/-! ### Concrete non-vacuity and sharpness witnesses -/

section Examples

/-- Concrete 4-vertex game digraph for non-vacuity and non-redundancy witnesses
(`3 → 1`, `3 → 2`). -/
def witnessBlockingDigraph : Digraph (Fin 4) where
  Adj u v := u = 3 ∧ (v = 1 ∨ v = 2)

/-- Reverse move relation of `witnessBlockingDigraph` is well-founded. -/
theorem witnessBlockingDigraph_wellFounded :
    WellFounded (flip witnessBlockingDigraph.Adj) :=
  wellFounded_flip_of_measure (f := fun x : Fin 4 ↦ x.val) fun {u v} huv ↦ by
    rcases huv with ⟨rfl, rfl | rfl⟩ <;> decide

/-- Subdigraph of `witnessBlockingDigraph` obtained by deleting edge `3 → 2`. -/
def witnessBlockingSubDigraph : Digraph (Fin 4) where
  Adj u v := u = 3 ∧ v = 1

/-- Reverse move relation of `witnessBlockingSubDigraph` is well-founded. -/
theorem witnessBlockingSubDigraph_wellFounded :
    WellFounded (flip witnessBlockingSubDigraph.Adj) :=
  wellFounded_flip_of_measure (f := fun x : Fin 4 ↦ x.val) fun {u v} huv ↦ by
    rcases huv with ⟨rfl, rfl⟩; decide

/-- Non-vacuity and sharpness witness on `Fin 4`: vertices `1` and `2` are sinks (hence P-positions
for every blocking bound), so vertex `3` (with options `1` and `2`) is a `1`-blocking N-position
and a `2`-blocking P-position; deleting edge `3 → 2` turns `3` into a `1`-blocking P-position via
`isBlockingPPosition_ne_of_exact_witness`. -/
theorem witnessBlocking_nonvacuity_and_sharpness :
    witnessBlockingDigraph.IsBlockingNPosition witnessBlockingDigraph_wellFounded 1 3 ∧
      witnessBlockingDigraph.IsBlockingPPosition witnessBlockingDigraph_wellFounded 2 3 ∧
      witnessBlockingDigraph.IsBlockingPPosition witnessBlockingDigraph_wellFounded 1 ≠
        witnessBlockingSubDigraph.IsBlockingPPosition witnessBlockingSubDigraph_wellFounded 1 := by
  have hwf := witnessBlockingDigraph_wellFounded
  have hwf' := witnessBlockingSubDigraph_wellFounded
  have h1P : ∀ b, witnessBlockingDigraph.IsBlockingPPosition hwf b 1 := fun _ ↦
    isBlockingPPosition_of_isSink (fun v hv ↦ absurd hv.1 (by decide))
  have h2P : ∀ b, witnessBlockingDigraph.IsBlockingPPosition hwf b 2 := fun _ ↦
    isBlockingPPosition_of_isSink (fun v hv ↦ absurd hv.1 (by decide))
  have h3N1 : witnessBlockingDigraph.IsBlockingNPosition hwf 1 3 := by
    intro B hB
    by_cases h1B : (1 : Fin 4) ∈ B
    · have h2B : (2 : Fin 4) ∉ B := by
        intro hmem
        have hsub : ({1, 2} : Finset (Fin 4)) ⊆ B := by
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> assumption
        have hcard : ({1, 2} : Finset (Fin 4)).card ≤ B.card := Finset.card_le_card hsub
        rw [Finset.card_pair (by decide)] at hcard
        omega
      exact ⟨2, ⟨rfl, .inr rfl⟩, h2B, h2P 1⟩
    · exact ⟨1, ⟨rfl, .inl rfl⟩, h1B, h1P 1⟩
  have h3P2 : witnessBlockingDigraph.IsBlockingPPosition hwf 2 3 := by
    refine isBlockingPPosition_iff.mpr ⟨{1, 2}, Finset.card_le_two, fun t ht htB _ ↦ ?_⟩
    rcases ht with ⟨_, rfl | rfl⟩
    · exact htB (Finset.mem_insert_self 1 {2})
    · exact htB (Finset.mem_insert_of_mem (Finset.mem_singleton_self 2))
  have hne : witnessBlockingDigraph.IsBlockingPPosition hwf 1 ≠
      witnessBlockingSubDigraph.IsBlockingPPosition hwf' 1 := by
    refine isBlockingPPosition_ne_of_exact_witness hwf hwf'
      (fun u v huv ↦ ⟨huv.1, .inl huv.2⟩) 1 h3N1
      ⟨{1, 2}, Finset.card_le_two, fun t ht _ ↦ ?_,
        2, Finset.mem_insert_of_mem (Finset.mem_singleton_self 2),
        ⟨rfl, .inr rfl⟩, fun h ↦ absurd h.2 (by decide)⟩
    rcases ht with ⟨_, rfl | rfl⟩
    · exact Finset.mem_insert_self 1 {2}
    · exact Finset.mem_insert_of_mem (Finset.mem_singleton_self 2)
  exact ⟨h3N1, h3P2, hne⟩

end Examples

end Digraph
