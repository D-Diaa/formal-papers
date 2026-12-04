module

public import PaperLib.Combinatorics.Hypergraph.TightComponent
public import Mathlib.Order.LiminfLimsup

import Mathlib.Topology.MetricSpace.Pseudo.Lemmas

/-!
# Connected Fractional Matchings and Threshold Constants

This module develops the connected fractional matching predicates and asymptotic threshold
constants of Lo and Pfenninger (2023, Definition 19) for two-edge-coloured codegree-dense
`k`-uniform hypergraphs under standard Lean axioms:

1. **Single-component and two-component fractional matchings**
   (`namespace TauCeti.UniformHypergraph`): `HasSingleCompFracMatching H c β μ` and
   `HasTwoCompFracMatching H c β μ`, with `_def` / `@[simp, grind =] _iff` APIs, zero-weight
   existence, monotonicity, colour-swap symmetry, monochromatic tight-component characterizations,
   the double-counting upper bound `(k : ℝ) * μ ≤ |V|`, and the `β > 1` vanishing lemma.
2. **Connected matching thresholds and iterated `liminf` constants** (`namespace Combinatorics`):
   `connMatchThresholdOne k β ε n` ($\mu_k^1(\beta, \varepsilon, n)$),
   `connMatchThresholdTwo k β ε n` ($\mu_k^*(\beta, \varepsilon, n)$),
   `connMatchLimitOne k β` ($\mu_k^1(\beta)$), and `connMatchLimitTwo k β` ($\mu_k^*(\beta)$),
   with guarded nonemptiness and boundedness for all sufficiently large `n`, universal bounds
   `0 ≤ connMatchLimitOne k β ≤ connMatchLimitTwo k β ≤ 1 / k`, antitonicity in `β`, eventual
   lower-bound criteria (`le_connMatchLimitOne_of_eventually`,
   `le_connMatchLimitTwo_of_eventually`), exact vanishing for `1 < β`, and concrete `[Nontrivial]`
   separation witnesses.

## Main declarations

- `TauCeti.UniformHypergraph.HasSingleCompFracMatching`,
  `TauCeti.UniformHypergraph.HasTwoCompFracMatching`
- `Combinatorics.connMatchThresholdOne`, `Combinatorics.connMatchThresholdTwo`,
  `Combinatorics.connMatchLimitOne`, `Combinatorics.connMatchLimitTwo`
- `Combinatorics.connMatchThreshold_bounds_of_isCodegreeDense`,
  `Combinatorics.connMatchLimitOne_nonneg`,
  `Combinatorics.connMatchLimitOne_le_connMatchLimitTwo`,
  `Combinatorics.connMatchLimitTwo_le_inv`, `Combinatorics.connMatchLimitOne_le_inv`,
  `Combinatorics.connMatchLimitOne_anti`, `Combinatorics.connMatchLimitTwo_anti`,
  `Combinatorics.le_connMatchLimitOne_of_eventually`,
  `Combinatorics.le_connMatchLimitTwo_of_eventually`,
  `Combinatorics.connMatchLimitOne_eq_zero_of_one_lt`,
  `Combinatorics.connMatchLimitTwo_eq_zero_of_one_lt`,
  `Combinatorics.exists_nontrivial_connectedMatching_witnesses`
-/

public section

open Finset

namespace TauCeti.UniformHypergraph

open Combinatorics

/-! ### 1. Single-Component and Two-Component Fractional Matchings -/

section ConnectedFracMatching

variable {k : ℕ} {V : Type*} [DecidableEq V]

/-- A two-coloured `k`-uniform hypergraph `(H, c)` admits a **single-component `(β, μ)`-fractional
matching** if there is a fractional matching `φ` of `H` of total weight at least `μ` such that
every hyperedge `e ∈ H.edges` with `0 < φ e` satisfies `β ≤ φ e` and all such hyperedges are
tightly connected to a common hyperedge `e₀` inside a single colour class `H.colorClass c b`. -/
def HasSingleCompFracMatching (H : UniformHypergraph k V) (c : Finset V → Bool) (β μ : ℝ) : Prop :=
  ∃ φ : Finset V → ℝ, H.IsFracMatching φ ∧ μ ≤ H.fracMatchingWeight φ ∧
    (∀ e ∈ H.edges, 0 < φ e → β ≤ φ e) ∧
    ∃ (b : Bool) (e₀ : Finset V), ∀ e ∈ H.edges, 0 < φ e → (H.colorClass c b).TightlyConnected e₀ e

/-- Definitional unfolding of `H.HasSingleCompFracMatching c β μ`. -/
lemma hasSingleCompFracMatching_def (H : UniformHypergraph k V) (c : Finset V → Bool) (β μ : ℝ) :
    H.HasSingleCompFracMatching c β μ =
      (∃ φ : Finset V → ℝ, H.IsFracMatching φ ∧ μ ≤ H.fracMatchingWeight φ ∧
        (∀ e ∈ H.edges, 0 < φ e → β ≤ φ e) ∧
        ∃ (b : Bool) (e₀ : Finset V), ∀ e ∈ H.edges, 0 < φ e →
          (H.colorClass c b).TightlyConnected e₀ e) := by rfl

/-- Characterization of `H.HasSingleCompFracMatching c β μ`. -/
@[simp, grind =] lemma hasSingleCompFracMatching_iff {H : UniformHypergraph k V}
    {c : Finset V → Bool} {β μ : ℝ} :
    H.HasSingleCompFracMatching c β μ ↔
      ∃ φ : Finset V → ℝ, H.IsFracMatching φ ∧ μ ≤ H.fracMatchingWeight φ ∧
        (∀ e ∈ H.edges, 0 < φ e → β ≤ φ e) ∧
        ∃ (b : Bool) (e₀ : Finset V), ∀ e ∈ H.edges, 0 < φ e →
          (H.colorClass c b).TightlyConnected e₀ e :=
  Iff.rfl

/-- A two-coloured `k`-uniform hypergraph `(H, c)` admits a **two-component `(β, μ)`-fractional
matching** if there is a fractional matching `φ` of `H` of total weight at least `μ` such that
every hyperedge `e ∈ H.edges` with `0 < φ e` satisfies `β ≤ φ e` and lies in the tight component of
`e₀` in `H.colorClass c false` or the tight component of `e₁` in `H.colorClass c true`. -/
def HasTwoCompFracMatching (H : UniformHypergraph k V) (c : Finset V → Bool) (β μ : ℝ) : Prop :=
  ∃ φ : Finset V → ℝ, H.IsFracMatching φ ∧ μ ≤ H.fracMatchingWeight φ ∧
    (∀ e ∈ H.edges, 0 < φ e → β ≤ φ e) ∧
    ∃ e₀ e₁ : Finset V, ∀ e ∈ H.edges, 0 < φ e →
      (H.colorClass c false).TightlyConnected e₀ e ∨ (H.colorClass c true).TightlyConnected e₁ e

/-- Definitional unfolding of `H.HasTwoCompFracMatching c β μ`. -/
lemma hasTwoCompFracMatching_def (H : UniformHypergraph k V) (c : Finset V → Bool) (β μ : ℝ) :
    H.HasTwoCompFracMatching c β μ =
      (∃ φ : Finset V → ℝ, H.IsFracMatching φ ∧ μ ≤ H.fracMatchingWeight φ ∧
        (∀ e ∈ H.edges, 0 < φ e → β ≤ φ e) ∧
        ∃ e₀ e₁ : Finset V, ∀ e ∈ H.edges, 0 < φ e →
          (H.colorClass c false).TightlyConnected e₀ e ∨
            (H.colorClass c true).TightlyConnected e₁ e) := by rfl

/-- Characterization of `H.HasTwoCompFracMatching c β μ`. -/
@[simp, grind =] lemma hasTwoCompFracMatching_iff {H : UniformHypergraph k V}
    {c : Finset V → Bool} {β μ : ℝ} :
    H.HasTwoCompFracMatching c β μ ↔
      ∃ φ : Finset V → ℝ, H.IsFracMatching φ ∧ μ ≤ H.fracMatchingWeight φ ∧
        (∀ e ∈ H.edges, 0 < φ e → β ≤ φ e) ∧
        ∃ e₀ e₁ : Finset V, ∀ e ∈ H.edges, 0 < φ e →
          (H.colorClass c false).TightlyConnected e₀ e ∨
            (H.colorClass c true).TightlyConnected e₁ e :=
  Iff.rfl

private lemma isFracMatching_zero (H : UniformHypergraph k V) :
    H.IsFracMatching (fun _ ↦ 0) :=
  isFracMatching_iff.mpr ⟨fun _ ↦ le_rfl, fun _ _ ↦ rfl, fun _ ↦ by simp⟩

/-- Every two-coloured `k`-uniform hypergraph admits a single-component `(β, μ)`-fractional
matching for every `μ ≤ 0` (witnessed by the identically zero fractional matching). -/
theorem hasSingleCompFracMatching_zero (H : UniformHypergraph k V) (c : Finset V → Bool)
    (β : ℝ) {μ : ℝ} (hμ : μ ≤ 0) : H.HasSingleCompFracMatching c β μ := by
  refine ⟨fun _ ↦ 0, isFracMatching_zero H, ?_, fun _ _ h ↦ (lt_irrefl _ h).elim,
    false, ∅, fun _ _ h ↦ (lt_irrefl _ h).elim⟩
  rw [fracMatchingWeight_def, sum_const_zero]
  exact hμ

/-- Every single-component `(β, μ)`-fractional matching is in particular a two-component
`(β, μ)`-fractional matching. -/
theorem HasSingleCompFracMatching.hasTwoCompFracMatching {H : UniformHypergraph k V}
    {c : Finset V → Bool} {β μ : ℝ} (h : H.HasSingleCompFracMatching c β μ) :
    H.HasTwoCompFracMatching c β μ := by
  rcases h with ⟨φ, hφ, hwt, hβ, b, e₀, hconn⟩
  refine ⟨φ, hφ, hwt, hβ, ?_⟩
  cases b
  · exact ⟨e₀, ∅, fun e he hpos ↦ Or.inl (hconn e he hpos)⟩
  · exact ⟨∅, e₀, fun e he hpos ↦ Or.inr (hconn e he hpos)⟩

/-- Every two-coloured `k`-uniform hypergraph admits a two-component `(β, μ)`-fractional matching
for every `μ ≤ 0`. -/
theorem hasTwoCompFracMatching_zero (H : UniformHypergraph k V) (c : Finset V → Bool)
    (β : ℝ) {μ : ℝ} (hμ : μ ≤ 0) : H.HasTwoCompFracMatching c β μ :=
  (hasSingleCompFracMatching_zero H c β hμ).hasTwoCompFracMatching

/-- Monotonicity of `HasSingleCompFracMatching`: lowering the minimum edge weight `β` and target
total weight `μ` preserves the property. -/
theorem HasSingleCompFracMatching.mono {H : UniformHypergraph k V} {c : Finset V → Bool}
    {β β' μ μ' : ℝ} (h : H.HasSingleCompFracMatching c β μ) (hβ : β' ≤ β) (hμ : μ' ≤ μ) :
    H.HasSingleCompFracMatching c β' μ' := by
  rcases h with ⟨φ, hφ, hwt, hmin, b, e₀, hconn⟩
  exact ⟨φ, hφ, hμ.trans hwt, fun e he hpos ↦ hβ.trans (hmin e he hpos), b, e₀, hconn⟩

/-- Monotonicity of `HasTwoCompFracMatching`: lowering the minimum edge weight `β` and target
total weight `μ` preserves the property. -/
theorem HasTwoCompFracMatching.mono {H : UniformHypergraph k V} {c : Finset V → Bool}
    {β β' μ μ' : ℝ} (h : H.HasTwoCompFracMatching c β μ) (hβ : β' ≤ β) (hμ : μ' ≤ μ) :
    H.HasTwoCompFracMatching c β' μ' := by
  rcases h with ⟨φ, hφ, hwt, hmin, e₀, e₁, hconn⟩
  exact ⟨φ, hφ, hμ.trans hwt, fun e he hpos ↦ hβ.trans (hmin e he hpos), e₀, e₁, hconn⟩

/-- Swapping Boolean colours preserves `HasSingleCompFracMatching`. -/
theorem hasSingleCompFracMatching_swap (H : UniformHypergraph k V) (c : Finset V → Bool)
    (β μ : ℝ) :
    H.HasSingleCompFracMatching (fun e ↦ !c e) β μ ↔ H.HasSingleCompFracMatching c β μ := by
  have fwd : ∀ c' : Finset V → Bool, H.HasSingleCompFracMatching (fun e ↦ !c' e) β μ →
      H.HasSingleCompFracMatching c' β μ := by
    rintro c' ⟨φ, hφ, hwt, hmin, b, e₀, hconn⟩
    refine ⟨φ, hφ, hwt, hmin, !b, e₀, fun e he hpos ↦ ?_⟩
    simpa [colorClass_swap] using hconn e he hpos
  refine ⟨fwd c, fun h ↦ fwd (fun e ↦ !c e) ?_⟩
  simpa [Bool.not_not] using h

/-- Swapping Boolean colours preserves `HasTwoCompFracMatching`. -/
theorem hasTwoCompFracMatching_swap (H : UniformHypergraph k V) (c : Finset V → Bool)
    (β μ : ℝ) :
    H.HasTwoCompFracMatching (fun e ↦ !c e) β μ ↔ H.HasTwoCompFracMatching c β μ := by
  have fwd : ∀ c' : Finset V → Bool, H.HasTwoCompFracMatching (fun e ↦ !c' e) β μ →
      H.HasTwoCompFracMatching c' β μ := by
    rintro c' ⟨φ, hφ, hwt, hmin, e₀, e₁, hconn⟩
    refine ⟨φ, hφ, hwt, hmin, e₁, e₀, fun e he hpos ↦ ?_⟩
    rcases hconn e he hpos with h0 | h1
    · rw [colorClass_swap] at h0
      exact Or.inr h0
    · rw [colorClass_swap] at h1
      exact Or.inl h1
  refine ⟨fwd c, fun h ↦ fwd (fun e ↦ !c e) ?_⟩
  simpa [Bool.not_not] using h

/-- Any fractional matching `φ` of `H` of weight at least `μ` with nonzero weights at least `β`
supported in a monochromatic tight component `T` witnesses `H.HasSingleCompFracMatching c β μ`. -/
theorem HasSingleCompFracMatching.of_isMonoTightComponent {H T : UniformHypergraph k V}
    {c : Finset V → Bool} {b : Bool} {φ : Finset V → ℝ} {β μ : ℝ}
    (hT : H.IsMonoTightComponent c b T) (hφ : H.IsFracMatching φ)
    (hwt : μ ≤ H.fracMatchingWeight φ) (hβ : ∀ e ∈ H.edges, 0 < φ e → β ≤ φ e)
    (hsupp : ∀ e ∈ H.edges, 0 < φ e → e ∈ T.edges) :
    H.HasSingleCompFracMatching c β μ := by
  rcases isTightComponent_iff.mp (isMonoTightComponent_iff.mp hT) with ⟨e₀, _, rfl⟩
  exact ⟨φ, hφ, hwt, hβ, b, e₀, fun e he hpos ↦
    mem_edges_tightComponentOf_iff.mp (hsupp e he hpos)⟩

/-- Whenever `0 < μ`, any single-component `(β, μ)`-fractional matching is supported on a genuine
monochromatic tight component `T` of `H`. -/
theorem HasSingleCompFracMatching.exists_isMonoTightComponent {H : UniformHypergraph k V}
    {c : Finset V → Bool} {β μ : ℝ} (hμ : 0 < μ) (h : H.HasSingleCompFracMatching c β μ) :
    ∃ (b : Bool) (T : UniformHypergraph k V) (φ : Finset V → ℝ),
      H.IsMonoTightComponent c b T ∧ H.IsFracMatching φ ∧ μ ≤ H.fracMatchingWeight φ ∧
        ∀ e ∈ H.edges, 0 < φ e → β ≤ φ e ∧ e ∈ T.edges := by
  rcases h with ⟨φ, hφ, hwt, hmin, b, e₀, hconn⟩
  have hex : ∃ e₁ ∈ H.edges, 0 < φ e₁ := by
    by_contra hall
    push Not at hall
    have hzero : H.fracMatchingWeight φ = 0 := by
      rw [fracMatchingWeight_def]
      exact sum_eq_zero fun e he ↦ le_antisymm (hall e he) ((isFracMatching_iff.mp hφ).1 e)
    linarith
  rcases hex with ⟨e₁, he₁, hpos₁⟩
  have he₀ : e₀ ∈ (H.colorClass c b).edges := (tightlyConnected_iff.mp (hconn e₁ he₁ hpos₁)).1
  refine ⟨b, (H.colorClass c b).tightComponentOf e₀, φ,
    isMonoTightComponent_iff.mpr (isTightComponent_iff.mpr ⟨e₀, he₀, rfl⟩), hφ, hwt,
    fun e he hpos ↦ ⟨hmin e he hpos, mem_edges_tightComponentOf_iff.mpr (hconn e he hpos)⟩⟩

/-- Any fractional matching `φ` of `H` of weight at least `μ` with nonzero weights at least `β`
supported in the union of a `false`-component `R` and a `true`-component `B` witnesses
`H.HasTwoCompFracMatching c β μ`. -/
theorem HasTwoCompFracMatching.of_isMonoTightComponent {H R B : UniformHypergraph k V}
    {c : Finset V → Bool} {φ : Finset V → ℝ} {β μ : ℝ}
    (hR : H.IsMonoTightComponent c false R) (hB : H.IsMonoTightComponent c true B)
    (hφ : H.IsFracMatching φ) (hwt : μ ≤ H.fracMatchingWeight φ)
    (hβ : ∀ e ∈ H.edges, 0 < φ e → β ≤ φ e)
    (hsupp : ∀ e ∈ H.edges, 0 < φ e → e ∈ R.edges ∨ e ∈ B.edges) :
    H.HasTwoCompFracMatching c β μ := by
  rcases isTightComponent_iff.mp (isMonoTightComponent_iff.mp hR) with ⟨e₀, _, rfl⟩
  rcases isTightComponent_iff.mp (isMonoTightComponent_iff.mp hB) with ⟨e₁, _, rfl⟩
  exact ⟨φ, hφ, hwt, hβ, e₀, e₁, fun e he hpos ↦
    (hsupp e he hpos).imp mem_edges_tightComponentOf_iff.mp mem_edges_tightComponentOf_iff.mp⟩

/-- Any two-component `(β, μ)`-fractional matching is supported in the union of two subhypergraphs
`R` and `B`, each of which is either edgeless or a monochromatic tight component in colour `false`
and `true` respectively. -/
theorem HasTwoCompFracMatching.exists_monoTightComponents {H : UniformHypergraph k V}
    {c : Finset V → Bool} {β μ : ℝ} (h : H.HasTwoCompFracMatching c β μ) :
    ∃ (R B : UniformHypergraph k V) (φ : Finset V → ℝ),
      (R.edges = ∅ ∨ H.IsMonoTightComponent c false R) ∧
      (B.edges = ∅ ∨ H.IsMonoTightComponent c true B) ∧
      H.IsFracMatching φ ∧ μ ≤ H.fracMatchingWeight φ ∧
      ∀ e ∈ H.edges, 0 < φ e → β ≤ φ e ∧ (e ∈ R.edges ∨ e ∈ B.edges) := by
  rcases h with ⟨φ, hφ, hwt, hmin, e₀, e₁, hconn⟩
  refine ⟨(H.colorClass c false).tightComponentOf e₀, (H.colorClass c true).tightComponentOf e₁,
    φ, ?_, ?_, hφ, hwt, fun e he hpos ↦ ⟨hmin e he hpos,
      (hconn e he hpos).imp mem_edges_tightComponentOf_iff.mpr
        mem_edges_tightComponentOf_iff.mpr⟩⟩
  · by_cases h0 : e₀ ∈ (H.colorClass c false).edges
    · exact Or.inr (isMonoTightComponent_iff.mpr (isTightComponent_iff.mpr ⟨e₀, h0, rfl⟩))
    · refine Or.inl (eq_empty_iff_forall_notMem.mpr fun f hf ↦ ?_)
      exact h0 (tightlyConnected_iff.mp (mem_edges_tightComponentOf_iff.mp hf)).1
  · by_cases h1 : e₁ ∈ (H.colorClass c true).edges
    · exact Or.inr (isMonoTightComponent_iff.mpr (isTightComponent_iff.mpr ⟨e₁, h1, rfl⟩))
    · refine Or.inl (eq_empty_iff_forall_notMem.mpr fun f hf ↦ ?_)
      exact h1 (tightlyConnected_iff.mp (mem_edges_tightComponentOf_iff.mp hf)).1

/-- Double-counting upper bound: any two-component `(β, μ)`-fractional matching on a finite vertex
type `V` satisfies `k * μ ≤ |V|`. -/
theorem HasTwoCompFracMatching.mul_le_card [Fintype V] {H : UniformHypergraph k V}
    {c : Finset V → Bool} {β μ : ℝ} (h : H.HasTwoCompFracMatching c β μ) :
    (k : ℝ) * μ ≤ (Fintype.card V : ℝ) := by
  rcases h with ⟨φ, hφ, hwt, _, _, _, _⟩
  exact (mul_le_mul_of_nonneg_left hwt (Nat.cast_nonneg k)).trans
    hφ.mul_fracMatchingWeight_le_card

/-- Double-counting upper bound for single-component `(β, μ)`-fractional matchings. -/
theorem HasSingleCompFracMatching.mul_le_card [Fintype V] {H : UniformHypergraph k V}
    {c : Finset V → Bool} {β μ : ℝ} (h : H.HasSingleCompFracMatching c β μ) :
    (k : ℝ) * μ ≤ (Fintype.card V : ℝ) :=
  h.hasTwoCompFracMatching.mul_le_card

/-- Degeneracy for `β > 1`: when `1 ≤ k` and `1 < β`, every fractional matching has all edge
weights at most `1 < β`, so any two-component `(β, μ)`-fractional matching satisfies `μ ≤ 0`. -/
theorem HasTwoCompFracMatching.le_zero_of_one_lt {H : UniformHypergraph k V}
    {c : Finset V → Bool} {β μ : ℝ} (hk : 1 ≤ k) (hβ : 1 < β)
    (h : H.HasTwoCompFracMatching c β μ) : μ ≤ 0 := by
  rcases h with ⟨φ, hφ, hwt, hmin, _, _, _⟩
  have hzero : H.fracMatchingWeight φ = 0 := by
    rw [fracMatchingWeight_def]
    refine sum_eq_zero fun e he ↦ ?_
    by_contra hne
    have hpos : 0 < φ e := lt_of_le_of_ne ((isFracMatching_iff.mp hφ).1 e) (Ne.symm hne)
    have hge : β ≤ φ e := hmin e he hpos
    have hle : φ e ≤ 1 := hφ.le_one hk e
    linarith
  linarith

/-- Degeneracy for `β > 1`: when `1 ≤ k` and `1 < β`, any single-component `(β, μ)`-fractional
matching satisfies `μ ≤ 0`. -/
theorem HasSingleCompFracMatching.le_zero_of_one_lt {H : UniformHypergraph k V}
    {c : Finset V → Bool} {β μ : ℝ} (hk : 1 ≤ k) (hβ : 1 < β)
    (h : H.HasSingleCompFracMatching c β μ) : μ ≤ 0 :=
  h.hasTwoCompFracMatching.le_zero_of_one_lt hk hβ

end ConnectedFracMatching

end TauCeti.UniformHypergraph

/-! ### 2. Connected Matching Thresholds and Iterated `liminf` Constants -/

namespace Combinatorics

open TauCeti.UniformHypergraph

section ConnectedMatchingThresholds

/-- The finite-`n` **single-component connected matching threshold** `μ_k^1(β, ε, n)`: the
supremum of all `μ : ℝ` such that every two-coloured `(1 - ε, ε)`-codegree dense `k`-uniform
hypergraph on `Fin n` admits a single-component `(β, μ)`-fractional matching. -/
noncomputable def connMatchThresholdOne (k : ℕ) (β ε : ℝ) (n : ℕ) : ℝ :=
  sSup {μ : ℝ | ∀ (H : TauCeti.UniformHypergraph k (Fin n)), H.IsCodegreeDense (1 - ε) ε →
    ∀ c : Finset (Fin n) → Bool, H.HasSingleCompFracMatching c β μ}

/-- Definitional unfolding of `connMatchThresholdOne k β ε n`. -/
lemma connMatchThresholdOne_def (k : ℕ) (β ε : ℝ) (n : ℕ) :
    connMatchThresholdOne k β ε n =
      sSup {μ : ℝ | ∀ (H : TauCeti.UniformHypergraph k (Fin n)), H.IsCodegreeDense (1 - ε) ε →
        ∀ c : Finset (Fin n) → Bool, H.HasSingleCompFracMatching c β μ} := by rfl

/-- The finite-`n` **two-component connected matching threshold** `μ_k^*(β, ε, n)`: the supremum
of all `μ : ℝ` such that every two-coloured `(1 - ε, ε)`-codegree dense `k`-uniform hypergraph on
`Fin n` admits a two-component `(β, μ)`-fractional matching. -/
noncomputable def connMatchThresholdTwo (k : ℕ) (β ε : ℝ) (n : ℕ) : ℝ :=
  sSup {μ : ℝ | ∀ (H : TauCeti.UniformHypergraph k (Fin n)), H.IsCodegreeDense (1 - ε) ε →
    ∀ c : Finset (Fin n) → Bool, H.HasTwoCompFracMatching c β μ}

/-- Definitional unfolding of `connMatchThresholdTwo k β ε n`. -/
lemma connMatchThresholdTwo_def (k : ℕ) (β ε : ℝ) (n : ℕ) :
    connMatchThresholdTwo k β ε n =
      sSup {μ : ℝ | ∀ (H : TauCeti.UniformHypergraph k (Fin n)), H.IsCodegreeDense (1 - ε) ε →
        ∀ c : Finset (Fin n) → Bool, H.HasTwoCompFracMatching c β μ} := by rfl

/-- The asymptotic **single-component connected matching density**
`μ_k^1(β) = liminf_{ε → 0⁺} liminf_{n → ∞} μ_k^1(β, ε, n) / n`. -/
noncomputable def connMatchLimitOne (k : ℕ) (β : ℝ) : ℝ :=
  Filter.liminf
    (fun ε : ℝ ↦
      Filter.liminf (fun n : ℕ ↦ connMatchThresholdOne k β ε n / (n : ℝ)) Filter.atTop)
    (nhdsWithin 0 (Set.Ioi 0))

/-- Definitional unfolding of `connMatchLimitOne k β`. -/
lemma connMatchLimitOne_def (k : ℕ) (β : ℝ) :
    connMatchLimitOne k β =
      Filter.liminf
        (fun ε : ℝ ↦
          Filter.liminf (fun n : ℕ ↦ connMatchThresholdOne k β ε n / (n : ℝ)) Filter.atTop)
        (nhdsWithin 0 (Set.Ioi 0)) := by rfl

/-- The asymptotic **two-component connected matching density**
`μ_k^*(β) = liminf_{ε → 0⁺} liminf_{n → ∞} μ_k^*(β, ε, n) / n`. -/
noncomputable def connMatchLimitTwo (k : ℕ) (β : ℝ) : ℝ :=
  Filter.liminf
    (fun ε : ℝ ↦
      Filter.liminf (fun n : ℕ ↦ connMatchThresholdTwo k β ε n / (n : ℝ)) Filter.atTop)
    (nhdsWithin 0 (Set.Ioi 0))

/-- Definitional unfolding of `connMatchLimitTwo k β`. -/
lemma connMatchLimitTwo_def (k : ℕ) (β : ℝ) :
    connMatchLimitTwo k β =
      Filter.liminf
        (fun ε : ℝ ↦
          Filter.liminf (fun n : ℕ ↦ connMatchThresholdTwo k β ε n / (n : ℝ)) Filter.atTop)
        (nhdsWithin 0 (Set.Ioi 0)) := by rfl

private lemma eventually_pos_and_complete_isCodegreeDense {k : ℕ} (hk : 1 ≤ k) {ε : ℝ}
    (hε : 0 < ε) :
    ∀ᶠ n : ℕ in Filter.atTop,
      (0 : ℝ) < (n : ℝ) ∧ (complete k (Fin n)).IsCodegreeDense (1 - ε) ε := by
  have hdense : ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → (complete k (Fin n)).IsCodegreeDense (1 - ε) ε := by
    by_cases hk2 : 2 ≤ k
    · obtain ⟨n₀, hn₀⟩ := isCodegreeDense_complete_of_large.{0} hk2 hε hε.le
      exact ⟨n₀, fun n hn ↦ hn₀ (Fin n) (by simpa using hn)⟩
    · have hk1 : k = 1 := by omega
      subst hk1
      refine ⟨0, fun n _ ↦ isCodegreeDense_iff.mpr fun i hi1 hik ↦ ?_⟩
      omega
  obtain ⟨n₀, hn₀⟩ := hdense
  refine Filter.eventually_atTop.mpr ⟨max 1 n₀, fun n hn ↦ ?_⟩
  have hn1 : 1 ≤ n := (le_max_left 1 n₀).trans hn
  exact ⟨by exact_mod_cast (by omega : 0 < n), hn₀ n ((le_max_right 1 n₀).trans hn)⟩

private lemma bddAbove_connMatchSetTwo_of_isCodegreeDense {k n : ℕ} {β ε : ℝ} (hk : 1 ≤ k)
    (hH : ∃ H : TauCeti.UniformHypergraph k (Fin n), H.IsCodegreeDense (1 - ε) ε) :
    ∀ μ ∈ {μ : ℝ | ∀ (H : TauCeti.UniformHypergraph k (Fin n)), H.IsCodegreeDense (1 - ε) ε →
      ∀ c : Finset (Fin n) → Bool, H.HasTwoCompFracMatching c β μ},
      μ ≤ (n : ℝ) / (k : ℝ) := by
  rcases hH with ⟨H, hHd⟩
  intro μ hμ
  have hmul := (hμ H hHd (fun _ ↦ false)).mul_le_card
  rw [Fintype.card_fin] at hmul
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  exact (le_div_iff₀ hk_pos).mpr (by linarith)

private lemma bddAbove_connMatchSetOne_of_isCodegreeDense {k n : ℕ} {β ε : ℝ} (hk : 1 ≤ k)
    (hH : ∃ H : TauCeti.UniformHypergraph k (Fin n), H.IsCodegreeDense (1 - ε) ε) :
    ∀ μ ∈ {μ : ℝ | ∀ (H : TauCeti.UniformHypergraph k (Fin n)), H.IsCodegreeDense (1 - ε) ε →
      ∀ c : Finset (Fin n) → Bool, H.HasSingleCompFracMatching c β μ},
      μ ≤ (n : ℝ) / (k : ℝ) := fun μ hμ ↦
  bddAbove_connMatchSetTwo_of_isCodegreeDense hk hH μ fun H hHd c ↦
    (hμ H hHd c).hasTwoCompFracMatching

/-- Whenever `1 ≤ k` and at least one `(1 - ε, ε)`-codegree dense `k`-graph exists on `Fin n`,
the thresholds satisfy `0 ≤ μ_k^1(β, ε, n) ≤ μ_k^*(β, ε, n) ≤ n / k`. -/
theorem connMatchThreshold_bounds_of_isCodegreeDense {k n : ℕ} {β ε : ℝ} (hk : 1 ≤ k)
    (hH : ∃ H : TauCeti.UniformHypergraph k (Fin n), H.IsCodegreeDense (1 - ε) ε) :
    0 ≤ connMatchThresholdOne k β ε n ∧
      connMatchThresholdOne k β ε n ≤ connMatchThresholdTwo k β ε n ∧
      connMatchThresholdTwo k β ε n ≤ (n : ℝ) / (k : ℝ) := by
  rw [connMatchThresholdOne_def, connMatchThresholdTwo_def]
  refine ⟨le_csSup ⟨(n : ℝ) / (k : ℝ), bddAbove_connMatchSetOne_of_isCodegreeDense hk hH⟩
      fun H _ c ↦ hasSingleCompFracMatching_zero H c β le_rfl,
    csSup_le_csSup ⟨(n : ℝ) / (k : ℝ), bddAbove_connMatchSetTwo_of_isCodegreeDense hk hH⟩
      ⟨0, fun H _ c ↦ hasSingleCompFracMatching_zero H c β le_rfl⟩
      fun μ hμ H hHd c ↦ (hμ H hHd c).hasTwoCompFracMatching,
    csSup_le ⟨0, fun H _ c ↦ hasTwoCompFracMatching_zero H c β le_rfl⟩
      (bddAbove_connMatchSetTwo_of_isCodegreeDense hk hH)⟩

private lemma eventually_connMatchThreshold_div_bounds {k : ℕ} (hk : 1 ≤ k) (β : ℝ) {ε : ℝ}
    (hε : 0 < ε) :
    ∀ᶠ n : ℕ in Filter.atTop,
      0 ≤ connMatchThresholdOne k β ε n / (n : ℝ) ∧
      connMatchThresholdOne k β ε n / (n : ℝ) ≤ connMatchThresholdTwo k β ε n / (n : ℝ) ∧
      connMatchThresholdTwo k β ε n / (n : ℝ) ≤ 1 / (k : ℝ) := by
  refine (eventually_pos_and_complete_isCodegreeDense hk hε).mono fun n ⟨hn_pos, hHd⟩ ↦ ?_
  obtain ⟨h0, h12, htop⟩ :=
    connMatchThreshold_bounds_of_isCodegreeDense (β := β) hk ⟨complete k (Fin n), hHd⟩
  refine ⟨div_nonneg h0 hn_pos.le, div_le_div_of_nonneg_right h12 hn_pos.le, ?_⟩
  have hdiv := div_le_div_of_nonneg_right htop hn_pos.le
  have hsimp : ((n : ℝ) / (k : ℝ)) / (n : ℝ) = 1 / (k : ℝ) := by
    rw [div_div, mul_comm, ← div_div, div_self hn_pos.ne']
  exact hsimp ▸ hdiv

private lemma liminf_triple_bounds {α : Type*} {l : Filter α} [l.NeBot] {f g : α → ℝ} {top : ℝ}
    (h : ∀ᶠ x in l, 0 ≤ f x ∧ f x ≤ g x ∧ g x ≤ top) :
    0 ≤ Filter.liminf f l ∧ Filter.liminf f l ≤ Filter.liminf g l ∧ Filter.liminf g l ≤ top := by
  have hf_ge : l.IsBoundedUnder (· ≥ ·) f := ⟨0, Filter.eventually_map.mpr (h.mono fun _ hx ↦ hx.1)⟩
  have hf_le : l.IsBoundedUnder (· ≤ ·) f :=
    ⟨top, Filter.eventually_map.mpr (h.mono fun _ hx ↦ hx.2.1.trans hx.2.2)⟩
  have hg_ge : l.IsBoundedUnder (· ≥ ·) g :=
    ⟨0, Filter.eventually_map.mpr (h.mono fun _ hx ↦ hx.1.trans hx.2.1)⟩
  have hg_le : l.IsBoundedUnder (· ≤ ·) g :=
    ⟨top, Filter.eventually_map.mpr (h.mono fun _ hx ↦ hx.2.2)⟩
  refine ⟨Filter.le_liminf_of_le hf_le.isCoboundedUnder_ge (h.mono fun _ hx ↦ hx.1),
    Filter.liminf_le_liminf (h.mono fun _ hx ↦ hx.2.1) hf_ge hg_le.isCoboundedUnder_ge,
    Filter.liminf_le_of_le hg_ge fun b hb ↦ ?_⟩
  obtain ⟨_, hbx, hxle⟩ := (hb.and (h.mono fun _ hx ↦ hx.2.2)).exists
  exact hbx.trans hxle

private lemma outer_liminf_bounds {k : ℕ} (hk : 1 ≤ k) (β : ℝ) :
    0 ≤ connMatchLimitOne k β ∧
      connMatchLimitOne k β ≤ connMatchLimitTwo k β ∧
      connMatchLimitTwo k β ≤ 1 / (k : ℝ) := by
  rw [connMatchLimitOne_def, connMatchLimitTwo_def]
  exact liminf_triple_bounds (Filter.eventually_of_mem self_mem_nhdsWithin fun _ hε ↦
    liminf_triple_bounds (eventually_connMatchThreshold_div_bounds hk β hε))

/-- Nonnegativity of `connMatchLimitOne k β` for every `1 ≤ k` and `β : ℝ`. -/
theorem connMatchLimitOne_nonneg {k : ℕ} (hk : 1 ≤ k) (β : ℝ) :
    0 ≤ connMatchLimitOne k β :=
  (outer_liminf_bounds hk β).1

/-- Universal comparison `μ_k^1(β) ≤ μ_k^*(β)` for every `1 ≤ k` and `β : ℝ`. -/
theorem connMatchLimitOne_le_connMatchLimitTwo {k : ℕ} (hk : 1 ≤ k) (β : ℝ) :
    connMatchLimitOne k β ≤ connMatchLimitTwo k β :=
  (outer_liminf_bounds hk β).2.1

/-- Universal upper bound `μ_k^*(β) ≤ 1 / k` for every `1 ≤ k` and `β : ℝ`. -/
theorem connMatchLimitTwo_le_inv {k : ℕ} (hk : 1 ≤ k) (β : ℝ) :
    connMatchLimitTwo k β ≤ 1 / (k : ℝ) :=
  (outer_liminf_bounds hk β).2.2

/-- Universal upper bound `μ_k^1(β) ≤ 1 / k` for every `1 ≤ k` and `β : ℝ`. -/
theorem connMatchLimitOne_le_inv {k : ℕ} (hk : 1 ≤ k) (β : ℝ) :
    connMatchLimitOne k β ≤ 1 / (k : ℝ) :=
  (connMatchLimitOne_le_connMatchLimitTwo hk β).trans (connMatchLimitTwo_le_inv hk β)

private lemma liminf_le_liminf_of_eventually_le {top : ℝ} {f g : ℝ → ℕ → ℝ}
    (hf : ∀ ε, 0 < ε → ∀ᶠ n in Filter.atTop, 0 ≤ f ε n ∧ f ε n ≤ top)
    (hg : ∀ ε, 0 < ε → ∀ᶠ n in Filter.atTop, 0 ≤ g ε n ∧ g ε n ≤ top)
    (hle : ∀ ε, 0 < ε → ∀ᶠ n in Filter.atTop, f ε n ≤ g ε n) :
    Filter.liminf (fun ε ↦ Filter.liminf (f ε) Filter.atTop) (nhdsWithin 0 (Set.Ioi 0)) ≤
      Filter.liminf (fun ε ↦ Filter.liminf (g ε) Filter.atTop) (nhdsWithin 0 (Set.Ioi 0)) :=
  (liminf_triple_bounds (Filter.eventually_of_mem self_mem_nhdsWithin fun ε hε ↦
    liminf_triple_bounds (((hf ε hε).and ((hg ε hε).and (hle ε hε))).mono
      fun _ ⟨hf', hg', hle'⟩ ↦ ⟨hf'.1, hle', hg'.2⟩))).2.1

/-- Antitonicity of `connMatchLimitOne k` in the minimum edge weight `β`. -/
theorem connMatchLimitOne_anti {k : ℕ} (hk : 1 ≤ k) {β₁ β₂ : ℝ} (hβ : β₁ ≤ β₂) :
    connMatchLimitOne k β₂ ≤ connMatchLimitOne k β₁ := by
  rw [connMatchLimitOne_def, connMatchLimitOne_def]
  refine liminf_le_liminf_of_eventually_le (top := 1 / (k : ℝ))
    (fun ε hε ↦ (eventually_connMatchThreshold_div_bounds hk β₂ hε).mono fun _ h ↦
      ⟨h.1, h.2.1.trans h.2.2⟩)
    (fun ε hε ↦ (eventually_connMatchThreshold_div_bounds hk β₁ hε).mono fun _ h ↦
      ⟨h.1, h.2.1.trans h.2.2⟩)
    (fun ε hε ↦ (eventually_pos_and_complete_isCodegreeDense hk hε).mono fun n ⟨hn_pos, hHd⟩ ↦ ?_)
  refine div_le_div_of_nonneg_right ?_ hn_pos.le
  rw [connMatchThresholdOne_def, connMatchThresholdOne_def]
  exact csSup_le_csSup
    ⟨(n : ℝ) / (k : ℝ), bddAbove_connMatchSetOne_of_isCodegreeDense hk ⟨complete k (Fin n), hHd⟩⟩
    ⟨0, fun H _ c ↦ hasSingleCompFracMatching_zero H c β₂ le_rfl⟩
    fun μ hμ H hD c ↦ (hμ H hD c).mono hβ le_rfl

/-- Antitonicity of `connMatchLimitTwo k` in the minimum edge weight `β`. -/
theorem connMatchLimitTwo_anti {k : ℕ} (hk : 1 ≤ k) {β₁ β₂ : ℝ} (hβ : β₁ ≤ β₂) :
    connMatchLimitTwo k β₂ ≤ connMatchLimitTwo k β₁ := by
  rw [connMatchLimitTwo_def, connMatchLimitTwo_def]
  refine liminf_le_liminf_of_eventually_le (top := 1 / (k : ℝ))
    (fun ε hε ↦ (eventually_connMatchThreshold_div_bounds hk β₂ hε).mono fun _ h ↦
      ⟨h.1.trans h.2.1, h.2.2⟩)
    (fun ε hε ↦ (eventually_connMatchThreshold_div_bounds hk β₁ hε).mono fun _ h ↦
      ⟨h.1.trans h.2.1, h.2.2⟩)
    (fun ε hε ↦ (eventually_pos_and_complete_isCodegreeDense hk hε).mono fun n ⟨hn_pos, hHd⟩ ↦ ?_)
  refine div_le_div_of_nonneg_right ?_ hn_pos.le
  rw [connMatchThresholdTwo_def, connMatchThresholdTwo_def]
  exact csSup_le_csSup
    ⟨(n : ℝ) / (k : ℝ), bddAbove_connMatchSetTwo_of_isCodegreeDense hk ⟨complete k (Fin n), hHd⟩⟩
    ⟨0, fun H _ c ↦ hasTwoCompFracMatching_zero H c β₂ le_rfl⟩
    fun μ hμ H hD c ↦ (hμ H hD c).mono hβ le_rfl

private lemma le_iterated_liminf_of_eventually {k : ℕ} {f : ℝ → ℕ → ℝ} {c ε₀ : ℝ}
    (hε₀ : 0 < ε₀)
    (hbd : ∀ ε, 0 < ε → ∀ᶠ n in Filter.atTop, 0 ≤ f ε n ∧ f ε n ≤ 1 / (k : ℝ))
    (hge : ∀ ε, 0 < ε → ε < ε₀ → ∀ᶠ n in Filter.atTop, c ≤ f ε n) :
    c ≤ Filter.liminf (fun ε ↦ Filter.liminf (f ε) Filter.atTop) (nhdsWithin 0 (Set.Ioi 0)) := by
  have hcob : (nhdsWithin (0 : ℝ) (Set.Ioi 0)).IsBoundedUnder (· ≤ ·)
      (fun ε ↦ Filter.liminf (f ε) Filter.atTop) :=
    ⟨1 / (k : ℝ), Filter.eventually_map.mpr (Filter.eventually_of_mem self_mem_nhdsWithin
      fun ε hε ↦ (liminf_triple_bounds ((hbd ε hε).mono fun _ h ↦ ⟨h.1, le_rfl, h.2⟩)).2.2)⟩
  refine Filter.le_liminf_of_le hcob.isCoboundedUnder_ge
    (Filter.eventually_of_mem (Ioo_mem_nhdsGT hε₀) fun ε hε ↦ ?_)
  have hcob_in : Filter.atTop.IsBoundedUnder (· ≤ ·) (f ε) :=
    ⟨1 / (k : ℝ), Filter.eventually_map.mpr ((hbd ε hε.1).mono fun _ h ↦ h.2)⟩
  exact Filter.le_liminf_of_le hcob_in.isCoboundedUnder_ge (hge ε hε.1 hε.2)

/-- Eventual lower-bound criterion for `connMatchLimitOne k β`: if for all sufficiently small
`ε > 0` and all sufficiently large `n`, every two-coloured `(1 - ε, ε)`-codegree dense `k`-graph
on `Fin n` admits a single-component `(β, c * n)`-fractional matching, then
`c ≤ connMatchLimitOne k β`. -/
theorem le_connMatchLimitOne_of_eventually {k : ℕ} (hk : 1 ≤ k) {β c : ℝ}
    (h : ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ (H : TauCeti.UniformHypergraph k (Fin n)),
        H.IsCodegreeDense (1 - ε) ε → ∀ col : Finset (Fin n) → Bool,
          H.HasSingleCompFracMatching col β (c * (n : ℝ))) :
    c ≤ connMatchLimitOne k β := by
  rcases h with ⟨ε₀, hε₀, hε_all⟩
  rw [connMatchLimitOne_def]
  refine le_iterated_liminf_of_eventually (k := k) hε₀
    (fun ε hε ↦ (eventually_connMatchThreshold_div_bounds hk β hε).mono fun _ h ↦
      ⟨h.1, h.2.1.trans h.2.2⟩)
    fun ε hε0 hεlt ↦ ?_
  obtain ⟨n₁, hn₁⟩ := hε_all ε hε0 hεlt
  refine ((eventually_pos_and_complete_isCodegreeDense hk hε0).and
    (Filter.eventually_ge_atTop n₁)).mono fun n ⟨⟨hn_pos, hHd⟩, hn⟩ ↦ ?_
  exact (le_div_iff₀ hn_pos).mpr (by
    rw [connMatchThresholdOne_def]
    exact le_csSup ⟨(n : ℝ) / (k : ℝ),
      bddAbove_connMatchSetOne_of_isCodegreeDense hk ⟨complete k (Fin n), hHd⟩⟩ (hn₁ n hn))

/-- Eventual lower-bound criterion for `connMatchLimitTwo k β`: if for all sufficiently small
`ε > 0` and all sufficiently large `n`, every two-coloured `(1 - ε, ε)`-codegree dense `k`-graph
on `Fin n` admits a two-component `(β, c * n)`-fractional matching, then
`c ≤ connMatchLimitTwo k β`. -/
theorem le_connMatchLimitTwo_of_eventually {k : ℕ} (hk : 1 ≤ k) {β c : ℝ}
    (h : ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ (H : TauCeti.UniformHypergraph k (Fin n)),
        H.IsCodegreeDense (1 - ε) ε → ∀ col : Finset (Fin n) → Bool,
          H.HasTwoCompFracMatching col β (c * (n : ℝ))) :
    c ≤ connMatchLimitTwo k β := by
  rcases h with ⟨ε₀, hε₀, hε_all⟩
  rw [connMatchLimitTwo_def]
  refine le_iterated_liminf_of_eventually (k := k) hε₀
    (fun ε hε ↦ (eventually_connMatchThreshold_div_bounds hk β hε).mono fun _ h ↦
      ⟨h.1.trans h.2.1, h.2.2⟩)
    fun ε hε0 hεlt ↦ ?_
  obtain ⟨n₁, hn₁⟩ := hε_all ε hε0 hεlt
  refine ((eventually_pos_and_complete_isCodegreeDense hk hε0).and
    (Filter.eventually_ge_atTop n₁)).mono fun n ⟨⟨hn_pos, hHd⟩, hn⟩ ↦ ?_
  exact (le_div_iff₀ hn_pos).mpr (by
    rw [connMatchThresholdTwo_def]
    exact le_csSup ⟨(n : ℝ) / (k : ℝ),
      bddAbove_connMatchSetTwo_of_isCodegreeDense hk ⟨complete k (Fin n), hHd⟩⟩ (hn₁ n hn))

end ConnectedMatchingThresholds

/-! ### 3. Exact Evaluation for `β > 1` and Separation Witnesses -/

section ThresholdEvaluations

/-- Exact evaluation for `β > 1`: when `1 ≤ k` and `1 < β`, `connMatchLimitTwo k β = 0`. -/
theorem connMatchLimitTwo_eq_zero_of_one_lt {k : ℕ} (hk : 1 ≤ k) {β : ℝ} (hβ : 1 < β) :
    connMatchLimitTwo k β = 0 := by
  apply le_antisymm _ ((connMatchLimitOne_nonneg hk β).trans
    (connMatchLimitOne_le_connMatchLimitTwo hk β))
  have hinner : ∀ ε : ℝ, 0 < ε →
      Filter.liminf (fun n : ℕ ↦ connMatchThresholdTwo k β ε n / (n : ℝ)) Filter.atTop ≤ 0 := by
    intro ε hε
    have hev_zero : ∀ᶠ n : ℕ in Filter.atTop,
        0 ≤ connMatchThresholdTwo k β ε n / (n : ℝ) ∧
        connMatchThresholdTwo k β ε n / (n : ℝ) ≤ connMatchThresholdTwo k β ε n / (n : ℝ) ∧
        connMatchThresholdTwo k β ε n / (n : ℝ) ≤ 0 := by
      refine ((eventually_pos_and_complete_isCodegreeDense hk hε).and
        (eventually_connMatchThreshold_div_bounds hk β hε)).mono
        fun n ⟨⟨hn_pos, hH⟩, hbd⟩ ↦ ⟨hbd.1.trans hbd.2.1, le_rfl, ?_⟩
      refine div_nonpos_of_nonpos_of_nonneg ?_ hn_pos.le
      rw [connMatchThresholdTwo_def]
      exact csSup_le ⟨0, fun H _ c ↦ hasTwoCompFracMatching_zero H c β le_rfl⟩ fun μ hμ ↦
        (hμ (complete k (Fin n)) hH (fun _ ↦ false)).le_zero_of_one_lt hk hβ
    exact (liminf_triple_bounds hev_zero).2.2
  rw [connMatchLimitTwo_def]
  exact (liminf_triple_bounds (Filter.eventually_of_mem self_mem_nhdsWithin fun ε hε ↦
    let h := liminf_triple_bounds (eventually_connMatchThreshold_div_bounds hk β hε)
    ⟨h.1.trans h.2.1, le_rfl, hinner ε hε⟩)).2.2

/-- Exact evaluation for `β > 1`: when `1 ≤ k` and `1 < β`, `connMatchLimitOne k β = 0`. -/
theorem connMatchLimitOne_eq_zero_of_one_lt {k : ℕ} (hk : 1 ≤ k) {β : ℝ} (hβ : 1 < β) :
    connMatchLimitOne k β = 0 :=
  le_antisymm
    ((connMatchLimitOne_le_connMatchLimitTwo hk β).trans
      (connMatchLimitTwo_eq_zero_of_one_lt hk hβ).le)
    (connMatchLimitOne_nonneg hk β)

/-- Concrete separation witnesses on `Fin 4` and asymptotic thresholds:
1. `Fin 4` is nontrivial and `(complete 3 (Fin 4))` with a constant colouring admits a
   single-component `(1/3, 4/3)`-fractional matching (via `cliqueFracMatching`) while admitting no
   two-component `(2, 1/10)`-fractional matching;
2. at `k = 3`, `β = 1 / 2`, `0 ≤ connMatchLimitOne 3 (1 / 2) ≤ connMatchLimitTwo 3 (1 / 2) ≤ 1 / 3`;
3. at `k = 3`, `β = 2`, both limits vanish (`connMatchLimitOne 3 2 = 0` and
   `connMatchLimitTwo 3 2 = 0`). -/
theorem exists_nontrivial_connectedMatching_witnesses :
    Nontrivial (Fin 4) ∧
      (complete 3 (Fin 4)).HasSingleCompFracMatching (fun _ ↦ false) (1 / 3) (4 / 3) ∧
      ¬ (complete 3 (Fin 4)).HasTwoCompFracMatching (fun _ ↦ false) 2 (1 / 10) ∧
      0 ≤ connMatchLimitOne 3 (1 / 2) ∧
      connMatchLimitOne 3 (1 / 2) ≤ connMatchLimitTwo 3 (1 / 2) ∧
      connMatchLimitTwo 3 (1 / 2) ≤ 1 / 3 ∧
      connMatchLimitOne 3 2 = 0 ∧
      connMatchLimitTwo 3 2 = 0 := by
  have hsub : (univ : Finset (Fin 4)).powersetCard 3 ⊆ (complete 3 (Fin 4)).edges :=
    fun e he ↦ mem_edges_complete.mpr (mem_powersetCard.mp he).2
  have hunit := isUnitFracMatching_cliqueFracMatching (H := complete 3 (Fin 4)) (by decide)
    (by decide) hsub
  have hwt : (complete 3 (Fin 4)).fracMatchingWeight (cliqueFracMatching 3 univ) = 4 / 3 := by
    rw [fracMatchingWeight_cliqueFracMatching (by decide) (by decide) hsub]; norm_num
  have he₀ : ({0, 1, 2} : Finset (Fin 4)) ∈
      ((complete 3 (Fin 4)).colorClass (fun _ ↦ false) false).edges :=
    mem_edges_colorClass_iff.mpr ⟨mem_edges_complete.mpr (by decide), rfl⟩
  have hsingle :
      (complete 3 (Fin 4)).HasSingleCompFracMatching (fun _ ↦ false) (1 / 3) (4 / 3) := by
    refine ⟨cliqueFracMatching 3 univ, (isUnitFracMatching_iff.mp hunit).1, hwt.ge,
      fun e _ hpos ↦ ?_, false, {0, 1, 2}, fun e he _ ↦ ?_⟩
    · rw [cliqueFracMatching_apply] at hpos ⊢
      split_ifs at hpos ⊢
      · norm_num
      · exact (lt_irrefl _ hpos).elim
    · have hecol : e ∈ ((complete 3 (Fin 4)).colorClass (fun _ ↦ false) false).edges :=
        mem_edges_colorClass_iff.mpr ⟨he, rfl⟩
      have hcard_e : #e = 3 := (complete 3 (Fin 4)).edge_card e he
      have hinter : 2 ≤ #(({0, 1, 2} : Finset (Fin 4)) ∩ e) := by
        have hu := card_union_add_card_inter ({0, 1, 2} : Finset (Fin 4)) e
        have hle4 : #(({0, 1, 2} : Finset (Fin 4)) ∪ e) ≤ 4 := card_le_univ _
        have hcard0 : #({0, 1, 2} : Finset (Fin 4)) = 3 := by decide
        omega
      exact TightlyConnected.of_tightStep he₀ hecol (tightStep_iff.mpr hinter)
  have hnot2 :
      ¬ (complete 3 (Fin 4)).HasTwoCompFracMatching (fun _ ↦ false) 2 (1 / 10) := fun h ↦ by
    have hle := h.le_zero_of_one_lt (by decide) (by norm_num)
    norm_num at hle
  refine ⟨inferInstance, hsingle, hnot2,
    connMatchLimitOne_nonneg (k := 3) (by decide) (1 / 2),
    connMatchLimitOne_le_connMatchLimitTwo (k := 3) (by decide) (1 / 2),
    by simpa using connMatchLimitTwo_le_inv (k := 3) (by decide) (1 / 2),
    connMatchLimitOne_eq_zero_of_one_lt (k := 3) (by decide) (by norm_num),
    connMatchLimitTwo_eq_zero_of_one_lt (k := 3) (by decide) (by norm_num)⟩

end ThresholdEvaluations

end Combinatorics
