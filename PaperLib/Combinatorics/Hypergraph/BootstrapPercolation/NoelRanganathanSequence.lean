module

public import PaperLib.Combinatorics.Hypergraph.BootstrapPercolation.NoelRanganathanGadget

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Noel–Ranganathan Dimension-Lifting Candidate Sequence

This module defines the lifted `(r + 1)`-uniform hypergraph `noelRanganathanLiftOfWitness` built
from a concrete chain witness `(e₀, e)` of a base `r`-uniform hypergraph `G₀` (`3 ≤ r`, `1 ≤ m`),
constructs the `m`-phase interleaved candidate edge and `(r + 2)`-clique sequences
`noelRanganathanLiftSeqEdge` and `noelRanganathanLiftSeqClique`, and proves non-membership in
`E(G̃₀)`, injectivity, predecessor alignment, and forward-step admissibility (`(a)` / `(a⁺)`).

## Main declarations

- `TauCeti.UniformHypergraph.noelRanganathanLiftOfWitness` and
  `TauCeti.UniformHypergraph.noelRanganathanLiftOfWitness_edges`: lifted `(r + 1)`-uniform
  hypergraph built from a concrete witness `(e₀, e)` and its hyperedge set.
- `HypergraphBootstrapPercolation.noelRanganathanLiftSeqEdge`,
  `HypergraphBootstrapPercolation.noelRanganathanLiftSeqEdge_of_mod_lt`,
  and `HypergraphBootstrapPercolation.noelRanganathanLiftSeqEdge_of_not_mod_lt`: interleaved
  candidate `(r + 1)`-edge sequence of length `m * T + 3 * (r + 1) * (m - 1)`.
- `HypergraphBootstrapPercolation.noelRanganathanLiftSeqClique`,
  `HypergraphBootstrapPercolation.noelRanganathanLiftSeqClique_of_mod_lt`,
  and `HypergraphBootstrapPercolation.noelRanganathanLiftSeqClique_of_not_mod_lt`: interleaved
  candidate `(r + 2)`-clique sequence of length `m * T + 3 * (r + 1) * (m - 1)`.
- `TauCeti.UniformHypergraph.noelRanganathanLiftSeqEdge_notMem`: disjointness of candidate edges
  from `noelRanganathanLiftEdgesOfWitness`.
- `HypergraphBootstrapPercolation.noelRanganathanLiftSeqEdge_injective`: injectivity of candidate
  edges.
- `HypergraphBootstrapPercolation.noelRanganathanLiftSeq_pred_of_mod_lt` and
  `HypergraphBootstrapPercolation.noelRanganathanLiftSeq_pred_of_not_mod_lt`: predecessor formula
  across phase and transition boundaries.
- `TauCeti.UniformHypergraph.noelRanganathanLiftSeq_ha_gen`: unified forward-step validity
  (`strong = false` for `(a)`, `strong = true` for `(a⁺)`).
-/

public section

open Finset

namespace HypergraphBootstrapPercolation

section NoelRanganathanSequence

variable {r : ℕ} {V : Type*}

private lemma noelRanganathanLiftSeqDivBounds {r T m : ℕ} (hm : 1 ≤ m)
    (ν : Fin (m * T + 3 * (r + 1) * (m - 1))) :
    let B := T + 3 * (r + 1)
    0 < B ∧ ν.1 / B < m ∧ (¬ ν.1 % B < T → ν.1 / B < m - 1) := by
  intro B
  have hB : 0 < B := by omega
  have hT_eq : (m - 1) * B + T = m * T + 3 * (r + 1) * (m - 1) := by
    cases m with | zero => omega | succ m' => simp only [Nat.add_sub_cancel, B]; ring
  have hq : ν.1 / B < m := by
    by_contra! hle
    have h1 : m * B ≤ (ν.1 / B) * B := Nat.mul_le_mul_right B hle
    have h2 : (ν.1 / B) * B ≤ ν.1 := Nat.div_mul_le_self ν.1 B
    have h3 : (m - 1) * B + T < m * B := by
      cases m with | zero => omega | succ m' => simp only [Nat.add_sub_cancel, B]; ring_nf; omega
    omega
  refine ⟨hB, hq, fun hrem ↦ ?_⟩
  by_contra! hle
  have hq_eq : ν.1 / B = m - 1 := by omega
  have hdiv := Nat.div_add_mod ν.1 B
  rw [hq_eq, Nat.mul_comm B (m - 1)] at hdiv
  omega

/-- Interleaved candidate `(r + 1)`-edge sequence of length `m * T + 3 * (r + 1) * (m - 1)`. -/
noncomputable def noelRanganathanLiftSeqEdge {r : ℕ} {V : Type*} {m : ℕ} {e₀ : Finset V}
    (he₀ : #e₀ = r) {T : ℕ} (e : Fin T → Finset V) (he : ∀ t : Fin T, #(e t) = r)
    (hm : 1 ≤ m) (ν : Fin (m * T + 3 * (r + 1) * (m - 1))) :
    Finset (NoelRanganathanLiftVertex r V m) :=
  let B := T + 3 * (r + 1)
  have hb := noelRanganathanLiftSeqDivBounds hm ν
  if hrem : ν.1 % B < T then
    noelRanganathanApexEdge r V m ⟨ν.1 / B, hb.2.1⟩ (e ⟨ν.1 % B, hrem⟩)
  else
    noelRanganathanGadgetFace he₀ he ⟨ν.1 / B, hb.2.2 hrem⟩
      ⟨ν.1 % B - T + 1, by have hmod := Nat.mod_lt ν.1 hb.1; dsimp [B] at hmod ⊢; omega⟩

/-- Phase-branch evaluation of `noelRanganathanLiftSeqEdge` when `ν.1 % (T + 3 * (r + 1)) < T`. -/
theorem noelRanganathanLiftSeqEdge_of_mod_lt {r : ℕ} {V : Type*} {m : ℕ} {e₀ : Finset V}
    {he₀ : #e₀ = r} {T : ℕ} {e : Fin T → Finset V} {he : ∀ t : Fin T, #(e t) = r}
    {hm : 1 ≤ m} {ν : Fin (m * T + 3 * (r + 1) * (m - 1))}
    (hrem : ν.1 % (T + 3 * (r + 1)) < T) (hi : ν.1 / (T + 3 * (r + 1)) < m) :
    noelRanganathanLiftSeqEdge he₀ e he hm ν =
      noelRanganathanApexEdge r V m ⟨ν.1 / (T + 3 * (r + 1)), hi⟩
        (e ⟨ν.1 % (T + 3 * (r + 1)), hrem⟩) := by
  unfold noelRanganathanLiftSeqEdge
  dsimp only
  rw [dite_eq_left hrem]

/-- Transition-branch evaluation of `noelRanganathanLiftSeqEdge` when
`¬ ν.1 % (T + 3 * (r + 1)) < T`. -/
theorem noelRanganathanLiftSeqEdge_of_not_mod_lt {r : ℕ} {V : Type*} {m : ℕ} {e₀ : Finset V}
    {he₀ : #e₀ = r} {T : ℕ} {e : Fin T → Finset V} {he : ∀ t : Fin T, #(e t) = r}
    {hm : 1 ≤ m} {ν : Fin (m * T + 3 * (r + 1) * (m - 1))}
    (hrem : ¬ ν.1 % (T + 3 * (r + 1)) < T) (hi : ν.1 / (T + 3 * (r + 1)) < m - 1)
    (hs : ν.1 % (T + 3 * (r + 1)) - T + 1 < 3 * (r + 1) + 1) :
    noelRanganathanLiftSeqEdge he₀ e he hm ν =
      noelRanganathanGadgetFace he₀ he ⟨ν.1 / (T + 3 * (r + 1)), hi⟩
        ⟨ν.1 % (T + 3 * (r + 1)) - T + 1, hs⟩ := by
  unfold noelRanganathanLiftSeqEdge
  dsimp only
  rw [dite_eq_right hrem]

/-- Interleaved candidate `(r + 2)`-clique sequence of length `m * T + 3 * (r + 1) * (m - 1)`. -/
noncomputable def noelRanganathanLiftSeqClique {r : ℕ} {V : Type*} {m : ℕ} {e₀ : Finset V}
    (he₀ : #e₀ = r) {T : ℕ} (e : Fin T → Finset V) (he : ∀ t : Fin T, #(e t) = r)
    (U : Fin T → Finset V) (hm : 1 ≤ m)
    (ν : Fin (m * T + 3 * (r + 1) * (m - 1))) :
    Finset (NoelRanganathanLiftVertex r V m) :=
  let B := T + 3 * (r + 1)
  have hb := noelRanganathanLiftSeqDivBounds hm ν
  if hrem : ν.1 % B < T then
    noelRanganathanApexEdge r V m ⟨ν.1 / B, hb.2.1⟩ (U ⟨ν.1 % B, hrem⟩)
  else
    noelRanganathanGadgetWindow he₀ he ⟨ν.1 / B, hb.2.2 hrem⟩
      ⟨ν.1 % B - T, by have hmod := Nat.mod_lt ν.1 hb.1; dsimp [B] at hmod ⊢; omega⟩

/-- Phase-branch evaluation of `noelRanganathanLiftSeqClique` when `ν.1 % (T + 3 * (r + 1)) < T`. -/
theorem noelRanganathanLiftSeqClique_of_mod_lt {r : ℕ} {V : Type*} {m : ℕ} {e₀ : Finset V}
    {he₀ : #e₀ = r} {T : ℕ} {e : Fin T → Finset V} {he : ∀ t : Fin T, #(e t) = r}
    {U : Fin T → Finset V} {hm : 1 ≤ m}
    {ν : Fin (m * T + 3 * (r + 1) * (m - 1))}
    (hrem : ν.1 % (T + 3 * (r + 1)) < T) (hi : ν.1 / (T + 3 * (r + 1)) < m) :
    noelRanganathanLiftSeqClique he₀ e he U hm ν =
      noelRanganathanApexEdge r V m ⟨ν.1 / (T + 3 * (r + 1)), hi⟩
        (U ⟨ν.1 % (T + 3 * (r + 1)), hrem⟩) := by
  unfold noelRanganathanLiftSeqClique
  dsimp only
  rw [dite_eq_left hrem]

/-- Transition-branch evaluation of `noelRanganathanLiftSeqClique` when
`¬ ν.1 % (T + 3 * (r + 1)) < T`. -/
theorem noelRanganathanLiftSeqClique_of_not_mod_lt {r : ℕ} {V : Type*} {m : ℕ} {e₀ : Finset V}
    {he₀ : #e₀ = r} {T : ℕ} {e : Fin T → Finset V} {he : ∀ t : Fin T, #(e t) = r}
    {U : Fin T → Finset V} {hm : 1 ≤ m}
    {ν : Fin (m * T + 3 * (r + 1) * (m - 1))}
    (hrem : ¬ ν.1 % (T + 3 * (r + 1)) < T) (hi : ν.1 / (T + 3 * (r + 1)) < m - 1)
    (hs : ν.1 % (T + 3 * (r + 1)) - T < 3 * (r + 1)) :
    noelRanganathanLiftSeqClique he₀ e he U hm ν =
      noelRanganathanGadgetWindow he₀ he ⟨ν.1 / (T + 3 * (r + 1)), hi⟩
        ⟨ν.1 % (T + 3 * (r + 1)) - T, hs⟩ := by
  unfold noelRanganathanLiftSeqClique
  dsimp only
  rw [dite_eq_right hrem]

private lemma noelRanganathanGadgetFace_inner_inj {r : ℕ} {V : Type*} {m : ℕ} {e₀ : Finset V}
    (he₀ : #e₀ = r) {T : ℕ} {e : Fin T → Finset V} (he : ∀ t : Fin T, #(e t) = r)
    (i : Fin (m - 1)) {s₁ s₂ : Fin (3 * (r + 1) + 1)}
    (hs₁ : s₁.1 < 3 * (r + 1)) (hs₂ : s₂.1 < 3 * (r + 1))
    (hEq : noelRanganathanGadgetFace he₀ he i s₁ = noelRanganathanGadgetFace he₀ he i s₂) :
    s₁.1 = s₂.1 := by
  classical
  have hle : ∀ {u v : Fin (3 * (r + 1) + 1)}, u.1 < 3 * (r + 1) → v.1 < 3 * (r + 1) →
      noelRanganathanGadgetFace he₀ he i u = noelRanganathanGadgetFace he₀ he i v → v.1 ≤ u.1 := by
    intro u v hu hv hFaceEq
    by_contra! huv
    by_cases hu1 : r + 1 ≤ u.1
    · have hz : noelRanganathanGadgetVertex he₀ he i ⟨u.1, by omega⟩ ∈
          noelRanganathanGadgetFace he₀ he i u := by
        rw [noelRanganathanGadgetFace_def]
        exact mem_image.mpr ⟨⟨u.1, by omega⟩,
          mem_filter.mpr ⟨mem_univ _, le_rfl, by dsimp only; omega⟩, rfl⟩
      rw [hFaceEq, noelRanganathanGadgetFace_def] at hz
      rcases mem_image.mp hz with ⟨a, ha, haEq⟩
      rcases (mem_filter.mp ha).2 with ⟨ha1, _⟩
      have h := congrArg Fin.val
        (noelRanganathanGadgetVertex_inj_right he₀ he i (by omega) hu1 haEq)
      dsimp only at h; omega
    · by_cases hv2 : v.1 < 2 * (r + 1)
      · have hz : noelRanganathanGadgetVertex he₀ he i ⟨u.1, by omega⟩ ∈
            noelRanganathanGadgetFace he₀ he i u := by
          rw [noelRanganathanGadgetFace_def]
          exact mem_image.mpr ⟨⟨u.1, by omega⟩,
            mem_filter.mpr ⟨mem_univ _, le_rfl, by dsimp only; omega⟩, rfl⟩
        rw [hFaceEq, noelRanganathanGadgetFace_def] at hz
        rcases mem_image.mp hz with ⟨a, ha, haEq⟩
        rcases (mem_filter.mp ha).2 with ⟨ha1, ha2⟩
        have h := congrArg Fin.val
          (noelRanganathanGadgetVertex_inj_left he₀ he i (by omega) (by omega) haEq)
        dsimp only at h; omega
      · have hz : noelRanganathanGadgetVertex he₀ he i ⟨v.1, by omega⟩ ∈
            noelRanganathanGadgetFace he₀ he i v := by
          rw [noelRanganathanGadgetFace_def]
          exact mem_image.mpr ⟨⟨v.1, by omega⟩,
            mem_filter.mpr ⟨mem_univ _, le_rfl, by dsimp only; omega⟩, rfl⟩
        rw [← hFaceEq, noelRanganathanGadgetFace_def] at hz
        rcases mem_image.mp hz with ⟨a, ha, haEq⟩
        rcases (mem_filter.mp ha).2 with ⟨_, ha2⟩
        have h := congrArg Fin.val
          (noelRanganathanGadgetVertex_inj_left he₀ he i (by omega) (by omega) haEq)
        dsimp only at h; omega
  exact Nat.le_antisymm (hle hs₂ hs₁ hEq.symm) (hle hs₁ hs₂ hEq)

/-- Injectivity of `noelRanganathanLiftSeqEdge` across all `m` phases and `m - 1` transitions. -/
theorem noelRanganathanLiftSeqEdge_injective {r : ℕ} {V : Type*} {e₀ : Finset V} (he₀ : #e₀ = r)
    {T : ℕ} {e : Fin T → Finset V} (he_notMem_e₀ : ∀ t : Fin T, e t ≠ e₀)
    (he_inj : Function.Injective e) (he_card : ∀ t : Fin T, #(e t) = r)
    {m : ℕ} (hm : 1 ≤ m) :
    Function.Injective (noelRanganathanLiftSeqEdge he₀ e he_card hm) := by
  classical
  intro ν₁ ν₂ hEq
  let B := T + 3 * (r + 1)
  have hB : 0 < B := by omega
  simp only [noelRanganathanLiftSeqEdge] at hEq
  split_ifs at hEq with h1 h2 h2
  · obtain ⟨hi, he⟩ := noelRanganathanApexEdge_inj hEq
    have hq : ν₁.1 / B = ν₂.1 / B := by simpa using congrArg Fin.val hi
    have hr' : ν₁.1 % B = ν₂.1 % B := by
      have := congrArg Fin.val (he_inj he); simpa using this
    exact Fin.ext (by
      have d1 := Nat.div_add_mod ν₁.1 B
      have d2 := Nat.div_add_mod ν₂.1 B
      rw [← d1, ← d2, hq, hr'])
  · set s₂ : Fin (3 * (r + 1) + 1) := ⟨ν₂.1 % B - T + 1, _⟩
    by_cases hs₂ : s₂.1 < 3 * (r + 1)
    · obtain ⟨c, hc⟩ := noelRanganathanGadgetFace_inner_has_dummy he₀ he_card _
        (by dsimp [s₂]; omega) hs₂
      rw [← hEq, mem_noelRanganathanApexEdge_iff] at hc
      rcases hc with h | ⟨_, _, h⟩ <;> cases h
    · have hs₂_eq : s₂ = Fin.last (3 * (r + 1)) := Fin.ext (by dsimp [Fin.last]; omega)
      rw [hs₂_eq, noelRanganathanGadgetFace_last] at hEq
      exact absurd (noelRanganathanApexEdge_inj hEq).2 (he_notMem_e₀ _)
  · set s₁ : Fin (3 * (r + 1) + 1) := ⟨ν₁.1 % B - T + 1, _⟩
    by_cases hs₁ : s₁.1 < 3 * (r + 1)
    · obtain ⟨c, hc⟩ := noelRanganathanGadgetFace_inner_has_dummy he₀ he_card _
        (by dsimp [s₁]; omega) hs₁
      rw [hEq, mem_noelRanganathanApexEdge_iff] at hc
      rcases hc with h | ⟨_, _, h⟩ <;> cases h
    · have hs₁_eq : s₁ = Fin.last (3 * (r + 1)) := Fin.ext (by dsimp [Fin.last]; omega)
      rw [hs₁_eq, noelRanganathanGadgetFace_last] at hEq
      exact absurd (noelRanganathanApexEdge_inj hEq).2.symm (he_notMem_e₀ _)
  · set i₁ : Fin (m - 1) := ⟨ν₁.1 / B, _⟩
    set i₂ : Fin (m - 1) := ⟨ν₂.1 / B, _⟩
    set s₁ : Fin (3 * (r + 1) + 1) := ⟨ν₁.1 % B - T + 1, _⟩
    set s₂ : Fin (3 * (r + 1) + 1) := ⟨ν₂.1 % B - T + 1, _⟩
    by_cases hs₁ : s₁.1 < 3 * (r + 1)
    · obtain ⟨c, hc⟩ := noelRanganathanGadgetFace_inner_has_dummy he₀ he_card i₁
        (by dsimp [s₁]; omega) hs₁
      rw [hEq, noelRanganathanGadgetFace_def] at hc
      rcases mem_image.mp hc with ⟨idx, _, hidx⟩
      rcases (noelRanganathanGadgetVertex_eq_dummy_iff he₀ he_card i₂ idx i₁ c).mp hidx with
        ⟨hi_eq, _⟩
      rw [show i₂ = i₁ from hi_eq.symm] at hEq
      by_cases hs₂ : s₂.1 < 3 * (r + 1)
      · have hs_eq := noelRanganathanGadgetFace_inner_inj he₀ he_card i₁ hs₁ hs₂ hEq
        have hq : ν₁.1 / B = ν₂.1 / B := congrArg Fin.val hi_eq
        have hr' : ν₁.1 % B = ν₂.1 % B := by
          dsimp only [s₁, s₂, Fin.val_mk] at hs_eq
          dsimp only [B] at *
          omega
        exact Fin.ext (by
          have d1 := Nat.div_add_mod ν₁.1 B
          have d2 := Nat.div_add_mod ν₂.1 B
          rw [← d1, ← d2, hq, hr'])
      · have hs₂_eq : s₂ = Fin.last (3 * (r + 1)) := Fin.ext (by dsimp [Fin.last]; omega)
        obtain ⟨c', hc'⟩ := noelRanganathanGadgetFace_inner_has_dummy he₀ he_card i₁
          (by dsimp [s₁]; omega) hs₁
        rw [hEq, hs₂_eq, noelRanganathanGadgetFace_last, mem_noelRanganathanApexEdge_iff] at hc'
        rcases hc' with h | ⟨_, _, h⟩ <;> cases h
    · have hs₁_eq : s₁ = Fin.last (3 * (r + 1)) := Fin.ext (by dsimp [Fin.last]; omega)
      by_cases hs₂ : s₂.1 < 3 * (r + 1)
      · obtain ⟨c, hc⟩ := noelRanganathanGadgetFace_inner_has_dummy he₀ he_card i₂
          (by dsimp [s₂]; omega) hs₂
        rw [← hEq, hs₁_eq, noelRanganathanGadgetFace_last, mem_noelRanganathanApexEdge_iff] at hc
        rcases hc with h | ⟨_, _, h⟩ <;> cases h
      · have hs₂_eq : s₂ = Fin.last (3 * (r + 1)) := Fin.ext (by dsimp [Fin.last]; omega)
        rw [hs₁_eq, hs₂_eq, noelRanganathanGadgetFace_last, noelRanganathanGadgetFace_last] at hEq
        have hi := congrArg Fin.val (noelRanganathanApexEdge_inj hEq).1
        dsimp [i₁, i₂] at hi
        have hq : ν₁.1 / B = ν₂.1 / B := by omega
        have hr' : ν₁.1 % B = ν₂.1 % B := by
          have hv1 := congrArg Fin.val hs₁_eq
          have hv2 := congrArg Fin.val hs₂_eq
          dsimp [s₁, s₂, Fin.last] at hv1 hv2; omega
        exact Fin.ext (by
          have d1 := Nat.div_add_mod ν₁.1 B
          have d2 := Nat.div_add_mod ν₂.1 B
          rw [← d1, ← d2, hq, hr'])

private lemma noelRanganathanLiftSeq_pred_aux {r : ℕ} {V : Type*} {m : ℕ} {e₀ : Finset V}
    (he₀ : #e₀ = r) {T : ℕ} (e : Fin T → Finset V) (he : ∀ t : Fin T, #(e t) = r)
    (hm : 1 ≤ m) (ν : Fin (m * T + 3 * (r + 1) * (m - 1))) :
    let B := T + 3 * (r + 1)
    Fin.cases (noelRanganathanApexEdge r V m ⟨0, hm⟩ e₀)
        (noelRanganathanLiftSeqEdge he₀ e he hm) ν.castSucc =
      if hrem : ν.1 % B < T then
        noelRanganathanApexEdge r V m ⟨ν.1 / B, (noelRanganathanLiftSeqDivBounds hm ν).2.1⟩
          (Fin.cases e₀ e (⟨ν.1 % B, hrem⟩ : Fin T).castSucc)
      else
        noelRanganathanGadgetFace he₀ he
          ⟨ν.1 / B, (noelRanganathanLiftSeqDivBounds hm ν).2.2 hrem⟩
          ⟨ν.1 % B - T, by
            have hmod := Nat.mod_lt ν.1 (noelRanganathanLiftSeqDivBounds hm ν).1
            dsimp [B] at hmod ⊢; omega⟩ := by
  intro B
  dsimp only [B]
  have hB : 0 < T + 3 * (r + 1) := by omega
  rcases ν with ⟨nv, hnv⟩
  cases nv with
  | zero =>
    have hcast : ((⟨0, hnv⟩ : Fin (m * T + 3 * (r + 1) * (m - 1))).castSucc) = 0 := rfl
    rw [hcast, Fin.cases_zero]
    split_ifs with hrem
    · simp only [Nat.zero_div, Nat.zero_mod]; rfl
    · simp only [Nat.zero_div, Nat.zero_mod, Nat.zero_sub]
      have h0 : (⟨0, by omega⟩ : Fin (3 * (r + 1) + 1)) = 0 := rfl
      rw [h0, noelRanganathanGadgetFace_zero]
      cases T with | zero => rw [noelRanganathanLastEdge_def]; rfl | succ _ => simp at hrem
  | succ k =>
    have hcast : ((⟨k + 1, hnv⟩ : Fin (m * T + 3 * (r + 1) * (m - 1))).castSucc) =
        Fin.succ ⟨k, by omega⟩ := rfl
    rw [hcast, Fin.cases_succ, noelRanganathanLiftSeqEdge]
    dsimp only [Fin.val_mk, Fin.val_succ]
    by_cases hmod0 : (k + 1) % (T + 3 * (r + 1)) = 0
    · obtain ⟨q, hq_eq⟩ := Nat.dvd_of_mod_eq_zero hmod0
      rw [Nat.mul_comm] at hq_eq
      have hq_pos : 1 ≤ q := by cases q with | zero => simp at hq_eq | succ _ => omega
      have hdiv_succ : (k + 1) / (T + 3 * (r + 1)) = q := by
        rw [hq_eq, Nat.mul_div_cancel _ hB]
      have hk_eq : k = (q - 1) * (T + 3 * (r + 1)) + (T + 3 * (r + 1) - 1) := by
        have hqB : q * (T + 3 * (r + 1)) = (q - 1) * (T + 3 * (r + 1)) + (T + 3 * (r + 1)) := by
          cases q with | zero => omega | succ q' => simp [Nat.succ_mul]
        omega
      have hk_div : k / (T + 3 * (r + 1)) = q - 1 := by
        rw [hk_eq, Nat.add_comm ((q - 1) * (T + 3 * (r + 1))) (T + 3 * (r + 1) - 1),
          Nat.add_mul_div_right _ _ hB,
          Nat.div_eq_of_lt (by omega : T + 3 * (r + 1) - 1 < T + 3 * (r + 1)), Nat.zero_add]
      have hk_mod : k % (T + 3 * (r + 1)) = T + 3 * (r + 1) - 1 := by
        rw [hk_eq, Nat.add_comm ((q - 1) * (T + 3 * (r + 1))) (T + 3 * (r + 1) - 1),
          Nat.add_mul_mod_self_right,
          Nat.mod_eq_of_lt (by omega : T + 3 * (r + 1) - 1 < T + 3 * (r + 1))]
      have hnot_rem_k : ¬ (k % (T + 3 * (r + 1)) < T) := by omega
      simp only [hnot_rem_k, ↓reduceDIte]
      have hs_last : (⟨k % (T + 3 * (r + 1)) - T + 1, by have := Nat.mod_lt k hB; omega⟩ :
            Fin (3 * (r + 1) + 1)) = Fin.last (3 * (r + 1)) := by
          ext; dsimp [Fin.last]; omega
      rw [hs_last, noelRanganathanGadgetFace_last]
      by_cases hrem_s : (k + 1) % (T + 3 * (r + 1)) < T
      · simp only [hrem_s, ↓reduceDIte]
        have h0fin : (⟨(k + 1) % (T + 3 * (r + 1)), hrem_s⟩ : Fin T).castSucc = 0 := by
          ext; dsimp; exact hmod0
        rw [h0fin, Fin.cases_zero]
        congr 1; ext; dsimp; omega
      · simp only [hrem_s, ↓reduceDIte]
        have h0fin : (⟨(k + 1) % (T + 3 * (r + 1)) - T, by
              have := Nat.mod_lt (k + 1) hB; omega⟩ :
            Fin (3 * (r + 1) + 1)) = 0 := by
          ext; dsimp; omega
        rw [h0fin, noelRanganathanGadgetFace_zero]
        have hlast_T : noelRanganathanLastEdge e₀ e = e₀ := by
          cases T with
          | zero => rw [noelRanganathanLastEdge_def]; rfl
          | succ _ => simp at hmod0 hrem_s; omega
        rw [hlast_T]
        congr 1; ext; dsimp; omega
    · have hk_div : k / (T + 3 * (r + 1)) = (k + 1) / (T + 3 * (r + 1)) := by
        have d1 := Nat.div_add_mod k (T + 3 * (r + 1))
        have d2 := Nat.div_add_mod (k + 1) (T + 3 * (r + 1))
        have m1 := Nat.mod_lt k hB
        have m2 := Nat.mod_lt (k + 1) hB
        have htri : k / (T + 3 * (r + 1)) < (k + 1) / (T + 3 * (r + 1)) ∨
            (k + 1) / (T + 3 * (r + 1)) < k / (T + 3 * (r + 1)) ∨
            k / (T + 3 * (r + 1)) = (k + 1) / (T + 3 * (r + 1)) := by omega
        rcases htri with h1 | h1 | h1
        · have hle : (T + 3 * (r + 1)) * (k / (T + 3 * (r + 1)) + 1) ≤
              (T + 3 * (r + 1)) * ((k + 1) / (T + 3 * (r + 1))) := Nat.mul_le_mul_left _ h1
          rw [Nat.mul_add, Nat.mul_one] at hle; omega
        · have hle : (T + 3 * (r + 1)) * ((k + 1) / (T + 3 * (r + 1)) + 1) ≤
              (T + 3 * (r + 1)) * (k / (T + 3 * (r + 1))) := Nat.mul_le_mul_left _ h1
          rw [Nat.mul_add, Nat.mul_one] at hle; omega
        · exact h1
      have hk_mod : k % (T + 3 * (r + 1)) + 1 = (k + 1) % (T + 3 * (r + 1)) := by
        have d1 := Nat.div_add_mod k (T + 3 * (r + 1))
        have d2 := Nat.div_add_mod (k + 1) (T + 3 * (r + 1))
        rw [hk_div] at d1; omega
      by_cases hrem_s : (k + 1) % (T + 3 * (r + 1)) < T
      · have hrem_k : k % (T + 3 * (r + 1)) < T := by omega
        simp only [hrem_k, hrem_s, ↓reduceDIte]
        have hfin : (⟨(k + 1) % (T + 3 * (r + 1)), hrem_s⟩ : Fin T).castSucc =
            Fin.succ ⟨k % (T + 3 * (r + 1)), hrem_k⟩ := by
          ext; dsimp; omega
        rw [hfin, Fin.cases_succ]
        congr 1
        ext; dsimp; exact hk_div
      · by_cases heqT : (k + 1) % (T + 3 * (r + 1)) = T
        · have hrem_k : k % (T + 3 * (r + 1)) < T := by omega
          simp only [hrem_k, hrem_s, ↓reduceDIte]
          have hs0 : (⟨(k + 1) % (T + 3 * (r + 1)) - T, by
                have := Nat.mod_lt (k + 1) hB; omega⟩ :
                Fin (3 * (r + 1) + 1)) = 0 := by
              ext; dsimp; omega
          rw [hs0, noelRanganathanGadgetFace_zero]
          have hlast_eq : e ⟨k % (T + 3 * (r + 1)), hrem_k⟩ = noelRanganathanLastEdge e₀ e := by
            cases T with
            | zero => omega
            | succ T' =>
              have hfin : (⟨k % (T' + 1 + 3 * (r + 1)), hrem_k⟩ : Fin (T' + 1)) = Fin.last T' := by
                ext; dsimp [Fin.last]; omega
              rw [hfin, noelRanganathanLastEdge_def]; rfl
          rw [hlast_eq]
          congr 1
          ext; dsimp; exact hk_div
        · have hrem_k : ¬ (k % (T + 3 * (r + 1)) < T) := by omega
          simp only [hrem_k, hrem_s, ↓reduceDIte]
          congr 1
          · ext; dsimp; exact hk_div
          · ext; dsimp; omega

/-- Phase-branch predecessor formula for `noelRanganathanLiftSeqEdge` when
`ν.1 % (T + 3 * (r + 1)) < T`. -/
theorem noelRanganathanLiftSeq_pred_of_mod_lt {r : ℕ} {V : Type*} {m : ℕ} {e₀ : Finset V}
    {he₀ : #e₀ = r} {T : ℕ} {e : Fin T → Finset V} {he : ∀ t : Fin T, #(e t) = r}
    {hm : 1 ≤ m} {ν : Fin (m * T + 3 * (r + 1) * (m - 1))}
    (hrem : ν.1 % (T + 3 * (r + 1)) < T) (hi : ν.1 / (T + 3 * (r + 1)) < m) :
    Fin.cases (noelRanganathanApexEdge r V m ⟨0, hm⟩ e₀)
        (noelRanganathanLiftSeqEdge he₀ e he hm) ν.castSucc =
      noelRanganathanApexEdge r V m ⟨ν.1 / (T + 3 * (r + 1)), hi⟩
        (Fin.cases e₀ e (⟨ν.1 % (T + 3 * (r + 1)), hrem⟩ : Fin T).castSucc) := by
  have h := noelRanganathanLiftSeq_pred_aux he₀ e he hm ν
  dsimp only at h
  rw [dite_eq_left hrem] at h
  exact h

/-- Transition-branch predecessor formula for `noelRanganathanLiftSeqEdge` when
`¬ ν.1 % (T + 3 * (r + 1)) < T`. -/
theorem noelRanganathanLiftSeq_pred_of_not_mod_lt {r : ℕ} {V : Type*} {m : ℕ} {e₀ : Finset V}
    {he₀ : #e₀ = r} {T : ℕ} {e : Fin T → Finset V} {he : ∀ t : Fin T, #(e t) = r}
    {hm : 1 ≤ m} {ν : Fin (m * T + 3 * (r + 1) * (m - 1))}
    (hrem : ¬ ν.1 % (T + 3 * (r + 1)) < T) (hi : ν.1 / (T + 3 * (r + 1)) < m - 1)
    (hs : ν.1 % (T + 3 * (r + 1)) - T < 3 * (r + 1) + 1) :
    Fin.cases (noelRanganathanApexEdge r V m ⟨0, hm⟩ e₀)
        (noelRanganathanLiftSeqEdge he₀ e he hm) ν.castSucc =
      noelRanganathanGadgetFace he₀ he ⟨ν.1 / (T + 3 * (r + 1)), hi⟩
        ⟨ν.1 % (T + 3 * (r + 1)) - T, hs⟩ := by
  have h := noelRanganathanLiftSeq_pred_aux he₀ e he hm ν
  dsimp only at h
  rw [dite_eq_right hrem] at h
  exact h

end NoelRanganathanSequence

end HypergraphBootstrapPercolation

namespace TauCeti.UniformHypergraph

open HypergraphBootstrapPercolation

section NoelRanganathanLiftSequence

variable {r : ℕ} {V : Type*}

/-- Lifted `(r + 1)`-uniform hypergraph built from `G₀` and a concrete chain witness `(e₀, e)`. -/
noncomputable def noelRanganathanLiftOfWitness [Fintype V] (G₀ : UniformHypergraph r V)
    (e₀ : Finset V) {T : ℕ} (e : Fin T → Finset V) (m : ℕ) (hm : 1 ≤ m) :
    UniformHypergraph (r + 1) (NoelRanganathanLiftVertex r V m) :=
  ⟨noelRanganathanLiftEdgesOfWitness G₀ e₀ e m hm,
    fun _ hf ↦ card_noelRanganathanLiftEdgesOfWitness G₀ e₀ e m hm hf⟩

/-- Hyperedge set of `noelRanganathanLiftOfWitness`. -/
@[simp, grind =] theorem noelRanganathanLiftOfWitness_edges [Fintype V]
    (G₀ : UniformHypergraph r V) (e₀ : Finset V) {T : ℕ} (e : Fin T → Finset V)
    (m : ℕ) (hm : 1 ≤ m) :
    (noelRanganathanLiftOfWitness G₀ e₀ e m hm).edges =
      noelRanganathanLiftEdgesOfWitness G₀ e₀ e m hm := by rfl

/-- Every candidate edge in `noelRanganathanLiftSeqEdge` lies outside
`noelRanganathanLiftEdgesOfWitness`. -/
theorem noelRanganathanLiftSeqEdge_notMem [Fintype V] {G₀ : UniformHypergraph r V}
    {e₀ : Finset V} (he₀ : e₀ ∈ G₀.edges) {T : ℕ} {e : Fin T → Finset V}
    (he_notMem : ∀ t : Fin T, e t ∉ G₀.edges) (he_card : ∀ t : Fin T, #(e t) = r)
    {m : ℕ} (hm : 1 ≤ m)
    (ν : Fin (m * T + 3 * (r + 1) * (m - 1))) :
    noelRanganathanLiftSeqEdge (G₀.edge_card e₀ he₀) e he_card hm ν ∉
      noelRanganathanLiftEdgesOfWitness G₀ e₀ e m hm := by
  classical
  rw [noelRanganathanLiftEdgesOfWitness_def, dite_eq_left ⟨he₀, he_card⟩]
  simp only [noelRanganathanLiftSeqEdge]
  split_ifs with hrem
  · set i : Fin m := ⟨ν.1 / (T + 3 * (r + 1)), _⟩
    set t : Fin T := ⟨ν.1 % (T + 3 * (r + 1)), hrem⟩
    rw [mem_insert, mem_union, mem_union, mem_powersetCard, mem_biUnion, mem_biUnion]
    rintro (h0 | ⟨hbase, _⟩ | ⟨j, _, hj⟩ | ⟨j, _, hgad⟩)
    · exact he_notMem t ((noelRanganathanApexEdge_inj h0).2 ▸ he₀)
    · have hapex : (NoelRanganathanLiftVertex.apex i : NoelRanganathanLiftVertex r V m) ∈
          univ.image (noelRanganathanBaseEmb r V m) :=
        hbase (mem_noelRanganathanApexEdge_iff.mpr (.inl rfl))
      rcases mem_image.mp hapex with ⟨_, _, h⟩
      simp only [noelRanganathanBaseEmb_apply] at h; cases h
    · rcases mem_image.mp hj with ⟨g, hg, hEq⟩
      exact he_notMem t ((noelRanganathanApexEdge_inj hEq).2 ▸ (mem_eraseEdge_edges_iff.mp hg).2)
    · rcases mem_biUnion.mp hgad with ⟨s, _, hs⟩
      exact noelRanganathanApexEdge_notMem_gadgetEdges (G₀.edge_card e₀ he₀) he_card i (e t) j s hs
  · set i : Fin (m - 1) := ⟨ν.1 / (T + 3 * (r + 1)), _⟩
    set s : Fin (3 * (r + 1) + 1) := ⟨ν.1 % (T + 3 * (r + 1)) - T + 1, _⟩
    by_cases hs_last : s.1 < 3 * (r + 1)
    · obtain ⟨c, hc⟩ := noelRanganathanGadgetFace_inner_has_dummy (G₀.edge_card e₀ he₀) he_card i
        (by dsimp [s]; omega) hs_last
      rw [mem_insert, mem_union, mem_union, mem_powersetCard, mem_biUnion, mem_biUnion]
      rintro (h0 | ⟨hbase, _⟩ | ⟨j, _, hj⟩ | ⟨j, _, hgad⟩)
      · rw [h0, mem_noelRanganathanApexEdge_iff] at hc
        rcases hc with h1 | ⟨_, _, h2⟩
        · cases h1
        · cases h2
      · rcases mem_image.mp (hbase hc) with ⟨_, _, h⟩
        simp only [noelRanganathanBaseEmb_apply] at h; cases h
      · rcases mem_image.mp hj with ⟨g, _, hEq⟩
        rw [← hEq, mem_noelRanganathanApexEdge_iff] at hc
        rcases hc with h1 | ⟨_, _, h2⟩
        · cases h1
        · cases h2
      · rcases mem_biUnion.mp hgad with ⟨s', _, hs'⟩
        exact noelRanganathanGadgetFace_inner_notMem_gadgetEdges (G₀.edge_card e₀ he₀) he_card i
          (by dsimp [s]; omega) hs_last j s' hs'
    · have hs_eq : s = Fin.last (3 * (r + 1)) := Fin.ext (by dsimp [Fin.last]; omega)
      rw [hs_eq, noelRanganathanGadgetFace_last]
      rw [mem_insert, mem_union, mem_union, mem_powersetCard, mem_biUnion, mem_biUnion]
      rintro (h0 | ⟨hbase, _⟩ | ⟨j, _, hj⟩ | ⟨j, _, hgad⟩)
      · have hi := congrArg Fin.val (noelRanganathanApexEdge_inj h0).1; dsimp at hi; omega
      · rcases mem_image.mp (hbase (mem_noelRanganathanApexEdge_iff.mpr (.inl rfl))) with
          ⟨_, _, h⟩
        simp only [noelRanganathanBaseEmb_apply] at h; cases h
      · rcases mem_image.mp hj with ⟨g, hg, hEq⟩
        rw [← (noelRanganathanApexEdge_inj hEq).2] at hg
        exact (mem_eraseEdge_edges_iff.mp hg).1 rfl
      · rcases mem_biUnion.mp hgad with ⟨s', _, hs'⟩
        exact noelRanganathanApexEdge_notMem_gadgetEdges (G₀.edge_card e₀ he₀) he_card _ e₀ j s' hs'

/-- Unified forward-step admissibility (`strong = false` for Condition `(a)`, `strong = true` for
Condition `(a⁺)`) along `noelRanganathanLiftSeqEdge` and `noelRanganathanLiftSeqClique`. -/
theorem noelRanganathanLiftSeq_ha_gen [Fintype V] {G₀ : UniformHypergraph r V}
    {e₀ : Finset V} (he₀ : e₀ ∈ G₀.edges) {T : ℕ}
    {e : Fin T → Finset V} {U : Fin T → Finset V}
    (he_card : ∀ t : Fin T, #(e t) = r) (hU_card : ∀ t : Fin T, #(U t) = r + 1)
    (strong : Bool)
    (ha : ∀ t : Fin T,
      Fin.cases e₀ e t.castSucc ∈ (U t).powersetCard r ∧
      e t ∈ (U t).powersetCard r ∧
      ∀ f ∈ (U t).powersetCard r, f ≠ Fin.cases e₀ e t.castSucc → f ≠ e t →
        if strong then f ∈ (G₀.eraseEdge e₀).edges
        else f ∈ G₀.edges ∨ ∃ t' : Fin T, t'.1 < t.1 ∧ e t' = f)
    {m : ℕ} (hm : 1 ≤ m)
    (ν : Fin (m * T + 3 * (r + 1) * (m - 1))) :
    let Glift := noelRanganathanLiftOfWitness G₀ e₀ e m hm
    let el0 := noelRanganathanApexEdge r V m ⟨0, hm⟩ e₀
    let el := noelRanganathanLiftSeqEdge (G₀.edge_card e₀ he₀) e he_card hm
    let Ul := noelRanganathanLiftSeqClique (G₀.edge_card e₀ he₀) e he_card U hm
    Fin.cases el0 el ν.castSucc ∈ (Ul ν).powersetCard (r + 1) ∧
    el ν ∈ (Ul ν).powersetCard (r + 1) ∧
    ∀ f ∈ (Ul ν).powersetCard (r + 1), f ≠ Fin.cases el0 el ν.castSucc → f ≠ el ν →
      if strong then f ∈ (Glift.eraseEdge el0).edges
      else f ∈ Glift.edges ∨
        ∃ ν' : Fin (m * T + 3 * (r + 1) * (m - 1)), ν'.1 < ν.1 ∧ el ν' = f := by
  classical
  intro Glift el0 el Ul
  have hpred := noelRanganathanLiftSeq_pred_aux (G₀.edge_card e₀ he₀) e he_card hm ν
  dsimp [el0, el, Ul] at hpred ⊢
  rw [hpred]
  simp only [noelRanganathanLiftSeqEdge, noelRanganathanLiftSeqClique]
  by_cases hrem : ν.1 % (T + 3 * (r + 1)) < T
  · simp only [hrem, ↓reduceDIte]
    set i : Fin m := ⟨ν.1 / (T + 3 * (r + 1)), _⟩
    set t : Fin T := ⟨ν.1 % (T + 3 * (r + 1)), hrem⟩
    refine ⟨?_, ?_, fun g hg hg1 hg2 ↦ ?_⟩
    · refine mem_powersetCard.mpr ⟨?_, card_noelRanganathanApexEdge i
        (mem_powersetCard.mp (ha t).1).2⟩
      intro x hx
      rcases mem_noelRanganathanApexEdge_iff.mp hx with rfl | ⟨v, hv, rfl⟩
      · exact mem_noelRanganathanApexEdge_iff.mpr (.inl rfl)
      · exact mem_noelRanganathanApexEdge_iff.mpr
          (.inr ⟨v, (mem_powersetCard.mp (ha t).1).1 hv, rfl⟩)
    · refine mem_powersetCard.mpr ⟨?_, card_noelRanganathanApexEdge i
        (mem_powersetCard.mp (ha t).2.1).2⟩
      intro x hx
      rcases mem_noelRanganathanApexEdge_iff.mp hx with rfl | ⟨v, hv, rfl⟩
      · exact mem_noelRanganathanApexEdge_iff.mpr (.inl rfl)
      · exact mem_noelRanganathanApexEdge_iff.mpr
          (.inr ⟨v, (mem_powersetCard.mp (ha t).2.1).1 hv, rfl⟩)
    · rcases mem_powersetCard.mp hg with ⟨hgsub, hgcard⟩
      by_cases hapex : (NoelRanganathanLiftVertex.apex i : NoelRanganathanLiftVertex r V m) ∈ g
      · let f : Finset V := (g.erase (.apex i)).preimage (noelRanganathanBaseEmb r V m)
          (noelRanganathanBaseEmb r V m).injective.injOn
        have hg_eq : noelRanganathanApexEdge r V m i f = g := by
          ext x
          simp only [mem_noelRanganathanApexEdge_iff, f, mem_preimage, mem_erase,
            noelRanganathanBaseEmb_apply]
          constructor
          · rintro (rfl | ⟨v, ⟨_, hv⟩, rfl⟩)
            · exact hapex
            · exact hv
          · intro hxg
            rcases mem_noelRanganathanApexEdge_iff.mp (hgsub hxg) with rfl | ⟨v, _, rfl⟩
            · exact .inl rfl
            · exact .inr ⟨v, ⟨by simp, hxg⟩, rfl⟩
        have hfU : f ∈ (U t).powersetCard r := by
          refine mem_powersetCard.mpr ⟨fun v hv ↦ ?_, ?_⟩
          · have hbv : (NoelRanganathanLiftVertex.base v : NoelRanganathanLiftVertex r V m) ∈
                noelRanganathanApexEdge r V m i f :=
              mem_noelRanganathanApexEdge_iff.mpr (.inr ⟨v, hv, rfl⟩)
            rw [hg_eq] at hbv
            rcases mem_noelRanganathanApexEdge_iff.mp (hgsub hbv) with h | ⟨w, hw, hwEq⟩
            · cases h
            · exact (NoelRanganathanLiftVertex.base.inj hwEq) ▸ hw
          · have hnot : (NoelRanganathanLiftVertex.apex i : NoelRanganathanLiftVertex r V m) ∉
                f.map (noelRanganathanBaseEmb r V m) := by simp [noelRanganathanBaseEmb_apply]
            have hc2 : #(noelRanganathanApexEdge r V m i f) = #f + 1 := by
              rw [noelRanganathanApexEdge_def, card_insert_of_notMem hnot, card_map]
            rw [hg_eq, hgcard] at hc2; omega
        have hfat := (ha t).2.2 f hfU (fun hEq ↦ hg1 (hg_eq ▸ congrArg _ hEq))
          (fun hEq ↦ hg2 (hg_eq ▸ congrArg _ hEq))
        have hmem_erase : ∀ (hf_er : f ∈ (G₀.eraseEdge e₀).edges),
            g ∈ (Glift.eraseEdge el0).edges := by
          intro hf_er
          rw [mem_eraseEdge_edges_iff]
          refine ⟨fun hEq0 ↦ (mem_eraseEdge_edges_iff.mp hf_er).1
              (noelRanganathanApexEdge_inj (hg_eq.trans hEq0)).2, ?_⟩
          rw [noelRanganathanLiftOfWitness_edges, noelRanganathanLiftEdgesOfWitness_def,
            dite_eq_left ⟨he₀, he_card⟩, ← hg_eq]
          exact mem_insert_of_mem (mem_union_right _ (mem_union_left _
            (mem_biUnion.mpr ⟨i, mem_univ _, mem_image_of_mem _ hf_er⟩)))
        cases strong with
        | true => exact hmem_erase hfat
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          rcases hfat with hfG | ⟨t', ht', hf_eq⟩
          · by_cases hfe₀ : f = e₀
            · rw [hfe₀] at hg_eq
              by_cases hi0 : i.1 = 0
              · refine .inl ?_
                rw [noelRanganathanLiftOfWitness_edges, noelRanganathanLiftEdgesOfWitness_def,
                  dite_eq_left ⟨he₀, he_card⟩, ← hg_eq]
                have hi_eq : i = ⟨0, hm⟩ := Fin.ext hi0
                rw [hi_eq]; exact mem_insert_self _ _
              · dsimp [i, t] at *
                have hmul_comm : (T + 3 * (r + 1)) * (ν.1 / (T + 3 * (r + 1))) =
                    (ν.1 / (T + 3 * (r + 1))) * (T + 3 * (r + 1)) := Nat.mul_comm _ _
                have hi_sub : (ν.1 / (T + 3 * (r + 1)) - 1) * (T + 3 * (r + 1)) +
                    (T + 3 * (r + 1)) = (ν.1 / (T + 3 * (r + 1))) * (T + 3 * (r + 1)) := by
                  cases hi' : ν.1 / (T + 3 * (r + 1)) with
                  | zero => exact absurd hi' hi0
                  | succ i'' => simp [Nat.succ_mul]
                refine .inr ⟨⟨(ν.1 / (T + 3 * (r + 1)) - 1) * (T + 3 * (r + 1)) + T +
                    (3 * (r + 1) - 1), by
                  have hdiv := Nat.div_add_mod ν.1 (T + 3 * (r + 1)); omega⟩, by
                  have hdiv := Nat.div_add_mod ν.1 (T + 3 * (r + 1))
                  dsimp only [Fin.val_mk]; omega, by
                  set B := T + 3 * (r + 1)
                  have hB : 0 < B := by omega
                  have hrew : (ν.1 / B - 1) * B + T + (3 * (r + 1) - 1) =
                      (B - 1) + (ν.1 / B - 1) * B := by dsimp [B]; omega
                  have hq_eq : ((ν.1 / B - 1) * B + T + (3 * (r + 1) - 1)) / B = ν.1 / B - 1 := by
                    rw [hrew, Nat.add_mul_div_right _ _ hB,
                      Nat.div_eq_of_lt (by omega : B - 1 < B), Nat.zero_add]
                  have hr_eq : ((ν.1 / B - 1) * B + T + (3 * (r + 1) - 1)) % B = B - 1 := by
                    rw [hrew, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega : B - 1 < B)]
                  have hnot : ¬ (((ν.1 / B - 1) * B + T + (3 * (r + 1) - 1)) % B < T) := by
                    rw [hr_eq]; dsimp [B]; omega
                  split_ifs with h1
                  · exact absurd h1 hnot
                  · have hslast : (⟨((ν.1 / (T + 3 * (r + 1)) - 1) * (T + 3 * (r + 1)) + T +
                        (3 * (r + 1) - 1)) % (T + 3 * (r + 1)) - T + 1, by
                        have := Nat.mod_lt ((ν.1 / B - 1) * B + T + (3 * (r + 1) - 1)) hB
                        dsimp [B] at this; omega⟩ :
                        Fin (3 * (r + 1) + 1)) = Fin.last (3 * (r + 1)) := by
                      ext; dsimp [Fin.last]; dsimp [B] at hr_eq; omega
                    rw [hslast, noelRanganathanGadgetFace_last]
                    simp only [B] at hq_eq hi0
                    exact (congrArg (fun j ↦ noelRanganathanApexEdge r V m j e₀)
                      (Fin.ext (by
                        dsimp only
                        rw [hq_eq]
                        exact Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hi0)))).trans hg_eq⟩
            · exact .inl (mem_eraseEdge_edges_iff.mp (hmem_erase
                (mem_eraseEdge_edges_iff.mpr ⟨hfe₀, hfG⟩))).2
          · dsimp [i, t] at *
            have hmul_comm : (T + 3 * (r + 1)) * (ν.1 / (T + 3 * (r + 1))) =
                (ν.1 / (T + 3 * (r + 1))) * (T + 3 * (r + 1)) := Nat.mul_comm _ _
            refine .inr ⟨⟨(ν.1 / (T + 3 * (r + 1))) * (T + 3 * (r + 1)) + t'.1, by
              have hdiv := Nat.div_add_mod ν.1 (T + 3 * (r + 1)); omega⟩, by
              have hdiv := Nat.div_add_mod ν.1 (T + 3 * (r + 1))
              dsimp only [Fin.val_mk]; omega, ?_⟩
            set B := T + 3 * (r + 1)
            have hB : 0 < B := by omega
            have hq_eq : ((ν.1 / B) * B + t'.1) / B = ν.1 / B := by
              rw [Nat.add_comm ((ν.1 / B) * B) t'.1, Nat.add_mul_div_right _ _ hB,
                Nat.div_eq_of_lt (by dsimp [B]; omega : t'.1 < B), Nat.zero_add]
            have hr_eq : ((ν.1 / B) * B + t'.1) % B = t'.1 := by
              rw [Nat.add_comm ((ν.1 / B) * B) t'.1, Nat.add_mul_mod_self_right,
                Nat.mod_eq_of_lt (by dsimp [B]; omega : t'.1 < B)]
            have hrem' : ((ν.1 / B) * B + t'.1) % B < T := by rw [hr_eq]; exact t'.2
            split_ifs with h1
            · rw [← hg_eq, ← hf_eq]
              congr 1
              · ext; dsimp; exact hq_eq
              · congr 1; ext; dsimp; exact hr_eq
            · exact absurd hrem' h1
      · have hg_eq : g = (U t).map (noelRanganathanBaseEmb r V m) := by
          refine eq_of_subset_of_card_le (fun x hxg ↦ ?_)
            (by rw [card_map, hU_card t, hgcard])
          rcases mem_noelRanganathanApexEdge_iff.mp (hgsub hxg) with rfl | ⟨v, hv, rfl⟩
          · exact absurd hxg hapex
          · rw [← noelRanganathanBaseEmb_apply r V m v]; exact mem_map_of_mem _ hv
        have hg_erase : g ∈ (Glift.eraseEdge el0).edges := by
          rw [mem_eraseEdge_edges_iff]
          refine ⟨fun hEq0 ↦ ?_, ?_⟩
          · have hapex0 : (NoelRanganathanLiftVertex.apex ⟨0, hm⟩ :
                NoelRanganathanLiftVertex r V m) ∈ g :=
              hEq0.symm ▸ mem_noelRanganathanApexEdge_iff.mpr (.inl rfl)
            rw [hg_eq, mem_map] at hapex0
            rcases hapex0 with ⟨_, _, h⟩
            simp only [noelRanganathanBaseEmb_apply] at h; cases h
          · rw [noelRanganathanLiftOfWitness_edges, noelRanganathanLiftEdgesOfWitness_def,
              dite_eq_left ⟨he₀, he_card⟩, hg_eq]
            refine mem_insert_of_mem (mem_union_left _ (mem_powersetCard.mpr ⟨fun x hx ↦ ?_, by
              rw [card_map, hU_card t]⟩))
            rcases mem_map.mp hx with ⟨v, _, rfl⟩
            exact mem_image_of_mem _ (mem_univ v)
        cases strong with
        | true => exact hg_erase
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          exact .inl (mem_eraseEdge_edges_iff.mp hg_erase).2
  · simp only [hrem, ↓reduceDIte]
    set i : Fin (m - 1) := ⟨ν.1 / (T + 3 * (r + 1)), _⟩
    set s : Fin (3 * (r + 1)) := ⟨ν.1 % (T + 3 * (r + 1)) - T, _⟩
    refine ⟨noelRanganathanGadgetFace_castSucc_mem_window_powersetCard (G₀.edge_card e₀ he₀)
        he_card i s,
      noelRanganathanGadgetFace_succ_mem_window_powersetCard (G₀.edge_card e₀ he₀) he_card i s,
      fun g hg hg1 hg2 ↦ ?_⟩
    have hgB : g ∈ noelRanganathanGadgetEdges (G₀.edge_card e₀ he₀) he_card i s := by
      rw [noelRanganathanGadgetEdges_def]
      exact mem_erase.mpr ⟨hg2, mem_erase.mpr ⟨hg1, hg⟩⟩
    have hg_erase : g ∈ (Glift.eraseEdge el0).edges := by
      rw [mem_eraseEdge_edges_iff]
      refine ⟨fun hEq0 ↦ ?_, ?_⟩
      · obtain ⟨c, hc⟩ := mem_noelRanganathanGadgetEdges_has_dummy (G₀.edge_card e₀ he₀) he_card hgB
        dsimp [el0] at hEq0
        rw [hEq0, mem_noelRanganathanApexEdge_iff] at hc
        rcases hc with h | ⟨_, _, h⟩ <;> cases h
      · rw [noelRanganathanLiftOfWitness_edges, noelRanganathanLiftEdgesOfWitness_def,
          dite_eq_left ⟨he₀, he_card⟩]
        exact mem_insert_of_mem (mem_union_right _ (mem_union_right _
          (mem_biUnion.mpr ⟨i, mem_univ _, mem_biUnion.mpr ⟨s, mem_univ _, hgB⟩⟩)))
    cases strong with
    | true => exact hg_erase
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact .inl (mem_eraseEdge_edges_iff.mp hg_erase).2

end NoelRanganathanLiftSequence

end TauCeti.UniformHypergraph
