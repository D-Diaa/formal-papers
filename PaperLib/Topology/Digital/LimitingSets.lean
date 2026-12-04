/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.Domination.Basic
public import PaperLib.Topology.Digital.Continuity
public import PaperLib.Topology.Digital.GridAdjacency
public import PaperLib.Topology.Digital.LocalIsomorphism

import Mathlib.Tactic.FinCases

/-!
# Limiting Sets, Cold Sets, Freezing Sets, and Lattice Boundary Freezing

Reusable digital topology theory of `(m, n)`-limiting sets (`SimpleGraph.IsLimitingSet`), `s`-cold
sets (`SimpleGraph.IsSColdSet`), freezing sets (`SimpleGraph.IsFreezingSet`), and their minimal
counterparts (`SimpleGraph.IsMinimalLimitingSet`, `SimpleGraph.IsMinimalSColdSet`,
`SimpleGraph.IsMinimalFreezingSet`) on arbitrary simple graphs `G : SimpleGraph V`, together with
the dominating-set limiting bound, the unique-shortest-walk fixed-point theorem, lattice coordinate
projection continuity, pulling lemmas, lattice boundary freezing, and box corner freezing and
minimality.

## Main declarations

* **Limiting, `s`-cold, and freezing sets**: `SimpleGraph.IsLimitingSet`,
  `SimpleGraph.isLimitingSet_def`, `SimpleGraph.isLimitingSet_iff`,
  `SimpleGraph.IsLimitingSet.mono_left`, `SimpleGraph.IsLimitingSet.mono_params`,
  `SimpleGraph.isLimitingSet_univ_of_le`, `SimpleGraph.isLimitingSet_iff_dist`,
  `SimpleGraph.Iso.isLimitingSet_image_iff`, `SimpleGraph.IsMinimalLimitingSet`,
  `SimpleGraph.isMinimalLimitingSet_def`, `SimpleGraph.isMinimalLimitingSet_iff`,
  `SimpleGraph.Iso.isMinimalLimitingSet_image_iff`, `SimpleGraph.IsSColdSet`,
  `SimpleGraph.isSColdSet_def`, `SimpleGraph.isSColdSet_iff`,
  `SimpleGraph.isSColdSet_iff_isLimitingSet_zero`, `SimpleGraph.isSColdSet_iff_dist`,
  `SimpleGraph.Iso.isSColdSet_image_iff`, `SimpleGraph.IsMinimalSColdSet`,
  `SimpleGraph.isMinimalSColdSet_def`, `SimpleGraph.isMinimalSColdSet_iff`,
  `SimpleGraph.isMinimalSColdSet_iff_isMinimalLimitingSet_zero`,
  `SimpleGraph.Iso.isMinimalSColdSet_image_iff`, `SimpleGraph.IsFreezingSet`,
  `SimpleGraph.isFreezingSet_def`, `SimpleGraph.isFreezingSet_iff`,
  `SimpleGraph.isFreezingSet_iff_isLimitingSet_zero`,
  `SimpleGraph.isFreezingSet_iff_isSColdSet_zero`, `SimpleGraph.isFreezingSet_univ`,
  `SimpleGraph.IsFreezingSet.mono`, `SimpleGraph.Iso.isFreezingSet_image_iff`,
  `SimpleGraph.IsMinimalFreezingSet`, `SimpleGraph.isMinimalFreezingSet_def`,
  `SimpleGraph.isMinimalFreezingSet_iff`,
  `SimpleGraph.isMinimalFreezingSet_iff_isMinimalLimitingSet_zero`,
  `SimpleGraph.Iso.isMinimalFreezingSet_image_iff`.
* **Domination and unique shortest walk theorems**:
  `SimpleGraph.IsDominatingSet.isLimitingSet`,
  `SimpleGraph.Walk.mem_support_fix_of_unique_shortest`.
* **Lattice projections, pulling lemmas, and boundary/box freezing**:
  `SimpleGraph.digitalGridGraph_proj_digitalContinuous`,
  `SimpleGraph.digitalGridGraph_induce_proj_digitalContinuous`,
  `SimpleGraph.digitalGridGraph_induce_pulling_gt`,
  `SimpleGraph.digitalGridGraph_induce_pulling_lt`, `SimpleGraph.latticeBoundary`,
  `SimpleGraph.latticeBoundary_def`, `SimpleGraph.mem_latticeBoundary`,
  `SimpleGraph.isFreezingSet_latticeBoundary`, `SimpleGraph.boxSet`, `SimpleGraph.boxSet_def`,
  `SimpleGraph.mem_boxSet`, `SimpleGraph.boxCorners`, `SimpleGraph.boxCorners_def`,
  `SimpleGraph.mem_boxCorners`, `SimpleGraph.boxSet_fix_of_corners_fix`,
  `SimpleGraph.isFreezingSet_boxCorners`, `SimpleGraph.isMinimalFreezingSet_boxCorners_one`,
  `SimpleGraph.isMinimalFreezingSet_boxCorners_two`,
  `SimpleGraph.isMinimalFreezingSet_latticeBoundary_boxSet`.
* **Witnesses**: `SimpleGraph.isFreezingSet_pathGraph_three_endpoints`,
  `SimpleGraph.isMinimalFreezingSet_pathGraph_three_endpoints`,
  `SimpleGraph.not_isFreezingSet_pathGraph_three_zero`,
  `SimpleGraph.isSColdSet_cycleGraph_four_antipodal`,
  `SimpleGraph.not_isSColdSet_cycleGraph_four_antipodal_one`,
  `SimpleGraph.not_isSColdSet_cycleGraph_four_zero_one`,
  `SimpleGraph.isMinimalSColdSet_cycleGraph_six_antipodal`,
  `SimpleGraph.isMinimalLimitingSet_cycleGraph_six_antipodal`,
  `SimpleGraph.not_isFreezingSet_latticeBoundary_zero`.
-/

public section

namespace SimpleGraph

/-! ### 1. Limiting Sets, s-Cold Sets, and Freezing Sets -/

section LimitingColdFreezing

variable {V W : Type*}

/-- A subset `A : Set V` is an **`(m, n)`-limiting set** for `G : SimpleGraph V` if every
`G`-continuous self-map `f : V → V` moving every vertex of `A` by extended graph distance at most
`m` moves every vertex of `V` by extended graph distance at most `n`. -/
@[expose]
def IsLimitingSet (G : SimpleGraph V) (A : Set V) (m n : ℕ) : Prop :=
  ∀ f : V → V, G.DigitalContinuous G f → (∀ x ∈ A, G.edist x (f x) ≤ m) →
    ∀ x : V, G.edist x (f x) ≤ n

/-- Definitional expansion of `SimpleGraph.IsLimitingSet`. -/
lemma isLimitingSet_def (G : SimpleGraph V) (A : Set V) (m n : ℕ) :
    G.IsLimitingSet A m n =
      (∀ f : V → V, G.DigitalContinuous G f → (∀ x ∈ A, G.edist x (f x) ≤ m) →
        ∀ x : V, G.edist x (f x) ≤ n) :=
  rfl

/-- Logical characterization of `SimpleGraph.IsLimitingSet`. -/
lemma isLimitingSet_iff {G : SimpleGraph V} {A : Set V} {m n : ℕ} :
    G.IsLimitingSet A m n ↔
      ∀ f : V → V, G.DigitalContinuous G f → (∀ x ∈ A, G.edist x (f x) ≤ m) →
        ∀ x : V, G.edist x (f x) ≤ n :=
  Iff.rfl

/-- Monotonicity of `SimpleGraph.IsLimitingSet` in the subset argument. -/
theorem IsLimitingSet.mono_left {G : SimpleGraph V} {A B : Set V} {m n : ℕ}
    (hAB : A ⊆ B) (hA : G.IsLimitingSet A m n) : G.IsLimitingSet B m n :=
  fun f hf hB ↦ hA f hf fun x hx ↦ hB x (hAB hx)

/-- Parameter monotonicity of `SimpleGraph.IsLimitingSet`: antitone in `m` and monotone in `n`. -/
theorem IsLimitingSet.mono_params {G : SimpleGraph V} {A : Set V} {m₁ m₂ n₁ n₂ : ℕ}
    (hm : m₂ ≤ m₁) (hn : n₁ ≤ n₂) (hA : G.IsLimitingSet A m₁ n₁) :
    G.IsLimitingSet A m₂ n₂ :=
  fun f hf hm₂ x ↦
    (hA f hf (fun y hy ↦ (hm₂ y hy).trans (Nat.cast_le.mpr hm)) x).trans (Nat.cast_le.mpr hn)

/-- The full vertex set `Set.univ` is `(m, n)`-limiting whenever `m ≤ n`. -/
lemma isLimitingSet_univ_of_le (G : SimpleGraph V) {m n : ℕ} (hmn : m ≤ n) :
    G.IsLimitingSet Set.univ m n :=
  fun _ _ huniv x ↦ (huniv x (Set.mem_univ x)).trans (Nat.cast_le.mpr hmn)

/-- Distance formulation of `SimpleGraph.IsLimitingSet` for connected simple graphs. -/
theorem isLimitingSet_iff_dist {G : SimpleGraph V} (hG : G.Connected) {A : Set V} {m n : ℕ} :
    G.IsLimitingSet A m n ↔
      ∀ f : V → V, G.DigitalContinuous G f → (∀ x ∈ A, G.dist x (f x) ≤ m) →
        ∀ x : V, G.dist x (f x) ≤ n := by
  have hcast : ∀ x y : V, (G.dist x y : ℕ∞) = G.edist x y :=
    fun x y ↦ (hG x y).coe_dist_eq_edist
  simp_rw [isLimitingSet_iff, ← hcast, Nat.cast_le]

private lemma isLimitingSet_image_of_iso {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) {A : Set V} {m n : ℕ} (hA : G.IsLimitingSet A m n) :
    H.IsLimitingSet (e '' A) m n := by
  intro g hg hbound w
  let f : V → V := e.symm ∘ g ∘ e
  have hf : G.DigitalContinuous G f :=
    e.symm.toHom.digitalContinuous.comp (hg.comp e.toHom.digitalContinuous)
  have hfbound : ∀ x ∈ A, G.edist x (f x) ≤ m := by
    intro x hx
    have hdx : G.edist x (f x) = H.edist (e x) (g (e x)) := by
      have h := e.edist_eq x (f x)
      simpa [f] using h.symm
    rw [hdx]
    exact hbound (e x) ⟨x, hx, rfl⟩
  have hres := hA f hf hfbound (e.symm w)
  have hdw : H.edist w (g w) = G.edist (e.symm w) (f (e.symm w)) := by
    simp [f]
  rw [hdw]
  exact hres

/-- Graph isomorphisms preserve and reflect `(m, n)`-limiting sets. -/
theorem Iso.isLimitingSet_image_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    {A : Set V} {m n : ℕ} :
    H.IsLimitingSet (e '' A) m n ↔ G.IsLimitingSet A m n := by
  refine ⟨fun hH ↦ ?_, isLimitingSet_image_of_iso e⟩
  have hpre : e.symm '' (e '' A) = A := by ext x; simp
  simpa [hpre] using isLimitingSet_image_of_iso e.symm hH

/-- A subset `A : Set V` is a **minimal `(m, n)`-limiting set** for `G` if `A` is `(m, n)`-limiting
and no proper subset `A' ⊂ A` is `(m, n)`-limiting. -/
@[expose]
def IsMinimalLimitingSet (G : SimpleGraph V) (A : Set V) (m n : ℕ) : Prop :=
  G.IsLimitingSet A m n ∧ ∀ A' ⊂ A, ¬ G.IsLimitingSet A' m n

/-- Definitional expansion of `SimpleGraph.IsMinimalLimitingSet`. -/
lemma isMinimalLimitingSet_def (G : SimpleGraph V) (A : Set V) (m n : ℕ) :
    G.IsMinimalLimitingSet A m n =
      (G.IsLimitingSet A m n ∧ ∀ A' ⊂ A, ¬ G.IsLimitingSet A' m n) :=
  rfl

/-- Logical characterization of `SimpleGraph.IsMinimalLimitingSet`. -/
lemma isMinimalLimitingSet_iff {G : SimpleGraph V} {A : Set V} {m n : ℕ} :
    G.IsMinimalLimitingSet A m n ↔
      G.IsLimitingSet A m n ∧ ∀ A' ⊂ A, ¬ G.IsLimitingSet A' m n :=
  Iff.rfl

private lemma isMinimalLimitingSet_image_of_iso {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) {A : Set V} {m n : ℕ} (hA : G.IsMinimalLimitingSet A m n) :
    H.IsMinimalLimitingSet (e '' A) m n := by
  refine ⟨(e.isLimitingSet_image_iff).mpr hA.1, fun B' hB' hlim ↦ ?_⟩
  have hsub : e.symm '' B' ⊂ A := by
    refine ⟨fun _ ⟨w, hw, hw_eq⟩ ↦ ?_, fun hAsub ↦ hB'.2 ?_⟩
    · obtain ⟨y, hy, hyw⟩ := hB'.1 hw
      simpa [← hw_eq, ← hyw] using hy
    · rintro _ ⟨x, hx, rfl⟩
      obtain ⟨z, hz, rfl⟩ := hAsub hx
      simpa using hz
  exact hA.2 (e.symm '' B') hsub ((e.symm.isLimitingSet_image_iff).mpr hlim)

/-- Graph isomorphisms preserve and reflect minimal `(m, n)`-limiting sets. -/
theorem Iso.isMinimalLimitingSet_image_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    {A : Set V} {m n : ℕ} :
    H.IsMinimalLimitingSet (e '' A) m n ↔ G.IsMinimalLimitingSet A m n := by
  refine ⟨fun hH ↦ ?_, isMinimalLimitingSet_image_of_iso e⟩
  have hpre : e.symm '' (e '' A) = A := by
    ext x
    simp
  simpa [hpre] using isMinimalLimitingSet_image_of_iso e.symm hH

/-- A subset `A : Set V` is an **`s`-cold set** for `G` if every `G`-continuous self-map
fixing `A` pointwise moves every vertex of `V` by extended graph distance at most `s`. -/
@[expose]
def IsSColdSet (G : SimpleGraph V) (A : Set V) (s : ℕ) : Prop :=
  ∀ f : V → V, G.DigitalContinuous G f → (∀ x ∈ A, f x = x) →
    ∀ x : V, G.edist x (f x) ≤ s

/-- Definitional expansion of `SimpleGraph.IsSColdSet`. -/
lemma isSColdSet_def (G : SimpleGraph V) (A : Set V) (s : ℕ) :
    G.IsSColdSet A s =
      (∀ f : V → V, G.DigitalContinuous G f → (∀ x ∈ A, f x = x) →
        ∀ x : V, G.edist x (f x) ≤ s) :=
  rfl

/-- Logical characterization of `SimpleGraph.IsSColdSet`. -/
lemma isSColdSet_iff {G : SimpleGraph V} {A : Set V} {s : ℕ} :
    G.IsSColdSet A s ↔
      ∀ f : V → V, G.DigitalContinuous G f → (∀ x ∈ A, f x = x) →
        ∀ x : V, G.edist x (f x) ≤ s :=
  Iff.rfl

/-- An `s`-cold set is equivalently a `(0, s)`-limiting set. -/
theorem isSColdSet_iff_isLimitingSet_zero {G : SimpleGraph V} {A : Set V} {s : ℕ} :
    G.IsSColdSet A s ↔ G.IsLimitingSet A 0 s := by
  simp only [isSColdSet_iff, isLimitingSet_iff, Nat.cast_zero, nonpos_iff_eq_zero,
    G.edist_eq_zero_iff, eq_comm]

/-- Distance formulation of `SimpleGraph.IsSColdSet` for connected simple graphs. -/
theorem isSColdSet_iff_dist {G : SimpleGraph V} (hG : G.Connected) {A : Set V} {s : ℕ} :
    G.IsSColdSet A s ↔
      ∀ f : V → V, G.DigitalContinuous G f → (∀ x ∈ A, f x = x) →
        ∀ x : V, G.dist x (f x) ≤ s := by
  have hcast : ∀ x y : V, (G.dist x y : ℕ∞) = G.edist x y :=
    fun x y ↦ (hG x y).coe_dist_eq_edist
  simp_rw [isSColdSet_iff, ← hcast, Nat.cast_le]

/-- Graph isomorphisms preserve and reflect `s`-cold sets. -/
theorem Iso.isSColdSet_image_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    {A : Set V} {s : ℕ} :
    H.IsSColdSet (e '' A) s ↔ G.IsSColdSet A s := by
  rw [isSColdSet_iff_isLimitingSet_zero, isSColdSet_iff_isLimitingSet_zero]
  exact e.isLimitingSet_image_iff

/-- A subset `A : Set V` is a **minimal `s`-cold set** for `G` if `A` is `s`-cold and no proper
subset `A' ⊂ A` is `s`-cold. -/
@[expose]
def IsMinimalSColdSet (G : SimpleGraph V) (A : Set V) (s : ℕ) : Prop :=
  G.IsSColdSet A s ∧ ∀ A' ⊂ A, ¬ G.IsSColdSet A' s

/-- Definitional expansion of `SimpleGraph.IsMinimalSColdSet`. -/
lemma isMinimalSColdSet_def (G : SimpleGraph V) (A : Set V) (s : ℕ) :
    G.IsMinimalSColdSet A s =
      (G.IsSColdSet A s ∧ ∀ A' ⊂ A, ¬ G.IsSColdSet A' s) :=
  rfl

/-- Logical characterization of `SimpleGraph.IsMinimalSColdSet`. -/
lemma isMinimalSColdSet_iff {G : SimpleGraph V} {A : Set V} {s : ℕ} :
    G.IsMinimalSColdSet A s ↔
      G.IsSColdSet A s ∧ ∀ A' ⊂ A, ¬ G.IsSColdSet A' s :=
  Iff.rfl

/-- A minimal `s`-cold set is equivalently a minimal `(0, s)`-limiting set. -/
theorem isMinimalSColdSet_iff_isMinimalLimitingSet_zero {G : SimpleGraph V} {A : Set V} {s : ℕ} :
    G.IsMinimalSColdSet A s ↔ G.IsMinimalLimitingSet A 0 s := by
  simp only [isMinimalSColdSet_iff, isMinimalLimitingSet_iff, isSColdSet_iff_isLimitingSet_zero]

/-- Graph isomorphisms preserve and reflect minimal `s`-cold sets. -/
theorem Iso.isMinimalSColdSet_image_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    {A : Set V} {s : ℕ} :
    H.IsMinimalSColdSet (e '' A) s ↔ G.IsMinimalSColdSet A s := by
  rw [isMinimalSColdSet_iff_isMinimalLimitingSet_zero,
    isMinimalSColdSet_iff_isMinimalLimitingSet_zero]
  exact e.isMinimalLimitingSet_image_iff

/-- A subset `A : Set V` is a **freezing set** for `G` if every `G`-continuous self-map
fixing `A` pointwise must equal the identity map `id`. -/
@[expose]
def IsFreezingSet (G : SimpleGraph V) (A : Set V) : Prop :=
  ∀ f : V → V, G.DigitalContinuous G f → (∀ x ∈ A, f x = x) → f = id

/-- Definitional expansion of `SimpleGraph.IsFreezingSet`. -/
lemma isFreezingSet_def (G : SimpleGraph V) (A : Set V) :
    G.IsFreezingSet A =
      (∀ f : V → V, G.DigitalContinuous G f → (∀ x ∈ A, f x = x) → f = id) :=
  rfl

/-- Logical characterization of `SimpleGraph.IsFreezingSet`. -/
lemma isFreezingSet_iff {G : SimpleGraph V} {A : Set V} :
    G.IsFreezingSet A ↔
      ∀ f : V → V, G.DigitalContinuous G f → (∀ x ∈ A, f x = x) → f = id :=
  Iff.rfl

/-- A freezing set is equivalently a `(0, 0)`-limiting set. -/
theorem isFreezingSet_iff_isLimitingSet_zero {G : SimpleGraph V} {A : Set V} :
    G.IsFreezingSet A ↔ G.IsLimitingSet A 0 0 := by
  simp only [isFreezingSet_iff, isLimitingSet_iff, Nat.cast_zero, nonpos_iff_eq_zero,
    G.edist_eq_zero_iff, eq_comm, funext_iff, id_eq]

/-- A freezing set is equivalently a `0`-cold set. -/
theorem isFreezingSet_iff_isSColdSet_zero {G : SimpleGraph V} {A : Set V} :
    G.IsFreezingSet A ↔ G.IsSColdSet A 0 :=
  isFreezingSet_iff_isLimitingSet_zero.trans isSColdSet_iff_isLimitingSet_zero.symm

/-- The full vertex set `Set.univ` is always a freezing set. -/
lemma isFreezingSet_univ (G : SimpleGraph V) : G.IsFreezingSet Set.univ :=
  fun _ _ h ↦ funext fun x ↦ h x (Set.mem_univ x)

/-- Any superset of a freezing set is a freezing set. -/
theorem IsFreezingSet.mono {G : SimpleGraph V} {A B : Set V}
    (hAB : A ⊆ B) (hA : G.IsFreezingSet A) : G.IsFreezingSet B :=
  fun f hf hB ↦ hA f hf fun x hx ↦ hB x (hAB hx)

/-- Graph isomorphisms preserve and reflect freezing sets. -/
theorem Iso.isFreezingSet_image_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    {A : Set V} :
    H.IsFreezingSet (e '' A) ↔ G.IsFreezingSet A := by
  rw [isFreezingSet_iff_isLimitingSet_zero, isFreezingSet_iff_isLimitingSet_zero]
  exact e.isLimitingSet_image_iff

/-- A subset `A : Set V` is a **minimal freezing set** for `G` if `A` is a freezing set and no
proper subset `A' ⊂ A` is a freezing set. -/
@[expose]
def IsMinimalFreezingSet (G : SimpleGraph V) (A : Set V) : Prop :=
  G.IsFreezingSet A ∧ ∀ A' ⊂ A, ¬ G.IsFreezingSet A'

/-- Definitional expansion of `SimpleGraph.IsMinimalFreezingSet`. -/
lemma isMinimalFreezingSet_def (G : SimpleGraph V) (A : Set V) :
    G.IsMinimalFreezingSet A =
      (G.IsFreezingSet A ∧ ∀ A' ⊂ A, ¬ G.IsFreezingSet A') :=
  rfl

/-- Logical characterization of `SimpleGraph.IsMinimalFreezingSet`. -/
lemma isMinimalFreezingSet_iff {G : SimpleGraph V} {A : Set V} :
    G.IsMinimalFreezingSet A ↔
      G.IsFreezingSet A ∧ ∀ A' ⊂ A, ¬ G.IsFreezingSet A' :=
  Iff.rfl

/-- A minimal freezing set is equivalently a minimal `(0, 0)`-limiting set. -/
theorem isMinimalFreezingSet_iff_isMinimalLimitingSet_zero {G : SimpleGraph V} {A : Set V} :
    G.IsMinimalFreezingSet A ↔ G.IsMinimalLimitingSet A 0 0 := by
  simp only [isMinimalFreezingSet_iff, isMinimalLimitingSet_iff,
    isFreezingSet_iff_isLimitingSet_zero]

/-- Graph isomorphisms preserve and reflect minimal freezing sets. -/
theorem Iso.isMinimalFreezingSet_image_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    {A : Set V} :
    H.IsMinimalFreezingSet (e '' A) ↔ G.IsMinimalFreezingSet A := by
  rw [isMinimalFreezingSet_iff_isMinimalLimitingSet_zero,
    isMinimalFreezingSet_iff_isMinimalLimitingSet_zero]
  exact e.isMinimalLimitingSet_image_iff

end LimitingColdFreezing

/-! ### 2. Domination Bound and Unique Shortest Walk Fixed Points -/

section DominationAndUniquePath

variable {V : Type*}

/-- **Dominating-set limiting theorem**: every dominating set `D` of `G` is an `(m, m + 2)`-limiting
set for every `m : ℕ`. -/
theorem IsDominatingSet.isLimitingSet {G : SimpleGraph V} {D : Set V}
    (hD : G.IsDominatingSet D) (m : ℕ) : G.IsLimitingSet D m (m + 2) := by
  intro f hf hbound x
  by_cases hx : x ∈ D
  · exact (hbound x hx).trans (Nat.cast_le.mpr (by omega))
  · obtain ⟨d, hd, hadj⟩ := hD x hx
    have h1 : G.edist x d ≤ 1 := (edist_eq_one_iff_adj.mpr hadj).le
    have h2 : G.edist d (f d) ≤ m := hbound d hd
    have h3 : G.edist (f d) (f x) ≤ 1 :=
      (hf.edist_le d x).trans (edist_eq_one_iff_adj.mpr hadj.symm).le
    calc
      G.edist x (f x) ≤ G.edist x d + G.edist d (f x) := G.edist_triangle
      _ ≤ G.edist x d + (G.edist d (f d) + G.edist (f d) (f x)) :=
          add_le_add le_rfl G.edist_triangle
      _ ≤ 1 + ((m : ℕ∞) + 1) := add_le_add h1 (add_le_add h2 h3)
      _ = ((m + 2 : ℕ) : ℕ∞) := by push_cast; ring

private lemma exists_walk_map_digitalContinuous {G₁ G₂ : SimpleGraph V} {f : V → V}
    (hf : G₁.DigitalContinuous G₂ f) :
    ∀ {u v : V} (w : G₁.Walk u v),
      ∃ w' : G₂.Walk (f u) (f v),
        w'.length ≤ w.length ∧ (w'.length = w.length → ∀ k, w'.getVert k = f (w.getVert k))
  | _, _, .nil => ⟨.nil, le_rfl, fun _ _ ↦ rfl⟩
  | _, _, .cons hadj q => by
    obtain ⟨q', hlen, hvert⟩ := exists_walk_map_digitalContinuous hf q
    rcases hf hadj with heq | hadj'
    · refine ⟨q'.copy heq.symm rfl, ?_, fun hcontra ↦ ?_⟩
      · simp only [Walk.length_copy, Walk.length_cons]
        omega
      · simp only [Walk.length_copy, Walk.length_cons] at hcontra
        omega
    · refine ⟨Walk.cons hadj' q', ?_, fun hlen_eq k ↦ ?_⟩
      · simp only [Walk.length_cons]
        omega
      · simp only [Walk.length_cons, Nat.add_right_cancel_iff] at hlen_eq
        cases k with
        | zero => rfl
        | succ k => exact hvert hlen_eq k

/-- **Unique shortest walk fixed-point theorem**: if a `G`-continuous self-map `f : V → V` fixes
both endpoints `x` and `y` of a unique shortest walk `p : G.Walk x y` of length `G.dist x y`, then
`f` fixes every vertex visited by `p`. -/
theorem Walk.mem_support_fix_of_unique_shortest {G : SimpleGraph V} {f : V → V}
    (hf : G.DigitalContinuous G f) {x y : V} (hx : f x = x) (hy : f y = y)
    {p : G.Walk x y} (hp : p.length = G.dist x y)
    (huniq : ∀ q : G.Walk x y, q.length = G.dist x y → q = p)
    {z : V} (hz : z ∈ p.support) : f z = z := by
  obtain ⟨w', hlen, hvert⟩ := exists_walk_map_digitalContinuous hf p
  let q : G.Walk x y := w'.copy hx hy
  have hqlen_le : q.length ≤ G.dist x y := by simpa [q, hp] using hlen
  have hqlen : q.length = G.dist x y := le_antisymm hqlen_le (G.dist_le q)
  have hqp : q = p := huniq q hqlen
  have hw'len : w'.length = p.length := by simpa [q, hp] using hqlen
  obtain ⟨k, rfl, _⟩ := Walk.mem_support_iff_exists_getVert.mp hz
  have hvk := hvert hw'len k
  have hcopy : q.getVert k = w'.getVert k := Walk.getVert_copy w' k hx hy
  rw [← hcopy, hqp] at hvk
  exact hvk.symm

end DominationAndUniquePath

/-! ### 3. Lattice Projections, Pulling Lemmas, and Boundary Freezing -/

section LatticePullingAndBoundary

open Combinatorics.Grid

/-- Every coordinate projection `fun p ↦ p i` is digitally continuous from `digitalGridGraph n u`
to `intLineGraph`. -/
theorem digitalGridGraph_proj_digitalContinuous (n u : ℕ) (i : Fin n) :
    (digitalGridGraph n u).DigitalContinuous intLineGraph (fun p ↦ p i) := by
  intro p q hpq
  rcases (digitalGridGraph_adj_iff_coords.mp hpq).2.2 i with heq | habs
  · exact Or.inl heq
  · exact Or.inr (intLineGraph_adj.mpr habs)

/-- Every coordinate projection `fun p : X ↦ p.1 i` is digitally continuous from
`(digitalGridGraph n u).induce X` to `intLineGraph`. -/
theorem digitalGridGraph_induce_proj_digitalContinuous {n : ℕ} (X : Set (Fin n → ℤ)) (u : ℕ)
    (i : Fin n) :
    ((digitalGridGraph n u).induce X).DigitalContinuous intLineGraph (fun p : X ↦ p.1 i) :=
  (digitalGridGraph_proj_digitalContinuous n u i).comp (Embedding.induce X).toHom.digitalContinuous

private lemma abs_sub_le_one_of_induce_digitalContinuous {n u : ℕ} {X : Set (Fin n → ℤ)}
    {f : X → X} (hf : ((digitalGridGraph n u).induce X).DigitalContinuous
      ((digitalGridGraph n u).induce X) f)
    {q q' : X} (hq : (digitalGridGraph n u).Adj q.1 q'.1) (i : Fin n) :
    |(f q).1 i - (f q').1 i| ≤ 1 := by
  have hcont := (digitalGridGraph_induce_proj_digitalContinuous X u i).comp hf
  rcases hcont hq with heq | hadj
  · dsimp only [Function.comp_apply] at heq
    rw [heq, sub_self, abs_zero]
    exact zero_le_one
  · dsimp only [Function.comp_apply] at hadj
    exact (intLineGraph_adj.mp hadj).le

/-- **Upward pulling lemma**: if `f : X → X` is `((digitalGridGraph n u).induce X)`-continuous
and `q, q' ∈ X` are adjacent in `digitalGridGraph n u` with `q.1 i > q'.1 i` and
`(f q).1 i > q.1 i`, then `(f q').1 i > q'.1 i`. -/
theorem digitalGridGraph_induce_pulling_gt {n u : ℕ} {X : Set (Fin n → ℤ)} {f : X → X}
    (hf : ((digitalGridGraph n u).induce X).DigitalContinuous
      ((digitalGridGraph n u).induce X) f)
    {q q' : X} (hq : (digitalGridGraph n u).Adj q.1 q'.1) (i : Fin n)
    (hgt : q.1 i > q'.1 i) (hfq : (f q).1 i > q.1 i) : (f q').1 i > q'.1 i := by
  have hdiff := abs_sub_le_one_of_induce_digitalContinuous hf hq i
  rw [abs_le] at hdiff
  omega

/-- **Downward pulling lemma**: if `f : X → X` is `((digitalGridGraph n u).induce X)`-continuous
and `q, q' ∈ X` are adjacent in `digitalGridGraph n u` with `q.1 i < q'.1 i` and
`(f q).1 i < q.1 i`, then `(f q').1 i < q'.1 i`. -/
theorem digitalGridGraph_induce_pulling_lt {n u : ℕ} {X : Set (Fin n → ℤ)} {f : X → X}
    (hf : ((digitalGridGraph n u).induce X).DigitalContinuous
      ((digitalGridGraph n u).induce X) f)
    {q q' : X} (hq : (digitalGridGraph n u).Adj q.1 q'.1) (i : Fin n)
    (hlt : q.1 i < q'.1 i) (hfq : (f q).1 i < q.1 i) : (f q').1 i < q'.1 i := by
  have hdiff := abs_sub_le_one_of_induce_digitalContinuous hf hq i
  rw [abs_le] at hdiff
  omega

/-- The **lattice boundary** of `X : Set (Fin n → ℤ)`: all points of `X` having at least one
`intLatticeGraph n`-neighbor outside `X`. -/
@[expose]
def latticeBoundary (n : ℕ) (X : Set (Fin n → ℤ)) : Set (Fin n → ℤ) :=
  {x ∈ X | ∃ y : Fin n → ℤ, y ∉ X ∧ (intLatticeGraph n).Adj x y}

/-- Definitional expansion of `SimpleGraph.latticeBoundary`. -/
lemma latticeBoundary_def (n : ℕ) (X : Set (Fin n → ℤ)) :
    latticeBoundary n X = {x ∈ X | ∃ y : Fin n → ℤ, y ∉ X ∧ (intLatticeGraph n).Adj x y} :=
  rfl

/-- Membership characterization of `SimpleGraph.latticeBoundary`. -/
@[simp, grind =]
lemma mem_latticeBoundary {n : ℕ} {X : Set (Fin n → ℤ)} {x : Fin n → ℤ} :
    x ∈ latticeBoundary n X ↔ x ∈ X ∧ ∃ y : Fin n → ℤ, y ∉ X ∧ (intLatticeGraph n).Adj x y :=
  Iff.rfl

private lemma intLatticeGraph_adj_sub_axis {n : ℕ} (x : Fin n → ℤ) (i : Fin n) :
    (intLatticeGraph n).Adj x (x - intAxisPoint n i 1) := by
  rw [intLatticeGraph_adj_iff_exists_unique_coord]
  refine ⟨i, fun j hj ↦ by simp [hj], by simp⟩

private lemma intLatticeGraph_adj_add_axis {n : ℕ} (x : Fin n → ℤ) (i : Fin n) :
    (intLatticeGraph n).Adj x (x + intAxisPoint n i 1) := by
  rw [intLatticeGraph_adj_iff_exists_unique_coord]
  refine ⟨i, fun j hj ↦ by simp [hj], by simp⟩

/-- **Lattice boundary freezing theorem**: for every finite lattice subset `X : Set (Fin n → ℤ)`
and every adjacency parameter `u ≥ 1`, the lattice boundary `latticeBoundary n X` freezes
`(digitalGridGraph n u).induce X`. -/
theorem isFreezingSet_latticeBoundary {n : ℕ} {X : Set (Fin n → ℤ)} (hX : X.Finite) (u : ℕ)
    (hu : 1 ≤ u) :
    ((digitalGridGraph n u).induce X).IsFreezingSet (Subtype.val ⁻¹' latticeBoundary n X) := by
  classical
  have hle : intLatticeGraph n ≤ digitalGridGraph n u := by
    rw [← digitalGridGraph_one n]
    exact digitalGridGraph_mono hu
  intro f hf hfix
  funext x
  apply Subtype.ext
  funext i
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · let S : Finset X := (hX.toFinset.subtype (· ∈ X)).filter fun q ↦ (f q).1 i < q.1 i
    have hxS : x ∈ S := by
      simp only [S, Finset.mem_filter, Finset.mem_subtype, Set.Finite.mem_toFinset]
      exact ⟨x.2, hlt⟩
    obtain ⟨q, hqS, hmax⟩ := Finset.exists_max_image S (fun q ↦ q.1 i) ⟨x, hxS⟩
    have hfq : (f q).1 i < q.1 i := (Finset.mem_filter.mp hqS).2
    let y : Fin n → ℤ := q.1 + intAxisPoint n i 1
    have hadj_l : (intLatticeGraph n).Adj q.1 y := intLatticeGraph_adj_add_axis q.1 i
    by_cases hy : y ∈ X
    · let q' : X := ⟨y, hy⟩
      have hadj_u : (digitalGridGraph n u).Adj q.1 q'.1 := hle hadj_l
      have hqi : q.1 i < q'.1 i := by simp [q', y]
      have hfq' := digitalGridGraph_induce_pulling_lt hf hadj_u i hqi hfq
      have hq'S : q' ∈ S := by
        simp only [S, Finset.mem_filter, Finset.mem_subtype, Set.Finite.mem_toFinset]
        exact ⟨hy, hfq'⟩
      have hle_max := hmax q' hq'S
      omega
    · have hbd : q ∈ Subtype.val ⁻¹' latticeBoundary n X := ⟨q.2, y, hy, hadj_l⟩
      have hfixq := congrArg (fun p : X ↦ p.1 i) (hfix q hbd)
      omega
  · let S : Finset X := (hX.toFinset.subtype (· ∈ X)).filter fun q ↦ q.1 i < (f q).1 i
    have hxS : x ∈ S := by
      simp only [S, Finset.mem_filter, Finset.mem_subtype, Set.Finite.mem_toFinset]
      exact ⟨x.2, hgt⟩
    obtain ⟨q, hqS, hmin⟩ := Finset.exists_min_image S (fun q ↦ q.1 i) ⟨x, hxS⟩
    have hfq : q.1 i < (f q).1 i := (Finset.mem_filter.mp hqS).2
    let y : Fin n → ℤ := q.1 - intAxisPoint n i 1
    have hadj_l : (intLatticeGraph n).Adj q.1 y := intLatticeGraph_adj_sub_axis q.1 i
    by_cases hy : y ∈ X
    · let q' : X := ⟨y, hy⟩
      have hadj_u : (digitalGridGraph n u).Adj q.1 q'.1 := hle hadj_l
      have hqi : q.1 i > q'.1 i := by simp [q', y]
      have hfq' := digitalGridGraph_induce_pulling_gt hf hadj_u i hqi hfq
      have hq'S : q' ∈ S := by
        simp only [S, Finset.mem_filter, Finset.mem_subtype, Set.Finite.mem_toFinset]
        exact ⟨hy, hfq'⟩
      have hge_min := hmin q' hq'S
      omega
    · have hbd : q ∈ Subtype.val ⁻¹' latticeBoundary n X := ⟨q.2, y, hy, hadj_l⟩
      have hfixq := congrArg (fun p : X ↦ p.1 i) (hfix q hbd)
      omega

end LatticePullingAndBoundary

/-! ### 4. Lattice Boxes, Corner Freezing, and Minimality -/

section BoxCornersAndMinimality

open Combinatorics.Grid

/-- The coordinate-aligned discrete box `∏ i, [0, m i]` in `ℤ^n`. -/
@[expose]
def boxSet (n : ℕ) (m : Fin n → ℕ) : Set (Fin n → ℤ) :=
  {x : Fin n → ℤ | ∀ i, 0 ≤ x i ∧ x i ≤ m i}

/-- Definitional expansion of `SimpleGraph.boxSet`. -/
lemma boxSet_def (n : ℕ) (m : Fin n → ℕ) :
    boxSet n m = {x : Fin n → ℤ | ∀ i, 0 ≤ x i ∧ x i ≤ m i} :=
  rfl

/-- Membership characterization of `SimpleGraph.boxSet`. -/
@[simp, grind =]
lemma mem_boxSet {n : ℕ} {m : Fin n → ℕ} {x : Fin n → ℤ} :
    x ∈ boxSet n m ↔ ∀ i, 0 ≤ x i ∧ x i ≤ m i :=
  Iff.rfl

private lemma boxSet_finite (n : ℕ) (m : Fin n → ℕ) : (boxSet n m).Finite := by
  let R : ℕ := Finset.univ.sup m
  refine (intLInfBall (0 : Fin n → ℤ) R).finite_toSet.subset fun x hx ↦ ?_
  rw [Finset.mem_coe, mem_intLInfBall, intLInfDist_le_iff]
  intro i
  have hle : m i ≤ R := Finset.le_sup (Finset.mem_univ i)
  have hxi := mem_boxSet.mp hx i
  rw [Pi.zero_apply, zero_sub, Int.natAbs_neg, ← Int.ofNat_le, Int.natCast_natAbs,
    abs_of_nonneg hxi.1]
  omega

/-- The set of extreme corners of `boxSet n m`: points of `boxSet n m` whose every coordinate
is either `0` or `m i`. -/
@[expose]
def boxCorners (n : ℕ) (m : Fin n → ℕ) : Set (Fin n → ℤ) :=
  {x ∈ boxSet n m | ∀ i, x i = 0 ∨ x i = m i}

/-- Definitional expansion of `SimpleGraph.boxCorners`. -/
lemma boxCorners_def (n : ℕ) (m : Fin n → ℕ) :
    boxCorners n m = {x ∈ boxSet n m | ∀ i, x i = 0 ∨ x i = m i} :=
  rfl

/-- Membership characterization of `SimpleGraph.boxCorners`. -/
@[simp, grind =]
lemma mem_boxCorners {n : ℕ} {m : Fin n → ℕ} {x : Fin n → ℤ} :
    x ∈ boxCorners n m ↔ x ∈ boxSet n m ∧ ∀ i, x i = 0 ∨ x i = m i :=
  Iff.rfl

private lemma edist_induce_boxSet_le_intL1Dist {n : ℕ} {m : Fin n → ℕ} (x y : boxSet n m) :
    ((intLatticeGraph n).induce (boxSet n m)).edist x y ≤ intL1Dist x.1 y.1 := by
  obtain ⟨d, hd⟩ : ∃ d : ℕ, intL1Dist x.1 y.1 = d := ⟨intL1Dist x.1 y.1, rfl⟩
  rw [hd]
  induction d generalizing x with
  | zero =>
    have hxy : x = y := Subtype.ext (intL1Dist_eq_zero_iff.mp hd)
    simp [hxy]
  | succ d ih =>
    have hne : x.1 ≠ y.1 := fun h ↦ by simp [h] at hd
    obtain ⟨i, hi⟩ : ∃ i : Fin n, x.1 i ≠ y.1 i := by
      by_contra! hall
      exact hne (funext hall)
    let step : ℤ := if x.1 i < y.1 i then 1 else -1
    let x' : Fin n → ℤ := x.1 + intAxisPoint n i step
    have hx'mem : x' ∈ boxSet n m := by
      intro j
      by_cases hj : j = i
      · subst hj
        have hxj := x.2 j
        have hyj := y.2 j
        simp only [x', Pi.add_apply, intAxisPoint_apply, ↓reduceIte, step]
        split_ifs <;> omega
      · simpa [x', hj] using x.2 j
    have hadj : ((intLatticeGraph n).induce (boxSet n m)).Adj x ⟨x', hx'mem⟩ := by
      change (intLatticeGraph n).Adj x.1 x'
      rw [intLatticeGraph_adj_iff_exists_unique_coord]
      refine ⟨i, fun j hj ↦ by simp [x', hj], ?_⟩
      simp only [x', Pi.add_apply, intAxisPoint_apply, ↓reduceIte, step, ← Int.natCast_natAbs]
      split_ifs <;> omega
    have hdist : intL1Dist x' y.1 = d := by
      have hcast : (intL1Dist x' y.1 : ℤ) = (intL1Dist x.1 y.1 : ℤ) - 1 := by
        rw [natCast_intL1Dist, natCast_intL1Dist,
          ← Finset.add_sum_erase Finset.univ (fun j ↦ |x' j - y.1 j|) (Finset.mem_univ i),
          ← Finset.add_sum_erase Finset.univ (fun j ↦ |x.1 j - y.1 j|) (Finset.mem_univ i)]
        have hrest : ∑ j ∈ Finset.univ.erase i, |x' j - y.1 j| =
            ∑ j ∈ Finset.univ.erase i, |x.1 j - y.1 j| :=
          Finset.sum_congr rfl fun j hj ↦ by simp [x', Finset.ne_of_mem_erase hj]
        rw [hrest, show x' i = x.1 i + step by simp [x']]
        simp only [step, ← Int.natCast_natAbs]
        split_ifs <;> omega
      omega
    have ihx' := ih ⟨x', hx'mem⟩ hdist
    calc
      ((intLatticeGraph n).induce (boxSet n m)).edist x y
          ≤ ((intLatticeGraph n).induce (boxSet n m)).edist x ⟨x', hx'mem⟩ +
              ((intLatticeGraph n).induce (boxSet n m)).edist ⟨x', hx'mem⟩ y :=
            SimpleGraph.edist_triangle
      _ ≤ 1 + (d : ℕ∞) := add_le_add (edist_eq_one_iff_adj.mpr hadj).le ihx'
      _ = ((d + 1 : ℕ) : ℕ∞) := by push_cast; rw [add_comm]

/-- **Box corner freezing into ambient rectangles**: any `intLatticeGraph n`-continuous map from
`boxSet n m` into an ambient rectangle `{y | ∀ i, a i ≤ y i ∧ y i ≤ b i}` containing `boxSet n m`
that fixes `boxCorners n m` pointwise must satisfy `(f x).1 = x.1` for all `x ∈ boxSet n m`. -/
theorem boxSet_fix_of_corners_fix {n : ℕ} {a b : Fin n → ℤ} {m : Fin n → ℕ}
    (hsub : boxSet n m ⊆ {y | ∀ i, a i ≤ y i ∧ y i ≤ b i})
    {f : boxSet n m → {y | ∀ i, a i ≤ y i ∧ y i ≤ b i}}
    (hf : ((intLatticeGraph n).induce (boxSet n m)).DigitalContinuous
      ((intLatticeGraph n).induce {y | ∀ i, a i ≤ y i ∧ y i ≤ b i}) f)
    (hfix : ∀ x : boxSet n m, x.1 ∈ boxCorners n m → f x = ⟨x.1, hsub x.2⟩)
    (x : boxSet n m) : (f x).1 = x.1 := by
  let Y := {y : Fin n → ℤ | ∀ i, a i ≤ y i ∧ y i ≤ b i}
  have hLip : ∀ u v : boxSet n m, intL1Dist (f u).1 (f v).1 ≤ intL1Dist u.1 v.1 := by
    intro u v
    have h1 : (intLatticeGraph n).edist (f u).1 (f v).1 ≤
        ((intLatticeGraph n).induce Y).edist (f u) (f v) :=
      (Embedding.induce Y).toHom.edist_le (f u) (f v)
    have h2 : ((intLatticeGraph n).induce Y).edist (f u) (f v) ≤
        ((intLatticeGraph n).induce (boxSet n m)).edist u v :=
      hf.edist_le u v
    have h3 : ((intLatticeGraph n).induce (boxSet n m)).edist u v ≤ intL1Dist u.1 v.1 :=
      edist_induce_boxSet_le_intL1Dist u v
    have h4 : (intLatticeGraph n).edist (f u).1 (f v).1 = intL1Dist (f u).1 (f v).1 := by
      rw [← (connected_intLatticeGraph n _ _).coe_dist_eq_edist, intLatticeGraph_dist_eq_intL1Dist]
    have hle := (h1.trans h2).trans h3
    rw [h4] at hle
    exact Nat.cast_le.mp hle
  let c₀ : Fin n → ℤ := 0
  have hc₀_mem : c₀ ∈ boxSet n m := fun i ↦ ⟨le_rfl, Int.natCast_nonneg _⟩
  have hc₀_cor : c₀ ∈ boxCorners n m := ⟨hc₀_mem, fun _ ↦ Or.inl rfl⟩
  let c₁ : Fin n → ℤ := fun j ↦ (m j : ℤ)
  have hc₁_mem : c₁ ∈ boxSet n m := fun i ↦ ⟨Int.natCast_nonneg _, le_rfl⟩
  have hc₁_cor : c₁ ∈ boxCorners n m := ⟨hc₁_mem, fun _ ↦ Or.inr rfl⟩
  let y : Fin n → ℤ := (f x).1
  have h0_le : ∑ j : Fin n, |y j| ≤ ∑ j : Fin n, x.1 j := by
    have h := Int.ofNat_le.mpr (hLip ⟨c₀, hc₀_mem⟩ x)
    rw [congrArg Subtype.val (hfix ⟨c₀, hc₀_mem⟩ hc₀_cor), natCast_intL1Dist,
      natCast_intL1Dist] at h
    calc
      ∑ j : Fin n, |y j| = ∑ j : Fin n, |c₀ j - y j| := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp only [c₀, Pi.zero_apply, zero_sub, abs_neg]
      _ ≤ ∑ j : Fin n, |c₀ j - x.1 j| := h
      _ = ∑ j : Fin n, x.1 j := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp only [c₀, Pi.zero_apply, zero_sub, abs_neg, abs_of_nonneg (x.2 j).1]
  have h1_le : ∑ j : Fin n, |(m j : ℤ) - y j| ≤ ∑ j : Fin n, ((m j : ℤ) - x.1 j) := by
    have h := Int.ofNat_le.mpr (hLip ⟨c₁, hc₁_mem⟩ x)
    rw [congrArg Subtype.val (hfix ⟨c₁, hc₁_mem⟩ hc₁_cor), natCast_intL1Dist,
      natCast_intL1Dist] at h
    refine h.trans ?_
    refine le_of_eq (Finset.sum_congr rfl fun j _ ↦ ?_)
    exact abs_of_nonneg (sub_nonneg.mpr (x.2 j).2)
  have hterm_ge : ∀ j : Fin n, (m j : ℤ) ≤ |y j| + |(m j : ℤ) - y j| := fun j ↦ by
    simpa [abs_of_nonneg (Int.natCast_nonneg (m j)), add_sub_cancel] using
      abs_add_le (y j) ((m j : ℤ) - y j)
  have hsum_eq : ∑ j : Fin n, (|y j| + |(m j : ℤ) - y j|) = ∑ j : Fin n, (m j : ℤ) := by
    refine le_antisymm ?_ (Finset.sum_le_sum fun j _ ↦ hterm_ge j)
    calc
      ∑ j : Fin n, (|y j| + |(m j : ℤ) - y j|)
          = (∑ j : Fin n, |y j|) + ∑ j : Fin n, |(m j : ℤ) - y j| := Finset.sum_add_distrib
      _ ≤ (∑ j : Fin n, x.1 j) + ∑ j : Fin n, ((m j : ℤ) - x.1 j) := add_le_add h0_le h1_le
      _ = ∑ j : Fin n, (x.1 j + ((m j : ℤ) - x.1 j)) := Finset.sum_add_distrib.symm
      _ = ∑ j : Fin n, (m j : ℤ) := Finset.sum_congr rfl fun j _ ↦ by omega
  have hterm_eq : ∀ j : Fin n, |y j| + |(m j : ℤ) - y j| = (m j : ℤ) := by
    have hdiff : ∑ j : Fin n, ((|y j| + |(m j : ℤ) - y j|) - (m j : ℤ)) = 0 := by
      rw [Finset.sum_sub_distrib, hsum_eq, sub_self]
    have hzero :=
      (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ sub_nonneg.mpr (hterm_ge j)).mp hdiff
    exact fun j ↦ eq_of_sub_eq_zero (hzero j (Finset.mem_univ j))
  have hy_box : y ∈ boxSet n m := fun j ↦ by
    have hj := hterm_eq j
    by_cases hy0 : 0 ≤ y j <;> by_cases hym : y j ≤ (m j : ℤ)
    · exact ⟨hy0, hym⟩
    · rw [abs_of_nonneg hy0, abs_of_nonpos (by omega)] at hj; omega
    · rw [abs_of_nonpos (by omega), abs_of_nonneg (by omega)] at hj; omega
    · omega
  have hsum_yx : ∑ j : Fin n, y j = ∑ j : Fin n, x.1 j := by
    have hy_abs : ∑ j : Fin n, y j = ∑ j : Fin n, |y j| :=
      Finset.sum_congr rfl fun j _ ↦ (abs_of_nonneg (hy_box j).1).symm
    have hsum_m' : ∑ j : Fin n, (|y j| + |(m j : ℤ) - y j|) =
        (∑ j : Fin n, x.1 j) + ∑ j : Fin n, ((m j : ℤ) - x.1 j) := by
      rw [hsum_eq, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by omega
    rw [Finset.sum_add_distrib] at hsum_m'
    have h0_eq : ∑ j : Fin n, |y j| = ∑ j : Fin n, x.1 j := by linarith
    rwa [hy_abs]
  have hcoord_le : ∀ i : Fin n, x.1 i ≤ y i := by
    intro i
    let u : Fin n → ℤ := fun j ↦ if j = i then (m j : ℤ) else 0
    have hu_mem : u ∈ boxSet n m := fun j ↦ by
      dsimp [u]
      split_ifs
      · exact ⟨Int.natCast_nonneg _, le_rfl⟩
      · exact ⟨le_rfl, Int.natCast_nonneg _⟩
    have hu_cor : u ∈ boxCorners n m := ⟨hu_mem, fun j ↦ by dsimp [u]; split_ifs <;> simp⟩
    have hlu := Int.ofNat_le.mpr (hLip ⟨u, hu_mem⟩ x)
    rw [congrArg Subtype.val (hfix ⟨u, hu_mem⟩ hu_cor), natCast_intL1Dist,
      natCast_intL1Dist] at hlu
    have hval_u : ∀ z ∈ boxSet n m,
        ∑ j : Fin n, |u j - z j| = (m i : ℤ) + (∑ j : Fin n, z j) - 2 * z i := by
      intro z hz
      rw [← Finset.add_sum_erase Finset.univ (fun j ↦ |u j - z j|) (Finset.mem_univ i)]
      have hrest : ∑ j ∈ Finset.univ.erase i, |u j - z j| =
          ∑ j ∈ Finset.univ.erase i, z j :=
        Finset.sum_congr rfl fun j hj ↦ by
          have hji : j ≠ i := Finset.ne_of_mem_erase hj
          simp [u, hji, abs_of_nonneg (hz j).1]
      have herase : ∑ j ∈ Finset.univ.erase i, z j = (∑ j : Fin n, z j) - z i := by
        have hadd := Finset.add_sum_erase Finset.univ z (Finset.mem_univ i)
        omega
      have hi_abs : |u i - z i| = (m i : ℤ) - z i := by
        simp [u, abs_of_nonneg (sub_nonneg.mpr (hz i).2)]
      rw [hrest, herase, hi_abs]
      omega
    rw [hval_u y hy_box, hval_u x.1 x.2, hsum_yx] at hlu
    omega
  have hdiff_zero : ∑ i : Fin n, (y i - x.1 i) = 0 := by
    rw [Finset.sum_sub_distrib, hsum_yx, sub_self]
  have hzero := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ sub_nonneg.mpr (hcoord_le i)).mp
    hdiff_zero
  exact funext fun i ↦ eq_of_sub_eq_zero (hzero i (Finset.mem_univ i))

/-- The extreme corners `boxCorners n m` form a freezing set for
`(intLatticeGraph n).induce (boxSet n m)`. -/
theorem isFreezingSet_boxCorners (n : ℕ) (m : Fin n → ℕ) :
    ((intLatticeGraph n).induce (boxSet n m)).IsFreezingSet (Subtype.val ⁻¹' boxCorners n m) := by
  intro f hf hfix
  funext x
  apply Subtype.ext
  exact boxSet_fix_of_corners_fix (a := 0) (b := fun i ↦ (m i : ℤ)) Set.Subset.rfl hf hfix x

/-- In dimension `1`, the two endpoints `boxCorners 1 m` form a minimal freezing set for
`(intLatticeGraph 1).induce (boxSet 1 m)` whenever `1 ≤ m 0`. -/
theorem isMinimalFreezingSet_boxCorners_one {m : Fin 1 → ℕ} (hm : ∀ i, 1 ≤ m i) :
    ((intLatticeGraph 1).induce (boxSet 1 m)).IsMinimalFreezingSet
      (Subtype.val ⁻¹' boxCorners 1 m) := by
  refine ⟨isFreezingSet_boxCorners 1 m, fun A' hA' hfreeze ↦ ?_⟩
  obtain ⟨c, hc_cor, hc_nmem⟩ := Set.exists_of_ssubset hA'
  let d : Fin 1 → ℤ := fun i ↦ if c.1 i = 0 then (m i : ℤ) else 0
  have hd_mem : d ∈ boxSet 1 m := fun i ↦ by
    dsimp [d]
    split_ifs
    · exact ⟨Int.natCast_nonneg _, le_rfl⟩
    · exact ⟨le_rfl, Int.natCast_nonneg _⟩
  let c' : boxSet 1 m := ⟨d, hd_mem⟩
  have hne : c' ≠ c := by
    intro heq
    have h0 := congrArg (fun p : boxSet 1 m ↦ p.1 0) heq
    have hm0 := hm 0
    dsimp [c', d] at h0
    rcases hc_cor.2 0 with hcz | hcm <;> split_ifs at h0 <;> omega
  have hfix : ∀ x ∈ A', (fun _ : boxSet 1 m ↦ c') x = x := by
    intro x hx
    ext i
    rw [Fin.eq_zero i]
    have hxc : x ≠ c := fun h ↦ hc_nmem (h ▸ hx)
    have hx0 := (hA'.1 hx).2 0
    dsimp [c', d]
    rcases hc_cor.2 0 with hc0z | hc0m <;> rcases hx0 with hx0z | hx0m
    · exact False.elim (hxc (Subtype.ext (funext fun j ↦ by rw [Fin.eq_zero j, hx0z, hc0z])))
    · simp [hc0z, hx0m]
    · simp [hc0m, hx0z]
    · exact False.elim (hxc (Subtype.ext (funext fun j ↦ by rw [Fin.eq_zero j, hx0m, hc0m])))
  have hid := hfreeze (fun _ ↦ c') (digitalContinuous_const _ _ c') hfix
  exact hne (congrFun hid c)

/-- In dimension `2`, the four corners `boxCorners 2 m` form a minimal freezing set for
`(intLatticeGraph 2).induce (boxSet 2 m)` whenever `1 ≤ m i` for each `i`. -/
theorem isMinimalFreezingSet_boxCorners_two {m : Fin 2 → ℕ} (hm : ∀ i, 1 ≤ m i) :
    ((intLatticeGraph 2).induce (boxSet 2 m)).IsMinimalFreezingSet
      (Subtype.val ⁻¹' boxCorners 2 m) := by
  classical
  refine ⟨isFreezingSet_boxCorners 2 m, fun A' hA' hfreeze ↦ ?_⟩
  obtain ⟨c, hc_cor, hc_nmem⟩ := Set.exists_of_ssubset hA'
  let d : Fin 2 → ℤ := fun i ↦ if c.1 i = 0 then 1 else (m i : ℤ) - 1
  have hd_mem : d ∈ boxSet 2 m := fun i ↦ by
    have hmi := hm i
    dsimp [d]
    split_ifs <;> omega
  let c' : boxSet 2 m := ⟨d, hd_mem⟩
  have hne : c' ≠ c := by
    intro heq
    have h0 := congrArg (fun p : boxSet 2 m ↦ p.1 0) heq
    have hm0 := hm 0
    dsimp [c', d] at h0
    rcases hc_cor.2 0 with hcz | hcm <;> split_ifs at h0 <;> omega
  let f : boxSet 2 m → boxSet 2 m := fun x ↦ if x = c then c' else x
  have hadj_c : ∀ y : boxSet 2 m,
      (intLatticeGraph 2).Adj c.1 y.1 → (intLatticeGraph 2).Adj d y.1 := by
    intro y hadj
    rw [intLatticeGraph_adj, Fin.sum_univ_two] at hadj ⊢
    have h0 := abs_nonneg (c.1 0 - y.1 0)
    have h1 := abs_nonneg (c.1 1 - y.1 1)
    have hcases : (c.1 0 = y.1 0 ∧ |c.1 1 - y.1 1| = 1) ∨
        (|c.1 0 - y.1 0| = 1 ∧ c.1 1 = y.1 1) := by
      have ha : (|c.1 0 - y.1 0| = 0 ∧ |c.1 1 - y.1 1| = 1) ∨
          (|c.1 0 - y.1 0| = 1 ∧ |c.1 1 - y.1 1| = 0) := by omega
      rcases ha with ⟨ha0, ha1⟩ | ⟨ha0, ha1⟩
      · exact Or.inl ⟨sub_eq_zero.mp (abs_eq_zero.mp ha0), ha1⟩
      · exact Or.inr ⟨ha0, sub_eq_zero.mp (abs_eq_zero.mp ha1)⟩
    have hstep : ∀ i : Fin 2, (c.1 i = 0 ∨ c.1 i = m i) → 1 ≤ m i →
        0 ≤ y.1 i → y.1 i ≤ m i → |c.1 i - y.1 i| = 1 → d i = y.1 i := by
      intro i hci hmi hyia hyib habs
      rw [abs_eq zero_le_one] at habs
      dsimp [d]
      rcases hci with hiz | him <;> split_ifs <;> omega
    have hstay : ∀ i : Fin 2, (c.1 i = 0 ∨ c.1 i = m i) → 1 ≤ m i →
        c.1 i = y.1 i → |d i - y.1 i| = 1 := by
      intro i hci hmi heq
      rw [← heq]
      dsimp [d]
      rcases hci with hiz | him
      · simp [hiz]
      · split_ifs
        · omega
        · rw [him, sub_sub_cancel_left, abs_neg, abs_one]
    rcases hcases with ⟨heq0, habs1⟩ | ⟨habs0, heq1⟩
    · rw [hstep 1 (hc_cor.2 1) (hm 1) (y.2 1).1 (y.2 1).2 habs1, sub_self, abs_zero,
        hstay 0 (hc_cor.2 0) (hm 0) heq0, add_zero]
    · rw [hstep 0 (hc_cor.2 0) (hm 0) (y.2 0).1 (y.2 0).2 habs0, sub_self, abs_zero,
        hstay 1 (hc_cor.2 1) (hm 1) heq1, zero_add]
  have hf_cont : ((intLatticeGraph 2).induce (boxSet 2 m)).DigitalContinuous
      ((intLatticeGraph 2).induce (boxSet 2 m)) f := by
    intro u v huv
    by_cases huc : u = c
    · subst huc
      simp only [f, ↓reduceIte, huv.ne.symm]
      exact Or.inr (hadj_c v huv)
    · by_cases hvc : v = c
      · subst hvc
        simp only [f, huc, ↓reduceIte]
        exact Or.inr (hadj_c u huv.symm).symm
      · simp only [f, huc, ↓reduceIte, hvc]
        exact Or.inr huv
  have hfix : ∀ x ∈ A', f x = x := fun x hx ↦ by
    have hxc : x ≠ c := fun h ↦ hc_nmem (h ▸ hx)
    simp [f, hxc]
  have hid := hfreeze f hf_cont hfix
  exact hne (by simpa [f] using congrFun hid c)

/-- **Minimal boundary freezing on discrete boxes**: whenever `1 < m i` for every `i : Fin n`,
`latticeBoundary n (boxSet n m)` is a minimal freezing set for
`(digitalGridGraph n n).induce (boxSet n m)`. -/
theorem isMinimalFreezingSet_latticeBoundary_boxSet {n : ℕ} {m : Fin n → ℕ}
    (hm : ∀ i, 1 < m i) :
    ((digitalGridGraph n n).induce (boxSet n m)).IsMinimalFreezingSet
      (Subtype.val ⁻¹' latticeBoundary n (boxSet n m)) := by
  classical
  cases n with
  | zero =>
    have hsub : Subsingleton (boxSet 0 m) :=
      ⟨fun a b ↦ Subtype.ext (funext fun i ↦ Fin.elim0 i)⟩
    refine ⟨fun _ _ _ ↦ funext fun x ↦ Subsingleton.elim _ x, fun A' hA' _ ↦ ?_⟩
    obtain ⟨⟨b, _⟩, ⟨_, y, _, hadj⟩, _⟩ := Set.exists_of_ssubset hA'
    rw [intLatticeGraph_adj] at hadj
    simp at hadj
  | succ n =>
    refine ⟨isFreezingSet_latticeBoundary (boxSet_finite (n + 1) m) (n + 1) (by omega),
      fun A' hA' hfreeze ↦ ?_⟩
    obtain ⟨b, hb_bd, hb_nmem⟩ := Set.exists_of_ssubset hA'
    let d : Fin (n + 1) → ℤ := fun i ↦
      if b.1 i = 0 then 1 else if b.1 i = m i then (m i : ℤ) - 1 else b.1 i
    have hd_mem : d ∈ boxSet (n + 1) m := fun i ↦ by
      have hmi := hm i
      have hbi := b.2 i
      dsimp [d]
      split_ifs <;> omega
    let b' : boxSet (n + 1) m := ⟨d, hd_mem⟩
    have hbd_coords : ∃ i : Fin (n + 1), b.1 i = 0 ∨ b.1 i = m i := by
      obtain ⟨_, y, hy_nmem, hadj⟩ := hb_bd
      obtain ⟨i, hrest, hi⟩ := intLatticeGraph_adj_iff_exists_unique_coord.mp hadj
      rw [abs_eq zero_le_one] at hi
      have hy_fail : ¬ (∀ k, 0 ≤ y k ∧ y k ≤ m k) := hy_nmem
      push Not at hy_fail
      obtain ⟨k, hk⟩ := hy_fail
      have hki : k = i := by
        by_contra hne
        have hyk := (hrest k hne).symm
        have hbk := b.2 k
        omega
      subst hki
      have hbk := b.2 k
      exact ⟨k, by omega⟩
    have hne : b' ≠ b := by
      intro heq
      obtain ⟨i, hi⟩ := hbd_coords
      have hbi := congrArg (fun p : boxSet (n + 1) m ↦ p.1 i) heq
      have hmi := hm i
      dsimp [b', d] at hbi
      rcases hi with h0 | hm_eq <;> split_ifs at hbi <;> omega
    let f : boxSet (n + 1) m → boxSet (n + 1) m := fun x ↦ if x = b then b' else x
    have hf_cont : ((digitalGridGraph (n + 1) (n + 1)).induce (boxSet (n + 1) m)).DigitalContinuous
        ((digitalGridGraph (n + 1) (n + 1)).induce (boxSet (n + 1) m)) f := by
      have hadj_b : ∀ y : boxSet (n + 1) m, (digitalGridGraph (n + 1) (n + 1)).Adj b.1 y.1 →
          d = y.1 ∨ (digitalGridGraph (n + 1) (n + 1)).Adj d y.1 := by
        intro y hy
        by_cases hdy : d = y.1
        · exact Or.inl hdy
        · right
          have hinf_by : intLInfDist b.1 y.1 ≤ 1 := (digitalGridGraph_adj.mp hy).2.1
          rw [intLInfDist_le_iff] at hinf_by
          have hinf_dy : intLInfDist d y.1 ≤ 1 := by
            rw [intLInfDist_le_iff]
            intro i
            have hi := hinf_by i
            have hyi := y.2 i
            have hbi := b.2 i
            have hmi := hm i
            dsimp [d]
            split_ifs <;> omega
          exact digitalGridGraph_adj.mpr ⟨hdy, hinf_dy,
            (intL1Dist_le_mul_intLInfDist d y.1).trans (by
              simpa using Nat.mul_le_mul_left (n + 1) hinf_dy)⟩
      intro u v huv
      by_cases hub : u = b
      · subst hub
        simp only [f, ↓reduceIte, huv.ne.symm]
        exact (hadj_b v huv).imp Subtype.ext id
      · by_cases hvb : v = b
        · subst hvb
          simp only [f, hub, ↓reduceIte]
          exact (hadj_b u huv.symm).imp (fun h ↦ Subtype.ext h.symm) SimpleGraph.Adj.symm
        · simp only [f, hub, ↓reduceIte, hvb]
          exact Or.inr huv
    have hfix : ∀ x ∈ A', f x = x := fun x hx ↦ by
      have hxb : x ≠ b := fun h ↦ hb_nmem (h ▸ hx)
      simp [f, hxb]
    have hid := hfreeze f hf_cont hfix
    exact hne (by simpa [f] using congrFun hid b)

end BoxCornersAndMinimality

/-! ### 5. Positive and Negative Witnesses -/

section Witnesses

/-- Positive witness for `SimpleGraph.IsFreezingSet`: `{0, 2}` freezes `pathGraph 3`. -/
theorem isFreezingSet_pathGraph_three_endpoints :
    (pathGraph 3).IsFreezingSet ({0, 2} : Set (Fin 3)) := by
  intro f hf hfix
  funext x
  have h0 : f 0 = 0 := hfix 0 (Or.inl rfl)
  have h2 : f 2 = 2 := hfix 2 (Or.inr rfl)
  fin_cases x
  · exact h0
  · have h01 : 0 = f 1 ∨ (pathGraph 3).Adj 0 (f 1) := by
      simpa [h0] using hf (by decide : (pathGraph 3).Adj 0 1)
    have h21 : 2 = f 1 ∨ (pathGraph 3).Adj 2 (f 1) := by
      simpa [h2] using hf (by decide : (pathGraph 3).Adj 2 1)
    match hv : f 1 with
    | 0 => rw [hv] at h21; revert h21; decide
    | 1 => rfl
    | 2 => rw [hv] at h01; revert h01; decide
  · exact h2

/-- Positive witness for `SimpleGraph.IsMinimalFreezingSet`: `{0, 2}` is a minimal freezing set
for `pathGraph 3`. -/
theorem isMinimalFreezingSet_pathGraph_three_endpoints :
    (pathGraph 3).IsMinimalFreezingSet ({0, 2} : Set (Fin 3)) := by
  refine ⟨isFreezingSet_pathGraph_three_endpoints, fun A' hA' hfreeze ↦ ?_⟩
  obtain ⟨c, hc_mem, hc_nmem⟩ := Set.exists_of_ssubset hA'
  rcases hc_mem with rfl | rfl
  · have hid := hfreeze (fun _ ↦ 2) (digitalContinuous_const _ _ 2) fun x hx ↦ by
      rcases hA'.1 hx with rfl | rfl
      · exact False.elim (hc_nmem hx)
      · rfl
    have h0 := congrFun hid 0
    revert h0; decide
  · have hid := hfreeze (fun _ ↦ 0) (digitalContinuous_const _ _ 0) fun x hx ↦ by
      rcases hA'.1 hx with rfl | rfl
      · rfl
      · exact False.elim (hc_nmem hx)
    have h2 := congrFun hid 2
    revert h2; decide

/-- Negative witness for `SimpleGraph.IsFreezingSet`: `{0}` does not freeze `pathGraph 3`. -/
theorem not_isFreezingSet_pathGraph_three_zero :
    ¬ (pathGraph 3).IsFreezingSet ({0} : Set (Fin 3)) := by
  intro hfreeze
  have hid := hfreeze (fun _ ↦ 0) (digitalContinuous_const _ _ 0) fun x hx ↦ by
    rw [Set.mem_singleton_iff.mp hx]
  have h1 := congrFun hid 1
  revert h1; decide

/-- Positive witness for `SimpleGraph.IsSColdSet`: `{0, 2}` is `2`-cold for `cycleGraph 4`. -/
theorem isSColdSet_cycleGraph_four_antipodal :
    (cycleGraph 4).IsSColdSet ({0, 2} : Set (Fin 4)) 2 := by
  rw [isSColdSet_iff_isLimitingSet_zero]
  have hdom : (cycleGraph 4).IsDominatingSet ({0, 2} : Set (Fin 4)) := by
    intro u hu
    fin_cases u
    · exact False.elim (hu (Or.inl rfl))
    · exact ⟨0, Or.inl rfl, by decide⟩
    · exact False.elim (hu (Or.inr rfl))
    · exact ⟨2, Or.inr rfl, by decide⟩
  exact hdom.isLimitingSet 0

/-- Negative witness for `SimpleGraph.IsSColdSet`: `{0, 2}` is not `1`-cold for `cycleGraph 4`
(via the reflection swapping `1` and `3`). -/
theorem not_isSColdSet_cycleGraph_four_antipodal_one :
    ¬ (cycleGraph 4).IsSColdSet ({0, 2} : Set (Fin 4)) 1 := by
  intro hsc
  let f : Fin 4 → Fin 4 := fun x ↦ if x = 1 then 3 else if x = 3 then 1 else x
  have hf : (cycleGraph 4).DigitalContinuous (cycleGraph 4) f := by
    have hall : ∀ x y : Fin 4,
        (cycleGraph 4).Adj x y → f x = f y ∨ (cycleGraph 4).Adj (f x) (f y) := by decide
    exact fun x y hxy ↦ hall x y hxy
  have hfix : ∀ x ∈ ({0, 2} : Set (Fin 4)), f x = x := by rintro x (rfl | rfl) <;> rfl
  have h1 := hsc f hf hfix 1
  have hle : (cycleGraph 4).edist 1 3 ≤ 1 := by simpa [f] using h1
  rw [edist_le_one_iff_adj_or_eq] at hle
  revert hle; decide

/-- Negative witness for `SimpleGraph.IsSColdSet`: `{0}` is not `1`-cold for `cycleGraph 4`. -/
theorem not_isSColdSet_cycleGraph_four_zero_one :
    ¬ (cycleGraph 4).IsSColdSet ({0} : Set (Fin 4)) 1 := by
  intro hsc
  have h2 := hsc (fun _ ↦ 0) (digitalContinuous_const _ _ 0)
    (fun x hx ↦ by rw [Set.mem_singleton_iff.mp hx]) 2
  rw [Nat.cast_one, edist_le_one_iff_adj_or_eq] at h2
  revert h2; decide

/-- Positive witness for `SimpleGraph.IsMinimalSColdSet`: `{0, 3}` is a minimal `2`-cold set for
`cycleGraph 6`. -/
theorem isMinimalSColdSet_cycleGraph_six_antipodal :
    (cycleGraph 6).IsMinimalSColdSet ({0, 3} : Set (Fin 6)) 2 := by
  refine ⟨?_, fun A' hA' hsc ↦ ?_⟩
  · rw [isSColdSet_iff_isLimitingSet_zero]
    have hdom : (cycleGraph 6).IsDominatingSet ({0, 3} : Set (Fin 6)) := by
      intro u hu
      fin_cases u
      · exact False.elim (hu (Or.inl rfl))
      · exact ⟨0, Or.inl rfl, by decide⟩
      · exact ⟨3, Or.inr rfl, by decide⟩
      · exact False.elim (hu (Or.inr rfl))
      · exact ⟨3, Or.inr rfl, by decide⟩
      · exact ⟨0, Or.inl rfl, by decide⟩
    exact hdom.isLimitingSet 0
  · have hlt : (2 : ℕ∞) < (cycleGraph 6).edist 0 3 := by
      rw [two_lt_edist_iff]
      refine ⟨by decide, by decide, ?_⟩
      ext z
      simp only [mem_commonNeighbors, Set.mem_empty_iff_false, iff_false]
      fin_cases z <;> decide
    obtain ⟨c, hc_mem, hc_nmem⟩ := Set.exists_of_ssubset hA'
    rcases hc_mem with rfl | rfl
    · have h0 := hsc (fun _ ↦ 3) (digitalContinuous_const _ _ 3) (fun x hx ↦ by
        rcases hA'.1 hx with rfl | rfl
        · exact False.elim (hc_nmem hx)
        · rfl) 0
      exact not_lt_of_ge h0 hlt
    · have h3 := hsc (fun _ ↦ 0) (digitalContinuous_const _ _ 0) (fun x hx ↦ by
        rcases hA'.1 hx with rfl | rfl
        · rfl
        · exact False.elim (hc_nmem hx)) 3
      rw [edist_comm] at hlt
      exact not_lt_of_ge h3 hlt

/-- Positive witness for `SimpleGraph.IsMinimalLimitingSet`: `{0, 3}` is a minimal
`(0, 2)`-limiting set for `cycleGraph 6`. -/
theorem isMinimalLimitingSet_cycleGraph_six_antipodal :
    (cycleGraph 6).IsMinimalLimitingSet ({0, 3} : Set (Fin 6)) 0 2 :=
  isMinimalSColdSet_iff_isMinimalLimitingSet_zero.mp isMinimalSColdSet_cycleGraph_six_antipodal

/-- Sharpness witness for the `1 ≤ u` hypothesis of `SimpleGraph.isFreezingSet_latticeBoundary`:
for `u = 0` on `{0, 1, 2} ⊆ ℤ¹`, the lattice boundary fails to freeze
`(digitalGridGraph 1 0).induce`. -/
theorem not_isFreezingSet_latticeBoundary_zero :
    let X : Set (Fin 1 → ℤ) := {fun _ ↦ 0, fun _ ↦ 1, fun _ ↦ 2}
    ¬ ((digitalGridGraph 1 0).induce X).IsFreezingSet (Subtype.val ⁻¹' latticeBoundary 1 X) := by
  intro X hfreeze
  let p₀ : Fin 1 → ℤ := fun _ ↦ 0
  let p₁ : Fin 1 → ℤ := fun _ ↦ 1
  let p₂ : Fin 1 → ℤ := fun _ ↦ 2
  have hp₀ : p₀ ∈ X := Or.inl rfl
  have hp₁ : p₁ ∈ X := Or.inr (Or.inl rfl)
  have h1_nmem : p₁ ∉ latticeBoundary 1 X := by
    rintro ⟨_, y, hy_nmem, hadj⟩
    rw [intLatticeGraph_adj, Fin.sum_univ_one, abs_eq zero_le_one] at hadj
    have hy0 : y 0 = 0 ∨ y 0 = 2 := by
      dsimp [p₁] at hadj
      omega
    have hy_eq : y = p₀ ∨ y = p₂ := hy0.imp
      (fun h ↦ funext fun i ↦ by rw [Fin.eq_zero i, h])
      (fun h ↦ funext fun i ↦ by rw [Fin.eq_zero i, h])
    rcases hy_eq with rfl | rfl
    · exact hy_nmem hp₀
    · exact hy_nmem (Or.inr (Or.inr rfl))
  let f : X → X := fun x ↦ if x.1 = p₁ then ⟨p₀, hp₀⟩ else x
  have hf_cont : ((digitalGridGraph 1 0).induce X).DigitalContinuous
      ((digitalGridGraph 1 0).induce X) f := by
    intro u v huv
    change (digitalGridGraph 1 0).Adj u.1 v.1 at huv
    rw [digitalGridGraph_zero] at huv
    exact False.elim huv
  have hfix : ∀ x ∈ Subtype.val ⁻¹' latticeBoundary 1 X, f x = x := fun x hx ↦ by
    have hne : x.1 ≠ p₁ := fun h ↦ h1_nmem (h ▸ hx)
    simp [f, hne]
  have hid := hfreeze f hf_cont hfix
  have hf1 := congrArg (fun g : X → X ↦ (g ⟨p₁, hp₁⟩).1 0) hid
  dsimp [f, p₀, p₁] at hf1
  omega

end Witnesses

end SimpleGraph
