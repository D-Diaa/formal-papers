/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.ExtremalGraphTheory.GeneralizedTuran
public import PaperLib.Combinatorics.MinDegreeThreshold.NeighborhoodVC

import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Order.Lattice.Nat

/-!
# Family-Forbidden Generalized Turán Numbers

Reusable extremal graph theory infrastructure for family-forbidden generalized Turán numbers
$\mathrm{ex}(n, H, \mathcal{F})$, counting the maximum number of unlabelled copies of $H$ in an
$\mathcal{F}$-free simple graph on $n$ vertices.

## Main declarations

* `SimpleGraph.familyGeneralizedExtremalNumber` and `_def`.
* Basic API: `familyFree_bot_of_forall_ne_bot`,
  `copyCount_le_familyGeneralizedExtremalNumber`, `familyGeneralizedExtremalNumber_le_iff`,
  `familyGeneralizedExtremalNumber_le_iff_of_card_eq`,
  `exists_familyFree_copyCount_eq_familyGeneralizedExtremalNumber`,
  `exists_familyFree_copyCount_eq_familyGeneralizedExtremalNumber_of_forall_ne_bot`,
  `familyGeneralizedExtremalNumber_eq_zero_of_bot_mem`.
* Congruences & monotonicity: `familyGeneralizedExtremalNumber_iso_congr`,
  `familyGeneralizedExtremalNumber_anti`, `familyGeneralizedExtremalNumber_singleton`,
  `familyGeneralizedExtremalNumber_le_generalizedExtremalNumber_of_mem`,
  `familyGeneralizedExtremalNumber_le_generalizedExtremalNumber_of_isContained`,
  `familyGeneralizedExtremalNumber_mono_left`, `copyCount_top_fin_le_choose`,
  `familyGeneralizedExtremalNumber_top_le_choose`.
* Non-vacuity, sharpness, and counterexample witnesses:
  `familyGeneralizedExtremalNumber_four_top_two_singleton_top_three`,
  `familyGeneralizedExtremalNumber_four_top_two_top_three_cycle_four`,
  `familyGeneralizedExtremalNumber_four_top_two_strict_drop`,
  `familyGeneralizedExtremalNumber_four_top_two_bot_mem`,
  `familyGeneralizedExtremalNumber_two_k2_k1_gt_three`.
-/

public section

open scoped Finset

namespace SimpleGraph

/-! ### Definition and Basic Extremal API -/

section Definition

/-- The family-forbidden generalized Turán number `ex(n, H, ℱ)`: the maximum number of
unlabelled copies of `H` in an `ℱ`-free simple graph on `n` vertices (`0` if no `ℱ`-free simple
graph on `n` vertices exists). -/
noncomputable def familyGeneralizedExtremalNumber (n : ℕ) {W : Type*}
    (H : SimpleGraph W) (ℱ : Set (Σ m : ℕ, SimpleGraph (Fin m))) : ℕ :=
  sSup {m : ℕ | ∃ G : SimpleGraph (Fin n), FamilyFree ℱ G ∧ G.copyCount H = m}

/-- Definitional unfolding of `SimpleGraph.familyGeneralizedExtremalNumber`. -/
theorem familyGeneralizedExtremalNumber_def (n : ℕ) {W : Type*}
    (H : SimpleGraph W) (ℱ : Set (Σ m : ℕ, SimpleGraph (Fin m))) :
    familyGeneralizedExtremalNumber n H ℱ =
      sSup {m : ℕ | ∃ G : SimpleGraph (Fin n), FamilyFree ℱ G ∧ G.copyCount H = m} := by
  rfl

end Definition

section BasicAPI

/-- If no member of `ℱ` is edgeless, then the empty graph `⊥` on any vertex type `V` is
`ℱ`-free. -/
private theorem familyFree_bot_of_forall_ne_bot {V : Type*}
    {ℱ : Set (Σ m : ℕ, SimpleGraph (Fin m))} (hne : ∀ P ∈ ℱ, P.2 ≠ ⊥) :
    FamilyFree ℱ (⊥ : SimpleGraph V) :=
  fun P hP ↦ free_bot (hne P hP)

private lemma bddAbove_of_subset_copyCount_range {n : ℕ} {W : Type*} (H : SimpleGraph W)
    {s : Set ℕ} (hs : ∀ m ∈ s, ∃ G : SimpleGraph (Fin n), G.copyCount H = m) :
    BddAbove s :=
  ((Set.finite_range (fun G : SimpleGraph (Fin n) ↦ G.copyCount H)).subset
    fun m hm ↦ hs m hm).bddAbove

private lemma nat_sSup_le_of_forall_mem {s : Set ℕ} {m : ℕ} (h : ∀ k ∈ s, k ≤ m) :
    sSup s ≤ m := by
  by_cases hne : s.Nonempty
  · exact csSup_le hne h
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, csSup_empty]; exact bot_le

private lemma copyCount_le_familyGeneralizedExtremalNumber_fin {n : ℕ} {W : Type*}
    {H : SimpleGraph W} {ℱ : Set (Σ m : ℕ, SimpleGraph (Fin m))}
    {G : SimpleGraph (Fin n)} (hℱ : FamilyFree ℱ G) :
    G.copyCount H ≤ familyGeneralizedExtremalNumber n H ℱ :=
  le_csSup (bddAbove_of_subset_copyCount_range H fun _ ⟨G', _, h⟩ ↦ ⟨G', h⟩) ⟨G, hℱ, rfl⟩

/-- Any `ℱ`-free simple graph on `n` vertices has at most `familyGeneralizedExtremalNumber n H ℱ`
unlabelled copies of `H`. -/
theorem copyCount_le_familyGeneralizedExtremalNumber {V : Type*} [Fintype V] {n : ℕ}
    {W : Type*} {H : SimpleGraph W} {ℱ : Set (Σ m : ℕ, SimpleGraph (Fin m))}
    {G : SimpleGraph V} (hc : Fintype.card V = n) (hℱ : FamilyFree ℱ G) :
    G.copyCount H ≤ familyGeneralizedExtremalNumber n H ℱ := by
  let iso : G ≃g G.map (Fintype.equivFinOfCardEq hc).toEmbedding := Iso.map _ G
  rw [copyCount_iso_congr iso .refl]
  exact copyCount_le_familyGeneralizedExtremalNumber_fin ((familyFree_congr iso).mp hℱ)

/-- Upper-bound characterization of `familyGeneralizedExtremalNumber n H ℱ` over `Fin n`. -/
theorem familyGeneralizedExtremalNumber_le_iff {n m : ℕ} {W : Type*}
    {H : SimpleGraph W} {ℱ : Set (Σ k : ℕ, SimpleGraph (Fin k))} :
    familyGeneralizedExtremalNumber n H ℱ ≤ m ↔
      ∀ G : SimpleGraph (Fin n), FamilyFree ℱ G → G.copyCount H ≤ m :=
  ⟨fun h _ hℱ ↦ (copyCount_le_familyGeneralizedExtremalNumber_fin hℱ).trans h,
    fun h ↦ nat_sSup_le_of_forall_mem fun _ ⟨G, hℱ, hk⟩ ↦ hk ▸ h G hℱ⟩

/-- Upper-bound characterization of `familyGeneralizedExtremalNumber n H ℱ` over an arbitrary
vertex type `V` of cardinality `n`. -/
theorem familyGeneralizedExtremalNumber_le_iff_of_card_eq {n m : ℕ} {V W : Type*}
    [Fintype V] {H : SimpleGraph W} {ℱ : Set (Σ k : ℕ, SimpleGraph (Fin k))}
    (hc : Fintype.card V = n) :
    familyGeneralizedExtremalNumber n H ℱ ≤ m ↔
      ∀ G : SimpleGraph V, FamilyFree ℱ G → G.copyCount H ≤ m := by
  refine ⟨fun h G hℱ ↦ (copyCount_le_familyGeneralizedExtremalNumber hc hℱ).trans h, fun h ↦ ?_⟩
  rw [familyGeneralizedExtremalNumber_le_iff]
  intro G hℱ
  let iso := Iso.map (Fintype.equivFinOfCardEq hc).symm G
  rw [copyCount_iso_congr iso .refl]
  exact h _ ((familyFree_congr iso).mp hℱ)

/-- Whenever at least one `ℱ`-free graph on `Fin n` exists, `familyGeneralizedExtremalNumber n H ℱ`
is attained by an `ℱ`-free graph on `Fin n`. -/
theorem exists_familyFree_copyCount_eq_familyGeneralizedExtremalNumber {n : ℕ} {W : Type*}
    (H : SimpleGraph W) {ℱ : Set (Σ m : ℕ, SimpleGraph (Fin m))}
    (hex : ∃ G : SimpleGraph (Fin n), FamilyFree ℱ G) :
    ∃ G : SimpleGraph (Fin n),
      FamilyFree ℱ G ∧ G.copyCount H = familyGeneralizedExtremalNumber n H ℱ := by
  obtain ⟨G₀, hG₀⟩ := hex
  exact Nat.sSup_mem
    (s := {m : ℕ | ∃ G : SimpleGraph (Fin n), FamilyFree ℱ G ∧ G.copyCount H = m})
    ⟨G₀.copyCount H, G₀, hG₀, rfl⟩
    (bddAbove_of_subset_copyCount_range H fun _ ⟨G', _, h⟩ ↦ ⟨G', h⟩)

/-- Whenever no member of `ℱ` is edgeless, `familyGeneralizedExtremalNumber n H ℱ` is attained by
an `ℱ`-free graph on `Fin n`. -/
theorem exists_familyFree_copyCount_eq_familyGeneralizedExtremalNumber_of_forall_ne_bot
    {n : ℕ} {W : Type*} (H : SimpleGraph W) {ℱ : Set (Σ m : ℕ, SimpleGraph (Fin m))}
    (hne : ∀ P ∈ ℱ, P.2 ≠ ⊥) :
    ∃ G : SimpleGraph (Fin n),
      FamilyFree ℱ G ∧ G.copyCount H = familyGeneralizedExtremalNumber n H ℱ :=
  exists_familyFree_copyCount_eq_familyGeneralizedExtremalNumber H
    ⟨⊥, familyFree_bot_of_forall_ne_bot hne⟩

/-- If `ℱ` contains an edgeless graph on at most `n` vertices, no graph on `Fin n` is `ℱ`-free
and `familyGeneralizedExtremalNumber n H ℱ = 0`. -/
theorem familyGeneralizedExtremalNumber_eq_zero_of_bot_mem {n m : ℕ} (hmn : m ≤ n)
    {W : Type*} (H : SimpleGraph W) {ℱ : Set (Σ k : ℕ, SimpleGraph (Fin k))}
    (hbot : ⟨m, (⊥ : SimpleGraph (Fin m))⟩ ∈ ℱ) :
    familyGeneralizedExtremalNumber n H ℱ = 0 := by
  rw [← Nat.le_zero, familyGeneralizedExtremalNumber_le_iff]
  intro G hℱ
  exact False.elim (hℱ ⟨m, ⊥⟩ hbot
    (bot_isContained_iff_card_le.mpr (by simpa only [Fintype.card_fin] using hmn)))

end BasicAPI

/-! ### Congruences, Family Comparison, and Monotonicity -/

section ComparisonAndMonotonicity

/-- `familyGeneralizedExtremalNumber` is invariant under graph isomorphisms of the counted pattern
graph `H`. -/
theorem familyGeneralizedExtremalNumber_iso_congr (n : ℕ) {W₁ W₂ : Type*}
    {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂} (eH : H₁ ≃g H₂)
    (ℱ : Set (Σ m : ℕ, SimpleGraph (Fin m))) :
    familyGeneralizedExtremalNumber n H₁ ℱ = familyGeneralizedExtremalNumber n H₂ ℱ := by
  rw [familyGeneralizedExtremalNumber_def, familyGeneralizedExtremalNumber_def]
  congr 1; ext m
  exact exists_congr fun _ ↦ and_congr_right fun _ ↦ by rw [copyCount_iso_congr .refl eH]

/-- Enlarging the forbidden family decreases the family-forbidden generalized Turán number. -/
theorem familyGeneralizedExtremalNumber_anti (n : ℕ) {W : Type*} (H : SimpleGraph W)
    {ℱ₁ ℱ₂ : Set (Σ m : ℕ, SimpleGraph (Fin m))} (hsub : ℱ₁ ⊆ ℱ₂) :
    familyGeneralizedExtremalNumber n H ℱ₂ ≤ familyGeneralizedExtremalNumber n H ℱ₁ :=
  familyGeneralizedExtremalNumber_le_iff.mpr fun _ hℱ₂ ↦
    copyCount_le_familyGeneralizedExtremalNumber_fin (familyFree_anti hsub hℱ₂)

/-- On a singleton family `{⟨k, F⟩}`, `familyGeneralizedExtremalNumber` recovers
`generalizedExtremalNumber`. -/
theorem familyGeneralizedExtremalNumber_singleton (n : ℕ) {W : Type*} (H : SimpleGraph W)
    {k : ℕ} (F : SimpleGraph (Fin k)) :
    familyGeneralizedExtremalNumber n H {⟨k, F⟩} = generalizedExtremalNumber n H F := by
  rw [familyGeneralizedExtremalNumber_def, generalizedExtremalNumber_def]
  congr 1; ext m
  exact exists_congr fun _ ↦ and_congr_left fun _ ↦ familyFree_singleton

/-- If `⟨k, F⟩ ∈ ℱ`, then `ex(n, H, ℱ) ≤ ex(n, H, F)`. -/
theorem familyGeneralizedExtremalNumber_le_generalizedExtremalNumber_of_mem (n : ℕ) {W : Type*}
    (H : SimpleGraph W) {ℱ : Set (Σ m : ℕ, SimpleGraph (Fin m))} {k : ℕ}
    {F : SimpleGraph (Fin k)} (hmem : ⟨k, F⟩ ∈ ℱ) :
    familyGeneralizedExtremalNumber n H ℱ ≤ generalizedExtremalNumber n H F := by
  rw [← familyGeneralizedExtremalNumber_singleton n H F]
  exact familyGeneralizedExtremalNumber_anti n H (Set.singleton_subset_iff.mpr hmem)

/-- If some member of `ℱ` is contained in `F`, then `ex(n, H, ℱ) ≤ ex(n, H, F)`. -/
theorem familyGeneralizedExtremalNumber_le_generalizedExtremalNumber_of_isContained (n : ℕ)
    {W U : Type*} (H : SimpleGraph W) (F : SimpleGraph U)
    {ℱ : Set (Σ m : ℕ, SimpleGraph (Fin m))} (hex : ∃ P ∈ ℱ, P.2 ⊑ F) :
    familyGeneralizedExtremalNumber n H ℱ ≤ generalizedExtremalNumber n H F := by
  obtain ⟨⟨k, P⟩, hPmem, hPF⟩ := hex
  exact (familyGeneralizedExtremalNumber_le_generalizedExtremalNumber_of_mem n H hPmem).trans
    (IsContained.generalizedExtremalNumber_le hPF)

private lemma familyFree_map {V₁ V₂ : Type*} (emb : V₁ ↪ V₂)
    {ℱ : Set (Σ m : ℕ, SimpleGraph (Fin m))}
    (hnoiso : ∀ P ∈ ℱ, ∀ v : Fin P.1, ∃ w : Fin P.1, P.2.Adj v w)
    {G : SimpleGraph V₁} (hℱ : FamilyFree ℱ G) :
    FamilyFree ℱ (G.map emb) := by
  intro P hP ⟨ψ⟩
  have hmem : ∀ v : Fin P.1, ∃ a : V₁, emb a = ψ v := fun v ↦ by
    obtain ⟨w, hvw⟩ := hnoiso P hP v
    obtain ⟨_, a, _, _, ha, _⟩ := ψ.toHom.map_adj hvw
    exact ⟨a, ha⟩
  choose φ hφ using hmem
  have hφ_inj : Function.Injective φ := fun v₁ v₂ hv ↦
    ψ.injective (show ψ v₁ = ψ v₂ by rw [← hφ v₁, ← hφ v₂, hv])
  have hφ_adj : ∀ {v₁ v₂ : Fin P.1}, P.2.Adj v₁ v₂ → G.Adj (φ v₁) (φ v₂) := fun {v₁ v₂} hvw ↦ by
    have hadj : (G.map emb).Adj (emb (φ v₁)) (emb (φ v₂)) := by
      rw [hφ v₁, hφ v₂]; exact ψ.toHom.map_adj hvw
    exact map_adj_apply.mp hadj
  exact hℱ P hP ⟨⟨⟨φ, hφ_adj⟩, hφ_inj⟩⟩

private lemma copyCount_le_copyCount_map {V₁ V₂ W : Type*} [Fintype V₁] [Fintype V₂]
    (G : SimpleGraph V₁) (H : SimpleGraph W) (emb : V₁ ↪ V₂) :
    G.copyCount H ≤ (G.map emb).copyCount H := by
  classical
  let fHom : G →g G.map emb := ⟨emb, fun {a b} hab ↦ map_adj_apply.mpr hab⟩
  let fCopy : Copy G (G.map emb) := ⟨fHom, emb.injective⟩
  let T₁ := {G₀ : G.Subgraph // Nonempty (H ≃g G₀.coe)}
  let T₂ := {G₁ : (G.map emb).Subgraph // Nonempty (H ≃g G₁.coe)}
  let mapSub : T₁ → T₂ := fun x ↦
    ⟨x.1.map fHom, x.2.map fun e₀ ↦ (fCopy.isoSubgraphMap x.1).comp e₀⟩
  have hinj : Function.Injective mapSub := by
    rintro ⟨G₁, _⟩ ⟨G₂, _⟩ heq
    have hsub : G₁.map fHom = G₂.map fHom := congrArg Subtype.val heq
    refine Subtype.ext (Subgraph.ext ?_ ?_)
    · ext v
      have hv : emb v ∈ (G₁.map fHom).verts ↔ emb v ∈ (G₂.map fHom).verts := by rw [hsub]
      refine ⟨fun hv1 ↦ ?_, fun hv2 ↦ ?_⟩
      · obtain ⟨w, hw, heqw⟩ := hv.mp ⟨v, hv1, rfl⟩; exact emb.injective heqw ▸ hw
      · obtain ⟨w, hw, heqw⟩ := hv.mpr ⟨v, hv2, rfl⟩; exact emb.injective heqw ▸ hw
    · ext u v
      have hadj : (G₁.map fHom).Adj (emb u) (emb v) ↔ (G₂.map fHom).Adj (emb u) (emb v) := by
        rw [hsub]
      refine ⟨fun huv ↦ ?_, fun huv ↦ ?_⟩
      · obtain ⟨a, b, hab, ha, hb⟩ := hadj.mp ⟨u, v, huv, rfl, rfl⟩
        rwa [← emb.injective ha, ← emb.injective hb]
      · obtain ⟨a, b, hab, ha, hb⟩ := hadj.mpr ⟨u, v, huv, rfl, rfl⟩
        rwa [← emb.injective ha, ← emb.injective hb]
  have h1 : G.copyCount H = Fintype.card T₁ := by
    rw [copyCount]; symm; convert Fintype.card_subtype _
  have h2 : (G.map emb).copyCount H = Fintype.card T₂ := by
    rw [copyCount]; symm; convert Fintype.card_subtype _
  rw [h1, h2]
  exact Fintype.card_le_of_injective mapSub hinj

/-- Monotonicity of `ex(n, H, ℱ)` in the vertex count `n`, provided no member of `ℱ` has an
isolated vertex. -/
theorem familyGeneralizedExtremalNumber_mono_left {n₁ n₂ : ℕ} (hn : n₁ ≤ n₂) {W : Type*}
    (H : SimpleGraph W) {ℱ : Set (Σ m : ℕ, SimpleGraph (Fin m))}
    (hnoiso : ∀ P ∈ ℱ, ∀ v : Fin P.1, ∃ w : Fin P.1, P.2.Adj v w) :
    familyGeneralizedExtremalNumber n₁ H ℱ ≤ familyGeneralizedExtremalNumber n₂ H ℱ := by
  rw [familyGeneralizedExtremalNumber_le_iff]
  intro G hℱ
  let emb : Fin n₁ ↪ Fin n₂ := ⟨Fin.castLE hn, Fin.castLE_injective hn⟩
  exact (copyCount_le_copyCount_map G H emb).trans
    (copyCount_le_familyGeneralizedExtremalNumber_fin (familyFree_map emb hnoiso hℱ))

/-- The number of unlabelled `r`-cliques in a finite graph on `V` is at most
`(Fintype.card V).choose r`. -/
theorem copyCount_top_fin_le_choose {V : Type*} [Fintype V] (G : SimpleGraph V) (r : ℕ) :
    G.copyCount (⊤ : SimpleGraph (Fin r)) ≤ (Fintype.card V).choose r := by
  classical
  let T := {G' : G.Subgraph // Nonempty ((⊤ : SimpleGraph (Fin r)) ≃g G'.coe)}
  let f : T → (Finset.univ : Finset V).powersetCard r := fun ⟨G', hG'⟩ ↦
    ⟨G'.verts.toFinset, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by
      obtain ⟨e⟩ := hG'
      rw [Set.toFinset_card, ← Fintype.card_congr e.toEquiv, Fintype.card_fin]⟩⟩
  have hinj : Function.Injective f := by
    rintro ⟨G₁, ⟨e₁⟩⟩ ⟨G₂, ⟨e₂⟩⟩ heq
    have hverts : G₁.verts = G₂.verts := by
      have hfin : G₁.verts.toFinset = G₂.verts.toFinset := congrArg Subtype.val heq
      simpa only [Set.ext_iff, Set.mem_toFinset] using Finset.ext_iff.mp hfin
    refine Subtype.ext (Subgraph.ext hverts ?_)
    ext u v
    constructor
    · intro huv
      have hne : (⟨u, hverts ▸ G₁.edge_vert huv⟩ : G₂.verts) ≠
          ⟨v, hverts ▸ G₁.edge_vert huv.symm⟩ :=
        fun h ↦ (G₁.adj_sub huv).ne (congrArg Subtype.val h)
      exact e₂.symm.map_rel_iff.mp (e₂.symm.injective.ne hne)
    · intro huv
      have hne : (⟨u, hverts.symm ▸ G₂.edge_vert huv⟩ : G₁.verts) ≠
          ⟨v, hverts.symm ▸ G₂.edge_vert huv.symm⟩ :=
        fun h ↦ (G₂.adj_sub huv).ne (congrArg Subtype.val h)
      exact e₁.symm.map_rel_iff.mp (e₁.symm.injective.ne hne)
  rw [copyCount, ← Fintype.card_subtype]
  calc
    Fintype.card T ≤ Fintype.card ((Finset.univ : Finset V).powersetCard r) :=
      Fintype.card_le_of_injective f hinj
    _ = (Fintype.card V).choose r := by
      rw [Fintype.card_coe, Finset.card_powersetCard, Finset.card_univ]

/-- Trivial binomial upper bound: `ex(n, K_r, ℱ) ≤ n.choose r` for any family `ℱ`. -/
theorem familyGeneralizedExtremalNumber_top_le_choose (n r : ℕ)
    (ℱ : Set (Σ m : ℕ, SimpleGraph (Fin m))) :
    familyGeneralizedExtremalNumber n (⊤ : SimpleGraph (Fin r)) ℱ ≤ n.choose r := by
  rw [familyGeneralizedExtremalNumber_le_iff]
  intro G _
  simpa only [Fintype.card_fin] using copyCount_top_fin_le_choose G r

end ComparisonAndMonotonicity

/-! ### Concrete Nontrivial Witnesses and Sharpness -/

section Witnesses

private lemma card_edgeFinset_le_four_of_free_top_three {G : SimpleGraph (Fin 4)}
    [DecidableRel G.Adj] (hK3 : (⊤ : SimpleGraph (Fin 3)).Free G) : #G.edgeFinset ≤ 4 := by
  by_contra! hgt
  have hne_top : G ≠ ⊤ := fun htop ↦ by
    subst htop
    exact hK3 ⟨⟨⟨Fin.castLE (by decide), fun {a b} hab ↦ (Fin.castLE_injective (by decide)).ne
      hab⟩, Fin.castLE_injective (by decide)⟩⟩
  obtain ⟨u, v, huv, hnadj⟩ : ∃ u v : Fin 4, u ≠ v ∧ ¬ G.Adj u v := by
    by_contra! hall; exact hne_top (eq_top_iff_forall_ne_adj.mpr hall)
  have hsix : #(⊤ : SimpleGraph (Fin 4)).edgeFinset = 6 := by decide
  have hall_adj : ∀ x y : Fin 4, x ≠ y → s(x, y) ≠ s(u, v) → G.Adj x y := by
    intro x y hxy hne
    by_contra hnx
    have hsub : G.edgeFinset ⊆ ((⊤ : SimpleGraph (Fin 4)).edgeFinset.erase s(u, v)).erase
        s(x, y) := fun e he ↦ by
      induction e using Sym2.inductionOn with | hf p q
      rw [mem_edgeFinset] at he
      refine Finset.mem_erase.mpr ⟨fun he1 ↦ ?_, Finset.mem_erase.mpr ⟨fun he2 ↦ ?_, by
        simp [he.ne]⟩⟩
      · rcases Sym2.eq_iff.mp he1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hnx he
        · exact hnx he.symm
      · rcases Sym2.eq_iff.mp he2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hnadj he
        · exact hnadj he.symm
    have hmem1 : s(u, v) ∈ (⊤ : SimpleGraph (Fin 4)).edgeFinset := by simp [huv]
    have hmem2 : s(x, y) ∈ (⊤ : SimpleGraph (Fin 4)).edgeFinset.erase s(u, v) :=
      Finset.mem_erase.mpr ⟨hne, by simp [hxy]⟩
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem hmem2, Finset.card_erase_of_mem hmem1, hsix] at hcard
    omega
  have hex_ab : ∀ u v : Fin 4, u ≠ v →
      ∃ a b : Fin 4, a ≠ b ∧ a ≠ u ∧ a ≠ v ∧ b ≠ u ∧ b ≠ v := by decide
  obtain ⟨a, b, hab, hau, hav, hbu, hbv⟩ := hex_ab u v huv
  have h1 : G.Adj u a := hall_adj u a hau.symm (by simp [huv, hav])
  have h2 : G.Adj u b := hall_adj u b hbu.symm (by simp [huv, hbv])
  have h3 : G.Adj a b := hall_adj a b hab (by simp [hau, hav, hbu, hbv])
  let g : Fin 3 → Fin 4 := ![u, a, b]
  have g_inj : Function.Injective g := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all [g, hau.symm, hbu.symm]
  have g_adj : ∀ {i j : Fin 3}, (⊤ : SimpleGraph (Fin 3)).Adj i j → G.Adj (g i) (g j) :=
    fun {i j} hij ↦ by fin_cases i <;> fin_cases j <;> simp_all [g, h1.symm, h2.symm, h3.symm]
  exact hK3 ⟨⟨⟨g, g_adj⟩, g_inj⟩⟩

/-- Concrete Turán witness: `ex(4, K_2, {K_3}) = 4`. -/
theorem familyGeneralizedExtremalNumber_four_top_two_singleton_top_three :
    familyGeneralizedExtremalNumber 4 (⊤ : SimpleGraph (Fin 2)) {⟨3, ⊤⟩} = 4 := by
  classical
  refine le_antisymm ?_ ?_
  · rw [familyGeneralizedExtremalNumber_le_iff]
    intro G hℱ; rw [copyCount_top_fin_two]
    exact card_edgeFinset_le_four_of_free_top_three (hℱ ⟨3, ⊤⟩ rfl)
  · have hC4_free : FamilyFree {⟨3, (⊤ : SimpleGraph (Fin 3))⟩} (cycleGraph 4) := by
      rw [familyFree_singleton]; rintro ⟨φ⟩
      have htri : ∀ x y z : Fin 4,
          ¬ ((cycleGraph 4).Adj x y ∧ (cycleGraph 4).Adj x z ∧ (cycleGraph 4).Adj y z) := by
        decide
      exact htri (φ 0) (φ 1) (φ 2) ⟨φ.toHom.map_adj (by decide), φ.toHom.map_adj (by decide),
        φ.toHom.map_adj (by decide)⟩
    have hcount : (cycleGraph 4).copyCount (⊤ : SimpleGraph (Fin 2)) = 4 := by
      rw [copyCount_top_fin_two]; decide
    simpa only [hcount] using
      copyCount_le_familyGeneralizedExtremalNumber (n := 4) (H := (⊤ : SimpleGraph (Fin 2)))
        (ℱ := {⟨3, ⊤⟩}) (G := cycleGraph 4) (by decide) hC4_free

private def starGraph4 : SimpleGraph (Fin 4) where
  Adj u v := (u = 0 ∧ v ≠ 0) ∨ (v = 0 ∧ u ≠ 0)
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun _ h ↦ by rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact h2 h1⟩

private instance instDecidableRelStarGraph4Adj : DecidableRel starGraph4.Adj :=
  fun u v ↦ inferInstanceAs (Decidable ((u = 0 ∧ v ≠ 0) ∨ (v = 0 ∧ u ≠ 0)))

private lemma card_edgeFinset_starGraph4 : #starGraph4.edgeFinset = 3 := by decide

private lemma natCard_edgeSet_starGraph4 : Nat.card starGraph4.edgeSet = 3 := by
  rw [Nat.card_eq_fintype_card, ← Set.toFinset_card]; exact card_edgeFinset_starGraph4

private lemma natCard_edgeSet_cycleGraph4 : Nat.card (cycleGraph 4).edgeSet = 4 := by
  rw [Nat.card_eq_fintype_card, ← Set.toFinset_card]; decide

private lemma cycleGraph_four_adj_iff (i j : Fin 4) :
    (cycleGraph 4).Adj i j ↔
      (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) ∨
      (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2) ∨ (i = 3 ∧ j = 0) ∨ (i = 0 ∧ j = 3) := by
  revert i j; decide

private lemma card_edgeFinset_le_three_of_free_top_three_cycle_four {G : SimpleGraph (Fin 4)}
    [DecidableRel G.Adj] (hK3 : (⊤ : SimpleGraph (Fin 3)).Free G) (hC4 : (cycleGraph 4).Free G) :
    #G.edgeFinset ≤ 3 := by
  by_contra! hgt
  by_cases hdeg3 : ∃ v : Fin 4, 3 ≤ G.degree v
  · obtain ⟨v, hv⟩ := hdeg3
    have hsub_nbr : G.neighborFinset v ⊆ Finset.univ.erase v := fun w hw ↦
      Finset.mem_erase.mpr ⟨(G.mem_neighborFinset v w).mp hw |>.ne', Finset.mem_univ _⟩
    have hcard_erase : #(Finset.univ.erase v) = 3 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, Fintype.card_fin]
    have hnbr_eq : G.neighborFinset v = Finset.univ.erase v :=
      Finset.eq_of_subset_of_card_le hsub_nbr (by rw [hcard_erase]; exact hv)
    have hadj_all : ∀ w : Fin 4, w ≠ v → G.Adj v w := fun w hw ↦
      (G.mem_neighborFinset v w).mp (hnbr_eq ▸ Finset.mem_erase.mpr ⟨hw, Finset.mem_univ _⟩)
    have hinc : ∀ x y : Fin 4, G.Adj x y → x = v ∨ y = v := by
      intro x y hxy; by_contra! hne
      let g : Fin 3 → Fin 4 := ![v, x, y]
      have g_inj : Function.Injective g := fun i j hij ↦ by
        fin_cases i <;> fin_cases j <;> simp_all [g, hne.1.symm, hne.2.symm, hxy.ne]
      have g_adj : ∀ {i j : Fin 3}, (⊤ : SimpleGraph (Fin 3)).Adj i j → G.Adj (g i) (g j) :=
        fun {i j} hij ↦ by
          have hvx := hadj_all x hne.1; have hvy := hadj_all y hne.2
          fin_cases i <;> fin_cases j <;> simp_all [g, hvx.symm, hvy.symm, hxy.symm]
      exact hK3 ⟨⟨⟨g, g_adj⟩, g_inj⟩⟩
    have hedge_sub : G.edgeFinset ⊆ (Finset.univ.erase v).image (fun w ↦ s(v, w)) := by
      intro e he; induction e using Sym2.inductionOn with | hf x y
      rw [mem_edgeFinset] at he
      rcases hinc x y he with rfl | rfl
      · exact Finset.mem_image.mpr ⟨y, Finset.mem_erase.mpr ⟨he.ne', Finset.mem_univ _⟩, rfl⟩
      · exact Finset.mem_image.mpr
          ⟨x, Finset.mem_erase.mpr ⟨he.ne, Finset.mem_univ _⟩, Sym2.eq_swap⟩
    have hcard := (Finset.card_le_card hedge_sub).trans Finset.card_image_le
    rw [hcard_erase] at hcard; omega
  · push Not at hdeg3
    have hsum : ∑ v : Fin 4, G.degree v = 2 * #G.edgeFinset := G.sum_degrees_eq_twice_card_edges
    have hdeg2 : ∀ v : Fin 4, G.degree v = 2 := by
      by_contra! hex; obtain ⟨v₀, hv₀⟩ := hex
      have hle : ∑ v : Fin 4, G.degree v ≤ 7 := calc
        ∑ v : Fin 4, G.degree v = G.degree v₀ + ∑ v ∈ Finset.univ.erase v₀, G.degree v :=
          (Finset.add_sum_erase Finset.univ _ (Finset.mem_univ v₀)).symm
        _ ≤ 1 + ∑ _ ∈ Finset.univ.erase v₀, 2 := Nat.add_le_add (by have := hdeg3 v₀; omega)
          (Finset.sum_le_sum fun v _ ↦ by have := hdeg3 v; omega)
        _ = 7 := by simp [Finset.card_erase_of_mem]
      omega
    obtain ⟨a, b, hab, hnbr0⟩ := Finset.card_eq_two.mp (hdeg2 0)
    have ha0_adj : G.Adj 0 a :=
      (G.mem_neighborFinset 0 a).mp (hnbr0 ▸ Finset.mem_insert_self _ _)
    have hb0_adj : G.Adj 0 b :=
      (G.mem_neighborFinset 0 b).mp (hnbr0 ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    obtain ⟨c, hc0, hca, hcb⟩ :=
      (by decide : ∀ a b : Fin 4, a ≠ 0 → b ≠ 0 → a ≠ b →
        ∃ c : Fin 4, c ≠ 0 ∧ c ≠ a ∧ c ≠ b) a b ha0_adj.ne' hb0_adj.ne' hab
    have hnc0 : ¬ G.Adj 0 c := fun h ↦ by
      have hm := (G.mem_neighborFinset 0 c).mpr h
      rw [hnbr0, Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with rfl | rfl <;> contradiction
    have hnbrc_sub : G.neighborFinset c ⊆ (Finset.univ.erase c).erase 0 := fun x hx ↦ by
      have hxc : G.Adj c x := (G.mem_neighborFinset c x).mp hx
      exact Finset.mem_erase.mpr
        ⟨fun h ↦ hnc0 (h ▸ hxc.symm), Finset.mem_erase.mpr ⟨hxc.ne', Finset.mem_univ _⟩⟩
    have hcard_ce : #((Finset.univ.erase c).erase (0 : Fin 4)) = 2 := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hc0.symm, Finset.mem_univ _⟩),
        Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
    have hnbrc_eq : G.neighborFinset c = (Finset.univ.erase c).erase 0 :=
      Finset.eq_of_subset_of_card_le hnbrc_sub
        (by rw [hcard_ce, G.card_neighborFinset_eq_degree, hdeg2 c])
    have hac : G.Adj c a := (G.mem_neighborFinset c a).mp (hnbrc_eq ▸ Finset.mem_erase.mpr
      ⟨ha0_adj.ne', Finset.mem_erase.mpr ⟨hca.symm, Finset.mem_univ _⟩⟩)
    have hbc : G.Adj c b := (G.mem_neighborFinset c b).mp (hnbrc_eq ▸ Finset.mem_erase.mpr
      ⟨hb0_adj.ne', Finset.mem_erase.mpr ⟨hcb.symm, Finset.mem_univ _⟩⟩)
    let g : Fin 4 → Fin 4 := ![0, a, c, b]
    have g_inj : Function.Injective g := fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;>
        simp_all [g, ha0_adj.ne, hb0_adj.ne, hc0.symm, hca.symm, hcb.symm]
    have g_adj : ∀ {i j : Fin 4}, (cycleGraph 4).Adj i j → G.Adj (g i) (g j) := fun {i j} hij ↦ by
      rw [cycleGraph_four_adj_iff] at hij
      fin_cases i <;> fin_cases j <;> simp_all [g, ha0_adj.symm, hb0_adj.symm, hac.symm, hbc.symm]
    exact hC4 ⟨⟨⟨g, g_adj⟩, g_inj⟩⟩

/-- Concrete two-graph family witness: `ex(4, K_2, {K_3, C_4}) = 3`. -/
theorem familyGeneralizedExtremalNumber_four_top_two_top_three_cycle_four :
    familyGeneralizedExtremalNumber 4 (⊤ : SimpleGraph (Fin 2)) {⟨3, ⊤⟩, ⟨4, cycleGraph 4⟩} =
      3 := by
  classical
  refine le_antisymm ?_ ?_
  · rw [familyGeneralizedExtremalNumber_le_iff]
    intro G hℱ; rw [copyCount_top_fin_two]
    exact card_edgeFinset_le_three_of_free_top_three_cycle_four
      (hℱ ⟨3, ⊤⟩ (Set.mem_insert _ _))
      (hℱ ⟨4, cycleGraph 4⟩ (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
  · have hstar_K3 : (⊤ : SimpleGraph (Fin 3)).Free starGraph4 := by
      rintro ⟨φ⟩
      have h01 := φ.toHom.map_adj (by decide : (⊤ : SimpleGraph (Fin 3)).Adj 0 1)
      have h02 := φ.toHom.map_adj (by decide : (⊤ : SimpleGraph (Fin 3)).Adj 0 2)
      have h12 := φ.toHom.map_adj (by decide : (⊤ : SimpleGraph (Fin 3)).Adj 1 2)
      by_cases h0 : φ 0 = 0
      · rcases h12 with ⟨h, _⟩ | ⟨h, _⟩ <;> exact absurd (φ.injective (h0.trans h.symm)) (by decide)
      · rcases h01 with ⟨h, _⟩ | ⟨h1, _⟩; · exact h0 h
        rcases h02 with ⟨h, _⟩ | ⟨h2, _⟩; · exact h0 h
        exact absurd (φ.injective (h1.trans h2.symm)) (by decide)
    have hstar_C4 : (cycleGraph 4).Free starGraph4 := by
      rintro ⟨φ⟩
      have hle := Fintype.card_le_of_injective φ.mapEdgeSet φ.mapEdgeSet.injective
      rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
        natCard_edgeSet_cycleGraph4, natCard_edgeSet_starGraph4] at hle
      omega
    have hstar_free : FamilyFree {⟨3, (⊤ : SimpleGraph (Fin 3))⟩, ⟨4, cycleGraph 4⟩}
        starGraph4 := fun P hP ↦ by
      rcases Set.mem_insert_iff.mp hP with rfl | hmem
      · exact hstar_K3
      · rw [Set.mem_singleton_iff.mp hmem]; exact hstar_C4
    have hcount : starGraph4.copyCount (⊤ : SimpleGraph (Fin 2)) = 3 := by
      rw [copyCount_top_fin_two]; convert card_edgeFinset_starGraph4
    simpa only [hcount] using
      copyCount_le_familyGeneralizedExtremalNumber (n := 4) (H := (⊤ : SimpleGraph (Fin 2)))
        (ℱ := {⟨3, ⊤⟩, ⟨4, cycleGraph 4⟩}) (G := starGraph4) (by decide) hstar_free

/-- Adding `C_4` to `{K_3}` strictly lowers `ex(4, K_2, ℱ)` from `4` to `3`. -/
theorem familyGeneralizedExtremalNumber_four_top_two_strict_drop :
    familyGeneralizedExtremalNumber 4 (⊤ : SimpleGraph (Fin 2)) {⟨3, ⊤⟩, ⟨4, cycleGraph 4⟩} <
      familyGeneralizedExtremalNumber 4 (⊤ : SimpleGraph (Fin 2)) {⟨3, ⊤⟩} := by
  rw [familyGeneralizedExtremalNumber_four_top_two_top_three_cycle_four,
    familyGeneralizedExtremalNumber_four_top_two_singleton_top_three]; decide

/-- Witness for `ex(n, H, ℱ) = 0` when an edgeless graph on at most `n` vertices belongs to
`ℱ`. -/
theorem familyGeneralizedExtremalNumber_four_top_two_bot_mem :
    familyGeneralizedExtremalNumber 4 (⊤ : SimpleGraph (Fin 2)) {⟨3, ⊤⟩, ⟨2, ⊥⟩} = 0 :=
  familyGeneralizedExtremalNumber_eq_zero_of_bot_mem (by decide) (⊤ : SimpleGraph (Fin 2))
    (Set.mem_insert_of_mem _ (Set.mem_singleton _))

/-- Counterexample showing that `P.2 ≠ ⊥` alone does not guarantee monotonicity in `n`: forbidding
`K_2 ⊔ K_1` on `3` vertices gives `ex(2, K_2, {K_2 ⊔ K_1}) = 1 > 0 = ex(3, K_2, {K_2 ⊔ K_1})`. -/
theorem familyGeneralizedExtremalNumber_two_k2_k1_gt_three :
    let P : SimpleGraph (Fin 3) := SimpleGraph.fromEdgeSet {s((0 : Fin 3), 1)}
    (∀ Q ∈ ({⟨3, P⟩} : Set (Σ m : ℕ, SimpleGraph (Fin m))), Q.2 ≠ ⊥) ∧
      familyGeneralizedExtremalNumber 3 (⊤ : SimpleGraph (Fin 2)) {⟨3, P⟩} <
        familyGeneralizedExtremalNumber 2 (⊤ : SimpleGraph (Fin 2)) {⟨3, P⟩} := by
  classical
  intro P
  refine ⟨?_, ?_⟩
  · rintro Q hQ hbot
    rcases Set.mem_singleton_iff.mp hQ with rfl
    dsimp only at hbot
    have hadj : P.Adj 0 1 := by simp [P]
    rw [hbot] at hadj; exact hadj
  · have hex2 : 1 ≤ familyGeneralizedExtremalNumber 2 (⊤ : SimpleGraph (Fin 2)) {⟨3, P⟩} := by
      have hfree : FamilyFree {⟨3, P⟩} (⊤ : SimpleGraph (Fin 2)) := by
        rw [familyFree_singleton]; rintro ⟨φ⟩
        have hle := Fintype.card_le_of_injective φ φ.injective
        simp only [Fintype.card_fin] at hle; omega
      have hcount : (⊤ : SimpleGraph (Fin 2)).copyCount (⊤ : SimpleGraph (Fin 2)) = 1 := by
        rw [copyCount_top_fin_two]; decide
      simpa only [hcount] using
        copyCount_le_familyGeneralizedExtremalNumber (n := 2) (H := (⊤ : SimpleGraph (Fin 2)))
          (ℱ := {⟨3, P⟩}) (G := (⊤ : SimpleGraph (Fin 2))) (by decide) hfree
    have hex3 : familyGeneralizedExtremalNumber 3 (⊤ : SimpleGraph (Fin 2)) {⟨3, P⟩} = 0 := by
      rw [← Nat.le_zero, familyGeneralizedExtremalNumber_le_iff]
      intro G hℱ
      rw [copyCount_top_fin_two, Nat.le_zero, Finset.card_eq_zero, edgeFinset_eq_empty]
      by_contra hne
      obtain ⟨e, he⟩ := edgeSet_nonempty.mpr hne
      induction e using Sym2.inductionOn with | hf u v
      rw [mem_edgeSet] at he
      obtain ⟨w, hwu, hwv⟩ := (by decide : ∀ a b : Fin 3, ∃ w : Fin 3, w ≠ a ∧ w ≠ b) u v
      let g : Fin 3 → Fin 3 := ![u, v, w]
      have g_inj : Function.Injective g := fun i j hij ↦ by
        fin_cases i <;> fin_cases j <;> simp_all [g, he.ne, hwu.symm, hwv.symm]
      have g_adj : ∀ {i j : Fin 3}, P.Adj i j → G.Adj (g i) (g j) := fun {i j} hij ↦ by
        simp only [P, fromEdgeSet_adj, Set.mem_singleton_iff, Sym2.eq_iff, ne_eq] at hij
        rcases hij.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact he; exact he.symm]
      exact hℱ ⟨3, P⟩ rfl ⟨⟨⟨g, g_adj⟩, g_inj⟩⟩
    omega

end Witnesses

end SimpleGraph
