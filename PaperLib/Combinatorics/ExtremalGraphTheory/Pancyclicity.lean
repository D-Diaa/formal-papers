module

public import PaperLib.Combinatorics.ExtremalGraphTheory.BondySimonovits
public import PaperLib.Combinatorics.ExtremalGraphTheory.TriangleStability
public import PaperLib.Combinatorics.SimpleGraph.Hamiltonian

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Graph Pancyclicity, Exceptional Families, and Bondy's Theorem

This module introduces graph pancyclicity (`PaperLib.SimpleGraph.IsPancyclic`, requiring
`3 ≤ Fintype.card V` and containment of `cycleGraph ℓ` for all `3 ≤ ℓ ≤ Fintype.card V`), defines
the exceptional graph families $K_{a+1} \cdot K_{b+1}$
(`PaperLib.SimpleGraph.twoCliquesSharingVertex`) and $\overline{K}_a + K_b$
(`PaperLib.SimpleGraph.splitIndepCliqueGraph`), proves a uniform parameterized even-cycle
corollary of the Bondy–Simonovits theorem, and establishes Bondy's 1971 pancyclicity theorem under
standard Lean axioms.

The sharp minimum-degree classification ($\delta(G) \ge \lfloor n / 2 \rfloor$) and the explicit
five-vertex counterexample $K_4 \cdot K_2$ to unguarded $\mathrm{Ore}(n - 1)$ are formalized in
`PaperLib.Combinatorics.ExtremalGraphTheory.MinDegreePancyclicity`.

## Main declarations

* `PaperLib.SimpleGraph.IsPancyclic`, `PaperLib.SimpleGraph.isPancyclic_def`,
  `PaperLib.SimpleGraph.isPancyclic_iff`, `PaperLib.SimpleGraph.IsPancyclic.three_le_card`,
  `PaperLib.SimpleGraph.IsPancyclic.mono`, `PaperLib.SimpleGraph.Iso.isPancyclic_iff`,
  `PaperLib.SimpleGraph.IsPancyclic.isHamiltonian`,
  `PaperLib.SimpleGraph.not_isPancyclic_of_card_lt_three`,
  `PaperLib.SimpleGraph.isPancyclic_top`,
  `PaperLib.SimpleGraph.not_isPancyclic_of_cliqueFree_three`,
  `PaperLib.SimpleGraph.not_isPancyclic_of_isBipartite`,
  `PaperLib.SimpleGraph.not_isPancyclic_completeBipartiteGraph`: pancyclicity predicate,
  monotonicity, isomorphism invariance, Hamiltonicity, order guard, complete-graph pancyclicity,
  and triangle-free / bipartite obstructions.
* `PaperLib.SimpleGraph.twoCliquesSharingVertex`,
  `PaperLib.SimpleGraph.twoCliquesSharingVertex_adj`,
  `PaperLib.SimpleGraph.instDecidableRelTwoCliquesSharingVertex`,
  `PaperLib.SimpleGraph.splitIndepCliqueGraph`,
  `PaperLib.SimpleGraph.splitIndepCliqueGraph_adj`,
  `PaperLib.SimpleGraph.instDecidableRelSplitIndepCliqueGraph`: exceptional graph families
  $K_{a+1} \cdot K_{b+1}$ and $\overline{K}_a + K_b$.
* `PaperLib.SimpleGraph.exists_cycleGraph_two_mul_of_card_edgeFinset_gt`: uniform parameterized
  Bondy–Simonovits even-cycle corollary (`max (36 * m) (54 * c) * n ^ (1 + 1 / m) < |E(G)|`
  forces `cycleGraph (2 * ℓ) ⊑ G` for all `m ≤ ℓ` with `(ℓ : ℝ) ≤ c * n ^ (1 / m)`).
* `PaperLib.SimpleGraph.cycleGraph_isContained_of_fin_embedding`,
  `PaperLib.SimpleGraph.exists_fin_embedding_of_cycleGraph_isContained`,
  `PaperLib.SimpleGraph.exists_fin_equiv_of_isHamiltonian`,
  `PaperLib.SimpleGraph.cycleGraph_isContained_of_fin_embedding_ge_three`,
  `PaperLib.SimpleGraph.cycleGraph_isContained_of_chord`,
  `PaperLib.SimpleGraph.not_adj_succ_add_two_of_free_sub_one`,
  `PaperLib.SimpleGraph.cycleGraph_isContained_of_external_pair`,
  `PaperLib.SimpleGraph.cycleGraph_isContained_of_cycle_and_external_deg`,
  `PaperLib.SimpleGraph.cycleGraph_isContained_of_two_mul_cycle_and_external_half`,
  `PaperLib.SimpleGraph.isPancyclic_or_iso_completeBipartite_of_isHamiltonian_card_edges`:
  `Fin`-indexed cycle embeddings, chord shortcuts, external-vertex cycle insertion, and Bondy's
  1971 pancyclicity theorem (`n ^ 2 ≤ 4 * |E(G)|` and `G.IsHamiltonian` imply `IsPancyclic G`
  or `G ≃g K_{n/2, n/2}` with `Even n`).

## References

* J. A. Bondy, *Pancyclic graphs I*, Journal of Combinatorial Theory, Series B **11** (1971),
  no. 1, 80–84, DOI `10.1016/0095-8956(71)90016-5`.
* J. A. Bondy and M. Simonovits, *Cycles of even length in graphs*, Journal of Combinatorial
  Theory, Series B **16** (1974), no. 2, 97–105, DOI `10.1016/0095-8956(74)90052-5`.
-/

public section

open Finset Function SimpleGraph

namespace PaperLib.SimpleGraph

/-! ### 1. Pancyclicity predicate and basic API -/

section PancyclicAPI

/-- A simple graph `G` on a finite vertex type `V` is *pancyclic* if `3 ≤ Fintype.card V` and `G`
contains a copy of `cycleGraph ℓ` for every integer `ℓ` with `3 ≤ ℓ ≤ Fintype.card V`. -/
@[expose] def IsPancyclic {V : Type*} [Fintype V] (G : SimpleGraph V) : Prop :=
  3 ≤ Fintype.card V ∧ ∀ ℓ : ℕ, 3 ≤ ℓ → ℓ ≤ Fintype.card V → cycleGraph ℓ ⊑ G

/-- Definitional expansion of `PaperLib.SimpleGraph.IsPancyclic`. -/
theorem isPancyclic_def {V : Type*} [Fintype V] (G : SimpleGraph V) :
    IsPancyclic G =
      (3 ≤ Fintype.card V ∧ ∀ ℓ : ℕ, 3 ≤ ℓ → ℓ ≤ Fintype.card V → cycleGraph ℓ ⊑ G) := rfl

/-- Logical characterization of `PaperLib.SimpleGraph.IsPancyclic`. -/
@[grind =]
theorem isPancyclic_iff {V : Type*} [Fintype V] {G : SimpleGraph V} :
    IsPancyclic G ↔
      3 ≤ Fintype.card V ∧ ∀ ℓ : ℕ, 3 ≤ ℓ → ℓ ≤ Fintype.card V → cycleGraph ℓ ⊑ G := Iff.rfl

/-- Every pancyclic graph has at least `3` vertices. -/
theorem IsPancyclic.three_le_card {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : IsPancyclic G) : 3 ≤ Fintype.card V := hG.1

/-- Pancyclicity is upward closed under spanning-subgraph inclusion. -/
theorem IsPancyclic.mono {V : Type*} [Fintype V] {G H : SimpleGraph V} (hle : G ≤ H)
    (hG : IsPancyclic G) : IsPancyclic H :=
  ⟨hG.1, fun ℓ h3 hℓ ↦ (hG.2 ℓ h3 hℓ).mono_right hle⟩

/-- Graph isomorphisms preserve pancyclicity. -/
theorem Iso.isPancyclic_iff {V W : Type*} [Fintype V] [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) : IsPancyclic G ↔ IsPancyclic H := by
  have hcard : Fintype.card V = Fintype.card W := Fintype.card_congr e.toEquiv
  rw [isPancyclic_def G, isPancyclic_def H, hcard]
  exact and_congr_right fun _ ↦ forall_congr' fun ℓ ↦ imp_congr_right fun _ ↦
    imp_congr_right fun _ ↦ isContained_congr_right e

/-- Every pancyclic graph is Hamiltonian. -/
theorem IsPancyclic.isHamiltonian {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (hG : IsPancyclic G) : G.IsHamiltonian :=
  (isHamiltonian_iff_cycleGraph_isContained hG.1).mpr (hG.2 (Fintype.card V) hG.1 le_rfl)

/-- No graph on strictly fewer than `3` vertices is pancyclic. -/
theorem not_isPancyclic_of_card_lt_three {V : Type*} [Fintype V] (G : SimpleGraph V)
    (h : Fintype.card V < 3) : ¬ IsPancyclic G :=
  fun hG ↦ absurd hG.1 (not_le_of_gt h)

/-- Every complete graph `⊤` on at least `3` vertices is pancyclic. -/
theorem isPancyclic_top {V : Type*} [Fintype V] (hn : 3 ≤ Fintype.card V) :
    IsPancyclic (⊤ : SimpleGraph V) := by
  refine ⟨hn, fun ℓ _ hℓ ↦ ?_⟩
  rw [isContained_top_iff]
  exact Embedding.nonempty_of_card_le (by simpa using hℓ)

/-- No triangle-free graph is pancyclic. -/
theorem not_isPancyclic_of_cliqueFree_three {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hcf : G.CliqueFree 3) : ¬ IsPancyclic G := by
  intro hG
  have h3 : cycleGraph 3 ⊑ G := hG.2 3 le_rfl hG.1
  rw [cycleGraph_three_eq_top] at h3
  exact (cliqueFree_iff_free_top_fin.mp hcf) h3

/-- No bipartite graph is pancyclic, as bipartite graphs are triangle-free. -/
theorem not_isPancyclic_of_isBipartite {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hbip : G.IsBipartite) : ¬ IsPancyclic G := by
  classical
  obtain ⟨c⟩ := hbip
  refine not_isPancyclic_of_cliqueFree_three fun s hs ↦ ?_
  obtain ⟨a, b, d, hab, had, hbd, _⟩ := is3Clique_iff.mp hs
  have h1 : c a ≠ c b := c.valid hab
  have h2 : c a ≠ c d := c.valid had
  have h3 : c b ≠ c d := c.valid hbd
  omega

/-- No complete bipartite graph `completeBipartiteGraph α β` is pancyclic. -/
theorem not_isPancyclic_completeBipartiteGraph {α β : Type*} [Fintype α] [Fintype β] :
    ¬ IsPancyclic (completeBipartiteGraph α β) :=
  not_isPancyclic_of_isBipartite (IsBipartite.completeBipartiteGraph α β)

end PancyclicAPI

/-! ### 2. Exceptional graph families -/

section ExceptionalFamilies

/-- The union $K_{a+1} \cdot K_{b+1}$ of two cliques of orders `a + 1` and `b + 1` on
`Fin (a + b + 1)` sharing the single cut-vertex `⟨a, _⟩`. -/
@[expose] def twoCliquesSharingVertex (a b : ℕ) : SimpleGraph (Fin (a + b + 1)) where
  Adj u v := u ≠ v ∧ ((u.val ≤ a ∧ v.val ≤ a) ∨ (a ≤ u.val ∧ a ≤ v.val))
  symm.symm _ _ h := ⟨h.1.symm, h.2.imp (fun h1 ↦ ⟨h1.2, h1.1⟩) (fun h2 ↦ ⟨h2.2, h2.1⟩)⟩
  loopless.irrefl _ h := h.1 rfl

/-- Adjacency characterization of `PaperLib.SimpleGraph.twoCliquesSharingVertex`. -/
@[simp, grind =]
theorem twoCliquesSharingVertex_adj {a b : ℕ} (u v : Fin (a + b + 1)) :
    (twoCliquesSharingVertex a b).Adj u v ↔
      u ≠ v ∧ ((u.val ≤ a ∧ v.val ≤ a) ∨ (a ≤ u.val ∧ a ≤ v.val)) := Iff.rfl

/-- Decidable adjacency instance for `PaperLib.SimpleGraph.twoCliquesSharingVertex`. -/
instance instDecidableRelTwoCliquesSharingVertex (a b : ℕ) :
    DecidableRel (twoCliquesSharingVertex a b).Adj := fun u v ↦
  inferInstanceAs (Decidable (u ≠ v ∧ ((u.val ≤ a ∧ v.val ≤ a) ∨ (a ≤ u.val ∧ a ≤ v.val))))

/-- The split join $\overline{K}_a + K_b$ on `Fin a ⊕ Fin b`, in which `Sum.inl` forms an
independent set of size `a`, `Sum.inr` forms a clique of size `b`, and all cross edges are
present. -/
@[expose] def splitIndepCliqueGraph (a b : ℕ) : SimpleGraph (Fin a ⊕ Fin b) where
  Adj x y := x ≠ y ∧ (x.isRight ∨ y.isRight)
  symm.symm _ _ h := ⟨h.1.symm, h.2.symm⟩
  loopless.irrefl _ h := h.1 rfl

/-- Adjacency characterization of `PaperLib.SimpleGraph.splitIndepCliqueGraph`. -/
@[simp, grind =]
theorem splitIndepCliqueGraph_adj {a b : ℕ} (x y : Fin a ⊕ Fin b) :
    (splitIndepCliqueGraph a b).Adj x y ↔ x ≠ y ∧ (x.isRight ∨ y.isRight) := Iff.rfl

/-- Decidable adjacency instance for `PaperLib.SimpleGraph.splitIndepCliqueGraph`. -/
instance instDecidableRelSplitIndepCliqueGraph (a b : ℕ) :
    DecidableRel (splitIndepCliqueGraph a b).Adj := fun x y ↦
  inferInstanceAs (Decidable (x ≠ y ∧ (x.isRight ∨ y.isRight)))

end ExceptionalFamilies

/-! ### 3. Uniform parameterized Bondy–Simonovits corollary -/

section BondySimonovitsCorollary

private lemma log_le_inv_mul_rpow {x ε : ℝ} (hx : 1 ≤ x) (hε : 0 < ε) :
    Real.log x ≤ ε⁻¹ * x ^ ε := by
  have hx0 : 0 < x := by positivity
  have hy_pos : 0 < x ^ ε := Real.rpow_pos_of_pos hx0 ε
  have hlog_y : Real.log (x ^ ε) = ε * Real.log x := Real.log_rpow hx0 ε
  have hle : ε * Real.log x ≤ x ^ ε := by linarith [Real.log_le_sub_one_of_pos hy_pos]
  calc Real.log x = ε⁻¹ * (ε * Real.log x) := by field_simp
    _ ≤ ε⁻¹ * x ^ ε := mul_le_mul_of_nonneg_left hle (by positivity)

/-- **Uniform parameterized Bondy–Simonovits even-cycle corollary**: for any `m ≥ 2` and `c : ℝ`,
if a finite simple graph `G` satisfies
`max (36 * m) (54 * c) * |V(G)| ^ (1 + 1 / m) < |E(G)|`, then `G` contains a copy of
`cycleGraph (2 * ℓ)` for every integer `ℓ ≥ m` with `(ℓ : ℝ) ≤ c * |V(G)| ^ (1 / m)`. -/
theorem exists_cycleGraph_two_mul_of_card_edgeFinset_gt {V : Type*} [Fintype V]
    (G : SimpleGraph V) [Fintype G.edgeSet] {m : ℕ} (hm : 2 ≤ m) (c : ℝ)
    (he : max (36 * (m : ℝ)) (54 * c) * (Fintype.card V : ℝ) ^ (1 + 1 / (m : ℝ)) <
      (G.edgeFinset.card : ℝ))
    {ℓ : ℕ} (hℓm : m ≤ ℓ) (hℓ : (ℓ : ℝ) ≤ c * (Fintype.card V : ℝ) ^ (1 / (m : ℝ))) :
    cycleGraph (2 * ℓ) ⊑ G := by
  by_contra hfree
  have hbs := card_edgeFinset_le_of_free_cycleGraph_two_mul (le_trans hm hℓm) hfree
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hcard_pos : 0 < Fintype.card V := by
    by_contra h0
    have hcard0 : Fintype.card V = 0 := Nat.eq_zero_of_not_pos h0
    have : IsEmpty V := Fintype.card_eq_zero_iff.mp hcard0
    have he0 : G.edgeFinset = ∅ := eq_empty_of_isEmpty _
    have hexp_pos : (0 : ℝ) < 1 + 1 / (m : ℝ) := add_pos one_pos (div_pos one_pos hm_pos)
    rw [he0, card_empty, Nat.cast_zero, hcard0, Nat.cast_zero, Real.zero_rpow hexp_pos.ne'] at he
    linarith
  set n : ℝ := (Fintype.card V : ℝ)
  have hn1 : 1 ≤ n := Nat.one_le_cast.mpr hcard_pos
  have hn_pos : 0 < n := by linarith
  have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := Nat.cast_pos.mpr (by omega)
  suffices hbound :
      18 * (ℓ : ℝ) * n ^ (1 / (ℓ : ℝ)) ≤ max (36 * (m : ℝ)) (54 * c) * n ^ (1 / (m : ℝ)) by
    have hbs' : (G.edgeFinset.card : ℝ) ≤ 18 * (ℓ : ℝ) * (n * n ^ (1 / (ℓ : ℝ))) := by
      rwa [Real.rpow_add hn_pos, Real.rpow_one] at hbs
    have he' : max (36 * (m : ℝ)) (54 * c) * (n * n ^ (1 / (m : ℝ))) <
        (G.edgeFinset.card : ℝ) := by
      rwa [Real.rpow_add hn_pos, Real.rpow_one] at he
    nlinarith
  by_cases hℓ2m : ℓ ≤ 2 * m
  · have hℓ_cast : (ℓ : ℝ) ≤ 2 * (m : ℝ) := by exact_mod_cast hℓ2m
    have hexp_le : 1 / (ℓ : ℝ) ≤ 1 / (m : ℝ) :=
      one_div_le_one_div_of_le hm_pos (by exact_mod_cast hℓm)
    have hrpow_le : n ^ (1 / (ℓ : ℝ)) ≤ n ^ (1 / (m : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le hn1 hexp_le
    have hrpow_nn : 0 ≤ n ^ (1 / (ℓ : ℝ)) := by positivity
    have hrpow_m_nn : 0 ≤ n ^ (1 / (m : ℝ)) := by positivity
    have hmax1 : 36 * (m : ℝ) ≤ max (36 * (m : ℝ)) (54 * c) := le_max_left _ _
    nlinarith
  · push Not at hℓ2m
    have hℓ_ge : 2 * (m : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ2m.le
    by_cases hlog : Real.log n ≤ (ℓ : ℝ)
    · have hdiv_le : Real.log n / (ℓ : ℝ) ≤ 1 := (div_le_one hℓ_pos).mpr hlog
      have hrpow_le3 : n ^ (1 / (ℓ : ℝ)) ≤ 3 := by
        rw [Real.rpow_def_of_pos hn_pos, mul_one_div]
        exact (Real.exp_le_exp.mpr hdiv_le).trans Real.exp_one_lt_three.le
      have hrpow_nn : 0 ≤ n ^ (1 / (ℓ : ℝ)) := by positivity
      have hmax2 : 54 * c ≤ max (36 * (m : ℝ)) (54 * c) := le_max_right _ _
      have hrpow_m_nn : 0 ≤ n ^ (1 / (m : ℝ)) := by positivity
      calc 18 * (ℓ : ℝ) * n ^ (1 / (ℓ : ℝ))
          ≤ 18 * (ℓ : ℝ) * 3 := by nlinarith
        _ = 54 * (ℓ : ℝ) := by ring
        _ ≤ 54 * (c * n ^ (1 / (m : ℝ))) := by linarith
        _ = 54 * c * n ^ (1 / (m : ℝ)) := by ring
        _ ≤ max (36 * (m : ℝ)) (54 * c) * n ^ (1 / (m : ℝ)) := by nlinarith
    · push Not at hlog
      have hε : (0 : ℝ) < (2 * (m : ℝ))⁻¹ := by positivity
      have hlog_bd : Real.log n ≤ 2 * (m : ℝ) * n ^ (1 / (2 * (m : ℝ))) := by
        simpa [one_div] using log_le_inv_mul_rpow hn1 hε
      have hℓ_le : (ℓ : ℝ) ≤ 2 * (m : ℝ) * n ^ (1 / (2 * (m : ℝ))) := hlog.le.trans hlog_bd
      have hrpow_half : n ^ (1 / (ℓ : ℝ)) ≤ n ^ (1 / (2 * (m : ℝ))) :=
        Real.rpow_le_rpow_of_exponent_le hn1 (one_div_le_one_div_of_le (by positivity) hℓ_ge)
      have hprod_eq : n ^ (1 / (2 * (m : ℝ))) * n ^ (1 / (2 * (m : ℝ))) = n ^ (1 / (m : ℝ)) := by
        rw [← Real.rpow_add hn_pos]
        congr 1
        field_simp
        ring
      have h2m_nn : 0 ≤ n ^ (1 / (2 * (m : ℝ))) := by positivity
      have h1ℓ_nn : 0 ≤ n ^ (1 / (ℓ : ℝ)) := by positivity
      have hrpow_m_nn : 0 ≤ n ^ (1 / (m : ℝ)) := by positivity
      have hmax1 : 36 * (m : ℝ) ≤ max (36 * (m : ℝ)) (54 * c) := le_max_left _ _
      calc 18 * (ℓ : ℝ) * n ^ (1 / (ℓ : ℝ))
          ≤ 18 * (2 * (m : ℝ) * n ^ (1 / (2 * (m : ℝ)))) * n ^ (1 / (2 * (m : ℝ))) := by
            nlinarith
        _ = 36 * (m : ℝ) * (n ^ (1 / (2 * (m : ℝ))) * n ^ (1 / (2 * (m : ℝ)))) := by ring
        _ = 36 * (m : ℝ) * n ^ (1 / (m : ℝ)) := by rw [hprod_eq]
        _ ≤ max (36 * (m : ℝ)) (54 * c) * n ^ (1 / (m : ℝ)) := by nlinarith

end BondySimonovitsCorollary

/-! ### 4. Bondy's 1971 Pancyclicity Theorem -/

section BondyPancyclicity

private lemma eq_add_one_or_eq_add_one_of_cycleGraph_adj {m : ℕ} [NeZero m] {a b : Fin m}
    (h : (cycleGraph m).Adj a b) : b = a + 1 ∨ a = b + 1 := by
  rw [cycleGraph_adj'] at h
  rcases h with h1 | h1
  · have hm : 2 ≤ m := by have := (a - b).isLt; omega
    have h1' : (1 : Fin m).val = 1 := by rw [Fin.val_one', Nat.mod_eq_of_lt hm]
    right
    rw [sub_eq_iff_eq_add.mp (Fin.ext (h1.trans h1'.symm)), add_comm]
  · have hm : 2 ≤ m := by have := (b - a).isLt; omega
    have h1' : (1 : Fin m).val = 1 := by rw [Fin.val_one', Nat.mod_eq_of_lt hm]
    left
    rw [sub_eq_iff_eq_add.mp (Fin.ext (h1.trans h1'.symm)), add_comm]

private lemma cycleGraph_adj_add_one {m : ℕ} [NeZero m] (hm : 3 ≤ m) (i : Fin m) :
    (cycleGraph m).Adj i (i + 1) := by
  rw [cycleGraph_adj']
  right
  rw [add_sub_cancel_left, Fin.val_one', Nat.mod_eq_of_lt (by omega)]

/-- An injective `Fin ℓ`-indexed cyclic walk (`G.Adj (f i) (f (i + 1))` for all `i`) embeds
`cycleGraph ℓ` into `G`. -/
theorem cycleGraph_isContained_of_fin_embedding {V : Type*} {G : SimpleGraph V} {ℓ : ℕ}
    [NeZero ℓ] (f : Fin ℓ ↪ V) (hadj : ∀ i : Fin ℓ, G.Adj (f i) (f (i + 1))) :
    cycleGraph ℓ ⊑ G := by
  refine ⟨⟨⟨f, ?_⟩, f.injective⟩⟩
  intro a b hab
  rcases eq_add_one_or_eq_add_one_of_cycleGraph_adj hab with rfl | rfl
  · exact hadj a
  · exact (hadj b).symm

/-- Every copy of `cycleGraph ℓ` (`3 ≤ ℓ`) in `G` yields an injective `Fin ℓ`-indexed cyclic vertex
sequence in `G`. -/
theorem exists_fin_embedding_of_cycleGraph_isContained {V : Type*} {G : SimpleGraph V} {ℓ : ℕ}
    [NeZero ℓ] (hℓ : 3 ≤ ℓ) (h : cycleGraph ℓ ⊑ G) :
    ∃ f : Fin ℓ ↪ V, ∀ i : Fin ℓ, G.Adj (f i) (f (i + 1)) := by
  obtain ⟨c⟩ := h
  exact ⟨c.toEmbedding, fun i ↦ c.toHom.map_adj (cycleGraph_adj_add_one hℓ i)⟩

/-- Every Hamiltonian graph `G` on `3 ≤ Fintype.card V` vertices admits a bijective cyclic ordering
`v : Fin (Fintype.card V) ≃ V` with `G.Adj (v i) (v (i + 1))` for all `i`. -/
theorem exists_fin_equiv_of_isHamiltonian {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [NeZero (Fintype.card V)] (hn : 3 ≤ Fintype.card V)
    (hham : G.IsHamiltonian) :
    ∃ v : Fin (Fintype.card V) ≃ V, ∀ i : Fin (Fintype.card V), G.Adj (v i) (v (i + 1)) := by
  have hcont := (isHamiltonian_iff_cycleGraph_isContained hn).mp hham
  obtain ⟨f, hf⟩ := exists_fin_embedding_of_cycleGraph_isContained hn hcont
  refine ⟨Equiv.ofBijective f ⟨f.injective, ?_⟩, hf⟩
  exact f.injective.surjective_of_finite (Fintype.equivFin V).symm

/-- Modulo-`ℓ` variant of `PaperLib.SimpleGraph.cycleGraph_isContained_of_fin_embedding` for
`3 ≤ ℓ`. -/
theorem cycleGraph_isContained_of_fin_embedding_ge_three {V : Type*} {G : SimpleGraph V}
    {ℓ : ℕ} (hℓ3 : 3 ≤ ℓ) (f : Fin ℓ ↪ V)
    (hadj : ∀ k : Fin ℓ, G.Adj (f k) (f ⟨(k.val + 1) % ℓ, Nat.mod_lt _ (by omega)⟩)) :
    cycleGraph ℓ ⊑ G := by
  obtain ⟨m, rfl⟩ : ∃ m, ℓ = m + 3 := ⟨ℓ - 3, by omega⟩
  refine cycleGraph_isContained_of_fin_embedding f fun k ↦ ?_
  convert hadj k using 2
  ext; simp [Fin.add_def]

/-- On a Hamiltonian cycle `v : Fin N ≃ V` (`G.Adj (v i) (v (i + 1))`), two crossing chords
`(v i, v j)` and `(v (i + 1), v (i + t))` satisfying either `(j - i).val + (N + 1 - ℓ) = t.val`
(`2 ≤ (j - i).val ≤ ℓ - 2`) or `(j - i).val = t.val + (ℓ - 3)` (`ℓ ≤ (j - i).val ≤ N - 1`) span a
cycle of length `ℓ`. -/
private lemma cycleGraph_isContained_of_two_chords_forward {V : Type*} {G : SimpleGraph V}
    {N ℓ : ℕ} [NeZero N] (hℓ3 : 3 ≤ ℓ) (hℓN : ℓ < N) (v : Fin N ↪ V)
    (hcyc : ∀ i : Fin N, G.Adj (v i) (v (i + 1))) (i : Fin N) {d t : ℕ}
    (hd2 : 2 ≤ d) (hd_lt : d < N) (ht3 : 3 ≤ t) (ht_lt : t < N)
    (hij : G.Adj (v i) (v ⟨(i.val + d) % N, Nat.mod_lt _ (by omega)⟩))
    (hit : G.Adj (v (i + 1)) (v ⟨(i.val + t) % N, Nat.mod_lt _ (by omega)⟩))
    (hrel : (d + 2 ≤ ℓ ∧ t = d + N + 1 - ℓ) ∨ (ℓ ≤ d ∧ d = t + ℓ - 3)) :
    cycleGraph ℓ ⊑ G := by
  have hmod_add : ∀ a : ℕ, (⟨(i.val + a) % N, Nat.mod_lt _ (by omega)⟩ : Fin N) + 1 =
      ⟨(i.val + (a + 1)) % N, Nat.mod_lt _ (by omega)⟩ := fun a ↦ by
    ext; simp [Fin.add_def, Nat.add_assoc]
  have hi_mod : i = ⟨(i.val + 0) % N, Nat.mod_lt _ (by omega)⟩ := by
    ext; simp [Nat.mod_eq_of_lt i.isLt]
  rcases hrel with ⟨hd_ub, hteq⟩ | ⟨hd_lb, hd_eq⟩
  · let off : ℕ → ℕ := fun m ↦
      if m = 0 then 0 else if m ≤ d then d + 1 - m else N + m - ℓ
    let g : Fin ℓ → Fin N := fun k ↦ ⟨(i.val + off k.val) % N, Nat.mod_lt _ (by omega)⟩
    have hoff_lt : ∀ m < ℓ, off m < N := fun m hm ↦ by
      simp only [off]; split_ifs <;> omega
    have hg_inj : Injective g := by
      intro x y hxy
      rw [Fin.mk.injEq] at hxy
      have h2 : off x.val % N = off y.val % N := Nat.ModEq.add_left_cancel' i.val hxy
      rw [Nat.mod_eq_of_lt (hoff_lt x.val x.isLt), Nat.mod_eq_of_lt (hoff_lt y.val y.isLt)] at h2
      simp only [off] at h2
      ext; have := x.isLt; have := y.isLt; split_ifs at h2 <;> omega
    refine cycleGraph_isContained_of_fin_embedding_ge_three hℓ3 ⟨v ∘ g, v.injective.comp hg_inj⟩
      fun k ↦ ?_
    have hk_lt : k.val < ℓ := k.isLt
    change G.Adj (v (g k)) (v (g ⟨(k.val + 1) % ℓ, Nat.mod_lt _ (by omega)⟩))
    by_cases hk_last : k.val + 1 = ℓ
    · have hmod0 : (k.val + 1) % ℓ = 0 := by rw [hk_last, Nat.mod_self]
      have hgk : off k.val = N - 1 := by simp only [off]; split_ifs <;> omega
      have hg0 : g ⟨(k.val + 1) % ℓ, Nat.mod_lt _ (by omega)⟩ = i := by
        simp only [g, hmod0, off, ↓reduceIte]; exact hi_mod.symm
      rw [hg0]
      have hstep := hcyc ⟨(i.val + (N - 1)) % N, Nat.mod_lt _ (by omega)⟩
      rw [hmod_add (N - 1)] at hstep
      convert hstep using 2
      · simp only [g, hgk]
      · ext; simp only
        have : i.val + (N - 1 + 1) = i.val + N := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
    · have hmod_succ : (k.val + 1) % ℓ = k.val + 1 := Nat.mod_eq_of_lt (by omega)
      by_cases hk0 : k.val = 0
      · have hg0 : g k = i := by simp only [g, hk0, off, ↓reduceIte]; exact hi_mod.symm
        have hg1 : off ((k.val + 1) % ℓ) = d := by
          rw [hmod_succ, hk0, zero_add]; simp only [off, one_ne_zero, ↓reduceIte,
            show 1 ≤ d by omega]; omega
        rw [hg0]; simpa only [g, hg1] using hij
      · by_cases hkd_lt : k.val < d
        · have hgk : off k.val = d + 1 - k.val := by simp only [off]; split_ifs <;> omega
          have hgk1 : off ((k.val + 1) % ℓ) = d - k.val := by
            rw [hmod_succ]; simp only [off, show k.val + 1 ≠ 0 by omega, ↓reduceIte,
              show k.val + 1 ≤ d by omega]; omega
          have hstep := (hcyc ⟨(i.val + (d - k.val)) % N, Nat.mod_lt _ (by omega)⟩).symm
          rw [hmod_add (d - k.val)] at hstep
          convert hstep using 2
          · simp only [g, hgk]; congr 2; omega
          · simp only [g, hgk1]
        · by_cases hkd_eq : k.val = d
          · have hgk : g k = i + 1 := by
              have : off k.val = 1 := by simp only [off]; split_ifs <;> omega
              simp only [g, this]; ext; simp [Fin.add_def]
            have hgk1 : off ((k.val + 1) % ℓ) = t := by
              rw [hmod_succ]; simp only [off, show k.val + 1 ≠ 0 by omega, ↓reduceIte,
                show ¬ k.val + 1 ≤ d by omega]; omega
            rw [hgk]; simpa only [g, hgk1] using hit
          · have hgk : off k.val = N + k.val - ℓ := by simp only [off]; split_ifs <;> omega
            have hgk1 : off ((k.val + 1) % ℓ) = N + k.val - ℓ + 1 := by
              rw [hmod_succ]; simp only [off]; split_ifs <;> omega
            have hstep := hcyc ⟨(i.val + (N + k.val - ℓ)) % N, Nat.mod_lt _ (by omega)⟩
            rw [hmod_add (N + k.val - ℓ)] at hstep
            convert hstep using 2
            · simp only [g, hgk]
            · simp only [g, hgk1]
  · let off : ℕ → ℕ := fun m ↦ if m ≤ 1 then m else t + m - 2
    let g : Fin ℓ → Fin N := fun k ↦ ⟨(i.val + off k.val) % N, Nat.mod_lt _ (by omega)⟩
    have hoff_lt : ∀ m < ℓ, off m < N := fun m hm ↦ by
      simp only [off]; split_ifs <;> omega
    have hg_inj : Injective g := by
      intro x y hxy
      rw [Fin.mk.injEq] at hxy
      have h2 : off x.val % N = off y.val % N := Nat.ModEq.add_left_cancel' i.val hxy
      rw [Nat.mod_eq_of_lt (hoff_lt x.val x.isLt), Nat.mod_eq_of_lt (hoff_lt y.val y.isLt)] at h2
      simp only [off] at h2
      ext; have := x.isLt; have := y.isLt; split_ifs at h2 <;> omega
    refine cycleGraph_isContained_of_fin_embedding_ge_three hℓ3 ⟨v ∘ g, v.injective.comp hg_inj⟩
      fun k ↦ ?_
    have hk_lt : k.val < ℓ := k.isLt
    change G.Adj (v (g k)) (v (g ⟨(k.val + 1) % ℓ, Nat.mod_lt _ (by omega)⟩))
    by_cases hk_last : k.val + 1 = ℓ
    · have hmod0 : (k.val + 1) % ℓ = 0 := by rw [hk_last, Nat.mod_self]
      have hgk : off k.val = d := by simp only [off]; split_ifs <;> omega
      have hg0 : g ⟨(k.val + 1) % ℓ, Nat.mod_lt _ (by omega)⟩ = i := by
        simp only [g, hmod0, off, zero_le, ↓reduceIte]; exact hi_mod.symm
      rw [hg0]; simpa only [g, hgk] using hij.symm
    · have hmod_succ : (k.val + 1) % ℓ = k.val + 1 := Nat.mod_eq_of_lt (by omega)
      by_cases hk0 : k.val = 0
      · have hg0 : g k = i := by simp only [g, hk0, off, zero_le, ↓reduceIte]; exact hi_mod.symm
        have hg1 : g ⟨(k.val + 1) % ℓ, Nat.mod_lt _ (by omega)⟩ = i + 1 := by
          have : off ((k.val + 1) % ℓ) = 1 := by rw [hmod_succ, hk0]; simp [off]
          simp only [g, this]; ext; simp [Fin.add_def]
        rw [hg0, hg1]; exact hcyc i
      · by_cases hk1_eq : k.val = 1
        · have hgk : g k = i + 1 := by
            have : off k.val = 1 := by simp [off, hk1_eq]
            simp only [g, this]; ext; simp [Fin.add_def]
          have hgk1 : off ((k.val + 1) % ℓ) = t := by
            rw [hmod_succ]; simp only [off]; split_ifs <;> omega
          rw [hgk]; simpa only [g, hgk1] using hit
        · have hgk : off k.val = t + k.val - 2 := by simp only [off]; split_ifs <;> omega
          have hgk1 : off ((k.val + 1) % ℓ) = t + k.val - 2 + 1 := by
            rw [hmod_succ]; simp only [off]; split_ifs <;> omega
          have hstep := hcyc ⟨(i.val + (t + k.val - 2)) % N, Nat.mod_lt _ (by omega)⟩
          rw [hmod_add (t + k.val - 2)] at hstep
          convert hstep using 2
          · simp only [g, hgk]
          · simp only [g, hgk1]

/-- Single-chord shortcut on a `Fin N`-indexed cycle: if `G.Adj (v i) (v j)` with
`(j - i).val = ℓ - 1` (`3 ≤ ℓ ≤ N`), then `cycleGraph ℓ ⊑ G`. -/
theorem cycleGraph_isContained_of_chord {V : Type*} {G : SimpleGraph V} {N ℓ : ℕ}
    [NeZero N] (hℓ3 : 3 ≤ ℓ) (hℓN : ℓ ≤ N) (v : Fin N ↪ V)
    (hcyc : ∀ i : Fin N, G.Adj (v i) (v (i + 1))) (i : Fin N)
    (hchord : G.Adj (v i) (v ⟨(i.val + (ℓ - 1)) % N, Nat.mod_lt _ (by omega)⟩)) :
    cycleGraph ℓ ⊑ G := by
  let g : Fin ℓ → Fin N := fun k ↦ ⟨(i.val + k.val) % N, Nat.mod_lt _ (by omega)⟩
  have hg_inj : Injective g := by
    intro x y hxy
    have hx_lt : x.val < ℓ := x.isLt
    have hy_lt : y.val < ℓ := y.isLt
    rw [Fin.mk.injEq] at hxy
    have h2 : x.val % N = y.val % N := Nat.ModEq.add_left_cancel' i.val hxy
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h2
    exact Fin.ext h2
  refine cycleGraph_isContained_of_fin_embedding_ge_three hℓ3 ⟨v ∘ g, v.injective.comp hg_inj⟩
    fun k ↦ ?_
  have hk_lt : k.val < ℓ := k.isLt
  change G.Adj (v (g k)) (v (g ⟨(k.val + 1) % ℓ, Nat.mod_lt _ (by omega)⟩))
  by_cases hk_last : k.val + 1 = ℓ
  · have hmod0 : (k.val + 1) % ℓ = 0 := by rw [hk_last, Nat.mod_self]
    have hgk : g k = ⟨(i.val + (ℓ - 1)) % N, Nat.mod_lt _ (by omega)⟩ := by
      simp only [g]; congr 2; omega
    have hg0 : g ⟨(k.val + 1) % ℓ, Nat.mod_lt _ (by omega)⟩ = i := by
      ext; simp [g, hmod0, Nat.mod_eq_of_lt i.isLt]
    rw [hgk, hg0]; exact hchord.symm
  · have hmod_succ : (k.val + 1) % ℓ = k.val + 1 := Nat.mod_eq_of_lt (by omega)
    have hstep := hcyc (g k)
    convert hstep using 2
    ext
    change (i.val + (k.val + 1) % ℓ) % N = ((i.val + k.val) % N + (1 : Fin N).val) % N
    rw [hmod_succ, Fin.val_one', Nat.add_mod_mod, Nat.mod_add_mod, Nat.add_assoc]

/-- On an embedded `n`-cycle `v : Fin n ↪ V` in a `C_{n-1}`-free graph (`4 ≤ n`), if `v i` is
adjacent to `v j`, then `v (i + 1)` is not adjacent to `v (j + 2)`. -/
theorem not_adj_succ_add_two_of_free_sub_one {V : Type*} {G : SimpleGraph V} {n : ℕ}
    [NeZero n] (hn : 4 ≤ n) (v : Fin n ↪ V) (hcyc : ∀ i : Fin n, G.Adj (v i) (v (i + 1)))
    (hfree : ¬ (cycleGraph (n - 1) ⊑ G)) (i j : Fin n) (hij : G.Adj (v i) (v j)) :
    ¬ G.Adj (v (i + 1)) (v (j + 2)) := by
  intro hit
  set d := (j - i).val
  have hd_lt : d < n := (j - i).isLt
  have hj_eq : j = ⟨(i.val + d) % n, Nat.mod_lt _ (by omega)⟩ := by
    have hsum : (i + (j - i)).val = j.val := congrArg Fin.val (add_sub_cancel i j)
    rw [Fin.add_def] at hsum
    ext; exact hsum.symm
  have hj2_eq : j + 2 = ⟨(i.val + (d + 2)) % n, Nat.mod_lt _ (by omega)⟩ := by
    rw [hj_eq]; ext
    simp [Fin.add_def, Nat.add_assoc, Nat.mod_eq_of_lt (by omega : 2 < n)]
  have hone_val : (1 : Fin n).val = 1 := Nat.mod_eq_of_lt (by omega : 1 < n)
  by_cases hd0 : d = 0
  · rw [hj_eq, hd0, add_zero] at hij
    have hi : (⟨i.val % n, Nat.mod_lt _ (by omega)⟩ : Fin n) = i := by
      ext; exact Nat.mod_eq_of_lt i.isLt
    exact G.irrefl (hi ▸ hij)
  · by_cases hd1 : d = 1
    · have hchord : G.Adj (v (j + 2))
          (v ⟨((j + 2).val + ((n - 1) - 1)) % n, Nat.mod_lt _ (by omega)⟩) := by
        have htarget : (⟨((j + 2).val + ((n - 1) - 1)) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) =
            i + 1 := by
          rw [hj2_eq, hd1]
          ext; simp only [Fin.add_def, Nat.mod_add_mod, hone_val]
          have : i.val + (1 + 2) + (n - 1 - 1) = i.val + 1 + n := by omega
          rw [this, Nat.add_mod_right]
        rw [htarget]; exact hit.symm
      exact hfree (cycleGraph_isContained_of_chord (by omega) (by omega) v hcyc (j + 2) hchord)
    · by_cases hd2 : d = 2
      · have hchord : G.Adj (v j)
            (v ⟨(j.val + ((n - 1) - 1)) % n, Nat.mod_lt _ (by omega)⟩) := by
          have htarget : (⟨(j.val + ((n - 1) - 1)) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) = i := by
            rw [hj_eq, hd2]
            ext; simp only [Nat.mod_add_mod]
            have : i.val + 2 + (n - 1 - 1) = i.val + n := by omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
          rw [htarget]; exact hij.symm
        exact hfree (cycleGraph_isContained_of_chord (by omega) (by omega) v hcyc j hchord)
      · by_cases hdn2 : d = n - 2
        · have hchord : G.Adj (v i)
              (v ⟨(i.val + ((n - 1) - 1)) % n, Nat.mod_lt _ (by omega)⟩) := by
            rw [hj_eq, hdn2] at hij; exact hij
          exact hfree (cycleGraph_isContained_of_chord (by omega) (by omega) v hcyc i hchord)
        · by_cases hdn1 : d = n - 1
          · have heq1 : j + 2 = i + 1 := by
              rw [hj2_eq, hdn1]
              ext; simp only [Fin.add_def, hone_val]
              have : i.val + (n - 1 + 2) = i.val + 1 + n := by omega
              rw [this, Nat.add_mod_right]
            exact G.irrefl (heq1 ▸ hit)
          · have hd_range : 3 ≤ d ∧ d ≤ n - 3 := by omega
            have ht_lt : d + 2 < n := by omega
            have hij' : G.Adj (v i) (v ⟨(i.val + d) % n, Nat.mod_lt _ (by omega)⟩) :=
              hj_eq ▸ hij
            have hit' : G.Adj (v (i + 1)) (v ⟨(i.val + (d + 2)) % n, Nat.mod_lt _ (by omega)⟩) :=
              hj2_eq ▸ hit
            exact hfree (cycleGraph_isContained_of_two_chords_forward
              (by omega) (by omega) v hcyc i (by omega) hd_lt (by omega) ht_lt hij' hit'
              (.inl ⟨by omega, by omega⟩))

private lemma card_edgeFinset_completeBipartiteGraph_fin (a b : ℕ)
    [Fintype (completeBipartiteGraph (Fin a) (Fin b)).edgeSet] :
    (completeBipartiteGraph (Fin a) (Fin b)).edgeFinset.card = a * b := by
  classical
  let H := completeBipartiteGraph (Fin a) (Fin b)
  have hsum := H.sum_degrees_eq_twice_card_edges
  rw [Fintype.sum_sum_type] at hsum
  have hL : ∀ x : Fin a, H.degree (Sum.inl x) = b := fun x ↦ by
    rw [← H.card_neighborFinset_eq_degree]
    have hset : H.neighborFinset (Sum.inl x) = univ.image Sum.inr := by
      ext y; cases y <;> simp [H, completeBipartiteGraph_adj, mem_neighborFinset]
    rw [hset, card_image_of_injective _ Sum.inr_injective, card_fin]
  have hR : ∀ y : Fin b, H.degree (Sum.inr y) = a := fun y ↦ by
    rw [← H.card_neighborFinset_eq_degree]
    have hset : H.neighborFinset (Sum.inr y) = univ.image Sum.inl := by
      ext x; cases x <;> simp [H, completeBipartiteGraph_adj, mem_neighborFinset]
    rw [hset, card_image_of_injective _ Sum.inl_injective, card_fin]
  simp only [hL, hR, sum_const, card_fin, smul_eq_mul] at hsum
  rw [show (completeBipartiteGraph (Fin a) (Fin b)).edgeFinset =
      @edgeFinset _ (completeBipartiteGraph (Fin a) (Fin b)) ‹_› from rfl]
  have hcard' : (@edgeFinset _ (completeBipartiteGraph (Fin a) (Fin b)) ‹_›).card =
      (@edgeFinset _ H H.fintypeEdgeSet).card :=
    congrArg Finset.card (by ext e; simp only [H, mem_edgeFinset])
  rw [hcard']
  have hcomm : a * b + b * a = 2 * (a * b) := by ring
  omega

/-- If a vertex `x` outside a `k`-cycle `u : Fin k ↪ V` (`3 ≤ k`) is adjacent to both `u i` and
`u (i + ⟨ℓ - 2, _⟩)` (`3 ≤ ℓ ≤ k`), then `x` together with the cycle arc from `i` to
`i + ⟨ℓ - 2, _⟩` forms a copy of `cycleGraph ℓ`. -/
theorem cycleGraph_isContained_of_external_pair {V : Type*} {G : SimpleGraph V}
    {k : ℕ} [NeZero k] (hk : 3 ≤ k) (u : Fin k ↪ V) (hcyc : ∀ i : Fin k, G.Adj (u i) (u (i + 1)))
    (x : V) (hx_out : ∀ i : Fin k, u i ≠ x) {ℓ : ℕ} (hℓ3 : 3 ≤ ℓ) (hℓk : ℓ ≤ k)
    (i : Fin k) (hi : G.Adj x (u i)) (hj : G.Adj x (u (i + ⟨ℓ - 2, by omega⟩))) :
    cycleGraph ℓ ⊑ G := by
  let sf : Fin k := ⟨ℓ - 2, by omega⟩
  let gNat : ℕ → V := fun m ↦
    if m = 0 then x else u ⟨(i.val + (m - 1)) % k, Nat.mod_lt _ (by omega)⟩
  let f : Fin ℓ → V := fun t ↦ gNat t.val
  have hf_inj : Injective f := fun a b hab ↦ by
    have := a.isLt; have := b.isLt
    simp only [f, gNat] at hab
    split_ifs at hab with ha0 hb0 hb0
    · ext; omega
    · exact absurd hab.symm (hx_out _)
    · exact absurd hab (hx_out _)
    · have hu_eq := Fin.mk.inj (u.injective hab)
      have hmod : (a.val - 1) % k = (b.val - 1) % k := Nat.ModEq.add_left_cancel' i.val hu_eq
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hmod
      ext; omega
  refine cycleGraph_isContained_of_fin_embedding_ge_three hℓ3 ⟨f, hf_inj⟩ fun t ↦ ?_
  have ht_lt : t.val < ℓ := t.isLt
  change G.Adj (gNat t.val) (gNat ((t.val + 1) % ℓ))
  by_cases ht_last : t.val + 1 = ℓ
  · rw [ht_last, Nat.mod_self]
    have ht_ne0 : t.val ≠ 0 := by omega
    simp only [gNat, ht_ne0, ↓reduceIte]
    have hidx : (⟨(i.val + (t.val - 1)) % k, Nat.mod_lt _ (by omega)⟩ : Fin k) = i + sf := by
      ext; simp only [Fin.add_def, sf]; congr 2; omega
    rw [hidx]; exact hj.symm
  · rw [Nat.mod_eq_of_lt (by omega)]
    by_cases ht0 : t.val = 0
    · rw [ht0]
      simp only [gNat, ↓reduceIte, zero_add, one_ne_zero, tsub_self, add_zero]
      have hi_mod : (⟨i.val % k, Nat.mod_lt _ (by omega)⟩ : Fin k) = i :=
        Fin.ext (Nat.mod_eq_of_lt i.isLt)
      rw [hi_mod]; exact hi
    · have ht1_ne0 : t.val + 1 ≠ 0 := by omega
      simp only [gNat, ht0, ht1_ne0, ↓reduceIte]
      convert hcyc ⟨(i.val + (t.val - 1)) % k, Nat.mod_lt _ (by omega)⟩ using 2
      ext; simp only [Fin.add_def]
      rw [Fin.val_one', Nat.add_mod_mod, Nat.mod_add_mod]; congr 1; omega

/-- If a vertex `x` outside a `k`-cycle `u : Fin k ↪ V` (`3 ≤ k`) has neighborhood subset
`A ⊆ Fin k` on `u` satisfying `k < 2 * A.card`, then `x` together with `u` forms cycles of every
length `3 ≤ ℓ ≤ k`. -/
theorem cycleGraph_isContained_of_cycle_and_external_deg {V : Type*} {G : SimpleGraph V}
    {k : ℕ} [NeZero k] (hk : 3 ≤ k) (u : Fin k ↪ V) (hcyc : ∀ i : Fin k, G.Adj (u i) (u (i + 1)))
    (x : V) (hx_out : ∀ i : Fin k, u i ≠ x) {A : Finset (Fin k)}
    (hA_adj : ∀ i ∈ A, G.Adj x (u i)) (hA_card : k < 2 * A.card)
    {ℓ : ℕ} (hℓ3 : 3 ≤ ℓ) (hℓk : ℓ ≤ k) :
    cycleGraph ℓ ⊑ G := by
  let sf : Fin k := ⟨ℓ - 2, by omega⟩
  let B : Finset (Fin k) := A.image (· + sf)
  have hB_card : B.card = A.card := card_image_of_injective A fun _ _ hab ↦ add_right_cancel hab
  have hinter : (A ∩ B).Nonempty := card_pos.mp <| by
    have hunion : (A ∪ B).card ≤ k := (card_le_univ _).trans_eq (Fintype.card_fin k)
    have hsum := card_union_add_card_inter A B
    omega
  obtain ⟨j, hjAB⟩ := hinter
  obtain ⟨hjA, i, hiA, rfl⟩ := (mem_inter.mp hjAB).imp_right mem_image.mp
  exact cycleGraph_isContained_of_external_pair hk u hcyc x hx_out hℓ3 hℓk i
    (hA_adj i hiA) (hA_adj (i + sf) hjA)

private lemma cycleGraph_isContained_of_external_gv {V : Type*} {G : SimpleGraph V}
    {k ℓ : ℕ} (hℓ3 : 3 ≤ ℓ) (u : Fin k ↪ V) (x : V)
    (hx_out : ∀ i : Fin k, u i ≠ x) (gv : ℕ → ℕ)
    (hlt : ∀ t, 1 ≤ t → t < ℓ → gv t < k)
    (hinj : ∀ a b, 1 ≤ a → a < ℓ → 1 ≤ b → b < ℓ → gv a = gv b → a = b)
    (h0 : G.Adj x (u ⟨gv 1, hlt 1 (by omega) (by omega)⟩))
    (hlast : G.Adj (u ⟨gv (ℓ - 1), hlt (ℓ - 1) (by omega) (by omega)⟩) x)
    (hstep : ∀ (t : ℕ) (ht1 : 1 ≤ t) (ht_lt : t + 1 < ℓ),
      G.Adj (u ⟨gv t, hlt t ht1 (by omega)⟩)
        (u ⟨gv (t + 1), hlt (t + 1) (by omega) ht_lt⟩)) :
    cycleGraph ℓ ⊑ G := by
  let f : Fin ℓ → V := fun t ↦
    if ht : t.val = 0 then x else u ⟨gv t.val, hlt t.val (by omega) t.isLt⟩
  have hf_inj : Injective f := fun a b hab ↦ by
    dsimp only [f] at hab
    split_ifs at hab with ha0 hb0 hb0
    · ext; omega
    · exact (hx_out _ hab.symm).elim
    · exact (hx_out _ hab).elim
    · ext
      exact hinj a.val b.val (by omega) a.isLt (by omega) b.isLt (Fin.mk.inj (u.injective hab))
  refine cycleGraph_isContained_of_fin_embedding_ge_three hℓ3 ⟨f, hf_inj⟩ fun t ↦ ?_
  have ht_lt := t.isLt
  let t1 : Fin ℓ := ⟨(t.val + 1) % ℓ, Nat.mod_lt _ (by omega)⟩
  change G.Adj (f t) (f t1)
  by_cases ht_last : t.val + 1 = ℓ
  · have ht1_val : t1.val = 0 := by dsimp only [t1]; rw [ht_last, Nat.mod_self]
    have ht_ne0 : t.val ≠ 0 := by omega
    have hft : f t = u ⟨gv (ℓ - 1), hlt (ℓ - 1) (by omega) (by omega)⟩ := by
      simp only [f, ht_ne0, ↓reduceDIte]; exact congrArg u (Fin.ext (congrArg gv (by omega)))
    rw [hft, show f t1 = x by simp only [f, ht1_val, ↓reduceDIte]]; exact hlast
  · have ht1_val : t1.val = t.val + 1 := Nat.mod_eq_of_lt (by omega)
    have ht1_ne0 : t1.val ≠ 0 := by omega
    by_cases ht0 : t.val = 0
    · have hft1 : f t1 = u ⟨gv 1, hlt 1 (by omega) (by omega)⟩ := by
        simp only [f, ht1_ne0, ↓reduceDIte]; exact congrArg u (Fin.ext (congrArg gv (by omega)))
      rw [show f t = x by simp only [f, ht0, ↓reduceDIte], hft1]; exact h0
    · have hft1 : f t1 = u ⟨gv (t.val + 1), hlt (t.val + 1) (by omega) (by omega)⟩ := by
        simp only [f, ht1_ne0, ↓reduceDIte]; exact congrArg u (Fin.ext (congrArg gv ht1_val))
      rw [show f t = u ⟨gv t.val, hlt t.val (by omega) ht_lt⟩ by simp only [f, ht0, ↓reduceDIte],
        hft1]
      exact hstep t.val (by omega) (by omega)

private lemma adj_fin_cycle_nat {V : Type*} {G : SimpleGraph V} {k : ℕ} [NeZero k] (hk : 3 ≤ k)
    (u : Fin k ↪ V) (hcyc : ∀ i : Fin k, G.Adj (u i) (u (i + 1))) {a : ℕ} (ha : a + 1 < k) :
    G.Adj (u ⟨a, by omega⟩) (u ⟨a + 1, ha⟩) := by
  have hone : (1 : Fin k).val = 1 := by rw [Fin.val_one', Nat.mod_eq_of_lt (by omega)]
  convert hcyc ⟨a, by omega⟩ using 2; ext; rw [Fin.val_add, hone, Nat.mod_eq_of_lt ha]

private lemma adj_fin_cycle_wrap {V : Type*} {G : SimpleGraph V} {k : ℕ} [NeZero k] (hk : 3 ≤ k)
    (u : Fin k ↪ V) (hcyc : ∀ i : Fin k, G.Adj (u i) (u (i + 1))) :
    G.Adj (u ⟨k - 1, by omega⟩) (u ⟨0, by omega⟩) := by
  have hone : (1 : Fin k).val = 1 := by rw [Fin.val_one', Nat.mod_eq_of_lt (by omega)]
  convert hcyc ⟨k - 1, by omega⟩ using 2
  ext; rw [Fin.val_add, hone, show k - 1 + 1 = k by omega, Nat.mod_self]

private lemma cycleGraph_isContained_of_routeA {V : Type*} {G : SimpleGraph V} {m ℓ k : ℕ}
    [NeZero (2 * m)] (hm : 3 ≤ m) (hℓ4 : 4 ≤ ℓ) (hk2 : 2 ≤ k) (hk_le : k + ℓ ≤ 2 * m + 2)
    (u : Fin (2 * m) ↪ V) (hcyc : ∀ i : Fin (2 * m), G.Adj (u i) (u (i + 1)))
    (x : V) (hx_out : ∀ i : Fin (2 * m), u i ≠ x) (hx_last : G.Adj x (u ⟨2 * m - 1, by omega⟩))
    (hu0 : G.Adj (u ⟨0, by omega⟩) (u ⟨k, by omega⟩))
    (hx_end : G.Adj x (u ⟨k + ℓ - 4, by omega⟩)) : cycleGraph ℓ ⊑ G := by
  let gv : ℕ → ℕ := fun t ↦ if t = 1 then 2 * m - 1 else if t = 2 then 0 else k + t - 3
  refine cycleGraph_isContained_of_external_gv (by omega) u x hx_out gv
    (fun t _ _ ↦ by dsimp only [gv]; split_ifs <;> omega)
    (fun a b _ _ _ _ h ↦ by dsimp only [gv] at h; split_ifs at h <;> omega)
    hx_last ?_ fun t ht1 ht_lt ↦ ?_
  · convert hx_end.symm using 2; ext; dsimp only [gv]; split_ifs <;> omega
  · by_cases ht_eq1 : t = 1
    · convert adj_fin_cycle_wrap (by omega) u hcyc using 2 <;>
        (ext; dsimp only [gv]; split_ifs <;> omega)
    · by_cases ht_eq2 : t = 2
      · convert hu0 using 2 <;> (ext; dsimp only [gv]; split_ifs <;> omega)
      · convert adj_fin_cycle_nat (by omega) u hcyc (a := k + t - 3) (by omega) using 2 <;>
          (ext; dsimp only [gv]; split_ifs <;> omega)

private lemma cycleGraph_isContained_of_routeC {V : Type*} {G : SimpleGraph V} {m ℓ k : ℕ}
    [NeZero (2 * m)] (hm : 3 ≤ m) (hℓ4 : 4 ≤ ℓ) (hℓ_le : ℓ ≤ 2 * m - 1)
    (hk_ge : 2 * m + 3 - ℓ ≤ k) (hk_lt : k < 2 * m)
    (u : Fin (2 * m) ↪ V) (hcyc : ∀ i : Fin (2 * m), G.Adj (u i) (u (i + 1)))
    (x : V) (hx_out : ∀ i : Fin (2 * m), u i ≠ x) (hx_last : G.Adj x (u ⟨2 * m - 1, by omega⟩))
    (hu0 : G.Adj (u ⟨0, by omega⟩) (u ⟨k, hk_lt⟩))
    (hx_end : G.Adj x (u ⟨k + ℓ - 2 - 2 * m, by omega⟩)) : cycleGraph ℓ ⊑ G := by
  set a := k + ℓ - 2 - 2 * m
  let gv : ℕ → ℕ := fun t ↦ if t ≤ a + 1 then a + 1 - t else k + t - (a + 2)
  refine cycleGraph_isContained_of_external_gv (by omega) u x hx_out gv
    (fun t _ _ ↦ by dsimp only [gv]; split_ifs <;> omega)
    (fun p q _ _ _ _ h ↦ by dsimp only [gv] at h; split_ifs at h <;> omega)
    ?_ ?_ fun t ht1 ht_lt ↦ ?_
  · convert hx_end using 2; ext; dsimp only [gv]; split_ifs <;> omega
  · convert hx_last.symm using 2; ext; dsimp only [gv]; split_ifs <;> omega
  · by_cases hta_lt : t < a + 1
    · convert (adj_fin_cycle_nat (by omega) u hcyc (a := a - t) (by omega)).symm using 2 <;>
        (ext; dsimp only [gv]; split_ifs <;> omega)
    · by_cases hta_eq : t = a + 1
      · convert hu0 using 2 <;> (ext; dsimp only [gv]; split_ifs <;> omega)
      · convert adj_fin_cycle_nat (by omega) u hcyc (a := k + t - (a + 2)) (by omega) using 2 <;>
          (ext; dsimp only [gv]; split_ifs <;> omega)

private lemma cycleGraph_isContained_of_routeB {V : Type*} {G : SimpleGraph V} {m ℓ : ℕ}
    [NeZero (2 * m)] (hm : 3 ≤ m) (hℓ5 : 5 ≤ ℓ) (hℓ_le : ℓ ≤ 2 * m - 1)
    (u : Fin (2 * m) ↪ V) (hcyc : ∀ i : Fin (2 * m), G.Adj (u i) (u (i + 1)))
    (x : V) (hx_out : ∀ i : Fin (2 * m), u i ≠ x) (hx_last : G.Adj x (u ⟨2 * m - 1, by omega⟩))
    (hu0 : G.Adj (u ⟨0, by omega⟩) (u ⟨2 * m - 2, by omega⟩))
    (hx_end : G.Adj x (u ⟨2 * m + 2 - ℓ, by omega⟩)) : cycleGraph ℓ ⊑ G := by
  let gv : ℕ → ℕ := fun t ↦ if t = 1 then 2 * m - 1 else if t = 2 then 0 else 2 * m + 1 - t
  refine cycleGraph_isContained_of_external_gv (by omega) u x hx_out gv
    (fun t _ _ ↦ by dsimp only [gv]; split_ifs <;> omega)
    (fun p q _ _ _ _ h ↦ by dsimp only [gv] at h; split_ifs at h <;> omega)
    hx_last ?_ fun t ht1 ht_lt ↦ ?_
  · convert hx_end.symm using 2; ext; dsimp only [gv]; split_ifs <;> omega
  · by_cases ht1_eq : t = 1
    · convert adj_fin_cycle_wrap (by omega) u hcyc using 2 <;>
        (ext; dsimp only [gv]; split_ifs <;> omega)
    · by_cases ht2_eq : t = 2
      · convert hu0 using 2 <;> (ext; dsimp only [gv]; split_ifs <;> omega)
      · convert (adj_fin_cycle_nat (by omega) u hcyc (a := 2 * m - t) (by omega)).symm using 2 <;>
          (ext; dsimp only [gv]; split_ifs <;> omega)

private lemma cycleGraph_isContained_of_alternating_odd_chord {V : Type*} {G : SimpleGraph V}
    {m r d : ℕ} [NeZero (2 * m)] (hm : 3 ≤ m) (hr2 : 2 ≤ r) (hr_lt : r < m)
    (hd1 : 1 ≤ d) (hd_lt : d < m)
    (u : Fin (2 * m) ↪ V) (hcyc : ∀ i : Fin (2 * m), G.Adj (u i) (u (i + 1)))
    (x : V) (hx_out : ∀ i : Fin (2 * m), u i ≠ x)
    (heven : ∀ j : Fin (2 * m), Even j.val → G.Adj x (u j))
    (hchord : G.Adj (u ⟨1, by omega⟩) (u ⟨2 * d + 1, by omega⟩)) :
    cycleGraph (2 * r + 1) ⊑ G := by
  obtain ⟨a, ha_def⟩ : ∃ a, a = min d (r - 1) := ⟨_, rfl⟩
  set b := r + d - a
  have ha_ge : 1 ≤ a := ha_def ▸ le_min hd1 (by omega)
  have ha_le : a ≤ d := ha_def ▸ Nat.min_le_left _ _
  have ha_r : a ≤ r - 1 := ha_def ▸ Nat.min_le_right _ _
  have ha_ch : a = d ∨ a = r - 1 := ha_def ▸ min_choice d (r - 1)
  have hb_le : b ≤ m := by rcases ha_ch with rfl | rfl <;> omega
  let gv : ℕ → ℕ := fun t ↦
    if t ≤ 2 * a then 2 * a + 1 - t
    else if 2 * d + (t - 2 * a) = 2 * m then 0 else 2 * d + (t - 2 * a)
  refine cycleGraph_isContained_of_external_gv (by omega) u x hx_out gv
    (fun t _ _ ↦ by dsimp only [gv]; split_ifs <;> omega)
    (fun p q _ _ _ _ h ↦ by dsimp only [gv] at h; split_ifs at h <;> omega)
    ?_ ?_ fun t ht1 ht_lt ↦ ?_
  · have h2a : gv 1 = 2 * a := by dsimp only [gv]; split_ifs <;> omega
    convert heven ⟨2 * a, by omega⟩ ⟨a, two_mul a⟩ using 2; ext; exact h2a
  · by_cases hbm : b = m
    · have hgv_end : gv (2 * r + 1 - 1) = 0 := by dsimp only [gv]; split_ifs <;> omega
      convert (heven ⟨0, by omega⟩ ⟨0, rfl⟩).symm using 2; ext; exact hgv_end
    · have hgv_end : gv (2 * r + 1 - 1) = 2 * b := by dsimp only [gv]; split_ifs <;> omega
      convert (heven ⟨2 * b, by omega⟩ ⟨b, two_mul b⟩).symm using 2; ext; exact hgv_end
  · by_cases hta_lt : t < 2 * a
    · convert (adj_fin_cycle_nat (by omega) u hcyc (a := 2 * a - t) (by omega)).symm using 2 <;>
        (ext; dsimp only [gv]; split_ifs <;> omega)
    · by_cases hta_eq : t = 2 * a
      · convert hchord using 2 <;> (ext; dsimp only [gv]; split_ifs <;> omega)
      · by_cases hwrap : 2 * d + (t + 1 - 2 * a) = 2 * m
        · convert adj_fin_cycle_wrap (by omega) u hcyc using 2 <;>
            (ext; dsimp only [gv]; split_ifs <;> omega)
        · convert adj_fin_cycle_nat (by omega) u hcyc (a := 2 * d + (t - 2 * a))
            (by omega) using 2 <;> (ext; dsimp only [gv]; split_ifs <;> omega)

private lemma five_le_and_prev_notMem_of_boundary {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {m ℓ : ℕ} [NeZero (2 * m)] (hm : 3 ≤ m)
    (hcard : Fintype.card V = 2 * m + 1) (hdeg : ∀ y : V, m ≤ G.degree y)
    (hℓ4 : 4 ≤ ℓ) (hℓ_le : ℓ ≤ 2 * m - 1) (hfree : ¬ (cycleGraph ℓ ⊑ G))
    (w : Fin (2 * m) ↪ V) (hwcyc : ∀ i : Fin (2 * m), G.Adj (w i) (w (i + 1)))
    (x : V) (hx_out : ∀ i : Fin (2 * m), w i ≠ x)
    (hAw_card : (univ.filter fun i : Fin (2 * m) ↦ G.Adj x (w i)).card = m)
    (hlastA : (⟨2 * m - 1, by omega⟩ : Fin (2 * m)) ∈
      univ.filter fun i : Fin (2 * m) ↦ G.Adj x (w i))
    (h0_notA : (0 : Fin (2 * m)) ∉ univ.filter fun i : Fin (2 * m) ↦ G.Adj x (w i)) :
    5 ≤ ℓ ∧ (⟨2 * m - 2, by omega⟩ : Fin (2 * m)) ∉
      univ.filter fun i : Fin (2 * m) ↦ G.Adj x (w i) := by
  classical
  set s := ℓ - 2
  let sf : Fin (2 * m) := ⟨s, by omega⟩
  let Aw : Finset (Fin (2 * m)) := univ.filter fun i ↦ G.Adj x (w i)
  let Bw : Finset (Fin (2 * m)) := univ \ Aw
  have hBw_card : Bw.card = m := by
    rw [card_sdiff_of_subset (subset_univ _), card_fin, hAw_card]; omega
  have hshift_sub : Aw.map ⟨(· + sf), fun _ _ h ↦ add_right_cancel h⟩ ⊆ Bw := fun j hj ↦ by
    obtain ⟨i, hi, rfl⟩ := mem_map.mp hj
    exact mem_sdiff.mpr ⟨mem_univ _, fun hjs ↦ hfree (cycleGraph_isContained_of_external_pair
      (by omega) w hwcyc x hx_out (by omega) (by omega) i
      (mem_filter.mp hi).2 (mem_filter.mp hjs).2)⟩
  have hshift_eq : Aw.map ⟨(· + sf), fun _ _ h ↦ add_right_cancel h⟩ = Bw :=
    eq_of_subset_of_card_le hshift_sub (by rw [card_map, hAw_card, hBw_card])
  have hmem_Bw_iff : ∀ j : Fin (2 * m), j + sf ∈ Bw ↔ j ∈ Aw := fun j ↦ by
    rw [← hshift_eq]
    exact ⟨fun h ↦ by obtain ⟨a, ha, ha_eq⟩ := mem_map.mp h; exact add_right_cancel ha_eq ▸ ha,
      fun hj ↦ mem_map.mpr ⟨j, hj, rfl⟩⟩
  have hmem_Aw_iff : ∀ j : Fin (2 * m), j + sf ∈ Aw ↔ j ∈ Bw := fun j ↦ by
    simpa only [Bw, mem_sdiff, mem_univ, true_and, not_not] using (hmem_Bw_iff j).not
  have h0B : (0 : Fin (2 * m)) ∈ Bw := mem_sdiff.mpr ⟨mem_univ _, h0_notA⟩
  have h0_eq : (⟨0, by omega⟩ : Fin (2 * m)) = 0 := Fin.ext (by rw [Fin.val_zero])
  have hms_A : (⟨2 * m - s, by omega⟩ : Fin (2 * m)) ∈ Aw := by
    refine (hmem_Bw_iff _).mp ?_
    suffices (⟨2 * m - s, by omega⟩ : Fin (2 * m)) + sf = 0 by rw [this]; exact h0B
    ext; rw [Fin.val_add, Fin.val_zero]; dsimp only [sf]
    rw [show 2 * m - s + s = 2 * m by omega, Nat.mod_self]
  have hb_ne_ms : ∀ b ∈ Bw, b.val ≠ 2 * m - s := fun b hb heq ↦
    (mem_sdiff.mp hb).2 ((Fin.ext heq : b = ⟨2 * m - s, by omega⟩) ▸ hms_A)
  let N0 : Finset (Fin (2 * m)) := univ.filter fun k ↦ G.Adj (w 0) (w k)
  have hN0_ge : m ≤ N0.card := by
    have huniv : univ = insert x (univ.map w) := by
      symm; apply eq_of_subset_of_card_le (subset_univ _)
      rw [card_insert_of_notMem (fun h ↦ by obtain ⟨i, _, hi⟩ := mem_map.mp h; exact hx_out i hi),
        card_map, card_fin, card_univ, hcard]
    have hsub : G.neighborFinset (w 0) ⊆ N0.map w := fun y hy ↦ by
      have hadj := (mem_neighborFinset G (w 0) y).mp hy
      have hy_ne : y ≠ x := fun hyx ↦ h0_notA (mem_filter.mpr ⟨mem_univ _, hyx ▸ hadj.symm⟩)
      obtain ⟨k, _, rfl⟩ := mem_map.mp ((mem_insert.mp (huniv ▸ mem_univ y)).resolve_left hy_ne)
      exact mem_map.mpr ⟨k, mem_filter.mpr ⟨mem_univ _, hadj⟩, rfl⟩
    have hle := card_le_card hsub
    rw [card_neighborFinset_eq_degree, card_map] at hle; linarith [hdeg (w 0)]
  let ψv : ℕ → ℕ := fun y ↦
    if y ≤ 2 * m - s - 2 then y + 2 else if y = 2 * m - s - 1 then 0 else y
  let ψ : Fin (2 * m) → Fin (2 * m) := fun b ↦
    ⟨ψv b.val, by have := b.isLt; dsimp only [ψv]; split_ifs <;> omega⟩
  let F0 : Finset (Fin (2 * m)) := Bw.image ψ
  have hF0_card : F0.card = m := by
    rw [card_image_of_injOn fun a ha b hb hab ↦ by
      have := a.isLt; have := b.isLt; have := hb_ne_ms a ha; have := hb_ne_ms b hb
      have h := Fin.mk.inj hab; dsimp only [ψv] at h; split_ifs at h <;> (ext; omega), hBw_card]
  have hdisj : Disjoint N0 F0 := Finset.disjoint_right.mpr fun q hq hqN ↦ by
    obtain ⟨b, hb, rfl⟩ := mem_image.mp hq
    have hadj0 := (mem_filter.mp hqN).2
    have hb_lt := b.isLt; have hb_ne := hb_ne_ms b hb
    by_cases hb1 : b.val ≤ 2 * m - s - 2
    · have hψ : ψ b = ⟨b.val + 2, by omega⟩ := by ext; dsimp only [ψ, ψv]; split_ifs; omega
      have hmem : (⟨(b.val + 2) + ℓ - 4, by omega⟩ : Fin (2 * m)) ∈ Aw := by
        suffices b + sf = ⟨(b.val + 2) + ℓ - 4, by omega⟩ by
          rw [← this]; exact (hmem_Aw_iff b).mpr hb
        ext; rw [Fin.val_add]; dsimp only [sf]; rw [Nat.mod_eq_of_lt (by omega)]; omega
      exact hfree (cycleGraph_isContained_of_routeA hm hℓ4 (k := b.val + 2) (by omega) (by omega)
        w hwcyc x hx_out (mem_filter.mp hlastA).2 (by rwa [h0_eq, ← hψ]) (mem_filter.mp hmem).2)
    · by_cases hb2 : b.val = 2 * m - s - 1
      · have hψ : ψ b = 0 := by ext; dsimp only [ψ, ψv]; rw [Fin.val_zero]; split_ifs; omega
        rw [hψ] at hadj0; exact G.irrefl hadj0
      · have hψ : ψ b = b := by ext; dsimp only [ψ, ψv]; split_ifs; omega
        have hmem : (⟨b.val + ℓ - 2 - 2 * m, by omega⟩ : Fin (2 * m)) ∈ Aw := by
          suffices b + sf = ⟨b.val + ℓ - 2 - 2 * m, by omega⟩ by
            rw [← this]; exact (hmem_Aw_iff b).mpr hb
          ext; rw [Fin.val_add]; dsimp only [sf]
          rw [show b.val + s = (b.val + ℓ - 2 - 2 * m) + 2 * m by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt (by omega)]
        exact hfree (cycleGraph_isContained_of_routeC hm hℓ4 hℓ_le (k := b.val) (by omega) b.isLt
          w hwcyc x hx_out (mem_filter.mp hlastA).2 (by rwa [h0_eq, ← hψ]) (mem_filter.mp hmem).2)
  have hN0_eq : N0 = univ \ F0 := eq_of_subset_of_card_le
    (fun q hq ↦ mem_sdiff.mpr ⟨mem_univ q, Finset.disjoint_left.mp hdisj hq⟩)
    (by rw [card_sdiff_of_subset (subset_univ _), card_fin, hF0_card]; omega)
  have hnotN0_memF0 : ∀ q : Fin (2 * m), ¬ G.Adj (w 0) (w q) → q ∈ F0 := fun q hna ↦ by
    by_contra hqF
    have hqN : q ∈ N0 := by rw [hN0_eq]; exact mem_sdiff.mpr ⟨mem_univ q, hqF⟩
    exact hna (mem_filter.mp hqN).2
  have hℓ5 : 5 ≤ ℓ := by
    by_contra hlt5
    have hℓ_eq4 : ℓ = 4 := by omega
    have hs_eq2 : s = 2 := by omega
    by_cases hm3 : m = 3
    · have h2A : (⟨2, by omega⟩ : Fin (2 * m)) ∈ Aw := by
        suffices (0 : Fin (2 * m)) + sf = ⟨2, by omega⟩ by
          rw [← this]; exact (hmem_Aw_iff 0).mpr h0B
        ext; rw [Fin.val_add, Fin.val_zero]; dsimp only [sf]
        rw [zero_add, hs_eq2, Nat.mod_eq_of_lt (by omega)]
      have h4B : (⟨4, by omega⟩ : Fin (2 * m)) ∈ Bw := by
        suffices (⟨2, by omega⟩ : Fin (2 * m)) + sf = ⟨4, by omega⟩ by
          rw [← this]; exact (hmem_Bw_iff _).mpr h2A
        ext; rw [Fin.val_add]; dsimp only [sf]; rw [hs_eq2, Nat.mod_eq_of_lt (by omega)]
      have h0A : (0 : Fin (2 * m)) ∈ Aw := by
        suffices (⟨4, by omega⟩ : Fin (2 * m)) + sf = 0 by
          rw [← this]; exact (hmem_Aw_iff _).mpr h4B
        ext; rw [Fin.val_add, Fin.val_zero]; dsimp only [sf]
        rw [hs_eq2, show 4 + 2 = 2 * m by omega, Nat.mod_self]
      exact h0_notA h0A
    · let q : Fin (2 * m) := ⟨2 * m - 3, by omega⟩
      have hq_notN0 : ¬ G.Adj (w 0) (w q) := fun hadj ↦ hfree <| by
        rw [hℓ_eq4]
        refine cycleGraph_isContained_of_chord (by omega) (by omega) w hwcyc q ?_
        convert hadj.symm using 2; ext; dsimp only [q]
        rw [Fin.val_zero, show 2 * m - 3 + (4 - 1) = 2 * m by omega, Nat.mod_self]
      obtain ⟨b, hbB, hbψ⟩ := mem_image.mp (hnotN0_memF0 q hq_notN0)
      have hb_val : b.val = 2 * m - 5 := by
        have := b.isLt; have h := Fin.mk.inj hbψ; dsimp only [ψv, q] at h; split_ifs at h <;> omega
      have hqA : q ∈ Aw := by
        suffices b + sf = q by rw [← this]; exact (hmem_Aw_iff b).mpr hbB
        ext; rw [Fin.val_add]; dsimp only [q, sf]; rw [hb_val, hs_eq2, Nat.mod_eq_of_lt (by omega)]
        omega
      have hlastB : (⟨2 * m - 1, by omega⟩ : Fin (2 * m)) ∈ Bw := by
        suffices q + sf = ⟨2 * m - 1, by omega⟩ by rw [← this]; exact (hmem_Bw_iff q).mpr hqA
        ext; rw [Fin.val_add]; dsimp only [q, sf]; rw [hs_eq2, Nat.mod_eq_of_lt (by omega)]; omega
      exact (mem_sdiff.mp hlastB).2 hlastA
  refine ⟨hℓ5, fun hprevA ↦ ?_⟩
  let q : Fin (2 * m) := ⟨2 * m - 2, by omega⟩
  have hq_notN0 : ¬ G.Adj (w 0) (w q) := fun hadj ↦ hfree <| by
    have hmem : (⟨2 * m + 2 - ℓ, by omega⟩ : Fin (2 * m)) ∈ Aw := by
      suffices (⟨2 * m + 2 - ℓ, by omega⟩ : Fin (2 * m)) = ⟨2 * m - s, by omega⟩ by
        rw [this]; exact hms_A
      ext; dsimp only; omega
    exact cycleGraph_isContained_of_routeB hm hℓ5 hℓ_le w hwcyc x hx_out
      (mem_filter.mp hlastA).2 (by rwa [h0_eq]) (mem_filter.mp hmem).2
  obtain ⟨b, hbB, hbψ⟩ := mem_image.mp (hnotN0_memF0 q hq_notN0)
  have hbq : b = q := by
    have := b.isLt; have := Fin.mk.inj hbψ
    dsimp only [ψv, q] at this; split_ifs at this <;> (ext; dsimp only [q]; omega)
  exact (mem_sdiff.mp (hbq ▸ hbB)).2 hprevA

/-- Given a `2 * m`-cycle `u` (`3 ≤ m`) and an external vertex `x` on a graph `G` of order
`2 * m + 1` with minimum degree at least `m` and no independent set of size `m + 1`, `G` contains
`cycleGraph ℓ` for every `4 ≤ ℓ ≤ 2 * m - 1`. -/
theorem cycleGraph_isContained_of_two_mul_cycle_and_external_half {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {m : ℕ} [NeZero (2 * m)] (hm : 3 ≤ m)
    (hcard : Fintype.card V = 2 * m + 1) (hdeg : ∀ y : V, m ≤ G.degree y)
    (hno_indep : ¬ ∃ I : Finset V, I.card = m + 1 ∧ G.IsIndepSet (I : Set V))
    (u : Fin (2 * m) ↪ V) (hucyc : ∀ i : Fin (2 * m), G.Adj (u i) (u (i + 1)))
    (x : V) (hx_out : ∀ i : Fin (2 * m), u i ≠ x)
    {ℓ : ℕ} (hℓ4 : 4 ≤ ℓ) (hℓ_le : ℓ ≤ 2 * m - 1) : cycleGraph ℓ ⊑ G := by
  classical
  have hone : (1 : Fin (2 * m)).val = 1 := by rw [Fin.val_one', Nat.mod_eq_of_lt (by omega)]
  have huniv : univ = insert x (univ.map u) := by
    symm; apply eq_of_subset_of_card_le (subset_univ _)
    rw [card_insert_of_notMem (fun h ↦ by obtain ⟨i, _, hi⟩ := mem_map.mp h; exact hx_out i hi),
      card_map, card_fin, card_univ, hcard]
  let A : Finset (Fin (2 * m)) := univ.filter fun i ↦ G.Adj x (u i)
  have hA_ge : m ≤ A.card := by
    have hsub : G.neighborFinset x ⊆ A.map u := fun y hy ↦ by
      have hadj := (mem_neighborFinset G x y).mp hy
      obtain ⟨i, _, rfl⟩ := mem_map.mp
        ((mem_insert.mp (huniv ▸ mem_univ y)).resolve_left hadj.ne.symm)
      exact mem_map.mpr ⟨i, mem_filter.mpr ⟨mem_univ _, hadj⟩, rfl⟩
    have hle := card_le_card hsub
    rw [card_neighborFinset_eq_degree, card_map] at hle; linarith [hdeg x]
  by_cases hA_gt : m < A.card
  · exact cycleGraph_isContained_of_cycle_and_external_deg (A := A) (by omega) u hucyc x hx_out
      (fun i hi ↦ (mem_filter.mp hi).2) (by omega) (by omega) (by omega)
  have hA_card : A.card = m := by omega
  by_contra hfree
  let rot : Fin (2 * m) → Fin (2 * m) ↪ V := fun sh ↦
    ⟨fun t ↦ u (sh + t), fun _ _ h ↦ add_left_cancel (u.injective h)⟩
  have hrot_app : ∀ (sh t : Fin (2 * m)), rot sh t = u (sh + t) := fun _ _ ↦ rfl
  have hrot_cyc : ∀ (sh i : Fin (2 * m)), G.Adj (rot sh i) (rot sh (i + 1)) := fun sh i ↦ by
    rw [hrot_app, hrot_app, ← add_assoc]; exact hucyc (sh + i)
  have hrot_card : ∀ sh : Fin (2 * m),
      (univ.filter fun t : Fin (2 * m) ↦ G.Adj x (rot sh t)).card = m := fun sh ↦ by
    suffices (univ.filter fun t : Fin (2 * m) ↦ G.Adj x (rot sh t)).card = A.card from
      this.trans hA_card
    exact card_bij (fun t _ ↦ sh + t)
      (fun t ht ↦ mem_filter.mpr ⟨mem_univ _, by
        have h := (mem_filter.mp ht).2; rwa [hrot_app] at h⟩)
      (fun _ _ _ _ h ↦ add_left_cancel h) fun j hj ↦
      ⟨j - sh, mem_filter.mpr ⟨mem_univ _, by
        rw [hrot_app, add_sub_cancel]; exact (mem_filter.mp hj).2⟩, add_sub_cancel sh j⟩
  have hm1_add : (⟨2 * m - 1, by omega⟩ : Fin (2 * m)) + 1 = 0 := by
    ext; rw [Fin.val_add, hone, Fin.val_zero]; dsimp only
    rw [show 2 * m - 1 + 1 = 2 * m by omega, Nat.mod_self]
  have hm2_add : (⟨2 * m - 2, by omega⟩ : Fin (2 * m)) + 1 = ⟨2 * m - 1, by omega⟩ := by
    ext; rw [Fin.val_add, hone]; dsimp only
    rw [show 2 * m - 2 + 1 = 2 * m - 1 by omega, Nat.mod_eq_of_lt (by omega)]
  have hbnd : ∀ i ∈ A, i + 1 ∉ A → 5 ≤ ℓ ∧ i - 1 ∉ A := fun i hi hi1 ↦ by
    have hlast_eq : (i + 1) + ⟨2 * m - 1, by omega⟩ = i :=
      add_right_cancel (b := 1) (by rw [add_assoc, hm1_add, add_zero])
    have hprev_eq : (i + 1) + ⟨2 * m - 2, by omega⟩ = i - 1 :=
      add_right_cancel (b := 1) (by rw [add_assoc, hm2_add, hlast_eq, sub_add_cancel])
    obtain ⟨h5, hnprev⟩ := five_le_and_prev_notMem_of_boundary hm hcard hdeg hℓ4 hℓ_le hfree
      (rot (i + 1)) (hrot_cyc (i + 1)) x (fun _ ↦ hx_out _) (hrot_card (i + 1))
      (mem_filter.mpr ⟨mem_univ _, by rw [hrot_app, hlast_eq]; exact (mem_filter.mp hi).2⟩)
      (fun h0 ↦ hi1 (mem_filter.mpr ⟨mem_univ _, by
        have h := (mem_filter.mp h0).2; rwa [hrot_app, add_zero] at h⟩))
    exact ⟨h5, fun hiprev ↦ hnprev (mem_filter.mpr ⟨mem_univ _, by
      rw [hrot_app, hprev_eq]; exact (mem_filter.mp hiprev).2⟩)⟩
  obtain ⟨a0, ha0⟩ := card_pos.mp (by omega : 0 < A.card)
  obtain ⟨b0, hb0⟩ := card_pos.mp
    (by rw [card_sdiff_of_subset (subset_univ A), card_fin, hA_card]; omega : 0 < (univ \ A).card)
  have hex_notA : ∀ j : Fin (2 * m), ∃ c : ℕ, j + ⟨c % (2 * m), Nat.mod_lt _ (by omega)⟩ ∉ A :=
    fun j ↦ ⟨(b0 - j).val, by
      have heq : j + ⟨(b0 - j).val % (2 * m), Nat.mod_lt _ (by omega)⟩ = b0 := by
        rw [show (⟨(b0 - j).val % (2 * m), Nat.mod_lt _ (by omega)⟩ : Fin (2 * m)) = b0 - j from
          Fin.ext (Nat.mod_eq_of_lt (b0 - j).isLt), add_sub_cancel]
      rw [heq]; exact (mem_sdiff.mp hb0).2⟩
  have hno_adj_A : ∀ j ∈ A, j + 1 ∉ A := fun j hj hj1 ↦ by
    let c := Nat.find (hex_notA j)
    have hc_spec : j + ⟨c % (2 * m), Nat.mod_lt _ (by omega)⟩ ∉ A := Nat.find_spec (hex_notA j)
    have hc_ne0 : c ≠ 0 := fun hc0 ↦ hc_spec (by simpa [hc0] using hj)
    have hc_ne1 : c ≠ 1 := fun hc1 ↦ hc_spec (by
      have h1 : (⟨1 % (2 * m), Nat.mod_lt _ (by omega)⟩ : Fin (2 * m)) = 1 :=
        Fin.ext (by rw [Fin.val_one'])
      simpa [hc1, h1] using hj1)
    have hc2 : 2 ≤ c := by omega
    have hc1_mem : j + ⟨(c - 1) % (2 * m), Nat.mod_lt _ (by omega)⟩ ∈ A :=
      of_not_not (Nat.find_min (hex_notA j) (by omega))
    have hc2_mem : j + ⟨(c - 2) % (2 * m), Nat.mod_lt _ (by omega)⟩ ∈ A :=
      of_not_not (Nat.find_min (hex_notA j) (by omega))
    have hstep1 : (j + ⟨(c - 1) % (2 * m), Nat.mod_lt _ (by omega)⟩) + 1 =
        j + ⟨c % (2 * m), Nat.mod_lt _ (by omega)⟩ := by
      rw [add_assoc]; apply congrArg (j + ·); ext
      rw [Fin.val_add, hone, Nat.mod_add_mod, show c - 1 + 1 = c by omega]
    have hstep2 : (j + ⟨(c - 1) % (2 * m), Nat.mod_lt _ (by omega)⟩) - 1 =
        j + ⟨(c - 2) % (2 * m), Nat.mod_lt _ (by omega)⟩ := add_right_cancel (b := 1) <| by
      rw [sub_add_cancel, add_assoc]; apply congrArg (j + ·); ext
      rw [Fin.val_add, hone, Nat.mod_add_mod, show c - 2 + 1 = c - 1 by omega]
    exact (hbnd _ hc1_mem (hstep1 ▸ hc_spec)).2 (hstep2 ▸ hc2_mem)
  have hℓ5 : 5 ≤ ℓ := (hbnd a0 ha0 (hno_adj_A a0 ha0)).1
  have hA_map : A.map ⟨(· + 1), fun _ _ h ↦ add_right_cancel h⟩ = univ \ A :=
    eq_of_subset_of_card_le (fun t ht ↦ by
      obtain ⟨j, hj, rfl⟩ := mem_map.mp ht
      exact mem_sdiff.mpr ⟨mem_univ _, hno_adj_A j hj⟩)
      (by rw [card_map, card_sdiff_of_subset (subset_univ _), card_fin, hA_card]; omega)
  have hsucc_iff : ∀ j : Fin (2 * m), j + 1 ∈ A ↔ j ∉ A := fun j ↦ by
    have hiff := Finset.ext_iff.mp hA_map (j + 1)
    simp only [mem_map, mem_sdiff, mem_univ, true_and] at hiff
    refine ⟨fun hj1 hj ↦ (hiff.mp ⟨j, hj, rfl⟩) hj1, fun hnj ↦ of_not_not fun hnj1 ↦ hnj ?_⟩
    obtain ⟨a, ha, ha_eq⟩ := hiff.mpr hnj1
    exact add_right_cancel ha_eq ▸ ha
  let sh0 : Fin (2 * m) := if (0 : Fin (2 * m)) ∈ A then 0 else 1
  let u1 := rot sh0
  have hu1_0 : G.Adj x (u1 0) := by
    simp only [u1, hrot_app, sh0, add_zero]; split_ifs with h0
    · exact (mem_filter.mp h0).2
    · simpa only [zero_add] using (mem_filter.mp ((hsucc_iff 0).mpr h0)).2
  have hu1_succ : ∀ j : Fin (2 * m), G.Adj x (u1 (j + 1)) ↔ ¬ G.Adj x (u1 j) := fun j ↦ by
    have h := hsucc_iff (sh0 + j)
    simp only [A, mem_filter, mem_univ, true_and] at h
    simp only [u1, hrot_app, ← add_assoc]; exact h
  have hu1_even : ∀ (c : ℕ) (hc : c < 2 * m), G.Adj x (u1 ⟨c, hc⟩) ↔ Even c := by
    intro c
    induction c with
    | zero => intro _; exact ⟨fun _ ↦ ⟨0, rfl⟩, fun _ ↦ hu1_0⟩
    | succ c ih =>
      intro hc
      have hstep : (⟨c, by omega⟩ : Fin (2 * m)) + 1 = ⟨c + 1, hc⟩ := by
        ext; rw [Fin.val_add, hone, Nat.mod_eq_of_lt hc]
      rw [← hstep, hu1_succ, ih (by omega), Nat.even_add_one]
  have hℓ_odd : Odd ℓ := by
    by_contra hnot_odd
    obtain ⟨r, hr⟩ := Nat.not_odd_iff_even.mp hnot_odd
    have hs_even : Even (ℓ - 2) := ⟨r - 1, by omega⟩
    exact hfree (cycleGraph_isContained_of_external_pair (by omega) u1 (hrot_cyc sh0) x
      (fun _ ↦ hx_out _) (by omega) (by omega) 0 hu1_0
      (by simpa using (hu1_even (ℓ - 2) (by omega)).mpr hs_even))
  obtain ⟨r, hr_eq⟩ := hℓ_odd
  let B1 : Finset (Fin (2 * m)) := univ.filter fun t ↦ ¬ G.Adj x (u1 t)
  have hB1_card : B1.card = m := by
    have heq : B1 = univ \ univ.filter (fun t : Fin (2 * m) ↦ G.Adj x (u1 t)) := by ext; simp [B1]
    rw [heq, card_sdiff_of_subset (subset_univ _), card_fin, hrot_card sh0]; omega
  have hx_notB1 : x ∉ B1.map u1 := fun h ↦ by obtain ⟨_, _, ht⟩ := mem_map.mp h; exact hx_out _ ht
  have hnot_indep : ¬ G.IsIndepSet ((insert x (B1.map u1) : Finset V) : Set V) := fun hind ↦
    hno_indep ⟨insert x (B1.map u1), by
      rw [card_insert_of_notMem hx_notB1, card_map, hB1_card], hind⟩
  rw [IsIndepSet, Set.Pairwise] at hnot_indep; push Not at hnot_indep
  obtain ⟨y, hy, z, hz, hyz, hadj_yz⟩ := hnot_indep
  rcases mem_insert.mp (mem_coe.mp hy) with rfl | hy_map
  · rcases mem_insert.mp (mem_coe.mp hz) with rfl | hz_map
    · exact hyz rfl
    · obtain ⟨t, ht, rfl⟩ := mem_map.mp hz_map; exact (mem_filter.mp ht).2 hadj_yz
  · rcases mem_insert.mp (mem_coe.mp hz) with rfl | hz_map
    · obtain ⟨t, ht, rfl⟩ := mem_map.mp hy_map; exact (mem_filter.mp ht).2 hadj_yz.symm
    · obtain ⟨j1, hj1B, rfl⟩ := mem_map.mp hy_map
      obtain ⟨j2, hj2B, rfl⟩ := mem_map.mp hz_map
      have hj1_odd : ¬ Even j1.val := fun h ↦ (mem_filter.mp hj1B).2 ((hu1_even _ j1.isLt).mpr h)
      have hj2_odd : ¬ Even j2.val := fun h ↦ (mem_filter.mp hj2B).2 ((hu1_even _ j2.isLt).mpr h)
      have hj1_pos : 1 ≤ j1.val := by by_contra h0; exact hj1_odd ⟨0, by omega⟩
      let sh1 : Fin (2 * m) := ⟨j1.val - 1, by have := j1.isLt; omega⟩
      let u2 := rot (sh0 + sh1)
      have hu2_eq : ∀ t : Fin (2 * m), u2 t = u1 (sh1 + t) := fun t ↦ by
        simp only [u2, u1, hrot_app, add_assoc]
      have hu2_even : ∀ t : Fin (2 * m), Even t.val → G.Adj x (u2 t) := fun t ⟨p, hp⟩ ↦ by
        rw [hu2_eq t, (hu1_even _ (sh1 + t).isLt)]
        obtain ⟨q, hq⟩ := Nat.not_even_iff_odd.mp hj1_odd
        have hval : (sh1 + t).val = (j1.val - 1 + t.val) % (2 * m) := Fin.val_add sh1 t
        have hmod2 := Nat.mod_mod_of_dvd (j1.val - 1 + t.val) (⟨m, rfl⟩ : 2 ∣ 2 * m)
        rw [Nat.even_iff, hval, hmod2]; omega
      let q : Fin (2 * m) := j2 - sh1
      have hq_odd : Odd q.val := by
        obtain ⟨p1, hp1⟩ := Nat.not_even_iff_odd.mp hj1_odd
        obtain ⟨p2, hp2⟩ := Nat.not_even_iff_odd.mp hj2_odd
        have hadd2 := congrArg (fun k ↦ k.val % 2) (add_sub_cancel sh1 j2)
        rw [Fin.val_add, Nat.mod_mod_of_dvd _ (⟨m, rfl⟩ : 2 ∣ 2 * m)] at hadd2
        change (j1.val - 1 + q.val) % 2 = j2.val % 2 at hadd2
        rw [Nat.odd_iff]; omega
      obtain ⟨d, hd_eq⟩ := hq_odd
      have hd1 : 1 ≤ d := by
        by_contra hd0
        have hq1 : q = 1 := Fin.ext (by rw [hone]; omega)
        have hj2_eq : j2 = j1 := by
          have : sh1 + q = j2 := add_sub_cancel sh1 j2
          rw [hq1] at this; rw [← this]
          ext; rw [Fin.val_add, hone]; dsimp only [sh1]
          rw [show j1.val - 1 + 1 = j1.val by omega, Nat.mod_eq_of_lt j1.isLt]
        exact hyz (congrArg u1 hj2_eq.symm)
      have hd_lt : d < m := by have := q.isLt; omega
      have hu2_1 : u2 ⟨1, by omega⟩ = u1 j1 := by
        rw [hu2_eq]; congr 1; ext; rw [Fin.val_add]; dsimp only [sh1]
        rw [show j1.val - 1 + 1 = j1.val by omega, Nat.mod_eq_of_lt j1.isLt]
      have hu2_d : u2 ⟨2 * d + 1, by omega⟩ = u1 j2 := by
        rw [hu2_eq]; congr 1
        have hqe : (⟨2 * d + 1, by omega⟩ : Fin (2 * m)) = q := Fin.ext hd_eq.symm
        rw [hqe, add_sub_cancel]
      rw [hr_eq] at hfree
      exact hfree (cycleGraph_isContained_of_alternating_odd_chord hm (by omega) (by omega)
        hd1 hd_lt u2 (hrot_cyc _) x (fun _ ↦ hx_out _) hu2_even (hu2_1.symm ▸ hu2_d.symm ▸ hadj_yz))

/-- Case 1 of Bondy's theorem: if `G` on `n ≥ 4` vertices has a Hamiltonian cycle, avoids
`cycleGraph (n - 1)`, and satisfies `n ^ 2 ≤ 4 * |E(G)|`, then `Even n` and
`G ≃g completeBipartiteGraph (Fin (n / 2)) (Fin (n / 2))`. -/
private lemma even_and_iso_completeBipartite_of_free_sub_one {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hn : 4 ≤ Fintype.card V) (hham : G.IsHamiltonian)
    (he : (Fintype.card V) ^ 2 ≤ 4 * G.edgeFinset.card)
    (hfree : ¬ (cycleGraph (Fintype.card V - 1) ⊑ G)) :
    Even (Fintype.card V) ∧
      Nonempty (G ≃g completeBipartiteGraph
        (Fin (Fintype.card V / 2)) (Fin (Fintype.card V / 2))) := by
  set n := Fintype.card V
  have : NeZero n := ⟨by omega⟩
  obtain ⟨v, hcyc⟩ := exists_fin_equiv_of_isHamiltonian (by omega) hham
  let Nset : Fin n → Finset (Fin n) := fun i ↦ univ.filter fun j ↦ G.Adj (v i) (v j)
  have hcard_Nset : ∀ i : Fin n, (Nset i).card = G.degree (v i) := fun i ↦ by
    rw [← card_neighborFinset_eq_degree]
    refine card_bij (fun j _ ↦ v j)
      (fun j hj ↦ (mem_neighborFinset G (v i) (v j)).mpr (mem_filter.mp hj).2)
      (fun a _ b _ hab ↦ v.injective hab) fun w hw ↦ ?_
    exact ⟨v.symm w,
      mem_filter.mpr ⟨mem_univ _, by simpa using (mem_neighborFinset G (v i) w).mp hw⟩,
      v.apply_symm_apply w⟩
  let shift2 : Fin n ↪ Fin n := ⟨(· + 2), fun a b hab ↦ add_right_cancel hab⟩
  have hmap_sub : ∀ i : Fin n, (Nset i).map shift2 ⊆ (univ \ Nset (i + 1)) := by
    intro i x hx
    obtain ⟨j, hj, rfl⟩ := mem_map.mp hx
    rw [mem_sdiff, mem_filter]
    exact ⟨mem_univ _, fun ⟨_, hadj⟩ ↦
      not_adj_succ_add_two_of_free_sub_one hn v.toEmbedding hcyc hfree i j
        (mem_filter.mp hj).2 hadj⟩
  have hdeg_pair_le : ∀ i : Fin n, G.degree (v i) + G.degree (v (i + 1)) ≤ n := fun i ↦ by
    have h1 : ((Nset i).map shift2).card ≤ (univ \ Nset (i + 1)).card :=
      card_le_card (hmap_sub i)
    have h2 : (Nset (i + 1)).card ≤ (univ : Finset (Fin n)).card := card_le_univ _
    rw [card_map, hcard_Nset i, card_sdiff_of_subset (subset_univ _), card_fin,
      hcard_Nset (i + 1)] at h1
    rw [card_fin, hcard_Nset (i + 1)] at h2
    omega
  have hsum_deg : ∑ i : Fin n, G.degree (v i) = 2 * G.edgeFinset.card := by
    rw [← G.sum_degrees_eq_twice_card_edges]
    exact Equiv.sum_comp v (fun w ↦ G.degree w)
  have hsum_shift : ∑ i : Fin n, G.degree (v (i + 1)) = 2 * G.edgeFinset.card := by
    rw [← hsum_deg]
    exact Equiv.sum_comp (Equiv.addRight (1 : Fin n)) (fun i ↦ G.degree (v i))
  have hsum_pair : ∑ i : Fin n, (G.degree (v i) + G.degree (v (i + 1))) =
      4 * G.edgeFinset.card := by
    rw [sum_add_distrib, hsum_deg, hsum_shift]; omega
  have hsum_ub : ∑ _i : Fin n, n = n ^ 2 := by
    rw [sum_const, card_fin, smul_eq_mul, sq]
  have hpair_eq : ∀ i : Fin n, G.degree (v i) + G.degree (v (i + 1)) = n := fun i ↦
    (sum_eq_sum_iff_of_le fun j _ ↦ hdeg_pair_le j).mp
      (le_antisymm (sum_le_sum fun j _ ↦ hdeg_pair_le j) (by rw [hsum_pair, hsum_ub]; exact he))
      i (mem_univ i)
  have hadj_iff_not : ∀ i j : Fin n, G.Adj (v i) (v j) ↔ ¬ G.Adj (v (i + 1)) (v (j + 2)) := by
    intro i j
    have hcard_eq : ((Nset i).map shift2).card = (univ \ Nset (i + 1)).card := by
      have h2 : G.degree (v (i + 1)) ≤ n := by
        rw [← hcard_Nset (i + 1)]; exact (card_le_univ _).trans_eq (card_fin n)
      rw [card_map, hcard_Nset i, card_sdiff_of_subset (subset_univ _), card_fin,
        hcard_Nset (i + 1)]
      have hp := hpair_eq i
      omega
    have hset_eq : (Nset i).map shift2 = univ \ Nset (i + 1) :=
      eq_of_subset_of_card_le (hmap_sub i) hcard_eq.ge
    have hmem_iff := Finset.ext_iff.mp hset_eq (j + 2)
    simp only [mem_map, shift2, mem_sdiff, mem_univ, true_and, Nset, mem_filter] at hmem_iff
    refine ⟨fun hij ↦ hmem_iff.mp ⟨j, hij, rfl⟩, fun hnot ↦ ?_⟩
    obtain ⟨a, ha, ha_eq⟩ := hmem_iff.mpr hnot
    have haj : a = j := add_right_cancel ha_eq
    exact haj ▸ ha
  have hadj_step : ∀ k : ℕ, ∀ i : Fin n,
      G.Adj (v i) (v ⟨(i.val + k) % n, Nat.mod_lt _ (by omega)⟩) ↔ Odd k := by
    intro k
    induction k with
    | zero =>
      intro i
      have hi : (⟨(i.val + 0) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) = i := by
        ext; simp [Nat.mod_eq_of_lt i.isLt]
      rw [hi]
      exact ⟨fun h ↦ (G.irrefl h).elim, fun ⟨m, hm⟩ ↦ by omega⟩
    | succ k ih =>
      intro i
      have hprev := hadj_iff_not (i - 1) ⟨((i - 1).val + k) % n, Nat.mod_lt _ (by omega)⟩
      have hi1 : i - 1 + 1 = i := sub_add_cancel i 1
      have hj2 : (⟨((i - 1).val + k) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) + 2 =
          ⟨(i.val + (k + 1)) % n, Nat.mod_lt _ (by omega)⟩ := by
        have hsub1 : ((i - 1).val + 1) % n = i.val % n := by
          have h1 := congrArg Fin.val hi1
          rw [Fin.add_def, Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < n)] at h1
          rwa [Nat.mod_eq_of_lt i.isLt]
        ext
        change (((i - 1).val + k) % n + (2 : Fin n).val) % n = (i.val + (k + 1)) % n
        have h2val : (2 : Fin n).val = 2 := Nat.mod_eq_of_lt (by omega : 2 < n)
        rw [h2val, Nat.mod_add_mod]
        have hlin : (i - 1).val + k + 2 = ((i - 1).val + 1) + (k + 1) := by omega
        rw [hlin]
        exact Nat.ModEq.add_right (k + 1) hsub1
      rw [hi1, hj2, ih (i - 1)] at hprev
      constructor
      · intro hadj
        by_contra hnot_odd
        have heven : Even (k + 1) := Nat.not_odd_iff_even.mp hnot_odd
        have hodd_k : Odd k := by
          obtain ⟨m, hm⟩ := heven; exact ⟨m - 1, by omega⟩
        exact hprev.mp hodd_k hadj
      · intro hodd
        by_contra hnot_adj
        have hodd_k : Odd k := hprev.mpr hnot_adj
        rw [Nat.odd_iff] at hodd hodd_k
        omega
  have heven_n : Even n := by
    by_contra hnot_even
    have hodd_n : Odd n := Nat.not_even_iff_odd.mp hnot_even
    have hadj0 := (hadj_step n 0).mpr hodd_n
    have h0eq : (⟨((0 : Fin n).val + n) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) = 0 := by
      ext; simp
    exact G.irrefl (h0eq ▸ hadj0)
  refine ⟨heven_n, ?_⟩
  obtain ⟨m, hm_eq⟩ := heven_n
  have hm2 : n = 2 * m := by omega
  have hm_div : n / 2 = m := by omega
  have hm_pos : 0 < m := by omega
  have hadj_parity : ∀ i j : Fin n, G.Adj (v i) (v j) ↔ i.val % 2 ≠ j.val % 2 := by
    intro i j
    set d := (j - i).val
    have hj_eq : j = ⟨(i.val + d) % n, Nat.mod_lt _ (by omega)⟩ := by
      have hsum : (i + (j - i)).val = j.val := congrArg Fin.val (add_sub_cancel i j)
      rw [Fin.add_def] at hsum; ext; exact hsum.symm
    have hmod_par : j.val % 2 = (i.val + d) % 2 := by
      have hval : j.val = (i.val + d) % n := congrArg Fin.val hj_eq
      have hmod2 : ((i.val + d) % n) % 2 = (i.val + d) % 2 :=
        Nat.mod_mod_of_dvd (i.val + d) ⟨m, hm2⟩
      rw [hval, hmod2]
    have hstep_d := hadj_step d i
    rw [← hj_eq, Nat.odd_iff] at hstep_d
    rw [hstep_d]; omega
  let toBip : Fin n → Fin (n / 2) ⊕ Fin (n / 2) := fun i ↦
    if i.val % 2 = 0 then Sum.inl ⟨i.val / 2, by omega⟩ else Sum.inr ⟨i.val / 2, by omega⟩
  let fromBip : Fin (n / 2) ⊕ Fin (n / 2) → Fin n := fun s ↦
    match s with
    | Sum.inl a => ⟨2 * a.val, by omega⟩
    | Sum.inr b => ⟨2 * b.val + 1, by omega⟩
  have hleft_inv : LeftInverse fromBip toBip := fun i ↦ by
    simp only [toBip, fromBip]
    split_ifs with hpar <;> ext <;> dsimp only <;> omega
  have hright_inv : RightInverse fromBip toBip := fun s ↦ by
    cases s with
    | inl a =>
      have hpar : (2 * a.val) % 2 = 0 := by omega
      simp only [fromBip, toBip, hpar, ↓reduceIte]
      congr 1; ext; dsimp only; omega
    | inr b =>
      have hpar : (2 * b.val + 1) % 2 ≠ 0 := by omega
      simp only [fromBip, toBip, hpar, ↓reduceIte]
      congr 1; ext; dsimp only; omega
  let bipEquiv : Fin n ≃ Fin (n / 2) ⊕ Fin (n / 2) :=
    Equiv.mk toBip fromBip hleft_inv hright_inv
  let eEquiv : V ≃ Fin (n / 2) ⊕ Fin (n / 2) := v.symm.trans bipEquiv
  refine ⟨{ toEquiv := eEquiv, map_rel_iff' := ?_ }⟩
  intro x y
  obtain ⟨i, rfl⟩ := v.surjective x
  obtain ⟨j, rfl⟩ := v.surjective y
  have hex : eEquiv (v i) = toBip i := by simp [eEquiv, bipEquiv]
  have hey : eEquiv (v j) = toBip j := by simp [eEquiv, bipEquiv]
  rw [hex, hey, completeBipartiteGraph_adj, hadj_parity i j]
  simp only [toBip]
  rcases (by omega : i.val % 2 = 0 ∨ i.val % 2 = 1) with hi | hi <;>
    rcases (by omega : j.val % 2 = 0 ∨ j.val % 2 = 1) with hj | hj <;>
    simp [hi, hj]

private lemma bondy_pancyclic_aux : ∀ (n : ℕ) {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj],
    Fintype.card V = n → 3 ≤ n → G.IsHamiltonian → n ^ 2 ≤ 4 * G.edgeFinset.card →
    IsPancyclic G ∨
      (Even n ∧ Nonempty (G ≃g completeBipartiteGraph (Fin (n / 2)) (Fin (n / 2)))) := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro V _ _ G _ hcard hn hham he
    subst hcard
    by_cases hn3 : Fintype.card V = 3
    · left
      refine ⟨hn, fun ℓ h3 hℓ ↦ ?_⟩
      have hℓ_eq : ℓ = Fintype.card V := by omega
      rw [hℓ_eq]
      exact (isHamiltonian_iff_cycleGraph_isContained hn).mp hham
    · have hn4 : 4 ≤ Fintype.card V := by omega
      by_cases hsub : cycleGraph (Fintype.card V - 1) ⊑ G
      · left
        have : NeZero (Fintype.card V - 1) := ⟨by omega⟩
        obtain ⟨u, hucyc⟩ := exists_fin_embedding_of_cycleGraph_isContained (by omega) hsub
        let Cset : Finset V := univ.map u
        have hC_card : Cset.card = Fintype.card V - 1 := by simp [Cset]
        have hcompl_card : (univ \ Cset).card = 1 := by
          rw [card_sdiff_of_subset (subset_univ _), card_univ, hC_card]; omega
        obtain ⟨x, hx_singleton⟩ := card_eq_one.mp hcompl_card
        have hx_not_mem : x ∉ Cset := by
          have hmem : x ∈ univ \ Cset := hx_singleton ▸ mem_singleton_self x
          exact (mem_sdiff.mp hmem).2
        have hx_out : ∀ i : Fin (Fintype.card V - 1), u i ≠ x := fun i hux ↦
          hx_not_mem (hux ▸ mem_map_of_mem u (mem_univ i))
        have huniv_eq : Cset = univ.erase x := by
          ext y
          have hdiff := Finset.ext_iff.mp hx_singleton y
          simp only [mem_sdiff, mem_univ, true_and, mem_singleton, mem_erase] at hdiff ⊢
          tauto
        by_cases hxdeg : Fintype.card V ≤ 2 * G.degree x
        · let A : Finset (Fin (Fintype.card V - 1)) :=
            univ.filter fun i ↦ G.Adj x (u i)
          have hA_card : A.card = G.degree x := by
            rw [← card_neighborFinset_eq_degree]
            refine card_bij (fun i _ ↦ u i)
              (fun i hi ↦ (mem_neighborFinset G x (u i)).mpr (mem_filter.mp hi).2)
              (fun a _ b _ hab ↦ u.injective hab) fun y hy ↦ ?_
            have hy_adj : G.Adj x y := (mem_neighborFinset G x y).mp hy
            have hy_ne : y ≠ x := fun hyx ↦ G.irrefl (hyx ▸ hy_adj)
            have hyC : y ∈ Cset := by rw [huniv_eq]; exact mem_erase.mpr ⟨hy_ne, mem_univ y⟩
            obtain ⟨i, _, rfl⟩ := mem_map.mp hyC
            exact ⟨i, mem_filter.mpr ⟨mem_univ i, hy_adj⟩, rfl⟩
          refine ⟨hn, fun ℓ h3 hℓ ↦ ?_⟩
          by_cases hℓ_top : ℓ = Fintype.card V
          · rw [hℓ_top]; exact (isHamiltonian_iff_cycleGraph_isContained hn).mp hham
          · exact cycleGraph_isContained_of_cycle_and_external_deg (A := A) (by omega) u hucyc x
              hx_out (fun i hi ↦ (mem_filter.mp hi).2) (by omega) h3 (by omega)
        · push Not at hxdeg
          let S : Set V := {x}ᶜ
          let G' : SimpleGraph S := G.induce S
          have hS_card : Fintype.card S = Fintype.card V - 1 := by
            rw [Fintype.card_compl_set, @Fintype.card_unique ({x} : Set V) _ inferInstance]
          have hG'_ham : G'.IsHamiltonian := by
            rw [isHamiltonian_iff_cycleGraph_isContained (by omega), hS_card]
            let u' : Fin (Fintype.card V - 1) ↪ S :=
              ⟨fun i ↦ ⟨u i, hx_out i⟩, fun a b hab ↦ u.injective (congrArg Subtype.val hab)⟩
            exact cycleGraph_isContained_of_fin_embedding_ge_three (by omega) u'
              fun k ↦ by
                have hk_eq : (⟨(k.val + 1) % (Fintype.card V - 1),
                    Nat.mod_lt _ (by omega)⟩ : Fin (Fintype.card V - 1)) = k + 1 := by
                  ext; simp [Fin.add_def]
                change G.Adj (u k) (u _)
                rw [hk_eq]; exact hucyc k
          have hedg_del : G'.edgeFinset.card + G.degree x = G.edgeFinset.card := by
            have h1 := card_edgeFinset_induce_compl_singleton G x
            have h2 := card_edgeFinset_deleteIncidenceSet G x
            have hle_deg : G.degree x ≤ G.edgeFinset.card := by
              rw [← card_incidenceFinset_eq_degree]
              exact card_le_card (G.incidenceFinset_subset x)
            have hinst_eq : G'.edgeFinset.card = (G.deleteIncidenceSet x).edgeFinset.card := by
              have h1' : ∀ (i₁ i₂ : Fintype G'.edgeSet),
                  (@edgeFinset _ G' i₁).card = (@edgeFinset _ G' i₂).card := fun _ _ ↦
                congrArg Finset.card (by ext e; simp only [mem_edgeFinset])
              exact (h1' _ _).trans h1
            rw [hinst_eq, h2, Nat.sub_add_cancel hle_deg]
          have hstrict_edges : (Fintype.card S) ^ 2 < 4 * G'.edgeFinset.card := by
            rw [hS_card]
            set N := Fintype.card V
            have hdx_le : 2 * G.degree x ≤ N - 1 := by omega
            have hsq : (N - 1) ^ 2 + 2 * (N - 1) + 1 = N ^ 2 := by
              have : N - 1 + 1 = N := by omega
              nlinarith
            nlinarith
          rcases ih (Fintype.card S) (by omega) rfl (by omega) hG'_ham hstrict_edges.le with
            hpan' | ⟨heven', ⟨eIso⟩⟩
          · refine ⟨hn, fun ℓ h3 hℓ ↦ ?_⟩
            by_cases hℓ_top : ℓ = Fintype.card V
            · rw [hℓ_top]; exact (isHamiltonian_iff_cycleGraph_isContained hn).mp hham
            · exact (hpan'.2 ℓ h3 (by omega)).trans ⟨Copy.induce G S⟩
          · exfalso
            have hbip_edges : G'.edgeFinset.card =
                (Fintype.card S / 2) * (Fintype.card S / 2) := by
              classical
              rw [eIso.card_edgeFinset_eq, card_edgeFinset_completeBipartiteGraph_fin]
            obtain ⟨m', hm'_eq⟩ := heven'
            have hdiv : Fintype.card S / 2 = m' := by omega
            rw [hbip_edges, hdiv] at hstrict_edges
            have hS_sq : (Fintype.card S) ^ 2 = 4 * (m' * m') := by
              rw [hm'_eq]; ring
            omega
      · exact .inr (even_and_iso_completeBipartite_of_free_sub_one hn4 hham he hsub)

/-- **Bondy's 1971 Pancyclicity Theorem**: every Hamiltonian simple graph `G` on `n ≥ 3` vertices
with `n ^ 2 ≤ 4 * |E(G)|` is either pancyclic or of even order and isomorphic to
`completeBipartiteGraph (Fin (n / 2)) (Fin (n / 2))`. -/
theorem isPancyclic_or_iso_completeBipartite_of_isHamiltonian_card_edges {V : Type*} [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} [Fintype G.edgeSet] (hn : 3 ≤ Fintype.card V)
    (hham : G.IsHamiltonian) (he : (Fintype.card V) ^ 2 ≤ 4 * G.edgeFinset.card) :
    IsPancyclic G ∨
      (Even (Fintype.card V) ∧
        Nonempty (G ≃g completeBipartiteGraph
          (Fin (Fintype.card V / 2)) (Fin (Fintype.card V / 2)))) := by
  classical
  have he' : (Fintype.card V) ^ 2 ≤ 4 * (@edgeFinset _ G G.fintypeEdgeSet).card := by
    have hcard_inst : ∀ (i₁ i₂ : Fintype G.edgeSet),
        (@edgeFinset _ G i₁).card = (@edgeFinset _ G i₂).card := fun _ _ ↦
      congrArg Finset.card (by ext e; simp only [mem_edgeFinset])
    rwa [hcard_inst G.fintypeEdgeSet ‹Fintype G.edgeSet›]
  exact bondy_pancyclic_aux (Fintype.card V) rfl hn hham he'

end BondyPancyclicity

end PaperLib.SimpleGraph
