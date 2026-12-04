module

public import PaperLib.Combinatorics.SimpleGraph.Kneser
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Finset.Lattice.Fold

import PaperLib.Combinatorics.SimpleGraph.Schrijver.Chromatic
import Mathlib.Tactic.Ring

/-!
# Alon–Frankl–Lovász Kneser Hypergraph Coloring: Theory (under standard Lean axioms)

This module develops the complete theory (under standard Lean axioms) surrounding the
Alon–Frankl–Lovász (1986)
theorem on monochromatic cliques of pairwise disjoint `r`-subsets in colorings of `binom(V, r)`,
formalized on `SimpleGraph.kneserGraph V r`:

1. **Clique–matching bridge & transport**:
   `Finset.exists_isNClique_kneserGraph_iff_pairwiseDisjoint` characterizing monochromatic
   `k`-cliques in `SimpleGraph.kneserGraph V r` as pairwise disjoint monochromatic `k`-families of
   `r`-subsets, together with embedding, equivalence, and cardinality-bound transport lemmas
   (`Finset.exists_isNClique_kneserGraph_of_embedding`,
   `Finset.exists_isNClique_kneserGraph_equiv`, `Finset.exists_isNClique_kneserGraph_of_card_le`).
2. **Base cases (under standard Lean axioms)**:
   - `t = 1` (`Finset.alonFranklLovasz_of_t_eq_one`) via `SimpleGraph.cliqueNum_kneserGraph`;
   - `r = 1` (`Finset.alonFranklLovasz_of_r_eq_one`) via pigeonhole on color fibers;
   - `k = 2` (`Finset.alonFranklLovasz_two`) via Lovász's Kneser chromatic theorem
     (`SimpleGraph.exists_monochromatic_edge_kneserGraph`).
3. **Reductions (under standard Lean axioms)**:
   - Multiplicative composition (`Finset.alonFranklLovasz_uniform_mul`) reducing `(a * b, r, t)` to
     `(a, r', t)` and `(b, r, t)` with `r' = b * r + (t - 1) * (b - 1)`;
   - Full `k = 2^e` uniform case (`Finset.alonFranklLovasz_pow_two`);
   - Nonuniform-to-uniform padding reduction (`Finset.alonFranklLovasz_of_uniform`);
   - Full nonuniform `sup k = 2^e` theorem (`Finset.alonFranklLovasz_of_pow_two`).
4. **Sharpness counterexamples (under standard Lean axioms) and concrete witnesses**:
   - General lower-bound construction `Finset.exists_coloring_avoiding_cliques_of_lt` showing
     sharpness below `k i₀ * r + ∑ i ∈ Finset.univ.erase i₀, (k i - 1)`;
   - Concrete positive and sharpness witnesses on `Fin 5` vs `Fin 4` (`k = ![2, 2]`, `r = 2`),
     `Fin 9` vs `Fin 8` (`k = ![4, 2]`, `r = 2`), and `Fin 4` (`r = 1`).

## Main declarations

- `Finset.exists_isNClique_kneserGraph_iff_pairwiseDisjoint`
- `Finset.exists_isNClique_kneserGraph_of_embedding`
- `Finset.exists_isNClique_kneserGraph_equiv`
- `Finset.exists_isNClique_kneserGraph_of_card_le`
- `Finset.alonFranklLovasz_of_t_eq_one`
- `Finset.alonFranklLovasz_of_r_eq_one`
- `Finset.alonFranklLovasz_two`
- `Finset.alonFranklLovasz_uniform_mul`
- `Finset.alonFranklLovasz_pow_two`
- `Finset.alonFranklLovasz_of_uniform`
- `Finset.alonFranklLovasz_of_pow_two`
- `Finset.exists_coloring_avoiding_cliques_of_lt`
- `Finset.alonFranklLovasz_fin_five_two_two`
- `Finset.exists_coloring_avoiding_cliques_fin_four_two_two`
- `Finset.alonFranklLovasz_fin_nine_four_two`
- `Finset.exists_coloring_avoiding_cliques_fin_eight_four_two`
- `Finset.alonFranklLovasz_fin_four_r_one`
-/

@[expose] public section

namespace Finset

/-! ### 1. Clique–Matching Bridge and Functorial Transport -/

section CliqueBridge

/-- For `1 ≤ r`, existence of a monochromatic `k`-clique in `SimpleGraph.kneserGraph V r` of color
`i` is equivalent to existence of a `k`-element family `𝒢 : Finset (Finset V)` of pairwise disjoint
`r`-subsets of `V`, each colored `i`. -/
theorem exists_isNClique_kneserGraph_iff_pairwiseDisjoint
    {V α : Type*} {r k : ℕ} (hr : 1 ≤ r)
    (c : {s : Finset V // s.card = r} → α) (i : α) :
    (∃ ℱ : Finset {s : Finset V // s.card = r},
      (SimpleGraph.kneserGraph V r).IsNClique k ℱ ∧ ∀ s ∈ ℱ, c s = i) ↔
    ∃ 𝒢 : Finset (Finset V), 𝒢.card = k ∧
      (∀ A ∈ 𝒢, ∃ hA : A.card = r, c ⟨A, hA⟩ = i) ∧
      (𝒢 : Set (Finset V)).PairwiseDisjoint id := by
  classical
  constructor
  · rintro ⟨ℱ, hℱ, hc⟩
    refine ⟨ℱ.map ⟨Subtype.val, Subtype.val_injective⟩, by rw [Finset.card_map, hℱ.card_eq],
      fun A hA ↦ ?_, fun A hA B hB hne ↦ ?_⟩
    · obtain ⟨s, hs, rfl⟩ := Finset.mem_map.mp hA
      exact ⟨s.2, hc s hs⟩
    · obtain ⟨s, hs, rfl⟩ := Finset.mem_map.mp hA
      obtain ⟨t, ht, rfl⟩ := Finset.mem_map.mp hB
      have hst : s ≠ t := fun h ↦ hne (congrArg Subtype.val h)
      exact (SimpleGraph.kneserGraph_adj_iff_disjoint hr s t).mp (hℱ.isClique hs ht hst)
  · rintro ⟨𝒢, hcard, hc, hpw⟩
    let emb : {A : Finset V // A ∈ 𝒢} ↪ {s : Finset V // s.card = r} :=
      ⟨fun A ↦ ⟨A.1, (hc A.1 A.2).choose⟩, fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)⟩
    refine ⟨𝒢.attach.map emb, ⟨fun s hs t ht hst ↦ ?_, by rw [Finset.card_map, Finset.card_attach,
      hcard]⟩, fun s hs ↦ ?_⟩
    · obtain ⟨A, _, rfl⟩ := Finset.mem_map.mp hs
      obtain ⟨B, _, rfl⟩ := Finset.mem_map.mp ht
      have hAB : A.1 ≠ B.1 := fun h ↦ hst (Subtype.ext h)
      exact (SimpleGraph.kneserGraph_adj_iff_disjoint hr _ _).mpr (hpw A.2 B.2 hAB)
    · obtain ⟨A, _, rfl⟩ := Finset.mem_map.mp hs
      exact (hc A.1 A.2).choose_spec

/-- Pushing a monochromatic `k`-clique in `SimpleGraph.kneserGraph V r` forward along an embedding
`f : V ↪ W`. -/
theorem exists_isNClique_kneserGraph_of_embedding
    {V W α : Type*} {r k : ℕ} (f : V ↪ W) (c : {s : Finset W // s.card = r} → α)
    (h : ∃ (i : α) (ℱ : Finset {s : Finset V // s.card = r}),
      (SimpleGraph.kneserGraph V r).IsNClique k ℱ ∧
        ∀ s ∈ ℱ, c (SimpleGraph.kneserGraphMap f r s) = i) :
    ∃ (i : α) (ℱ : Finset {s : Finset W // s.card = r}),
      (SimpleGraph.kneserGraph W r).IsNClique k ℱ ∧ ∀ s ∈ ℱ, c s = i := by
  obtain ⟨i, ℱ, hℱ, hc⟩ := h
  let g := SimpleGraph.kneserGraphMap f r
  refine ⟨i, ℱ.map g.toEmbedding, ⟨fun x hx y hy hxy ↦ ?_, by rw [Finset.card_map, hℱ.card_eq]⟩,
    fun x hx ↦ ?_⟩
  · obtain ⟨s, hs, rfl⟩ := Finset.mem_map.mp hx
    obtain ⟨t, ht, rfl⟩ := Finset.mem_map.mp hy
    have hst : s ≠ t := fun heq ↦ hxy (congrArg g heq)
    exact g.map_adj_iff.mpr (hℱ.isClique hs ht hst)
  · obtain ⟨s, hs, rfl⟩ := Finset.mem_map.mp hx
    exact hc s hs

private lemma kneserGraphIso_eq_kneserGraphMap {V W : Type*} (e : V ≃ W) (r : ℕ)
    (s : {s : Finset V // s.card = r}) :
    SimpleGraph.kneserGraphIso e r s = SimpleGraph.kneserGraphMap e.toEmbedding r s :=
  Subtype.ext (by rw [SimpleGraph.kneserGraphIso_apply_val, SimpleGraph.kneserGraphMap_apply_val])

private lemma kneserGraphIso_comp_map_symm {V W : Type*} (e : V ≃ W) (r : ℕ)
    (s : {s : Finset W // s.card = r}) :
    SimpleGraph.kneserGraphIso e r (SimpleGraph.kneserGraphMap e.symm.toEmbedding r s) = s := by
  apply Subtype.ext
  rw [SimpleGraph.kneserGraphIso_apply_val, SimpleGraph.kneserGraphMap_apply_val, Finset.map_map]
  ext x
  simp

/-- Monochromatic `k`-cliques in `SimpleGraph.kneserGraph` are invariant under bijections
`e : V ≃ W`. -/
theorem exists_isNClique_kneserGraph_equiv
    {V W α : Type*} {r k : ℕ} (e : V ≃ W) (c : {s : Finset W // s.card = r} → α) :
    (∃ (i : α) (ℱ : Finset {s : Finset V // s.card = r}),
      (SimpleGraph.kneserGraph V r).IsNClique k ℱ ∧
        ∀ s ∈ ℱ, c (SimpleGraph.kneserGraphIso e r s) = i) ↔
    ∃ (i : α) (ℱ : Finset {s : Finset W // s.card = r}),
      (SimpleGraph.kneserGraph W r).IsNClique k ℱ ∧ ∀ s ∈ ℱ, c s = i := by
  constructor
  · intro h
    refine exists_isNClique_kneserGraph_of_embedding e.toEmbedding c ?_
    simpa only [← kneserGraphIso_eq_kneserGraphMap] using h
  · intro h
    have h' : ∃ (i : α) (ℱ : Finset {s : Finset W // s.card = r}),
        (SimpleGraph.kneserGraph W r).IsNClique k ℱ ∧
          ∀ s ∈ ℱ, c (SimpleGraph.kneserGraphIso e r
            (SimpleGraph.kneserGraphMap e.symm.toEmbedding r s)) = i := by
      simpa only [kneserGraphIso_comp_map_symm] using h
    have hback := exists_isNClique_kneserGraph_of_embedding e.symm.toEmbedding
      (fun s ↦ c (SimpleGraph.kneserGraphIso e r s)) h'
    simpa only [kneserGraphIso_comp_map_symm] using hback

/-- Transporting a universal monochromatic `k`-clique theorem from `Fin n` to any finite type `V`
with `n ≤ Fintype.card V`. -/
theorem exists_isNClique_kneserGraph_of_card_le
    {V α : Type*} [Fintype V] {n r k : ℕ} (hn : n ≤ Fintype.card V)
    (hFin : ∀ c' : {s : Finset (Fin n) // s.card = r} → α,
      ∃ (i : α) (ℱ : Finset {s : Finset (Fin n) // s.card = r}),
        (SimpleGraph.kneserGraph (Fin n) r).IsNClique k ℱ ∧ ∀ s ∈ ℱ, c' s = i)
    (c : {s : Finset V // s.card = r} → α) :
    ∃ (i : α) (ℱ : Finset {s : Finset V // s.card = r}),
      (SimpleGraph.kneserGraph V r).IsNClique k ℱ ∧ ∀ s ∈ ℱ, c s = i := by
  let f : Fin n ↪ V := (Fin.castLEEmb hn).trans (Fintype.equivFin V).symm.toEmbedding
  exact exists_isNClique_kneserGraph_of_embedding f c
    (hFin (fun s ↦ c (SimpleGraph.kneserGraphMap f r s)))

end CliqueBridge

/-! ### 2. Base Cases (under standard Lean axioms) -/

section BaseCases

/-- **Alon–Frankl–Lovász base case (`t = 1`)**: if `1 ≤ r` and `k * r ≤ Fintype.card V`, then
every `1`-coloring of `{s : Finset V // s.card = r}` admits a monochromatic `k`-clique in
`SimpleGraph.kneserGraph V r`. -/
theorem alonFranklLovasz_of_t_eq_one {V : Type*} [Fintype V] {r k : ℕ}
    (hr : 1 ≤ r) (hn : k * r ≤ Fintype.card V)
    (c : {s : Finset V // s.card = r} → Fin 1) :
    ∃ (i : Fin 1) (ℱ : Finset {s : Finset V // s.card = r}),
      (SimpleGraph.kneserGraph V r).IsNClique k ℱ ∧ ∀ s ∈ ℱ, c s = i := by
  obtain ⟨ℱ₀, hℱ₀⟩ := (SimpleGraph.kneserGraph V r).exists_isNClique_cliqueNum
  have hle : k ≤ ℱ₀.card := by
    rw [hℱ₀.card_eq, SimpleGraph.cliqueNum_kneserGraph hr]
    exact (Nat.le_div_iff_mul_le hr).mpr hn
  obtain ⟨ℱ, hℱsub, hℱcard⟩ := Finset.exists_subset_card_eq hle
  refine ⟨0, ℱ, ⟨fun s hs t ht hst ↦ hℱ₀.isClique (hℱsub hs) (hℱsub ht) hst, hℱcard⟩,
    fun s _ ↦ Subsingleton.elim (c s) 0⟩

/-- **Alon–Frankl–Lovász base case (`r = 1`)**: if `1 ≤ t`, `∀ i, 1 ≤ k i`, and
`1 + ∑ i : Fin t, (k i - 1) ≤ Fintype.card V`, then every `t`-coloring of
`{s : Finset V // s.card = 1}` admits some color `i` with a monochromatic `(k i)`-clique in
`SimpleGraph.kneserGraph V 1`. -/
theorem alonFranklLovasz_of_r_eq_one {V : Type*} [Fintype V] {t : ℕ}
    (ht : 1 ≤ t) (k : Fin t → ℕ) (hk : ∀ i, 1 ≤ k i)
    (hn : 1 + ∑ i : Fin t, (k i - 1) ≤ Fintype.card V)
    (c : {s : Finset V // s.card = 1} → Fin t) :
    ∃ (i : Fin t) (ℱ : Finset {s : Finset V // s.card = 1}),
      (SimpleGraph.kneserGraph V 1).IsNClique (k i) ℱ ∧ ∀ s ∈ ℱ, c s = i := by
  classical
  let S : Fin t → Finset {s : Finset V // s.card = 1} :=
    fun i ↦ Finset.univ.filter (fun s ↦ c s = i)
  have hsum : ∑ i : Fin t, (S i).card = Fintype.card V := by
    have hfib := Finset.card_eq_sum_card_fiberwise (f := c)
      (s := (Finset.univ : Finset {s : Finset V // s.card = 1}))
      (t := (Finset.univ : Finset (Fin t))) (fun _ _ ↦ Finset.mem_univ _)
    rw [Finset.card_univ, SimpleGraph.card_finset_card_eq, Nat.choose_one_right] at hfib
    exact hfib.symm
  have hex : ∃ i : Fin t, k i ≤ (S i).card := by
    by_contra! hlt
    let i₀ : Fin t := ⟨0, ht⟩
    have hsplit_S : ∑ i : Fin t, (S i).card =
        (S i₀).card + ∑ i ∈ Finset.univ.erase i₀, (S i).card :=
      (Finset.add_sum_erase Finset.univ (fun i ↦ (S i).card) (Finset.mem_univ i₀)).symm
    have hsplit_k : ∑ i : Fin t, (k i - 1) =
        (k i₀ - 1) + ∑ i ∈ Finset.univ.erase i₀, (k i - 1) :=
      (Finset.add_sum_erase Finset.univ (fun i ↦ k i - 1) (Finset.mem_univ i₀)).symm
    have hle_rest : ∑ i ∈ Finset.univ.erase i₀, (S i).card ≤
        ∑ i ∈ Finset.univ.erase i₀, (k i - 1) := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hki := hk i
      have hsi := hlt i
      omega
    have hi₀_lt : (S i₀).card < k i₀ := hlt i₀
    have hki₀ := hk i₀
    omega
  obtain ⟨i, hi⟩ := hex
  obtain ⟨ℱ, hℱsub, hℱcard⟩ := Finset.exists_subset_card_eq hi
  refine ⟨i, ℱ, ⟨fun s hs u hu hsu ↦ ?_, hℱcard⟩, fun s hs ↦ (Finset.mem_filter.mp (hℱsub hs)).2⟩
  rw [SimpleGraph.kneserGraph_adj_iff_disjoint le_rfl]
  obtain ⟨a, ha⟩ := Finset.card_eq_one.mp s.2
  obtain ⟨b, hb⟩ := Finset.card_eq_one.mp u.2
  rw [ha, hb, Finset.disjoint_singleton]
  intro hab
  apply hsu
  exact Subtype.ext (by rw [ha, hb, hab])

/-- **Alon–Frankl–Lovász base case (`k = 2`)**: for `1 ≤ r`, `1 ≤ t`, and
`2 * r + (t - 1) ≤ Fintype.card V`, every `t`-coloring of `{s : Finset V // s.card = r}` admits a
monochromatic `2`-clique in `SimpleGraph.kneserGraph V r` (proved under standard Lean axioms
from Lovász's Kneser chromatic theorem). -/
theorem alonFranklLovasz_two {V : Type*} [Fintype V] {r t : ℕ}
    (hr : 1 ≤ r) (ht : 1 ≤ t) (hn : 2 * r + (t - 1) ≤ Fintype.card V)
    (c : {s : Finset V // s.card = r} → Fin t) :
    ∃ (i : Fin t) (ℱ : Finset {s : Finset V // s.card = r}),
      (SimpleGraph.kneserGraph V r).IsNClique 2 ℱ ∧ ∀ s ∈ ℱ, c s = i := by
  classical
  have hV : 2 * r ≤ Fintype.card V := by omega
  have hα : Fintype.card (Fin t) ≤ Fintype.card V - 2 * r + 1 := by
    rw [Fintype.card_fin]
    omega
  obtain ⟨s, u, hadj, hcol⟩ := SimpleGraph.exists_monochromatic_edge_kneserGraph hr hV hα c
  have hne : s ≠ u := (SimpleGraph.kneserGraph V r).ne_of_adj hadj
  refine ⟨c s, {s, u}, ⟨fun x hx y hy hxy ↦ ?_, Finset.card_pair hne⟩, fun x hx ↦ ?_⟩
  · simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact absurd rfl hxy
    · exact hadj
    · exact hadj.symm
    · exact absurd rfl hxy
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · rfl
    · exact hcol.symm

end BaseCases

/-! ### 3. Reductions (under standard Lean axioms) and `k = 2^e` Theorems -/

section Reductions

private lemma mul_kneser_threshold_eq {a b r t : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    a * (b * r + (t - 1) * (b - 1)) + (t - 1) * (a - 1) =
      a * b * r + (t - 1) * (a * b - 1) := by
  obtain ⟨a', rfl⟩ := Nat.exists_eq_add_of_le' ha
  obtain ⟨b', rfl⟩ := Nat.exists_eq_add_of_le' hb
  have hab : (a' + 1) * (b' + 1) - 1 = a' * b' + a' + b' := by
    have : (a' + 1) * (b' + 1) = (a' * b' + a' + b') + 1 := by ring
    omega
  rw [Nat.add_sub_cancel, Nat.add_sub_cancel, hab]
  ring

private lemma uniform_padding_threshold_eq {r t M : ℕ} (hr : 1 ≤ r) (ht : 1 ≤ t) (hM : 1 ≤ M) :
    M * (r - 1) + 1 + t * (M - 1) = M * r + (t - 1) * (M - 1) := by
  obtain ⟨r', rfl⟩ := Nat.exists_eq_add_of_le' hr
  obtain ⟨t', rfl⟩ := Nat.exists_eq_add_of_le' ht
  obtain ⟨M', rfl⟩ := Nat.exists_eq_add_of_le' hM
  simp only [Nat.add_sub_cancel]
  ring

/-- **Alon–Frankl–Lovász multiplicative composition**: if uniform AFL holds for `(a, r', t)` on `V`
and for `(b, r, t)` on `Fin r'` where `r' = b * r + (t - 1) * (b - 1)`, then uniform AFL holds
for `(a * b, r, t)` on `V` (note `a * r' + (t - 1) * (a - 1) = a * b * r + (t - 1) * (a * b - 1)`
whenever `1 ≤ a` and `1 ≤ b`). -/
theorem alonFranklLovasz_uniform_mul {V : Type*} {a b r t : ℕ} (hr : 1 ≤ r)
    (ha : ∀ c' : {S : Finset V // S.card = b * r + (t - 1) * (b - 1)} → Fin t,
      ∃ (i : Fin t) (ℱ : Finset {S : Finset V // S.card = b * r + (t - 1) * (b - 1)}),
        (SimpleGraph.kneserGraph V (b * r + (t - 1) * (b - 1))).IsNClique a ℱ ∧
          ∀ S ∈ ℱ, c' S = i)
    (hb : ∀ cS : {s : Finset (Fin (b * r + (t - 1) * (b - 1))) // s.card = r} → Fin t,
      ∃ (i : Fin t) (ℱ : Finset {s : Finset (Fin (b * r + (t - 1) * (b - 1))) // s.card = r}),
        (SimpleGraph.kneserGraph (Fin (b * r + (t - 1) * (b - 1))) r).IsNClique b ℱ ∧
          ∀ s ∈ ℱ, cS s = i)
    (c : {s : Finset V // s.card = r} → Fin t) :
    ∃ (i : Fin t) (ℱ : Finset {s : Finset V // s.card = r}),
      (SimpleGraph.kneserGraph V r).IsNClique (a * b) ℱ ∧ ∀ s ∈ ℱ, c s = i := by
  classical
  set r' := b * r + (t - 1) * (b - 1)
  have hcardS (S : {S : Finset V // S.card = r'}) : Fintype.card S.1 = r' := by
    simpa only [Fintype.card_coe] using S.2
  let embOf (S : {S : Finset V // S.card = r'}) : Fin r' ↪ V :=
    (Fintype.equivFinOfCardEq (hcardS S)).symm.toEmbedding.trans
      (Function.Embedding.subtype (· ∈ S.1))
  let cS (S : {S : Finset V // S.card = r'}) : {s : Finset (Fin r') // s.card = r} → Fin t :=
    fun s ↦ c (SimpleGraph.kneserGraphMap (embOf S) r s)
  let c' : {S : Finset V // S.card = r'} → Fin t := fun S ↦ (hb (cS S)).choose
  let famOf (S : {S : Finset V // S.card = r'}) :
      Finset {s : Finset (Fin r') // s.card = r} :=
    (hb (cS S)).choose_spec.choose
  have hfam_spec (S : {S : Finset V // S.card = r'}) :
      (SimpleGraph.kneserGraph (Fin r') r).IsNClique b (famOf S) ∧
        ∀ s ∈ famOf S, cS S s = c' S :=
    (hb (cS S)).choose_spec.choose_spec
  obtain ⟨i, ℱ', hℱ', hc'⟩ := ha c'
  let part (S : {S : Finset V // S.card = r'}) : Finset {s : Finset V // s.card = r} :=
    (famOf S).map (SimpleGraph.kneserGraphMap (embOf S) r).toEmbedding
  have hpart_sub {S : {S : Finset V // S.card = r'}} {x : {s : Finset V // s.card = r}}
      (hx : x ∈ part S) : x.1 ⊆ S.1 := by
    obtain ⟨s, _, rfl⟩ := Finset.mem_map.mp hx
    intro v hv
    simp only [RelEmbedding.coe_toEmbedding, SimpleGraph.kneserGraphMap_apply_val,
      Finset.mem_map] at hv
    obtain ⟨u, _, hu_eq⟩ := hv
    rw [← hu_eq]
    exact ((Fintype.equivFinOfCardEq (hcardS S)).symm u).2
  have hdisj_part : (ℱ' : Set {S : Finset V // S.card = r'}).PairwiseDisjoint part := by
    intro S₁ hS₁ S₂ hS₂ hne
    refine Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦ ?_
    have hadj : (SimpleGraph.kneserGraph V r').Adj S₁ S₂ := hℱ'.isClique hS₁ hS₂ hne
    have hdisjS : Disjoint S₁.1 S₂.1 := hadj.2
    have hsub : x.1 ⊆ ∅ := fun v hv ↦ by
      have hv1 := hpart_sub hx₁ hv
      have hv2 := hpart_sub hx₂ hv
      exact absurd hv2 (Finset.disjoint_left.mp hdisjS hv1)
    have hcard0 : x.1.card = 0 := Finset.card_eq_zero.mpr (Finset.subset_empty.mp hsub)
    have hxr := x.2
    omega
  refine ⟨i, ℱ'.biUnion part, ⟨fun x hx y hy hxy ↦ ?_, ?_⟩, fun x hx ↦ ?_⟩
  · obtain ⟨S₁, hS₁, hx₁⟩ := Finset.mem_biUnion.mp hx
    obtain ⟨S₂, hS₂, hy₂⟩ := Finset.mem_biUnion.mp hy
    by_cases hS : S₁ = S₂
    · subst hS
      obtain ⟨s₁, hs₁, rfl⟩ := Finset.mem_map.mp hx₁
      obtain ⟨s₂, hs₂, rfl⟩ := Finset.mem_map.mp hy₂
      have hsne : s₁ ≠ s₂ := fun h ↦ hxy (congrArg _ h)
      exact (SimpleGraph.kneserGraphMap (embOf S₁) r).map_adj_iff.mpr
        ((hfam_spec S₁).1.isClique hs₁ hs₂ hsne)
    · rw [SimpleGraph.kneserGraph_adj_iff_disjoint hr]
      have hdisjS : Disjoint S₁.1 S₂.1 := (hℱ'.isClique hS₁ hS₂ hS).2
      exact hdisjS.mono (hpart_sub hx₁) (hpart_sub hy₂)
  · rw [Finset.card_biUnion hdisj_part]
    calc ∑ S ∈ ℱ', (part S).card
        = ∑ S ∈ ℱ', (famOf S).card := Finset.sum_congr rfl fun S _ ↦ Finset.card_map _
      _ = ∑ _S ∈ ℱ', b := Finset.sum_congr rfl fun S _ ↦ (hfam_spec S).1.card_eq
      _ = ℱ'.card * b := by simp
      _ = a * b := by rw [hℱ'.card_eq]
  · obtain ⟨S, hS, hxS⟩ := Finset.mem_biUnion.mp hx
    obtain ⟨s, hs, rfl⟩ := Finset.mem_map.mp hxS
    exact ((hfam_spec S).2 s hs).trans (hc' S hS)

/-- **Alon–Frankl–Lovász for `k = 2^e`**: for `1 ≤ e`, `1 ≤ r`, `1 ≤ t`, and
`2^e * r + (t - 1) * (2^e - 1) ≤ Fintype.card V`, every `t`-coloring of
`{s : Finset V // s.card = r}` admits a monochromatic `2^e`-clique in `SimpleGraph.kneserGraph V r`
under standard Lean axioms. -/
theorem alonFranklLovasz_pow_two {V : Type*} [Fintype V] {e r t : ℕ}
    (he : 1 ≤ e) (hr : 1 ≤ r) (ht : 1 ≤ t)
    (hn : 2 ^ e * r + (t - 1) * (2 ^ e - 1) ≤ Fintype.card V)
    (c : {s : Finset V // s.card = r} → Fin t) :
    ∃ (i : Fin t) (ℱ : Finset {s : Finset V // s.card = r}),
      (SimpleGraph.kneserGraph V r).IsNClique (2 ^ e) ℱ ∧ ∀ s ∈ ℱ, c s = i := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' he
  have hind : ∀ (d : ℕ) {r : ℕ}, 1 ≤ r →
      2 ^ (d + 1) * r + (t - 1) * (2 ^ (d + 1) - 1) ≤ Fintype.card V →
      ∀ c : {s : Finset V // s.card = r} → Fin t,
        ∃ (i : Fin t) (ℱ : Finset {s : Finset V // s.card = r}),
          (SimpleGraph.kneserGraph V r).IsNClique (2 ^ (d + 1)) ℱ ∧ ∀ s ∈ ℱ, c s = i := by
    intro d
    induction d with
    | zero =>
      intro r hr hn' c'
      simpa using alonFranklLovasz_two hr ht (by simpa using hn') c'
    | succ d ih =>
      intro r hr hn' c'
      have hpow : 2 ^ (d + 1 + 1) = 2 ^ (d + 1) * 2 := by rw [pow_succ]
      rw [hpow] at hn' ⊢
      have ha_pos : 1 ≤ 2 ^ (d + 1) := Nat.one_le_pow _ _ (by omega)
      refine alonFranklLovasz_uniform_mul hr ?_ ?_ c'
      · intro c''
        refine ih (r := 2 * r + (t - 1) * (2 - 1)) (by omega) ?_ c''
        rwa [mul_kneser_threshold_eq ha_pos (by omega)]
      · intro cS
        exact alonFranklLovasz_two hr ht (by simp) cS
  exact hind d hr hn c

/-- **Nonuniform-to-uniform reduction**: given `1 ≤ r`, `1 ≤ t`, `k : Fin t → ℕ` with
`∀ i, 1 ≤ k i`, and `M := Finset.univ.sup k`, if
`M * (r - 1) + 1 + ∑ i : Fin t, (k i - 1) ≤ Fintype.card V` and uniform AFL holds at `(M, r, t)`
on `Fin (M * r + (t - 1) * (M - 1))` whenever `2 ≤ M`, then every `t`-coloring of
`{s : Finset V // s.card = r}` admits some color `i` with a monochromatic `(k i)`-clique in
`SimpleGraph.kneserGraph V r`. -/
theorem alonFranklLovasz_of_uniform {V : Type*} [Fintype V] {r t : ℕ}
    (hr : 1 ≤ r) (ht : 1 ≤ t) (k : Fin t → ℕ) (hk : ∀ i, 1 ≤ k i)
    (hn : Finset.univ.sup k * (r - 1) + 1 + ∑ i : Fin t, (k i - 1) ≤ Fintype.card V)
    (hunif : 2 ≤ Finset.univ.sup k →
      ∀ c' : {s : Finset (Fin (Finset.univ.sup k * r +
          (t - 1) * (Finset.univ.sup k - 1))) // s.card = r} → Fin t,
        ∃ (i : Fin t) (ℱ : Finset {s : Finset (Fin (Finset.univ.sup k * r +
            (t - 1) * (Finset.univ.sup k - 1))) // s.card = r}),
          (SimpleGraph.kneserGraph (Fin (Finset.univ.sup k * r +
              (t - 1) * (Finset.univ.sup k - 1))) r).IsNClique (Finset.univ.sup k) ℱ ∧
            ∀ s ∈ ℱ, c' s = i)
    (c : {s : Finset V // s.card = r} → Fin t) :
    ∃ (i : Fin t) (ℱ : Finset {s : Finset V // s.card = r}),
      (SimpleGraph.kneserGraph V r).IsNClique (k i) ℱ ∧ ∀ s ∈ ℱ, c s = i := by
  classical
  set M := Finset.univ.sup k
  have hkM : ∀ i : Fin t, k i ≤ M := fun i ↦ Finset.le_sup (Finset.mem_univ i)
  have hM1 : 1 ≤ M := (hk ⟨0, ht⟩).trans (hkM ⟨0, ht⟩)
  by_cases hM2 : 2 ≤ M
  · let W := V ⊕ Σ i : Fin t, Fin (M - k i)
    have hsum_eq : ∑ i : Fin t, (k i - 1) + ∑ i : Fin t, (M - k i) = t * (M - 1) := by
      rw [← Finset.sum_add_distrib]
      have hterm : ∀ i ∈ (Finset.univ : Finset (Fin t)), (k i - 1) + (M - k i) = M - 1 := by
        intro i _
        have h1 := hk i
        have h2 := hkM i
        omega
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        smul_eq_mul]
    have hN_le : M * r + (t - 1) * (M - 1) ≤ Fintype.card W := by
      rw [Fintype.card_sum, Fintype.card_sigma]
      simp only [Fintype.card_fin]
      rw [← uniform_padding_threshold_eq hr ht hM1, ← hsum_eq]
      omega
    let padFibers (s : {s : Finset W // s.card = r}) : Finset (Fin t) :=
      Finset.univ.filter (fun i ↦ ∃ j : Fin (M - k i), Sum.inr ⟨i, j⟩ ∈ s.1)
    have hpre_card {s : {s : Finset W // s.card = r}} (hpad : ¬ (padFibers s).Nonempty) :
        (s.1.preimage Sum.inl (fun _ _ _ _ h ↦ Sum.inl.inj h)).card = r := by
      have hsub : ∀ x ∈ s.1, x ∈ Set.range Sum.inl := by
        intro x hx
        cases x with
        | inl v => exact ⟨v, rfl⟩
        | inr p =>
          exfalso
          apply hpad
          exact ⟨p.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, p.2, hx⟩⟩
      rw [Finset.card_preimage s.1 Sum.inl (fun _ _ _ _ h ↦ Sum.inl.inj h),
        Finset.filter_eq_self.mpr hsub, s.2]
    let cW : {s : Finset W // s.card = r} → Fin t := fun s ↦
      if hpad : (padFibers s).Nonempty then (padFibers s).min' hpad
      else c ⟨s.1.preimage Sum.inl (fun _ _ _ _ h ↦ Sum.inl.inj h), hpre_card hpad⟩
    obtain ⟨i, ℱW, hℱW, hcW⟩ :=
      exists_isNClique_kneserGraph_of_card_le hN_le (hunif hM2) cW
    let ℱ_orig := ℱW.filter (fun s ↦ ¬ (padFibers s).Nonempty)
    let ℱ_pad := ℱW.filter (fun s ↦ (padFibers s).Nonempty)
    have hpad_ex : ∀ s ∈ ℱ_pad, ∃ j : Fin (M - k i), Sum.inr ⟨i, j⟩ ∈ s.1 := by
      intro s hs
      have hsW : s ∈ ℱW := (Finset.mem_filter.mp hs).1
      have hne : (padFibers s).Nonempty := (Finset.mem_filter.mp hs).2
      have hcol : cW s = i := hcW s hsW
      dsimp only [cW] at hcol
      rw [dite_eq_left hne] at hcol
      have himem : i ∈ padFibers s := hcol ▸ Finset.min'_mem (padFibers s) hne
      exact (Finset.mem_filter.mp himem).2
    have hpad_card : ℱ_pad.card ≤ M - k i := by
      let idx : ℱ_pad → Fin (M - k i) := fun s ↦ (hpad_ex s.1 s.2).choose
      have hinj : Function.Injective idx := by
        intro s₁ s₂ heq
        by_contra hne
        have hne1 : s₁.1 ≠ s₂.1 := fun h ↦ hne (Subtype.ext h)
        have hdisj : Disjoint s₁.1.1 s₂.1.1 :=
          (hℱW.isClique (Finset.mem_filter.mp s₁.2).1 (Finset.mem_filter.mp s₂.2).1 hne1).2
        have h1 : Sum.inr ⟨i, idx s₁⟩ ∈ s₁.1.1 := (hpad_ex s₁.1 s₁.2).choose_spec
        have h2 : Sum.inr ⟨i, idx s₁⟩ ∈ s₂.1.1 := heq ▸ (hpad_ex s₂.1 s₂.2).choose_spec
        exact absurd h2 (Finset.disjoint_left.mp hdisj h1)
      simpa [Fintype.card_fin] using Fintype.card_le_of_injective idx hinj
    have hsplit : ℱ_pad.card + ℱ_orig.card = M := by
      rw [← hℱW.card_eq]
      exact Finset.card_filter_add_card_filter_not (s := ℱW)
        (p := fun s ↦ (padFibers s).Nonempty)
    have horig_ge : k i ≤ ℱ_orig.card := by
      have hki := hkM i
      omega
    obtain ⟨ℱ₀, hℱ₀sub, hℱ₀card⟩ := Finset.exists_subset_card_eq horig_ge
    let ιV : V ↪ W := ⟨Sum.inl, Sum.inl_injective⟩
    let g := SimpleGraph.kneserGraphMap ιV r
    let ℱ : Finset {s : Finset V // s.card = r} := Finset.univ.filter (fun u ↦ g u ∈ ℱ₀)
    have hmap_eq : ℱ.map g.toEmbedding = ℱ₀ := by
      ext s
      simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
        RelEmbedding.coe_toEmbedding, ℱ]
      constructor
      · rintro ⟨u, hu, rfl⟩
        exact hu
      · intro hs
        have hne : ¬ (padFibers s).Nonempty := (Finset.mem_filter.mp (hℱ₀sub hs)).2
        let u : {u : Finset V // u.card = r} :=
          ⟨s.1.preimage Sum.inl (fun _ _ _ _ h ↦ Sum.inl.inj h), hpre_card hne⟩
        have hgu : g u = s := by
          ext x
          change x ∈ u.1.map ιV ↔ x ∈ s.1
          rw [Finset.mem_map]
          constructor
          · rintro ⟨v, hv, rfl⟩
            dsimp only [u] at hv
            exact Finset.mem_preimage.mp hv
          · intro hx
            cases x with
            | inl v => exact ⟨v, by dsimp only [u]; exact Finset.mem_preimage.mpr hx, rfl⟩
            | inr p => exact absurd ⟨p.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, p.2, hx⟩⟩ hne
        exact ⟨u, hgu ▸ hs, hgu⟩
    refine ⟨i, ℱ, ⟨fun u hu v hv huv ↦ ?_, ?_⟩, fun u hu ↦ ?_⟩
    · have hgu : g u ∈ ℱW := (Finset.mem_filter.mp (hℱ₀sub (Finset.mem_filter.mp hu).2)).1
      have hgv : g v ∈ ℱW := (Finset.mem_filter.mp (hℱ₀sub (Finset.mem_filter.mp hv).2)).1
      exact g.map_adj_iff.mp (hℱW.isClique hgu hgv (fun h ↦ huv (g.injective h)))
    · rw [← Finset.card_map (f := g.toEmbedding), hmap_eq, hℱ₀card]
    · have hg_mem : g u ∈ ℱW := (Finset.mem_filter.mp (hℱ₀sub (Finset.mem_filter.mp hu).2)).1
      have hcol : cW (g u) = i := hcW (g u) hg_mem
      have hpad_empty : ¬ (padFibers (g u)).Nonempty := by
        rintro ⟨j, hj⟩
        obtain ⟨l, hl⟩ := (Finset.mem_filter.mp hj).2
        rw [SimpleGraph.kneserGraphMap_apply_val, Finset.mem_map] at hl
        obtain ⟨_, _, hl'⟩ := hl
        cases hl'
      dsimp only [cW] at hcol
      rw [dite_eq_right hpad_empty] at hcol
      have hpre_eq : (⟨(g u).1.preimage Sum.inl (fun _ _ _ _ h ↦ Sum.inl.inj h),
          hpre_card hpad_empty⟩ : {s : Finset V // s.card = r}) = u := by
        ext v
        simp [g, ιV]
      rwa [hpre_eq] at hcol
  · have hMeq : M = 1 := by omega
    have hr_le : r ≤ Fintype.card V := by
      have h1 : M * (r - 1) + 1 = r := by rw [hMeq]; omega
      omega
    obtain ⟨s₀, _, hs₀⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset V)) (by simpa)
    let x₀ : {s : Finset V // s.card = r} := ⟨s₀, hs₀⟩
    have hk_eq : k (c x₀) = 1 := by
      have h1 := hk (c x₀)
      have h2 := hkM (c x₀)
      omega
    refine ⟨c x₀, {x₀}, ⟨fun a ha b hb hab ↦ ?_, by simp [hk_eq]⟩, fun a ha ↦ ?_⟩
    · simp only [Finset.coe_singleton, Set.mem_singleton_iff] at ha hb
      exact absurd (ha.trans hb.symm) hab
    · simp only [Finset.mem_singleton] at ha
      rw [ha]

/-- **Nonuniform Alon–Frankl–Lovász when `sup k = 2^e`**: for `1 ≤ e`, `1 ≤ r`, `1 ≤ t`,
`k : Fin t → ℕ` with `∀ i, 1 ≤ k i` and `Finset.univ.sup k = 2 ^ e`, if
`Finset.univ.sup k * (r - 1) + 1 + ∑ i : Fin t, (k i - 1) ≤ Fintype.card V`, then every
`t`-coloring of `{s : Finset V // s.card = r}` admits some color `i` with a monochromatic
`(k i)`-clique in `SimpleGraph.kneserGraph V r` under standard Lean axioms. -/
theorem alonFranklLovasz_of_pow_two {V : Type*} [Fintype V] {e r t : ℕ}
    (he : 1 ≤ e) (hr : 1 ≤ r) (ht : 1 ≤ t) (k : Fin t → ℕ) (hk : ∀ i, 1 ≤ k i)
    (hsup : Finset.univ.sup k = 2 ^ e)
    (hn : Finset.univ.sup k * (r - 1) + 1 + ∑ i : Fin t, (k i - 1) ≤ Fintype.card V)
    (c : {s : Finset V // s.card = r} → Fin t) :
    ∃ (i : Fin t) (ℱ : Finset {s : Finset V // s.card = r}),
      (SimpleGraph.kneserGraph V r).IsNClique (k i) ℱ ∧ ∀ s ∈ ℱ, c s = i := by
  refine alonFranklLovasz_of_uniform hr ht k hk hn (fun _ c' ↦ ?_) c
  have hle : 2 ^ e * r + (t - 1) * (2 ^ e - 1) ≤
      Fintype.card (Fin (Finset.univ.sup k * r + (t - 1) * (Finset.univ.sup k - 1))) := by
    rw [Fintype.card_fin, hsup]
  obtain ⟨i, ℱ, hℱ, hc⟩ := alonFranklLovasz_pow_two he hr ht hle c'
  rw [← hsup] at hℱ
  exact ⟨i, ℱ, hℱ, hc⟩

end Reductions

/-! ### 4. Sharpness Counterexamples (under standard Lean axioms) and Concrete Witnesses -/

section SharpnessAndWitnesses

/-- **Sharpness of the Alon–Frankl–Lovász vertex bound**: for `1 ≤ r`, `k : Fin t → ℕ` with
`∀ i, 2 ≤ k i`, and any color `i₀ : Fin t`, whenever
`n < k i₀ * r + ∑ i ∈ Finset.univ.erase i₀, (k i - 1)`, there exists a `t`-coloring of
`{s : Finset (Fin n) // s.card = r}` with NO monochromatic `(k i)`-clique in
`SimpleGraph.kneserGraph (Fin n) r` for any `i : Fin t`. -/
theorem exists_coloring_avoiding_cliques_of_lt {n r t : ℕ}
    (hr : 1 ≤ r) (k : Fin t → ℕ) (hk : ∀ i, 2 ≤ k i)
    (i₀ : Fin t) (hn : n < k i₀ * r + ∑ i ∈ Finset.univ.erase i₀, (k i - 1)) :
    ∃ c : {s : Finset (Fin n) // s.card = r} → Fin t,
      ∀ (i : Fin t) (ℱ : Finset {s : Finset (Fin n) // s.card = r}),
        ¬ ((SimpleGraph.kneserGraph (Fin n) r).IsNClique (k i) ℱ ∧ ∀ s ∈ ℱ, c s = i) := by
  classical
  set S := ∑ i ∈ Finset.univ.erase i₀, (k i - 1)
  have hcardS : Fintype.card (Σ i : (Finset.univ.erase i₀), Fin (k i.1 - 1)) = S := by
    rw [Fintype.card_sigma]
    simp only [Fintype.card_fin]
    exact Finset.sum_coe_sort (Finset.univ.erase i₀) (fun i ↦ k i - 1)
  let e : (Σ i : (Finset.univ.erase i₀), Fin (k i.1 - 1)) ≃ Fin S :=
    Fintype.equivFinOfCardEq hcardS
  let f : Fin n → Fin t := fun x ↦
    if h : x.1 < S then (e.symm ⟨x.1, h⟩).1.1 else i₀
  let c : {s : Finset (Fin n) // s.card = r} → Fin t := fun s ↦
    if h : ((s.1.image f).erase i₀).Nonempty then ((s.1.image f).erase i₀).min' h else i₀
  refine ⟨c, fun i ℱ ⟨hℱ, hcol⟩ ↦ ?_⟩
  have hpw : (ℱ : Set {s : Finset (Fin n) // s.card = r}).PairwiseDisjoint Subtype.val :=
    fun s hs u hu hsu ↦ (SimpleGraph.kneserGraph_adj_iff_disjoint hr s u).mp
      (hℱ.isClique hs hu hsu)
  by_cases hi₀ : i = i₀
  · have hsub : ℱ.biUnion Subtype.val ⊆ Finset.univ.filter (fun x : Fin n ↦ S ≤ x.1) := by
      intro x hx
      obtain ⟨s, hs, hxs⟩ := Finset.mem_biUnion.mp hx
      have hcs : c s = i₀ := hi₀ ▸ hcol s hs
      have hne : ¬ ((s.1.image f).erase i₀).Nonempty := by
        intro hne
        dsimp only [c] at hcs
        rw [dite_eq_left hne] at hcs
        have hmem : ((s.1.image f).erase i₀).min' hne ∈ (s.1.image f).erase i₀ :=
          Finset.min'_mem _ hne
        rw [hcs] at hmem
        exact (Finset.mem_erase.mp hmem).1 rfl
      have hfx : f x = i₀ := by
        by_contra hfx_ne
        exact hne ⟨f x, Finset.mem_erase.mpr ⟨hfx_ne, Finset.mem_image_of_mem f hxs⟩⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      by_contra hlt
      push Not at hlt
      dsimp only [f] at hfx
      rw [dite_eq_left hlt] at hfx
      exact (Finset.mem_erase.mp (e.symm ⟨x.1, hlt⟩).1.2).1 hfx
    have hbi_card : (ℱ.biUnion Subtype.val).card = k i₀ * r := by
      rw [Finset.card_biUnion hpw]
      calc ∑ s ∈ ℱ, s.1.card = ∑ _s ∈ ℱ, r := Finset.sum_congr rfl fun s _ ↦ s.2
        _ = ℱ.card * r := by simp
        _ = k i₀ * r := by rw [hℱ.card_eq, hi₀]
    have hfilt_card : (Finset.univ.filter (fun x : Fin n ↦ S ≤ x.1)).card ≤ n - S := by
      let g : Fin n → ℕ := fun x ↦ x.1 - S
      have hinj : Set.InjOn g (Finset.univ.filter (fun x : Fin n ↦ S ≤ x.1) : Set (Fin n)) := by
        intro x hx y hy hxy
        have hx' : S ≤ x.1 := (Finset.mem_filter.mp hx).2
        have hy' : S ≤ y.1 := (Finset.mem_filter.mp hy).2
        dsimp only [g] at hxy
        exact Fin.ext (by omega)
      have himg : ∀ x ∈ Finset.univ.filter (fun x : Fin n ↦ S ≤ x.1),
          g x ∈ Finset.range (n - S) := by
        intro x hx
        have hx' : S ≤ x.1 := (Finset.mem_filter.mp hx).2
        have hxn : x.1 < n := x.isLt
        rw [Finset.mem_range]
        dsimp only [g]
        omega
      simpa using Finset.card_le_card_of_injOn g himg hinj
    have hle : k i₀ * r ≤ n - S := by
      rw [← hbi_card]
      exact (Finset.card_le_card hsub).trans hfilt_card
    have hki := hk i₀
    have hpos : 0 < k i₀ * r := Nat.mul_pos (by omega) hr
    omega
  · have him : i ∈ Finset.univ.erase i₀ := Finset.mem_erase.mpr ⟨hi₀, Finset.mem_univ i⟩
    have hex_x : ∀ s ∈ ℱ, ∃ x ∈ s.1, f x = i := by
      intro s hs
      have hcs : c s = i := hcol s hs
      have hne : ((s.1.image f).erase i₀).Nonempty := by
        by_contra hne
        dsimp only [c] at hcs
        rw [dite_eq_right hne] at hcs
        exact hi₀ hcs.symm
      dsimp only [c] at hcs
      rw [dite_eq_left hne] at hcs
      have hmem : ((s.1.image f).erase i₀).min' hne ∈ (s.1.image f).erase i₀ :=
        Finset.min'_mem _ hne
      rw [hcs] at hmem
      obtain ⟨x, hx, hfx⟩ := Finset.mem_image.mp (Finset.mem_erase.mp hmem).2
      exact ⟨x, hx, hfx⟩
    let B := Finset.univ.filter (fun x : Fin n ↦ f x = i)
    have hℱ_le_B : ℱ.card ≤ B.card := by
      let pick : {s // s ∈ ℱ} → Fin n := fun s ↦ (hex_x s.1 s.2).choose
      have hinj : Function.Injective pick := by
        intro s₁ s₂ heq
        by_contra hne
        have hne1 : s₁.1 ≠ s₂.1 := fun h ↦ hne (Subtype.ext h)
        have hdisj : Disjoint s₁.1.1 s₂.1.1 := hpw s₁.2 s₂.2 hne1
        have h1 : pick s₁ ∈ s₁.1.1 := (hex_x s₁.1 s₁.2).choose_spec.1
        have h2 : pick s₁ ∈ s₂.1.1 := heq ▸ (hex_x s₂.1 s₂.2).choose_spec.1
        exact absurd h2 (Finset.disjoint_left.mp hdisj h1)
      have hmemB : ∀ s ∈ (Finset.univ : Finset {s // s ∈ ℱ}), pick s ∈ B := fun s _ ↦
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hex_x s.1 s.2).choose_spec.2⟩
      have hle := Finset.card_le_card_of_injOn pick hmemB (fun s₁ _ s₂ _ h ↦ hinj h)
      simpa using hle
    have hB_le : B.card ≤ k i - 1 := by
      have hlt_of_mem : ∀ x ∈ B, x.1 < S := by
        intro x hx
        have hfx : f x = i := (Finset.mem_filter.mp hx).2
        by_contra hle
        dsimp only [f] at hfx
        rw [dite_eq_right hle] at hfx
        exact hi₀ hfx.symm
      have he_fst : ∀ (x : Fin n) (hx : x.1 < S), f x = i → (e.symm ⟨x.1, hx⟩).1 = ⟨i, him⟩ := by
        intro x hx hfx
        dsimp only [f] at hfx
        rw [dite_eq_left hx] at hfx
        exact Subtype.ext hfx
      let toIdx : {x : Fin n // x ∈ B} → Fin (k i - 1) := fun x ↦
        Fin.cast (congrArg (fun j : (Finset.univ.erase i₀) ↦ k j.1 - 1)
          (he_fst x.1 (hlt_of_mem x.1 x.2) (Finset.mem_filter.mp x.2).2))
          (e.symm ⟨x.1.1, hlt_of_mem x.1 x.2⟩).2
      have hinj : Function.Injective toIdx := by
        intro x y hxy
        have hxlt := hlt_of_mem x.1 x.2
        have hylt := hlt_of_mem y.1 y.2
        have hfx := (Finset.mem_filter.mp x.2).2
        have hfy := (Finset.mem_filter.mp y.2).2
        have hfst : (e.symm ⟨x.1.1, hxlt⟩).1 = (e.symm ⟨y.1.1, hylt⟩).1 :=
          (he_fst x.1 hxlt hfx).trans (he_fst y.1 hylt hfy).symm
        have hval : (e.symm ⟨x.1.1, hxlt⟩).2.1 = (e.symm ⟨y.1.1, hylt⟩).2.1 := by
          simpa [toIdx] using congrArg Fin.val hxy
        have hsig : e.symm ⟨x.1.1, hxlt⟩ = e.symm ⟨y.1.1, hylt⟩ := by
          rcases hx_e : e.symm ⟨x.1.1, hxlt⟩ with ⟨a, b⟩
          rcases hy_e : e.symm ⟨y.1.1, hylt⟩ with ⟨a', b'⟩
          rw [hx_e, hy_e] at hfst hval
          subst hfst
          exact congrArg (Sigma.mk a) (Fin.ext hval)
        have hin := congrArg Fin.val (e.symm.injective hsig)
        exact Subtype.ext (Fin.ext hin)
      simpa [Fintype.card_fin] using Fintype.card_le_of_injective toIdx hinj
    have hki := hk i
    have hcard_ℱ := hℱ.card_eq
    omega

/-- Concrete positive witness: every `2`-coloring of `2`-subsets of `Fin 5` contains a
monochromatic `2`-clique in `SimpleGraph.kneserGraph (Fin 5) 2` (under standard Lean axioms). -/
theorem alonFranklLovasz_fin_five_two_two
    (c : {s : Finset (Fin 5) // s.card = 2} → Fin 2) :
    ∃ (i : Fin 2) (ℱ : Finset {s : Finset (Fin 5) // s.card = 2}),
      (SimpleGraph.kneserGraph (Fin 5) 2).IsNClique (![2, 2] i) ℱ ∧ ∀ s ∈ ℱ, c s = i := by
  have hsup : Finset.univ.sup (![2, 2] : Fin 2 → ℕ) = 2 ^ 1 := by decide
  exact alonFranklLovasz_of_pow_two (e := 1) (r := 2) (t := 2) (by omega) (by omega) (by omega)
    ![2, 2] (fun i ↦ by fin_cases i <;> decide) hsup (by decide) c

/-- Concrete sharpness witness: there exists a `2`-coloring of `2`-subsets of `Fin 4` avoiding
monochromatic `2`-cliques in `SimpleGraph.kneserGraph (Fin 4) 2`. -/
theorem exists_coloring_avoiding_cliques_fin_four_two_two :
    ∃ c : {s : Finset (Fin 4) // s.card = 2} → Fin 2,
      ∀ (i : Fin 2) (ℱ : Finset {s : Finset (Fin 4) // s.card = 2}),
        ¬ ((SimpleGraph.kneserGraph (Fin 4) 2).IsNClique (![2, 2] i) ℱ ∧ ∀ s ∈ ℱ, c s = i) :=
  exists_coloring_avoiding_cliques_of_lt (n := 4) (r := 2) (t := 2) (by omega)
    ![2, 2] (fun i ↦ by fin_cases i <;> decide) 0 (by decide)

/-- Concrete nonuniform `2^e` positive witness: every `2`-coloring of `2`-subsets of `Fin 9`
contains either a color-`0` `4`-clique or a color-`1` `2`-clique in
`SimpleGraph.kneserGraph (Fin 9) 2` (under standard Lean axioms). -/
theorem alonFranklLovasz_fin_nine_four_two
    (c : {s : Finset (Fin 9) // s.card = 2} → Fin 2) :
    ∃ (i : Fin 2) (ℱ : Finset {s : Finset (Fin 9) // s.card = 2}),
      (SimpleGraph.kneserGraph (Fin 9) 2).IsNClique (![4, 2] i) ℱ ∧ ∀ s ∈ ℱ, c s = i := by
  have hsup : Finset.univ.sup (![4, 2] : Fin 2 → ℕ) = 2 ^ 2 := by decide
  exact alonFranklLovasz_of_pow_two (e := 2) (r := 2) (t := 2) (by omega) (by omega) (by omega)
    ![4, 2] (fun i ↦ by fin_cases i <;> decide) hsup (by decide) c

/-- Concrete nonuniform sharpness witness: there exists a `2`-coloring of `2`-subsets of `Fin 8`
with neither a color-`0` `4`-clique nor a color-`1` `2`-clique in
`SimpleGraph.kneserGraph (Fin 8) 2`. -/
theorem exists_coloring_avoiding_cliques_fin_eight_four_two :
    ∃ c : {s : Finset (Fin 8) // s.card = 2} → Fin 2,
      ∀ (i : Fin 2) (ℱ : Finset {s : Finset (Fin 8) // s.card = 2}),
        ¬ ((SimpleGraph.kneserGraph (Fin 8) 2).IsNClique (![4, 2] i) ℱ ∧ ∀ s ∈ ℱ, c s = i) :=
  exists_coloring_avoiding_cliques_of_lt (n := 8) (r := 2) (t := 2) (by omega)
    ![4, 2] (fun i ↦ by fin_cases i <;> decide) 0 (by decide)

/-- Concrete `r = 1` witness: every `2`-coloring of `1`-subsets of `Fin 4` contains either a
color-`0` `3`-clique or a color-`1` `2`-clique in `SimpleGraph.kneserGraph (Fin 4) 1`. -/
theorem alonFranklLovasz_fin_four_r_one
    (c : {s : Finset (Fin 4) // s.card = 1} → Fin 2) :
    ∃ (i : Fin 2) (ℱ : Finset {s : Finset (Fin 4) // s.card = 1}),
      (SimpleGraph.kneserGraph (Fin 4) 1).IsNClique (![3, 2] i) ℱ ∧ ∀ s ∈ ℱ, c s = i :=
  alonFranklLovasz_of_r_eq_one (by omega) ![3, 2] (fun i ↦ by fin_cases i <;> decide)
    (by decide) c

end SharpnessAndWitnesses

end Finset
