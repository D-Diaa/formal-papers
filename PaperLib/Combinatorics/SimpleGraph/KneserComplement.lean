/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import PaperLib.Combinatorics.Hypergraph.EquitablePartition
public import PaperLib.Combinatorics.SimpleGraph.Kneser

import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Kneser Complements: Chromatic Number and Maximum Independent-Set Packings

This module develops the extremal and chromatic theory of complements of Kneser graphs
`(SimpleGraph.kneserGraph V k)ᶜ` via Baranyai's equitable hypergraph partition theorem, proved
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Adjacency, matchings, independence number, and clique number**:
   distinct `k`-subsets in `(kneserGraph V k)ᶜ` are adjacent if and only if they intersect;
   independent sets in `(kneserGraph V k)ᶜ` correspond bijectively to pairwise-disjoint hyperedge
   matchings (`Finset.IsMatching`), with `((kneserGraph V k)ᶜ).indepNum = Fintype.card V / k` for
   `1 ≤ k` and `((kneserGraph V k)ᶜ).cliqueNum = (Fintype.card V - 1).choose (k - 1)` for
   `2 * k ≤ Fintype.card V`.
2. **Maximum independent-set packings**
   (`PaperLib.SimpleGraph.exists_pairwiseDisjoint_isNIndepSet_compl_kneserGraph`):
   for `1 ≤ k ≤ Fintype.card V` and `l = Fintype.card V / k`, every
   `m ≤ (Fintype.card V).choose k / l` admits `m` pairwise-disjoint maximum independent sets of
   cardinality `l` in `(kneserGraph V k)ᶜ`.
3. **Brouwer–Schrijver / Baranyai chromatic number formula**
   (`PaperLib.SimpleGraph.chromaticNumber_compl_kneserGraph`,
   `PaperLib.SimpleGraph.chromaticNumber_toNat_compl_kneserGraph`):
   for `1 ≤ k ≤ Fintype.card V` and `l = Fintype.card V / k`,
   `((kneserGraph V k)ᶜ).chromaticNumber = (((Fintype.card V).choose k + l - 1) / l : ℕ)` and
   `((kneserGraph V k)ᶜ).chromaticNumber.toNat = ((Fintype.card V).choose k + l - 1) / l`, matching
   the real ceiling quotient `⌈((Fintype.card V).choose k : ℝ) / (l : ℕ)⌉₊`.
4. **Concrete evaluations and `k = 0` boundary sharpness**:
   exact evaluations on `(4, 2)` (`K_4` `1`-factorization), `(5, 2)` (complement of the Petersen
   graph / line graph `L(K_5)`), and `(7, 3)` (`17` disjoint maximum independent sets of size `2`
   plus a remainder singleton, giving `χ = 18`), together with the `k = 0` boundary witness where
   `α = χ = 1` whereas totalized natural-number division evaluates
   `(n.choose 0 + n / 0 - 1) / (n / 0)` to `0`.

## Main results

- `PaperLib.SimpleGraph.compl_kneserGraph_adj_iff`,
  `PaperLib.SimpleGraph.compl_kneserGraph_adj_iff_inter_nonempty`,
  `PaperLib.SimpleGraph.isIndepSet_compl_kneserGraph_iff_pairwiseDisjoint`,
  `PaperLib.SimpleGraph.isIndepSet_compl_kneserGraph_finset_iff_isMatching`,
  `PaperLib.SimpleGraph.isIndepSet_compl_kneserGraph_finset_iff_forall_memberDeg_le_one`:
  adjacency and hypergraph-matching characterizations of independent sets in `(kneserGraph V k)ᶜ`.
- `PaperLib.SimpleGraph.indepNum_compl_kneserGraph`,
  `PaperLib.SimpleGraph.one_le_indepNum_compl_kneserGraph`,
  `PaperLib.SimpleGraph.indepNum_compl_kneserGraph_fin`,
  `PaperLib.SimpleGraph.cliqueNum_compl_kneserGraph`,
  `PaperLib.SimpleGraph.cliqueNum_compl_kneserGraph_fin`: exact independence and clique numbers of
  `(kneserGraph V k)ᶜ`.
- `PaperLib.SimpleGraph.exists_pairwiseDisjoint_isNIndepSet_compl_kneserGraph`,
  `PaperLib.SimpleGraph.exists_pairwiseDisjoint_isNIndepSet_compl_kneserGraph_fin`: packings of `m`
  pairwise-disjoint maximum independent sets in `(kneserGraph V k)ᶜ`.
- `PaperLib.SimpleGraph.colorable_compl_kneserGraph`,
  `PaperLib.SimpleGraph.chromaticNumber_compl_kneserGraph`,
  `PaperLib.SimpleGraph.chromaticNumber_toNat_compl_kneserGraph`,
  `PaperLib.SimpleGraph.chromaticNumber_compl_kneserGraph_fin`,
  `PaperLib.SimpleGraph.chromaticNumber_toNat_compl_kneserGraph_fin`,
  `PaperLib.SimpleGraph.chromaticNumber_toNat_compl_kneserGraph_eq_natCeil`,
  `PaperLib.SimpleGraph.chromaticNumber_toNat_compl_kneserGraph_fin_eq_natCeil`:
  Brouwer–Schrijver / Baranyai chromatic number formulas in `ℕ∞`, `ℕ`, and `⌈·⌉₊` over `ℝ`.
- `PaperLib.SimpleGraph.compl_kneserGraph_fin_four_two_invariants`,
  `PaperLib.SimpleGraph.compl_kneserGraph_fin_five_two_invariants`,
  `PaperLib.SimpleGraph.compl_kneserGraph_fin_seven_three_invariants`,
  `PaperLib.SimpleGraph.compl_kneserGraph_zero_invariants_and_div_guard`: concrete `(4, 2)`,
  `(5, 2)`, and `(7, 3)` witnesses and `k = 0` guard sharpness.

## References

- P. Erdős, C. Ko, and R. Rado, *Intersection theorems for systems of finite sets*,
  The Quarterly Journal of Mathematics **12** (1961), 313–320, doi:10.1093/qmath/12.1.313.
- Zs. Baranyai, *On the factorization of the complete uniform hypergraph*, in *Infinite and
  Finite Sets* (Keszthely, 1973), Colloq. Math. Soc. János Bolyai **10** (1975), 91–108.
- L. Lovász, *Kneser's conjecture, chromatic number, and homotopy*, Journal of Combinatorial
  Theory, Series A **25** (1978), 319–324, doi:10.1016/0097-3165(78)90022-5.
- A. E. Brouwer and A. Schrijver, *Uniform hypergraphs*, in *Packing and Covering in
  Combinatorics*, Math. Centre Tracts **106**, Amsterdam, 1979, pp. 39–73.
- S. Jukna, *Extremal Combinatorics*, 2nd ed., Springer, 2011, doi:10.1007/978-3-642-17364-6.
- C. Godsil and K. Meagher, *Erdős–Ko–Rado Theorems: Algebraic Approaches*, Cambridge University
  Press, 2015, doi:10.1017/cbo9781316414958.

## Tags

simple graph, kneser graph, graph complement, chromatic number, independence number
-/

public section

open scoped Finset

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph

/-! ### 1. Adjacency, Independent Sets, and Independence/Clique Numbers of `(kneserGraph V k)ᶜ` -/

section KneserComplementBasic

variable {V : Type*}

/-- Two vertices `s, t` in `(kneserGraph V k)ᶜ` are adjacent if and only if `s ≠ t` and their
underlying `k`-subsets are not disjoint. -/
theorem compl_kneserGraph_adj_iff (k : ℕ) (s t : {s : Finset V // s.card = k}) :
    (kneserGraph V k)ᶜ.Adj s t ↔ s ≠ t ∧ ¬ Disjoint s.1 t.1 := by
  rw [compl_adj, kneserGraph_adj]
  exact ⟨fun ⟨hne, hn⟩ ↦ ⟨hne, fun hd ↦ hn ⟨hne, hd⟩⟩,
    fun ⟨hne, hnd⟩ ↦ ⟨hne, fun ⟨_, hd⟩ ↦ hnd hd⟩⟩

/-- Over a ground type with decidable equality, two vertices `s, t` in `(kneserGraph V k)ᶜ` are
adjacent if and only if `s ≠ t` and `(s.1 ∩ t.1).Nonempty`. -/
theorem compl_kneserGraph_adj_iff_inter_nonempty [DecidableEq V] (k : ℕ)
    (s t : {s : Finset V // s.card = k}) :
    (kneserGraph V k)ᶜ.Adj s t ↔ s ≠ t ∧ (s.1 ∩ t.1).Nonempty := by
  rw [compl_kneserGraph_adj_iff, Finset.not_disjoint_iff_nonempty_inter]

/-- A subset `ℐ : Set {s : Finset V // s.card = k}` is an independent set in `(kneserGraph V k)ᶜ`
if and only if its members have pairwise-disjoint underlying subsets. -/
theorem isIndepSet_compl_kneserGraph_iff_pairwiseDisjoint {k : ℕ}
    (ℐ : Set {s : Finset V // s.card = k}) :
    (kneserGraph V k)ᶜ.IsIndepSet ℐ ↔ ℐ.PairwiseDisjoint Subtype.val := by
  rw [isIndepSet_compl, isClique_iff]
  exact ⟨fun h _ hs _ ht hne ↦ (h hs ht hne).2, fun h _ hs _ ht hne ↦ ⟨hne, h hs ht hne⟩⟩

/-- A finset `ℐ : Finset {s : Finset V // s.card = k}` is an independent set in
`(kneserGraph V k)ᶜ` if and only if the underlying set family
`ℐ.map ⟨Subtype.val, Subtype.val_injective⟩` is a hypergraph matching (`Finset.IsMatching`). -/
theorem isIndepSet_compl_kneserGraph_finset_iff_isMatching {k : ℕ}
    (ℐ : Finset {s : Finset V // s.card = k}) :
    (kneserGraph V k)ᶜ.IsIndepSet (ℐ : Set {s : Finset V // s.card = k}) ↔
      (ℐ.map ⟨Subtype.val, Subtype.val_injective⟩).IsMatching := by
  rw [isIndepSet_compl_kneserGraph_iff_pairwiseDisjoint, Finset.isMatching_iff]
  constructor
  · intro h E hE F hF hne
    rcases Finset.mem_map.mp hE with ⟨s, hs, rfl⟩
    rcases Finset.mem_map.mp hF with ⟨t, ht, rfl⟩
    exact h hs ht fun hst ↦ hne (congrArg Subtype.val hst)
  · intro h s hs t ht hne
    exact h s.1 (Finset.mem_map_of_mem _ hs) t.1 (Finset.mem_map_of_mem _ ht)
      (Subtype.val_injective.ne hne)

/-- Over a ground type with decidable equality, `ℐ : Finset {s : Finset V // s.card = k}` is an
independent set in `(kneserGraph V k)ᶜ` if and only if every vertex `x : V` has degree at most `1`
in `ℐ.map ⟨Subtype.val, Subtype.val_injective⟩`. -/
theorem isIndepSet_compl_kneserGraph_finset_iff_forall_memberDeg_le_one [DecidableEq V]
    {k : ℕ} (ℐ : Finset {s : Finset V // s.card = k}) :
    (kneserGraph V k)ᶜ.IsIndepSet (ℐ : Set {s : Finset V // s.card = k}) ↔
      ∀ x : V, (ℐ.map ⟨Subtype.val, Subtype.val_injective⟩).memberDeg x ≤ 1 := by
  let ℬ := ℐ.map ⟨Subtype.val, Subtype.val_injective⟩
  have hsub : ℬ ⊆ (ℬ.biUnion id).powersetCard k := by
    intro E hE
    rcases Finset.mem_map.mp hE with ⟨s, _, rfl⟩
    exact Finset.mem_powersetCard.mpr
      ⟨fun x hx ↦ Finset.mem_biUnion.mpr ⟨s.1, hE, hx⟩, s.2⟩
  rw [isIndepSet_compl_kneserGraph_finset_iff_isMatching,
    ← Finset.forall_memberDeg_le_one_iff_isMatching hsub]
  refine ⟨fun h x ↦ ?_, fun h x _ ↦ h x⟩
  by_cases hx : x ∈ ℬ.biUnion id
  · exact h x hx
  · rw [Finset.memberDeg_eq_zero_iff.mpr hx]; omega

/-- **Exact independence number of Kneser complements**: for any finite type `V` and `1 ≤ k`,
`((kneserGraph V k)ᶜ).indepNum = Fintype.card V / k`. -/
theorem indepNum_compl_kneserGraph [Fintype V] {k : ℕ} (hk : 1 ≤ k) :
    (kneserGraph V k)ᶜ.indepNum = Fintype.card V / k := by
  rw [indepNum_compl, cliqueNum_kneserGraph hk]

/-- When `1 ≤ k ≤ Fintype.card V`, the Kneser complement `(kneserGraph V k)ᶜ` has independence
number `1 ≤ Fintype.card V / k`. -/
theorem one_le_indepNum_compl_kneserGraph [Fintype V] {k : ℕ} (hk : 1 ≤ k)
    (hkV : k ≤ Fintype.card V) :
    1 ≤ (kneserGraph V k)ᶜ.indepNum := by
  rw [indepNum_compl_kneserGraph hk]
  exact (Nat.le_div_iff_mul_le hk).mpr (by simpa using hkV)

/-- Specialization of `indepNum_compl_kneserGraph` to `Fin n`: for `1 ≤ k`,
`((kneserGraph (Fin n) k)ᶜ).indepNum = n / k`. -/
theorem indepNum_compl_kneserGraph_fin {n k : ℕ} (hk : 1 ≤ k) :
    (kneserGraph (Fin n) k)ᶜ.indepNum = n / k := by
  rw [indepNum_compl_kneserGraph hk, Fintype.card_fin]

/-- **Exact clique number of Kneser complements**: for `1 ≤ k` and `2 * k ≤ Fintype.card V`,
`((kneserGraph V k)ᶜ).cliqueNum = (Fintype.card V - 1).choose (k - 1)` by Erdős–Ko–Rado. -/
theorem cliqueNum_compl_kneserGraph [Fintype V] {k : ℕ} (hk : 1 ≤ k)
    (h2k : 2 * k ≤ Fintype.card V) :
    (kneserGraph V k)ᶜ.cliqueNum = (Fintype.card V - 1).choose (k - 1) := by
  rw [cliqueNum_compl, indepNum_kneserGraph hk h2k]

/-- Specialization of `cliqueNum_compl_kneserGraph` to `Fin n` when `1 ≤ k` and `2 * k ≤ n`. -/
theorem cliqueNum_compl_kneserGraph_fin {n k : ℕ} (hk : 1 ≤ k) (h2k : 2 * k ≤ n) :
    (kneserGraph (Fin n) k)ᶜ.cliqueNum = (n - 1).choose (k - 1) := by
  rw [cliqueNum_compl_kneserGraph hk (by simpa using h2k), Fintype.card_fin]

end KneserComplementBasic

/-! ### 2. Maximum Independent-Set Packings and Brouwer–Schrijver / Baranyai Chromatic Formula -/

section ChromaticAndPackingHelpers

/-- Lift a subfamily `ℬ ⊆ (Finset.univ : Finset V).powersetCard k` to a finset of vertices of
`kneserGraph V k`. -/
private def liftPowersetCard {V : Type*} [Fintype V] [DecidableEq V] (k : ℕ)
    (ℬ : Finset (Finset V)) : Finset {s : Finset V // s.card = k} :=
  Finset.univ.filter fun s ↦ s.1 ∈ ℬ

private lemma mem_liftPowersetCard_iff {V : Type*} [Fintype V] [DecidableEq V] {k : ℕ}
    (ℬ : Finset (Finset V)) (s : {s : Finset V // s.card = k}) :
    s ∈ liftPowersetCard k ℬ ↔ s.1 ∈ ℬ := by
  simp [liftPowersetCard]

private lemma map_val_liftPowersetCard {V : Type*} [Fintype V] [DecidableEq V] {k : ℕ}
    {ℬ : Finset (Finset V)} (hℬ : ℬ ⊆ (Finset.univ : Finset V).powersetCard k) :
    (liftPowersetCard k ℬ).map ⟨Subtype.val, Subtype.val_injective⟩ = ℬ := by
  ext E
  constructor
  · intro hE
    rcases Finset.mem_map.mp hE with ⟨s, hs, rfl⟩
    exact (mem_liftPowersetCard_iff ℬ s).mp hs
  · intro hE
    have hkE : #E = k := (Finset.mem_powersetCard.mp (hℬ hE)).2
    exact Finset.mem_map.mpr ⟨⟨E, hkE⟩, (mem_liftPowersetCard_iff ℬ ⟨E, hkE⟩).mpr hE, rfl⟩

private lemma card_liftPowersetCard {V : Type*} [Fintype V] [DecidableEq V] {k : ℕ}
    {ℬ : Finset (Finset V)} (hℬ : ℬ ⊆ (Finset.univ : Finset V).powersetCard k) :
    #(liftPowersetCard k ℬ) = #ℬ := by
  have h := congrArg Finset.card (map_val_liftPowersetCard hℬ)
  rwa [Finset.card_map] at h

private lemma disjoint_liftPowersetCard {V : Type*} [Fintype V] [DecidableEq V] (k : ℕ)
    {ℬ₁ ℬ₂ : Finset (Finset V)} (hd : Disjoint ℬ₁ ℬ₂) :
    Disjoint (liftPowersetCard k ℬ₁) (liftPowersetCard k ℬ₂) := by
  rw [Finset.disjoint_left]
  intro s hs₁ hs₂
  exact Finset.disjoint_left.mp hd ((mem_liftPowersetCard_iff ℬ₁ s).mp hs₁)
    ((mem_liftPowersetCard_iff ℬ₂ s).mp hs₂)

/-- Pigeonhole independence bound on proper colorings: if `G` is `C`-colorable on a finite vertex
type `W`, then `Fintype.card W ≤ C * G.indepNum`. -/
private lemma card_le_mul_indepNum_of_colorable {W : Type*} [Fintype W] {G : SimpleGraph W}
    {C : ℕ} (hcol : G.Colorable C) :
    Fintype.card W ≤ C * G.indepNum := by
  classical
  obtain ⟨f⟩ := hcol
  let fiber (c : Fin C) : Finset W := Finset.univ.filter fun v ↦ f v = c
  have hpart : (Finset.univ : Finset W) = Finset.univ.biUnion fiber := by
    ext v; simp [fiber]
  have hdisj : ((Finset.univ : Finset (Fin C)) : Set (Fin C)).PairwiseDisjoint fiber := by
    intro c₁ _ c₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro v hv₁ hv₂
    exact hne ((Finset.mem_filter.mp hv₁).2.symm.trans (Finset.mem_filter.mp hv₂).2)
  have hcard : Fintype.card W = ∑ c : Fin C, #(fiber c) := by
    rw [← Finset.card_univ, hpart, Finset.card_biUnion hdisj]
  rw [hcard]
  calc
    ∑ c : Fin C, #(fiber c) ≤ ∑ _c : Fin C, G.indepNum := by
      refine Finset.sum_le_sum fun c _ ↦ ?_
      have hind : G.IsIndepSet (fiber c : Set W) := by
        intro u hu v hv _ hadj
        exact f.valid hadj
          ((Finset.mem_filter.mp hu).2.trans (Finset.mem_filter.mp hv).2.symm)
      exact hind.card_le_indepNum
    _ = C * G.indepNum := by simp

/-- Partition of `(kneserGraph V k)ᶜ` into `c = N / l` maximum independent sets of size `l` and a
disjoint remainder independent set of size `N - c * l`. -/
private lemma exists_compl_kneserGraph_indep_partition {V : Type*} [Fintype V] [DecidableEq V]
    {k : ℕ} (hk : 1 ≤ k) (hkV : k ≤ Fintype.card V) :
    ∃ (ℐ : Fin (((Fintype.card V).choose k) / (Fintype.card V / k)) →
          Finset {s : Finset V // s.card = k})
      (ℛ : Finset {s : Finset V // s.card = k}),
      Pairwise (fun i j ↦ Disjoint (ℐ i) (ℐ j)) ∧
      (∀ i, Disjoint (ℐ i) ℛ) ∧
      Finset.univ.biUnion ℐ ∪ ℛ = Finset.univ ∧
      (∀ i, (kneserGraph V k)ᶜ.IsNIndepSet (Fintype.card V / k) (ℐ i)) ∧
      (kneserGraph V k)ᶜ.IsIndepSet (ℛ : Set {s : Finset V // s.card = k}) ∧
      #ℛ = (Fintype.card V).choose k -
        (((Fintype.card V).choose k) / (Fintype.card V / k)) * (Fintype.card V / k) := by
  let S : Finset V := Finset.univ
  have hcardS : #S = Fintype.card V := Finset.card_univ
  let n := #S
  let l := n / k
  have hn1 : 1 ≤ n := by omega
  have hl1 : 1 ≤ l := (Nat.le_div_iff_mul_le hk).mpr (by simpa [n, hcardS] using hkV)
  have hlk : l * k ≤ n := Nat.div_mul_le_self n k
  let N := n.choose k
  let c := N / l
  let q := N - c * l
  have hq_lt : q < l := by
    dsimp only [q, c]
    have hdiv := Nat.div_add_mod N l
    have hmod := Nat.mod_lt N hl1
    have hcomm := Nat.mul_comm l (N / l)
    omega
  let a : Option (Fin c) → ℕ
    | some _ => l
    | none => q
  have hsum_a : ∑ x : Option (Fin c), a x = N := by
    rw [Fintype.sum_option]
    have hcl : c * l + q = N := Nat.add_sub_of_le (Nat.div_mul_le_self N l)
    simp [a, Nat.add_comm, hcl]
  obtain ⟨ℱ, hsubℱ, hdisjℱ, hcovℱ, hcardℱ, hdegℱ⟩ :=
    Finset.exists_equitable_powersetCard_partition S (by simpa [hcardS] using hkV) a hsum_a
  have hmatchℱ : ∀ x : Option (Fin c), (ℱ x).IsMatching := by
    intro x
    rw [← Finset.forall_memberDeg_le_one_iff_isMatching (hsubℱ x)]
    intro v hv
    have ha_le : a x * k ≤ n := by
      cases x with
      | some _ => exact hlk
      | none => exact (Nat.mul_le_mul_right k hq_lt.le).trans hlk
    calc
      (ℱ x).memberDeg v ≤ (a x * k + n - 1) / n := (hdegℱ hn1 x v hv).2
      _ ≤ ((n - 1) + n * 1) / n := Nat.div_le_div_right (by omega)
      _ = 1 := by rw [Nat.add_mul_div_left _ _ hn1, Nat.div_eq_of_lt (by omega), Nat.zero_add]
  let ℐ₀ : Fin c → Finset {s : Finset V // s.card = k} :=
    fun i ↦ liftPowersetCard k (ℱ (some i))
  let ℛ : Finset {s : Finset V // s.card = k} := liftPowersetCard k (ℱ none)
  have hcov : Finset.univ.biUnion ℐ₀ ∪ ℛ = Finset.univ := by
    ext s
    simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true, ℐ₀, ℛ,
      mem_liftPowersetCard_iff]
    have hs_mem : s.1 ∈ S.powersetCard k :=
      Finset.mem_powersetCard.mpr ⟨Finset.subset_univ s.1, s.2⟩
    rw [← hcovℱ, Finset.mem_biUnion] at hs_mem
    rcases hs_mem with ⟨x, _, hx⟩
    cases x with
    | some i => exact Or.inl ⟨i, hx⟩
    | none => exact Or.inr hx
  have hindℐ : ∀ i : Fin c, (kneserGraph V k)ᶜ.IsNIndepSet l (ℐ₀ i) := fun i ↦ by
    refine ⟨?_, ?_⟩
    · rw [isIndepSet_compl_kneserGraph_finset_iff_isMatching,
        map_val_liftPowersetCard (hsubℱ (some i))]
      exact hmatchℱ (some i)
    · rw [card_liftPowersetCard (hsubℱ (some i)), hcardℱ (some i)]
  have hindℛ : (kneserGraph V k)ᶜ.IsIndepSet (ℛ : Set {s : Finset V // s.card = k}) := by
    rw [isIndepSet_compl_kneserGraph_finset_iff_isMatching, map_val_liftPowersetCard (hsubℱ none)]
    exact hmatchℱ none
  have hcardℛ : #ℛ = q := by rw [card_liftPowersetCard (hsubℱ none), hcardℱ none]
  have hc_eq : c = ((Fintype.card V).choose k) / (Fintype.card V / k) := by
    simp only [c, N, l, n, hcardS]
  let e : Fin (((Fintype.card V).choose k) / (Fintype.card V / k)) ≃ Fin c := finCongr hc_eq.symm
  have hbi : Finset.univ.biUnion (fun i ↦ ℐ₀ (e i)) = Finset.univ.biUnion ℐ₀ := by
    ext s; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]; exact e.exists_congr_left
  refine ⟨fun i ↦ ℐ₀ (e i), ℛ,
    fun i₁ i₂ hne ↦ disjoint_liftPowersetCard k
      (hdisjℱ (Set.mem_univ _) (Set.mem_univ _) (by simp [e.injective.ne hne])),
    fun i ↦ disjoint_liftPowersetCard k (hdisjℱ (Set.mem_univ _) (Set.mem_univ _) (by simp)),
    by rw [hbi, hcov], fun i ↦ ?_, hindℛ, ?_⟩
  · simpa [l, n, hcardS] using hindℐ (e i)
  · simpa [q, c, N, l, n, hcardS] using hcardℛ

/-- Equivalence between integer ceiling division `(a + b - 1) / b` and `⌈(a : ℝ) / (b : ℕ)⌉₊`
for `1 ≤ b`. -/
private lemma natCeil_div_eq_add_sub_one_div (a : ℕ) {b : ℕ} (hb : 1 ≤ b) :
    ⌈(a : ℝ) / (b : ℕ)⌉₊ = (a + b - 1) / b := by
  have hb_pos : (0 : ℝ) < (b : ℕ) := Nat.cast_pos.mpr hb
  refine le_antisymm ?_ ?_
  · rw [Nat.ceil_le, div_le_iff₀ hb_pos]
    have hcell := (Nat.InDivCell.refl hb a).2
    rw [Nat.mul_comm] at hcell
    exact_mod_cast hcell
  · rw [Nat.div_le_iff_le_mul_add_pred hb]
    have hceil : (a : ℝ) / (b : ℕ) ≤ ⌈(a : ℝ) / (b : ℕ)⌉₊ := Nat.le_ceil _
    rw [div_le_iff₀ hb_pos] at hceil
    have hnat : a ≤ ⌈(a : ℝ) / (b : ℕ)⌉₊ * b := by exact_mod_cast hceil
    rw [Nat.mul_comm] at hnat
    omega

end ChromaticAndPackingHelpers

/-- **Maximum independent-set packing in Kneser complements.** Let `V` be a finite type and let
`1 ≤ k ≤ Fintype.card V`. Put `l = Fintype.card V / k`. For every
`m ≤ (Fintype.card V).choose k / l`, there exist `m` pairwise-disjoint independent sets in
`(kneserGraph V k)ᶜ`, each of maximum cardinality `l = ((kneserGraph V k)ᶜ).indepNum`. -/
theorem exists_pairwiseDisjoint_isNIndepSet_compl_kneserGraph {V : Type*} [Fintype V]
    {k : ℕ} (hk : 1 ≤ k) (hkV : k ≤ Fintype.card V) {m : ℕ}
    (hm : m ≤ ((Fintype.card V).choose k) / (Fintype.card V / k)) :
    ∃ ℐ : Fin m → Finset {s : Finset V // s.card = k},
      Pairwise (fun i j ↦ Disjoint (ℐ i) (ℐ j)) ∧
      ∀ i, (kneserGraph V k)ᶜ.IsNIndepSet (Fintype.card V / k) (ℐ i) := by
  classical
  obtain ⟨ℐ₀, _, hdisj, _, _, hind, _, _⟩ := exists_compl_kneserGraph_indep_partition hk hkV
  let emb : Fin m ↪ Fin (((Fintype.card V).choose k) / (Fintype.card V / k)) := Fin.castLEEmb hm
  exact ⟨fun i ↦ ℐ₀ (emb i), fun _ _ hne ↦ hdisj (emb.injective.ne hne), fun i ↦ hind (emb i)⟩

/-- Specialization of `exists_pairwiseDisjoint_isNIndepSet_compl_kneserGraph` to `Fin n`. -/
theorem exists_pairwiseDisjoint_isNIndepSet_compl_kneserGraph_fin {n k : ℕ}
    (hk : 1 ≤ k) (hkn : k ≤ n) {m : ℕ} (hm : m ≤ (n.choose k) / (n / k)) :
    ∃ ℐ : Fin m → Finset {s : Finset (Fin n) // s.card = k},
      Pairwise (fun i j ↦ Disjoint (ℐ i) (ℐ j)) ∧
      ∀ i, (kneserGraph (Fin n) k)ᶜ.IsNIndepSet (n / k) (ℐ i) := by
  have hkV : k ≤ Fintype.card (Fin n) := by simpa using hkn
  have hmV : m ≤ ((Fintype.card (Fin n)).choose k) / (Fintype.card (Fin n) / k) := by
    simpa using hm
  obtain ⟨ℐ, hdisj, hind⟩ := exists_pairwiseDisjoint_isNIndepSet_compl_kneserGraph hk hkV hmV
  exact ⟨ℐ, hdisj, fun i ↦ by simpa using hind i⟩

/-- For `1 ≤ k ≤ Fintype.card V`, the Kneser complement `(kneserGraph V k)ᶜ` is properly colorable
with `((Fintype.card V).choose k + (Fintype.card V / k) - 1) / (Fintype.card V / k)` colors. -/
theorem colorable_compl_kneserGraph {V : Type*} [Fintype V] {k : ℕ}
    (hk : 1 ≤ k) (hkV : k ≤ Fintype.card V) :
    (kneserGraph V k)ᶜ.Colorable
      (((Fintype.card V).choose k + (Fintype.card V / k) - 1) / (Fintype.card V / k)) := by
  classical
  let N := (Fintype.card V).choose k
  let l := Fintype.card V / k
  have hl1 : 1 ≤ l := (Nat.le_div_iff_mul_le hk).mpr (by simpa using hkV)
  let c := N / l
  obtain ⟨ℐ, ℛ, _, _, hcov, hindℐ, hindℛ, hcardℛ⟩ :=
    exists_compl_kneserGraph_indep_partition hk hkV
  by_cases hdvd : l ∣ N
  · have hq0 : N - c * l = 0 := by
      have hmul : c * l = N := Nat.div_mul_cancel hdvd
      omega
    have hℛ_emp : ℛ = ∅ := Finset.card_eq_zero.mp (hcardℛ.trans hq0)
    have hcov' : Finset.univ.biUnion ℐ = Finset.univ := by simpa [hℛ_emp] using hcov
    have hceil_eq : (N + l - 1) / l = c := Nat.ceil_div_eq_of_dvd hl1 hdvd
    rw [show ((Fintype.card V).choose k + (Fintype.card V / k) - 1) / (Fintype.card V / k) = c from
      hceil_eq]
    have hex : ∀ s : {s : Finset V // s.card = k}, ∃ i : Fin c, s ∈ ℐ i := fun s ↦ by
      have hs : s ∈ Finset.univ.biUnion ℐ := hcov' ▸ Finset.mem_univ s
      simpa using hs
    refine ⟨Coloring.mk (fun s ↦ (hex s).choose) fun {s t} hadj hcol_eq ↦ ?_⟩
    exact (hindℐ (hex s).choose).isIndepSet (hex s).choose_spec
      (hcol_eq ▸ (hex t).choose_spec) hadj.ne hadj
  · have hceil_eq : (N + l - 1) / l = c + 1 := Nat.InDivCell.bounds_of_not_dvd hl1 hdvd
    rw [show ((Fintype.card V).choose k + (Fintype.card V / k) - 1) / (Fintype.card V / k) = c + 1
      from hceil_eq]
    let part : Fin (c + 1) → Finset {s : Finset V // s.card = k} := Fin.lastCases ℛ ℐ
    have hind_part : ∀ j : Fin (c + 1),
        (kneserGraph V k)ᶜ.IsIndepSet (part j : Set {s : Finset V // s.card = k}) := by
      intro j
      refine Fin.lastCases ?_ ?_ j
      · simpa [part] using hindℛ
      · intro i; simpa [part] using (hindℐ i).isIndepSet
    have hex : ∀ s : {s : Finset V // s.card = k}, ∃ j : Fin (c + 1), s ∈ part j := fun s ↦ by
      have hs : s ∈ Finset.univ.biUnion ℐ ∪ ℛ := hcov ▸ Finset.mem_univ s
      rcases Finset.mem_union.mp hs with hI | hR
      · obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hI
        exact ⟨i.castSucc, by simpa [part] using hi⟩
      · exact ⟨Fin.last c, by simpa [part] using hR⟩
    refine ⟨Coloring.mk (fun s ↦ (hex s).choose) fun {s t} hadj hcol_eq ↦ ?_⟩
    exact hind_part (hex s).choose (hex s).choose_spec
      (hcol_eq ▸ (hex t).choose_spec) hadj.ne hadj

/-- **Brouwer–Schrijver / Baranyai chromatic number formula** (`ℕ∞` form): for any finite type `V`
and `1 ≤ k ≤ Fintype.card V`, putting `l = Fintype.card V / k`, the chromatic number of
`(kneserGraph V k)ᶜ` equals `(((Fintype.card V).choose k + l - 1) / l : ℕ)`. -/
theorem chromaticNumber_compl_kneserGraph {V : Type*} [Fintype V] {k : ℕ}
    (hk : 1 ≤ k) (hkV : k ≤ Fintype.card V) :
    (kneserGraph V k)ᶜ.chromaticNumber =
      ((((Fintype.card V).choose k + (Fintype.card V / k) - 1) /
        (Fintype.card V / k) : ℕ) : ℕ∞) := by
  let N := (Fintype.card V).choose k
  let l := Fintype.card V / k
  have hl1 : 1 ≤ l := (Nat.le_div_iff_mul_le hk).mpr (by simpa using hkV)
  refine le_antisymm (colorable_compl_kneserGraph hk hkV).chromaticNumber_le ?_
  rw [le_chromaticNumber_iff_colorable]
  intro m hm
  have hcard : N ≤ m * l := by
    have hbound := card_le_mul_indepNum_of_colorable hm
    rwa [card_finset_card_eq, indepNum_compl_kneserGraph hk] at hbound
  have hrew : N + l - 1 ≤ (l - 1) + l * m := by
    have hcomm : m * l = l * m := Nat.mul_comm m l
    omega
  calc
    (N + l - 1) / l ≤ ((l - 1) + l * m) / l := Nat.div_le_div_right hrew
    _ = m := by rw [Nat.add_mul_div_left _ _ hl1, Nat.div_eq_of_lt (by omega), Nat.zero_add]

/-- **Brouwer–Schrijver / Baranyai chromatic number formula** (`ℕ` form): for any finite type `V`
and `1 ≤ k ≤ Fintype.card V`, `((kneserGraph V k)ᶜ).chromaticNumber.toNat` equals
`((Fintype.card V).choose k + (Fintype.card V / k) - 1) / (Fintype.card V / k)`. -/
theorem chromaticNumber_toNat_compl_kneserGraph {V : Type*} [Fintype V] {k : ℕ}
    (hk : 1 ≤ k) (hkV : k ≤ Fintype.card V) :
    (kneserGraph V k)ᶜ.chromaticNumber.toNat =
      ((Fintype.card V).choose k + (Fintype.card V / k) - 1) / (Fintype.card V / k) := by
  rw [chromaticNumber_compl_kneserGraph hk hkV, ENat.toNat_natCast]

/-- Specialization of `chromaticNumber_compl_kneserGraph` to `Fin n` (`1 ≤ k ≤ n`). -/
theorem chromaticNumber_compl_kneserGraph_fin {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    (kneserGraph (Fin n) k)ᶜ.chromaticNumber =
      (((n.choose k + (n / k) - 1) / (n / k) : ℕ) : ℕ∞) := by
  rw [chromaticNumber_compl_kneserGraph hk (by simpa using hkn), Fintype.card_fin]

/-- Specialization of `chromaticNumber_toNat_compl_kneserGraph` to `Fin n` (`1 ≤ k ≤ n`). -/
theorem chromaticNumber_toNat_compl_kneserGraph_fin {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    (kneserGraph (Fin n) k)ᶜ.chromaticNumber.toNat =
      (n.choose k + (n / k) - 1) / (n / k) := by
  rw [chromaticNumber_toNat_compl_kneserGraph hk (by simpa using hkn), Fintype.card_fin]

/-- Real ceiling-quotient form of the Brouwer–Schrijver / Baranyai chromatic number formula: for
`1 ≤ k ≤ Fintype.card V` and `l = Fintype.card V / k`,
`((kneserGraph V k)ᶜ).chromaticNumber.toNat = ⌈((Fintype.card V).choose k : ℝ) / (l : ℕ)⌉₊`. -/
theorem chromaticNumber_toNat_compl_kneserGraph_eq_natCeil {V : Type*} [Fintype V] {k : ℕ}
    (hk : 1 ≤ k) (hkV : k ≤ Fintype.card V) :
    (kneserGraph V k)ᶜ.chromaticNumber.toNat =
      ⌈((Fintype.card V).choose k : ℝ) / (Fintype.card V / k : ℕ)⌉₊ := by
  have hl1 : 1 ≤ Fintype.card V / k := (Nat.le_div_iff_mul_le hk).mpr (by simpa using hkV)
  rw [chromaticNumber_toNat_compl_kneserGraph hk hkV, natCeil_div_eq_add_sub_one_div _ hl1]

/-- Real ceiling-quotient specialization on `Fin n` (`1 ≤ k ≤ n`):
`((kneserGraph (Fin n) k)ᶜ).chromaticNumber.toNat = ⌈(n.choose k : ℝ) / (n / k : ℕ)⌉₊`. -/
theorem chromaticNumber_toNat_compl_kneserGraph_fin_eq_natCeil {n k : ℕ}
    (hk : 1 ≤ k) (hkn : k ≤ n) :
    (kneserGraph (Fin n) k)ᶜ.chromaticNumber.toNat = ⌈(n.choose k : ℝ) / (n / k : ℕ)⌉₊ := by
  rw [chromaticNumber_toNat_compl_kneserGraph_eq_natCeil hk (by simpa using hkn), Fintype.card_fin]

/-! ### 3. Concrete Witnesses and `k = 0` Boundary Sharpness -/

/-- Concrete invariants for `(kneserGraph (Fin 4) 2)ᶜ` (`1`-factorization of `K_4`):
`6` vertices, independence number `2`, and chromatic number `3`. -/
theorem compl_kneserGraph_fin_four_two_invariants :
    Fintype.card {s : Finset (Fin 4) // s.card = 2} = 6 ∧
    (kneserGraph (Fin 4) 2)ᶜ.indepNum = 2 ∧
    (kneserGraph (Fin 4) 2)ᶜ.chromaticNumber = 3 ∧
    (kneserGraph (Fin 4) 2)ᶜ.chromaticNumber.toNat = 3 := by
  have hchi : ((Nat.choose 4 2 + (4 / 2) - 1) / (4 / 2) : ℕ) = 3 := by decide
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [card_finset_card_eq, Fintype.card_fin]; decide
  · rw [indepNum_compl_kneserGraph_fin (by decide)]
  · rw [chromaticNumber_compl_kneserGraph_fin (by decide) (by decide), hchi]; rfl
  · rw [chromaticNumber_toNat_compl_kneserGraph_fin (by decide) (by decide), hchi]

/-- Concrete invariants for `(kneserGraph (Fin 5) 2)ᶜ` (complement of the Petersen graph / line
graph `L(K_5)`): `10` vertices, independence number `2`, and chromatic number `5`. -/
theorem compl_kneserGraph_fin_five_two_invariants :
    Fintype.card {s : Finset (Fin 5) // s.card = 2} = 10 ∧
    (kneserGraph (Fin 5) 2)ᶜ.indepNum = 2 ∧
    (kneserGraph (Fin 5) 2)ᶜ.chromaticNumber = 5 ∧
    (kneserGraph (Fin 5) 2)ᶜ.chromaticNumber.toNat = 5 := by
  have hchi : ((Nat.choose 5 2 + (5 / 2) - 1) / (5 / 2) : ℕ) = 5 := by decide
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [card_finset_card_eq, Fintype.card_fin]; decide
  · rw [indepNum_compl_kneserGraph_fin (by decide)]
  · rw [chromaticNumber_compl_kneserGraph_fin (by decide) (by decide), hchi]; rfl
  · rw [chromaticNumber_toNat_compl_kneserGraph_fin (by decide) (by decide), hchi]

/-- Concrete non-divisible witness on `(kneserGraph (Fin 7) 3)ᶜ`: `35` vertices, independence
number `2`, `17` pairwise-disjoint maximum independent sets of size `2`, and chromatic number
`18`. -/
theorem compl_kneserGraph_fin_seven_three_invariants :
    Fintype.card {s : Finset (Fin 7) // s.card = 3} = 35 ∧
    (kneserGraph (Fin 7) 3)ᶜ.indepNum = 2 ∧
    (∃ ℐ : Fin 17 → Finset {s : Finset (Fin 7) // s.card = 3},
      Pairwise (fun i j ↦ Disjoint (ℐ i) (ℐ j)) ∧
      ∀ i, (kneserGraph (Fin 7) 3)ᶜ.IsNIndepSet 2 (ℐ i)) ∧
    (kneserGraph (Fin 7) 3)ᶜ.chromaticNumber = 18 ∧
    (kneserGraph (Fin 7) 3)ᶜ.chromaticNumber.toNat = 18 := by
  have hchi : ((Nat.choose 7 3 + (7 / 3) - 1) / (7 / 3) : ℕ) = 18 := by decide
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [card_finset_card_eq, Fintype.card_fin]; decide
  · rw [indepNum_compl_kneserGraph_fin (by decide)]
  · exact exists_pairwiseDisjoint_isNIndepSet_compl_kneserGraph_fin (n := 7) (k := 3)
      (by decide) (by decide) (by decide)
  · rw [chromaticNumber_compl_kneserGraph_fin (by decide) (by decide), hchi]; rfl
  · rw [chromaticNumber_toNat_compl_kneserGraph_fin (by decide) (by decide), hchi]

/-- **Sharpness of the `1 ≤ k` guard at `k = 0`**: for every `n : ℕ`, `(kneserGraph (Fin n) 0)ᶜ`
is the `1`-vertex edgeless graph on `{∅}` with `indepNum = 1` and `chromaticNumber = 1`, whereas
under totalized division `a / 0 = 0`, `(n.choose 0 + (n / 0) - 1) / (n / 0) = 0 ≠ 1`. -/
theorem compl_kneserGraph_zero_invariants_and_div_guard (n : ℕ) :
    (kneserGraph (Fin n) 0)ᶜ.indepNum = 1 ∧
    (kneserGraph (Fin n) 0)ᶜ.chromaticNumber = 1 ∧
    (kneserGraph (Fin n) 0)ᶜ.chromaticNumber.toNat = 1 ∧
    (n.choose 0 + (n / 0) - 1) / (n / 0) = 0 := by
  have hnonempty : Nonempty {s : Finset (Fin n) // s.card = 0} := ⟨⟨∅, Finset.card_empty⟩⟩
  have hsub : Subsingleton {s : Finset (Fin n) // s.card = 0} :=
    ⟨fun s t ↦ Subtype.ext ((Finset.card_eq_zero.mp s.2).trans (Finset.card_eq_zero.mp t.2).symm)⟩
  have hbot : (kneserGraph (Fin n) 0)ᶜ = ⊥ := Subsingleton.elim _ _
  have hchi : (kneserGraph (Fin n) 0)ᶜ.chromaticNumber = 1 := by
    rw [hbot, chromaticNumber_bot]
  exact ⟨by rw [indepNum_compl, cliqueNum_kneserGraph_zero], hchi, by rw [hchi]; rfl, by simp⟩

end PaperLib.SimpleGraph
