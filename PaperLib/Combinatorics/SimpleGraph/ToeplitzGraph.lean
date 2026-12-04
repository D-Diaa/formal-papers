module

public import PaperLib.Combinatorics.SimpleGraph.Kneser
public import PaperLib.Combinatorics.SimpleGraph.OddIndependence
public import PaperLib.Combinatorics.StructuralDecomposition.Modular
public import Mathlib.Combinatorics.SimpleGraph.CompleteMultipartite
public import Mathlib.Data.Nat.Dist

/-!
# Toeplitz Graphs, Symmetries, Directed Claws, and Modular Decompositions

Foundational definitions and structural lemmas for finite and infinite Toeplitz graphs
(`SimpleGraph.toeplitzGraph`, `SimpleGraph.infToeplitzGraph`, `SimpleGraph.toeplitzTupleGraph`),
reversal and shift symmetries, four-vertex and directed claw characterizations, modular
residue-class decompositions (`SimpleGraph.toeplitzGraphMulIso`), and difference-closed finite
sets of positive integers (`SimpleGraph.exists_arith_of_diff_closed`).

## Main declarations

- **Definitions**: `SimpleGraph.toeplitzGraph`, `SimpleGraph.infToeplitzGraph`,
  `SimpleGraph.toeplitzTupleGraph`, `SimpleGraph.toeplitzGraphEmbeddingInf`.
- **Symmetries & induced embeddings**: `SimpleGraph.toeplitzGraphRevIso`,
  `SimpleGraph.toeplitzGraphShiftEmbedding`, `SimpleGraph.toeplitzGraphOffsetEmbedding`,
  `SimpleGraph.toeplitzTupleGraphPrefixEmbedding`.
- **Claw characterizations**: `SimpleGraph.isClawFree_iff_not_exists_claw`,
  `SimpleGraph.isClawFree_iff_isEmpty_completeBipartiteGraph_embedding`,
  `SimpleGraph.exists_claw_directed_of_not_isClawFree`.
- **Decompositions & arithmetic step sets**: `SimpleGraph.toeplitzGraphMulIso`,
  `SimpleGraph.exists_arith_of_diff_closed`.
-/

@[expose] public section

namespace SimpleGraph

/-! ### 1. Toeplitz Graphs and Basic Operations -/

section ToeplitzDefs

/-- The finite **Toeplitz graph** $T_n\langle S \rangle$ on `Fin n`, in which two distinct vertices
`u ≠ v` are adjacent iff `Nat.dist u.1 v.1 ∈ S`. -/
def toeplitzGraph (n : ℕ) (S : Set ℕ) : SimpleGraph (Fin n) where
  Adj u v := u ≠ v ∧ Nat.dist u.1 v.1 ∈ S
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, Nat.dist_comm _ _ ▸ h.2⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Definitional unfolding of `SimpleGraph.toeplitzGraph` adjacency. -/
theorem toeplitzGraph_def (n : ℕ) (S : Set ℕ) :
    (toeplitzGraph n S).Adj = fun u v ↦ u ≠ v ∧ Nat.dist u.1 v.1 ∈ S := rfl

@[simp, grind =]
theorem toeplitzGraph_adj {n : ℕ} {S : Set ℕ} {u v : Fin n} :
    (toeplitzGraph n S).Adj u v ↔ u ≠ v ∧ Nat.dist u.1 v.1 ∈ S := Iff.rfl

/-- Decidability of adjacency in `SimpleGraph.toeplitzGraph n S`. -/
instance instDecidableRelToeplitzGraphAdj (n : ℕ) (S : Set ℕ) [DecidablePred (· ∈ S)] :
    DecidableRel (toeplitzGraph n S).Adj :=
  fun u v ↦ inferInstanceAs (Decidable (u ≠ v ∧ Nat.dist u.1 v.1 ∈ S))

/-- Monotonicity of `SimpleGraph.toeplitzGraph` in the step-length set `S`. -/
@[gcongr, mono]
theorem toeplitzGraph_mono {n : ℕ} {S T : Set ℕ} (h : S ⊆ T) :
    toeplitzGraph n S ≤ toeplitzGraph n T :=
  fun _ _ hadj ↦ ⟨hadj.1, h hadj.2⟩

@[simp]
theorem toeplitzGraph_empty (n : ℕ) : toeplitzGraph n ∅ = ⊥ := by
  ext u v
  simp

/-- The infinite **Toeplitz graph** $T_\infty\langle S \rangle$ on `ℕ`, in which distinct vertices
`u ≠ v` are adjacent iff `Nat.dist u v ∈ S`. -/
def infToeplitzGraph (S : Set ℕ) : SimpleGraph ℕ where
  Adj u v := u ≠ v ∧ Nat.dist u v ∈ S
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, Nat.dist_comm _ _ ▸ h.2⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Definitional unfolding of `SimpleGraph.infToeplitzGraph` adjacency. -/
theorem infToeplitzGraph_def (S : Set ℕ) :
    (infToeplitzGraph S).Adj = fun u v ↦ u ≠ v ∧ Nat.dist u v ∈ S := rfl

@[simp, grind =]
theorem infToeplitzGraph_adj {S : Set ℕ} {u v : ℕ} :
    (infToeplitzGraph S).Adj u v ↔ u ≠ v ∧ Nat.dist u v ∈ S := Iff.rfl

/-- Decidability of adjacency in `SimpleGraph.infToeplitzGraph S`. -/
instance instDecidableRelInfToeplitzGraphAdj (S : Set ℕ) [DecidablePred (· ∈ S)] :
    DecidableRel (infToeplitzGraph S).Adj :=
  fun u v ↦ inferInstanceAs (Decidable (u ≠ v ∧ Nat.dist u v ∈ S))

/-- Canonical induced embedding of `toeplitzGraph n S` into `infToeplitzGraph S`. -/
def toeplitzGraphEmbeddingInf (n : ℕ) (S : Set ℕ) :
    toeplitzGraph n S ↪g infToeplitzGraph S where
  toFun := Fin.val
  inj' := Fin.val_injective
  map_rel_iff' := by simp [Fin.val_inj]

@[simp]
theorem toeplitzGraphEmbeddingInf_apply {n : ℕ} {S : Set ℕ} (v : Fin n) :
    toeplitzGraphEmbeddingInf n S v = v.1 := rfl

/-- The finite **Toeplitz graph** $T_n\langle t_1, \dots, t_k \rangle$ associated with a `k`-tuple
`t : Fin k → ℕ` of step lengths. -/
def toeplitzTupleGraph {k : ℕ} (n : ℕ) (t : Fin k → ℕ) : SimpleGraph (Fin n) :=
  toeplitzGraph n (Set.range t)

/-- Definitional unfolding of `SimpleGraph.toeplitzTupleGraph`. -/
theorem toeplitzTupleGraph_def {k : ℕ} (n : ℕ) (t : Fin k → ℕ) :
    toeplitzTupleGraph n t = toeplitzGraph n (Set.range t) := rfl

@[simp, grind =]
theorem toeplitzTupleGraph_adj {k : ℕ} {n : ℕ} {t : Fin k → ℕ} {u v : Fin n} :
    (toeplitzTupleGraph n t).Adj u v ↔ u ≠ v ∧ Nat.dist u.1 v.1 ∈ Set.range t := Iff.rfl

/-- Decidability of adjacency in `SimpleGraph.toeplitzTupleGraph n t`. -/
instance instDecidableRelToeplitzTupleGraphAdj {k : ℕ} (n : ℕ) (t : Fin k → ℕ) :
    DecidableRel (toeplitzTupleGraph n t).Adj :=
  fun u v ↦ inferInstanceAs (Decidable (u ≠ v ∧ Nat.dist u.1 v.1 ∈ Set.range t))

end ToeplitzDefs

/-! ### 2. Symmetries, Induced Subgraphs, and Directed Claws -/

section SymmetriesAndClaws

/-- Reversal `v ↦ v.rev` is an automorphism of `toeplitzGraph n S`. -/
def toeplitzGraphRevIso (n : ℕ) (S : Set ℕ) : toeplitzGraph n S ≃g toeplitzGraph n S where
  toEquiv := Fin.revPerm
  map_rel_iff' {u v} := by
    simp only [Fin.revPerm_apply, toeplitzGraph_adj, Fin.val_rev, ne_eq]
    have hdist : Nat.dist (n - (u.1 + 1)) (n - (v.1 + 1)) = Nat.dist u.1 v.1 := by
      rcases le_total u.1 v.1 with huv | hvu
      · rw [Nat.dist_eq_sub_of_le huv, Nat.dist_eq_sub_of_le_right (by omega)]; omega
      · rw [Nat.dist_eq_sub_of_le_right hvu, Nat.dist_eq_sub_of_le (by omega)]; omega
    rw [hdist, Fin.rev_inj]

@[simp]
theorem toeplitzGraphRevIso_apply {n : ℕ} {S : Set ℕ} (v : Fin n) :
    toeplitzGraphRevIso n S v = v.rev := rfl

@[simp]
theorem toeplitzGraphRevIso_symm_apply {n : ℕ} {S : Set ℕ} (v : Fin n) :
    (toeplitzGraphRevIso n S).symm v = v.rev := rfl

/-- Prefix inclusion `Fin a ↪ Fin n` (`a ≤ n`) is an induced graph embedding
`toeplitzGraph a S ↪g toeplitzGraph n S`. -/
def toeplitzGraphShiftEmbedding {a n : ℕ} (h : a ≤ n) (S : Set ℕ) :
    toeplitzGraph a S ↪g toeplitzGraph n S where
  toEmbedding := Fin.castLEEmb h
  map_rel_iff' := by simp [Fin.ext_iff]

@[simp]
theorem toeplitzGraphShiftEmbedding_apply {a n : ℕ} (h : a ≤ n) (S : Set ℕ) (v : Fin a) :
    toeplitzGraphShiftEmbedding h S v = Fin.castLE h v := rfl

/-- Translation `v ↦ c + v` (`c + a ≤ n`) is an induced graph embedding
`toeplitzGraph a S ↪g toeplitzGraph n S`. -/
def toeplitzGraphOffsetEmbedding {c a n : ℕ} (h : c + a ≤ n) (S : Set ℕ) :
    toeplitzGraph a S ↪g toeplitzGraph n S := by
  let f : Fin a ↪ Fin n :=
    ⟨fun v ↦ ⟨c + v.1, by omega⟩, fun u v huv ↦ Fin.ext (Nat.add_left_cancel (Fin.mk.inj huv))⟩
  refine ⟨f, ?_⟩
  intro u v
  change (toeplitzGraph n S).Adj ⟨c + u.1, by omega⟩ ⟨c + v.1, by omega⟩ ↔
    (toeplitzGraph a S).Adj u v
  simp only [toeplitzGraph_adj, ne_eq, Fin.ext_iff, Nat.add_left_cancel_iff,
    Nat.dist_add_add_left]

@[simp]
theorem toeplitzGraphOffsetEmbedding_apply {c a n : ℕ} (h : c + a ≤ n) (S : Set ℕ) (v : Fin a) :
    (toeplitzGraphOffsetEmbedding h S v).1 = c + v.1 := rfl

/-- When `t : Fin k → ℕ` satisfies `j ≤ k`, `m ≤ n`, and `m ≤ t i` for all `j ≤ i.1`,
truncating to the first `j` generators gives an induced graph embedding
`toeplitzTupleGraph m (fun i : Fin j ↦ t ⟨i.1, _⟩) ↪g toeplitzTupleGraph n t`. -/
def toeplitzTupleGraphPrefixEmbedding {k j m n : ℕ} (hj : j ≤ k) (hm : m ≤ n)
    (t : Fin k → ℕ) (ht : ∀ i : Fin k, j ≤ i.1 → m ≤ t i) :
    toeplitzTupleGraph m (fun i : Fin j ↦ t ⟨i.1, Nat.lt_of_lt_of_le i.2 hj⟩) ↪g
      toeplitzTupleGraph n t where
  toEmbedding := Fin.castLEEmb hm
  map_rel_iff' {u v} := by
    simp only [toeplitzTupleGraph_adj, Fin.castLEEmb_apply, Fin.val_castLE, Set.mem_range]
    refine and_congr (Fin.castLE_injective hm).ne_iff ⟨?_, ?_⟩
    · rintro ⟨i, hi⟩
      by_cases hij : i.1 < j
      · exact ⟨⟨i.1, hij⟩, hi⟩
      · have hle := ht i (Nat.le_of_not_gt hij)
        have hu := u.2
        have hv := v.2
        rcases le_total u.1 v.1 with huv | hvu
        · rw [Nat.dist_eq_sub_of_le huv] at hi; omega
        · rw [Nat.dist_eq_sub_of_le_right hvu] at hi; omega
    · rintro ⟨i, hi⟩
      exact ⟨⟨i.1, Nat.lt_of_lt_of_le i.2 hj⟩, hi⟩

@[simp]
theorem toeplitzTupleGraphPrefixEmbedding_apply {k j m n : ℕ} (hj : j ≤ k) (hm : m ≤ n)
    (t : Fin k → ℕ) (ht : ∀ i : Fin k, j ≤ i.1 → m ≤ t i) (v : Fin m) :
    toeplitzTupleGraphPrefixEmbedding hj hm t ht v = Fin.castLE hm v := rfl

/-- Explicit 4-vertex characterization of claw-freeness: `G` is claw-free iff there do not exist
pairwise distinct vertices `a, b, c, d` with `a` adjacent to `b, c, d` and `b, c, d` pairwise
nonadjacent. -/
theorem isClawFree_iff_not_exists_claw {V : Type*} (G : SimpleGraph V) :
    G.IsClawFree ↔ ¬ ∃ a b c d : V,
      a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
      G.Adj a b ∧ G.Adj a c ∧ G.Adj a d ∧ ¬ G.Adj b c ∧ ¬ G.Adj b d ∧ ¬ G.Adj c d := by
  classical
  rw [isClawFree_iff]
  constructor
  · rintro h ⟨a, b, c, d, hab, hac, had, hbc, hbd, hcd, ab, ac, ad, nbc, nbd, ncd⟩
    let t : Finset V := {b, c, d}
    have ht_sub : (t : Set V) ⊆ G.neighborSet a := by
      intro x hx
      simp only [t, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl | rfl <;> assumption
    have ht_ind : G.IsIndepSet (t : Set V) := by
      intro x hx y hy hxy hadj
      simp only [t, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hx hy
      rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
      · exact absurd rfl hxy
      · exact nbc hadj
      · exact nbd hadj
      · exact nbc hadj.symm
      · exact absurd rfl hxy
      · exact ncd hadj
      · exact nbd hadj.symm
      · exact ncd hadj.symm
      · exact absurd rfl hxy
    have ht_card : t.card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [hbc, hbd]),
        Finset.card_insert_of_notMem (by simp [hcd]), Finset.card_singleton]
    exact h a t ht_sub ⟨ht_ind, ht_card⟩
  · intro h v t ht ⟨ht_ind, ht_card⟩
    obtain ⟨b, c, d, hbc, hbd, hcd, rfl⟩ := Finset.card_eq_three.mp ht_card
    have ab : G.Adj v b := ht (by simp)
    have ac : G.Adj v c := ht (by simp)
    have ad : G.Adj v d := ht (by simp)
    exact h ⟨v, b, c, d, ab.ne, ac.ne, ad.ne, hbc, hbd, hcd, ab, ac, ad,
      ht_ind (by simp) (by simp) hbc,
      ht_ind (by simp) (by simp) hbd,
      ht_ind (by simp) (by simp) hcd⟩

/-- A simple graph `G` is claw-free iff `completeBipartiteGraph (Fin 1) (Fin 3)` has no induced
graph embedding into `G`. -/
theorem isClawFree_iff_isEmpty_completeBipartiteGraph_embedding {V : Type*} (G : SimpleGraph V) :
    G.IsClawFree ↔ IsEmpty (completeBipartiteGraph (Fin 1) (Fin 3) ↪g G) := by
  rw [isClawFree_iff_not_exists_claw, isEmpty_iff]
  constructor
  · intro h f
    refine h ⟨f (.inl 0), f (.inr 0), f (.inr 1), f (.inr 2),
      f.injective.ne (by decide), f.injective.ne (by decide), f.injective.ne (by decide),
      f.injective.ne (by decide), f.injective.ne (by decide), f.injective.ne (by decide),
      f.map_rel_iff'.mpr (by simp), f.map_rel_iff'.mpr (by simp),
      f.map_rel_iff'.mpr (by simp),
      fun hadj ↦ (by simp : ¬ (completeBipartiteGraph (Fin 1) (Fin 3)).Adj (.inr 0) (.inr 1))
        (f.map_rel_iff'.mp hadj),
      fun hadj ↦ (by simp : ¬ (completeBipartiteGraph (Fin 1) (Fin 3)).Adj (.inr 0) (.inr 2))
        (f.map_rel_iff'.mp hadj),
      fun hadj ↦ (by simp : ¬ (completeBipartiteGraph (Fin 1) (Fin 3)).Adj (.inr 1) (.inr 2))
        (f.map_rel_iff'.mp hadj)⟩
  · rintro h ⟨a, b, c, d, hab, hac, had, hbc, hbd, hcd, ab, ac, ad, nbc, nbd, ncd⟩
    let fn : Fin 1 ⊕ Fin 3 → V :=
      Sum.elim (fun _ ↦ a) ![b, c, d]
    have hinj : Function.Injective fn := by
      rintro (⟨i, hi⟩ | ⟨i, hi⟩) (⟨j, hj⟩ | ⟨j, hj⟩) hij
      · have hij0 : i = j := by omega
        subst hij0; rfl
      · have hi0 : i = 0 := by omega
        have hj3 : j = 0 ∨ j = 1 ∨ j = 2 := by omega
        subst hi0
        rcases hj3 with rfl | rfl | rfl <;> dsimp only [fn] at hij
        · exact absurd hij hab
        · exact absurd hij hac
        · exact absurd hij had
      · have hi3 : i = 0 ∨ i = 1 ∨ i = 2 := by omega
        have hj0 : j = 0 := by omega
        subst hj0
        rcases hi3 with rfl | rfl | rfl <;> dsimp only [fn] at hij
        · exact absurd hij.symm hab
        · exact absurd hij.symm hac
        · exact absurd hij.symm had
      · have h3 : (i = 0 ∨ i = 1 ∨ i = 2) ∧ (j = 0 ∨ j = 1 ∨ j = 2) := by omega
        rcases h3 with ⟨rfl | rfl | rfl, rfl | rfl | rfl⟩ <;> dsimp only [fn] at hij
        · rfl
        · exact absurd hij hbc
        · exact absurd hij hbd
        · exact absurd hij.symm hbc
        · rfl
        · exact absurd hij hcd
        · exact absurd hij.symm hbd
        · exact absurd hij.symm hcd
        · rfl
    refine h ⟨⟨fn, hinj⟩, ?_⟩
    rintro (i | i) (j | j)
    · fin_cases i; fin_cases j; simp [fn]
    · fin_cases i; fin_cases j <;> simp [fn, ab, ac, ad]
    · fin_cases i <;> fin_cases j <;> simp [fn, ab.symm, ac.symm, ad.symm]
    · have cba : ¬ G.Adj c b := fun h ↦ nbc h.symm
      have dba : ¬ G.Adj d b := fun h ↦ nbd h.symm
      have dca : ¬ G.Adj d c := fun h ↦ ncd h.symm
      fin_cases i <;> fin_cases j <;> simp [fn, nbc, nbd, ncd, cba, dba, dca]

/-- Symmetry and minimum-vertex translation for claws in `toeplitzGraph n S`: if
`toeplitzGraph n S` is not claw-free, it contains a claw `(a; b, c, d)` with ordered leaves
`b < c < d`, `a < c < d`, and `a.1 = 0 ∨ b.1 = 0`. -/
theorem exists_claw_directed_of_not_isClawFree {n : ℕ} {S : Set ℕ}
    (h : ¬ (toeplitzGraph n S).IsClawFree) :
    ∃ a b c d : Fin n,
      b < c ∧ c < d ∧ a < c ∧ (a.1 = 0 ∨ b.1 = 0) ∧
      (toeplitzGraph n S).Adj a b ∧ (toeplitzGraph n S).Adj a c ∧
      (toeplitzGraph n S).Adj a d ∧ ¬ (toeplitzGraph n S).Adj b c ∧
      ¬ (toeplitzGraph n S).Adj b d ∧ ¬ (toeplitzGraph n S).Adj c d := by
  classical
  rw [isClawFree_iff] at h
  push Not at h
  obtain ⟨v, t, ht_sub, ht_ind, ht_card⟩ := h
  let L := t.sort (· ≤ ·)
  have hlen : L.length = 3 := by simp [L, ht_card]
  have hpair : L.Pairwise (· < ·) := (Finset.sortedLT_sort t).pairwise
  obtain ⟨b₀, c₀, d₀, hL⟩ := List.length_eq_three.mp hlen
  rw [hL, List.pairwise_cons, List.pairwise_cons] at hpair
  have hbc₀ : b₀ < c₀ := hpair.1 c₀ (by simp)
  have hcd₀ : c₀ < d₀ := hpair.2.1 d₀ (by simp)
  have hmem : ∀ x, x ∈ t ↔ x = b₀ ∨ x = c₀ ∨ x = d₀ := fun x ↦ by
    rw [← Finset.mem_sort (r := (· ≤ ·))]
    change x ∈ L ↔ _
    rw [hL]
    simp
  have ab₀ : (toeplitzGraph n S).Adj v b₀ := ht_sub ((hmem b₀).mpr (.inl rfl))
  have ac₀ : (toeplitzGraph n S).Adj v c₀ := ht_sub ((hmem c₀).mpr (.inr (.inl rfl)))
  have ad₀ : (toeplitzGraph n S).Adj v d₀ := ht_sub ((hmem d₀).mpr (.inr (.inr rfl)))
  have nbc₀ : ¬ (toeplitzGraph n S).Adj b₀ c₀ :=
    ht_ind ((hmem b₀).mpr (.inl rfl)) ((hmem c₀).mpr (.inr (.inl rfl))) hbc₀.ne
  have nbd₀ : ¬ (toeplitzGraph n S).Adj b₀ d₀ :=
    ht_ind ((hmem b₀).mpr (.inl rfl)) ((hmem d₀).mpr (.inr (.inr rfl))) (hbc₀.trans hcd₀).ne
  have ncd₀ : ¬ (toeplitzGraph n S).Adj c₀ d₀ :=
    ht_ind ((hmem c₀).mpr (.inr (.inl rfl))) ((hmem d₀).mpr (.inr (.inr rfl))) hcd₀.ne
  obtain ⟨a₁, b₁, c₁, d₁, hbc₁, hcd₁, hac₁, ab₁, ac₁, ad₁, nbc₁, nbd₁, ncd₁⟩ :
      ∃ a₁ b₁ c₁ d₁ : Fin n,
        b₁ < c₁ ∧ c₁ < d₁ ∧ a₁ < c₁ ∧
        (toeplitzGraph n S).Adj a₁ b₁ ∧ (toeplitzGraph n S).Adj a₁ c₁ ∧
        (toeplitzGraph n S).Adj a₁ d₁ ∧ ¬ (toeplitzGraph n S).Adj b₁ c₁ ∧
        ¬ (toeplitzGraph n S).Adj b₁ d₁ ∧ ¬ (toeplitzGraph n S).Adj c₁ d₁ := by
    rcases lt_trichotomy v c₀ with hlt | rfl | hgt
    · exact ⟨v, b₀, c₀, d₀, hbc₀, hcd₀, hlt, ab₀, ac₀, ad₀, nbc₀, nbd₀, ncd₀⟩
    · exact absurd rfl ac₀.ne
    · have hadj_rev : ∀ x y : Fin n,
          (toeplitzGraph n S).Adj x.rev y.rev ↔ (toeplitzGraph n S).Adj x y :=
        fun x y ↦ (toeplitzGraphRevIso n S).map_rel_iff
      exact ⟨v.rev, d₀.rev, c₀.rev, b₀.rev,
        Fin.rev_lt_rev.mpr hcd₀, Fin.rev_lt_rev.mpr hbc₀, Fin.rev_lt_rev.mpr hgt,
        (hadj_rev v d₀).mpr ad₀, (hadj_rev v c₀).mpr ac₀, (hadj_rev v b₀).mpr ab₀,
        fun h ↦ ncd₀ ((hadj_rev d₀ c₀).mp h).symm,
        fun h ↦ nbd₀ ((hadj_rev d₀ b₀).mp h).symm,
        fun h ↦ nbc₀ ((hadj_rev c₀ b₀).mp h).symm⟩
  let m : Fin n := min a₁ b₁
  have hma : m ≤ a₁ := min_le_left a₁ b₁
  have hmb : m ≤ b₁ := min_le_right a₁ b₁
  have hmc : m ≤ c₁ := hma.trans hac₁.le
  have hmd : m ≤ d₁ := hmc.trans hcd₁.le
  let sh (x : Fin n) : Fin n := ⟨x.1 - m.1, by omega⟩
  have sh_lt : ∀ {x y : Fin n}, m ≤ x → m ≤ y → x < y → sh x < sh y := by
    intro x y hx hy hxy
    change x.1 - m.1 < y.1 - m.1
    have hx' : m.1 ≤ x.1 := hx
    have hy' : m.1 ≤ y.1 := hy
    have hxy' : x.1 < y.1 := hxy
    omega
  have sh_adj : ∀ {x y : Fin n}, m ≤ x → m ≤ y →
      ((toeplitzGraph n S).Adj (sh x) (sh y) ↔ (toeplitzGraph n S).Adj x y) := by
    intro x y hx hy
    have hx' : m.1 ≤ x.1 := hx
    have hy' : m.1 ≤ y.1 := hy
    have hne : sh x ≠ sh y ↔ x ≠ y := by
      simp only [ne_eq, Fin.ext_iff, sh]
      omega
    have hdist : Nat.dist (sh x).1 (sh y).1 = Nat.dist x.1 y.1 := by
      change Nat.dist (x.1 - m.1) (y.1 - m.1) = Nat.dist x.1 y.1
      rcases le_total x.1 y.1 with hxy | hyx
      · rw [Nat.dist_eq_sub_of_le (by omega), Nat.dist_eq_sub_of_le hxy]; omega
      · rw [Nat.dist_eq_sub_of_le_right (by omega), Nat.dist_eq_sub_of_le_right hyx]; omega
    rw [toeplitzGraph_adj, toeplitzGraph_adj, hne, hdist]
  have hzero : (sh a₁).1 = 0 ∨ (sh b₁).1 = 0 := by
    rcases min_cases a₁ b₁ with ⟨hm_eq, _⟩ | ⟨hm_eq, _⟩
    · refine Or.inl ?_
      change a₁.1 - (min a₁ b₁).1 = 0
      rw [hm_eq, Nat.sub_self]
    · refine Or.inr ?_
      change b₁.1 - (min a₁ b₁).1 = 0
      rw [hm_eq, Nat.sub_self]
  exact ⟨sh a₁, sh b₁, sh c₁, sh d₁,
    sh_lt hmb hmc hbc₁, sh_lt hmc hmd hcd₁, sh_lt hma hmc hac₁, hzero,
    (sh_adj hma hmb).mpr ab₁, (sh_adj hma hmc).mpr ac₁, (sh_adj hma hmd).mpr ad₁,
    fun h ↦ nbc₁ ((sh_adj hmb hmc).mp h),
    fun h ↦ nbd₁ ((sh_adj hmb hmd).mp h),
    fun h ↦ ncd₁ ((sh_adj hmc hmd).mp h)⟩

end SymmetriesAndClaws

/-! ### 3. Modular Decompositions and Difference-Closed Step Sets -/

section ModularAndArith

/-- Modular residue-class decomposition: for `d ≥ 1`, `toeplitzGraph n ((d * ·) '' S)` decomposes
into `d` vertex-disjoint Toeplitz components `toeplitzGraph ((n + d - 1 - r) / d) S` indexed by
`r : Fin d`. -/
def toeplitzGraphMulIso (n d : ℕ) (hd : 0 < d) (S : Set ℕ) :
    toeplitzGraph n ((d * ·) '' S) ≃g
      disjointUnion (fun r : Fin d ↦ toeplitzGraph ((n + d - 1 - r.1) / d) S) where
  toFun v :=
    ⟨⟨v.1 % d, Nat.mod_lt _ hd⟩, ⟨v.1 / d, by
      dsimp only
      rw [← Nat.succ_le_iff, Nat.le_div_iff_mul_le hd, Nat.succ_eq_add_one, add_mul, one_mul,
        mul_comm]
      have hdiv := Nat.mod_add_div v.1 d
      have hmod := Nat.mod_lt v.1 hd
      omega⟩⟩
  invFun := fun ⟨r, s⟩ ↦ ⟨r.1 + s.1 * d, by
    have hs := (Nat.le_div_iff_mul_le hd).mp (Nat.succ_le_iff.mpr s.2)
    rw [Nat.succ_eq_add_one, add_mul, one_mul] at hs
    omega⟩
  left_inv v := by
    ext
    simp only
    rw [Nat.mul_comm, Nat.mod_add_div]
  right_inv := fun ⟨r, s⟩ ↦ by
    dsimp only
    have hmod : (r.1 + s.1 * d) % d = r.1 := by
      rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt r.2]
    have hdiv : (r.1 + s.1 * d) / d = s.1 := by
      rw [Nat.add_mul_div_right _ _ hd, Nat.div_eq_of_lt r.2, zero_add]
    exact Sigma.ext (Fin.ext hmod)
      ((Fin.heq_ext_iff (congrArg (fun k ↦ (n + d - 1 - k) / d) hmod)).mpr hdiv)
  map_rel_iff' {u v} := by
    change (disjointUnion (fun r : Fin d ↦ toeplitzGraph ((n + d - 1 - r.1) / d) S)).Adj
      ⟨⟨u.1 % d, Nat.mod_lt _ hd⟩, ⟨u.1 / d, _⟩⟩
      ⟨⟨v.1 % d, Nat.mod_lt _ hd⟩, ⟨v.1 / d, _⟩⟩ ↔
      (toeplitzGraph n ((d * ·) '' S)).Adj u v
    rw [disjointUnion_adj]
    have hcast : ∀ {a b : Fin d} (h : a = b) (y : Fin ((n + d - 1 - b.1) / d)),
        (h ▸ y : Fin ((n + d - 1 - a.1) / d)).1 = y.1 := fun h y ↦ by subst h; rfl
    by_cases hmod : u.1 % d = v.1 % d
    · have hfin : (⟨u.1 % d, Nat.mod_lt _ hd⟩ : Fin d) = ⟨v.1 % d, Nat.mod_lt _ hd⟩ :=
        Fin.ext hmod
      have hdiv_u := Nat.mod_add_div u.1 d
      have hdiv_v := Nat.mod_add_div v.1 d
      have hu_lt : u.1 / d < (n + d - 1 - (⟨u.1 % d, Nat.mod_lt _ hd⟩ : Fin d).1) / d := by
        rw [← Nat.succ_le_iff, Nat.le_div_iff_mul_le hd, Nat.succ_eq_add_one, add_mul, one_mul,
          mul_comm (u.1 / d) d]
        dsimp only
        have hmu := Nat.mod_lt u.1 hd
        omega
      have hv_lt : v.1 / d < (n + d - 1 - (⟨v.1 % d, Nat.mod_lt _ hd⟩ : Fin d).1) / d := by
        rw [← Nat.succ_le_iff, Nat.le_div_iff_mul_le hd, Nat.succ_eq_add_one, add_mul, one_mul,
          mul_comm (v.1 / d) d]
        dsimp only
        have hmv := Nat.mod_lt v.1 hd
        omega
      have hex : (∃ h : (⟨u.1 % d, Nat.mod_lt _ hd⟩ : Fin d) = ⟨v.1 % d, Nat.mod_lt _ hd⟩,
          (toeplitzGraph ((n + d - 1 - (⟨u.1 % d, Nat.mod_lt _ hd⟩ : Fin d).1) / d) S).Adj
            ⟨u.1 / d, hu_lt⟩ (h ▸ ⟨v.1 / d, hv_lt⟩)) ↔
          u.1 / d ≠ v.1 / d ∧ Nat.dist (u.1 / d) (v.1 / d) ∈ S := by
        constructor
        · rintro ⟨h, hadj⟩
          rw [toeplitzGraph_adj, ne_eq, Fin.ext_iff, hcast h] at hadj
          exact hadj
        · rintro ⟨hne, hmem⟩
          refine ⟨hfin, ?_⟩
          rw [toeplitzGraph_adj, ne_eq, Fin.ext_iff, hcast hfin]
          exact ⟨hne, hmem⟩
      rw [hex, toeplitzGraph_adj]
      simp only [Set.mem_image]
      have hne_iff : u.1 / d ≠ v.1 / d ↔ u ≠ v := by
        constructor
        · intro hne heq
          exact hne (congrArg (fun x : Fin n ↦ x.1 / d) heq)
        · intro hne hq
          exact hne (Fin.ext (by rw [← hdiv_u, ← hdiv_v, hmod, hq]))
      have hdist_mul : d * Nat.dist (u.1 / d) (v.1 / d) = Nat.dist u.1 v.1 := by
        rw [← Nat.dist_mul_left, ← Nat.dist_add_add_left (u.1 % d)]
        nth_rw 2 [hmod]
        rw [hdiv_u, hdiv_v]
      refine and_congr hne_iff ⟨fun hmem ↦ ⟨Nat.dist (u.1 / d) (v.1 / d), hmem, hdist_mul⟩,
        fun ⟨k, hkS, hkdist⟩ ↦ ?_⟩
      have hkeq : k = Nat.dist (u.1 / d) (v.1 / d) :=
        Nat.eq_of_mul_eq_mul_left hd (hkdist.trans hdist_mul.symm)
      exact hkeq ▸ hkS
    · rw [toeplitzGraph_adj]
      simp only [Set.mem_image]
      refine ⟨fun ⟨h, _⟩ ↦ absurd (congrArg Fin.val h) hmod, fun ⟨_, k, _, hkdist⟩ ↦ False.elim ?_⟩
      have hdiv_u := Nat.mod_add_div u.1 d
      have hdiv_v := Nat.mod_add_div v.1 d
      rcases le_total u.1 v.1 with huv | hvu
      · rw [Nat.dist_eq_sub_of_le huv] at hkdist
        have hv_eq : v.1 = u.1 + d * k := by omega
        have hvmod : v.1 % d = u.1 % d := by
          rw [hv_eq, Nat.add_mul_mod_self_left]
        exact hmod hvmod.symm
      · rw [Nat.dist_eq_sub_of_le_right hvu] at hkdist
        have hu_eq : u.1 = v.1 + d * k := by omega
        have humod : u.1 % d = v.1 % d := by
          rw [hu_eq, Nat.add_mul_mod_self_left]
        exact hmod humod

/-- A nonempty finite set of positive integers closed under difference of distinct elements has the
form `{d, 2*d, ..., k*d}` for some positive integers `d` and `k`. -/
theorem exists_arith_of_diff_closed (B : Set ℕ) (hne : B.Nonempty) (hbdd : BddAbove B)
    (hpos : ∀ x ∈ B, 0 < x) (hdiff : ∀ x ∈ B, ∀ y ∈ B, x ≠ y → Nat.dist x y ∈ B) :
    ∃ d k : ℕ, 0 < d ∧ 0 < k ∧ B = {x | ∃ i : Fin k, x = (i.1 + 1) * d} := by
  classical
  let d : ℕ := Nat.find hne
  have hd_mem : d ∈ B := Nat.find_spec hne
  have hd_min : ∀ x, x < d → x ∉ B := fun x hx ↦ Nat.find_min hne hx
  have hd_pos : 0 < d := hpos d hd_mem
  have hdvd : ∀ x ∈ B, d ∣ x := by
    intro x
    induction x using Nat.strong_induction_on with
    | ind x ih =>
      intro hx
      rcases lt_trichotomy x d with hlt | rfl | hgt
      · exact absurd hx (hd_min x hlt)
      · exact dvd_refl d
      · have hsub_mem : x - d ∈ B := by
          have hdist : Nat.dist x d = x - d := Nat.dist_eq_sub_of_le_right hgt.le
          exact hdist ▸ hdiff x hx d hd_mem (by omega)
        have hsub_dvd : d ∣ x - d := ih (x - d) (by omega) hsub_mem
        have hx_eq : x = (x - d) + d := by omega
        rw [hx_eq]
        exact dvd_add hsub_dvd (dvd_refl d)
  let b : ℕ := sSup B
  have hb_mem : b ∈ B := Nat.sSup_mem hne hbdd
  have hb_le : ∀ x ∈ B, x ≤ b := fun x hx ↦ le_csSup hbdd hx
  obtain ⟨k, hbk⟩ : d ∣ b := hdvd b hb_mem
  have hk_pos : 0 < k := by
    have hb_pos : 0 < b := hpos b hb_mem
    nlinarith
  have hmul_mem : ∀ j : ℕ, 1 ≤ j → j ≤ k → j * d ∈ B := by
    intro j hj1 hjk
    obtain ⟨m, hm⟩ : ∃ m, k - j = m := ⟨k - j, rfl⟩
    induction m generalizing j with
    | zero =>
      have hjk_eq : j = k := by omega
      rw [hjk_eq, mul_comm, ← hbk]
      exact hb_mem
    | succ m ih =>
      have hj1_mem : (j + 1) * d ∈ B := ih (j + 1) (by omega) (by omega) (by omega)
      have hne_jd : (j + 1) * d ≠ d := by nlinarith
      have hdist : Nat.dist ((j + 1) * d) d = j * d := by
        rw [Nat.dist_eq_sub_of_le_right (by nlinarith)]
        have h1 : (j + 1) * d = j * d + d := by ring
        omega
      exact hdist ▸ hdiff _ hj1_mem d hd_mem hne_jd
  refine ⟨d, k, hd_pos, hk_pos, Set.ext fun x ↦ ⟨fun hx ↦ ?_, ?_⟩⟩
  · obtain ⟨q, rfl⟩ := hdvd x hx
    have hq_pos : 1 ≤ q := by
      have hx_pos := hpos (d * q) hx
      nlinarith
    have hq_le : q ≤ k := by
      have hle := hb_le (d * q) hx
      rw [hbk] at hle
      exact Nat.le_of_mul_le_mul_left hle hd_pos
    exact ⟨⟨q - 1, by omega⟩, by rw [show q - 1 + 1 = q by omega, mul_comm]⟩
  · rintro ⟨i, rfl⟩
    exact hmul_mem (i.1 + 1) (by omega) (by omega)

end ModularAndArith

end SimpleGraph
