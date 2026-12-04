module

public import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.List.Lex

import Mathlib.Data.Fintype.Perm

/-!
# Orderly Generation and Static Symmetry Breaking for Simple Graphs

This module formalizes the canonical representation and hereditary pruning theory underlying
Read--Faradzev orderly generation (Read 1978; Faradzev 1978) together with the static
symmetry-breaking predicate of Codish, Miller, Prosser, and Stuckey (2018) on labeled finite
simple graphs `SimpleGraph (Fin n)`:

1. **Upper-triangular column-major enumeration**: `SimpleGraph.upperTriangularPairs`,
   `SimpleGraph.upperTriangularEntries`, length `n.choose 2`, and membership characterization.
2. **Column-lexicographic order**: `SimpleGraph.ColLexLT` and `SimpleGraph.ColLexLE`, explicit
   first-difference witness characterization, and strict/non-strict total order properties.
3. **Orderly canonicity and Read--Faradzev properties**: `SimpleGraph.IsCanonicalOrderly`,
   existence and uniqueness of the canonical representative in each isomorphism class
   (`SimpleGraph.existsUnique_iso_isCanonicalOrderly`), and hereditariness under deletion of
   the last vertex (`SimpleGraph.prefixSubgraph`,
   `SimpleGraph.IsCanonicalOrderly.prefixSubgraph`).
4. **Codish--Miller--Prosser--Stuckey static symmetry breaking**: `SimpleGraph.rowWithout`,
   `SimpleGraph.IsCodishSymBroken`, and the theorem that every orderly-canonical graph satisfies
   the Codish row-lexicographic symmetry-breaking inequalities
   (`SimpleGraph.IsCanonicalOrderly.isCodishSymBroken`).

## Main declarations

- `SimpleGraph.upperTriangularPairs`, `SimpleGraph.upperTriangularEntries`
- `SimpleGraph.ColLexLT`, `SimpleGraph.colLexLT_iff_exists`,
  `SimpleGraph.ColLexLE`, `SimpleGraph.colLexLE_antisymm`, `SimpleGraph.colLexLE_total`
- `SimpleGraph.IsCanonicalOrderly`, `SimpleGraph.IsCanonicalOrderly.eq_of_iso`,
  `SimpleGraph.existsUnique_iso_isCanonicalOrderly`
- `SimpleGraph.prefixSubgraph`, `SimpleGraph.IsCanonicalOrderly.prefixSubgraph`,
  `SimpleGraph.not_isCanonicalOrderly_of_not_prefixSubgraph`
- `SimpleGraph.rowWithout`, `SimpleGraph.IsCodishSymBroken`,
  `SimpleGraph.IsCanonicalOrderly.isCodishSymBroken`, `SimpleGraph.exists_iso_isCodishSymBroken`
- `SimpleGraph.isCanonicalOrderly_bot`, `SimpleGraph.isCanonicalOrderly_top`
-/

public section

namespace SimpleGraph

/-! ### Auxiliary Order and List Lemmas -/

private lemma boolLt_asymm {a b : Bool} : (a = false ∧ b = true) → ¬(b = false ∧ a = true) := by
  cases a <;> cases b <;> simp

private lemma listLex_bool_asymm :
    ∀ {l₁ l₂ : List Bool},
      List.Lex (fun a b : Bool ↦ a = false ∧ b = true) l₁ l₂ →
      List.Lex (fun a b : Bool ↦ a = false ∧ b = true) l₂ l₁ → False
  | _, _, List.Lex.nil, h₂ => by cases h₂
  | _, _, List.Lex.rel hr, List.Lex.rel hr' => boolLt_asymm hr hr'
  | _, _, List.Lex.rel hr, List.Lex.cons _ => absurd (hr.1.symm.trans hr.2) (by decide)
  | _, _, List.Lex.cons _, List.Lex.rel hr' => absurd (hr'.1.symm.trans hr'.2) (by decide)
  | _, _, List.Lex.cons h₁, List.Lex.cons h₂ => listLex_bool_asymm h₁ h₂

private lemma listLex_bool_trans :
    ∀ {l₁ l₂ l₃ : List Bool},
      List.Lex (fun a b : Bool ↦ a = false ∧ b = true) l₁ l₂ →
      List.Lex (fun a b : Bool ↦ a = false ∧ b = true) l₂ l₃ →
      List.Lex (fun a b : Bool ↦ a = false ∧ b = true) l₁ l₃
  | _, _, _, List.Lex.nil, List.Lex.rel _ => List.Lex.nil
  | _, _, _, List.Lex.nil, List.Lex.cons _ => List.Lex.nil
  | _, _, _, List.Lex.rel hr, List.Lex.rel hr' => by
      rcases hr with ⟨_, hbt⟩
      rcases hr' with ⟨hbf, _⟩
      exact absurd (hbt.symm.trans hbf) (by decide)
  | _, _, _, List.Lex.rel hr, List.Lex.cons _ => List.Lex.rel hr
  | _, _, _, List.Lex.cons _, List.Lex.rel hr' => List.Lex.rel hr'
  | _, _, _, List.Lex.cons h₁, List.Lex.cons h₂ => List.Lex.cons (listLex_bool_trans h₁ h₂)

private lemma listLex_bool_trichotomy :
    ∀ l₁ l₂ : List Bool,
      List.Lex (fun a b : Bool ↦ a = false ∧ b = true) l₁ l₂ ∨
        l₁ = l₂ ∨ List.Lex (fun a b : Bool ↦ a = false ∧ b = true) l₂ l₁
  | [], [] => Or.inr (Or.inl rfl)
  | [], _ :: _ => Or.inl List.Lex.nil
  | _ :: _, [] => Or.inr (Or.inr List.Lex.nil)
  | a :: l₁, b :: l₂ => by
      cases a <;> cases b
      · rcases listLex_bool_trichotomy l₁ l₂ with h | rfl | h
        · exact Or.inl (List.Lex.cons h)
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (List.Lex.cons h))
      · exact Or.inl (List.Lex.rel ⟨rfl, rfl⟩)
      · exact Or.inr (Or.inr (List.Lex.rel ⟨rfl, rfl⟩))
      · rcases listLex_bool_trichotomy l₁ l₂ with h | rfl | h
        · exact Or.inl (List.Lex.cons h)
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (List.Lex.cons h))

private lemma listLex_bool_append_left :
    ∀ {l₁ l₂ r₁ r₂ : List Bool},
      l₁.length = l₂.length →
      List.Lex (fun a b : Bool ↦ a = false ∧ b = true) l₁ l₂ →
      List.Lex (fun a b : Bool ↦ a = false ∧ b = true) (l₁ ++ r₁) (l₂ ++ r₂)
  | [], _ :: _, _, _, hlen, List.Lex.nil => by simp at hlen
  | _ :: _, _ :: _, _, _, _, List.Lex.rel hr => List.Lex.rel hr
  | _ :: _, _ :: _, _, _, hlen, List.Lex.cons h =>
      List.Lex.cons (listLex_bool_append_left (Nat.succ.inj hlen) h)

private lemma listLex_cons_cons_iff {r : Bool → Bool → Prop} {x y : Bool} {l₁ l₂ : List Bool} :
    List.Lex r (x :: l₁) (y :: l₂) ↔ r x y ∨ (x = y ∧ List.Lex r l₁ l₂) := by
  constructor
  · intro h
    cases h with
    | rel hr => exact Or.inl hr
    | cons hl => exact Or.inr ⟨rfl, hl⟩
  · rintro (hr | ⟨rfl, hl⟩)
    · exact List.Lex.rel hr
    · exact List.Lex.cons hl

private lemma listLex_map_iff_exists {α : Type*} {R : α → α → Prop}
    (hirr : ∀ a, ¬R a a) (hasymm : ∀ a b, R a b → ¬R b a) :
    ∀ {L : List α}, L.Pairwise R → ∀ (u v : α → Bool),
      List.Lex (fun a b : Bool ↦ a = false ∧ b = true) (L.map u) (L.map v) ↔
        ∃ x ∈ L, (∀ y ∈ L, R y x → u y = v y) ∧ u x = false ∧ v x = true
  | [], _, u, v => by simp
  | a :: L, hP, u, v => by
      rw [List.pairwise_cons] at hP
      constructor
      · intro hlex
        rw [List.map_cons, List.map_cons, listLex_cons_cons_iff] at hlex
        rcases hlex with hrel | ⟨heq, htail⟩
        · refine ⟨a, List.mem_cons_self, fun y hy hyR ↦ ?_, hrel.1, hrel.2⟩
          rcases List.mem_cons.mp hy with hy_eq | hyL
          · rw [hy_eq] at hyR
            exact (hirr a hyR).elim
          · exact (hasymm a y (hP.1 y hyL) hyR).elim
        · obtain ⟨x, hxL, hagree, hux, hvx⟩ :=
            (listLex_map_iff_exists hirr hasymm hP.2 u v).mp htail
          refine ⟨x, List.mem_cons_of_mem a hxL, fun y hy hyR ↦ ?_, hux, hvx⟩
          rcases List.mem_cons.mp hy with rfl | hyL
          · exact heq
          · exact hagree y hyL hyR
      · rintro ⟨x, hx, hagree, hux, hvx⟩
        rcases List.mem_cons.mp hx with rfl | hxL
        · exact List.Lex.rel ⟨hux, hvx⟩
        · have hua : u a = v a := hagree a List.mem_cons_self (hP.1 x hxL)
          rw [List.map_cons, List.map_cons, hua]
          refine List.Lex.cons ((listLex_map_iff_exists hirr hasymm hP.2 u v).mpr ?_)
          exact ⟨x, hxL, fun y hy hyR ↦ hagree y (List.mem_cons_of_mem a hy) hyR, hux, hvx⟩

private lemma finRange_pairwise_lt (n : ℕ) : (List.finRange n).Pairwise (· < ·) := by
  rw [List.pairwise_iff_getElem]
  intro i j _ _ hij
  simp only [List.getElem_finRange]
  exact hij

private lemma finRange_succ_eq_append (n : ℕ) :
    List.finRange (n + 1) = (List.finRange n).map Fin.castSucc ++ [Fin.last n] := by
  refine List.ext_getElem (by simp) fun k hk₁ hk₂ ↦ ?_
  by_cases hkn : k < n
  · rw [List.getElem_append_left (by simp [hkn])]
    simp
  · have hkeq : k = n := by
      simp only [List.length_finRange] at hk₁
      omega
    subst hkeq
    rw [List.getElem_append_right (by simp)]
    ext
    simp

/-! ### Upper-Triangular Column-Major Enumeration -/

section UpperTriangular

/-- The column-by-column list of strictly upper-triangular index pairs `(i, j)` in `Fin n × Fin n`
with `i < j`, ordered primarily by increasing column `j` and secondarily by increasing row `i`. -/
def upperTriangularPairs (n : ℕ) : List (Fin n × Fin n) :=
  (List.finRange n).flatMap fun j ↦
    (List.finRange j.1).map fun i ↦ (⟨i.1, Nat.lt_trans i.2 j.2⟩, j)

/-- Definitional expansion of `SimpleGraph.upperTriangularPairs`. -/
theorem upperTriangularPairs_def (n : ℕ) :
    upperTriangularPairs n =
      (List.finRange n).flatMap fun j ↦
        (List.finRange j.1).map fun i ↦ (⟨i.1, Nat.lt_trans i.2 j.2⟩, j) := by
  unfold upperTriangularPairs
  rfl

/-- For `n = 0`, there are no upper-triangular vertex pairs. -/
theorem upperTriangularPairs_zero : upperTriangularPairs 0 = [] := by
  simp [upperTriangularPairs]

/-- Inductive column decomposition of `SimpleGraph.upperTriangularPairs (n + 1)` into the pairs
of `Fin n` embedded via `Fin.castSucc`, followed by column `Fin.last n`. -/
theorem upperTriangularPairs_succ (n : ℕ) :
    upperTriangularPairs (n + 1) =
      (upperTriangularPairs n).map (Prod.map Fin.castSucc Fin.castSucc) ++
        (List.finRange n).map fun i ↦ (Fin.castSucc i, Fin.last n) := by
  rw [upperTriangularPairs, finRange_succ_eq_append, List.flatMap_append, List.flatMap_map,
    List.flatMap_singleton]
  congr 1
  rw [upperTriangularPairs, List.map_flatMap]
  refine List.flatMap_congr fun j _ ↦ ?_
  rw [List.map_map]
  rfl

/-- The list `SimpleGraph.upperTriangularPairs n` has length `n.choose 2`. -/
@[simp]
theorem upperTriangularPairs_length (n : ℕ) :
    (upperTriangularPairs n).length = n.choose 2 := by
  induction n with
  | zero => simp [upperTriangularPairs_zero]
  | succ n ih =>
    rw [upperTriangularPairs_succ, List.length_append, List.length_map, List.length_map,
      List.length_finRange, ih]
    have hch : (n + 1).choose 2 = n.choose 1 + n.choose 2 := Nat.choose_succ_succ n 1
    rw [hch, Nat.choose_one_right]
    omega

/-- A pair `(i, j)` belongs to `SimpleGraph.upperTriangularPairs n` if and only if `i < j`. -/
@[simp]
theorem mem_upperTriangularPairs_iff {n : ℕ} {i j : Fin n} :
    (i, j) ∈ upperTriangularPairs n ↔ i < j := by
  simp only [upperTriangularPairs, List.mem_flatMap, List.mem_finRange, true_and, List.mem_map,
    Prod.mk.injEq]
  constructor
  · rintro ⟨j', k, hk, rfl⟩
    have hval : k.1 = i.1 := congrArg Fin.val hk
    change i.1 < j'.1
    rw [← hval]
    exact k.2
  · intro hij
    exact ⟨j, ⟨i.1, hij⟩, Fin.ext rfl, rfl⟩

private def ColMajorLT {n : ℕ} (p q : Fin n × Fin n) : Prop :=
  p.2 < q.2 ∨ (p.2 = q.2 ∧ p.1 < q.1)

private lemma colMajorLT_irrefl {n : ℕ} (p : Fin n × Fin n) : ¬ColMajorLT p p := by
  rintro (h | ⟨_, h⟩) <;> exact lt_irrefl _ h

private lemma colMajorLT_asymm {n : ℕ} (p q : Fin n × Fin n) :
    ColMajorLT p q → ¬ColMajorLT q p := by
  rintro (h₁ | ⟨he₁, h₁⟩) (h₂ | ⟨he₂, h₂⟩)
  · exact lt_asymm h₁ h₂
  · rw [he₂] at h₁
    exact lt_irrefl _ h₁
  · rw [he₁] at h₂
    exact lt_irrefl _ h₂
  · exact lt_asymm h₁ h₂

private lemma upperTriangularPairs_pairwise (n : ℕ) :
    (upperTriangularPairs n).Pairwise ColMajorLT := by
  rw [upperTriangularPairs, List.pairwise_flatMap]
  refine ⟨fun j _ ↦ ?_, (finRange_pairwise_lt n).imp fun {j₁ j₂} hj p hp q hq ↦ ?_⟩
  · rw [List.pairwise_map]
    refine (finRange_pairwise_lt j.1).imp ?_
    intro a b hab
    exact Or.inr ⟨rfl, hab⟩
  · simp only [List.mem_map, List.mem_finRange, true_and] at hp hq
    rcases hp with ⟨_, rfl⟩
    rcases hq with ⟨_, rfl⟩
    exact Or.inl hj

/-- `SimpleGraph.upperTriangularPairs n` has no duplicate pairs. -/
theorem upperTriangularPairs_nodup (n : ℕ) : (upperTriangularPairs n).Nodup :=
  (upperTriangularPairs_pairwise n).imp
    (fun {a b} (h : ColMajorLT a b) (heq : a = b) ↦ colMajorLT_irrefl b (heq ▸ h))

/-- The Boolean list of adjacency entries of `G : SimpleGraph (Fin n)` along
`SimpleGraph.upperTriangularPairs n`, using classical decidability internally to avoid
`DecidableRel` instance diamonds. -/
noncomputable def upperTriangularEntries {n : ℕ} (G : SimpleGraph (Fin n)) : List Bool := by
  classical
  exact (upperTriangularPairs n).map fun p ↦ decide (G.Adj p.1 p.2)

/-- Definitional expansion of `SimpleGraph.upperTriangularEntries` under any `DecidableRel`. -/
theorem upperTriangularEntries_def {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    G.upperTriangularEntries =
      (upperTriangularPairs n).map fun p ↦ decide (G.Adj p.1 p.2) := by
  classical
  refine List.map_congr_left fun p _ ↦ ?_
  exact decide_eq_decide.mpr Iff.rfl

/-- The list `G.upperTriangularEntries` has length `n.choose 2`. -/
@[simp]
theorem upperTriangularEntries_length {n : ℕ} (G : SimpleGraph (Fin n)) :
    G.upperTriangularEntries.length = n.choose 2 := by
  classical
  rw [upperTriangularEntries_def, List.length_map, upperTriangularPairs_length]

/-- Two graphs on `Fin n` have equal upper-triangular adjacency lists if and only if they are
equal. -/
theorem upperTriangularEntries_eq_iff {n : ℕ} {G H : SimpleGraph (Fin n)} :
    G.upperTriangularEntries = H.upperTriangularEntries ↔ G = H := by
  classical
  constructor
  · intro heq
    rw [upperTriangularEntries_def G, upperTriangularEntries_def H] at heq
    have hmem : ∀ p ∈ upperTriangularPairs n,
        decide (G.Adj p.1 p.2) = decide (H.Adj p.1 p.2) := by
      intro p hp
      obtain ⟨k, hk, hpk⟩ := List.mem_iff_getElem.mp hp
      have hget := congrArg (fun l ↦ l[k]?) heq
      simp only [List.getElem?_map, List.getElem?_eq_getElem hk, Option.map_some,
        Option.some.injEq] at hget
      rwa [← hpk]
    ext u v
    rcases lt_trichotomy u v with huv | rfl | hvu
    · have hdec := hmem (u, v) (mem_upperTriangularPairs_iff.mpr huv)
      simpa [decide_eq_decide] using hdec
    · simp
    · have hdec := hmem (v, u) (mem_upperTriangularPairs_iff.mpr hvu)
      simp only [decide_eq_decide] at hdec
      exact ⟨fun h ↦ (hdec.mp h.symm).symm, fun h ↦ (hdec.mpr h.symm).symm⟩
  · rintro rfl
    rfl

end UpperTriangular

/-! ### Column-Lexicographic Order on `SimpleGraph (Fin n)` -/

section ColLexOrder

/-- Strict column-lexicographic comparison on `SimpleGraph (Fin n)`: `ColLexLT G H` holds when
the upper-triangular column-major Boolean string of `G` precedes that of `H` with `false < true`.
-/
def ColLexLT {n : ℕ} (G H : SimpleGraph (Fin n)) : Prop :=
  List.Lex (fun a b : Bool ↦ a = false ∧ b = true)
    (upperTriangularEntries G) (upperTriangularEntries H)

/-- Definitional expansion of `SimpleGraph.ColLexLT`. -/
theorem colLexLT_def {n : ℕ} (G H : SimpleGraph (Fin n)) :
    ColLexLT G H =
      List.Lex (fun a b : Bool ↦ a = false ∧ b = true)
        (upperTriangularEntries G) (upperTriangularEntries H) := by
  unfold ColLexLT
  rfl

/-- Explicit first-difference witness characterization of `SimpleGraph.ColLexLT`: `G < H` in
column-lexicographic order if and only if there is a pair `(j, i)` with `i < j` such that `G`
and `H` agree on all strictly upper-triangular pairs preceding `(i, j)` in column-major order,
with `¬G.Adj i j` and `H.Adj i j`. -/
theorem colLexLT_iff_exists {n : ℕ} {G H : SimpleGraph (Fin n)} :
    ColLexLT G H ↔
      ∃ j i : Fin n, i < j ∧
        (∀ i' j' : Fin n, i' < j' → (j' < j ∨ (j' = j ∧ i' < i)) →
          (G.Adj i' j' ↔ H.Adj i' j')) ∧
        ¬G.Adj i j ∧ H.Adj i j := by
  classical
  rw [colLexLT_def, upperTriangularEntries_def G, upperTriangularEntries_def H,
    listLex_map_iff_exists colMajorLT_irrefl colMajorLT_asymm (upperTriangularPairs_pairwise n)]
  constructor
  · rintro ⟨⟨i, j⟩, hij, hagree, hG, hH⟩
    rw [mem_upperTriangularPairs_iff] at hij
    refine ⟨j, i, hij, fun i' j' hij' hprior ↦ ?_, ?_, ?_⟩
    · have hdec := hagree (i', j') (mem_upperTriangularPairs_iff.mpr hij') hprior
      simpa [decide_eq_decide] using hdec
    · simpa using hG
    · simpa using hH
  · rintro ⟨j, i, hij, hagree, hG, hH⟩
    refine ⟨(i, j), mem_upperTriangularPairs_iff.mpr hij, fun ⟨i', j'⟩ hij' hprior ↦ ?_,
      by simpa using hG, by simpa using hH⟩
    rw [mem_upperTriangularPairs_iff] at hij'
    simp only [decide_eq_decide]
    exact hagree i' j' hij' hprior

/-- `SimpleGraph.ColLexLT` is irreflexive. -/
theorem colLexLT_irrefl {n : ℕ} (G : SimpleGraph (Fin n)) : ¬ColLexLT G G :=
  fun h ↦ listLex_bool_asymm h h

/-- `SimpleGraph.ColLexLT` is transitive. -/
theorem colLexLT_trans {n : ℕ} {G H K : SimpleGraph (Fin n)} :
    ColLexLT G H → ColLexLT H K → ColLexLT G K :=
  listLex_bool_trans

/-- `SimpleGraph.ColLexLT` is asymmetric. -/
theorem colLexLT_asymm {n : ℕ} {G H : SimpleGraph (Fin n)} :
    ColLexLT G H → ¬ColLexLT H G :=
  listLex_bool_asymm

/-- `SimpleGraph.ColLexLT` satisfies trichotomy. -/
theorem colLexLT_trichotomy {n : ℕ} (G H : SimpleGraph (Fin n)) :
    ColLexLT G H ∨ G = H ∨ ColLexLT H G := by
  rcases listLex_bool_trichotomy G.upperTriangularEntries H.upperTriangularEntries with
    h | heq | h
  · exact Or.inl h
  · exact Or.inr (Or.inl (upperTriangularEntries_eq_iff.mp heq))
  · exact Or.inr (Or.inr h)

/-- Non-strict column-lexicographic order on `SimpleGraph (Fin n)`. -/
def ColLexLE {n : ℕ} (G H : SimpleGraph (Fin n)) : Prop :=
  G = H ∨ ColLexLT G H

/-- Definitional expansion of `SimpleGraph.ColLexLE`. -/
theorem colLexLE_def {n : ℕ} (G H : SimpleGraph (Fin n)) :
    ColLexLE G H = (G = H ∨ ColLexLT G H) := by
  unfold ColLexLE
  rfl

/-- Logical characterization of `SimpleGraph.ColLexLE`. -/
theorem colLexLE_iff {n : ℕ} {G H : SimpleGraph (Fin n)} :
    ColLexLE G H ↔ G = H ∨ ColLexLT G H :=
  Iff.rfl

/-- `ColLexLE G H` holds if and only if `¬ColLexLT H G`. -/
theorem colLexLE_iff_not_colLexLT {n : ℕ} {G H : SimpleGraph (Fin n)} :
    ColLexLE G H ↔ ¬ColLexLT H G := by
  constructor
  · rintro (rfl | h) hlt
    · exact colLexLT_irrefl _ hlt
    · exact colLexLT_asymm h hlt
  · intro hnot
    rcases colLexLT_trichotomy G H with h | rfl | h
    · exact Or.inr h
    · exact Or.inl rfl
    · exact absurd h hnot

/-- `SimpleGraph.ColLexLE` is reflexive. -/
theorem colLexLE_refl {n : ℕ} (G : SimpleGraph (Fin n)) : ColLexLE G G :=
  Or.inl rfl

/-- `SimpleGraph.ColLexLE` is transitive. -/
theorem colLexLE_trans {n : ℕ} {G H K : SimpleGraph (Fin n)} :
    ColLexLE G H → ColLexLE H K → ColLexLE G K := by
  rintro (rfl | h₁) h₂
  · exact h₂
  · rcases h₂ with rfl | h₂
    · exact Or.inr h₁
    · exact Or.inr (colLexLT_trans h₁ h₂)

/-- `SimpleGraph.ColLexLE` is antisymmetric. -/
theorem colLexLE_antisymm {n : ℕ} {G H : SimpleGraph (Fin n)} :
    ColLexLE G H → ColLexLE H G → G = H := by
  rintro (rfl | h₁) (heq | h₂)
  · rfl
  · rfl
  · exact heq.symm
  · exact absurd h₂ (colLexLT_asymm h₁)

/-- `SimpleGraph.ColLexLE` is total. -/
theorem colLexLE_total {n : ℕ} (G H : SimpleGraph (Fin n)) :
    ColLexLE G H ∨ ColLexLE H G := by
  rcases colLexLT_trichotomy G H with h | rfl | h
  · exact Or.inl (Or.inr h)
  · exact Or.inl (Or.inl rfl)
  · exact Or.inr (Or.inr h)

end ColLexOrder

/-! ### Orderly Canonicity and Read–Faradzev Properties -/

section ReadFaradzev

/-- A labeled simple graph `G : SimpleGraph (Fin n)` is **orderly-canonical** (in the sense of
Read and Faradzev) if it is minimal in its isomorphism class under the column-lexicographic
order, i.e., `ColLexLE G (G.comap σ)` for every vertex permutation `σ : Equiv.Perm (Fin n)`. -/
def IsCanonicalOrderly {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  ∀ σ : Equiv.Perm (Fin n), ColLexLE G (G.comap σ)

/-- Definitional expansion of `SimpleGraph.IsCanonicalOrderly`. -/
theorem isCanonicalOrderly_def {n : ℕ} (G : SimpleGraph (Fin n)) :
    G.IsCanonicalOrderly = ∀ σ : Equiv.Perm (Fin n), ColLexLE G (G.comap σ) := by
  unfold IsCanonicalOrderly
  rfl

/-- Logical characterization of `SimpleGraph.IsCanonicalOrderly`. -/
theorem isCanonicalOrderly_iff {n : ℕ} {G : SimpleGraph (Fin n)} :
    G.IsCanonicalOrderly ↔ ∀ σ : Equiv.Perm (Fin n), ColLexLE G (G.comap σ) :=
  Iff.rfl

/-- `IsCanonicalOrderly` formulated equivalently via covariant permutation pushforward
`G.map σ`. -/
theorem isCanonicalOrderly_iff_map {n : ℕ} {G : SimpleGraph (Fin n)} :
    G.IsCanonicalOrderly ↔ ∀ σ : Equiv.Perm (Fin n), ColLexLE G (G.map σ) := by
  constructor
  · intro hG σ
    have hsymm : G.comap σ.symm = G.map σ := by
      simpa using G.comap_symm σ
    rw [← hsymm]
    exact hG σ.symm
  · intro hG σ
    have hsymm : G.map σ.symm = G.comap σ := by
      simpa using G.map_symm σ
    rw [← hsymm]
    exact hG σ.symm

/-- Failure of orderly canonicity is witnessed by a permutation yielding a strictly smaller
column-lexicographic relabeling. -/
theorem not_isCanonicalOrderly_iff_exists_perm {n : ℕ} {G : SimpleGraph (Fin n)} :
    ¬G.IsCanonicalOrderly ↔ ∃ σ : Equiv.Perm (Fin n), ColLexLT (G.comap σ) G := by
  simp only [isCanonicalOrderly_iff, not_forall, colLexLE_iff_not_colLexLT, not_not]

/-- Two isomorphic orderly-canonical graphs on `Fin n` are equal. -/
theorem IsCanonicalOrderly.eq_of_iso {n : ℕ} {G H : SimpleGraph (Fin n)}
    (hG : G.IsCanonicalOrderly) (hH : H.IsCanonicalOrderly) (e : G ≃g H) : G = H := by
  let σ : Equiv.Perm (Fin n) := e.toEquiv
  have h1 : H.comap σ = G := by
    ext u v
    exact e.map_rel_iff
  have h2 : G.comap σ.symm = H := by
    ext u v
    exact e.symm.map_rel_iff
  exact colLexLE_antisymm (h2 ▸ hG σ.symm) (h1 ▸ hH σ)

/-- **Read–Faradzev Property (1) (Canonical Representative Existence and Uniqueness)**: every
`G : SimpleGraph (Fin n)` is isomorphic to a unique orderly-canonical graph on `Fin n`. -/
theorem existsUnique_iso_isCanonicalOrderly {n : ℕ} (G : SimpleGraph (Fin n)) :
    ∃! H : SimpleGraph (Fin n), Nonempty (G ≃g H) ∧ H.IsCanonicalOrderly := by
  have hmin : ∀ s : Finset (Equiv.Perm (Fin n)), s.Nonempty →
      ∃ τ ∈ s, ∀ σ ∈ s, ColLexLE (G.comap τ) (G.comap σ) := by
    intro s hs
    induction s using Finset.induction with
    | empty => cases hs with | intro x hx => simp at hx
    | insert a s ha ih =>
      by_cases hs0 : s.Nonempty
      · obtain ⟨τ, hτs, hτmin⟩ := ih hs0
        rcases colLexLE_total (G.comap a) (G.comap τ) with hle | hle
        · refine ⟨a, Finset.mem_insert_self a s, fun σ hσ ↦ ?_⟩
          rcases Finset.mem_insert.mp hσ with rfl | hσs
          · exact colLexLE_refl _
          · exact colLexLE_trans hle (hτmin σ hσs)
        · refine ⟨τ, Finset.mem_insert_of_mem hτs, fun σ hσ ↦ ?_⟩
          rcases Finset.mem_insert.mp hσ with rfl | hσs
          · exact hle
          · exact hτmin σ hσs
      · rw [Finset.not_nonempty_iff_eq_empty] at hs0
        subst hs0
        exact ⟨a, Finset.mem_insert_self a ∅, fun σ hσ ↦ by
          rw [Finset.mem_singleton.mp hσ]
          exact colLexLE_refl _⟩
  obtain ⟨τ, -, hτmin⟩ := hmin Finset.univ ⟨1, Finset.mem_univ 1⟩
  refine ⟨G.comap τ, ⟨⟨(Iso.comap τ G).symm⟩, fun σ ↦ ?_⟩, ?_⟩
  · have hcomp : (G.comap τ).comap σ = G.comap (τ * σ) := rfl
    rw [hcomp]
    exact hτmin (τ * σ) (Finset.mem_univ _)
  · rintro H ⟨⟨e⟩, hH⟩
    exact hH.eq_of_iso (fun σ ↦ by
      have hcomp : (G.comap τ).comap σ = G.comap (τ * σ) := rfl
      rw [hcomp]
      exact hτmin (τ * σ) (Finset.mem_univ _)) (e.symm.trans (Iso.comap τ G).symm)

/-- The induced subgraph of `G : SimpleGraph (Fin (n + 1))` on the first `n` vertices
`{0, ..., n - 1}`, obtained by deleting vertex `Fin.last n`. -/
def prefixSubgraph' {n : ℕ} (G : SimpleGraph (Fin (n + 1))) : SimpleGraph (Fin n) :=
  G.comap Fin.castSucc

/-- Definitional expansion of `SimpleGraph.prefixSubgraph`. -/
theorem prefixSubgraph_def {n : ℕ} (G : SimpleGraph (Fin (n + 1))) :
    G.prefixSubgraph' = G.comap Fin.castSucc := by
  unfold prefixSubgraph'
  rfl

/-- Adjacency characterization for `SimpleGraph.prefixSubgraph`. -/
@[simp]
theorem prefixSubgraph_adj' {n : ℕ} (G : SimpleGraph (Fin (n + 1))) (u v : Fin n) :
    G.prefixSubgraph'.Adj u v ↔ G.Adj u.castSucc v.castSucc :=
  Iff.rfl

private lemma upperTriangularEntries_succ_eq {n : ℕ} (G : SimpleGraph (Fin (n + 1))) :
    G.upperTriangularEntries =
      G.prefixSubgraph'.upperTriangularEntries ++
        (List.finRange n).map fun i ↦ by
          classical exact decide (G.Adj i.castSucc (Fin.last n)) := by
  classical
  rw [upperTriangularEntries_def G, upperTriangularEntries_def G.prefixSubgraph',
    upperTriangularPairs_succ, List.map_append, List.map_map, List.map_map]
  rfl

private def extendFun {n : ℕ} (f : Fin n → Fin n) (x : Fin (n + 1)) : Fin (n + 1) :=
  if hx : x.1 < n then (f ⟨x.1, hx⟩).castSucc else Fin.last n

private lemma extendFun_castSucc {n : ℕ} (f : Fin n → Fin n) (i : Fin n) :
    extendFun f i.castSucc = (f i).castSucc := by
  unfold extendFun
  split_ifs with h
  · exact congrArg Fin.castSucc (congrArg f (Fin.ext rfl))
  · exact absurd i.2 h

private lemma extendFun_last {n : ℕ} (f : Fin n → Fin n) :
    extendFun f (Fin.last n) = Fin.last n := by
  unfold extendFun
  split_ifs with h
  · simp at h
  · rfl

private def extendPerm {n : ℕ} (σ : Equiv.Perm (Fin n)) : Equiv.Perm (Fin (n + 1)) where
  toFun := extendFun σ
  invFun := extendFun σ.symm
  left_inv x := by
    induction x using Fin.lastCases with
    | last => simp [extendFun_last]
    | cast i => simp [extendFun_castSucc]
  right_inv x := by
    induction x using Fin.lastCases with
    | last => simp [extendFun_last]
    | cast i => simp [extendFun_castSucc]

private lemma extendPerm_castSucc {n : ℕ} (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    extendPerm σ i.castSucc = (σ i).castSucc :=
  extendFun_castSucc σ i

private lemma prefixSubgraph_comap_extendPerm {n : ℕ} (G : SimpleGraph (Fin (n + 1)))
    (σ : Equiv.Perm (Fin n)) :
    (G.comap (extendPerm σ)).prefixSubgraph' = G.prefixSubgraph'.comap σ := by
  ext u v
  simp [prefixSubgraph_adj', extendPerm_castSucc]

/-- **Read–Faradzev Property (2) (Hereditariness of Canonical Orderly Graphs)**: if
`G : SimpleGraph (Fin (n + 1))` is orderly-canonical, then so is its prefix subgraph
`G.prefixSubgraph` on the first `n` vertices. -/
theorem IsCanonicalOrderly.prefixSubgraph' {n : ℕ} {G : SimpleGraph (Fin (n + 1))}
    (hG : G.IsCanonicalOrderly) : G.prefixSubgraph'.IsCanonicalOrderly := by
  intro σ
  rw [colLexLE_iff_not_colLexLT]
  intro hlt
  have hlt_ext : ColLexLT ((G.comap (extendPerm σ)).prefixSubgraph') G.prefixSubgraph' := by
    rwa [prefixSubgraph_comap_extendPerm]
  have hcol_ext : ColLexLT (G.comap (extendPerm σ)) G := by
    rw [colLexLT_def, upperTriangularEntries_succ_eq (G.comap (extendPerm σ)),
      upperTriangularEntries_succ_eq G]
    exact listLex_bool_append_left (by simp) hlt_ext
  exact (colLexLE_iff_not_colLexLT.mp (hG (extendPerm σ))) hcol_ext

/-- Orderly-pruning contrapositive: if the prefix subgraph of `G` is not orderly-canonical, then
`G` itself cannot be orderly-canonical. -/
theorem not_isCanonicalOrderly_of_not_prefixSubgraph {n : ℕ} {G : SimpleGraph (Fin (n + 1))}
    (h : ¬G.prefixSubgraph'.IsCanonicalOrderly) : ¬G.IsCanonicalOrderly :=
  fun hG ↦ h hG.prefixSubgraph'

end ReadFaradzev

/-! ### Codish–Miller–Prosser–Stuckey Static Symmetry Breaking -/

section CodishSymmetryBreaking

/-- The `i`-th row of the adjacency matrix of `G : SimpleGraph (Fin n)` with columns `i` and `j`
removed, in increasing order of column index `k ∈ Fin n`. -/
noncomputable def rowWithout {n : ℕ} (G : SimpleGraph (Fin n)) (i j : Fin n) : List Bool := by
  classical
  exact ((List.finRange n).filter fun k ↦ k ≠ i ∧ k ≠ j).map fun k ↦ decide (G.Adj i k)

/-- Definitional expansion of `SimpleGraph.rowWithout` under any `DecidableRel`. -/
theorem rowWithout_def {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (i j : Fin n) :
    G.rowWithout i j =
      ((List.finRange n).filter fun k ↦ k ≠ i ∧ k ≠ j).map fun k ↦ decide (G.Adj i k) := by
  classical
  refine List.map_congr_left fun k _ ↦ ?_
  exact decide_eq_decide.mpr Iff.rfl

private lemma filter_ne_comm_eq {n : ℕ} (i j : Fin n) :
    ((List.finRange n).filter fun k ↦ decide (k ≠ j ∧ k ≠ i)) =
      ((List.finRange n).filter fun k ↦ decide (k ≠ i ∧ k ≠ j)) := by
  refine List.filter_congr fun k _ ↦ ?_
  simp [and_comm]

/-- For distinct vertices `i ≠ j`, `G.rowWithout i j` has length `n - 2`. -/
theorem rowWithout_length {n : ℕ} (G : SimpleGraph (Fin n)) {i j : Fin n} (hij : i ≠ j) :
    (G.rowWithout i j).length = n - 2 := by
  classical
  rw [rowWithout_def, List.length_map]
  have hnd : ((List.finRange n).filter fun k ↦ decide (k ≠ i ∧ k ≠ j)).Nodup :=
    (List.nodup_finRange n).filter _
  rw [← List.toFinset_card_of_nodup hnd]
  have hset : ((List.finRange n).filter fun k ↦ decide (k ≠ i ∧ k ≠ j)).toFinset =
      Finset.univ \ ({i, j} : Finset (Fin n)) := by
    ext k
    simp
  rw [hset, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
    Fintype.card_fin, Finset.card_pair hij]

/-- A graph `G : SimpleGraph (Fin n)` satisfies the **Codish–Miller–Prosser–Stuckey static
symmetry-breaking predicate** if for all vertices `i < j`, the `i`-th row without columns
`{i, j}` is lexicographically `≤` the `j`-th row without columns `{i, j}` (with `false < true`).
-/
def IsCodishSymBroken {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  ∀ i j : Fin n, i < j →
    rowWithout G i j = rowWithout G j i ∨
      List.Lex (fun a b : Bool ↦ a = false ∧ b = true) (rowWithout G i j) (rowWithout G j i)

/-- Definitional expansion of `SimpleGraph.IsCodishSymBroken`. -/
theorem isCodishSymBroken_def {n : ℕ} (G : SimpleGraph (Fin n)) :
    G.IsCodishSymBroken =
      (∀ i j : Fin n, i < j →
        rowWithout G i j = rowWithout G j i ∨
          List.Lex (fun a b : Bool ↦ a = false ∧ b = true)
            (rowWithout G i j) (rowWithout G j i)) := by
  unfold IsCodishSymBroken
  rfl

/-- Logical characterization of `SimpleGraph.IsCodishSymBroken`. -/
theorem isCodishSymBroken_iff {n : ℕ} {G : SimpleGraph (Fin n)} :
    G.IsCodishSymBroken ↔
      ∀ i j : Fin n, i < j →
        rowWithout G i j = rowWithout G j i ∨
          List.Lex (fun a b : Bool ↦ a = false ∧ b = true)
            (rowWithout G i j) (rowWithout G j i) :=
  Iff.rfl

/-- **Codish–Miller–Prosser–Stuckey Symmetry-Breaking Theorem**: every orderly-canonical graph
`G : SimpleGraph (Fin n)` satisfies `SimpleGraph.IsCodishSymBroken`, proved by applying the
orderly condition to the transposition `Equiv.swap i j`. -/
theorem IsCanonicalOrderly.isCodishSymBroken {n : ℕ} {G : SimpleGraph (Fin n)}
    (hG : G.IsCanonicalOrderly) : G.IsCodishSymBroken := by
  classical
  intro i j hij
  let σ : Equiv.Perm (Fin n) := Equiv.swap i j
  let H : SimpleGraph (Fin n) := G.comap σ
  have hcol : ColLexLE G H := hG σ
  have hL_pair : ((List.finRange n).filter fun k ↦ decide (k ≠ i ∧ k ≠ j)).Pairwise (· < ·) :=
    (finRange_pairwise_lt n).filter _
  rw [rowWithout_def G i j, rowWithout_def G j i, filter_ne_comm_eq i j]
  rcases colLexLE_iff.mp hcol with heq | hlt
  · left
    refine List.map_congr_left fun k hk ↦ ?_
    simp only [List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq] at hk
    have hσk : σ k = k := Equiv.swap_apply_of_ne_of_ne hk.1 hk.2
    have hσi : σ i = j := Equiv.swap_apply_left i j
    have hadj : G.Adj i k ↔ G.Adj j k := by
      have h1 : G.Adj i k ↔ H.Adj i k := by rw [← heq]
      simpa [H, comap_adj, hσi, hσk] using h1
    exact decide_eq_decide.mpr hadj
  · right
    rw [listLex_map_iff_exists (fun _ ↦ lt_irrefl _) (fun _ _ ↦ lt_asymm) hL_pair]
    obtain ⟨v, u, huv, hagree, hGu, hHu⟩ := colLexLT_iff_exists.mp hlt
    have hσu_or : u = i ∨ u = j ∨ v = i ∨ v = j := by
      by_contra hnot
      push Not at hnot
      rcases hnot with ⟨hui, huj, hvi, hvj⟩
      have hσu : σ u = u := Equiv.swap_apply_of_ne_of_ne hui huj
      have hσv : σ v = v := Equiv.swap_apply_of_ne_of_ne hvi hvj
      have hsame : H.Adj u v ↔ G.Adj u v := by simp [H, comap_adj, hσu, hσv]
      exact hGu (hsame.mp hHu)
    have hnot_ij : ¬(u = i ∧ v = j) := by
      rintro ⟨hu_eq, hv_eq⟩
      rw [hu_eq, hv_eq] at hGu hHu
      have hsame : H.Adj i j ↔ G.Adj i j := by
        simpa [H, σ, comap_adj, Equiv.swap_apply_left, Equiv.swap_apply_right] using
          G.adj_comm j i
      exact hGu (hsame.mp hHu)
    rcases hσu_or with hui_eq | huj_eq | hvi_eq | hvj_eq
    · -- Case u = i, so v ≠ j
      have hvj : v ≠ j := fun h ↦ hnot_ij ⟨hui_eq, h⟩
      have hvi : v ≠ i := hui_eq ▸ huv.ne'
      have hiv : i < v := hui_eq ▸ huv
      have hGni : ¬G.Adj i v := hui_eq ▸ hGu
      have hHu' : H.Adj i v := hui_eq ▸ hHu
      have hσv : σ v = v := Equiv.swap_apply_of_ne_of_ne hvi hvj
      have hσi : σ i = j := Equiv.swap_apply_left i j
      simp only [H, comap_adj, hσi, hσv] at hHu'
      refine ⟨v, by simp [hvi, hvj], fun k' hk' hkk' ↦ ?_, by simp [hGni], by simp [hHu']⟩
      simp only [List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq] at hk'
      have hσk' : σ k' = k' := Equiv.swap_apply_of_ne_of_ne hk'.1 hk'.2
      rcases lt_trichotomy k' i with hk'i | rfl | hik'
      · have h1 := hagree k' i hk'i (Or.inl hiv)
        simp only [H, comap_adj, hσk', hσi] at h1
        exact decide_eq_decide.mpr ⟨fun h ↦ (h1.mp h.symm).symm, fun h ↦ (h1.mpr h.symm).symm⟩
      · exact absurd rfl hk'.1
      · have h1 := hagree i k' hik' (Or.inl hkk')
        simp only [H, comap_adj, hσk', hσi] at h1
        exact decide_eq_decide.mpr h1
    · -- Case u = j, so i < j < v (impossible)
      exfalso
      have hjv : j < v := huj_eq ▸ huv
      have hiv : i < v := lt_trans hij hjv
      have h1 := hagree i v hiv (Or.inr ⟨rfl, huj_eq ▸ hij⟩)
      have hσi : σ i = j := Equiv.swap_apply_left i j
      have hσv : σ v = v := Equiv.swap_apply_of_ne_of_ne (ne_of_gt hiv) (ne_of_gt hjv)
      simp only [H, comap_adj, hσi, hσv] at h1
      have hHu' : H.Adj j v := huj_eq ▸ hHu
      have hσj : σ j = i := Equiv.swap_apply_right i j
      simp only [H, comap_adj, hσj, hσv] at hHu'
      exact (huj_eq ▸ hGu) (h1.mp hHu')
    · -- Case v = i, so u < i < j
      have hui : u ≠ i := (hvi_eq ▸ huv).ne
      have huj : u ≠ j := (lt_trans (hvi_eq ▸ huv) hij).ne
      have hui_lt : u < i := hvi_eq ▸ huv
      have hσu : σ u = u := Equiv.swap_apply_of_ne_of_ne hui huj
      have hσi : σ i = j := Equiv.swap_apply_left i j
      have hHu' : H.Adj u i := hvi_eq ▸ hHu
      simp only [H, comap_adj, hσu, hσi] at hHu'
      have hGni : ¬G.Adj i u := fun h ↦ (hvi_eq ▸ hGu) h.symm
      refine ⟨u, by simp [hui, huj], fun k' hk' hkk' ↦ ?_, by simp [hGni], by simp [hHu'.symm]⟩
      simp only [List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq] at hk'
      have hk'i_lt : k' < i := lt_trans hkk' hui_lt
      have h1 := hagree k' i hk'i_lt (Or.inr ⟨hvi_eq.symm, hkk'⟩)
      have hσk' : σ k' = k' := Equiv.swap_apply_of_ne_of_ne hk'.1 hk'.2
      simp only [H, comap_adj, hσk', hσi] at h1
      exact decide_eq_decide.mpr ⟨fun h ↦ (h1.mp h.symm).symm, fun h ↦ (h1.mpr h.symm).symm⟩
    · -- Case v = j, so u < j and u ≠ i (impossible)
      exfalso
      have hui : u ≠ i := fun h ↦ hnot_ij ⟨h, hvj_eq⟩
      have huj : u ≠ j := (hvj_eq ▸ huv).ne
      have hσu : σ u = u := Equiv.swap_apply_of_ne_of_ne hui huj
      have hσj : σ j = i := Equiv.swap_apply_right i j
      have hHu' : H.Adj u j := hvj_eq ▸ hHu
      simp only [H, comap_adj, hσu, hσj] at hHu'
      have hGnj : ¬G.Adj u j := hvj_eq ▸ hGu
      rcases lt_trichotomy u i with hu_lt | rfl | hi_lt
      · have h1 := hagree u i hu_lt (Or.inl (hvj_eq ▸ hij))
        have hσi : σ i = j := Equiv.swap_apply_left i j
        simp only [H, comap_adj, hσu, hσi] at h1
        exact hGnj (h1.mp hHu')
      · exact absurd rfl hui
      · have h1 := hagree i u hi_lt (Or.inl (hvj_eq ▸ huv))
        have hσi : σ i = j := Equiv.swap_apply_left i j
        simp only [H, comap_adj, hσi, hσu] at h1
        exact hGnj (h1.mp hHu'.symm).symm

/-- Every graph `G : SimpleGraph (Fin n)` is isomorphic to a graph satisfying the Codish
static symmetry-breaking predicate. -/
theorem exists_iso_isCodishSymBroken {n : ℕ} (G : SimpleGraph (Fin n)) :
    ∃ H : SimpleGraph (Fin n), Nonempty (G ≃g H) ∧ H.IsCodishSymBroken := by
  obtain ⟨H, hGH, hH⟩ := (existsUnique_iso_isCanonicalOrderly G).exists
  exact ⟨H, hGH, hH.isCodishSymBroken⟩

/-- The edgeless graph `⊥ : SimpleGraph (Fin n)` is orderly-canonical. -/
@[simp]
theorem isCanonicalOrderly_bot (n : ℕ) : (⊥ : SimpleGraph (Fin n)).IsCanonicalOrderly := by
  intro σ
  rw [comap_bot]
  exact colLexLE_refl _

/-- The complete graph `⊤ : SimpleGraph (Fin n)` is orderly-canonical. -/
@[simp]
theorem isCanonicalOrderly_top (n : ℕ) : (⊤ : SimpleGraph (Fin n)).IsCanonicalOrderly := by
  intro σ
  have htop : (⊤ : SimpleGraph (Fin n)).comap σ = ⊤ := comap_top σ.injective
  rw [htop]
  exact colLexLE_refl _

end CodishSymmetryBreaking

end SimpleGraph
