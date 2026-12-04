module

public import PaperLib.Combinatorics.SimpleGraph.KneserOddGirth
public import PaperLib.Combinatorics.SimpleGraph.MaxAverageDegree

/-!
# Sparse High-Odd-Girth Graphs and the Chen–Raspaud Conjecture

This module defines the level-`k` sparse high-odd-girth property `SimpleGraph.IsSparseHighOddGirth`
and the open **Chen–Raspaud conjecture** (Chen–Raspaud, 2010) on finite simple graphs via
`SimpleGraph.maxAverageDegree`, `SimpleGraph.eoddGirth`, and `SimpleGraph.kneserGraph`: for every
integer `k ≥ 2`, every finite simple graph `G` satisfying
`G.maxAverageDegree < (2 * k + 1) / k` and `2 * k + 1 ≤ G.eoddGirth` admits a graph homomorphism
`G →g kneserGraph (Fin (2 * k + 1)) k`.

## Main declarations

- `SimpleGraph.IsSparseHighOddGirth`: the level-`k` (`1 ≤ k`) sparse high-odd-girth predicate
  `G.maxAverageDegree * k < 2 * k + 1` (equivalently `mad(G) < (2 * k + 1) / k`) and
  `((2 * k + 1 : ℕ) : ℕ∞) ≤ G.eoddGirth`, with `_def`, `_iff`, isomorphism invariance,
  induced-subgraph hereditary closure, and unconditional general families
  (`isSparseHighOddGirth_bot`, `isSparseHighOddGirth_of_isBipartite`,
  `isSparseHighOddGirth_of_isAcyclic`, `isSparseHighOddGirth_cycleGraph_odd`).
- `SimpleGraph.LevelChenRaspaudConjecture`, `SimpleGraph.ChenRaspaudConjecture`: canonical open
  conjecture predicates (`∀ (n : ℕ) (G : SimpleGraph (Fin n)), ...`), with `_def`,
  `@[simp, grind =]` `_iff`, and universe-polymorphic elimination
  `SimpleGraph.LevelChenRaspaudConjecture.nonempty_hom` /
  `SimpleGraph.ChenRaspaudConjecture.nonempty_hom` and `Fintype` equivalences.
- **Unconditional homomorphism theorems under standard Lean axioms**:
  - `SimpleGraph.nonempty_hom_completeGraph_two_kneserGraph`: `K_2 →g K(2k + 1, k)` for `1 ≤ k`.
  - `SimpleGraph.nonempty_hom_kneserGraph_of_isBipartite`: every bipartite graph maps
    homomorphically to `K(2k + 1, k)` for `1 ≤ k`.
  - `SimpleGraph.nonempty_hom_kneserGraph_of_maxAverageDegree_lt_two`: every finite graph with
    `G.maxAverageDegree < 2` is acyclic, hence bipartite and homomorphic to `K(2k + 1, k)` for
    `1 ≤ k`.
  - `SimpleGraph.levelChenRaspaudConjecture_one`: the `k = 1` case holds unconditionally via
    `2`-degeneracy and `K(3, 1) ≃g K_3`.
- **Concrete witnesses**: `cycleGraph 5` satisfies `IsSparseHighOddGirth 2` and maps to `K(5, 2)`,
  while `⊤ : SimpleGraph (Fin 4)` shows sharpness of `mad < 3` at `k = 1`.
-/

public section

namespace SimpleGraph

/-! ### 1. Sparse High-Odd-Girth Predicate and Canonical Open Conjecture Statements -/

section Definitions

variable {V W : Type*}

/-- A finite simple graph `G` has level-`k` (`1 ≤ k`) sparse high odd girth if
`1 ≤ k`, `G.maxAverageDegree * k < 2 * k + 1` (equivalently `mad(G) < (2 * k + 1) / k`), and
`((2 * k + 1 : ℕ) : ℕ∞) ≤ G.eoddGirth`. -/
def IsSparseHighOddGirth [Fintype V] (G : SimpleGraph V) (k : ℕ) : Prop :=
  1 ≤ k ∧ G.maxAverageDegree * (k : ℝ) < 2 * (k : ℝ) + 1 ∧ ((2 * k + 1 : ℕ) : ℕ∞) ≤ G.eoddGirth

/-- Definitional expansion of `SimpleGraph.IsSparseHighOddGirth`. -/
lemma isSparseHighOddGirth_def [Fintype V] (G : SimpleGraph V) (k : ℕ) :
    G.IsSparseHighOddGirth k =
      (1 ≤ k ∧ G.maxAverageDegree * (k : ℝ) < 2 * (k : ℝ) + 1 ∧
        ((2 * k + 1 : ℕ) : ℕ∞) ≤ G.eoddGirth) := by
  rfl

/-- Logical characterization of `SimpleGraph.IsSparseHighOddGirth` for `1 ≤ k`. -/
@[simp, grind =]
lemma isSparseHighOddGirth_iff [Fintype V] {G : SimpleGraph V} {k : ℕ} (hk : 1 ≤ k) :
    G.IsSparseHighOddGirth k ↔
      G.maxAverageDegree < (2 * (k : ℝ) + 1) / (k : ℝ) ∧
        ((2 * k + 1 : ℕ) : ℕ∞) ≤ G.eoddGirth := by
  simp only [IsSparseHighOddGirth, hk, true_and,
    lt_div_iff₀ ((Nat.cast_pos (α := ℝ)).mpr hk)]

/-- No finite simple graph has `IsSparseHighOddGirth` at `k = 0`. -/
lemma not_isSparseHighOddGirth_zero [Fintype V] (G : SimpleGraph V) :
    ¬ G.IsSparseHighOddGirth 0 :=
  fun h ↦ absurd h.1 (by decide)

/-- `IsSparseHighOddGirth` is invariant under graph isomorphism. -/
theorem Iso.isSparseHighOddGirth_iff [Fintype V] [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) (k : ℕ) :
    G.IsSparseHighOddGirth k ↔ H.IsSparseHighOddGirth k := by
  simp [IsSparseHighOddGirth, e.maxAverageDegree_eq, e.eoddGirth_eq]

/-- Induced embeddings preserve `IsSparseHighOddGirth` downward. -/
theorem IsSparseHighOddGirth.of_embedding [Fintype V] [Fintype W] {H : SimpleGraph W}
    {G : SimpleGraph V} {k : ℕ} (hG : G.IsSparseHighOddGirth k) (f : H ↪g G) :
    H.IsSparseHighOddGirth k := by
  refine ⟨hG.1, ?_, hG.2.2.trans f.isContained.eoddGirth_le⟩
  exact lt_of_le_of_lt
    (mul_le_mul_of_nonneg_right (maxAverageDegree_le_of_embedding f) (Nat.cast_nonneg k)) hG.2.1

/-- Passing to an induced subgraph preserves `IsSparseHighOddGirth`. -/
theorem IsSparseHighOddGirth.induce [Fintype V] {G : SimpleGraph V} {k : ℕ}
    (hG : G.IsSparseHighOddGirth k) (s : Set V) [Fintype s] :
    (G.induce s).IsSparseHighOddGirth k :=
  hG.of_embedding (Embedding.induce s)

/-- Every finite edgeless graph has `IsSparseHighOddGirth k` for all `1 ≤ k`. -/
theorem isSparseHighOddGirth_bot [Fintype V] {k : ℕ} (hk : 1 ≤ k) :
    (⊥ : SimpleGraph V).IsSparseHighOddGirth k := by
  refine ⟨hk, ?_, by rw [eoddGirth_bot]; exact le_top⟩
  rw [maxAverageDegree_bot, zero_mul]
  positivity

/-- Every finite bipartite graph with `G.maxAverageDegree * k < 2 * k + 1` has
`IsSparseHighOddGirth k`. -/
theorem isSparseHighOddGirth_of_isBipartite [Fintype V] {G : SimpleGraph V} {k : ℕ} (hk : 1 ≤ k)
    (hbip : G.IsBipartite) (hmad : G.maxAverageDegree * (k : ℝ) < 2 * (k : ℝ) + 1) :
    G.IsSparseHighOddGirth k :=
  ⟨hk, hmad, (eoddGirth_eq_top.mpr hbip).symm ▸ le_top⟩

/-- Every finite acyclic graph (forest) has `IsSparseHighOddGirth k` for all `1 ≤ k`. -/
theorem isSparseHighOddGirth_of_isAcyclic [Fintype V] {G : SimpleGraph V} {k : ℕ} (hk : 1 ≤ k)
    (hacyc : G.IsAcyclic) : G.IsSparseHighOddGirth k := by
  refine isSparseHighOddGirth_of_isBipartite hk hacyc.isBipartite ?_
  by_cases hne : Nonempty V
  · have hmad2 : G.maxAverageDegree < 2 := by
      simpa using hacyc.isSubgraphDegenerate_one.maxAverageDegree_lt (by omega)
    have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
    nlinarith
  · have : IsEmpty V := not_nonempty_iff.mp hne
    rw [maxAverageDegree_eq_zero_of_isEmpty G, zero_mul]
    positivity

private lemma maxAverageDegree_cycleGraph_add_three (n : ℕ) :
    (cycleGraph (n + 3)).maxAverageDegree = 2 := by
  have hreg : (cycleGraph (n + 3)).IsRegularOfDegree 2 :=
    fun v ↦ cycleGraph_degree_three_le (n := n) (v := v)
  refine le_antisymm ?_ ?_
  · rw [maxAverageDegree_le_iff (by norm_num)]
    intro S hS
    rw [inducedAverageDegree_def, div_le_iff₀ (Nat.cast_pos.mpr hS.card_pos)]
    have hsum : (∑ v ∈ S, ((S.filter ((cycleGraph (n + 3)).Adj v)).card : ℝ)) ≤
        ∑ _v ∈ S, (2 : ℝ) := by
      refine Finset.sum_le_sum fun v _ ↦ ?_
      have hsub : S.filter ((cycleGraph (n + 3)).Adj v) ⊆
          (cycleGraph (n + 3)).neighborFinset v := fun w hw ↦
        (mem_neighborFinset _ _ _).mpr (Finset.mem_filter.mp hw).2
      exact_mod_cast (Finset.card_le_card hsub).trans (hreg.degree_eq v).le
    simpa [mul_comm] using hsum
  · calc (2 : ℝ) = (cycleGraph (n + 3)).averageDegree := hreg.averageDegree_eq.symm
      _ ≤ (cycleGraph (n + 3)).maxAverageDegree :=
        (cycleGraph (n + 3)).averageDegree_le_maxAverageDegree

/-- Every odd cycle `cycleGraph (2 * m + 1)` with `1 ≤ k ≤ m` has `IsSparseHighOddGirth k`. -/
theorem isSparseHighOddGirth_cycleGraph_odd {m k : ℕ} (hk : 1 ≤ k) (hkm : k ≤ m) :
    (cycleGraph (2 * m + 1)).IsSparseHighOddGirth k := by
  have hm : 1 ≤ m := hk.trans hkm
  obtain ⟨n, hn⟩ : ∃ n : ℕ, 2 * m + 1 = n + 3 := ⟨2 * m - 2, by omega⟩
  have hmad : (cycleGraph (2 * m + 1)).maxAverageDegree = 2 := by
    rw [hn]
    exact maxAverageDegree_cycleGraph_add_three n
  have hog : ((2 * k + 1 : ℕ) : ℕ∞) ≤ (cycleGraph (2 * m + 1)).eoddGirth := by
    have hle : ((2 * k + 1 : ℕ) : ℕ∞) ≤ ((2 * m + 1 : ℕ) : ℕ∞) := by
      exact_mod_cast (by omega : 2 * k + 1 ≤ 2 * m + 1)
    exact hle.trans ((eoddGirth_kneserGraph (V := Fin (2 * m + 1)) hm (by simp)).symm.trans_le
      (eoddGirth_le_of_hom (cycleGraphToKneserGraph hm)))
  refine ⟨hk, ?_, hog⟩
  rw [hmad]
  linarith

/-- The level-`k` (`1 ≤ k`) **Chen–Raspaud conjecture** asserts that `1 ≤ k` and every finite
simple graph on `Fin n` satisfying `G.IsSparseHighOddGirth k` admits a graph homomorphism into
`kneserGraph (Fin (2 * k + 1)) k`. -/
def LevelChenRaspaudConjecture (k : ℕ) : Prop :=
  1 ≤ k ∧ ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
    G.IsSparseHighOddGirth k → Nonempty (G →g kneserGraph (Fin (2 * k + 1)) k)

lemma levelChenRaspaudConjecture_def (k : ℕ) :
    LevelChenRaspaudConjecture k =
      (1 ≤ k ∧ ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
        G.IsSparseHighOddGirth k → Nonempty (G →g kneserGraph (Fin (2 * k + 1)) k)) := by
  rfl

@[simp, grind =]
lemma levelChenRaspaudConjecture_iff {k : ℕ} (hk : 1 ≤ k) :
    LevelChenRaspaudConjecture k ↔
      ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
        G.IsSparseHighOddGirth k → Nonempty (G →g kneserGraph (Fin (2 * k + 1)) k) :=
  ⟨fun h ↦ h.2, fun h ↦ ⟨hk, h⟩⟩

/-- `LevelChenRaspaudConjecture 0` is false (preventing vacuous truth at `k = 0`). -/
lemma not_levelChenRaspaudConjecture_zero : ¬ LevelChenRaspaudConjecture 0 :=
  fun h ↦ absurd h.1 (by decide)

/-- Universe-polymorphic elimination of `SimpleGraph.LevelChenRaspaudConjecture`. -/
theorem LevelChenRaspaudConjecture.nonempty_hom [Fintype V] {G : SimpleGraph V} {k : ℕ}
    (hCR : LevelChenRaspaudConjecture k) (hG : G.IsSparseHighOddGirth k) :
    Nonempty (G →g kneserGraph (Fin (2 * k + 1)) k) := by
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin V
  let G' : SimpleGraph (Fin n) := G.comap e.symm
  have hiso : G ≃g G' := ⟨e, by simp [G']⟩
  have hG' : G'.IsSparseHighOddGirth k :=
    (hiso.isSparseHighOddGirth_iff k).mp hG
  obtain ⟨f⟩ := hCR.2 n G' hG'
  exact ⟨f.comp hiso.toHom⟩

/-- Universe-polymorphic equivalence of `SimpleGraph.LevelChenRaspaudConjecture k` (`1 ≤ k`) over
arbitrary finite vertex types. -/
theorem levelChenRaspaudConjecture_iff_forall_fintype.{u} (k : ℕ) (hk : 1 ≤ k) :
    LevelChenRaspaudConjecture k ↔
      ∀ (V : Type u) [Fintype V] (G : SimpleGraph V),
        G.IsSparseHighOddGirth k →
          Nonempty (G →g kneserGraph (Fin (2 * k + 1)) k) := by
  refine ⟨fun h V _ G hG ↦ h.nonempty_hom hG, fun h ↦ (levelChenRaspaudConjecture_iff hk).mpr ?_⟩
  intro n G hG
  let e : Fin n ≃ ULift.{u} (Fin n) := Equiv.ulift.symm
  let G' : SimpleGraph (ULift.{u} (Fin n)) := G.comap e.symm
  have hiso : G ≃g G' := ⟨e, by simp [G']⟩
  obtain ⟨f⟩ := h (ULift.{u} (Fin n)) G' ((hiso.isSparseHighOddGirth_iff k).mp hG)
  exact ⟨f.comp hiso.toHom⟩

/-- The open **Chen–Raspaud Conjecture** (Chen–Raspaud, 2010): for every integer `k ≥ 2`, every
finite simple graph `G` with `G.maxAverageDegree < (2 * k + 1) / k` and `2 * k + 1 ≤ G.eoddGirth`
admits a homomorphism `G →g kneserGraph (Fin (2 * k + 1)) k`. -/
def ChenRaspaudConjecture : Prop :=
  ∀ k : ℕ, 2 ≤ k → LevelChenRaspaudConjecture k

lemma chenRaspaudConjecture_def :
    ChenRaspaudConjecture = ∀ k : ℕ, 2 ≤ k → LevelChenRaspaudConjecture k := by
  rfl

@[simp, grind =]
lemma chenRaspaudConjecture_iff :
    ChenRaspaudConjecture ↔ ∀ k : ℕ, 2 ≤ k → LevelChenRaspaudConjecture k := Iff.rfl

/-- Universe-polymorphic elimination of `SimpleGraph.ChenRaspaudConjecture`. -/
theorem ChenRaspaudConjecture.nonempty_hom [Fintype V] {G : SimpleGraph V} {k : ℕ}
    (hCR : ChenRaspaudConjecture) (hk : 2 ≤ k) (hG : G.IsSparseHighOddGirth k) :
    Nonempty (G →g kneserGraph (Fin (2 * k + 1)) k) :=
  (hCR k hk).nonempty_hom hG

end Definitions

/-! ### 2. Unconditional Special Cases Under Standard Lean Axioms -/

section Unconditional

variable {V : Type*}

private def leftBlock (k : ℕ) : Finset (Fin (2 * k + 1)) :=
  Finset.univ.image fun i : Fin k ↦ ⟨i.1, by omega⟩

private def rightBlock (k : ℕ) : Finset (Fin (2 * k + 1)) :=
  Finset.univ.image fun i : Fin k ↦ ⟨k + i.1, by omega⟩

private lemma card_leftBlock (k : ℕ) : (leftBlock k).card = k := by
  unfold leftBlock
  rw [Finset.card_image_of_injective _ (fun a b h ↦ Fin.ext (by
    simpa using congrArg Fin.val h)), Finset.card_univ, Fintype.card_fin]

private lemma card_rightBlock (k : ℕ) : (rightBlock k).card = k := by
  unfold rightBlock
  rw [Finset.card_image_of_injective _ (fun a b h ↦ Fin.ext (by
    have := congrArg Fin.val h; dsimp at this; omega)), Finset.card_univ, Fintype.card_fin]

private lemma disjoint_leftBlock_rightBlock (k : ℕ) : Disjoint (leftBlock k) (rightBlock k) := by
  refine Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦ ?_
  obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hx₁
  obtain ⟨b, _, hb⟩ := Finset.mem_image.mp hx₂
  have hval := congrArg Fin.val hb
  dsimp at hval
  omega

/-- For `1 ≤ k`, `K_2` maps homomorphically into `kneserGraph (Fin (2 * k + 1)) k`. -/
theorem nonempty_hom_completeGraph_two_kneserGraph {k : ℕ} (hk : 1 ≤ k) :
    Nonempty ((⊤ : SimpleGraph (Fin 2)) →g kneserGraph (Fin (2 * k + 1)) k) := by
  let s₀ : {s : Finset (Fin (2 * k + 1)) // s.card = k} := ⟨leftBlock k, card_leftBlock k⟩
  let s₁ : {s : Finset (Fin (2 * k + 1)) // s.card = k} := ⟨rightBlock k, card_rightBlock k⟩
  refine ⟨⟨fun i ↦ if i = 0 then s₀ else s₁, ?_⟩⟩
  intro a b hab
  rw [kneserGraph_adj_iff_disjoint hk]
  fin_cases a <;> fin_cases b
  · exact (hab rfl).elim
  · exact disjoint_leftBlock_rightBlock k
  · exact (disjoint_leftBlock_rightBlock k).symm
  · exact (hab rfl).elim

/-- Every bipartite graph maps homomorphically into `kneserGraph (Fin (2 * k + 1)) k` for all
`1 ≤ k`. -/
theorem nonempty_hom_kneserGraph_of_isBipartite {G : SimpleGraph V} {k : ℕ} (hk : 1 ≤ k)
    (hbip : G.IsBipartite) : Nonempty (G →g kneserGraph (Fin (2 * k + 1)) k) := by
  obtain ⟨c⟩ := hbip
  obtain ⟨f⟩ := nonempty_hom_completeGraph_two_kneserGraph hk
  exact ⟨f.comp c⟩

/-- Every finite graph with `G.maxAverageDegree < 2` is acyclic, hence bipartite, and therefore
admits a homomorphism into `kneserGraph (Fin (2 * k + 1)) k` for all `1 ≤ k`. -/
theorem nonempty_hom_kneserGraph_of_maxAverageDegree_lt_two [Fintype V] {G : SimpleGraph V} {k : ℕ}
    (hk : 1 ≤ k) (hmad : G.maxAverageDegree < 2) :
    Nonempty (G →g kneserGraph (Fin (2 * k + 1)) k) := by
  have hdeg : G.IsSubgraphDegenerate 1 :=
    isSubgraphDegenerate_of_maxAverageDegree_lt (by norm_num; exact hmad)
  have hacyc : G.IsAcyclic := isSubgraphDegenerate_one_iff_isAcyclic.mp hdeg
  exact nonempty_hom_kneserGraph_of_isBipartite hk hacyc.isBipartite

/-- The `k = 1` case of the Chen–Raspaud bound holds unconditionally: every finite graph with
`G.maxAverageDegree < 3` is `2`-degenerate, hence `3`-colorable, and thus maps homomorphically to
`kneserGraph (Fin 3) 1 ≃g K_3`. -/
theorem levelChenRaspaudConjecture_one : LevelChenRaspaudConjecture 1 := by
  rw [levelChenRaspaudConjecture_iff le_rfl]
  intro n G hG
  rw [isSparseHighOddGirth_iff le_rfl] at hG
  have hmad : G.maxAverageDegree < ((2 : ℕ) : ℝ) + 1 := by
    norm_num at hG ⊢; exact hG.1
  have hcol : G.Colorable 3 := (isDegenerate_of_maxAverageDegree_lt hmad).colorable_of_finite
  obtain ⟨c⟩ := hcol
  exact ⟨(kneserGraphOneIsoTop (Fin 3)).symm.toHom.comp c⟩

end Unconditional

/-! ### 3. Concrete Witnesses and Sharpness -/

section Witnesses

open scoped Finset

/-- `cycleGraph 5` satisfies `IsSparseHighOddGirth 2` (`mad = 2 < 5 / 2` and `eoddGirth = 5`). -/
theorem isSparseHighOddGirth_cycleGraph_five :
    (cycleGraph 5).IsSparseHighOddGirth 2 :=
  isSparseHighOddGirth_cycleGraph_odd (m := 2) (k := 2) (by omega) le_rfl

/-- `cycleGraph 5` admits a homomorphism into the Petersen graph `kneserGraph (Fin 5) 2`. -/
theorem nonempty_hom_cycleGraph_five_kneserGraph :
    Nonempty (cycleGraph 5 →g kneserGraph (Fin 5) 2) :=
  ⟨cycleGraphToKneserGraph (r := 2) (by omega)⟩

/-- Sharpness of `G.maxAverageDegree < 3` at `k = 1`: `K_4` has `mad = 3` and admits no
homomorphism into `kneserGraph (Fin 3) 1`. -/
theorem isEmpty_hom_top_fin_four_kneserGraph_fin_three_one :
    IsEmpty ((⊤ : SimpleGraph (Fin 4)) →g kneserGraph (Fin 3) 1) := by
  refine ⟨fun f ↦ ?_⟩
  let c : (⊤ : SimpleGraph (Fin 4)).Coloring (Fin 3) :=
    (kneserGraphOneIsoTop (Fin 3)).toHom.comp f
  have hle : (⊤ : SimpleGraph (Fin 4)).chromaticNumber ≤ (3 : ℕ) := c.colorable.chromaticNumber_le
  rw [chromaticNumber_top, Fintype.card_fin] at hle
  exact absurd (ENat.natCast_le_natCast.mp hle) (by decide)

end Witnesses

end SimpleGraph
