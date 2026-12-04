module

public import PaperLib.Combinatorics.HypergraphRegularity.MultipartiteThreshold
import PaperLib.Combinatorics.HypergraphRegularity.MultipartiteProof

import Mathlib.Data.ZMod.Basic

/-!
# Multipartite Clique Decompositions and Partial Latin Square Completion

General `r`-partite `K_r`-decompositions on finite simple graphs (bridging at `r = 3` to
`PaperLib.Combinatorics.LatinSquare.TriangleDecomposition`), fractional threshold bounds
`1 / 2 ≤ δ*_{K_r} ≤ 1` via `SimpleGraph.completeEquipartiteGraph` and
`SimpleGraph.parityTwistedBlowup` (re-exported from
`PaperLib.Combinatorics.HypergraphRegularity.MultipartiteThreshold`), the
Barber–Kühn–Lo–Osthus–Taylor (2017) multipartite clique decomposition theorem, its tripartite
triangle decomposition and dense partial Latin square completion corollaries, and (Lean with
standard axioms) base
cases and hypothesis-sharpness counterexamples.

## Main declarations

* `SimpleGraph.barber_kuhn_lo_osthus_taylor_clique_decomp`,
  `SimpleGraph.barber_kuhn_lo_osthus_taylor_clique_decomp_of_bound`,
  `SimpleGraph.barber_kuhn_lo_osthus_taylor_triangle_decomp`, `exists_latinSquare_extends_of_dense`
* `SimpleGraph.hasCliqueDecomposition_two`,
  `SimpleGraph.hasCliqueDecomposition_completeEquipartiteGraph_one`,
  `SimpleGraph.hasTriangleDecomposition_completeEquipartiteGraph_three`,
  `SimpleGraph.not_hasCliqueDecomposition_parityTwistedBlowup`,
  `SimpleGraph.not_asymptotic_clique_decomp_below_half`,
  `SimpleGraph.not_hasCliqueDecomposition_without_divisibility`
-/

@[expose] public section

open Finset

namespace SimpleGraph

/-! ### Section 3: Barber–Kühn–Lo–Osthus–Taylor Theorem and Corollaries -/

/-- **Barber–Kühn–Lo–Osthus–Taylor Multipartite Clique Decomposition Theorem**
(J. Combin. Theory Ser. A 151 (2017), Corollary 1.6): for every `3 ≤ r` and `0 < η`, there exists
`N₀ : ℕ` such that every `K_r`-divisible balanced `r`-partite simple graph `(G, P)` on a finite
vertex type `V` with part size `n ≥ N₀` and partite minimum degree
`G.multipartiteMinDegree P ≥ (fractionalCliqueDecompThreshold r + η) * n` admits an integral
`K_r`-decomposition. -/
theorem barber_kuhn_lo_osthus_taylor_clique_decomp.{u}
    {r : ℕ} (hr : 3 ≤ r) {η : ℝ} (hη : 0 < η) :
    ∃ N₀ : ℕ, ∀ {V : Type u} [Fintype V] [DecidableEq V] {n : ℕ}, N₀ ≤ n →
      ∀ (G : SimpleGraph V) [DecidableRel G.Adj] (P : Fin r → Finset V),
        (∀ i : Fin r, (P i).card = n) →
        G.IsCliqueDivisibleMultipartite P →
        (fractionalCliqueDecompThreshold r + η) * (n : ℝ) ≤ (G.multipartiteMinDegree P : ℝ) →
        G.HasCliqueDecomposition r :=
  barber_kuhn_lo_osthus_taylor_clique_decomp_proof.{u} hr hη

/-- Bound-parameterized form of Barber–Kühn–Lo–Osthus–Taylor: for any asymptotic fractional
`K_r`-decomposition bound `c` (`3 ≤ r`) and `0 < η`, every sufficiently large `K_r`-divisible
balanced `r`-partite graph with `G.multipartiteMinDegree P ≥ (c + η) * n` admits an integral
`K_r`-decomposition. -/
theorem barber_kuhn_lo_osthus_taylor_clique_decomp_of_bound.{u}
    {r : ℕ} (hr : 3 ≤ r) {c η : ℝ}
    (hc : IsAsymptoticFractionalCliqueDecompBound r c) (hη : 0 < η) :
    ∃ N₀ : ℕ, ∀ {V : Type u} [Fintype V] [DecidableEq V] {n : ℕ}, N₀ ≤ n →
      ∀ (G : SimpleGraph V) [DecidableRel G.Adj] (P : Fin r → Finset V),
        (∀ i : Fin r, (P i).card = n) →
        G.IsCliqueDivisibleMultipartite P →
        (c + η) * (n : ℝ) ≤ (G.multipartiteMinDegree P : ℝ) →
        G.HasCliqueDecomposition r := by
  obtain ⟨N₀, hN₀⟩ := barber_kuhn_lo_osthus_taylor_clique_decomp.{u} hr hη
  refine ⟨N₀, fun {V} _ _ {n} hn G _ P hcard hdiv hmin ↦ hN₀ hn G P hcard hdiv ?_⟩
  have hle := fractionalCliqueDecompThreshold_le_of_bound hc
  exact (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg n)).trans hmin

/-- **Tripartite triangle decomposition specialization (`r = 3`)** of Barber–Kühn–Lo–Osthus–Taylor,
bridged directly to `SimpleGraph.IsTriangleDivisible`, `SimpleGraph.partiteMinDegree`, and
`SimpleGraph.HasTriangleDecomposition`. -/
theorem barber_kuhn_lo_osthus_taylor_triangle_decomp.{u} {η : ℝ} (hη : 0 < η) :
    ∃ N₀ : ℕ, ∀ {V : Type u} [Fintype V] [DecidableEq V] {n : ℕ}, N₀ ≤ n →
      ∀ (G : SimpleGraph V) [DecidableRel G.Adj] (X Y Z : Finset V),
        X.card = n → Y.card = n → Z.card = n →
        G.IsTriangleDivisible X Y Z →
        (fractionalCliqueDecompThreshold 3 + η) * (n : ℝ) ≤ (G.partiteMinDegree X Y Z : ℝ) →
        G.HasTriangleDecomposition := by
  obtain ⟨N₀, hN₀⟩ := barber_kuhn_lo_osthus_taylor_clique_decomp.{u} (r := 3) (by omega) hη
  refine ⟨N₀, fun {V} _ _ {n} hn G _ X Y Z hX hY hZ hdiv hmin ↦ ?_⟩
  let P : Fin 3 → Finset V := ![X, Y, Z]
  exact hasCliqueDecomposition_three_iff.mp (hN₀ hn G P (fun i ↦ by fin_cases i <;> assumption)
    (isCliqueDivisibleMultipartite_three_iff.mpr hdiv) (by simpa [P] using hmin))

/-! ### Section 4: Base Cases (under standard Lean axioms) and Hypothesis-Sharpness Counterexamples
-/

section BaseCasesAndSharpness

/-- **Base case (under standard Lean axioms) (`r = 2`)**: every finite simple graph admits a
`K_2`-decomposition. -/
theorem hasCliqueDecomposition_two {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : G.HasCliqueDecomposition 2 := by
  refine ⟨G.cliqueFinset 2, fun _ hK ↦ hK, fun e he ↦ ?_⟩
  induction e with | _ u v =>
  have hadj : G.Adj u v := mem_edgeFinset.mp he
  have huv : ({u, v} : Finset V) ∈ G.cliqueFinset 2 := by
    rw [mem_cliqueFinset_iff, isNClique_iff, Finset.card_pair hadj.ne]
    refine ⟨fun x hx y hy hne ↦ ?_, rfl⟩
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    exacts [(hne rfl).elim, hadj, hadj.symm, (hne rfl).elim]
  refine ⟨{u, v}, ⟨huv, fun x hx ↦ by rcases Sym2.mem_iff.mp hx with rfl | rfl <;> simp⟩,
    fun K ⟨hK, heK⟩ ↦ (Finset.eq_of_subset_of_card_le (fun x hx ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      exacts [heK _ (Sym2.mem_mk_left _ _), heK _ (Sym2.mem_mk_right _ _)])
      (by rw [(mem_cliqueFinset_iff.mp hK).2, Finset.card_pair hadj.ne])).symm⟩

/-- **Base case (under standard Lean axioms) (`n = 1`)**: for every `r : ℕ`,
`completeEquipartiteGraph r 1` admits an
integral `K_r`-decomposition (the single spanning `r`-clique `{Finset.univ}`). -/
theorem hasCliqueDecomposition_completeEquipartiteGraph_one (r : ℕ) :
    (completeEquipartiteGraph r 1).HasCliqueDecomposition r := by
  have huniv : (Finset.univ : Finset (Fin r × Fin 1)) ∈
      (completeEquipartiteGraph r 1).cliqueFinset r :=
    mem_cliqueFinset_iff.mpr ⟨fun u _ v _ hne ↦ completeEquipartiteGraph_adj.mpr fun hfst ↦
      hne (Prod.ext hfst (Subsingleton.elim u.2 v.2)), by simp⟩
  exact ⟨{Finset.univ}, fun K hK ↦ Finset.mem_singleton.mp hK ▸ huniv, fun _ _ ↦
    ⟨Finset.univ, ⟨Finset.mem_singleton_self _, fun _ _ ↦ Finset.mem_univ _⟩,
      fun K ⟨hK, _⟩ ↦ Finset.mem_singleton.mp hK⟩⟩

/-- **Base case (under standard Lean axioms) (`r = 3`, all `n`)**: for every `n : ℕ`,
`completeEquipartiteGraph 3 n`
admits an integral triangle decomposition (via the `ZMod n` addition Latin square). -/
theorem hasTriangleDecomposition_completeEquipartiteGraph_three (n : ℕ) :
    (completeEquipartiteGraph 3 n).HasTriangleDecomposition := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨∅, fun _ hK ↦ (Finset.notMem_empty _ hK).elim,
      fun e _ ↦ by induction e with | _ p _ => exact Fin.elim0 p.2⟩
  · have : NeZero n := ⟨hn.ne'⟩
    let φ : partialLatinResidualGraph (fun _ _ : ZMod n ↦ none) ≃g completeEquipartiteGraph 3 n :=
      { Equiv.prodCongr (Equiv.refl (Fin 3)) (ZMod.finEquiv n).toEquiv.symm with
        map_rel_iff' := by intro u v; simp [partialLatinResidualGraph_none_adj] }
    exact φ.hasTriangleDecomposition_iff_of_iso.mp
      (exists_latinSquare_extends_iff_hasTriangleDecomposition.mp
        ⟨LatinSquare.add (ZMod n), partialExtends_none _⟩)

/-- **Sharpness (under standard Lean axioms) witness**: for `3 ≤ r` and `1 ≤ m`,
  `parityTwistedBlowup
r m` is
`K_r`-divisible with partite minimum degree `m` yet admits no integral `K_r`-decomposition. -/
theorem not_hasCliqueDecomposition_parityTwistedBlowup {r m : ℕ} (hr : 3 ≤ r) (hm : 1 ≤ m) :
    ¬ (parityTwistedBlowup r m).HasCliqueDecomposition r :=
  fun h ↦ not_hasFractionalCliqueDecomposition_parityTwistedBlowup hr hm
    h.hasFractionalCliqueDecomposition

/-- **Under standard Lean axioms, density-threshold sharpness**: for `3 ≤ r` and any `c ≤ 1 / 2`,
no asymptotic
integral `K_r`-decomposition threshold holds at partite minimum degree `c * n`. -/
theorem not_asymptotic_clique_decomp_below_half {r : ℕ} (hr : 3 ≤ r) {c : ℝ} (hc : c ≤ 1 / 2) :
    ¬ ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
      ∀ (G : SimpleGraph (Fin r × Fin n)) [DecidableRel G.Adj],
        G.IsCliqueDivisibleMultipartite (multipartitePart r n) →
        c * (n : ℝ) ≤ (G.multipartiteMinDegree (multipartitePart r n) : ℝ) →
        G.HasCliqueDecomposition r := by
  rintro ⟨N₀, hN₀⟩
  exact not_hasCliqueDecomposition_parityTwistedBlowup hr (le_max_right N₀ 1)
    (hN₀ (2 * max N₀ 1) (le_trans (le_max_left N₀ 1) (by omega)) (parityTwistedBlowup r (max N₀ 1))
      (isCliqueDivisibleMultipartite_parityTwistedBlowup r (max N₀ 1))
      (mul_le_multipartiteMinDegree_parityTwistedBlowup (by omega) hc (max N₀ 1)))

/-- **Under standard Lean axioms, divisibility-hypothesis sharpness**: for every `3 ≤ r` and `2 ≤
n`, deleting a
single edge from `completeEquipartiteGraph r n` yields a balanced `r`-partite graph of partite
minimum degree at least `n - 1` that is not `K_r`-divisible and admits no integral
`K_r`-decomposition. -/
theorem not_hasCliqueDecomposition_without_divisibility {r n : ℕ} (hr : 3 ≤ r) (hn : 2 ≤ n) :
    ∃ G : SimpleGraph (Fin r × Fin n), ∀ [DecidableRel G.Adj],
      G.IsMultipartiteWith (multipartitePart r n) ∧
      n - 1 ≤ G.multipartiteMinDegree (multipartitePart r n) ∧
      ¬ G.IsCliqueDivisibleMultipartite (multipartitePart r n) ∧
      ¬ G.HasCliqueDecomposition r := by
  let a : Fin r × Fin n := (⟨0, by omega⟩, ⟨0, by omega⟩)
  let b : Fin r × Fin n := (⟨1, by omega⟩, ⟨0, by omega⟩)
  let G : SimpleGraph (Fin r × Fin n) :=
    { Adj := fun u v ↦ u.1 ≠ v.1 ∧ s(u, v) ≠ s(a, b)
      symm := ⟨fun _ _ ⟨hne, hs⟩ ↦ ⟨hne.symm, by rwa [Sym2.eq_swap]⟩⟩
      loopless := ⟨fun _ h ↦ h.1 rfl⟩ }
  refine ⟨G, ?_⟩
  intro _
  have hmp : G.IsMultipartiteWith (multipartitePart r n) :=
    isMultipartiteWith_of_not_adj_fst_eq fun _ _ heq hadj ↦ hadj.1 heq
  have hmin : n - 1 ≤ G.multipartiteMinDegree (multipartitePart r n) := by
    rw [le_multipartiteMinDegree_iff_of_card_eq (by omega) G (card_multipartitePart r n)
      (Nat.sub_le n 1)]
    intro i j hij v hv
    obtain ⟨u, rfl⟩ : ∃ u, v = (i, u) := ⟨v.2, Prod.ext (mem_multipartitePart_iff.mp hv) rfl⟩
    by_cases hbad : ∃ w ∈ multipartitePart r n j, s((i, u), w) = s(a, b)
    · rcases hbad with ⟨w₀, hw₀, hsw₀⟩
      have hc := Finset.card_le_card (s := (multipartitePart r n j).erase w₀)
        (t := G.crossNeighbors (multipartitePart r n j) (i, u)) fun w hw ↦ by
          rcases Finset.mem_erase.mp hw with ⟨hwne, hwm⟩
          refine (G.mem_crossNeighbors_iff _ _ _).mpr ⟨hwm, (mem_multipartitePart_iff.mp hwm).symm ▸
            hij, fun hsw ↦ hwne ?_⟩
          rcases Sym2.eq_iff.mp (hsw.trans hsw₀.symm) with ⟨_, h⟩ | ⟨_, h2⟩
          · exact h
          · exact False.elim
              (hij ((congrArg Prod.fst h2).symm.trans (mem_multipartitePart_iff.mp hwm)))
      rwa [Finset.card_erase_of_mem hw₀, card_multipartitePart] at hc
    · push Not at hbad
      have hc := Finset.card_le_card (s := multipartitePart r n j)
        (t := G.crossNeighbors (multipartitePart r n j) (i, u)) fun w hwm ↦
          (G.mem_crossNeighbors_iff _ _ _).mpr
            ⟨hwm, (mem_multipartitePart_iff.mp hwm).symm ▸ hij, hbad w hwm⟩
      rw [card_multipartitePart] at hc; exact (Nat.sub_le n 1).trans hc
  have hd1 : G.crossDegree (multipartitePart r n ⟨1, by omega⟩) a = n - 1 := by
    have hnb : G.crossNeighbors (multipartitePart r n ⟨1, by omega⟩) a =
        (multipartitePart r n ⟨1, by omega⟩).erase b := by
      ext w; simp only [mem_crossNeighbors_iff, Finset.mem_erase, mem_multipartitePart_iff]
      refine ⟨fun ⟨hw1, _, hne⟩ ↦ ⟨fun hwb ↦ hne (hwb ▸ rfl), hw1⟩, fun ⟨hwb, hw1⟩ ↦
        ⟨hw1, by simp [a, hw1, Fin.ext_iff], fun hsw ↦ ?_⟩⟩
      rcases Sym2.eq_iff.mp hsw with ⟨_, h2⟩ | ⟨h1, _⟩
      · exact hwb h2
      · have : (0 : ℕ) = 1 := congrArg (fun x : Fin r × Fin n ↦ x.1.1) h1; omega
    have hbmem : b ∈ multipartitePart r n ⟨1, by omega⟩ := mem_multipartitePart_iff.mpr rfl
    rw [crossDegree_def, hnb, Finset.card_erase_of_mem hbmem, card_multipartitePart]
  have hd2 : G.crossDegree (multipartitePart r n ⟨2, by omega⟩) a = n := by
    have hnb : G.crossNeighbors (multipartitePart r n ⟨2, by omega⟩) a =
        multipartitePart r n ⟨2, by omega⟩ := by
      ext w; simp only [mem_crossNeighbors_iff, mem_multipartitePart_iff, and_iff_left_iff_imp]
      intro hw2; refine ⟨by simp [a, hw2, Fin.ext_iff], fun hsw ↦ ?_⟩
      rcases Sym2.eq_iff.mp hsw with ⟨_, h2⟩ | ⟨h1, _⟩
      · have h2' : w.1.1 = 1 := congrArg (fun x : Fin r × Fin n ↦ x.1.1) h2
        have hw2' : w.1.1 = 2 := congrArg Fin.val hw2; omega
      · have : (0 : ℕ) = 1 := congrArg (fun x : Fin r × Fin n ↦ x.1.1) h1; omega
    rw [crossDegree_def, hnb, card_multipartitePart]
  have hnotdiv : ¬ G.IsCliqueDivisibleMultipartite (multipartitePart r n) := fun hdiv ↦ by
    have heq := hdiv.2 ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩
      (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) a (mem_multipartitePart_iff.mpr rfl)
    omega
  exact ⟨hmp, hmin, hnotdiv, fun hdecG ↦ hnotdiv (hdecG.isCliqueDivisibleMultipartite hmp)⟩

end BaseCasesAndSharpness

end SimpleGraph

/-! ### Section 5: Asymptotic Completion of Dense Partial Latin Squares -/

/-- **Asymptotic completion of dense partial Latin squares** (Barber–Kühn–Lo–Osthus–Taylor 2017):
for every `ε < 1 - SimpleGraph.fractionalCliqueDecompThreshold 3`, there exists `N₀ : ℕ` such that
every partial Latin square `P` on a finite carrier `α` with `N₀ ≤ Fintype.card α` in which every
row, column, and symbol occurs at most `ε * Fintype.card α` times extends to a `LatinSquare α`. -/
theorem exists_latinSquare_extends_of_dense.{u} {ε : ℝ}
    (hε : ε < 1 - SimpleGraph.fractionalCliqueDecompThreshold 3) :
    ∃ N₀ : ℕ, ∀ {α : Type u} [Fintype α] [DecidableEq α], N₀ ≤ Fintype.card α →
      ∀ P : α → α → Option α,
        IsPartialLatinSquare P →
        (∀ r : α, (rowFilledCount P r : ℝ) ≤ ε * (Fintype.card α : ℝ)) →
        (∀ c : α, (colFilledCount P c : ℝ) ≤ ε * (Fintype.card α : ℝ)) →
        (∀ s : α, (symFilledCount P s : ℝ) ≤ ε * (Fintype.card α : ℝ)) →
        ∃ L : LatinSquare α, PartialExtends P L := by
  let η : ℝ := 1 - SimpleGraph.fractionalCliqueDecompThreshold 3 - ε
  obtain ⟨N₀, hN₀⟩ := SimpleGraph.barber_kuhn_lo_osthus_taylor_triangle_decomp.{u}
    (show 0 < η by dsimp [η]; linarith)
  refine ⟨max N₀ 1, fun {α} _ _ hcard P hP hrow hcol hsym ↦ ?_⟩
  have hn1 : 1 ≤ Fintype.card α := le_trans (le_max_right N₀ 1) hcard
  let G := partialLatinResidualGraph P
  have hXne : (latinRowPart α).Nonempty := Finset.card_pos.mp (by rw [card_latinRowPart]; omega)
  have hmin : (SimpleGraph.fractionalCliqueDecompThreshold 3 + η) * (Fintype.card α : ℝ) ≤
      (G.partiteMinDegree (latinRowPart α) (latinColPart α) (latinSymPart α) : ℝ) := by
    have hmem : G.partiteMinDegree (latinRowPart α) (latinColPart α) (latinSymPart α) ∈
        G.crossDegreeSet (latinRowPart α) (latinColPart α) (latinSymPart α) :=
      G.partiteMinDegree_mem_crossDegreeSet (Or.inl hXne)
    have hlb : ∀ f : ℕ, f ≤ Fintype.card α → (f : ℝ) ≤ ε * (Fintype.card α : ℝ) →
        (SimpleGraph.fractionalCliqueDecompThreshold 3 + η) * (Fintype.card α : ℝ) ≤
          ((Fintype.card α - f : ℕ) : ℝ) := fun f hfle hfε ↦ by
      rw [Nat.cast_sub hfle]; dsimp [η]; linarith
    rcases (G.mem_crossDegreeSet_iff (latinRowPart α) (latinColPart α) (latinSymPart α) _).mp
      hmem with ⟨⟨i, r⟩, hr, hd⟩ | ⟨⟨i, r⟩, hr, hd⟩ | ⟨⟨i, c⟩, hc, hd⟩ |
        ⟨⟨i, c⟩, hc, hd⟩ | ⟨⟨i, s⟩, hs, hd⟩ | ⟨⟨i, s⟩, hs, hd⟩
    · obtain rfl : i = 0 := mem_latinRowPart_iff.mp hr
      rw [← hd, crossDegree_latinColPart_zero]; exact hlb _ (rowFilledCount_le_card P r) (hrow r)
    · obtain rfl : i = 0 := mem_latinRowPart_iff.mp hr
      rw [← hd, hP.crossDegree_latinSymPart_zero]; exact hlb _ (rowFilledCount_le_card P r) (hrow r)
    · obtain rfl : i = 1 := mem_latinColPart_iff.mp hc
      rw [← hd, crossDegree_latinRowPart_one]; exact hlb _ (colFilledCount_le_card P c) (hcol c)
    · obtain rfl : i = 1 := mem_latinColPart_iff.mp hc
      rw [← hd, hP.crossDegree_latinSymPart_one]; exact hlb _ (colFilledCount_le_card P c) (hcol c)
    · obtain rfl : i = 2 := mem_latinSymPart_iff.mp hs
      rw [← hd, hP.crossDegree_latinRowPart_two]; exact hlb _ (hP.symFilledCount_le_card s) (hsym s)
    · obtain rfl : i = 2 := mem_latinSymPart_iff.mp hs
      rw [← hd, hP.crossDegree_latinColPart_two]; exact hlb _ (hP.symFilledCount_le_card s) (hsym s)
  exact exists_latinSquare_extends_iff_hasTriangleDecomposition.mpr
    (hN₀ (le_trans (le_max_left N₀ 1) hcard) G (latinRowPart α) (latinColPart α) (latinSymPart α)
      (card_latinRowPart α) (card_latinColPart α) (card_latinSymPart α)
      hP.isTriangleDivisible_partialLatinResidualGraph hmin)

section NonVacuityWitnesses

/-- Under standard Lean axioms, positive and negative witnesses for
`SimpleGraph.IsMultipartiteWith` on the nontrivial
carrier `Fin 3 × Fin 2`. -/
theorem SimpleGraph.exists_nontrivial_isMultipartiteWith_and_not :
    (SimpleGraph.completeEquipartiteGraph 3 2).IsMultipartiteWith
        (SimpleGraph.multipartitePart 3 2) ∧
      ¬ (⊤ : SimpleGraph (Fin 3 × Fin 2)).IsMultipartiteWith
        (SimpleGraph.multipartitePart 3 2) :=
  ⟨SimpleGraph.isMultipartiteWith_completeEquipartiteGraph 3 2,
    fun h ↦ h.2.2 0 (0, 0) (SimpleGraph.mem_multipartitePart_iff.mpr rfl)
      (0, 1) (SimpleGraph.mem_multipartitePart_iff.mpr rfl) (by decide)⟩

/-- Under standard Lean axioms, positive and negative witnesses for
`SimpleGraph.IsCliqueDecomposition` on the
nontrivial carrier `Fin 3 × Fin 2`. -/
theorem SimpleGraph.exists_nontrivial_isCliqueDecomposition_and_not :
    (∃ 𝒯 : Finset (Finset (Fin 3 × Fin 2)),
        (SimpleGraph.completeEquipartiteGraph 3 2).IsCliqueDecomposition 3 𝒯) ∧
      ¬ (SimpleGraph.completeEquipartiteGraph 3 2).IsCliqueDecomposition 3 ∅ :=
  ⟨SimpleGraph.hasCliqueDecomposition_three_iff.mpr
      (SimpleGraph.hasTriangleDecomposition_completeEquipartiteGraph_three 2),
    fun h ↦
      let ⟨_, ⟨hm, _⟩, _⟩ := h.2 s((0, 0), (1, 0)) (SimpleGraph.mem_edgeFinset.mpr (by decide))
      Finset.notMem_empty _ hm⟩

/-- Under standard Lean axioms, positive and negative witnesses for
`SimpleGraph.IsFractionalCliqueDecomposition` on
the nontrivial carrier `Fin 3 × Fin 2`. -/
theorem SimpleGraph.exists_nontrivial_isFractionalCliqueDecomposition_and_not :
    (∃ w : Finset (Fin 3 × Fin 2) → ℝ,
        (SimpleGraph.completeEquipartiteGraph 3 2).IsFractionalCliqueDecomposition 3 w) ∧
      ¬ (SimpleGraph.completeEquipartiteGraph 3 2).IsFractionalCliqueDecomposition 3 (fun _ ↦ 0) :=
  ⟨SimpleGraph.hasFractionalCliqueDecomposition_completeEquipartiteGraph (by omega) 2,
    fun h ↦ by
      have hs := h.2.2 s((0, 0), (1, 0)) (SimpleGraph.mem_edgeFinset.mpr (by decide))
      simp at hs⟩

/-- Under standard Lean axioms, positive and negative witnesses for
`SimpleGraph.HasFractionalCliqueDecomposition` on
the nontrivial carrier `Fin 3 × Fin 2`. -/
theorem SimpleGraph.exists_nontrivial_hasFractionalCliqueDecomposition_and_not :
    (SimpleGraph.completeEquipartiteGraph 3 2).HasFractionalCliqueDecomposition 3 ∧
      ¬ (SimpleGraph.parityTwistedBlowup 3 1).HasFractionalCliqueDecomposition 3 :=
  ⟨SimpleGraph.hasFractionalCliqueDecomposition_completeEquipartiteGraph (by omega) 2,
    SimpleGraph.not_hasFractionalCliqueDecomposition_parityTwistedBlowup (by omega) (by omega)⟩

end NonVacuityWitnesses
