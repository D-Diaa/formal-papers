module

public import PaperLib.GroupTheory.Perm.BruhatCover
public import Mathlib.Combinatorics.SimpleGraph.Extremal.Turan

import Mathlib.Tactic.Ring

/-!
# Extremal Bruhat Lower Covers, Mantel Classification, and Bigrassmannian Block-Swaps

Extremal and descent-theoretic combinatorics of strong Bruhat order on `Equiv.Perm (Fin n)` with
`TauCeti.permCoxeterSystem n`: Mantel's bound and equality characterization (`K_{A, Aᶜ}`), the
triangle-free Bruhat lower-cover graph `bruhatLowerCoverGraph v`, balanced three-block permutations
`threeBlockPerm n a p` classifying all Mantel-extremal permutations (with finite lists for
`n = 4, 6, 7`), and the Lascoux–Schützenberger block-swap classification of bigrassmannian
permutations `eq_blockSwap_of_unique_descents`.

## Main declarations

- `SimpleGraph.exists_bipartition_of_cliqueFree_three_of_card_edgeFinset_eq`: Mantel's equality
  characterization identifying any triangle-free graph on `V` with `|V|^2 / 4` edges as `K_{A, Aᶜ}`.
- `Equiv.Perm.bruhatLowerCoverGraph`, `Equiv.Perm.bruhatLowerCovers`,
  `Equiv.Perm.bruhatLowerCoverEdgeEquiv`, `Equiv.Perm.cliqueFree_three_bruhatLowerCoverGraph`,
  `Equiv.Perm.card_bruhatLowerCovers_le`: triangle-free Bruhat lower-cover graph and Mantel bound.
- `Equiv.Perm.threeBlockPerm`, `Equiv.Perm.card_bruhatLowerCovers_eq_sq_div_four_iff`,
  `Equiv.Perm.card_bruhatLowerCovers_fin4_eq_four_iff`,
  `Equiv.Perm.card_bruhatLowerCovers_fin6_eq_nine_iff`,
  `Equiv.Perm.card_bruhatLowerCovers_fin7_eq_twelve_iff`: balanced three-block classification of all
  Mantel-extremal permutations and explicit enumerations for `n = 4, 6, 7`.
- `Equiv.Perm.leftDescentSet`, `Equiv.Perm.rightDescentSet`, `Equiv.Perm.blockSwapPerm`,
  `Equiv.Perm.leftDescentSet_and_rightDescentSet_eq_singleton_iff`,
  `Equiv.Perm.eq_blockSwap_of_unique_descents`: Lascoux–Schützenberger block-swap classification of
  bigrassmannian permutations.
-/

@[expose] public section

open TauCeti PaperLib.GroupTheory.Perm

/-! ### Section 1: Mantel's Theorem with Exact Equality Characterization -/

namespace SimpleGraph

variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- **Mantel's equality characterization**: a triangle-free simple graph on `V` attaining
`(Fintype.card V) ^ 2 / 4` edges is `K_{A, Aᶜ}` with `A.card = Fintype.card V / 2`. -/
theorem exists_bipartition_of_cliqueFree_three_of_card_edgeFinset_eq
    (hcf : G.CliqueFree 3) (hcard : G.edgeFinset.card = Fintype.card V ^ 2 / 4) :
    ∃ A : Finset V, A.card = Fintype.card V / 2 ∧
      ∀ x y : V, G.Adj x y ↔ (x ∈ A ∧ y ∉ A) ∨ (x ∉ A ∧ y ∈ A) := by
  have hmax : G.IsTuranMaximal 2 := ⟨hcf, fun _ _ hH ↦
    hcard ▸ by simpa only [turanNumber_two] using hH.card_edgeFinset_le (r := 2)⟩
  obtain ⟨e⟩ := (isTuranMaximal_iff_nonempty_iso_turanGraph (by omega : 0 < 2)).mp hmax
  refine ⟨Finset.univ.filter fun x : V ↦ (e x).val % 2 = 1, ?_, fun x y ↦ ?_⟩
  · rw [← Finset.card_range (Fintype.card V / 2)]
    exact Finset.card_bij (fun x _ ↦ (e x).val / 2)
      (fun x hx ↦ Finset.mem_range.mpr (by
        have := (Finset.mem_filter.mp hx).2; have := (e x).isLt; omega))
      (fun x₁ hx₁ x₂ hx₂ heq ↦ e.injective (Fin.ext (by
        have := (Finset.mem_filter.mp hx₁).2; have := (Finset.mem_filter.mp hx₂).2; omega)))
      (fun m hm ↦ ⟨e.symm ⟨2 * m + 1, by have := Finset.mem_range.mp hm; omega⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩, by simp; omega⟩)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and, ← e.map_rel_iff, turanGraph_adj]; omega

end SimpleGraph

/-! ### Section 2: Bruhat Lower-Cover Graph and Mantel Upper Bound -/

namespace Equiv.Perm

section LowerCoverGraph

variable {n : ℕ}

/-- The **Bruhat lower-cover graph** of `v : Equiv.Perm (Fin n)`: `i, j : Fin n` are adjacent when
`(i, j)` (ordered) is an inversion of `v` with no intermediate value between them. -/
def bruhatLowerCoverGraph (v : Perm (Fin n)) : SimpleGraph (Fin n) where
  Adj i j :=
    (i < j ∧ v j < v i ∧ ∀ k : Fin n, i < k → k < j → ¬ (v j < v k ∧ v k < v i)) ∨
    (j < i ∧ v i < v j ∧ ∀ k : Fin n, j < k → k < i → ¬ (v i < v k ∧ v k < v j))
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun _ h ↦ by rcases h with ⟨h, _, _⟩ | ⟨h, _, _⟩ <;> exact lt_irrefl _ h⟩

instance instDecidableRelBruhatLowerCoverGraphAdj (v : Perm (Fin n)) :
    DecidableRel (bruhatLowerCoverGraph v).Adj := fun _ _ ↦ by
  dsimp only [bruhatLowerCoverGraph]; infer_instance

theorem bruhatLowerCoverGraph_adj (v : Perm (Fin n)) (i j : Fin n) :
    (bruhatLowerCoverGraph v).Adj i j ↔
      (i < j ∧ v j < v i ∧ ∀ k : Fin n, i < k → k < j → ¬ (v j < v k ∧ v k < v i)) ∨
      (j < i ∧ v i < v j ∧ ∀ k : Fin n, j < k → k < i → ¬ (v i < v k ∧ v k < v j)) := Iff.rfl

theorem bruhatLowerCoverGraph_adj_of_lt {v : Perm (Fin n)} {i j : Fin n} (hij : i < j) :
    (bruhatLowerCoverGraph v).Adj i j ↔
      v j < v i ∧ ∀ k : Fin n, i < k → k < j → ¬ (v j < v k ∧ v k < v i) := by
  simp only [bruhatLowerCoverGraph_adj, hij, hij.not_gt, true_and, false_and, or_false]

/-- For `i < j`, `(i, j)` is an edge of `bruhatLowerCoverGraph v` iff `v * Equiv.swap i j` is
covered by `v` in strong Bruhat order (`MinimalCosetRepCovBy ∅`). -/
theorem bruhatLowerCoverGraph_adj_iff_minimalCosetRepCovBy {v : Perm (Fin n)} {i j : Fin n}
    (hij : i < j) :
    (bruhatLowerCoverGraph v).Adj i j ↔
      (permCoxeterSystem n).MinimalCosetRepCovBy ∅ (v * Equiv.swap i j) v := by
  rw [bruhatLowerCoverGraph_adj_of_lt hij, CoxeterSystem.minimalCosetRepCovBy_iff]
  simp only [CoxeterSystem.isMinimalCosetRep_iff, Set.mem_empty_iff_false, IsEmpty.forall_iff,
    implies_true, true_and, permCoxeterSystem_bruhatCover_right_iff]
  refine ⟨fun ⟨hgt, hno⟩ ↦ ⟨i, j, hij, rfl, hgt, hno⟩, fun ⟨_, _, hij', heq, hgt, hno⟩ ↦ ?_⟩
  obtain ⟨rfl, rfl⟩ := eq_of_mul_swap_eq_mul_swap hij hij' heq; exact ⟨hgt, hno⟩

/-- Map an unordered pair `s(i, j)` to `v * Equiv.swap i j`. -/
def mulSwapOfSym2 (v : Perm (Fin n)) : Sym2 (Fin n) → Perm (Fin n) :=
  Sym2.lift ⟨fun i j ↦ v * Equiv.swap i j, fun i j ↦ congrArg (v * ·) (Equiv.swap_comm i j)⟩

@[simp] theorem mulSwapOfSym2_mk (v : Perm (Fin n)) (i j : Fin n) :
    mulSwapOfSym2 v s(i, j) = v * Equiv.swap i j := rfl

theorem mulSwapOfSym2_injOn (v : Perm (Fin n)) :
    Set.InjOn (mulSwapOfSym2 v) (bruhatLowerCoverGraph v).edgeSet := by
  have hnorm (a b : Fin n) (hab : a ≠ b) : ∃ x y, x < y ∧ s(a, b) = s(x, y) ∧
      v * Equiv.swap a b = v * Equiv.swap x y :=
    hab.lt_or_gt.elim (fun h ↦ ⟨a, b, h, rfl, rfl⟩)
      (fun h ↦ ⟨b, a, h, Sym2.eq_swap, congrArg (v * ·) (Equiv.swap_comm _ _)⟩)
  intro e₁ he₁ e₂ he₂ heq
  induction e₁ using Sym2.ind with | _ i₁ j₁ => induction e₂ using Sym2.ind with | _ i₂ j₂ =>
  obtain ⟨a₁, b₁, h1, hs1, hv1⟩ := hnorm i₁ j₁ ((bruhatLowerCoverGraph v).ne_of_adj he₁)
  obtain ⟨a₂, b₂, h2, hs2, hv2⟩ := hnorm i₂ j₂ ((bruhatLowerCoverGraph v).ne_of_adj he₂)
  obtain ⟨rfl, rfl⟩ := eq_of_mul_swap_eq_mul_swap h1 h2 (hv1.symm.trans (heq.trans hv2))
  exact hs1.trans hs2.symm

/-- The computable finite set of all **lower Bruhat covers** of `v : Equiv.Perm (Fin n)`. -/
def bruhatLowerCovers (v : Perm (Fin n)) : Finset (Perm (Fin n)) :=
  (bruhatLowerCoverGraph v).edgeFinset.image (mulSwapOfSym2 v)

theorem bruhatLowerCovers_def (v : Perm (Fin n)) :
    bruhatLowerCovers v = (bruhatLowerCoverGraph v).edgeFinset.image (mulSwapOfSym2 v) := rfl

@[simp, grind =] theorem mem_bruhatLowerCovers_iff {v c : Perm (Fin n)} :
    c ∈ bruhatLowerCovers v ↔ (permCoxeterSystem n).MinimalCosetRepCovBy ∅ c v := by
  rw [bruhatLowerCovers_def, Finset.mem_image]
  refine ⟨fun ⟨e, he, hEq⟩ ↦ ?_, fun hcov ↦ ?_⟩
  · subst hEq; induction e using Sym2.ind with | _ i j =>
    have hadj : (bruhatLowerCoverGraph v).Adj i j := by simpa using he
    rcases ((bruhatLowerCoverGraph v).ne_of_adj hadj).lt_or_gt with hlt | hgt
    · exact (bruhatLowerCoverGraph_adj_iff_minimalCosetRepCovBy hlt).mp hadj
    · rw [mulSwapOfSym2_mk, Equiv.swap_comm]
      exact (bruhatLowerCoverGraph_adj_iff_minimalCosetRepCovBy hgt).mp hadj.symm
  · have hbl := CoxeterSystem.minimalCosetRepCovBy_iff.mp hcov
    obtain ⟨i, j, hij, rfl, hgt, hno⟩ :=
      permCoxeterSystem_bruhatCover_right_iff.mp ⟨hbl.2.2.1, hbl.2.2.2⟩
    exact ⟨s(i, j), SimpleGraph.mem_edgeFinset.mpr
      ((bruhatLowerCoverGraph_adj_of_lt hij).mpr ⟨hgt, hno⟩), rfl⟩

/-- The number of lower Bruhat covers of `v` equals `(bruhatLowerCoverGraph v).edgeFinset.card`. -/
theorem card_bruhatLowerCovers_eq_card_edgeFinset (v : Perm (Fin n)) :
    (bruhatLowerCovers v).card = (bruhatLowerCoverGraph v).edgeFinset.card :=
  Finset.card_image_of_injOn fun _ he₁ _ he₂ ↦
    mulSwapOfSym2_injOn v (by simpa using he₁) (by simpa using he₂)

/-- Bijection between edges of `bruhatLowerCoverGraph v` and Bruhat lower covers of `v`. -/
noncomputable def bruhatLowerCoverEdgeEquiv (v : Perm (Fin n)) :
    (bruhatLowerCoverGraph v).edgeSet ≃
      {c : Perm (Fin n) // (permCoxeterSystem n).MinimalCosetRepCovBy ∅ c v} :=
  Equiv.ofBijective (fun e ↦ ⟨mulSwapOfSym2 v e.val, mem_bruhatLowerCovers_iff.mp <|
      Finset.mem_image.mpr ⟨e.val, SimpleGraph.mem_edgeFinset.mpr e.property, rfl⟩⟩)
    ⟨fun e₁ e₂ h ↦ Subtype.ext
        (mulSwapOfSym2_injOn v e₁.property e₂.property (congrArg Subtype.val h)),
     fun ⟨_, hc⟩ ↦ by obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp (mem_bruhatLowerCovers_iff.mpr hc)
                      exact ⟨⟨e, SimpleGraph.mem_edgeFinset.mp he⟩, rfl⟩⟩

@[simp] theorem bruhatLowerCoverEdgeEquiv_apply (v : Perm (Fin n))
    (e : (bruhatLowerCoverGraph v).edgeSet) :
    (bruhatLowerCoverEdgeEquiv v e).val = mulSwapOfSym2 v e.val := rfl

/-- `Nat.card` of Bruhat lower covers equals `(bruhatLowerCoverGraph v).edgeFinset.card`. -/
theorem natCard_bruhatLowerCovers_eq_card_edgeFinset (v : Perm (Fin n)) :
    Nat.card {c : Perm (Fin n) // (permCoxeterSystem n).MinimalCosetRepCovBy ∅ c v} =
      (bruhatLowerCoverGraph v).edgeFinset.card := by
  rw [← Nat.card_congr (bruhatLowerCoverEdgeEquiv v),
    show (bruhatLowerCoverGraph v).edgeSet = ((bruhatLowerCoverGraph v).edgeFinset : Set _) by
      ext e; simp, Nat.card_coe_set_eq, Set.ncard_coe_finset]

/-- The Bruhat lower-cover graph `bruhatLowerCoverGraph v` is always triangle-free. -/
theorem cliqueFree_three_bruhatLowerCoverGraph (v : Perm (Fin n)) :
    (bruhatLowerCoverGraph v).CliqueFree 3 := by
  intro t ⟨hclique, hcard⟩; let f := t.orderEmbOfFin hcard
  have hm (i : Fin 3) : f i ∈ t := Finset.orderEmbOfFin_mem t hcard i
  have h01 : f 0 < f 1 := f.strictMono (by decide)
  have h12 : f 1 < f 2 := f.strictMono (by decide)
  exact ((bruhatLowerCoverGraph_adj_of_lt (h01.trans h12)).mp
    (hclique (hm 0) (hm 2) (h01.trans h12).ne)).2 (f 1) h01 h12
    ⟨((bruhatLowerCoverGraph_adj_of_lt h12).mp (hclique (hm 1) (hm 2) h12.ne)).1,
      ((bruhatLowerCoverGraph_adj_of_lt h01).mp (hclique (hm 0) (hm 1) h01.ne)).1⟩

/-- **Mantel's theorem with equality characterization** on `SimpleGraph (Fin n)`: any triangle-free
`G : SimpleGraph (Fin n)` satisfies `G.edgeFinset.card ≤ n ^ 2 / 4`, and equality forces a balanced
complete bipartite graph `K_{A, Aᶜ}` with `A.card = n / 2`. -/
theorem mantel_card_edgeFinset_le_and_eq_iff (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hcf : G.CliqueFree 3) :
    G.edgeFinset.card ≤ n ^ 2 / 4 ∧
      (G.edgeFinset.card = n ^ 2 / 4 → ∃ A : Finset (Fin n), A.card = n / 2 ∧
        ∀ x y : Fin n, G.Adj x y ↔ (x ∈ A ∧ y ∉ A) ∨ (x ∉ A ∧ y ∈ A)) :=
  ⟨by simpa only [Fintype.card_fin, SimpleGraph.turanNumber_two] using
      hcf.card_edgeFinset_le (r := 2),
   fun hcard ↦ by
    simpa only [Fintype.card_fin] using
      SimpleGraph.exists_bipartition_of_cliqueFree_three_of_card_edgeFinset_eq hcf
        (by simpa only [Fintype.card_fin] using hcard)⟩

/-- **Mantel bound on Bruhat lower covers** (graph form): at most `n ^ 2 / 4` edges. -/
theorem card_edgeFinset_bruhatLowerCoverGraph_le (v : Perm (Fin n)) :
    (bruhatLowerCoverGraph v).edgeFinset.card ≤ n ^ 2 / 4 :=
  (mantel_card_edgeFinset_le_and_eq_iff _ (cliqueFree_three_bruhatLowerCoverGraph v)).1

/-- **Mantel bound on Bruhat lower covers**: `(bruhatLowerCovers v).card ≤ n ^ 2 / 4`. -/
theorem card_bruhatLowerCovers_le (v : Perm (Fin n)) : (bruhatLowerCovers v).card ≤ n ^ 2 / 4 :=
  card_bruhatLowerCovers_eq_card_edgeFinset v ▸ card_edgeFinset_bruhatLowerCoverGraph_le v

end LowerCoverGraph

/-! ### Section 3: Three-Block Permutations and Exact Mantel Classification -/

section ThreeBlockAndClassification

private theorem card_filter_Ico_fin {n l r : ℕ} (hrn : r ≤ n) :
    (Finset.univ.filter fun x : Fin n ↦ l ≤ x.val ∧ x.val < r).card = r - l := by
  rw [← Nat.card_Ico l r]; exact Finset.card_bij (fun x _ ↦ x.val)
    (fun _ hx ↦ Finset.mem_Ico.mpr (Finset.mem_filter.mp hx).2) (fun _ _ _ _ h ↦ Fin.ext h)
    (fun k hk ↦ ⟨⟨k, (Finset.mem_Ico.mp hk).2.trans_le hrn⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_Ico.mp hk⟩, rfl⟩)

private theorem perm_eq_of_lt_imp_lt {n : ℕ} {v w : Perm (Fin n)}
    (h : ∀ x y : Fin n, w x < w y → v x < v y) : v = w := by
  have hiff (x y : Fin n) : v x < v y ↔ w x < w y :=
    ⟨fun hlt ↦ (lt_trichotomy (w x) (w y)).elim id fun h1 ↦ h1.elim
      (fun heq ↦ absurd (congrArg v (w.injective heq)) hlt.ne)
      (fun hgt ↦ absurd (hlt.trans (h y x hgt)) (lt_irrefl _)), h x y⟩
  have hval (u : Perm (Fin n)) (x : Fin n) :
      (u x).val = (Finset.univ.filter fun y : Fin n ↦ u y < u x).card := by
    rw [← Fin.card_Iio (u x)]; exact (Finset.card_bij (fun y _ ↦ u y)
      (fun _ hy ↦ Finset.mem_Iio.mpr (Finset.mem_filter.mp hy).2) (fun _ _ _ _ h' ↦ u.injective h')
      (fun z hz ↦ ⟨u.symm z, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, by simpa using Finset.mem_Iio.mp hz⟩, u.apply_symm_apply z⟩)).symm
  ext x; rw [hval v x, hval w x]
  exact congrArg Finset.card (Finset.filter_congr fun y _ ↦ hiff y x)

private theorem card_edgeFinset_of_complete_bipartite {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (B : Finset V)
    (hG : ∀ x y : V, G.Adj x y ↔ (x ∈ B ∧ y ∉ B) ∨ (x ∉ B ∧ y ∈ B)) :
    G.edgeFinset.card = B.card * Bᶜ.card := by
  have hsum := G.sum_degrees_eq_twice_card_edges
  rw [← Finset.sum_add_sum_compl B,
    Finset.sum_congr rfl (fun x hx ↦ show G.degree x = Bᶜ.card by
      rw [SimpleGraph.degree]; congr 1; ext y; simp [SimpleGraph.mem_neighborFinset, hG, hx]),
    Finset.sum_congr rfl (fun x hx ↦ show G.degree x = B.card by
      rw [SimpleGraph.degree]; have hx' := Finset.mem_compl.mp hx
      congr 1; ext y; simp [SimpleGraph.mem_neighborFinset, hG, hx']),
    Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul, mul_comm Bᶜ.card B.card] at hsum
  omega

/-- The **three-block permutation** `threeBlockPerm n a p ha hp : Equiv.Perm (Fin n)` with
`p ≤ a ≤ n` and `b = n - a`: maps `[0, p)`, `[p, p + b)`, `[p + b, n)` onto `[n - p, n)`,
`[a - p, n - p)`, `[0, a - p)` order-preservingly. -/
def threeBlockPerm (n a p : ℕ) (ha : a ≤ n) (hp : p ≤ a) : Perm (Fin n) where
  toFun k :=
    if h1 : k.val < p then ⟨k.val + (n - p), by omega⟩
    else if h2 : k.val < p + (n - a) then ⟨(k.val - p) + (a - p), by omega⟩
    else ⟨k.val - (p + (n - a)), by omega⟩
  invFun y :=
    if h1 : y.val < a - p then ⟨y.val + p + (n - a), by omega⟩
    else if h2 : y.val < n - p then ⟨p + (y.val - (a - p)), by omega⟩
    else ⟨y.val - (n - p), by omega⟩
  left_inv k := by
    ext; dsimp only; by_cases h1 : k.val < p
    · simp [h1, show ¬ k.val + (n - p) < a - p by omega, show ¬ k.val + (n - p) < n - p by omega]
    by_cases h2 : k.val < p + (n - a)
    · simp [h1, h2, show ¬ k.val - p + (a - p) < a - p by omega,
        show k.val - p + (a - p) < n - p by omega]; omega
    · simp [h1, h2, show k.val - (p + (n - a)) < a - p by omega]; omega
  right_inv y := by
    ext; dsimp only; by_cases h1 : y.val < a - p
    · simp [h1, show ¬ y.val + p + (n - a) < p by omega,
        show ¬ y.val + p + (n - a) < p + (n - a) by omega]; omega
    by_cases h2 : y.val < n - p
    · simp [h1, h2, show ¬ p + (y.val - (a - p)) < p by omega,
        show p + (y.val - (a - p)) < p + (n - a) by omega]; omega
    · simp [h1, h2, show y.val - (n - p) < p by omega]; omega

theorem threeBlockPerm_apply_val (n a p : ℕ) (ha : a ≤ n) (hp : p ≤ a) (k : Fin n) :
    (threeBlockPerm n a p ha hp k).val =
      if k.val < p then k.val + (n - p)
      else if k.val < p + (n - a) then (k.val - p) + (a - p)
      else k.val - (p + (n - a)) := by
  dsimp only [threeBlockPerm, Equiv.coe_fn_mk]; split_ifs <;> rfl

/-- At `p = a`, `threeBlockPerm n a a` coincides with `threeBlockPerm n (n - a) 0`. -/
theorem threeBlockPerm_eq_swap_params (n a : ℕ) (ha : a ≤ n) :
    threeBlockPerm n a a ha le_rfl =
      threeBlockPerm n (n - a) 0 (Nat.sub_le n a) (Nat.zero_le _) := by
  ext k; rw [threeBlockPerm_apply_val, threeBlockPerm_apply_val]; split_ifs <;> omega

/-- The Coxeter length of `threeBlockPerm n a p ha hp` equals `a * (n - a) + p * (a - p)`. -/
theorem length_threeBlockPerm (n a p : ℕ) (ha : a ≤ n) (hp : p ≤ a) :
    (permCoxeterSystem n).length (threeBlockPerm n a p ha hp) = a * (n - a) + p * (a - p) := by
  rw [permCoxeterSystem_length_eq_card_inversion]
  let S₀ : Finset (Fin n) := Finset.univ.filter fun x ↦ x.val < p
  let S₁ : Finset (Fin n) := Finset.univ.filter fun x ↦ p ≤ x.val ∧ x.val < p + (n - a)
  let S₂ : Finset (Fin n) := Finset.univ.filter fun x ↦ p + (n - a) ≤ x.val ∧ x.val < n
  have hS₀ : S₀.card = p := by
    simpa [S₀] using card_filter_Ico_fin (n := n) (l := 0) (r := p) (hp.trans ha)
  have hS₁ : S₁.card = n - a := by
    simpa [S₁] using card_filter_Ico_fin (n := n) (l := p) (r := p + (n - a)) (by omega)
  have hS₂ : S₂.card = a - p := by
    have := card_filter_Ico_fin (n := n) (l := p + (n - a)) (r := n) le_rfl
    change S₂.card = _ at this; omega
  have hinv : (Finset.univ.filter fun q : Fin n × Fin n ↦
      q.1 < q.2 ∧ threeBlockPerm n a p ha hp q.2 < threeBlockPerm n a p ha hp q.1) =
      ((S₀ ×ˢ S₁) ∪ (S₁ ×ˢ S₂)) ∪ (S₀ ×ˢ S₂) := by
    ext ⟨x, y⟩; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
      Finset.mem_product, S₀, S₁, S₂, Fin.lt_def, threeBlockPerm_apply_val]; split_ifs <;> omega
  rw [hinv, Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun ⟨_, _⟩ h1 h2 ↦ by
      simp only [Finset.mem_union, Finset.mem_product, Finset.mem_filter, S₀, S₁, S₂] at h1 h2
      omega),
    Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun ⟨_, _⟩ h1 h2 ↦ by
      simp only [Finset.mem_product, Finset.mem_filter, S₀, S₁, S₂] at h1 h2; omega),
    Finset.card_product, Finset.card_product, Finset.card_product, hS₀, hS₁, hS₂]
  have : p * (n - a) + (n - a) * (a - p) = a * (n - a) := by
    rw [mul_comm (n - a) (a - p), ← add_mul, Nat.add_sub_of_le hp]
  omega

/-- For `a < n`, `bruhatLowerCoverGraph (threeBlockPerm n a p)` is complete bipartite between
`[p, p + (n - a))` and its complement. -/
theorem bruhatLowerCoverGraph_threeBlockPerm_adj {n a p : ℕ} (ha : a < n) (hp : p ≤ a)
    (i j : Fin n) :
    (bruhatLowerCoverGraph (threeBlockPerm n a p ha.le hp)).Adj i j ↔
      ((p ≤ i.val ∧ i.val < p + (n - a)) ∧ ¬ (p ≤ j.val ∧ j.val < p + (n - a))) ∨
      (¬ (p ≤ i.val ∧ i.val < p + (n - a)) ∧ (p ≤ j.val ∧ j.val < p + (n - a))) := by
  let P (x : Fin n) := p ≤ x.val ∧ x.val < p + (n - a)
  have hlt (x y : Fin n) (hxy : x < y) :
      (bruhatLowerCoverGraph (threeBlockPerm n a p ha.le hp)).Adj x y ↔
        (P x ∧ ¬ P y) ∨ (¬ P x ∧ P y) := by
    rw [bruhatLowerCoverGraph_adj_of_lt hxy]; have hxy' : x.val < y.val := hxy
    refine ⟨fun ⟨hvyx, hno⟩ ↦ ?_, fun hbip ↦ ⟨?_, fun k hxk hky ⟨h1, h2⟩ ↦ ?_⟩⟩
    · have hvyx' : (threeBlockPerm n a p ha.le hp y).val <
          (threeBlockPerm n a p ha.le hp x).val := hvyx
      rw [threeBlockPerm_apply_val, threeBlockPerm_apply_val] at hvyx'
      by_cases hblock : x.val < p ∧ p + (n - a) ≤ y.val
      · exfalso; refine hno ⟨p, by omega⟩ (Fin.lt_def.mpr hblock.1)
          (Fin.lt_def.mpr (by dsimp; omega)) ⟨?_, ?_⟩ <;>
          · rw [Fin.lt_def, threeBlockPerm_apply_val, threeBlockPerm_apply_val]
            have := y.isLt; dsimp; split_ifs <;> omega
      · dsimp only [P]; split_ifs at hvyx' <;> omega
    · rw [Fin.lt_def, threeBlockPerm_apply_val, threeBlockPerm_apply_val]
      dsimp only [P] at hbip; have := y.isLt; split_ifs <;> omega
    · have hxk' : x.val < k.val := hxk; have hky' : k.val < y.val := hky
      rw [Fin.lt_def, threeBlockPerm_apply_val, threeBlockPerm_apply_val] at h1 h2
      dsimp only [P] at hbip; split_ifs at h1 h2 <;> omega
  rcases lt_trichotomy i j with h | rfl | h
  · exact hlt i j h
  · simp
  · rw [SimpleGraph.adj_comm, hlt j i h]; tauto

/-- For `a < n`, `threeBlockPerm n a p ha.le hp` has `a * (n - a)` lower-cover edges. -/
theorem card_edgeFinset_bruhatLowerCoverGraph_threeBlockPerm {n a p : ℕ} (ha : a < n) (hp : p ≤ a) :
    (bruhatLowerCoverGraph (threeBlockPerm n a p ha.le hp)).edgeFinset.card = a * (n - a) := by
  let B : Finset (Fin n) := Finset.univ.filter fun x ↦ p ≤ x.val ∧ x.val < p + (n - a)
  have hB : B.card = n - a := by
    simpa [B] using card_filter_Ico_fin (n := n) (l := p) (r := p + (n - a)) (by omega)
  have hBc : Bᶜ.card = a := by rw [Finset.card_compl, Fintype.card_fin, hB]; omega
  rw [card_edgeFinset_of_complete_bipartite B (fun x y ↦ by
    simpa [B] using bruhatLowerCoverGraph_threeBlockPerm_adj ha hp x y), hB, hBc, mul_comm]

/-- Every balanced three-block permutation attains the Mantel maximum `n ^ 2 / 4` lower covers. -/
theorem card_bruhatLowerCovers_threeBlockPerm_eq_sq_div_four {n a p : ℕ} (ha : a ≤ n) (hp : p ≤ a)
    (hbal : a = n / 2 ∨ a = n - n / 2) :
    (bruhatLowerCovers (threeBlockPerm n a p ha hp)).card = n ^ 2 / 4 := by
  rw [card_bruhatLowerCovers_eq_card_edgeFinset]
  by_cases hn : n ≤ 1
  · have h0 : n ^ 2 / 4 = 0 := by rcases (by omega : n = 0 ∨ n = 1) with rfl | rfl <;> decide
    rw [h0, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]; intro e he
    induction e using Sym2.ind with | _ i j =>
    exact (bruhatLowerCoverGraph _).ne_of_adj (by simpa using he) (Fin.ext (by omega))
  · rw [card_edgeFinset_bruhatLowerCoverGraph_threeBlockPerm (by omega : a < n) hp]
    rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
    · rw [show a = k by omega, show 2 * k - k = k by omega,
        show (2 * k) ^ 2 = 4 * (k * k) by ring]; omega
    · rw [show (2 * k + 1) ^ 2 = 4 * (k * (k + 1)) + 1 by ring]
      rcases hbal with rfl | rfl
      · rw [show (2 * k + 1) / 2 = k by omega, show 2 * k + 1 - k = k + 1 by omega]; omega
      · rw [show 2 * k + 1 - (2 * k + 1) / 2 = k + 1 by omega,
          show 2 * k + 1 - (k + 1) = k by omega, mul_comm]; omega

private theorem convex_to_interval_fin {n : ℕ} {B : Finset (Fin n)}
    (hconv : ∀ x ∈ B, ∀ y ∈ B, ∀ z : Fin n, x ≤ z → z ≤ y → z ∈ B) :
    ∃ p : ℕ, p + B.card ≤ n ∧ ∀ x : Fin n, x ∈ B ↔ p ≤ x.val ∧ x.val < p + B.card := by
  by_cases hne : B.Nonempty
  · let mn := B.min' hne; let mx := B.max' hne
    have hB : B = Finset.univ.filter fun x : Fin n ↦ mn.val ≤ x.val ∧ x.val < mx.val + 1 := by
      ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun hx ↦ ⟨Finset.min'_le B x hx, Nat.lt_succ_of_le (Finset.le_max' B x hx)⟩,
        fun ⟨h1, h2⟩ ↦ hconv mn (Finset.min'_mem B hne) mx (Finset.max'_mem B hne) x h1
          (Nat.le_of_lt_succ h2)⟩
    have hmnle : mn.val ≤ mx.val := Finset.min'_le B mx (Finset.max'_mem B hne)
    have hcard : B.card = mx.val + 1 - mn.val := hB ▸ card_filter_Ico_fin mx.isLt
    refine ⟨mn.val, by have := mx.isLt; omega, fun x ↦ ?_⟩
    rw [hcard, hB]; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
  · rw [Finset.not_nonempty_iff_eq_empty] at hne; subst hne; exact ⟨0, by simp, fun _ ↦ by simp⟩

private theorem convex_compl_of_min_lt {n : ℕ} {v : Perm (Fin n)} {S T : Finset (Fin n)}
    (hST : ∀ x : Fin n, x ∈ T ↔ x ∉ S)
    (hSadj : ∀ x y : Fin n, (bruhatLowerCoverGraph v).Adj x y ↔ (x ∈ S ∧ y ∈ T) ∨ (x ∈ T ∧ y ∈ S))
    (hS : S.Nonempty) (hT : T.Nonempty) (hlt : S.min' hS < T.min' hT) :
    ∀ y₁ ∈ T, ∀ y₂ ∈ T, ∀ z : Fin n, y₁ ≤ z → z ≤ y₂ → z ∈ T := by
  intro y₁ hy₁ y₂ hy₂ z hy₁z hzy₂; by_contra hz
  have h1 : S.min' hS < y₁ := hlt.trans_le (Finset.min'_le T y₁ hy₁)
  have h2 : y₁ < z := lt_of_le_of_ne hy₁z fun h ↦ hz (h ▸ hy₁)
  have h3 : z < y₂ := lt_of_le_of_ne hzy₂ fun h ↦ hz (h.symm ▸ hy₂)
  have hzS : z ∈ S := by_contra fun h ↦ hz ((hST z).mpr h)
  exact ((bruhatLowerCoverGraph_adj_of_lt (h1.trans (h2.trans h3))).mp
    ((hSadj _ _).mpr (Or.inl ⟨Finset.min'_mem S hS, hy₂⟩))).2 y₁ h1 (h2.trans h3)
    ⟨(((bruhatLowerCoverGraph_adj_of_lt h3).mp ((hSadj _ _).mpr (Or.inl ⟨hzS, hy₂⟩))).1).trans
        ((bruhatLowerCoverGraph_adj_of_lt h2).mp ((hSadj _ _).mpr (Or.inr ⟨hy₁, hzS⟩))).1,
      ((bruhatLowerCoverGraph_adj_of_lt h1).mp
        ((hSadj _ _).mpr (Or.inl ⟨Finset.min'_mem S hS, hy₁⟩))).1⟩

/-- **Exact classification of Mantel-extremal permutations**: if `v : Equiv.Perm (Fin n)` has
`n ^ 2 / 4` lower Bruhat covers, then `v = threeBlockPerm n a p ha hp` with
`a = n / 2` or `a = n - n / 2` and `p ≤ a`. -/
theorem eq_threeBlockPerm_of_card_lowerCovers_eq {n : ℕ} (v : Perm (Fin n))
    (hv : (bruhatLowerCovers v).card = n ^ 2 / 4) :
    ∃ (a p : ℕ) (ha : a ≤ n) (hp : p ≤ a),
      (a = n / 2 ∨ a = n - n / 2) ∧ v = threeBlockPerm n a p ha hp := by
  by_cases hn : n ≤ 1
  · refine ⟨n / 2, 0, by omega, Nat.zero_le _, Or.inl rfl, ?_⟩
    ext x; have := (v x).isLt
    have := (threeBlockPerm n (n / 2) 0 (by omega) (Nat.zero_le _) x).isLt; omega
  rw [card_bruhatLowerCovers_eq_card_edgeFinset] at hv
  obtain ⟨A, hAcard, hAadj⟩ :=
    SimpleGraph.exists_bipartition_of_cliqueFree_three_of_card_edgeFinset_eq
      (cliqueFree_three_bruhatLowerCoverGraph v) (by simpa only [Fintype.card_fin] using hv)
  rw [Fintype.card_fin] at hAcard
  have hAc_card : Aᶜ.card = n - n / 2 := by rw [Finset.card_compl, Fintype.card_fin, hAcard]
  have hAne : A.Nonempty := Finset.card_pos.mp (by omega)
  have hAcne : Aᶜ.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨B, hBcard, hBadj, hBconv⟩ :
      ∃ B : Finset (Fin n), (B.card = n - n / 2 ∨ B.card = n / 2) ∧
        (∀ x y, (bruhatLowerCoverGraph v).Adj x y ↔ (x ∈ B ∧ y ∉ B) ∨ (x ∉ B ∧ y ∈ B)) ∧
        (∀ x ∈ B, ∀ y ∈ B, ∀ z, x ≤ z → z ≤ y → z ∈ B) :=
    (show A.min' hAne ≠ Aᶜ.min' hAcne from fun heq ↦
      (Finset.mem_compl.mp (Finset.min'_mem Aᶜ hAcne)) (heq ▸ Finset.min'_mem A hAne)).lt_or_gt.elim
      (fun hlt ↦ ⟨Aᶜ, Or.inl hAc_card, fun x y ↦ by rw [hAadj]; simp [or_comm],
        convex_compl_of_min_lt (fun _ ↦ Finset.mem_compl) (fun x y ↦ by simpa using hAadj x y)
          hAne hAcne hlt⟩)
      (fun hgt ↦ ⟨A, Or.inr hAcard, hAadj, convex_compl_of_min_lt (fun _ ↦ by simp)
        (fun x y ↦ by rw [hAadj]; simp [or_comm]) hAcne hAne hgt⟩)
  obtain ⟨p, hpbound, hBmem⟩ := convex_to_interval_fin hBconv
  let a : ℕ := n - B.card
  have hBlen : n - a = B.card := by
    have : B.card ≤ n := by simpa using Finset.card_le_univ B
    omega
  have hmono : ∀ (d : ℕ) (x y : Fin n), y.val - x.val = d → x < y →
      ((x.val < p ∧ y.val < p) ∨ (p ≤ x.val ∧ y.val < p + B.card) ∨
        (p + B.card ≤ x.val ∧ p + B.card ≤ y.val)) → v x < v y := by
    intro d; induction d using Nat.strong_induction_on with | _ d ih =>
    intro x y hd hxy hblk; refine (v.injective.ne hxy.ne).lt_or_gt.resolve_right fun hgt ↦ ?_
    have hnot : ¬ (bruhatLowerCoverGraph v).Adj x y := by rw [hBadj, hBmem x, hBmem y]; omega
    rw [bruhatLowerCoverGraph_adj_of_lt hxy] at hnot; push Not at hnot
    obtain ⟨k, hxk, hky, hvk⟩ := hnot hgt
    have hxk' : x.val < k.val := hxk; have hky' : k.val < y.val := hky
    have hblk' : (x.val < p ∧ k.val < p) ∨ (p ≤ x.val ∧ k.val < p + B.card) ∨
        (p + B.card ≤ x.val ∧ p + B.card ≤ k.val) := by
      rcases hblk with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      exacts [Or.inl ⟨h1, hky'.trans h2⟩, Or.inr (Or.inl ⟨h1, hky'.trans h2⟩),
        Or.inr (Or.inr ⟨h1, h1.trans hxk'.le⟩)]
    exact lt_asymm (ih _ (hd ▸ Nat.sub_lt_sub_right hxk'.le hky') x k rfl hxk hblk') hvk.2
  have h12 {x y : Fin n} (hx : x.val < p) (hy1 : p ≤ y.val) (hy2 : y.val < p + B.card) :
      v y < v x := ((bruhatLowerCoverGraph_adj_of_lt (Fin.lt_def.mpr (by omega))).mp
    ((hBadj _ _).mpr (Or.inr ⟨(hBmem _).not.mpr (by omega), (hBmem _).mpr ⟨hy1, hy2⟩⟩))).1
  have h23 {x y : Fin n} (hx1 : p ≤ x.val) (hx2 : x.val < p + B.card) (hy : p + B.card ≤ y.val) :
      v y < v x := ((bruhatLowerCoverGraph_adj_of_lt (Fin.lt_def.mpr (by omega))).mp
    ((hBadj _ _).mpr (Or.inl ⟨(hBmem _).mpr ⟨hx1, hx2⟩, (hBmem _).not.mpr (by omega)⟩))).1
  refine ⟨a, p, Nat.sub_le n B.card, by omega, by omega, perm_eq_of_lt_imp_lt fun x y hwxy ↦ ?_⟩
  have hwxy' : (threeBlockPerm n a p (Nat.sub_le n B.card) (by omega) x).val <
      (threeBlockPerm n a p (Nat.sub_le n B.card) (by omega) y).val := hwxy
  rw [threeBlockPerm_apply_val, threeBlockPerm_apply_val, hBlen] at hwxy'; have hy_lt := y.isLt
  by_cases hx1 : x.val < p <;> by_cases hy1 : y.val < p
  · exact hmono _ x y rfl (Fin.lt_def.mpr (by split_ifs at hwxy'; omega)) (Or.inl ⟨hx1, hy1⟩)
  · split_ifs at hwxy' <;> omega
  · by_cases hx2 : x.val < p + B.card
    · exact h12 hy1 (by omega) hx2
    · exact (h23 (x := ⟨p, by omega⟩) le_rfl (by dsimp; omega) (by omega)).trans
        (h12 (y := ⟨p, by omega⟩) hy1 le_rfl (by dsimp; omega))
  · by_cases hx2 : x.val < p + B.card <;> by_cases hy2 : y.val < p + B.card
    · exact hmono _ x y rfl (Fin.lt_def.mpr (by split_ifs at hwxy'; omega)) (by omega)
    · split_ifs at hwxy'; omega
    · exact h23 (by omega) hy2 (by omega)
    · exact hmono _ x y rfl (Fin.lt_def.mpr (by split_ifs at hwxy'; omega)) (by omega)

/-- Complete equivalence characterizing all Mantel-extremal permutations in `Equiv.Perm (Fin n)`. -/
theorem card_bruhatLowerCovers_eq_sq_div_four_iff {n : ℕ} (v : Perm (Fin n)) :
    (bruhatLowerCovers v).card = n ^ 2 / 4 ↔
      ∃ (a p : ℕ) (ha : a ≤ n) (hp : p ≤ a),
        (a = n / 2 ∨ a = n - n / 2) ∧ v = threeBlockPerm n a p ha hp :=
  ⟨eq_threeBlockPerm_of_card_lowerCovers_eq v, fun ⟨_, _, ha, hp, hbal, hEq⟩ ↦
    hEq ▸ card_bruhatLowerCovers_threeBlockPerm_eq_sq_div_four ha hp hbal⟩

/-! #### Exact Finite Classifications for `n = 4, 6, 7` -/

/-- In `S_4`, `(bruhatLowerCovers v).card = 4` iff `v` is one of `2` three-block permutations. -/
theorem card_bruhatLowerCovers_fin4_eq_four_iff (v : Perm (Fin 4)) :
    (bruhatLowerCovers v).card = 4 ↔
      v = threeBlockPerm 4 2 0 (by omega) (by omega) ∨
      v = threeBlockPerm 4 2 1 (by omega) (by omega) := by
  change (bruhatLowerCovers v).card = 4 ^ 2 / 4 ↔ _; rw [card_bruhatLowerCovers_eq_sq_div_four_iff]
  refine ⟨fun ⟨a, p, ha, hp, hbal, hEq⟩ ↦ ?_,
    by rintro (rfl | rfl) <;> exact ⟨2, _, by omega, by omega, Or.inl rfl, rfl⟩⟩
  subst hEq; obtain rfl : a = 2 := by omega
  rcases (by omega : p = 0 ∨ p = 1 ∨ p = 2) with rfl | rfl | rfl <;>
    simp [threeBlockPerm_eq_swap_params]

/-- The `2` Mantel-extremal permutations in `S_4` are distinct. -/
theorem threeBlockPerm_fin4_ne :
    threeBlockPerm 4 2 0 (by omega) (by omega) ≠ threeBlockPerm 4 2 1 (by omega) (by omega) := by
  intro h; have := congrArg (fun f : Perm (Fin 4) ↦ (f 0).val) h
  simp [threeBlockPerm_apply_val] at this

/-- In `S_6`, `(bruhatLowerCovers v).card = 9` iff `v` is one of `3` three-block permutations. -/
theorem card_bruhatLowerCovers_fin6_eq_nine_iff (v : Perm (Fin 6)) :
    (bruhatLowerCovers v).card = 9 ↔
      v = threeBlockPerm 6 3 0 (by omega) (by omega) ∨
      v = threeBlockPerm 6 3 1 (by omega) (by omega) ∨
      v = threeBlockPerm 6 3 2 (by omega) (by omega) := by
  change (bruhatLowerCovers v).card = 6 ^ 2 / 4 ↔ _; rw [card_bruhatLowerCovers_eq_sq_div_four_iff]
  refine ⟨fun ⟨a, p, ha, hp, hbal, hEq⟩ ↦ ?_,
    by rintro (rfl | rfl | rfl) <;> exact ⟨3, _, by omega, by omega, Or.inl rfl, rfl⟩⟩
  subst hEq; obtain rfl : a = 3 := by omega
  rcases (by omega : p = 0 ∨ p = 1 ∨ p = 2 ∨ p = 3) with rfl | rfl | rfl | rfl <;>
    simp [threeBlockPerm_eq_swap_params]

/-- The `3` Mantel-extremal permutations in `S_6` are pairwise distinct. -/
theorem threeBlockPerm_fin6_pairwise_ne :
    threeBlockPerm 6 3 0 (by omega) (by omega) ≠ threeBlockPerm 6 3 1 (by omega) (by omega) ∧
    threeBlockPerm 6 3 0 (by omega) (by omega) ≠ threeBlockPerm 6 3 2 (by omega) (by omega) ∧
    threeBlockPerm 6 3 1 (by omega) (by omega) ≠ threeBlockPerm 6 3 2 (by omega) (by omega) := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩ <;>
    · have := congrArg (fun f : Perm (Fin 6) ↦ (f 0).val) h; simp [threeBlockPerm_apply_val] at this

/-- In `S_7`, `(bruhatLowerCovers v).card = 12` iff `v` is one of `7` three-block permutations. -/
theorem card_bruhatLowerCovers_fin7_eq_twelve_iff (v : Perm (Fin 7)) :
    (bruhatLowerCovers v).card = 12 ↔
      v = threeBlockPerm 7 3 0 (by omega) (by omega) ∨
      v = threeBlockPerm 7 3 1 (by omega) (by omega) ∨
      v = threeBlockPerm 7 3 2 (by omega) (by omega) ∨
      v = threeBlockPerm 7 4 0 (by omega) (by omega) ∨
      v = threeBlockPerm 7 4 1 (by omega) (by omega) ∨
      v = threeBlockPerm 7 4 2 (by omega) (by omega) ∨
      v = threeBlockPerm 7 4 3 (by omega) (by omega) := by
  change (bruhatLowerCovers v).card = 7 ^ 2 / 4 ↔ _; rw [card_bruhatLowerCovers_eq_sq_div_four_iff]
  refine ⟨fun ⟨a, p, ha, hp, hbal, hEq⟩ ↦ ?_, fun h ↦ ?_⟩
  · subst hEq; rcases (by omega : a = 3 ∨ a = 4) with rfl | rfl
    · rcases (by omega : p = 0 ∨ p = 1 ∨ p = 2 ∨ p = 3) with rfl | rfl | rfl | rfl <;>
        simp [threeBlockPerm_eq_swap_params]
    · rcases (by omega : p = 0 ∨ p = 1 ∨ p = 2 ∨ p = 3 ∨ p = 4) with
        rfl | rfl | rfl | rfl | rfl <;> simp [threeBlockPerm_eq_swap_params]
  · rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | exact ⟨3, _, by omega, by omega, Or.inl rfl, rfl⟩
            | exact ⟨4, _, by omega, by omega, Or.inr rfl, rfl⟩

/-- The `7` Mantel-extremal permutations in `S_7` are pairwise distinct. -/
theorem card_fin7_extremal_list_nodup :
    ([threeBlockPerm 7 3 0 (by omega) (by omega), threeBlockPerm 7 3 1 (by omega) (by omega),
      threeBlockPerm 7 3 2 (by omega) (by omega), threeBlockPerm 7 4 0 (by omega) (by omega),
      threeBlockPerm 7 4 1 (by omega) (by omega), threeBlockPerm 7 4 2 (by omega) (by omega),
      threeBlockPerm 7 4 3 (by omega) (by omega)] : List (Perm (Fin 7))).Nodup :=
  List.Nodup.of_map (fun u : Perm (Fin 7) ↦ ((u 0).val, (u 1).val, (u 2).val, (u 3).val)) (by
    simp only [List.map_cons, List.map_nil, threeBlockPerm_apply_val]; decide)

end ThreeBlockAndClassification

/-! ### Section 4: Descent Sets and Bigrassmannian Block-Swap Classification -/

section BigrassmannianBlockSwap

variable {n : ℕ}

/-- The **left descent set** of `w : Equiv.Perm (Fin n)`: `i : Fin (n - 1)` with `s_i * w < w`. -/
def leftDescentSet (w : Perm (Fin n)) : Set (Fin (n - 1)) :=
  {i | (permCoxeterSystem n).IsLeftDescent w i}

/-- The **right descent set** of `w : Equiv.Perm (Fin n)`: `i : Fin (n - 1)` with `w * s_i < w`. -/
def rightDescentSet (w : Perm (Fin n)) : Set (Fin (n - 1)) :=
  {i | (permCoxeterSystem n).IsRightDescent w i}

theorem leftDescentSet_def (w : Perm (Fin n)) :
    leftDescentSet w = {i | (permCoxeterSystem n).IsLeftDescent w i} := rfl

theorem rightDescentSet_def (w : Perm (Fin n)) :
    rightDescentSet w = {i | (permCoxeterSystem n).IsRightDescent w i} := rfl

@[simp, grind =] theorem mem_rightDescentSet_iff {w : Perm (Fin n)} {i : Fin (n - 1)} :
    i ∈ rightDescentSet w ↔ w ⟨i.val + 1, by omega⟩ < w ⟨i.val, by omega⟩ := by
  change (permCoxeterSystem n).IsRightDescent w i ↔ _
  rw [isRightDescent_permCoxeterSystem_iff,
    show BraidGroup.strand i = ⟨i.val, by omega⟩ from Fin.ext (BraidGroup.val_strand i),
    show BraidGroup.strandSucc i = ⟨i.val + 1, by omega⟩ from Fin.ext (BraidGroup.val_strandSucc i)]

@[simp, grind =] theorem mem_leftDescentSet_iff {w : Perm (Fin n)} {i : Fin (n - 1)} :
    i ∈ leftDescentSet w ↔ w⁻¹ ⟨i.val + 1, by omega⟩ < w⁻¹ ⟨i.val, by omega⟩ := by
  change (permCoxeterSystem n).IsLeftDescent w i ↔ _
  rw [isLeftDescent_permCoxeterSystem_iff,
    show BraidGroup.strand i = ⟨i.val, by omega⟩ from Fin.ext (BraidGroup.val_strand i),
    show BraidGroup.strandSucc i = ⟨i.val + 1, by omega⟩ from Fin.ext (BraidGroup.val_strandSucc i)]

@[simp] theorem leftDescentSet_inv (w : Perm (Fin n)) :
    leftDescentSet w⁻¹ = rightDescentSet w := by ext i; simp

@[simp] theorem rightDescentSet_inv (w : Perm (Fin n)) :
    rightDescentSet w⁻¹ = leftDescentSet w := by ext i; simp

/-- Underlying function of `blockSwapPerm`, swapping `[p, p + m₁)` and `[p + m₁, p + m₁ + m₂)`. -/
def blockSwapFun (n p m₁ m₂ : ℕ) (h : p + m₁ + m₂ ≤ n) (k : Fin n) : Fin n :=
  if h1 : k.val < p then k
  else if h2 : k.val < p + m₁ then ⟨k.val + m₂, by omega⟩
  else if h3 : k.val < p + m₁ + m₂ then ⟨k.val - m₁, by omega⟩
  else k

theorem blockSwapFun_inv (n p m₁ m₂ : ℕ) (h : p + m₁ + m₂ ≤ n) (k : Fin n) :
    blockSwapFun n p m₂ m₁ (by omega) (blockSwapFun n p m₁ m₂ h k) = k := by
  ext; dsimp only [blockSwapFun]; by_cases h1 : k.val < p; · simp [h1]
  by_cases h2 : k.val < p + m₁
  · simp [h1, h2, show ¬ k.val + m₂ < p by omega, show ¬ k.val + m₂ < p + m₂ by omega,
      show k.val + m₂ < p + m₂ + m₁ by omega]
  by_cases h3 : k.val < p + m₁ + m₂
  · simp [h1, h2, h3, show ¬ k.val - m₁ < p by omega, show k.val - m₁ < p + m₂ by omega]; omega
  · simp [h1, h2, h3, show ¬ k.val < p + m₂ by omega, show ¬ k.val < p + m₂ + m₁ by omega]

/-- The **adjacent block-swap permutation** `blockSwapPerm n p m₁ m₂ h : Equiv.Perm (Fin n)` with
`p + m₁ + m₂ ≤ n`: swaps `[p, p + m₁)` and `[p + m₁, p + m₁ + m₂)` order-preservingly. -/
def blockSwapPerm (n p m₁ m₂ : ℕ) (h : p + m₁ + m₂ ≤ n) : Perm (Fin n) where
  toFun := blockSwapFun n p m₁ m₂ h
  invFun := blockSwapFun n p m₂ m₁ (by omega)
  left_inv := blockSwapFun_inv n p m₁ m₂ h
  right_inv := blockSwapFun_inv n p m₂ m₁ (by omega)

theorem blockSwapPerm_apply_val (n p m₁ m₂ : ℕ) (h : p + m₁ + m₂ ≤ n) (k : Fin n) :
    (blockSwapPerm n p m₁ m₂ h k).val =
      if k.val < p then k.val else if k.val < p + m₁ then k.val + m₂
      else if k.val < p + m₁ + m₂ then k.val - m₁ else k.val := by
  dsimp only [blockSwapPerm, blockSwapFun, Equiv.coe_fn_mk]; split_ifs <;> rfl

/-- The inverse of `blockSwapPerm n p m₁ m₂ h` swaps `m₁` and `m₂`. -/
theorem blockSwapPerm_inv (n p m₁ m₂ : ℕ) (h : p + m₁ + m₂ ≤ n) :
    (blockSwapPerm n p m₁ m₂ h)⁻¹ = blockSwapPerm n p m₂ m₁ (by omega) := rfl

/-- A symmetric block-swap `blockSwapPerm n p m m h` is an involution. -/
theorem blockSwapPerm_mul_self (n p m : ℕ) (h : p + m + m ≤ n) :
    blockSwapPerm n p m m h * blockSwapPerm n p m m h = 1 := by
  conv_lhs => rhs; rw [← blockSwapPerm_inv n p m m h]
  exact mul_inv_cancel _

/-- The Coxeter length of `blockSwapPerm n p m₁ m₂ h` equals `m₁ * m₂`. -/
theorem length_blockSwapPerm (n p m₁ m₂ : ℕ) (h : p + m₁ + m₂ ≤ n) :
    (permCoxeterSystem n).length (blockSwapPerm n p m₁ m₂ h) = m₁ * m₂ := by
  rw [permCoxeterSystem_length_eq_card_inversion]
  let T₁ : Finset (Fin n) := Finset.univ.filter fun x ↦ p ≤ x.val ∧ x.val < p + m₁
  let T₂ : Finset (Fin n) := Finset.univ.filter fun x ↦ p + m₁ ≤ x.val ∧ x.val < p + m₁ + m₂
  have hinv : (Finset.univ.filter fun q : Fin n × Fin n ↦
      q.1 < q.2 ∧ blockSwapPerm n p m₁ m₂ h q.2 < blockSwapPerm n p m₁ m₂ h q.1) = T₁ ×ˢ T₂ := by
    ext ⟨x, y⟩; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product,
      T₁, T₂, Fin.lt_def, blockSwapPerm_apply_val]; split_ifs <;> omega
  rw [hinv, Finset.card_product, show T₁.card = m₁ by
      simpa [T₁] using card_filter_Ico_fin (n := n) (l := p) (r := p + m₁) (by omega),
    show T₂.card = m₂ by
      simpa [T₂] using card_filter_Ico_fin (n := n) (l := p + m₁) (r := p + m₁ + m₂) h]

/-- For `1 ≤ m₁, m₂`, `blockSwapPerm n p m₁ m₂ h` has unique right descent `⟨p + m₁ - 1, _⟩`. -/
theorem rightDescentSet_blockSwapPerm {n p m₁ m₂ : ℕ} (hm₁ : 1 ≤ m₁) (hm₂ : 1 ≤ m₂)
    (h : p + m₁ + m₂ ≤ n) :
    rightDescentSet (blockSwapPerm n p m₁ m₂ h) = {⟨p + m₁ - 1, by omega⟩} := by
  ext i; simp only [mem_rightDescentSet_iff, Set.mem_singleton_iff, Fin.lt_def, Fin.ext_iff,
    blockSwapPerm_apply_val]; split_ifs <;> omega

/-- For `1 ≤ m₁, m₂`, `blockSwapPerm n p m₁ m₂ h` has unique left descent `⟨p + m₂ - 1, _⟩`. -/
theorem leftDescentSet_blockSwapPerm {n p m₁ m₂ : ℕ} (hm₁ : 1 ≤ m₁) (hm₂ : 1 ≤ m₂)
    (h : p + m₁ + m₂ ≤ n) :
    leftDescentSet (blockSwapPerm n p m₁ m₂ h) = {⟨p + m₂ - 1, by omega⟩} := by
  rw [← rightDescentSet_inv, blockSwapPerm_inv]
  exact rightDescentSet_blockSwapPerm hm₂ hm₁ (by omega)

private theorem strictMono_on_interval_of_no_rightDescent {n : ℕ} {w : Perm (Fin n)} {l r : ℕ}
    (hno : ∀ i : Fin (n - 1), l ≤ i.val → i.val + 1 < r → i ∉ rightDescentSet w)
    {x y : Fin n} (hl : l ≤ x.val) (hxy : x < y) (hr : y.val < r) : w x < w y := by
  have haux (d : ℕ) : ∀ a b : Fin n, b.val = a.val + d → l ≤ a.val → b.val < r → w a ≤ w b := by
    induction d with
    | zero => intro a b hab _ _; exact (congrArg w (Fin.ext (by omega))).le
    | succ d ih =>
      intro a b hab hla hbr; let i : Fin (n - 1) := ⟨a.val + d, by have := b.isLt; omega⟩
      have h := not_lt.mp <| mem_rightDescentSet_iff.not.mp <|
        hno i (by dsimp [i]; omega) (by dsimp [i]; omega)
      exact (ih a ⟨i.val, by omega⟩ rfl hla (by dsimp [i]; omega)).trans
        (by convert h using 2; exact Fin.ext (by dsimp [i]; omega))
  exact lt_of_le_of_ne (haux (y.val - x.val) x y (by have : x.val < y.val := hxy; omega) hl hr)
    (w.injective.ne hxy.ne)

private theorem eq_filter_lt_of_downward_closed {n l r : ℕ} (hlr : l ≤ r) (hrn : r ≤ n)
    {S : Finset (Fin n)} (hsub : ∀ x ∈ S, l ≤ x.val ∧ x.val < r)
    (hdown : ∀ x ∈ S, ∀ y : Fin n, l ≤ y.val → y < x → y ∈ S) :
    l + S.card ≤ r ∧ S = Finset.univ.filter fun x : Fin n ↦ l ≤ x.val ∧ x.val < l + S.card := by
  have hSsub : S ⊆ Finset.univ.filter fun x : Fin n ↦ l ≤ x.val ∧ x.val < l + S.card := by
    intro x hx; have hxr := hsub x hx
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxr.1, by_contra fun hge ↦ ?_⟩
    have hcard := Finset.card_le_card (s := Finset.univ.filter fun y : Fin n ↦
        l ≤ y.val ∧ y.val < x.val + 1) (t := S) fun y hy ↦ by
      rcases (Finset.mem_filter.mp hy).2 with ⟨hly, hyx⟩
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hyx) with hlt' | heq
      exacts [hdown x hx y hly (Fin.lt_def.mpr hlt'), (Fin.ext heq : y = x) ▸ hx]
    rw [card_filter_Ico_fin x.isLt] at hcard; omega
  have h1 := Finset.card_le_card (s := S)
    (t := Finset.univ.filter fun x : Fin n ↦ l ≤ x.val ∧ x.val < r)
    (fun x hx ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsub x hx⟩)
  rw [card_filter_Ico_fin hrn] at h1
  exact ⟨by omega, Finset.eq_of_subset_of_card_le hSsub
    (by rw [card_filter_Ico_fin (by omega)]; omega)⟩

/-- **Lascoux–Schützenberger classification of bigrassmannian permutations**: if
`v : Equiv.Perm (Fin n)` has unique left descent `h₁` and unique right descent `h₂`, then `v` is an
adjacent block-swap `blockSwapPerm n p (h₂ + 1 - p) (h₁ + 1 - p)`. -/
theorem eq_blockSwapPerm_of_unique_left_right_descents {n : ℕ} {v : Perm (Fin n)}
    {h₁ h₂ : Fin (n - 1)} (hL : leftDescentSet v = {h₁}) (hR : rightDescentSet v = {h₂}) :
    ∃ (p : ℕ) (hp₁ : p ≤ h₁.val) (hp₂ : p ≤ h₂.val) (hbound : h₁.val + h₂.val + 2 - p ≤ n),
      v = blockSwapPerm n p (h₂.val + 1 - p) (h₁.val + 1 - p) (by omega) := by
  let H₁ : ℕ := h₁.val + 1; let H₂ : ℕ := h₂.val + 1
  have hmono (w : Perm (Fin n)) (h : Fin (n - 1)) (hw : rightDescentSet w = {h}) :
      (∀ {x y : Fin n}, x < y → y.val < h.val + 1 → w x < w y) ∧
      (∀ {x y : Fin n}, h.val + 1 ≤ x.val → x < y → w x < w y) :=
    ⟨fun hxy hy ↦ strictMono_on_interval_of_no_rightDescent (l := 0) (r := h.val + 1)
        (fun i _ hi hm ↦ by rw [hw, Set.mem_singleton_iff] at hm; subst hm; omega)
        (Nat.zero_le _) hxy hy,
     fun {x y} hx hxy ↦ strictMono_on_interval_of_no_rightDescent (l := h.val + 1) (r := n)
        (fun i hi _ hm ↦ by rw [hw, Set.mem_singleton_iff] at hm; subst hm; omega) hx hxy y.isLt⟩
  obtain ⟨hv_left, hv_right⟩ := hmono v h₂ hR
  obtain ⟨hvi_lo, hvi_hi⟩ := hmono v⁻¹ h₁ (by rwa [rightDescentSet_inv])
  let P : Finset (Fin n) := Finset.univ.filter fun x ↦ x.val < H₂ ∧ (v x).val < H₁
  let Q : Finset (Fin n) := Finset.univ.filter fun x ↦ H₂ ≤ x.val ∧ (v x).val < H₁
  set p := P.card; set q := Q.card
  obtain ⟨hpH, hP_eq⟩ : 0 + p ≤ H₂ ∧
      P = Finset.univ.filter fun x : Fin n ↦ 0 ≤ x.val ∧ x.val < 0 + p :=
    eq_filter_lt_of_downward_closed (l := 0) (r := H₂) (Nat.zero_le _) (by omega)
      (fun _ hx ↦ ⟨Nat.zero_le _, (Finset.mem_filter.mp hx).2.1⟩) (fun _ hx _ _ hyx ↦ by
        rcases (Finset.mem_filter.mp hx).2 with ⟨hxH, hvx⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Fin.lt_def.mp hyx).trans hxH,
          (Fin.lt_def.mp (hv_left hyx hxH)).trans hvx⟩)
  obtain ⟨hQle, hQ_eq⟩ : H₂ + q ≤ n ∧
      Q = Finset.univ.filter fun x : Fin n ↦ H₂ ≤ x.val ∧ x.val < H₂ + q :=
    eq_filter_lt_of_downward_closed (l := H₂) (r := n) (by omega) le_rfl
      (fun x hx ↦ ⟨(Finset.mem_filter.mp hx).2.1, x.isLt⟩) (fun _ hx _ hly hyx ↦ by
        rcases (Finset.mem_filter.mp hx).2 with ⟨_, hvx⟩
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, hly, (Fin.lt_def.mp (hv_right hly hyx)).trans hvx⟩)
  have hPQ : p + q = H₁ := by
    have hunion : P ∪ Q = Finset.univ.filter fun x : Fin n ↦ (v x).val < H₁ := by
      ext x; simp only [P, Q, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]; omega
    rw [show p + q = (P ∪ Q).card from (Finset.card_union_of_disjoint (Finset.disjoint_left.mpr
      fun _ h1 h2 ↦ by simp only [P, Q, Finset.mem_filter] at h1 h2; omega)).symm, hunion]
    trans (Finset.univ.filter fun y : Fin n ↦ y.val < H₁).card
    · exact Finset.card_bij (fun x _ ↦ v x)
        (fun _ hx ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2⟩)
        (fun _ _ _ _ h ↦ v.injective h) (fun y hy ↦ ⟨v.symm y, Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, by simpa using (Finset.mem_filter.mp hy).2⟩, v.apply_symm_apply y⟩)
    · simpa using card_filter_Ico_fin (n := n) (l := 0) (r := H₁) (by omega)
  have hlo_iff (x : Fin n) : (v x).val < H₁ ↔ x.val < p ∨ (H₂ ≤ x.val ∧ x.val < H₂ + q) := by
    by_cases hx : x.val < H₂
    · have h := Finset.ext_iff.mp hP_eq x
      simp only [P, Finset.mem_filter, Finset.mem_univ, true_and, Nat.zero_le, zero_add, hx] at h
      omega
    · have h := Finset.ext_iff.mp hQ_eq x
      simp only [Q, Finset.mem_filter, Finset.mem_univ, true_and, show H₂ ≤ x.val by omega] at h
      omega
  have hord (a b : Fin n) (hab : a < b) (hsame : ((v a).val < H₁ ∧ (v b).val < H₁) ∨
      (H₁ ≤ (v a).val ∧ H₁ ≤ (v b).val)) : v a < v b :=
    (v.injective.ne hab.ne).lt_or_gt.resolve_right fun hgt ↦ by
      have hinv := hsame.elim (fun h ↦ hvi_lo hgt h.1) (fun h ↦ hvi_hi h.2 hgt)
      simp only [inv_def, Equiv.symm_apply_apply] at hinv; exact lt_asymm hab hinv
  have hdesc : v ⟨h₂.val + 1, by omega⟩ < v ⟨h₂.val, by omega⟩ :=
    mem_rightDescentSet_iff.mp (hR.symm ▸ Set.mem_singleton h₂)
  have hp₂ : p ≤ h₂.val := by_contra fun hnot ↦ lt_asymm hdesc <| hord _ _
    (Fin.lt_def.mpr (by dsimp; omega)) (Or.inl ⟨(hlo_iff _).mpr (by dsimp; omega),
      (Fin.lt_def.mp hdesc).trans ((hlo_iff _).mpr (by dsimp; omega))⟩)
  have hp₁ : p ≤ h₁.val := by_contra fun hnot ↦ lt_asymm hdesc <| hord _ _
    (Fin.lt_def.mpr (by dsimp; omega)) (Or.inr
      ⟨(not_lt.mp ((hlo_iff _).not.mpr (by dsimp; omega))).trans (Fin.lt_def.mp hdesc).le,
       not_lt.mp ((hlo_iff _).not.mpr (by dsimp; omega))⟩)
  refine ⟨p, hp₁, hp₂, by omega, perm_eq_of_lt_imp_lt fun x y hwxy ↦ ?_⟩
  have hwxy' : (blockSwapPerm n p (h₂.val + 1 - p) (h₁.val + 1 - p) (by omega) x).val <
      (blockSwapPerm n p (h₂.val + 1 - p) (h₁.val + 1 - p) (by omega) y).val := hwxy
  rw [blockSwapPerm_apply_val, blockSwapPerm_apply_val] at hwxy'
  by_cases hvx : (v x).val < H₁ <;> by_cases hvy : (v y).val < H₁
  · have := (hlo_iff x).mp hvx; have := (hlo_iff y).mp hvy
    exact hord x y (Fin.lt_def.mpr (by split_ifs at hwxy' <;> omega)) (Or.inl ⟨hvx, hvy⟩)
  · exact Fin.lt_def.mpr (by omega)
  · have := (hlo_iff x).not.mp hvx; have := (hlo_iff y).mp hvy; split_ifs at hwxy' <;> omega
  · have := (hlo_iff x).not.mp hvx; have := (hlo_iff y).not.mp hvy
    exact hord x y (Fin.lt_def.mpr (by split_ifs at hwxy' <;> omega)) (Or.inr ⟨by omega, by omega⟩)

/-- Equivalence characterizing bigrassmannian permutations with unique descents `h₁`, `h₂`. -/
theorem leftDescentSet_and_rightDescentSet_eq_singleton_iff {n : ℕ} {v : Perm (Fin n)}
    {h₁ h₂ : Fin (n - 1)} :
    (leftDescentSet v = {h₁} ∧ rightDescentSet v = {h₂}) ↔
      ∃ (p : ℕ) (hp₁ : p ≤ h₁.val) (hp₂ : p ≤ h₂.val) (hbound : h₁.val + h₂.val + 2 - p ≤ n),
        v = blockSwapPerm n p (h₂.val + 1 - p) (h₁.val + 1 - p) (by omega) := by
  refine ⟨fun ⟨hL, hR⟩ ↦ eq_blockSwapPerm_of_unique_left_right_descents hL hR, ?_⟩
  rintro ⟨p, hp₁, hp₂, hbound, rfl⟩
  exact ⟨(leftDescentSet_blockSwapPerm (by omega) (by omega) (by omega)).trans
      (congrArg _ (Fin.ext (by simp; omega))),
    (rightDescentSet_blockSwapPerm (by omega) (by omega) (by omega)).trans
      (congrArg _ (Fin.ext (by simp; omega)))⟩

/-- **Symmetric bigrassmannian block-swap classification**: if `leftDescentSet v = {h}` and
`rightDescentSet v = {h}`, then `v = blockSwapPerm n p (h + 1 - p) (h + 1 - p) _`. -/
theorem eq_blockSwap_of_unique_descents {n : ℕ} {v : Perm (Fin n)} {h : Fin (n - 1)}
    (hL : leftDescentSet v = {h}) (hR : rightDescentSet v = {h}) :
    ∃ (p : ℕ) (hp : p ≤ h.val) (hbound : 2 * h.val + 2 - p ≤ n),
      v = blockSwapPerm n p (h.val + 1 - p) (h.val + 1 - p) (by omega) := by
  obtain ⟨p, hp, _, hbound, hv⟩ := eq_blockSwapPerm_of_unique_left_right_descents hL hR
  exact ⟨p, hp, by omega, hv⟩

/-! ### Section 5: Non-Vacuity Witnesses on `Fin 4` and `Fin 6` -/

/-- Non-vacuity witnesses on `Fin 4` and `Fin 6` for Mantel extremality and block-swaps. -/
theorem bruhatExtremal_fin4_fin6_witnesses :
    (bruhatLowerCovers (threeBlockPerm 4 2 0 (by omega) (by omega))).card = 4 ∧
    (bruhatLowerCovers (1 : Perm (Fin 4))).card ≠ 4 ∧
    (bruhatLowerCovers (threeBlockPerm 6 3 1 (by omega) (by omega))).card = 9 ∧
    (permCoxeterSystem 6).length (threeBlockPerm 6 3 1 (by omega) (by omega)) = 11 ∧
    leftDescentSet (blockSwapPerm 4 0 2 2 (by omega)) = {⟨1, by omega⟩} ∧
    rightDescentSet (blockSwapPerm 4 0 2 2 (by omega)) = {⟨1, by omega⟩} ∧
    blockSwapPerm 6 0 3 3 (by omega) = threeBlockPerm 6 3 0 (by omega) (by omega) ∧
    leftDescentSet (blockSwapPerm 6 0 3 3 (by omega)) = {⟨2, by omega⟩} ∧
    rightDescentSet (blockSwapPerm 6 0 3 3 (by omega)) = {⟨2, by omega⟩} := by
  have h1 : (bruhatLowerCoverGraph (1 : Perm (Fin 4))).edgeFinset = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]; intro e he; induction e using Sym2.ind with | _ i j =>
    rcases (bruhatLowerCoverGraph_adj _ _ _).mp (by simpa using he) with ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩
    exacts [lt_asymm h1 h2, lt_asymm h1 h2]
  refine ⟨card_bruhatLowerCovers_threeBlockPerm_eq_sq_div_four (by omega) (by omega) (Or.inl rfl),
    by rw [card_bruhatLowerCovers_eq_card_edgeFinset, h1]; decide,
    card_bruhatLowerCovers_threeBlockPerm_eq_sq_div_four (by omega) (by omega) (Or.inl rfl),
    by simpa using length_threeBlockPerm 6 3 1 (by omega) (by omega),
    leftDescentSet_blockSwapPerm (by omega) (by omega) (by omega),
    rightDescentSet_blockSwapPerm (by omega) (by omega) (by omega), ?_,
    leftDescentSet_blockSwapPerm (by omega) (by omega) (by omega),
    rightDescentSet_blockSwapPerm (by omega) (by omega) (by omega)⟩
  ext k; rw [blockSwapPerm_apply_val, threeBlockPerm_apply_val]; split_ifs <;> omega

end BigrassmannianBlockSwap

end Equiv.Perm
