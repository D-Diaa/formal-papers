module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Fintype.Basic

import TauCeti.Combinatorics.SimpleGraph.Acyclic

/-!
# Integer Matrix Rounding Modulo a Positive Divisor

This module develops the discrete integer matrix-rounding engine modulo a positive divisor `D ≥ 1`
underlying Baranyai's equitable hypergraph partition theorem, proved purely combinatorially via
alternating cycle shifts on bipartite graphs without real-valued linear programming or network-flow
integrality machinery:

1. **Divisibility cells (`Nat.InDivCell`)**: the closed interval
   `[D * (b / D), D * ((b + D - 1) / D)]` bracketing `b : ℕ` between consecutive multiples of
   `D ≥ 1`, together with reflexivity, pinning on multiples of `D`, ceiling-floor step on
   non-multiples, transitivity, and quotient bounds on `D`-divisible members.
2. **Symmetric divisible-marginals rounding (`Finset.exists_matrix_div_rounding_of_dvd_sum`)**:
   for any finite `I × J` nonnegative integer matrix `B` whose row sums and column sums are all
   divisible by `D ≥ 1`, there exists `B' : I → J → ℕ` with `D ∣ B' i j` and
   `Nat.InDivCell D (B i j) (B' i j)` entrywise and identical row and column sums.
3. **Row-exact quotient matrix rounding (`Finset.exists_quotient_matrix_rounding`)**:
   for any finite `I × J` nonnegative integer matrix `B` with `∑ j, B i j = D * ρ i` (`D ≥ 1`),
   appending a slack row on `Option I` yields `X : I → J → ℕ` with floor/ceiling entry bounds
   `B i j / D ≤ X i j ≤ (B i j + D - 1) / D`, exact row sums `∑ j, X i j = ρ i`, and floor/ceiling
   column-sum bounds `(∑ i, B i j) / D ≤ ∑ i, X i j ≤ (∑ i, B i j + D - 1) / D`.
4. **Concrete witnesses and sharpness**: nontrivial `2 × 3` symmetric and quotient rounding
   witnesses for `D = 3`, necessity of the `1 ≤ D` guard in `Nat.InDivCell.refl`, and necessity of
   row-sum divisibility on `Fin 2 → Fin 3 → ℕ`.

## Main declarations

- `Nat.InDivCell`, `Nat.inDivCell_def`, `Nat.inDivCell_iff`, `Nat.ceil_div_eq_of_dvd`,
  `Nat.InDivCell.refl`, `Nat.InDivCell.eq_of_dvd`, `Nat.InDivCell.bounds_of_not_dvd`,
  `Nat.InDivCell.trans`, `Nat.InDivCell.div_le_and_le_div`, `Nat.InDivCell.div_le_of_le_mul`,
  `Nat.not_inDivCell_zero_one`: `D`-divisibility cell predicate and structural calculus.
- `Finset.exists_matrix_div_rounding_of_dvd_sum`: symmetric rounding of matrices with `D`-divisible
  row and column sums via alternating cycles in the bipartite graph of non-divisible entries.
- `Finset.exists_quotient_matrix_rounding`: row-exact quotient rounding with floor/ceiling column
  marginals via a slack row on `Option I`.
- `Finset.exists_matrix_div_rounding_fin_two_three_witness`,
  `Finset.exists_quotient_matrix_rounding_fin_two_three_witness`,
  `Finset.exists_not_matrix_div_rounding_without_row_dvd`: concrete `2 × 3` rounding witnesses and
  row-sum divisibility sharpness counterexample.
-/

@[expose] public section

namespace Nat

/-! ### 1. Divisibility Cells Modulo a Positive Divisor -/

/-- The `D`-divisibility cell predicate: `x` lies in the closed integer interval
`[D * (b / D), D * ((b + D - 1) / D)]` between the floor and ceiling multiples of `D` bracketing
`b`. -/
def InDivCell (D b x : ℕ) : Prop :=
  D * (b / D) ≤ x ∧ x ≤ D * ((b + D - 1) / D)

lemma inDivCell_def (D b x : ℕ) :
    InDivCell D b x = (D * (b / D) ≤ x ∧ x ≤ D * ((b + D - 1) / D)) :=
  rfl

@[simp, grind =]
lemma inDivCell_iff (D b x : ℕ) :
    InDivCell D b x ↔ D * (b / D) ≤ x ∧ x ≤ D * ((b + D - 1) / D) :=
  Iff.rfl

/-- When `1 ≤ D` and `D ∣ b`, the integer ceiling quotient `(b + D - 1) / D` equals `b / D`. -/
theorem ceil_div_eq_of_dvd {D b : ℕ} (hD : 1 ≤ D) (hdvd : D ∣ b) :
    (b + D - 1) / D = b / D := by
  have hb : b = D * (b / D) := (Nat.mul_div_cancel' hdvd).symm
  have hrew : b + D - 1 = (D - 1) + D * (b / D) := by omega
  rw [hrew, Nat.add_mul_div_left _ _ hD, Nat.div_eq_of_lt (by omega), zero_add]

private lemma ceil_div_le_of_le_mul {D b M : ℕ} (hD : 1 ≤ D) (hb : b ≤ D * M) :
    (b + D - 1) / D ≤ M := by
  have hle : b + D - 1 ≤ (D - 1) + D * M := by omega
  calc
    (b + D - 1) / D ≤ ((D - 1) + D * M) / D := Nat.div_le_div_right hle
    _ = (D - 1) / D + M := Nat.add_mul_div_left _ _ hD
    _ = M := by rw [Nat.div_eq_of_lt (by omega), zero_add]

/-- Every natural number `b` lies in its own `D`-divisibility cell when `1 ≤ D`. -/
theorem InDivCell.refl {D : ℕ} (hD : 1 ≤ D) (b : ℕ) : InDivCell D b b := by
  refine ⟨Nat.mul_div_le b D, ?_⟩
  have hdiv := Nat.div_add_mod (b + D - 1) D
  have hmod := Nat.mod_lt (b + D - 1) hD
  omega

/-- Sharpness of the `1 ≤ D` guard in `Nat.InDivCell.refl`: at `D = 0`, `1` does not lie in
`Nat.InDivCell 0 1`. -/
theorem not_inDivCell_zero_one : ¬ InDivCell 0 1 1 := by
  simp

/-- When `D ∣ b` and `1 ≤ D`, the `D`-divisibility cell of `b` is the singleton `{b}`. -/
theorem InDivCell.eq_of_dvd {D b x : ℕ} (hD : 1 ≤ D) (hdvd : D ∣ b) (h : InDivCell D b x) :
    x = b := by
  rcases h with ⟨hlo, hhi⟩
  rw [ceil_div_eq_of_dvd hD hdvd] at hhi
  have hb : D * (b / D) = b := Nat.mul_div_cancel' hdvd
  omega

/-- When `1 ≤ D` and `¬ D ∣ b`, the integer ceiling quotient `(b + D - 1) / D` equals
`b / D + 1`. -/
theorem InDivCell.bounds_of_not_dvd {D b : ℕ} (hD : 1 ≤ D) (hndvd : ¬ D ∣ b) :
    (b + D - 1) / D = b / D + 1 := by
  have hmod_ne : b % D ≠ 0 := mt Nat.dvd_of_mod_eq_zero hndvd
  have hmod_lt : b % D < D := Nat.mod_lt b hD
  have hdiv := Nat.div_add_mod b D
  have hrew : b + D - 1 = (b % D - 1) + D * (b / D + 1) := by
    calc
      b + D - 1 = (D * (b / D) + b % D) + D - 1 := by rw [hdiv]
      _ = (b % D - 1) + (D * (b / D) + D) := by omega
      _ = (b % D - 1) + D * (b / D + 1) := by rw [Nat.mul_add_one]
  rw [hrew, Nat.add_mul_div_left _ _ hD, Nat.div_eq_of_lt (by omega), zero_add]

/-- Transitivity of `D`-divisibility cells: perturbing `a` to `b ∈ C_D(a)` contracts the
`D`-divisibility cell, so `c ∈ C_D(b)` implies `c ∈ C_D(a)`. -/
theorem InDivCell.trans {D a b c : ℕ} (hD : 1 ≤ D) (hab : InDivCell D a b)
    (hbc : InDivCell D b c) : InDivCell D a c := by
  refine ⟨?_, ?_⟩
  · have hq : a / D ≤ b / D := by
      calc
        a / D = (D * (a / D)) / D := (Nat.mul_div_right (a / D) hD).symm
        _ ≤ b / D := Nat.div_le_div_right hab.1
    exact (Nat.mul_le_mul_left D hq).trans hbc.1
  · exact hbc.2.trans (Nat.mul_le_mul_left D (ceil_div_le_of_le_mul hD hab.2))

/-- Dividing a `D`-divisible element `x` of `Nat.InDivCell D b` by `D ≥ 1` yields a quotient
bracketed between `b / D` and `(b + D - 1) / D`. -/
theorem InDivCell.div_le_and_le_div {D b x : ℕ} (hD : 1 ≤ D) (hx : D ∣ x)
    (h : InDivCell D b x) : b / D ≤ x / D ∧ x / D ≤ (b + D - 1) / D := by
  have hlo : D * (b / D) ≤ D * (x / D) := by simpa [Nat.mul_div_cancel' hx] using h.1
  have hhi : D * (x / D) ≤ D * ((b + D - 1) / D) := by simpa [Nat.mul_div_cancel' hx] using h.2
  exact ⟨Nat.le_of_mul_le_mul_left hlo hD, Nat.le_of_mul_le_mul_left hhi hD⟩

/-- If `b ≤ D * M` and `x` is a `D`-divisible element of `Nat.InDivCell D b` (`1 ≤ D`), then
`x / D ≤ M`. -/
theorem InDivCell.div_le_of_le_mul {D b x M : ℕ} (hD : 1 ≤ D) (hb : b ≤ D * M) (hx : D ∣ x)
    (h : InDivCell D b x) : x / D ≤ M :=
  (h.div_le_and_le_div hD hx).2.trans (ceil_div_le_of_le_mul hD hb)

end Nat

namespace Finset

/-! ### 2. Symmetric and Row-Exact Matrix Rounding Modulo `D` -/

section RoundingHelpers

private lemma eq_of_mem_of_nodup_map {α β : Type*} {f : α → β} {l : List α}
    (hn : (l.map f).Nodup) {x y : α} (hx : x ∈ l) (hy : y ∈ l) (hxy : f x = f y) : x = y := by
  induction l with
  | nil => simp at hx
  | cons a tl ih =>
    rw [List.map_cons, List.nodup_cons] at hn
    obtain rfl | hx' := List.mem_cons.mp hx
    · obtain rfl | hy' := List.mem_cons.mp hy
      · rfl
      · exact absurd (List.mem_map.mpr ⟨y, hy', hxy.symm⟩) hn.1
    · obtain rfl | hy' := List.mem_cons.mp hy
      · exact absurd (List.mem_map.mpr ⟨x, hx', hxy⟩) hn.1
      · exact ih hn.2 hx' hy'

private lemma countP_eq_card_toFinset_filter {α : Type*} [DecidableEq α] {l : List α}
    (hl : l.Nodup) (p : α → Bool) :
    l.countP p = #(l.toFinset.filter fun x ↦ p x = true) := by
  induction l with
  | nil => simp
  | cons a tl ih =>
    rw [List.nodup_cons] at hl
    rw [List.countP_cons, List.toFinset_cons, Finset.filter_insert]
    have hnot : a ∉ tl.toFinset.filter (fun x ↦ p x = true) := by
      simp [hl.1]
    split_ifs with hp
    · rw [Finset.card_insert_of_notMem hnot, ih hl.2]
    · exact ih hl.2

private lemma walk_darts_balance_aux {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {u w : V} (p : G.Walk u w) (v : V) :
    p.darts.countP (fun d ↦ decide (d.fst = v)) + (if w = v then 1 else 0) =
      p.darts.countP (fun d ↦ decide (d.snd = v)) + (if u = v then 1 else 0) := by
  induction p with
  | nil => simp
  | @cons a b c h q ih =>
    simp only [SimpleGraph.Walk.darts, List.countP_cons]
    have ih' := ih
    by_cases ha : a = v <;> by_cases hb : b = v <;> simp [ha, hb] at ih' ⊢ <;> omega

private lemma closed_walk_darts_balance {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {u : V} (p : G.Walk u u) (v : V) :
    p.darts.countP (fun d ↦ decide (d.fst = v)) =
      p.darts.countP (fun d ↦ decide (d.snd = v)) := by
  have h := walk_darts_balance_aux p v
  omega

private lemma exists_other_not_dvd_of_dvd_sum {α : Type*} [Fintype α]
    {D : ℕ} {f : α → ℕ} (hsum : D ∣ ∑ a, f a) {a₁ : α} (ha₁ : ¬ D ∣ f a₁) :
    ∃ a₂ ≠ a₁, ¬ D ∣ f a₂ := by
  classical
  by_contra! hall
  have herase : D ∣ ∑ a ∈ Finset.univ.erase a₁, f a :=
    Finset.dvd_sum fun a ha ↦ hall a (Finset.ne_of_mem_erase ha)
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a₁), Nat.dvd_add_left herase] at hsum
  exact ha₁ hsum

private def nonDivBipartiteGraph {I J : Type*} (D : ℕ) (B : I → J → ℕ) :
    SimpleGraph (I ⊕ J) where
  Adj
    | .inl i, .inr j => ¬ D ∣ B i j
    | .inr j, .inl i => ¬ D ∣ B i j
    | .inl _, .inl _ => False
    | .inr _, .inr _ => False
  symm.symm
    | .inl _, .inr _, h => h
    | .inr _, .inl _, h => h
    | .inl _, .inl _, h => h
    | .inr _, .inr _, h => h
  loopless := ⟨fun | .inl _ => id | .inr _ => id⟩

private lemma exists_balanced_cycle_sets {I J : Type*} [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J] {D : ℕ} {B : I → J → ℕ}
    (hrow : ∀ i, D ∣ ∑ j, B i j) (hcol : ∀ j, D ∣ ∑ i, B i j)
    (hne : ∃ i₀ j₀, ¬ D ∣ B i₀ j₀) :
    ∃ posSet negSet : Finset (I × J),
      Disjoint posSet negSet ∧
      (posSet ∪ negSet).Nonempty ∧
      (∀ p ∈ posSet, ¬ D ∣ B p.1 p.2) ∧
      (∀ p ∈ negSet, ¬ D ∣ B p.1 p.2) ∧
      (∀ i, #(Finset.univ.filter fun j ↦ (i, j) ∈ posSet) =
            #(Finset.univ.filter fun j ↦ (i, j) ∈ negSet)) ∧
      (∀ j, #(Finset.univ.filter fun i ↦ (i, j) ∈ posSet) =
            #(Finset.univ.filter fun i ↦ (i, j) ∈ negSet)) := by
  classical
  let G := nonDivBipartiteGraph D B
  let S : Set (I ⊕ J) := {v | ∃ w, G.Adj v w}
  obtain ⟨i₀, j₀, hij₀⟩ := hne
  have hS_nonempty : Nonempty S := ⟨⟨.inl i₀, ⟨.inr j₀, hij₀⟩⟩⟩
  let H := G.induce S
  have hdeg2 : ∀ u : S, 2 ≤ H.degree u := by
    rintro ⟨v, w₁, hw₁⟩
    rcases v with i | j
    · rcases w₁ with i' | j₁
      · cases hw₁
      · obtain ⟨j₂, hj₂_ne, hj₂⟩ := exists_other_not_dvd_of_dvd_sum (hrow i) hw₁
        let u₁ : S := ⟨.inr j₁, ⟨.inl i, hw₁⟩⟩
        let u₂ : S := ⟨.inr j₂, ⟨.inl i, hj₂⟩⟩
        have hm₁ : u₁ ∈ H.neighborFinset ⟨.inl i, ⟨.inr j₁, hw₁⟩⟩ := by
          rw [SimpleGraph.mem_neighborFinset]; exact hw₁
        have hm₂ : u₂ ∈ H.neighborFinset ⟨.inl i, ⟨.inr j₁, hw₁⟩⟩ := by
          rw [SimpleGraph.mem_neighborFinset]; exact hj₂
        have hne_u : u₁ ≠ u₂ := fun h ↦ hj₂_ne (Sum.inr.inj (congrArg Subtype.val h)).symm
        rw [← SimpleGraph.card_neighborFinset_eq_degree]
        exact Finset.one_lt_card.mpr ⟨u₁, hm₁, u₂, hm₂, hne_u⟩
    · rcases w₁ with i₁ | j'
      · obtain ⟨i₂, hi₂_ne, hi₂⟩ := exists_other_not_dvd_of_dvd_sum (hcol j) hw₁
        let u₁ : S := ⟨.inl i₁, ⟨.inr j, hw₁⟩⟩
        let u₂ : S := ⟨.inl i₂, ⟨.inr j, hi₂⟩⟩
        have hm₁ : u₁ ∈ H.neighborFinset ⟨.inr j, ⟨.inl i₁, hw₁⟩⟩ := by
          rw [SimpleGraph.mem_neighborFinset]; exact hw₁
        have hm₂ : u₂ ∈ H.neighborFinset ⟨.inr j, ⟨.inl i₁, hw₁⟩⟩ := by
          rw [SimpleGraph.mem_neighborFinset]; exact hi₂
        have hne_u : u₁ ≠ u₂ := fun h ↦ hi₂_ne (Sum.inl.inj (congrArg Subtype.val h)).symm
        rw [← SimpleGraph.card_neighborFinset_eq_degree]
        exact Finset.one_lt_card.mpr ⟨u₁, hm₁, u₂, hm₂, hne_u⟩
      · cases hw₁
  have hnot_acyc : ¬ H.IsAcyclic := fun hacyc ↦ by
    obtain ⟨u, hu⟩ := hacyc.exists_degree_le_one
    have := hdeg2 u
    omega
  obtain ⟨u₀, c₀, hc₀⟩ := SimpleGraph.not_isAcyclic_iff_exists_isCycle.mp hnot_acyc
  let c : G.Walk u₀.1 u₀.1 := c₀.map (SimpleGraph.Embedding.induce S).toHom
  have hc : c.IsCycle := hc₀.map Subtype.val_injective
  have hedg_nodup : (c.darts.map SimpleGraph.Dart.edge).Nodup := hc.isTrail.edges_nodup
  have hdarts_nodup : c.darts.Nodup := hedg_nodup.of_map SimpleGraph.Dart.edge
  let Dset : Finset G.Dart := c.darts.toFinset
  let posSet : Finset (I × J) :=
    Finset.univ.filter fun p ↦ ∃ h : G.Adj (.inl p.1) (.inr p.2), ⟨(.inl p.1, .inr p.2), h⟩ ∈ Dset
  let negSet : Finset (I × J) :=
    Finset.univ.filter fun p ↦ ∃ h : G.Adj (.inr p.2) (.inl p.1), ⟨(.inr p.2, .inl p.1), h⟩ ∈ Dset
  refine ⟨posSet, negSet, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Finset.disjoint_left]
    intro ⟨i, j⟩ hpos hneg
    simp only [posSet, negSet, Finset.mem_filter, Finset.mem_univ, true_and, Dset,
      List.mem_toFinset] at hpos hneg
    obtain ⟨h₁, hd₁⟩ := hpos
    obtain ⟨h₂, hd₂⟩ := hneg
    have heq := eq_of_mem_of_nodup_map hedg_nodup hd₁ hd₂ Sym2.eq_swap
    nomatch congrArg (fun d ↦ d.toProd.1) heq
  · have hdarts_ne : c.darts ≠ [] := mt SimpleGraph.Walk.darts_eq_nil.mp hc.not_nil
    obtain ⟨d, hd⟩ := List.exists_mem_of_ne_nil c.darts hdarts_ne
    rcases d with ⟨⟨u, w⟩, hadj⟩
    rcases u with i | j <;> rcases w with i' | j'
    · cases hadj
    · refine ⟨(i, j'), Finset.mem_union_left _ ?_⟩
      simp only [posSet, Finset.mem_filter, Finset.mem_univ, true_and, Dset, List.mem_toFinset]
      exact ⟨hadj, hd⟩
    · refine ⟨(i', j), Finset.mem_union_right _ ?_⟩
      simp only [negSet, Finset.mem_filter, Finset.mem_univ, true_and, Dset, List.mem_toFinset]
      exact ⟨hadj, hd⟩
    · cases hadj
  · intro ⟨i, j⟩ hp
    simp only [posSet, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    exact hp.choose
  · intro ⟨i, j⟩ hn
    simp only [negSet, Finset.mem_filter, Finset.mem_univ, true_and] at hn
    exact hn.choose
  · intro i
    have hbal := closed_walk_darts_balance c (.inl i)
    rw [countP_eq_card_toFinset_filter hdarts_nodup,
        countP_eq_card_toFinset_filter hdarts_nodup] at hbal
    have hL : #(Finset.univ.filter fun j ↦ (i, j) ∈ posSet) =
        #(Dset.filter fun d ↦ decide (d.fst = .inl i) = true) := by
      refine Finset.card_bij (fun j hj ↦ ?_) ?_ ?_ ?_
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, posSet] at hj
        exact ⟨(.inl i, .inr j), hj.choose⟩
      · intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, posSet] at hj
        simp [hj.choose_spec]
      · intro j₁ _ j₂ _ heq
        exact Sum.inr.inj (congrArg (fun d ↦ d.toProd.2) heq)
      · rintro ⟨⟨u, w⟩, hadj⟩ hd
        simp only [Finset.mem_filter, decide_eq_true_eq] at hd
        rcases hd with ⟨hd_mem, rfl⟩
        rcases w with i' | j
        · cases hadj
        · refine ⟨j, ?_, rfl⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, posSet]
          exact ⟨hadj, hd_mem⟩
    have hR : #(Finset.univ.filter fun j ↦ (i, j) ∈ negSet) =
        #(Dset.filter fun d ↦ decide (d.snd = .inl i) = true) := by
      refine Finset.card_bij (fun j hj ↦ ?_) ?_ ?_ ?_
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, negSet] at hj
        exact ⟨(.inr j, .inl i), hj.choose⟩
      · intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, negSet] at hj
        simp [hj.choose_spec]
      · intro j₁ _ j₂ _ heq
        exact Sum.inr.inj (congrArg (fun d ↦ d.toProd.1) heq)
      · rintro ⟨⟨u, w⟩, hadj⟩ hd
        simp only [Finset.mem_filter, decide_eq_true_eq] at hd
        rcases hd with ⟨hd_mem, rfl⟩
        rcases u with i' | j
        · cases hadj
        · refine ⟨j, ?_, rfl⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, negSet]
          exact ⟨hadj, hd_mem⟩
    rw [hL, hR, hbal]
  · intro j
    have hbal := closed_walk_darts_balance c (.inr j)
    rw [countP_eq_card_toFinset_filter hdarts_nodup,
        countP_eq_card_toFinset_filter hdarts_nodup] at hbal
    have hL : #(Finset.univ.filter fun i ↦ (i, j) ∈ posSet) =
        #(Dset.filter fun d ↦ decide (d.snd = .inr j) = true) := by
      refine Finset.card_bij (fun i hi ↦ ?_) ?_ ?_ ?_
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, posSet] at hi
        exact ⟨(.inl i, .inr j), hi.choose⟩
      · intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, posSet] at hi
        simp [hi.choose_spec]
      · intro i₁ _ i₂ _ heq
        exact Sum.inl.inj (congrArg (fun d ↦ d.toProd.1) heq)
      · rintro ⟨⟨u, w⟩, hadj⟩ hd
        simp only [Finset.mem_filter, decide_eq_true_eq] at hd
        rcases hd with ⟨hd_mem, rfl⟩
        rcases u with i | j'
        · refine ⟨i, ?_, rfl⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, posSet]
          exact ⟨hadj, hd_mem⟩
        · cases hadj
    have hR : #(Finset.univ.filter fun i ↦ (i, j) ∈ negSet) =
        #(Dset.filter fun d ↦ decide (d.fst = .inr j) = true) := by
      refine Finset.card_bij (fun i hi ↦ ?_) ?_ ?_ ?_
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, negSet] at hi
        exact ⟨(.inr j, .inl i), hi.choose⟩
      · intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, negSet] at hi
        simp [hi.choose_spec]
      · intro i₁ _ i₂ _ heq
        exact Sum.inl.inj (congrArg (fun d ↦ d.toProd.2) heq)
      · rintro ⟨⟨u, w⟩, hadj⟩ hd
        simp only [Finset.mem_filter, decide_eq_true_eq] at hd
        rcases hd with ⟨hd_mem, rfl⟩
        rcases w with i | j'
        · refine ⟨i, ?_, rfl⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, negSet]
          exact ⟨hadj, hd_mem⟩
        · cases hadj
    rw [hL, hR, hbal.symm]

private lemma sum_shift_eq_of_card_eq {α : Type*} [Fintype α] [DecidableEq α]
    (f : α → ℕ) (P N : Finset α) (δ : ℕ) (hdisj : Disjoint P N)
    (hle : ∀ a ∈ N, δ ≤ f a) (hcard : #P = #N) :
    (∑ a, if a ∈ P then f a + δ else if a ∈ N then f a - δ else f a) = ∑ a, f a := by
  let g : α → ℕ := fun a ↦ if a ∈ P then f a + δ else if a ∈ N then f a - δ else f a
  have hpt : ∀ a : α, g a + (if a ∈ N then δ else 0) = f a + (if a ∈ P then δ else 0) := by
    intro a
    by_cases hp : a ∈ P
    · have hn : a ∉ N := Finset.disjoint_left.mp hdisj hp
      simp [g, hp, hn]
    · by_cases hn : a ∈ N
      · have hδ := hle a hn
        simp only [g, hp, hn, ↓reduceIte, add_zero]
        omega
      · simp [g, hp, hn]
  have hsum := Finset.sum_congr rfl fun a (_ : a ∈ Finset.univ) ↦ hpt a
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at hsum
  have hN : (∑ a : α, if a ∈ N then δ else 0) = #N * δ := by simp
  have hP : (∑ a : α, if a ∈ P then δ else 0) = #P * δ := by simp
  rw [hN, hP, hcard] at hsum
  exact Nat.add_right_cancel hsum

end RoundingHelpers

/-- **Symmetric divisible-marginals matrix rounding.** Let `B : I → J → ℕ` be a finite nonnegative
integer matrix whose row sums and column sums are all divisible by `D ≥ 1`. Then there exists a
nonnegative integer matrix `B' : I → J → ℕ` whose entries are all divisible by `D`, lie in the
`D`-divisibility cells `Nat.InDivCell D (B i j)` of the corresponding entries of `B`, and have the
exact same row sums and column sums as `B`. -/
theorem exists_matrix_div_rounding_of_dvd_sum {I J : Type*} [Fintype I] [Fintype J] {D : ℕ}
    (hD : 1 ≤ D) (B : I → J → ℕ) (hrow : ∀ i, D ∣ ∑ j, B i j) (hcol : ∀ j, D ∣ ∑ i, B i j) :
    ∃ B' : I → J → ℕ,
      (∀ i j, D ∣ B' i j ∧ Nat.InDivCell D (B i j) (B' i j)) ∧
      (∀ i, ∑ j, B' i j = ∑ j, B i j) ∧
      (∀ j, ∑ i, B' i j = ∑ i, B i j) := by
  classical
  suffices ∀ n : ℕ, ∀ B : I → J → ℕ,
      #(Finset.univ.filter fun p : I × J ↦ ¬ D ∣ B p.1 p.2) = n →
      (∀ i, D ∣ ∑ j, B i j) → (∀ j, D ∣ ∑ i, B i j) →
      ∃ B' : I → J → ℕ,
        (∀ i j, D ∣ B' i j ∧ Nat.InDivCell D (B i j) (B' i j)) ∧
        (∀ i, ∑ j, B' i j = ∑ j, B i j) ∧
        (∀ j, ∑ i, B' i j = ∑ i, B i j) from
    this _ B rfl hrow hcol
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro B hn hrowB hcolB
    by_cases hne : ∃ i₀ j₀, ¬ D ∣ B i₀ j₀
    · obtain ⟨posSet, negSet, hdisj, hUne, hpos_ndvd, hneg_ndvd, hrow_bal, hcol_bal⟩ :=
        exists_balanced_cycle_sets hrowB hcolB hne
      let slack : I × J → ℕ := fun p ↦
        if p ∈ posSet then D - B p.1 p.2 % D else B p.1 p.2 % D
      let U := posSet ∪ negSet
      let δ := (U.image slack).min' (hUne.image slack)
      have hδ_le_pos : ∀ p ∈ posSet, δ ≤ D - B p.1 p.2 % D := by
        intro p hp
        have hmem : slack p ∈ U.image slack :=
          Finset.mem_image_of_mem slack (Finset.mem_union_left _ hp)
        simpa [slack, hp] using Finset.min'_le _ _ hmem
      have hδ_le_neg : ∀ p ∈ negSet, δ ≤ B p.1 p.2 % D := by
        intro p hn_mem
        have hp_not : p ∉ posSet := Finset.disjoint_right.mp hdisj hn_mem
        have hmem : slack p ∈ U.image slack :=
          Finset.mem_image_of_mem slack (Finset.mem_union_right _ hn_mem)
        simpa [slack, hp_not] using Finset.min'_le _ _ hmem
      let B₁ : I → J → ℕ := fun i j ↦
        if (i, j) ∈ posSet then B i j + δ else if (i, j) ∈ negSet then B i j - δ else B i j
      have hcell₁ : ∀ i j, Nat.InDivCell D (B i j) (B₁ i j) := by
        intro i j
        by_cases hp : (i, j) ∈ posSet
        · have hndvd : ¬ D ∣ B i j := hpos_ndvd (i, j) hp
          have hceil := Nat.InDivCell.bounds_of_not_dvd hD hndvd
          have hdiv := Nat.div_add_mod (B i j) D
          have hmod_lt := Nat.mod_lt (B i j) hD
          have hδle : δ ≤ D - B i j % D := hδ_le_pos (i, j) hp
          have hB₁_eq : B₁ i j = B i j + δ := by simp [B₁, hp]
          rw [Nat.inDivCell_iff, hB₁_eq, hceil, Nat.mul_add_one]
          omega
        · by_cases hn_mem : (i, j) ∈ negSet
          · have hdiv := Nat.div_add_mod (B i j) D
            have hδle : δ ≤ B i j % D := hδ_le_neg (i, j) hn_mem
            have hrefl := (Nat.InDivCell.refl hD (B i j)).2
            have hB₁_eq : B₁ i j = B i j - δ := by simp [B₁, hp, hn_mem]
            rw [Nat.inDivCell_iff, hB₁_eq]
            omega
          · simpa [B₁, hp, hn_mem] using Nat.InDivCell.refl hD (B i j)
      have hrow₁ : ∀ i, ∑ j, B₁ i j = ∑ j, B i j := by
        intro i
        let Pi := Finset.univ.filter fun j ↦ (i, j) ∈ posSet
        let Ni := Finset.univ.filter fun j ↦ (i, j) ∈ negSet
        have hdisj_i : Disjoint Pi Ni := by
          rw [Finset.disjoint_left]
          intro j hjP hjN
          simp only [Pi, Ni, Finset.mem_filter, Finset.mem_univ, true_and] at hjP hjN
          exact Finset.disjoint_left.mp hdisj hjP hjN
        have hle_i : ∀ j ∈ Ni, δ ≤ B i j := by
          intro j hjN
          simp only [Ni, Finset.mem_filter, Finset.mem_univ, true_and] at hjN
          exact (hδ_le_neg (i, j) hjN).trans (Nat.mod_le (B i j) D)
        have hsum_eq := sum_shift_eq_of_card_eq (B i) Pi Ni δ hdisj_i hle_i (hrow_bal i)
        simpa [B₁, Pi, Ni] using hsum_eq
      have hcol₁ : ∀ j, ∑ i, B₁ i j = ∑ i, B i j := by
        intro j
        let Pj := Finset.univ.filter fun i ↦ (i, j) ∈ posSet
        let Nj := Finset.univ.filter fun i ↦ (i, j) ∈ negSet
        have hdisj_j : Disjoint Pj Nj := by
          rw [Finset.disjoint_left]
          intro i hiP hiN
          simp only [Pj, Nj, Finset.mem_filter, Finset.mem_univ, true_and] at hiP hiN
          exact Finset.disjoint_left.mp hdisj hiP hiN
        have hle_j : ∀ i ∈ Nj, δ ≤ B i j := by
          intro i hiN
          simp only [Nj, Finset.mem_filter, Finset.mem_univ, true_and] at hiN
          exact (hδ_le_neg (i, j) hiN).trans (Nat.mod_le (B i j) D)
        have hsum_eq := sum_shift_eq_of_card_eq (fun i ↦ B i j) Pj Nj δ hdisj_j hle_j (hcol_bal j)
        simpa [B₁, Pj, Nj] using hsum_eq
      have hlt : #(Finset.univ.filter fun p : I × J ↦ ¬ D ∣ B₁ p.1 p.2) < n := by
        rw [← hn]
        refine Finset.card_lt_card ⟨?_, ?_⟩
        · intro p hp
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
          intro hdvd
          have hp_not : p ∉ posSet := fun h ↦ hpos_ndvd p h hdvd
          have hn_not : p ∉ negSet := fun h ↦ hneg_ndvd p h hdvd
          exact hp (by simpa [B₁, hp_not, hn_not] using hdvd)
        · obtain ⟨p₀, hp₀_mem, hp₀_eq⟩ :=
            Finset.mem_image.mp (Finset.min'_mem (U.image slack) (hUne.image slack))
          intro hsub
          have hp₀_ndvd : ¬ D ∣ B p₀.1 p₀.2 := by
            rcases Finset.mem_union.mp hp₀_mem with hp | hn_mem
            · exact hpos_ndvd p₀ hp
            · exact hneg_ndvd p₀ hn_mem
          have hp₀_in : p₀ ∈ Finset.univ.filter (fun p : I × J ↦ ¬ D ∣ B₁ p.1 p.2) :=
            hsub (by simp [hp₀_ndvd])
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp₀_in
          apply hp₀_in
          by_cases hp : p₀ ∈ posSet
          · have hδ_val : δ = D - B p₀.1 p₀.2 % D := by simpa [slack, hp] using hp₀_eq.symm
            have hdiv := Nat.div_add_mod (B p₀.1 p₀.2) D
            have hmod_lt := Nat.mod_lt (B p₀.1 p₀.2) hD
            have hval : B₁ p₀.1 p₀.2 = D * (B p₀.1 p₀.2 / D + 1) := by
              simp only [B₁, hp, ↓reduceIte, hδ_val, Nat.mul_add_one]
              omega
            exact ⟨B p₀.1 p₀.2 / D + 1, hval⟩
          · have hn_mem : p₀ ∈ negSet := by
              rcases Finset.mem_union.mp hp₀_mem with h | h
              · exact absurd h hp
              · exact h
            have hδ_val : δ = B p₀.1 p₀.2 % D := by simpa [slack, hp] using hp₀_eq.symm
            have hdiv := Nat.div_add_mod (B p₀.1 p₀.2) D
            have hval : B₁ p₀.1 p₀.2 = D * (B p₀.1 p₀.2 / D) := by
              simp only [B₁, hp, hn_mem, ↓reduceIte, hδ_val]
              omega
            exact ⟨B p₀.1 p₀.2 / D, hval⟩
      obtain ⟨B', hB'cell, hB'row, hB'col⟩ :=
        ih _ hlt B₁ rfl (fun i ↦ by rw [hrow₁ i]; exact hrowB i)
          (fun j ↦ by rw [hcol₁ j]; exact hcolB j)
      exact ⟨B', fun i j ↦ ⟨(hB'cell i j).1, (hcell₁ i j).trans hD (hB'cell i j).2⟩,
        fun i ↦ (hB'row i).trans (hrow₁ i), fun j ↦ (hB'col j).trans (hcol₁ j)⟩
    · push Not at hne
      exact ⟨B, fun i j ↦ ⟨hne i j, Nat.InDivCell.refl hD (B i j)⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- **Row-exact quotient matrix rounding.** Let `B : I → J → ℕ` be a finite nonnegative integer
matrix whose row sums satisfy `∑ j, B i j = D * ρ i` for a positive divisor `D ≥ 1`. Then there
exists a nonnegative integer matrix `X : I → J → ℕ` whose entries lie between the floor and
ceiling quotients `B i j / D` and `(B i j + D - 1) / D`, whose row sums equal `ρ i` exactly, and
whose column sums lie between the floor and ceiling quotients `(∑ i, B i j) / D` and
`(∑ i, B i j + D - 1) / D`. -/
theorem exists_quotient_matrix_rounding {I J : Type*} [Fintype I] [Fintype J] {D : ℕ}
    (hD : 1 ≤ D) (B : I → J → ℕ) (ρ : I → ℕ) (hrow : ∀ i, ∑ j, B i j = D * ρ i) :
    ∃ X : I → J → ℕ,
      (∀ i j, B i j / D ≤ X i j ∧ X i j ≤ (B i j + D - 1) / D) ∧
      (∀ i, ∑ j, X i j = ρ i) ∧
      (∀ j, (∑ i, B i j) / D ≤ ∑ i, X i j ∧ ∑ i, X i j ≤ (∑ i, B i j + D - 1) / D) := by
  let C : J → ℕ := fun j ↦ ∑ i, B i j
  let s : J → ℕ := fun j ↦ D * ((C j + D - 1) / D) - C j
  let Bhat : Option I → J → ℕ
    | some i, j => B i j
    | none, j => s j
  have hC_le : ∀ j, C j ≤ D * ((C j + D - 1) / D) := fun j ↦ (Nat.InDivCell.refl hD (C j)).2
  have hcol_eq : ∀ j, ∑ x : Option I, Bhat x j = D * ((C j + D - 1) / D) := by
    intro j
    rw [Fintype.sum_option]
    dsimp only [Bhat, s, C]
    exact Nat.sub_add_cancel (hC_le j)
  have hrow_Bhat : ∀ x : Option I, D ∣ ∑ j, Bhat x j := by
    rintro (_ | i)
    · have htot : (∑ j, s j) + D * (∑ i, ρ i) = D * (∑ j, (C j + D - 1) / D) := by
        calc
          (∑ j, s j) + D * (∑ i, ρ i)
              = (∑ j, s j) + ∑ i, D * ρ i := by rw [Finset.mul_sum]
          _ = (∑ j, s j) + ∑ i, ∑ j, B i j := by simp_rw [hrow]
          _ = (∑ j, s j) + ∑ j, C j := by rw [Finset.sum_comm]
          _ = ∑ j, (s j + C j) := (Finset.sum_add_distrib).symm
          _ = ∑ j, D * ((C j + D - 1) / D) :=
            Finset.sum_congr rfl fun j _ ↦ Nat.sub_add_cancel (hC_le j)
          _ = D * (∑ j, (C j + D - 1) / D) := (Finset.mul_sum _ _ _).symm
      exact (Nat.dvd_add_left ⟨∑ i, ρ i, rfl⟩).mp ⟨∑ j, (C j + D - 1) / D, htot⟩
    · exact ⟨ρ i, hrow i⟩
  obtain ⟨Bhat', hcell, hrow_eq, hcol_Bhat'⟩ :=
    exists_matrix_div_rounding_of_dvd_sum hD Bhat hrow_Bhat fun j ↦ ⟨_, hcol_eq j⟩
  let X : I → J → ℕ := fun i j ↦ Bhat' (some i) j / D
  let y : J → ℕ := fun j ↦ Bhat' none j / D
  refine ⟨X, ?_, ?_, ?_⟩
  · intro i j
    exact (hcell (some i) j).2.div_le_and_le_div hD (hcell (some i) j).1
  · intro i
    have hmul : D * (∑ j, X i j) = D * ρ i := by
      calc
        D * (∑ j, X i j) = ∑ j, D * (Bhat' (some i) j / D) := Finset.mul_sum _ _ _
        _ = ∑ j, Bhat' (some i) j :=
          Finset.sum_congr rfl fun j _ ↦ Nat.mul_div_cancel' (hcell (some i) j).1
        _ = ∑ j, B i j := hrow_eq (some i)
        _ = D * ρ i := hrow i
    exact Nat.eq_of_mul_eq_mul_left hD hmul
  · intro j
    have hsum_col : y j + ∑ i, X i j = (C j + D - 1) / D := by
      have hmul : D * (y j + ∑ i, X i j) = D * ((C j + D - 1) / D) := by
        calc
          D * (y j + ∑ i, X i j) = D * y j + ∑ i, D * X i j := by
            rw [Nat.mul_add, Finset.mul_sum]
          _ = Bhat' none j + ∑ i, Bhat' (some i) j := by
            rw [Nat.mul_div_cancel' (hcell none j).1]
            congr 1
            exact Finset.sum_congr rfl fun i _ ↦ Nat.mul_div_cancel' (hcell (some i) j).1
          _ = ∑ x : Option I, Bhat' x j := (Fintype.sum_option fun x ↦ Bhat' x j).symm
          _ = ∑ x : Option I, Bhat x j := hcol_Bhat' j
          _ = D * ((C j + D - 1) / D) := hcol_eq j
      exact Nat.eq_of_mul_eq_mul_left hD hmul
    change C j / D ≤ ∑ i, X i j ∧ ∑ i, X i j ≤ (C j + D - 1) / D
    refine ⟨?_, by omega⟩
    by_cases hdvdC : D ∣ C j
    · have hceilC : D * ((C j + D - 1) / D) = C j :=
        Nat.InDivCell.eq_of_dvd hD hdvdC ⟨Nat.mul_le_mul_left D
          (Nat.div_le_div_right (by omega)), le_rfl⟩
      have hs0 : s j = 0 := by simp [s, hceilC]
      have hy0 : y j = 0 := by
        have h0 : Bhat' none j = 0 :=
          Nat.InDivCell.eq_of_dvd hD (dvd_zero D) (hs0 ▸ (hcell none j).2)
        simp [y, h0]
      have hq : C j / D ≤ (C j + D - 1) / D := Nat.div_le_div_right (by omega)
      omega
    · have hceilC := Nat.InDivCell.bounds_of_not_dvd hD hdvdC
      have hs_le : s j ≤ D * 1 := by
        have hlo := Nat.mul_div_le (C j) D
        dsimp only [s]
        rw [hceilC, Nat.mul_add_one]
        omega
      have hy_le : y j ≤ 1 :=
        (hcell none j).2.div_le_of_le_mul hD hs_le (hcell none j).1
      omega

/-! ### 3. Concrete `2 × 3` Witnesses and Row-Sum Divisibility Sharpness -/

/-- Concrete positive witness on `Fin 2 → Fin 3 → ℕ` (`D = 3`): there exists a `2 × 3` matrix `B`
with non-divisible entries whose row sums `(6, 3)` and column sums `(3, 3, 3)` are all divisible
by `3`, and which admits an integral `3`-divisible rounding `B'` preserving all row and column
sums. -/
theorem exists_matrix_div_rounding_fin_two_three_witness :
    ∃ B B' : Fin 2 → Fin 3 → ℕ,
      (∃ i j, ¬ 3 ∣ B i j) ∧
      (∀ i, 3 ∣ ∑ j, B i j) ∧
      (∀ j, 3 ∣ ∑ i, B i j) ∧
      (∀ i j, 3 ∣ B' i j ∧ Nat.InDivCell 3 (B i j) (B' i j)) ∧
      (∀ i, ∑ j, B' i j = ∑ j, B i j) ∧
      (∀ j, ∑ i, B' i j = ∑ i, B i j) := by
  let B : Fin 2 → Fin 3 → ℕ
    | 0, 0 => 1 | 0, 1 => 2 | 0, 2 => 3
    | 1, 0 => 2 | 1, 1 => 1 | 1, 2 => 0
  have hrow : ∀ i, 3 ∣ ∑ j, B i j := by decide
  have hcol : ∀ j, 3 ∣ ∑ i, B i j := by decide
  obtain ⟨B', hcell, hr, hc⟩ :=
    exists_matrix_div_rounding_of_dvd_sum (by decide : 1 ≤ 3) B hrow hcol
  exact ⟨B, B', ⟨0, 0, by decide⟩, hrow, hcol, hcell, hr, hc⟩

/-- Concrete positive witness for `exists_quotient_matrix_rounding` on `Fin 2 → Fin 3 → ℕ`
(`D = 3`): there exists a `2 × 3` matrix `B` with non-divisible entries AND column sums `(2, 3, 4)`
not all divisible by `3`, whose row sums equal `3 * ρ i`, and which admits a quotient rounding `X`
with exact row sums `ρ` and floor/ceiling column sums. -/
theorem exists_quotient_matrix_rounding_fin_two_three_witness :
    ∃ (B X : Fin 2 → Fin 3 → ℕ) (ρ : Fin 2 → ℕ),
      (∃ i j, ¬ 3 ∣ B i j) ∧
      (∃ j, ¬ 3 ∣ ∑ i, B i j) ∧
      (∀ i, ∑ j, B i j = 3 * ρ i) ∧
      (∀ i j, B i j / 3 ≤ X i j ∧ X i j ≤ (B i j + 2) / 3) ∧
      (∀ i, ∑ j, X i j = ρ i) ∧
      (∀ j, (∑ i, B i j) / 3 ≤ ∑ i, X i j ∧ ∑ i, X i j ≤ (∑ i, B i j + 2) / 3) := by
  let B : Fin 2 → Fin 3 → ℕ
    | 0, 0 => 1 | 0, 1 => 2 | 0, 2 => 3
    | 1, 0 => 1 | 1, 1 => 1 | 1, 2 => 1
  let ρ : Fin 2 → ℕ | 0 => 2 | 1 => 1
  have hrow : ∀ i, ∑ j, B i j = 3 * ρ i := by decide
  obtain ⟨X, hcell, hr, hc⟩ := exists_quotient_matrix_rounding (by decide : 1 ≤ 3) B ρ hrow
  exact ⟨B, X, ρ, ⟨0, 0, by decide⟩, ⟨0, by decide⟩, hrow, hcell, hr, hc⟩

/-- **Sharpness of row-sum divisibility** in `exists_matrix_div_rounding_of_dvd_sum` on
`Fin 2 → Fin 3 → ℕ` (`D = 2`): there exists a `2 × 3` matrix `B` whose column sums `(2, 0, 0)` are
all divisible by `2`, yet no `2`-divisible matrix `B'` preserves its row sums `(1, 1)`. -/
theorem exists_not_matrix_div_rounding_without_row_dvd :
    ∃ B : Fin 2 → Fin 3 → ℕ,
      (∀ j, 2 ∣ ∑ i, B i j) ∧
      ¬ ∃ B' : Fin 2 → Fin 3 → ℕ,
        (∀ i j, 2 ∣ B' i j) ∧ (∀ i, ∑ j, B' i j = ∑ j, B i j) := by
  let B : Fin 2 → Fin 3 → ℕ
    | _, 0 => 1
    | _, 1 => 0
    | _, 2 => 0
  refine ⟨B, by decide, ?_⟩
  rintro ⟨B', hdvd, hrow⟩
  have hsum_dvd : 2 ∣ ∑ j : Fin 3, B' 0 j := Finset.dvd_sum fun j _ ↦ hdvd 0 j
  have hsum_eq : ∑ j : Fin 3, B 0 j = 1 := by decide
  rw [hrow 0, hsum_eq] at hsum_dvd
  omega

end Finset
