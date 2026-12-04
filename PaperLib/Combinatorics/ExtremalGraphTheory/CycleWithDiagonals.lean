module

public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph

/-!
# Cycles with All Diagonals (Möbius Ladders)

This module defines the cycle of length $2\ell$ with all diagonals $C_{2\ell}^{\mathrm{dia}}$
(also known as the Möbius ladder $M_{2\ell}$) on `Fin (2 * l)` and develops its basic structural
theory:

1. `SimpleGraph.cycleWithDiagonals`, its decidable adjacency instance
   `SimpleGraph.instDecidableRelCycleWithDiagonalsAdj`, degenerate cases
   `SimpleGraph.cycleWithDiagonals_zero_eq_bot` and `SimpleGraph.cycleWithDiagonals_one_eq_bot`,
   definitional characterization `SimpleGraph.cycleWithDiagonals_def`, and adjacency lemma
   `SimpleGraph.cycleWithDiagonals_adj`.
2. Core structural properties for $\ell \ge 2$:
   - `SimpleGraph.cycleGraph_le_cycleWithDiagonals`: $C_{2\ell}$ is a spanning subgraph of
     $C_{2\ell}^{\mathrm{dia}}$.
   - `SimpleGraph.cycleWithDiagonals_two_eq_top`: $C_4^{\mathrm{dia}} = K_4$.
   - `SimpleGraph.cycleWithDiagonalsThreeIsoCompleteBipartiteThreeThree`: explicit graph
     isomorphism $C_6^{\mathrm{dia}} \cong K_{3, 3}$ with `@[simp]` evaluation formulas
     `SimpleGraph.cycleWithDiagonalsThreeIsoCompleteBipartiteThreeThree_apply` and
     `SimpleGraph.cycleWithDiagonalsThreeIsoCompleteBipartiteThreeThree_symm_apply`.
   - `SimpleGraph.cycleWithDiagonals_neighborFinset`,
     `SimpleGraph.degree_cycleWithDiagonals`,
     `SimpleGraph.isRegularOfDegree_cycleWithDiagonals`, and
     `SimpleGraph.card_edgeFinset_cycleWithDiagonals`: explicit neighborhood, $3$-regularity,
     and exact edge count $3\ell$.
   - `SimpleGraph.cycleGraph_four_isContained_cycleWithDiagonals`: $C_4 \sqsubseteq
     C_{2\ell}^{\mathrm{dia}}$.
   - `SimpleGraph.isBipartite_cycleWithDiagonals_iff`: $C_{2\ell}^{\mathrm{dia}}$ is bipartite
     if and only if $\ell$ is odd.
3. Concrete nontrivial witnesses on $C_4^{\mathrm{dia}}$, $C_6^{\mathrm{dia}}$, and
   $C_8^{\mathrm{dia}}$: `SimpleGraph.isBipartite_cycleWithDiagonals_three`,
   `SimpleGraph.not_isBipartite_cycleWithDiagonals_two`, and
   `SimpleGraph.not_isBipartite_cycleWithDiagonals_four`.

## Main declarations

- `SimpleGraph.cycleWithDiagonals`: the cycle of length $2\ell$ with all diagonals on `Fin (2 * l)`.
- `SimpleGraph.instDecidableRelCycleWithDiagonalsAdj`: decidable adjacency for `cycleWithDiagonals`.
- `SimpleGraph.cycleWithDiagonals_zero_eq_bot`, `SimpleGraph.cycleWithDiagonals_one_eq_bot`,
  `SimpleGraph.cycleWithDiagonals_def`, `SimpleGraph.cycleWithDiagonals_adj`: definitional and
  `@[simp]` adjacency API.
- `SimpleGraph.cycleGraph_le_cycleWithDiagonals`, `SimpleGraph.cycleWithDiagonals_two_eq_top`,
  `SimpleGraph.cycleWithDiagonalsThreeIsoCompleteBipartiteThreeThree`: spanning-cycle inclusion
  and small-order identifications ($K_4$ and $K_{3, 3}$).
- `SimpleGraph.cycleWithDiagonals_neighborFinset`, `SimpleGraph.degree_cycleWithDiagonals`,
  `SimpleGraph.isRegularOfDegree_cycleWithDiagonals`,
  `SimpleGraph.card_edgeFinset_cycleWithDiagonals`: exact neighborhood, $3$-regularity, and edge
  count $3\ell$.
- `SimpleGraph.cycleGraph_four_isContained_cycleWithDiagonals`: containment of $C_4$.
- `SimpleGraph.isBipartite_cycleWithDiagonals_iff`: bipartiteness iff $\ell$ is odd.
- `SimpleGraph.isBipartite_cycleWithDiagonals_three`,
  `SimpleGraph.not_isBipartite_cycleWithDiagonals_two`,
  `SimpleGraph.not_isBipartite_cycleWithDiagonals_four`: concrete nontrivial witnesses.
-/

@[expose] public section

namespace SimpleGraph

/-! ### Private `Fin (2 * l)` arithmetic helpers -/

private lemma fin_sub_val_eq_half_iff {l : ℕ} (hl : 1 ≤ l) (a b : Fin (2 * l)) :
    (a - b).val = l ↔ a.val + l = b.val ∨ b.val + l = a.val := by
  rcases le_or_gt b a with hba | hab
  · rw [Fin.sub_val_of_le hba]
    have hle : b.val ≤ a.val := hba
    omega
  · rw [Fin.coe_sub_iff_lt.mpr hab]
    have hlt : a.val < b.val := hab
    omega

private lemma fin_sub_val_eq_half_symm {l : ℕ} (hl : 1 ≤ l) {a b : Fin (2 * l)}
    (h : (a - b).val = l) : (b - a).val = l := by
  rw [fin_sub_val_eq_half_iff hl] at h ⊢
  exact h.symm

private lemma fin_sub_val_parity_ne {l : ℕ} (a b : Fin (2 * l)) (hodd : Odd (a - b).val) :
    a.val % 2 ≠ b.val % 2 := by
  obtain ⟨m, hm⟩ := hodd
  rcases le_or_gt b a with hba | hab
  · rw [Fin.sub_val_of_le hba] at hm
    have hle : b.val ≤ a.val := hba
    omega
  · rw [Fin.coe_sub_iff_lt.mpr hab] at hm
    have hlt : a.val < b.val := hab
    omega

/-! ### Definition and basic adjacency API -/

section Definition

/-- The cycle of length $2\ell$ with all diagonals $C_{2\ell}^{\mathrm{dia}}$ (also known as the
Möbius ladder $M_{2\ell}$) on `Fin (2 * l)`. For `l < 2`, this is the empty graph `⊥`; for
`l ≥ 2`, two vertices `a, b : Fin (2 * l)` are adjacent if and only if they differ by `±1` or `l`
modulo `2 * l`. -/
def cycleWithDiagonals : (l : ℕ) → SimpleGraph (Fin (2 * l))
  | 0 | 1 => ⊥
  | l + 2 =>
    { Adj a b := (a - b).val = 1 ∨ (b - a).val = 1 ∨ (a - b).val = l + 2
      symm.symm _ _ h := by
        rcases h with h | h | h
        · exact Or.inr (Or.inl h)
        · exact Or.inl h
        · exact Or.inr (Or.inr (fin_sub_val_eq_half_symm (by omega) h))
      loopless.irrefl a h := by
        have hzero : (a - a).val = 0 := by simp
        omega }

/-- Decidability of adjacency in `SimpleGraph.cycleWithDiagonals`. -/
instance instDecidableRelCycleWithDiagonalsAdj :
    (l : ℕ) → DecidableRel (cycleWithDiagonals l).Adj
  | 0 | 1 => fun _ _ ↦ inferInstanceAs (Decidable False)
  | _ + 2 => fun _ _ ↦ inferInstanceAs (Decidable (_ ∨ _ ∨ _))

/-- `cycleWithDiagonals 0` is the empty graph `⊥`. -/
@[simp]
theorem cycleWithDiagonals_zero_eq_bot : cycleWithDiagonals 0 = ⊥ := rfl

/-- `cycleWithDiagonals 1` is the empty graph `⊥`. -/
@[simp]
theorem cycleWithDiagonals_one_eq_bot : cycleWithDiagonals 1 = ⊥ := rfl

/-- Definitional adjacency characterization of `SimpleGraph.cycleWithDiagonals (l + 2)`. -/
theorem cycleWithDiagonals_def (l : ℕ) :
    (cycleWithDiagonals (l + 2)).Adj =
      fun a b : Fin (2 * (l + 2)) ↦
        (a - b).val = 1 ∨ (b - a).val = 1 ∨ (a - b).val = l + 2 := rfl

/-- Adjacency characterization of `SimpleGraph.cycleWithDiagonals l` for `2 ≤ l`. -/
@[simp, grind =]
theorem cycleWithDiagonals_adj {l : ℕ} (hl : 2 ≤ l) {a b : Fin (2 * l)} :
    (cycleWithDiagonals l).Adj a b ↔
      (a - b).val = 1 ∨ (b - a).val = 1 ∨ (a - b).val = l := by
  obtain ⟨k, rfl⟩ : ∃ k, l = k + 2 := ⟨l - 2, by omega⟩
  rfl

end Definition

/-! ### Structural properties -/

section Structure

/-- For `2 ≤ l`, the cycle graph $C_{2\ell}$ is a spanning subgraph of
$C_{2\ell}^{\mathrm{dia}}$. -/
theorem cycleGraph_le_cycleWithDiagonals {l : ℕ} (hl : 2 ≤ l) :
    cycleGraph (2 * l) ≤ cycleWithDiagonals l := by
  intro a b h
  rw [cycleGraph_adj'] at h
  rw [cycleWithDiagonals_adj hl]
  rcases h with h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)

/-- The $4$-cycle with all diagonals $C_4^{\mathrm{dia}}$ is the complete graph $K_4$. -/
theorem cycleWithDiagonals_two_eq_top : cycleWithDiagonals 2 = ⊤ := by
  ext a b
  simp only [top_adj, cycleWithDiagonals_adj (le_refl 2)]
  revert a b
  decide

/-- Explicit graph isomorphism $C_6^{\mathrm{dia}} \cong K_{3, 3}$ sending even vertices
`0, 2, 4` to `Sum.inl 0, 1, 2` and odd vertices `1, 3, 5` to `Sum.inr 0, 1, 2`. -/
def cycleWithDiagonalsThreeIsoCompleteBipartiteThreeThree :
    cycleWithDiagonals 3 ≃g completeBipartiteGraph (Fin 3) (Fin 3) where
  toFun v :=
    if v.val % 2 = 0 then Sum.inl ⟨v.val / 2, by omega⟩
    else Sum.inr ⟨v.val / 2, by omega⟩
  invFun := Sum.elim (fun i ↦ ⟨2 * i.val, by omega⟩) (fun j ↦ ⟨2 * j.val + 1, by omega⟩)
  left_inv := by decide
  right_inv := by decide
  map_rel_iff' := by
    intro a b
    simp only [Equiv.coe_fn_mk, completeBipartiteGraph_adj,
      cycleWithDiagonals_adj (show 2 ≤ 3 by omega)]
    revert a b
    decide

@[simp]
theorem cycleWithDiagonalsThreeIsoCompleteBipartiteThreeThree_apply (v : Fin (2 * 3)) :
    cycleWithDiagonalsThreeIsoCompleteBipartiteThreeThree v =
      if v.val % 2 = 0 then Sum.inl ⟨v.val / 2, by omega⟩
      else Sum.inr ⟨v.val / 2, by omega⟩ := rfl

@[simp]
theorem cycleWithDiagonalsThreeIsoCompleteBipartiteThreeThree_symm_apply (x : Fin 3 ⊕ Fin 3) :
    cycleWithDiagonalsThreeIsoCompleteBipartiteThreeThree.symm x =
      Sum.elim (fun i ↦ ⟨2 * i.val, by omega⟩)
        (fun j ↦ ⟨2 * j.val + 1, by omega⟩) x := rfl

/-- For `2 ≤ l`, the neighbor finset of a vertex `v` in $C_{2\ell}^{\mathrm{dia}}$ consists of
its two cycle neighbors `v - 1`, `v + 1` and its antipodal vertex `v + l` modulo `2 * l`. -/
theorem cycleWithDiagonals_neighborFinset {l : ℕ} (hl : 2 ≤ l) (v : Fin (2 * l)) :
    (cycleWithDiagonals l).neighborFinset v =
      {v - ⟨1, by omega⟩, v + ⟨1, by omega⟩, v + ⟨l, by omega⟩} := by
  have : NeZero (2 * l) := ⟨by omega⟩
  let one : Fin (2 * l) := ⟨1, by omega⟩
  let half : Fin (2 * l) := ⟨l, by omega⟩
  ext w
  simp only [mem_neighborFinset, cycleWithDiagonals_adj hl, Finset.mem_insert,
    Finset.mem_singleton]
  have h1 : (v - w).val = 1 ↔ w = v - one := by
    have hfin : (v - w).val = one.val ↔ v - w = one := Fin.ext_iff.symm
    rw [hfin, sub_eq_iff_eq_add', eq_sub_iff_add_eq', eq_comm, add_comm]
  have h2 : (w - v).val = 1 ↔ w = v + one := by
    have hfin : (w - v).val = one.val ↔ w - v = one := Fin.ext_iff.symm
    rw [hfin, sub_eq_iff_eq_add']
  have hhalf : half + half = 0 := by
    ext
    simp only [half, Fin.val_add, Fin.val_zero]
    rw [show l + l = 2 * l by omega, Nat.mod_self]
  have h3 : (v - w).val = l ↔ w = v + half := by
    have hfin : (v - w).val = half.val ↔ v - w = half := Fin.ext_iff.symm
    rw [hfin]
    constructor
    · intro h
      have hv : v = w + half := by rwa [sub_eq_iff_eq_add'] at h
      rw [hv, add_assoc, hhalf, add_zero]
    · intro h
      rw [h, sub_add_eq_sub_sub, sub_self, zero_sub]
      exact (eq_neg_of_add_eq_zero_left hhalf).symm
  rw [h1, h2, h3]

/-- For `2 ≤ l`, every vertex of $C_{2\ell}^{\mathrm{dia}}$ has degree $3$. -/
theorem degree_cycleWithDiagonals {l : ℕ} (hl : 2 ≤ l) (v : Fin (2 * l)) :
    (cycleWithDiagonals l).degree v = 3 := by
  have : NeZero (2 * l) := ⟨by omega⟩
  let one : Fin (2 * l) := ⟨1, by omega⟩
  let half : Fin (2 * l) := ⟨l, by omega⟩
  rw [← card_neighborFinset_eq_degree, cycleWithDiagonals_neighborFinset hl]
  have h12 : v - one ≠ v + one := by
    intro h
    have h0 : one + one = 0 := by
      have h' : v = v + (one + one) := by rw [← add_assoc, ← h, sub_add_cancel]
      exact add_left_cancel (h'.symm.trans (add_zero v).symm)
    have hval := congrArg Fin.val h0
    simp only [one, Fin.val_add, Fin.val_zero] at hval
    rw [Nat.mod_eq_of_lt (by omega)] at hval
    omega
  have h13 : v - one ≠ v + half := by
    intro h
    have h0 : half + one = 0 := by
      have h' : v = v + (half + one) := by rw [← add_assoc, ← h, sub_add_cancel]
      exact add_left_cancel (h'.symm.trans (add_zero v).symm)
    have hval := congrArg Fin.val h0
    simp only [one, half, Fin.val_add, Fin.val_zero] at hval
    rw [Nat.mod_eq_of_lt (by omega)] at hval
    omega
  have h23 : v + one ≠ v + half := by
    intro h
    have h' := congrArg Fin.val (add_left_cancel h)
    dsimp [one, half] at h'
    omega
  rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
  · simp [one, half, h23]
  · simp [one, half, h12, h13]

/-- For `2 ≤ l`, $C_{2\ell}^{\mathrm{dia}}$ is $3$-regular. -/
theorem isRegularOfDegree_cycleWithDiagonals {l : ℕ} (hl : 2 ≤ l) :
    (cycleWithDiagonals l).IsRegularOfDegree 3 :=
  fun v ↦ degree_cycleWithDiagonals hl v

/-- For `2 ≤ l`, $C_{2\ell}^{\mathrm{dia}}$ has exactly $3\ell$ edges. -/
theorem card_edgeFinset_cycleWithDiagonals {l : ℕ} (hl : 2 ≤ l) :
    (cycleWithDiagonals l).edgeFinset.card = 3 * l := by
  have h := (cycleWithDiagonals l).sum_degrees_eq_twice_card_edges
  simp only [degree_cycleWithDiagonals hl, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul] at h
  omega

/-- For `2 ≤ l`, $C_{2\ell}^{\mathrm{dia}}$ contains a copy of the $4$-cycle $C_4$ on the vertices
`0, 1, l + 1, l`. -/
theorem cycleGraph_four_isContained_cycleWithDiagonals {l : ℕ} (hl : 2 ≤ l) :
    cycleGraph 4 ⊑ cycleWithDiagonals l := by
  let f : Fin 4 → Fin (2 * l)
    | ⟨0, _⟩ => ⟨0, by omega⟩
    | ⟨1, _⟩ => ⟨1, by omega⟩
    | ⟨2, _⟩ => ⟨l + 1, by omega⟩
    | ⟨3, _⟩ => ⟨l, by omega⟩
  have h01 : (cycleWithDiagonals l).Adj ⟨0, by omega⟩ ⟨1, by omega⟩ := by
    rw [cycleWithDiagonals_adj hl]
    right; left
    rw [Fin.sub_val_of_le (Fin.mk_le_mk.mpr (by omega))]
    dsimp
  have h12 : (cycleWithDiagonals l).Adj ⟨1, by omega⟩ ⟨l + 1, by omega⟩ := by
    rw [cycleWithDiagonals_adj hl]
    right; right
    exact (fin_sub_val_eq_half_iff (by omega) _ _).mpr (Or.inl (by dsimp; omega))
  have h23 : (cycleWithDiagonals l).Adj ⟨l + 1, by omega⟩ ⟨l, by omega⟩ := by
    rw [cycleWithDiagonals_adj hl]
    left
    rw [Fin.sub_val_of_le (Fin.mk_le_mk.mpr (by omega))]
    dsimp; omega
  have h30 : (cycleWithDiagonals l).Adj ⟨l, by omega⟩ ⟨0, by omega⟩ := by
    rw [cycleWithDiagonals_adj hl]
    right; right
    exact (fin_sub_val_eq_half_iff (by omega) _ _).mpr (Or.inr (by dsimp; omega))
  refine ⟨⟨⟨f, ?_⟩, ?_⟩⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;> try exact absurd hij (by decide)
    · exact h01
    · exact h30.symm
    · exact h01.symm
    · exact h12
    · exact h12.symm
    · exact h23
    · exact h30
    · exact h23.symm
  · intro i j hij
    fin_cases i <;> fin_cases j <;>
      simp only [RelHom.coeFn_mk, f, Fin.ext_iff] at hij ⊢ <;> omega

/-- For `2 ≤ l`, $C_{2\ell}^{\mathrm{dia}}$ is bipartite if and only if $\ell$ is odd. -/
theorem isBipartite_cycleWithDiagonals_iff {l : ℕ} (hl : 2 ≤ l) :
    (cycleWithDiagonals l).IsBipartite ↔ Odd l := by
  constructor
  · intro hbip
    rw [← Nat.not_even_iff_odd]
    intro heven
    obtain ⟨c⟩ := hbip
    have hpar : ∀ k (hk : k ≤ l),
        c ⟨k, by omega⟩ = c ⟨0, by omega⟩ ↔ Even k := by
      intro k
      induction k with
      | zero => intro _; simp
      | succ k ih =>
        intro hk
        have hadj : (cycleWithDiagonals l).Adj ⟨k, by omega⟩ ⟨k + 1, by omega⟩ := by
          rw [cycleWithDiagonals_adj hl]
          right; left
          rw [Fin.sub_val_of_le (Fin.mk_le_mk.mpr (by omega))]
          dsimp; omega
        have hne : c ⟨k, by omega⟩ ≠ c ⟨k + 1, by omega⟩ := c.valid hadj
        have hfin2 : ∀ x y z : Fin 2, x ≠ y → (y = z ↔ x ≠ z) := by decide
        rw [hfin2 _ _ _ hne]
        simp only [ne_eq, ih (by omega), Nat.even_add_one]
    have heq : c ⟨l, by omega⟩ = c ⟨0, by omega⟩ := (hpar l le_rfl).mpr heven
    have hdiag : (cycleWithDiagonals l).Adj ⟨l, by omega⟩ ⟨0, by omega⟩ := by
      rw [cycleWithDiagonals_adj hl]
      right; right
      exact (fin_sub_val_eq_half_iff (by omega) _ _).mpr (Or.inr (by simp))
    exact c.valid hdiag heq
  · intro hodd
    refine ⟨Coloring.mk (fun v ↦ ⟨v.val % 2, Nat.mod_lt _ (by omega)⟩) ?_⟩
    intro a b hadj
    rw [cycleWithDiagonals_adj hl] at hadj
    intro heq
    have hmod : a.val % 2 = b.val % 2 := congrArg Fin.val heq
    rcases hadj with h | h | h
    · exact fin_sub_val_parity_ne a b (h ▸ ⟨0, rfl⟩) hmod
    · exact fin_sub_val_parity_ne b a (h ▸ ⟨0, rfl⟩) hmod.symm
    · exact fin_sub_val_parity_ne a b (by rwa [h]) hmod

end Structure

/-! ### Concrete nontrivial witnesses -/

section Witnesses

/-- $C_6^{\mathrm{dia}} \cong K_{3, 3}$ is bipartite. -/
theorem isBipartite_cycleWithDiagonals_three : (cycleWithDiagonals 3).IsBipartite :=
  (isBipartite_cycleWithDiagonals_iff (by omega)).mpr ⟨1, rfl⟩

/-- $C_4^{\mathrm{dia}} = K_4$ is not bipartite. -/
theorem not_isBipartite_cycleWithDiagonals_two : ¬ (cycleWithDiagonals 2).IsBipartite := by
  intro h
  obtain ⟨k, hk⟩ := (isBipartite_cycleWithDiagonals_iff (le_refl 2)).mp h
  omega

/-- $C_8^{\mathrm{dia}}$ is not bipartite. -/
theorem not_isBipartite_cycleWithDiagonals_four : ¬ (cycleWithDiagonals 4).IsBipartite := by
  intro h
  obtain ⟨k, hk⟩ := (isBipartite_cycleWithDiagonals_iff (by omega)).mp h
  omega

end Witnesses

end SimpleGraph
