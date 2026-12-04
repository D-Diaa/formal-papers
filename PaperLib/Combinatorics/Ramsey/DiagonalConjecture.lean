module

public import PaperLib.Combinatorics.Ramsey.DiagonalBounds

import Mathlib.Tactic.Ring

/-!
# Ramsey Diagonal Conjectures

This module develops the additive and multiplicative Ramsey diagonal conjectures for two-color
clique Ramsey numbers `SimpleGraph.cliqueRamsey`, their logical implications and structural
reductions, Chvátal's complete-multipartite lower bound, unconditional verification in small-order
regimes, and concrete separation witnesses, proved under standard Lean axioms:

1. **Open Ramsey diagonal conjecture predicates**: `SimpleGraph.RamseyDiagonalConjecture` (the
   classical additive Ramsey Diagonal Conjecture of Liang–Radziszowski–Xu),
   `SimpleGraph.MultRamseyDiagonalConjecture` (the multiplicative Ramsey Diagonal Conjecture of
   Araujo–Filipe–Miyazaki), and `SimpleGraph.WeakMultRamseyDiagonalConjecture` (the weak
   diagonal-target multiplicative conjecture), each equipped with `_def`, `..._iff`, and
   `.cliqueRamsey_le` elimination rules.
2. **Logical implications and structural equivalences**: the algebraic majorization
   `SimpleGraph.mul_le_of_add_le` showing `s₁ + t₁ ≤ s₂ + t₂ → s₁ * t₁ ≤ s₂ * t₂` for
   `s₁ ≤ s₂ ≤ t₂ ≤ t₁`, the implications
   `SimpleGraph.MultRamseyDiagonalConjecture.ramseyDiagonalConjecture` and
   `SimpleGraph.MultRamseyDiagonalConjecture.weakMultRamseyDiagonalConjecture`, Chvátal's
   complete-multipartite lower bound `SimpleGraph.mul_sub_one_lt_cliqueRamsey`, unconditional proofs
   of all three conjectures when the smaller parameter is at most `2`, and equivalences with the
   `3 ≤ s₁` regime and the Liang–Radziszowski–Xu single-step formulation
   `SimpleGraph.ramseyDiagonalConjecture_iff_step`.
3. **Counterexample to the converse arithmetic implication and small-value witnesses**: failure of
   `s₁ * t₁ ≤ s₂ * t₂ → s₁ + t₁ ≤ s₂ + t₂` under `s₁ ≤ s₂ ≤ t₂ ≤ t₁`
   (`SimpleGraph.not_forall_add_le_of_mul_le`, `SimpleGraph.exists_three_le_mul_le_and_add_gt`) and
   strict small-order Ramsey witnesses including `R(2, 4) = 4 < 6 = R(3, 3)` and
   `R(2, 6) = 6 < 9 = R(3, 4)` (`SimpleGraph.exists_nontrivial_diagonal_conjecture_witness`).

## Main declarations

- `SimpleGraph.RamseyDiagonalConjecture`, `SimpleGraph.ramseyDiagonalConjecture_def`,
  `SimpleGraph.ramseyDiagonalConjecture_iff`,
  `SimpleGraph.RamseyDiagonalConjecture.cliqueRamsey_le`: additive Ramsey Diagonal Conjecture.
- `SimpleGraph.MultRamseyDiagonalConjecture`, `SimpleGraph.multRamseyDiagonalConjecture_def`,
  `SimpleGraph.multRamseyDiagonalConjecture_iff`,
  `SimpleGraph.MultRamseyDiagonalConjecture.cliqueRamsey_le`: multiplicative Ramsey Diagonal
  Conjecture.
- `SimpleGraph.WeakMultRamseyDiagonalConjecture`,
  `SimpleGraph.weakMultRamseyDiagonalConjecture_def`,
  `SimpleGraph.weakMultRamseyDiagonalConjecture_iff`,
  `SimpleGraph.WeakMultRamseyDiagonalConjecture.cliqueRamsey_le`: weak multiplicative Ramsey
  Diagonal Conjecture bounding `R(s, t)` by `R(k, k)` whenever `s * t ≤ k ^ 2`.
- `SimpleGraph.mul_le_of_add_le`,
  `SimpleGraph.MultRamseyDiagonalConjecture.ramseyDiagonalConjecture`,
  `SimpleGraph.MultRamseyDiagonalConjecture.weakMultRamseyDiagonalConjecture`: algebraic
  majorization and logical implications from the multiplicative Ramsey Diagonal Conjecture to both
  the additive and weak multiplicative forms.
- `SimpleGraph.mul_sub_one_lt_cliqueRamsey`, `SimpleGraph.mul_sub_one_add_one_le_cliqueRamsey`,
  `SimpleGraph.cliqueRamsey_le_of_le_one`, `SimpleGraph.cliqueRamsey_le_of_le_two_of_mul_le`,
  `SimpleGraph.cliqueRamsey_le_of_le_two_of_add_le`,
  `SimpleGraph.cliqueRamsey_le_diag_of_min_le_two`: Chvátal's multipartite lower bound and
  unconditional diagonal-monotonicity bounds for small clique parameters.
- `SimpleGraph.ramseyDiagonalConjecture_iff_add_eq`,
  `SimpleGraph.ramseyDiagonalConjecture_iff_step`,
  `SimpleGraph.ramseyDiagonalConjecture_iff_three_le`,
  `SimpleGraph.multRamseyDiagonalConjecture_iff_three_le`,
  `SimpleGraph.weakMultRamseyDiagonalConjecture_iff_le`,
  `SimpleGraph.weakMultRamseyDiagonalConjecture_iff_three_le`: structural reductions and single-step
  characterizations of the three conjectures.
- `SimpleGraph.not_forall_add_le_of_mul_le`, `SimpleGraph.exists_three_le_mul_le_and_add_gt`,
  `SimpleGraph.cliqueRamsey_two_four_lt_cliqueRamsey_three_three`,
  `SimpleGraph.cliqueRamsey_two_four_le_cliqueRamsey_three_three`,
  `SimpleGraph.cliqueRamsey_two_five_lt_cliqueRamsey_three_four`,
  `SimpleGraph.cliqueRamsey_two_six_lt_cliqueRamsey_three_four`,
  `SimpleGraph.exists_nontrivial_diagonal_conjecture_witness`: converse-implication refutation and
  explicit small-value Ramsey witnesses.
-/

public section

namespace SimpleGraph

/-! ### 1. Open Ramsey Diagonal Conjecture Predicates -/

section Defs

/-- **Ramsey Diagonal Conjecture (RDC).** For all natural numbers `s₁ ≤ s₂ ≤ t₂ ≤ t₁` satisfying
`s₁ + t₁ ≤ s₂ + t₂`, the two-color clique Ramsey numbers satisfy
`cliqueRamsey s₁ t₁ ≤ cliqueRamsey s₂ t₂`.

References: M. Liang, S. Radziszowski, and X. Xu, *On a Diagonal Conjecture for classical Ramsey
numbers*, Discrete Applied Mathematics 267 (2019), 195–200; I. Araujo, R. Filipe, and R. Miyazaki,
*On the maximum ratio between chromatic number and clique number* (2025). -/
@[expose] def RamseyDiagonalConjecture : Prop :=
  ∀ ⦃s₁ s₂ t₂ t₁ : ℕ⦄,
    s₁ ≤ s₂ → s₂ ≤ t₂ → t₂ ≤ t₁ → s₁ + t₁ ≤ s₂ + t₂ →
      cliqueRamsey s₁ t₁ ≤ cliqueRamsey s₂ t₂

/-- Definitional equality unfolding `SimpleGraph.RamseyDiagonalConjecture`. -/
lemma ramseyDiagonalConjecture_def :
    RamseyDiagonalConjecture =
      ∀ ⦃s₁ s₂ t₂ t₁ : ℕ⦄,
        s₁ ≤ s₂ → s₂ ≤ t₂ → t₂ ≤ t₁ → s₁ + t₁ ≤ s₂ + t₂ →
          cliqueRamsey s₁ t₁ ≤ cliqueRamsey s₂ t₂ :=
  rfl

/-- Logical equivalence unfolding `SimpleGraph.RamseyDiagonalConjecture`. -/
theorem ramseyDiagonalConjecture_iff :
    RamseyDiagonalConjecture ↔
      ∀ ⦃s₁ s₂ t₂ t₁ : ℕ⦄,
        s₁ ≤ s₂ → s₂ ≤ t₂ → t₂ ≤ t₁ → s₁ + t₁ ≤ s₂ + t₂ →
          cliqueRamsey s₁ t₁ ≤ cliqueRamsey s₂ t₂ :=
  Iff.rfl

/-- Elimination rule for `SimpleGraph.RamseyDiagonalConjecture` on parameters `s₁ ≤ s₂ ≤ t₂ ≤ t₁`
satisfying `s₁ + t₁ ≤ s₂ + t₂`. -/
theorem RamseyDiagonalConjecture.cliqueRamsey_le (h : RamseyDiagonalConjecture)
    {s₁ s₂ t₂ t₁ : ℕ} (hs : s₁ ≤ s₂) (hst : s₂ ≤ t₂) (ht : t₂ ≤ t₁)
    (hadd : s₁ + t₁ ≤ s₂ + t₂) :
    cliqueRamsey s₁ t₁ ≤ cliqueRamsey s₂ t₂ :=
  h hs hst ht hadd

/-- **Multiplicative Ramsey Diagonal Conjecture.** For all natural numbers `s₁ ≤ s₂ ≤ t₂ ≤ t₁`
satisfying `s₁ * t₁ ≤ s₂ * t₂`, the two-color clique Ramsey numbers satisfy
`cliqueRamsey s₁ t₁ ≤ cliqueRamsey s₂ t₂`.

Reference: I. Araujo, R. Filipe, and R. Miyazaki, *On the maximum ratio between chromatic number
and clique number* (2025). -/
@[expose] def MultRamseyDiagonalConjecture : Prop :=
  ∀ ⦃s₁ s₂ t₂ t₁ : ℕ⦄,
    s₁ ≤ s₂ → s₂ ≤ t₂ → t₂ ≤ t₁ → s₁ * t₁ ≤ s₂ * t₂ →
      cliqueRamsey s₁ t₁ ≤ cliqueRamsey s₂ t₂

/-- Definitional equality unfolding `SimpleGraph.MultRamseyDiagonalConjecture`. -/
lemma multRamseyDiagonalConjecture_def :
    MultRamseyDiagonalConjecture =
      ∀ ⦃s₁ s₂ t₂ t₁ : ℕ⦄,
        s₁ ≤ s₂ → s₂ ≤ t₂ → t₂ ≤ t₁ → s₁ * t₁ ≤ s₂ * t₂ →
          cliqueRamsey s₁ t₁ ≤ cliqueRamsey s₂ t₂ :=
  rfl

/-- Logical equivalence unfolding `SimpleGraph.MultRamseyDiagonalConjecture`. -/
theorem multRamseyDiagonalConjecture_iff :
    MultRamseyDiagonalConjecture ↔
      ∀ ⦃s₁ s₂ t₂ t₁ : ℕ⦄,
        s₁ ≤ s₂ → s₂ ≤ t₂ → t₂ ≤ t₁ → s₁ * t₁ ≤ s₂ * t₂ →
          cliqueRamsey s₁ t₁ ≤ cliqueRamsey s₂ t₂ :=
  Iff.rfl

/-- Elimination rule for `SimpleGraph.MultRamseyDiagonalConjecture` on parameters
`s₁ ≤ s₂ ≤ t₂ ≤ t₁` satisfying `s₁ * t₁ ≤ s₂ * t₂`. -/
theorem MultRamseyDiagonalConjecture.cliqueRamsey_le (h : MultRamseyDiagonalConjecture)
    {s₁ s₂ t₂ t₁ : ℕ} (hs : s₁ ≤ s₂) (hst : s₂ ≤ t₂) (ht : t₂ ≤ t₁)
    (hmul : s₁ * t₁ ≤ s₂ * t₂) :
    cliqueRamsey s₁ t₁ ≤ cliqueRamsey s₂ t₂ :=
  h hs hst ht hmul

/-- **Weak Multiplicative Ramsey Diagonal Conjecture.** For all natural numbers `s`, `t`, and `k`
satisfying `s * t ≤ k ^ 2`, the off-diagonal clique Ramsey number is bounded above by the diagonal
clique Ramsey number: `cliqueRamsey s t ≤ cliqueRamsey k k`.

Reference: I. Araujo, R. Filipe, and R. Miyazaki, *On the maximum ratio between chromatic number
and clique number* (2025). -/
@[expose] def WeakMultRamseyDiagonalConjecture : Prop :=
  ∀ ⦃s t k : ℕ⦄, s * t ≤ k ^ 2 → cliqueRamsey s t ≤ cliqueRamsey k k

/-- Definitional equality unfolding `SimpleGraph.WeakMultRamseyDiagonalConjecture`. -/
lemma weakMultRamseyDiagonalConjecture_def :
    WeakMultRamseyDiagonalConjecture =
      ∀ ⦃s t k : ℕ⦄, s * t ≤ k ^ 2 → cliqueRamsey s t ≤ cliqueRamsey k k :=
  rfl

/-- Logical equivalence unfolding `SimpleGraph.WeakMultRamseyDiagonalConjecture`. -/
theorem weakMultRamseyDiagonalConjecture_iff :
    WeakMultRamseyDiagonalConjecture ↔
      ∀ ⦃s t k : ℕ⦄, s * t ≤ k ^ 2 → cliqueRamsey s t ≤ cliqueRamsey k k :=
  Iff.rfl

/-- Elimination rule for `SimpleGraph.WeakMultRamseyDiagonalConjecture` on parameters `s`, `t`, `k`
satisfying `s * t ≤ k ^ 2`. -/
theorem WeakMultRamseyDiagonalConjecture.cliqueRamsey_le
    (h : WeakMultRamseyDiagonalConjecture) {s t k : ℕ} (hmul : s * t ≤ k ^ 2) :
    cliqueRamsey s t ≤ cliqueRamsey k k :=
  h hmul

end Defs

/-! ### 2. Logical Implications, Multipartite Lower Bound, and Unconditional Regimes -/

section ImplicationsAndBounds

/-- **Additive-to-multiplicative majorization.** Whenever `s₁ ≤ s₂ ≤ t₂ ≤ t₁` and
`s₁ + t₁ ≤ s₂ + t₂` in `ℕ`, one has `s₁ * t₁ ≤ s₂ * t₂`. -/
theorem mul_le_of_add_le {s₁ s₂ t₂ t₁ : ℕ}
    (hs : s₁ ≤ s₂) (hst : s₂ ≤ t₂) (ht : t₂ ≤ t₁) (hadd : s₁ + t₁ ≤ s₂ + t₂) :
    s₁ * t₁ ≤ s₂ * t₂ := by
  have hd : t₁ - t₂ ≤ s₂ - s₁ := by omega
  calc s₁ * t₁ = s₁ * t₂ + s₁ * (t₁ - t₂) := by
        rw [← Nat.mul_add, Nat.add_sub_of_le ht]
    _ ≤ s₁ * t₂ + t₂ * (s₂ - s₁) :=
        Nat.add_le_add_left (Nat.mul_le_mul (hs.trans hst) hd) _
    _ = s₂ * t₂ := by
        rw [Nat.mul_comm t₂, ← Nat.add_mul, Nat.add_comm s₁, Nat.sub_add_cancel hs]

/-- **Implication from Multiplicative RDC to Additive RDC.** Because `s₁ + t₁ ≤ s₂ + t₂` implies
`s₁ * t₁ ≤ s₂ * t₂` for `s₁ ≤ s₂ ≤ t₂ ≤ t₁`, `MultRamseyDiagonalConjecture` implies
`RamseyDiagonalConjecture`. -/
theorem MultRamseyDiagonalConjecture.ramseyDiagonalConjecture
    (h : MultRamseyDiagonalConjecture) : RamseyDiagonalConjecture :=
  fun _ _ _ _ hs hst ht hadd ↦ h hs hst ht (mul_le_of_add_le hs hst ht hadd)

/-- Ordered-parameter characterization of `SimpleGraph.WeakMultRamseyDiagonalConjecture`: by
symmetry of `cliqueRamsey` and commutativity of multiplication, it suffices to verify the bound for
`s ≤ t`. -/
theorem weakMultRamseyDiagonalConjecture_iff_le :
    WeakMultRamseyDiagonalConjecture ↔
      ∀ ⦃s t k : ℕ⦄, s ≤ t → s * t ≤ k ^ 2 → cliqueRamsey s t ≤ cliqueRamsey k k :=
  ⟨fun h _ _ _ _ hmul ↦ h hmul, fun h s t k hmul ↦ by
    rcases le_total s t with hst | hts
    · exact h hst hmul
    · rw [cliqueRamsey_comm]
      exact h hts (Nat.mul_comm s t ▸ hmul)⟩

/-- **Implication from Multiplicative RDC to Weak Multiplicative RDC.** Specifying `s₂ = t₂ = k` in
the regime `s ≤ k ≤ t`, using monotonicity when `s ≤ t ≤ k`, and collapsing `s = t = k` when
`1 ≤ k ≤ s ≤ t` shows that `MultRamseyDiagonalConjecture` implies
`WeakMultRamseyDiagonalConjecture`. -/
theorem MultRamseyDiagonalConjecture.weakMultRamseyDiagonalConjecture
    (h : MultRamseyDiagonalConjecture) : WeakMultRamseyDiagonalConjecture := by
  rw [weakMultRamseyDiagonalConjecture_iff_le]
  intro s t k hst hmul
  have hmul' : s * t ≤ k * k := by simpa [sq] using hmul
  rcases le_total t k with htk | hkt
  · exact cliqueRamsey_mono (hst.trans htk) htk
  · rcases le_total s k with hsk | hks
    · exact h hsk le_rfl hkt hmul'
    · rcases eq_or_lt_of_le (Nat.zero_le k) with rfl | hk_pos
      · rcases Nat.mul_eq_zero.mp (Nat.le_zero.mp hmul') with rfl | rfl
        · simp
        · simp
      · have htk_eq : t = k := by
          by_contra hne
          have hlt : k < t := lt_of_le_of_ne hkt (Ne.symm hne)
          have h1 : k * k < k * t := Nat.mul_lt_mul_of_pos_left hlt hk_pos
          have h2 : k * t ≤ s * t := Nat.mul_le_mul_right t hks
          omega
        have hsk_eq : s = k := by omega
        rw [hsk_eq, htk_eq]

/-- **Chvátal's complete-multipartite lower bound for two-color clique Ramsey numbers.** For all
`1 ≤ s` and `1 ≤ t`, `(s - 1) * (t - 1) < cliqueRamsey s t`: partitioning `Fin ((s - 1) * (t - 1))`
into `s - 1` blocks of size `t - 1` and coloring edges within blocks by `1` and between distinct
blocks by `0` avoids both `0`-cliques of size `s` and `1`-cliques of size `t`. -/
theorem mul_sub_one_lt_cliqueRamsey {s t : ℕ} (hs : 1 ≤ s) (ht : 1 ≤ t) :
    (s - 1) * (t - 1) < cliqueRamsey s t := by
  rcases eq_or_lt_of_le ht with rfl | ht2
  · rw [Nat.sub_self, Nat.mul_zero, cliqueRamsey_one_right hs]
    exact Nat.zero_lt_one
  · have ht_pos : 0 < t - 1 := by omega
    set N := (s - 1) * (t - 1)
    let blk : Fin N → Fin (s - 1) := fun x ↦
      ⟨x.1 / (t - 1), Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact x.2)⟩
    let pos : Fin N → Fin (t - 1) := fun x ↦ ⟨x.1 % (t - 1), Nat.mod_lt x.1 ht_pos⟩
    let G : SimpleGraph (Fin N) :=
      { Adj := fun x y ↦ x ≠ y ∧ blk x = blk y
        symm := ⟨fun _ _ ⟨hne, heq⟩ ↦ ⟨hne.symm, heq.symm⟩⟩
        loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩ }
    rw [lt_cliqueRamsey_iff, isEdgeRamsey₂_iff]
    intro hR
    rcases hR G.toTopEdgeLabeling with h0 | h1
    · rw [G.toTopEdgeLabeling_labelGraph_compl] at h0
      obtain ⟨f⟩ := h0
      have hinj : Function.Injective (blk ∘ f) := fun i j hij ↦ by
        by_contra hne
        obtain ⟨hne_f, hnotG⟩ := (compl_adj G (f i) (f j)).mp (f.toHom.map_adj hne)
        exact hnotG ⟨hne_f, hij⟩
      have hcard := Fintype.card_le_of_injective (blk ∘ f) hinj
      simp only [Fintype.card_fin] at hcard
      omega
    · rw [G.toTopEdgeLabeling_labelGraph] at h1
      obtain ⟨g⟩ := h1
      let z₀ : Fin t := ⟨0, ht⟩
      have hblk : ∀ i : Fin t, blk (g i) = blk (g z₀) := fun i ↦ by
        by_cases hi : i = z₀
        · rw [hi]
        · exact (g.toHom.map_adj hi).2
      have hinj : Function.Injective (pos ∘ g) := fun i j hij ↦ by
        apply g.injective
        apply Fin.ext
        have hdiv : (g i).1 / (t - 1) = (g j).1 / (t - 1) :=
          congrArg Fin.val ((hblk i).trans (hblk j).symm)
        have hmod : (g i).1 % (t - 1) = (g j).1 % (t - 1) := congrArg Fin.val hij
        change (g i).1 = (g j).1
        rw [← Nat.div_add_mod (g i).1 (t - 1), ← Nat.div_add_mod (g j).1 (t - 1), hdiv, hmod]
      have hcard := Fintype.card_le_of_injective (pos ∘ g) hinj
      simp only [Fintype.card_fin] at hcard
      omega

/-- Non-strict form of Chvátal's multipartite lower bound: for `1 ≤ s` and `1 ≤ t`,
`(s - 1) * (t - 1) + 1 ≤ cliqueRamsey s t`. -/
theorem mul_sub_one_add_one_le_cliqueRamsey {s t : ℕ} (hs : 1 ≤ s) (ht : 1 ≤ t) :
    (s - 1) * (t - 1) + 1 ≤ cliqueRamsey s t :=
  Nat.succ_le_of_lt (mul_sub_one_lt_cliqueRamsey hs ht)

/-- Unconditional Ramsey comparison when `s₁ ≤ 1` and `s₁ ≤ s₂ ≤ t₂`: for every `t₁ : ℕ`,
`cliqueRamsey s₁ t₁ ≤ cliqueRamsey s₂ t₂`. -/
theorem cliqueRamsey_le_of_le_one {s₁ s₂ t₂ t₁ : ℕ}
    (hs₁ : s₁ ≤ 1) (hs : s₁ ≤ s₂) (hst : s₂ ≤ t₂) :
    cliqueRamsey s₁ t₁ ≤ cliqueRamsey s₂ t₂ := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hs₁ with rfl | rfl
  · simp
  · rcases eq_or_lt_of_le (Nat.zero_le t₁) with rfl | ht₁
    · simp
    · calc cliqueRamsey 1 t₁ = 1 := cliqueRamsey_one_left ht₁
        _ = cliqueRamsey 1 1 := (cliqueRamsey_one_left le_rfl).symm
        _ ≤ cliqueRamsey s₂ t₂ := cliqueRamsey_mono hs (hs.trans hst)

/-- **Unconditional Multiplicative RDC for `s₁ ≤ 2`.** Whenever `s₁ ≤ 2`, `s₁ ≤ s₂ ≤ t₂ ≤ t₁`, and
`s₁ * t₁ ≤ s₂ * t₂`, one has `cliqueRamsey s₁ t₁ ≤ cliqueRamsey s₂ t₂`. -/
theorem cliqueRamsey_le_of_le_two_of_mul_le {s₁ s₂ t₂ t₁ : ℕ}
    (hs₁ : s₁ ≤ 2) (hs : s₁ ≤ s₂) (hst : s₂ ≤ t₂) (ht : t₂ ≤ t₁) (hmul : s₁ * t₁ ≤ s₂ * t₂) :
    cliqueRamsey s₁ t₁ ≤ cliqueRamsey s₂ t₂ := by
  by_cases hs₁1 : s₁ ≤ 1
  · exact cliqueRamsey_le_of_le_one hs₁1 hs hst
  · have hs₁2 : s₁ = 2 := by omega
    subst hs₁2
    have ht₁_pos : 1 ≤ t₁ := by omega
    rw [cliqueRamsey_two_left ht₁_pos]
    by_cases hs₂2 : s₂ = 2
    · subst hs₂2
      have ht_eq : t₁ = t₂ := by omega
      rw [ht_eq, cliqueRamsey_two_left (by omega)]
    · have hs₂3 : 3 ≤ s₂ := by omega
      have ht₂3 : 3 ≤ t₂ := hs₂3.trans hst
      obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le hs₂3
      obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le ht₂3
      have hchv := mul_sub_one_add_one_le_cliqueRamsey (s := 3 + a) (t := 3 + b)
        (by omega) (by omega)
      have hsub_a : 3 + a - 1 = 2 + a := by omega
      have hsub_b : 3 + b - 1 = 2 + b := by omega
      rw [hsub_a, hsub_b] at hchv
      have halg : 2 * ((2 + a) * (2 + b) + 1) =
          (3 + a) * (3 + b) + (a * b + a + b + 1) := by ring
      omega

/-- **Unconditional Additive RDC for `s₁ ≤ 2`.** Whenever `s₁ ≤ 2`, `s₁ ≤ s₂ ≤ t₂ ≤ t₁`, and
`s₁ + t₁ ≤ s₂ + t₂`, one has `cliqueRamsey s₁ t₁ ≤ cliqueRamsey s₂ t₂`. -/
theorem cliqueRamsey_le_of_le_two_of_add_le {s₁ s₂ t₂ t₁ : ℕ}
    (hs₁ : s₁ ≤ 2) (hs : s₁ ≤ s₂) (hst : s₂ ≤ t₂) (ht : t₂ ≤ t₁) (hadd : s₁ + t₁ ≤ s₂ + t₂) :
    cliqueRamsey s₁ t₁ ≤ cliqueRamsey s₂ t₂ :=
  cliqueRamsey_le_of_le_two_of_mul_le hs₁ hs hst ht (mul_le_of_add_le hs hst ht hadd)

private lemma cliqueRamsey_le_diag_of_le_two_left {s t k : ℕ}
    (hs : s ≤ 2) (hmul : s * t ≤ k ^ 2) :
    cliqueRamsey s t ≤ cliqueRamsey k k := by
  by_cases hs1 : s ≤ 1
  · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hs1 with rfl | rfl
    · simp
    · rcases eq_or_lt_of_le (Nat.zero_le t) with rfl | ht_pos
      · simp
      · have hk1 : 1 ≤ k := by
          by_contra hk0
          have hk0' : k = 0 := by omega
          subst hk0'
          omega
        calc cliqueRamsey 1 t = 1 := cliqueRamsey_one_left ht_pos
          _ = cliqueRamsey 1 1 := (cliqueRamsey_one_left le_rfl).symm
          _ ≤ cliqueRamsey k k := cliqueRamsey_mono hk1 hk1
  · have hs2 : s = 2 := by omega
    subst hs2
    rcases eq_or_lt_of_le (Nat.zero_le t) with rfl | ht1
    · simp
    · by_cases ht2 : t ≤ 2
      · rcases eq_or_lt_of_le (Nat.succ_le_of_lt ht1) with rfl | ht_gt1
        · have hk1 : 1 ≤ k := by
            by_contra hk0
            have hk0' : k = 0 := by omega
            subst hk0'
            omega
          calc cliqueRamsey 2 1 = 1 := cliqueRamsey_one_right (by decide)
            _ = cliqueRamsey 1 1 := (cliqueRamsey_one_left le_rfl).symm
            _ ≤ cliqueRamsey k k := cliqueRamsey_mono hk1 hk1
        · have ht_val : t = 2 := by omega
          subst ht_val
          have hk2 : 2 ≤ k := by
            rcases k with _ | _ | k <;> omega
          exact cliqueRamsey_mono hk2 hk2
      · have ht3 : 3 ≤ t := by omega
        have hk3 : 3 ≤ k := by
          rcases k with _ | _ | _ | k <;> omega
        obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hk3
        rw [cliqueRamsey_two_left (by omega)]
        have hchv := mul_sub_one_add_one_le_cliqueRamsey (s := 3 + c) (t := 3 + c)
          (by omega) (by omega)
        have hsub_c : 3 + c - 1 = 2 + c := by omega
        rw [hsub_c] at hchv
        have halg : 2 * ((2 + c) * (2 + c) + 1) =
            (3 + c) ^ 2 + (c ^ 2 + 2 * c + 1) := by ring
        omega

/-- **Unconditional Weak Multiplicative RDC for `min s t ≤ 2`.** Whenever `min s t ≤ 2` and
`s * t ≤ k ^ 2`, one has `cliqueRamsey s t ≤ cliqueRamsey k k`. -/
theorem cliqueRamsey_le_diag_of_min_le_two {s t k : ℕ}
    (hmin : min s t ≤ 2) (hmul : s * t ≤ k ^ 2) :
    cliqueRamsey s t ≤ cliqueRamsey k k := by
  rcases min_le_iff.mp hmin with hs | ht
  · exact cliqueRamsey_le_diag_of_le_two_left hs hmul
  · rw [cliqueRamsey_comm]
    exact cliqueRamsey_le_diag_of_le_two_left ht (Nat.mul_comm s t ▸ hmul)

/-- Constant-sum characterization of `SimpleGraph.RamseyDiagonalConjecture`: by monotonicity in the
right argument, `s₁ + t₁ ≤ s₂ + t₂` may be restricted to exact sum equality `s₁ + t₁ = s₂ + t₂`. -/
theorem ramseyDiagonalConjecture_iff_add_eq :
    RamseyDiagonalConjecture ↔
      ∀ ⦃s₁ s₂ t₂ t₁ : ℕ⦄,
        s₁ ≤ s₂ → s₂ ≤ t₂ → t₂ ≤ t₁ → s₁ + t₁ = s₂ + t₂ →
          cliqueRamsey s₁ t₁ ≤ cliqueRamsey s₂ t₂ := by
  refine ⟨fun h _ _ _ _ hs hst ht heq ↦ h hs hst ht heq.le,
    fun heq s₁ s₂ t₂ t₁ hs hst ht hadd ↦ ?_⟩
  calc cliqueRamsey s₁ t₁
      ≤ cliqueRamsey s₁ (s₂ + t₂ - s₁) := cliqueRamsey_mono le_rfl (by omega)
    _ ≤ cliqueRamsey s₂ t₂ := heq hs hst (by omega) (by omega)

/-- **Liang–Radziszowski–Xu single-step characterization of `RamseyDiagonalConjecture`.**
`SimpleGraph.RamseyDiagonalConjecture` holds for all natural numbers if and only if
`cliqueRamsey (s - 1) (t + 1) ≤ cliqueRamsey s t` for all integers `3 ≤ s ≤ t`. -/
theorem ramseyDiagonalConjecture_iff_step :
    RamseyDiagonalConjecture ↔
      ∀ ⦃s t : ℕ⦄, 3 ≤ s → s ≤ t → cliqueRamsey (s - 1) (t + 1) ≤ cliqueRamsey s t := by
  rw [ramseyDiagonalConjecture_iff_add_eq]
  refine ⟨fun h s t hs hst ↦ h (by omega) hst (by omega) (by omega),
    fun hstep s₁ s₂ t₂ t₁ hs hst ht heq ↦ ?_⟩
  by_cases hs₁2 : s₁ ≤ 2
  · exact cliqueRamsey_le_of_le_two_of_add_le hs₁2 hs hst ht heq.le
  · have hs₁3 : 3 ≤ s₁ := by omega
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hs
    have ht₁_eq : t₁ = t₂ + d := by omega
    subst ht₁_eq
    clear hs ht heq
    induction d generalizing t₂ with
    | zero => simp
    | succ d ih =>
      have hcomm : t₂ + (d + 1) = (t₂ + 1) + d := by omega
      have hsub : s₁ + (d + 1) - 1 = s₁ + d := by omega
      calc cliqueRamsey s₁ (t₂ + (d + 1))
          = cliqueRamsey s₁ ((t₂ + 1) + d) := by rw [hcomm]
        _ ≤ cliqueRamsey (s₁ + d) (t₂ + 1) := ih (t₂ + 1) (by omega)
        _ = cliqueRamsey (s₁ + (d + 1) - 1) (t₂ + 1) := by rw [hsub]
        _ ≤ cliqueRamsey (s₁ + (d + 1)) t₂ := hstep (by omega) hst

/-- Non-degenerate parameter reduction of `SimpleGraph.RamseyDiagonalConjecture` to `3 ≤ s₁`. -/
theorem ramseyDiagonalConjecture_iff_three_le :
    RamseyDiagonalConjecture ↔
      ∀ ⦃s₁ s₂ t₂ t₁ : ℕ⦄,
        3 ≤ s₁ → s₁ ≤ s₂ → s₂ ≤ t₂ → t₂ ≤ t₁ → s₁ + t₁ ≤ s₂ + t₂ →
          cliqueRamsey s₁ t₁ ≤ cliqueRamsey s₂ t₂ :=
  ⟨fun h _ _ _ _ _ hs hst ht hadd ↦ h hs hst ht hadd,
   fun h s₁ s₂ t₂ t₁ hs hst ht hadd ↦ by
    by_cases hs₁2 : s₁ ≤ 2
    · exact cliqueRamsey_le_of_le_two_of_add_le hs₁2 hs hst ht hadd
    · exact h (by omega) hs hst ht hadd⟩

/-- Non-degenerate parameter reduction of `SimpleGraph.MultRamseyDiagonalConjecture` to `3 ≤ s₁`. -/
theorem multRamseyDiagonalConjecture_iff_three_le :
    MultRamseyDiagonalConjecture ↔
      ∀ ⦃s₁ s₂ t₂ t₁ : ℕ⦄,
        3 ≤ s₁ → s₁ ≤ s₂ → s₂ ≤ t₂ → t₂ ≤ t₁ → s₁ * t₁ ≤ s₂ * t₂ →
          cliqueRamsey s₁ t₁ ≤ cliqueRamsey s₂ t₂ :=
  ⟨fun h _ _ _ _ _ hs hst ht hmul ↦ h hs hst ht hmul,
   fun h s₁ s₂ t₂ t₁ hs hst ht hmul ↦ by
    by_cases hs₁2 : s₁ ≤ 2
    · exact cliqueRamsey_le_of_le_two_of_mul_le hs₁2 hs hst ht hmul
    · exact h (by omega) hs hst ht hmul⟩

/-- Non-degenerate ordered-parameter reduction of `SimpleGraph.WeakMultRamseyDiagonalConjecture` to
`3 ≤ s ≤ t`. -/
theorem weakMultRamseyDiagonalConjecture_iff_three_le :
    WeakMultRamseyDiagonalConjecture ↔
      ∀ ⦃s t k : ℕ⦄, 3 ≤ s → s ≤ t → s * t ≤ k ^ 2 → cliqueRamsey s t ≤ cliqueRamsey k k := by
  rw [weakMultRamseyDiagonalConjecture_iff_le]
  exact ⟨fun h _ _ _ _ hst hmul ↦ h hst hmul, fun h s t k hst hmul ↦ by
    by_cases hs2 : s ≤ 2
    · exact cliqueRamsey_le_diag_of_min_le_two (min_le_of_left_le hs2) hmul
    · exact h (by omega) hst hmul⟩

end ImplicationsAndBounds

/-! ### 3. Converse Arithmetic Counterexamples and Small-Value Ramsey Witnesses -/

section Witnesses

/-- **Non-degenerate witness separating multiplicative and additive majorization.** The quadruple
`(s₁, s₂, t₂, t₁) = (3, 5, 5, 8)` satisfies `3 ≤ s₁ ≤ s₂ ≤ t₂ ≤ t₁` and
`s₁ * t₁ = 24 ≤ 25 = s₂ * t₂`, whereas `s₂ + t₂ = 10 < 11 = s₁ + t₁`. -/
theorem exists_three_le_mul_le_and_add_gt :
    ∃ s₁ s₂ t₂ t₁ : ℕ,
      3 ≤ s₁ ∧ s₁ ≤ s₂ ∧ s₂ ≤ t₂ ∧ t₂ ≤ t₁ ∧ s₁ * t₁ ≤ s₂ * t₂ ∧ s₂ + t₂ < s₁ + t₁ :=
  ⟨3, 5, 5, 8, by decide⟩

/-- **Failure of the converse arithmetic implication.** Under `s₁ ≤ s₂ ≤ t₂ ≤ t₁`, the product bound
`s₁ * t₁ ≤ s₂ * t₂` does not in general imply the sum bound `s₁ + t₁ ≤ s₂ + t₂`; hence the
deduction `MultRamseyDiagonalConjecture → RamseyDiagonalConjecture` proceeds via the reverse
implication `SimpleGraph.mul_le_of_add_le`. -/
theorem not_forall_add_le_of_mul_le :
    ¬ ∀ ⦃s₁ s₂ t₂ t₁ : ℕ⦄,
      s₁ ≤ s₂ → s₂ ≤ t₂ → t₂ ≤ t₁ → s₁ * t₁ ≤ s₂ * t₂ → s₁ + t₁ ≤ s₂ + t₂ := by
  intro h
  obtain ⟨s₁, s₂, t₂, t₁, _, hs, hst, ht, hmul, hlt⟩ := exists_three_le_mul_le_and_add_gt
  exact Nat.not_le_of_gt hlt (h hs hst ht hmul)

/-- Strict off-diagonal vs diagonal comparison `R(2, 4) = 4 < 6 = R(3, 3)`, witnessing all three
Ramsey diagonal conjectures at `(s₁, s₂, t₂, t₁) = (2, 3, 3, 4)` (`2 + 4 = 3 + 3` and
`2 * 4 < 3 ^ 2`). -/
theorem cliqueRamsey_two_four_lt_cliqueRamsey_three_three :
    cliqueRamsey 2 4 < cliqueRamsey 3 3 := by
  rw [cliqueRamsey_two_left (by decide), cliqueRamsey_three_three]
  decide

/-- Non-strict comparison `R(2, 4) ≤ R(3, 3)` (`4 ≤ 6`). -/
theorem cliqueRamsey_two_four_le_cliqueRamsey_three_three :
    cliqueRamsey 2 4 ≤ cliqueRamsey 3 3 :=
  cliqueRamsey_two_four_lt_cliqueRamsey_three_three.le

/-- Strict constant-sum off-diagonal comparison `R(2, 5) = 5 < 9 = R(3, 4)` at
`(s₁, s₂, t₂, t₁) = (2, 3, 4, 5)` (`2 + 5 = 3 + 4` and `2 * 5 < 3 * 4`). -/
theorem cliqueRamsey_two_five_lt_cliqueRamsey_three_four :
    cliqueRamsey 2 5 < cliqueRamsey 3 4 := by
  rw [cliqueRamsey_two_left (by decide), cliqueRamsey_three_four]
  decide

/-- Strict constant-product off-diagonal comparison `R(2, 6) = 6 < 9 = R(3, 4)` at
`(s₁, s₂, t₂, t₁) = (2, 3, 4, 6)`, where `2 * 6 = 12 = 3 * 4` lies in the multiplicative locus
while `3 + 4 = 7 < 8 = 2 + 6` lies strictly outside the additive locus. -/
theorem cliqueRamsey_two_six_lt_cliqueRamsey_three_four :
    cliqueRamsey 2 6 < cliqueRamsey 3 4 := by
  rw [cliqueRamsey_two_left (by decide), cliqueRamsey_three_four]
  decide

/-- Combined concrete witness package for the Ramsey diagonal conjectures:
1. `(2, 3, 3, 4)` satisfies both `2 + 4 ≤ 3 + 3` and `2 * 4 ≤ 3 ^ 2` with strict Ramsey inequality
   `cliqueRamsey 2 4 = 4 < 6 = cliqueRamsey 3 3`;
2. `(2, 3, 4, 6)` satisfies `2 ≤ 3 ≤ 4 ≤ 6` and `2 * 6 ≤ 3 * 4` while violating `2 + 6 ≤ 3 + 4`,
   yet still satisfies strict Ramsey inequality `cliqueRamsey 2 6 = 6 < 9 = cliqueRamsey 3 4`. -/
theorem exists_nontrivial_diagonal_conjecture_witness :
    (cliqueRamsey 2 4 = 4 ∧ cliqueRamsey 3 3 = 6 ∧ cliqueRamsey 2 4 < cliqueRamsey 3 3) ∧
      (2 * 6 ≤ 3 * 4 ∧ 3 + 4 < 2 + 6 ∧
        cliqueRamsey 2 6 = 6 ∧ cliqueRamsey 3 4 = 9 ∧ cliqueRamsey 2 6 < cliqueRamsey 3 4) :=
  ⟨⟨cliqueRamsey_two_left (by decide), cliqueRamsey_three_three,
    cliqueRamsey_two_four_lt_cliqueRamsey_three_three⟩,
   ⟨by decide, by decide, cliqueRamsey_two_left (by decide), cliqueRamsey_three_four,
    cliqueRamsey_two_six_lt_cliqueRamsey_three_four⟩⟩

end Witnesses

end SimpleGraph
