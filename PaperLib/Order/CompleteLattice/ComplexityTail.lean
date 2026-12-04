/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Order.CompleteLattice.GroundedRank
public import Mathlib.Order.Prod.Lex.Basic

/-!
# Lexicographic Complexity Pairs and Upper Complexity Tails

This module introduces lexicographic complexity pairs $L_{r, c}(x) := (r(x), c(x))$ in
$\beta \times_{\mathrm{lex}} \gamma$ (`Order.lexRank`) and upper complexity tails
$T_{r, c}(n, i) := \{x \in \alpha \mid (n, i) \le_{\mathrm{lex}} (r(x), c(x))\}$
(`Order.complexityTail`) associated with primary and secondary valuation maps $r : \alpha \to \beta$
and $c : \alpha \to \gamma$. It establishes threshold antitonicity, bottom and top-bottom fiber
evaluations, rule-preservation theorems across lexicographically non-decreasing transitions, binary
maximum rules, extended-natural $+1$ rank shifts in $\mathbb{N}_\infty$, stratified
`Order.groundedRank` transitions, sub-threshold membership invariance under closure operators and
idempotent poset monads on `Set α`, and concrete separating witnesses on $\mathbb{N}$ and
$\mathbb{N} \oplus \mathrm{Bool}$. All results are proved unconditionally under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

- `Order.lexRank`: the lexicographic complexity pair `toLex (r x, c x) : β ×ₗ γ`.
- `Order.complexityTail`: the upper lexicographic complexity tail
  `{x : α | toLex (n, i) ≤ lexRank r c x}`.

## Main results

- `Order.toLex_le_lexRank_iff`, `Order.lexRank_lt_toLex_iff`, `Order.lexRank_le_lexRank_iff`,
  `Order.lexRank_lt_lexRank_iff`: lexicographic order characterizations of `Order.lexRank`.
- `Order.mem_complexityTail_iff`, `Order.complexityTail_anti`,
  `Order.le_rank_of_mem_complexityTail`, `Order.notMem_complexityTail_iff`,
  `Order.complexityTail_bot_bot`, `Order.complexityTail_top_bot`, `Order.complexityTail_zero_zero`,
  `Order.complexityTail_top_zero`: membership, antitonicity, and boundary fiber evaluations for
  `Order.complexityTail`.
- `Order.mem_complexityTail_of_le`, `Order.mem_complexityTail_of_max_left`,
  `Order.mem_complexityTail_of_max_right`, `Order.mem_complexityTail_add_of_max`,
  `Order.mem_complexityTail_of_max_add_left`, `Order.mem_complexityTail_of_max_add_right`:
  lexicographic and binary-maximum preservation rules for `Order.complexityTail`.
- `Order.mem_complexityTail_of_le_of_add_one_le`, `Order.mem_complexityTail_of_add_one_le`,
  `Order.mem_complexityTail_top_bot_of_max_left`, `Order.mem_complexityTail_top_bot_of_max_right`,
  `Order.mem_complexityTail_top_bot_of_add_one_le`,
  `Order.mem_complexityTail_groundedRank_of_rel_zero`,
  `Order.mem_complexityTail_groundedRank_of_rel_succ`: extended-natural $+1$ rank-shift,
  $(\top, \bot)$ preservation, and stratified `Order.groundedRank` transition rules for
  `Order.complexityTail`.
- `Order.IsIdempotentPosetMonad.mem_iff_of_lt_complexityTail`,
  `Order.mem_closure_iff_of_lt_complexityTail`: sub-threshold membership invariance under idempotent
  poset monads and closure operators on `Set α`.
- `Order.mem_complexityTail_natCast_one`, `Order.notMem_complexityTail_natCast_zero`,
  `Order.mem_complexityTail_inl_one_chainCycle`, `Order.notMem_complexityTail_inl_zero_chainCycle`:
  concrete separating and directed-graph realization witnesses on $\mathbb{N}$ and
  $\mathbb{N} \oplus \mathrm{Bool}$.

## References

- Garrett Birkhoff, *Lattice Theory*, American Mathematical Society Colloquium Publications,
  Vol. 25, 1940.
- B. A. Davey and H. A. Priestley, *Introduction to Lattices and Order*, 2nd ed., Cambridge
  University Press, 2002. doi:10.1017/cbo9780511809088, ISBN 0-521-78451-4, MR1902334.
- Gerhard Gierz, Karl Heinrich Hofmann, Klaus Keimel, Jimmie D. Lawson, Michael W. Mislove, and
  Dana S. Scott, *A Compendium of Continuous Lattices*, Springer-Verlag, 1980.
  doi:10.1007/978-3-642-67678-9, ISBN 3-540-10111-X, MR614752.
- George Grätzer, *Lattice Theory: Foundation*, Springer, 2011.
  doi:10.1007/978-3-0348-0018-1, ISBN 978-3-0348-0018-1, MR2768581.
- Thomas Jech, *Set Theory*, 3rd millennium ed., Springer Monographs in Mathematics,
  Springer-Verlag, Berlin, 2003. doi:10.1007/3-540-44761-x, ISBN 978-3-540-44085-7.
-/

public section

namespace Order

section ComplexityTailDefs

variable {α β γ : Type*}

/-- The lexicographic complexity pair $L_{r, c}(x) := (r(x), c(x)) \in \beta \times_{\mathrm{lex}}
\gamma$ (`Prod.Lex`) associated with a primary valuation $r : \alpha \to \beta$ and a secondary
valuation $c : \alpha \to \gamma$. -/
@[expose] def lexRank (r : α → β) (c : α → γ) (x : α) : β ×ₗ γ :=
  toLex (r x, c x)

/-- Definitional formula for `Order.lexRank`. -/
theorem lexRank_def (r : α → β) (c : α → γ) (x : α) :
    lexRank r c x = toLex (r x, c x) := rfl

/-- Unwrapping `ofLex` of `Order.lexRank` recovers the pair `(r x, c x)`. -/
@[simp, grind =]
theorem ofLex_lexRank (r : α → β) (c : α → γ) (x : α) :
    ofLex (lexRank r c x) = (r x, c x) := rfl

/-- First projection of `ofLex (Order.lexRank r c x)`. -/
theorem fst_ofLex_lexRank (r : α → β) (c : α → γ) (x : α) :
    (ofLex (lexRank r c x)).1 = r x := rfl

/-- Second projection of `ofLex (Order.lexRank r c x)`. -/
theorem snd_ofLex_lexRank (r : α → β) (c : α → γ) (x : α) :
    (ofLex (lexRank r c x)).2 = c x := rfl

/-- A threshold `toLex (n, i)` lies at or below `Order.lexRank r c x` if and only if $n < r(x)$ or
($r(x) = n$ and $i \le c(x)$). -/
@[simp, grind =]
theorem toLex_le_lexRank_iff [LT β] [LE γ] {r : α → β} {c : α → γ} {n : β} {i : γ} {x : α} :
    toLex (n, i) ≤ lexRank r c x ↔ n < r x ∨ r x = n ∧ i ≤ c x :=
  Prod.Lex.toLex_le_toLex.trans (or_congr_right (and_congr_left' eq_comm))

/-- `Order.lexRank r c x` lies strictly below a threshold `toLex (n, i)` if and only if $r(x) < n$
or ($r(x) = n$ and $c(x) < i$). -/
@[simp, grind =]
theorem lexRank_lt_toLex_iff [LT β] [LT γ] {r : α → β} {c : α → γ} {x : α} {n : β} {i : γ} :
    lexRank r c x < toLex (n, i) ↔ r x < n ∨ r x = n ∧ c x < i :=
  Prod.Lex.toLex_lt_toLex

/-- Lexicographic comparison `Order.lexRank r c x ≤ Order.lexRank r c y` unfolded in terms of $r$
and $c$. -/
@[simp, grind =]
theorem lexRank_le_lexRank_iff [LT β] [LE γ] {r : α → β} {c : α → γ} {x y : α} :
    lexRank r c x ≤ lexRank r c y ↔ r x < r y ∨ r x = r y ∧ c x ≤ c y :=
  Prod.Lex.toLex_le_toLex

/-- Strict lexicographic comparison `Order.lexRank r c x < Order.lexRank r c y` unfolded in terms
of $r$ and $c$. -/
@[simp, grind =]
theorem lexRank_lt_lexRank_iff [LT β] [LT γ] {r : α → β} {c : α → γ} {x y : α} :
    lexRank r c x < lexRank r c y ↔ r x < r y ∨ r x = r y ∧ c x < c y :=
  Prod.Lex.toLex_lt_toLex

/-- The upper lexicographic complexity tail
$T_{r, c}(n, i) := \{x \in \alpha \mid (n, i) \le_{\mathrm{lex}} (r(x), c(x))\}$ at threshold
$(n, i)$ associated with valuation maps $r : \alpha \to \beta$ and $c : \alpha \to \gamma$. -/
@[expose] def complexityTail [LT β] [LE γ] (r : α → β) (c : α → γ) (n : β) (i : γ) : Set α :=
  {x : α | toLex (n, i) ≤ lexRank r c x}

/-- Definitional formula for `Order.complexityTail`. -/
theorem complexityTail_def [LT β] [LE γ] (r : α → β) (c : α → γ) (n : β) (i : γ) :
    complexityTail r c n i = {x : α | toLex (n, i) ≤ lexRank r c x} := rfl

/-- Membership $x \in T_{r, c}(n, i)$ in `Order.complexityTail` holds if and only if $n < r(x)$ or
($r(x) = n$ and $i \le c(x)$). -/
@[simp, grind =]
theorem mem_complexityTail_iff [LT β] [LE γ] {r : α → β} {c : α → γ} {n : β} {i : γ} {x : α} :
    x ∈ complexityTail r c n i ↔ n < r x ∨ r x = n ∧ i ≤ c x :=
  toLex_le_lexRank_iff

end ComplexityTailDefs

section ComplexityTailPreorder

/-- Antitone monotonicity of `Order.complexityTail` in the threshold $(n, i)$ ordered via
`toLex`. -/
theorem complexityTail_anti {α β γ : Type*} [Preorder β] [Preorder γ] {r : α → β} {c : α → γ}
    {n₁ n₂ : β} {i₁ i₂ : γ} (h : toLex (n₁, i₁) ≤ toLex (n₂, i₂)) :
    complexityTail r c n₂ i₂ ⊆ complexityTail r c n₁ i₁ :=
  fun _ hx ↦ h.trans hx

/-- Every element of `Order.complexityTail r c n i` has primary valuation at least $n$. -/
theorem le_rank_of_mem_complexityTail {α β γ : Type*} [Preorder β] [LE γ] {r : α → β} {c : α → γ}
    {n : β} {i : γ} {x : α} (hx : x ∈ complexityTail r c n i) : n ≤ r x := by
  have h := Prod.Lex.monotone_fst _ _ hx
  rwa [ofLex_lexRank] at h

end ComplexityTailPreorder

section ComplexityTailPartialOrder

variable {α β γ : Type*} [PartialOrder β]

/-- At the bottom threshold $(\bot, \bot)$, `Order.complexityTail` equals `Set.univ`. -/
@[simp, grind =]
theorem complexityTail_bot_bot [OrderBot β] [LE γ] [OrderBot γ] (r : α → β) (c : α → γ) :
    complexityTail r c ⊥ ⊥ = Set.univ :=
  Set.eq_univ_of_forall fun x ↦ mem_complexityTail_iff.mpr <|
    (lt_or_eq_of_le (bot_le : (⊥ : β) ≤ r x)).imp_right fun h ↦ ⟨h.symm, bot_le⟩

/-- At the threshold $(\top, \bot)$, `Order.complexityTail` equals the top-valuation fiber
$\{x \in \alpha \mid r(x) = \top\}$. -/
theorem complexityTail_top_bot [OrderTop β] [LE γ] [OrderBot γ] (r : α → β) (c : α → γ) :
    complexityTail r c ⊤ ⊥ = {x : α | r x = ⊤} :=
  Set.ext fun _ ↦ mem_complexityTail_iff.trans
    ⟨fun h ↦ h.elim (fun hlt ↦ False.elim (not_top_lt hlt)) And.left,
      fun hx ↦ Or.inr ⟨hx, bot_le⟩⟩

/-- Upper complexity tails are preserved under transitions non-decreasing in the lexicographic
order: if $x \in T_{r, c}(n, i)$, $r(x) \le r(z)$, and $r(x) = r(z) \implies c(x) \le c(z)$,
then $z \in T_{r, c}(n, i)$. -/
theorem mem_complexityTail_of_le [Preorder γ] {r : α → β} {c : α → γ} {n : β} {i : γ}
    {x z : α} (hx : x ∈ complexityTail r c n i) (hr : r x ≤ r z) (hc : r x = r z → c x ≤ c z) :
    z ∈ complexityTail r c n i := by
  rw [complexityTail_def, Set.mem_ofPred_eq] at hx ⊢
  exact hx.trans (Prod.Lex.toLex_le_toLex'.mpr ⟨hr, hc⟩)

end ComplexityTailPartialOrder

section ComplexityTailLinearOrder

variable {α β γ : Type*} [LinearOrder β] [LinearOrder γ]

/-- When $\beta$ and $\gamma$ are linearly ordered, $x \notin T_{r, c}(n, i)$ holds if and only if
$r(x) < n$ or ($r(x) = n$ and $c(x) < i$). -/
theorem notMem_complexityTail_iff {r : α → β} {c : α → γ} {n : β} {i : γ} {x : α} :
    x ∉ complexityTail r c n i ↔ r x < n ∨ r x = n ∧ c x < i := by
  rw [complexityTail_def, Set.mem_ofPred_eq, not_le, lexRank_lt_toLex_iff]

/-- Sub-threshold invariance of `Order.complexityTail` under an idempotent poset monad $M$ on
`Set α`: if $M(T_{r, c}(n, i)) = T_{r, c}(n, i)$ and $S_0 \subseteq T_{r, c}(n, i)$, then every
$y \in \alpha$ with $(r(y), c(y)) <_{\mathrm{lex}} (n, i)$ satisfies
$y \in M(S_0) \iff y \in S_0$. -/
theorem IsIdempotentPosetMonad.mem_iff_of_lt_complexityTail {M : Set α → Set α}
    (hM : IsIdempotentPosetMonad M) {r : α → β} {c : α → γ} {n : β} {i : γ} {S₀ : Set α}
    (hTail : M (complexityTail r c n i) = complexityTail r c n i)
    (hS₀ : S₀ ⊆ complexityTail r c n i) {y : α} (hy : lexRank r c y < toLex (n, i)) :
    y ∈ M S₀ ↔ y ∈ S₀ :=
  hM.mem_iff_of_fixed_of_notMem hTail hS₀ (not_le.mpr hy)

/-- Sub-threshold invariance of `Order.complexityTail` under a `ClosureOperator` on `Set α`: if
$\mathrm{cl}(T_{r, c}(n, i)) = T_{r, c}(n, i)$ and $S_0 \subseteq T_{r, c}(n, i)$, then every
$y \in \alpha$ with $(r(y), c(y)) <_{\mathrm{lex}} (n, i)$ satisfies
$y \in \mathrm{cl}(S_0) \iff y \in S_0$. -/
theorem mem_closure_iff_of_lt_complexityTail {cl : ClosureOperator (Set α)}
    {r : α → β} {c : α → γ} {n : β} {i : γ} {S₀ : Set α}
    (hcl : cl (complexityTail r c n i) = complexityTail r c n i)
    (hS₀ : S₀ ⊆ complexityTail r c n i) {y : α} (hy : lexRank r c y < toLex (n, i)) :
    y ∈ cl S₀ ↔ y ∈ S₀ :=
  cl.isIdempotentPosetMonad.mem_iff_of_lt_complexityTail hcl hS₀ hy

end ComplexityTailLinearOrder

section ComplexityTailMaxRules

variable {α β γ : Type*} [LinearOrder β]

/-- Left preservation of `Order.complexityTail` under binary maximum rules
$r(z) = \max(r(x), r(y))$ with $c(x) \le c(z)$. -/
theorem mem_complexityTail_of_max_left [Preorder γ] {r : α → β} {c : α → γ} {n : β} {i : γ}
    {x y z : α} (hx : x ∈ complexityTail r c n i) (hr : r z = max (r x) (r y)) (hc : c x ≤ c z) :
    z ∈ complexityTail r c n i :=
  mem_complexityTail_of_le hx (hr ▸ le_max_left _ _) fun _ ↦ hc

/-- Right preservation of `Order.complexityTail` under binary maximum rules
$r(z) = \max(r(x), r(y))$ with $c(y) \le c(z)$. -/
theorem mem_complexityTail_of_max_right [Preorder γ] {r : α → β} {c : α → γ} {n : β} {i : γ}
    {x y z : α} (hy : y ∈ complexityTail r c n i) (hr : r z = max (r x) (r y)) (hc : c y ≤ c z) :
    z ∈ complexityTail r c n i :=
  mem_complexityTail_of_le hy (hr ▸ le_max_right _ _) fun _ ↦ hc

/-- Superadditive preservation of `Order.complexityTail` under binary maximum rules
$r(z) = \max(r(x), r(y))$ satisfying $c(x) + c(y) \le c(z)$ in an additive commutative monoid
equipped with a translation-invariant preorder. -/
theorem mem_complexityTail_add_of_max [AddCommMonoid γ] [Preorder γ] [AddLeftMono γ]
    {r : α → β} {c : α → γ} {n : β} {i j : γ} {x y z : α}
    (hx : x ∈ complexityTail r c n i) (hy : y ∈ complexityTail r c n j)
    (hr : r z = max (r x) (r y)) (hc : c x + c y ≤ c z) :
    z ∈ complexityTail r c n (i + j) := by
  rw [mem_complexityTail_iff] at hx hy ⊢
  rcases hx with hx | ⟨hrx, hcx⟩
  · exact Or.inl (hr ▸ hx.trans_le (le_max_left _ _))
  · rcases hy with hy | ⟨hry, hcy⟩
    · exact Or.inl (hr ▸ hy.trans_le (le_max_right _ _))
    · exact Or.inr ⟨by simp only [hr, hrx, hry, max_self], (add_le_add hcx hcy).trans hc⟩

/-- Fixed-threshold left preservation of `Order.complexityTail` under binary maximum rules
$r(z) = \max(r(x), r(y))$ satisfying $c(x) + c(y) \le c(z)$ in a canonically ordered additive
commutative monoid. -/
theorem mem_complexityTail_of_max_add_left [AddCommMonoid γ] [PartialOrder γ]
    [CanonicallyOrderedAdd γ] {r : α → β} {c : α → γ} {n : β} {i : γ} {x y z : α}
    (hx : x ∈ complexityTail r c n i) (hr : r z = max (r x) (r y)) (hc : c x + c y ≤ c z) :
    z ∈ complexityTail r c n i :=
  mem_complexityTail_of_max_left hx hr (le_self_add.trans hc)

/-- Fixed-threshold right preservation of `Order.complexityTail` under binary maximum rules
$r(z) = \max(r(x), r(y))$ satisfying $c(x) + c(y) \le c(z)$ in a canonically ordered additive
commutative monoid. -/
theorem mem_complexityTail_of_max_add_right [AddCommMonoid γ] [PartialOrder γ]
    [CanonicallyOrderedAdd γ] {r : α → β} {c : α → γ} {n : β} {i : γ} {x y z : α}
    (hy : y ∈ complexityTail r c n i) (hr : r z = max (r x) (r y)) (hc : c x + c y ≤ c z) :
    z ∈ complexityTail r c n i :=
  mem_complexityTail_of_max_right hy hr (le_add_self.trans hc)

/-- Left preservation of `Order.complexityTail` at $(\top, \bot)$ under binary maximum rules
$r(z) = \max(r(x), r(y))$. -/
theorem mem_complexityTail_top_bot_of_max_left [OrderTop β] [LE γ] [OrderBot γ]
    {r : α → β} {c : α → γ} {x y z : α}
    (hx : x ∈ complexityTail r c ⊤ ⊥) (hr : r z = max (r x) (r y)) :
    z ∈ complexityTail r c ⊤ ⊥ := by
  rw [complexityTail_top_bot, Set.mem_ofPred_eq] at hx ⊢
  rw [hr, hx]
  exact max_eq_left le_top

/-- Right preservation of `Order.complexityTail` at $(\top, \bot)$ under binary maximum rules
$r(z) = \max(r(x), r(y))$. -/
theorem mem_complexityTail_top_bot_of_max_right [OrderTop β] [LE γ] [OrderBot γ]
    {r : α → β} {c : α → γ} {x y z : α}
    (hy : y ∈ complexityTail r c ⊤ ⊥) (hr : r z = max (r x) (r y)) :
    z ∈ complexityTail r c ⊤ ⊥ := by
  rw [complexityTail_top_bot, Set.mem_ofPred_eq] at hy ⊢
  rw [hr, hy]
  exact max_eq_right le_top

end ComplexityTailMaxRules

section ComplexityTailENat

variable {α γ : Type*}

/-- At $(0, 0)$, the $\mathbb{N}_\infty \times_{\mathrm{lex}} \mathbb{N}$ complexity tail equals
`Set.univ`. -/
@[simp, grind =]
theorem complexityTail_zero_zero (r : α → ℕ∞) (c : α → ℕ) :
    complexityTail r c 0 0 = Set.univ :=
  complexityTail_bot_bot r c

/-- At $(\top, 0)$, the $\mathbb{N}_\infty \times_{\mathrm{lex}} \mathbb{N}$ complexity tail
equals the top-valuation fiber $\{x \in \alpha \mid r(x) = \top\}$. -/
theorem complexityTail_top_zero (r : α → ℕ∞) (c : α → ℕ) :
    complexityTail r c ⊤ 0 = {x : α | r x = ⊤} :=
  complexityTail_top_bot r c

/-- Finite-stage `Order.complexityTail` preservation under any $+1$ rank shift
($r(y) + 1 \le r(z)$) in $\mathbb{N}_\infty$ from $k \le r(y)$ ($k \in \mathbb{N}$), requiring
no bound on the secondary valuation $c(z)$. -/
theorem mem_complexityTail_of_le_of_add_one_le [LE γ] {r : α → ℕ∞} {c : α → γ} {k : ℕ}
    {i : γ} {y z : α} (hy : (k : ℕ∞) ≤ r y) (hr : r y + 1 ≤ r z) :
    z ∈ complexityTail r c (k : ℕ∞) i := by
  rw [mem_complexityTail_iff]
  left
  have hlt : (k : ℕ∞) < r y + 1 := by
    induction h : r y using ENat.recTopCoe with
    | top => exact ENat.natCast_lt_top k
    | coe m =>
      have hkm : k ≤ m := ENat.natCast_le_natCast.mp (h ▸ hy)
      exact ENat.natCast_lt_natCast.mpr (Nat.lt_succ_of_le hkm)
  exact hlt.trans_le hr

/-- Finite-stage `Order.complexityTail` preservation under any $+1$ rank shift
($r(y) + 1 \le r(z)$) in $\mathbb{N}_\infty$ when $y \in T_{r, c}(k, j)$ ($k \in \mathbb{N}$),
requiring no bound on the secondary valuation $c(z)$. -/
theorem mem_complexityTail_of_add_one_le [LE γ] {r : α → ℕ∞} {c : α → γ} {k : ℕ}
    {i j : γ} {y z : α} (hy : y ∈ complexityTail r c (k : ℕ∞) j) (hr : r y + 1 ≤ r z) :
    z ∈ complexityTail r c (k : ℕ∞) i :=
  mem_complexityTail_of_le_of_add_one_le (le_rank_of_mem_complexityTail hy) hr

/-- Preservation of `Order.complexityTail` at $(\top, \bot)$ under $+1$ rank shifts
($r(y) + 1 \le r(z)$) in $\mathbb{N}_\infty$. -/
theorem mem_complexityTail_top_bot_of_add_one_le [LE γ] [OrderBot γ] {r : α → ℕ∞}
    {c : α → γ} {y z : α} (hy : y ∈ complexityTail r c ⊤ ⊥) (hr : r y + 1 ≤ r z) :
    z ∈ complexityTail r c ⊤ ⊥ := by
  rw [complexityTail_top_bot, Set.mem_ofPred_eq] at hy ⊢
  exact top_unique ((ENat.add_eq_top.mpr (Or.inl hy)) ▸ hr)

/-- Bridge from `Order.groundedRank` to `Order.complexityTail` along weight-$0$ transitions: if
$r_0\,x\,z$ and secondary valuation $c$ does not decrease when `Order.groundedRank` is unchanged,
then $T_{\rho_{r_0, r_1}, c}(n, i)$ is preserved from $x$ to $z$. -/
theorem mem_complexityTail_groundedRank_of_rel_zero [Preorder γ] {r₀ r₁ : α → α → Prop}
    {c : α → γ} {n : ℕ∞} {i : γ} {x z : α}
    (hx : x ∈ complexityTail (groundedRank r₀ r₁) c n i) (hxz : r₀ x z)
    (hc : groundedRank r₀ r₁ x = groundedRank r₀ r₁ z → c x ≤ c z) :
    z ∈ complexityTail (groundedRank r₀ r₁) c n i :=
  mem_complexityTail_of_le hx (groundedRank_le_of_rel_zero hxz) hc

/-- Bridge from `Order.groundedRank` to `Order.complexityTail` along weight-$1$ transitions: if
$r_1\,y\,z$ and $k \le \rho_{r_0, r_1}(y)$ for $k \in \mathbb{N}$, then
$z \in T_{\rho_{r_0, r_1}, c}(k, i)$ for every $i \in \gamma$ with no bound on $c(z)$. -/
theorem mem_complexityTail_groundedRank_of_rel_succ [Preorder γ] {r₀ r₁ : α → α → Prop}
    {c : α → γ} {k : ℕ} {i : γ} {y z : α} (hy : (k : ℕ∞) ≤ groundedRank r₀ r₁ y)
    (hyz : r₁ y z) : z ∈ complexityTail (groundedRank r₀ r₁) c (k : ℕ∞) i :=
  mem_complexityTail_of_le_of_add_one_le hy (groundedRank_add_one_le_of_rel_succ hyz)

end ComplexityTailENat

section SeparatingExamples

/-- Positive separating witness for `Order.complexityTail` at threshold $(1, 0)$ on the nontrivial
carrier $\mathbb{N}$. -/
theorem mem_complexityTail_natCast_one :
    (1 : ℕ) ∈ complexityTail (Nat.cast : ℕ → ℕ∞) (fun _ : ℕ ↦ (0 : ℕ)) 1 0 :=
  mem_complexityTail_iff.mpr (Or.inr ⟨rfl, le_rfl⟩)

/-- Negative separating witness for `Order.complexityTail` at threshold $(1, 0)$ on the nontrivial
carrier $\mathbb{N}$. -/
theorem notMem_complexityTail_natCast_zero :
    (0 : ℕ) ∉ complexityTail (Nat.cast : ℕ → ℕ∞) (fun _ : ℕ ↦ (0 : ℕ)) 1 0 :=
  fun h ↦ absurd (le_rank_of_mem_complexityTail h) (by decide)

/-- Positive realization witness for `Order.complexityTail` at threshold $(1, 0)$ on
$\mathbb{N} \oplus \mathrm{Bool}$ via `Order.groundedRank` of `Order.chainCycleZeroDigraph` and
`Order.chainCycleSuccDigraph`. -/
theorem mem_complexityTail_inl_one_chainCycle :
    Sum.inl 1 ∈ complexityTail
      (groundedRank chainCycleZeroDigraph.Adj chainCycleSuccDigraph.Adj)
      (fun _ ↦ (0 : ℕ)) 1 0 := by
  rw [mem_complexityTail_iff, groundedRank_inl_chainCycle 1]
  exact Or.inr ⟨rfl, le_rfl⟩

/-- Negative realization witness for `Order.complexityTail` at threshold $(1, 0)$ on
$\mathbb{N} \oplus \mathrm{Bool}$ via `Order.groundedRank` of `Order.chainCycleZeroDigraph` and
`Order.chainCycleSuccDigraph`. -/
theorem notMem_complexityTail_inl_zero_chainCycle :
    Sum.inl 0 ∉ complexityTail
      (groundedRank chainCycleZeroDigraph.Adj chainCycleSuccDigraph.Adj)
      (fun _ ↦ (0 : ℕ)) 1 0 := by
  intro h
  have hle := le_rank_of_mem_complexityTail h
  rw [groundedRank_inl_chainCycle 0] at hle
  exact absurd hle (by decide)

end SeparatingExamples

end Order
