module

public import PaperLib.Order.Extension.Balancing.Basic
public import Mathlib.Topology.MetricSpace.Pseudo.Defs

import Mathlib.Tactic.Linarith

/-!
# The $1/3$–$2/3$ Conjecture and Bounded-Width Asymptotic $1/2$-Balancing

This module formalizes the conjecture and bounded-width asymptotic balancing theory of linear
extensions of finite partially ordered sets under standard Lean axioms:
1. **The $1/3$–$2/3$ Conjecture** (`PaperLib.Order.OneThirdTwoThirdsConjecture`): defined once as
   a canonical `Prop` predicate asserting $\delta(P) \ge 1 / 3$ whenever `2 ≤ posetWidth P`, with
   definitional and equivalence lemmas (`PaperLib.Order.oneThirdTwoThirdsConjecture_def`,
   `PaperLib.Order.oneThirdTwoThirdsConjecture_iff`) and universe-polymorphic consequences proved
   under standard Lean axioms
   (`PaperLib.Order.posetBalance_ge_one_third_of_oneThirdTwoThirdsConjecture`,
   `PaperLib.Order.exists_pair_one_third_le_precProb_le_two_thirds_of_oneThirdTwoThirdsConjecture`).
2. **Bounded-width incomparability $1/2$-balancing conjecture**
   (`PaperLib.Order.BoundedWidthBalancingConjecture`): defined as a canonical `Prop` conjecture
   (addressed in the unrefereed preprint of M. Aires and J. Kahn (2025)) with
   `PaperLib.Order.boundedWidthBalancingConjecture_def` and
   `PaperLib.Order.boundedWidthBalancingConjecture_iff`, together with its conditional
   universe-polymorphic, pairwise $(1/2 - \varepsilon, 1/2 + \varepsilon)$, sequential
   `Filter.Tendsto`, and eventual $1/3$-threshold consequences proved under standard Lean axioms.
3. **Unconditional asymptotic base and hypothesis-sharpness theorems**: asymptotic $1/2$-balancing
   on $\mathrm{Fin}(L + 1) \oplus \mathrm{Unit}$
   (`PaperLib.Order.tendsto_posetBalance_fin_sum_unit_half`) and explicit refutation of the
   cardinality-threshold variant at width $2$ via `PaperLib.Order.SigmaLexStack`
   (`PaperLib.Order.not_exists_card_threshold_posetBalance_gt_width_two`).

## Main declarations

- `PaperLib.Order.OneThirdTwoThirdsConjecture`, `PaperLib.Order.oneThirdTwoThirdsConjecture_def`,
  `PaperLib.Order.oneThirdTwoThirdsConjecture_iff`,
  `PaperLib.Order.posetBalance_ge_one_third_of_oneThirdTwoThirdsConjecture`,
  `PaperLib.Order.exists_pair_one_third_le_precProb_le_two_thirds_of_oneThirdTwoThirdsConjecture`
- `PaperLib.Order.BoundedWidthBalancingConjecture`,
  `PaperLib.Order.boundedWidthBalancingConjecture_def`,
  `PaperLib.Order.boundedWidthBalancingConjecture_iff`,
  `PaperLib.Order.exists_maxIncompDeg_threshold_posetBalance_gt`,
  `PaperLib.Order.exists_maxIncompDeg_threshold_exists_pair_abs_precProb_sub_half_lt`,
  `PaperLib.Order.tendsto_posetBalance_half_of_posetWidth_le`,
  `PaperLib.Order.exists_maxIncompDeg_threshold_one_third_le_posetBalance`
- `PaperLib.Order.tendsto_posetBalance_fin_sum_unit_half`,
  `PaperLib.Order.not_exists_card_threshold_posetBalance_gt_width_two`
-/

public section

namespace PaperLib.Order

open _root_.Order

/-! ### Private universe-reduction helper for finite posets -/

private lemma exists_type0_orderIso (P : Type*) [PartialOrder P] [Finite P] :
    ∃ (Q : Type) (_ : PartialOrder Q) (_ : Fintype Q), Nonempty (Q ≃o P) := by
  cases nonempty_fintype P
  let φ : Fin (Fintype.card P) ≃ P := (Fintype.equivFin P).symm
  let instPO : PartialOrder (Fin (Fintype.card P)) := PartialOrder.lift φ φ.injective
  refine ⟨Fin (Fintype.card P), instPO, inferInstance, ⟨?_⟩⟩
  exact @RelIso.mk (Fin (Fintype.card P)) P instPO.toLE.le (· ≤ ·) φ Iff.rfl

private lemma nonempty_of_two_le_posetWidth {P : Type*} [Preorder P] [Fintype P]
    (hw : 2 ≤ posetWidth P) : Nonempty P := by
  by_contra hemp
  rw [not_nonempty_iff] at hemp
  have hle0 : posetWidth P ≤ 0 := posetWidth_le_iff.mpr fun A _ ↦ by
    rw [@Finset.eq_empty_of_isEmpty P hemp A]; simp
  omega

private lemma exists_incomp_pair_of_pos_posetBalance {P : Type*} [PartialOrder P] [Fintype P]
    [Nonempty P] {c : ℝ} (hc0 : 0 < c) (hc : c ≤ posetBalance P) :
    ∃ x y : P, x ≠ y ∧ ¬(x ≤ y) ∧ ¬(y ≤ x) ∧
      c ≤ pairBalance P x y ∧ c ≤ precProb P x y ∧ precProb P x y ≤ 1 - c := by
  obtain ⟨x, y, hxy_eq⟩ := exists_pairBalance_eq_posetBalance P
  have hle : c ≤ pairBalance P x y := hxy_eq ▸ hc
  have hpos : 0 < pairBalance P x y := lt_of_lt_of_le hc0 hle
  have hne : x ≠ y := fun h ↦ by subst h; rw [pairBalance_self] at hpos; exact lt_irrefl 0 hpos
  have hnle : ¬(x ≤ y) := fun h ↦ by
    rw [pairBalance_eq_zero_of_le h] at hpos; exact lt_irrefl 0 hpos
  have hnge : ¬(y ≤ x) := fun h ↦ by
    rw [pairBalance_eq_zero_of_ge h] at hpos; exact lt_irrefl 0 hpos
  have hp1 : c ≤ precProb P x y := hle.trans (by rw [pairBalance_def]; exact min_le_left _ _)
  have hp2 : c ≤ precProb P y x := hle.trans (by rw [pairBalance_def]; exact min_le_right _ _)
  have hsum := precProb_add_precProb_swap hne
  exact ⟨x, y, hne, hnle, hnge, hle, hp1, by linarith⟩

/-! ### The $1/3$–$2/3$ Conjecture (`Prop` predicate and conditional consequences) -/

/-- **The $1/3$–$2/3$ Conjecture** (Kislitsyn (1968), *Math. Notes* 4, 798–801; Fredman (1975),
*Theoret. Comput. Sci.* 1, 355–361; Linial (1984), *SIAM J. Comput.* 13, 795–801): every finite
partially ordered set $P$ that is not a chain (`2 ≤ posetWidth P`) has poset balancing coefficient
$\delta(P) \ge 1 / 3$. -/
def OneThirdTwoThirdsConjecture : Prop :=
  ∀ (P : Type) [PartialOrder P] [Fintype P],
    2 ≤ posetWidth P → 1 / 3 ≤ posetBalance P

/-- Definitional equality for `PaperLib.Order.OneThirdTwoThirdsConjecture`. -/
theorem oneThirdTwoThirdsConjecture_def :
    OneThirdTwoThirdsConjecture =
      (∀ (P : Type) [PartialOrder P] [Fintype P],
        2 ≤ posetWidth P → 1 / 3 ≤ posetBalance P) := by rfl

/-- Unfolding equivalence for `PaperLib.Order.OneThirdTwoThirdsConjecture`. -/
theorem oneThirdTwoThirdsConjecture_iff :
    OneThirdTwoThirdsConjecture ↔
      ∀ (P : Type) [PartialOrder P] [Fintype P],
        2 ≤ posetWidth P → 1 / 3 ≤ posetBalance P := by rfl

/-- Assuming `PaperLib.Order.OneThirdTwoThirdsConjecture`, every finite poset $P$ in an arbitrary
universe with `2 ≤ posetWidth P` satisfies `1 / 3 ≤ posetBalance P` (proved under standard Lean
axioms). -/
theorem posetBalance_ge_one_third_of_oneThirdTwoThirdsConjecture
    (hconj : OneThirdTwoThirdsConjecture) {P : Type*} [PartialOrder P] [Fintype P]
    (hw : 2 ≤ posetWidth P) : 1 / 3 ≤ posetBalance P := by
  obtain ⟨Q, instPO, instFT, ⟨f⟩⟩ := exists_type0_orderIso P
  have hwQ : 2 ≤ @posetWidth Q instPO.toPreorder instFT := by
    have heq := @posetWidth_eq_of_orderIso Q P instPO.toPreorder instFT _ _ f
    omega
  have hbalQ : 1 / 3 ≤ @posetBalance Q instPO.toLE instFT := @hconj Q instPO instFT hwQ
  have heq_bal := @OrderIso.posetBalance_eq Q P instPO.toPreorder _ instFT _ f
  exact heq_bal ▸ hbalQ

/-- Assuming `PaperLib.Order.OneThirdTwoThirdsConjecture`, every finite poset $P$ with
`2 ≤ posetWidth P` admits incomparable elements $x, y \in P$ with
$1 / 3 \le \mathbb{P}_P(x \prec y) \le 2 / 3$ (proved under standard Lean axioms). -/
theorem exists_pair_one_third_le_precProb_le_two_thirds_of_oneThirdTwoThirdsConjecture
    (hconj : OneThirdTwoThirdsConjecture) {P : Type*} [PartialOrder P] [Fintype P]
    (hw : 2 ≤ posetWidth P) :
    ∃ x y : P, ¬(x ≤ y) ∧ ¬(y ≤ x) ∧
      1 / 3 ≤ precProb P x y ∧ precProb P x y ≤ 2 / 3 := by
  have _ : Nonempty P := nonempty_of_two_le_posetWidth hw
  obtain ⟨x, y, _, hnle, hnge, _, hp1, hp2⟩ := exists_incomp_pair_of_pos_posetBalance
    (c := 1 / 3) (by norm_num) (posetBalance_ge_one_third_of_oneThirdTwoThirdsConjecture hconj hw)
  exact ⟨x, y, hnle, hnge, hp1, by linarith⟩

/-! ### Bounded-width $1/2$-balancing conjecture (`Prop` predicate and consequences) -/

/-- **Bounded-width incomparability $1/2$-balancing conjecture** (addressed in the unrefereed
preprint of M. Aires and J. Kahn (2025), *Variance vs. range for linear extensions, and balancing
extensions in posets of bounded width*, `arXiv:2510.26134`): for every width bound
$w \in \mathbb{N}$ and accuracy $\varepsilon > 0$, there exists an incomparability-degree
threshold $D \in \mathbb{N}$ such that every finite poset $P$ with $w(P) \le w$ and
$\pi(P) \ge D$ satisfies $1 / 2 - \varepsilon < \delta(P)$. -/
def BoundedWidthBalancingConjecture : Prop :=
  ∀ (w : ℕ) {ε : ℝ}, 0 < ε →
    ∃ D : ℕ, ∀ (P : Type) [PartialOrder P] [Fintype P],
      posetWidth P ≤ w → D ≤ maxIncompDeg P →
        1 / 2 - ε < posetBalance P

/-- Definitional equality for `PaperLib.Order.BoundedWidthBalancingConjecture`. -/
theorem boundedWidthBalancingConjecture_def :
    BoundedWidthBalancingConjecture =
      (∀ (w : ℕ) {ε : ℝ}, 0 < ε →
        ∃ D : ℕ, ∀ (P : Type) [PartialOrder P] [Fintype P],
          posetWidth P ≤ w → D ≤ maxIncompDeg P →
            1 / 2 - ε < posetBalance P) := by rfl

/-- Unfolding equivalence for `PaperLib.Order.BoundedWidthBalancingConjecture`. -/
theorem boundedWidthBalancingConjecture_iff :
    BoundedWidthBalancingConjecture ↔
      ∀ (w : ℕ) {ε : ℝ}, 0 < ε →
        ∃ D : ℕ, ∀ (P : Type) [PartialOrder P] [Fintype P],
          posetWidth P ≤ w → D ≤ maxIncompDeg P →
            1 / 2 - ε < posetBalance P := by rfl

/-- Assuming `PaperLib.Order.BoundedWidthBalancingConjecture`, for every width bound
$w \in \mathbb{N}$ and accuracy $\varepsilon > 0$, there exists $D \in \mathbb{N}$ such that every
finite poset $P$ in any universe `Type u` with `posetWidth P ≤ w` and `D ≤ maxIncompDeg P` satisfies
`1 / 2 - ε < posetBalance P`. -/
theorem exists_maxIncompDeg_threshold_posetBalance_gt
    (hconj : BoundedWidthBalancingConjecture) (w : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ D : ℕ, ∀ {P : Type*} [PartialOrder P] [Fintype P],
      posetWidth P ≤ w → D ≤ maxIncompDeg P →
        1 / 2 - ε < posetBalance P := by
  obtain ⟨D, hD⟩ := hconj w hε
  refine ⟨D, fun {P} _ _ hw hdeg ↦ ?_⟩
  obtain ⟨Q, instPO, instFT, ⟨f⟩⟩ := exists_type0_orderIso P
  have hwQ : @posetWidth Q instPO.toPreorder instFT ≤ w := by
    have heq := @posetWidth_eq_of_orderIso Q P instPO.toPreorder instFT _ _ f
    omega
  have hdegQ : D ≤ @maxIncompDeg Q instPO.toLE instFT := by
    have heq := @OrderIso.maxIncompDeg_eq Q P instPO.toLE _ instFT _ f
    omega
  have hbalQ := @hD Q instPO instFT hwQ hdegQ
  have heq_bal := @OrderIso.posetBalance_eq Q P instPO.toPreorder _ instFT _ f
  exact heq_bal ▸ hbalQ

/-- **Pairwise $(1/2 - \varepsilon, 1/2 + \varepsilon)$-balancing witness in bounded width**:
assuming `PaperLib.Order.BoundedWidthBalancingConjecture`, for every $w \in \mathbb{N}$ and
$\varepsilon > 0$, there exists $D \in \mathbb{N}$ such that every finite poset $P$ with
`posetWidth P ≤ w` and `D ≤ maxIncompDeg P` admits incomparable elements $x, y \in P$ with
$|\mathbb{P}_P(x \prec y) - 1 / 2| < \varepsilon$. -/
theorem exists_maxIncompDeg_threshold_exists_pair_abs_precProb_sub_half_lt
    (hconj : BoundedWidthBalancingConjecture) (w : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ D : ℕ, ∀ {P : Type*} [PartialOrder P] [Fintype P],
      posetWidth P ≤ w → D ≤ maxIncompDeg P →
        ∃ x y : P, ¬(x ≤ y) ∧ ¬(y ≤ x) ∧ |precProb P x y - 1 / 2| < ε := by
  let ε' : ℝ := min (ε / 2) (1 / 4)
  have hε' : 0 < ε' := lt_min (half_pos hε) (by norm_num)
  obtain ⟨D₀, hD₀⟩ := exists_maxIncompDeg_threshold_posetBalance_gt hconj w hε'
  refine ⟨max D₀ 1, fun {P} _ _ hw hdeg ↦ ?_⟩
  have h1 : 1 ≤ maxIncompDeg P := (le_max_right D₀ 1).trans hdeg
  have _ : Nonempty P := by
    by_contra hemp
    rw [not_nonempty_iff] at hemp
    have h0 : maxIncompDeg P = 0 := @maxIncompDeg_of_isEmpty P _ _ hemp
    omega
  have hbal : 1 / 2 - ε' < posetBalance P := hD₀ hw ((le_max_left D₀ 1).trans hdeg)
  have hc0 : (0 : ℝ) < 1 / 2 - ε' := by
    have hle : ε' ≤ 1 / 4 := min_le_right _ _; linarith
  obtain ⟨x, y, _, hnle, hnge, _, hp1, hp2⟩ :=
    exists_incomp_pair_of_pos_posetBalance hc0 hbal.le
  have hlt : ε' < ε := (min_le_left _ _).trans_lt (half_lt_self hε)
  refine ⟨x, y, hnle, hnge, abs_lt.mpr ⟨by linarith, by linarith⟩⟩

/-- **Sequential bounded-width limit $\delta(P_n) \to 1 / 2$**: assuming
`PaperLib.Order.BoundedWidthBalancingConjecture`, along any sequence of finite posets
$(P_n)_{n \in \mathbb{N}}$ of uniformly bounded width `posetWidth (P n) ≤ w` whose maximum
incomparability degrees satisfy $\pi(P_n) \to \infty$, we have $\delta(P_n) \to 1 / 2$. -/
theorem tendsto_posetBalance_half_of_posetWidth_le
    (hconj : BoundedWidthBalancingConjecture)
    {w : ℕ} (P : ℕ → Type*) [∀ n, PartialOrder (P n)] [∀ n, Fintype (P n)]
    (hw : ∀ n, posetWidth (P n) ≤ w)
    (hdeg : Filter.Tendsto (fun n ↦ maxIncompDeg (P n)) Filter.atTop Filter.atTop) :
    Filter.Tendsto (fun n ↦ posetBalance (P n)) Filter.atTop (nhds (1 / 2)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨D, hD⟩ := exists_maxIncompDeg_threshold_posetBalance_gt hconj w hε
  obtain ⟨N, hN⟩ := (Filter.tendsto_atTop.mp hdeg D).exists_forall_of_atTop
  refine ⟨N, fun n hn ↦ ?_⟩
  have hgt : 1 / 2 - ε < posetBalance (P n) := hD (hw n) (hN n hn)
  have hle : posetBalance (P n) ≤ 1 / 2 := posetBalance_le_half (P n)
  rw [Real.dist_eq]
  exact abs_lt.mpr ⟨by linarith, by linarith⟩

/-- **Eventual verification of the $1/3$–$2/3$ bound in bounded width**: assuming
`PaperLib.Order.BoundedWidthBalancingConjecture`, for every $w \in \mathbb{N}$, there exists
$D \in \mathbb{N}$ such that every finite poset $P$ with `posetWidth P ≤ w` and
`D ≤ maxIncompDeg P` satisfies `1 / 3 ≤ posetBalance P`. -/
theorem exists_maxIncompDeg_threshold_one_third_le_posetBalance
    (hconj : BoundedWidthBalancingConjecture) (w : ℕ) :
    ∃ D : ℕ, ∀ {P : Type*} [PartialOrder P] [Fintype P],
      posetWidth P ≤ w → D ≤ maxIncompDeg P → 1 / 3 ≤ posetBalance P := by
  obtain ⟨D, hD⟩ :=
    exists_maxIncompDeg_threshold_posetBalance_gt hconj w (ε := 1 / 6) (by norm_num)
  exact ⟨D, fun hw hdeg ↦ by linarith [hD hw hdeg]⟩

/-! ### Unconditional asymptotic base case and cardinality-threshold sharpness -/

/-- **Unconditional asymptotic $1/2$-balancing base case** (proved under standard Lean axioms):
on the width-$2$ disjoint-union family `Fin (L + 1) ⊕ Unit` (where `maxIncompDeg = L + 1 → ∞`),
`posetBalance (Fin (L + 1) ⊕ Unit)` converges to $1 / 2$ as $L \to \infty$. -/
theorem tendsto_posetBalance_fin_sum_unit_half :
    Filter.Tendsto (fun L : ℕ ↦ posetBalance (Fin (L + 1) ⊕ Unit))
      Filter.atTop (nhds (1 / 2)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
  refine ⟨N, fun L hL ↦ ?_⟩
  have hge := posetBalance_fin_sum_unit_ge (Nat.succ_pos L)
  have hle := posetBalance_le_half (Fin (L + 1) ⊕ Unit)
  have hden_pos : (0 : ℝ) < ((L + 1 : ℕ) : ℝ) + 1 := by positivity
  have hN_lt : 1 / ε < ((L + 1 : ℕ) : ℝ) + 1 := by
    have hNL : (N : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
    push_cast
    linarith
  have hinv_lt : 1 / (((L + 1 : ℕ) : ℝ) + 1) < ε := by
    rw [div_lt_iff₀ hden_pos]
    have hmul : (1 / ε) * ε < (((L + 1 : ℕ) : ℝ) + 1) * ε := mul_lt_mul_of_pos_right hN_lt hε
    rw [one_div_mul_cancel hε.ne'] at hmul
    linarith
  rw [Real.dist_eq]
  exact abs_lt.mpr ⟨by linarith, by linarith⟩

/-- **Hypothesis-sharpness refutation (`D ≤ maxIncompDeg P` vs `N ≤ Fintype.card P`)** (proved
under standard Lean axioms): replacing the incomparability-degree hypothesis `D ≤ maxIncompDeg P`
by a cardinality threshold `N ≤ Fintype.card P` fails already at width $2$ for
$\varepsilon = 1 / 12$, witnessed in any universe `Type u` by
`ULift.{u} (PaperLib.Order.SigmaLexStack (max N 1))` where $|S_m| = 3 m \ge N$ and $w(S_m) = 2$
while $\delta(S_m) = 1 / 3 \le 1 / 2 - 1 / 12$. -/
theorem not_exists_card_threshold_posetBalance_gt_width_two.{u} :
    ¬ ∃ N : ℕ, ∀ (P : Type u) [PartialOrder P] [Fintype P],
        posetWidth P ≤ 2 → N ≤ Fintype.card P → 1 / 2 - 1 / 12 < posetBalance P := by
  rintro ⟨N, hN⟩
  let m : ℕ := max N 1
  have hm1 : 1 ≤ m := le_max_right N 1
  let Q := ULift.{u} (SigmaLexStack m)
  let instPO : PartialOrder Q := PartialOrder.lift ULift.down ULift.down_injective
  let instFT : Fintype Q := Fintype.ofEquiv (SigmaLexStack m) Equiv.ulift.symm
  let e : Q ≃o SigmaLexStack m :=
    @RelIso.mk Q (SigmaLexStack m) instPO.toLE.le (· ≤ ·) Equiv.ulift Iff.rfl
  have hcard : N ≤ @Fintype.card Q instFT := by
    rw [@Fintype.card_congr Q (SigmaLexStack m) instFT _ Equiv.ulift, card_sigmaLexStack]
    have hNm : N ≤ m := le_max_left N 1
    omega
  have hw : @posetWidth Q instPO.toPreorder instFT ≤ 2 := by
    rw [@posetWidth_eq_of_orderIso Q (SigmaLexStack m) instPO.toPreorder instFT _ _ e]
    exact (posetWidth_sigmaLexStack hm1).le
  have hlt := @hN Q instPO instFT hw hcard
  rw [@OrderIso.posetBalance_eq Q (SigmaLexStack m) instPO.toPreorder _ instFT _ e,
    posetBalance_sigmaLexStack hm1] at hlt
  norm_num at hlt

end PaperLib.Order
