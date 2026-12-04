module

public import PaperLib.Combinatorics.OrderPolytope.Basic
public import PaperLib.Order.Extension.LinearExtensionShuffle
public import Mathlib.Order.Minimal
public import Mathlib.Order.UpperLower.Principal

import Mathlib.Order.Preorder.Finite
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Linear-Extension Balancing, Average Heights, Incomparability Degrees, and Ideal Cuts

This module develops the foundational calculus of linear-extension precedence probabilities,
pairwise and global balancing coefficients, average linear-extension heights, incomparability
degrees, ordinal-sum decompositions, order-ideal height bounds, and bounded-width balancing
constructions:
1. `PaperLib.Order.FinLinearExtension P` and 1-indexed rank
   `PaperLib.Order.FinLinearExtension.rank`.
2. `PaperLib.Order.precProb`, `PaperLib.Order.pairBalance`, and `PaperLib.Order.posetBalance` with
   complementarity, comparability boundary values, bounds in $[0, 1]$ and $[0, 1 / 2]$,
   chain/subsingleton vanishing, order-isomorphism invariance, and order-dual symmetry.
3. `PaperLib.Order.avgExtHeight`, bounds $1 \le h_P(x) \le |P|$, monotonicity, strict gap,
   precedence-sum representation, Gauss sum $\sum_{x \in P} h_P(x) = |P|(|P| + 1) / 2$, extremal
   pinning, order isomorphism invariance, and order-dual reflection
   $h_{P^{\mathrm{op}}}(x) = |P| + 1 - h_P(x)$.
4. `PaperLib.Order.incompDeg` and `PaperLib.Order.maxIncompDeg`, width-$1$ vanishing, and
   ordinal-sum formulas on $P \oplus_{\mathrm{lex}} Q$ for `precProb`, `posetBalance`,
   `posetWidth`, and `maxIncompDeg`.
5. `PaperLib.Order.complDualLowerSet`, average-height lower bounds on finite lower sets
   ($|\max(I)| = 1$ and $|I| \le |\max(I)| + 1$), sharpness examples on $\mathrm{Fin}\, 2$ and
   $\mathrm{Fin}\, 3 \oplus \mathrm{Unit}$, chain-plus-singleton formulas on
   $\mathrm{Fin}\, L \oplus \mathrm{Unit}$, and `PaperLib.Order.SigmaLexStack`.

## Main declarations

- `PaperLib.Order.FinLinearExtension`, `PaperLib.Order.finLinearExtensionEquivSubtype`,
  `PaperLib.Order.FinLinearExtension.rank`
- `PaperLib.Order.precProb`, `PaperLib.Order.pairBalance`, `PaperLib.Order.posetBalance`
- `PaperLib.Order.avgExtHeight`, `PaperLib.Order.sum_avgExtHeight`,
  `PaperLib.Order.avgExtHeight_orderDual`
- `PaperLib.Order.incompDeg`, `PaperLib.Order.maxIncompDeg`,
  `PaperLib.Order.maxIncompDeg_eq_zero_of_posetWidth_le_one`
- `PaperLib.Order.posetBalance_lexSum`, `PaperLib.Order.posetWidth_lexSum`,
  `PaperLib.Order.maxIncompDeg_lexSum`
- `PaperLib.Order.complDualLowerSet`,
  `PaperLib.Order.exists_mem_ncard_le_avgExtHeight_of_ncard_maximal_eq_one`,
  `PaperLib.Order.exists_mem_sub_ncard_maximal_add_one_le_avgExtHeight_of_ncard_le`,
  `PaperLib.Order.not_exists_mem_Iic_fin_two_add_pos_le_avgExtHeight`,
  `PaperLib.Order.not_forall_maximal_le_avgExtHeight_fin_three_sum_unit`
- `PaperLib.Order.posetWidth_fin_sum_unit`, `PaperLib.Order.maxIncompDeg_fin_sum_unit`,
  `PaperLib.Order.posetBalance_fin_sum_unit_ge`, `PaperLib.Order.SigmaLexStack`,
  `PaperLib.Order.posetBalance_sigmaLexStack`
-/

public section

namespace PaperLib.Order

open _root_.Order

/-! ### Bundled finite linear extensions and 1-indexed ranks -/

section FinLinearExtension

/-- Bundled finite linear extensions of a finite type $P$ equipped with $\le$: bijections
$e : \mathrm{Fin}\,|P| \simeq P$ satisfying `Equiv.IsLinearExtension`. -/
@[ext]
structure FinLinearExtension (P : Type*) [LE P] [Fintype P] : Type _ where
  /-- Underlying bijection from `Fin |P|` to `P`. -/
  toEquiv : Fin (Fintype.card P) ≃ P
  /-- Linear-extension property of `toEquiv`. -/
  isLinearExtension : toEquiv.IsLinearExtension

/-- Equivalence between `PaperLib.Order.FinLinearExtension P` and
`{e // e.IsLinearExtension}`. -/
@[expose] def finLinearExtensionEquivSubtype (P : Type*) [LE P] [Fintype P] :
    FinLinearExtension P ≃ {e : Fin (Fintype.card P) ≃ P // e.IsLinearExtension} where
  toFun e := ⟨e.toEquiv, e.isLinearExtension⟩
  invFun e := ⟨e.1, e.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Canonical `Fintype` structure on `PaperLib.Order.FinLinearExtension P` without requiring
decidable equality or decidable order on $P$. -/
noncomputable instance instFintypeFinLinearExtension (P : Type*) [LE P] [Fintype P] :
    Fintype (FinLinearExtension P) :=
  let _ : DecidableEq P := Classical.decEq P
  Fintype.ofInjective (fun e : FinLinearExtension P ↦ (e.toEquiv : Fin (Fintype.card P) → P))
    fun _ _ h ↦ FinLinearExtension.ext (DFunLike.coe_injective h)

/-- Every finite partial order admits at least one bundled linear extension. -/
instance instNonemptyFinLinearExtension (P : Type*) [PartialOrder P] [Fintype P] :
    Nonempty (FinLinearExtension P) :=
  let ⟨e, he⟩ := Equiv.exists_isLinearExtension P; ⟨⟨e, he⟩⟩

/-- On a finite preorder $P$, `Fintype.card (FinLinearExtension P)` equals
`linearExtensionCount P`. -/
@[simp, grind =]
theorem card_finLinearExtension (P : Type*) [Preorder P] [Fintype P] :
    Fintype.card (FinLinearExtension P) = linearExtensionCount P := by
  let : Fintype {e : Fin (Fintype.card P) ≃ P // e.IsLinearExtension} :=
    Fintype.ofEquiv (FinLinearExtension P) (finLinearExtensionEquivSubtype P)
  rw [Fintype.card_congr (finLinearExtensionEquivSubtype P), linearExtensionCount_eq_card P]

/-- On a finite partial order $P$, `Fintype.card (FinLinearExtension P)` is strictly positive. -/
theorem card_finLinearExtension_pos (P : Type*) [PartialOrder P] [Fintype P] :
    0 < Fintype.card (FinLinearExtension P) :=
  card_finLinearExtension P ▸ linearExtensionCount_pos P

namespace FinLinearExtension

variable {P : Type*}

/-- The 1-indexed position $\mathrm{rk}_e(x) = e^{-1}(x) + 1 \in \{1, \dots, |P|\}$ of $x \in P$. -/
def rank [LE P] [Fintype P] (e : FinLinearExtension P) (x : P) : ℕ :=
  (e.toEquiv.symm x : ℕ) + 1

/-- Definitional unfolding of `PaperLib.Order.FinLinearExtension.rank`. -/
theorem rank_def [LE P] [Fintype P] (e : FinLinearExtension P) (x : P) :
    e.rank x = (e.toEquiv.symm x : ℕ) + 1 := by rfl

/-- Every element has 1-indexed rank at least $1$. -/
theorem one_le_rank [LE P] [Fintype P] (e : FinLinearExtension P) (x : P) : 1 ≤ e.rank x :=
  Nat.succ_le_succ (Nat.zero_le _)

/-- Every element has strictly positive 1-indexed rank. -/
theorem rank_pos [LE P] [Fintype P] (e : FinLinearExtension P) (x : P) : 0 < e.rank x :=
  e.one_le_rank x

/-- Every element has 1-indexed rank at most `Fintype.card P`. -/
theorem rank_le_card [LE P] [Fintype P] (e : FinLinearExtension P) (x : P) :
    e.rank x ≤ Fintype.card P := Nat.succ_le_of_lt (e.toEquiv.symm x).isLt

/-- The 1-indexed rank function of a linear extension is injective. -/
theorem rank_injective [LE P] [Fintype P] (e : FinLinearExtension P) :
    Function.Injective e.rank :=
  fun _ _ hxy ↦ e.toEquiv.symm.injective (Fin.ext (Nat.add_right_cancel hxy))

/-- Weak inequality of 1-indexed ranks coincides with weak inequality of inverse indices. -/
@[simp, grind =]
theorem rank_le_rank_iff [LE P] [Fintype P] (e : FinLinearExtension P) {x y : P} :
    e.rank x ≤ e.rank y ↔ e.toEquiv.symm x ≤ e.toEquiv.symm y :=
  Nat.add_le_add_iff_right.trans Fin.le_def.symm

/-- Strict inequality of 1-indexed ranks coincides with strict inequality of inverse indices. -/
@[simp, grind =]
theorem rank_lt_rank_iff [LE P] [Fintype P] (e : FinLinearExtension P) {x y : P} :
    e.rank x < e.rank y ↔ e.toEquiv.symm x < e.toEquiv.symm y :=
  Nat.add_lt_add_iff_right.trans Fin.lt_def.symm

/-- If $x \le y$ in $P$, then $e.\mathrm{rank}\, x \le e.\mathrm{rank}\, y$. -/
theorem rank_mono [LE P] [Fintype P] (e : FinLinearExtension P) {x y : P} (hxy : x ≤ y) :
    e.rank x ≤ e.rank y := e.rank_le_rank_iff.mpr (e.isLinearExtension.symm_le_of_le hxy)

/-- In a finite partial order $P$, $x < y$ implies $e.\mathrm{rank}\, x < e.\mathrm{rank}\, y$. -/
theorem rank_strictMono [PartialOrder P] [Fintype P] (e : FinLinearExtension P) {x y : P}
    (hxy : x < y) : e.rank x < e.rank y :=
  e.rank_lt_rank_iff.mpr (e.isLinearExtension.symm_lt_of_lt hxy)

end FinLinearExtension

private def finLinearExtensionIsoEquiv {P Q : Type*} [Preorder P] [Preorder Q]
    [Fintype P] [Fintype Q] (f : P ≃o Q) : FinLinearExtension P ≃ FinLinearExtension Q :=
  (finLinearExtensionEquivSubtype P).trans
    (f.linearExtensionEquiv.trans (finLinearExtensionEquivSubtype Q).symm)

private def finLinearExtensionOrderDualEquiv (P : Type*) [Preorder P] [Fintype P] :
    FinLinearExtension P ≃ FinLinearExtension Pᵒᵈ :=
  (finLinearExtensionEquivSubtype P).trans
    ((linearExtensionOrderDualEquiv P).trans (finLinearExtensionEquivSubtype Pᵒᵈ).symm)

private lemma val_finLinearExtensionIsoEquiv_symm {P Q : Type*} [Preorder P] [Preorder Q]
    [Fintype P] [Fintype Q] (f : P ≃o Q) (e : FinLinearExtension P) (x : P) :
    (((finLinearExtensionIsoEquiv f e).toEquiv).symm (f x) : ℕ) = (e.toEquiv.symm x : ℕ) := by
  let i : Fin (Fintype.card Q) := finCongr (Fintype.card_congr f.toEquiv) (e.toEquiv.symm x)
  have happly : (finLinearExtensionIsoEquiv f e).toEquiv i = f x := by
    simp [finLinearExtensionIsoEquiv, finLinearExtensionEquivSubtype, i]
  have hsymm := ((finLinearExtensionIsoEquiv f e).toEquiv).symm_apply_eq.mpr happly.symm
  simp [hsymm, i]

private lemma rank_finLinearExtensionIsoEquiv {P Q : Type*} [Preorder P] [Preorder Q]
    [Fintype P] [Fintype Q] (f : P ≃o Q) (e : FinLinearExtension P) (x : P) :
    FinLinearExtension.rank (finLinearExtensionIsoEquiv f e) (f x) = e.rank x := by
  rw [FinLinearExtension.rank_def, FinLinearExtension.rank_def, val_finLinearExtensionIsoEquiv_symm]

private lemma finLinearExtensionOrderDualEquiv_symm_toDual {P : Type*} [Preorder P] [Fintype P]
    (e : FinLinearExtension P) (x : P) :
    ((finLinearExtensionOrderDualEquiv P e).toEquiv).symm (OrderDual.toDual x) =
      (e.toEquiv.symm x).rev := by
  have happly : (finLinearExtensionOrderDualEquiv P e).toEquiv (e.toEquiv.symm x).rev =
      OrderDual.toDual x := by
    change (linearExtensionOrderDualEquiv P (finLinearExtensionEquivSubtype P e)).1
      (e.toEquiv.symm x).rev = OrderDual.toDual x
    simp [finLinearExtensionEquivSubtype]
  exact ((finLinearExtensionOrderDualEquiv P e).toEquiv).symm_apply_eq.mpr happly.symm

private lemma rank_finLinearExtensionOrderDualEquiv_add {P : Type*} [Preorder P] [Fintype P]
    (e : FinLinearExtension P) (x : P) :
    FinLinearExtension.rank (finLinearExtensionOrderDualEquiv P e) (OrderDual.toDual x) +
      e.rank x = Fintype.card P + 1 := by
  rw [FinLinearExtension.rank_def, FinLinearExtension.rank_def,
    finLinearExtensionOrderDualEquiv_symm_toDual, Fin.val_rev]
  have hlt : (e.toEquiv.symm x : ℕ) < Fintype.card P := (e.toEquiv.symm x).isLt
  omega

private lemma card_filter_equiv {α β : Type*} [Fintype α] [Fintype β] (φ : α ≃ β)
    (p : α → Prop) (q : β → Prop) [DecidablePred p] [DecidablePred q] (hφ : ∀ a, q (φ a) ↔ p a) :
    (Finset.univ.filter p).card = (Finset.univ.filter q).card :=
  Finset.card_bij (fun a _ ↦ φ a)
    (fun a ha ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hφ a).mpr (Finset.mem_filter.mp ha).2⟩)
    (fun _ _ _ _ h ↦ φ.injective h) fun b hb ↦ ⟨φ.symm b, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (hφ (φ.symm b)).mp (by simpa only [φ.apply_symm_apply] using (Finset.mem_filter.mp hb).2)⟩,
      φ.apply_symm_apply b⟩

end FinLinearExtension

/-! ### Precedence probabilities and balancing coefficients -/

section PrecedenceAndBalance

/-- The precedence probability $\mathbb{P}_P(x \prec y)$ in a uniform linear extension of $P$. -/
noncomputable def precProb (P : Type*) [LE P] [Fintype P] (x y : P) : ℝ :=
  ((Finset.univ.filter fun e : FinLinearExtension P ↦
    e.toEquiv.symm x < e.toEquiv.symm y).card : ℝ) /
    (Fintype.card (FinLinearExtension P) : ℝ)

/-- Definitional unfolding of `PaperLib.Order.precProb`. -/
theorem precProb_def (P : Type*) [LE P] [Fintype P] (x y : P) :
    precProb P x y =
      ((Finset.univ.filter fun e : FinLinearExtension P ↦
        e.toEquiv.symm x < e.toEquiv.symm y).card : ℝ) /
        (Fintype.card (FinLinearExtension P) : ℝ) := by rfl

/-- On a finite preorder $P$, `PaperLib.Order.precProb` has denominator
`(linearExtensionCount P : ℝ)`. -/
theorem precProb_eq_div_linearExtensionCount (P : Type*) [Preorder P] [Fintype P] (x y : P) :
    precProb P x y =
      ((Finset.univ.filter fun e : FinLinearExtension P ↦
        e.toEquiv.symm x < e.toEquiv.symm y).card : ℝ) /
        (linearExtensionCount P : ℝ) := by rw [precProb_def, card_finLinearExtension]

/-- An element never strictly precedes itself in any linear extension. -/
@[simp, grind =]
theorem precProb_self (P : Type*) [LE P] [Fintype P] (x : P) : precProb P x x = 0 := by
  simp [precProb_def]

/-- Precedence probabilities are nonnegative. -/
theorem precProb_nonneg (P : Type*) [LE P] [Fintype P] (x y : P) : 0 ≤ precProb P x y :=
  div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

/-- Precedence probabilities are at most $1$. -/
theorem precProb_le_one (P : Type*) [LE P] [Fintype P] (x y : P) : precProb P x y ≤ 1 := by
  rw [precProb_def]
  by_cases hc : Fintype.card (FinLinearExtension P) = 0
  · simp [hc]
  · rw [div_le_one (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hc))]
    exact_mod_cast Finset.card_filter_le Finset.univ _

/-- Distinct elements in a finite poset satisfy
$\mathbb{P}_P(x \prec y) + \mathbb{P}_P(y \prec x) = 1$. -/
theorem precProb_add_precProb_swap {P : Type*} [PartialOrder P] [Fintype P] {x y : P}
    (hxy : x ≠ y) : precProb P x y + precProb P y x = 1 := by
  classical
  rw [precProb_def, precProb_def, ← add_div]
  have hpos : (0 : ℝ) < (Fintype.card (FinLinearExtension P) : ℝ) :=
    Nat.cast_pos.mpr (card_finLinearExtension_pos P)
  let s₁ := Finset.univ.filter fun e : FinLinearExtension P ↦ e.toEquiv.symm x < e.toEquiv.symm y
  let s₂ := Finset.univ.filter fun e : FinLinearExtension P ↦ e.toEquiv.symm y < e.toEquiv.symm x
  have hdisj : Disjoint s₁ s₂ := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ lt_asymm h1 h2
  have hunion : s₁ ∪ s₂ = Finset.univ := by
    ext e; simp only [s₁, s₂, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      iff_true]
    exact lt_or_gt_of_ne (e.toEquiv.symm.injective.ne hxy)
  have hcard : (s₁.card : ℝ) + (s₂.card : ℝ) = (Fintype.card (FinLinearExtension P) : ℝ) := by
    exact_mod_cast (Finset.card_union_of_disjoint hdisj).symm.trans
      (by rw [hunion, Finset.card_univ])
  change ((s₁.card : ℝ) + (s₂.card : ℝ)) / (Fintype.card (FinLinearExtension P) : ℝ) = 1
  rw [hcard, div_self hpos.ne']

/-- If $x < y$ in a finite partial order $P$, then $\mathbb{P}_P(x \prec y) = 1$. -/
theorem precProb_eq_one_of_lt {P : Type*} [PartialOrder P] [Fintype P] {x y : P} (hxy : x < y) :
    precProb P x y = 1 := by
  rw [precProb_def, Finset.filter_eq_self.mpr fun e _ ↦ e.isLinearExtension.symm_lt_of_lt hxy,
    Finset.card_univ, div_self (Nat.cast_ne_zero.mpr (card_finLinearExtension_pos P).ne')]

/-- If $y \le x$ in $P$, then $\mathbb{P}_P(x \prec y) = 0$. -/
theorem precProb_eq_zero_of_le {P : Type*} [LE P] [Fintype P] {x y : P} (hyx : y ≤ x) :
    precProb P x y = 0 := by
  rw [precProb_def, Finset.filter_eq_empty_iff.mpr fun e _ ↦
    not_lt_of_ge (e.isLinearExtension.symm_le_of_le hyx)]
  simp

/-- Precedence probabilities are invariant under order isomorphisms of finite preorders. -/
theorem OrderIso.precProb_eq {P Q : Type*} [Preorder P] [Preorder Q]
    [Fintype P] [Fintype Q] (f : P ≃o Q) (x y : P) :
    precProb Q (f x) (f y) = precProb P x y := by
  rw [precProb_eq_div_linearExtensionCount, precProb_eq_div_linearExtensionCount,
    f.linearExtensionCount_eq]
  congr 2
  exact (card_filter_equiv (finLinearExtensionIsoEquiv f) _ _ fun e ↦ by
    simp only [Fin.lt_def, val_finLinearExtensionIsoEquiv_symm]).symm

/-- On the order dual $P^{\mathrm{op}}$, precedence probabilities reverse arguments. -/
@[simp, grind =]
theorem precProb_orderDual (P : Type*) [Preorder P] [Fintype P] (x y : P) :
    precProb Pᵒᵈ (OrderDual.toDual x) (OrderDual.toDual y) = precProb P y x := by
  rw [precProb_eq_div_linearExtensionCount, precProb_eq_div_linearExtensionCount,
    linearExtensionCount_orderDual]
  congr 2
  refine (card_filter_equiv (finLinearExtensionOrderDualEquiv P) _ _ fun e ↦ ?_).symm
  rw [finLinearExtensionOrderDualEquiv_symm_toDual, finLinearExtensionOrderDualEquiv_symm_toDual]
  exact Fin.rev_lt_rev

/-- The pairwise balancing coefficient
$\delta_P(x, y) = \min\{\mathbb{P}_P(x \prec y), \mathbb{P}_P(y \prec x)\}$. -/
noncomputable def pairBalance (P : Type*) [LE P] [Fintype P] (x y : P) : ℝ :=
  min (precProb P x y) (precProb P y x)

/-- Definitional unfolding of `PaperLib.Order.pairBalance`. -/
theorem pairBalance_def (P : Type*) [LE P] [Fintype P] (x y : P) :
    pairBalance P x y = min (precProb P x y) (precProb P y x) := by rfl

/-- An element has pairwise balancing coefficient $0$ with itself. -/
@[simp, grind =]
theorem pairBalance_self (P : Type*) [LE P] [Fintype P] (x : P) : pairBalance P x x = 0 := by
  simp [pairBalance_def]

/-- `PaperLib.Order.pairBalance` is symmetric in its two arguments. -/
theorem pairBalance_comm (P : Type*) [LE P] [Fintype P] (x y : P) :
    pairBalance P x y = pairBalance P y x := min_comm _ _

/-- Pairwise balancing coefficients are nonnegative. -/
theorem pairBalance_nonneg (P : Type*) [LE P] [Fintype P] (x y : P) : 0 ≤ pairBalance P x y :=
  le_min (precProb_nonneg P x y) (precProb_nonneg P y x)

/-- In a finite partial order $P$, every pair satisfies $\delta_P(x, y) \le 1 / 2$. -/
theorem pairBalance_le_half (P : Type*) [PartialOrder P] [Fintype P] (x y : P) :
    pairBalance P x y ≤ 1 / 2 := by
  by_cases hxy : x = y
  · subst hxy; norm_num [pairBalance_self]
  · rw [pairBalance_def]
    linarith [precProb_add_precProb_swap hxy, min_le_left (precProb P x y) (precProb P y x),
      min_le_right (precProb P x y) (precProb P y x)]

/-- Comparable elements with $x \le y$ have pairwise balancing coefficient $0$. -/
theorem pairBalance_eq_zero_of_le {P : Type*} [LE P] [Fintype P] {x y : P} (hxy : x ≤ y) :
    pairBalance P x y = 0 := by
  rw [pairBalance_def, precProb_eq_zero_of_le hxy, min_eq_right (precProb_nonneg P x y)]

/-- Comparable elements with $y \le x$ have pairwise balancing coefficient $0$. -/
theorem pairBalance_eq_zero_of_ge {P : Type*} [LE P] [Fintype P] {x y : P} (hyx : y ≤ x) :
    pairBalance P x y = 0 := by rw [pairBalance_comm, pairBalance_eq_zero_of_le hyx]

/-- Pairwise balancing coefficients are invariant under order isomorphisms of finite preorders. -/
theorem OrderIso.pairBalance_eq {P Q : Type*} [Preorder P] [Preorder Q]
    [Fintype P] [Fintype Q] (f : P ≃o Q) (x y : P) :
    pairBalance Q (f x) (f y) = pairBalance P x y := by
  simp only [pairBalance_def, OrderIso.precProb_eq]

/-- Pairwise balancing coefficients are invariant under order dualization. -/
@[simp, grind =]
theorem pairBalance_orderDual (P : Type*) [Preorder P] [Fintype P] (x y : P) :
    pairBalance Pᵒᵈ (OrderDual.toDual x) (OrderDual.toDual y) = pairBalance P x y := by
  rw [pairBalance_def, precProb_orderDual, precProb_orderDual, min_comm, pairBalance_def]

/-- Poset balancing coefficient $\delta(P) = \max_{x, y \in P} \delta_P(x, y)$ ($0$ if empty). -/
noncomputable def posetBalance (P : Type*) [LE P] [Fintype P] : ℝ :=
  if h : (Finset.univ : Finset (P × P)).Nonempty then
    Finset.univ.sup' h (fun p : P × P ↦ pairBalance P p.1 p.2)
  else 0

/-- Definitional unfolding of `PaperLib.Order.posetBalance`. -/
theorem posetBalance_def (P : Type*) [LE P] [Fintype P] :
    posetBalance P =
      if h : (Finset.univ : Finset (P × P)).Nonempty then
        Finset.univ.sup' h (fun p : P × P ↦ pairBalance P p.1 p.2)
      else 0 := by rfl

/-- An empty type has poset balancing coefficient $0$. -/
@[simp, grind =]
theorem posetBalance_of_isEmpty (P : Type*) [LE P] [Fintype P] [IsEmpty P] :
    posetBalance P = 0 := by simp [posetBalance_def]

/-- The poset balancing coefficient is nonnegative. -/
theorem posetBalance_nonneg (P : Type*) [LE P] [Fintype P] : 0 ≤ posetBalance P := by
  rw [posetBalance_def]; split_ifs with h
  · obtain ⟨p, hp⟩ := h
    exact (pairBalance_nonneg P p.1 p.2).trans
      (Finset.le_sup' (fun q : P × P ↦ pairBalance P q.1 q.2) hp)
  · exact le_rfl

/-- Every pair $(x, y) \in P \times P$ has $\delta_P(x, y) \le \delta(P)$. -/
theorem pairBalance_le_posetBalance (P : Type*) [LE P] [Fintype P] (x y : P) :
    pairBalance P x y ≤ posetBalance P := by
  have hne : (Finset.univ : Finset (P × P)).Nonempty := ⟨(x, y), Finset.mem_univ _⟩
  rw [posetBalance_def, dite_eq_left hne]
  exact Finset.le_sup' (fun p : P × P ↦ pairBalance P p.1 p.2) (Finset.mem_univ (x, y))

/-- On a nonempty finite type $P$, some pair $(x, y)$ attains `PaperLib.Order.posetBalance P`. -/
theorem exists_pairBalance_eq_posetBalance (P : Type*) [LE P] [Fintype P] [Nonempty P] :
    ∃ x y : P, pairBalance P x y = posetBalance P := by
  have hne : (Finset.univ : Finset (P × P)).Nonempty := Finset.univ_nonempty
  rw [posetBalance_def, dite_eq_left hne]
  obtain ⟨⟨x, y⟩, _, heq⟩ :=
    Finset.exists_mem_eq_sup' hne (fun p : P × P ↦ pairBalance P p.1 p.2)
  exact ⟨x, y, heq.symm⟩

/-- Upper-bound characterization of `PaperLib.Order.posetBalance` on a nonempty finite
type $P$. -/
theorem posetBalance_le_iff {P : Type*} [LE P] [Fintype P] [Nonempty P] {c : ℝ} :
    posetBalance P ≤ c ↔ ∀ x y : P, pairBalance P x y ≤ c := by
  have hne : (Finset.univ : Finset (P × P)).Nonempty := Finset.univ_nonempty
  rw [posetBalance_def, dite_eq_left hne, Finset.sup'_le_iff]
  exact ⟨fun h x y ↦ h (x, y) (Finset.mem_univ _), fun h p _ ↦ h p.1 p.2⟩

/-- Lower-bound characterization of `PaperLib.Order.posetBalance` on a nonempty finite
type $P$. -/
theorem le_posetBalance_iff {P : Type*} [LE P] [Fintype P] [Nonempty P] {c : ℝ} :
    c ≤ posetBalance P ↔ ∃ x y : P, c ≤ pairBalance P x y := by
  have hne : (Finset.univ : Finset (P × P)).Nonempty := Finset.univ_nonempty
  rw [posetBalance_def, dite_eq_left hne, Finset.le_sup'_iff]
  exact ⟨fun ⟨p, _, hp⟩ ↦ ⟨p.1, p.2, hp⟩, fun ⟨x, y, hxy⟩ ↦ ⟨(x, y), Finset.mem_univ _, hxy⟩⟩

/-- Unconditional upper bound criterion for `PaperLib.Order.posetBalance` (allowing $P$ to be
empty). -/
theorem posetBalance_le_of_forall {P : Type*} [LE P] [Fintype P] {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ x y : P, pairBalance P x y ≤ c) : posetBalance P ≤ c := by
  rw [posetBalance_def]; split_ifs with hne
  · exact Finset.sup'_le hne _ fun p _ ↦ h p.1 p.2
  · exact hc

/-- In a finite partial order $P$, $\delta(P) \le 1 / 2$. -/
theorem posetBalance_le_half (P : Type*) [PartialOrder P] [Fintype P] :
    posetBalance P ≤ 1 / 2 := posetBalance_le_of_forall (by norm_num) (pairBalance_le_half P)

/-- Every subsingleton type has poset balancing coefficient $0$. -/
@[simp, grind =]
theorem posetBalance_eq_zero_of_subsingleton (P : Type*) [LE P] [Fintype P] [Subsingleton P] :
    posetBalance P = 0 :=
  le_antisymm (posetBalance_le_of_forall le_rfl fun x y ↦ by
    rw [Subsingleton.elim x y, pairBalance_self]) (posetBalance_nonneg P)

/-- Every finite linear order has poset balancing coefficient $0$. -/
@[simp, grind =]
theorem posetBalance_eq_zero_of_linearOrder (P : Type*) [LinearOrder P] [Fintype P] :
    posetBalance P = 0 := by
  refine le_antisymm (posetBalance_le_of_forall le_rfl fun x y ↦ ?_) (posetBalance_nonneg P)
  rcases le_total x y with hxy | hyx
  · exact (pairBalance_eq_zero_of_le hxy).le
  · exact (pairBalance_eq_zero_of_ge hyx).le

/-- `PaperLib.Order.posetBalance` is invariant under order isomorphisms of finite preorders. -/
theorem OrderIso.posetBalance_eq {P Q : Type*} [Preorder P] [Preorder Q]
    [Fintype P] [Fintype Q] (f : P ≃o Q) : posetBalance P = posetBalance Q :=
  le_antisymm
    (posetBalance_le_of_forall (posetBalance_nonneg Q) fun x y ↦
      OrderIso.pairBalance_eq f x y ▸ pairBalance_le_posetBalance Q (f x) (f y))
    (posetBalance_le_of_forall (posetBalance_nonneg P) fun x y ↦
      OrderIso.pairBalance_eq f.symm x y ▸ pairBalance_le_posetBalance P (f.symm x) (f.symm y))

/-- `PaperLib.Order.posetBalance` is invariant under order dualization. -/
@[simp]
theorem posetBalance_orderDual (P : Type*) [Preorder P] [Fintype P] :
    posetBalance Pᵒᵈ = posetBalance P := by
  refine le_antisymm (posetBalance_le_of_forall (posetBalance_nonneg P) fun x y ↦ ?_)
    (posetBalance_le_of_forall (posetBalance_nonneg Pᵒᵈ) fun x y ↦
      pairBalance_orderDual P x y ▸
        pairBalance_le_posetBalance Pᵒᵈ (OrderDual.toDual x) (OrderDual.toDual y))
  obtain ⟨x', rfl⟩ := OrderDual.toDual.surjective x
  obtain ⟨y', rfl⟩ := OrderDual.toDual.surjective y
  exact pairBalance_orderDual P x' y' ▸ pairBalance_le_posetBalance P x' y'

end PrecedenceAndBalance

/-! ### Average linear-extension height -/

section AvgExtHeight

/-- Average 1-indexed height $h_P(x) = \frac{1}{e(P)} \sum_{e} \mathrm{rk}_e(x)$ of $x \in P$. -/
noncomputable def avgExtHeight (P : Type*) [LE P] [Fintype P] (x : P) : ℝ :=
  (∑ e : FinLinearExtension P, (e.rank x : ℝ)) / (Fintype.card (FinLinearExtension P) : ℝ)

/-- Definitional unfolding of `PaperLib.Order.avgExtHeight`. -/
theorem avgExtHeight_def (P : Type*) [LE P] [Fintype P] (x : P) :
    avgExtHeight P x =
      (∑ e : FinLinearExtension P, (e.rank x : ℝ)) / (Fintype.card (FinLinearExtension P) : ℝ) :=
  by rfl

/-- On a finite preorder $P$, `PaperLib.Order.avgExtHeight` has denominator
`(linearExtensionCount P : ℝ)`. -/
theorem avgExtHeight_eq_div_linearExtensionCount (P : Type*) [Preorder P] [Fintype P] (x : P) :
    avgExtHeight P x =
      (∑ e : FinLinearExtension P, (e.rank x : ℝ)) / (linearExtensionCount P : ℝ) := by
  rw [avgExtHeight_def, card_finLinearExtension]

/-- In a finite partial order $P$, every element has average height at least $1$. -/
theorem one_le_avgExtHeight (P : Type*) [PartialOrder P] [Fintype P] (x : P) :
    1 ≤ avgExtHeight P x := by
  rw [avgExtHeight_def, one_le_div (Nat.cast_pos.mpr (card_finLinearExtension_pos P))]
  calc
    (Fintype.card (FinLinearExtension P) : ℝ) = ∑ _ : FinLinearExtension P, (1 : ℝ) := by simp
    _ ≤ ∑ e : FinLinearExtension P, (e.rank x : ℝ) :=
      Finset.sum_le_sum fun e _ ↦ by exact_mod_cast e.one_le_rank x

/-- In a finite partial order $P$, every element has average height at most `Fintype.card P`. -/
theorem avgExtHeight_le_card (P : Type*) [PartialOrder P] [Fintype P] (x : P) :
    avgExtHeight P x ≤ Fintype.card P := by
  rw [avgExtHeight_def, div_le_iff₀ (Nat.cast_pos.mpr (card_finLinearExtension_pos P))]
  calc
    ∑ e : FinLinearExtension P, (e.rank x : ℝ) ≤
        ∑ _ : FinLinearExtension P, (Fintype.card P : ℝ) :=
      Finset.sum_le_sum fun e _ ↦ by exact_mod_cast e.rank_le_card x
    _ = (Fintype.card P : ℝ) * (Fintype.card (FinLinearExtension P) : ℝ) := by simp [mul_comm]

/-- `PaperLib.Order.avgExtHeight` is monotone with respect to $\le$. -/
theorem avgExtHeight_le_of_le {P : Type*} [LE P] [Fintype P] {x y : P} (hxy : x ≤ y) :
    avgExtHeight P x ≤ avgExtHeight P y :=
  div_le_div_of_nonneg_right
    (Finset.sum_le_sum fun e _ ↦ by exact_mod_cast e.rank_mono hxy) (Nat.cast_nonneg _)

/-- In a finite partial order $P$, strict comparability $x < y$ forces $h_P(x) + 1 \le h_P(y)$. -/
theorem avgExtHeight_add_one_le_of_lt {P : Type*} [PartialOrder P] [Fintype P] {x y : P}
    (hxy : x < y) : avgExtHeight P x + 1 ≤ avgExtHeight P y := by
  rw [avgExtHeight_def, avgExtHeight_def]
  have hpos : (0 : ℝ) < (Fintype.card (FinLinearExtension P) : ℝ) :=
    Nat.cast_pos.mpr (card_finLinearExtension_pos P)
  rw [div_add_one hpos.ne', div_le_div_iff_of_pos_right hpos]
  calc
    (∑ e : FinLinearExtension P, (e.rank x : ℝ)) + (Fintype.card (FinLinearExtension P) : ℝ) =
        ∑ e : FinLinearExtension P, ((e.rank x : ℝ) + 1) := by rw [Finset.sum_add_distrib]; simp
    _ ≤ ∑ e : FinLinearExtension P, (e.rank y : ℝ) :=
      Finset.sum_le_sum fun e _ ↦ by exact_mod_cast (e.rank_strictMono hxy : e.rank x + 1 ≤ _)

/-- Decomposition $h_P(x) = 1 + \sum_{y \in P} \mathbb{P}_P(y \prec x)$. -/
theorem avgExtHeight_eq_one_add_sum_precProb (P : Type*) [PartialOrder P] [Fintype P] (x : P) :
    avgExtHeight P x = 1 + ∑ y : P, precProb P y x := by
  have hne : (Fintype.card (FinLinearExtension P) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (card_finLinearExtension_pos P).ne'
  have hrank : ∀ e : FinLinearExtension P,
      (e.rank x : ℝ) = 1 + ∑ y : P, (if e.toEquiv.symm y < e.toEquiv.symm x then (1 : ℝ) else 0) :=
    fun e ↦ by
      have hfilt : (Finset.univ.filter fun i : Fin (Fintype.card P) ↦ i < e.toEquiv.symm x) =
          Finset.Iio (e.toEquiv.symm x) := by ext i; simp
      have hcard_p : (Finset.univ.filter fun y : P ↦ e.toEquiv.symm y < e.toEquiv.symm x).card =
          (e.toEquiv.symm x : ℕ) :=
        (card_filter_equiv e.toEquiv (fun i ↦ i < e.toEquiv.symm x)
          (fun y ↦ e.toEquiv.symm y < e.toEquiv.symm x) fun i ↦ by simp).symm.trans
            (by rw [hfilt, Fin.card_Iio])
      rw [FinLinearExtension.rank_def, Nat.cast_add, Nat.cast_one, add_comm _ (1 : ℝ),
        ← hcard_p, Finset.sum_boole]
  simp_rw [avgExtHeight_def, precProb_def, hrank, Finset.sum_add_distrib, div_eq_mul_inv,
    ← Finset.sum_mul]
  rw [Finset.sum_comm, add_mul, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
    mul_inv_cancel₀ hne]
  congr 1; congr 1; exact Finset.sum_congr rfl fun y _ ↦ Finset.sum_boole _ _

private lemma two_mul_sum_range_add_one (n : ℕ) :
    2 * ∑ i ∈ Finset.range n, (i + 1) = n * (n + 1) := by
  induction n with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, mul_add, ih]; ring

/-- Sum identity $\sum_{x \in P} h_P(x) = |P|(|P| + 1) / 2$ for a finite poset $P$. -/
theorem sum_avgExtHeight (P : Type*) [PartialOrder P] [Fintype P] :
    ∑ x : P, avgExtHeight P x = (Fintype.card P : ℝ) * ((Fintype.card P : ℝ) + 1) / 2 := by
  simp_rw [avgExtHeight_def, div_eq_mul_inv, ← Finset.sum_mul]; rw [Finset.sum_comm]
  have hne : (Fintype.card (FinLinearExtension P) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (card_finLinearExtension_pos P).ne'
  have hinner : ∀ e : FinLinearExtension P,
      ∑ x : P, (e.rank x : ℝ) = (Fintype.card P : ℝ) * ((Fintype.card P : ℝ) + 1) / 2 := fun e ↦ by
    rw [← Equiv.sum_comp e.toEquiv (fun x ↦ (e.rank x : ℝ))]
    have hsimp : ∑ i : Fin (Fintype.card P), (e.rank (e.toEquiv i) : ℝ) =
        ((∑ i ∈ Finset.range (Fintype.card P), (i + 1) : ℕ) : ℝ) := by
      rw [Nat.cast_sum, ← Fin.sum_univ_eq_sum_range (fun i ↦ ((i + 1 : ℕ) : ℝ))]
      exact Finset.sum_congr rfl fun i _ ↦ by simp [FinLinearExtension.rank_def]
    rw [hsimp]
    have hnat : (2 : ℝ) * ((∑ i ∈ Finset.range (Fintype.card P), (i + 1) : ℕ) : ℝ) =
        (Fintype.card P : ℝ) * ((Fintype.card P : ℝ) + 1) := by
      exact_mod_cast two_mul_sum_range_add_one (Fintype.card P)
    linarith
  simp_rw [hinner, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [mul_comm, inv_mul_cancel_left₀ hne]; ring

/-- `PaperLib.Order.avgExtHeight` is invariant under order isomorphisms of finite preorders. -/
theorem OrderIso.avgExtHeight_eq {P Q : Type*} [Preorder P] [Preorder Q]
    [Fintype P] [Fintype Q] (f : P ≃o Q) (x : P) : avgExtHeight Q (f x) = avgExtHeight P x := by
  rw [avgExtHeight_eq_div_linearExtensionCount, avgExtHeight_eq_div_linearExtensionCount,
    f.linearExtensionCount_eq]; congr 1
  rw [← Equiv.sum_comp (finLinearExtensionIsoEquiv f)]
  exact Finset.sum_congr rfl fun e _ ↦ by exact_mod_cast rank_finLinearExtensionIsoEquiv f e x

/-- Dual reflection $h_{P^{\mathrm{op}}}(x) = |P| + 1 - h_P(x)$ on a finite poset $P$. -/
@[simp, grind =]
theorem avgExtHeight_orderDual (P : Type*) [PartialOrder P] [Fintype P] (x : P) :
    avgExtHeight Pᵒᵈ (OrderDual.toDual x) = (Fintype.card P : ℝ) + 1 - avgExtHeight P x := by
  have hne : (Fintype.card (FinLinearExtension P) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (card_finLinearExtension_pos P).ne'
  rw [avgExtHeight_eq_div_linearExtensionCount, avgExtHeight_eq_div_linearExtensionCount,
    linearExtensionCount_orderDual, ← card_finLinearExtension,
    ← Equiv.sum_comp (finLinearExtensionOrderDualEquiv P)]
  have hterm : ∀ e : FinLinearExtension P,
      ((FinLinearExtension.rank (finLinearExtensionOrderDualEquiv P e)
        (OrderDual.toDual x) : ℕ) : ℝ) = (Fintype.card P : ℝ) + 1 - (e.rank x : ℝ) := fun e ↦ by
    have hadd : ((FinLinearExtension.rank (finLinearExtensionOrderDualEquiv P e)
        (OrderDual.toDual x) : ℕ) : ℝ) + (e.rank x : ℝ) = (Fintype.card P : ℝ) + 1 := by
      exact_mod_cast rank_finLinearExtensionOrderDualEquiv_add e x
    linarith
  simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [sub_div, mul_div_cancel_left₀ _ hne]

/-- A least element ($x \le y$ for all $y \in P$) in a finite poset $P$ has average height $1$. -/
theorem avgExtHeight_eq_one_of_forall_le {P : Type*} [PartialOrder P] [Fintype P] {x : P}
    (hx : ∀ y : P, x ≤ y) : avgExtHeight P x = 1 := by
  have h0 : 0 < Fintype.card P := Fintype.card_pos_iff.mpr ⟨x⟩
  have hne : (Fintype.card (FinLinearExtension P) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (card_finLinearExtension_pos P).ne'
  have hrank : ∀ e : FinLinearExtension P, e.rank x = 1 := fun e ↦ by
    have hsymm : e.toEquiv.symm x = ⟨0, h0⟩ :=
      e.toEquiv.symm_apply_eq.mpr (e.isLinearExtension.apply_zero_eq_of_forall_le hx h0).symm
    simp [FinLinearExtension.rank_def, hsymm]
  rw [avgExtHeight_def]
  simp_rw [hrank, Nat.cast_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  exact div_self hne

/-- A greatest element ($y \le x$ for all $y \in P$) has average height `Fintype.card P`. -/
theorem avgExtHeight_eq_card_of_forall_ge {P : Type*} [PartialOrder P] [Fintype P] {x : P}
    (hx : ∀ y : P, y ≤ x) : avgExtHeight P x = Fintype.card P := by
  have hdual := avgExtHeight_eq_one_of_forall_le (P := Pᵒᵈ) (x := OrderDual.toDual x)
    fun y ↦ hx (OrderDual.ofDual y)
  rw [avgExtHeight_orderDual] at hdual; linarith

end AvgExtHeight

/-! ### Incomparability degrees -/

section IncompDeg

/-- The incomparability degree $\pi_P(x)$ of $x \in P$: the number of elements $y \in P$
incomparable to $x$. -/
noncomputable def incompDeg (P : Type*) [LE P] (x : P) : ℕ :=
  {y : P | ¬(x ≤ y) ∧ ¬(y ≤ x)}.ncard

/-- Definitional unfolding of `PaperLib.Order.incompDeg`. -/
theorem incompDeg_def (P : Type*) [LE P] (x : P) :
    incompDeg P x = {y : P | ¬(x ≤ y) ∧ ¬(y ≤ x)}.ncard := by rfl

/-- The maximum incomparability degree $\pi(P) = \max_{x \in P} \pi_P(x)$ (`0` when $P$ is
empty). -/
noncomputable def maxIncompDeg (P : Type*) [LE P] [Fintype P] : ℕ :=
  (Finset.univ : Finset P).sup (incompDeg P)

/-- Definitional unfolding of `PaperLib.Order.maxIncompDeg`. -/
theorem maxIncompDeg_def (P : Type*) [LE P] [Fintype P] :
    maxIncompDeg P = (Finset.univ : Finset P).sup (incompDeg P) := by rfl

/-- An empty type has maximum incomparability degree $0$. -/
@[simp, grind =]
theorem maxIncompDeg_of_isEmpty (P : Type*) [LE P] [Fintype P] [IsEmpty P] :
    maxIncompDeg P = 0 := by simp [maxIncompDeg_def]

/-- In a finite preorder $P$, every element is comparable to itself, so $\pi_P(x) \le |P| - 1$. -/
theorem incompDeg_le_card_sub_one (P : Type*) [Preorder P] [Fintype P] (x : P) :
    incompDeg P x ≤ Fintype.card P - 1 := by
  rw [incompDeg_def]
  have hsub : {y : P | ¬(x ≤ y) ∧ ¬(y ≤ x)} ⊆ ({x} : Set P)ᶜ :=
    fun y hy hmem ↦ hy.1 ((Set.mem_singleton_iff.mp hmem) ▸ le_rfl)
  calc
    {y : P | ¬(x ≤ y) ∧ ¬(y ≤ x)}.ncard ≤ (({x} : Set P)ᶜ).ncard :=
      Set.ncard_le_ncard hsub (Set.toFinite _)
    _ = Fintype.card P - 1 := by
      rw [Set.ncard_compl ({x} : Set P), Set.ncard_singleton, Nat.card_eq_fintype_card]

/-- Every element $x \in P$ has `incompDeg P x ≤ maxIncompDeg P`. -/
theorem incompDeg_le_maxIncompDeg (P : Type*) [LE P] [Fintype P] (x : P) :
    incompDeg P x ≤ maxIncompDeg P :=
  Finset.le_sup (f := incompDeg P) (Finset.mem_univ x)

/-- Upper-bound characterization of `PaperLib.Order.maxIncompDeg`. -/
theorem maxIncompDeg_le_iff {P : Type*} [LE P] [Fintype P] {d : ℕ} :
    maxIncompDeg P ≤ d ↔ ∀ x : P, incompDeg P x ≤ d :=
  Finset.sup_le_iff.trans ⟨fun h x ↦ h x (Finset.mem_univ x), fun h x _ ↦ h x⟩

/-- On a nonempty finite type $P$, some element attains `PaperLib.Order.maxIncompDeg P`. -/
theorem exists_incompDeg_eq_maxIncompDeg (P : Type*) [LE P] [Fintype P] [Nonempty P] :
    ∃ x : P, incompDeg P x = maxIncompDeg P :=
  let ⟨x, _, hx⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty (incompDeg P)
  ⟨x, hx.symm⟩

/-- In a finite preorder $P$, `maxIncompDeg P ≤ Fintype.card P - 1`. -/
theorem maxIncompDeg_le_card_sub_one (P : Type*) [Preorder P] [Fintype P] :
    maxIncompDeg P ≤ Fintype.card P - 1 :=
  maxIncompDeg_le_iff.mpr (incompDeg_le_card_sub_one P)

/-- `PaperLib.Order.incompDeg` is invariant under order isomorphisms. -/
theorem OrderIso.incompDeg_eq {P Q : Type*} [LE P] [LE Q]
    (f : P ≃o Q) (x : P) : incompDeg Q (f x) = incompDeg P x := by
  rw [incompDeg_def, incompDeg_def]
  have himg : f '' {y : P | ¬(x ≤ y) ∧ ¬(y ≤ x)} = {z : Q | ¬(f x ≤ z) ∧ ¬(z ≤ f x)} := by
    ext z
    refine ⟨fun ⟨y, hy, hyz⟩ ↦ hyz ▸ ⟨mt f.le_iff_le.mp hy.1, mt f.le_iff_le.mp hy.2⟩, fun hz ↦
      ⟨f.symm z, ⟨fun h ↦ hz.1 (by simpa only [f.apply_symm_apply] using f.le_iff_le.mpr h),
        fun h ↦ hz.2 (by simpa only [f.apply_symm_apply] using f.le_iff_le.mpr h)⟩,
        f.apply_symm_apply z⟩⟩
  rw [← himg, Set.ncard_image_of_injective _ f.injective]

/-- `PaperLib.Order.maxIncompDeg` is invariant under order isomorphisms. -/
theorem OrderIso.maxIncompDeg_eq {P Q : Type*} [LE P] [LE Q] [Fintype P] [Fintype Q]
    (f : P ≃o Q) : maxIncompDeg P = maxIncompDeg Q :=
  le_antisymm
    (maxIncompDeg_le_iff.mpr fun x ↦ OrderIso.incompDeg_eq f x ▸ incompDeg_le_maxIncompDeg Q (f x))
    (maxIncompDeg_le_iff.mpr fun y ↦
      OrderIso.incompDeg_eq f.symm y ▸ incompDeg_le_maxIncompDeg P (f.symm y))

/-- `PaperLib.Order.incompDeg` is invariant under order dualization. -/
@[simp, grind =]
theorem incompDeg_orderDual (P : Type*) [LE P] (x : P) :
    incompDeg Pᵒᵈ (OrderDual.toDual x) = incompDeg P x := by
  rw [incompDeg_def, incompDeg_def]
  have hset : {y : Pᵒᵈ | ¬(OrderDual.toDual x ≤ y) ∧ ¬(y ≤ OrderDual.toDual x)} =
      OrderDual.toDual '' {y : P | ¬(x ≤ y) ∧ ¬(y ≤ x)} := by
    ext y; obtain ⟨y', rfl⟩ := OrderDual.toDual.surjective y; simp [and_comm]
  rw [hset, Set.ncard_image_of_injective _ OrderDual.toDual.injective]

/-- `PaperLib.Order.maxIncompDeg` is invariant under order dualization. -/
@[simp]
theorem maxIncompDeg_orderDual (P : Type*) [LE P] [Fintype P] :
    maxIncompDeg Pᵒᵈ = maxIncompDeg P := by
  refine le_antisymm (maxIncompDeg_le_iff.mpr fun x ↦ ?_)
    (maxIncompDeg_le_iff.mpr fun x ↦
      incompDeg_orderDual P x ▸ incompDeg_le_maxIncompDeg Pᵒᵈ (OrderDual.toDual x))
  obtain ⟨x', rfl⟩ := OrderDual.toDual.surjective x
  exact incompDeg_orderDual P x' ▸ incompDeg_le_maxIncompDeg P x'

/-- If a finite preorder (in particular, a finite partial order) has `posetWidth P ≤ 1`, then
`maxIncompDeg P = 0`. -/
theorem maxIncompDeg_eq_zero_of_posetWidth_le_one {P : Type*} [Preorder P] [Fintype P]
    (hw : posetWidth P ≤ 1) : maxIncompDeg P = 0 := by
  classical
  refine Nat.eq_zero_of_le_zero (maxIncompDeg_le_iff.mpr fun x ↦ ?_)
  by_contra hpos
  have hne0 : {y : P | ¬(x ≤ y) ∧ ¬(y ≤ x)}.ncard ≠ 0 := by rw [← incompDeg_def]; omega
  obtain ⟨y, hy⟩ := Set.nonempty_of_ncard_ne_zero hne0
  have hxy : x ≠ y := fun h ↦ hy.1 (h ▸ le_rfl)
  have hA : IsAntichain (· ≤ ·) (({x, y} : Finset P) : Set P) := by
    intro a ha b hb hab
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact (hab rfl).elim
    · exact hy.1
    · exact hy.2
    · exact (hab rfl).elim
  have hle := card_le_posetWidth_of_isAntichain hA
  rw [Finset.card_pair hxy] at hle
  omega

end IncompDeg

/-! ### Ordinal-sum decompositions of balancing, width, and incomparability -/

section LexSumDecompositions

private noncomputable def lexSumLinearExtensionFwd (P Q : Type*) [PartialOrder P] [PartialOrder Q]
    [Fintype P] [Fintype Q] (e : FinLinearExtension P × FinLinearExtension Q) :
    FinLinearExtension (P ⊕ₗ Q) :=
  have hc : Fintype.card (P ⊕ₗ Q) = Fintype.card P + Fintype.card Q := Fintype.card_sum
  ⟨{ toFun := fun i ↦
       if h : (i : ℕ) < Fintype.card P then toLex (Sum.inl (e.1.toEquiv ⟨(i : ℕ), h⟩))
       else toLex (Sum.inr (e.2.toEquiv ⟨(i : ℕ) - Fintype.card P, by have := i.isLt; omega⟩))
     invFun := fun x ↦ match ofLex x with
       | Sum.inl p => ⟨(e.1.toEquiv.symm p : ℕ), by have := (e.1.toEquiv.symm p).isLt; omega⟩
       | Sum.inr q =>
         ⟨Fintype.card P + (e.2.toEquiv.symm q : ℕ), by have := (e.2.toEquiv.symm q).isLt; omega⟩
     left_inv := fun i ↦ by
       by_cases h : (i : ℕ) < Fintype.card P
       · ext; simp [h]
       · ext; simp [h]; omega
     right_inv := fun x ↦ by
       obtain ⟨p | q, rfl⟩ := toLex.surjective x
       · simp [(e.1.toEquiv.symm p).isLt]
       · simp [show ¬ (Fintype.card P + (e.2.toEquiv.symm q : ℕ) < Fintype.card P) by omega] }, by
    rw [Equiv.isLinearExtension_iff_monotone_symm]
    intro x y hxy
    obtain ⟨p₁ | q₁, rfl⟩ := toLex.surjective x <;> obtain ⟨p₂ | q₂, rfl⟩ := toLex.surjective y
    · exact Fin.le_def.mpr (Fin.le_def.mp
        (e.1.isLinearExtension.symm_le_of_le (Sum.Lex.inl_le_inl_iff.mp hxy)))
    · exact Fin.le_def.mpr (Nat.lt_of_lt_of_le (e.1.toEquiv.symm p₁).isLt (Nat.le_add_right _ _)).le
    · exact (Sum.lex_inr_inl hxy).elim
    · exact Fin.le_def.mpr (Nat.add_le_add_left
        (Fin.le_def.mp (e.2.isLinearExtension.symm_le_of_le (Sum.Lex.inr_le_inr_iff.mp hxy))) _)⟩

/-- Concatenation bijection between `FinLinearExtension P × FinLinearExtension Q` and
`FinLinearExtension (P ⊕ₗ Q)`. -/
noncomputable def lexSumFinLinearExtensionEquiv (P Q : Type*) [PartialOrder P] [PartialOrder Q]
    [Fintype P] [Fintype Q] :
    FinLinearExtension P × FinLinearExtension Q ≃ FinLinearExtension (P ⊕ₗ Q) := by
  have hinj : Function.Injective (lexSumLinearExtensionFwd P Q) := by
    rintro ⟨eP₁, eQ₁⟩ ⟨eP₂, eQ₂⟩ heq
    refine Prod.ext (FinLinearExtension.ext (Equiv.symm_bijective.injective ?_))
      (FinLinearExtension.ext (Equiv.symm_bijective.injective ?_))
    · ext p; exact congrArg (fun e : FinLinearExtension (P ⊕ₗ Q) ↦
        (e.toEquiv.symm (toLex (Sum.inl p)) : ℕ)) heq
    · ext q; exact Nat.add_left_cancel (congrArg (fun e : FinLinearExtension (P ⊕ₗ Q) ↦
        (e.toEquiv.symm (toLex (Sum.inr q)) : ℕ)) heq)
  have hcard : Fintype.card (FinLinearExtension P × FinLinearExtension Q) =
      Fintype.card (FinLinearExtension (P ⊕ₗ Q)) := by
    rw [Fintype.card_prod, card_finLinearExtension, card_finLinearExtension,
      card_finLinearExtension, linearExtensionCount_lexSum]
  exact Equiv.ofBijective (lexSumLinearExtensionFwd P Q)
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, hcard⟩)

private lemma val_lexSumFinLinearExtensionEquiv_inl {P Q : Type*} [PartialOrder P]
    [PartialOrder Q] [Fintype P] [Fintype Q]
    (e : FinLinearExtension P × FinLinearExtension Q) (p : P) :
    ((lexSumFinLinearExtensionEquiv P Q e).toEquiv.symm (toLex (Sum.inl p)) : ℕ) =
      (e.1.toEquiv.symm p : ℕ) := rfl

private lemma val_lexSumFinLinearExtensionEquiv_inr {P Q : Type*} [PartialOrder P]
    [PartialOrder Q] [Fintype P] [Fintype Q]
    (e : FinLinearExtension P × FinLinearExtension Q) (q : Q) :
    ((lexSumFinLinearExtensionEquiv P Q e).toEquiv.symm (toLex (Sum.inr q)) : ℕ) =
      Fintype.card P + (e.2.toEquiv.symm q : ℕ) := rfl

/-- Rank of elements under `PaperLib.Order.lexSumFinLinearExtensionEquiv`. -/
theorem lexSumFinLinearExtensionEquiv_apply {P Q : Type*} [PartialOrder P] [PartialOrder Q]
    [Fintype P] [Fintype Q] (e : FinLinearExtension P × FinLinearExtension Q) (x : P ⊕ₗ Q) :
    (lexSumFinLinearExtensionEquiv P Q e).rank x = match ofLex x with
      | Sum.inl p => e.1.rank p
      | Sum.inr q => Fintype.card P + e.2.rank q := by
  obtain ⟨p | q, rfl⟩ := toLex.surjective x
  · simp only [FinLinearExtension.rank_def, ofLex_toLex, val_lexSumFinLinearExtensionEquiv_inl]
  · simp only [FinLinearExtension.rank_def, ofLex_toLex, val_lexSumFinLinearExtensionEquiv_inr,
      add_assoc]

/-- Precedence probabilities on the left summand of $P \oplus_{\mathrm{lex}} Q$ agree with $P$. -/
@[simp, grind =]
theorem precProb_lexSum_inl (P Q : Type*) [PartialOrder P] [PartialOrder Q]
    [Fintype P] [Fintype Q] (x y : P) :
    precProb (P ⊕ₗ Q) (toLex (Sum.inl x)) (toLex (Sum.inl y)) = precProb P x y := by
  have hQ : (0 : ℝ) < (Fintype.card (FinLinearExtension Q) : ℝ) :=
    Nat.cast_pos.mpr (card_finLinearExtension_pos Q)
  rw [precProb_def, precProb_def]
  have hdenom : Fintype.card (FinLinearExtension (P ⊕ₗ Q)) =
      Fintype.card (FinLinearExtension P) * Fintype.card (FinLinearExtension Q) := by
    rw [card_finLinearExtension, card_finLinearExtension, card_finLinearExtension,
      linearExtensionCount_lexSum]
  have hnum : (Finset.univ.filter fun e : FinLinearExtension (P ⊕ₗ Q) ↦
        e.toEquiv.symm (toLex (Sum.inl x)) < e.toEquiv.symm (toLex (Sum.inl y))).card =
      (Finset.univ.filter fun eP : FinLinearExtension P ↦
          eP.toEquiv.symm x < eP.toEquiv.symm y).card *
        Fintype.card (FinLinearExtension Q) := by
    rw [← card_filter_equiv (lexSumFinLinearExtensionEquiv P Q)
      (fun e ↦ e.1.toEquiv.symm x < e.1.toEquiv.symm y) _ fun e ↦ by
        simp only [Fin.lt_def, val_lexSumFinLinearExtensionEquiv_inl]]
    have hprod : (Finset.univ.filter fun e : FinLinearExtension P × FinLinearExtension Q ↦
        e.1.toEquiv.symm x < e.1.toEquiv.symm y) =
        (Finset.univ.filter fun eP : FinLinearExtension P ↦
            eP.toEquiv.symm x < eP.toEquiv.symm y) ×ˢ
          (Finset.univ : Finset (FinLinearExtension Q)) := by ext ⟨_, _⟩; simp
    rw [hprod, Finset.card_product, Finset.card_univ]
  rw [hdenom, hnum, Nat.cast_mul, Nat.cast_mul, mul_div_mul_right _ _ hQ.ne']

/-- Precedence probabilities on the right summand of $P \oplus_{\mathrm{lex}} Q$ agree with $Q$. -/
@[simp, grind =]
theorem precProb_lexSum_inr (P Q : Type*) [PartialOrder P] [PartialOrder Q]
    [Fintype P] [Fintype Q] (x y : Q) :
    precProb (P ⊕ₗ Q) (toLex (Sum.inr x)) (toLex (Sum.inr y)) = precProb Q x y := by
  have hP : (0 : ℝ) < (Fintype.card (FinLinearExtension P) : ℝ) :=
    Nat.cast_pos.mpr (card_finLinearExtension_pos P)
  rw [precProb_def, precProb_def]
  have hdenom : Fintype.card (FinLinearExtension (P ⊕ₗ Q)) =
      Fintype.card (FinLinearExtension P) * Fintype.card (FinLinearExtension Q) := by
    rw [card_finLinearExtension, card_finLinearExtension, card_finLinearExtension,
      linearExtensionCount_lexSum]
  have hnum : (Finset.univ.filter fun e : FinLinearExtension (P ⊕ₗ Q) ↦
        e.toEquiv.symm (toLex (Sum.inr x)) < e.toEquiv.symm (toLex (Sum.inr y))).card =
      Fintype.card (FinLinearExtension P) *
        (Finset.univ.filter fun eQ : FinLinearExtension Q ↦
          eQ.toEquiv.symm x < eQ.toEquiv.symm y).card := by
    rw [← card_filter_equiv (lexSumFinLinearExtensionEquiv P Q)
      (fun e ↦ e.2.toEquiv.symm x < e.2.toEquiv.symm y) _ fun e ↦ by
        simp only [Fin.lt_def, val_lexSumFinLinearExtensionEquiv_inr, Nat.add_lt_add_iff_left]]
    have hprod : (Finset.univ.filter fun e : FinLinearExtension P × FinLinearExtension Q ↦
        e.2.toEquiv.symm x < e.2.toEquiv.symm y) =
        (Finset.univ : Finset (FinLinearExtension P)) ×ˢ
          (Finset.univ.filter fun eQ : FinLinearExtension Q ↦
            eQ.toEquiv.symm x < eQ.toEquiv.symm y) := by
      ext ⟨_, _⟩; simp
    rw [hprod, Finset.card_product, Finset.card_univ]
  rw [hdenom, hnum, Nat.cast_mul, Nat.cast_mul, mul_div_mul_left _ _ hP.ne']

/-- Pairwise balance on the left summand of $P \oplus_{\mathrm{lex}} Q$ agrees with $P$. -/
@[simp, grind =]
theorem pairBalance_lexSum_inl (P Q : Type*) [PartialOrder P] [PartialOrder Q]
    [Fintype P] [Fintype Q] (x y : P) :
    pairBalance (P ⊕ₗ Q) (toLex (Sum.inl x)) (toLex (Sum.inl y)) = pairBalance P x y := by
  simp [pairBalance_def]

/-- Pairwise balance on the right summand of $P \oplus_{\mathrm{lex}} Q$ agrees with $Q$. -/
@[simp, grind =]
theorem pairBalance_lexSum_inr (P Q : Type*) [PartialOrder P] [PartialOrder Q]
    [Fintype P] [Fintype Q] (x y : Q) :
    pairBalance (P ⊕ₗ Q) (toLex (Sum.inr x)) (toLex (Sum.inr y)) = pairBalance Q x y := by
  simp [pairBalance_def]

/-- Mixed pairs `(inl p, inr q)` in $P \oplus_{\mathrm{lex}} Q$ have pairwise balance $0$. -/
@[simp, grind =]
theorem pairBalance_lexSum_inl_inr (P Q : Type*) [LE P] [LE Q] [Fintype P] [Fintype Q]
    (p : P) (q : Q) : pairBalance (P ⊕ₗ Q) (toLex (Sum.inl p)) (toLex (Sum.inr q)) = 0 :=
  pairBalance_eq_zero_of_le (Sum.Lex.sep p q)

/-- Mixed pairs `(inr q, inl p)` in $P \oplus_{\mathrm{lex}} Q$ have pairwise balance $0$. -/
@[simp, grind =]
theorem pairBalance_lexSum_inr_inl (P Q : Type*) [LE P] [LE Q] [Fintype P] [Fintype Q]
    (q : Q) (p : P) : pairBalance (P ⊕ₗ Q) (toLex (Sum.inr q)) (toLex (Sum.inl p)) = 0 :=
  pairBalance_eq_zero_of_ge (Sum.Lex.sep p q)

/-- `PaperLib.Order.posetBalance` of $P \oplus_{\mathrm{lex}} Q$ equals
$\max(\delta(P), \delta(Q))$. -/
@[simp]
theorem posetBalance_lexSum (P Q : Type*) [PartialOrder P] [PartialOrder Q]
    [Fintype P] [Fintype Q] :
    posetBalance (P ⊕ₗ Q) = max (posetBalance P) (posetBalance Q) := by
  refine le_antisymm ?_ (max_le
    (posetBalance_le_of_forall (posetBalance_nonneg (P ⊕ₗ Q)) fun p₁ p₂ ↦
      pairBalance_lexSum_inl P Q p₁ p₂ ▸ pairBalance_le_posetBalance (P ⊕ₗ Q) _ _)
    (posetBalance_le_of_forall (posetBalance_nonneg (P ⊕ₗ Q)) fun q₁ q₂ ↦
      pairBalance_lexSum_inr P Q q₁ q₂ ▸ pairBalance_le_posetBalance (P ⊕ₗ Q) _ _))
  refine posetBalance_le_of_forall (le_max_of_le_left (posetBalance_nonneg P)) fun x y ↦ ?_
  obtain ⟨p₁ | q₁, rfl⟩ := toLex.surjective x <;> obtain ⟨p₂ | q₂, rfl⟩ := toLex.surjective y
  · exact pairBalance_lexSum_inl P Q p₁ p₂ ▸
      (pairBalance_le_posetBalance P p₁ p₂).trans (le_max_left _ _)
  · rw [pairBalance_lexSum_inl_inr]; exact le_max_of_le_left (posetBalance_nonneg P)
  · rw [pairBalance_lexSum_inr_inl]; exact le_max_of_le_left (posetBalance_nonneg P)
  · exact pairBalance_lexSum_inr P Q q₁ q₂ ▸
      (pairBalance_le_posetBalance Q q₁ q₂).trans (le_max_right _ _)

/-- The poset width of $P \oplus_{\mathrm{lex}} Q$ equals $\max(w(P), w(Q))$. -/
@[simp]
theorem posetWidth_lexSum (P Q : Type*) [Preorder P] [Preorder Q] [Fintype P] [Fintype Q] :
    posetWidth (P ⊕ₗ Q) = max (posetWidth P) (posetWidth Q) := by
  classical
  let embP : P ↪ P ⊕ₗ Q := ⟨fun p ↦ toLex (Sum.inl p), fun _ _ h ↦ Sum.inl.inj (ofLex.injective h)⟩
  let embQ : Q ↪ P ⊕ₗ Q := ⟨fun q ↦ toLex (Sum.inr q), fun _ _ h ↦ Sum.inr.inj (ofLex.injective h)⟩
  refine le_antisymm (posetWidth_le_iff.mpr fun A hA ↦ ?_) (max_le ?_ ?_)
  · by_cases hP : ∃ p : P, embP p ∈ A
    · obtain ⟨p₀, hp₀⟩ := hP
      have hnoQ : ∀ q : Q, embQ q ∉ A :=
        fun q hq ↦ hA hp₀ hq (fun h ↦ Sum.inl_ne_inr (ofLex.injective h)) (Sum.Lex.sep p₀ q)
      let B : Finset P := Finset.univ.filter fun p ↦ embP p ∈ A
      have hB : IsAntichain (· ≤ ·) (B : Set P) := fun p₁ hp₁ p₂ hp₂ hne hle ↦
        hA (Finset.mem_filter.mp hp₁).2 (Finset.mem_filter.mp hp₂).2
          (embP.injective.ne hne) (Sum.Lex.inl hle)
      have hsub : A ⊆ B.map embP := fun x hx ↦ by
        obtain ⟨p | q, rfl⟩ := toLex.surjective x
        · exact Finset.mem_map.mpr ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ p, hx⟩, rfl⟩
        · exact (hnoQ q hx).elim
      exact (Finset.card_le_card hsub).trans ((Finset.card_map embP).trans_le
        ((card_le_posetWidth_of_isAntichain hB).trans (le_max_left _ _)))
    · push Not at hP
      let B : Finset Q := Finset.univ.filter fun q ↦ embQ q ∈ A
      have hB : IsAntichain (· ≤ ·) (B : Set Q) := fun q₁ hq₁ q₂ hq₂ hne hle ↦
        hA (Finset.mem_filter.mp hq₁).2 (Finset.mem_filter.mp hq₂).2
          (embQ.injective.ne hne) (Sum.Lex.inr hle)
      have hsub : A ⊆ B.map embQ := fun x hx ↦ by
        obtain ⟨p | q, rfl⟩ := toLex.surjective x
        · exact (hP p hx).elim
        · exact Finset.mem_map.mpr ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_univ q, hx⟩, rfl⟩
      exact (Finset.card_le_card hsub).trans ((Finset.card_map embQ).trans_le
        ((card_le_posetWidth_of_isAntichain hB).trans (le_max_right _ _)))
  · refine posetWidth_le_iff.mpr fun A hA ↦ ?_
    simpa using card_le_posetWidth_of_isAntichain (A := A.map embP) fun x hx y hy hne hle ↦ by
      obtain ⟨p₁, hp₁, rfl⟩ := Finset.mem_map.mp hx; obtain ⟨p₂, hp₂, rfl⟩ := Finset.mem_map.mp hy
      exact hA hp₁ hp₂ (fun h ↦ hne (congrArg embP h)) (Sum.Lex.inl_le_inl_iff.mp hle)
  · refine posetWidth_le_iff.mpr fun A hA ↦ ?_
    simpa using card_le_posetWidth_of_isAntichain (A := A.map embQ) fun x hx y hy hne hle ↦ by
      obtain ⟨q₁, hq₁, rfl⟩ := Finset.mem_map.mp hx; obtain ⟨q₂, hq₂, rfl⟩ := Finset.mem_map.mp hy
      exact hA hq₁ hq₂ (fun h ↦ hne (congrArg embQ h)) (Sum.Lex.inr_le_inr_iff.mp hle)

/-- Incomparability degree of a left element in $P \oplus_{\mathrm{lex}} Q$. -/
@[simp, grind =]
theorem incompDeg_lexSum_inl (P Q : Type*) [LE P] [LE Q] (p : P) :
    incompDeg (P ⊕ₗ Q) (toLex (Sum.inl p)) = incompDeg P p := by
  rw [incompDeg_def, incompDeg_def]
  let emb : P → P ⊕ₗ Q := fun p' ↦ toLex (Sum.inl p')
  have hinj : Function.Injective emb := fun _ _ h ↦ Sum.inl.inj (ofLex.injective h)
  have hset : {y : P ⊕ₗ Q | ¬(toLex (Sum.inl p) ≤ y) ∧ ¬(y ≤ toLex (Sum.inl p))} =
      emb '' {p' : P | ¬(p ≤ p') ∧ ¬(p' ≤ p)} := by
    ext y; obtain ⟨p' | q', rfl⟩ := toLex.surjective y
    · simp [emb]
    · simp [emb, Sum.Lex.sep p q']
  rw [hset, Set.ncard_image_of_injective _ hinj]

/-- Incomparability degree of a right element in $P \oplus_{\mathrm{lex}} Q$. -/
@[simp, grind =]
theorem incompDeg_lexSum_inr (P Q : Type*) [LE P] [LE Q] (q : Q) :
    incompDeg (P ⊕ₗ Q) (toLex (Sum.inr q)) = incompDeg Q q := by
  rw [incompDeg_def, incompDeg_def]
  let emb : Q → P ⊕ₗ Q := fun q' ↦ toLex (Sum.inr q')
  have hinj : Function.Injective emb := fun _ _ h ↦ Sum.inr.inj (ofLex.injective h)
  have hset : {y : P ⊕ₗ Q | ¬(toLex (Sum.inr q) ≤ y) ∧ ¬(y ≤ toLex (Sum.inr q))} =
      emb '' {q' : Q | ¬(q ≤ q') ∧ ¬(q' ≤ q)} := by
    ext y; obtain ⟨p' | q', rfl⟩ := toLex.surjective y
    · simp [emb, Sum.Lex.sep p' q]
    · simp [emb]
  rw [hset, Set.ncard_image_of_injective _ hinj]

/-- Maximum incomparability degree of $P \oplus_{\mathrm{lex}} Q$ equals $\max(\pi(P), \pi(Q))$. -/
@[simp]
theorem maxIncompDeg_lexSum (P Q : Type*) [LE P] [LE Q] [Fintype P] [Fintype Q] :
    maxIncompDeg (P ⊕ₗ Q) = max (maxIncompDeg P) (maxIncompDeg Q) := by
  refine le_antisymm (maxIncompDeg_le_iff.mpr fun x ↦ ?_) (max_le
    (maxIncompDeg_le_iff.mpr fun p ↦ incompDeg_lexSum_inl P Q p ▸
      incompDeg_le_maxIncompDeg (P ⊕ₗ Q) _)
    (maxIncompDeg_le_iff.mpr fun q ↦ incompDeg_lexSum_inr P Q q ▸
      incompDeg_le_maxIncompDeg (P ⊕ₗ Q) _))
  obtain ⟨p | q, rfl⟩ := toLex.surjective x
  · exact incompDeg_lexSum_inl P Q p ▸ (incompDeg_le_maxIncompDeg P p).trans (le_max_left _ _)
  · exact incompDeg_lexSum_inr P Q q ▸ (incompDeg_le_maxIncompDeg Q q).trans (le_max_right _ _)

end LexSumDecompositions

/-! ### Ideal-height unconditional base cases, dual cuts, and sharpness witnesses -/

section IdealHeightBaseCasesAndSharpness

/-- Complement $(I : \mathrm{Set}\, P)^{\mathrm{c}}$ viewed as a lower set of $P^{\mathrm{op}}$. -/
def complDualLowerSet {P : Type*} [LE P] (I : LowerSet P) : LowerSet Pᵒᵈ :=
  ⟨OrderDual.ofDual ⁻¹' (I : Set P)ᶜ, I.lower.compl.toDual⟩

/-- Membership in `PaperLib.Order.complDualLowerSet I`. -/
@[simp, grind =]
theorem mem_complDualLowerSet_iff {P : Type*} [LE P] (I : LowerSet P) (z : Pᵒᵈ) :
    z ∈ complDualLowerSet I ↔ OrderDual.ofDual z ∉ I := by rfl

/-- `PaperLib.Order.complDualLowerSet I` is nonempty iff $(I : \mathrm{Set}\, P)^{\mathrm{c}}$
is. -/
theorem complDualLowerSet_nonempty_iff {P : Type*} [LE P] (I : LowerSet P) :
    (complDualLowerSet I : Set Pᵒᵈ).Nonempty ↔ ((I : Set P)ᶜ).Nonempty :=
  ⟨fun ⟨z, hz⟩ ↦ ⟨OrderDual.ofDual z, hz⟩, fun ⟨y, hy⟩ ↦ ⟨OrderDual.toDual y, hy⟩⟩

/-- Cardinality of `PaperLib.Order.complDualLowerSet I` on a finite type $P$. -/
theorem ncard_complDualLowerSet {P : Type*} [LE P] [Fintype P] (I : LowerSet P) :
    (complDualLowerSet I : Set Pᵒᵈ).ncard = Fintype.card P - (I : Set P).ncard := by
  have himg : (complDualLowerSet I : Set Pᵒᵈ) = OrderDual.toDual '' ((I : Set P)ᶜ) := by
    ext z; obtain ⟨y, rfl⟩ := OrderDual.toDual.surjective z; simp
  rw [himg, Set.ncard_image_of_injective _ OrderDual.toDual.injective,
    Set.ncard_compl (I : Set P), Nat.card_eq_fintype_card]

/-- Maximality in `PaperLib.Order.complDualLowerSet I` coincides with minimality in
$(I : \mathrm{Set}\, P)^{\mathrm{c}}$. -/
theorem maximal_mem_complDualLowerSet_iff {P : Type*} [LE P] (I : LowerSet P) (y : P) :
    Maximal (· ∈ complDualLowerSet I) (OrderDual.toDual y) ↔ Minimal (· ∈ (I : Set P)ᶜ) y :=
  ⟨fun ⟨hy, hmax⟩ ↦ ⟨hy, fun z hz hzy ↦ @hmax (OrderDual.toDual z) hz hzy⟩,
    fun ⟨hy, hmin⟩ ↦ ⟨hy, fun z hz hyz ↦ @hmin (OrderDual.ofDual z) hz hyz⟩⟩

/-- Maximal elements of `PaperLib.Order.complDualLowerSet I` and minimal elements of
$(I : \mathrm{Set}\, P)^{\mathrm{c}}$ have equal cardinality. -/
theorem ncard_maximal_complDualLowerSet {P : Type*} [LE P] (I : LowerSet P) :
    {z : Pᵒᵈ | Maximal (· ∈ complDualLowerSet I) z}.ncard =
      {y : P | Minimal (· ∈ (I : Set P)ᶜ) y}.ncard := by
  have himg : {z : Pᵒᵈ | Maximal (· ∈ complDualLowerSet I) z} =
      OrderDual.toDual '' {y : P | Minimal (· ∈ (I : Set P)ᶜ) y} := by
    ext z; obtain ⟨y, rfl⟩ := OrderDual.toDual.surjective z
    simp only [Set.mem_ofPred_eq, OrderDual.toDual.injective.mem_set_image]
    exact maximal_mem_complDualLowerSet_iff I y
  rw [himg, Set.ncard_image_of_injective _ OrderDual.toDual.injective]

/-- **Haqi unconditional base case 1 (unique maximal element)**: if $|\max(I)| = 1$, then there
exists $x \in I$ with $|I| \le h_P(x)$. -/
theorem exists_mem_ncard_le_avgExtHeight_of_ncard_maximal_eq_one {P : Type*} [PartialOrder P]
    [Fintype P] (I : LowerSet P) (hmax : {x : P | Maximal (· ∈ I) x}.ncard = 1) :
    ∃ x ∈ I, ((I : Set P).ncard : ℝ) ≤ avgExtHeight P x := by
  obtain ⟨x₀, hx₀_eq⟩ := Set.ncard_eq_one.mp hmax
  have hx₀_max : Maximal (· ∈ I) x₀ := by
    have hmem : x₀ ∈ ({x₀} : Set P) := Set.mem_singleton x₀; rwa [← hx₀_eq] at hmem
  have hle_x₀ : ∀ y ∈ I, y ≤ x₀ := fun y hy ↦ by
    obtain ⟨b, hyb, hbmax⟩ := (I : Set P).toFinite.exists_le_maximal hy
    have hb_mem : b ∈ {x : P | Maximal (· ∈ I) x} := hbmax
    rw [hx₀_eq, Set.mem_singleton_iff] at hb_mem; exact hb_mem ▸ hyb
  have hrank : ∀ e : FinLinearExtension P, (I : Set P).ncard ≤ e.rank x₀ := fun e ↦ by
    let f : P → ℕ := fun y ↦ (e.toEquiv.symm y : ℕ)
    have hf_inj : Function.Injective f := fun _ _ hab ↦ e.toEquiv.symm.injective (Fin.ext hab)
    have hsub : f '' (I : Set P) ⊆ (Finset.range (e.rank x₀) : Set ℕ) := by
      rintro _ ⟨y, hy, rfl⟩
      simp only [f, Finset.coe_range, Set.mem_Iio, FinLinearExtension.rank_def]
      exact Nat.lt_succ_of_le (Fin.le_def.mp (e.isLinearExtension.symm_le_of_le (hle_x₀ y hy)))
    calc
      (I : Set P).ncard = (f '' (I : Set P)).ncard := (Set.ncard_image_of_injective _ hf_inj).symm
      _ ≤ (Finset.range (e.rank x₀) : Set ℕ).ncard :=
        Set.ncard_le_ncard hsub (Finset.finite_toSet _)
      _ = e.rank x₀ := by rw [Set.ncard_coe_finset, Finset.card_range]
  refine ⟨x₀, hx₀_max.prop, ?_⟩
  rw [avgExtHeight_def, le_div_iff₀ (Nat.cast_pos.mpr (card_finLinearExtension_pos P))]
  calc
    ((I : Set P).ncard : ℝ) * (Fintype.card (FinLinearExtension P) : ℝ) =
        ∑ _ : FinLinearExtension P, ((I : Set P).ncard : ℝ) := by simp [mul_comm]
    _ ≤ ∑ e : FinLinearExtension P, (e.rank x₀ : ℝ) :=
      Finset.sum_le_sum fun e _ ↦ by exact_mod_cast hrank e

/-- **Haqi unconditional base case 1 (ideal-height form)**: when $|\max(I)| = 1$, there exists
$x \in I$ satisfying $|I| - |\max(I)| + 1 \le h_P(x)$. -/
theorem exists_mem_sub_ncard_maximal_add_one_le_avgExtHeight_of_ncard_maximal_eq_one
    {P : Type*} [PartialOrder P] [Fintype P] (I : LowerSet P)
    (hmax : {x : P | Maximal (· ∈ I) x}.ncard = 1) :
    ∃ x ∈ I, ((I : Set P).ncard : ℝ) - ({x : P | Maximal (· ∈ I) x}.ncard : ℝ) + 1 ≤
      avgExtHeight P x := by
  obtain ⟨x, hxI, hle⟩ := exists_mem_ncard_le_avgExtHeight_of_ncard_maximal_eq_one I hmax
  exact ⟨x, hxI, by rw [hmax, Nat.cast_one]; linarith⟩

/-- **Haqi unconditional base case 2 (antichain and 1-step ideals)**: if $I \subseteq P$ is a
nonempty lower set with $|I| \le |\max(I)| + 1$, then $\exists x \in I,\, |I| - |\max(I)| + 1 \le
h_P(x)$. -/
theorem exists_mem_sub_ncard_maximal_add_one_le_avgExtHeight_of_ncard_le
    {P : Type*} [PartialOrder P] [Fintype P] (I : LowerSet P) (hI : (I : Set P).Nonempty)
    (hcard : (I : Set P).ncard ≤ {x : P | Maximal (· ∈ I) x}.ncard + 1) :
    ∃ x ∈ I, ((I : Set P).ncard : ℝ) - ({x : P | Maximal (· ∈ I) x}.ncard : ℝ) + 1 ≤
      avgExtHeight P x := by
  have hsub : {x : P | Maximal (· ∈ I) x} ⊆ (I : Set P) := setOfPred_maximal_subset (I : Set P)
  have hle_ncard := Set.ncard_le_ncard hsub (Set.toFinite _)
  by_cases heq : (I : Set P).ncard = {x : P | Maximal (· ∈ I) x}.ncard
  · obtain ⟨x, hx⟩ := hI; exact ⟨x, hx, by rw [heq]; linarith [one_le_avgExtHeight P x]⟩
  · have hsucc : (I : Set P).ncard = {x : P | Maximal (· ∈ I) x}.ncard + 1 := by omega
    have hnot_sub : ¬ ((I : Set P) ⊆ {x : P | Maximal (· ∈ I) x}) := fun hrev ↦
      heq (congrArg Set.ncard (Set.Subset.antisymm hsub hrev)).symm
    obtain ⟨u, huI, hu_nmax⟩ := Set.not_subset.mp hnot_sub
    obtain ⟨x, hux, hx_max⟩ := (I : Set P).toFinite.exists_le_maximal huI
    have hux_lt : u < x := lt_of_le_of_ne hux fun h ↦ hu_nmax (h ▸ hx_max)
    refine ⟨x, hx_max.prop, ?_⟩
    rw [hsucc, Nat.cast_add, Nat.cast_one]
    linarith [one_le_avgExtHeight P u, avgExtHeight_add_one_le_of_lt hux_lt]

/-- Concrete evaluation on `Fin 2`: the bottom element `0` has average height $1$. -/
@[simp, grind =]
theorem avgExtHeight_fin_two_zero : avgExtHeight (Fin 2) 0 = 1 :=
  avgExtHeight_eq_one_of_forall_le Fin.zero_le

/-- **Haqi sharpness witness (`+ 1` constant)**: on `Fin 2` with `LowerSet.Iic 0`, replacing `+ 1`
by `+ (1 + c)` fails for every `c > 0`. -/
theorem not_exists_mem_Iic_fin_two_add_pos_le_avgExtHeight {c : ℝ} (hc : 0 < c) :
    ¬ ∃ x ∈ LowerSet.Iic (0 : Fin 2),
        ((LowerSet.Iic (0 : Fin 2) : Set (Fin 2)).ncard : ℝ) -
          ({z : Fin 2 | Maximal (· ∈ LowerSet.Iic (0 : Fin 2)) z}.ncard : ℝ) + (1 + c) ≤
            avgExtHeight (Fin 2) x := by
  rintro ⟨x, hxI, hle⟩
  have hx0 : x = 0 := le_antisymm (LowerSet.mem_Iic_iff.mp hxI) (Fin.zero_le x); subst hx0
  have hI_eq : (LowerSet.Iic (0 : Fin 2) : Set (Fin 2)) = {0} :=
    Set.ext fun y ↦ ⟨fun h ↦ le_antisymm h (Fin.zero_le y), fun h ↦ h.le⟩
  have hmax_eq : {z : Fin 2 | Maximal (· ∈ LowerSet.Iic (0 : Fin 2)) z} = {0} := by
    ext y; change Maximal (· ≤ (0 : Fin 2)) y ↔ y = 0; simp
  rw [hI_eq, hmax_eq, Set.ncard_singleton, avgExtHeight_fin_two_zero] at hle; linarith

private noncomputable def finSumUnitLinearExtensionFwd (L : ℕ) (s : Fin (L + 1)) :
    FinLinearExtension (Fin L ⊕ Unit) :=
  have hc : Fintype.card (Fin L ⊕ Unit) = L + 1 := by simp
  ⟨{ toFun := fun i ↦
       if hlt : (i : ℕ) < (s : ℕ) then
         Sum.inl ⟨(i : ℕ), Nat.lt_of_lt_of_le hlt (Nat.le_of_lt_succ s.isLt)⟩
       else if heq : (i : ℕ) = (s : ℕ) then Sum.inr ()
       else Sum.inl ⟨(i : ℕ) - 1, by have := i.isLt; have := s.isLt; omega⟩
     invFun := fun
       | Sum.inl k => if (k : ℕ) < (s : ℕ) then ⟨(k : ℕ), by omega⟩ else ⟨(k : ℕ) + 1, by omega⟩
       | Sum.inr () => ⟨(s : ℕ), by omega⟩
     left_inv := fun i ↦ by
       by_cases h1 : (i : ℕ) < (s : ℕ)
       · simp [h1]
       · by_cases h2 : (i : ℕ) = (s : ℕ)
         · ext; simp [h2]
         · ext; simp [h1, h2, show ¬ ((i : ℕ) - 1 < (s : ℕ)) by omega]; omega
     right_inv := fun x ↦ by
       rcases x with k | ⟨⟩
       · by_cases hk : (k : ℕ) < (s : ℕ)
         · simp [hk]
         · simp [hk, show ¬ ((k : ℕ) + 1 < (s : ℕ)) by omega, show (k : ℕ) + 1 ≠ (s : ℕ) by omega]
       · simp }, by
    rw [Equiv.isLinearExtension_iff_monotone_symm]
    intro x y hxy; rcases x with k₁ | ⟨⟩ <;> rcases y with k₂ | ⟨⟩
    · have hk : (k₁ : ℕ) ≤ (k₂ : ℕ) := Fin.le_def.mp (Sum.inl_le_inl_iff.mp hxy)
      rw [Fin.le_def]; dsimp only [Equiv.coe_fn_symm_mk]
      split_ifs <;> simp only <;> omega
    · exact (Sum.not_inl_le_inr hxy).elim
    · exact (Sum.not_inr_le_inl hxy).elim
    · exact le_rfl⟩

/-- Explicit slot bijection between `Fin (L + 1)` and `FinLinearExtension (Fin L ⊕ Unit)`. -/
noncomputable def finSumUnitLinearExtensionEquiv (L : ℕ) :
    Fin (L + 1) ≃ FinLinearExtension (Fin L ⊕ Unit) := by
  have hinj : Function.Injective (finSumUnitLinearExtensionFwd L) := fun s₁ s₂ hs ↦
    Fin.ext (congrArg (fun e : FinLinearExtension (Fin L ⊕ Unit) ↦
      (e.toEquiv.symm (Sum.inr ()) : ℕ)) hs)
  have hcard : Fintype.card (Fin (L + 1)) = Fintype.card (FinLinearExtension (Fin L ⊕ Unit)) := by
    rw [Fintype.card_fin, card_finLinearExtension, linearExtensionCount_sum,
      linearExtensionCount_of_linearOrder, linearExtensionCount_of_subsingleton,
      Nat.card_fin, Nat.card_unique, mul_one, mul_one, Nat.choose_succ_self_right]
  exact Equiv.ofBijective (finSumUnitLinearExtensionFwd L)
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, hcard⟩)

private lemma val_finSumUnitLinearExtensionEquiv_inr (L : ℕ) (s : Fin (L + 1)) :
    ((finSumUnitLinearExtensionEquiv L s).toEquiv.symm (Sum.inr ()) : ℕ) = (s : ℕ) := rfl

private lemma val_finSumUnitLinearExtensionEquiv_inl (L : ℕ) (s : Fin (L + 1)) (k : Fin L) :
    ((finSumUnitLinearExtensionEquiv L s).toEquiv.symm (Sum.inl k) : ℕ) =
      if (k : ℕ) < (s : ℕ) then (k : ℕ) else (k : ℕ) + 1 := by
  by_cases hk : (k : ℕ) < (s : ℕ) <;>
    simp [finSumUnitLinearExtensionEquiv, finSumUnitLinearExtensionFwd, hk]

/-- Rank of elements under `PaperLib.Order.finSumUnitLinearExtensionEquiv`. -/
theorem finSumUnitLinearExtensionEquiv_apply (L : ℕ) (s : Fin (L + 1)) (x : Fin L ⊕ Unit) :
    (finSumUnitLinearExtensionEquiv L s).rank x = match x with
      | Sum.inl k => if (k : ℕ) < (s : ℕ) then (k : ℕ) + 1 else (k : ℕ) + 2
      | Sum.inr () => (s : ℕ) + 1 := by
  rcases x with k | u
  · by_cases hk : (k : ℕ) < (s : ℕ) <;>
      simp [FinLinearExtension.rank_def, val_finSumUnitLinearExtensionEquiv_inl, hk]
  · cases u; simp [FinLinearExtension.rank_def, val_finSumUnitLinearExtensionEquiv_inr]

/-- Exact precedence probability $\mathbb{P}(\mathrm{inr}\,() \prec \mathrm{inl}\,k) =
(k + 1) / (L + 1)$ on `Fin L ⊕ Unit`. -/
theorem precProb_fin_sum_unit_inr_inl (L : ℕ) (k : Fin L) :
    precProb (Fin L ⊕ Unit) (Sum.inr ()) (Sum.inl k) = ((k : ℝ) + 1) / ((L : ℝ) + 1) := by
  rw [precProb_def]
  have hdenom : Fintype.card (FinLinearExtension (Fin L ⊕ Unit)) = L + 1 := by
    rw [← Fintype.card_congr (finSumUnitLinearExtensionEquiv L), Fintype.card_fin]
  have hnum : (Finset.univ.filter fun e : FinLinearExtension (Fin L ⊕ Unit) ↦
      e.toEquiv.symm (Sum.inr ()) < e.toEquiv.symm (Sum.inl k)).card = (k : ℕ) + 1 := by
    rw [← card_filter_equiv (finSumUnitLinearExtensionEquiv L)
      (fun s : Fin (L + 1) ↦ (s : ℕ) ≤ (k : ℕ)) _ fun s ↦ by
        simp only [Fin.lt_def, val_finSumUnitLinearExtensionEquiv_inr,
          val_finSumUnitLinearExtensionEquiv_inl]; split_ifs <;> omega]
    let k1 : Fin (L + 1) := ⟨(k : ℕ) + 1, Nat.succ_lt_succ k.isLt⟩
    have hfilt : (Finset.univ.filter fun s : Fin (L + 1) ↦ (s : ℕ) ≤ (k : ℕ)) = Finset.Iio k1 := by
      ext s; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iio, Fin.lt_def,
        k1]; omega
    rw [hfilt, Fin.card_Iio]
  rw [hdenom, hnum]; push_cast; rfl

/-- Exact precedence probability $\mathbb{P}(\mathrm{inl}\,k \prec \mathrm{inr}\,()) =
(L - k) / (L + 1)$ on `Fin L ⊕ Unit`. -/
theorem precProb_fin_sum_unit_inl_inr (L : ℕ) (k : Fin L) :
    precProb (Fin L ⊕ Unit) (Sum.inl k) (Sum.inr ()) = ((L : ℝ) - (k : ℝ)) / ((L : ℝ) + 1) := by
  have hsum := precProb_add_precProb_swap (P := Fin L ⊕ Unit)
    (show (Sum.inl k : Fin L ⊕ Unit) ≠ Sum.inr () by simp)
  rw [precProb_fin_sum_unit_inr_inl] at hsum
  have hpos : ((L : ℝ) + 1) ≠ 0 := by positivity
  field_simp [hpos] at hsum ⊢
  linarith

/-- On `Fin L ⊕ Unit`, the isolated element `Sum.inr ()` has average height $(L + 2) / 2$. -/
theorem avgExtHeight_fin_sum_unit_inr (L : ℕ) :
    avgExtHeight (Fin L ⊕ Unit) (Sum.inr ()) = ((L : ℝ) + 2) / 2 := by
  rw [avgExtHeight_def]
  have hdenom : Fintype.card (FinLinearExtension (Fin L ⊕ Unit)) = L + 1 := by
    rw [← Fintype.card_congr (finSumUnitLinearExtensionEquiv L), Fintype.card_fin]
  rw [← Equiv.sum_comp (finSumUnitLinearExtensionEquiv L), hdenom]
  have hrew : ∑ s : Fin (L + 1),
      ((FinLinearExtension.rank (finSumUnitLinearExtensionEquiv L s) (Sum.inr ()) : ℕ) : ℝ) =
      ((∑ i ∈ Finset.range (L + 1), (i + 1) : ℕ) : ℝ) := by
    rw [Nat.cast_sum, ← Fin.sum_univ_eq_sum_range (fun i ↦ ((i + 1 : ℕ) : ℝ))]
    exact Finset.sum_congr rfl fun s _ ↦ by
      simp [FinLinearExtension.rank_def, val_finSumUnitLinearExtensionEquiv_inr]
  have hnat : (2 : ℝ) * ((∑ i ∈ Finset.range (L + 1), (i + 1) : ℕ) : ℝ) =
      ((L : ℝ) + 1) * ((L : ℝ) + 2) := by exact_mod_cast two_mul_sum_range_add_one (L + 1)
  rw [hrew, div_eq_div_iff (show ((L + 1 : ℕ) : ℝ) ≠ 0 by positivity) (by norm_num)]
  push_cast at hnat ⊢; linarith

/-- On `Fin 3 ⊕ Unit`, the isolated maximal element `Sum.inr ()` has average height $5 / 2$. -/
theorem avgExtHeight_fin_three_sum_unit_inr :
    avgExtHeight (Fin 3 ⊕ Unit) (Sum.inr ()) = 5 / 2 := by
  rw [avgExtHeight_fin_sum_unit_inr]; norm_num

/-- **Haqi sharpness witness (`max` vs `min` over maximal elements)**: on `P = Fin 3 ⊕ Unit` with
`I = ⊤`, `|I| - |max(I)| + 1 = 3`, yet `avgExtHeight (Fin 3 ⊕ Unit) (Sum.inr ()) = 5 / 2 < 3`. -/
theorem not_forall_maximal_le_avgExtHeight_fin_three_sum_unit :
    let P := Fin 3 ⊕ Unit
    let I : LowerSet P := ⊤
    ¬ ∀ x : P, Maximal (· ∈ I) x →
        ((I : Set P).ncard : ℝ) - ({z : P | Maximal (· ∈ I) z}.ncard : ℝ) + 1 ≤
          avgExtHeight P x := by
  dsimp only; intro hall
  have hle := hall (Sum.inr ()) (by simp [Maximal])
  have hI_ncard : ((⊤ : LowerSet (Fin 3 ⊕ Unit)) : Set (Fin 3 ⊕ Unit)).ncard = 4 := by
    rw [LowerSet.coe_top, Set.ncard_univ, Nat.card_eq_fintype_card]; decide
  have hmax_set : {z : Fin 3 ⊕ Unit | Maximal (· ∈ (⊤ : LowerSet (Fin 3 ⊕ Unit))) z} =
      {Sum.inl 2, Sum.inr ()} := by
    ext (k | ⟨⟩)
    · simp only [LowerSet.mem_top, maximal_true, Set.mem_ofPred_eq, Set.mem_insert_iff,
        Set.mem_singleton_iff, isMax_sum_inl_iff, Sum.inl.injEq, reduceCtorEq, or_false]
      exact ⟨fun hk ↦ le_antisymm (Fin.le_last k) (hk (Fin.le_last k)),
        fun hk x _ ↦ hk ▸ Fin.le_last x⟩
    · simp
  have hmax_ncard :
      {z : Fin 3 ⊕ Unit | Maximal (· ∈ (⊤ : LowerSet (Fin 3 ⊕ Unit))) z}.ncard = 2 := by
    rw [hmax_set, Set.ncard_pair (by simp)]
  rw [hI_ncard, hmax_ncard, avgExtHeight_fin_three_sum_unit_inr] at hle; norm_num at hle

end IdealHeightBaseCasesAndSharpness

/-! ### Bounded-width insertion base case and ordinal-stack sharpness witness -/

section BoundedWidthBaseCaseAndSharpness

/-- For $L \ge 1$, the disjoint union `Fin L ⊕ Unit` has poset width $2$. -/
theorem posetWidth_fin_sum_unit {L : ℕ} (hL : 1 ≤ L) : posetWidth (Fin L ⊕ Unit) = 2 := by
  refine le_antisymm ?_ ?_
  · have hC₁ : IsChain (· ≤ ·) (Set.range (Sum.inl : Fin L → Fin L ⊕ Unit)) :=
      fun _ ⟨i, hi⟩ _ ⟨j, hj⟩ _ ↦ hi ▸ hj ▸
        (le_total i j).imp Sum.inl_le_inl_iff.mpr Sum.inl_le_inl_iff.mpr
    have hC₂ : IsChain (· ≤ ·) (Set.range (Sum.inr : Unit → Fin L ⊕ Unit)) :=
      fun _ ⟨⟨⟩, h₁⟩ _ ⟨⟨⟩, h₂⟩ hne ↦ (hne (h₁.symm.trans h₂)).elim
    refine posetWidth_le_two_of_union_two_chains hC₁ hC₂ ?_; ext (i | u) <;> simp
  · let A : Finset (Fin L ⊕ Unit) := {Sum.inl ⟨0, hL⟩, Sum.inr ()}
    have hA : IsAntichain (· ≤ ·) (A : Set (Fin L ⊕ Unit)) := by
      intro x hx y hy hne; simp only [A, Finset.coe_insert, Finset.coe_singleton,
        Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
        first | exact (hne rfl).elim | exact Sum.not_inl_le_inr | exact Sum.not_inr_le_inl
    exact Finset.card_pair (by simp : (Sum.inl ⟨0, hL⟩ : Fin L ⊕ Unit) ≠ Sum.inr ()) ▸
      card_le_posetWidth_of_isAntichain hA

/-- In `Fin L ⊕ Unit`, the isolated element `Sum.inr ()` has incomparability degree `L`. -/
@[simp, grind =]
theorem incompDeg_fin_sum_unit_inr (L : ℕ) : incompDeg (Fin L ⊕ Unit) (Sum.inr ()) = L := by
  rw [incompDeg_def]
  have hset : {y : Fin L ⊕ Unit | ¬(Sum.inr () ≤ y) ∧ ¬(y ≤ Sum.inr ())} =
      (Sum.inl : Fin L → Fin L ⊕ Unit) '' Set.univ := by ext (k | ⟨⟩) <;> simp
  rw [hset, Set.ncard_image_of_injective _ Sum.inl_injective, Set.ncard_univ, Nat.card_fin]

/-- In `Fin L ⊕ Unit`, every chain element `Sum.inl k` has incomparability degree $1$. -/
@[simp, grind =]
theorem incompDeg_fin_sum_unit_inl (L : ℕ) (k : Fin L) :
    incompDeg (Fin L ⊕ Unit) (Sum.inl k) = 1 := by
  rw [incompDeg_def]
  have hset : {y : Fin L ⊕ Unit | ¬(Sum.inl k ≤ y) ∧ ¬(y ≤ Sum.inl k)} = {Sum.inr ()} := by
    ext (j | ⟨⟩)
    · simp only [Sum.inl_le_inl_iff, Set.mem_ofPred_eq, Set.mem_singleton_iff, reduceCtorEq,
        iff_false, not_and, not_not]; exact le_of_not_ge
    · simp
  rw [hset, Set.ncard_singleton]

/-- For $L \ge 1$, `Fin L ⊕ Unit` has maximum incomparability degree `L`. -/
theorem maxIncompDeg_fin_sum_unit {L : ℕ} (hL : 1 ≤ L) : maxIncompDeg (Fin L ⊕ Unit) = L := by
  refine le_antisymm (maxIncompDeg_le_iff.mpr fun x ↦ ?_)
    ((incompDeg_fin_sum_unit_inr L).symm.trans_le (incompDeg_le_maxIncompDeg _ _))
  rcases x with k | ⟨⟩
  · rw [incompDeg_fin_sum_unit_inl]; exact hL
  · rw [incompDeg_fin_sum_unit_inr]

/-- **Bounded-width unconditional base case (`Fin L ⊕ Unit`)**: for $L \ge 1$, `Fin L ⊕ Unit` has
balancing coefficient at least $1 / 2 - 1 / (L + 1)$. -/
theorem posetBalance_fin_sum_unit_ge {L : ℕ} (hL : 1 ≤ L) :
    1 / 2 - 1 / ((L : ℝ) + 1) ≤ posetBalance (Fin L ⊕ Unit) := by
  let k₀ : Fin L := ⟨L / 2, Nat.div_lt_self hL (by decide)⟩
  refine le_trans ?_ (pairBalance_le_posetBalance (Fin L ⊕ Unit) (Sum.inr ()) (Sum.inl k₀))
  rw [pairBalance_def, precProb_fin_sum_unit_inr_inl, precProb_fin_sum_unit_inl_inr]
  have hpos : (0 : ℝ) < (L : ℝ) + 1 := by positivity
  refine le_min ?_ ?_
  · have hk1 : (L : ℝ) + 1 ≤ 2 * (((k₀ : ℕ) : ℝ) + 1) := by dsimp [k₀]; exact_mod_cast (by omega)
    have hhalf : (1 : ℝ) / 2 ≤ ((k₀ : ℝ) + 1) / ((L : ℝ) + 1) := by
      rw [div_le_div_iff₀ (by norm_num) hpos]; linarith
    linarith [show (0 : ℝ) ≤ 1 / ((L : ℝ) + 1) by positivity]
  · have hk2 : L - 1 ≤ 2 * (L - L / 2) := by omega
    have hk2R : (L : ℝ) - 1 ≤ 2 * ((L : ℝ) - (k₀ : ℝ)) := by
      have hcast1 : ((L - 1 : ℕ) : ℝ) = (L : ℝ) - 1 := by rw [Nat.cast_sub hL, Nat.cast_one]
      have hcast2 : ((L - L / 2 : ℕ) : ℝ) = (L : ℝ) - ((L / 2 : ℕ) : ℝ) :=
        Nat.cast_sub (Nat.div_le_self L 2)
      have hk2' : ((L - 1 : ℕ) : ℝ) ≤ 2 * ((L - L / 2 : ℕ) : ℝ) := by exact_mod_cast hk2
      dsimp [k₀]; linarith
    have hrew : (1 : ℝ) / 2 - 1 / ((L : ℝ) + 1) = ((L : ℝ) - 1) / (2 * ((L : ℝ) + 1)) := by
      field_simp [hpos.ne']; ring
    rw [hrew, div_le_div_iff₀ (by positivity) hpos]; nlinarith

/-- On `Fin 2 ⊕ Unit`, the poset balancing coefficient is exactly $1 / 3$. -/
theorem posetBalance_fin_two_sum_unit : posetBalance (Fin 2 ⊕ Unit) = 1 / 3 := by
  refine le_antisymm (posetBalance_le_iff.mpr fun x y ↦ ?_) ?_
  · rcases x with i | ⟨⟩ <;> rcases y with j | ⟨⟩
    · rcases le_total i j with hij | hji
      · rw [pairBalance_eq_zero_of_le (Sum.inl_le_inl_iff.mpr hij)]; norm_num
      · rw [pairBalance_eq_zero_of_ge (Sum.inl_le_inl_iff.mpr hji)]; norm_num
    · rw [pairBalance_comm, pairBalance_def, precProb_fin_sum_unit_inr_inl,
        precProb_fin_sum_unit_inl_inr]; fin_cases i <;> norm_num
    · rw [pairBalance_def, precProb_fin_sum_unit_inr_inl, precProb_fin_sum_unit_inl_inr]
      fin_cases j <;> norm_num
    · rw [pairBalance_self]; norm_num
  · have hpair : pairBalance (Fin 2 ⊕ Unit) (Sum.inr ()) (Sum.inl 0) = 1 / 3 := by
      rw [pairBalance_def, precProb_fin_sum_unit_inr_inl, precProb_fin_sum_unit_inl_inr]; norm_num
    exact hpair ▸ pairBalance_le_posetBalance (Fin 2 ⊕ Unit) (Sum.inr ()) (Sum.inl 0)

/-- The $m$-fold lexicographic (ordinal) stack $\Sigma^{\mathrm{lex}}_{j : \mathrm{Fin}\, m}
(\mathrm{Fin}\, 2 \oplus \mathrm{Unit})$, where $|S_m| = 3 m \to \infty$ and $w(S_m) = 2$ while
$\pi(S_m) = 2$ and $\delta(S_m) = 1 / 3 < 1 / 2$. -/
abbrev SigmaLexStack (m : ℕ) : Type := Σₗ (_ : Fin m), (Fin 2 ⊕ Unit)

private def sigmaLexFinOneOrderIso (α : Type*) [Preorder α] : (Σₗ (_ : Fin 1), α) ≃o α where
  toFun x := (ofLex x).2
  invFun a := toLex ⟨0, a⟩
  left_inv x := by obtain ⟨⟨i, _⟩, rfl⟩ := toLex.surjective x; rw [Subsingleton.elim i 0]; rfl
  right_inv _ := rfl
  map_rel_iff' {x y} := by
    obtain ⟨⟨i, a⟩, rfl⟩ := toLex.surjective x; obtain ⟨⟨j, b⟩, rfl⟩ := toLex.surjective y
    rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
    change a ≤ b ↔ Sigma.Lex (· < ·) (fun _ : Fin 1 ↦ (· ≤ ·))
      (⟨0, a⟩ : Σ _ : Fin 1, α) (⟨0, b⟩ : Σ _ : Fin 1, α)
    simp [Sigma.lex_iff]

private def sigmaLexFinSuccOrderIso (m : ℕ) (α : Type*) [Preorder α] :
    (Σₗ (_ : Fin (m + 1)), α) ≃o α ⊕ₗ (Σₗ (_ : Fin m), α) where
  toFun x := Fin.cases (toLex (Sum.inl (ofLex x).2))
    (fun j ↦ toLex (Sum.inr (toLex ⟨j, (ofLex x).2⟩))) (ofLex x).1
  invFun y := match ofLex y with
    | Sum.inl a => toLex ⟨0, a⟩
    | Sum.inr z => toLex ⟨(ofLex z).1.succ, (ofLex z).2⟩
  left_inv x := by
    obtain ⟨⟨i, _⟩, rfl⟩ := toLex.surjective x; refine Fin.cases ?_ (fun _ ↦ ?_) i <;> rfl
  right_inv y := by
    obtain ⟨a | z, rfl⟩ := toLex.surjective y
    · rfl
    · obtain ⟨⟨_, _⟩, rfl⟩ := toLex.surjective z; simp
  map_rel_iff' {x y} := by
    obtain ⟨⟨i, a⟩, rfl⟩ := toLex.surjective x; obtain ⟨⟨k, b⟩, rfl⟩ := toLex.surjective y
    refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun k' ↦ ?_) k
    · change toLex (Sum.inl a) ≤ toLex (Sum.inl b) ↔
        Sigma.Lex (· < ·) (fun _ ↦ (· ≤ ·)) (⟨0, a⟩ : Σ _ : Fin (m + 1), α) ⟨0, b⟩
      simp [Sigma.lex_iff]
    · change toLex (Sum.inl a) ≤ toLex (Sum.inr (toLex (⟨k', b⟩ : Σ _ : Fin m, α))) ↔
        Sigma.Lex (· < ·) (fun _ ↦ (· ≤ ·)) (⟨0, a⟩ : Σ _ : Fin (m + 1), α) ⟨k'.succ, b⟩
      simp [Sigma.lex_iff, Fin.succ_pos, Sum.Lex.sep]
    · change toLex (Sum.inr (toLex (⟨i', a⟩ : Σ _ : Fin m, α))) ≤ toLex (Sum.inl b) ↔
        Sigma.Lex (· < ·) (fun _ ↦ (· ≤ ·)) (⟨i'.succ, a⟩ : Σ _ : Fin (m + 1), α) ⟨0, b⟩
      simp [Sigma.lex_iff, Fin.succ_ne_zero]
    · change toLex (Sum.inr (toLex (⟨i', a⟩ : Σ _ : Fin m, α))) ≤
          toLex (Sum.inr (toLex (⟨k', b⟩ : Σ _ : Fin m, α))) ↔
        Sigma.Lex (· < ·) (fun _ ↦ (· ≤ ·)) (⟨i'.succ, a⟩ : Σ _ : Fin (m + 1), α) ⟨k'.succ, b⟩
      rw [Sum.Lex.inr_le_inr_iff]
      change Sigma.Lex (· < ·) (fun _ ↦ (· ≤ ·)) (⟨i', a⟩ : Σ _ : Fin m, α) ⟨k', b⟩ ↔ _
      simp [Sigma.lex_iff, Fin.succ_lt_succ_iff, Fin.succ_inj]

/-- `PaperLib.Order.SigmaLexStack m` has cardinality $3 m$. -/
theorem card_sigmaLexStack (m : ℕ) : Fintype.card (SigmaLexStack m) = 3 * m := by
  change Fintype.card (Σ _ : Fin m, (Fin 2 ⊕ Unit)) = 3 * m; simp [mul_comm]

/-- For every $m \ge 1$, `PaperLib.Order.SigmaLexStack m` has poset width $2$. -/
theorem posetWidth_sigmaLexStack {m : ℕ} (hm : 1 ≤ m) : posetWidth (SigmaLexStack m) = 2 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
  induction k with
  | zero =>
    rw [posetWidth_eq_of_orderIso (sigmaLexFinOneOrderIso (Fin 2 ⊕ Unit)),
      posetWidth_fin_sum_unit (by decide)]
  | succ k ih =>
    rw [posetWidth_eq_of_orderIso (sigmaLexFinSuccOrderIso (k + 1) (Fin 2 ⊕ Unit)),
      posetWidth_lexSum, posetWidth_fin_sum_unit (by decide), ih (Nat.succ_pos k), max_self]

/-- For every $m \ge 1$, `PaperLib.Order.SigmaLexStack m` has maximum incomparability degree
$2$. -/
theorem maxIncompDeg_sigmaLexStack {m : ℕ} (hm : 1 ≤ m) : maxIncompDeg (SigmaLexStack m) = 2 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
  induction k with
  | zero =>
    rw [OrderIso.maxIncompDeg_eq (sigmaLexFinOneOrderIso (Fin 2 ⊕ Unit)),
      maxIncompDeg_fin_sum_unit (by decide)]
  | succ k ih =>
    rw [OrderIso.maxIncompDeg_eq (sigmaLexFinSuccOrderIso (k + 1) (Fin 2 ⊕ Unit)),
      maxIncompDeg_lexSum, maxIncompDeg_fin_sum_unit (by decide), ih (Nat.succ_pos k), max_self]

/-- **Bounded-width sharpness witness**: for every $m \ge 1$, `PaperLib.Order.SigmaLexStack m` has
poset balancing coefficient exactly $1 / 3$. -/
theorem posetBalance_sigmaLexStack {m : ℕ} (hm : 1 ≤ m) :
    posetBalance (SigmaLexStack m) = 1 / 3 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
  induction k with
  | zero =>
    rw [OrderIso.posetBalance_eq (sigmaLexFinOneOrderIso (Fin 2 ⊕ Unit)),
      posetBalance_fin_two_sum_unit]
  | succ k ih =>
    rw [OrderIso.posetBalance_eq (sigmaLexFinSuccOrderIso (k + 1) (Fin 2 ⊕ Unit)),
      posetBalance_lexSum, posetBalance_fin_two_sum_unit, ih (Nat.succ_pos k), max_self]

/-- For every $m \ge 1$, `PaperLib.Order.SigmaLexStack m` satisfies $\delta(S_m) < 1 / 2$. -/
theorem posetBalance_sigmaLexStack_lt_half {m : ℕ} (hm : 1 ≤ m) :
    posetBalance (SigmaLexStack m) < 1 / 2 := by rw [posetBalance_sigmaLexStack hm]; norm_num

end BoundedWidthBaseCaseAndSharpness

end PaperLib.Order
