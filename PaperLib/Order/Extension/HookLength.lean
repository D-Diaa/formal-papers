module

public import PaperLib.Order.Extension.ForestPoset
public import PaperLib.Order.Extension.LinearExtension
public import PaperLib.Order.Extension.LinearExtensionShuffle
public import PaperLib.Order.Extension.PosetHook
public import Mathlib.Data.Fintype.Perm

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Rooted-Tree Recurrences, Knuth–Björner–Wachs Hook-Length Formula, and Star-Forest Hook Sums

This module builds on linear extensions, shuffle formulas, forest posets, and poset hook sizes to
establish the Knuth–Björner–Wachs hook-length formula and the inverse tail-leaf product sum on
disjoint $k$-star forest posets:
1. **Rooted-tree multinomial recurrences**: deleting a least or greatest element $r$ (resp. $t$)
   whose complement decomposes as an indexed disjoint union $\Sigma_{i : \iota} S_i$ expresses
   $e(T)$ via multinomial, factorial-cleared, exact $\mathbb{N}$-division, and $\mathbb{Q}$-division
   formulas (`Order.linearExtensionCount_eq_multinomial_of_forall_le`,
   `Order.prod_factorial_mul_linearExtensionCount_of_forall_le`,
   `Order.linearExtensionCount_eq_factorial_div_of_forall_le`,
   `Order.cast_linearExtensionCount_of_forall_le`, and duals `_of_forall_ge`).
2. **Knuth–Björner–Wachs hook-length formula**: on any finite forest poset $P$,
   $(\prod_{u \in P} h^+_P(u)) \cdot e(P) = |P|!$
   (`Order.IsForestPoset.prod_posetHookLength_mul_linearExtensionCount`), with divisibility and
   exact $\mathbb{N}$- and $\mathbb{Q}$-quotient forms, together with the dual formula on finite
   dual forest posets using lower hook sizes
   (`Order.IsDualForestPoset.prod_posetLowerHookLength_mul_linearExtensionCount`).
3. **First-element fiber bijection**: restricting a linear extension starting at a minimal element
   $r$ to indices $1, \dots, |P| - 1$ (`Order.linearExtensionFirstFiberEquiv`) together with
   coordinate simplification lemmas.
4. **Disjoint $k$-star forest posets and inverse tail-leaf hook sums**: the inductive $k$-star
   forest poset (`Order.StarForestPoset`), its partial order, cardinality, forest property,
   minimal-element classification, free-leaf and root deletion order isomorphisms
   (`Order.starForestPosetSubtypeNeFreeLeafOrderIso`,
   `Order.starForestPosetSubtypeNeRootOrderIso`), tail-leaf hook count
   (`Order.starForestPosetLeafTailCount`), and the identity
   $\sum_{\tau} \prod_p c_\tau(p)^{-1} = k^{-|R|}$
   (`Order.sum_inv_starForestPosetLeafTailCount`), accompanied by nontrivial witnesses.

## Main declarations

- `Order.linearExtensionCount_eq_multinomial_of_forall_le`,
  `Order.prod_factorial_mul_linearExtensionCount_of_forall_le`,
  `Order.linearExtensionCount_eq_factorial_div_of_forall_le`,
  `Order.cast_linearExtensionCount_of_forall_le`: minimum-rooted tree recurrences (plus
  `_of_forall_ge` duals).
- `Order.IsForestPoset.prod_posetHookLength_mul_linearExtensionCount`,
  `Order.IsForestPoset.prod_posetHookLength_dvd_factorial`,
  `Order.IsForestPoset.linearExtensionCount_eq_div`,
  `Order.IsForestPoset.cast_linearExtensionCount_eq`: Knuth–Björner–Wachs hook-length formula on
  finite forest posets.
- `Order.IsDualForestPoset.prod_posetLowerHookLength_mul_linearExtensionCount`,
  `Order.IsDualForestPoset.prod_posetLowerHookLength_dvd_factorial`,
  `Order.IsDualForestPoset.linearExtensionCount_eq_div`,
  `Order.IsDualForestPoset.cast_linearExtensionCount_eq`: dual hook-length formula on finite dual
  forest posets.
- `Order.linearExtensionFirstFiberEquiv`: bijection on linear extensions starting at a fixed minimal
  element.
- `Order.StarForestPoset`, `Order.StarForestPoset.isRoot`,
  `Order.starForestPosetSubtypeNeFreeLeafOrderIso`, `Order.starForestPosetSubtypeNeRootOrderIso`,
  `Order.starForestPosetLeafTailCount`, `Order.sum_inv_starForestPosetLeafTailCount`: $k$-star
  forest poset and inverse tail-leaf product sum identity.
-/

@[expose] public section

namespace Order

open Finset
open scoped Nat

private lemma card_subtype_ne {P : Type*} [Fintype P] (u : P) [Fintype {x : P // x ≠ u}] :
    Fintype.card {x : P // x ≠ u} = Fintype.card P - 1 := by
  classical
  have : Fintype {x : P // x = u} := Subtype.fintype (· = u)
  rw [Fintype.card_subtype_compl (· = u), Fintype.card_subtype_eq]

section RootedTreeRecurrence

private lemma sum_natCard_eq_natCard_sub_one {T ι : Type*} [Finite T] (x₀ : T)
    [Fintype ι] (S : ι → Type*) [∀ i, Finite (S i)]
    (e : {x : T // x ≠ x₀} ≃ Σ i : ι, S i) :
    (∑ i : ι, Nat.card (S i)) = Nat.card T - 1 := by
  classical
  have := fun i ↦ Fintype.ofFinite (S i)
  calc
    ∑ i : ι, Nat.card (S i) = ∑ i : ι, Fintype.card (S i) := by
      simp [Nat.card_eq_fintype_card]
    _ = Fintype.card (Σ i : ι, S i) := (Fintype.card_sigma).symm
    _ = Nat.card (Σ i : ι, S i) := (Nat.card_eq_fintype_card).symm
    _ = Nat.card {x : T // x ≠ x₀} := Nat.card_congr e.symm
    _ = Nat.card T - 1 := natCard_subtype_ne x₀

/-- Minimum-rooted tree multinomial recurrence: if $T$ has a least element $r$ and
$T \setminus \{r\} \simeq_o \Sigma_{i : \iota} S_i$, then $e(T)$ equals the multinomial
coefficient $\mathrm{multinomial}(\mathrm{univ}, |S_i|)$ times $\prod_i e(S_i)$. -/
theorem linearExtensionCount_eq_multinomial_of_forall_le {T ι : Type*} [PartialOrder T] [Finite T]
    {r : T} (hr : ∀ x : T, r ≤ x) [Fintype ι] (S : ι → Type*)
    [∀ i, PartialOrder (S i)] [∀ i, Finite (S i)]
    (e : {x : T // x ≠ r} ≃o Σ i : ι, S i) :
    linearExtensionCount T =
      Nat.multinomial Finset.univ (fun i ↦ Nat.card (S i)) *
        ∏ i : ι, linearExtensionCount (S i) := by
  rw [linearExtensionCount_subtype_ne_of_forall_le hr, e.linearExtensionCount_eq,
    linearExtensionCount_sigma_eq_multinomial_mul_prod]

/-- Factorial-cleared minimum-rooted tree recurrence:
$(\prod_i |S_i|!) \cdot e(T) = (|T| - 1)! \cdot \prod_i e(S_i)$. -/
theorem prod_factorial_mul_linearExtensionCount_of_forall_le {T ι : Type*} [PartialOrder T]
    [Finite T] {r : T} (hr : ∀ x : T, r ≤ x) [Fintype ι] (S : ι → Type*)
    [∀ i, PartialOrder (S i)] [∀ i, Finite (S i)]
    (e : {x : T // x ≠ r} ≃o Σ i : ι, S i) :
    (∏ i : ι, (Nat.card (S i))!) * linearExtensionCount T =
      (Nat.card T - 1)! * ∏ i : ι, linearExtensionCount (S i) := by
  rw [linearExtensionCount_subtype_ne_of_forall_le hr, e.linearExtensionCount_eq,
    prod_factorial_mul_linearExtensionCount_sigma, sum_natCard_eq_natCard_sub_one r S e.toEquiv]

/-- Exact `ℕ`-division minimum-rooted tree recurrence:
$e(T) = ((|T| - 1)! / \prod_i |S_i|!) \cdot \prod_i e(S_i)$. -/
theorem linearExtensionCount_eq_factorial_div_of_forall_le {T ι : Type*} [PartialOrder T]
    [Finite T] {r : T} (hr : ∀ x : T, r ≤ x) [Fintype ι] (S : ι → Type*)
    [∀ i, PartialOrder (S i)] [∀ i, Finite (S i)]
    (e : {x : T // x ≠ r} ≃o Σ i : ι, S i) :
    linearExtensionCount T =
      ((Nat.card T - 1)! / ∏ i : ι, (Nat.card (S i))!) *
        ∏ i : ι, linearExtensionCount (S i) := by
  rw [linearExtensionCount_subtype_ne_of_forall_le hr, e.linearExtensionCount_eq,
    linearExtensionCount_sigma_eq_factorial_div_mul_prod,
    sum_natCard_eq_natCard_sub_one r S e.toEquiv]

/-- Rational minimum-rooted tree recurrence in $\mathbb{Q}$. -/
theorem cast_linearExtensionCount_of_forall_le {T ι : Type*} [PartialOrder T] [Finite T]
    {r : T} (hr : ∀ x : T, r ≤ x) [Fintype ι] (S : ι → Type*)
    [∀ i, PartialOrder (S i)] [∀ i, Finite (S i)]
    (e : {x : T // x ≠ r} ≃o Σ i : ι, S i) :
    (linearExtensionCount T : ℚ) =
      ((Nat.card T - 1)! : ℚ) / (∏ i : ι, ((Nat.card (S i))! : ℚ)) *
        ∏ i : ι, (linearExtensionCount (S i) : ℚ) := by
  rw [linearExtensionCount_subtype_ne_of_forall_le hr, e.linearExtensionCount_eq,
    cast_linearExtensionCount_sigma, sum_natCard_eq_natCard_sub_one r S e.toEquiv]

/-- Maximum-rooted tree multinomial recurrence: if $T$ has a greatest element $t$ and
$T \setminus \{t\} \simeq_o \Sigma_{i : \iota} S_i$, then $e(T)$ equals the multinomial
coefficient $\mathrm{multinomial}(\mathrm{univ}, |S_i|)$ times $\prod_i e(S_i)$. -/
theorem linearExtensionCount_eq_multinomial_of_forall_ge {T ι : Type*} [PartialOrder T] [Finite T]
    {t : T} (ht : ∀ x : T, x ≤ t) [Fintype ι] (S : ι → Type*)
    [∀ i, PartialOrder (S i)] [∀ i, Finite (S i)]
    (e : {x : T // x ≠ t} ≃o Σ i : ι, S i) :
    linearExtensionCount T =
      Nat.multinomial Finset.univ (fun i ↦ Nat.card (S i)) *
        ∏ i : ι, linearExtensionCount (S i) := by
  rw [linearExtensionCount_subtype_ne_of_forall_ge ht, e.linearExtensionCount_eq,
    linearExtensionCount_sigma_eq_multinomial_mul_prod]

/-- Factorial-cleared maximum-rooted tree recurrence:
$(\prod_i |S_i|!) \cdot e(T) = (|T| - 1)! \cdot \prod_i e(S_i)$. -/
theorem prod_factorial_mul_linearExtensionCount_of_forall_ge {T ι : Type*} [PartialOrder T]
    [Finite T] {t : T} (ht : ∀ x : T, x ≤ t) [Fintype ι] (S : ι → Type*)
    [∀ i, PartialOrder (S i)] [∀ i, Finite (S i)]
    (e : {x : T // x ≠ t} ≃o Σ i : ι, S i) :
    (∏ i : ι, (Nat.card (S i))!) * linearExtensionCount T =
      (Nat.card T - 1)! * ∏ i : ι, linearExtensionCount (S i) := by
  rw [linearExtensionCount_subtype_ne_of_forall_ge ht, e.linearExtensionCount_eq,
    prod_factorial_mul_linearExtensionCount_sigma, sum_natCard_eq_natCard_sub_one t S e.toEquiv]

/-- Exact `ℕ`-division maximum-rooted tree recurrence:
$e(T) = ((|T| - 1)! / \prod_i |S_i|!) \cdot \prod_i e(S_i)$. -/
theorem linearExtensionCount_eq_factorial_div_of_forall_ge {T ι : Type*} [PartialOrder T]
    [Finite T] {t : T} (ht : ∀ x : T, x ≤ t) [Fintype ι] (S : ι → Type*)
    [∀ i, PartialOrder (S i)] [∀ i, Finite (S i)]
    (e : {x : T // x ≠ t} ≃o Σ i : ι, S i) :
    linearExtensionCount T =
      ((Nat.card T - 1)! / ∏ i : ι, (Nat.card (S i))!) *
        ∏ i : ι, linearExtensionCount (S i) := by
  rw [linearExtensionCount_subtype_ne_of_forall_ge ht, e.linearExtensionCount_eq,
    linearExtensionCount_sigma_eq_factorial_div_mul_prod,
    sum_natCard_eq_natCard_sub_one t S e.toEquiv]

/-- Rational maximum-rooted tree recurrence in $\mathbb{Q}$. -/
theorem cast_linearExtensionCount_of_forall_ge {T ι : Type*} [PartialOrder T] [Finite T]
    {t : T} (ht : ∀ x : T, x ≤ t) [Fintype ι] (S : ι → Type*)
    [∀ i, PartialOrder (S i)] [∀ i, Finite (S i)]
    (e : {x : T // x ≠ t} ≃o Σ i : ι, S i) :
    (linearExtensionCount T : ℚ) =
      ((Nat.card T - 1)! : ℚ) / (∏ i : ι, ((Nat.card (S i))! : ℚ)) *
        ∏ i : ι, (linearExtensionCount (S i) : ℚ) := by
  rw [linearExtensionCount_subtype_ne_of_forall_ge ht, e.linearExtensionCount_eq,
    cast_linearExtensionCount_sigma, sum_natCard_eq_natCard_sub_one t S e.toEquiv]

end RootedTreeRecurrence

section HookLengthFormula

/-- Knuth–Björner–Wachs hook-length formula for finite forest posets:
$(\prod_{u \in P} h^+_P(u)) \cdot e(P) = |P|!$. -/
theorem IsForestPoset.prod_posetHookLength_mul_linearExtensionCount {P : Type*} [PartialOrder P]
    [Fintype P] (hP : IsForestPoset P) :
    (∏ u : P, posetHookLength u) * linearExtensionCount P = (Fintype.card P)! := by
  revert P
  intro P _ _ hP
  generalize hn : Fintype.card P = n
  induction n using Nat.strong_induction_on generalizing P with
  | ind n ih =>
    classical
    let φ := hP.orderIsoSigmaIsMin
    let T : {r : P // IsMin r} → Type _ := fun r ↦ {x : P // (r : P) ≤ x}
    have hcone : ∀ r : {r : P // IsMin r},
        (∏ u : T r, posetHookLength u) * linearExtensionCount (T r) =
          (Nat.card (T r))! := by
      intro r
      let r₀ : T r := ⟨r.1, le_rfl⟩
      have hr₀ : ∀ x : T r, r₀ ≤ x := fun x ↦ x.2
      have hT_pos : 0 < Fintype.card (T r) := Fintype.card_pos_iff.mpr ⟨r₀⟩
      have hS_lt : Fintype.card {x : T r // x ≠ r₀} < n := by
        rw [card_subtype_ne, ← hn]
        have hle : Fintype.card (T r) ≤ Fintype.card P :=
          Fintype.card_le_of_injective Subtype.val Subtype.val_injective
        omega
      have hih := ih (Fintype.card {x : T r // x ≠ r₀}) hS_lt
        ((hP.subtype _).subtype _) rfl
      rw [prod_posetHookLength_eq_natCard_mul_prod_subtype_ne hr₀,
        linearExtensionCount_subtype_ne_of_forall_le hr₀, mul_assoc, hih,
        card_subtype_ne, Nat.card_eq_fintype_card, Nat.mul_factorial_pred hT_pos.ne']
    have hprod_hook :
        (∏ u : P, posetHookLength u) = ∏ r : {r : P // IsMin r}, ∏ u : T r, posetHookLength u := by
      calc
        ∏ u : P, posetHookLength u = ∏ s : Σ r : {r : P // IsMin r}, T r, posetHookLength s :=
          Fintype.prod_equiv φ.toEquiv _ _ fun u ↦ (φ.posetHookLength_apply u).symm
        _ = ∏ r : {r : P // IsMin r}, ∏ u : T r, posetHookLength u := by
          rw [Fintype.prod_sigma]
          refine Finset.prod_congr rfl fun r _ ↦ Finset.prod_congr rfl fun u _ ↦ ?_
          exact posetHookLength_sigma r u
    have hsum_card : (∑ r : {r : P // IsMin r}, Nat.card (T r)) = Fintype.card P := by
      simp only [Nat.card_eq_fintype_card]
      rw [← Fintype.card_sigma]
      exact (Fintype.card_congr φ.toEquiv).symm
    calc
      (∏ u : P, posetHookLength u) * linearExtensionCount P
          = (∏ r : {r : P // IsMin r}, ∏ u : T r, posetHookLength u) *
              (Nat.multinomial Finset.univ (fun r ↦ Nat.card (T r)) *
                ∏ r : {r : P // IsMin r}, linearExtensionCount (T r)) := by
            rw [hprod_hook, φ.linearExtensionCount_eq,
              linearExtensionCount_sigma_eq_multinomial_mul_prod]
      _ = Nat.multinomial Finset.univ (fun r ↦ Nat.card (T r)) *
            ∏ r : {r : P // IsMin r},
              ((∏ u : T r, posetHookLength u) * linearExtensionCount (T r)) := by
            rw [Finset.prod_mul_distrib]
            ring
      _ = (∏ r : {r : P // IsMin r}, (Nat.card (T r))!) *
            Nat.multinomial Finset.univ (fun r ↦ Nat.card (T r)) := by
            rw [Finset.prod_congr rfl fun r _ ↦ hcone r, mul_comm]
      _ = (∑ r : {r : P // IsMin r}, Nat.card (T r))! := Nat.multinomial_spec _ _
      _ = n ! := by rw [hsum_card, hn]

/-- In a finite forest poset $P$, the product $\prod_{u \in P} h^+_P(u)$ divides $|P|!$. -/
theorem IsForestPoset.prod_posetHookLength_dvd_factorial {P : Type*} [PartialOrder P] [Fintype P]
    (hP : IsForestPoset P) :
    (∏ u : P, posetHookLength u) ∣ (Fintype.card P)! :=
  ⟨linearExtensionCount P, hP.prod_posetHookLength_mul_linearExtensionCount.symm⟩

/-- Exact `ℕ`-division hook-length formula on finite forest posets:
$e(P) = |P|! / \prod_{u \in P} h^+_P(u)$. -/
theorem IsForestPoset.linearExtensionCount_eq_div {P : Type*} [PartialOrder P] [Fintype P]
    (hP : IsForestPoset P) :
    linearExtensionCount P = (Fintype.card P)! / ∏ u : P, posetHookLength u := by
  have hprod_pos : 0 < ∏ u : P, posetHookLength u :=
    Finset.prod_pos fun u _ ↦ posetHookLength_pos u
  exact Nat.eq_div_of_mul_eq_right hprod_pos.ne' hP.prod_posetHookLength_mul_linearExtensionCount

/-- Rational hook-length formula on finite forest posets:
$e(P) = \frac{|P|!}{\prod_{u \in P} h^+_P(u)}$ in $\mathbb{Q}$. -/
theorem IsForestPoset.cast_linearExtensionCount_eq {P : Type*} [PartialOrder P] [Fintype P]
    (hP : IsForestPoset P) :
    (linearExtensionCount P : ℚ) =
      ((Fintype.card P)! : ℚ) / ∏ u : P, (posetHookLength u : ℚ) := by
  have hprod_ne : (∏ u : P, (posetHookLength u : ℚ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun u _ ↦ Nat.cast_ne_zero.mpr (posetHookLength_pos u).ne'
  rw [eq_div_iff hprod_ne, mul_comm]
  exact_mod_cast hP.prod_posetHookLength_mul_linearExtensionCount

/-- Dual Knuth–Björner–Wachs hook-length formula for finite dual forest posets:
$(\prod_{u \in P} h^-_P(u)) \cdot e(P) = |P|!$. -/
theorem IsDualForestPoset.prod_posetLowerHookLength_mul_linearExtensionCount {P : Type*}
    [PartialOrder P] [Fintype P] (hP : IsDualForestPoset P) :
    (∏ u : P, posetLowerHookLength u) * linearExtensionCount P = (Fintype.card P)! := by
  have hprod : (∏ u : P, posetLowerHookLength u) = ∏ u : Pᵒᵈ, posetHookLength u :=
    Fintype.prod_equiv OrderDual.toDual _ _ fun u ↦ (posetHookLength_orderDual u).symm
  rw [hprod, ← linearExtensionCount_orderDual P, ← Fintype.card_orderDual]
  exact hP.orderDual.prod_posetHookLength_mul_linearExtensionCount

/-- In a finite dual forest poset $P$, the product $\prod_{u \in P} h^-_P(u)$ divides $|P|!$. -/
theorem IsDualForestPoset.prod_posetLowerHookLength_dvd_factorial {P : Type*} [PartialOrder P]
    [Fintype P] (hP : IsDualForestPoset P) :
    (∏ u : P, posetLowerHookLength u) ∣ (Fintype.card P)! :=
  ⟨linearExtensionCount P, hP.prod_posetLowerHookLength_mul_linearExtensionCount.symm⟩

/-- Exact `ℕ`-division dual hook-length formula on finite dual forest posets:
$e(P) = |P|! / \prod_{u \in P} h^-_P(u)$. -/
theorem IsDualForestPoset.linearExtensionCount_eq_div {P : Type*} [PartialOrder P] [Fintype P]
    (hP : IsDualForestPoset P) :
    linearExtensionCount P = (Fintype.card P)! / ∏ u : P, posetLowerHookLength u := by
  have hprod_pos : 0 < ∏ u : P, posetLowerHookLength u :=
    Finset.prod_pos fun u _ ↦ posetLowerHookLength_pos u
  exact Nat.eq_div_of_mul_eq_right hprod_pos.ne'
    hP.prod_posetLowerHookLength_mul_linearExtensionCount

/-- Rational dual hook-length formula on finite dual forest posets:
$e(P) = \frac{|P|!}{\prod_{u \in P} h^-_P(u)}$ in $\mathbb{Q}$. -/
theorem IsDualForestPoset.cast_linearExtensionCount_eq {P : Type*} [PartialOrder P] [Fintype P]
    (hP : IsDualForestPoset P) :
    (linearExtensionCount P : ℚ) =
      ((Fintype.card P)! : ℚ) / ∏ u : P, (posetLowerHookLength u : ℚ) := by
  have hprod_ne : (∏ u : P, (posetLowerHookLength u : ℚ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun u _ ↦ Nat.cast_ne_zero.mpr (posetLowerHookLength_pos u).ne'
  rw [eq_div_iff hprod_ne, mul_comm]
  exact_mod_cast hP.prod_posetLowerHookLength_mul_linearExtensionCount

end HookLengthFormula

section FirstFiberEquiv

/-- For a minimal element $r$ of a nonempty finite poset $P$, restricting to indices
$1, \dots, |P| - 1$ establishes a canonical bijection between the linear extensions of $P$ starting
at $r$ and the linear extensions of the induced subposet $\{x : P \mid x \ne r\}$. -/
noncomputable def linearExtensionFirstFiberEquiv {P : Type*} [PartialOrder P] [Fintype P]
    (h0 : 0 < Fintype.card P) {r : P} (hr : IsMin r) [Fintype {x : P // x ≠ r}] :
    {e : {e : Fin (Fintype.card P) ≃ P // e.IsLinearExtension} // e.1 ⟨0, h0⟩ = r} ≃
      {e' : Fin (Fintype.card {x : P // x ≠ r}) ≃ {x : P // x ≠ r} //
        e'.IsLinearExtension} where
  toFun e :=
    ⟨{
      toFun := fun i ↦
        have hi : (i : ℕ) + 1 < Fintype.card P := by
          have hc := card_subtype_ne r
          have hlt := i.isLt
          omega
        ⟨e.1.1 ⟨(i : ℕ) + 1, hi⟩, fun heq ↦ by
          have hinj := e.1.1.injective (heq.trans e.2.symm)
          have hval := congr_arg Fin.val hinj
          simp at hval⟩
      invFun := fun x ↦
        have hpos : 0 < (e.1.1.symm x.1 : ℕ) := by
          refine Nat.pos_of_ne_zero fun hz ↦ x.2 ?_
          have hfin : e.1.1.symm x.1 = ⟨0, h0⟩ := Fin.ext hz
          simpa only [Equiv.apply_symm_apply, e.2] using congr_arg e.1.1 hfin
        ⟨(e.1.1.symm x.1 : ℕ) - 1, by
          rw [card_subtype_ne]
          have hlt := (e.1.1.symm x.1).isLt
          omega⟩
      left_inv := fun i ↦ by ext; simp
      right_inv := fun x ↦ by
        ext
        have hpos : 0 < (e.1.1.symm x.1 : ℕ) := by
          refine Nat.pos_of_ne_zero fun hz ↦ x.2 ?_
          have hfin : e.1.1.symm x.1 = ⟨0, h0⟩ := Fin.ext hz
          simpa only [Equiv.apply_symm_apply, e.2] using congr_arg e.1.1 hfin
        have hfin : ⟨(e.1.1.symm x.1 : ℕ) - 1 + 1, by omega⟩ = e.1.1.symm x.1 := by
          ext; dsimp; omega
        simp [hfin] }, fun i j hij ↦ by
      have hc := card_subtype_ne r
      have hi : (i : ℕ) + 1 < Fintype.card P := by have := i.isLt; omega
      have hj : (j : ℕ) + 1 < Fintype.card P := by have := j.isLt; omega
      have hij' : e.1.1 ⟨(i : ℕ) + 1, hi⟩ ≤ e.1.1 ⟨(j : ℕ) + 1, hj⟩ := hij
      have hle := Fin.le_def.mp (e.1.2 hij')
      exact Fin.le_def.mpr (by dsimp at hle ⊢; omega)⟩
  invFun e' :=
    let _ : DecidableEq P := Classical.decEq P
    have hcard : Fintype.card P = Fintype.card {x : P // x ≠ r} + 1 := by
      rw [card_subtype_ne]; omega
    let extEquiv : Fin (Fintype.card P) ≃ P :=
      (finCongr hcard).trans
        ((finSuccEquiv (Fintype.card {x : P // x ≠ r})).trans
          ((Equiv.optionCongr e'.1).trans (Equiv.optionSubtypeNe r)))
    have hzero : extEquiv ⟨0, h0⟩ = r := by
      have hc : finCongr hcard ⟨0, h0⟩ = 0 := by ext; rfl
      simp [extEquiv, hc]
    have hsucc : ∀ j : Fin (Fintype.card {x : P // x ≠ r}),
        extEquiv ⟨(j : ℕ) + 1, by have hj := j.isLt; omega⟩ = (e'.1 j).1 := by
      intro j
      have hc : finCongr hcard ⟨(j : ℕ) + 1, by have hj := j.isLt; omega⟩ = j.succ := by
        ext; rfl
      dsimp only [extEquiv]
      rw [Equiv.trans_apply, hc, Equiv.trans_apply, finSuccEquiv_succ]
      simp
    ⟨⟨extEquiv, fun i j hij ↦ by
      rcases Nat.eq_zero_or_pos (i : ℕ) with hi0 | hi_pos
      · exact Fin.le_def.mpr (hi0 ▸ Nat.zero_le _)
      · have hi_sub : (i : ℕ) - 1 < Fintype.card {x : P // x ≠ r} := by
          have := i.isLt; omega
        let i' : Fin (Fintype.card {x : P // x ≠ r}) := ⟨(i : ℕ) - 1, hi_sub⟩
        have hi_eq : i = ⟨(i' : ℕ) + 1, by have := i'.isLt; omega⟩ := by
          ext; dsimp [i']; omega
        rcases Nat.eq_zero_or_pos (j : ℕ) with hj0 | hj_pos
        · have hj_eq : j = ⟨0, h0⟩ := Fin.ext hj0
          rw [hi_eq, hj_eq, hsucc i', hzero] at hij
          exact ((e'.1 i').2 (le_antisymm hij (hr hij))).elim
        · have hj_sub : (j : ℕ) - 1 < Fintype.card {x : P // x ≠ r} := by
            have := j.isLt; omega
          let j' : Fin (Fintype.card {x : P // x ≠ r}) := ⟨(j : ℕ) - 1, hj_sub⟩
          have hj_eq : j = ⟨(j' : ℕ) + 1, by have := j'.isLt; omega⟩ := by
            ext; dsimp [j']; omega
          rw [hi_eq, hj_eq, hsucc i', hsucc j'] at hij
          have hle := Fin.le_def.mp (e'.2 hij)
          exact Fin.le_def.mpr (by dsimp [i', j'] at hle; omega)⟩, hzero⟩
  left_inv e := by
    let _ : DecidableEq P := Classical.decEq P
    have hcard : Fintype.card P = Fintype.card {x : P // x ≠ r} + 1 := by
      rw [card_subtype_ne]; omega
    apply Subtype.ext
    apply Subtype.ext
    ext i
    dsimp only [Equiv.coe_fn_symm_mk]
    rcases Nat.eq_zero_or_pos (i : ℕ) with hi0 | hi_pos
    · have hi_eq : i = ⟨0, h0⟩ := Fin.ext hi0
      have hc : finCongr hcard ⟨0, h0⟩ = 0 := by ext; rfl
      simp [hi_eq, hc, e.2]
    · have hi_sub : (i : ℕ) - 1 < Fintype.card {x : P // x ≠ r} := by
        have := i.isLt; omega
      let i' : Fin (Fintype.card {x : P // x ≠ r}) := ⟨(i : ℕ) - 1, hi_sub⟩
      have hc : finCongr hcard i = i'.succ := by ext; simp [i']; omega
      rw [Equiv.trans_apply, hc, Equiv.trans_apply, finSuccEquiv_succ]
      simp only [Equiv.trans_apply, Equiv.optionCongr_apply, Option.map_some,
        Equiv.optionSubtypeNe_some, Equiv.coe_fn_mk]
      congr 1
      ext
      simp [i']
      omega
  right_inv e' := by
    let _ : DecidableEq P := Classical.decEq P
    have hcard : Fintype.card P = Fintype.card {x : P // x ≠ r} + 1 := by
      rw [card_subtype_ne]; omega
    apply Subtype.ext
    ext i
    dsimp only [Equiv.coe_fn_mk]
    have hc : finCongr hcard ⟨(i : ℕ) + 1, by have hi := i.isLt; omega⟩ = i.succ := by
      ext; rfl
    rw [Equiv.trans_apply, hc, Equiv.trans_apply, finSuccEquiv_succ]
    simp

@[simp, grind =]
lemma coe_linearExtensionFirstFiberEquiv_apply {P : Type*} [PartialOrder P] [Fintype P]
    (h0 : 0 < Fintype.card P) {r : P} (hr : IsMin r) [Fintype {x : P // x ≠ r}]
    (e : {e : {e : Fin (Fintype.card P) ≃ P // e.IsLinearExtension} // e.1 ⟨0, h0⟩ = r})
    (i : Fin (Fintype.card {x : P // x ≠ r})) :
    ((linearExtensionFirstFiberEquiv h0 hr e).1 i).1 =
      e.1.1 ⟨(i : ℕ) + 1, by
        have hc := card_subtype_ne r
        have hi := i.isLt
        omega⟩ :=
  rfl

@[simp, grind =]
lemma coe_linearExtensionFirstFiberEquiv_symm_apply_zero {P : Type*} [PartialOrder P]
    [Fintype P] (h0 : 0 < Fintype.card P) {r : P} (hr : IsMin r) [Fintype {x : P // x ≠ r}]
    (e' : {e' : Fin (Fintype.card {x : P // x ≠ r}) ≃ {x : P // x ≠ r} //
      e'.IsLinearExtension}) :
    ((linearExtensionFirstFiberEquiv h0 hr).symm e').1.1 ⟨0, h0⟩ = r :=
  ((linearExtensionFirstFiberEquiv h0 hr).symm e').2

@[simp, grind =]
lemma coe_linearExtensionFirstFiberEquiv_symm_apply_succ {P : Type*} [PartialOrder P]
    [Fintype P] (h0 : 0 < Fintype.card P) {r : P} (hr : IsMin r) [Fintype {x : P // x ≠ r}]
    (e' : {e' : Fin (Fintype.card {x : P // x ≠ r}) ≃ {x : P // x ≠ r} //
      e'.IsLinearExtension})
    (j : Fin (Fintype.card {x : P // x ≠ r})) :
    ((linearExtensionFirstFiberEquiv h0 hr).symm e').1.1
      ⟨(j : ℕ) + 1, by
        have hc := card_subtype_ne r
        have hj := j.isLt
        omega⟩ = (e'.1 j).1 := by
  let _ : DecidableEq P := Classical.decEq P
  have hcard : Fintype.card P = Fintype.card {x : P // x ≠ r} + 1 := by
    rw [card_subtype_ne]; omega
  have hc : finCongr hcard ⟨(j : ℕ) + 1, by have hj := j.isLt; omega⟩ = j.succ := by
    ext; rfl
  dsimp only [linearExtensionFirstFiberEquiv, Equiv.coe_fn_symm_mk]
  rw [Equiv.trans_apply, hc, Equiv.trans_apply, finSuccEquiv_succ]
  simp

end FirstFiberEquiv

section StarForestPoset

/-- Disjoint $k$-star forest poset with root index type $R$, free-leaf index type $A$, and
branching degree $k$ per root. -/
inductive StarForestPoset (R A : Type*) (k : ℕ) : Type _ where
  | root (r : R) : StarForestPoset R A k
  | freeLeaf (a : A) : StarForestPoset R A k
  | child (r : R) (i : Fin k) : StarForestPoset R A k
  deriving DecidableEq

/-- Root indicator on `Order.StarForestPoset`: `true` on roots and `false` on free leaves and
children. -/
def StarForestPoset.isRoot {R A : Type*} {k : ℕ} : StarForestPoset R A k → Bool
  | .root _ => true
  | .freeLeaf _ => false
  | .child _ _ => false

@[simp, grind =]
lemma StarForestPoset.isRoot_root {R A : Type*} {k : ℕ} (r : R) :
    (StarForestPoset.root r : StarForestPoset R A k).isRoot = true := rfl

@[simp, grind =]
lemma StarForestPoset.isRoot_freeLeaf {R A : Type*} {k : ℕ} (a : A) :
    (StarForestPoset.freeLeaf a : StarForestPoset R A k).isRoot = false := rfl

@[simp, grind =]
lemma StarForestPoset.isRoot_child {R A : Type*} {k : ℕ} (r : R) (i : Fin k) :
    (StarForestPoset.child r i : StarForestPoset R A k).isRoot = false := rfl

instance instPartialOrderStarForestPoset {R A : Type*} {k : ℕ} :
    PartialOrder (StarForestPoset R A k) where
  le x y := x = y ∨ ∃ r i, x = .root r ∧ y = .child r i
  le_refl _ := Or.inl rfl
  le_trans _ _ _ hxy hyz := by
    rcases hxy with rfl | ⟨r, i, rfl, rfl⟩
    · exact hyz
    · rcases hyz with rfl | ⟨_, _, h, _⟩
      · exact Or.inr ⟨r, i, rfl, rfl⟩
      · cases h
  le_antisymm _ _ hxy hyx := by
    rcases hxy with rfl | ⟨_, _, rfl, rfl⟩
    · rfl
    · rcases hyx with h | ⟨_, _, h, _⟩ <;> cases h

/-- Order characterization on `Order.StarForestPoset`: $x \le y$ holds iff $x = y$ or $x$ is the
root of the star containing child $y$. -/
theorem StarForestPoset.le_iff {R A : Type*} {k : ℕ} (x y : StarForestPoset R A k) :
    x ≤ y ↔ x = y ∨ ∃ r i, x = .root r ∧ y = .child r i :=
  Iff.rfl

/-- Strict order characterization on `Order.StarForestPoset`: $x < y$ holds iff $x$ is the root
of the star containing child $y$. -/
theorem StarForestPoset.lt_iff {R A : Type*} {k : ℕ} (x y : StarForestPoset R A k) :
    x < y ↔ ∃ r i, x = .root r ∧ y = .child r i := by
  rw [lt_iff_le_not_ge, StarForestPoset.le_iff, StarForestPoset.le_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨rfl | h, hnot⟩
    · exact (hnot (Or.inl rfl)).elim
    · exact h
  · rintro ⟨r, i, rfl, rfl⟩
    refine ⟨Or.inr ⟨r, i, rfl, rfl⟩, ?_⟩
    rintro (h | ⟨_, _, h, _⟩) <;> cases h

@[simp, grind =]
lemma StarForestPoset.root_le_root_iff {R A : Type*} {k : ℕ} (r r' : R) :
    (StarForestPoset.root r : StarForestPoset R A k) ≤ .root r' ↔ r = r' := by
  simp [StarForestPoset.le_iff]

@[simp, grind =]
lemma StarForestPoset.root_le_freeLeaf_iff {R A : Type*} {k : ℕ} (r : R) (a : A) :
    (StarForestPoset.root r : StarForestPoset R A k) ≤ .freeLeaf a ↔ False := by
  simp [StarForestPoset.le_iff]

@[simp, grind =]
lemma StarForestPoset.root_le_child_iff {R A : Type*} {k : ℕ} (r r' : R) (i : Fin k) :
    (StarForestPoset.root r : StarForestPoset R A k) ≤ .child r' i ↔ r = r' := by
  simp [StarForestPoset.le_iff, eq_comm]

@[simp, grind =]
lemma StarForestPoset.freeLeaf_le_root_iff {R A : Type*} {k : ℕ} (a : A) (r : R) :
    (StarForestPoset.freeLeaf a : StarForestPoset R A k) ≤ .root r ↔ False := by
  simp [StarForestPoset.le_iff]

@[simp, grind =]
lemma StarForestPoset.freeLeaf_le_freeLeaf_iff {R A : Type*} {k : ℕ} (a a' : A) :
    (StarForestPoset.freeLeaf a : StarForestPoset R A k) ≤ .freeLeaf a' ↔ a = a' := by
  simp [StarForestPoset.le_iff]

@[simp, grind =]
lemma StarForestPoset.freeLeaf_le_child_iff {R A : Type*} {k : ℕ} (a : A) (r : R) (i : Fin k) :
    (StarForestPoset.freeLeaf a : StarForestPoset R A k) ≤ .child r i ↔ False := by
  simp [StarForestPoset.le_iff]

@[simp, grind =]
lemma StarForestPoset.child_le_root_iff {R A : Type*} {k : ℕ} (r r' : R) (i : Fin k) :
    (StarForestPoset.child r i : StarForestPoset R A k) ≤ .root r' ↔ False := by
  simp [StarForestPoset.le_iff]

@[simp, grind =]
lemma StarForestPoset.child_le_freeLeaf_iff {R A : Type*} {k : ℕ} (r : R) (i : Fin k) (a : A) :
    (StarForestPoset.child r i : StarForestPoset R A k) ≤ .freeLeaf a ↔ False := by
  simp [StarForestPoset.le_iff]

@[simp, grind =]
lemma StarForestPoset.child_le_child_iff {R A : Type*} {k : ℕ} (r r' : R) (i i' : Fin k) :
    (StarForestPoset.child r i : StarForestPoset R A k) ≤ .child r' i' ↔ r = r' ∧ i = i' := by
  simp [StarForestPoset.le_iff]

instance instDecidableLEStarForestPoset {R A : Type*} [DecidableEq R] [DecidableEq A] (k : ℕ) :
    DecidableRel (α := StarForestPoset R A k) (· ≤ ·)
  | .root r, .root r' => decidable_of_iff (r = r') (StarForestPoset.root_le_root_iff r r').symm
  | .root r, .freeLeaf a => isFalse (StarForestPoset.root_le_freeLeaf_iff r a).mp
  | .root r, .child r' i =>
    decidable_of_iff (r = r') (StarForestPoset.root_le_child_iff r r' i).symm
  | .freeLeaf a, .root r => isFalse (StarForestPoset.freeLeaf_le_root_iff a r).mp
  | .freeLeaf a, .freeLeaf a' =>
    decidable_of_iff (a = a') (StarForestPoset.freeLeaf_le_freeLeaf_iff a a').symm
  | .freeLeaf a, .child r i => isFalse (StarForestPoset.freeLeaf_le_child_iff a r i).mp
  | .child r i, .root r' => isFalse (StarForestPoset.child_le_root_iff r r' i).mp
  | .child r i, .freeLeaf a => isFalse (StarForestPoset.child_le_freeLeaf_iff r i a).mp
  | .child r i, .child r' i' =>
    decidable_of_iff (r = r' ∧ i = i') (StarForestPoset.child_le_child_iff r r' i i').symm

/-- Canonical equivalence identifying `Order.StarForestPoset R A k` with
$R \oplus (A \oplus R \times \mathrm{Fin}\, k)$. -/
def starForestPosetEquivSum (R A : Type*) (k : ℕ) :
    StarForestPoset R A k ≃ R ⊕ (A ⊕ R × Fin k) where
  toFun
    | .root r => Sum.inl r
    | .freeLeaf a => Sum.inr (Sum.inl a)
    | .child r i => Sum.inr (Sum.inr (r, i))
  invFun
    | Sum.inl r => .root r
    | Sum.inr (Sum.inl a) => .freeLeaf a
    | Sum.inr (Sum.inr (r, i)) => .child r i
  left_inv
    | .root _ => rfl
    | .freeLeaf _ => rfl
    | .child _ _ => rfl
  right_inv
    | Sum.inl _ => rfl
    | Sum.inr (Sum.inl _) => rfl
    | Sum.inr (Sum.inr (_, _)) => rfl

instance instFintypeStarForestPoset {R A : Type*} [Fintype R] [Fintype A] (k : ℕ) :
    Fintype (StarForestPoset R A k) :=
  Fintype.ofEquiv (R ⊕ (A ⊕ R × Fin k)) (starForestPosetEquivSum R A k).symm

/-- Cardinality of a finite $k$-star forest poset:
$|\mathrm{StarForestPoset}\, R\, A\, k| = (k + 1) |R| + |A|$. -/
@[simp]
theorem card_starForestPoset (R A : Type*) [Fintype R] [Fintype A] (k : ℕ) :
    Fintype.card (StarForestPoset R A k) = (k + 1) * Fintype.card R + Fintype.card A := by
  rw [Fintype.card_congr (starForestPosetEquivSum R A k), Fintype.card_sum, Fintype.card_sum,
    Fintype.card_prod, Fintype.card_fin]
  ring

/-- Every `Order.StarForestPoset` is a forest poset. -/
theorem isForestPoset_starForestPoset (R A : Type*) (k : ℕ) :
    IsForestPoset (StarForestPoset R A k) := by
  intro x x' y hxy hx'y
  rcases hxy with rfl | ⟨r, i, rfl, rfl⟩
  · exact Or.inr hx'y
  · rcases hx'y with rfl | ⟨_, _, rfl, heq⟩
    · exact Or.inl (Or.inr ⟨r, i, rfl, rfl⟩)
    · cases heq
      exact Or.inl le_rfl

/-- Every root element of `Order.StarForestPoset` is minimal. -/
@[simp]
lemma isMin_starForestPoset_root {R A : Type*} {k : ℕ} (r : R) :
    IsMin (StarForestPoset.root r : StarForestPoset R A k) := by
  intro y hy
  rcases hy with rfl | ⟨_, _, _, h⟩
  · exact le_rfl
  · cases h

/-- Every free leaf of `Order.StarForestPoset` is minimal. -/
@[simp]
lemma isMin_starForestPoset_freeLeaf {R A : Type*} {k : ℕ} (a : A) :
    IsMin (StarForestPoset.freeLeaf a : StarForestPoset R A k) := by
  intro y hy
  rcases hy with rfl | ⟨_, _, _, h⟩
  · exact le_rfl
  · cases h

/-- No child element of `Order.StarForestPoset` is minimal. -/
@[simp]
lemma not_isMin_starForestPoset_child {R A : Type*} {k : ℕ} (r : R) (i : Fin k) :
    ¬ IsMin (StarForestPoset.child r i : StarForestPoset R A k) := by
  intro h
  have hle : (StarForestPoset.child r i : StarForestPoset R A k) ≤ .root r :=
    h (Or.inr ⟨r, i, rfl, rfl⟩)
  simp at hle

/-- Minimal elements of `Order.StarForestPoset` are precisely roots and free leaves. -/
theorem isMin_iff_starForestPoset {R A : Type*} {k : ℕ} (x : StarForestPoset R A k) :
    IsMin x ↔ (∃ r, x = .root r) ∨ (∃ a, x = .freeLeaf a) := by
  rcases x with r | a | ⟨r, i⟩
  · exact iff_of_true (isMin_starForestPoset_root r) (Or.inl ⟨r, rfl⟩)
  · exact iff_of_true (isMin_starForestPoset_freeLeaf a) (Or.inr ⟨a, rfl⟩)
  · refine iff_of_false (not_isMin_starForestPoset_child r i) ?_
    rintro (⟨_, h⟩ | ⟨_, h⟩) <;> cases h

/-- Deleting a free leaf $\mathrm{freeLeaf}\, a_0$ from `Order.StarForestPoset R A k` yields an
order isomorphism onto `Order.StarForestPoset R {a : A // a ≠ a₀} k`. -/
def starForestPosetSubtypeNeFreeLeafOrderIso {R A : Type*} (k : ℕ) (a₀ : A) :
    {x : StarForestPoset R A k // x ≠ .freeLeaf a₀} ≃o
      StarForestPoset R {a : A // a ≠ a₀} k where
  toFun
    | ⟨.root r, _⟩ => .root r
    | ⟨.freeLeaf a, ha⟩ => .freeLeaf ⟨a, fun h ↦ ha (congrArg StarForestPoset.freeLeaf h)⟩
    | ⟨.child r i, _⟩ => .child r i
  invFun
    | .root r => ⟨.root r, by simp⟩
    | .freeLeaf a => ⟨.freeLeaf a.1, by simp [a.2]⟩
    | .child r i => ⟨.child r i, by simp⟩
  left_inv x := by rcases x with ⟨_ | _ | ⟨_, _⟩, _⟩ <;> rfl
  right_inv y := by rcases y with _ | ⟨_, _⟩ | ⟨_, _⟩ <;> rfl
  map_rel_iff' := by
    rintro ⟨x₁, hx₁⟩ ⟨x₂, hx₂⟩
    rcases x₁ with r₁ | a₁ | ⟨r₁, i₁⟩ <;> rcases x₂ with r₂ | a₂ | ⟨r₂, i₂⟩ <;> simp

@[simp, grind =]
lemma starForestPosetSubtypeNeFreeLeafOrderIso_isRoot {R A : Type*} (k : ℕ) (a₀ : A)
    (x : {x : StarForestPoset R A k // x ≠ .freeLeaf a₀}) :
    (starForestPosetSubtypeNeFreeLeafOrderIso k a₀ x).isRoot = x.1.isRoot := by
  rcases x with ⟨_ | _ | ⟨_, _⟩, _⟩ <;> rfl

/-- Deleting a root $\mathrm{root}\, r_0$ from `Order.StarForestPoset R A k` frees its $k$ children
as isolated free leaves, yielding an order isomorphism onto
`Order.StarForestPoset {r : R // r ≠ r₀} (A ⊕ Fin k) k`. -/
noncomputable def starForestPosetSubtypeNeRootOrderIso {R A : Type*} (k : ℕ) (r₀ : R) :
    {x : StarForestPoset R A k // x ≠ .root r₀} ≃o
      StarForestPoset {r : R // r ≠ r₀} (A ⊕ Fin k) k where
  toFun x := by
    classical
    exact match x with
    | ⟨.root r, hr⟩ => .root ⟨r, fun h ↦ hr (congrArg StarForestPoset.root h)⟩
    | ⟨.freeLeaf a, _⟩ => .freeLeaf (Sum.inl a)
    | ⟨.child r i, _⟩ =>
      if hr : r = r₀ then .freeLeaf (Sum.inr i)
      else .child ⟨r, hr⟩ i
  invFun
    | .root r => ⟨.root r.1, by simp [r.2]⟩
    | .freeLeaf (Sum.inl a) => ⟨.freeLeaf a, by simp⟩
    | .freeLeaf (Sum.inr i) => ⟨.child r₀ i, by simp⟩
    | .child r i => ⟨.child r.1 i, by simp⟩
  left_inv x := by
    classical
    rcases x with ⟨r | a | ⟨r, i⟩, hx⟩
    · rfl
    · rfl
    · by_cases hr : r = r₀
      · subst hr; simp
      · simp [hr]
  right_inv y := by
    classical
    rcases y with ⟨r, hr⟩ | (a | i) | ⟨⟨r, hr⟩, i⟩
    · rfl
    · rfl
    · simp
    · simp [hr]
  map_rel_iff' := by
    classical
    rintro ⟨x₁, hx₁⟩ ⟨x₂, hx₂⟩
    rcases x₁ with r₁ | a₁ | ⟨r₁, i₁⟩ <;> rcases x₂ with r₂ | a₂ | ⟨r₂, i₂⟩
    · simp [Subtype.ext_iff]
    · simp
    · by_cases hr₂ : r₂ = r₀
      · have hne : r₁ ≠ r₀ := fun h ↦ hx₁ (congrArg StarForestPoset.root h)
        simp [hr₂, hne]
      · simp [hr₂, Subtype.ext_iff]
    · simp
    · simp
    · by_cases hr₂ : r₂ = r₀ <;> simp [hr₂]
    · by_cases hr₁ : r₁ = r₀ <;> simp [hr₁]
    · by_cases hr₁ : r₁ = r₀ <;> simp [hr₁]
    · by_cases hr₁ : r₁ = r₀ <;> by_cases hr₂ : r₂ = r₀
      · simp [hr₁, hr₂]
      · simp [hr₁, hr₂, Ne.symm hr₂]
      · simp [hr₁, hr₂]
      · simp [hr₁, hr₂, Subtype.ext_iff]

@[simp, grind =]
lemma starForestPosetSubtypeNeRootOrderIso_isRoot {R A : Type*} (k : ℕ) (r₀ : R)
    (x : {x : StarForestPoset R A k // x ≠ .root r₀}) :
    (starForestPosetSubtypeNeRootOrderIso k r₀ x).isRoot = x.1.isRoot := by
  classical
  rcases x with ⟨r | a | ⟨r, i⟩, _⟩
  · rfl
  · rfl
  · by_cases hr : r = r₀ <;> simp [starForestPosetSubtypeNeRootOrderIso, hr]

/-- Tail-leaf hook count at position $p \in \mathrm{Fin}\, N$ along a bijection
$\tau : \mathrm{Fin}\, N \simeq \mathrm{StarForestPoset}\, R\, A\, k$: the number of indices
$q \ge p$ whose image $\tau(q)$ is not a root. -/
def starForestPosetLeafTailCount {R A : Type*} {k N : ℕ}
    (τ : Fin N ≃ StarForestPoset R A k) (p : Fin N) : ℕ :=
  #(Finset.univ.filter fun q : Fin N ↦ p ≤ q ∧ ¬(τ q).isRoot)

/-- When $k > 0$, every position $p$ along a linear extension of `Order.StarForestPoset` has
strictly positive tail-leaf count. -/
theorem starForestPosetLeafTailCount_pos {R A : Type*} {k N : ℕ}
    {τ : Fin N ≃ StarForestPoset R A k} (hτ : τ.IsLinearExtension) (hk : 0 < k) (p : Fin N) :
    0 < starForestPosetLeafTailCount τ p := by
  rw [starForestPosetLeafTailCount, Finset.card_pos]
  cases hx : τ p with
  | root r =>
    let q : Fin N := τ.symm (.child r ⟨0, hk⟩)
    refine ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_univ q, ?_, ?_⟩⟩
    · apply hτ
      rw [hx, Equiv.apply_symm_apply]
      exact Or.inr ⟨r, ⟨0, hk⟩, rfl, rfl⟩
    · simp [q]
  | freeLeaf a =>
    exact ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ p, le_rfl, by simp [hx]⟩⟩
  | child r i =>
    exact ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ p, le_rfl, by simp [hx]⟩⟩

/-- At the initial position $0 \in \mathrm{Fin}\, N$ ($0 < N$), the tail-leaf count equals the
total number $k |R| + |A|$ of non-root elements. -/
theorem starForestPosetLeafTailCount_zero {R A : Type*} [Fintype R] [Fintype A] {k N : ℕ}
    (h0 : 0 < N) (τ : Fin N ≃ StarForestPoset R A k) :
    starForestPosetLeafTailCount τ ⟨0, h0⟩ = k * Fintype.card R + Fintype.card A := by
  have hle : ∀ q : Fin N, (⟨0, h0⟩ : Fin N) ≤ q := fun q ↦ Nat.zero_le _
  have hfilt : (Finset.univ.filter fun q : Fin N ↦ (⟨0, h0⟩ : Fin N) ≤ q ∧ ¬(τ q).isRoot) =
      Finset.univ.filter fun q : Fin N ↦ ¬(τ q).isRoot := by
    ext q
    simp [hle q]
  let emb : A ⊕ R × Fin k ↪ StarForestPoset R A k :=
    { toFun := fun | Sum.inl a => .freeLeaf a | Sum.inr (r, i) => .child r i
      inj' := by rintro (a₁ | ⟨r₁, i₁⟩) (a₂ | ⟨r₂, i₂⟩) h <;> cases h <;> rfl }
  have hcard : #(Finset.univ.filter fun x : StarForestPoset R A k ↦ ¬x.isRoot) =
      k * Fintype.card R + Fintype.card A := by
    have heq : (Finset.univ.filter fun x : StarForestPoset R A k ↦ ¬x.isRoot) =
        (Finset.univ : Finset (A ⊕ R × Fin k)).map emb := by
      ext x
      rcases x with r | a | ⟨r, i⟩
      · simp [emb]
      · refine ⟨fun _ ↦ Finset.mem_map.mpr ⟨Sum.inl a, Finset.mem_univ _, rfl⟩,
          fun _ ↦ by simp⟩
      · refine ⟨fun _ ↦ Finset.mem_map.mpr ⟨Sum.inr (r, i), Finset.mem_univ _, rfl⟩,
          fun _ ↦ by simp⟩
    rw [heq, Finset.card_map, Finset.card_univ, Fintype.card_sum, Fintype.card_prod,
      Fintype.card_fin]
    ring
  rw [starForestPosetLeafTailCount, hfilt, ← hcard]
  exact Finset.card_bij (fun q _ ↦ τ q) (fun _ hq ↦ by simpa using hq)
    (fun _ _ _ _ h ↦ τ.injective h)
    (fun x hx ↦ ⟨τ.symm x, by simpa using hx, by simp⟩)

private lemma starForestPosetLeafTailCount_succ_eq {R A R' A' : Type*}
    [Fintype R] [Fintype A] [Fintype R'] [Fintype A'] {k : ℕ}
    (h0 : 0 < Fintype.card (StarForestPoset R A k)) {r : StarForestPoset R A k}
    (hr : IsMin r) [Fintype {x : StarForestPoset R A k // x ≠ r}]
    (φ : {x : StarForestPoset R A k // x ≠ r} ≃o StarForestPoset R' A' k)
    (hroot : ∀ x, (φ x).isRoot = x.1.isRoot)
    (τ : {e : {e : Fin (Fintype.card (StarForestPoset R A k)) ≃ StarForestPoset R A k //
        e.IsLinearExtension} // e.1 ⟨0, h0⟩ = r})
    (j : Fin (Fintype.card (StarForestPoset R' A' k))) :
    let τ' : {e : Fin (Fintype.card (StarForestPoset R' A' k)) ≃ StarForestPoset R' A' k //
        e.IsLinearExtension} :=
      φ.linearExtensionEquiv (linearExtensionFirstFiberEquiv h0 hr τ)
    starForestPosetLeafTailCount τ.1.1
      ⟨(j : ℕ) + 1, by
        have hcs := card_subtype_ne r
        have hce : Fintype.card {x : StarForestPoset R A k // x ≠ r} =
            Fintype.card (StarForestPoset R' A' k) := Fintype.card_congr φ.toEquiv
        have hj := j.isLt
        omega⟩ =
      starForestPosetLeafTailCount τ'.1 j := by
  classical
  intro τ'
  have hce : Fintype.card {x : StarForestPoset R A k // x ≠ r} =
      Fintype.card (StarForestPoset R' A' k) :=
    Fintype.card_congr φ.toEquiv
  have hcard : Fintype.card (StarForestPoset R A k) =
      Fintype.card (StarForestPoset R' A' k) + 1 := by
    have hcs := card_subtype_ne r
    omega
  have hτ_apply : ∀ i : Fin (Fintype.card (StarForestPoset R' A' k)),
      τ'.1 i = φ ((linearExtensionFirstFiberEquiv h0 hr τ).1 (finCongr hce.symm i)) :=
    fun _ ↦ rfl
  refine Finset.card_bij
    (fun q hq ↦ ⟨(q : ℕ) - 1, by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
      have hql := q.isLt
      have hj := j.isLt
      have hle : (j : ℕ) + 1 ≤ (q : ℕ) := hq.1
      omega⟩) ?_ ?_ ?_
  · intro q hq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
    have hq_pos : 0 < (q : ℕ) := lt_of_lt_of_le (Nat.succ_pos j) hq.1
    refine ⟨?_, ?_⟩
    · change (j : ℕ) ≤ (q : ℕ) - 1
      have : (j : ℕ) + 1 ≤ (q : ℕ) := hq.1
      omega
    · have hql := q.isLt
      have hval := coe_linearExtensionFirstFiberEquiv_apply h0 hr τ
        (finCongr hce.symm ⟨(q : ℕ) - 1, by omega⟩)
      rw [hτ_apply, hroot, hval]
      simp only [finCongr_apply, Fin.val_cast]
      have hq_eq : (⟨(q : ℕ) - 1 + 1, by omega⟩ : Fin (Fintype.card (StarForestPoset R A k))) =
          q := by
        ext; dsimp; omega
      rw [hq_eq]
      exact hq.2
  · intro q₁ hq₁ q₂ hq₂ hfeq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq₁ hq₂
    have hq₁_pos : 0 < (q₁ : ℕ) := lt_of_lt_of_le (Nat.succ_pos j) hq₁.1
    have hq₂_pos : 0 < (q₂ : ℕ) := lt_of_lt_of_le (Nat.succ_pos j) hq₂.1
    ext
    have := congrArg Fin.val hfeq
    dsimp at this
    omega
  · intro q' hq'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq'
    have hq'_lt : (q' : ℕ) + 1 < Fintype.card (StarForestPoset R A k) := by
      have := q'.isLt; omega
    refine ⟨⟨(q' : ℕ) + 1, hq'_lt⟩, ?_, by ext; simp⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨Nat.succ_le_succ hq'.1, ?_⟩
    have hval := coe_linearExtensionFirstFiberEquiv_apply h0 hr τ (finCongr hce.symm q')
    have hr' : (τ'.1 q').isRoot =
        (τ.1.1 ⟨(q' : ℕ) + 1, hq'_lt⟩).isRoot := by
      rw [hτ_apply, hroot, hval]
      simp only [finCongr_apply, Fin.val_cast]
    rw [← hr']
    exact hq'.2

private lemma sum_fiber_prod_inv_starForestPosetLeafTailCount
    {R A R' A' : Type*} [Fintype R] [Fintype A] [Fintype R'] [Fintype A'] {k : ℕ}
    (h0 : 0 < Fintype.card (StarForestPoset R A k)) {r : StarForestPoset R A k}
    (hr : IsMin r)
    (φ : {x : StarForestPoset R A k // x ≠ r} ≃o StarForestPoset R' A' k)
    (hroot : ∀ x, (φ x).isRoot = x.1.isRoot)
    [Fintype {e : {e : Fin (Fintype.card (StarForestPoset R A k)) ≃ StarForestPoset R A k //
        e.IsLinearExtension} // e.1 ⟨0, h0⟩ = r}]
    [Fintype {e : Fin (Fintype.card (StarForestPoset R' A' k)) ≃ StarForestPoset R' A' k //
        e.IsLinearExtension}] :
    (∑ τ : {e : {e : Fin (Fintype.card (StarForestPoset R A k)) ≃ StarForestPoset R A k //
          e.IsLinearExtension} // e.1 ⟨0, h0⟩ = r},
        ∏ p : Fin (Fintype.card (StarForestPoset R A k)),
          (starForestPosetLeafTailCount τ.1.1 p : ℚ)⁻¹) =
      (k * Fintype.card R + Fintype.card A : ℚ)⁻¹ *
        ∑ τ' : {e : Fin (Fintype.card (StarForestPoset R' A' k)) ≃ StarForestPoset R' A' k //
            e.IsLinearExtension},
          ∏ j : Fin (Fintype.card (StarForestPoset R' A' k)),
            (starForestPosetLeafTailCount τ'.1 j : ℚ)⁻¹ := by
  classical
  let _ : Fintype {x : StarForestPoset R A k // x ≠ r} := Subtype.fintype _
  let ψ := (linearExtensionFirstFiberEquiv h0 hr).trans φ.linearExtensionEquiv
  have hcard : Fintype.card (StarForestPoset R A k) =
      Fintype.card (StarForestPoset R' A' k) + 1 := by
    have hce : Fintype.card {x : StarForestPoset R A k // x ≠ r} =
        Fintype.card (StarForestPoset R' A' k) :=
      Fintype.card_congr φ.toEquiv
    rw [← hce, card_subtype_ne]
    omega
  rw [Finset.mul_sum]
  refine Fintype.sum_equiv ψ _ _ fun τ ↦ ?_
  have hprod_split :
      (∏ p : Fin (Fintype.card (StarForestPoset R A k)),
          (starForestPosetLeafTailCount τ.1.1 p : ℚ)⁻¹) =
        (starForestPosetLeafTailCount τ.1.1 ⟨0, h0⟩ : ℚ)⁻¹ *
          ∏ j : Fin (Fintype.card (StarForestPoset R' A' k)),
            (starForestPosetLeafTailCount τ.1.1
              ⟨(j : ℕ) + 1, by have := j.isLt; omega⟩ : ℚ)⁻¹ := by
    have heq :
        (∏ p : Fin (Fintype.card (StarForestPoset R A k)),
            (starForestPosetLeafTailCount τ.1.1 p : ℚ)⁻¹) =
          ∏ q : Fin (Fintype.card (StarForestPoset R' A' k) + 1),
            (starForestPosetLeafTailCount τ.1.1 ((finCongr hcard).symm q) : ℚ)⁻¹ :=
      Fintype.prod_equiv (finCongr hcard) _ _ fun _ ↦ by simp
    rw [heq, Fin.prod_univ_succ]
    rfl
  rw [hprod_split, starForestPosetLeafTailCount_zero h0 τ.1.1]
  congr 1
  · push_cast; rfl
  · refine Finset.prod_congr rfl fun j _ ↦ ?_
    congr 2
    exact starForestPosetLeafTailCount_succ_eq h0 hr φ hroot τ j

private lemma sum_inv_starForestPosetLeafTailCount_aux {k n : ℕ} (hk : 0 < k) :
    ∀ {R A : Type*} [Fintype R] [Fintype A]
      [Fintype {e : Fin (Fintype.card (StarForestPoset R A k)) ≃ StarForestPoset R A k //
        e.IsLinearExtension}]
      (_ : Fintype.card (StarForestPoset R A k) = n),
      (∑ τ : {e : Fin (Fintype.card (StarForestPoset R A k)) ≃ StarForestPoset R A k //
            e.IsLinearExtension},
          ∏ p : Fin (Fintype.card (StarForestPoset R A k)),
            (starForestPosetLeafTailCount τ.1 p : ℚ)⁻¹) =
        (k : ℚ)⁻¹ ^ (Fintype.card R) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro R A _ _ _ hn
    rcases Nat.eq_zero_or_pos n with rfl | hn_pos
    · have hmul0 : (k + 1) * Fintype.card R = 0 := by
        rw [card_starForestPoset] at hn
        omega
      have hm0 : Fintype.card R = 0 :=
        (Nat.mul_eq_zero.mp hmul0).resolve_left (Nat.succ_ne_zero k)
      have ha0 : Fintype.card A = 0 := by
        rw [card_starForestPoset] at hn
        omega
      have hcard0 : Fintype.card (StarForestPoset R A k) = 0 := hn
      have _ : IsEmpty (Fin (Fintype.card (StarForestPoset R A k))) := by
        rw [hcard0]; exact Fin.isEmpty
      have _ : Unique {e : Fin (Fintype.card (StarForestPoset R A k)) ≃ StarForestPoset R A k //
          e.IsLinearExtension} := by
        have _ : Subsingleton (StarForestPoset R A k) := Fintype.card_le_one_iff_subsingleton.mp
          (by omega)
        let e₀ := (Fintype.equivFin (StarForestPoset R A k)).symm
        exact ⟨⟨⟨e₀, Equiv.isLinearExtension_of_subsingleton e₀⟩⟩,
          fun e ↦ Subtype.ext (Subsingleton.elim e.1 e₀)⟩
      rw [Fintype.sum_unique, Fintype.prod_empty, hm0, pow_zero]
    · have h0 : 0 < Fintype.card (StarForestPoset R A k) := hn ▸ hn_pos
      have hL_pos : 0 < k * Fintype.card R + Fintype.card A := by
        rw [card_starForestPoset] at h0
        by_cases hm : Fintype.card R = 0
        · rw [hm] at h0 ⊢
          omega
        · have : 0 < Fintype.card R := Nat.pos_of_ne_zero hm
          have hkm : 0 < k * Fintype.card R := Nat.mul_pos hk this
          omega
      have hL_ne : ((k : ℚ) * (Fintype.card R : ℚ) + (Fintype.card A : ℚ)) ≠ 0 := by
        exact_mod_cast hL_pos.ne'
      classical
      let LExt := {e : Fin (Fintype.card (StarForestPoset R A k)) ≃ StarForestPoset R A k //
        e.IsLinearExtension}
      let MinEl := {x : StarForestPoset R A k // IsMin x}
      let firstMin : LExt → MinEl := fun τ ↦ ⟨τ.1 ⟨0, h0⟩, τ.2.isMin_apply_zero h0⟩
      let fibEquiv : LExt ≃ Σ x : MinEl, {e : LExt // e.1 ⟨0, h0⟩ = x.1} :=
        (Equiv.sigmaFiberEquiv firstMin).symm.trans
          (Equiv.sigmaCongrRight fun x ↦ Equiv.subtypeEquivRight fun _ ↦ Subtype.ext_iff)
      have hpart :
          (∑ τ : LExt, ∏ p : Fin (Fintype.card (StarForestPoset R A k)),
              (starForestPosetLeafTailCount τ.1 p : ℚ)⁻¹) =
            ∑ x : MinEl,
              ∑ τ : {e : LExt // e.1 ⟨0, h0⟩ = x.1},
                ∏ p : Fin (Fintype.card (StarForestPoset R A k)),
                  (starForestPosetLeafTailCount τ.1.1 p : ℚ)⁻¹ := by
        have heq := Fintype.sum_equiv fibEquiv
          (fun τ : LExt ↦ ∏ p : Fin (Fintype.card (StarForestPoset R A k)),
            (starForestPosetLeafTailCount τ.1 p : ℚ)⁻¹)
          (fun p : Σ x : MinEl, {e : LExt // e.1 ⟨0, h0⟩ = x.1} ↦
            ∏ q : Fin (Fintype.card (StarForestPoset R A k)),
              (starForestPosetLeafTailCount p.2.1.1 q : ℚ)⁻¹)
          (fun _ ↦ rfl)
        rw [heq, Fintype.sum_sigma]
      let minEquiv : MinEl ≃ R ⊕ A :=
        { toFun := fun
            | ⟨.root r, _⟩ => Sum.inl r
            | ⟨.freeLeaf a, _⟩ => Sum.inr a
            | ⟨.child r i, hx⟩ => (not_isMin_starForestPoset_child r i hx).elim
          invFun := fun
            | Sum.inl r => ⟨.root r, isMin_starForestPoset_root r⟩
            | Sum.inr a => ⟨.freeLeaf a, isMin_starForestPoset_freeLeaf a⟩
          left_inv := fun
            | ⟨.root _, _⟩ => rfl
            | ⟨.freeLeaf _, _⟩ => rfl
            | ⟨.child r i, hx⟩ => (not_isMin_starForestPoset_child r i hx).elim
          right_inv := fun
            | Sum.inl _ => rfl
            | Sum.inr _ => rfl }
      have hmin_eq := Fintype.sum_equiv minEquiv
        (fun x : MinEl ↦ ∑ τ : {e : LExt // e.1 ⟨0, h0⟩ = x.1},
          ∏ p : Fin (Fintype.card (StarForestPoset R A k)),
            (starForestPosetLeafTailCount τ.1.1 p : ℚ)⁻¹)
        (fun y : R ⊕ A ↦ ∑ τ : {e : LExt // e.1 ⟨0, h0⟩ = (minEquiv.symm y).1},
          ∏ p : Fin (Fintype.card (StarForestPoset R A k)),
            (starForestPosetLeafTailCount τ.1.1 p : ℚ)⁻¹)
        (fun x ↦ Fintype.sum_equiv
          (Equiv.subtypeEquivRight fun _ ↦ by rw [minEquiv.symm_apply_apply])
          _ _ fun _ ↦ rfl)
      rw [hpart, hmin_eq, Fintype.sum_sum_type]
      have hroot_sum :
          (∑ r₀ : R, ∑ τ : {e : LExt // e.1 ⟨0, h0⟩ = (minEquiv.symm (Sum.inl r₀)).1},
              ∏ p : Fin (Fintype.card (StarForestPoset R A k)),
                (starForestPosetLeafTailCount τ.1.1 p : ℚ)⁻¹) =
            (Fintype.card R : ℚ) * ((k * Fintype.card R + Fintype.card A : ℚ)⁻¹ *
              ((k : ℚ) * (k : ℚ)⁻¹ ^ Fintype.card R)) := by
        have hterm : ∀ r₀ : R,
            (∑ τ : {e : LExt // e.1 ⟨0, h0⟩ = (minEquiv.symm (Sum.inl r₀)).1},
              ∏ p : Fin (Fintype.card (StarForestPoset R A k)),
                (starForestPosetLeafTailCount τ.1.1 p : ℚ)⁻¹) =
              (k * Fintype.card R + Fintype.card A : ℚ)⁻¹ *
                ((k : ℚ) * (k : ℚ)⁻¹ ^ Fintype.card R) := by
          intro r₀
          have hR_pos : 0 < Fintype.card R := Fintype.card_pos_iff.mpr ⟨r₀⟩
          have hlt : Fintype.card (StarForestPoset {r : R // r ≠ r₀} (A ⊕ Fin k) k) < n := by
            obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hR_pos.ne'
            rw [card_starForestPoset, card_subtype_ne, Fintype.card_sum, Fintype.card_fin, ← hn,
              card_starForestPoset, hm, Nat.succ_sub_one, Nat.succ_eq_add_one]
            ring_nf
            omega
          have hsub := sum_fiber_prod_inv_starForestPosetLeafTailCount h0
            (isMin_starForestPoset_root r₀) (starForestPosetSubtypeNeRootOrderIso k r₀)
            (starForestPosetSubtypeNeRootOrderIso_isRoot k r₀)
          have hih := ih _ hlt (R := {r : R // r ≠ r₀}) (A := A ⊕ Fin k) rfl
          have hk_ne : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
          have hpow : (k : ℚ)⁻¹ ^ (Fintype.card {r : R // r ≠ r₀}) =
              (k : ℚ) * (k : ℚ)⁻¹ ^ Fintype.card R := by
            rw [card_subtype_ne]
            obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hR_pos.ne'
            rw [hm, Nat.succ_sub_one, pow_succ']
            field_simp [hk_ne]
          change (∑ τ : {e : LExt // e.1 ⟨0, h0⟩ = StarForestPoset.root r₀}, _) = _
          rw [hsub, hih, hpow]
        rw [Finset.sum_congr rfl fun r₀ _ ↦ hterm r₀, Finset.sum_const, Finset.card_univ,
          nsmul_eq_mul]
      have hleaf_sum :
          (∑ a₀ : A, ∑ τ : {e : LExt // e.1 ⟨0, h0⟩ = (minEquiv.symm (Sum.inr a₀)).1},
              ∏ p : Fin (Fintype.card (StarForestPoset R A k)),
                (starForestPosetLeafTailCount τ.1.1 p : ℚ)⁻¹) =
            (Fintype.card A : ℚ) * ((k * Fintype.card R + Fintype.card A : ℚ)⁻¹ *
              (k : ℚ)⁻¹ ^ Fintype.card R) := by
        have hterm : ∀ a₀ : A,
            (∑ τ : {e : LExt // e.1 ⟨0, h0⟩ = (minEquiv.symm (Sum.inr a₀)).1},
              ∏ p : Fin (Fintype.card (StarForestPoset R A k)),
                (starForestPosetLeafTailCount τ.1.1 p : ℚ)⁻¹) =
              (k * Fintype.card R + Fintype.card A : ℚ)⁻¹ *
                (k : ℚ)⁻¹ ^ Fintype.card R := by
          intro a₀
          have hlt : Fintype.card (StarForestPoset R {a : A // a ≠ a₀} k) < n := by
            rw [card_starForestPoset, card_subtype_ne]
            have hA_pos : 0 < Fintype.card A := Fintype.card_pos_iff.mpr ⟨a₀⟩
            rw [← hn, card_starForestPoset]
            omega
          have hsub := sum_fiber_prod_inv_starForestPosetLeafTailCount h0
            (isMin_starForestPoset_freeLeaf a₀) (starForestPosetSubtypeNeFreeLeafOrderIso k a₀)
            (starForestPosetSubtypeNeFreeLeafOrderIso_isRoot k a₀)
          have hih := ih _ hlt (R := R) (A := {a : A // a ≠ a₀}) rfl
          change (∑ τ : {e : LExt // e.1 ⟨0, h0⟩ = StarForestPoset.freeLeaf a₀}, _) = _
          rw [hsub, hih]
        rw [Finset.sum_congr rfl fun a₀ _ ↦ hterm a₀, Finset.sum_const, Finset.card_univ,
          nsmul_eq_mul]
      calc
        _ = (Fintype.card R : ℚ) * ((k * Fintype.card R + Fintype.card A : ℚ)⁻¹ *
                ((k : ℚ) * (k : ℚ)⁻¹ ^ Fintype.card R)) +
              (Fintype.card A : ℚ) * ((k * Fintype.card R + Fintype.card A : ℚ)⁻¹ *
                (k : ℚ)⁻¹ ^ Fintype.card R) := by rw [hroot_sum, hleaf_sum]
        _ = ((k : ℚ) * (Fintype.card R : ℚ) + (Fintype.card A : ℚ)) *
              ((k : ℚ) * (Fintype.card R : ℚ) + (Fintype.card A : ℚ))⁻¹ *
              (k : ℚ)⁻¹ ^ Fintype.card R := by ring
        _ = (k : ℚ)⁻¹ ^ Fintype.card R := by rw [mul_inv_cancel₀ hL_ne, one_mul]

/-- Inverse tail-leaf product sum on a disjoint $k$-star forest poset ($k > 0$):
$\sum_{\tau \in \mathcal{L}(P)} \prod_{p \in \mathrm{Fin}\,|P|} c_\tau(p)^{-1} = k^{-|R|}$. -/
theorem sum_inv_starForestPosetLeafTailCount {R A : Type*} [Fintype R] [Fintype A] {k : ℕ}
    (hk : 0 < k)
    [Fintype {e : Fin (Fintype.card (StarForestPoset R A k)) ≃ StarForestPoset R A k //
        e.IsLinearExtension}] :
    (∑ τ : {e : Fin (Fintype.card (StarForestPoset R A k)) ≃ StarForestPoset R A k //
          e.IsLinearExtension},
        ∏ p : Fin (Fintype.card (StarForestPoset R A k)),
          (starForestPosetLeafTailCount τ.1 p : ℚ)⁻¹) =
      (k : ℚ)⁻¹ ^ (Fintype.card R) :=
  sum_inv_starForestPosetLeafTailCount_aux (k := k) hk (R := R) (A := A) rfl

end StarForestPoset

section ConcreteWitnesses

/-- Concrete 3-element branching forest poset witness: `Unit ⊕ₗ (Unit ⊕ Unit)` is a forest poset
with hook lengths $3, 1, 1$ and $e(\mathrm{Unit} \oplus_{\mathrm{lex}} (\mathrm{Unit} \oplus
\mathrm{Unit})) = 3! / 3 = 2$. -/
theorem linearExtensionCount_unit_lexSum_unit_sum_unit :
    linearExtensionCount (Unit ⊕ₗ (Unit ⊕ Unit)) = 2 := by
  rw [linearExtensionCount_lexSum, linearExtensionCount_sum,
    linearExtensionCount_of_subsingleton, Nat.card_unique]
  decide

/-- Concrete 3-element branching forest poset hook-product witness: the upper hook lengths on
`Unit ⊕ₗ (Unit ⊕ Unit)` multiply to $3! / 2 = 3$. -/
theorem prod_posetHookLength_unit_lexSum_unit_sum_unit :
    (∏ u : Unit ⊕ₗ (Unit ⊕ Unit), posetHookLength u) = 3 := by
  have hP : IsForestPoset (Unit ⊕ₗ (Unit ⊕ Unit)) :=
    ((IsForestPoset.of_linearOrder Unit).sum
      (IsForestPoset.of_linearOrder Unit)).lexSum_of_linearOrder Unit
  have hmul := hP.prod_posetHookLength_mul_linearExtensionCount
  have hcard : Fintype.card (Unit ⊕ₗ (Unit ⊕ Unit)) = 3 := by
    rw [Fintype.card_congr toLex.symm, Fintype.card_sum, Fintype.card_sum, Fintype.card_unique]
  rw [linearExtensionCount_unit_lexSum_unit_sum_unit, hcard] at hmul
  change (∏ u : Unit ⊕ₗ (Unit ⊕ Unit), posetHookLength u) * 2 = 6 at hmul
  omega

/-- Concrete 3-element branching dual forest poset witness: `(Unit ⊕ Unit) ⊕ₗ Unit` is a dual
forest poset with lower hook lengths $1, 1, 3$ and $e((\mathrm{Unit} \oplus \mathrm{Unit})
\oplus_{\mathrm{lex}} \mathrm{Unit}) = 3! / 3 = 2$. -/
theorem linearExtensionCount_unit_sum_unit_lexSum_unit :
    linearExtensionCount ((Unit ⊕ Unit) ⊕ₗ Unit) = 2 := by
  rw [linearExtensionCount_lexSum, linearExtensionCount_sum,
    linearExtensionCount_of_subsingleton, Nat.card_unique]
  decide

/-- Concrete 3-element branching dual forest poset lower-hook-product witness: the lower hook
lengths on `(Unit ⊕ Unit) ⊕ₗ Unit` multiply to $3! / 2 = 3$. -/
theorem prod_posetLowerHookLength_unit_sum_unit_lexSum_unit :
    (∏ u : (Unit ⊕ Unit) ⊕ₗ Unit, posetLowerHookLength u) = 3 := by
  have hP : IsDualForestPoset ((Unit ⊕ Unit) ⊕ₗ Unit) :=
    ((IsDualForestPoset.of_linearOrder Unit).sum
      (IsDualForestPoset.of_linearOrder Unit)).lexSum_of_linearOrder Unit
  have hmul := hP.prod_posetLowerHookLength_mul_linearExtensionCount
  have hcard : Fintype.card ((Unit ⊕ Unit) ⊕ₗ Unit) = 3 := by
    rw [Fintype.card_congr toLex.symm, Fintype.card_sum, Fintype.card_sum, Fintype.card_unique]
  rw [linearExtensionCount_unit_sum_unit_lexSum_unit, hcard] at hmul
  change (∏ u : (Unit ⊕ Unit) ⊕ₗ Unit, posetLowerHookLength u) * 2 = 6 at hmul
  omega

/-- Concrete 4-element star poset witness: `StarForestPoset Unit Empty 3` has upper hook lengths
$4, 1, 1, 1$ and $e(\mathrm{StarForestPoset}\, \mathrm{Unit}\, \mathrm{Empty}\, 3) = 4! / 4 = 6$. -/
theorem linearExtensionCount_starForestPoset_unit_empty_three :
    linearExtensionCount (StarForestPoset Unit Empty 3) = 6 := by
  have hP := isForestPoset_starForestPoset Unit Empty 3
  rw [hP.linearExtensionCount_eq_div, card_starForestPoset]
  have hprod : (∏ u : StarForestPoset Unit Empty 3, posetHookLength u) = 4 := by
    simp only [posetHookLength_eq_card_filter]
    decide
  rw [hprod]
  decide

/-- Non-vacuity witness for `Order.linearExtensionCount` on `StarForestPoset (Fin 2) Empty 3`:
two disjoint 3-stars have $8! / (4 \cdot 4) = 2520$ linear extensions. -/
theorem linearExtensionCount_starForestPoset_fin_two_empty_three :
    linearExtensionCount (StarForestPoset (Fin 2) Empty 3) = 2520 := by
  have hP := isForestPoset_starForestPoset (Fin 2) Empty 3
  rw [hP.linearExtensionCount_eq_div, card_starForestPoset]
  have hprod : (∏ u : StarForestPoset (Fin 2) Empty 3, posetHookLength u) = 16 := by
    simp only [posetHookLength_eq_card_filter]
    decide
  rw [hprod]
  decide

/-- Non-vacuity witness for `Order.sum_inv_starForestPosetLeafTailCount` on
`StarForestPoset (Fin 2) Empty 3`, evaluating to $3^{-2} = 1 / 9$. -/
theorem sum_inv_starForestPosetLeafTailCount_fin_two_empty_three :
    (∑ τ : {e : Fin (Fintype.card (StarForestPoset (Fin 2) Empty 3)) ≃
            StarForestPoset (Fin 2) Empty 3 // e.IsLinearExtension},
        ∏ p : Fin (Fintype.card (StarForestPoset (Fin 2) Empty 3)),
          (starForestPosetLeafTailCount τ.1 p : ℚ)⁻¹) = 1 / 9 := by
  rw [sum_inv_starForestPosetLeafTailCount (by decide)]
  norm_num

/-- Concrete witness for `Order.sum_inv_starForestPosetLeafTailCount` on a 3-element star
`StarForestPoset Unit Empty 2`, evaluating to $2^{-1} = 1 / 2$. -/
theorem sum_inv_starForestPosetLeafTailCount_unit_empty_two :
    (∑ τ : {e : Fin (Fintype.card (StarForestPoset Unit Empty 2)) ≃
            StarForestPoset Unit Empty 2 // e.IsLinearExtension},
        ∏ p : Fin (Fintype.card (StarForestPoset Unit Empty 2)),
          (starForestPosetLeafTailCount τ.1 p : ℚ)⁻¹) = 1 / 2 := by
  rw [sum_inv_starForestPosetLeafTailCount (by decide)]
  norm_num

end ConcreteWitnesses

end Order
