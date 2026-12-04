/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Order.Dimension.Basic

import PaperLib.Order.Dimension.Product
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Int.ModEq
import Mathlib.Order.Fin.Tuple
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Trotter's Generalized Crowns and Exact Order Dimension

Defines Trotter's generalized crown poset `PaperLib.Order.Dimension.GeneralizedCrown` ($S_n^k$ on
$2(n + k)$ elements) inside `namespace PaperLib.Order.Dimension` with `PartialOrder`, `Fintype`,
`DecidableEq`, `DecidableLE`, `DecidableLT`, and `@[simp, grind =]` / `@[ext]` API, and proves
Trotter's exact order-dimension formula
`posetDim (GeneralizedCrown n k) = (2 * (n + k) + k + 1) / (k + 2)`
($\lceil 2(n + k) / (k + 2) \rceil$) for all `3 ≤ n` and `k ≥ 0` unconditionally under standard Lean
axioms.

## Main definitions

* `PaperLib.Order.Dimension.GeneralizedCrown`: Trotter's generalized crown poset $S_n^k$ on
  `Bool × Fin (n + k)`.
* `PaperLib.Order.Dimension.GeneralizedCrown.atom`,
  `PaperLib.Order.Dimension.GeneralizedCrown.coatom`: lower atom and upper coatom embeddings
  `Fin (n + k) → GeneralizedCrown n k`.
* `PaperLib.Order.Dimension.GeneralizedCrown.equivBoolProdFin`: canonical equivalence with
  `Bool × Fin (n + k)`.
* `PaperLib.Order.Dimension.GeneralizedCrown.instPartialOrder`,
  `PaperLib.Order.Dimension.GeneralizedCrown.instFintype`,
  `PaperLib.Order.Dimension.GeneralizedCrown.instDecidableEq`,
  `PaperLib.Order.Dimension.GeneralizedCrown.instDecidableLE`,
  `PaperLib.Order.Dimension.GeneralizedCrown.instDecidableLT`: order, finiteness, and decidable
  comparison instances on `GeneralizedCrown n k`.

## Main results

* `PaperLib.Order.Dimension.GeneralizedCrown.atom_le_coatom_iff`,
  `PaperLib.Order.Dimension.GeneralizedCrown.atom_lt_coatom_iff`,
  `PaperLib.Order.Dimension.GeneralizedCrown.lt_iff`,
  `PaperLib.Order.Dimension.GeneralizedCrown.card`: order characterizations and cardinality
  $2(n + k)$.
* `PaperLib.Order.Dimension.trotterGeneralizedCrown_exactOrderDimension`: Trotter's exact formula
  `posetDim (GeneralizedCrown n k) = (2 * (n + k) + k + 1) / (k + 2)` for all `3 ≤ n`.

## References

* W. T. Trotter, *Dimension of the crown S_n^k* (1974), Discrete Mathematics 8, 85--103.
* D. Kelly and W. T. Trotter, *Dimension theory for ordered sets* (1982), Ordered Sets (Banff,
  1981), NATO Adv. Study Inst. Ser. C 83, 171--211.
* [B. A. Davey and H. A. Priestley, *Introduction to lattices and order*][davey_priestley] (2002),
  Cambridge University Press, New York, Ch. 1 & Ch. 2, doi:10.1017/cbo9780511809088, ISBN
  0-521-78451-4, MR1902334.

## Tags

order dimension, generalized crown, realizer, partial order
-/

public section

namespace PaperLib.Order.Dimension

open _root_.Order

/-! ### Generalized crown poset and basic API -/

/-- Trotter's generalized crown `S_n^k` (`n + k` atoms and `n + k` coatoms), where
`atom i ≤ coatom j` if and only if `k < (j.val + (n + k) - i.val) % (n + k)`. -/
@[ext]
structure GeneralizedCrown (n k : ℕ) where
  /-- Whether the element is in the upper coatom layer (`true`) or lower atom layer (`false`). -/
  upper : Bool
  /-- Cyclic index in `Fin (n + k)`. -/
  idx : Fin (n + k)

namespace GeneralizedCrown

/-- Lower-layer atom element `a_i` of `GeneralizedCrown n k`. -/
@[expose]
def atom {n k : ℕ} (i : Fin (n + k)) : GeneralizedCrown n k := ⟨false, i⟩

/-- Upper-layer coatom element `b_j` of `GeneralizedCrown n k`. -/
@[expose]
def coatom {n k : ℕ} (j : Fin (n + k)) : GeneralizedCrown n k := ⟨true, j⟩

@[simp, grind =]
lemma upper_atom {n k : ℕ} (i : Fin (n + k)) : (atom i).upper = false := rfl

@[simp, grind =]
lemma idx_atom {n k : ℕ} (i : Fin (n + k)) : (atom i).idx = i := rfl

@[simp, grind =]
lemma upper_coatom {n k : ℕ} (j : Fin (n + k)) : (coatom j).upper = true := rfl

@[simp, grind =]
lemma idx_coatom {n k : ℕ} (j : Fin (n + k)) : (coatom j).idx = j := rfl

@[simp]
lemma atom_inj {n k : ℕ} {i j : Fin (n + k)} : atom i = atom j ↔ i = j := by
  simp [atom, GeneralizedCrown.ext_iff]

@[simp]
lemma coatom_inj {n k : ℕ} {i j : Fin (n + k)} : coatom i = coatom j ↔ i = j := by
  simp [coatom, GeneralizedCrown.ext_iff]

@[simp]
lemma atom_ne_coatom {n k : ℕ} (i j : Fin (n + k)) : atom i ≠ coatom j := by
  simp [atom, coatom, GeneralizedCrown.ext_iff]

@[simp]
lemma coatom_ne_atom {n k : ℕ} (i j : Fin (n + k)) : coatom i ≠ atom j :=
  (atom_ne_coatom j i).symm

/-- Every element of `GeneralizedCrown n k` is either `atom i` or `coatom j`. -/
theorem eq_atom_or_coatom {n k : ℕ} (x : GeneralizedCrown n k) :
    (∃ i, x = atom i) ∨ (∃ j, x = coatom j) := by
  rcases x with ⟨false | true, i⟩
  · exact Or.inl ⟨i, rfl⟩
  · exact Or.inr ⟨i, rfl⟩

/-- Canonical equivalence between `GeneralizedCrown n k` and `Bool × Fin (n + k)`. -/
@[expose]
def equivBoolProdFin (n k : ℕ) : GeneralizedCrown n k ≃ Bool × Fin (n + k) where
  toFun x := (x.upper, x.idx)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[simp]
lemma equivBoolProdFin_apply {n k : ℕ} (x : GeneralizedCrown n k) :
    equivBoolProdFin n k x = (x.upper, x.idx) := rfl

@[simp]
lemma equivBoolProdFin_symm_apply {n k : ℕ} (p : Bool × Fin (n + k)) :
    (equivBoolProdFin n k).symm p = ⟨p.1, p.2⟩ := rfl

instance instDecidableEq (n k : ℕ) : DecidableEq (GeneralizedCrown n k) := fun x y ↦
  decidable_of_iff (x.upper = y.upper ∧ x.idx = y.idx) GeneralizedCrown.ext_iff.symm

instance instFintype (n k : ℕ) : Fintype (GeneralizedCrown n k) :=
  Fintype.ofEquiv (Bool × Fin (n + k)) (equivBoolProdFin n k).symm

/-- The cardinality of `GeneralizedCrown n k` as a `Fintype` is `2 * (n + k)`. -/
@[simp]
theorem card (n k : ℕ) : Fintype.card (GeneralizedCrown n k) = 2 * (n + k) := by
  simp [Fintype.ofEquiv_card (equivBoolProdFin n k).symm]

/-- The `Nat.card` of `GeneralizedCrown n k` is `2 * (n + k)`. -/
theorem natCard (n k : ℕ) : Nat.card (GeneralizedCrown n k) = 2 * (n + k) := by
  rw [Nat.card_eq_fintype_card, card]

instance instIsEmptyZero : IsEmpty (GeneralizedCrown 0 0) :=
  ⟨fun x ↦ x.idx.elim0⟩

instance instNonempty (n k : ℕ) [NeZero (n + k)] : Nonempty (GeneralizedCrown n k) :=
  ⟨atom ⟨0, NeZero.pos (n + k)⟩⟩

instance instNontrivial (n k : ℕ) [NeZero (n + k)] : Nontrivial (GeneralizedCrown n k) :=
  ⟨⟨atom ⟨0, NeZero.pos (n + k)⟩, coatom ⟨0, NeZero.pos (n + k)⟩, atom_ne_coatom _ _⟩⟩

instance instPartialOrder (n k : ℕ) : PartialOrder (GeneralizedCrown n k) where
  le x y := x = y ∨ (x.upper = false ∧ y.upper = true ∧
    k < (y.idx.val + (n + k) - x.idx.val) % (n + k))
  le_refl _ := Or.inl rfl
  le_trans x y z hxy hyz := by
    rcases hxy with rfl | ⟨hx, hy, hmod⟩
    · exact hyz
    · rcases hyz with rfl | ⟨hy', _, _⟩
      · exact Or.inr ⟨hx, hy, hmod⟩
      · exact (Bool.false_ne_true (hy'.symm.trans hy)).elim
  le_antisymm x y hxy hyx := by
    rcases hxy with rfl | ⟨_, hy, _⟩
    · rfl
    · rcases hyx with rfl | ⟨hy', _, _⟩
      · rfl
      · exact (Bool.false_ne_true (hy'.symm.trans hy)).elim

instance instDecidableLE (n k : ℕ) :
    DecidableRel ((· ≤ ·) : GeneralizedCrown n k → GeneralizedCrown n k → Prop) :=
  fun _ _ ↦ inferInstanceAs (Decidable (_ ∨ _))

instance instDecidableLT (n k : ℕ) :
    DecidableRel ((· < ·) : GeneralizedCrown n k → GeneralizedCrown n k → Prop) :=
  fun x y ↦ decidable_of_iff (x ≤ y ∧ ¬ y ≤ x) lt_iff_le_not_ge.symm

/-- Definitional characterization of `(· ≤ ·)` on `GeneralizedCrown n k`. -/
lemma le_def {n k : ℕ} {x y : GeneralizedCrown n k} :
    x ≤ y ↔ x = y ∨ (x.upper = false ∧ y.upper = true ∧
      k < (y.idx.val + (n + k) - x.idx.val) % (n + k)) := Iff.rfl

/-- Characterization of `atom i ≤ coatom j` in `GeneralizedCrown n k`. -/
@[simp, grind =]
lemma atom_le_coatom_iff {n k : ℕ} {i j : Fin (n + k)} :
    atom i ≤ coatom j ↔ k < (j.val + (n + k) - i.val) % (n + k) := by
  simp [le_def]

@[simp]
lemma not_coatom_le_atom {n k : ℕ} (i j : Fin (n + k)) : ¬ coatom i ≤ atom j := by
  simp [le_def]

@[simp, grind =]
lemma atom_le_atom_iff {n k : ℕ} {i j : Fin (n + k)} : atom i ≤ atom j ↔ i = j := by
  simp [le_def]

@[simp, grind =]
lemma coatom_le_coatom_iff {n k : ℕ} {i j : Fin (n + k)} : coatom i ≤ coatom j ↔ i = j := by
  simp [le_def]

/-- Characterization of strict inequality `(· < ·)` in `GeneralizedCrown n k`. -/
lemma lt_iff {n k : ℕ} {x y : GeneralizedCrown n k} :
    x < y ↔ x.upper = false ∧ y.upper = true ∧
      k < (y.idx.val + (n + k) - x.idx.val) % (n + k) := by
  rw [lt_iff_le_not_ge]
  constructor
  · rintro ⟨rfl | h, hny⟩
    · exact (hny le_rfl).elim
    · exact h
  · rintro ⟨hx, hy, hmod⟩
    refine ⟨Or.inr ⟨hx, hy, hmod⟩, fun hyx ↦ ?_⟩
    rcases hyx with heq | ⟨hy', _, _⟩
    · subst heq; exact Bool.false_ne_true (hx.symm.trans hy)
    · exact Bool.false_ne_true (hy'.symm.trans hy)

@[simp, grind =]
lemma atom_lt_coatom_iff {n k : ℕ} {i j : Fin (n + k)} :
    atom i < coatom j ↔ k < (j.val + (n + k) - i.val) % (n + k) := by
  simp [lt_iff]

@[simp]
lemma not_atom_lt_atom {n k : ℕ} (i j : Fin (n + k)) : ¬ atom i < atom j := by
  simp [lt_iff]

@[simp]
lemma not_coatom_lt_coatom {n k : ℕ} (i j : Fin (n + k)) : ¬ coatom i < coatom j := by
  simp [lt_iff]

@[simp]
lemma not_coatom_lt_atom {n k : ℕ} (i j : Fin (n + k)) : ¬ coatom i < atom j := by
  simp [lt_iff]

end GeneralizedCrown

/-! ### Private cyclic modular-arithmetic helpers -/

section ModularHelpers

private lemma nat_mod_sub_eq_of_lt {N a b : ℕ} (ha : a < N) (hb : b < N) :
    (a + N - b) % N = if b ≤ a then a - b else a + N - b := by
  split_ifs with h
  · rw [show a + N - b = N + (a - b) by omega, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
  · exact Nat.mod_eq_of_lt (by omega)

private lemma nat_add_mod_eq_of_lt {N a b : ℕ} (ha : a < N) (hb : b < N) :
    (a + b) % N = if a + b < N then a + b else a + b - N := by
  split_ifs with h
  · exact Nat.mod_eq_of_lt h
  · rw [Nat.mod_eq_sub_mod (Nat.not_lt.mp h), Nat.mod_eq_of_lt (by omega)]

private lemma nat_add_one_mod_eq {N a : ℕ} (ha : a < N) :
    (a + 1) % N = if a + 1 < N then a + 1 else 0 := by
  split_ifs with h
  · exact Nat.mod_eq_of_lt h
  · rw [show a + 1 = N by omega, Nat.mod_self]

private lemma nat_add_mod_sub_self_cancel {N a b : ℕ} (ha : a < N) (hb : b < N) :
    ((a + b) % N + N - a) % N = b := by
  rw [nat_add_mod_eq_of_lt ha hb]
  split_ifs with h
  · rw [show a + b + N - a = N + b by omega, Nat.add_mod_left, Nat.mod_eq_of_lt hb]
  · rw [show a + b - N + N - a = b by omega, Nat.mod_eq_of_lt hb]

private lemma nat_sub_add_one_mod_eq {N a : ℕ} (hN : 1 < N) (ha : a < N) :
    (a + N - (a + 1) % N) % N = N - 1 := by
  rw [nat_add_one_mod_eq ha]
  split_ifs with h
  · rw [show a + N - (a + 1) = N - 1 by omega, Nat.mod_eq_of_lt (by omega)]
  · have ha_eq : a = N - 1 := by omega
    rw [ha_eq, tsub_zero, show N - 1 + N = N + (N - 1) by omega, Nat.add_mod_left,
      Nat.mod_eq_of_lt (by omega)]

private lemma natCast_mod_modEq_int (A N : ℕ) : ((A % N : ℕ) : ℤ) ≡ (A : ℤ) [ZMOD N] := by
  rw [Int.natCast_emod, Int.modEq_iff_dvd]
  exact ⟨(A : ℤ) / N, by linarith [Int.emod_add_mul_ediv (A : ℤ) N]⟩

end ModularHelpers

/-! ### Private lower-bound machinery (`⌈2(n+k)/(k+2)⌉ ≤ posetDim (GeneralizedCrown n k)`) -/

section LowerBound

private lemma cyclicArc_inj {N k s : ℕ} (hkN : k < N) :
    Function.Injective fun t : Fin (k + 1) ↦
      (⟨(s + t.val) % N, Nat.mod_lt _ (by omega)⟩ : Fin N) := by
  intro t₁ t₂ ht
  have hmod : (s + t₁.val) % N = (s + t₂.val) % N := congrArg Fin.val ht
  have hq1 := Nat.div_add_mod (s + t₁.val) N
  have hq2 := Nat.div_add_mod (s + t₂.val) N
  rcases lt_trichotomy ((s + t₁.val) / N) ((s + t₂.val) / N) with hlt | heq | hgt
  · have hmul := Nat.mul_le_mul_left N hlt
    rw [Nat.mul_succ] at hmul
    omega
  · rw [heq] at hq1
    exact Fin.ext (by omega)
  · have hmul := Nat.mul_le_mul_left N hgt
    rw [Nat.mul_succ] at hmul
    omega

private lemma cyclicArc_surj {N k : ℕ} (hkN : k < N) (j₀ i : Fin N)
    (hi : (j₀.val + N - i.val) % N ≤ k) :
    ∃ t : Fin (k + 1),
      (⟨(j₀.val + N - k + t.val) % N, Nat.mod_lt _ (by omega)⟩ : Fin N) = i := by
  set δ := (j₀.val + N - i.val) % N
  refine ⟨⟨k - δ, by omega⟩, Fin.ext ?_⟩
  change (j₀.val + N - k + (k - δ)) % N = i.val
  rw [show j₀.val + N - k + (k - δ) = j₀.val + N - δ by omega]
  have hsum : (i.val + δ) % N = j₀.val := by
    rw [show δ = if i.val ≤ j₀.val then j₀.val - i.val else j₀.val + N - i.val from
      nat_mod_sub_eq_of_lt j₀.isLt i.isLt]
    split_ifs
    · rw [show i.val + (j₀.val - i.val) = j₀.val by omega, Nat.mod_eq_of_lt j₀.isLt]
    · rw [show i.val + (j₀.val + N - i.val) = N + j₀.val by omega,
        Nat.add_mod_left, Nat.mod_eq_of_lt j₀.isLt]
  have heq1 : i.val + δ + (N - δ) = i.val + N := by omega
  have heq2 : (i.val + δ) % N + (N - δ) = j₀.val + (N - δ) := by rw [hsum]
  have hmod1 : (i.val + δ + (N - δ)) % N = ((i.val + δ) % N + (N - δ)) % N := by
    rw [Nat.add_mod (i.val + δ) (N - δ) N, Nat.add_mod ((i.val + δ) % N) (N - δ) N, Nat.mod_mod]
  rw [heq1, heq2, show j₀.val + (N - δ) = j₀.val + N - δ by omega] at hmod1
  rw [← hmod1, Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]

private lemma not_mem_pair_cyclicArc {n k d : ℕ} (hn : 3 ≤ n) (hk : 1 ≤ k)
    {L : Fin d → GeneralizedCrown n k → GeneralizedCrown n k → Prop} (hL : IsRealizer L)
    (r : Fin d) (j₀ : Fin (n + k)) (hc_inj : Function.Injective fun t : Fin (k + 1) ↦
      (⟨(j₀.val + (n + k) - k + t.val) % (n + k), Nat.mod_lt _ (by omega)⟩ : Fin (n + k)))
    (t : Fin k) :
    let N := n + k
    let c : Fin (k + 1) → Fin N := fun q ↦
      ⟨(j₀.val + N - k + q.val) % N, Nat.mod_lt _ (by omega)⟩
    ¬ (L r (GeneralizedCrown.coatom (c t.castSucc)) (GeneralizedCrown.atom (c t.castSucc)) ∧
      L r (GeneralizedCrown.coatom ⟨((c t.succ).val + k) % N, Nat.mod_lt _ (by omega)⟩)
        (GeneralizedCrown.atom (c t.succ))) := by
  intro N c ⟨h1L, h3L⟩
  set u := c t.castSucc
  set v := c t.succ
  have hv_eq : v.val = (u.val + 1) % N := by
    change (j₀.val + N - k + (t.val + 1)) % N = ((j₀.val + N - k + t.val) % N + 1) % N
    rw [← add_assoc, Nat.add_mod (j₀.val + N - k + t.val) 1 N,
      Nat.mod_eq_of_lt (by omega : 1 < N)]
  have hu_le : GeneralizedCrown.atom u ≤
      GeneralizedCrown.coatom ⟨(v.val + k) % N, Nat.mod_lt _ (by omega)⟩ := by
    rw [GeneralizedCrown.atom_le_coatom_iff]
    change k < ((v.val + k) % N + N - u.val) % N
    have hvk : (v.val + k) % N = (u.val + (k + 1)) % N := by
      rw [hv_eq, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, add_assoc, add_comm 1 k]
    rw [hvk, nat_add_mod_sub_self_cancel u.isLt (by omega : k + 1 < N)]
    omega
  have hv_le : GeneralizedCrown.atom v ≤ GeneralizedCrown.coatom u := by
    rw [GeneralizedCrown.atom_le_coatom_iff, hv_eq, nat_sub_add_one_mod_eq (by omega) u.isLt]
    omega
  have h2L := hL.le_of_le r hu_le
  have h4L := hL.le_of_le r hv_le
  have hu_self : L r (GeneralizedCrown.atom u) (GeneralizedCrown.atom v) :=
    (hL.isLinearOrder r).trans _ _ _ h2L h3L
  have hv_self : L r (GeneralizedCrown.atom v) (GeneralizedCrown.atom u) :=
    (hL.isLinearOrder r).trans _ _ _ h4L h1L
  have heq := GeneralizedCrown.atom_inj.mp ((hL.isLinearOrder r).antisymm _ _ hu_self hv_self)
  have h01 : t.castSucc = t.succ := hc_inj heq
  have hval : t.val = t.val + 1 := congrArg Fin.val h01
  omega

private lemma card_crown_reversals_le {n k d : ℕ} (hn : 3 ≤ n) (hk : 1 ≤ k)
    {L : Fin d → GeneralizedCrown n k → GeneralizedCrown n k → Prop} (hL : IsRealizer L)
    (r : Fin d) [DecidableRel (L r)] :
    ((Finset.univ.filter fun i : Fin (n + k) ↦
        L r (GeneralizedCrown.coatom i) (GeneralizedCrown.atom i)).card +
      (Finset.univ.filter fun i : Fin (n + k) ↦
        L r (GeneralizedCrown.coatom ⟨(i.val + k) % (n + k), Nat.mod_lt _ (by omega)⟩)
          (GeneralizedCrown.atom i)).card) ≤ k + 2 := by
  set N := n + k
  let I := Finset.univ.filter fun i : Fin N ↦
    L r (GeneralizedCrown.coatom i) (GeneralizedCrown.atom i)
  let J := Finset.univ.filter fun i : Fin N ↦
    L r (GeneralizedCrown.coatom ⟨(i.val + k) % N, Nat.mod_lt _ (by omega)⟩)
      (GeneralizedCrown.atom i)
  change I.card + J.card ≤ k + 2
  let B : Finset (Fin N) := I ∪ J.image fun i ↦ ⟨(i.val + k) % N, Nat.mod_lt _ (by omega)⟩
  by_cases hB : B.Nonempty
  · -- Step 1: Pick `j₀ ∈ B` minimizing the down-set size of `coatom j₀` in `L r`.
    obtain ⟨j₀, hj₀B, hj₀min⟩ := B.exists_min_image
      (fun j ↦ (Finset.univ.filter fun x ↦ L r x (GeneralizedCrown.coatom j)).card) hB
    have harc : ∀ {i j : Fin N}, j ∈ B →
        L r (GeneralizedCrown.coatom j) (GeneralizedCrown.atom i) →
        (j₀.val + N - i.val) % N ≤ k := by
      intro i j hj hji
      have hcard_le := hj₀min j hj
      have hj₀j : L r (GeneralizedCrown.coatom j₀) (GeneralizedCrown.coatom j) := by
        rcases (hL.isLinearOrder r).total (GeneralizedCrown.coatom j₀)
            (GeneralizedCrown.coatom j) with h | h
        · exact h
        · by_cases hne : j = j₀
          · subst hne; exact (hL.isLinearOrder r).refl _
          · exfalso
            have hss : (Finset.univ.filter fun x ↦ L r x (GeneralizedCrown.coatom j)) ⊂
                (Finset.univ.filter fun x ↦ L r x (GeneralizedCrown.coatom j₀)) := by
              refine Finset.ssubset_iff_subset_ne.mpr ⟨fun x hx ↦ ?_, fun heq ↦ ?_⟩
              · rw [Finset.mem_filter] at hx ⊢
                exact ⟨Finset.mem_univ _, (hL.isLinearOrder r).trans _ _ _ hx.2 h⟩
              · have hm : GeneralizedCrown.coatom j₀ ∈
                    Finset.univ.filter fun x ↦ L r x (GeneralizedCrown.coatom j) := by
                  rw [heq, Finset.mem_filter]
                  exact ⟨Finset.mem_univ _, (hL.isLinearOrder r).refl _⟩
                rw [Finset.mem_filter] at hm
                exact hne (GeneralizedCrown.coatom_inj.mp
                  ((hL.isLinearOrder r).antisymm _ _ hm.2 h)).symm
            exact (Finset.card_lt_card hss).not_ge hcard_le
      have hj₀i : L r (GeneralizedCrown.coatom j₀) (GeneralizedCrown.atom i) :=
        (hL.isLinearOrder r).trans _ _ _ hj₀j hji
      by_contra hgt
      have hle : GeneralizedCrown.atom i ≤ GeneralizedCrown.coatom j₀ :=
        GeneralizedCrown.atom_le_coatom_iff.mpr (Nat.not_le.mp hgt)
      exact GeneralizedCrown.atom_ne_coatom i j₀
        ((hL.isLinearOrder r).antisymm _ _ (hL.le_of_le r hle) hj₀i)
    -- Step 2: Map `I` and `J` onto the cyclic arc `c : Fin (k + 1) → Fin N` ending at `j₀`.
    let c : Fin (k + 1) → Fin N := fun t ↦
      ⟨(j₀.val + N - k + t.val) % N, Nat.mod_lt _ (by omega)⟩
    have hc_inj : Function.Injective c := cyclicArc_inj (by omega)
    have hc_cov : ∀ i : Fin N, (j₀.val + N - i.val) % N ≤ k → ∃ t : Fin (k + 1), c t = i :=
      cyclicArc_surj (by omega) j₀
    have hcard_I : I.card = (Finset.univ.filter fun t : Fin (k + 1) ↦ c t ∈ I).card := by
      rw [← Finset.card_image_of_injective _ hc_inj]
      congr 1; ext i; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h ↦ let ⟨t, ht⟩ := hc_cov i (harc (Finset.mem_union_left _ h)
        (Finset.mem_filter.mp h).2); ⟨t, ht ▸ h, ht⟩, fun ⟨t, ht, heq⟩ ↦ heq ▸ ht⟩
    have hcard_J : J.card = (Finset.univ.filter fun t : Fin (k + 1) ↦ c t ∈ J).card := by
      rw [← Finset.card_image_of_injective _ hc_inj]
      congr 1; ext i; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h ↦ let ⟨t, ht⟩ := hc_cov i (harc
        (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i, h, rfl⟩))
        (Finset.mem_filter.mp h).2); ⟨t, ht ▸ h, ht⟩, fun ⟨t, ht, heq⟩ ↦ heq ▸ ht⟩
    -- Step 3: Pair `(c t.castSucc ∈ I, c t.succ ∈ J)` for `t : Fin k` using mutual exclusion.
    have hno : ∀ t : Fin k, ¬ (c t.castSucc ∈ I ∧ c t.succ ∈ J) := fun t ⟨htI, htJ⟩ ↦
      not_mem_pair_cyclicArc hn hk hL r j₀ hc_inj t
        ⟨(Finset.mem_filter.mp htI).2, (Finset.mem_filter.mp htJ).2⟩
    have hsumI : I.card =
        (∑ t : Fin k, if c t.castSucc ∈ I then 1 else 0) +
          (if c (Fin.last k) ∈ I then 1 else 0) := by
      rw [hcard_I, Finset.card_filter, Fin.sum_univ_castSucc]
    have hsumJ : J.card =
        (if c 0 ∈ J then 1 else 0) + ∑ t : Fin k, if c t.succ ∈ J then 1 else 0 := by
      rw [hcard_J, Finset.card_filter, Fin.sum_univ_succ]
    have hpair : ∑ t : Fin k,
        ((if c t.castSucc ∈ I then 1 else 0) + (if c t.succ ∈ J then 1 else 0)) ≤ k := by
      calc ∑ t : Fin k,
            ((if c t.castSucc ∈ I then 1 else 0) + (if c t.succ ∈ J then 1 else 0))
        _ ≤ ∑ _t : Fin k, 1 := Finset.sum_le_sum fun t _ ↦ by
            by_cases hi : c t.castSucc ∈ I <;> by_cases hj : c t.succ ∈ J
            · exact (hno t ⟨hi, hj⟩).elim
            · simp [hi, hj]
            · simp [hi, hj]
            · simp [hi, hj]
        _ = k := by simp
    have hsum_add : (∑ t : Fin k, if c t.castSucc ∈ I then 1 else 0) +
        (∑ t : Fin k, if c t.succ ∈ J then 1 else 0) =
        ∑ t : Fin k, ((if c t.castSucc ∈ I then 1 else 0) +
          (if c t.succ ∈ J then 1 else 0)) := Finset.sum_add_distrib.symm
    have he : (if c (Fin.last k) ∈ I then 1 else 0) ≤ 1 := by split_ifs <;> omega
    have hf : (if c 0 ∈ J then 1 else 0) ≤ 1 := by split_ifs <;> omega
    omega
  · have hI_e : I = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun i hi ↦
      hB ⟨i, Finset.mem_union_left _ hi⟩
    have hJ_e : J = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun i hi ↦
      hB ⟨⟨(i.val + k) % N, Nat.mod_lt _ (by omega)⟩,
        Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i, hi, rfl⟩)⟩
    rw [hI_e, hJ_e]
    simp

private lemma crown_lower_bound {n k : ℕ} (hn : 3 ≤ n) (hk : 1 ≤ k) :
    (2 * (n + k) + k + 1) / (k + 2) ≤ posetDim (GeneralizedCrown n k) := by
  classical
  set N := n + k
  set d := posetDim (GeneralizedCrown n k)
  obtain ⟨L, hL⟩ := exists_isRealizer_posetDim (GeneralizedCrown n k)
  -- Step 1: Every critical pair `(atom i, coatom i)` and `(atom i, coatom (i + k))` is reversed.
  have hcovI : N ≤ ∑ r : Fin d, (Finset.univ.filter fun i : Fin N ↦
      L r (GeneralizedCrown.coatom i) (GeneralizedCrown.atom i)).card := by
    calc N = (Finset.univ : Finset (Fin N)).card := (Finset.card_fin N).symm
      _ ≤ (Finset.univ.biUnion fun r : Fin d ↦ Finset.univ.filter fun i : Fin N ↦
            L r (GeneralizedCrown.coatom i) (GeneralizedCrown.atom i)).card := by
          refine Finset.card_le_card fun i _ ↦ ?_
          have hnot : ¬ GeneralizedCrown.atom i ≤ GeneralizedCrown.coatom i := by
            rw [GeneralizedCrown.atom_le_coatom_iff,
              show i.val + N - i.val = N by omega, Nat.mod_self]
            omega
          obtain ⟨r, hr, _⟩ := hL.exists_swap_of_not_le hnot
          exact Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ _, Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, hr⟩⟩
      _ ≤ _ := Finset.card_biUnion_le
  have hcovJ : N ≤ ∑ r : Fin d, (Finset.univ.filter fun i : Fin N ↦
      L r (GeneralizedCrown.coatom ⟨(i.val + k) % N, Nat.mod_lt _ (by omega)⟩)
        (GeneralizedCrown.atom i)).card := by
    calc N = (Finset.univ : Finset (Fin N)).card := (Finset.card_fin N).symm
      _ ≤ (Finset.univ.biUnion fun r : Fin d ↦ Finset.univ.filter fun i : Fin N ↦
            L r (GeneralizedCrown.coatom ⟨(i.val + k) % N, Nat.mod_lt _ (by omega)⟩)
              (GeneralizedCrown.atom i)).card := by
          refine Finset.card_le_card fun i _ ↦ ?_
          have hnot : ¬ GeneralizedCrown.atom i ≤
              GeneralizedCrown.coatom ⟨(i.val + k) % N, Nat.mod_lt _ (by omega)⟩ := by
            rw [GeneralizedCrown.atom_le_coatom_iff]
            change ¬ k < ((i.val + k) % N + N - i.val) % N
            rw [nat_add_mod_sub_self_cancel i.isLt (by omega : k < N)]
            omega
          obtain ⟨r, hr, _⟩ := hL.exists_swap_of_not_le hnot
          exact Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ _, Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, hr⟩⟩
      _ ≤ _ := Finset.card_biUnion_le
  -- Step 2: Sum the per-coordinate upper bound `k + 2` over all `r : Fin d`.
  have hcov_all : 2 * N ≤ ∑ r : Fin d,
      ((Finset.univ.filter fun i : Fin N ↦
          L r (GeneralizedCrown.coatom i) (GeneralizedCrown.atom i)).card +
        (Finset.univ.filter fun i : Fin N ↦
          L r (GeneralizedCrown.coatom ⟨(i.val + k) % N, Nat.mod_lt _ (by omega)⟩)
            (GeneralizedCrown.atom i)).card) := by
    rw [Finset.sum_add_distrib]
    linarith [hcovI, hcovJ]
  have hsum_le : ∑ r : Fin d,
      ((Finset.univ.filter fun i : Fin N ↦
          L r (GeneralizedCrown.coatom i) (GeneralizedCrown.atom i)).card +
        (Finset.univ.filter fun i : Fin N ↦
          L r (GeneralizedCrown.coatom ⟨(i.val + k) % N, Nat.mod_lt _ (by omega)⟩)
            (GeneralizedCrown.atom i)).card) ≤ d * (k + 2) := by
    calc _ ≤ ∑ _r : Fin d, (k + 2) :=
          Finset.sum_le_sum fun r _ ↦ card_crown_reversals_le hn hk hL r
      _ = d * (k + 2) := by simp
  have hmul : 2 * N ≤ d * (k + 2) := hcov_all.trans hsum_le
  exact (Nat.div_le_iff_le_mul (by omega)).mpr (by omega)

end LowerBound

/-! ### Private upper-bound machinery (`posetDim (GeneralizedCrown n k) ≤ ⌈2(n+k)/(k+2)⌉`) -/

section UpperBound

private lemma crownRank_rel {n k s : ℕ} (hn : 3 ≤ n) (hk : 1 ≤ k) (i j : Fin (n + k)) :
    let N := n + k
    let di := (i.val + N - s % N) % N
    let dj := (j.val + N - s % N) % N
    let δ := (j.val + N - i.val) % N
    let d_up := (j.val + N - (s + k + 1) % N) % N
    let rem := (s % N + k + N - j.val) % N
    dj = (di + δ) % N ∧ d_up = (dj + N - (k + 1)) % N ∧ rem = (k + N - dj) % N := by
  intro N di dj δ d_up rem
  have hN : 0 < N := by omega
  have hdj : dj < N := Nat.mod_lt _ hN
  have hs : s % N < N := Nat.mod_lt _ hN
  have hsk : (s + k + 1) % N < N := Nat.mod_lt _ hN
  have hdjz : (dj : ℤ) ≡ (j.val : ℤ) + N - ((s % N : ℕ) : ℤ) [ZMOD N] := by
    refine (natCast_mod_modEq_int (j.val + N - s % N) N).trans ?_
    rw [Nat.cast_sub (by omega), Nat.cast_add]; rfl
  have hdiz : (di : ℤ) ≡ (i.val : ℤ) + N - ((s % N : ℕ) : ℤ) [ZMOD N] := by
    refine (natCast_mod_modEq_int (i.val + N - s % N) N).trans ?_
    rw [Nat.cast_sub (by omega), Nat.cast_add]; rfl
  have hδz : (δ : ℤ) ≡ (j.val : ℤ) + N - (i.val : ℤ) [ZMOD N] := by
    refine (natCast_mod_modEq_int (j.val + N - i.val) N).trans ?_
    rw [Nat.cast_sub (by omega), Nat.cast_add]; rfl
  have h1 : dj = (di + δ) % N := by
    have hEq : (dj : ℤ) ≡ ((di + δ : ℕ) : ℤ) [ZMOD N] := by
      refine hdjz.trans (Int.ModEq.trans ?_ (hdiz.add hδz).symm)
      rw [Int.modEq_iff_dvd]
      exact ⟨1, by ring⟩
    exact (Nat.mod_eq_of_lt hdj).symm.trans (Int.natCast_modEq_iff.mp hEq)
  have h2 : d_up = (dj + N - (k + 1)) % N := by
    have hEq : (d_up : ℤ) ≡ ((dj + N - (k + 1) : ℕ) : ℤ) [ZMOD N] := by
      have ha : (d_up : ℤ) ≡ (j.val : ℤ) + N - (s + k + 1 : ℤ) [ZMOD N] := by
        dsimp [d_up]
        have hc : ((j.val + N - (s + k + 1) % N : ℕ) : ℤ) =
            (j.val : ℤ) + N - (((s + k + 1) % N : ℕ) : ℤ) := by omega
        refine (natCast_mod_modEq_int _ N).trans ?_
        rw [hc]
        refine (Int.ModEq.refl _).sub ?_
        simpa [Nat.cast_add] using natCast_mod_modEq_int (s + k + 1) N
      have hb : ((dj + N - (k + 1) : ℕ) : ℤ) ≡ (j.val : ℤ) + N - (s : ℤ) + N - (k + 1 : ℤ)
          [ZMOD N] := by
        have hc : ((dj + N - (k + 1) : ℕ) : ℤ) = (dj : ℤ) + N - (k + 1 : ℤ) := by omega
        rw [hc]
        refine ((hdjz.trans ?_).add_right (N : ℤ)).sub_right (k + 1 : ℤ)
        exact (Int.ModEq.refl _).sub (natCast_mod_modEq_int s N)
      refine ha.trans (Int.ModEq.trans ?_ hb.symm)
      rw [Int.modEq_iff_dvd]
      exact ⟨1, by ring⟩
    exact (Nat.mod_eq_of_lt (Nat.mod_lt _ hN)).symm.trans (Int.natCast_modEq_iff.mp hEq)
  have h3 : rem = (k + N - dj) % N := by
    have hEq : (rem : ℤ) ≡ ((k + N - dj : ℕ) : ℤ) [ZMOD N] := by
      have ha : (rem : ℤ) ≡ ((s % N : ℕ) : ℤ) + k + N - j.val [ZMOD N] := by
        refine (natCast_mod_modEq_int (s % N + k + N - j.val) N).trans ?_
        rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_add]; rfl
      have hb : ((k + N - dj : ℕ) : ℤ) ≡ (k : ℤ) + N - ((j.val : ℤ) + N - ((s % N : ℕ) : ℤ))
          [ZMOD N] := by
        have hc : ((k + N - dj : ℕ) : ℤ) = k + N - (dj : ℤ) := by omega
        rw [hc]
        exact (Int.ModEq.refl _).sub hdjz
      refine ha.trans (Int.ModEq.trans ?_ hb.symm)
      rw [Int.modEq_iff_dvd]
      exact ⟨-1, by ring⟩
    exact (Nat.mod_eq_of_lt (Nat.mod_lt _ hN)).symm.trans (Int.natCast_modEq_iff.mp hEq)
  exact ⟨h1, h2, h3⟩

private def crownRank (n k r : ℕ) (x : GeneralizedCrown n k) : ℕ :=
  let N := n + k
  let s := (r * (k + 2)) / 2
  let u := (k + 1 - r % 2) / 2
  if !x.upper then
    let d := (x.idx.val + N - s % N) % N
    if k < d then d - (k + 1)
    else if k - u < d then n + 2 * (k - d)
    else if d < k - u then n + 2 * u + 2 * d
    else n + 2 * k
  else
    let d_up := (x.idx.val + N - (s + k + 1) % N) % N
    let rem := (s % N + k + N - x.idx.val) % N
    if d_up < k - u then n + 2 * u + 1 + 2 * d_up
    else if d_up < N - u - 1 then n + 2 * k + 1 + (d_up - (k - u))
    else n - 1 + 2 * rem

private lemma crownRank_atom_lt_coatom_arith {n k u di δ : ℕ} (hk : 1 ≤ k)
    (hu : u ≤ k) (hdi : di < n + k) (hδ : δ < n + k) (hkδ : k < δ) :
    let N := n + k
    let sum := if di + δ < N then di + δ else di + δ - N
    let d_up := if k + 1 ≤ sum then sum - (k + 1) else sum + N - (k + 1)
    let rem := if sum ≤ k then k - sum else k + N - sum
    (if k < di then di - (k + 1)
      else if k - u < di then n + 2 * (k - di)
      else if di < k - u then n + 2 * u + 2 * di
      else n + 2 * k) <
      (if d_up < k - u then n + 2 * u + 1 + 2 * d_up
      else if d_up < n + (k - u) - 1 then n + 2 * k + 1 + (d_up - (k - u))
      else n - 1 + 2 * rem) := by
  intro N sum d_up rem
  dsimp only [d_up, rem, sum, N] at *
  split_ifs <;> omega

private lemma crownRank_coatom_lt_atom_arith {n k u di δ : ℕ} (hn : 3 ≤ n) (hk : 1 ≤ k)
    (hu : u ≤ k) (hdi : di < n + k) (hδ : δ < n + k) (hδk : δ ≤ k)
    (hok : (di ≤ k - u ∧ k - u ≤ di + δ) ∨ (k - u < di ∧ di + δ ≤ k)) :
    let N := n + k
    let sum := if di + δ < N then di + δ else di + δ - N
    let d_up := if k + 1 ≤ sum then sum - (k + 1) else sum + N - (k + 1)
    let rem := if sum ≤ k then k - sum else k + N - sum
    (if d_up < k - u then n + 2 * u + 1 + 2 * d_up
      else if d_up < n + (k - u) - 1 then n + 2 * k + 1 + (d_up - (k - u))
      else n - 1 + 2 * rem) <
      (if k < di then di - (k + 1)
      else if k - u < di then n + 2 * (k - di)
      else if di < k - u then n + 2 * u + 2 * di
      else n + 2 * k) := by
  intro N sum d_up rem
  dsimp only [d_up, rem, sum, N] at *
  rcases hok with ⟨hdi1, hdi2⟩ | ⟨hdi1, hdi2⟩
  · split_ifs <;> omega
  · split_ifs <;> omega

private lemma crownRank_atom_lt_coatom {n k r : ℕ} (hn : 3 ≤ n) (hk : 1 ≤ k)
    {i j : Fin (n + k)} (hle : GeneralizedCrown.atom i ≤ GeneralizedCrown.coatom j) :
    crownRank n k r (GeneralizedCrown.atom i) < crownRank n k r (GeneralizedCrown.coatom j) := by
  let N := n + k
  let s := (r * (k + 2)) / 2
  let u := (k + 1 - r % 2) / 2
  have hu : u ≤ k := by dsimp [u]; omega
  obtain ⟨h1, h2, h3⟩ := crownRank_rel (s := s) hn hk i j
  let di := (i.val + N - s % N) % N
  let δ := (j.val + N - i.val) % N
  let d_up := (j.val + N - (s + k + 1) % N) % N
  let rem := (s % N + k + N - j.val) % N
  have hmod : k < δ := GeneralizedCrown.atom_le_coatom_iff.mp hle
  have hdi_lt : di < N := Nat.mod_lt _ (by omega)
  have hδ_lt : δ < N := Nat.mod_lt _ (by omega)
  have hN_eq : N = n + k := rfl
  have hNu : N - u - 1 = n + (k - u) - 1 := by dsimp only [N, u]; omega
  dsimp only [crownRank, GeneralizedCrown.atom, GeneralizedCrown.coatom]
  simp only [Bool.not_false, Bool.not_true, ↓reduceIte]
  change (if k < di then di - (k + 1)
    else if k - u < di then n + 2 * (k - di)
    else if di < k - u then n + 2 * u + 2 * di
    else n + 2 * k) <
    (if d_up < k - u then n + 2 * u + 1 + 2 * d_up
    else if d_up < N - u - 1 then n + 2 * k + 1 + (d_up - (k - u))
    else n - 1 + 2 * rem)
  have h2' : d_up = ((di + δ) % N + N - (k + 1)) % N := by
    change (j.val + (n + k) - (s + k + 1) % (n + k)) % (n + k) =
      (((i.val + (n + k) - s % (n + k)) % (n + k) + (j.val + (n + k) - i.val) % (n + k)) %
        (n + k) + (n + k) - (k + 1)) % (n + k)
    rw [← h1]; exact h2
  have h3' : rem = (k + N - (di + δ) % N) % N := by
    change (s % (n + k) + k + (n + k) - j.val) % (n + k) =
      (k + (n + k) - ((i.val + (n + k) - s % (n + k)) % (n + k) +
        (j.val + (n + k) - i.val) % (n + k)) % (n + k)) % (n + k)
    rw [← h1]; exact h3
  have hd_up' : d_up = if k + 1 ≤ (di + δ) % N then (di + δ) % N - (k + 1)
      else (di + δ) % N + N - (k + 1) := by
    rw [h2']; exact nat_mod_sub_eq_of_lt (Nat.mod_lt _ (by omega)) (by omega)
  have hrem' : rem = if (di + δ) % N ≤ k then k - (di + δ) % N else k + N - (di + δ) % N := by
    rw [h3']; exact nat_mod_sub_eq_of_lt (by omega) (Nat.mod_lt _ (by omega))
  have hsum : (di + δ) % N = if di + δ < N then di + δ else di + δ - N :=
    nat_add_mod_eq_of_lt hdi_lt hδ_lt
  rw [hd_up', hrem', hsum, hNu]
  rw [hN_eq] at hdi_lt hδ_lt ⊢
  exact crownRank_atom_lt_coatom_arith hk hu hdi_lt hδ_lt hmod

private lemma crownRank_coatom_lt_atom_of_not_le {n k : ℕ} (hn : 3 ≤ n) (hk : 1 ≤ k)
    {i j : Fin (n + k)} (hnle : ¬ GeneralizedCrown.atom i ≤ GeneralizedCrown.coatom j) :
    ∃ r : Fin ((2 * (n + k) + k + 1) / (k + 2)),
      crownRank n k r.val (GeneralizedCrown.coatom j) <
        crownRank n k r.val (GeneralizedCrown.atom i) := by
  let N := n + k
  let d := (2 * N + k + 1) / (k + 2)
  let δ := (j.val + N - i.val) % N
  have hδ : δ ≤ k := Nat.not_lt.mp (mt GeneralizedCrown.atom_le_coatom_iff.mpr hnle)
  have hd_mul : 2 * N ≤ d * (k + 2) := by
    dsimp only [d]
    have hq := Nat.div_add_mod (2 * N + k + 1) (k + 2)
    have hm := Nat.mod_lt (2 * N + k + 1) (by omega : 0 < k + 2)
    rw [Nat.mul_comm] at hq
    omega
  have hd_bound : d * (k + 2) ≤ 2 * N + k + 1 := by
    dsimp only [d]
    have hq := Nat.div_add_mod (2 * N + k + 1) (k + 2)
    rw [Nat.mul_comm] at hq
    omega
  have hd_ge3 : 3 ≤ d := by
    have hmul : 2 * (k + 2) < d * (k + 2) := by omega
    exact Nat.lt_of_mul_lt_mul_right hmul
  -- Step 1: Show that placing `i` in either active window of coordinate `r` reverses `(a_i, b_j)`.
  have hcond : ∀ r : ℕ, r < d →
      (let s := (r * (k + 2)) / 2
       let u := (k + 1 - r % 2) / 2
       let di := (i.val + N - s % N) % N
       (di ≤ k - u ∧ k - u ≤ di + δ) ∨ (k - u < di ∧ di + δ ≤ k)) →
      crownRank n k r (GeneralizedCrown.coatom j) <
        crownRank n k r (GeneralizedCrown.atom i) := by
    intro r _ hok
    let s := (r * (k + 2)) / 2
    let u := (k + 1 - r % 2) / 2
    have hu : u ≤ k := by dsimp [u]; omega
    obtain ⟨h1, h2, h3⟩ := crownRank_rel (s := s) hn hk i j
    let di := (i.val + N - s % N) % N
    let d_up := (j.val + N - (s + k + 1) % N) % N
    let rem := (s % N + k + N - j.val) % N
    have hdi_lt : di < N := Nat.mod_lt _ (by omega)
    have hδ_lt : δ < N := Nat.mod_lt _ (by omega)
    have hN_eq : N = n + k := rfl
    have hNu : N - u - 1 = n + (k - u) - 1 := by dsimp only [N, u]; omega
    change (di ≤ k - u ∧ k - u ≤ di + δ) ∨ (k - u < di ∧ di + δ ≤ k) at hok
    dsimp only [crownRank, GeneralizedCrown.atom, GeneralizedCrown.coatom]
    simp only [Bool.not_false, Bool.not_true, ↓reduceIte]
    change (if d_up < k - u then n + 2 * u + 1 + 2 * d_up
      else if d_up < N - u - 1 then n + 2 * k + 1 + (d_up - (k - u))
      else n - 1 + 2 * rem) <
      (if k < di then di - (k + 1)
      else if k - u < di then n + 2 * (k - di)
      else if di < k - u then n + 2 * u + 2 * di
      else n + 2 * k)
    have h2' : d_up = ((di + δ) % N + N - (k + 1)) % N := by
      change (j.val + (n + k) - (s + k + 1) % (n + k)) % (n + k) =
        (((i.val + (n + k) - s % (n + k)) % (n + k) + (j.val + (n + k) - i.val) % (n + k)) %
          (n + k) + (n + k) - (k + 1)) % (n + k)
      rw [← h1]; exact h2
    have h3' : rem = (k + N - (di + δ) % N) % N := by
      change (s % (n + k) + k + (n + k) - j.val) % (n + k) =
        (k + (n + k) - ((i.val + (n + k) - s % (n + k)) % (n + k) +
          (j.val + (n + k) - i.val) % (n + k)) % (n + k)) % (n + k)
      rw [← h1]; exact h3
    have hd_up' : d_up = if k + 1 ≤ (di + δ) % N then (di + δ) % N - (k + 1)
        else (di + δ) % N + N - (k + 1) := by
      rw [h2']; exact nat_mod_sub_eq_of_lt (Nat.mod_lt _ (by omega)) (by omega)
    have hrem' : rem = if (di + δ) % N ≤ k then k - (di + δ) % N else k + N - (di + δ) % N := by
      rw [h3']; exact nat_mod_sub_eq_of_lt (by omega) (Nat.mod_lt _ (by omega))
    have hsum : (di + δ) % N = if di + δ < N then di + δ else di + δ - N :=
      nat_add_mod_eq_of_lt hdi_lt hδ_lt
    rw [hd_up', hrem', hsum, hNu]
    rw [hN_eq] at hdi_lt hδ_lt ⊢
    exact crownRank_coatom_lt_atom_arith hn hk hu hdi_lt hδ_lt hδ hok
  -- Step 2: Analyze the tiling shifts `sFn r` and pivot points `pFn r = sFn r + k - uFn r`.
  let sFn : ℕ → ℕ := fun r ↦ (r * (k + 2)) / 2
  let uFn : ℕ → ℕ := fun r ↦ (k + 1 - r % 2) / 2
  let pFn : ℕ → ℕ := fun r ↦ sFn r + k - uFn r
  have hsu : ∀ r : ℕ, uFn r ≤ k ∧ sFn (r + 1) = pFn r + 1 ∧
      uFn r + uFn (r + 1) = k ∧ pFn r ≤ sFn r + k := by
    intro r
    dsimp only [sFn, uFn, pFn]
    rcases Nat.even_or_odd r with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · have hm0 : (m + m) % 2 = 0 := by omega
      have hm1 : (m + m + 1) % 2 = 1 := by omega
      have ha : (m + m) * (k + 2) = 2 * (m * (k + 2)) := by ring
      have hb : (m + m + 1) * (k + 2) = 2 * (m * (k + 2)) + (k + 2) := by ring
      rw [hm0, hm1, ha, hb]; omega
    · have hm1 : (2 * m + 1) % 2 = 1 := by omega
      have hm2 : (2 * m + 1 + 1) % 2 = 0 := by omega
      have ha : (2 * m + 1) * (k + 2) = 2 * (m * (k + 2)) + (k + 2) := by ring
      have hb : (2 * m + 1 + 1) * (k + 2) = 2 * (m * (k + 2) + (k + 2)) := by ring
      rw [hm1, hm2, ha, hb]; omega
  have hs_lt : ∀ r : ℕ, r < d → sFn r < N := fun r hr ↦ by
    dsimp only [sFn]
    have hmul : r * (k + 2) ≤ (d - 1) * (k + 2) := Nat.mul_le_mul_right _ (by omega)
    have hsub : (d - 1) * (k + 2) + (k + 2) = d * (k + 2) := by
      rw [← add_one_mul, Nat.sub_add_cancel (by omega)]
    omega
  have hp_last : N - 1 ≤ pFn (d - 1) := by
    have h1 := (hsu (d - 1)).2.1
    rw [show d - 1 + 1 = d by omega] at h1
    have hsd : N ≤ sFn d := by dsimp only [sFn]; omega
    omega
  have hp_top : pFn (d - 1) ≤ N + (k - uFn 0) := by
    have h1 := (hsu (d - 1)).2.1
    rw [show d - 1 + 1 = d by omega] at h1
    have hsd : sFn d ≤ N + (k + 1) / 2 := by dsimp only [sFn]; omega
    dsimp only [uFn] at hsd ⊢
    omega
  have hs_last_cov : N + (k - uFn 0) - 1 ≤ sFn (d - 1) + k := by
    have h2 : sFn (d - 1) + k - uFn (d - 1) + 1 = sFn d := by
      have := (hsu (d - 1)).2.1
      rw [show d - 1 + 1 = d by omega] at this
      dsimp only [pFn] at this
      exact this.symm
    dsimp only [sFn, uFn] at h2 ⊢
    omega
  -- Step 3: Select the largest `r < d` with `sFn r ≤ i.val` and cover all wraparound cases.
  let S : Finset ℕ := (Finset.range d).filter fun r ↦ sFn r ≤ i.val
  have h0S : 0 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by simp [sFn]⟩
  obtain ⟨r, hrS, hrmax⟩ := S.exists_max_image id ⟨0, h0S⟩
  have hrd : r < d := Finset.mem_range.mp (Finset.mem_filter.mp hrS).1
  have hsr : sFn r ≤ i.val := (Finset.mem_filter.mp hrS).2
  have hir : i.val ≤ pFn r := by
    by_cases hr1 : r + 1 < d
    · by_contra hgt
      have hmem : r + 1 ∈ S := Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr hr1, by rw [(hsu r).2.1]; omega⟩
      have hle_max := hrmax (r + 1) hmem
      change r + 1 ≤ r at hle_max
      omega
    · have heq : r = d - 1 := by omega
      subst heq; exact le_trans (by omega) hp_last
  have hdi_lt : ∀ q : ℕ, sFn q < N → (i.val + N - sFn q % N) % N =
      if sFn q ≤ i.val then i.val - sFn q else i.val + N - sFn q := fun q hsq ↦ by
    rw [Nat.mod_eq_of_lt hsq, nat_mod_sub_eq_of_lt i.isLt hsq]
  have hp_eq : ∀ q : ℕ, pFn q = sFn q + k - uFn q := fun _ ↦ rfl
  by_cases hit : pFn r ≤ i.val + δ
  · refine ⟨⟨r, hrd⟩, hcond r hrd (Or.inl ?_)⟩
    change (i.val + N - sFn r % N) % N ≤ k - uFn r ∧
      k - uFn r ≤ (i.val + N - sFn r % N) % N + δ
    rw [hdi_lt r (hs_lt r hrd)]
    simp only [hsr, ↓reduceIte]
    have hpr := hp_eq r
    have hur := (hsu r).1
    omega
  · by_cases hr0 : 1 ≤ r
    · have hr1_lt : r - 1 < d := by dsimp only [d, N] at hrd ⊢; omega
      refine ⟨⟨r - 1, hr1_lt⟩, hcond (r - 1) hr1_lt (Or.inr ?_)⟩
      have hstep := hsu (r - 1)
      have hur := (hsu r).1
      rw [show r - 1 + 1 = r by omega] at hstep
      have hsr1 : sFn (r - 1) ≤ i.val := by have := hp_eq (r - 1); omega
      change k - uFn (r - 1) < (i.val + N - sFn (r - 1) % N) % N ∧
        (i.val + N - sFn (r - 1) % N) % N + δ ≤ k
      rw [hdi_lt (r - 1) (hs_lt (r - 1) hr1_lt)]
      simp only [hsr1, ↓reduceIte]
      have hp1 := hp_eq (r - 1)
      have hp0 := hp_eq r
      omega
    · have hr_eq : r = 0 := by omega
      subst hr_eq
      have hs0 : sFn 0 = 0 := by simp [sFn]
      have hp0 : pFn 0 = k - uFn 0 := by rw [hp_eq 0, hs0, zero_add]
      have hi_small : i.val + δ < k - uFn 0 := by omega
      have hd1_lt : d - 1 < d := by dsimp only [d, N] at hd_ge3 ⊢; omega
      have hsd1 := hs_lt (d - 1) hd1_lt
      have hud1 := (hsu (d - 1)).1
      have hp_d1 := hp_eq (d - 1)
      have hnot_d1 : ¬ sFn (d - 1) ≤ i.val := fun hsle ↦ by omega
      by_cases hwrap : pFn (d - 1) < i.val + N
      · refine ⟨⟨d - 1, hd1_lt⟩, hcond (d - 1) hd1_lt (Or.inr ?_)⟩
        change k - uFn (d - 1) < (i.val + N - sFn (d - 1) % N) % N ∧
          (i.val + N - sFn (d - 1) % N) % N + δ ≤ k
        rw [hdi_lt (d - 1) hsd1]
        simp only [hnot_d1, ↓reduceIte]
        omega
      · by_cases hhit_d : pFn (d - 1) ≤ i.val + N + δ
        · refine ⟨⟨d - 1, hd1_lt⟩, hcond (d - 1) hd1_lt (Or.inl ?_)⟩
          change (i.val + N - sFn (d - 1) % N) % N ≤ k - uFn (d - 1) ∧
            k - uFn (d - 1) ≤ (i.val + N - sFn (d - 1) % N) % N + δ
          rw [hdi_lt (d - 1) hsd1]
          simp only [hnot_d1, ↓reduceIte]
          omega
        · have hd2_lt : d - 2 < d := by dsimp only [d, N] at hd_ge3 ⊢; omega
          refine ⟨⟨d - 2, hd2_lt⟩, hcond (d - 2) hd2_lt (Or.inr ?_)⟩
          have hstep := hsu (d - 2)
          rw [show d - 2 + 1 = d - 1 by omega] at hstep
          have hsd2 := hs_lt (d - 2) hd2_lt
          have hnot2 : ¬ sFn (d - 2) ≤ i.val := fun hsle ↦ by
            have hmem : d - 2 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hd2_lt, hsle⟩
            have hle_max := hrmax (d - 2) hmem
            change d - 2 ≤ 0 at hle_max
            dsimp only [d, N] at hd_ge3 hle_max
            omega
          change k - uFn (d - 2) < (i.val + N - sFn (d - 2) % N) % N ∧
            (i.val + N - sFn (d - 2) % N) % N + δ ≤ k
          rw [hdi_lt (d - 2) hsd2]
          simp only [hnot2, ↓reduceIte]
          have hp_d2 := hp_eq (d - 2)
          omega

private lemma crown_rev_atom_atom {n k : ℕ} (hn : 3 ≤ n) (hk : 1 ≤ k)
    {i₁ i₂ : Fin (n + k)} (hne : i₁ ≠ i₂) :
    ∃ j : Fin (n + k), GeneralizedCrown.atom i₁ ≤ GeneralizedCrown.coatom j ∧
      ¬ GeneralizedCrown.atom i₂ ≤ GeneralizedCrown.coatom j := by
  let N := n + k
  let δ := (i₁.val + N - i₂.val) % N
  have hδ_pos : 0 < δ := by
    by_contra h0
    have hz : δ = 0 := by omega
    dsimp only [δ] at hz
    rw [nat_mod_sub_eq_of_lt i₁.isLt i₂.isLt] at hz
    split_ifs at hz <;> [exact hne (Fin.ext (by omega)); omega]
  by_cases hδ : δ ≤ k + 1
  · refine ⟨⟨(i₁.val + N - 1) % N, Nat.mod_lt _ (by omega)⟩, ?_, ?_⟩
    · rw [GeneralizedCrown.atom_le_coatom_iff]
      change k < ((i₁.val + N - 1) % N + N - i₁.val) % N
      rw [nat_mod_sub_eq_of_lt (Nat.mod_lt _ (by omega)) i₁.isLt,
        nat_mod_sub_eq_of_lt i₁.isLt (by omega : 1 < N)]
      split_ifs <;> omega
    · rw [GeneralizedCrown.atom_le_coatom_iff]
      change ¬ k < ((i₁.val + N - 1) % N + N - i₂.val) % N
      rw [nat_mod_sub_eq_of_lt (Nat.mod_lt _ (by omega)) i₂.isLt,
        nat_mod_sub_eq_of_lt i₁.isLt (by omega : 1 < N)]
      have hδ_eq : δ = if i₂.val ≤ i₁.val then i₁.val - i₂.val else i₁.val + N - i₂.val :=
        nat_mod_sub_eq_of_lt i₁.isLt i₂.isLt
      split_ifs at hδ_eq ⊢ <;> omega
  · refine ⟨⟨(i₂.val + k) % N, Nat.mod_lt _ (by omega)⟩, ?_, ?_⟩
    · rw [GeneralizedCrown.atom_le_coatom_iff]
      change k < ((i₂.val + k) % N + N - i₁.val) % N
      have h1 : (i₂.val + k) % N = if i₂.val + k < N then i₂.val + k else i₂.val + k - N :=
        nat_add_mod_eq_of_lt i₂.isLt (by omega)
      have h2 : δ = if i₂.val ≤ i₁.val then i₁.val - i₂.val else i₁.val + N - i₂.val :=
        nat_mod_sub_eq_of_lt i₁.isLt i₂.isLt
      rw [h1, nat_mod_sub_eq_of_lt (by split_ifs <;> omega) i₁.isLt]
      split_ifs at h2 ⊢ <;> omega
    · rw [GeneralizedCrown.atom_le_coatom_iff]
      change ¬ k < ((i₂.val + k) % N + N - i₂.val) % N
      rw [nat_add_mod_sub_self_cancel i₂.isLt (by omega : k < N)]
      omega

private lemma crown_rev_coatom_coatom {n k : ℕ} (hn : 3 ≤ n) (hk : 1 ≤ k)
    {j₁ j₂ : Fin (n + k)} (hne : j₁ ≠ j₂) :
    ∃ i : Fin (n + k), GeneralizedCrown.atom i ≤ GeneralizedCrown.coatom j₂ ∧
      ¬ GeneralizedCrown.atom i ≤ GeneralizedCrown.coatom j₁ := by
  let N := n + k
  let δ := (j₂.val + N - j₁.val) % N
  have hδ_pos : 0 < δ := by
    by_contra h0
    have hz : δ = 0 := by omega
    dsimp only [δ] at hz
    rw [nat_mod_sub_eq_of_lt j₂.isLt j₁.isLt] at hz
    split_ifs at hz <;> [exact hne (Fin.ext (by omega)); omega]
  by_cases hδ : δ ≤ N - k - 1
  · refine ⟨⟨(j₁.val + N - k) % N, Nat.mod_lt _ (by omega)⟩, ?_, ?_⟩
    · rw [GeneralizedCrown.atom_le_coatom_iff]
      change k < (j₂.val + N - (j₁.val + N - k) % N) % N
      have h1 := nat_mod_sub_eq_of_lt j₁.isLt (by omega : k < N)
      have h2 := nat_mod_sub_eq_of_lt j₂.isLt j₁.isLt
      change (j₁.val + N - k) % N = _ at h1
      change δ = _ at h2
      rw [h1, nat_mod_sub_eq_of_lt j₂.isLt (by split_ifs <;> omega)]
      split_ifs at h2 ⊢ <;> omega
    · rw [GeneralizedCrown.atom_le_coatom_iff]
      change ¬ k < (j₁.val + N - (j₁.val + N - k) % N) % N
      have h1 := nat_mod_sub_eq_of_lt j₁.isLt (by omega : k < N)
      change (j₁.val + N - k) % N = _ at h1
      rw [h1, nat_mod_sub_eq_of_lt j₁.isLt (by split_ifs <;> omega)]
      split_ifs <;> omega
  · refine ⟨⟨(j₂.val + 1) % N, Nat.mod_lt _ (by omega)⟩, ?_, ?_⟩
    · rw [GeneralizedCrown.atom_le_coatom_iff]
      change k < (j₂.val + N - (j₂.val + 1) % N) % N
      rw [nat_sub_add_one_mod_eq (by omega) j₂.isLt]
      omega
    · rw [GeneralizedCrown.atom_le_coatom_iff]
      change ¬ k < (j₁.val + N - (j₂.val + 1) % N) % N
      have h1 := nat_add_one_mod_eq j₂.isLt
      have h2 := nat_mod_sub_eq_of_lt j₂.isLt j₁.isLt
      change δ = _ at h2
      rw [h1, nat_mod_sub_eq_of_lt j₁.isLt (by split_ifs <;> omega)]
      split_ifs at h2 ⊢ <;> omega

private lemma crown_upper_bound {n k : ℕ} (hn : 3 ≤ n) (hk : 1 ≤ k) :
    posetDim (GeneralizedCrown n k) ≤ (2 * (n + k) + k + 1) / (k + 2) := by
  let N := n + k
  let d := (2 * N + k + 1) / (k + 2)
  rw [posetDim_le_iff_nonempty_orderEmbedding_nat]
  let f : GeneralizedCrown n k → Fin d → ℕ := fun x r ↦ crownRank n k r.val x
  have hrel : ∀ x y : GeneralizedCrown n k, (∀ r : Fin d, f x r ≤ f y r) ↔ x ≤ y := by
    intro x y
    constructor
    -- Step 1: Coordinatewise `f x r ≤ f y r` reflects order relations across all four layer pairs.
    · intro hle
      rcases x with ⟨ux, ix⟩; rcases y with ⟨uy, iy⟩
      cases ux <;> cases uy
      · by_cases heq : ix = iy
        · subst heq; exact le_rfl
        · obtain ⟨j, hj1, hj2⟩ := crown_rev_atom_atom hn hk (Ne.symm heq)
          obtain ⟨r, hr⟩ := crownRank_coatom_lt_atom_of_not_le hn hk hj2
          have h1 := crownRank_atom_lt_coatom (r := r.val) hn hk hj1
          have h2 := hle r
          dsimp only [f, GeneralizedCrown.atom, GeneralizedCrown.coatom] at h1 h2 hr
          omega
      · by_contra hnot
        obtain ⟨r, hr⟩ := crownRank_coatom_lt_atom_of_not_le hn hk hnot
        have h2 := hle r
        dsimp only [f, GeneralizedCrown.atom, GeneralizedCrown.coatom] at hr h2
        omega
      · exfalso
        have h0 : 0 < d := Nat.div_pos (by omega) (by omega)
        by_cases hle' : GeneralizedCrown.atom iy ≤ GeneralizedCrown.coatom ix
        · have h1 := crownRank_atom_lt_coatom (r := 0) hn hk hle'
          have h2 := hle ⟨0, h0⟩
          dsimp only [f, GeneralizedCrown.atom, GeneralizedCrown.coatom] at h1 h2
          omega
        · let i' : Fin N := ⟨(ix.val + 1) % N, Nat.mod_lt _ (by omega)⟩
          let j' : Fin N := ⟨(iy.val + k + 1) % N, Nat.mod_lt _ (by omega)⟩
          have hi'le : GeneralizedCrown.atom i' ≤ GeneralizedCrown.coatom ix := by
            rw [GeneralizedCrown.atom_le_coatom_iff]
            change k < (ix.val + N - (ix.val + 1) % N) % N
            rw [nat_sub_add_one_mod_eq (by omega) ix.isLt]
            omega
          have hj'le : GeneralizedCrown.atom iy ≤ GeneralizedCrown.coatom j' := by
            rw [GeneralizedCrown.atom_le_coatom_iff]
            change k < ((iy.val + k + 1) % N + N - iy.val) % N
            rw [show iy.val + k + 1 = iy.val + (k + 1) by omega,
              nat_add_mod_sub_self_cancel iy.isLt (by omega : k + 1 < N)]
            omega
          have hnot_ij : ¬ GeneralizedCrown.atom i' ≤ GeneralizedCrown.coatom j' := by
            rw [GeneralizedCrown.atom_le_coatom_iff]
            change ¬ k < ((iy.val + k + 1) % N + N - (ix.val + 1) % N) % N
            have hδ : (ix.val + N - iy.val) % N ≤ k :=
              Nat.not_lt.mp (mt GeneralizedCrown.atom_le_coatom_iff.mpr hle')
            have hi'1 := nat_add_one_mod_eq ix.isLt
            have hj'1 := nat_add_mod_eq_of_lt iy.isLt (by omega : k + 1 < N)
            rw [show iy.val + k + 1 = iy.val + (k + 1) by omega]
            have hδ1 := nat_mod_sub_eq_of_lt ix.isLt iy.isLt
            rw [hδ1] at hδ
            rw [hi'1, hj'1, nat_mod_sub_eq_of_lt (by split_ifs <;> omega) (by split_ifs <;> omega)]
            split_ifs at hδ ⊢ <;> omega
          obtain ⟨r, hr⟩ := crownRank_coatom_lt_atom_of_not_le hn hk hnot_ij
          have h1 := crownRank_atom_lt_coatom (r := r.val) hn hk hi'le
          have h2 := crownRank_atom_lt_coatom (r := r.val) hn hk hj'le
          have h3 := hle r
          dsimp only [f, GeneralizedCrown.atom, GeneralizedCrown.coatom] at h1 h2 h3 hr
          omega
      · by_cases heq : ix = iy
        · subst heq; exact le_rfl
        · obtain ⟨i, hi1, hi2⟩ := crown_rev_coatom_coatom hn hk (Ne.symm heq)
          obtain ⟨r, hr⟩ := crownRank_coatom_lt_atom_of_not_le hn hk hi2
          have h1 := crownRank_atom_lt_coatom (r := r.val) hn hk hi1
          have h2 := hle r
          dsimp only [f, GeneralizedCrown.atom, GeneralizedCrown.coatom] at h1 h2 hr
          omega
    -- Step 2: Every poset relation `x ≤ y` is preserved coordinatewise by `crownRank`.
    · intro hxy r
      rcases eq_or_lt_of_le hxy with rfl | hlt
      · exact le_rfl
      · rcases GeneralizedCrown.lt_iff.mp hlt with ⟨hx, hy, hmod⟩
        have heq : x = GeneralizedCrown.atom x.idx ∧ y = GeneralizedCrown.coatom y.idx := by
          rcases x with ⟨ux, ix⟩; rcases y with ⟨uy, iy⟩
          simp only at hx hy; subst hx; subst hy; exact ⟨rfl, rfl⟩
        rw [heq.1, heq.2]
        exact (crownRank_atom_lt_coatom hn hk (GeneralizedCrown.atom_le_coatom_iff.mpr hmod)).le
  exact ⟨{ toFun := f
           inj' := fun x y hxy ↦ le_antisymm
             ((hrel x y).mp fun r ↦ le_of_eq (congr_fun hxy r))
             ((hrel y x).mp fun r ↦ le_of_eq (congr_fun hxy r).symm)
           map_rel_iff' := hrel _ _ }⟩

end UpperBound

/-! ### Exact order dimension of generalized crowns -/

private def generalizedCrownZeroOrderIso (n : ℕ) :
    GeneralizedCrown n 0 ≃o StandardExample n where
  toFun x := ⟨x.upper, Fin.cast (Nat.add_zero n) x.idx⟩
  invFun x := ⟨x.upper, Fin.cast (Nat.add_zero n).symm x.idx⟩
  left_inv := fun ⟨_, _⟩ ↦ rfl
  right_inv := fun ⟨_, _⟩ ↦ rfl
  map_rel_iff' := fun {x y} ↦ by
    change (⟨x.upper, Fin.cast (Nat.add_zero n) x.idx⟩ : StandardExample n) ≤
      ⟨y.upper, Fin.cast (Nat.add_zero n) y.idx⟩ ↔ x ≤ y
    rcases x with ⟨ux, ix⟩; rcases y with ⟨uy, iy⟩
    rw [StandardExample.le_def, GeneralizedCrown.le_def]
    cases ux <;> cases uy
    · constructor
      · rintro (h | ⟨_, h2, _⟩)
        · exact Or.inl (congrArg (fun z : StandardExample n ↦
            (⟨z.upper, Fin.cast (Nat.add_zero n).symm z.idx⟩ : GeneralizedCrown n 0)) h)
        · cases h2
      · rintro (h | ⟨_, h2, _⟩)
        · exact Or.inl (congrArg (fun z : GeneralizedCrown n 0 ↦
            (⟨z.upper, Fin.cast (Nat.add_zero n) z.idx⟩ : StandardExample n)) h)
        · cases h2
    · constructor
      · rintro (h | ⟨_, _, hne⟩)
        · cases congrArg (fun z : StandardExample n ↦ z.upper) h
        · refine Or.inr ⟨rfl, rfl, ?_⟩
          simp only [Nat.add_zero]
          have hne' : ix.val ≠ iy.val := fun hh ↦ hne (Fin.ext hh)
          by_cases hlt : ix.val < iy.val
          · rw [show iy.val + n - ix.val = n + (iy.val - ix.val) by omega,
              Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]; omega
          · rw [Nat.mod_eq_of_lt (by omega : iy.val + n - ix.val < n)]; omega
      · rintro (h | ⟨_, _, hmod⟩)
        · cases congrArg GeneralizedCrown.upper h
        · refine Or.inr ⟨rfl, rfl, fun heq ↦ ?_⟩
          simp only [Nat.add_zero] at hmod
          have hv : ix.val = iy.val := congrArg Fin.val heq
          rw [hv, show iy.val + n - iy.val = n by omega, Nat.mod_self] at hmod
          omega
    · constructor
      · rintro (h | ⟨h1, _⟩)
        · cases congrArg (fun z : StandardExample n ↦ z.upper) h
        · cases h1
      · rintro (h | ⟨h1, _⟩)
        · cases congrArg GeneralizedCrown.upper h
        · cases h1
    · constructor
      · rintro (h | ⟨h1, _⟩)
        · exact Or.inl (congrArg (fun z : StandardExample n ↦
            (⟨z.upper, Fin.cast (Nat.add_zero n).symm z.idx⟩ : GeneralizedCrown n 0)) h)
        · cases h1
      · rintro (h | ⟨h1, _⟩)
        · exact Or.inl (congrArg (fun z : GeneralizedCrown n 0 ↦
            (⟨z.upper, Fin.cast (Nat.add_zero n) z.idx⟩ : StandardExample n)) h)
        · cases h1

/-- **Trotter's Generalized Crown Theorem**: for `n ≥ 3` and `k ≥ 0`, the order dimension of the
generalized crown `GeneralizedCrown n k` is `⌈2(n + k)/(k + 2)⌉ = (2(n + k) + k + 1)/(k + 2)`. -/
theorem trotterGeneralizedCrown_exactOrderDimension {n k : ℕ} (hn : 3 ≤ n) :
    posetDim (GeneralizedCrown n k) = (2 * (n + k) + k + 1) / (k + 2) := by
  rcases k with rfl | k
  · rw [OrderIso.posetDim_eq (generalizedCrownZeroOrderIso n),
      posetDim_standardExample (by omega)]
    omega
  · exact le_antisymm (crown_upper_bound hn (Nat.succ_pos k))
      (crown_lower_bound hn (Nat.succ_pos k))

-- Non-degenerate witness: `S_3^1` is nontrivial and has order dimension `3`.
example : Nontrivial (GeneralizedCrown 3 1) ∧ posetDim (GeneralizedCrown 3 1) = 3 :=
  ⟨inferInstance, by
    simpa using trotterGeneralizedCrown_exactOrderDimension (n := 3) (k := 1) (by decide)⟩

end PaperLib.Order.Dimension
