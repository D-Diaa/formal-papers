module

public import PaperLib.Algebra.Hyperstructure.NAry.Hyperring
public import PaperLib.Algebra.Hyperstructure.KrasnerHyperring
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Fin

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.List.OfFn

/-!
# Binary Reduction and Reconstruction for Commutative Unital Krasner $(m, n)$-Hyperrings

This module constructs the canonical binary reduction of every commutative unital Krasner
$(m, n)$-hyperring (`m, n ≥ 2`) to a commutative binary Krasner hyperring (`CommKrasnerHyperring`)
and proves the exact reconstruction formulas expressing `mulN`, `NAryOp.iter mulN`, and `haddN`
as finite products and finite hypersums in the binary slice:

1. **Binary slices (`add2`, `mul2`)**: `add2 x y := haddN (x, y, 0, …, 0)` and
   `mul2 x y := mulN (x, y, 1, …, 1)` together with their associativity, commutativity, identity,
   absorbing-zero, negation, reversibility, and distributivity laws.
2. **Canonical `CommKrasnerHyperring` bridge (`BinarySlice`)**: wraps any carrier `R` with
   `[CommKrasnerNAryHyperring R m n]` in `BinarySlice R m n`, equipping it with a canonical
   `CommKrasnerHyperring` instance (and hence `AddCanonicalHypergroup` and `CommMonoidWithZero`).
3. **Reconstruction identities**:
   - `mulN_padConst_eq_finset_prod` and `mulN_eq_finset_prod`: `mulN` equals `Finset.prod` in
     `BinarySlice R m n`.
   - `mulN_iter_const`: `NAryOp.iter mulN l (const _ x)` equals `x ^ (l * (n - 1) + 1)` in
     `BinarySlice R m n`.
   - `haddN_padConst_eq_haddList` and `haddN_eq_haddList`: `haddN` equals `haddList` in
     `BinarySlice R m n`.

## Main declarations
- `NAryHyperstructure.add2`, `NAryHyperstructure.mul2`: binary slice hyperaddition and
  multiplication.
- `NAryHyperstructure.BinarySlice`, `NAryHyperstructure.BinarySlice.instCommKrasnerHyperring`:
  canonical bridge to `CommKrasnerHyperring`.
- `NAryHyperstructure.mulN_eq_finset_prod`, `NAryHyperstructure.mulN_padConst_eq_finset_prod`,
  `NAryHyperstructure.mulN_iter_const`, `NAryHyperstructure.haddN_padConst_eq_haddList`,
  `NAryHyperstructure.haddN_eq_haddList`: reconstruction of `mulN` and `haddN`.
-/

public section

namespace NAryHyperstructure

/-! ### Private Polymorphic Tuple Helpers -/

private lemma pair_comp_swap_one_last {α : Type*} {m : ℕ} (hm : 2 ≤ m) (a b e : α) :
    (fun k : Fin m ↦ if k.1 = 0 then a else if k.1 = m - 1 then b else e) =
      NAryTuple.pair hm a b e ∘ Equiv.swap (⟨1, by omega⟩ : Fin m) ⟨m - 1, by omega⟩ := by
  have hm0 : 0 < m := by omega
  have hm1 : 1 < m := by omega
  have hml : m - 1 < m := by omega
  let i1 : Fin m := ⟨1, hm1⟩
  let il : Fin m := ⟨m - 1, hml⟩
  funext k
  simp only [Function.comp_apply]
  by_cases h0 : k.1 = 0
  · have hne1 : k ≠ i1 := fun h ↦ by have := congrArg Fin.val h; simp [i1] at this; omega
    have hnel : k ≠ il := fun h ↦ by have := congrArg Fin.val h; simp [il] at this; omega
    rw [Equiv.swap_apply_of_ne_of_ne hne1 hnel, show k = ⟨0, hm0⟩ from Fin.ext h0,
      NAryTuple.pair_zero]
    simp
  · by_cases hlast : k.1 = m - 1
    · rw [show k = il from Fin.ext hlast, Equiv.swap_apply_right, NAryTuple.pair_one]
      simp [il, show m - 1 ≠ 0 by omega]
    · by_cases h1 : k.1 = 1
      · rw [show k = i1 from Fin.ext h1, Equiv.swap_apply_left,
          NAryTuple.pair_of_two_le hm a b e (by change 2 ≤ m - 1; omega)]
        simp [i1, show (1 : ℕ) ≠ m - 1 by omega]
      · have hne1 : k ≠ i1 := fun h ↦ h1 (congrArg Fin.val h)
        have hnel : k ≠ il := fun h ↦ hlast (congrArg Fin.val h)
        rw [Equiv.swap_apply_of_ne_of_ne hne1 hnel, NAryTuple.pair_of_two_le hm a b e (by omega)]
        simp [h0, hlast]

private def assocPairTuple {α : Type*} {m : ℕ} (a b c e : α) : Fin (2 * m - 1) → α :=
  fun t ↦ if t.1 = 0 then a else if t.1 = m - 1 then b else if t.1 = m then c else e

private lemma assoc_pair_tuples {α : Type*} {m : ℕ} (hm : 2 ≤ m) (a b c e : α) :
    NAryTuple.innerSlice (assocPairTuple (m := m) a b c e) ⟨0, by omega⟩ =
        (fun k : Fin m ↦ if k.1 = 0 then a else if k.1 = m - 1 then b else e) ∧
      (∀ w, NAryTuple.outerTuple (assocPairTuple (m := m) a b c e) ⟨0, by omega⟩ w =
        NAryTuple.pair hm w c e) ∧
      NAryTuple.innerSlice (assocPairTuple (m := m) a b c e) ⟨m - 1, by omega⟩ =
        NAryTuple.pair hm b c e ∧
      ∀ w, NAryTuple.outerTuple (assocPairTuple (m := m) a b c e) ⟨m - 1, by omega⟩ w =
        (fun k : Fin m ↦ if k.1 = 0 then a else if k.1 = m - 1 then w else e) := by
  have hm0 : 0 < m := by omega
  have hm1 : 1 < m := by omega
  have hml : m - 1 < m := by omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · funext k
    rw [NAryTuple.innerSlice_apply]
    have hkn : k.1 ≠ m := Nat.ne_of_lt k.isLt
    simp only [assocPairTuple, Nat.zero_add, hkn, ↓reduceIte]
  · intro w; funext k
    by_cases h0 : k.1 = 0
    · rw [show k = ⟨0, hm0⟩ from Fin.ext h0]; simp
    · by_cases h1 : k.1 = 1
      · rw [show k = ⟨1, hm1⟩ from Fin.ext h1,
          NAryTuple.outerTuple_of_gt _ ⟨0, hm0⟩ w (by simp), NAryTuple.pair_one]
        simp only [assocPairTuple]
        split_ifs <;> first | rfl | omega
      · rw [NAryTuple.outerTuple_of_gt _ ⟨0, hm0⟩ w (by simp; omega),
          NAryTuple.pair_of_two_le hm w c e (by omega)]
        simp only [assocPairTuple]
        split_ifs <;> first | rfl | omega
  · funext k
    rw [NAryTuple.innerSlice_apply]
    by_cases h0 : k.1 = 0
    · rw [show k = ⟨0, hm0⟩ from Fin.ext h0, NAryTuple.pair_zero]
      simp only [assocPairTuple]
      split_ifs <;> first | rfl | omega
    · by_cases h1 : k.1 = 1
      · rw [show k = ⟨1, hm1⟩ from Fin.ext h1, NAryTuple.pair_one]
        have hval : (⟨m - 1, hml⟩ : Fin m).1 + (⟨1, hm1⟩ : Fin m).1 = m := by simp; omega
        simp only [assocPairTuple, hval]
        split_ifs <;> first | rfl | omega
      · rw [NAryTuple.pair_of_two_le hm b c e (by omega)]
        simp only [assocPairTuple]
        split_ifs <;> first | rfl | omega
  · intro w; funext k
    by_cases hlast : k.1 = m - 1
    · rw [show k = ⟨m - 1, hml⟩ from Fin.ext hlast, NAryTuple.outerTuple_self]
      have hne0 : m - 1 ≠ 0 := by omega
      simp only [hne0, ↓reduceIte]
    · rw [NAryTuple.outerTuple_of_lt _ ⟨m - 1, hml⟩ w (by simp; omega)]
      have hnem : k.1 ≠ m := Nat.ne_of_lt k.isLt
      simp only [assocPairTuple, hlast, hnem, ↓reduceIte]

private def padConstSuccTuple {α : Type*} {k n : ℕ} (e : α) (v : Fin (k + 1) → α) :
    Fin (2 * n - 1) → α :=
  fun t ↦ if ht : t.1 < k then v ⟨t.1, by omega⟩ else if t.1 = n then v (Fin.last k) else e

private lemma padConst_succ_tuples {α : Type*} {k n : ℕ} (hk0 : 1 ≤ k) (hk : k + 1 ≤ n)
    (e : α) (v : Fin (k + 1) → α) :
    NAryTuple.innerSlice (padConstSuccTuple (n := n) e v) ⟨0, by omega⟩ =
        NAryTuple.padConst (Nat.le_of_succ_le hk) e (v ∘ Fin.castSucc) ∧
      (∀ w, NAryTuple.outerTuple (padConstSuccTuple (n := n) e v) ⟨0, by omega⟩ w =
        NAryTuple.pair (by omega : 2 ≤ n) w (v (Fin.last k)) e) ∧
      NAryTuple.innerSlice (padConstSuccTuple (n := n) e v) ⟨k, by omega⟩ =
        Function.update (fun _ : Fin n ↦ e) ⟨n - k, by omega⟩ (v (Fin.last k)) ∧
      NAryTuple.outerTuple (padConstSuccTuple (n := n) e v) ⟨k, by omega⟩ (v (Fin.last k)) =
        NAryTuple.padConst hk e v := by
  have hn0 : 0 < n := by omega
  have hn1 : 1 < n := by omega
  have hkn : k < n := by omega
  have hnk : n - k < n := by omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · funext i
    rw [NAryTuple.innerSlice_apply]
    by_cases hi : i.1 < k
    · rw [NAryTuple.padConst_of_lt _ e _ hi]
      have hlt : 0 + i.1 < k := by omega
      simp only [padConstSuccTuple, hlt, ↓reduceDIte, Function.comp_apply]
      congr 1; exact Fin.ext (by simp)
    · rw [NAryTuple.padConst_of_ge _ e _ (by omega)]
      have hlt : ¬0 + i.1 < k := by omega
      have hne : 0 + i.1 ≠ n := by omega
      simp only [padConstSuccTuple, hlt, hne, ↓reduceDIte, ↓reduceIte]
  · intro w; funext i
    by_cases h0 : i.1 = 0
    · rw [show i = ⟨0, hn0⟩ from Fin.ext h0]; simp
    · by_cases h1 : i.1 = 1
      · rw [show i = ⟨1, hn1⟩ from Fin.ext h1,
          NAryTuple.outerTuple_of_gt _ ⟨0, hn0⟩ w (by simp), NAryTuple.pair_one]
        simp only [padConstSuccTuple]
        split_ifs <;> first | rfl | omega
      · rw [NAryTuple.outerTuple_of_gt _ ⟨0, hn0⟩ w (by simp; omega),
          NAryTuple.pair_of_two_le (by omega) w (v (Fin.last k)) e (by omega)]
        simp only [padConstSuccTuple]
        split_ifs <;> first | rfl | omega
  · funext i
    rw [NAryTuple.innerSlice_apply]
    by_cases hi : i.1 = n - k
    · rw [show i = ⟨n - k, hnk⟩ from Fin.ext hi, Function.update_self]
      simp only [padConstSuccTuple]
      split_ifs <;> first | rfl | omega
    · have hne : i ≠ ⟨n - k, hnk⟩ := fun h ↦ hi (congrArg Fin.val h)
      rw [Function.update_of_ne hne]
      simp only [padConstSuccTuple]
      split_ifs <;> first | rfl | omega
  · funext i
    by_cases hlt : i.1 < k
    · rw [NAryTuple.outerTuple_of_lt _ ⟨k, hkn⟩ _ hlt, NAryTuple.padConst_of_lt hk e v (by omega)]
      simp only [padConstSuccTuple, hlt, ↓reduceDIte]
    · by_cases heq : i.1 = k
      · rw [show i = ⟨k, hkn⟩ from Fin.ext heq, NAryTuple.outerTuple_self,
          NAryTuple.padConst_of_lt hk e v (by simp)]
        rfl
      · rw [NAryTuple.outerTuple_of_gt _ ⟨k, hkn⟩ _ (by simp; omega),
          NAryTuple.padConst_of_ge hk e v (by omega)]
        simp only [padConstSuccTuple]
        split_ifs <;> first | rfl | omega

/-! ### Section 1: Binary Slices `add2` and `mul2` -/

section Add2
variable {H : Type*} {m : ℕ} [CanonicalNAryHypergroup H m]

/-- Binary slice hyperaddition `x ⊕ y := haddN (x, y, 0, …, 0)` in a canonical `m`-ary
hypergroup. -/
def add2 (x y : H) : Set H :=
  HasNAryHyperAdd.haddN (NAryTuple.pair (CanonicalNAryHypergroup.two_le (H := H) (m := m)) x y 0)

/-- Definitional unfolding of `NAryHyperstructure.add2`. -/
lemma add2_def (x y : H) :
    add2 (m := m) x y =
      HasNAryHyperAdd.haddN
        (NAryTuple.pair (CanonicalNAryHypergroup.two_le (H := H) (m := m)) x y 0) := by rfl

/-- Binary slice hyperaddition is nonempty. -/
theorem add2_nonempty (x y : H) : (add2 (m := m) x y).Nonempty :=
  NAryHyperop.isTotal_iff.mp CanonicalNAryHypergroup.haddN_nonempty _

/-- Binary slice hyperaddition is commutative. -/
theorem add2_comm (x y : H) : add2 (m := m) x y = add2 (m := m) y x := by
  have hm := CanonicalNAryHypergroup.two_le (H := H) (m := m)
  rw [add2_def, add2_def, ← NAryTuple.pair_swap hm y x 0,
    NAryHyperop.isComm_iff.mp CanonicalNAryHypergroup.haddN_comm]

/-- Right scalar zero identity for `add2`. -/
@[simp] theorem add2_zero (x : H) : add2 (m := m) x 0 = {x} := by
  rw [add2_def, NAryTuple.pair_eq_single, CanonicalNAryHypergroup.haddN_zero]

/-- Left scalar zero identity for `add2`. -/
@[simp] theorem zero_add2 (x : H) : add2 (m := m) 0 x = {x} := by
  rw [add2_comm, add2_zero]

/-- Characterization of additive inverses via `add2`. -/
@[simp] theorem zero_mem_add2_iff {x y : H} : (0 : H) ∈ add2 (m := m) x y ↔ y = -x :=
  CanonicalNAryHypergroup.zero_mem_haddN_pair_iff

/-- Characterization of equality via `add2` and negation. -/
theorem zero_mem_add2_neg_iff {x y : H} : (0 : H) ∈ add2 (m := m) x (-y) ↔ x = y :=
  CanonicalNAryHypergroup.zero_mem_haddN_pair_neg_iff

/-- Binary reversibility: `z ∈ add2 x y` implies `x ∈ add2 z (-y)` and `y ∈ add2 (-x) z`. -/
theorem mem_add2_rev {x y z : H} (hz : z ∈ add2 (m := m) x y) :
    x ∈ add2 (m := m) z (-y) ∧ y ∈ add2 (m := m) (-x) z := by
  have hm := CanonicalNAryHypergroup.two_le (H := H) (m := m)
  have hm0 : 0 < m := by omega
  have hm1 : 1 < m := by omega
  have hneg0 : -(0 : H) = 0 := CanonicalNAryHypergroup.neg_zero (H := H) (m := m)
  have h1 := CanonicalNAryHypergroup.reversible (m := m) ⟨0, hm0⟩ hz
  have h2 := CanonicalNAryHypergroup.reversible (m := m) ⟨1, hm1⟩ hz
  have heq1 : Function.update (fun j ↦ -(NAryTuple.pair hm x y 0 j)) ⟨0, hm0⟩ z =
      NAryTuple.pair hm z (-y) 0 := by
    funext k
    by_cases h0 : k.1 = 0
    · rw [show k = ⟨0, hm0⟩ from Fin.ext h0]; simp
    · by_cases h1' : k.1 = 1
      · rw [show k = ⟨1, hm1⟩ from Fin.ext h1']
        have hne : (⟨1, hm1⟩ : Fin m) ≠ ⟨0, hm0⟩ := fun h ↦ by
          have := congrArg Fin.val h; simp at this
        simp [hne]
      · have hne : k ≠ ⟨0, hm0⟩ := fun h ↦ h0 (congrArg Fin.val h)
        simp [hne, show 2 ≤ k.1 by omega, hneg0]
  have heq2 : Function.update (fun j ↦ -(NAryTuple.pair hm x y 0 j)) ⟨1, hm1⟩ z =
      NAryTuple.pair hm (-x) z 0 := by
    funext k
    by_cases h0 : k.1 = 0
    · rw [show k = ⟨0, hm0⟩ from Fin.ext h0]
      have hne : (⟨0, hm0⟩ : Fin m) ≠ ⟨1, hm1⟩ := fun h ↦ by
        have := congrArg Fin.val h; simp at this
      simp [hne]
    · by_cases h1' : k.1 = 1
      · rw [show k = ⟨1, hm1⟩ from Fin.ext h1']; simp
      · have hne : k ≠ ⟨1, hm1⟩ := fun h ↦ h1' (congrArg Fin.val h)
        simp [hne, show 2 ≤ k.1 by omega, hneg0]
  rw [NAryTuple.pair_zero, heq1] at h1
  rw [NAryTuple.pair_one, heq2] at h2
  exact ⟨h1, h2⟩

private lemma haddN_pair_at_last (a b : H) :
    HasNAryHyperAdd.haddN
        (fun k : Fin m ↦ if k.1 = 0 then a else if k.1 = m - 1 then b else (0 : H)) =
      add2 (m := m) a b := by
  have hm := CanonicalNAryHypergroup.two_le (H := H) (m := m)
  rw [pair_comp_swap_one_last hm a b 0, add2_def,
    NAryHyperop.isComm_iff.mp CanonicalNAryHypergroup.haddN_comm]

/-- Binary slice hyperaddition is associative: `(a ⊕ b) ⊕ c = a ⊕ (b ⊕ c)`. -/
theorem add2_assoc (a b c : H) :
    (⋃ w ∈ add2 (m := m) a b, add2 (m := m) w c) =
      ⋃ w ∈ add2 (m := m) b c, add2 (m := m) a w := by
  have hm := CanonicalNAryHypergroup.two_le (H := H) (m := m)
  obtain ⟨hinner0, houter0, hinnerLast, houterLast⟩ := assoc_pair_tuples hm a b c (0 : H)
  have hassoc := NAryHyperop.isAssoc_iff.mp
    (CanonicalNAryHypergroup.haddN_assoc (H := H) (m := m))
    (assocPairTuple (m := m) a b c 0) ⟨0, by omega⟩ ⟨m - 1, by omega⟩
  rw [NAryHyperop.assocEval_def, NAryHyperop.assocEval_def] at hassoc
  simpa only [hinner0, houter0, hinnerLast, houterLast, haddN_pair_at_last, add2_def] using hassoc

end Add2

section Mul2
variable {R : Type*} {m n : ℕ} [CommKrasnerNAryHyperring R m n]

/-- Binary slice multiplication `x ⊙ y := mulN (x, y, 1, …, 1)` in a Krasner `(m, n)`-hyperring. -/
def mul2 (x y : R) : R :=
  HasNAryMul.mulN (NAryTuple.pair (KrasnerNAryHyperring.two_le_mul (R := R) (m := m) (n := n))
    x y 1)

/-- Definitional unfolding of `NAryHyperstructure.mul2`. -/
lemma mul2_def (x y : R) :
    mul2 (m := m) (n := n) x y =
      HasNAryMul.mulN (NAryTuple.pair
        (KrasnerNAryHyperring.two_le_mul (R := R) (m := m) (n := n)) x y 1) := by rfl

/-- Binary slice multiplication is commutative. -/
theorem mul2_comm (x y : R) : mul2 (m := m) (n := n) x y = mul2 (m := m) (n := n) y x :=
  CommKrasnerNAryHyperring.mulN_pair_comm x y 1

/-- Right scalar identity for `mul2`. -/
@[simp] theorem mul2_one (x : R) : mul2 (m := m) (n := n) x 1 = x := by
  rw [mul2_def, NAryTuple.pair_eq_single, KrasnerNAryHyperring.mulN_single_one]

/-- Left scalar identity for `mul2`. -/
@[simp] theorem one_mul2 (x : R) : mul2 (m := m) (n := n) 1 x = x := by
  rw [mul2_comm, mul2_one]

/-- Left absorbing zero for `mul2`. -/
@[simp] theorem zero_mul2 (x : R) : mul2 (m := m) (n := n) 0 x = 0 := by
  have hn := KrasnerNAryHyperring.two_le_mul (R := R) (m := m) (n := n)
  rw [mul2_def, ← NAryTuple.update_pair_zero hn 0 x 0 1]
  exact NAryOp.isZero_iff.mp KrasnerNAryHyperring.mulN_zero ⟨0, by omega⟩ _

/-- Right absorbing zero for `mul2`. -/
@[simp] theorem mul2_zero (x : R) : mul2 (m := m) (n := n) x 0 = 0 := by
  rw [mul2_comm, zero_mul2]

private lemma mulN_pair_at_last (a b : R) :
    HasNAryMul.mulN
        (fun k : Fin n ↦ if k.1 = 0 then a else if k.1 = n - 1 then b else (1 : R)) =
      mul2 (m := m) (n := n) a b := by
  have hn := KrasnerNAryHyperring.two_le_mul (R := R) (m := m) (n := n)
  rw [pair_comp_swap_one_last hn a b 1, mul2_def, CommKrasnerNAryHyperring.mulN_comp_perm]

/-- Binary slice multiplication is associative. -/
theorem mul2_assoc (a b c : R) :
    mul2 (m := m) (n := n) (mul2 (m := m) (n := n) a b) c =
      mul2 (m := m) (n := n) a (mul2 (m := m) (n := n) b c) := by
  have hn := KrasnerNAryHyperring.two_le_mul (R := R) (m := m) (n := n)
  obtain ⟨hinner0, houter0, hinnerLast, houterLast⟩ := assoc_pair_tuples hn a b c (1 : R)
  have hassoc := NAryOp.isAssoc_iff.mp
    (KrasnerNAryHyperring.mulN_assoc (R := R) (m := m) (n := n))
    (assocPairTuple (m := n) a b c 1) ⟨0, by omega⟩ ⟨n - 1, by omega⟩
  simpa only [hinner0, houter0, hinnerLast, houterLast, mulN_pair_at_last, mul2_def] using hassoc

/-- Left distributivity of `mul2` over `add2`. -/
theorem mul2_add2 (x y z : R) :
    (mul2 (m := m) (n := n) x ·) '' add2 (m := m) y z =
      add2 (m := m) (mul2 (m := m) (n := n) x y) (mul2 (m := m) (n := n) x z) := by
  have hm := CanonicalNAryHypergroup.two_le (H := R) (m := m)
  have hn := KrasnerNAryHyperring.two_le_mul (R := R) (m := m) (n := n)
  have hdist := NAryHyperop.isDistributive_iff.mp
    (KrasnerNAryHyperring.mulN_haddN (R := R) (m := m) (n := n))
    ⟨1, by omega⟩ (NAryTuple.pair hn x 0 1) (NAryTuple.pair hm y z 0)
  have hfun :
      (fun w ↦ HasNAryMul.mulN (Function.update (NAryTuple.pair hn x 0 1) ⟨1, by omega⟩ w)) =
        (mul2 (m := m) (n := n) x ·) := by
    funext w; simp [mul2_def]
  rw [hfun] at hdist
  rw [add2_def, hdist, add2_def]
  congr 1; funext j
  by_cases h0 : j.1 = 0
  · rw [show j = ⟨0, by omega⟩ from Fin.ext h0]; simp [← mul2_def]
  · by_cases h1 : j.1 = 1
    · rw [show j = ⟨1, by omega⟩ from Fin.ext h1]; simp [← mul2_def]
    · simp [show 2 ≤ j.1 by omega, ← mul2_def]

/-- Right distributivity of `mul2` over `add2`. -/
theorem add2_mul2 (x y z : R) :
    (fun w ↦ mul2 (m := m) (n := n) w z) '' add2 (m := m) x y =
      add2 (m := m) (mul2 (m := m) (n := n) x z) (mul2 (m := m) (n := n) y z) := by
  simpa only [mul2_comm (m := m) (n := n) z] using mul2_add2 (m := m) (n := n) z x y

/-- Left sign law `mul2 (-x) y = -(mul2 x y)`. -/
theorem neg_mul2 (x y : R) : mul2 (m := m) (n := n) (-x) y = -(mul2 (m := m) (n := n) x y) := by
  have hn := KrasnerNAryHyperring.two_le_mul (R := R) (m := m) (n := n)
  have h := KrasnerNAryHyperring.mulN_neg_slot (R := R) (m := m) (n := n) ⟨0, by omega⟩
    (NAryTuple.pair hn x y 1)
  simpa [mul2_def] using h

/-- Right sign law `mul2 x (-y) = -(mul2 x y)`. -/
theorem mul2_neg (x y : R) : mul2 (m := m) (n := n) x (-y) = -(mul2 (m := m) (n := n) x y) := by
  rw [mul2_comm, neg_mul2, mul2_comm]

end Mul2

/-! ### Section 2: Canonical `CommKrasnerHyperring` Bridge (`BinarySlice`) -/

/-- Type wrapper equipping a commutative unital Krasner `(m, n)`-hyperring `R` with its canonical
binary `CommKrasnerHyperring` structure `(add2, 0, -, mul2, 1)`. -/
@[ext] structure BinarySlice (R : Type*) (m n : ℕ) where
  /-- Underlying element of `R`. -/
  val : R

namespace BinarySlice
variable {R : Type*} {m n : ℕ}

/-- Definitional projection lemma for `BinarySlice.mk`. -/
@[simp] lemma val_mk (x : R) : (BinarySlice.mk (m := m) (n := n) x).val = x := by rfl

/-- Eta rule for `BinarySlice`. -/
@[simp] lemma mk_val (x : BinarySlice R m n) : BinarySlice.mk x.val = x := by rfl

/-- Underlying equivalence `R ≃ BinarySlice R m n`. -/
def equiv : R ≃ BinarySlice R m n where
  toFun := BinarySlice.mk
  invFun := BinarySlice.val
  left_inv _ := rfl
  right_inv _ := rfl

@[simp] lemma equiv_apply (x : R) : equiv (m := m) (n := n) x = ⟨x⟩ := by rfl

@[simp] lemma equiv_symm_apply (x : BinarySlice R m n) : equiv.symm x = x.val := by rfl

section Instance
variable [CommKrasnerNAryHyperring R m n]

/-- Binary hyperaddition on `BinarySlice R m n` induced by `add2`. -/
instance instHyperAdd : HyperAdd (BinarySlice R m n) where
  hadd x y := BinarySlice.mk '' add2 (m := m) x.val y.val

/-- Zero element of `BinarySlice R m n`. -/
instance instZero : Zero (BinarySlice R m n) where
  zero := ⟨0⟩

/-- Unary negation on `BinarySlice R m n`. -/
instance instNeg : Neg (BinarySlice R m n) where
  neg x := ⟨-x.val⟩

/-- Multiplicative identity of `BinarySlice R m n`. -/
instance instOne : One (BinarySlice R m n) where
  one := ⟨1⟩

/-- Binary multiplication on `BinarySlice R m n` induced by `mul2`. -/
instance instMul : Mul (BinarySlice R m n) where
  mul x y := ⟨mul2 (m := m) (n := n) x.val y.val⟩

@[simp] lemma val_zero : (0 : BinarySlice R m n).val = 0 := by rfl

@[simp] lemma val_one : (1 : BinarySlice R m n).val = 1 := by rfl

@[simp] lemma val_neg (x : BinarySlice R m n) : (-x).val = -x.val := by rfl

@[simp] lemma val_mul (x y : BinarySlice R m n) :
    (x * y).val = mul2 (m := m) (n := n) x.val y.val := by rfl

@[simp] lemma mem_hadd_iff {x y z : BinarySlice R m n} :
    z ∈ HyperAdd.hadd x y ↔ z.val ∈ add2 (m := m) x.val y.val := by
  change z ∈ BinarySlice.mk '' add2 (m := m) x.val y.val ↔ _
  exact ⟨fun ⟨w, hw, hwz⟩ ↦ hwz ▸ hw, fun hz ↦ ⟨z.val, hz, rfl⟩⟩

/-- Every commutative unital Krasner `(m, n)`-hyperring induces a canonical binary
`CommKrasnerHyperring` on `BinarySlice R m n`. -/
instance instCommKrasnerHyperring : CommKrasnerHyperring (BinarySlice R m n) where
  hadd_nonempty x y := (add2_nonempty (m := m) x.val y.val).image BinarySlice.mk
  hadd_assoc a b c := by
    ext z
    simp only [mem_haddRight_iff, mem_haddLeft_iff, mem_hadd_iff]
    have h := congrArg (z.val ∈ ·) (add2_assoc (m := m) a.val b.val c.val)
    simp only [Set.mem_iUnion, exists_prop] at h
    constructor
    · rintro ⟨w, hw, hzw⟩
      obtain ⟨u, hu, hzu⟩ := (Eq.to_iff h).mp ⟨w.val, hw, hzw⟩
      exact ⟨⟨u⟩, hu, hzu⟩
    · rintro ⟨w, hw, hzw⟩
      obtain ⟨u, hu, hzu⟩ := (Eq.to_iff h).mpr ⟨w.val, hw, hzw⟩
      exact ⟨⟨u⟩, hu, hzu⟩
  zero_hadd x := by ext z; simp [mem_hadd_iff, BinarySlice.ext_iff]
  hadd_zero x := by ext z; simp [mem_hadd_iff, BinarySlice.ext_iff]
  mem_hadd_rev hz := by
    rw [mem_hadd_iff] at hz
    have h := mem_add2_rev (m := m) hz
    exact ⟨mem_hadd_iff.mpr h.1, mem_hadd_iff.mpr h.2⟩
  hadd_comm x y := by ext z; simp [mem_hadd_iff, add2_comm]
  mul_assoc a b c := BinarySlice.ext (mul2_assoc (m := m) (n := n) a.val b.val c.val)
  zero_mul a := BinarySlice.ext (zero_mul2 (m := m) (n := n) a.val)
  mul_zero a := BinarySlice.ext (mul2_zero (m := m) (n := n) a.val)
  one_mul a := BinarySlice.ext (one_mul2 (m := m) (n := n) a.val)
  mul_one a := BinarySlice.ext (mul2_one (m := m) (n := n) a.val)
  mul_comm a b := BinarySlice.ext (mul2_comm (m := m) (n := n) a.val b.val)
  mul_hadd x y z := by
    ext w
    simp only [Set.mem_image, mem_hadd_iff, BinarySlice.val_mul]
    have h := congrArg (w.val ∈ ·) (mul2_add2 (m := m) (n := n) x.val y.val z.val)
    simp only [Set.mem_image] at h
    rw [← h]
    exact ⟨fun ⟨u, hu, huw⟩ ↦ ⟨u.val, hu, congrArg BinarySlice.val huw⟩,
      fun ⟨u, hu, huw⟩ ↦ ⟨⟨u⟩, hu, BinarySlice.ext huw⟩⟩
  hadd_mul x y z := by
    ext w
    simp only [Set.mem_image, mem_hadd_iff, BinarySlice.val_mul]
    have h := congrArg (w.val ∈ ·) (add2_mul2 (m := m) (n := n) x.val y.val z.val)
    simp only [Set.mem_image] at h
    rw [← h]
    exact ⟨fun ⟨u, hu, huw⟩ ↦ ⟨u.val, hu, congrArg BinarySlice.val huw⟩,
      fun ⟨u, hu, huw⟩ ↦ ⟨⟨u⟩, hu, BinarySlice.ext huw⟩⟩

end Instance
end BinarySlice

/-! ### Section 3: Reconstruction of `mulN` and `haddN` from Binary Operations -/

section Reconstruction
variable {R : Type*} {m n : ℕ} [CommKrasnerNAryHyperring R m n]

private lemma mulN_padConst_succ {k : ℕ} (hk0 : 1 ≤ k) (hk : k + 1 ≤ n) (v : Fin (k + 1) → R) :
    HasNAryMul.mulN (NAryTuple.padConst hk 1 v) =
      mul2 (m := m) (n := n)
        (HasNAryMul.mulN (NAryTuple.padConst (Nat.le_of_succ_le hk) 1 (v ∘ Fin.castSucc)))
        (v (Fin.last k)) := by
  obtain ⟨hinner0, houter0, hinnerK, houterK⟩ := padConst_succ_tuples hk0 hk (1 : R) v
  have hinnerK_val :
      HasNAryMul.mulN (NAryTuple.innerSlice (padConstSuccTuple (n := n) 1 v) ⟨k, by omega⟩) =
        v (Fin.last k) := by
    rw [hinnerK]
    exact NAryOp.isScalarId_iff.mp KrasnerNAryHyperring.mulN_one ⟨n - k, by omega⟩ (v (Fin.last k))
  have hassoc := NAryOp.isAssoc_iff.mp
    (KrasnerNAryHyperring.mulN_assoc (R := R) (m := m) (n := n))
    (padConstSuccTuple (n := n) 1 v) ⟨k, by omega⟩ ⟨0, by omega⟩
  rw [hinnerK_val, houterK, hinner0, houter0] at hassoc
  simpa only [mul2_def] using hassoc

/-- For any `k ≤ n`, `mulN` on a right-padded `k`-tuple equals the `Finset.prod` in
`BinarySlice R m n`. -/
theorem mulN_padConst_eq_finset_prod {k : ℕ} (hk : k ≤ n) (v : Fin k → R) :
    HasNAryMul.mulN (NAryTuple.padConst hk 1 v) =
      (∏ i : Fin k, BinarySlice.mk (m := m) (n := n) (v i)).val := by
  have hn := KrasnerNAryHyperring.two_le_mul (R := R) (m := m) (n := n)
  induction k with
  | zero =>
    have hconst : NAryTuple.padConst hk (1 : R) v = fun _ ↦ 1 := by
      funext i; exact NAryTuple.padConst_of_ge hk 1 v (Nat.zero_le _)
    rw [hconst, KrasnerNAryHyperring.mulN_const_one, Fin.prod_univ_zero, BinarySlice.val_one]
  | succ k ih =>
    cases k with
    | zero =>
      have hsingle : NAryTuple.padConst hk (1 : R) v = NAryTuple.single hn (v ⟨0, by omega⟩) 1 := by
        funext i
        by_cases h0 : i.1 = 0
        · rw [show i = ⟨0, by omega⟩ from Fin.ext h0, NAryTuple.single_zero,
            NAryTuple.padConst_of_lt hk 1 v (by simp)]
        · rw [NAryTuple.single_of_ne_zero hn _ _ h0, NAryTuple.padConst_of_ge hk 1 v (by omega)]
      rw [hsingle, KrasnerNAryHyperring.mulN_single_one, Fin.prod_univ_one, BinarySlice.val_mk]
      rfl
    | succ k' =>
      rw [mulN_padConst_succ (m := m) (n := n) (by omega) hk v, Fin.prod_univ_castSucc,
        BinarySlice.val_mul, ih (Nat.le_of_succ_le hk)]
      rfl

/-- Reconstruction of `n`-ary multiplication `mulN` as a `Finset.prod` in `BinarySlice R m n`. -/
theorem mulN_eq_finset_prod (x : Fin n → R) :
    HasNAryMul.mulN x = (∏ i : Fin n, BinarySlice.mk (m := m) (n := n) (x i)).val := by
  have h := mulN_padConst_eq_finset_prod (R := R) (m := m) (n := n) (Nat.le_refl n) x
  simpa only [NAryTuple.padConst_refl] using h

/-- Iterated `n`-ary multiplication on a constant tuple `(x, …, x)` equals the binary power
`x ^ (l * (n - 1) + 1)` in `BinarySlice R m n`. -/
theorem mulN_iter_const (l : ℕ) (x : R) :
    NAryOp.iter (HasNAryMul.mulN (R := R) (n := n)) l (NAryTuple.const (l * (n - 1) + 1) x) =
      ((BinarySlice.mk (m := m) (n := n) x) ^ (l * (n - 1) + 1)).val := by
  have hn := KrasnerNAryHyperring.two_le_mul (R := R) (m := m) (n := n)
  induction l with
  | zero => simp
  | succ l ih =>
    rw [NAryOp.iter_succ, mulN_eq_finset_prod (R := R) (m := m) (n := n)]
    have hconst_eq : (fun j : Fin (l * (n - 1) + 1) ↦ NAryTuple.const ((l + 1) * (n - 1) + 1) x
        ⟨j.1, by
          have hle : l * (n - 1) ≤ (l + 1) * (n - 1) :=
            Nat.mul_le_mul_right (n - 1) (Nat.le_succ l)
          omega⟩) = NAryTuple.const (l * (n - 1) + 1) x := by
      funext j; simp
    have h0 : (⟨0, by omega⟩ : Fin n) ∈ Finset.univ := Finset.mem_univ _
    have hprod :
        (∏ k : Fin n, BinarySlice.mk (m := m) (n := n)
          (if k.1 = 0 then
            NAryOp.iter (HasNAryMul.mulN (R := R) (n := n)) l (NAryTuple.const (l * (n - 1) + 1) x)
          else NAryTuple.const ((l + 1) * (n - 1) + 1) x ⟨l * (n - 1) + k.1, by
            have hmul : (l + 1) * (n - 1) = l * (n - 1) + (n - 1) := Nat.succ_mul l (n - 1)
            have hkn : k.1 ≤ n - 1 := Nat.le_pred_of_lt k.isLt
            omega⟩)) =
          BinarySlice.mk (m := m) (n := n)
            (NAryOp.iter (HasNAryMul.mulN (R := R) (n := n)) l
              (NAryTuple.const (l * (n - 1) + 1) x)) *
            (BinarySlice.mk (m := m) (n := n) x) ^ (n - 1) := by
      rw [← Finset.mul_prod_erase Finset.univ _ h0]
      simp only [↓reduceIte]
      congr 1
      have hrest : ∀ k ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin n),
          BinarySlice.mk (m := m) (n := n)
            (if k.1 = 0 then
              NAryOp.iter (HasNAryMul.mulN (R := R) (n := n)) l
                (NAryTuple.const (l * (n - 1) + 1) x)
            else NAryTuple.const ((l + 1) * (n - 1) + 1) x ⟨l * (n - 1) + k.1, by
              have hmul : (l + 1) * (n - 1) = l * (n - 1) + (n - 1) := Nat.succ_mul l (n - 1)
              have hkn : k.1 ≤ n - 1 := Nat.le_pred_of_lt k.isLt
              omega⟩) = BinarySlice.mk (m := m) (n := n) x := fun k hk ↦ by
        have hne : k.1 ≠ 0 := fun h0' ↦ (Finset.mem_erase.mp hk).1 (Fin.ext h0')
        simp [hne]
      rw [Finset.prod_congr rfl hrest, Finset.prod_const, Finset.card_erase_of_mem h0,
        Finset.card_univ, Fintype.card_fin]
    rw [hconst_eq, hprod, ih]
    have hexp : l * (n - 1) + 1 + (n - 1) = (l + 1) * (n - 1) + 1 := by
      rw [Nat.succ_mul]; omega
    rw [BinarySlice.mk_val, ← pow_add, hexp]

private lemma haddList_append_singleton {H : Type*} [AddCanonicalHypergroup H]
    (l : List H) (y : H) :
    haddList (l ++ [y]) = haddRight (haddList l) y := by
  induction l with
  | nil => simp [haddList_singleton]
  | cons a xs ih =>
    rw [List.cons_append, Polygroup.haddList_cons, Polygroup.haddList_cons, ih,
      ← haddSet_singleton_left, ← haddSet_singleton_right, ← haddSet_singleton_left,
      ← haddSet_singleton_right, AddMartyHypergroup.haddSet_assoc]

private lemma haddN_padConst_succ {k : ℕ} (hk0 : 1 ≤ k) (hk : k + 1 ≤ m) (v : Fin (k + 1) → R) :
    HasNAryHyperAdd.haddN (NAryTuple.padConst hk 0 v) =
      ⋃ w ∈ HasNAryHyperAdd.haddN (NAryTuple.padConst (Nat.le_of_succ_le hk) 0 (v ∘ Fin.castSucc)),
        add2 (m := m) w (v (Fin.last k)) := by
  obtain ⟨hinner0, houter0, hinnerK, houterK⟩ := padConst_succ_tuples hk0 hk (0 : R) v
  have hinnerK_val :
      HasNAryHyperAdd.haddN (NAryTuple.innerSlice (padConstSuccTuple (n := m) 0 v) ⟨k, by omega⟩) =
        {v (Fin.last k)} := by
    rw [hinnerK]
    exact NAryHyperop.isScalarId_iff.mp (CanonicalNAryHypergroup.haddN_zero_slot (H := R) (m := m))
      ⟨m - k, by omega⟩ (v (Fin.last k))
  have hassoc := NAryHyperop.isAssoc_iff.mp
    (CanonicalNAryHypergroup.haddN_assoc (H := R) (m := m))
    (padConstSuccTuple (n := m) 0 v) ⟨k, by omega⟩ ⟨0, by omega⟩
  rw [NAryHyperop.assocEval_def, NAryHyperop.assocEval_def, hinnerK_val] at hassoc
  simp only [Set.mem_singleton_iff, Set.iUnion_iUnion_eq_left, houterK, hinner0, houter0,
    ← add2_def] at hassoc
  exact hassoc

/-- For any `k ≤ m`, `haddN` on a right-padded `k`-tuple equals the `haddList` hypersum in
`BinarySlice R m n`. -/
theorem haddN_padConst_eq_haddList {k : ℕ} (hk : k ≤ m) (v : Fin k → R) :
    HasNAryHyperAdd.haddN (NAryTuple.padConst hk 0 v) =
      BinarySlice.val '' haddList (List.ofFn (fun i : Fin k ↦
        BinarySlice.mk (m := m) (n := n) (v i))) := by
  have hm := CanonicalNAryHypergroup.two_le (H := R) (m := m)
  induction k with
  | zero =>
    have hconst : NAryTuple.padConst hk (0 : R) v = fun _ ↦ 0 := by
      funext i; exact NAryTuple.padConst_of_ge hk 0 v (Nat.zero_le _)
    rw [hconst, NAryHyperop.IsScalarId.const (by omega)
      (CanonicalNAryHypergroup.haddN_zero_slot (H := R) (m := m))]
    simp
  | succ k ih =>
    cases k with
    | zero =>
      have hsingle : NAryTuple.padConst hk (0 : R) v = NAryTuple.single hm (v ⟨0, by omega⟩) 0 := by
        funext i
        by_cases h0 : i.1 = 0
        · rw [show i = ⟨0, by omega⟩ from Fin.ext h0, NAryTuple.single_zero,
            NAryTuple.padConst_of_lt hk 0 v (by simp)]
        · rw [NAryTuple.single_of_ne_zero hm _ _ h0, NAryTuple.padConst_of_ge hk 0 v (by omega)]
      rw [hsingle, CanonicalNAryHypergroup.haddN_zero]
      simp
    | succ k' =>
      have hlist : List.ofFn (fun i : Fin (k' + 2) ↦ BinarySlice.mk (m := m) (n := n) (v i)) =
          List.ofFn (fun i : Fin (k' + 1) ↦ BinarySlice.mk (m := m) (n := n) ((v ∘ Fin.castSucc) i))
            ++ [BinarySlice.mk (m := m) (n := n) (v (Fin.last (k' + 1)))] := by
        rw [List.ofFn_succ', List.concat_eq_append]; rfl
      rw [haddN_padConst_succ (R := R) (m := m) (by omega) hk v, ih (Nat.le_of_succ_le hk),
        hlist, haddList_append_singleton]
      ext z
      simp only [Set.mem_iUnion, Set.mem_image, exists_prop, mem_haddRight_iff]
      constructor
      · rintro ⟨w, ⟨a, ha, rfl⟩, hzw⟩
        exact ⟨⟨z⟩, ⟨a, ha, BinarySlice.mem_hadd_iff.mpr hzw⟩, rfl⟩
      · rintro ⟨z', ⟨a, ha, hza⟩, rfl⟩
        exact ⟨a.val, ⟨a, ha, rfl⟩, BinarySlice.mem_hadd_iff.mp hza⟩

/-- Reconstruction of `m`-ary hyperaddition `haddN` as a finite hypersum `haddList` in
`BinarySlice R m n`. -/
theorem haddN_eq_haddList (x : Fin m → R) :
    HasNAryHyperAdd.haddN x =
      BinarySlice.val '' haddList (List.ofFn (fun i : Fin m ↦
        BinarySlice.mk (m := m) (n := n) (x i))) := by
  have h := haddN_padConst_eq_haddList (R := R) (m := m) (n := n) (Nat.le_refl m) x
  simpa only [NAryTuple.padConst_refl] using h

end Reconstruction

end NAryHyperstructure

end
