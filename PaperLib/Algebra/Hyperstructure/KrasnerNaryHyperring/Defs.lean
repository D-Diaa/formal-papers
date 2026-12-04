module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Set.Defs

import Mathlib.Data.List.OfFn

/-!
# Canonical $m$-ary Hypergroups and Commutative Krasner $(m,n)$-Hyperrings

This module develops the foundational hierarchy for $m$-ary canonical hypergroups and commutative
Krasner $(m,n)$-hyperrings with scalar identity ($m, n \ge 2$), generalizing binary canonical
hypergroups and Krasner hyperrings in `PaperLib.Algebra.Hyperstructure`:

1. **Set-valued $m$-ary hyperoperations**: `HyperAddN`, `HyperMulN`, setwise lifting
   `haddNSet`, single-slot insertion `haddNAt` / `mulNAt`, and iterated $(l(n-1)+1)$-ary
   multiplication `mulNIter` ($g_{(l)}$).
2. **Core algebraic typeclasses**: `CanonicalNaryHypergroup m H` and
   `CommKrasnerNaryHyperring m n H`, together with inverse uniqueness, involutive negation,
   reversibility, setwise distributivity, and induced binary monoid reduction `mul₂`.
3. **Binary monoid calculus**: associativity, commutativity, identity, zero absorption, sign laws
   `neg_mul₂` / `mul₂_neg`, finite list products `listProd₂`, exact decompositions
   `mulN_eq_listProd` and `mulNIter_eq_listProd`, and binary powers `mul₂Pow`.

## Main declarations

- `HyperAddN`, `HyperMulN`, `NaryHyperop.haddNSet`, `NaryHyperop.mulNSet`,
  `NaryHyperop.haddNAt`, `NaryHyperop.mulNAt`, `NaryHyperop.mulNIter`: $m$-ary hyperaddition,
  $n$-ary multiplication, setwise liftings, slot insertions, and iterated products.
- `CanonicalNaryHypergroup`, `CommKrasnerNaryHyperring`: typeclasses for canonical $m$-ary
  hypergroups and unital commutative Krasner $(m,n)$-hyperrings ($m, n \ge 2$).
- `CommKrasnerNaryHyperring.mul₂`, `CommKrasnerNaryHyperring.mul₂Pow`,
  `CommKrasnerNaryHyperring.mulN_eq_listProd`, `CommKrasnerNaryHyperring.mulNIter_eq_listProd`:
  binary commutative-monoid-with-zero reduction and exact product decomposition.

## References

- S. Mirvakili and B. Davvaz, *Relations on Krasner $(m, n)$-hyperrings*, European J. Combin.
  **31** (2010), no. 3, 790–802, `doi:10.1016/j.ejc.2009.07.006`.
- B. Davvaz, *Polygroup Theory and Related Systems*, World Scientific, 2012,
  `doi:10.1142/8593`.
- P. Corsini and V. Leoreanu, *Applications of Hyperstructure Theory*, Springer, 2003,
  `doi:10.1007/978-1-4757-3714-1`.
- M. Krasner, *A class of hyperrings and hyperfields*, Int. J. Math. Math. Sci. **6** (1983),
  no. 2, 307–311, `doi:10.1155/s0161171283000265`.
-/

public section

namespace PaperLib.KrasnerNaryHyperring

/-! ### Section 1: $m$-ary Hyperoperations and $n$-ary Multiplication Liftings -/

/-- Typeclass equipping `H` with a set-valued $m$-ary hyperaddition `(Fin m → H) → Set H`. -/
class HyperAddN (m : outParam ℕ) (H : Type*) where
  /-- The $m$-ary hyperaddition mapping `x : Fin m → H` to a subset of `H`. -/
  haddN : (Fin m → H) → Set H

/-- Typeclass equipping `H` with a single-valued $n$-ary multiplication `(Fin n → H) → H`. -/
class HyperMulN (n : outParam ℕ) (H : Type*) where
  /-- The $n$-ary multiplication mapping `x : Fin n → H` to an element of `H`. -/
  mulN : (Fin n → H) → H

namespace NaryHyperop

section Helpers
variable {H : Type*}

/-- Inner contiguous `k`-slice starting at index `i : Fin k` inside `Fin (k + k - 1) → H`. -/
@[expose]
def innerSlice {k : ℕ} (_hk : 2 ≤ k) (i : Fin k) (y : Fin (k + k - 1) → H) : Fin k → H :=
  fun t ↦ y ⟨i.1 + t.1, by omega⟩

/-- Evaluation of `innerSlice` at an index `t : Fin k`. -/
@[simp] lemma innerSlice_apply {k : ℕ} (hk : 2 ≤ k) (i : Fin k) (y : Fin (k + k - 1) → H)
    (t : Fin k) : innerSlice hk i y t = y ⟨i.1 + t.1, by omega⟩ := rfl

/-- Outer `k`-tuple placing `z` at slot `i : Fin k` and splicing remaining entries of `y`. -/
@[expose]
def outerSlice {k : ℕ} (_hk : 2 ≤ k) (i : Fin k) (y : Fin (k + k - 1) → H) (z : H) :
    Fin k → H :=
  fun s ↦
    if _ : s.1 < i.1 then y ⟨s.1, by omega⟩
    else if _ : s.1 = i.1 then z
    else y ⟨s.1 + k - 1, by omega⟩

/-- Evaluation of `outerSlice` at an index `s : Fin k`. -/
lemma outerSlice_apply {k : ℕ} (hk : 2 ≤ k) (i : Fin k) (y : Fin (k + k - 1) → H) (z : H)
    (s : Fin k) :
    outerSlice hk i y z s =
      if _ : s.1 < i.1 then y ⟨s.1, by omega⟩
      else if _ : s.1 = i.1 then z
      else y ⟨s.1 + k - 1, by omega⟩ := rfl

/-- Tuple placing `a` in the first `t` slots and `b` in remaining slots. -/
@[expose] def repPrefix {k : ℕ} (t : ℕ) (a b : H) : Fin k → H :=
  fun i ↦ if i.1 < t then a else b

/-- Evaluation of `repPrefix` at an index `i : Fin k`. -/
@[simp] lemma repPrefix_apply {k : ℕ} (t : ℕ) (a b : H) (i : Fin k) :
    repPrefix t a b i = if i.1 < t then a else b := rfl

/-- Tuple equal to `a` at slot `0`, `b` at slot `1`, and `c` elsewhere. -/
@[expose] def pairTuple {k : ℕ} (a b c : H) : Fin k → H :=
  fun i ↦ if i.1 = 0 then a else if i.1 = 1 then b else c

/-- Evaluation of `pairTuple` at an index `i : Fin k`. -/
@[simp] lemma pairTuple_apply {k : ℕ} (a b c : H) (i : Fin k) :
    pairTuple a b c i = if i.1 = 0 then a else if i.1 = 1 then b else c := rfl

/-- Setwise lifting of an $m$-ary hyperaddition to an $m$-tuple of subsets of `H`. -/
@[expose] def haddNSet {m : ℕ} [HyperAddN m H] (S : Fin m → Set H) : Set H :=
  {z : H | ∃ x : Fin m → H, (∀ i : Fin m, x i ∈ S i) ∧ z ∈ HyperAddN.haddN x}

/-- Definitional unfolding of `NaryHyperop.haddNSet`. -/
lemma haddNSet_def {m : ℕ} [HyperAddN m H] (S : Fin m → Set H) :
    haddNSet S =
      {z : H | ∃ x : Fin m → H, (∀ i : Fin m, x i ∈ S i) ∧ z ∈ HyperAddN.haddN x} := rfl

/-- Membership characterization for `NaryHyperop.haddNSet`. -/
@[grind =] lemma mem_haddNSet_iff {m : ℕ} [HyperAddN m H] {S : Fin m → Set H} {z : H} :
    z ∈ haddNSet S ↔ ∃ x : Fin m → H, (∀ i : Fin m, x i ∈ S i) ∧ z ∈ HyperAddN.haddN x :=
  Iff.rfl

/-- Nested $m$-ary hyperaddition at slot `i : Fin m` on a `(2m - 1)`-tuple `y`. -/
@[expose]
def haddNAt {m : ℕ} [HyperAddN m H] (hm : 2 ≤ m) (i : Fin m) (y : Fin (m + m - 1) → H) :
    Set H :=
  ⋃ z ∈ HyperAddN.haddN (innerSlice hm i y), HyperAddN.haddN (outerSlice hm i y z)

/-- Definitional unfolding of `NaryHyperop.haddNAt`. -/
lemma haddNAt_def {m : ℕ} [HyperAddN m H] (hm : 2 ≤ m) (i : Fin m)
    (y : Fin (m + m - 1) → H) :
    haddNAt hm i y =
      ⋃ z ∈ HyperAddN.haddN (innerSlice hm i y), HyperAddN.haddN (outerSlice hm i y z) := rfl

/-- Membership characterization for `NaryHyperop.haddNAt`. -/
@[grind =] lemma mem_haddNAt_iff {m : ℕ} [HyperAddN m H] {hm : 2 ≤ m} {i : Fin m}
    {y : Fin (m + m - 1) → H} {w : H} :
    w ∈ haddNAt hm i y ↔
      ∃ z ∈ HyperAddN.haddN (innerSlice hm i y), w ∈ HyperAddN.haddN (outerSlice hm i y z) := by
  simp [haddNAt_def]

/-- Nested $n$-ary multiplication at slot `i : Fin n` on a `(2n - 1)`-tuple `y`. -/
@[expose]
def mulNAt {n : ℕ} [HyperMulN n H] (hn : 2 ≤ n) (i : Fin n) (y : Fin (n + n - 1) → H) : H :=
  HyperMulN.mulN (outerSlice hn i y (HyperMulN.mulN (innerSlice hn i y)))

/-- Definitional unfolding of `NaryHyperop.mulNAt`. -/
lemma mulNAt_def {n : ℕ} [HyperMulN n H] (hn : 2 ≤ n) (i : Fin n)
    (y : Fin (n + n - 1) → H) :
    mulNAt hn i y =
      HyperMulN.mulN (outerSlice hn i y (HyperMulN.mulN (innerSlice hn i y))) := rfl

/-- Iterated `(l * (n - 1) + 1)`-ary multiplication $g_{(l)}$ induced by `HyperMulN n H`. -/
@[expose]
def mulNIter {n : ℕ} [HyperMulN n H] : (l : ℕ) → (Fin (l * (n - 1) + 1) → H) → H
  | 0, x => x ⟨0, by simp⟩
  | l + 1, x =>
    let head := mulNIter l (fun i ↦ x ⟨i.1,
      Nat.lt_of_lt_of_le i.isLt
        (Nat.add_le_add_right (Nat.mul_le_mul_right (n - 1) (Nat.le_succ l)) 1)⟩)
    HyperMulN.mulN (fun j : Fin n ↦
      if _ : j.1 = 0 then head else x ⟨l * (n - 1) + j.1, Nat.lt_succ_of_le (by
        have hmul : (l + 1) * (n - 1) = l * (n - 1) + (n - 1) := Nat.succ_mul l (n - 1)
        have hj : j.1 ≤ n - 1 := Nat.le_pred_of_lt j.isLt
        omega)⟩)

/-- Base case `l = 0` of `mulNIter`: evaluates at index `0`. -/
@[simp, grind =] lemma mulNIter_zero {n : ℕ} [HyperMulN n H] (x : Fin (0 * (n - 1) + 1) → H) :
    mulNIter 0 x = x ⟨0, by simp⟩ := rfl

/-- Recursive step of `mulNIter` at `l + 1`. -/
lemma mulNIter_succ {n : ℕ} [HyperMulN n H] (l : ℕ) (x : Fin ((l + 1) * (n - 1) + 1) → H) :
    mulNIter (l + 1) x = HyperMulN.mulN (fun j : Fin n ↦
      if _ : j.1 = 0 then mulNIter l (fun i ↦ x ⟨i.1,
        Nat.lt_of_lt_of_le i.isLt
          (Nat.add_le_add_right (Nat.mul_le_mul_right (n - 1) (Nat.le_succ l)) 1)⟩)
      else x ⟨l * (n - 1) + j.1, Nat.lt_succ_of_le (by
        have hmul : (l + 1) * (n - 1) = l * (n - 1) + (n - 1) := Nat.succ_mul l (n - 1)
        have hj : j.1 ≤ n - 1 := Nat.le_pred_of_lt j.isLt
        omega)⟩) := rfl

/-- Setwise image of an $n$-tuple of sets under `HyperMulN.mulN`. -/
@[expose] def mulNSet {n : ℕ} [HyperMulN n H] (S : Fin n → Set H) : Set H :=
  {z : H | ∃ x : Fin n → H, (∀ i : Fin n, x i ∈ S i) ∧ HyperMulN.mulN x = z}

/-- Definitional unfolding of `NaryHyperop.mulNSet`. -/
lemma mulNSet_def {n : ℕ} [HyperMulN n H] (S : Fin n → Set H) :
    mulNSet S =
      {z : H | ∃ x : Fin n → H, (∀ i : Fin n, x i ∈ S i) ∧ HyperMulN.mulN x = z} := rfl

/-- Membership characterization for `NaryHyperop.mulNSet`. -/
@[grind =] lemma mem_mulNSet_iff {n : ℕ} [HyperMulN n H] {S : Fin n → Set H} {z : H} :
    z ∈ mulNSet S ↔ ∃ x : Fin n → H, (∀ i : Fin n, x i ∈ S i) ∧ HyperMulN.mulN x = z :=
  Iff.rfl

end Helpers
end NaryHyperop

open NaryHyperop

/-! ### Section 2: Canonical $m$-ary Hypergroups and Commutative Krasner $(m,n)$-Hyperrings -/

/-- A canonical $m$-ary hypergroup ($m \ge 2$): an $m$-ary hyperaddition with scalar zero `0` and
unique involutive inverse `-`, satisfying nonemptiness, $m$-ary associativity, full permutation
symmetry, scalar-zero identity, reversibility, and inverse uniqueness. -/
class CanonicalNaryHypergroup (m : outParam ℕ) (H : Type*) [Zero H] [Neg H] extends
    HyperAddN m H where
  /-- Arity lower bound $m \ge 2$. -/
  two_le : 2 ≤ m
  /-- Every $m$-ary hypersum is nonempty. -/
  haddN_nonempty : ∀ x : Fin m → H, (haddN x).Nonempty
  /-- $m$-ary associativity across all slot decompositions of `(2m - 1)`-tuples. -/
  haddN_assoc : ∀ (i j : Fin m) (y : Fin (m + m - 1) → H),
    haddNAt two_le i y = haddNAt two_le j y
  /-- Full $S_m$-commutativity of $m$-ary hyperaddition. -/
  haddN_comm : ∀ (σ : Equiv.Perm (Fin m)) (x : Fin m → H), haddN (x ∘ σ) = haddN x
  /-- Scalar zero identity: $f(a, 0^{(m-1)}) = \{a\}$. -/
  haddN_zero : ∀ a : H, haddN (repPrefix 1 a (0 : H)) = {a}
  /-- Self-inverse of `0`: $-0 = 0$. -/
  neg_zero' : -(0 : H) = 0
  /-- Existence of additive inverse: $0 \in f(a, -a, 0^{(m-2)})$. -/
  zero_mem_haddN_neg : ∀ a : H, (0 : H) ∈ haddN (pairTuple a (-a) (0 : H))
  /-- Uniqueness of additive inverse: $0 \in f(a, b, 0^{(m-2)}) \implies b = -a$. -/
  eq_neg_of_zero_mem_haddN :
    ∀ {a b : H}, (0 : H) ∈ haddN (pairTuple a b (0 : H)) → b = -a
  /-- $m$-ary reversibility: if $a \in f(x_1, \dots, x_m)$, then each $x_i$ lies in
  $f(a, -x_0, \dots, \widehat{-x_i}, \dots, -x_{m-1})$. -/
  mem_haddN_rev : ∀ {a : H} {x : Fin m → H},
    a ∈ haddN x → ∀ i : Fin m, x i ∈ haddN (Function.update (fun j ↦ -x j) i a)

namespace CanonicalNaryHypergroup
variable {m : ℕ} {H : Type*} [Zero H] [Neg H] [CanonicalNaryHypergroup m H]

include m in
/-- Negation of `0` equals `0` in a canonical $m$-ary hypergroup. -/
@[simp, grind =] theorem neg_zero : -(0 : H) = 0 := CanonicalNaryHypergroup.neg_zero' (m := m)

include m in
/-- Negation is involutive in a canonical $m$-ary hypergroup: `-(-a) = a`. -/
@[simp, grind =] theorem neg_neg (a : H) : -(-a) = a := by
  have hm := two_le (m := m) (H := H)
  let i₀ : Fin m := ⟨0, by omega⟩
  let i₁ : Fin m := ⟨1, by omega⟩
  have h0 : (0 : H) ∈ HyperAddN.haddN (pairTuple a (-a) (0 : H)) := zero_mem_haddN_neg a
  let σ : Equiv.Perm (Fin m) := Equiv.swap i₀ i₁
  have hcomm := haddN_comm σ (pairTuple a (-a) (0 : H))
  have heq : pairTuple a (-a) (0 : H) ∘ σ = pairTuple (-a) a (0 : H) := by
    ext i
    simp only [Function.comp_apply, pairTuple, σ]
    by_cases hi0 : i = i₀
    · subst hi0; simp [Equiv.swap_apply_left, i₀, i₁]
    · by_cases hi1 : i = i₁
      · subst hi1; simp [Equiv.swap_apply_right, i₀, i₁]
      · have hne0 : i.1 ≠ 0 := fun h ↦ hi0 (Fin.ext h)
        have hne1 : i.1 ≠ 1 := fun h ↦ hi1 (Fin.ext h)
        rw [Equiv.swap_apply_of_ne_of_ne hi0 hi1]
        simp [hne0, hne1]
  rw [heq] at hcomm
  rw [← hcomm] at h0
  exact (eq_neg_of_zero_mem_haddN h0).symm

/-- Unique additive inverse characterization: $0 \in f(a, b, 0^{(m-2)}) \iff b = -a$. -/
@[simp, grind =] theorem zero_mem_pairTuple_iff {a b : H} :
    (0 : H) ∈ HyperAddN.haddN (pairTuple a b (0 : H)) ↔ b = -a :=
  ⟨eq_neg_of_zero_mem_haddN, fun hb ↦ hb ▸ zero_mem_haddN_neg a⟩

/-- Placing `a` at slot `i` and `0` elsewhere evaluates `haddN` to `{a}`. -/
theorem haddN_update_zero (i : Fin m) (a : H) :
    HyperAddN.haddN (Function.update (fun _ : Fin m ↦ (0 : H)) i a) = {a} := by
  have hm := two_le (m := m) (H := H)
  let i₀ : Fin m := ⟨0, by omega⟩
  let σ : Equiv.Perm (Fin m) := Equiv.swap i₀ i
  have hcomp : repPrefix 1 a (0 : H) ∘ σ = Function.update (fun _ : Fin m ↦ (0 : H)) i a := by
    ext j
    simp only [Function.comp_apply, repPrefix, Function.update, σ]
    by_cases hj : j = i
    · subst hj; simp [Equiv.swap_apply_right, i₀]
    · simp only [hj, dite_false]
      by_cases hj0 : j = i₀
      · subst hj0
        rw [Equiv.swap_apply_left]
        have hi0 : i.1 ≠ 0 := fun h ↦ hj (Fin.ext h.symm)
        simp [hi0]
      · rw [Equiv.swap_apply_of_ne_of_ne hj0 hj]
        have hj0' : j.1 ≠ 0 := fun h ↦ hj0 (Fin.ext h)
        simp [Nat.lt_one_iff, hj0']
  rw [← hcomp, haddN_comm, haddN_zero]

/-- An $m$-tuple equal to `a` at `i` and `0` elsewhere has `haddN` equal to `{a}`. -/
theorem mem_haddN_single_iff {i : Fin m} {a z : H} :
    z ∈ HyperAddN.haddN (Function.update (fun _ : Fin m ↦ (0 : H)) i a) ↔ z = a := by
  rw [haddN_update_zero, Set.mem_singleton_iff]

/-- Setwise negation maps `haddN x` into `haddN (-x)`. -/
theorem neg_mem_haddN {x : Fin m → H} {w : H} (hw : w ∈ HyperAddN.haddN x) :
    -w ∈ HyperAddN.haddN (fun i ↦ -x i) := by
  have hm := two_le (m := m) (H := H)
  let i₀ : Fin m := ⟨0, by omega⟩
  let i₁ : Fin m := ⟨1, by omega⟩
  have h01 : i₀ ≠ i₁ := by simp [i₀, i₁, Fin.ext_iff]
  have h₁ : x i₀ ∈ HyperAddN.haddN (Function.update (fun j ↦ -x j) i₀ w) :=
    mem_haddN_rev hw i₀
  have h₂ : Function.update (fun j ↦ -x j) i₀ w i₁ ∈
      HyperAddN.haddN (Function.update (fun j ↦ -(Function.update (fun k ↦ -x k) i₀ w j))
        i₁ (x i₀)) :=
    mem_haddN_rev h₁ i₁
  have h₃ : Function.update (fun j ↦ -(Function.update (fun k ↦ -x k) i₀ w j)) i₁ (x i₀) i₀ ∈
      HyperAddN.haddN (Function.update
        (fun j ↦ -(Function.update (fun l ↦ -(Function.update (fun k ↦ -x k) i₀ w l))
          i₁ (x i₀) j)) i₀ (Function.update (fun j ↦ -x j) i₀ w i₁)) :=
    mem_haddN_rev h₂ i₀
  have hlhs : Function.update (fun j ↦ -(Function.update (fun k ↦ -x k) i₀ w j))
      i₁ (x i₀) i₀ = -w := by
    simp [h01]
  have hrhs : (Function.update
        (fun j ↦ -(Function.update (fun l ↦ -(Function.update (fun k ↦ -x k) i₀ w l))
          i₁ (x i₀) j)) i₀ (Function.update (fun j ↦ -x j) i₀ w i₁)) ∘ Equiv.swap i₀ i₁ =
      fun j ↦ -x j := by
    ext j
    simp only [Function.comp_apply, Function.update]
    by_cases hj0 : j = i₀
    · subst hj0; simp [Equiv.swap_apply_left, h01.symm]
    · by_cases hj1 : j = i₁
      · subst hj1; simp [Equiv.swap_apply_right, h01.symm]
      · rw [Equiv.swap_apply_of_ne_of_ne hj0 hj1]
        simp [hj0, hj1, neg_neg]
  rw [hlhs] at h₃
  rwa [← hrhs, haddN_comm]

/-- Setwise negation distributes over $m$-ary hyperaddition: `-(f x) = f (-x)`. -/
@[simp, grind =] theorem image_neg_haddN (x : Fin m → H) :
    (- ·) '' HyperAddN.haddN x = HyperAddN.haddN (fun i ↦ -x i) := by
  ext w; simp only [Set.mem_image]
  refine ⟨fun ⟨z, hz, hzw⟩ ↦ hzw ▸ neg_mem_haddN hz, fun hw ↦ ?_⟩
  refine ⟨-w, ?_, neg_neg w⟩
  have hneg := neg_mem_haddN hw
  simpa only [neg_neg] using hneg

end CanonicalNaryHypergroup

/-- A commutative Krasner $(m,n)$-hyperring ($m, n \ge 2$) with multiplicative scalar identity
`1`: a canonical $m$-ary hypergroup `(H, haddN, 0, -)` equipped with an associative, commutative
$n$-ary multiplication `mulN` absorbing `0`, distributing over `haddN`, and having `1` as scalar
identity (`mulN (a, 1, ..., 1) = a`). -/
class CommKrasnerNaryHyperring (m n : outParam ℕ) (H : Type*) [Zero H] [Neg H] [One H]
    extends CanonicalNaryHypergroup m H, HyperMulN n H where
  /-- Arity lower bound $n \ge 2$. -/
  two_le_n : 2 ≤ n
  /-- $n$-ary associativity across all slot decompositions of `(2n - 1)`-tuples. -/
  mulN_assoc : ∀ (i j : Fin n) (y : Fin (n + n - 1) → H),
    mulNAt two_le_n i y = mulNAt two_le_n j y
  /-- Full $S_n$-commutativity of $n$-ary multiplication. -/
  mulN_comm : ∀ (σ : Equiv.Perm (Fin n)) (x : Fin n → H), mulN (x ∘ σ) = mulN x
  /-- Distributivity of `mulN` in slot `i` over `haddN`. -/
  mulN_haddN : ∀ (i : Fin n) (a : Fin n → H) (x : Fin m → H),
    (fun u ↦ mulN (Function.update a i u)) '' haddN x =
      haddN (fun k ↦ mulN (Function.update a i (x k)))
  /-- Zero absorption of `mulN` in every slot. -/
  mulN_zero : ∀ (i : Fin n) (a : Fin n → H), a i = 0 → mulN a = 0
  /-- Scalar multiplicative identity: $g(a, 1^{(n-1)}) = a$. -/
  mulN_one : ∀ a : H, mulN (repPrefix 1 a (1 : H)) = a

namespace CommKrasnerNaryHyperring
variable {m n : ℕ} {H : Type*} [Zero H] [Neg H] [One H] [CommKrasnerNaryHyperring m n H]

/-- Induced binary multiplication `mul₂ a b = g(a, b, 1^{(n-2)})`. -/
@[expose] def mul₂ (a b : H) : H := HyperMulN.mulN (pairTuple (k := n) a b (1 : H))

/-- Definitional unfolding of `CommKrasnerNaryHyperring.mul₂`. -/
lemma mul₂_def (a b : H) : mul₂ a b = HyperMulN.mulN (pairTuple (k := n) a b (1 : H)) := rfl

/-- Commutativity of `mul₂` in a commutative Krasner $(m,n)$-hyperring. -/
theorem mul₂_comm (a b : H) : mul₂ a b = mul₂ b a := by
  have hn := two_le_n (m := m) (n := n) (H := H)
  let i₀ : Fin n := ⟨0, by omega⟩
  let i₁ : Fin n := ⟨1, by omega⟩
  let σ : Equiv.Perm (Fin n) := Equiv.swap i₀ i₁
  have hcomp : pairTuple (k := n) a b (1 : H) ∘ σ = pairTuple (k := n) b a (1 : H) := by
    ext i
    simp only [Function.comp_apply, pairTuple, σ]
    by_cases hi0 : i = i₀
    · subst hi0; simp [Equiv.swap_apply_left, i₀, i₁]
    · by_cases hi1 : i = i₁
      · subst hi1; simp [Equiv.swap_apply_right, i₀, i₁]
      · have hne0 : i.1 ≠ 0 := fun h ↦ hi0 (Fin.ext h)
        have hne1 : i.1 ≠ 1 := fun h ↦ hi1 (Fin.ext h)
        rw [Equiv.swap_apply_of_ne_of_ne hi0 hi1]
        simp [hne0, hne1]
  simpa only [mul₂_def, hcomp] using (mulN_comm σ (pairTuple (k := n) a b (1 : H))).symm

/-- Right scalar identity `mul₂ a 1 = a`. -/
@[simp, grind =] theorem mul₂_one (a : H) : mul₂ a 1 = a := by
  have h : pairTuple (k := n) a (1 : H) (1 : H) = repPrefix (k := n) 1 a (1 : H) := by
    ext i; simp only [pairTuple, repPrefix]; split_ifs <;> first | rfl | omega
  rw [mul₂_def, h, mulN_one]

/-- Left scalar identity `mul₂ 1 a = a`. -/
@[simp, grind =] theorem one_mul₂ (a : H) : mul₂ 1 a = a := by
  rw [mul₂_comm, mul₂_one]

/-- Right zero absorption `mul₂ a 0 = 0`. -/
@[simp, grind =] theorem mul₂_zero (a : H) : mul₂ a 0 = 0 := by
  have hn := two_le_n (m := m) (n := n) (H := H)
  exact mulN_zero ⟨1, by omega⟩ (pairTuple (k := n) a (0 : H) (1 : H)) (by simp [pairTuple])

/-- Left zero absorption `mul₂ 0 a = 0`. -/
@[simp, grind =] theorem zero_mul₂ (a : H) : mul₂ 0 a = 0 := by
  rw [mul₂_comm, mul₂_zero]

/-- Tuple placing `a` at `i`, `b` at `j` (`i ≠ j`), and `1` elsewhere has product `mul₂ a b`. -/
theorem mulN_update_pair {i j : Fin n} (hij : i ≠ j) (a b : H) :
    HyperMulN.mulN (Function.update (Function.update (fun _ : Fin n ↦ (1 : H)) i a) j b) =
      mul₂ a b := by
  have hn := two_le_n (m := m) (n := n) (H := H)
  let i₀ : Fin n := ⟨0, by omega⟩
  let i₁ : Fin n := ⟨1, by omega⟩
  have h01 : i₀ ≠ i₁ := by simp [i₀, i₁, Fin.ext_iff]
  let τ₁ : Equiv.Perm (Fin n) := Equiv.swap i₀ i
  let τ₂ : Equiv.Perm (Fin n) := Equiv.swap (τ₁ i₁) j
  let τ : Equiv.Perm (Fin n) := τ₁.trans τ₂
  have hu_ne : τ₁ i₁ ≠ i := fun h ↦ h01.symm (τ₁.injective (h.trans (by simp [τ₁])))
  have hτ0 : τ i₀ = i := by
    change τ₂ (τ₁ i₀) = i
    have h1 : τ₁ i₀ = i := Equiv.swap_apply_left i₀ i
    rw [h1]
    exact Equiv.swap_apply_of_ne_of_ne hu_ne.symm hij
  have hτ1 : τ i₁ = j := by
    change τ₂ (τ₁ i₁) = j
    exact Equiv.swap_apply_left (τ₁ i₁) j
  have hcomp : Function.update (Function.update (fun _ : Fin n ↦ (1 : H)) i a) j b ∘ τ =
      pairTuple (k := n) a b (1 : H) := by
    ext k
    simp only [Function.comp_apply, Function.update, pairTuple]
    by_cases hk0 : k = i₀
    · subst hk0
      have hk0' : i₀.1 = 0 := rfl
      simp [hk0', hτ0, hij]
    · by_cases hk1 : k = i₁
      · subst hk1
        have hk1' : i₁.1 = 1 := rfl
        simp [hk1', hτ1]
      · have hne0 : k.1 ≠ 0 := fun h ↦ hk0 (Fin.ext h)
        have hne1 : k.1 ≠ 1 := fun h ↦ hk1 (Fin.ext h)
        have hki : τ k ≠ i := fun h ↦ hk0 (τ.injective (h.trans hτ0.symm))
        have hkj : τ k ≠ j := fun h ↦ hk1 (τ.injective (h.trans hτ1.symm))
        simp [hne0, hne1, hki, hkj]
  rw [mul₂_def, ← hcomp, mulN_comm]

/-- Placing `a` at `i` and `1` elsewhere evaluates `mulN` to `a`. -/
theorem mulN_update_one (i : Fin n) (a : H) :
    HyperMulN.mulN (Function.update (fun _ : Fin n ↦ (1 : H)) i a) = a := by
  have hn := two_le_n (m := m) (n := n) (H := H)
  let j : Fin n := ⟨(i.1 + 1) % n, Nat.mod_lt _ (by omega)⟩
  have hij : i ≠ j := by
    intro h
    have hv := congrArg Fin.val h
    change i.1 = (i.1 + 1) % n at hv
    have : i.1 + 1 < n ∨ i.1 + 1 = n := by omega
    rcases this with hlt | heq
    · rw [Nat.mod_eq_of_lt hlt] at hv; omega
    · rw [heq, Nat.mod_self] at hv; omega
  have hupd : Function.update (fun _ : Fin n ↦ (1 : H)) i a =
      Function.update (Function.update (fun _ : Fin n ↦ (1 : H)) i a) j 1 := by
    ext k
    by_cases hkj : k = j
    · subst hkj; simp [hij.symm]
    · simp [hkj]
  rw [hupd, mulN_update_pair hij, mul₂_one]

/-- Associativity of the induced binary multiplication `mul₂`. -/
theorem mul₂_assoc (a b c : H) : mul₂ (mul₂ a b) c = mul₂ a (mul₂ b c) := by
  have hn := two_le_n (m := m) (n := n) (H := H)
  let y : Fin (n + n - 1) → H := fun k ↦
    if k.1 = 0 then a
    else if k.1 = n - 1 then b
    else if k.1 = n then c
    else 1
  let i₀ : Fin n := ⟨0, by omega⟩
  let ilast : Fin n := ⟨n - 1, by omega⟩
  have h0last : i₀ ≠ ilast := by simp [i₀, ilast, Fin.ext_iff]; omega
  have hassoc := mulN_assoc (m := m) (n := n) (H := H) i₀ ilast y
  have hinner0 : HyperMulN.mulN (innerSlice hn i₀ y) = mul₂ a b := by
    have heq : innerSlice hn i₀ y =
        Function.update (Function.update (fun _ : Fin n ↦ (1 : H)) i₀ a) ilast b := by
      ext t
      have ht := t.isLt
      simp only [innerSlice, y, Function.update_apply, Fin.ext_iff, i₀, ilast]
      split_ifs <;> first | rfl | exfalso; omega
    rw [heq, mulN_update_pair h0last]
  have houter0 : HyperMulN.mulN (outerSlice hn i₀ y (mul₂ a b)) = mul₂ (mul₂ a b) c := by
    let i₁ : Fin n := ⟨1, by omega⟩
    have h01 : i₀ ≠ i₁ := by simp [i₀, i₁, Fin.ext_iff]
    have heq : outerSlice hn i₀ y (mul₂ a b) =
        Function.update (Function.update (fun _ : Fin n ↦ (1 : H)) i₀ (mul₂ a b)) i₁ c := by
      ext s
      have hs := s.isLt
      simp only [outerSlice, y, Function.update_apply, Fin.ext_iff, i₀, i₁]
      split_ifs <;> first | rfl | exfalso; omega
    rw [heq, mulN_update_pair h01]
  have hinnerLast : HyperMulN.mulN (innerSlice hn ilast y) = mul₂ b c := by
    let i₁ : Fin n := ⟨1, by omega⟩
    have h01 : i₀ ≠ i₁ := by simp [i₀, i₁, Fin.ext_iff]
    have heq : innerSlice hn ilast y =
        Function.update (Function.update (fun _ : Fin n ↦ (1 : H)) i₀ b) i₁ c := by
      ext t
      have := t.isLt
      simp only [innerSlice, y, Function.update_apply, Fin.ext_iff, i₀, i₁, ilast]
      split_ifs <;> first | rfl | exfalso; omega
    rw [heq, mulN_update_pair h01]
  have houterLast : HyperMulN.mulN (outerSlice hn ilast y (mul₂ b c)) = mul₂ a (mul₂ b c) := by
    have heq : outerSlice hn ilast y (mul₂ b c) =
        Function.update (Function.update (fun _ : Fin n ↦ (1 : H)) i₀ a) ilast (mul₂ b c) := by
      ext s
      have hs := s.isLt
      simp only [outerSlice, y, Function.update_apply, Fin.ext_iff, i₀, ilast]
      dsimp
      split_ifs <;> first | rfl | exfalso; omega
    rw [heq, mulN_update_pair h0last]
  rw [mulNAt_def, mulNAt_def, hinner0, houter0, hinnerLast, houterLast] at hassoc
  exact hassoc

/-- Left distributivity of `mul₂` over $m$-ary hyperaddition `haddN`. -/
theorem mul₂_haddN (r : H) (x : Fin m → H) :
    mul₂ r '' HyperAddN.haddN x = HyperAddN.haddN (fun k ↦ mul₂ r (x k)) := by
  have hn := two_le_n (m := m) (n := n) (H := H)
  let i₁ : Fin n := ⟨1, by omega⟩
  have hdist := mulN_haddN (m := m) (n := n) (H := H) i₁ (pairTuple r (1 : H) (1 : H)) x
  have heq : ∀ u : H,
      HyperMulN.mulN (Function.update (pairTuple (k := n) r (1 : H) (1 : H)) i₁ u) =
        mul₂ r u := by
    intro u
    refine congrArg HyperMulN.mulN (funext fun k ↦ ?_)
    simp only [Function.update, pairTuple, i₁]
    by_cases hk1 : k = ⟨1, by omega⟩
    · subst hk1; simp
    · have hk1' : k.1 ≠ 1 := fun h ↦ hk1 (Fin.ext h)
      simp [hk1, hk1']
  simpa only [heq] using hdist

/-- Right distributivity of `mul₂` over $m$-ary hyperaddition `haddN`. -/
theorem haddN_mul₂ (x : Fin m → H) (r : H) :
    (fun u ↦ mul₂ u r) '' HyperAddN.haddN x =
      HyperAddN.haddN (fun k ↦ mul₂ (x k) r) := by
  simp only [mul₂_comm _ r]
  exact mul₂_haddN r x

/-- Sign law for `mul₂`: `mul₂ (-a) b = -(mul₂ a b)`. -/
theorem neg_mul₂ (a b : H) : mul₂ (-a) b = -(mul₂ a b) := by
  have h0 : (0 : H) ∈ HyperAddN.haddN (pairTuple (k := m) a (-a) (0 : H)) :=
    CanonicalNaryHypergroup.zero_mem_haddN_neg a
  have him : mul₂ (0 : H) b ∈
      (fun u ↦ mul₂ u b) '' HyperAddN.haddN (pairTuple (k := m) a (-a) (0 : H)) :=
    ⟨0, h0, rfl⟩
  rw [zero_mul₂, haddN_mul₂] at him
  have heq : (fun k : Fin m ↦ mul₂ (pairTuple (k := m) a (-a) (0 : H) k) b) =
      pairTuple (k := m) (mul₂ a b) (mul₂ (-a) b) (0 : H) := by
    ext k
    simp only [pairTuple]
    split_ifs <;> simp [zero_mul₂]
  rw [heq] at him
  exact CanonicalNaryHypergroup.eq_neg_of_zero_mem_haddN him

/-- Sign law for `mul₂`: `mul₂ a (-b) = -(mul₂ a b)`. -/
theorem mul₂_neg (a b : H) : mul₂ a (-b) = -(mul₂ a b) := by
  rw [mul₂_comm, neg_mul₂, mul₂_comm]

/-- Left-associated product of a finite list with respect to `mul₂` and `1`. -/
@[expose] def listProd₂ : List H → H
  | [] => 1
  | a :: as => mul₂ a (listProd₂ as)

/-- `listProd₂` of the empty list is `1`. -/
@[simp] lemma listProd₂_nil : listProd₂ ([] : List H) = 1 := rfl

/-- `listProd₂` of a cons list `a :: as` is `mul₂ a (listProd₂ as)`. -/
@[simp] lemma listProd₂_cons (a : H) (as : List H) :
    listProd₂ (a :: as) = mul₂ a (listProd₂ as) := rfl

/-- `listProd₂` distributes over list concatenation `++`. -/
lemma listProd₂_append (l₁ l₂ : List H) :
    listProd₂ (l₁ ++ l₂) = mul₂ (listProd₂ l₁) (listProd₂ l₂) := by
  induction l₁ with
  | nil => simp
  | cons a as ih => simp [ih, mul₂_assoc]

/-- `listProd₂` is invariant under list permutations. -/
lemma listProd₂_perm {l₁ l₂ : List H} (h : l₁.Perm l₂) :
    listProd₂ l₁ = listProd₂ l₂ := by
  induction h with
  | nil => rfl
  | cons x _ ih => simp [ih]
  | swap x y l => simp [← mul₂_assoc, mul₂_comm x y]
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- `listProd₂` of `k` copies of `1` equals `1`. -/
lemma listProd₂_replicate_one (k : ℕ) : listProd₂ (List.replicate k (1 : H)) = 1 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [List.replicate_succ, ih]

/-- Every $n$-ary product `mulN x` decomposes into the `mul₂`-product `listProd₂ (List.ofFn x)`. -/
theorem mulN_eq_listProd (x : Fin n → H) :
    HyperMulN.mulN x = listProd₂ (List.ofFn x) := by
  have hn := two_le_n (m := m) (n := n) (H := H)
  suffices h : ∀ (k : ℕ) (_hk : k ≤ n) (z : Fin n → H),
      (∀ i : Fin n, k ≤ i.1 → z i = 1) →
      HyperMulN.mulN z = listProd₂ (List.ofFn z) by
    exact h n (le_refl n) x (fun i hi ↦ absurd i.isLt (Nat.not_lt.mpr hi))
  intro k
  induction k with
  | zero =>
    intro _ z hz
    have h1 : z = fun _ ↦ 1 := funext fun i ↦ hz i (Nat.zero_le _)
    subst h1
    have hrep : (fun _ : Fin n ↦ (1 : H)) = repPrefix (k := n) 1 (1 : H) (1 : H) := by
      ext i; simp [repPrefix]
    have hof : List.ofFn (fun _ : Fin n ↦ (1 : H)) = List.replicate n (1 : H) := by
      apply List.ext_getElem <;> simp
    conv_lhs => rw [hrep, mulN_one]
    rw [hof, listProd₂_replicate_one]
  | succ k ih =>
    intro hk z hz
    let z' : Fin n → H := fun i ↦ if i.1 < k then z i else 1
    have hz' : ∀ i : Fin n, k ≤ i.1 → z' i = 1 := by
      intro i hi; simp [z', Nat.not_lt.mpr hi]
    have ihz' := ih (Nat.le_of_lt hk) z' hz'
    by_cases hk0 : k = 0
    · subst hk0
      have hrep : z = repPrefix (k := n) 1 (z ⟨0, by omega⟩) 1 := by
        ext i
        by_cases hi0 : i.1 = 0
        · have hi : i = ⟨0, by omega⟩ := Fin.ext hi0
          rw [hi]; simp [repPrefix]
        · have hi1 : 1 ≤ i.1 := by omega
          simp [repPrefix, hi0, hz i hi1]
      have hof : List.ofFn (repPrefix (k := n) 1 (z ⟨0, by omega⟩) (1 : H)) =
          z ⟨0, by omega⟩ :: List.replicate (n - 1) (1 : H) := by
        apply List.ext_getElem
        · simp; omega
        · intro i h1 h2
          simp only [List.getElem_ofFn, repPrefix]
          cases i with
          | zero => simp
          | succ j => simp [List.getElem_replicate]
      rw [hrep, mulN_one, hof]
      simp only [listProd₂_cons, listProd₂_replicate_one, mul₂_one]
    · have hkpos : 1 ≤ k := Nat.pos_of_ne_zero hk0
      let y : Fin (n + n - 1) → H := fun s ↦
        if hsn : s.1 < n then z' ⟨s.1, hsn⟩
        else if s.1 = n then z ⟨k, hk⟩
        else 1
      let i₀ : Fin n := ⟨0, by omega⟩
      let i₁ : Fin n := ⟨1, by omega⟩
      have h01 : i₀ ≠ i₁ := by simp [i₀, i₁, Fin.ext_iff]
      let ik : Fin n := ⟨k, hk⟩
      have hin0 : innerSlice hn i₀ y = z' := by
        ext t; simp [innerSlice, y, i₀, t.isLt]
      have hout0 : outerSlice hn i₀ y (HyperMulN.mulN z') =
          Function.update (Function.update (fun _ : Fin n ↦ (1 : H)) i₀ (HyperMulN.mulN z'))
            i₁ (z ik) := by
        ext s
        have hs := s.isLt
        simp only [outerSlice, Function.update_apply, Fin.ext_iff, y, i₀, i₁, ik]
        split_ifs <;> first | rfl | exfalso; omega
      have hinK : innerSlice hn ik y =
          Function.update (fun _ : Fin n ↦ (1 : H)) ⟨n - k, by omega⟩ (z ik) := by
        ext t
        have := t.isLt
        simp only [innerSlice, Function.update_apply, Fin.ext_iff, y, ik]
        change (if h : k + t.1 < n then z' ⟨k + t.1, h⟩
            else if k + t.1 = n then z ik else 1) =
          if t.1 = n - k then z ik else 1
        split_ifs with h1 h2 h3
        · exfalso; omega
        · exact hz' ⟨k + t.1, h1⟩ (by change k ≤ k + t.1; omega)
        · rfl
        · exfalso; omega
        · exfalso; omega
        · rfl
      have houtK : outerSlice hn ik y (z ik) = z := by
        ext s
        have hs := s.isLt
        simp only [outerSlice, y]
        by_cases hslt : s.1 < ik.1
        · have hslt' : s.1 < k := hslt
          simp [hslt, z', hslt']
        · by_cases hseq : s.1 = ik.1
          · have hsi : s = ik := Fin.ext hseq
            subst hsi
            simp only [lt_irrefl, ↓reduceDIte]
          · have hgt : k + 1 ≤ s.1 := by
              change ¬ s.1 < k at hslt
              change s.1 ≠ k at hseq
              omega
            have h1 : ¬ (s.1 + n - 1 < n) := by omega
            have h2 : s.1 + n - 1 ≠ n := by omega
            simp [hslt, hseq, h1, h2, hz s hgt]
      have hassoc' := mulN_assoc (m := m) (n := n) (H := H) i₀ ik y
      rw [mulNAt_def, mulNAt_def, hin0, hout0, mulN_update_pair h01,
        hinK, mulN_update_one, houtK] at hassoc'
      rw [← hassoc', ihz']
      have hofz : List.ofFn z =
          (List.ofFn z).take k ++ [z ik] ++ List.replicate (n - k - 1) 1 := by
        apply List.ext_getElem
        · simp; omega
        · intro i h1 h2
          rw [List.getElem_ofFn]
          by_cases hik : i < k
          · have hlt1 : i < ((List.ofFn z).take k ++ [z ik]).length := by simp; omega
            have hlt2 : i < ((List.ofFn z).take k).length := by simp; omega
            rw [List.getElem_append_left hlt1, List.getElem_append_left hlt2, List.getElem_take,
              List.getElem_ofFn]
          · by_cases hieq : i = k
            · have hlt1 : i < ((List.ofFn z).take k ++ [z ik]).length := by simp; omega
              have hle2 : ((List.ofFn z).take k).length ≤ i := by simp; omega
              rw [List.getElem_append_left hlt1, List.getElem_append_right hle2]
              have hlenk : ((List.ofFn z).take k).length = k := by simp; omega
              simp only [hlenk, hieq, Nat.sub_self, List.getElem_singleton]
              exact congrArg z (Fin.ext (by simp [ik]))
            · have hle1 : ((List.ofFn z).take k ++ [z ik]).length ≤ i := by simp; omega
              rw [List.getElem_append_right hle1]
              simp only [List.length_append, List.length_take, List.length_ofFn,
                List.length_singleton, List.getElem_replicate]
              have hi_lt : i < n := by simp only [List.length_ofFn] at h1; exact h1
              exact hz ⟨i, hi_lt⟩ (show k + 1 ≤ i by omega)
      have hofz' : List.ofFn z' = (List.ofFn z).take k ++ List.replicate (n - k) 1 := by
        apply List.ext_getElem
        · simp; omega
        · intro i h1 h2
          rw [List.getElem_ofFn]
          by_cases hik : i < k
          · have hlt : i < ((List.ofFn z).take k).length := by simp; omega
            rw [List.getElem_append_left hlt, List.getElem_take, List.getElem_ofFn]
            simp [z', hik]
          · have hle : ((List.ofFn z).take k).length ≤ i := by simp; omega
            rw [List.getElem_append_right hle]
            simp [z', hik, List.getElem_replicate]
      rw [hofz, hofz', listProd₂_append, listProd₂_append, listProd₂_append,
        listProd₂_replicate_one, listProd₂_replicate_one, mul₂_one, mul₂_one]
      simp

/-- The iterated `(l * (n - 1) + 1)`-ary product `mulNIter l x` equals
`listProd₂ (List.ofFn x)`. -/
theorem mulNIter_eq_listProd (l : ℕ) (x : Fin (l * (n - 1) + 1) → H) :
    mulNIter l x = listProd₂ (List.ofFn x) := by
  have hn := two_le_n (m := m) (n := n) (H := H)
  induction l with
  | zero =>
    have hof : List.ofFn x = [x ⟨0, by simp⟩] := by
      apply List.ext_getElem
      · simp
      · intro i hi1 hi2
        have : i = 0 := by simp at hi1; omega
        subst this; simp
    rw [mulNIter_zero, hof]
    simp
  | succ l ih =>
    have hmul : (l + 1) * (n - 1) = l * (n - 1) + (n - 1) := by
      rw [Nat.add_mul, one_mul]
    rw [mulNIter_succ, mulN_eq_listProd]
    let pref : Fin (l * (n - 1) + 1) → H := fun i ↦ x ⟨i.1,
      Nat.lt_of_lt_of_le i.isLt
        (Nat.add_le_add_right (Nat.mul_le_mul_right (n - 1) (Nat.le_succ l)) 1)⟩
    have ihx := ih pref
    let tail : List H := List.ofFn (fun j : Fin (n - 1) ↦ x ⟨l * (n - 1) + 1 + j.1, by
      have := j.isLt; omega⟩)
    have hof1 : List.ofFn (fun j : Fin n ↦
        if _ : j.1 = 0 then mulNIter l pref else x ⟨l * (n - 1) + j.1, Nat.lt_succ_of_le (by
          have hj : j.1 ≤ n - 1 := Nat.le_pred_of_lt j.isLt
          omega)⟩) =
        mulNIter l pref :: tail := by
      apply List.ext_getElem
      · simp [tail]; omega
      · intro i h1 h2
        rw [List.getElem_ofFn]
        cases i with
        | zero => simp
        | succ k =>
          simp only [List.getElem_cons_succ, tail, List.getElem_ofFn]
          have hk0 : k + 1 ≠ 0 := Nat.succ_ne_zero k
          simp only [hk0, dite_false]
          exact congrArg x (Fin.ext (by dsimp; omega))
    have hof2 : List.ofFn x = List.ofFn pref ++ tail := by
      apply List.ext_getElem
      · simp [pref, tail]; omega
      · intro i h1 h2
        rw [List.getElem_ofFn]
        by_cases hi : i < l * (n - 1) + 1
        · rw [List.getElem_append_left (by simp only [List.length_ofFn]; exact hi),
            List.getElem_ofFn]
        · rw [List.getElem_append_right (by simp [pref]; omega)]
          simp only [List.length_ofFn, tail, List.getElem_ofFn]
          exact congrArg x (Fin.ext (by dsimp; omega))
    rw [hof1, listProd₂_cons, ihx, hof2, listProd₂_append]

/-- Binary power `mul₂Pow a t` in the induced commutative monoid `(H, mul₂, 1)`. -/
@[expose] def mul₂Pow (a : H) : ℕ → H
  | 0 => 1
  | t + 1 => mul₂ a (mul₂Pow a t)

/-- Zeroth power `mul₂Pow a 0` is `1`. -/
@[simp] lemma mul₂Pow_zero (a : H) : mul₂Pow a 0 = 1 := rfl

/-- Successor step `mul₂Pow a (t + 1) = mul₂ a (mul₂Pow a t)`. -/
@[simp] lemma mul₂Pow_succ (a : H) (t : ℕ) : mul₂Pow a (t + 1) = mul₂ a (mul₂Pow a t) := rfl

/-- First power `mul₂Pow a 1` is `a`. -/
lemma mul₂Pow_one (a : H) : mul₂Pow a 1 = a := mul₂_one a

/-- Exponent addition law `mul₂Pow a (s + t) = mul₂ (mul₂Pow a s) (mul₂Pow a t)`. -/
lemma mul₂Pow_add (a : H) (s t : ℕ) :
    mul₂Pow a (s + t) = mul₂ (mul₂Pow a s) (mul₂Pow a t) := by
  induction s with
  | zero => simp
  | succ s ih => simp [Nat.succ_add, ih, mul₂_assoc]

/-- Distributivity of `mul₂Pow` over `mul₂`. -/
lemma mul₂_mul₂Pow (a b : H) (t : ℕ) :
    mul₂Pow (mul₂ a b) t = mul₂ (mul₂Pow a t) (mul₂Pow b t) := by
  induction t with
  | zero => simp
  | succ t ih =>
    simp only [mul₂Pow_succ, ih]
    rw [← mul₂_assoc, ← mul₂_assoc, mul₂_assoc a b (mul₂Pow a t), mul₂_comm b (mul₂Pow a t),
      ← mul₂_assoc, mul₂_assoc]

/-- Exponent multiplication law `mul₂Pow a (s * t) = mul₂Pow (mul₂Pow a s) t`. -/
lemma mul₂Pow_mul (a : H) (s t : ℕ) : mul₂Pow a (s * t) = mul₂Pow (mul₂Pow a s) t := by
  induction t with
  | zero => simp
  | succ t ih => simp [Nat.mul_succ, mul₂Pow_add, ih, mul₂_comm]

/-- `listProd₂` of `t` copies of `a` equals `mul₂Pow a t`. -/
lemma listProd₂_replicate (t : ℕ) (a : H) : listProd₂ (List.replicate t a) = mul₂Pow a t := by
  induction t with
  | zero => rfl
  | succ t ih => simp [List.replicate_succ, ih]

/-- Short power $g(a^{(t)}, 1_H^{(n-t)})$ for $t \le n$ equals `mul₂Pow a t`. -/
theorem mulN_repPrefix_eq_mul₂Pow {a : H} {t : ℕ} (ht : t ≤ n) :
    HyperMulN.mulN (repPrefix (k := n) t a (1 : H)) = mul₂Pow a t := by
  rw [mulN_eq_listProd]
  have hof : List.ofFn (repPrefix (k := n) t a (1 : H)) =
      List.replicate t a ++ List.replicate (n - t) 1 := by
    apply List.ext_getElem
    · simp; omega
    · intro i h1 h2
      rw [List.getElem_ofFn, repPrefix]
      by_cases hit : i < t
      · rw [List.getElem_append_left (by simp; omega), List.getElem_replicate]
        simp [hit]
      · rw [List.getElem_append_right (by simp; omega), List.getElem_replicate]
        simp [hit]
  rw [hof, listProd₂_append, listProd₂_replicate, listProd₂_replicate_one, mul₂_one]

/-- Long iterated power $g_{(l)}(a^{(l(n-1)+1)})$ equals `mul₂Pow a (l * (n - 1) + 1)`. -/
theorem mulNIter_const_eq_mul₂Pow (a : H) (l : ℕ) :
    mulNIter (n := n) l (fun _ ↦ a) = mul₂Pow a (l * (n - 1) + 1) := by
  rw [mulNIter_eq_listProd]
  have hof : List.ofFn (fun _ : Fin (l * (n - 1) + 1) ↦ a) =
      List.replicate (l * (n - 1) + 1) a := by
    apply List.ext_getElem
    · simp
    · intro i h1 h2
      simp only [List.getElem_ofFn, List.getElem_replicate]
  rw [hof, listProd₂_replicate]

/-- Distributivity of `mulN` over `haddN` in slot `0` as a special case of `mulN_haddN`. -/
theorem mulN_haddN_zero (a : Fin n → H) (x : Fin m → H) :
    (fun u ↦ HyperMulN.mulN
        (Function.update a ⟨0, by have := two_le_n (m := m) (n := n) (H := H); omega⟩ u)) ''
        HyperAddN.haddN x =
      HyperAddN.haddN (fun k ↦ HyperMulN.mulN
        (Function.update a ⟨0, by have := two_le_n (m := m) (n := n) (H := H); omega⟩ (x k))) :=
  mulN_haddN ⟨0, by have := two_le_n (m := m) (n := n) (H := H); omega⟩ a x

/-- `HyperMulN.mulN` on `pairTuple a b 1` reduces to `mul₂ a b`. -/
theorem mulN_pairTuple (a b : H) :
    HyperMulN.mulN (pairTuple (k := n) a b (1 : H)) = mul₂ a b := rfl

/-- Double-negation sign law `mul₂ (-a) (-b) = mul₂ a b`. -/
theorem neg_mul₂_neg (a b : H) : mul₂ (-a) (-b) = mul₂ a b := by
  rw [neg_mul₂, mul₂_neg, CanonicalNaryHypergroup.neg_neg]

/-- Membership form of left distributivity `mul₂ r` over `haddN`. -/
theorem mul₂_haddN_mem {r w : H} {x : Fin m → H} (hw : w ∈ HyperAddN.haddN x) :
    mul₂ r w ∈ HyperAddN.haddN (fun k ↦ mul₂ r (x k)) :=
  mul₂_haddN r x ▸ ⟨w, hw, rfl⟩

/-- Membership form of right distributivity `mul₂ _ r` over `haddN`. -/
theorem haddN_mul₂_mem {r w : H} {x : Fin m → H} (hw : w ∈ HyperAddN.haddN x) :
    mul₂ w r ∈ HyperAddN.haddN (fun k ↦ mul₂ (x k) r) :=
  haddN_mul₂ x r ▸ ⟨w, hw, rfl⟩

/-- Membership form of slot-`i` distributivity `mulN` over `haddN`. -/
theorem mulN_haddN_mem {i : Fin n} {a : Fin n → H} {w : H} {x : Fin m → H}
    (hw : w ∈ HyperAddN.haddN x) :
    HyperMulN.mulN (Function.update a i w) ∈
      HyperAddN.haddN (fun k ↦ HyperMulN.mulN (Function.update a i (x k))) :=
  mulN_haddN i a x ▸ ⟨w, hw, rfl⟩

/-- Factoring slot `i` out of `mulN a`: `mulN a = mul₂ (a i) (mulN (Function.update a i 1))`. -/
theorem mulN_eq_mul₂_mulN_update (i : Fin n) (a : Fin n → H) :
    HyperMulN.mulN a = mul₂ (a i) (HyperMulN.mulN (Function.update a i 1)) := by
  have hn := two_le_n (m := m) (n := n) (H := H)
  let i₀ : Fin n := ⟨0, by omega⟩
  let σ : Equiv.Perm (Fin n) := Equiv.swap i₀ i
  let b : Fin n → H := a ∘ σ
  have hb0 : b i₀ = a i := by simp [b, σ]
  have hcomp : Function.update a i (1 : H) ∘ σ = Function.update b i₀ 1 := by
    ext j
    simp only [Function.comp_apply, Function.update_apply, b]
    by_cases hj : j = i₀
    · subst hj; simp [σ]
    · have hne : σ j ≠ i := fun h ↦ hj (σ.injective (h.trans (by simp [σ])))
      simp [hj, hne]
  rw [← mulN_comm σ a, ← mulN_comm σ (Function.update a i 1), hcomp]
  change HyperMulN.mulN b = mul₂ (b i₀) (HyperMulN.mulN (Function.update b i₀ 1))
  rw [hb0, mulN_eq_listProd, mulN_eq_listProd]
  let tail : List H := List.ofFn fun j : Fin (n - 1) ↦ b ⟨j.1 + 1, by omega⟩
  have hofb : List.ofFn b = b i₀ :: tail := by
    apply List.ext_getElem
    · simp [tail]; omega
    · intro k h1 h2
      rw [List.getElem_ofFn]
      cases k with
      | zero => rfl
      | succ k => simp only [List.getElem_cons_succ, tail, List.getElem_ofFn]
  have hof1 : List.ofFn (Function.update b i₀ 1) = 1 :: tail := by
    apply List.ext_getElem
    · simp [tail]; omega
    · intro k h1 h2
      rw [List.getElem_ofFn]
      cases k with
      | zero => simp [i₀]
      | succ k =>
        simp only [List.getElem_cons_succ, tail, List.getElem_ofFn, Function.update_apply]
        have hne : (⟨k + 1, by simp only [List.length_ofFn] at h1; exact h1⟩ : Fin n) ≠ i₀ := by
          simp [i₀, Fin.ext_iff]
        simp [hne]
  rw [hofb, hof1, hb0]
  simp

/-- Substituting `b` at slot `i`: `mulN (update a i b) = mul₂ b (mulN (update a i 1))`. -/
theorem mulN_update_eq_mul₂ (i : Fin n) (a : Fin n → H) (b : H) :
    HyperMulN.mulN (Function.update a i b) =
      mul₂ b (HyperMulN.mulN (Function.update a i 1)) := by
  simpa only [Function.update_self, Function.update_idem] using
    mulN_eq_mul₂_mulN_update i (Function.update a i b)

/-- Reassociating an outer scalar `t` into slot `i` of `mulN a`. -/
theorem mul₂_mulN_eq_mul₂_mulN_update (t : H) (i : Fin n) (a : Fin n → H) :
    mul₂ t (HyperMulN.mulN a) = mul₂ (a i) (HyperMulN.mulN (Function.update a i t)) := by
  rw [mulN_eq_mul₂_mulN_update i a, mulN_update_eq_mul₂ i a t, ← mul₂_assoc,
    mul₂_comm t (a i), mul₂_assoc]

/-- Base arity `l = 1` of iterated multiplication `mulNIter` coincides with `mulN`. -/
theorem mulNIter_one (x : Fin (1 * (n - 1) + 1) → H) :
    mulNIter (n := n) 1 x =
      HyperMulN.mulN (fun j : Fin n ↦
        x ⟨j.1, by have := two_le_n (m := m) (n := n) (H := H); have := j.isLt; omega⟩) := by
  have hn := two_le_n (m := m) (n := n) (H := H)
  rw [mulNIter_eq_listProd, mulN_eq_listProd]
  congr 1
  apply List.ext_getElem
  · simp; omega
  · intro i h1 h2
    simp only [List.getElem_ofFn]

end CommKrasnerNaryHyperring

end PaperLib.KrasnerNaryHyperring

end
