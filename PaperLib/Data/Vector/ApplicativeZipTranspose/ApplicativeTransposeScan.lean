/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Data.Vector.PrefixFenwickToeplitz.BlellochFenwickCirculant

import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Tactic.Ring

/-!
# Length-Indexed Vector Applicative, Transpose, Scan, and Rotation Laws

Naperian / representable applicative-functor algebra, rectangular `m × n` matrix transposition
as an applicative sequence, associative prefix scans (`vecScanl`, `vecScanr`) with reversal
duality, Blelloch and binary-tree parallel scan equivalence, and circular rotation group actions
on fixed-length `Vector α n` arrays under standard Lean axioms.

## Main definitions

* `PaperLib.Data.Vector.vecPure`, `PaperLib.Data.Vector.vecSeq`,
  `PaperLib.Data.Vector.vecZipWith`, `PaperLib.Data.Vector.vecRepEquiv`: Naperian applicative
  operations and the representable equivalence `Vector α n ≃ (Fin n → α)`.
* `PaperLib.Data.Vector.vecTranspose`, `PaperLib.Data.Vector.vecSequence`,
  `PaperLib.Data.Vector.vecTransposeEquiv`: coordinatewise and applicative-sequence matrix
  transposition on `Vector (Vector α n) m`.
* `PaperLib.Data.Vector.vecScanl`, `PaperLib.Data.Vector.vecScanr`,
  `PaperLib.Data.Vector.vecTreeScan`, `PaperLib.Data.Vector.vecTreeSum`: sequential left/right
  prefix scans and divide-and-conquer binary-tree parallel prefix scans.
* `PaperLib.Data.Vector.vecRotateLeft`, `PaperLib.Data.Vector.vecRotateRight`,
  `PaperLib.Data.Vector.vecRotateEquiv`: circular integer rotation actions on `Vector α n`.

## Main results

* `PaperLib.Data.Vector.vecSeq_pure_id`, `PaperLib.Data.Vector.vecSeq_comp`,
  `PaperLib.Data.Vector.vecSeq_pure_pure`, `PaperLib.Data.Vector.vecSeq_pure_right`,
  `PaperLib.Data.Vector.vector_applicativeZip_idiomLaws_simp`: applicative idiom laws and zip
  decomposition.
* `PaperLib.Data.Vector.vecSequence_eq_vecTranspose`,
  `PaperLib.Data.Vector.vecTranspose_transpose`, `PaperLib.Data.Vector.vecTranspose_zipWith`,
  `PaperLib.Data.Vector.vector_matrixTranspose_involutive_zipWith`: agreement of applicative
  sequencing with matrix transposition, involution, and `vecZipWith`-naturality.
* `PaperLib.Data.Vector.vecScanr_eq_reverse_scanl_reverse`,
  `PaperLib.Data.Vector.vecScanl_mul_eq_partialProd` (`vecScanl_add_eq_partialSum`),
  `PaperLib.Data.Vector.vecScanl_mul_eq_prod` (`vecScanl_add_eq_sum`),
  `PaperLib.Data.Vector.vecScanl_mul_append_eq`, `PaperLib.Data.Vector.vecScanl_eq_blellochScan`,
  `PaperLib.Data.Vector.vecTreeScan_eq_vecScanl`: scan reversal duality, monoid prefix products,
  split-append homomorphism, and equivalence with Blelloch and binary-tree parallel scans.
* `PaperLib.Data.Vector.vecRotateLeft_add`, `PaperLib.Data.Vector.vecRotateLeft_period`,
  `PaperLib.Data.Vector.vecRotateLeft_zipWith`,
  `PaperLib.Data.Vector.vecTranspose_rotateLeft_rows`,
  `PaperLib.Data.Vector.vecTranspose_rotateLeft_cols`: circular rotation group action,
  periodicity, applicative equivariance, and transpose equivariance.

## References

* J. Gibbons and B. C. d. S. Oliveira, *The essence of the Iterator pattern*, J. Funct.
  Program. **19** (2009), 377–402, `doi:10.1017/S0956796809007291`.
* G. E. Blelloch, *Prefix sums and their applications*, Technical Report CMU-CS-90-190,
  Carnegie Mellon University, 1990.
* Ö. Eğecioğlu and Ç. K. Koç, *Parallel prefix computation with few processors*, Comput. Math.
  Appl. **24** (1992), 77–84, `doi:10.1016/0898-1221(92)90009-7`.
* D. E. Knuth, *The Art of Computer Programming, Vol. 1: Fundamental Algorithms*, 3rd ed.,
  Addison-Wesley, 1997, ISBN 0-201-89683-4.
-/

public section

namespace PaperLib.Data.Vector

section ApplicativeZip

/-- Constant vector of length `n` filled with `a`. -/
@[expose] def vecPure {α : Type*} (n : ℕ) (a : α) : Vector α n :=
  Vector.ofFn (fun _ ↦ a)

/-- Definitional unfolding of `vecPure`. -/
theorem vecPure_def {α : Type*} (n : ℕ) (a : α) :
    vecPure n a = Vector.ofFn (fun _ ↦ a) := rfl

/-- Coordinate evaluation of `vecPure`. -/
@[simp, grind =] theorem vecPure_getElem {α : Type*} (n : ℕ) (a : α) (i : ℕ) (hi : i < n) :
    (vecPure n a)[i] = a := by simp [vecPure]

/-- `vecPure` coincides with `Vector.replicate`. -/
theorem vecPure_eq_replicate {α : Type*} (n : ℕ) (a : α) :
    vecPure n a = Vector.replicate n a := by
  ext i hi; simp

/-- Pointwise applicative application `<*>` on fixed-length vectors `Vector α n`. -/
@[expose] def vecSeq {α β : Type*} {n : ℕ} (vf : Vector (α → β) n)
    (vx : Vector α n) : Vector β n :=
  Vector.ofFn (fun i ↦ vf[i] (vx[i]))

/-- Definitional unfolding of `vecSeq`. -/
theorem vecSeq_def {α β : Type*} {n : ℕ} (vf : Vector (α → β) n) (vx : Vector α n) :
    vecSeq vf vx = Vector.ofFn (fun i ↦ vf[i] (vx[i])) := rfl

/-- Coordinate evaluation of `vecSeq`. -/
@[simp, grind =] theorem vecSeq_getElem {α β : Type*} {n : ℕ} (vf : Vector (α → β) n)
    (vx : Vector α n) (i : ℕ) (hi : i < n) :
    (vecSeq vf vx)[i] = vf[i] (vx[i]) := by simp [vecSeq]

/-- Pointwise binary zip-with on fixed-length vectors `Vector α n`. -/
@[expose] def vecZipWith {α β γ : Type*} {n : ℕ} (f : α → β → γ)
    (u : Vector α n) (v : Vector β n) : Vector γ n :=
  Vector.ofFn (fun i ↦ f u[i] v[i])

/-- Definitional unfolding of `vecZipWith`. -/
theorem vecZipWith_def {α β γ : Type*} {n : ℕ} (f : α → β → γ)
    (u : Vector α n) (v : Vector β n) :
    vecZipWith f u v = Vector.ofFn (fun i ↦ f u[i] v[i]) := rfl

/-- Coordinate evaluation of `vecZipWith`. -/
@[simp, grind =] theorem vecZipWith_getElem {α β γ : Type*} {n : ℕ} (f : α → β → γ)
    (u : Vector α n) (v : Vector β n) (i : ℕ) (hi : i < n) :
    (vecZipWith f u v)[i] = f u[i] v[i] := by simp [vecZipWith]

/-- Expression of `vecZipWith` as lifted applicative application via `vecPure` and `vecSeq`. -/
theorem vecZipWith_eq_vecSeq {α β γ : Type*} {n : ℕ} (f : α → β → γ)
    (u : Vector α n) (v : Vector β n) :
    vecZipWith f u v = vecSeq (vecSeq (vecPure n f) u) v := by
  ext i hi; simp

/-- Commutativity of `vecZipWith` for a symmetric combining function. -/
theorem vecZipWith_comm {α β : Type*} {n : ℕ} (f : α → α → β)
    (hf : ∀ x y, f x y = f y x) (u v : Vector α n) :
    vecZipWith f u v = vecZipWith f v u := by
  ext i hi; simp [hf]

/-- Associativity of `vecZipWith` for an associative combining function. -/
theorem vecZipWith_assoc {α : Type*} {n : ℕ} (f : α → α → α)
    (hf : ∀ x y z, f (f x y) z = f x (f y z)) (u v w : Vector α n) :
    vecZipWith f (vecZipWith f u v) w = vecZipWith f u (vecZipWith f v w) := by
  ext i hi; simp [hf]

/-- Functor `Vector.map` expressed via `vecSeq` and `vecPure`. -/
theorem vecMap_eq_vecSeq {α β : Type*} {n : ℕ} (f : α → β) (v : Vector α n) :
    v.map f = vecSeq (vecPure n f) v := by
  ext i hi; simp

/-- Applicative identity law: `vecSeq (vecPure n id) v = v`. -/
@[simp] theorem vecSeq_pure_id {α : Type*} {n : ℕ} (v : Vector α n) :
    vecSeq (vecPure n id) v = v := by
  ext i hi; simp

/-- Applicative composition law for `vecPure` and `vecSeq`. -/
@[simp] theorem vecSeq_comp {α β γ : Type*} {n : ℕ} (u : Vector (β → γ) n)
    (v : Vector (α → β) n) (w : Vector α n) :
    vecSeq (vecSeq (vecSeq (vecPure n Function.comp) u) v) w = vecSeq u (vecSeq v w) := by
  ext i hi; simp

/-- Applicative homomorphism law: `vecPure n` intertwines function application. -/
@[simp] theorem vecSeq_pure_pure {α β : Type*} (n : ℕ) (f : α → β) (x : α) :
    vecSeq (vecPure n f) (vecPure n x) = vecPure n (f x) := by
  ext i hi; simp

/-- Applicative interchange law for `vecSeq` and `vecPure`. -/
theorem vecSeq_pure_right {α β : Type*} {n : ℕ} (u : Vector (α → β) n) (x : α) :
    vecSeq u (vecPure n x) = vecSeq (vecPure n (fun f ↦ f x)) u := by
  ext i hi; simp

/-- Compatibility of `Vector.map` with `vecSeq`. -/
theorem vecMap_vecSeq {α β γ : Type*} {n : ℕ} (g : β → γ) (vf : Vector (α → β) n)
    (vx : Vector α n) :
    (vecSeq vf vx).map g = vecSeq (vf.map (fun f ↦ g ∘ f)) vx := by
  ext i hi; simp

/-- Compatibility of `vecZipWith` with `vecPure`. -/
theorem vecZipWith_vecPure {α β γ : Type*} {n : ℕ} (f : α → β → γ) (a : α) (b : β) :
    vecZipWith f (vecPure n a) (vecPure n b) = vecPure n (f a b) := by
  ext i hi; simp

/-- Mapping after `vecZipWith` fuses into the combining function. -/
theorem vecMap_zipWith {α β γ δ : Type*} {n : ℕ} (g : γ → δ) (f : α → β → γ)
    (u : Vector α n) (v : Vector β n) :
    (vecZipWith f u v).map g = vecZipWith (fun x y ↦ g (f x y)) u v := by
  ext i hi; simp

/-- Representable / Naperian equivalence between `Vector α n` and `Fin n → α`. -/
@[expose] def vecRepEquiv (α : Type*) (n : ℕ) : Vector α n ≃ (Fin n → α) :=
  PaperLib.Vector.equivFin

/-- Definitional unfolding of `vecRepEquiv`. -/
theorem vecRepEquiv_def (α : Type*) (n : ℕ) :
    vecRepEquiv α n = (PaperLib.Vector.equivFin : Vector α n ≃ (Fin n → α)) := rfl

/-- Forward application of `vecRepEquiv` extracts coordinate `i`. -/
@[simp, grind =] theorem vecRepEquiv_apply {α : Type*} {n : ℕ} (v : Vector α n) (i : Fin n) :
    vecRepEquiv α n v i = v[i.1] := rfl

/-- Inverse application of `vecRepEquiv` evaluates the function at coordinate `i`. -/
@[simp, grind =] theorem vecRepEquiv_symm_apply {α : Type*} {n : ℕ} (f : Fin n → α)
    (i : ℕ) (hi : i < n) : ((vecRepEquiv α n).symm f)[i] = f ⟨i, hi⟩ := by
  simp [vecRepEquiv]

/-- The Naperian equivalence intertwines `vecPure` with `Function.const`. -/
theorem vecRepEquiv_vecPure {α : Type*} (n : ℕ) (a : α) :
    vecRepEquiv α n (vecPure n a) = Function.const (Fin n) a := by
  funext i; simp

/-- The Naperian equivalence intertwines `vecSeq` with reader application. -/
theorem vecRepEquiv_vecSeq {α β : Type*} {n : ℕ} (vf : Vector (α → β) n)
    (vx : Vector α n) :
    vecRepEquiv β n (vecSeq vf vx) = fun i ↦ vecRepEquiv (α → β) n vf i (vecRepEquiv α n vx i) :=
  by funext i; simp

/-- The Naperian equivalence intertwines `vecZipWith` with pointwise binary application. -/
theorem vecRepEquiv_vecZipWith {α β γ : Type*} {n : ℕ} (f : α → β → γ)
    (u : Vector α n) (v : Vector β n) :
    vecRepEquiv γ n (vecZipWith f u v) =
      fun i ↦ f (vecRepEquiv α n u i) (vecRepEquiv β n v i) := by
  funext i; simp

/-- Combined applicative idiom laws and `vecZipWith` decomposition on `Vector α n`. -/
theorem vector_applicativeZip_idiomLaws_simp {α β γ δ : Type*} {n : ℕ}
    (f : α → β) (g : α → β → γ) (x : α) (y : β)
    (u : Vector (γ → δ) n) (v : Vector (β → γ) n) (w : Vector β n)
    (a : Vector α n) (b : Vector β n) :
    vecSeq (vecPure n id) a = a ∧
      vecSeq (vecSeq (vecSeq (vecPure n Function.comp) u) v) w = vecSeq u (vecSeq v w) ∧
      vecSeq (vecPure n f) (vecPure n x) = vecPure n (f x) ∧
      vecSeq v (vecPure n y) = vecSeq (vecPure n (fun h ↦ h y)) v ∧
      vecZipWith g a b = vecSeq (vecSeq (vecPure n g) a) b :=
  ⟨vecSeq_pure_id a, vecSeq_comp u v w, vecSeq_pure_pure n f x,
    vecSeq_pure_right v y, vecZipWith_eq_vecSeq g a b⟩

end ApplicativeZip

section MatrixTranspose

/-- Transpose of a rectangular `m × n` vector-of-vectors matrix. -/
@[expose] def vecTranspose {α : Type*} {m n : ℕ}
    (M : Vector (Vector α n) m) : Vector (Vector α m) n :=
  Vector.ofFn fun j ↦ Vector.ofFn fun i ↦ M[i][j]

/-- Definitional unfolding of `vecTranspose`. -/
theorem vecTranspose_def {α : Type*} {m n : ℕ} (M : Vector (Vector α n) m) :
    vecTranspose M = Vector.ofFn fun j ↦ Vector.ofFn fun i ↦ M[i][j] := rfl

/-- Coordinate evaluation of `vecTranspose`. -/
@[simp, grind =] theorem vecTranspose_getElem {α : Type*} {m n : ℕ}
    (M : Vector (Vector α n) m) (j : ℕ) (hj : j < n) (i : ℕ) (hi : i < m) :
    (vecTranspose M)[j][i] = M[i][j] := by
  simp [vecTranspose]

/-- Inductive applicative-sequence transpose using `vecPure` and `vecZipWith Vector.push`. -/
@[expose] def vecSequence {α : Type*} :
    ∀ {m n : ℕ}, Vector (Vector α n) m → Vector (Vector α m) n
  | 0, n, _ => vecPure n #v[]
  | _ + 1, _, M => vecZipWith Vector.push (vecSequence M.pop) M.back

/-- Base case of `vecSequence` on zero-row matrices. -/
theorem vecSequence_zero {α : Type*} (n : ℕ) (M : Vector (Vector α n) 0) :
    vecSequence M = vecPure n #v[] := rfl

/-- Inductive step of `vecSequence` appending the last row across columns. -/
theorem vecSequence_succ {α : Type*} {m n : ℕ} (M : Vector (Vector α n) (m + 1)) :
    vecSequence M = vecZipWith Vector.push (vecSequence M.pop) M.back := rfl

/-- The applicative-sequence construction `vecSequence` coincides with `vecTranspose`. -/
theorem vecSequence_eq_vecTranspose {α : Type*} {m n : ℕ}
    (M : Vector (Vector α n) m) : vecSequence M = vecTranspose M := by
  induction m with
  | zero =>
    ext j hj i hi; omega
  | succ m ih =>
    ext j hj i hi
    rw [vecSequence_succ, vecZipWith_getElem Vector.push _ _ j hj,
      Vector.getElem_push, ih M.pop, vecTranspose_getElem M j hj i hi]
    by_cases him : i < m
    · rw [dite_eq_left (by omega : i < m + 1 - 1), vecTranspose_getElem M.pop j hj i him,
        Vector.getElem_pop]
    · have him_eq : i = m := by omega
      subst him_eq
      rw [dite_eq_right (by omega : ¬ i < i + 1 - 1), Vector.back_eq_getElem]; rfl

/-- Matrix transposition `vecTranspose` is an involution. -/
@[simp] theorem vecTranspose_transpose {α : Type*} {m n : ℕ}
    (M : Vector (Vector α n) m) : vecTranspose (vecTranspose M) = M := by
  ext i hi j hj; simp

/-- Naturality of `vecTranspose` with respect to entrywise `vecZipWith`. -/
theorem vecTranspose_zipWith {α β γ : Type*} {m n : ℕ} (f : α → β → γ)
    (A : Vector (Vector α n) m) (B : Vector (Vector β n) m) :
    vecTranspose (vecZipWith (vecZipWith f) A B) =
      vecZipWith (vecZipWith f) (vecTranspose A) (vecTranspose B) := by
  ext j hj i hi; simp

/-- Transposing a constant matrix yields a constant matrix of transposed dimensions. -/
theorem vecTranspose_pure {α : Type*} (m n : ℕ) (a : α) :
    vecTranspose (vecPure m (vecPure n a)) = vecPure n (vecPure m a) := by
  ext j hj i hi; simp

/-- Transposition commutes with entrywise mapping. -/
theorem vecTranspose_map {α β : Type*} {m n : ℕ} (f : α → β)
    (M : Vector (Vector α n) m) :
    vecTranspose (M.map (Vector.map f)) = (vecTranspose M).map (Vector.map f) := by
  ext j hj i hi; simp

/-- Equivalence witnessing matrix transposition between `m × n` and `n × m` matrices. -/
@[expose] def vecTransposeEquiv (α : Type*) (m n : ℕ) :
    Vector (Vector α n) m ≃ Vector (Vector α m) n where
  toFun := vecTranspose
  invFun := vecTranspose
  left_inv := vecTranspose_transpose
  right_inv := vecTranspose_transpose

/-- Definitional unfolding of `vecTransposeEquiv`. -/
theorem vecTransposeEquiv_def (α : Type*) (m n : ℕ) :
    vecTransposeEquiv α m n =
      { toFun := vecTranspose, invFun := vecTranspose,
        left_inv := vecTranspose_transpose, right_inv := vecTranspose_transpose } := rfl

/-- Forward application of `vecTransposeEquiv` is `vecTranspose`. -/
@[simp, grind =] theorem vecTransposeEquiv_apply {α : Type*} {m n : ℕ}
    (M : Vector (Vector α n) m) : vecTransposeEquiv α m n M = vecTranspose M := rfl

/-- Inverse of `vecTransposeEquiv` swaps dimensions. -/
@[simp] theorem vecTransposeEquiv_symm (α : Type*) (m n : ℕ) :
    (vecTransposeEquiv α m n).symm = vecTransposeEquiv α n m := rfl

/-- Involution and `vecZipWith`-naturality of rectangular matrix transpose. -/
theorem vector_matrixTranspose_involutive_zipWith {α β γ : Type*} {m n : ℕ}
    (f : α → β → γ) (A : Vector (Vector α n) m) (B : Vector (Vector β n) m) :
    vecTranspose (vecTranspose A) = A ∧
      vecTranspose (vecZipWith (vecZipWith f) A B) =
        vecZipWith (vecZipWith f) (vecTranspose A) (vecTranspose B) :=
  ⟨vecTranspose_transpose A, vecTranspose_zipWith f A B⟩

end MatrixTranspose

section PrefixScans

/-- Exclusive-length left prefix scan of `v : Vector α n`, returning `Vector β (n + 1)`
with `(vecScanl f init v)[0] = init` and `(vecScanl f init v)[i + 1] = f ... v[i]`. -/
@[expose] def vecScanl {α β : Type*} :
    ∀ {n : ℕ}, (β → α → β) → β → Vector α n → Vector β (n + 1)
  | 0, _, init, _ => #v[init]
  | _ + 1, f, init, v =>
    let prev := vecScanl f init v.pop
    prev.push (f prev.back v.back)

private theorem vecScanl_step {α β : Type*} {n : ℕ} (f : β → α → β) (init : β)
    (v : Vector α (n + 1)) :
    vecScanl f init v = (vecScanl f init v.pop).push (f (vecScanl f init v.pop).back v.back) :=
  rfl

/-- Initial entry of `vecScanl` equals `init`. -/
@[simp] theorem vecScanl_zero {α β : Type*} {n : ℕ} (f : β → α → β) (init : β)
    (v : Vector α n) : (vecScanl f init v)[0] = init := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [vecScanl_step, Vector.getElem_push, dite_eq_left (by omega : 0 < k + 1 - 1 + 1)]
    exact ih v.pop

/-- Successor recurrence for `vecScanl`. -/
@[simp] theorem vecScanl_succ {α β : Type*} {n : ℕ} (f : β → α → β) (init : β)
    (v : Vector α n) (i : ℕ) (hi : i < n) :
    (vecScanl f init v)[i + 1] = f (vecScanl f init v)[i] v[i] := by
  induction n generalizing i with
  | zero => omega
  | succ k ih =>
    rw [vecScanl_step, Vector.getElem_push]
    by_cases hik : i < k
    · rw [dite_eq_left (by omega : i + 1 < k + 1 - 1 + 1), Vector.getElem_push,
        dite_eq_left (by omega : i < k + 1 - 1 + 1), ih v.pop i hik, Vector.getElem_pop]
    · have hik_eq : i = k := by omega
      subst hik_eq
      rw [dite_eq_right (by omega : ¬ i + 1 < i + 1 - 1 + 1), Vector.getElem_push,
        dite_eq_left (by omega : i < i + 1 - 1 + 1), Vector.back_eq_getElem,
        Vector.back_eq_getElem]
      rfl

/-- Final entry of `vecScanl` equals `Vector.foldl`. -/
theorem vecScanl_last_eq_foldl {α β : Type*} {n : ℕ} (f : β → α → β) (init : β)
    (v : Vector α n) : (vecScanl f init v)[n] = v.foldl f init := by
  induction n with
  | zero =>
    have hnil : v.toList = [] := List.eq_nil_of_length_eq_zero (by simp)
    rw [vecScanl_zero, ← Vector.foldl_toList, hnil, List.foldl_nil]
  | succ k ih =>
    rw [vecScanl_step, Vector.getElem_push, dite_eq_right (by omega : ¬ k + 1 < k + 1 - 1 + 1)]
    have hv : v.pop.push v.back = v := Vector.push_pop_back v
    calc f (vecScanl f init v.pop).back v.back
        = f (vecScanl f init v.pop)[k] v.back := by
          rw [Vector.back_eq_getElem]; rfl
      _ = f (v.pop.foldl f init) v.back := by rw [ih v.pop]
      _ = (v.pop.push v.back).foldl f init := (Vector.foldl_push).symm
      _ = v.foldl f init := by rw [hv]

private theorem vecTake_cast_succ {α : Type*} {n : ℕ} (v : Vector α (n + 1)) (k : ℕ)
    (hk : k ≤ n) : (v.take k).toList = (v.pop.take k).toList := by
  rw [Vector.toList_take, Vector.toList_take, Vector.toList_pop]
  apply List.ext_getElem
  · simp [List.length_dropLast]; omega
  · intro i hi1 hi2
    simp [List.getElem_dropLast]

/-- Closed-form prefix-take characterization of each entry of `vecScanl`. -/
theorem vecScanl_getElem_eq_foldl_take {α β : Type*} {n : ℕ} (f : β → α → β)
    (init : β) (v : Vector α n) (k : ℕ) (hk : k ≤ n) :
    (vecScanl f init v)[k] = (v.take k).foldl f init := by
  induction n generalizing k with
  | zero =>
    obtain rfl : k = 0 := by omega
    have hnil : (v.take 0).toList = [] := List.eq_nil_of_length_eq_zero (by simp)
    rw [vecScanl_zero, ← Vector.foldl_toList, hnil, List.foldl_nil]
  | succ m ih =>
    by_cases hkm : k ≤ m
    · rw [vecScanl_step, Vector.getElem_push, dite_eq_left (by omega : k < m + 1 - 1 + 1),
        ih v.pop k hkm, ← Vector.foldl_toList, ← Vector.foldl_toList, vecTake_cast_succ v k hkm]
    · obtain rfl : k = m + 1 := by omega
      rw [vecScanl_last_eq_foldl, ← Vector.foldl_toList, ← Vector.foldl_toList,
        Vector.toList_take, List.take_of_length_le (by simp)]

/-- Representation of `vecScanl` as `Vector.ofFn` of prefix folds. -/
theorem vecScanl_def {α β : Type*} {n : ℕ} (f : β → α → β) (init : β) (v : Vector α n) :
    vecScanl f init v = Vector.ofFn fun k : Fin (n + 1) ↦ (v.take k.1).foldl f init := by
  ext k hk
  rw [Vector.getElem_ofFn, vecScanl_getElem_eq_foldl_take f init v k (Nat.lt_succ_iff.mp hk)]

/-- Right-to-left prefix scan of `v : Vector α n`, folding suffixes from `init`. -/
@[expose] def vecScanr {α β : Type*} {n : ℕ} (f : α → β → β) (init : β)
    (v : Vector α n) : Vector β (n + 1) :=
  Vector.ofFn fun i : Fin (n + 1) ↦ (v.drop i.1).foldr f init

/-- Definitional unfolding of `vecScanr`. -/
theorem vecScanr_def {α β : Type*} {n : ℕ} (f : α → β → β) (init : β) (v : Vector α n) :
    vecScanr f init v = Vector.ofFn fun i : Fin (n + 1) ↦ (v.drop i.1).foldr f init := rfl

private theorem vecScanr_getElem {α β : Type*} {n : ℕ} (f : α → β → β) (init : β)
    (v : Vector α n) (i : ℕ) (hi : i ≤ n) :
    (vecScanr f init v)[i] = (v.drop i).foldr f init := by
  rw [vecScanr_def, Vector.getElem_ofFn]

/-- Final entry of `vecScanr` equals `init`. -/
@[simp] theorem vecScanr_last {α β : Type*} {n : ℕ} (f : α → β → β) (init : β)
    (v : Vector α n) : (vecScanr f init v)[n] = init := by
  have hnil : List.drop n v.toList = [] := List.drop_eq_nil_iff.mpr (by simp)
  rw [vecScanr_getElem f init v n le_rfl, ← Vector.foldr_toList, Vector.toList_drop, hnil,
    List.foldr_nil]

/-- Predecessor recurrence for `vecScanr`. -/
@[simp] theorem vecScanr_castSucc {α β : Type*} {n : ℕ} (f : α → β → β) (init : β)
    (v : Vector α n) (i : ℕ) (hi : i < n) :
    (vecScanr f init v)[i] = f v[i] (vecScanr f init v)[i + 1] := by
  rw [vecScanr_getElem f init v i hi.le, vecScanr_getElem f init v (i + 1) hi,
    ← Vector.foldr_toList, ← Vector.foldr_toList, Vector.toList_drop, Vector.toList_drop]
  have hcons : v.toList.drop i = v[i] :: v.toList.drop (i + 1) := by
    rw [List.drop_eq_getElem_cons (by simp [hi])]; rfl
  rw [hcons, List.foldr_cons]

/-- Initial entry of `vecScanr` equals `Vector.foldr`. -/
theorem vecScanr_zero_eq_foldr {α β : Type*} {n : ℕ} (f : α → β → β) (init : β)
    (v : Vector α n) : (vecScanr f init v)[0] = v.foldr f init := by
  rw [vecScanr_getElem f init v 0 (Nat.zero_le n), ← Vector.foldr_toList, Vector.toList_drop]
  simp only [List.drop_zero, Vector.foldr_toList]

/-- Exact reversal duality between `vecScanr` and `vecScanl`. -/
theorem vecScanr_eq_reverse_scanl_reverse {α β : Type*} {n : ℕ}
    (f : α → β → β) (init : β) (v : Vector α n) :
    vecScanr f init v = (vecScanl (fun b a ↦ f a b) init v.reverse).reverse := by
  ext i hi
  have hi' : i ≤ n := Nat.lt_succ_iff.mp hi
  rw [vecScanr_getElem f init v i hi', Vector.getElem_reverse,
    vecScanl_getElem_eq_foldl_take _ init v.reverse (n + 1 - 1 - i) (by omega),
    ← Vector.foldr_toList, ← Vector.foldl_toList, Vector.toList_drop,
    Vector.toList_take, Vector.toList_reverse, List.take_reverse,
    Vector.length_toList, show n - (n + 1 - 1 - i) = i by omega, List.foldl_reverse]

@[to_additive]
private theorem partialProd_last_cast {α : Type*} [Monoid α] {n : ℕ} (v : Vector α n)
    (k : ℕ) (hk : k ≤ n) :
    Fin.partialProd (fun j : Fin n ↦ v[j.1]) ⟨k, Nat.lt_succ_of_le hk⟩ =
      Fin.partialProd (fun j : Fin k ↦ v[j.1]'(Nat.lt_of_lt_of_le j.2 hk)) (Fin.last k) := by
  induction k with
  | zero =>
    rw [show (⟨0, Nat.lt_succ_of_le hk⟩ : Fin (n + 1)) = 0 from rfl,
      show (Fin.last 0 : Fin 1) = 0 from rfl, Fin.partialProd_zero, Fin.partialProd_zero]
  | succ k ih =>
    have hkn : k < n := hk
    rw [show (⟨k + 1, Nat.lt_succ_of_le hk⟩ : Fin (n + 1)) = (⟨k, hkn⟩ : Fin n).succ from rfl,
      show (Fin.last (k + 1) : Fin (k + 2)) = (Fin.last k : Fin (k + 1)).succ from rfl,
      Fin.partialProd_succ, Fin.partialProd_succ, ← Fin.partialProd_init]
    have hcast : (⟨k, hkn⟩ : Fin n).castSucc = ⟨k, Nat.lt_succ_of_le hkn.le⟩ := rfl
    rw [hcast, ih hkn.le]; rfl

/-- Over any `Monoid α`, `(vecScanl (· * ·) 1 v)[i]` equals `Fin.partialProd` up to `i`. -/
@[to_additive
  /-- Over any `AddMonoid α`, `(vecScanl (· + ·) 0 v)[i]` equals `Fin.partialSum`. -/]
theorem vecScanl_mul_eq_partialProd {α : Type*} [Monoid α] {n : ℕ} (v : Vector α n)
    (i : ℕ) (hi : i ≤ n) :
    (vecScanl (· * ·) 1 v)[i] =
      Fin.partialProd (fun j : Fin n ↦ v[j.1]) ⟨i, Nat.lt_succ_of_le hi⟩ := by
  induction i with
  | zero =>
    rw [vecScanl_zero, show (⟨0, Nat.lt_succ_of_le hi⟩ : Fin (n + 1)) = 0 from rfl,
      Fin.partialProd_zero]
  | succ i ih =>
    have hin : i < n := hi
    rw [vecScanl_succ _ 1 v i hin, ih hin.le,
      show (⟨i + 1, Nat.lt_succ_of_le hi⟩ : Fin (n + 1)) = (⟨i, hin⟩ : Fin n).succ from rfl,
      Fin.partialProd_succ]
    rfl

/-- Prefix product characterization indexed over `Fin i`. -/
@[to_additive
  /-- Prefix sum characterization indexed over `Fin i`. -/]
theorem vecScanl_mul_eq_partialProd_fin {α : Type*} [Monoid α] {n : ℕ} (v : Vector α n)
    (i : ℕ) (hi : i ≤ n) :
    (vecScanl (· * ·) 1 v)[i] =
      Fin.partialProd (fun j : Fin i ↦ v[j.1]'(Nat.lt_of_lt_of_le j.2 hi)) (Fin.last i) := by
  rw [vecScanl_mul_eq_partialProd v i hi, partialProd_last_cast v i hi]

@[to_additive]
private theorem partialProd_fin_eq_prod {α : Type*} [CommMonoid α] {k : ℕ}
    (f : Fin k → α) : Fin.partialProd f (Fin.last k) = ∏ j : Fin k, f j := by
  induction k with
  | zero => simp [Fin.partialProd_zero]
  | succ k ih =>
    rw [show (Fin.last (k + 1) : Fin (k + 2)) = (Fin.last k : Fin (k + 1)).succ from rfl,
      Fin.partialProd_succ, Fin.prod_univ_castSucc, ← Fin.partialProd_init, ih (Fin.init f)]
    rfl

/-- Over a `CommMonoid α`, `(vecScanl (· * ·) 1 v)[i]` equals `∏ j : Fin i, v[j]`. -/
@[to_additive
  /-- Over an `AddCommMonoid α`, `(vecScanl (· + ·) 0 v)[i]` equals `∑ j : Fin i, v[j]`. -/]
theorem vecScanl_mul_eq_prod {α : Type*} [CommMonoid α] {n : ℕ} (v : Vector α n)
    (i : ℕ) (hi : i ≤ n) :
    (vecScanl (· * ·) 1 v)[i] = ∏ j : Fin i, v[j.1]'(Nat.lt_of_lt_of_le j.2 hi) := by
  rw [vecScanl_mul_eq_partialProd_fin v i hi, partialProd_fin_eq_prod]

/-- Scaling property of `vecScanl` with arbitrary initial seed over `[Monoid α]`. -/
@[to_additive
  /-- Translation property of additive `vecScanl` with arbitrary initial seed. -/]
theorem vecScanl_mul_init {α : Type*} [Monoid α] {n : ℕ} (init : α) (v : Vector α n)
    (i : ℕ) (hi : i ≤ n) :
    (vecScanl (· * ·) init v)[i] = init * (vecScanl (· * ·) 1 v)[i] := by
  induction i with
  | zero => rw [vecScanl_zero, vecScanl_zero, mul_one]
  | succ i ih =>
    have hin : i < n := hi
    rw [vecScanl_succ _ init v i hin, vecScanl_succ _ 1 v i hin, ih hin.le, mul_assoc]

/-- Left-block invariance of multiplicative `vecScanl` under vector concatenation `u ++ v`. -/
@[to_additive
  /-- Left-block invariance of additive `vecScanl` under concatenation `u ++ v`. -/]
theorem vecScanl_mul_append_left {α : Type*} [Monoid α] {m k : ℕ}
    (u : Vector α m) (v : Vector α k) (i : ℕ) (hi : i ≤ m) :
    (vecScanl (· * ·) 1 (u ++ v))[i] = (vecScanl (· * ·) 1 u)[i] := by
  induction i with
  | zero => rw [vecScanl_zero, vecScanl_zero]
  | succ i ih =>
    have him : i < m := hi
    rw [vecScanl_succ _ 1 (u ++ v) i (Nat.lt_add_right k him),
      vecScanl_succ _ 1 u i him, ih him.le, Vector.getElem_append_left him]

private theorem vector_getElem_congr_idx {α : Type*} {n : ℕ} (v : Vector α n)
    {i j : ℕ} (hij : i = j) (hi : i < n) (hj : j < n) : v[i] = v[j] := by
  subst hij; rfl

/-- Right-block homomorphism of multiplicative `vecScanl` under concatenation `u ++ v`. -/
@[to_additive
  /-- Right-block homomorphism of additive `vecScanl` under concatenation `u ++ v`. -/]
theorem vecScanl_mul_append_right {α : Type*} [Monoid α] {m k : ℕ}
    (u : Vector α m) (v : Vector α k) (j : ℕ) (hj : j ≤ k) :
    (vecScanl (· * ·) 1 (u ++ v))[m + j] =
      (vecScanl (· * ·) 1 u)[m] * (vecScanl (· * ·) 1 v)[j] := by
  induction j with
  | zero =>
    rw [vector_getElem_congr_idx (vecScanl (· * ·) 1 (u ++ v)) (Nat.add_zero m)
        (Nat.lt_succ_of_le (Nat.add_le_add_left hj m)) (Nat.lt_succ_of_le (Nat.le_add_right m k)),
      vecScanl_mul_append_left u v m le_rfl, vecScanl_zero, mul_one]
  | succ j ih =>
    have hjk : j < k := hj
    rw [vector_getElem_congr_idx (vecScanl (· * ·) 1 (u ++ v)) (Nat.add_assoc m j 1).symm
        (Nat.lt_succ_of_le (Nat.add_le_add_left hj m))
        (Nat.succ_lt_succ (Nat.add_lt_add_left hjk m)),
      vecScanl_succ _ 1 (u ++ v) (m + j) (Nat.add_lt_add_left hjk m),
      ih hjk.le, vecScanl_succ _ 1 v j hjk,
      Vector.getElem_append_right (Nat.add_lt_add_left hjk m) (Nat.le_add_right m j),
      vector_getElem_congr_idx v (Nat.add_sub_cancel_left m j) (by omega) hjk, mul_assoc]

/-- Whole-vector split-append homomorphism for associative prefix scan on `u ++ v`. -/
@[to_additive
  /-- Whole-vector split-append homomorphism for additive prefix scan on `u ++ v`. -/]
theorem vecScanl_mul_append_eq {α : Type*} [Monoid α] {m k : ℕ}
    (u : Vector α m) (v : Vector α k) :
    vecScanl (· * ·) 1 (u ++ v) =
      Vector.cast (by omega) ((vecScanl (· * ·) 1 u).pop ++
        (vecScanl (· * ·) 1 v).map ((vecScanl (· * ·) 1 u)[m] * ·)) := by
  ext i hi
  rw [Vector.getElem_cast]
  by_cases him : i < m
  · rw [Vector.getElem_append_left (by omega : i < m + 1 - 1), Vector.getElem_pop,
      vecScanl_mul_append_left u v i him.le]
  · have him' : m ≤ i := Nat.le_of_not_lt him
    have him_eq : i = m + (i - m) := (Nat.add_sub_cancel' him').symm
    rw [Vector.getElem_append_right (by omega) (by omega : m + 1 - 1 ≤ i),
      Vector.getElem_map,
      vector_getElem_congr_idx (vecScanl (· * ·) 1 (u ++ v)) him_eq (by omega) (by omega),
      vecScanl_mul_append_right u v (i - m) (by omega),
      vector_getElem_congr_idx (vecScanl (· * ·) 1 v) (by omega : i - (m + 1 - 1) = i - m)
        (by omega) (by omega)]

/-- Direct equality of `vecScanl (· * ·) 1 v` with `PaperLib.Vector.exclusiveScan v`. -/
@[to_additive vecScanl_add_eq_exclusiveSum
  /-- Direct equality of `vecScanl (· + ·) 0 v` with `PaperLib.Vector.exclusiveSum v`. -/]
theorem vecScanl_eq_exclusiveScan {α : Type*} [Monoid α] {n : ℕ}
    (v : Vector α n) (i : Fin n) :
    (vecScanl (· * ·) 1 v)[i.1] = (PaperLib.Vector.exclusiveScan v)[i.1] := by
  rw [vecScanl_mul_eq_partialProd v i.1 i.2.le, PaperLib.Vector.exclusiveScan_apply v i.1 i.2]

/-- Direct equivalence between `vecScanl (· * ·) 1 v` and `PaperLib.Vector.blellochScan v`. -/
@[to_additive vecScanl_add_eq_blellochSum
  /-- Direct equivalence between `vecScanl (· + ·) 0 v` and `PaperLib.Vector.blellochSum v`. -/]
theorem vecScanl_eq_blellochScan {α : Type*} [Monoid α] {n : ℕ}
    (v : Vector α n) (i : Fin n) :
    (vecScanl (· * ·) 1 v)[i.1] = (PaperLib.Vector.blellochScan v)[i.1] := by
  rw [PaperLib.Vector.blellochScan_eq_exclusiveScan, vecScanl_eq_exclusiveScan]

/-- Whole-vector equivalence `(vecScanl (· * ·) 1 v).pop = PaperLib.Vector.blellochScan v`. -/
@[to_additive vecScanl_add_pop_eq_blellochSum
  /-- Whole-vector equivalence `(vecScanl (· + ·) 0 v).pop = PaperLib.Vector.blellochSum v`. -/]
theorem vecScanl_pop_eq_blellochScan {α : Type*} [Monoid α] {n : ℕ}
    (v : Vector α n) : (vecScanl (· * ·) 1 v).pop = PaperLib.Vector.blellochScan v := by
  ext i hi
  rw [Vector.getElem_pop]
  exact vecScanl_eq_blellochScan v ⟨i, hi⟩

@[to_additive vecTreeSumStep]
private def vecTreeScanStep {α : Type*} [Monoid α]
    (rec : ∀ {k : ℕ}, Vector α k → Vector α (k + 1)) :
    ∀ {n : ℕ}, Vector α n → Vector α (n + 1)
  | 0, _ => #v[1]
  | 1, v => #v[1, v[0]]
  | n + 2, v =>
    let m := (n + 2) / 2
    let left : Vector α m := Vector.ofFn fun i : Fin m ↦ v[i.1]'(by omega)
    let right : Vector α (n + 2 - m) :=
      Vector.ofFn fun j : Fin (n + 2 - m) ↦ v[m + j.1]'(by omega)
    let L := rec left
    let R := rec right
    Vector.cast (by omega) (L.pop ++ R.map (L[m] * ·))

@[to_additive vecTreeSumAux]
private def vecTreeScanAux {α : Type*} [Monoid α] :
    ℕ → ∀ {n : ℕ}, Vector α n → Vector α (n + 1) :=
  Nat.rec (motive := fun _ ↦ ∀ {n : ℕ}, Vector α n → Vector α (n + 1))
    (fun {_} v ↦ vecScanl (· * ·) 1 v)
    (fun _ ih {_} v ↦ vecTreeScanStep ih v)

/-- Binary-tree divide-and-conquer recursive parallel exclusive-length scan over `[Monoid α]`. -/
@[to_additive vecTreeSum
  /-- Binary-tree divide-and-conquer recursive parallel additive scan over `[AddMonoid α]`. -/]
def vecTreeScan {α : Type*} [Monoid α] {n : ℕ} (v : Vector α n) : Vector α (n + 1) :=
  vecTreeScanAux (n + 1) v

private theorem vector_split_ofFn_append {α : Type*} {n m : ℕ} (hm : m ≤ n)
    (v : Vector α n) :
    (Vector.ofFn fun i : Fin m ↦ v[i.1]'(Nat.lt_of_lt_of_le i.2 hm)) ++
      (Vector.ofFn fun j : Fin (n - m) ↦ v[m + j.1]'(by omega)) =
      Vector.cast (by omega) v := by
  ext i hi
  rw [Vector.getElem_cast]
  by_cases him : i < m
  · rw [Vector.getElem_append_left him, Vector.getElem_ofFn]
  · rw [Vector.getElem_append_right hi (Nat.le_of_not_lt him), Vector.getElem_ofFn]
    dsimp only; congr 1; omega

@[to_additive vecTreeSumAux_eq_vecScanl]
private theorem vecTreeScanAux_eq_vecScanl {α : Type*} [Monoid α] :
    ∀ (fuel : ℕ) {n : ℕ}, n < fuel → ∀ (v : Vector α n),
      vecTreeScanAux fuel v = vecScanl (· * ·) 1 v
  | 0, _, hn, _ => by omega
  | fuel + 1, 0, _, v => by
    ext i hi
    have hi0 : i = 0 := by omega
    subst hi0; rfl
  | fuel + 1, 1, _, v => by
    ext i hi
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi' | rfl
    · have hi0 : i = 0 := by omega
      subst hi0; rfl
    · rw [vecScanl_succ _ 1 v 0 (by omega), vecScanl_zero, one_mul]; rfl
  | fuel + 1, n + 2, hn, v => by
    let m := (n + 2) / 2
    have hm_le : m ≤ n + 2 := Nat.div_le_self _ 2
    have hm_fuel : m < fuel := by omega
    have hr_fuel : n + 2 - m < fuel := by omega
    let left : Vector α m := Vector.ofFn fun i : Fin m ↦ v[i.1]'(by omega)
    let right : Vector α (n + 2 - m) :=
      Vector.ofFn fun j : Fin (n + 2 - m) ↦ v[m + j.1]'(by omega)
    have hL : vecTreeScanAux fuel left = vecScanl (· * ·) 1 left :=
      vecTreeScanAux_eq_vecScanl fuel hm_fuel left
    have hR : vecTreeScanAux fuel right = vecScanl (· * ·) 1 right :=
      vecTreeScanAux_eq_vecScanl fuel hr_fuel right
    have hsplit : left ++ right = Vector.cast (by omega) v :=
      vector_split_ofFn_append hm_le v
    ext i hi
    change (Vector.cast (by omega) ((vecTreeScanAux fuel left).pop ++
      (vecTreeScanAux fuel right).map ((vecTreeScanAux fuel left)[m] * ·)))[i] =
        (vecScanl (· * ·) 1 v)[i]
    have happ := congrArg (fun x ↦ x[i]'(by omega)) (vecScanl_mul_append_eq left right)
    rw [Vector.getElem_cast] at happ
    rw [Vector.getElem_cast, hL, hR, ← happ,
      vecScanl_getElem_eq_foldl_take _ 1 _ i (by omega),
      vecScanl_getElem_eq_foldl_take _ 1 v i (Nat.lt_succ_iff.mp hi),
      hsplit, ← Vector.foldl_toList, ← Vector.foldl_toList,
      Vector.toList_take, Vector.toList_take]
    rfl

/-- The recursive binary-tree scan `vecTreeScan` equals `vecScanl (· * ·) 1 v`. -/
@[to_additive vecTreeSum_eq_vecScanl
  /-- The recursive binary-tree additive scan `vecTreeSum` equals `vecScanl (· + ·) 0 v`. -/]
theorem vecTreeScan_eq_vecScanl {α : Type*} [Monoid α] {n : ℕ}
    (v : Vector α n) : vecTreeScan v = vecScanl (· * ·) 1 v :=
  vecTreeScanAux_eq_vecScanl (n + 1) (Nat.lt_succ_self n) v

/-- Dropping the final total from `vecTreeScan v` produces `PaperLib.Vector.blellochScan v`. -/
@[to_additive vecTreeSum_pop_eq_blellochSum
  /-- Dropping the final total from `vecTreeSum v` produces `PaperLib.Vector.blellochSum v`. -/]
theorem vecTreeScan_pop_eq_blellochScan {α : Type*} [Monoid α] {n : ℕ}
    (v : Vector α n) : (vecTreeScan v).pop = PaperLib.Vector.blellochScan v := by
  rw [vecTreeScan_eq_vecScanl, vecScanl_pop_eq_blellochScan]

end PrefixScans

section CircularRotations

/-- Circular left rotation of `v : Vector α n` by `k : ℤ`:
`(vecRotateLeft k v)[i] = v[(i + k) mod n]`. -/
@[expose] def vecRotateLeft {α : Type*} {n : ℕ} (k : ℤ) (v : Vector α n) : Vector α n :=
  PaperLib.Vector.cyclicShift (-k) v

/-- Definitional unfolding of `vecRotateLeft`. -/
theorem vecRotateLeft_def {α : Type*} {n : ℕ} (k : ℤ) (v : Vector α n) :
    vecRotateLeft k v = PaperLib.Vector.cyclicShift (-k) v := rfl

/-- Coordinate evaluation of `vecRotateLeft`. -/
@[simp, grind =] theorem vecRotateLeft_getElem {α : Type*} {n : ℕ} (k : ℤ)
    (v : Vector α n) (i : ℕ) (hi : i < n) :
    (vecRotateLeft k v)[i] =
      v[(((i : ℤ) + k) % (n : ℤ)).toNat]'(by
        have hn : 0 < n := Nat.zero_lt_of_lt hi
        have h1 := Int.emod_nonneg ((i : ℤ) + k) (Int.natCast_ne_zero.mpr hn.ne')
        have h2 := Int.emod_lt_of_pos ((i : ℤ) + k) (Int.natCast_pos.mpr hn); omega) := by
  rw [vecRotateLeft_def, PaperLib.Vector.cyclicShift_apply (-k) v i hi]
  congr 1; simp [sub_neg_eq_add]

/-- Circular right rotation of `v : Vector α n` by `k : ℤ`:
`(vecRotateRight k v)[i] = v[(i - k) mod n]`. -/
@[expose] def vecRotateRight {α : Type*} {n : ℕ} (k : ℤ) (v : Vector α n) : Vector α n :=
  PaperLib.Vector.cyclicShift k v

/-- Definitional unfolding of `vecRotateRight`. -/
theorem vecRotateRight_def {α : Type*} {n : ℕ} (k : ℤ) (v : Vector α n) :
    vecRotateRight k v = PaperLib.Vector.cyclicShift k v := rfl

/-- Coordinate evaluation of `vecRotateRight`. -/
@[simp, grind =] theorem vecRotateRight_getElem {α : Type*} {n : ℕ} (k : ℤ)
    (v : Vector α n) (i : ℕ) (hi : i < n) :
    (vecRotateRight k v)[i] =
      v[(((i : ℤ) - k) % (n : ℤ)).toNat]'(by
        have hn : 0 < n := Nat.zero_lt_of_lt hi
        have h1 := Int.emod_nonneg ((i : ℤ) - k) (Int.natCast_ne_zero.mpr hn.ne')
        have h2 := Int.emod_lt_of_pos ((i : ℤ) - k) (Int.natCast_pos.mpr hn); omega) :=
  PaperLib.Vector.cyclicShift_apply k v i hi

/-- Identity action of circular left rotation by `0`. -/
@[simp] theorem vecRotateLeft_zero {α : Type*} {n : ℕ} (v : Vector α n) :
    vecRotateLeft 0 v = v := by
  rw [vecRotateLeft_def, neg_zero, PaperLib.Vector.cyclicShift_zero]

/-- Identity action of circular right rotation by `0`. -/
@[simp] theorem vecRotateRight_zero {α : Type*} {n : ℕ} (v : Vector α n) :
    vecRotateRight 0 v = v :=
  PaperLib.Vector.cyclicShift_zero v

/-- Additive `ℤ`-group action law for `vecRotateLeft`. -/
theorem vecRotateLeft_add {α : Type*} {n : ℕ} (a b : ℤ) (v : Vector α n) :
    vecRotateLeft (a + b) v = vecRotateLeft a (vecRotateLeft b v) := by
  rw [vecRotateLeft_def, neg_add, PaperLib.Vector.cyclicShift_add]; rfl

/-- Additive `ℤ`-group action law for `vecRotateRight`. -/
theorem vecRotateRight_add {α : Type*} {n : ℕ} (a b : ℤ) (v : Vector α n) :
    vecRotateRight (a + b) v = vecRotateRight a (vecRotateRight b v) :=
  PaperLib.Vector.cyclicShift_add a b v

/-- Negating the offset converts `vecRotateLeft` into `vecRotateRight`. -/
theorem vecRotateLeft_neg_eq_rotateRight {α : Type*} {n : ℕ} (k : ℤ) (v : Vector α n) :
    vecRotateLeft (-k) v = vecRotateRight k v := by
  rw [vecRotateLeft_def, neg_neg, vecRotateRight_def]

/-- Negating the offset converts `vecRotateRight` into `vecRotateLeft`. -/
theorem vecRotateRight_neg_eq_rotateLeft {α : Type*} {n : ℕ} (k : ℤ) (v : Vector α n) :
    vecRotateRight (-k) v = vecRotateLeft k v := rfl

/-- Left rotation cancels right rotation by the same integer offset. -/
@[simp] theorem vecRotateLeft_rotateRight {α : Type*} {n : ℕ} (k : ℤ) (v : Vector α n) :
    vecRotateLeft k (vecRotateRight k v) = v := by
  rw [← vecRotateLeft_neg_eq_rotateRight, ← vecRotateLeft_add, add_neg_cancel,
    vecRotateLeft_zero]

/-- Right rotation cancels left rotation by the same integer offset. -/
@[simp] theorem vecRotateRight_rotateLeft {α : Type*} {n : ℕ} (k : ℤ) (v : Vector α n) :
    vecRotateRight k (vecRotateLeft k v) = v := by
  rw [← vecRotateLeft_neg_eq_rotateRight, ← vecRotateLeft_add, neg_add_cancel,
    vecRotateLeft_zero]

/-- Periodicity of `vecRotateLeft` modulo the vector length `n`. -/
theorem vecRotateLeft_period {α : Type*} {n : ℕ} (k : ℤ) (v : Vector α n) :
    vecRotateLeft (k + n) v = vecRotateLeft k v := by
  ext i hi
  rw [vecRotateLeft_getElem _ v i hi, vecRotateLeft_getElem k v i hi]
  congr 1; simp [show (i : ℤ) + (k + (n : ℤ)) = (i : ℤ) + k + (n : ℤ) by ring]

/-- Periodicity of `vecRotateRight` modulo the vector length `n`. -/
theorem vecRotateRight_period {α : Type*} {n : ℕ} (k : ℤ) (v : Vector α n) :
    vecRotateRight (k + n) v = vecRotateRight k v := by
  ext i hi
  rw [vecRotateRight_getElem _ v i hi, vecRotateRight_getElem k v i hi]
  congr 1; simp [show (i : ℤ) - (k + (n : ℤ)) = (i : ℤ) - k - (n : ℤ) by ring]

/-- Rotating left by the full vector length `n` acts as the identity. -/
theorem vecRotateLeft_natCast_self {α : Type*} {n : ℕ} (v : Vector α n) :
    vecRotateLeft (n : ℤ) v = v := by
  rw [← zero_add (n : ℤ), vecRotateLeft_period, vecRotateLeft_zero]

/-- Equivalence on `Vector α n` induced by circular left rotation by `k : ℤ`. -/
@[expose] def vecRotateEquiv (α : Type*) (n : ℕ) (k : ℤ) : Vector α n ≃ Vector α n where
  toFun := vecRotateLeft k
  invFun := vecRotateRight k
  left_inv := vecRotateRight_rotateLeft k
  right_inv := vecRotateLeft_rotateRight k

/-- Definitional unfolding of `vecRotateEquiv`. -/
theorem vecRotateEquiv_def (α : Type*) (n : ℕ) (k : ℤ) :
    vecRotateEquiv α n k =
      { toFun := vecRotateLeft k, invFun := vecRotateRight k,
        left_inv := vecRotateRight_rotateLeft k, right_inv := vecRotateLeft_rotateRight k } :=
  rfl

/-- Forward application of `vecRotateEquiv` is `vecRotateLeft`. -/
@[simp, grind =] theorem vecRotateEquiv_apply {α : Type*} {n : ℕ} (k : ℤ)
    (v : Vector α n) : vecRotateEquiv α n k v = vecRotateLeft k v := rfl

/-- Inverse application of `vecRotateEquiv` is `vecRotateRight`. -/
@[simp, grind =] theorem vecRotateEquiv_symm_apply {α : Type*} {n : ℕ} (k : ℤ)
    (v : Vector α n) : (vecRotateEquiv α n k).symm v = vecRotateRight k v := rfl

/-- Constant vectors are invariant under circular left rotation. -/
@[simp] theorem vecRotateLeft_pure {α : Type*} (n : ℕ) (k : ℤ) (a : α) :
    vecRotateLeft k (vecPure n a) = vecPure n a := by
  ext i hi; simp

/-- Circular left rotation commutes with `Vector.map`. -/
theorem vecRotateLeft_map {α β : Type*} {n : ℕ} (k : ℤ) (f : α → β)
    (v : Vector α n) : (vecRotateLeft k v).map f = vecRotateLeft k (v.map f) := by
  ext i hi; simp

/-- Applicative equivariance of circular left rotation with respect to `vecSeq`. -/
theorem vecRotateLeft_seq {α β : Type*} {n : ℕ} (k : ℤ)
    (vf : Vector (α → β) n) (vx : Vector α n) :
    vecRotateLeft k (vecSeq vf vx) = vecSeq (vecRotateLeft k vf) (vecRotateLeft k vx) := by
  ext i hi; simp

/-- Applicative equivariance of circular left rotation with respect to `vecZipWith`. -/
theorem vecRotateLeft_zipWith {α β γ : Type*} {n : ℕ} (k : ℤ) (f : α → β → γ)
    (u : Vector α n) (v : Vector β n) :
    vecRotateLeft k (vecZipWith f u v) =
      vecZipWith f (vecRotateLeft k u) (vecRotateLeft k v) := by
  ext i hi; simp

/-- Rotating the rows of a matrix equals rotating every column after transposition. -/
theorem vecTranspose_rotateLeft_rows {α : Type*} {m n : ℕ} (k : ℤ)
    (M : Vector (Vector α n) m) :
    vecTranspose (vecRotateLeft k M) = (vecTranspose M).map (vecRotateLeft k) := by
  ext j hj i hi; simp

/-- Rotating every row of a matrix equals rotating the rows after transposition. -/
theorem vecTranspose_rotateLeft_cols {α : Type*} {m n : ℕ} (k : ℤ)
    (M : Vector (Vector α n) m) :
    vecTranspose (M.map (vecRotateLeft k)) = vecRotateLeft k (vecTranspose M) := by
  ext j hj i hi; simp

end CircularRotations

section ConcreteWitnesses

private theorem vector_applicative_transpose_witness_2x3 :
    let A : Vector (Vector ℤ 3) 2 := #v[#v[1, 2, 3], #v[4, 5, 6]]
    let B : Vector (Vector ℤ 3) 2 := #v[#v[10, 20, 30], #v[40, 50, 60]]
    vecSequence A = vecTranspose A ∧
      vecTranspose A = #v[#v[1, 4], #v[2, 5], #v[3, 6]] ∧
      vecTranspose (vecZipWith (vecZipWith (· + ·)) A B) =
        vecZipWith (vecZipWith (· + ·)) (vecTranspose A) (vecTranspose B) ∧
      vecZipWith (· * ·) #v[2, 3, 5] #v[7, 11, 13] = #v[14, 33, 65] := by
  refine ⟨vecSequence_eq_vecTranspose _, ?_, vecTranspose_zipWith (· + ·) _ _, ?_⟩ <;>
    decide

private theorem vector_scan_blelloch_tree_witness :
    let u : Vector ℕ 4 := #v[2, 3, 5, 7]
    let v : Vector ℤ 5 := #v[3, -1, 4, 2, 6]
    vecScanl (· * ·) 1 u = #v[1, 2, 6, 30, 210] ∧
      vecScanr (· * ·) 1 u = #v[210, 105, 35, 7, 1] ∧
      vecTreeScan u = vecScanl (· * ·) 1 u ∧
      (vecTreeScan u).pop = PaperLib.Vector.blellochScan u ∧
      vecTreeSum v = #v[0, 3, 2, 6, 8, 14] ∧
      (vecTreeSum v).pop = PaperLib.Vector.blellochSum v := by
  refine ⟨?_, ?_, vecTreeScan_eq_vecScanl _, vecTreeScan_pop_eq_blellochScan _,
    (vecTreeSum_eq_vecScanl _).trans (by decide), vecTreeSum_pop_eq_blellochSum _⟩ <;> decide

private theorem vector_rotate_equivariance_witness :
    let v : Vector ℤ 4 := #v[10, 20, 30, 40]
    let M : Vector (Vector ℤ 3) 2 := #v[#v[1, 2, 3], #v[4, 5, 6]]
    vecRotateLeft 1 v = #v[20, 30, 40, 10] ∧
      vecRotateRight 1 v = #v[40, 10, 20, 30] ∧
      vecRotateLeft 5 v = vecRotateLeft 1 v ∧
      vecTranspose (vecRotateLeft 1 M) = #v[#v[4, 1], #v[5, 2], #v[6, 3]] := by
  decide

end ConcreteWitnesses

end PaperLib.Data.Vector
