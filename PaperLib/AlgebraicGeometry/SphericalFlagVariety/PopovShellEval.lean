/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.SphericalFlagVariety.PopovShell

/-!
# Computable `ShellSpec` Lie Evaluator and Certificates for Exceptional Types

This module provides an `@[expose]` sparse integral representation (`ShellSpec`) of elements of
`Matrix.ShellLieAlgebra (CartanMatrix.E n)` together with exact soundness theorems for Lie
brackets, iterated adjoint actions, simply-laced root exponentials, triangular injectivity, and
negative-root cardinality lower bounds verifiable by pure kernel `decide`.

## Main declarations

- **List-vector bridge & `E_n` root pairing**: `vecOfList`, `listOfVec`, `eOrderedSign`,
  `ePairing`, `eIsRoot`, `eSign`, `vecAdd`, `vecNeg`, `vecScale`, `vecZero`, together with length
  and conversion lemmas (`vecOfList_length_getD`, `vecOfList_eq_iff`, `listOfVec_length`,
  `vecOfList_listOfVec`, `vecOfList_vecAdd`, `vecOfList_vecNeg`, `vecOfList_vecScale`,
  `vecOfList_vecZero`, `vecAdd_length`, `vecNeg_length`, `vecScale_length`, `vecZero_length`)
  and exact pairing/sign soundness (`eOrderedSign_eq`, `ePairing_eq`, `eIsRoot_eq_true_iff`,
  `eSign_eq`).
- **Sparse specification (`ShellSpec`) & operations**: `ShellSpec`, `ShellSpec.Valid`,
  `insertRoot`, `mergeRoots`, `rootSpec`, `sumRootsSpec`, `cartanSpec`, `addSpec`, `scaleSpec`,
  `rootCoeffSpec`, `bracketSpec`, `iterBracketSpec`, `expAdRootSpec`, `isZeroSpec`,
  `checkTriangular`, `checkValidRoots`, `checkNegRootsList`.
- **Validity & evaluation soundness**: `evalShellSpec`, `evalShellK`, validity preservation
  (`rootSpec_valid`, `sumRootsSpec_valid`, `cartanSpec_valid`, `addSpec_valid`, `scaleSpec_valid`,
  `bracketSpec_valid`, `iterBracketSpec_valid`, `expAdRootSpec_valid`), linear, root, and Cartan
  homomorphism lemmas (`evalShellSpec_rootSpec`, `evalShellK_rootSpec`, `evalShellK_cartanSpec`,
  `evalShellSpec_addSpec`, `evalShellK_addSpec`, `evalShellSpec_scaleSpec`,
  `evalShellK_scaleSpec`), Lie bracket and iterated adjoint soundness (`evalShellSpec_bracketSpec`,
  `evalShellK_bracketSpec`, `evalShellK_iterBracketSpec`), coordinate extraction
  (`shellBasis_repr_evalShellK_inr`), and zero-check soundness (`evalShellK_eq_zero_of_isZeroSpec`).
- **Adjoint nilpotency & truncated exponentials**: `shell_ad_root_sq_eq`,
  `shell_ad_root_cube_eq_zero`, `evalShellK_expAdRootSpec`.
- **Kernel-decidable certificates**: `injective_on_span_of_checkTriangular` (triangular
  injectivity certificate) and `shell_card_negRoots_ge_of_checkNegRootsList` (negative-root
  cardinality lower-bound certificate).
- **Non-vacuity witnesses**: concrete positive and negative `decide`-verified witnesses for
  `eIsRoot` and `ShellSpec.Valid` on `CartanMatrix.E 6`.
-/

public section

namespace TauCeti.PopovProof

universe u

open TauCeti TauCeti.DynkinType
open PaperLib.AlgebraicGeometry.SphericalFlagVariety
open scoped TensorProduct _root_.Matrix

/-! ### Computable `ShellSpec` Lie Evaluator and Certificates -/

@[expose] public section

/-- Convert a list of integers to a vector `Fin n → ℤ`, padding missing entries with `0`. -/
def vecOfList (n : ℕ) (v : List ℤ) : Fin n → ℤ :=
  fun i ↦ v.getD i.1 0

/-- Convert a vector `Fin n → ℤ` to a list of length `n`. -/
def listOfVec (n : ℕ) (v : Fin n → ℤ) : List ℤ :=
  (List.finRange n).map v

/-- Strictly lower-triangular bilinear form `orderedSignForm (CartanMatrix.E n)` on `List ℤ`. -/
def eOrderedSign (n : ℕ) (a b : List ℤ) : ℤ :=
  let t1 := if 2 < n then -(a.getD 2 0 * b.getD 0 0) else 0
  let t2 := if 3 < n then -(a.getD 3 0 * b.getD 1 0) else 0
  let t3 := ((List.range n).map fun k ↦
    if 2 ≤ k ∧ k + 1 < n then -(a.getD (k + 1) 0 * b.getD k 0) else 0).sum
  t1 + t2 + t3

/-- Symmetrized Cartan pairing `a ⬝ᵥ CartanMatrix.E n *ᵥ b` on `List ℤ`. -/
def ePairing (n : ℕ) (a b : List ℤ) : ℤ :=
  2 * ((List.range n).map fun i ↦ a.getD i 0 * b.getD i 0).sum +
    eOrderedSign n a b + eOrderedSign n b a

/-- Computable norm-two root check for `CartanMatrix.E n` (length `n` and self-pairing `2`). -/
def eIsRoot (n : ℕ) (a : List ℤ) : Bool :=
  (a.length == n) && (ePairing n a a == 2)

/-- Ordered sign `(-1) ^ (orderedSignForm (CartanMatrix.E n) a b)` in `ℤ`. -/
def eSign (n : ℕ) (a b : List ℤ) : ℤ :=
  if eOrderedSign n a b % 2 == 0 then 1 else -1

/-- Vector addition on `List ℤ` of length `n`. -/
def vecAdd (n : ℕ) (a b : List ℤ) : List ℤ :=
  (List.range n).map fun i ↦ a.getD i 0 + b.getD i 0

/-- Vector negation on `List ℤ` of length `n`. -/
def vecNeg (n : ℕ) (a : List ℤ) : List ℤ :=
  (List.range n).map fun i ↦ -a.getD i 0

/-- Scalar multiplication on `List ℤ` of length `n`. -/
def vecScale (n : ℕ) (c : ℤ) (a : List ℤ) : List ℤ :=
  (List.range n).map fun i ↦ c * a.getD i 0

/-- Zero vector of length `n`. -/
def vecZero (n : ℕ) : List ℤ :=
  List.replicate n 0

/-- Sparse integral specification of an element of `Matrix.ShellLieAlgebra (CartanMatrix.E n)`. -/
structure ShellSpec where
  /-- Cartan coordinates in the simple-coroot basis. -/
  cartan : List ℤ
  /-- Sparse list of `(root, coeff)` terms. -/
  roots : List (List ℤ × ℤ)
deriving DecidableEq, Repr

/-- Validity check: Cartan length is `n` and every root key satisfies `eIsRoot n`. -/
def ShellSpec.Valid (n : ℕ) (s : ShellSpec) : Bool :=
  (s.cartan.length == n) && s.roots.all (fun p ↦ eIsRoot n p.1)

/-- Insert `(r, c)` into a sparse root list, merging duplicates and dropping zero entries. -/
def insertRoot (r : List ℤ) (c : ℤ) : List (List ℤ × ℤ) → List (List ℤ × ℤ)
  | [] => if c == 0 then [] else [(r, c)]
  | (r', c') :: rest =>
    if r == r' then
      let s := c + c'
      if s == 0 then rest else (r', s) :: rest
    else (r', c') :: insertRoot r c rest

/-- Normalize a sparse root list by merging duplicate keys and removing zero entries. -/
def mergeRoots (l : List (List ℤ × ℤ)) : List (List ℤ × ℤ) :=
  l.foldr (fun p acc ↦ insertRoot p.1 p.2 acc) []

/-- Single root vector specification `x_a`. -/
def rootSpec (n : ℕ) (a : List ℤ) : ShellSpec :=
  ⟨vecZero n, [(a, 1)]⟩

/-- Sum of root vectors with unit coefficients. -/
def sumRootsSpec (n : ℕ) (rs : List (List ℤ)) : ShellSpec :=
  ⟨vecZero n, mergeRoots (rs.map fun r ↦ (r, 1))⟩

/-- Cartan vector specification `H_h`. -/
def cartanSpec (h : List ℤ) : ShellSpec :=
  ⟨h, []⟩

/-- Addition of two `ShellSpec` elements. -/
def addSpec (n : ℕ) (x y : ShellSpec) : ShellSpec :=
  ⟨vecAdd n x.cartan y.cartan, mergeRoots (x.roots ++ y.roots)⟩

/-- Integer scaling of a `ShellSpec` element. -/
def scaleSpec (n : ℕ) (c : ℤ) (x : ShellSpec) : ShellSpec :=
  ⟨vecScale n c x.cartan, mergeRoots (x.roots.map fun p ↦ (p.1, c * p.2))⟩

/-- Computable root coefficient of `target` in `s`. -/
def rootCoeffSpec (s : ShellSpec) (target : List ℤ) : ℤ :=
  (s.roots.map fun p ↦ if p.1 == target then p.2 else 0).sum

/-- Computable Lie bracket in `Matrix.ShellLieAlgebra (CartanMatrix.E n)`. -/
def bracketSpec (n : ℕ) (x y : ShellSpec) : ShellSpec :=
  let r1 := y.roots.map fun q ↦ (q.1, ePairing n x.cartan q.1 * q.2)
  let r2 := x.roots.map fun p ↦ (p.1, -(ePairing n y.cartan p.1 * p.2))
  let pairs := x.roots.flatMap fun p ↦ y.roots.map fun q ↦ (p, q)
  let r3 := pairs.filterMap fun ⟨p, q⟩ ↦
    let s := vecAdd n p.1 q.1
    if eIsRoot n s then some (s, p.2 * q.2 * eSign n p.1 q.1) else none
  let h := pairs.foldl (fun acc ⟨p, q⟩ ↦
    let s := vecAdd n p.1 q.1
    if s.all (· == 0) then vecAdd n acc (vecScale n (p.2 * q.2 * eSign n p.1 q.1) p.1)
    else acc) (vecZero n)
  ⟨h, mergeRoots (r1 ++ r2 ++ r3)⟩

/-- Iterated adjoint bracket `(ad W)^k x` on `ShellSpec`. -/
def iterBracketSpec (n : ℕ) : ℕ → ShellSpec → ShellSpec → ShellSpec
  | 0, _, x => x
  | k + 1, W, x => bracketSpec n W (iterBracketSpec n k W x)

/-- Exact integral simply-laced root exponential `exp(s • ad(x_a))(x)` for `s ∈ ℤ`:
`x + s • ⁅x_a, x⁆ - (s^2 * ε(a, -a) * coeff(x, -a)) • x_a`. -/
def expAdRootSpec (n : ℕ) (a : List ℤ) (s : ℤ) (x : ShellSpec) : ShellSpec :=
  let bx := bracketSpec n (rootSpec n a) x
  let na := vecNeg n a
  let quadCoeff := -(s * s * eSign n a na * rootCoeffSpec x na)
  addSpec n (addSpec n x (scaleSpec n s bx)) ⟨vecZero n, insertRoot a quadCoeff []⟩

/-- Computable zero check for a `ShellSpec` element. -/
def isZeroSpec (s : ShellSpec) : Bool :=
  s.cartan.all (· == 0) && (mergeRoots s.roots).isEmpty

/-- Check that the matrix `M[i, j] = rootCoeffSpec (imgs[j]) (ts[i])` is lower-triangular
(zero for `j > i`) with nonzero integer diagonal entries. -/
def checkTriangular (imgs : List ShellSpec) (ts : List (List ℤ)) : Bool :=
  (imgs.length == ts.length) &&
    (List.range ts.length).all fun i ↦
      let ti := ts.getD i []
      (rootCoeffSpec (imgs.getD i ⟨[], []⟩) ti != 0) &&
        (List.range imgs.length).all fun j ↦
          !(i < j) || (rootCoeffSpec (imgs.getD j ⟨[], []⟩) ti == 0)

/-- Check that a list of target roots `ts` consists of valid `E_n` roots. -/
def checkValidRoots (n : ℕ) (ts : List (List ℤ)) : Bool :=
  ts.all (eIsRoot n)

/-- Check that `rs` is a duplicate-free list of valid `E_n` roots with `r[i] < 0`. -/
def checkNegRootsList (n i : ℕ) (rs : List (List ℤ)) : Bool :=
  rs.all (fun r ↦ eIsRoot n r && decide (r.getD i 0 < 0)) && rs.Nodup

end

/-! ### Soundness of `ShellSpec` Evaluation and Certificates -/

section ShellSpecSoundness

/-- Indexing `vecOfList n v` at `i : Fin n` returns `v.getD i.1 0`. -/
@[simp]
theorem vecOfList_length_getD {n : ℕ} {v : List ℤ} {i : Fin n} :
    vecOfList n v i = v.getD i.1 0 := by rfl

/-- Two integer lists of length `n` represent the same `Fin n → ℤ` vector via `vecOfList n` if and
only if they are equal. -/
theorem vecOfList_eq_iff {n : ℕ} {a b : List ℤ} (ha : a.length = n) (hb : b.length = n) :
    vecOfList n a = vecOfList n b ↔ a = b := by
  constructor
  · intro h
    refine List.ext_getElem (ha.trans hb.symm) fun k hk1 hk2 ↦ ?_
    have hk := congrFun h ⟨k, ha ▸ hk1⟩
    simp only [vecOfList, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hk1, List.getElem?_eq_getElem hk2, Option.getD_some] at hk
    exact hk
  · intro h; rw [h]

/-- The list `listOfVec n v` has length `n`. -/
theorem listOfVec_length (n : ℕ) (v : Fin n → ℤ) : (listOfVec n v).length = n := by
  simp [listOfVec]

/-- Converting `v : Fin n → ℤ` to a list via `listOfVec n` and back via `vecOfList n` recovers
`v`. -/
theorem vecOfList_listOfVec (n : ℕ) (v : Fin n → ℤ) :
    vecOfList n (listOfVec n v) = v := by
  funext i
  simp [vecOfList, listOfVec]

/-- `vecOfList n` sends `vecAdd n a b` to pointwise addition `vecOfList n a + vecOfList n b`. -/
theorem vecOfList_vecAdd (n : ℕ) (a b : List ℤ) :
    vecOfList n (vecAdd n a b) = vecOfList n a + vecOfList n b := by
  funext i; simp [vecOfList, vecAdd]

/-- `vecOfList n` sends `vecNeg n a` to pointwise negation `-vecOfList n a`. -/
theorem vecOfList_vecNeg (n : ℕ) (a : List ℤ) :
    vecOfList n (vecNeg n a) = -vecOfList n a := by
  funext i; simp [vecOfList, vecNeg]

/-- `vecOfList n` sends `vecScale n c a` to scalar multiplication `c • vecOfList n a`. -/
theorem vecOfList_vecScale (n : ℕ) (c : ℤ) (a : List ℤ) :
    vecOfList n (vecScale n c a) = c • vecOfList n a := by
  funext i; simp [vecOfList, vecScale]

/-- `vecOfList n` sends `vecZero n` to the zero vector `0 : Fin n → ℤ`. -/
theorem vecOfList_vecZero (n : ℕ) : vecOfList n (vecZero n) = 0 := by
  funext i; simp [vecOfList, vecZero]

/-- The list `vecAdd n a b` has length `n`. -/
theorem vecAdd_length (n : ℕ) (a b : List ℤ) : (vecAdd n a b).length = n := by
  simp [vecAdd]

/-- The list `vecNeg n a` has length `n`. -/
theorem vecNeg_length (n : ℕ) (a : List ℤ) : (vecNeg n a).length = n := by
  simp [vecNeg]

/-- The list `vecScale n c a` has length `n`. -/
theorem vecScale_length (n : ℕ) (c : ℤ) (a : List ℤ) : (vecScale n c a).length = n := by
  simp [vecScale]

/-- The list `vecZero n` has length `n`. -/
theorem vecZero_length (n : ℕ) : (vecZero n).length = n := by
  simp [vecZero]

/-- Soundness of `eOrderedSign`: it equals `(CartanMatrix.E n).orderedSignForm` evaluated on
`vecOfList n a` and `vecOfList n b`. -/
theorem eOrderedSign_eq (n : ℕ) (a b : List ℤ) :
    eOrderedSign n a b =
      (CartanMatrix.E n).orderedSignForm (vecOfList n a) (vecOfList n b) := by
  rw [_root_.Matrix.orderedSignForm_apply]
  have hE : ∀ i j : Fin n,
      (if j < i then vecOfList n a i * CartanMatrix.E n i j * vecOfList n b j else 0) =
        (if i.1 = 2 ∧ j.1 = 0 then -(a.getD 2 0 * b.getD 0 0) else 0) +
        (if i.1 = 3 ∧ j.1 = 1 then -(a.getD 3 0 * b.getD 1 0) else 0) +
        (if 2 ≤ j.1 ∧ j.1 + 1 = i.1 then -(a.getD (j.1 + 1) 0 * b.getD j.1 0) else 0) := by
    intro i j
    by_cases hlt : j < i
    · have hne : i ≠ j := ne_of_gt hlt
      have hlt' : j.1 < i.1 := hlt
      simp only [hlt, ↓reduceIte, CartanMatrix.E, _root_.Matrix.of_apply, hne]
      by_cases h20 : i.1 = 2 ∧ j.1 = 0
      · have : ¬ (i.1 = 3 ∧ j.1 = 1) := by omega
        have : ¬ (2 ≤ j.1 ∧ j.1 + 1 = i.1) := by omega
        simp [h20.1, h20.2, vecOfList]
      · by_cases h31 : i.1 = 3 ∧ j.1 = 1
        · have : ¬ (2 ≤ j.1 ∧ j.1 + 1 = i.1) := by omega
          simp [h31.1, h31.2, vecOfList]
        · by_cases hstep : 2 ≤ j.1 ∧ j.1 + 1 = i.1
          · simp only [h20, h31, hstep, true_and, or_true, ↓reduceIte, add_zero, zero_add,
              vecOfList]
            ring
          · have hcond : ¬ ((i.1 = 0 ∧ j.1 = 2) ∨ (j.1 = 0 ∧ i.1 = 2) ∨
                (i.1 = 1 ∧ j.1 = 3) ∨ (j.1 = 1 ∧ i.1 = 3) ∨
                (2 ≤ i.1 ∧ i.1 + 1 = j.1) ∨ (2 ≤ j.1 ∧ j.1 + 1 = i.1)) := by omega
            simp only [hcond, ↓reduceIte, mul_zero, zero_mul]
            simp only [h20, h31, hstep, ↓reduceIte, add_zero]
    · have hge : i.1 ≤ j.1 := Nat.le_of_not_lt hlt
      have h1 : ¬ (i.1 = 2 ∧ j.1 = 0) := by omega
      have h2 : ¬ (i.1 = 3 ∧ j.1 = 1) := by omega
      have h3 : ¬ (2 ≤ j.1 ∧ j.1 + 1 = i.1) := by omega
      simp [hlt, h1, h2, h3]
  simp_rw [hE, Finset.sum_add_distrib]
  have hs1 : (∑ i : Fin n, ∑ j : Fin n,
      if i.1 = 2 ∧ j.1 = 0 then -(a.getD 2 0 * b.getD 0 0) else 0) =
      if 2 < n then -(a.getD 2 0 * b.getD 0 0) else 0 := by
    by_cases h2 : 2 < n
    · rw [Finset.sum_eq_single (⟨2, h2⟩ : Fin n)]
      · rw [Finset.sum_eq_single (⟨0, by omega⟩ : Fin n)]
        · simp [h2]
        · intro j _ hj; have : j.1 ≠ 0 := fun h ↦ hj (Fin.ext h); simp [this]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro i _ hi
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        have : i.1 ≠ 2 := fun h ↦ hi (Fin.ext h); simp [this]
      · intro h; exact absurd (Finset.mem_univ _) h
    · simp only [h2, ↓reduceIte]
      refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
      have : i.1 ≠ 2 := by omega
      simp [this]
  have hs2 : (∑ i : Fin n, ∑ j : Fin n,
      if i.1 = 3 ∧ j.1 = 1 then -(a.getD 3 0 * b.getD 1 0) else 0) =
      if 3 < n then -(a.getD 3 0 * b.getD 1 0) else 0 := by
    by_cases h3 : 3 < n
    · rw [Finset.sum_eq_single (⟨3, h3⟩ : Fin n)]
      · rw [Finset.sum_eq_single (⟨1, by omega⟩ : Fin n)]
        · simp [h3]
        · intro j _ hj; have : j.1 ≠ 1 := fun h ↦ hj (Fin.ext h); simp [this]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro i _ hi
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        have : i.1 ≠ 3 := fun h ↦ hi (Fin.ext h); simp [this]
      · intro h; exact absurd (Finset.mem_univ _) h
    · simp only [h3, ↓reduceIte]
      refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
      have : i.1 ≠ 3 := by omega
      simp [this]
  have hs3 : (∑ i : Fin n, ∑ j : Fin n,
      if 2 ≤ j.1 ∧ j.1 + 1 = i.1 then -(a.getD (j.1 + 1) 0 * b.getD j.1 0) else 0) =
      ((List.range n).map fun k ↦
        if 2 ≤ k ∧ k + 1 < n then -(a.getD (k + 1) 0 * b.getD k 0) else 0).sum := by
    rw [Finset.sum_comm]
    have hinner : ∀ j : Fin n,
        (∑ i : Fin n,
          if 2 ≤ j.1 ∧ j.1 + 1 = i.1 then -(a.getD (j.1 + 1) 0 * b.getD j.1 0) else 0) =
          if 2 ≤ j.1 ∧ j.1 + 1 < n then -(a.getD (j.1 + 1) 0 * b.getD j.1 0) else 0 := by
      intro j
      by_cases h : 2 ≤ j.1 ∧ j.1 + 1 < n
      · rw [Finset.sum_eq_single (⟨j.1 + 1, h.2⟩ : Fin n)]
        · simp [h]
        · intro i _ hi; have : j.1 + 1 ≠ i.1 := fun heq ↦ hi (Fin.ext heq.symm); simp [this]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      · simp only [h, ↓reduceIte]
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        have : ¬ (2 ≤ j.1 ∧ j.1 + 1 = i.1) := fun ⟨h1, h2⟩ ↦ h ⟨h1, h2 ▸ i.2⟩
        simp [this]
    simp_rw [hinner]
    rw [Fin.sum_univ_eq_sum_range (fun k ↦
      if 2 ≤ k ∧ k + 1 < n then -(a.getD (k + 1) 0 * b.getD k 0) else 0) n]
    have hlist : ∀ (m : ℕ) (f : ℕ → ℤ),
        ((List.range m).map f).sum = ∑ k ∈ Finset.range m, f k := by
      intro m f
      induction m with
      | zero => simp
      | succ k ih =>
        rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton,
          List.sum_singleton, Finset.sum_range_succ, ih]
    rw [hlist]
  rw [hs1, hs2, hs3]
  rfl

/-- Soundness of `ePairing`: it equals the Cartan pairing
`vecOfList n a ⬝ᵥ CartanMatrix.E n *ᵥ vecOfList n b`. -/
theorem ePairing_eq (n : ℕ) (a b : List ℤ) :
    ePairing n a b = vecOfList n a ⬝ᵥ CartanMatrix.E n *ᵥ vecOfList n b := by
  have hsym := _root_.Matrix.orderedSignForm_add_orderedSignForm_swap (CartanMatrix.E n)
    (CartanMatrix.E_isSymm n) (vecOfList n a) (vecOfList n b)
  rw [← hsym, ← eOrderedSign_eq, ← eOrderedSign_eq]
  have hdiag : (∑ i : Fin n, vecOfList n a i * CartanMatrix.E n i i * vecOfList n b i) =
      2 * ((List.range n).map fun i ↦ a.getD i 0 * b.getD i 0).sum := by
    have hlist : ((List.range n).map fun i ↦ a.getD i 0 * b.getD i 0).sum =
        ∑ i : Fin n, vecOfList n a i * vecOfList n b i := by
      simp_rw [vecOfList_length_getD]
      rw [Fin.sum_univ_eq_sum_range (fun k ↦ a.getD k 0 * b.getD k 0) n]
      clear hsym
      induction n with
      | zero => simp
      | succ m ih =>
        rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton,
          List.sum_singleton, Finset.sum_range_succ, ih]
    rw [hlist, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [CartanMatrix.E_diag]
    ring
  rw [ePairing, ← hdiag]
  ring

/-- `eIsRoot n a = true` if and only if `a` has length `n` and `vecOfList n a` lies in the
norm-two shell `(CartanMatrix.E n).normTwoShell`. -/
theorem eIsRoot_eq_true_iff (n : ℕ) (a : List ℤ) :
    eIsRoot n a = true ↔ a.length = n ∧ vecOfList n a ∈ (CartanMatrix.E n).normTwoShell := by
  simp only [eIsRoot, Bool.and_eq_true, beq_iff_eq, ePairing_eq, _root_.Matrix.mem_normTwoShell]

/-- Soundness of `eSign`: it equals the integer value of
`((CartanMatrix.E n).orderedSignForm (vecOfList n a) (vecOfList n b)).negOnePow`. -/
theorem eSign_eq (n : ℕ) (a b : List ℤ) :
    eSign n a b =
      (((CartanMatrix.E n).orderedSignForm (vecOfList n a) (vecOfList n b)).negOnePow : ℤ) := by
  rw [eSign, ← eOrderedSign_eq]
  by_cases hev : Even (eOrderedSign n a b)
  · have hm : eOrderedSign n a b % 2 = 0 := Int.even_iff.mp hev
    simp [hm, Int.negOnePow_even _ hev]
  · have hm : eOrderedSign n a b % 2 ≠ 0 := fun h ↦ hev (Int.even_iff.mpr h)
    have hodd : Odd (eOrderedSign n a b) := Int.not_even_iff_odd.mp hev
    simp [hm, Int.negOnePow_odd _ hodd]

/-- Evaluate a single `(r, c)` root term inside `Matrix.ShellLieAlgebra B`. -/
private noncomputable def evalRootTerm {n : ℕ} (B : _root_.Matrix (Fin n) (Fin n) ℤ)
    (r : List ℤ) (c : ℤ) : _root_.Matrix.ShellLieAlgebra B :=
  let _ : Decidable (vecOfList n r ∈ B.normTwoShell) := Classical.dec _
  if h : vecOfList n r ∈ B.normTwoShell then
    c • _root_.Matrix.ShellLieAlgebra.root B ⟨vecOfList n r, h⟩
  else 0

/-- Evaluate a list of root terms inside `Matrix.ShellLieAlgebra B`. -/
private noncomputable def evalRootList {n : ℕ} (B : _root_.Matrix (Fin n) (Fin n) ℤ)
    (l : List (List ℤ × ℤ)) : _root_.Matrix.ShellLieAlgebra B :=
  (l.map fun p ↦ evalRootTerm B p.1 p.2).sum

/-- Evaluate a `ShellSpec` inside `Matrix.ShellLieAlgebra B`. -/
noncomputable def evalShellSpec {n : ℕ} (B : _root_.Matrix (Fin n) (Fin n) ℤ)
    (s : ShellSpec) : _root_.Matrix.ShellLieAlgebra B :=
  _root_.Matrix.ShellLieAlgebra.cartan B (vecOfList n s.cartan) + evalRootList B s.roots

/-- Evaluate a `ShellSpec` inside `K ⊗[ℤ] Matrix.ShellLieAlgebra B`. -/
noncomputable def evalShellK (K : Type u) [Field K] {n : ℕ}
    (B : _root_.Matrix (Fin n) (Fin n) ℤ) (s : ShellSpec) :
    K ⊗[ℤ] _root_.Matrix.ShellLieAlgebra B :=
  (1 : K) ⊗ₜ[ℤ] evalShellSpec B s

private theorem evalRootTerm_zero {n : ℕ} (B : _root_.Matrix (Fin n) (Fin n) ℤ) (r : List ℤ) :
    evalRootTerm B r 0 = 0 := by
  simp [evalRootTerm]

private theorem evalRootTerm_add {n : ℕ} (B : _root_.Matrix (Fin n) (Fin n) ℤ)
    (r : List ℤ) (c₁ c₂ : ℤ) :
    evalRootTerm B r (c₁ + c₂) = evalRootTerm B r c₁ + evalRootTerm B r c₂ := by
  classical
  by_cases h : vecOfList n r ∈ B.normTwoShell
  · simp [evalRootTerm, h, add_smul]
  · simp [evalRootTerm, h]

private theorem evalRootTerm_smul {n : ℕ} (B : _root_.Matrix (Fin n) (Fin n) ℤ)
    (r : List ℤ) (c₁ c₂ : ℤ) :
    evalRootTerm B r (c₁ * c₂) = c₁ • evalRootTerm B r c₂ := by
  classical
  by_cases h : vecOfList n r ∈ B.normTwoShell
  · simp [evalRootTerm, h, mul_smul]
  · simp [evalRootTerm, h]

private theorem evalRootList_insertRoot {n : ℕ} (B : _root_.Matrix (Fin n) (Fin n) ℤ)
    (r : List ℤ) (c : ℤ) (l : List (List ℤ × ℤ)) :
    evalRootList B (insertRoot r c l) = evalRootTerm B r c + evalRootList B l := by
  induction l with
  | nil =>
    simp only [insertRoot]
    by_cases hc : c = 0
    · subst hc; simp [evalRootList, evalRootTerm_zero]
    · simp [hc, evalRootList]
  | cons p rest ih =>
    rcases p with ⟨r', c'⟩
    simp only [insertRoot]
    by_cases hrr : r = r'
    · subst hrr
      simp only [beq_self_eq_true, ↓reduceIte]
      by_cases hs : c + c' = 0
      · simp only [hs, beq_self_eq_true, ↓reduceIte, evalRootList, List.map_cons, List.sum_cons]
        rw [← add_assoc, ← evalRootTerm_add, hs, evalRootTerm_zero, zero_add]
      · simp only [beq_iff_eq, hs, ↓reduceIte, evalRootList, List.map_cons, List.sum_cons]
        rw [evalRootTerm_add, add_assoc]
    · simp only [beq_iff_eq, hrr, ↓reduceIte, evalRootList, List.map_cons, List.sum_cons]
        at ih ⊢
      rw [ih]; abel

private theorem evalRootList_mergeRoots {n : ℕ} (B : _root_.Matrix (Fin n) (Fin n) ℤ)
    (l : List (List ℤ × ℤ)) :
    evalRootList B (mergeRoots l) = evalRootList B l := by
  induction l with
  | nil => rfl
  | cons p rest ih =>
    change evalRootList B (insertRoot p.1 p.2 (mergeRoots rest)) = _
    rw [evalRootList_insertRoot, ih]
    rfl

private theorem insertRoot_all_valid (n : ℕ) (r : List ℤ) (hr : eIsRoot n r = true) (c : ℤ)
    (l : List (List ℤ × ℤ)) (hl : l.all (fun p ↦ eIsRoot n p.1) = true) :
    (insertRoot r c l).all (fun p ↦ eIsRoot n p.1) = true := by
  induction l with
  | nil =>
    simp only [insertRoot]
    split_ifs <;> simp [hr]
  | cons p rest ih =>
    rcases p with ⟨r', c'⟩
    simp only [List.all_cons, Bool.and_eq_true] at hl
    simp only [insertRoot]
    split_ifs with h1 h2
    · exact hl.2
    · simp [hl.1, hl.2]
    · simp [hl.1, ih hl.2]

private theorem mergeRoots_all_valid (n : ℕ) (l : List (List ℤ × ℤ))
    (hl : l.all (fun p ↦ eIsRoot n p.1) = true) :
    (mergeRoots l).all (fun p ↦ eIsRoot n p.1) = true := by
  induction l with
  | nil => rfl
  | cons p rest ih =>
    simp only [List.all_cons, Bool.and_eq_true] at hl
    exact insertRoot_all_valid n p.1 hl.1 p.2 _ (ih hl.2)

/-- If `a` is a valid `E_n` root, then `rootSpec n a` passes `ShellSpec.Valid n`. -/
theorem rootSpec_valid {n : ℕ} {a : List ℤ} (ha : eIsRoot n a = true) :
    (rootSpec n a).Valid n = true := by
  simp [ShellSpec.Valid, rootSpec, vecZero_length, ha]

/-- If every entry of `rs` is a valid `E_n` root, then `sumRootsSpec n rs` passes
`ShellSpec.Valid n`. -/
theorem sumRootsSpec_valid {n : ℕ} {rs : List (List ℤ)} (hrs : rs.all (eIsRoot n) = true) :
    (sumRootsSpec n rs).Valid n = true := by
  simp only [ShellSpec.Valid, sumRootsSpec, vecZero_length, beq_self_eq_true, Bool.true_and]
  refine mergeRoots_all_valid n _ ?_
  rw [List.all_map]
  exact hrs

/-- If `h` has length `n`, then `cartanSpec h` passes `ShellSpec.Valid n`. -/
theorem cartanSpec_valid {n : ℕ} {h : List ℤ} (hh : h.length = n) :
    (cartanSpec h).Valid n = true := by
  simp [ShellSpec.Valid, cartanSpec, hh]

/-- `addSpec n` preserves `ShellSpec.Valid n`. -/
theorem addSpec_valid {n : ℕ} {x y : ShellSpec} (hx : x.Valid n = true) (hy : y.Valid n = true) :
    (addSpec n x y).Valid n = true := by
  simp only [ShellSpec.Valid, Bool.and_eq_true, beq_iff_eq] at hx hy ⊢
  refine ⟨vecAdd_length n _ _, mergeRoots_all_valid n _ ?_⟩
  simp [List.all_append, hx.2, hy.2]

/-- `scaleSpec n c` preserves `ShellSpec.Valid n`. -/
theorem scaleSpec_valid {n : ℕ} (c : ℤ) {x : ShellSpec} (hx : x.Valid n = true) :
    (scaleSpec n c x).Valid n = true := by
  simp only [ShellSpec.Valid, Bool.and_eq_true, beq_iff_eq] at hx ⊢
  refine ⟨vecScale_length n _ _, mergeRoots_all_valid n _ ?_⟩
  rw [List.all_map]
  exact hx.2

/-- `bracketSpec n` preserves `ShellSpec.Valid n`. -/
theorem bracketSpec_valid {n : ℕ} {x y : ShellSpec}
    (hx : x.Valid n = true) (hy : y.Valid n = true) :
    (bracketSpec n x y).Valid n = true := by
  simp only [ShellSpec.Valid, Bool.and_eq_true, beq_iff_eq] at hx hy ⊢
  refine ⟨?_, mergeRoots_all_valid n _ ?_⟩
  · have hfold : ∀ (l : List ((List ℤ × ℤ) × (List ℤ × ℤ))) (acc : List ℤ),
        acc.length = n →
        (l.foldl (fun acc ⟨p, q⟩ ↦
          let s := vecAdd n p.1 q.1
          if s.all (· == 0) then vecAdd n acc (vecScale n (p.2 * q.2 * eSign n p.1 q.1) p.1)
          else acc) acc).length = n := by
      intro l
      induction l with
      | nil => intro acc hacc; exact hacc
      | cons pq rest ih =>
        intro acc hacc
        refine ih _ ?_
        dsimp only
        split_ifs
        · exact vecAdd_length n _ _
        · exact hacc
    exact hfold _ _ (vecZero_length n)
  · simp only [List.all_append, Bool.and_eq_true]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rw [List.all_map]; exact hy.2
    · rw [List.all_map]; exact hx.2
    · rw [List.all_eq_true]
      intro p hp
      rw [List.mem_filterMap] at hp
      obtain ⟨⟨p1, p2⟩, _, hsome⟩ := hp
      dsimp only at hsome
      split_ifs at hsome with hr
      injection hsome with heq; rw [← heq]; exact hr

/-- Iterated adjoint brackets `iterBracketSpec n k W x` preserve `ShellSpec.Valid n`. -/
theorem iterBracketSpec_valid {n : ℕ} (k : ℕ) {W x : ShellSpec}
    (hW : W.Valid n = true) (hx : x.Valid n = true) :
    (iterBracketSpec n k W x).Valid n = true := by
  induction k with
  | zero => exact hx
  | succ k ih => exact bracketSpec_valid hW ih

/-- If `a` is a valid `E_n` root and `x` passes `ShellSpec.Valid n`, then `expAdRootSpec n a s x`
passes `ShellSpec.Valid n`. -/
theorem expAdRootSpec_valid {n : ℕ} {a : List ℤ} (ha : eIsRoot n a = true) (s : ℤ)
    {x : ShellSpec} (hx : x.Valid n = true) :
    (expAdRootSpec n a s x).Valid n = true := by
  refine addSpec_valid
    (addSpec_valid hx (scaleSpec_valid s (bracketSpec_valid (rootSpec_valid ha) hx))) ?_
  simp only [ShellSpec.Valid, vecZero_length, beq_self_eq_true, Bool.true_and]
  exact insertRoot_all_valid n a ha _ [] rfl

/-- Evaluation of `rootSpec n a` inside `Matrix.ShellLieAlgebra (CartanMatrix.E n)` is the root
vector for `vecOfList n a`. -/
@[simp]
theorem evalShellSpec_rootSpec {n : ℕ} {a : List ℤ} (ha : eIsRoot n a = true) :
    evalShellSpec (CartanMatrix.E n) (rootSpec n a) =
      _root_.Matrix.ShellLieAlgebra.root (CartanMatrix.E n)
        ⟨vecOfList n a, ((eIsRoot_eq_true_iff n a).mp ha).2⟩ := by
  have hm := ((eIsRoot_eq_true_iff n a).mp ha).2
  simp [evalShellSpec, rootSpec, vecOfList_vecZero, evalRootList, evalRootTerm, hm]

/-- Base-changed evaluation of `rootSpec n a` over `K` is `shellRoot (CartanMatrix.E n) K` at
`vecOfList n a`. -/
@[simp]
theorem evalShellK_rootSpec (K : Type u) [Field K] {n : ℕ} {a : List ℤ}
    (ha : eIsRoot n a = true) :
    evalShellK K (CartanMatrix.E n) (rootSpec n a) =
      shellRoot (CartanMatrix.E n) K ⟨vecOfList n a, ((eIsRoot_eq_true_iff n a).mp ha).2⟩ := by
  simp [evalShellK, evalShellSpec_rootSpec ha, shellRoot_def]

/-- Base-changed evaluation of `cartanSpec h` over `K` is
`shellCartan (CartanMatrix.E n) K (vecOfList n h)`. -/
@[simp]
theorem evalShellK_cartanSpec (K : Type u) [Field K] {n : ℕ} (h : List ℤ) :
    evalShellK K (CartanMatrix.E n) (cartanSpec h) =
      shellCartan (CartanMatrix.E n) K (vecOfList n h) := by
  simp [evalShellK, evalShellSpec, cartanSpec, evalRootList, shellCartan_def]

/-- `evalShellSpec (CartanMatrix.E n)` sends `addSpec n x y` to the sum of evaluations. -/
@[simp]
theorem evalShellSpec_addSpec {n : ℕ} (x y : ShellSpec) :
    evalShellSpec (CartanMatrix.E n) (addSpec n x y) =
      evalShellSpec (CartanMatrix.E n) x + evalShellSpec (CartanMatrix.E n) y := by
  rw [evalShellSpec, addSpec, vecOfList_vecAdd, map_add, evalRootList_mergeRoots]
  simp only [evalShellSpec, evalRootList, List.map_append, List.sum_append]
  abel

/-- `evalShellK K (CartanMatrix.E n)` sends `addSpec n x y` to the sum of evaluations. -/
@[simp]
theorem evalShellK_addSpec (K : Type u) [Field K] {n : ℕ} (x y : ShellSpec) :
    evalShellK K (CartanMatrix.E n) (addSpec n x y) =
      evalShellK K (CartanMatrix.E n) x + evalShellK K (CartanMatrix.E n) y := by
  simp [evalShellK, evalShellSpec_addSpec, TensorProduct.tmul_add]

/-- `evalShellSpec (CartanMatrix.E n)` sends `scaleSpec n c x` to the `ℤ`-scalar multiple by
`c`. -/
@[simp]
theorem evalShellSpec_scaleSpec {n : ℕ} (c : ℤ) (x : ShellSpec) :
    evalShellSpec (CartanMatrix.E n) (scaleSpec n c x) =
      c • evalShellSpec (CartanMatrix.E n) x := by
  simp only [evalShellSpec, scaleSpec, vecOfList_vecScale, map_smul, evalRootList_mergeRoots,
    smul_add]
  congr 1
  simp only [evalRootList, List.map_map]
  induction x.roots with
  | nil => simp
  | cons p rest ih =>
    simp only [List.map_cons, Function.comp_apply, List.sum_cons, smul_add, evalRootTerm_smul, ih]

/-- `evalShellK K (CartanMatrix.E n)` sends `scaleSpec n c x` to the `K`-scalar multiple by
`(c : K)`. -/
@[simp]
theorem evalShellK_scaleSpec (K : Type u) [Field K] {n : ℕ} (c : ℤ) (x : ShellSpec) :
    evalShellK K (CartanMatrix.E n) (scaleSpec n c x) =
      (c : K) • evalShellK K (CartanMatrix.E n) x := by
  simp [evalShellK, evalShellSpec_scaleSpec, TensorProduct.tmul_smul, ← Int.cast_smul_eq_zsmul K]

private theorem evalShellSpec_bracket_list {n : ℕ}
    [Fact (CartanMatrix.E n).PosDef] [Fact (∀ i, Even (CartanMatrix.E n i i))]
    (l₁ l₂ : List (List ℤ × ℤ))
    (hl₁ : l₁.all (fun p ↦ eIsRoot n p.1) = true)
    (hl₂ : l₂.all (fun p ↦ eIsRoot n p.1) = true) :
    let pairs := l₁.flatMap fun p ↦ l₂.map fun q ↦ (p, q)
    let r3 := pairs.filterMap fun ⟨p, q⟩ ↦
      let s := vecAdd n p.1 q.1
      if eIsRoot n s then some (s, p.2 * q.2 * eSign n p.1 q.1) else none
    let h := pairs.foldl (fun acc ⟨p, q⟩ ↦
      let s := vecAdd n p.1 q.1
      if s.all (· == 0) then vecAdd n acc (vecScale n (p.2 * q.2 * eSign n p.1 q.1) p.1)
      else acc) (vecZero n)
    _root_.Matrix.ShellLieAlgebra.cartan (CartanMatrix.E n) (vecOfList n h) +
        evalRootList (CartanMatrix.E n) r3 =
      ⁅evalRootList (CartanMatrix.E n) l₁, evalRootList (CartanMatrix.E n) l₂⁆ := by
  intro pairs r3 h
  have hsingle : ∀ p q : List ℤ × ℤ, eIsRoot n p.1 = true → eIsRoot n q.1 = true →
      let s := vecAdd n p.1 q.1
      let hterm := if s.all (· == 0) then
        _root_.Matrix.ShellLieAlgebra.cartan (CartanMatrix.E n)
          (vecOfList n (vecScale n (p.2 * q.2 * eSign n p.1 q.1) p.1))
        else 0
      let rterm := if eIsRoot n s then
        evalRootTerm (CartanMatrix.E n) s (p.2 * q.2 * eSign n p.1 q.1) else 0
      hterm + rterm =
        ⁅evalRootTerm (CartanMatrix.E n) p.1 p.2, evalRootTerm (CartanMatrix.E n) q.1 q.2⁆ := by
    intro p q hp hq
    have hpm : vecOfList n p.1 ∈ (CartanMatrix.E n).normTwoShell :=
      ((eIsRoot_eq_true_iff n p.1).mp hp).2
    have hqm : vecOfList n q.1 ∈ (CartanMatrix.E n).normTwoShell :=
      ((eIsRoot_eq_true_iff n q.1).mp hq).2
    dsimp only
    simp only [evalRootTerm, hpm, hqm, ↓reduceDIte, _root_.Matrix.ShellLieAlgebra.smul_lie,
      _root_.Matrix.ShellLieAlgebra.lie_smul, _root_.Matrix.ShellLieAlgebra.root_lie_root]
    have hs_len : (vecAdd n p.1 q.1).length = n := vecAdd_length n _ _
    have hs_zero : ((vecAdd n p.1 q.1).all (· == 0) = true) ↔
        vecOfList n p.1 + vecOfList n q.1 = 0 := by
      rw [← vecOfList_vecAdd, ← vecOfList_vecZero, vecOfList_eq_iff hs_len (vecZero_length n)]
      simp only [List.all_eq_true, beq_iff_eq, vecZero]
      constructor
      · intro hall
        refine List.ext_getElem (by simp [hs_len]) fun k hk1 _ ↦ ?_
        simpa using hall _ (List.getElem_mem hk1)
      · intro heq x hx; rw [heq] at hx; exact List.eq_of_mem_replicate hx
    by_cases hm : vecOfList n p.1 + vecOfList n q.1 ∈ (CartanMatrix.E n).normTwoShell
    · have hsr : eIsRoot n (vecAdd n p.1 q.1) = true :=
        (eIsRoot_eq_true_iff n _).mpr ⟨hs_len, by rwa [vecOfList_vecAdd]⟩
      have hnz : ¬ (vecAdd n p.1 q.1).all (· == 0) = true := by
        rw [hs_zero]; exact _root_.Matrix.ne_zero_of_mem_normTwoShell hm
      have hrb := _root_.Matrix.ShellLieAlgebra.rootBracket_of_mem
        (B := CartanMatrix.E n) (a := ⟨vecOfList n p.1, hpm⟩) (b := ⟨vecOfList n q.1, hqm⟩) hm
      simp only [hnz, hsr, Bool.false_eq_true, ↓reduceIte, zero_add, vecOfList_vecAdd, hm,
        ↓reduceDIte, hrb, Units.smul_def, ← eSign_eq, smul_smul]
      congr 1
      ring
    · have hsr : eIsRoot n (vecAdd n p.1 q.1) = false := by
        by_contra hne
        have htrue : eIsRoot n (vecAdd n p.1 q.1) = true := by cases h' : eIsRoot n _ <;> simp_all
        have := ((eIsRoot_eq_true_iff n _).mp htrue).2
        rw [vecOfList_vecAdd] at this
        exact hm this
      by_cases hz : vecOfList n p.1 + vecOfList n q.1 = 0
      · have hsz : (vecAdd n p.1 q.1).all (· == 0) = true := hs_zero.mpr hz
        have hrb := _root_.Matrix.ShellLieAlgebra.rootBracket_of_add_eq_zero
          (B := CartanMatrix.E n) (a := ⟨vecOfList n p.1, hpm⟩) (b := ⟨vecOfList n q.1, hqm⟩) hz
        simp only [hsz, hsr, ↓reduceIte, Bool.false_eq_true, add_zero, vecOfList_vecScale,
          map_smul, hrb, Units.smul_def, ← eSign_eq, smul_smul]
        congr 1
        ring
      · have hsz : ¬ (vecAdd n p.1 q.1).all (· == 0) = true := fun h ↦ hz (hs_zero.mp h)
        have hrb := _root_.Matrix.ShellLieAlgebra.rootBracket_of_notMem_of_add_ne_zero
          (B := CartanMatrix.E n) (a := ⟨vecOfList n p.1, hpm⟩) (b := ⟨vecOfList n q.1, hqm⟩) hm hz
        simp only [hsz, hsr, ↓reduceIte, Bool.false_eq_true, add_zero, hrb, smul_zero]
  have hfold_eq : ∀ (ps : List ((List ℤ × ℤ) × (List ℤ × ℤ))) (acc : List ℤ),
      _root_.Matrix.ShellLieAlgebra.cartan (CartanMatrix.E n) (vecOfList n (ps.foldl
        (fun acc ⟨p, q⟩ ↦
          let s := vecAdd n p.1 q.1
          if s.all (· == 0) then vecAdd n acc (vecScale n (p.2 * q.2 * eSign n p.1 q.1) p.1)
          else acc) acc)) =
      _root_.Matrix.ShellLieAlgebra.cartan (CartanMatrix.E n) (vecOfList n acc) +
        (ps.map fun ⟨p, q⟩ ↦
          if (vecAdd n p.1 q.1).all (· == 0) then
            _root_.Matrix.ShellLieAlgebra.cartan (CartanMatrix.E n)
              (vecOfList n (vecScale n (p.2 * q.2 * eSign n p.1 q.1) p.1))
          else 0).sum := by
    intro ps
    induction ps with
    | nil => intro acc; simp
    | cons pq rest ih =>
      intro acc
      rcases pq with ⟨p, q⟩
      simp only [List.foldl_cons, List.map_cons, List.sum_cons]
      rw [ih]
      split_ifs
      · rw [vecOfList_vecAdd, map_add, add_assoc]
      · rw [zero_add]
  have hfm_eq : ∀ (ps : List ((List ℤ × ℤ) × (List ℤ × ℤ))),
      evalRootList (CartanMatrix.E n) (ps.filterMap fun ⟨p, q⟩ ↦
        let s := vecAdd n p.1 q.1
        if eIsRoot n s then some (s, p.2 * q.2 * eSign n p.1 q.1) else none) =
      (ps.map fun ⟨p, q⟩ ↦
        if eIsRoot n (vecAdd n p.1 q.1) then
          evalRootTerm (CartanMatrix.E n) (vecAdd n p.1 q.1) (p.2 * q.2 * eSign n p.1 q.1)
        else 0).sum := by
    intro ps
    induction ps with
    | nil => simp [evalRootList]
    | cons pq rest ih =>
      rcases pq with ⟨p, q⟩
      simp only [List.filterMap_cons, List.map_cons, List.sum_cons]
      split_ifs
      · simp only [evalRootList, List.map_cons, List.sum_cons] at ih ⊢
        rw [ih]
      · rw [zero_add]; exact ih
  rw [hfold_eq pairs (vecZero n), vecOfList_vecZero, map_zero, zero_add, hfm_eq pairs]
  have hsum_add : ∀ (l : List ((List ℤ × ℤ) × (List ℤ × ℤ)))
      (f g : ((List ℤ × ℤ) × (List ℤ × ℤ)) → _root_.Matrix.ShellLieAlgebra (CartanMatrix.E n)),
      (l.map f).sum + (l.map g).sum = (l.map fun a ↦ f a + g a).sum := by
    intro l f g
    induction l with
    | nil => simp
    | cons a rest ih => simp only [List.map_cons, List.sum_cons]; rw [← ih]; abel
  have hcomb := hsum_add pairs
    (fun ⟨p, q⟩ ↦ if (vecAdd n p.1 q.1).all (· == 0) then
      _root_.Matrix.ShellLieAlgebra.cartan (CartanMatrix.E n)
        (vecOfList n (vecScale n (p.2 * q.2 * eSign n p.1 q.1) p.1)) else 0)
    (fun ⟨p, q⟩ ↦ if eIsRoot n (vecAdd n p.1 q.1) then
      evalRootTerm (CartanMatrix.E n) (vecAdd n p.1 q.1) (p.2 * q.2 * eSign n p.1 q.1)
    else 0)
  rw [hcomb]
  have hmem_pairs : ∀ pq ∈ pairs, eIsRoot n pq.1.1 = true ∧ eIsRoot n pq.2.1 = true := by
    intro pq hpq
    simp only [pairs, List.mem_flatMap, List.mem_map] at hpq
    obtain ⟨p, hp, q, hq, rfl⟩ := hpq
    exact ⟨(List.all_eq_true.mp hl₁) p hp, (List.all_eq_true.mp hl₂) q hq⟩
  have hcongr : (pairs.map fun ⟨p, q⟩ ↦
      (if (vecAdd n p.1 q.1).all (· == 0) then
        _root_.Matrix.ShellLieAlgebra.cartan (CartanMatrix.E n)
          (vecOfList n (vecScale n (p.2 * q.2 * eSign n p.1 q.1) p.1)) else 0) +
      (if eIsRoot n (vecAdd n p.1 q.1) then
        evalRootTerm (CartanMatrix.E n) (vecAdd n p.1 q.1) (p.2 * q.2 * eSign n p.1 q.1)
      else 0)) =
      pairs.map fun ⟨p, q⟩ ↦
        ⁅evalRootTerm (CartanMatrix.E n) p.1 p.2, evalRootTerm (CartanMatrix.E n) q.1 q.2⁆ := by
    refine List.map_congr_left fun pq hpq ↦ ?_
    obtain ⟨hp, hq⟩ := hmem_pairs pq hpq
    exact hsingle pq.1 pq.2 hp hq
  rw [hcongr]
  dsimp only [pairs]
  clear hcongr hcomb hmem_pairs hfold_eq hfm_eq hsingle hl₁ hl₂ r3 h pairs
  induction l₁ with
  | nil => simp [evalRootList]
  | cons p rest ih =>
    simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_map,
      evalRootList, List.map_cons, List.sum_cons, _root_.Matrix.ShellLieAlgebra.add_lie] at ih ⊢
    rw [ih]
    congr 1
    clear ih rest
    induction l₂ with
    | nil => simp
    | cons q rest2 ih2 =>
      simp only [List.map_cons, Function.comp_apply, List.sum_cons,
        _root_.Matrix.ShellLieAlgebra.lie_add, ih2]

/-- Soundness of `bracketSpec` in `Matrix.ShellLieAlgebra (CartanMatrix.E n)`. -/
theorem evalShellSpec_bracketSpec {n : ℕ}
    [Fact (CartanMatrix.E n).PosDef] [Fact (∀ i, Even (CartanMatrix.E n i i))]
    {x y : ShellSpec} (hx : x.Valid n = true) (hy : y.Valid n = true) :
    evalShellSpec (CartanMatrix.E n) (bracketSpec n x y) =
      ⁅evalShellSpec (CartanMatrix.E n) x, evalShellSpec (CartanMatrix.E n) y⁆ := by
  simp only [ShellSpec.Valid, Bool.and_eq_true, beq_iff_eq] at hx hy
  have h1 : evalRootList (CartanMatrix.E n)
        (y.roots.map fun q ↦ (q.1, ePairing n x.cartan q.1 * q.2)) =
      ⁅_root_.Matrix.ShellLieAlgebra.cartan (CartanMatrix.E n) (vecOfList n x.cartan),
        evalRootList (CartanMatrix.E n) y.roots⁆ := by
    suffices ∀ l : List (List ℤ × ℤ), l.all (fun q ↦ eIsRoot n q.1) = true →
        evalRootList (CartanMatrix.E n) (l.map fun q ↦ (q.1, ePairing n x.cartan q.1 * q.2)) =
          ⁅_root_.Matrix.ShellLieAlgebra.cartan (CartanMatrix.E n) (vecOfList n x.cartan),
            evalRootList (CartanMatrix.E n) l⁆ from this y.roots hy.2
    intro l
    induction l with
    | nil => intro _; simp [evalRootList]
    | cons q rest ih =>
      intro hl
      simp only [List.all_cons, Bool.and_eq_true] at hl
      have hqm : vecOfList n q.1 ∈ (CartanMatrix.E n).normTwoShell :=
        ((eIsRoot_eq_true_iff n q.1).mp hl.1).2
      simp only [evalRootList, evalRootTerm] at ih
      simp only [List.map_cons, evalRootList, List.sum_cons, _root_.Matrix.ShellLieAlgebra.lie_add,
        evalRootTerm, hqm, ↓reduceDIte, _root_.Matrix.ShellLieAlgebra.lie_smul,
        _root_.Matrix.ShellLieAlgebra.cartan_lie_root, ← ePairing_eq, mul_smul]
      rw [← ih hl.2, smul_comm]
  have h2 : evalRootList (CartanMatrix.E n)
        (x.roots.map fun p ↦ (p.1, -(ePairing n y.cartan p.1 * p.2))) =
      ⁅evalRootList (CartanMatrix.E n) x.roots,
        _root_.Matrix.ShellLieAlgebra.cartan (CartanMatrix.E n) (vecOfList n y.cartan)⁆ := by
    suffices ∀ l : List (List ℤ × ℤ), l.all (fun p ↦ eIsRoot n p.1) = true →
        evalRootList (CartanMatrix.E n) (l.map fun p ↦ (p.1, -(ePairing n y.cartan p.1 * p.2))) =
          ⁅evalRootList (CartanMatrix.E n) l,
            _root_.Matrix.ShellLieAlgebra.cartan (CartanMatrix.E n) (vecOfList n y.cartan)⁆ from
      this x.roots hx.2
    intro l
    induction l with
    | nil => intro _; simp [evalRootList]
    | cons p rest ih =>
      intro hl
      simp only [List.all_cons, Bool.and_eq_true] at hl
      have hpm : vecOfList n p.1 ∈ (CartanMatrix.E n).normTwoShell :=
        ((eIsRoot_eq_true_iff n p.1).mp hl.1).2
      simp only [evalRootList, evalRootTerm] at ih
      simp only [List.map_cons, evalRootList, List.sum_cons, _root_.Matrix.ShellLieAlgebra.add_lie,
        evalRootTerm, hpm, ↓reduceDIte, _root_.Matrix.ShellLieAlgebra.smul_lie,
        _root_.Matrix.ShellLieAlgebra.root_lie_cartan, ← ePairing_eq, neg_smul, mul_smul]
      rw [← ih hl.2, smul_neg, smul_comm]
  have h3 := evalShellSpec_bracket_list x.roots y.roots hx.2 hy.2
  dsimp only [evalShellSpec, bracketSpec]
  rw [evalRootList_mergeRoots, evalRootList, List.map_append, List.map_append, List.sum_append,
    List.sum_append]
  change _root_.Matrix.ShellLieAlgebra.cartan (CartanMatrix.E n) _ +
      (evalRootList (CartanMatrix.E n) _ + evalRootList (CartanMatrix.E n) _ +
        evalRootList (CartanMatrix.E n) _) =
    ⁅_root_.Matrix.ShellLieAlgebra.cartan (CartanMatrix.E n) (vecOfList n x.cartan) +
        evalRootList (CartanMatrix.E n) x.roots,
      _root_.Matrix.ShellLieAlgebra.cartan (CartanMatrix.E n) (vecOfList n y.cartan) +
        evalRootList (CartanMatrix.E n) y.roots⁆
  rw [_root_.Matrix.ShellLieAlgebra.add_lie, _root_.Matrix.ShellLieAlgebra.lie_add,
    _root_.Matrix.ShellLieAlgebra.lie_add, _root_.Matrix.ShellLieAlgebra.cartan_lie_cartan,
    zero_add, ← h1, ← h2, ← h3]
  abel

/-- Soundness of `bracketSpec` after base change to
`K ⊗[ℤ] Matrix.ShellLieAlgebra (CartanMatrix.E n)`. -/
theorem evalShellK_bracketSpec (K : Type u) [Field K] {n : ℕ}
    [Fact (CartanMatrix.E n).PosDef] [Fact (∀ i, Even (CartanMatrix.E n i i))]
    {x y : ShellSpec} (hx : x.Valid n = true) (hy : y.Valid n = true) :
    evalShellK K (CartanMatrix.E n) (bracketSpec n x y) =
      ⁅evalShellK K (CartanMatrix.E n) x, evalShellK K (CartanMatrix.E n) y⁆ := by
  simp [evalShellK, evalShellSpec_bracketSpec hx hy, LieAlgebra.ExtendScalars.bracket_tmul]

/-- Soundness of `iterBracketSpec`: evaluating `iterBracketSpec n k W x` over `K` agrees with
the `k`-th iterate of `LieAlgebra.ad K _ (evalShellK K (CartanMatrix.E n) W)` on `x`. -/
theorem evalShellK_iterBracketSpec (K : Type u) [Field K] {n : ℕ}
    [Fact (CartanMatrix.E n).PosDef] [Fact (∀ i, Even (CartanMatrix.E n i i))]
    (k : ℕ) {W x : ShellSpec} (hW : W.Valid n = true) (hx : x.Valid n = true) :
    evalShellK K (CartanMatrix.E n) (iterBracketSpec n k W x) =
      (LieAlgebra.ad K _ (evalShellK K (CartanMatrix.E n) W) ^ k)
        (evalShellK K (CartanMatrix.E n) x) := by
  induction k with
  | zero => simp [iterBracketSpec]
  | succ k ih =>
    rw [iterBracketSpec, evalShellK_bracketSpec K hW (iterBracketSpec_valid k hW hx), ih,
      pow_succ', mul_apply_eq_comp]
    rfl

/-- Coordinate extraction of `evalShellK` on a valid root `t` equals `(rootCoeffSpec s t : K)`. -/
theorem shellBasis_repr_evalShellK_inr (K : Type u) [Field K] {n : ℕ}
    {s : ShellSpec} (hs : s.Valid n = true) {t : List ℤ} (ht : eIsRoot n t = true) :
    (shellBasis (CartanMatrix.E n) K).repr (evalShellK K (CartanMatrix.E n) s)
        (.inr ⟨vecOfList n t, ((eIsRoot_eq_true_iff n t).mp ht).2⟩) =
      (rootCoeffSpec s t : K) := by
  let target : (CartanMatrix.E n).normTwoShell :=
    ⟨vecOfList n t, ((eIsRoot_eq_true_iff n t).mp ht).2⟩
  have ht_len : t.length = n := ((eIsRoot_eq_true_iff n t).mp ht).1
  simp only [ShellSpec.Valid, Bool.and_eq_true, beq_iff_eq] at hs
  have h1 : evalShellK K (CartanMatrix.E n) s =
      shellCartan (CartanMatrix.E n) K (vecOfList n s.cartan) +
      (1 : K) ⊗ₜ[ℤ] evalRootList (CartanMatrix.E n) s.roots := by
    simp [evalShellK, evalShellSpec, shellCartan_def, TensorProduct.tmul_add]
  rw [h1, map_add, Finsupp.add_apply, shellBasis_repr_shellCartan_inr, zero_add]
  have hlist : ∀ l : List (List ℤ × ℤ), l.all (fun p ↦ eIsRoot n p.1) = true →
      (shellBasis (CartanMatrix.E n) K).repr
          ((1 : K) ⊗ₜ[ℤ] evalRootList (CartanMatrix.E n) l) (.inr target) =
        (((l.map fun p ↦ if p.1 == t then p.2 else 0).sum : ℤ) : K) := by
    intro l
    induction l with
    | nil => simp [evalRootList]
    | cons p rest ih =>
      intro hl
      simp only [List.all_cons, Bool.and_eq_true] at hl
      have hp_len : p.1.length = n := ((eIsRoot_eq_true_iff n p.1).mp hl.1).1
      have hp_mem : vecOfList n p.1 ∈ (CartanMatrix.E n).normTwoShell :=
        ((eIsRoot_eq_true_iff n p.1).mp hl.1).2
      have hcons : evalRootList (CartanMatrix.E n) (p :: rest) =
          evalRootTerm (CartanMatrix.E n) p.1 p.2 + evalRootList (CartanMatrix.E n) rest := rfl
      rw [hcons, TensorProduct.tmul_add, map_add, Finsupp.add_apply, ih hl.2]
      simp only [List.map_cons, List.sum_cons, Int.cast_add]
      congr 1
      simp only [evalRootTerm, hp_mem, ↓reduceDIte, TensorProduct.tmul_smul,
        ← Int.cast_smul_eq_zsmul K, map_smul, Finsupp.smul_apply, smul_eq_mul, ← shellRoot_def]
      rw [shellBasis_repr_shellRoot_inr]
      have heq_iff : (⟨vecOfList n p.1, hp_mem⟩ : (CartanMatrix.E n).normTwoShell) = target ↔
          p.1 = t := by
        rw [Subtype.ext_iff]
        exact vecOfList_eq_iff hp_len ht_len
      by_cases hpt : p.1 = t
      · rw [heq_iff.mpr hpt]; simp [hpt]
      · have hne := mt heq_iff.mp hpt
        simp only [hne, hpt, beq_iff_eq, ↓reduceIte, mul_zero, Int.cast_zero]
  exact hlist s.roots hs.2

/-- Soundness of `isZeroSpec`: if `s.Valid n = true` and `isZeroSpec s = true`, then
`evalShellK K (CartanMatrix.E n) s = 0`. -/
theorem evalShellK_eq_zero_of_isZeroSpec (K : Type u) [Field K] {n : ℕ}
    {s : ShellSpec} (hs : s.Valid n = true) (hz : isZeroSpec s = true) :
    evalShellK K (CartanMatrix.E n) s = 0 := by
  simp only [ShellSpec.Valid, isZeroSpec, Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff] at hs hz
  have hcart : vecOfList n s.cartan = 0 := by
    rw [← vecOfList_vecZero, vecOfList_eq_iff hs.1 (vecZero_length n)]
    refine List.ext_getElem (by simp [hs.1, vecZero]) fun k hk1 _ ↦ ?_
    simpa [vecZero] using (List.all_eq_true.mp hz.1) _ (List.getElem_mem hk1)
  have hroot : evalRootList (CartanMatrix.E n) s.roots = 0 := by
    rw [← evalRootList_mergeRoots, hz.2]; rfl
  simp [evalShellK, evalShellSpec, hcart, hroot]

/-- Quadratic adjoint formula in `K ⊗[ℤ] Matrix.ShellLieAlgebra B` for positive-definite `B`
with even diagonal: `⁅x_a, ⁅x_a, x⁆⁆ = (-2 * ε(a, -a) * coeff(x, -a)) • x_a`. -/
theorem shell_ad_root_sq_eq {n : ℕ} (B : _root_.Matrix (Fin n) (Fin n) ℤ)
    [hB : Fact B.PosDef] [hev : Fact (∀ i, Even (B i i))]
    (K : Type u) [Field K] (a : B.normTwoShell)
    (x : K ⊗[ℤ] _root_.Matrix.ShellLieAlgebra B) :
    ⁅shellRoot B K a, ⁅shellRoot B K a, x⁆⁆ =
      (-2 * ((B.orderedSignForm a.1 (-a.1)).negOnePow : ℤ) : K) •
        ((shellBasis B K).repr x (.inr ⟨-a.1, _root_.Matrix.neg_mem_normTwoShell.mpr a.2⟩) •
          shellRoot B K a) := by
  let na : B.normTwoShell := ⟨-a.1, _root_.Matrix.neg_mem_normTwoShell.mpr a.2⟩
  have hS := hB.out.isHermitian.isSymm
  have hbasis : ∀ idx : Fin n ⊕ B.normTwoShell,
      ⁅shellRoot B K a, ⁅shellRoot B K a, shellBasis B K idx⁆⁆ =
        if idx = .inr na then
          (-2 * ((B.orderedSignForm a.1 (-a.1)).negOnePow : ℤ) : K) • shellRoot B K a
        else 0 := by
    intro idx
    cases idx with
    | inl j =>
      simp only [reduceCtorEq, ↓reduceIte, shellBasis_inl, ← shellCartan_def]
      rw [← lie_skew (shellRoot B K a) (shellCartan B K _), shellCartan_lie_shellRoot, lie_neg,
        lie_smul, lie_self, smul_zero, neg_zero]
    | inr c =>
      simp only [shellBasis_inr, ← shellRoot_def]
      by_cases hca : c = na
      · subst hca
        simp only [↓reduceIte, shellRoot_lie_shellRoot]
        have hsum0 : (a : Fin n → ℤ) + na.1 = 0 := add_neg_cancel _
        rw [_root_.Matrix.ShellLieAlgebra.rootBracket_of_add_eq_zero hsum0, Units.smul_def,
          TensorProduct.tmul_smul, ← Int.cast_smul_eq_zsmul K, lie_smul, ← shellCartan_def]
        rw [← lie_skew (shellRoot B K a) (shellCartan B K a.1), shellCartan_lie_shellRoot,
          _root_.Matrix.mem_normTwoShell.mp a.2, smul_neg, smul_smul, ← neg_smul]
        have hna_val : na.1 = -a.1 := rfl
        rw [hna_val]
        congr 1; push_cast; ring
      · have hne_idx : (Sum.inr c : Fin n ⊕ B.normTwoShell) ≠ .inr na :=
          fun h ↦ hca (Sum.inr.inj h)
        simp only [hne_idx, ↓reduceIte]
        have hab : (a : Fin n → ℤ) + c.1 ≠ 0 := fun h ↦
          hca (Subtype.ext (eq_neg_of_add_eq_zero_right h))
        have hserre := _root_.Matrix.ShellLieAlgebra.ad_root_pow_lie_root hB.out hev.out hab
        by_cases heq : a = c
        · subst heq; rw [lie_self, lie_zero]
        · have hle := hB.out.dotProduct_mulVec_le_one a.2 c.2 (Subtype.coe_injective.ne heq)
          have hge := hB.out.neg_one_le_dotProduct_mulVec a.2 c.2 fun h ↦
            hab (by rw [h, neg_add_cancel])
          rcases (by omega : 0 ≤ (a : Fin n → ℤ) ⬝ᵥ B *ᵥ c.1 ∨
              (a : Fin n → ℤ) ⬝ᵥ B *ᵥ c.1 = -1) with hp | hp
          · rw [shellRoot_lie_shellRoot,
              _root_.Matrix.ShellLieAlgebra.rootBracket_eq_zero_of_nonneg hS hp,
              TensorProduct.tmul_zero, lie_zero]
          · rw [hp, neg_neg, Int.toNat_one, pow_one, LieAlgebra.ad_apply] at hserre
            rw [shellRoot_def, shellRoot_def]
            simp only [LieAlgebra.ExtendScalars.bracket_tmul, one_mul, hserre,
              TensorProduct.tmul_zero]
  conv_lhs => rw [← shellBasis_sum_repr B K x]
  simp_rw [lie_sum, lie_smul, hbasis]
  simp only [smul_ite, smul_zero]
  by_cases hmem : Sum.inr na ∈ ((shellBasis B K).repr x).support
  · rw [Finset.sum_eq_single (.inr na)]
    · simp only [↓reduceIte]; exact smul_comm _ _ _
    · intro idx _ hne; simp only [hne, ↓reduceIte]
    · intro hnot; exact absurd hmem hnot
  · have h0 : (shellBasis B K).repr x (.inr na) = 0 := Finsupp.notMem_support_iff.mp hmem
    rw [h0, zero_smul, smul_zero]
    refine Finset.sum_eq_zero fun idx hidx ↦ ?_
    have hne : idx ≠ .inr na := fun heq ↦ hmem (heq ▸ hidx)
    simp only [hne, ↓reduceIte]

/-- Cubic nilpotency of root vectors: in `K ⊗[ℤ] Matrix.ShellLieAlgebra B` for positive-definite
`B` with even diagonal, `⁅x_a, ⁅x_a, ⁅x_a, x⁆⁆⁆ = 0`. -/
theorem shell_ad_root_cube_eq_zero {n : ℕ} (B : _root_.Matrix (Fin n) (Fin n) ℤ)
    [Fact B.PosDef] [Fact (∀ i, Even (B i i))]
    (K : Type u) [Field K] (a : B.normTwoShell)
    (x : K ⊗[ℤ] _root_.Matrix.ShellLieAlgebra B) :
    ⁅shellRoot B K a, ⁅shellRoot B K a, ⁅shellRoot B K a, x⁆⁆⁆ = 0 := by
  rw [shell_ad_root_sq_eq B K a x, lie_smul, lie_smul, lie_self, smul_zero, smul_zero]

/-- Soundness of `expAdRootSpec` over `K` of characteristic `0` for `CartanMatrix.E n`:
`evalShellK K (CartanMatrix.E n) (expAdRootSpec n a s x)` equals the truncated degree-`2`
exponential `x + s • ⁅x_a, x⁆ + (2⁻¹) • (s • ⁅x_a, s • ⁅x_a, x⁆⁆)`. -/
theorem evalShellK_expAdRootSpec (K : Type u) [Field K] [CharZero K] {n : ℕ}
    [Fact (CartanMatrix.E n).PosDef] [Fact (∀ i, Even (CartanMatrix.E n i i))]
    {a : List ℤ} (ha : eIsRoot n a = true) (s : ℤ)
    {x : ShellSpec} (hx : x.Valid n = true) :
    let B := CartanMatrix.E n
    let ra : B.normTwoShell := ⟨vecOfList n a, ((eIsRoot_eq_true_iff n a).mp ha).2⟩
    let xv := evalShellK K B x
    evalShellK K B (expAdRootSpec n a s x) =
      xv + (s : K) • ⁅shellRoot B K ra, xv⁆ +
        (2⁻¹ : K) • ((s : K) •
          ⁅shellRoot B K ra, (s : K) • ⁅shellRoot B K ra, xv⁆⁆) := by
  intro B ra xv
  dsimp only [B, ra, xv]
  let ra' : (CartanMatrix.E n).normTwoShell :=
    ⟨vecOfList n a, ((eIsRoot_eq_true_iff n a).mp ha).2⟩
  let na : List ℤ := vecNeg n a
  have hna : eIsRoot n na = true := by
    rw [eIsRoot_eq_true_iff]
    refine ⟨vecNeg_length n a, ?_⟩
    rw [vecOfList_vecNeg]
    exact _root_.Matrix.neg_mem_normTwoShell.mpr ra'.2
  have hna_sub : (⟨vecOfList n na, ((eIsRoot_eq_true_iff n na).mp hna).2⟩ :
      (CartanMatrix.E n).normTwoShell) =
      ⟨-ra'.1, _root_.Matrix.neg_mem_normTwoShell.mpr ra'.2⟩ :=
    Subtype.ext (vecOfList_vecNeg n a)
  rw [expAdRootSpec, evalShellK_addSpec, evalShellK_addSpec, evalShellK_scaleSpec,
    evalShellK_bracketSpec K (rootSpec_valid ha) hx, evalShellK_rootSpec K ha]
  congr 1
  rw [lie_smul, smul_smul, shell_ad_root_sq_eq (CartanMatrix.E n) K ra' _, smul_smul, smul_smul,
    smul_smul]
  have hcoeff : (shellBasis (CartanMatrix.E n) K).repr (evalShellK K (CartanMatrix.E n) x)
      (.inr ⟨-ra'.1, _root_.Matrix.neg_mem_normTwoShell.mpr ra'.2⟩) =
      (rootCoeffSpec x na : K) := by
    rw [← hna_sub]
    exact shellBasis_repr_evalShellK_inr K hx hna
  have hsign : (((CartanMatrix.E n).orderedSignForm ra'.1 (-ra'.1)).negOnePow : ℤ) =
      eSign n a na := by
    rw [eSign_eq, show vecOfList n na = -ra'.1 from vecOfList_vecNeg n a]
  rw [hcoeff, hsign]
  have hterm : evalShellK K (CartanMatrix.E n)
      ⟨vecZero n, insertRoot a (-(s * s * eSign n a na * rootCoeffSpec x na)) []⟩ =
      (-(s * s * eSign n a na * rootCoeffSpec x na : ℤ) : K) •
        shellRoot (CartanMatrix.E n) K ra' := by
    have ham : vecOfList n a ∈ (CartanMatrix.E n).normTwoShell := ra'.2
    rw [evalShellK, evalShellSpec, vecOfList_vecZero, map_zero, zero_add, evalRootList_insertRoot]
    simp only [evalRootList, List.map_nil, List.sum_nil, add_zero, evalRootTerm, ham, ↓reduceDIte,
      TensorProduct.tmul_smul, ← Int.cast_smul_eq_zsmul K, shellRoot_def, Int.cast_neg]
    rfl
  rw [hterm]
  congr 1
  have h2 : (2 : K) ≠ 0 := two_ne_zero
  push_cast
  field_simp

/-- **Triangular Injectivity Certificate**: over a field `K` of characteristic `0`, if `imgs` are
valid `ShellSpec` elements, `ts` are valid `E_n` roots, `checkTriangular imgs ts = true`, and
`f (xs[k]) = evalShellK K (CartanMatrix.E n) (imgs[k])`, then any `K`-linear relation
`f (∑ k, c k • xs[k]) = 0` forces `c k = 0` for all `k`. -/
theorem injective_on_span_of_checkTriangular (K : Type u) [Field K] [CharZero K] {n : ℕ}
    {M : Type*} [AddCommGroup M] [Module K M]
    (f : M →ₗ[K] (K ⊗[ℤ] _root_.Matrix.ShellLieAlgebra (CartanMatrix.E n)))
    (xs : List M) (imgs : List ShellSpec) (ts : List (List ℤ))
    (hxs : xs.length = ts.length)
    (hvalid_imgs : imgs.all (ShellSpec.Valid n) = true)
    (hvalid_ts : checkValidRoots n ts = true)
    (hcheck : checkTriangular imgs ts = true)
    (himg : ∀ k : Fin ts.length,
      f (xs.get ⟨k.1, by omega⟩) =
        evalShellK K (CartanMatrix.E n) (imgs.getD k.1 ⟨[], []⟩))
    (c : Fin ts.length → K)
    (h0 : f (∑ k : Fin ts.length, c k • xs.get ⟨k.1, by omega⟩) = 0) :
    ∀ k : Fin ts.length, c k = 0 := by
  simp only [checkTriangular, Bool.and_eq_true, beq_iff_eq, List.all_eq_true,
    List.mem_range, bne_iff_ne, Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
    not_lt] at hcheck
  obtain ⟨hlen, htri⟩ := hcheck
  have hstr : ∀ m : ℕ, ∀ (k : Fin ts.length), k.1 = m → c k = 0 := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro k hk
      have hti : eIsRoot n (ts.getD k.1 []) = true := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem k.2, Option.getD_some]
        exact (List.all_eq_true.mp hvalid_ts) _ (List.getElem_mem k.2)
      let target : (CartanMatrix.E n).normTwoShell :=
        ⟨vecOfList n (ts.getD k.1 []), ((eIsRoot_eq_true_iff n _).mp hti).2⟩
      have hcoord := congrArg (fun z ↦ (shellBasis (CartanMatrix.E n) K).repr z (.inr target)) h0
      rw [map_sum, map_sum, map_zero, Finsupp.zero_apply, Finsupp.coe_finsetSum, Finset.sum_apply]
        at hcoord
      have hterm : ∀ j : Fin ts.length,
          (shellBasis (CartanMatrix.E n) K).repr
            (f (c j • xs.get ⟨j.1, by omega⟩)) (.inr target) =
          if j = k then c k * (rootCoeffSpec (imgs.getD k.1 ⟨[], []⟩) (ts.getD k.1 []) : K)
          else 0 := by
        intro j
        rw [map_smul, map_smul, Finsupp.smul_apply, smul_eq_mul, himg j]
        have hj_img : (imgs.getD j.1 ⟨[], []⟩).Valid n = true := by
          have hj2 : j.1 < imgs.length := by omega
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj2, Option.getD_some]
          exact (List.all_eq_true.mp hvalid_imgs) _ (List.getElem_mem hj2)
        rw [shellBasis_repr_evalShellK_inr K hj_img hti]
        rcases lt_trichotomy j.1 k.1 with hlt | heq | hgt
        · have hne : j ≠ k := fun h ↦ by omega
          rw [ih j.1 (by omega) j rfl, zero_mul]
          simp [hne]
        · have hjk : j = k := Fin.ext heq
          subst hjk; simp
        · have hne : j ≠ k := fun h ↦ by omega
          have hzero := (htri k.1 k.2).2 j.1 (by omega)
          have hcz : rootCoeffSpec (imgs.getD j.1 ⟨[], []⟩) (ts.getD k.1 []) = 0 := by
            rcases hzero with hle | hz
            · omega
            · exact hz
          rw [hcz]
          simp [hne]
      simp_rw [hterm] at hcoord
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hcoord
      have hdiag_ne : rootCoeffSpec (imgs.getD k.1 ⟨[], []⟩) (ts.getD k.1 []) ≠ 0 :=
        (htri k.1 k.2).1
      have hdiagK : (rootCoeffSpec (imgs.getD k.1 ⟨[], []⟩) (ts.getD k.1 []) : K) ≠ 0 := by
        exact_mod_cast hdiag_ne
      exact (mul_eq_zero.mp hcoord).resolve_right hdiagK
  intro k
  exact hstr k.1 k rfl

/-- **Negative-Root Cardinality Lower Bound Certificate**: over an algebraically closed field `K`
of characteristic `0`, if `B = CartanMatrix.E t.rank` equals `t.cartanMatrixᵀ` and `rs` passes
`checkNegRootsList t.rank i.1 rs = true`, then `rs.length` is at most
`Nat.card {γ : Fin t.numRoots // γ ∉ parabolicRoots t ht ({i}ᶜ)}`. -/
theorem shell_card_negRoots_ge_of_checkNegRootsList (K : Type u) [Field K] [IsAlgClosed K]
    [CharZero K] {t : DynkinType} {ht : t.Valid}
    (B : _root_.Matrix (Fin t.rank) (Fin t.rank) ℤ)
    [hB : Fact B.PosDef] [hev : Fact (∀ i, Even (B i i))]
    (hdiag : ∀ i, B i i = 2) (hoff : ∀ i j, i ≠ j → B i j ≤ 0)
    (hCM : t.cartanMatrixᵀ = B) (hBE : B = CartanMatrix.E t.rank)
    (i : Fin t.rank) (rs : List (List ℤ))
    (hcheck : checkNegRootsList t.rank i.1 rs = true) :
    rs.length ≤ Nat.card {γ : Fin t.numRoots // γ ∉ parabolicRoots t ht ({i}ᶜ)} := by
  subst hBE
  let φ := shellLieEquivOfCartan (ht := ht) K (CartanMatrix.E t.rank) hdiag hoff hCM
  simp only [checkNegRootsList, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hcheck
  obtain ⟨hmem_all, hnodup⟩ := hcheck
  let negSub : Submodule K (K ⊗[ℤ] _root_.Matrix.ShellLieAlgebra (CartanMatrix.E t.rank)) :=
    { carrier := {v | (∀ j, (shellBasis (CartanMatrix.E t.rank) K).repr v (.inl j) = 0) ∧
        ∀ a : (CartanMatrix.E t.rank).normTwoShell, 0 ≤ a.1 i →
          (shellBasis (CartanMatrix.E t.rank) K).repr v (.inr a) = 0}
      add_mem' := fun {u v} hu hv ↦
        ⟨fun j ↦ by simp [hu.1 j, hv.1 j], fun a ha ↦ by simp [hu.2 a ha, hv.2 a ha]⟩
      zero_mem' := ⟨fun _ ↦ by simp, fun _ _ ↦ by simp⟩
      smul_mem' := fun c {v} hv ↦
        ⟨fun j ↦ by simp [hv.1 j], fun a ha ↦ by simp [hv.2 a ha]⟩ }
  rw [card_not_mem_parabolicRoots_eq_finrank_of_equiv K φ i negSub
    (shell_mem_negUnipotentSubmodule_iff (ht := ht) K (CartanMatrix.E t.rank) hdiag hoff hCM i)]
  let v : Fin rs.length → negSub := fun k ↦
    let rk := rs.get k
    have hrk := hmem_all rk (List.get_mem rs k)
    let ak : (CartanMatrix.E t.rank).normTwoShell :=
      ⟨vecOfList t.rank rk, ((eIsRoot_eq_true_iff t.rank rk).mp hrk.1).2⟩
    ⟨shellRoot (CartanMatrix.E t.rank) K ak,
      ⟨fun j ↦ shellBasis_repr_shellRoot_inl _ K ak j, fun c hc ↦ by
        rw [shellBasis_repr_shellRoot_inr]
        have hne : ak ≠ c := fun heq ↦ by
          have : vecOfList t.rank rk i = c.1 i := congrFun (congrArg Subtype.val heq) i
          have hlt : rk.getD i.1 0 < 0 := hrk.2
          change rk.getD i.1 0 = c.1 i at this
          omega
        simp [hne]⟩⟩
  have hli : LinearIndependent K v := by
    rw [Fintype.linearIndependent_iff]
    intro c hc k
    have hrk := hmem_all (rs.get k) (List.get_mem rs k)
    let ak : (CartanMatrix.E t.rank).normTwoShell :=
      ⟨vecOfList t.rank (rs.get k), ((eIsRoot_eq_true_iff t.rank _).mp hrk.1).2⟩
    have hcoord := congrArg (fun z : negSub ↦
      (shellBasis (CartanMatrix.E t.rank) K).repr z.1 (.inr ak)) hc
    rw [Submodule.coe_sum, Submodule.coe_zero, map_sum, map_zero, Finsupp.zero_apply,
      Finsupp.coe_finsetSum, Finset.sum_apply] at hcoord
    have hterm : ∀ j : Fin rs.length,
        (shellBasis (CartanMatrix.E t.rank) K).repr (c j • v j).1 (.inr ak) =
          if j = k then c k else 0 := by
      intro j
      have hrj := hmem_all (rs.get j) (List.get_mem rs j)
      rw [SetLike.val_smul, map_smul, Finsupp.smul_apply, smul_eq_mul]
      change c j * (shellBasis (CartanMatrix.E t.rank) K).repr (shellRoot _ K _) (.inr ak) = _
      rw [shellBasis_repr_shellRoot_inr]
      have heq_iff : (⟨vecOfList t.rank (rs.get j),
            ((eIsRoot_eq_true_iff t.rank _).mp hrj.1).2⟩ :
            (CartanMatrix.E t.rank).normTwoShell) = ak ↔ j = k := by
        rw [Subtype.ext_iff,
          vecOfList_eq_iff ((eIsRoot_eq_true_iff t.rank _).mp hrj.1).1
            ((eIsRoot_eq_true_iff t.rank _).mp hrk.1).1,
          List.Nodup.get_inj_iff hnodup]
      by_cases hjk : j = k
      · subst hjk
        rw [heq_iff.mpr rfl]
        simp
      · have hne := mt heq_iff.mp hjk
        simp only [hne, hjk, ↓reduceIte, mul_zero]
    simp_rw [hterm] at hcoord
    simpa using hcoord
  have hfin :
      FiniteDimensional K (K ⊗[ℤ] _root_.Matrix.ShellLieAlgebra (CartanMatrix.E t.rank)) :=
    Module.Finite.equiv φ.toLinearEquiv
  simpa using hli.fintype_card_le_finrank

end ShellSpecSoundness

/-! ### Non-Vacuity Witnesses -/

section NonVacuityWitnesses

/-- Positive non-vacuity witness: the simple root `[1, 0, 0, 0, 0, 0]` passes `eIsRoot 6`. -/
theorem eIsRoot_six_simple_zero : eIsRoot 6 [1, 0, 0, 0, 0, 0] = true := by decide

/-- Positive non-vacuity witness: the highest root `[1, 2, 2, 3, 2, 1]` of `E_6` passes
`eIsRoot 6`. -/
theorem eIsRoot_six_highest : eIsRoot 6 [1, 2, 2, 3, 2, 1] = true := by decide

/-- Negative non-vacuity witness: the zero vector `[0, 0, 0, 0, 0, 0]` fails `eIsRoot 6`. -/
theorem eIsRoot_six_zero_false : eIsRoot 6 [0, 0, 0, 0, 0, 0] = false := by decide

/-- Negative non-vacuity witness: a list of wrong length fails `eIsRoot 6`. -/
theorem eIsRoot_six_wrong_length_false : eIsRoot 6 [1, 0, 0, 0, 0] = false := by decide

/-- Positive non-vacuity witness: `rootSpec 6 [1, 0, 0, 0, 0, 0]` passes `ShellSpec.Valid 6`. -/
theorem shellSpec_valid_six_rootSpec :
    (rootSpec 6 [1, 0, 0, 0, 0, 0]).Valid 6 = true := by decide

/-- Negative non-vacuity witness: the empty specification `⟨[], []⟩` fails
`ShellSpec.Valid 6`. -/
theorem shellSpec_valid_six_empty_false :
    (⟨[], []⟩ : ShellSpec).Valid 6 = false := by decide

/-- Negative non-vacuity witness: a specification carrying a non-root vector fails
`ShellSpec.Valid 6`. -/
theorem shellSpec_valid_six_zero_root_false :
    (rootSpec 6 [0, 0, 0, 0, 0, 0]).Valid 6 = false := by decide

end NonVacuityWitnesses

end TauCeti.PopovProof
