module

public import CslibFrontier.Logics.Propositional.CNF.Compact
public import CslibFrontier.Logics.Propositional.CNF.ModelCount
public import PaperLib.Computability.Complexity.MaxLin.AGCodeBuilder

import Mathlib.Data.Fintype.BigOperators
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Linear-Size Reduction from Bounded-Occurrence `3`-SAT to `GapMaxLin` via AG Codes

This module implements and verifies the constructive linear-size reduction from bounded-occurrence
`3`-SAT to constant-gap maximum linear equations `PaperLib.Computability.GapMaxLin` over arbitrary
finite fields, using the constructive Garcia–Stichtenoth algebraic-geometry multiplication codes
from `PaperLib.Computability.Complexity.MaxLin.AGCodeBuilder`:

1. Arithmetization of a compacted `3`-CNF formula `ψ` with `V` variables and `M` clauses into
   `k_msg = V + 2 * M` affine multiplicative triples `(u(x), v(x), w(x))` over the degree-`8`
   constant extension `E = GSConstField F₀` (`Q = |F₀| ^ 4 ≥ 16`, `|E| = Q ^ 2`);
2. Bilinear multiplication-code testing via `(E_1, Z_2) = buildAGCode E Q k_msg`, producing a
   constant-gap `GapMaxLin E` system whose unsatisfied-equation count satisfies an exact Hamming
   identity;
3. Degree-`8` finite-field descent from `E` to `F₀` by testing every `F₀`-linear functional
   `λ : Fin 8 → F₀` against a basis `b : Module.Basis (Fin 8) F₀ E`, preserving linear size and
   constant gap `0 < s_F < c_F < 1`.

Polynomial-time computability on multi-tape Turing machines and universe-polymorphic transport
(`F : Type*`) are proved in `PaperLib.Computability.Complexity.MaxLin.AGReductionTime`.

## Main definitions

* `PaperLib.Computability.cnfMatU`, `PaperLib.Computability.cnfVecU`,
  `PaperLib.Computability.cnfMatV`, `PaperLib.Computability.cnfVecV`,
  `PaperLib.Computability.cnfMatW`, `PaperLib.Computability.cnfVecW`: affine multiplicative-triple
  matrices and constant vectors for a compacted `3`-CNF formula.
* `PaperLib.Computability.agToMaxLinERaw`: bilinear AG multiplication-code reduction to
  `RawLinearSystem E`.
* `PaperLib.Computability.fieldDescentRaw`: degree-`8` finite-field descent from `E` to `F₀`.
* `PaperLib.Computability.cnfToGapMaxLinRaw`, `PaperLib.Computability.cnfToGapMaxLin`: full
  constructive reduction from `CNF ℕ` to `LinearSystemInstance F₀`.

## Main results

* `PaperLib.Computability.rawToLinearSystem_toRaw`: round-trip identity for well-shaped raw linear
  systems.
* `PaperLib.Computability.cnfToGapMaxLinRaw_dims`: exact row/column dimension invariant.
* `PaperLib.Computability.cnfToGapMaxLin_spec`: linear variable/equation bounds, completeness, and
  soundness for bounded-occurrence `3`-CNF formulas over any finite field `F₀`.

## References

* Nir Bitansky, Prahladh Harsha, Yuval Ishai, Ron D. Rothblum, and David J. Wu, *Dot-Product Proofs
  and Their Applications*, 2024 IEEE 65th Annual Symposium on Foundations of Computer Science
  (FOCS), pp. 806–825, 2024, `doi:10.1109/FOCS61266.2024.00057`.
* Arnaldo Garcia and Henning Stichtenoth, *On the asymptotic behaviour of some towers of function
  fields over finite fields*, J. Number Theory 61 (1996), no. 2, 248–273,
  `doi:10.1006/jnth.1996.0147`.
-/

public section

open Cslib.Logic.PL Matrix PaperLib.FieldTheory
open scoped BigOperators

namespace PaperLib.Computability

section ReductionDefs

/-! ### 1. Raw Linear System Builders and Matrix-Vector Multiplication -/

/-- Convert a raw tuple `(m, (n, (rows, rhs)))` into a `LinearSystemInstance R`. -/
@[expose]
def rawToLinearSystem {R : Type*} [Zero R] (raw : RawLinearSystem R) : LinearSystemInstance R where
  numEqs := raw.1
  numVars := raw.2.1
  matrix := listToMatrix raw.1 raw.2.1 raw.2.2.1
  rhs := fun i => raw.2.2.2.getD i.val 0

/-- Round-trip identity: `rawToLinearSystem raw` serializes back to `raw` whenever `rows` has
dimensions `raw.1 × raw.2.1` and `rhs.length = raw.1`. -/
theorem rawToLinearSystem_toRaw {R : Type*} [Zero R] (raw : RawLinearSystem R)
    (hmat : MatDims raw.1 raw.2.1 raw.2.2.1) (hrhs : raw.2.2.2.length = raw.1) :
    (rawToLinearSystem raw).toRaw = raw := by
  rcases raw with ⟨m, n, rows, rhs⟩
  rw [matDims_iff] at hmat
  refine Prod.ext rfl (Prod.ext rfl (Prod.ext ?_ ?_))
  · change (List.ofFn fun i : Fin m =>
        List.ofFn fun j : Fin n => matGet rows i.val j.val) = rows
    refine List.ext_getElem (by simp [hmat.1]) fun i hi _ => ?_
    have hi' : i < m := by simpa using hi
    have hrow_len : rows[i].length = n := hmat.2 rows[i] (List.getElem_mem _)
    rw [List.getElem_ofFn]
    refine List.ext_getElem (by simp [hrow_len]) fun j hj _ => ?_
    have hj' : j < n := by simpa using hj
    rw [List.getElem_ofFn, matGet_eq_getD, List.getD_eq_getElem rows [] (by omega),
      List.getD_eq_getElem rows[i] 0 (by omega)]
  · change (List.ofFn fun i : Fin m => rhs.getD i.val 0) = rhs
    refine List.ext_getElem (by simp [hrhs]) fun i hi _ => ?_
    rw [List.getElem_ofFn, List.getD_eq_getElem rhs 0 (by simp at hi; omega)]

/-- Matrix-vector product on list representations of an `m × k` matrix `A` and length-`k` vector
`v`. -/
@[expose]
def matVecMulList {E : Type*} [Semiring E] (m k : ℕ) (A : List (List E)) (v : List E) : List E :=
  (List.range m).map fun i => ((List.range k).map fun j => matGet A i j * v.getD j 0).sum

@[simp] theorem length_matVecMulList {E : Type*} [Semiring E] (m k : ℕ) (A : List (List E))
    (v : List E) : (matVecMulList m k A v).length = m := by simp [matVecMulList]

theorem getD_matVecMulList {E : Type*} [Semiring E] {m k : ℕ} (A : List (List E)) (v : List E)
    (i : Fin m) :
    (matVecMulList m k A v).getD i.val 0 =
      (listToMatrix m k A *ᵥ fun j : Fin k => v.getD j.val 0) i := by
  simp only [matVecMulList, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_range i.isLt, Option.map_some, Option.getD_some, Matrix.mulVec, dotProduct,
    listToMatrix_apply]
  have hsum : ∀ (n : ℕ) (f : ℕ → E), ((List.range n).map f).sum = ∑ j ∈ Finset.range n, f j := by
    intro n f; induction n with | zero => simp | succ n ih => simp [List.range_succ,
      Finset.sum_range_succ, ih]
  rw [hsum, ← Fin.sum_univ_eq_sum_range]

/-! ### 2. Arithmetization of Compacted `3`-CNF to Multiplicative Triples -/

/-- Length-`len` row vector with `val` at index `idx` and `0` elsewhere. -/
@[expose]
def singleEntryVec (E : Type*) [Zero E] (len idx : ℕ) (val : E) : List E :=
  (List.range len).map fun j => if j = idx then val else 0

theorem singleEntryVec_eq_map (E : Type*) [Zero E] (len idx : ℕ) (val : E) :
    singleEntryVec E len idx val = (List.range len).map fun j => if j = idx then val else 0 := rfl

@[simp] theorem length_singleEntryVec {E : Type*} [Zero E] (len idx : ℕ) (val : E) :
    (singleEntryVec E len idx val).length = len := by simp [singleEntryVec]

/-- Negated affine linear form `(row, const)` of a literal `lit = (v, pos)`: evaluates to `1 - x_v`
when `pos = true` and `x_v` when `pos = false`, so it vanishes iff `lit` is satisfied by a Boolean
assignment `x_v ∈ {0, 1}`. -/
@[expose]
def litFormRow (E : Type*) [Ring E] (nX : ℕ) (lit : Literal ℕ) : List E × E :=
  if lit.2 then (singleEntryVec E nX lit.1 (-1), 1)
  else (singleEntryVec E nX lit.1 1, 0)

/-- Left factor affine form `(row, const)` for multiplicative triple `j < V + 2 * M`. -/
@[expose]
def cnfRowU (E : Type*) [Ring E] (V M : ℕ) (ψ : CNF ℕ) (j : ℕ) : List E × E :=
  if j < V then
    (singleEntryVec E (V + M) j 1, 0)
  else if j < V + M then
    let cl := ψ.getD (j - V) []
    litFormRow E (V + M) (cl.getD 0 (0, true))
  else
    (singleEntryVec E (V + M) (V + (j - (V + M))) 1, 0)

/-- Right factor affine form `(row, const)` for multiplicative triple `j < V + 2 * M`. -/
@[expose]
def cnfRowV (E : Type*) [Ring E] (V M : ℕ) (ψ : CNF ℕ) (j : ℕ) : List E × E :=
  if j < V then
    (singleEntryVec E (V + M) j (-1), 1)
  else if j < V + M then
    let cl := ψ.getD (j - V) []
    let l0 := cl.getD 0 (0, true)
    litFormRow E (V + M) (cl.getD 1 l0)
  else
    let cl := ψ.getD (j - (V + M)) []
    let l0 := cl.getD 0 (0, true)
    litFormRow E (V + M) (cl.getD 2 l0)

theorem cnfRowV_eq_ite (E : Type*) [Ring E] (V M : ℕ) (ψ : CNF ℕ) (j : ℕ) :
    cnfRowV E V M ψ j = if j < V then (singleEntryVec E (V + M) j (-1), 1)
      else if j < V + M then
        let cl := ψ.getD (j - V) []; litFormRow E (V + M) (cl.getD 1 (cl.getD 0 (0, true)))
      else
        let cl := ψ.getD (j - (V + M)) []
        litFormRow E (V + M) (cl.getD 2 (cl.getD 0 (0, true))) := rfl

/-- Product target affine form `(row, const)` for multiplicative triple `j < V + 2 * M`. -/
@[expose]
def cnfRowW (E : Type*) [Ring E] (V M : ℕ) (j : ℕ) : List E × E :=
  if j < V then
    (List.replicate (V + M) 0, 0)
  else if j < V + M then
    (singleEntryVec E (V + M) (V + (j - V)) 1, 0)
  else
    (List.replicate (V + M) 0, 0)

/-- Linear matrix of left-factor affine forms for multiplicative triples of a `3`-CNF formula. -/
@[expose]
def cnfMatU (E : Type*) [Ring E] (V : ℕ) (ψ : CNF ℕ) : List (List E) :=
  (List.range (V + 2 * ψ.length)).map fun j => (cnfRowU E V ψ.length ψ j).1

/-- Constant vector of left-factor affine forms for multiplicative triples of a `3`-CNF formula. -/
@[expose]
def cnfVecU (E : Type*) [Ring E] (V : ℕ) (ψ : CNF ℕ) : List E :=
  (List.range (V + 2 * ψ.length)).map fun j => (cnfRowU E V ψ.length ψ j).2

/-- Linear matrix of right-factor affine forms for multiplicative triples of a `3`-CNF formula. -/
@[expose]
def cnfMatV (E : Type*) [Ring E] (V : ℕ) (ψ : CNF ℕ) : List (List E) :=
  (List.range (V + 2 * ψ.length)).map fun j => (cnfRowV E V ψ.length ψ j).1

/-- Constant vector of right-factor affine forms for multiplicative triples of a `3`-CNF formula. -/
@[expose]
def cnfVecV (E : Type*) [Ring E] (V : ℕ) (ψ : CNF ℕ) : List E :=
  (List.range (V + 2 * ψ.length)).map fun j => (cnfRowV E V ψ.length ψ j).2

/-- Linear matrix of product-target affine forms for multiplicative triples of a `3`-CNF formula. -/
@[expose]
def cnfMatW (E : Type*) [Ring E] (V : ℕ) (ψ : CNF ℕ) : List (List E) :=
  (List.range (V + 2 * ψ.length)).map fun j => (cnfRowW E V ψ.length j).1

/-- Constant vector of product-target affine forms for multiplicative triples of a `3`-CNF
formula. -/
@[expose]
def cnfVecW (E : Type*) [Ring E] (V : ℕ) (ψ : CNF ℕ) : List E :=
  (List.range (V + 2 * ψ.length)).map fun j => (cnfRowW E V ψ.length j).2

/-! ### 3. Bilinear AG Multiplication-Code Reduction (`GapMaxLin E`) -/

/-- Canonical list of all pairs `(α, β) ∈ E × E`. -/
noncomputable def fieldPairsList (E : Type*) [Fintype E] : List (E × E) :=
  let eL := (Finset.univ : Finset E).toList
  eL.flatMap fun α => eL.map fun β => (α, β)

@[simp] theorem length_fieldPairsList (E : Type*) [Fintype E] :
    (fieldPairsList E).length = Fintype.card E * Fintype.card E := by
  simp only [fieldPairsList, List.length_flatMap, List.length_map, Finset.length_toList,
    Finset.card_univ, List.map_const', List.sum_replicate, smul_eq_mul]

/-- Bilinear AG multiplication-code reduction from a compacted `3`-CNF formula `ψ` with variable
bound `V` to a raw linear system over `E`. -/
@[expose]
noncomputable def agToMaxLinERaw (E : Type*) [Field E] [Fintype E] [DecidableEq E]
    (Q V : ℕ) (ψ : CNF ℕ) : RawLinearSystem E :=
  let M := ψ.length
  let nX := V + M
  let kMsg := V + 2 * M
  let code := buildAGCode E Q kMsg
  let E1 := code.1
  let Z2 := code.2
  let nS := E1.length
  let r0 := (Z2.getD 0 []).length
  let nE := nX + r0
  let PU := matMulList nS kMsg nX E1 (cnfMatU E V ψ)
  let qU := matVecMulList nS kMsg E1 (cnfVecU E V ψ)
  let PV := matMulList nS kMsg nX E1 (cnfMatV E V ψ)
  let qV := matVecMulList nS kMsg E1 (cnfVecV E V ψ)
  let PW := matMulList nS kMsg nX E1 (cnfMatW E V ψ)
  let qW := matVecMulList nS kMsg E1 (cnfVecW E V ψ)
  let pairs := fieldPairsList E
  let rows := (List.range nS).flatMap fun i =>
    pairs.map fun ab =>
      let α := ab.1
      let β := ab.2
      ((List.range nX).map fun t =>
        β * matGet PU i t + α * matGet PV i t - matGet PW i t) ++
      ((List.range r0).map fun s => -(matGet Z2 i s))
  let rhs := (List.range nS).flatMap fun i =>
    pairs.map fun ab =>
      let α := ab.1
      let β := ab.2
      α * β - β * qU.getD i 0 - α * qV.getD i 0 + qW.getD i 0
  (nS * pairs.length, (nE, (rows, rhs)))

/-! ### 4. Degree-`8` Finite-Field Descent (`GapMaxLin E → GapMaxLin F₀`) -/

/-- Canonical list of all `F₀`-linear functionals `λ : Fin 8 → F₀`. -/
noncomputable def functionalList (F₀ : Type*) [Fintype F₀] : List (Fin 8 → F₀) :=
  (Finset.univ : Finset (Fin 8 → F₀)).toList

@[simp] theorem length_functionalList (F₀ : Type*) [Fintype F₀] :
    (functionalList F₀).length = Fintype.card F₀ ^ 8 := by simp [functionalList]

/-- Basis-expanded coefficient `∑_t λ(t) · repr_t(a · b_s)` for field descent. -/
noncomputable def descCoeff {F₀ E : Type*} [Field F₀] [Field E] [Algebra F₀ E]
    (b : Module.Basis (Fin 8) F₀ E) (lam : Fin 8 → F₀) (a : E) (s : Fin 8) : F₀ :=
  ∑ t : Fin 8, lam t * b.repr (a * b s) t

/-- Basis-expanded right-hand side `∑_t λ(t) · repr_t(r)` for field descent. -/
noncomputable def descRhs {F₀ E : Type*} [Field F₀] [Field E] [Algebra F₀ E]
    (b : Module.Basis (Fin 8) F₀ E) (lam : Fin 8 → F₀) (r : E) : F₀ :=
  ∑ t : Fin 8, lam t * b.repr r t

/-- Degree-`8` finite-field descent transforming a raw linear system over `E` into a raw linear
system over `F₀` by replacing each `E`-variable with `8` `F₀`-variables and each `E`-equation with
all `|F₀| ^ 8` `F₀`-linear functional projections. -/
@[expose]
noncomputable def fieldDescentRaw {F₀ E : Type*} [Field F₀] [Fintype F₀] [Field E] [Algebra F₀ E]
    (b : Module.Basis (Fin 8) F₀ E) (rawE : RawLinearSystem E) : RawLinearSystem F₀ :=
  let mE := rawE.1
  let nE := rawE.2.1
  let rowsE := rawE.2.2.1
  let rhsE := rawE.2.2.2
  let lams := functionalList F₀
  let rowsF := (List.range mE).flatMap fun i =>
    lams.map fun lam =>
      (List.range nE).flatMap fun j =>
        let a := matGet rowsE i j
        (List.finRange 8).map fun s => descCoeff b lam a s
  let rhsF := (List.range mE).flatMap fun i =>
    lams.map fun lam => descRhs b lam (rhsE.getD i 0)
  (mE * lams.length, (nE * 8, (rowsF, rhsF)))

/-- Full constructive raw reduction from `CNF ℕ` to `RawLinearSystem F₀`. -/
@[expose]
noncomputable def cnfToGapMaxLinRaw (F₀ E : Type*) [Field F₀] [Fintype F₀]
    [Field E] [Fintype E] [DecidableEq E] [Algebra F₀ E]
    (b : Module.Basis (Fin 8) F₀ E) (Q : ℕ) (φ : CNF ℕ) : RawLinearSystem F₀ :=
  if φ.isEmpty then
    (1, (1, ([[0]], [0])))
  else if φ.any List.isEmpty then
    (1, (1, ([[0]], [1])))
  else
    fieldDescentRaw b (agToMaxLinERaw E Q φ.vars.length φ.compact)

/-- Full constructive reduction from `CNF ℕ` to `LinearSystemInstance F₀`. -/
@[expose]
noncomputable def cnfToGapMaxLin (F₀ E : Type*) [Field F₀] [Fintype F₀]
    [Field E] [Fintype E] [DecidableEq E] [Algebra F₀ E]
    (b : Module.Basis (Fin 8) F₀ E) (Q : ℕ) (φ : CNF ℕ) : LinearSystemInstance F₀ :=
  rawToLinearSystem (cnfToGapMaxLinRaw F₀ E b Q φ)

end ReductionDefs

/-! ### 5. Exactness Proofs: Counting Identities, Completeness, Soundness, and Bounds -/

section ReductionProofs

private def finProdEquiv (m n : ℕ) : Fin m × Fin n ≃ Fin (m * n) where
  toFun p := ⟨p.1.val * n + p.2.val, by
    have h1 : (p.1.val + 1) * n ≤ m * n := Nat.mul_le_mul_right n p.1.isLt
    nlinarith [p.2.isLt]⟩
  invFun k :=
    have hn : 0 < n := by
      by_contra h0
      have hmn : m * n = 0 := by rw [show n = 0 by omega, Nat.mul_zero]
      have hk := k.isLt; omega
    (⟨k.val / n, (Nat.div_lt_iff_lt_mul hn).mpr k.isLt⟩, ⟨k.val % n, Nat.mod_lt k.val hn⟩)
  left_inv p := by
    have hn : 0 < n := Nat.pos_of_ne_zero (by have := p.2.isLt; omega)
    ext
    · dsimp; rw [mul_comm, Nat.mul_add_div hn, Nat.div_eq_of_lt p.2.isLt, add_zero]
    · dsimp; rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt p.2.isLt]
  right_inv k := by
    have hn : 0 < n := by
      by_contra h0
      have hmn : m * n = 0 := by rw [show n = 0 by omega, Nat.mul_zero]
      have hk := k.isLt; omega
    ext; dsimp; rw [mul_comm]; exact Nat.div_add_mod k.val n

private theorem getD_flatMap_constLen {α : Type*} (d : α) (n m : ℕ) (f : ℕ → List α)
    (hlen : ∀ i < n, (f i).length = m) {i j : ℕ} (hi : i < n) (hj : j < m) :
    ((List.range n).flatMap f).getD (i * m + j) d = (f i).getD j d := by
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
    have hpref : ((List.range n).flatMap f).length = n * m := by
      rw [List.length_flatMap]
      have hmap : ((List.range n).map fun a => (f a).length) = List.replicate n m := by
        refine List.ext_getElem (by simp) fun t ht _ => by
          simp only [List.length_map, List.length_range] at ht
          simp [hlen t (by omega)]
      rw [hmap, List.sum_replicate, smul_eq_mul]
    by_cases hin : i < n
    · have hlt : i * m + j < ((List.range n).flatMap f).length := by
        rw [hpref]; have : (i + 1) * m ≤ n * m := Nat.mul_le_mul_right m hin; nlinarith
      rw [List.getD_eq_getElem _ _ (hlt.trans_le (by simp)), List.getElem_append_left hlt,
        ← List.getD_eq_getElem _ _ hlt]
      exact ih (fun t ht => hlen t (by omega)) hin
    · have hieq : i = n := by omega
      subst i
      have hge : ((List.range n).flatMap f).length ≤ n * m + j := by rw [hpref]; omega
      have htot : n * m + j < (((List.range n).flatMap f) ++ f n).length := by
        rw [List.length_append, hpref, hlen n (Nat.lt_succ_self n)]; omega
      have hsub : n * m + j - ((List.range n).flatMap f).length = j := by rw [hpref]; omega
      rw [List.getD_eq_getElem _ _ htot, List.getElem_append_right hge,
        List.getD_eq_getElem _ _ (by rw [hlen n (Nat.lt_succ_self n)]; exact hj)]
      congr 1

private theorem length_flatMap_constLen {α : Type*} (n m : ℕ) (f : ℕ → List α)
    (hlen : ∀ i < n, (f i).length = m) :
    ((List.range n).flatMap f).length = n * m := by
  rw [List.length_flatMap]
  have hmap : ((List.range n).map fun a => (f a).length) = List.replicate n m := by
    refine List.ext_getElem (by simp) fun t ht _ => by
      simp only [List.length_map, List.length_range] at ht
      simp [hlen t (by omega)]
  rw [hmap, List.sum_replicate, smul_eq_mul]

/-- Exact bilinear equation counting lemma over any finite field `E`. -/
private theorem card_bilinear_ne_zero {E : Type*} [Field E] [Fintype E] [DecidableEq E]
    (a b Δ : E) :
    (Finset.univ.filter fun p : E × E => Δ - (p.1 - a) * (p.2 - b) ≠ 0).card =
      if Δ = 0 then (Fintype.card E - 1) ^ 2
      else (Fintype.card E - 1) ^ 2 + Fintype.card E := by
  let e : E × E ≃ E × E := Equiv.prodCongr (Equiv.subRight a) (Equiv.subRight b)
  have hshift : (Finset.univ.filter fun p : E × E => Δ - (p.1 - a) * (p.2 - b) ≠ 0).card =
      (Finset.univ.filter fun q : E × E => Δ - q.1 * q.2 ≠ 0).card :=
    Finset.card_bij (fun p _ => e p) (fun _ hp => by simpa [e] using hp)
      (fun _ _ _ _ h => e.injective h) (fun q hq => ⟨e.symm q, by simpa [e] using hq,
        e.apply_symm_apply q⟩)
  rw [hshift]
  have hq_ge : 1 ≤ Fintype.card E := Fintype.card_pos
  let nz : Finset E := Finset.univ.filter fun u : E => u ≠ 0
  have hnz : nz.card = Fintype.card E - 1 := by
    have h1 : nz = Finset.univ.erase (0 : E) := by ext x; simp [nz]
    rw [h1, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
  by_cases hΔ : Δ = 0
  · subst hΔ
    simp only [↓reduceIte, zero_sub, neg_ne_zero, mul_ne_zero_iff]
    have hprod : (Finset.univ.filter fun q : E × E => q.1 ≠ 0 ∧ q.2 ≠ 0) = nz ×ˢ nz := by
      ext ⟨u, v⟩; simp [nz]
    rw [hprod, Finset.card_product, hnz, sq]
  · simp only [hΔ, ↓reduceIte]
    let S := Finset.univ.filter fun q : E × E => Δ - q.1 * q.2 = 0
    have hpart : (Finset.univ.filter fun q : E × E => Δ - q.1 * q.2 ≠ 0).card + S.card =
        Fintype.card E * Fintype.card E := by
      simpa [S, Finset.card_univ, Fintype.card_prod] using
        Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (E × E)))
          (p := fun q => Δ - q.1 * q.2 ≠ 0)
    have hS_card : S.card = Fintype.card E - 1 := by
      rw [← hnz]
      refine Finset.card_bij (fun q _ => q.1) (fun q hq => ?_) (fun q₁ hq₁ q₂ hq₂ heq => ?_)
        (fun u hu => ?_)
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, sub_eq_zero, S, nz] at hq ⊢
        intro h0; rw [h0, zero_mul] at hq; exact hΔ hq
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, sub_eq_zero, S] at hq₁ hq₂
        have hu0 : q₁.1 ≠ 0 := fun h0 => by rw [h0, zero_mul] at hq₁; exact hΔ hq₁
        exact Prod.ext heq (mul_left_cancel₀ hu0 (by rw [← hq₁, heq, hq₂]))
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, nz] at hu
        exact ⟨(u, u⁻¹ * Δ), by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, sub_eq_zero, S]
          rw [← mul_assoc, mul_inv_cancel₀ hu, one_mul], rfl⟩
    zify [hq_ge] at hpart hS_card ⊢; nlinarith

/-- Exact linear-functional hyperplane counting lemma over any finite field `F₀`. -/
private theorem card_functional_dot_ne_zero {F₀ : Type*} [Field F₀] [Fintype F₀] [DecidableEq F₀]
    (v : Fin 8 → F₀) :
    (Finset.univ.filter fun lam : Fin 8 → F₀ => (∑ t : Fin 8, lam t * v t) ≠ 0).card =
      if v = 0 then 0 else Fintype.card F₀ ^ 8 - Fintype.card F₀ ^ 7 := by
  by_cases hv : v = 0
  · subst hv; simp
  · simp only [hv, ↓reduceIte]
    have hex : ∃ t₀ : Fin 8, v t₀ ≠ 0 := by
      by_contra hall; push Not at hall; exact hv (funext hall)
    obtain ⟨t₀, ht₀⟩ := hex
    let Z : Finset (Fin 8 → F₀) :=
      Finset.univ.filter fun lam : Fin 8 → F₀ => (∑ t : Fin 8, lam t * v t) = 0
    have hpart : (Finset.univ.filter fun lam : Fin 8 → F₀ =>
        (∑ t : Fin 8, lam t * v t) ≠ 0).card + Z.card = Fintype.card F₀ ^ 8 := by
      simpa [Z, Finset.card_univ, Fintype.card_fun, Fintype.card_fin] using
        Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin 8 → F₀)))
          (p := fun lam => (∑ t : Fin 8, lam t * v t) ≠ 0)
    have hZ_card : Z.card = Fintype.card F₀ ^ 7 := by
      let Rest := {t : Fin 8 // t ≠ t₀}
      have hcard_rest : Fintype.card Rest = 7 := by
        have h1 := Fintype.card_subtype_compl (fun t : Fin 8 => t = t₀)
        simp only [Fintype.card_fin, Fintype.card_unique] at h1
        exact h1
      rw [← hcard_rest, ← Fintype.card_fun, ← Finset.card_univ]
      refine Finset.card_bij (fun (lam : Fin 8 → F₀) _ (t : Rest) => lam t.1)
        (fun _ _ => Finset.mem_univ _) (fun lam₁ h₁ lam₂ h₂ heq => ?_) (fun g _ => ?_)
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Z] at h₁ h₂
        have hrest : ∀ t : Fin 8, t ≠ t₀ → lam₁ t = lam₂ t :=
          fun t ht => congrFun heq ⟨t, ht⟩
        funext t
        by_cases ht : t = t₀
        · subst t
          have hsum_eq : ∑ s ∈ Finset.univ.erase t₀, lam₁ s * v s =
              ∑ s ∈ Finset.univ.erase t₀, lam₂ s * v s :=
            Finset.sum_congr rfl fun s hs => by rw [hrest s (Finset.ne_of_mem_erase hs)]
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ t₀)] at h₁ h₂
          exact mul_right_cancel₀ ht₀ (by linear_combination h₁ - h₂ - hsum_eq)
        · exact hrest t ht
      · let lam : Fin 8 → F₀ := fun t =>
          if h : t = t₀ then
            -(v t₀)⁻¹ * ∑ s ∈ Finset.univ.erase t₀,
              (if hs : s = t₀ then 0 else g ⟨s, hs⟩) * v s
          else g ⟨t, h⟩
        refine ⟨lam, ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Z]
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ t₀)]
          have hlam_t0 : lam t₀ = -(v t₀)⁻¹ * ∑ s ∈ Finset.univ.erase t₀, lam s * v s := by
            simp only [lam, ↓reduceDIte]
            congr 1
            exact Finset.sum_congr rfl fun s hs => by simp [Finset.ne_of_mem_erase hs]
          rw [hlam_t0]
          have hmul : (-(v t₀)⁻¹ * ∑ s ∈ Finset.univ.erase t₀, lam s * v s) * v t₀ =
              -(∑ s ∈ Finset.univ.erase t₀, lam s * v s) := by
            rw [mul_comm, ← mul_assoc, mul_neg, mul_inv_cancel₀ ht₀, neg_one_mul]
          rw [hmul, neg_add_cancel]
        · funext ⟨t, ht⟩; simp [lam, ht]
    omega

/-- Dimension invariant for `cnfToGapMaxLinRaw`. -/
theorem cnfToGapMaxLinRaw_dims (F₀ E : Type*) [Field F₀] [Fintype F₀]
    [Field E] [Fintype E] [DecidableEq E] [Algebra F₀ E]
    (b : Module.Basis (Fin 8) F₀ E) (Q : ℕ) (φ : CNF ℕ) :
    let raw := cnfToGapMaxLinRaw F₀ E b Q φ
    MatDims raw.1 raw.2.1 raw.2.2.1 ∧ raw.2.2.2.length = raw.1 := by
  dsimp only [cnfToGapMaxLinRaw]
  split_ifs
  · exact ⟨⟨rfl, fun r hr => by simp only [List.mem_singleton] at hr; rw [hr]; rfl⟩, rfl⟩
  · exact ⟨⟨rfl, fun r hr => by simp only [List.mem_singleton] at hr; rw [hr]; rfl⟩, rfl⟩
  · dsimp only [fieldDescentRaw]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · exact length_flatMap_constLen _ _ _ fun _ _ => by simp
    · intro row hrow
      simp only [List.mem_flatMap, List.mem_map] at hrow
      obtain ⟨_, _, _, _, rfl⟩ := hrow
      exact length_flatMap_constLen _ _ _ fun _ _ => by simp
    · exact length_flatMap_constLen _ _ _ fun _ _ => by simp

/-- Arithmetization correctness: `∃ x, u(x) * v(x) = w(x)` iff `ψ.Satisfiable`. -/
private theorem cnfTriples_satisfiable_iff {E : Type*} [Field E]
    {V : ℕ} {ψ : CNF ℕ}
    (hcl : ∀ cl ∈ ψ, 1 ≤ cl.length ∧ cl.length ≤ 3)
    (hvars : ∀ v ∈ ψ.vars, v < V) :
    let M := ψ.length
    let nX := V + M
    let kMsg := V + 2 * M
    (∃ x : Fin nX → E,
      (listToMatrix kMsg nX (cnfMatU E V ψ) *ᵥ x + fun j => (cnfVecU E V ψ).getD j.val 0) *
        (listToMatrix kMsg nX (cnfMatV E V ψ) *ᵥ x + fun j => (cnfVecV E V ψ).getD j.val 0) =
        listToMatrix kMsg nX (cnfMatW E V ψ) *ᵥ x + fun j => (cnfVecW E V ψ).getD j.val 0) ↔
      ψ.Satisfiable := by
  classical
  intro M nX kMsg
  have hsingle_dot : ∀ (idx : ℕ) (val : E) (x : Fin nX → E),
      (∑ t : Fin nX, (singleEntryVec E (V + M) idx val).getD t.val 0 * x t) =
        if h : idx < nX then val * x ⟨idx, h⟩ else 0 := by
    intro idx val x
    have hget : ∀ t : Fin nX,
        (singleEntryVec E (V + M) idx val).getD t.val 0 = if t.val = idx then val else 0 :=
      fun t => by
        have ht : t.val < V + M := t.isLt
        simp [singleEntryVec, List.getD_eq_getElem?_getD, ht]
    simp_rw [hget]
    by_cases hidx : idx < nX
    · simp only [hidx, ↓reduceDIte]
      rw [Finset.sum_eq_single ⟨idx, hidx⟩]
      · simp
      · intro t _ hne; have : t.val ≠ idx := fun h => hne (Fin.ext h); simp [this]
      · intro hnot; exact absurd (Finset.mem_univ _) hnot
    · simp only [hidx, ↓reduceDIte]
      exact Finset.sum_eq_zero fun t _ => by
        have : t.val ≠ idx := by omega
        simp [this]
  have hrep0 : ∀ (x : Fin nX → E),
      (∑ t : Fin nX, (List.replicate (V + M) (0 : E)).getD t.val 0 * x t) = 0 := fun x =>
    Finset.sum_eq_zero fun t _ => by
      have ht : t.val < V + M := t.isLt
      simp [List.getD_eq_getElem?_getD, ht]
  have hlit_eval : ∀ (lit : Literal ℕ) (hlit : lit.1 < V) (x : Fin nX → E),
      (∑ t : Fin nX, (litFormRow E (V + M) lit).1.getD t.val 0 * x t) +
        (litFormRow E (V + M) lit).2 =
        if lit.2 then 1 - x ⟨lit.1, by omega⟩ else x ⟨lit.1, by omega⟩ := by
    intro lit hlit x
    dsimp only [litFormRow]
    cases hpol : lit.2
    · simp only [Bool.false_eq_true, ↓reduceIte, hsingle_dot, show lit.1 < nX by omega, ↓reduceDIte,
        one_mul, add_zero]
    · simp only [↓reduceIte, hsingle_dot, show lit.1 < nX by omega, ↓reduceDIte, neg_one_mul]
      ring
  have hget_matU : ∀ (j : Fin kMsg) (x : Fin nX → E),
      (listToMatrix kMsg nX (cnfMatU E V ψ) *ᵥ x) j + (cnfVecU E V ψ).getD j.val 0 =
        (∑ t : Fin nX, (cnfRowU E V M ψ j.val).1.getD t.val 0 * x t) +
          (cnfRowU E V M ψ j.val).2 := fun j x => by
    have hj : j.val < V + 2 * ψ.length := j.isLt
    simp only [Matrix.mulVec, dotProduct, listToMatrix_apply, matGet_eq_getD, cnfMatU, cnfVecU,
      List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hj, Option.map_some,
      Option.getD_some]; rfl
  have hget_matV : ∀ (j : Fin kMsg) (x : Fin nX → E),
      (listToMatrix kMsg nX (cnfMatV E V ψ) *ᵥ x) j + (cnfVecV E V ψ).getD j.val 0 =
        (∑ t : Fin nX, (cnfRowV E V M ψ j.val).1.getD t.val 0 * x t) +
          (cnfRowV E V M ψ j.val).2 := fun j x => by
    have hj : j.val < V + 2 * ψ.length := j.isLt
    simp only [Matrix.mulVec, dotProduct, listToMatrix_apply, matGet_eq_getD, cnfMatV, cnfVecV,
      List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hj, Option.map_some,
      Option.getD_some]; rfl
  have hget_matW : ∀ (j : Fin kMsg) (x : Fin nX → E),
      (listToMatrix kMsg nX (cnfMatW E V ψ) *ᵥ x) j + (cnfVecW E V ψ).getD j.val 0 =
        (∑ t : Fin nX, (cnfRowW E V M j.val).1.getD t.val 0 * x t) +
          (cnfRowW E V M j.val).2 := fun j x => by
    have hj : j.val < V + 2 * ψ.length := j.isLt
    simp only [Matrix.mulVec, dotProduct, listToMatrix_apply, matGet_eq_getD, cnfMatW, cnfVecW,
      List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hj, Option.map_some,
      Option.getD_some]; rfl
  have hcl_lits : ∀ (c : ℕ) (hc : c < M),
      let cl := ψ.getD c []
      let l0 := cl.getD 0 (0, true)
      let l1 := cl.getD 1 l0
      let l2 := cl.getD 2 l0
      l0 ∈ cl ∧ l1 ∈ cl ∧ l2 ∈ cl ∧ (∀ l ∈ cl, l = l0 ∨ l = l1 ∨ l = l2) ∧
        l0.1 < V ∧ l1.1 < V ∧ l2.1 < V := by
    intro c hc
    have hcl_eq : ψ.getD c [] = ψ[c]'hc := List.getD_eq_getElem ψ [] hc
    have hmem_cl : ψ.getD c [] ∈ ψ := hcl_eq ▸ List.getElem_mem hc
    obtain ⟨hlen1, hlen3⟩ := hcl _ hmem_cl
    have hmem_var : ∀ l ∈ ψ.getD c [], l.1 < V := fun l hl =>
      hvars l.1 (by
        simp only [CNF.vars, List.mem_map, List.mem_flatten]
        exact ⟨l, ⟨ψ.getD c [], hmem_cl, hl⟩, rfl⟩)
    set cl := ψ.getD c []
    have hl0 : cl.getD 0 (0, true) ∈ cl := by
      rw [List.getD_eq_getElem cl _ (by omega)]; exact List.getElem_mem _
    have hl1 : cl.getD 1 (cl.getD 0 (0, true)) ∈ cl := by
      by_cases h1 : 1 < cl.length
      · rw [List.getD_eq_getElem cl _ h1]; exact List.getElem_mem _
      · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega), Option.getD_none]
        exact hl0
    have hl2 : cl.getD 2 (cl.getD 0 (0, true)) ∈ cl := by
      by_cases h2 : 2 < cl.length
      · rw [List.getD_eq_getElem cl _ h2]; exact List.getElem_mem _
      · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega), Option.getD_none]
        exact hl0
    have hall : ∀ l ∈ cl, l = cl.getD 0 (0, true) ∨ l = cl.getD 1 (cl.getD 0 (0, true)) ∨
        l = cl.getD 2 (cl.getD 0 (0, true)) := by
      intro l hl
      obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hl
      have : idx = 0 ∨ idx = 1 ∨ idx = 2 := by omega
      rcases this with rfl | rfl | rfl
      · left; exact (List.getD_eq_getElem cl _ hidx).symm
      · right; left; exact (List.getD_eq_getElem cl _ hidx).symm
      · right; right; exact (List.getD_eq_getElem cl _ hidx).symm
    exact ⟨hl0, hl1, hl2, hall, hmem_var _ hl0, hmem_var _ hl1, hmem_var _ hl2⟩
  constructor
  · rintro ⟨x, hx⟩
    have hbool : ∀ (v : ℕ) (hv : v < V),
        x ⟨v, by omega⟩ = 0 ∨ x ⟨v, by omega⟩ = 1 := by
      intro v hv
      have hj := congrFun hx ⟨v, by omega⟩
      simp only [Pi.mul_apply, Pi.add_apply, hget_matU, hget_matV, hget_matW, cnfRowU, cnfRowV,
        cnfRowW, hv, ↓reduceIte, hsingle_dot, show v < nX by omega, ↓reduceDIte, one_mul,
        neg_one_mul, add_zero, hrep0] at hj
      rcases mul_eq_zero.mp hj with h0 | h1
      · exact Or.inl h0
      · exact Or.inr (by linear_combination -h1)
    let σ : ℕ → Bool := fun v => if hv : v < V then decide (x ⟨v, by omega⟩ = 1) else false
    refine ⟨σ, (CNF.eval_eq_true_iff σ ψ).mpr fun cl hcl_mem => ?_⟩
    obtain ⟨c, hc, rfl⟩ := List.mem_iff_getElem.mp hcl_mem
    have hget_c : ψ.getD c [] = ψ[c]'hc := List.getD_eq_getElem ψ [] hc
    obtain ⟨hl0, hl1, hl2, _, hv0, hv1, hv2⟩ := hcl_lits c hc
    rw [hget_c] at hl0 hl1 hl2 hv0 hv1 hv2
    let l0 := (ψ[c]'hc).getD 0 (0, true)
    let l1 := (ψ[c]'hc).getD 1 l0
    let l2 := (ψ[c]'hc).getD 2 l0
    have hlit_zero : ∀ (l : Literal ℕ) (hl : l.1 < V),
        (if l.2 then 1 - x ⟨l.1, by dsimp only [nX]; omega⟩
          else x ⟨l.1, by dsimp only [nX]; omega⟩) = 0 → σ l.1 = l.2 := by
      intro l hl hv
      rcases hbool l.1 hl with hx0 | hx1
      · cases hpol : l.2
        · simp [σ, hl, hx0]
        · simp [hpol, hx0] at hv
      · cases hpol : l.2
        · simp [hpol, hx1] at hv
        · simp [σ, hl, hx1]
    have hwire := congrFun hx ⟨V + c, by omega⟩
    simp only [Pi.mul_apply, Pi.add_apply, hget_matU, hget_matV, hget_matW, cnfRowU, cnfRowV,
      cnfRowW, show ¬ V + c < V by omega, show V + c < V + M by omega, ↓reduceIte,
      Nat.add_sub_cancel_left, hget_c, hlit_eval _ hv0, hlit_eval _ hv1, hsingle_dot,
      show V + c < nX by omega, ↓reduceDIte, one_mul, add_zero] at hwire
    have hcl_eq := congrFun hx ⟨V + M + c, by omega⟩
    simp only [Pi.mul_apply, Pi.add_apply, hget_matU, hget_matV, hget_matW, cnfRowU, cnfRowV,
      cnfRowW, show ¬ V + M + c < V by omega, show ¬ V + M + c < V + M by omega, ↓reduceIte,
      Nat.add_sub_cancel_left, hget_c, hlit_eval _ hv2, hsingle_dot,
      show V + c < nX by omega, ↓reduceDIte, one_mul, add_zero, hrep0] at hcl_eq
    rw [← hwire] at hcl_eq
    rw [Clause.eval_eq_true_iff]
    rcases mul_eq_zero.mp hcl_eq with h01 | h2
    · rcases mul_eq_zero.mp h01 with h0 | h1
      · exact ⟨l0, hl0, hlit_zero l0 hv0 h0⟩
      · exact ⟨l1, hl1, hlit_zero l1 hv1 h1⟩
    · exact ⟨l2, hl2, hlit_zero l2 hv2 h2⟩
  · rintro ⟨σ, hσ⟩
    have hsat := (CNF.eval_eq_true_iff σ ψ).mp hσ
    let litVal : Literal ℕ → E := fun l =>
      if l.2 then 1 - (if σ l.1 then 1 else 0) else (if σ l.1 then 1 else 0)
    let x : Fin nX → E := fun t =>
      if t.val < V then (if σ t.val then 1 else 0)
      else
        let cl := ψ.getD (t.val - V) []
        let l0 := cl.getD 0 (0, true)
        litVal l0 * litVal (cl.getD 1 l0)
    refine ⟨x, funext fun j => ?_⟩
    simp only [Pi.mul_apply, Pi.add_apply, hget_matU, hget_matV, hget_matW]
    by_cases hj1 : j.val < V
    · simp only [cnfRowU, cnfRowV, cnfRowW, hj1, ↓reduceIte, hsingle_dot,
        show j.val < nX by omega, ↓reduceDIte, one_mul, neg_one_mul, add_zero, hrep0]
      dsimp only [x]; simp only [hj1, ↓reduceIte]
      cases σ j.val <;> simp
    · by_cases hj2 : j.val < V + M
      · have hc : j.val - V < M := by omega
        obtain ⟨_, _, _, _, hv0, hv1, _⟩ := hcl_lits (j.val - V) hc
        simp only [cnfRowU, cnfRowV, cnfRowW, hj1, hj2, ↓reduceIte, hlit_eval _ hv0,
          hlit_eval _ hv1, hsingle_dot, show V + (j.val - V) < nX by omega, ↓reduceDIte,
          one_mul, add_zero]
        have hx_sub : ∀ (v : ℕ) (hv : v < V),
            x ⟨v, by omega⟩ = if σ v then 1 else 0 := fun v hv => by simp [x, hv]
        have hx_w : x ⟨V + (j.val - V), by omega⟩ =
            litVal ((ψ.getD (j.val - V) []).getD 0 (0, true)) *
              litVal ((ψ.getD (j.val - V) []).getD 1
                ((ψ.getD (j.val - V) []).getD 0 (0, true))) := by
          simp [x, show ¬ V + (j.val - V) < V by omega]
        rw [hx_sub _ hv0, hx_sub _ hv1, hx_w]
      · have hc : j.val - (V + M) < M := by omega
        obtain ⟨hl0, hl1, hl2, hall, hv0, hv1, hv2⟩ := hcl_lits (j.val - (V + M)) hc
        set c := j.val - (V + M)
        set cl := ψ.getD c []
        set l0 := cl.getD 0 (0, true)
        set l1 := cl.getD 1 l0
        set l2 := cl.getD 2 l0
        simp only [cnfRowU, cnfRowV, cnfRowW, hj1, hj2, ↓reduceIte,
          hsingle_dot, show V + (j.val - (V + M)) < nX by omega, ↓reduceDIte, one_mul, add_zero,
          hrep0]
        rw [show (ψ.getD (j.val - (V + M)) []).getD 2
            ((ψ.getD (j.val - (V + M)) []).getD 0 (0, true)) = l2 from rfl, hlit_eval l2 hv2]
        have hx_sub : x ⟨l2.1, by omega⟩ = if σ l2.1 then 1 else 0 := by simp [x, hv2]
        have hx_w : x ⟨V + c, by omega⟩ = litVal l0 * litVal l1 := by
          simp [x, show ¬ V + c < V by omega, cl, l0, l1]
        rw [hx_sub, hx_w]
        have hcl_mem : cl ∈ ψ := by
          have : cl = ψ[c]'hc := List.getD_eq_getElem ψ [] hc
          rw [this]; exact List.getElem_mem hc
        obtain ⟨l, hl_mem, hl_sat⟩ := (Clause.eval_eq_true_iff σ cl).mp (hsat cl hcl_mem)
        have hlit_eq0 : litVal l = 0 := by
          dsimp only [litVal]; rw [hl_sat]; cases l.2 <;> simp
        rcases hall l hl_mem with rfl | rfl | rfl
        · rw [hlit_eq0, zero_mul, zero_mul]
        · rw [hlit_eq0, mul_zero, zero_mul]
        · change (litVal l0 * litVal l1) * litVal l2 = 0; rw [hlit_eq0, mul_zero]

/-- Exact `unsatCount` formula for the bilinear AG system `agToMaxLinERaw`. -/
private theorem unsatCount_agToMaxLinERaw {E : Type*} [Field E] [Fintype E] [DecidableEq E]
    (Q V : ℕ) (ψ : CNF ℕ)
    (y : Fin ((V + ψ.length) + (((buildAGCode E Q (V + 2 * ψ.length)).2.getD 0 []).length)) → E) :
    let M := ψ.length
    let nX := V + M
    let kMsg := V + 2 * M
    let E1 := (buildAGCode E Q kMsg).1
    let Z2 := (buildAGCode E Q kMsg).2
    let nS := E1.length
    let r0 := (Z2.getD 0 []).length
    let x : Fin nX → E := fun t => y ⟨t.val, by dsimp only [nX, M]; omega⟩
    let z : Fin r0 → E := fun s => y ⟨nX + s.val, by dsimp only [nX, M, r0, Z2, kMsg]; omega⟩
    let u := listToMatrix kMsg nX (cnfMatU E V ψ) *ᵥ x + fun j => (cnfVecU E V ψ).getD j.val 0
    let v := listToMatrix kMsg nX (cnfMatV E V ψ) *ᵥ x + fun j => (cnfVecV E V ψ).getD j.val 0
    let w := listToMatrix kMsg nX (cnfMatW E V ψ) *ᵥ x + fun j => (cnfVecW E V ψ).getD j.val 0
    (rawToLinearSystem (agToMaxLinERaw E Q V ψ)).unsatCount y =
      nS * (Fintype.card E - 1) ^ 2 +
        hammingNorm ((listToMatrix nS kMsg E1 *ᵥ u) * (listToMatrix nS kMsg E1 *ᵥ v) -
          listToMatrix nS kMsg E1 *ᵥ w - listToMatrix nS r0 Z2 *ᵥ z) * Fintype.card E := by
  intro M nX kMsg E1 Z2 nS r0 x z u v w
  set pairs := fieldPairsList E
  have hpairs_len : pairs.length = Fintype.card E * Fintype.card E := length_fieldPairsList E
  have hpairs_nd : pairs.Nodup := by
    dsimp only [pairs, fieldPairsList]
    rw [List.nodup_flatMap]
    refine ⟨fun α _ => (Finset.nodup_toList _).map fun _ _ h => by injection h,
      (Finset.nodup_toList _).imp fun {α₁ α₂} hne p hp₁ hp₂ => ?_⟩
    simp only [List.mem_map] at hp₁ hp₂
    obtain ⟨_, _, rfl⟩ := hp₁
    obtain ⟨_, _, hEq⟩ := hp₂
    exact hne (congrArg Prod.fst hEq).symm
  have hpairs_mem : ∀ p : E × E, p ∈ pairs := fun ⟨α, β⟩ => by
    simp only [pairs, fieldPairsList, List.mem_flatMap, List.mem_map, Finset.mem_toList,
      Finset.mem_univ, true_and]
    exact ⟨α, β, rfl⟩
  let ePair : Fin pairs.length ≃ E × E :=
    Equiv.ofBijective (fun idx => pairs[idx.val])
      ⟨fun i j h => Fin.ext ((List.Nodup.getElem_inj_iff hpairs_nd).mp h),
       fun p => by
        obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp (hpairs_mem p)
        exact ⟨⟨idx, hidx⟩, rfl⟩⟩
  let raw := agToMaxLinERaw E Q V ψ
  let PU := matMulList nS kMsg nX E1 (cnfMatU E V ψ)
  let qU := matVecMulList nS kMsg E1 (cnfVecU E V ψ)
  let PV := matMulList nS kMsg nX E1 (cnfMatV E V ψ)
  let qV := matVecMulList nS kMsg E1 (cnfVecV E V ψ)
  let PW := matMulList nS kMsg nX E1 (cnfMatW E V ψ)
  let qW := matVecMulList nS kMsg E1 (cnfVecW E V ψ)
  let a := listToMatrix nS kMsg E1 *ᵥ u
  let b := listToMatrix nS kMsg E1 *ᵥ v
  let c := listToMatrix nS kMsg E1 *ᵥ w + listToMatrix nS r0 Z2 *ᵥ z
  have ha_eq : ∀ i : Fin nS, a i = (listToMatrix nS nX PU *ᵥ x) i + qU.getD i.val 0 := fun i => by
    dsimp only [a, u, PU, qU]
    rw [Matrix.mulVec_add, Pi.add_apply, listToMatrix_matMulList, ← Matrix.mulVec_mulVec,
      getD_matVecMulList]
  have hb_eq : ∀ i : Fin nS, b i = (listToMatrix nS nX PV *ᵥ x) i + qV.getD i.val 0 := fun i => by
    dsimp only [b, v, PV, qV]
    rw [Matrix.mulVec_add, Pi.add_apply, listToMatrix_matMulList, ← Matrix.mulVec_mulVec,
      getD_matVecMulList]
  have hw_eq : ∀ i : Fin nS,
      (listToMatrix nS kMsg E1 *ᵥ w) i = (listToMatrix nS nX PW *ᵥ x) i + qW.getD i.val 0 :=
    fun i => by
      dsimp only [w, PW, qW]
      rw [Matrix.mulVec_add, Pi.add_apply, listToMatrix_matMulList, ← Matrix.mulVec_mulVec,
        getD_matVecMulList]
  have hres_eq : ∀ (i : Fin nS) (k : Fin pairs.length),
      let idx := finProdEquiv nS pairs.length (i, k)
      let α := (ePair k).1
      let β := (ePair k).2
      ((rawToLinearSystem raw).matrix *ᵥ y - (rawToLinearSystem raw).rhs) idx =
        (a i * b i - c i) - (α - a i) * (β - b i) := by
    intro i k idx α β
    change (∑ t : Fin (nX + r0),
        (raw.2.2.1.getD (i.val * pairs.length + k.val) []).getD t.val 0 * y t) -
      raw.2.2.2.getD (i.val * pairs.length + k.val) 0 = _
    have hrow_get := getD_flatMap_constLen ([] : List E) nS pairs.length
      (fun i => pairs.map fun ab =>
        ((List.range nX).map fun t =>
          ab.2 * matGet PU i t + ab.1 * matGet PV i t - matGet PW i t) ++
        ((List.range r0).map fun s => -(matGet Z2 i s)))
      (fun _ _ => by simp) i.isLt k.isLt
    have hrhs_get := getD_flatMap_constLen (0 : E) nS pairs.length
      (fun i => pairs.map fun ab => ab.1 * ab.2 - ab.2 * qU.getD i 0 - ab.1 * qV.getD i 0 +
        qW.getD i 0)
      (fun _ _ => by simp) i.isLt k.isLt
    have hrow_k : (pairs.map fun ab =>
        ((List.range nX).map fun t => ab.2 * matGet PU i.val t + ab.1 * matGet PV i.val t -
          matGet PW i.val t) ++ ((List.range r0).map fun s => -(matGet Z2 i.val s))).getD k.val [] =
        ((List.range nX).map fun t => β * matGet PU i.val t + α * matGet PV i.val t -
          matGet PW i.val t) ++ ((List.range r0).map fun s => -(matGet Z2 i.val s)) := by
      rw [List.getD_eq_getElem _ _ (by simp), List.getElem_map]; rfl
    have hrhs_k : (pairs.map fun ab =>
        ab.1 * ab.2 - ab.2 * qU.getD i.val 0 - ab.1 * qV.getD i.val 0 +
          qW.getD i.val 0).getD k.val 0 =
        α * β - β * qU.getD i.val 0 - α * qV.getD i.val 0 + qW.getD i.val 0 := by
      rw [List.getD_eq_getElem _ _ (by simp), List.getElem_map]; rfl
    dsimp only [raw, agToMaxLinERaw]
    dsimp only [PU, PV, PW, qU, qV, qW, E1, Z2, nS, r0,
      kMsg, nX, M] at hrow_get hrhs_get hrow_k hrhs_k ⊢
    rw [show fieldPairsList E = pairs from rfl, hrow_get, hrhs_get, hrow_k, hrhs_k]
    set row_ik := ((List.range nX).map fun t =>
        β * matGet PU i.val t + α * matGet PV i.val t - matGet PW i.val t) ++
      ((List.range r0).map fun s => -(matGet Z2 i.val s))
    have hsum_split : ∑ t : Fin (nX + r0), row_ik.getD t.val 0 * y t =
        β * (listToMatrix nS nX PU *ᵥ x) i + α * (listToMatrix nS nX PV *ᵥ x) i -
          (listToMatrix nS nX PW *ᵥ x) i - (listToMatrix nS r0 Z2 *ᵥ z) i := by
      rw [Fin.sum_univ_add]
      simp only [Fin.val_castAdd, Fin.val_natAdd]
      have hleft : ∑ t : Fin nX, row_ik.getD t.val 0 * y (Fin.castAdd r0 t) =
          β * (listToMatrix nS nX PU *ᵥ x) i + α * (listToMatrix nS nX PV *ᵥ x) i -
            (listToMatrix nS nX PW *ᵥ x) i := by
        have h1 : ∀ t : Fin nX, row_ik.getD t.val 0 * y (Fin.castAdd r0 t) =
            β * (matGet PU i.val t.val * x t) + α * (matGet PV i.val t.val * x t) -
              matGet PW i.val t.val * x t := fun t => by
          dsimp only [row_ik]
          rw [List.getD_eq_getElem _ _ (by simp; omega),
            List.getElem_append_left (by simp [t.isLt]), List.getElem_map, List.getElem_range]
          change _ * x t = _; ring
        simp_rw [h1, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]; rfl
      have hright : ∑ s : Fin r0, row_ik.getD (nX + s.val) 0 * y (Fin.natAdd nX s) =
          -(listToMatrix nS r0 Z2 *ᵥ z) i := by
        have h2 : ∀ s : Fin r0, row_ik.getD (nX + s.val) 0 * y (Fin.natAdd nX s) =
            -(matGet Z2 i.val s.val * z s) := fun s => by
          dsimp only [row_ik]
          rw [List.getD_eq_getElem _ _ (by simp),
            List.getElem_append_right (by simp), List.getElem_map, List.getElem_range]
          simp only [List.length_map, List.length_range, Nat.add_sub_cancel_left]
          change -(matGet Z2 i.val s.val) * z s = _; ring
        simp_rw [h2, Finset.sum_neg_distrib]; rfl
      rw [hleft, hright]; ring
    change (∑ t : Fin (nX + r0), row_ik.getD t.val 0 * y t) -
      (α * β - β * qU.getD i.val 0 - α * qV.getD i.val 0 + qW.getD i.val 0) = _
    rw [hsum_split]
    have ha' := ha_eq i
    have hb' := hb_eq i
    have hw' := hw_eq i
    have hc' : c i = (listToMatrix nS kMsg E1 *ᵥ w) i + (listToMatrix nS r0 Z2 *ᵥ z) i := rfl
    linear_combination -β * ha' - α * hb' + hw' + hc'
  rw [LinearSystemInstance.unsatCount_eq_hammingNorm (rawToLinearSystem raw) y, hammingNorm]
  let eIdx : Fin nS × (E × E) ≃ Fin (nS * pairs.length) :=
    (Equiv.prodCongr (Equiv.refl _) ePair.symm).trans (finProdEquiv nS pairs.length)
  have hcard_bij : (Finset.univ.filter fun idx : Fin (nS * pairs.length) =>
      ((rawToLinearSystem raw).matrix *ᵥ y - (rawToLinearSystem raw).rhs) idx ≠ 0).card =
      ∑ i : Fin nS, (Finset.univ.filter fun p : E × E =>
        (a i * b i - c i) - (p.1 - a i) * (p.2 - b i) ≠ 0).card := by
    rw [← Finset.card_sigma]
    refine Finset.card_bij (fun idx _ => ⟨(eIdx.symm idx).1, (eIdx.symm idx).2⟩)
      (fun idx hidx => ?_) (fun idx₁ _ idx₂ _ heq => ?_) (fun ⟨i, p⟩ h => ?_)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sigma] at hidx ⊢
      have hidx_eq : idx =
          finProdEquiv nS pairs.length ((eIdx.symm idx).1, ePair.symm (eIdx.symm idx).2) := by
        simp [eIdx]
      rw [hidx_eq] at hidx
      have hr := hres_eq (eIdx.symm idx).1 (ePair.symm (eIdx.symm idx).2)
      simp only [Equiv.apply_symm_apply] at hr
      rwa [hr] at hidx
    · have h1 : eIdx.symm idx₁ = eIdx.symm idx₂ := Prod.ext (congrArg Sigma.fst heq)
        (by simpa using (Sigma.mk.inj_iff.mp heq).2)
      exact eIdx.symm.injective h1
    · simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and] at h
      refine ⟨eIdx (i, p), ?_, by simp⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hr := hres_eq i (ePair.symm p)
      simp only [Equiv.apply_symm_apply] at hr
      change ((rawToLinearSystem raw).matrix *ᵥ y - (rawToLinearSystem raw).rhs)
        (finProdEquiv nS pairs.length (i, ePair.symm p)) ≠ 0
      rwa [hr]
  change (Finset.univ.filter fun idx : Fin (nS * pairs.length) =>
      ((rawToLinearSystem raw).matrix *ᵥ y - (rawToLinearSystem raw).rhs) idx ≠ 0).card = _
  rw [hcard_bij]
  simp_rw [card_bilinear_ne_zero]
  have hsplit : ∑ i : Fin nS, (if a i * b i - c i = 0 then (Fintype.card E - 1) ^ 2
        else (Fintype.card E - 1) ^ 2 + Fintype.card E) =
      ∑ i : Fin nS, ((Fintype.card E - 1) ^ 2 +
        if a i * b i - c i ≠ 0 then Fintype.card E else 0) :=
    Finset.sum_congr rfl fun i _ => by by_cases h0 : a i * b i - c i = 0 <;> simp [h0]
  rw [hsplit, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul, Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, smul_eq_mul]
  congr 1
  rw [hammingNorm]
  congr 2
  ext i
  simp [a, b, c, sub_sub]

/-- Exact `unsatCount` formula for degree-`8` field descent `fieldDescentRaw`. -/
private theorem unsatCount_fieldDescentRaw {F₀ E : Type*} [Field F₀] [Fintype F₀] [DecidableEq F₀]
    [Field E] [DecidableEq E] [Algebra F₀ E]
    (b : Module.Basis (Fin 8) F₀ E) (rawE : RawLinearSystem E)
    (xF : Fin (rawE.2.1 * 8) → F₀) :
    let xE : Fin rawE.2.1 → E := fun j =>
      ∑ s : Fin 8, xF (finProdEquiv rawE.2.1 8 (j, s)) • b s
    (rawToLinearSystem (fieldDescentRaw b rawE)).unsatCount xF =
      (Fintype.card F₀ ^ 8 - Fintype.card F₀ ^ 7) *
        (rawToLinearSystem rawE).unsatCount xE := by
  intro xE
  let mE := rawE.1
  let nE := rawE.2.1
  let rowsE := rawE.2.2.1
  let rhsE := rawE.2.2.2
  let lams := functionalList F₀
  have hlams_nd : lams.Nodup := Finset.nodup_toList _
  have hlams_mem : ∀ lam : Fin 8 → F₀, lam ∈ lams := fun lam =>
    Finset.mem_toList.mpr (Finset.mem_univ lam)
  let eLam : Fin lams.length ≃ (Fin 8 → F₀) :=
    Equiv.ofBijective (fun k => lams[k.val])
      ⟨fun i j h => Fin.ext ((List.Nodup.getElem_inj_iff hlams_nd).mp h),
       fun lam => by
        obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp (hlams_mem lam)
        exact ⟨⟨k, hk⟩, rfl⟩⟩
  have hres_eq : ∀ (i : Fin mE) (k : Fin lams.length),
      ((rawToLinearSystem (fieldDescentRaw b rawE)).matrix *ᵥ xF -
        (rawToLinearSystem (fieldDescentRaw b rawE)).rhs) (finProdEquiv mE lams.length (i, k)) =
        ∑ t : Fin 8, eLam k t *
          b.repr (((rawToLinearSystem rawE).matrix *ᵥ xE - (rawToLinearSystem rawE).rhs) i) t := by
    intro i k
    change (∑ p : Fin (nE * 8),
        ((fieldDescentRaw b rawE).2.2.1.getD (i.val * lams.length + k.val) []).getD p.val 0 *
          xF p) -
      (fieldDescentRaw b rawE).2.2.2.getD (i.val * lams.length + k.val) 0 = _
    have hrow_get := getD_flatMap_constLen ([] : List F₀) mE lams.length
      (fun i => lams.map fun lam =>
        (List.range nE).flatMap fun j => (List.finRange 8).map fun s =>
          descCoeff b lam (matGet rowsE i j) s)
      (fun _ _ => by simp) i.isLt k.isLt
    have hrhs_get := getD_flatMap_constLen (0 : F₀) mE lams.length
      (fun i => lams.map fun lam => descRhs b lam (rhsE.getD i 0))
      (fun _ _ => by simp) i.isLt k.isLt
    dsimp only [fieldDescentRaw]
    dsimp only [mE, nE, rowsE, rhsE, lams] at hrow_get hrhs_get ⊢
    rw [hrow_get, hrhs_get, List.getD_eq_getElem _ _ (by rw [List.length_map]; exact k.isLt),
      List.getElem_map, List.getD_eq_getElem _ _ (by rw [List.length_map]; exact k.isLt),
      List.getElem_map]
    set lam := eLam k
    have hdot_lhs : ∑ p : Fin (nE * 8),
        (((List.range nE).flatMap fun j =>
          (List.finRange 8).map fun s => descCoeff b lam (matGet rowsE i.val j) s).getD p.val 0) *
          xF p =
        ∑ t : Fin 8, lam t * b.repr (∑ j : Fin nE, matGet rowsE i.val j * xE j) t := by
      rw [← (finProdEquiv nE 8).sum_comp, Fintype.sum_prod_type]
      have hterm : ∀ (j : Fin nE) (s : Fin 8),
          (((List.range nE).flatMap fun j =>
            (List.finRange 8).map fun s => descCoeff b lam (matGet rowsE i.val j) s).getD
              (finProdEquiv nE 8 (j, s)).val 0) * xF (finProdEquiv nE 8 (j, s)) =
          ∑ t : Fin 8, lam t * (xF (finProdEquiv nE 8 (j, s)) *
            b.repr (matGet rowsE i.val j * b s) t) := fun j s => by
        have hget_js := getD_flatMap_constLen (0 : F₀) nE 8
          (fun j => (List.finRange 8).map fun s => descCoeff b lam (matGet rowsE i.val j) s)
          (fun _ _ => by simp) j.isLt s.isLt
        change (((List.range nE).flatMap _).getD (j.val * 8 + s.val) 0) * _ = _
        rw [hget_js, List.getD_eq_getElem _ _ (by simp), List.getElem_map, List.getElem_finRange]
        change (∑ t : Fin 8, lam t * b.repr (matGet rowsE i.val j * b s) t) *
          xF (finProdEquiv nE 8 (j, s)) = _
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun t _ => by ring
      simp_rw [hterm]
      have hswap : ∀ j : Fin nE,
          ∑ s : Fin 8, ∑ t : Fin 8,
            lam t * (xF (finProdEquiv nE 8 (j, s)) * b.repr (matGet rowsE i.val j * b s) t) =
          ∑ t : Fin 8, lam t * b.repr (matGet rowsE i.val j * xE j) t := fun j => by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [← Finset.mul_sum]; congr 1
        dsimp only [xE]
        rw [Finset.mul_sum, map_sum, Finset.sum_apply']
        exact Finset.sum_congr rfl fun s _ => by
          rw [mul_smul_comm, map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
      simp_rw [hswap]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun t _ => by rw [← Finset.mul_sum, map_sum, Finset.sum_apply']
    change (∑ p : Fin (nE * 8), (((List.range nE).flatMap fun j =>
        (List.finRange 8).map fun s => descCoeff b lam (matGet rowsE i.val j) s).getD p.val 0) *
        xF p) - descRhs b lam (rhsE.getD i.val 0) = _
    rw [hdot_lhs]
    dsimp only [descRhs]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun t _ => ?_
    change lam t * b.repr _ t - lam t * b.repr _ t = lam t * b.repr (_ - _) t
    rw [map_sub, Finsupp.coe_sub, Pi.sub_apply, mul_sub]; rfl
  rw [LinearSystemInstance.unsatCount_eq_hammingNorm
    (rawToLinearSystem (fieldDescentRaw b rawE)) xF, hammingNorm]
  let eIdx : Fin mE × (Fin 8 → F₀) ≃ Fin (mE * lams.length) :=
    (Equiv.prodCongr (Equiv.refl _) eLam.symm).trans (finProdEquiv mE lams.length)
  have hcard_bij : (Finset.univ.filter fun idx : Fin (mE * lams.length) =>
      ((rawToLinearSystem (fieldDescentRaw b rawE)).matrix *ᵥ xF -
        (rawToLinearSystem (fieldDescentRaw b rawE)).rhs) idx ≠ 0).card =
      ∑ i : Fin mE, (Finset.univ.filter fun lam : Fin 8 → F₀ =>
        (∑ t : Fin 8, lam t *
          b.repr (((rawToLinearSystem rawE).matrix *ᵥ xE - (rawToLinearSystem rawE).rhs) i) t) ≠
          0).card := by
    rw [← Finset.card_sigma]
    refine Finset.card_bij (fun idx _ => ⟨(eIdx.symm idx).1, (eIdx.symm idx).2⟩)
      (fun idx hidx => ?_) (fun idx₁ _ idx₂ _ heq => ?_) (fun ⟨i, lam⟩ h => ?_)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sigma] at hidx ⊢
      have hidx_eq : idx = finProdEquiv mE lams.length
          ((eIdx.symm idx).1, eLam.symm (eIdx.symm idx).2) := by simp [eIdx]
      rw [hidx_eq] at hidx
      have hr := hres_eq (eIdx.symm idx).1 (eLam.symm (eIdx.symm idx).2)
      simp only [Equiv.apply_symm_apply] at hr; rwa [hr] at hidx
    · exact eIdx.symm.injective (Prod.ext (congrArg Sigma.fst heq)
        (by simpa using (Sigma.mk.inj_iff.mp heq).2))
    · simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and] at h
      refine ⟨eIdx (i, lam), ?_, by simp⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hr := hres_eq i (eLam.symm lam); simp only [Equiv.apply_symm_apply] at hr
      change ((rawToLinearSystem (fieldDescentRaw b rawE)).matrix *ᵥ xF -
        (rawToLinearSystem (fieldDescentRaw b rawE)).rhs)
        (finProdEquiv mE lams.length (i, eLam.symm lam)) ≠ 0; rwa [hr]
  change (Finset.univ.filter fun idx : Fin (mE * lams.length) =>
      ((rawToLinearSystem (fieldDescentRaw b rawE)).matrix *ᵥ xF -
        (rawToLinearSystem (fieldDescentRaw b rawE)).rhs) idx ≠ 0).card = _
  rw [hcard_bij]
  simp_rw [card_functional_dot_ne_zero]
  have hite : ∀ i : Fin mE,
      (if (fun t : Fin 8 => b.repr (((rawToLinearSystem rawE).matrix *ᵥ xE -
          (rawToLinearSystem rawE).rhs) i) t) = 0 then 0
        else Fintype.card F₀ ^ 8 - Fintype.card F₀ ^ 7) =
      if ((rawToLinearSystem rawE).matrix *ᵥ xE - (rawToLinearSystem rawE).rhs) i ≠ 0 then
        Fintype.card F₀ ^ 8 - Fintype.card F₀ ^ 7 else 0 := fun i => by
    have hiff : (fun t : Fin 8 => b.repr (((rawToLinearSystem rawE).matrix *ᵥ xE -
          (rawToLinearSystem rawE).rhs) i) t) = 0 ↔
        ((rawToLinearSystem rawE).matrix *ᵥ xE - (rawToLinearSystem rawE).rhs) i = 0 :=
      ⟨fun h0 => b.repr.map_eq_zero_iff.mp (Finsupp.ext fun t => congrFun h0 t),
       fun h0 => by ext t; simp [h0]⟩
    by_cases h0 : ((rawToLinearSystem rawE).matrix *ᵥ xE - (rawToLinearSystem rawE).rhs) i = 0
    · rw [ite_eq_left (hiff.mpr h0), ite_eq_right (not_not.mpr h0)]
    · rw [ite_eq_right (mt hiff.mp h0), ite_eq_left h0]
  simp_rw [hite]
  rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, smul_eq_mul, mul_comm,
    LinearSystemInstance.unsatCount_eq_hammingNorm (rawToLinearSystem rawE) xE, hammingNorm]
  rfl

/-- Clause count bound for nonempty-clause bounded-occurrence CNF formulas:
`φ.length ≤ C * φ.numVars`. -/
private theorem cnf_length_le_mul_numVars {φ : CNF ℕ} {C : ℕ}
    (hne : ∀ cl ∈ φ, cl ≠ []) (hocc : ∀ v, φ.occurrences v ≤ C) :
    φ.length ≤ C * φ.numVars := by
  have hcount : ∀ l : CNF ℕ, (∀ cl ∈ l, cl ≠ [] ∧ ∀ lit ∈ cl, lit.1 ∈ φ.vars) →
      l.length ≤ ∑ v ∈ φ.vars.toFinset,
        (l.countP fun cl => decide (∃ lit ∈ cl, lit.1 = v)) := by
    intro l hl
    induction l with
    | nil => simp
    | cons cl rest ih =>
      have hcl_ne : cl ≠ [] := (hl cl List.mem_cons_self).1
      have hcl_vars : ∀ lit ∈ cl, lit.1 ∈ φ.vars := (hl cl List.mem_cons_self).2
      have hrest := ih fun c hc => hl c (List.mem_cons_of_mem _ hc)
      cases cl with
      | nil => exact absurd rfl hcl_ne
      | cons lit0 lits =>
        have hv0 : lit0.1 ∈ φ.vars.toFinset :=
          List.mem_toFinset.mpr (hcl_vars lit0 List.mem_cons_self)
        have hstep : ∑ v ∈ φ.vars.toFinset,
            ((lit0 :: lits) :: rest).countP (fun cl => decide (∃ lit ∈ cl, lit.1 = v)) =
            (∑ v ∈ φ.vars.toFinset,
              if ∃ lit ∈ (lit0 :: lits), lit.1 = v then 1 else 0) +
            ∑ v ∈ φ.vars.toFinset,
              rest.countP (fun cl => decide (∃ lit ∈ cl, lit.1 = v)) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun v _ => ?_
          rw [List.countP_cons]
          by_cases hex : ∃ lit ∈ (lit0 :: lits), lit.1 = v
          · simp only [hex, decide_true, ↓reduceIte, add_comm]
          · simp only [hex, decide_false, Bool.false_eq_true, ↓reduceIte, zero_add, add_zero]
        have hpos : 1 ≤ ∑ v ∈ φ.vars.toFinset,
            if ∃ lit ∈ (lit0 :: lits), lit.1 = v then 1 else 0 := by
          calc 1 = (if ∃ lit ∈ (lit0 :: lits), lit.1 = lit0.1 then 1 else 0) := by
                simp
            _ ≤ _ := Finset.single_le_sum
                (f := fun v => if ∃ lit ∈ (lit0 :: lits), lit.1 = v then 1 else 0)
                (fun _ _ => Nat.zero_le _) hv0
        rw [List.length_cons, hstep]
        omega
  have hmem_all : ∀ cl ∈ φ, cl ≠ [] ∧ ∀ lit ∈ cl, lit.1 ∈ φ.vars := fun cl hcl =>
    ⟨hne cl hcl, fun lit hlit => CNF.mem_vars.mpr ⟨cl, hcl, lit.2, hlit⟩⟩
  have hsum_le : ∑ v ∈ φ.vars.toFinset, φ.occurrences v ≤ C * φ.numVars := by
    calc ∑ v ∈ φ.vars.toFinset, φ.occurrences v
        ≤ ∑ _v ∈ φ.vars.toFinset, C := Finset.sum_le_sum fun v _ => hocc v
      _ = φ.vars.toFinset.card * C := by simp
      _ = C * φ.numVars := by rw [CNF.numVars, mul_comm]
  exact (hcount φ hmem_all).trans hsum_le

/-- Literal-occurrence count bound for `3`-CNF: `φ.vars.length ≤ 3 * φ.length`. -/
private theorem cnf_vars_length_le_three_mul {φ : CNF ℕ} (h3 : ∀ cl ∈ φ, cl.length ≤ 3) :
    φ.vars.length ≤ 3 * φ.length := by
  induction φ with
  | nil => simp [CNF.vars]
  | cons cl rest ih =>
    have hcl := h3 cl List.mem_cons_self
    have hrest := ih fun c hc => h3 c (List.mem_cons_of_mem _ hc)
    simp only [CNF.vars, List.flatten_cons, List.map_append, List.length_append, List.length_map,
      List.length_cons] at hrest ⊢
    omega

/-- **Main Mathematical Specification of `cnfToGapMaxLin`:** for any finite field `F₀ : Type*`,
degree-`8` extension `E` with `|E| = Q ^ 2` (`Q = |F₀| ^ 4 ≥ 16`) and basis `b`, and any
occurrence bound `C : ℕ`, there exist explicit constants `0 < s < c < 1` and `K : ℕ` such that
`cnfToGapMaxLin F₀ E b Q` is a linear-size completeness- and soundness-preserving reduction from
bounded-occurrence `3`-SAT to `GapMaxLin F₀ c s`. -/
theorem cnfToGapMaxLin_spec (F₀ E : Type*) [Field F₀] [Fintype F₀] [DecidableEq F₀]
    [Field E] [Fintype E] [DecidableEq E] [Algebra F₀ E]
    (b : Module.Basis (Fin 8) F₀ E) {Q : ℕ} (hQ : 16 ≤ Q)
    (hcardE : Fintype.card E = Q ^ 2) (C : ℕ) :
    ∃ (c s : ℝ) (hcs : s ≤ c) (K : ℕ),
      0 < s ∧ s < c ∧ c < 1 ∧
      ∀ φ : CNF ℕ, (∀ cl ∈ φ, cl.length ≤ 3) → (∀ v, φ.occurrences v ≤ C) →
        1 ≤ (cnfToGapMaxLin F₀ E b Q φ).numEqs ∧
        (cnfToGapMaxLin F₀ E b Q φ).numVars ≤ K * φ.numVars + K ∧
        (cnfToGapMaxLin F₀ E b Q φ).numEqs ≤ K * φ.numVars + K ∧
        (φ.Satisfiable → cnfToGapMaxLin F₀ E b Q φ ∈ (GapMaxLin F₀ c s hcs).yes) ∧
        (¬ φ.Satisfiable → cnfToGapMaxLin F₀ E b Q φ ∈ (GapMaxLin F₀ c s hcs).no) := by
  let qF : ℝ := (Fintype.card F₀ : ℝ)
  let qE : ℝ := (Fintype.card E : ℝ)
  let QR : ℝ := (Q : ℝ)
  have hqF_ge : (2 : ℝ) ≤ qF := by
    have : 2 ≤ Fintype.card F₀ := Fintype.one_lt_card
    dsimp only [qF]; exact_mod_cast this
  have hQR_ge : (16 : ℝ) ≤ QR := by dsimp only [QR]; exact_mod_cast hQ
  have hqE_eq : qE = QR ^ 2 := by dsimp only [qE, QR]; exact_mod_cast hcardE
  have hqE_ge : (256 : ℝ) ≤ qE := by nlinarith
  have hqF_pos : 0 < qF := by linarith
  have hqE_pos : 0 < qE := by linarith
  have hqE1_pos : 0 < qE - 1 := by linarith
  have hQR8_pos : 0 < QR - 8 := by linarith
  have hQR1_pos : 0 < QR - 1 := by linarith
  let cE : ℝ := (2 * qE - 1) / qE ^ 2
  let gapE : ℝ := (QR - 8) / (2 * qE * (QR - 1))
  let sE : ℝ := cE - gapE
  let αF : ℝ := 1 - 1 / qF
  let cF : ℝ := 1 - αF * (1 - cE)
  let sF : ℝ := 1 - αF * (1 - sE)
  have hαF_pos : 0 < αF := by dsimp only [αF]; rw [sub_pos, div_lt_one hqF_pos]; linarith
  have hαF_lt1 : αF < 1 := by
    dsimp only [αF]; have : 0 < 1 / qF := by positivity
    linarith
  have h1cE : 1 - cE = (qE - 1) ^ 2 / qE ^ 2 := by dsimp only [cE]; field_simp; ring
  have h1cE_pos : 0 < 1 - cE := by rw [h1cE]; positivity
  have hgapE_pos : 0 < gapE := by dsimp only [gapE]; positivity
  have hsE_pos : 0 < sE := by
    have hcE_gt : 1 / qE < cE := by
      dsimp only [cE]; rw [div_lt_div_iff₀ hqE_pos (by positivity)]; nlinarith
    have hgap_lt : gapE < 1 / qE := by
      dsimp only [gapE]; rw [div_lt_div_iff₀ (by positivity) hqE_pos]; nlinarith
    dsimp only [sE]; linarith
  have hsE_lt_cE : sE < cE := by dsimp only [sE]; linarith
  have hcE_lt1 : cE < 1 := by linarith
  have hsF_pos : 0 < sF := by dsimp only [sF]; nlinarith
  have hsF_lt_cF : sF < cF := by dsimp only [sF, cF]; nlinarith
  have hcF_lt1 : cF < 1 := by dsimp only [cF]; nlinarith
  have hF_sub : ((Fintype.card F₀ ^ 8 - Fintype.card F₀ ^ 7 : ℕ) : ℝ) = αF * qF ^ 8 := by
    rw [Nat.cast_sub (Nat.pow_le_pow_right Fintype.card_pos (by omega)), Nat.cast_pow, Nat.cast_pow]
    dsimp only [αF, qF]; have hqF0 : (Fintype.card F₀ : ℝ) ≠ 0 := by linarith
    field_simp
  have hE_sub : (((Fintype.card E - 1 : ℕ) : ℝ)) ^ 2 = (1 - cE) * qE ^ 2 := by
    rw [Nat.cast_sub Fintype.card_pos, Nat.cast_one, h1cE]
    have hqE0 : qE ≠ 0 := by linarith
    dsimp only [qE]; field_simp
  let K : ℕ := max 1 (max (8 * (7 * Q + 2) * (5 * C))
    ((Q - 1) * Q * (Fintype.card E * Fintype.card E) * Fintype.card F₀ ^ 8 * (5 * C)))
  have hK1 : 1 ≤ K := le_max_left _ _
  refine ⟨cF, sF, hsF_lt_cF.le, K, hsF_pos, hsF_lt_cF, hcF_lt1, ?_⟩
  intro φ h3 hocc
  by_cases hempty : φ.isEmpty = true
  · have hφ_nil : φ = [] := List.isEmpty_iff.mp hempty
    subst hφ_nil
    rw [show cnfToGapMaxLin F₀ E b Q [] =
        rawToLinearSystem ((1, (1, ([[0]], [0]))) : RawLinearSystem F₀) by
      simp [cnfToGapMaxLin, cnfToGapMaxLinRaw]]
    refine ⟨by simp [rawToLinearSystem], by simp [rawToLinearSystem]; omega,
      by simp [rawToLinearSystem]; omega, fun _ => ?_,
      fun hnsat => absurd ⟨fun _ => false, rfl⟩ hnsat⟩
    refine mem_yes_gapMaxLin_iff.mpr ⟨fun _ => 0, ?_⟩
    have h0 : (rawToLinearSystem ((1, (1, ([[0]], [0]))) : RawLinearSystem F₀)).unsatCount
        (fun _ => 0) = 0 := by
      rw [LinearSystemInstance.unsatCount_zero_iff]; ext i; fin_cases i
      simp [rawToLinearSystem, Matrix.mulVec, dotProduct, listToMatrix_apply, matGet_eq_getD]
    rw [h0, Nat.cast_zero]; dsimp only [rawToLinearSystem]; nlinarith
  · by_cases hany : φ.any List.isEmpty = true
    · have hnil_mem : [] ∈ φ := by
        obtain ⟨cl, hcl, hcl0⟩ := List.any_eq_true.mp hany; rwa [List.isEmpty_iff.mp hcl0] at hcl
      have hnsat : ¬ φ.Satisfiable := fun ⟨σ, hσ⟩ => by
        simpa using (CNF.eval_eq_true_iff σ φ).mp hσ [] hnil_mem
      rw [show cnfToGapMaxLin F₀ E b Q φ =
          rawToLinearSystem ((1, (1, ([[0]], [1]))) : RawLinearSystem F₀) by
        simp [cnfToGapMaxLin, cnfToGapMaxLinRaw, hempty, hany]]
      refine ⟨by simp [rawToLinearSystem], by simp [rawToLinearSystem]; omega,
        by simp [rawToLinearSystem]; omega, fun hsat => absurd hsat hnsat, fun _ => ?_⟩
      refine mem_no_gapMaxLin_iff.mpr fun x => ?_
      have h1 : (rawToLinearSystem ((1, (1, ([[0]], [1]))) : RawLinearSystem F₀)).unsatCount x =
          1 := by
        rw [LinearSystemInstance.unsatCount_eq_hammingNorm, hammingNorm]
        have hres : (rawToLinearSystem ((1, (1, ([[0]], [1]))) : RawLinearSystem F₀)).matrix *ᵥ x -
            (rawToLinearSystem ((1, (1, ([[0]], [1]))) : RawLinearSystem F₀)).rhs =
            fun _ => (-1 : F₀) := by
          ext i; fin_cases i
          change (∑ j : Fin 1, (0 : F₀) * x j) - 1 = -1; simp
        have hne : (-1 : F₀) ≠ 0 := neg_ne_zero.mpr one_ne_zero
        rw [hres]; simp [hne]; rfl
      rw [h1]; dsimp only [rawToLinearSystem]; simp only [Nat.cast_one, mul_one]; linarith
    · -- Nonempty formula with all clauses nonempty!
      have hne_all : ∀ cl ∈ φ, cl ≠ [] := fun cl hcl h0 => by
        subst h0
        exact hany (List.any_eq_true.mpr ⟨[], hcl, rfl⟩)
      have hM_pos : 1 ≤ φ.length := by
        cases φ with
        | nil => simp at hempty
        | cons _ _ => simp
      set V := φ.vars.length
      set ψ := φ.compact
      set M := ψ.length
      have hM_eq : M = φ.length := CNF.length_compact φ
      have hcl_ψ : ∀ cl ∈ ψ, 1 ≤ cl.length ∧ cl.length ≤ 3 := by
        intro cl hcl
        have hmem_len : cl.length ∈ φ.map List.length := by
          rw [← CNF.map_length_compact φ]; exact List.mem_map_of_mem hcl
        obtain ⟨cl₀, hcl₀, hlen_eq⟩ := List.mem_map.mp hmem_len
        have hne0 : cl₀ ≠ [] := hne_all cl₀ hcl₀
        have h1 : 1 ≤ cl₀.length := List.length_pos_iff.mpr hne0
        have h3' := h3 cl₀ hcl₀
        omega
      have hvars_ψ : ∀ v ∈ ψ.vars, v < V := fun _ hv => CNF.mem_vars_compact_lt φ hv
      have hM_le : M ≤ C * φ.numVars := hM_eq ▸ cnf_length_le_mul_numVars hne_all hocc
      have hV_le : V ≤ 3 * M := hM_eq ▸ cnf_vars_length_le_three_mul h3
      set kMsg := V + 2 * M
      have hk_pos : 1 ≤ kMsg := by omega
      have hk_le : kMsg ≤ 5 * C * φ.numVars := by
        have : V + 2 * M ≤ 5 * M := by omega
        calc kMsg ≤ 5 * M := this
          _ ≤ 5 * (C * φ.numVars) := Nat.mul_le_mul_left 5 hM_le
          _ = 5 * C * φ.numVars := by ring
      have hcode := buildAGCode_spec (E := E) (Q := Q) (k_msg := kMsg) (by omega) hcardE hk_pos
      dsimp only at hcode
      obtain ⟨hD_le, hk_le_QD, hnS_ge, hnS_le, hE1_dim, r0', hr0'_le, hZ2_dim, hAG_comp,
        hAG_sound⟩ := hcode
      set D := (gsTowerParams Q kMsg).2.1
      set nS := (Q - 1) * Q * D - kMsg
      have hD_pos : 1 ≤ D := by
        have htp := gsTowerParams_spec (Q := Q) (k := kMsg) (by omega) hk_pos
        change 1 ≤ (gsTowerParams Q kMsg).2.1; rw [htp.2.1]; exact Nat.one_le_pow _ _ (by omega)
      have hnS_pos : 1 ≤ nS := by
        have hQ2 : 14 ≤ Q - 2 := by omega
        have h1 : 14 * 16 ≤ (Q - 2) * Q := Nat.mul_le_mul hQ2 hQ
        have : 14 * 16 * 1 ≤ (Q - 2) * Q * D := Nat.mul_le_mul h1 hD_pos
        omega
      have hE1_len : (buildAGCode E Q kMsg).1.length = nS := hE1_dim.1
      have hr0_eq : ((buildAGCode E Q kMsg).2.getD 0 []).length = r0' := by
        have h0 : 0 < (buildAGCode E Q kMsg).2.length := by rw [hZ2_dim.1]; omega
        rw [List.getD_eq_getElem _ _ h0]; exact hZ2_dim.2 _ (List.getElem_mem h0)
      have hsys_eq : cnfToGapMaxLin F₀ E b Q φ =
          rawToLinearSystem (fieldDescentRaw b (agToMaxLinERaw E Q V ψ)) := by
        simp [cnfToGapMaxLin, cnfToGapMaxLinRaw, hempty, hany, V, ψ]
      rw [hsys_eq]
      have hmE_eq : (agToMaxLinERaw E Q V ψ).1 = nS * (Fintype.card E * Fintype.card E) := by
        dsimp only [agToMaxLinERaw]; rw [hE1_len, length_fieldPairsList]
      have hnE_eq : (agToMaxLinERaw E Q V ψ).2.1 = (V + M) + r0' := by
        dsimp only [agToMaxLinERaw]; rw [hr0_eq]
      have hmF_eq : (rawToLinearSystem (fieldDescentRaw b (agToMaxLinERaw E Q V ψ))).numEqs =
          nS * (Fintype.card E * Fintype.card E) * Fintype.card F₀ ^ 8 := by
        dsimp only [rawToLinearSystem, fieldDescentRaw]; rw [hmE_eq, length_functionalList]
      have hnF_eq : (rawToLinearSystem (fieldDescentRaw b (agToMaxLinERaw E Q V ψ))).numVars =
          ((V + M) + r0') * 8 := by
        dsimp only [rawToLinearSystem, fieldDescentRaw]; rw [hnE_eq]
      have hqF8_pos : 1 ≤ Fintype.card F₀ ^ 8 := Nat.one_le_pow 8 _ Fintype.card_pos
      have hqE2_pos : 1 ≤ Fintype.card E * Fintype.card E := by
        have hpos : 1 ≤ Fintype.card E := Fintype.card_pos; nlinarith only [hpos]
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · rw [hmF_eq]; exact Nat.mul_pos (Nat.mul_pos hnS_pos hqE2_pos) hqF8_pos
      · rw [hnF_eq]
        have hr0_bd : (V + M) + r0' ≤ (7 * Q + 2) * kMsg := by
          have hr1 : r0' ≤ 6 * Q * kMsg + kMsg := by nlinarith only [hr0'_le, hD_le, hk_pos]
          have hvm : V + M ≤ kMsg := by omega
          calc (V + M) + r0' ≤ kMsg + (6 * Q * kMsg + kMsg) := by omega
            _ = (6 * Q + 2) * kMsg := by ring
            _ ≤ (7 * Q + 2) * kMsg := Nat.mul_le_mul_right _ (by omega)
        have hK_ge : 8 * (7 * Q + 2) * (5 * C) ≤ K :=
          (le_max_left _ _).trans (le_max_right _ _)
        calc ((V + M) + r0') * 8 ≤ 8 * (7 * Q + 2) * kMsg := by nlinarith only [hr0_bd]
          _ ≤ (8 * (7 * Q + 2) * (5 * C)) * φ.numVars := by nlinarith only [hk_le]
          _ ≤ K * φ.numVars + K := (Nat.mul_le_mul_right _ hK_ge).trans (Nat.le_add_right _ _)
      · rw [hmF_eq]
        have hnS_bd : nS ≤ (Q - 1) * Q * kMsg :=
          hnS_le.trans (Nat.mul_le_mul_left ((Q - 1) * Q) hD_le)
        have hK_ge : (Q - 1) * Q * (Fintype.card E * Fintype.card E) * Fintype.card F₀ ^ 8 *
            (5 * C) ≤ K := (le_max_right _ _).trans (le_max_right _ _)
        calc nS * (Fintype.card E * Fintype.card E) * Fintype.card F₀ ^ 8
            ≤ ((Q - 1) * Q * kMsg) * (Fintype.card E * Fintype.card E) * Fintype.card F₀ ^ 8 :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hnS_bd)
          _ = ((Q - 1) * Q * (Fintype.card E * Fintype.card E) * Fintype.card F₀ ^ 8) * kMsg := by
              ring
          _ ≤ ((Q - 1) * Q * (Fintype.card E * Fintype.card E) * Fintype.card F₀ ^ 8) *
                (5 * C * φ.numVars) := Nat.mul_le_mul_left _ hk_le
          _ = ((Q - 1) * Q * (Fintype.card E * Fintype.card E) * Fintype.card F₀ ^ 8 *
                (5 * C)) * φ.numVars := by ring
          _ ≤ K * φ.numVars + K := (Nat.mul_le_mul_right _ hK_ge).trans (Nat.le_add_right _ _)
      · intro hsat
        have hψ_sat : ψ.Satisfiable := (CNF.satisfiable_compact φ).mpr hsat
        obtain ⟨x, hx⟩ := (cnfTriples_satisfiable_iff (E := E) hcl_ψ hvars_ψ).mpr hψ_sat
        let u := listToMatrix kMsg (V + M) (cnfMatU E V ψ) *ᵥ x +
          fun j => (cnfVecU E V ψ).getD j.val 0
        let v := listToMatrix kMsg (V + M) (cnfMatV E V ψ) *ᵥ x +
          fun j => (cnfVecV E V ψ).getD j.val 0
        let w := listToMatrix kMsg (V + M) (cnfMatW E V ψ) *ᵥ x +
          fun j => (cnfVecW E V ψ).getD j.val 0
        obtain ⟨z', hz'⟩ := hAG_comp u v
        let r0 := ((buildAGCode E Q kMsg).2.getD 0 []).length
        let z : Fin r0 → E := fun s => z' (s.cast hr0_eq)
        let y : Fin ((V + M) + r0) → E := fun t =>
          if h : t.val < V + M then x ⟨t.val, h⟩ else z ⟨t.val - (V + M), by omega⟩
        let xF : Fin (((agToMaxLinERaw E Q V ψ).2.1) * 8) → F₀ := fun p =>
          b.repr (y (finProdEquiv _ 8 |>.symm p).1) (finProdEquiv _ 8 |>.symm p).2
        refine mem_yes_gapMaxLin_iff.mpr ⟨xF, ?_⟩
        have hdesc := unsatCount_fieldDescentRaw b (agToMaxLinERaw E Q V ψ) xF
        have hxE_eq : (fun j : Fin (agToMaxLinERaw E Q V ψ).2.1 =>
            ∑ s : Fin 8, xF (finProdEquiv _ 8 (j, s)) • b s) = y := by
          funext j; dsimp only [xF]; simp only [Equiv.symm_apply_apply]; exact b.sum_repr (y j)
        rw [hxE_eq] at hdesc
        have hE_cnt := unsatCount_agToMaxLinERaw Q V ψ y
        have hnorm0 : hammingNorm
            ((listToMatrix (buildAGCode E Q kMsg).1.length kMsg (buildAGCode E Q kMsg).1 *ᵥ u) *
              (listToMatrix (buildAGCode E Q kMsg).1.length kMsg (buildAGCode E Q kMsg).1 *ᵥ v) -
              listToMatrix (buildAGCode E Q kMsg).1.length kMsg (buildAGCode E Q kMsg).1 *ᵥ w -
              listToMatrix (buildAGCode E Q kMsg).1.length r0 (buildAGCode E Q kMsg).2 *ᵥ z) =
            0 := by
          rw [hammingNorm_eq_zero]; ext i
          simp only [Pi.sub_apply, Pi.mul_apply, Pi.zero_apply]
          have h1 := congrFun hz' ⟨i.val, hE1_len ▸ i.isLt⟩
          simp only [Pi.mul_apply, Pi.add_apply] at h1
          have hE1_mul : ∀ (v' : Fin kMsg → E),
              (listToMatrix (buildAGCode E Q kMsg).1.length kMsg (buildAGCode E Q kMsg).1 *ᵥ v') i =
                (listToMatrix nS kMsg (buildAGCode E Q kMsg).1 *ᵥ v') ⟨i.val, hE1_len ▸ i.isLt⟩ :=
            fun _ => by simp [Matrix.mulVec, dotProduct, listToMatrix_apply]
          have hZ2_z : (listToMatrix (buildAGCode E Q kMsg).1.length r0
              (buildAGCode E Q kMsg).2 *ᵥ z) i =
              (listToMatrix nS r0' (buildAGCode E Q kMsg).2 *ᵥ z') ⟨i.val, hE1_len ▸ i.isLt⟩ := by
            simp only [Matrix.mulVec, dotProduct, listToMatrix_apply, z]
            exact Finset.sum_bij (fun s _ => s.cast hr0_eq) (fun _ _ => Finset.mem_univ _)
              (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
              (fun s _ => ⟨s.cast hr0_eq.symm, Finset.mem_univ _, Fin.ext rfl⟩) (fun _ _ => rfl)
          have hw_eq : w = u * v := hx.symm
          rw [hE1_mul u, hE1_mul v, hE1_mul w, hw_eq, hZ2_z, h1]; ring
        have hx_y : (fun t : Fin (V + M) => y ⟨t.val, by omega⟩) = x := by
          funext t; simp [y, t.isLt]
        have hz_y : (fun s : Fin r0 => y ⟨V + M + s.val, by omega⟩) = z := by
          funext s; simp [y, show ¬ V + M + s.val < V + M by omega]
        dsimp only at hE_cnt
        rw [hx_y, hz_y] at hE_cnt
        change (rawToLinearSystem (agToMaxLinERaw E Q V ψ)).unsatCount y = _ at hE_cnt
        rw [hnorm0, zero_mul, add_zero, hE1_len] at hE_cnt
        rw [hdesc, hE_cnt, hmF_eq]; push_cast; rw [hF_sub]
        have hE_sq := hE_sub; dsimp only [cF, qE, qF] at hE_sq ⊢; rw [hE_sq]
        have : (1 : ℝ) - (1 - αF * (1 - cE)) = αF * (1 - cE) := by ring
        rw [this]; ring_nf; exact le_rfl
      · intro hnsat
        have hψ_nsat : ¬ ψ.Satisfiable := fun h => hnsat ((CNF.satisfiable_compact φ).mp h)
        refine mem_no_gapMaxLin_iff.mpr fun xF => ?_
        have hdesc := unsatCount_fieldDescentRaw b (agToMaxLinERaw E Q V ψ) xF
        let r0 := ((buildAGCode E Q kMsg).2.getD 0 []).length
        let y : Fin ((V + M) + r0) → E :=
          fun j => ∑ s : Fin 8, xF (finProdEquiv _ 8 (j, s)) • b s
        have hE_cnt := unsatCount_agToMaxLinERaw Q V ψ y
        dsimp only at hE_cnt
        let x : Fin (V + M) → E := fun t => y ⟨t.val, by omega⟩
        let z : Fin r0 → E := fun s => y ⟨V + M + s.val, by omega⟩
        let u := listToMatrix kMsg (V + M) (cnfMatU E V ψ) *ᵥ x +
          fun j => (cnfVecU E V ψ).getD j.val 0
        let v := listToMatrix kMsg (V + M) (cnfMatV E V ψ) *ᵥ x +
          fun j => (cnfVecV E V ψ).getD j.val 0
        let w := listToMatrix kMsg (V + M) (cnfMatW E V ψ) *ᵥ x +
          fun j => (cnfVecW E V ψ).getD j.val 0
        have huv_ne_w : u * v ≠ w := fun heq =>
          hψ_nsat ((cnfTriples_satisfiable_iff (E := E) hcl_ψ hvars_ψ).mp ⟨x, heq⟩)
        let z' : Fin r0' → E := fun s => z (s.cast hr0_eq.symm)
        have hsound := hAG_sound u v w huv_ne_w z'
        have hZ2_cast : ∀ (i : Fin (buildAGCode E Q kMsg).1.length),
            (listToMatrix (buildAGCode E Q kMsg).1.length r0 (buildAGCode E Q kMsg).2 *ᵥ z) i =
              (listToMatrix nS r0' (buildAGCode E Q kMsg).2 *ᵥ z') ⟨i.val, hE1_len ▸ i.isLt⟩ :=
          fun i => by
            simp only [Matrix.mulVec, dotProduct, listToMatrix_apply, z']
            exact Finset.sum_bij (fun s _ => s.cast hr0_eq) (fun _ _ => Finset.mem_univ _)
              (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
              (fun s _ => ⟨s.cast hr0_eq.symm, Finset.mem_univ _, Fin.ext rfl⟩)
              (fun s _ => congrArg (fun a => matGet (buildAGCode E Q kMsg).2 i.val s.val * z a)
                (Fin.ext rfl))
        have hnorm_eq : hammingNorm
            ((listToMatrix (buildAGCode E Q kMsg).1.length kMsg (buildAGCode E Q kMsg).1 *ᵥ u) *
              (listToMatrix (buildAGCode E Q kMsg).1.length kMsg (buildAGCode E Q kMsg).1 *ᵥ v) -
              listToMatrix (buildAGCode E Q kMsg).1.length kMsg (buildAGCode E Q kMsg).1 *ᵥ w -
              listToMatrix (buildAGCode E Q kMsg).1.length r0 (buildAGCode E Q kMsg).2 *ᵥ z) =
            hammingNorm
              ((listToMatrix nS kMsg (buildAGCode E Q kMsg).1 *ᵥ u) *
                (listToMatrix nS kMsg (buildAGCode E Q kMsg).1 *ᵥ v) -
                listToMatrix nS kMsg (buildAGCode E Q kMsg).1 *ᵥ w -
                listToMatrix nS r0' (buildAGCode E Q kMsg).2 *ᵥ z') := by
          simp only [hammingNorm]
          refine Finset.card_bij (fun i _ => (⟨i.val, hE1_len ▸ i.isLt⟩ : Fin nS))
            (fun i hi => ?_) (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
            (fun i hi => ?_)
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Pi.sub_apply,
              Pi.mul_apply] at hi ⊢
            rwa [← hZ2_cast i]
          · refine ⟨⟨i.val, hE1_len.symm ▸ i.isLt⟩, ?_, Fin.ext rfl⟩
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Pi.sub_apply,
              Pi.mul_apply] at hi ⊢
            rwa [hZ2_cast ⟨i.val, hE1_len.symm ▸ i.isLt⟩]
        have hE_lb : nS * (Fintype.card E - 1) ^ 2 + (nS - 6 * Q * D) * Fintype.card E ≤
            (rawToLinearSystem (agToMaxLinERaw E Q V ψ)).unsatCount y := by
          rw [hE_cnt, hnorm_eq, hE1_len]
          exact Nat.add_le_add_left (Nat.mul_le_mul_right _ hsound) _
        have hE_real_strict : (1 - sE) * (nS : ℝ) * qE ^ 2 <
            ((rawToLinearSystem (agToMaxLinERaw E Q V ψ)).unsatCount y : ℝ) := by
          have hsub_ge : (Q - 8 : ℝ) * QR * (D : ℝ) ≤ ((nS - 6 * Q * D : ℕ) : ℝ) := by
            have h1 : (Q - 8) * Q * D ≤ nS - 6 * Q * D := by
              have h2 : (Q - 2) * Q * D = (Q - 8) * Q * D + 6 * Q * D := by
                zify [show 2 ≤ Q by omega, show 8 ≤ Q by omega]; ring
              omega
            have h1R : (((Q - 8) * Q * D : ℕ) : ℝ) ≤ ((nS - 6 * Q * D : ℕ) : ℝ) := by
              exact_mod_cast h1
            have hQ8 : (((Q - 8 : ℕ) : ℝ)) = QR - 8 := by
              dsimp only [QR]; rw [Nat.cast_sub (by omega)]; norm_num
            simpa [Nat.cast_mul, hQ8, QR] using h1R
          have hnS_leR : (nS : ℝ) ≤ (QR - 1) * QR * (D : ℝ) := by
            have h1 : (nS : ℝ) ≤ (((Q - 1) * Q * D : ℕ) : ℝ) := by exact_mod_cast hnS_le
            have hQ1 : (((Q - 1 : ℕ) : ℝ)) = QR - 1 := by
              dsimp only [QR]; rw [Nat.cast_sub (by omega)]; norm_num
            simpa [Nat.cast_mul, hQ1, QR] using h1
          have hfrac_gt : gapE * (nS : ℝ) * qE ^ 2 < ((nS - 6 * Q * D : ℕ) : ℝ) * qE := by
            have hnS_posR : (0 : ℝ) < nS := by exact_mod_cast hnS_pos
            have hstep1 : gapE * (nS : ℝ) * qE ^ 2 < ((QR - 8) / (QR - 1)) * (nS : ℝ) * qE := by
              have h1 : gapE * (nS : ℝ) * qE ^ 2 = ((QR - 8) / (QR - 1)) * (nS : ℝ) * qE / 2 := by
                dsimp only [gapE]; have := hqE_pos.ne'; have := hQR1_pos.ne'; field_simp
              have hpos : 0 < ((QR - 8) / (QR - 1)) * (nS : ℝ) * qE := by positivity
              linarith only [h1, hpos]
            have hstep2 : ((QR - 8) / (QR - 1)) * (nS : ℝ) ≤ (QR - 8) * QR * (D : ℝ) := by
              rw [div_mul_eq_mul_div, div_le_iff₀ hQR1_pos]; nlinarith only [hnS_leR, hQR8_pos]
            have hstep3 := mul_le_mul_of_nonneg_right (hstep2.trans hsub_ge) hqE_pos.le
            linarith only [hstep1, hstep3]
          have hE_lbR : (nS : ℝ) * ((Fintype.card E - 1 : ℕ) : ℝ) ^ 2 +
              ((nS - 6 * Q * D : ℕ) : ℝ) * qE ≤
              ((rawToLinearSystem (agToMaxLinERaw E Q V ψ)).unsatCount y : ℝ) := by
            dsimp only [qE]; exact_mod_cast hE_lb
          rw [hE_sub] at hE_lbR
          have h1sE : (1 - sE) * (nS : ℝ) * qE ^ 2 =
              (nS : ℝ) * ((1 - cE) * qE ^ 2) + gapE * (nS : ℝ) * qE ^ 2 := by
            dsimp only [sE]; ring
          linarith only [hfrac_gt, hE_lbR, h1sE]
        have hdesc' : (rawToLinearSystem (fieldDescentRaw b (agToMaxLinERaw E Q V ψ))).unsatCount
              xF = (Fintype.card F₀ ^ 8 - Fintype.card F₀ ^ 7) *
                (rawToLinearSystem (agToMaxLinERaw E Q V ψ)).unsatCount y := hdesc
        rw [hdesc', hmF_eq]; push_cast; rw [hF_sub]
        have h1sF : (1 : ℝ) - sF = αF * (1 - sE) := by dsimp only [sF]; ring
        rw [h1sF]
        have hmul_lt := mul_lt_mul_of_pos_left hE_real_strict
          (show (0 : ℝ) < αF * qF ^ 8 by positivity)
        have hEqL : αF * (1 - sE) * ((nS : ℝ) * (qE * qE) * qF ^ 8) =
            αF * qF ^ 8 * ((1 - sE) * (nS : ℝ) * qE ^ 2) := by ring
        dsimp only [qE, qF] at hEqL hmul_lt ⊢; linarith only [hEqL, hmul_lt]

end ReductionProofs

end PaperLib.Computability
