module

public import PaperLib.LowDimTopology.Plumbing.DiscriminantGroup.Basic
public import PaperLib.LowDimTopology.Plumbing.HirzebruchJungDuality
public import TauCeti.LinearAlgebra.IntegralLattice.Orthogonal.Sum
public import TauCeti.LinearAlgebra.IntegralLattice.RankOne.Basic
public import TauCeti.LinearAlgebra.IntegralLattice.RootLattice.TypeE.Basic
public import TauCeti.LowDimTopology.Plumbing.BlowUp
public import TauCeti.LowDimTopology.Plumbing.EdgeBlowUp

import all PaperLib.LowDimTopology.Plumbing.HirzebruchJungDuality
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.LinearAlgebra.IntegralLattice.Discriminant.Operations
import TauCeti.LinearAlgebra.IntegralLattice.Even
import TauCeti.LinearAlgebra.IntegralLattice.Gram
import TauCeti.LinearAlgebra.IntegralLattice.Signature
import TauCeti.LinearAlgebra.Matrix.Block

/-!
# Seifert Star Plumbings, Hirzebruch–Jung Continuants, and Neumann Blowup Calculus

This module develops four algebraic and lattice-theoretic foundations for plumbed three-manifolds
and Seifert fibered rational homology spheres:

1. **Hirzebruch–Jung linear chains and cofactor continuants**: establishes the general `(0, 0)`
   adjugate identity for arbitrary linear plumbings via truncation of the initial vertex, and
   specializes to Hirzebruch–Jung chains `hjLinearPlumbing p q`, proving `(-M).det = p`,
   `M.det = (-1)^k * p`, `(-M).adjugate 0 0 = q`, `hjMatrix l 0 0 = p`, `hjMatrix l 1 0 = q`,
   negative definiteness, and `Nat.card BoundaryH1 = p`
   (`hirzebruchJungChain_continuantDet_eq_p`).
2. **Star-shaped Seifert plumbing determinants and rational Euler number**: proves unconditionally
   over `ℤ` via row/column multilinearity and block-diagonal cofactor expansion that for any
   star plumbing `P := starPlumbing b len w` with positive leg lengths,
   `(-P.intersectionMatrix).det = b * ∏ i, α i - ∑ i, β i * ∏ k ≠ i, α k`, where `α i` and `β i`
   are the continuant and tail continuant of the `i`-th leg. Specializing to `hjStarPlumbing b p q`
   yields `seifertStarPlumbing_intersectionDet_euler`, linking the determinant to the rational
   Euler number `e = b - ∑ q_i / p_i`, negative definiteness, and `Nat.card BoundaryH1`.
3. **Neumann blowup/blowdown calculus and linking form isometry**: constructs explicit integral
   lattice isometries identifying the negated intersection lattice of both vertex blowups
   `P.blowUpVertex v` and edge blowups `P.blowUpEdge u v h` with
   `P.negatedIntegralLattice.orthogonalSum (rankOne 1)`. Deduces determinant negation, signature
   shift by `-1` on the intersection lattice, preservation of negative definiteness, unconditional
   `ℤ`-linear isomorphisms on `BoundaryH1`, `FiniteBilinearModule.Isometry` on
   `discriminantBilinearModule` preserving the linking pairing, and Neumann `±1`-leaf absorption
   on continuants and linear plumbings (`neumannBlowupBlowdown_discriminantGroup_iso`).
4. **Poincaré homology sphere `Σ(2, 3, 5)` = `E₈` and non-unimodular witnesses**: constructs an
   explicit lattice isometry `brieskorn235StarPlumbing.negatedIntegralLattice ≃ typeE₈RootLattice`,
   deducing unimodularity, evenness, `det = 1`, and trivial `BoundaryH1`
   (`poincareSphereE8_starPlumbing_witness`), complemented by a non-unimodular star-plumbing
   witness (`det = 31`) illustrating blowup discriminant preservation.

All results are proved under standard Lean axioms.
-/

public section

namespace LowDimTopology.WuCerfSeifertPlumb

open TauCeti TauCeti.PlumbingGraph TauCeti.IntegralLattice
open scoped BigOperators Matrix

/-! ### Section 1: Hirzebruch–Jung Linear Chains and Cofactor/Adjugate Identities -/

/-- The `(0, 0)` adjugate entry of any `(n + 1) × (n + 1)` matrix over a commutative ring equals
the determinant of its principal `Fin.succ` minor. -/
theorem adjugate_zero_zero_eq_det_submatrix_succ {n : ℕ} {R : Type*} [CommRing R]
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) R) :
    A.adjugate 0 0 = (A.submatrix Fin.succ Fin.succ).det := by
  rw [Matrix.adjugate_apply, Matrix.det_succ_row_zero, Finset.sum_eq_single (0 : Fin (n + 1))]
  · simp [Matrix.updateRow_self, Matrix.submatrix]
  · intro j _ hj; simp [Matrix.updateRow_self, Pi.single_eq_of_ne hj]
  · intro h; exact (h (Finset.mem_univ _)).elim

/-- Deleting vertex `0` from the negated intersection matrix of a linear plumbing yields the
negated intersection matrix of the truncated tail linear plumbing. -/
theorem submatrix_succ_neg_linearPlumbing_intersectionMatrix {n : ℕ} (w : Fin (n + 1) → ℤ) :
    (-(linearPlumbing w).intersectionMatrix).submatrix Fin.succ Fin.succ =
      -(linearPlumbing (w ∘ Fin.succ)).intersectionMatrix := by
  ext i j
  simp only [Matrix.submatrix_apply, Matrix.neg_apply, intersectionMatrix_apply,
    linearPlumbing_weight, linearPlumbing_adj, Function.comp_apply, Fin.succ_inj,
    Fin.val_succ, add_left_inj]

/-- The `(0, 0)` adjugate entry of the negated intersection matrix of an arbitrary linear plumbing
equals the minus-continuant of its tail weight list. -/
@[simp, grind =]
theorem adjugate_zero_zero_neg_linearPlumbing {n : ℕ} (w : Fin (n + 1) → ℤ) :
    (-(linearPlumbing w).intersectionMatrix).adjugate 0 0 =
      minusContinuant (List.ofFn (fun i : Fin (n + 1) ↦ -w i)).tail := by
  rw [adjugate_zero_zero_eq_det_submatrix_succ,
    submatrix_succ_neg_linearPlumbing_intersectionMatrix,
    det_neg_linearPlumbing_intersectionMatrix, List.ofFn_succ]
  rfl

/-- The linear plumbing associated with the Hirzebruch–Jung continued fraction expansion of `p / q`,
carrying negative framings `-a_j` along the path graph. -/
def hjLinearPlumbing (p q : ℕ) : PlumbingGraph (Fin (hjExpand p q).length) :=
  linearPlumbing (fun j : Fin (hjExpand p q).length ↦ -(hjExpand p q)[j.1])

theorem hjLinearPlumbing_def (p q : ℕ) :
    hjLinearPlumbing p q =
      linearPlumbing (fun j : Fin (hjExpand p q).length ↦ -(hjExpand p q)[j.1]) := by
  rfl

@[simp, grind =]
theorem hjLinearPlumbing_weight (p q : ℕ) (j : Fin (hjExpand p q).length) :
    (hjLinearPlumbing p q).weight j = -(hjExpand p q)[j.1] := by
  rw [hjLinearPlumbing_def, linearPlumbing_weight]

@[simp, grind =]
theorem hjLinearPlumbing_adj (p q : ℕ) (i j : Fin (hjExpand p q).length) :
    (hjLinearPlumbing p q).toSimpleGraph.Adj i j ↔
      (i : ℕ) + 1 = (j : ℕ) ∨ (j : ℕ) + 1 = (i : ℕ) := by
  rw [hjLinearPlumbing_def, linearPlumbing_adj]

private theorem list_ofFn_neg_neg_getElem (l : List ℤ) :
    List.ofFn (fun j : Fin l.length ↦ -(-l[j.1])) = l := by
  apply List.ext_getElem
  · simp
  · intro i _ _; simp

/-- The negated intersection determinant of the Hirzebruch–Jung linear plumbing of `p / q` is
`p`. -/
theorem det_neg_hjLinearPlumbing {p q : ℕ} (hq : 0 < q) (hqp : q < p) (hcop : Nat.Coprime p q) :
    (-(hjLinearPlumbing p q).intersectionMatrix).det = (p : ℤ) := by
  rw [hjLinearPlumbing_def, det_neg_linearPlumbing_intersectionMatrix,
    list_ofFn_neg_neg_getElem, minusContinuant_hjExpand hq hqp hcop]

/-- The intersection determinant of the Hirzebruch–Jung linear plumbing of `p / q` is
`(-1)^length * p`. -/
theorem det_hjLinearPlumbing {p q : ℕ} (hq : 0 < q) (hqp : q < p) (hcop : Nat.Coprime p q) :
    (hjLinearPlumbing p q).intersectionMatrix.det =
      (-1 : ℤ) ^ (hjExpand p q).length * (p : ℤ) := by
  rw [hjLinearPlumbing_def, det_linearPlumbing_intersectionMatrix,
    list_ofFn_neg_neg_getElem, minusContinuant_hjExpand hq hqp hcop]

private theorem adjugate_zero_zero_neg_linearPlumbing_of_pos {n : ℕ} (hn : 0 < n)
    (w : Fin n → ℤ) :
    (-(linearPlumbing w).intersectionMatrix).adjugate ⟨0, hn⟩ ⟨0, hn⟩ =
      minusContinuant (List.ofFn (fun i : Fin n ↦ -w i)).tail := by
  cases n with
  | zero => exact (Nat.not_lt_zero 0 hn).elim
  | succ _ => exact adjugate_zero_zero_neg_linearPlumbing w

/-- The `(0, 0)` adjugate entry of the negated intersection matrix of `hjLinearPlumbing p q`
equals `q`. -/
theorem adjugate_zero_zero_neg_hjLinearPlumbing {p q : ℕ}
    (hq : 0 < q) (hqp : q < p) (hcop : Nat.Coprime p q) :
    (-(hjLinearPlumbing p q).intersectionMatrix).adjugate
        ⟨0, List.length_pos_of_ne_nil (hjExpand_ne_nil hq hqp hcop)⟩
        ⟨0, List.length_pos_of_ne_nil (hjExpand_ne_nil hq hqp hcop)⟩ = (q : ℤ) := by
  rw [hjLinearPlumbing_def,
    adjugate_zero_zero_neg_linearPlumbing_of_pos
      (List.length_pos_of_ne_nil (hjExpand_ne_nil hq hqp hcop)),
    list_ofFn_neg_neg_getElem, minusContinuant_tail_hjExpand hq hqp hcop]

/-- Complete Hirzebruch–Jung linear leg package: for coprime `0 < q < p`, the linear plumbing
associated with `l := hjExpand p q` has negated intersection determinant `p`, intersection
determinant `(-1)^l.length * p`, `(0, 0)` adjugate entry `q`, continuant matrix entries
`hjMatrix l 0 0 = p` and `hjMatrix l 1 0 = q`, is negative definite, and has boundary first
homology of cardinality `p`. -/
theorem hirzebruchJungChain_continuantDet_eq_p {p q : ℕ}
    (hq : 0 < q) (hqp : q < p) (hcop : Nat.Coprime p q) :
    let l := hjExpand p q
    let P := linearPlumbing (fun j : Fin l.length ↦ -l[j.1])
    let i₀ : Fin l.length := ⟨0, List.length_pos_of_ne_nil (hjExpand_ne_nil hq hqp hcop)⟩
    (-P.intersectionMatrix).det = (p : ℤ) ∧
    P.intersectionMatrix.det = (-1 : ℤ) ^ l.length * (p : ℤ) ∧
    (-P.intersectionMatrix).adjugate i₀ i₀ = (q : ℤ) ∧
    hjMatrix l 0 0 = (p : ℤ) ∧
    hjMatrix l 1 0 = (q : ℤ) ∧
    P.IsNegativeDefinite ∧
    Nat.card P.BoundaryH1 = p := by
  intro l P i₀
  have hne : l ≠ [] := hjExpand_ne_nil hq hqp hcop
  have hdetNeg : (-P.intersectionMatrix).det = (p : ℤ) :=
    det_neg_hjLinearPlumbing hq hqp hcop
  have hdet : P.intersectionMatrix.det = (-1 : ℤ) ^ l.length * (p : ℤ) :=
    det_hjLinearPlumbing hq hqp hcop
  have hadj : (-P.intersectionMatrix).adjugate i₀ i₀ = (q : ℤ) :=
    adjugate_zero_zero_neg_hjLinearPlumbing hq hqp hcop
  have hmat00 : hjMatrix l 0 0 = (p : ℤ) := by
    rw [hjMatrix_zero_zero, minusContinuant_hjExpand hq hqp hcop]
  have hmat10 : hjMatrix l 1 0 = (q : ℤ) := by
    rcases List.exists_cons_of_ne_nil hne with ⟨a, rest, hcons⟩
    have htail : rest = l.tail := by simp [hcons]
    rw [hcons, hjMatrix_cons_one_zero, htail, minusContinuant_tail_hjExpand hq hqp hcop]
  have hnd : P.IsNegativeDefinite := by
    apply linearPlumbing_isNegativeDefinite
    intro j
    have h2 : 2 ≤ l[j.1] := two_le_of_mem_hjExpand hq hqp hcop (List.getElem_mem j.2)
    linarith
  have hcard : Nat.card P.BoundaryH1 = p := by
    rw [hnd.natCard_boundaryH1, hdet, Int.natAbs_mul, Int.natAbs_pow]
    simp
  exact ⟨hdetNeg, hdet, hadj, hmat00, hmat10, hnd, hcard⟩

/-! ### Section 2: Star-Shaped Seifert Plumbing Determinant and Rational Euler Number -/

/-- The rational Seifert Euler number `e = b - ∑ i, q_i / p_i` of a star-shaped Seifert
plumbing with central framing `-b` and Hirzebruch–Jung legs `(p_i, q_i)`. -/
def seifertEulerNumber (b : ℤ) {r : ℕ} (p q : Fin r → ℕ) : ℚ :=
  (b : ℚ) - ∑ i : Fin r, (q i : ℚ) / (p i : ℚ)

theorem seifertEulerNumber_def (b : ℤ) {r : ℕ} (p q : Fin r → ℕ) :
    seifertEulerNumber b p q = (b : ℚ) - ∑ i : Fin r, (q i : ℚ) / (p i : ℚ) := by
  rfl

@[simp, grind =]
theorem seifertEulerNumber_eq (b : ℤ) {r : ℕ} (p q : Fin r → ℕ) :
    seifertEulerNumber b p q = (b : ℚ) - ∑ i : Fin r, (q i : ℚ) / (p i : ℚ) := by
  rfl

private theorem neg_starPlumbing_intersectionMatrix_none_some (b : ℤ) {r : ℕ}
    (len : Fin r → ℕ) (w : ∀ i : Fin r, Fin (len i) → ℤ) (i : Fin r) (j : Fin (len i)) :
    (-(starPlumbing b len w).intersectionMatrix) none (some ⟨i, j⟩) =
      if j.1 = 0 then -1 else 0 := by
  simp only [Matrix.neg_apply, intersectionMatrix_apply, reduceCtorEq, ↓reduceIte,
    starPlumbing_adj_none_some, zero_add]
  split_ifs <;> norm_num

private theorem neg_starPlumbing_intersectionMatrix_some_none (b : ℤ) {r : ℕ}
    (len : Fin r → ℕ) (w : ∀ i : Fin r, Fin (len i) → ℤ) (i : Fin r) (j : Fin (len i)) :
    (-(starPlumbing b len w).intersectionMatrix) (some ⟨i, j⟩) none =
      if j.1 = 0 then -1 else 0 := by
  simp only [Matrix.neg_apply, intersectionMatrix_apply, reduceCtorEq, ↓reduceIte,
    starPlumbing_adj_some_none, zero_add]
  split_ifs <;> norm_num

private theorem neg_starPlumbing_intersectionMatrix_some_some (b : ℤ) {r : ℕ}
    (len : Fin r → ℕ) (w : ∀ i : Fin r, Fin (len i) → ℤ)
    (u v : Σ i : Fin r, Fin (len i)) :
    (-(starPlumbing b len w).intersectionMatrix) (some u) (some v) =
      Matrix.blockDiagonal' (fun i : Fin r ↦ -(linearPlumbing (w i)).intersectionMatrix) u v := by
  rcases u with ⟨i, j⟩
  rcases v with ⟨i', j'⟩
  by_cases hi : i = i'
  · subst hi
    simp only [Matrix.neg_apply, intersectionMatrix_apply, starPlumbing_weight_some,
      starPlumbing_adj_some_some, true_and, Matrix.blockDiagonal'_apply_eq,
      linearPlumbing_weight, linearPlumbing_adj, Option.some.injEq, Sigma.mk.inj_iff,
      heq_eq_eq, true_and]
  · simp only [Matrix.neg_apply, intersectionMatrix_apply, starPlumbing_adj_some_some, hi,
      false_and, ↓reduceIte, Matrix.blockDiagonal'_apply_ne _ _ _ hi, Option.some.injEq,
      Sigma.mk.inj_iff, neg_zero, add_zero]

private theorem transpose_updateCol_eq {α : Type*} [DecidableEq α]
    (M : Matrix α α ℤ) (c : α) (v : α → ℤ) :
    (M.updateCol c v)ᵀ = Mᵀ.updateRow c v := by
  ext i j
  by_cases hi : i = c
  · subst hi; simp [Matrix.updateRow_self, Matrix.updateCol_self]
  · simp [Matrix.updateRow_ne hi, Matrix.updateCol_ne hi]

private theorem det_updateRow_none_single_none {α : Type*} [Fintype α] [DecidableEq α]
    (M : Matrix (Option α) (Option α) ℤ) :
    (M.updateRow none (Pi.single none 1)).det = (M.submatrix some some).det := by
  let e : Option α ≃ Unit ⊕ α := (Equiv.optionEquivSumPUnit α).trans (Equiv.sumComm α PUnit)
  rw [← Matrix.det_reindex_self e]
  have hblk : Matrix.reindex e e (M.updateRow none (Pi.single none 1)) =
      Matrix.fromBlocks (1 : Matrix Unit Unit ℤ) 0
        (Matrix.of fun a (_ : Unit) ↦ M (some a) none) (M.submatrix some some) := by
    ext x y
    rcases x with ⟨⟩ | a <;> rcases y with ⟨⟩ | b <;>
      simp [e, Matrix.reindex_apply, Matrix.updateRow_self, Matrix.updateRow_ne]
  rw [hblk, Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, one_mul]

private theorem det_updateCol_none_single_none {α : Type*} [Fintype α] [DecidableEq α]
    (M : Matrix (Option α) (Option α) ℤ) :
    (M.updateCol none (Pi.single none 1)).det = (M.submatrix some some).det := by
  rw [← Matrix.det_transpose, transpose_updateCol_eq, det_updateRow_none_single_none,
    ← Matrix.det_transpose]
  rfl

private theorem det_updateRow_single_updateCol_single {α : Type*} [Fintype α] [DecidableEq α]
    (M : Matrix (Option α) (Option α) ℤ) (a b : α) :
    ((M.updateRow none (Pi.single (some a) 1)).updateCol none (Pi.single (some b) 1)).det =
      -((M.submatrix some some).updateRow b (Pi.single a 1)).det := by
  let A := (M.updateRow none (Pi.single (some a) 1)).updateCol none (Pi.single (some b) 1)
  let σ : Equiv.Perm (Option α) := Equiv.swap none (some b)
  have hswap : (A.submatrix σ id).det = -A.det := by
    rw [Matrix.det_permute, Equiv.Perm.sign_swap (by simp : (none : Option α) ≠ some b)]; simp
  have hcol : A.submatrix σ id = (A.submatrix σ id).updateCol none (Pi.single none 1) := by
    ext x y
    by_cases hy : y = none
    · subst hy; rw [Matrix.updateCol_self]
      cases x with
      | none => simp [A, σ, Matrix.submatrix_apply, Matrix.updateCol_self]
      | some c =>
        by_cases hcb : c = b
        · subst hcb; simp [A, σ, Matrix.submatrix_apply, Matrix.updateCol_self]
        · have h1 : σ (some c) = some c :=
            Equiv.swap_apply_of_ne_of_ne (by simp) (by simp [hcb])
          simp [A, σ, h1, Matrix.submatrix_apply, Matrix.updateCol_self,
            Pi.single_eq_of_ne (by simp [hcb] : (some c : Option α) ≠ some b)]
    · rw [Matrix.updateCol_ne hy]
  have hsub : (A.submatrix σ id).submatrix some some =
      (M.submatrix some some).updateRow b (Pi.single a 1) := by
    ext c d
    by_cases hcb : c = b
    · subst hcb
      simp only [Matrix.submatrix_apply, id_eq, Matrix.updateRow_self, A, σ,
        Equiv.swap_apply_right, Matrix.updateCol_ne (Option.some_ne_none d)]
      by_cases hda : d = a
      · subst hda; simp
      · simp [Pi.single_eq_of_ne hda,
          Pi.single_eq_of_ne (by simp [hda] : (some d : Option α) ≠ some a)]
    · have h1 : σ (some c) = some c := Equiv.swap_apply_of_ne_of_ne (by simp) (by simp [hcb])
      simp [Matrix.submatrix_apply, Matrix.updateRow_ne hcb, A, h1]
  have hdet := det_updateCol_none_single_none (A.submatrix σ id)
  rw [← hcol, hsub] at hdet; linarith

private theorem det_blockDiagonal'_updateRow_same {r : ℕ} {len : Fin r → ℕ}
    (A : ∀ i : Fin r, Matrix (Fin (len i)) (Fin (len i)) ℤ)
    (i : Fin r) (j₀ : Fin (len i)) :
    ((Matrix.blockDiagonal' A).updateRow ⟨i, j₀⟩ (Pi.single ⟨i, j₀⟩ 1)).det =
      (A i).adjugate j₀ j₀ * ∏ k ∈ Finset.univ.erase i, (A k).det := by
  let B : ∀ k : Fin r, Matrix (Fin (len k)) (Fin (len k)) ℤ :=
    fun k ↦ if h : k = i then h ▸ (A i).updateRow j₀ (Pi.single j₀ 1) else A k
  have hEq :
      (Matrix.blockDiagonal' A).updateRow ⟨i, j₀⟩ (Pi.single ⟨i, j₀⟩ 1) =
        Matrix.blockDiagonal' B := by
    ext ⟨k, j⟩ ⟨k', j'⟩
    by_cases hki : k = i
    · subst hki
      by_cases hjj : j = j₀
      · subst hjj
        rw [Matrix.updateRow_self]
        by_cases hk' : k = k'
        · subst hk'
          simp only [Matrix.blockDiagonal'_apply_eq, B, ↓reduceDIte, Matrix.updateRow_self]
          by_cases hj' : j' = j
          · subst hj'; simp
          · simp [Pi.single_eq_of_ne hj',
              Pi.single_eq_of_ne (by simp [hj'] : (⟨k, j'⟩ : Σ m, Fin (len m)) ≠ ⟨k, j⟩)]
        · rw [Matrix.blockDiagonal'_apply_ne _ _ _ hk']
          have hne : (⟨k', j'⟩ : Σ m, Fin (len m)) ≠ ⟨k, j⟩ :=
            fun h ↦ hk' (congrArg Sigma.fst h).symm
          exact Pi.single_eq_of_ne (M := fun _ ↦ ℤ) hne (1 : ℤ)
      · rw [Matrix.updateRow_ne (by intro h; exact hjj (eq_of_heq (Sigma.mk.inj h).2))]
        by_cases hk' : k = k'
        · subst hk'; simp [Matrix.blockDiagonal'_apply_eq, B, Matrix.updateRow_ne hjj]
        · simp [Matrix.blockDiagonal'_apply_ne _ _ _ hk']
    · rw [Matrix.updateRow_ne (by intro h; exact hki (congrArg Sigma.fst h))]
      by_cases hk' : k = k'
      · subst hk'; simp [Matrix.blockDiagonal'_apply_eq, B, hki]
      · simp [Matrix.blockDiagonal'_apply_ne _ _ _ hk']
  rw [hEq, Matrix.det_blockDiagonal', ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  congr 1
  · simp [B, Matrix.adjugate_apply]
  · exact Finset.prod_congr rfl fun k hk ↦ by simp [B, (Finset.mem_erase.mp hk).1]

private theorem det_blockDiagonal'_updateRow_ne {r : ℕ} {len : Fin r → ℕ}
    (A : ∀ i : Fin r, Matrix (Fin (len i)) (Fin (len i)) ℤ)
    {i k : Fin r} (hik : k ≠ i) (jᵢ : Fin (len i)) (jₖ : Fin (len k)) :
    ((Matrix.blockDiagonal' A).updateRow ⟨k, jₖ⟩ (Pi.single ⟨i, jᵢ⟩ 1)).det = 0 := by
  let D := (Matrix.blockDiagonal' A).updateRow ⟨k, jₖ⟩ (Pi.single ⟨i, jᵢ⟩ 1)
  let e : (Σ m : Fin r, Fin (len m)) ≃ Fin (len k) ⊕ {p : Σ m : Fin r, Fin (len m) // p.1 ≠ k} :=
    { toFun := fun p ↦ if h : p.1 = k then Sum.inl (h ▸ p.2) else Sum.inr ⟨p, h⟩
      invFun := Sum.elim (fun j ↦ ⟨k, j⟩) Subtype.val
      left_inv := fun ⟨m, j⟩ ↦ by
        dsimp only; split_ifs with hm
        · subst hm; rfl
        · rfl
      right_inv := fun x ↦ by cases x with | inl j => simp | inr p => simp [p.2] }
  rw [← Matrix.det_reindex_self e]
  let X : Matrix (Fin (len k)) (Fin (len k)) ℤ := (A k).updateRow jₖ 0
  let Y : Matrix (Fin (len k)) {p : Σ m : Fin r, Fin (len m) // p.1 ≠ k} ℤ :=
    Matrix.of fun j p ↦ D ⟨k, j⟩ p.1
  let Z : Matrix {p : Σ m : Fin r, Fin (len m) // p.1 ≠ k}
      {p : Σ m : Fin r, Fin (len m) // p.1 ≠ k} ℤ := Matrix.of fun p q ↦ D p.1 q.1
  have hblk : Matrix.reindex e e D = Matrix.fromBlocks X Y 0 Z := by
    ext x y
    rcases x with j | p <;> rcases y with j' | q
    · simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.fromBlocks_apply₁₁, X]
      change D ⟨k, j⟩ ⟨k, j'⟩ = (A k).updateRow jₖ 0 j j'
      by_cases hjj : j = jₖ
      · subst hjj; simp only [D, Matrix.updateRow_self, Pi.zero_apply]
        exact Pi.single_eq_of_ne (M := fun _ ↦ ℤ)
          (show (⟨k, j'⟩ : Σ m, Fin (len m)) ≠ ⟨i, jᵢ⟩ from fun h ↦ hik (congrArg Sigma.fst h)) 1
      · have hne : (⟨k, j⟩ : Σ m, Fin (len m)) ≠ ⟨k, jₖ⟩ :=
          fun h ↦ hjj (eq_of_heq (Sigma.mk.inj h).2)
        simp only [D, Matrix.updateRow_ne hne, Matrix.blockDiagonal'_apply_eq,
          Matrix.updateRow_ne hjj]
    · rfl
    · simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.fromBlocks_apply₂₁,
        Matrix.zero_apply]
      change D p.1 ⟨k, j'⟩ = 0
      dsimp only [D]; rw [Matrix.updateRow_ne (fun h ↦ p.2 (congrArg Sigma.fst h))]
      rcases p with ⟨⟨_, jm⟩, hm⟩; exact Matrix.blockDiagonal'_apply_ne A jm j' hm
    · rfl
  rw [hblk, Matrix.det_fromBlocks_zero₂₁,
    Matrix.det_eq_zero_of_row_eq_zero jₖ (by simp [X]), zero_mul]

private theorem det_updateRow_finset_sum {ι α : Type*} [Fintype α] [DecidableEq α]
    (M : Matrix α α ℤ) (r₀ : α) (s : Finset ι) (f : ι → α → ℤ) :
    (M.updateRow r₀ (∑ i ∈ s, f i)).det = ∑ i ∈ s, (M.updateRow r₀ (f i)).det := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Matrix.det_eq_zero_of_row_eq_zero r₀]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Matrix.det_updateRow_add, ih, Finset.sum_insert ha]

private theorem det_updateCol_finset_sum {ι α : Type*} [Fintype α] [DecidableEq α]
    (M : Matrix α α ℤ) (c₀ : α) (s : Finset ι) (f : ι → α → ℤ) :
    (M.updateCol c₀ (∑ i ∈ s, f i)).det = ∑ i ∈ s, (M.updateCol c₀ (f i)).det := by
  rw [← Matrix.det_transpose, transpose_updateCol_eq, det_updateRow_finset_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [← transpose_updateCol_eq, Matrix.det_transpose]

private theorem sum_neg_single_star_leg {r : ℕ} {len : Fin r → ℕ} (hlen : ∀ i, 0 < len i)
    (i : Fin r) (j : Fin (len i)) :
    (∑ k : Fin r,
      (-1 : ℤ) * Pi.single (M := fun _ : StarVertex len ↦ ℤ)
        (some ⟨k, ⟨0, hlen k⟩⟩) (1 : ℤ) (some ⟨i, j⟩)) =
      if j.1 = 0 then -1 else 0 := by
  by_cases hj : j.1 = 0
  · have hjEq : j = ⟨0, hlen i⟩ := Fin.ext hj
    subst hjEq
    rw [Finset.sum_eq_single i]
    · simp
    · intro k _ hki
      have hne : (some ⟨i, ⟨0, hlen i⟩⟩ : StarVertex len) ≠ some ⟨k, ⟨0, hlen k⟩⟩ :=
        fun h ↦ hki (congrArg Sigma.fst (Option.some.inj h)).symm
      simp [Pi.single_eq_of_ne (M := fun _ ↦ ℤ) hne]
    · intro h; exact (h (Finset.mem_univ _)).elim
  · simp only [hj, ↓reduceIte]
    apply Finset.sum_eq_zero
    intro k _
    have hne : (some ⟨i, j⟩ : StarVertex len) ≠ some ⟨k, ⟨0, hlen k⟩⟩ := by
      intro h
      rcases Sigma.mk.inj (Option.some.inj h) with ⟨rfl, h2⟩
      exact hj (congrArg Fin.val (eq_of_heq h2))
    simp [Pi.single_eq_of_ne (M := fun _ ↦ ℤ) hne]

/-- Unconditional determinant formula for the negated intersection matrix of an arbitrary
star-shaped plumbing `starPlumbing b len w` with positive leg lengths:
`(-M).det = b * ∏ i, α i - ∑ i, β i * ∏ k ≠ i, α k`,
where `α i` and `β i` are the continuant and tail continuant of leg `i`. -/
theorem det_neg_starPlumbing_intersectionMatrix (b : ℤ) {r : ℕ}
    (len : Fin r → ℕ) (hlen : ∀ i, 0 < len i) (w : ∀ i : Fin r, Fin (len i) → ℤ) :
    (-(starPlumbing b len w).intersectionMatrix).det =
      b * (∏ i : Fin r, minusContinuant (List.ofFn fun j : Fin (len i) ↦ -w i j)) -
        ∑ i : Fin r,
          minusContinuant (List.ofFn fun j : Fin (len i) ↦ -w i j).tail *
            ∏ k ∈ Finset.univ.erase i,
              minusContinuant (List.ofFn fun j : Fin (len k) ↦ -w k j) := by
  let M : Matrix (StarVertex len) (StarVertex len) ℤ := -(starPlumbing b len w).intersectionMatrix
  let A : ∀ i : Fin r, Matrix (Fin (len i)) (Fin (len i)) ℤ :=
    fun i ↦ -(linearPlumbing (w i)).intersectionMatrix
  have hMsub : M.submatrix some some = Matrix.blockDiagonal' A := by
    ext u v; exact neg_starPlumbing_intersectionMatrix_some_some b len w u v
  have hrow : M none = b • (Pi.single none (1 : ℤ)) +
      ∑ i : Fin r, (-1 : ℤ) • Pi.single (some ⟨i, ⟨0, hlen i⟩⟩) (1 : ℤ) := by
    ext x
    cases x with
    | none => simp [M, intersectionMatrix_diag, starPlumbing_weight_none]
    | some p =>
      rcases p with ⟨i, j⟩
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply,
        Pi.single_eq_of_ne (Option.some_ne_none _), mul_zero, zero_add]
      rw [sum_neg_single_star_leg hlen i j]
      exact neg_starPlumbing_intersectionMatrix_none_some b len w i j
  have hMdet : M.det = (M.updateRow none (M none)).det := by simp
  rw [show (-(starPlumbing b len w).intersectionMatrix).det = M.det from rfl, hMdet, hrow,
    Matrix.det_updateRow_add, Matrix.det_updateRow_smul, det_updateRow_none_single_none, hMsub,
    Matrix.det_blockDiagonal', det_updateRow_finset_sum]
  have hA : ∀ i : Fin r, (A i).det = minusContinuant (List.ofFn fun j : Fin (len i) ↦ -w i j) :=
    fun i ↦ det_neg_linearPlumbing_intersectionMatrix (w i)
  have hAadj : ∀ i : Fin r, (A i).adjugate ⟨0, hlen i⟩ ⟨0, hlen i⟩ =
      minusContinuant (List.ofFn fun j : Fin (len i) ↦ -w i j).tail :=
    fun i ↦ adjugate_zero_zero_neg_linearPlumbing_of_pos (hlen i) (w i)
  rw [show b * ∏ i : Fin r, (A i).det =
      b * ∏ i : Fin r, minusContinuant (List.ofFn fun j : Fin (len i) ↦ -w i j) by simp [hA],
    sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1; apply Finset.sum_congr rfl; intro i _
  rw [Matrix.det_updateRow_smul]
  let N := M.updateRow none (Pi.single (some ⟨i, ⟨0, hlen i⟩⟩) 1)
  have hcol : (fun x ↦ N x none) =
      ∑ k : Fin r, (-1 : ℤ) • Pi.single (some ⟨k, ⟨0, hlen k⟩⟩) (1 : ℤ) := by
    ext x
    cases x with
    | none => simp [N, Matrix.updateRow_self]
    | some p =>
      rcases p with ⟨k, j⟩
      simp only [N, Matrix.updateRow_ne (Option.some_ne_none _), Finset.sum_apply,
        Pi.smul_apply, smul_eq_mul]
      rw [sum_neg_single_star_leg hlen k j]
      exact neg_starPlumbing_intersectionMatrix_some_none b len w k j
  have hNdet : N.det = (N.updateCol none (fun x ↦ N x none)).det := by simp
  rw [show (M.updateRow none (Pi.single (some ⟨i, ⟨0, hlen i⟩⟩) 1)).det = N.det from rfl,
    hNdet, hcol, det_updateCol_finset_sum, Finset.sum_eq_single i]
  · rw [Matrix.det_updateCol_smul]
    change (-1 : ℤ) * ((-1 : ℤ) *
      ((M.updateRow none (Pi.single (some ⟨i, ⟨0, hlen i⟩⟩) 1)).updateCol none
        (Pi.single (some ⟨i, ⟨0, hlen i⟩⟩) 1)).det) = _
    rw [det_updateRow_single_updateCol_single, hMsub, det_blockDiagonal'_updateRow_same, hAadj]
    simp [hA]
  · intro k _ hki; rw [Matrix.det_updateCol_smul]
    change (-1 : ℤ) *
      ((M.updateRow none (Pi.single (some ⟨i, ⟨0, hlen i⟩⟩) 1)).updateCol none
        (Pi.single (some ⟨k, ⟨0, hlen k⟩⟩) 1)).det = 0
    rw [det_updateRow_single_updateCol_single, hMsub,
      det_blockDiagonal'_updateRow_ne A hki ⟨0, hlen i⟩ ⟨0, hlen k⟩]; ring
  · intro h; exact (h (Finset.mem_univ _)).elim

/-- Unconditional intersection determinant of `starPlumbing b len w` (including the sign
`(-1)^(1 + ∑ i, len i)`). -/
theorem det_starPlumbing_intersectionMatrix (b : ℤ) {r : ℕ}
    (len : Fin r → ℕ) (hlen : ∀ i, 0 < len i) (w : ∀ i : Fin r, Fin (len i) → ℤ) :
    (starPlumbing b len w).intersectionMatrix.det =
      (-1 : ℤ) ^ (1 + ∑ i : Fin r, len i) *
        (b * (∏ i : Fin r, minusContinuant (List.ofFn fun j : Fin (len i) ↦ -w i j)) -
          ∑ i : Fin r,
            minusContinuant (List.ofFn fun j : Fin (len i) ↦ -w i j).tail *
              ∏ k ∈ Finset.univ.erase i,
                minusContinuant (List.ofFn fun j : Fin (len k) ↦ -w k j)) := by
  have hsign : (starPlumbing b len w).intersectionMatrix.det =
      (-1 : ℤ) ^ Fintype.card (StarVertex len) *
        (-(starPlumbing b len w).intersectionMatrix).det := by
    rw [Matrix.det_neg, ← mul_assoc, ← pow_add, ← two_mul, pow_mul]; norm_num
  rw [hsign, card_starVertex, det_neg_starPlumbing_intersectionMatrix b len hlen w]

/-- Seifert star-plumbing determinant and rational Euler number theorem: for `hjStarPlumbing b p q`
with coprime leg parameters `0 < q i < p i`, the negated intersection determinant equals both the
integer formula `b * ∏ p_i - ∑ q_i * ∏_{k ≠ i} p_k` and `seifertEulerNumber b p q * ∏ p_i` over
`ℚ`. When `0 < seifertEulerNumber b p q`, the plumbing is negative definite, has strictly positive
negated determinant, and satisfies `Nat.card BoundaryH1 = det.natAbs`. -/
theorem seifertStarPlumbing_intersectionDet_euler (b : ℤ) {r : ℕ} (p q : Fin r → ℕ)
    (hq : ∀ i : Fin r, 0 < q i) (hqp : ∀ i : Fin r, q i < p i)
    (hcop : ∀ i : Fin r, Nat.Coprime (p i) (q i)) :
    let P := hjStarPlumbing b p q
    let euler := seifertEulerNumber b p q
    (-P.intersectionMatrix).det =
      b * (∏ i : Fin r, (p i : ℤ)) -
        ∑ i : Fin r, (q i : ℤ) * ∏ k ∈ Finset.univ.erase i, (p k : ℤ) ∧
    (((-P.intersectionMatrix).det : ℤ) : ℚ) = euler * ∏ i : Fin r, (p i : ℚ) ∧
    (0 < euler →
      P.IsNegativeDefinite ∧
      0 < (-P.intersectionMatrix).det ∧
      Nat.card P.BoundaryH1 = P.intersectionMatrix.det.natAbs) := by
  intro P euler
  have hlen : ∀ i : Fin r, 0 < (hjExpand (p i) (q i)).length :=
    fun i ↦ List.length_pos_of_ne_nil (hjExpand_ne_nil (hq i) (hqp i) (hcop i))
  have hdetInt : (-P.intersectionMatrix).det =
      b * (∏ i : Fin r, (p i : ℤ)) -
        ∑ i : Fin r, (q i : ℤ) * ∏ k ∈ Finset.univ.erase i, (p k : ℤ) := by
    rw [show P = starPlumbing b (fun i ↦ (hjExpand (p i) (q i)).length)
        (fun i j ↦ -(hjExpand (p i) (q i))[j.1]) from hjStarPlumbing_def b p q,
      det_neg_starPlumbing_intersectionMatrix b _ hlen]
    simp only [list_ofFn_neg_neg_getElem, minusContinuant_hjExpand (hq _) (hqp _) (hcop _),
      minusContinuant_tail_hjExpand (hq _) (hqp _) (hcop _)]
  have hdetRat : (((-P.intersectionMatrix).det : ℤ) : ℚ) = euler * ∏ i : Fin r, (p i : ℚ) := by
    rw [hdetInt]
    simp only [euler, seifertEulerNumber_def, sub_mul, Int.cast_sub, Int.cast_mul, Int.cast_prod,
      Int.cast_sum, Int.cast_natCast, Finset.sum_mul]
    congr 1; apply Finset.sum_congr rfl; intro i _
    have hpi : (p i : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (lt_trans (hq i) (hqp i)).ne'
    rw [← Finset.mul_prod_erase Finset.univ (fun k : Fin r ↦ (p k : ℚ)) (Finset.mem_univ i)]
    field_simp [hpi]
  refine ⟨hdetInt, hdetRat, fun heuler ↦ ?_⟩
  have hnd : P.IsNegativeDefinite := by
    apply hjStarPlumbing_isNegativeDefinite hq hqp hcop
    dsimp only [euler, seifertEulerNumber] at heuler; linarith
  have hprodPos : (0 : ℚ) < ∏ i : Fin r, (p i : ℚ) :=
    Finset.prod_pos fun i _ ↦ Nat.cast_pos.mpr (lt_trans (hq i) (hqp i))
  have hdetPos : 0 < (-P.intersectionMatrix).det := by
    have hqPos : (0 : ℚ) < (((-P.intersectionMatrix).det : ℤ) : ℚ) := by
      rw [hdetRat]; exact mul_pos heuler hprodPos
    exact_mod_cast hqPos
  exact ⟨hnd, hdetPos, hnd.natCard_boundaryH1⟩

/-! ### Section 3: Neumann Blowup/Blowdown Calculus and Linking Form Isometry -/

private noncomputable def rankOneCarrierEquiv (a : ℤ) : ℤ ≃ₗ[ℤ] (rankOne a) :=
  { toFun := fun k ↦ ⟨(k : ℚ), (mem_rankOne_carrier_iff a (k : ℚ)).mpr ⟨k, rfl⟩⟩
    invFun := fun x ↦ Classical.choose ((mem_rankOne_carrier_iff a x.1).mp x.2)
    map_add' := fun _ _ ↦ by ext; simp
    map_smul' := fun _ _ ↦ by ext; simp
    left_inv := fun k ↦ by
      dsimp only
      have h := Classical.choose_spec ((mem_rankOne_carrier_iff a (k : ℚ)).mp
        ((mem_rankOne_carrier_iff a (k : ℚ)).mpr ⟨k, rfl⟩))
      exact_mod_cast h
    right_inv := fun x ↦ by
      ext
      exact Classical.choose_spec ((mem_rankOne_carrier_iff a x.1).mp x.2) }

private theorem coe_rankOneCarrierEquiv (a k : ℤ) :
    ((rankOneCarrierEquiv a k : rankOne a) : ℚ) = (k : ℚ) :=
  rfl

private noncomputable def blowUpLatticeIsometryOfEquiv {V : Type*}
    {L : IntegralLattice (V → ℚ)} {L' : IntegralLattice (Option V → ℚ)} {c : ℤ}
    (eL : (V → ℤ) ≃ₗ[ℤ] L) (eL' : (Option V → ℤ) ≃ₗ[ℤ] L')
    (φ : ((V → ℤ) × ℤ) ≃ₗ[ℤ] (Option V → ℤ))
    (hform : ∀ (a b : V → ℤ) (s t : ℤ),
      L'.integralForm (eL' (φ (a, s))) (eL' (φ (b, t))) =
        L.integralForm (eL a) (eL b) + c * s * t) :
    IntegralLattice.Isometry L' (L.orthogonalSum (rankOne c)) := by
  let e : L' ≃ₗ[ℤ] L.orthogonalSum (rankOne c) :=
    eL'.symm.trans
      (φ.symm.trans
        ((LinearEquiv.prodCongr eL (rankOneCarrierEquiv c)).trans
          (orthogonalSumCarrierEquiv L (rankOne c)).symm))
  refine IntegralLattice.Isometry.ofCarrierEquiv e ?_
  intro x y
  obtain ⟨⟨a, s⟩, rfl⟩ : ∃ p : (V → ℤ) × ℤ, eL' (φ p) = x :=
    ⟨φ.symm (eL'.symm x), by rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]⟩
  obtain ⟨⟨b, t⟩, rfl⟩ : ∃ q : (V → ℤ) × ℤ, eL' (φ q) = y :=
    ⟨φ.symm (eL'.symm y), by rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]⟩
  have he : ∀ (u : V → ℤ) (r : ℤ),
      e (eL' (φ (u, r))) =
        (orthogonalSumCarrierEquiv L (rankOne c)).symm (eL u, rankOneCarrierEquiv c r) := by
    intro u r
    simp only [e, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply,
      LinearEquiv.prodCongr_apply]
  have hfst : ∀ (u : V → ℤ) (r : ℤ),
      orthogonalSumFst L (rankOne c)
        ((orthogonalSumCarrierEquiv L (rankOne c)).symm (eL u, rankOneCarrierEquiv c r)) =
        eL u := fun _ _ ↦ by ext; simp
  have hsnd : ∀ (u : V → ℤ) (r : ℤ),
      orthogonalSumSnd L (rankOne c)
        ((orthogonalSumCarrierEquiv L (rankOne c)).symm (eL u, rankOneCarrierEquiv c r)) =
        rankOneCarrierEquiv c r := fun _ _ ↦ by ext; simp
  rw [he a s, he b t, integralForm_orthogonalSum, hfst, hfst, hsnd, hsnd,
    integralForm_rankOne_eq _ _ (coe_rankOneCarrierEquiv c s) (coe_rankOneCarrierEquiv c t),
    hform a b s t]

/-- Explicit integral lattice isometry identifying the negated intersection lattice of a vertex
blowup `P.blowUpVertex v` with `P.negatedIntegralLattice ⊥ ⟨+1⟩`. -/
noncomputable def blowUpVertexNegatedLatticeIsometry {V : Type*} [Fintype V] [DecidableEq V]
    (P : PlumbingGraph V) (v : V) :
    IntegralLattice.Isometry (P.blowUpVertex v).negatedIntegralLattice
      (P.negatedIntegralLattice.orthogonalSum (rankOne 1)) :=
  blowUpLatticeIsometryOfEquiv P.negatedIntegralLatticeEquiv
    (P.blowUpVertex v).negatedIntegralLatticeEquiv (blowUpVertexEquiv v) fun a b s t ↦ by
    rw [integralForm_negatedIntegralLatticeEquiv, integralForm_negatedIntegralLatticeEquiv,
      intersectionForm_blowUpVertexEquiv]
    ring

/-- Explicit integral lattice isometry identifying the negated intersection lattice of an edge
blowup `P.blowUpEdge u v h` with `P.negatedIntegralLattice ⊥ ⟨+1⟩`. -/
noncomputable def blowUpEdgeNegatedLatticeIsometry {V : Type*} [Fintype V] [DecidableEq V]
    (P : PlumbingGraph V) (u v : V) (h : P.toSimpleGraph.Adj u v) :
    IntegralLattice.Isometry (P.blowUpEdge u v h).negatedIntegralLattice
      (P.negatedIntegralLattice.orthogonalSum (rankOne 1)) :=
  blowUpLatticeIsometryOfEquiv P.negatedIntegralLatticeEquiv
    (P.blowUpEdge u v h).negatedIntegralLatticeEquiv (blowUpEdgeEquiv u v) fun a b s t ↦ by
    rw [integralForm_negatedIntegralLatticeEquiv, integralForm_negatedIntegralLatticeEquiv,
      intersectionForm_blowUpEdgeEquiv]
    ring

/-- Explicit integral lattice isometry identifying the intersection lattice of a vertex blowup
`P.blowUpVertex v` with `P.integralLattice ⊥ ⟨-1⟩`. -/
noncomputable def blowUpVertexIntegralLatticeIsometry {V : Type*} [Fintype V] [DecidableEq V]
    (P : PlumbingGraph V) (v : V) :
    IntegralLattice.Isometry (P.blowUpVertex v).integralLattice
      (P.integralLattice.orthogonalSum (rankOne (-1))) :=
  blowUpLatticeIsometryOfEquiv P.integralLatticeEquiv
    (P.blowUpVertex v).integralLatticeEquiv (blowUpVertexEquiv v) fun a b s t ↦ by
    rw [integralForm_integralLatticeEquiv, integralForm_integralLatticeEquiv,
      intersectionForm_blowUpVertexEquiv]
    ring

/-- Explicit integral lattice isometry identifying the intersection lattice of an edge blowup
`P.blowUpEdge u v h` with `P.integralLattice ⊥ ⟨-1⟩`. -/
noncomputable def blowUpEdgeIntegralLatticeIsometry {V : Type*} [Fintype V] [DecidableEq V]
    (P : PlumbingGraph V) (u v : V) (h : P.toSimpleGraph.Adj u v) :
    IntegralLattice.Isometry (P.blowUpEdge u v h).integralLattice
      (P.integralLattice.orthogonalSum (rankOne (-1))) :=
  blowUpLatticeIsometryOfEquiv P.integralLatticeEquiv
    (P.blowUpEdge u v h).integralLatticeEquiv (blowUpEdgeEquiv u v) fun a b s t ↦ by
    rw [integralForm_integralLatticeEquiv, integralForm_integralLatticeEquiv,
      intersectionForm_blowUpEdgeEquiv]
    ring

@[simp, grind =]
theorem det_neg_blowUpVertex_intersectionMatrix {V : Type*} [Fintype V] [DecidableEq V]
    (P : PlumbingGraph V) (v : V) :
    (-(P.blowUpVertex v).intersectionMatrix).det = (-P.intersectionMatrix).det := by
  rw [← determinant_negatedIntegralLattice,
    (blowUpVertexNegatedLatticeIsometry P v).determinant_eq,
    determinant_orthogonalSum, determinant_negatedIntegralLattice,
    rankOne_determinant, mul_one]

@[simp, grind =]
theorem det_blowUpVertex_intersectionMatrix {V : Type*} [Fintype V] [DecidableEq V]
    (P : PlumbingGraph V) (v : V) :
    (P.blowUpVertex v).intersectionMatrix.det = -P.intersectionMatrix.det := by
  rw [← determinant_integralLattice,
    (blowUpVertexIntegralLatticeIsometry P v).determinant_eq,
    determinant_orthogonalSum, determinant_integralLattice,
    rankOne_determinant, mul_neg_one]

@[simp, grind =]
theorem det_neg_blowUpEdge_intersectionMatrix {V : Type*} [Fintype V] [DecidableEq V]
    (P : PlumbingGraph V) (u v : V) (h : P.toSimpleGraph.Adj u v) :
    (-(P.blowUpEdge u v h).intersectionMatrix).det = (-P.intersectionMatrix).det := by
  rw [← determinant_negatedIntegralLattice,
    (blowUpEdgeNegatedLatticeIsometry P u v h).determinant_eq,
    determinant_orthogonalSum, determinant_negatedIntegralLattice,
    rankOne_determinant, mul_one]

@[simp, grind =]
theorem det_blowUpEdge_intersectionMatrix {V : Type*} [Fintype V] [DecidableEq V]
    (P : PlumbingGraph V) (u v : V) (h : P.toSimpleGraph.Adj u v) :
    (P.blowUpEdge u v h).intersectionMatrix.det = -P.intersectionMatrix.det := by
  rw [← determinant_integralLattice,
    (blowUpEdgeIntegralLatticeIsometry P u v h).determinant_eq,
    determinant_orthogonalSum, determinant_integralLattice,
    rankOne_determinant, mul_neg_one]

private theorem signature_of_iso_rankOne_pos {V W : Type*} [AddCommGroup V] [Module ℚ V]
    [AddCommGroup W] [Module ℚ W] {L : IntegralLattice V} {M : IntegralLattice W}
    (e : IntegralLattice.Isometry L (M.orthogonalSum (rankOne 1))) :
    L.signature = (M.sigPos + 1, M.sigNull, M.sigNeg) := by
  have hsig := e.signature_eq; rw [signature_orthogonalSum] at hsig
  have hr1 : (rankOne 1).signature = (1, 0, 0) := rankOne_signature_of_pos (by norm_num)
  have h1 : (rankOne 1).sigPos = 1 := congrArg Prod.fst hr1
  have h2 : (rankOne 1).sigNull = 0 := congrArg (fun p ↦ p.2.1) hr1
  have h3 : (rankOne 1).sigNeg = 0 := congrArg (fun p ↦ p.2.2) hr1
  simpa [h1, h2, h3] using hsig

private theorem signature_of_iso_rankOne_neg {V W : Type*} [AddCommGroup V] [Module ℚ V]
    [AddCommGroup W] [Module ℚ W] {L : IntegralLattice V} {M : IntegralLattice W}
    (e : IntegralLattice.Isometry L (M.orthogonalSum (rankOne (-1)))) :
    L.signature = (M.sigPos, M.sigNull, M.sigNeg + 1) := by
  have hsig := e.signature_eq; rw [signature_orthogonalSum] at hsig
  have hr1 : (rankOne (-1)).signature = (0, 0, 1) := rankOne_signature_of_neg (by norm_num)
  have h1 : (rankOne (-1)).sigPos = 0 := congrArg Prod.fst hr1
  have h2 : (rankOne (-1)).sigNull = 0 := congrArg (fun p ↦ p.2.1) hr1
  have h3 : (rankOne (-1)).sigNeg = 1 := congrArg (fun p ↦ p.2.2) hr1
  simpa [h1, h2, h3] using hsig

/-- A vertex blowup increases `sigPos` of the negated intersection lattice by `1` while leaving
`sigNull` and `sigNeg` unchanged. -/
theorem signature_blowUpVertex_negatedIntegralLattice {V : Type*} [Fintype V] [DecidableEq V]
    (P : PlumbingGraph V) (v : V) :
    (P.blowUpVertex v).negatedIntegralLattice.signature =
      (P.negatedIntegralLattice.sigPos + 1,
        P.negatedIntegralLattice.sigNull, P.negatedIntegralLattice.sigNeg) :=
  signature_of_iso_rankOne_pos (blowUpVertexNegatedLatticeIsometry P v)

/-- A vertex blowup shifts the intersection lattice signature by `-1`: `sigNeg` increases by `1`
while `sigPos` and `sigNull` are unchanged. -/
theorem signature_blowUpVertex_integralLattice {V : Type*} [Fintype V] [DecidableEq V]
    (P : PlumbingGraph V) (v : V) :
    (P.blowUpVertex v).integralLattice.signature =
      (P.integralLattice.sigPos, P.integralLattice.sigNull, P.integralLattice.sigNeg + 1) :=
  signature_of_iso_rankOne_neg (blowUpVertexIntegralLatticeIsometry P v)

/-- An edge blowup increases `sigPos` of the negated intersection lattice by `1` while leaving
`sigNull` and `sigNeg` unchanged. -/
theorem signature_blowUpEdge_negatedIntegralLattice {V : Type*} [Fintype V] [DecidableEq V]
    (P : PlumbingGraph V) (u v : V) (h : P.toSimpleGraph.Adj u v) :
    (P.blowUpEdge u v h).negatedIntegralLattice.signature =
      (P.negatedIntegralLattice.sigPos + 1,
        P.negatedIntegralLattice.sigNull, P.negatedIntegralLattice.sigNeg) :=
  signature_of_iso_rankOne_pos (blowUpEdgeNegatedLatticeIsometry P u v h)

/-- An edge blowup shifts the intersection lattice signature by `-1`: `sigNeg` increases by `1`
while `sigPos` and `sigNull` are unchanged. -/
theorem signature_blowUpEdge_integralLattice {V : Type*} [Fintype V] [DecidableEq V]
    (P : PlumbingGraph V) (u v : V) (h : P.toSimpleGraph.Adj u v) :
    (P.blowUpEdge u v h).integralLattice.signature =
      (P.integralLattice.sigPos, P.integralLattice.sigNull, P.integralLattice.sigNeg + 1) :=
  signature_of_iso_rankOne_neg (blowUpEdgeIntegralLatticeIsometry P u v h)

private theorem blowUp_mulVec_of_pairing {V : Type*} [Fintype V] [DecidableEq V]
    (P : PlumbingGraph V) (Q : PlumbingGraph (Option V))
    (φ ψ : ((V → ℤ) × ℤ) ≃ₗ[ℤ] (Option V → ℤ))
    (hform : ∀ x y s t, Q.intersectionForm (φ (x, s)) (φ (y, t)) = P.intersectionForm x y - s * t)
    (hdual : ∀ k x ε s, ∑ a, ψ (k, ε) a * φ (x, s) a = (∑ w, k w * x w) + ε * s)
    (x : V → ℤ) (s : ℤ) :
    Q.intersectionMatrix *ᵥ φ (x, s) = ψ (P.intersectionMatrix *ᵥ x, -s) := by
  ext a
  have hpair : ∀ y : Option V → ℤ,
      ∑ c, (Q.intersectionMatrix *ᵥ φ (x, s)) c * y c =
        ∑ c, ψ (P.intersectionMatrix *ᵥ x, -s) c * y c := by
    intro y
    obtain ⟨⟨b, t⟩, rfl⟩ : ∃ p : (V → ℤ) × ℤ, φ p = y :=
      ⟨φ.symm y, LinearEquiv.apply_symm_apply _ _⟩
    rw [sum_intersectionMatrix_mulVec_mul, hform, hdual, sum_intersectionMatrix_mulVec_mul]; ring
  have h1 := hpair (Pi.single a 1)
  simp only [Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    ↓reduceIte] at h1
  exact h1

private def boundaryH1BlowUpEquivOfMulVec {V : Type*} [Fintype V] [DecidableEq V]
    (P : PlumbingGraph V) (Q : PlumbingGraph (Option V))
    (φ ψ : ((V → ℤ) × ℤ) ≃ₗ[ℤ] (Option V → ℤ))
    (hmul : ∀ (x : V → ℤ) (s : ℤ),
      Q.intersectionMatrix *ᵥ φ (x, s) = ψ (P.intersectionMatrix *ᵥ x, -s)) :
    Q.BoundaryH1 ≃ₗ[ℤ] P.BoundaryH1 := by
  let f : (Option V → ℤ) →ₗ[ℤ] P.BoundaryH1 :=
    P.mkBoundaryH1.comp ((LinearMap.fst ℤ (V → ℤ) ℤ).comp ψ.symm.toLinearMap)
  let g : (V → ℤ) →ₗ[ℤ] Q.BoundaryH1 :=
    Q.mkBoundaryH1.comp (ψ.toLinearMap.comp (LinearMap.inl ℤ (V → ℤ) ℤ))
  have hf : Q.intersectionRange ≤ LinearMap.ker f := by
    intro y hy; rw [mem_intersectionRange_iff] at hy; rcases hy with ⟨z, rfl⟩
    obtain ⟨⟨x, s⟩, rfl⟩ : ∃ p : (V → ℤ) × ℤ, φ p = z :=
      ⟨φ.symm z, LinearEquiv.apply_symm_apply _ _⟩
    simp only [LinearMap.mem_ker, f, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
    rw [hmul, LinearEquiv.symm_apply_apply]; exact P.mkBoundaryH1_mulVec x
  have hg : P.intersectionRange ≤ LinearMap.ker g := by
    intro y hy; rw [mem_intersectionRange_iff] at hy; rcases hy with ⟨x, rfl⟩
    simp only [LinearMap.mem_ker, g, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      LinearMap.inl_apply]
    have h0 : ψ (P.intersectionMatrix *ᵥ x, 0) = Q.intersectionMatrix *ᵥ φ (x, 0) := by
      simpa using (hmul x 0).symm
    rw [h0]; exact Q.mkBoundaryH1_mulVec _
  refine LinearEquiv.ofLinearMap
    (Q.intersectionRange.liftQ f hf) (P.intersectionRange.liftQ g hg) ?_ ?_
  · exact Submodule.linearMap_qext _ (LinearMap.ext fun x ↦ by simp [f, g, mkBoundaryH1_def])
  · apply Submodule.linearMap_qext; apply LinearMap.ext; intro y
    obtain ⟨⟨k, ε⟩, rfl⟩ : ∃ p : (V → ℤ) × ℤ, ψ p = y :=
      ⟨ψ.symm y, LinearEquiv.apply_symm_apply _ _⟩
    have hf_app : f (ψ (k, ε)) = P.mkBoundaryH1 k := by simp [f]
    have hg_app : g k = Q.mkBoundaryH1 (ψ (k, 0)) := by simp [g]
    dsimp only [LinearMap.comp_apply, LinearMap.id_apply]
    change P.intersectionRange.liftQ g hg
        (Q.intersectionRange.liftQ f hf (Submodule.Quotient.mk (ψ (k, ε)))) =
      Q.intersectionRange.mkQ (ψ (k, ε))
    rw [Submodule.liftQ_apply, hf_app, P.mkBoundaryH1_def]
    change P.intersectionRange.liftQ g hg (Submodule.Quotient.mk k) =
      Q.intersectionRange.mkQ (ψ (k, ε))
    rw [Submodule.liftQ_apply, hg_app, ← Q.mkBoundaryH1_def, mkBoundaryH1_eq_iff,
      mem_intersectionRange_iff]
    exact ⟨φ (0, ε), by rw [hmul, Matrix.mulVec_zero, ← map_sub]; simp⟩

/-- Unconditional `ℤ`-linear isomorphism `(P.blowUpVertex v).BoundaryH1 ≃ₗ[ℤ] P.BoundaryH1`
under a Neumann vertex blowup. -/
def boundaryH1BlowUpVertexEquiv {V : Type*} [Fintype V] [DecidableEq V]
    (P : PlumbingGraph V) (v : V) :
    (P.blowUpVertex v).BoundaryH1 ≃ₗ[ℤ] P.BoundaryH1 :=
  boundaryH1BlowUpEquivOfMulVec P (P.blowUpVertex v) (blowUpVertexEquiv v)
    (blowUpCovectorEquiv v)
    (blowUp_mulVec_of_pairing P (P.blowUpVertex v) (blowUpVertexEquiv v) (blowUpCovectorEquiv v)
      (fun x y s t ↦ intersectionForm_blowUpVertexEquiv P v x y s t)
      (fun k x ε s ↦ sum_blowUpCovectorEquiv_mul_blowUpVertexEquiv v k x ε s))

@[simp]
theorem boundaryH1BlowUpVertexEquiv_mk {V : Type*} [Fintype V] [DecidableEq V]
    (P : PlumbingGraph V) (v : V) (k : V → ℤ) (ε : ℤ) :
    boundaryH1BlowUpVertexEquiv P v
        ((P.blowUpVertex v).mkBoundaryH1 (blowUpCovectorEquiv v (k, ε))) =
      P.mkBoundaryH1 k := by
  simp [boundaryH1BlowUpVertexEquiv, boundaryH1BlowUpEquivOfMulVec, mkBoundaryH1_def]

@[simp]
theorem boundaryH1BlowUpVertexEquiv_symm_mk {V : Type*} [Fintype V] [DecidableEq V]
    (P : PlumbingGraph V) (v : V) (k : V → ℤ) :
    (boundaryH1BlowUpVertexEquiv P v).symm (P.mkBoundaryH1 k) =
      (P.blowUpVertex v).mkBoundaryH1 (blowUpCovectorEquiv v (k, 0)) := by
  simp [boundaryH1BlowUpVertexEquiv, boundaryH1BlowUpEquivOfMulVec, mkBoundaryH1_def]

/-- Unconditional `ℤ`-linear isomorphism `(P.blowUpEdge u v h).BoundaryH1 ≃ₗ[ℤ] P.BoundaryH1`
under a Neumann edge blowup. -/
def boundaryH1BlowUpEdgeEquiv {V : Type*} [Fintype V] [DecidableEq V]
    (P : PlumbingGraph V) (u v : V) (h : P.toSimpleGraph.Adj u v) :
    (P.blowUpEdge u v h).BoundaryH1 ≃ₗ[ℤ] P.BoundaryH1 :=
  boundaryH1BlowUpEquivOfMulVec P (P.blowUpEdge u v h) (blowUpEdgeEquiv u v)
    (blowUpEdgeCovectorEquiv u v)
    (blowUp_mulVec_of_pairing P (P.blowUpEdge u v h) (blowUpEdgeEquiv u v)
      (blowUpEdgeCovectorEquiv u v)
      (fun x y s t ↦ intersectionForm_blowUpEdgeEquiv P u v h x y s t)
      (fun k x ε s ↦ sum_blowUpEdgeCovectorEquiv_mul_blowUpEdgeEquiv u v h.ne k x ε s))

@[simp]
theorem boundaryH1BlowUpEdgeEquiv_mk {V : Type*} [Fintype V] [DecidableEq V]
    (P : PlumbingGraph V) (u v : V) (h : P.toSimpleGraph.Adj u v) (k : V → ℤ) (ε : ℤ) :
    boundaryH1BlowUpEdgeEquiv P u v h
        ((P.blowUpEdge u v h).mkBoundaryH1 (blowUpEdgeCovectorEquiv u v (k, ε))) =
      P.mkBoundaryH1 k := by
  simp [boundaryH1BlowUpEdgeEquiv, boundaryH1BlowUpEquivOfMulVec, mkBoundaryH1_def]

@[simp]
theorem boundaryH1BlowUpEdgeEquiv_symm_mk {V : Type*} [Fintype V] [DecidableEq V]
    (P : PlumbingGraph V) (u v : V) (h : P.toSimpleGraph.Adj u v) (k : V → ℤ) :
    (boundaryH1BlowUpEdgeEquiv P u v h).symm (P.mkBoundaryH1 k) =
      (P.blowUpEdge u v h).mkBoundaryH1 (blowUpEdgeCovectorEquiv u v (k, 0)) := by
  simp [boundaryH1BlowUpEdgeEquiv, boundaryH1BlowUpEquivOfMulVec, mkBoundaryH1_def]

private def finiteBilinearModuleProdSubsingletonEquiv (A B : FiniteBilinearModule)
    (hB : Subsingleton B.carrier) :
    FiniteBilinearModule.Isometry (A.prod B) A :=
  { toAddEquiv :=
      { toFun := Prod.fst, invFun := fun a ↦ (a, 0)
        left_inv := fun ⟨_, b⟩ ↦ Prod.ext rfl (hB.elim 0 b)
        right_inv := fun _ ↦ rfl, map_add' := fun _ _ ↦ rfl }
    map_pairing' := fun ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ ↦ by
      change A.pairing a₁ a₂ = (A.prod B).pairing (a₁, b₁) (a₂, b₂)
      rw [FiniteBilinearModule.prod_pairing, hB.elim b₁ 0, hB.elim b₂ 0,
        FiniteBilinearModule.pairing_zero_left, add_zero] }

private noncomputable def discriminantBilinearIsometryOfIsoRankOne {V W : Type*}
    [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W]
    {L : IntegralLattice V} {M : IntegralLattice W} [L.IsNondegenerate] [M.IsNondegenerate]
    (e : IntegralLattice.Isometry L (M.orthogonalSum (rankOne 1))) :
    FiniteBilinearModule.Isometry L.discriminantBilinearModule M.discriminantBilinearModule := by
  have : NeZero (1 : ℤ) := ⟨one_ne_zero⟩
  have hsub : Subsingleton (rankOne 1).discriminantBilinearModule.carrier :=
    (isUnimodular_iff_subsingleton_discriminantGroup (rankOne 1)).mp
      ((isUnimodular_rankOne_iff 1).mpr isUnit_one)
  exact (e.discriminantBilinearIsometry.trans
      (M.discriminantBilinearIsometryOrthogonalSum (rankOne 1))).trans
    (finiteBilinearModuleProdSubsingletonEquiv M.discriminantBilinearModule
      (rankOne 1).discriminantBilinearModule hsub)

/-- Linking-form isometry between the discriminant bilinear modules of `P.blowUpVertex v` and `P`
whenever `P.intersectionMatrix.det ≠ 0`. -/
noncomputable def discriminantBilinearIsometryBlowUpVertex {V : Type*} [Fintype V] [DecidableEq V]
    (P : PlumbingGraph V) (v : V)
    [(P.blowUpVertex v).negatedIntegralLattice.IsNondegenerate]
    [P.negatedIntegralLattice.IsNondegenerate] :
    FiniteBilinearModule.Isometry
      (P.blowUpVertex v).negatedIntegralLattice.discriminantBilinearModule
      P.negatedIntegralLattice.discriminantBilinearModule :=
  discriminantBilinearIsometryOfIsoRankOne (blowUpVertexNegatedLatticeIsometry P v)

/-- Linking-form isometry between the discriminant bilinear modules of `P.blowUpEdge u v h` and
`P` whenever `P.intersectionMatrix.det ≠ 0`. -/
noncomputable def discriminantBilinearIsometryBlowUpEdge {V : Type*} [Fintype V] [DecidableEq V]
    (P : PlumbingGraph V) (u v : V) (h : P.toSimpleGraph.Adj u v)
    [(P.blowUpEdge u v h).negatedIntegralLattice.IsNondegenerate]
    [P.negatedIntegralLattice.IsNondegenerate] :
    FiniteBilinearModule.Isometry
      (P.blowUpEdge u v h).negatedIntegralLattice.discriminantBilinearModule
      P.negatedIntegralLattice.discriminantBilinearModule :=
  discriminantBilinearIsometryOfIsoRankOne (blowUpEdgeNegatedLatticeIsometry P u v h)

/-- Neumann `-1`-leaf absorption on minus-continuants: prepending `1` and incrementing the adjacent
entry by `1` leaves the minus-continuant unchanged. -/
theorem minusContinuant_one_cons_add_one (a : ℤ) (rest : List ℤ) :
    minusContinuant (1 :: (a + 1) :: rest) = minusContinuant (a :: rest) := by
  cases rest with
  | nil =>
    rw [minusContinuant_cons_cons, minusContinuant_singleton, minusContinuant_nil,
      minusContinuant_singleton]
    ring
  | cons b tl =>
    rw [minusContinuant_cons_cons, minusContinuant_cons_cons, minusContinuant_cons_cons]
    ring

/-- Neumann `+1`-leaf absorption (dual sign) on minus-continuants: prepending `-1` and decrementing
the adjacent entry by `1` negates the minus-continuant. -/
theorem minusContinuant_neg_one_cons_sub_one (a : ℤ) (rest : List ℤ) :
    minusContinuant (-1 :: (a - 1) :: rest) = -minusContinuant (a :: rest) := by
  cases rest with
  | nil =>
    rw [minusContinuant_cons_cons, minusContinuant_singleton, minusContinuant_nil,
      minusContinuant_singleton]
    ring
  | cons b tl =>
    rw [minusContinuant_cons_cons, minusContinuant_cons_cons, minusContinuant_cons_cons]
    ring

/-- Blowing down a `-1`-framed leaf at the start of a linear plumbing preserves the negated
intersection determinant. -/
theorem det_neg_linearPlumbing_blowUpZero {n : ℕ} (w : Fin (n + 1) → ℤ) :
    (-(linearPlumbing (Fin.cons (-1) (Function.update w 0 (w 0 - 1)))).intersectionMatrix).det =
      (-(linearPlumbing w).intersectionMatrix).det := by
  rw [det_neg_linearPlumbing_intersectionMatrix, det_neg_linearPlumbing_intersectionMatrix,
    List.ofFn_succ, List.ofFn_succ, List.ofFn_succ]
  simp only [Fin.cons_zero, neg_neg, Fin.cons_succ, Function.update_self, neg_sub]
  have htail :
      List.ofFn (fun i : Fin n ↦ -Function.update w 0 (w 0 - 1) i.succ) =
        List.ofFn (fun i : Fin n ↦ -w i.succ) := by
    apply congrArg List.ofFn; ext i; simp [Fin.succ_ne_zero]
  rw [htail, show 1 - w 0 = -w 0 + 1 by ring, minusContinuant_one_cons_add_one]

/-- Neumann blowup/blowdown calculus and linking-form invariance theorem: for any finite plumbing
graph `P` with non-zero intersection determinant and any edge `u ~ v`, both the vertex blowup
`P.blowUpVertex v` and the edge blowup `P.blowUpEdge u v h` decompose the negated lattice as
`P.negatedIntegralLattice ⊥ ⟨+1⟩`, negate the intersection determinant, increase `sigNeg` of
`P.integralLattice` by `1`, preserve negative definiteness, induce `ℤ`-linear isomorphisms on
`BoundaryH1`, and induce `FiniteBilinearModule.Isometry` on `discriminantBilinearModule`
preserving the linking pairing. -/
theorem neumannBlowupBlowdown_discriminantGroup_iso {V : Type*} [Fintype V] [DecidableEq V]
    (P : PlumbingGraph V) (u v : V) (h : P.toSimpleGraph.Adj u v)
    (hdet : P.intersectionMatrix.det ≠ 0) :
    let : P.negatedIntegralLattice.IsNondegenerate :=
      P.isNondegenerate_negatedIntegralLattice_of_det_ne_zero hdet
    let : (P.blowUpVertex v).negatedIntegralLattice.IsNondegenerate :=
      (P.blowUpVertex v).isNondegenerate_negatedIntegralLattice_of_det_ne_zero
        (by rw [det_blowUpVertex_intersectionMatrix]; exact neg_ne_zero.mpr hdet)
    let : (P.blowUpEdge u v h).negatedIntegralLattice.IsNondegenerate :=
      (P.blowUpEdge u v h).isNondegenerate_negatedIntegralLattice_of_det_ne_zero
        (by rw [det_blowUpEdge_intersectionMatrix]; exact neg_ne_zero.mpr hdet)
    Nonempty (IntegralLattice.Isometry (P.blowUpVertex v).negatedIntegralLattice
        (P.negatedIntegralLattice.orthogonalSum (rankOne 1))) ∧
    Nonempty (IntegralLattice.Isometry (P.blowUpEdge u v h).negatedIntegralLattice
        (P.negatedIntegralLattice.orthogonalSum (rankOne 1))) ∧
    (P.blowUpVertex v).intersectionMatrix.det = -P.intersectionMatrix.det ∧
    (P.blowUpEdge u v h).intersectionMatrix.det = -P.intersectionMatrix.det ∧
    (P.blowUpVertex v).integralLattice.sigNeg = P.integralLattice.sigNeg + 1 ∧
    (P.blowUpEdge u v h).integralLattice.sigNeg = P.integralLattice.sigNeg + 1 ∧
    ((P.blowUpVertex v).IsNegativeDefinite ↔ P.IsNegativeDefinite) ∧
    ((P.blowUpEdge u v h).IsNegativeDefinite ↔ P.IsNegativeDefinite) ∧
    Nonempty ((P.blowUpVertex v).BoundaryH1 ≃ₗ[ℤ] P.BoundaryH1) ∧
    Nonempty ((P.blowUpEdge u v h).BoundaryH1 ≃ₗ[ℤ] P.BoundaryH1) ∧
    Nonempty (FiniteBilinearModule.Isometry
      (P.blowUpVertex v).negatedIntegralLattice.discriminantBilinearModule
      P.negatedIntegralLattice.discriminantBilinearModule) ∧
    Nonempty (FiniteBilinearModule.Isometry
      (P.blowUpEdge u v h).negatedIntegralLattice.discriminantBilinearModule
      P.negatedIntegralLattice.discriminantBilinearModule) := by
  let _ := P.isNondegenerate_negatedIntegralLattice_of_det_ne_zero hdet
  let _ := (P.blowUpVertex v).isNondegenerate_negatedIntegralLattice_of_det_ne_zero
    (by rw [det_blowUpVertex_intersectionMatrix]; exact neg_ne_zero.mpr hdet)
  let _ := (P.blowUpEdge u v h).isNondegenerate_negatedIntegralLattice_of_det_ne_zero
    (by rw [det_blowUpEdge_intersectionMatrix]; exact neg_ne_zero.mpr hdet)
  exact ⟨⟨blowUpVertexNegatedLatticeIsometry P v⟩, ⟨blowUpEdgeNegatedLatticeIsometry P u v h⟩,
    det_blowUpVertex_intersectionMatrix P v, det_blowUpEdge_intersectionMatrix P u v h,
    congrArg (fun p ↦ p.2.2) (signature_blowUpVertex_integralLattice P v),
    congrArg (fun p ↦ p.2.2) (signature_blowUpEdge_integralLattice P u v h),
    isNegativeDefinite_blowUpVertex_iff P v, isNegativeDefinite_blowUpEdge_iff P u v h,
    ⟨boundaryH1BlowUpVertexEquiv P v⟩, ⟨boundaryH1BlowUpEdgeEquiv P u v h⟩,
    ⟨discriminantBilinearIsometryBlowUpVertex P v⟩,
    ⟨discriminantBilinearIsometryBlowUpEdge P u v h⟩⟩

/-! ### Section 4: Poincaré Homology Sphere `Σ(2, 3, 5)` = `E₈` and Non-Unimodular Witnesses -/

private theorem hjExpand_three_two : hjExpand 3 2 = [2, 2] := by
  simpa using hjExpand_pred (p := 3) (by norm_num)

private theorem hjExpand_five_four : hjExpand 5 4 = [2, 2, 2, 2] := by
  simpa using hjExpand_pred (p := 5) (by norm_num)

private theorem brieskorn235_len0 :
    (hjExpand (![2, 3, 5] (0 : Fin 3)) (![1, 2, 4] (0 : Fin 3))).length = 1 := by simp

private theorem brieskorn235_len1 :
    (hjExpand (![2, 3, 5] (1 : Fin 3)) (![1, 2, 4] (1 : Fin 3))).length = 2 := by
  simp [hjExpand_three_two]

private theorem brieskorn235_len2 :
    (hjExpand (![2, 3, 5] (2 : Fin 3)) (![1, 2, 4] (2 : Fin 3))).length = 4 := by
  simp [hjExpand_five_four]

private def brieskorn235ToFin8 :
    StarVertex (fun i : Fin 3 ↦ (hjExpand (![2, 3, 5] i) (![1, 2, 4] i)).length) → Fin 8
  | none => 3
  | some ⟨⟨0, _⟩, _⟩ => 1
  | some ⟨⟨1, _⟩, j⟩ => if j.1 = 0 then 2 else 0
  | some ⟨⟨2, _⟩, j⟩ =>
    match j.1 with | 0 => 4 | 1 => 5 | 2 => 6 | _ => 7

private def fin8ToBrieskorn235 :
    Fin 8 → StarVertex (fun i : Fin 3 ↦ (hjExpand (![2, 3, 5] i) (![1, 2, 4] i)).length)
  | ⟨0, _⟩ => some ⟨1, ⟨1, by dsimp only; rw [brieskorn235_len1]; omega⟩⟩
  | ⟨1, _⟩ => some ⟨0, ⟨0, by dsimp only; rw [brieskorn235_len0]; omega⟩⟩
  | ⟨2, _⟩ => some ⟨1, ⟨0, by dsimp only; rw [brieskorn235_len1]; omega⟩⟩
  | ⟨3, _⟩ => none
  | ⟨4, _⟩ => some ⟨2, ⟨0, by dsimp only; rw [brieskorn235_len2]; omega⟩⟩
  | ⟨5, _⟩ => some ⟨2, ⟨1, by dsimp only; rw [brieskorn235_len2]; omega⟩⟩
  | ⟨6, _⟩ => some ⟨2, ⟨2, by dsimp only; rw [brieskorn235_len2]; omega⟩⟩
  | ⟨7, _⟩ => some ⟨2, ⟨3, by dsimp only; rw [brieskorn235_len2]; omega⟩⟩

/-- Explicit bijection identifying the eight vertices of `brieskorn235StarPlumbing` with the
Bourbaki simple-root indexing `Fin 8` of `CartanMatrix.E 8`. -/
def brieskorn235VertexEquiv :
    StarVertex (fun i : Fin 3 ↦ (hjExpand (![2, 3, 5] i) (![1, 2, 4] i)).length) ≃ Fin 8 where
  toFun := brieskorn235ToFin8
  invFun := fin8ToBrieskorn235
  left_inv := fun x ↦ by
    cases x with
    | none => rfl
    | some p =>
      rcases p with ⟨i, j, hj⟩
      fin_cases i
      · change j < (hjExpand (![2, 3, 5] (0 : Fin 3)) (![1, 2, 4] (0 : Fin 3))).length at hj
        rw [brieskorn235_len0] at hj; interval_cases j; rfl
      · change j < (hjExpand (![2, 3, 5] (1 : Fin 3)) (![1, 2, 4] (1 : Fin 3))).length at hj
        rw [brieskorn235_len1] at hj; interval_cases j <;> rfl
      · change j < (hjExpand (![2, 3, 5] (2 : Fin 3)) (![1, 2, 4] (2 : Fin 3))).length at hj
        rw [brieskorn235_len2] at hj; interval_cases j <;> rfl
  right_inv := fun k ↦ by fin_cases k <;> rfl

private theorem brieskorn235StarPlumbing_eq_hj :
    brieskorn235StarPlumbing = hjStarPlumbing 2 ![2, 3, 5] ![1, 2, 4] := by rfl

private theorem brieskorn235StarPlumbing_weight_eq
    (u : StarVertex (fun i : Fin 3 ↦ (hjExpand (![2, 3, 5] i) (![1, 2, 4] i)).length)) :
    brieskorn235StarPlumbing.weight u = -2 := by
  rw [brieskorn235StarPlumbing_eq_hj, hjStarPlumbing_def]
  cases u with
  | none => exact starPlumbing_weight_none _ _ _
  | some p =>
    rcases p with ⟨i, j⟩
    rw [starPlumbing_weight_some]
    have hmem : (hjExpand (![2, 3, 5] i) (![1, 2, 4] i))[j.1] ∈
        hjExpand (![2, 3, 5] i) (![1, 2, 4] i) := List.getElem_mem j.2
    have htwo : ∀ x ∈ hjExpand (![2, 3, 5] i) (![1, 2, 4] i), x = 2 := by
      fin_cases i
      · simp
      · simp [hjExpand_three_two]
      · simp [hjExpand_five_four]
    rw [htwo _ hmem]

private def brieskorn235Coord : Fin 8 → Option (Fin 3 × ℕ)
  | 0 => some (1, 1)
  | 1 => some (0, 0)
  | 2 => some (1, 0)
  | 3 => none
  | 4 => some (2, 0)
  | 5 => some (2, 1)
  | 6 => some (2, 2)
  | 7 => some (2, 3)

private theorem starPlumbing_adj_eq_coord (b : ℤ) {r : ℕ} (len : Fin r → ℕ)
    (w : ∀ i : Fin r, Fin (len i) → ℤ) (x y : StarVertex len) :
    (starPlumbing b len w).toSimpleGraph.Adj x y ↔
      match x.map (fun p ↦ (p.1, p.2.1)), y.map (fun p ↦ (p.1, p.2.1)) with
      | none, none => False
      | none, some (_, j) => j = 0
      | some (_, j), none => j = 0
      | some (i, j), some (i', j') => i = i' ∧ (j + 1 = j' ∨ j' + 1 = j) := by
  cases x with
  | none =>
    cases y with
    | none => simp
    | some p => rcases p with ⟨i, j⟩; exact starPlumbing_adj_none_some b len w i j
  | some p =>
    rcases p with ⟨i, j⟩
    cases y with
    | none => exact starPlumbing_adj_some_none b len w i j
    | some q => rcases q with ⟨i', j'⟩; exact starPlumbing_adj_some_some b len w i i' j j'

private theorem map_brieskorn235VertexEquiv_symm (a : Fin 8) :
    (brieskorn235VertexEquiv.symm a).map (fun p ↦ (p.1, p.2.1)) = brieskorn235Coord a := by
  fin_cases a <;> rfl

private theorem brieskorn235_adj_iff (a b : Fin 8) :
    brieskorn235StarPlumbing.toSimpleGraph.Adj
        (brieskorn235VertexEquiv.symm a) (brieskorn235VertexEquiv.symm b) ↔
      CartanMatrix.E 8 a b = -1 := by
  rw [brieskorn235StarPlumbing_eq_hj, hjStarPlumbing_def, starPlumbing_adj_eq_coord,
    map_brieskorn235VertexEquiv_symm, map_brieskorn235VertexEquiv_symm, CartanMatrix.E_eight_eq]
  fin_cases a <;> fin_cases b <;> simp [brieskorn235Coord]

private theorem cartanE8_eq_zero_of_ne_of_ne_neg_one (a b : Fin 8) (hab : a ≠ b)
    (hne : CartanMatrix.E 8 a b ≠ -1) : CartanMatrix.E 8 a b = 0 := by
  rw [CartanMatrix.E_eight_eq] at hne ⊢
  fin_cases a <;> fin_cases b <;> simp at hab hne ⊢

private theorem brieskorn235_neg_intersectionMatrix_eq_cartanE8 (a b : Fin 8) :
    (-brieskorn235StarPlumbing.intersectionMatrix)
        (brieskorn235VertexEquiv.symm a) (brieskorn235VertexEquiv.symm b) =
      CartanMatrix.E 8 a b := by
  by_cases hab : a = b
  · subst hab
    rw [Matrix.neg_apply, intersectionMatrix_diag, brieskorn235StarPlumbing_weight_eq,
      CartanMatrix.E_diag]
    norm_num
  · by_cases hadj :
        brieskorn235StarPlumbing.toSimpleGraph.Adj
          (brieskorn235VertexEquiv.symm a) (brieskorn235VertexEquiv.symm b)
    · rw [Matrix.neg_apply, brieskorn235StarPlumbing.intersectionMatrix_of_adj hadj,
        (brieskorn235_adj_iff a b).mp hadj]
    · rw [Matrix.neg_apply,
        brieskorn235StarPlumbing.intersectionMatrix_of_not_adj
          (fun h ↦ hab (brieskorn235VertexEquiv.symm.injective h)) hadj, neg_zero]
      exact (cartanE8_eq_zero_of_ne_of_ne_neg_one a b hab
        (mt (brieskorn235_adj_iff a b).mpr hadj)).symm

private noncomputable def typeE8CarrierEquiv : (Fin 8 → ℤ) ≃ₗ[ℤ] typeE₈RootLattice :=
  { toFun := fun x ↦
      ⟨fun j ↦ (x j : ℚ), (mem_typeE₈RootLattice_carrier_iff _).mpr fun j ↦ ⟨x j, rfl⟩⟩
    invFun := fun v j ↦ Classical.choose (((mem_typeE₈RootLattice_carrier_iff v.1).mp v.2) j)
    map_add' := fun _ _ ↦ by ext j; simp
    map_smul' := fun _ _ ↦ by ext j; simp
    left_inv := fun x ↦ by
      ext j; dsimp only
      exact_mod_cast Classical.choose_spec
        (((mem_typeE₈RootLattice_carrier_iff _).mp
          ((mem_typeE₈RootLattice_carrier_iff _).mpr fun i ↦ ⟨x i, rfl⟩)) j)
    right_inv := fun v ↦ by
      ext j; exact Classical.choose_spec (((mem_typeE₈RootLattice_carrier_iff v.1).mp v.2) j) }

private theorem coe_typeE8CarrierEquiv (x : Fin 8 → ℤ) :
    (typeE8CarrierEquiv x : Fin 8 → ℚ) = fun j ↦ (x j : ℚ) := rfl

/-- Explicit integral lattice isometry identifying the negated intersection lattice of the
Brieskorn `(2, 3, 5)` star plumbing with the positive-definite `E₈` root lattice. -/
noncomputable def brieskorn235NegatedLatticeIsometryE8 :
    IntegralLattice.Isometry brieskorn235StarPlumbing.negatedIntegralLattice typeE₈RootLattice := by
  let reindex := LinearEquiv.funCongrLeft ℤ ℤ brieskorn235VertexEquiv.symm
  let e : brieskorn235StarPlumbing.negatedIntegralLattice ≃ₗ[ℤ] typeE₈RootLattice :=
    brieskorn235StarPlumbing.negatedIntegralLatticeEquiv.symm.trans
      (reindex.trans typeE8CarrierEquiv)
  refine IntegralLattice.Isometry.ofCarrierEquiv e ?_
  intro x y
  obtain ⟨u, rfl⟩ : ∃ u : Fin 8 → ℤ,
      brieskorn235StarPlumbing.negatedIntegralLatticeEquiv (reindex.symm u) = x :=
    ⟨reindex (brieskorn235StarPlumbing.negatedIntegralLatticeEquiv.symm x),
      by rw [LinearEquiv.symm_apply_apply, LinearEquiv.apply_symm_apply]⟩
  obtain ⟨v, rfl⟩ : ∃ v : Fin 8 → ℤ,
      brieskorn235StarPlumbing.negatedIntegralLatticeEquiv (reindex.symm v) = y :=
    ⟨reindex (brieskorn235StarPlumbing.negatedIntegralLatticeEquiv.symm y),
      by rw [LinearEquiv.symm_apply_apply, LinearEquiv.apply_symm_apply]⟩
  have hx : e (brieskorn235StarPlumbing.negatedIntegralLatticeEquiv (reindex.symm u)) =
      typeE8CarrierEquiv u := by simp [e]
  have hy : e (brieskorn235StarPlumbing.negatedIntegralLatticeEquiv (reindex.symm v)) =
      typeE8CarrierEquiv v := by simp [e]
  rw [hx, hy, integralForm_negatedIntegralLatticeEquiv]
  apply Int.cast_injective (α := ℚ)
  rw [integralForm_cast, coe_typeE8CarrierEquiv, coe_typeE8CarrierEquiv,
    form_typeE₈RootLattice_intCast]
  have hsum : ((u ᵥ* CartanMatrix.E 8) ⬝ᵥ v : ℤ) =
      ∑ i : Fin 8, ∑ j : Fin 8, u i * CartanMatrix.E 8 i j * v j := by
    simp only [dotProduct, Matrix.vecMul, Finset.sum_mul]; rw [Finset.sum_comm]
  have hL : -brieskorn235StarPlumbing.intersectionForm (reindex.symm u) (reindex.symm v) =
      ∑ a, ∑ b, reindex.symm u a * (-brieskorn235StarPlumbing.intersectionMatrix) a b *
        reindex.symm v b := by
    rw [intersectionForm_apply, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun a _ ↦ by
      rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun b _ ↦ by simp [Matrix.neg_apply]
  rw [hL, hsum]; norm_cast
  rw [← Equiv.sum_comp brieskorn235VertexEquiv.symm]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [← Equiv.sum_comp brieskorn235VertexEquiv.symm]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [brieskorn235_neg_intersectionMatrix_eq_cartanE8]
  simp [reindex]

private theorem det_eq_neg_one_pow_card_mul_det_neg {α : Type*} [Fintype α] [DecidableEq α]
    (M : Matrix α α ℤ) : M.det = (-1 : ℤ) ^ Fintype.card α * (-M).det := by
  rw [Matrix.det_neg, ← mul_assoc, ← pow_add, ← two_mul, pow_mul]; norm_num

/-- Poincaré homology sphere `Σ(2, 3, 5)` witness: `brieskorn235StarPlumbing` is negative definite,
has `(-M).det = 1` and `M.det = 1`, is unimodular with trivial `BoundaryH1`, has an even negated
intersection lattice, and its negated intersection lattice is isometric to `typeE₈RootLattice`. -/
theorem poincareSphereE8_starPlumbing_witness :
    brieskorn235StarPlumbing.IsNegativeDefinite ∧
    (-brieskorn235StarPlumbing.intersectionMatrix).det = 1 ∧
    brieskorn235StarPlumbing.intersectionMatrix.det = 1 ∧
    brieskorn235StarPlumbing.IsUnimodular ∧
    Subsingleton brieskorn235StarPlumbing.BoundaryH1 ∧
    brieskorn235StarPlumbing.negatedIntegralLattice.IsEven ∧
    Nonempty (IntegralLattice.Isometry
      brieskorn235StarPlumbing.negatedIntegralLattice typeE₈RootLattice) := by
  have hdetNeg : (-brieskorn235StarPlumbing.intersectionMatrix).det = 1 := by
    rw [← determinant_negatedIntegralLattice,
      brieskorn235NegatedLatticeIsometryE8.determinant_eq, determinant_typeE₈RootLattice]
  have hdet : brieskorn235StarPlumbing.intersectionMatrix.det = 1 := by
    rw [det_eq_neg_one_pow_card_mul_det_neg, Fintype.card_congr brieskorn235VertexEquiv, hdetNeg]
    norm_num
  have hunim : brieskorn235StarPlumbing.IsUnimodular :=
    (isUnimodular_iff _).mpr (by rw [hdet]; exact isUnit_one)
  exact ⟨brieskorn235StarPlumbing_isNegativeDefinite, hdetNeg, hdet, hunim,
    (isUnimodular_iff_subsingleton_boundaryH1 _).mp hunim,
    brieskorn235NegatedLatticeIsometryE8.isEven_iff.mpr isEven_typeE₈RootLattice,
    ⟨brieskorn235NegatedLatticeIsometryE8⟩⟩

/-- A non-unimodular star-shaped Seifert plumbing obtained from the `(2, 3, 5)` legs by shifting
the central framing to `-3`, yielding Euler number `31 / 30` and determinant `31`. -/
def brieskorn235ShiftedStarPlumbing :
    PlumbingGraph (StarVertex fun i : Fin 3 ↦ (hjExpand (![2, 3, 5] i) (![1, 2, 4] i)).length) :=
  hjStarPlumbing 3 ![2, 3, 5] ![1, 2, 4]

theorem brieskorn235ShiftedStarPlumbing_def :
    brieskorn235ShiftedStarPlumbing = hjStarPlumbing 3 ![2, 3, 5] ![1, 2, 4] := by rfl

/-- Non-unimodular sharpness witness: `brieskorn235ShiftedStarPlumbing` has rational Euler number
`31 / 30`, intersection determinant `31`, is negative definite and non-unimodular with nontrivial
`BoundaryH1` of order `31`, and both its central vertex blowup and its edge blowup along the
first leg negate the determinant to `-31`, preserve `Nat.card BoundaryH1 = 31`, and induce
linking-form isometries on `discriminantBilinearModule`. -/
theorem nonUnimodularStarPlumbing_blowup_discriminant_witness :
    let P := brieskorn235ShiftedStarPlumbing
    let v₀ : StarVertex fun i : Fin 3 ↦ (hjExpand (![2, 3, 5] i) (![1, 2, 4] i)).length := none
    let v₁ : StarVertex fun i : Fin 3 ↦ (hjExpand (![2, 3, 5] i) (![1, 2, 4] i)).length :=
      some ⟨0, ⟨0, by dsimp only; rw [brieskorn235_len0]; omega⟩⟩
    have hadj : P.toSimpleGraph.Adj v₀ v₁ := by
      rw [show P = hjStarPlumbing 3 ![2, 3, 5] ![1, 2, 4] from brieskorn235ShiftedStarPlumbing_def,
        hjStarPlumbing_def, starPlumbing_adj_none_some]
    seifertEulerNumber 3 ![2, 3, 5] ![1, 2, 4] = 31 / 30 ∧
    (-P.intersectionMatrix).det = 31 ∧
    P.intersectionMatrix.det = 31 ∧
    P.IsNegativeDefinite ∧
    ¬P.IsUnimodular ∧
    Nat.card P.BoundaryH1 = 31 ∧
    Nontrivial P.BoundaryH1 ∧
    (P.blowUpVertex v₀).intersectionMatrix.det = -31 ∧
    (P.blowUpEdge v₀ v₁ hadj).intersectionMatrix.det = -31 ∧
    Nat.card (P.blowUpVertex v₀).BoundaryH1 = 31 ∧
    Nat.card (P.blowUpEdge v₀ v₁ hadj).BoundaryH1 = 31 ∧
    (∃ (_ : P.negatedIntegralLattice.IsNondegenerate)
       (_ : (P.blowUpVertex v₀).negatedIntegralLattice.IsNondegenerate)
       (_ : (P.blowUpEdge v₀ v₁ hadj).negatedIntegralLattice.IsNondegenerate),
      Nonempty (FiniteBilinearModule.Isometry
        (P.blowUpVertex v₀).negatedIntegralLattice.discriminantBilinearModule
        P.negatedIntegralLattice.discriminantBilinearModule) ∧
      Nonempty (FiniteBilinearModule.Isometry
        (P.blowUpEdge v₀ v₁ hadj).negatedIntegralLattice.discriminantBilinearModule
        P.negatedIntegralLattice.discriminantBilinearModule)) := by
  intro P v₀ v₁ hadj
  have hq : ∀ i : Fin 3, 0 < (![1, 2, 4] : Fin 3 → ℕ) i := fun i ↦ by fin_cases i <;> norm_num
  have hqp : ∀ i : Fin 3, (![1, 2, 4] : Fin 3 → ℕ) i < (![2, 3, 5] : Fin 3 → ℕ) i :=
    fun i ↦ by fin_cases i <;> norm_num
  have hcop : ∀ i : Fin 3, Nat.Coprime ((![2, 3, 5] : Fin 3 → ℕ) i)
      ((![1, 2, 4] : Fin 3 → ℕ) i) := fun i ↦ by fin_cases i <;> decide
  have heuler : seifertEulerNumber 3 ![2, 3, 5] ![1, 2, 4] = 31 / 30 := by
    rw [seifertEulerNumber_def, Fin.sum_univ_three]; norm_num
  obtain ⟨_, hdetRat, hpos⟩ := seifertStarPlumbing_intersectionDet_euler 3 ![2, 3, 5] ![1, 2, 4]
    hq hqp hcop
  have hdetNeg : (-P.intersectionMatrix).det = 31 := by
    have hq31 : (((-P.intersectionMatrix).det : ℤ) : ℚ) = 31 := by
      rw [show P = hjStarPlumbing 3 ![2, 3, 5] ![1, 2, 4] from brieskorn235ShiftedStarPlumbing_def,
        hdetRat, heuler, Fin.prod_univ_three]; norm_num
    exact_mod_cast hq31
  have hdet : P.intersectionMatrix.det = 31 := by
    rw [det_eq_neg_one_pow_card_mul_det_neg, Fintype.card_congr brieskorn235VertexEquiv, hdetNeg]
    norm_num
  obtain ⟨hnd, _, _⟩ := hpos (by rw [heuler]; norm_num)
  have hndP : P.IsNegativeDefinite := by
    rwa [show P = hjStarPlumbing 3 ![2, 3, 5] ![1, 2, 4] from brieskorn235ShiftedStarPlumbing_def]
  have hcard31 : Nat.card P.BoundaryH1 = 31 := by
    rw [hndP.natCard_boundaryH1, hdet]; norm_num
  have hnotUnim : ¬P.IsUnimodular := by
    rw [isUnimodular_iff_natCard_boundaryH1_eq_one, hcard31]; norm_num
  have hnontriv : Nontrivial P.BoundaryH1 :=
    not_subsingleton_iff_nontrivial.mp fun hsub ↦
      hnotUnim ((isUnimodular_iff_subsingleton_boundaryH1 P).mpr hsub)
  have hdetNe : P.intersectionMatrix.det ≠ 0 := by rw [hdet]; norm_num
  have hdetV : (P.blowUpVertex v₀).intersectionMatrix.det = -31 := by
    rw [det_blowUpVertex_intersectionMatrix, hdet]
  have hdetE : (P.blowUpEdge v₀ v₁ hadj).intersectionMatrix.det = -31 := by
    rw [det_blowUpEdge_intersectionMatrix, hdet]
  refine ⟨heuler, hdetNeg, hdet, hndP, hnotUnim, hcard31, hnontriv, hdetV, hdetE,
    by rw [Nat.card_congr (boundaryH1BlowUpVertexEquiv P v₀).toEquiv, hcard31],
    by rw [Nat.card_congr (boundaryH1BlowUpEdgeEquiv P v₀ v₁ hadj).toEquiv, hcard31], ?_⟩
  let iP := P.isNondegenerate_negatedIntegralLattice_of_det_ne_zero hdetNe
  let iV := (P.blowUpVertex v₀).isNondegenerate_negatedIntegralLattice_of_det_ne_zero
    (by rw [hdetV]; norm_num)
  let iE := (P.blowUpEdge v₀ v₁ hadj).isNondegenerate_negatedIntegralLattice_of_det_ne_zero
    (by rw [hdetE]; norm_num)
  exact ⟨iP, iV, iE, ⟨discriminantBilinearIsometryBlowUpVertex P v₀⟩,
    ⟨discriminantBilinearIsometryBlowUpEdge P v₀ v₁ hadj⟩⟩

end LowDimTopology.WuCerfSeifertPlumb
