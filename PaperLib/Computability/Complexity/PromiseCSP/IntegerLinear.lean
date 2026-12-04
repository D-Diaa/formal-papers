module

public import CslibFrontier.Computability.Complexity.Classes.P
public import CslibFrontier.Computability.PolyTime.LinearAlgebra.RationalElimination
public import Mathlib.Data.Matrix.Mul
import PaperLib.Computability.Complexity.PromiseCSP.HermiteMod
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Fold
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Gcd
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Computability.PolyTime.Int.Table
import Mathlib.Algebra.Module.Submodule.Lattice
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.List.GetD
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Polynomial-Time Integer Linear Equation Feasibility

This module proves under standard Lean axioms that deciding feasibility of a finite system of
integer linear equations $A w = b$ ($A \in \mathbb{Z}^{m \times n}$, $b \in \mathbb{Z}^m$,
$w \in \mathbb{Z}^n$) belongs to deterministic polynomial time `P` on multi-tape Turing machines
(Kannan–Bachem 1979; Domich–Kannan–Trotter 1987).

Given an integer equation system `(A, b)`:
1. Test rational consistency $A x = b$ over $\mathbb{Q}$ and extract a maximal linearly independent
   pivot submatrix $B = A[S, C] \in \mathbb{Z}^{r \times r}$ ($\det B \neq 0$) using
   Bareiss–Jordan elimination (`Cslib.LinearAlgebra.ratSolve`, `rationalElim`).
2. Compute the least common multiple $g \ge 1$ of all denominators of the entries of $B^{-1}$. By
   Cramer's rule $g \mid |\det B|$, and $g \mathbb{Z}^r$ lies in the integer column lattice of
   $A[S, \cdot]$.
3. Invoke `PaperLib.Computability.PCSP.decideModLattice` modulo $g$ on the columns of
   $A[S, \cdot]$ and target $b[S]$.

## Main definitions

- `PaperLib.Computability.PCSP.IntLinearEq`: an integer linear equation instance `(matrix, rhs)`.
- `PaperLib.Computability.PCSP.encIntLinearEq`: binary encoding of `IntLinearEq` with unary matrix
  dimensions and signed-binary entries.
- `PaperLib.Computability.PCSP.decideIntLinear`: polynomial-time Boolean decision procedure for
  $\exists w \in \mathbb{Z}^n,\; A w = b$.
- `PaperLib.Computability.PCSP.intLinearFeasibility`: the language of feasible integer linear
  equation instances.

## Main results

- `PaperLib.Computability.PCSP.decideIntLinear_eq_true_iff`: `decideIntLinear sys = true` if and
  only if `sys.matrix.toMatrix *ᵥ w = fun i => sys.rhs.getD i.val 0` has an integer solution `w`.
- `PaperLib.Computability.PCSP.computableInPolyTime_decideIntLinear`: `decideIntLinear` is
  computable in polynomial time on multi-tape Turing machines.
- `PaperLib.Computability.PCSP.intLinearFeasibility_mem_P`: `intLinearFeasibility ∈ P`.

## References

- R. Kannan and A. Bachem, *Polynomial algorithms for computing the Smith and Hermite normal forms
  of an integer matrix*, SIAM J. Comput. 8(4), 499–507, 1979, doi:10.1137/0208040.
- P. D. Domich, R. Kannan, and L. E. Trotter Jr., *Hermite normal form computation using modulo
  determinant arithmetic*, Math. Oper. Res. 12(1), 50–59, 1987, doi:10.1287/moor.12.1.50.
-/

public section

namespace PaperLib

namespace Computability

namespace PCSP

open Matrix Cslib.LinearAlgebra Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open scoped IntTable RatTable RationalElimResult LinearSystemInput LinearSolveResult

/-- An integer linear equation instance $A w = b$, consisting of an integer matrix table `matrix`
and an integer right-hand side list `rhs` (read with default `0`). -/
@[ext] structure IntLinearEq where
  /-- The coefficient matrix $A \in \mathbb{Z}^{m \times n}$. -/
  matrix : IntTable
  /-- The right-hand side vector $b \in \mathbb{Z}^m$ (padded with `0`). -/
  rhs : List ℤ

/-- Canonical multi-tape binary encoding of `IntLinearEq` (unary dimensions, binary entries). -/
abbrev encIntLinearEq : IntLinearEq ↪ List Bool :=
  ⟨fun s => encPair IntTable.enc (encList encIntBin) (s.matrix, s.rhs),
    fun ⟨_, _⟩ ⟨_, _⟩ h => by cases (encPair IntTable.enc (encList encIntBin)).injective h; rfl⟩

private theorem getD_map_range {α : Type*} (f : ℕ → α) (d : α) {n i : ℕ} (hi : i < n) :
    ((List.range n).map f).getD i d = f i := by
  rw [List.getD_eq_getElem _ _ (by simp [hi])]; simp

private def unitRatVec (r k : ℕ) : List ℚ :=
  (List.range r).map fun a => if a = k then 1 else 0

private def lcmNat (a b : ℕ) : ℕ :=
  (a / Nat.gcd a b) * b

private def toRatTable (A : IntTable) : RatTable :=
  Cslib.RowTable.tabulate A.numRows A.numCols fun i j => (A.entry i j : ℚ)

private def pivotSubRatTable (A : IntTable) (pRows pCols : List ℕ) : RatTable :=
  let r := pRows.length
  Cslib.RowTable.tabulate r r fun a c => (A.entry (pRows.getD a 0) (pCols.getD c 0) : ℚ)

private def pivotInvEntries (A : IntTable) (pRows pCols : List ℕ) : List ℚ :=
  let r := pRows.length
  let subB := pivotSubRatTable A pRows pCols
  ((List.range r).map fun k => (ratSolve ⟨subB, unitRatVec r k⟩).solution.getD []).flatten

private def computePivotModulus (A : IntTable) (pRows pCols : List ℕ) : ℕ :=
  (pivotInvEntries A pRows pCols).foldl (fun d q => lcmNat d q.den) 1

private def pivotColsOf (A : IntTable) (pRows : List ℕ) : List (List ℤ) :=
  let r := pRows.length
  (List.range A.numCols).map fun j => (List.range r).map fun a => A.entry (pRows.getD a 0) j

/-- Polynomial-time decision procedure for integer linear equation feasibility
$\exists w \in \mathbb{Z}^n,\; A w = b$. -/
def decideIntLinear (sys : IntLinearEq) : Bool :=
  let A := sys.matrix
  let ratA := toRatTable A
  let ratB : List ℚ := (List.range A.numRows).map fun i => (sys.rhs.getD i 0 : ℚ)
  if (ratSolve ⟨ratA, ratB⟩).solution.isSome then
    let el := rationalElim ratA
    let r := el.pivotRows.length
    let g := computePivotModulus A el.pivotRows el.pivotCols
    let cols := pivotColsOf A el.pivotRows
    let bS := (List.range r).map fun a => sys.rhs.getD (el.pivotRows.getD a 0) 0
    decideModLattice g r cols bS
  else false

/-- The language of feasible integer linear equation instances $A w = b$. -/
def intLinearFeasibility : Set IntLinearEq :=
  {sys | ∃ w : Fin sys.matrix.numCols → ℤ,
    sys.matrix.toMatrix *ᵥ w = fun i => sys.rhs.getD i.val 0}

/-! ### Cramer denominator bound and correctness of `decideIntLinear` -/

private theorem lcmNat_eq_lcm (a b : ℕ) : lcmNat a b = Nat.lcm a b := by
  unfold lcmNat Nat.lcm
  rw [Nat.div_mul_right_comm (Nat.gcd_dvd_left a b)]

private theorem rat_den_dvd_of_int_mul {q : ℚ} {D z : ℤ} (h : (D : ℚ) * q = (z : ℚ)) :
    q.den ∣ D.natAbs := by
  have hqd : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.pos.ne'
  have h1 : (D : ℚ) * ((q.num : ℚ) / (q.den : ℚ)) = (z : ℚ) := by rwa [Rat.num_div_den]
  have h2 : (D : ℚ) * (q.num : ℚ) = (z : ℚ) * (q.den : ℚ) := by
    calc (D : ℚ) * (q.num : ℚ) = (D : ℚ) * ((q.num : ℚ) / (q.den : ℚ)) * (q.den : ℚ) := by
          field_simp
      _ = (z : ℚ) * (q.den : ℚ) := by rw [h1]
  have hmul : D * q.num = z * (q.den : ℤ) := by exact_mod_cast h2
  have hna : D.natAbs * q.num.natAbs = q.den * z.natAbs := by
    rw [← Int.natAbs_mul, hmul, Int.natAbs_mul, Int.natAbs_natCast, mul_comm]
  exact q.reduced.symm.dvd_of_dvd_mul_right ⟨z.natAbs, hna⟩

private theorem submatrix_inv_col_spec (A : IntTable) (pRows pCols : List ℕ)
    (hdet : (Matrix.of fun (a c : Fin pRows.length) =>
      A.entry (pRows.getD a.val 0) (pCols.getD c.val 0)).det ≠ 0)
    (k : Fin pRows.length) :
    let r := pRows.length
    let B : Matrix (Fin r) (Fin r) ℤ :=
      Matrix.of fun a c => A.entry (pRows.getD a.val 0) (pCols.getD c.val 0)
    let col := (ratSolve ⟨pivotSubRatTable A pRows pCols, unitRatVec r k.val⟩).solution.getD []
    col.length = r ∧
      (∀ a : Fin r, ∑ c : Fin r, (B a c : ℚ) * col.getD c.val 0 = if a = k then 1 else 0) ∧
      ∀ q ∈ col, q.den ∣ B.det.natAbs := by
  intro r B
  let subB := pivotSubRatTable A pRows pCols
  have hmat : ∀ a c : Fin r, subB.toMatrix a c = (B a c : ℚ) := fun a c => by
    change (Cslib.RowTable.tabulate r r _).entry a.val c.val = _
    rw [Cslib.RowTable.entry_tabulate_of_lt _ a.isLt c.isLt]; rfl
  have hDne : (B.det : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hdet
  have hBdetQ : (B.map (Int.cast : ℤ → ℚ)).det ≠ 0 := by
    have hm : (B.map (Int.cast : ℤ → ℚ)).det = (B.det : ℚ) :=
      ((Int.castRingHom ℚ).map_det B).symm
    rw [hm]; exact hDne
  have hunit : IsUnit (B.map (Int.cast : ℤ → ℚ)).det := isUnit_iff_ne_zero.mpr hBdetQ
  let xTrue : Fin r → ℚ := fun c => ((B.adjugate c k : ℤ) : ℚ) / (B.det : ℚ)
  have hxTrue : ∀ a : Fin r, ∑ c : Fin r, (B a c : ℚ) * xTrue c = if a = k then 1 else 0 := by
    intro a
    have hadj : ∑ c : Fin r, B a c * B.adjugate c k = B.det * (if a = k then 1 else 0) := by
      have h := congrFun (congrFun (Matrix.mul_adjugate B) a) k
      simpa [Matrix.mul_apply, Matrix.one_apply, mul_ite] using h
    calc ∑ c : Fin r, (B a c : ℚ) * (((B.adjugate c k : ℤ) : ℚ) / (B.det : ℚ))
        = (∑ c : Fin r, ((B a c * B.adjugate c k : ℤ) : ℚ)) / (B.det : ℚ) := by
          rw [Finset.sum_div]; refine Finset.sum_congr rfl fun c _ => ?_; push_cast; ring
      _ = ((B.det * (if a = k then 1 else 0) : ℤ) : ℚ) / (B.det : ℚ) := by
          rw [← Int.cast_sum, hadj]
      _ = if a = k then 1 else 0 := by split_ifs <;> simp [hDne]
  have hex : ∃ x : Fin subB.numCols → ℚ,
      subB.toMatrix *ᵥ x = fun i : Fin subB.numRows => (unitRatVec r k.val).getD i.val 0 := by
    refine ⟨xTrue, ?_⟩
    ext i
    let i' : Fin r := ⟨i.val, i.isLt⟩
    change ∑ j : Fin r, subB.toMatrix i' j * xTrue j = (unitRatVec r k.val).getD i'.val 0
    have hu : (unitRatVec r k.val).getD i'.val 0 = if i' = k then 1 else 0 := by
      dsimp only [unitRatVec]; rw [getD_map_range _ 0 i'.isLt]; simp [Fin.ext_iff]
    rw [hu, ← hxTrue i']
    exact Finset.sum_congr rfl fun c _ => by rw [hmat i' c]
  have hspec := ratSolve_spec ⟨subB, unitRatVec r k.val⟩
  intro colOut
  have hcolOut : colOut = (ratSolve ⟨subB, unitRatVec r k.val⟩).solution.getD [] := rfl
  rcases hsol : (ratSolve ⟨subB, unitRatVec r k.val⟩).solution with _ | col
  · exact False.elim ((hspec.2.mp hsol) hex)
  · have hco : colOut = col := by rw [hcolOut, hsol]; rfl
    rw [hco]
    obtain ⟨hclen, hcmul⟩ := hspec.1 col hsol
    have hclen' : col.length = r := hclen
    have hmul_eq : ∀ a : Fin r,
        ∑ c : Fin r, (B a c : ℚ) * col.getD c.val 0 = if a = k then 1 else 0 := by
      intro a
      have ha : ∑ c : Fin r, subB.toMatrix a c * col.getD c.val 0 =
          (unitRatVec r k.val).getD a.val 0 := congrFun hcmul ⟨a.val, a.isLt⟩
      have hu : (unitRatVec r k.val).getD a.val 0 = if a = k then 1 else 0 := by
        dsimp only [unitRatVec]; rw [getD_map_range _ 0 a.isLt]; simp [Fin.ext_iff]
      rw [← hu, ← ha]
      exact Finset.sum_congr rfl fun c _ => by rw [hmat a c]
    have hcol_eq : ∀ c : Fin r, col.getD c.val 0 = xTrue c := by
      let u : Fin r → ℚ := fun c => col.getD c.val 0
      have hBu : B.map (Int.cast : ℤ → ℚ) *ᵥ u = B.map (Int.cast : ℤ → ℚ) *ᵥ xTrue := by
        ext a; simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, u, hmul_eq a, hxTrue a]
      have heq : u = xTrue := by
        have h1 : (B.map (Int.cast : ℤ → ℚ))⁻¹ *ᵥ (B.map (Int.cast : ℤ → ℚ) *ᵥ u) = u := by
          rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hunit, Matrix.one_mulVec]
        have h2 : (B.map (Int.cast : ℤ → ℚ))⁻¹ *ᵥ (B.map (Int.cast : ℤ → ℚ) *ᵥ xTrue) = xTrue := by
          rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hunit, Matrix.one_mulVec]
        rw [← h1, hBu, h2]
      exact fun c => congrFun heq c
    refine ⟨hclen', hmul_eq, fun q hq => ?_⟩
    obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hq
    have hidx' : idx < r := hclen' ▸ hidx
    have hq_eq : col[idx] = xTrue ⟨idx, hidx'⟩ := by
      rw [← List.getD_eq_getElem col 0 hidx]; exact hcol_eq ⟨idx, hidx'⟩
    rw [hq_eq]
    refine rat_den_dvd_of_int_mul (z := B.adjugate ⟨idx, hidx'⟩ k) ?_
    dsimp only [xTrue]; field_simp

private theorem computePivotModulus_spec (A : IntTable) (pRows pCols : List ℕ)
    (hdet : (Matrix.of fun (a c : Fin pRows.length) =>
      A.entry (pRows.getD a.val 0) (pCols.getD c.val 0)).det ≠ 0) :
    let r := pRows.length
    let B : Matrix (Fin r) (Fin r) ℤ :=
      Matrix.of fun a c => A.entry (pRows.getD a.val 0) (pCols.getD c.val 0)
    let g := computePivotModulus A pRows pCols
    0 < g ∧ g ∣ B.det.natAbs ∧
      ∀ k : Fin r, ∃ u : Fin r → ℤ, B *ᵥ u = Pi.single k (g : ℤ) := by
  set r := pRows.length
  set B : Matrix (Fin r) (Fin r) ℤ :=
    Matrix.of fun a c => A.entry (pRows.getD a.val 0) (pCols.getD c.val 0)
  have hDpos : 0 < B.det.natAbs := Int.natAbs_pos.mpr hdet
  have hfold : ∀ (l : List ℚ) (acc : ℕ), 0 < acc → acc ∣ B.det.natAbs →
      (∀ q ∈ l, q.den ∣ B.det.natAbs) →
      let out := l.foldl (fun d q => lcmNat d q.den) acc
      0 < out ∧ out ∣ B.det.natAbs ∧ acc ∣ out ∧ ∀ q ∈ l, q.den ∣ out := by
    intro l
    induction l with
    | nil => intro acc hp hd _; exact ⟨hp, hd, dvd_rfl, by simp⟩
    | cons q qs ih =>
      intro acc hp hd hqs
      have heq := lcmNat_eq_lcm acc q.den
      have hd' : lcmNat acc q.den ∣ B.det.natAbs := heq ▸ Nat.lcm_dvd hd (hqs q (by simp))
      have hp' : 0 < lcmNat acc q.den := Nat.pos_of_dvd_of_pos hd' hDpos
      obtain ⟨hpo, hdo, hdiv, hall⟩ := ih _ hp' hd' (fun x hx => hqs x (by simp [hx]))
      refine ⟨hpo, hdo, dvd_trans (heq ▸ Nat.dvd_lcm_left acc q.den) hdiv, fun x hx => ?_⟩
      rcases List.mem_cons.mp hx with rfl | hxs
      · exact dvd_trans (heq ▸ Nat.dvd_lcm_right acc x.den) hdiv
      · exact hall x hxs
  have hent_dvd : ∀ q ∈ pivotInvEntries A pRows pCols, q.den ∣ B.det.natAbs := by
    intro q hq
    simp only [pivotInvEntries, List.mem_flatten, List.mem_map, List.mem_range] at hq
    rcases hq with ⟨col, ⟨k, hk, rfl⟩, hqc⟩
    exact (submatrix_inv_col_spec A pRows pCols hdet ⟨k, hk⟩).2.2 q hqc
  obtain ⟨hg_pos, hg_dvd, _, hg_all⟩ :=
    hfold (pivotInvEntries A pRows pCols) 1 Nat.one_pos (one_dvd _) hent_dvd
  set g := computePivotModulus A pRows pCols
  refine ⟨hg_pos, hg_dvd, fun k => ?_⟩
  obtain ⟨hclen, hcmul, _⟩ := submatrix_inv_col_spec A pRows pCols hdet k
  set col := (ratSolve ⟨pivotSubRatTable A pRows pCols, unitRatVec r k.val⟩).solution.getD []
  let u : Fin r → ℤ := fun c => (col.getD c.val 0).num * ((g / (col.getD c.val 0).den : ℕ) : ℤ)
  have hu_cast : ∀ c : Fin r, (u c : ℚ) = (g : ℚ) * col.getD c.val 0 := by
    intro c
    have hc : c.val < col.length := hclen ▸ c.isLt
    set q := col.getD c.val 0
    have hqcol : q ∈ col := by
      dsimp only [q]; rw [List.getD_eq_getElem _ _ hc]; exact List.getElem_mem hc
    have hqflat : q ∈ pivotInvEntries A pRows pCols :=
      List.mem_flatten.mpr ⟨col, List.mem_map.mpr ⟨k.val, List.mem_range.mpr k.isLt, rfl⟩, hqcol⟩
    obtain ⟨t, ht⟩ := hg_all q hqflat
    have hqd : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.pos.ne'
    have ht_div : g / q.den = t := by
      have hg' : g = q.den * t := ht
      rw [hg', Nat.mul_div_cancel_left t q.pos]
    have hq_eq : (q.num : ℚ) = q * (q.den : ℚ) := by
      have hr := Rat.num_div_den q
      field_simp [hqd] at hr
      linarith
    have hu_t : (u c : ℚ) = (q.num : ℚ) * (t : ℚ) := by
      change ((q.num * ((g / q.den : ℕ) : ℤ) : ℤ) : ℚ) = _
      rw [ht_div]; push_cast; rfl
    calc (u c : ℚ) = (q.num : ℚ) * (t : ℚ) := hu_t
      _ = ((q.den : ℚ) * (t : ℚ)) * q := by rw [hq_eq]; ring
      _ = (g : ℚ) * q := by congr 1; exact_mod_cast ht.symm
  refine ⟨u, ?_⟩
  ext a
  apply Int.cast_injective (α := ℚ)
  have hsum : ((B *ᵥ u) a : ℚ) = (g : ℚ) * (if a = k then 1 else 0) := by
    rw [← hcmul a, Finset.mul_sum]
    simp only [Matrix.mulVec, dotProduct, Int.cast_sum, Int.cast_mul, hu_cast]
    refine Finset.sum_congr rfl fun c _ => by ring
  rw [hsum, Pi.single_apply]
  split_ifs <;> simp

private theorem pivot_submatrix_det_ne_zero (A : IntTable) :
    let el := rationalElim (toRatTable A)
    el.pivotRows.length = el.pivotCols.length ∧
      (∀ i ∈ el.pivotRows, i < A.numRows) ∧
      (∀ j ∈ el.pivotCols, j < A.numCols) ∧
      el.pivotCols.Nodup ∧
      (Matrix.of fun (a c : Fin el.pivotRows.length) =>
        A.entry (el.pivotRows.getD a.val 0) (el.pivotCols.getD c.val 0)).det ≠ 0 := by
  set ratA := toRatTable A
  set st := bareissElim (clearDenoms ratA)
  have hinv := bareissElim_inv (clearDenoms_wellFormed ratA)
  change st.pivotRows.length = st.pivotCols.length ∧
    (∀ i ∈ st.pivotRows, i < A.numRows) ∧ (∀ j ∈ st.pivotCols, j < A.numCols) ∧
    st.pivotCols.Nodup ∧
    (Matrix.of fun (a c : Fin st.pivotRows.length) =>
      A.entry (st.pivotRows.getD a.val 0) (st.pivotCols.getD c.val 0)).det ≠ 0
  have hnodup : st.pivotCols.Nodup := hinv.col_strict.imp Nat.ne_of_lt
  refine ⟨hinv.len_eq, hinv.row_lt, hinv.col_dim, hnodup, ?_⟩
  intro hdet0
  let B : Matrix (Fin st.pivotRows.length) (Fin st.pivotRows.length) ℤ :=
    Matrix.of fun a c => A.entry (st.pivotRows.getD a.val 0) (st.pivotCols.getD c.val 0)
  have hdetQ : (B.map (Int.cast : ℤ → ℚ)).det = 0 := by
    have hm : (B.map (Int.cast : ℤ → ℚ)).det = (B.det : ℚ) :=
      ((Int.castRingHom ℚ).map_det B).symm
    rw [hm]; exact_mod_cast hdet0
  obtain ⟨u, hu_ne, hBu⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdetQ
  let cSel : Fin st.pivotRows.length → Fin ratA.numCols := fun c =>
    have hc : c.val < st.pivotCols.length := hinv.len_eq ▸ c.isLt
    ⟨st.pivotCols[c.val]'hc, hinv.col_dim _ (List.getElem_mem hc)⟩
  have hcSel_inj : Function.Injective cSel := fun c₁ c₂ h =>
    Fin.ext ((hnodup.getElem_inj_iff (hi := hinv.len_eq ▸ c₁.isLt)
      (hj := hinv.len_eq ▸ c₂.isLt)).mp (congrArg Fin.val h))
  let v : Fin ratA.numCols → ℚ :=
    fun j => ∑ c : Fin st.pivotRows.length, if cSel c = j then u c else 0
  have hv_cSel : ∀ c, v (cSel c) = u c := fun c => by
    simp only [v]
    rw [Fintype.sum_eq_single c (fun c' hc' => by
      have hne : cSel c' ≠ cSel c := fun h => hc' (hcSel_inj h); simp [hne])]
    simp
  have hv_nonpiv : ∀ j : Fin ratA.numCols, j.val ∉ st.pivotCols → v j = 0 := fun j hj =>
    Finset.sum_eq_zero fun c _ => by
      have hne : cSel c ≠ j := fun h => hj (h ▸ List.getElem_mem (hinv.len_eq ▸ c.isLt))
      simp [hne]
  have hspec := rationalElim_spec ratA
  have hrow_span := hspec.2.2.2.2.2.2.2.2.2.1
  have hker_span := hspec.2.2.2.2.2.2.2.2.2.2.2.2
  have hv_ker : v ∈ LinearMap.ker ratA.toMatrix.mulVecLin := by
    change ratA.toMatrix *ᵥ v = 0
    let Ksub : Submodule ℚ (Fin ratA.numCols → ℚ) :=
      { carrier := {row | row ⬝ᵥ v = 0}
        zero_mem' := zero_dotProduct v
        add_mem' := fun {x y} (hx : x ⬝ᵥ v = 0) (hy : y ⬝ᵥ v = 0) => by
          change (x + y) ⬝ᵥ v = 0; rw [add_dotProduct, hx, hy, add_zero]
        smul_mem' := fun q {x} (hx : x ⬝ᵥ v = 0) => by
          change (q • x) ⬝ᵥ v = 0; rw [smul_dotProduct, hx, smul_zero] }
    have hle : Submodule.span ℚ (Set.range ratA.toMatrix) ≤ Ksub := by
      rw [← hrow_span]; refine Submodule.span_le.mpr ?_
      rintro _ ⟨a, rfl⟩
      let ia : Fin ratA.numRows :=
        ⟨st.pivotRows[a.val]'a.isLt, hinv.row_lt _ (List.getElem_mem a.isLt)⟩
      change ∑ j : Fin ratA.numCols, ratA.toMatrix ia j * v j = 0
      simp only [v, Finset.mul_sum]; rw [Finset.sum_comm]
      have heq : (∑ c : Fin st.pivotRows.length,
          ∑ j : Fin ratA.numCols, ratA.toMatrix ia j * (if cSel c = j then u c else 0)) =
          ((B.map (Int.cast : ℤ → ℚ)) *ᵥ u) a := by
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [Fintype.sum_eq_single (cSel c) (fun j hj => by
          have hne : cSel c ≠ j := hj.symm; simp [hne])]
        simp only [↓reduceIte, B]
        have hent : ratA.toMatrix ia (cSel c) = (A.entry ia.val (cSel c).val : ℚ) :=
          Cslib.RowTable.entry_tabulate_of_lt _ ia.isLt (cSel c).isLt
        rw [hent]
        change (A.entry ia.val (cSel c).val : ℚ) * u c =
          (A.entry (st.pivotRows.getD a.val 0) (st.pivotCols.getD c.val 0) : ℚ) * u c
        rw [List.getD_eq_getElem st.pivotRows 0 a.isLt,
          List.getD_eq_getElem st.pivotCols 0 (hinv.len_eq ▸ c.isLt)]
      exact heq.trans (congrFun hBu a)
    ext i; exact hle (Submodule.subset_span ⟨i, rfl⟩)
  rw [← hker_span, Finsupp.mem_span_range_iff_exists_finsupp] at hv_ker
  obtain ⟨coeff, hcoeff⟩ := hv_ker
  let res := rationalElim ratA
  have hcoeff0 : ∀ idx : Fin res.kernelBasis.length, coeff idx = 0 := by
    intro idx
    have hidx : idx.val < res.nonPivotCols.length := by
      have hl : res.kernelBasis.length = res.nonPivotCols.length := List.length_map _
      exact hl ▸ idx.isLt
    set jn := res.nonPivotCols[idx.val]'hidx
    have hjn_mem : jn ∈ computeNonPivotCols A.numCols st.pivotCols := List.getElem_mem hidx
    simp only [computeNonPivotCols, List.mem_filter, List.mem_range, Bool.not_eq_true',
      List.contains_eq_mem, decide_eq_false_iff_not] at hjn_mem
    let jf : Fin ratA.numCols := ⟨jn, hjn_mem.1⟩
    have hvj : v jf = 0 := hv_nonpiv jf hjn_mem.2
    have hsum : (∑ idx' ∈ coeff.support, coeff idx' * res.kernelBasis[idx'.val].getD jn 0) = 0 := by
      have hc0 := congrFun hcoeff jf
      rw [hvj, Finsupp.sum, Finset.sum_apply jf coeff.support] at hc0
      exact hc0
    have hkb : ∀ idx' : Fin res.kernelBasis.length,
        res.kernelBasis[idx'.val].getD jn 0 = if idx' = idx then 1 else 0 := by
      intro idx'
      have hidx' : idx'.val < res.nonPivotCols.length := by
        have hl : res.kernelBasis.length = res.nonPivotCols.length := List.length_map _
        exact hl ▸ idx'.isLt
      have hge : res.kernelBasis[idx'.val] = buildKernelVec st (res.nonPivotCols[idx'.val]'hidx') :=
        List.getElem_map _
      have hnone : (st.pivotRows.zip st.pivotCols).find? (fun pc => pc.2 == jn) = none :=
        List.find?_eq_none.mpr fun ⟨_, y⟩ hm => by
          simp only [beq_iff_eq]; rintro rfl; exact hjn_mem.2 (List.of_mem_zip hm).2
      have hnp_nodup : res.nonPivotCols.Nodup := List.nodup_range.filter _
      rw [hge, buildKernelVec, getD_map_range _ 0 (hinv.dims.2.symm ▸ hjn_mem.1), hnone]
      have hinj : (jn = res.nonPivotCols[idx'.val]'hidx') ↔ idx' = idx :=
        ⟨fun h => Fin.ext ((hnp_nodup.getElem_inj_iff.mp h).symm),
          fun h => by cases h; rfl⟩
      by_cases he : idx' = idx
      · simp [he, jn]
      · have hne : jn ≠ res.nonPivotCols[idx'.val]'hidx' := mt hinj.mp he
        simp [he, hne]
    simp only [hkb, mul_ite, mul_one, mul_zero] at hsum
    by_cases hmem : idx ∈ coeff.support
    · simpa [Finset.sum_ite_eq', hmem] using hsum
    · exact Finsupp.notMem_support_iff.mp hmem
  have hv0 : ∀ c, v (cSel c) = 0 := fun c => by
    let jc : Fin ratA.numCols := ⟨(cSel c).val, (cSel c).isLt⟩
    have hc0 := congrFun hcoeff jc
    rw [Finsupp.sum, Finset.sum_apply jc coeff.support] at hc0
    rw [← hc0]
    exact Finset.sum_eq_zero fun idx _ => by
      change coeff idx * _ = 0; rw [hcoeff0 idx, zero_mul]
  exact hu_ne (funext fun c => by rw [← hv_cSel c, hv0 c]; rfl)

/-- `decideIntLinear sys = true` if and only if the integer linear equation system $A w = b$
admits a solution $w \in \mathbb{Z}^n$. -/
theorem decideIntLinear_eq_true_iff (sys : IntLinearEq) :
    decideIntLinear sys = true ↔
      ∃ w : Fin sys.matrix.numCols → ℤ,
        sys.matrix.toMatrix *ᵥ w = fun i => sys.rhs.getD i.val 0 := by
  set A := sys.matrix
  set b : Fin A.numRows → ℤ := fun i => sys.rhs.getD i.val 0
  set ratA := toRatTable A
  set ratB : List ℚ := (List.range A.numRows).map fun i => (sys.rhs.getD i 0 : ℚ)
  have hratA : ∀ (i : Fin A.numRows) (j : Fin A.numCols),
      ratA.toMatrix i j = (A.toMatrix i j : ℚ) := fun i j => by
    change (toRatTable A).entry i.val j.val = (A.entry i.val j.val : ℚ)
    exact Cslib.RowTable.entry_tabulate_of_lt _ i.isLt j.isLt
  have hratB : ∀ i : Fin A.numRows, ratB.getD i.val 0 = (b i : ℚ) := fun i =>
    getD_map_range _ 0 i.isLt
  have hsol_spec := ratSolve_spec ⟨ratA, ratB⟩
  change (if (ratSolve ⟨ratA, ratB⟩).solution.isSome then _ else false) = true ↔ _
  rcases hsol : (ratSolve ⟨ratA, ratB⟩).solution with _ | xList
  · simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, false_iff]
    rintro ⟨w, hw⟩
    apply hsol_spec.2.mp hsol
    refine ⟨fun j => (w j : ℚ), ?_⟩
    ext i
    change ∑ j : Fin A.numCols, ratA.toMatrix i j * (w j : ℚ) = ratB.getD i.val 0
    rw [hratB i, ← congrFun hw i]
    simp only [Matrix.mulVec, dotProduct, Int.cast_sum, Int.cast_mul]
    exact Finset.sum_congr rfl fun j _ => by rw [hratA i j]
  · simp only [Option.isSome_some, ↓reduceIte]
    obtain ⟨_, hxmul⟩ := hsol_spec.1 xList hsol
    let x₀ : Fin A.numCols → ℚ := fun j => xList.getD j.val 0
    have hx₀ : ∀ i : Fin A.numRows, ratA.toMatrix i ⬝ᵥ x₀ = (b i : ℚ) := fun i => by
      have hi : (ratA.toMatrix *ᵥ x₀) i = ratB.getD i.val 0 := congrFun hxmul i
      rwa [hratB i] at hi
    set el := rationalElim ratA
    set pRows := el.pivotRows
    set pCols := el.pivotCols
    set r := pRows.length
    obtain ⟨hp_len, hp_row, hp_col, hp_nodup, hBdet⟩ := pivot_submatrix_det_ne_zero A
    obtain ⟨hg_pos, _, hg_solve⟩ := computePivotModulus_spec A pRows pCols hBdet
    set g := computePivotModulus A pRows pCols
    set cols := pivotColsOf A pRows
    set bS := (List.range r).map fun a => sys.rhs.getD (pRows.getD a 0) 0
    have hcols_len : cols.length = A.numCols := by simp [cols, pivotColsOf]
    have hcols_ent : ∀ (j : Fin A.numCols) (a : Fin r),
        (cols.getD j.val []).getD a.val 0 = A.entry (pRows.getD a.val 0) j.val := fun j a => by
      dsimp only [cols, pivotColsOf]
      rw [getD_map_range _ [] j.isLt, getD_map_range _ 0 a.isLt]
    have hrow_span := (rationalElim_spec ratA).2.2.2.2.2.2.2.2.2.1
    have hpiv_iff : ∀ w : Fin A.numCols → ℤ,
        A.toMatrix *ᵥ w = b ↔
          ∀ a : Fin r, ∑ j : Fin A.numCols, w j * A.entry (pRows.getD a.val 0) j.val =
            sys.rhs.getD (pRows.getD a.val 0) 0 := by
      intro w
      constructor
      · intro hw a
        have hlt : pRows.getD a.val 0 < A.numRows := by
          rw [List.getD_eq_getElem _ _ a.isLt]; exact hp_row _ (List.getElem_mem a.isLt)
        have ha := congrFun hw ⟨pRows.getD a.val 0, hlt⟩
        simp only [Matrix.mulVec, dotProduct, Cslib.RowTable.toMatrix_apply, b] at ha
        simpa only [mul_comm] using ha
      · intro hpw
        let diff : Fin A.numCols → ℚ := (fun j => (w j : ℚ)) - x₀
        let Ksub : Submodule ℚ (Fin A.numCols → ℚ) :=
          { carrier := {row | row ⬝ᵥ diff = 0}
            zero_mem' := zero_dotProduct diff
            add_mem' := fun {u v} (hu : u ⬝ᵥ diff = 0) (hv : v ⬝ᵥ diff = 0) => by
              change (u + v) ⬝ᵥ diff = 0; rw [add_dotProduct, hu, hv, add_zero]
            smul_mem' := fun q {u} (hu : u ⬝ᵥ diff = 0) => by
              change (q • u) ⬝ᵥ diff = 0; rw [smul_dotProduct, hu, smul_zero] }
        have hspan_le : Submodule.span ℚ (Set.range ratA.toMatrix) ≤ Ksub := by
          rw [← hrow_span]
          refine Submodule.span_le.mpr ?_
          rintro _ ⟨a, rfl⟩
          have har : a.val < r := a.isLt
          let ia : Fin A.numRows := ⟨pRows[a.val]'har, hp_row _ (List.getElem_mem har)⟩
          change ratA.toMatrix ia ⬝ᵥ diff = 0
          have hq : ratA.toMatrix ia ⬝ᵥ (fun j => (w j : ℚ)) = (b ia : ℚ) := by
            have hpa := hpw ⟨a.val, har⟩
            have hgd : pRows.getD a.val 0 = pRows[a.val]'har := List.getD_eq_getElem _ _ har
            rw [hgd] at hpa
            dsimp only [b, ia]; rw [← hpa]
            simp only [dotProduct, Int.cast_sum, Int.cast_mul]
            exact Finset.sum_congr rfl fun j _ => by
              rw [hratA ia j, mul_comm]; rfl
          have hsub1 : ratA.toMatrix ia ⬝ᵥ diff =
              ratA.toMatrix ia ⬝ᵥ (fun j => (w j : ℚ)) - ratA.toMatrix ia ⬝ᵥ x₀ :=
            dotProduct_sub (ratA.toMatrix ia) (fun j => (w j : ℚ)) x₀
          rw [hsub1, hq, hx₀ ia, sub_self]
        ext i
        apply Int.cast_injective (α := ℚ)
        have hi : ratA.toMatrix i ⬝ᵥ diff = 0 := hspan_le (Submodule.subset_span ⟨i, rfl⟩)
        have hsub2 : ratA.toMatrix i ⬝ᵥ diff =
            ratA.toMatrix i ⬝ᵥ (fun j => (w j : ℚ)) - ratA.toMatrix i ⬝ᵥ x₀ :=
          dotProduct_sub (ratA.toMatrix i) (fun j => (w j : ℚ)) x₀
        rw [hsub2, hx₀ i, sub_eq_zero] at hi
        rw [← hi]
        simp only [Matrix.mulVec, dotProduct, Int.cast_sum, Int.cast_mul]
        exact Finset.sum_congr rfl fun j _ => by rw [hratA i j]
    rw [decideModLattice_eq_true_iff hg_pos r cols bS]
    constructor
    · rintro ⟨w₀, y, hwy⟩
      -- Realize `g • y` as `A[pRows, ·] *ᵥ wExtra` via `hg_solve`
      let cSel : Fin r → Fin A.numCols := fun c =>
        have hclt : c.val < pCols.length := hp_len ▸ c.isLt
        ⟨pCols[c.val]'hclt, hp_col _ (List.getElem_mem hclt)⟩
      choose uFn huFn using hg_solve
      let wExtra : Fin A.numCols → ℤ := fun j =>
        ∑ k : Fin r, y k * ∑ c : Fin r, if cSel c = j then uFn k c else 0
      have hwExtra : ∀ a : Fin r,
          ∑ j : Fin A.numCols, wExtra j * A.entry (pRows.getD a.val 0) j.val =
            (g : ℤ) * y a := by
        intro a
        simp only [wExtra, Finset.sum_mul]
        rw [Finset.sum_comm]
        calc ∑ k : Fin r, ∑ x : Fin A.numCols,
              y k * (∑ c : Fin r, if cSel c = x then uFn k c else 0) *
                A.entry (pRows.getD a.val 0) x.val
            = ∑ k : Fin r, y k * (Pi.single k (g : ℤ) : Fin r → ℤ) a := by
              refine Finset.sum_congr rfl fun k _ => ?_
              rw [← congrFun (huFn k) a]
              simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Finset.mul_sum,
                Finset.sum_mul]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun c _ => ?_
              rw [Fintype.sum_eq_single (cSel c) (fun j hj => by simp [hj.symm])]
              have hgc : pCols.getD c.val 0 = (cSel c).val :=
                List.getD_eq_getElem pCols 0 (hp_len ▸ c.isLt)
              simp only [↓reduceIte, hgc]; ring
          _ = (g : ℤ) * y a := by
              simp only [Pi.single_apply, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
                ↓reduceIte, mul_comm]
      refine ⟨(fun j => w₀ ⟨j.val, by omega⟩) + wExtra, (hpiv_iff _).mpr fun a => ?_⟩
      simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, hwExtra a]
      have ha := hwy a
      dsimp only [bS] at ha
      rw [getD_map_range _ 0 a.isLt] at ha
      have hsum : ∑ j : Fin cols.length, w₀ j * (cols.getD j.val []).getD a.val 0 =
          ∑ j : Fin A.numCols, w₀ ⟨j.val, by omega⟩ *
            A.entry (pRows.getD a.val 0) j.val := by
        refine Finset.sum_bij (fun j _ => ⟨j.val, by omega⟩)
          (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => Fin.ext (Fin.mk.inj h))
          (fun j _ => ⟨⟨j.val, by omega⟩, Finset.mem_univ _, rfl⟩) fun j _ => ?_
        rw [hcols_ent ⟨j.val, by omega⟩ a]
      linarith
    · rintro ⟨w, hw⟩
      have hpw := (hpiv_iff w).mp hw
      refine ⟨fun j => w ⟨j.val, by omega⟩, 0, fun a => ?_⟩
      simp only [Pi.zero_apply, mul_zero, add_zero]
      dsimp only [bS]; rw [getD_map_range _ 0 a.isLt, ← hpw a]
      refine (Finset.sum_bij (fun j _ => ⟨j.val, by omega⟩)
        (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => Fin.ext (Fin.mk.inj h))
        (fun j _ => ⟨⟨j.val, by omega⟩, Finset.mem_univ _, rfl⟩) fun j _ => ?_).symm
      rw [hcols_ent ⟨j.val, by omega⟩ a]

/-! ### Polynomial-time computability of `decideIntLinear` -/

private theorem abs_det_le_pow {r : ℕ} (B : Matrix (Fin r) (Fin r) ℤ) (M : ℕ)
    (hB : ∀ a c : Fin r, (B a c).natAbs ≤ M) : B.det.natAbs ≤ (r * (M + 1)) ^ r := by
  have hsum : |B.det| ≤ ((r.factorial * M ^ r : ℕ) : ℤ) := by
    have hM : ∀ a c : Fin r, |B a c| ≤ (M : ℤ) := fun a c => by
      have hb : ((B a c).natAbs : ℤ) ≤ (M : ℤ) := Int.ofNat_le.mpr (hB a c)
      rwa [Int.natCast_natAbs] at hb
    simpa [Fintype.card_fin] using Matrix.det_le (abv := AbsoluteValue.abs) hM
  have hna : B.det.natAbs ≤ r.factorial * M ^ r :=
    Int.ofNat_le.mp (by rwa [Int.natCast_natAbs])
  calc B.det.natAbs ≤ r ^ r * (M + 1) ^ r := hna.trans
        (Nat.mul_le_mul (Nat.factorial_le_pow r) (Nat.pow_le_pow_left (Nat.le_succ M) r))
    _ = (r * (M + 1)) ^ r := (Nat.mul_pow r (M + 1) r).symm

private theorem intTable_encoding_bounds (A : IntTable) :
    let L := (IntTable.enc A).length
    A.numRows ≤ L ∧ A.numCols ≤ L ∧ ∀ i j : ℕ, (A.entry i j).natAbs ≤ 2 ^ L := by
  intro L
  have hL : (encPair encUnary (encPair encUnary (encList (encList encIntBin)))
      (A.numRows, A.numCols, A.rows)).length = L := by rw [← IntTable.enc_apply]
  have hp2 := (length_le_encPair_right encUnary _ (A.numRows, A.numCols, A.rows)).trans_eq hL
  have hr := (length_le_encPair_left encUnary _ (A.numRows, A.numCols, A.rows)).trans_eq hL
  have hc := (length_le_encPair_left encUnary _ (A.numCols, A.rows)).trans hp2
  have hm := (length_le_encPair_right encUnary _ (A.numCols, A.rows)).trans hp2
  refine ⟨by simpa [encUnary_apply] using hr, by simpa [encUnary_apply] using hc, fun i j => ?_⟩
  simp only [Cslib.RowTable.entry]
  by_cases hi : i < A.rows.length
  · rw [List.getD_eq_getElem _ _ hi]
    have hrl := (length_le_encList_of_mem _ (List.getElem_mem hi)).trans hm
    by_cases hj : j < A.rows[i].length
    · rw [List.getD_eq_getElem _ _ hj]
      have hzl := (length_le_encList_of_mem _ (List.getElem_mem hj)).trans hrl
      rw [length_encIntBin] at hzl
      exact (Nat.lt_size_self _).le.trans (Nat.pow_le_pow_right (by omega) (by omega))
    · rw [List.getD_eq_default _ _ (not_lt.mp hj)]; exact Nat.zero_le _
  · rw [List.getD_eq_default _ _ (not_lt.mp hi)]; simp

private theorem len_encNat_eq_size (d : ℕ) : (encNat d).length = d.size := Nat.size_eq_bits_len d

section PolyTimeCerts

attribute [local irreducible] encRat encIntBin encNat IntTable.enc RatTable.enc
  RationalElimResult.enc LinearSystemInput.enc LinearSolveResult.enc

private theorem intTable_entry_poly :
    ComputableInPolyTime (fun p : (IntTable × ℕ) × ℕ => p.1.1.entry p.1.2 p.2)
      (encPair (encPair IntTable.enc encUnary) encUnary) encIntBin := by
  let E := encPair (encPair IntTable.enc encUnary) encUnary
  have hrows : ComputableInPolyTime (fun p : (IntTable × ℕ) × ℕ => p.1.1.rows)
      E (encList (encList encIntBin)) := by fun_prop
  have hrow := listGetDWithInput hrows ((snd IntTable.enc encUnary).comp (fst _ encUnary)) []
  exact listGetDWithInput hrow (snd _ encUnary) 0

private theorem intToRat_poly : ComputableInPolyTime (fun z : ℤ => (z : ℚ)) encIntBin encRat := by
  have heq : (fun z : ℤ => (z : ℚ)) = fun z => Rat.divInt z 1 := by funext z; simp
  rw [heq]; fun_prop

private theorem toRatTable_poly : ComputableInPolyTime toRatTable IntTable.enc RatTable.enc := by
  unfold toRatTable Cslib.RowTable.tabulate
  have hrows : ComputableInPolyTime
      (fun A : IntTable => (List.range A.numRows).map fun i =>
        (List.range A.numCols).map fun j => (A.entry i j : ℚ))
      IntTable.enc (encList (encList encRat)) :=
    mapWithInput (unary_range' (by fun_prop))
      (mapWithInput (unary_range' (by fun_prop)) (intToRat_poly.comp intTable_entry_poly))
  fun_prop

private theorem lcmNat_poly :
    ComputableInPolyTime (fun p : ℕ × ℕ => lcmNat p.1 p.2) (encPair encNat encNat) encNat :=
  binary_mul' (binary_div' (fst _ _) (binary_gcd' (fst _ _) (snd _ _))) (snd _ _)

private theorem computePivotModulus_poly :
    ComputableInPolyTime
      (fun A : IntTable =>
        let el := rationalElim (toRatTable A)
        computePivotModulus A el.pivotRows el.pivotCols)
      IntTable.enc encNat := by
  have hel := rationalElim_computableInPolyTime.comp toRatTable_poly
  have hpR := (by fun_prop : ComputableInPolyTime RationalElimResult.pivotRows _ _).comp hel
  have hpC := (by fun_prop : ComputableInPolyTime RationalElimResult.pivotCols _ _).comp hel
  have hr := (length_list encUnary).comp hpR
  have hsubB : ComputableInPolyTime
      (fun A : IntTable =>
        pivotSubRatTable A (rationalElim (toRatTable A)).pivotRows
          (rationalElim (toRatTable A)).pivotCols)
      IntTable.enc RatTable.enc := by
    unfold pivotSubRatTable Cslib.RowTable.tabulate
    have hrows : ComputableInPolyTime
        (fun A : IntTable =>
          let el := rationalElim (toRatTable A)
          (List.range el.pivotRows.length).map fun a =>
            (List.range el.pivotRows.length).map fun c =>
              (A.entry (el.pivotRows.getD a 0) (el.pivotCols.getD c 0) : ℚ))
        IntTable.enc (encList (encList encRat)) := by
      refine mapWithInput (unary_range' hr) (mapWithInput (unary_range' (hr.comp (fst _ _))) ?_)
      have hA := (fst IntTable.enc encUnary).comp (fst _ encUnary)
      have hri := listGetDWithInput (hpR.comp hA) ((snd _ _).comp (fst _ _)) 0
      have hci := listGetDWithInput (hpC.comp hA) (snd _ _) 0
      exact intToRat_poly.comp (intTable_entry_poly.comp ((hA.prod hri).prod hci))
    have hmk : ComputableInPolyTime
        (fun p : (ℕ × ℕ) × List (List ℚ) => Cslib.RowTable.mk p.1.1 p.1.2 p.2)
        (encPair (encPair encUnary encUnary) (encList (encList encRat))) RatTable.enc := by
      fun_prop
    exact hmk.comp ((hr.prod hr).prod hrows)
  have hentries : ComputableInPolyTime
      (fun A : IntTable =>
        pivotInvEntries A (rationalElim (toRatTable A)).pivotRows
          (rationalElim (toRatTable A)).pivotCols)
      IntTable.enc (encList encRat) := by
    refine (flatten encRat).comp (mapWithInput (unary_range' hr) ?_)
    have hunit : ComputableInPolyTime
        (fun p : IntTable × ℕ => unitRatVec (rationalElim (toRatTable p.1)).pivotRows.length p.2)
        (encPair IntTable.enc encUnary) (encList encRat) := by
      refine mapWithInput (unary_range' (hr.comp (fst _ _))) ?_
      let E1 := encPair (encPair IntTable.enc encUnary) encUnary
      have ha := snd (encPair IntTable.enc encUnary) encUnary
      have hk := (snd IntTable.enc encUnary).comp (fst (encPair IntTable.enc encUnary) encUnary)
      have heq := bool_and.comp ((unary_le' ha hk).prod (unary_le' hk ha))
      have hres : ComputableInPolyTime _ E1 encRat :=
        ComputableInPolyTime.ite' heq (const (1 : ℚ)) (const (0 : ℚ))
      convert hres using 1; funext p; dsimp only [Function.comp_apply]
      by_cases h : p.2 = p.1.2
      · simp [h]
      · have hf : (decide (p.2 ≤ p.1.2) && decide (p.1.2 ≤ p.2)) = false := by
          rw [Bool.and_eq_false_iff, decide_eq_false_iff_not, decide_eq_false_iff_not]; omega
        simp [h, hf]
    have hs := hsubB.comp (fst IntTable.enc encUnary)
    have hsys : ComputableInPolyTime
        (fun p : IntTable × ℕ => LinearSystemInput.mk
          (pivotSubRatTable p.1 (rationalElim (toRatTable p.1)).pivotRows
            (rationalElim (toRatTable p.1)).pivotCols)
          (unitRatVec (rationalElim (toRatTable p.1)).pivotRows.length p.2))
        (encPair IntTable.enc encUnary) LinearSystemInput.enc := by fun_prop
    have hsol := (by fun_prop : ComputableInPolyTime LinearSolveResult.solution _ _).comp
      (ratSolve_computableInPolyTime.comp hsys)
    exact optionGetDWithInput hsol (const ([] : List ℚ))
  have hstep : ComputableInPolyTime (fun p : (Bool × ℕ) × ℚ => lcmNat p.1.2 p.2.den)
      (encPair (encPair encBool encNat) encRat) encNat :=
    lcmNat_poly.comp (((snd _ _).comp (fst _ _)).prod (rat_den.comp (snd _ _)))
  let sizeFn (A : IntTable) : ℕ :=
    let L := (IntTable.enc A).length
    L * (L + L + 4) + 4
  have hsize : PolyBounded (fun A => (IntTable.enc A).length) sizeFn := by
    dsimp only [sizeFn]; growth_poly
  exact (foldlWith_spec
    (encIn := IntTable.enc) (encP := encBool) (encA := encRat) (encB := encNat)
    (par := fun _ => false)
    (list := fun A => pivotInvEntries A (rationalElim (toRatTable A)).pivotRows
      (rationalElim (toRatTable A)).pivotCols)
    (init := fun _ => 1) (step := fun _ d q => lcmNat d q.den)
    (const false) hentries (const (1 : ℕ)) hstep
    (fun A _ d =>
      let el := rationalElim (toRatTable A)
      let B : Matrix (Fin el.pivotRows.length) (Fin el.pivotRows.length) ℤ :=
        Matrix.of fun a c => A.entry (el.pivotRows.getD a.val 0) (el.pivotCols.getD c.val 0)
      0 < d ∧ d ∣ B.det.natAbs)
    (fun _ => ⟨Nat.one_pos, one_dvd _⟩)
    (fun A _ d q hpre ⟨_, hdd⟩ => by
      obtain ⟨_, _, _, _, hBdet⟩ := pivot_submatrix_det_ne_zero A
      have hqm := hpre.subset (List.mem_append_right _ (List.mem_singleton_self q))
      simp only [pivotInvEntries, List.mem_flatten, List.mem_map, List.mem_range] at hqm
      rcases hqm with ⟨_, ⟨k, hk, rfl⟩, hqc⟩
      have hqd := (submatrix_inv_col_spec A _ _ hBdet ⟨k, hk⟩).2.2 q hqc
      rw [lcmNat_eq_lcm]
      have hd' := Nat.lcm_dvd hdd hqd
      exact ⟨Nat.pos_of_dvd_of_pos hd' (Int.natAbs_pos.mpr hBdet), hd'⟩)
    hsize
    (fun A _ d _ ⟨_, hdd⟩ => by
      obtain ⟨_, _, _, _, hBdet⟩ := pivot_submatrix_det_ne_zero A
      obtain ⟨hAr, _, hAent⟩ := intTable_encoding_bounds A
      set L := (IntTable.enc A).length
      set el := rationalElim (toRatTable A)
      set r := el.pivotRows.length
      have hr_le : r ≤ L := by
        have hsp := rationalElim_spec (toRatTable A)
        have hrk : r = (toRatTable A).toMatrix.rank := hsp.2.2.2.2.2.1.trans hsp.2.2.2.2.1
        exact (hrk ▸ Matrix.rank_le_height _).trans hAr
      have hd_le : d ≤ (r * (2 ^ L + 1)) ^ r :=
        (Nat.le_of_dvd (Int.natAbs_pos.mpr hBdet) hdd).trans
          (abs_det_le_pow _ (2 ^ L) fun _ _ => hAent _ _)
      have hpow_le : (r * (2 ^ L + 1)) ^ r ≤ 2 ^ (L * (L + L + 4)) := by
        have h1 : r ≤ 2 ^ L := hr_le.trans Nat.lt_two_pow_self.le
        have h2 : 2 ^ L + 1 ≤ 2 ^ (L + 1) := by
          rw [Nat.pow_succ]; have := @Nat.one_le_two_pow L; omega
        have h3 : r * (2 ^ L + 1) ≤ 2 ^ (L + L + 4) :=
          (Nat.mul_le_mul h1 h2).trans ((Nat.pow_add 2 L (L + 1)).symm ▸
            Nat.pow_le_pow_right (by omega) (by omega))
        calc (r * (2 ^ L + 1)) ^ r ≤ (2 ^ (L + L + 4)) ^ L :=
              (Nat.pow_le_pow_left h3 r).trans (Nat.pow_le_pow_right Nat.one_le_two_pow hr_le)
          _ = 2 ^ (L * (L + L + 4)) := by rw [← Nat.pow_mul, Nat.mul_comm]
      have hsz : d.size ≤ L * (L + L + 4) + 1 :=
        (Nat.size_le_size (hd_le.trans hpow_le)).trans (by rw [Nat.size_pow])
      rw [len_encNat_eq_size]; dsimp only [sizeFn, L] at hsz ⊢; omega)).1

/-- `decideIntLinear` is computable in polynomial time on multi-tape Turing machines. -/
@[fun_prop] theorem computableInPolyTime_decideIntLinear :
    ComputableInPolyTime decideIntLinear encIntLinearEq encBool := by
  have hpair : ComputableInPolyTime (fun s : IntLinearEq => (s.matrix, s.rhs))
      encIntLinearEq (encPair IntTable.enc (encList encIntBin)) :=
    of_enc_eq id' fun _ => rfl
  have hA : ComputableInPolyTime IntLinearEq.matrix encIntLinearEq IntTable.enc :=
    (fst _ _).comp hpair
  have hrhs : ComputableInPolyTime IntLinearEq.rhs encIntLinearEq (encList encIntBin) :=
    (snd _ _).comp hpair
  have hratA := toRatTable_poly.comp hA
  have hratB : ComputableInPolyTime
      (fun s : IntLinearEq => (List.range s.matrix.numRows).map fun i => (s.rhs.getD i 0 : ℚ))
      encIntLinearEq (encList encRat) :=
    mapWithInput (unary_range' (by fun_prop))
      (intToRat_poly.comp (listGetDWithInput (hrhs.comp (fst _ _)) (snd _ _) 0))
  have hratSys : ComputableInPolyTime
      (fun s : IntLinearEq => LinearSystemInput.mk (toRatTable s.matrix)
        ((List.range s.matrix.numRows).map fun i => (s.rhs.getD i 0 : ℚ)))
      encIntLinearEq LinearSystemInput.enc := by fun_prop
  have hsol : ComputableInPolyTime
      (fun s : IntLinearEq => (ratSolve ⟨toRatTable s.matrix,
        (List.range s.matrix.numRows).map fun i => (s.rhs.getD i 0 : ℚ)⟩).solution.isSome)
      encIntLinearEq encBool := by
    have hs := (by fun_prop : ComputableInPolyTime LinearSolveResult.solution _ _).comp
      (ratSolve_computableInPolyTime.comp hratSys)
    fun_prop
  have hpR := (by fun_prop : ComputableInPolyTime RationalElimResult.pivotRows _ _).comp
    (rationalElim_computableInPolyTime.comp hratA)
  have hr := (length_list encUnary).comp hpR
  have hg := computePivotModulus_poly.comp hA
  have hcols : ComputableInPolyTime
      (fun s : IntLinearEq =>
        pivotColsOf s.matrix (rationalElim (toRatTable s.matrix)).pivotRows)
      encIntLinearEq (encList (encList encIntBin)) := by
    refine mapWithInput (unary_range' (by fun_prop))
      (mapWithInput (unary_range' (hr.comp (fst _ _))) ?_)
    have hs := (fst encIntLinearEq encUnary).comp (fst _ encUnary)
    have hAm := hA.comp hs
    have hj := (snd encIntLinearEq encUnary).comp (fst _ encUnary)
    have hri := listGetDWithInput (hpR.comp hs) (snd _ _) 0
    exact intTable_entry_poly.comp ((hAm.prod hri).prod hj)
  have hbS : ComputableInPolyTime
      (fun s : IntLinearEq =>
        let pRows := (rationalElim (toRatTable s.matrix)).pivotRows
        (List.range pRows.length).map fun a => s.rhs.getD (pRows.getD a 0) 0)
      encIntLinearEq (encList encIntBin) :=
    mapWithInput (unary_range' hr)
      (listGetDWithInput (hrhs.comp (fst _ _))
        (listGetDWithInput (hpR.comp (fst _ _)) (snd _ _) 0) 0)
  exact ComputableInPolyTime.ite' hsol
    (computableInPolyTime_decideModLattice.comp (((hg.prod hr).prod hcols).prod hbS))
    (const false)

end PolyTimeCerts

/-- Deciding feasibility of integer linear equation systems $A w = b$ belongs to `P`. -/
theorem intLinearFeasibility_mem_P : intLinearFeasibility ∈ P encIntLinearEq :=
  mem_P.mpr ⟨decideIntLinear, computableInPolyTime_decideIntLinear, fun s =>
    (decideIntLinear_eq_true_iff s).symm⟩

end PCSP

end Computability

end PaperLib
