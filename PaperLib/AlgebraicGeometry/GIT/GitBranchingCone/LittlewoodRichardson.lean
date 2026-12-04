/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import TauCeti.Combinatorics.Young.Interlacing
public import TauCeti.Combinatorics.Young.LittlewoodRichardson.Basic
public import TauCeti.Combinatorics.Young.OfRowLens

/-!
# Littlewood–Richardson Semigroups, Pieri & Rank-Two Horn Rules, and Stretched Tableaux

Rowwise cancellative commutative monoid structure on `YoungDiagram` (scoped under
`PaperLib.YoungDiagram`; enable with `open scoped PaperLib.YoungDiagram`), constructive row-count
addition and stretching monotonicity of `TauCeti.LRTableau`, Brion–Knop / Zelevinsky
Littlewood–Richardson additive submonoids, unconditional Pieri horizontal-strip formulas, exact
`GL_2` Horn characterization and saturation, and the stretched staircase `(3, 2, 1) / (2, 1)`
multiplicity equivalence of degree `1`.

All results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main definitions

- `PaperLib.YoungDiagram.instDecidableLEYoungDiagram`,
  `PaperLib.YoungDiagram.instDecidableInterlacedByHorn`, `PaperLib.YoungDiagram.instZero`,
  `PaperLib.YoungDiagram.instAdd`, `PaperLib.YoungDiagram.instSMulNat`,
  `PaperLib.YoungDiagram.instAddCancelCommMonoid`: scoped decidability and rowwise cancellative
  commutative additive monoid structure on `YoungDiagram`.
- `PaperLib.AlgebraicGeometry.GIT.LRTableau.ofRowCountMatrix`,
  `PaperLib.AlgebraicGeometry.GIT.LRTableau.add`,
  `PaperLib.AlgebraicGeometry.GIT.LRTableau.nsmul`: constructive row-count synthesis, addition,
  and stretching of `TauCeti.LRTableau`.
- `PaperLib.YoungDiagram.lrAddSubmonoid`, `PaperLib.YoungDiagram.lrBoundedAddSubmonoid`:
  Brion–Knop / Zelevinsky Littlewood–Richardson additive submonoids.
- `PaperLib.YoungDiagram.hook21`, `PaperLib.YoungDiagram.staircase321`,
  `PaperLib.AlgebraicGeometry.GIT.lrTableauStaircaseEquivFin`: hook `(2, 1)`, staircase
  `(3, 2, 1)`, and the bijection identifying stretched `(3, 2, 1) / (2, 1)` tableaux with
  `Fin (n + 1)`.

## Main results

- `PaperLib.AlgebraicGeometry.GIT.natCard_lrTableau_le_add_right`,
  `PaperLib.AlgebraicGeometry.GIT.natCard_lrTableau_le_add_left`,
  `PaperLib.AlgebraicGeometry.GIT.natCard_lrTableau_add_ne_zero`,
  `PaperLib.AlgebraicGeometry.GIT.natCard_lrTableau_le_nsmul`: Fulton–King–Tollu–Toumazet
  monotonicity, Littlewood–Richardson semigroup closure, and stretching monotonicity.
- `PaperLib.AlgebraicGeometry.GIT.subsingleton_lrTableau_of_colLen_le_one`,
  `PaperLib.AlgebraicGeometry.GIT.natCard_lrTableau_of_colLen_le_one`,
  `PaperLib.AlgebraicGeometry.GIT.natCard_lrTableau_nsmul_of_colLen_le_one`: Pieri uniqueness,
  horizontal-strip formula, and stretching invariance.
- `PaperLib.AlgebraicGeometry.GIT.subsingleton_lrTableau_of_colLen_le_two`,
  `PaperLib.AlgebraicGeometry.GIT.natCard_lrTableau_of_colLen_le_two`,
  `PaperLib.AlgebraicGeometry.GIT.natCard_lrTableau_nsmul_ne_zero_iff_of_colLen_le_two`: rank-`2`
  uniqueness, exact Horn multiplicity formula, and unconditional rank-`2` saturation.
- `PaperLib.AlgebraicGeometry.GIT.natCard_lrTableau_nsmul_staircase`,
  `PaperLib.AlgebraicGeometry.GIT.nontrivial_lrTableau_hook21_staircase321`,
  `PaperLib.AlgebraicGeometry.GIT.hook21_staircase321_mem_lrBoundedAddSubmonoid`,
  `PaperLib.AlgebraicGeometry.GIT.hook21_hook21_hook21_notMem_lrBoundedAddSubmonoid`,
  `PaperLib.YoungDiagram.exists_mem_and_notMem_lrAddSubmonoid`: stretched staircase polynomial
  `n + 1` and non-vacuity / non-tautology witnesses.

## References

- W. Fulton, *Young Tableaux*, London Math. Soc. Stud. Texts **35**, Cambridge Univ. Press,
  1997, `doi:10.1017/cbo9780511626241`.
- A. Knutson and T. Tao, *The honeycomb model of $\mathrm{GL}_n(\mathbb{C})$ tensor products I:
  Proof of the saturation conjecture*, J. Amer. Math. Soc. **12** (1999), no. 4, 1055--1090,
  `doi:10.1090/s0894-0347-99-00299-4`.
- A. Zelevinsky, *Littlewood-Richardson semigroups*, New Perspectives in Algebraic Combinatorics,
  Math. Sci. Res. Inst. Publ. **38**, Cambridge Univ. Press, 1999, 337--346,
  `doi:10.1017/9781009701587.010`.
- H. Derksen and J. Weyman, *Semi-invariants of quivers and saturation for Littlewood-Richardson
  coefficients*, J. Amer. Math. Soc. **13** (2000), no. 3, 467--479,
  `doi:10.1090/s0894-0347-00-00331-3`.
- A. Knutson, *The symplectic and algebraic geometry of Horn's problem*, Linear Algebra Appl.
  **319** (2000), 61--81, `doi:10.1016/s0024-3795(00)00220-2`.
- P. Belkale and S. Kumar, *Eigencone, saturation and Horn problems for symplectic and odd
  orthogonal groups*, J. Algebraic Geom. **19** (2010), 199--242,
  `doi:10.1090/s1056-3911-09-00517-7` (published online 2009).

## Tags

Young diagram, Littlewood–Richardson tableau, Pieri rule, Horn inequalities, saturation
-/

public section

namespace PaperLib

namespace YoungDiagram

open _root_.YoungDiagram

/-- Constructive decidability of containment `μ ≤ ν` on `YoungDiagram`. -/
scoped instance instDecidableLEYoungDiagram : DecidableLE YoungDiagram := fun μ ν ↦
  decidable_of_iff (μ.cells ⊆ ν.cells) cells_subset_iff

/-- Constructive decidability of `YoungDiagram.InterlacedBy` by checking rows below
`max (μ.colLen 0) (ν.colLen 0)`. -/
scoped instance instDecidableInterlacedByHorn (μ ν : YoungDiagram) :
    Decidable (μ.InterlacedBy ν) :=
  decidable_of_iff (∀ i < max (μ.colLen 0) (ν.colLen 0),
      μ.rowLen (i + 1) ≤ ν.rowLen i ∧ ν.rowLen i ≤ μ.rowLen i) <| by
    rw [interlacedBy_iff]; refine ⟨fun h i ↦ ?_, fun h i _ ↦ h i⟩
    by_cases hi : i < max (μ.colLen 0) (ν.colLen 0)
    · exact h i hi
    · rw [not_lt, max_le_iff] at hi
      rw [rowLen_eq_zero_of_colLen_le (hi.1.trans (Nat.le_succ i)),
        rowLen_eq_zero_of_colLen_le hi.2, rowLen_eq_zero_of_colLen_le hi.1]
      exact ⟨le_rfl, le_rfl⟩

/-! ### Rowwise Cancellative Commutative Monoid on `YoungDiagram` -/

/-- The empty Young diagram as the additive zero of `YoungDiagram`. -/
scoped instance instZero : Zero YoungDiagram := ⟨⊥⟩

/-- The additive zero of `YoungDiagram` is the empty diagram `⊥`. -/
@[simp] theorem zero_eq_bot : (0 : YoungDiagram) = ⊥ := rfl

/-- Every row of the zero Young diagram has length `0`. -/
@[grind =] theorem rowLen_zero (i : ℕ) : (0 : YoungDiagram).rowLen i = 0 := rowLen_bot i

/-- Rowwise addition of Young diagrams via `YoungDiagram.ofRowLensFin`. -/
scoped instance instAdd : Add YoungDiagram where
  add μ ν :=
    ofRowLensFin (n := max (μ.colLen 0) (ν.colLen 0)) (fun i ↦ μ.rowLen i + ν.rowLen i)
      (Antitone.add (fun _ _ h ↦ μ.rowLen_anti _ _ h) (fun _ _ h ↦ ν.rowLen_anti _ _ h))

private theorem add_def (μ ν : YoungDiagram) :
    μ + ν = ofRowLensFin (n := max (μ.colLen 0) (ν.colLen 0))
      (fun i ↦ μ.rowLen i + ν.rowLen i)
      (Antitone.add (fun _ _ h ↦ μ.rowLen_anti _ _ h)
        (fun _ _ h ↦ ν.rowLen_anti _ _ h)) := rfl

/-- Rowwise natural-number scalar multiplication on `YoungDiagram`. Enable with
`open scoped PaperLib.YoungDiagram`. -/
@[instance_reducible]
scoped instance instSMulNat : SMul ℕ YoungDiagram where
  smul n μ := ofRowLensFin (n := μ.colLen 0) (fun i ↦ n * μ.rowLen i)
    ((@antitone_const (Fin (μ.colLen 0)) ℕ _ _ n).mul' (fun _ _ h ↦ μ.rowLen_anti _ _ h))

private theorem nsmul_def (n : ℕ) (μ : YoungDiagram) :
    n • μ = ofRowLensFin (n := μ.colLen 0) (fun i ↦ n * μ.rowLen i)
      ((@antitone_const (Fin (μ.colLen 0)) ℕ _ _ n).mul'
        (fun _ _ h ↦ μ.rowLen_anti _ _ h)) := rfl

/-- The `i`-th row length of `μ + ν` is `μ.rowLen i + ν.rowLen i`. -/
@[simp, grind =] theorem rowLen_add (μ ν : YoungDiagram) (i : ℕ) :
    (μ + ν).rowLen i = μ.rowLen i + ν.rowLen i := by
  rw [add_def]; by_cases hi : i < max (μ.colLen 0) (ν.colLen 0)
  · exact rowLen_ofRowLensFin _ _ ⟨i, hi⟩
  · rw [not_lt, max_le_iff] at hi
    rw [rowLen_ofRowLensFin_eq_zero_of_le _ _ (max_le hi.1 hi.2),
      rowLen_eq_zero_of_colLen_le hi.1, rowLen_eq_zero_of_colLen_le hi.2]

/-- The `i`-th row length of `n • μ` is `n * μ.rowLen i`. -/
@[simp, grind =] theorem rowLen_nsmul (n : ℕ) (μ : YoungDiagram) (i : ℕ) :
    (n • μ).rowLen i = n * μ.rowLen i := by
  rw [nsmul_def]; by_cases hi : i < μ.colLen 0
  · exact rowLen_ofRowLensFin _ _ ⟨i, hi⟩
  · rw [not_lt] at hi
    rw [rowLen_ofRowLensFin_eq_zero_of_le _ _ hi, rowLen_eq_zero_of_colLen_le hi, mul_zero]

/-- Young diagrams form a cancellative commutative additive monoid under rowwise addition. -/
scoped instance instAddCancelCommMonoid : AddCancelCommMonoid YoungDiagram :=
  rowLen_injective.addCancelCommMonoid _ (funext rowLen_zero)
    (fun μ ν ↦ funext (rowLen_add μ ν))
    (fun μ n ↦ funext fun i ↦ by rw [rowLen_nsmul, Pi.smul_apply, smul_eq_mul])

/-- The number of cells of `μ + ν` is `μ.card + ν.card`. -/
@[simp] theorem card_add (μ ν : YoungDiagram) : (μ + ν).card = μ.card + ν.card := by
  rw [add_def, card_ofRowLensFin, Finset.sum_add_distrib,
    Fin.sum_univ_eq_sum_range (fun i ↦ μ.rowLen i),
    Fin.sum_univ_eq_sum_range (fun i ↦ ν.rowLen i),
    ← card_eq_sum_range_rowLen μ (le_max_left _ _),
    ← card_eq_sum_range_rowLen ν (le_max_right _ _)]

/-- The number of cells of `n • μ` is `n * μ.card`. -/
@[simp] theorem card_nsmul (n : ℕ) (μ : YoungDiagram) : (n • μ).card = n * μ.card := by
  rw [nsmul_def, card_ofRowLensFin, ← Finset.mul_sum,
    Fin.sum_univ_eq_sum_range (fun i ↦ μ.rowLen i), ← card_eq_sum_range_rowLen μ le_rfl]

/-- The number of rows of `μ + ν` is at most `max (μ.colLen 0) (ν.colLen 0)`. -/
theorem colLen_zero_add_le (μ ν : YoungDiagram) :
    (μ + ν).colLen 0 ≤ max (μ.colLen 0) (ν.colLen 0) := colLen_zero_ofRowLensFin_le _ _

/-- The number of rows of `μ + ν` equals `max (μ.colLen 0) (ν.colLen 0)`. -/
@[simp] theorem colLen_zero_add_eq (μ ν : YoungDiagram) :
    (μ + ν).colLen 0 = max (μ.colLen 0) (ν.colLen 0) :=
  le_antisymm (colLen_zero_add_le μ ν) <| max_le
    (colLen_le_of_le (le_of_forall_rowLen_le fun i ↦ by rw [rowLen_add]; omega) 0)
    (colLen_le_of_le (le_of_forall_rowLen_le fun i ↦ by rw [rowLen_add]; omega) 0)

/-- The number of rows of `n • μ` is at most `μ.colLen 0`. -/
theorem colLen_zero_nsmul_le (n : ℕ) (μ : YoungDiagram) : (n • μ).colLen 0 ≤ μ.colLen 0 :=
  colLen_zero_ofRowLensFin_le _ _

/-- For `1 ≤ n`, scaling a Young diagram by `n` preserves the number of rows `colLen 0`. -/
theorem colLen_zero_nsmul_eq {n : ℕ} (hn : 1 ≤ n) (μ : YoungDiagram) :
    (n • μ).colLen 0 = μ.colLen 0 := by
  refine le_antisymm (colLen_zero_nsmul_le n μ) ?_
  rcases Nat.eq_zero_or_pos (μ.colLen 0) with h0 | hpos
  · omega
  · have hrow : 0 < μ.rowLen (μ.colLen 0 - 1) :=
      mem_iff_lt_rowLen.mp (mem_iff_lt_colLen.mpr (Nat.sub_one_lt_of_lt hpos))
    have hlt := lt_colLen_zero_of_mem (μ := n • μ) (i := μ.colLen 0 - 1) (j := 0)
      (by rw [mem_iff_lt_rowLen, rowLen_nsmul]; exact Nat.mul_pos hn hrow)
    omega

end YoungDiagram

namespace AlgebraicGeometry.GIT

open Finset
open TauCeti (LRTableau SkewSemistandardYoungTableau)
open TauCeti.SkewSemistandardYoungTableau
open scoped PaperLib.YoungDiagram

/-! ### Constructive Littlewood–Richardson Tableau Addition, Monotonicity & Semigroups -/

/-- Sum over `range y` of a sequence vanishing at `r ≥ q` reduces to `range (min y q)`. -/
theorem sum_range_eq_min {f : ℕ → ℕ} {q : ℕ} (hf : ∀ r, q ≤ r → f r = 0) (y : ℕ) :
    ∑ r ∈ range y, f r = ∑ r ∈ range (min y q), f r := by
  rcases le_total y q with hyq | hqy
  · rw [min_eq_left hyq]
  · rw [min_eq_right hqy]; obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hqy
    rw [sum_range_add, sum_eq_zero (fun r _ ↦ hf (q + r) (Nat.le_add_right q r)), add_zero]

/-- Sum of pointwise differences `f i - g i` over `range n` when `g i ≤ f i`. -/
theorem sum_range_tsub_of_le (f g : ℕ → ℕ) (n : ℕ) (h : ∀ i < n, g i ≤ f i) :
    ∑ i ∈ range n, (f i - g i) = ∑ i ∈ range n, f i - ∑ i ∈ range n, g i := by
  induction n with
  | zero => simp
  | succ n ih =>
    have := sum_le_sum fun i hi ↦ h i (Nat.lt_succ_of_lt (mem_range.mp hi))
    have := h n (Nat.lt_succ_self n)
    rw [sum_range_succ, sum_range_succ, sum_range_succ, ih fun i hi ↦ h i (Nat.lt_succ_of_lt hi)]
    omega

namespace LRTableau

/-- Construct a `TauCeti.LRTableau` from a row-count matrix `m : ℕ → ℕ → ℕ` supported on
`i < N` and `k < K` via `TauCeti.SkewSemistandardYoungTableau.ofRowCount`. -/
def ofRowCountMatrix {α γ β : YoungDiagram} (hle : α ≤ γ) (N K : ℕ)
    (hγN : γ.colLen 0 ≤ N) (m : ℕ → ℕ → ℕ) (hzero : ∀ i l, K ≤ l → m i l = 0)
    (hsum : ∀ i, ∑ l ∈ range K, m i l = γ.rowLen i - α.rowLen i)
    (hcol : ∀ i x, α.rowLen (i + 1) + ∑ l ∈ range (x + 1), m (i + 1) l ≤
      α.rowLen i + ∑ l ∈ range x, m i l)
    (hcon : ∀ k, ∑ r ∈ range N, m r k = β.rowLen k)
    (hlat : ∀ k x, ∑ r ∈ range (x + 1), m r (k + 1) ≤ ∑ r ∈ range x, m r k) :
    LRTableau α γ β :=
  ⟨ofRowCount hle K m hsum hcol, by
    have hrc := rowCount_ofRowCount hle hsum hcol hzero
    refine ⟨funext fun k ↦ ?_,
      (ofRowCount hle K m hsum hcol).isLatticeWord_readingWord_iff.mpr fun k x ↦ ?_⟩
    · rw [← (ofRowCount hle K m hsum hcol).sum_range_rowCount_eq_content k hγN]
      simpa only [hrc] using hcon k
    · simpa only [hrc] using hlat k x⟩

/-- The row-count function of `ofRowCountMatrix` recovers the input matrix `m`. -/
@[simp] theorem rowCount_ofRowCountMatrix {α γ β : YoungDiagram} (hle : α ≤ γ) (N K : ℕ)
    (hγN : γ.colLen 0 ≤ N) (m : ℕ → ℕ → ℕ) (hzero hsum hcol hcon hlat) (i k : ℕ) :
    (ofRowCountMatrix (β := β) hle N K hγN m hzero hsum hcol hcon hlat).1.rowCount i k =
      m i k :=
  rowCount_ofRowCount hle hsum hcol hzero i k

variable {α₁ γ₁ β₁ α₂ γ₂ β₂ α γ β : YoungDiagram}

/-- Entries in row `i` at letter `k ≥ β.colLen 0` vanish in any `TauCeti.LRTableau α γ β`. -/
theorem rowCount_eq_zero_of_colLen_le_content (S : LRTableau α γ β) {i k : ℕ}
    (hk : β.colLen 0 ≤ k) : S.1.rowCount i k = 0 := by
  have hsum := S.1.sum_range_rowCount_eq_content k (le_max_left (γ.colLen 0) (i + 1))
  rw [congrFun S.2.1 k, _root_.YoungDiagram.rowLen_eq_zero_of_colLen_le hk] at hsum
  exact Finset.sum_eq_zero_iff.mp hsum i (Finset.mem_range.mpr (by omega))

/-- Entries in row `i` at letter `k > i` vanish in any `TauCeti.LRTableau α γ β`. -/
theorem rowCount_eq_zero_of_lt (S : LRTableau α γ β) {i k : ℕ} (hik : i < k) :
    S.1.rowCount i k = 0 := by
  rw [rowCount_def, card_eq_zero, filter_eq_empty_iff]
  rintro j _ rfl; exact (S.entry_le i j).not_gt hik

/-- Row sum of `S.1.rowCount i l` over `l < K` (`β.colLen 0 ≤ K`) equals `γ_i - α_i`. -/
theorem sum_rowCount_eq_sub (S : LRTableau α γ β) {K : ℕ} (hK : β.colLen 0 ≤ K) (i : ℕ) :
    ∑ l ∈ range K, S.1.rowCount i l = γ.rowLen i - α.rowLen i :=
  S.1.sum_range_rowCount_of_forall_lt fun _ hj hj' ↦
    (S.1.apply_lt_colLen_zero_of_content_le (fun k ↦ (congrFun S.2.1 k).le) hj hj').trans_le hK

/-- Row-count addition of Littlewood–Richardson tableaux. -/
def add (S₁ : LRTableau α₁ γ₁ β₁) (S₂ : LRTableau α₂ γ₂ β₂) :
    LRTableau (α₁ + α₂) (γ₁ + γ₂) (β₁ + β₂) :=
  ofRowCountMatrix
    (_root_.YoungDiagram.le_of_forall_rowLen_le fun i ↦ by
      rw [YoungDiagram.rowLen_add, YoungDiagram.rowLen_add]
      exact add_le_add (_root_.YoungDiagram.rowLen_le_of_le S₁.1.le i)
        (_root_.YoungDiagram.rowLen_le_of_le S₂.1.le i))
    (max (γ₁.colLen 0) (γ₂.colLen 0)) (max (β₁.colLen 0) (β₂.colLen 0))
    (YoungDiagram.colLen_zero_add_le γ₁ γ₂)
    (fun i k ↦ S₁.1.rowCount i k + S₂.1.rowCount i k)
    (fun _ _ hl ↦ by
      rw [max_le_iff] at hl
      rw [rowCount_eq_zero_of_colLen_le_content S₁ hl.1,
        rowCount_eq_zero_of_colLen_le_content S₂ hl.2])
    (fun i ↦ by
      have h₁ := sum_rowCount_eq_sub S₁ (le_max_left _ (β₂.colLen 0)) i
      have h₂ := sum_rowCount_eq_sub S₂ (le_max_right (β₁.colLen 0) _) i
      have := _root_.YoungDiagram.rowLen_le_of_le S₁.1.le i
      have := _root_.YoungDiagram.rowLen_le_of_le S₂.1.le i
      rw [sum_add_distrib, h₁, h₂, YoungDiagram.rowLen_add, YoungDiagram.rowLen_add]; omega)
    (fun i x ↦ by
      have := S₁.1.rowLen_add_sum_range_rowCount_succ_le i x
      have := S₂.1.rowLen_add_sum_range_rowCount_succ_le i x
      rw [sum_add_distrib, sum_add_distrib, YoungDiagram.rowLen_add, YoungDiagram.rowLen_add]
      omega)
    (fun k ↦ by
      rw [sum_add_distrib, S₁.1.sum_range_rowCount_eq_content k (le_max_left _ _),
        S₂.1.sum_range_rowCount_eq_content k (le_max_right _ _), congrFun S₁.2.1 k,
        congrFun S₂.2.1 k, YoungDiagram.rowLen_add])
    (fun k x ↦ by
      rw [sum_add_distrib, sum_add_distrib]
      exact add_le_add (S₁.1.isLatticeWord_readingWord_iff.mp S₁.2.2 k x)
        (S₂.1.isLatticeWord_readingWord_iff.mp S₂.2.2 k x))

/-- Row counts add componentwise under `LRTableau.add`. -/
@[simp, grind =] theorem rowCount_add (S₁ : LRTableau α₁ γ₁ β₁)
    (S₂ : LRTableau α₂ γ₂ β₂) (i k : ℕ) :
    (add S₁ S₂).1.rowCount i k = S₁.1.rowCount i k + S₂.1.rowCount i k :=
  rowCount_ofRowCountMatrix _ _ _ _ _ _ _ _ _ _ i k

/-- Adding a fixed Littlewood–Richardson tableau `S₁` on the left is injective. -/
theorem add_left_injective (S₁ : LRTableau α₁ γ₁ β₁) :
    Function.Injective
      (add S₁ : LRTableau α₂ γ₂ β₂ → LRTableau (α₁ + α₂) (γ₁ + γ₂) (β₁ + β₂)) :=
  fun _ _ h ↦ Subtype.ext <| eq_of_rowCount_eq fun i k ↦ by
    simpa only [rowCount_add, add_right_inj] using
      congrArg
        (fun T : LRTableau (α₁ + α₂) (γ₁ + γ₂) (β₁ + β₂) ↦ T.1.rowCount i k) h

/-- Adding a fixed Littlewood–Richardson tableau `S₂` on the right is injective. -/
theorem add_right_injective (S₂ : LRTableau α₂ γ₂ β₂) :
    Function.Injective (fun S₁ : LRTableau α₁ γ₁ β₁ ↦ add S₁ S₂) :=
  fun _ _ h ↦ Subtype.ext <| eq_of_rowCount_eq fun i k ↦ by
    simpa only [rowCount_add, add_left_inj] using
      congrArg
        (fun T : LRTableau (α₁ + α₂) (γ₁ + γ₂) (β₁ + β₂) ↦ T.1.rowCount i k) h

/-- Natural-number scalar multiplication of a Littlewood–Richardson tableau. -/
def nsmul (n : ℕ) (S : LRTableau α γ β) : LRTableau (n • α) (n • γ) (n • β) :=
  ofRowCountMatrix
    (_root_.YoungDiagram.le_of_forall_rowLen_le fun i ↦ by
      rw [YoungDiagram.rowLen_nsmul, YoungDiagram.rowLen_nsmul]
      exact Nat.mul_le_mul_left n (_root_.YoungDiagram.rowLen_le_of_le S.1.le i))
    (γ.colLen 0) (β.colLen 0) (YoungDiagram.colLen_zero_nsmul_le n γ)
    (fun i k ↦ n * S.1.rowCount i k)
    (fun _ _ hl ↦ by rw [rowCount_eq_zero_of_colLen_le_content S hl, mul_zero])
    (fun i ↦ by
      rw [← mul_sum, sum_rowCount_eq_sub S le_rfl i, YoungDiagram.rowLen_nsmul,
        YoungDiagram.rowLen_nsmul, Nat.mul_sub])
    (fun i x ↦ by
      have h := Nat.mul_le_mul_left n (S.1.rowLen_add_sum_range_rowCount_succ_le i x)
      rw [Nat.mul_add, Nat.mul_add, mul_sum, mul_sum] at h
      simpa only [YoungDiagram.rowLen_nsmul] using h)
    (fun k ↦ by
      rw [← mul_sum, S.1.sum_range_rowCount_eq_content k le_rfl, congrFun S.2.1 k,
        YoungDiagram.rowLen_nsmul])
    (fun k x ↦ by
      rw [← mul_sum, ← mul_sum]
      exact Nat.mul_le_mul_left n (S.1.isLatticeWord_readingWord_iff.mp S.2.2 k x))

/-- Row counts scale by `n` under `LRTableau.nsmul`. -/
@[simp, grind =] theorem rowCount_nsmul (n : ℕ) (S : LRTableau α γ β) (i k : ℕ) :
    (nsmul n S).1.rowCount i k = n * S.1.rowCount i k :=
  rowCount_ofRowCountMatrix _ _ _ _ _ _ _ _ _ _ i k

/-- For `1 ≤ n`, scaling Littlewood–Richardson tableaux by `n` is injective. -/
theorem nsmul_injective {n : ℕ} (hn : 1 ≤ n) :
    Function.Injective
      (nsmul n : LRTableau α γ β → LRTableau (n • α) (n • γ) (n • β)) :=
  fun _ _ h ↦ Subtype.ext <| eq_of_rowCount_eq fun i k ↦ by
    have hrc := congrArg (fun T : LRTableau (n • α) (n • γ) (n • β) ↦ T.1.rowCount i k) h
    simp only [rowCount_nsmul] at hrc; exact Nat.eq_of_mul_eq_mul_left (by omega) hrc

end LRTableau

variable {α₁ γ₁ β₁ α₂ γ₂ β₂ α γ β : YoungDiagram}

/-- **Fulton–King–Tollu–Toumazet Monotonicity (right)**: if `TauCeti.LRTableau α₁ γ₁ β₁` is
nonempty, adding a witness on the left injects `TauCeti.LRTableau α₂ γ₂ β₂` into
`TauCeti.LRTableau (α₁ + α₂) (γ₁ + γ₂) (β₁ + β₂)`. -/
theorem natCard_lrTableau_le_add_right (h : Nonempty (LRTableau α₁ γ₁ β₁)) :
    Nat.card (LRTableau α₂ γ₂ β₂) ≤
      Nat.card (LRTableau (α₁ + α₂) (γ₁ + γ₂) (β₁ + β₂)) :=
  let ⟨S₁⟩ := h
  Nat.card_le_card_of_injective (LRTableau.add S₁) (LRTableau.add_left_injective S₁)

/-- **Fulton–King–Tollu–Toumazet Monotonicity (left)**: if `TauCeti.LRTableau α₂ γ₂ β₂` is
nonempty, adding a witness on the right injects `TauCeti.LRTableau α₁ γ₁ β₁` into
`TauCeti.LRTableau (α₁ + α₂) (γ₁ + γ₂) (β₁ + β₂)`. -/
theorem natCard_lrTableau_le_add_left (h : Nonempty (LRTableau α₂ γ₂ β₂)) :
    Nat.card (LRTableau α₁ γ₁ β₁) ≤
      Nat.card (LRTableau (α₁ + α₂) (γ₁ + γ₂) (β₁ + β₂)) :=
  let ⟨S₂⟩ := h
  Nat.card_le_card_of_injective (fun S₁ ↦ LRTableau.add S₁ S₂) (LRTableau.add_right_injective S₂)

/-- **Littlewood–Richardson semigroup property**: if two triples have nonzero
Littlewood–Richardson multiplicity, so does their sum. -/
theorem natCard_lrTableau_add_ne_zero
    (h₁ : Nat.card (LRTableau α₁ γ₁ β₁) ≠ 0)
    (h₂ : Nat.card (LRTableau α₂ γ₂ β₂) ≠ 0) :
    Nat.card (LRTableau (α₁ + α₂) (γ₁ + γ₂) (β₁ + β₂)) ≠ 0 := by
  have hle := natCard_lrTableau_le_add_right (α₂ := α₂) (γ₂ := γ₂) (β₂ := β₂)
    (Nat.card_pos_iff.mp (Nat.pos_of_ne_zero h₁)).1
  omega

/-- **Stretching monotonicity**: for `1 ≤ N`, scaling `(α, γ, β)` by `N` never decreases the
Littlewood–Richardson coefficient. -/
theorem natCard_lrTableau_le_nsmul {N : ℕ} (hN : 1 ≤ N) :
    Nat.card (LRTableau α γ β) ≤ Nat.card (LRTableau (N • α) (N • γ) (N • β)) :=
  Nat.card_le_card_of_injective (LRTableau.nsmul N) (LRTableau.nsmul_injective hN)

end AlgebraicGeometry.GIT

namespace YoungDiagram

open _root_.YoungDiagram
open scoped PaperLib.YoungDiagram

/-- The **Brion–Knop / Zelevinsky Littlewood–Richardson additive submonoid** of triples
`(α, β, γ)` of Young diagrams with `Nat.card (TauCeti.LRTableau α γ β) ≠ 0`. -/
def lrAddSubmonoid : AddSubmonoid (YoungDiagram × YoungDiagram × YoungDiagram) where
  carrier := {t | Nat.card (TauCeti.LRTableau t.1 t.2.2 t.2.1) ≠ 0}
  zero_mem' := by
    change Nat.card (TauCeti.LRTableau ⊥ ⊥ ⊥) ≠ 0
    rw [TauCeti.natCard_lrTableau_bot_left, ite_eq_left rfl]; exact one_ne_zero
  add_mem' h₁ h₂ := AlgebraicGeometry.GIT.natCard_lrTableau_add_ne_zero h₁ h₂

/-- Underlying carrier set of `PaperLib.YoungDiagram.lrAddSubmonoid`. -/
theorem lrAddSubmonoid_def :
    (lrAddSubmonoid : Set (YoungDiagram × YoungDiagram × YoungDiagram)) =
      {t | Nat.card (TauCeti.LRTableau t.1 t.2.2 t.2.1) ≠ 0} := by
  unfold lrAddSubmonoid
  rfl

/-- Membership in `lrAddSubmonoid` is equivalent to nonvanishing Littlewood–Richardson
multiplicity. -/
@[simp, grind =] theorem mem_lrAddSubmonoid_iff {t : YoungDiagram × YoungDiagram × YoungDiagram} :
    t ∈ lrAddSubmonoid ↔ Nat.card (TauCeti.LRTableau t.1 t.2.2 t.2.1) ≠ 0 := Iff.rfl

/-- The **row-bounded Littlewood–Richardson additive submonoid** of triples `(α, β, γ)` with at
most `(e, f, g)` rows respectively and `Nat.card (TauCeti.LRTableau α γ β) ≠ 0`. -/
def lrBoundedAddSubmonoid (e f g : ℕ) :
    AddSubmonoid (YoungDiagram × YoungDiagram × YoungDiagram) where
  carrier := {t | t.1.colLen 0 ≤ e ∧ t.2.1.colLen 0 ≤ f ∧ t.2.2.colLen 0 ≤ g ∧
    Nat.card (TauCeti.LRTableau t.1 t.2.2 t.2.1) ≠ 0}
  zero_mem' := by
    refine ⟨by simp [zero_eq_bot], by simp [zero_eq_bot], by simp [zero_eq_bot], ?_⟩
    change Nat.card (TauCeti.LRTableau ⊥ ⊥ ⊥) ≠ 0
    rw [TauCeti.natCard_lrTableau_bot_left, ite_eq_left rfl]; exact one_ne_zero
  add_mem' h₁ h₂ := ⟨(colLen_zero_add_le _ _).trans (max_le h₁.1 h₂.1),
    (colLen_zero_add_le _ _).trans (max_le h₁.2.1 h₂.2.1),
    (colLen_zero_add_le _ _).trans (max_le h₁.2.2.1 h₂.2.2.1),
    AlgebraicGeometry.GIT.natCard_lrTableau_add_ne_zero h₁.2.2.2 h₂.2.2.2⟩

/-- Underlying carrier set of `PaperLib.YoungDiagram.lrBoundedAddSubmonoid e f g`. -/
theorem lrBoundedAddSubmonoid_def (e f g : ℕ) :
    (lrBoundedAddSubmonoid e f g : Set (YoungDiagram × YoungDiagram × YoungDiagram)) =
      {t | t.1.colLen 0 ≤ e ∧ t.2.1.colLen 0 ≤ f ∧ t.2.2.colLen 0 ≤ g ∧
        Nat.card (TauCeti.LRTableau t.1 t.2.2 t.2.1) ≠ 0} := by
  unfold lrBoundedAddSubmonoid
  rfl

/-- Membership in `lrBoundedAddSubmonoid e f g` means row counts bounded by `(e, f, g)` and
nonzero Littlewood–Richardson multiplicity. -/
@[grind =] theorem mem_lrBoundedAddSubmonoid_iff {e f g : ℕ}
    {t : YoungDiagram × YoungDiagram × YoungDiagram} :
    t ∈ lrBoundedAddSubmonoid e f g ↔ t.1.colLen 0 ≤ e ∧ t.2.1.colLen 0 ≤ f ∧
      t.2.2.colLen 0 ≤ g ∧ Nat.card (TauCeti.LRTableau t.1 t.2.2 t.2.1) ≠ 0 := Iff.rfl

/-! ### Hook `(2, 1)` and Staircase `(3, 2, 1)` Diagrams -/

/-- The hook Young diagram `(2, 1)` with two rows of lengths `2` and `1`. -/
def hook21 : YoungDiagram :=
  ofRowLensFin (n := 2) (fun i ↦ 2 - i.val)
    (fun _ _ h ↦ Nat.sub_le_sub_left (Fin.le_def.mp h) 2)

/-- Definitional equation for `hook21` via `YoungDiagram.ofRowLensFin`. -/
theorem hook21_def : hook21 = ofRowLensFin (n := 2) (fun i ↦ 2 - i.val)
    (fun _ _ h ↦ Nat.sub_le_sub_left (Fin.le_def.mp h) 2) := by
  unfold hook21
  rfl

/-- Row lengths of `hook21`: `2 - i` for `i < 2` and `0` otherwise. -/
@[simp, grind =] theorem rowLen_hook21 (i : ℕ) :
    hook21.rowLen i = if i < 2 then 2 - i else 0 := by
  rw [hook21_def]; split_ifs with hi
  · exact rowLen_ofRowLensFin _ _ ⟨i, hi⟩
  · exact rowLen_ofRowLensFin_eq_zero_of_le _ _ (not_lt.mp hi)

/-- The hook Young diagram `hook21` has `2` nonempty rows. -/
@[simp] theorem colLen_zero_hook21 : hook21.colLen 0 = 2 := by
  refine le_antisymm (colLen_zero_ofRowLensFin_le _ _) ?_
  have hlt := lt_colLen_zero_of_mem (μ := hook21) (i := 1) (j := 0)
    (by rw [mem_iff_lt_rowLen, rowLen_hook21]; decide)
  omega

/-- The hook Young diagram `hook21` has `3` cells. -/
@[simp] theorem card_hook21 : hook21.card = 3 := by
  rw [card_eq_sum_range_rowLen _ colLen_zero_hook21.le, Finset.sum_range_succ,
    Finset.sum_range_one, rowLen_hook21, rowLen_hook21]; decide

/-- The staircase Young diagram `(3, 2, 1)` with three rows of lengths `3`, `2`, and `1`. -/
def staircase321 : YoungDiagram :=
  ofRowLensFin (n := 3) (fun i ↦ 3 - i.val)
    (fun _ _ h ↦ Nat.sub_le_sub_left (Fin.le_def.mp h) 3)

/-- Definitional equation for `staircase321` via `YoungDiagram.ofRowLensFin`. -/
theorem staircase321_def : staircase321 = ofRowLensFin (n := 3) (fun i ↦ 3 - i.val)
    (fun _ _ h ↦ Nat.sub_le_sub_left (Fin.le_def.mp h) 3) := by
  unfold staircase321
  rfl

/-- Row lengths of `staircase321`: `3 - i` for `i < 3` and `0` otherwise. -/
@[simp, grind =] theorem rowLen_staircase321 (i : ℕ) :
    staircase321.rowLen i = if i < 3 then 3 - i else 0 := by
  rw [staircase321_def]; split_ifs with hi
  · exact rowLen_ofRowLensFin _ _ ⟨i, hi⟩
  · exact rowLen_ofRowLensFin_eq_zero_of_le _ _ (not_lt.mp hi)

/-- The staircase Young diagram `staircase321` has `3` nonempty rows. -/
@[simp] theorem colLen_zero_staircase321 : staircase321.colLen 0 = 3 := by
  refine le_antisymm (colLen_zero_ofRowLensFin_le _ _) ?_
  have hlt := lt_colLen_zero_of_mem (μ := staircase321) (i := 2) (j := 0)
    (by rw [mem_iff_lt_rowLen, rowLen_staircase321]; decide)
  omega

/-- The staircase Young diagram `staircase321` has `6` cells. -/
@[simp] theorem card_staircase321 : staircase321.card = 6 := by
  rw [card_eq_sum_range_rowLen _ colLen_zero_staircase321.le, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_one, rowLen_staircase321, rowLen_staircase321,
    rowLen_staircase321]; decide

end YoungDiagram

namespace AlgebraicGeometry.GIT

open Finset
open TauCeti (LRTableau SkewSemistandardYoungTableau)
open TauCeti.SkewSemistandardYoungTableau
open scoped PaperLib.YoungDiagram

/-! ### Unconditional Pieri, $\mathrm{GL}_2$ Horn Characterization & Stretched Staircase -/

section PieriAndGL2

variable {α γ β : YoungDiagram}

private theorem rowCount_of_colLen_le_one (hβ : β.colLen 0 ≤ 1)
    (S : LRTableau α γ β) (i k : ℕ) :
    S.1.rowCount i k = if k = 0 then γ.rowLen i - α.rowLen i else 0 := by
  split_ifs with hk
  · subst hk; simpa using LRTableau.sum_rowCount_eq_sub S hβ i
  · exact LRTableau.rowCount_eq_zero_of_colLen_le_content S (by omega)

/-- **Pieri uniqueness**: when `β` has at most one row (`β.colLen 0 ≤ 1`), there is at most one
Littlewood–Richardson tableau of shape `γ / α` and content `β`. -/
theorem subsingleton_lrTableau_of_colLen_le_one (hβ : β.colLen 0 ≤ 1) :
    Subsingleton (LRTableau α γ β) :=
  ⟨fun S₁ S₂ ↦ Subtype.ext <| eq_of_rowCount_eq fun i k ↦ by
    rw [rowCount_of_colLen_le_one hβ S₁, rowCount_of_colLen_le_one hβ S₂]⟩

/-- **Pieri Horizontal-Strip Formula**: when `β.colLen 0 ≤ 1`,
`Nat.card (TauCeti.LRTableau α γ β)` is `1` if `α ≤ γ`, `γ` is interlaced by `α`, and
`γ.card = α.card + β.card`, and `0` otherwise. -/
theorem natCard_lrTableau_of_colLen_le_one (hβ : β.colLen 0 ≤ 1) :
    Nat.card (LRTableau α γ β) =
      if α ≤ γ ∧ γ.InterlacedBy α ∧ γ.card = α.card + β.card then 1 else 0 := by
  have _ : Subsingleton (LRTableau α γ β) := subsingleton_lrTableau_of_colLen_le_one hβ
  split_ifs with h
  · obtain ⟨hle, hint, hcard⟩ := h
    have _ : Nonempty (LRTableau α γ β) :=
      ⟨LRTableau.ofRowCountMatrix hle (γ.colLen 0) 1 le_rfl
        (fun i k ↦ if k = 0 then γ.rowLen i - α.rowLen i else 0)
        (fun _ _ hl ↦ ite_eq_right (by omega)) (fun i ↦ by simp)
        (fun i x ↦ by
          rcases x with _ | x
          · rw [sum_range_one, sum_range_zero, add_zero, ite_eq_left rfl]
            have := hint.rowLen_succ_le i
            have := _root_.YoungDiagram.rowLen_le_of_le hle (i + 1); omega
          · rw [sum_range_succ', sum_eq_zero (fun _ _ ↦ by simp), zero_add, ite_eq_left rfl,
              sum_range_succ', sum_eq_zero (fun _ _ ↦ by simp), zero_add, ite_eq_left rfl]
            have := _root_.YoungDiagram.rowLen_le_of_le hle (i + 1)
            have := _root_.YoungDiagram.rowLen_le_of_le hle i
            have := γ.rowLen_anti i (i + 1) (Nat.le_succ i); omega)
        (fun k ↦ by
          rcases eq_or_ne k 0 with rfl | hk
          · simp only [↓reduceIte]
            rw [sum_range_tsub_of_le _ _ _ (fun i _ ↦ _root_.YoungDiagram.rowLen_le_of_le hle i),
              ← _root_.YoungDiagram.card_eq_sum_range_rowLen γ le_rfl,
              ← _root_.YoungDiagram.card_eq_sum_range_rowLen α
                (_root_.YoungDiagram.colLen_le_of_le hle 0),
              hcard, Nat.add_sub_cancel_left,
              ← _root_.YoungDiagram.card_eq_rowLen_of_colLen_le_one hβ]
          · rw [sum_eq_zero fun _ _ ↦ ite_eq_right hk,
              _root_.YoungDiagram.rowLen_eq_zero_of_colLen_le (hβ.trans (by omega))])
        (fun _ _ ↦ by simp)⟩
    exact Nat.card_unique
  · refine @Nat.card_of_isEmpty _ ⟨fun S ↦ h ⟨S.1.le, ?_, S.card_eq⟩⟩
    refine _root_.YoungDiagram.interlacedBy_iff.mpr fun i ↦
      ⟨?_, _root_.YoungDiagram.rowLen_le_of_le S.1.le i⟩
    have hcol := S.1.rowLen_add_sum_range_rowCount_succ_le i 0
    rw [sum_range_one, sum_range_zero, add_zero, rowCount_of_colLen_le_one hβ S (i + 1) 0,
      ite_eq_left rfl] at hcol
    have := _root_.YoungDiagram.rowLen_le_of_le S.1.le (i + 1); omega

/-- **Pieri stretching invariance**: when `β.colLen 0 ≤ 1` and `1 ≤ N`, stretching
`(α, γ, β)` by `N` preserves the Littlewood–Richardson coefficient. -/
theorem natCard_lrTableau_nsmul_of_colLen_le_one (hβ : β.colLen 0 ≤ 1)
    {N : ℕ} (hN : 1 ≤ N) :
    Nat.card (LRTableau (N • α) (N • γ) (N • β)) = Nat.card (LRTableau α γ β) := by
  rw [natCard_lrTableau_of_colLen_le_one ((YoungDiagram.colLen_zero_nsmul_le N β).trans hβ),
    natCard_lrTableau_of_colLen_le_one hβ]
  congr 1; refine propext ?_
  simp only [_root_.YoungDiagram.le_iff_forall_rowLen_le, _root_.YoungDiagram.interlacedBy_iff,
    YoungDiagram.rowLen_nsmul, YoungDiagram.card_nsmul, ← Nat.mul_add]
  exact ⟨fun ⟨hle, hint, hc⟩ ↦ ⟨fun i ↦ Nat.le_of_mul_le_mul_left (hle i) (by omega),
    fun i ↦ ⟨Nat.le_of_mul_le_mul_left (hint i).1 (by omega),
      Nat.le_of_mul_le_mul_left (hint i).2 (by omega)⟩,
    Nat.eq_of_mul_eq_mul_left (by omega) hc⟩,
    fun ⟨hle, hint, hc⟩ ↦ ⟨fun i ↦ Nat.mul_le_mul_left N (hle i),
      fun i ↦ ⟨Nat.mul_le_mul_left N (hint i).1, Nat.mul_le_mul_left N (hint i).2⟩,
      congrArg (N * ·) hc⟩⟩

private def gl2RowCount (α γ β : YoungDiagram) : ℕ → ℕ → ℕ
  | 0, 0 => γ.rowLen 0 - α.rowLen 0
  | 1, 0 => β.rowLen 0 - (γ.rowLen 0 - α.rowLen 0)
  | 1, 1 => (γ.card - α.card) - β.rowLen 0
  | _, _ => 0

private theorem rowCount_of_colLen_le_two (hα : α.colLen 0 ≤ 2) (hβ : β.colLen 0 ≤ 2)
    (hγ : γ.colLen 0 ≤ 2) (S : LRTableau α γ β) (i k : ℕ) :
    S.1.rowCount i k = gl2RowCount α γ β i k := by
  have hc := S.card_eq
  have hγc := _root_.YoungDiagram.card_eq_sum_range_rowLen γ hγ
  have hαc := _root_.YoungDiagram.card_eq_sum_range_rowLen α hα
  rw [sum_range_succ, sum_range_one] at hγc hαc
  have := _root_.YoungDiagram.rowLen_le_of_le S.1.le 0
  have := _root_.YoungDiagram.rowLen_le_of_le S.1.le 1
  have hr01 := LRTableau.rowCount_eq_zero_of_lt S Nat.zero_lt_one
  have hr0 : S.1.rowCount 0 0 + S.1.rowCount 0 1 = γ.rowLen 0 - α.rowLen 0 := by
    simpa [sum_range_succ, sum_range_one] using LRTableau.sum_rowCount_eq_sub S hβ 0
  have hr1 : S.1.rowCount 1 0 + S.1.rowCount 1 1 = γ.rowLen 1 - α.rowLen 1 := by
    simpa [sum_range_succ, sum_range_one] using LRTableau.sum_rowCount_eq_sub S hβ 1
  have hc0 : S.1.rowCount 0 0 + S.1.rowCount 1 0 = β.rowLen 0 := by
    simpa [sum_range_succ, sum_range_one, congrFun S.2.1 0] using
      S.1.sum_range_rowCount_eq_content 0 hγ
  match i, k with
  | 0, 0 => change S.1.rowCount 0 0 = γ.rowLen 0 - α.rowLen 0; omega
  | 0, 1 => exact hr01
  | 1, 0 => change S.1.rowCount 1 0 = β.rowLen 0 - (γ.rowLen 0 - α.rowLen 0); omega
  | 1, 1 => change S.1.rowCount 1 1 = (γ.card - α.card) - β.rowLen 0; omega
  | 0, _ + 2 | 1, _ + 2 =>
    exact LRTableau.rowCount_eq_zero_of_colLen_le_content S (hβ.trans (by omega))
  | _ + 2, k => exact S.1.rowCount_eq_zero_of_colLen_le (hγ.trans (by omega)) k

/-- **$\mathrm{GL}_2$ Horn uniqueness**: when `α`, `β`, `γ` have at most `2` rows, there is at
most one Littlewood–Richardson tableau of shape `γ / α` and content `β`. -/
theorem subsingleton_lrTableau_of_colLen_le_two (hα : α.colLen 0 ≤ 2) (hβ : β.colLen 0 ≤ 2)
    (hγ : γ.colLen 0 ≤ 2) : Subsingleton (LRTableau α γ β) :=
  ⟨fun S₁ S₂ ↦ Subtype.ext <| eq_of_rowCount_eq fun i k ↦ by
    rw [rowCount_of_colLen_le_two hα hβ hγ S₁, rowCount_of_colLen_le_two hα hβ hγ S₂]⟩

/-- **Exact $\mathrm{GL}_2$ Horn Multiplicity Theorem**: when `α`, `β`, `γ` have at most `2`
rows, `Nat.card (TauCeti.LRTableau α γ β)` is `1` if the trace identity and the three rank-`2`
Horn inequalities hold, and `0` otherwise. -/
theorem natCard_lrTableau_of_colLen_le_two (hα : α.colLen 0 ≤ 2) (hβ : β.colLen 0 ≤ 2)
    (hγ : γ.colLen 0 ≤ 2) :
    Nat.card (LRTableau α γ β) =
      if γ.rowLen 0 + γ.rowLen 1 = α.rowLen 0 + α.rowLen 1 + β.rowLen 0 + β.rowLen 1 ∧
          γ.rowLen 0 ≤ α.rowLen 0 + β.rowLen 0 ∧
          α.rowLen 0 + β.rowLen 1 ≤ γ.rowLen 0 ∧
          α.rowLen 1 + β.rowLen 0 ≤ γ.rowLen 0 then 1 else 0 := by
  have _ : Subsingleton (LRTableau α γ β) := subsingleton_lrTableau_of_colLen_le_two hα hβ hγ
  split_ifs with h
  · obtain ⟨htr, h₁, h₂, h₃⟩ := h
    let m := gl2RowCount α γ β
    have hm_col : ∀ r l, 2 ≤ l → m r l = 0 := fun r l hl ↦ by
      match r, l with | _, 0 | _, 1 => omega | 0, _ + 2 | 1, _ + 2 | _ + 2, _ + 2 => rfl
    have hm_row : ∀ r, 2 ≤ r → ∀ l, m r l = 0 := fun r hr l ↦ by
      match r, l with | 0, _ | 1, _ => omega | _ + 2, _ => rfl
    have hm11 : m 1 1 = β.rowLen 1 := by
      have hγc := _root_.YoungDiagram.card_eq_sum_range_rowLen γ hγ
      have hαc := _root_.YoungDiagram.card_eq_sum_range_rowLen α hα
      rw [sum_range_succ, sum_range_one] at hγc hαc
      change (γ.card - α.card) - β.rowLen 0 = β.rowLen 1; omega
    have hsum : ∀ i, ∑ l ∈ range 2, m i l = γ.rowLen i - α.rowLen i := fun i ↦ by
      rw [sum_range_succ, sum_range_one]
      match i with
      | 0 => change (γ.rowLen 0 - α.rowLen 0) + 0 = _; omega
      | 1 => rw [hm11]; change (β.rowLen 0 - (γ.rowLen 0 - α.rowLen 0)) + β.rowLen 1 = _; omega
      | i + 2 =>
        rw [hm_row _ (by omega) 0, hm_row _ (by omega) 1,
          _root_.YoungDiagram.rowLen_eq_zero_of_colLen_le (hγ.trans (by omega)),
          _root_.YoungDiagram.rowLen_eq_zero_of_colLen_le (hα.trans (by omega))]
    have _ : Nonempty (LRTableau α γ β) :=
      ⟨LRTableau.ofRowCountMatrix
        (_root_.YoungDiagram.le_of_forall_rowLen_le fun i ↦ by
          match i with
          | 0 | 1 => omega
          | i + 2 =>
            rw [_root_.YoungDiagram.rowLen_eq_zero_of_colLen_le (hα.trans (by omega))]
            exact Nat.zero_le _)
        2 2 hγ m hm_col hsum
        (fun i x ↦ by
          match i with
          | 0 =>
            have := γ.rowLen_anti 0 1 (Nat.zero_le 1)
            change α.rowLen 1 + ∑ l ∈ range (x + 1), m 1 l ≤
              α.rowLen 0 + ∑ l ∈ range x, m 0 l
            match x with
            | 0 =>
              rw [sum_range_one, sum_range_zero, add_zero]
              change α.rowLen 1 + (β.rowLen 0 - (γ.rowLen 0 - α.rowLen 0)) ≤ α.rowLen 0
              omega
            | 1 =>
              rw [sum_range_succ, sum_range_one, sum_range_one, hm11]
              change α.rowLen 1 + ((β.rowLen 0 - (γ.rowLen 0 - α.rowLen 0)) + β.rowLen 1) ≤
                α.rowLen 0 + (γ.rowLen 0 - α.rowLen 0); omega
            | x + 2 =>
              rw [sum_range_eq_min (hm_col 1), min_eq_right (by omega),
                sum_range_eq_min (hm_col 0), min_eq_right (by omega), hsum 1, hsum 0]; omega
          | i + 1 =>
            rw [sum_eq_zero (fun l _ ↦ hm_row (i + 2) (by omega) l), add_zero,
              _root_.YoungDiagram.rowLen_eq_zero_of_colLen_le (hα.trans (by omega))]
            exact Nat.zero_le _)
        (fun k ↦ by
          rw [sum_range_succ, sum_range_one]
          match k with
          | 0 =>
            change (γ.rowLen 0 - α.rowLen 0) + (β.rowLen 0 - (γ.rowLen 0 - α.rowLen 0)) = _
            omega
          | 1 => rw [hm11]; exact zero_add _
          | k + 2 =>
            rw [hm_col 0 _ (by omega), hm_col 1 _ (by omega),
              _root_.YoungDiagram.rowLen_eq_zero_of_colLen_le (hβ.trans (by omega))])
        (fun k x ↦ by
          match k with
          | 0 =>
            match x with
            | 0 => rw [sum_range_one, sum_range_zero]; rfl
            | x + 1 =>
              rw [sum_range_eq_min (fun r hr ↦ hm_row r hr 1), min_eq_right (by omega),
                sum_range_succ, sum_range_one, hm11]
              have : γ.rowLen 0 - α.rowLen 0 ≤ ∑ r ∈ range (x + 1), m r 0 := by
                rw [sum_range_succ']; exact Nat.le_add_left _ _
              change 0 + β.rowLen 1 ≤ _; omega
          | k + 1 =>
            rw [sum_eq_zero fun r _ ↦ hm_col r (k + 2) (by omega)]; exact Nat.zero_le _)⟩
    exact Nat.card_unique
  · refine @Nat.card_of_isEmpty _ ⟨fun S ↦ h ?_⟩
    have hc := S.card_eq
    rw [_root_.YoungDiagram.card_eq_sum_range_rowLen γ hγ,
      _root_.YoungDiagram.card_eq_sum_range_rowLen α hα,
      _root_.YoungDiagram.card_eq_sum_range_rowLen β hβ,
      sum_range_succ, sum_range_one, sum_range_succ, sum_range_one,
      sum_range_succ, sum_range_one] at hc
    have := _root_.YoungDiagram.rowLen_le_of_le S.1.le 0
    have hcon0 : S.1.rowCount 0 0 + S.1.rowCount 1 0 = β.rowLen 0 := by
      simpa [sum_range_succ, sum_range_one, congrFun S.2.1 0] using
        S.1.sum_range_rowCount_eq_content 0 hγ
    have hcon1 : S.1.rowCount 1 1 = β.rowLen 1 := by
      simpa [sum_range_succ, sum_range_one, congrFun S.2.1 1,
        LRTableau.rowCount_eq_zero_of_lt S Nat.zero_lt_one] using
        S.1.sum_range_rowCount_eq_content 1 hγ
    have hlat : S.1.rowCount 0 1 + S.1.rowCount 1 1 ≤ S.1.rowCount 0 0 := by
      simpa [sum_range_succ, sum_range_one] using S.1.isLatticeWord_readingWord_iff.mp S.2.2 0 1
    have hcol : α.rowLen 1 + S.1.rowCount 1 0 ≤ α.rowLen 0 := by
      simpa [sum_range_one, sum_range_zero] using S.1.rowLen_add_sum_range_rowCount_succ_le 0 0
    have hr00 : S.1.rowCount 0 0 = γ.rowLen 0 - α.rowLen 0 :=
      rowCount_of_colLen_le_two hα hβ hγ S 0 0
    have hr01 := LRTableau.rowCount_eq_zero_of_lt S Nat.zero_lt_one
    omega

/-- **Unconditional Rank-2 Knutson–Tao Saturation**: for Young diagrams `α`, `β`, `γ` with at
most `2` rows and `1 ≤ N`, `Nat.card (TauCeti.LRTableau (N • α) (N • γ) (N • β)) ≠ 0` if and
only if `Nat.card (TauCeti.LRTableau α γ β) ≠ 0`. -/
theorem natCard_lrTableau_nsmul_ne_zero_iff_of_colLen_le_two
    (hα : α.colLen 0 ≤ 2) (hβ : β.colLen 0 ≤ 2) (hγ : γ.colLen 0 ≤ 2)
    {N : ℕ} (hN : 1 ≤ N) :
    Nat.card (LRTableau (N • α) (N • γ) (N • β)) ≠ 0 ↔
      Nat.card (LRTableau α γ β) ≠ 0 := by
  rw [natCard_lrTableau_of_colLen_le_two ((YoungDiagram.colLen_zero_nsmul_le N α).trans hα)
      ((YoungDiagram.colLen_zero_nsmul_le N β).trans hβ)
      ((YoungDiagram.colLen_zero_nsmul_le N γ).trans hγ),
    natCard_lrTableau_of_colLen_le_two hα hβ hγ]
  simp only [YoungDiagram.rowLen_nsmul, ne_eq, ite_eq_right_iff, one_ne_zero, imp_false, not_not,
    ← Nat.mul_add]
  exact ⟨fun ⟨htr, h₁, h₂, h₃⟩ ↦ ⟨Nat.eq_of_mul_eq_mul_left (by omega) htr,
    Nat.le_of_mul_le_mul_left h₁ (by omega), Nat.le_of_mul_le_mul_left h₂ (by omega),
    Nat.le_of_mul_le_mul_left h₃ (by omega)⟩,
    fun ⟨htr, h₁, h₂, h₃⟩ ↦ ⟨congrArg (N * ·) htr, Nat.mul_le_mul_left N h₁,
      Nat.mul_le_mul_left N h₂, Nat.mul_le_mul_left N h₃⟩⟩

end PieriAndGL2

/-- Row-count characterization of stretched `(3, 2, 1) / (2, 1)` Littlewood–Richardson
tableaux. -/
theorem LRTableau.rowCount_staircase_eq (n : ℕ)
    (S : LRTableau (n • YoungDiagram.hook21) (n • YoungDiagram.staircase321)
      (n • YoungDiagram.hook21)) :
    S.1.rowCount 1 0 ≤ n ∧ ∀ i k, S.1.rowCount i k =
      if i = 0 ∧ k = 0 then n else if i = 1 ∧ k = 0 then S.1.rowCount 1 0
      else if i = 1 ∧ k = 1 then n - S.1.rowCount 1 0
      else if i = 2 ∧ k = 0 then n - S.1.rowCount 1 0
      else if i = 2 ∧ k = 1 then S.1.rowCount 1 0 else 0 := by
  have hβ : (n • YoungDiagram.hook21).colLen 0 ≤ 2 :=
    (YoungDiagram.colLen_zero_nsmul_le n _).trans YoungDiagram.colLen_zero_hook21.le
  have hγ : (n • YoungDiagram.staircase321).colLen 0 ≤ 3 :=
    (YoungDiagram.colLen_zero_nsmul_le n _).trans YoungDiagram.colLen_zero_staircase321.le
  have hsum2 : ∀ i, S.1.rowCount i 0 + S.1.rowCount i 1 =
      (n • YoungDiagram.staircase321).rowLen i - (n • YoungDiagram.hook21).rowLen i :=
    fun i ↦ by simpa [sum_range_succ, sum_range_one] using LRTableau.sum_rowCount_eq_sub S hβ i
  have hr01 := LRTableau.rowCount_eq_zero_of_lt S Nat.zero_lt_one
  have hr00 : S.1.rowCount 0 0 = n := by
    have h0 := hsum2 0
    rw [hr01, add_zero, YoungDiagram.rowLen_nsmul, YoungDiagram.rowLen_nsmul,
      YoungDiagram.rowLen_staircase321, YoungDiagram.rowLen_hook21] at h0
    change S.1.rowCount 0 0 = n * 3 - n * 2 at h0; omega
  have hr1 : S.1.rowCount 1 0 + S.1.rowCount 1 1 = n := by
    have h1 := hsum2 1
    rw [YoungDiagram.rowLen_nsmul, YoungDiagram.rowLen_nsmul,
      YoungDiagram.rowLen_staircase321, YoungDiagram.rowLen_hook21] at h1
    change S.1.rowCount 1 0 + S.1.rowCount 1 1 = n * 2 - n * 1 at h1; omega
  have hr2 : S.1.rowCount 2 0 + S.1.rowCount 2 1 = n := by
    have h2 := hsum2 2
    rw [YoungDiagram.rowLen_nsmul, YoungDiagram.rowLen_nsmul,
      YoungDiagram.rowLen_staircase321, YoungDiagram.rowLen_hook21] at h2
    change S.1.rowCount 2 0 + S.1.rowCount 2 1 = n * 1 - n * 0 at h2; omega
  have hcon0 : S.1.rowCount 0 0 + S.1.rowCount 1 0 + S.1.rowCount 2 0 = n * 2 := by
    have hc := S.1.sum_range_rowCount_eq_content 0 hγ
    rwa [sum_range_succ, sum_range_succ, sum_range_one, congrFun S.2.1 0,
      YoungDiagram.rowLen_nsmul, YoungDiagram.rowLen_hook21] at hc
  refine ⟨by omega, fun i k ↦ ?_⟩
  match i, k with
  | 0, 0 => exact hr00 | 0, 1 => exact hr01 | 1, 0 => rfl
  | 1, 1 => change S.1.rowCount 1 1 = n - S.1.rowCount 1 0; omega
  | 2, 0 => change S.1.rowCount 2 0 = n - S.1.rowCount 1 0; omega
  | 2, 1 => change S.1.rowCount 2 1 = S.1.rowCount 1 0; omega
  | 0, _ + 2 | 1, _ + 2 | 2, _ + 2 =>
    exact (LRTableau.rowCount_eq_zero_of_colLen_le_content S (hβ.trans (by omega))).trans (by simp)
  | _ + 3, k =>
    exact (S.1.rowCount_eq_zero_of_colLen_le (hγ.trans (by omega)) k).trans (by simp)

/-- **Unconditional Degree-1 Stretched Staircase Equivalence**: Littlewood–Richardson tableaux of
stretched shape `n • (3, 2, 1) / n • (2, 1)` and content `n • (2, 1)` are in bijection with
`Fin (n + 1)` via `S ↦ ⟨S.1.rowCount 1 0, _⟩`. -/
def lrTableauStaircaseEquivFin (n : ℕ) :
    LRTableau (n • YoungDiagram.hook21) (n • YoungDiagram.staircase321)
      (n • YoungDiagram.hook21) ≃ Fin (n + 1) where
  toFun S := ⟨S.1.rowCount 1 0, Nat.lt_succ_of_le (LRTableau.rowCount_staircase_eq n S).1⟩
  invFun t :=
    let ht : t.val ≤ n := Nat.lt_succ_iff.mp t.isLt
    let m : ℕ → ℕ → ℕ := fun i k ↦
      if i = 0 ∧ k = 0 then n else if i = 1 ∧ k = 0 then t.val
      else if i = 1 ∧ k = 1 then n - t.val else if i = 2 ∧ k = 0 then n - t.val
      else if i = 2 ∧ k = 1 then t.val else 0
    let hm_row : ∀ r ≥ 3, ∀ l, m r l = 0 := fun _ hr _ ↦ by
      dsimp only [m]
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_right (by omega), ite_eq_right (by omega)]
    let hm_col : ∀ r, ∀ l ≥ 2, m r l = 0 := fun _ _ hl ↦ by
      dsimp only [m]
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_right (by omega), ite_eq_right (by omega)]
    let hsum : ∀ i, ∑ l ∈ range 2, m i l =
        (n • YoungDiagram.staircase321).rowLen i - (n • YoungDiagram.hook21).rowLen i :=
      fun i ↦ by
        rw [sum_range_succ, sum_range_one, YoungDiagram.rowLen_nsmul, YoungDiagram.rowLen_nsmul,
          YoungDiagram.rowLen_staircase321, YoungDiagram.rowLen_hook21]
        match i with
        | 0 => change n + 0 = n * 3 - n * 2; omega
        | 1 => change t.val + (n - t.val) = n * 2 - n * 1; omega
        | 2 => change (n - t.val) + t.val = n * 1 - n * 0; omega
        | i + 3 =>
          rw [hm_row _ (by omega) 0, hm_row _ (by omega) 1, ite_eq_right (by omega),
            ite_eq_right (by omega)]; rfl
    LRTableau.ofRowCountMatrix
      (_root_.YoungDiagram.le_of_forall_rowLen_le fun i ↦ by
        rw [YoungDiagram.rowLen_nsmul, YoungDiagram.rowLen_nsmul,
          YoungDiagram.rowLen_hook21, YoungDiagram.rowLen_staircase321]
        exact Nat.mul_le_mul_left n (by split_ifs <;> omega))
      3 2 ((YoungDiagram.colLen_zero_nsmul_le n _).trans YoungDiagram.colLen_zero_staircase321.le)
      m hm_col hsum
      (fun i x ↦ by
        match i with
        | 0 =>
          change (n • YoungDiagram.hook21).rowLen 1 + ∑ l ∈ range (x + 1), m 1 l ≤
            (n • YoungDiagram.hook21).rowLen 0 + ∑ l ∈ range x, m 0 l
          match x with
          | 0 =>
            rw [sum_range_one, sum_range_zero, add_zero, YoungDiagram.rowLen_nsmul,
              YoungDiagram.rowLen_nsmul, YoungDiagram.rowLen_hook21, YoungDiagram.rowLen_hook21]
            change n * 1 + t.val ≤ n * 2; omega
          | 1 =>
            rw [sum_range_succ, sum_range_one, sum_range_one, YoungDiagram.rowLen_nsmul,
              YoungDiagram.rowLen_nsmul, YoungDiagram.rowLen_hook21, YoungDiagram.rowLen_hook21]
            change n * 1 + (t.val + (n - t.val)) ≤ n * 2 + n; omega
          | x + 2 =>
            rw [sum_range_eq_min (hm_col 1), min_eq_right (by omega),
              sum_range_eq_min (hm_col 0), min_eq_right (by omega), hsum 1, hsum 0]
            simp only [YoungDiagram.rowLen_nsmul, YoungDiagram.rowLen_hook21,
              YoungDiagram.rowLen_staircase321]
            change n * 1 + (n * 2 - n * 1) ≤ n * 2 + (n * 3 - n * 2); omega
        | 1 =>
          change (n • YoungDiagram.hook21).rowLen 2 + ∑ l ∈ range (x + 1), m 2 l ≤
            (n • YoungDiagram.hook21).rowLen 1 + ∑ l ∈ range x, m 1 l
          match x with
          | 0 =>
            rw [sum_range_one, sum_range_zero, add_zero, YoungDiagram.rowLen_nsmul,
              YoungDiagram.rowLen_nsmul, YoungDiagram.rowLen_hook21, YoungDiagram.rowLen_hook21]
            change n * 0 + (n - t.val) ≤ n * 1; omega
          | 1 =>
            rw [sum_range_succ, sum_range_one, sum_range_one, YoungDiagram.rowLen_nsmul,
              YoungDiagram.rowLen_nsmul, YoungDiagram.rowLen_hook21, YoungDiagram.rowLen_hook21]
            change n * 0 + ((n - t.val) + t.val) ≤ n * 1 + t.val; omega
          | x + 2 =>
            rw [sum_range_eq_min (hm_col 2), min_eq_right (by omega),
              sum_range_eq_min (hm_col 1), min_eq_right (by omega), hsum 2, hsum 1]
            simp only [YoungDiagram.rowLen_nsmul, YoungDiagram.rowLen_hook21,
              YoungDiagram.rowLen_staircase321]
            change n * 0 + (n * 1 - n * 0) ≤ n * 1 + (n * 2 - n * 1); omega
        | i + 2 =>
          rw [sum_eq_zero fun l _ ↦ hm_row (i + 3) (by omega) l, add_zero,
            YoungDiagram.rowLen_nsmul, YoungDiagram.rowLen_hook21, ite_eq_right (by omega),
            mul_zero]
          exact Nat.zero_le _)
      (fun k ↦ by
        rw [sum_range_succ, sum_range_succ, sum_range_one, YoungDiagram.rowLen_nsmul,
          YoungDiagram.rowLen_hook21]
        match k with
        | 0 => change n + t.val + (n - t.val) = n * 2; omega
        | 1 => change 0 + (n - t.val) + t.val = n * 1; omega
        | k + 2 =>
          rw [hm_col 0 _ (by omega), hm_col 1 _ (by omega), hm_col 2 _ (by omega),
            ite_eq_right (by omega), mul_zero]; rfl)
      (fun k x ↦ by
        match k with
        | 0 =>
          match x with
          | 0 => rw [sum_range_one, sum_range_zero]; rfl
          | 1 =>
            rw [sum_range_succ, sum_range_one, sum_range_one]; change 0 + (n - t.val) ≤ n; omega
          | x + 2 =>
            rw [sum_range_eq_min (fun r hr ↦ hm_row r hr 1), min_eq_right (by omega),
              sum_range_succ, sum_range_succ, sum_range_one]
            have : n ≤ ∑ r ∈ range (x + 2), m r 0 := by
              rw [sum_range_succ']; exact Nat.le_add_left _ _
            change 0 + (n - t.val) + t.val ≤ _; omega
        | k + 1 =>
          rw [sum_eq_zero fun r _ ↦ hm_col r (k + 2) (by omega)]; exact Nat.zero_le _)
  left_inv S := Subtype.ext <| eq_of_rowCount_eq fun i k ↦
    (LRTableau.rowCount_ofRowCountMatrix _ _ _ _ _ _ _ _ _ _ i k).trans
      ((LRTableau.rowCount_staircase_eq n S).2 i k).symm
  right_inv t := Fin.ext <|
    (LRTableau.rowCount_ofRowCountMatrix _ _ _ _ _ _ _ _ _ _ 1 0).trans <| by
      rw [ite_eq_right (by omega), ite_eq_left ⟨rfl, rfl⟩]

/-- The forward map of `lrTableauStaircaseEquivFin n` reads the row-`1`, letter-`0` count. -/
@[simp] theorem lrTableauStaircaseEquivFin_apply (n : ℕ)
    (S : LRTableau (n • YoungDiagram.hook21) (n • YoungDiagram.staircase321)
      (n • YoungDiagram.hook21)) :
    (lrTableauStaircaseEquivFin n S).val = S.1.rowCount 1 0 := by
  unfold lrTableauStaircaseEquivFin
  rfl

/-- Explicit row-count matrix of the inverse image `(lrTableauStaircaseEquivFin n).symm t`. -/
@[grind =] theorem rowCount_lrTableauStaircaseEquivFin_symm (n : ℕ) (t : Fin (n + 1)) (i k : ℕ) :
    ((lrTableauStaircaseEquivFin n).symm t).1.rowCount i k =
      if i = 0 ∧ k = 0 then n else if i = 1 ∧ k = 0 then t.val
      else if i = 1 ∧ k = 1 then n - t.val else if i = 2 ∧ k = 0 then n - t.val
      else if i = 2 ∧ k = 1 then t.val else 0 := by
  dsimp only [lrTableauStaircaseEquivFin, Equiv.coe_fn_symm_mk]
  exact LRTableau.rowCount_ofRowCountMatrix _ _ _ _ _ _ _ _ _ _ i k

/-- **Linear Stretched Staircase Polynomial**: the stretched Littlewood–Richardson coefficient
`c^{n(3,2,1)}_{n(2,1), n(2,1)}` equals `n + 1` for every `n : ℕ`. -/
theorem natCard_lrTableau_nsmul_staircase (n : ℕ) :
    Nat.card (LRTableau (n • YoungDiagram.hook21) (n • YoungDiagram.staircase321)
      (n • YoungDiagram.hook21)) = n + 1 :=
  (Nat.card_congr (lrTableauStaircaseEquivFin n)).trans (Nat.card_fin (n + 1))

/-- Non-triviality witness: `TauCeti.LRTableau hook21 staircase321 hook21` is nontrivial
(cardinality `2`), witnessed by `lrTableauStaircaseEquivFin 1`. -/
theorem nontrivial_lrTableau_hook21_staircase321 :
    Nontrivial
      (LRTableau YoungDiagram.hook21 YoungDiagram.staircase321 YoungDiagram.hook21) := by
  have h : Nontrivial (LRTableau (1 • YoungDiagram.hook21) (1 • YoungDiagram.staircase321)
      (1 • YoungDiagram.hook21)) := (lrTableauStaircaseEquivFin 1).nontrivial
  simpa only [one_nsmul] using h

/-- Positive non-vacuity witness: `(hook21, hook21, staircase321)` belongs to
`PaperLib.YoungDiagram.lrBoundedAddSubmonoid 2 2 3` and has Littlewood–Richardson
multiplicity `2`. -/
theorem hook21_staircase321_mem_lrBoundedAddSubmonoid :
    (YoungDiagram.hook21, YoungDiagram.hook21, YoungDiagram.staircase321) ∈
      YoungDiagram.lrBoundedAddSubmonoid 2 2 3 := by
  rw [YoungDiagram.mem_lrBoundedAddSubmonoid_iff, YoungDiagram.colLen_zero_hook21,
    YoungDiagram.colLen_zero_staircase321]
  refine ⟨le_rfl, le_rfl, le_rfl, ?_⟩
  have h1 := natCard_lrTableau_nsmul_staircase 1
  rw [one_nsmul, one_nsmul] at h1
  change
    Nat.card (LRTableau YoungDiagram.hook21 YoungDiagram.staircase321 YoungDiagram.hook21) ≠ 0
  omega

/-- Negative non-tautology witness: `(hook21, hook21, hook21)` does not belong to
`PaperLib.YoungDiagram.lrBoundedAddSubmonoid 2 2 3` because its cell sizes violate
`3 + 3 = 3`. -/
theorem hook21_hook21_hook21_notMem_lrBoundedAddSubmonoid :
    (YoungDiagram.hook21, YoungDiagram.hook21, YoungDiagram.hook21) ∉
      YoungDiagram.lrBoundedAddSubmonoid 2 2 3 := by
  rw [YoungDiagram.mem_lrBoundedAddSubmonoid_iff]
  rintro ⟨_, _, _, hne⟩
  have h0 :
      Nat.card (LRTableau YoungDiagram.hook21 YoungDiagram.hook21 YoungDiagram.hook21) = 0 := by
    rw [natCard_lrTableau_of_colLen_le_two YoungDiagram.colLen_zero_hook21.le
      YoungDiagram.colLen_zero_hook21.le YoungDiagram.colLen_zero_hook21.le]
    simp [YoungDiagram.rowLen_hook21]
  exact hne h0

end AlgebraicGeometry.GIT

namespace YoungDiagram

open scoped PaperLib.YoungDiagram

/-- Non-vacuity and non-tautology witness for `lrAddSubmonoid`: `(hook21, hook21, staircase321)`
lies in `lrAddSubmonoid`, while `(staircase321, hook21, hook21)` does not. -/
theorem exists_mem_and_notMem_lrAddSubmonoid :
    ∃ t₁ t₂ : YoungDiagram × YoungDiagram × YoungDiagram,
      t₁ ∈ lrAddSubmonoid ∧ t₂ ∉ lrAddSubmonoid := by
  refine ⟨(hook21, hook21, staircase321), (staircase321, hook21, hook21), ?_, ?_⟩
  · exact (mem_lrBoundedAddSubmonoid_iff.mp
      AlgebraicGeometry.GIT.hook21_staircase321_mem_lrBoundedAddSubmonoid).2.2.2
  · intro h
    obtain ⟨S⟩ := (Nat.card_pos_iff.mp (Nat.pos_of_ne_zero (mem_lrAddSubmonoid_iff.mp h))).1
    have hcard := S.card_eq
    rw [card_hook21, card_staircase321] at hcard
    omega

end YoungDiagram

end PaperLib
