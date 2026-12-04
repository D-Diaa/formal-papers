module

public import CslibFrontier.Computability.Circuit.Arithmetic.HittingSet.Defs
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.Variables
public import Mathlib.SetTheory.Cardinal.ENat

import CslibFrontier.Foundations.Data.MvPolynomial.Degrees
import CslibFrontier.Foundations.Data.MvPolynomial.SchwartzZippel
import CslibFrontier.Foundations.Data.MvPolynomial.Substitution
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Arithmetic Circuit Classes and Algebraic Decision Trees for Identity Testing

This module defines canonical textbook arithmetic circuit classes and uniform algebraic decision
trees over an arbitrary field `F : Type u`, together with their polynomial semantics, structural
closure properties, and unconditional non-degeneracy and separation witnesses under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Depth-3 (`ΣΠΣ`) circuits** (`Depth3Circuit`, `sigmaPiSigmaClass`): sums of at most `k`
  products of at most `d` affine linear forms.
- **Multilinear depth-4 (`ΣΠΣΠ`) circuits** (`MultilinearDepth4Circuit`,
  `multilinearDepth4Class`): sums of at most `k` multilinear products of sparse polynomials with
  bounded bottom-layer sparsity/size `s`.
- **Syntactically multilinear read-`k` formulas** (`ReadKFormula`, `ReadKSkeleton`,
  `multilinearReadKClass`): binary arithmetic formulas with affine gate labels whose leaves are
  variable occurrences (or a top-level constant), each variable occurring at most `k` times and
  multiplication children being variable-disjoint.
- **Algebraic decision trees** (`AlgDecisionTree`): concrete inductive branching programs over `F`
  operating on `m` field inputs with `+`, `-`, `*`, `/` and equality-to-zero branching, whose
  `depth` is structurally coupled to the tree itself.

## Main definitions

- `PaperLib.ArithmeticCircuit.AffineForm`, `PaperLib.ArithmeticCircuit.Depth3Term`,
  `PaperLib.ArithmeticCircuit.Depth3Circuit`, `PaperLib.ArithmeticCircuit.sigmaPiSigmaClass`
- `PaperLib.ArithmeticCircuit.MultilinearDepth4Circuit`,
  `PaperLib.ArithmeticCircuit.multilinearDepth4Class`
- `PaperLib.ArithmeticCircuit.GateKind`, `PaperLib.ArithmeticCircuit.ReadKTree`,
  `PaperLib.ArithmeticCircuit.ReadKFormula`, `PaperLib.ArithmeticCircuit.ReadKSkeleton`,
  `PaperLib.ArithmeticCircuit.multilinearReadKClass`
- `PaperLib.ArithmeticCircuit.AlgExpr`, `PaperLib.ArithmeticCircuit.AlgDecisionTree`

## Main results

- `PaperLib.ArithmeticCircuit.Depth3Circuit.totalDegree_le`: degree bound for `ΣΠΣ(k, d)` circuits.
- `PaperLib.ArithmeticCircuit.MultilinearDepth4Circuit.degreeOf_le_one`: multilinearity of
  polynomials computed by multilinear `ΣΠΣΠ(k)` circuits.
- `PaperLib.ArithmeticCircuit.ReadKFormula.degreeOf_le_one`: multilinearity of syntactically
  multilinear read-`k` formulas.
- `PaperLib.ArithmeticCircuit.ReadKSkeleton.numConstants_le`: any read-`k` skeleton on `n`
  variables has at most `4 * n * k + 1` scalar constants.

## References

- A. Shpilka and A. Yehudayoff, *Arithmetic Circuits: A Survey of Recent Results and Open
  Questions*, Found. Trends Theor. Comput. Sci. 5(3–4) (2010), 207–388,
  doi:10.1561/0400000039.
- N. Saxena and C. Seshadhri, *Blackbox Identity Testing for Bounded Top-Fanin Depth-3 Circuits:
  The Field Doesn't Matter*, SIAM J. Comput. 41(5) (2012), 1285–1298,
  doi:10.1137/100848232.
- S. Saraf and I. Volkovich, *Black-Box Identity Testing of Depth-4 Multilinear Circuits*,
  Proc. 43rd ACM STOC (2011), 421–430, doi:10.1145/1993636.1993693.
- M. Anderson, D. van Melkebeek, and I. Volkovich, *Derandomizing Polynomial Identity Testing
  for Multilinear Constant-Read Formulae*, Comput. Complexity 24(4) (2015), 695–776,
  doi:10.1007/s00037-015-0097-4 (preliminary version in Proc. 26th IEEE CCC, 2011).
-/

public section

namespace PaperLib.ArithmeticCircuit

open Finset MvPolynomial

universe u

/-! ### 1. Depth-3 (`ΣΠΣ`) Arithmetic Circuits -/

section Depth3

/-- An affine linear form `∑ i, coeffs i * X i + const` in `n` variables over `F`. -/
@[ext]
public structure AffineForm (F : Type u) (n : ℕ) where
  /-- Linear coefficients of the variables. -/
  coeffs : Fin n → F
  /-- Constant term. -/
  const : F

/-- The multivariate polynomial represented by an affine linear form. -/
@[expose]
public noncomputable def AffineForm.evalPoly {F : Type u} [CommSemiring F] {n : ℕ}
    (L : AffineForm F n) : MvPolynomial (Fin n) F :=
  (∑ i : Fin n, C (L.coeffs i) * X i) + C L.const

/-- Polynomial represented by an affine linear form built by `AffineForm.mk`. -/
@[simp]
public theorem AffineForm.evalPoly_mk {F : Type u} [CommSemiring F] {n : ℕ}
    (cs : Fin n → F) (b : F) :
    (AffineForm.mk cs b).evalPoly = (∑ i : Fin n, C (cs i) * X i) + C b := rfl

/-- Explicit expansion of `AffineForm.evalPoly`. -/
public theorem AffineForm.evalPoly_eq_sum_add {F : Type u} [CommSemiring F] {n : ℕ}
    (L : AffineForm F n) :
    L.evalPoly = (∑ i : Fin n, C (L.coeffs i) * X i) + C L.const := rfl

/-- An affine linear form has total degree at most `1`. -/
public theorem AffineForm.totalDegree_evalPoly_le {F : Type u} [CommSemiring F] {n : ℕ}
    (L : AffineForm F n) : L.evalPoly.totalDegree ≤ 1 := by
  refine (totalDegree_add _ _).trans (max_le ?_ (by simp))
  refine totalDegree_finsetSum_le fun i _ ↦ ?_
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add]
  exact totalDegree_X_le i

/-- Restrict an affine linear form by fixing variables in `I` to `a`. -/
@[expose]
public def AffineForm.restrict {F : Type u} [CommSemiring F] {n : ℕ}
    (I : Finset (Fin n)) (a : Fin n → F) (L : AffineForm F n) : AffineForm F n where
  coeffs i := if i ∈ I then 0 else L.coeffs i
  const := L.const + ∑ i ∈ I, L.coeffs i * a i

/-- Restricting an affine form commutes with polynomial evaluation. -/
public theorem AffineForm.evalPoly_restrict {F : Type u} [CommSemiring F] {n : ℕ}
    (I : Finset (Fin n)) (a : Fin n → F) (L : AffineForm F n) :
    (L.restrict I a).evalPoly =
      aeval (fun i ↦ if i ∈ I then C (a i) else X i) L.evalPoly := by
  classical
  simp only [evalPoly, restrict, map_add, map_sum, map_mul, aeval_C, aeval_X, algebraMap_eq]
  have hsplit : ∑ i : Fin n, C (L.coeffs i) * (if i ∈ I then C (a i) else X i) =
      (∑ i ∈ I, C (L.coeffs i) * C (a i)) +
        ∑ i ∈ Finset.univ.filter (fun i ↦ i ∉ I), C (L.coeffs i) * X i := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i ↦ i ∈ I)]
    congr 1
    · rw [Finset.filter_mem_eq_inter, Finset.univ_inter]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      simp [hi]
    · refine Finset.sum_congr rfl fun i hi ↦ ?_
      simp [(Finset.mem_filter.mp hi).2]
  have hleft : ∑ i : Fin n, C (if i ∈ I then 0 else L.coeffs i) * X i =
      ∑ i ∈ Finset.univ.filter (fun i ↦ i ∉ I), C (L.coeffs i) * X i := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i ↦ i ∈ I)]
    have h0 : ∑ i ∈ Finset.univ.filter (fun i ↦ i ∈ I),
        C (if i ∈ I then (0 : F) else L.coeffs i) * X i = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by simp [(Finset.mem_filter.mp hi).2]
    rw [h0, zero_add]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    simp [(Finset.mem_filter.mp hi).2]
  rw [hsplit, hleft]
  ring

/-- A product gate of a depth-3 (`ΣΠΣ`) circuit: a scalar multiple of a product of affine forms. -/
@[ext]
public structure Depth3Term (F : Type u) (n : ℕ) where
  /-- Scalar multiplier of the product gate. -/
  scale : F
  /-- List of affine linear factors multiplied by this gate. -/
  factors : List (AffineForm F n)

/-- The polynomial computed by a single depth-3 product gate. -/
@[expose]
public noncomputable def Depth3Term.evalPoly {F : Type u} [CommSemiring F] {n : ℕ}
    (t : Depth3Term F n) : MvPolynomial (Fin n) F :=
  C t.scale * (t.factors.map AffineForm.evalPoly).prod

/-- Polynomial computed by a depth-3 product gate built by `Depth3Term.mk`. -/
@[simp]
public theorem Depth3Term.evalPoly_mk {F : Type u} [CommSemiring F] {n : ℕ}
    (s : F) (fs : List (AffineForm F n)) :
    (Depth3Term.mk s fs).evalPoly = C s * (fs.map AffineForm.evalPoly).prod := rfl

/-- Explicit expansion of `Depth3Term.evalPoly`. -/
public theorem Depth3Term.evalPoly_eq_mul_prod {F : Type u} [CommSemiring F] {n : ℕ}
    (t : Depth3Term F n) :
    t.evalPoly = C t.scale * (t.factors.map AffineForm.evalPoly).prod := rfl

/-- Degree bound for a single depth-3 product gate. -/
public theorem Depth3Term.totalDegree_evalPoly_le {F : Type u} [CommSemiring F] {n : ℕ}
    (t : Depth3Term F n) : t.evalPoly.totalDegree ≤ t.factors.length := by
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add]
  induction t.factors with
  | nil => simp
  | cons L Ls ih =>
    simp only [List.map_cons, List.prod_cons, List.length_cons]
    exact (totalDegree_mul _ _).trans
      ((Nat.add_le_add L.totalDegree_evalPoly_le ih).trans_eq (Nat.add_comm _ _))

/-- A depth-3 (`ΣΠΣ`) arithmetic circuit: a sum of product gates of affine linear forms. -/
@[ext]
public structure Depth3Circuit (F : Type u) (n : ℕ) where
  /-- The top-level product gates summed by the circuit. -/
  terms : List (Depth3Term F n)

/-- Top fan-in of a depth-3 circuit. -/
@[expose]
public def Depth3Circuit.topFanIn {F : Type u} {n : ℕ} (C : Depth3Circuit F n) : ℕ :=
  C.terms.length

/-- Top fan-in of a depth-3 circuit built by `Depth3Circuit.mk`. -/
@[simp]
public theorem Depth3Circuit.topFanIn_mk {F : Type u} {n : ℕ} (ts : List (Depth3Term F n)) :
    (Depth3Circuit.mk ts).topFanIn = ts.length := rfl

/-- Top fan-in of a depth-3 circuit equals the length of its term list. -/
public theorem Depth3Circuit.topFanIn_eq_length {F : Type u} {n : ℕ} (C : Depth3Circuit F n) :
    C.topFanIn = C.terms.length := rfl

/-- Maximum degree (factor count) among the product gates of a depth-3 circuit. -/
@[expose]
public def Depth3Circuit.maxDegree {F : Type u} {n : ℕ} (C : Depth3Circuit F n) : ℕ :=
  C.terms.foldr (fun t acc ↦ max t.factors.length acc) 0

/-- Maximum degree of an empty depth-3 circuit is `0`. -/
@[simp]
public theorem Depth3Circuit.maxDegree_nil {F : Type u} {n : ℕ} :
    (Depth3Circuit.mk ([] : List (Depth3Term F n))).maxDegree = 0 := rfl

/-- Maximum degree of a cons depth-3 circuit. -/
@[simp]
public theorem Depth3Circuit.maxDegree_cons {F : Type u} {n : ℕ}
    (t : Depth3Term F n) (ts : List (Depth3Term F n)) :
    (Depth3Circuit.mk (t :: ts)).maxDegree =
      max t.factors.length (Depth3Circuit.mk ts).maxDegree := rfl

/-- Characterization of `Depth3Circuit.maxDegree ≤ d`. -/
public theorem Depth3Circuit.maxDegree_le_iff {F : Type u} {n : ℕ}
    (C : Depth3Circuit F n) (d : ℕ) :
    C.maxDegree ≤ d ↔ ∀ t ∈ C.terms, t.factors.length ≤ d := by
  rcases C with ⟨ts⟩
  simp only [Depth3Circuit.maxDegree]
  induction ts with
  | nil => simp
  | cons hd tl ih =>
    simp only [List.foldr_cons, max_le_iff, List.mem_cons, forall_eq_or_imp, ih]

/-- The polynomial computed by a depth-3 circuit. -/
@[expose]
public noncomputable def Depth3Circuit.evalPoly {F : Type u} [CommSemiring F] {n : ℕ}
    (C : Depth3Circuit F n) : MvPolynomial (Fin n) F :=
  (C.terms.map Depth3Term.evalPoly).sum

/-- Polynomial computed by a depth-3 circuit built by `Depth3Circuit.mk`. -/
@[simp]
public theorem Depth3Circuit.evalPoly_mk {F : Type u} [CommSemiring F] {n : ℕ}
    (ts : List (Depth3Term F n)) :
    (Depth3Circuit.mk ts).evalPoly = (ts.map Depth3Term.evalPoly).sum := rfl

/-- Explicit expansion of `Depth3Circuit.evalPoly`. -/
public theorem Depth3Circuit.evalPoly_eq_sum {F : Type u} [CommSemiring F] {n : ℕ}
    (C : Depth3Circuit F n) :
    C.evalPoly = (C.terms.map Depth3Term.evalPoly).sum := rfl

/-- Every product gate in `C` has factor count at most `C.maxDegree`. -/
public theorem Depth3Circuit.length_le_maxDegree {F : Type u} {n : ℕ}
    {C : Depth3Circuit F n} {t : Depth3Term F n} (ht : t ∈ C.terms) :
    t.factors.length ≤ C.maxDegree := by
  rcases C with ⟨terms⟩
  simp only [maxDegree] at ht ⊢
  induction terms with
  | nil => simp at ht
  | cons hd tl ih =>
    simp only [List.foldr_cons]
    rcases List.mem_cons.mp ht with rfl | htl
    · exact le_max_left _ _
    · exact (ih htl).trans (le_max_right _ _)

/-- A `ΣΠΣ` circuit computes a polynomial of total degree at most `C.maxDegree`. -/
public theorem Depth3Circuit.totalDegree_le {F : Type u} [CommSemiring F] {n : ℕ}
    (C : Depth3Circuit F n) : C.evalPoly.totalDegree ≤ C.maxDegree := by
  have haux : ∀ (ts : List (Depth3Term F n)) (d : ℕ),
      (∀ t ∈ ts, t.factors.length ≤ d) →
      ((ts.map Depth3Term.evalPoly).sum).totalDegree ≤ d := by
    intro ts d hts
    induction ts with
    | nil => simp
    | cons hd tl ih =>
      simp only [List.map_cons, List.sum_cons]
      refine (totalDegree_add _ _).trans (max_le ?_ ?_)
      · exact hd.totalDegree_evalPoly_le.trans (hts hd List.mem_cons_self)
      · exact ih fun t ht ↦ hts t (List.mem_cons_of_mem _ ht)
  exact haux C.terms C.maxDegree fun t ht ↦ C.length_le_maxDegree ht

/-- The class `ΣΠΣ(k, d)` of `n`-variate polynomials computable by a depth-3 circuit of top fan-in
at most `k` and product-gate degree at most `d`. -/
public def sigmaPiSigmaClass (F : Type u) [CommSemiring F] (n k d : ℕ) :
    Set (MvPolynomial (Fin n) F) :=
  {p | ∃ C : Depth3Circuit F n, C.topFanIn ≤ k ∧ C.maxDegree ≤ d ∧ C.evalPoly = p}

/-- Membership characterization for `sigmaPiSigmaClass`. -/
public theorem mem_sigmaPiSigmaClass_iff {F : Type u} [CommSemiring F] {n k d : ℕ}
    {p : MvPolynomial (Fin n) F} :
    p ∈ sigmaPiSigmaClass F n k d ↔
      ∃ C : Depth3Circuit F n, C.topFanIn ≤ k ∧ C.maxDegree ≤ d ∧ C.evalPoly = p :=
  Iff.rfl

/-- `ΣΠΣ(k, d)` is monotone in both `k` and `d`. -/
public theorem sigmaPiSigmaClass_mono {F : Type u} [CommSemiring F] {n k₁ k₂ d₁ d₂ : ℕ}
    (hk : k₁ ≤ k₂) (hd : d₁ ≤ d₂) :
    sigmaPiSigmaClass F n k₁ d₁ ⊆ sigmaPiSigmaClass F n k₂ d₂ := by
  rintro p ⟨C, hC1, hC2, rfl⟩
  exact ⟨C, hC1.trans hk, hC2.trans hd, rfl⟩

end Depth3

/-! ### 2. Multilinear Depth-4 (`ΣΠΣΠ`) Arithmetic Circuits -/

section Depth4

/-- A product gate of a depth-4 (`ΣΠΣΠ`) circuit: a list of sparse polynomials multiplied
together. -/
@[ext]
public structure Depth4Term (F : Type u) [CommSemiring F] (n : ℕ) where
  /-- The bottom-layer sparse (`ΣΠ`) polynomials entering this multiplication gate. -/
  factors : List (MvPolynomial (Fin n) F)

/-- The polynomial computed by a depth-4 product gate. -/
@[expose]
public noncomputable def Depth4Term.evalPoly {F : Type u} [CommSemiring F] {n : ℕ}
    (t : Depth4Term F n) : MvPolynomial (Fin n) F :=
  t.factors.prod

/-- Polynomial computed by a depth-4 product gate built by `Depth4Term.mk`. -/
@[simp]
public theorem Depth4Term.evalPoly_mk {F : Type u} [CommSemiring F] {n : ℕ}
    (fs : List (MvPolynomial (Fin n) F)) :
    (Depth4Term.mk fs).evalPoly = fs.prod := rfl

/-- Explicit expansion of `Depth4Term.evalPoly`. -/
public theorem Depth4Term.evalPoly_eq_prod {F : Type u} [CommSemiring F] {n : ℕ}
    (t : Depth4Term F n) : t.evalPoly = t.factors.prod := rfl

/-- A depth-4 product gate is multilinear if the polynomial it computes has individual degree at
most `1` in every variable. -/
public def Depth4Term.IsMultilinear {F : Type u} [CommSemiring F] {n : ℕ}
    (t : Depth4Term F n) : Prop :=
  ∀ i : Fin n, t.evalPoly.degreeOf i ≤ 1

/-- Sparsity-plus-fanin size of a single depth-4 product gate. -/
@[expose]
public def Depth4Term.size {F : Type u} [CommSemiring F] {n : ℕ}
    (t : Depth4Term F n) : ℕ :=
  1 + (t.factors.map fun p ↦ p.support.card + 1).sum

/-- Size of a depth-4 product gate built by `Depth4Term.mk`. -/
@[simp]
public theorem Depth4Term.size_mk {F : Type u} [CommSemiring F] {n : ℕ}
    (fs : List (MvPolynomial (Fin n) F)) :
    (Depth4Term.mk fs).size = 1 + (fs.map fun p ↦ p.support.card + 1).sum := rfl

/-- Explicit expansion of `Depth4Term.size`. -/
public theorem Depth4Term.size_eq_one_add_sum {F : Type u} [CommSemiring F] {n : ℕ}
    (t : Depth4Term F n) :
    t.size = 1 + (t.factors.map fun p ↦ p.support.card + 1).sum := rfl

/-- A depth-4 (`ΣΠΣΠ`) arithmetic circuit over `F` in `n` variables. -/
@[ext]
public structure MultilinearDepth4Circuit (F : Type u) [CommSemiring F] (n : ℕ) where
  /-- The top-level multiplication gates. -/
  terms : List (Depth4Term F n)
  /-- Multilinearity of every top-level multiplication gate. -/
  multilinear : ∀ t ∈ terms, t.IsMultilinear

/-- Top fan-in of a multilinear depth-4 circuit. -/
@[expose]
public def MultilinearDepth4Circuit.topFanIn {F : Type u} [CommSemiring F] {n : ℕ}
    (C : MultilinearDepth4Circuit F n) : ℕ :=
  C.terms.length

/-- Top fan-in of a multilinear depth-4 circuit built by `MultilinearDepth4Circuit.mk`. -/
@[simp]
public theorem MultilinearDepth4Circuit.topFanIn_mk {F : Type u} [CommSemiring F] {n : ℕ}
    (ts : List (Depth4Term F n)) (hm : ∀ t ∈ ts, t.IsMultilinear) :
    (MultilinearDepth4Circuit.mk ts hm).topFanIn = ts.length := rfl

/-- Top fan-in equals the length of `terms`. -/
public theorem MultilinearDepth4Circuit.topFanIn_eq_length {F : Type u} [CommSemiring F] {n : ℕ}
    (C : MultilinearDepth4Circuit F n) : C.topFanIn = C.terms.length := rfl

/-- Size of a multilinear depth-4 circuit (counting top gate, product gates, and bottom-layer
monomials). -/
@[expose]
public def MultilinearDepth4Circuit.size {F : Type u} [CommSemiring F] {n : ℕ}
    (C : MultilinearDepth4Circuit F n) : ℕ :=
  1 + (C.terms.map Depth4Term.size).sum

/-- Size of a multilinear depth-4 circuit built by `MultilinearDepth4Circuit.mk`. -/
@[simp]
public theorem MultilinearDepth4Circuit.size_mk {F : Type u} [CommSemiring F] {n : ℕ}
    (ts : List (Depth4Term F n)) (hm : ∀ t ∈ ts, t.IsMultilinear) :
    (MultilinearDepth4Circuit.mk ts hm).size = 1 + (ts.map Depth4Term.size).sum := rfl

/-- Explicit expansion of `MultilinearDepth4Circuit.size`. -/
public theorem MultilinearDepth4Circuit.size_eq_one_add_sum {F : Type u} [CommSemiring F] {n : ℕ}
    (C : MultilinearDepth4Circuit F n) :
    C.size = 1 + (C.terms.map Depth4Term.size).sum := rfl

/-- Top fan-in is strictly smaller than circuit size. -/
public theorem MultilinearDepth4Circuit.topFanIn_lt_size {F : Type u} [CommSemiring F] {n : ℕ}
    (C : MultilinearDepth4Circuit F n) : C.topFanIn < C.size := by
  simp only [topFanIn, size]
  have hle : C.terms.length ≤ (C.terms.map Depth4Term.size).sum := by
    induction C.terms with
    | nil => simp
    | cons hd tl ih =>
      simp only [List.length_cons, List.map_cons, List.sum_cons, Depth4Term.size]
      omega
  omega

/-- The polynomial computed by a multilinear depth-4 circuit. -/
@[expose]
public noncomputable def MultilinearDepth4Circuit.evalPoly {F : Type u} [CommSemiring F] {n : ℕ}
    (C : MultilinearDepth4Circuit F n) : MvPolynomial (Fin n) F :=
  (C.terms.map Depth4Term.evalPoly).sum

/-- Polynomial computed by a multilinear depth-4 circuit built by `MultilinearDepth4Circuit.mk`. -/
@[simp]
public theorem MultilinearDepth4Circuit.evalPoly_mk {F : Type u} [CommSemiring F] {n : ℕ}
    (ts : List (Depth4Term F n)) (hm : ∀ t ∈ ts, t.IsMultilinear) :
    (MultilinearDepth4Circuit.mk ts hm).evalPoly = (ts.map Depth4Term.evalPoly).sum := rfl

/-- Explicit expansion of `MultilinearDepth4Circuit.evalPoly`. -/
public theorem MultilinearDepth4Circuit.evalPoly_eq_sum {F : Type u} [CommSemiring F] {n : ℕ}
    (C : MultilinearDepth4Circuit F n) :
    C.evalPoly = (C.terms.map Depth4Term.evalPoly).sum := rfl

/-- Every multilinear depth-4 circuit computes a multilinear polynomial. -/
public theorem MultilinearDepth4Circuit.degreeOf_le_one {F : Type u} [CommSemiring F] {n : ℕ}
    (C : MultilinearDepth4Circuit F n) (i : Fin n) :
    C.evalPoly.degreeOf i ≤ 1 := by
  have haux : ∀ ts : List (Depth4Term F n),
      (∀ t ∈ ts, t.IsMultilinear) → ((ts.map Depth4Term.evalPoly).sum).degreeOf i ≤ 1 := by
    intro ts hts
    induction ts with
    | nil => simp
    | cons hd tl ih =>
      simp only [List.map_cons, List.sum_cons]
      refine (degreeOf_add_le i _ _).trans (max_le ?_ ?_)
      · exact hts hd List.mem_cons_self i
      · exact ih fun t ht ↦ hts t (List.mem_cons_of_mem _ ht)
  exact haux C.terms C.multilinear

/-- The class of `n`-variate polynomials computable by a multilinear `ΣΠΣΠ(k)` circuit of size
at most `s`. -/
public def multilinearDepth4Class (F : Type u) [CommSemiring F] (n k s : ℕ) :
    Set (MvPolynomial (Fin n) F) :=
  {p | ∃ C : MultilinearDepth4Circuit F n, C.topFanIn ≤ k ∧ C.size ≤ s ∧ C.evalPoly = p}

/-- Membership characterization for `multilinearDepth4Class`. -/
public theorem mem_multilinearDepth4Class_iff {F : Type u} [CommSemiring F] {n k s : ℕ}
    {p : MvPolynomial (Fin n) F} :
    p ∈ multilinearDepth4Class F n k s ↔
      ∃ C : MultilinearDepth4Circuit F n, C.topFanIn ≤ k ∧ C.size ≤ s ∧ C.evalPoly = p :=
  Iff.rfl

/-- `multilinearDepth4Class` is monotone in both `k` and `s`. -/
public theorem multilinearDepth4Class_mono {F : Type u} [CommSemiring F] {n k₁ k₂ s₁ s₂ : ℕ}
    (hk : k₁ ≤ k₂) (hs : s₁ ≤ s₂) :
    multilinearDepth4Class F n k₁ s₁ ⊆ multilinearDepth4Class F n k₂ s₂ := by
  rintro p ⟨C, hC1, hC2, rfl⟩
  exact ⟨C, hC1.trans hk, hC2.trans hs, rfl⟩

end Depth4

/-! ### 3. Syntactically Multilinear Read-`k` Arithmetic Formulas and Skeletons -/

section ReadK

/-- Binary arithmetic gate operation (`+` or `×`). -/
public inductive GateKind : Type
  | add
  | mul
  deriving DecidableEq, Repr

/-- Non-constant binary arithmetic formula tree with affine gate labels `(α, β)` and variable
leaves `leaf i α β`. -/
public inductive ReadKTree (F : Type u) (n : ℕ) : Type u
  | leaf (i : Fin n) (α β : F) : ReadKTree F n
  | gate (op : GateKind) (α β : F) (left right : ReadKTree F n) : ReadKTree F n

/-- The polynomial computed by a `ReadKTree`. -/
@[expose]
public noncomputable def ReadKTree.evalPoly {F : Type u} [CommSemiring F] {n : ℕ} :
    ReadKTree F n → MvPolynomial (Fin n) F
  | .leaf i α β => C α * X i + C β
  | .gate .add α β l r => C α * (l.evalPoly + r.evalPoly) + C β
  | .gate .mul α β l r => C α * (l.evalPoly * r.evalPoly) + C β

@[simp]
public theorem ReadKTree.evalPoly_leaf {F : Type u} [CommSemiring F] {n : ℕ}
    (i : Fin n) (α β : F) :
    (ReadKTree.leaf i α β).evalPoly = C α * X i + C β := rfl

@[simp]
public theorem ReadKTree.evalPoly_gate_add {F : Type u} [CommSemiring F] {n : ℕ}
    (α β : F) (l r : ReadKTree F n) :
    (ReadKTree.gate .add α β l r).evalPoly = C α * (l.evalPoly + r.evalPoly) + C β := rfl

@[simp]
public theorem ReadKTree.evalPoly_gate_mul {F : Type u} [CommSemiring F] {n : ℕ}
    (α β : F) (l r : ReadKTree F n) :
    (ReadKTree.gate .mul α β l r).evalPoly = C α * (l.evalPoly * r.evalPoly) + C β := rfl

/-- Finset of variables labeling the leaves of a `ReadKTree`. -/
@[expose]
public def ReadKTree.leafVars {F : Type u} {n : ℕ} : ReadKTree F n → Finset (Fin n)
  | .leaf i _ _ => {i}
  | .gate _ _ _ l r => l.leafVars ∪ r.leafVars

@[simp]
public theorem ReadKTree.leafVars_leaf {F : Type u} {n : ℕ} (i : Fin n) (α β : F) :
    (ReadKTree.leaf i α β).leafVars = {i} := rfl

@[simp]
public theorem ReadKTree.leafVars_gate {F : Type u} {n : ℕ}
    (op : GateKind) (α β : F) (l r : ReadKTree F n) :
    (ReadKTree.gate op α β l r).leafVars = l.leafVars ∪ r.leafVars := rfl

/-- Number of leaves labeled by variable `i` in a `ReadKTree`. -/
@[expose]
public def ReadKTree.readCount {F : Type u} {n : ℕ} (i : Fin n) : ReadKTree F n → ℕ
  | .leaf j _ _ => if j = i then 1 else 0
  | .gate _ _ _ l r => l.readCount i + r.readCount i

@[simp]
public theorem ReadKTree.readCount_leaf {F : Type u} {n : ℕ} (i j : Fin n) (α β : F) :
    (ReadKTree.leaf j α β).readCount i = if j = i then 1 else 0 := rfl

@[simp]
public theorem ReadKTree.readCount_gate {F : Type u} {n : ℕ}
    (i : Fin n) (op : GateKind) (α β : F) (l r : ReadKTree F n) :
    (ReadKTree.gate op α β l r).readCount i = l.readCount i + r.readCount i := rfl

/-- Total number of leaves in a `ReadKTree`. -/
@[expose]
public def ReadKTree.leafCount {F : Type u} {n : ℕ} : ReadKTree F n → ℕ
  | .leaf _ _ _ => 1
  | .gate _ _ _ l r => l.leafCount + r.leafCount

@[simp]
public theorem ReadKTree.leafCount_leaf {F : Type u} {n : ℕ} (i : Fin n) (α β : F) :
    (ReadKTree.leaf i α β).leafCount = 1 := rfl

@[simp]
public theorem ReadKTree.leafCount_gate {F : Type u} {n : ℕ}
    (op : GateKind) (α β : F) (l r : ReadKTree F n) :
    (ReadKTree.gate op α β l r).leafCount = l.leafCount + r.leafCount := rfl

/-- Total number of nodes (leaves and internal gates) in a `ReadKTree`. -/
@[expose]
public def ReadKTree.nodeCount {F : Type u} {n : ℕ} : ReadKTree F n → ℕ
  | .leaf _ _ _ => 1
  | .gate _ _ _ l r => 1 + l.nodeCount + r.nodeCount

@[simp]
public theorem ReadKTree.nodeCount_leaf {F : Type u} {n : ℕ} (i : Fin n) (α β : F) :
    (ReadKTree.leaf i α β).nodeCount = 1 := rfl

@[simp]
public theorem ReadKTree.nodeCount_gate {F : Type u} {n : ℕ}
    (op : GateKind) (α β : F) (l r : ReadKTree F n) :
    (ReadKTree.gate op α β l r).nodeCount = 1 + l.nodeCount + r.nodeCount := rfl

/-- Every binary tree has `nodeCount = 2 * leafCount - 1`. -/
public theorem ReadKTree.nodeCount_add_one {F : Type u} {n : ℕ} (t : ReadKTree F n) :
    t.nodeCount + 1 = 2 * t.leafCount := by
  induction t with
  | leaf _ _ _ => simp [nodeCount, leafCount]
  | gate _ _ _ l r ihl ihr =>
    simp only [nodeCount, leafCount]
    omega

/-- Sum of read counts across all variables equals the total leaf count. -/
public theorem ReadKTree.sum_readCount {F : Type u} {n : ℕ} (t : ReadKTree F n) :
    ∑ i : Fin n, t.readCount i = t.leafCount := by
  induction t with
  | leaf j _ _ => simp [readCount, leafCount]
  | gate _ _ _ l r ihl ihr =>
    simp only [readCount, leafCount, Finset.sum_add_distrib, ihl, ihr]

/-- Syntactic multilinearity: at every multiplication gate, the left and right subtrees use
disjoint variable sets. -/
public def ReadKTree.IsSyntacticallyMultilinear {F : Type u} {n : ℕ} : ReadKTree F n → Prop
  | .leaf _ _ _ => True
  | .gate .add _ _ l r => l.IsSyntacticallyMultilinear ∧ r.IsSyntacticallyMultilinear
  | .gate .mul _ _ l r =>
      Disjoint l.leafVars r.leafVars ∧
        l.IsSyntacticallyMultilinear ∧ r.IsSyntacticallyMultilinear

/-- Helper: `(X i).vars ⊆ {i}` over any commutative semiring (including subsingletons). -/
private theorem vars_X_sub_singleton {F : Type u} [CommSemiring F] {n : ℕ} (i : Fin n) :
    (X i : MvPolynomial (Fin n) F).vars ⊆ {i} := by
  rcases subsingleton_or_nontrivial F with hsub | hnt
  · have h0 : (X i : MvPolynomial (Fin n) F) = 0 := Subsingleton.elim _ _
    simp [h0]
  · rw [vars_X]

/-- Every variable appearing in `t.evalPoly` labels some leaf of `t`. -/
public theorem ReadKTree.vars_evalPoly_subset_leafVars {F : Type u} [CommSemiring F] {n : ℕ}
    (t : ReadKTree F n) : t.evalPoly.vars ⊆ t.leafVars := by
  classical
  induction t with
  | leaf i α β =>
    intro j hj
    have h1 := vars_add_subset (C α * X i) (C β) hj
    rw [vars_C, Finset.union_empty] at h1
    have h2 := vars_mul (C α) (X i) h1
    rw [vars_C, Finset.empty_union] at h2
    exact vars_X_sub_singleton i h2
  | gate op α β l r ihl ihr =>
    cases op with
    | add =>
      intro j hj
      have h1 := vars_add_subset _ (C β) hj
      rw [vars_C, Finset.union_empty] at h1
      have h2 := vars_mul (C α) _ h1
      rw [vars_C, Finset.empty_union] at h2
      rcases Finset.mem_union.mp (vars_add_subset _ _ h2) with hl | hr
      · exact Finset.mem_union_left _ (ihl hl)
      · exact Finset.mem_union_right _ (ihr hr)
    | mul =>
      intro j hj
      have h1 := vars_add_subset _ (C β) hj
      rw [vars_C, Finset.union_empty] at h1
      have h2 := vars_mul (C α) _ h1
      rw [vars_C, Finset.empty_union] at h2
      rcases Finset.mem_union.mp (vars_mul _ _ h2) with hl | hr
      · exact Finset.mem_union_left _ (ihl hl)
      · exact Finset.mem_union_right _ (ihr hr)

/-- A syntactically multilinear `ReadKTree` computes a multilinear polynomial. -/
public theorem ReadKTree.degreeOf_evalPoly_le_one {F : Type u} [CommSemiring F] {n : ℕ}
    {t : ReadKTree F n} (hm : t.IsSyntacticallyMultilinear) (i : Fin n) :
    t.evalPoly.degreeOf i ≤ 1 := by
  classical
  induction t with
  | leaf j α β =>
    refine (degreeOf_add_le i _ _).trans (max_le ?_ (by simp))
    refine (degreeOf_mul_le i _ _).trans ?_
    rw [degreeOf_C, zero_add]
    rcases subsingleton_or_nontrivial F with hsub | hnt
    · have h0 : (X j : MvPolynomial (Fin n) F) = 0 := Subsingleton.elim _ _
      simp [h0]
    · rw [degreeOf_X]; split_ifs <;> omega
  | gate op α β l r ihl ihr =>
    cases op with
    | add =>
      rcases hm with ⟨hml, hmr⟩
      refine (degreeOf_add_le i _ _).trans (max_le ?_ (by simp))
      refine (degreeOf_mul_le i _ _).trans ?_
      rw [degreeOf_C, zero_add]
      exact (degreeOf_add_le i _ _).trans (max_le (ihl hml) (ihr hmr))
    | mul =>
      rcases hm with ⟨hdisj, hml, hmr⟩
      refine (degreeOf_add_le i _ _).trans (max_le ?_ (by simp))
      refine (degreeOf_mul_le i _ _).trans ?_
      rw [degreeOf_C, zero_add]
      refine (degreeOf_mul_le i _ _).trans ?_
      by_cases hil : i ∈ l.leafVars
      · have hir : i ∉ r.leafVars := Finset.disjoint_left.mp hdisj hil
        have hdeg_r : r.evalPoly.degreeOf i = 0 := by
          by_contra hne
          exact hir (r.vars_evalPoly_subset_leafVars (mem_vars_iff_degreeOf_ne_zero.mpr hne))
        rw [hdeg_r, add_zero]
        exact ihl hml
      · have hdeg_l : l.evalPoly.degreeOf i = 0 := by
          by_contra hne
          exact hil (l.vars_evalPoly_subset_leafVars (mem_vars_iff_degreeOf_ne_zero.mpr hne))
        rw [hdeg_l, zero_add]
        exact ihr hmr

/-- An arithmetic formula (either a constant gate `const β` or a binary tree `tree t`). -/
public inductive ReadKFormula (F : Type u) (n : ℕ) : Type u
  | const (β : F) : ReadKFormula F n
  | tree (t : ReadKTree F n) : ReadKFormula F n

/-- The polynomial computed by a `ReadKFormula`. -/
@[expose]
public noncomputable def ReadKFormula.evalPoly {F : Type u} [CommSemiring F] {n : ℕ} :
    ReadKFormula F n → MvPolynomial (Fin n) F
  | .const β => C β
  | .tree t => t.evalPoly

@[simp]
public theorem ReadKFormula.evalPoly_const {F : Type u} [CommSemiring F] {n : ℕ} (β : F) :
    (ReadKFormula.const (n := n) β).evalPoly = C β := rfl

@[simp]
public theorem ReadKFormula.evalPoly_tree {F : Type u} [CommSemiring F] {n : ℕ}
    (t : ReadKTree F n) :
    (ReadKFormula.tree t).evalPoly = t.evalPoly := rfl

/-- Number of occurrences of variable `i` in a `ReadKFormula`. -/
@[expose]
public def ReadKFormula.readCount {F : Type u} {n : ℕ} (i : Fin n) : ReadKFormula F n → ℕ
  | .const _ => 0
  | .tree t => t.readCount i

@[simp]
public theorem ReadKFormula.readCount_const {F : Type u} {n : ℕ} (i : Fin n) (β : F) :
    (ReadKFormula.const (n := n) β).readCount i = 0 := rfl

@[simp]
public theorem ReadKFormula.readCount_tree {F : Type u} {n : ℕ} (i : Fin n) (t : ReadKTree F n) :
    (ReadKFormula.tree t).readCount i = t.readCount i := rfl

/-- A `ReadKFormula` is read-`k` if every variable occurs at most `k` times. -/
public def ReadKFormula.IsReadK {F : Type u} {n : ℕ} (k : ℕ) (f : ReadKFormula F n) : Prop :=
  ∀ i : Fin n, f.readCount i ≤ k

/-- Syntactic multilinearity of a `ReadKFormula`. -/
public def ReadKFormula.IsSyntacticallyMultilinear {F : Type u} {n : ℕ} :
    ReadKFormula F n → Prop
  | .const _ => True
  | .tree t => t.IsSyntacticallyMultilinear

/-- A single variable leaf is syntactically multilinear. -/
public theorem ReadKFormula.isSyntacticallyMultilinear_leaf {F : Type u} {n : ℕ}
    (i : Fin n) (α β : F) :
    (ReadKFormula.tree (.leaf i α β)).IsSyntacticallyMultilinear := trivial

/-- A constant gate is syntactically multilinear. -/
public theorem ReadKFormula.isSyntacticallyMultilinear_const {F : Type u} {n : ℕ} (β : F) :
    (ReadKFormula.const (n := n) β).IsSyntacticallyMultilinear := trivial

/-- Every syntactically multilinear `ReadKFormula` computes a multilinear polynomial. -/
public theorem ReadKFormula.degreeOf_le_one {F : Type u} [CommSemiring F] {n : ℕ}
    {f : ReadKFormula F n} (hm : f.IsSyntacticallyMultilinear) (i : Fin n) :
    f.evalPoly.degreeOf i ≤ 1 := by
  cases f with
  | const β => simp [evalPoly]
  | tree t => exact t.degreeOf_evalPoly_le_one hm i

/-- The class of `n`-variate polynomials computable by a syntactically multilinear read-`k`
formula over `F`. -/
public def multilinearReadKClass (F : Type u) [CommSemiring F] (n k : ℕ) :
    Set (MvPolynomial (Fin n) F) :=
  {p | ∃ f : ReadKFormula F n, f.IsReadK k ∧ f.IsSyntacticallyMultilinear ∧ f.evalPoly = p}

/-- Membership characterization for `multilinearReadKClass`. -/
public theorem mem_multilinearReadKClass_iff {F : Type u} [CommSemiring F] {n k : ℕ}
    {p : MvPolynomial (Fin n) F} :
    p ∈ multilinearReadKClass F n k ↔
      ∃ f : ReadKFormula F n, f.IsReadK k ∧ f.IsSyntacticallyMultilinear ∧ f.evalPoly = p :=
  Iff.rfl

/-- Characterization of `ReadKFormula.IsReadK`. -/
public theorem ReadKFormula.isReadK_iff {F : Type u} {n : ℕ} {k : ℕ} {f : ReadKFormula F n} :
    f.IsReadK k ↔ ∀ i : Fin n, f.readCount i ≤ k :=
  Iff.rfl

/-- Characterization of `ReadKTree.IsSyntacticallyMultilinear` at a `gate`. -/
public theorem ReadKTree.isSyntacticallyMultilinear_gate_add {F : Type u} {n : ℕ}
    {α β : F} {l r : ReadKTree F n} :
    (ReadKTree.gate .add α β l r).IsSyntacticallyMultilinear ↔
      l.IsSyntacticallyMultilinear ∧ r.IsSyntacticallyMultilinear :=
  Iff.rfl

/-- Characterization of `ReadKTree.IsSyntacticallyMultilinear` at a multiplication gate. -/
public theorem ReadKTree.isSyntacticallyMultilinear_gate_mul {F : Type u} {n : ℕ}
    {α β : F} {l r : ReadKTree F n} :
    (ReadKTree.gate .mul α β l r).IsSyntacticallyMultilinear ↔
      Disjoint l.leafVars r.leafVars ∧
        l.IsSyntacticallyMultilinear ∧ r.IsSyntacticallyMultilinear :=
  Iff.rfl

/-- Characterization of `ReadKTree.IsSyntacticallyMultilinear` at a leaf. -/
public theorem ReadKTree.isSyntacticallyMultilinear_leaf {F : Type u} {n : ℕ}
    (i : Fin n) (α β : F) :
    (ReadKTree.leaf i α β).IsSyntacticallyMultilinear :=
  trivial

/-- Characterization of `ReadKFormula.IsSyntacticallyMultilinear` on a tree. -/
public theorem ReadKFormula.isSyntacticallyMultilinear_tree_iff {F : Type u} {n : ℕ}
    {t : ReadKTree F n} :
    (ReadKFormula.tree t).IsSyntacticallyMultilinear ↔ t.IsSyntacticallyMultilinear :=
  Iff.rfl

/-- Characterization of `Depth4Term.IsMultilinear`. -/
public theorem Depth4Term.isMultilinear_iff {F : Type u} [CommSemiring F] {n : ℕ}
    {t : Depth4Term F n} :
    t.IsMultilinear ↔ ∀ i : Fin n, t.evalPoly.degreeOf i ≤ 1 :=
  Iff.rfl

/-- `multilinearReadKClass` is monotone in `k`. -/
public theorem multilinearReadKClass_mono {F : Type u} [CommSemiring F] {n k₁ k₂ : ℕ}
    (hk : k₁ ≤ k₂) :
    multilinearReadKClass F n k₁ ⊆ multilinearReadKClass F n k₂ := by
  rintro p ⟨f, hfk, hfm, rfl⟩
  exact ⟨f, fun i ↦ (hfk i).trans hk, hfm, rfl⟩

/-- Parameterless skeleton of a `ReadKTree` (capturing the graph and variable labels, without
fixing the scalar constants at each node). -/
public inductive ReadKTreeSkeleton (n : ℕ) : Type
  | leaf (i : Fin n) : ReadKTreeSkeleton n
  | gate (op : GateKind) (left right : ReadKTreeSkeleton n) : ReadKTreeSkeleton n

/-- Number of scalar constants `(α, β)` required to instantiate a `ReadKTreeSkeleton` (two per
node). -/
@[expose]
public def ReadKTreeSkeleton.numConstants {n : ℕ} : ReadKTreeSkeleton n → ℕ
  | .leaf _ => 2
  | .gate _ l r => 2 + l.numConstants + r.numConstants

@[simp]
public theorem ReadKTreeSkeleton.numConstants_leaf {n : ℕ} (i : Fin n) :
    (ReadKTreeSkeleton.leaf i).numConstants = 2 := rfl

@[simp]
public theorem ReadKTreeSkeleton.numConstants_gate {n : ℕ}
    (op : GateKind) (l r : ReadKTreeSkeleton n) :
    (ReadKTreeSkeleton.gate op l r).numConstants = 2 + l.numConstants + r.numConstants := rfl

/-- Leaf variable set of a `ReadKTreeSkeleton`. -/
@[expose]
public def ReadKTreeSkeleton.leafVars {n : ℕ} : ReadKTreeSkeleton n → Finset (Fin n)
  | .leaf i => {i}
  | .gate _ l r => l.leafVars ∪ r.leafVars

@[simp]
public theorem ReadKTreeSkeleton.leafVars_leaf {n : ℕ} (i : Fin n) :
    (ReadKTreeSkeleton.leaf i).leafVars = {i} := rfl

@[simp]
public theorem ReadKTreeSkeleton.leafVars_gate {n : ℕ}
    (op : GateKind) (l r : ReadKTreeSkeleton n) :
    (ReadKTreeSkeleton.gate op l r).leafVars = l.leafVars ∪ r.leafVars := rfl

/-- Read count of variable `i` in a `ReadKTreeSkeleton`. -/
@[expose]
public def ReadKTreeSkeleton.readCount {n : ℕ} (i : Fin n) : ReadKTreeSkeleton n → ℕ
  | .leaf j => if j = i then 1 else 0
  | .gate _ l r => l.readCount i + r.readCount i

@[simp]
public theorem ReadKTreeSkeleton.readCount_leaf {n : ℕ} (i j : Fin n) :
    (ReadKTreeSkeleton.leaf j).readCount i = if j = i then 1 else 0 := rfl

@[simp]
public theorem ReadKTreeSkeleton.readCount_gate {n : ℕ}
    (i : Fin n) (op : GateKind) (l r : ReadKTreeSkeleton n) :
    (ReadKTreeSkeleton.gate op l r).readCount i = l.readCount i + r.readCount i := rfl

/-- Total leaf count of a `ReadKTreeSkeleton`. -/
@[expose]
public def ReadKTreeSkeleton.leafCount {n : ℕ} : ReadKTreeSkeleton n → ℕ
  | .leaf _ => 1
  | .gate _ l r => l.leafCount + r.leafCount

@[simp]
public theorem ReadKTreeSkeleton.leafCount_leaf {n : ℕ} (i : Fin n) :
    (ReadKTreeSkeleton.leaf i).leafCount = 1 := rfl

@[simp]
public theorem ReadKTreeSkeleton.leafCount_gate {n : ℕ}
    (op : GateKind) (l r : ReadKTreeSkeleton n) :
    (ReadKTreeSkeleton.gate op l r).leafCount = l.leafCount + r.leafCount := rfl

/-- Syntactic multilinearity of a `ReadKTreeSkeleton`. -/
public def ReadKTreeSkeleton.IsSyntacticallyMultilinear {n : ℕ} : ReadKTreeSkeleton n → Prop
  | .leaf _ => True
  | .gate .add l r => l.IsSyntacticallyMultilinear ∧ r.IsSyntacticallyMultilinear
  | .gate .mul l r =>
      Disjoint l.leafVars r.leafVars ∧
        l.IsSyntacticallyMultilinear ∧ r.IsSyntacticallyMultilinear

/-- Instantiate a `ReadKTreeSkeleton` with a vector of field constants. -/
@[expose]
public def ReadKTreeSkeleton.instantiate {F : Type u} {n : ℕ} :
    (s : ReadKTreeSkeleton n) → (Fin s.numConstants → F) → ReadKTree F n
  | .leaf i, c => .leaf i (c ⟨0, by simp [numConstants]⟩) (c ⟨1, by simp [numConstants]⟩)
  | .gate op l r, c =>
      .gate op (c ⟨0, by simp [numConstants]⟩)
        (c ⟨1, by simp only [numConstants]; omega⟩)
        (l.instantiate fun j ↦ c ⟨2 + j.1, by simp only [numConstants]; omega⟩)
        (r.instantiate fun j ↦ c ⟨2 + l.numConstants + j.1, by simp only [numConstants]; omega⟩)

@[simp]
public theorem ReadKTreeSkeleton.instantiate_leaf {F : Type u} {n : ℕ} (i : Fin n)
    (c : Fin (ReadKTreeSkeleton.leaf i).numConstants → F) :
    (ReadKTreeSkeleton.leaf i).instantiate c =
      .leaf i (c ⟨0, by simp⟩) (c ⟨1, by simp⟩) := rfl

@[simp]
public theorem ReadKTreeSkeleton.instantiate_gate {F : Type u} {n : ℕ}
    (op : GateKind) (l r : ReadKTreeSkeleton n)
    (c : Fin (ReadKTreeSkeleton.gate op l r).numConstants → F) :
    (ReadKTreeSkeleton.gate op l r).instantiate c =
      .gate op (c ⟨0, by simp [numConstants]⟩)
        (c ⟨1, by simp only [numConstants]; omega⟩)
        (l.instantiate fun j ↦ c ⟨2 + j.1, by simp only [numConstants]; omega⟩)
        (r.instantiate fun j ↦ c ⟨2 + l.numConstants + j.1, by simp only [numConstants]; omega⟩) :=
  rfl

/-- `numConstants` of a `ReadKTreeSkeleton` equals `4 * leafCount - 2`. -/
public theorem ReadKTreeSkeleton.numConstants_add_two {n : ℕ} (s : ReadKTreeSkeleton n) :
    s.numConstants + 2 = 4 * s.leafCount := by
  induction s with
  | leaf _ => simp [numConstants, leafCount]
  | gate _ l r ihl ihr =>
    simp only [numConstants, leafCount]
    omega

/-- Sum of read counts in a `ReadKTreeSkeleton` equals `leafCount`. -/
public theorem ReadKTreeSkeleton.sum_readCount {n : ℕ} (s : ReadKTreeSkeleton n) :
    ∑ i : Fin n, s.readCount i = s.leafCount := by
  induction s with
  | leaf j => simp [readCount, leafCount]
  | gate _ l r ihl ihr =>
    simp only [readCount, leafCount, Finset.sum_add_distrib, ihl, ihr]

/-- Parameterless skeleton of a `ReadKFormula`. -/
public inductive ReadKSkeleton (n : ℕ) : Type
  | const : ReadKSkeleton n
  | tree (s : ReadKTreeSkeleton n) : ReadKSkeleton n

/-- Number of field constants needed to instantiate a `ReadKSkeleton`. -/
@[expose]
public def ReadKSkeleton.numConstants {n : ℕ} : ReadKSkeleton n → ℕ
  | .const => 1
  | .tree s => s.numConstants

@[simp]
public theorem ReadKSkeleton.numConstants_const {n : ℕ} :
    (ReadKSkeleton.const (n := n)).numConstants = 1 := rfl

@[simp]
public theorem ReadKSkeleton.numConstants_tree {n : ℕ} (s : ReadKTreeSkeleton n) :
    (ReadKSkeleton.tree s).numConstants = s.numConstants := rfl

/-- A `ReadKSkeleton` is read-`k` if every variable occurs at most `k` times. -/
public def ReadKSkeleton.IsReadK {n : ℕ} (k : ℕ) : ReadKSkeleton n → Prop
  | .const => True
  | .tree s => ∀ i : Fin n, s.readCount i ≤ k

/-- Syntactic multilinearity of a `ReadKSkeleton`. -/
public def ReadKSkeleton.IsSyntacticallyMultilinear {n : ℕ} : ReadKSkeleton n → Prop
  | .const => True
  | .tree s => s.IsSyntacticallyMultilinear

/-- Instantiate a `ReadKSkeleton` with field constants `c`. -/
@[expose]
public def ReadKSkeleton.instantiate {F : Type u} {n : ℕ} :
    (S : ReadKSkeleton n) → (Fin S.numConstants → F) → ReadKFormula F n
  | .const, c => .const (c ⟨0, by simp [numConstants]⟩)
  | .tree s, c => .tree (s.instantiate c)

@[simp]
public theorem ReadKSkeleton.instantiate_const {F : Type u} {n : ℕ}
    (c : Fin (ReadKSkeleton.const (n := n)).numConstants → F) :
    (ReadKSkeleton.const (n := n)).instantiate c = .const (c ⟨0, by simp [numConstants]⟩) := rfl

@[simp]
public theorem ReadKSkeleton.instantiate_tree {F : Type u} {n : ℕ}
    (s : ReadKTreeSkeleton n) (c : Fin (ReadKSkeleton.tree s).numConstants → F) :
    (ReadKSkeleton.tree s).instantiate c = .tree (s.instantiate c) := rfl

/-- Every read-`k` skeleton on `n` variables uses at most `4 * n * k + 1` constants. -/
public theorem ReadKSkeleton.numConstants_le {n k : ℕ} {S : ReadKSkeleton n}
    (hk : S.IsReadK k) : S.numConstants ≤ 4 * n * k + 1 := by
  cases S with
  | const => simp [numConstants]
  | tree s =>
    have hsum : s.leafCount ≤ n * k := by
      rw [← s.sum_readCount]
      calc ∑ i : Fin n, s.readCount i
          ≤ ∑ _i : Fin n, k := Finset.sum_le_sum fun i _ ↦ hk i
        _ = n * k := by simp
    have hnc := s.numConstants_add_two
    have h4 : 4 * s.leafCount ≤ 4 * n * k := by
      calc 4 * s.leafCount ≤ 4 * (n * k) := Nat.mul_le_mul_left 4 hsum
        _ = 4 * n * k := (Nat.mul_assoc 4 n k).symm
    simp only [numConstants]
    omega

/-- A constant skeleton is read-`k` for every `k`. -/
public theorem ReadKSkeleton.isReadK_const {n k : ℕ} :
    (ReadKSkeleton.const (n := n)).IsReadK k :=
  trivial

/-- A constant skeleton is syntactically multilinear. -/
public theorem ReadKSkeleton.isSyntacticallyMultilinear_const {n : ℕ} :
    (ReadKSkeleton.const (n := n)).IsSyntacticallyMultilinear :=
  trivial

/-- Characterization of `ReadKSkeleton.IsReadK` on a tree skeleton. -/
public theorem ReadKSkeleton.isReadK_tree_iff {n k : ℕ} {s : ReadKTreeSkeleton n} :
    (ReadKSkeleton.tree s).IsReadK k ↔ ∀ i : Fin n, s.readCount i ≤ k :=
  Iff.rfl

/-- Characterization of `ReadKSkeleton.IsSyntacticallyMultilinear` on a tree skeleton. -/
public theorem ReadKSkeleton.isSyntacticallyMultilinear_tree_iff {n : ℕ}
    {s : ReadKTreeSkeleton n} :
    (ReadKSkeleton.tree s).IsSyntacticallyMultilinear ↔ s.IsSyntacticallyMultilinear :=
  Iff.rfl

/-- Characterization of `ReadKTreeSkeleton.IsSyntacticallyMultilinear` at a multiplication gate. -/
public theorem ReadKTreeSkeleton.isSyntacticallyMultilinear_gate_mul {n : ℕ}
    {l r : ReadKTreeSkeleton n} :
    (ReadKTreeSkeleton.gate .mul l r).IsSyntacticallyMultilinear ↔
      Disjoint l.leafVars r.leafVars ∧
        l.IsSyntacticallyMultilinear ∧ r.IsSyntacticallyMultilinear :=
  Iff.rfl

/-- Characterization of `ReadKTreeSkeleton.IsSyntacticallyMultilinear` at an addition gate. -/
public theorem ReadKTreeSkeleton.isSyntacticallyMultilinear_gate_add {n : ℕ}
    {l r : ReadKTreeSkeleton n} :
    (ReadKTreeSkeleton.gate .add l r).IsSyntacticallyMultilinear ↔
      l.IsSyntacticallyMultilinear ∧ r.IsSyntacticallyMultilinear :=
  Iff.rfl

/-- Characterization of `ReadKTreeSkeleton.IsSyntacticallyMultilinear` at a leaf. -/
public theorem ReadKTreeSkeleton.isSyntacticallyMultilinear_leaf {n : ℕ} (i : Fin n) :
    (ReadKTreeSkeleton.leaf i).IsSyntacticallyMultilinear :=
  trivial

end ReadK

/-! ### 4. Algebraic Decision Trees over a Field -/

section AlgDecisionTree

/-- An algebraic expression over `F` in `m` field input variables, built from constants, inputs,
and field operations `+`, `-`, `*`, `/`. -/
public inductive AlgExpr (F : Type u) (m : ℕ) : Type u
  | const (a : F) : AlgExpr F m
  | var (i : Fin m) : AlgExpr F m
  | add (e₁ e₂ : AlgExpr F m) : AlgExpr F m
  | sub (e₁ e₂ : AlgExpr F m) : AlgExpr F m
  | mul (e₁ e₂ : AlgExpr F m) : AlgExpr F m
  | div (e₁ e₂ : AlgExpr F m) : AlgExpr F m

/-- Evaluate an `AlgExpr` on field inputs `c : Fin m → F`. -/
@[expose]
public def AlgExpr.eval {F : Type u} [Field F] {m : ℕ} (c : Fin m → F) : AlgExpr F m → F
  | .const a => a
  | .var i => c i
  | .add e₁ e₂ => e₁.eval c + e₂.eval c
  | .sub e₁ e₂ => e₁.eval c - e₂.eval c
  | .mul e₁ e₂ => e₁.eval c * e₂.eval c
  | .div e₁ e₂ => e₁.eval c / e₂.eval c

@[simp]
public theorem AlgExpr.eval_const {F : Type u} [Field F] {m : ℕ} (c : Fin m → F) (a : F) :
    (AlgExpr.const a).eval c = a := rfl

@[simp]
public theorem AlgExpr.eval_var {F : Type u} [Field F] {m : ℕ} (c : Fin m → F) (i : Fin m) :
    (AlgExpr.var i).eval c = c i := rfl

@[simp]
public theorem AlgExpr.eval_add {F : Type u} [Field F] {m : ℕ} (c : Fin m → F)
    (e₁ e₂ : AlgExpr F m) :
    (AlgExpr.add e₁ e₂).eval c = e₁.eval c + e₂.eval c := rfl

@[simp]
public theorem AlgExpr.eval_sub {F : Type u} [Field F] {m : ℕ} (c : Fin m → F)
    (e₁ e₂ : AlgExpr F m) :
    (AlgExpr.sub e₁ e₂).eval c = e₁.eval c - e₂.eval c := rfl

@[simp]
public theorem AlgExpr.eval_mul {F : Type u} [Field F] {m : ℕ} (c : Fin m → F)
    (e₁ e₂ : AlgExpr F m) :
    (AlgExpr.mul e₁ e₂).eval c = e₁.eval c * e₂.eval c := rfl

@[simp]
public theorem AlgExpr.eval_div {F : Type u} [Field F] {m : ℕ} (c : Fin m → F)
    (e₁ e₂ : AlgExpr F m) :
    (AlgExpr.div e₁ e₂).eval c = e₁.eval c / e₂.eval c := rfl

/-- Number of field arithmetic operations in an `AlgExpr`. -/
@[expose]
public def AlgExpr.opCount {F : Type u} {m : ℕ} : AlgExpr F m → ℕ
  | .const _ => 0
  | .var _ => 0
  | .add e₁ e₂ => 1 + e₁.opCount + e₂.opCount
  | .sub e₁ e₂ => 1 + e₁.opCount + e₂.opCount
  | .mul e₁ e₂ => 1 + e₁.opCount + e₂.opCount
  | .div e₁ e₂ => 1 + e₁.opCount + e₂.opCount

@[simp]
public theorem AlgExpr.opCount_const {F : Type u} {m : ℕ} (a : F) :
    (AlgExpr.const (m := m) a).opCount = 0 := rfl

@[simp]
public theorem AlgExpr.opCount_var {F : Type u} {m : ℕ} (i : Fin m) :
    (AlgExpr.var (F := F) i).opCount = 0 := rfl

@[simp]
public theorem AlgExpr.opCount_add {F : Type u} {m : ℕ} (e₁ e₂ : AlgExpr F m) :
    (AlgExpr.add e₁ e₂).opCount = 1 + e₁.opCount + e₂.opCount := rfl

@[simp]
public theorem AlgExpr.opCount_sub {F : Type u} {m : ℕ} (e₁ e₂ : AlgExpr F m) :
    (AlgExpr.sub e₁ e₂).opCount = 1 + e₁.opCount + e₂.opCount := rfl

@[simp]
public theorem AlgExpr.opCount_mul {F : Type u} {m : ℕ} (e₁ e₂ : AlgExpr F m) :
    (AlgExpr.mul e₁ e₂).opCount = 1 + e₁.opCount + e₂.opCount := rfl

@[simp]
public theorem AlgExpr.opCount_div {F : Type u} {m : ℕ} (e₁ e₂ : AlgExpr F m) :
    (AlgExpr.div e₁ e₂).opCount = 1 + e₁.opCount + e₂.opCount := rfl

/-- A finite algebraic decision tree over `F` taking `m` field inputs and returning `α`: each
internal node evaluates an algebraic expression `e` and branches on whether `e.eval c = 0`. -/
public inductive AlgDecisionTree (F : Type u) (m : ℕ) (α : Type*) : Type _
  | leaf (out : α) : AlgDecisionTree F m α
  | branch (test : AlgExpr F m) (onZero onNonZero : AlgDecisionTree F m α) :
      AlgDecisionTree F m α

/-- Execute an `AlgDecisionTree` on field inputs `c : Fin m → F`. -/
@[expose]
public noncomputable def AlgDecisionTree.eval {F : Type u} [Field F] {m : ℕ} {α : Type*}
    (c : Fin m → F) : AlgDecisionTree F m α → α
  | .leaf out => out
  | .branch e t₀ t₁ => by
      classical
      exact if e.eval c = 0 then t₀.eval c else t₁.eval c

@[simp]
public theorem AlgDecisionTree.eval_leaf {F : Type u} [Field F] {m : ℕ} {α : Type*}
    (c : Fin m → F) (out : α) :
    (AlgDecisionTree.leaf (F := F) (m := m) out).eval c = out := rfl

@[simp]
public theorem AlgDecisionTree.eval_branch {F : Type u} [Field F] {m : ℕ} {α : Type*}
    (c : Fin m → F) (e : AlgExpr F m) (t₀ t₁ : AlgDecisionTree F m α) :
    (AlgDecisionTree.branch e t₀ t₁).eval c =
      by classical exact if e.eval c = 0 then t₀.eval c else t₁.eval c := rfl

/-- Worst-case algebraic operation and zero-test cost (`depth`) along any path of an
`AlgDecisionTree`. -/
@[expose]
public def AlgDecisionTree.depth {F : Type u} {m : ℕ} {α : Type*} : AlgDecisionTree F m α → ℕ
  | .leaf _ => 0
  | .branch e t₀ t₁ => 1 + e.opCount + max t₀.depth t₁.depth

@[simp]
public theorem AlgDecisionTree.depth_leaf {F : Type u} {m : ℕ} {α : Type*} (out : α) :
    (AlgDecisionTree.leaf (F := F) (m := m) out).depth = 0 := rfl

@[simp]
public theorem AlgDecisionTree.depth_branch {F : Type u} {m : ℕ} {α : Type*}
    (e : AlgExpr F m) (t₀ t₁ : AlgDecisionTree F m α) :
    (AlgDecisionTree.branch e t₀ t₁).depth = 1 + e.opCount + max t₀.depth t₁.depth := rfl

end AlgDecisionTree

/-! ### 5. Non-Degenerate Positive and Negative Carrier Witnesses (Standard Lean Axioms) -/

section CarrierWitnesses

/-- Positive witness: `x₀ * x₁ + x₂` lies in `sigmaPiSigmaClass ℚ 3 2 2`. -/
private theorem exists_nondegenerate_sigmaPiSigma :
    ((X 0 * X 1 + X 2 : MvPolynomial (Fin 3) ℚ)) ∈ sigmaPiSigmaClass ℚ 3 2 2 := by
  let L0 : AffineForm ℚ 3 := ⟨fun i ↦ if i = 0 then 1 else 0, 0⟩
  let L1 : AffineForm ℚ 3 := ⟨fun i ↦ if i = 1 then 1 else 0, 0⟩
  let L2 : AffineForm ℚ 3 := ⟨fun i ↦ if i = 2 then 1 else 0, 0⟩
  refine ⟨⟨[⟨1, [L0, L1]⟩, ⟨1, [L2]⟩]⟩, by decide, by decide, ?_⟩
  simp [Depth3Circuit.evalPoly, Depth3Term.evalPoly, AffineForm.evalPoly, L0, L1, L2]

/-- Negative sharpness witness: `x₀ * x₁` is not in `sigmaPiSigmaClass ℚ 2 1 1`. -/
private theorem not_mem_sigmaPiSigma_deg_one :
    ((X 0 * X 1 : MvPolynomial (Fin 2) ℚ)) ∉ sigmaPiSigmaClass ℚ 2 1 1 := by
  rintro ⟨C, _, hdeg, heval⟩
  have htd : (X 0 * X 1 : MvPolynomial (Fin 2) ℚ).totalDegree ≤ 1 := by
    rw [← heval]; exact C.totalDegree_le.trans hdeg
  have h2 : (X 0 * X 1 : MvPolynomial (Fin 2) ℚ).totalDegree = 2 := by
    rw [show (X 0 * X 1 : MvPolynomial (Fin 2) ℚ) =
      monomial (Finsupp.single 0 1 + Finsupp.single 1 1) 1 by
        simp [monomial_eq]]
    rw [totalDegree_monomial _ one_ne_zero]
    simp [Finsupp.sum_add_index']
  omega

/-- Negative sharpness witness: `X 0 ^ 2` is not in `multilinearDepth4Class ℚ 1 1 10` since its
degree in `X 0` is `2 > 1`. -/
private theorem not_mem_multilinearDepth4_sq :
    ((X 0 ^ 2 : MvPolynomial (Fin 1) ℚ)) ∉ multilinearDepth4Class ℚ 1 1 10 := by
  rintro ⟨C, _, _, heval⟩
  have h1 := C.degreeOf_le_one 0
  rw [heval] at h1
  have h2 : (X 0 ^ 2 : MvPolynomial (Fin 1) ℚ).degreeOf 0 = 2 := by
    simp [degreeOf_X_self_pow]
  omega

/-- Positive witness: `x₀ * (x₁ + x₂)` lies in `multilinearReadKClass ℚ 3 1`. -/
private theorem exists_nondegenerate_multilinearReadK :
    ((X 0 * (X 1 + X 2) : MvPolynomial (Fin 3) ℚ)) ∈ multilinearReadKClass ℚ 3 1 := by
  let t : ReadKTree ℚ 3 :=
    .gate .mul 1 0 (.leaf 0 1 0) (.gate .add 1 0 (.leaf 1 1 0) (.leaf 2 1 0))
  refine ⟨.tree t, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> decide
  · simp [ReadKFormula.IsSyntacticallyMultilinear, ReadKTree.IsSyntacticallyMultilinear,
      ReadKTree.leafVars, t]
  · simp [ReadKFormula.evalPoly, ReadKTree.evalPoly, t]

/-- Negative sharpness witness: `X 0 ^ 2` is not in `multilinearReadKClass ℚ 1 2`. -/
private theorem not_mem_multilinearReadK_sq :
    ((X 0 ^ 2 : MvPolynomial (Fin 1) ℚ)) ∉ multilinearReadKClass ℚ 1 2 := by
  rintro ⟨f, _, hm, heval⟩
  have h1 := f.degreeOf_le_one hm 0
  rw [heval] at h1
  have h2 : (X 0 ^ 2 : MvPolynomial (Fin 1) ℚ).degreeOf 0 = 2 := by
    simp [degreeOf_X_self_pow]
  omega

/-- Positive witness: an explicit depth-2 algebraic decision tree deciding whether a 1-variable
affine leaf `c₀ * x + c₁` computes the zero polynomial over any field `F`. -/
private theorem exists_algDecisionTree_leaf_zero (F : Type u) [Field F] :
    ∃ T : AlgDecisionTree F 2 Bool,
      (∀ c : Fin 2 → F,
        T.eval c = by
          classical
          exact decide (((ReadKTreeSkeleton.leaf (n := 1) 0).instantiate c).evalPoly = 0)) ∧
      T.depth = 2 := by
  let T : AlgDecisionTree F 2 Bool :=
    .branch (.var 0) (.branch (.var 1) (.leaf true) (.leaf false)) (.leaf false)
  refine ⟨T, ?_, rfl⟩
  intro c
  classical
  have hinst : ((ReadKTreeSkeleton.leaf (n := 1) 0).instantiate c).evalPoly =
      C (c 0) * X 0 + C (c 1) := rfl
  have heq : (C (c 0) * X 0 + C (c 1) : MvPolynomial (Fin 1) F) = 0 ↔
      c 0 = 0 ∧ c 1 = 0 := by
    constructor
    · intro h
      have h1 : eval (fun _ : Fin 1 ↦ (0 : F)) (C (c 0) * X 0 + C (c 1)) = 0 := by
        rw [h, map_zero]
      have h2 : eval (fun _ : Fin 1 ↦ (1 : F)) (C (c 0) * X 0 + C (c 1)) = 0 := by
        rw [h, map_zero]
      simp only [map_add, map_mul, eval_C, eval_X, mul_zero, zero_add, mul_one] at h1 h2
      rw [h1, add_zero] at h2
      exact ⟨h2, h1⟩
    · rintro ⟨h0, h1⟩; simp [h0, h1]
  rw [hinst]
  simp only [T, AlgDecisionTree.eval, AlgExpr.eval]
  by_cases h0 : c 0 = 0
  · by_cases h1 : c 1 = 0
    · simp [h0, h1]
    · simp [h0, h1]
  · simp [h0, heq]

end CarrierWitnesses

end PaperLib.ArithmeticCircuit
