module

public import PaperLib.Optimization.IntegerProgramming.BooleanQuadric.Defs
public import PaperLib.Optimization.IntegerProgramming.BooleanQuadric.Relaxations

import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Padberg Triangle and Boros--Hammer Quadric Inequalities

Defines the four Padberg triangle inequalities and the integer-weighted Boros--Hammer inequality
family on the lifted Boolean quadric space, proves their validity on $\mathrm{BQP}_n$ and
$\mathrm{QPB}_n$, characterizes tight binary vectors of Boros--Hammer inequalities, and realizes
twice every off-diagonal McCormick and Padberg triangle inequality as a Boros--Hammer inequality.

## Main definitions

- **Unordered index pairs and Padberg triangle inequalities**:
  `PaperLib.Optimization.BooleanQuadric.pairIdxOfNe`,
  `PaperLib.Optimization.BooleanQuadric.triangleIneq1`,
  `PaperLib.Optimization.BooleanQuadric.triangleIneq2`,
  `PaperLib.Optimization.BooleanQuadric.triangleIneq3`,
  `PaperLib.Optimization.BooleanQuadric.triangleIneq4`.
- **Boros--Hammer inequalities and family**:
  `PaperLib.Optimization.BooleanQuadric.borosHammerIneq`,
  `PaperLib.Optimization.BooleanQuadric.borosHammerFamily`.

## Main results

- `PaperLib.Optimization.BooleanQuadric.pairIdxOfNe_of_lt`,
  `PaperLib.Optimization.BooleanQuadric.pairIdxOfNe_of_gt`,
  `PaperLib.Optimization.BooleanQuadric.pairIdxOfNe_symm`,
  `PaperLib.Optimization.BooleanQuadric.pairIdxOfNe_eq_iff`,
  `PaperLib.Optimization.BooleanQuadric.pairIdxOfNe_mul`,
  `PaperLib.Optimization.BooleanQuadric.isSymm_apply_pairIdxOfNe`: unordered pair API.
- `PaperLib.Optimization.BooleanQuadric.validQPB_triangleIneq1`,
  `PaperLib.Optimization.BooleanQuadric.validQPB_triangleIneq2`,
  `PaperLib.Optimization.BooleanQuadric.validQPB_triangleIneq3`,
  `PaperLib.Optimization.BooleanQuadric.validQPB_triangleIneq4`,
  `PaperLib.Optimization.BooleanQuadric.validBQP_triangleIneq1`,
  `PaperLib.Optimization.BooleanQuadric.validBQP_triangleIneq2`,
  `PaperLib.Optimization.BooleanQuadric.validBQP_triangleIneq3`,
  `PaperLib.Optimization.BooleanQuadric.validBQP_triangleIneq4`: validity of the four Padberg
  triangle inequalities on $\mathrm{QPB}_n$ and $\mathrm{BQP}_n$.
- `PaperLib.Optimization.BooleanQuadric.borosHammerIneq_evalVec_binary`,
  `PaperLib.Optimization.BooleanQuadric.borosHammerIneq_evalVec_eq_zero_iff_of_binary`,
  `PaperLib.Optimization.BooleanQuadric.validBQP_borosHammerIneq`,
  `PaperLib.Optimization.BooleanQuadric.validQPB_borosHammerIneq`: binary quadratic identity,
  tight-vertex characterization, and validity of Boros--Hammer inequalities.
- `PaperLib.Optimization.BooleanQuadric.two_smul_mcCormickNonneg`,
  `PaperLib.Optimization.BooleanQuadric.two_smul_mcCormickLeLeft`,
  `PaperLib.Optimization.BooleanQuadric.two_smul_mcCormickLeRight`,
  `PaperLib.Optimization.BooleanQuadric.two_smul_mcCormickGeSumSubOne`,
  `PaperLib.Optimization.BooleanQuadric.two_smul_triangleIneq1`,
  `PaperLib.Optimization.BooleanQuadric.two_smul_triangleIneq2`,
  `PaperLib.Optimization.BooleanQuadric.two_smul_triangleIneq3`,
  `PaperLib.Optimization.BooleanQuadric.two_smul_triangleIneq4`,
  `PaperLib.Optimization.BooleanQuadric.isConicImpliedBy_borosHammerFamily_mcCormickNonneg`,
  `PaperLib.Optimization.BooleanQuadric.isConicImpliedBy_borosHammerFamily_mcCormickLeLeft`,
  `PaperLib.Optimization.BooleanQuadric.isConicImpliedBy_borosHammerFamily_mcCormickLeRight`,
  `PaperLib.Optimization.BooleanQuadric.isConicImpliedBy_borosHammerFamily_mcCormickGeSumSubOne`,
  `PaperLib.Optimization.BooleanQuadric.isConicImpliedBy_borosHammerFamily_triangleIneq1`,
  `PaperLib.Optimization.BooleanQuadric.isConicImpliedBy_borosHammerFamily_triangleIneq2`,
  `PaperLib.Optimization.BooleanQuadric.isConicImpliedBy_borosHammerFamily_triangleIneq3`,
  `PaperLib.Optimization.BooleanQuadric.isConicImpliedBy_borosHammerFamily_triangleIneq4`:
  Boros--Hammer realizations and conic implication of McCormick and triangle cuts.

## References

- M. Padberg, *The boolean quadric polytope: Some characteristics, facets and relatives*,
  Mathematical Programming 45 (1989), 139–172, `doi:10.1007/bf01589101`.
- E. Boros and P. L. Hammer, *Cut-Polytopes, Boolean Quadric Polytopes and Nonnegative Quadratic
  Pseudo-Boolean Functions*, Mathematics of Operations Research 18 (1993), 245–253,
  `doi:10.1287/moor.18.1.245`.
- M. M. Deza and M. Laurent, *Geometry of Cuts and Metrics*, Springer, 1997,
  `doi:10.1007/978-3-642-04295-9`.
- M. Conforti, G. Cornuéjols, and G. Zambelli, *Integer Programming*, Springer, 2014,
  `doi:10.1007/978-3-319-11008-0`.
-/

public section

namespace PaperLib.Optimization.BooleanQuadric

private lemma sum_pairIdx_pi_single_mul {n : ℕ} (q : PairIdx n) (c : ℝ) (f : PairIdx n → ℝ) :
    ∑ r : PairIdx n, (Pi.single q c : PairIdx n → ℝ) r * f r = c * f q := by
  classical
  simp [Pi.single_apply]

private lemma sum_fin_pi_single_mul {n : ℕ} (i : Fin n) (c : ℝ) (f : Fin n → ℝ) :
    ∑ r : Fin n, (Pi.single i c : Fin n → ℝ) r * f r = c * f i := by
  classical
  simp [Pi.single_apply]

private lemma sum_prod_symm_eq {n : ℕ} (f : Fin n → Fin n → ℝ)
    (hf : ∀ i j, f j i = f i j) :
    ∑ i : Fin n, ∑ j : Fin n, f i j =
      (∑ q : PairIdx n, 2 * f q.fst q.snd) + ∑ i : Fin n, f i i := by
  rw [← Fintype.sum_prod_type (f := fun x : Fin n × Fin n ↦ f x.1 x.2)]
  have hsplit := (Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin n × Fin n))
    (fun x ↦ x.1 = x.2) (fun x ↦ f x.1 x.2)).symm
  have hdiag :
      ∑ x ∈ Finset.univ.filter (fun x : Fin n × Fin n ↦ x.1 = x.2), f x.1 x.2 =
        ∑ i : Fin n, f i i :=
    (Finset.sum_bij (fun (i : Fin n) _ ↦ (i, i)) (fun _ _ ↦ by simp)
      (fun _ _ _ _ h ↦ congrArg Prod.fst h)
      (fun x hx ↦ by
        rw [Finset.mem_filter] at hx
        exact ⟨x.1, Finset.mem_univ _, Prod.ext rfl hx.2⟩)
      (fun _ _ ↦ rfl)).symm
  have hoff := (Finset.sum_filter_add_sum_filter_not
    (Finset.univ.filter (fun x : Fin n × Fin n ↦ x.1 ≠ x.2))
    (fun x ↦ x.1 < x.2) (fun x ↦ f x.1 x.2)).symm
  have hlt :
      ∑ x ∈ (Finset.univ.filter (fun x : Fin n × Fin n ↦ x.1 ≠ x.2)).filter
          (fun x ↦ x.1 < x.2), f x.1 x.2 = ∑ q : PairIdx n, f q.fst q.snd :=
    Finset.sum_bij
      (fun x hx ↦ ⟨x.1, x.2, by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
        exact hx.2⟩)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h ↦ congrArg (fun q ↦ (q.fst, q.snd)) h)
      (fun q _ ↦ ⟨(q.fst, q.snd), by simp [q.lt, ne_of_lt q.lt], PairIdx.ext rfl rfl⟩)
      (fun _ _ ↦ rfl)
  have hgt :
      ∑ x ∈ (Finset.univ.filter (fun x : Fin n × Fin n ↦ x.1 ≠ x.2)).filter
          (fun x ↦ ¬ x.1 < x.2), f x.1 x.2 = ∑ q : PairIdx n, f q.fst q.snd :=
    Finset.sum_bij
      (fun x hx ↦ ⟨x.2, x.1, by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hx
        exact lt_of_le_of_ne hx.2 hx.1.symm⟩)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h ↦
        have hp := congrArg (fun q ↦ (q.fst, q.snd)) h
        Prod.ext (congrArg Prod.snd hp) (congrArg Prod.fst hp))
      (fun q _ ↦ ⟨(q.snd, q.fst), by simp [ne_of_gt q.lt, le_of_lt q.lt], PairIdx.ext rfl rfl⟩)
      (fun x _ ↦ (hf x.1 x.2).symm)
  have hmul2 : (∑ q : PairIdx n, f q.fst q.snd) + (∑ q : PairIdx n, f q.fst q.snd) =
      ∑ q : PairIdx n, 2 * f q.fst q.snd := by rw [← two_mul, Finset.mul_sum]
  rw [hsplit, hdiag, hoff, hlt, hgt, hmul2, add_comm]

/-! ### 1. Padberg triangle inequalities -/

/-- Canonical strictly ordered pair in `PairIdx n` representing the unordered pair `{a, b}` for
distinct `a ≠ b` in `Fin n`. -/
@[expose] def pairIdxOfNe {n : ℕ} {a b : Fin n} (hab : a ≠ b) : PairIdx n :=
  if h : a < b then ⟨a, b, h⟩ else ⟨b, a, lt_of_le_of_ne (not_lt.mp h) hab.symm⟩

/-- Value of `pairIdxOfNe` when `a < b`. -/
theorem pairIdxOfNe_of_lt {n : ℕ} {a b : Fin n} (hab : a < b) :
    pairIdxOfNe hab.ne = ⟨a, b, hab⟩ := by
  simp [pairIdxOfNe, hab]

/-- Value of `pairIdxOfNe` when `b < a`. -/
theorem pairIdxOfNe_of_gt {n : ℕ} {a b : Fin n} (hab : b < a) :
    pairIdxOfNe hab.ne' = ⟨b, a, hab⟩ := by
  simp [pairIdxOfNe, not_lt_of_gt hab]

/-- Symmetry of `pairIdxOfNe` under swapping `a` and `b`. -/
theorem pairIdxOfNe_symm {n : ℕ} {a b : Fin n} (hab : a ≠ b) :
    pairIdxOfNe hab.symm = pairIdxOfNe hab := by
  rcases lt_or_gt_of_ne hab with h | h <;> simp [pairIdxOfNe, h, not_lt_of_gt h]

/-- Equality of two `pairIdxOfNe` values holds if and only if they represent the same unordered
pair `{a, b} = {c, d}`. -/
theorem pairIdxOfNe_eq_iff {n : ℕ} {a b c d : Fin n} (hab : a ≠ b) (hcd : c ≠ d) :
    pairIdxOfNe hab = pairIdxOfNe hcd ↔ (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  rcases lt_or_gt_of_ne hab with h1 | h1 <;> rcases lt_or_gt_of_ne hcd with h2 | h2
  · rw [pairIdxOfNe_of_lt h1, pairIdxOfNe_of_lt h2, PairIdx.mk.injEq]
    exact ⟨Or.inl, fun h ↦ h.elim id fun ⟨rfl, rfl⟩ ↦ absurd (lt_trans h1 h2) (lt_irrefl _)⟩
  · rw [pairIdxOfNe_of_lt h1, pairIdxOfNe_of_gt h2, PairIdx.mk.injEq]
    exact ⟨fun ⟨ha, hb⟩ ↦ Or.inr ⟨ha, hb⟩,
      fun h ↦ h.elim (fun ⟨rfl, rfl⟩ ↦ absurd (lt_trans h1 h2) (lt_irrefl _)) id⟩
  · rw [pairIdxOfNe_of_gt h1, pairIdxOfNe_of_lt h2, PairIdx.mk.injEq]
    exact ⟨fun ⟨hb, ha⟩ ↦ Or.inr ⟨ha, hb⟩,
      fun h ↦ h.elim (fun ⟨rfl, rfl⟩ ↦ absurd (lt_trans h1 h2) (lt_irrefl _))
        fun ⟨ha, hb⟩ ↦ ⟨hb, ha⟩⟩
  · rw [pairIdxOfNe_of_gt h1, pairIdxOfNe_of_gt h2, PairIdx.mk.injEq]
    exact ⟨fun ⟨hb, ha⟩ ↦ Or.inl ⟨ha, hb⟩,
      fun h ↦ h.elim (fun ⟨ha, hb⟩ ↦ ⟨hb, ha⟩)
        fun ⟨rfl, rfl⟩ ↦ absurd (lt_trans h1 h2) (lt_irrefl _)⟩

@[simp]
theorem pairIdxOfNe_mul {n : ℕ} (x : Fin n → ℝ) {a b : Fin n} (hab : a ≠ b) :
    x (pairIdxOfNe hab).fst * x (pairIdxOfNe hab).snd = x a * x b := by
  rcases lt_or_gt_of_ne hab with h | h
  · simp [pairIdxOfNe, h]
  · simp [pairIdxOfNe, not_lt_of_gt h, mul_comm]

/-- A symmetric matrix evaluates identically on `((pairIdxOfNe hab).fst, (pairIdxOfNe hab).snd)`
and `(a, b)`. -/
theorem isSymm_apply_pairIdxOfNe {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.IsSymm)
    {a b : Fin n} (hab : a ≠ b) :
    M (pairIdxOfNe hab).fst (pairIdxOfNe hab).snd = M a b := by
  rcases lt_or_gt_of_ne hab with h | h
  · simp [pairIdxOfNe, h]
  · simp [pairIdxOfNe, not_lt_of_gt h, hM.apply a b]

/-- First Padberg triangle inequality $y_{\{i,j\}} - y_{\{i,k\}} - y_{\{j,k\}} + x_k \ge 0$ for
pairwise distinct indices `i, j, k`. -/
@[expose] def triangleIneq1 {n : ℕ} {i j k : Fin n} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    BQPIneq n where
  lin := Pi.single k 1
  quad := Pi.single (pairIdxOfNe hij) 1 - Pi.single (pairIdxOfNe hik) 1 -
    Pi.single (pairIdxOfNe hjk) 1
  const := 0

@[simp]
theorem triangleIneq1_lin {n : ℕ} {i j k : Fin n} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    (triangleIneq1 hij hik hjk).lin = Pi.single k 1 := rfl

@[simp]
theorem triangleIneq1_quad {n : ℕ} {i j k : Fin n} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    (triangleIneq1 hij hik hjk).quad =
      Pi.single (pairIdxOfNe hij) 1 - Pi.single (pairIdxOfNe hik) 1 -
        Pi.single (pairIdxOfNe hjk) 1 := rfl

@[simp]
theorem triangleIneq1_const {n : ℕ} {i j k : Fin n} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    (triangleIneq1 hij hik hjk).const = 0 := rfl

/-- Second Padberg triangle inequality $y_{\{i,k\}} - y_{\{i,j\}} - y_{\{j,k\}} + x_j \ge 0$ for
pairwise distinct indices `i, j, k`. -/
@[expose] def triangleIneq2 {n : ℕ} {i j k : Fin n} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    BQPIneq n where
  lin := Pi.single j 1
  quad := Pi.single (pairIdxOfNe hik) 1 - Pi.single (pairIdxOfNe hij) 1 -
    Pi.single (pairIdxOfNe hjk) 1
  const := 0

@[simp]
theorem triangleIneq2_lin {n : ℕ} {i j k : Fin n} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    (triangleIneq2 hij hik hjk).lin = Pi.single j 1 := rfl

@[simp]
theorem triangleIneq2_quad {n : ℕ} {i j k : Fin n} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    (triangleIneq2 hij hik hjk).quad =
      Pi.single (pairIdxOfNe hik) 1 - Pi.single (pairIdxOfNe hij) 1 -
        Pi.single (pairIdxOfNe hjk) 1 := rfl

@[simp]
theorem triangleIneq2_const {n : ℕ} {i j k : Fin n} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    (triangleIneq2 hij hik hjk).const = 0 := rfl

/-- Third Padberg triangle inequality $y_{\{j,k\}} - y_{\{i,j\}} - y_{\{i,k\}} + x_i \ge 0$ for
pairwise distinct indices `i, j, k`. -/
@[expose] def triangleIneq3 {n : ℕ} {i j k : Fin n} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    BQPIneq n where
  lin := Pi.single i 1
  quad := Pi.single (pairIdxOfNe hjk) 1 - Pi.single (pairIdxOfNe hij) 1 -
    Pi.single (pairIdxOfNe hik) 1
  const := 0

@[simp]
theorem triangleIneq3_lin {n : ℕ} {i j k : Fin n} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    (triangleIneq3 hij hik hjk).lin = Pi.single i 1 := rfl

@[simp]
theorem triangleIneq3_quad {n : ℕ} {i j k : Fin n} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    (triangleIneq3 hij hik hjk).quad =
      Pi.single (pairIdxOfNe hjk) 1 - Pi.single (pairIdxOfNe hij) 1 -
        Pi.single (pairIdxOfNe hik) 1 := rfl

@[simp]
theorem triangleIneq3_const {n : ℕ} {i j k : Fin n} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    (triangleIneq3 hij hik hjk).const = 0 := rfl

/-- Fourth (inhomogeneous) Padberg triangle inequality
$y_{\{i,j\}} + y_{\{i,k\}} + y_{\{j,k\}} - x_i - x_j - x_k + 1 \ge 0$ for pairwise distinct
indices `i, j, k`. -/
@[expose] def triangleIneq4 {n : ℕ} {i j k : Fin n} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    BQPIneq n where
  lin := -(Pi.single i 1 + Pi.single j 1 + Pi.single k 1)
  quad := Pi.single (pairIdxOfNe hij) 1 + Pi.single (pairIdxOfNe hik) 1 +
    Pi.single (pairIdxOfNe hjk) 1
  const := 1

@[simp]
theorem triangleIneq4_lin {n : ℕ} {i j k : Fin n} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    (triangleIneq4 hij hik hjk).lin = -(Pi.single i 1 + Pi.single j 1 + Pi.single k 1) := rfl

@[simp]
theorem triangleIneq4_quad {n : ℕ} {i j k : Fin n} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    (triangleIneq4 hij hik hjk).quad =
      Pi.single (pairIdxOfNe hij) 1 + Pi.single (pairIdxOfNe hik) 1 +
        Pi.single (pairIdxOfNe hjk) 1 := rfl

@[simp]
theorem triangleIneq4_const {n : ℕ} {i j k : Fin n} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    (triangleIneq4 hij hik hjk).const = 1 := rfl

private lemma triangleIneq2_eq_triangleIneq1 {n : ℕ} {i j k : Fin n} (hij : i ≠ j) (hik : i ≠ k)
    (hjk : j ≠ k) :
    triangleIneq2 hij hik hjk = triangleIneq1 hik hij hjk.symm := by
  dsimp only [triangleIneq1, triangleIneq2]
  rw [pairIdxOfNe_symm hjk]

private lemma triangleIneq3_eq_triangleIneq1 {n : ℕ} {i j k : Fin n} (hij : i ≠ j) (hik : i ≠ k)
    (hjk : j ≠ k) :
    triangleIneq3 hij hik hjk = triangleIneq1 hjk hij.symm hik.symm := by
  dsimp only [triangleIneq1, triangleIneq3]
  rw [pairIdxOfNe_symm hij, pairIdxOfNe_symm hik]

@[simp]
theorem triangleIneq1_evalBQP {n : ℕ} {i j k : Fin n} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (p : BQPPoint n) :
    (triangleIneq1 hij hik hjk).evalBQP p =
      p.2 (pairIdxOfNe hij) - p.2 (pairIdxOfNe hik) - p.2 (pairIdxOfNe hjk) + p.1 k := by
  rw [BQPIneq.evalBQP_def]
  simp only [triangleIneq1_lin, triangleIneq1_quad, triangleIneq1_const, Pi.sub_apply, sub_mul,
    Finset.sum_sub_distrib, sum_pairIdx_pi_single_mul, sum_fin_pi_single_mul, one_mul, add_zero]

/-- Evaluation of `triangleIneq1` on a symmetric `QPBPoint n`. -/
theorem triangleIneq1_evalQPB_of_isSymm {n : ℕ} {i j k : Fin n} (hij : i ≠ j) (hik : i ≠ k)
    (hjk : j ≠ k) {p : QPBPoint n} (hsym : p.2.IsSymm) :
    (triangleIneq1 hij hik hjk).evalQPB p = p.2 i j - p.2 i k - p.2 j k + p.1 k := by
  rw [← BQPIneq.evalBQP_qpbToBQP, triangleIneq1_evalBQP]
  simp [isSymm_apply_pairIdxOfNe hsym]

@[simp]
theorem triangleIneq1_evalVec {n : ℕ} {i j k : Fin n} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (x : Fin n → ℝ) :
    (triangleIneq1 hij hik hjk).evalVec x = x i * x j - x i * x k - x j * x k + x k := by
  rw [← BQPIneq.evalQPB_qpbLift,
    triangleIneq1_evalQPB_of_isSymm hij hik hjk (isSymm_qpbLift_snd x)]
  simp [qpbLift_fst, qpbLift_snd]

@[simp]
theorem triangleIneq2_evalBQP {n : ℕ} {i j k : Fin n} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (p : BQPPoint n) :
    (triangleIneq2 hij hik hjk).evalBQP p =
      p.2 (pairIdxOfNe hik) - p.2 (pairIdxOfNe hij) - p.2 (pairIdxOfNe hjk) + p.1 j := by
  rw [triangleIneq2_eq_triangleIneq1, triangleIneq1_evalBQP, pairIdxOfNe_symm hjk]

/-- Evaluation of `triangleIneq2` on a symmetric `QPBPoint n`. -/
theorem triangleIneq2_evalQPB_of_isSymm {n : ℕ} {i j k : Fin n} (hij : i ≠ j) (hik : i ≠ k)
    (hjk : j ≠ k) {p : QPBPoint n} (hsym : p.2.IsSymm) :
    (triangleIneq2 hij hik hjk).evalQPB p = p.2 i k - p.2 i j - p.2 j k + p.1 j := by
  rw [triangleIneq2_eq_triangleIneq1, triangleIneq1_evalQPB_of_isSymm hik hij hjk.symm hsym,
    hsym.apply j k]

@[simp]
theorem triangleIneq2_evalVec {n : ℕ} {i j k : Fin n} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (x : Fin n → ℝ) :
    (triangleIneq2 hij hik hjk).evalVec x = x i * x k - x i * x j - x j * x k + x j := by
  rw [triangleIneq2_eq_triangleIneq1, triangleIneq1_evalVec]
  ring

@[simp]
theorem triangleIneq3_evalBQP {n : ℕ} {i j k : Fin n} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (p : BQPPoint n) :
    (triangleIneq3 hij hik hjk).evalBQP p =
      p.2 (pairIdxOfNe hjk) - p.2 (pairIdxOfNe hij) - p.2 (pairIdxOfNe hik) + p.1 i := by
  rw [triangleIneq3_eq_triangleIneq1, triangleIneq1_evalBQP, pairIdxOfNe_symm hij,
    pairIdxOfNe_symm hik]

/-- Evaluation of `triangleIneq3` on a symmetric `QPBPoint n`. -/
theorem triangleIneq3_evalQPB_of_isSymm {n : ℕ} {i j k : Fin n} (hij : i ≠ j) (hik : i ≠ k)
    (hjk : j ≠ k) {p : QPBPoint n} (hsym : p.2.IsSymm) :
    (triangleIneq3 hij hik hjk).evalQPB p = p.2 j k - p.2 i j - p.2 i k + p.1 i := by
  rw [triangleIneq3_eq_triangleIneq1,
    triangleIneq1_evalQPB_of_isSymm hjk hij.symm hik.symm hsym, hsym.apply i j, hsym.apply i k]

@[simp]
theorem triangleIneq3_evalVec {n : ℕ} {i j k : Fin n} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (x : Fin n → ℝ) :
    (triangleIneq3 hij hik hjk).evalVec x = x j * x k - x i * x j - x i * x k + x i := by
  rw [triangleIneq3_eq_triangleIneq1, triangleIneq1_evalVec]
  ring

@[simp]
theorem triangleIneq4_evalBQP {n : ℕ} {i j k : Fin n} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (p : BQPPoint n) :
    (triangleIneq4 hij hik hjk).evalBQP p =
      p.2 (pairIdxOfNe hij) + p.2 (pairIdxOfNe hik) + p.2 (pairIdxOfNe hjk) -
        p.1 i - p.1 j - p.1 k + 1 := by
  rw [BQPIneq.evalBQP_def]
  simp only [triangleIneq4_lin, triangleIneq4_quad, triangleIneq4_const, Pi.neg_apply,
    Pi.add_apply, neg_add_rev, neg_mul, add_mul, Finset.sum_add_distrib, Finset.sum_neg_distrib,
    sum_pairIdx_pi_single_mul, sum_fin_pi_single_mul, one_mul]
  ring

/-- Evaluation of `triangleIneq4` on a symmetric `QPBPoint n`. -/
theorem triangleIneq4_evalQPB_of_isSymm {n : ℕ} {i j k : Fin n} (hij : i ≠ j) (hik : i ≠ k)
    (hjk : j ≠ k) {p : QPBPoint n} (hsym : p.2.IsSymm) :
    (triangleIneq4 hij hik hjk).evalQPB p =
      p.2 i j + p.2 i k + p.2 j k - p.1 i - p.1 j - p.1 k + 1 := by
  rw [← BQPIneq.evalBQP_qpbToBQP, triangleIneq4_evalBQP]
  simp [isSymm_apply_pairIdxOfNe hsym]

@[simp]
theorem triangleIneq4_evalVec {n : ℕ} {i j k : Fin n} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (x : Fin n → ℝ) :
    (triangleIneq4 hij hik hjk).evalVec x =
      x i * x j + x i * x k + x j * x k - x i - x j - x k + 1 := by
  rw [← BQPIneq.evalQPB_qpbLift,
    triangleIneq4_evalQPB_of_isSymm hij hik hjk (isSymm_qpbLift_snd x)]
  simp [qpbLift_fst, qpbLift_snd]

/-- `triangleIneq1 hij hik hjk` is valid on $\mathrm{QPB}_n$. -/
theorem validQPB_triangleIneq1 {n : ℕ} {i j k : Fin n} (hij : i ≠ j) (hik : i ≠ k)
    (hjk : j ≠ k) : (triangleIneq1 hij hik hjk).ValidQPB := by
  rw [validQPB_iff_forall_box]
  intro x hx
  rw [triangleIneq1_evalVec]
  have h1 : 0 ≤ (1 - x k) * (x i * x j) :=
    mul_nonneg (sub_nonneg.mpr (hx k).2) (mul_nonneg (hx i).1 (hx j).1)
  have h2 : 0 ≤ x k * ((1 - x i) * (1 - x j)) :=
    mul_nonneg (hx k).1 (mul_nonneg (sub_nonneg.mpr (hx i).2) (sub_nonneg.mpr (hx j).2))
  linarith

/-- `triangleIneq2 hij hik hjk` is valid on $\mathrm{QPB}_n$. -/
theorem validQPB_triangleIneq2 {n : ℕ} {i j k : Fin n} (hij : i ≠ j) (hik : i ≠ k)
    (hjk : j ≠ k) : (triangleIneq2 hij hik hjk).ValidQPB := by
  rw [triangleIneq2_eq_triangleIneq1]
  exact validQPB_triangleIneq1 hik hij hjk.symm

/-- `triangleIneq3 hij hik hjk` is valid on $\mathrm{QPB}_n$. -/
theorem validQPB_triangleIneq3 {n : ℕ} {i j k : Fin n} (hij : i ≠ j) (hik : i ≠ k)
    (hjk : j ≠ k) : (triangleIneq3 hij hik hjk).ValidQPB := by
  rw [triangleIneq3_eq_triangleIneq1]
  exact validQPB_triangleIneq1 hjk hij.symm hik.symm

/-- `triangleIneq4 hij hik hjk` is valid on $\mathrm{QPB}_n$. -/
theorem validQPB_triangleIneq4 {n : ℕ} {i j k : Fin n} (hij : i ≠ j) (hik : i ≠ k)
    (hjk : j ≠ k) : (triangleIneq4 hij hik hjk).ValidQPB := by
  rw [validQPB_iff_forall_box]
  intro x hx
  rw [triangleIneq4_evalVec]
  have h1 : 0 ≤ (1 - x i) * (1 - x j) * (1 - x k) :=
    mul_nonneg (mul_nonneg (sub_nonneg.mpr (hx i).2) (sub_nonneg.mpr (hx j).2))
      (sub_nonneg.mpr (hx k).2)
  have h2 : 0 ≤ x i * x j * x k :=
    mul_nonneg (mul_nonneg (hx i).1 (hx j).1) (hx k).1
  linarith

/-- `triangleIneq1 hij hik hjk` is valid on $\mathrm{BQP}_n$. -/
theorem validBQP_triangleIneq1 {n : ℕ} {i j k : Fin n} (hij : i ≠ j) (hik : i ≠ k)
    (hjk : j ≠ k) : (triangleIneq1 hij hik hjk).ValidBQP :=
  validBQP_of_validQPB _ (validQPB_triangleIneq1 hij hik hjk)

/-- `triangleIneq2 hij hik hjk` is valid on $\mathrm{BQP}_n$. -/
theorem validBQP_triangleIneq2 {n : ℕ} {i j k : Fin n} (hij : i ≠ j) (hik : i ≠ k)
    (hjk : j ≠ k) : (triangleIneq2 hij hik hjk).ValidBQP :=
  validBQP_of_validQPB _ (validQPB_triangleIneq2 hij hik hjk)

/-- `triangleIneq3 hij hik hjk` is valid on $\mathrm{BQP}_n$. -/
theorem validBQP_triangleIneq3 {n : ℕ} {i j k : Fin n} (hij : i ≠ j) (hik : i ≠ k)
    (hjk : j ≠ k) : (triangleIneq3 hij hik hjk).ValidBQP :=
  validBQP_of_validQPB _ (validQPB_triangleIneq3 hij hik hjk)

/-- `triangleIneq4 hij hik hjk` is valid on $\mathrm{BQP}_n$. -/
theorem validBQP_triangleIneq4 {n : ℕ} {i j k : Fin n} (hij : i ≠ j) (hik : i ≠ k)
    (hjk : j ≠ k) : (triangleIneq4 hij hik hjk).ValidBQP :=
  validBQP_of_validQPB _ (validQPB_triangleIneq4 hij hik hjk)

/-! ### 2. Boros--Hammer inequalities and specialization to McCormick and triangle cuts -/

/-- The Boros--Hammer inequality parameterized by `w₀ : ℤ` and `w : Fin n → ℤ`:
$\sum_{i < j} 2 w_i w_j y_{ij} + \sum_i w_i (w_i + 2 w_0 - 1) x_i + w_0 (w_0 - 1) \ge 0$. -/
@[expose] def borosHammerIneq {n : ℕ} (w₀ : ℤ) (w : Fin n → ℤ) : BQPIneq n where
  lin := fun i ↦ ((w i * (w i + 2 * w₀ - 1) : ℤ) : ℝ)
  quad := fun q ↦ ((2 * w q.fst * w q.snd : ℤ) : ℝ)
  const := ((w₀ * (w₀ - 1) : ℤ) : ℝ)

@[simp]
theorem borosHammerIneq_lin {n : ℕ} (w₀ : ℤ) (w : Fin n → ℤ) (i : Fin n) :
    (borosHammerIneq w₀ w).lin i = ((w i * (w i + 2 * w₀ - 1) : ℤ) : ℝ) := rfl

@[simp]
theorem borosHammerIneq_quad {n : ℕ} (w₀ : ℤ) (w : Fin n → ℤ) (q : PairIdx n) :
    (borosHammerIneq w₀ w).quad q = ((2 * w q.fst * w q.snd : ℤ) : ℝ) := rfl

@[simp]
theorem borosHammerIneq_const {n : ℕ} (w₀ : ℤ) (w : Fin n → ℤ) :
    (borosHammerIneq w₀ w).const = ((w₀ * (w₀ - 1) : ℤ) : ℝ) := rfl

/-- The family of all Boros--Hammer inequalities on `BQPIneq n`. -/
def borosHammerFamily (n : ℕ) : Set (BQPIneq n) :=
  {I | ∃ (w₀ : ℤ) (w : Fin n → ℤ), I = borosHammerIneq w₀ w}

/-- Definitional formula for `borosHammerFamily`. -/
theorem borosHammerFamily_def (n : ℕ) :
    borosHammerFamily n = {I | ∃ (w₀ : ℤ) (w : Fin n → ℤ), I = borosHammerIneq w₀ w} := by rfl

/-- Membership characterization for `borosHammerFamily`. -/
theorem mem_borosHammerFamily_iff {n : ℕ} {I : BQPIneq n} :
    I ∈ borosHammerFamily n ↔ ∃ (w₀ : ℤ) (w : Fin n → ℤ), I = borosHammerIneq w₀ w := by
  rfl

/-- Every Boros--Hammer inequality `borosHammerIneq w₀ w` belongs to `borosHammerFamily n`. -/
theorem borosHammerIneq_mem_borosHammerFamily {n : ℕ} (w₀ : ℤ) (w : Fin n → ℤ) :
    borosHammerIneq w₀ w ∈ borosHammerFamily n :=
  ⟨w₀, w, rfl⟩

/-- Binary quadratic identity for `borosHammerIneq w₀ w`: on any `x` with `IsBinaryVec x`,
the Boros--Hammer evaluation equals `(S + w₀ - 1) * (S + w₀)` where `S = ∑ i, w_i x_i`. -/
theorem borosHammerIneq_evalVec_binary {n : ℕ} (w₀ : ℤ) (w : Fin n → ℤ) {x : Fin n → ℝ}
    (hx : IsBinaryVec x) :
    (borosHammerIneq w₀ w).evalVec x =
      ((∑ i, (w i : ℝ) * x i) + (w₀ : ℝ) - 1) * ((∑ i, (w i : ℝ) * x i) + (w₀ : ℝ)) := by
  let S : ℝ := ∑ i : Fin n, (w i : ℝ) * x i
  have hS_sq :
      S ^ 2 =
        (∑ q : PairIdx n, 2 * ((w q.fst : ℝ) * x q.fst) * ((w q.snd : ℝ) * x q.snd)) +
          ∑ i : Fin n, ((w i : ℝ) * x i) ^ 2 := by
    have hsplit := sum_prod_symm_eq (fun i j ↦ ((w i : ℝ) * x i) * ((w j : ℝ) * x j))
      fun i j ↦ mul_comm _ _
    calc
      S ^ 2 = ∑ i : Fin n, ∑ j : Fin n, ((w i : ℝ) * x i) * ((w j : ℝ) * x j) := by
        rw [sq, Finset.sum_mul_sum]
      _ = (∑ q : PairIdx n, 2 * (((w q.fst : ℝ) * x q.fst) * ((w q.snd : ℝ) * x q.snd))) +
            ∑ i : Fin n, ((w i : ℝ) * x i) * ((w i : ℝ) * x i) := hsplit
      _ = (∑ q : PairIdx n, 2 * ((w q.fst : ℝ) * x q.fst) * ((w q.snd : ℝ) * x q.snd)) +
            ∑ i : Fin n, ((w i : ℝ) * x i) ^ 2 := by
        congr 1
        · exact Finset.sum_congr rfl fun q _ ↦ by ring
        · exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hdiag : ∑ i : Fin n, ((w i : ℝ) * x i) ^ 2 = ∑ i : Fin n, (w i : ℝ) ^ 2 * x i :=
    Finset.sum_congr rfl fun i _ ↦ by rw [mul_pow, hx.sq_eq i]
  have hquad :
      ∑ q : PairIdx n, (borosHammerIneq w₀ w).quad q * (x q.fst * x q.snd) =
        ∑ q : PairIdx n, 2 * ((w q.fst : ℝ) * x q.fst) * ((w q.snd : ℝ) * x q.snd) :=
    Finset.sum_congr rfl fun q _ ↦ by
      simp only [borosHammerIneq_quad, Int.cast_mul, Int.cast_ofNat]; ring
  have hlin :
      ∑ i : Fin n, (borosHammerIneq w₀ w).lin i * x i =
        (∑ i : Fin n, (w i : ℝ) ^ 2 * x i) + (2 * (w₀ : ℝ) - 1) * S := by
    rw [show (2 * (w₀ : ℝ) - 1) * S = ∑ i : Fin n, (2 * (w₀ : ℝ) - 1) * ((w i : ℝ) * x i) from
      Finset.mul_sum .., ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [borosHammerIneq_lin, Int.cast_mul, Int.cast_sub, Int.cast_add, Int.cast_ofNat,
      Int.cast_one]
    ring
  rw [BQPIneq.evalVec_def, hquad, hlin, borosHammerIneq_const, ← hdiag, ← add_assoc, ← hS_sq]
  push_cast
  ring

/-- On a binary vector `x`, `borosHammerIneq w₀ w` is tight (`evalVec x = 0`) if and only if
`∑ i, w_i x_i + w₀` equals `0` or `1`. -/
theorem borosHammerIneq_evalVec_eq_zero_iff_of_binary {n : ℕ} (w₀ : ℤ) (w : Fin n → ℤ)
    {x : Fin n → ℝ} (hx : IsBinaryVec x) :
    (borosHammerIneq w₀ w).evalVec x = 0 ↔
      (∑ i, (w i : ℝ) * x i) + (w₀ : ℝ) = 0 ∨ (∑ i, (w i : ℝ) * x i) + (w₀ : ℝ) = 1 := by
  rw [borosHammerIneq_evalVec_binary w₀ w hx, mul_eq_zero, sub_eq_zero]
  exact or_comm

/-- Every Boros--Hammer inequality `borosHammerIneq w₀ w` is valid on $\mathrm{BQP}_n$. -/
theorem validBQP_borosHammerIneq {n : ℕ} (w₀ : ℤ) (w : Fin n → ℤ) :
    (borosHammerIneq w₀ w).ValidBQP := by
  classical
  rw [validBQP_iff_forall_binary]
  intro x hx
  rw [borosHammerIneq_evalVec_binary w₀ w hx]
  let z : Fin n → ℤ := fun i ↦ if x i = 1 then 1 else 0
  have hzx : ∀ i, x i = (z i : ℝ) := fun i ↦ by
    rcases (isBinaryVec_def x ▸ hx) i with h | h <;> simp [z, h]
  let s : ℤ := (∑ i : Fin n, w i * z i) + w₀
  have hs_real : (∑ i : Fin n, (w i : ℝ) * x i) + (w₀ : ℝ) = (s : ℝ) := by
    simp only [s, Int.cast_add, Int.cast_sum, Int.cast_mul]
    congr 1
    exact Finset.sum_congr rfl fun i _ ↦ by rw [hzx i]
  rw [hs_real]
  have hs_int : 0 ≤ (s - 1) * s := by rcases le_or_gt s 0 with hs | hs <;> nlinarith
  have hs_cast : (((s - 1) * s : ℤ) : ℝ) = ((s : ℝ) - 1) * (s : ℝ) := by push_cast; ring
  rw [← hs_cast]
  exact_mod_cast hs_int

private lemma evalVec_update_convex {n : ℕ} (I : BQPIneq n) (x : Fin n → ℝ) (j : Fin n) :
    I.evalVec x =
      (1 - x j) * I.evalVec (Function.update x j 0) +
        x j * I.evalVec (Function.update x j 1) := by
  classical
  have hlin :
      ∑ i : Fin n, I.lin i * x i =
        (1 - x j) * (∑ i : Fin n, I.lin i * Function.update x j 0 i) +
          x j * (∑ i : Fin n, I.lin i * Function.update x j 1 i) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hi : i = j
    · subst hi; simp [Function.update_self]; ring
    · simp only [Function.update_of_ne hi]; ring
  have hquad :
      ∑ q : PairIdx n, I.quad q * (x q.fst * x q.snd) =
        (1 - x j) *
            (∑ q : PairIdx n,
              I.quad q * (Function.update x j 0 q.fst * Function.update x j 0 q.snd)) +
          x j *
            (∑ q : PairIdx n,
              I.quad q * (Function.update x j 1 q.fst * Function.update x j 1 q.snd)) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    have hne : q.fst ≠ q.snd := ne_of_lt q.lt
    by_cases h1 : q.fst = j
    · have h2 : q.snd ≠ j := h1 ▸ hne.symm
      simp only [h1, Function.update_self, Function.update_of_ne h2]
      ring
    · by_cases h2 : q.snd = j
      · simp only [h2, Function.update_self, Function.update_of_ne h1]
        ring
      · simp only [Function.update_of_ne h1, Function.update_of_ne h2]
        ring
  simp only [BQPIneq.evalVec_def]
  rw [hlin, hquad]
  ring

private lemma validQPB_of_forall_binary_evalVec {n : ℕ} (I : BQPIneq n)
    (hbin : ∀ x : Fin n → ℝ, IsBinaryVec x → 0 ≤ I.evalVec x) : I.ValidQPB := by
  rw [validQPB_iff_forall_box]
  have hind : ∀ k : ℕ, ∀ x : Fin n → ℝ,
      (∀ i, x i ∈ Set.Icc (0 : ℝ) 1) →
      (∀ i : Fin n, k ≤ i.1 → x i = 0 ∨ x i = 1) →
      0 ≤ I.evalVec x := by
    intro k
    induction k with
    | zero =>
      exact fun x _ hk ↦ hbin x (by rw [isBinaryVec_def]; exact fun i ↦ hk i (Nat.zero_le i.1))
    | succ k ih =>
      intro x hx hk
      by_cases hkn : k < n
      · let j : Fin n := ⟨k, hkn⟩
        have hx0 : ∀ i, Function.update x j 0 i ∈ Set.Icc (0 : ℝ) 1 := fun i ↦ by
          by_cases hij : i = j
          · subst hij; simp
          · simpa [Function.update_of_ne hij] using hx i
        have hx1 : ∀ i, Function.update x j 1 i ∈ Set.Icc (0 : ℝ) 1 := fun i ↦ by
          by_cases hij : i = j
          · subst hij; simp
          · simpa [Function.update_of_ne hij] using hx i
        have hk0 : ∀ i : Fin n, k ≤ i.1 →
            Function.update x j 0 i = 0 ∨ Function.update x j 0 i = 1 := fun i hi ↦ by
          by_cases hij : i = j
          · subst hij; left; simp
          · rw [Function.update_of_ne hij]
            exact hk i (Nat.succ_le_of_lt (lt_of_le_of_ne hi fun heq ↦ hij (Fin.ext heq.symm)))
        have hk1 : ∀ i : Fin n, k ≤ i.1 →
            Function.update x j 1 i = 0 ∨ Function.update x j 1 i = 1 := fun i hi ↦ by
          by_cases hij : i = j
          · subst hij; right; simp
          · rw [Function.update_of_ne hij]
            exact hk i (Nat.succ_le_of_lt (lt_of_le_of_ne hi fun heq ↦ hij (Fin.ext heq.symm)))
        rw [evalVec_update_convex I x j]
        exact add_nonneg (mul_nonneg (sub_nonneg.mpr (hx j).2) (ih _ hx0 hk0))
          (mul_nonneg (hx j).1 (ih _ hx1 hk1))
      · exact ih x hx fun i hi ↦ hk i (by omega)
  exact fun x hx ↦ hind n x hx fun i hi ↦ absurd i.2 (not_lt.mpr hi)

/-- Every Boros--Hammer inequality `borosHammerIneq w₀ w` is valid on $\mathrm{QPB}_n$. -/
theorem validQPB_borosHammerIneq {n : ℕ} (w₀ : ℤ) (w : Fin n → ℤ) :
    (borosHammerIneq w₀ w).ValidQPB :=
  validQPB_of_forall_binary_evalVec _ fun x hx ↦
    (validBQP_iff_forall_binary _).mp (validBQP_borosHammerIneq w₀ w) x hx

private lemma two_smul_eq_borosHammer_of_two_vars {n : ℕ} (I : BQPIneq n) (w₀ : ℤ)
    (w : Fin n → ℤ) (q : PairIdx n)
    (hlin_other : ∀ r : Fin n, r ≠ q.fst → r ≠ q.snd → I.lin r = 0 ∧ w r = 0)
    (hquad_other : ∀ r : PairIdx n, r ≠ q → I.quad r = 0)
    (hlin_fst : 2 * I.lin q.fst = ((w q.fst * (w q.fst + 2 * w₀ - 1) : ℤ) : ℝ))
    (hlin_snd : 2 * I.lin q.snd = ((w q.snd * (w q.snd + 2 * w₀ - 1) : ℤ) : ℝ))
    (hquad_q : 2 * I.quad q = ((2 * w q.fst * w q.snd : ℤ) : ℝ))
    (hconst : 2 * I.const = ((w₀ * (w₀ - 1) : ℤ) : ℝ)) :
    (2 : ℝ) • I = borosHammerIneq w₀ w := by
  ext r
  · simp only [BQPIneq.smul_lin, Pi.smul_apply, smul_eq_mul, borosHammerIneq_lin]
    by_cases h1 : r = q.fst
    · subst h1; exact hlin_fst
    · by_cases h2 : r = q.snd
      · subst h2; exact hlin_snd
      · obtain ⟨hIr, hwr⟩ := hlin_other r h1 h2; simp [hIr, hwr]
  · simp only [BQPIneq.smul_quad, Pi.smul_apply, smul_eq_mul, borosHammerIneq_quad]
    by_cases hrq : r = q
    · subst hrq; exact hquad_q
    · have hzero : w r.fst = 0 ∨ w r.snd = 0 := by
        by_contra hnz; push Not at hnz
        have hm1 : r.fst = q.fst ∨ r.fst = q.snd := by
          by_contra hm; push Not at hm; exact hnz.1 (hlin_other r.fst hm.1 hm.2).2
        have hm2 : r.snd = q.fst ∨ r.snd = q.snd := by
          by_contra hm; push Not at hm; exact hnz.2 (hlin_other r.snd hm.1 hm.2).2
        rcases hm1 with h1 | h1 <;> rcases hm2 with h2 | h2
        · exact absurd (h1.trans h2.symm) (ne_of_lt r.lt)
        · exact hrq (PairIdx.ext h1 h2)
        · exact absurd (lt_trans r.lt (h2.symm ▸ h1.symm ▸ q.lt)) (lt_irrefl _)
        · exact absurd (h1.trans h2.symm) (ne_of_lt r.lt)
      rcases hzero with hw | hw <;> simp [hquad_other r hrq, hw]
  · simpa [BQPIneq.smul_const, borosHammerIneq_const] using hconst

private lemma pairIdxOfNe_mul_int {n : ℕ} (w : Fin n → ℤ) {a b : Fin n} (hab : a ≠ b) :
    w (pairIdxOfNe hab).fst * w (pairIdxOfNe hab).snd = w a * w b := by
  rcases lt_or_gt_of_ne hab with h | h
  · simp [pairIdxOfNe, h]
  · simp [pairIdxOfNe, not_lt_of_gt h, mul_comm]

private lemma two_smul_eq_borosHammer_of_three_vars {n : ℕ} (I : BQPIneq n) (w₀ : ℤ)
    (w : Fin n → ℤ) {i j k : Fin n} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hlin_other : ∀ r : Fin n, r ≠ i → r ≠ j → r ≠ k → I.lin r = 0 ∧ w r = 0)
    (hquad_other : ∀ r : PairIdx n,
      r ≠ pairIdxOfNe hij → r ≠ pairIdxOfNe hik → r ≠ pairIdxOfNe hjk → I.quad r = 0)
    (hlin_i : 2 * I.lin i = ((w i * (w i + 2 * w₀ - 1) : ℤ) : ℝ))
    (hlin_j : 2 * I.lin j = ((w j * (w j + 2 * w₀ - 1) : ℤ) : ℝ))
    (hlin_k : 2 * I.lin k = ((w k * (w k + 2 * w₀ - 1) : ℤ) : ℝ))
    (hquad_ij : 2 * I.quad (pairIdxOfNe hij) = ((2 * w i * w j : ℤ) : ℝ))
    (hquad_ik : 2 * I.quad (pairIdxOfNe hik) = ((2 * w i * w k : ℤ) : ℝ))
    (hquad_jk : 2 * I.quad (pairIdxOfNe hjk) = ((2 * w j * w k : ℤ) : ℝ))
    (hconst : 2 * I.const = ((w₀ * (w₀ - 1) : ℤ) : ℝ)) :
    (2 : ℝ) • I = borosHammerIneq w₀ w := by
  ext r
  · simp only [BQPIneq.smul_lin, Pi.smul_apply, smul_eq_mul, borosHammerIneq_lin]
    by_cases hi : r = i
    · subst hi; exact hlin_i
    · by_cases hj : r = j
      · subst hj; exact hlin_j
      · by_cases hk : r = k
        · subst hk; exact hlin_k
        · obtain ⟨hIr, hwr⟩ := hlin_other r hi hj hk; simp [hIr, hwr]
  · simp only [BQPIneq.smul_quad, Pi.smul_apply, smul_eq_mul, borosHammerIneq_quad]
    by_cases hrij : r = pairIdxOfNe hij
    · subst hrij; simpa [mul_assoc, pairIdxOfNe_mul_int w hij] using hquad_ij
    · by_cases hrik : r = pairIdxOfNe hik
      · subst hrik; simpa [mul_assoc, pairIdxOfNe_mul_int w hik] using hquad_ik
      · by_cases hrjk : r = pairIdxOfNe hjk
        · subst hrjk; simpa [mul_assoc, pairIdxOfNe_mul_int w hjk] using hquad_jk
        · have hzero : w r.fst = 0 ∨ w r.snd = 0 := by
            by_contra hnz; push Not at hnz
            have hm1 : r.fst = i ∨ r.fst = j ∨ r.fst = k := by
              by_contra hm; push Not at hm; exact hnz.1 (hlin_other r.fst hm.1 hm.2.1 hm.2.2).2
            have hm2 : r.snd = i ∨ r.snd = j ∨ r.snd = k := by
              by_contra hm; push Not at hm; exact hnz.2 (hlin_other r.snd hm.1 hm.2.1 hm.2.2).2
            have hr_eq : r = pairIdxOfNe (ne_of_lt r.lt) := (pairIdxOfNe_of_lt r.lt).symm
            rcases hm1 with h1 | h1 | h1 <;> rcases hm2 with h2 | h2 | h2
            · exact absurd (h1.trans h2.symm) (ne_of_lt r.lt)
            · subst h1 h2; exact hrij hr_eq
            · subst h1 h2; exact hrik hr_eq
            · subst h1 h2; exact hrij (hr_eq.trans (pairIdxOfNe_symm hij))
            · exact absurd (h1.trans h2.symm) (ne_of_lt r.lt)
            · subst h1 h2; exact hrjk hr_eq
            · subst h1 h2; exact hrik (hr_eq.trans (pairIdxOfNe_symm hik))
            · subst h1 h2; exact hrjk (hr_eq.trans (pairIdxOfNe_symm hjk))
            · exact absurd (h1.trans h2.symm) (ne_of_lt r.lt)
          rcases hzero with hw | hw <;> simp [hquad_other r hrij hrik hrjk, hw]
  · simpa [BQPIneq.smul_const, borosHammerIneq_const] using hconst

/-- Realization of `2 • mcCormickNonneg q` as the Boros--Hammer inequality with `w₀ = 0` and
`w = e_i + e_j`. -/
theorem two_smul_mcCormickNonneg {n : ℕ} (q : PairIdx n) :
    (2 : ℝ) • mcCormickNonneg q =
      borosHammerIneq 0 (Pi.single q.fst 1 + Pi.single q.snd 1) := by
  classical
  have hne : q.fst ≠ q.snd := ne_of_lt q.lt
  refine two_smul_eq_borosHammer_of_two_vars (mcCormickNonneg q) 0 _ q
    (fun r h1 h2 ↦ ⟨rfl, by simp [Pi.single_eq_of_ne h1, Pi.single_eq_of_ne h2]⟩)
    (fun r hr ↦ by simp [Pi.single_eq_of_ne hr]) ?_ ?_ ?_ ?_ <;>
    simp [Pi.single_eq_of_ne hne, Pi.single_eq_of_ne hne.symm]

/-- Realization of `2 • mcCormickLeLeft q` as the Boros--Hammer inequality with `w₀ = 0` and
`w = e_j - e_i`. -/
theorem two_smul_mcCormickLeLeft {n : ℕ} (q : PairIdx n) :
    (2 : ℝ) • mcCormickLeLeft q =
      borosHammerIneq 0 (Pi.single q.snd 1 - Pi.single q.fst 1) := by
  classical
  have hne : q.fst ≠ q.snd := ne_of_lt q.lt
  refine two_smul_eq_borosHammer_of_two_vars (mcCormickLeLeft q) 0 _ q
    (fun r h1 h2 ↦ ⟨by simp [Pi.single_eq_of_ne h1],
      by simp [Pi.single_eq_of_ne h1, Pi.single_eq_of_ne h2]⟩)
    (fun r hr ↦ by simp [Pi.single_eq_of_ne hr]) ?_ ?_ ?_ ?_ <;>
    simp [Pi.single_eq_of_ne hne, Pi.single_eq_of_ne hne.symm]

/-- Realization of `2 • mcCormickLeRight q` as the Boros--Hammer inequality with `w₀ = 0` and
`w = e_i - e_j`. -/
theorem two_smul_mcCormickLeRight {n : ℕ} (q : PairIdx n) :
    (2 : ℝ) • mcCormickLeRight q =
      borosHammerIneq 0 (Pi.single q.fst 1 - Pi.single q.snd 1) := by
  classical
  have hne : q.fst ≠ q.snd := ne_of_lt q.lt
  refine two_smul_eq_borosHammer_of_two_vars (mcCormickLeRight q) 0 _ q
    (fun r h1 h2 ↦ ⟨by simp [Pi.single_eq_of_ne h2],
      by simp [Pi.single_eq_of_ne h1, Pi.single_eq_of_ne h2]⟩)
    (fun r hr ↦ by simp [Pi.single_eq_of_ne hr]) ?_ ?_ ?_ ?_ <;>
    simp [Pi.single_eq_of_ne hne, Pi.single_eq_of_ne hne.symm]

/-- Realization of `2 • mcCormickGeSumSubOne q` as the Boros--Hammer inequality with `w₀ = -1` and
`w = e_i + e_j`. -/
theorem two_smul_mcCormickGeSumSubOne {n : ℕ} (q : PairIdx n) :
    (2 : ℝ) • mcCormickGeSumSubOne q =
      borosHammerIneq (-1) (Pi.single q.fst 1 + Pi.single q.snd 1) := by
  classical
  have hne : q.fst ≠ q.snd := ne_of_lt q.lt
  refine two_smul_eq_borosHammer_of_two_vars (mcCormickGeSumSubOne q) (-1) _ q
    (fun r h1 h2 ↦ ⟨by simp [Pi.single_eq_of_ne h1, Pi.single_eq_of_ne h2],
      by simp [Pi.single_eq_of_ne h1, Pi.single_eq_of_ne h2]⟩)
    (fun r hr ↦ by simp [Pi.single_eq_of_ne hr]) ?_ ?_ ?_ ?_ <;>
    simp [Pi.single_eq_of_ne hne, Pi.single_eq_of_ne hne.symm]

private lemma pairIdxOfNe_ne_three {n : ℕ} {i j k : Fin n} (hij : i ≠ j) (hik : i ≠ k)
    (hjk : j ≠ k) :
    pairIdxOfNe hij ≠ pairIdxOfNe hik ∧
    pairIdxOfNe hij ≠ pairIdxOfNe hjk ∧
    pairIdxOfNe hik ≠ pairIdxOfNe hjk := by
  refine ⟨?_, ?_, ?_⟩
  · rw [ne_eq, pairIdxOfNe_eq_iff]
    rintro (⟨_, h⟩ | ⟨h, _⟩)
    · exact hjk h
    · exact hik h
  · rw [ne_eq, pairIdxOfNe_eq_iff]
    rintro (⟨h, _⟩ | ⟨h, _⟩)
    · exact hij h
    · exact hik h
  · rw [ne_eq, pairIdxOfNe_eq_iff]
    rintro (⟨h, _⟩ | ⟨h, _⟩)
    · exact hij h
    · exact hik h

/-- Realization of `2 • triangleIneq1 hij hik hjk` as the Boros--Hammer inequality with `w₀ = 0`
and `w = e_i + e_j - e_k`. -/
theorem two_smul_triangleIneq1 {n : ℕ} {i j k : Fin n} (hij : i ≠ j) (hik : i ≠ k)
    (hjk : j ≠ k) :
    (2 : ℝ) • triangleIneq1 hij hik hjk =
      borosHammerIneq 0 (Pi.single i 1 + Pi.single j 1 - Pi.single k 1) := by
  classical
  obtain ⟨hd12, hd13, hd23⟩ := pairIdxOfNe_ne_three hij hik hjk
  refine two_smul_eq_borosHammer_of_three_vars (triangleIneq1 hij hik hjk) 0 _ hij hik hjk
    (fun r hi hj hk ↦ ⟨by simp [Pi.single_eq_of_ne hk],
      by simp [Pi.single_eq_of_ne hi, Pi.single_eq_of_ne hj, Pi.single_eq_of_ne hk]⟩)
    (fun r h1 h2 h3 ↦ by
      simp [Pi.single_eq_of_ne h1, Pi.single_eq_of_ne h2, Pi.single_eq_of_ne h3])
    ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · simp [Pi.single_eq_of_ne hij, Pi.single_eq_of_ne hik]
  · simp [Pi.single_eq_of_ne hij.symm, Pi.single_eq_of_ne hjk]
  · simp [Pi.single_eq_of_ne hik.symm, Pi.single_eq_of_ne hjk.symm]
  · simp [Pi.single_eq_of_ne hd12, Pi.single_eq_of_ne hd13,
      Pi.single_eq_of_ne hij, Pi.single_eq_of_ne hij.symm, Pi.single_eq_of_ne hik,
      Pi.single_eq_of_ne hjk]
  · simp [Pi.single_eq_of_ne hd12.symm, Pi.single_eq_of_ne hd23,
      Pi.single_eq_of_ne hij, Pi.single_eq_of_ne hik, Pi.single_eq_of_ne hik.symm,
      Pi.single_eq_of_ne hjk.symm]
  · simp [Pi.single_eq_of_ne hd13.symm, Pi.single_eq_of_ne hd23.symm,
      Pi.single_eq_of_ne hij.symm, Pi.single_eq_of_ne hik.symm, Pi.single_eq_of_ne hjk,
      Pi.single_eq_of_ne hjk.symm]
  · simp

/-- Realization of `2 • triangleIneq2 hij hik hjk` as the Boros--Hammer inequality with `w₀ = 0`
and `w = e_i - e_j + e_k`. -/
theorem two_smul_triangleIneq2 {n : ℕ} {i j k : Fin n} (hij : i ≠ j) (hik : i ≠ k)
    (hjk : j ≠ k) :
    (2 : ℝ) • triangleIneq2 hij hik hjk =
      borosHammerIneq 0 (Pi.single i 1 - Pi.single j 1 + Pi.single k 1) := by
  rw [triangleIneq2_eq_triangleIneq1, two_smul_triangleIneq1 hik hij hjk.symm]
  congr 1
  abel

/-- Realization of `2 • triangleIneq3 hij hik hjk` as the Boros--Hammer inequality with `w₀ = 0`
and `w = -e_i + e_j + e_k`. -/
theorem two_smul_triangleIneq3 {n : ℕ} {i j k : Fin n} (hij : i ≠ j) (hik : i ≠ k)
    (hjk : j ≠ k) :
    (2 : ℝ) • triangleIneq3 hij hik hjk =
      borosHammerIneq 0 (-Pi.single i 1 + Pi.single j 1 + Pi.single k 1) := by
  rw [triangleIneq3_eq_triangleIneq1, two_smul_triangleIneq1 hjk hij.symm hik.symm]
  congr 1
  abel

/-- Realization of `2 • triangleIneq4 hij hik hjk` as the Boros--Hammer inequality with `w₀ = -1`
and `w = e_i + e_j + e_k`. -/
theorem two_smul_triangleIneq4 {n : ℕ} {i j k : Fin n} (hij : i ≠ j) (hik : i ≠ k)
    (hjk : j ≠ k) :
    (2 : ℝ) • triangleIneq4 hij hik hjk =
      borosHammerIneq (-1) (Pi.single i 1 + Pi.single j 1 + Pi.single k 1) := by
  classical
  obtain ⟨hd12, hd13, hd23⟩ := pairIdxOfNe_ne_three hij hik hjk
  refine two_smul_eq_borosHammer_of_three_vars (triangleIneq4 hij hik hjk) (-1) _ hij hik hjk
    (fun r hi hj hk ↦ ⟨by simp [Pi.single_eq_of_ne hi, Pi.single_eq_of_ne hj,
      Pi.single_eq_of_ne hk],
      by simp [Pi.single_eq_of_ne hi, Pi.single_eq_of_ne hj, Pi.single_eq_of_ne hk]⟩)
    (fun r h1 h2 h3 ↦ by
      simp [Pi.single_eq_of_ne h1, Pi.single_eq_of_ne h2, Pi.single_eq_of_ne h3])
    ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · simp [Pi.single_eq_of_ne hij, Pi.single_eq_of_ne hik]
  · simp [Pi.single_eq_of_ne hij.symm, Pi.single_eq_of_ne hjk]
  · simp [Pi.single_eq_of_ne hik.symm, Pi.single_eq_of_ne hjk.symm]
  · simp [Pi.single_eq_of_ne hd12, Pi.single_eq_of_ne hd13,
      Pi.single_eq_of_ne hij, Pi.single_eq_of_ne hij.symm, Pi.single_eq_of_ne hik,
      Pi.single_eq_of_ne hjk]
  · simp [Pi.single_eq_of_ne hd12.symm, Pi.single_eq_of_ne hd23,
      Pi.single_eq_of_ne hij, Pi.single_eq_of_ne hik, Pi.single_eq_of_ne hik.symm,
      Pi.single_eq_of_ne hjk.symm]
  · simp [Pi.single_eq_of_ne hd13.symm, Pi.single_eq_of_ne hd23.symm,
      Pi.single_eq_of_ne hij.symm, Pi.single_eq_of_ne hik.symm, Pi.single_eq_of_ne hjk,
      Pi.single_eq_of_ne hjk.symm]
  · simp

private lemma isConicImpliedBy_borosHammerFamily_of_two_smul {n : ℕ} {I : BQPIneq n} {w₀ : ℤ}
    {w : Fin n → ℤ} (h : (2 : ℝ) • I = borosHammerIneq w₀ w) :
    IsConicImpliedBy (borosHammerFamily n) I := by
  rw [isConicImpliedBy_def]
  refine ⟨1, fun _ ↦ (1 / 2 : ℝ), fun _ ↦ borosHammerIneq w₀ w, fun _ ↦ by norm_num,
    fun _ ↦ borosHammerIneq_mem_borosHammerFamily w₀ w, ?_, ?_, ?_⟩
  · simp [← h, smul_smul]
  · simp [← h, smul_smul]
  · simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, ← h,
      BQPIneq.smul_const]
    linarith

/-- `mcCormickNonneg q` is conically implied by `borosHammerFamily n`. -/
theorem isConicImpliedBy_borosHammerFamily_mcCormickNonneg {n : ℕ} (q : PairIdx n) :
    IsConicImpliedBy (borosHammerFamily n) (mcCormickNonneg q) :=
  isConicImpliedBy_borosHammerFamily_of_two_smul (two_smul_mcCormickNonneg q)

/-- `mcCormickLeLeft q` is conically implied by `borosHammerFamily n`. -/
theorem isConicImpliedBy_borosHammerFamily_mcCormickLeLeft {n : ℕ} (q : PairIdx n) :
    IsConicImpliedBy (borosHammerFamily n) (mcCormickLeLeft q) :=
  isConicImpliedBy_borosHammerFamily_of_two_smul (two_smul_mcCormickLeLeft q)

/-- `mcCormickLeRight q` is conically implied by `borosHammerFamily n`. -/
theorem isConicImpliedBy_borosHammerFamily_mcCormickLeRight {n : ℕ} (q : PairIdx n) :
    IsConicImpliedBy (borosHammerFamily n) (mcCormickLeRight q) :=
  isConicImpliedBy_borosHammerFamily_of_two_smul (two_smul_mcCormickLeRight q)

/-- `mcCormickGeSumSubOne q` is conically implied by `borosHammerFamily n`. -/
theorem isConicImpliedBy_borosHammerFamily_mcCormickGeSumSubOne {n : ℕ} (q : PairIdx n) :
    IsConicImpliedBy (borosHammerFamily n) (mcCormickGeSumSubOne q) :=
  isConicImpliedBy_borosHammerFamily_of_two_smul (two_smul_mcCormickGeSumSubOne q)

/-- `triangleIneq1 hij hik hjk` is conically implied by `borosHammerFamily n`. -/
theorem isConicImpliedBy_borosHammerFamily_triangleIneq1 {n : ℕ} {i j k : Fin n} (hij : i ≠ j)
    (hik : i ≠ k) (hjk : j ≠ k) :
    IsConicImpliedBy (borosHammerFamily n) (triangleIneq1 hij hik hjk) :=
  isConicImpliedBy_borosHammerFamily_of_two_smul (two_smul_triangleIneq1 hij hik hjk)

/-- `triangleIneq2 hij hik hjk` is conically implied by `borosHammerFamily n`. -/
theorem isConicImpliedBy_borosHammerFamily_triangleIneq2 {n : ℕ} {i j k : Fin n} (hij : i ≠ j)
    (hik : i ≠ k) (hjk : j ≠ k) :
    IsConicImpliedBy (borosHammerFamily n) (triangleIneq2 hij hik hjk) :=
  isConicImpliedBy_borosHammerFamily_of_two_smul (two_smul_triangleIneq2 hij hik hjk)

/-- `triangleIneq3 hij hik hjk` is conically implied by `borosHammerFamily n`. -/
theorem isConicImpliedBy_borosHammerFamily_triangleIneq3 {n : ℕ} {i j k : Fin n} (hij : i ≠ j)
    (hik : i ≠ k) (hjk : j ≠ k) :
    IsConicImpliedBy (borosHammerFamily n) (triangleIneq3 hij hik hjk) :=
  isConicImpliedBy_borosHammerFamily_of_two_smul (two_smul_triangleIneq3 hij hik hjk)

/-- `triangleIneq4 hij hik hjk` is conically implied by `borosHammerFamily n`. -/
theorem isConicImpliedBy_borosHammerFamily_triangleIneq4 {n : ℕ} {i j k : Fin n} (hij : i ≠ j)
    (hik : i ≠ k) (hjk : j ≠ k) :
    IsConicImpliedBy (borosHammerFamily n) (triangleIneq4 hij hik hjk) :=
  isConicImpliedBy_borosHammerFamily_of_two_smul (two_smul_triangleIneq4 hij hik hjk)

end PaperLib.Optimization.BooleanQuadric

end
