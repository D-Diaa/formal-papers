/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Computability.Complexity.Catalytic.Defs
public import PaperLib.Computability.Complexity.Catalytic.Multiplication
public import PaperLib.RingTheory.Polynomial.LagrangeInterpolation.Basic
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Degrees

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Data.List.FinRange
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Transparent Lagrange Evaluation and Cook–Mertz Catalytic Tree Recursion

This module develops transparent (catalytic) register programs for Lagrange polynomial evaluation
over an arbitrary commutative unital ring `R`, together with the Cook–Mertz roots-of-unity
catalytic tree-evaluation recursion over arbitrary commutative rings possessing invertible
evaluation-point differences.

All results are proved unconditionally under standard Lean axioms.

## Main definitions

* `PaperLib.Computability.Catalytic.Program.lagrangeBasisFactorProg`,
  `PaperLib.Computability.Catalytic.Program.lagrangeBasisCompile`,
  `PaperLib.Computability.Catalytic.Program.lagrangeEvalCompile`: three-register transparent
  compilers for Lagrange basis divisors, basis polynomials, and Lagrange interpolants.
* `PaperLib.Computability.Catalytic.Program.unitScalePairProg`: five-instruction reversible
  register program realizing `(r, aux) ↦ (u * r, u⁻¹ * aux)` for any unit `u : R`.
* `PaperLib.Computability.Catalytic.EvalNodes`: invertible-difference interpolation node
  system with nonzero unit nodes, Lagrange zero-evaluation weights `EvalNodes.zeroWeight`, and
  roots-of-unity constructor `EvalNodes.ofRootOfUnity`.
* `PaperLib.Computability.Catalytic.AlgTree`, `PaperLib.Computability.Catalytic.AlgTree.eval`,
  `PaperLib.Computability.Catalytic.AlgTree.HasDegreeLt`: bounded-degree `d`-ary algebraic
  evaluation trees over `R`.
* `PaperLib.Computability.Catalytic.TreeState`, `PaperLib.Computability.Catalytic.childReg`,
  `PaperLib.Computability.Catalytic.scaleReg`, `PaperLib.Computability.Catalytic.scaleRegEquiv`,
  `PaperLib.Computability.Catalytic.gateUpdate`, `PaperLib.Computability.Catalytic.cookMertzRound`,
  `PaperLib.Computability.Catalytic.cookMertzTreeEval`: catalytic register-bank recursion for
  evaluating bounded-degree algebraic trees with `(d + 1)` vector registers.

## Main results

* `PaperLib.Computability.Catalytic.Program.Computes.lagrangeBasisFactorProg`,
  `PaperLib.Computability.Catalytic.Program.Computes.lagrangeBasisCompile`,
  `PaperLib.Computability.Catalytic.Program.Computes.lagrangeEvalCompile`,
  `PaperLib.Computability.Catalytic.Program.Computes.lagrangeEvalPoly`: exact transparent
  evaluation of Lagrange interpolants and bounded-degree univariate polynomials.
* `PaperLib.Computability.Catalytic.Program.exec_unitScalePairProg`: exact execution of
  `unitScalePairProg`.
* `PaperLib.Computability.Catalytic.EvalNodes.sum_zeroWeight_eval_eq_eval_zero`,
  `PaperLib.Computability.Catalytic.EvalNodes.sum_zeroWeight_mvEval_line`,
  `PaperLib.Computability.Catalytic.EvalNodes.zeroWeight_ofRootOfUnity`,
  `PaperLib.Computability.Catalytic.sum_mvEval_rootOfUnity_line`,
  `PaperLib.Computability.Catalytic.sum_mvEval_rootOfUnity_line_eq_mul`: univariate and
  multivariate Lagrange unmasking identities and uniform `m⁻¹` weights for roots of unity.
* `PaperLib.Computability.Catalytic.cookMertzRound_eq`,
  `PaperLib.Computability.Catalytic.cookMertzTreeEval_eq`,
  `PaperLib.Computability.Catalytic.cookMertzTreeEval_zero`,
  `PaperLib.Computability.Catalytic.cookMertzTreeEval_ofRootOfUnity_eq`: exactness and zero
  catalytic workspace leak of the Cook–Mertz tree-evaluation recursion.

## References

* M. Ben-Or and R. Cleve, *Computing Algebraic Formulas Using a Constant Number of Registers*,
  SIAM Journal on Computing **21** (1992), no. 1, 54–58, `doi:10.1137/0221006`.
* H. Buhrman, R. Cleve, M. Koucký, B. Loff, and F. Speelman, *Computing with a Full Memory:
  Catalytic Space*, in *Proceedings of the 46th Annual ACM Symposium on Theory of Computing*
  (STOC 2014), ACM, 2014, pp. 857–866, `doi:10.1145/2591796.2591874`.
* J. Cook and I. Mertz, *Tree Evaluation Is in Space O(log n · log log n)*, in *Proceedings of
  the 56th Annual ACM Symposium on Theory of Computing* (STOC 2024), ACM, 2024; full report
  ECCC TR23-174 (2023).
-/

public section

namespace PaperLib.Computability.Catalytic

open _root_.Polynomial

/-! ### Transparent Lagrange Polynomial Evaluation -/

namespace Program

section LagrangeEval

variable {R ι ρ κ : Type*} [CommRing R]

private def threeRegAux [DecidableEq ρ] (o a b r : ρ) : ρ :=
  if r = o then a else if r = a then b else o

private lemma ne_threeRegAux [DecidableEq ρ] {o a b : ρ} (hoa : o ≠ a) (hab : a ≠ b) (r : ρ) :
    r ≠ threeRegAux o a b r := by
  dsimp [threeRegAux]
  split_ifs with h1 h2
  · exact h1 ▸ hoa
  · exact h2 ▸ hab
  · exact h1

private lemma threeRegAux_mem [DecidableEq ρ] (o a b r : ρ) :
    threeRegAux o a b r ∈ [o, a, b] := by
  dsimp [threeRegAux]
  split_ifs <;> simp

/-- Transparent program computing the single Lagrange basis factor
`Ring.inverse (v i - v j) * (t x - v j)` into register `r`, given a three-register program family
`Pt` for `t x` on `[o, a, b]`. -/
noncomputable def lagrangeBasisFactorProg [DecidableEq ρ]
    (o a b : ρ) (hoa : o ≠ a) (hab : a ≠ b)
    (v : κ → R) (i j : κ) (Pt : ρ → Program R ι ρ) (r : ρ) : Program R ι ρ :=
  let c := Ring.inverse (v i - v j)
  let aux := threeRegAux o a b r
  (scaleCompile r aux (ne_threeRegAux hoa hab r) c (Pt aux)).append (constProg r (-(c * v j)))

/-- Soundness of `lagrangeBasisFactorProg` for any target register `r : ρ`. -/
theorem Computes.lagrangeBasisFactorProg [DecidableEq ρ]
    (o a b : ρ) (hoa : o ≠ a) (hab : a ≠ b)
    (v : κ → R) (i j : κ) {Pt : ρ → Program R ι ρ} {t : (ι → R) → R}
    (ht : ∀ r ∈ [o, a, b], (Pt r).Computes r t)
    (r : ρ) :
    (Program.lagrangeBasisFactorProg o a b hoa hab v i j Pt r).Computes r
      (fun x ↦ (PaperLib.Lagrange.ringBasisDivisor (v i) (v j)).eval (t x)) := by
  have haux_mem : threeRegAux o a b r ∈ [o, a, b] := threeRegAux_mem o a b r
  have hscale := (ht _ haux_mem).scaleCompile (ne_threeRegAux hoa hab r)
    (Ring.inverse (v i - v j))
  have hconst := Computes.const (ι := ι) r (-(Ring.inverse (v i - v j) * v j))
  refine (hscale.add hconst).congr fun x ↦ ?_
  simp only [PaperLib.Lagrange.ringBasisDivisor_def, eval_mul, eval_C, eval_sub, eval_X]
  ring

/-- Three-register transparent compiler for `(PaperLib.Lagrange.ringBasis s v i).eval (t x)`
into register `o`. -/
noncomputable def lagrangeBasisCompile [DecidableEq κ] [DecidableEq ρ]
    (o a b : ρ) (hoa : o ≠ a) (hob : o ≠ b) (hab : a ≠ b)
    (s : Finset κ) (v : κ → R) (i : κ) (Pt : ρ → Program R ι ρ) : Program R ι ρ :=
  prodListCompile o a b hoa hob hab
    ((s.erase i).toList.map fun j ↦ lagrangeBasisFactorProg o a b hoa hab v i j Pt)

/-- Soundness of `lagrangeBasisCompile`: transparently computes
`(PaperLib.Lagrange.ringBasis s v i).eval (t x)` into `o`. -/
theorem Computes.lagrangeBasisCompile [DecidableEq κ] [DecidableEq ρ]
    (o a b : ρ) (hoa : o ≠ a) (hob : o ≠ b) (hab : a ≠ b)
    (s : Finset κ) (v : κ → R) (i : κ) {Pt : ρ → Program R ι ρ} {t : (ι → R) → R}
    (ht : ∀ r ∈ [o, a, b], (Pt r).Computes r t) :
    (Program.lagrangeBasisCompile o a b hoa hob hab s v i Pt).Computes o
      (fun x ↦ (PaperLib.Lagrange.ringBasis s v i).eval (t x)) := by
  let entries : List ((ρ → Program R ι ρ) × ((ι → R) → R)) :=
    (s.erase i).toList.map fun j ↦
      (Program.lagrangeBasisFactorProg o a b hoa hab v i j Pt,
        fun x ↦ (PaperLib.Lagrange.ringBasisDivisor (v i) (v j)).eval (t x))
  have hentries : ∀ e ∈ entries, ∀ r ∈ [o, a, b], (e.1 r).Computes r e.2 := by
    intro e he r _
    simp only [entries, List.mem_map] at he
    rcases he with ⟨j, _, rfl⟩
    exact Computes.lagrangeBasisFactorProg o a b hoa hab v i j ht r
  have hprod := Computes.prodListCompile entries o a b hoa hob hab hentries
  have hfst : entries.map Prod.fst =
      (s.erase i).toList.map fun j ↦ Program.lagrangeBasisFactorProg o a b hoa hab v i j Pt := by
    simp [entries, List.map_map, Function.comp_def]
  rw [hfst] at hprod
  refine hprod.congr fun x ↦ ?_
  have hval : entries.map (fun e ↦ e.2 x) =
      (s.erase i).toList.map fun j ↦
        (PaperLib.Lagrange.ringBasisDivisor (v i) (v j)).eval (t x) := by
    simp [entries, List.map_map, Function.comp_def]
  rw [hval, ← List.prod_toFinset _ (Finset.nodup_toList _), Finset.toList_toFinset,
    PaperLib.Lagrange.ringBasis_def]
  exact (map_prod (evalRingHom (t x))
    (fun j ↦ PaperLib.Lagrange.ringBasisDivisor (v i) (v j)) (s.erase i)).symm

/-- Three-register transparent compiler for the Lagrange interpolant evaluation
`(PaperLib.Lagrange.ringInterpolate s v (fun i ↦ y i x)).eval (t x)` into register `o`. -/
noncomputable def lagrangeEvalCompile [DecidableEq κ] [DecidableEq ρ]
    (o a b : ρ) (hoa : o ≠ a) (hob : o ≠ b) (hab : a ≠ b)
    (s : Finset κ) (v : κ → R) (Pt : ρ → Program R ι ρ)
    (Py : κ → ρ → Program R ι ρ) : Program R ι ρ :=
  concatList (s.toList.map fun i ↦
    mulCompile o a b hoa hob (Py i a)
      (lagrangeBasisCompile b o a hob.symm hab.symm hoa s v i Pt))

/-- Soundness of `lagrangeEvalCompile`: transparently computes
`(PaperLib.Lagrange.ringInterpolate s v (fun i ↦ y i x)).eval (t x)` into `o` while restoring
all auxiliary catalytic registers. -/
theorem Computes.lagrangeEvalCompile [DecidableEq κ] [DecidableEq ρ]
    (o a b : ρ) (hoa : o ≠ a) (hob : o ≠ b) (hab : a ≠ b)
    (s : Finset κ) (v : κ → R) {Pt : ρ → Program R ι ρ} {t : (ι → R) → R}
    {Py : κ → ρ → Program R ι ρ} {y : κ → (ι → R) → R}
    (ht : ∀ r ∈ [o, a, b], (Pt r).Computes r t)
    (hy : ∀ i ∈ s, (Py i a).Computes a (fun x ↦ y i x)) :
    (Program.lagrangeEvalCompile o a b hoa hob hab s v Pt Py).Computes o
      (fun x ↦ (PaperLib.Lagrange.ringInterpolate s v (fun i ↦ y i x)).eval (t x)) := by
  have ht' : ∀ r ∈ [b, o, a], (Pt r).Computes r t := by
    intro r hr
    apply ht r
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr ⊢
    rcases hr with rfl | rfl | rfl <;> simp
  let entries : List (Program R ι ρ × ((ι → R) → R)) :=
    s.toList.map fun i ↦
      (Program.mulCompile o a b hoa hob (Py i a)
        (Program.lagrangeBasisCompile b o a hob.symm hab.symm hoa s v i Pt),
       fun x ↦ y i x * (PaperLib.Lagrange.ringBasis s v i).eval (t x))
  have hentries : ∀ e ∈ entries, e.1.Computes o e.2 := by
    intro e he
    simp only [entries, List.mem_map] at he
    rcases he with ⟨i, hi, rfl⟩
    have hi_s : i ∈ s := Finset.mem_toList.1 hi
    have hbasis := Computes.lagrangeBasisCompile b o a hob.symm hab.symm hoa s v i ht'
    exact (hy i hi_s).mulCompile hoa hob hab hbasis
  have hsum := Computes.sumList entries hentries
  have hfst : entries.map Prod.fst = s.toList.map fun i ↦
      Program.mulCompile o a b hoa hob (Py i a)
        (Program.lagrangeBasisCompile b o a hob.symm hab.symm hoa s v i Pt) := by
    simp [entries, List.map_map, Function.comp_def]
  rw [hfst] at hsum
  refine hsum.congr fun x ↦ ?_
  have hval : entries.map (fun e ↦ e.2 x) =
      s.toList.map fun i ↦ y i x * (PaperLib.Lagrange.ringBasis s v i).eval (t x) := by
    simp [entries, List.map_map, Function.comp_def]
  rw [hval, ← List.sum_toFinset _ (Finset.nodup_toList _), Finset.toList_toFinset,
    PaperLib.Lagrange.ringInterpolate_apply]
  change ∑ i ∈ s, y i x * (PaperLib.Lagrange.ringBasis s v i).eval (t x) =
    (evalRingHom (t x)) (∑ i ∈ s, C (y i x) * PaperLib.Lagrange.ringBasis s v i)
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [coe_evalRingHom, eval_mul, eval_C]

/-- Soundness of polynomial evaluation via Lagrange interpolation: for any `p : R[X]` with
`p.degree < s.card` and nodes `v` with pairwise unit differences on `s`, supplying the constant
node evaluations `p.eval (v i)` transparently computes `fun x ↦ p.eval (t x)` into `o`. -/
theorem Computes.lagrangeEvalPoly [DecidableEq κ] [DecidableEq ρ]
    (o a b : ρ) (hoa : o ≠ a) (hob : o ≠ b) (hab : a ≠ b)
    (s : Finset κ) (v : κ → R) (hvs : (s : Set κ).Pairwise fun i j ↦ IsUnit (v i - v j))
    {Pt : ρ → Program R ι ρ} {t : (ι → R) → R}
    (ht : ∀ r ∈ [o, a, b], (Pt r).Computes r t)
    {p : R[X]} (hp : p.degree < s.card) :
    (Program.lagrangeEvalCompile o a b hoa hob hab s v Pt
      (fun i r ↦ constProg r (p.eval (v i)))).Computes o
      (fun x ↦ p.eval (t x)) := by
  have hy : ∀ i ∈ s, (constProg (ι := ι) a (p.eval (v i))).Computes a
      (fun _ ↦ p.eval (v i)) := fun i _ ↦ Computes.const a (p.eval (v i))
  refine (Computes.lagrangeEvalCompile o a b hoa hob hab s v ht hy).congr fun x ↦ ?_
  rw [← PaperLib.Lagrange.eq_ringInterpolate hvs hp]

end LagrangeEval

/-! ### Reversible Unit Scaling Pair in Transparent Programs -/

section UnitScaleProg

variable {R ι ρ : Type*} [CommRing R]

/-- Five-instruction transparent register program implementing the determinant-`1` scaling pair
`(τ r, τ aux) ↦ (u * τ r, Ring.inverse u * τ aux)` when `IsUnit u`. -/
noncomputable def unitScalePairProg (r aux : ρ) (hra : r ≠ aux) (u : R) : Program R ι ρ :=
  let v := Ring.inverse u
  concatList
    [ regAddProg r (-1) aux hra
    , regAddProg aux 1 r hra.symm
    , regAddProg r (u - 1) aux hra
    , regAddProg aux (-v) r hra.symm
    , regAddProg r u aux hra ]

/-- Exact instruction count of `unitScalePairProg`: `5` elementary linear transvections. -/
@[simp, grind =]
theorem length_unitScalePairProg (r aux : ρ) (hra : r ≠ aux) (u : R) :
    (unitScalePairProg (ι := ι) r aux hra u).length = 5 := by
  simp [unitScalePairProg]

private lemma exec_regAddProg [DecidableEq ρ] (o : ρ) (c : R) (j : ρ) (hoj : o ≠ j)
    (x : ι → R) (τ : ρ → R) :
    (regAddProg o c j hoj).exec x τ = Function.update τ o (τ o + c * τ j) := by
  change (Program.single (.addReg o c j hoj)).exec x τ = _
  rw [exec_single, Instr.exec_addReg]

/-- Exact execution of `unitScalePairProg` when `IsUnit u`: scales register `r` by `u`, scales
register `aux` by `Ring.inverse u`, and restores every other register. -/
theorem exec_unitScalePairProg [DecidableEq ρ] (r aux : ρ) (hra : r ≠ aux)
    {u : R} (hu : IsUnit u) (x : ι → R) (τ : ρ → R) :
    (unitScalePairProg r aux hra u).exec x τ =
      Function.update (Function.update τ r (u * τ r)) aux (Ring.inverse u * τ aux) := by
  have hvu : Ring.inverse u * u = 1 := Ring.inverse_mul_cancel u hu
  ext k
  simp only [unitScalePairProg, concatList_cons, concatList_nil, append_nil, exec_append,
    exec_regAddProg]
  set s1 := τ r + -1 * τ aux
  set s2 := τ aux + 1 * s1
  set s3 := s1 + (u - 1) * s2
  set s4 := s2 + -Ring.inverse u * s3
  have hs2 : s2 = τ r := by dsimp [s2, s1]; ring
  have hs3 : s3 = u * τ r - τ aux := by dsimp [s3]; rw [hs2]; dsimp [s1]; ring
  have hs4 : s4 = Ring.inverse u * τ aux := by
    dsimp [s4]; rw [hs2, hs3]
    calc τ r + -Ring.inverse u * (u * τ r - τ aux)
        = (1 - Ring.inverse u * u) * τ r + Ring.inverse u * τ aux := by ring
      _ = Ring.inverse u * τ aux := by rw [hvu, sub_self, zero_mul, zero_add]
  by_cases hkr : k = r
  · rw [hkr, Function.update_self, Function.update_of_ne hra, Function.update_self]
    simp only [Function.update_of_ne hra, Function.update_of_ne hra.symm, Function.update_self]
    change s3 + u * s4 = u * τ r
    rw [hs3, hs4]
    calc u * τ r - τ aux + u * (Ring.inverse u * τ aux)
        = u * τ r + (Ring.inverse u * u - 1) * τ aux := by ring
      _ = u * τ r := by rw [hvu, sub_self, zero_mul, add_zero]
  · by_cases hka : k = aux
    · rw [hka, Function.update_self]
      simp only [Function.update_of_ne hra, Function.update_of_ne hra.symm, Function.update_self]
      exact hs4
    · simp only [Function.update_of_ne hkr, Function.update_of_ne hka]

end UnitScaleProg

end Program

/-! ### Invertible-Difference Interpolation Systems and Roots of Unity -/

section EvalNodes

/-- An invertible-difference interpolation node system of size `m` over a commutative ring `R`,
consisting of nodes `node : Fin m → R` that are all units and have pairwise unit differences. -/
@[ext]
structure EvalNodes (R : Type*) [CommRing R] (m : ℕ) where
  /-- Evaluation nodes in `R`. -/
  node : Fin m → R
  /-- Distinct nodes have invertible difference in `R`. -/
  pairwise_isUnit_sub : Pairwise fun i j ↦ IsUnit (node i - node j)
  /-- Every node is a unit in `R`. -/
  isUnit_node : ∀ i, IsUnit (node i)

namespace EvalNodes

variable {R : Type*} [CommRing R] {m : ℕ}

/-- Lagrange weight at `0` attached to node `i : Fin m`. -/
noncomputable def zeroWeight (U : EvalNodes R m) (i : Fin m) : R :=
  (PaperLib.Lagrange.ringBasis Finset.univ U.node i).eval 0

/-- Definitional unfolding of `EvalNodes.zeroWeight`. -/
lemma zeroWeight_def (U : EvalNodes R m) (i : Fin m) :
    U.zeroWeight i = (PaperLib.Lagrange.ringBasis Finset.univ U.node i).eval 0 := by
  rfl

/-- **Univariate Lagrange unmasking at `0`**: for every `f : R[X]` with `f.degree < m`,
`∑ r : Fin m, U.zeroWeight r * f.eval (U.node r) = f.eval 0`. -/
theorem sum_zeroWeight_eval_eq_eval_zero (U : EvalNodes R m)
    {f : R[X]} (hf : f.degree < m) :
    ∑ r : Fin m, U.zeroWeight r * f.eval (U.node r) = f.eval 0 := by
  have hcard : f.degree < (Finset.univ : Finset (Fin m)).card := by
    simpa only [Finset.card_univ, Fintype.card_fin] using hf
  have hinterp := PaperLib.Lagrange.eq_ringInterpolate
    (U.pairwise_isUnit_sub.set_pairwise _) hcard
  have heval := congrArg (fun p : R[X] ↦ p.eval 0) hinterp
  rw [PaperLib.Lagrange.ringInterpolate_apply] at heval
  change f.eval 0 = (evalRingHom 0)
    (∑ i : Fin m, C (f.eval (U.node i)) * PaperLib.Lagrange.ringBasis Finset.univ U.node i)
    at heval
  rw [map_sum] at heval
  rw [heval]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  simp only [zeroWeight, map_mul, coe_evalRingHom, eval_C, mul_comm]

private lemma degree_eval₂_line_lt {σ : Type*} (p : MvPolynomial σ R)
    (τ y : σ → R) {m : ℕ} (hm : p.totalDegree < m) :
    (MvPolynomial.eval₂ C
      (fun i ↦ C (τ i) * X + C (y i)) p).degree < m := by
  rw [MvPolynomial.eval₂_eq]
  refine (degree_sum_le _ _).trans_lt ((Finset.sup_lt_iff (WithBot.bot_lt_coe m)).2 fun d hd ↦ ?_)
  have hlin : ∀ i, (C (τ i) * X + C (y i)).degree ≤ 1 := fun i ↦
    (degree_add_le _ _).trans (max_le ((degree_mul_le _ _).trans
      (by simpa only [zero_add] using add_le_add degree_C_le degree_X_le))
      (degree_C_le.trans (by decide)))
  have hpow : ∀ i (n : ℕ), ((C (τ i) * X + C (y i)) ^ n).degree ≤ (n : WithBot ℕ) := by
    intro i n; induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ]
      exact (degree_mul_le _ _).trans (by
        simpa only [Nat.cast_add, Nat.cast_one] using add_le_add ih (hlin i))
  have hprod : (∏ i ∈ d.support, (C (τ i) * X + C (y i)) ^ d i).degree ≤
      ((∑ i ∈ d.support, d i : ℕ) : WithBot ℕ) :=
    (degree_prod_le _ _).trans (by
      simpa only [Nat.cast_sum] using Finset.sum_le_sum fun i _ ↦ hpow i (d i))
  refine (degree_mul_le _ _).trans_lt ?_
  calc (C (p.coeff d)).degree + (∏ i ∈ d.support, (C (τ i) * X + C (y i)) ^ d i).degree
      ≤ (0 : WithBot ℕ) + ((∑ i ∈ d.support, d i : ℕ) : WithBot ℕ) :=
        add_le_add degree_C_le hprod
    _ = ((∑ i ∈ d.support, d i : ℕ) : WithBot ℕ) := zero_add _
    _ ≤ (p.totalDegree : WithBot ℕ) := Nat.cast_le.2 (MvPolynomial.le_totalDegree hd)
    _ < m := WithBot.coe_lt_coe.2 hm

private lemma eval_eval₂_line {σ : Type*} (p : MvPolynomial σ R) (τ y : σ → R) (t : R) :
    (MvPolynomial.eval₂ C (fun i ↦ C (τ i) * X + C (y i)) p).eval t =
      MvPolynomial.eval (fun i ↦ t * τ i + y i) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [MvPolynomial.eval₂_add, map_add, eval_add, hp, hq]
  | mul_X p i hp =>
    simp only [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X, map_mul, MvPolynomial.eval_X,
      eval_mul, eval_add, eval_C, eval_X, hp, mul_comm (τ i) t]

/-- **Multivariate line unmasking**: for any `p : MvPolynomial σ R` with `p.totalDegree < m` and
arbitrary mask `τ : σ → R` and signal `y : σ → R`,
`∑ r : Fin m, U.zeroWeight r * MvPolynomial.eval (fun i ↦ U.node r * τ i + y i) p =
MvPolynomial.eval y p`. -/
theorem sum_zeroWeight_mvEval_line {σ : Type*} (U : EvalNodes R m)
    (p : MvPolynomial σ R) (hp : p.totalDegree < m) (τ y : σ → R) :
    ∑ r : Fin m, U.zeroWeight r * MvPolynomial.eval (fun i ↦ U.node r * τ i + y i) p =
      MvPolynomial.eval y p := by
  let g : R[X] := MvPolynomial.eval₂ C (fun i ↦ C (τ i) * X + C (y i)) p
  have hg_deg : g.degree < m := degree_eval₂_line_lt p τ y hp
  have h0 := U.sum_zeroWeight_eval_eq_eval_zero hg_deg
  simp_rw [g, eval_eval₂_line] at h0
  simpa only [zero_mul, zero_add] using h0

private lemma isUnit_of_pow_eq_one_pos {m : ℕ} (hm : 0 < m) {ω : R} (hpow : ω ^ m = 1) :
    IsUnit ω := by
  rcases Nat.exists_eq_succ_of_ne_zero hm.ne' with ⟨k, rfl⟩
  rw [pow_succ'] at hpow
  exact IsUnit.of_mul_eq_one (ω ^ k) hpow

/-- Roots-of-unity interpolation system `u_i = ω ^ i` over any commutative ring `R` where
`ω ^ m = 1` and all nonzero differences `ω ^ i - ω ^ j` are units. -/
def ofRootOfUnity (m : ℕ) (ω : R) (hpow : ω ^ m = 1)
    (hdiff : Pairwise fun i j : Fin m ↦ IsUnit (ω ^ (i : ℕ) - ω ^ (j : ℕ))) :
    EvalNodes R m where
  node i := ω ^ (i : ℕ)
  pairwise_isUnit_sub := hdiff
  isUnit_node i := (isUnit_of_pow_eq_one_pos i.pos hpow).pow (i : ℕ)

/-- Node formula for `EvalNodes.ofRootOfUnity`. -/
@[simp, grind =]
lemma ofRootOfUnity_node (m : ℕ) (ω : R) (hpow : ω ^ m = 1)
    (hdiff : Pairwise fun i j : Fin m ↦ IsUnit (ω ^ (i : ℕ) - ω ^ (j : ℕ))) (i : Fin m) :
    (ofRootOfUnity m ω hpow hdiff).node i = ω ^ (i : ℕ) := by
  rfl

/-- Exact uniform weight formula for a roots-of-unity interpolation system: every Lagrange weight
at `0` equals `Ring.inverse (m : R)`. -/
theorem zeroWeight_ofRootOfUnity (m : ℕ) (ω : R) (hpow : ω ^ m = 1) (hm : IsUnit (m : R))
    (hdiff : Pairwise fun i j : Fin m ↦ IsUnit (ω ^ (i : ℕ) - ω ^ (j : ℕ))) (i : Fin m) :
    (ofRootOfUnity m ω hpow hdiff).zeroWeight i = Ring.inverse (m : R) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm_pos
  · exact i.elim0
  rcases subsingleton_or_nontrivial R with hsub | hnt
  · exact Subsingleton.elim _ _
  let u : Fin m → R := fun j ↦ ω ^ (j : ℕ)
  let q : R[X] := ∏ j : Fin m, (X - C (u j))
  have hq_monic : q.Monic := monic_prod_of_monic _ _ fun j _ ↦ monic_X_sub_C (u j)
  have hq_deg : q.natDegree = m := by
    rw [natDegree_prod_of_monic _ _ fun j _ ↦ monic_X_sub_C (u j)]; simp
  have hp_monic : (X ^ m - 1 : R[X]).Monic := monic_X_pow_sub_C 1 hm_pos.ne'
  have hdeg_p : (X ^ m - 1 : R[X]).degree = m := by
    simpa only [map_one] using degree_X_pow_sub_C (R := R) hm_pos (1 : R)
  have hsub_deg : ((X ^ m - 1 : R[X]) - q).degree < m := by
    have hdeg_q : q.degree = m := by rw [degree_eq_natDegree hq_monic.ne_zero, hq_deg]
    have hlc : (X ^ m - 1 : R[X]).leadingCoeff = q.leadingCoeff := by
      rw [hp_monic.leadingCoeff, hq_monic.leadingCoeff]
    have hlt := degree_sub_lt_left (hdeg_p.trans hdeg_q.symm) hp_monic.ne_zero hlc
    rwa [hdeg_p] at hlt
  have hpow_u : ∀ j : Fin m, u j ^ m = 1 := fun j ↦ by
    dsimp only [u]; rw [← pow_mul, mul_comm, pow_mul, hpow, one_pow]
  have hsub_eval : ∀ j : Fin m, ((X ^ m - 1 : R[X]) - q).eval (u j) = 0 := fun j ↦ by
    have hqj : q.eval (u j) = 0 := by
      rw [eval_prod]; exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp)
    simp only [eval_sub, eval_pow, eval_X, eval_one, hpow_u j, hqj, sub_self]
  have hcard : ((X ^ m - 1 : R[X]) - q).degree < (Finset.univ : Finset (Fin m)).card := by
    simpa only [Finset.card_univ, Fintype.card_fin] using hsub_deg
  have hfactor : (X ^ m - 1 : R[X]) = q := sub_eq_zero.1
    (PaperLib.Polynomial.eq_zero_of_degree_lt_of_eval_index_eq_zero_of_isUnit_sub
      Finset.univ (hdiff.set_pairwise _) hcard fun j _ ↦ hsub_eval j)
  let N : R[X] := ∏ j ∈ Finset.univ.erase i, (X - C (u j))
  have hsplit : (X ^ m - 1 : R[X]) = (X - C (u i)) * N := by
    rw [hfactor]; exact (Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)).symm
  have hN0 : u i * N.eval 0 = 1 := by
    have hev0 := congrArg (fun p : R[X] ↦ p.eval 0) hsplit
    simp only [eval_sub, eval_pow, eval_X, eval_one, zero_pow hm_pos.ne', zero_sub,
      eval_mul, eval_C] at hev0
    exact neg_inj.1 (by simpa only [neg_mul] using hev0.symm)
  have hNu : u i * N.eval (u i) = (m : R) := by
    have hevu := congrArg (fun p : R[X] ↦ p.eval (u i)) (congrArg derivative hsplit)
    simp only [derivative_sub, derivative_X_pow, derivative_one, sub_zero, derivative_mul,
      derivative_X, derivative_C, eval_mul, eval_C, eval_pow, eval_X, eval_add, eval_sub,
      sub_self, zero_mul, add_zero, one_mul] at hevu
    have hmul := congrArg (fun z : R ↦ u i * z) hevu
    have hpow_ui : u i * ((m : R) * u i ^ (m - 1)) = (m : R) := by
      calc u i * ((m : R) * u i ^ (m - 1))
          = (m : R) * (u i ^ 1 * u i ^ (m - 1)) := by ring
        _ = (m : R) * u i ^ m := by rw [← pow_add, Nat.add_sub_of_le hm_pos]
        _ = (m : R) := by rw [hpow_u i, mul_one]
    exact hmul.symm.trans hpow_ui
  have hinv_prod : N.eval (u i) *
      (∏ j ∈ Finset.univ.erase i, Ring.inverse (u i - u j)) = 1 := by
    rw [eval_prod]; simp only [eval_sub, eval_X, eval_C]; rw [← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun j hj ↦
      Ring.mul_inverse_cancel _ (hdiff (Finset.mem_erase.1 hj).1.symm)
  have hw : (ofRootOfUnity m ω hpow hdiff).zeroWeight i =
      (∏ j ∈ Finset.univ.erase i, Ring.inverse (u i - u j)) * N.eval 0 := by
    simp only [zeroWeight, ofRootOfUnity, PaperLib.Lagrange.ringBasis_eq_C_mul_nodal,
      eval_mul, eval_C]; rfl
  have hm_w : (m : R) * (ofRootOfUnity m ω hpow hdiff).zeroWeight i = 1 := by
    rw [hw, ← hNu]
    calc u i * N.eval (u i) *
          ((∏ j ∈ Finset.univ.erase i, Ring.inverse (u i - u j)) * N.eval 0)
        = (u i * N.eval 0) *
            (N.eval (u i) * ∏ j ∈ Finset.univ.erase i, Ring.inverse (u i - u j)) := by ring
      _ = 1 := by rw [hN0, hinv_prod, one_mul]
  simpa only [← mul_assoc, Ring.inverse_mul_cancel (m : R) hm, one_mul, mul_one] using
    congrArg (fun z : R ↦ Ring.inverse (m : R) * z) hm_w

end EvalNodes

end EvalNodes

/-- **Roots-of-unity multivariate line unmasking**: for any `m`-th root of unity `ω : R` with
invertible `m : R` and pairwise invertible differences `ω ^ i - ω ^ j`, and any
`p : MvPolynomial σ R` with `p.totalDegree < m`,
`Ring.inverse (m : R) * ∑ r : Fin m, MvPolynomial.eval (fun i ↦ ω ^ (r : ℕ) * τ i + y i) p =
MvPolynomial.eval y p`. -/
theorem sum_mvEval_rootOfUnity_line {R σ : Type*} [CommRing R]
    (m : ℕ) (ω : R) (hpow : ω ^ m = 1) (hm : IsUnit (m : R))
    (hdiff : Pairwise fun i j : Fin m ↦ IsUnit (ω ^ (i : ℕ) - ω ^ (j : ℕ)))
    (p : MvPolynomial σ R) (hp : p.totalDegree < m) (τ y : σ → R) :
    Ring.inverse (m : R) *
      ∑ r : Fin m, MvPolynomial.eval (fun i ↦ ω ^ (r : ℕ) * τ i + y i) p =
      MvPolynomial.eval y p := by
  have h := (EvalNodes.ofRootOfUnity m ω hpow hdiff).sum_zeroWeight_mvEval_line p hp τ y
  simp_rw [EvalNodes.zeroWeight_ofRootOfUnity m ω hpow hm hdiff, ← Finset.mul_sum] at h
  exact h

/-- Multiplicative form of `sum_mvEval_rootOfUnity_line`:
`∑ r : Fin m, MvPolynomial.eval (fun i ↦ ω ^ (r : ℕ) * τ i + y i) p =
(m : R) * MvPolynomial.eval y p`. -/
theorem sum_mvEval_rootOfUnity_line_eq_mul {R σ : Type*} [CommRing R]
    (m : ℕ) (ω : R) (hpow : ω ^ m = 1) (hm : IsUnit (m : R))
    (hdiff : Pairwise fun i j : Fin m ↦ IsUnit (ω ^ (i : ℕ) - ω ^ (j : ℕ)))
    (p : MvPolynomial σ R) (hp : p.totalDegree < m) (τ y : σ → R) :
    ∑ r : Fin m, MvPolynomial.eval (fun i ↦ ω ^ (r : ℕ) * τ i + y i) p =
      (m : R) * MvPolynomial.eval y p := by
  have h := sum_mvEval_rootOfUnity_line m ω hpow hm hdiff p hp τ y
  have hmul := congrArg (fun z : R ↦ (m : R) * z) h
  simpa only [← mul_assoc, Ring.mul_inverse_cancel (m : R) hm, one_mul] using hmul

/-! ### Algebraic Evaluation Trees and Cook–Mertz Catalytic Tree Recursion -/

section CookMertzTree

/-- Perfect `d`-ary algebraic evaluation tree of height `h` and vector width `ℓ` over `R`. -/
inductive AlgTree (R : Type*) [CommRing R] (d ℓ : ℕ) : ℕ → Type _
  /-- Leaf holding a constant vector `v : Fin ℓ → R`. -/
  | leaf (v : Fin ℓ → R) : AlgTree R d ℓ 0
  /-- Internal node holding coordinatewise multivariate polynomial gates `G` and `d` child
  subtrees of height `h`. -/
  | node {h : ℕ} (G : Fin ℓ → MvPolynomial (Fin d × Fin ℓ) R)
      (ch : Fin d → AlgTree R d ℓ h) : AlgTree R d ℓ (h + 1)

variable {R : Type*} [CommRing R]

namespace AlgTree

/-- Vector value computed by an algebraic evaluation tree `T : AlgTree R d ℓ h`. -/
noncomputable def eval {d ℓ : ℕ} : {h : ℕ} → AlgTree R d ℓ h → (Fin ℓ → R)
  | 0, .leaf v => v
  | _ + 1, .node G ch => fun i ↦ MvPolynomial.eval (fun p ↦ (ch p.1).eval p.2) (G i)

/-- Evaluation of a leaf node. -/
@[simp, grind =]
lemma eval_leaf {d ℓ : ℕ} (v : Fin ℓ → R) : (AlgTree.leaf (d := d) v).eval = v := by
  rfl

/-- Evaluation of an internal node. -/
@[simp, grind =]
lemma eval_node {d ℓ h : ℕ} (G : Fin ℓ → MvPolynomial (Fin d × Fin ℓ) R)
    (ch : Fin d → AlgTree R d ℓ h) :
    (AlgTree.node G ch).eval = fun i ↦ MvPolynomial.eval (fun p ↦ (ch p.1).eval p.2) (G i) := by
  rfl

/-- Every internal gate polynomial in `T` has total degree strictly less than `m`. -/
def HasDegreeLt {d ℓ : ℕ} (m : ℕ) : {h : ℕ} → AlgTree R d ℓ h → Prop
  | 0, .leaf _ => True
  | _ + 1, .node G ch =>
    (∀ i : Fin ℓ, (G i).totalDegree < m) ∧ (∀ j : Fin d, (ch j).HasDegreeLt m)

/-- Every leaf trivially satisfies `HasDegreeLt m`. -/
@[simp]
theorem hasDegreeLt_leaf {d ℓ : ℕ} (m : ℕ) (v : Fin ℓ → R) :
    (AlgTree.leaf (d := d) v).HasDegreeLt m :=
  trivial

/-- Constructor for `AlgTree.HasDegreeLt` at an internal node. -/
theorem HasDegreeLt.node {d ℓ h : ℕ} {m : ℕ}
    {G : Fin ℓ → MvPolynomial (Fin d × Fin ℓ) R} {ch : Fin d → AlgTree R d ℓ h}
    (hG : ∀ i : Fin ℓ, (G i).totalDegree < m)
    (hch : ∀ j : Fin d, (ch j).HasDegreeLt m) :
    (AlgTree.node G ch).HasDegreeLt m :=
  ⟨hG, hch⟩

/-- Characterization of `AlgTree.HasDegreeLt` at an internal node. -/
theorem hasDegreeLt_node_iff {d ℓ h : ℕ} {m : ℕ}
    (G : Fin ℓ → MvPolynomial (Fin d × Fin ℓ) R) (ch : Fin d → AlgTree R d ℓ h) :
    (AlgTree.node G ch).HasDegreeLt m ↔
      (∀ i : Fin ℓ, (G i).totalDegree < m) ∧ (∀ j : Fin d, (ch j).HasDegreeLt m) :=
  Iff.rfl

/-- Gate total-degree bound projection from `AlgTree.HasDegreeLt`. -/
theorem HasDegreeLt.gate_lt {d ℓ h : ℕ} {m : ℕ}
    {G : Fin ℓ → MvPolynomial (Fin d × Fin ℓ) R} {ch : Fin d → AlgTree R d ℓ h}
    (hT : (AlgTree.node G ch).HasDegreeLt m) (i : Fin ℓ) :
    (G i).totalDegree < m :=
  hT.1 i

/-- Child subtree projection from `AlgTree.HasDegreeLt`. -/
theorem HasDegreeLt.child {d ℓ h : ℕ} {m : ℕ}
    {G : Fin ℓ → MvPolynomial (Fin d × Fin ℓ) R} {ch : Fin d → AlgTree R d ℓ h}
    (hT : (AlgTree.node G ch).HasDegreeLt m) (j : Fin d) :
    (ch j).HasDegreeLt m :=
  hT.2 j

end AlgTree

/-- Catalytic register-bank state of `d + 1` vector registers of width `ℓ` over `R`. -/
abbrev TreeState (R : Type*) (d ℓ : ℕ) := Fin (d + 1) → Fin ℓ → R

/-- Distinct child register assigned to child `j : Fin d` relative to target register `t`. -/
def childReg {d : ℕ} (t : Fin (d + 1)) (j : Fin d) : Fin (d + 1) :=
  t + j.succ

/-- Definitional unfolding of `childReg`. -/
lemma childReg_def {d : ℕ} (t : Fin (d + 1)) (j : Fin d) :
    childReg t j = t + j.succ := by
  rfl

private lemma childReg_ne_self {d : ℕ} (t : Fin (d + 1)) (j : Fin d) : childReg t j ≠ t := by
  intro h
  dsimp only [childReg] at h
  have h0 : j.succ = 0 := by
    have h' : t + j.succ = t + 0 := by simpa only [add_zero] using h
    exact add_left_cancel h'
  exact Fin.succ_ne_zero j h0

private lemma childReg_injective {d : ℕ} (t : Fin (d + 1)) : Function.Injective (childReg t) :=
  fun _ _ h ↦ Fin.succ_inj.1 (add_left_cancel h)

private lemma exists_childReg_eq {d : ℕ} {t k : Fin (d + 1)} (hk : k ≠ t) :
    ∃ j : Fin d, childReg t j = k := by
  have hne : k - t ≠ 0 := sub_ne_zero.2 hk
  have hpos : 0 < (k - t).val := Nat.pos_of_ne_zero (Fin.val_ne_of_ne hne)
  let j : Fin d := ⟨(k - t).val - 1, by
    have hlt : (k - t).val < d + 1 := (k - t).isLt
    omega⟩
  refine ⟨j, ?_⟩
  simp only [childReg, Fin.ext_iff, Fin.val_add, Fin.val_succ, j]
  rw [Nat.sub_add_cancel hpos]
  exact congrArg Fin.val (add_sub_cancel t k)

/-- Unit scaling of register `r` in a catalytic register bank `S`. -/
def scaleReg {d ℓ : ℕ} (r : Fin (d + 1)) (u : R) (S : TreeState R d ℓ) : TreeState R d ℓ :=
  Function.update S r (u • S r)

/-- Definitional unfolding of `scaleReg`. -/
lemma scaleReg_def {d ℓ : ℕ} (r : Fin (d + 1)) (u : R) (S : TreeState R d ℓ) :
    scaleReg r u S = Function.update S r (u • S r) := by
  rfl

/-- Exact permutation equivalence for scaling register `r` by a unit `u`. -/
noncomputable def scaleRegEquiv {d ℓ : ℕ} (r : Fin (d + 1)) (u : R) (hu : IsUnit u) :
    Equiv.Perm (TreeState R d ℓ) where
  toFun := scaleReg r u
  invFun := scaleReg r (Ring.inverse u)
  left_inv S := by
    ext k i
    by_cases hk : k = r
    · subst hk
      simp only [scaleReg, Function.update_self, Pi.smul_apply, smul_eq_mul, ← mul_assoc,
        Ring.inverse_mul_cancel u hu, one_mul]
    · simp only [scaleReg, Function.update_of_ne hk]
  right_inv S := by
    ext k i
    by_cases hk : k = r
    · subst hk
      simp only [scaleReg, Function.update_self, Pi.smul_apply, smul_eq_mul, ← mul_assoc,
        Ring.mul_inverse_cancel u hu, one_mul]
    · simp only [scaleReg, Function.update_of_ne hk]

@[simp, grind =]
lemma scaleRegEquiv_apply {d ℓ : ℕ} (r : Fin (d + 1)) (u : R) (hu : IsUnit u)
    (S : TreeState R d ℓ) :
    scaleRegEquiv r u hu S = scaleReg r u S := by
  rfl

@[simp, grind =]
lemma scaleRegEquiv_symm_apply {d ℓ : ℕ} (r : Fin (d + 1)) (u : R) (hu : IsUnit u)
    (S : TreeState R d ℓ) :
    (scaleRegEquiv r u hu).symm S = scaleReg r (Ring.inverse u) S := by
  rfl

/-- Gate update adding `c • G(children)` into target register `t`. -/
noncomputable def gateUpdate {d ℓ : ℕ} (G : Fin ℓ → MvPolynomial (Fin d × Fin ℓ) R)
    (c : R) (t : Fin (d + 1)) (S : TreeState R d ℓ) : TreeState R d ℓ :=
  Function.update S t
    (S t + c • fun i ↦ MvPolynomial.eval (fun p ↦ S (childReg t p.1) p.2) (G i))

/-- Definitional unfolding of `gateUpdate`. -/
lemma gateUpdate_def {d ℓ : ℕ} (G : Fin ℓ → MvPolynomial (Fin d × Fin ℓ) R)
    (c : R) (t : Fin (d + 1)) (S : TreeState R d ℓ) :
    gateUpdate G c t S = Function.update S t
      (S t + c • fun i ↦ MvPolynomial.eval (fun p ↦ S (childReg t p.1) p.2) (G i)) := by
  rfl

/-- One Cook–Mertz catalytic masking round for evaluation node `r : Fin m`, given a child-call
function `sub : Fin d → R → Fin (d + 1) → TreeState R d ℓ → TreeState R d ℓ`. -/
noncomputable def cookMertzRound {m d ℓ : ℕ} (U : EvalNodes R m)
    (G : Fin ℓ → MvPolynomial (Fin d × Fin ℓ) R)
    (sub : Fin d → R → Fin (d + 1) → TreeState R d ℓ → TreeState R d ℓ)
    (c : R) (t : Fin (d + 1)) (r : Fin m) (S : TreeState R d ℓ) : TreeState R d ℓ :=
  let S1 := (List.finRange d).foldl (fun S' j ↦ scaleReg (childReg t j) (U.node r) S') S
  let S2 := (List.finRange d).foldl (fun S' j ↦ sub j 1 (childReg t j) S') S1
  let S3 := gateUpdate G (c * U.zeroWeight r) t S2
  let S4 := (List.finRange d).foldl (fun S' j ↦ sub j (-1) (childReg t j) S') S3
  (List.finRange d).foldl (fun S' j ↦ scaleReg (childReg t j) (Ring.inverse (U.node r)) S') S4

private lemma foldl_update_of_nodup {α β γ : Type*} [DecidableEq α]
    (f : γ → α) (hf : Function.Injective f) (step : γ → β → β) :
    ∀ (l : List γ), l.Nodup → ∀ (S : α → β),
      (l.foldl (fun S' g ↦ Function.update S' (f g) (step g (S' (f g)))) S) =
        fun a ↦ if h : ∃ g ∈ l, f g = a then step h.choose (S a) else S a := by
  intro l hl S
  induction l generalizing S with
  | nil => ext a; simp
  | cons g gs ih =>
    rw [List.nodup_cons] at hl
    rw [List.foldl_cons, ih hl.2]
    ext a
    by_cases ha : ∃ g' ∈ gs, f g' = a
    · rcases ha with ⟨g', hg', rfl⟩
      have hne : f g' ≠ f g := fun heq ↦ hl.1 (hf heq ▸ hg')
      have h1 : ∃ g'' ∈ gs, f g'' = f g' := ⟨g', hg', rfl⟩
      have h2 : ∃ g'' ∈ g :: gs, f g'' = f g' := ⟨g', List.mem_cons_of_mem _ hg', rfl⟩
      rw [dite_eq_left h1, dite_eq_left h2, Function.update_of_ne hne,
        hf h1.choose_spec.2, hf h2.choose_spec.2]
    · by_cases hga : f g = a
      · subst hga
        have h2 : ∃ g'' ∈ g :: gs, f g'' = f g := ⟨g, List.mem_cons_self, rfl⟩
        rw [dite_eq_right ha, dite_eq_left h2, Function.update_self, hf h2.choose_spec.2]
      · have h2 : ¬ ∃ g'' ∈ g :: gs, f g'' = a := by
          rintro ⟨g'', hg'', rfl⟩
          rcases List.mem_cons.1 hg'' with rfl | hg''
          · exact hga rfl
          · exact ha ⟨g'', hg'', rfl⟩
        rw [dite_eq_right ha, dite_eq_right h2, Function.update_of_ne (Ne.symm hga)]

private lemma foldl_scaleReg {d ℓ : ℕ} (t : Fin (d + 1)) (u : R) (S : TreeState R d ℓ) :
    ((List.finRange d).foldl (fun S' j ↦ scaleReg (childReg t j) u S') S) =
      fun r ↦ if r = t then S t else u • S r := by
  have hstep : (fun (S' : TreeState R d ℓ) (j : Fin d) ↦ scaleReg (childReg t j) u S') =
      fun S' j ↦ Function.update S' (childReg t j) (u • S' (childReg t j)) := rfl
  rw [hstep, foldl_update_of_nodup (childReg t) (childReg_injective t) (fun _ v ↦ u • v)
    (List.finRange d) (List.nodup_finRange d) S]
  ext r i
  by_cases hr : r = t
  · subst hr
    have hnot : ¬ ∃ j ∈ List.finRange d, childReg r j = r := fun ⟨j, _, hj⟩ ↦
      childReg_ne_self r j hj
    rw [dite_eq_right hnot, ite_eq_left rfl]
  · obtain ⟨k, hk⟩ := exists_childReg_eq hr
    rw [dite_eq_left ⟨k, List.mem_finRange k, hk⟩, ite_eq_right hr]

private lemma foldl_sub_eq {d ℓ : ℕ} (t : Fin (d + 1))
    (sub : Fin d → R → Fin (d + 1) → TreeState R d ℓ → TreeState R d ℓ)
    (val : Fin d → Fin ℓ → R)
    (hsub : ∀ j c' t' S', sub j c' t' S' = Function.update S' t' (S' t' + c' • val j))
    (c' : R) (S : TreeState R d ℓ) :
    ((List.finRange d).foldl (fun S' j ↦ sub j c' (childReg t j) S') S) =
      fun r ↦ if h : ∃ j : Fin d, childReg t j = r then S r + c' • val h.choose else S r := by
  have hstep : (fun (S' : TreeState R d ℓ) (j : Fin d) ↦ sub j c' (childReg t j) S') =
      fun S' j ↦ Function.update S' (childReg t j) (S' (childReg t j) + c' • val j) := by
    ext1 S'; ext1 j; exact hsub j c' (childReg t j) S'
  rw [hstep, foldl_update_of_nodup (childReg t) (childReg_injective t)
    (fun j v ↦ v + c' • val j) (List.finRange d) (List.nodup_finRange d) S]
  ext r i
  by_cases hex : ∃ j : Fin d, childReg t j = r
  · have hex' : ∃ j ∈ List.finRange d, childReg t j = r :=
      ⟨hex.choose, List.mem_finRange _, hex.choose_spec⟩
    rw [dite_eq_left hex, dite_eq_left hex',
      childReg_injective t (hex'.choose_spec.2.trans hex.choose_spec.symm)]
  · have hex' : ¬ ∃ j ∈ List.finRange d, childReg t j = r := fun ⟨j, _, hj⟩ ↦ hex ⟨j, hj⟩
    rw [dite_eq_right hex, dite_eq_right hex']

/-- **Exact round invariant for `cookMertzRound`**: if `sub j` adds `c' • val j` into its target
register while preserving all other registers, then `cookMertzRound U G sub c t r S` adds
`(c * U.zeroWeight r) • G(U.node r * S(childReg t ·) + val ·)` to register `t` and restores all
other registers (including all `d` child registers) to `S`. -/
theorem cookMertzRound_eq {m d ℓ : ℕ} (U : EvalNodes R m)
    (G : Fin ℓ → MvPolynomial (Fin d × Fin ℓ) R)
    (sub : Fin d → R → Fin (d + 1) → TreeState R d ℓ → TreeState R d ℓ)
    (val : Fin d → Fin ℓ → R)
    (hsub : ∀ j c' t' S', sub j c' t' S' = Function.update S' t' (S' t' + c' • val j))
    (c : R) (t : Fin (d + 1)) (r : Fin m) (S : TreeState R d ℓ) :
    cookMertzRound U G sub c t r S =
      Function.update S t (S t + (c * U.zeroWeight r) • fun i ↦
        MvPolynomial.eval (fun p ↦ U.node r * S (childReg t p.1) p.2 + val p.1 p.2) (G i)) := by
  dsimp [cookMertzRound]
  rw [foldl_scaleReg, foldl_sub_eq t sub val hsub, foldl_sub_eq t sub val hsub, foldl_scaleReg]
  have hnot : ¬ ∃ j : Fin d, childReg t j = t := fun ⟨j, hj⟩ ↦ childReg_ne_self t j hj
  have hch_val : ∀ j : Fin d, (fun r' ↦ if h : ∃ j : Fin d, childReg t j = r' then
      (if r' = t then S t else U.node r • S r') + (1 : R) • val h.choose
      else if r' = t then S t else U.node r • S r') (childReg t j) =
      U.node r • S (childReg t j) + val j := fun j ↦ by
    dsimp only; have hex : ∃ j' : Fin d, childReg t j' = childReg t j := ⟨j, rfl⟩
    rw [dite_eq_left hex, childReg_injective t hex.choose_spec,
      ite_eq_right (childReg_ne_self t j), one_smul]
  ext k i
  by_cases hk : k = t
  · subst hk; dsimp only
    rw [ite_eq_left rfl, dite_eq_right hnot]
    simp only [gateUpdate, Function.update_self]
    rw [dite_eq_right hnot, ite_eq_left trivial]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    congr 2; refine congrArg (fun g ↦ MvPolynomial.eval g (G i)) (funext fun p ↦ ?_)
    simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using congrFun (hch_val p.1) p.2
  · have hex := exists_childReg_eq hk; dsimp only
    rw [ite_eq_right hk, dite_eq_left hex]
    simp only [gateUpdate, Function.update_of_ne hk]
    rw [dite_eq_left hex, ite_eq_right hk]
    simp only [Pi.smul_apply, smul_eq_mul, neg_smul, one_smul, add_neg_cancel_right]
    rw [← mul_assoc, Ring.inverse_mul_cancel _ (U.isUnit_node r), one_mul]

/-- Recursive Cook–Mertz catalytic tree evaluator using `(d + 1)` vector registers. -/
noncomputable def cookMertzTreeEval {m d ℓ : ℕ} (U : EvalNodes R m) :
    {h : ℕ} → AlgTree R d ℓ h → R → Fin (d + 1) → TreeState R d ℓ → TreeState R d ℓ
  | 0, .leaf v, c, t, S => Function.update S t (S t + c • v)
  | _ + 1, .node G ch, c, t, S =>
    (List.finRange m).foldl
      (fun S' r ↦ cookMertzRound U G (fun j ↦ cookMertzTreeEval U (ch j)) c t r S') S

@[simp, grind =]
lemma cookMertzTreeEval_leaf {m d ℓ : ℕ} (U : EvalNodes R m) (v : Fin ℓ → R)
    (c : R) (t : Fin (d + 1)) (S : TreeState R d ℓ) :
    cookMertzTreeEval U (AlgTree.leaf (d := d) v) c t S = Function.update S t (S t + c • v) := by
  rfl

@[simp, grind =]
lemma cookMertzTreeEval_node {m d ℓ h : ℕ} (U : EvalNodes R m)
    (G : Fin ℓ → MvPolynomial (Fin d × Fin ℓ) R) (ch : Fin d → AlgTree R d ℓ h)
    (c : R) (t : Fin (d + 1)) (S : TreeState R d ℓ) :
    cookMertzTreeEval U (AlgTree.node G ch) c t S =
      (List.finRange m).foldl
        (fun S' r ↦ cookMertzRound U G (fun j ↦ cookMertzTreeEval U (ch j)) c t r S') S := by
  rfl

private lemma list_sum_apply {α β γ : Type*} [AddCommMonoid γ] (f : α → β → γ) :
    ∀ (l : List α) (b : β), (l.map f).sum b = (l.map fun a ↦ f a b).sum
  | [], _ => rfl
  | _ :: xs, b => by simp only [List.map_cons, List.sum_cons, Pi.add_apply, list_sum_apply f xs b]

/-- **Exactness and zero-leak restoration of `cookMertzTreeEval`**: for any invertible-difference
node system `U` of size `m`, any `T : AlgTree R d ℓ h` with `T.HasDegreeLt m`, any multiplier
`c : R`, target register `t`, and arbitrary initial catalytic state `S`, `cookMertzTreeEval` adds
`c • T.eval` to register `t` and restores every other register `r ≠ t` to `S r`. -/
theorem cookMertzTreeEval_eq {m d ℓ : ℕ} (U : EvalNodes R m) :
    ∀ {h : ℕ} (T : AlgTree R d ℓ h), T.HasDegreeLt m →
      ∀ (c : R) (t : Fin (d + 1)) (S : TreeState R d ℓ),
        cookMertzTreeEval U T c t S = Function.update S t (S t + c • T.eval)
  | 0, .leaf _, _, _, _, _ => rfl
  | _ + 1, .node G ch, hT, c, t, S => by
    rcases hT with ⟨hG, hch⟩
    have ih : ∀ j c' t' S', cookMertzTreeEval U (ch j) c' t' S' =
        Function.update S' t' (S' t' + c' • (ch j).eval) :=
      fun j c' t' S' ↦ cookMertzTreeEval_eq U (ch j) (hch j) c' t' S'
    have hround : ∀ (S' : TreeState R d ℓ) (r : Fin m),
        cookMertzRound U G (fun j ↦ cookMertzTreeEval U (ch j)) c t r S' =
          Function.update S' t (S' t + (c * U.zeroWeight r) • fun i ↦ MvPolynomial.eval
            (fun p ↦ U.node r * S' (childReg t p.1) p.2 + (ch p.1).eval p.2) (G i)) :=
      fun S' r ↦ cookMertzRound_eq U G _ (fun j ↦ (ch j).eval) ih c t r S'
    have hstep : ∀ (l : List (Fin m)) (S' : TreeState R d ℓ),
        (l.foldl (fun S'' r ↦
          cookMertzRound U G (fun j ↦ cookMertzTreeEval U (ch j)) c t r S'') S') =
          Function.update S' t (S' t + (l.map fun r ↦ (c * U.zeroWeight r) • fun i ↦
            MvPolynomial.eval (fun p ↦ U.node r * S' (childReg t p.1) p.2 +
              (ch p.1).eval p.2) (G i)).sum) := by
      intro l S'
      induction l generalizing S' with
      | nil => simp
      | cons r rs ih_l =>
        rw [List.foldl_cons, hround, ih_l, Function.update_self, Function.update_idem,
          List.map_cons, List.sum_cons, add_assoc]
        congr 2; refine congrArg (_ + ·) (congrArg List.sum (List.map_congr_left fun r' _ ↦ ?_))
        refine congrArg (_ • ·) (funext fun i ↦ congrArg (MvPolynomial.eval · (G i))
          (funext fun p ↦ ?_))
        rw [Function.update_of_ne (childReg_ne_self t p.1)]
    change (List.finRange m).foldl
      (fun S' r ↦ cookMertzRound U G (fun j ↦ cookMertzTreeEval U (ch j)) c t r S') S = _
    rw [hstep]; congr 1; ext i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; congr 1
    rw [list_sum_apply]; dsimp only [Pi.smul_apply, smul_eq_mul]
    rw [← Fin.sum_univ_def (fun r ↦ (c * U.zeroWeight r) * MvPolynomial.eval
      (fun p ↦ U.node r * S (childReg t p.1) p.2 + (ch p.1).eval p.2) (G i))]
    simp_rw [mul_assoc, ← Finset.mul_sum]
    rw [U.sum_zeroWeight_mvEval_line (G i) (hG i) _ _]; rfl

/-- Evaluating `cookMertzTreeEval` from the zero register state with multiplier `c = 1` produces
`T.eval` in register `t` and restores all other registers to `0`. -/
theorem cookMertzTreeEval_zero {m d ℓ h : ℕ} (U : EvalNodes R m)
    (T : AlgTree R d ℓ h) (hT : T.HasDegreeLt m) (t : Fin (d + 1)) :
    cookMertzTreeEval U T 1 t (0 : TreeState R d ℓ) =
      Function.update (0 : TreeState R d ℓ) t T.eval := by
  rw [cookMertzTreeEval_eq U T hT 1 t (0 : TreeState R d ℓ), Pi.zero_apply, zero_add, one_smul]

/-- Specialization of `cookMertzTreeEval_eq` to a roots-of-unity interpolation system over any
commutative ring `R`. -/
theorem cookMertzTreeEval_ofRootOfUnity_eq {m d ℓ h : ℕ}
    (ω : R) (hpow : ω ^ m = 1)
    (hdiff : Pairwise fun i j : Fin m ↦ IsUnit (ω ^ (i : ℕ) - ω ^ (j : ℕ)))
    (T : AlgTree R d ℓ h) (hT : T.HasDegreeLt m)
    (c : R) (t : Fin (d + 1)) (S : TreeState R d ℓ) :
    cookMertzTreeEval (EvalNodes.ofRootOfUnity m ω hpow hdiff) T c t S =
      Function.update S t (S t + c • T.eval) :=
  cookMertzTreeEval_eq (EvalNodes.ofRootOfUnity m ω hpow hdiff) T hT c t S

end CookMertzTree

/-! ### Non-Vacuity Examples -/

private example :
    let v : Fin 3 → ZMod 5 := ![0, 1, 2]
    have hvs : ((Finset.univ : Finset (Fin 3)) : Set (Fin 3)).Pairwise
        fun i j ↦ IsUnit (v i - v j) := fun i _ j _ hij ↦
      IsUnit.of_mul_eq_one ((v i - v j) ^ 3) (by revert i j hij; decide)
    let p : (ZMod 5)[X] := X ^ 2 + C 2 * X + C 3
    have hp : p.degree < (Finset.univ : Finset (Fin 3)).card := by
      have : Nontrivial (ZMod 5) := ⟨⟨0, 1, by decide⟩⟩
      simp only [Finset.card_univ, Fintype.card_fin]
      exact (degree_add_le _ _).trans_lt (max_lt
        ((degree_add_le _ _).trans_lt (max_lt ((degree_X_pow_le 2).trans_lt (by decide))
          ((degree_mul_le _ _).trans_lt (by
            exact (add_le_add (degree_C_le (a := (2 : ZMod 5)))
              (degree_X_le (R := ZMod 5))).trans_lt (by decide)))))
        (degree_C_le.trans_lt (by decide)))
    let Pt : Fin 3 → Program (ZMod 5) (Fin 1) (Fin 3) := fun r ↦ Program.inputProg r 1 0
    (Program.lagrangeEvalCompile 0 1 2 (by decide) (by decide) (by decide)
      Finset.univ v Pt (fun i r ↦ Program.constProg r (p.eval (v i)))).Computes 0
      (fun x ↦ p.eval (x 0)) := by
  intro v hvs p hp Pt
  exact Program.Computes.lagrangeEvalPoly 0 1 2 (by decide) (by decide) (by decide)
    Finset.univ v hvs (fun r _ ↦ (Program.Computes.input r 1 0).congr fun _ ↦ one_mul _) hp

private example (S : TreeState (ZMod 5) 2 1) :
    let ω : ZMod 5 := 2
    have hpow : ω ^ 4 = 1 := by decide
    have hdiff : Pairwise fun i j : Fin 4 ↦ IsUnit (ω ^ (i : ℕ) - ω ^ (j : ℕ)) := fun i j hij ↦
      IsUnit.of_mul_eq_one ((ω ^ (i : ℕ) - ω ^ (j : ℕ)) ^ 3) (by revert i j hij; decide)
    let G : Fin 1 → MvPolynomial (Fin 2 × Fin 1) (ZMod 5) :=
      fun _ ↦ MvPolynomial.X (0, 0) * MvPolynomial.X (1, 0) + MvPolynomial.C 1
    let ch : Fin 2 → AlgTree (ZMod 5) 2 1 0 := fun j ↦ .leaf (fun _ ↦ if j = 0 then 2 else 3)
    let T : AlgTree (ZMod 5) 2 1 1 := .node G ch
    cookMertzTreeEval (EvalNodes.ofRootOfUnity 4 ω hpow hdiff) T 1 0 S =
      Function.update S 0 (S 0 + T.eval) := by
  intro ω hpow hdiff G ch T
  have hT : T.HasDegreeLt 4 := by
    have : Nontrivial (ZMod 5) := ⟨⟨0, 1, by decide⟩⟩
    refine ⟨fun _ ↦ (MvPolynomial.totalDegree_add _ _).trans_lt ?_, fun _ ↦ trivial⟩
    rw [MvPolynomial.totalDegree_C, Nat.max_zero]
    exact (MvPolynomial.totalDegree_mul _ _).trans_lt (by
      rw [MvPolynomial.totalDegree_X, MvPolynomial.totalDegree_X]; decide)
  simpa only [one_smul] using cookMertzTreeEval_ofRootOfUnity_eq ω hpow hdiff T hT 1 0 S

private example (S : TreeState (ZMod 15) 2 1) :
    let ω : ZMod 15 := -1
    have hpow : ω ^ 2 = 1 := by decide
    have hdiff : Pairwise fun i j : Fin 2 ↦ IsUnit (ω ^ (i : ℕ) - ω ^ (j : ℕ)) := by
      intro i j hij; fin_cases i <;> fin_cases j
      · exact (hij rfl).elim
      · exact IsUnit.of_mul_eq_one 8 (by decide)
      · exact IsUnit.of_mul_eq_one 7 (by decide)
      · exact (hij rfl).elim
    let G : Fin 1 → MvPolynomial (Fin 2 × Fin 1) (ZMod 15) := fun _ ↦
      MvPolynomial.C 2 * MvPolynomial.X (0, 0) + MvPolynomial.C 3 * MvPolynomial.X (1, 0) +
        MvPolynomial.C 4
    let ch : Fin 2 → AlgTree (ZMod 15) 2 1 0 := fun j ↦ .leaf (fun _ ↦ if j = 0 then 5 else 7)
    let T : AlgTree (ZMod 15) 2 1 1 := .node G ch
    cookMertzTreeEval (EvalNodes.ofRootOfUnity 2 ω hpow hdiff) T 1 0 S =
      Function.update S 0 (S 0 + T.eval) := by
  intro ω hpow hdiff G ch T
  have hT : T.HasDegreeLt 2 := by
    have : Nontrivial (ZMod 15) := ⟨⟨0, 1, by decide⟩⟩
    refine ⟨fun _ ↦ (MvPolynomial.totalDegree_add _ _).trans_lt ?_, fun _ ↦ trivial⟩
    rw [MvPolynomial.totalDegree_C, Nat.max_zero]
    refine (MvPolynomial.totalDegree_add _ _).trans_lt (max_lt ?_ ?_)
    · exact (MvPolynomial.totalDegree_mul _ _).trans_lt (by
        rw [MvPolynomial.totalDegree_C, zero_add, MvPolynomial.totalDegree_X]; decide)
    · exact (MvPolynomial.totalDegree_mul _ _).trans_lt (by
        rw [MvPolynomial.totalDegree_C, zero_add, MvPolynomial.totalDegree_X]; decide)
  simpa only [one_smul] using cookMertzTreeEval_ofRootOfUnity_eq ω hpow hdiff T hT 1 0 S

end PaperLib.Computability.Catalytic
