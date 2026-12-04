/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Computability.Complexity.Catalytic.Defs
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.Data.List.OfFn
import Mathlib.Data.Nat.Log
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Four-Call Transparent Multiplication and Iterated Ring Products

This module develops the Buhrman–Cleve–Koucký–Loff–Speelman (2014) / Ben-Or–Cleve (1992)
four-call transparent multiplication identity over an arbitrary commutative unital ring `R`,
together with cyclic three-register compilation of iterated ring products, powers, and univariate
polynomial Horner evaluations.

Given pairwise distinct registers `o, a, b : ρ` and transparent programs `Pg` computing `g` into
`a` and `Ph` computing `h` into `b`, the eight-stage sequence
`[Pg, r_o -= r_a * r_b, Ph, r_o += r_a * r_b, Pg⁻¹, r_o -= r_a * r_b, Ph⁻¹, r_o += r_a * r_b]`
adds `g(x) * h(x)` to register `o` while restoring every auxiliary catalytic register (including
`a` and `b`) to its arbitrary initial contents `τ`, using `2 * Pg.length + 2 * Ph.length + 4`
elementary instructions.

Iterating this four-call identity by balanced divide-and-conquer while cyclically permuting the
three registers `(o, a, b)` compiles arbitrary finite products `∏ j, f j x`, powers `f x ^ d`, and
univariate polynomial evaluations `p.eval (g x)` using only three registers with zero workspace
leak.

All results are proved unconditionally under standard Lean axioms.

## Main definitions

* `PaperLib.Computability.Catalytic.Program.mulCompile`: four-call transparent multiplication
  compiler for `g * h` into `o` using auxiliary catalytic registers `a, b`.
* `PaperLib.Computability.Catalytic.Program.scaleCompile`: two-call transparent scalar
  multiplication compiler for `c * g` into `o` via auxiliary register `a`.
* `PaperLib.Computability.Catalytic.Program.mulCompileScaled`: transparent compiler for
  `c * (g * h)` into `o` using three registers.
* `PaperLib.Computability.Catalytic.Program.prodListCompile`: balanced cyclic three-register
  compiler for the product of a list of transparently computable functions.
* `PaperLib.Computability.Catalytic.Program.prodCompile`: transparent compiler for
  `∏ j : Fin m, f j x`.
* `PaperLib.Computability.Catalytic.Program.powCompile`: transparent compiler for `f x ^ d`.
* `PaperLib.Computability.Catalytic.Program.hornerListCompile`,
  `PaperLib.Computability.Catalytic.Program.hornerCompile`: transparent Horner compiler for
  univariate polynomial evaluation `p.eval (g x)`.

## Main results

* `PaperLib.Computability.Catalytic.Program.Computes.mulCompile`: exactness and zero-workspace-leak
  restoration of the four-call transparent multiplication identity.
* `PaperLib.Computability.Catalytic.Program.length_mulCompile`: exact instruction count
  `2 * Pg.length + 2 * Ph.length + 4`.
* `PaperLib.Computability.Catalytic.Program.Computes.prodListCompile`,
  `PaperLib.Computability.Catalytic.Program.length_prodListCompile_le`: exactness and
  `4 ^ d * (L + 3)` instruction-count bound for balanced cyclic three-register iterated products.
* `PaperLib.Computability.Catalytic.Program.Computes.prodCompile`,
  `PaperLib.Computability.Catalytic.Program.Computes.powCompile`,
  `PaperLib.Computability.Catalytic.Program.Computes.hornerCompile`: transparent compilation of
  `Fin`-indexed products, powers, and univariate polynomial evaluations.

## References

* M. Ben-Or and R. Cleve, *Computing Algebraic Formulas Using a Constant Number of Registers*,
  SIAM Journal on Computing **21** (1992), no. 1, 54–58, `doi:10.1137/0221006`.
* H. Buhrman, R. Cleve, M. Koucký, B. Loff, and F. Speelman, *Computing with a Full Memory:
  Catalytic Space*, in *Proceedings of the 46th Annual ACM Symposium on Theory of Computing*
  (STOC 2014), ACM, 2014, pp. 857–866, `doi:10.1145/2591796.2591874`.
-/

public section

namespace PaperLib.Computability.Catalytic

open Polynomial

namespace Program

section FourCallMul

variable {R ι ρ : Type*} [CommRing R]

/-- **Buhrman–Cleve–Koucký–Loff–Speelman four-call transparent multiplication compiler.**
Given pairwise distinct registers `o, a, b : ρ`, a program `Pg` computing `g` into `a`, and a
program `Ph` computing `h` into `b`, builds a transparent program computing `g * h` into `o` while
restoring all other registers (including `a` and `b`) to their arbitrary initial contents `τ`. -/
def mulCompile (o a b : ρ) (hoa : o ≠ a) (hob : o ≠ b) (Pg Ph : Program R ι ρ) :
    Program R ι ρ :=
  let subAB : Program R ι ρ := .single (.addMul o .neg a b hoa hob)
  let addAB : Program R ι ρ := .single (.addMul o .pos a b hoa hob)
  concatList [Pg, subAB, Ph, addAB, Pg.inv, subAB, Ph.inv, addAB]

/-- Definitional unfolding of `Program.mulCompile`. -/
lemma mulCompile_def (o a b : ρ) (hoa : o ≠ a) (hob : o ≠ b) (Pg Ph : Program R ι ρ) :
    mulCompile o a b hoa hob Pg Ph =
      concatList [Pg, .single (.addMul o .neg a b hoa hob),
        Ph, .single (.addMul o .pos a b hoa hob),
        Pg.inv, .single (.addMul o .neg a b hoa hob),
        Ph.inv, .single (.addMul o .pos a b hoa hob)] := by
  rfl

/-- Exact instruction count of `mulCompile`: `2 * Pg.length + 2 * Ph.length + 4`. -/
@[simp, grind =]
theorem length_mulCompile (o a b : ρ) (hoa : o ≠ a) (hob : o ≠ b) (Pg Ph : Program R ι ρ) :
    (mulCompile o a b hoa hob Pg Ph).length = 2 * Pg.length + 2 * Ph.length + 4 := by
  simp only [mulCompile_def, length_concatList, List.map_cons, List.map_nil,
    length_single, length_inv, List.sum_cons, List.sum_nil]
  omega

/-- **Four-call transparent multiplication identity** (Ben-Or–Cleve /
Buhrman–Cleve–Koucký–Loff–Speelman): if `Pg` transparently computes `g` into `a`, `Ph`
transparently computes `h` into `b`, and `o, a, b` are pairwise distinct, then
`mulCompile o a b hoa hob Pg Ph` transparently computes `fun x ↦ g x * h x` into `o` with exact
restoration of every auxiliary catalytic register `r ≠ o`. -/
theorem Computes.mulCompile [DecidableEq ρ] {o a b : ρ} (hoa : o ≠ a) (hob : o ≠ b) (hab : a ≠ b)
    {Pg Ph : Program R ι ρ} {g h : (ι → R) → R}
    (hPg : Pg.Computes a g) (hPh : Ph.Computes b h) :
    (Program.mulCompile o a b hoa hob Pg Ph).Computes o (fun x ↦ g x * h x) := by
  refine Computes.of_exec_eq fun x τ ↦ ?_
  have hPgInv := hPg.inv
  have hPhInv := hPh.inv
  have hao : a ≠ o := hoa.symm
  have hbo : b ≠ o := hob.symm
  have hba : b ≠ a := hab.symm
  simp only [Program.mulCompile, concatList_cons, concatList_nil, append_nil, exec_append,
    exec_single, Instr.exec_addMul, Sign.val_neg, Sign.val_pos]
  rw [hPg.exec_eq x τ]
  simp only [Function.update_of_ne hoa, Function.update_self, Function.update_of_ne hba]
  rw [hPh.exec_eq x]
  simp only [Function.update_of_ne hbo, Function.update_of_ne hba, Function.update_of_ne hab,
    Function.update_of_ne hob, Function.update_self]
  rw [hPgInv.exec_eq x]
  simp only [Function.update_of_ne hoa, Function.update_of_ne hao,
    Function.update_of_ne hbo, Function.update_of_ne hab, Function.update_of_ne hba,
    Function.update_self]
  rw [hPhInv.exec_eq x]
  funext r
  by_cases hro : r = o
  · subst hro
    simp only [Function.update_self, Function.update_of_ne hob,
      Function.update_of_ne hao, Function.update_of_ne hbo, Function.update_of_ne hab,
      Function.update_of_ne hba]
    ring
  · by_cases hra : r = a
    · subst hra
      simp only [Function.update_self, Function.update_of_ne hob,
        Function.update_of_ne hao, Function.update_of_ne hbo, Function.update_of_ne hab,
        Function.update_of_ne hba]
      ring
    · by_cases hrb : r = b
      · subst hrb
        simp only [Function.update_self, Function.update_of_ne hob,
          Function.update_of_ne hao, Function.update_of_ne hbo, Function.update_of_ne hab,
          Function.update_of_ne hba]
        ring
      · simp only [Function.update_of_ne hro, Function.update_of_ne hra, Function.update_of_ne hrb]

/-- Negated four-call multiplication `-(g * h)` via syntactic inversion of `mulCompile`. -/
theorem Computes.mulCompile_inv [DecidableEq ρ] {o a b : ρ} (hoa : o ≠ a) (hob : o ≠ b)
    (hab : a ≠ b) {Pg Ph : Program R ι ρ} {g h : (ι → R) → R}
    (hPg : Pg.Computes a g) (hPh : Ph.Computes b h) :
    (Program.mulCompile o a b hoa hob Pg Ph).inv.Computes o (fun x ↦ -(g x * h x)) :=
  (hPg.mulCompile hoa hob hab hPh).inv

/-- Transparent linear scaling of a register-computed function by a ring constant `c : R`:
`Pg` computes `g` into `a`, and two linear transvections `r_o += ± c * r_a` bracketing `Pg` and
`Pg⁻¹` add `c * g(x)` to `o` while restoring `a` and all other catalytic registers. -/
def scaleCompile (o a : ρ) (hoa : o ≠ a) (c : R) (Pg : Program R ι ρ) : Program R ι ρ :=
  concatList [Pg, .single (.addReg o c a hoa), Pg.inv, .single (.addReg o (-c) a hoa)]

/-- Exact instruction count of `scaleCompile`: `2 * Pg.length + 2`. -/
@[simp, grind =]
theorem length_scaleCompile (o a : ρ) (hoa : o ≠ a) (c : R) (Pg : Program R ι ρ) :
    (scaleCompile o a hoa c Pg).length = 2 * Pg.length + 2 := by
  simp only [scaleCompile, length_concatList, List.map_cons, List.map_nil,
    length_single, length_inv, List.sum_cons, List.sum_nil]
  omega

/-- Soundness of `scaleCompile`: adds `c * g x` transparently to `o` while restoring `a` and all
other catalytic registers. -/
theorem Computes.scaleCompile [DecidableEq ρ] {o a : ρ} (hoa : o ≠ a) (c : R)
    {Pg : Program R ι ρ} {g : (ι → R) → R} (hPg : Pg.Computes a g) :
    (Program.scaleCompile o a hoa c Pg).Computes o (fun x ↦ c * g x) := by
  refine Computes.of_exec_eq fun x τ ↦ ?_
  have hPgInv := hPg.inv
  have hao : a ≠ o := hoa.symm
  simp only [Program.scaleCompile, concatList_cons, concatList_nil, append_nil, exec_append,
    exec_single, Instr.exec_addReg]
  rw [hPg.exec_eq x τ]
  simp only [Function.update_of_ne hoa, Function.update_self]
  rw [hPgInv.exec_eq x]
  funext r
  by_cases hro : r = o
  · subst hro
    simp only [Function.update_self, Function.update_of_ne hoa, Function.update_of_ne hao]
    ring
  · by_cases hra : r = a
    · subst hra
      simp only [Function.update_self, Function.update_of_ne hoa, Function.update_of_ne hao]
      ring
    · simp only [Function.update_of_ne hro, Function.update_of_ne hra]

/-- Scaled four-call multiplication `c * (g * h)` using three registers `{o, a, b}`: given `Pg_o`
targeting `o` and `Ph_b` targeting `b`, `scaleCompile a o hoa.symm c Pg_o` computes `c * g` into
`a`, and `mulCompile o a b` computes `(c * g) * h = c * (g * h)` into `o`. -/
def mulCompileScaled (o a b : ρ) (hoa : o ≠ a) (hob : o ≠ b) (c : R)
    (Pg_o Ph_b : Program R ι ρ) : Program R ι ρ :=
  mulCompile o a b hoa hob (scaleCompile a o hoa.symm c Pg_o) Ph_b

@[simp, grind =]
theorem length_mulCompileScaled (o a b : ρ) (hoa : o ≠ a) (hob : o ≠ b) (c : R)
    (Pg_o Ph_b : Program R ι ρ) :
    (mulCompileScaled o a b hoa hob c Pg_o Ph_b).length =
      4 * Pg_o.length + 2 * Ph_b.length + 8 := by
  simp only [mulCompileScaled, length_mulCompile, length_scaleCompile]
  omega

/-- Soundness of `mulCompileScaled`: transparently computes `c * (g x * h x)` into `o`. -/
theorem Computes.mulCompileScaled [DecidableEq ρ] {o a b : ρ} (hoa : o ≠ a) (hob : o ≠ b)
    (hab : a ≠ b) (c : R) {Pg_o Ph_b : Program R ι ρ} {g h : (ι → R) → R}
    (hPg : Pg_o.Computes o g) (hPh : Ph_b.Computes b h) :
    (Program.mulCompileScaled o a b hoa hob c Pg_o Ph_b).Computes o
      (fun x ↦ c * (g x * h x)) := by
  have h1 : (Program.scaleCompile a o hoa.symm c Pg_o).Computes a (fun x ↦ c * g x) :=
    hPg.scaleCompile hoa.symm c
  exact (h1.mulCompile hoa hob hab hPh).congr (fun x ↦ by ring)

end FourCallMul

/-! ### Balanced Cyclic Three-Register Iterated Ring Products -/

section IteratedProducts

variable {R ι ρ : Type*} [CommRing R]

/-- Balanced divide-and-conquer transparent compiler for the product of a list of factor program
families `fs : List (ρ → Program R ι ρ)`, cyclically reusing only the three pairwise distinct
registers `{o, a, b}` across all recursion levels. -/
def prodListCompile (o a b : ρ) (hoa : o ≠ a) (hob : o ≠ b) (hab : a ≠ b) :
    List (ρ → Program R ι ρ) → Program R ι ρ
  | [] => constProg o 1
  | [P] => P o
  | P1 :: P2 :: rest =>
    let all := P1 :: P2 :: rest
    let mid := all.length / 2
    let left := all.take mid
    let right := all.drop mid
    have hleft : left.length < all.length := by
      simp only [left, List.length_take, mid, all, List.length_cons]
      omega
    have hright : right.length < all.length := by
      simp only [right, List.length_drop, mid, all, List.length_cons]
      omega
    let PL := prodListCompile a b o hab hoa.symm hob.symm left
    let PR := prodListCompile b o a hob.symm hab.symm hoa right
    mulCompile o a b hoa hob PL PR
termination_by fs => fs.length

@[simp, grind =]
lemma prodListCompile_nil (o a b : ρ) (hoa : o ≠ a) (hob : o ≠ b) (hab : a ≠ b) :
    prodListCompile (R := R) (ι := ι) o a b hoa hob hab [] = constProg o 1 := by
  rw [prodListCompile]

@[simp, grind =]
lemma prodListCompile_singleton (o a b : ρ) (hoa : o ≠ a) (hob : o ≠ b) (hab : a ≠ b)
    (P : ρ → Program R ι ρ) :
    prodListCompile o a b hoa hob hab [P] = P o := by
  rw [prodListCompile]

/-- Soundness of `prodListCompile`: given a list of `(programFamily, function)` pairs where each
family transparently computes its function into any register among `[o, a, b]`, `prodListCompile`
transparently computes the ring product `(entries.map (fun e ↦ e.2 x)).prod` into `o` while
restoring all other catalytic registers (including `a` and `b`). -/
theorem Computes.prodListCompile [DecidableEq ρ] :
    ∀ (entries : List ((ρ → Program R ι ρ) × ((ι → R) → R)))
      (o a b : ρ) (hoa : o ≠ a) (hob : o ≠ b) (hab : a ≠ b),
      (∀ e ∈ entries, ∀ r ∈ [o, a, b], (e.1 r).Computes r e.2) →
      (Program.prodListCompile o a b hoa hob hab (entries.map Prod.fst)).Computes o
        (fun x ↦ (entries.map (fun e ↦ e.2 x)).prod)
  | [], o, a, b, hoa, hob, hab, _ => by
    simpa only [List.map_nil, Program.prodListCompile_nil, List.prod_nil] using Computes.const o 1
  | [e], o, a, b, hoa, hob, hab, h => by
    simp only [List.map_cons, List.map_nil, Program.prodListCompile_singleton, List.prod_cons,
      List.prod_nil, mul_one]
    exact h e (by simp) o (by simp)
  | e1 :: e2 :: rest, o, a, b, hoa, hob, hab, h => by
    let all := e1 :: e2 :: rest
    let mid := all.length / 2
    let left := all.take mid
    let right := all.drop mid
    have hleft_lt : left.length < all.length := by
      simp only [left, List.length_take, mid, all, List.length_cons]
      omega
    have hright_lt : right.length < all.length := by
      simp only [right, List.length_drop, mid, all, List.length_cons]
      omega
    have hmem_left : ∀ e ∈ left, ∀ r ∈ [a, b, o], (e.1 r).Computes r e.2 := by
      intro e he r hr
      refine h e (List.mem_of_mem_take he) r ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr ⊢
      tauto
    have hmem_right : ∀ e ∈ right, ∀ r ∈ [b, o, a], (e.1 r).Computes r e.2 := by
      intro e he r hr
      refine h e (List.mem_of_mem_drop he) r ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr ⊢
      tauto
    have ihL := Computes.prodListCompile left a b o hab hoa.symm hob.symm hmem_left
    have ihR := Computes.prodListCompile right b o a hob.symm hab.symm hoa hmem_right
    have hmul := ihL.mulCompile hoa hob hab ihR
    have hprog : Program.prodListCompile o a b hoa hob hab (all.map Prod.fst) =
        Program.mulCompile o a b hoa hob
          (Program.prodListCompile a b o hab hoa.symm hob.symm (left.map Prod.fst))
          (Program.prodListCompile b o a hob.symm hab.symm hoa (right.map Prod.fst)) := by
      conv_lhs => simp only [all, List.map_cons, Program.prodListCompile]
      simp only [left, right, mid, all, List.map_take, List.map_drop, List.length_map,
        List.length_cons, List.map_cons]
    rw [hprog]
    refine hmul.congr (fun x ↦ ?_)
    have hsplit : all = left ++ right := (List.take_append_drop mid all).symm
    change (left.map (fun e ↦ e.2 x)).prod * (right.map (fun e ↦ e.2 x)).prod =
      (all.map (fun e ↦ e.2 x)).prod
    conv_rhs => rw [hsplit, List.map_append, List.prod_append]
termination_by entries => entries.length

/-- Balanced-depth instruction-count bound for `prodListCompile`: if `fs.length ≤ 2 ^ d` and every
factor program into `[o, a, b]` has length at most `L`, then
`(prodListCompile o a b hoa hob hab fs).length + 2 ≤ 4 ^ d * (L + 3)`. -/
theorem length_prodListCompile_add_two_le :
    ∀ (d : ℕ) (fs : List (ρ → Program R ι ρ)) (L : ℕ)
      (o a b : ρ) (hoa : o ≠ a) (hob : o ≠ b) (hab : a ≠ b),
      fs.length ≤ 2 ^ d →
      (∀ P ∈ fs, ∀ r ∈ [o, a, b], (P r).length ≤ L) →
      (prodListCompile o a b hoa hob hab fs).length + 2 ≤ 4 ^ d * (L + 3)
  | d, [], L, o, a, b, hoa, hob, hab, _, _ => by
    rw [prodListCompile_nil, length_constProg]
    have h1 : 1 ≤ 4 ^ d := Nat.one_le_pow d 4 (by omega)
    nlinarith
  | d, [P], L, o, a, b, hoa, hob, hab, _, hL => by
    rw [prodListCompile_singleton]
    have hP : (P o).length ≤ L := hL P (by simp) o (by simp)
    have h1 : 1 ≤ 4 ^ d := Nat.one_le_pow d 4 (by omega)
    nlinarith
  | 0, P1 :: P2 :: rest, L, o, a, b, hoa, hob, hab, hlen, _ => by
    simp only [List.length_cons, pow_zero] at hlen
    omega
  | d + 1, P1 :: P2 :: rest, L, o, a, b, hoa, hob, hab, hlen, hL => by
    let all := P1 :: P2 :: rest
    let mid := all.length / 2
    let left := all.take mid
    let right := all.drop mid
    have hleft_le : left.length ≤ 2 ^ d := by
      simp only [left, List.length_take, mid, all, List.length_cons] at hlen ⊢
      have : 2 ^ (d + 1) = 2 * 2 ^ d := by ring
      omega
    have hright_le : right.length ≤ 2 ^ d := by
      simp only [right, List.length_drop, mid, all, List.length_cons] at hlen ⊢
      have : 2 ^ (d + 1) = 2 * 2 ^ d := by ring
      omega
    have hL_left : ∀ P ∈ left, ∀ r ∈ [a, b, o], (P r).length ≤ L := by
      intro P hP r hr
      refine hL P (List.mem_of_mem_take hP) r ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr ⊢
      tauto
    have hL_right : ∀ P ∈ right, ∀ r ∈ [b, o, a], (P r).length ≤ L := by
      intro P hP r hr
      refine hL P (List.mem_of_mem_drop hP) r ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr ⊢
      tauto
    have ihL := length_prodListCompile_add_two_le d left L a b o hab hoa.symm hob.symm
      hleft_le hL_left
    have ihR := length_prodListCompile_add_two_le d right L b o a hob.symm hab.symm hoa
      hright_le hL_right
    have hstep : prodListCompile o a b hoa hob hab (P1 :: P2 :: rest) =
        mulCompile o a b hoa hob
          (prodListCompile a b o hab hoa.symm hob.symm left)
          (prodListCompile b o a hob.symm hab.symm hoa right) := by
      conv_lhs => rw [prodListCompile]
    rw [hstep, length_mulCompile]
    have hpow : 4 ^ (d + 1) = 4 * 4 ^ d := by ring
    nlinarith

/-- Immediate corollary: `(prodListCompile o a b hoa hob hab fs).length ≤ 4 ^ d * (L + 3)`. -/
theorem length_prodListCompile_le (d : ℕ) (fs : List (ρ → Program R ι ρ)) (L : ℕ)
    (o a b : ρ) (hoa : o ≠ a) (hob : o ≠ b) (hab : a ≠ b)
    (hlen : fs.length ≤ 2 ^ d)
    (hL : ∀ P ∈ fs, ∀ r ∈ [o, a, b], (P r).length ≤ L) :
    (prodListCompile o a b hoa hob hab fs).length ≤ 4 ^ d * (L + 3) := by
  have h := length_prodListCompile_add_two_le d fs L o a b hoa hob hab hlen hL
  omega

/-- Transparent compiler for a `Fin m`-indexed ring product `∏ j : Fin m, f j x`. -/
def prodCompile (o a b : ρ) (hoa : o ≠ a) (hob : o ≠ b) (hab : a ≠ b)
    {m : ℕ} (Ps : Fin m → ρ → Program R ι ρ) : Program R ι ρ :=
  prodListCompile o a b hoa hob hab (List.ofFn Ps)

/-- Definitional unfolding of `Program.prodCompile`. -/
lemma prodCompile_def (o a b : ρ) (hoa : o ≠ a) (hob : o ≠ b) (hab : a ≠ b)
    {m : ℕ} (Ps : Fin m → ρ → Program R ι ρ) :
    prodCompile o a b hoa hob hab Ps = prodListCompile o a b hoa hob hab (List.ofFn Ps) := by
  rfl

/-- Instruction-count bound for `prodCompile` when `m ≤ 2 ^ d` and each factor has length
at most `L` into `[o, a, b]`. -/
theorem length_prodCompile_le (d : ℕ) {m : ℕ} (Ps : Fin m → ρ → Program R ι ρ) (L : ℕ)
    (o a b : ρ) (hoa : o ≠ a) (hob : o ≠ b) (hab : a ≠ b)
    (hm : m ≤ 2 ^ d) (hL : ∀ j : Fin m, ∀ r ∈ [o, a, b], (Ps j r).length ≤ L) :
    (prodCompile o a b hoa hob hab Ps).length ≤ 4 ^ d * (L + 3) := by
  rw [prodCompile_def]
  refine length_prodListCompile_le d (List.ofFn Ps) L o a b hoa hob hab ?_ ?_
  · simpa only [List.length_ofFn] using hm
  · intro P hP r hr
    simp only [List.mem_ofFn] at hP
    obtain ⟨j, rfl⟩ := hP
    exact hL j r hr

/-- Soundness of `prodCompile`: transparently computes `∏ j : Fin m, f j x` into `o`. -/
theorem Computes.prodCompile [DecidableEq ρ] (o a b : ρ) (hoa : o ≠ a) (hob : o ≠ b) (hab : a ≠ b)
    {m : ℕ} {Ps : Fin m → ρ → Program R ι ρ} {fs : Fin m → (ι → R) → R}
    (h : ∀ j : Fin m, ∀ r ∈ [o, a, b], (Ps j r).Computes r (fs j)) :
    (Program.prodCompile o a b hoa hob hab Ps).Computes o
      (fun x ↦ ∏ j : Fin m, fs j x) := by
  let entries : List ((ρ → Program R ι ρ) × ((ι → R) → R)) :=
    List.ofFn (fun j : Fin m ↦ (Ps j, fs j))
  have hent : ∀ e ∈ entries, ∀ r ∈ [o, a, b], (e.1 r).Computes r e.2 := by
    intro e he r hr
    simp only [entries, List.mem_ofFn] at he
    obtain ⟨j, rfl⟩ := he
    exact h j r hr
  have hmap : entries.map Prod.fst = List.ofFn Ps := by
    simp [entries, List.map_ofFn, Function.comp_def]
  have hmain := Computes.prodListCompile entries o a b hoa hob hab hent
  rw [hmap] at hmain
  refine hmain.congr (fun x ↦ ?_)
  simp [entries, List.map_ofFn, Function.comp_def, Fin.prod_ofFn]

/-- Transparent compiler for the `d`-th power `f x ^ d` using three registers `{o, a, b}`. -/
def powCompile (o a b : ρ) (hoa : o ≠ a) (hob : o ≠ b) (hab : a ≠ b)
    (P : ρ → Program R ι ρ) (d : ℕ) : Program R ι ρ :=
  prodListCompile o a b hoa hob hab (List.replicate d P)

/-- Definitional unfolding of `Program.powCompile`. -/
lemma powCompile_def (o a b : ρ) (hoa : o ≠ a) (hob : o ≠ b) (hab : a ≠ b)
    (P : ρ → Program R ι ρ) (d : ℕ) :
    powCompile o a b hoa hob hab P d =
      prodListCompile o a b hoa hob hab (List.replicate d P) := by
  rfl

/-- Instruction-count bound for `powCompile` when `k ≤ 2 ^ d` and `P` has length at most `L`
into `[o, a, b]`. -/
theorem length_powCompile_le (d k : ℕ) (P : ρ → Program R ι ρ) (L : ℕ)
    (o a b : ρ) (hoa : o ≠ a) (hob : o ≠ b) (hab : a ≠ b)
    (hk : k ≤ 2 ^ d) (hL : ∀ r ∈ [o, a, b], (P r).length ≤ L) :
    (powCompile o a b hoa hob hab P k).length ≤ 4 ^ d * (L + 3) := by
  rw [powCompile_def]
  refine length_prodListCompile_le d (List.replicate k P) L o a b hoa hob hab ?_ ?_
  · simpa only [List.length_replicate] using hk
  · intro Q hQ r hr
    rw [List.mem_replicate] at hQ
    rw [hQ.2]
    exact hL r hr

/-- Soundness of `powCompile`: transparently computes `f x ^ d` into `o`. -/
theorem Computes.powCompile [DecidableEq ρ] (o a b : ρ) (hoa : o ≠ a) (hob : o ≠ b) (hab : a ≠ b)
    {P : ρ → Program R ι ρ} {f : (ι → R) → R}
    (hP : ∀ r ∈ [o, a, b], (P r).Computes r f) (d : ℕ) :
    (Program.powCompile o a b hoa hob hab P d).Computes o (fun x ↦ f x ^ d) := by
  let entries := List.replicate d (P, f)
  have hent : ∀ e ∈ entries, ∀ r ∈ [o, a, b], (e.1 r).Computes r e.2 := by
    intro e he r hr
    rw [List.mem_replicate] at he
    rw [he.2]
    exact hP r hr
  have hmap : entries.map Prod.fst = List.replicate d P := by
    simp [entries]
  have hmain := Computes.prodListCompile entries o a b hoa hob hab hent
  rw [hmap] at hmain
  refine hmain.congr (fun x ↦ ?_)
  simp [entries]

/-- Transparent Horner compiler evaluating a univariate polynomial `p : R[X]` at a transparently
computable function `g x` using three registers `{o, a, b}` via coefficient-list recursion
`c_0 + g(x) * (c_1 + g(x) * (...))`. -/
def hornerListCompile (o a b : ρ) (hoa : o ≠ a) (hob : o ≠ b) (hab : a ≠ b)
    (Pg : ρ → Program R ι ρ) : List R → Program R ι ρ
  | [] => .nil
  | c :: cs =>
    let tail := hornerListCompile a b o hab hoa.symm hob.symm Pg cs
    (constProg o c).append (mulCompile o a b hoa hob tail (Pg b))

@[simp, grind =]
lemma hornerListCompile_nil (o a b : ρ) (hoa : o ≠ a) (hob : o ≠ b) (hab : a ≠ b)
    (Pg : ρ → Program R ι ρ) :
    hornerListCompile o a b hoa hob hab Pg [] = .nil := by
  rfl

@[simp, grind =]
lemma hornerListCompile_cons (o a b : ρ) (hoa : o ≠ a) (hob : o ≠ b) (hab : a ≠ b)
    (Pg : ρ → Program R ι ρ) (c : R) (cs : List R) :
    hornerListCompile o a b hoa hob hab Pg (c :: cs) =
      (constProg o c).append
        (mulCompile o a b hoa hob
          (hornerListCompile a b o hab hoa.symm hob.symm Pg cs) (Pg b)) := by
  rfl

/-- Soundness of `hornerListCompile`. -/
theorem Computes.hornerListCompile [DecidableEq ρ] (o a b : ρ) (hoa : o ≠ a) (hob : o ≠ b)
    (hab : a ≠ b) {Pg : ρ → Program R ι ρ} {g : (ι → R) → R}
    (hPg : ∀ r ∈ [o, a, b], (Pg r).Computes r g) :
    ∀ cs : List R,
      (Program.hornerListCompile o a b hoa hob hab Pg cs).Computes o
        (fun x ↦ cs.foldr (fun c acc ↦ c + g x * acc) 0)
  | [] => Computes.zero o
  | c :: cs => by
    have hPg_rot : ∀ r ∈ [a, b, o], (Pg r).Computes r g := by
      intro r hr
      refine hPg r ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr ⊢
      tauto
    have iht := Computes.hornerListCompile a b o hab hoa.symm hob.symm hPg_rot cs
    have hmul := iht.mulCompile hoa hob hab (hPg b (by simp))
    have hadd := (Computes.const o c).add hmul
    refine hadd.congr (fun x ↦ ?_)
    simp only [List.foldr_cons]
    ring

/-- Transparent compiler evaluating any univariate polynomial `p : R[X]` at `g x` using only
three registers `{o, a, b}`. -/
noncomputable def hornerCompile (o a b : ρ) (hoa : o ≠ a) (hob : o ≠ b) (hab : a ≠ b)
    (Pg : ρ → Program R ι ρ) (p : R[X]) : Program R ι ρ :=
  hornerListCompile o a b hoa hob hab Pg (List.ofFn fun i : Fin (p.natDegree + 1) ↦ p.coeff i.1)

/-- Definitional unfolding of `Program.hornerCompile`. -/
lemma hornerCompile_def (o a b : ρ) (hoa : o ≠ a) (hob : o ≠ b) (hab : a ≠ b)
    (Pg : ρ → Program R ι ρ) (p : R[X]) :
    hornerCompile o a b hoa hob hab Pg p =
      hornerListCompile o a b hoa hob hab Pg
        (List.ofFn fun i : Fin (p.natDegree + 1) ↦ p.coeff i.1) := by
  rfl

private lemma foldr_ofFn_eq_sum (z : R) :
    ∀ (n : ℕ) (c : ℕ → R),
      (List.ofFn fun i : Fin n ↦ c i.1).foldr (fun a acc ↦ a + z * acc) 0 =
        ∑ i ∈ Finset.range n, c i * z ^ i
  | 0, _ => by simp
  | n + 1, c => by
    rw [List.ofFn_succ, List.foldr_cons]
    have hsub : (fun i : Fin n ↦ c (i.succ : ℕ)) = (fun i : Fin n ↦ c (i.1 + 1)) := by
      funext i; rfl
    rw [hsub, foldr_ofFn_eq_sum z n (fun k ↦ c (k + 1)), Finset.sum_range_succ',
      pow_zero, mul_one, add_comm, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring

private lemma foldr_coeff_ofFn_eq_eval (p : R[X]) (z : R) :
    (List.ofFn fun i : Fin (p.natDegree + 1) ↦ p.coeff i.1).foldr
      (fun c acc ↦ c + z * acc) 0 = p.eval z := by
  rw [foldr_ofFn_eq_sum, Polynomial.eval_eq_sum, Polynomial.sum_def]
  symm
  refine Finset.sum_subset (fun i hi ↦ ?_) (fun i _ hi ↦ ?_)
  · rw [Finset.mem_range, Nat.lt_succ_iff]
    by_contra hlt
    push Not at hlt
    exact (Polynomial.mem_support_iff.mp hi) (Polynomial.coeff_eq_zero_of_natDegree_lt hlt)
  · rw [Polynomial.mem_support_iff, not_not] at hi
    rw [hi, zero_mul]

/-- Soundness of `hornerCompile`: transparently computes `fun x ↦ p.eval (g x)` into `o`. -/
theorem Computes.hornerCompile [DecidableEq ρ] (o a b : ρ) (hoa : o ≠ a) (hob : o ≠ b)
    (hab : a ≠ b) {Pg : ρ → Program R ι ρ} {g : (ι → R) → R}
    (hPg : ∀ r ∈ [o, a, b], (Pg r).Computes r g) (p : R[X]) :
    (Program.hornerCompile o a b hoa hob hab Pg p).Computes o (fun x ↦ p.eval (g x)) :=
  (Computes.hornerListCompile o a b hoa hob hab hPg _).congr
    (fun x ↦ foldr_coeff_ofFn_eq_eval p (g x))

end IteratedProducts

end Program

/-! ### Non-Vacuity Examples -/

private example :
    let Pg : Program ℤ (Fin 2) (Fin 3) := Program.inputProg 1 1 0
    let Ph : Program ℤ (Fin 2) (Fin 3) := Program.inputProg 2 1 1
    let P := Program.mulCompile 0 1 2 (by decide) (by decide) Pg Ph
    P.Computes 0 (fun x ↦ x 0 * x 1) ∧ P.length = 8 := by
  refine ⟨?_, by simp [Program.mulCompile]⟩
  have h1 : (Program.inputProg 1 (1 : ℤ) (0 : Fin 2) : Program ℤ (Fin 2) (Fin 3)).Computes 1
      (fun x ↦ x 0) := (Program.Computes.input 1 1 0).congr (fun x ↦ one_mul _)
  have h2 : (Program.inputProg 2 (1 : ℤ) (1 : Fin 2) : Program ℤ (Fin 2) (Fin 3)).Computes 2
      (fun x ↦ x 1) := (Program.Computes.input 2 1 1).congr (fun x ↦ one_mul _)
  exact h1.mulCompile (by decide) (by decide) (by decide) h2

private example (m : ℕ) :
    let Ps : Fin 3 → Fin 3 → Program (ZMod m) (Fin 3) (Fin 3) :=
      fun j r ↦ Program.inputProg r 1 j
    (Program.prodCompile 0 1 2 (by decide) (by decide) (by decide) Ps).Computes 0
      (fun x ↦ ∏ j : Fin 3, x j) := by
  refine Program.Computes.prodCompile 0 1 2 (by decide) (by decide) (by decide) ?_
  intro j r _
  exact (Program.Computes.input r 1 j).congr (fun x ↦ one_mul _)

end PaperLib.Computability.Catalytic
