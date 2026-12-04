/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import CslibFrontier.Computability.Complexity.Classes.PP
public import CslibFrontier.Computability.Complexity.Problems.Permanent.ZeroOne
public import PaperLib.Computability.Complexity.ModularCRT

import CslibFrontier.Computability.Complexity.Classes.PP.Characterization
import CslibFrontier.Computability.Complexity.Classes.SharpP.Closure
import CslibFrontier.Computability.Complexity.Classes.SharpP.PolyTime
import CslibFrontier.Computability.Complexity.Problems.Permanent.Valiant
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.OfBits
import CslibFrontier.Foundations.Data.Matrix.Permanent.Blocks
import CslibFrontier.Foundations.Data.Matrix.Permanent.Split
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# LFKN Permanent Interactive Verification and Fixed-Width `PP` Threshold Reductions

Building on `PaperLib.Computability.Complexity.ModularCRT`, this module formalizes the algebraic
core of the Lund–Fortnow–Karloff–Nisan (LFKN) permanent interactive proof protocol together with
fixed-width `PP` permanent-threshold encodings, strictly under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

1. **Row-0 Laplace expansion and LFKN permanent interactive verification**
   (`permanent_laplace_row0`, `minorRow0Nat`, `curveMatrixNat`, `exists_curvePermPoly`,
   `lfknRoundCheck`, `lfknRoundNext`, `lfknRound_honest`, `card_lfkn_round_bad_le`): reducing a
   `(k + 1) × (k + 1)` permanent claim over `ZMod p` to a `k × k` permanent claim along the
   degree-`k` Lagrange matrix curve through row-`0` minors, with exact completeness and per-round
   soundness error at most `k ^ 2 / p`.
2. **Uniform-dimension Valiant `PP` reduction and fixed-width permanent-threshold `PP` language**
   (`padBoolTable`, `exists_pp_zeroOnePermanent_reduction`, `padNatTable`, `encFixedPermQuery`,
   `decFixedPermQuery`, `fixedPermGELang`, `fixedPermGELang_mem_PP`): every language in `PP` reduces
   in polynomial time to a single `N(|x|) × N(|x|)` 0/1 matrix permanent, and fixed-width padded
   natural-number permanent-threshold queries lie in `PP`.

## Main definitions

* `PaperLib.Computability.Complexity.minorRow0Nat`,
  `PaperLib.Computability.Complexity.curveMatrixNat`: row-0 minor and degree-`k` Lagrange curve of
  row-0 minors modulo `p`.
* `PaperLib.Computability.Complexity.lfknRoundCheck`,
  `PaperLib.Computability.Complexity.lfknRoundNext`: LFKN permanent interactive proof verifier
  check and state transition.
* `PaperLib.Computability.Complexity.padBoolTable`,
  `PaperLib.Computability.Complexity.padNatTable`: identity-block padding preserving permanents.
* `PaperLib.Computability.Complexity.encFixedPermQuery`,
  `PaperLib.Computability.Complexity.decFixedPermQuery`,
  `PaperLib.Computability.Complexity.fixedPermGELang`: fixed-width permanent-threshold encoding and
  `PP` decision problem.

## Main results

* `PaperLib.Computability.Complexity.permanent_laplace_row0`: row-0 Laplace expansion of
  `Matrix.permanent`.
* `PaperLib.Computability.Complexity.lfknRound_honest`,
  `PaperLib.Computability.Complexity.card_lfkn_round_bad_le`: completeness and per-round soundness
  (`≤ k ^ 2` bad challenges in `Fin p`) of the LFKN permanent interactive proof step.
* `PaperLib.Computability.Complexity.exists_pp_zeroOnePermanent_reduction`: uniform-dimension
  Valiant `PP` reduction to a single 0/1 matrix permanent.
* `PaperLib.Computability.Complexity.fixedPermGELang_mem_PP`: membership of `fixedPermGELang` in
  `PP`.

## References

* C. Lund, L. Fortnow, H. Karloff, and N. Nisan, *Algebraic Methods for Interactive Proof Systems*
  (1992), Journal of the ACM 39(4), 859–868, doi:10.1145/146585.146605.
* L. G. Valiant, *The complexity of computing the permanent* (1979), Theoretical Computer Science
  8(2), 189–201, doi:10.1016/0304-3975(79)90044-6.

## Tags

permanent, interactive proofs, LFKN protocol, Laplace expansion, Valiant theorem, PP
-/

public section

namespace PaperLib.Computability.Complexity

open Cslib Cslib.Complexity Finset Matrix Polynomial
open _root_.Turing.MultiTapeTM
  (ComputableInPolyTime Decoder encBits encBool encList encNat encPair encUnary ofBits
    ofBits_lowBits)

/-! ### 1. Row-0 Laplace expansion and LFKN permanent interactive verification -/

/-- **Row-0 Laplace expansion of the matrix permanent** on `Fin (k + 1)`. -/
theorem permanent_laplace_row0 {R : Type*} [CommSemiring R] {k : ℕ}
    (A : Matrix (Fin (k + 1)) (Fin (k + 1)) R) :
    A.permanent = ∑ j : Fin (k + 1), A 0 j * (A.submatrix Fin.succ j.succAbove).permanent := by
  rw [Matrix.permanent_eq_permOn, Matrix.permOn_laplace A (mem_univ (0 : Fin (k + 1))) univ]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  congr 1
  rw [Matrix.permanent_eq_permOn]
  simp only [Matrix.permOn]
  have hsucc_mem (i : Fin k) : i.succ ∈ (univ : Finset (Fin (k + 1))).erase 0 :=
    mem_erase.mpr ⟨Fin.succ_ne_zero i, mem_univ _⟩
  have hsuccAbove_mem (i : Fin k) : j.succAbove i ∈ (univ : Finset (Fin (k + 1))).erase j :=
    mem_erase.mpr ⟨Fin.succAbove_ne j i, mem_univ _⟩
  have hbij :
      ∀ f ∈ Matrix.bijOn (univ.erase (0 : Fin (k + 1))) (univ.erase j),
        ∃ g : Fin k → Fin k,
          g ∈ Matrix.bijOn univ univ ∧ ∀ i : Fin k, f i.succ = j.succAbove (g i) := by
    intro f hf
    obtain ⟨hm, hinj, hsurj, _⟩ := Matrix.mem_bijOn.mp hf
    have hex (i : Fin k) : ∃ y : Fin k, j.succAbove y = f i.succ := by
      have hne : f i.succ ≠ j := (mem_erase.mp (hm i.succ (hsucc_mem i))).1
      exact Fin.exists_succAbove_eq hne
    choose g hg using hex
    refine ⟨g, Matrix.mem_bijOn.mpr
      ⟨fun _ _ ↦ mem_univ _, ?_, ?_, fun i hi ↦ absurd (mem_univ i) hi⟩,
      fun i ↦ (hg i).symm⟩
    · intro a _ b _ hab
      have hfa : f a.succ = f b.succ := by rw [← hg a, ← hg b, hab]
      exact Fin.succ_injective _ (hinj _ (hsucc_mem a) _ (hsucc_mem b) hfa)
    · intro y _
      obtain ⟨x, hx, hfx⟩ := hsurj (j.succAbove y) (hsuccAbove_mem y)
      obtain ⟨a, rfl⟩ := Fin.exists_succ_eq.mpr (mem_erase.mp hx).1
      refine ⟨a, mem_univ _, Fin.succAbove_right_injective (hg a |>.trans hfx)⟩
  let toBig (g : Fin k → Fin k) : Fin (k + 1) → Fin (k + 1) := fun x ↦
    if hx : x = 0 then 0 else j.succAbove (g (x.pred hx))
  have htoBig_mem {g : Fin k → Fin k} (hg : g ∈ Matrix.bijOn univ univ) :
      toBig g ∈ Matrix.bijOn (univ.erase (0 : Fin (k + 1))) (univ.erase j) := by
    obtain ⟨_, hinj, hsurj, _⟩ := Matrix.mem_bijOn.mp hg
    refine Matrix.mem_bijOn.mpr ⟨?_, ?_, ?_, ?_⟩
    · intro x hx
      have hx0 : x ≠ 0 := (mem_erase.mp hx).1
      simp only [toBig, hx0, ↓reduceDIte]
      exact hsuccAbove_mem _
    · intro x hx y hy hxy
      have hx0 : x ≠ 0 := (mem_erase.mp hx).1
      have hy0 : y ≠ 0 := (mem_erase.mp hy).1
      simp only [toBig, hx0, hy0, ↓reduceDIte] at hxy
      have := hinj _ (mem_univ _) _ (mem_univ _) (Fin.succAbove_right_injective hxy)
      have h1 : (x.pred hx0).succ = (y.pred hy0).succ := congrArg Fin.succ this
      simpa using h1
    · intro t ht
      obtain ⟨y, rfl⟩ := Fin.exists_succAbove_eq (mem_erase.mp ht).1
      obtain ⟨a, _, ha⟩ := hsurj y (mem_univ y)
      exact ⟨a.succ, hsucc_mem a, by simp [toBig, ha]⟩
    · intro x hx
      have hx0 : x = 0 := by
        by_contra hne; exact hx (mem_erase.mpr ⟨hne, mem_univ x⟩)
      simp [toBig, hx0]
  refine Finset.sum_bij'
    (fun f hf ↦ Classical.choose (hbij f hf))
    (fun g _ ↦ toBig g)
    (fun f hf ↦ (Classical.choose_spec (hbij f hf)).1)
    (fun _ hg ↦ htoBig_mem hg)
    (fun f hf ↦ ?_)
    (fun g hg ↦ ?_)
    (fun f hf ↦ ?_)
  · funext x
    by_cases hx : x = 0
    · subst hx
      simp only [toBig, ↓reduceDIte]
      exact ((Matrix.mem_bijOn.mp hf).2.2.2 0 (by simp)).symm
    · simp only [toBig, hx, ↓reduceDIte]
      have hspec := (Classical.choose_spec (hbij f hf)).2 (x.pred hx)
      simpa using hspec.symm
  · funext i
    have hspec := (Classical.choose_spec (hbij (toBig g) (htoBig_mem hg))).2 i
    have hto : toBig g i.succ = j.succAbove (g i) := by simp [toBig]
    exact Fin.succAbove_right_injective (hspec.symm.trans hto)
  · have hspec := (Classical.choose_spec (hbij f hf)).2
    have hprod_eq :
        ∏ x ∈ (univ : Finset (Fin (k + 1))).erase 0, A x (f x) =
          ∏ i : Fin k, A i.succ (f i.succ) := by
      refine Finset.prod_bij (fun x hx ↦ x.pred (mem_erase.mp hx).1)
        (fun _ _ ↦ mem_univ _)
        (fun x hx y hy h ↦ by have := congrArg Fin.succ h; simpa using this)
        (fun i _ ↦ ⟨i.succ, hsucc_mem i, by simp⟩)
        (fun x hx ↦ by simp)
    rw [hprod_eq]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    simp [Matrix.submatrix_apply, hspec i]

/-- Row-0, column-`j` minor of a `k × k` table (size `(k - 1) × (k - 1)`). -/
def minorRow0Nat (k : ℕ) (A : List (List ℕ)) (j : ℕ) : List (List ℕ) :=
  (List.range (k - 1)).map fun r ↦
    (List.range (k - 1)).map fun c ↦
      (A.getD (r + 1) []).getD (if c < j then c else c + 1) 0

theorem tableMatrixMod_minorRow0Nat {p k : ℕ} (A : List (List ℕ)) (j : Fin (k + 1)) :
    tableMatrixMod p k (minorRow0Nat (k + 1) A j.val) =
      (tableMatrixMod p (k + 1) A).submatrix Fin.succ j.succAbove := by
  ext r c
  simp only [tableMatrixMod_apply, minorRow0Nat, Matrix.submatrix_apply,
    Nat.add_sub_cancel, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range r.2,
    List.getElem?_range c.2, Option.map_some, Option.getD_some, Fin.val_succ, Fin.succAbove]
  by_cases hcj : c.val < j.val
  · have hcast : c.castSucc < j := hcj
    simp [hcj, hcast]
  · have hcast : ¬ c.castSucc < j := hcj
    simp [hcj, hcast]

/-- Degree-`(k - 1)` Lagrange matrix curve interpolating the `k` row-0 minors of `A` at nodes
`1, ..., k` modulo `p`, evaluated at `t`. -/
def curveMatrixNat (k p : ℕ) (A : List (List ℕ)) (t : ℕ) : List (List ℕ) :=
  let nodes := (List.range k).map (· + 1)
  (List.range (k - 1)).map fun r ↦
    (List.range (k - 1)).map fun c ↦
      let vals := (List.range k).map fun j ↦
        (A.getD (r + 1) []).getD (if c < j then c else c + 1) 0
      lagrangeEvalNat p nodes vals t

/-- **Algebraic permanent curve polynomial**: for `p.Prime`, `k + 1 < p`, and any
`(k + 1) × (k + 1)` table `A`, `t ↦ perm(curveMatrixNat (k + 1) p A t)` is the evaluation of a
univariate polynomial `Q : (ZMod p)[X]` of degree at most `k ^ 2` whose values at `j + 1`
(`j : Fin (k + 1)`) equal the row-0 minor permanents of `A`. -/
theorem exists_curvePermPoly {p k : ℕ} (hp : p.Prime) (hkp : k + 1 < p) (A : List (List ℕ)) :
    ∃ Q : (ZMod p)[X], Q.natDegree ≤ k ^ 2 ∧
      (∀ t : ℕ, Q.eval (t : ZMod p) =
        (tableMatrixMod p k (curveMatrixNat (k + 1) p A t)).permanent) ∧
      (∀ j : Fin (k + 1), Q.eval ((j.val + 1 : ℕ) : ZMod p) =
        ((tableMatrixMod p (k + 1) A).submatrix Fin.succ j.succAbove).permanent) := by
  have : Fact p.Prime := ⟨hp⟩
  let v : Fin (k + 1) → ZMod p := fun j ↦ ((j.val + 1 : ℕ) : ZMod p)
  have hvinj : Function.Injective v := by
    intro a b hab
    have hval := congrArg ZMod.val hab
    rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)] at hval
    exact Fin.ext (by omega)
  let entryPoly (r c : Fin k) : (ZMod p)[X] :=
    Lagrange.interpolate univ v fun j : Fin (k + 1) ↦
      (((A.getD (r.val + 1) []).getD (if c.val < j.val then c.val else c.val + 1) 0 : ℕ) : ZMod p)
  have hentry_deg (r c : Fin k) : (entryPoly r c).natDegree ≤ k := by
    have hlt : (entryPoly r c).degree < (k + 1 : ℕ) := by
      have := Lagrange.degree_interpolate_lt (s := univ) (v := v)
        (fun j : Fin (k + 1) ↦
          (((A.getD (r.val + 1) []).getD (if c.val < j.val then c.val else c.val + 1) 0 : ℕ) :
            ZMod p))
        hvinj.injOn
      simpa only [card_univ, Fintype.card_fin] using this
    by_cases h0 : entryPoly r c = 0
    · simp [h0]
    · have := (Polynomial.natDegree_lt_iff_degree_lt h0).mpr hlt
      omega
  have hentry_eval_node (r c : Fin k) (j : Fin (k + 1)) :
      (entryPoly r c).eval (v j) =
        ((tableMatrixMod p (k + 1) A).submatrix Fin.succ j.succAbove) r c := by
    rw [Lagrange.eval_interpolate_at_node _ hvinj.injOn (mem_univ j)]
    simp only [tableMatrixMod_apply, Matrix.submatrix_apply, Fin.val_succ, Fin.succAbove]
    by_cases hcj : c.val < j.val
    · have hcast : c.castSucc < j := hcj; simp [hcj, hcast]
    · have hcast : ¬ c.castSucc < j := hcj; simp [hcj, hcast]
  have hentry_eval_nat (r c : Fin k) (t : ℕ) :
      (entryPoly r c).eval (t : ZMod p) =
        tableMatrixMod p k (curveMatrixNat (k + 1) p A t) r c := by
    let xs := (List.range (k + 1)).map (· + 1)
    let ys := (List.range (k + 1)).map fun j ↦
      (A.getD (r.val + 1) []).getD (if c.val < j then c.val else c.val + 1) 0
    have hxs_len : xs.length = k + 1 := by simp [xs]
    have hinj_xs : ∀ a b : Fin xs.length, (xs[a.val] : ZMod p) = (xs[b.val] : ZMod p) → a = b := by
      intro a b hab
      have ha : a.val < k + 1 := hxs_len ▸ a.2
      have hb : b.val < k + 1 := hxs_len ▸ b.2
      have h1 : xs[a.val] = a.val + 1 := by simp [xs]
      have h2 : xs[b.val] = b.val + 1 := by simp [xs]
      rw [h1, h2] at hab
      have hEq : (⟨a.val, ha⟩ : Fin (k + 1)) = ⟨b.val, hb⟩ := hvinj hab
      have hval : a.val = b.val := congrArg (Fin.val : Fin (k + 1) → ℕ) hEq
      exact Fin.ext hval
    have hdeg_xs : (entryPoly r c).natDegree < xs.length := by
      rw [hxs_len]; exact Nat.lt_succ_of_le (hentry_deg r c)
    have hy_xs : ∀ j : Fin xs.length,
        (ys.getD j.val 0 : ZMod p) = (entryPoly r c).eval (xs[j.val] : ZMod p) := by
      intro j
      have hj : j.val < k + 1 := hxs_len ▸ j.2
      have h1 : xs[j.val] = j.val + 1 := by simp [xs]
      rw [h1]
      have hnode := Lagrange.eval_interpolate_at_node (s := univ) (v := v)
        (fun i : Fin (k + 1) ↦
          (((A.getD (r.val + 1) []).getD (if c.val < i.val then c.val else c.val + 1) 0 : ℕ) :
            ZMod p))
        hvinj.injOn (mem_univ (⟨j.val, hj⟩ : Fin (k + 1)))
      dsimp only [entryPoly]
      rw [show ((j.val + 1 : ℕ) : ZMod p) = v ⟨j.val, hj⟩ from rfl, hnode]
      simp [ys, List.getD_eq_getElem?_getD, hj]
    have hlag := cast_lagrangeEvalNat_eq_eval hp hinj_xs hdeg_xs hy_xs t
    rw [← hlag]
    simp only [tableMatrixMod_apply, curveMatrixNat, Nat.add_sub_cancel,
      List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range r.2,
      List.getElem?_range c.2, Option.map_some, Option.getD_some, xs, ys]
  let Q : (ZMod p)[X] := (Matrix.of entryPoly).permanent
  refine ⟨Q, ?_, ?_, ?_⟩
  · unfold Q Matrix.permanent
    refine (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun σ _ ↦ ?_)
    refine (Polynomial.natDegree_prod_le _ _).trans ?_
    calc
      ∑ i : Fin k, (entryPoly (σ i) i).natDegree
        ≤ ∑ _i : Fin k, k := Finset.sum_le_sum fun i _ ↦ hentry_deg (σ i) i
      _ = k ^ 2 := by simp [sq]
  · intro t
    simp only [Q, Matrix.permanent, eval_finsetSum, eval_prod, Matrix.of_apply]
    refine Finset.sum_congr rfl fun σ _ ↦ Finset.prod_congr rfl fun i _ ↦
      hentry_eval_nat (σ i) i t
  · intro j
    simp only [Q, Matrix.permanent, eval_finsetSum, eval_prod, Matrix.of_apply]
    refine Finset.sum_congr rfl fun σ _ ↦ Finset.prod_congr rfl fun i _ ↦
      hentry_eval_node (σ i) i j

/-- LFKN single-round sum check: verify `v ≡ ∑_{j < k} A[0, j] * msg[j] (mod p)`. -/
def lfknRoundCheck (k p v : ℕ) (A : List (List ℕ)) (msg : List ℕ) : Bool :=
  let s := ((List.range k).foldl (fun acc j ↦
    (acc + (((A.getD 0 []).getD j 0) % p) * (msg.getD j 0 % p)) % p) 0) % p
  decide (v % p = s)

/-- LFKN single-round state update on challenge `r`: `(curveMatrixNat k p A r, g(r))` where `g` is
interpolated from `msg` at nodes `1, ..., (k - 1) ^ 2 + 1`. -/
def lfknRoundNext (k p : ℕ) (A : List (List ℕ)) (msg : List ℕ) (r : ℕ) : List (List ℕ) × ℕ :=
  let degNodes := (List.range ((k - 1) ^ 2 + 1)).map (· + 1)
  (curveMatrixNat k p A r, lagrangeEvalNat p degNodes msg r)

private lemma lfknRoundCheck_eq_true_iff {k p v : ℕ} (hp : p.Prime)
    (A : List (List ℕ)) (msg : List ℕ) :
    lfknRoundCheck (k + 1) p v A msg = true ↔
      (v : ZMod p) =
        ∑ j : Fin (k + 1),
          tableMatrixMod p (k + 1) A 0 j * (msg.getD j.val 0 : ZMod p) := by
  have : Fact p.Prime := ⟨hp⟩
  unfold lfknRoundCheck
  rw [decide_eq_true_eq]
  have hfold : ∀ m ≤ k + 1,
      (((List.range m).foldl (fun acc j ↦
          (acc + (((A.getD 0 []).getD j 0) % p) * (msg.getD j 0 % p)) % p) 0 : ℕ) : ZMod p) =
        ∑ j : Fin m,
          (((A.getD 0 []).getD j.val 0 : ℕ) : ZMod p) * (msg.getD j.val 0 : ZMod p) := by
    intro m _; induction m with
    | zero => simp
    | succ m ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ZMod.natCast_mod,
        Nat.cast_add, ih (by omega), Nat.cast_mul, ZMod.natCast_mod, ZMod.natCast_mod,
        Fin.sum_univ_castSucc]
      rfl
  constructor
  · intro h
    have hcast : ((v % p : ℕ) : ZMod p) = _ := congrArg (Nat.cast (R := ZMod p)) h
    rw [ZMod.natCast_mod, ZMod.natCast_mod, hfold (k + 1) le_rfl] at hcast
    simpa only [tableMatrixMod_apply, Fin.val_zero] using hcast
  · intro h
    have hcast : ((v % p : ℕ) : ZMod p) =
        ((((List.range (k + 1)).foldl (fun acc j ↦
          (acc + (((A.getD 0 []).getD j 0) % p) * (msg.getD j 0 % p)) % p) 0) % p : ℕ) :
            ZMod p) := by
      rw [ZMod.natCast_mod, ZMod.natCast_mod, hfold (k + 1) le_rfl]
      simpa only [tableMatrixMod_apply, Fin.val_zero] using h
    have hval := congrArg ZMod.val hcast
    rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_mod, Nat.mod_mod] at hval
    exact hval

/-- **LFKN single-round completeness**: when `v` equals `perm(A) mod p` and `msg[a]` equals
`perm(curveMatrixNat (k + 1) p A (a + 1)) mod p` for all `a < k ^ 2 + 1` (`1 ≤ k`), the round check
passes and for every challenge `r`, the updated claim equals `perm(A_next) mod p`. -/
theorem lfknRound_honest {p k v : ℕ} (hp : p.Prime) (hk : 1 ≤ k) (hkp : k ^ 2 + 1 < p)
    (A : List (List ℕ)) (msg : List ℕ)
    (hv : (v : ZMod p) = (tableMatrixMod p (k + 1) A).permanent)
    (hmsg : ∀ a : Fin (k ^ 2 + 1),
      (msg.getD a.val 0 : ZMod p) =
        (tableMatrixMod p k (curveMatrixNat (k + 1) p A (a.val + 1))).permanent) (r : ℕ) :
    lfknRoundCheck (k + 1) p v A msg = true ∧
      ((lfknRoundNext (k + 1) p A msg r).2 : ZMod p) =
        (tableMatrixMod p k (lfknRoundNext (k + 1) p A msg r).1).permanent := by
  have : Fact p.Prime := ⟨hp⟩
  have hk_le_sq : k + 1 ≤ k ^ 2 + 1 := by nlinarith
  have hkp1 : k + 1 < p := lt_of_le_of_lt hk_le_sq hkp
  obtain ⟨Q, hQdeg, hQeval, hQnode⟩ := exists_curvePermPoly hp hkp1 A
  refine ⟨?_, ?_⟩
  · rw [lfknRoundCheck_eq_true_iff hp, hv, permanent_laplace_row0]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    congr 1
    have hj_lt : j.val < k ^ 2 + 1 := lt_of_lt_of_le j.2 hk_le_sq
    rw [hmsg ⟨j.val, hj_lt⟩, ← hQeval (j.val + 1), hQnode j]
  · dsimp only [lfknRoundNext]
    rw [Nat.add_sub_cancel]
    let xs := (List.range (k ^ 2 + 1)).map (· + 1)
    have hxs_len : xs.length = k ^ 2 + 1 := by simp [xs]
    have hinj : ∀ a b : Fin xs.length, (xs[a.val] : ZMod p) = (xs[b.val] : ZMod p) → a = b := by
      intro a b hab
      have ha : a.val < k ^ 2 + 1 := hxs_len ▸ a.2
      have hb : b.val < k ^ 2 + 1 := hxs_len ▸ b.2
      have h1 : xs[a.val] = a.val + 1 := by simp [xs]
      have h2 : xs[b.val] = b.val + 1 := by simp [xs]
      rw [h1, h2] at hab
      have hval := congrArg ZMod.val hab
      rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega)] at hval
      exact Fin.ext (by omega)
    have hdeg_xs : Q.natDegree < xs.length := by rw [hxs_len]; exact Nat.lt_succ_of_le hQdeg
    have hy_xs : ∀ a : Fin xs.length,
        (msg.getD a.val 0 : ZMod p) = Q.eval (xs[a.val] : ZMod p) := by
      intro a
      have ha : a.val < k ^ 2 + 1 := hxs_len ▸ a.2
      have h1 : xs[a.val] = a.val + 1 := by simp [xs]
      rw [h1, hQeval (a.val + 1)]
      exact hmsg ⟨a.val, ha⟩
    rw [cast_lagrangeEvalNat_eq_eval hp hinj hdeg_xs hy_xs r, hQeval r]

/-- **LFKN single-round algebraic soundness**: if `(v : ZMod p) ≠ perm(A)` yet `lfknRoundCheck`
passes on `msg`, then at most `k ^ 2` challenges `r : Fin p` satisfy
`v_next(r) = perm(A_next(r))`. -/
theorem card_lfkn_round_bad_le {p k v : ℕ} (hp : p.Prime) (hk : 1 ≤ k) (hkp : k ^ 2 + 1 < p)
    (A : List (List ℕ)) (msg : List ℕ)
    (hfalse : (v : ZMod p) ≠ (tableMatrixMod p (k + 1) A).permanent)
    (hchk : lfknRoundCheck (k + 1) p v A msg = true) :
    ((univ : Finset (Fin p)).filter fun r : Fin p ↦
        ((lfknRoundNext (k + 1) p A msg r.val).2 : ZMod p) =
          (tableMatrixMod p k (lfknRoundNext (k + 1) p A msg r.val).1).permanent).card ≤
      k ^ 2 := by
  have : Fact p.Prime := ⟨hp⟩
  have hk_le_sq : k + 1 ≤ k ^ 2 + 1 := by nlinarith
  have hkp1 : k + 1 < p := lt_of_le_of_lt hk_le_sq hkp
  obtain ⟨Q, hQdeg, hQeval, hQnode⟩ := exists_curvePermPoly hp hkp1 A
  let nodes : Fin (k ^ 2 + 1) → ZMod p := fun a ↦ ((a.val + 1 : ℕ) : ZMod p)
  have hnodes_inj : Function.Injective nodes := by
    intro a b hab
    have hval := congrArg ZMod.val hab
    rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)] at hval
    exact Fin.ext (by omega)
  let G : (ZMod p)[X] := Lagrange.interpolate univ nodes fun a ↦ (msg.getD a.val 0 : ZMod p)
  have hGdeg : G.natDegree ≤ k ^ 2 := by
    have hlt : G.degree < (k ^ 2 + 1 : ℕ) := by
      have := Lagrange.degree_interpolate_lt (s := univ) (v := nodes)
        (fun a ↦ (msg.getD a.val 0 : ZMod p)) hnodes_inj.injOn
      simpa only [card_univ, Fintype.card_fin] using this
    by_cases h0 : G = 0
    · simp [h0]
    · exact Nat.lt_succ_iff.mp ((Polynomial.natDegree_lt_iff_degree_lt h0).mpr hlt)
  have hG_eval (r : Fin p) :
      ((lfknRoundNext (k + 1) p A msg r.val).2 : ZMod p) = G.eval (r.val : ZMod p) := by
    dsimp only [lfknRoundNext]
    rw [Nat.add_sub_cancel]
    let xs := (List.range (k ^ 2 + 1)).map (· + 1)
    have hxs_len : xs.length = k ^ 2 + 1 := by simp [xs]
    have hinj : ∀ a b : Fin xs.length, (xs[a.val] : ZMod p) = (xs[b.val] : ZMod p) → a = b := by
      intro a b hab
      have ha : a.val < k ^ 2 + 1 := hxs_len ▸ a.2
      have hb : b.val < k ^ 2 + 1 := hxs_len ▸ b.2
      have h1 : xs[a.val] = a.val + 1 := by simp [xs]
      have h2 : xs[b.val] = b.val + 1 := by simp [xs]
      rw [h1, h2] at hab
      have hEq : (⟨a.val, ha⟩ : Fin (k ^ 2 + 1)) = ⟨b.val, hb⟩ := hnodes_inj hab
      have hval : a.val = b.val := congrArg (Fin.val : Fin (k ^ 2 + 1) → ℕ) hEq
      exact Fin.ext hval
    have hdeg_xs : G.natDegree < xs.length := by rw [hxs_len]; exact Nat.lt_succ_of_le hGdeg
    have hy_xs : ∀ a : Fin xs.length,
        (msg.getD a.val 0 : ZMod p) = G.eval (xs[a.val] : ZMod p) := by
      intro a
      have ha : a.val < k ^ 2 + 1 := hxs_len ▸ a.2
      have h1 : xs[a.val] = a.val + 1 := by simp [xs]
      rw [h1]
      have hnode := Lagrange.eval_interpolate_at_node (s := univ) (v := nodes)
        (fun i ↦ (msg.getD i.val 0 : ZMod p)) hnodes_inj.injOn (mem_univ (⟨a.val, ha⟩ : Fin _))
      dsimp only [G]
      rw [show ((a.val + 1 : ℕ) : ZMod p) = nodes ⟨a.val, ha⟩ from rfl, hnode]
    exact cast_lagrangeEvalNat_eq_eval hp hinj hdeg_xs hy_xs r.val
  have hGneQ : G - Q ≠ 0 := by
    intro h0
    have hGQ : G = Q := sub_eq_zero.mp h0
    have hchk_eq := (lfknRoundCheck_eq_true_iff hp A msg).mp hchk
    apply hfalse
    rw [hchk_eq, permanent_laplace_row0]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    congr 1
    have hj_lt : j.val < k ^ 2 + 1 := lt_of_lt_of_le j.2 hk_le_sq
    have hnode := Lagrange.eval_interpolate_at_node (s := univ) (v := nodes)
      (fun i ↦ (msg.getD i.val 0 : ZMod p)) hnodes_inj.injOn (mem_univ (⟨j.val, hj_lt⟩ : Fin _))
    have h1 : (msg.getD j.val 0 : ZMod p) = G.eval (nodes ⟨j.val, hj_lt⟩) := hnode.symm
    rw [h1, hGQ]
    exact hQnode j
  have hcast_inj : Function.Injective (fun r : Fin p ↦ (r.val : ZMod p)) := by
    intro a b hab
    have hval := congrArg ZMod.val hab
    rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt a.2, Nat.mod_eq_of_lt b.2] at hval
    exact Fin.ext hval
  let S := (univ : Finset (Fin p)).filter fun r : Fin p ↦
    ((lfknRoundNext (k + 1) p A msg r.val).2 : ZMod p) =
      (tableMatrixMod p k (lfknRoundNext (k + 1) p A msg r.val).1).permanent
  have himg_sub : S.image (fun r : Fin p ↦ (r.val : ZMod p)) ⊆ (G - Q).roots.toFinset := by
    intro x hx
    obtain ⟨r, hr, rfl⟩ := mem_image.mp hx
    rw [mem_filter] at hr
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hGneQ, Polynomial.IsRoot, Polynomial.eval_sub,
      sub_eq_zero, ← hG_eval r]
    exact hr.2.trans (hQeval r.val).symm
  calc
    S.card = (S.image (fun r : Fin p ↦ (r.val : ZMod p))).card :=
        (Finset.card_image_of_injective S hcast_inj).symm
    _ ≤ (G - Q).roots.toFinset.card := Finset.card_le_card himg_sub
    _ ≤ (G - Q).roots.card := Multiset.toFinset_card_le _
    _ ≤ (G - Q).natDegree := Polynomial.card_roots' _
    _ ≤ max G.natDegree Q.natDegree := Polynomial.natDegree_sub_le G Q
    _ ≤ k ^ 2 := max_le hGdeg hQdeg

theorem computableInPolyTime_curveMatrixNat {γ : Type} {enc : γ ↪ List Bool}
    {k p : γ → ℕ} {A : γ → List (List ℕ)} {t : γ → ℕ}
    (hk : ComputableInPolyTime k enc encUnary)
    (hp : ComputableInPolyTime p enc encUnary)
    (hA : ComputableInPolyTime A enc encNatTable)
    (ht : ComputableInPolyTime t enc encNat) :
    ComputableInPolyTime (fun c ↦ curveMatrixNat (k c) (p c) (A c) (t c)) enc encNatTable := by
  have hcell : ComputableInPolyTime
      (fun q : (γ × ℕ) × ℕ ↦
        let c := q.1.1
        let r := q.1.2
        let col := q.2
        let nodes := (List.range (k c)).map (· + 1)
        let vals := (List.range (k c)).map fun j ↦
          ((A c).getD (r + 1) []).getD (if col < j then col else col + 1) 0
        lagrangeEvalNat (p c) nodes vals (t c))
      (encPair (encPair enc encUnary) encUnary) encNat := by
    let encQ := encPair (encPair enc encUnary) encUnary
    have hnodes : ComputableInPolyTime
        (fun q : (γ × ℕ) × ℕ ↦ (List.range (k q.1.1)).map (· + 1)) encQ (encList encNat) := by
      have hstep : ComputableInPolyTime (fun s : ((γ × ℕ) × ℕ) × ℕ ↦ s.2 + 1)
          (encPair encQ encUnary) encNat :=
        ComputableInPolyTime.unary_to_binary.comp (by fun_prop)
      exact ComputableInPolyTime.mapWithInput
        (ComputableInPolyTime.range.comp (hk.comp (ComputableInPolyTime.fst _ _).fst')) hstep
    have hvals : ComputableInPolyTime
        (fun q : (γ × ℕ) × ℕ ↦
          (List.range (k q.1.1)).map fun j ↦
            ((A q.1.1).getD (q.1.2 + 1) []).getD (if q.2 < j then q.2 else q.2 + 1) 0)
        encQ (encList encNat) := by
      have hentry : ComputableInPolyTime
          (fun s : ((γ × ℕ) × ℕ) × ℕ ↦
            ((A s.1.1.1).getD (s.1.1.2 + 1) []).getD (if s.1.2 < s.2 then s.1.2 else s.1.2 + 1) 0)
          (encPair encQ encUnary) encNat := by
        have hA' : ComputableInPolyTime
            (fun s : ((γ × ℕ) × ℕ) × ℕ ↦ A s.1.1.1) (encPair encQ encUnary) encNatTable :=
          hA.comp (((ComputableInPolyTime.fst encQ encUnary).fst').fst')
        have hrow : ComputableInPolyTime
            (fun s : ((γ × ℕ) × ℕ) × ℕ ↦ (A s.1.1.1).getD (s.1.1.2 + 1) [])
            (encPair encQ encUnary) (encList encNat) := by fun_prop
        have hcol : ComputableInPolyTime
            (fun s : ((γ × ℕ) × ℕ) × ℕ ↦ if s.1.2 < s.2 then s.1.2 else s.1.2 + 1)
            (encPair encQ encUnary) encUnary := by fun_prop
        fun_prop
      exact ComputableInPolyTime.mapWithInput
        (ComputableInPolyTime.range.comp (hk.comp (ComputableInPolyTime.fst _ _).fst')) hentry
    exact computableInPolyTime_lagrangeEvalNat
      (hp.comp ((ComputableInPolyTime.fst (encPair enc encUnary) encUnary).fst')) hnodes hvals
      (ht.comp ((ComputableInPolyTime.fst (encPair enc encUnary) encUnary).fst'))
  unfold curveMatrixNat
  refine ComputableInPolyTime.mapWithInput (ComputableInPolyTime.range.comp (by fun_prop)) ?_
  exact ComputableInPolyTime.mapWithInput (ComputableInPolyTime.range.comp (by fun_prop)) hcell

theorem computableInPolyTime_lfknRoundCheck {γ : Type} {enc : γ ↪ List Bool}
    {k p v : γ → ℕ} {A : γ → List (List ℕ)} {msg : γ → List ℕ}
    (hk : ComputableInPolyTime k enc encUnary)
    (hp : ComputableInPolyTime p enc encUnary)
    (hv : ComputableInPolyTime v enc encNat)
    (hA : ComputableInPolyTime A enc encNatTable)
    (hmsg : ComputableInPolyTime msg enc (encList encNat)) :
    ComputableInPolyTime (fun c ↦ lfknRoundCheck (k c) (p c) (v c) (A c) (msg c)) enc encBool := by
  have hp_b := ComputableInPolyTime.unary_to_binary.comp hp
  have hterm : ComputableInPolyTime
      (fun q : γ × ℕ ↦ (((A q.1).getD 0 []).getD q.2 0 % p q.1) * ((msg q.1).getD q.2 0 % p q.1))
      (encPair enc encUnary) encNat := by
    have hp' : ComputableInPolyTime (fun q : γ × ℕ ↦ p q.1) (encPair enc encUnary) encNat :=
      hp_b.comp (.fst enc encUnary)
    have hA' : ComputableInPolyTime (fun q : γ × ℕ ↦ A q.1) (encPair enc encUnary) encNatTable :=
      hA.comp (.fst enc encUnary)
    have ha0j : ComputableInPolyTime (fun q : γ × ℕ ↦ ((A q.1).getD 0 []).getD q.2 0)
        (encPair enc encUnary) encNat := by fun_prop
    have hm_j : ComputableInPolyTime (fun q : γ × ℕ ↦ (msg q.1).getD q.2 0)
        (encPair enc encUnary) encNat := by fun_prop
    exact ComputableInPolyTime.binary_mul.comp
      ((ComputableInPolyTime.binary_mod.comp (ha0j.prod hp')).prod
        (ComputableInPolyTime.binary_mod.comp (hm_j.prod hp')))
  have hlist : ComputableInPolyTime
      (fun c ↦ (List.range (k c)).map fun j ↦
        (((A c).getD 0 []).getD j 0 % p c) * ((msg c).getD j 0 % p c))
      enc (encList encNat) :=
    ComputableInPolyTime.mapWithInput (ComputableInPolyTime.range.comp hk) hterm
  have hs := ComputableInPolyTime.binary_mod.comp
    ((ComputableInPolyTime.binary_sum.comp hlist).prod hp_b)
  have hv_mod := ComputableInPolyTime.binary_mod.comp (hv.prod hp_b)
  have heq : ComputableInPolyTime
      (fun c ↦ decide (v c % p c =
        ((List.range (k c)).map fun j ↦
          (((A c).getD 0 []).getD j 0 % p c) * ((msg c).getD j 0 % p c)).sum % p c))
      enc encBool := by
    have h1 := ComputableInPolyTime.binary_le.comp (hv_mod.prod hs)
    have h2 := ComputableInPolyTime.binary_le.comp (hs.prod hv_mod)
    convert ComputableInPolyTime.bool_and' h1 h2 using 1
    funext c
    rw [Bool.eq_iff_iff]
    simp only [Function.comp_apply, Bool.and_eq_true, decide_eq_true_eq]
    omega
  convert heq using 1
  funext c
  unfold lfknRoundCheck
  have hfold_mod : ∀ (l : List ℕ) (f : ℕ → ℕ) (init : ℕ),
      (l.foldl (fun acc j ↦ (acc + f j) % p c) init) % p c =
        (init + (l.map f).sum) % p c := by
    intro l f; induction l with
    | nil => intro init; simp
    | cons x xs ih =>
      intro init
      simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih]
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
  rw [hfold_mod, Nat.zero_add]

theorem computableInPolyTime_lfknRoundNext {γ : Type} {enc : γ ↪ List Bool}
    {k p r : γ → ℕ} {A : γ → List (List ℕ)} {msg : γ → List ℕ}
    (hk : ComputableInPolyTime k enc encUnary)
    (hp : ComputableInPolyTime p enc encUnary)
    (hA : ComputableInPolyTime A enc encNatTable)
    (hmsg : ComputableInPolyTime msg enc (encList encNat))
    (hr : ComputableInPolyTime r enc encNat) :
    ComputableInPolyTime (fun c ↦ lfknRoundNext (k c) (p c) (A c) (msg c) (r c))
      enc (encPair encNatTable encNat) := by
  have hcur := computableInPolyTime_curveMatrixNat hk hp hA hr
  have hnodes : ComputableInPolyTime
      (fun c ↦ (List.range ((k c - 1) ^ 2 + 1)).map (· + 1)) enc (encList encNat) := by
    have hstep : ComputableInPolyTime (fun q : γ × ℕ ↦ q.2 + 1) (encPair enc encUnary) encNat :=
      ComputableInPolyTime.unary_to_binary.comp (by fun_prop)
    exact ComputableInPolyTime.mapWithInput
      (ComputableInPolyTime.range.comp (by fun_prop)) hstep
  have hval := computableInPolyTime_lagrangeEvalNat hp hnodes hmsg hr
  exact hcur.prod hval

@[simp]
theorem length_curveMatrixNat (k p : ℕ) (A : List (List ℕ)) (t : ℕ) :
    (curveMatrixNat k p A t).length = k - 1 := by
  simp [curveMatrixNat]

theorem row_length_curveMatrixNat (k p : ℕ) (A : List (List ℕ)) (t r : ℕ) (hr : r < k - 1) :
    ((curveMatrixNat k p A t).getD r []).length = k - 1 := by
  simp [curveMatrixNat, List.getD_eq_getElem?_getD, hr]

theorem entry_lt_curveMatrixNat {k p : ℕ} (hp : 0 < p) (A : List (List ℕ)) (t r c : ℕ)
    (hr : r < k - 1) (hc : c < k - 1) :
    ((curveMatrixNat k p A t).getD r []).getD c 0 < p := by
  simp only [curveMatrixNat, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_range hr, List.getElem?_range hc, Option.map_some, Option.getD_some]
  exact lagrangeEvalNat_lt hp _ _ _

@[simp]
theorem lfknRoundNext_fst (k p : ℕ) (A : List (List ℕ)) (msg : List ℕ) (r : ℕ) :
    (lfknRoundNext k p A msg r).1 = curveMatrixNat k p A r := by
  rfl

theorem lfknRoundNext_snd_lt {k p : ℕ} (hp : 0 < p) (A : List (List ℕ)) (msg : List ℕ) (r : ℕ) :
    (lfknRoundNext k p A msg r).2 < p :=
  lagrangeEvalNat_lt hp _ _ _

/-! ### 2. Uniform-dimension Valiant `PP` reduction and fixed-width `PermGE ∈ PP` -/

/-- Pad a Boolean table `A` of size `m ≤ N` to an `N × N` Boolean table by adjoining an
`(N - m) × (N - m)` identity block, preserving `ZeroOnePermanent`. -/
def padBoolTable (N : ℕ) (A : List (List Bool)) : List (List Bool) :=
  (List.range N).map fun i ↦
    (List.range N).map fun j ↦
      if i < A.length then
        if j < A.length then (A.getD i []).getD j false else false
      else decide (i = j)

@[simp]
theorem length_padBoolTable (N : ℕ) (A : List (List Bool)) :
    (padBoolTable N A).length = N := by
  simp [padBoolTable]

theorem zeroOnePermanent_padBoolTable {N : ℕ} {A : List (List Bool)} (hN : A.length ≤ N) :
    ZeroOnePermanent (padBoolTable N A) = ZeroOnePermanent A := by
  let e : Fin (padBoolTable N A).length ≃ Fin A.length ⊕ Fin (N - A.length) :=
    (finCongr (length_padBoolTable N A)).trans
      ((finCongr (show N = A.length + (N - A.length) by omega)).trans finSumFinEquiv.symm)
  have heL (i : Fin A.length) : (e.symm (Sum.inl i)).val = i.val := by simp [e]
  have heR (i : Fin (N - A.length)) : (e.symm (Sum.inr i)).val = A.length + i.val := by simp [e]
  have hcell (r c : Fin (padBoolTable N A).length) :
      boolTableMatrix (padBoolTable N A) r c =
        (if r.val < A.length then
          if c.val < A.length then (A.getD r.val []).getD c.val false else false
        else decide (r.val = c.val)).toNat := by
    have hc : c.val < N := by simpa only [length_padBoolTable] using c.2
    rw [boolTableMatrix_apply]
    change (((padBoolTable N A)[r.val]'r.2).getD c.val false).toNat = _
    simp only [padBoolTable, List.getElem_map, List.getElem_range, List.getD_eq_getElem?_getD,
      List.getElem?_map, List.getElem?_range hc, Option.map_some, Option.getD_some]
  have hsub : (boolTableMatrix (padBoolTable N A)).submatrix e.symm e.symm =
      Matrix.fromBlocks (boolTableMatrix A) 0 0 (1 : Matrix (Fin (N - A.length)) _ ℕ) := by
    ext i j
    rcases i with i | i <;> rcases j with j | j
    · rw [Matrix.submatrix_apply, hcell, heL, heL, Matrix.fromBlocks_apply₁₁,
        boolTableMatrix_apply]
      simp [i.2, j.2, List.getD_eq_getElem?_getD]
    · rw [Matrix.submatrix_apply, hcell, heL, heR, Matrix.fromBlocks_apply₁₂, Matrix.zero_apply]
      simp [i.2, show ¬ A.length + j.val < A.length by omega]
    · rw [Matrix.submatrix_apply, hcell, heR, heL, Matrix.fromBlocks_apply₂₁, Matrix.zero_apply]
      simp [show ¬ A.length + i.val < A.length by omega,
        show ¬ A.length + i.val = j.val by omega]
    · rw [Matrix.submatrix_apply, hcell, heR, heR, Matrix.fromBlocks_apply₂₂, Matrix.one_apply]
      simp only [show ¬ A.length + i.val < A.length by omega, ↓reduceIte]
      by_cases hij : i = j
      · subst hij; simp
      · have hne : i.val ≠ j.val := fun h ↦ hij (Fin.ext h)
        simp [hij, hne]
  have hperm := Matrix.permanent_submatrix_equiv e.symm (boolTableMatrix (padBoolTable N A))
  rw [ZeroOnePermanent, ZeroOnePermanent, ← hperm, hsub, Matrix.permanent_fromBlocks_zero,
    Matrix.permanent_one, mul_one]

/-- **Uniform-dimension Valiant `PP` reduction**: every `L ∈ PP encBits` reduces in polynomial time
to a single `N(|x|) × N(|x|)` 0/1 matrix `mat x` (`1 ≤ N n`) plus a polynomial-time post-decision
predicate `decidePost (x, ZeroOnePermanent (mat x))`. -/
theorem exists_pp_zeroOnePermanent_reduction {L : Set (List Bool)} (hL : L ∈ PP encBits) :
    ∃ (N : ℕ → ℕ) (mat : List Bool → List (List Bool)) (decidePost : List Bool × ℕ → Bool),
      ComputableInPolyTime N encUnary encUnary ∧
      ComputableInPolyTime mat encBits encBoolTable ∧
      ComputableInPolyTime decidePost (encPair encBits encNat) encBool ∧
      (∀ n, 1 ≤ N n) ∧
      (∀ x, (mat x).length = N x.length) ∧
      (∀ x, x ∈ L ↔ decidePost (x, ZeroOnePermanent (mat x)) = true) := by
  obtain ⟨f, hf, q, hLq⟩ := mem_PP_iff_exists_SharpP.mp hL
  obtain ⟨r, post, hr, hpost, hrf⟩ := zeroOnePermanent_sharpPMetricComplete.2 _ _ hf
  have hrlen : ComputableInPolyTime (fun x : List Bool ↦ (r x).length) encBits encUnary := by
    fun_prop
  obtain ⟨cN, dN, hpN⟩ := hrlen.polyBounded.exists_le
  let N (n : ℕ) : ℕ := cN * (n + 1) ^ dN + 1
  have hN_poly : ComputableInPolyTime N encUnary encUnary := by
    have hpow : ComputableInPolyTime (fun n : ℕ ↦ (n + 1) ^ dN) encUnary encUnary := by
      clear * -
      induction dN with
      | zero => simpa using ComputableInPolyTime.const 1
      | succ k ih =>
        have h1 : ComputableInPolyTime (fun n : ℕ ↦ n + 1) encUnary encUnary := by fun_prop
        simpa [pow_succ, Function.comp_def] using
          ComputableInPolyTime.unary_mul.comp (ih.prod h1)
    dsimp [N]; fun_prop
  let mat (x : List Bool) : List (List Bool) := padBoolTable (N x.length) (r x)
  have hmat_poly : ComputableInPolyTime mat encBits encBoolTable := by
    have hN_x : ComputableInPolyTime (fun x : List Bool ↦ N x.length) encBits encUnary :=
      hN_poly.comp ComputableInPolyTime.length_bits
    dsimp only [mat]; unfold padBoolTable
    refine ComputableInPolyTime.mapWithInput (ComputableInPolyTime.range.comp hN_x) ?_
    refine ComputableInPolyTime.mapWithInput
      (ComputableInPolyTime.range.comp (hN_x.comp (.fst encBits encUnary))) ?_
    have hr' : ComputableInPolyTime (fun s : (List Bool × ℕ) × ℕ ↦ r s.1.1)
        (encPair (encPair encBits encUnary) encUnary) encBoolTable :=
      hr.comp ((ComputableInPolyTime.fst (encPair encBits encUnary) encUnary).fst')
    fun_prop
  let decidePost (p : List Bool × ℕ) : Bool :=
    decide (2 ^ q.eval p.1.length < 2 * post p)
  have hdec_poly : ComputableInPolyTime decidePost (encPair encBits encNat) encBool := by
    have hq_un : ComputableInPolyTime (fun p : List Bool × ℕ ↦ q.eval p.1.length)
        (encPair encBits encNat) encUnary := by fun_prop
    have hpow := ComputableInPolyTime.binary_two_pow.comp hq_un
    have h2p := ComputableInPolyTime.binary_mul.comp ((ComputableInPolyTime.const 2).prod hpost)
    exact ComputableInPolyTime.binary_lt' hpow h2p
  refine ⟨N, mat, decidePost, hN_poly, hmat_poly, hdec_poly, fun n ↦ Nat.succ_pos _,
    fun x ↦ length_padBoolTable _ _, fun x ↦ ?_⟩
  have hr_le : (r x).length ≤ N x.length := by
    have := hpN x
    simp only [Turing.MultiTapeTM.encBits_apply] at this
    dsimp [N]; omega
  rw [hLq x, hrf x, ← zeroOnePermanent_padBoolTable hr_le]
  simp [decidePost, mat]

/-- Pad a natural-number table `A` of size `m ≤ N` to an `N × N` table by adjoining an
`(N - m) × (N - m)` identity block, preserving `NatPermanent`. -/
def padNatTable (N : ℕ) (A : List (List ℕ)) : List (List ℕ) :=
  (List.range N).map fun i ↦
    (List.range N).map fun j ↦
      if i < A.length then
        if j < A.length then (A.getD i []).getD j 0 else 0
      else if i = j then 1 else 0

@[simp]
theorem length_padNatTable (N : ℕ) (A : List (List ℕ)) :
    (padNatTable N A).length = N := by
  simp [padNatTable]

theorem row_length_padNatTable (N : ℕ) (A : List (List ℕ)) (i : ℕ) (hi : i < N) :
    ((padNatTable N A).getD i []).length = N := by
  simp [padNatTable, List.getD_eq_getElem?_getD, hi]

theorem entry_lt_padNatTable {N B : ℕ} {A : List (List ℕ)} (hB : 2 ≤ B)
    (hA : ∀ i < A.length, ∀ j < A.length, (A.getD i []).getD j 0 < B)
    (i j : ℕ) (hi : i < N) (hj : j < N) :
    ((padNatTable N A).getD i []).getD j 0 < B := by
  simp only [padNatTable, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_range hi, List.getElem?_range hj, Option.map_some, Option.getD_some]
  split_ifs with h1 h2 h3
  · exact hA i h1 j h2
  · omega
  · omega
  · omega

theorem computableInPolyTime_padNatTable {γ : Type} {enc : γ ↪ List Bool}
    {N : γ → ℕ} {A : γ → List (List ℕ)}
    (hN : ComputableInPolyTime N enc encUnary)
    (hA : ComputableInPolyTime A enc encNatTable) :
    ComputableInPolyTime (fun c ↦ padNatTable (N c) (A c)) enc encNatTable := by
  unfold padNatTable
  refine ComputableInPolyTime.mapWithInput (ComputableInPolyTime.range.comp hN) ?_
  refine ComputableInPolyTime.mapWithInput
    (ComputableInPolyTime.range.comp (hN.comp (.fst enc encUnary))) ?_
  let encS := encPair (encPair enc encUnary) encUnary
  have hc : ComputableInPolyTime (fun s : (γ × ℕ) × ℕ ↦ s.1.1) encS enc :=
    (ComputableInPolyTime.fst (encPair enc encUnary) encUnary).fst'
  have hi : ComputableInPolyTime (fun s : (γ × ℕ) × ℕ ↦ s.1.2) encS encUnary :=
    (ComputableInPolyTime.fst (encPair enc encUnary) encUnary).snd'
  have hj : ComputableInPolyTime (fun s : (γ × ℕ) × ℕ ↦ s.2) encS encUnary :=
    ComputableInPolyTime.snd (encPair enc encUnary) encUnary
  have hA' : ComputableInPolyTime (fun s : (γ × ℕ) × ℕ ↦ A s.1.1) encS encNatTable := hA.comp hc
  have hlen : ComputableInPolyTime (fun s : (γ × ℕ) × ℕ ↦ (A s.1.1).length) encS encUnary := by
    fun_prop
  have h1 := ComputableInPolyTime.unary_lt.comp (hi.prod hlen)
  have h2 := ComputableInPolyTime.unary_lt.comp (hj.prod hlen)
  have heq : ComputableInPolyTime (fun s : (γ × ℕ) × ℕ ↦ decide (s.1.2 = s.2)) encS encBool := by
    fun_prop
  have hentry : ComputableInPolyTime (fun s : (γ × ℕ) × ℕ ↦ ((A s.1.1).getD s.1.2 []).getD s.2 0)
      encS encNat := by fun_prop
  convert h1.ite' (h2.ite' hentry (.const 0)) (heq.ite' (.const 1) (.const 0)) using 1
  funext s; simp only [Function.comp_apply, decide_eq_true_eq]

theorem natPermanent_padNatTable {N : ℕ} {A : List (List ℕ)} (hN : A.length ≤ N) :
    NatPermanent (padNatTable N A) = NatPermanent A := by
  let e : Fin (padNatTable N A).length ≃ Fin A.length ⊕ Fin (N - A.length) :=
    (finCongr (length_padNatTable N A)).trans
      ((finCongr (show N = A.length + (N - A.length) by omega)).trans finSumFinEquiv.symm)
  have heL (i : Fin A.length) : (e.symm (Sum.inl i)).val = i.val := by simp [e]
  have heR (i : Fin (N - A.length)) : (e.symm (Sum.inr i)).val = A.length + i.val := by simp [e]
  have hcell (r c : Fin (padNatTable N A).length) :
      tableMatrix (padNatTable N A) r c =
        if r.val < A.length then
          if c.val < A.length then (A.getD r.val []).getD c.val 0 else 0
        else if r.val = c.val then 1 else 0 := by
    have hc : c.val < N := by simpa only [length_padNatTable] using c.2
    rw [tableMatrix_apply]
    change ((padNatTable N A)[r.val]'r.2).getD c.val 0 = _
    simp only [padNatTable, List.getElem_map, List.getElem_range, List.getD_eq_getElem?_getD,
      List.getElem?_map, List.getElem?_range hc, Option.map_some, Option.getD_some]
  have hsub : (tableMatrix (padNatTable N A)).submatrix e.symm e.symm =
      Matrix.fromBlocks (tableMatrix A) 0 0 (1 : Matrix (Fin (N - A.length)) _ ℕ) := by
    ext i j
    rcases i with i | i <;> rcases j with j | j
    · rw [Matrix.submatrix_apply, hcell, heL, heL, Matrix.fromBlocks_apply₁₁, tableMatrix_apply]
      simp [i.2, j.2, List.getD_eq_getElem?_getD]
    · rw [Matrix.submatrix_apply, hcell, heL, heR, Matrix.fromBlocks_apply₁₂, Matrix.zero_apply]
      simp [i.2, show ¬ A.length + j.val < A.length by omega]
    · rw [Matrix.submatrix_apply, hcell, heR, heL, Matrix.fromBlocks_apply₂₁, Matrix.zero_apply]
      simp [show ¬ A.length + i.val < A.length by omega,
        show ¬ A.length + i.val = j.val by omega]
    · rw [Matrix.submatrix_apply, hcell, heR, heR, Matrix.fromBlocks_apply₂₂, Matrix.one_apply]
      simp only [show ¬ A.length + i.val < A.length by omega, ↓reduceIte]
      by_cases hij : i = j
      · subst hij; simp
      · have hne : i.val ≠ j.val := fun h ↦ hij (Fin.ext h)
        simp [hij, hne]
  have hperm := Matrix.permanent_submatrix_equiv e.symm (tableMatrix (padNatTable N A))
  rw [NatPermanent, NatPermanent, ← hperm, hsub, Matrix.permanent_fromBlocks_zero,
    Matrix.permanent_one, mul_one]

/-- Fixed-width bitstring encoding of a `(N × N, bP-bit entries, bT-bit threshold)` permanent
threshold query `(A, T)`, whose length depends exclusively on `(N, bP, bT)`. -/
def encFixedPermQuery (N bP bT : ℕ) (A : List (List ℕ)) (T : ℕ) : List Bool :=
  let hdr := encPair encUnary (encPair encUnary encUnary) (N, (bP, bT))
  let matBits := (List.range N).flatMap fun i ↦
    (List.range N).flatMap fun j ↦
      BitString.lowBits bP ((A.getD i []).getD j 0)
  encPair encBits encBits (hdr, matBits ++ BitString.lowBits bT T)

theorem length_encFixedPermQuery (N bP bT : ℕ) (A : List (List ℕ)) (T : ℕ) :
    (encFixedPermQuery N bP bT A T).length =
      2 * (encPair encUnary (encPair encUnary encUnary) (N, (bP, bT))).length + 1 +
        (N * (N * bP) + bT) := by
  have hmat :
      ((List.range N).flatMap fun i ↦
        (List.range N).flatMap fun j ↦ BitString.lowBits bP ((A.getD i []).getD j 0)).length =
        N * (N * bP) := by
    have hrow (i : ℕ) :
        ((List.range N).flatMap fun j ↦ BitString.lowBits bP ((A.getD i []).getD j 0)).length =
          N * bP := by
      have : ∀ m, ((List.range m).flatMap fun j ↦
          BitString.lowBits bP ((A.getD i []).getD j 0)).length = m * bP := by
        intro m; induction m with
        | zero => simp
        | succ m ih =>
          rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.length_append, ih,
            BitString.length_lowBits]; ring
      exact this N
    have : ∀ m, ((List.range m).flatMap fun i ↦
        (List.range N).flatMap fun j ↦ BitString.lowBits bP ((A.getD i []).getD j 0)).length =
        m * (N * bP) := by
      intro m; induction m with
      | zero => simp
      | succ m ih =>
        rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.length_append, ih,
          hrow m]; ring
    exact this N
  simp only [encFixedPermQuery, Turing.MultiTapeTM.length_encPair, Turing.MultiTapeTM.encBits_apply,
    List.length_append, hmat, BitString.length_lowBits]

theorem computableInPolyTime_encFixedPermQuery {γ : Type} {enc : γ ↪ List Bool}
    {N bP bT T : γ → ℕ} {A : γ → List (List ℕ)}
    (hN : ComputableInPolyTime N enc encUnary)
    (hbP : ComputableInPolyTime bP enc encUnary)
    (hbT : ComputableInPolyTime bT enc encUnary)
    (hA : ComputableInPolyTime A enc encNatTable)
    (hT : ComputableInPolyTime T enc encNat) :
    ComputableInPolyTime (fun c ↦ encFixedPermQuery (N c) (bP c) (bT c) (A c) (T c))
      enc encBits := by
  have hhdr : ComputableInPolyTime
      (fun c ↦ encPair encUnary (encPair encUnary encUnary) (N c, (bP c, bT c))) enc encBits :=
    (ComputableInPolyTime.of_eq
      (f := encPair encUnary (encPair encUnary encUnary)) (encOut := encBits) fun _ ↦ rfl).comp
      (hN.prod (hbP.prod hbT))
  have hrow : ComputableInPolyTime
      (fun q : γ × ℕ ↦
        (List.range (N q.1)).flatMap fun j ↦
          BitString.lowBits (bP q.1) (((A q.1).getD q.2 []).getD j 0))
      (encPair enc encUnary) encBits := by
    have hcell : ComputableInPolyTime
        (fun s : (γ × ℕ) × ℕ ↦
          BitString.lowBits (bP s.1.1) (((A s.1.1).getD s.1.2 []).getD s.2 0))
        (encPair (encPair enc encUnary) encUnary) encBits := by
      have hA' : ComputableInPolyTime (fun s : (γ × ℕ) × ℕ ↦ A s.1.1)
          (encPair (encPair enc encUnary) encUnary) encNatTable :=
        hA.comp ((ComputableInPolyTime.fst (encPair enc encUnary) encUnary).fst')
      have hval : ComputableInPolyTime (fun s : (γ × ℕ) × ℕ ↦ ((A s.1.1).getD s.1.2 []).getD s.2 0)
          (encPair (encPair enc encUnary) encUnary) encNat := by fun_prop
      have hbP' : ComputableInPolyTime (fun s : (γ × ℕ) × ℕ ↦ bP s.1.1)
          (encPair (encPair enc encUnary) encUnary) encUnary :=
        hbP.comp ((ComputableInPolyTime.fst (encPair enc encUnary) encUnary).fst')
      exact ComputableInPolyTime.bitsLow hbP' hval
    exact ComputableInPolyTime.flatMapToBitsWithInput
      (ComputableInPolyTime.range.comp (hN.comp (.fst enc encUnary))) hcell
  have hmat : ComputableInPolyTime
      (fun c ↦ (List.range (N c)).flatMap fun i ↦
        (List.range (N c)).flatMap fun j ↦
          BitString.lowBits (bP c) (((A c).getD i []).getD j 0))
      enc encBits :=
    ComputableInPolyTime.flatMapToBitsWithInput (ComputableInPolyTime.range.comp hN) hrow
  have hTbits : ComputableInPolyTime (fun c ↦ BitString.lowBits (bT c) (T c)) enc encBits :=
    ComputableInPolyTime.bitsLow hbT hT
  have hbody := ComputableInPolyTime.bitsAppend hmat hTbits
  exact (ComputableInPolyTime.of_eq (f := encPair encBits encBits) (encOut := encBits)
    fun _ ↦ rfl).comp (hhdr.prod hbody)

/-- Decode a fixed-width permanent-threshold query bitstring back into `(A, T)`. -/
def decFixedPermQuery (w : List Bool) : List (List ℕ) × ℕ :=
  let outer := (Decoder.pair Decoder.bits Decoder.bits).decode w
  let hdr := (Decoder.pair Decoder.unary (Decoder.pair Decoder.unary Decoder.unary)).decode outer.1
  let N := hdr.1
  let bP := hdr.2.1
  let bT := hdr.2.2
  let body := outer.2
  let A := (List.range N).map fun i ↦
    (List.range N).map fun j ↦
      ofBits ((body.drop ((i * N + j) * bP)).take bP)
  let T := ofBits ((body.drop (N * N * bP)).take bT)
  (A, T)

theorem decFixedPermQuery_encFixedPermQuery {N bP bT : ℕ} {A : List (List ℕ)} {T : ℕ}
    (hA_len : A.length = N)
    (hA_rows : ∀ i < N, (A.getD i []).length = N)
    (hA_lt : ∀ i < N, ∀ j < N, (A.getD i []).getD j 0 < 2 ^ bP)
    (hT_lt : T < 2 ^ bT) :
    decFixedPermQuery (encFixedPermQuery N bP bT A T) = (A, T) := by
  have hdec1 := (Decoder.pair Decoder.bits Decoder.bits).decode_enc
    (encPair encUnary (encPair encUnary encUnary) (N, (bP, bT)),
      ((List.range N).flatMap fun i ↦
        (List.range N).flatMap fun j ↦ BitString.lowBits bP ((A.getD i []).getD j 0)) ++
        BitString.lowBits bT T)
  have hdec2 := (Decoder.pair Decoder.unary (Decoder.pair Decoder.unary Decoder.unary)).decode_enc
    (N, (bP, bT))
  simp only [decFixedPermQuery, encFixedPermQuery, hdec1, hdec2]
  let rowBits (i : ℕ) := (List.range N).flatMap fun j ↦
    BitString.lowBits bP ((A.getD i []).getD j 0)
  let matBits := (List.range N).flatMap rowBits
  have hrow_len (i : ℕ) : (rowBits i).length = N * bP := by
    dsimp [rowBits]
    have : ∀ m, ((List.range m).flatMap fun j ↦
        BitString.lowBits bP ((A.getD i []).getD j 0)).length = m * bP := by
      intro m; induction m with
      | zero => simp
      | succ m ih =>
        rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.length_append, ih,
          BitString.length_lowBits]; ring
    exact this N
  have hmat_len : matBits.length = N * N * bP := by
    dsimp [matBits]
    have : ∀ m, ((List.range m).flatMap rowBits).length = m * (N * bP) := by
      intro m; induction m with
      | zero => simp
      | succ m ih =>
        rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.length_append, ih,
          hrow_len m]; ring
    rw [this N, mul_assoc]
  have hslice_cell (i j : ℕ) (hi : i < N) (hj : j < N) :
      ((matBits ++ BitString.lowBits bT T).drop ((i * N + j) * bP)).take bP =
        BitString.lowBits bP ((A.getD i []).getD j 0) := by
    have hsplit_range (M idx : ℕ) (hidx : idx < M) :
        List.range M = List.range idx ++ [idx] ++
          (List.range (M - (idx + 1))).map (idx + 1 + ·) := by
      apply List.ext_getElem (by simp; omega)
      intro u hu1 hu2
      rw [List.getElem_range]
      by_cases h1 : u < idx
      · rw [List.getElem_append_left (by simp; omega),
          List.getElem_append_left (by simp; omega), List.getElem_range]
      · by_cases h2 : u = idx
        · subst h2
          rw [List.getElem_append_left (by simp), List.getElem_append_right (by simp)]; simp
        · rw [List.getElem_append_right (by simp; omega)]
          simp only [List.length_append, List.length_range, List.length_singleton,
            List.getElem_map, List.getElem_range]; omega
    have hmat_split :
        matBits = ((List.range i).flatMap rowBits) ++ rowBits i ++
          (((List.range (N - (i + 1))).map (i + 1 + ·)).flatMap rowBits) := by
      dsimp [matBits]
      rw [hsplit_range N i hi, List.flatMap_append, List.flatMap_append, List.flatMap_singleton]
    have hrow_split :
        rowBits i =
          ((List.range j).flatMap fun u ↦ BitString.lowBits bP ((A.getD i []).getD u 0)) ++
          BitString.lowBits bP ((A.getD i []).getD j 0) ++
          (((List.range (N - (j + 1))).map (j + 1 + ·)).flatMap fun u ↦
            BitString.lowBits bP ((A.getD i []).getD u 0)) := by
      dsimp [rowBits]
      rw [hsplit_range N j hj, List.flatMap_append, List.flatMap_append, List.flatMap_singleton]
    have hpref_len :
        (((List.range i).flatMap rowBits) ++
          ((List.range j).flatMap fun u ↦ BitString.lowBits bP ((A.getD i []).getD u 0))).length =
          (i * N + j) * bP := by
      have h1 : ((List.range i).flatMap rowBits).length = i * (N * bP) := by
        clear * - hrow_len
        induction i with
        | zero => simp
        | succ m ih =>
          rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.length_append, ih,
            hrow_len m]; ring
      have h2 : ((List.range j).flatMap fun u ↦
          BitString.lowBits bP ((A.getD i []).getD u 0)).length = j * bP := by
        clear * -
        induction j with
        | zero => simp
        | succ m ih =>
          rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.length_append, ih,
            BitString.length_lowBits]; ring
      rw [List.length_append, h1, h2]; ring
    rw [hmat_split, hrow_split]
    simp only [List.append_assoc]
    rw [← List.append_assoc ((List.range i).flatMap rowBits)
        ((List.range j).flatMap fun u ↦ BitString.lowBits bP ((A.getD i []).getD u 0)),
      List.drop_left' hpref_len, List.take_left' (BitString.length_lowBits bP _)]
  refine Prod.ext ?_ ?_
  · apply List.ext_getElem (by simp [hA_len])
    intro i hi1 hi2
    simp only [List.getElem_map, List.getElem_range]
    have hi : i < N := by simpa only [List.length_map, List.length_range] using hi1
    have hri_len : A[i].length = N := by
      have := hA_rows i hi
      simpa [List.getD_eq_getElem?_getD, hA_len, hi] using this
    apply List.ext_getElem (by simp [hri_len])
    intro j hj1 hj2
    simp only [List.getElem_map, List.getElem_range]
    have hj : j < N := by simpa only [List.length_map, List.length_range] using hj1
    rw [hslice_cell i j hi hj, ofBits_lowBits (hA_lt i hi j hj)]
    simp [List.getD_eq_getElem?_getD, hA_len, hi, hri_len, hj]
  · change ofBits (((matBits ++ BitString.lowBits bT T).drop (N * N * bP)).take bT) = T
    rw [List.drop_left' hmat_len, List.take_of_length_le (by simp [BitString.length_lowBits]),
      ofBits_lowBits hT_lt]

theorem computableInPolyTime_decFixedPermQuery :
    ComputableInPolyTime decFixedPermQuery encBits (encPair encNatTable encNat) := by
  let hdrDec := Decoder.pair Decoder.unary (Decoder.pair Decoder.unary Decoder.unary)
  have houter := (Decoder.pair Decoder.bits Decoder.bits).computableInPolyTime
  have hhdr := hdrDec.computableInPolyTime.comp houter.fst'
  have hN := hhdr.fst'
  have hbP := hhdr.snd'.fst'
  have hbT := hhdr.snd'.snd'
  have hbody := houter.snd'
  have hA : ComputableInPolyTime
      (fun w : List Bool ↦
        let o := (Decoder.pair Decoder.bits Decoder.bits).decode w
        let h := hdrDec.decode o.1
        (List.range h.1).map fun i ↦
          (List.range h.1).map fun j ↦
            ofBits ((o.2.drop ((i * h.1 + j) * h.2.1)).take h.2.1))
      encBits encNatTable := by
    refine ComputableInPolyTime.mapWithInput (ComputableInPolyTime.range.comp hN) ?_
    refine ComputableInPolyTime.mapWithInput
      (ComputableInPolyTime.range.comp (hN.comp (.fst encBits encUnary))) ?_
    have hslice : ComputableInPolyTime
        (fun s : (List Bool × ℕ) × ℕ ↦
          let o := (Decoder.pair Decoder.bits Decoder.bits).decode s.1.1
          let h := hdrDec.decode o.1
          (o.2.drop ((s.1.2 * h.1 + s.2) * h.2.1)).take h.2.1)
        (encPair (encPair encBits encUnary) encUnary) encBits := by
      have hw : ComputableInPolyTime (fun s : (List Bool × ℕ) × ℕ ↦ s.1.1)
          (encPair (encPair encBits encUnary) encUnary) encBits :=
        (ComputableInPolyTime.fst (encPair encBits encUnary) encUnary).fst'
      have hbody' := hbody.comp hw
      have hN' := hN.comp hw
      have hbP' := hbP.comp hw
      fun_prop
    exact ComputableInPolyTime.bitsToNat.comp hslice
  have hT : ComputableInPolyTime
      (fun w : List Bool ↦
        let o := (Decoder.pair Decoder.bits Decoder.bits).decode w
        let h := hdrDec.decode o.1
        ofBits ((o.2.drop (h.1 * h.1 * h.2.1)).take h.2.2))
      encBits encNat := by
    have hslice : ComputableInPolyTime
        (fun w : List Bool ↦
          let o := (Decoder.pair Decoder.bits Decoder.bits).decode w
          let h := hdrDec.decode o.1
          (o.2.drop (h.1 * h.1 * h.2.1)).take h.2.2)
        encBits encBits := by fun_prop
    exact ComputableInPolyTime.bitsToNat.comp hslice
  exact hA.prod hT

/-- **Fixed-width permanent-threshold language** in `PP`: contains `w` iff
`(decFixedPermQuery w).2 ≤ NatPermanent (decFixedPermQuery w).1`. -/
def fixedPermGELang : Set (List Bool) :=
  {w | (decFixedPermQuery w).2 ≤ NatPermanent (decFixedPermQuery w).1}

theorem mem_fixedPermGELang_iff (w : List Bool) :
    w ∈ fixedPermGELang ↔ (decFixedPermQuery w).2 ≤ NatPermanent (decFixedPermQuery w).1 := by
  rfl

/-- **`fixedPermGELang ∈ PP encBits`**: deciding `T ≤ NatPermanent A` on fixed-width encoded
queries lies in `PP`. -/
theorem fixedPermGELang_mem_PP : fixedPermGELang ∈ PP encBits := by
  have hNatPerm_SharpP : NatPermanent ∈ SharpP encNatTable := by
    obtain ⟨r, hr, hreq⟩ := parsimoniousReducible_natPermanent_zeroOnePermanent
    have hcomp := SharpP.comp_mem ZeroOnePermanent.mem_SharpP hr
    convert hcomp using 1
    exact funext hreq
  have hA_perm : (NatPermanent ∘ fun w ↦ (decFixedPermQuery w).1) ∈ SharpP encBits :=
    SharpP.comp_mem hNatPerm_SharpP computableInPolyTime_decFixedPermQuery.fst'
  have hA_perm' : (fun w ↦ NatPermanent (decFixedPermQuery w).1) ∈ SharpP encBits := hA_perm
  have hT_gap : (fun w ↦ ((decFixedPermQuery w).2 : ℤ)) ∈ GapP encBits :=
    mem_GapP_of_polyTime (ComputableInPolyTime.intBin_natCast.comp
      computableInPolyTime_decFixedPermQuery.snd')
  have h1_gap : (fun _ : List Bool ↦ (1 : ℤ)) ∈ GapP encBits :=
    mem_GapP_of_polyTime (ComputableInPolyTime.const (1 : ℤ))
  have hg : (fun w ↦ (NatPermanent (decFixedPermQuery w).1 : ℤ) -
      ((decFixedPermQuery w).2 : ℤ) + 1) ∈ GapP encBits :=
    GapP.add_mem (GapP.sub_mem' (SharpP.natCast_mem_GapP hA_perm') hT_gap) h1_gap
  refine mem_PP_iff_exists_GapP.mpr ⟨_, hg, fun w ↦ ?_⟩
  simp only [fixedPermGELang, Set.mem_ofPred_eq]
  omega

-- Non-vacuity check: `fixedPermGELang ∈ PP` and `padNatTable` preserves `NatPermanent`.
example :
    fixedPermGELang ∈ PP encBits ∧ NatPermanent (padNatTable 2 [[3]]) = 3 :=
  ⟨fixedPermGELang_mem_PP, by rw [natPermanent_padNatTable (by simp)]; decide⟩

end PaperLib.Computability.Complexity
