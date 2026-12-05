module

public import PaperLib.NumberTheory.AlgebraicIntegers.ChebyshevTrace
public import TauCeti.Algebra.Polynomial.Sturm.Infinity

import PaperLib.NumberTheory.AlgebraicIntegers.JoukowskyWeil
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Algebra.Polynomial.CoeffList
import Mathlib.Algebra.Polynomial.Expand
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.IsRealClosed.Real
import Mathlib.Topology.Algebra.Polynomial

/-!
# Computable Sturm Certification and Coefficient Bounds for Real Weil Polynomials

Computable `List ℚ` / `List ℤ` polynomial and Sturm-sequence engine linked to `Polynomial` and
`TauCeti.Sturm`, giving kernel-decidable certification of real-rootedness and
`Polynomial.IsRealWeilPolynomial`, coefficient/Frobenius-trace bounds, and list trace evaluators.

## Main declarations

- `Polynomial.ratListToPoly`, `Polynomial.intListToPoly`, `Polynomial.polyTrim`,
  `Polynomial.polyAdd`, `Polynomial.polyNeg`, `Polynomial.polySub`, `Polynomial.polyMul`,
  `Polynomial.polyDeriv`, `Polynomial.polyDivMod`, `Polynomial.polyGcd`,
  `Polynomial.polySturmSeq`, `Polynomial.polySignVarTop`, `Polynomial.polySignVarBot`,
  `Polynomial.polyDerivSignRight`, `Polynomial.polySignVarRight`: computable `List ℚ` engine.
- `Polynomial.allRootsRealBool`, `Polynomial.allRootsRealBool_eq_true_iff`,
  `Polynomial.evenSquarePoly`, `Polynomial.isRealWeilBool`,
  `Polynomial.isRealWeilBool_eq_true_iff`: exact decidable real-splitting and real-Weil tests.
- `Polynomial.newtonPowerSum_two_le_of_isRealWeilPolynomial`,
  `Polynomial.sq_coeff_sub_one_le_of_isRealWeilPolynomial`,
  `Polynomial.coeff_sub_two_bounds_of_isRealWeilPolynomial`,
  `Polynomial.sq_coeff_le_of_isRealWeilPolynomial`,
  `Polynomial.sq_realWeilFrobTrace_le_of_isRealWeilPolynomial`: coefficient and trace bounds.
- `Polynomial.realWeilFrobTraceList`, `Polynomial.realWeilPointCountList`,
  `Polynomial.realWeilFrobTraceList_eq`, `Polynomial.realWeilPointCountList_eq`: list evaluators.
- `Polynomial.isRealWeilPolynomial_intListToPoly_neg_two_one`,
  `Polynomial.not_isRealWeilPolynomial_intListToPoly_one_zero_one`,
  `Polynomial.not_isRealWeilPolynomial_intListToPoly_neg_three_one`: `decide` witnesses.
-/

@[expose] public section
namespace Polynomial
open scoped BigOperators

section ListPolyEngine

/-- Kernel-transparent rational addition via `mkRat`. -/
def ratAdd (a b : ℚ) : ℚ := mkRat (a.num * b.den + b.num * a.den) (a.den * b.den)

/-- Kernel-transparent rational multiplication via `mkRat`. -/
def ratMul (a b : ℚ) : ℚ := mkRat (a.num * b.num) (a.den * b.den)

/-- Kernel-transparent rational division via `Rat.divInt`. -/
def ratDiv (a b : ℚ) : ℚ := Rat.divInt (a.num * b.den) (a.den * b.num)

private lemma ratAdd_eq (a b : ℚ) : ratAdd a b = a + b := (Rat.add_def' a b).symm

private lemma ratMul_eq (a b : ℚ) : ratMul a b = a * b := (Rat.mul_eq_mkRat a b).symm

private lemma ratDiv_eq (a b : ℚ) : ratDiv a b = a / b := (Rat.div_def' a b).symm

/-- Realize a coefficient list `[a₀, a₁, …] : List ℚ` as $\sum_i a_i X^i \in \mathbb{Q}[X]$. -/
noncomputable def ratListToPoly (l : List ℚ) : ℚ[X] := l.foldr (fun a p ↦ C a + X * p) 0

/-- Realize a coefficient list `[a₀, a₁, …] : List ℤ` as $\sum_i a_i X^i \in \mathbb{Z}[X]$. -/
noncomputable def intListToPoly (l : List ℤ) : ℤ[X] := l.foldr (fun a p ↦ C a + X * p) 0

/-- Horner evaluation of a rational coefficient list `p : List ℚ` at `x : ℚ`. -/
def polyEval (p : List ℚ) (x : ℚ) : ℚ := p.foldr (fun a acc ↦ ratAdd a (ratMul x acc)) 0

@[simp, grind =] lemma ratListToPoly_nil : ratListToPoly [] = 0 := rfl

@[simp, grind =] lemma ratListToPoly_cons (a : ℚ) (l : List ℚ) :
    ratListToPoly (a :: l) = C a + X * ratListToPoly l := rfl

@[simp, grind =] lemma intListToPoly_nil : intListToPoly [] = 0 := rfl

@[simp, grind =] lemma intListToPoly_cons (a : ℤ) (l : List ℤ) :
    intListToPoly (a :: l) = C a + X * intListToPoly l := rfl

@[simp, grind =] lemma polyEval_nil (x : ℚ) : polyEval [] x = 0 := rfl

@[simp, grind =] lemma polyEval_cons (a : ℚ) (l : List ℚ) (x : ℚ) :
    polyEval (a :: l) x = a + x * polyEval l x := by
  change ratAdd a (ratMul x (polyEval l x)) = _; rw [ratAdd_eq, ratMul_eq]

private lemma ratListToPoly_eq_ofCoeffList (l : List ℚ) : ratListToPoly l = ofCoeffList l := by
  induction l with | nil => simp | cons _ _ ih => simp [ofCoeffList_cons, ih]

private lemma intListToPoly_eq_ofCoeffList (l : List ℤ) : intListToPoly l = ofCoeffList l := by
  induction l with | nil => simp | cons _ _ ih => simp [ofCoeffList_cons, ih]

@[simp, grind =] lemma coeff_ratListToPoly (l : List ℚ) (n : ℕ) :
    (ratListToPoly l).coeff n = l[n]?.getD 0 := by
  rw [ratListToPoly_eq_ofCoeffList, coeff_ofCoeffList, List.getD_eq_getElem?_getD]

@[simp, grind =] lemma coeff_intListToPoly (l : List ℤ) (n : ℕ) :
    (intListToPoly l).coeff n = l[n]?.getD 0 := by
  rw [intListToPoly_eq_ofCoeffList, coeff_ofCoeffList, List.getD_eq_getElem?_getD]

@[simp, grind =] lemma eval_ratListToPoly (l : List ℚ) (x : ℚ) :
    (ratListToPoly l).eval x = polyEval l x := by
  induction l with | nil => simp | cons _ _ ih => simp [ih]

@[simp] lemma intListToPoly_map_rat (l : List ℤ) :
    (intListToPoly l).map (Int.castRingHom ℚ) = ratListToPoly (l.map (Int.cast : ℤ → ℚ)) := by
  rw [intListToPoly_eq_ofCoeffList, ratListToPoly_eq_ofCoeffList, map_ofCoeffList]; rfl

private lemma getLastD_eq_getElem?_getD : ∀ l : List ℚ, l.getLastD 0 = l[l.length - 1]?.getD 0
  | [] | [_] => rfl
  | _ :: b :: t => by simpa [List.getLastD] using getLastD_eq_getElem?_getD (b :: t)

/-- Strip trailing zero coefficients from a rational coefficient list. -/
def polyTrim : List ℚ → List ℚ
  | [] => [] | a :: l => match polyTrim l with | [] => if a == 0 then [] else [a] | t => a :: t

@[simp, grind =] lemma polyTrim_nil : polyTrim [] = [] := rfl

private lemma polyTrim_cons (a : ℚ) (l : List ℚ) : polyTrim (a :: l) =
    match polyTrim l with | [] => if a == 0 then [] else [a] | t => a :: t := rfl

/-- Trimming trailing zeros preserves the represented rational polynomial. -/
@[simp] theorem ratListToPoly_polyTrim (p : List ℚ) :
    ratListToPoly (polyTrim p) = ratListToPoly p := by
  induction p with
  | nil => rfl
  | cons a l ih =>
    rw [polyTrim_cons]; cases h : polyTrim l with
    | nil =>
      have hl : ratListToPoly l = 0 := by rw [← ih, h]; rfl
      split_ifs with ha <;> [simp [hl, beq_iff_eq.mp ha]; simp [hl]]
    | cons b t => rw [ratListToPoly_cons,
        show ratListToPoly (b :: t) = ratListToPoly l by rw [← h, ih], ratListToPoly_cons]

private lemma getLastD_polyTrim_ne_zero {p : List ℚ} (hp : polyTrim p ≠ []) :
    (polyTrim p).getLastD 0 ≠ 0 := by
  induction p with
  | nil => exact (hp rfl).elim
  | cons a l ih =>
    rw [polyTrim_cons] at hp ⊢; cases h : polyTrim l with
    | nil => rw [h] at hp; split_ifs at hp ⊢ with ha <;>
        [exact (hp rfl).elim; simpa [beq_iff_eq] using ha]
    | cons b t => simpa [h] using ih (by simp [h])

private lemma polyTrim_eq_nil_iff (p : List ℚ) : polyTrim p = [] ↔ ratListToPoly p = 0 := by
  refine ⟨fun h ↦ by rw [← ratListToPoly_polyTrim, h, ratListToPoly_nil], fun h ↦ ?_⟩
  by_contra hne
  have hc := coeff_ratListToPoly (polyTrim p) ((polyTrim p).length - 1)
  rw [ratListToPoly_polyTrim, h, coeff_zero, ← getLastD_eq_getElem?_getD] at hc
  exact getLastD_polyTrim_ne_zero hne hc.symm

private lemma natDegree_ratListToPoly_of_polyTrim (p : List ℚ) :
    (ratListToPoly p).natDegree = (polyTrim p).length - 1 := by
  by_cases hp : polyTrim p = []
  · rw [hp, (polyTrim_eq_nil_iff p).mp hp]; simp
  · have := List.length_pos_iff.mpr hp; rw [← ratListToPoly_polyTrim p]
    refine natDegree_eq_of_le_of_coeff_ne_zero (natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ ?_) ?_
    · rw [coeff_ratListToPoly, List.getElem?_eq_none (by omega)]; rfl
    · rw [coeff_ratListToPoly, ← getLastD_eq_getElem?_getD]; exact getLastD_polyTrim_ne_zero hp

private lemma leadingCoeff_ratListToPoly (p : List ℚ) :
    (ratListToPoly p).leadingCoeff = (polyTrim p).getLastD 0 := by
  by_cases hp : polyTrim p = []
  · rw [hp, (polyTrim_eq_nil_iff p).mp hp]; simp
  · rw [leadingCoeff, natDegree_ratListToPoly_of_polyTrim, ← ratListToPoly_polyTrim p,
      coeff_ratListToPoly, getLastD_eq_getElem?_getD]

private lemma polyTrim_polyTrim (p : List ℚ) : polyTrim (polyTrim p) = polyTrim p := by
  induction p with
  | nil => rfl
  | cons a l ih =>
    rw [polyTrim_cons]; cases h : polyTrim l with
    | nil => split_ifs with ha <;> simp [polyTrim, ha]
    | cons b t => rw [polyTrim_cons, show polyTrim (b :: t) = b :: t by rw [← h, ih]]

/-- Pointwise addition of rational coefficient lists. -/
def polyAdd : List ℚ → List ℚ → List ℚ
  | [], q => q | p, [] => p | a :: p, b :: q => ratAdd a b :: polyAdd p q

/-- Negation of a rational coefficient list. -/
def polyNeg (p : List ℚ) : List ℚ := p.map (- ·)

/-- Subtraction of rational coefficient lists. -/
def polySub (p q : List ℚ) : List ℚ := polyAdd p (polyNeg q)

/-- Multiplication of rational coefficient lists. -/
def polyMul : List ℚ → List ℚ → List ℚ
  | [], _ => [] | a :: p, q => polyAdd (q.map (ratMul a)) (0 :: polyMul p q)

/-- Formal derivative of a rational coefficient list. -/
def polyDeriv : List ℚ → List ℚ
  | [] => [] | _ :: l => (l.zipIdx 1).map fun x ↦ ratMul (Rat.ofInt (x.2 : ℤ)) x.1

/-- Agreement of `Polynomial.polyAdd` with polynomial addition in `ℚ[X]`. -/
@[simp] theorem ratListToPoly_polyAdd (p q : List ℚ) :
    ratListToPoly (polyAdd p q) = ratListToPoly p + ratListToPoly q := by
  induction p generalizing q with
  | nil => simp [polyAdd]
  | cons a p ih => cases q with
    | nil => simp [polyAdd]
    | cons b q => simp only [polyAdd, ratListToPoly_cons, ih, ratAdd_eq, map_add]; ring

/-- Agreement of `Polynomial.polyNeg` with polynomial negation in `ℚ[X]`. -/
@[simp] theorem ratListToPoly_polyNeg (p : List ℚ) :
    ratListToPoly (polyNeg p) = -ratListToPoly p := by
  rw [polyNeg, ratListToPoly_eq_ofCoeffList, ratListToPoly_eq_ofCoeffList, ofCoeffList_map_neg]

/-- Agreement of `Polynomial.polySub` with polynomial subtraction in `ℚ[X]`. -/
@[simp] theorem ratListToPoly_polySub (p q : List ℚ) :
    ratListToPoly (polySub p q) = ratListToPoly p - ratListToPoly q := by
  rw [polySub, ratListToPoly_polyAdd, ratListToPoly_polyNeg, sub_eq_add_neg]

private lemma ratListToPoly_map_ratMul (c : ℚ) (p : List ℚ) :
    ratListToPoly (p.map (ratMul c)) = C c * ratListToPoly p := by
  rw [ratListToPoly_eq_ofCoeffList, ratListToPoly_eq_ofCoeffList, ← ofCoeffList_map_mul]
  exact congrArg ofCoeffList (List.map_congr_left fun x _ ↦ ratMul_eq c x)

/-- Agreement of `Polynomial.polyMul` with polynomial multiplication in `ℚ[X]`. -/
@[simp] theorem ratListToPoly_polyMul (p q : List ℚ) :
    ratListToPoly (polyMul p q) = ratListToPoly p * ratListToPoly q := by
  induction p with
  | nil => simp [polyMul]
  | cons a p ih =>
    simp only [polyMul, ratListToPoly_polyAdd, ratListToPoly_map_ratMul, ratListToPoly_cons, ih,
      map_zero, zero_add]; ring

/-- Agreement of `Polynomial.polyDeriv` with `Polynomial.derivative` in `ℚ[X]`. -/
@[simp] theorem ratListToPoly_polyDeriv (p : List ℚ) :
    ratListToPoly (polyDeriv p) = (ratListToPoly p).derivative := by
  ext n; cases p with
  | nil => simp [polyDeriv]
  | cons a l =>
    simp only [coeff_ratListToPoly, polyDeriv, List.getElem?_map, List.getElem?_zipIdx,
      coeff_derivative, List.getElem?_cons_succ]
    by_cases hn : n < l.length
    · simp [hn, ratMul_eq, Rat.ofInt_eq_cast, mul_comm, Nat.add_comm]
    · simp [List.getElem?_eq_none (Nat.le_of_not_lt hn)]

private lemma ratListToPoly_replicate_zero_append (n : ℕ) (p : List ℚ) :
    ratListToPoly (List.replicate n 0 ++ p) = X ^ n * ratListToPoly p := by
  induction n with
  | zero => simp
  | succ n ih => simp only [List.replicate_succ, List.cons_append, ratListToPoly_cons, ih, map_zero,
      zero_add, pow_succ']; ring

/-- Computable Euclidean division `(p / q, p % q)` on rational coefficient lists. -/
def polyDivMod (p q : List ℚ) : List ℚ × List ℚ :=
  let p' := polyTrim p; let q' := polyTrim q
  match q' with | [] => ([], p') | _ :: _ => go q' (q'.getLastD 0) p'.length [] p'
where
  /-- Fuel-bounded long-division loop for `Polynomial.polyDivMod`. -/
  go (q : List ℚ) (lq : ℚ) : ℕ → List ℚ → List ℚ → List ℚ × List ℚ
    | 0, accQ, r => (polyTrim accQ, polyTrim r)
    | fuel + 1, accQ, r =>
      let r' := polyTrim r
      if r'.length < q.length then (polyTrim accQ, r')
      else
        let shift := r'.length - q.length; let c := ratDiv (r'.getLastD 0) lq
        go q lq fuel (polyAdd accQ (List.replicate shift 0 ++ [c]))
          (polyTrim (polySub r' (List.replicate shift 0 ++ q.map (ratMul c))))

private lemma polyDivMod_go_spec {q : List ℚ} (hq : polyTrim q = q) (hqne : q ≠ []) :
    ∀ (fuel : ℕ) (accQ r : List ℚ), (polyTrim r).length < q.length + fuel →
      ratListToPoly (polyDivMod.go q (q.getLastD 0) fuel accQ r).1 * ratListToPoly q +
          ratListToPoly (polyDivMod.go q (q.getLastD 0) fuel accQ r).2 =
        ratListToPoly accQ * ratListToPoly q + ratListToPoly r ∧
      (polyTrim (polyDivMod.go q (q.getLastD 0) fuel accQ r).2).length < q.length
  | 0, accQ, r, hlt =>
      ⟨by simp [polyDivMod.go], by simpa [polyDivMod.go, polyTrim_polyTrim] using hlt⟩
  | fuel + 1, accQ, r, hlt => by
    simp only [polyDivMod.go]; set r' := polyTrim r; split_ifs with hrl
    · exact ⟨by simp [r'], by rwa [show polyTrim r' = r' from polyTrim_polyTrim r]⟩
    · have hle := Nat.le_of_not_lt hrl; have hqpos := List.length_pos_iff.mpr hqne
      have hlq : q.getLastD 0 ≠ 0 := hq ▸ getLastD_polyTrim_ne_zero (hq.symm ▸ hqne)
      set shift := r'.length - q.length; set c := ratDiv (r'.getLastD 0) (q.getLastD 0)
      set term := List.replicate shift 0 ++ [c]
      set sub := List.replicate shift 0 ++ q.map (ratMul c)
      have hterm_mul : ratListToPoly term * ratListToPoly q = ratListToPoly sub := by
        simp only [term, sub, ratListToPoly_replicate_zero_append, ratListToPoly_cons,
          ratListToPoly_nil, mul_zero, add_zero, ratListToPoly_map_ratMul]; ring
      have hsub_len : (polyTrim (polySub r' sub)).length < r'.length := by
        by_cases h0 : polyTrim (polySub r' sub) = []
        · rw [h0, List.length_nil]; exact hqpos.trans_le hle
        · have hdeg : (ratListToPoly (polySub r' sub)).natDegree < r'.length - 1 := by
            refine lt_of_le_of_ne (natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ ?_) fun heq ↦
              leadingCoeff_ne_zero.mpr (mt (polyTrim_eq_nil_iff _).mpr h0) ?_
            · rw [ratListToPoly_polySub, coeff_sub, coeff_ratListToPoly, coeff_ratListToPoly,
                List.getElem?_eq_none (by omega), List.getElem?_eq_none (by simp [sub]; omega)]
              simp
            · rw [leadingCoeff, heq, ratListToPoly_polySub, coeff_sub, coeff_ratListToPoly,
                ← getLastD_eq_getElem?_getD, show r'.length - 1 = (q.length - 1) + shift by omega,
                ratListToPoly_replicate_zero_append, coeff_X_pow_mul, ratListToPoly_map_ratMul,
                coeff_C_mul, coeff_ratListToPoly, ← getLastD_eq_getElem?_getD,
                show c * q.getLastD 0 = r'.getLastD 0 by
                  dsimp only [c]; rw [ratDiv_eq, div_mul_cancel₀ _ hlq], sub_self]
          rw [natDegree_ratListToPoly_of_polyTrim] at hdeg
          have := List.length_pos_iff.mpr h0; omega
      obtain ⟨heq, hrem⟩ := polyDivMod_go_spec hq hqne fuel (polyAdd accQ term)
        (polyTrim (polySub r' sub)) (by rw [polyTrim_polyTrim]; omega)
      refine ⟨heq.trans ?_, hrem⟩
      rw [ratListToPoly_polyAdd, ratListToPoly_polyTrim, ratListToPoly_polySub, add_mul,
        hterm_mul, show ratListToPoly r' = ratListToPoly r from ratListToPoly_polyTrim r]; ring

private lemma polyDivMod_spec (p q : List ℚ) :
    ratListToPoly (polyDivMod p q).1 = ratListToPoly p / ratListToPoly q ∧
      ratListToPoly (polyDivMod p q).2 = ratListToPoly p % ratListToPoly q := by
  simp only [polyDivMod]; cases hq : polyTrim q with
  | nil => simp [(polyTrim_eq_nil_iff q).mp hq]
  | cons a t =>
    have hq0 : ratListToPoly q ≠ 0 := mt (polyTrim_eq_nil_iff q).mpr (by simp [hq])
    obtain ⟨heq, hrem⟩ := polyDivMod_go_spec (hq ▸ polyTrim_polyTrim q) (List.cons_ne_nil a t)
      (polyTrim p).length [] (polyTrim p) (by rw [polyTrim_polyTrim]; simp)
    set res := polyDivMod.go (a :: t) ((a :: t).getLastD 0) (polyTrim p).length [] (polyTrim p)
    rw [show ratListToPoly (a :: t) = ratListToPoly q by rw [← hq, ratListToPoly_polyTrim],
      ratListToPoly_nil, zero_mul, zero_add, ratListToPoly_polyTrim] at heq
    have hdeg : (ratListToPoly res.2).degree < (ratListToPoly q).degree := by
      by_cases hr0 : ratListToPoly res.2 = 0
      · rw [hr0, degree_zero]; exact bot_lt_iff_ne_bot.mpr (mt degree_eq_bot.mp hq0)
      · rw [degree_eq_natDegree hr0, degree_eq_natDegree hq0, natDegree_ratListToPoly_of_polyTrim,
          natDegree_ratListToPoly_of_polyTrim, hq]
        have := List.length_pos_iff.mpr (mt (polyTrim_eq_nil_iff _).mp hr0)
        exact_mod_cast (by omega : (polyTrim res.2).length - 1 < (a :: t).length - 1)
    have hmod : ratListToPoly p % ratListToPoly q = ratListToPoly res.2 := by
      rw [mod_eq_of_dvd_sub (⟨ratListToPoly res.1, by linear_combination -heq⟩ :
          ratListToPoly q ∣ ratListToPoly p - ratListToPoly res.2), (mod_eq_self_iff hq0).mpr hdeg]
    have hda := EuclideanDomain.div_add_mod (ratListToPoly p) (ratListToPoly q); rw [hmod] at hda
    exact ⟨(mul_left_cancel₀ hq0 (by linear_combination hda - heq)).symm, hmod.symm⟩

/-- Agreement of the quotient `(polyDivMod p q).1` with `/` in `ℚ[X]`. -/
theorem ratListToPoly_polyDivMod_fst (p q : List ℚ) :
    ratListToPoly (polyDivMod p q).1 = ratListToPoly p / ratListToPoly q := (polyDivMod_spec p q).1

/-- Agreement of the remainder `(polyDivMod p q).2` with `%` in `ℚ[X]`. -/
theorem ratListToPoly_polyDivMod_snd (p q : List ℚ) :
    ratListToPoly (polyDivMod p q).2 = ratListToPoly p % ratListToPoly q := (polyDivMod_spec p q).2

private lemma polyTrim_length_lt_of_mod_eq {r q : List ℚ} {P : ℚ[X]}
    (hq : polyTrim q ≠ []) (hr : ratListToPoly r = P % ratListToPoly q) :
    (polyTrim r).length < (polyTrim q).length := by
  have hq0 : ratListToPoly q ≠ 0 := mt (polyTrim_eq_nil_iff q).mpr hq
  by_cases hr0 : polyTrim r = []
  · rw [hr0, List.length_nil]; exact List.length_pos_iff.mpr hq
  · have hdeg := hr ▸ natDegree_lt_natDegree (hr ▸ mt (polyTrim_eq_nil_iff r).mpr hr0)
      (degree_mod_lt P hq0)
    rw [natDegree_ratListToPoly_of_polyTrim, natDegree_ratListToPoly_of_polyTrim] at hdeg
    have := List.length_pos_iff.mpr hr0; omega

/-- Computable normalized Euclidean greatest common divisor on rational coefficient lists. -/
def polyGcd (p q : List ℚ) : List ℚ :=
  let p' := polyTrim p; let q' := polyTrim q; let g := polyTrim (go (q'.length + 1) p' q')
  if g.isEmpty then [] else let lc := g.getLastD 0; g.map (ratDiv · lc)
where
  /-- Fuel-bounded Euclidean GCD loop for `Polynomial.polyGcd`. -/
  go : ℕ → List ℚ → List ℚ → List ℚ
    | 0, p, _ => polyTrim p
    | fuel + 1, p, q =>
      let p' := polyTrim p; let q' := polyTrim q
      match q' with | [] => p' | _ :: _ => go fuel q' (polyDivMod p' q').2

private lemma associated_polyGcd_go :
    ∀ (fuel : ℕ) (p q : List ℚ), (polyTrim q).length < fuel →
      Associated (ratListToPoly (polyGcd.go fuel p q)) (gcd (ratListToPoly p) (ratListToPoly q))
  | 0, _, _, hlt => by omega
  | fuel + 1, p, q, hlt => by
    simp only [polyGcd.go]; cases hq : polyTrim q with
    | nil => rw [ratListToPoly_polyTrim, (polyTrim_eq_nil_iff q).mp hq, gcd_zero_right]
             exact associated_normalize (ratListToPoly p)
    | cons a t =>
      set r := (polyDivMod (polyTrim p) (a :: t)).2
      have hqpoly : ratListToPoly (a :: t) = ratListToPoly q := by rw [← hq, ratListToPoly_polyTrim]
      have hr_eq : ratListToPoly r = ratListToPoly p % ratListToPoly q := by
        rw [ratListToPoly_polyDivMod_snd, ratListToPoly_polyTrim, hqpoly]
      have ih := associated_polyGcd_go fuel (a :: t) r
        (by have := polyTrim_length_lt_of_mod_eq (by simp [hq]) hr_eq; omega)
      rw [hqpoly, hr_eq] at ih
      exact ih.trans (associated_of_dvd_dvd
        (dvd_gcd ((EuclideanDomain.dvd_mod_iff (gcd_dvd_left _ _)).mp (gcd_dvd_right _ _))
          (gcd_dvd_left _ _))
        (dvd_gcd (gcd_dvd_right _ _)
          ((EuclideanDomain.dvd_mod_iff (gcd_dvd_right _ _)).mpr (gcd_dvd_left _ _))))

/-- Agreement of `Polynomial.polyGcd` with `gcd` in `ℚ[X]`. -/
theorem ratListToPoly_polyGcd (p q : List ℚ) :
    ratListToPoly (polyGcd p q) = gcd (ratListToPoly p) (ratListToPoly q) := by
  simp only [polyGcd]; set raw := polyGcd.go ((polyTrim q).length + 1) (polyTrim p) (polyTrim q)
  have hass := associated_polyGcd_go ((polyTrim q).length + 1) (polyTrim p) (polyTrim q)
    (by rw [polyTrim_polyTrim]; exact Nat.lt_succ_self _)
  rw [ratListToPoly_polyTrim, ratListToPoly_polyTrim] at hass
  rw [← normalize_gcd, ← normalize_eq_normalize_iff.mpr ⟨hass.dvd, hass.symm.dvd⟩]
  cases hp : polyTrim raw with
  | nil => rw [(polyTrim_eq_nil_iff raw).mp hp]; simp
  | cons a t =>
    simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
    have hp0 : ratListToPoly raw ≠ 0 := mt (polyTrim_eq_nil_iff raw).mpr (by simp [hp])
    have hmap : (a :: t).map (ratDiv · ((a :: t).getLastD 0)) =
        (a :: t).map (ratMul ((a :: t).getLastD 0)⁻¹) :=
      List.map_congr_left fun x _ ↦ by rw [ratDiv_eq, ratMul_eq, div_eq_inv_mul]
    rw [hmap, ratListToPoly_map_ratMul,
      show (a :: t).getLastD 0 = (ratListToPoly raw).leadingCoeff by
        rw [leadingCoeff_ratListToPoly, hp],
      ← hp, ratListToPoly_polyTrim, normalize_apply, coe_normUnit_of_ne_zero hp0, mul_comm]

/-- Computable Sturm (signed remainder) sequence on rational coefficient lists. -/
def polySturmSeq (p q : List ℚ) : List (List ℚ) :=
  let p' := polyTrim p; let q' := polyTrim q; go (q'.length + 2) p' q'
where
  /-- Fuel-bounded signed remainder loop for `Polynomial.polySturmSeq`. -/
  go : ℕ → List ℚ → List ℚ → List (List ℚ)
    | 0, _, _ => []
    | fuel + 1, p, q => match polyTrim p, polyTrim q with
      | [], _ => [] | p', [] => [p'] | p', q' => p' :: go fuel q' (polyNeg (polyDivMod p' q').2)

private lemma map_ratListToPoly_polySturmSeq_go :
    ∀ (fuel : ℕ) (p q : List ℚ), (polyTrim q).length + 1 < fuel →
      (polySturmSeq.go fuel p q).map ratListToPoly = sturmSeq (ratListToPoly p) (ratListToPoly q)
  | 0, _, _, hlt => by omega
  | fuel + 1, p, q, hlt => by
    simp only [polySturmSeq.go]; cases hp : polyTrim p with
    | nil => rw [(polyTrim_eq_nil_iff p).mp hp, sturmSeq_zero_left, List.map_nil]
    | cons a s =>
      have hp_eq : ratListToPoly (a :: s) = ratListToPoly p := by rw [← hp, ratListToPoly_polyTrim]
      have hp0 : ratListToPoly p ≠ 0 := mt (polyTrim_eq_nil_iff p).mpr (by simp [hp])
      cases hq : polyTrim q with
      | nil => rw [(polyTrim_eq_nil_iff q).mp hq, sturmSeq_zero_right, ite_eq_right hp0,
          List.map_singleton, hp_eq]
      | cons b t =>
        have hq_eq : ratListToPoly (b :: t) = ratListToPoly q := by
          rw [← hq, ratListToPoly_polyTrim]
        set r := polyNeg (polyDivMod (a :: s) (b :: t)).2
        have hr_eq : ratListToPoly r = -ratListToPoly p % ratListToPoly q := by
          rw [ratListToPoly_polyNeg, ratListToPoly_polyDivMod_snd, hp_eq, hq_eq, neg_mod]
        rw [List.map_cons, hp_eq, sturmSeq_cons hp0, map_ratListToPoly_polySturmSeq_go fuel (b :: t)
          r (by have := polyTrim_length_lt_of_mod_eq (by simp [hq]) hr_eq; omega), hq_eq, hr_eq]

/-- Agreement of `Polynomial.polySturmSeq` with `Polynomial.sturmSeq` in `ℚ[X]`. -/
theorem map_ratListToPoly_polySturmSeq (p q : List ℚ) :
    (polySturmSeq p q).map ratListToPoly = sturmSeq (ratListToPoly p) (ratListToPoly q) := by
  rw [polySturmSeq, map_ratListToPoly_polySturmSeq_go _ _ _ (by rw [polyTrim_polyTrim]; omega),
    ratListToPoly_polyTrim, ratListToPoly_polyTrim]

/-- Kernel-fast sign of a rational number via its integer numerator `q.num`. -/
def ratSign (q : ℚ) : SignType :=
  match q.num with | Int.ofNat 0 => 0 | Int.ofNat (_ + 1) => 1 | Int.negSucc _ => -1

private lemma ratSign_eq_sign (q : ℚ) : ratSign q = SignType.sign q := by
  cases h : q.num with
  | ofNat n => cases n with
    | zero => simp [ratSign, Rat.num_eq_zero.mp h]
    | succ n => rw [ratSign, h, sign_pos (Rat.num_pos.mp (h ▸ Nat.cast_pos.mpr (Nat.succ_pos n)))]
  | negSucc n => rw [ratSign, h, sign_neg (Rat.num_neg.mp (h ▸ Int.negSucc_lt_zero n))]

/-- Kernel-fast sign-variation count of a list of signs. -/
def signListVar (l : List SignType) : ℕ := go 0 l
where
  /-- Tail-state sign-variation loop for `Polynomial.signListVar`. -/
  go : SignType → List SignType → ℕ
    | _, [] => 0 | prev, 0 :: t => go prev t | 0, s :: t => go s t
    | prev, s :: t => (if prev == s then 0 else 1) + go s t

private lemma signListVar_go_eq :
    ∀ (prev : SignType) (l : List SignType), signListVar.go prev l = List.signVariations (prev :: l)
  | _, [] => by simp [signListVar.go]
  | prev, s :: t => by
    by_cases hs : s = 0
    · subst hs; cases prev <;> simp [signListVar.go, List.signVariations_zero_cons,
        List.signVariations_cons_zero_cons, signListVar_go_eq]
    · by_cases hp : prev = 0
      · subst hp; cases s <;>
          simp [signListVar.go, List.signVariations_zero_cons, signListVar_go_eq]
      · have hstep := List.signVariations_cons_cons_of_ne_zero t hp hs
        cases prev <;> cases s <;> simp_all [signListVar.go, signListVar_go_eq, Nat.add_comm]

private lemma signListVar_eq (l : List SignType) : signListVar l = List.signVariations l := by
  rw [signListVar, signListVar_go_eq, List.signVariations_zero_cons]

/-- Computable sign variations at $+\infty$ of a list of rational coefficient lists. -/
def polySignVarTop (cs : List (List ℚ)) : ℕ :=
  signListVar (cs.map fun p ↦ ratSign ((polyTrim p).getLastD 0))

/-- Computable sign variations at $-\infty$ of a list of rational coefficient lists. -/
def polySignVarBot (cs : List (List ℚ)) : ℕ :=
  signListVar (cs.map fun p ↦
    let t := polyTrim p; let s := ratSign (t.getLastD 0)
    if (t.length - 1) % 2 == 0 then s else -s)

/-- Computable right-hand sign of a rational coefficient list immediately to the right of `a`. -/
def polyDerivSignRight (p : List ℚ) (a : ℚ) : SignType :=
  let p' := polyTrim p; go p'.length p' a
where
  /-- Fuel-bounded derivative sign loop for `Polynomial.polyDerivSignRight`. -/
  go : ℕ → List ℚ → ℚ → SignType
    | 0, _, _ => 0
    | fuel + 1, p, a =>
      let v := polyEval p a; if v == 0 then go fuel (polyDeriv p) a else ratSign v

/-- Computable sign variations immediately to the right of `a` for rational coefficient lists. -/
def polySignVarRight (cs : List (List ℚ)) (a : ℚ) : ℕ :=
  signListVar (cs.map (polyDerivSignRight · a))

/-- Agreement of `Polynomial.polySignVarTop` with `TauCeti.Sturm.signVariationsAtTop`. -/
theorem polySignVarTop_eq (cs : List (List ℚ)) :
    polySignVarTop cs = TauCeti.Sturm.signVariationsAtTop (cs.map ratListToPoly) := by
  rw [polySignVarTop, signListVar_eq, TauCeti.Sturm.signVariationsAtTop_def]
  apply List.signVariations_congr; rw [List.map_map, List.map_map, List.map_map]
  refine List.map_congr_left fun p _ ↦ ?_
  dsimp only [Function.comp_apply]; rw [ratSign_eq_sign, leadingCoeff_ratListToPoly]
  cases SignType.sign ((polyTrim p).getLastD 0) <;> rfl

/-- Agreement of `Polynomial.polySignVarBot` with `TauCeti.Sturm.signVariationsAtBot`. -/
theorem polySignVarBot_eq (cs : List (List ℚ)) :
    polySignVarBot cs = TauCeti.Sturm.signVariationsAtBot (cs.map ratListToPoly) := by
  rw [polySignVarBot, signListVar_eq, TauCeti.Sturm.signVariationsAtBot_def]
  apply List.signVariations_congr; rw [List.map_map, List.map_map, List.map_map]
  refine List.map_congr_left fun p _ ↦ ?_; dsimp only [Function.comp_apply]
  rw [leadingCoeff_ratListToPoly, natDegree_ratListToPoly_of_polyTrim, ratSign_eq_sign]
  rcases Nat.even_or_odd ((polyTrim p).length - 1) with hev | hodd
  · simp only [Nat.even_iff.mp hev, beq_self_eq_true, ↓reduceIte, hev.neg_one_pow, mul_one]
    cases SignType.sign ((polyTrim p).getLastD 0) <;> rfl
  · simp only [Nat.odd_iff.mp hodd, hodd.neg_one_pow, mul_neg_one, Left.sign_neg]
    rw [ite_eq_right (by decide : ¬((1 == 0) = true))]
    cases SignType.sign ((polyTrim p).getLastD 0) <;> rfl

private lemma polyDerivSignRight_go_eq :
    ∀ (fuel : ℕ) (p : List ℚ) (a : ℚ),
      ratListToPoly p = 0 ∨ (ratListToPoly p).natDegree < fuel →
      polyDerivSignRight.go fuel p a = (ratListToPoly p).derivSignRight a
  | 0, p, a, h => h.elim (fun hp0 ↦ by rw [polyDerivSignRight.go, hp0, derivSignRight_zero])
      (fun hlt ↦ by omega)
  | fuel + 1, p, a, h => by
    simp only [polyDerivSignRight.go]; split_ifs with hv
    · have hderiv : ratListToPoly (polyDeriv p) = 0 ∨
          (ratListToPoly (polyDeriv p)).natDegree < fuel := by
        rw [ratListToPoly_polyDeriv]; rcases h with hp0 | hlt
        · left; simp [hp0]
        · by_cases h0 : (ratListToPoly p).natDegree = 0
          · left; rw [eq_C_of_natDegree_eq_zero h0, derivative_C]
          · right; have := natDegree_derivative_le (ratListToPoly p); omega
      rw [polyDerivSignRight_go_eq fuel (polyDeriv p) a hderiv, ratListToPoly_polyDeriv]
      exact derivSignRight_derivative_of_isRoot
        (IsRoot.def.mpr (by rw [eval_ratListToPoly]; exact beq_iff_eq.mp hv))
    · rw [ratSign_eq_sign, ← eval_ratListToPoly,
        derivSignRight_eq_sign_eval _ (by rw [eval_ratListToPoly]; exact mt beq_iff_eq.mpr hv)]

/-- Agreement of `Polynomial.polyDerivSignRight` with `Polynomial.derivSignRight` in `ℚ[X]`. -/
theorem polyDerivSignRight_eq (p : List ℚ) (a : ℚ) :
    polyDerivSignRight p a = (ratListToPoly p).derivSignRight a := by
  rw [polyDerivSignRight]
  have h : ratListToPoly (polyTrim p) = 0 ∨
      (ratListToPoly (polyTrim p)).natDegree < (polyTrim p).length := by
    by_cases hp : polyTrim p = []
    · left; rw [hp, ratListToPoly_nil]
    · right; rw [ratListToPoly_polyTrim, natDegree_ratListToPoly_of_polyTrim]
      have := List.length_pos_iff.mpr hp; omega
  rw [polyDerivSignRight_go_eq _ _ _ h, ratListToPoly_polyTrim]

/-- Agreement of `Polynomial.polySignVarRight` with `TauCeti.Sturm.signVariationsRight`. -/
theorem polySignVarRight_eq (cs : List (List ℚ)) (a : ℚ) :
    polySignVarRight cs a = TauCeti.Sturm.signVariationsRight (cs.map ratListToPoly) a := by
  rw [polySignVarRight, signListVar_eq, TauCeti.Sturm.signVariationsRight_def, List.map_map]
  exact congrArg (List.signVariations (α := SignType))
    (List.map_congr_left fun p _ ↦ polyDerivSignRight_eq p a)

end ListPolyEngine

section SturmCertification

/-- Computable test certifying that a rational polynomial is nonzero and splits over
$\mathbb{R}$. -/
def allRootsRealBool (p : List ℚ) : Bool :=
  let p' := polyTrim p; go p'.length p'
where
  /-- Fuel-bounded squarefree real-splitting loop for `Polynomial.allRootsRealBool`. -/
  go : ℕ → List ℚ → Bool
    | 0, _ => false
    | fuel + 1, p => match polyTrim p with
      | [] => false | [_] => true
      | p' =>
        let d := polyGcd p' (polyDeriv p'); let s := polyTrim (polyDivMod p' d).1
        let seq := polySturmSeq s (polyDeriv s)
        (polySignVarBot seq - polySignVarTop seq == s.length - 1) && go fuel d

private lemma nodup_roots_map_real_div_gcd {P : ℚ[X]} (hP : P ≠ 0) :
    ((P / gcd P P.derivative).map (Rat.castHom ℝ)).roots.Nodup := by
  set d := gcd P P.derivative; set s := P / d; set f := Rat.castHom ℝ
  have hdvdP : d ∣ P := gcd_dvd_left P P.derivative
  have hd0 : d ≠ 0 := fun h0 ↦ hP (zero_dvd_iff.mp (h0 ▸ hdvdP))
  have hPeq : d * s = P := EuclideanDomain.mul_div_cancel' hd0 hdvdP
  obtain ⟨w, hw⟩ : EuclideanDomain.gcd P P.derivative ∣ d :=
    dvd_gcd (EuclideanDomain.gcd_dvd_left _ _) (EuclideanDomain.gcd_dvd_right _ _)
  have hPR0 := (Polynomial.map_ne_zero_iff f.injective).mpr hP
  have hdR0 := (Polynomial.map_ne_zero_iff f.injective).mpr hd0
  have hsR0 := (Polynomial.map_ne_zero_iff f.injective).mpr (right_ne_zero_of_mul (hPeq.symm ▸ hP))
  rw [Multiset.nodup_iff_count_le_one]; intro r; rw [count_roots]
  have hmul : (P.map f).rootMultiplicity r =
      (d.map f).rootMultiplicity r + (s.map f).rootMultiplicity r := by
    rw [← rootMultiplicity_mul (mul_ne_zero hdR0 hsR0), ← Polynomial.map_mul, hPeq]
  rcases Nat.eq_zero_or_pos ((P.map f).rootMultiplicity r) with hm0 | hmpos
  · omega
  · have hpowP := (pow_dvd_pow _ (Nat.sub_le _ 1)).trans (pow_rootMultiplicity_dvd (P.map f) r)
    have hpowP' : (X - C r) ^ ((P.map f).rootMultiplicity r - 1) ∣ (P.map f).derivative := by
      by_cases hder0 : (P.map f).derivative = 0
      · simp [hder0]
      · exact (le_rootMultiplicity_iff hder0).mp <| by
          rw [derivative_rootMultiplicity_of_root_of_mem_nonZeroDivisors
            ((rootMultiplicity_pos hPR0).mp hmpos)
            (mem_nonZeroDivisors_of_ne_zero (Nat.cast_ne_zero.mpr hmpos.ne'))]
    have hlin : d = (P * EuclideanDomain.gcdA P P.derivative +
        P.derivative * EuclideanDomain.gcdB P P.derivative) * w := by
      rw [hw, EuclideanDomain.gcd_eq_gcd_ab]
    have hlinR : d.map f = (P.map f * (EuclideanDomain.gcdA P P.derivative).map f +
        (P.map f).derivative * (EuclideanDomain.gcdB P P.derivative).map f) * w.map f := by
      simpa [Polynomial.derivative_map] using congrArg (Polynomial.map f) hlin
    have hd_ge := (le_rootMultiplicity_iff hdR0).mpr <| hlinR ▸ dvd_mul_of_dvd_left
      (dvd_add (dvd_mul_of_dvd_left hpowP _) (dvd_mul_of_dvd_left hpowP' _)) _
    omega

private lemma polySignVarTop_sturm_map (s : List ℚ) :
    polySignVarTop (polySturmSeq s (polyDeriv s)) = TauCeti.Sturm.signVariationsAtTop
      (sturmSeq ((ratListToPoly s).map (Rat.castHom ℝ))
        ((ratListToPoly s).map (Rat.castHom ℝ)).derivative) := by
  rw [polySignVarTop_eq, map_ratListToPoly_polySturmSeq, ratListToPoly_polyDeriv,
    ← TauCeti.Sturm.signVariationsAtTop_map _ (Rat.castHom ℝ) Rat.cast_strictMono,
    ← sturmSeq_map, derivative_map]

private lemma allRootsRealBool_go_eq_true_iff :
    ∀ (fuel : ℕ) (p : List ℚ), (polyTrim p).length ≤ fuel →
      (allRootsRealBool.go fuel p = true ↔
        ratListToPoly p ≠ 0 ∧ ((ratListToPoly p).map (Rat.castHom ℝ)).Splits)
  | 0, p, hlen => by
    rw [allRootsRealBool.go, (polyTrim_eq_nil_iff p).mp
      (List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hlen))]; simp
  | fuel + 1, p, hlen => by
    simp only [allRootsRealBool.go]; cases hp : polyTrim p with
    | nil => rw [(polyTrim_eq_nil_iff p).mp hp]; simp
    | cons a t => cases t with
      | nil =>
        have hpa : ratListToPoly p = C a := by
          rw [← ratListToPoly_polyTrim, hp, ratListToPoly_cons, ratListToPoly_nil,
            mul_zero, add_zero]
        have ha : a ≠ 0 := by
          simpa [hp] using getLastD_polyTrim_ne_zero (p := p) (by simp [hp])
        simp [hpa, ha, Splits.C]
      | cons b u =>
        have hp_eq : ratListToPoly (a :: b :: u) = ratListToPoly p := by
          rw [← hp, ratListToPoly_polyTrim]
        have hP0 : ratListToPoly p ≠ 0 := mt (polyTrim_eq_nil_iff p).mpr (by simp [hp])
        have hdegP : (ratListToPoly p).natDegree = u.length + 1 := by
          rw [natDegree_ratListToPoly_of_polyTrim, hp]; simp
        have hP'_ne : (ratListToPoly p).derivative ≠ 0 := fun h0 ↦ by
          have := derivative_eq_zero.mp h0; omega
        set d := polyGcd (a :: b :: u) (polyDeriv (a :: b :: u))
        set s := polyTrim (polyDivMod (a :: b :: u) d).1; set f := Rat.castHom ℝ
        have hd_eq : ratListToPoly d = gcd (ratListToPoly p) (ratListToPoly p).derivative := by
          rw [ratListToPoly_polyGcd, ratListToPoly_polyDeriv, hp_eq]
        have hdvdP : ratListToPoly d ∣ ratListToPoly p := hd_eq ▸ gcd_dvd_left _ _
        have hd0 : ratListToPoly d ≠ 0 := fun h0 ↦ hP0 (zero_dvd_iff.mp (h0 ▸ hdvdP))
        have hs_eq : ratListToPoly s = ratListToPoly p / ratListToPoly d := by
          rw [ratListToPoly_polyTrim, ratListToPoly_polyDivMod_fst, hp_eq]
        have hmul : ratListToPoly d * ratListToPoly s = ratListToPoly p :=
          hs_eq ▸ EuclideanDomain.mul_div_cancel' hd0 hdvdP
        have hs0 : ratListToPoly s ≠ 0 := right_ne_zero_of_mul (hmul.symm ▸ hP0)
        have hd_len : (polyTrim d).length ≤ fuel := by
          have hd_deg := natDegree_le_of_dvd (hd_eq ▸ gcd_dvd_right _ _) hP'_ne
          have := natDegree_derivative_le (ratListToPoly p)
          rw [natDegree_ratListToPoly_of_polyTrim] at hd_deg; rw [hp] at hlen
          have := List.length_pos_iff.mpr (mt (polyTrim_eq_nil_iff d).mp hd0)
          simp only [List.length_cons] at hlen; omega
        have hcard_int := TauCeti.Sturm.card_roots_toFinset_univ ((ratListToPoly s).map f)
        have hbot : polySignVarBot (polySturmSeq s (polyDeriv s)) =
            TauCeti.Sturm.signVariationsAtBot
              (sturmSeq ((ratListToPoly s).map f) ((ratListToPoly s).map f).derivative) := by
          rw [polySignVarBot_eq, map_ratListToPoly_polySturmSeq, ratListToPoly_polyDeriv,
            ← TauCeti.Sturm.signVariationsAtBot_map _ f Rat.cast_strictMono, ← sturmSeq_map,
            derivative_map]
        rw [← hbot, ← polySignVarTop_sturm_map s] at hcard_int
        have hdiff : polySignVarBot (polySturmSeq s (polyDeriv s)) -
            polySignVarTop (polySturmSeq s (polyDeriv s)) =
              ((ratListToPoly s).map f).roots.card := by
          rw [← Multiset.toFinset_card_of_nodup (hs_eq ▸ hd_eq ▸ nodup_roots_map_real_div_gcd hP0)]
          omega
        have hs_deg : s.length - 1 = ((ratListToPoly s).map f).natDegree := by
          rw [natDegree_map_eq_of_injective f.injective, natDegree_ratListToPoly_of_polyTrim,
            polyTrim_polyTrim]
        have hPR_eq : (ratListToPoly p).map f =
            (ratListToPoly d).map f * (ratListToPoly s).map f := by rw [← Polynomial.map_mul, hmul]
        have hmulR : (ratListToPoly d).map f * (ratListToPoly s).map f ≠ 0 :=
          mul_ne_zero ((Polynomial.map_ne_zero_iff f.injective).mpr hd0)
            ((Polynomial.map_ne_zero_iff f.injective).mpr hs0)
        change ((polySignVarBot (polySturmSeq s (polyDeriv s)) -
            polySignVarTop (polySturmSeq s (polyDeriv s)) == s.length - 1) &&
            allRootsRealBool.go fuel d) = true ↔ _
        rw [Bool.and_eq_true, beq_iff_eq, hdiff, hs_deg, ← splits_iff_card_roots,
          allRootsRealBool_go_eq_true_iff fuel d hd_len, hPR_eq]
        exact ⟨fun ⟨hsp_s, _, hsp_d⟩ ↦ ⟨hP0, hsp_d.mul hsp_s⟩, fun ⟨_, hsp_mul⟩ ↦
          ⟨Splits.of_dvd hsp_mul hmulR (dvd_mul_left _ _), hd0,
            Splits.of_dvd hsp_mul hmulR (dvd_mul_right _ _)⟩⟩

/-- Exact soundness and completeness of `Polynomial.allRootsRealBool`. -/
theorem allRootsRealBool_eq_true_iff (p : List ℚ) :
    allRootsRealBool p = true ↔
      ratListToPoly p ≠ 0 ∧ ((ratListToPoly p).map (Rat.castHom ℝ)).Splits := by
  rw [allRootsRealBool,
    allRootsRealBool_go_eq_true_iff _ _ (by rw [polyTrim_polyTrim]), ratListToPoly_polyTrim]

/-- Compute $E(X)$ satisfying $E(X^2) = p(X) p(-X)$ from the even coefficients of $p(X) p(-X)$. -/
def evenSquarePoly (p : List ℚ) : List ℚ := polyTrim (evens (polyMul p (negOdd p)))
where
  /-- Negate odd-indexed coefficients, realizing $p(-X)$. -/
  negOdd : List ℚ → List ℚ | [] => [] | [a] => [a] | a :: b :: l => a :: (-b) :: negOdd l
  /-- Extract even-indexed entries `[a₀, a₂, a₄, …]`. -/
  evens : List ℚ → List ℚ | [] => [] | [a] => [a] | a :: _ :: l => a :: evens l

private lemma ratListToPoly_negOdd :
    ∀ p : List ℚ, ratListToPoly (evenSquarePoly.negOdd p) = (ratListToPoly p).comp (-X)
  | [] | [_] => by simp [evenSquarePoly.negOdd]
  | a :: b :: l => by
    simp only [evenSquarePoly.negOdd, ratListToPoly_cons, ratListToPoly_negOdd l, add_comp,
      mul_comp, C_comp, X_comp, map_neg]; ring

private lemma coeff_ratListToPoly_evens :
    ∀ (p : List ℚ) (n : ℕ),
      (ratListToPoly (evenSquarePoly.evens p)).coeff n = (ratListToPoly p).coeff (2 * n)
  | [], _ => by simp [evenSquarePoly.evens]
  | [a], n => by cases n <;> simp [evenSquarePoly.evens, coeff_C]
  | a :: b :: l, 0 => by simp [evenSquarePoly.evens]
  | a :: b :: l, n + 1 => by
    simpa [evenSquarePoly.evens, show 2 * (n + 1) = 2 * n + 2 by omega] using
      coeff_ratListToPoly_evens l n

/-- Fundamental identity $E(X^2) = p(X) p(-X)$ for `Polynomial.evenSquarePoly`. -/
theorem comp_X_sq_ratListToPoly_evenSquarePoly (p : List ℚ) :
    (ratListToPoly (evenSquarePoly p)).comp (X ^ 2) =
      ratListToPoly p * (ratListToPoly p).comp (-X) := by
  set Q := ratListToPoly p * (ratListToPoly p).comp (-X)
  have hQ_even : Q.comp (-X) = Q := by
    simp only [Q, mul_comp, comp_assoc, neg_comp, X_comp, neg_neg, comp_X, mul_comm]
  ext n; rw [evenSquarePoly, ratListToPoly_polyTrim, ← expand_eq_comp_X_pow,
    coeff_expand (by decide : 0 < 2)]
  split_ifs with h2
  · obtain ⟨k, rfl⟩ := h2
    rw [Nat.mul_div_cancel_left k (by decide : 0 < 2), coeff_ratListToPoly_evens,
      ratListToPoly_polyMul, ratListToPoly_negOdd]
  · have hc := congrArg (·.coeff n) hQ_even
    rw [show (-X : ℚ[X]) = C (-1) * X by simp, comp_C_mul_X_coeff,
      (Nat.not_even_iff_odd.mp fun ⟨k, hk⟩ ↦ h2 ⟨k, by omega⟩).neg_one_pow, mul_neg_one] at hc
    linarith

/-- Computable decision procedure certifying `Polynomial.IsRealWeilPolynomial` on `intListToPoly h`:
checks $q > 0$, monicity of degree $g$, real splitting, and no root of $E$ in $(4q, +\infty)$. -/
def isRealWeilBool (q g : ℕ) (h : List ℤ) : Bool :=
  if q == 0 then false
  else
    let p := polyTrim (h.map Rat.ofInt)
    if p.length == g + 1 && p.getLastD 0 == 1 && allRootsRealBool p then
      let E := evenSquarePoly p; let S := polySturmSeq E (polyDeriv E)
      polySignVarRight S (Rat.ofInt (4 * (q : ℤ))) == polySignVarTop S
    else false

/-- Exact soundness and completeness of `Polynomial.isRealWeilBool` for `IsRealWeilPolynomial`. -/
theorem isRealWeilBool_eq_true_iff (q g : ℕ) (h : List ℤ) :
    isRealWeilBool q g h = true ↔ (intListToPoly h).IsRealWeilPolynomial q g := by
  set f : ℚ →+* ℝ := Rat.castHom ℝ; set p := polyTrim (h.map Rat.ofInt)
  have hp_rat : ratListToPoly p = (intListToPoly h).map (Int.castRingHom ℚ) := by
    rw [ratListToPoly_polyTrim, show h.map Rat.ofInt = h.map (Int.cast : ℤ → ℚ) from rfl,
      intListToPoly_map_rat]
  have hp_real : (ratListToPoly p).map f = (intListToPoly h).map (algebraMap ℤ ℝ) := by
    rw [hp_rat, Polynomial.map_map, RingHom.ext_int (f.comp (Int.castRingHom ℚ)) (algebraMap ℤ ℝ)]
  have hmon_deg : (p.length = g + 1 ∧ p.getLastD 0 = 1) ↔
      (intListToPoly h).Monic ∧ (intListToPoly h).natDegree = g := by
    have hinj : Function.Injective (Int.castRingHom ℚ) := Int.cast_injective
    have hdeg_eq : (intListToPoly h).natDegree = p.length - 1 := by
      rw [← natDegree_map_eq_of_injective hinj, ← hp_rat, natDegree_ratListToPoly_of_polyTrim,
        polyTrim_polyTrim]
    have hlc_eq : ((intListToPoly h).leadingCoeff : ℚ) = p.getLastD 0 := by
      rw [← eq_intCast (Int.castRingHom ℚ), ← leadingCoeff_map_of_injective hinj, ← hp_rat,
        leadingCoeff_ratListToPoly, polyTrim_polyTrim]
    refine ⟨fun ⟨hlen, hlast⟩ ↦ ⟨by rw [Monic]; exact_mod_cast (hlc_eq.trans hlast), by omega⟩,
      fun ⟨hmon, hdeg⟩ ↦ ?_⟩
    have hpos : 0 < p.length := List.length_pos_iff.mpr fun hnil ↦ hmon.ne_zero
      ((Polynomial.map_eq_zero_iff hinj).mp (hp_rat.symm.trans (by rw [hnil, ratListToPoly_nil])))
    exact ⟨by omega, by rw [← hlc_eq, hmon.leadingCoeff, Int.cast_one]⟩
  rw [isRealWeilPolynomial_iff_splits_real]; simp only [isRealWeilBool]
  by_cases hq0 : q = 0
  · simp [hq0]
  · simp only [beq_iff_eq, hq0, ↓reduceIte, Nat.pos_of_ne_zero hq0, true_and]
    split_ifs with hcond
    · simp only [Bool.and_eq_true, beq_iff_eq, allRootsRealBool_eq_true_iff] at hcond
      obtain ⟨hmon, hdeg⟩ := hmon_deg.mp ⟨hcond.1.1, hcond.1.2⟩
      have hsp_real : ((intListToPoly h).map (algebraMap ℤ ℝ)).Splits := hp_real ▸ hcond.2.2
      have hcard : ((intListToPoly h).map (algebraMap ℤ ℝ)).roots.card = g := by
        rw [hsp_real.natDegree_eq_card_roots.symm, hmon.natDegree_map, hdeg]
      set E := evenSquarePoly p; set ER := (ratListToPoly E).map f
      set HR := (intListToPoly h).map (algebraMap ℤ ℝ)
      have hHR0 : HR ≠ 0 := (hmon.map (algebraMap ℤ ℝ)).ne_zero
      have hcompE : ER.comp (X ^ 2) = HR * HR.comp (-X) := by
        simpa only [ER, HR, map_comp, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_mul,
          Polynomial.map_neg, hp_real] using
          congrArg (Polynomial.map f) (comp_X_sq_ratListToPoly_evenSquarePoly p)
      have hER_eval : ∀ x : ℝ, ER.eval (x ^ 2) = HR.eval x * HR.eval (-x) := fun x ↦ by
        simpa [eval_comp] using congrArg (eval x) hcompE
      have hER_ne : ER ≠ 0 := fun h0 ↦
        mul_ne_zero hHR0 (mt comp_neg_X_eq_zero_iff.mp hHR0)
          (by rw [h0, zero_comp] at hcompE; exact hcompE.symm)
      have hright : polySignVarRight (polySturmSeq E (polyDeriv E)) (Rat.ofInt (4 * (q : ℤ))) =
          TauCeti.Sturm.signVariationsRight (sturmSeq ER ER.derivative) (4 * (q : ℝ)) := by
        rw [polySignVarRight_eq, map_ratListToPoly_polySturmSeq, ratListToPoly_polyDeriv,
          ← TauCeti.Sturm.signVariationsRight_map _ f Rat.cast_strictMono, ← sturmSeq_map,
          derivative_map,
          show f (Rat.ofInt (4 * (q : ℤ))) = 4 * (q : ℝ) by simp [f, Rat.ofInt_eq_cast]]
      have hIoi := TauCeti.Sturm.card_roots_toFinset_Ioi ER (4 * (q : ℝ))
      rw [← hright, ← polySignVarTop_sturm_map E] at hIoi
      have hcard_zero : (polySignVarRight (polySturmSeq E (polyDeriv E)) (Rat.ofInt (4 * (q : ℤ))) =
          polySignVarTop (polySturmSeq E (polyDeriv E))) ↔
            (ER.roots.toFinset.filter (4 * (q : ℝ) < ·)).card = 0 := by omega
      rw [beq_iff_eq, hcard_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      refine ⟨fun hno ↦ ⟨hmon, hdeg, hsp_real, hcard, fun x hx ↦ ?_⟩, fun ⟨_, _, _, _, hIcc⟩ ↦ ?_⟩
      · rw [Set.mem_Icc, ← real_sq_le_four_mul_iff_mem_Icc]; by_contra hgt; push Not at hgt
        exact hno (by rw [Multiset.mem_toFinset, mem_roots hER_ne, IsRoot.def, hER_eval,
          (mem_roots hHR0).mp hx, zero_mul]) hgt
      · intro y hy hgt
        have hy_pos : 0 ≤ y := le_trans (by positivity : (0 : ℝ) ≤ 4 * (q : ℝ)) hgt.le
        have hprod : HR.eval (Real.sqrt y) * HR.eval (-Real.sqrt y) = 0 := by
          rw [← hER_eval, Real.sq_sqrt hy_pos, (mem_roots hER_ne).mp (Multiset.mem_toFinset.mp hy)]
        rcases mul_eq_zero.mp hprod with hx0 | hnx0
        · have hle := (real_sq_le_four_mul_iff_mem_Icc q (Real.sqrt y)).mpr
            (hIcc _ ((mem_roots hHR0).mpr hx0))
          rw [Real.sq_sqrt hy_pos] at hle; linarith
        · have hle := (real_sq_le_four_mul_iff_mem_Icc q (-Real.sqrt y)).mpr
            (hIcc _ ((mem_roots hHR0).mpr hnx0))
          rw [neg_sq, Real.sq_sqrt hy_pos] at hle; linarith
    · simp only [false_iff]; rintro ⟨hmon, hdeg, hsp, _, _⟩; apply hcond
      obtain ⟨hlen, hlast⟩ := hmon_deg.mpr ⟨hmon, hdeg⟩
      have hp0 : ratListToPoly p ≠ 0 := hp_rat ▸ (Polynomial.map_ne_zero_iff
        (Int.cast_injective : Function.Injective (Int.castRingHom ℚ))).mpr hmon.ne_zero
      change (p.length == g + 1 && p.getLastD 0 == 1 && allRootsRealBool p) = true
      rw [Bool.and_eq_true, Bool.and_eq_true, beq_iff_eq, beq_iff_eq]
      exact ⟨⟨hlen, hlast⟩, (allRootsRealBool_eq_true_iff p).mpr ⟨hp0, hp_real.symm ▸ hsp⟩⟩

end SturmCertification

section CoefficientAndTraceBounds

private lemma sq_newtonPowerSum_one_le_mul_two {q g : ℕ} {h : ℤ[X]}
    (hh : h.IsRealWeilPolynomial q g) :
    h.newtonPowerSum g 1 ^ 2 ≤ (g : ℤ) * h.newtonPowerSum g 2 := by
  obtain ⟨_, hmon, hdeg, hsp, hcard, _⟩ := (isRealWeilPolynomial_iff_splits_real q g h).mp hh
  have hcs := Multiset.sq_sum_le_card_mul_sum_sq (h.map (algebraMap ℤ ℝ)).roots
  have hS1 : ((h.newtonPowerSum g 1 : ℤ) : ℝ) = ((h.map (algebraMap ℤ ℝ)).roots).sum := by
    simpa using cast_newtonPowerSum_eq_sum_roots_map hsp hmon hdeg 1
  rw [hcard, ← hS1, ← cast_newtonPowerSum_eq_sum_roots_map (K := ℝ) hsp hmon hdeg 2] at hcs
  exact_mod_cast hcs

/-- Second Newton power-sum bound for a real $q$-Weil polynomial: $S_2(g, h) \le 4 g q$. -/
theorem newtonPowerSum_two_le_of_isRealWeilPolynomial {q g : ℕ} {h : ℤ[X]}
    (hh : h.IsRealWeilPolynomial q g) :
    h.newtonPowerSum g 2 ≤ 4 * (g : ℤ) * (q : ℤ) := by
  obtain ⟨_, hmon, hdeg, hsp, hcard, hIcc⟩ := (isRealWeilPolynomial_iff_splits_real q g h).mp hh
  suffices hreal : ((h.newtonPowerSum g 2 : ℤ) : ℝ) ≤ 4 * (g : ℝ) * (q : ℝ) by exact_mod_cast hreal
  rw [cast_newtonPowerSum_eq_sum_roots_map hsp hmon hdeg 2]
  have hle := Multiset.sum_le_card_nsmul ((h.map (algebraMap ℤ ℝ)).roots.map (· ^ 2)) (4 * (q : ℝ))
    fun y hy ↦ by
      rcases Multiset.mem_map.mp hy with ⟨x, hx, rfl⟩
      exact (real_sq_le_four_mul_iff_mem_Icc q x).mpr (hIcc x hx)
  rw [Multiset.card_map, hcard, nsmul_eq_mul] at hle; linarith

/-- Subleading coefficient bound $h_{g - 1}^2 \le 4 g^2 q$ for a real $q$-Weil polynomial
($g \ge 1$). -/
theorem sq_coeff_sub_one_le_of_isRealWeilPolynomial {q g : ℕ} (hg : 1 ≤ g) {h : ℤ[X]}
    (hh : h.IsRealWeilPolynomial q g) :
    h.coeff (g - 1) ^ 2 ≤ 4 * (g : ℤ) ^ 2 * (q : ℤ) := by
  have h1 := sq_newtonPowerSum_one_le_mul_two hh
  have h2 := newtonPowerSum_two_le_of_isRealWeilPolynomial hh
  rw [newtonPowerSum_one h hg, neg_sq] at h1; have : (0 : ℤ) ≤ g := Nat.cast_nonneg g; nlinarith

/-- Two-sided bounds on $h_{g - 2}$ for a real $q$-Weil polynomial of genus $g \ge 2$. -/
theorem coeff_sub_two_bounds_of_isRealWeilPolynomial {q g : ℕ} (hg : 2 ≤ g) {h : ℤ[X]}
    (hh : h.IsRealWeilPolynomial q g) :
    h.coeff (g - 1) ^ 2 - 4 * (g : ℤ) * (q : ℤ) ≤ 2 * h.coeff (g - 2) ∧
      2 * (g : ℤ) * h.coeff (g - 2) ≤ ((g : ℤ) - 1) * h.coeff (g - 1) ^ 2 := by
  have h1 := sq_newtonPowerSum_one_le_mul_two hh
  have h2 := newtonPowerSum_two_le_of_isRealWeilPolynomial hh
  rw [newtonPowerSum_one h (by omega), newtonPowerSum_two h hg, neg_sq] at h1
  rw [newtonPowerSum_two h hg] at h2; exact ⟨by linarith, by nlinarith⟩

/-- Binomial coefficient bound $h_{g - k}^2 \le \binom{g}{k}^2 (4 q)^k$ for $k \le g$. -/
theorem sq_coeff_le_of_isRealWeilPolynomial {q g k : ℕ} (hk : k ≤ g) {h : ℤ[X]}
    (hh : h.IsRealWeilPolynomial q g) :
    h.coeff (g - k) ^ 2 ≤ (g.choose k : ℤ) ^ 2 * (4 * (q : ℤ)) ^ k := by
  obtain ⟨_, hmon, hdeg, hsp, _, hIcc⟩ := (isRealWeilPolynomial_iff_splits_real q g h).mp hh
  set hr : ℝ[X] := h.map (algebraMap ℤ ℝ); set B : ℝ := 2 * Real.sqrt q
  have hB : 0 ≤ B := by positivity
  have hBsq : B ^ 2 = 4 * (q : ℝ) := by
    simp only [B]; rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg q)]; ring
  have hmem : ∀ x ∈ hr.roots, ‖x‖ ≤ B := fun x hx ↦ by
    have hsq := (real_sq_le_four_mul_iff_mem_Icc q x).mpr (hIcc x hx)
    rw [Real.norm_eq_abs]; rwa [← hBsq, sq_le_sq, abs_of_nonneg hB] at hsq
  have hbound := coeff_le_of_roots_le (f := RingHom.id ℝ) (g - k) (hmon.map (algebraMap ℤ ℝ))
    (by simpa [hr] using hsp) (by simpa [hr] using hmem)
  rw [Polynomial.map_id, hmon.natDegree_map, hdeg, Nat.sub_sub_self hk, Nat.choose_symm hk,
    Real.norm_eq_abs, coeff_map, eq_intCast] at hbound
  suffices hreal : (h.coeff (g - k) : ℝ) ^ 2 ≤ (g.choose k : ℝ) ^ 2 * (4 * (q : ℝ)) ^ k by
    exact_mod_cast hreal
  have hsq := pow_le_pow_left₀ (abs_nonneg _) hbound 2
  rw [sq_abs, mul_pow, ← pow_mul, mul_comm k 2, pow_mul, hBsq, mul_comm] at hsq; exact hsq

/-- Hasse--Weil Frobenius trace bound $T_r(q, g, h)^2 \le 4 g^2 q^r$ for all $r \in \mathbb{N}$. -/
theorem sq_realWeilFrobTrace_le_of_isRealWeilPolynomial {q g : ℕ} {h : ℤ[X]}
    (hh : h.IsRealWeilPolynomial q g) (r : ℕ) :
    realWeilFrobTrace q g h r ^ 2 ≤ 4 * (g : ℤ) ^ 2 * (q : ℤ) ^ r := by
  have hf := hh.isWeilPolynomial_weilLiftPoly
  have hf_mon := hf.isQReciprocalPoly.monic; have hf_deg := hf.isQReciprocalPoly.natDegree_eq
  set fc : ℂ[X] := (weilLiftPoly q g h).map (algebraMap ℤ ℂ)
  have hsp : fc.Splits := IsAlgClosed.splits fc
  have hcard : fc.roots.card = 2 * g := by
    rw [hsp.natDegree_eq_card_roots.symm, hf_mon.natDegree_map, hf_deg]
  have htrace_eq : (realWeilFrobTrace q g h r : ℂ) = (fc.roots.map (· ^ r)).sum := by
    rw [realWeilFrobTrace_eq_newtonPowerSum_weilLiftPoly q hh.monic hh.natDegree_eq r]
    exact cast_newtonPowerSum_eq_sum_roots_map hsp hf_mon hf_deg r
  have hnorm_le : ‖(realWeilFrobTrace q g h r : ℂ)‖ ≤ (2 * g : ℝ) * (Real.sqrt q) ^ r := by
    rw [htrace_eq]
    have hsum := Multiset.sum_le_card_nsmul ((fc.roots.map (· ^ r)).map (‖·‖)) ((Real.sqrt q) ^ r)
      fun y hy ↦ by
        rcases Multiset.mem_map.mp hy with ⟨w, hw, rfl⟩
        rcases Multiset.mem_map.mp hw with ⟨z, hz, rfl⟩
        have hrt : aeval z (weilLiftPoly q g h) = 0 := by
          rw [aeval_def, ← eval_map]; exact (mem_roots (hf_mon.map (algebraMap ℤ ℂ)).ne_zero).mp hz
        rw [norm_pow, hf.norm_eq_sqrt hrt]
    rw [Multiset.card_map, Multiset.card_map, hcard, nsmul_eq_mul] at hsum
    exact (norm_multiset_sum_le _).trans (by push_cast at hsum ⊢; linarith)
  have habs : |(realWeilFrobTrace q g h r : ℝ)| ≤ (2 * g : ℝ) * (Real.sqrt q) ^ r := by
    simpa [Complex.norm_intCast] using hnorm_le
  suffices hreal : (realWeilFrobTrace q g h r : ℝ) ^ 2 ≤ 4 * (g : ℝ) ^ 2 * (q : ℝ) ^ r by
    exact_mod_cast hreal
  have hsq := pow_le_pow_left₀ (abs_nonneg _) habs 2
  rw [sq_abs, mul_pow, mul_pow, ← pow_mul, mul_comm r 2, pow_mul,
    Real.sq_sqrt (Nat.cast_nonneg q)] at hsq; linarith

end CoefficientAndTraceBounds

section ComputableFrobeniusTraces

/-- Computable $r$-th formal Frobenius trace on `h : List ℤ` at base `q` and formal genus `g`. -/
def realWeilFrobTraceList (q g : ℕ) (h : List ℤ) (r : ℕ) : ℤ :=
  let ps := (revSums h g r).reverse
  ((List.range (r + 1)).map fun k ↦ dicksonOneCoeff (q : ℤ) r k * ps.getD k 0).sum
where
  /-- Reversed list `[S_k, S_{k-1}, …, S_0]` of formal Newton power sums. -/
  revSums (h : List ℤ) (g : ℕ) : ℕ → List ℤ
    | 0 => [(g : ℤ)]
    | k + 1 =>
      let prev := revSums h g k
      let next := if k + 1 ≤ g then
          -((List.range k).map fun j ↦ h.getD (g - (j + 1)) 0 * prev.getD j 0).sum -
            ((k + 1 : ℕ) : ℤ) * h.getD (g - (k + 1)) 0
        else -((List.range g).map fun j ↦ h.getD (g - (j + 1)) 0 * prev.getD j 0).sum
      next :: prev

/-- Computable $r$-th formal rational point count $q^r + 1 - T_r$ on `h : List ℤ`. -/
def realWeilPointCountList (q g : ℕ) (h : List ℤ) (r : ℕ) : ℤ :=
  ((q ^ r : ℕ) : ℤ) + 1 - realWeilFrobTraceList q g h r

private lemma list_range_map_sum_eq_finset {α : Type*} [AddCommMonoid α] (n : ℕ) (f : ℕ → α) :
    ((List.range n).map f).sum = ∑ j ∈ Finset.range n, f j := by
  rw [← Multiset.sum_coe, ← Multiset.map_coe]; rfl

private lemma revSums_spec (h : List ℤ) (g : ℕ) :
    ∀ k : ℕ, (realWeilFrobTraceList.revSums h g k).length = k + 1 ∧
      ∀ j ≤ k, (realWeilFrobTraceList.revSums h g k).getD j 0 =
        (intListToPoly h).newtonPowerSum g (k - j)
  | 0 => ⟨rfl, fun j hj ↦ by
      obtain rfl : j = 0 := Nat.eq_zero_of_le_zero hj; simp [realWeilFrobTraceList.revSums]⟩
  | k + 1 => by
    obtain ⟨hlen, hget⟩ := revSums_spec h g k
    have hsum : ∀ n ≤ k + 1,
        ∑ j ∈ Finset.range n,
          h.getD (g - (j + 1)) 0 * (realWeilFrobTraceList.revSums h g k).getD j 0 =
        ∑ i ∈ Finset.Ico 1 (n + 1),
          (intListToPoly h).coeff (g - i) * (intListToPoly h).newtonPowerSum g (k + 1 - i) :=
      fun n hn ↦ by
        rw [Finset.sum_Ico_eq_sum_range, show n + 1 - 1 = n by omega]
        refine Finset.sum_congr rfl fun j hj ↦ ?_; rw [Finset.mem_range] at hj
        rw [Nat.add_comm 1 j, coeff_intListToPoly, ← List.getD_eq_getElem?_getD,
          hget j (by omega), show k + 1 - (j + 1) = k - j by omega]
    have hhead : (realWeilFrobTraceList.revSums h g (k + 1)).getD 0 0 =
        (intListToPoly h).newtonPowerSum g (k + 1) := by
      simp only [realWeilFrobTraceList.revSums, List.getD_cons_zero]; split_ifs with hkg
      · rw [newtonPowerSum_of_le (intListToPoly h) g (Nat.succ_pos k) hkg,
          list_range_map_sum_eq_finset, hsum k (Nat.le_succ k), coeff_intListToPoly,
          ← List.getD_eq_getElem?_getD]
      · rw [newtonPowerSum_of_gt (intListToPoly h) g (Nat.lt_of_not_ge hkg),
          list_range_map_sum_eq_finset, hsum g (by omega),
          show Finset.Ico 1 (g + 1) = Finset.Icc 1 g by rfl]
    refine ⟨by simp [realWeilFrobTraceList.revSums, hlen], fun j hj ↦ ?_⟩
    cases j with
    | zero => simpa using hhead
    | succ j => simpa [realWeilFrobTraceList.revSums] using hget j (Nat.le_of_succ_le_succ hj)

/-- Agreement of `Polynomial.realWeilFrobTraceList` with `Polynomial.realWeilFrobTrace`. -/
theorem realWeilFrobTraceList_eq (q g : ℕ) (h : List ℤ) (r : ℕ) :
    realWeilFrobTraceList q g h r = realWeilFrobTrace q g (intListToPoly h) r := by
  rw [realWeilFrobTraceList, realWeilFrobTrace_def, list_range_map_sum_eq_finset]
  obtain ⟨hlen, hget⟩ := revSums_spec h g r
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkr : k ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk); congr 1
  rw [List.getD_eq_getElem?_getD, List.getElem?_reverse (by rw [hlen]; omega), hlen,
    show r + 1 - 1 - k = r - k by omega, ← List.getD_eq_getElem?_getD,
    hget (r - k) (Nat.sub_le r k), Nat.sub_sub_self hkr]

/-- Agreement of `Polynomial.realWeilPointCountList` with `Polynomial.realWeilPointCount`. -/
theorem realWeilPointCountList_eq (q g : ℕ) (h : List ℤ) (r : ℕ) :
    realWeilPointCountList q g h r = realWeilPointCount q g (intListToPoly h) r := by
  rw [realWeilPointCountList, realWeilPointCount_def, realWeilFrobTraceList_eq]

end ComputableFrobeniusTraces

section ConcreteWitnesses

/-- Concrete positive witness via `decide`: $X - 2$ is a real $2$-Weil polynomial of genus $1$. -/
theorem isRealWeilPolynomial_intListToPoly_neg_two_one :
    (intListToPoly [-2, 1]).IsRealWeilPolynomial 2 1 :=
  (isRealWeilBool_eq_true_iff 2 1 [-2, 1]).mp (by decide)

/-- Concrete negative witness via `decide`: $X^2 + 1$ has non-real roots. -/
theorem not_isRealWeilPolynomial_intListToPoly_one_zero_one :
    ¬ (intListToPoly [1, 0, 1]).IsRealWeilPolynomial 2 2 := by
  rw [← isRealWeilBool_eq_true_iff]; decide

/-- Concrete negative witness via `decide`: $X - 3$ has a root outside $[-2\sqrt{2}, 2\sqrt{2}]$. -/
theorem not_isRealWeilPolynomial_intListToPoly_neg_three_one :
    ¬ (intListToPoly [-3, 1]).IsRealWeilPolynomial 2 1 := by
  rw [← isRealWeilBool_eq_true_iff]; decide

end ConcreteWitnesses

end Polynomial
