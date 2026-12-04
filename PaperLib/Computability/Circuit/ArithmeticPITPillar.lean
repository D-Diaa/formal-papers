module

public import PaperLib.Computability.Circuit.ArithmeticPIT
public import PaperLib.Computability.Circuit.HeintzSchnorr
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.ZMod.Defs
public import Mathlib.SetTheory.Cardinal.Finite

import CslibFrontier.Foundations.Data.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Combinatorics.Nullstellensatz
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Polynomial Identity Testing Base Cases, Sharpness, and Depth-3 Hitting Sets

All theorems in this module are proved unconditionally under **standard Lean axioms**
(`propext`, `Classical.choice`, `Quot.sound`):

1. **Explicit base cases and hypothesis-sharpness witnesses**:
   - `sigmaPiSigma_hittingSet_topFanIn_one`: explicit hitting set of size at most `d * n + 1`
     on the moment curve for `ΣΠΣ(1, d)` circuits over any field with `d * n < |F|`.
   - `not_exists_hittingSet_sigmaPiSigma_zmod_two`: sharpness of the field-size bound, showing
     that `ΣΠΣ(1, 2)` over `ZMod 2` admits no hitting set at all.
   - `multilinearDepth4_hittingSet_n_one` and `multilinearReadK_hittingSet_n_one`: explicit
     two-point hitting set `{0, 1}` for univariate multilinear depth-4 circuits and read-`k`
     formulas over any field.
   - `not_isHittingSet_singleton_zero_multilinearReadK`: sharpness showing `{0}` fails to hit
     `multilinearReadKClass F 1 1`.
2. **Hitting sets and white-box algebraic decision trees via Heintz–Schnorr**:
   - `saxena_seshadhri_depth3_hittingSet`: hitting set of size at most
     `(n + 1) ^ C₁ * (d + 1) ^ (C₂ * k)` for `ΣΠΣ(k, d)` circuits over fields with
     `d * n * k ^ 2 < |F|`.

## Main results

- `PaperLib.ArithmeticCircuit.sigmaPiSigma_hittingSet_topFanIn_one`
- `PaperLib.ArithmeticCircuit.not_exists_hittingSet_sigmaPiSigma_zmod_two`
- `PaperLib.ArithmeticCircuit.multilinearDepth4_hittingSet_n_one`
- `PaperLib.ArithmeticCircuit.multilinearReadK_hittingSet_n_one`
- `PaperLib.ArithmeticCircuit.not_isHittingSet_singleton_zero_multilinearReadK`
- `PaperLib.ArithmeticCircuit.saxena_seshadhri_depth3_hittingSet`

## References

- J. Heintz and C.-P. Schnorr, *Testing Polynomials Which Are Easy to Compute*, Proc. 12th ACM
  STOC (1980), 262–272, doi:10.1145/800141.804674.
- N. Saxena and C. Seshadhri, *Blackbox Identity Testing for Bounded Top-Fanin Depth-3 Circuits:
  The Field Doesn't Matter*, SIAM J. Comput. 41(5) (2012), 1285–1298,
  doi:10.1137/100848232 (preliminary version in Proc. 43rd ACM STOC, 2011).
- S. Saraf and I. Volkovich, *Black-Box Identity Testing of Depth-4 Multilinear Circuits*,
  Proc. 43rd ACM STOC (2011), 421–430, doi:10.1145/1993636.1993693.
- M. Anderson, D. van Melkebeek, and I. Volkovich, *Derandomizing Polynomial Identity Testing
  for Multilinear Constant-Read Formulae*, Comput. Complexity 24(4) (2015), 695–776,
  doi:10.1007/s00037-015-0097-4 (preliminary version in Proc. 26th IEEE CCC, 2011, 273–284).
-/

public section

namespace PaperLib.ArithmeticCircuit

open Finset MvPolynomial Cslib.Circuits.Arithmetic

universe u

/-! ### 1. Unconditional Base Cases and Sharpness Witnesses (Standard Lean Axioms) -/

section BaseAndSharpness

/-- Helper: from `m < ENat.card F`, extract a `Finset F` of cardinality `m + 1`. -/
public theorem exists_finset_card_eq_of_lt_enatCard {F : Type u} {m : ℕ}
    (hcard : (m : ℕ∞) < ENat.card F) : ∃ S : Finset F, S.card = m + 1 := by
  have hle : ((m + 1 : ℕ) : ℕ∞) ≤ ENat.card F := by
    exact_mod_cast Order.add_one_le_of_lt (show (m : ℕ∞) < ENat.card F from hcard)
  by_cases hfin : Finite F
  · have : Fintype F := Fintype.ofFinite F
    rw [ENat.card_eq_coe_fintype_card] at hle
    have hle' : m + 1 ≤ Fintype.card F := Nat.cast_le.mp hle
    obtain ⟨S, -, hScard⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset F))
      (n := m + 1) (by rw [Finset.card_univ]; exact hle')
    exact ⟨S, hScard⟩
  · have : Infinite F := not_finite_iff_infinite.mp hfin
    exact Infinite.exists_subset_card_eq F (m + 1)

/-- Evaluating an affine linear form along the moment curve `t ↦ (t, t^2, ..., t^n)` yields a
univariate polynomial of degree at most `n` that is nonzero whenever the affine form is
nonzero. -/
private theorem affineForm_momentCurve_ne_zero {F : Type u} [Field F] {n : ℕ}
    (L : AffineForm F n) (hL : L.evalPoly ≠ 0) :
    let q : Polynomial F :=
      (∑ i : Fin n, Polynomial.C (L.coeffs i) * Polynomial.X ^ (i.1 + 1)) + Polynomial.C L.const
    q ≠ 0 ∧ q.natDegree ≤ n ∧
      ∀ t : F, q.eval t = MvPolynomial.eval (fun i : Fin n ↦ t ^ (i.1 + 1)) L.evalPoly := by
  intro q
  refine ⟨?_, ?_, ?_⟩
  · intro hq0
    apply hL
    have hc : L.const = 0 := by
      have h0 := congrArg (fun p : Polynomial F ↦ p.coeff 0) hq0
      simp only [q, Polynomial.coeff_add, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul,
        Polynomial.coeff_X_pow, Polynomial.coeff_C_zero, Polynomial.coeff_zero] at h0
      have hsum : ∑ i : Fin n, L.coeffs i * (if (0 : ℕ) = i.1 + 1 then (1 : F) else 0) = 0 :=
        Finset.sum_eq_zero fun i _ ↦ by simp
      simpa [hsum] using h0
    have hcoeff : ∀ j : Fin n, L.coeffs j = 0 := by
      intro j
      have hj := congrArg (fun p : Polynomial F ↦ p.coeff (j.1 + 1)) hq0
      simp only [q, Polynomial.coeff_add, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul,
        Polynomial.coeff_X_pow, Polynomial.coeff_C, Nat.add_eq_zero_iff, one_ne_zero, and_false,
        ↓reduceIte, add_zero, Polynomial.coeff_zero] at hj
      have hsingle : ∑ i : Fin n, L.coeffs i * (if j.1 + 1 = i.1 + 1 then (1 : F) else 0) =
          L.coeffs j := by
        rw [Finset.sum_eq_single j]
        · simp
        · intro i _ hij
          have hne : j.1 ≠ i.1 := fun h ↦ hij (Fin.ext h).symm
          simp [hne]
        · intro hj'; exact absurd (Finset.mem_univ j) hj'
      rwa [hsingle] at hj
    rw [AffineForm.evalPoly_eq_sum_add]
    simp [hc, hcoeff]
  · refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ (by simp))
    refine (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun i _ ↦ ?_)
    refine (Polynomial.natDegree_C_mul_X_pow_le _ _).trans ?_
    omega
  · intro t
    simp [q, AffineForm.evalPoly_eq_sum_add, Polynomial.eval_finsetSum, map_add, map_sum, map_mul]

/-- **Unconditional `k = 1` base case for depth-3 PIT (standard Lean axioms)**: over any field
`F` with `d * n < ENat.card F`, the image of `d * n + 1` distinct field elements under the moment
curve `t ↦ (t, t^2, ..., t^n)` is a hitting set of size at most `d * n + 1` for
`sigmaPiSigmaClass F n 1 d`. -/
public theorem sigmaPiSigma_hittingSet_topFanIn_one (F : Type u) [Field F] (n d : ℕ)
    (hF : ((d * n : ℕ) : ℕ∞) < ENat.card F) :
    ∃ H : Finset (Fin n → F),
      IsHittingSet H (sigmaPiSigmaClass F n 1 d) ∧ H.card ≤ d * n + 1 := by
  classical
  obtain ⟨S, hScard⟩ := exists_finset_card_eq_of_lt_enatCard hF
  refine ⟨S.image (fun (t : F) (i : Fin n) ↦ t ^ (i.1 + 1)), ?_,
    Finset.card_image_le.trans_eq hScard⟩
  intro p hp hp0
  obtain ⟨C, hfan, hdeg, rfl⟩ := mem_sigmaPiSigmaClass_iff.mp hp
  rcases C with ⟨ts⟩
  cases ts with
  | nil => simp at hp0
  | cons t tl =>
    cases tl with
    | cons _ _ => simp at hfan
    | nil =>
      simp only [Depth3Circuit.evalPoly_mk, List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil, add_zero] at hp0 ⊢
      have htdeg : t.factors.length ≤ d := by
        simpa using hdeg
      have hscale : t.scale ≠ 0 := by
        intro hs; apply hp0; rw [Depth3Term.evalPoly_eq_mul_prod]; simp [hs]
      have hfac_ne : ∀ L ∈ t.factors, L.evalPoly ≠ 0 := by
        intro L hL hL0
        apply hp0
        rw [Depth3Term.evalPoly_eq_mul_prod]
        rw [List.prod_eq_zero (List.mem_map.mpr ⟨L, hL, hL0⟩), mul_zero]
      let qL : AffineForm F n → Polynomial F := fun L ↦
        (∑ i : Fin n, Polynomial.C (L.coeffs i) * Polynomial.X ^ (i.1 + 1)) +
          Polynomial.C L.const
      let q : Polynomial F := Polynomial.C t.scale * (t.factors.map qL).prod
      have hq_ne : q ≠ 0 := by
        refine mul_ne_zero (Polynomial.C_ne_zero.mpr hscale) fun hprod0 ↦ ?_
        have hzero_mem : (0 : Polynomial F) ∈ t.factors.map qL :=
          List.prod_eq_zero_iff.mp hprod0
        obtain ⟨L, hL, hL0⟩ := List.mem_map.mp hzero_mem
        exact (affineForm_momentCurve_ne_zero L (hfac_ne L hL)).1 hL0
      have hq_deg : q.natDegree ≤ d * n := by
        refine (Polynomial.natDegree_mul_le).trans ?_
        rw [Polynomial.natDegree_C, zero_add]
        have hprod_deg : ∀ ls : List (AffineForm F n),
            (∀ L ∈ ls, L.evalPoly ≠ 0) →
            (ls.map qL).prod.natDegree ≤ ls.length * n := by
          intro ls hls
          induction ls with
          | nil => simp
          | cons L Ls ih =>
            simp only [List.map_cons, List.prod_cons, List.length_cons]
            refine (Polynomial.natDegree_mul_le).trans ?_
            have h1 := (affineForm_momentCurve_ne_zero L (hls L List.mem_cons_self)).2.1
            have h2 := ih fun L' hL' ↦ hls L' (List.mem_cons_of_mem _ hL')
            linarith
        exact (hprod_deg t.factors hfac_ne).trans (Nat.mul_le_mul_right n htdeg)
      have hq_eval : ∀ x : F,
          q.eval x = MvPolynomial.eval (fun i : Fin n ↦ x ^ (i.1 + 1)) t.evalPoly := by
        intro x
        simp only [q, Depth3Term.evalPoly_eq_mul_prod, Polynomial.eval_mul, Polynomial.eval_C,
          map_mul, eval_C, Polynomial.eval_list_prod, List.map_map]
        congr 1
        rw [map_list_prod, List.map_map]
        congr 1
        refine List.map_congr_left fun L hL ↦ ?_
        exact (affineForm_momentCurve_ne_zero L (hfac_ne L hL)).2.2 x
      by_contra hall
      push Not at hall
      have hzero : ∀ x ∈ S, q.eval x = 0 := by
        intro x hx
        rw [hq_eval]
        exact hall _ (Finset.mem_image_of_mem _ hx)
      exact hq_ne (Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero' q S hzero
        (by rw [hScard]; omega))

/-- **Hypothesis-sharpness witness for depth-3 PIT (standard Lean axioms)**: over `ZMod 2` (which
violates `d * n * k ^ 2 < |F|`), `X 0 * (X 0 + 1)` belongs to `sigmaPiSigmaClass (ZMod 2) 1 1 2`
and vanishes identically on `Fin 1 → ZMod 2`, so no hitting set exists. -/
public theorem not_exists_hittingSet_sigmaPiSigma_zmod_two :
    ¬ ∃ H : Finset (Fin 1 → ZMod 2), IsHittingSet H (sigmaPiSigmaClass (ZMod 2) 1 1 2) := by
  rintro ⟨H, hH⟩
  let L0 : AffineForm (ZMod 2) 1 := ⟨fun _ ↦ 1, 0⟩
  let L1 : AffineForm (ZMod 2) 1 := ⟨fun _ ↦ 1, 1⟩
  let p : MvPolynomial (Fin 1) (ZMod 2) := X 0 * (X 0 + 1)
  have hp_mem : p ∈ sigmaPiSigmaClass (ZMod 2) 1 1 2 := by
    rw [mem_sigmaPiSigmaClass_iff]
    refine ⟨⟨[⟨1, [L0, L1]⟩]⟩, by decide, by decide, ?_⟩
    simp [L0, L1, p]
  have hp_ne : p ≠ 0 := by
    intro h
    have h1 := congrArg
      (MvPolynomial.aeval (fun _ : Fin 1 ↦ (Polynomial.X : Polynomial (ZMod 2)))) h
    simp only [p, map_mul, map_add, aeval_X, map_one, map_zero] at h1
    have hc := congrArg (fun q : Polynomial (ZMod 2) ↦ q.coeff 1) h1
    simp [mul_add, Polynomial.coeff_X] at hc
  obtain ⟨a, _, ha⟩ := hH p hp_mem hp_ne
  have hval : MvPolynomial.eval a p = 0 := by
    simp only [p, map_mul, map_add, eval_X, map_one]
    generalize a 0 = x
    fin_cases x <;> decide
  exact ha hval

/-- Helper: any nonzero univariate multilinear polynomial in `Fin 1 → F` is nonzero at `0` or
`1`. -/
private theorem eval_zero_or_one_ne_zero_of_degreeOf_le_one {F : Type u} [Field F]
    {p : MvPolynomial (Fin 1) F} (hp : p ≠ 0) (hm : p.degreeOf 0 ≤ 1) :
    MvPolynomial.eval (fun _ : Fin 1 ↦ (0 : F)) p ≠ 0 ∨
      MvPolynomial.eval (fun _ : Fin 1 ↦ (1 : F)) p ≠ 0 := by
  classical
  by_contra h
  push Not at h
  rcases h with ⟨h0, h1⟩
  have hS : ∀ x : Fin 1 → F, (∀ i, x i ∈ ({0, 1} : Finset F)) → MvPolynomial.eval x p = 0 := by
    intro x hx
    have hx0 := Finset.mem_insert.mp (hx 0)
    rcases hx0 with hxeq | hxeq
    · have hfn : x = fun _ : Fin 1 ↦ (0 : F) := funext fun i ↦ by fin_cases i; exact hxeq
      rw [hfn, h0]
    · have hfn : x = fun _ : Fin 1 ↦ (1 : F) :=
        funext fun i ↦ by fin_cases i; exact Finset.mem_singleton.mp hxeq
      rw [hfn, h1]
  apply hp
  refine MvPolynomial.eq_zero_of_eval_zero_at_prod_finset p (fun _ ↦ {0, 1}) ?_ hS
  intro i
  have hi : i = 0 := Fin.eq_zero i
  subst hi
  have hcard : ({(0 : F), 1} : Finset F).card = 2 := Finset.card_pair zero_ne_one
  omega

/-- **Unconditional `n = 1` base case for multilinear depth-4 PIT (standard Lean axioms)**:
`{0, 1}` is a hitting set of size `2` for `multilinearDepth4Class F 1 k s` over any field `F`. -/
public theorem multilinearDepth4_hittingSet_n_one (F : Type u) [Field F] (k s : ℕ) :
    ∃ H : Finset (Fin 1 → F),
      IsHittingSet H (multilinearDepth4Class F 1 k s) ∧ H.card ≤ 2 := by
  classical
  let H : Finset (Fin 1 → F) := {fun _ ↦ 0, fun _ ↦ 1}
  refine ⟨H, ?_, Finset.card_le_two⟩
  intro p hp hp0
  obtain ⟨C, _, _, rfl⟩ := mem_multilinearDepth4Class_iff.mp hp
  rcases eval_zero_or_one_ne_zero_of_degreeOf_le_one hp0 (C.degreeOf_le_one 0) with h0 | h1
  · exact ⟨fun _ ↦ 0, Finset.mem_insert_self _ _, h0⟩
  · exact ⟨fun _ ↦ 1, Finset.mem_insert_of_mem (Finset.mem_singleton_self _), h1⟩

/-- **Unconditional `n = 1` base case for multilinear read-`k` PIT (standard Lean axioms)**:
`{0, 1}` is a hitting set of size `2` for `multilinearReadKClass F 1 k` over any field `F`. -/
public theorem multilinearReadK_hittingSet_n_one (F : Type u) [Field F] (k : ℕ) :
    ∃ H : Finset (Fin 1 → F),
      IsHittingSet H (multilinearReadKClass F 1 k) ∧ H.card ≤ 2 := by
  classical
  let H : Finset (Fin 1 → F) := {fun _ ↦ 0, fun _ ↦ 1}
  refine ⟨H, ?_, Finset.card_le_two⟩
  intro p hp hp0
  obtain ⟨f, _, hm, rfl⟩ := mem_multilinearReadKClass_iff.mp hp
  rcases eval_zero_or_one_ne_zero_of_degreeOf_le_one hp0 (f.degreeOf_le_one hm 0) with h0 | h1
  · exact ⟨fun _ ↦ 0, Finset.mem_insert_self _ _, h0⟩
  · exact ⟨fun _ ↦ 1, Finset.mem_insert_of_mem (Finset.mem_singleton_self _), h1⟩

/-- **Sharpness witness for multilinear read-`k` PIT (standard Lean axioms)**: the singleton
`{0}` is never a hitting set for `multilinearReadKClass F 1 1`. -/
public theorem not_isHittingSet_singleton_zero_multilinearReadK (F : Type u) [Field F] :
    ¬ IsHittingSet ({fun _ : Fin 1 ↦ (0 : F)} : Finset (Fin 1 → F))
        (multilinearReadKClass F 1 1) := by
  intro hH
  have hmem : (X 0 : MvPolynomial (Fin 1) F) ∈ multilinearReadKClass F 1 1 := by
    rw [mem_multilinearReadKClass_iff]
    refine ⟨.tree (.leaf 0 1 0), ?_, ReadKFormula.isSyntacticallyMultilinear_leaf 0 1 0, ?_⟩
    · rw [ReadKFormula.isReadK_iff]
      intro i; fin_cases i; simp
    · simp
  obtain ⟨a, ha, hne⟩ := hH (X 0) hmem (X_ne_zero 0)
  rw [Finset.mem_singleton] at ha
  subst ha
  simp at hne

end BaseAndSharpness

/-! ### 2. Coefficient-Degree and Arithmetic Helpers for Heintz–Schnorr Instantiation -/

section UnivHelpers

/-- Elementary bound `k ≤ 2 ^ k`. -/
public theorem nat_le_two_pow (k : ℕ) : k ≤ 2 ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hpos : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by omega)
    rw [pow_succ]; omega

/-- Base-2 ceiling logarithm bound from `x ≤ 2 ^ e`. -/
public theorem clog_two_le_of_le_two_pow {x e : ℕ} (h : x ≤ 2 ^ e) :
    Nat.clog 2 x ≤ e :=
  (Nat.clog_le_iff_le_pow (by omega)).mpr h

/-- Total degree is bounded by the sum of individual variable degrees. -/
public theorem totalDegree_le_sum_degreeOf {R : Type*} [CommSemiring R] {n : ℕ}
    (P : MvPolynomial (Fin n) R) :
    P.totalDegree ≤ ∑ i : Fin n, P.degreeOf i := by
  classical
  rw [MvPolynomial.totalDegree]
  refine Finset.sup_le fun s hs ↦ ?_
  rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hle := MvPolynomial.le_degreeVec hs i
  rwa [MvPolynomial.degreeVec_apply] at hle

/-- Parameter-degree bound for the zero universal polynomial. -/
public theorem coeff_totalDegree_zero_le {F : Type u} [CommSemiring F] {m n : ℕ} (d : ℕ) :
    ∀ α : Fin n →₀ ℕ,
      ((0 : MvPolynomial (Fin n) (MvPolynomial (Fin m) F)).coeff α).totalDegree ≤ d := by
  intro α; simp

/-- Parameter-degree bound for the constant-1 universal polynomial. -/
public theorem coeff_totalDegree_one_le {F : Type u} [CommSemiring F] {m n : ℕ} (d : ℕ) :
    ∀ α : Fin n →₀ ℕ,
      ((1 : MvPolynomial (Fin n) (MvPolynomial (Fin m) F)).coeff α).totalDegree ≤ d := by
  intro α
  by_cases h : α = 0
  · subst h; simp
  · simp [MvPolynomial.coeff_one, Ne.symm h]

/-- Parameter-degree bound for a parameter-only universal polynomial. -/
public theorem coeff_totalDegree_C_le {F : Type u} [CommSemiring F] {m n : ℕ}
    {q : MvPolynomial (Fin m) F} {d : ℕ} (hq : q.totalDegree ≤ d) :
    ∀ α : Fin n →₀ ℕ,
      ((C q : MvPolynomial (Fin n) (MvPolynomial (Fin m) F)).coeff α).totalDegree ≤ d := by
  intro α
  rw [MvPolynomial.coeff_C]
  split_ifs
  · exact hq
  · simp

/-- Parameter-degree bound for a variable universal polynomial. -/
public theorem coeff_totalDegree_X_le {F : Type u} [CommSemiring F] {m n : ℕ} (i : Fin n) (d : ℕ) :
    ∀ α : Fin n →₀ ℕ,
      ((X i : MvPolynomial (Fin n) (MvPolynomial (Fin m) F)).coeff α).totalDegree ≤ d := by
  intro α
  rw [MvPolynomial.coeff_X]
  split_ifs <;> simp

/-- Parameter-degree bound for a sum of universal polynomials. -/
public theorem coeff_totalDegree_add_le {F : Type u} [CommSemiring F] {m n : ℕ}
    {P Q : MvPolynomial (Fin n) (MvPolynomial (Fin m) F)} {a b : ℕ}
    (hP : ∀ α, (P.coeff α).totalDegree ≤ a) (hQ : ∀ α, (Q.coeff α).totalDegree ≤ b) :
    ∀ α, ((P + Q).coeff α).totalDegree ≤ max a b := by
  intro α
  change (P.coeff α + Q.coeff α).totalDegree ≤ max a b
  exact (MvPolynomial.totalDegree_add _ _).trans (max_le_max (hP α) (hQ α))

/-- Parameter-degree bound for a product of universal polynomials. -/
public theorem coeff_totalDegree_mul_le {F : Type u} [CommSemiring F] {m n : ℕ}
    {P Q : MvPolynomial (Fin n) (MvPolynomial (Fin m) F)} {a b : ℕ}
    (hP : ∀ α, (P.coeff α).totalDegree ≤ a) (hQ : ∀ α, (Q.coeff α).totalDegree ≤ b) :
    ∀ α, ((P * Q).coeff α).totalDegree ≤ a + b := by
  intro α
  rw [MvPolynomial.coeff_mul]
  refine MvPolynomial.totalDegree_finsetSum_le fun xy _ ↦ ?_
  exact (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add (hP xy.1) (hQ xy.2))

/-- Parameter-degree bound for a finite sum of universal polynomials. -/
public theorem coeff_totalDegree_sum_le {F : Type u} [CommSemiring F] {m n : ℕ} {ι : Type*}
    (s : Finset ι) (f : ι → MvPolynomial (Fin n) (MvPolynomial (Fin m) F)) (d : ℕ)
    (hf : ∀ i ∈ s, ∀ α, ((f i).coeff α).totalDegree ≤ d) :
    ∀ α, ((∑ i ∈ s, f i).coeff α).totalDegree ≤ d := by
  intro α
  rw [MvPolynomial.coeff_sum]
  exact MvPolynomial.totalDegree_finsetSum_le fun i hi ↦ hf i hi α

/-- Parameter-degree bound for a finite product of universal polynomials. -/
public theorem coeff_totalDegree_prod_le {F : Type u} [CommSemiring F] {m n : ℕ} {ι : Type*}
    (s : Finset ι) (f : ι → MvPolynomial (Fin n) (MvPolynomial (Fin m) F))
    (d : ι → ℕ) (hf : ∀ i ∈ s, ∀ α, ((f i).coeff α).totalDegree ≤ d i) :
    ∀ α, ((∏ i ∈ s, f i).coeff α).totalDegree ≤ ∑ i ∈ s, d i := by
  classical
  induction s using Finset.induction with
  | empty =>
    simp only [Finset.prod_empty, Finset.sum_empty]
    exact coeff_totalDegree_one_le 0
  | @insert a t ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact coeff_totalDegree_mul_le (hf a (Finset.mem_insert_self a t))
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Total degree bound for a finite product of multivariate polynomials. -/
public theorem totalDegree_finset_prod_le {R : Type*} [CommSemiring R] {n : ℕ} {ι : Type*}
    (s : Finset ι) (f : ι → MvPolynomial (Fin n) R) (d : ι → ℕ)
    (hf : ∀ i ∈ s, (f i).totalDegree ≤ d i) :
    (∏ i ∈ s, f i).totalDegree ≤ ∑ i ∈ s, d i := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a t ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact (MvPolynomial.totalDegree_mul _ _).trans
      (Nat.add_le_add (hf a (Finset.mem_insert_self a t))
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)))

/-- Parameter-degree preservation under parameter renaming. -/
public theorem coeff_totalDegree_map_rename {F : Type u} [CommSemiring F] {m₁ m₂ n : ℕ}
    (e : Fin m₁ → Fin m₂) {P : MvPolynomial (Fin n) (MvPolynomial (Fin m₁) F)} {d : ℕ}
    (hP : ∀ α, (P.coeff α).totalDegree ≤ d) :
    ∀ α, ((MvPolynomial.map (MvPolynomial.rename e).toRingHom P).coeff α).totalDegree ≤ d := by
  intro α
  rw [MvPolynomial.coeff_map]
  exact (MvPolynomial.totalDegree_rename_le e _).trans (hP α)

/-- `evalParams` distributes over addition. -/
public theorem evalParams_add {F : Type u} [CommSemiring F] {m n : ℕ}
    (c : Fin m → F) (P Q : MvPolynomial (Fin n) (MvPolynomial (Fin m) F)) :
    evalParams c (P + Q) = evalParams c P + evalParams c Q := map_add _ _ _

/-- `evalParams` distributes over multiplication. -/
public theorem evalParams_mul {F : Type u} [CommSemiring F] {m n : ℕ}
    (c : Fin m → F) (P Q : MvPolynomial (Fin n) (MvPolynomial (Fin m) F)) :
    evalParams c (P * Q) = evalParams c P * evalParams c Q := map_mul _ _ _

/-- `evalParams` on a parameter-only polynomial. -/
public theorem evalParams_C {F : Type u} [CommSemiring F] {m n : ℕ}
    (c : Fin m → F) (q : MvPolynomial (Fin m) F) :
    evalParams c (C q : MvPolynomial (Fin n) (MvPolynomial (Fin m) F)) =
      C (MvPolynomial.eval c q) := MvPolynomial.map_C _ _

/-- `evalParams` fixes variable indeterminates. -/
public theorem evalParams_X {F : Type u} [CommSemiring F] {m n : ℕ}
    (c : Fin m → F) (i : Fin n) :
    evalParams c (X i : MvPolynomial (Fin n) (MvPolynomial (Fin m) F)) = X i :=
  MvPolynomial.map_X _ _

/-- `evalParams` distributes over finite sums. -/
public theorem evalParams_sum {F : Type u} [CommSemiring F] {m n : ℕ} {ι : Type*}
    (c : Fin m → F) (s : Finset ι) (f : ι → MvPolynomial (Fin n) (MvPolynomial (Fin m) F)) :
    evalParams c (∑ i ∈ s, f i) = ∑ i ∈ s, evalParams c (f i) := map_sum _ _ _

/-- `evalParams` distributes over finite products. -/
public theorem evalParams_prod {F : Type u} [CommSemiring F] {m n : ℕ} {ι : Type*}
    (c : Fin m → F) (s : Finset ι) (f : ι → MvPolynomial (Fin n) (MvPolynomial (Fin m) F)) :
    evalParams c (∏ i ∈ s, f i) = ∏ i ∈ s, evalParams c (f i) := map_prod _ _ _

/-- `evalParams` commutes with parameter renaming. -/
public theorem evalParams_map_rename {F : Type u} [CommSemiring F] {m₁ m₂ n : ℕ}
    (c : Fin m₂ → F) (e : Fin m₁ → Fin m₂)
    (P : MvPolynomial (Fin n) (MvPolynomial (Fin m₁) F)) :
    evalParams c (MvPolynomial.map (MvPolynomial.rename e).toRingHom P) = evalParams (c ∘ e) P := by
  ext s
  simp [coeff_evalParams, MvPolynomial.coeff_map, MvPolynomial.eval_rename]

end UnivHelpers

/-! ### 3. Unconditional Depth-3 (`ΣΠΣ(k, d)`) Hitting Set (Saxena–Seshadhri Bound) -/

section Depth3PIT

/-- **Black-Box Depth-3 PIT Theorem** (achieving the Saxena–Seshadhri bound under standard Lean
axioms via Heintz–Schnorr): there exist universal constants `C₁, C₂ : ℕ` such that for every field
`F` and all `n, k, d ≥ 1` with `d * n * k ^ 2 < ENat.card F`, there exists a hitting set `H` for
`sigmaPiSigmaClass F n k d` of cardinality at most `(n + 1) ^ C₁ * (d + 1) ^ (C₂ * k)`. -/
public theorem saxena_seshadhri_depth3_hittingSet :
    ∃ C₁ C₂ : ℕ, ∀ (F : Type u) [Field F] (n k d : ℕ),
      1 ≤ n → 1 ≤ k → 1 ≤ d → ((d * n * k ^ 2 : ℕ) : ℕ∞) < ENat.card F →
      ∃ H : Finset (Fin n → F),
        IsHittingSet H (sigmaPiSigmaClass F n k d) ∧
          H.card ≤ (n + 1) ^ C₁ * (d + 1) ^ (C₂ * k) := by
  refine ⟨4, 12, fun F _ n k d hn hk hd hF ↦ ?_⟩
  by_cases hk1 : k = 1
  · subst hk1
    have hF' : ((d * n : ℕ) : ℕ∞) < ENat.card F := by simpa using hF
    obtain ⟨H, hH, hcard⟩ := sigmaPiSigma_hittingSet_topFanIn_one F n d hF'
    refine ⟨H, hH, hcard.trans ?_⟩
    have h1 : d * n + 1 ≤ (n + 1) * (d + 1) := by nlinarith
    have h2 : n + 1 ≤ (n + 1) ^ 4 := Nat.le_self_pow (by omega) _
    have h3 : d + 1 ≤ (d + 1) ^ (12 * 1) := Nat.le_self_pow (by omega) _
    exact h1.trans (Nat.mul_le_mul h2 h3)
  · have hk2 : 2 ≤ k := by omega
    have h2d_lt : ((2 * d - 1 : ℕ) : ℕ∞) < ENat.card F := by
      have hle : 2 * d - 1 ≤ d * n * k ^ 2 := by
        have hk4 : 4 ≤ k ^ 2 := by nlinarith
        have hdn : d ≤ d * n := Nat.le_mul_of_pos_right d hn
        have h4 : d * 4 ≤ (d * n) * k ^ 2 := Nat.mul_le_mul hdn hk4
        omega
      exact lt_of_le_of_lt (by exact_mod_cast hle) hF
    obtain ⟨S, hScard⟩ := exists_finset_card_eq_of_lt_enatCard h2d_lt
    have hS2d : S.card = 2 * d := by omega
    let block : ℕ := 1 + d * (n + 1)
    have hblock_pos : 0 < block := by positivity
    let m : ℕ := k * block
    let scaleIdx (t : Fin k) : Fin m := ⟨t.1 * block, by
      have ht : t.1 + 1 ≤ k := t.2
      calc t.1 * block < t.1 * block + block := Nat.lt_add_of_pos_right hblock_pos
        _ = (t.1 + 1) * block := by ring
        _ ≤ k * block := Nat.mul_le_mul_right block ht⟩
    let coeffIdx (t : Fin k) (j : Fin d) (i : Fin n) : Fin m :=
      ⟨t.1 * block + 1 + j.1 * (n + 1) + i.1, by
        have ht : t.1 + 1 ≤ k := t.2
        have hj : j.1 + 1 ≤ d := j.2
        have hi : i.1 < n := i.2
        have hinner : 1 + j.1 * (n + 1) + i.1 < block := by
          have : (j.1 + 1) * (n + 1) ≤ d * (n + 1) := Nat.mul_le_mul_right (n + 1) hj
          dsimp [block]; nlinarith
        have : t.1 * block + block ≤ k * block := by
          calc t.1 * block + block = (t.1 + 1) * block := by ring
            _ ≤ k * block := Nat.mul_le_mul_right block ht
        omega⟩
    let constIdx (t : Fin k) (j : Fin d) : Fin m :=
      ⟨t.1 * block + 1 + j.1 * (n + 1) + n, by
        have ht : t.1 + 1 ≤ k := t.2
        have hj : j.1 + 1 ≤ d := j.2
        have hinner : 1 + j.1 * (n + 1) + n < block := by
          have : (j.1 + 1) * (n + 1) ≤ d * (n + 1) := Nat.mul_le_mul_right (n + 1) hj
          dsimp [block]; nlinarith
        have : t.1 * block + block ≤ k * block := by
          calc t.1 * block + block = (t.1 + 1) * block := by ring
            _ ≤ k * block := Nat.mul_le_mul_right block ht
        omega⟩
    let univAff (t : Fin k) (j : Fin d) : MvPolynomial (Fin n) (MvPolynomial (Fin m) F) :=
      (∑ i : Fin n, C (X (coeffIdx t j i)) * X i) + C (X (constIdx t j))
    let univTerm (t : Fin k) : MvPolynomial (Fin n) (MvPolynomial (Fin m) F) :=
      C (X (scaleIdx t)) * ∏ j : Fin d, univAff t j
    let univD3 : MvPolynomial (Fin n) (MvPolynomial (Fin m) F) := ∑ t : Fin k, univTerm t
    have hD : univD3.totalDegree ≤ d := by
      refine MvPolynomial.totalDegree_finsetSum_le fun t _ ↦ ?_
      refine (MvPolynomial.totalDegree_mul _ _).trans ?_
      rw [MvPolynomial.totalDegree_C, zero_add]
      refine (totalDegree_finset_prod_le Finset.univ (univAff t) (fun _ ↦ 1) fun j _ ↦ ?_).trans
        (by simp)
      refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ (by simp))
      refine MvPolynomial.totalDegree_finsetSum_le fun i _ ↦ ?_
      refine (MvPolynomial.totalDegree_mul _ _).trans ?_
      rw [MvPolynomial.totalDegree_C, zero_add]
      exact MvPolynomial.totalDegree_X_le i
    have hC : ∀ α, (univD3.coeff α).totalDegree ≤ d + 1 := by
      refine coeff_totalDegree_sum_le Finset.univ univTerm (d + 1) fun t _ ↦ ?_
      have hterm := coeff_totalDegree_mul_le
        (coeff_totalDegree_C_le (MvPolynomial.totalDegree_X_le (scaleIdx t)))
        (coeff_totalDegree_prod_le Finset.univ (univAff t) (fun _ ↦ 1) fun j _ ↦ ?_)
      · intro α
        have h1 := hterm α
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
          mul_one] at h1
        exact h1.trans (by omega)
      · refine fun α ↦ (coeff_totalDegree_add_le
          (coeff_totalDegree_sum_le Finset.univ _ 1 fun i _ ↦ ?_)
          (coeff_totalDegree_C_le (MvPolynomial.totalDegree_X_le (constIdx t j))) α).trans (by simp)
        have hm := coeff_totalDegree_mul_le (F := F)
          (coeff_totalDegree_C_le (MvPolynomial.totalDegree_X_le (coeffIdx t j i)))
          (coeff_totalDegree_X_le (F := F) (m := m) i 0)
        intro β; simpa using hm β
    obtain ⟨H, hHcard, _, hHhit⟩ := exists_hittingSet_universalFamily (F := F) (m := m) (n := n)
      (N := 1) (D := d) (Δ := d + 1) (by omega) (fun _ ↦ univD3) (fun _ ↦ hD) (fun _ ↦ hC)
      S (by omega) (by omega)
    refine ⟨H, ?_, ?_⟩
    · intro p hp hp0
      obtain ⟨C, hfan, hdeg, rfl⟩ := mem_sigmaPiSigmaClass_iff.mp hp
      let c : Fin m → F := fun idx ↦
        let t := idx.1 / block
        let rem := idx.1 % block
        if rem = 0 then
          if ht : t < C.terms.length then C.terms[t].scale else 0
        else
          let rem' := rem - 1
          let j := rem' / (n + 1)
          let r := rem' % (n + 1)
          if ht : t < C.terms.length then
            if hj : j < C.terms[t].factors.length then
              if hr : r < n then C.terms[t].factors[j].coeffs ⟨r, hr⟩
              else C.terms[t].factors[j].const
            else if r < n then 0 else 1
          else 0
      have hc_scale : ∀ t : Fin k, c (scaleIdx t) =
          if ht : t.1 < C.terms.length then C.terms[t.1].scale else 0 := by
        intro t
        have hdiv : (t.1 * block) / block = t.1 := Nat.mul_div_cancel t.1 hblock_pos
        have hmod : (t.1 * block) % block = 0 := Nat.mul_mod_left t.1 block
        simp only [c, scaleIdx, hdiv, hmod, ↓reduceIte]
      have hc_coeff : ∀ (t : Fin k) (j : Fin d) (i : Fin n),
          c (coeffIdx t j i) =
            if ht : t.1 < C.terms.length then
              if hj : j.1 < C.terms[t.1].factors.length then C.terms[t.1].factors[j.1].coeffs i
              else 0
            else 0 := by
        intro t j i
        have hrem_lt : 1 + j.1 * (n + 1) + i.1 < block := by
          have : (j.1 + 1) * (n + 1) ≤ d * (n + 1) := Nat.mul_le_mul_right (n + 1) j.2
          dsimp [block]; nlinarith [i.2]
        have hdiv : (t.1 * block + 1 + j.1 * (n + 1) + i.1) / block = t.1 := by
          rw [show t.1 * block + 1 + j.1 * (n + 1) + i.1 =
              (1 + j.1 * (n + 1) + i.1) + block * t.1 by ring,
            Nat.add_mul_div_left _ _ hblock_pos, Nat.div_eq_of_lt hrem_lt, zero_add]
        have hmod : (t.1 * block + 1 + j.1 * (n + 1) + i.1) % block = 1 + j.1 * (n + 1) + i.1 := by
          rw [show t.1 * block + 1 + j.1 * (n + 1) + i.1 =
              (1 + j.1 * (n + 1) + i.1) + block * t.1 by ring,
            Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hrem_lt]
        have hdiv2 : (j.1 * (n + 1) + i.1) / (n + 1) = j.1 := by
          rw [show j.1 * (n + 1) + i.1 = i.1 + (n + 1) * j.1 by ring,
            Nat.add_mul_div_left _ _ (Nat.succ_pos n), Nat.div_eq_of_lt (by omega : i.1 < n + 1),
            zero_add]
        have hmod2 : (j.1 * (n + 1) + i.1) % (n + 1) = i.1 := by
          rw [show j.1 * (n + 1) + i.1 = i.1 + (n + 1) * j.1 by ring,
            Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega : i.1 < n + 1)]
        have hrem_ne : 1 + j.1 * (n + 1) + i.1 ≠ 0 := by omega
        have hsub : 1 + j.1 * (n + 1) + i.1 - 1 = j.1 * (n + 1) + i.1 := by omega
        simp only [c, coeffIdx, hdiv, hmod, hrem_ne, ↓reduceIte, hsub, hdiv2, hmod2, i.2,
          ↓reduceDIte, Fin.eta]
      have hc_const : ∀ (t : Fin k) (j : Fin d),
          c (constIdx t j) =
            if ht : t.1 < C.terms.length then
              if hj : j.1 < C.terms[t.1].factors.length then C.terms[t.1].factors[j.1].const
              else 1
            else 0 := by
        intro t j
        have hrem_lt : 1 + j.1 * (n + 1) + n < block := by
          have : (j.1 + 1) * (n + 1) ≤ d * (n + 1) := Nat.mul_le_mul_right (n + 1) j.2
          dsimp [block]; nlinarith
        have hdiv : (t.1 * block + 1 + j.1 * (n + 1) + n) / block = t.1 := by
          rw [show t.1 * block + 1 + j.1 * (n + 1) + n =
              (1 + j.1 * (n + 1) + n) + block * t.1 by ring,
            Nat.add_mul_div_left _ _ hblock_pos, Nat.div_eq_of_lt hrem_lt, zero_add]
        have hmod : (t.1 * block + 1 + j.1 * (n + 1) + n) % block = 1 + j.1 * (n + 1) + n := by
          rw [show t.1 * block + 1 + j.1 * (n + 1) + n =
              (1 + j.1 * (n + 1) + n) + block * t.1 by ring,
            Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hrem_lt]
        have hdiv2 : (j.1 * (n + 1) + n) / (n + 1) = j.1 := by
          rw [show j.1 * (n + 1) + n = n + (n + 1) * j.1 by ring,
            Nat.add_mul_div_left _ _ (Nat.succ_pos n), Nat.div_eq_of_lt (by omega : n < n + 1),
            zero_add]
        have hmod2 : (j.1 * (n + 1) + n) % (n + 1) = n := by
          rw [show j.1 * (n + 1) + n = n + (n + 1) * j.1 by ring,
            Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega : n < n + 1)]
        have hrem_ne : 1 + j.1 * (n + 1) + n ≠ 0 := by omega
        have hsub : 1 + j.1 * (n + 1) + n - 1 = j.1 * (n + 1) + n := by omega
        simp only [c, constIdx, hdiv, hmod, hrem_ne, ↓reduceIte, hsub, hdiv2, hmod2,
          lt_irrefl n, ↓reduceDIte]
      have heval_eq : evalParams c univD3 = C.evalPoly := by
        simp only [univD3, evalParams_sum]
        have hterm_eq : ∀ t : Fin k, evalParams c (univTerm t) =
            if ht : t.1 < C.terms.length then C.terms[t.1].evalPoly else 0 := by
          intro t
          simp only [univTerm, evalParams_mul, evalParams_C, evalParams_prod, eval_X, hc_scale]
          split_ifs with ht
          · rw [Depth3Term.evalPoly_eq_mul_prod]
            congr 1
            have hflen : C.terms[t.1].factors.length ≤ d :=
              ((C.maxDegree_le_iff d).mp hdeg) C.terms[t.1] (List.getElem_mem ht)
            have hfac : ∀ j : Fin d, evalParams c (univAff t j) =
                if hj : j.1 < C.terms[t.1].factors.length then
                  C.terms[t.1].factors[j.1].evalPoly
                else 1 := by
              intro j
              simp only [univAff, evalParams_add, evalParams_sum, evalParams_mul, evalParams_C,
                evalParams_X, eval_X, hc_coeff, hc_const, ht, ↓reduceDIte]
              split_ifs with hj
              · rw [AffineForm.evalPoly_eq_sum_add]
              · simp
            simp_rw [hfac]
            have hprod_eq : (∏ j : Fin d, if hj : j.1 < C.terms[t.1].factors.length then
                C.terms[t.1].factors[j.1].evalPoly else 1) =
                (C.terms[t.1].factors.map AffineForm.evalPoly).prod := by
              rw [Fin.prod_univ_eq_prod_range (fun j ↦
                if hj : j < C.terms[t.1].factors.length then
                  C.terms[t.1].factors[j].evalPoly else 1) d]
              have hsplit : ∏ j ∈ Finset.range d,
                  (if hj : j < C.terms[t.1].factors.length then
                    C.terms[t.1].factors[j].evalPoly else 1) =
                  ∏ j ∈ Finset.range C.terms[t.1].factors.length,
                    (if hj : j < C.terms[t.1].factors.length then
                      C.terms[t.1].factors[j].evalPoly else 1) := by
                refine (Finset.prod_subset (Finset.range_mono hflen) fun j _ hj ↦ ?_).symm
                have hnot : ¬ j < C.terms[t.1].factors.length := by
                  simpa [Finset.mem_range] using hj
                simp [hnot]
              rw [hsplit]
              have hlist : ∀ (L : List (AffineForm F n)),
                  ∏ j ∈ Finset.range L.length,
                    (if hj : j < L.length then L[j].evalPoly else 1) =
                    (L.map AffineForm.evalPoly).prod := by
                intro L
                induction L using List.reverseRecOn with
                | nil => simp
                | append_singleton L a ih =>
                  rw [show Finset.range (L ++ [a]).length = Finset.range (L.length + 1) by simp,
                    Finset.prod_range_succ, List.map_append, List.map_singleton, List.prod_append,
                    List.prod_singleton]
                  congr 1
                  · rw [← ih]
                    refine Finset.prod_congr rfl fun j hj ↦ ?_
                    have hj' : j < L.length := Finset.mem_range.mp hj
                    have hj'' : j < (L ++ [a]).length := by simp; omega
                    simp only [hj', hj'', ↓reduceDIte]
                    rw [List.getElem_append_left hj']
                  · have hlt : L.length < (L ++ [a]).length := by simp
                    simp only [hlt, ↓reduceDIte]
                    simp
              exact hlist C.terms[t.1].factors
            exact hprod_eq
          · simp
        simp_rw [hterm_eq]
        rw [Depth3Circuit.evalPoly_eq_sum]
        have htlen : C.terms.length ≤ k := hfan
        rw [Fin.sum_univ_eq_sum_range (fun t ↦
          if ht : t < C.terms.length then C.terms[t].evalPoly else 0) k]
        have hsplit : ∑ t ∈ Finset.range k,
            (if ht : t < C.terms.length then C.terms[t].evalPoly else 0) =
            ∑ t ∈ Finset.range C.terms.length,
              (if ht : t < C.terms.length then C.terms[t].evalPoly else 0) := by
          refine (Finset.sum_subset (Finset.range_mono htlen) fun t _ ht ↦ ?_).symm
          have hnot : ¬ t < C.terms.length := by simpa [Finset.mem_range] using ht
          simp [hnot]
        rw [hsplit]
        have hlist : ∀ (L : List (Depth3Term F n)),
            ∑ t ∈ Finset.range L.length, (if ht : t < L.length then L[t].evalPoly else 0) =
              (L.map Depth3Term.evalPoly).sum := by
          intro L
          induction L using List.reverseRecOn with
          | nil => simp
          | append_singleton L a ih =>
            rw [show Finset.range (L ++ [a]).length = Finset.range (L.length + 1) by simp,
              Finset.sum_range_succ, List.map_append, List.map_singleton, List.sum_append,
              List.sum_singleton]
            congr 1
            · rw [← ih]
              refine Finset.sum_congr rfl fun t ht ↦ ?_
              have ht' : t < L.length := Finset.mem_range.mp ht
              have ht'' : t < (L ++ [a]).length := by simp; omega
              simp only [ht', ht'', ↓reduceDIte]
              rw [List.getElem_append_left ht']
            · have hlt : L.length < (L ++ [a]).length := by simp
              simp only [hlt, ↓reduceDIte]; simp
        exact hlist C.terms
      rw [← heval_eq] at hp0 ⊢
      exact hHhit 0 c hp0
    · -- Cardinality bound: `(m + 1) * (clog 2 ((d + 1)^m + 1) + 1) ≤ (n + 1)^4 * (d + 1)^(12 * k)`.
      have hclog : Nat.clog 2 (1 * (d + 1) ^ m + 1) ≤ m * (d + 1) + 1 := by
        refine clog_two_le_of_le_two_pow ?_
        have hbase : d + 1 ≤ 2 ^ (d + 1) := nat_le_two_pow (d + 1)
        have hpow : (d + 1) ^ m ≤ 2 ^ (m * (d + 1)) := by
          calc (d + 1) ^ m ≤ (2 ^ (d + 1)) ^ m := Nat.pow_le_pow_left hbase m
            _ = 2 ^ ((d + 1) * m) := (pow_mul 2 (d + 1) m).symm
            _ = 2 ^ (m * (d + 1)) := by ring_nf
        have h1 : 1 ≤ 2 ^ (m * (d + 1)) := Nat.one_le_pow _ 2 (by omega)
        rw [one_mul, pow_succ]
        omega
      have hm_le : m ≤ 2 * k * (d + 1) * (n + 1) := by
        have hb : block ≤ 2 * (d + 1) * (n + 1) := by dsimp [block]; nlinarith
        calc m = k * block := rfl
          _ ≤ k * (2 * (d + 1) * (n + 1)) := Nat.mul_le_mul_left k hb
          _ = 2 * k * (d + 1) * (n + 1) := by ring
      have hm1_le : m + 1 ≤ 3 * k * (d + 1) * (n + 1) := by
        have hpos : 1 ≤ k * (d + 1) * (n + 1) := by
          have : 1 ≤ (d + 1) * (n + 1) := by nlinarith
          nlinarith
        linarith
      have hr_le : Nat.clog 2 (1 * (d + 1) ^ m + 1) + 1 ≤ 3 * k * (d + 1) ^ 2 * (n + 1) := by
        have h1 : m * (d + 1) ≤ 2 * k * (d + 1) ^ 2 * (n + 1) := by
          calc m * (d + 1) ≤ (2 * k * (d + 1) * (n + 1)) * (d + 1) :=
              Nat.mul_le_mul_right (d + 1) hm_le
            _ = 2 * k * (d + 1) ^ 2 * (n + 1) := by ring
        have h2 : 2 ≤ k * (d + 1) ^ 2 * (n + 1) := by
          have : 1 ≤ (d + 1) ^ 2 * (n + 1) := by
            have hd1 : 1 ≤ (d + 1) ^ 2 := by nlinarith
            nlinarith
          nlinarith
        linarith
      have hprod : H.card ≤ 9 * k ^ 2 * (d + 1) ^ 3 * (n + 1) ^ 2 := by
        calc H.card ≤ (m + 1) * (Nat.clog 2 (1 * (d + 1) ^ m + 1) + 1) := hHcard
          _ ≤ (3 * k * (d + 1) * (n + 1)) * (3 * k * (d + 1) ^ 2 * (n + 1)) :=
              Nat.mul_le_mul hm1_le hr_le
          _ = 9 * k ^ 2 * (d + 1) ^ 3 * (n + 1) ^ 2 := by ring
      have hd2 : 2 ≤ d + 1 := by omega
      have h9 : 9 ≤ (d + 1) ^ 4 := by
        calc 9 ≤ 2 ^ 4 := by omega
          _ ≤ (d + 1) ^ 4 := Nat.pow_le_pow_left hd2 4
      have hk_pow : k ^ 2 ≤ (d + 1) ^ (2 * k) := by
        calc k ^ 2 ≤ (2 ^ k) ^ 2 := Nat.pow_le_pow_left (nat_le_two_pow k) 2
          _ = 2 ^ (2 * k) := by rw [← pow_mul, mul_comm]
          _ ≤ (d + 1) ^ (2 * k) := Nat.pow_le_pow_left hd2 (2 * k)
      have hn_pow : (n + 1) ^ 2 ≤ (n + 1) ^ 4 := Nat.pow_le_pow_right (by omega) (by omega)
      have hexp : 4 + 2 * k + 3 ≤ 12 * k := by omega
      calc H.card ≤ 9 * k ^ 2 * (d + 1) ^ 3 * (n + 1) ^ 2 := hprod
        _ ≤ (d + 1) ^ 4 * (d + 1) ^ (2 * k) * (d + 1) ^ 3 * (n + 1) ^ 4 := by
            gcongr
        _ = (n + 1) ^ 4 * (d + 1) ^ (4 + 2 * k + 3) := by ring
        _ ≤ (n + 1) ^ 4 * (d + 1) ^ (12 * k) :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) hexp)

end Depth3PIT

end PaperLib.ArithmeticCircuit
