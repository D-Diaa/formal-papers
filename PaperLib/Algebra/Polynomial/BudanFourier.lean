module

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Polynomial.RuleOfSigns
public import Mathlib.Algebra.Polynomial.Taylor
public import Mathlib.Basic.Real.Basic
public import Mathlib.FieldTheory.IsRealClosed.Basic

import PaperLib.Algebra.Polynomial.RuleOfSigns
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Algebra.Polynomial.Eval.Infinity
import TauCeti.Algebra.Polynomial.Eval.OneSided
import TauCeti.Algebra.Polynomial.RealClosed.Sign
import TauCeti.Data.Finset.Jumps
import TauCeti.Data.List.SignVariations

/-!
# The Budan–Fourier Theorem over Real Closed Ordered Fields

This module defines the derivative sign-variation count `Polynomial.derivSignVariations` of a
univariate polynomial at a point and proves the Budan–Fourier theorem over any real closed ordered
field (`Polynomial.budanFourier_Ioc`, `Polynomial.budanFourier_Ioc_int`), together with its
open-interval specialization when the upper endpoint is not a root
(`Polynomial.budanFourier_Ioo_of_eval_ne_zero`), the eventual vanishing of derivative sign
variations at positive infinity (`Polynomial.derivSignVariations_eq_zero_eventually`), and the
parity form of Descartes' rule of signs (`Polynomial.descartes_rule_of_signs_of_isRealClosed`).

The proof of the Budan–Fourier theorem combines the algebraic one-sided derivative signs
`Polynomial.derivSignLeft` and `Polynomial.derivSignRight` with finite jump telescoping
(`Finset.sum_jumps`), tracking the local sign-variation drop across every root of `p` or of its
iterated formal derivatives by downward induction on the derivative order.

## Main declarations

* `Polynomial.derivSignVariations`, `Polynomial.derivSignVariations_def`,
  `Polynomial.derivSignVariations_zero`, `Polynomial.derivSignVariations_C`,
  `Polynomial.derivSignVariations_neg`, `Polynomial.derivSignVariations_C_mul`,
  `Polynomial.derivSignVariations_eq_of_natDegree_le`,
  `Polynomial.derivSignVariations_eq_signVariations_taylor`,
  `Polynomial.derivSignVariations_zero_eq_signVariations`,
  `Polynomial.derivSignVariations_comp_add_C`: derivative sign variations at a point and their
  identities with Taylor shifts and coefficient sign variations.
* `Polynomial.derivSignVariations_eq_zero_eventually`: for every polynomial over a strictly
  ordered field, derivative sign variations vanish for all sufficiently large points.
* `Polynomial.budanFourier_Ioc`, `Polynomial.budanFourier_Ioc_int`: the Budan–Fourier theorem on
  half-open intervals `(a, b]` over a real closed ordered field.
* `Polynomial.budanFourier_Ioo_of_eval_ne_zero`,
  `Polynomial.budanFourier_Ioo_int_of_eval_ne_zero`: the open-interval Budan–Fourier theorem when
  the upper endpoint is not a root.
* `Polynomial.descartes_rule_of_signs_of_isRealClosed`: parity form of Descartes' rule of signs over
  a real closed ordered field, deduced from the Budan–Fourier theorem.
-/

public section

namespace Polynomial

/-! ### 1. Derivative Sign Variations and Basic Identities -/

section Semiring

variable {R : Type*} [Semiring R] [LinearOrder R]

/-- The number of sign variations in the derivative sequence
`[p(x), p'(x), …, p^{(n)}(x)]` of a polynomial `p` up to order `n` at a point `x`. -/
noncomputable def derivSignVariations (p : R[X]) (n : ℕ) (x : R) : ℕ :=
  ((List.range (n + 1)).map fun k ↦ (derivative^[k] p).eval x).signVariations

/-- Definitional formula for `Polynomial.derivSignVariations`. -/
theorem derivSignVariations_def (p : R[X]) (n : ℕ) (x : R) :
    p.derivSignVariations n x =
      ((List.range (n + 1)).map fun k ↦ (derivative^[k] p).eval x).signVariations := by
  rfl

/-- The zero polynomial has zero derivative sign variations at every point and order. -/
@[simp]
theorem derivSignVariations_zero (n : ℕ) (x : R) :
    (0 : R[X]).derivSignVariations n x = 0 := by
  rw [derivSignVariations_def]
  apply List.signVariations_eq_zero_of_forall_eq_zero
  intro y hy
  rcases List.mem_map.mp hy with ⟨k, _, rfl⟩
  simp

/-- A constant polynomial has zero derivative sign variations at every point and order. -/
@[simp]
theorem derivSignVariations_C (c : R) (n : ℕ) (x : R) :
    (C c).derivSignVariations n x = 0 := by
  rw [derivSignVariations_def]
  have hlist :
      ((List.range (n + 1)).map fun k ↦ (derivative^[k] (C c)).eval x) =
        c :: List.replicate n 0 := by
    refine List.ext_getElem (by simp) fun i hi₁ hi₂ ↦ ?_
    simp only [List.getElem_map, List.getElem_range]
    cases i with
    | zero => simp
    | succ j =>
      simp [Function.iterate_succ_apply, List.getElem_cons_succ, List.getElem_replicate]
  rw [hlist, List.signVariations_cons_replicate_zero]

private lemma signVariations_append_replicate_zero {α : Type*} [Zero α] [LinearOrder α]
    (l : List α) (k : ℕ) : (l ++ List.replicate k (0 : α)).signVariations = l.signVariations := by
  have hzero : ∀ x ∈ List.replicate k (0 : α), x = 0 := fun _ hx ↦ List.eq_of_mem_replicate hx
  rw [List.signVariations_append, List.firstSign_eq_zero_iff.mpr hzero,
    List.signVariations_eq_zero_of_forall_eq_zero hzero]
  simp

/-- Increasing the order `n` beyond `p.natDegree` does not change `p.derivSignVariations n x`,
because all higher formal derivatives vanish identically. -/
theorem derivSignVariations_eq_of_natDegree_le {p : R[X]} {m n : ℕ} (hm : p.natDegree ≤ m)
    (hmn : m ≤ n) (x : R) :
    p.derivSignVariations n x = p.derivSignVariations m x := by
  rw [derivSignVariations_def, derivSignVariations_def]
  have hrange :
      ((List.range (n + 1)).map fun k ↦ (derivative^[k] p).eval x) =
        ((List.range (m + 1)).map fun k ↦ (derivative^[k] p).eval x) ++
          List.replicate (n - m) (0 : R) := by
    refine List.ext_getElem (by simp; omega) fun i hi₁ hi₂ ↦ ?_
    simp only [List.getElem_map, List.getElem_range]
    by_cases him : i < m + 1
    · rw [List.getElem_append_left (by simpa using him)]
      simp
    · rw [List.getElem_append_right (by simpa using Nat.le_of_not_lt him)]
      simp only [List.getElem_replicate]
      have hgt : p.natDegree < i := by omega
      rw [iterate_derivative_eq_zero hgt, eval_zero]
  rw [hrange, signVariations_append_replicate_zero]

end Semiring

section OrderedRing

variable {R : Type*} [Ring R] [LinearOrder R] [IsOrderedRing R]

/-- Negating a polynomial leaves its derivative sign variations unchanged. -/
@[simp]
theorem derivSignVariations_neg (p : R[X]) (n : ℕ) (x : R) :
    (-p).derivSignVariations n x = p.derivSignVariations n x := by
  rw [derivSignVariations_def, derivSignVariations_def]
  have hmap :
      ((List.range (n + 1)).map fun k ↦ (derivative^[k] (-p)).eval x) =
        (((List.range (n + 1)).map fun k ↦ (derivative^[k] p).eval x)).map (- ·) := by
    rw [List.map_map]
    refine List.map_congr_left fun k _ ↦ ?_
    simp
  rw [hmap]
  exact List.signVariations_map_of_sign_eq_neg Left.sign_neg _

end OrderedRing

section StrictOrderedRing

variable {R : Type*} [Ring R] [LinearOrder R] [IsStrictOrderedRing R]

/-- Scaling a polynomial by a nonzero constant preserves its derivative sign variations. -/
@[simp]
theorem derivSignVariations_C_mul (p : R[X]) {c : R} (hc : c ≠ 0) (n : ℕ) (x : R) :
    (C c * p).derivSignVariations n x = p.derivSignVariations n x := by
  rw [derivSignVariations_def, derivSignVariations_def]
  have hmap :
      ((List.range (n + 1)).map fun k ↦ (derivative^[k] (C c * p)).eval x) =
        (((List.range (n + 1)).map fun k ↦ (derivative^[k] p).eval x)).map (c * ·) := by
    rw [List.map_map]
    refine List.map_congr_left fun k _ ↦ ?_
    simp
  rw [hmap]
  exact List.signVariations_map_mul_left _ hc

end StrictOrderedRing

section CommStrictOrderedRing

variable {R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]

omit [LinearOrder R] [IsStrictOrderedRing R] in
private lemma iterate_derivative_comp_X_add_C (p : R[X]) (a : R) (k : ℕ) :
    derivative^[k] (p.comp (X + C a)) = (derivative^[k] p).comp (X + C a) := by
  induction k generalizing p with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, derivative_comp]
    simp [ih]

omit [IsStrictOrderedRing R] in
/-- Shifting a polynomial by `a` turns its derivative sign variations at `0` into the original
polynomial's derivative sign variations at `a`. -/
theorem derivSignVariations_comp_add_C (p : R[X]) (n : ℕ) (a : R) :
    (p.comp (X + C a)).derivSignVariations n 0 = p.derivSignVariations n a := by
  rw [derivSignVariations_def, derivSignVariations_def]
  congr 1
  refine List.map_congr_left fun k _ ↦ ?_
  rw [iterate_derivative_comp_X_add_C, eval_comp]
  simp

/-- For any order `n ≥ p.natDegree`, the derivative sign variations of `p` at `x` equal the
coefficient sign variations of the Taylor shift `Polynomial.taylor x p`. -/
theorem derivSignVariations_eq_signVariations_taylor {p : R[X]} {n : ℕ} (hn : p.natDegree ≤ n)
    (x : R) :
    p.derivSignVariations n x = (taylor x p).signVariations := by
  by_cases hp : p = 0
  · subst hp
    simp
  have ht : taylor x p ≠ 0 := by simpa using hp
  have hdeg : (taylor x p).natDegree = p.natDegree := natDegree_taylor p x
  rw [derivSignVariations_eq_of_natDegree_le le_rfl hn x, derivSignVariations_def,
    signVariations_eq_signVariations_map_coeff ht, hdeg]
  refine List.signVariations_congr ?_
  rw [List.map_map, List.map_map]
  exact List.map_congr_left fun k _ ↦ sign_eval_iterate_derivative_eq_sign_coeff_taylor p x k

/-- For any order `n ≥ p.natDegree`, `p.derivSignVariations n 0` equals `p.signVariations`. -/
theorem derivSignVariations_zero_eq_signVariations {p : R[X]} {n : ℕ} (hn : p.natDegree ≤ n) :
    p.derivSignVariations n 0 = p.signVariations := by
  rw [derivSignVariations_eq_signVariations_taylor hn 0, taylor_zero]

end CommStrictOrderedRing

/-! ### 2. Eventual Vanishing at Positive Infinity -/

section OrderedField

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

private lemma derivative_ne_zero_of_natDegree_pos {p : R[X]} (hpos : 0 < p.natDegree) :
    p.derivative ≠ 0 := by
  intro h0
  have hc : p = C (p.coeff 0) := eq_C_of_derivative_eq_zero h0
  rw [hc, natDegree_C] at hpos
  exact lt_irrefl 0 hpos

private lemma iterate_derivative_props {p : R[X]} (hp : p ≠ 0) {k : ℕ}
    (hk : k ≤ p.natDegree) :
    derivative^[k] p ≠ 0 ∧
      (derivative^[k] p).natDegree = p.natDegree - k ∧
      (derivative^[k] p).leadingCoeff =
        ((p.natDegree.descFactorial k : ℕ) : R) * p.leadingCoeff := by
  induction k generalizing p with
  | zero => simp [hp]
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    have hpos : 0 < p.natDegree := Nat.lt_of_lt_of_le (Nat.succ_pos k) hk
    have hd_ne : p.derivative ≠ 0 := derivative_ne_zero_of_natDegree_pos hpos
    have hdeg_d : p.derivative.natDegree = p.natDegree - 1 := natDegree_derivative p
    have hlc_d : p.derivative.leadingCoeff = (p.natDegree : R) * p.leadingCoeff := by
      rw [leadingCoeff, hdeg_d, coeff_derivative, Nat.sub_add_cancel hpos, leadingCoeff,
        ← Nat.cast_add_one, Nat.sub_add_cancel hpos, mul_comm]
    obtain ⟨hne, hdeg, hlc⟩ := ih hd_ne (by omega)
    refine ⟨hne, by omega, ?_⟩
    rw [hlc, hdeg_d, hlc_d]
    have hfac :
        p.natDegree.descFactorial (k + 1) =
          (p.natDegree - 1).descFactorial k * p.natDegree := by
      cases hn : p.natDegree with
      | zero => omega
      | succ d =>
        simp only [Nat.add_sub_cancel, Nat.succ_descFactorial_succ]
        ring
    rw [hfac, Nat.cast_mul]
    ring

private lemma iterate_derivative_ne_zero {p : R[X]} (hp : p ≠ 0) {k : ℕ}
    (hk : k ≤ p.natDegree) : derivative^[k] p ≠ 0 :=
  (iterate_derivative_props hp hk).1

private lemma natDegree_iterate_derivative_eq {p : R[X]} (hp : p ≠ 0) {k : ℕ}
    (hk : k ≤ p.natDegree) : (derivative^[k] p).natDegree = p.natDegree - k :=
  (iterate_derivative_props hp hk).2.1

private lemma leadingCoeff_iterate_derivative {p : R[X]} (hp : p ≠ 0) {k : ℕ}
    (hk : k ≤ p.natDegree) :
    (derivative^[k] p).leadingCoeff =
      ((p.natDegree.descFactorial k : ℕ) : R) * p.leadingCoeff :=
  (iterate_derivative_props hp hk).2.2

private lemma signVariations_replicate {α : Type*} [Zero α] [LinearOrder α] (m : ℕ) (a : α) :
    (List.replicate m a).signVariations = 0 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.replicate_succ]
    rcases eq_or_ne a 0 with rfl | ha
    · simp
    · cases m with
      | zero => simp
      | succ m =>
        rw [List.replicate_succ, List.signVariations_cons_cons_of_ne_zero _ ha ha]
        simp only [↓reduceIte, add_zero]
        rwa [← List.replicate_succ]

/-- Over a strictly ordered field, every polynomial has zero derivative sign
variations at all sufficiently large points. -/
theorem derivSignVariations_eq_zero_eventually (p : R[X]) (n : ℕ) :
    ∃ B : R, ∀ x, B < x → p.derivSignVariations n x = 0 := by
  by_cases hp : p = 0
  · subst hp
    exact ⟨0, fun x _ ↦ derivSignVariations_zero n x⟩
  let m := min n p.natDegree
  let cs : List R[X] := (List.range (m + 1)).map fun k ↦ derivative^[k] p
  obtain ⟨B, hB⟩ := List.exists_signs_atTop cs
  refine ⟨B, fun x hx ↦ ?_⟩
  have hle : m ≤ p.natDegree := Nat.min_le_right n p.natDegree
  have hsame : p.derivSignVariations n x = p.derivSignVariations m x := by
    by_cases hnp : p.natDegree ≤ n
    · have hm : m = p.natDegree := Nat.min_eq_right hnp
      rw [hm]
      exact derivSignVariations_eq_of_natDegree_le le_rfl hnp x
    · have hm : m = n := Nat.min_eq_left (Nat.le_of_not_ge hnp)
      rw [hm]
  rw [hsame, derivSignVariations_def]
  have hmap :
      (((List.range (m + 1)).map fun k ↦ (derivative^[k] p).eval x)).map SignType.sign =
        List.replicate (m + 1) (SignType.sign p.leadingCoeff) := by
    refine List.ext_getElem (by simp) fun i hi₁ hi₂ ↦ ?_
    simp only [List.getElem_map, List.getElem_range, List.getElem_replicate]
    have him : i < m + 1 := by simpa using hi₁
    have hip : i ≤ p.natDegree := by omega
    have hmem : derivative^[i] p ∈ cs := List.mem_map.mpr ⟨i, List.mem_range.mpr him, rfl⟩
    rw [hB _ hmem x hx, leadingCoeff_iterate_derivative hp hip, sign_mul]
    have hdesc_pos : (0 : R) < ((p.natDegree.descFactorial i : ℕ) : R) := by
      exact Nat.cast_pos.mpr (Nat.descFactorial_pos.mpr hip)
    rw [sign_pos hdesc_pos, one_mul]
  rw [← List.signVariations_map_sign, hmap, signVariations_replicate]

end OrderedField

/-! ### 3. Local Variation Jumps and the Budan–Fourier Theorem -/

section RealClosed

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

private noncomputable def evalTail (p : R[X]) (n : ℕ) (c : R) (k : ℕ) : List R :=
  (List.range (n + 1 - k)).map fun j ↦ (derivative^[k + j] p).eval c

private noncomputable def rightTail (p : R[X]) (n : ℕ) (c : R) (k : ℕ) : List SignType :=
  (List.range (n + 1 - k)).map fun j ↦ (derivative^[k + j] p).derivSignRight c

private noncomputable def leftTail (p : R[X]) (n : ℕ) (c : R) (k : ℕ) : List SignType :=
  (List.range (n + 1 - k)).map fun j ↦ (derivative^[k + j] p).derivSignLeft c

omit [IsStrictOrderedRing R] in
private lemma evalTail_zero (p : R[X]) (n : ℕ) (c : R) :
    (evalTail p n c 0).signVariations = p.derivSignVariations n c := by
  simp [evalTail, derivSignVariations_def]

private lemma range_tail_map_cons {α : Type*} (f : ℕ → α) {n k : ℕ} (hk : k < n) :
    (List.range (n + 1 - k)).map (fun j ↦ f (k + j)) =
      f k :: (List.range (n + 1 - (k + 1))).map (fun j ↦ f (k + 1 + j)) := by
  have hsub : n + 1 - k = (n + 1 - (k + 1)) + 1 := by omega
  rw [hsub, List.range_succ_eq_map, List.map_cons, List.map_map]
  simp only [Nat.add_zero]
  congr 1
  refine List.map_congr_left fun j _ ↦ ?_
  simp only [Function.comp_apply]
  rw [show k + (j + 1) = k + 1 + j by omega]

omit [LinearOrder R] [IsStrictOrderedRing R] in
private lemma evalTail_eq_cons (p : R[X]) {n k : ℕ} (hk : k < n) (c : R) :
    evalTail p n c k = (derivative^[k] p).eval c :: evalTail p n c (k + 1) :=
  range_tail_map_cons (fun i ↦ (derivative^[i] p).eval c) hk

omit [IsStrictOrderedRing R] in
private lemma rightTail_eq_cons (p : R[X]) {n k : ℕ} (hk : k < n) (c : R) :
    rightTail p n c k = (derivative^[k] p).derivSignRight c :: rightTail p n c (k + 1) :=
  range_tail_map_cons (fun i ↦ (derivative^[i] p).derivSignRight c) hk

omit [IsStrictOrderedRing R] in
private lemma leftTail_eq_cons (p : R[X]) {n k : ℕ} (hk : k < n) (c : R) :
    leftTail p n c k = (derivative^[k] p).derivSignLeft c :: leftTail p n c (k + 1) :=
  range_tail_map_cons (fun i ↦ (derivative^[i] p).derivSignLeft c) hk

private lemma eval_iterate_derivative_natDegree_ne_zero {p : R[X]} (hp : p ≠ 0) (c : R) :
    (derivative^[p.natDegree] p).eval c ≠ 0 := by
  have hdeg : (derivative^[p.natDegree] p).natDegree = 0 := by
    rw [natDegree_iterate_derivative_eq hp le_rfl, Nat.sub_self]
  have hne : derivative^[p.natDegree] p ≠ 0 := iterate_derivative_ne_zero hp le_rfl
  rw [eq_C_of_natDegree_eq_zero hdeg, eval_C]
  intro h0
  exact hne (by rw [eq_C_of_natDegree_eq_zero hdeg, h0, map_zero])

private lemma signType_mul_self_ne_neg_one {s : SignType} (hs : s ≠ 0) :
    s * s ≠ -1 := by
  cases s with
  | zero => exact absurd rfl hs
  | pos => decide
  | neg => decide

private lemma signType_mul_neg_self {s : SignType} (hs : s ≠ 0) :
    s * (-s) = -1 := by
  cases s with
  | zero => exact absurd rfl hs
  | pos => decide
  | neg => decide

private lemma signType_flip_ite_sum {s r : SignType} (hs : s ≠ 0) (hr : r ≠ 0) :
    (if s * (-r) = -1 then (1 : ℕ) else 0) + (if s * r = -1 then (1 : ℕ) else 0) = 1 := by
  cases s <;> cases r <;> first | exact absurd rfl hs | exact absurd rfl hr | decide

private lemma local_right_and_left_jump {p : R[X]} (hp : p ≠ 0) (c : R) :
    ∀ d ≤ p.natDegree,
      let k := p.natDegree - d
      (evalTail p p.natDegree c k).firstSign = (derivative^[k] p).derivSignRight c ∧
      (rightTail p p.natDegree c k).firstSign = (derivative^[k] p).derivSignRight c ∧
      (rightTail p p.natDegree c k).signVariations = (evalTail p p.natDegree c k).signVariations ∧
      (leftTail p p.natDegree c k).firstSign = (derivative^[k] p).derivSignLeft c ∧
      ∃ ν : ℕ, Even ν ∧
        (leftTail p p.natDegree c k).signVariations =
          (evalTail p p.natDegree c k).signVariations +
            (derivative^[k] p).rootMultiplicity c + ν := by
  intro d
  induction d with
  | zero =>
    intro _
    simp only [Nat.sub_zero]
    have hne : (derivative^[p.natDegree] p).eval c ≠ 0 :=
      eval_iterate_derivative_natDegree_ne_zero hp c
    have hrm : (derivative^[p.natDegree] p).rootMultiplicity c = 0 :=
      rootMultiplicity_eq_zero hne
    have hR : (derivative^[p.natDegree] p).derivSignRight c =
        SignType.sign ((derivative^[p.natDegree] p).eval c) :=
      derivSignRight_eq_sign_eval _ hne
    have hL : (derivative^[p.natDegree] p).derivSignLeft c =
        SignType.sign ((derivative^[p.natDegree] p).eval c) :=
      derivSignLeft_eq_sign_eval _ hne
    have h1 : p.natDegree + 1 - p.natDegree = 1 := by omega
    simp only [evalTail, rightTail, leftTail, h1, List.range_one, List.map_singleton,
      List.firstSign_singleton, List.signVariations_singleton, hR, hL, hrm, add_zero]
    exact ⟨trivial, by cases SignType.sign ((derivative^[p.natDegree] p).eval c) <;> rfl, trivial,
      by cases SignType.sign ((derivative^[p.natDegree] p).eval c) <;> rfl, ⟨0, Even.zero, rfl⟩⟩
  | succ d ih =>
    intro hd
    obtain ⟨hfe, hfr, hvr, hfl, ν', hν'_even, hvl⟩ := ih (Nat.le_of_succ_le hd)
    intro k
    have hk_lt : k < p.natDegree := by omega
    have hk1 : k + 1 = p.natDegree - d := by omega
    rw [← hk1] at hfe hfr hvr hfl hvl
    set q := derivative^[k] p
    have hq_ne : q ≠ 0 := iterate_derivative_ne_zero hp (Nat.le_of_lt hk_lt)
    have hq_deriv : derivative^[k + 1] p = q.derivative := by
      simp [q, Function.iterate_succ_apply']
    rw [hq_deriv] at hfe hfr hfl hvl
    rw [evalTail_eq_cons p hk_lt c, rightTail_eq_cons p hk_lt c, leftTail_eq_cons p hk_lt c]
    change _ ∧ _ ∧ _ ∧ _ ∧ _
    have hqR_ne : q.derivSignRight c ≠ 0 := (derivSignRight_eq_zero_iff q c).not.mpr hq_ne
    have hqL_ne : q.derivSignLeft c ≠ 0 := (derivSignLeft_eq_zero_iff q c).not.mpr hq_ne
    by_cases hqc : q.eval c = 0
    · have hroot : q.IsRoot c := hqc
      have hm_pos : 0 < q.rootMultiplicity c := (rootMultiplicity_pos hq_ne).mpr hroot
      have hm_neR : (q.rootMultiplicity c : R) ≠ 0 := Nat.cast_ne_zero.mpr hm_pos.ne'
      have hm_succ : q.derivative.rootMultiplicity c = q.rootMultiplicity c - 1 :=
        derivative_rootMultiplicity_of_root_of_mem_nonZeroDivisors hroot
          (mem_nonZeroDivisors_of_ne_zero hm_neR)
      have hR_eq : q.derivative.derivSignRight c = q.derivSignRight c :=
        derivSignRight_derivative_of_isRoot hroot
      have hL_eq : q.derivative.derivSignLeft c = -q.derivSignLeft c :=
        derivSignLeft_derivative_of_isRoot hroot
      have hsign_R : SignType.sign (q.derivSignRight c) = q.derivSignRight c := by
        cases q.derivSignRight c <;> rfl
      have hsign_L : SignType.sign (q.derivSignLeft c) = q.derivSignLeft c := by
        cases q.derivSignLeft c <;> rfl
      refine ⟨?_, ?_, ?_, ?_, ⟨ν', hν'_even, ?_⟩⟩
      · simp only [q] at hqc ⊢
        rw [hqc, List.firstSign_zero_cons, hfe, hR_eq]
      · rw [List.firstSign_cons_of_ne_zero _ hqR_ne, hsign_R]
      · simp only [q] at hqc ⊢
        rw [hqc, List.signVariations_zero_cons, List.signVariations_cons, hsign_R, hfr, hR_eq,
          ite_eq_right (signType_mul_self_ne_neg_one hqR_ne), zero_add, hvr]
      · rw [List.firstSign_cons_of_ne_zero _ hqL_ne, hsign_L]
      · simp only [q] at hqc ⊢
        rw [hqc, List.signVariations_zero_cons, List.signVariations_cons, hsign_L, hfl, hL_eq,
          ite_eq_left (signType_mul_neg_self hqL_ne), hvl, hm_succ]
        change 1 + ((evalTail p p.natDegree c (k + 1)).signVariations +
            (q.rootMultiplicity c - 1) + ν') =
          (evalTail p p.natDegree c (k + 1)).signVariations + q.rootMultiplicity c + ν'
        omega
    · have hrm : q.rootMultiplicity c = 0 := rootMultiplicity_eq_zero hqc
      have hR_eq : q.derivSignRight c = SignType.sign (q.eval c) :=
        derivSignRight_eq_sign_eval q hqc
      have hL_eq : q.derivSignLeft c = SignType.sign (q.eval c) :=
        derivSignLeft_eq_sign_eval q hqc
      have hsign_R : SignType.sign (q.derivSignRight c) = q.derivSignRight c := by
        cases q.derivSignRight c <;> rfl
      have hsign_L : SignType.sign (q.derivSignLeft c) = q.derivSignLeft c := by
        cases q.derivSignLeft c <;> rfl
      have hqd_ne : q.derivative ≠ 0 := by
        rw [← hq_deriv]
        exact iterate_derivative_ne_zero hp (by omega)
      have hqdR_ne : q.derivative.derivSignRight c ≠ 0 :=
        (derivSignRight_eq_zero_iff _ c).not.mpr hqd_ne
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · rw [List.firstSign_cons_of_ne_zero _ hqc, ← hR_eq]
      · rw [List.firstSign_cons_of_ne_zero _ hqR_ne, hsign_R]
      · rw [List.signVariations_cons, List.signVariations_cons, hsign_R, hR_eq, hfr, hfe, hvr]
      · rw [List.firstSign_cons_of_ne_zero _ hqL_ne, hsign_L]
      · rw [List.signVariations_cons, List.signVariations_cons, hsign_L, hL_eq, hfl, hfe, hrm,
          add_zero, hvl]
        set s := SignType.sign (q.eval c)
        set r := q.derivative.derivSignRight c
        set m' := q.derivative.rootMultiplicity c
        have hs_ne : s ≠ 0 := sign_ne_zero.mpr hqc
        rcases Nat.even_or_odd m' with hm_even | hm_odd
        · have hLR : q.derivative.derivSignLeft c = r :=
            derivSignLeft_eq_derivSignRight_of_even _ c hm_even
          refine ⟨m' + ν', hm_even.add hν'_even, ?_⟩
          rw [hLR]
          omega
        · have hLR : q.derivative.derivSignLeft c = -r :=
            derivSignLeft_eq_neg_derivSignRight_of_odd _ c hm_odd
          rw [hLR]
          have hsum := signType_flip_ite_sum hs_ne hqdR_ne
          obtain ⟨t, ht⟩ := hm_odd
          by_cases hcond : s * (-r) = -1
          · have hcond' : ¬ (s * r = -1) := by
              intro h
              rw [ite_eq_left hcond, ite_eq_left h] at hsum
              omega
            have hm1 : Even (m' + 1) := ⟨t + 1, by omega⟩
            refine ⟨(m' + 1) + ν', hm1.add hν'_even, ?_⟩
            rw [ite_eq_left hcond, ite_eq_right hcond']
            omega
          · have hcond' : s * r = -1 := by
              by_contra h
              rw [ite_eq_right hcond, ite_eq_right h] at hsum
              omega
            have hm1 : Even (m' - 1) := ⟨t, by omega⟩
            refine ⟨(m' - 1) + ν', hm1.add hν'_even, ?_⟩
            rw [ite_eq_right hcond, ite_eq_left hcond']
            omega

private lemma rightTail_zero_eq_derivSignVariations {p : R[X]} (hp : p ≠ 0) (c : R) :
    (rightTail p p.natDegree c 0).signVariations = p.derivSignVariations p.natDegree c := by
  have h := local_right_and_left_jump hp c p.natDegree le_rfl
  simp only [Nat.sub_self] at h
  rw [h.2.2.1, evalTail_zero]

private lemma leftTail_zero_eq_add_rootMultiplicity {p : R[X]} (hp : p ≠ 0) (c : R) :
    ∃ ν : ℕ, Even ν ∧
      (leftTail p p.natDegree c 0).signVariations =
        p.derivSignVariations p.natDegree c + p.rootMultiplicity c + ν := by
  have h := local_right_and_left_jump hp c p.natDegree le_rfl
  simp only [Nat.sub_self, Function.iterate_zero_apply] at h
  rcases h.2.2.2.2 with ⟨ν, hν, heq⟩
  exact ⟨ν, hν, by rw [heq, evalTail_zero]⟩

variable [IsRealClosed R]

private lemma sum_even_nat {ι : Type*} (s : Finset ι) (f : ι → ℕ)
    (hf : ∀ x ∈ s, Even (f x)) : Even (∑ x ∈ s, f x) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact Even.zero
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun x hx ↦ hf x (Finset.mem_insert_of_mem hx))

private lemma budanFourier_Ioc_natDegree {p : R[X]} (hp : p ≠ 0) {a b : R} (hab : a < b) :
    ∃ ν : ℕ, Even ν ∧
      p.roots.countP (fun r ↦ a < r ∧ r ≤ b) + ν + p.derivSignVariations p.natDegree b =
        p.derivSignVariations p.natDegree a := by
  classical
  set n := p.natDegree with hn_def
  set S : Finset R := (Finset.range (n + 1)).biUnion fun k ↦ (derivative^[k] p).roots.toFinset
  have hnotS : ∀ x, x ∉ S → ∀ k ≤ n, (derivative^[k] p).eval x ≠ 0 := by
    intro x hx k hk h0
    apply hx
    refine Finset.mem_biUnion.mpr ⟨k, Finset.mem_range.mpr (Nat.lt_succ_of_le hk), ?_⟩
    exact Multiset.mem_toFinset.mpr ((mem_roots (iterate_derivative_ne_zero hp hk)).mpr h0)
  have hroots_sub : p.roots.toFinset ⊆ S := by
    intro x hx
    exact Finset.mem_biUnion.mpr ⟨0, Finset.mem_range.mpr (Nat.succ_pos n), by simpa using hx⟩
  -- Pick `a'` just to the right of `a`, and `b'` just to the left of `b`, avoiding `S`.
  obtain ⟨a', haa', ha'b, ha'gap⟩ := Finset.exists_right_gap S hab
  obtain ⟨b', ha'b', hb'b, hb'gap⟩ := Finset.exists_left_gap S ha'b
  have ha'_notS : a' ∉ S := fun h ↦ (ha'gap a' h haa').false
  have hb'_notS : b' ∉ S := fun h ↦ (hb'gap b' h hb'b).false
  -- Right-continuity at `a`: `V(a') = V(a)`.
  have hVa' : p.derivSignVariations n a' = p.derivSignVariations n a := by
    rw [hn_def, ← rightTail_zero_eq_derivSignVariations hp a, ← hn_def, derivSignVariations_def,
      rightTail, ← List.signVariations_map_sign ((List.range (n + 1)).map _)]
    refine congrArg List.signVariations ?_
    simp only [Nat.sub_zero, Nat.zero_add, List.map_map]
    refine List.map_congr_left fun k hk ↦ ?_
    have hkn : k ≤ n := Nat.le_of_lt_succ (List.mem_range.mp hk)
    exact Polynomial.sign_eval_eq_derivSignRight (derivative^[k] p) haa' fun x hx ↦
      hnotS x (fun hxS ↦ (ha'gap x hxS hx.1).not_ge hx.2) k hkn
  -- Left-hand limit at `b`: `V(b') = V_L(b)`.
  have hVb' : p.derivSignVariations n b' = (leftTail p n b 0).signVariations := by
    rw [derivSignVariations_def, leftTail,
      ← List.signVariations_map_sign ((List.range (n + 1)).map _)]
    refine congrArg List.signVariations ?_
    simp only [Nat.sub_zero, Nat.zero_add, List.map_map]
    refine List.map_congr_left fun k hk ↦ ?_
    have hkn : k ≤ n := Nat.le_of_lt_succ (List.mem_range.mp hk)
    exact Polynomial.sign_eval_eq_derivSignLeft (derivative^[k] p) hb'b fun x hx ↦
      hnotS x (fun hxS ↦ (hb'gap x hxS hx.2).not_ge hx.1) k hkn
  -- Telescoping sum of jumps between `a'` and `b'`.
  let V : R → ℤ := fun x ↦ (p.derivSignVariations n x : ℤ)
  let w : R → ℤ := fun r ↦
    ((leftTail p n r 0).signVariations : ℤ) - ((rightTail p n r 0).signVariations : ℤ)
  have htele : V a' - V b' = ∑ x ∈ S.filter (fun x ↦ a' < x ∧ x < b'), w x := by
    refine Finset.sum_jumps S V w ?_ ?_ ha'b' ha'_notS hb'_notS
    · intro u v _ _ huv hno
      change (p.derivSignVariations n u : ℤ) = (p.derivSignVariations n v : ℤ)
      congr 1
      rw [derivSignVariations_def, derivSignVariations_def]
      refine List.signVariations_congr ?_
      rw [List.map_map, List.map_map]
      refine List.map_congr_left fun k hk ↦ ?_
      have hkn : k ≤ n := Nat.le_of_lt_succ (List.mem_range.mp hk)
      exact Polynomial.sign_eval_const (derivative^[k] p) huv.le fun x hx ↦
        hnotS x (fun hxS ↦ hno x hxS hx) k hkn
    · intro u r v _ _ hur hrv _ hsingle
      change (p.derivSignVariations n u : ℤ) - (p.derivSignVariations n v : ℤ) =
        ((leftTail p n r 0).signVariations : ℤ) - ((rightTail p n r 0).signVariations : ℤ)
      have hVu : p.derivSignVariations n u = (leftTail p n r 0).signVariations := by
        rw [derivSignVariations_def, leftTail,
          ← List.signVariations_map_sign ((List.range (n + 1)).map _)]
        refine congrArg List.signVariations ?_
        simp only [Nat.sub_zero, Nat.zero_add, List.map_map]
        refine List.map_congr_left fun k hk ↦ ?_
        have hkn : k ≤ n := Nat.le_of_lt_succ (List.mem_range.mp hk)
        exact (Polynomial.signs_at_isolated_point (derivative^[k] p) hur hrv fun x hx hxr ↦
          hnotS x (fun hxS ↦ hxr (hsingle x hxS hx)) k hkn).1
      have hVv : p.derivSignVariations n v = (rightTail p n r 0).signVariations := by
        rw [derivSignVariations_def, rightTail,
          ← List.signVariations_map_sign ((List.range (n + 1)).map _)]
        refine congrArg List.signVariations ?_
        simp only [Nat.sub_zero, Nat.zero_add, List.map_map]
        refine List.map_congr_left fun k hk ↦ ?_
        have hkn : k ≤ n := Nat.le_of_lt_succ (List.mem_range.mp hk)
        exact (Polynomial.signs_at_isolated_point (derivative^[k] p) hur hrv fun x hx hxr ↦
          hnotS x (fun hxS ↦ hxr (hsingle x hxS hx)) k hkn).2
      rw [hVu, hVv]
  -- Align the interior event set `(a', b') ∩ S` with `(a, b) ∩ S`.
  have hfilter_eq :
      S.filter (fun x ↦ a' < x ∧ x < b') = S.filter (fun x ↦ a < x ∧ x < b) := by
    ext x
    simp only [Finset.mem_filter]
    exact ⟨fun ⟨hxS, h1, h2⟩ ↦ ⟨hxS, haa'.trans h1, h2.trans hb'b⟩,
      fun ⟨hxS, h1, h2⟩ ↦ ⟨hxS, ha'gap x hxS h1, hb'gap x hxS h2⟩⟩
  rw [hfilter_eq] at htele
  -- Combine interior jumps with the jump at `b`.
  set T : Finset R := insert b (S.filter (fun x ↦ a < x ∧ x < b))
  have hb_not_mem : b ∉ S.filter (fun x ↦ a < x ∧ x < b) := by
    simp
  have htotal : V a - V b = ∑ x ∈ T, w x := by
    have hwb : V b' - V b = w b := by
      change (p.derivSignVariations n b' : ℤ) - (p.derivSignVariations n b : ℤ) =
        ((leftTail p n b 0).signVariations : ℤ) - ((rightTail p n b 0).signVariations : ℤ)
      rw [hVb', hn_def, rightTail_zero_eq_derivSignVariations hp b]
    rw [Finset.sum_insert hb_not_mem, ← htele, ← hwb]
    simp only [V, hVa']
    ring
  -- Express every local jump `w x` as `p.rootMultiplicity x + ν x` with `Even (ν x)`.
  choose ν hν_even hν_eq using fun x : R ↦ leftTail_zero_eq_add_rootMultiplicity hp x
  have hw_eq : ∀ x : R, w x = (p.rootMultiplicity x : ℤ) + (ν x : ℤ) := by
    intro x
    simp only [w, hn_def, rightTail_zero_eq_derivSignVariations hp x, hν_eq x, Nat.cast_add]
    ring
  have hsum_w :
      ∑ x ∈ T, w x = (∑ x ∈ T, p.rootMultiplicity x : ℕ) + (∑ x ∈ T, ν x : ℕ) := by
    rw [Nat.cast_sum, Nat.cast_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun x _ ↦ hw_eq x
  -- Identify `∑ x ∈ T, p.rootMultiplicity x` with `p.roots.countP (fun r ↦ a < r ∧ r ≤ b)`.
  have hcount :
      ∑ x ∈ T, p.rootMultiplicity x = p.roots.countP (fun r ↦ a < r ∧ r ≤ b) := by
    rw [Multiset.countP_eq_card_filter, ← Multiset.toFinset_sum_count_eq]
    have hsub : (p.roots.filter (fun r ↦ a < r ∧ r ≤ b)).toFinset ⊆ T := by
      intro x hx
      rw [Multiset.mem_toFinset, Multiset.mem_filter] at hx
      rcases hx.2.2.lt_or_eq with hlt | heq
      · exact Finset.mem_insert_of_mem
          (Finset.mem_filter.mpr ⟨hroots_sub (Multiset.mem_toFinset.mpr hx.1), hx.2.1, hlt⟩)
      · rw [heq]
        exact Finset.mem_insert_self b _
    rw [← Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl fun x hx ↦ ?_
      rw [Multiset.mem_toFinset, Multiset.mem_filter] at hx
      rw [Multiset.count_filter, ite_eq_left hx.2, count_roots]
    · intro x hxT hxnot
      rw [Multiset.mem_toFinset, Multiset.mem_filter, not_and] at hxnot
      rcases Finset.mem_insert.mp hxT with heq | hxS
      · subst heq
        by_cases hmem : x ∈ p.roots
        · exact absurd ⟨hab, le_rfl⟩ (hxnot hmem)
        · rw [← count_roots, Multiset.count_eq_zero.mpr hmem]
      · rcases Finset.mem_filter.mp hxS with ⟨_, hax, hxb⟩
        by_cases hmem : x ∈ p.roots
        · exact absurd ⟨hax, hxb.le⟩ (hxnot hmem)
        · rw [← count_roots, Multiset.count_eq_zero.mpr hmem]
  refine ⟨∑ x ∈ T, ν x, sum_even_nat T ν (fun x _ ↦ hν_even x), ?_⟩
  have hZ :
      (p.derivSignVariations n a : ℤ) - (p.derivSignVariations n b : ℤ) =
        (p.roots.countP (fun r ↦ a < r ∧ r ≤ b) : ℤ) + (∑ x ∈ T, ν x : ℕ) := by
    rw [← hcount]
    simpa [V] using htotal.trans hsum_w
  omega

/-- **Budan–Fourier Theorem (half-open interval `(a, b]`, additive `ℕ` form)**: for every
polynomial `p` over a real closed ordered field, every `n ≥ p.natDegree`, and all `a < b`, the
drop `p.derivSignVariations n a - p.derivSignVariations n b` exceeds the number of roots of `p` in
`(a, b]` (counted with multiplicity) by a nonnegative even integer. -/
theorem budanFourier_Ioc (p : R[X]) {n : ℕ} (hn : p.natDegree ≤ n) {a b : R} (hab : a < b) :
    ∃ ν : ℕ, Even ν ∧
      p.roots.countP (fun r ↦ a < r ∧ r ≤ b) + ν + p.derivSignVariations n b =
        p.derivSignVariations n a := by
  by_cases hp : p = 0
  · subst hp
    exact ⟨0, Even.zero, by simp⟩
  rw [derivSignVariations_eq_of_natDegree_le le_rfl hn a,
    derivSignVariations_eq_of_natDegree_le le_rfl hn b]
  exact budanFourier_Ioc_natDegree hp hab

/-- **Budan–Fourier Theorem (half-open interval `(a, b]`, `ℤ` subtraction form)**: for every
polynomial `p` over a real closed ordered field, every `n ≥ p.natDegree`, and all `a < b`, there
exists a nonnegative even integer `ν` such that
`Z_p(a, b] = V_p^{(n)}(a) - V_p^{(n)}(b) - ν`. -/
theorem budanFourier_Ioc_int (p : R[X]) {n : ℕ} (hn : p.natDegree ≤ n) {a b : R} (hab : a < b) :
    ∃ ν : ℕ, Even ν ∧
      (p.roots.countP (fun r ↦ a < r ∧ r ≤ b) : ℤ) =
        (p.derivSignVariations n a : ℤ) - (p.derivSignVariations n b : ℤ) - (ν : ℤ) := by
  obtain ⟨ν, hν, hEq⟩ := budanFourier_Ioc p hn hab
  exact ⟨ν, hν, by omega⟩

/-- **Budan–Fourier Theorem (open interval `(a, b)` with `p.eval b ≠ 0`, `ℕ` form)**: when the
upper endpoint `b` is not a root of `p`, the half-open interval `(a, b]` has the same root count as
the open interval `(a, b)`. -/
theorem budanFourier_Ioo_of_eval_ne_zero (p : R[X]) {n : ℕ} (hn : p.natDegree ≤ n) {a b : R}
    (hab : a < b) (hb : p.eval b ≠ 0) :
    ∃ ν : ℕ, Even ν ∧
      p.roots.countP (fun r ↦ a < r ∧ r < b) + ν + p.derivSignVariations n b =
        p.derivSignVariations n a := by
  obtain ⟨ν, hν, hEq⟩ := budanFourier_Ioc p hn hab
  refine ⟨ν, hν, ?_⟩
  have hcount :
      p.roots.countP (fun r ↦ a < r ∧ r < b) = p.roots.countP (fun r ↦ a < r ∧ r ≤ b) := by
    refine Multiset.countP_congr rfl fun r hr ↦ ?_
    have hne : r ≠ b := fun hrb ↦ hb (hrb ▸ isRoot_of_mem_roots hr)
    exact propext ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, h2.le⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, h2.lt_of_ne hne⟩⟩
  rwa [hcount]

/-- **Budan–Fourier Theorem (open interval `(a, b)` with `p.eval b ≠ 0`, `ℤ` form)**: when
`p.eval b ≠ 0`, there exists a nonnegative even integer `ν` such that
`Z_p(a, b) = V_p^{(n)}(a) - V_p^{(n)}(b) - ν`. -/
theorem budanFourier_Ioo_int_of_eval_ne_zero (p : R[X]) {n : ℕ} (hn : p.natDegree ≤ n) {a b : R}
    (hab : a < b) (hb : p.eval b ≠ 0) :
    ∃ ν : ℕ, Even ν ∧
      (p.roots.countP (fun r ↦ a < r ∧ r < b) : ℤ) =
        (p.derivSignVariations n a : ℤ) - (p.derivSignVariations n b : ℤ) - (ν : ℤ) := by
  obtain ⟨ν, hν, hEq⟩ := budanFourier_Ioo_of_eval_ne_zero p hn hab hb
  exact ⟨ν, hν, by omega⟩

/-- **Descartes' rule of signs (parity form) over a real closed ordered field**: deduced from the
Budan–Fourier theorem by taking `a = 0` and `b` sufficiently large so that all positive roots lie
in `(0, b]` and all derivative sign variations at `b` vanish. -/
theorem descartes_rule_of_signs_of_isRealClosed (p : R[X]) :
    ∃ ν : ℕ, Even ν ∧ p.roots.countP (0 < ·) + ν = p.signVariations := by
  classical
  by_cases hp : p = 0
  · subst hp
    exact ⟨0, Even.zero, by simp⟩
  obtain ⟨B, hB⟩ := derivSignVariations_eq_zero_eventually p p.natDegree
  let S : Finset R := insert (0 : R) (insert B p.roots.toFinset)
  let M : R := S.max' (Finset.insert_nonempty _ _)
  have hM0 : 0 < M + 1 := by
    have : (0 : R) ≤ M := Finset.le_max' S 0 (Finset.mem_insert_self _ _)
    linarith
  have hMB : B < M + 1 := by
    have : B ≤ M := Finset.le_max' S B (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    linarith
  have hMroots : ∀ r ∈ p.roots, r ≤ M + 1 := by
    intro r hr
    have : r ≤ M := Finset.le_max' S r
      (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Multiset.mem_toFinset.mpr hr)))
    linarith
  obtain ⟨ν, hν, hEq⟩ := budanFourier_Ioc p le_rfl hM0
  rw [hB (M + 1) hMB, add_zero, derivSignVariations_zero_eq_signVariations le_rfl] at hEq
  have hcount :
      p.roots.countP (fun r ↦ 0 < r ∧ r ≤ M + 1) = p.roots.countP (0 < ·) := by
    refine Multiset.countP_congr rfl fun r hr ↦ ?_
    exact propext ⟨And.left, fun hpos ↦ ⟨hpos, hMroots r hr⟩⟩
  rw [hcount] at hEq
  exact ⟨ν, hν, hEq⟩

end RealClosed

end Polynomial
