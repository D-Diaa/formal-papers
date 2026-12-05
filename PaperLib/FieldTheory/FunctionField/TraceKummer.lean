/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.FieldTheory.FunctionField.Cartier
public import PaperLib.NumberTheory.FunctionField.HasseWeilSerre
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.RingTheory.AdjoinRoot

import Mathlib.GroupTheory.SpecificGroups.Cyclic.Subgroup
import PaperLib.AlgebraicGeometry.Curves.Hyperelliptic.HasseWitt
import TauCeti.FieldTheory.FunctionField.Place.Extension.Kummer
import TauCeti.FieldTheory.FunctionField.Place.Extension.Radical
import TauCeti.FieldTheory.FunctionField.Place.RatFunc.Order
import TauCeti.FieldTheory.FunctionField.Radical.Genus
import TauCeti.FieldTheory.Kummer.Extension

/-!
# Kummer Extensions over Trace Polynomials

Let `k` be a field, `ℓ ≥ 2` and `n ≥ 1` natural numbers, and `m ≥ 1` an integer. The
length-`n` trace polynomial `T_{ℓ, n}(X) = ∑_{j = 0}^{n - 1} X ^ (ℓ ^ j)` defines the Kummer
algebraic function field `F = k(x, y)` over `k(x)` via `y ^ m = T_{ℓ, n}(x)`, studied in the
even-length case `n = 2r` over finite fields `𝔽_{ℓ^{2r}}` with `m ∣ ℓ ^ r + 1` by Yang, Kumar,
and Stichtenoth, *IEEE Trans. Inform. Theory* **40** (1994), 913–920.

Under standard Lean axioms, this module establishes:
1. **Trace polynomial arithmetic** (arbitrary length `n`): monicity,
   `deg T_{ℓ, n} = ℓ ^ (n - 1)`, unit formal derivative and squarefreeness when `char(k) ∣ ℓ`,
   telescoping `T_{ℓ, n}(x) ^ ℓ - T_{ℓ, n}(x) = x ^ (ℓ ^ n) - x`, and fiber equidistribution
   `#{x ∈ k | T_{ℓ, n}(x) = c} = ℓ ^ (n - 1)` over `|k| = ℓ ^ n`.
2. **Function field, ramification, and genus** (arbitrary length `n`): irreducibility of
   `Y ^ m - T_{ℓ, n}(x)` when `gcd(m, ℓ) = 1`, exactness of `k`, the unique degree-`1` place
   `P_∞` above `Place.infty k`, and `g = (m - 1) (ℓ ^ (n - 1) - 1) / 2`.
3. **Rational places and Serre maximality**: general rational-place count
   `N_1 = 1 + ℓ ^ (n - 1) + m (ℓ - 1) ℓ ^ (n - 1)` over `|k| = ℓ ^ n` when
   `m * (ℓ - 1) ∣ ℓ ^ n - 1`, specialized to the Yang–Kumar–Stichtenoth case `n = 2r` with
   `m ∣ ℓ ^ r + 1`, the exact Serre defect formula, and `IsSerreMaximal ↔ r = 1` for `m ≥ 2`.
4. **Hyperelliptic regular differential basis and superspeciality at `n = 2`**: specialization of
   `PaperLib.AlgebraicGeometry.HyperellipticCurve.hyperellipticRegularDifferentialBasis` to
   `y ^ 2 = T_{p, n}(x)` for odd primes `p`, and unconditional superspeciality `a = (p - 1) / 2`
   for `y ^ 2 = x + x ^ p` (`n = 2`) over any perfect field of characteristic `p`.

## Main declarations

* `PaperLib.FunctionField.traceKummerPoly`, `PaperLib.FunctionField.natDegree_traceKummerPoly`,
  `PaperLib.FunctionField.derivative_traceKummerPoly_of_dvd_char`,
  `PaperLib.FunctionField.squarefree_traceKummerPoly_of_dvd_char`,
  `PaperLib.FunctionField.natCard_eval_traceKummerPoly_eq`.
* `PaperLib.FunctionField.traceKummerEqPoly`, `PaperLib.FunctionField.TraceKummerField`,
  `PaperLib.FunctionField.traceKummerGenX`, `PaperLib.FunctionField.traceKummerGenY`,
  `PaperLib.FunctionField.irreducible_traceKummerEqPoly`,
  `PaperLib.FunctionField.traceKummerInftyPlace`,
  `PaperLib.FunctionField.two_mul_genus_traceKummerField`,
  `PaperLib.FunctionField.genus_traceKummerField`.
* `PaperLib.FunctionField.natCard_degree_one_places_traceKummerField_of_dvd`,
  `PaperLib.FunctionField.natCard_degree_one_places_traceKummerField`,
  `PaperLib.FunctionField.serreDefect_traceKummerField`,
  `PaperLib.FunctionField.isSerreMaximal_traceKummerField_iff`.
* `PaperLib.FunctionField.hyperellipticTraceBasis`,
  `PaperLib.FunctionField.regularCartier_traceKummerField_two_two`,
  `PaperLib.FunctionField.aNumber_traceKummerField_two_two`.
-/

public section
noncomputable section
namespace PaperLib.FunctionField
open _root_.Polynomial Module TauCeti TauCeti.AlgebraicGeometry
open scoped _root_.IntermediateField

/-! ### 1. The length-`n` trace polynomial `T_{ℓ, n}(X)` -/
section TracePoly

/-- The length-`n` trace polynomial `∑_{j = 0}^{n - 1} X ^ (ℓ ^ j)` over a semiring `k`. -/
def traceKummerPoly (k : Type*) [Semiring k] (ℓ n : ℕ) : k[X] :=
  ∑ j ∈ Finset.range n, X ^ (ℓ ^ j)

/-- Definitional expansion of `traceKummerPoly`. -/
theorem traceKummerPoly_def (k : Type*) [Semiring k] (ℓ n : ℕ) :
    traceKummerPoly k ℓ n = ∑ j ∈ Finset.range n, X ^ (ℓ ^ j) := by rfl

@[simp, grind =] theorem traceKummerPoly_zero (k : Type*) [Semiring k] (ℓ : ℕ) :
    traceKummerPoly k ℓ 0 = 0 := by simp [traceKummerPoly_def]

theorem traceKummerPoly_succ (k : Type*) [Semiring k] (ℓ n : ℕ) :
    traceKummerPoly k ℓ (n + 1) = traceKummerPoly k ℓ n + X ^ (ℓ ^ n) := by
  simp [traceKummerPoly_def, Finset.sum_range_succ]

@[simp, grind =] theorem eval_traceKummerPoly {k : Type*} [Semiring k] (ℓ n : ℕ) (x : k) :
    (traceKummerPoly k ℓ n).eval x = ∑ j ∈ Finset.range n, x ^ (ℓ ^ j) := by
  rw [traceKummerPoly_def]
  induction n with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ, eval_add, ih, eval_X_pow, Finset.sum_range_succ]

@[simp, grind =] theorem aeval_traceKummerPoly {k A : Type*} [CommSemiring k] [Semiring A]
    [Algebra k A] (ℓ n : ℕ) (x : A) :
    Polynomial.aeval x (traceKummerPoly k ℓ n) = ∑ j ∈ Finset.range n, x ^ (ℓ ^ j) := by
  simp [traceKummerPoly_def]

@[simp, grind =] theorem map_traceKummerPoly {k R : Type*} [Semiring k] [Semiring R]
    (f : k →+* R) (ℓ n : ℕ) : (traceKummerPoly k ℓ n).map f = traceKummerPoly R ℓ n := by
  simp [traceKummerPoly_def, Polynomial.map_sum]

private lemma degree_sum_range_X_pow_lt {k : Type*} [Semiring k] {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (n : ℕ) :
    (∑ j ∈ Finset.range n, (X : k[X]) ^ (ℓ ^ j)).degree < (ℓ ^ n : WithBot ℕ) := by
  induction n with
  | zero => rw [Finset.range_zero, Finset.sum_empty, degree_zero]; exact WithBot.bot_lt_coe _
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have hlt : (ℓ ^ n : WithBot ℕ) < (ℓ ^ (n + 1) : WithBot ℕ) :=
      WithBot.coe_lt_coe.mpr (Nat.pow_lt_pow_right (show 1 < ℓ by omega) (Nat.lt_succ_self n))
    exact (degree_add_le _ _).trans_lt (max_lt (ih.trans hlt)
      ((degree_X_pow_le (ℓ ^ n)).trans_lt hlt))

/-- For `2 ≤ ℓ` and `1 ≤ n`, `traceKummerPoly k ℓ n` is monic. -/
theorem monic_traceKummerPoly (k : Type*) [Semiring k] {ℓ n : ℕ} (hℓ : 2 ≤ ℓ) (hn : 1 ≤ n) :
    (traceKummerPoly k ℓ n).Monic := by
  rcases subsingleton_or_nontrivial k with _ | _
  · exact Subsingleton.elim _ _
  · rw [traceKummerPoly_def, show n = (n - 1) + 1 by omega, Finset.sum_range_succ, add_comm]
    refine (monic_X_pow (ℓ ^ (n - 1))).add_of_left ?_
    rw [degree_X_pow]; exact degree_sum_range_X_pow_lt hℓ (n - 1)

/-- Over a nontrivial semiring `k`, `deg T_{ℓ, n} = ℓ ^ (n - 1)` when `2 ≤ ℓ` and `1 ≤ n`. -/
theorem natDegree_traceKummerPoly (k : Type*) [Semiring k] [Nontrivial k] {ℓ n : ℕ}
    (hℓ : 2 ≤ ℓ) (hn : 1 ≤ n) :
    (traceKummerPoly k ℓ n).natDegree = ℓ ^ (n - 1) := by
  conv_lhs => rw [traceKummerPoly_def, show n = (n - 1) + 1 by omega, Finset.sum_range_succ]
  rw [natDegree_add_eq_right_of_degree_lt, natDegree_X_pow]
  rw [degree_X_pow]; exact degree_sum_range_X_pow_lt hℓ (n - 1)

/-- Over a nontrivial semiring `k`, `traceKummerPoly k ℓ n ≠ 0` when `2 ≤ ℓ` and `1 ≤ n`. -/
theorem traceKummerPoly_ne_zero (k : Type*) [Semiring k] [Nontrivial k] {ℓ n : ℕ}
    (hℓ : 2 ≤ ℓ) (hn : 1 ≤ n) : traceKummerPoly k ℓ n ≠ 0 :=
  (monic_traceKummerPoly k hℓ hn).ne_zero

/-- When `char(k) = p` divides `ℓ` and `1 ≤ n`, `derivative (traceKummerPoly k ℓ n) = 1`. -/
theorem derivative_traceKummerPoly_of_dvd_char (k : Type*) [CommRing k] {p ℓ n : ℕ}
    [CharP k p] (hdvd : p ∣ ℓ) (hn : 1 ≤ n) :
    Polynomial.derivative (traceKummerPoly k ℓ n) = 1 := by
  rw [traceKummerPoly_def, show n = (n - 1) + 1 by omega, Finset.sum_range_succ',
    pow_zero, pow_one, map_add, derivative_X, map_sum]
  suffices h0 : ∑ i ∈ Finset.range (n - 1),
      Polynomial.derivative ((X : k[X]) ^ (ℓ ^ (i + 1))) = 0 by rw [h0, zero_add]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [derivative_X_pow, (CharP.cast_eq_zero_iff k p (ℓ ^ (i + 1))).mpr (dvd_pow hdvd (by omega)),
    map_zero, zero_mul]

/-- When `char(k) = p` divides `ℓ` and `1 ≤ n`, `traceKummerPoly k ℓ n` is separable. -/
theorem separable_traceKummerPoly_of_dvd_char (k : Type*) [CommRing k] {p ℓ n : ℕ}
    [CharP k p] (hdvd : p ∣ ℓ) (hn : 1 ≤ n) : (traceKummerPoly k ℓ n).Separable := by
  rw [Polynomial.Separable, derivative_traceKummerPoly_of_dvd_char k hdvd hn]
  exact isCoprime_one_right

/-- When `char(k) = p` divides `ℓ` and `1 ≤ n`, `traceKummerPoly k ℓ n` is squarefree. -/
theorem squarefree_traceKummerPoly_of_dvd_char (k : Type*) [CommRing k] {p ℓ n : ℕ}
    [CharP k p] (hdvd : p ∣ ℓ) (hn : 1 ≤ n) : Squarefree (traceKummerPoly k ℓ n) :=
  (separable_traceKummerPoly_of_dvd_char k hdvd hn).squarefree

private lemma sum_pow_char_pow {R : Type*} [CommSemiring R] (p : ℕ) [Fact p.Prime] [CharP R p]
    (t : ℕ) {ι : Type*} (s : Finset ι) (g : ι → R) :
    (∑ i ∈ s, g i) ^ (p ^ t) = ∑ i ∈ s, (g i) ^ (p ^ t) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [zero_pow (pow_ne_zero t (Fact.out : p.Prime).ne_zero)]
  | @insert a s ha ih => rw [Finset.sum_insert ha, add_pow_char_pow, ih, Finset.sum_insert ha]

/-- **Telescoping identity**: in prime characteristic `p` with `ℓ = p ^ t`,
`T_{ℓ, n}(x) ^ ℓ - T_{ℓ, n}(x) = x ^ (ℓ ^ n) - x`. -/
theorem eval_traceKummerPoly_pow_sub_self {k : Type*} [CommRing k] {p ℓ t : ℕ} [Fact p.Prime]
    [CharP k p] (hℓ : ℓ = p ^ t) (n : ℕ) (x : k) :
    ((traceKummerPoly k ℓ n).eval x) ^ ℓ - (traceKummerPoly k ℓ n).eval x =
      x ^ (ℓ ^ n) - x := by
  rw [eval_traceKummerPoly]
  have hpow : (∑ j ∈ Finset.range n, x ^ (ℓ ^ j)) ^ ℓ =
      ∑ j ∈ Finset.range n, x ^ (ℓ ^ (j + 1)) := by
    subst hℓ; rw [sum_pow_char_pow p t]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [← pow_mul, ← pow_succ]
  rw [hpow, ← Finset.sum_sub_distrib, Finset.sum_range_sub (fun j ↦ x ^ (ℓ ^ j)), pow_zero,
    pow_one]

/-- **Fiber equidistribution over `𝔽_{ℓ^n}`**: if `|k| = ℓ ^ n` (`ℓ = p ^ t`, `t ≥ 1`, `n ≥ 1`),
then `Nat.card {x : k // T_{ℓ, n}(x) = c} = ℓ ^ (n - 1)` whenever `c ^ ℓ = c`. -/
theorem natCard_eval_traceKummerPoly_eq {k : Type*} [Field k] [Finite k]
    {p ℓ t n : ℕ} [Fact p.Prime] [CharP k p] (hℓ : ℓ = p ^ t) (ht : 1 ≤ t) (hn : 1 ≤ n)
    (hk : Nat.card k = ℓ ^ n) {c : k} (hc : c ^ ℓ = c) :
    Nat.card {x : k // (traceKummerPoly k ℓ n).eval x = c} = ℓ ^ (n - 1) := by
  classical
  let _ : Fintype k := Fintype.ofFinite k
  have hk' : Fintype.card k = ℓ ^ n := by rwa [← Nat.card_eq_fintype_card]
  have hℓ2 : 2 ≤ ℓ := hℓ ▸ le_trans (Fact.out : p.Prime).two_le (Nat.le_self_pow (by omega) p)
  set f := traceKummerPoly k ℓ n
  set S : Finset k := Finset.univ.filter (fun y : k ↦ y ^ ℓ = y)
  have himg : ∀ x : k, f.eval x ∈ S := fun x ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    sub_eq_zero.mp (by rw [eval_traceKummerPoly_pow_sub_self hℓ n x, ← hk',
      FiniteField.pow_card, sub_self])⟩
  have hS_le : S.card ≤ ℓ := by
    have hne : (X ^ ℓ - X : k[X]) ≠ 0 := X_pow_sub_X_ne_zero (by omega)
    have hsub : S ⊆ (X ^ ℓ - X : k[X]).roots.toFinset := fun y hy ↦ by
      rw [Multiset.mem_toFinset, mem_roots hne, IsRoot.def, eval_sub, eval_pow, eval_X,
        sub_eq_zero]
      exact (Finset.mem_filter.mp hy).2
    exact (Finset.card_le_card hsub).trans ((Multiset.toFinset_card_le _).trans
      ((card_roots' _).trans_eq (natDegree_X_pow_sub_X (by omega))))
  have hfib_le : ∀ y : k, (Finset.univ.filter (fun x : k ↦ f.eval x = y)).card ≤
      ℓ ^ (n - 1) := fun y ↦ by
    have hdeg : f.natDegree = ℓ ^ (n - 1) := natDegree_traceKummerPoly k hℓ2 hn
    have hpos : 0 < f.natDegree := hdeg ▸ Nat.pos_of_ne_zero (pow_ne_zero _ (by omega))
    have hne : f - C y ≠ 0 := fun h0 ↦ by
      have hd := natDegree_sub_C (p := f) (a := y); rw [h0, natDegree_zero] at hd; omega
    have hsub : Finset.univ.filter (fun x : k ↦ f.eval x = y) ⊆ (f - C y).roots.toFinset :=
      fun x hx ↦ by
        rw [Multiset.mem_toFinset, mem_roots hne, IsRoot.def, eval_sub, eval_C, sub_eq_zero]
        exact (Finset.mem_filter.mp hx).2
    exact (Finset.card_le_card hsub).trans ((Multiset.toFinset_card_le _).trans
      ((card_roots' _).trans_eq ((natDegree_sub_C (p := f) (a := y)).trans hdeg)))
  have hsum : ∑ y ∈ S, (Finset.univ.filter (fun x : k ↦ f.eval x = y)).card = ℓ ^ n := by
    rw [← hk', ← Finset.card_univ]
    exact (Finset.card_eq_sum_card_fiberwise (f := fun x : k ↦ f.eval x) (t := S)
      (fun x _ ↦ himg x)).symm
  have hconst_le : (∑ _y ∈ S, ℓ ^ (n - 1)) ≤ ℓ ^ n := by
    rw [Finset.sum_const, smul_eq_mul, show ℓ ^ n = ℓ * ℓ ^ (n - 1) by
      rw [← pow_succ', show n - 1 + 1 = n by omega]]
    exact Nat.mul_le_mul_right _ hS_le
  have hall_eq := (Finset.sum_eq_sum_iff_of_le fun y _ ↦ hfib_le y).mp
    (le_antisymm (Finset.sum_le_sum fun y _ ↦ hfib_le y) (hsum ▸ hconst_le))
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  exact hall_eq c (Finset.mem_filter.mpr ⟨Finset.mem_univ c, hc⟩)

/-- Over `|k| = ℓ ^ n` (`ℓ = p ^ t`, `t ≥ 1`, `n ≥ 1`), `T_{ℓ, n}` has `ℓ ^ (n - 1)` roots. -/
theorem natCard_eval_traceKummerPoly_eq_zero {k : Type*} [Field k] [Finite k]
    {p ℓ t n : ℕ} [Fact p.Prime] [CharP k p] (hℓ : ℓ = p ^ t) (ht : 1 ≤ t) (hn : 1 ≤ n)
    (hk : Nat.card k = ℓ ^ n) :
    Nat.card {x : k // (traceKummerPoly k ℓ n).eval x = 0} = ℓ ^ (n - 1) :=
  natCard_eval_traceKummerPoly_eq hℓ ht hn hk
    (by rw [hℓ, zero_pow (pow_ne_zero t (Fact.out : p.Prime).ne_zero)])

/-- Over `|k| = ℓ ^ n` (`ℓ = p ^ t`, `t ≥ 1`, `n ≥ 1`), `T_{ℓ, n}(x) ≠ 0` on
`(ℓ - 1) * ℓ ^ (n - 1)` elements of `k`. -/
theorem natCard_eval_traceKummerPoly_ne_zero {k : Type*} [Field k] [Finite k]
    {p ℓ t n : ℕ} [Fact p.Prime] [CharP k p] (hℓ : ℓ = p ^ t) (ht : 1 ≤ t) (hn : 1 ≤ n)
    (hk : Nat.card k = ℓ ^ n) :
    Nat.card {x : k // (traceKummerPoly k ℓ n).eval x ≠ 0} = (ℓ - 1) * ℓ ^ (n - 1) := by
  classical
  let _ : Fintype k := Fintype.ofFinite k
  have hz := natCard_eval_traceKummerPoly_eq_zero hℓ ht hn hk
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at hz ⊢
  simp only [ne_eq]
  have hadd := Finset.card_filter_add_card_filter_not
    (fun x : k ↦ (traceKummerPoly k ℓ n).eval x = 0) (s := Finset.univ)
  rw [hz, Finset.card_univ, ← Nat.card_eq_fintype_card, hk] at hadd
  have hℓ1 : 1 ≤ ℓ := hℓ ▸ Nat.one_le_pow t p (Fact.out : p.Prime).pos
  have hmul : (ℓ - 1) * ℓ ^ (n - 1) + ℓ ^ (n - 1) = ℓ ^ n := by
    calc (ℓ - 1) * ℓ ^ (n - 1) + ℓ ^ (n - 1)
        = (ℓ - 1 + 1) * ℓ ^ (n - 1) := by ring
      _ = ℓ ^ n := by rw [Nat.sub_add_cancel hℓ1, ← pow_succ', show n - 1 + 1 = n by omega]
  omega

end TracePoly

/-! ### 2. The Kummer curve `y ^ m = T_{ℓ, n}(x)` and its function field -/

section Construction

/-- The Kummer equation polynomial `Y ^ m - T_{ℓ, n}(x)` over `RatFunc k`. -/
def traceKummerEqPoly (k : Type*) [Field k] (m ℓ n : ℕ) : (RatFunc k)[X] :=
  X ^ m - C (algebraMap k[X] (RatFunc k) (traceKummerPoly k ℓ n))

/-- Definitional expansion of `traceKummerEqPoly`. -/
theorem traceKummerEqPoly_def (k : Type*) [Field k] (m ℓ n : ℕ) :
    traceKummerEqPoly k m ℓ n =
      X ^ m - C (algebraMap k[X] (RatFunc k) (traceKummerPoly k ℓ n)) := by rfl

/-- The algebraic function field `k(x)[Y] / (Y ^ m - T_{ℓ, n}(x))` of the trace-Kummer curve. -/
abbrev TraceKummerField (k : Type*) [Field k] (m ℓ n : ℕ) :=
  AdjoinRoot (traceKummerEqPoly k m ℓ n)

/-- The `x`-coordinate in `TraceKummerField k m ℓ n`: image of `RatFunc.X`. -/
def traceKummerGenX (k : Type*) [Field k] (m ℓ n : ℕ) : TraceKummerField k m ℓ n :=
  algebraMap (RatFunc k) (TraceKummerField k m ℓ n) RatFunc.X

/-- Definitional expansion of `traceKummerGenX`. -/
theorem traceKummerGenX_def (k : Type*) [Field k] (m ℓ n : ℕ) :
    traceKummerGenX k m ℓ n =
      algebraMap (RatFunc k) (TraceKummerField k m ℓ n) RatFunc.X := by rfl

/-- The `y`-coordinate in `TraceKummerField k m ℓ n`: adjoined root of `Y ^ m - T_{ℓ, n}(x)`. -/
def traceKummerGenY (k : Type*) [Field k] (m ℓ n : ℕ) : TraceKummerField k m ℓ n :=
  AdjoinRoot.root (traceKummerEqPoly k m ℓ n)

/-- Definitional expansion of `traceKummerGenY`. -/
theorem traceKummerGenY_def (k : Type*) [Field k] (m ℓ n : ℕ) :
    traceKummerGenY k m ℓ n = AdjoinRoot.root (traceKummerEqPoly k m ℓ n) := by rfl

/-- `y ^ m` equals the image of `T_{ℓ, n}(X)` in `TraceKummerField k m ℓ n`. -/
theorem traceKummerGenY_pow_eq_algebraMap (k : Type*) [Field k] (m ℓ n : ℕ) :
    traceKummerGenY k m ℓ n ^ m =
      algebraMap (RatFunc k) (TraceKummerField k m ℓ n)
        (algebraMap k[X] (RatFunc k) (traceKummerPoly k ℓ n)) := by
  let g : (RatFunc k)[X] := X ^ m - C (algebraMap k[X] (RatFunc k) (traceKummerPoly k ℓ n))
  change AdjoinRoot.root g ^ m = AdjoinRoot.of g _
  exact sub_eq_zero.mp (by simpa [g] using AdjoinRoot.eval₂_root g)

/-- **Affine curve equation**: `y ^ m = T_{ℓ, n}(x)` evaluated at `traceKummerGenX`. -/
theorem traceKummerGenY_pow_eq (k : Type*) [Field k] (m ℓ n : ℕ) :
    traceKummerGenY k m ℓ n ^ m =
      Polynomial.aeval (traceKummerGenX k m ℓ n) (traceKummerPoly k ℓ n) := by
  rw [traceKummerGenY_pow_eq_algebraMap, traceKummerGenX_def, Polynomial.aeval_algebraMap_apply,
    RatFunc.aeval_X_left_eq_algebraMap]

private lemma ne_zero_of_coprime_of_two_le {m ℓ : ℕ} (hℓ : 2 ≤ ℓ) (hcop : Nat.Coprime m ℓ) :
    m ≠ 0 := by
  rintro rfl
  simp only [Nat.coprime_zero_left] at hcop
  omega

/-- Any divisor `m` of `ℓ ^ r + 1` (`1 ≤ r`) is coprime to `ℓ`. -/
theorem coprime_of_dvd_pow_add_one {m ℓ r : ℕ} (hr : 1 ≤ r) (hdvd : m ∣ ℓ ^ r + 1) :
    Nat.Coprime m ℓ := by
  rw [Nat.coprime_iff_gcd_eq_one]
  exact Nat.eq_one_of_dvd_one ((Nat.dvd_add_right
    (dvd_pow (Nat.gcd_dvd_right m ℓ) (by omega))).mp ((Nat.gcd_dvd_left m ℓ).trans hdvd))

/-- Any `m` with `m * (ℓ - 1) ∣ ℓ ^ n - 1` (`1 ≤ ℓ`, `1 ≤ n`) is coprime to `ℓ` and nonzero. -/
theorem coprime_of_mul_dvd_pow_sub_one {m ℓ n : ℕ} (hℓ : 1 ≤ ℓ) (hn : 1 ≤ n)
    (hdvd : m * (ℓ - 1) ∣ ℓ ^ n - 1) : Nat.Coprime m ℓ := by
  have h1 : 1 ≤ ℓ ^ n := Nat.one_le_pow n ℓ hℓ
  have hm_dvd : m ∣ ℓ ^ n - 1 := (dvd_mul_right m (ℓ - 1)).trans hdvd
  rw [Nat.coprime_iff_gcd_eq_one]
  refine Nat.eq_one_of_dvd_one ?_
  have hd1 : Nat.gcd m ℓ ∣ ℓ ^ n := dvd_pow (Nat.gcd_dvd_right m ℓ) (by omega)
  have hd2 : Nat.gcd m ℓ ∣ ℓ ^ n - 1 := (Nat.gcd_dvd_left m ℓ).trans hm_dvd
  have := Nat.dvd_sub hd1 hd2
  rwa [Nat.sub_sub_self h1] at this

/-- If `char(k) = p` is prime, `p ∣ ℓ`, and `gcd(m, ℓ) = 1`, then `(m : k) ≠ 0`. -/
theorem natCast_ne_zero_of_coprime_char_dvd (k : Type*) [Semiring k] {p m ℓ : ℕ}
    (hp : p.Prime) [CharP k p] (hdvd : p ∣ ℓ) (hcop : Nat.Coprime m ℓ) : (m : k) ≠ 0 :=
  fun hm0 ↦ hp.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd
    ((CharP.cast_eq_zero_iff k p m).mp hm0) hdvd)

private lemma gcd_ord_infty_traceKummerPoly (k : Type*) [Field k] {m ℓ n : ℕ}
    (hℓ : 2 ≤ ℓ) (hn : 1 ≤ n) (hcop : Nat.Coprime m ℓ) :
    Int.gcd m ((Place.infty k).ord
      (algebraMap k[X] (RatFunc k) (traceKummerPoly k ℓ n))) = 1 := by
  rw [Place.ord_infty, RatFunc.intDegree_polynomial, natDegree_traceKummerPoly k hℓ hn,
    Int.gcd_neg]
  exact hcop.pow_right (n - 1)

/-- **Irreducibility of `Y ^ m - T_{ℓ, n}(x)`** when `2 ≤ ℓ`, `1 ≤ n`, and `Coprime m ℓ`. -/
theorem irreducible_traceKummerEqPoly (k : Type*) [Field k] {m ℓ n : ℕ}
    (hℓ : 2 ≤ ℓ) (hn : 1 ≤ n) (hcop : Nat.Coprime m ℓ) :
    Irreducible (traceKummerEqPoly k m ℓ n) := by
  rw [traceKummerEqPoly_def]
  refine (Place.infty k).valuation.X_pow_sub_C_irreducible_of_gcd_ord_eq_one
    (ne_zero_of_coprime_of_two_le hℓ hcop) ?_
  rw [Valuation.ord_def, ← Place.ord_def]; exact gcd_ord_infty_traceKummerPoly k hℓ hn hcop

section FieldProperties

variable (k : Type*) [Field k]

/-- `TraceKummerField k m ℓ n` is generated over `RatFunc k` by `y`. -/
theorem adjoin_traceKummerGenY_eq_top (m ℓ n : ℕ)
    [Fact (Irreducible (traceKummerEqPoly k m ℓ n))] :
    (RatFunc k)⟮traceKummerGenY k m ℓ n⟯ = ⊤ := by
  rw [traceKummerGenY_def]; exact IntermediateField.adjoin_root_eq_top (traceKummerEqPoly k m ℓ n)

/-- Degree `[TraceKummerField k m ℓ n : RatFunc k] = m` when `2 ≤ ℓ`, `1 ≤ n`, `gcd(m, ℓ) = 1`. -/
theorem finrank_traceKummerField {m ℓ n : ℕ} [Fact (Irreducible (traceKummerEqPoly k m ℓ n))]
    (hℓ : 2 ≤ ℓ) (hn : 1 ≤ n) (hcop : Nat.Coprime m ℓ) :
    Module.finrank (RatFunc k) (TraceKummerField k m ℓ n) = m := by
  refine (Place.infty k).valuation.finrank_eq_of_pow_eq_of_gcd_ord_eq_one
    (adjoin_traceKummerGenY_eq_top k m ℓ n) (traceKummerGenY_pow_eq_algebraMap k m ℓ n) ?_
  rw [Valuation.ord_def, ← Place.ord_def]; exact gcd_ord_infty_traceKummerPoly k hℓ hn hcop

/-- Finite-dimensionality of `TraceKummerField k m ℓ n` over `RatFunc k`. -/
instance instFiniteDimensionalRatFuncTraceKummerField (m ℓ n : ℕ)
    [Fact (Irreducible (traceKummerEqPoly k m ℓ n))] :
    FiniteDimensional (RatFunc k) (TraceKummerField k m ℓ n) :=
  (AdjoinRoot.powerBasis (Fact.out : Irreducible (traceKummerEqPoly k m ℓ n)).ne_zero).finite

/-- `TraceKummerField k m ℓ n` is an algebraic function field over `k`. -/
theorem isFunctionField_traceKummerField (m ℓ n : ℕ)
    [Fact (Irreducible (traceKummerEqPoly k m ℓ n))] :
    IsFunctionField k (TraceKummerField k m ℓ n) :=
  isFunctionField_iff_functionField.mpr inferInstance

/-- Separability of `TraceKummerField k m ℓ n / RatFunc k` when `(m : k) ≠ 0`. -/
theorem isSeparable_traceKummerField (m ℓ n : ℕ)
    [Fact (Irreducible (traceKummerEqPoly k m ℓ n))] (hm : (m : k) ≠ 0) :
    Algebra.IsSeparable (RatFunc k) (TraceKummerField k m ℓ n) := by
  have hmF : (m : RatFunc k) ≠ 0 := by
    rwa [← map_natCast (algebraMap k (RatFunc k)), ne_eq, map_eq_zero]
  exact isSeparable_of_pow_eq_of_adjoin_eq_top hmF
    (traceKummerGenY_pow_eq_algebraMap k m ℓ n) (adjoin_traceKummerGenY_eq_top k m ℓ n)

/-- **Exactness of the constant field**: `k` is integrally closed in `TraceKummerField k m ℓ n`
when `(m : k) ≠ 0`, `2 ≤ ℓ`, `1 ≤ n`, and `gcd(m, ℓ) = 1`. -/
theorem isIntegrallyClosedIn_traceKummerField {m ℓ n : ℕ}
    [Fact (Irreducible (traceKummerEqPoly k m ℓ n))]
    (hm : (m : k) ≠ 0) (hℓ : 2 ≤ ℓ) (hn : 1 ≤ n) (hcop : Nat.Coprime m ℓ) :
    IsIntegrallyClosedIn k (TraceKummerField k m ℓ n) :=
  isIntegrallyClosedIn_of_pow_eq_of_gcd_ord_eq_one (IsFunctionField.ratFunc k)
    isIntegrallyClosedIn_ratFunc (adjoin_traceKummerGenY_eq_top k m ℓ n)
    (traceKummerGenY_pow_eq_algebraMap k m ℓ n) hm (Place.infty k)
    (gcd_ord_infty_traceKummerPoly k hℓ hn hcop)

/-- The coordinate `x = traceKummerGenX k m ℓ n` is transcendental over `k`. -/
theorem transcendental_traceKummerGenX (m ℓ n : ℕ)
    [Fact (Irreducible (traceKummerEqPoly k m ℓ n))] :
    Transcendental k (traceKummerGenX k m ℓ n) := by
  rw [traceKummerGenX_def]
  exact (transcendental_algebraMap_iff
    (FaithfulSMul.algebraMap_injective (RatFunc k) (TraceKummerField k m ℓ n))).mpr
    RatFunc.transcendental_X

/-- The coordinate `x` is nonzero. -/
theorem traceKummerGenX_ne_zero (m ℓ n : ℕ) [Fact (Irreducible (traceKummerEqPoly k m ℓ n))] :
    traceKummerGenX k m ℓ n ≠ 0 := (transcendental_traceKummerGenX k m ℓ n).ne_zero

end FieldProperties
end Construction

/-! ### 3. Unique place over infinity and the genus formula -/

section InftyAndGenus
variable (k : Type*) [Field k] {m ℓ n : ℕ} [Fact (Irreducible (traceKummerEqPoly k m ℓ n))]

/-- **Unique place over `x = ∞`**: when `2 ≤ ℓ`, `1 ≤ n`, and `gcd(m, ℓ) = 1`, there is
a unique place of `TraceKummerField k m ℓ n` above `Place.infty k`, and it has degree `1`. -/
theorem existsUnique_restrict_eq_infty (hℓ : 2 ≤ ℓ) (hn : 1 ≤ n) (hcop : Nat.Coprime m ℓ) :
    ∃ P : Place k (TraceKummerField k m ℓ n),
      P.restrict k (RatFunc k) = Place.infty k ∧ P.degree = 1 ∧
        ∀ Q : Place k (TraceKummerField k m ℓ n),
          Q.restrict k (RatFunc k) = Place.infty k → Q = P := by
  have hm : m ≠ 0 := ne_zero_of_coprime_of_two_le hℓ hcop
  obtain ⟨P, hP⟩ := Place.restrict_surjective_of_finiteDimensional
    (IsFunctionField.ratFunc k) (isFunctionField_traceKummerField k m ℓ n) (Place.infty k)
  have hP : P.restrict k (RatFunc k) = Place.infty k := hP
  have htot : Place.IsTotallyRamified (RatFunc k) P :=
    Place.isTotallyRamified_of_pow_eq_of_gcd_ord_eq_one k (RatFunc k)
      (finrank_traceKummerField k hℓ hn hcop) (traceKummerGenY_pow_eq_algebraMap k m ℓ n) hm
      (by rw [hP]; exact gcd_ord_infty_traceKummerPoly k hℓ hn hcop)
  refine ⟨P, hP, ?_, fun Q hQ ↦ Place.eq_of_isTotallyRamified k (RatFunc k) htot
    (hQ.trans hP.symm)⟩
  rw [Place.degree_eq_degree_restrict_mul_relativeDegree k (RatFunc k), hP, Place.degree_infty,
    Place.relativeDegree_eq_one_of_isTotallyRamified k (RatFunc k) htot]

/-- The unique place `P_∞` of `TraceKummerField k m ℓ n` lying above `Place.infty k`. -/
def traceKummerInftyPlace (hℓ : 2 ≤ ℓ) (hn : 1 ≤ n) (hcop : Nat.Coprime m ℓ) :
    Place k (TraceKummerField k m ℓ n) :=
  (existsUnique_restrict_eq_infty k hℓ hn hcop).choose

@[simp, grind =] theorem restrict_traceKummerInftyPlace (hℓ : 2 ≤ ℓ) (hn : 1 ≤ n)
    (hcop : Nat.Coprime m ℓ) :
    (traceKummerInftyPlace k hℓ hn hcop).restrict k (RatFunc k) = Place.infty k :=
  (existsUnique_restrict_eq_infty k hℓ hn hcop).choose_spec.1

@[simp, grind =] theorem degree_traceKummerInftyPlace (hℓ : 2 ≤ ℓ) (hn : 1 ≤ n)
    (hcop : Nat.Coprime m ℓ) :
    (traceKummerInftyPlace k hℓ hn hcop).degree = 1 :=
  (existsUnique_restrict_eq_infty k hℓ hn hcop).choose_spec.2.1

/-- Characterization of `traceKummerInftyPlace` by restriction to `RatFunc k`. -/
theorem eq_traceKummerInftyPlace_iff (hℓ : 2 ≤ ℓ) (hn : 1 ≤ n) (hcop : Nat.Coprime m ℓ)
    {P : Place k (TraceKummerField k m ℓ n)} :
    P = traceKummerInftyPlace k hℓ hn hcop ↔ P.restrict k (RatFunc k) = Place.infty k :=
  ⟨fun h ↦ h ▸ restrict_traceKummerInftyPlace k hℓ hn hcop,
    (existsUnique_restrict_eq_infty k hℓ hn hcop).choose_spec.2.2 P⟩

/-- `traceKummerInftyPlace` is totally ramified of index `m` over `RatFunc k`. -/
theorem ramificationIdx_traceKummerInftyPlace (hℓ : 2 ≤ ℓ) (hn : 1 ≤ n)
    (hcop : Nat.Coprime m ℓ) :
    Place.ramificationIdx (RatFunc k) (traceKummerInftyPlace k hℓ hn hcop) = m :=
  Place.ramificationIdx_eq_of_pow_eq_of_gcd_ord_eq_one k (RatFunc k)
    (finrank_traceKummerField k hℓ hn hcop) (traceKummerGenY_pow_eq_algebraMap k m ℓ n)
    (ne_zero_of_coprime_of_two_le hℓ hcop)
    (by rw [restrict_traceKummerInftyPlace]; exact gcd_ord_infty_traceKummerPoly k hℓ hn hcop)

/-- Exact pole order `ord_{P_∞}(x) = -m`. -/
@[simp, grind =] theorem ord_traceKummerInftyPlace_genX (hℓ : 2 ≤ ℓ) (hn : 1 ≤ n)
    (hcop : Nat.Coprime m ℓ) :
    (traceKummerInftyPlace k hℓ hn hcop).ord (traceKummerGenX k m ℓ n) = -(m : ℤ) := by
  rw [traceKummerGenX_def, Place.ord_algebraMap_restrict k (RatFunc k),
    ramificationIdx_traceKummerInftyPlace, restrict_traceKummerInftyPlace, Place.ord_infty,
    RatFunc.intDegree_X]; ring

/-- Exact pole order `ord_{P_∞}(y) = -ℓ ^ (n - 1)`. -/
@[simp, grind =] theorem ord_traceKummerInftyPlace_genY (hℓ : 2 ≤ ℓ) (hn : 1 ≤ n)
    (hcop : Nat.Coprime m ℓ) :
    (traceKummerInftyPlace k hℓ hn hcop).ord (traceKummerGenY k m ℓ n) =
      -((ℓ ^ (n - 1) : ℕ) : ℤ) := by
  have hord := Place.ord_eq_of_pow_eq_of_gcd_ord_eq_one k (RatFunc k)
    (P' := traceKummerInftyPlace k hℓ hn hcop) (finrank_traceKummerField k hℓ hn hcop)
    (traceKummerGenY_pow_eq_algebraMap k m ℓ n) (ne_zero_of_coprime_of_two_le hℓ hcop)
    (by rw [restrict_traceKummerInftyPlace]; exact gcd_ord_infty_traceKummerPoly k hℓ hn hcop)
  rw [hord, restrict_traceKummerInftyPlace, Place.ord_infty, RatFunc.intDegree_polynomial,
    natDegree_traceKummerPoly k hℓ hn]

/-- The coordinate `y` is nonzero when `2 ≤ ℓ`, `1 ≤ n`, and `gcd(m, ℓ) = 1`. -/
theorem traceKummerGenY_ne_zero (hℓ : 2 ≤ ℓ) (hn : 1 ≤ n)
    (hcop : Nat.Coprime m ℓ) : traceKummerGenY k m ℓ n ≠ 0 := fun hy0 ↦ by
  have hord := ord_traceKummerInftyPlace_genY k hℓ hn hcop
  rw [hy0, Place.ord_zero] at hord
  have hpos : 0 < ℓ ^ (n - 1) := Nat.pos_of_ne_zero (pow_ne_zero _ (by omega))
  omega

/-- **Doubled genus formula**: `2 * genus k (TraceKummerField k m ℓ n) =
(m - 1) * (ℓ ^ (n - 1) - 1)` when `p ∣ ℓ`, `2 ≤ ℓ`, `1 ≤ n`, and `gcd(m, ℓ) = 1`. -/
theorem two_mul_genus_traceKummerField {p : ℕ} (hp : p.Prime) [CharP k p]
    (hdvd : p ∣ ℓ) (hℓ : 2 ≤ ℓ) (hn : 1 ≤ n) (hcop : Nat.Coprime m ℓ) :
    2 * genus k (TraceKummerField k m ℓ n) = (m - 1) * (ℓ ^ (n - 1) - 1) := by
  have hm : 1 ≤ m := Nat.pos_of_ne_zero (ne_zero_of_coprime_of_two_le hℓ hcop)
  have hm_k : (m : k) ≠ 0 := natCast_ne_zero_of_coprime_char_dvd k hp hdvd hcop
  have hsq := squarefree_traceKummerPoly_of_dvd_char k hdvd hn
  have hdeg : (traceKummerPoly k ℓ n).natDegree = ℓ ^ (n - 1) :=
    natDegree_traceKummerPoly k hℓ hn
  set D := ℓ ^ (n - 1)
  have hD : 1 ≤ D := Nat.one_le_pow _ _ (by omega)
  have hg := two_mul_genus_eq_of_pow_eq_of_squarefree (adjoin_traceKummerGenY_eq_top k m ℓ n)
    (traceKummerGenY_pow_eq_algebraMap k m ℓ n) hm_k hsq (hdeg ▸ hD)
  rw [show Nat.gcd m (traceKummerPoly k ℓ n).natDegree = 1 from hdeg ▸ hcop.pow_right (n - 1),
    hdeg] at hg
  zify [hm, hD]; linear_combination hg

/-- **Genus formula**: `genus k (TraceKummerField k m ℓ n) = (m - 1) * (ℓ ^ (n - 1) - 1) / 2`. -/
theorem genus_traceKummerField {p : ℕ} (hp : p.Prime) [CharP k p]
    (hdvd : p ∣ ℓ) (hℓ : 2 ≤ ℓ) (hn : 1 ≤ n) (hcop : Nat.Coprime m ℓ) :
    genus k (TraceKummerField k m ℓ n) = (m - 1) * (ℓ ^ (n - 1) - 1) / 2 := by
  have h := two_mul_genus_traceKummerField k hp hdvd hℓ hn hcop; omega

end InftyAndGenus

/-! ### 4. Rational-place count and Serre maximality over `𝔽_{ℓ^n}` and `𝔽_{ℓ^{2r}}` -/

section RationalPlacesAndSerre

private lemma sub_one_dvd_pow_sub_one (ℓ r : ℕ) : ℓ - 1 ∣ ℓ ^ r - 1 := by
  induction r with
  | zero => simp
  | succ n ih =>
    rcases le_or_gt 1 ℓ with h1 | h0
    · have heq : ℓ ^ (n + 1) - 1 = (ℓ - 1) * ℓ ^ n + (ℓ ^ n - 1) := by
        zify [h1, Nat.one_le_pow n ℓ h1, Nat.one_le_pow (n + 1) ℓ h1]; ring
      rw [heq]; exact dvd_add (dvd_mul_right _ _) ih
    · obtain rfl : ℓ = 0 := by omega
      simp

private lemma mul_sub_one_dvd_pow_two_mul_sub_one {m ℓ r : ℕ} (hℓ : 1 ≤ ℓ)
    (hm_dvd : m ∣ ℓ ^ r + 1) : m * (ℓ - 1) ∣ ℓ ^ (2 * r) - 1 := by
  have hmul_sub : (ℓ ^ r - 1) * (ℓ ^ r + 1) = ℓ ^ (2 * r) - 1 := by
    zify [Nat.one_le_pow r ℓ hℓ, Nat.one_le_pow (2 * r) ℓ hℓ]
    rw [show (ℓ : ℤ) ^ (2 * r) = ((ℓ : ℤ) ^ r) ^ 2 by rw [mul_comm, pow_mul]]; ring
  rw [← hmul_sub, mul_comm]
  exact mul_dvd_mul (sub_one_dvd_pow_sub_one ℓ r) hm_dvd

private lemma residue_algebraMap_adicOfIrreducible {k : Type*} [Field k] (f : k[X]) (a : k)
    (hf_int : algebraMap k[X] (RatFunc k) f ∈
      (Place.adicOfIrreducible (irreducible_X_sub_C a)).integers) :
    IsLocalRing.residue (Place.adicOfIrreducible (irreducible_X_sub_C a)).integers
        ⟨algebraMap k[X] (RatFunc k) f, hf_int⟩ =
      algebraMap k (Place.adicOfIrreducible (irreducible_X_sub_C a)).ResidueField (f.eval a) := by
  set P := Place.adicOfIrreducible (irreducible_X_sub_C a)
  have hX : (RatFunc.X : RatFunc k) ∈ P.integers := Place.X_mem_integers_adicOfIrreducible _
  let inclAlg : P.integers →ₐ[k] RatFunc k :=
    { toRingHom := P.integers.subtype, commutes' _ := rfl }
  have hpoly : (⟨algebraMap k[X] (RatFunc k) f, hf_int⟩ : P.integers) =
      Polynomial.aeval (⟨RatFunc.X, hX⟩ : P.integers) f := Subtype.ext <| by
    change algebraMap k[X] (RatFunc k) f =
      inclAlg (Polynomial.aeval (⟨RatFunc.X, hX⟩ : P.integers) f)
    rw [← Polynomial.aeval_algHom_apply, show inclAlg ⟨RatFunc.X, hX⟩ = RatFunc.X from rfl,
      RatFunc.aeval_X_left_eq_algebraMap]
  let resAlg : P.integers →ₐ[k] P.ResidueField :=
    { toRingHom := IsLocalRing.residue P.integers
      commutes' c := by rw [IsScalarTower.algebraMap_apply k P.integers P.ResidueField]; rfl }
  rw [hpoly]; change resAlg (Polynomial.aeval (⟨RatFunc.X, hX⟩ : P.integers) f) = _
  rw [← Polynomial.aeval_algHom_apply,
    show resAlg ⟨RatFunc.X, hX⟩ = algebraMap k P.ResidueField a from
      Place.residue_X_adicOfIrreducible_X_sub_C a, Polynomial.aeval_algebraMap_apply]
  simp [Polynomial.aeval_def, Polynomial.eval_eq_sum, P]

private lemma exists_distinct_roots_X_pow_sub_C {k : Type*} [Field k] [Fintype k]
    {m ℓ n : ℕ} (hm : 1 ≤ m) (hm_dvd : m * (ℓ - 1) ∣ ℓ ^ n - 1)
    (hk : Fintype.card k = ℓ ^ n) {c : k} (hc0 : c ≠ 0) (hc : c ^ (ℓ - 1) = 1) :
    ∃ ρ : Fin m → k, Function.Injective ρ ∧ (∏ i : Fin m, (X - C (ρ i))) = X ^ m - C c := by
  classical
  obtain ⟨q, hq⟩ := hm_dvd
  set d := (ℓ - 1) * q
  have hcard_units : Fintype.card kˣ = m * d := by
    rw [Fintype.card_units, hk, hq]; ring
  have hd_pos : 0 < d := Nat.pos_of_mul_pos_left (hcard_units ▸ Fintype.card_pos)
  obtain ⟨g, hg_gen⟩ := IsCyclic.exists_monoid_generator (α := kˣ)
  have hord_g : orderOf g = m * d :=
    (orderOf_eq_card_of_forall_mem_zpowers fun u ↦
      Submonoid.powers_le.mpr (Subgroup.mem_zpowers g) (hg_gen u)).trans
      (Nat.card_eq_fintype_card.trans hcard_units)
  let uc : kˣ := Units.mk0 c hc0
  obtain ⟨s, hs⟩ := hg_gen uc; dsimp only at hs
  have huc_pow : uc ^ (ℓ - 1) = 1 :=
    Units.ext (by rw [Units.val_pow_eq_pow_val, Units.val_mk0, Units.val_one, hc])
  have hgsd : g ^ (s * d) = 1 := by
    rw [pow_mul, hs, show d = (ℓ - 1) * q from rfl, pow_mul, huc_pow, one_pow]
  obtain ⟨k₀, hk₀⟩ := Nat.dvd_of_mul_dvd_mul_right hd_pos
    (hord_g ▸ orderOf_dvd_iff_pow_eq_one.mpr hgsd)
  let β : kˣ := g ^ k₀
  have hβm : β ^ m = uc := by rw [← pow_mul, mul_comm, ← hk₀, hs]
  let ζ : kˣ := g ^ d
  have hζm : ζ ^ m = 1 := by rw [← pow_mul, mul_comm d m, ← hord_g, pow_orderOf_eq_one]
  let ρ : Fin m → k := fun i ↦ ((β * ζ ^ (i : ℕ) : kˣ) : k)
  have hρ_pow : ∀ i : Fin m, (ρ i) ^ m = c := fun i ↦ by
    have hu : (β * ζ ^ (i : ℕ)) ^ m = uc := by
      rw [mul_pow, hβm, pow_right_comm, hζm, one_pow, mul_one]
    change ((β * ζ ^ (i : ℕ) : kˣ) : k) ^ m = (uc : k)
    rw [← Units.val_pow_eq_pow_val, hu]
  have hρ_inj : Function.Injective ρ := by
    intro i j hij
    have hu : β * ζ ^ (i : ℕ) = β * ζ ^ (j : ℕ) := Units.ext hij
    have hζeq : ζ ^ (i : ℕ) = ζ ^ (j : ℕ) := mul_left_cancel hu
    wlog hle : (i : ℕ) ≤ (j : ℕ) generalizing i j
    · exact (this hij.symm hu.symm hζeq.symm (by omega)).symm
    have hsub : ζ ^ ((j : ℕ) - (i : ℕ)) = 1 := mul_right_cancel (b := ζ ^ (i : ℕ)) <| by
      rw [← pow_add, Nat.sub_add_cancel hle, one_mul, hζeq]
    have hgd : g ^ (((j : ℕ) - (i : ℕ)) * d) = 1 := by rw [mul_comm, pow_mul]; exact hsub
    have hdvd_ij : m ∣ (j : ℕ) - (i : ℕ) :=
      Nat.dvd_of_mul_dvd_mul_right hd_pos (hord_g ▸ orderOf_dvd_iff_pow_eq_one.mpr hgd)
    have hzero : (j : ℕ) - (i : ℕ) = 0 := Nat.eq_zero_of_dvd_of_lt hdvd_ij (by omega)
    exact Fin.ext (by omega)
  exact ⟨ρ, hρ_inj, (Polynomial.eq_of_monic_of_dvd_of_natDegree_le
    (monic_prod_of_monic _ _ fun i _ ↦ monic_X_sub_C (ρ i))
    (monic_X_pow_sub_C c (by omega))
    (Fintype.prod_dvd_of_coprime (pairwise_coprime_X_sub_C hρ_inj) fun i ↦
      dvd_iff_isRoot.mpr (by simp [IsRoot.def, hρ_pow i]))
    (by rw [natDegree_X_pow_sub_C, natDegree_prod_of_monic _ _ fun i _ ↦ monic_X_sub_C _]
        simp)).symm⟩

private lemma fibre_degree_one_card_traceKummer {k : Type*} [Field k] [Fintype k] [DecidableEq k]
    {p m ℓ t n : ℕ} [Fact p.Prime] [CharP k p] (hℓ : ℓ = p ^ t) (ht : 1 ≤ t) (hn : 1 ≤ n)
    (hm : 1 ≤ m) (hm_dvd : m * (ℓ - 1) ∣ ℓ ^ n - 1) (hk : Fintype.card k = ℓ ^ n)
    [Fact (Irreducible (traceKummerEqPoly k m ℓ n))] (a : k) :
    Nat.card {Q : Place k (TraceKummerField k m ℓ n) //
        Q.restrict k (RatFunc k) = Place.adicOfIrreducible (irreducible_X_sub_C a) ∧
        Q.degree = 1} =
      if (traceKummerPoly k ℓ n).eval a = 0 then 1 else m := by
  have hp_prime : p.Prime := Fact.out
  have hℓ2 : 2 ≤ ℓ := hℓ ▸ le_trans hp_prime.two_le (Nat.le_self_pow (by omega) p)
  have hdvd_p : p ∣ ℓ := hℓ ▸ dvd_pow_self p (by omega)
  have hcop : Nat.Coprime m ℓ := coprime_of_mul_dvd_pow_sub_one (by omega) hn hm_dvd
  have hm_k : (m : k) ≠ 0 := natCast_ne_zero_of_coprime_char_dvd k hp_prime hdvd_p hcop
  let _ : Algebra.IsSeparable (RatFunc k) (TraceKummerField k m ℓ n) :=
    isSeparable_traceKummerField k m ℓ n hm_k
  set f := traceKummerPoly k ℓ n
  set P := Place.adicOfIrreducible (irreducible_X_sub_C a)
  have hP_ne : P ≠ Place.infty k := Place.adicOfIrreducible_ne_infty _
  split_ifs with hfa
  · have hsq : Squarefree f := squarefree_traceKummerPoly_of_dvd_char k hdvd_p hn
    have hord_P : P.ord (algebraMap k[X] (RatFunc k) f) = 1 := by
      rw [Place.ord_adicOfIrreducible_algebraMap_of_squarefree (irreducible_X_sub_C a) hsq]
      simp [dvd_iff_isRoot.mpr hfa]
    obtain ⟨Q₀, hQ₀⟩ := Place.restrict_surjective_of_finiteDimensional
      (IsFunctionField.ratFunc k) (isFunctionField_traceKummerField k m ℓ n) P
    have hQ₀ : Q₀.restrict k (RatFunc k) = P := hQ₀
    have htot : Place.IsTotallyRamified (RatFunc k) Q₀ :=
      Place.isTotallyRamified_of_pow_eq_of_gcd_ord_eq_one k (RatFunc k)
        (finrank_traceKummerField k hℓ2 hn hcop) (traceKummerGenY_pow_eq_algebraMap k m ℓ n)
        (by omega) (by rw [hQ₀, hord_P, Int.gcd_one_right])
    have hdegQ₀ : Q₀.degree = 1 := by
      rw [Place.degree_eq_degree_restrict_mul_relativeDegree k (RatFunc k), hQ₀,
        Place.degree_adicOfIrreducible_X_sub_C,
        Place.relativeDegree_eq_one_of_isTotallyRamified k (RatFunc k) htot, mul_one]
    let _ : Unique {Q : Place k (TraceKummerField k m ℓ n) //
        Q.restrict k (RatFunc k) = P ∧ Q.degree = 1} :=
      { default := ⟨Q₀, hQ₀, hdegQ₀⟩
        uniq := fun Q ↦ Subtype.ext (Place.eq_of_isTotallyRamified k (RatFunc k) htot
          (Q.2.1.trans hQ₀.symm)) }
    exact Nat.card_unique
  · have hf_int : algebraMap k[X] (RatFunc k) f ∈ P.integers := by
      by_contra hnot
      exact hP_ne (Place.exists_algebraMap_notMem_integers_iff_eq_infty.mp ⟨f, hnot⟩)
    have hmin : traceKummerEqPoly k m ℓ n = minpoly (RatFunc k) (traceKummerGenY k m ℓ n) :=
      minpoly.eq_of_irreducible_of_monic Fact.out
        (by rw [traceKummerGenY_def, AdjoinRoot.aeval_eq, AdjoinRoot.mk_self])
        (by rw [traceKummerEqPoly_def]; exact monic_X_pow_sub_C _ (by omega))
    let φ : P.integers[X] := X ^ m - C ⟨algebraMap k[X] (RatFunc k) f, hf_int⟩
    have hφ_min : φ.map (algebraMap P.integers (RatFunc k)) =
        minpoly (RatFunc k) (traceKummerGenY k m ℓ n) := by
      rw [← hmin, traceKummerEqPoly_def]
      simp [φ, f, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C]
    set σ : k ≃ₐ[k] P.ResidueField :=
      P.residueFieldEquivOfDegreeEqOne (Place.degree_adicOfIrreducible_X_sub_C a)
    have hres : IsLocalRing.residue P.integers ⟨algebraMap k[X] (RatFunc k) f, hf_int⟩ =
        σ (f.eval a) := by
      rw [residue_algebraMap_adicOfIrreducible f a hf_int,
        Place.residueFieldEquivOfDegreeEqOne_apply]
    have hφ_res : φ.map (IsLocalRing.residue P.integers) = X ^ m - C (σ (f.eval a)) := by
      simp [φ, hres, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C]
    have hc_pow_ℓ : (f.eval a) ^ ℓ = f.eval a := sub_eq_zero.mp <| by
      rw [eval_traceKummerPoly_pow_sub_self hℓ n a, ← hk, FiniteField.pow_card, sub_self]
    have hc_pow : (f.eval a) ^ (ℓ - 1) = 1 := mul_right_cancel₀ hfa <| by
      rw [← pow_succ, show ℓ - 1 + 1 = ℓ by omega, one_mul, hc_pow_ℓ]
    obtain ⟨ρ, hρ_inj, hρ_prod⟩ :=
      exists_distinct_roots_X_pow_sub_C hm hm_dvd hk hfa hc_pow
    let γ : Fin m → P.ResidueField[X] := fun i ↦ X - C (σ (ρ i))
    have hprod : ∏ i : Fin m, γ i = φ.map (IsLocalRing.residue P.integers) := by
      rw [hφ_res]; have hmap := congrArg (Polynomial.map σ.toRingHom) hρ_prod
      simpa [γ, Polynomial.map_prod, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X,
        Polynomial.map_C] using hmap
    obtain ⟨e, he⟩ := Place.exists_equiv_restrict_eq_of_prod_eq_map_residue
      (k' := k) (F' := TraceKummerField k m ℓ n) (IsFunctionField.ratFunc k) P
      (adjoin_traceKummerGenY_eq_top k m ℓ n) hφ_min
      (fun _ ↦ monic_X_sub_C _) (fun _ ↦ irreducible_X_sub_C _)
      (fun i j hij ↦ by
        have hc := congrArg (fun q : P.ResidueField[X] ↦ q.coeff 0) hij
        simp only [coeff_sub, coeff_X_zero, coeff_C_zero, zero_sub, neg_inj] at hc
        exact hρ_inj (σ.injective hc)) hprod
    have hdeg_e : ∀ i : Fin m, (e i).1.degree = 1 := fun i ↦ by
      rw [Place.degree_eq_degree_restrict_mul_relativeDegree k (RatFunc k) (e i).1,
        (e i).2, Place.degree_adicOfIrreducible_X_sub_C, he i, natDegree_X_sub_C, mul_one]
    let e' : Fin m ≃
        {Q : Place k (TraceKummerField k m ℓ n) // Q.restrict k (RatFunc k) = P ∧ Q.degree = 1} :=
      { toFun i := ⟨(e i).1, (e i).2, hdeg_e i⟩
        invFun Q := e.symm ⟨Q.1, Q.2.1⟩
        left_inv i := by simp
        right_inv Q := Subtype.ext <| by
          change (e (e.symm ⟨Q.1, Q.2.1⟩)).1 = Q.1; rw [e.apply_symm_apply] }
    rw [Nat.card_congr e'.symm, Nat.card_fin]

/-- **General rational-place count over `𝔽_{ℓ^n}`**: if `|k| = ℓ ^ n` (`ℓ = p ^ t`, `t ≥ 1`,
`n ≥ 1`) and `m * (ℓ - 1) ∣ ℓ ^ n - 1`, then `TraceKummerField k m ℓ n` has
`1 + ℓ ^ (n - 1) + m * (ℓ - 1) * ℓ ^ (n - 1)` degree-`1` places. -/
theorem natCard_degree_one_places_traceKummerField_of_dvd {k : Type*} [Field k] [Finite k]
    {p m ℓ t n : ℕ} [Fact p.Prime] [CharP k p] (hℓ : ℓ = p ^ t) (ht : 1 ≤ t) (hn : 1 ≤ n)
    (hm_dvd : m * (ℓ - 1) ∣ ℓ ^ n - 1) (hk : Nat.card k = ℓ ^ n)
    [Fact (Irreducible (traceKummerEqPoly k m ℓ n))] :
    Nat.card {P : Place k (TraceKummerField k m ℓ n) // P.degree = 1} =
      1 + ℓ ^ (n - 1) + m * (ℓ - 1) * ℓ ^ (n - 1) := by
  classical
  let _ : Fintype k := Fintype.ofFinite k
  have hk' : Fintype.card k = ℓ ^ n := by rwa [← Nat.card_eq_fintype_card]
  have hℓ2 : 2 ≤ ℓ := hℓ ▸ le_trans (Fact.out : p.Prime).two_le (Nat.le_self_pow (by omega) p)
  have hm : 1 ≤ m := Nat.pos_of_ne_zero fun hm0 ↦ by
    have hzero : ℓ ^ n - 1 = 0 := by simpa [hm0] using hm_dvd
    have h2pow : 2 ≤ ℓ ^ n := le_trans hℓ2 (Nat.le_self_pow (by omega) ℓ)
    omega
  have hcop : Nat.Coprime m ℓ := coprime_of_mul_dvd_pow_sub_one (by omega) hn hm_dvd
  let _ : Algebra.IsSeparable (RatFunc k) (TraceKummerField k m ℓ n) :=
    isSeparable_traceKummerField k m ℓ n
      (natCast_ne_zero_of_coprime_char_dvd k Fact.out (hℓ ▸ dvd_pow_self p (by omega)) hcop)
  have hdeg_rest : ∀ Q : {P : Place k (TraceKummerField k m ℓ n) // P.degree = 1},
      (Q.1.restrict k (RatFunc k)).degree = 1 := fun Q ↦ by
    have hmul := Place.degree_eq_degree_restrict_mul_relativeDegree k (RatFunc k) Q.1
    rw [Q.2] at hmul; exact (mul_eq_one.mp hmul.symm).1
  let fiber (o : Option k) := {Q : Place k (TraceKummerField k m ℓ n) //
    Q.restrict k (RatFunc k) = (Place.ratFuncDegreeOneEquiv k o).1 ∧ Q.degree = 1}
  let partitionEquiv : (Σ o : Option k, fiber o) ≃
      {P : Place k (TraceKummerField k m ℓ n) // P.degree = 1} :=
    Equiv.ofBijective (fun x ↦ ⟨x.2.1, x.2.2.2⟩)
      ⟨fun ⟨o₁, Q₁⟩ ⟨o₂, Q₂⟩ h ↦ by
          have hQ : Q₁.1 = Q₂.1 := congrArg Subtype.val h
          have ho : o₁ = o₂ := (Place.ratFuncDegreeOneEquiv k).injective
            (Subtype.ext (by rw [← Q₁.2.1, ← Q₂.2.1, hQ]))
          subst ho; exact congrArg (Sigma.mk o₁) (Subtype.ext hQ),
       fun Q ↦ ⟨⟨(Place.ratFuncDegreeOneEquiv k).symm ⟨Q.1.restrict k (RatFunc k), hdeg_rest Q⟩,
          ⟨Q.1, by simp, Q.2⟩⟩, rfl⟩⟩
  have _ : ∀ o : Option k, Finite (fiber o) := fun o ↦ by
    have hfin_res : Finite {Q : Place k (TraceKummerField k m ℓ n) //
        Q.restrict k (RatFunc k) = (Place.ratFuncDegreeOneEquiv k o).1} :=
      Set.finite_coe_iff.mpr (Place.finite_setOf_restrict_eq
        (k' := k) (F' := TraceKummerField k m ℓ n) k (RatFunc k) _)
    refine Finite.of_injective (fun Q : fiber o ↦ (⟨Q.1, Q.2.1⟩ :
      {Q : Place k (TraceKummerField k m ℓ n) //
        Q.restrict k (RatFunc k) = (Place.ratFuncDegreeOneEquiv k o).1})) ?_
    rintro ⟨_, _⟩ ⟨_, _⟩ h; exact Subtype.ext (by simpa using h)
  rw [Nat.card_congr partitionEquiv.symm, Nat.card_sigma, Fintype.sum_option]
  have hinf_card : Nat.card (fiber none) = 1 := by
    let _ : Unique (fiber none) :=
      { default := ⟨traceKummerInftyPlace k hℓ2 hn hcop, by simp,
          degree_traceKummerInftyPlace k hℓ2 hn hcop⟩
        uniq := fun Q ↦ Subtype.ext
          ((eq_traceKummerInftyPlace_iff k hℓ2 hn hcop).mpr (by simpa using Q.2.1)) }
    exact Nat.card_unique
  have hz := natCard_eval_traceKummerPoly_eq_zero hℓ ht hn hk
  have hnz := natCard_eval_traceKummerPoly_ne_zero hℓ ht hn hk
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at hz hnz
  have hsum_some : ∑ a : k, Nat.card (fiber (some a)) =
      ℓ ^ (n - 1) + m * (ℓ - 1) * ℓ ^ (n - 1) := by
    calc ∑ a : k, Nat.card (fiber (some a))
        = ∑ a : k, if (traceKummerPoly k ℓ n).eval a = 0 then 1 else m :=
          Finset.sum_congr rfl fun a _ ↦ by
            simp only [fiber, Place.ratFuncDegreeOneEquiv_some]
            exact fibre_degree_one_card_traceKummer hℓ ht hn hm hm_dvd hk' a
      _ = (Finset.univ.filter (fun a : k ↦ (traceKummerPoly k ℓ n).eval a = 0)).card * 1 +
            (Finset.univ.filter (fun a : k ↦ ¬ (traceKummerPoly k ℓ n).eval a = 0)).card * m := by
          rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul]
      _ = ℓ ^ (n - 1) + m * (ℓ - 1) * ℓ ^ (n - 1) := by rw [hz, hnz]; ring
  rw [hinf_card, hsum_some, add_assoc]

/-- **Rational-place count over `𝔽_{ℓ^{2r}}`** (Yang–Kumar–Stichtenoth 1994): specialization of
`natCard_degree_one_places_traceKummerField_of_dvd` to `n = 2 * r` when `|k| = ℓ ^ (2r)`
(`ℓ = p ^ t`, `t ≥ 1`, `r ≥ 1`) and `m ∣ ℓ ^ r + 1`. -/
theorem natCard_degree_one_places_traceKummerField {k : Type*} [Field k] [Finite k]
    {p m ℓ t r : ℕ} [Fact p.Prime] [CharP k p] (hℓ : ℓ = p ^ t) (ht : 1 ≤ t) (hr : 1 ≤ r)
    (hm_dvd : m ∣ ℓ ^ r + 1) (hk : Nat.card k = ℓ ^ (2 * r))
    [Fact (Irreducible (traceKummerEqPoly k m ℓ (2 * r)))] :
    Nat.card {P : Place k (TraceKummerField k m ℓ (2 * r)) // P.degree = 1} =
      1 + ℓ ^ (2 * r - 1) + m * (ℓ - 1) * ℓ ^ (2 * r - 1) := by
  have hℓ1 : 1 ≤ ℓ := hℓ ▸ Nat.one_le_pow t p (Fact.out : p.Prime).pos
  exact natCard_degree_one_places_traceKummerField_of_dvd hℓ ht (by omega)
    (mul_sub_one_dvd_pow_two_mul_sub_one hℓ1 hm_dvd) hk

/-- **Exact Serre defect of `TraceKummerField`** at `n = 2 * r`: over `|k| = ℓ ^ (2r)`
(`ℓ = p ^ t`, `m ∣ ℓ ^ r + 1`), the gap between the Serre upper bound and
`N_1(TraceKummerField k m ℓ (2 * r))` equals
`(m - 1) * ℓ ^ r * (ℓ ^ (r - 1) - 1) * (ℓ ^ r + 1)`. -/
theorem serreDefect_traceKummerField {k : Type*} [Field k] [Finite k]
    {p m ℓ t r : ℕ} [Fact p.Prime] [CharP k p] (hℓ : ℓ = p ^ t) (ht : 1 ≤ t) (hr : 1 ≤ r)
    (hm_dvd : m ∣ ℓ ^ r + 1) (hk : Nat.card k = ℓ ^ (2 * r))
    [Fact (Irreducible (traceKummerEqPoly k m ℓ (2 * r)))] :
    Nat.card {P : Place k (TraceKummerField k m ℓ (2 * r)) // P.degree = 1} +
        (m - 1) * ℓ ^ r * (ℓ ^ (r - 1) - 1) * (ℓ ^ r + 1) =
      Nat.card k + 1 + genus k (TraceKummerField k m ℓ (2 * r)) * Nat.sqrt (4 * Nat.card k) := by
  have hℓ2 : 2 ≤ ℓ := hℓ ▸ le_trans (Fact.out : p.Prime).two_le (Nat.le_self_pow (by omega) p)
  have hdvd_p : p ∣ ℓ := hℓ ▸ dvd_pow_self p (by omega)
  have hcop : Nat.Coprime m ℓ := coprime_of_dvd_pow_add_one hr hm_dvd
  have hm : 1 ≤ m := Nat.pos_of_ne_zero (ne_zero_of_coprime_of_two_le hℓ2 hcop)
  have hsqrt : Nat.sqrt (4 * Nat.card k) = 2 * ℓ ^ r := by
    rw [hk, show 4 * ℓ ^ (2 * r) = (2 * ℓ ^ r) * (2 * ℓ ^ r) by
      rw [show 2 * r = r + r from two_mul r, pow_add]; ring, Nat.sqrt_eq]
  have h2g := two_mul_genus_traceKummerField k Fact.out hdvd_p hℓ2 (by omega : 1 ≤ 2 * r) hcop
  rw [natCard_degree_one_places_traceKummerField hℓ ht hr hm_dvd hk, hsqrt, hk,
    show genus k (TraceKummerField k m ℓ (2 * r)) * (2 * ℓ ^ r) =
      (2 * genus k (TraceKummerField k m ℓ (2 * r))) * ℓ ^ r by ring, h2g]
  set E := ℓ ^ (r - 1)
  have hE1 : 1 ≤ E := Nat.one_le_pow (r - 1) ℓ (by omega)
  have h2r1_1 : 1 ≤ ℓ ^ (2 * r - 1) := Nat.one_le_pow (2 * r - 1) ℓ (by omega)
  have hpow_r : (ℓ : ℤ) ^ r = (ℓ : ℤ) * E := by
    push_cast [E]; rw [← pow_succ', show r - 1 + 1 = r by omega]
  have hpow_2r1 : (ℓ : ℤ) ^ (2 * r - 1) = (ℓ : ℤ) * (E : ℤ) ^ 2 := by
    push_cast [E]; rw [← pow_mul, ← pow_succ', show (r - 1) * 2 + 1 = 2 * r - 1 by omega]
  have hpow_2r : (ℓ : ℤ) ^ (2 * r) = (ℓ : ℤ) ^ 2 * (E : ℤ) ^ 2 := by
    rw [show 2 * r = r + r from two_mul r, pow_add, hpow_r]; ring
  zify [hm, (by omega : 1 ≤ ℓ), hE1, h2r1_1]
  rw [hpow_r, hpow_2r1, hpow_2r]
  ring

/-- **Serre maximality characterization** (Yang–Kumar–Stichtenoth 1994): over `|k| = ℓ ^ (2r)`
(`ℓ = p ^ t`, `t ≥ 1`, `r ≥ 1`, `2 ≤ m`, `m ∣ ℓ ^ r + 1`),
`TraceKummerField k m ℓ (2 * r)` is Serre maximal if and only if `r = 1`. -/
theorem isSerreMaximal_traceKummerField_iff {k : Type*} [Field k] [Finite k]
    {p m ℓ t r : ℕ} [Fact p.Prime] [CharP k p] (hℓ : ℓ = p ^ t) (ht : 1 ≤ t) (hr : 1 ≤ r)
    (hm : 2 ≤ m) (hm_dvd : m ∣ ℓ ^ r + 1) (hk : Nat.card k = ℓ ^ (2 * r))
    [Fact (Irreducible (traceKummerEqPoly k m ℓ (2 * r)))] :
    IsSerreMaximal k (TraceKummerField k m ℓ (2 * r)) ↔ r = 1 := by
  rw [isSerreMaximal_iff]
  have hdef := serreDefect_traceKummerField hℓ ht hr hm_dvd hk
  have hℓ2 : 2 ≤ ℓ := hℓ ▸ le_trans (Fact.out : p.Prime).two_le (Nat.le_self_pow (by omega) p)
  refine ⟨fun hmax ↦ ?_, fun hr1 ↦ ?_⟩
  · have hzero : (m - 1) * ℓ ^ r * (ℓ ^ (r - 1) - 1) * (ℓ ^ r + 1) = 0 := by omega
    by_contra hne
    have hE2 : 2 ≤ ℓ ^ (r - 1) := le_trans hℓ2 (Nat.le_self_pow (by omega) ℓ)
    have hprod_pos : 0 < (m - 1) * ℓ ^ r * (ℓ ^ (r - 1) - 1) * (ℓ ^ r + 1) :=
      Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega)
        (Nat.pos_of_ne_zero (pow_ne_zero _ (by omega)))) (by omega)) (by omega)
    omega
  · subst hr1
    simp only [Nat.sub_self, pow_zero, mul_zero, zero_mul, add_zero] at hdef
    exact hdef

section ConcreteSerreWitnesses

local instance instFactPrimeThree : Fact (Nat.Prime 3) := ⟨by decide⟩

local instance instFactIrreducibleThreeTwo (k : Type*) [Field k] :
    Fact (Irreducible (traceKummerEqPoly k 2 3 2)) :=
  ⟨irreducible_traceKummerEqPoly k (by decide) (by decide) (by decide)⟩

local instance instFactIrreducibleThreeFour (k : Type*) [Field k] :
    Fact (Irreducible (traceKummerEqPoly k 2 3 4)) :=
  ⟨irreducible_traceKummerEqPoly k (by decide) (by decide) (by decide)⟩

/-- Concrete genus witness for `(p, r) = (3, 1)` (`n = 2`): `y ^ 2 = x + x ^ 3` has genus `1`. -/
theorem genus_traceKummerField_three_one (k : Type*) [Field k] [CharP k 3] :
    genus k (TraceKummerField k 2 3 2) = 1 := by
  rw [genus_traceKummerField k (by decide : Nat.Prime 3) (dvd_refl 3)
    (by decide) (by decide) (by decide)]; decide

/-- Over `GaloisField 3 2` (`𝔽_9`), `y ^ 2 = x + x ^ 3` has `16` rational places. -/
theorem natCard_degree_one_places_traceKummerField_three_one :
    Nat.card {P : Place (GaloisField 3 2) (TraceKummerField (GaloisField 3 2) 2 3 2) //
      P.degree = 1} = 16 := by
  let _ : Fact (Irreducible (traceKummerEqPoly (GaloisField 3 2) 2 3 (2 * 1))) :=
    instFactIrreducibleThreeTwo (GaloisField 3 2)
  rw [natCard_degree_one_places_traceKummerField (p := 3) (m := 2) (t := 1) (r := 1)
    (by norm_num) le_rfl le_rfl (by decide) (GaloisField.card 3 2 (by decide))]; decide

/-- Over `GaloisField 3 2` (`𝔽_9`), `y ^ 2 = x + x ^ 3` is Serre maximal. -/
theorem isSerreMaximal_traceKummerField_three_one :
    IsSerreMaximal (GaloisField 3 2) (TraceKummerField (GaloisField 3 2) 2 3 2) := by
  let _ : Fact (Irreducible (traceKummerEqPoly (GaloisField 3 2) 2 3 (2 * 1))) :=
    instFactIrreducibleThreeTwo (GaloisField 3 2)
  exact (isSerreMaximal_traceKummerField_iff (p := 3) (m := 2) (t := 1) (r := 1)
    (by norm_num) le_rfl le_rfl (by decide) (by decide) (GaloisField.card 3 2 (by decide))).mpr rfl

/-- Concrete genus witness for `(p, r) = (3, 2)` (`n = 4`): `y ^ 2 = x + x ^ 3 + x ^ 9 + x ^ 27`
has genus `13`. -/
theorem genus_traceKummerField_three_two (k : Type*) [Field k] [CharP k 3] :
    genus k (TraceKummerField k 2 3 4) = 13 := by
  rw [genus_traceKummerField k (by decide : Nat.Prime 3) (dvd_refl 3)
    (by decide) (by decide) (by decide)]; decide

/-- Over `GaloisField 3 4` (`𝔽_{81}`), `y ^ 2 = x + x ^ 3 + x ^ 9 + x ^ 27` has `136` rational
places. -/
theorem natCard_degree_one_places_traceKummerField_three_two :
    Nat.card {P : Place (GaloisField 3 4) (TraceKummerField (GaloisField 3 4) 2 3 4) //
      P.degree = 1} = 136 := by
  let _ : Fact (Irreducible (traceKummerEqPoly (GaloisField 3 4) 2 3 (2 * 2))) :=
    instFactIrreducibleThreeFour (GaloisField 3 4)
  rw [natCard_degree_one_places_traceKummerField (p := 3) (m := 2) (t := 1) (r := 2)
    (by norm_num) le_rfl (by decide) (by decide) (GaloisField.card 3 4 (by decide))]; decide

/-- Over `GaloisField 3 4` (`𝔽_{81}`), `y ^ 2 = x + x ^ 3 + x ^ 9 + x ^ 27` is **not** Serre
maximal. -/
theorem not_isSerreMaximal_traceKummerField_three_two :
    ¬ IsSerreMaximal (GaloisField 3 4) (TraceKummerField (GaloisField 3 4) 2 3 4) := by
  let _ : Fact (Irreducible (traceKummerEqPoly (GaloisField 3 4) 2 3 (2 * 2))) :=
    instFactIrreducibleThreeFour (GaloisField 3 4)
  rw [isSerreMaximal_traceKummerField_iff (p := 3) (m := 2) (t := 1) (r := 2)
    (by norm_num) le_rfl (by decide) (by decide) (by decide)
    (GaloisField.card 3 4 (by decide))]
  decide

end ConcreteSerreWitnesses

end RationalPlacesAndSerre

/-! ### 5. Hyperelliptic regular differential basis and superspeciality at `n = 2` -/

section HyperellipticBasisAndCartier

private lemma coprime_two_odd_prime {p : ℕ} [Fact p.Prime] (hp : 2 < p) : Nat.Coprime 2 p :=
  Nat.prime_two.coprime_iff_not_dvd.mpr fun hdvd ↦ by
    rcases (Fact.out : p.Prime).eq_one_or_self_of_dvd 2 hdvd with _ | _ <;> omega

private lemma two_ne_zero_of_odd_prime (k : Type*) [Field k] {p : ℕ} [Fact p.Prime] [CharP k p]
    (hp : 2 < p) : (2 : k) ≠ 0 :=
  natCast_ne_zero_of_coprime_char_dvd k Fact.out (dvd_refl p) (coprime_two_odd_prime hp)

private lemma inv_eq_inv_pow_mul_sq_pow {K : Type*} [Field K] {u : K} (hu : u ≠ 0)
    {p g : ℕ} (hpg : p = 2 * g + 1) : u⁻¹ = (u⁻¹) ^ p * (u ^ 2) ^ g := by
  subst hpg
  rw [pow_add, pow_one, ← pow_mul, mul_comm (u⁻¹ ^ (2 * g)), mul_assoc, ← mul_pow,
    inv_mul_cancel₀ hu, one_pow, mul_one]

private lemma natCast_pow_char {R : Type*} [CommSemiring R] (p : ℕ) [Fact p.Prime] [CharP R p]
    (n : ℕ) : (n : R) ^ p = n := by
  induction n with
  | zero => rw [Nat.cast_zero, zero_pow (Fact.out : p.Prime).ne_zero]
  | succ m ih => rw [Nat.cast_succ, add_pow_char, ih, one_pow]

private lemma sum_range_two_pow {R : Type*} [Semiring R] (u : R) (p : ℕ) :
    ∑ j ∈ Finset.range 2, u ^ (p ^ j) = u + u ^ p := by
  simp [Finset.sum_range_succ]

private lemma pow_mul_binomial_pow {R : Type*} [CommSemiring R] (p : ℕ) [Fact p.Prime]
    [CharP R p] (u v : R) (g i : ℕ) :
    u ^ i * (v * (u + u ^ p) ^ g) =
      v * ∑ j ∈ Finset.range (g + 1), (((g.choose j : R) * u ^ j) ^ p * u ^ (i + (g - j))) := by
  rw [add_comm u (u ^ p), add_pow, mul_left_comm (u ^ i) v, Finset.mul_sum]
  congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [mul_pow, natCast_pow_char, ← pow_mul, mul_comm p j, pow_mul, pow_add]; ring

private lemma weilCartier_mul_pow_mul_sum {k F ι : Type*} [Field k] [PerfectField k]
    [Field F] [Algebra k F] (hF : IsFunctionField k F) (p : ℕ) [Fact p.Prime] [CharP k p]
    (z : F) (s : Finset ι) (c a : ι → F) (ω : ↥(weilDifferentialSpace k F)) :
    weilCartier p (weilDifferentialSpaceMul hF (z ^ p * ∑ j ∈ s, (c j) ^ p * a j) ω) =
      weilDifferentialSpaceMul hF z (∑ j ∈ s,
        weilDifferentialSpaceMul hF (c j)
          (weilCartier p (weilDifferentialSpaceMul hF (a j) ω))) := by
  rw [map_mul, mul_apply_eq_comp, weilCartier_weilDifferentialSpaceMul_pow,
    map_sum, LinearMap.sum_apply, map_sum]
  congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_mul, mul_apply_eq_comp, weilCartier_weilDifferentialSpaceMul_pow]

section HolomorphicBasis

variable (k : Type*) [Field k] {p n : ℕ} [Fact p.Prime] [CharP k p]
  [Fact (Irreducible (traceKummerEqPoly k 2 p n))]

omit [CharP k p] [Fact (Irreducible (traceKummerEqPoly k 2 p n))] in
private lemma natDegree_traceKummerPoly_odd_eq (hp : 2 < p) (hn : 1 ≤ n) :
    (traceKummerPoly k p n).natDegree = 2 * ((p ^ (n - 1) - 1) / 2) + 1 := by
  rw [natDegree_traceKummerPoly k (by omega) hn]
  obtain ⟨g, hg⟩ : Odd (p ^ (n - 1)) := Odd.pow ((Fact.out : p.Prime).odd_of_ne_two (by omega))
  omega

/-- **Explicit monomial basis of regular Weil differentials** `{x ^ i y⁻¹ dx}` on
`y ^ 2 = T_{p, n}(x)` for an odd prime `p` and `n ≥ 1`, obtained by specializing
`PaperLib.AlgebraicGeometry.HyperellipticCurve.hyperellipticRegularDifferentialBasis`. -/
def hyperellipticTraceBasis (hp : 2 < p) (hn : 1 ≤ n) :
    Basis (Fin ((p ^ (n - 1) - 1) / 2)) k
      ↥(weilDifferentialFiltration (0 : Divisor k (TraceKummerField k 2 p n))) :=
  let yU : (TraceKummerField k 2 p n)ˣ :=
    Units.mk0 (traceKummerGenY k 2 p n)
      (traceKummerGenY_ne_zero k (by omega) hn (coprime_two_odd_prime hp))
  PaperLib.AlgebraicGeometry.HyperellipticCurve.hyperellipticRegularDifferentialBasis
    (two_ne_zero_of_odd_prime k hp)
    (squarefree_traceKummerPoly_of_dvd_char k (dvd_refl p) hn)
    (natDegree_traceKummerPoly_odd_eq k hp hn)
    (y := yU)
    (adjoin_traceKummerGenY_eq_top k 2 p n)
    (traceKummerGenY_pow_eq_algebraMap k 2 p n)

private def hyperellipticCotraceDx (hp : 2 < p) :
    ↥(weilDifferentialSpace k (TraceKummerField k 2 p n)) :=
  let _ := isSeparable_traceKummerField k 2 p n (two_ne_zero_of_odd_prime k hp)
  weilDifferentialCotrace k (TraceKummerField k 2 p n) (IsFunctionField.ratFunc k)
    (isFunctionField_traceKummerField k 2 p n)
    ⟨ratFuncWeilDifferential k, ratFuncWeilDifferential_mem k⟩

private lemma coe_hyperellipticTraceBasis_apply (hp : 2 < p) (hn : 1 ≤ n)
    (i : Fin ((p ^ (n - 1) - 1) / 2)) :
    ((hyperellipticTraceBasis k hp hn i :
        ↥(weilDifferentialFiltration (0 : Divisor k (TraceKummerField k 2 p n)))) :
        Module.Dual k ↥(repartitionSpace k (TraceKummerField k 2 p n))) =
      (weilDifferentialSpaceMul (isFunctionField_traceKummerField k 2 p n)
        ((traceKummerGenX k 2 p n) ^ (i : ℕ) * (traceKummerGenY k 2 p n)⁻¹)
        (hyperellipticCotraceDx k (n := n) hp)).1 := by
  let _ := isSeparable_traceKummerField k 2 p n (two_ne_zero_of_odd_prime k hp)
  let hF := isFunctionField_traceKummerField k 2 p n
  let yU : (TraceKummerField k 2 p n)ˣ :=
    Units.mk0 (traceKummerGenY k 2 p n)
      (traceKummerGenY_ne_zero k (by omega) hn (coprime_two_odd_prime hp))
  have h :=
    PaperLib.AlgebraicGeometry.HyperellipticCurve.hyperellipticRegularDifferentialBasis_apply
      (two_ne_zero_of_odd_prime k hp)
      (squarefree_traceKummerPoly_of_dvd_char k (dvd_refl p) hn)
      (natDegree_traceKummerPoly_odd_eq k hp hn)
      (y := yU)
      (adjoin_traceKummerGenY_eq_top k 2 p n)
      (traceKummerGenY_pow_eq_algebraMap k 2 p n) i
  dsimp only [hyperellipticTraceBasis]
  refine h.trans ?_
  rw [coe_weilDifferentialSpaceMul_apply hF, hyperellipticCotraceDx]
  congr 1

private lemma weilCartier_pow_genX_cotrace [PerfectField k] (hp : 2 < p) (m : ℕ) :
    weilCartier p (weilDifferentialSpaceMul (isFunctionField_traceKummerField k 2 p n)
      ((traceKummerGenX k 2 p n) ^ m) (hyperellipticCotraceDx k (n := n) hp)) =
      if m % p = p - 1 then
        weilDifferentialSpaceMul (isFunctionField_traceKummerField k 2 p n)
          ((traceKummerGenX k 2 p n) ^ ((m + 1) / p - 1)) (hyperellipticCotraceDx k (n := n) hp)
      else 0 := by
  let _ := isSeparable_traceKummerField k 2 p n (two_ne_zero_of_odd_prime k hp)
  let hF := isFunctionField_traceKummerField k 2 p n
  have hp_pos : 0 < p := (Fact.out : p.Prime).pos
  have hxpow : (traceKummerGenX k 2 p n) ^ m =
      ((traceKummerGenX k 2 p n) ^ (m / p)) ^ p *
        algebraMap (RatFunc k) (TraceKummerField k 2 p n)
          ((RatFunc.X : RatFunc k) ^ (m % p)) := by
    conv_lhs => rw [← Nat.div_add_mod m p]
    rw [pow_add, mul_comm p (m / p), pow_mul, map_pow, ← traceKummerGenX_def]
  have hinner : weilCartier p (weilDifferentialSpaceMul hF
      (algebraMap (RatFunc k) (TraceKummerField k 2 p n) ((RatFunc.X : RatFunc k) ^ (m % p)))
      (hyperellipticCotraceDx k (n := n) hp)) =
      if m % p = p - 1 then hyperellipticCotraceDx k (n := n) hp else 0 := by
    let hFrat := IsFunctionField.ratFunc k
    let _ := weilDifferentialSpaceModule hFrat
    let _ := weilDifferentialSpaceModule hF
    let s : Fin p := ⟨m % p, Nat.mod_lt m hp_pos⟩
    have hsmul_F (z : TraceKummerField k 2 p n) (ω : ↥(weilDifferentialSpace k _)) :
        weilDifferentialSpaceMul hF z ω = z • ω :=
      Subtype.ext ((coe_weilDifferentialSpaceMul_apply hF z ω).trans
        (coe_weilDifferentialSpaceModule_smul hF z ω).symm)
    have hsmul_rat (z : RatFunc k) (ω : ↥(weilDifferentialSpace k (RatFunc k))) :
        z • ω = weilDifferentialSpaceMul hFrat z ω :=
      Subtype.ext ((coe_weilDifferentialSpaceModule_smul hFrat z ω).trans
        (coe_weilDifferentialSpaceMul_apply hFrat z ω).symm)
    change weilCartier p (weilDifferentialSpaceMul hF
        (algebraMap (RatFunc k) (TraceKummerField k 2 p n) ((RatFunc.X : RatFunc k) ^ (s : ℕ)))
        (hyperellipticCotraceDx k (n := n) hp)) =
      if (s : ℕ) = p - 1 then hyperellipticCotraceDx k (n := n) hp else 0
    rw [hyperellipticCotraceDx, hsmul_F, ← weilDifferentialCotrace_smul hFrat hF,
      weilCartier_weilDifferentialCotrace hFrat hF, hsmul_rat,
      weilCartier_pow_X_ratFuncWeilDifferential]
    split_ifs <;> simp
  rw [hxpow, map_mul, mul_apply_eq_comp, weilCartier_weilDifferentialSpaceMul_pow, hinner]
  split_ifs with hmod
  · have hm1 : m + 1 = p * (m / p + 1) := by
      have := Nat.sub_add_cancel hp_pos; nlinarith [Nat.div_add_mod m p]
    congr 2; rw [hm1, Nat.mul_div_right _ hp_pos, Nat.add_sub_cancel]
  · rw [map_zero]

end HolomorphicBasis

section SuperspecialTwo

/-- **Unconditional superspeciality at `n = 2`**: for every odd prime `p` and every perfect field
`k` of characteristic `p`, the regular Cartier operator vanishes identically on
`TraceKummerField k 2 p 2` (`y ^ 2 = x + x ^ p`). -/
theorem regularCartier_traceKummerField_two_two (k : Type*) [Field k] [PerfectField k]
    {p : ℕ} [Fact p.Prime] [CharP k p] (hp : 2 < p)
    [Fact (Irreducible (traceKummerEqPoly k 2 p 2))] :
    regularCartier (k := k) (F := TraceKummerField k 2 p 2) p = 0 := by
  let _ : CharP (TraceKummerField k 2 p 2) p := charP_of_injective_algebraMap' k p
  let hF := isFunctionField_traceKummerField k 2 p 2
  set x := traceKummerGenX k 2 p 2
  set y := traceKummerGenY k 2 p 2
  have hy0 : y ≠ 0 := traceKummerGenY_ne_zero k (by omega) (by omega) (coprime_two_odd_prime hp)
  obtain ⟨g, hpg⟩ : Odd p := (Fact.out : p.Prime).odd_of_ne_two (by omega)
  have hy_inv : y⁻¹ = (y⁻¹) ^ p * (y ^ 2) ^ g := inv_eq_inv_pow_mul_sq_pow hy0 hpg
  have hy2 : y ^ 2 = x + x ^ p := by
    rw [show y = traceKummerGenY k 2 p 2 from rfl, traceKummerGenY_pow_eq, aeval_traceKummerPoly,
      show traceKummerGenX k 2 p 2 = x from rfl, sum_range_two_pow]
  generalize hb : hyperellipticTraceBasis k (n := 2) hp (by omega) = b
  have hCb : ∀ i : Fin ((p ^ (2 - 1) - 1) / 2), regularCartier p (b i) = 0 := fun i ↦ by
    have hi_lt : (i : ℕ) < g := by
      have hi := i.isLt; simp only [Nat.reduceSub, pow_one] at hi; omega
    apply Subtype.ext
    rw [ZeroMemClass.coe_zero, ← coe_weilCartier_of_mem_zero]
    have hω : (⟨(b i).1, weilDifferentialFiltration_le_weilDifferentialSpace 0 (b i).2⟩ :
        ↥(weilDifferentialSpace k (TraceKummerField k 2 p 2))) =
        weilDifferentialSpaceMul hF (x ^ (i : ℕ) * y⁻¹) (hyperellipticCotraceDx k (n := 2) hp) :=
      Subtype.ext (by rw [← hb]; exact coe_hyperellipticTraceBasis_apply k (n := 2) hp (by omega) i)
    have hexp : x ^ (i : ℕ) * y⁻¹ =
        (y⁻¹) ^ p * ∑ j ∈ Finset.range (g + 1),
          (((g.choose j : TraceKummerField k 2 p 2) * x ^ j) ^ p * x ^ ((i : ℕ) + (g - j))) :=
      (congrArg (x ^ (i : ℕ) * ·) (hy_inv.trans (congrArg ((y⁻¹) ^ p * · ^ g) hy2))).trans
        (pow_mul_binomial_pow p x ((y⁻¹) ^ p) g (i : ℕ))
    rw [hω, hexp, weilCartier_mul_pow_mul_sum]
    have hsum0 : ∑ j ∈ Finset.range (g + 1),
        weilDifferentialSpaceMul hF ((g.choose j : TraceKummerField k 2 p 2) * x ^ j)
          (weilCartier p (weilDifferentialSpaceMul hF (x ^ ((i : ℕ) + (g - j)))
            (hyperellipticCotraceDx k (n := 2) hp))) = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      rw [Finset.mem_range] at hj
      have hmod_ne : ((i : ℕ) + (g - j)) % p ≠ p - 1 := by
        rw [Nat.mod_eq_of_lt (by omega)]; omega
      rw [weilCartier_pow_genX_cotrace, ite_eq_right_iff.mpr (fun h ↦ (hmod_ne h).elim), map_zero]
    rw [hsum0, map_zero, ZeroMemClass.coe_zero]
  refine LinearMap.ext fun ω ↦ ?_
  rw [← b.sum_repr ω, map_sum, LinearMap.zero_apply]
  exact Finset.sum_eq_zero fun i _ ↦ by rw [map_smulₛₗ, hCb i, smul_zero]

/-- **Unconditional `a`-number at `n = 2`**: for every odd prime `p` and every perfect field `k`
of characteristic `p`, `aNumber k (TraceKummerField k 2 p 2) p = (p - 1) / 2`. -/
theorem aNumber_traceKummerField_two_two (k : Type*) [Field k] [PerfectField k]
    {p : ℕ} [Fact p.Prime] [CharP k p] (hp : 2 < p)
    [Fact (Irreducible (traceKummerEqPoly k 2 p 2))] :
    aNumber k (TraceKummerField k 2 p 2) p = (p - 1) / 2 := by
  have hcop := coprime_two_odd_prime hp
  have h2ne := two_ne_zero_of_odd_prime k hp
  let _ := isSeparable_traceKummerField k 2 p 2 h2ne
  have ha := (aNumber_eq_genus_iff (isFunctionField_traceKummerField k 2 p 2)
    (isIntegrallyClosedIn_traceKummerField k h2ne (by omega) (by omega) hcop) p).mpr
    (regularCartier_traceKummerField_two_two k hp)
  rw [ha, genus_traceKummerField k Fact.out (dvd_refl p) (by omega) (by omega) hcop]; simp

end SuperspecialTwo
end HyperellipticBasisAndCartier
end PaperLib.FunctionField
