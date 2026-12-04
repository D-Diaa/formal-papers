/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Algebra.Rat
public import Mathlib.Algebra.Polynomial.Sturm.Sequence
public import Mathlib.Algebra.Squarefree.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.List.SignVariations
public import Mathlib.RingTheory.Algebraic.Defs
public import Mathlib.RingTheory.Polynomial.Content

import PaperLib.Logic.Denumerable.CantorFueterPolya.DenumerableBijections
import Mathlib.Data.Rat.Denumerable
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.Topology.Algebra.Polynomial
import TauCeti.Algebra.Polynomial.Squarefree
import TauCeti.Algebra.Polynomial.Sturm.GCD
import TauCeti.Algebra.Polynomial.Sturm.Tarski
import TauCeti.Algebra.Polynomial.Sturm.Variation

/-!
# Height-Stratified `ℤ[X]` Denumerability and Real Algebraic Numbers via Sturm Isolation

This module develops a height-stratified enumeration of `Polynomial ℤ` and an effective
enumeration of the real algebraic numbers `{x : ℝ // IsAlgebraic ℚ x}` via canonical isolating
intervals on primitive squarefree integer polynomials and Sturm's root-counting theorem.

## Main definitions

- `PaperLib.Logic.Denumerable.intPolyHeight`,
  `PaperLib.Logic.Denumerable.intPolyHeightShellLE`,
  `PaperLib.Logic.Denumerable.intPolyHeightShell`: polynomial height
  `p.natDegree + ∑ i ∈ p.support, (p.coeff i).natAbs` and its bounded and exact finite shells.
- `PaperLib.Logic.Denumerable.intPolyHeightEquivNat`,
  `PaperLib.Logic.Denumerable.intPolyHeightDenumerable`: height-stratified bijection
  `Polynomial ℤ ≃ ℕ` and induced `Denumerable` structure.
- `PaperLib.Logic.Denumerable.RealAlgIsolating`,
  `PaperLib.Logic.Denumerable.RealAlgIsolating.realRoot`: canonical rational isolating intervals
  on primitive squarefree integer polynomials with positive leading coefficient and the unique
  isolated real algebraic root.
- `PaperLib.Logic.Denumerable.sturmSignVariations`: number of sign variations of the Sturm
  remainder sequence of `(p, p')` evaluated at `x : ℚ`.
- `PaperLib.Logic.Denumerable.RealAlgIsolating.sqrtTwo`,
  `PaperLib.Logic.Denumerable.RealAlgIsolating.goldenRatio`: canonical isolating intervals for
  `√2` and the golden ratio `φ`.
- `PaperLib.Logic.Denumerable.denumerableRealAlgIsolating`,
  `PaperLib.Logic.Denumerable.denumerableRealAlgebraic`: explicit `Denumerable` structures on
  `RealAlgIsolating` and `{x : ℝ // IsAlgebraic ℚ x}`.

## Main results

- `PaperLib.Logic.Denumerable.mem_intPolyHeightShellLE_iff`,
  `PaperLib.Logic.Denumerable.mem_intPolyHeightShell_iff`,
  `PaperLib.Logic.Denumerable.intPolyHeight_finite`: shell characterizations and finiteness of
  height-bounded integer polynomials.
- `PaperLib.Logic.Denumerable.intPolyHeight_equiv_symm_mono`,
  `PaperLib.Logic.Denumerable.intPolyHeightEquivNat_lt_of_height_lt`: monotonicity of polynomial
  height along the stratified enumeration.
- `PaperLib.Logic.Denumerable.RealAlgIsolating.exists_unique_root`,
  `PaperLib.Logic.Denumerable.RealAlgIsolating.realRoot_spec`,
  `PaperLib.Logic.Denumerable.RealAlgIsolating.exists_isolating_of_isAlgebraic`: existence,
  uniqueness, and completeness of canonical isolating intervals for real algebraic numbers.
- `PaperLib.Logic.Denumerable.sturmSignVariations_sub_eq_card_roots`,
  `PaperLib.Logic.Denumerable.sturmSignVariations_le_of_lt`,
  `PaperLib.Logic.Denumerable.sturm_squarefree_map_rat`,
  `PaperLib.Logic.Denumerable.sturm_squarefree_last_isUnit`,
  `PaperLib.Logic.Denumerable.sturmSignVariations_drop_eq_one_of_RealAlgIsolating`: Sturm's
  root-counting theorem, squarefree terminal-unit behavior, and unit variation drop on isolating
  intervals.
- `PaperLib.Logic.Denumerable.infinite_realAlgIsolating`,
  `PaperLib.Logic.Denumerable.infinite_realAlgebraic`,
  `PaperLib.Logic.Denumerable.realAlgebraicNumbers_sturmIsolating_denum`: infinitude of
  isolating intervals and real algebraic numbers, and combined summary of height-stratified `ℤ[X]`
  denumerability, Sturm isolation, concrete `√2` and `φ` evaluations, and denumerability of the
  real algebraic numbers.

## References

* [S. Basu, R. Pollack, and M.-F. Roy, *Algorithms in Real Algebraic Geometry*][basu2006]
  (2006), 2nd ed., Springer-Verlag, Ch. 2 & Ch. 10, ISBN 978-3-540-33098-1,
  doi:10.1007/3-540-33099-2.
* [H. B. Enderton, *Elements of Set Theory*][enderton_1977] (1977), Academic Press, Ch. 6,
  ISBN 978-0-12-238440-0.

## Tags

real algebraic numbers, Sturm's theorem, isolating intervals, polynomial height, denumerable
-/

namespace PaperLib.Logic.Denumerable

public section

/-! ## Height-Stratified `ℤ[X]` Denumerability -/

/-- Height of an integer polynomial: degree plus $\ell_1$ norm of coefficients. -/
def intPolyHeight (p : Polynomial ℤ) : ℕ :=
  p.natDegree + ∑ i ∈ p.support, (p.coeff i).natAbs

/-- Definitional formula for `intPolyHeight`. -/
theorem intPolyHeight_def (p : Polynomial ℤ) :
    intPolyHeight p = p.natDegree + ∑ i ∈ p.support, (p.coeff i).natAbs := by
  rfl

/-- The height of the zero polynomial is `0`. -/
@[simp]
theorem intPolyHeight_zero : intPolyHeight 0 = 0 := by
  simp [intPolyHeight]

/-- Height of a constant integer polynomial `Polynomial.C c` equals `c.natAbs`. -/
theorem intPolyHeight_C (c : ℤ) : intPolyHeight (Polynomial.C c) = c.natAbs := by
  by_cases hc : c = 0
  · simp [hc]
  · rw [intPolyHeight, Polynomial.natDegree_C, zero_add, Polynomial.support_C hc,
      Finset.sum_singleton, Polynomial.coeff_C_zero]

/-- Negating an integer polynomial preserves its height. -/
@[simp]
theorem intPolyHeight_neg (p : Polynomial ℤ) : intPolyHeight (-p) = intPolyHeight p := by
  simp [intPolyHeight]

/-- The degree of an integer polynomial is bounded by its height. -/
theorem natDegree_le_intPolyHeight (p : Polynomial ℤ) : p.natDegree ≤ intPolyHeight p :=
  Nat.le_add_right _ _

/-- Every coefficient magnitude `(p.coeff i).natAbs` is bounded by `intPolyHeight p`. -/
theorem coeff_natAbs_le_intPolyHeight (p : Polynomial ℤ) (i : ℕ) :
    (p.coeff i).natAbs ≤ intPolyHeight p := by
  have hsum : (p.coeff i).natAbs ≤ ∑ j ∈ p.support, (p.coeff j).natAbs := by
    by_cases hi : i ∈ p.support
    · exact Finset.single_le_sum (f := fun j ↦ (p.coeff j).natAbs) (fun _ _ ↦ Nat.zero_le _) hi
    · rw [Polynomial.notMem_support_iff.mp hi]
      simp
  exact hsum.trans (Nat.le_add_left _ _)

private noncomputable def intPolyFromFun (H : ℕ) (f : Fin (H + 1) → ℤ) : Polynomial ℤ :=
  ∑ i : Fin (H + 1), Polynomial.monomial i.1 (f i)

/-- Explicit finite set of integer polynomials with `intPolyHeight p ≤ H`. -/
noncomputable def intPolyHeightShellLE (H : ℕ) : Finset (Polynomial ℤ) := by
  classical
  exact ((Fintype.piFinset (fun _ : Fin (H + 1) ↦ Finset.Icc (-↑H : ℤ) (↑H : ℤ))).image
    (intPolyFromFun H)).filter (fun p ↦ intPolyHeight p ≤ H)

/-- Membership in `intPolyHeightShellLE H` characterizes `intPolyHeight p ≤ H`. -/
@[simp]
theorem mem_intPolyHeightShellLE_iff (H : ℕ) (p : Polynomial ℤ) :
    p ∈ intPolyHeightShellLE H ↔ intPolyHeight p ≤ H := by
  classical
  simp only [intPolyHeightShellLE, Finset.mem_filter, Finset.mem_image, Fintype.mem_piFinset,
    Finset.mem_Icc]
  refine ⟨fun ⟨_, hp⟩ ↦ hp, fun hp ↦ ⟨⟨fun i ↦ p.coeff i.1, fun i ↦ ?_, ?_⟩, hp⟩⟩
  · dsimp only
    have hcoeff : (p.coeff i.1).natAbs ≤ H := (coeff_natAbs_le_intPolyHeight p i.1).trans hp
    omega
  · have hdeg : p.natDegree ≤ H := (natDegree_le_intPolyHeight p).trans hp
    ext k
    rw [intPolyFromFun, ← Polynomial.lcoeff_apply, map_sum]
    simp only [Polynomial.lcoeff_apply, Polynomial.coeff_monomial, Finsupp.single_apply]
    by_cases hk : k < H + 1
    · rw [Finset.sum_eq_single ⟨k, hk⟩]
      · simp
      · intro j _ hjk
        exact ite_eq_right_iff.mpr fun h ↦ absurd (Fin.ext h) hjk
      · intro h
        exact absurd (Finset.mem_univ _) h
    · rw [Finset.sum_eq_zero fun j _ ↦ ite_eq_right_iff.mpr fun h ↦ by omega]
      exact (Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)).symm

/-- Finiteness of integer polynomial height shells `{p : Polynomial ℤ | intPolyHeight p ≤ H}`. -/
theorem intPolyHeight_finite (H : ℕ) :
    ({p : Polynomial ℤ | intPolyHeight p ≤ H}).Finite := by
  have heq : {p : Polynomial ℤ | intPolyHeight p ≤ H} = (intPolyHeightShellLE H : Set _) := by
    ext p
    simp
  rw [heq]
  exact (intPolyHeightShellLE H).finite_toSet

/-- Exact shell of integer polynomials of height `H`. -/
noncomputable def intPolyHeightShell (H : ℕ) : Finset (Polynomial ℤ) :=
  (intPolyHeightShellLE H).filter (fun p ↦ intPolyHeight p = H)

/-- Membership in `intPolyHeightShell H` characterizes `intPolyHeight p = H`. -/
@[simp]
theorem mem_intPolyHeightShell_iff (H : ℕ) (p : Polynomial ℤ) :
    p ∈ intPolyHeightShell H ↔ intPolyHeight p = H :=
  ⟨fun h ↦ (Finset.mem_filter.mp h).2,
    fun h ↦ Finset.mem_filter.mpr ⟨(mem_intPolyHeightShellLE_iff H p).mpr h.le, h⟩⟩

private noncomputable def intPolyOrder (p q : Polynomial ℤ) : Prop :=
  Logic.ArithmeticCodingDenumerable.polynomialEquivNat p ≤
    Logic.ArithmeticCodingDenumerable.polynomialEquivNat q

private noncomputable instance instDecRelIntPolyOrder : DecidableRel intPolyOrder :=
  fun p q ↦ inferInstanceAs (Decidable
    (Logic.ArithmeticCodingDenumerable.polynomialEquivNat p ≤
      Logic.ArithmeticCodingDenumerable.polynomialEquivNat q))

private instance instIsTransIntPolyOrder : IsTrans (Polynomial ℤ) intPolyOrder :=
  ⟨fun _ _ _ ↦ Nat.le_trans⟩

private instance instAntisymmIntPolyOrder : Std.Antisymm intPolyOrder :=
  ⟨fun _ _ h₁ h₂ ↦ Logic.ArithmeticCodingDenumerable.polynomialEquivNat.injective
    (Nat.le_antisymm h₁ h₂)⟩

private instance instTotalIntPolyOrder : Std.Total intPolyOrder :=
  ⟨fun _ _ ↦ Nat.le_total _ _⟩

private noncomputable def intPolyHeightList (H : ℕ) : List (Polynomial ℤ) :=
  (intPolyHeightShell H).sort intPolyOrder

private noncomputable def intPolyHeightOffset (H : ℕ) : ℕ :=
  ∑ h ∈ Finset.range H, (intPolyHeightList h).length

private lemma intPolyHeightOffset_succ (H : ℕ) :
    intPolyHeightOffset (H + 1) = intPolyHeightOffset H + (intPolyHeightList H).length := by
  simp [intPolyHeightOffset, Finset.sum_range_succ]

private lemma intPolyHeightOffset_mono {a b : ℕ} (hab : a ≤ b) :
    intPolyHeightOffset a ≤ intPolyHeightOffset b :=
  Finset.sum_le_sum_of_subset (Finset.range_mono hab)

private lemma le_intPolyHeightOffset (H : ℕ) : H ≤ intPolyHeightOffset H := by
  induction H with
  | zero => simp [intPolyHeightOffset]
  | succ H ih =>
    rw [intPolyHeightOffset_succ]
    have hmem : Polynomial.C (H : ℤ) ∈ intPolyHeightShell H := by
      rw [mem_intPolyHeightShell_iff, intPolyHeight_C, Int.natAbs_natCast]
    have hmemL : Polynomial.C (H : ℤ) ∈ intPolyHeightList H := by
      rw [intPolyHeightList, Finset.mem_sort]
      exact hmem
    have hpos : 0 < (intPolyHeightList H).length := List.length_pos_of_mem hmemL
    omega

private noncomputable def intPolyFindShell (n : ℕ) : ℕ :=
  Nat.findGreatest (fun H ↦ intPolyHeightOffset H ≤ n) n

private lemma intPolyFindShell_spec (n : ℕ) :
    intPolyHeightOffset (intPolyFindShell n) ≤ n ∧
      n < intPolyHeightOffset (intPolyFindShell n + 1) := by
  have hle : intPolyHeightOffset (intPolyFindShell n) ≤ n :=
    Nat.findGreatest_spec (P := fun H ↦ intPolyHeightOffset H ≤ n) (Nat.zero_le n)
      (by simp [intPolyHeightOffset])
  refine ⟨hle, ?_⟩
  by_contra hnot
  rcases eq_or_lt_of_le (show intPolyFindShell n ≤ n from Nat.findGreatest_le n) with heq | hlt
  · have hgrow := le_intPolyHeightOffset (n + 1)
    rw [heq] at hnot
    omega
  · have hle' : intPolyFindShell n + 1 ≤ intPolyFindShell n :=
      Nat.le_findGreatest (P := fun H ↦ intPolyHeightOffset H ≤ n)
        (show intPolyFindShell n + 1 ≤ n by omega) (by omega)
    omega

private lemma intPolyFindShell_unique {H n : ℕ} (h₁ : intPolyHeightOffset H ≤ n)
    (h₂ : n < intPolyHeightOffset (H + 1)) : intPolyFindShell n = H := by
  have hs := intPolyFindShell_spec n
  rcases lt_trichotomy (intPolyFindShell n) H with hlt | heq | hgt
  · have hmono := intPolyHeightOffset_mono (show intPolyFindShell n + 1 ≤ H by omega)
    omega
  · exact heq
  · have hmono := intPolyHeightOffset_mono (show H + 1 ≤ intPolyFindShell n by omega)
    omega

private noncomputable def intPolyDecode (n : ℕ) : Polynomial ℤ :=
  (intPolyHeightList (intPolyFindShell n)).getD (n - intPolyHeightOffset (intPolyFindShell n)) 0

private lemma intPolyDecode_sub_lt (n : ℕ) :
    n - intPolyHeightOffset (intPolyFindShell n) <
      (intPolyHeightList (intPolyFindShell n)).length := by
  have h1 := (intPolyFindShell_spec n).1
  have h2 := (intPolyFindShell_spec n).2
  rw [intPolyHeightOffset_succ] at h2
  omega

private lemma intPolyDecode_spec (n : ℕ) :
    intPolyDecode n =
      (intPolyHeightList (intPolyFindShell n))[n - intPolyHeightOffset (intPolyFindShell n)]'(
        intPolyDecode_sub_lt n) ∧ intPolyHeight (intPolyDecode n) = intPolyFindShell n := by
  have hget : intPolyDecode n = (intPolyHeightList (intPolyFindShell n))[
      n - intPolyHeightOffset (intPolyFindShell n)]'(intPolyDecode_sub_lt n) := by
    rw [intPolyDecode, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (intPolyDecode_sub_lt n), Option.getD_some]
  refine ⟨hget, ?_⟩
  rw [hget]
  exact (mem_intPolyHeightShell_iff _ _).mp ((Finset.mem_sort intPolyOrder).mp
    (List.getElem_mem (intPolyDecode_sub_lt n)))

private noncomputable def intPolyEncode (p : Polynomial ℤ) : ℕ := by
  classical
  exact intPolyHeightOffset (intPolyHeight p) + (intPolyHeightList (intPolyHeight p)).idxOf p

/-- Height-stratified bijection `Polynomial ℤ ≃ ℕ` ordering by nondecreasing `intPolyHeight`. -/
noncomputable def intPolyHeightEquivNat : Polynomial ℤ ≃ ℕ where
  toFun := intPolyEncode
  invFun := intPolyDecode
  left_inv p := by
    classical
    have hidx : (intPolyHeightList (intPolyHeight p)).idxOf p <
        (intPolyHeightList (intPolyHeight p)).length :=
      List.idxOf_lt_length_of_mem (by simp [intPolyHeightList])
    have hfind : intPolyFindShell (intPolyEncode p) = intPolyHeight p :=
      intPolyFindShell_unique (by simp [intPolyEncode])
        (by rw [intPolyHeightOffset_succ]; simp only [intPolyEncode]; omega)
    rw [intPolyDecode, hfind]
    simp only [intPolyEncode, Nat.add_sub_cancel_left, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hidx, Option.getD_some, List.getElem_idxOf]
  right_inv n := by
    classical
    have hsub := intPolyDecode_sub_lt n
    have hnodup : (intPolyHeightList (intPolyFindShell n)).Nodup := by simp [intPolyHeightList]
    have hlt := List.idxOf_lt_length_of_mem (List.getElem_mem hsub)
    have hidx_eq := (hnodup.getElem_inj_iff (hi := hlt) (hj := hsub)).mp (List.getElem_idxOf hlt)
    simp only [intPolyEncode, (intPolyDecode_spec n).2]
    rw [(intPolyDecode_spec n).1, hidx_eq]
    have hle := (intPolyFindShell_spec n).1
    omega

/-- Explicit height-stratified `Denumerable (Polynomial ℤ)` instance structure. -/
@[instance_reducible]
noncomputable def intPolyHeightDenumerable : Denumerable (Polynomial ℤ) :=
  Denumerable.mk' intPolyHeightEquivNat

/-- Encoding map of `intPolyHeightDenumerable`. -/
theorem intPolyHeightDenumerable_encode (p : Polynomial ℤ) :
    @Encodable.encode _ intPolyHeightDenumerable.toEncodable p = intPolyHeightEquivNat p := by
  rfl

/-- Decoding map of `intPolyHeightDenumerable`. -/
theorem intPolyHeightDenumerable_ofNat (n : ℕ) :
    @Denumerable.ofNat _ intPolyHeightDenumerable n = intPolyHeightEquivNat.symm n := by
  rfl

/-- Height monotonicity of `intPolyHeightEquivNat.symm`. -/
theorem intPolyHeight_equiv_symm_mono {m n : ℕ} (hmn : m ≤ n) :
    intPolyHeight (intPolyHeightEquivNat.symm m) ≤
      intPolyHeight (intPolyHeightEquivNat.symm n) := by
  change intPolyHeight (intPolyDecode m) ≤ intPolyHeight (intPolyDecode n)
  rw [(intPolyDecode_spec m).2, (intPolyDecode_spec n).2]
  by_contra hlt
  have hmono := intPolyHeightOffset_mono (show intPolyFindShell n + 1 ≤ intPolyFindShell m by omega)
  have h2 := (intPolyFindShell_spec n).2
  have h1 := (intPolyFindShell_spec m).1
  omega

/-- Strict height increase forces strictly larger code under `intPolyHeightEquivNat`. -/
theorem intPolyHeightEquivNat_lt_of_height_lt {p q : Polynomial ℤ}
    (hpq : intPolyHeight p < intPolyHeight q) :
    intPolyHeightEquivNat p < intPolyHeightEquivNat q := by
  by_contra hle
  have hmono := intPolyHeight_equiv_symm_mono (Nat.not_lt.mp hle)
  simp only [Equiv.symm_apply_apply] at hmono
  omega

/-! ## Real Algebraic Numbers via Isolating Intervals and Sturm's Theorem -/

/-- Canonical isolating interval for a real algebraic number via a primitive squarefree integer
polynomial of positive degree and positive leading coefficient. -/
structure RealAlgIsolating where
  /-- The primitive squarefree integer polynomial with positive leading coefficient. -/
  poly : Polynomial ℤ
  /-- Lower rational endpoint of the isolating interval. -/
  lo : ℚ
  /-- Upper rational endpoint of the isolating interval. -/
  hi : ℚ
  /-- Primitivity of the integer polynomial `poly`. -/
  hPrim : poly.IsPrimitive
  /-- Squarefreeness of `poly` over `ℤ`. -/
  hSqFree : Squarefree poly
  /-- Positivity of the leading coefficient of `poly`. -/
  hLeadPos : 0 < poly.leadingCoeff
  /-- Positive-degree condition `1 ≤ poly.natDegree`. -/
  hDegPos : 1 ≤ poly.natDegree
  /-- Strict ordering `lo < hi` of the rational interval endpoints. -/
  hLt : lo < hi
  /-- Opposite real signs of `poly` evaluated at `lo` and `hi`. -/
  hSign : Polynomial.eval (lo : ℝ) (poly.map (Int.castRingHom ℝ)) *
          Polynomial.eval (hi : ℝ) (poly.map (Int.castRingHom ℝ)) < 0
  /-- Uniqueness of any real root of `poly` lying in the closed interval `[lo, hi]`. -/
  hUnique : ∀ x y : ℝ, (lo : ℝ) ≤ x → x ≤ (hi : ℝ) → (lo : ℝ) ≤ y → y ≤ (hi : ℝ) →
            Polynomial.aeval x poly = 0 → Polynomial.aeval y poly = 0 → x = y

/-- Extensionality for `RealAlgIsolating`: two isolating intervals with identical polynomial and
endpoints are equal. -/
@[ext]
theorem RealAlgIsolating.ext {r₁ r₂ : RealAlgIsolating}
    (hp : r₁.poly = r₂.poly) (hl : r₁.lo = r₂.lo) (hh : r₁.hi = r₂.hi) : r₁ = r₂ := by
  cases r₁
  cases r₂
  simp only [mk.injEq]
  exact ⟨hp, hl, hh⟩

private lemma aeval_intPoly_eq_eval_map (x : ℝ) (p : Polynomial ℤ) :
    Polynomial.aeval x p = Polynomial.eval x (p.map (Int.castRingHom ℝ)) := by
  rw [Polynomial.aeval_def, Polynomial.eval_map]
  rfl

private lemma ratCast_comp_intCast_real :
    (algebraMap ℚ ℝ).comp (Int.castRingHom ℚ) = Int.castRingHom ℝ := by
  ext
  simp

/-- IVT existence and uniqueness of the root isolated by `r : RealAlgIsolating`. -/
theorem RealAlgIsolating.exists_unique_root (r : RealAlgIsolating) :
    ∃! x : ℝ, (r.lo : ℝ) ≤ x ∧ x ≤ (r.hi : ℝ) ∧ Polynomial.aeval x r.poly = 0 := by
  set P : Polynomial ℝ := r.poly.map (Int.castRingHom ℝ)
  have hle : (r.lo : ℝ) ≤ (r.hi : ℝ) := by exact_mod_cast r.hLt.le
  have hex : ∃ x ∈ Set.Icc (r.lo : ℝ) (r.hi : ℝ), P.eval x = 0 := by
    rcases mul_neg_iff.mp r.hSign with ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩
    · exact intermediate_value_Icc' hle P.continuous.continuousOn ⟨hhi.le, hlo.le⟩
    · exact intermediate_value_Icc hle P.continuous.continuousOn ⟨hlo.le, hhi.le⟩
  rcases hex with ⟨x, ⟨hxlo, hxhi⟩, hPx⟩
  exact ⟨x, ⟨hxlo, hxhi, by rwa [aeval_intPoly_eq_eval_map]⟩, fun y ⟨hylo, hyhi, hPy⟩ ↦
    r.hUnique y x hylo hyhi hxlo hxhi hPy (by rwa [aeval_intPoly_eq_eval_map])⟩

/-- The unique real algebraic root isolated by `r : RealAlgIsolating`. -/
noncomputable def RealAlgIsolating.realRoot (r : RealAlgIsolating) : ℝ :=
  Classical.choose (RealAlgIsolating.exists_unique_root r)

/-- Strict interval containment, vanishing, and `ℚ`-algebraicity of `r.realRoot`. -/
theorem RealAlgIsolating.realRoot_spec (r : RealAlgIsolating) :
    (r.lo : ℝ) < r.realRoot ∧ r.realRoot < (r.hi : ℝ) ∧
      Polynomial.aeval r.realRoot r.poly = 0 ∧ IsAlgebraic ℚ r.realRoot := by
  have hs := (Classical.choose_spec (RealAlgIsolating.exists_unique_root r)).1
  have hQ : Polynomial.aeval r.realRoot (r.poly.map (Int.castRingHom ℚ)) = 0 := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_map, ratCast_comp_intCast_real,
      ← Polynomial.eval_map, ← aeval_intPoly_eq_eval_map]
    exact hs.2.2
  refine ⟨lt_of_le_of_ne hs.1 fun h ↦ lt_irrefl 0 ?_,
    lt_of_le_of_ne hs.2.1 fun h ↦ lt_irrefl 0 ?_,
    hs.2.2, ⟨r.poly.map (Int.castRingHom ℚ),
      (Polynomial.map_ne_zero_iff Int.cast_injective).mpr r.hPrim.ne_zero, hQ⟩⟩
  · have h0 : Polynomial.eval (r.lo : ℝ) (r.poly.map (Int.castRingHom ℝ)) = 0 := by
      rw [h, ← aeval_intPoly_eq_eval_map]
      exact hs.2.2
    simpa [h0] using r.hSign
  · have h0 : Polynomial.eval (r.hi : ℝ) (r.poly.map (Int.castRingHom ℝ)) = 0 := by
      rw [← h, ← aeval_intPoly_eq_eval_map]
      exact hs.2.2
    simpa [h0] using r.hSign

/-- Lower endpoint strict inequality `(r.lo : ℝ) < r.realRoot`. -/
theorem RealAlgIsolating.lo_lt_realRoot (r : RealAlgIsolating) : (r.lo : ℝ) < r.realRoot :=
  r.realRoot_spec.1

/-- Upper endpoint strict inequality `r.realRoot < (r.hi : ℝ)`. -/
theorem RealAlgIsolating.realRoot_lt_hi (r : RealAlgIsolating) : r.realRoot < (r.hi : ℝ) :=
  r.realRoot_spec.2.1

/-- The isolated root `r.realRoot` is a root of `r.poly`. -/
theorem RealAlgIsolating.aeval_realRoot (r : RealAlgIsolating) :
    Polynomial.aeval r.realRoot r.poly = 0 :=
  r.realRoot_spec.2.2.1

/-- The isolated root `r.realRoot` is algebraic over `ℚ`. -/
theorem RealAlgIsolating.isAlgebraic_realRoot (r : RealAlgIsolating) : IsAlgebraic ℚ r.realRoot :=
  r.realRoot_spec.2.2.2

/-- Any root of `r.poly` in `[r.lo, r.hi]` equals `r.realRoot`. -/
theorem RealAlgIsolating.realRoot_eq_of_mem_Icc (r : RealAlgIsolating) {x : ℝ}
    (hlo : (r.lo : ℝ) ≤ x) (hhi : x ≤ (r.hi : ℝ)) (hx : Polynomial.aeval x r.poly = 0) :
    x = r.realRoot :=
  (Classical.choose_spec (RealAlgIsolating.exists_unique_root r)).2 x ⟨hlo, hhi, hx⟩

private lemma exists_prim_int_poly_of_rat {q : Polynomial ℚ} (hq : q ≠ 0) :
    ∃ (p : Polynomial ℤ) (c : ℚ), p.IsPrimitive ∧ 0 < p.leadingCoeff ∧ c ≠ 0 ∧
      p.map (Int.castRingHom ℚ) = Polynomial.C c * q := by
  -- Step 1: Clear denominators across coefficients of `q` using `D = ∏ (coeff i).den`.
  set D : ℕ := ∏ i ∈ Finset.range (q.natDegree + 1), (q.coeff i).den
  have hD_ne : (D : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Finset.prod_pos fun i _ ↦ (q.coeff i).den_pos).ne'
  set qZ : Polynomial ℤ := ∑ i ∈ Finset.range (q.natDegree + 1),
    Polynomial.monomial i ((q.coeff i).num * ((D / (q.coeff i).den : ℕ) : ℤ))
  have hqZ_map : qZ.map (Int.castRingHom ℚ) = Polynomial.C (D : ℚ) * q := by
    ext k
    rw [Polynomial.coeff_map, eq_intCast, Polynomial.coeff_C_mul]
    rw [show qZ.coeff k = ∑ i ∈ Finset.range (q.natDegree + 1),
        (Polynomial.monomial i ((q.coeff i).num * ((D / (q.coeff i).den : ℕ) : ℤ))).coeff k by
      rw [← Polynomial.lcoeff_apply, map_sum]
      rfl]
    by_cases hk : k ∈ Finset.range (q.natDegree + 1)
    · rw [Finset.sum_eq_single k]
      · have hdvd : (q.coeff k).den ∣ D := Finset.dvd_prod_of_mem _ hk
        have hdiv : ((D / (q.coeff k).den : ℕ) : ℚ) = (D : ℚ) / (q.coeff k).den :=
          Nat.cast_div hdvd (Nat.cast_ne_zero.mpr (q.coeff k).den_pos.ne')
        rw [Polynomial.coeff_monomial_same, Int.cast_mul, Int.cast_natCast, hdiv,
          ← mul_div_assoc, mul_comm ((q.coeff k).num : ℚ) (D : ℚ), mul_div_assoc,
          Rat.num_div_den]
      · intro j _ hjk
        simp [Polynomial.coeff_monomial, hjk]
      · intro hnot
        exact absurd hk hnot
    · rw [Finset.sum_eq_zero]
      · rw [Int.cast_zero, Polynomial.coeff_eq_zero_of_natDegree_lt
          (by rw [Finset.mem_range] at hk; omega), mul_zero]
      · intro j hj
        simp [Polynomial.coeff_monomial, show j ≠ k by rintro rfl; exact hk hj]
  -- Step 2: Factor out content to obtain a primitive integer polynomial with positive leading term.
  have hqZ_ne : qZ ≠ 0 := fun h0 ↦ by
    rw [h0, Polynomial.map_zero] at hqZ_map
    exact hq ((mul_eq_zero.mp hqZ_map.symm).resolve_left (Polynomial.C_ne_zero.mpr hD_ne))
  have hqc_ne : (qZ.content : ℚ) ≠ 0 := Int.cast_ne_zero.mpr fun h0 ↦
    hqZ_ne (by simpa [h0] using qZ.eq_C_content_mul_primPart)
  have hp₀_map : qZ.primPart.map (Int.castRingHom ℚ) = Polynomial.C ((D : ℚ) / qZ.content) * q := by
    have hfac := congrArg (Polynomial.map (Int.castRingHom ℚ)) qZ.eq_C_content_mul_primPart
    rw [Polynomial.map_mul, Polynomial.map_C, eq_intCast, hqZ_map] at hfac
    apply mul_left_cancel₀ (Polynomial.C_ne_zero.mpr hqc_ne)
    rw [← hfac, ← mul_assoc, ← Polynomial.C_mul, mul_div_cancel₀ _ hqc_ne]
  by_cases hpos : 0 < qZ.primPart.leadingCoeff
  · exact ⟨qZ.primPart, (D : ℚ) / qZ.content, qZ.isPrimitive_primPart, hpos,
      div_ne_zero hD_ne hqc_ne, hp₀_map⟩
  · refine ⟨-qZ.primPart, -((D : ℚ) / qZ.content),
      fun r hr ↦ qZ.isPrimitive_primPart r (by rwa [dvd_neg] at hr), ?_,
      neg_ne_zero.mpr (div_ne_zero hD_ne hqc_ne),
      by rw [Polynomial.map_neg, hp₀_map, map_neg, neg_mul]⟩
    rw [Polynomial.leadingCoeff_neg]
    have hlead_ne : qZ.primPart.leadingCoeff ≠ 0 :=
      Polynomial.leadingCoeff_ne_zero.mpr qZ.isPrimitive_primPart.ne_zero
    omega

/-- **Completeness of `RealAlgIsolating`**: every real algebraic number is isolated by some `r`. -/
theorem RealAlgIsolating.exists_isolating_of_isAlgebraic {x : ℝ} (hx : IsAlgebraic ℚ x) :
    ∃ r : RealAlgIsolating, r.realRoot = x := by
  -- Step 1: Lift the minimal polynomial `minpoly ℚ x` to a primitive squarefree `p : Polynomial ℤ`.
  have hx_int : IsIntegral ℚ x := IsAlgebraic.isIntegral hx
  set m : Polynomial ℚ := minpoly ℚ x
  have hm_irr : Irreducible m := minpoly.irreducible hx_int
  obtain ⟨p, c, hp_prim, hp_lead, hc_ne, hp_map_Q⟩ :=
    exists_prim_int_poly_of_rat (minpoly.ne_zero hx_int)
  have hp_sqfree : Squarefree p := ((Polynomial.IsPrimitive.Int.irreducible_iff_irreducible_map_cast
    hp_prim).mpr (by rw [hp_map_Q]; exact (associated_unit_mul_left m (Polynomial.C c)
      (Polynomial.isUnit_C.mpr hc_ne.isUnit)).symm.irreducible hm_irr)).squarefree
  have hp_deg : 1 ≤ p.natDegree := by
    rw [← Polynomial.natDegree_map_eq_of_injective (show Function.Injective (Int.castRingHom ℚ)
      from Int.cast_injective) (p := p), hp_map_Q, Polynomial.natDegree_C_mul hc_ne]
    exact hm_irr.natDegree_pos
  -- Step 2: Verify `x` is a simple root of `P := p.map (Int.castRingHom ℝ)`.
  set P : Polynomial ℝ := p.map (Int.castRingHom ℝ)
  have hP_eq : P = Polynomial.C (c : ℝ) * m.map (algebraMap ℚ ℝ) := by
    calc P = (p.map (Int.castRingHom ℚ)).map (algebraMap ℚ ℝ) := by
          rw [Polynomial.map_map, ratCast_comp_intCast_real]
      _ = Polynomial.C (c : ℝ) * m.map (algebraMap ℚ ℝ) := by
        rw [hp_map_Q, Polynomial.map_mul, Polynomial.map_C]
        rfl
  have hP_ne : P ≠ 0 := (Polynomial.map_ne_zero_iff Int.cast_injective).mpr hp_prim.ne_zero
  have hP_x : P.eval x = 0 := by
    rw [hP_eq, Polynomial.eval_mul, Polynomial.eval_map, ← Polynomial.aeval_def,
      minpoly.aeval ℚ x, mul_zero]
  have hP_deriv : P.derivative.eval x ≠ 0 := by
    have hmR_sq : Squarefree (m.map (algebraMap ℚ ℝ)) :=
      ((Polynomial.separable_map (algebraMap ℚ ℝ)).mpr hm_irr.separable).squarefree
    have hP_sq : Squarefree P := fun d hd ↦ hmR_sq d (dvd_trans (hP_eq ▸ hd)
      ⟨Polynomial.C (c : ℝ)⁻¹, by rw [mul_right_comm, ← Polynomial.C_mul,
        mul_inv_cancel₀ (Rat.cast_ne_zero.mpr hc_ne), map_one, one_mul]⟩)
    exact hP_sq.eval_derivative_ne_zero hP_x
  -- Step 3: Isolate `x` from all other real roots of `P` via a rational margin `δ > 0`.
  have hgap : ∃ δ : ℝ, 0 < δ ∧ ∀ y : ℝ, |y - x| < δ → y ≠ x → P.eval y ≠ 0 := by
    set S : Finset ℝ := P.roots.toFinset.erase x
    by_cases hS : S.Nonempty
    · refine ⟨S.inf' hS (fun y ↦ |y - x|), (Finset.lt_inf'_iff hS).mpr fun y hy ↦
        abs_pos.mpr (sub_ne_zero.mpr (Finset.ne_of_mem_erase hy)), fun y hd hne hy0 ↦
        not_lt_of_ge (Finset.inf'_le (fun z ↦ |z - x|) (Finset.mem_erase.mpr
          ⟨hne, Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hP_ne).mpr hy0)⟩)) hd⟩
    · exact ⟨1, zero_lt_one, fun y _ hne hy0 ↦ hS ⟨y, Finset.mem_erase.mpr
        ⟨hne, Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hP_ne).mpr hy0)⟩⟩⟩
  obtain ⟨δ, hδ_pos, hδ_spec⟩ := hgap
  obtain ⟨lo, hlo_l, hlo_r⟩ := exists_rat_btwn (show x - δ < x by linarith)
  obtain ⟨hi, hhi_l, hhi_r⟩ := exists_rat_btwn (show x < x + δ by linarith)
  -- Step 4: Conclude sign change across `[lo, hi]` from `P'(x) ≠ 0` and build `r`.
  have hz_Icc : ∀ y ∈ Set.Icc (lo : ℝ) (hi : ℝ), y ≠ x → P.eval y ≠ 0 :=
    fun y ⟨h1, h2⟩ hne ↦ hδ_spec y (abs_lt.mpr ⟨by linarith, by linarith⟩) hne
  have hsigns := Polynomial.signs_at_root P hlo_r hhi_l hP_x hP_deriv hz_Icc
  have hmul_neg : P.eval (lo : ℝ) * P.eval (hi : ℝ) < 0 := by
    have h1 := hsigns.1
    have h2 := hsigns.2
    rcases lt_or_gt_of_ne hP_deriv with hd | hd
    · rw [sign_neg hd] at h1 h2
      exact mul_neg_of_pos_of_neg (sign_eq_one_iff.mp h1) (sign_eq_neg_one_iff.mp h2)
    · rw [sign_pos hd] at h1 h2
      exact mul_neg_of_neg_of_pos (sign_eq_neg_one_iff.mp h1) (sign_eq_one_iff.mp h2)
  let r : RealAlgIsolating := ⟨p, lo, hi, hp_prim, hp_sqfree, hp_lead, hp_deg,
    Rat.cast_lt.mp (hlo_r.trans hhi_l), hmul_neg, fun y₁ y₂ h1l h1r h2l h2r hp₁ hp₂ ↦
      (by_contra fun h ↦ hz_Icc y₁ ⟨h1l, h1r⟩ h ((aeval_intPoly_eq_eval_map y₁ p).symm.trans hp₁) :
        y₁ = x).trans (by_contra fun h ↦
        hz_Icc y₂ ⟨h2l, h2r⟩ h ((aeval_intPoly_eq_eval_map y₂ p).symm.trans hp₂) : y₂ = x).symm⟩
  exact ⟨r, (r.realRoot_eq_of_mem_Icc hlo_r.le hhi_l.le
    (by rw [aeval_intPoly_eq_eval_map]; exact hP_x)).symm⟩

/-! ### Sturm Sequence Sign Variations & Concrete Isolating Intervals -/

/-- Number of sign variations of the Sturm sequence of `p : ℚ[X]` evaluated at `x : ℚ`. -/
noncomputable def sturmSignVariations (p : Polynomial ℚ) (x : ℚ) : ℕ :=
  ((Polynomial.sturmSeq p (Polynomial.derivative p)).map (Polynomial.eval x)).signVariations

/-- Definitional formula for `sturmSignVariations`. -/
theorem sturmSignVariations_def (p : Polynomial ℚ) (x : ℚ) :
    sturmSignVariations p x =
      ((Polynomial.sturmSeq p (Polynomial.derivative p)).map
        (Polynomial.eval x)).signVariations := by
  rfl

/-- The Sturm sign variations of the zero polynomial vanish everywhere. -/
@[simp]
theorem sturmSignVariations_zero (x : ℚ) : sturmSignVariations 0 x = 0 := by
  simp [sturmSignVariations]

/-- The Sturm sign variations of any constant rational polynomial vanish everywhere. -/
@[simp]
theorem sturmSignVariations_C (c x : ℚ) : sturmSignVariations (Polynomial.C c) x = 0 := by
  simp only [sturmSignVariations, Polynomial.derivative_C, Polynomial.sturmSeq_zero_right]
  split_ifs <;> simp

/-- Negating a rational polynomial preserves its Sturm sign variations at every point. -/
@[simp]
theorem sturmSignVariations_neg (p : Polynomial ℚ) (x : ℚ) :
    sturmSignVariations (-p) x = sturmSignVariations p x := by
  simp only [sturmSignVariations, Polynomial.derivative_neg, ← TauCeti.Sturm.signVariationsAt_def]
  exact TauCeti.Sturm.signVariationsAt_sturmSeq_neg_neg p (Polynomial.derivative p) x

private lemma eval_map_ratCast (p : Polynomial ℚ) (x : ℚ) :
    (p.map (Rat.castHom ℝ)).eval (x : ℝ) = ((p.eval x : ℚ) : ℝ) :=
  Polynomial.eval_map_apply (Rat.castHom ℝ) x

/-- **Sturm's root-counting theorem** for `sturmSignVariations` on `(a, b)`. -/
theorem sturmSignVariations_sub_eq_card_roots (p : Polynomial ℚ) {a b : ℚ} (hab : a < b)
    (ha : p.eval a ≠ 0) (hb : p.eval b ≠ 0) :
    (sturmSignVariations p a : ℤ) - sturmSignVariations p b =
      ((p.map (Rat.castHom ℝ)).roots.toFinset.filter
        (fun r : ℝ ↦ (a : ℝ) < r ∧ r < (b : ℝ))).card := by
  set P : Polynomial ℝ := p.map (Rat.castHom ℝ)
  have hsturm : ∀ x : ℚ, sturmSignVariations p x =
      TauCeti.Sturm.signVariationsAt (Polynomial.sturmSeq P P.derivative) (x : ℝ) := fun x ↦ by
    have hmap : Polynomial.sturmSeq P P.derivative =
        (Polynomial.sturmSeq p (Polynomial.derivative p)).map (Polynomial.map (Rat.castHom ℝ)) := by
      simp only [P, Polynomial.derivative_map]
      exact Polynomial.sturmSeq_map p (Polynomial.derivative p) (Rat.castHom ℝ)
    rw [hmap, show (x : ℝ) = Rat.castHom ℝ x from rfl,
      TauCeti.Sturm.signVariationsAt_map _ (Rat.castHom ℝ) (Rat.cast_strictMono (K := ℝ)) x,
      TauCeti.Sturm.signVariationsAt_def, sturmSignVariations]
  rw [hsturm a, hsturm b]
  exact TauCeti.Sturm.card_roots_toFinset P (Rat.cast_lt.mpr hab)
    (by rw [eval_map_ratCast]; exact Rat.cast_ne_zero.mpr ha)
    (by rw [eval_map_ratCast]; exact Rat.cast_ne_zero.mpr hb)

/-- Antitonicity of `sturmSignVariations` between nonroots `a < b`. -/
theorem sturmSignVariations_le_of_lt (p : Polynomial ℚ) {a b : ℚ} (hab : a < b)
    (ha : p.eval a ≠ 0) (hb : p.eval b ≠ 0) :
    sturmSignVariations p b ≤ sturmSignVariations p a := by
  have hsub := sturmSignVariations_sub_eq_card_roots p hab ha hb
  omega

/-- A primitive squarefree integer polynomial remains squarefree over `ℚ`. -/
theorem sturm_squarefree_map_rat {p : Polynomial ℤ} (hp : p.IsPrimitive) (hsq : Squarefree p) :
    Squarefree (p.map (Int.castRingHom ℚ)) := by
  intro q hqq
  have hq_ne : q ≠ 0 := fun h0 ↦ (Polynomial.map_ne_zero_iff Int.cast_injective).mpr hp.ne_zero
    (by simpa [h0] using hqq)
  obtain ⟨q₀, c, hq₀_prim, _, hc_ne, hmap⟩ := exists_prim_int_poly_of_rat hq_ne
  have hq₀_dvd : q₀.map (Int.castRingHom ℚ) ∣ q := ⟨Polynomial.C c⁻¹, by
    rw [hmap, mul_comm (Polynomial.C c), mul_assoc, ← Polynomial.C_mul, mul_inv_cancel₀ hc_ne,
      map_one, mul_one]⟩
  have hsqZ : (q₀ * q₀) ∣ p := by
    rw [Polynomial.IsPrimitive.Int.dvd_iff_map_cast_dvd_map_cast _ _ (hq₀_prim.mul hq₀_prim),
      Polynomial.map_mul]
    exact dvd_trans (mul_dvd_mul hq₀_dvd hq₀_dvd) hqq
  exact isUnit_of_dvd_unit ⟨Polynomial.C c, by rw [Polynomial.coe_mapRingHom, hmap, mul_comm]⟩
    ((hsq q₀ hsqZ).map (Polynomial.mapRingHom (Int.castRingHom ℚ)))

/-- For a squarefree `p : ℚ[X]`, every terminal entry of `sturmSeq p (derivative p)` is a unit. -/
theorem sturm_squarefree_last_isUnit {p : Polynomial ℚ} (_hp : p ≠ 0) (hsq : Squarefree p)
    {s : Polynomial ℚ} (hs : (Polynomial.sturmSeq p (Polynomial.derivative p)).getLast? = some s) :
    IsUnit s := by
  obtain ⟨a, b, hab⟩ := PerfectField.separable_iff_squarefree.mpr hsq
  have hunit : IsUnit (gcd p (Polynomial.derivative p)) := by
    refine isUnit_of_dvd_one ?_
    rw [← hab]
    exact dvd_add (dvd_mul_of_dvd_right (gcd_dvd_left p _) a)
      (dvd_mul_of_dvd_right (gcd_dvd_right p _) b)
  exact (TauCeti.getLast?_sturmSeq_associated_gcd hs).isUnit_iff.mpr hunit

/-- Endpoint nonvanishing of the terminal Sturm entry for squarefree `p : ℚ[X]`. -/
theorem sturm_squarefree_last_eval_ne_zero {p : Polynomial ℚ} (hp : p ≠ 0) (hsq : Squarefree p)
    {s : Polynomial ℚ} (hs : (Polynomial.sturmSeq p (Polynomial.derivative p)).getLast? = some s)
    (x : ℚ) : s.eval x ≠ 0 := by
  obtain ⟨c, hc, rfl⟩ := Polynomial.isUnit_iff.mp (sturm_squarefree_last_isUnit hp hsq hs)
  simpa using hc.ne_zero

/-- For every `r : RealAlgIsolating`, the Sturm variation drop across `[r.lo, r.hi]` is `1`. -/
theorem sturmSignVariations_drop_eq_one_of_RealAlgIsolating (r : RealAlgIsolating) :
    sturmSignVariations (r.poly.map (Int.castRingHom ℚ)) r.lo -
      sturmSignVariations (r.poly.map (Int.castRingHom ℚ)) r.hi = 1 := by
  set pQ : Polynomial ℚ := r.poly.map (Int.castRingHom ℚ)
  have hcomp : (Rat.castHom ℝ).comp (Int.castRingHom ℚ) = Int.castRingHom ℝ := by
    ext
    simp
  have hne : ∀ {q : ℚ}, Polynomial.eval (q : ℝ) (r.poly.map (Int.castRingHom ℝ)) ≠ 0 →
      pQ.eval q ≠ 0 := fun hR h0 ↦ hR (by
    rw [← hcomp, ← Polynomial.map_map, eval_map_ratCast, h0, Rat.cast_zero])
  have hst := sturmSignVariations_sub_eq_card_roots pQ r.hLt
    (hne fun h0 ↦ lt_irrefl 0 (by simpa [h0] using r.hSign))
    (hne fun h0 ↦ lt_irrefl 0 (by simpa [h0] using r.hSign))
  have hfilt : (pQ.map (Rat.castHom ℝ)).roots.toFinset.filter
      (fun x : ℝ ↦ (r.lo : ℝ) < x ∧ x < (r.hi : ℝ)) = {r.realRoot} := by
    have hPne : r.poly.map (Int.castRingHom ℝ) ≠ 0 :=
      (Polynomial.map_ne_zero_iff Int.cast_injective).mpr r.hPrim.ne_zero
    ext x
    simp only [pQ, Polynomial.map_map, hcomp, Finset.mem_filter, Multiset.mem_toFinset,
      Polynomial.mem_roots hPne, Polynomial.IsRoot, Finset.mem_singleton]
    refine ⟨fun ⟨hx0, hxl, hxr⟩ ↦ r.realRoot_eq_of_mem_Icc hxl.le hxr.le
      (by rw [aeval_intPoly_eq_eval_map]; exact hx0), ?_⟩
    rintro rfl
    have hs := r.realRoot_spec
    exact ⟨(aeval_intPoly_eq_eval_map _ _).symm.trans hs.2.2.1, hs.1, hs.2.1⟩
  rw [hfilt, Finset.card_singleton] at hst
  omega

private lemma monic_deg_two_squarefree_of_no_int_root {p : Polynomial ℤ} (hmon : p.Monic)
    (hdeg : p.natDegree = 2) (hno : ∀ x : ℤ, p.eval x ≠ 0) : Squarefree p := by
  intro d ⟨q, hq⟩
  have hd_ne : d ≠ 0 := fun h0 ↦ hmon.ne_zero (by simp [hq, h0])
  have hq_ne : q ≠ 0 := fun h0 ↦ hmon.ne_zero (by simp [hq, h0])
  have hdeg_sum : d.natDegree + d.natDegree + q.natDegree = 2 := by
    rw [← hdeg, hq, Polynomial.natDegree_mul (mul_ne_zero hd_ne hd_ne) hq_ne,
      Polynomial.natDegree_mul hd_ne hd_ne]
  have hlead : d.leadingCoeff * d.leadingCoeff * q.leadingCoeff = 1 := by
    have h := congrArg Polynomial.leadingCoeff hq
    rw [hmon.leadingCoeff, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_mul] at h
    exact h.symm
  have hunit : IsUnit d.leadingCoeff :=
    isUnit_of_dvd_one ⟨d.leadingCoeff * q.leadingCoeff, by linarith⟩
  by_cases hd0 : d.natDegree = 0
  · rw [Polynomial.eq_C_of_natDegree_eq_zero hd0]
    exact Polynomial.isUnit_C.mpr (by simpa [Polynomial.leadingCoeff, hd0] using hunit)
  · have hd1 : d.natDegree = 1 := by omega
    have hsq1 : d.leadingCoeff * d.leadingCoeff = 1 := by
      rcases Int.isUnit_iff.mp hunit with h | h <;> simp [h]
    set a := d.leadingCoeff
    set b := d.coeff 0
    have hd_form : d = Polynomial.C a * Polynomial.X + Polynomial.C b := by
      ext k
      rcases k with _ | _ | k
      · simp [b]
      · rw [Nat.zero_add]
        simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_one, mul_one,
          Polynomial.coeff_C_succ, add_zero, a, Polynomial.leadingCoeff, hd1]
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (show d.natDegree < k + 2 by omega),
          Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X,
          ite_eq_right_iff.mpr (by omega), mul_zero, Polynomial.coeff_C_of_ne_zero (by omega),
          add_zero]
    have hdx : d.eval (-a * b) = 0 := by
      rw [hd_form]
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
      linear_combination -b * hsq1
    exact absurd (by rw [hq, Polynomial.eval_mul, Polynomial.eval_mul, hdx, zero_mul, zero_mul])
      (hno _)

private noncomputable def RealAlgIsolating.ofMonicQuad {p : Polynomial ℤ} (hmon : p.Monic)
    (hdeg : p.natDegree = 2) (hno : ∀ x : ℤ, p.eval x ≠ 0) {lo hi : ℚ} (hLt : lo < hi)
    (hSign : Polynomial.eval (lo : ℝ) (p.map (Int.castRingHom ℝ)) *
      Polynomial.eval (hi : ℝ) (p.map (Int.castRingHom ℝ)) < 0)
    (hUnique : ∀ x y : ℝ, (lo : ℝ) ≤ x → x ≤ (hi : ℝ) → (lo : ℝ) ≤ y → y ≤ (hi : ℝ) →
      Polynomial.aeval x p = 0 → Polynomial.aeval y p = 0 → x = y) : RealAlgIsolating :=
  ⟨p, lo, hi, hmon.isPrimitive, monic_deg_two_squarefree_of_no_int_root hmon hdeg hno,
    by rw [hmon.leadingCoeff]; decide, by omega, hLt, hSign, hUnique⟩

/-- Concrete canonical isolating interval for `√2`: `X ^ 2 - 2` on `[1, 2]`. -/
noncomputable def RealAlgIsolating.sqrtTwo : RealAlgIsolating :=
  RealAlgIsolating.ofMonicQuad (p := Polynomial.X ^ 2 - 2) (lo := 1) (hi := 2)
    (by simpa using Polynomial.monic_X_pow_sub_C (2 : ℤ) (by decide : 2 ≠ 0))
    (by simpa using Polynomial.natDegree_X_pow_sub_C (n := 2) (a := (2 : ℤ)))
    (fun x hx ↦ by
      simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
        Polynomial.eval_ofNat] at hx
      rcases le_or_gt x 1 with _ | _
      · rcases le_or_gt x (-2) with _ | _
        · nlinarith
        · have hcase : x = -1 ∨ x = 0 ∨ x = 1 := by omega
          rcases hcase with rfl | rfl | rfl <;> omega
      · nlinarith)
    (by norm_num) (by simp; norm_num)
    (fun x y hxl _ hyl _ hx hy ↦ by
      simp only [map_sub, map_pow, Polynomial.aeval_X, map_ofNat] at hx hy
      have hx1 : (1 : ℝ) ≤ x := by exact_mod_cast hxl
      have hy1 : (1 : ℝ) ≤ y := by exact_mod_cast hyl
      rcases mul_eq_zero.mp (show (x - y) * (x + y) = 0 by linear_combination hx - hy) with h | h
      · exact sub_eq_zero.mp h
      · linarith)

/-- Defining polynomial `X ^ 2 - 2` of `RealAlgIsolating.sqrtTwo`. -/
@[simp]
theorem RealAlgIsolating.sqrtTwo_poly :
    RealAlgIsolating.sqrtTwo.poly = Polynomial.X ^ 2 - 2 := by
  rfl

/-- Lower rational endpoint `1` of `RealAlgIsolating.sqrtTwo`. -/
@[simp]
theorem RealAlgIsolating.sqrtTwo_lo : RealAlgIsolating.sqrtTwo.lo = 1 := by
  rfl

/-- Upper rational endpoint `2` of `RealAlgIsolating.sqrtTwo`. -/
@[simp]
theorem RealAlgIsolating.sqrtTwo_hi : RealAlgIsolating.sqrtTwo.hi = 2 := by
  rfl

/-- Concrete canonical isolating interval for `φ`: `X ^ 2 - X - 1` on `[1, 2]`. -/
noncomputable def RealAlgIsolating.goldenRatio : RealAlgIsolating :=
  RealAlgIsolating.ofMonicQuad (p := Polynomial.X ^ 2 - Polynomial.X - 1) (lo := 1) (hi := 2)
    (by rw [sub_sub]; exact (Polynomial.monic_X_pow 2).sub_of_left (by compute_degree!))
    (by compute_degree!)
    (fun x hx ↦ by
      simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
        Polynomial.eval_one] at hx
      rcases le_or_gt x 1 with _ | _
      · rcases le_or_gt x (-1) with hm1 | _
        · rcases eq_or_lt_of_le hm1 with rfl | _
          · omega
          · nlinarith
        · have hcase : x = 0 ∨ x = 1 := by omega
          rcases hcase with rfl | rfl <;> omega
      · nlinarith)
    (by norm_num) (by simp; norm_num)
    (fun x y hxl _ hyl _ hx hy ↦ by
      simp only [map_sub, map_pow, Polynomial.aeval_X, map_one] at hx hy
      have hx1 : (1 : ℝ) ≤ x := by exact_mod_cast hxl
      have hy1 : (1 : ℝ) ≤ y := by exact_mod_cast hyl
      rcases mul_eq_zero.mp (show (x - y) * (x + y - 1) =
        0 by linear_combination hx - hy) with h | h
      · exact sub_eq_zero.mp h
      · linarith)

/-- Defining polynomial `X ^ 2 - X - 1` of `RealAlgIsolating.goldenRatio`. -/
@[simp]
theorem RealAlgIsolating.goldenRatio_poly :
    RealAlgIsolating.goldenRatio.poly = Polynomial.X ^ 2 - Polynomial.X - 1 := by
  rfl

/-- Lower rational endpoint `1` of `RealAlgIsolating.goldenRatio`. -/
@[simp]
theorem RealAlgIsolating.goldenRatio_lo : RealAlgIsolating.goldenRatio.lo = 1 := by
  rfl

/-- Upper rational endpoint `2` of `RealAlgIsolating.goldenRatio`. -/
@[simp]
theorem RealAlgIsolating.goldenRatio_hi : RealAlgIsolating.goldenRatio.hi = 2 := by
  rfl

/-- Canonical `Inhabited` instance for `RealAlgIsolating`, witnessed by
`RealAlgIsolating.sqrtTwo`. -/
noncomputable instance instInhabitedRealAlgIsolating : Inhabited RealAlgIsolating :=
  ⟨RealAlgIsolating.sqrtTwo⟩

private lemma poly_mod_eq_of_eq_mul_add_degree_lt {f g q r : Polynomial ℚ}
    (hg : g ≠ 0) (hsplit : f = g * q + r) (hlt : r.degree < g.degree) : f % g = r := by
  have hsub : g * (f / g - q) = r - f % g := by
    linear_combination EuclideanDomain.div_add_mod f g - hsplit.symm
  by_contra hne
  have hne' : r - f % g ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
  have hqne : f / g - q ≠ 0 := fun h0 ↦ hne' (by rw [← hsub, h0, mul_zero])
  have hdeg_le : g.degree ≤ (r - f % g).degree := by
    rw [← hsub, Polynomial.degree_mul]
    exact le_add_of_nonneg_right (Polynomial.zero_le_degree_iff.mpr hqne)
  exact not_lt_of_ge hdeg_le (lt_of_le_of_lt (Polynomial.degree_sub_le r (f % g))
    (max_lt hlt (EuclideanDomain.mod_lt f hg)))

private lemma sturmSeq_monic_quad (b c : ℚ) (hΔ : b ^ 2 - 4 * c ≠ 0) :
    let p : Polynomial ℚ := Polynomial.X ^ 2 + Polynomial.C b * Polynomial.X + Polynomial.C c
    Polynomial.sturmSeq p (Polynomial.derivative p) =
      [p, 2 * Polynomial.X + Polynomial.C b, Polynomial.C ((b ^ 2 - 4 * c) / 4)] := by
  intro p
  have hd : Polynomial.derivative p = 2 * Polynomial.X + Polynomial.C b := by
    simp [p]
    ring
  have hp0 : p ≠ 0 := fun h0 ↦ by
    have hc2 := congrArg (fun f : Polynomial ℚ ↦ f.coeff 2) h0
    simp [p] at hc2
  have hp1 : (2 * Polynomial.X + Polynomial.C b : Polynomial ℚ) ≠ 0 := fun h0 ↦ by
    have hc1 := congrArg (fun f : Polynomial ℚ ↦ f.coeff 1) h0
    simp at hc1
  set g := (2 * Polynomial.X + Polynomial.C b : Polynomial ℚ)
  set q := -(Polynomial.C (1 / 2 : ℚ) * Polynomial.X) - Polynomial.C (b / 4)
  set r := Polynomial.C ((b ^ 2 - 4 * c) / 4 : ℚ)
  have hsplit : -p = g * q + r := by
    have h1 : (2 : Polynomial ℚ) * Polynomial.C (1 / 2) = 1 := by
      rw [show (2 : Polynomial ℚ) = Polynomial.C 2 from rfl, ← Polynomial.C_mul]
      norm_num
    have h2 : (2 : Polynomial ℚ) * Polynomial.C (b / 4) +
        Polynomial.C b * Polynomial.C (1 / 2) = Polynomial.C b := by
      rw [show (2 : Polynomial ℚ) = Polynomial.C 2 from rfl, ← Polynomial.C_mul,
        ← Polynomial.C_mul, ← map_add]
      congr 1
      ring
    have h3 : Polynomial.C ((b ^ 2 - 4 * c) / 4) - Polynomial.C b * Polynomial.C (b / 4) =
        -Polynomial.C c := by
      rw [← Polynomial.C_mul, ← map_sub, ← map_neg]
      congr 1
      ring
    simp only [p, g, q, r]
    linear_combination Polynomial.X ^ 2 * h1 + Polynomial.X * h2 - h3
  have hlt : r.degree < g.degree := by
    have hr : r.degree = 0 := Polynomial.degree_C (div_ne_zero hΔ (by norm_num))
    have hg : g.degree = 1 := by
      dsimp only [g]
      compute_degree!
    rw [hr, hg]
    decide
  have hmod1 : (-p) % g = r := poly_mod_eq_of_eq_mul_add_degree_lt hp1 hsplit hlt
  have hr_ne : r ≠ 0 := Polynomial.C_ne_zero.mpr (div_ne_zero hΔ (by norm_num))
  have hmod2 : -g % r = 0 :=
    EuclideanDomain.mod_eq_zero.mpr ⟨Polynomial.C (((b ^ 2 - 4 * c) / 4)⁻¹) * (-g), by
      rw [← mul_assoc, ← Polynomial.C_mul, mul_inv_cancel₀ (div_ne_zero hΔ (by norm_num)),
        map_one, one_mul]⟩
  rw [hd, Polynomial.sturmSeq_cons hp0, Polynomial.sturmSeq_cons hp1, hmod1,
    Polynomial.sturmSeq_cons hr_ne, hmod2, Polynomial.sturmSeq_zero_left]

private theorem sturmSignVariations_witness_sqrtTwo :
    RealAlgIsolating.sqrtTwo.realRoot ^ 2 = 2 ∧
      1 < RealAlgIsolating.sqrtTwo.realRoot ∧ RealAlgIsolating.sqrtTwo.realRoot < 2 ∧
      sturmSignVariations (Polynomial.X ^ 2 - 2) 1 = 1 ∧
      sturmSignVariations (Polynomial.X ^ 2 - 2) 2 = 0 ∧
      sturmSignVariations (Polynomial.X ^ 2 - 2) 1 -
        sturmSignVariations (Polynomial.X ^ 2 - 2) 2 = 1 := by
  have hs := RealAlgIsolating.sqrtTwo.realRoot_spec
  have hsq : RealAlgIsolating.sqrtTwo.realRoot ^ 2 = 2 := by
    have ha : Polynomial.aeval RealAlgIsolating.sqrtTwo.realRoot
        (Polynomial.X ^ 2 - 2 : Polynomial ℤ) = 0 := hs.2.2.1
    simp only [map_sub, map_pow, Polynomial.aeval_X, map_ofNat] at ha
    linarith
  have hseq : Polynomial.sturmSeq (Polynomial.X ^ 2 - 2 : Polynomial ℚ)
      (Polynomial.derivative (Polynomial.X ^ 2 - 2 : Polynomial ℚ)) =
      [Polynomial.X ^ 2 - 2, 2 * Polynomial.X, 2] := by
    have hq := sturmSeq_monic_quad 0 (-2) (by norm_num)
    have hp : (Polynomial.X ^ 2 + Polynomial.C (0 : ℚ) * Polynomial.X + Polynomial.C (-2) :
        Polynomial ℚ) = Polynomial.X ^ 2 - 2 := by
      simp [sub_eq_add_neg]
      rfl
    have hd : (2 * Polynomial.X + Polynomial.C (0 : ℚ) : Polynomial ℚ) = 2 * Polynomial.X := by
      simp
    have hr : (((0 : ℚ) ^ 2 - 4 * (-2)) / 4 : ℚ) = 2 := by norm_num
    dsimp only at hq
    rw [hp, hd, hr] at hq
    exact hq
  have h1 : sturmSignVariations (Polynomial.X ^ 2 - 2) 1 = 1 := by
    simp only [sturmSignVariations, hseq, List.map_cons, List.map_nil]
    norm_num [List.signVariations_cons_cons_of_ne_zero, List.signVariations_singleton]
  have h2 : sturmSignVariations (Polynomial.X ^ 2 - 2) 2 = 0 := by
    simp only [sturmSignVariations, hseq, List.map_cons, List.map_nil]
    norm_num [List.signVariations_cons_cons_of_ne_zero, List.signVariations_singleton]
  exact ⟨hsq, by simpa using hs.1, by simpa using hs.2.1, h1, h2, by omega⟩

private theorem sturmSignVariations_witness_goldenRatio :
    RealAlgIsolating.goldenRatio.realRoot ^ 2 - RealAlgIsolating.goldenRatio.realRoot - 1 = 0 ∧
      1 < RealAlgIsolating.goldenRatio.realRoot ∧ RealAlgIsolating.goldenRatio.realRoot < 2 ∧
      sturmSignVariations (Polynomial.X ^ 2 - Polynomial.X - 1) 1 = 1 ∧
      sturmSignVariations (Polynomial.X ^ 2 - Polynomial.X - 1) 2 = 0 ∧
      sturmSignVariations (Polynomial.X ^ 2 - Polynomial.X - 1) 1 -
        sturmSignVariations (Polynomial.X ^ 2 - Polynomial.X - 1) 2 = 1 := by
  have hs := RealAlgIsolating.goldenRatio.realRoot_spec
  have hphi : RealAlgIsolating.goldenRatio.realRoot ^ 2 -
      RealAlgIsolating.goldenRatio.realRoot - 1 = 0 := by
    have ha : Polynomial.aeval RealAlgIsolating.goldenRatio.realRoot
        (Polynomial.X ^ 2 - Polynomial.X - 1 : Polynomial ℤ) = 0 := hs.2.2.1
    simpa only [map_sub, map_pow, Polynomial.aeval_X, map_one] using ha
  have hseq : Polynomial.sturmSeq (Polynomial.X ^ 2 - Polynomial.X - 1 : Polynomial ℚ)
      (Polynomial.derivative (Polynomial.X ^ 2 - Polynomial.X - 1 : Polynomial ℚ)) =
      [Polynomial.X ^ 2 - Polynomial.X - 1, 2 * Polynomial.X - 1, Polynomial.C (5 / 4)] := by
    have hq := sturmSeq_monic_quad (-1) (-1) (by norm_num)
    have hp : (Polynomial.X ^ 2 + Polynomial.C (-1 : ℚ) * Polynomial.X + Polynomial.C (-1) :
        Polynomial ℚ) = Polynomial.X ^ 2 - Polynomial.X - 1 := by
      simp [sub_eq_add_neg]
    have hd : (2 * Polynomial.X + Polynomial.C (-1 : ℚ) : Polynomial ℚ) = 2 * Polynomial.X - 1 := by
      simp [sub_eq_add_neg]
    have hr : (((-1 : ℚ) ^ 2 - 4 * (-1)) / 4 : ℚ) = 5 / 4 := by norm_num
    simpa only [hp, hd, hr] using hq
  have h1 : sturmSignVariations (Polynomial.X ^ 2 - Polynomial.X - 1) 1 = 1 := by
    simp only [sturmSignVariations, hseq, List.map_cons, List.map_nil]
    norm_num [List.signVariations_cons_cons_of_ne_zero, List.signVariations_singleton]
  have h2 : sturmSignVariations (Polynomial.X ^ 2 - Polynomial.X - 1) 2 = 0 := by
    simp only [sturmSignVariations, hseq, List.map_cons, List.map_nil]
    norm_num [List.signVariations_cons_cons_of_ne_zero, List.signVariations_singleton]
  exact ⟨hphi, by simpa using hs.1, by simpa using hs.2.1, h1, h2, by omega⟩

/-! ### Denumerability of `RealAlgIsolating` and Real Algebraic Numbers -/

private noncomputable def realAlgIsolatingLinear (n : ℕ) : RealAlgIsolating :=
  ⟨Polynomial.X - Polynomial.C (n : ℤ), (n : ℚ) - 1, (n : ℚ) + 1,
    (Polynomial.monic_X_sub_C (n : ℤ)).isPrimitive,
    (Polynomial.irreducible_X_sub_C (n : ℤ)).squarefree,
    by rw [(Polynomial.monic_X_sub_C (n : ℤ)).leadingCoeff]; decide,
    by rw [Polynomial.natDegree_X_sub_C], by linarith, by simp,
    fun _ _ _ _ _ _ hx hy ↦ by simp at hx hy; linarith⟩

/-- Infinitude of `RealAlgIsolating` via the linear family `(X - n, n - 1, n + 1)`. -/
theorem infinite_realAlgIsolating : Infinite RealAlgIsolating :=
  Infinite.of_injective realAlgIsolatingLinear fun m n h ↦
    Nat.cast_injective (R := ℚ) (by
      have hlo : (m : ℚ) - 1 = (n : ℚ) - 1 := congrArg RealAlgIsolating.lo h
      linarith)

/-- Explicit `Denumerable RealAlgIsolating` via embedding into `Polynomial ℤ × ℚ × ℚ`. -/
@[instance_reducible]
noncomputable def denumerableRealAlgIsolating : Denumerable RealAlgIsolating :=
  have : Denumerable (Polynomial ℤ) := intPolyHeightDenumerable
  @Denumerable.ofEncodableOfInfinite RealAlgIsolating
    (Encodable.ofInj (fun r : RealAlgIsolating ↦ (r.poly, r.lo, r.hi))
      fun _ _ h ↦ by simp only [Prod.mk.injEq] at h; exact RealAlgIsolating.ext h.1 h.2.1 h.2.2)
    infinite_realAlgIsolating

/-- Round-trip decoding-after-encoding identity for `denumerableRealAlgIsolating`. -/
theorem denumerableRealAlgIsolating_ofNat_encode (r : RealAlgIsolating) :
    @Denumerable.ofNat RealAlgIsolating denumerableRealAlgIsolating
      (@Encodable.encode RealAlgIsolating denumerableRealAlgIsolating.toEncodable r) = r :=
  @Denumerable.ofNat_encode RealAlgIsolating denumerableRealAlgIsolating r

/-- Round-trip encoding-after-decoding identity for `denumerableRealAlgIsolating`. -/
theorem denumerableRealAlgIsolating_encode_ofNat (n : ℕ) :
    @Encodable.encode RealAlgIsolating denumerableRealAlgIsolating.toEncodable
      (@Denumerable.ofNat RealAlgIsolating denumerableRealAlgIsolating n) = n :=
  @Denumerable.encode_ofNat RealAlgIsolating denumerableRealAlgIsolating n

/-- Every real algebraic number is the root of some enumerated isolating interval. -/
theorem realAlgebraic_exists_ofNat_isolating (x : {x : ℝ // IsAlgebraic ℚ x}) :
    ∃ n : ℕ, (@Denumerable.ofNat RealAlgIsolating denumerableRealAlgIsolating n).realRoot =
      x.1 := by
  obtain ⟨r, hr⟩ := RealAlgIsolating.exists_isolating_of_isAlgebraic x.2
  refine ⟨@Encodable.encode RealAlgIsolating denumerableRealAlgIsolating.toEncodable r, ?_⟩
  rw [@Denumerable.ofNat_encode RealAlgIsolating denumerableRealAlgIsolating r]
  exact hr

private noncomputable def encodeRealAlg (x : {x : ℝ // IsAlgebraic ℚ x}) : ℕ :=
  @Nat.find _ (Classical.decPred _) (realAlgebraic_exists_ofNat_isolating x)

private lemma encodeRealAlg_spec (x : {x : ℝ // IsAlgebraic ℚ x}) :
    (@Denumerable.ofNat RealAlgIsolating denumerableRealAlgIsolating
      (encodeRealAlg x)).realRoot = x.1 :=
  @Nat.find_spec _ (Classical.decPred _) (realAlgebraic_exists_ofNat_isolating x)

/-- Infinitude of `{x : ℝ // IsAlgebraic ℚ x}` via the embedding `n ↦ (n : ℝ)`. -/
theorem infinite_realAlgebraic : Infinite {x : ℝ // IsAlgebraic ℚ x} :=
  Infinite.of_injective (fun n : ℕ ↦ ⟨(n : ℝ), isAlgebraic_natCast n⟩)
    fun _ _ h ↦ Nat.cast_injective (congrArg Subtype.val h)

/-- Explicit `Denumerable {x : ℝ // IsAlgebraic ℚ x}` structure on the real algebraic numbers. -/
@[instance_reducible]
noncomputable def denumerableRealAlgebraic : Denumerable {x : ℝ // IsAlgebraic ℚ x} :=
  @Denumerable.ofEncodableOfInfinite {x : ℝ // IsAlgebraic ℚ x}
    (Encodable.ofInj encodeRealAlg fun x y h ↦ Subtype.ext <| by
      have hx := encodeRealAlg_spec x
      have hy := encodeRealAlg_spec y
      rw [← hx, ← hy, h])
    infinite_realAlgebraic

/-- Round-trip decoding-after-encoding identity for `denumerableRealAlgebraic`. -/
theorem denumerableRealAlgebraic_ofNat_encode (x : {x : ℝ // IsAlgebraic ℚ x}) :
    @Denumerable.ofNat {x : ℝ // IsAlgebraic ℚ x} denumerableRealAlgebraic
      (@Encodable.encode {x : ℝ // IsAlgebraic ℚ x}
        denumerableRealAlgebraic.toEncodable x) = x :=
  @Denumerable.ofNat_encode {x : ℝ // IsAlgebraic ℚ x} denumerableRealAlgebraic x

/-- Round-trip encoding-after-decoding identity for `denumerableRealAlgebraic`. -/
theorem denumerableRealAlgebraic_encode_ofNat (n : ℕ) :
    @Encodable.encode {x : ℝ // IsAlgebraic ℚ x} denumerableRealAlgebraic.toEncodable
      (@Denumerable.ofNat {x : ℝ // IsAlgebraic ℚ x} denumerableRealAlgebraic n) = n :=
  @Denumerable.encode_ofNat {x : ℝ // IsAlgebraic ℚ x} denumerableRealAlgebraic n

/-- **Real Algebraic Numbers via Sturm Isolating Intervals and Height-Stratified `ℤ[X]`**. -/
theorem realAlgebraicNumbers_sturmIsolating_denum :
    (∀ H : ℕ, ({p : Polynomial ℤ | intPolyHeight p ≤ H}).Finite) ∧
      (∀ m n : ℕ, m ≤ n →
        intPolyHeight (intPolyHeightEquivNat.symm m) ≤
          intPolyHeight (intPolyHeightEquivNat.symm n)) ∧
      (∀ r : RealAlgIsolating,
        (r.lo : ℝ) < r.realRoot ∧ r.realRoot < (r.hi : ℝ) ∧
          Polynomial.aeval r.realRoot r.poly = 0 ∧ IsAlgebraic ℚ r.realRoot) ∧
      (∀ x : ℝ, IsAlgebraic ℚ x → ∃ r : RealAlgIsolating, r.realRoot = x) ∧
      (∀ r : RealAlgIsolating,
        sturmSignVariations (r.poly.map (Int.castRingHom ℚ)) r.lo -
          sturmSignVariations (r.poly.map (Int.castRingHom ℚ)) r.hi = 1) ∧
      Nonempty (Denumerable RealAlgIsolating) ∧
      Nonempty (Denumerable {x : ℝ // IsAlgebraic ℚ x}) ∧
      (RealAlgIsolating.sqrtTwo.realRoot ^ 2 = 2 ∧
        sturmSignVariations (Polynomial.X ^ 2 - 2) 1 -
          sturmSignVariations (Polynomial.X ^ 2 - 2) 2 = 1) ∧
      (RealAlgIsolating.goldenRatio.realRoot ^ 2 - RealAlgIsolating.goldenRatio.realRoot - 1 = 0 ∧
        sturmSignVariations (Polynomial.X ^ 2 - Polynomial.X - 1) 1 -
          sturmSignVariations (Polynomial.X ^ 2 - Polynomial.X - 1) 2 = 1) :=
  ⟨intPolyHeight_finite, fun _ _ hmn ↦ intPolyHeight_equiv_symm_mono hmn,
    RealAlgIsolating.realRoot_spec, fun _ hx ↦ RealAlgIsolating.exists_isolating_of_isAlgebraic hx,
    sturmSignVariations_drop_eq_one_of_RealAlgIsolating,
    ⟨denumerableRealAlgIsolating⟩, ⟨denumerableRealAlgebraic⟩,
    ⟨sturmSignVariations_witness_sqrtTwo.1, sturmSignVariations_witness_sqrtTwo.2.2.2.2.2⟩,
    ⟨sturmSignVariations_witness_goldenRatio.1, sturmSignVariations_witness_goldenRatio.2.2.2.2.2⟩⟩

end

end PaperLib.Logic.Denumerable
