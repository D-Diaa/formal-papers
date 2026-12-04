/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.RingTheory.Frobenius.TestIdealScheme
public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Data.NNRat.Defs
public import Mathlib.NumberTheory.Real.Irrational

import PaperLib.RingTheory.Frobenius.CartierJumpingFoundation.DiagonalThreshold
import PaperLib.RingTheory.Frobenius.CartierJumpingFoundation.GaugeBounded
import PaperLib.RingTheory.Frobenius.CartierJumpingFoundation.HypersurfaceDiscreteness
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.ZMod.Basic

/-!
# Discreteness, Rationality, and Explicit Formulas for $F$-Jumping Numbers and $F$-Pure Thresholds

This module develops boundary, coordinate, sharpness, and explicit hypersurface results for
$F$-jumping numbers and $F$-pure thresholds together with the hypersurface discreteness and
rationality theorem of Blickle–Mustață–Smith (2009), all proved under standard Lean axioms:

1. **Boundary cases and complete coordinate spectrum under standard Lean axioms**:
   - `PaperLib.Ideal.fJumpingNumbers_top_eq_empty` and
     `PaperLib.Ideal.fJumpingNumbers_bot_eq_empty`: sharpness of `I ≠ ⊤` and `I ≠ ⊥` for existence
     of $F$-jumping numbers.
   - `PaperLib.Polynomial.testIdeal_span_X_eq_top_of_lt_one`,
     `PaperLib.Polynomial.mem_fJumpingNumbers_span_X`, `PaperLib.Polynomial.fPureThreshold_span_X`,
     `PaperLib.Polynomial.fJumpingNumbers_span_X`,
     `PaperLib.Polynomial.fJumpingNumbers_span_X_locallyFinite`, and
     `PaperLib.Polynomial.fJumpingNumbers_span_X_rat`: constructive proof that the smooth coordinate
     ideal `(X)` in `(ZMod p)[X]` has exact $F$-jumping number set `{1, 2, 3, ...}`, `fpt(X) = 1`,
     rationality, and bounded-interval finiteness.
2. **Non-Noetherian sharpness counterexample under standard Lean axioms**:
   - `PaperLib.AddMonoidAlgebra.frobenius_bijective_nnrat`,
     `PaperLib.AddMonoidAlgebra.fJumpingNumbers_span_single_one_nnrat`, and
     `PaperLib.AddMonoidAlgebra.not_locallyFinite_fJumpingNumbers_span_single_one_nnrat`:
     over the non-Noetherian perfect monoid algebra `(ZMod p)[x^{ℚ≥0}]` (whose Frobenius
     endomorphism is bijective, hence both flat and finite), the principal ideal `(x)` has
     $F$-jumping number set `(0, ∞)`, demonstrating that `[IsNoetherianRing R]` is strictly
     necessary for both local finiteness and rationality.
3. **Hypersurface discreteness and rationality on general $F$-finite regular rings (BMS 2009)**:
   - `PaperLib.Ideal.bms_fJumpingNumbers_span_singleton_locallyFinite` (Blickle–Mustață–Smith,
     *Trans. Amer. Math. Soc.* **361** (2009), no. 12, 6549–6565, Theorem 1.1): bounded-interval
     finiteness of `(Ideal.span {g}).fJumpingNumbers p` on an arbitrary Noetherian $F$-finite
     regular ring `R` of prime characteristic `p`, proved under standard Lean axioms via
     `PaperLib.RingTheory.Frobenius.CartierJumpingFoundation.HypersurfaceDiscreteness`, together
     with its rationality and scheme-level corollaries
     (`PaperLib.Ideal.bms_fJumpingNumbers_span_singleton_rat`,
     `PaperLib.Ideal.bms_fJumpingNumbers_span_singleton_discrete_and_rat`, and
     `PaperLib.AlgebraicGeometry.Scheme.fJumpingNumbers_locallyPrincipal_discrete_and_rat`).
     For arbitrary (non-principal) ideals on regular $F$-finite rings essentially of finite type
     over an $F$-finite field (Blickle–Mustață–Smith, *Michigan Math. J.* **57** (2008), 43–61,
     Theorem 3.1), see the standard-Lean-axioms theorems in
     `PaperLib.RingTheory.Frobenius.CartierJumpingFoundation.GaugeBounded` and
     `PaperLib.RingTheory.Frobenius.CartierJumpingFoundation`.
4. **Explicit two-variable hypersurface $F$-pure thresholds under standard Lean axioms**:
   - `PaperLib.MvPolynomial.mtw_fPureThreshold_cusp` (Mustață–Takagi–Watanabe 2005, Example 4.3),
     `PaperLib.MvPolynomial.hernandez_fPureThreshold_five_four` (Hernández 2015, Theorem 3.1),
     `PaperLib.MvPolynomial.mtw_fPureThreshold_deformed_four_five` (Mustață–Takagi–Watanabe 2005,
     Example 4.5), and
     `PaperLib.MvPolynomial.fPureThreshold_five_four_lt_deformed_of_mod_twenty_eq_nineteen`:
     exact $F$-pure threshold formulas proved under standard Lean axioms via
     `PaperLib.RingTheory.Frobenius.CartierJumpingFoundation.DiagonalThreshold`.

## Main results

* `PaperLib.Ideal.fJumpingNumbers_top_eq_empty`, `PaperLib.Ideal.fJumpingNumbers_bot_eq_empty`
* `PaperLib.Polynomial.testIdeal_span_X_eq_top_of_lt_one`,
  `PaperLib.Polynomial.mem_fJumpingNumbers_span_X`, `PaperLib.Polynomial.fPureThreshold_span_X`,
  `PaperLib.Polynomial.fJumpingNumbers_span_X`,
  `PaperLib.Polynomial.fJumpingNumbers_span_X_locallyFinite`,
  `PaperLib.Polynomial.fJumpingNumbers_span_X_rat`
* `PaperLib.AddMonoidAlgebra.frobenius_bijective_nnrat`,
  `PaperLib.AddMonoidAlgebra.fJumpingNumbers_span_single_one_nnrat`,
  `PaperLib.AddMonoidAlgebra.not_locallyFinite_fJumpingNumbers_span_single_one_nnrat`
* `PaperLib.Ideal.bms_fJumpingNumbers_span_singleton_locallyFinite`,
  `PaperLib.Ideal.bms_fJumpingNumbers_span_singleton_rat`,
  `PaperLib.Ideal.bms_fJumpingNumbers_span_singleton_discrete_and_rat`,
  `PaperLib.AlgebraicGeometry.Scheme.fJumpingNumbers_locallyPrincipal_discrete_and_rat`
* `PaperLib.MvPolynomial.mtw_fPureThreshold_cusp`,
  `PaperLib.MvPolynomial.hernandez_fPureThreshold_five_four`,
  `PaperLib.MvPolynomial.mtw_fPureThreshold_deformed_four_five`,
  `PaperLib.MvPolynomial.fPureThreshold_five_four_lt_deformed_of_mod_twenty_eq_nineteen`

## References

* M. Blickle, M. Mustață, and K. E. Smith, *Discreteness and rationality of $F$-thresholds*,
  Michigan Math. J. **57** (2008), 43–61, Theorem 3.1, doi:10.1307/mmj/1220879396.
* M. Blickle, M. Mustață, and K. E. Smith, *$F$-thresholds of hypersurfaces*,
  Trans. Amer. Math. Soc. **361** (2009), no. 12, 6549–6565, Theorem 1.1,
  doi:10.1090/S0002-9947-09-04719-9.
* M. Mustață, S. Takagi, and K.-i. Watanabe, *$F$-thresholds and Bernstein–Sato polynomials*,
  in: European Congress of Mathematics, Eur. Math. Soc., Zürich (2005), 341–364, Examples 4.3
  and 4.5, ISBN 978-3-03719-009-8.
* D. J. Hernández, *$F$-invariants of diagonal hypersurfaces*,
  Proc. Amer. Math. Soc. **143** (2015), no. 1, 87–104, Theorem 3.1,
  doi:10.1090/S0002-9939-2014-12260-X.

## Tags

Frobenius, test ideal, F-jumping number, F-pure threshold, discreteness, rationality, hypersurface
-/

public section

open scoped Polynomial NNRat

universe u

namespace PaperLib

/-! ### 1. Boundary cases and smooth coordinate spectrum under standard Lean axioms -/

namespace Ideal

open _root_.Ideal

/-- At `I = ⊤` (`p ≠ 0`), `(⊤ : Ideal R).fJumpingNumbers p = ∅`. -/
theorem fJumpingNumbers_top_eq_empty {R : Type*} [CommSemiring R] {p : ℕ} (hp : p ≠ 0) :
    (⊤ : _root_.Ideal R).fJumpingNumbers p = ∅ := by
  ext c
  simp only [mem_fJumpingNumbers_iff, isFJumpingNumber_iff, Set.mem_empty_iff_false, iff_false,
    not_and]
  intro hc_pos hjump
  refine hjump 0 le_rfl hc_pos ?_
  rw [testIdeal_top hp, testIdeal_top hp]

/-- At `I = ⊥` (`p ≠ 0`), `(⊥ : Ideal R).fJumpingNumbers p = ∅` (showing sharpness of `I ≠ ⊥` for
existence of positive $F$-jumping numbers). -/
theorem fJumpingNumbers_bot_eq_empty {R : Type*} [CommSemiring R] {p : ℕ} (hp : p ≠ 0) :
    (⊥ : _root_.Ideal R).fJumpingNumbers p = ∅ := by
  ext c
  simp only [mem_fJumpingNumbers_iff, isFJumpingNumber_iff, Set.mem_empty_iff_false, iff_false,
    not_and]
  intro hc_pos hjump
  have hc2_pos : 0 < c / 2 := half_pos hc_pos
  have hc2_lt : c / 2 < c := half_lt_self hc_pos
  refine hjump (c / 2) hc2_pos.le hc2_lt ?_
  rw [testIdeal_bot_of_pos hp hc2_pos, testIdeal_bot_of_pos hp hc_pos]

end Ideal

namespace Polynomial

open _root_.Polynomial

private lemma isMaximal_span_X_zmod (p : ℕ) [Fact p.Prime] :
    (_root_.Ideal.span {Polynomial.X} : _root_.Ideal (ZMod p)[X]).IsMaximal := by
  let ev0 : (ZMod p)[X] →+* ZMod p := Polynomial.evalRingHom 0
  have hsurj : Function.Surjective ev0 := fun a ↦ ⟨Polynomial.C a, Polynomial.eval_C⟩
  have hker : RingHom.ker ev0 = _root_.Ideal.span {Polynomial.X} := by
    ext f
    rw [RingHom.mem_ker]
    change f.eval 0 = 0 ↔ f ∈ _root_.Ideal.span {Polynomial.X}
    rw [← Polynomial.IsRoot.def, ← Polynomial.dvd_iff_isRoot, Polynomial.C_0, sub_zero,
      _root_.Ideal.mem_span_singleton]
  have hmax : (RingHom.ker ev0).IsMaximal :=
    _root_.Ideal.Quotient.maximal_of_isField _
      ((RingHom.quotientKerEquivOfSurjective hsurj).toMulEquiv.isField (Field.toIsField (ZMod p)))
  rwa [hker] at hmax

private lemma frobeniusRoot_pow_span_X_eq_top (p : ℕ) [Fact p.Prime] (e : ℕ) {m : ℕ}
    (hm : m < p ^ e) :
    (((_root_.Ideal.span {Polynomial.X} : _root_.Ideal (ZMod p)[X]) ^ m).frobeniusRoot p e) =
      ⊤ := by
  let I : _root_.Ideal (ZMod p)[X] := _root_.Ideal.span {Polynomial.X}
  have hp_ne : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  have hI_max : I.IsMaximal := isMaximal_span_X_zmod p
  rw [_root_.Ideal.frobeniusRoot_def, eq_top_iff]
  refine le_sInf fun K hK ↦ top_le_iff.mpr ?_
  by_contra hK_ne
  obtain ⟨M, hM, hKM⟩ := _root_.Ideal.exists_le_maximal K hK_ne
  have hM_prime : M.IsPrime := hM.isPrime
  have hXm_br : (Polynomial.X : (ZMod p)[X]) ^ m ∈ M.bracketPow (p ^ e) :=
    (_root_.Ideal.bracketPow_mono hKM (p ^ e))
      (hK (_root_.Ideal.pow_mem_pow (_root_.Ideal.mem_span_singleton_self Polynomial.X) m))
  by_cases hxM : (Polynomial.X : (ZMod p)[X]) ∈ M
  · have hIM : I = M :=
      hI_max.eq_of_le hM.ne_top (_root_.Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hxM))
    rw [← hIM] at hXm_br
    dsimp only [I] at hXm_br
    rw [_root_.Ideal.span_singleton_bracketPow, _root_.Ideal.mem_span_singleton] at hXm_br
    have hdeg := Polynomial.natDegree_le_of_dvd hXm_br
      (pow_ne_zero m (Polynomial.X_ne_zero (R := ZMod p)))
    rw [Polynomial.natDegree_X_pow, Polynomial.natDegree_X_pow] at hdeg
    omega
  · have hXm_M : (Polynomial.X : (ZMod p)[X]) ^ m ∈ M :=
      M.bracketPow_le (pow_ne_zero e hp_ne) hXm_br
    rcases eq_or_ne m 0 with rfl | _
    · rw [pow_zero] at hXm_M
      exact hM.ne_top ((_root_.Ideal.eq_top_iff_one M).mpr hXm_M)
    · exact hxM (hM_prime.mem_of_pow_mem m hXm_M)

private lemma flat_frobenius_zmod_polynomial (p : ℕ) [hp : Fact p.Prime] :
    (frobenius (ZMod p)[X] p).Flat := by
  have hexp : ExpChar (ZMod p) p := .prime hp.out
  have hbij : Function.Bijective (frobenius (ZMod p) p) := by
    have hinj : Function.Injective (frobenius (ZMod p) p) := (frobenius (ZMod p) p).injective
    exact ⟨hinj, Finite.injective_iff_surjective.mp hinj⟩
  have hfin_k : (frobenius (ZMod p) p).Finite :=
    RingHom.Finite.of_surjective (frobenius (ZMod p) p) hbij.2
  have hflat_mv := MvPolynomial.flat_frobenius_of_fFinite (k := ZMod p) (σ := Unit) p hfin_k
  let e : MvPolynomial Unit (ZMod p) ≃+* (ZMod p)[X] :=
    (MvPolynomial.uniqueAlgEquiv (ZMod p) Unit).toRingEquiv
  have hcomp : frobenius (ZMod p)[X] p =
      (e.toRingHom.comp (frobenius (MvPolynomial Unit (ZMod p)) p)).comp e.symm.toRingHom := by
    ext x <;> simp [frobenius_def]
  rw [hcomp]
  have he_flat : e.toRingHom.Flat := by
    let _ : Algebra (MvPolynomial Unit (ZMod p)) (ZMod p)[X] := e.toRingHom.toAlgebra
    exact RingHom.Flat.of_bijective e.bijective
  have he_symm_flat : e.symm.toRingHom.Flat := by
    let _ : Algebra (ZMod p)[X] (MvPolynomial Unit (ZMod p)) := e.symm.toRingHom.toAlgebra
    exact RingHom.Flat.of_bijective e.symm.bijective
  exact he_symm_flat.comp (hflat_mv.comp he_flat)

private lemma finite_frobenius_zmod_polynomial (p : ℕ) [hp : Fact p.Prime] :
    (frobenius (ZMod p)[X] p).Finite := by
  have hexp : ExpChar (ZMod p) p := .prime hp.out
  have hbij : Function.Bijective (frobenius (ZMod p) p) := by
    have hinj : Function.Injective (frobenius (ZMod p) p) := (frobenius (ZMod p) p).injective
    exact ⟨hinj, Finite.injective_iff_surjective.mp hinj⟩
  have hfin_k : (frobenius (ZMod p) p).Finite :=
    RingHom.Finite.of_surjective (frobenius (ZMod p) p) hbij.2
  have hfin_mv := MvPolynomial.finite_frobenius_of_fFinite (k := ZMod p) (σ := Unit) p hfin_k
  let e : MvPolynomial Unit (ZMod p) ≃+* (ZMod p)[X] :=
    (MvPolynomial.uniqueAlgEquiv (ZMod p) Unit).toRingEquiv
  have hcomp : frobenius (ZMod p)[X] p =
      (e.toRingHom.comp (frobenius (MvPolynomial Unit (ZMod p)) p)).comp e.symm.toRingHom := by
    ext x <;> simp [frobenius_def]
  rw [hcomp]
  exact RingHom.Finite.comp (RingHom.Finite.comp (RingHom.Finite.of_surjective _ e.surjective)
    hfin_mv) (RingHom.Finite.of_surjective _ e.symm.surjective)

/-- Over `(ZMod p)[X]` (`[Fact p.Prime]`), `(Ideal.span {Polynomial.X}).testIdeal p c = ⊤` for all
`c < 1`. -/
theorem testIdeal_span_X_eq_top_of_lt_one (p : ℕ) [Fact p.Prime] {c : ℝ} (hc : c < 1) :
    (_root_.Ideal.span {Polynomial.X} : _root_.Ideal (ZMod p)[X]).testIdeal p c = ⊤ := by
  have hp_ne : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  by_cases hc0 : c ≤ 0
  · exact _root_.Ideal.testIdeal_of_nonpos hp_ne _ hc0
  · have hgap : 0 < 1 - c := sub_pos.mpr hc
    obtain ⟨e₀, he₀_nat⟩ := exists_nat_gt (1 / (1 - c))
    have he₀_pow : 1 / (1 - c) < (p : ℝ) ^ e₀ :=
      he₀_nat.trans (by exact_mod_cast Nat.lt_pow_self (Fact.out : p.Prime).one_lt)
    let e : ℕ+ := ⟨e₀ + 1, Nat.succ_pos e₀⟩
    have hp_gt1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
    have hpe_gt : 1 < (1 - c) * (p : ℝ) ^ (e : ℕ) := by
      have hle_pow : (p : ℝ) ^ e₀ ≤ (p : ℝ) ^ (e : ℕ) :=
        pow_le_pow_right₀ hp_gt1 (Nat.le_succ e₀)
      have hlt' : 1 / (1 - c) < (p : ℝ) ^ (e : ℕ) := lt_of_lt_of_le he₀_pow hle_pow
      have h1 := (div_lt_iff₀ hgap).mp hlt'
      linarith
    have hpe_pos : 1 ≤ p ^ (e : ℕ) := Nat.one_le_pow (e : ℕ) p (Fact.out : p.Prime).pos
    have hceil_lt : ⌈c * (p : ℝ) ^ (e : ℕ)⌉₊ < p ^ (e : ℕ) := by
      have hle : ⌈c * (p : ℝ) ^ (e : ℕ)⌉₊ ≤ p ^ (e : ℕ) - 1 := by
        refine Nat.ceil_le.mpr ?_
        rw [Nat.cast_sub hpe_pos, Nat.cast_pow, Nat.cast_one]
        linarith
      omega
    rw [_root_.Ideal.testIdeal_def, eq_top_iff]
    exact (frobeniusRoot_pow_span_X_eq_top p (e : ℕ) hceil_lt).ge.trans
      (le_iSup (fun k : ℕ+ ↦
        (((_root_.Ideal.span {Polynomial.X} : _root_.Ideal (ZMod p)[X]) ^
          ⌈c * (p : ℝ) ^ (k : ℕ)⌉₊).frobeniusRoot p (k : ℕ))) e)

/-- Over `(ZMod p)[X]` (`[Fact p.Prime]`), `1` is an $F$-jumping number of
`Ideal.span {Polynomial.X}`. -/
theorem mem_fJumpingNumbers_span_X (p : ℕ) [Fact p.Prime] :
    (1 : ℝ) ∈ (_root_.Ideal.span {Polynomial.X} : _root_.Ideal (ZMod p)[X]).fJumpingNumbers p := by
  let I : _root_.Ideal (ZMod p)[X] := _root_.Ideal.span {Polynomial.X}
  have hI_max : I.IsMaximal := isMaximal_span_X_zmod p
  have hle_I : I.testIdeal p 1 ≤ I := by
    rw [_root_.Ideal.testIdeal_def]
    refine iSup_le fun e ↦ ?_
    have hceil : ⌈(1 : ℝ) * (p : ℝ) ^ (e : ℕ)⌉₊ = p ^ (e : ℕ) := by
      rw [one_mul, ← Nat.cast_pow, Nat.ceil_natCast]
    rw [hceil]
    change (_root_.Ideal.span {Polynomial.X} ^ p ^ (e : ℕ)).frobeniusRoot p (e : ℕ) ≤ I
    rw [_root_.Ideal.span_singleton_pow, ← _root_.Ideal.span_singleton_bracketPow]
    exact _root_.Ideal.frobeniusRoot_bracketPow_le p (e : ℕ) I
  have hne_top : I.testIdeal p 1 ≠ ⊤ := fun htop ↦ hI_max.ne_top (top_le_iff.mp (htop ▸ hle_I))
  refine ⟨zero_lt_one, fun c' _ hc'_lt hEq ↦ hne_top ?_⟩
  rw [← hEq, testIdeal_span_X_eq_top_of_lt_one p hc'_lt]

/-- **Constructive $F$-pure threshold of a smooth coordinate**: over `(ZMod p)[X]`
(`[Fact p.Prime]`), `(Ideal.span {Polynomial.X}).fPureThreshold p = 1`. -/
theorem fPureThreshold_span_X (p : ℕ) [Fact p.Prime] :
    (_root_.Ideal.span {Polynomial.X} : _root_.Ideal (ZMod p)[X]).fPureThreshold p = 1 := by
  let I : _root_.Ideal (ZMod p)[X] := _root_.Ideal.span {Polynomial.X}
  have h1 : (1 : ℝ) ∈ I.fJumpingNumbers p := mem_fJumpingNumbers_span_X p
  rw [_root_.Ideal.fPureThreshold_def]
  refine le_antisymm (csInf_le ⟨0, fun c hc ↦ hc.1.le⟩ h1) (le_csInf ⟨1, h1⟩ fun c hc ↦ ?_)
  by_contra hlt
  have hc_lt1 : c < 1 := not_le.mp hlt
  have htop := testIdeal_span_X_eq_top_of_lt_one p hc_lt1
  have h0 : I.testIdeal p 0 = ⊤ := I.testIdeal_zero (Fact.out : p.Prime).ne_zero
  exact hc.2 0 le_rfl hc.1 (h0.trans htop.symm)

private lemma mem_fJumpingNumbers_span_X_iff_aux (p : ℕ) [Fact p.Prime]
    (hflat : (frobenius (ZMod p)[X] p).Flat) (hfin : (frobenius (ZMod p)[X] p).Finite)
    (hx_nzd : (Polynomial.X : (ZMod p)[X]) ∈ nonZeroDivisors (ZMod p)[X]) :
    ∀ k : ℕ, ∀ c : ℝ, c ≤ (k : ℝ) →
      (c ∈ (_root_.Ideal.span {Polynomial.X} : _root_.Ideal (ZMod p)[X]).fJumpingNumbers p ↔
        ∃ n : ℕ, 1 ≤ n ∧ (n : ℝ) = c)
  | 0, c, hc => by
    push_cast at hc
    constructor
    · intro hmem
      linarith [hmem.1]
    · rintro ⟨n, hn1, rfl⟩
      have hn : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
      linarith
  | k + 1, c, hc => by
    let I : _root_.Ideal (ZMod p)[X] := _root_.Ideal.span {Polynomial.X}
    by_cases hgt : 1 < c
    · have hle_k : c - 1 ≤ (k : ℝ) := by push_cast at hc; linarith
      rw [_root_.Ideal.mem_fJumpingNumbers_span_singleton_sub_one_iff p hflat hfin hx_nzd hgt,
        mem_fJumpingNumbers_span_X_iff_aux p hflat hfin hx_nzd k (c - 1) hle_k]
      constructor
      · rintro ⟨n, hn1, hn⟩
        refine ⟨n + 1, by omega, ?_⟩
        push_cast
        linarith
      · rintro ⟨n, hn1, rfl⟩
        have hn2 : 2 ≤ n := by
          have : (1 : ℝ) < (n : ℝ) := hgt
          have : 1 < n := by exact_mod_cast this
          omega
        refine ⟨n - 1, by omega, ?_⟩
        rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
    · push Not at hgt
      rcases lt_or_eq_of_le hgt with hlt | rfl
      · constructor
        · intro hmem
          have htop : I.testIdeal p c = ⊤ := testIdeal_span_X_eq_top_of_lt_one p hlt
          have h0 : I.testIdeal p 0 = ⊤ := I.testIdeal_zero (Fact.out : p.Prime).ne_zero
          exact False.elim (hmem.2 0 le_rfl hmem.1 (h0.trans htop.symm))
        · rintro ⟨n, hn1, rfl⟩
          have hn : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
          linarith
      · exact ⟨fun _ ↦ ⟨1, le_rfl, by norm_num⟩, fun _ ↦ mem_fJumpingNumbers_span_X p⟩

/-- **Exact $F$-jumping number spectrum of a smooth coordinate**: over `(ZMod p)[X]`
(`[Fact p.Prime]`), the $F$-jumping numbers of `(X)` are precisely the positive integers
`{1, 2, 3, ...}`. -/
theorem fJumpingNumbers_span_X (p : ℕ) [Fact p.Prime] :
    (_root_.Ideal.span {Polynomial.X} : _root_.Ideal (ZMod p)[X]).fJumpingNumbers p =
      { c : ℝ | ∃ n : ℕ, 1 ≤ n ∧ (n : ℝ) = c } := by
  have hflat := flat_frobenius_zmod_polynomial p
  have hfin := finite_frobenius_zmod_polynomial p
  have hx_nzd : (Polynomial.X : (ZMod p)[X]) ∈ nonZeroDivisors (ZMod p)[X] :=
    mem_nonZeroDivisors_of_ne_zero (Polynomial.X_ne_zero (R := ZMod p))
  ext c
  exact mem_fJumpingNumbers_span_X_iff_aux p hflat hfin hx_nzd ⌈c⌉₊ c (Nat.le_ceil c)

/-- **Constructive bounded-interval finiteness on `(ZMod p)[X]`**: for every `B : ℝ`,
`(Ideal.span {Polynomial.X}).fJumpingNumbers p ∩ Set.Iic B` is finite (proved under standard Lean
axioms). -/
theorem fJumpingNumbers_span_X_locallyFinite (p : ℕ) [Fact p.Prime] (B : ℝ) :
    ((_root_.Ideal.span {Polynomial.X} : _root_.Ideal (ZMod p)[X]).fJumpingNumbers p ∩
      Set.Iic B).Finite := by
  rw [fJumpingNumbers_span_X p]
  refine ((Finset.range (⌊max B 0⌋₊ + 1)).finite_toSet.image (Nat.cast : ℕ → ℝ)).subset ?_
  rintro c ⟨⟨n, _, rfl⟩, hcB⟩
  refine ⟨n, ?_, rfl⟩
  rw [Finset.mem_coe, Finset.mem_range, Nat.lt_succ_iff]
  exact Nat.le_floor (le_trans hcB (le_max_left B 0))

/-- **Constructive rationality on `(ZMod p)[X]`**: every $F$-jumping number of
`Ideal.span {Polynomial.X}` in `(ZMod p)[X]` is a positive rational number (proved under standard
Lean axioms). -/
theorem fJumpingNumbers_span_X_rat (p : ℕ) [Fact p.Prime] :
    ∀ c ∈ (_root_.Ideal.span {Polynomial.X} : _root_.Ideal (ZMod p)[X]).fJumpingNumbers p,
      ∃ q : ℚ, 0 < q ∧ (q : ℝ) = c := by
  rw [fJumpingNumbers_span_X p]
  rintro c ⟨n, hn1, rfl⟩
  exact ⟨(n : ℚ), by exact_mod_cast (by omega : 0 < n), by norm_cast⟩

-- Non-degenerate joint-hypothesis witness for `bms_fJumpingNumbers_span_singleton_locallyFinite`:
-- `(ZMod p)[X]` is a Noetherian ring of prime characteristic `p` with flat and finite Frobenius,
-- and `Polynomial.X` is a nonzero non-unit with nonempty $F$-jumping numbers.
example (p : ℕ) [Fact p.Prime] :
    IsNoetherianRing (ZMod p)[X] ∧ CharP (ZMod p)[X] p ∧
      (frobenius (ZMod p)[X] p).Flat ∧ (frobenius (ZMod p)[X] p).Finite ∧
      (Polynomial.X : (ZMod p)[X]) ≠ 0 ∧ ¬ IsUnit (Polynomial.X : (ZMod p)[X]) ∧
      ((_root_.Ideal.span {Polynomial.X} : _root_.Ideal (ZMod p)[X]).fJumpingNumbers p).Nonempty :=
  ⟨inferInstance, inferInstance, flat_frobenius_zmod_polynomial p,
    finite_frobenius_zmod_polynomial p, Polynomial.X_ne_zero, Polynomial.not_isUnit_X,
    ⟨1, mem_fJumpingNumbers_span_X p⟩⟩

example :
    let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
    Nontrivial (ZMod 5)[X] ∧ IsNoetherianRing (ZMod 5)[X] ∧ CharP (ZMod 5)[X] 5 ∧
      (frobenius (ZMod 5)[X] 5).Flat ∧ (frobenius (ZMod 5)[X] 5).Finite ∧
      (Polynomial.X : (ZMod 5)[X]) ≠ 0 ∧ ¬ IsUnit (Polynomial.X : (ZMod 5)[X]) ∧
      (1 : ℝ) ∈ (_root_.Ideal.span {Polynomial.X} : _root_.Ideal (ZMod 5)[X]).fJumpingNumbers 5 :=
  let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  ⟨inferInstance, inferInstance, inferInstance, flat_frobenius_zmod_polynomial 5,
    finite_frobenius_zmod_polynomial 5, Polynomial.X_ne_zero, Polynomial.not_isUnit_X,
    mem_fJumpingNumbers_span_X 5⟩

end Polynomial

/-! ### 2. Hypothesis-sharpness counterexample without `[IsNoetherianRing R]` -/

namespace AddMonoidAlgebra

open _root_.AddMonoidAlgebra

private lemma charP_nnrat (p : ℕ) [Fact p.Prime] :
    CharP (AddMonoidAlgebra (ZMod p) ℚ≥0) p := by
  constructor
  intro n
  have hcast : (n : AddMonoidAlgebra (ZMod p) ℚ≥0) =
      AddMonoidAlgebra.single (0 : ℚ≥0) (n : ZMod p) := by
    change (n : AddMonoidAlgebra (ZMod p) ℚ≥0) =
      (AddMonoidAlgebra.singleZeroRingHom (R := ZMod p) (M := ℚ≥0)) (n : ZMod p)
    rw [map_natCast]
  rw [hcast]
  constructor
  · intro h
    have h0 := congrArg (fun f : AddMonoidAlgebra (ZMod p) ℚ≥0 ↦ f.coeff 0) h
    simp only [AddMonoidAlgebra.coeff_single, AddMonoidAlgebra.coeff_zero,
      Finsupp.single_eq_same, Finsupp.zero_apply] at h0
    exact (CharP.cast_eq_zero_iff (ZMod p) p n).mp h0
  · intro h
    rw [(CharP.cast_eq_zero_iff (ZMod p) p n).mpr h, AddMonoidAlgebra.single_zero]

private noncomputable def scaleAddHom (a : ℚ≥0) : ℚ≥0 →+ ℚ≥0 :=
  AddMonoidHom.mulLeft a

private lemma scaleAddHom_comp (a b : ℚ≥0) :
    (scaleAddHom a).comp (scaleAddHom b) = scaleAddHom (a * b) := by
  ext q
  simp [scaleAddHom, mul_assoc]

private lemma scaleAddHom_one : scaleAddHom (1 : ℚ≥0) = AddMonoidHom.id ℚ≥0 := by
  ext q
  simp [scaleAddHom]

private lemma frobenius_eq_mapDomainRingHom_scale (p : ℕ) [Fact p.Prime]
    [CharP (AddMonoidAlgebra (ZMod p) ℚ≥0) p] :
    frobenius (AddMonoidAlgebra (ZMod p) ℚ≥0) p =
      AddMonoidAlgebra.mapDomainRingHom (ZMod p) (scaleAddHom (p : ℚ≥0)) := by
  refine RingHom.ext fun f ↦ ?_
  refine AddMonoidAlgebra.induction_linear f ?_ ?_ ?_
  · simp
  · intro f₁ f₂ hf₁ hf₂
    simp only [map_add, hf₁, hf₂]
  · intro q c
    simp only [frobenius_def, AddMonoidAlgebra.single_pow, ZMod.pow_card,
      mapDomainRingHom_apply, AddMonoidAlgebra.mapDomain_single, scaleAddHom,
      AddMonoidHom.coe_mulLeft, nsmul_eq_mul]

private lemma pow_prime_pow_eq_mapDomainRingHom (p : ℕ) [Fact p.Prime]
    [CharP (AddMonoidAlgebra (ZMod p) ℚ≥0) p] :
    ∀ e : ℕ, ∀ f : AddMonoidAlgebra (ZMod p) ℚ≥0,
      f ^ (p ^ e) = AddMonoidAlgebra.mapDomainRingHom (ZMod p) (scaleAddHom ((p : ℚ≥0) ^ e)) f
  | 0, f => by
    simp [scaleAddHom_one, AddMonoidAlgebra.mapDomainRingHom_id]
  | e + 1, f => by
    rw [pow_succ, pow_mul, pow_prime_pow_eq_mapDomainRingHom p e f]
    have hfrob : (AddMonoidAlgebra.mapDomainRingHom (ZMod p) (scaleAddHom ((p : ℚ≥0) ^ e)) f) ^ p =
        frobenius (AddMonoidAlgebra (ZMod p) ℚ≥0) p
          (AddMonoidAlgebra.mapDomainRingHom (ZMod p) (scaleAddHom ((p : ℚ≥0) ^ e)) f) := rfl
    rw [hfrob, frobenius_eq_mapDomainRingHom_scale p]
    change ((AddMonoidAlgebra.mapDomainRingHom (ZMod p) (scaleAddHom (p : ℚ≥0))).comp
      (AddMonoidAlgebra.mapDomainRingHom (ZMod p) (scaleAddHom ((p : ℚ≥0) ^ e)))) f = _
    rw [← AddMonoidAlgebra.mapDomainRingHom_comp, scaleAddHom_comp, pow_succ']

/-- **Bijectivity of Frobenius on `(ZMod p)[x^{ℚ≥0}]`**: over the monoid algebra
`AddMonoidAlgebra (ZMod p) ℚ≥0` (`[Fact p.Prime]`), there is a characteristic-`p` structure whose
Frobenius endomorphism is bijective, and therefore both flat and finite. -/
theorem frobenius_bijective_nnrat (p : ℕ) [hp : Fact p.Prime] :
    ∃ _ : CharP (AddMonoidAlgebra (ZMod p) ℚ≥0) p,
      Function.Bijective (frobenius (AddMonoidAlgebra (ZMod p) ℚ≥0) p) ∧
      (frobenius (AddMonoidAlgebra (ZMod p) ℚ≥0) p).Flat ∧
      (frobenius (AddMonoidAlgebra (ZMod p) ℚ≥0) p).Finite := by
  have hchar : CharP (AddMonoidAlgebra (ZMod p) ℚ≥0) p := charP_nnrat p
  refine ⟨hchar, ?_⟩
  have hp0 : (p : ℚ≥0) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  let invF : AddMonoidAlgebra (ZMod p) ℚ≥0 →+* AddMonoidAlgebra (ZMod p) ℚ≥0 :=
    AddMonoidAlgebra.mapDomainRingHom (ZMod p) (scaleAddHom (p : ℚ≥0)⁻¹)
  have hfg : frobenius (AddMonoidAlgebra (ZMod p) ℚ≥0) p ∘ invF = id := by
    funext f
    change (frobenius (AddMonoidAlgebra (ZMod p) ℚ≥0) p).comp invF f = f
    rw [frobenius_eq_mapDomainRingHom_scale p, ← AddMonoidAlgebra.mapDomainRingHom_comp,
      scaleAddHom_comp, mul_inv_cancel₀ hp0, scaleAddHom_one, AddMonoidAlgebra.mapDomainRingHom_id]
    rfl
  have hgf : invF ∘ frobenius (AddMonoidAlgebra (ZMod p) ℚ≥0) p = id := by
    funext f
    change invF.comp (frobenius (AddMonoidAlgebra (ZMod p) ℚ≥0) p) f = f
    rw [frobenius_eq_mapDomainRingHom_scale p, ← AddMonoidAlgebra.mapDomainRingHom_comp,
      scaleAddHom_comp, inv_mul_cancel₀ hp0, scaleAddHom_one, AddMonoidAlgebra.mapDomainRingHom_id]
    rfl
  have hbij : Function.Bijective (frobenius (AddMonoidAlgebra (ZMod p) ℚ≥0) p) :=
    Function.bijective_iff_has_inverse.mpr ⟨invF, congrFun hgf, congrFun hfg⟩
  have hflat : (frobenius (AddMonoidAlgebra (ZMod p) ℚ≥0) p).Flat := by
    let _ : Algebra (AddMonoidAlgebra (ZMod p) ℚ≥0) (AddMonoidAlgebra (ZMod p) ℚ≥0) :=
      (frobenius (AddMonoidAlgebra (ZMod p) ℚ≥0) p).toAlgebra
    exact RingHom.Flat.of_bijective hbij
  have hfin : (frobenius (AddMonoidAlgebra (ZMod p) ℚ≥0) p).Finite :=
    RingHom.Finite.of_surjective _ hbij.2
  exact ⟨hbij, hflat, hfin⟩

private lemma coeff_finset_sum_nnrat {ι : Type*} (p : ℕ) (S : Finset ι)
    (F : ι → AddMonoidAlgebra (ZMod p) ℚ≥0) (r : ℚ≥0) :
    (∑ i ∈ S, F i).coeff r = ∑ i ∈ S, (F i).coeff r := by
  classical
  induction S using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, AddMonoidAlgebra.coeff_add,
      Finsupp.add_apply, ih]

private lemma single_mul_cutoff_coeff_eq_zero (p : ℕ) (c : ℝ) (s : ℚ≥0) (u : ZMod p)
    (b : AddMonoidAlgebra (ZMod p) ℚ≥0) (hb : ∀ r : ℚ≥0, (r : ℝ) < c → b.coeff r = 0) :
    ∀ r : ℚ≥0, (r : ℝ) < c → (AddMonoidAlgebra.single s u * b).coeff r = 0 := by
  have hb_sum : b = ∑ t ∈ b.coeff.support, AddMonoidAlgebra.single t (b.coeff t) := by
    ext r
    rw [coeff_finset_sum_nnrat]
    by_cases hr : r ∈ b.coeff.support
    · rw [Finset.sum_eq_single r]
      · simp [AddMonoidAlgebra.coeff_single]
      · intro t _ htr
        rw [AddMonoidAlgebra.coeff_single, Finsupp.single_eq_of_ne htr.symm]
      · intro hnot
        exact (hnot hr).elim
    · rw [Finsupp.notMem_support_iff.mp hr, Finset.sum_eq_zero]
      intro t ht
      rw [AddMonoidAlgebra.coeff_single, Finsupp.single_eq_of_ne]
      rintro rfl
      exact hr ht
  intro r hr
  rw [hb_sum, Finset.mul_sum, coeff_finset_sum_nnrat]
  refine Finset.sum_eq_zero fun t ht ↦ ?_
  have ht_ge : c ≤ (t : ℝ) := by
    by_contra hlt
    push Not at hlt
    exact (Finsupp.mem_support_iff.mp ht) (hb t hlt)
  rw [AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.coeff_single,
    Finsupp.single_eq_of_ne]
  intro heq
  have hs_nonneg : (0 : ℝ) ≤ (s : ℝ) := NNRat.cast_nonneg s
  have hcast : (s : ℝ) + (t : ℝ) = (r : ℝ) := by exact_mod_cast heq.symm
  linarith

private def cutoffIdealNNRat (p : ℕ) (c : ℝ) : _root_.Ideal (AddMonoidAlgebra (ZMod p) ℚ≥0) where
  carrier := { f | ∀ r : ℚ≥0, (r : ℝ) < c → f.coeff r = 0 }
  add_mem' {a b} ha hb r hr := by
    rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, ha r hr, hb r hr, add_zero]
  zero_mem' r _ := by
    simp
  smul_mem' a {b} hb := by
    change ∀ r : ℚ≥0, (r : ℝ) < c → (a * b).coeff r = 0
    refine AddMonoidAlgebra.induction_linear a ?_ ?_ ?_
    · intro r _
      simp
    · intro a₁ a₂ ha₁ ha₂ r hr
      rw [add_mul, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, ha₁ r hr, ha₂ r hr, add_zero]
    · intro s u
      exact single_mul_cutoff_coeff_eq_zero p c s u b hb

private lemma testIdeal_span_single_one_le_cutoff (p : ℕ) [hp : Fact p.Prime] (c : ℝ) :
    (_root_.Ideal.span {AddMonoidAlgebra.single (1 : ℚ≥0) (1 : ZMod p)}).testIdeal p c ≤
      cutoffIdealNNRat p c := by
  let x : AddMonoidAlgebra (ZMod p) ℚ≥0 := AddMonoidAlgebra.single (1 : ℚ≥0) (1 : ZMod p)
  rw [_root_.Ideal.testIdeal_def]
  refine iSup_le fun e ↦ ?_
  rw [_root_.Ideal.frobeniusRoot_def]
  refine sInf_le ?_
  change _root_.Ideal.span {x} ^ ⌈c * (p : ℝ) ^ (e : ℕ)⌉₊ ≤
    (cutoffIdealNNRat p c).bracketPow (p ^ (e : ℕ))
  rw [_root_.Ideal.span_singleton_pow, _root_.Ideal.span_le, Set.singleton_subset_iff]
  set m : ℕ := ⌈c * (p : ℝ) ^ (e : ℕ)⌉₊
  set q : ℚ≥0 := (m : ℚ≥0) / ((p : ℚ≥0) ^ (e : ℕ))
  have hp_pos_r : (0 : ℝ) < (p : ℝ) ^ (e : ℕ) :=
    pow_pos (Nat.cast_pos.mpr hp.out.pos) (e : ℕ)
  have hq_ge : c ≤ (q : ℝ) := by
    dsimp only [q]
    push_cast
    rw [le_div_iff₀ hp_pos_r]
    exact Nat.le_ceil _
  have hy_mem : AddMonoidAlgebra.single q (1 : ZMod p) ∈ cutoffIdealNNRat p c := by
    change ∀ r : ℚ≥0, (r : ℝ) < c → (AddMonoidAlgebra.single q (1 : ZMod p)).coeff r = 0
    intro r hr
    rw [AddMonoidAlgebra.coeff_single, Finsupp.single_eq_of_ne]
    rintro rfl
    linarith
  have hpow_eq : (AddMonoidAlgebra.single q (1 : ZMod p)) ^ (p ^ (e : ℕ)) = x ^ m := by
    have hpe_ne : ((p : ℚ≥0) ^ (e : ℕ)) ≠ 0 :=
      pow_ne_zero _ (Nat.cast_ne_zero.mpr hp.out.ne_zero)
    rw [AddMonoidAlgebra.single_pow, one_pow, AddMonoidAlgebra.single_pow, one_pow]
    congr 1
    simp only [q, nsmul_eq_mul, mul_one, Nat.cast_pow, mul_div_cancel₀ _ hpe_ne]
  rw [← hpow_eq]
  exact _root_.Ideal.pow_mem_bracketPow hy_mem (p ^ (e : ℕ))

private lemma single_mem_frobeniusRoot_pow_nnrat (p : ℕ) [hp : Fact p.Prime] (e m : ℕ) {q : ℚ≥0}
    (hq : (m : ℚ≥0) / ((p : ℚ≥0) ^ e) ≤ q) :
    AddMonoidAlgebra.single q (1 : ZMod p) ∈
      ((_root_.Ideal.span {AddMonoidAlgebra.single (1 : ℚ≥0) (1 : ZMod p)}) ^ m).frobeniusRoot
        p e := by
  have hchar : CharP (AddMonoidAlgebra (ZMod p) ℚ≥0) p := charP_nnrat p
  let R := AddMonoidAlgebra (ZMod p) ℚ≥0
  let x : R := AddMonoidAlgebra.single (1 : ℚ≥0) (1 : ZMod p)
  rw [_root_.Ideal.frobeniusRoot_def, _root_.Ideal.mem_sInf]
  intro K hK
  have hxm : x ^ m ∈ K.bracketPow (p ^ e) :=
    hK (_root_.Ideal.pow_mem_pow (_root_.Ideal.mem_span_singleton_self x) m)
  let fe : R →+* R := AddMonoidAlgebra.mapDomainRingHom (ZMod p) (scaleAddHom ((p : ℚ≥0) ^ e))
  let invFe : R →+* R :=
    AddMonoidAlgebra.mapDomainRingHom (ZMod p) (scaleAddHom (((p : ℚ≥0) ^ e)⁻¹))
  have hpe_ne : ((p : ℚ≥0) ^ e) ≠ 0 := pow_ne_zero e (Nat.cast_ne_zero.mpr hp.out.ne_zero)
  have hinv_comp : invFe.comp fe = RingHom.id R := by
    dsimp only [invFe, fe]
    rw [← AddMonoidAlgebra.mapDomainRingHom_comp, scaleAddHom_comp, inv_mul_cancel₀ hpe_ne,
      scaleAddHom_one, AddMonoidAlgebra.mapDomainRingHom_id]
  have hbr_le : K.bracketPow (p ^ e) ≤ K.map fe := by
    rw [_root_.Ideal.bracketPow_def, _root_.Ideal.span_le]
    rintro _ ⟨a, ha, rfl⟩
    change a ^ (p ^ e) ∈ K.map fe
    rw [pow_prime_pow_eq_mapDomainRingHom p e a]
    exact _root_.Ideal.mem_map_of_mem fe ha
  have hxm_map : x ^ m ∈ K.map fe := hbr_le hxm
  have hinv_mem : invFe (x ^ m) ∈ K := by
    have hmap := _root_.Ideal.mem_map_of_mem invFe hxm_map
    rw [_root_.Ideal.map_map, hinv_comp, _root_.Ideal.map_id] at hmap
    exact hmap
  have hxm_single : x ^ m = AddMonoidAlgebra.single (m : ℚ≥0) (1 : ZMod p) := by
    rw [AddMonoidAlgebra.single_pow, one_pow, nsmul_eq_mul, mul_one]
  rw [hxm_single] at hinv_mem
  have hbase : AddMonoidAlgebra.single ((m : ℚ≥0) / ((p : ℚ≥0) ^ e)) (1 : ZMod p) ∈ K := by
    have hval : invFe (AddMonoidAlgebra.single (m : ℚ≥0) (1 : ZMod p)) =
        AddMonoidAlgebra.single ((m : ℚ≥0) / ((p : ℚ≥0) ^ e)) (1 : ZMod p) := by
      change AddMonoidAlgebra.mapDomain (scaleAddHom (((p : ℚ≥0) ^ e)⁻¹))
        (AddMonoidAlgebra.single (m : ℚ≥0) (1 : ZMod p)) = _
      rw [AddMonoidAlgebra.mapDomain_single]
      congr 1
      simp [scaleAddHom, div_eq_inv_mul]
    rwa [hval] at hinv_mem
  have hmul_eq : AddMonoidAlgebra.single (q - (m : ℚ≥0) / ((p : ℚ≥0) ^ e)) (1 : ZMod p) *
      AddMonoidAlgebra.single ((m : ℚ≥0) / ((p : ℚ≥0) ^ e)) (1 : ZMod p) =
      AddMonoidAlgebra.single q (1 : ZMod p) := by
    rw [AddMonoidAlgebra.single_mul_single, one_mul, tsub_add_cancel_of_le hq]
  rw [← hmul_eq]
  exact K.mul_mem_left _ hbase

/-- **Full positive-line $F$-jumping spectrum without `[IsNoetherianRing R]`**: over the
non-Noetherian perfect monoid algebra `(ZMod p)[x^{ℚ≥0}]` (`[Fact p.Prime]`), every positive real
number is an $F$-jumping number of `(x)`. -/
theorem fJumpingNumbers_span_single_one_nnrat (p : ℕ) [hp : Fact p.Prime] :
    (_root_.Ideal.span {AddMonoidAlgebra.single (1 : ℚ≥0) (1 : ZMod p)}).fJumpingNumbers p =
      Set.Ioi (0 : ℝ) := by
  let I := _root_.Ideal.span {AddMonoidAlgebra.single (1 : ℚ≥0) (1 : ZMod p)}
  ext c
  constructor
  · intro hc
    exact hc.1
  · intro hc_pos
    refine ⟨hc_pos, fun c' hc'_nonneg hc'_lt hEq ↦ ?_⟩
    obtain ⟨q_rat, hq_gt, hq_lt⟩ := exists_rat_btwn hc'_lt
    have hq_nonneg : (0 : ℚ) ≤ q_rat := by
      have : (0 : ℝ) ≤ (q_rat : ℝ) := le_trans hc'_nonneg hq_gt.le
      exact_mod_cast this
    let q : ℚ≥0 := ⟨q_rat, hq_nonneg⟩
    have hq_cast : (q : ℝ) = (q_rat : ℝ) := rfl
    have hgap : 0 < (q : ℝ) - c' := by rw [hq_cast]; linarith
    obtain ⟨e₀, he₀⟩ := exists_nat_gt (1 / ((q : ℝ) - c'))
    have he₀_pow : 1 / ((q : ℝ) - c') < (p : ℝ) ^ e₀ :=
      he₀.trans (by exact_mod_cast Nat.lt_pow_self hp.out.one_lt)
    let e : ℕ+ := ⟨e₀ + 1, Nat.succ_pos e₀⟩
    have hp_gt1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.out.pos
    have hpe_pos : (0 : ℝ) < (p : ℝ) ^ (e : ℕ) :=
      pow_pos (Nat.cast_pos.mpr hp.out.pos) (e : ℕ)
    have hlt_pe : 1 / ((q : ℝ) - c') < (p : ℝ) ^ (e : ℕ) :=
      lt_of_lt_of_le he₀_pow (pow_le_pow_right₀ hp_gt1 (Nat.le_succ e₀))
    have hmul_gt : 1 < ((q : ℝ) - c') * (p : ℝ) ^ (e : ℕ) := by
      have h1 := (div_lt_iff₀ hgap).mp hlt_pe
      linarith
    have hceil_le : (⌈c' * (p : ℝ) ^ (e : ℕ)⌉₊ : ℝ) ≤ (q : ℝ) * (p : ℝ) ^ (e : ℕ) := by
      have hceil_lt : (⌈c' * (p : ℝ) ^ (e : ℕ)⌉₊ : ℝ) < c' * (p : ℝ) ^ (e : ℕ) + 1 :=
        Nat.ceil_lt_add_one (mul_nonneg hc'_nonneg hpe_pos.le)
      linarith
    have hdiv_le_r : ((⌈c' * (p : ℝ) ^ (e : ℕ)⌉₊ : ℚ≥0) / ((p : ℚ≥0) ^ (e : ℕ)) : ℝ) ≤
        (q : ℝ) := by
      push_cast
      exact (div_le_iff₀ hpe_pos).mpr hceil_le
    have hdiv_le : (⌈c' * (p : ℝ) ^ (e : ℕ)⌉₊ : ℚ≥0) / ((p : ℚ≥0) ^ (e : ℕ)) ≤ q := by
      exact_mod_cast hdiv_le_r
    have hmem_c' : AddMonoidAlgebra.single q (1 : ZMod p) ∈ I.testIdeal p c' := by
      rw [_root_.Ideal.testIdeal_def]
      exact _root_.Ideal.mem_iSup_of_mem e (single_mem_frobeniusRoot_pow_nnrat p (e : ℕ) _ hdiv_le)
    have hmem_c : AddMonoidAlgebra.single q (1 : ZMod p) ∈ cutoffIdealNNRat p c :=
      testIdeal_span_single_one_le_cutoff p c (hEq ▸ hmem_c')
    have hzero : (AddMonoidAlgebra.single q (1 : ZMod p)).coeff q = 0 := hmem_c q hq_lt
    rw [AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same] at hzero
    exact one_ne_zero hzero

/-- **Hypothesis-sharpness counterexample for `[IsNoetherianRing R]`**: over the non-Noetherian
perfect ring `(ZMod p)[x^{ℚ≥0}]` (`[Fact p.Prime]`), Frobenius is flat and finite, yet for the
principal ideal `(x)`, the $F$-jumping numbers in `(-∞, 1]` are infinite and `√2` is an irrational
$F$-jumping number. -/
theorem not_locallyFinite_fJumpingNumbers_span_single_one_nnrat (p : ℕ) [Fact p.Prime] :
    let I := _root_.Ideal.span {AddMonoidAlgebra.single (1 : ℚ≥0) (1 : ZMod p)}
    ¬ (I.fJumpingNumbers p ∩ Set.Iic (1 : ℝ)).Finite ∧
      Real.sqrt 2 ∈ I.fJumpingNumbers p ∧ Irrational (Real.sqrt 2) := by
  intro I
  have hspec := fJumpingNumbers_span_single_one_nnrat p
  refine ⟨?_, ?_, irrational_sqrt_two⟩
  · rw [hspec]
    have hIoc : Set.Ioi (0 : ℝ) ∩ Set.Iic (1 : ℝ) = Set.Ioc (0 : ℝ) 1 := rfl
    rw [hIoc]
    exact Set.Ioc_infinite zero_lt_one
  · rw [hspec]
    exact Real.sqrt_pos.mpr zero_lt_two

end AddMonoidAlgebra

/-! ### 3. Hypersurface discreteness and rationality on general $F$-finite regular rings (BMS 2009)
-/

namespace Ideal

open _root_.Ideal

/-- **Bounded-interval finiteness (discreteness) of $F$-jumping numbers of hypersurfaces on general
$F$-finite regular rings** (M. Blickle, M. Mustață, and K. E. Smith, *F-thresholds of
hypersurfaces*, Trans. Amer. Math. Soc. **361** (2009), no. 12, 6549–6565, Theorem 1.1): over any
Noetherian commutative ring `R` of prime characteristic `p` with flat and finite Frobenius and any
element `g : R`, the set of $F$-jumping numbers of the principal ideal `Ideal.span {g}` has finite
intersection with every bounded interval `(-∞, B]`. -/
theorem bms_fJumpingNumbers_span_singleton_locallyFinite
    {R : Type u} [CommRing R] [IsNoetherianRing R] (p : ℕ) [Fact p.Prime] [CharP R p]
    (hflat : (frobenius R p).Flat) (hfin : (frobenius R p).Finite) (g : R) (B : ℝ) :
    ((_root_.Ideal.span {g}).fJumpingNumbers p ∩ Set.Iic B).Finite :=
  fJumpingNumbers_span_singleton_locallyFinite p hflat hfin g B

/-- **Rationality of $F$-jumping numbers of hypersurfaces on general $F$-finite regular rings**
(derived from `bms_fJumpingNumbers_span_singleton_locallyFinite` and
`PaperLib.Ideal.fJumpingNumbers_rat_of_locallyFinite`): every $F$-jumping number of
`Ideal.span {g}` is a strictly positive rational number. -/
theorem bms_fJumpingNumbers_span_singleton_rat
    {R : Type u} [CommRing R] [IsNoetherianRing R] (p : ℕ) [Fact p.Prime] [CharP R p]
    (hflat : (frobenius R p).Flat) (hfin : (frobenius R p).Finite) (g : R)
    {c : ℝ} (hc : c ∈ (_root_.Ideal.span {g}).fJumpingNumbers p) :
    ∃ q : ℚ, 0 < q ∧ (q : ℝ) = c :=
  fJumpingNumbers_rat_of_locallyFinite p hflat hfin (_root_.Ideal.span {g})
    (bms_fJumpingNumbers_span_singleton_locallyFinite p hflat hfin g) c hc

/-- Combined rationality and bounded-interval finiteness of `(Ideal.span {g}).fJumpingNumbers p` on
general $F$-finite regular Noetherian rings (Blickle–Mustață–Smith 2009, Theorem 1.1). -/
theorem bms_fJumpingNumbers_span_singleton_discrete_and_rat
    {R : Type u} [CommRing R] [IsNoetherianRing R] (p : ℕ) [Fact p.Prime] [CharP R p]
    (hflat : (frobenius R p).Flat) (hfin : (frobenius R p).Finite) (g : R) :
    (∀ c ∈ (_root_.Ideal.span {g}).fJumpingNumbers p, ∃ q : ℚ, 0 < q ∧ (q : ℝ) = c) ∧
      (∀ B : ℝ, ((_root_.Ideal.span {g}).fJumpingNumbers p ∩ Set.Iic B).Finite) :=
  ⟨fun _ hc ↦ bms_fJumpingNumbers_span_singleton_rat p hflat hfin g hc,
    bms_fJumpingNumbers_span_singleton_locallyFinite p hflat hfin g⟩

end Ideal

namespace AlgebraicGeometry.Scheme

open _root_.AlgebraicGeometry _root_.AlgebraicGeometry.Scheme

/-- **Scheme-level discreteness and rationality for locally principal ideal sheaves**: on any
quasi-compact scheme `Y` satisfying `Y.IsFFiniteRegularOfChar p`, for every locally principal ideal
sheaf `I : Y.IdealSheafData`, `Y.fJumpingNumbers p I` consists of positive rational numbers and has
finite intersection with every bounded interval `(-∞, B]`. -/
theorem fJumpingNumbers_locallyPrincipal_discrete_and_rat {p : ℕ} {Y : Scheme.{u}}
    [CompactSpace Y] (hY : Y.IsFFiniteRegularOfChar p) (I : Y.IdealSheafData)
    (hloc : ∀ y : Y, ∃ U : Y.affineOpens, y ∈ U.1 ∧
      ∃ g : Γ(Y, U.1), I.ideal U = _root_.Ideal.span {g}) :
    (∀ c ∈ Y.fJumpingNumbers p I, ∃ q : ℚ, 0 < q ∧ (q : ℝ) = c) ∧
      (∀ B : ℝ, (Y.fJumpingNumbers p I ∩ Set.Iic B).Finite) := by
  classical
  obtain ⟨_, hYU⟩ := hY
  choose U hyU hprin using hloc
  have hcov_all : Set.univ ⊆ ⋃ y : Y, (U y).1.1 := fun y _ ↦ Set.mem_iUnion.mpr ⟨y, hyU y⟩
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover (fun y : Y ↦ ((U y).1 : Set Y))
    (fun y ↦ (U y).1.2) hcov_all
  have hcov : ⨆ y : s, (U y.1).1 = ⊤ := by
    rw [← TopologicalSpace.Opens.coe_inj, TopologicalSpace.Opens.coe_iSup,
      TopologicalSpace.Opens.coe_top, Set.eq_univ_iff_forall]
    intro x
    obtain ⟨y, hys, hxy⟩ := Set.mem_iUnion₂.mp (hs (Set.mem_univ x))
    exact Set.mem_iUnion.mpr ⟨⟨y, hys⟩, hxy⟩
  have hunion := Y.fJumpingNumbers_eq_iUnion_of_iSup_eq_top ⟨‹_›, hYU⟩ (fun y : s ↦ U y.1) hcov I
  rw [hunion]
  refine ⟨fun c hc ↦ ?_, fun B ↦ ?_⟩
  · obtain ⟨y, hy⟩ := Set.mem_iUnion.mp hc
    have hne : ((U y.1).1 : Set Y).Nonempty := ⟨y.1, hyU y.1⟩
    obtain ⟨_, _, hflat, hfin⟩ := hYU (U y.1) hne
    obtain ⟨g, hg⟩ := hprin y.1
    rw [hg] at hy
    exact Ideal.bms_fJumpingNumbers_span_singleton_rat p hflat hfin g hy
  · rw [Set.iUnion_inter]
    refine Set.finite_iUnion fun y : s ↦ ?_
    have hne : ((U y.1).1 : Set Y).Nonempty := ⟨y.1, hyU y.1⟩
    obtain ⟨_, _, hflat, hfin⟩ := hYU (U y.1) hne
    obtain ⟨g, hg⟩ := hprin y.1
    rw [hg]
    exact Ideal.bms_fJumpingNumbers_span_singleton_locallyFinite p hflat hfin g B

end AlgebraicGeometry.Scheme

/-! ### 4. Explicit hypersurface $F$-pure thresholds under standard Lean axioms -/

namespace MvPolynomial

open _root_.MvPolynomial

/-- **Exact $F$-pure threshold of the cusp `x^2 + y^3` in `(ZMod p)[x, y]`**
(M. Mustață, S. Takagi, and K.-i. Watanabe, *F-thresholds and Bernstein-Sato polynomials*,
European Congress of Mathematics, Eur. Math. Soc., Zürich (2005), pp. 341–364, Example 4.3; proved
under standard Lean axioms): for any prime `p ≥ 5`, `fpt(x^2 + y^3)` equals `5 / 6` when
`p ≡ 1 (mod 6)` and `5 / 6 - 1 / (6 p)` otherwise (`p ≡ 5 (mod 6)`). -/
theorem mtw_fPureThreshold_cusp (p : ℕ) [Fact p.Prime] (hp5 : 5 ≤ p) :
    (_root_.Ideal.span {(MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 3 :
      MvPolynomial (Fin 2) (ZMod p))}).fPureThreshold p =
      if p % 6 = 1 then 5 / 6 else 5 / 6 - 1 / (6 * (p : ℝ)) :=
  fPureThreshold_cusp p hp5

/-- **Exact $F$-pure threshold of the diagonal hypersurface `x^5 + y^4` in `(ZMod p)[x, y]`**
(D. J. Hernández, *F-invariants of diagonal hypersurfaces*, Proc. Amer. Math. Soc. **143** (2015),
no. 1, 87–104, Theorem 3.1; proved under standard Lean axioms): for any prime `p` with
`p % 20 = 1 ∨ p % 20 = 19`, `fpt(x^5 + y^4)` equals `9 / 20` if `p % 20 = 1` and
`(9 p - 11) / (20 p)` if `p % 20 = 19`. -/
theorem hernandez_fPureThreshold_five_four (p : ℕ) [Fact p.Prime]
    (hp : p % 20 = 1 ∨ p % 20 = 19) :
    (_root_.Ideal.span {(MvPolynomial.X 0 ^ 5 + MvPolynomial.X 1 ^ 4 :
      MvPolynomial (Fin 2) (ZMod p))}).fPureThreshold p =
      if p % 20 = 1 then 9 / 20 else (9 * (p : ℝ) - 11) / (20 * (p : ℝ)) :=
  fPureThreshold_five_four p hp

/-- **Exact $F$-pure threshold of `x^5 + x^3 y^2 + y^4` in `(ZMod p)[x, y]`**
(M. Mustață, S. Takagi, and K.-i. Watanabe, *F-thresholds and Bernstein-Sato polynomials*,
European Congress of Mathematics, Eur. Math. Soc., Zürich (2005), pp. 341–364, Example 4.5; proved
under standard Lean axioms): for any prime `p` with `p % 20 = 1 ∨ p % 20 = 19`,
`fpt(x^5 + x^3 y^2 + y^4)` equals `9 / 20` if `p % 20 = 1` and `(9 p - 11) / (20 (p - 1))` if
`p % 20 = 19`. -/
theorem mtw_fPureThreshold_deformed_four_five (p : ℕ) [Fact p.Prime]
    (hp : p % 20 = 1 ∨ p % 20 = 19) :
    (_root_.Ideal.span {(MvPolynomial.X 0 ^ 5 + MvPolynomial.X 0 ^ 3 * MvPolynomial.X 1 ^ 2 +
      MvPolynomial.X 1 ^ 4 : MvPolynomial (Fin 2) (ZMod p))}).fPureThreshold p =
      if p % 20 = 1 then 9 / 20 else (9 * (p : ℝ) - 11) / (20 * ((p : ℝ) - 1)) :=
  fPureThreshold_deformed_four_five p hp

/-- **Strict separation of $F$-pure thresholds at `p ≡ 19 (mod 20)`** (proved under standard Lean
axioms): for every prime `p` with `p % 20 = 19`,
`fpt(x^5 + y^4) = 9 / 20 - 11 / (20 p) < fpt(x^5 + x^3 y^2 + y^4)`. -/
theorem fPureThreshold_five_four_lt_deformed_of_mod_twenty_eq_nineteen (p : ℕ) [Fact p.Prime]
    (hp : p % 20 = 19) :
    (_root_.Ideal.span {(MvPolynomial.X 0 ^ 5 + MvPolynomial.X 1 ^ 4 :
      MvPolynomial (Fin 2) (ZMod p))}).fPureThreshold p = 9 / 20 - 11 / (20 * (p : ℝ)) ∧
    9 / 20 - 11 / (20 * (p : ℝ)) <
      (_root_.Ideal.span {(MvPolynomial.X 0 ^ 5 + MvPolynomial.X 0 ^ 3 * MvPolynomial.X 1 ^ 2 +
        MvPolynomial.X 1 ^ 4 : MvPolynomial (Fin 2) (ZMod p))}).fPureThreshold p := by
  have h19_ne : p % 20 ≠ 1 := by omega
  have hf := hernandez_fPureThreshold_five_four p (Or.inr hp)
  have hg := mtw_fPureThreshold_deformed_four_five p (Or.inr hp)
  simp only [h19_ne, ↓reduceIte] at hf hg
  have hp19 : 19 ≤ p := by omega
  have hp_real : (19 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp19
  have hp1_pos : (0 : ℝ) < (p : ℝ) - 1 := by linarith
  refine ⟨?_, ?_⟩
  · rw [hf]
    field_simp
  · rw [hg]
    have hdiff : (9 * (p : ℝ) - 11) / (20 * ((p : ℝ) - 1)) - (9 / 20 - 11 / (20 * (p : ℝ))) =
        (9 * (p : ℝ) - 11) / (20 * (p : ℝ) * ((p : ℝ) - 1)) := by
      field_simp
      ring
    have hnum_pos : 0 < 9 * (p : ℝ) - 11 := by linarith
    have hden_pos : 0 < 20 * (p : ℝ) * ((p : ℝ) - 1) := by positivity
    have hquot_pos : 0 < (9 * (p : ℝ) - 11) / (20 * (p : ℝ) * ((p : ℝ) - 1)) :=
      div_pos hnum_pos hden_pos
    linarith

end MvPolynomial

end PaperLib

end
