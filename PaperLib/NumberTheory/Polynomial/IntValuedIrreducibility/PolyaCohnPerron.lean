/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Complex.Norm
public import PaperLib.NumberTheory.BhargavaFactorial.Factorial
public import PaperLib.NumberTheory.Polynomial.IntValuedIrreducibility.IntValuedBasis

import Mathlib.Analysis.Complex.Polynomial.Basic
import TauCeti.Analysis.Complex.Conformal.Rouche
import TauCeti.Analysis.Polynomial.Order
import TauCeti.NumberTheory.NewtonPolygon.Irreducible

/-!
# Pólya–Bhargava Fixed Divisors and Dominant-Coefficient Irreducibility in `ℤ[X]`

This module develops two classical arithmetic theories for univariate integer polynomials under
standard Lean axioms: Pólya–Bhargava fixed divisors with generalized factorials, and dominant-
coefficient / prime-value / Newton-polygon irreducibility criteria in `ℤ[X]`.

## Main definitions

* `PaperLib.NumberTheory.Polynomial.fixedDivisorNat`: the nonnegative fixed divisor `d(f) : ℕ` of
  an integer polynomial `f : ℤ[X]`, defined as the absolute norm of its value ideal.

## Main results

* `PaperLib.NumberTheory.Polynomial.span_fixedDivisorNat`,
  `PaperLib.NumberTheory.Polynomial.dvd_fixedDivisorNat_iff`, and
  `PaperLib.NumberTheory.Polynomial.C_inv_mul_map_mem_intValued_iff_dvd_fixedDivisorNat`: principal
  value-ideal generation, divisibility, and membership in `intValuedSubring`.
* `PaperLib.NumberTheory.Polynomial.bhargavaFactorial_dvd_of_fixed_subset`,
  `PaperLib.NumberTheory.Polynomial.bhargavaFactorial_affine_dvd_of_fixed`,
  `PaperLib.NumberTheory.Polynomial.fixedDivisorNat_dvd_factorial_mul_content`,
  `PaperLib.NumberTheory.Polynomial.fixedDivisorNat_dvd_factorial_of_isPrimitive`, and
  `PaperLib.NumberTheory.Polynomial.fixedDivisor_factorial_polya`: Bhargava's subset-factorial
  fixed-divisor theorem and Pólya's factorial bound.
* `PaperLib.NumberTheory.Polynomial.perron_root_count_lt_one`,
  `PaperLib.NumberTheory.Polynomial.perron_irreducible_of_dominantCoeff`, and
  `PaperLib.NumberTheory.Polynomial.perronCohn_irreducibility_dominantCoeff`: Perron's Rouché root
  distribution and dominant-coefficient irreducibility theorem.
* `PaperLib.NumberTheory.Polynomial.murty_root_norm_lt_of_re_nonneg`,
  `PaperLib.NumberTheory.Polynomial.murty_irreducible_of_prime_eval`, and
  `PaperLib.NumberTheory.Polynomial.cohn_base_irreducible_of_prime`: Murty's right half-plane
  root bound and prime-value criterion, and Cohn's base-`b` theorem (`b ≥ 3`).
* `PaperLib.NumberTheory.Polynomial.dumas_newtonPolygon_irreducible_int`: Dumas's `p`-adic Newton
  polygon irreducibility criterion in `ℤ[X]`.

## Implementation notes

The nonnegative fixed divisor `fixedDivisorNat f` is defined directly via `Mathlib`'s
`Ideal.absNorm (Ideal.span (Set.range fun a : ℤ ↦ f.eval a))`, and the fixed-divisor and
irreducibility results build directly on `PaperLib.NumberTheory.Polynomial.intValuedSubring`,
`Int.bhargavaFactorial`, `TauCeti.rouche_add`, and
`Polynomial.irreducible_of_forall_mem_newtonSlopes_eq_div`.

## References

* [S. Lang, *Algebra*][serge_lang_algebra] (2002), Springer New York, NY, Ch. IV,
  doi:10.1007/978-1-4613-0041-0, ISBN 978-0-387-95385-4.
* [J. Neukirch, *Algebraic number theory*][neukirch_1999] (1999), Springer-Verlag, Berlin,
  Ch. II, Section 6, doi:10.1007/978-3-662-03983-0, ISBN 3-540-65399-6.
* [W. Rudin, *Real and Complex Analysis*][rudin_1987] (1987), McGraw-Hill, Ch. 10,
  ISBN 0-07-100276-6.
* G. Dumas, *Sur quelques cas d'irréductibilité des polynômes à coefficients rationnels*,
  J. Math. Pures Appl. (6) 2 (1906), 191–258.
* O. Perron, *Neue Kriterien für die Irreduzibilität algebraischer Gleichungen*,
  J. Reine Angew. Math. 132 (1907), 288–307.
* M. Bhargava, *P-orderings and polynomial functions on arbitrary subsets of Dedekind rings*,
  J. Reine Angew. Math. 490 (1997), 101–127.
* M. R. Murty, *Prime numbers and irreducible polynomials*,
  Amer. Math. Monthly 109 (2002), no. 5, 452–458.

## Tags

fixed divisor, Bhargava factorial, Perron criterion, Cohn criterion, Murty criterion, Dumas
criterion
-/

public section

open Polynomial
open scoped BigOperators Nat

namespace PaperLib.NumberTheory.Polynomial

/-! ### Section 1: Pólya–Bhargava Fixed Divisors and Generalized Factorials -/

/-- The nonnegative fixed divisor `d(f) : ℕ` of an integer polynomial `f : ℤ[X]`. -/
noncomputable def fixedDivisorNat (f : ℤ[X]) : ℕ :=
  (Ideal.span (Set.range fun a : ℤ ↦ f.eval a)).absNorm

/-- Definitional unfolding of `fixedDivisorNat`. -/
theorem fixedDivisorNat_def (f : ℤ[X]) :
    fixedDivisorNat f = (Ideal.span (Set.range fun a : ℤ ↦ f.eval a)).absNorm := by
  rfl

/-- Over `ℤ`, the fixed-divisor ideal `Ideal.span (Set.range fun a : ℤ ↦ f.eval a)` is generated
by `fixedDivisorNat f`. -/
theorem span_fixedDivisorNat (f : ℤ[X]) :
    Ideal.span (Set.range fun a : ℤ ↦ f.eval a) = Ideal.span {(fixedDivisorNat f : ℤ)} :=
  (Int.ideal_span_absNorm_eq_self _).symm

/-- A natural number `m` divides `fixedDivisorNat f` if and only if `(m : ℤ)` divides `f.eval n`
for every integer `n`. -/
theorem dvd_fixedDivisorNat_iff {f : ℤ[X]} {m : ℕ} :
    m ∣ fixedDivisorNat f ↔ ∀ n : ℤ, (m : ℤ) ∣ f.eval n := by
  have h1 : Ideal.span (Set.range fun a : ℤ ↦ f.eval a) ≤ Ideal.span {(m : ℤ)} ↔
      ∀ n : ℤ, (m : ℤ) ∣ f.eval n := by
    rw [Ideal.span_le, Set.range_subset_iff]
    simp [Ideal.mem_span_singleton]
  rw [← h1, span_fixedDivisorNat, Ideal.span_singleton_le_span_singleton, Int.natCast_dvd_natCast]

/-- The fixed divisor of `0 : ℤ[X]` is `0`. -/
@[simp]
theorem fixedDivisorNat_zero : fixedDivisorNat (0 : ℤ[X]) = 0 := by
  rw [fixedDivisorNat_def]
  have h0 : Ideal.span (Set.range fun a : ℤ ↦ (0 : ℤ[X]).eval a) = ⊥ := by
    rw [eq_bot_iff, Ideal.span_le, Set.range_subset_iff]
    intro a
    simp
  rw [h0, Ideal.absNorm_bot]

/-- The fixed divisor of `1 : ℤ[X]` is `1`. -/
@[simp]
theorem fixedDivisorNat_one : fixedDivisorNat (1 : ℤ[X]) = 1 := by
  rw [fixedDivisorNat_def]
  have h1 : Ideal.span (Set.range fun a : ℤ ↦ (1 : ℤ[X]).eval a) = ⊤ :=
    (Ideal.eq_top_iff_one _).mpr (Ideal.subset_span ⟨0, by simp⟩)
  rw [h1, Ideal.absNorm_top]

/-- The fixed divisor of a constant polynomial `C a` is `a.natAbs`. -/
theorem fixedDivisorNat_C (a : ℤ) : fixedDivisorNat (C a) = a.natAbs := by
  rw [fixedDivisorNat_def]
  have h1 : Ideal.span (Set.range fun n : ℤ ↦ (C a).eval n) = Ideal.span {(a.natAbs : ℤ)} := by
    have hspan : Ideal.span {a} = Ideal.span {(a.natAbs : ℤ)} := by
      rw [Ideal.span_singleton_eq_span_singleton]
      exact Int.associated_natAbs a
    rw [← hspan]
    apply le_antisymm
    · rw [Ideal.span_le, Set.range_subset_iff]
      intro n
      simp
    · rw [Ideal.span_singleton_le_iff_mem]
      exact Ideal.subset_span ⟨0, by simp⟩
  rw [h1, Ideal.absNorm_span_natCast, Module.finrank_self, pow_one]

/-- The fixed divisor of a cast integer constant `(a : ℤ[X])` is `a.natAbs`. -/
@[simp]
theorem fixedDivisorNat_intCast (a : ℤ) : fixedDivisorNat (a : ℤ[X]) = a.natAbs := by
  simpa [Polynomial.C_eq_intCast] using fixedDivisorNat_C a

/-- `fixedDivisorNat f = 0` if and only if `f = 0`. -/
@[simp]
theorem fixedDivisorNat_eq_zero_iff {f : ℤ[X]} : fixedDivisorNat f = 0 ↔ f = 0 := by
  constructor
  · intro h0
    have hall : ∀ n : ℤ, f.eval n = 0 := fun n ↦ by
      have hd := (dvd_fixedDivisorNat_iff (f := f) (m := 0)).mp (by rw [h0]) n
      simpa using hd
    by_contra hf
    have hinf : (Set.univ : Set ℤ).Infinite := Set.infinite_univ
    have hsub : (Set.univ : Set ℤ) ⊆ (f.roots.toFinset : Set ℤ) := fun n _ ↦ by
      simpa [Polynomial.mem_roots hf] using hall n
    exact hinf ((f.roots.toFinset.finite_toSet).subset hsub)
  · rintro rfl
    exact fixedDivisorNat_zero

/-- For any `f : ℤ[X]` and positive integer `m : ℕ`, `m⁻¹ * f` belongs to `intValuedSubring`
if and only if `m` divides `fixedDivisorNat f`. -/
theorem C_inv_mul_map_mem_intValued_iff_dvd_fixedDivisorNat {f : ℤ[X]} {m : ℕ} (hm : 0 < m) :
    C (m : ℚ)⁻¹ * f.map (Int.castRingHom ℚ) ∈ intValuedSubring ↔ m ∣ fixedDivisorNat f := by
  rw [mem_intValuedSubring_iff, dvd_fixedDivisorNat_iff]
  have hmQ : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  refine forall_congr' fun n ↦ ?_
  simp only [Polynomial.eval_mul, Polynomial.eval_C, eval_map_intCast]
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨k, Int.cast_injective (α := ℚ) ?_⟩
    push_cast
    have hmul := congrArg (fun x : ℚ ↦ (m : ℚ) * x) hk
    simpa [hmQ] using hmul
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_⟩
    have hq : ((f.eval n : ℤ) : ℚ) = (m : ℚ) * (k : ℚ) := by exact_mod_cast hk
    rw [hq, ← mul_assoc, inv_mul_cancel₀ hmQ, one_mul]

private lemma exists_monic_basis_repr (b : ℕ → ℤ[X])
    (hmon : ∀ k, (b k).Monic) (hdeg : ∀ k, (b k).natDegree = k) :
    ∀ d : ℕ, ∀ f : ℤ[X], f.natDegree ≤ d →
      ∃ c : ℕ → ℤ, f = ∑ k ∈ Finset.range (d + 1), C (c k) * b k := by
  intro d
  induction d with
  | zero =>
    intro f hf
    have h0 : b 0 = 1 := Polynomial.eq_one_of_monic_natDegree_zero (hmon 0) (hdeg 0)
    refine ⟨fun _ ↦ f.coeff 0, ?_⟩
    rw [Finset.sum_range_one, h0, mul_one]
    exact Polynomial.eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hf)
  | succ d ih =>
    intro f hf
    let lead : ℤ := f.coeff (d + 1)
    let g : ℤ[X] := f - C lead * b (d + 1)
    have hg_deg : g.natDegree ≤ d := by
      refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ ?_
      have hk' : d + 1 ≤ k := Nat.succ_le_of_lt hk
      rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul]
      rcases eq_or_lt_of_le hk' with rfl | hlt
      · have hbd : (b (d + 1)).coeff (d + 1) = 1 := by
          have h1 := (hmon (d + 1)).leadingCoeff
          rw [Polynomial.leadingCoeff, hdeg (d + 1)] at h1
          exact h1
        simp [lead, hbd]
      · have hfk : f.coeff k = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hf hlt)
        have hbk : (b (d + 1)).coeff k = 0 :=
          Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [hdeg (d + 1)]; exact hlt)
        simp [hfk, hbk]
    obtain ⟨c, hc⟩ := ih g hg_deg
    refine ⟨fun k ↦ if k = d + 1 then lead else c k, ?_⟩
    rw [Finset.sum_range_succ]
    simp only [↓reduceIte]
    have hsum : ∑ k ∈ Finset.range (d + 1), C (if k = d + 1 then lead else c k) * b k = g := by
      rw [hc]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hne : k ≠ d + 1 := (Finset.mem_range.mp hk).ne
      simp [hne]
    rw [hsum]
    simp [g]

private lemma intValuation_le_exp_neg_iff_pow_dvd {p : ℕ} (hp : p.Prime) (k : ℕ) (z : ℤ) :
    (Int.heightOneSpectrum hp).intValuation z ≤ WithZero.exp (-(k : ℤ)) ↔
      (p : ℤ) ^ k ∣ z := by
  rw [(Int.heightOneSpectrum hp).intValuation_le_pow_iff_mem,
    Int.heightOneSpectrum_asIdeal, Ideal.span_singleton_pow, Ideal.mem_span_singleton]

/-- **Bhargava's generalized-factorial fixed-divisor theorem**: for any infinite subset `S ⊆ ℤ`
and any polynomial `f : ℤ[X]`, if a natural number `m` divides `f.eval x` for every `x ∈ S`, then
`(m : ℤ)` divides `(Int.bhargavaFactorial S f.natDegree : ℤ) * f.content`. -/
theorem bhargavaFactorial_dvd_of_fixed_subset {S : Set ℤ} (hS : S.Infinite) (f : ℤ[X])
    {m : ℕ} (hdiv : ∀ x ∈ S, (m : ℤ) ∣ f.eval x) :
    (m : ℤ) ∣ (Int.bhargavaFactorial S f.natDegree : ℤ) * f.content := by
  classical
  -- Step 1: Handle degenerate cases (`f = 0` or `m = 0`) and reduce to prime-power valuations.
  by_cases hf0 : f = 0
  · subst hf0; simp
  have hfc0 : f.content ≠ 0 := fun hc ↦ hf0 (Polynomial.content_eq_zero_iff.mp hc)
  have hfcNat0 : f.content.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hfc0
  by_cases hm0 : m = 0
  · exfalso
    have hsub : S ⊆ (f.roots.toFinset : Set ℤ) := fun x hx ↦ by
      have hz : f.eval x = 0 := by simpa [hm0] using hdiv x hx
      simpa [Polynomial.mem_roots hf0] using hz
    exact hS (f.roots.toFinset.finite_toSet.subset hsub)
  suffices hnat : m ∣ Int.bhargavaFactorial S f.natDegree * f.content.natAbs by
    have hz : (m : ℤ) ∣ ((Int.bhargavaFactorial S f.natDegree * f.content.natAbs : ℕ) : ℤ) :=
      Int.natCast_dvd_natCast.mpr hnat
    rw [Nat.cast_mul] at hz
    exact hz.trans (mul_dvd_mul_left _ (Int.natAbs_dvd.mpr dvd_rfl))
  have hrhs0 : Int.bhargavaFactorial S f.natDegree * f.content.natAbs ≠ 0 :=
    mul_ne_zero (Int.bhargavaFactorial_ne_zero S f.natDegree) hfcNat0
  rw [← Nat.factorization_le_iff_dvd hm0 hrhs0]
  intro p
  by_cases hp : p.Prime
  · have : Fact p.Prime := ⟨hp⟩
    rw [Nat.factorization_mul (Int.bhargavaFactorial_ne_zero S f.natDegree) hfcNat0,
      Finsupp.add_apply, Nat.factorization_def m hp,
      Nat.factorization_def (Int.bhargavaFactorial S f.natDegree) hp,
      Nat.factorization_def f.content.natAbs hp,
      Int.multiplicity_bhargavaFactorial S f.natDegree hp,
      ← Nat.padicValNat_def, ← Nat.padicValNat_def]
    -- Step 2: Expand `f` in the Newton basis associated to a `p`-ordering of `S`.
    set v := Int.heightOneSpectrum hp
    set e := padicValNat p m
    set d := f.natDegree
    set B := IsDedekindDomain.bhargavaVal v S d
    obtain ⟨seq, hseq⟩ := IsDedekindDomain.exists_isPOrdering v S hS
    let b : ℕ → ℤ[X] := fun k ↦ ∏ j ∈ Finset.range k, (X - C (seq j))
    have hb_mon : ∀ k, (b k).Monic := fun k ↦
      Polynomial.monic_prod_of_monic _ _ fun j _ ↦ Polynomial.monic_X_sub_C (seq j)
    have hb_deg : ∀ k, (b k).natDegree = k := fun k ↦ by
      dsimp only [b]
      rw [Polynomial.natDegree_prod_of_monic _ _ (fun j _ ↦ Polynomial.monic_X_sub_C (seq j))]
      simp only [Polynomial.natDegree_X_sub_C, Finset.sum_const, Finset.card_range, smul_eq_mul,
        mul_one]
    obtain ⟨c, hc⟩ := exists_monic_basis_repr b hb_mon hb_deg d f le_rfl
    have he_eval : ∀ x ∈ S, v.intValuation (f.eval x) ≤ WithZero.exp (-(e : ℤ)) := fun x hx ↦ by
      rw [intValuation_le_exp_neg_iff_pow_dvd hp]
      have hpe : (p : ℤ) ^ e ∣ (m : ℤ) := by
        have hpeN : p ^ e ∣ m := by
          dsimp only [e]
          rw [Nat.padicValNat_def]
          exact pow_multiplicity_dvd p m
        exact_mod_cast hpeN
      exact hpe.trans (hdiv x hx)
    have hbeval : ∀ k x, (b k).eval x = ∏ j ∈ Finset.range k, (x - seq j) := fun k x ↦ by
      simp [b, Polynomial.eval_prod]
    -- Step 3: Prove by strong induction that `p ^ e ∣ c k * (b k).eval (seq k)` for all `k ≤ d`.
    have hstep : ∀ k, k ≤ d →
        v.intValuation (c k * (b k).eval (seq k)) ≤ WithZero.exp (-(e : ℤ)) := by
      intro k
      induction k using Nat.strong_induction_on with
      | _ k ih =>
        intro hk
        have hfk : f.eval (seq k) =
            ∑ j ∈ Finset.range k, c j * (b j).eval (seq k) + c k * (b k).eval (seq k) := by
          have hfeval : f.eval (seq k) =
              ∑ j ∈ Finset.range (d + 1), c j * (b j).eval (seq k) := by
            conv_lhs => rw [hc]
            rw [← Polynomial.coe_evalRingHom, map_sum]
            simp
          rw [hfeval, ← Finset.sum_range_succ (fun j ↦ c j * (b j).eval (seq k)) k]
          refine (Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hk)) ?_).symm
          intro j hj hj'
          have hkj : k < j := by
            have := Finset.mem_range.mp hj
            have : ¬ j < k + 1 := fun h ↦ hj' (Finset.mem_range.mpr h)
            omega
          have hzero : (b j).eval (seq k) = 0 := by
            rw [hbeval]
            exact Finset.prod_eq_zero (Finset.mem_range.mpr hkj) (sub_self _)
          simp [hzero]
        have hsum_le : v.intValuation (∑ j ∈ Finset.range k, c j * (b j).eval (seq k)) ≤
            WithZero.exp (-(e : ℤ)) := by
          refine v.intValuation.map_sum_le fun j hj ↦ ?_
          have hjk : j < k := Finset.mem_range.mp hj
          have hmax := hseq.maximal_intValuation j (hseq.mem k)
          rw [map_mul]
          calc v.intValuation (c j) * v.intValuation ((b j).eval (seq k))
              ≤ v.intValuation (c j) * v.intValuation ((b j).eval (seq j)) := by
                rw [hbeval, hbeval]
                exact mul_le_mul_right hmax _
            _ = v.intValuation (c j * (b j).eval (seq j)) := (map_mul _ _ _).symm
            _ ≤ WithZero.exp (-(e : ℤ)) := ih j hjk (le_trans hjk.le hk)
        have hdiff : c k * (b k).eval (seq k) =
            f.eval (seq k) - ∑ j ∈ Finset.range k, c j * (b j).eval (seq k) := by
          linarith
        rw [hdiff, sub_eq_add_neg]
        exact (v.intValuation.map_add _ _).trans
          (max_le (he_eval (seq k) (hseq.mem k)) (by rw [Valuation.map_neg]; exact hsum_le))
    -- Step 4: Transfer the `p ^ (e - B)` divisibility from the Newton coefficients to `f.content`.
    have hc_dvd : ∀ k, k ≤ d → (p : ℤ) ^ (e - B) ∣ c k := fun k hk ↦ by
      by_cases hBe : B ≤ e
      · rw [← intValuation_le_exp_neg_iff_pow_dvd hp]
        have hbk : v.intValuation ((b k).eval (seq k)) =
            WithZero.exp (-(IsDedekindDomain.bhargavaVal v S k : ℤ)) := by
          rw [hbeval]
          exact IsDedekindDomain.intValuation_prod_eq_exp_neg_bhargavaVal hS hseq k
        have hmul : v.intValuation (c k) *
              WithZero.exp (-(IsDedekindDomain.bhargavaVal v S k : ℤ)) ≤
            WithZero.exp (-(e : ℤ)) := by
          rw [← hbk, ← map_mul]
          exact hstep k hk
        have hBk : IsDedekindDomain.bhargavaVal v S k ≤ B := IsDedekindDomain.bhargavaVal_mono hk
        have h1 : v.intValuation (c k) ≤
            WithZero.exp (-(e : ℤ)) * WithZero.exp ((IsDedekindDomain.bhargavaVal v S k : ℤ)) := by
          calc v.intValuation (c k)
              = v.intValuation (c k) *
                  (WithZero.exp (-(IsDedekindDomain.bhargavaVal v S k : ℤ)) *
                    WithZero.exp ((IsDedekindDomain.bhargavaVal v S k : ℤ))) := by
                rw [← WithZero.exp_add, neg_add_cancel, WithZero.exp_zero, mul_one]
            _ = (v.intValuation (c k) *
                  WithZero.exp (-(IsDedekindDomain.bhargavaVal v S k : ℤ))) *
                  WithZero.exp ((IsDedekindDomain.bhargavaVal v S k : ℤ)) := (mul_assoc _ _ _).symm
            _ ≤ WithZero.exp (-(e : ℤ)) *
                  WithZero.exp ((IsDedekindDomain.bhargavaVal v S k : ℤ)) :=
                mul_le_mul_left hmul _
        refine h1.trans ?_
        rw [← WithZero.exp_add, WithZero.exp_le_exp]
        omega
      · have h0 : e - B = 0 := by omega
        simp [h0]
    have hcoeff_dvd : ∀ i : ℕ, (p : ℤ) ^ (e - B) ∣ f.coeff i := fun i ↦ by
      rw [hc, ← Polynomial.lcoeff_apply, map_sum]
      refine Finset.dvd_sum fun k hk ↦ ?_
      rw [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul]
      exact dvd_mul_of_dvd_left (hc_dvd k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))) _
    have hcont_dvd : p ^ (e - B) ∣ f.content.natAbs := by
      have hzd : ((p ^ (e - B) : ℕ) : ℤ) ∣ f.content := by
        rw [Polynomial.content]
        refine Finset.dvd_gcd fun i _ ↦ ?_
        simpa using hcoeff_dvd i
      exact Int.natCast_dvd.mp hzd
    have hle_c : e - B ≤ padicValNat p f.content.natAbs := by
      rw [Nat.padicValNat_def]
      exact (multiplicity_dvd_iff_le hfcNat0).mp hcont_dvd
    omega
  · simp [Nat.factorization_eq_zero_of_not_prime _ hp]

/-- Affine arithmetic-progression specialization of Bhargava's theorem: if `m` divides `f.eval x`
for all `x` in `S = {a * t + b | t : ℤ}` (`1 ≤ a`), then
`(m : ℤ) ∣ (Int.bhargavaFactorial S f.natDegree : ℤ) * f.content` and
`Int.bhargavaFactorial S f.natDegree = a ^ f.natDegree * f.natDegree !`. -/
theorem bhargavaFactorial_affine_dvd_of_fixed {a : ℕ} (ha : 1 ≤ a) (b : ℤ) (f : ℤ[X])
    {m : ℕ} (hdiv : ∀ x ∈ {x : ℤ | ∃ t : ℤ, x = (a : ℤ) * t + b}, (m : ℤ) ∣ f.eval x) :
    (m : ℤ) ∣
        (Int.bhargavaFactorial {x : ℤ | ∃ t : ℤ, x = (a : ℤ) * t + b} f.natDegree : ℤ) *
          f.content ∧
      Int.bhargavaFactorial {x : ℤ | ∃ t : ℤ, x = (a : ℤ) * t + b} f.natDegree =
        a ^ f.natDegree * f.natDegree ! := by
  have hS : {x : ℤ | ∃ t : ℤ, x = (a : ℤ) * t + b}.Infinite := by
    have hinj : Function.Injective (fun t : ℤ ↦ (a : ℤ) * t + b) := fun t₁ t₂ h ↦ by
      have ha0 : (a : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr (by omega)
      exact mul_left_cancel₀ ha0 (add_right_cancel h)
    have hset : {x : ℤ | ∃ t : ℤ, x = (a : ℤ) * t + b} =
        Set.range (fun t : ℤ ↦ (a : ℤ) * t + b) := by
      ext x; simp [eq_comm]
    rw [hset]
    exact Set.infinite_range_of_injective hinj
  exact ⟨bhargavaFactorial_dvd_of_fixed_subset hS f hdiv,
    Int.bhargavaFactorial_affine ha b f.natDegree⟩

/-- **Pólya's fixed-divisor bound**: for every integer polynomial `f : ℤ[X]`, its fixed divisor
divides `(f.natDegree ! : ℤ) * f.content`. -/
theorem fixedDivisorNat_dvd_factorial_mul_content (f : ℤ[X]) :
    (fixedDivisorNat f : ℤ) ∣ (f.natDegree ! : ℤ) * f.content := by
  have h := bhargavaFactorial_dvd_of_fixed_subset Set.infinite_univ f (m := fixedDivisorNat f)
    (fun n _ ↦ (dvd_fixedDivisorNat_iff.mp dvd_rfl) n)
  rwa [Int.bhargavaFactorial_univ] at h

/-- For a primitive polynomial `f : ℤ[X]`, `fixedDivisorNat f ∣ f.natDegree !`. -/
theorem fixedDivisorNat_dvd_factorial_of_isPrimitive {f : ℤ[X]} (hf : f.IsPrimitive) :
    fixedDivisorNat f ∣ f.natDegree ! := by
  have h := fixedDivisorNat_dvd_factorial_mul_content f
  rw [Polynomial.isPrimitive_iff_content_eq_one.mp hf, mul_one] at h
  exact Int.natCast_dvd_natCast.mp h

/-- **Pólya–Bhargava fixed-divisor and generalized-factorial theorem**. -/
theorem fixedDivisor_factorial_polya {f : ℤ[X]} (hf : f ≠ 0) :
    0 < fixedDivisorNat f ∧
    Ideal.span (Set.range fun a : ℤ ↦ f.eval a) = Ideal.span {(fixedDivisorNat f : ℤ)} ∧
    (∀ m : ℕ, m ∣ fixedDivisorNat f ↔ ∀ n : ℤ, (m : ℤ) ∣ f.eval n) ∧
    ((fixedDivisorNat f : ℤ) ∣ (Int.bhargavaFactorial Set.univ f.natDegree : ℤ) * f.content ∧
      Int.bhargavaFactorial Set.univ f.natDegree = f.natDegree !) ∧
    (f.IsPrimitive → fixedDivisorNat f ∣ Int.bhargavaFactorial Set.univ f.natDegree) ∧
    (∀ {m : ℕ}, 0 < m →
      (C (m : ℚ)⁻¹ * f.map (Int.castRingHom ℚ) ∈ intValuedSubring ↔
        m ∣ fixedDivisorNat f)) :=
  ⟨Nat.pos_of_ne_zero (fixedDivisorNat_eq_zero_iff.not.mpr hf),
    span_fixedDivisorNat f,
    fun _ ↦ dvd_fixedDivisorNat_iff,
    ⟨by rw [Int.bhargavaFactorial_univ]; exact fixedDivisorNat_dvd_factorial_mul_content f,
      Int.bhargavaFactorial_univ f.natDegree⟩,
    fun hprim ↦ by
      rw [Int.bhargavaFactorial_univ]
      exact fixedDivisorNat_dvd_factorial_of_isPrimitive hprim,
    fun hm ↦ C_inv_mul_map_mem_intValued_iff_dvd_fixedDivisorNat hm⟩

/-- Example: `fixedDivisorNat (X * (X - 1)) = 2`. -/
theorem fixedDivisorNat_X_mul_X_sub_one : fixedDivisorNat (X * (X - 1) : ℤ[X]) = 2 := by
  apply Nat.dvd_antisymm
  · have hev : (X * (X - 1) : ℤ[X]).eval 2 = 2 := by simp
    have h := (dvd_fixedDivisorNat_iff (f := X * (X - 1))
      (m := fixedDivisorNat (X * (X - 1)))).mp dvd_rfl 2
    rw [hev] at h
    exact Int.natCast_dvd_natCast.mp h
  · rw [dvd_fixedDivisorNat_iff]
    intro n
    simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_one,
      Nat.cast_ofNat]
    rcases Int.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · exact ⟨k * (2 * k - 1), by ring⟩
    · exact ⟨(2 * k + 1) * k, by ring⟩

/-- Example: `fixedDivisorNat (X * (X - 1) * (X - 2)) = 6`. -/
theorem fixedDivisorNat_falling_three :
    fixedDivisorNat (X * (X - 1) * (X - 2) : ℤ[X]) = 6 := by
  apply Nat.dvd_antisymm
  · have hev : (X * (X - 1) * (X - 2) : ℤ[X]).eval 3 = 6 := by norm_num
    have h := (dvd_fixedDivisorNat_iff (f := X * (X - 1) * (X - 2))
      (m := fixedDivisorNat (X * (X - 1) * (X - 2)))).mp dvd_rfl 3
    rw [hev] at h
    exact Int.natCast_dvd_natCast.mp h
  · rw [dvd_fixedDivisorNat_iff]
    intro n
    simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_one,
      Polynomial.eval_ofNat, Nat.cast_ofNat]
    have h2 : (2 : ℤ) ∣ n * (n - 1) * (n - 2) := by
      rcases Int.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · exact ⟨k * (2 * k - 1) * (2 * k - 2), by ring⟩
      · exact ⟨(2 * k + 1) * k * (2 * k - 1), by ring⟩
    have h3 : (3 : ℤ) ∣ n * (n - 1) * (n - 2) := by
      have hmod : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
      rcases hmod with h | h | h
      · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (Int.dvd_of_emod_eq_zero h) _) _
      · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (Int.dvd_of_emod_eq_zero (by omega)) _) _
      · exact dvd_mul_of_dvd_right (Int.dvd_of_emod_eq_zero (by omega)) _
    have hcop : IsCoprime (2 : ℤ) 3 := by decide
    simpa [show (2 : ℤ) * 3 = 6 by norm_num] using hcop.mul_dvd h2 h3

/-- Example: `fixedDivisorNat (X ^ 2 + 1) = 1`. -/
theorem fixedDivisorNat_X_sq_add_one : fixedDivisorNat (X ^ 2 + 1 : ℤ[X]) = 1 := by
  apply Nat.dvd_antisymm
  · have hev : (X ^ 2 + 1 : ℤ[X]).eval 0 = 1 := by simp
    have h := (dvd_fixedDivisorNat_iff (f := X ^ 2 + 1)
      (m := fixedDivisorNat (X ^ 2 + 1))).mp dvd_rfl 0
    rw [hev] at h
    exact Int.natCast_dvd_natCast.mp h
  · exact one_dvd _

/-! ### Section 2: Perron, Murty–Cohn, and Dumas–Newton Polygon Irreducibility in `ℤ[X]` -/

private lemma analyticOrderNatAt_polynomial_eval {P : ℂ[X]} (hP : P ≠ 0) (z₀ : ℂ) :
    analyticOrderNatAt (fun z ↦ P.eval z) z₀ = P.rootMultiplicity z₀ := by
  rw [analyticOrderNatAt, Polynomial.analyticOrderAt_eval hP z₀, ENat.toNat_natCast]

private lemma finsum_ball_polynomial_eval_eq_card_roots {P : ℂ[X]} (hP : P ≠ 0) :
    (∑ᶠ z ∈ Metric.ball (0 : ℂ) 1, analyticOrderNatAt (fun z ↦ P.eval z) z) =
      (P.roots.filter (fun z ↦ ‖z‖ < 1)).card := by
  classical
  have hcongr : (∑ᶠ z ∈ Metric.ball (0 : ℂ) 1, analyticOrderNatAt (fun w ↦ P.eval w) z) =
      ∑ᶠ z ∈ Metric.ball (0 : ℂ) 1, P.roots.count z :=
    finsum_congr fun z ↦ by
      by_cases hz : z ∈ Metric.ball (0 : ℂ) 1 <;>
        simp [hz, analyticOrderNatAt_polynomial_eval hP z, Polynomial.count_roots]
  rw [hcongr]
  have hsupp : (Metric.ball (0 : ℂ) 1 ∩ Function.support fun z ↦ P.roots.count z) =
      (P.roots.toFinset.filter (fun z ↦ ‖z‖ < 1) : Set ℂ) ∩
        Function.support fun z ↦ P.roots.count z := by
    ext z
    simp only [Set.mem_inter_iff, Metric.mem_ball, dist_zero_right, Function.mem_support,
      ne_eq, Finset.mem_coe, Finset.mem_filter, Multiset.mem_toFinset, Multiset.count_eq_zero]
    tauto
  rw [finsum_mem_eq_sum_of_inter_support_eq _ hsupp]
  have hcard : (P.roots.filter (fun z ↦ ‖z‖ < 1)).card =
      ∑ z ∈ P.roots.toFinset.filter (fun z ↦ ‖z‖ < 1), P.roots.count z := by
    rw [← Multiset.toFinset_sum_count_eq]
    rw [← Finset.sum_subset (s₁ := (P.roots.filter (fun z ↦ ‖z‖ < 1)).toFinset)
      (s₂ := P.roots.toFinset.filter (fun z ↦ ‖z‖ < 1))]
    · refine Finset.sum_congr rfl fun z hz ↦ ?_
      have hlt : ‖z‖ < 1 := (Multiset.mem_filter.mp (Multiset.mem_toFinset.mp hz)).2
      rw [Multiset.count_filter_of_pos (p := fun w ↦ ‖w‖ < 1) hlt]
    · intro z hz
      obtain ⟨h1, h2⟩ := Multiset.mem_filter.mp (Multiset.mem_toFinset.mp hz)
      exact Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr h1, h2⟩
    · intro z hz hnot
      have ⟨h1, h2⟩ := Finset.mem_filter.mp hz
      exfalso
      exact hnot (Multiset.mem_toFinset.mpr
        (Multiset.mem_filter.mpr ⟨Multiset.mem_toFinset.mp h1, h2⟩))
  exact hcard.symm

private lemma complex_eval_norm_eq_prod_roots (p : ℤ[X]) (z : ℂ) :
    ‖(p.map (Int.castRingHom ℂ)).eval z‖ =
      ‖(p.leadingCoeff : ℂ)‖ *
        (((p.map (Int.castRingHom ℂ)).roots).map (fun r ↦ ‖z - r‖)).prod := by
  let P := p.map (Int.castRingHom ℂ)
  have heval : P.eval z = P.leadingCoeff * (P.roots.map (fun r ↦ z - r)).prod :=
    (IsAlgClosed.splits P).eval_eq_prod_roots z
  have hlc : P.leadingCoeff = (p.leadingCoeff : ℂ) := by
    by_cases hp : p = 0
    · simp [P, hp]
    · rw [Polynomial.leadingCoeff_map_of_injective Int.cast_injective]; rfl
  rw [heval, hlc, norm_mul]
  congr 1
  exact (map_multiset_prod (normHom (α := ℂ)) _).trans (by simp [P, Multiset.map_map])

private lemma map_intCast_complex_ne_zero {p : ℤ[X]} (hp : p ≠ 0) :
    p.map (Int.castRingHom ℂ) ≠ 0 := by
  intro h
  exact hp ((Polynomial.map_eq_zero_iff Int.cast_injective).mp h)

private lemma card_roots_map_intCast_complex (p : ℤ[X]) :
    (p.map (Int.castRingHom ℂ)).roots.card = p.natDegree := by
  rw [Polynomial.splits_iff_card_roots.mp (IsAlgClosed.splits _),
    Polynomial.natDegree_map_eq_of_injective Int.cast_injective]

private lemma multiset_prod_lt_one_of_lt_one {s : Multiset ℝ} (hne : s ≠ 0)
    (hnn : ∀ x ∈ s, 0 ≤ x) (hlt : ∀ x ∈ s, x < 1) : s.prod < 1 := by
  induction s using Multiset.induction_on with
  | empty => exact absurd rfl hne
  | cons a t ih =>
    rw [Multiset.prod_cons]
    have ha1 : a < 1 := hlt a (Multiset.mem_cons_self a t)
    by_cases ht : t = 0
    · subst ht; simpa using ha1
    · have ht1 : t.prod < 1 := ih ht (fun x hx ↦ hnn x (Multiset.mem_cons_of_mem hx))
        (fun x hx ↦ hlt x (Multiset.mem_cons_of_mem hx))
      have ht0 : 0 ≤ t.prod := Multiset.prod_nonneg fun x hx ↦ hnn x (Multiset.mem_cons_of_mem hx)
      calc a * t.prod ≤ 1 * t.prod := mul_le_mul_of_nonneg_right ha1.le ht0
        _ < 1 := by simpa using ht1

private lemma multiset_one_lt_prod_of_one_lt {s : Multiset ℝ} (hne : s ≠ 0)
    (hgt : ∀ x ∈ s, 1 < x) : 1 < s.prod := by
  induction s using Multiset.induction_on with
  | empty => exact absurd rfl hne
  | cons a t ih =>
    rw [Multiset.prod_cons]
    have ha1 : 1 < a := hgt a (Multiset.mem_cons_self a t)
    by_cases ht : t = 0
    · subst ht; simpa using ha1
    · have ht1 : 1 < t.prod := ih ht (fun x hx ↦ hgt x (Multiset.mem_cons_of_mem hx))
      nlinarith

private lemma finsum_ball_const_mul_pow_eq {c : ℂ} (hc : c ≠ 0) (k : ℕ) :
    (∑ᶠ z ∈ Metric.ball (0 : ℂ) 1, analyticOrderNatAt (fun z : ℂ ↦ c * z ^ k) z) = k := by
  have hP : (C c * X ^ k : ℂ[X]) ≠ 0 :=
    mul_ne_zero (Polynomial.C_ne_zero.mpr hc) (pow_ne_zero k X_ne_zero)
  have heq : (fun z : ℂ ↦ c * z ^ k) = fun z ↦ (C c * X ^ k : ℂ[X]).eval z := by
    ext z; simp
  rw [heq, finsum_ball_polynomial_eval_eq_card_roots hP]
  have hroots : (C c * X ^ k : ℂ[X]).roots = Multiset.replicate k (0 : ℂ) := by
    rw [Polynomial.roots_C_mul _ hc, Polynomial.roots_X_pow]
    exact Multiset.nsmul_singleton (0 : ℂ) k
  rw [hroots, Multiset.filter_eq_self.mpr (fun z hz ↦ by
    rw [Multiset.eq_of_mem_replicate hz]; simp), Multiset.card_replicate]

/-- **Perron's root-distribution theorem (via Rouché)**: a monic integer polynomial `f` of degree
`n ≥ 2` with dominant subleading coefficient `1 + ∑_{k < n - 1} |a_k| < |a_{n-1}|` has no zeros on
the unit circle `‖z‖ = 1`, exactly `n - 1` complex roots (with multiplicity) in `‖z‖ < 1`, and
exactly `1` complex root in `‖z‖ > 1`. -/
theorem perron_root_count_lt_one {f : ℤ[X]} (hmon : f.Monic) (hdeg : 2 ≤ f.natDegree)
    (hdom : 1 + ∑ k ∈ Finset.range (f.natDegree - 1), |f.coeff k| < |f.coeff (f.natDegree - 1)|) :
    (∀ z : ℂ, ‖z‖ = 1 → (f.map (Int.castRingHom ℂ)).eval z ≠ 0) ∧
    ((f.map (Int.castRingHom ℂ)).roots.filter (fun z ↦ ‖z‖ < 1)).card = f.natDegree - 1 ∧
    ((f.map (Int.castRingHom ℂ)).roots.filter (fun z ↦ 1 < ‖z‖)).card = 1 := by
  classical
  -- Step 1: Decompose `F = g + h` with `g(z) = a_{n-1} z^{n-1}` and bound `‖h‖ < ‖g‖` on `|z| = 1`.
  set n := f.natDegree
  let F := f.map (Int.castRingHom ℂ)
  have hf0 : f ≠ 0 := hmon.ne_zero
  have hF0 : F ≠ 0 := map_intCast_complex_ne_zero hf0
  have hFdeg : F.natDegree = n :=
    Polynomial.natDegree_map_eq_of_injective Int.cast_injective f
  have hdomR : (1 : ℝ) + ∑ k ∈ Finset.range (n - 1), |(f.coeff k : ℝ)| <
      |(f.coeff (n - 1) : ℝ)| := by
    have h' : ((1 + ∑ k ∈ Finset.range (n - 1), |f.coeff k| : ℤ) : ℝ) <
        ((|f.coeff (n - 1)| : ℤ) : ℝ) := Int.cast_lt.mpr hdom
    simpa [Int.cast_abs] using h'
  have han1_ne : (f.coeff (n - 1) : ℂ) ≠ 0 := by
    have hpos : (0 : ℝ) < |(f.coeff (n - 1) : ℝ)| := by
      have hsum : (0 : ℝ) ≤ ∑ k ∈ Finset.range (n - 1), |(f.coeff k : ℝ)| :=
        Finset.sum_nonneg fun k _ ↦ abs_nonneg _
      linarith
    exact Int.cast_ne_zero.mpr (fun h0 ↦ by simp [h0] at hpos)
  let g : ℂ → ℂ := fun z ↦ (f.coeff (n - 1) : ℂ) * z ^ (n - 1)
  let h : ℂ → ℂ := fun z ↦ z ^ n + ∑ k ∈ Finset.range (n - 1), (f.coeff k : ℂ) * z ^ k
  have hgh : ∀ z : ℂ, g z + h z = F.eval z := fun z ↦ by
    have hFexp : F.eval z = ∑ k ∈ Finset.range (n + 1), (f.coeff k : ℂ) * z ^ k := by
      rw [Polynomial.eval_eq_sum_range' (lt_of_eq_of_lt hFdeg (Nat.lt_succ_self n))]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp [F]
    have hsplit1 : n + 1 = (n - 1) + 2 := by omega
    rw [hFexp, hsplit1, Finset.sum_range_succ, Finset.sum_range_succ]
    have hn1 : n - 1 + 1 = n := by omega
    have hlc : (f.coeff n : ℂ) = 1 := by
      have : f.coeff n = 1 := hmon.leadingCoeff
      simp [this]
    simp only [hn1, hlc, one_mul, g, h]
    ring
  have hstrict : ∀ z ∈ Metric.sphere (0 : ℂ) 1, ‖h z‖ < ‖g z‖ := fun z hz ↦ by
    have hz1 : ‖z‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hz
    have hgn : ‖g z‖ = |(f.coeff (n - 1) : ℝ)| := by
      simp [g, norm_pow, hz1, Complex.norm_intCast]
    have hhn : ‖h z‖ ≤ 1 + ∑ k ∈ Finset.range (n - 1), |(f.coeff k : ℝ)| := by
      have h1 : ‖h z‖ ≤ ‖z ^ n‖ + ‖∑ k ∈ Finset.range (n - 1), (f.coeff k : ℂ) * z ^ k‖ :=
        norm_add_le _ _
      have h2 : ‖∑ k ∈ Finset.range (n - 1), (f.coeff k : ℂ) * z ^ k‖ ≤
          ∑ k ∈ Finset.range (n - 1), ‖(f.coeff k : ℂ) * z ^ k‖ := norm_sum_le _ _
      have h3 : ∑ k ∈ Finset.range (n - 1), ‖(f.coeff k : ℂ) * z ^ k‖ =
          ∑ k ∈ Finset.range (n - 1), |(f.coeff k : ℝ)| :=
        Finset.sum_congr rfl fun k _ ↦ by simp [norm_pow, hz1, Complex.norm_intCast]
      have h4 : ‖z ^ n‖ = 1 := by rw [norm_pow, hz1, one_pow]
      linarith
    linarith
  have hsphere_ne : ∀ z : ℂ, ‖z‖ = 1 → F.eval z ≠ 0 := fun z hz1 hFz ↦ by
    have hmem : z ∈ Metric.sphere (0 : ℂ) 1 := by
      simpa [Metric.mem_sphere, dist_zero_right] using hz1
    have hlt := hstrict z hmem
    have hge : g z = -h z := by
      have := hgh z
      rw [hFz] at this
      exact eq_neg_of_add_eq_zero_left this
    rw [hge, norm_neg] at hlt
    exact lt_irrefl _ hlt
  -- Step 2: Apply Rouché's theorem on the closed unit disk to count roots in `‖z‖ < 1`.
  have hg_ana : AnalyticOnNhd ℂ g (Metric.closedBall 0 1) := by
    have hP : g = fun z ↦ (C (f.coeff (n - 1) : ℂ) * X ^ (n - 1) : ℂ[X]).eval z := by
      ext z; simp [g]
    rw [hP]
    exact (AnalyticOnNhd.eval_polynomial _).mono (Set.subset_univ _)
  have hh_ana : AnalyticOnNhd ℂ h (Metric.closedBall 0 1) := by
    have hP : h = fun z ↦ (F - C (f.coeff (n - 1) : ℂ) * X ^ (n - 1)).eval z := by
      ext z
      have := hgh z
      simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
        Polynomial.eval_X, ← this, g]
      ring
    rw [hP]
    exact (AnalyticOnNhd.eval_polynomial _).mono (Set.subset_univ _)
  have hrouche := TauCeti.rouche_add hg_ana hh_ana hstrict
  have hlt_card : (F.roots.filter (fun z ↦ ‖z‖ < 1)).card = n - 1 := by
    rw [← finsum_ball_polynomial_eval_eq_card_roots hF0,
      show (fun z ↦ F.eval z) = fun z ↦ g z + h z from funext fun z ↦ (hgh z).symm,
      ← hrouche, finsum_ball_const_mul_pow_eq han1_ne (n - 1)]
  -- Step 3: Subtract from the total degree `n` to count roots strictly outside the unit circle.
  have htot : F.roots.card = n := card_roots_map_intCast_complex f
  have hgt_card : (F.roots.filter (fun z ↦ 1 < ‖z‖)).card = 1 := by
    have hpart : (F.roots.filter (fun z ↦ ‖z‖ < 1)).card +
        (F.roots.filter (fun z ↦ ¬ ‖z‖ < 1)).card = F.roots.card := by
      rw [← Multiset.card_add, Multiset.filter_add_not]
    have heq_gt : F.roots.filter (fun z ↦ ¬ ‖z‖ < 1) = F.roots.filter (fun z ↦ 1 < ‖z‖) := by
      refine Multiset.filter_congr fun z hz ↦ ?_
      have hz0 : F.eval z = 0 := (Polynomial.mem_roots hF0).mp hz
      have hne1 : ‖z‖ ≠ 1 := fun h1 ↦ hsphere_ne z h1 hz0
      constructor
      · intro hge; exact lt_of_le_of_ne (not_lt.mp hge) hne1.symm
      · intro hgt; exact not_lt.mpr hgt.le
    rw [heq_gt, hlt_card, htot] at hpart
    omega
  exact ⟨hsphere_ne, hlt_card, hgt_card⟩

private lemma no_nonconstant_unit_lc_factor_roots_lt_one (r : ℤ[X])
    (hrdeg : 1 ≤ r.natDegree) (hru : IsUnit r.leadingCoeff) (hrc0 : r.coeff 0 ≠ 0)
    (hno_gt : ((r.map (Int.castRingHom ℂ)).roots.filter (fun z ↦ 1 < ‖z‖)).card = 0)
    (hno_eq : ∀ z ∈ (r.map (Int.castRingHom ℂ)).roots, ‖z‖ ≠ 1) : False := by
  let R := r.map (Int.castRingHom ℂ)
  have hRcard : R.roots.card = r.natDegree := card_roots_map_intCast_complex r
  have hall_lt : ∀ z ∈ R.roots, ‖z‖ < 1 := fun z hz ↦ by
    have hne1 : ‖z‖ ≠ 1 := hno_eq z hz
    have hnot_gt : ¬ 1 < ‖z‖ := fun hgt ↦ by
      have hmem : z ∈ R.roots.filter (fun z ↦ 1 < ‖z‖) := Multiset.mem_filter.mpr ⟨hz, hgt⟩
      have hpos : 0 < (R.roots.filter (fun z ↦ 1 < ‖z‖)).card :=
        Multiset.card_pos.mpr (fun h0 ↦ by simp [h0] at hmem)
      exact absurd hno_gt (Nat.ne_of_gt hpos)
    exact lt_of_le_of_ne (not_lt.mp hnot_gt) hne1
  have hprod_lt : (R.roots.map (fun z ↦ ‖(0 : ℂ) - z‖)).prod < 1 := by
    have hne : R.roots ≠ 0 := fun h0 ↦ by rw [h0, Multiset.card_zero] at hRcard; omega
    refine multiset_prod_lt_one_of_lt_one (by simp [hne]) (fun x hx ↦ ?_) (fun x hx ↦ ?_)
    · obtain ⟨w, _, rfl⟩ := Multiset.mem_map.mp hx; exact norm_nonneg _
    · obtain ⟨w, hw, rfl⟩ := Multiset.mem_map.mp hx
      simpa [zero_sub, norm_neg] using hall_lt w hw
  have heval0 : ‖R.eval 0‖ = ‖(r.leadingCoeff : ℂ)‖ *
      (R.roots.map (fun z ↦ ‖(0 : ℂ) - z‖)).prod := complex_eval_norm_eq_prod_roots r 0
  have hlc1 : ‖(r.leadingCoeff : ℂ)‖ = 1 := by
    rcases Int.isUnit_iff.mp hru with h1 | h1 <;> simp [h1]
  have hc0_ge : (1 : ℝ) ≤ ‖R.eval 0‖ := by
    have hR0 : R.eval 0 = (r.coeff 0 : ℂ) := by
      rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_map]; rfl
    rw [hR0, Complex.norm_intCast]
    have : (1 : ℤ) ≤ |r.coeff 0| := Int.one_le_abs hrc0
    exact_mod_cast this
  rw [hlc1, one_mul] at heval0
  linarith

/-- **Perron's dominant-coefficient irreducibility criterion**: a monic integer polynomial `f` of
degree `n ≥ 2` with `f.coeff 0 ≠ 0` and `1 + ∑_{k < n - 1} |a_k| < |a_{n-1}|` is irreducible in
`ℤ[X]`. -/
theorem perron_irreducible_of_dominantCoeff {f : ℤ[X]} (hmon : f.Monic) (hdeg : 2 ≤ f.natDegree)
    (hc0 : f.coeff 0 ≠ 0)
    (hdom : 1 + ∑ k ∈ Finset.range (f.natDegree - 1), |f.coeff k| < |f.coeff (f.natDegree - 1)|) :
    Irreducible f := by
  classical
  obtain ⟨hsphere, _, hgt_card⟩ := perron_root_count_lt_one hmon hdeg hdom
  have hf0 : f ≠ 0 := hmon.ne_zero
  have hf_not_unit : ¬ IsUnit f := fun hu ↦ by
    have := Polynomial.natDegree_eq_zero_of_isUnit hu
    omega
  refine ⟨hf_not_unit, fun p q hpq ↦ ?_⟩
  have hlc_mul : p.leadingCoeff * q.leadingCoeff = 1 := by
    rw [← Polynomial.leadingCoeff_mul, ← hpq, hmon.leadingCoeff]
  have hpu : IsUnit p.leadingCoeff := isUnit_iff_exists_inv.mpr ⟨q.leadingCoeff, hlc_mul⟩
  have hqu : IsUnit q.leadingCoeff :=
    isUnit_iff_exists_inv.mpr ⟨p.leadingCoeff, mul_comm q.leadingCoeff p.leadingCoeff ▸ hlc_mul⟩
  have hc0_mul : p.coeff 0 * q.coeff 0 = f.coeff 0 := by
    rw [hpq, Polynomial.mul_coeff_zero]
  have hpc0 : p.coeff 0 ≠ 0 := fun h0 ↦ hc0 (by rw [← hc0_mul, h0, zero_mul])
  have hqc0 : q.coeff 0 ≠ 0 := fun h0 ↦ hc0 (by rw [← hc0_mul, h0, mul_zero])
  by_cases hpdeg : p.natDegree = 0
  · left
    rw [Polynomial.eq_C_of_natDegree_eq_zero hpdeg]
    exact Polynomial.isUnit_C.mpr (by rwa [← Polynomial.coeff_natDegree, hpdeg] at hpu)
  by_cases hqdeg : q.natDegree = 0
  · right
    rw [Polynomial.eq_C_of_natDegree_eq_zero hqdeg]
    exact Polynomial.isUnit_C.mpr (by rwa [← Polynomial.coeff_natDegree, hqdeg] at hqu)
  exfalso
  let F := f.map (Int.castRingHom ℂ)
  let P := p.map (Int.castRingHom ℂ)
  let Q := q.map (Int.castRingHom ℂ)
  have hFPQ : F = P * Q := by simp [F, P, Q, hpq, Polynomial.map_mul]
  have hF0 : F ≠ 0 := map_intCast_complex_ne_zero hf0
  have hroots_add : F.roots = P.roots + Q.roots := by
    rw [hFPQ, Polynomial.roots_mul (hFPQ ▸ hF0)]
  have hgt_sum : (P.roots.filter (fun z ↦ 1 < ‖z‖)).card +
      (Q.roots.filter (fun z ↦ 1 < ‖z‖)).card = 1 := by
    rw [← Multiset.card_add, ← Multiset.filter_add, ← hroots_add, hgt_card]
  have hno_eqF : ∀ z ∈ F.roots, ‖z‖ ≠ 1 := fun z hz h1 ↦
    hsphere z h1 ((Polynomial.mem_roots hF0).mp hz)
  rcases Nat.eq_zero_or_pos (P.roots.filter (fun z ↦ 1 < ‖z‖)).card with hP0 | hPpos
  · exact no_nonconstant_unit_lc_factor_roots_lt_one p (Nat.pos_of_ne_zero hpdeg) hpu hpc0 hP0
      fun z hz ↦ hno_eqF z (by rw [hroots_add]; exact Multiset.mem_add.mpr (Or.inl hz))
  · have hQ0 : (Q.roots.filter (fun z ↦ 1 < ‖z‖)).card = 0 := by omega
    exact no_nonconstant_unit_lc_factor_roots_lt_one q (Nat.pos_of_ne_zero hqdeg) hqu hqc0 hQ0
      fun z hz ↦ hno_eqF z (by rw [hroots_add]; exact Multiset.mem_add.mpr (Or.inr hz))

/-- **Perron dominant-coefficient irreducibility and root-count theorem**: combines irreducibility
in `ℤ[X]` with the exact Rouché root distribution (`n - 1` roots inside the open unit disk and `1`
root strictly outside the closed unit disk). -/
theorem perronCohn_irreducibility_dominantCoeff {f : ℤ[X]} (hmon : f.Monic)
    (hdeg : 2 ≤ f.natDegree) (hc0 : f.coeff 0 ≠ 0)
    (hdom : 1 + ∑ k ∈ Finset.range (f.natDegree - 1), |f.coeff k| < |f.coeff (f.natDegree - 1)|) :
    Irreducible f ∧
    ((f.map (Int.castRingHom ℂ)).roots.filter (fun z ↦ ‖z‖ < 1)).card = f.natDegree - 1 ∧
    ((f.map (Int.castRingHom ℂ)).roots.filter (fun z ↦ 1 < ‖z‖)).card = 1 :=
  ⟨perron_irreducible_of_dominantCoeff hmon hdeg hc0 hdom,
    (perron_root_count_lt_one hmon hdeg hdom).2.1,
    (perron_root_count_lt_one hmon hdeg hdom).2.2⟩

/-- **Murty's right half-plane root bound**: if `f : ℤ[X]` has `1 ≤ f.natDegree`,
`1 ≤ f.leadingCoeff`, `0 ≤ f.coeff (f.natDegree - 1)`, and `|f.coeff k| ≤ H` for all `k`, then
every complex root `z` of `f` with `0 ≤ z.re` satisfies `‖z‖ < (1 + √(1 + 4H)) / 2`. -/
theorem murty_root_norm_lt_of_re_nonneg {f : ℤ[X]} (hdeg : 1 ≤ f.natDegree)
    (hlc : 1 ≤ f.leadingCoeff) (hsub : 0 ≤ f.coeff (f.natDegree - 1))
    {H : ℤ} (hcoeff : ∀ k, |f.coeff k| ≤ H)
    {z : ℂ} (hroot : (f.map (Int.castRingHom ℂ)).eval z = 0) (hre : 0 ≤ z.re) :
    ‖z‖ < (1 + Real.sqrt (1 + 4 * (H : ℝ))) / 2 := by
  -- Step 1: Dispose of `‖z‖ ≤ 1`, then lower-bound `‖a_d z + a_{d-1}‖ ≥ ‖z‖` using `Re(z) ≥ 0`.
  set d := f.natDegree
  have hH1 : (1 : ℝ) ≤ (H : ℝ) := by
    have h1 : (1 : ℤ) ≤ H := le_trans hlc (le_trans (le_abs_self _) (hcoeff d))
    exact_mod_cast h1
  have hsqrt_gt : (1 : ℝ) < Real.sqrt (1 + 4 * (H : ℝ)) := by
    rw [Real.lt_sqrt (by norm_num)]
    linarith
  by_cases hz1 : ‖z‖ ≤ 1
  · linarith
  · push Not at hz1
    have ha1 : (1 : ℝ) ≤ (f.leadingCoeff : ℝ) := by exact_mod_cast hlc
    have hc0 : (0 : ℝ) ≤ (f.coeff (d - 1) : ℝ) := by exact_mod_cast hsub
    have hlin : ‖z‖ ≤ ‖(f.leadingCoeff : ℂ) * z + (f.coeff (d - 1) : ℂ)‖ := by
      have hsq : ‖z‖ ^ 2 ≤ ‖(f.leadingCoeff : ℂ) * z + (f.coeff (d - 1) : ℂ)‖ ^ 2 := by
        rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
        simp only [Complex.add_re, Complex.mul_re, Complex.intCast_re, Complex.intCast_im,
          zero_mul, sub_zero, Complex.add_im, Complex.mul_im, add_zero]
        have ha2 : (1 : ℝ) ≤ (f.leadingCoeff : ℝ) ^ 2 := by nlinarith
        have h1 : (f.leadingCoeff : ℝ) ^ 2 * (z.re * z.re + z.im * z.im) ≥
            z.re * z.re + z.im * z.im := by
          nlinarith [mul_self_nonneg z.re, mul_self_nonneg z.im, ha2]
        have hcross : 0 ≤ (f.leadingCoeff : ℝ) * (f.coeff (d - 1) : ℝ) * z.re :=
          mul_nonneg (mul_nonneg (by linarith) hc0) hre
        nlinarith [mul_self_nonneg (f.coeff (d - 1) : ℝ), h1, hcross]
      nlinarith [norm_nonneg z, norm_nonneg ((f.leadingCoeff : ℂ) * z + (f.coeff (d - 1) : ℂ))]
    -- Step 2: Isolate `(a_d z + a_{d-1}) z^{d-1}` and bound the tail by a geometric series.
    have hsplit : ((f.leadingCoeff : ℂ) * z + (f.coeff (d - 1) : ℂ)) * z ^ (d - 1) =
        - ∑ k ∈ Finset.range (d - 1), (f.coeff k : ℂ) * z ^ k := by
      have hFdeg : (f.map (Int.castRingHom ℂ)).natDegree = d :=
        Polynomial.natDegree_map_eq_of_injective Int.cast_injective f
      have hFexp : (f.map (Int.castRingHom ℂ)).eval z =
          ∑ k ∈ Finset.range (d + 1), (f.coeff k : ℂ) * z ^ k := by
        rw [Polynomial.eval_eq_sum_range' (lt_of_eq_of_lt hFdeg (Nat.lt_succ_self d))]
        refine Finset.sum_congr rfl fun k _ ↦ by simp
      have hd_eq : d + 1 = (d - 1) + 2 := by omega
      have hd1 : d - 1 + 1 = d := by omega
      rw [hFexp, hd_eq, Finset.sum_range_succ, Finset.sum_range_succ, hd1] at hroot
      have hpow : z ^ d = z * z ^ (d - 1) := by
        conv_lhs => rw [← hd1, pow_succ']
      rw [hpow] at hroot
      have hlc_eq : f.coeff d = f.leadingCoeff := rfl
      rw [hlc_eq] at hroot
      linear_combination hroot
    have hpow_pos : (0 : ℝ) < ‖z‖ ^ (d - 1) := pow_pos (by linarith) _
    have hnorm_sum : ‖∑ k ∈ Finset.range (d - 1), (f.coeff k : ℂ) * z ^ k‖ ≤
        (H : ℝ) * ∑ k ∈ Finset.range (d - 1), ‖z‖ ^ k := by
      calc ‖∑ k ∈ Finset.range (d - 1), (f.coeff k : ℂ) * z ^ k‖
          ≤ ∑ k ∈ Finset.range (d - 1), ‖(f.coeff k : ℂ) * z ^ k‖ := norm_sum_le _ _
        _ ≤ ∑ k ∈ Finset.range (d - 1), (H : ℝ) * ‖z‖ ^ k := by
            refine Finset.sum_le_sum fun k _ ↦ ?_
            rw [norm_mul, norm_pow, Complex.norm_intCast]
            have hkH : |(f.coeff k : ℝ)| ≤ (H : ℝ) := by
              have := Int.cast_le (R := ℝ).mpr (hcoeff k)
              simpa [Int.cast_abs] using this
            exact mul_le_mul_of_nonneg_right hkH (pow_nonneg (norm_nonneg z) k)
        _ = (H : ℝ) * ∑ k ∈ Finset.range (d - 1), ‖z‖ ^ k := (Finset.mul_sum _ _ _).symm
    have hgeom : ∑ k ∈ Finset.range (d - 1), ‖z‖ ^ k = (‖z‖ ^ (d - 1) - 1) / (‖z‖ - 1) :=
      geom_sum_eq (ne_of_gt hz1) (d - 1)
    -- Step 3: Solve the resulting quadratic inequality `‖z‖ (‖z‖ - 1) < H`.
    have hineq : ‖z‖ * ‖z‖ ^ (d - 1) < (H : ℝ) * ‖z‖ ^ (d - 1) / (‖z‖ - 1) := by
      have h1 : ‖z‖ * ‖z‖ ^ (d - 1) ≤
          ‖((f.leadingCoeff : ℂ) * z + (f.coeff (d - 1) : ℂ)) * z ^ (d - 1)‖ := by
        rw [norm_mul, norm_pow]
        exact mul_le_mul_of_nonneg_right hlin (pow_nonneg (norm_nonneg z) _)
      rw [hsplit, norm_neg] at h1
      have h2 : (H : ℝ) * ((‖z‖ ^ (d - 1) - 1) / (‖z‖ - 1)) <
          (H : ℝ) * ‖z‖ ^ (d - 1) / (‖z‖ - 1) := by
        rw [← mul_div_assoc]
        exact div_lt_div_of_pos_right (by nlinarith) (by linarith)
      linarith [h1.trans (hnorm_sum.trans (by rw [hgeom]))]
    have hquad : ‖z‖ * (‖z‖ - 1) < (H : ℝ) := by
      have hsub_pos : (0 : ℝ) < ‖z‖ - 1 := by linarith
      have hlt' : ‖z‖ * (‖z‖ - 1) * ‖z‖ ^ (d - 1) < (H : ℝ) * ‖z‖ ^ (d - 1) := by
        have := (lt_div_iff₀ hsub_pos).mp hineq
        linarith
      exact lt_of_mul_lt_mul_right hlt' hpow_pos.le
    have hsq_lt : (2 * ‖z‖ - 1) ^ 2 < 1 + 4 * (H : ℝ) := by nlinarith
    have hlt_sqrt : 2 * ‖z‖ - 1 < Real.sqrt (1 + 4 * (H : ℝ)) := by
      rw [Real.lt_sqrt (by linarith)]
      exact hsq_lt
    linarith

/-- **Murty's prime-value irreducibility criterion**: if `f : ℤ[X]` has `1 ≤ f.natDegree`,
`1 ≤ f.leadingCoeff`, `0 ≤ f.coeff (f.natDegree - 1)`, `|f.coeff k| ≤ H` for all `k`, and
`b : ℤ` satisfies `(1 + √(1 + 4H)) / 2 + 1 ≤ b` with `|f(b)|` prime, then `f` is irreducible in
`ℤ[X]`. -/
theorem murty_irreducible_of_prime_eval {f : ℤ[X]} (hdeg : 1 ≤ f.natDegree)
    (hlc : 1 ≤ f.leadingCoeff) (hsub : 0 ≤ f.coeff (f.natDegree - 1))
    {H : ℤ} (hcoeff : ∀ k, |f.coeff k| ≤ H)
    {b : ℤ} (hb : (1 + Real.sqrt (1 + 4 * (H : ℝ))) / 2 + 1 ≤ (b : ℝ))
    (hprime : (f.eval b).natAbs.Prime) :
    Irreducible f := by
  -- Step 1: Show every complex root `α` of `f` lies at distance `> 1` from `b`.
  have hf0 : f ≠ 0 := fun h0 ↦ by simp [h0] at hlc
  have hf_not_unit : ¬ IsUnit f := fun hu ↦ by
    have := Polynomial.natDegree_eq_zero_of_isUnit hu; omega
  have hH1 : (1 : ℝ) ≤ (H : ℝ) := by
    have h1 : (1 : ℤ) ≤ H := le_trans hlc (le_trans (le_abs_self _) (hcoeff f.natDegree))
    exact_mod_cast h1
  have hb_gt2 : (2 : ℝ) < (b : ℝ) := by
    have hsqrt_gt : (1 : ℝ) < Real.sqrt (1 + 4 * (H : ℝ)) := by
      rw [Real.lt_sqrt (by norm_num)]; linarith
    linarith
  have hdist_gt1 : ∀ α ∈ (f.map (Int.castRingHom ℂ)).roots, 1 < ‖(b : ℂ) - α‖ := fun α hα ↦ by
    have hF0 : f.map (Int.castRingHom ℂ) ≠ 0 := map_intCast_complex_ne_zero hf0
    have hroot : (f.map (Int.castRingHom ℂ)).eval α = 0 := (Polynomial.mem_roots hF0).mp hα
    have hre_le : (b : ℝ) - α.re ≤ ‖(b : ℂ) - α‖ := by
      have := Complex.re_le_norm ((b : ℂ) - α)
      simpa using this
    by_cases hre : 0 ≤ α.re
    · have hlt := murty_root_norm_lt_of_re_nonneg hdeg hlc hsub hcoeff hroot hre
      have hαre : α.re ≤ ‖α‖ := Complex.re_le_norm α
      linarith
    · push Not at hre
      linarith
  -- Step 2: Deduce that any divisor `r ∣ f` with `|r(b)| = 1` must be a constant unit.
  refine ⟨hf_not_unit, fun p q hpq ↦ ?_⟩
  have heval_mul : (f.eval b).natAbs = (p.eval b).natAbs * (q.eval b).natAbs := by
    rw [hpq, Polynomial.eval_mul, Int.natAbs_mul]
  have hfactor_unit : ∀ r : ℤ[X], r ∣ f → (r.eval b).natAbs = 1 → IsUnit r := by
    intro r hr_dvd hr1
    have hr0 : r ≠ 0 := fun h0 ↦ hf0 (zero_dvd_iff.mp (h0 ▸ hr_dvd))
    by_cases hrdeg : r.natDegree = 0
    · rw [Polynomial.eq_C_of_natDegree_eq_zero hrdeg]
      have hrc : r.eval b = r.coeff 0 := by
        conv_lhs => rw [Polynomial.eq_C_of_natDegree_eq_zero hrdeg]
        simp
      rw [hrc] at hr1
      exact Polynomial.isUnit_C.mpr (Int.isUnit_iff_natAbs_eq.mpr hr1)
    · exfalso
      let F := f.map (Int.castRingHom ℂ)
      let R := r.map (Int.castRingHom ℂ)
      have hF0 : F ≠ 0 := map_intCast_complex_ne_zero hf0
      have hR_dvd : R ∣ F := Polynomial.map_dvd (Int.castRingHom ℂ) hr_dvd
      have hRroots_le : R.roots ≤ F.roots := Polynomial.roots.le_of_dvd hF0 hR_dvd
      have hRcard : R.roots.card = r.natDegree := card_roots_map_intCast_complex r
      have hne : R.roots ≠ 0 := fun h0 ↦ hrdeg (by rw [← hRcard, h0, Multiset.card_zero])
      have hprod_gt : 1 < (R.roots.map (fun α ↦ ‖(b : ℂ) - α‖)).prod :=
        multiset_one_lt_prod_of_one_lt (by simp [hne]) fun x hx ↦ by
          obtain ⟨w, hw, rfl⟩ := Multiset.mem_map.mp hx
          exact hdist_gt1 w (Multiset.mem_of_le hRroots_le hw)
      have hlc_ge : (1 : ℝ) ≤ ‖(r.leadingCoeff : ℂ)‖ := by
        rw [Complex.norm_intCast]
        have : (1 : ℤ) ≤ |r.leadingCoeff| :=
          Int.one_le_abs (Polynomial.leadingCoeff_ne_zero.mpr hr0)
        exact_mod_cast this
      have heval_norm : ‖R.eval (b : ℂ)‖ =
          ‖(r.leadingCoeff : ℂ)‖ * (R.roots.map (fun α ↦ ‖(b : ℂ) - α‖)).prod :=
        complex_eval_norm_eq_prod_roots r (b : ℂ)
      have hRval1 : ‖R.eval (b : ℂ)‖ = 1 := by
        have hRb : R.eval (b : ℂ) = ((r.eval b : ℤ) : ℂ) := by
          dsimp only [R]
          rw [Polynomial.eval_map]
          simp
        rw [hRb, Complex.norm_intCast]
        have : |(r.eval b : ℤ)| = 1 := by
          rw [← Int.natCast_natAbs, hr1]; simp
        exact_mod_cast this
      nlinarith
  rcases hprime.eq_one_or_self_of_dvd _ ⟨(q.eval b).natAbs, heval_mul⟩ with hp1 | hpself
  · exact Or.inl (hfactor_unit p ⟨q, hpq⟩ hp1)
  · have hq1 : (q.eval b).natAbs = 1 := by
      have hpos : 0 < (f.eval b).natAbs := hprime.pos
      nlinarith
    exact Or.inr (hfactor_unit q ⟨p, mul_comm p q ▸ hpq⟩ hq1)

/-- **Cohn's base-`b` irreducibility criterion** (for all bases `b ≥ 3`): if `f : ℤ[X]` has
`1 ≤ f.natDegree`, digits `0 ≤ f.coeff k < b` for all `k`, and `|f(b)|` is prime, then `f` is
irreducible in `ℤ[X]`. -/
theorem cohn_base_irreducible_of_prime {b : ℕ} (hb : 3 ≤ b) {f : ℤ[X]} (hdeg : 1 ≤ f.natDegree)
    (hcoeff : ∀ k, 0 ≤ f.coeff k ∧ f.coeff k < (b : ℤ))
    (hprime : (f.eval (b : ℤ)).natAbs.Prime) :
    Irreducible f := by
  have hf0 : f ≠ 0 := Polynomial.ne_zero_of_natDegree_gt (by omega : 0 < f.natDegree)
  have hlc : 1 ≤ f.leadingCoeff := by
    have hne : f.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hf0
    have hnn : 0 ≤ f.leadingCoeff := (hcoeff f.natDegree).1
    omega
  have hsub : 0 ≤ f.coeff (f.natDegree - 1) := (hcoeff (f.natDegree - 1)).1
  have hHcoeff : ∀ k, |f.coeff k| ≤ (b : ℤ) - 1 := fun k ↦ by
    obtain ⟨h0, hlt⟩ := hcoeff k
    rw [abs_of_nonneg h0]
    omega
  have hb_bound : (1 + Real.sqrt (1 + 4 * (((b : ℤ) - 1 : ℤ) : ℝ))) / 2 + 1 ≤ ((b : ℤ) : ℝ) := by
    have hbR : (3 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
    have hsqrt_le : Real.sqrt (1 + 4 * (((b : ℤ) - 1 : ℤ) : ℝ)) ≤ 2 * (b : ℝ) - 3 := by
      rw [Real.sqrt_le_left (by linarith)]
      push_cast
      nlinarith
    push_cast at hsqrt_le ⊢
    linarith
  exact murty_irreducible_of_prime_eval hdeg hlc hsub hHcoeff hb_bound hprime

private noncomputable def padicRatAddVal (p : ℕ) [Fact p.Prime] : AddValuation ℚ (WithTop ℝ) :=
  AddValuation.of
    (fun x ↦ if x = 0 then ⊤ else ((padicValRat p x : ℝ) : WithTop ℝ))
    (by simp)
    (by simp [padicValRat.one])
    (fun x y ↦ by
      by_cases hx : x = 0
      · simp [hx]
      by_cases hy : y = 0
      · simp [hy]
      by_cases hxy : x + y = 0
      · simp [hxy]
      simp only [hx, hy, hxy, ↓reduceIte]
      rw [← WithTop.coe_min, WithTop.coe_le_coe]
      have hmin := padicValRat.min_le_padicValRat_add (p := p) hxy
      exact_mod_cast hmin)
    (fun x y ↦ by
      by_cases hx : x = 0
      · simp [hx]
      by_cases hy : y = 0
      · simp [hy]
      have hxy : x * y ≠ 0 := mul_ne_zero hx hy
      simp only [hx, hy, hxy, ↓reduceIte]
      rw [← WithTop.coe_add, WithTop.coe_eq_coe, padicValRat.mul hx hy, Int.cast_add])

private lemma padicRatAddVal_apply {p : ℕ} [Fact p.Prime] (x : ℚ) :
    padicRatAddVal p x = if x = 0 then ⊤ else ((padicValRat p x : ℝ) : WithTop ℝ) := rfl

private lemma padicRatAddVal_intCast {p : ℕ} [Fact p.Prime] {z : ℤ} (hz : z ≠ 0) :
    padicRatAddVal p (z : ℚ) = ((padicValInt p z : ℝ) : WithTop ℝ) := by
  have hz' : (z : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hz
  simp [padicRatAddVal_apply, hz', padicValRat.of_int]

/-- **Dumas–Newton polygon irreducibility criterion in `ℤ[X]`**: if `f : ℤ[X]` is primitive of
degree `d ≥ 1` with `f.coeff 0 ≠ 0`, `p` is prime, `Nat.Coprime k d`,
`¬ ((p : ℤ) ∣ f.leadingCoeff)`, `padicValInt p (f.coeff 0) = k`, and
`d * padicValInt p (f.coeff i) ≥ k * (d - i)` for every `0 < i < d` with `f.coeff i ≠ 0`, then `f`
is irreducible in `ℤ[X]`. -/
theorem dumas_newtonPolygon_irreducible_int {f : ℤ[X]} (hprim : f.IsPrimitive)
    (hdeg : 1 ≤ f.natDegree) (h0 : f.coeff 0 ≠ 0) {p : ℕ} (hp : p.Prime)
    {k : ℕ} (hcop : Nat.Coprime k f.natDegree)
    (hlead : ¬ ((p : ℤ) ∣ f.leadingCoeff))
    (hv0 : padicValInt p (f.coeff 0) = k)
    (hmid : ∀ i, 0 < i → i < f.natDegree → f.coeff i ≠ 0 →
      k * (f.natDegree - i) ≤ f.natDegree * padicValInt p (f.coeff i)) :
    Irreducible f := by
  -- Step 1: Compute endpoint `p`-adic valuations of `F = f.map (Int.castRingHom ℚ)`.
  have : Fact p.Prime := ⟨hp⟩
  let v := padicRatAddVal p
  let F := f.map (Int.castRingHom ℚ)
  have hf0 : f ≠ 0 := Polynomial.ne_zero_of_natDegree_gt (by omega : 0 < f.natDegree)
  have hFdeg : F.natDegree = f.natDegree :=
    Polynomial.natDegree_map_eq_of_injective Int.cast_injective f
  have hF0 : F.coeff 0 ≠ 0 := by
    rw [Polynomial.coeff_map]
    exact Int.cast_ne_zero.mpr h0
  have hFtr_deg : F.natTrailingDegree = 0 :=
    Polynomial.natTrailingDegree_eq_zero.mpr (Or.inr hF0)
  have hFtr_coeff : F.trailingCoeff = (f.coeff 0 : ℚ) := by
    rw [Polynomial.trailingCoeff, hFtr_deg]; simp [F]
  have hFlc_ne : f.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hf0
  have hFlc_coeff : F.leadingCoeff = (f.leadingCoeff : ℚ) := by
    rw [Polynomial.leadingCoeff_map_of_injective Int.cast_injective]; rfl
  have hv_tr : v F.trailingCoeff = ((k : ℝ) : WithTop ℝ) := by
    rw [hFtr_coeff, padicRatAddVal_intCast h0, hv0]
  have hv_lc_val : padicValInt p f.leadingCoeff = 0 :=
    padicValInt.eq_zero_of_not_dvd hlead
  have hv_lc : v F.leadingCoeff = ((0 : ℝ) : WithTop ℝ) := by
    rw [hFlc_coeff, padicRatAddVal_intCast hFlc_ne, hv_lc_val]; simp
  have hint : ∀ x : ℚ, x ≠ 0 → ∃ n : ℤ, v x = ((n : ℝ) : WithTop ℝ) := fun x hx ↦
    ⟨padicValRat p x, by simp [v, padicRatAddVal_apply, hx]⟩
  -- Step 2: Verify every Newton slope of `F` equals `-k / d`.
  have hslopes : ∀ m ∈ F.newtonSlopes v, m = (-(k : ℤ) : ℝ) / (F.natDegree : ℝ) := by
    rw [Polynomial.forall_mem_newtonSlopes_eq_iff (by rw [hv_tr]; exact WithTop.coe_ne_top)
      (by rw [hv_lc]; exact WithTop.coe_ne_top)]
    have hd_pos : (0 : ℝ) < (f.natDegree : ℝ) := by exact_mod_cast (by omega : 0 < f.natDegree)
    constructor
    · rw [hv_lc, hv_tr, hFtr_deg, hFdeg, WithTop.untop₀_coe, WithTop.untop₀_coe]
      push_cast
      field_simp [hd_pos.ne']
      ring
    · intro n
      rw [hv_tr, hFtr_deg, hFdeg, WithTop.untop₀_coe]
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · have hFn : F.coeff 0 = (f.coeff 0 : ℚ) := by simp [F]
        rw [hFn, padicRatAddVal_intCast h0, hv0]
        simp
      · rcases lt_trichotomy n f.natDegree with hnd | rfl | hnd
        · by_cases hcn : f.coeff n = 0
          · have hFn : F.coeff n = 0 := by simp [F, hcn]
            rw [hFn, v.map_zero]
            exact le_top
          · have hFn : F.coeff n = (f.coeff n : ℚ) := by simp [F]
            rw [hFn, padicRatAddVal_intCast hcn, WithTop.coe_le_coe]
            have hleR : ((k * (f.natDegree - n) : ℕ) : ℝ) ≤
                ((f.natDegree * padicValInt p (f.coeff n) : ℕ) : ℝ) :=
              Nat.cast_le.mpr (hmid n hn hnd hcn)
            rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hnd.le] at hleR
            push_cast
            rw [sub_zero, ← sub_nonneg]
            have hgoal : (padicValInt p (f.coeff n) : ℝ) -
                ((k : ℝ) + -(k : ℝ) / (f.natDegree : ℝ) * (n : ℝ)) =
                ((f.natDegree : ℝ) * (padicValInt p (f.coeff n) : ℝ) -
                  (k : ℝ) * ((f.natDegree : ℝ) - (n : ℝ))) / (f.natDegree : ℝ) := by
              field_simp [hd_pos.ne']
              ring
            rw [hgoal]
            exact div_nonneg (by linarith) hd_pos.le
        · rw [show F.coeff f.natDegree = F.leadingCoeff by rw [← hFdeg]; rfl, hv_lc,
            WithTop.coe_le_coe]
          push_cast
          field_simp [hd_pos.ne']
          linarith
        · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (hFdeg ▸ hnd), v.map_zero]
          exact le_top
  -- Step 3: Conclude irreducibility in `ℚ[X]` via `TauCeti` and pull back via Gauss's lemma.
  have hF_irred : Irreducible F :=
    Polynomial.irreducible_of_forall_mem_newtonSlopes_eq_div hint hF0
      (hFdeg ▸ (by omega : 0 < f.natDegree))
      (a := -(k : ℤ))
      (by simpa [hFdeg] using hcop)
      (fun m hm ↦ by simpa using hslopes m hm)
  exact (hprim.irreducible_iff_irreducible_map_fraction_map (K := ℚ)).mpr hF_irred

/-- Example: `X ^ 3 - 5 * X ^ 2 + X + 1` is irreducible in `ℤ[X]` by Perron's criterion. -/
theorem irreducible_perron_cubic : Irreducible (X ^ 3 - 5 * X ^ 2 + X + 1 : ℤ[X]) := by
  let f : ℤ[X] := X ^ 3 - 5 * X ^ 2 + X + 1
  have hdeg : f.natDegree = 3 := by
    dsimp only [f]
    compute_degree!
  have hmon : f.Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff, hdeg]
    dsimp only [f]
    simp [Polynomial.coeff_X, Polynomial.coeff_one]
  have hc0 : f.coeff 0 ≠ 0 := by
    dsimp only [f]
    simp
  have hdom : 1 + ∑ k ∈ Finset.range (f.natDegree - 1), |f.coeff k| <
      |f.coeff (f.natDegree - 1)| := by
    rw [hdeg]
    simp [Finset.sum_range_succ, f, Polynomial.coeff_X, Polynomial.coeff_one]
  exact perron_irreducible_of_dominantCoeff hmon (by rw [hdeg]; decide) hc0 hdom

/-- Example: `X ^ 2 + 3 * X + 7` is irreducible in `ℤ[X]` since `137` is prime. -/
theorem irreducible_cohn_base10_137 : Irreducible (X ^ 2 + 3 * X + 7 : ℤ[X]) := by
  let f : ℤ[X] := X ^ 2 + 3 * X + 7
  have hdeg : f.natDegree = 2 := by
    dsimp only [f]
    compute_degree!
  have hcoeff : ∀ k, 0 ≤ f.coeff k ∧ f.coeff k < (10 : ℤ) := fun k ↦ by
    match k with
    | 0 => dsimp only [f]; simp
    | 1 => dsimp only [f]; simp [Polynomial.coeff_X]
    | 2 => dsimp only [f]; simp [Polynomial.coeff_X]
    | n + 3 =>
      have h0 : f.coeff (n + 3) = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      simp [h0]
  have hprime : (f.eval (10 : ℤ)).natAbs.Prime := by
    have hev : (f.eval (10 : ℤ)).natAbs = 137 := by
      dsimp only [f]
      norm_num
    rw [hev]
    decide
  exact cohn_base_irreducible_of_prime (b := 10) (by decide) (by rw [hdeg]; decide) hcoeff hprime

/-- Example: `X ^ 3 + 4 * X + 4` is irreducible in `ℤ[X]` at `p = 2` with pure Newton slope
`-2 / 3`. -/
theorem irreducible_dumas_cubic : Irreducible (X ^ 3 + 4 * X + 4 : ℤ[X]) := by
  let f : ℤ[X] := X ^ 3 + 4 * X + 4
  have hdeg : f.natDegree = 3 := by
    dsimp only [f]
    compute_degree!
  have hmon : f.Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff, hdeg]
    dsimp only [f]
    simp [Polynomial.coeff_X]
  have h0 : f.coeff 0 ≠ 0 := by
    dsimp only [f]
    simp
  have hlead : ¬ ((2 : ℤ) ∣ f.leadingCoeff) := by
    rw [hmon.leadingCoeff]
    norm_num
  have hval4 : padicValInt 2 (4 : ℤ) = 2 := by
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    rw [padicValInt, show (4 : ℤ).natAbs = 2 ^ 2 by decide, Nat.multiplicity_prime_pow]
  have hv0 : padicValInt 2 (f.coeff 0) = 2 := by
    have hc : f.coeff 0 = 4 := by dsimp only [f]; simp
    rw [hc, hval4]
  have hmid : ∀ i, 0 < i → i < f.natDegree → f.coeff i ≠ 0 →
      2 * (f.natDegree - i) ≤ f.natDegree * padicValInt 2 (f.coeff i) := by
    intro i hi1 hi2 hci
    rw [hdeg] at hi2 ⊢
    interval_cases i
    · have hc1 : f.coeff 1 = 4 := by dsimp only [f]; simp [Polynomial.coeff_X]
      rw [hc1, hval4]
      norm_num
    · exfalso
      apply hci
      dsimp only [f]
      simp [Polynomial.coeff_X]
  exact dumas_newtonPolygon_irreducible_int hmon.isPrimitive (by rw [hdeg]; decide) h0
    Nat.prime_two (k := 2) (by rw [hdeg]; decide) hlead hv0 hmid

end PaperLib.NumberTheory.Polynomial
