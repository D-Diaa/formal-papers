module

public import PaperLib.NumberTheory.BhargavaFactorial.Carlitz
public import Mathlib.NumberTheory.LSeries.RiemannZeta

import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.NumberTheory.LSeries.Convolution
import Mathlib.NumberTheory.LSeries.Dirichlet

/-!
# Function-Field Pólya Norm Recurrence, Rational Zeta Function, and Periodic Poles

This module defines the degree-weighted Pólya--Ostrowski recurrence
$b_A(n) = \deg([n]!_A [n-1]!_A^{-1})$ for a Dedekind domain $A$ over a finite constant field $F$
($q = \lvert F \rvert$), establishes the exact formula
$b_{F[X]}(n) = \sum_{j \ge 1,\, q^j \mid n} q^j$
from Carlitz's carry recurrence, defines the rational zeta function
$\zeta_{F[X]}(s) = \sum_{I \ne 0} \mathrm{Nm}(I)^{-s} = (1 - q^{1-s})^{-1}$, proves the Dirichlet
series identity
\[
  \sum_{n \ge 1} \frac{b_{F[X]}(n)}{n^s}
  = \frac{\zeta(s)}{\log q}\left(-\frac{\zeta'_{F[X]}(s)}{\zeta_{F[X]}(s)}\right)
  \qquad (\mathrm{Re}(s) > 1),
\]
and characterizes the periodic vertical pole line $s = 1 + \frac{2\pi i k}{\log q}$
($k \in \mathbb{Z}$).

## Main declarations

- `IsDedekindDomain.polyaDegreeRecurrence`, `IsDedekindDomain.polyaDegreeRecurrence_def`,
  `IsDedekindDomain.polyaDegreeRecurrence_zero`,
  `IsDedekindDomain.polyaDegreeRecurrence_mul_log_eq`: the degree-weighted Pólya--Ostrowski
  recurrence $b_A(n)$ and its relation to the logarithmic norm recurrence.
- `Polynomial.polyaDegreeRecurrence_eq_sum_pow`, `Polynomial.functionFieldZeta`,
  `Polynomial.functionFieldZeta_def`, `Polynomial.functionFieldZeta_eq_tsum_monic`,
  `Polynomial.neg_logDeriv_functionFieldZeta`,
  `Polynomial.LSeriesHasSum_polyaDegreeRecurrence`, `Polynomial.LSeries_polyaDegreeRecurrence_eq`,
  `Polynomial.functionFieldZeta_pole_translate`: explicit divisor-sum evaluation of $b_{F[X]}(n)$,
  the rational zeta function $\zeta_{F[X]}(s)$, the Dirichlet series identity on
  $\mathrm{Re}(s) > 1$, and the periodic pole characterization.
-/

public noncomputable section

open Complex Filter IsDedekindDomain Polynomial
open scoped BigOperators LSeries.notation nonZeroDivisors Topology

namespace IsDedekindDomain

section PolyaDegreeRecurrence

/-- The degree-weighted Pólya--Ostrowski recurrence
$b_A(n) = \sum_{\mathfrak{p}} \dim_F(A / \mathfrak{p}) \, a_{A,\mathfrak{p}}(n)$
of a Dedekind domain `A` over a finite field `F`. -/
@[expose] def polyaDegreeRecurrence (F A : Type*) [Field F] [CommRing A]
    [IsDedekindDomain A] [Algebra F A] (n : ℕ) : ℕ :=
  ∑ᶠ p : HeightOneSpectrum A,
    Module.finrank F (A ⧸ p.asIdeal) * bhargavaCocycle p Set.univ n

/-- Definitional unfolding of `IsDedekindDomain.polyaDegreeRecurrence`. -/
theorem polyaDegreeRecurrence_def (F A : Type*) [Field F] [CommRing A]
    [IsDedekindDomain A] [Algebra F A] (n : ℕ) :
    polyaDegreeRecurrence F A n =
      ∑ᶠ p : HeightOneSpectrum A,
        Module.finrank F (A ⧸ p.asIdeal) * bhargavaCocycle p Set.univ n :=
  rfl

/-- `polyaDegreeRecurrence F A 0 = 0`. -/
@[simp, grind =]
theorem polyaDegreeRecurrence_zero (F A : Type*) [Field F] [CommRing A]
    [IsDedekindDomain A] [Algebra F A] :
    polyaDegreeRecurrence F A 0 = 0 := by
  simp [polyaDegreeRecurrence_def]

private lemma hasFiniteSupport_polyaDegreeRecurrence (F A : Type*) [Field F]
    [CommRing A] [IsDedekindDomain A] [Algebra F A] [Ring.HasFiniteQuotients A] (n : ℕ) :
    Function.HasFiniteSupport fun p : HeightOneSpectrum A ↦
      Module.finrank F (A ⧸ p.asIdeal) * bhargavaCocycle p Set.univ n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [Function.HasFiniteSupport]
  · refine (Ring.HasFiniteQuotients.finite_cardQuot_heightOneSpectrum_le (S := A) n).subset
      fun p hp ↦ ?_
    simp only [Function.mem_support, ne_eq, mul_eq_zero, not_or] at hp
    by_contra hnot
    simp only [Set.mem_ofPred_eq, Submodule.cardQuot_apply, not_le] at hnot
    apply hp.2
    rw [bhargavaCocycle_univ_eq]
    refine Finset.sum_eq_zero fun j hj ↦ ite_eq_right fun hdvd ↦ ?_
    have hj1 : j ≠ 0 := by have := (Finset.mem_Icc.mp hj).1; omega
    exact Nat.not_dvd_of_pos_of_lt hn (lt_of_lt_of_le hnot (Nat.le_self_pow hj1 _)) hdvd

/-- Relation between `polyaDegreeRecurrence F A n` and the logarithmic residue-norm sum:
`b_A(n) * log |F| = ∑_p log |A / p| * a_{A,p}(n)`. -/
theorem polyaDegreeRecurrence_mul_log_eq (F A : Type*) [Field F] [CommRing A]
    [IsDedekindDomain A] [Algebra F A] [Ring.HasFiniteQuotients A] (n : ℕ) :
    (polyaDegreeRecurrence F A n : ℝ) * Real.log (Nat.card F) =
      ∑ᶠ p : HeightOneSpectrum A,
        Real.log (Nat.card (A ⧸ p.asIdeal)) * (bhargavaCocycle p Set.univ n : ℝ) := by
  have hsupp1 := hasFiniteSupport_polyaDegreeRecurrence F A n
  have hsupp2_sub :
      (Function.support fun p : HeightOneSpectrum A ↦
        Real.log (Nat.card (A ⧸ p.asIdeal)) * (bhargavaCocycle p Set.univ n : ℝ)) ⊆
      Function.support fun p : HeightOneSpectrum A ↦
        Module.finrank F (A ⧸ p.asIdeal) * bhargavaCocycle p Set.univ n := by
    intro p hp
    simp only [Function.mem_support, ne_eq, mul_eq_zero, Nat.cast_eq_zero, not_or] at hp ⊢
    refine ⟨fun h0 ↦ hp.1 ?_, hp.2⟩
    have _ : Finite (A ⧸ p.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient p.ne_bot
    let _ : Field (A ⧸ p.asIdeal) := Ideal.Quotient.field p.asIdeal
    have hcard : Nat.card (A ⧸ p.asIdeal) =
        Nat.card F ^ Module.finrank F (A ⧸ p.asIdeal) :=
      Module.natCard_eq_pow_finrank (K := F) (V := A ⧸ p.asIdeal)
    rw [hcard, h0, pow_zero, Nat.cast_one, Real.log_one]
  rw [polyaDegreeRecurrence_def,
    finsum_eq_sum_of_support_subset _ (s := hsupp1.toFinset)
      (fun _ hp ↦ Finset.mem_coe.mpr (hsupp1.mem_toFinset.mpr hp)),
    finsum_eq_sum_of_support_subset _ (s := hsupp1.toFinset)
      (fun _ hp ↦ Finset.mem_coe.mpr (hsupp1.mem_toFinset.mpr (hsupp2_sub hp))),
    Nat.cast_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  have _ : Finite (A ⧸ p.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient p.ne_bot
  let _ : Field (A ⧸ p.asIdeal) := Ideal.Quotient.field p.asIdeal
  have hcard : Nat.card (A ⧸ p.asIdeal) =
      Nat.card F ^ Module.finrank F (A ⧸ p.asIdeal) :=
    Module.natCard_eq_pow_finrank (K := F) (V := A ⧸ p.asIdeal)
  rw [hcard, Nat.cast_pow, Real.log_pow, Nat.cast_mul]
  ring

end PolyaDegreeRecurrence

end IsDedekindDomain

namespace Polynomial

section FunctionFieldZeta

variable (F : Type*)

/-- The rational zeta function of the polynomial ring `F[X]` over a finite field `F`:
$\zeta_{F[X]}(s) = (1 - \lvert F \rvert^{1 - s})^{-1}$. -/
@[expose] def functionFieldZeta (s : ℂ) : ℂ :=
  (1 - (Nat.card F : ℂ) ^ (1 - s))⁻¹

/-- Definitional unfolding of `Polynomial.functionFieldZeta`. -/
theorem functionFieldZeta_def (s : ℂ) :
    functionFieldZeta F s = (1 - (Nat.card F : ℂ) ^ (1 - s))⁻¹ :=
  rfl

variable {F} [Field F] [Finite F]

private lemma hasFiniteQuotients_polynomial :
    Ring.HasFiniteQuotients F[X] where
  finiteQuotient {I} hI := by
    let g : F[X] := Submodule.IsPrincipal.generator I
    have hg_span : I = Ideal.span {g} := (Submodule.IsPrincipal.span_singleton_generator I).symm
    have hg0 : g ≠ 0 := fun h0 ↦ hI (by rw [hg_span, h0, Ideal.span_singleton_eq_bot])
    rw [hg_span]
    refine Nat.finite_of_card_ne_zero ?_
    rw [natCard_quotient_span_eq_polyNorm hg0]
    exact (polyNorm_pos_iff.mpr hg0).ne'

private lemma monic_X_pow_card_pow_sub_X' {m : ℕ} (hm : 1 ≤ m) :
    (X ^ (Nat.card F ^ m) - X : F[X]).Monic := by
  have hq : 2 ≤ Nat.card F := Finite.one_lt_card
  have hlt : 1 < Nat.card F ^ m := Nat.one_lt_pow (by omega) (by omega)
  refine (monic_X_pow (Nat.card F ^ m)).sub_of_left ?_
  rw [degree_X_pow, degree_X]
  exact Nat.cast_lt.mpr hlt

private lemma natDegree_X_pow_card_pow_sub_X {m : ℕ} (hm : 1 ≤ m) :
    (X ^ (Nat.card F ^ m) - X : F[X]).natDegree = Nat.card F ^ m := by
  have hq : 2 ≤ Nat.card F := Finite.one_lt_card
  have hlt : 1 < Nat.card F ^ m := Nat.one_lt_pow (by omega) (by omega)
  have hdeg_lt : (X : F[X]).natDegree < (X ^ (Nat.card F ^ m) : F[X]).natDegree := by
    rw [natDegree_X, natDegree_X_pow]
    exact hlt
  rw [natDegree_sub_eq_left_of_natDegree_lt hdeg_lt, natDegree_X_pow]

private lemma sum_natDegree_carlitzFactorial_eq_polyaDegreeRecurrence (n : ℕ) :
    (carlitzFactorial F n).natDegree =
      ∑ m ∈ Finset.Icc 1 n, polyaDegreeRecurrence F F[X] m := by
  have _ : Ring.HasFiniteQuotients F[X] := hasFiniteQuotients_polynomial
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_Icc_succ_top (Nat.le_add_left 1 k), ← ih]
    suffices hstep : (carlitzFactorial F (k + 1)).natDegree =
        (carlitzFactorial F k).natDegree + polyaDegreeRecurrence F F[X] (k + 1) by
      omega
    have hq : 2 ≤ Nat.card F := Finite.one_lt_card
    have hqpos : 0 < Nat.card F := by omega
    have hlogq : 0 < Real.log (Nat.card F) := Real.log_pos (by exact_mod_cast hq)
    suffices hreal : ((carlitzFactorial F (k + 1)).natDegree : ℝ) * Real.log (Nat.card F) =
        (((carlitzFactorial F k).natDegree + polyaDegreeRecurrence F F[X] (k + 1) : ℕ) : ℝ) *
          Real.log (Nat.card F) by
      exact Nat.cast_injective (mul_right_cancel₀ hlogq.ne' hreal)
    rw [Nat.cast_add, add_mul, polyaDegreeRecurrence_mul_log_eq]
    have hdeg_sum : ∀ f : F[X], f.Monic →
        (f.natDegree : ℝ) * Real.log (Nat.card F) =
          ∑ᶠ p : HeightOneSpectrum F[X],
            Real.log (Nat.card (F[X] ⧸ p.asIdeal)) *
              ((Associates.mk p.asIdeal).count (Associates.mk (Ideal.span {f})).factors : ℝ) := by
      intro f hfm
      have hf0 : f ≠ 0 := hfm.ne_zero
      have hspan0 : Ideal.span {f} ≠ 0 := by
        simpa [Ideal.zero_eq_bot] using mt Ideal.span_singleton_eq_bot.mp hf0
      have hcard_span : Nat.card (F[X] ⧸ Ideal.span {f}) = Nat.card F ^ f.natDegree := by
        rw [natCard_quotient_span_eq_polyNorm hf0, polyNorm_of_ne_zero hf0]
      have hfin_supp : Function.HasFiniteSupport fun p : HeightOneSpectrum F[X] ↦
          Real.log (Nat.card (F[X] ⧸ p.asIdeal)) *
            ((Associates.mk p.asIdeal).count (Associates.mk (Ideal.span {f})).factors : ℝ) := by
        refine (Ideal.hasFiniteMulSupport hspan0).subset fun p hp ↦ ?_
        simp only [Function.mem_support, ne_eq, mul_eq_zero, Nat.cast_eq_zero, not_or] at hp ⊢
        simp only [Function.mem_mulSupport, HeightOneSpectrum.maxPowDividing, ne_eq,
          Ideal.one_eq_top]
        intro htop
        apply hp.2
        by_contra hcnt
        have hpos : 1 ≤ (Associates.mk p.asIdeal).count
            (Associates.mk (Ideal.span {f})).factors := by omega
        have hle : p.asIdeal ^ (Associates.mk p.asIdeal).count
            (Associates.mk (Ideal.span {f})).factors ≤ p.asIdeal ^ 1 :=
          Ideal.pow_le_pow_right hpos
        rw [htop, pow_one, top_le_iff] at hle
        exact p.isPrime.ne_top hle
      rw [finsum_eq_sum _ hfin_supp]
      have hfac := Ideal.finprod_heightOneSpectrum_factorization hspan0
      have hcard_prod : Nat.card (F[X] ⧸ Ideal.span {f}) =
          ∏ p ∈ hfin_supp.toFinset,
            Nat.card (F[X] ⧸ p.asIdeal) ^
              (Associates.mk p.asIdeal).count (Associates.mk (Ideal.span {f})).factors := by
        have hprod_eq : Ideal.span {f} = ∏ p ∈ hfin_supp.toFinset,
            p.asIdeal ^
              (Associates.mk p.asIdeal).count (Associates.mk (Ideal.span {f})).factors := by
          conv_lhs => rw [← hfac]
          rw [finprod_eq_prod_of_mulSupport_subset _ fun p hp ↦ ?_]
          · rfl
          · rw [Finset.mem_coe, hfin_supp.mem_toFinset]
            simp only [Function.mem_mulSupport, HeightOneSpectrum.maxPowDividing, ne_eq,
              Ideal.one_eq_top] at hp
            simp only [Function.mem_support, ne_eq, mul_eq_zero, Nat.cast_eq_zero, not_or]
            refine ⟨fun h0 ↦ hp ?_, fun h0 ↦ hp (by simp [h0])⟩
            have _ : Finite (F[X] ⧸ p.asIdeal) :=
              Ring.HasFiniteQuotients.finiteQuotient p.ne_bot
            let _ := Ideal.Quotient.field p.asIdeal
            have h2 : 2 ≤ Nat.card (F[X] ⧸ p.asIdeal) := Finite.one_lt_card
            have hlog_pos : 0 < Real.log (Nat.card (F[X] ⧸ p.asIdeal)) :=
              Real.log_pos (by exact_mod_cast (by omega : 1 < Nat.card (F[X] ⧸ p.asIdeal)))
            exact absurd h0 hlog_pos.ne'
        have hcop : (hfin_supp.toFinset : Set (HeightOneSpectrum F[X])).Pairwise
            (Function.onFun IsCoprime fun p : HeightOneSpectrum F[X] ↦
              p.asIdeal ^ ((Associates.mk p.asIdeal).count
                (Associates.mk (Ideal.span {f})).factors)) := fun p _ q _ hpq ↦
          IsCoprime.pow (Ideal.isCoprime_iff_sup_eq.mpr
            (p.isMaximal.coprime_of_ne q.isMaximal (fun h ↦ hpq (HeightOneSpectrum.ext h))))
        have hcop_prod : ∀ (S : Finset (HeightOneSpectrum F[X])),
            Nat.card (F[X] ⧸ ∏ p ∈ S, p.asIdeal ^ ((Associates.mk p.asIdeal).count
              (Associates.mk (Ideal.span {f})).factors)) =
            ∏ p ∈ S, Nat.card (F[X] ⧸ p.asIdeal ^ ((Associates.mk p.asIdeal).count
              (Associates.mk (Ideal.span {f})).factors)) := by
          classical
          intro S
          induction S using Finset.induction_on with
          | empty => simp
          | insert a S ha ih =>
            rw [Finset.prod_insert ha, Finset.prod_insert ha]
            have hcop_a : IsCoprime
                (a.asIdeal ^ ((Associates.mk a.asIdeal).count
                  (Associates.mk (Ideal.span {f})).factors))
                (∏ p ∈ S, p.asIdeal ^ ((Associates.mk p.asIdeal).count
                  (Associates.mk (Ideal.span {f})).factors)) :=
              IsCoprime.prod_right fun p hp ↦
                IsCoprime.pow (Ideal.isCoprime_iff_sup_eq.mpr
                  (a.isMaximal.coprime_of_ne p.isMaximal
                    (fun h ↦ (ne_of_mem_of_not_mem hp ha).symm (HeightOneSpectrum.ext h))))
            rw [Nat.card_congr
              (Ideal.quotientMulEquivQuotientProd _ _ hcop_a).toEquiv,
              Nat.card_prod, ih]
        conv_lhs => rw [hprod_eq]
        rw [hcop_prod]
        refine Finset.prod_congr rfl fun p _ ↦ ?_
        rw [← Submodule.cardQuot_apply, cardQuot_pow_of_prime p.ne_bot, Submodule.cardQuot_apply]
      have hlog_card : Real.log (Nat.card (F[X] ⧸ Ideal.span {f})) =
          ∑ p ∈ hfin_supp.toFinset,
            Real.log (Nat.card (F[X] ⧸ p.asIdeal)) *
              ((Associates.mk p.asIdeal).count (Associates.mk (Ideal.span {f})).factors : ℝ) := by
        rw [hcard_prod, Nat.cast_prod, Real.log_prod fun p _ ↦ ?_]
        · refine Finset.sum_congr rfl fun p _ ↦ ?_
          rw [Nat.cast_pow, Real.log_pow, mul_comm]
        · have _ : Finite (F[X] ⧸ p.asIdeal) :=
            Ring.HasFiniteQuotients.finiteQuotient p.ne_bot
          exact (Nat.cast_ne_zero (R := ℝ)).mpr
            (pow_ne_zero _ (Nat.card_pos (α := F[X] ⧸ p.asIdeal)).ne')
      rw [hcard_span, Nat.cast_pow, Real.log_pow] at hlog_card
      exact hlog_card
    rw [hdeg_sum _ (carlitzFactorial_monic F (k + 1)), hdeg_sum _ (carlitzFactorial_monic F k)]
    have hsupp_all : Function.HasFiniteSupport fun p : HeightOneSpectrum F[X] ↦
        Real.log (Nat.card (F[X] ⧸ p.asIdeal)) *
          ((Associates.mk p.asIdeal).count
            (Associates.mk (Ideal.span {carlitzFactorial F (k + 1)})).factors : ℝ) := by
      refine (Ring.HasFiniteQuotients.finite_cardQuot_heightOneSpectrum_le
        (S := F[X]) (k + 1)).subset fun p hp ↦ ?_
      simp only [Function.mem_support, ne_eq, mul_eq_zero, Nat.cast_eq_zero, not_or] at hp
      by_contra hnot
      simp only [Set.mem_ofPred_eq, Submodule.cardQuot_apply, not_le] at hnot
      apply hp.2
      rw [← bhargavaFactorial_polynomial_univ, count_bhargavaFactorial,
        bhargavaVal_univ_eq_legendreWeight, Nat.legendreWeight_eq_zero_of_lt hnot]
    have hsupp_k_sub :
        (Function.support fun p : HeightOneSpectrum F[X] ↦
          Real.log (Nat.card (F[X] ⧸ p.asIdeal)) *
            ((Associates.mk p.asIdeal).count
              (Associates.mk (Ideal.span {carlitzFactorial F k})).factors : ℝ)) ⊆
        Function.support fun p : HeightOneSpectrum F[X] ↦
          Real.log (Nat.card (F[X] ⧸ p.asIdeal)) *
            ((Associates.mk p.asIdeal).count
              (Associates.mk (Ideal.span {carlitzFactorial F (k + 1)})).factors : ℝ) := by
      intro p hp
      simp only [Function.mem_support, ne_eq, mul_eq_zero, Nat.cast_eq_zero, not_or] at hp ⊢
      refine ⟨hp.1, fun h0 ↦ ?_⟩
      apply hp.2
      rw [← bhargavaFactorial_polynomial_univ, count_bhargavaFactorial] at h0 ⊢
      have hmono := bhargavaVal_mono (p := p) (S := Set.univ) (Nat.le_succ k)
      linarith
    have hsupp_c_sub :
        (Function.support fun p : HeightOneSpectrum F[X] ↦
          Real.log (Nat.card (F[X] ⧸ p.asIdeal)) * (bhargavaCocycle p Set.univ (k + 1) : ℝ)) ⊆
        Function.support fun p : HeightOneSpectrum F[X] ↦
          Real.log (Nat.card (F[X] ⧸ p.asIdeal)) *
            ((Associates.mk p.asIdeal).count
              (Associates.mk (Ideal.span {carlitzFactorial F (k + 1)})).factors : ℝ) := by
      intro p hp
      simp only [Function.mem_support, ne_eq, mul_eq_zero, Nat.cast_eq_zero, not_or] at hp ⊢
      refine ⟨hp.1, fun h0 ↦ ?_⟩
      apply hp.2
      rw [← bhargavaFactorial_polynomial_univ, count_bhargavaFactorial] at h0
      rw [bhargavaCocycle_def, h0]
      simp
    rw [finsum_eq_sum_of_support_subset _ (s := hsupp_all.toFinset)
          (fun _ hp ↦ Finset.mem_coe.mpr (hsupp_all.mem_toFinset.mpr hp)),
      finsum_eq_sum_of_support_subset _ (s := hsupp_all.toFinset)
          (fun _ hp ↦ Finset.mem_coe.mpr (hsupp_all.mem_toFinset.mpr (hsupp_k_sub hp))),
      finsum_eq_sum_of_support_subset _ (s := hsupp_all.toFinset)
          (fun _ hp ↦ Finset.mem_coe.mpr (hsupp_all.mem_toFinset.mpr (hsupp_c_sub hp))),
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [← bhargavaFactorial_polynomial_univ, ← bhargavaFactorial_polynomial_univ,
      count_bhargavaFactorial, count_bhargavaFactorial]
    have hval_succ :
        bhargavaVal p Set.univ (k + 1) =
          bhargavaVal p Set.univ k + bhargavaCocycle p Set.univ (k + 1) := by
      rw [bhargavaCocycle_def, Nat.add_sub_cancel]
      exact (Nat.add_sub_of_le (bhargavaVal_mono (Nat.le_succ k))).symm
    rw [hval_succ, Nat.cast_add, mul_add]

/-- **Explicit divisor-sum formula for `polyaDegreeRecurrence F F[X] n`**:
`b_{F[X]}(n) = ∑_{j=1}^n (if q^j ∣ n then q^j else 0)`. -/
theorem polyaDegreeRecurrence_eq_sum_pow (n : ℕ) :
    polyaDegreeRecurrence F F[X] n =
      ∑ j ∈ Finset.Icc 1 n, if Nat.card F ^ j ∣ n then Nat.card F ^ j else 0 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have hq : 2 ≤ Nat.card F := Finite.one_lt_card
  have h1 := sum_natDegree_carlitzFactorial_eq_polyaDegreeRecurrence (F := F) (k + 1)
  have h0 := sum_natDegree_carlitzFactorial_eq_polyaDegreeRecurrence (F := F) k
  rw [Finset.sum_Icc_succ_top (Nat.le_add_left 1 k), ← h0] at h1
  have hsucc := carlitzFactorial_succ F k
  have hdeg_succ : (carlitzFactorial F (k + 1)).natDegree =
      (carlitzFactorial F k).natDegree +
        ∑ j ∈ Finset.Icc 1 (multiplicity (Nat.card F) (k + 1)), Nat.card F ^ j := by
    rw [hsucc, (carlitzFactorial_monic F k).natDegree_mul
      (monic_prod_of_monic _ _ fun j hj ↦
        monic_X_pow_card_pow_sub_X' (Finset.mem_Icc.mp hj).1),
      natDegree_prod_of_monic _ _ fun j hj ↦
        monic_X_pow_card_pow_sub_X' (Finset.mem_Icc.mp hj).1]
    congr 1
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    exact natDegree_X_pow_card_pow_sub_X (Finset.mem_Icc.mp hj).1
  have hrec_eq : polyaDegreeRecurrence F F[X] (k + 1) =
      ∑ j ∈ Finset.Icc 1 (multiplicity (Nat.card F) (k + 1)), Nat.card F ^ j := by
    omega
  rw [hrec_eq, ← Finset.sum_filter]
  congr 1
  ext j
  simp only [Finset.mem_Icc, Finset.mem_filter]
  have hfin : FiniteMultiplicity (Nat.card F) (k + 1) :=
    FiniteMultiplicity.of_not_isUnit (by simp; omega) (Nat.succ_ne_zero k)
  constructor
  · rintro ⟨hj1, hjle⟩
    have hdvd : Nat.card F ^ j ∣ k + 1 := pow_dvd_of_le_multiplicity hjle
    have hle_k : j ≤ k + 1 := by
      have hlt : j < Nat.card F ^ j := Nat.lt_pow_self hq
      have hle : Nat.card F ^ j ≤ k + 1 := Nat.le_of_dvd (Nat.succ_pos k) hdvd
      omega
    exact ⟨⟨hj1, hle_k⟩, hdvd⟩
  · rintro ⟨⟨hj1, _⟩, hdvd⟩
    exact ⟨hj1, hfin.le_multiplicity_of_pow_dvd hdvd⟩

variable (F)

/-- Expansion of `functionFieldZeta F s` as the monic-polynomial Dirichlet series
$\sum_{d \ge 0} \sum_{\deg f = d,\, f\text{ monic}} \lvert f \rvert^{-s}$
for $\mathrm{Re}(s) > 1$. -/
theorem functionFieldZeta_eq_tsum_monic {s : ℂ} (hs : 1 < s.re) :
    functionFieldZeta F s =
      ∑' d : ℕ, ∑ f ∈ monicPolysOfNatDegree F d, (polyNorm f : ℂ) ^ (-s) := by
  have hq : 2 ≤ Nat.card F := Finite.one_lt_card
  have hq_pos : (0 : ℝ) < (Nat.card F : ℝ) := by exact_mod_cast (by omega : 0 < Nat.card F)
  have hq_ne : (Nat.card F : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq_pos.ne'
  have hterm : ∀ d : ℕ,
      (∑ f ∈ monicPolysOfNatDegree F d, (polyNorm f : ℂ) ^ (-s)) =
        ((Nat.card F : ℂ) ^ (1 - s)) ^ d := by
    intro d
    have hcongr : ∑ f ∈ monicPolysOfNatDegree F d, (polyNorm f : ℂ) ^ (-s) =
        ∑ _f ∈ monicPolysOfNatDegree F d, ((Nat.card F : ℂ) ^ d) ^ (-s) := by
      refine Finset.sum_congr rfl fun f hf ↦ ?_
      obtain ⟨hfm, hdeg⟩ := mem_monicPolysOfNatDegree d |>.mp hf
      rw [hfm.polyNorm, hdeg, Nat.cast_pow]
    rw [hcongr, Finset.sum_const, card_monicPolysOfNatDegree, nsmul_eq_mul, Nat.cast_pow]
    have hpow : ((Nat.card F : ℂ) ^ d) ^ (-s) = ((Nat.card F : ℂ) ^ (-s)) ^ d := by
      clear hcongr
      induction d with
      | zero => simp
      | succ d ih =>
        rw [pow_succ', pow_succ', ← Complex.ofReal_natCast,
          ← Complex.ofReal_pow,
          Complex.mul_cpow_ofReal_nonneg hq_pos.le (pow_nonneg hq_pos.le d),
          Complex.ofReal_pow, Complex.ofReal_natCast, ih]
    rw [hpow, ← mul_pow, sub_eq_add_neg, Complex.cpow_add _ _ hq_ne, Complex.cpow_one]
  simp_rw [hterm]
  have hnorm_lt : ‖(Nat.card F : ℂ) ^ (1 - s)‖ < 1 := by
    rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hq_pos]
    have hre : (1 - s).re < 0 := by simp; linarith
    exact Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hq) hre
  rw [tsum_geometric_of_norm_lt_one hnorm_lt, functionFieldZeta_def]

/-- Exact logarithmic derivative of `functionFieldZeta F`:
$-\zeta'_{F[X]}(s) / \zeta_{F[X]}(s) = \frac{(\log q) q^{1 - s}}{1 - q^{1 - s}}$. -/
theorem neg_logDeriv_functionFieldZeta {s : ℂ} (hs : (Nat.card F : ℂ) ^ (1 - s) ≠ 1) :
    -(deriv (functionFieldZeta F) s / functionFieldZeta F s) =
      (Real.log (Nat.card F) * (Nat.card F : ℂ) ^ (1 - s)) /
        (1 - (Nat.card F : ℂ) ^ (1 - s)) := by
  have hq : 2 ≤ Nat.card F := Finite.one_lt_card
  have hq_pos : (0 : ℝ) < (Nat.card F : ℝ) := by exact_mod_cast (by omega : 0 < Nat.card F)
  have hq_ne : (Nat.card F : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq_pos.ne'
  set c : ℂ := (Real.log (Nat.card F) : ℂ)
  have hcpow_eq : ∀ z : ℂ, (Nat.card F : ℂ) ^ (1 - z) = Complex.exp (c * (1 - z)) := by
    intro z
    rw [Complex.cpow_def_of_ne_zero hq_ne, ← Complex.ofReal_natCast,
      ← Complex.ofReal_log hq_pos.le]
  let g : ℂ → ℂ := fun z ↦ 1 - Complex.exp (c * (1 - z))
  have hg_diff : Differentiable ℂ g :=
    (Complex.differentiable_exp.comp ((differentiable_id.const_sub 1).const_mul c)).const_sub 1
  have hg_deriv : ∀ z : ℂ, deriv g z = c * Complex.exp (c * (1 - z)) := by
    intro z
    have h1 : HasDerivAt (fun w : ℂ ↦ c * (1 - w)) (c * (-1)) z :=
      ((hasDerivAt_id z).const_sub 1).const_mul c
    have h2 : HasDerivAt (fun w : ℂ ↦ 1 - Complex.exp (c * (1 - w)))
        (-(Complex.exp (c * (1 - z)) * (c * (-1)))) z :=
      (Complex.hasDerivAt_exp _ |>.comp z h1).const_sub 1
    rw [h2.deriv]
    ring
  have hzeta_eq : functionFieldZeta F = fun z ↦ (g z)⁻¹ := by
    ext z
    simp only [functionFieldZeta_def, g, hcpow_eq]
  have hgs_ne : g s ≠ 0 := by
    simp only [g, ← hcpow_eq, sub_ne_zero]
    exact Ne.symm hs
  have hderiv_zeta : deriv (functionFieldZeta F) s = -(deriv g s) / (g s) ^ 2 := by
    rw [hzeta_eq]
    exact deriv_inv'' (hg_diff s) hgs_ne
  rw [hderiv_zeta, hg_deriv, show functionFieldZeta F s = (g s)⁻¹ from congrFun hzeta_eq s]
  have hgs_eq : g s = 1 - (Nat.card F : ℂ) ^ (1 - s) := by simp [g, hcpow_eq]
  rw [hgs_eq, ← hcpow_eq]
  field_simp [hgs_ne]

private noncomputable def cardPowDirichletCoeff (n : ℕ) : ℂ :=
  ∑ j ∈ Finset.Icc 1 n, if Nat.card F ^ j = n then (Nat.card F ^ j : ℂ) else 0

private lemma cardPowDirichletCoeff_pow_card {j : ℕ} (hj : 1 ≤ j) :
    cardPowDirichletCoeff F (Nat.card F ^ j) = (Nat.card F ^ j : ℂ) := by
  have hq : 2 ≤ Nat.card F := Finite.one_lt_card
  have hj_le : j ≤ Nat.card F ^ j := Nat.le_of_lt (Nat.lt_pow_self hq)
  rw [cardPowDirichletCoeff, Finset.sum_eq_single j]
  · simp
  · intro i _ hne
    have hpow_ne : Nat.card F ^ i ≠ Nat.card F ^ j :=
      (Nat.pow_right_injective (by omega)).ne hne
    simp [hpow_ne]
  · intro hnot
    exact (hnot (Finset.mem_Icc.mpr ⟨hj, hj_le⟩)).elim

omit [Field F] [Finite F] in
private lemma cardPowDirichletCoeff_eq_zero_of_not_pow {n : ℕ}
    (hnot : ∀ j : ℕ, 1 ≤ j → Nat.card F ^ j ≠ n) :
    cardPowDirichletCoeff F n = 0 := by
  rw [cardPowDirichletCoeff, Finset.sum_eq_zero]
  intro j hj
  simp [hnot j (Finset.mem_Icc.mp hj).1]

private lemma LSeriesHasSum_cardPowDirichletCoeff {s : ℂ} (hs : 1 < s.re) :
    LSeriesHasSum (cardPowDirichletCoeff F) s
      ((Nat.card F : ℂ) ^ (1 - s) / (1 - (Nat.card F : ℂ) ^ (1 - s))) := by
  have hq : 2 ≤ Nat.card F := Finite.one_lt_card
  have hq_pos : (0 : ℝ) < (Nat.card F : ℝ) := by exact_mod_cast (by omega : 0 < Nat.card F)
  have hq_ne : (Nat.card F : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq_pos.ne'
  set r : ℂ := (Nat.card F : ℂ) ^ (1 - s)
  have hr_norm : ‖r‖ < 1 := by
    rw [show r = ((Nat.card F : ℝ) : ℂ) ^ (1 - s) by simp [r],
      Complex.norm_cpow_eq_rpow_re_of_pos hq_pos]
    have hre : (1 - s).re < 0 := by simp; linarith
    exact Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hq) hre
  let f : ℕ → ℕ := fun k ↦ Nat.card F ^ (k + 1)
  have hfinj : Function.Injective f := fun a b hab ↦ by
    have := Nat.pow_right_injective (by omega : 2 ≤ Nat.card F) hab
    omega
  have hgeom : HasSum (fun k : ℕ ↦ r ^ (k + 1)) (r / (1 - r)) := by
    have h0 := hasSum_geometric_of_norm_lt_one hr_norm
    simpa [pow_succ', div_eq_mul_inv] using h0.mul_left r
  rw [LSeriesHasSum]
  refine (hfinj.hasSum_iff fun n hnot ↦ ?_).mp ?_
  · rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · rw [LSeries.term_of_ne_zero hn.ne', cardPowDirichletCoeff_eq_zero_of_not_pow, zero_div]
      intro j hj hpow
      apply hnot
      refine ⟨j - 1, ?_⟩
      dsimp only [f]
      rwa [Nat.sub_add_cancel hj]
  · refine hgeom.congr_fun fun k ↦ ?_
    have hk_ne : f k ≠ 0 := by dsimp only [f]; exact pow_ne_zero _ (by omega)
    simp only [Function.comp_apply, LSeries.term_of_ne_zero hk_ne,
      cardPowDirichletCoeff_pow_card F (Nat.succ_pos k), Nat.cast_pow, f]
    have hpow :
        ((Nat.card F : ℂ) ^ (k + 1)) ^ (-s) = ((Nat.card F : ℂ) ^ (-s)) ^ (k + 1) := by
      induction (k + 1) with
      | zero => simp
      | succ d ih =>
        rw [pow_succ', pow_succ', ← Complex.ofReal_natCast,
          ← Complex.ofReal_pow,
          Complex.mul_cpow_ofReal_nonneg hq_pos.le (pow_nonneg hq_pos.le d),
          Complex.ofReal_pow, Complex.ofReal_natCast, ih]
    rw [div_eq_mul_inv, ← Complex.cpow_neg, Nat.succ_eq_add_one, hpow, ← mul_pow]
    congr 1
    dsimp only [r]
    rw [sub_eq_add_neg, Complex.cpow_add _ _ hq_ne, Complex.cpow_one]

/-- **Function-field Dirichlet series identity** (`\eqref{eq:function-field-dirichlet}`):
$\sum_{n \ge 1} b_{F[X]}(n) n^{-s} =
  \frac{\zeta(s)}{\log q}\left(-\frac{\zeta'_{F[X]}(s)}{\zeta_{F[X]}(s)}\right)$
for $\mathrm{Re}(s) > 1$. -/
theorem LSeriesHasSum_polyaDegreeRecurrence {s : ℂ} (hs : 1 < s.re) :
    LSeriesHasSum (fun n ↦ (polyaDegreeRecurrence F F[X] n : ℂ)) s
      ((riemannZeta s / (Real.log (Nat.card F) : ℂ)) *
        (-(deriv (functionFieldZeta F) s / functionFieldZeta F s))) := by
  have hq : 2 ≤ Nat.card F := Finite.one_lt_card
  have hq_pos : (0 : ℝ) < (Nat.card F : ℝ) := by exact_mod_cast (by omega : 0 < Nat.card F)
  have hlog_ne : (Real.log (Nat.card F) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.log_pos (by exact_mod_cast hq)).ne'
  have hr_ne : (Nat.card F : ℂ) ^ (1 - s) ≠ 1 := by
    intro h1
    have hnorm : ‖(Nat.card F : ℂ) ^ (1 - s)‖ = 1 := by rw [h1, norm_one]
    rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hq_pos] at hnorm
    have hre : (1 - s).re < 0 := by simp; linarith
    have hq_gt1 : (1 : ℝ) < (Nat.card F : ℝ) := by exact_mod_cast (by omega : 1 < Nat.card F)
    have hlt := Real.rpow_lt_one_of_one_lt_of_neg hq_gt1 hre
    linarith
  have hconv_fn : (fun n ↦ (polyaDegreeRecurrence F F[X] n : ℂ)) =
      LSeries.convolution (fun _ ↦ (1 : ℂ)) (cardPowDirichletCoeff F) := by
    ext n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    rw [polyaDegreeRecurrence_eq_sum_pow, Nat.cast_sum, LSeries.convolution_def]
    dsimp only
    rw [Nat.sum_divisorsAntidiagonal' (f := fun _ b ↦ (1 : ℂ) * cardPowDirichletCoeff F b)]
    simp only [one_mul, cardPowDirichletCoeff]
    have hext_icc :
        ∑ i ∈ n.divisors, ∑ j ∈ Finset.Icc 1 i,
          (if Nat.card F ^ j = i then (Nat.card F ^ j : ℂ) else 0) =
        ∑ i ∈ n.divisors, ∑ j ∈ Finset.Icc 1 n,
          (if Nat.card F ^ j = i then (Nat.card F ^ j : ℂ) else 0) := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hi_le : i ≤ n := Nat.le_of_dvd hn (Nat.mem_divisors.mp hi).1
      refine Finset.sum_subset (Finset.Icc_subset_Icc_right hi_le) fun j hj hj_not ↦ ?_
      simp only [Finset.mem_Icc] at hj hj_not
      have hgt : i < j := by omega
      have hne : Nat.card F ^ j ≠ i := by
        have hlt := (Nat.lt_pow_self hq (n := j))
        omega
      simp [hne]
    rw [hext_icc, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
    have hqpow_ge1 : 1 ≤ Nat.card F ^ j := Nat.one_le_pow j _ (by omega)
    by_cases hdvd : Nat.card F ^ j ∣ n
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hdvd h, Nat.cast_pow,
        Finset.sum_eq_single (Nat.card F ^ j)]
      · simp
      · intro b _ hne
        exact ite_eq_right_iff.mpr fun h ↦ absurd h.symm hne
      · intro hnot
        exact (hnot (Nat.mem_divisors.mpr ⟨hdvd, hn.ne'⟩)).elim
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hdvd, Nat.cast_zero, Finset.sum_eq_zero]
      intro b hb
      have hbdvd : b ∣ n := (Nat.mem_divisors.mp hb).1
      have hne : Nat.card F ^ j ≠ b := fun h ↦ hdvd (h ▸ hbdvd)
      exact ite_eq_right_iff.mpr fun h ↦ absurd h hne
  have h1 : LSeriesHasSum (fun _ ↦ (1 : ℂ)) s (riemannZeta s) := by
    rw [← LSeries_one_eq_riemannZeta hs]
    exact (LSeriesSummable_one_iff.mpr hs).LSeriesHasSum
  have h2 := LSeriesHasSum_cardPowDirichletCoeff F (s := s) hs
  have hconv := h1.convolution h2
  rw [← hconv_fn] at hconv
  convert hconv using 1
  rw [neg_logDeriv_functionFieldZeta F hr_ne]
  field_simp [hlog_ne]

/-- Value of `LSeries` for `polyaDegreeRecurrence F F[X]` on `1 < s.re`. -/
theorem LSeries_polyaDegreeRecurrence_eq {s : ℂ} (hs : 1 < s.re) :
    LSeries (fun n ↦ (polyaDegreeRecurrence F F[X] n : ℂ)) s =
      (riemannZeta s / (Real.log (Nat.card F) : ℂ)) *
        (-(deriv (functionFieldZeta F) s / functionFieldZeta F s)) :=
  (LSeriesHasSum_polyaDegreeRecurrence F hs).LSeries_eq

/-- **Periodic vertical pole characterization**:
`q^{1 - s} = 1` if and only if `s = 1 + 2πi k / log q` for some `k : ℤ`. -/
theorem functionFieldZeta_pole_translate (s : ℂ) :
    (Nat.card F : ℂ) ^ (1 - s) = 1 ↔
      ∃ k : ℤ, s = 1 + 2 * Real.pi * Complex.I * k / Real.log (Nat.card F) := by
  have hq : 2 ≤ Nat.card F := Finite.one_lt_card
  have hq_pos : (0 : ℝ) < (Nat.card F : ℝ) := by exact_mod_cast (by omega : 0 < Nat.card F)
  have hq_ne : (Nat.card F : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq_pos.ne'
  have hlog_ne : (Real.log (Nat.card F) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.log_pos (by exact_mod_cast hq)).ne'
  rw [Complex.cpow_def_of_ne_zero hq_ne, ← Complex.ofReal_natCast,
    ← Complex.ofReal_log hq_pos.le, Complex.exp_eq_one_iff]
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨-k, ?_⟩
    apply mul_left_cancel₀ hlog_ne
    calc (Real.log (Nat.card F) : ℂ) * s
        = (Real.log (Nat.card F) : ℂ) - (Real.log (Nat.card F) : ℂ) * (1 - s) := by ring
      _ = (Real.log (Nat.card F) : ℂ) - (k : ℂ) * (2 * Real.pi * Complex.I) := by rw [hk]
      _ = (Real.log (Nat.card F) : ℂ) *
            (1 + 2 * Real.pi * Complex.I * ((-k : ℤ) : ℂ) / Real.log (Nat.card F)) := by
          rw [Int.cast_neg]
          field_simp [hlog_ne]
          ring
  · rintro ⟨k, rfl⟩
    refine ⟨-k, ?_⟩
    rw [Int.cast_neg]
    field_simp [hlog_ne]
    ring

end FunctionFieldZeta

end Polynomial
