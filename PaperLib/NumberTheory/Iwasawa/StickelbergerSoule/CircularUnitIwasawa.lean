/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.ModularityLifting.IwasawaAlgebraBridges
public import PaperLib.NumberTheory.Padics.DirichletLFunction
public import PaperLib.RingTheory.Iwasawa.ElementaryUniqueness
public import PaperLib.RingTheory.Iwasawa.PowerSeriesInvariants
public import TauCeti.NumberTheory.Padics.PadicIntegers
public import TauCeti.RingTheory.Iwasawa.Char.Ideal
import PaperLib.NumberTheory.Iwasawa.PoitouTate
import PaperLib.RingTheory.Iwasawa.FittingCharacteristic
import PaperLib.RingTheory.Iwasawa.FreeResolution
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.RingTheory.PowerSeries.Trunc
import TauCeti.NumberTheory.Padics.RingHoms
import TauCeti.RingTheory.RegularLocalRing.PowerSeries
import TauCeti.RingTheory.RegularLocalRing.UniqueFactorization

/-!
# Convergent $p$-Adic Shifts, Cyclotomic Twists, and Circular-Unit Iwasawa Bridges

This module develops convergent $p$-adic shift and cyclotomic twist automorphisms of
$\Lambda = \mathbb{Z}_p\llbracket X \rrbracket$, shifted Iwasawa modules, four-term global-to-local
Main Conjecture characteristic-ideal equivalences with isotypic exactness, and the Kubota–Leopoldt
interpolation interface, all proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main definitions

* `PaperLib.NumberTheory.StickelbergerSoule.padicShift`, `padicShiftEquiv`, `evalPadicRingHom`,
  `cyclotomicEvalPoint`, `cyclotomicTwistEquiv`: shift/twist automorphisms and evaluation hom.
* `PaperLib.NumberTheory.StickelbergerSoule.ShiftedIwasawaModule`: shifted $\Lambda$-module.
* `PaperLib.NumberTheory.StickelbergerSoule.InterpolatesKubotaLeopoldt`: interpolation predicate.

## Main results

* `ker_evalPadicRingHom`, `isPseudoNullFree_quotient_span_singleton`: evaluation kernel and
  pseudo-null-freeness of nonzero cyclic quotients.
* `mainConjecture_charIdeal_equiv_of_exact₄`, `circularUnit_mainConjecture_equiv`: four-term
  Poitou–Tate Main Conjecture equivalence and $\mu$/$\lambda$-invariant transfer.
* `exact_isotypicRange_of_exact`, `eval_eq_bernoulli_of_interpolatesKubotaLeopoldt`,
  `padicNorm_inv_eq_prime_pow_addVal`: isotypic exactness and Bernoulli interpolation bridge.

## References

* L. C. Washington, *Introduction to Cyclotomic Fields*, 2nd ed., GTM **83**, Springer (1997),
  ISBN 978-0-387-94762-4, Ch. 7 & 13.
* A. Wiles, *The Iwasawa conjecture for totally real fields*, Ann. of Math. (2) **131** (1990),
  no. 3, 493–540, doi:10.2307/1971468.

## Tags

Iwasawa theory, circular units, Kubota-Leopoldt L-function, characteristic ideal, cyclotomic twist
-/

public section

open scoped PowerSeries BigOperators
open PowerSeries

namespace PaperLib.NumberTheory.StickelbergerSoule

/-! ### 1. Convergent $p$-Adic Shifts and Cyclotomic Twist Automorphisms -/

section PadicShift

variable {p : ℕ} [hp : Fact p.Prime]

/-- Convergent $p$-adic Taylor shift $f(X + \alpha)$ of $f \in \mathbb{Z}_p\llbracket X \rrbracket$
with $k$-th coefficient $\sum_{m=0}^\infty \binom{k+m}{k} f_{k+m} \alpha^m$. -/
noncomputable def padicShift (α : ℤ_[p]) (f : ℤ_[p]⟦X⟧) : ℤ_[p]⟦X⟧ :=
  PowerSeries.mk fun k ↦
    ∑' m : ℕ, (Nat.choose (k + m) k : ℤ_[p]) * f.coeff (k + m) * α ^ m

/-- Definitional formula for `padicShift`. -/
theorem padicShift_def (α : ℤ_[p]) (f : ℤ_[p]⟦X⟧) :
    padicShift α f = PowerSeries.mk fun k ↦
      ∑' m : ℕ, (Nat.choose (k + m) k : ℤ_[p]) * f.coeff (k + m) * α ^ m := by
  rw [padicShift]

/-- Coefficient formula for `padicShift`. -/
@[simp, grind =]
theorem coeff_padicShift (α : ℤ_[p]) (f : ℤ_[p]⟦X⟧) (k : ℕ) :
    (padicShift α f).coeff k =
      ∑' m : ℕ, (Nat.choose (k + m) k : ℤ_[p]) * f.coeff (k + m) * α ^ m := by
  rw [padicShift_def, PowerSeries.coeff_mk]

/-- Every coefficient series of `padicShift α f` is summable when $\|\alpha\|_p < 1$. -/
theorem summable_padicShift_term {α : ℤ_[p]} (hα : ‖(α : ℚ_[p])‖ < 1) (f : ℤ_[p]⟦X⟧) (k : ℕ) :
    Summable fun m : ℕ ↦ (Nat.choose (k + m) k : ℤ_[p]) * f.coeff (k + m) * α ^ m := by
  refine .of_norm_bounded (g := fun m : ℕ ↦ ‖α‖ ^ m)
    (summable_geometric_of_lt_one (norm_nonneg α) hα) fun m ↦ ?_
  rw [norm_mul, norm_pow]
  exact mul_le_of_le_one_left (pow_nonneg (norm_nonneg α) m) (PadicInt.norm_le_one _)

/-- Constant coefficient of `padicShift α f` equals `Iwasawa.evalPadicPowerSeries f α`. -/
@[simp, grind =]
theorem constantCoeff_padicShift (α : ℤ_[p]) (f : ℤ_[p]⟦X⟧) :
    (padicShift α f).constantCoeff = Iwasawa.evalPadicPowerSeries f α := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_padicShift, Iwasawa.evalPadicPowerSeries_def]
  exact tsum_congr fun m ↦ by simp only [zero_add, Nat.choose_zero_right, Nat.cast_one, one_mul]

/-- Shifting by $0$ is the identity on $\mathbb{Z}_p\llbracket X \rrbracket$. -/
@[simp, grind =]
theorem padicShift_zero (f : ℤ_[p]⟦X⟧) : padicShift (0 : ℤ_[p]) f = f := by
  refine PowerSeries.ext fun k ↦ ?_
  rw [coeff_padicShift, tsum_eq_single 0]
  · simp
  · intro m hm; rw [zero_pow hm, mul_zero]

/-- Shifting a constant power series leaves it unchanged. -/
@[simp, grind =]
theorem padicShift_C (α c : ℤ_[p]) : padicShift α (PowerSeries.C c) = PowerSeries.C c := by
  refine PowerSeries.ext fun k ↦ ?_
  rw [coeff_padicShift]
  cases k with
  | zero =>
    rw [tsum_eq_single 0]
    · simp
    · intro m hm; simp [PowerSeries.coeff_C, hm]
  | succ k =>
    rw [PowerSeries.coeff_C, ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.succ_ne_zero k)]
    exact (tsum_congr fun m ↦ by simp [Nat.succ_add]).trans tsum_zero

/-- Shifting the indeterminate $X$ by $\alpha$ produces $X + C(\alpha)$. -/
@[simp, grind =]
theorem padicShift_X (α : ℤ_[p]) :
    padicShift α (PowerSeries.X : ℤ_[p]⟦X⟧) = PowerSeries.X + PowerSeries.C α := by
  refine PowerSeries.ext fun k ↦ ?_
  rw [coeff_padicShift, map_add]
  rcases k with _ | _ | k
  · rw [tsum_eq_single 1]
    · simp
    · intro m hm; simp [PowerSeries.coeff_X, hm]
  · rw [tsum_eq_single 0]
    · simp
    · intro m hm; simp [PowerSeries.coeff_X, hm]
  · rw [PowerSeries.coeff_X, ite_eq_right_iff.mpr (by omega), PowerSeries.coeff_C,
      ite_eq_right_iff.mpr (by omega), add_zero]
    exact (tsum_congr fun m ↦ by simp [PowerSeries.coeff_X, show k + 2 + m ≠ 1 by omega]).trans
      tsum_zero

/-- Additivity of `padicShift α` on the open unit disk $\|\alpha\|_p < 1$. -/
theorem padicShift_add {α : ℤ_[p]} (hα : ‖(α : ℚ_[p])‖ < 1) (f g : ℤ_[p]⟦X⟧) :
    padicShift α (f + g) = padicShift α f + padicShift α g := by
  refine PowerSeries.ext fun k ↦ ?_
  rw [map_add, coeff_padicShift, coeff_padicShift, coeff_padicShift]
  have hcongr : (fun m : ℕ ↦ (Nat.choose (k + m) k : ℤ_[p]) * (f + g).coeff (k + m) * α ^ m) =
      fun m ↦ (Nat.choose (k + m) k : ℤ_[p]) * f.coeff (k + m) * α ^ m +
        (Nat.choose (k + m) k : ℤ_[p]) * g.coeff (k + m) * α ^ m :=
    funext fun m ↦ by rw [map_add]; ring
  rw [hcongr]
  exact (summable_padicShift_term hα f k).tsum_add (summable_padicShift_term hα g k)

private theorem p_dvd_of_norm_lt_one {α : ℤ_[p]} (hα : ‖(α : ℚ_[p])‖ < 1) : (p : ℤ_[p]) ∣ α :=
  (PadicInt.norm_lt_one_iff_dvd α).mp hα

private theorem toZModPow_pow_eq_zero {α : ℤ_[p]} (hα : ‖(α : ℚ_[p])‖ < 1) (N : ℕ) :
    (PadicInt.toZModPow N α) ^ N = 0 := by
  obtain ⟨β, rfl⟩ := p_dvd_of_norm_lt_one hα
  rw [← map_pow, mul_pow, map_mul, map_pow, map_natCast, ← Nat.cast_pow, ZMod.natCast_self,
    zero_mul]

private theorem toZModPow_coeff_padicShift_eq_sum {α : ℤ_[p]} (hα : ‖(α : ℚ_[p])‖ < 1)
    (f : ℤ_[p]⟦X⟧) (k N : ℕ) :
    PadicInt.toZModPow N ((padicShift α f).coeff k) =
      ∑ m ∈ Finset.range N,
        PadicInt.toZModPow N ((Nat.choose (k + m) k : ℤ_[p]) * f.coeff (k + m) * α ^ m) := by
  rw [coeff_padicShift, ← (summable_padicShift_term hα f k).sum_add_tsum_nat_add N, map_add,
    map_sum]
  obtain ⟨β, hβ⟩ := p_dvd_of_norm_lt_one hα
  have hsub : Summable fun m : ℕ ↦
      (Nat.choose (k + (m + N)) k : ℤ_[p]) * f.coeff (k + (m + N)) * β ^ N * α ^ m := by
    refine .of_norm_bounded (g := fun m : ℕ ↦ ‖α‖ ^ m)
      (summable_geometric_of_lt_one (norm_nonneg α) hα) fun m ↦ ?_
    rw [norm_mul, norm_pow]
    exact mul_le_of_le_one_left (pow_nonneg (norm_nonneg α) m) (PadicInt.norm_le_one _)
  have htail :
      (∑' m : ℕ, (Nat.choose (k + (m + N)) k : ℤ_[p]) * f.coeff (k + (m + N)) * α ^ (m + N)) =
        (p : ℤ_[p]) ^ N * ∑' m : ℕ, (Nat.choose (k + (m + N)) k : ℤ_[p]) *
          f.coeff (k + (m + N)) * β ^ N * α ^ m := by
    rw [← (hsub.hasSum.mul_left ((p : ℤ_[p]) ^ N)).tsum_eq]
    exact tsum_congr fun m ↦ by rw [pow_add, hβ, mul_pow]; ring
  rw [htail, map_mul, map_pow, map_natCast, ← Nat.cast_pow, ZMod.natCast_self, zero_mul, add_zero]

private theorem coeff_comp_X_add_C_eq_sum {R : Type*} [CommRing R] (P : Polynomial R) (a : R)
    (k : ℕ) :
    (P.comp (Polynomial.X + Polynomial.C a)).coeff k =
      ∑ n ∈ Finset.range (P.natDegree + 1),
        if k ≤ n then P.coeff n * (Nat.choose n k : R) * a ^ (n - k) else 0 := by
  conv_lhs => rw [P.as_sum_range_C_mul_X_pow]
  rw [Polynomial.sum_comp]
  change Polynomial.lcoeff R k _ = _
  rw [map_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  change ((Polynomial.C (P.coeff n) * Polynomial.X ^ n).comp
      (Polynomial.X + Polynomial.C a)).coeff k = _
  rw [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp,
    Polynomial.coeff_C_mul, add_pow]
  have hsum_coeff : (∑ m ∈ Finset.range (n + 1),
      Polynomial.X ^ m * Polynomial.C a ^ (n - m) * ((n.choose m : ℕ) : Polynomial R)).coeff k =
      ∑ m ∈ Finset.range (n + 1),
        (Polynomial.X ^ m * Polynomial.C a ^ (n - m) *
          ((n.choose m : ℕ) : Polynomial R)).coeff k :=
    map_sum (Polynomial.lcoeff R k) _ _
  rw [hsum_coeff]
  have hterm : ∀ m ∈ Finset.range (n + 1),
      (Polynomial.X ^ m * Polynomial.C a ^ (n - m) * ((n.choose m : ℕ) : Polynomial R)).coeff k =
        if m = k then (Nat.choose n k : R) * a ^ (n - k) else 0 := fun m _ ↦ by
    rw [← Polynomial.C_pow, ← Polynomial.C_eq_natCast, mul_assoc, ← map_mul, Polynomial.coeff_mul_C,
      Polynomial.coeff_X_pow]
    by_cases hmk : m = k
    · subst hmk; simp [mul_comm]
    · simp [hmk, Ne.symm hmk]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' (Finset.range (n + 1)) k]
  simp only [Finset.mem_range, Nat.lt_succ_iff]
  split_ifs with hkn
  · ring
  · simp

private theorem coeff_comp_X_add_C_trunc {R : Type*} [CommRing R] {a : R} {N : ℕ}
    (ha : a ^ N = 0) (P : Polynomial R) {M k : ℕ} (hP : ∀ d, M ≤ d → P.coeff d = 0)
    (hM : k + N ≤ M) :
    (P.comp (Polynomial.X + Polynomial.C a)).coeff k =
      ∑ m ∈ Finset.range N, (Nat.choose (k + m) k : R) * P.coeff (k + m) * a ^ m := by
  have hsum : (P.comp (Polynomial.X + Polynomial.C a)).coeff k =
      ∑ n ∈ Finset.range M,
        if k ≤ n then P.coeff n * (Nat.choose n k : R) * a ^ (n - k) else 0 := by
    rw [coeff_comp_X_add_C_eq_sum]
    have h1 : ∀ n ∈ Finset.range (P.natDegree + 1), n ∉ Finset.range M →
        (if k ≤ n then P.coeff n * (Nat.choose n k : R) * a ^ (n - k) else 0) = 0 :=
      fun n _ hn ↦ by simp [hP n (not_lt.mp (Finset.mem_range.not.mp hn))]
    have h2 : ∀ n ∈ Finset.range M, n ∉ Finset.range (P.natDegree + 1) →
        (if k ≤ n then P.coeff n * (Nat.choose n k : R) * a ^ (n - k) else 0) = 0 := by
      intro n _ hn; rw [Finset.mem_range, not_lt] at hn
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]; simp
    exact (Finset.sum_subset_zero_on_sdiff Finset.subset_union_left (fun n hn ↦ by
      simp only [Finset.mem_sdiff, Finset.mem_union] at hn
      exact h2 n (hn.1.resolve_left hn.2) hn.2) fun _ _ ↦ rfl).trans
      (Finset.sum_subset_zero_on_sdiff Finset.subset_union_right (fun n hn ↦ by
        simp only [Finset.mem_sdiff, Finset.mem_union] at hn
        exact h1 n (hn.1.resolve_right hn.2) hn.2) fun _ _ ↦ rfl).symm
  rw [hsum, ← Finset.sum_subset (Finset.range_mono hM)]
  · rw [Finset.sum_range_add, Finset.sum_eq_zero fun x hx ↦
      ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr (Finset.mem_range.mp hx)), zero_add]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [ite_eq_left_iff.mpr fun h ↦ absurd (Nat.le_add_right k m) h, Nat.add_sub_cancel_left]; ring
  · intro n hn hnk; rw [Finset.mem_range] at hn hnk
    have hpow : a ^ (n - k) = 0 := by
      rw [← Nat.add_sub_of_le (show N ≤ n - k by omega), pow_add, ha, zero_mul]
    simp [hpow]

private theorem coeff_comp_X_add_C_eq_of_coeff_eq {R : Type*} [CommRing R] {a : R} {N k : ℕ}
    (ha : a ^ N = 0) {P Q : Polynomial R} (heq : ∀ d < k + N, P.coeff d = Q.coeff d) :
    (P.comp (Polynomial.X + Polynomial.C a)).coeff k =
      (Q.comp (Polynomial.X + Polynomial.C a)).coeff k := by
  suffices hzero : ((P - Q).comp (Polynomial.X + Polynomial.C a)).coeff k = 0 by
    rw [Polynomial.sub_comp, Polynomial.coeff_sub] at hzero; exact sub_eq_zero.mp hzero
  rw [coeff_comp_X_add_C_eq_sum]
  refine Finset.sum_eq_zero fun n _ ↦ ?_
  split_ifs with hkn
  · by_cases hn : n < k + N
    · simp [heq n hn]
    · have hpow : a ^ (n - k) = 0 := by
        rw [← Nat.add_sub_of_le (show N ≤ n - k by omega), pow_add, ha, zero_mul]
      simp [hpow]
  · rfl

private theorem toZModPow_coeff_padicShift_eq_poly {α : ℤ_[p]} (hα : ‖(α : ℚ_[p])‖ < 1)
    (f : ℤ_[p]⟦X⟧) {N k M : ℕ} (hM : k + N ≤ M) :
    PadicInt.toZModPow N ((padicShift α f).coeff k) =
      (((f.trunc M).map (PadicInt.toZModPow N)).comp
        (Polynomial.X + Polynomial.C (PadicInt.toZModPow N α))).coeff k := by
  rw [toZModPow_coeff_padicShift_eq_sum hα f k N,
    coeff_comp_X_add_C_trunc (toZModPow_pow_eq_zero hα N) _ (fun d hd ↦ by
      rw [Polynomial.coeff_map, PowerSeries.coeff_trunc,
        ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hd), map_zero]) hM]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hlt : k + m < M := by have := Finset.mem_range.mp hm; omega
  rw [Polynomial.coeff_map, PowerSeries.coeff_trunc, ite_eq_left_iff.mpr fun h ↦ absurd hlt h]
  simp only [map_mul, map_pow, map_natCast]

/-- Multiplicativity of `padicShift α` on the open unit disk $\|\alpha\|_p < 1$. -/
theorem padicShift_mul {α : ℤ_[p]} (hα : ‖(α : ℚ_[p])‖ < 1) (f g : ℤ_[p]⟦X⟧) :
    padicShift α (f * g) = padicShift α f * padicShift α g := by
  refine PowerSeries.ext fun k ↦ (PadicInt.ext_of_toZModPow (p := p)).mp fun N ↦ ?_
  let π : ℤ_[p] →+* ZMod (p ^ N) := PadicInt.toZModPow N
  let M := k + N
  have hagree : ∀ d < M, (((f * g).trunc M).map π).coeff d =
      (((f.trunc M).map π) * ((g.trunc M).map π)).coeff d := fun d hd ↦ by
    simp only [Polynomial.coeff_map, PowerSeries.coeff_trunc,
      ite_eq_left_iff.mpr fun h ↦ absurd hd h, PowerSeries.coeff_mul,
      Polynomial.coeff_mul, map_sum, map_mul]
    refine Finset.sum_congr rfl fun ij hij ↦ ?_
    have hsum := Finset.mem_antidiagonal.mp hij
    rw [ite_eq_left_iff.mpr (by omega), ite_eq_left_iff.mpr (by omega)]
  rw [toZModPow_coeff_padicShift_eq_poly hα (f * g) (le_refl M),
    coeff_comp_X_add_C_eq_of_coeff_eq (toZModPow_pow_eq_zero hα N) hagree, Polynomial.mul_comp,
    Polynomial.coeff_mul, PowerSeries.coeff_mul, map_sum]
  refine Finset.sum_congr rfl fun ij hij ↦ ?_
  have hsum := Finset.mem_antidiagonal.mp hij
  rw [map_mul, toZModPow_coeff_padicShift_eq_poly hα f (show ij.1 + N ≤ M by omega),
    toZModPow_coeff_padicShift_eq_poly hα g (show ij.2 + N ≤ M by omega)]

/-- Composition law `padicShift β (padicShift α f) = padicShift (α + β) f`. -/
theorem padicShift_comp {α β : ℤ_[p]} (hα : ‖(α : ℚ_[p])‖ < 1) (hβ : ‖(β : ℚ_[p])‖ < 1)
    (f : ℤ_[p]⟦X⟧) : padicShift β (padicShift α f) = padicShift (α + β) f := by
  have hαβ : ‖((α + β : ℤ_[p]) : ℚ_[p])‖ < 1 := by
    rw [PadicInt.coe_add]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt hα hβ)
  refine PowerSeries.ext fun k ↦ (PadicInt.ext_of_toZModPow (p := p)).mp fun N ↦ ?_
  let π : ℤ_[p] →+* ZMod (p ^ N) := PadicInt.toZModPow N
  let M₁ := k + N; let M₂ := M₁ + N
  let P₂ := ((f.trunc M₂).map π).comp (Polynomial.X + Polynomial.C (π α))
  have hagree : ∀ d < M₁, (((padicShift α f).trunc M₁).map π).coeff d = P₂.coeff d :=
    fun d hd ↦ by
      simp only [P₂, Polynomial.coeff_map, PowerSeries.coeff_trunc,
        ite_eq_left_iff.mpr fun h ↦ absurd hd h]
      exact toZModPow_coeff_padicShift_eq_poly hα f (show d + N ≤ M₂ by omega)
  rw [toZModPow_coeff_padicShift_eq_poly hβ (padicShift α f) (le_refl M₁),
    coeff_comp_X_add_C_eq_of_coeff_eq (toZModPow_pow_eq_zero hβ N) hagree]
  have hcomp : P₂.comp (Polynomial.X + Polynomial.C (π β)) =
      ((f.trunc M₂).map π).comp (Polynomial.X + Polynomial.C (π (α + β))) := by
    simp only [P₂, Polynomial.comp_assoc, Polynomial.add_comp, Polynomial.X_comp, Polynomial.C_comp,
      map_add]
    congr 1; ring
  rw [hcomp, ← toZModPow_coeff_padicShift_eq_poly hαβ f (show k + N ≤ M₂ by omega)]

/-- Convergent $p$-adic Taylor-shift algebra automorphism $f(X) \mapsto f(X + \alpha)$ of
$\mathbb{Z}_p\llbracket X \rrbracket$ for $\|\alpha\|_p < 1$. -/
noncomputable def padicShiftEquiv (α : ℤ_[p]) (hα : ‖(α : ℚ_[p])‖ < 1) :
    ℤ_[p]⟦X⟧ ≃ₐ[ℤ_[p]] ℤ_[p]⟦X⟧ where
  toFun := padicShift α
  invFun := padicShift (-α)
  left_inv f := by
    rw [padicShift_comp hα (by simpa [PadicInt.coe_neg] using hα), add_neg_cancel, padicShift_zero]
  right_inv f := by
    rw [padicShift_comp (by simpa [PadicInt.coe_neg] using hα) hα, neg_add_cancel, padicShift_zero]
  map_mul' := padicShift_mul hα
  map_add' := padicShift_add hα
  commutes' c := padicShift_C α c

/-- Applying `padicShiftEquiv α hα` evaluates to `padicShift α`. -/
theorem padicShiftEquiv_apply (α : ℤ_[p]) (hα : ‖(α : ℚ_[p])‖ < 1) (f : ℤ_[p]⟦X⟧) :
    padicShiftEquiv α hα f = padicShift α f := (rfl)

/-- `padicShiftEquiv α hα` sends `X` to `X + C α`. -/
@[simp, grind =]
theorem padicShiftEquiv_X (α : ℤ_[p]) (hα : ‖(α : ℚ_[p])‖ < 1) :
    padicShiftEquiv α hα (PowerSeries.X : ℤ_[p]⟦X⟧) = PowerSeries.X + PowerSeries.C α :=
  padicShift_X α

/-- `padicShiftEquiv α hα` fixes every constant power series `C c`. -/
@[simp, grind =]
theorem padicShiftEquiv_C (α : ℤ_[p]) (hα : ‖(α : ℚ_[p])‖ < 1) (c : ℤ_[p]) :
    padicShiftEquiv α hα (PowerSeries.C c) = PowerSeries.C c :=
  padicShift_C α c

/-- Constant coefficient of `padicShiftEquiv α hα f` equals `Iwasawa.evalPadicPowerSeries f α`. -/
@[simp, grind =]
theorem constantCoeff_padicShiftEquiv (α : ℤ_[p]) (hα : ‖(α : ℚ_[p])‖ < 1) (f : ℤ_[p]⟦X⟧) :
    (padicShiftEquiv α hα f).constantCoeff = Iwasawa.evalPadicPowerSeries f α :=
  constantCoeff_padicShift α f

/-- Composing `padicShiftEquiv α` with `padicShiftEquiv (-α)` yields the identity. -/
@[simp, grind =]
theorem padicShiftEquiv_neg_apply (α : ℤ_[p]) (hα : ‖(α : ℚ_[p])‖ < 1)
    (hα' : ‖((-α : ℤ_[p]) : ℚ_[p])‖ < 1) (f : ℤ_[p]⟦X⟧) :
    padicShiftEquiv α hα (padicShiftEquiv (-α) hα' f) = f := by
  change padicShift α (padicShift (-α) f) = f
  rw [padicShift_comp hα' hα, neg_add_cancel, padicShift_zero]

/-- The inverse of `padicShiftEquiv α hα` is `padicShiftEquiv (-α)`. -/
@[simp]
theorem padicShiftEquiv_symm (α : ℤ_[p]) (hα : ‖(α : ℚ_[p])‖ < 1) :
    (padicShiftEquiv α hα).symm = padicShiftEquiv (-α) (by simpa [PadicInt.coe_neg] using hα) :=
  AlgEquiv.ext fun _ ↦ rfl

/-- `RingHomInvPair` instance for `padicShiftEquiv α hα` and its inverse. -/
instance instRingHomInvPairPadicShift (α : ℤ_[p]) (hα : ‖(α : ℚ_[p])‖ < 1) :
    RingHomInvPair (padicShiftEquiv α hα : ℤ_[p]⟦X⟧ →+* ℤ_[p]⟦X⟧)
      ((padicShiftEquiv α hα).symm : ℤ_[p]⟦X⟧ →+* ℤ_[p]⟦X⟧) where
  comp_eq := RingHom.ext fun x ↦ (padicShiftEquiv α hα).symm_apply_apply x
  comp_eq₂ := RingHom.ext fun x ↦ (padicShiftEquiv α hα).apply_symm_apply x

/-- Symmetric `RingHomInvPair` instance for `(padicShiftEquiv α hα).symm`. -/
instance instRingHomInvPairPadicShiftSymm (α : ℤ_[p]) (hα : ‖(α : ℚ_[p])‖ < 1) :
    RingHomInvPair ((padicShiftEquiv α hα).symm : ℤ_[p]⟦X⟧ →+* ℤ_[p]⟦X⟧)
      (padicShiftEquiv α hα : ℤ_[p]⟦X⟧ →+* ℤ_[p]⟦X⟧) where
  comp_eq := RingHom.ext fun x ↦ (padicShiftEquiv α hα).apply_symm_apply x
  comp_eq₂ := RingHom.ext fun x ↦ (padicShiftEquiv α hα).symm_apply_apply x

/-- Convergent $p$-adic evaluation ring homomorphism $\mathbb{Z}_p\llbracket X \rrbracket \to
\mathbb{Z}_p$ at $\alpha$ ($\|\alpha\|_p < 1$). -/
noncomputable def evalPadicRingHom (α : ℤ_[p]) (hα : ‖(α : ℚ_[p])‖ < 1) : ℤ_[p]⟦X⟧ →+* ℤ_[p] :=
  PowerSeries.constantCoeff.comp (padicShiftEquiv α hα).toRingHom

/-- Applying `evalPadicRingHom α hα` evaluates to `Iwasawa.evalPadicPowerSeries f α`. -/
@[simp, grind =]
theorem evalPadicRingHom_apply (α : ℤ_[p]) (hα : ‖(α : ℚ_[p])‖ < 1) (f : ℤ_[p]⟦X⟧) :
    evalPadicRingHom α hα f = Iwasawa.evalPadicPowerSeries f α :=
  constantCoeff_padicShift α f

/-- `evalPadicRingHom α hα` is surjective onto $\mathbb{Z}_p$. -/
theorem evalPadicRingHom_surjective (α : ℤ_[p]) (hα : ‖(α : ℚ_[p])‖ < 1) :
    Function.Surjective (evalPadicRingHom α hα) := fun c ↦ ⟨PowerSeries.C c, by simp⟩

/-- The kernel of `evalPadicRingHom α hα` is the principal ideal $(X - C(\alpha))$. -/
theorem ker_evalPadicRingHom (α : ℤ_[p]) (hα : ‖(α : ℚ_[p])‖ < 1) :
    RingHom.ker (evalPadicRingHom α hα) = Ideal.span {PowerSeries.X - PowerSeries.C α} := by
  ext f
  rw [RingHom.mem_ker, evalPadicRingHom_apply, ← constantCoeff_padicShiftEquiv α hα f,
    ← PowerSeries.X_dvd_iff, Ideal.mem_span_singleton]
  have hsymm : (padicShiftEquiv α hα).symm PowerSeries.X = PowerSeries.X - PowerSeries.C α := by
    rw [padicShiftEquiv_symm, padicShiftEquiv_X, map_neg, sub_eq_add_neg]
  refine ⟨fun ⟨q, hq⟩ ↦ ⟨(padicShiftEquiv α hα).symm q, ?_⟩, fun ⟨q, hq⟩ ↦
    ⟨padicShiftEquiv α hα q, by
      rw [hq, map_mul, map_sub, padicShiftEquiv_X, padicShiftEquiv_C, add_sub_cancel_right]⟩⟩
  have h1 := congrArg (padicShiftEquiv α hα).symm hq
  simpa only [AlgEquiv.symm_apply_apply, map_mul, hsymm] using h1

/-- Multiplicativity of `Iwasawa.evalPadicPowerSeries` on $\|\alpha\|_p < 1$. -/
theorem evalPadicPowerSeries_mul (f g : ℤ_[p]⟦X⟧) {α : ℤ_[p]} (hα : ‖(α : ℚ_[p])‖ < 1) :
    Iwasawa.evalPadicPowerSeries (f * g) α =
      Iwasawa.evalPadicPowerSeries f α * Iwasawa.evalPadicPowerSeries g α := by
  simpa only [evalPadicRingHom_apply] using map_mul (evalPadicRingHom α hα) f g

/-- Units of $\mathbb{Z}_p\llbracket X \rrbracket$ evaluate to units of $\mathbb{Z}_p$ on
$\|\alpha\|_p < 1$. -/
theorem evalPadicPowerSeries_isUnit_of_isUnit {f : ℤ_[p]⟦X⟧} (hf : IsUnit f) {α : ℤ_[p]}
    (hα : ‖(α : ℚ_[p])‖ < 1) : IsUnit (Iwasawa.evalPadicPowerSeries f α) := by
  simpa only [evalPadicRingHom_apply] using hf.map (evalPadicRingHom α hα)

private noncomputable def rescaleUnitsEquiv {R : Type*} [CommRing R] (u : Rˣ) :
    R⟦X⟧ ≃ₐ[R] R⟦X⟧ where
  toFun := PowerSeries.rescale (u : R)
  invFun := PowerSeries.rescale ((u⁻¹ : Rˣ) : R)
  left_inv f := by ext n; simp [PowerSeries.coeff_rescale, ← mul_assoc, ← mul_pow]
  right_inv f := by ext n; simp [PowerSeries.coeff_rescale, ← mul_assoc, ← mul_pow]
  map_mul' f g := map_mul (PowerSeries.rescale (u : R)) f g
  map_add' f g := map_add (PowerSeries.rescale (u : R)) f g
  commutes' c := by
    ext n; cases n with
    | zero => simp [PowerSeries.coeff_rescale]
    | succ n => simp [PowerSeries.coeff_rescale]

/-- Cyclotomic twist automorphism of $\mathbb{Z}_p\llbracket X \rrbracket$ sending
$1 + X \mapsto C(u)(1 + X)$ for a $1$-unit $u \in 1 + p\mathbb{Z}_p$. -/
noncomputable def cyclotomicTwistEquiv (u : ℤ_[p]ˣ)
    (hu : ‖(((u : ℤ_[p]) - 1 : ℤ_[p]) : ℚ_[p])‖ < 1) : ℤ_[p]⟦X⟧ ≃ₐ[ℤ_[p]] ℤ_[p]⟦X⟧ :=
  (padicShiftEquiv ((u : ℤ_[p]) - 1) hu).trans (rescaleUnitsEquiv u)

/-- `cyclotomicTwistEquiv u hu` sends $X$ to $C(u) X + C(u - 1)$. -/
@[simp, grind =]
theorem cyclotomicTwistEquiv_X (u : ℤ_[p]ˣ) (hu : ‖(((u : ℤ_[p]) - 1 : ℤ_[p]) : ℚ_[p])‖ < 1) :
    cyclotomicTwistEquiv u hu (PowerSeries.X : ℤ_[p]⟦X⟧) =
      PowerSeries.C (u : ℤ_[p]) * PowerSeries.X + PowerSeries.C ((u : ℤ_[p]) - 1) := by
  change rescaleUnitsEquiv u (padicShiftEquiv ((u : ℤ_[p]) - 1) hu PowerSeries.X) = _
  rw [padicShiftEquiv_X, map_add]
  refine PowerSeries.ext fun n ↦ ?_
  rcases n with _ | _ | n
  · rw [map_add, map_add]
    change (PowerSeries.rescale (u : ℤ_[p]) PowerSeries.X).coeff 0 +
      (PowerSeries.rescale (u : ℤ_[p]) (PowerSeries.C ((u : ℤ_[p]) - 1))).coeff 0 = _
    rw [PowerSeries.coeff_rescale, PowerSeries.coeff_rescale]
    simp
  · simp [rescaleUnitsEquiv, PowerSeries.coeff_rescale]
  · simp [rescaleUnitsEquiv, PowerSeries.coeff_rescale]

/-- `cyclotomicTwistEquiv u hu` sends $1 + X$ to $C(u)(1 + X)$. -/
@[simp, grind =]
theorem cyclotomicTwistEquiv_one_add_X (u : ℤ_[p]ˣ)
    (hu : ‖(((u : ℤ_[p]) - 1 : ℤ_[p]) : ℚ_[p])‖ < 1) :
    cyclotomicTwistEquiv u hu (1 + PowerSeries.X) =
      PowerSeries.C (u : ℤ_[p]) * (1 + PowerSeries.X) := by
  rw [map_add, map_one, cyclotomicTwistEquiv_X, map_sub, map_one]; ring

end PadicShift

section CyclotomicEvalPoints

/-- The canonical $1$-unit $1 + p \in \mathbb{Z}_p^\times$. -/
noncomputable def cyclotomicBaseUnit (p : ℕ) [Fact p.Prime] : ℤ_[p]ˣ :=
  (PadicInt.isUnit_one_add_of_dvd (dvd_refl (p : ℤ_[p]))).unit

/-- Definitional formula for `cyclotomicBaseUnit`. -/
theorem cyclotomicBaseUnit_def (p : ℕ) [Fact p.Prime] :
    cyclotomicBaseUnit p = (PadicInt.isUnit_one_add_of_dvd (dvd_refl (p : ℤ_[p]))).unit := by
  rw [cyclotomicBaseUnit]

/-- Underlying $\mathbb{Z}_p$ value of `cyclotomicBaseUnit p` is $1 + p$. -/
@[simp, grind =]
theorem val_cyclotomicBaseUnit (p : ℕ) [Fact p.Prime] :
    ((cyclotomicBaseUnit p : ℤ_[p]ˣ) : ℤ_[p]) = 1 + (p : ℤ_[p]) := by
  rw [cyclotomicBaseUnit_def, IsUnit.unit_spec]

/-- The cyclotomic evaluation point $(1 + p)^k - 1 \in \mathbb{Z}_p$ for $k \in \mathbb{Z}$. -/
noncomputable def cyclotomicEvalPoint (p : ℕ) [Fact p.Prime] (k : ℤ) : ℤ_[p] :=
  ((cyclotomicBaseUnit p ^ k : ℤ_[p]ˣ) : ℤ_[p]) - 1

/-- Definitional formula for `cyclotomicEvalPoint`. -/
theorem cyclotomicEvalPoint_def (p : ℕ) [Fact p.Prime] (k : ℤ) :
    cyclotomicEvalPoint p k = ((cyclotomicBaseUnit p ^ k : ℤ_[p]ˣ) : ℤ_[p]) - 1 := by
  rw [cyclotomicEvalPoint]

/-- `cyclotomicEvalPoint p 0 = 0`. -/
@[simp, grind =]
theorem cyclotomicEvalPoint_zero (p : ℕ) [Fact p.Prime] : cyclotomicEvalPoint p 0 = 0 := by
  simp [cyclotomicEvalPoint_def]

/-- `cyclotomicEvalPoint p 1 = p`. -/
@[simp, grind =]
theorem cyclotomicEvalPoint_one (p : ℕ) [Fact p.Prime] :
    cyclotomicEvalPoint p 1 = (p : ℤ_[p]) := by
  simp [cyclotomicEvalPoint_def]

/-- Every cyclotomic evaluation point $(1 + p)^k - 1$ satisfies $\|(1 + p)^k - 1\|_p < 1$. -/
theorem norm_cyclotomicEvalPoint_lt_one (p : ℕ) [Fact p.Prime] (k : ℤ) :
    ‖(cyclotomicEvalPoint p k : ℚ_[p])‖ < 1 := by
  change ‖cyclotomicEvalPoint p k‖ < 1
  rw [PadicInt.norm_lt_one_iff_dvd, ← PadicInt.toZMod_eq_zero_iff_dvd, cyclotomicEvalPoint_def,
    map_sub, map_one]
  let φ : ℤ_[p]ˣ →* (ZMod p)ˣ := Units.map PadicInt.toZMod.toMonoidHom
  have h1 : φ (cyclotomicBaseUnit p) = 1 := by ext; simp [φ]
  have hk : φ (cyclotomicBaseUnit p ^ k) = 1 := by rw [map_zpow, h1, one_zpow]
  have hval : PadicInt.toZMod ((cyclotomicBaseUnit p ^ k : ℤ_[p]ˣ) : ℤ_[p]) = 1 :=
    congrArg Units.val hk
  rw [hval, sub_self]

end CyclotomicEvalPoints

/-! ### 2. Shifted Iwasawa Module Carrier and Cyclic Pseudo-Null-Freeness -/

section ShiftedIwasawaModule

variable {p : ℕ} [hp : Fact p.Prime]

/-- Shifted $\mathbb{Z}_p\llbracket X \rrbracket$-module carrier attached to $\|\alpha\|_p < 1$:
$f \in \mathbb{Z}_p\llbracket X \rrbracket$ acts via `padicShiftEquiv α hα f`. -/
@[ext]
structure ShiftedIwasawaModule (α : ℤ_[p]) (hα : ‖(α : ℚ_[p])‖ < 1) (M : Type*) where
  /-- Extracts the underlying element of `M`. -/
  ofShift : M

/-- `ShiftedIwasawaModule` inherits `Inhabited`. -/
instance instInhabitedShiftedIwasawaModule (α : ℤ_[p]) (hα : ‖(α : ℚ_[p])‖ < 1) (M : Type*)
    [Inhabited M] : Inhabited (ShiftedIwasawaModule α hα M) := ⟨⟨default⟩⟩

/-- `ShiftedIwasawaModule` inherits `Subsingleton`. -/
instance instSubsingletonShiftedIwasawaModule (α : ℤ_[p]) (hα : ‖(α : ℚ_[p])‖ < 1) (M : Type*)
    [Subsingleton M] : Subsingleton (ShiftedIwasawaModule α hα M) :=
  ⟨fun x y ↦ ShiftedIwasawaModule.ext (Subsingleton.elim x.ofShift y.ofShift)⟩

/-- `ShiftedIwasawaModule` inherits `Nontrivial`. -/
instance instNontrivialShiftedIwasawaModule (α : ℤ_[p]) (hα : ‖(α : ℚ_[p])‖ < 1) (M : Type*)
    [Nontrivial M] : Nontrivial (ShiftedIwasawaModule α hα M) :=
  let ⟨x, y, hxy⟩ := exists_pair_ne M
  ⟨⟨⟨x⟩, ⟨y⟩, fun h ↦ hxy (congrArg ShiftedIwasawaModule.ofShift h)⟩⟩

/-- Additive commutative monoid structure on `ShiftedIwasawaModule`. -/
instance instAddCommMonoidShiftedIwasawaModule (α : ℤ_[p]) (hα : ‖(α : ℚ_[p])‖ < 1) (M : Type*)
    [AddCommMonoid M] : AddCommMonoid (ShiftedIwasawaModule α hα M) where
  zero := ⟨0⟩
  add x y := ⟨x.ofShift + y.ofShift⟩
  nsmul n x := ⟨n • x.ofShift⟩
  add_assoc _ _ _ := ShiftedIwasawaModule.ext (add_assoc _ _ _)
  zero_add _ := ShiftedIwasawaModule.ext (zero_add _)
  add_zero _ := ShiftedIwasawaModule.ext (add_zero _)
  nsmul_zero _ := ShiftedIwasawaModule.ext (zero_nsmul _)
  nsmul_succ _ _ := ShiftedIwasawaModule.ext (succ_nsmul _ _)
  add_comm _ _ := ShiftedIwasawaModule.ext (add_comm _ _)

/-- Additive commutative group structure on `ShiftedIwasawaModule`. -/
instance instAddCommGroupShiftedIwasawaModule (α : ℤ_[p]) (hα : ‖(α : ℚ_[p])‖ < 1) (M : Type*)
    [AddCommGroup M] : AddCommGroup (ShiftedIwasawaModule α hα M) where
  neg x := ⟨-x.ofShift⟩
  sub x y := ⟨x.ofShift - y.ofShift⟩
  zsmul n x := ⟨n • x.ofShift⟩
  sub_eq_add_neg _ _ := ShiftedIwasawaModule.ext (sub_eq_add_neg _ _)
  zsmul_zero' _ := ShiftedIwasawaModule.ext (zero_zsmul _)
  zsmul_succ' n x := ShiftedIwasawaModule.ext (SubNegMonoid.zsmul_succ' n x.ofShift)
  zsmul_neg' n x := ShiftedIwasawaModule.ext (SubNegMonoid.zsmul_neg' n x.ofShift)
  neg_add_cancel _ := ShiftedIwasawaModule.ext (neg_add_cancel _)

/-- Unwrapping `0` in `ShiftedIwasawaModule` gives `0 : M`. -/
@[simp, grind =]
theorem ofShift_zero (α : ℤ_[p]) (hα : ‖(α : ℚ_[p])‖ < 1) (M : Type*) [AddCommMonoid M] :
    (0 : ShiftedIwasawaModule α hα M).ofShift = 0 := (rfl)

/-- Canonical additive equivalence `M ≃+ ShiftedIwasawaModule α hα M`. -/
def toShift (α : ℤ_[p]) (hα : ‖(α : ℚ_[p])‖ < 1) {M : Type*} [AddCommMonoid M] :
    M ≃+ ShiftedIwasawaModule α hα M where
  toFun m := ⟨m⟩; invFun := ShiftedIwasawaModule.ofShift
  left_inv _ := rfl; right_inv _ := rfl; map_add' _ _ := rfl

/-- Definitional expansion of `toShift`. -/
theorem toShift_def (α : ℤ_[p]) (hα : ‖(α : ℚ_[p])‖ < 1) {M : Type*} [AddCommMonoid M] (m : M) :
    toShift α hα m = ⟨m⟩ := (rfl)

/-- Unwrapping `toShift α hα m` recovers `m`. -/
@[simp, grind =]
theorem ofShift_toShift (α : ℤ_[p]) (hα : ‖(α : ℚ_[p])‖ < 1) {M : Type*} [AddCommMonoid M]
    (m : M) : (toShift α hα m).ofShift = m := (rfl)

/-- Wrapping `x.ofShift` recovers `x`. -/
@[simp, grind =]
theorem toShift_ofShift (α : ℤ_[p]) (hα : ‖(α : ℚ_[p])‖ < 1) {M : Type*} [AddCommMonoid M]
    (x : ShiftedIwasawaModule α hα M) : toShift α hα x.ofShift = x := (rfl)

/-- Inverse of `toShift` is `ShiftedIwasawaModule.ofShift`. -/
@[simp, grind =]
theorem toShift_symm_apply (α : ℤ_[p]) (hα : ‖(α : ℚ_[p])‖ < 1) {M : Type*} [AddCommMonoid M]
    (x : ShiftedIwasawaModule α hα M) : (toShift α hα).symm x = x.ofShift := (rfl)

/-- Untwisted base $\mathbb{Z}_p$-module structure on `ShiftedIwasawaModule α hα M`. -/
noncomputable instance instModuleBaseShiftedIwasawaModule (α : ℤ_[p]) (hα : ‖(α : ℚ_[p])‖ < 1)
    (M : Type*) [AddCommMonoid M] [Module ℤ_[p] M] :
    Module ℤ_[p] (ShiftedIwasawaModule α hα M) where
  smul r x := ⟨r • x.ofShift⟩
  one_smul x := ShiftedIwasawaModule.ext (one_smul ℤ_[p] x.ofShift)
  mul_smul r s x := ShiftedIwasawaModule.ext (mul_smul r s x.ofShift)
  smul_zero r := ShiftedIwasawaModule.ext (smul_zero r)
  smul_add r x y := ShiftedIwasawaModule.ext (smul_add r x.ofShift y.ofShift)
  add_smul r s x := ShiftedIwasawaModule.ext (add_smul r s x.ofShift)
  zero_smul x := ShiftedIwasawaModule.ext (zero_smul ℤ_[p] x.ofShift)

/-- The base $\mathbb{Z}_p$-action commutes untwisted with `toShift`. -/
@[simp, grind =]
theorem base_smul_toShift {α : ℤ_[p]} {hα : ‖(α : ℚ_[p])‖ < 1} {M : Type*} [AddCommMonoid M]
    [Module ℤ_[p] M] (r : ℤ_[p]) (m : M) : r • toShift α hα m = toShift α hα (r • m) := (rfl)

section PowerSeriesAction

variable (α : ℤ_[p]) (hα : ‖(α : ℚ_[p])‖ < 1) (M : Type*) [AddCommGroup M] [Module ℤ_[p]⟦X⟧ M]

/-- Twisted $\mathbb{Z}_p\llbracket X \rrbracket$-action on `ShiftedIwasawaModule α hα M`. -/
noncomputable instance instSMulShiftedIwasawaModule :
    SMul ℤ_[p]⟦X⟧ (ShiftedIwasawaModule α hα M) where
  smul f x := ⟨padicShiftEquiv α hα f • x.ofShift⟩

/-- Twisted $\mathbb{Z}_p\llbracket X \rrbracket$-module structure on
`ShiftedIwasawaModule α hα M`. -/
noncomputable instance instModuleShiftedIwasawaModule :
    Module ℤ_[p]⟦X⟧ (ShiftedIwasawaModule α hα M) where
  one_smul x := ShiftedIwasawaModule.ext (by
    change padicShiftEquiv α hα 1 • x.ofShift = _; simp)
  mul_smul f g x := ShiftedIwasawaModule.ext (by
    change padicShiftEquiv α hα (f * g) • x.ofShift =
      padicShiftEquiv α hα f • (padicShiftEquiv α hα g • x.ofShift)
    rw [map_mul, mul_smul])
  smul_zero f := ShiftedIwasawaModule.ext (smul_zero (padicShiftEquiv α hα f))
  smul_add f x y := ShiftedIwasawaModule.ext (smul_add (padicShiftEquiv α hα f) _ _)
  add_smul f g x := ShiftedIwasawaModule.ext (by
    change padicShiftEquiv α hα (f + g) • x.ofShift =
      padicShiftEquiv α hα f • x.ofShift + padicShiftEquiv α hα g • x.ofShift
    rw [map_add, add_smul])
  zero_smul x := ShiftedIwasawaModule.ext (by
    change padicShiftEquiv α hα 0 • x.ofShift = 0; simp)

variable {α hα M} in
/-- Scalar action formula on `ShiftedIwasawaModule α hα M`. -/
@[simp, grind =]
theorem smul_toShift (f : ℤ_[p]⟦X⟧) (m : M) :
    f • toShift α hα m = toShift α hα (padicShiftEquiv α hα f • m) := (rfl)

variable {α hα M} in
/-- Unwrapping `f • x` in `ShiftedIwasawaModule α hα M`. -/
@[simp, grind =]
theorem ofShift_smul (f : ℤ_[p]⟦X⟧) (x : ShiftedIwasawaModule α hα M) :
    (f • x).ofShift = padicShiftEquiv α hα f • x.ofShift := (rfl)

/-- Compatibility of the base $\mathbb{Z}_p$-action and twisted
$\mathbb{Z}_p\llbracket X \rrbracket$-action on `ShiftedIwasawaModule α hα M`. -/
instance instIsScalarTowerShiftedIwasawaModule [Module ℤ_[p] M] [IsScalarTower ℤ_[p] ℤ_[p]⟦X⟧ M] :
    IsScalarTower ℤ_[p] ℤ_[p]⟦X⟧ (ShiftedIwasawaModule α hα M) where
  smul_assoc r f x := ShiftedIwasawaModule.ext (by
    change padicShiftEquiv α hα (r • f) • x.ofShift = r • (padicShiftEquiv α hα f • x.ofShift)
    rw [map_smul, smul_assoc])

/-- Unwrapping defines a `(padicShiftEquiv α hα)`-semilinear equivalence onto `M`. -/
noncomputable def ofShiftSemilinearEquiv :
    ShiftedIwasawaModule α hα M ≃ₛₗ[(padicShiftEquiv α hα : ℤ_[p]⟦X⟧ →+* ℤ_[p]⟦X⟧)] M where
  toFun := ShiftedIwasawaModule.ofShift; invFun m := ⟨m⟩
  left_inv _ := rfl; right_inv _ := rfl; map_add' _ _ := rfl; map_smul' _ _ := rfl

/-- Applying `ofShiftSemilinearEquiv` evaluates to `ShiftedIwasawaModule.ofShift`. -/
@[simp, grind =]
theorem ofShiftSemilinearEquiv_apply (x : ShiftedIwasawaModule α hα M) :
    ofShiftSemilinearEquiv α hα M x = x.ofShift := (rfl)

/-- Applying `(ofShiftSemilinearEquiv).symm` evaluates to `toShift`. -/
@[simp, grind =]
theorem ofShiftSemilinearEquiv_symm_apply (m : M) :
    (ofShiftSemilinearEquiv α hα M).symm m = toShift α hα m := (rfl)

private noncomputable def shiftNegShiftEquiv :
    ShiftedIwasawaModule (-α) (by simpa [PadicInt.coe_neg] using hα)
        (ShiftedIwasawaModule α hα M) ≃ₗ[ℤ_[p]⟦X⟧] M where
  toFun x := x.ofShift.ofShift
  invFun m := toShift (-α) (by simpa [PadicInt.coe_neg] using hα) (toShift α hα m)
  left_inv _ := rfl; right_inv _ := rfl; map_add' _ _ := rfl
  map_smul' f x := by
    simp only [ofShift_smul, RingHom.id_apply, padicShiftEquiv_apply]
    rw [padicShift_comp (by simpa [PadicInt.coe_neg] using hα) hα, neg_add_cancel, padicShift_zero]

private theorem finite_shifted_of_finite [hM : Module.Finite ℤ_[p]⟦X⟧ M] :
    Module.Finite ℤ_[p]⟦X⟧ (ShiftedIwasawaModule α hα M) := by
  classical
  obtain ⟨s, hs⟩ := hM.fg_top
  refine ⟨⟨s.image (toShift α hα), eq_top_iff.mpr fun x _ ↦ ?_⟩⟩
  have hx : x.ofShift ∈ Submodule.span ℤ_[p]⟦X⟧ (s : Set M) := hs ▸ Submodule.mem_top
  rw [Finset.coe_image, ← toShift_ofShift α hα x]
  refine Submodule.span_induction (fun m hm ↦ Submodule.subset_span ⟨m, hm, rfl⟩)
    (by rw [map_zero]; exact Submodule.zero_mem _)
    (fun a b _ _ ha hb ↦ by rw [map_add]; exact Submodule.add_mem _ ha hb)
    (fun f m _ hm ↦ ?_) hx
  have hsmul : (padicShiftEquiv α hα).symm f • toShift α hα m = toShift α hα (f • m) := by
    rw [smul_toShift, AlgEquiv.apply_symm_apply]
  rw [← hsmul]; exact Submodule.smul_mem _ ((padicShiftEquiv α hα).symm f) hm

/-- `ShiftedIwasawaModule α hα M` inherits `Module.Finite ℤ_[p]⟦X⟧`. -/
instance instModuleFiniteShiftedIwasawaModule [Module.Finite ℤ_[p]⟦X⟧ M] :
    Module.Finite ℤ_[p]⟦X⟧ (ShiftedIwasawaModule α hα M) := finite_shifted_of_finite α hα M

/-- `ShiftedIwasawaModule α hα M` is finitely generated over `ℤ_[p]⟦X⟧` iff `M` is. -/
@[simp, grind =]
theorem moduleFinite_shifted_iff :
    Module.Finite ℤ_[p]⟦X⟧ (ShiftedIwasawaModule α hα M) ↔ Module.Finite ℤ_[p]⟦X⟧ M :=
  ⟨fun _ ↦ by
    have _ := finite_shifted_of_finite (-α) (by simpa [PadicInt.coe_neg] using hα)
      (ShiftedIwasawaModule α hα M)
    exact Module.Finite.equiv (shiftNegShiftEquiv α hα M),
   fun _ ↦ finite_shifted_of_finite α hα M⟩

private theorem isTorsion_shifted_of_isTorsion (hM : Module.IsTorsion ℤ_[p]⟦X⟧ M) :
    Module.IsTorsion ℤ_[p]⟦X⟧ (ShiftedIwasawaModule α hα M) := fun x ↦ by
  obtain ⟨⟨a, ha⟩, hax⟩ := @hM x.ofShift
  have hsymm0 : (padicShiftEquiv α hα).symm a ≠ 0 := fun h ↦
    nonZeroDivisors.ne_zero ha ((padicShiftEquiv α hα).symm.injective (h.trans (map_zero _).symm))
  refine ⟨⟨(padicShiftEquiv α hα).symm a, mem_nonZeroDivisors_of_ne_zero hsymm0⟩,
    ShiftedIwasawaModule.ext ?_⟩
  simpa [Submonoid.smul_def, AlgEquiv.apply_symm_apply] using hax

/-- `ShiftedIwasawaModule α hα M` is torsion over `ℤ_[p]⟦X⟧` iff `M` is. -/
theorem isTorsion_shifted_iff :
    Module.IsTorsion ℤ_[p]⟦X⟧ (ShiftedIwasawaModule α hα M) ↔ Module.IsTorsion ℤ_[p]⟦X⟧ M :=
  ⟨fun h ↦ (isTorsion_shifted_of_isTorsion (-α) (by simpa [PadicInt.coe_neg] using hα) _ h)
      |>.of_surjective (shiftNegShiftEquiv α hα M).surjective,
   isTorsion_shifted_of_isTorsion α hα M⟩

private theorem annihilator_shifted :
    Module.annihilator ℤ_[p]⟦X⟧ (ShiftedIwasawaModule α hα M) =
      (Module.annihilator ℤ_[p]⟦X⟧ M).comap (padicShiftEquiv α hα : ℤ_[p]⟦X⟧ →+* ℤ_[p]⟦X⟧) := by
  ext f; simp only [Module.mem_annihilator, Ideal.mem_comap]
  exact ⟨fun h m ↦ by simpa using congrArg ShiftedIwasawaModule.ofShift (h (toShift α hα m)),
    fun h x ↦ ShiftedIwasawaModule.ext (by simpa using h x.ofShift)⟩

private theorem isPseudoNull_shifted_of_isPseudoNull
    (hM : TauCeti.Iwasawa.IsPseudoNull ℤ_[p]⟦X⟧ M) :
    TauCeti.Iwasawa.IsPseudoNull ℤ_[p]⟦X⟧ (ShiftedIwasawaModule α hα M) := by
  have _ : Module.Finite ℤ_[p]⟦X⟧ M := hM.finite
  rw [TauCeti.Iwasawa.isPseudoNull_iff_annihilator] at hM ⊢
  intro 𝔭 h𝔭; rw [annihilator_shifted] at h𝔭
  let σe : ℤ_[p]⟦X⟧ ≃+* ℤ_[p]⟦X⟧ := (padicShiftEquiv α hα).toRingEquiv
  have hle : Module.annihilator ℤ_[p]⟦X⟧ M ≤ 𝔭.asIdeal.comap σe.symm := fun f hf ↦ by
    have hf' : (padicShiftEquiv α hα).symm f ∈
        (Module.annihilator ℤ_[p]⟦X⟧ M).comap (padicShiftEquiv α hα : ℤ_[p]⟦X⟧ →+* ℤ_[p]⟦X⟧) := by
      simpa [Ideal.mem_comap] using hf
    simpa [Ideal.mem_comap, σe] using h𝔭 hf'
  have hht := hM ⟨𝔭.asIdeal.comap σe.symm, Ideal.IsPrime.comap _⟩ hle
  dsimp only at hht; rwa [σe.symm.height_comap] at hht

/-- `ShiftedIwasawaModule α hα M` is pseudo-null over `ℤ_[p]⟦X⟧` iff `M` is. -/
@[simp, grind =]
theorem isPseudoNull_shifted_iff :
    TauCeti.Iwasawa.IsPseudoNull ℤ_[p]⟦X⟧ (ShiftedIwasawaModule α hα M) ↔
      TauCeti.Iwasawa.IsPseudoNull ℤ_[p]⟦X⟧ M :=
  ⟨fun h ↦ (isPseudoNull_shifted_of_isPseudoNull (-α) (by simpa [PadicInt.coe_neg] using hα) _ h)
      |>.of_surjective (shiftNegShiftEquiv α hα M).toLinearMap
        (shiftNegShiftEquiv α hα M).surjective,
   isPseudoNull_shifted_of_isPseudoNull α hα M⟩

private theorem isPseudoNullFree_shifted_of_isPseudoNullFree
    (hM : TauCeti.Iwasawa.IsPseudoNullFree ℤ_[p]⟦X⟧ M) :
    TauCeti.Iwasawa.IsPseudoNullFree ℤ_[p]⟦X⟧ (ShiftedIwasawaModule α hα M) := by
  rw [TauCeti.Iwasawa.isPseudoNullFree_iff] at hM ⊢
  intro P hP
  let Q : Submodule ℤ_[p]⟦X⟧ M :=
    { carrier := ShiftedIwasawaModule.ofShift '' (P : Set (ShiftedIwasawaModule α hα M))
      add_mem' := by rintro _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩; exact ⟨x + y, P.add_mem hx hy, rfl⟩
      zero_mem' := ⟨0, P.zero_mem, rfl⟩
      smul_mem' := by
        rintro f _ ⟨x, hx, rfl⟩
        exact ⟨(padicShiftEquiv α hα).symm f • x, P.smul_mem _ hx, by simp⟩ }
  let e : ShiftedIwasawaModule α hα Q ≃ₗ[ℤ_[p]⟦X⟧] P :=
    { toFun := fun q ↦ ⟨toShift α hα q.ofShift.1, by
        rcases q.ofShift.2 with ⟨x, hx, hxq⟩; simpa [← hxq] using hx⟩
      invFun := fun x ↦ toShift α hα ⟨x.1.ofShift, ⟨x.1, x.2, rfl⟩⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hQ_bot : Q = ⊥ := hM Q ((isPseudoNull_shifted_iff α hα Q).mp
    (hP.of_surjective e.symm.toLinearMap e.symm.surjective))
  rw [Submodule.eq_bot_iff]; intro x hx
  have hmem : x.ofShift ∈ Q := ⟨x, hx, rfl⟩
  rw [hQ_bot, Submodule.mem_bot] at hmem; exact ShiftedIwasawaModule.ext hmem

/-- `ShiftedIwasawaModule α hα M` is pseudo-null-free over `ℤ_[p]⟦X⟧` iff `M` is. -/
@[simp, grind =]
theorem isPseudoNullFree_shifted_iff :
    TauCeti.Iwasawa.IsPseudoNullFree ℤ_[p]⟦X⟧ (ShiftedIwasawaModule α hα M) ↔
      TauCeti.Iwasawa.IsPseudoNullFree ℤ_[p]⟦X⟧ M :=
  ⟨fun h ↦ (shiftNegShiftEquiv α hα M).isPseudoNullFree_iff.mp
    (isPseudoNullFree_shifted_of_isPseudoNullFree (-α)
      (by simpa [PadicInt.coe_neg] using hα) (ShiftedIwasawaModule α hα M) h),
   isPseudoNullFree_shifted_of_isPseudoNullFree α hα M⟩

/-- Characteristic ideal of `ShiftedIwasawaModule α hα M` is the pullback of `charIdeal M`
along `padicShiftEquiv α hα`. -/
theorem charIdeal_shifted :
    TauCeti.Iwasawa.charIdeal ℤ_[p]⟦X⟧ (ShiftedIwasawaModule α hα M) =
      (TauCeti.Iwasawa.charIdeal ℤ_[p]⟦X⟧ M).comap
        (padicShiftEquiv α hα : ℤ_[p]⟦X⟧ →+* ℤ_[p]⟦X⟧) :=
  (ofShiftSemilinearEquiv α hα M).charIdeal_eq_comap

/-- Over $\mathbb{Z}_p$, the $X$-torsion of `ShiftedIwasawaModule (-α) hα' M` identifies
canonically with the $(X - C(\alpha))$-torsion of $M$. -/
noncomputable def torsionByXShiftedEquiv [Module ℤ_[p] M] [IsScalarTower ℤ_[p] ℤ_[p]⟦X⟧ M]
    (hα' : ‖((-α : ℤ_[p]) : ℚ_[p])‖ < 1) :
    Submodule.torsionBy ℤ_[p]⟦X⟧ (ShiftedIwasawaModule (-α) hα' M) (PowerSeries.X : ℤ_[p]⟦X⟧)
      ≃ₗ[ℤ_[p]] Submodule.torsionBy ℤ_[p]⟦X⟧ M (PowerSeries.X - PowerSeries.C α) where
  toFun x := ⟨x.1.ofShift, by
    have hx : (PowerSeries.X : ℤ_[p]⟦X⟧) • x.1 = 0 := x.2
    have hx' := congrArg ShiftedIwasawaModule.ofShift hx
    rw [ofShift_smul, padicShiftEquiv_X, map_neg, ← sub_eq_add_neg, ofShift_zero] at hx'
    exact hx'⟩
  invFun y := ⟨toShift (-α) hα' y.1, by
    change (PowerSeries.X : ℤ_[p]⟦X⟧) • toShift (-α) hα' y.1 = 0
    refine ShiftedIwasawaModule.ext ?_
    rw [ofShift_smul, ofShift_toShift, padicShiftEquiv_X, map_neg, ← sub_eq_add_neg, ofShift_zero]
    exact y.2⟩
  left_inv _ := rfl; right_inv _ := rfl; map_add' _ _ := rfl; map_smul' _ _ := rfl

/-- Over $\mathbb{Z}_p$, the $X$-coinvariants of `ShiftedIwasawaModule (-α) hα' M` identify
canonically with the $(X - C(\alpha))$-coinvariants of $M$. -/
noncomputable def quotSMulTopXShiftedEquiv [Module ℤ_[p] M] [IsScalarTower ℤ_[p] ℤ_[p]⟦X⟧ M]
    (hα' : ‖((-α : ℤ_[p]) : ℚ_[p])‖ < 1) :
    QuotSMulTop (PowerSeries.X : ℤ_[p]⟦X⟧) (ShiftedIwasawaModule (-α) hα' M)
      ≃ₗ[ℤ_[p]] QuotSMulTop (PowerSeries.X - PowerSeries.C α) M where
  toFun := fun q ↦ Quotient.liftOn' q (fun x ↦ Submodule.Quotient.mk x.ofShift) fun x y hxy ↦ by
    refine (Submodule.Quotient.eq _).mpr ?_
    obtain ⟨z, _, hz⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp
      ((Submodule.quotientRel_def _).mp hxy)
    refine (Submodule.mem_smul_pointwise_iff_exists _ _ _).mpr ⟨z.ofShift, Submodule.mem_top, ?_⟩
    have hz' := congrArg ShiftedIwasawaModule.ofShift hz
    rw [ofShift_smul, padicShiftEquiv_X, map_neg, ← sub_eq_add_neg] at hz'
    exact hz'
  invFun := fun q ↦ Quotient.liftOn' q (fun m ↦ Submodule.Quotient.mk (toShift (-α) hα' m))
    fun m₁ m₂ hm ↦ by
      refine (Submodule.Quotient.eq _).mpr ?_
      obtain ⟨w, _, hw⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp
        ((Submodule.quotientRel_def _).mp hm)
      refine (Submodule.mem_smul_pointwise_iff_exists _ _ _).mpr
        ⟨toShift (-α) hα' w, Submodule.mem_top, ShiftedIwasawaModule.ext ?_⟩
      rw [ofShift_smul, ofShift_toShift, padicShiftEquiv_X, map_neg, ← sub_eq_add_neg]
      exact hw
  left_inv q := Quotient.inductionOn' q fun _ ↦ rfl
  right_inv q := Quotient.inductionOn' q fun _ ↦ rfl
  map_add' q₁ q₂ := Quotient.inductionOn₂' q₁ q₂ fun _ _ ↦ rfl
  map_smul' r q := Quotient.inductionOn' q fun _ ↦ rfl

/-- Underlying-element formula for `torsionByXShiftedEquiv`. -/
@[simp, grind =]
theorem torsionByXShiftedEquiv_apply_coe [Module ℤ_[p] M] [IsScalarTower ℤ_[p] ℤ_[p]⟦X⟧ M]
    (hα' : ‖((-α : ℤ_[p]) : ℚ_[p])‖ < 1)
    (x : Submodule.torsionBy ℤ_[p]⟦X⟧ (ShiftedIwasawaModule (-α) hα' M)
      (PowerSeries.X : ℤ_[p]⟦X⟧)) :
    (torsionByXShiftedEquiv α M hα' x : M) = x.1.ofShift := by
  rw [torsionByXShiftedEquiv]
  rfl

/-- Inverse underlying-element formula for `torsionByXShiftedEquiv`. -/
@[simp, grind =]
theorem torsionByXShiftedEquiv_symm_apply_coe [Module ℤ_[p] M] [IsScalarTower ℤ_[p] ℤ_[p]⟦X⟧ M]
    (hα' : ‖((-α : ℤ_[p]) : ℚ_[p])‖ < 1)
    (y : Submodule.torsionBy ℤ_[p]⟦X⟧ M (PowerSeries.X - PowerSeries.C α)) :
    ((torsionByXShiftedEquiv α M hα').symm y : ShiftedIwasawaModule (-α) hα' M) =
      toShift (-α) hα' y.1 := by
  rw [torsionByXShiftedEquiv]
  rfl

/-- Action of `quotSMulTopXShiftedEquiv` on coset representatives. -/
@[simp, grind =]
theorem quotSMulTopXShiftedEquiv_apply_mk [Module ℤ_[p] M] [IsScalarTower ℤ_[p] ℤ_[p]⟦X⟧ M]
    (hα' : ‖((-α : ℤ_[p]) : ℚ_[p])‖ < 1) (x : ShiftedIwasawaModule (-α) hα' M) :
    quotSMulTopXShiftedEquiv α M hα' (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk x.ofShift := by
  rw [quotSMulTopXShiftedEquiv]
  rfl

/-- Inverse action of `quotSMulTopXShiftedEquiv` on coset representatives. -/
@[simp, grind =]
theorem quotSMulTopXShiftedEquiv_symm_apply_mk [Module ℤ_[p] M] [IsScalarTower ℤ_[p] ℤ_[p]⟦X⟧ M]
    (hα' : ‖((-α : ℤ_[p]) : ℚ_[p])‖ < 1) (m : M) :
    (quotSMulTopXShiftedEquiv α M hα').symm (Submodule.Quotient.mk m) =
      Submodule.Quotient.mk (toShift (-α) hα' m) := by
  rw [quotSMulTopXShiftedEquiv]
  rfl

end PowerSeriesAction

/-- Every nonzero cyclic quotient $\mathbb{Z}_p\llbracket X \rrbracket / (g)$ is
pseudo-null-free over $\mathbb{Z}_p\llbracket X \rrbracket$. -/
theorem isPseudoNullFree_quotient_span_singleton {g : ℤ_[p]⟦X⟧} (hg : g ≠ 0) :
    TauCeti.Iwasawa.IsPseudoNullFree ℤ_[p]⟦X⟧ (ℤ_[p]⟦X⟧ ⧸ Ideal.span {g}) := by
  let Φ : (Fin 1 → ℤ_[p]⟦X⟧) →ₗ[ℤ_[p]⟦X⟧] (Fin 1 → ℤ_[p]⟦X⟧) := g • LinearMap.id
  let π : (Fin 1 → ℤ_[p]⟦X⟧) →ₗ[ℤ_[p]⟦X⟧] (ℤ_[p]⟦X⟧ ⧸ Ideal.span {g}) :=
    (Ideal.Quotient.mkₐ ℤ_[p]⟦X⟧ (Ideal.span {g})).toLinearMap.comp (LinearMap.proj 0)
  have hΦ : Function.Injective Φ :=
    fun _ _ huv ↦ funext fun i ↦ mul_left_cancel₀ hg (congrFun huv i)
  have hπ : Function.Surjective π := fun q ↦
    let ⟨r, hr⟩ := Ideal.Quotient.mk_surjective q; ⟨fun _ ↦ r, hr⟩
  have hΦπ : Function.Exact Φ π := fun v ↦ by
    change Ideal.Quotient.mk (Ideal.span {g}) (v 0) = 0 ↔ ∃ u, g • u = v
    rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
    exact ⟨fun ⟨q, hq⟩ ↦ ⟨fun _ ↦ q, funext fun i ↦ by rw [Fin.eq_zero i]; exact hq.symm⟩,
      fun ⟨u, hu⟩ ↦ ⟨u 0, (congrFun hu 0).symm⟩⟩
  exact TauCeti.Iwasawa.isPseudoNullFree_of_short_free_resolution
    TauCeti.PowerSeries.ringKrullDim_of_isDiscreteValuationRing.le hΦ hΦπ hπ

end ShiftedIwasawaModule

/-! ### 3. Four-Term Global-to-Local Main Conjecture Equivalence and Isotypic Exactness -/

section MainConjectureFourTerm

section ExactFourUFD

variable {A E_C U_C X_inf Y_inf : Type*} [CommRing A] [IsDomain A] [IsNoetherianRing A]
  [UniqueFactorizationMonoid A] [AddCommGroup E_C] [Module A E_C]
  [AddCommGroup U_C] [Module A U_C] [Module.Finite A U_C]
  [AddCommGroup X_inf] [Module A X_inf] [Module.Finite A X_inf]
  [AddCommGroup Y_inf] [Module A Y_inf]
  {f : E_C →ₗ[A] U_C} {gMap : U_C →ₗ[A] X_inf} {h : X_inf →ₗ[A] Y_inf}

private lemma principal_le_iff_of_mul_eq {R : Type*} [CommRing R] [IsDomain R]
    {I₁ I₂ I₃ I₄ : Ideal R} [I₁.IsPrincipal] [I₂.IsPrincipal] [I₃.IsPrincipal] [I₄.IsPrincipal]
    (hI₁ : I₁ ≠ ⊥) (hI₂ : I₂ ≠ ⊥) (hmul : I₁ * I₃ = I₂ * I₄) : I₃ ≤ I₂ ↔ I₄ ≤ I₁ := by
  have hs (J : Ideal R) [J.IsPrincipal] : ∃ a, Ideal.span {a} = J :=
    ⟨_, Submodule.IsPrincipal.span_singleton_generator J⟩
  obtain ⟨a₁, rfl⟩ := hs I₁; obtain ⟨a₂, rfl⟩ := hs I₂
  obtain ⟨a₃, rfl⟩ := hs I₃; obtain ⟨a₄, rfl⟩ := hs I₄
  have ha₁ : a₁ ≠ 0 := fun h0 ↦ hI₁ (by rw [h0, Ideal.span_singleton_eq_bot])
  have ha₂ : a₂ ≠ 0 := fun h0 ↦ hI₂ (by rw [h0, Ideal.span_singleton_eq_bot])
  rw [Ideal.span_singleton_mul_span_singleton, Ideal.span_singleton_mul_span_singleton,
    Ideal.span_singleton_eq_span_singleton] at hmul
  obtain ⟨u, hu⟩ := hmul
  rw [Ideal.span_singleton_le_span_singleton, Ideal.span_singleton_le_span_singleton]
  refine ⟨fun ⟨q, hq⟩ ↦ ⟨q * (u : R), mul_left_cancel₀ ha₂ ?_⟩, fun ⟨q, hq⟩ ↦ ?_⟩
  · calc a₂ * a₄ = a₁ * a₃ * (u : R) := hu.symm
      _ = a₂ * (a₁ * (q * (u : R))) := by rw [hq]; ring
  · have hc : a₃ * (u : R) = a₂ * q := mul_left_cancel₀ ha₁ (by linear_combination hu + hq * a₂)
    refine ⟨q * ((u⁻¹ : Rˣ) : R), ?_⟩
    calc a₃ = a₃ * (u : R) * ((u⁻¹ : Rˣ) : R) := by rw [mul_assoc, Units.mul_inv, mul_one]
      _ = a₂ * (q * ((u⁻¹ : Rˣ) : R)) := by rw [hc]; ring

/-- **Main Conjecture divisibility equivalence (`≤`) from a four-term exact sequence.** -/
theorem mainConjecture_charIdeal_le_equiv_of_exact₄ (hU : Module.IsTorsion A U_C)
    (hX : Module.IsTorsion A X_inf) (hf : Function.Injective f) (hfg : Function.Exact f gMap)
    (hgh : Function.Exact gMap h) (hh : Function.Surjective h) {g : A} (hg : g ≠ 0)
    (hcharU : TauCeti.Iwasawa.charIdeal A U_C = Ideal.span {g}) :
    TauCeti.Iwasawa.charIdeal A X_inf ≤ Ideal.span {g} ↔
      TauCeti.Iwasawa.charIdeal A Y_inf ≤ TauCeti.Iwasawa.charIdeal A E_C := by
  have hmul := Iwasawa.charIdeal_mul_eq_mul_of_exact₄ hU hX hf hfg hgh hh
  rw [hcharU] at hmul
  exact principal_le_iff_of_mul_eq TauCeti.Iwasawa.charIdeal_ne_bot
    (by rwa [ne_eq, Ideal.span_singleton_eq_bot]) hmul

/-- **Main Conjecture divisibility equivalence (`≥`) from a four-term exact sequence.** -/
theorem mainConjecture_charIdeal_ge_equiv_of_exact₄ (hU : Module.IsTorsion A U_C)
    (hX : Module.IsTorsion A X_inf) (hf : Function.Injective f) (hfg : Function.Exact f gMap)
    (hgh : Function.Exact gMap h) (hh : Function.Surjective h) {g : A}
    (hcharU : TauCeti.Iwasawa.charIdeal A U_C = Ideal.span {g}) :
    Ideal.span {g} ≤ TauCeti.Iwasawa.charIdeal A X_inf ↔
      TauCeti.Iwasawa.charIdeal A E_C ≤ TauCeti.Iwasawa.charIdeal A Y_inf := by
  have hmul := Iwasawa.charIdeal_mul_eq_mul_of_exact₄ hU hX hf hfg hgh hh
  rw [hcharU] at hmul
  exact (principal_le_iff_of_mul_eq TauCeti.Iwasawa.charIdeal_ne_bot
    TauCeti.Iwasawa.charIdeal_ne_bot ((mul_comm _ _).trans hmul |>.trans (mul_comm _ _))).symm

/-- **Main Conjecture characteristic-ideal equivalence from a four-term exact sequence.** -/
theorem mainConjecture_charIdeal_equiv_of_exact₄ (hU : Module.IsTorsion A U_C)
    (hX : Module.IsTorsion A X_inf) (hf : Function.Injective f) (hfg : Function.Exact f gMap)
    (hgh : Function.Exact gMap h) (hh : Function.Surjective h) {g : A} (hg : g ≠ 0)
    (hcharU : TauCeti.Iwasawa.charIdeal A U_C = Ideal.span {g}) :
    TauCeti.Iwasawa.charIdeal A X_inf = Ideal.span {g} ↔
      TauCeti.Iwasawa.charIdeal A E_C = TauCeti.Iwasawa.charIdeal A Y_inf := by
  rw [le_antisymm_iff, le_antisymm_iff,
    mainConjecture_charIdeal_le_equiv_of_exact₄ hU hX hf hfg hgh hh hg hcharU,
    mainConjecture_charIdeal_ge_equiv_of_exact₄ hU hX hf hfg hgh hh hcharU, and_comm]

end ExactFourUFD

section GlobalLocalCircularUnits

variable {A E_inf U_inf X_inf Y_inf : Type*} [CommRing A] [IsDomain A] [IsNoetherianRing A]
  [UniqueFactorizationMonoid A] [AddCommGroup E_inf] [Module A E_inf]
  [AddCommGroup U_inf] [Module A U_inf]
  [AddCommGroup X_inf] [Module A X_inf] [Module.Finite A X_inf]
  [AddCommGroup Y_inf] [Module A Y_inf]

/-- **Circular-unit vs. $p$-adic $L$-series Main Conjecture equivalence** from a four-term
global-to-local exact sequence with an injective Coleman map. -/
theorem circularUnit_mainConjecture_equiv [Module.Finite A E_inf]
    {loc : E_inf →ₗ[A] U_inf} {δ : U_inf →ₗ[A] X_inf} {π : X_inf →ₗ[A] Y_inf}
    (hloc_inj : Function.Injective loc) (h_loc_δ : Function.Exact loc δ)
    (h_δ_π : Function.Exact δ π) (hπ : Function.Surjective π) {c : E_inf}
    {col : U_inf →ₗ[A] A} (hcol_inj : Function.Injective col)
    (hcol_coker : TauCeti.Iwasawa.IsPseudoNull A (A ⧸ LinearMap.range col))
    (hL : col (loc c) ≠ 0) :
    (TauCeti.Iwasawa.torsionFreeRank A E_inf = 1 ∧ Module.IsTorsion A Y_inf ∧
        TauCeti.Iwasawa.charIdeal A Y_inf = TauCeti.Iwasawa.charIdeal A (E_inf ⧸ (A ∙ c))) ↔
      (Module.IsTorsion A X_inf ∧
        TauCeti.Iwasawa.charIdeal A X_inf = Ideal.span {col (loc c)}) := by
  let i0 : PUnit.{1} →ₗ[A] E_inf := 0
  have hi0 : Function.Injective i0 := fun x y _ ↦ Subsingleton.elim x y
  have h_i0_loc : Function.Exact i0 loc := fun x ↦ by
    simp only [i0]
    exact ⟨fun hx ↦ ⟨PUnit.unit, (hloc_inj (hx.trans (map_zero loc).symm)).symm⟩,
      fun ⟨_, hx⟩ ↦ hx ▸ map_zero loc⟩
  have htors_unit : Module.IsTorsion A PUnit.{1} := fun _ ↦
    ⟨⟨1, Submonoid.one_mem _⟩, Subsingleton.elim _ _⟩
  have hpt := Iwasawa.poitouTate_mainConjecture_equiv_eq (S_str := PUnit.{1}) hi0 h_i0_loc
    h_loc_δ h_δ_π hπ (fun _ ↦ inferInstance) hcol_inj hcol_coker hL
  exact ⟨fun h ↦ (hpt.mp h).2, fun h ↦ hpt.mpr ⟨htors_unit, h⟩⟩

end GlobalLocalCircularUnits

section InvariantsOverCompleteDVR

variable {O E_C U_C X_inf Y_inf : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  [IsAdicComplete (IsLocalRing.maximalIdeal O) O]
  [AddCommGroup E_C] [Module O⟦X⟧ E_C]
  [AddCommGroup U_C] [Module O⟦X⟧ U_C] [Module.Finite O⟦X⟧ U_C]
  [AddCommGroup X_inf] [Module O⟦X⟧ X_inf] [Module.Finite O⟦X⟧ X_inf]
  [AddCommGroup Y_inf] [Module O⟦X⟧ Y_inf]
  {f : E_C →ₗ[O⟦X⟧] U_C} {gMap : U_C →ₗ[O⟦X⟧] X_inf} {h : X_inf →ₗ[O⟦X⟧] Y_inf}

omit [IsAdicComplete (IsLocalRing.maximalIdeal O) O] in
/-- **Alternating additivity of Iwasawa $\mu$-invariants** in a four-term exact sequence. -/
theorem muInvariant_add_eq_add_of_exact₄ (hU : Module.IsTorsion O⟦X⟧ U_C)
    (hX : Module.IsTorsion O⟦X⟧ X_inf) (hf : Function.Injective f) (hfg : Function.Exact f gMap)
    (hgh : Function.Exact gMap h) (hh : Function.Surjective h) :
    TauCeti.Iwasawa.muInvariant O E_C + TauCeti.Iwasawa.muInvariant O X_inf =
      TauCeti.Iwasawa.muInvariant O U_C + TauCeti.Iwasawa.muInvariant O Y_inf := by
  have hex₁ : Function.Exact f gMap.rangeRestrict := fun x ↦ Subtype.ext_iff.trans (hfg x)
  have hex₂ : Function.Exact (LinearMap.range gMap).subtype h :=
    LinearMap.exact_iff.mpr (hgh.linearMap_ker_eq.trans (Submodule.range_subtype _).symm)
  rw [TauCeti.Iwasawa.muInvariant_eq_add_of_exact hU hex₁ hf gMap.surjective_rangeRestrict,
    TauCeti.Iwasawa.muInvariant_eq_add_of_exact hX hex₂
      (LinearMap.range gMap).injective_subtype hh]; omega

omit [IsAdicComplete (IsLocalRing.maximalIdeal O) O] in
/-- **Alternating additivity of Iwasawa $\lambda$-invariants** in a four-term exact sequence. -/
theorem lambdaInvariant_add_eq_add_of_exact₄ (hU : Module.IsTorsion O⟦X⟧ U_C)
    (hX : Module.IsTorsion O⟦X⟧ X_inf) (hf : Function.Injective f) (hfg : Function.Exact f gMap)
    (hgh : Function.Exact gMap h) (hh : Function.Surjective h) :
    TauCeti.Iwasawa.lambdaInvariant O E_C + TauCeti.Iwasawa.lambdaInvariant O X_inf =
      TauCeti.Iwasawa.lambdaInvariant O U_C + TauCeti.Iwasawa.lambdaInvariant O Y_inf := by
  have hex₁ : Function.Exact f gMap.rangeRestrict := fun x ↦ Subtype.ext_iff.trans (hfg x)
  have hex₂ : Function.Exact (LinearMap.range gMap).subtype h :=
    LinearMap.exact_iff.mpr (hgh.linearMap_ker_eq.trans (Submodule.range_subtype _).symm)
  rw [TauCeti.Iwasawa.lambdaInvariant_eq_add_of_exact hU hex₁ hf gMap.surjective_rangeRestrict,
    TauCeti.Iwasawa.lambdaInvariant_eq_add_of_exact hX hex₂
      (LinearMap.range gMap).injective_subtype hh]; omega

/-- Transfer of $\mu$-invariants under $\mathrm{char}_{O\llbracket X \rrbracket}(M) = (g)$. -/
theorem muInvariant_eq_of_mainConjecture {M : Type*} [AddCommGroup M] [Module O⟦X⟧ M]
    (hM : Module.IsTorsion O⟦X⟧ M) {g : O⟦X⟧}
    (hchar : TauCeti.Iwasawa.charIdeal O⟦X⟧ M = Ideal.span {g}) :
    TauCeti.Iwasawa.muInvariant O M = TauCeti.Iwasawa.seriesMu O g := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible O
  have hspan : Ideal.span {C (ϖ ^ TauCeti.Iwasawa.muInvariant O M) *
      (TauCeti.Iwasawa.charPoly O M : O⟦X⟧)} = Ideal.span {g} := by
    rw [← TauCeti.Iwasawa.charIdeal_eq_span_C_pow_mul_charPoly hϖ hM, hchar]
  have hC_ne : (C ϖ : O⟦X⟧) ≠ 0 := fun h ↦
    hϖ.ne_zero (by simpa using congrArg PowerSeries.constantCoeff h)
  have hcp_ne : (TauCeti.Iwasawa.charPoly O M : O⟦X⟧) ≠ 0 := by
    simpa using TauCeti.Iwasawa.monic_charPoly (O := O) (M := M) |>.ne_zero
  rw [← TauCeti.Iwasawa.seriesMu_eq_of_span_eq hspan, map_pow,
    TauCeti.Iwasawa.seriesMu_mul (pow_ne_zero _ hC_ne) hcp_ne,
    TauCeti.Iwasawa.seriesMu_C_pow hϖ]
  have hcharPoly_mu : TauCeti.Iwasawa.seriesMu O (TauCeti.Iwasawa.charPoly O M : O⟦X⟧) = 0 := by
    rw [TauCeti.Iwasawa.seriesMu_def]
    exact TauCeti.Iwasawa.muInvariant_quotient_eq_zero fun hle ↦
      TauCeti.Iwasawa.coe_notMem_verticalPrime_of_monic
        (TauCeti.Iwasawa.monic_charPoly (O := O) (M := M)) (hle (Ideal.subset_span rfl))
  omega

/-- Transfer of $\lambda$-invariants under $\mathrm{char}_{O\llbracket X \rrbracket}(M) = (g)$. -/
theorem lambdaInvariant_eq_of_mainConjecture {M : Type*} [AddCommGroup M] [Module O⟦X⟧ M]
    (hM : Module.IsTorsion O⟦X⟧ M) {g : O⟦X⟧}
    (hchar : TauCeti.Iwasawa.charIdeal O⟦X⟧ M = Ideal.span {g}) :
    TauCeti.Iwasawa.lambdaInvariant O M = TauCeti.Iwasawa.seriesLambda O g := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible O
  have hspan : Ideal.span {C (ϖ ^ TauCeti.Iwasawa.muInvariant O M) *
      (TauCeti.Iwasawa.charPoly O M : O⟦X⟧)} = Ideal.span {g} := by
    rw [← TauCeti.Iwasawa.charIdeal_eq_span_C_pow_mul_charPoly hϖ hM, hchar]
  have hcp := TauCeti.Iwasawa.charPoly_quotient_span_singleton_eq_of_weierstrass
    (m := TauCeti.Iwasawa.muInvariant O M) (u := 1) hϖ
    (TauCeti.Iwasawa.isDistinguishedAt_charPoly (O := O) (M := M))
  rw [Units.val_one, mul_one] at hcp
  rw [← TauCeti.Iwasawa.seriesLambda_eq_of_span_eq hspan, TauCeti.Iwasawa.seriesLambda_def]
  simp only [TauCeti.Iwasawa.lambdaInvariant_def, hcp]

/-- Ferrero–Washington $\mu = 0$ transfer: if $\mathrm{char}_{O\llbracket X \rrbracket}(M) = (g)$
and $\mu(g) = 0$, then $\mu_O(M) = 0$. -/
theorem muInvariant_eq_zero_of_mainConjecture {M : Type*} [AddCommGroup M] [Module O⟦X⟧ M]
    (hM : Module.IsTorsion O⟦X⟧ M) {g : O⟦X⟧}
    (hchar : TauCeti.Iwasawa.charIdeal O⟦X⟧ M = Ideal.span {g})
    (hμ : TauCeti.Iwasawa.seriesMu O g = 0) : TauCeti.Iwasawa.muInvariant O M = 0 :=
  (muInvariant_eq_of_mainConjecture hM hchar).trans hμ

end InvariantsOverCompleteDVR

section IsotypicExactness

variable {R Δ M₁ M₂ M₃ : Type*} [CommRing R] [Group Δ] [Fintype Δ]
  [AddCommGroup M₁] [Module R M₁] [DistribMulAction Δ M₁] [SMulCommClass Δ R M₁]
  [AddCommGroup M₂] [Module R M₂] [DistribMulAction Δ M₂] [SMulCommClass Δ R M₂]
  [AddCommGroup M₃] [Module R M₃] [DistribMulAction Δ M₃] [SMulCommClass Δ R M₃]

/-- A $\Delta$-equivariant $R$-linear map commutes with `Iwasawa.isotypicProjector`. -/
theorem map_isotypicProjector (hcard : IsUnit (Nat.card Δ : R)) (χ : Δ →* Rˣ)
    (f : M₁ →ₗ[R] M₂) (hf : ∀ g : Δ, ∀ x : M₁, f (g • x) = g • f x) (x : M₁) :
    f (Iwasawa.isotypicProjector hcard χ x) = Iwasawa.isotypicProjector hcard χ (f x) := by
  simp only [Iwasawa.isotypicProjector_apply, map_smul, map_sum, hf]

/-- Restriction of a $\Delta$-equivariant $R$-linear map $f : M_1 \to M_2$ to the $\chi$-isotypic
ranges. -/
noncomputable def isotypicRestrict (hcard : IsUnit (Nat.card Δ : R)) (χ : Δ →* Rˣ)
    (f : M₁ →ₗ[R] M₂) (hf : ∀ g : Δ, ∀ x : M₁, f (g • x) = g • f x) :
    LinearMap.range (Iwasawa.isotypicProjector (M := M₁) hcard χ) →ₗ[R]
      LinearMap.range (Iwasawa.isotypicProjector (M := M₂) hcard χ) where
  toFun x := ⟨f x.1, let ⟨y, hy⟩ := x.2
    ⟨f y, by rw [← map_isotypicProjector hcard χ f hf y, hy]⟩⟩
  map_add' _ _ := Subtype.ext (map_add f _ _)
  map_smul' _ _ := Subtype.ext (map_smul f _ _)

/-- Underlying action of `isotypicRestrict` agrees with `f`. -/
@[simp, grind =]
theorem coe_isotypicRestrict (hcard : IsUnit (Nat.card Δ : R)) (χ : Δ →* Rˣ)
    (f : M₁ →ₗ[R] M₂) (hf : ∀ g : Δ, ∀ x : M₁, f (g • x) = g • f x)
    (x : LinearMap.range (Iwasawa.isotypicProjector (M := M₁) hcard χ)) :
    (isotypicRestrict hcard χ f hf x : M₂) = f x.1 := (rfl)

/-- Injectivity of a $\Delta$-equivariant map is preserved on $\chi$-isotypic ranges. -/
theorem isotypicRestrict_injective (hcard : IsUnit (Nat.card Δ : R)) (χ : Δ →* Rˣ)
    {f : M₁ →ₗ[R] M₂} (hf : ∀ g : Δ, ∀ x : M₁, f (g • x) = g • f x)
    (hinj : Function.Injective f) : Function.Injective (isotypicRestrict hcard χ f hf) :=
  fun _ _ hxy ↦ Subtype.ext (hinj (congrArg Subtype.val hxy))

/-- Surjectivity of a $\Delta$-equivariant map is preserved on $\chi$-isotypic ranges. -/
theorem isotypicRestrict_surjective (hcard : IsUnit (Nat.card Δ : R)) (χ : Δ →* Rˣ)
    {f : M₁ →ₗ[R] M₂} (hf : ∀ g : Δ, ∀ x : M₁, f (g • x) = g • f x)
    (hsurj : Function.Surjective f) : Function.Surjective (isotypicRestrict hcard χ f hf) := by
  rintro ⟨_, ⟨z, rfl⟩⟩; obtain ⟨x, hx⟩ := hsurj z
  refine ⟨⟨Iwasawa.isotypicProjector hcard χ x, ⟨x, rfl⟩⟩, Subtype.ext ?_⟩
  rw [coe_isotypicRestrict, map_isotypicProjector hcard χ f hf x, hx]

/-- **Exactness on $\chi$-isotypic ranges**: an exact pair of $\Delta$-equivariant $R$-linear maps
restricts to an exact pair on $\chi$-isotypic ranges. -/
theorem exact_isotypicRange_of_exact (hcard : IsUnit (Nat.card Δ : R)) (χ : Δ →* Rˣ)
    {f : M₁ →ₗ[R] M₂} {gMap : M₂ →ₗ[R] M₃}
    (hf : ∀ g : Δ, ∀ x : M₁, f (g • x) = g • f x)
    (hg : ∀ g : Δ, ∀ y : M₂, gMap (g • y) = g • gMap y) (hex : Function.Exact f gMap) :
    Function.Exact (isotypicRestrict hcard χ f hf) (isotypicRestrict hcard χ gMap hg) := by
  rintro ⟨_, ⟨z, rfl⟩⟩; constructor
  · intro hy
    obtain ⟨x, hx⟩ := (hex _).mp (congrArg Subtype.val hy)
    refine ⟨⟨Iwasawa.isotypicProjector hcard χ x, ⟨x, rfl⟩⟩, Subtype.ext ?_⟩
    rw [coe_isotypicRestrict, map_isotypicProjector hcard χ f hf x, hx,
      Iwasawa.isotypicProjector_idem]
  · rintro ⟨x, hx⟩
    exact Subtype.ext (by
      rw [coe_isotypicRestrict, ← congrArg Subtype.val hx]; exact hex.apply_apply_eq_zero x.1)

end IsotypicExactness

end MainConjectureFourTerm

/-! ### 4. Kubota–Leopoldt Interpolation Interface and Norm–Valuation Bridge -/

section KubotaLeopoldtDef

/-- Interpolation predicate asserting that $f \in \mathbb{Z}_p\llbracket X \rrbracket$ interpolates
`PadicComplex.padicZetaBranch p i` at all $1 - n$ ($n \ge 1$) via $(1 + p)^{1 - n} - 1$. -/
def InterpolatesKubotaLeopoldt (p : ℕ) [Fact p.Prime] (i : ℕ) (f : ℤ_[p]⟦X⟧) : Prop :=
  ∀ n : ℕ, 1 ≤ n →
    ((Iwasawa.evalPadicPowerSeries f (cyclotomicEvalPoint p (1 - (n : ℤ))) : ℚ_[p]) : ℂ_[p]) =
      PadicComplex.padicZetaBranch p i (1 - (n : ℂ_[p]))

/-- Definitional characterization of `InterpolatesKubotaLeopoldt`. -/
theorem interpolatesKubotaLeopoldt_iff (p : ℕ) [Fact p.Prime] (i : ℕ) (f : ℤ_[p]⟦X⟧) :
    InterpolatesKubotaLeopoldt p i f ↔
      ∀ n : ℕ, 1 ≤ n →
        ((Iwasawa.evalPadicPowerSeries f
            (cyclotomicEvalPoint p (1 - (n : ℤ))) : ℚ_[p]) : ℂ_[p]) =
          PadicComplex.padicZetaBranch p i (1 - (n : ℂ_[p])) := Iff.rfl

end KubotaLeopoldtDef

section KubotaLeopoldtInterpolation

variable {p : ℕ} [hp : Fact p.Prime]

/-- For an odd prime $p$, $k \in \mathbb{Z}$, and $n \ge 1$ with $(p - 1) \mid (k - n)$,
$L_p(1 - n, \omega^k) = -(1 - p^{n - 1}) B_n / n$. -/
theorem padicLFunction_teichmullerPow_one_sub_eq_bernoulli (hodd : p ≠ 2) (k : ℤ)
    {n : ℕ} (hn : 1 ≤ n) (hdvd : ((p - 1 : ℕ) : ℤ) ∣ k - (n : ℤ)) :
    PadicComplex.padicLFunction p (PadicComplex.teichmullerPow p k) (1 - (n : ℂ_[p])) =
      -(1 - (p : ℂ_[p]) ^ (n - 1)) * (bernoulli n : ℂ_[p]) / (n : ℂ_[p]) := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 1 := ⟨n - 1, (Nat.sub_add_cancel hn).symm⟩
  have hq : PadicComplex.teichmullerConductor p = p :=
    PadicComplex.teichmullerConductor_of_ne_two hodd
  have hp0 : p ≠ 0 := hp.out.ne_zero
  rw [PadicComplex.padicLFunction_one_sub_natCast_succ (p := p)
    (PadicComplex.teichmullerPow p k) (F := p) (by rw [hq]) (by rw [hq]) hp0 m]
  have hsum_char :
      ∑ a ∈ (Finset.Icc 1 p).filter (fun a ↦ ¬ p ∣ a),
        PadicComplex.teichmullerPow p k (a : ZMod (PadicComplex.teichmullerConductor p)) *
          (PadicComplex.teichmullerDirichletChar p
            (a : ZMod (PadicComplex.teichmullerConductor p)))⁻¹ ^ (m + 1) *
          (((Polynomial.bernoulli (m + 1)).eval ((a : ℚ) / (p : ℚ)) : ℚ) : ℂ_[p]) =
      ∑ a ∈ (Finset.Icc 1 p).filter (fun a ↦ ¬ p ∣ a),
        (((Polynomial.bernoulli (m + 1)).eval ((a : ℚ) / (p : ℚ)) : ℚ) : ℂ_[p]) := by
    refine Finset.sum_congr rfl fun a ha ↦ ?_
    have hpa : ¬ p ∣ a := (Finset.mem_filter.mp ha).2
    have hpa_int : ¬ (p : ℤ) ∣ (a : ℤ) := fun h ↦ hpa (Int.natCast_dvd_natCast.mp h)
    have hω_ne := PadicComplex.teichmullerDirichletChar_ne_zero (p := p) hpa_int
    have hpow := PadicComplex.teichmullerPow_apply_intCast (p := p) k hpa_int
    rw [Int.cast_natCast] at hpow hω_ne
    have hω_ord : (PadicComplex.teichmullerDirichletChar p
        (a : ZMod (PadicComplex.teichmullerConductor p))) ^ (p - 1) = 1 := by
      have hu : IsUnit (a : ZMod (PadicComplex.teichmullerConductor p)) := by
        rw [hq]; exact (ZMod.isUnit_iff_coprime a p).mpr
          (((Nat.Prime.coprime_iff_not_dvd hp.out).mpr hpa).symm)
      obtain ⟨u, hu_eq⟩ := hu
      rw [← hu_eq, ← map_pow, ← Units.val_pow_eq_pow_val]
      have hcard : Fintype.card (ZMod (PadicComplex.teichmullerConductor p))ˣ = p - 1 := by
        rw [ZMod.card_units_eq_totient, hq, Nat.totient_prime hp.out]
      rw [← hcard, pow_card_eq_one, Units.val_one, map_one]
    obtain ⟨q, hq_eq⟩ := hdvd
    have hprod_one :
        PadicComplex.teichmullerPow p k (a : ZMod (PadicComplex.teichmullerConductor p)) *
          (PadicComplex.teichmullerDirichletChar p
            (a : ZMod (PadicComplex.teichmullerConductor p)))⁻¹ ^ (m + 1) = 1 := by
      rw [hpow, inv_pow, ← zpow_natCast, ← zpow_neg, ← zpow_add₀ hω_ne, ← sub_eq_add_neg,
        hq_eq, zpow_mul, zpow_natCast, hω_ord, one_zpow]
    rw [hprod_one, one_mul]
  rw [hsum_char]
  have hfilter : (Finset.Icc 1 p).filter (fun a ↦ ¬ p ∣ a) = Finset.Ico 1 p := by
    ext a; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ico]
    exact ⟨fun ⟨⟨h1, h2⟩, hnd⟩ ↦ ⟨h1, lt_of_le_of_ne h2 fun h ↦ hnd (h ▸ dvd_refl p)⟩,
      fun ⟨h1, h2⟩ ↦ ⟨⟨h1, h2.le⟩, Nat.not_dvd_of_pos_of_lt (by omega) h2⟩⟩
  rw [hfilter]
  have hraabe := PadicComplex.bernoulli_mul_eq (m + 1) p hp.out.pos 0
  have hrange : (∑ r ∈ Finset.range p, (Polynomial.bernoulli (m + 1)).eval ((0 + (r : ℚ)) / p)) =
      bernoulli (m + 1) +
        ∑ a ∈ Finset.Ico 1 p, (Polynomial.bernoulli (m + 1)).eval ((a : ℚ) / p) := by
    rw [show Finset.range p = insert 0 (Finset.Ico 1 p) by
      ext a; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega,
      Finset.sum_insert (by simp)]
    simp only [Nat.cast_zero, add_zero, zero_div, Polynomial.bernoulli_eval_zero, zero_add]
  rw [hrange, Polynomial.bernoulli_eval_zero] at hraabe
  have hrat_sum :
      (p : ℚ) ^ m * ∑ a ∈ Finset.Ico 1 p, (Polynomial.bernoulli (m + 1)).eval ((a : ℚ) / p) =
        (1 - (p : ℚ) ^ m) * bernoulli (m + 1) :=
    mul_left_cancel₀ (Nat.cast_ne_zero.mpr hp0) (by rw [pow_succ'] at hraabe; linarith)
  have hcast_sum := congrArg (Rat.cast (K := ℂ_[p])) hrat_sum
  simp only [Rat.cast_mul, Rat.cast_pow, Rat.cast_natCast, Rat.cast_sum, Rat.cast_sub,
    Rat.cast_one] at hcast_sum
  rw [mul_assoc, hcast_sum, Nat.add_sub_cancel, div_eq_mul_inv]; ring

/-- For odd $p$ and $n \ge 1$ with $n + i \equiv 1 \pmod{p - 1}$,
`PadicComplex.padicZetaBranch p i (1 - n)` equals $-(1 - p^{n - 1}) B_n / n$. -/
theorem padicZetaBranch_one_sub_eq_bernoulli (hodd : p ≠ 2) (i : ℕ)
    {n : ℕ} (hn : 1 ≤ n) (hmod : n + i ≡ 1 [MOD p - 1]) :
    PadicComplex.padicZetaBranch p i (1 - (n : ℂ_[p])) =
      -(1 - (p : ℂ_[p]) ^ (n - 1)) * (bernoulli n : ℂ_[p]) / (n : ℂ_[p]) := by
  rw [PadicComplex.padicZetaBranch_def]
  have hdvd : ((p - 1 : ℕ) : ℤ) ∣ (1 - (i : ℤ)) - (n : ℤ) := by
    have h2 : (((n + i : ℕ) : ℤ) - 1) % ((p - 1 : ℕ) : ℤ) = 0 := by
      rw [Int.sub_emod, ← Int.natCast_emod, hmod, Int.natCast_emod]; simp
    have hd : ((p - 1 : ℕ) : ℤ) ∣ ((n + i : ℕ) : ℤ) - 1 := Int.dvd_of_emod_eq_zero h2
    rw [show (1 - (i : ℤ)) - (n : ℤ) = -(((n + i : ℕ) : ℤ) - 1) by push_cast; ring]
    exact hd.neg_right
  exact padicLFunction_teichmullerPow_one_sub_eq_bernoulli hodd (1 - (i : ℤ)) hn hdvd

/-- **Bernoulli specialization of `InterpolatesKubotaLeopoldt`**: if $f$ interpolates
`PadicComplex.padicZetaBranch p i`, $p \ne 2$, and $n \ge 1$ satisfies
$n + i \equiv 1 \pmod{p - 1}$, then $f((1 + p)^{1 - n} - 1) = -(1 - p^{n - 1}) B_n / n$. -/
theorem eval_eq_bernoulli_of_interpolatesKubotaLeopoldt (hodd : p ≠ 2) {i : ℕ}
    {f : ℤ_[p]⟦X⟧} (hf : InterpolatesKubotaLeopoldt p i f)
    {n : ℕ} (hn : 1 ≤ n) (hmod : n + i ≡ 1 [MOD p - 1]) :
    ((Iwasawa.evalPadicPowerSeries f (cyclotomicEvalPoint p (1 - (n : ℤ))) : ℚ_[p]) : ℂ_[p]) =
      -(1 - (p : ℂ_[p]) ^ (n - 1)) * (bernoulli n : ℂ_[p]) / (n : ℂ_[p]) :=
  (hf n hn).trans (padicZetaBranch_one_sub_eq_bernoulli hodd i hn hmod)

/-- **Satisfiability witness for `InterpolatesKubotaLeopoldt`**: for every prime $p$ and even
$i \in \mathbb{N}$, the character $\omega^{1 - i}$ is odd, so `PadicComplex.padicZetaBranch p i`
vanishes identically at all $1 - n$ ($n \ge 1$) and $f = 0$ satisfies
`InterpolatesKubotaLeopoldt p i 0`. -/
theorem interpolatesKubotaLeopoldt_zero_of_even {i : ℕ} (hi : Even i) :
    InterpolatesKubotaLeopoldt p i 0 := by
  intro n _
  have hodd_char : (PadicComplex.teichmullerPow p (1 - (i : ℤ))).Odd := by
    rw [PadicComplex.teichmullerPow_odd_iff]
    obtain ⟨k, rfl⟩ := hi
    refine ⟨-k, ?_⟩
    push_cast
    ring
  have hnorm_le : ‖(1 - (n : ℂ_[p]))‖ ≤ 1 := by
    have h1 : (1 : ℂ_[p]) - (n : ℂ_[p]) =
        ((((1 - (n : ℤ) : ℤ) : ℤ_[p]) : ℚ_[p]) : ℂ_[p]) := by
      push_cast; rfl
    rw [h1, PadicComplex.norm_extends', PadicInt.norm_coe]
    exact PadicInt.norm_le_one _
  have hlt : ‖(1 - (n : ℂ_[p]))‖ < PadicComplex.padicPowerRadius p :=
    lt_of_le_of_lt hnorm_le (PadicComplex.one_lt_padicPowerRadius (p := p))
  have heval0 : Iwasawa.evalPadicPowerSeries (0 : ℤ_[p]⟦X⟧)
      (cyclotomicEvalPoint p (1 - (n : ℤ))) = 0 := by
    rw [← evalPadicRingHom_apply _ (norm_cyclotomicEvalPoint_lt_one p (1 - (n : ℤ))), map_zero]
  rw [heval0, PadicInt.coe_zero, PadicComplex.padicZetaBranch_def,
    PadicComplex.padicLFunction_eq_zero_of_odd hodd_char hlt]
  simp

/-- **Norm–valuation bridge for $\mathbb{Z}_p$**: for every nonzero $a \in \mathbb{Z}_p$,
$\|a\|_p^{-1} = p^{v_p(a)}$. -/
theorem padicNorm_inv_eq_prime_pow_addVal {a : ℤ_[p]} (ha : a ≠ 0) :
    ‖(a : ℚ_[p])‖⁻¹ = (p : ℝ) ^ (IsDiscreteValuationRing.addVal ℤ_[p] a).toNat := by
  have haddVal : IsDiscreteValuationRing.addVal ℤ_[p] a = (a.valuation : ℕ∞) := by
    conv_lhs => rw [PadicInt.unitCoeff_spec ha]
    rw [AddValuation.map_mul, AddValuation.map_pow,
      IsDiscreteValuationRing.addVal_eq_zero_of_unit (PadicInt.unitCoeff ha),
      IsDiscreteValuationRing.addVal_uniformizer (PadicInt.irreducible_p (p := p)),
      zero_add, nsmul_one]
  rw [haddVal, ENat.toNat_natCast, PadicInt.norm_coe, PadicInt.norm_eq_zpow_neg_valuation ha,
    zpow_neg, inv_inv, zpow_natCast]

end KubotaLeopoldtInterpolation

/-! ### 5. Concrete Nontrivial Witnesses -/

section Witnesses

/-- Concrete nontrivial witness for `padicShiftEquiv`, `evalPadicRingHom`, and
`cyclotomicEvalPoint`. -/
private theorem padicShiftEquiv_linear_witness (p : ℕ) [hp : Fact p.Prime] (k : ℤ) :
    let α := cyclotomicEvalPoint p k
    let hα := norm_cyclotomicEvalPoint_lt_one p k
    padicShiftEquiv α hα (PowerSeries.X - PowerSeries.C α) = PowerSeries.X ∧
      evalPadicRingHom (cyclotomicEvalPoint p 1) (norm_cyclotomicEvalPoint_lt_one p 1)
        PowerSeries.X = (p : ℤ_[p]) ∧
      (p : ℤ_[p]) ≠ 0 ∧
      ‖((p : ℤ_[p]) : ℚ_[p])‖⁻¹ =
        (p : ℝ) ^ (IsDiscreteValuationRing.addVal ℤ_[p] (p : ℤ_[p])).toNat := by
  have hp0 : (p : ℤ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  exact ⟨by rw [map_sub, padicShiftEquiv_X, padicShiftEquiv_C, add_sub_cancel_right],
    by simp, hp0, padicNorm_inv_eq_prime_pow_addVal hp0⟩

/-- Concrete nontrivial four-term exact sequence witness over $\mathbb{Z}_p\llbracket X \rrbracket$
verifying characteristic-ideal equality and Main Conjecture equivalence. -/
private theorem circularUnit_fourTerm_exact_witness (p : ℕ) [hp : Fact p.Prime] :
    let Λ := ℤ_[p]⟦X⟧
    let g : Λ := PowerSeries.X * (PowerSeries.X + PowerSeries.C (p : ℤ_[p]))
    let M₁ := Λ ⧸ Ideal.span {(PowerSeries.X : Λ)}
    let M₂ := Λ ⧸ Ideal.span {g}
    let M₃ := Λ ⧸ Ideal.span {g}
    let M₄ := Λ ⧸ Ideal.span {(PowerSeries.X : Λ)}
    Nontrivial M₁ ∧ Nontrivial M₂ ∧
      TauCeti.Iwasawa.charIdeal Λ M₂ = Ideal.span {g} ∧
      (TauCeti.Iwasawa.charIdeal Λ M₃ = Ideal.span {g} ↔
        TauCeti.Iwasawa.charIdeal Λ M₁ = TauCeti.Iwasawa.charIdeal Λ M₄) ∧
      TauCeti.Iwasawa.charIdeal Λ M₃ = Ideal.span {g} := by
  let Λ := ℤ_[p]⟦X⟧
  let a : Λ := PowerSeries.X
  let b : Λ := PowerSeries.X + PowerSeries.C (p : ℤ_[p])
  let g : Λ := a * b
  have ha0 : a ≠ 0 := PowerSeries.X_ne_zero
  have hb0 : b ≠ 0 := fun h ↦ by
    have h1 := congrArg (PowerSeries.coeff (R := ℤ_[p]) 1) h
    rw [map_add, PowerSeries.coeff_X, PowerSeries.coeff_C] at h1
    simp at h1
  have hg0 : g ≠ 0 := mul_ne_zero ha0 hb0
  have ha_nu : ¬ IsUnit a := fun hu ↦ by
    have hc := hu.map (PowerSeries.constantCoeff (R := ℤ_[p]))
    rw [PowerSeries.constantCoeff_X] at hc
    exact not_isUnit_zero hc
  have hM₁_nt : Nontrivial (Λ ⧸ Ideal.span {a}) :=
    Ideal.Quotient.nontrivial_iff.mpr ((Ideal.span_singleton_eq_top).not.mpr ha_nu)
  have hM₂_nt : Nontrivial (Λ ⧸ Ideal.span {g}) :=
    Ideal.Quotient.nontrivial_iff.mpr ((Ideal.span_singleton_eq_top).not.mpr fun hu ↦
      ha_nu (isUnit_of_mul_isUnit_left hu))
  have : UniqueFactorizationMonoid Λ :=
    TauCeti.IsRegularLocalRing.uniqueFactorizationMonoid
      TauCeti.PowerSeries.ringKrullDim_of_isDiscreteValuationRing.le
  have hchar₂ : TauCeti.Iwasawa.charIdeal Λ (Λ ⧸ Ideal.span {g}) = Ideal.span {g} :=
    TauCeti.Iwasawa.charIdeal_quotient_span_singleton hg0
  let f : (Λ ⧸ Ideal.span {a}) →ₗ[Λ] (Λ ⧸ Ideal.span {g}) :=
    Submodule.mapQ (Ideal.span {a}) (Ideal.span {g}) (b • LinearMap.id) <| by
      rintro _ hx
      rw [Submodule.mem_comap, LinearMap.smul_apply, LinearMap.id_apply, smul_eq_mul]
      obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton.mp hx
      exact Ideal.mem_span_singleton.mpr ⟨r, by simp only [g]; ring⟩
  let gMap : (Λ ⧸ Ideal.span {g}) →ₗ[Λ] (Λ ⧸ Ideal.span {g}) :=
    Submodule.mapQ (Ideal.span {g}) (Ideal.span {g}) (a • LinearMap.id) <| by
      rintro _ hx
      rw [Submodule.mem_comap, LinearMap.smul_apply, LinearMap.id_apply, smul_eq_mul]
      obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton.mp hx
      exact Ideal.mem_span_singleton.mpr ⟨a * r, by ring⟩
  let h : (Λ ⧸ Ideal.span {g}) →ₗ[Λ] (Λ ⧸ Ideal.span {a}) :=
    Submodule.factor (Ideal.span_singleton_le_span_singleton.mpr ⟨b, rfl⟩)
  have hf_inj : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; intro q hq
    obtain ⟨r, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    obtain ⟨s, hs⟩ := Ideal.mem_span_singleton.mp
      ((Submodule.Quotient.mk_eq_zero _).mp (LinearMap.mem_ker.mp hq))
    simp only [LinearMap.smul_apply, LinearMap.id_apply, smul_eq_mul] at hs
    exact (Submodule.Quotient.mk_eq_zero _).mpr
      (Ideal.mem_span_singleton.mpr ⟨s, mul_left_cancel₀ hb0 (by linear_combination hs)⟩)
  have hfg : Function.Exact f gMap := fun q ↦ by
    obtain ⟨r, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    change Submodule.Quotient.mk (a * r) = (0 : Λ ⧸ Ideal.span {g}) ↔
      ∃ q₀, f q₀ = Submodule.Quotient.mk r
    rw [Submodule.Quotient.mk_eq_zero, Ideal.mem_span_singleton]
    refine ⟨fun ⟨s, hs⟩ ↦ ⟨Submodule.Quotient.mk s, by
      rw [mul_left_cancel₀ ha0 (by linear_combination hs : a * r = a * (b * s))]; rfl⟩,
      fun ⟨q₀, hq₀⟩ ↦ ?_⟩
    obtain ⟨s, rfl⟩ := Submodule.Quotient.mk_surjective _ q₀
    obtain ⟨t, ht⟩ := Ideal.mem_span_singleton.mp ((Submodule.Quotient.eq _).mp hq₀)
    simp only [LinearMap.smul_apply, LinearMap.id_apply, smul_eq_mul] at ht
    exact ⟨s - a * t, by linear_combination -a * ht⟩
  have hgh : Function.Exact gMap h := fun q ↦ by
    obtain ⟨r, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    change Submodule.Quotient.mk r = (0 : Λ ⧸ Ideal.span {a}) ↔
      ∃ q₀, gMap q₀ = Submodule.Quotient.mk r
    rw [Submodule.Quotient.mk_eq_zero, Ideal.mem_span_singleton]
    refine ⟨fun ⟨s, hs⟩ ↦ ⟨Submodule.Quotient.mk s, by rw [hs]; rfl⟩, fun ⟨q₀, hq₀⟩ ↦ ?_⟩
    obtain ⟨s, rfl⟩ := Submodule.Quotient.mk_surjective _ q₀
    obtain ⟨t, ht⟩ := Ideal.mem_span_singleton.mp ((Submodule.Quotient.eq _).mp hq₀)
    simp only [LinearMap.smul_apply, LinearMap.id_apply, smul_eq_mul] at ht
    exact ⟨s - b * t, by linear_combination -ht⟩
  have hh_surj : Function.Surjective h := fun q ↦
    let ⟨r, hr⟩ := Submodule.Quotient.mk_surjective _ q; ⟨Submodule.Quotient.mk r, hr⟩
  have htors : Module.IsTorsion Λ (Λ ⧸ Ideal.span {g}) :=
    Ideal.isTorsion_quotient_of_mem (Ideal.mem_span_singleton_self g)
      (mem_nonZeroDivisors_of_ne_zero hg0)
  exact ⟨hM₁_nt, hM₂_nt, hchar₂,
    mainConjecture_charIdeal_equiv_of_exact₄ htors htors hf_inj hfg hgh hh_surj hg0 hchar₂, hchar₂⟩

end Witnesses

end PaperLib.NumberTheory.StickelbergerSoule
