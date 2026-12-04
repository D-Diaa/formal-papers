/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.ExponentialSum.MonicEuler
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.NumberTheory.MulChar.Basic
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.RingTheory.Norm.Defs
public import Mathlib.RingTheory.Polynomial.UniqueFactorization

import PaperLib.NumberTheory.ExponentialSum.KummerCount
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.SplittingField.Construction
import TauCeti.RingTheory.Polynomial.Resultant.AdjoinRoot

/-!
# Distinct Root Counts and Generalized Polynomial Character $L$-Series over Finite Fields

This module develops the foundational definitions and algebraic $L$-series API for Weil's
character sum bound for general polynomials over an arbitrary finite field $F$, proved
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Distinct root count over $\overline{F}$**: `PaperLib.ExponentialSum.distinctRootCount`, its
   definitional unfolding `PaperLib.ExponentialSum.distinctRootCount_def`, splitting-field
   invariance `PaperLib.ExponentialSum.distinctRootCount_eq_roots_toFinset_card_of_splits`,
   irreducible evaluation `PaperLib.ExponentialSum.distinctRootCount_of_irreducible`,
   normalized-factor degree sum
   `PaperLib.ExponentialSum.distinctRootCount_eq_sum_natDegree_normalizedFactors`, scalar
   invariance `PaperLib.ExponentialSum.distinctRootCount_C_mul`, and degree bound
   `PaperLib.ExponentialSum.distinctRootCount_le_natDegree`.
2. **Generalized polynomial character weights and $L$-polynomials**:
   `PaperLib.ExponentialSum.polyWeight`, its multiplicativity
   (`PaperLib.ExponentialSum.polyWeight_mul`), resultant reciprocity
   (`PaperLib.ExponentialSum.polyWeight_eq_norm_of_monic`), Chinese Remainder vanishing above
   degree $\sum_{q \in S} \deg q - 1$
   (`PaperLib.ExponentialSum.coeff_monicLSeries_polyWeight_eq_zero`), truncation
   `PaperLib.ExponentialSum.polyLPoly`, polynomiality identity
   `PaperLib.ExponentialSum.coe_polyLPoly_eq`, and ramified-fibre weight identities
   (`PaperLib.ExponentialSum.polyWeight_filter_eq_norm_of_not_mem`,
   `PaperLib.ExponentialSum.sum_Ico_ramified_polyWeight`).

## Main definitions

* `PaperLib.ExponentialSum.distinctRootCount`: number of distinct roots of $f \in F[X]$ in
  $\overline{F}$.
* `PaperLib.ExponentialSum.polyWeight`: completely multiplicative character weight on monic
  polynomials over $F$ associated to $\psi$, $S$, and $e$.
* `PaperLib.ExponentialSum.polyLPoly`: degree-truncated polynomial of
  `ExponentialSum.monicLSeries (polyWeight ψ S e)`.

## Main results

* `PaperLib.ExponentialSum.distinctRootCount_def`,
  `PaperLib.ExponentialSum.distinctRootCount_zero`,
  `PaperLib.ExponentialSum.distinctRootCount_C_mul`,
  `PaperLib.ExponentialSum.distinctRootCount_le_natDegree`,
  `PaperLib.ExponentialSum.distinctRootCount_eq_roots_toFinset_card_of_splits`,
  `PaperLib.ExponentialSum.distinctRootCount_of_irreducible`,
  `PaperLib.ExponentialSum.distinctRootCount_eq_sum_natDegree_normalizedFactors`.
* `PaperLib.ExponentialSum.polyWeight_def`, `PaperLib.ExponentialSum.polyWeight_one`,
  `PaperLib.ExponentialSum.polyWeight_mul`,
  `PaperLib.ExponentialSum.polyWeight_eq_norm_of_monic`,
  `PaperLib.ExponentialSum.polyWeight_eq_zero_of_mem`,
  `PaperLib.ExponentialSum.polyWeight_filter_eq_norm_of_not_mem`.
* `PaperLib.ExponentialSum.coeff_one_monicLSeries_polyWeight`,
  `PaperLib.ExponentialSum.coeff_monicLSeries_polyWeight_eq_zero`,
  `PaperLib.ExponentialSum.polyLPoly_def`,
  `PaperLib.ExponentialSum.natDegree_polyLPoly_le`,
  `PaperLib.ExponentialSum.coe_polyLPoly_eq`,
  `PaperLib.ExponentialSum.sum_Ico_ramified_polyWeight`.

## References

* A. Weil, *On some exponential sums* (1948), Proc. Nat. Acad. Sci. U.S.A. **34**, 204–207,
  DOI `10.1073/pnas.34.5.204`.
* E. Bombieri, *On exponential sums in finite fields* (1966), Amer. J. Math. **88**, 71–105,
  DOI `10.2307/2373048`.
* W. M. Schmidt, *Equations over Finite Fields: An Elementary Approach* (1976), Lecture Notes in
  Mathematics **536**, Springer, Chapter II, DOI `10.1007/bfb0080437`.
* R. Lidl and H. Niederreiter, *Finite Fields* (1996), Cambridge University Press,
  DOI `10.1017/cbo9780511525926`.

## Tags

finite field, exponential sum, multiplicative character, Weil bound, polynomial L-series
-/

public section

open Polynomial Finset TauCeti ExponentialSum
open scoped BigOperators PowerSeries

namespace PaperLib.ExponentialSum

/-! ### 1. Distinct root count over an algebraic closure -/

section DistinctRootCount

variable {F : Type*} [Field F]

/-- The number of distinct roots of a polynomial $f \in F[X]$ in the algebraic closure
$\overline{F}$. -/
@[expose] noncomputable def distinctRootCount (f : F[X]) : ℕ :=
  let _ := Classical.decEq (AlgebraicClosure F)
  (f.map (algebraMap F (AlgebraicClosure F))).roots.toFinset.card

/-- Definitional unfolding of `PaperLib.ExponentialSum.distinctRootCount`. -/
theorem distinctRootCount_def (f : F[X]) [DecidableEq (AlgebraicClosure F)] :
    distinctRootCount f =
      (f.map (algebraMap F (AlgebraicClosure F))).roots.toFinset.card := by
  simp only [distinctRootCount]; congr 1; ext; simp

/-- The zero polynomial has `0` distinct roots in $\overline{F}$. -/
@[simp]
theorem distinctRootCount_zero : distinctRootCount (0 : F[X]) = 0 := by
  classical
  rw [distinctRootCount_def, Polynomial.map_zero, roots_zero]
  simp

/-- Multiplying $f \in F[X]$ by a nonzero scalar constant preserves `distinctRootCount`. -/
@[simp]
theorem distinctRootCount_C_mul {a : F} (ha : a ≠ 0) (f : F[X]) :
    distinctRootCount (C a * f) = distinctRootCount f := by
  classical
  let ι := algebraMap F (AlgebraicClosure F)
  have hia : ι a ≠ 0 := (_root_.map_ne_zero ι).mpr ha
  rw [distinctRootCount_def, distinctRootCount_def, Polynomial.map_mul, map_C, roots_C_mul _ hia]

/-- The number of distinct roots of $f \in F[X]$ in $\overline{F}$ is at most `f.natDegree`. -/
theorem distinctRootCount_le_natDegree (f : F[X]) :
    distinctRootCount f ≤ f.natDegree := by
  classical
  rw [distinctRootCount_def]
  exact (Multiset.toFinset_card_le _).trans ((card_roots' _).trans natDegree_map_le)

private lemma roots_toFinset_card_map_algHom {K L : Type*} [Field K] [Field L]
    [Algebra F K] [Algebra F L] [DecidableEq K] [DecidableEq L] {f : F[X]}
    (hspK : (f.map (algebraMap F K)).Splits) (ψ : K →ₐ[F] L) :
    (f.map (algebraMap F L)).roots.toFinset.card =
      (f.map (algebraMap F K)).roots.toFinset.card := by
  have hmap : f.map (algebraMap F L) = (f.map (algebraMap F K)).map ψ.toRingHom := by
    rw [Polynomial.map_map]; congr 1; exact ψ.comp_algebraMap.symm
  have hfin : ((f.map (algebraMap F K)).roots.map ψ.toRingHom).toFinset =
      (f.map (algebraMap F K)).roots.toFinset.image ψ.toRingHom := by
    ext x; simp
  rw [hmap, hspK.roots_map ψ.toRingHom, hfin, card_image_of_injective _ ψ.injective]

/-- Over any field extension $E / F$ in which $f \in F[X]$ splits, `distinctRootCount f` equals
the number of distinct roots of $f$ in $E$. -/
theorem distinctRootCount_eq_roots_toFinset_card_of_splits {E : Type*} [Field E] [Algebra F E]
    [DecidableEq E] {f : F[X]} (hsp : (f.map (algebraMap F E)).Splits) :
    distinctRootCount f = (f.map (algebraMap F E)).roots.toFinset.card := by
  classical
  let K := f.SplittingField
  have hspK : (f.map (algebraMap F K)).Splits := Polynomial.SplittingField.splits f
  let ψ₁ : K →ₐ[F] AlgebraicClosure F := IsAlgClosed.lift
  let ψ₂ : K →ₐ[F] E := Polynomial.SplittingField.lift f hsp
  have h1 := roots_toFinset_card_map_algHom hspK ψ₁
  have h2 := roots_toFinset_card_map_algHom hspK ψ₂
  rw [distinctRootCount_def, h1, h2]

private lemma roots_toFinset_card_of_irreducible [Finite F] {q : F[X]} (hq : Irreducible q)
    [DecidableEq (AlgebraicClosure F)] :
    (q.map (algebraMap F (AlgebraicClosure F))).roots.toFinset.card = q.natDegree := by
  let ι := algebraMap F (AlgebraicClosure F)
  have hnodup : (q.map ι).roots.Nodup :=
    nodup_roots (PerfectField.separable_of_irreducible hq).map
  rw [Multiset.toFinset_card_of_nodup hnodup,
    ← (IsAlgClosed.splits (q.map ι)).natDegree_eq_card_roots,
    natDegree_map_eq_of_injective ι.injective]

/-- Every irreducible polynomial $q \in F[X]$ over a finite field $F$ has exactly `q.natDegree`
distinct roots in $\overline{F}$. -/
theorem distinctRootCount_of_irreducible [Finite F] {q : F[X]} (hq : Irreducible q) :
    distinctRootCount q = q.natDegree := by
  classical
  rw [distinctRootCount_def, roots_toFinset_card_of_irreducible hq]

private lemma eq_C_leadingCoeff_mul_prod_normalizedFactors [DecidableEq F] {f : F[X]}
    (hf : f ≠ 0) :
    f = C f.leadingCoeff * (UniqueFactorizationMonoid.normalizedFactors f).prod := by
  have hprod := UniqueFactorizationMonoid.prod_normalizedFactors_eq hf
  rw [normalize_apply, Polynomial.coe_normUnit_of_ne_zero hf, mul_comm] at hprod
  rw [hprod, ← mul_assoc, ← map_mul, mul_inv_cancel₀ (leadingCoeff_ne_zero.mpr hf), map_one,
    one_mul]

/-- For every nonzero polynomial $f \in F[X]$ over a finite field $F$, the number of distinct
roots of $f$ in $\overline{F}$ equals the sum of the degrees of its distinct normalized
irreducible factors. -/
theorem distinctRootCount_eq_sum_natDegree_normalizedFactors [Finite F] [DecidableEq F] {f : F[X]}
    (hf : f ≠ 0) :
    distinctRootCount f =
      ∑ q ∈ (UniqueFactorizationMonoid.normalizedFactors f).toFinset, q.natDegree := by
  classical
  let ι := algebraMap F (AlgebraicClosure F)
  set S := (UniqueFactorizationMonoid.normalizedFactors f).toFinset
  have hbi : (f.map ι).roots.toFinset = S.biUnion fun q ↦ (q.map ι).roots.toFinset := by
    ext α
    simp only [Multiset.mem_toFinset, mem_roots (map_ne_zero hf), IsRoot.def, mem_biUnion, S]
    refine ⟨fun hα ↦ ?_, fun ⟨q, hqf, hαq⟩ ↦ ?_⟩
    · rw [eq_C_leadingCoeff_mul_prod_normalizedFactors hf, Polynomial.map_mul, map_C, eval_mul,
        eval_C, Polynomial.map_multiset_prod, eval_multiset_prod] at hα
      have hp0 := (mul_eq_zero.mp hα).resolve_left
        ((_root_.map_ne_zero ι).mpr (leadingCoeff_ne_zero.mpr hf))
      rw [Multiset.prod_eq_zero_iff, Multiset.mem_map] at hp0
      obtain ⟨_, hg, hg0⟩ := hp0; rw [Multiset.mem_map] at hg; obtain ⟨q, hqf, rfl⟩ := hg
      exact ⟨q, hqf, (mem_roots (map_ne_zero
        (UniqueFactorizationMonoid.irreducible_of_normalized_factor q hqf).ne_zero)).mpr hg0⟩
    · have h0 := (mem_roots (map_ne_zero
        (UniqueFactorizationMonoid.irreducible_of_normalized_factor q hqf).ne_zero)).mp hαq
      obtain ⟨r, rfl⟩ := UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors hqf
      rw [Polynomial.map_mul, eval_mul, h0, zero_mul]
  rw [distinctRootCount_def, hbi, card_biUnion]
  · exact sum_congr rfl fun q hq ↦ roots_toFinset_card_of_irreducible
      (UniqueFactorizationMonoid.irreducible_of_normalized_factor q (Multiset.mem_toFinset.mp hq))
  · intro q₁ hq₁ q₂ hq₂ hne; rw [Function.onFun, Finset.disjoint_left]; intro α hα₁ hα₂
    obtain ⟨h₁i, h₁m, _⟩ :=
      (Polynomial.mem_normalizedFactors_iff hf).mp (Multiset.mem_toFinset.mp hq₁)
    obtain ⟨h₂i, h₂m, _⟩ :=
      (Polynomial.mem_normalizedFactors_iff hf).mp (Multiset.mem_toFinset.mp hq₂)
    obtain ⟨a, b, hab⟩ := ((h₁i.coprime_iff_not_dvd).mpr fun hd ↦
      hne (eq_of_monic_of_associated h₁m h₂m (h₁i.associated_of_dvd h₂i hd))).map
      (Polynomial.mapRingHom ι)
    have h1 := (mem_roots (map_ne_zero h₁i.ne_zero)).mp (Multiset.mem_toFinset.mp hα₁)
    have h2 := (mem_roots (map_ne_zero h₂i.ne_zero)).mp (Multiset.mem_toFinset.mp hα₂)
    have h10 := congrArg (eval α) hab; simp [IsRoot.def.mp h1, IsRoot.def.mp h2] at h10

end DistinctRootCount

/-! ### 2. Generalized polynomial character $L$-series and CRT polynomiality -/

section PolyWeight

variable {F : Type*} [Field F]

/-- The completely multiplicative character weight on monic polynomials over a field $F$
associated to a multiplicative character $\psi$, a finite set $S$ of polynomials, and an exponent
function $e : F[X] \to \mathbb{N}$. -/
@[expose] noncomputable def polyWeight (ψ : MulChar F ℂ) (S : Finset F[X])
    (e : F[X] → ℕ) (g : F[X]) : ℂ :=
  ψ (∏ q ∈ S, ((-1 : F) ^ (q.natDegree * g.natDegree) *
    Algebra.norm F (AdjoinRoot.mk q g)) ^ (e q))

/-- Definitional unfolding of `PaperLib.ExponentialSum.polyWeight`. -/
theorem polyWeight_def (ψ : MulChar F ℂ) (S : Finset F[X])
    (e : F[X] → ℕ) (g : F[X]) :
    polyWeight ψ S e g =
      ψ (∏ q ∈ S, ((-1 : F) ^ (q.natDegree * g.natDegree) *
        Algebra.norm F (AdjoinRoot.mk q g)) ^ (e q)) :=
  rfl

/-- Evaluation of `PaperLib.ExponentialSum.polyWeight` at `1`. -/
@[simp]
theorem polyWeight_one (ψ : MulChar F ℂ) (S : Finset F[X])
    (e : F[X] → ℕ) :
    polyWeight ψ S e 1 = 1 := by
  simp [polyWeight]

/-- Multiplicativity of `PaperLib.ExponentialSum.polyWeight` on monic polynomials. -/
theorem polyWeight_mul (ψ : MulChar F ℂ) (S : Finset F[X])
    (e : F[X] → ℕ) {g₁ g₂ : F[X]} (h₁ : g₁.Monic) (h₂ : g₂.Monic) :
    polyWeight ψ S e (g₁ * g₂) = polyWeight ψ S e g₁ * polyWeight ψ S e g₂ := by
  simp only [polyWeight, h₁.natDegree_mul h₂, mul_add, pow_add, map_mul]
  rw [← map_mul, ← prod_mul_distrib]; congr 1
  exact prod_congr rfl fun _ _ ↦ by rw [← mul_pow]; congr 1; ring

/-- Resultant reciprocity for `PaperLib.ExponentialSum.polyWeight`: on any monic polynomial $r$,
`polyWeight ψ S e r` equals $\psi(N_{(F[X]/(r))/F}(\prod_{q \in S} q^{e(q)}))$. -/
theorem polyWeight_eq_norm_of_monic (ψ : MulChar F ℂ) {S : Finset F[X]}
    (hS : ∀ q ∈ S, q.Monic) (e : F[X] → ℕ) {r : F[X]} (hr : r.Monic) :
    polyWeight ψ S e r = ψ (Algebra.norm F (AdjoinRoot.mk r (∏ q ∈ S, q ^ (e q)))) := by
  rw [polyWeight]; congr 1; rw [map_prod, map_prod]
  refine prod_congr rfl fun q hq ↦ ?_
  have hsw : Algebra.norm F (AdjoinRoot.mk q r) =
      (-1 : F) ^ (q.natDegree * r.natDegree) * Algebra.norm F (AdjoinRoot.mk r q) := by
    rw [AdjoinRoot.norm_mk_eq_resultant (hS q hq), AdjoinRoot.norm_mk_eq_resultant hr,
      Polynomial.resultant_comm, mul_comm q.natDegree r.natDegree]
  rw [map_pow, map_pow, hsw, ← mul_assoc, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow,
    one_mul]

/-- `PaperLib.ExponentialSum.polyWeight` vanishes at any irreducible $r \in S$ with positive
exponent $e(r) > 0$. -/
theorem polyWeight_eq_zero_of_mem (ψ : MulChar F ℂ) {S : Finset F[X]}
    {e : F[X] → ℕ} {r : F[X]} (hr : r ∈ S) (hri : Irreducible r) (her : 0 < e r) :
    polyWeight ψ S e r = 0 := by
  have _ : Fact (Irreducible r) := ⟨hri⟩; have _ := (AdjoinRoot.powerBasis hri.ne_zero).finite
  rw [polyWeight, prod_eq_zero hr (by
    rw [Algebra.norm_eq_zero_iff.mpr AdjoinRoot.mk_self, mul_zero, zero_pow her.ne']),
    MulChar.map_nonunit _ not_isUnit_zero]

/-- Filtering out factors whose exponent is annihilated by $\chi^j$ does not change the resultant
norm value of `PaperLib.ExponentialSum.polyWeight` at a monic irreducible $r \notin T$. -/
theorem polyWeight_filter_eq_norm_of_not_mem {χ : MulChar F ℂ}
    {S : Finset F[X]} (hS : ∀ q ∈ S, q.Monic ∧ Irreducible q) {e : F[X] → ℕ}
    {T : Finset F[X]} (hTS : T ⊆ S) {r : F[X]} (hrm : r.Monic) (hri : Irreducible r)
    (hrnot : r ∉ T) {j : ℕ} (hj_in : S.filter (fun q ↦ ¬ orderOf χ ∣ j * e q) ⊆ T) :
    polyWeight (χ ^ j) (S.filter fun q ↦ ¬ orderOf χ ∣ j * e q) e r =
      (χ ^ j) (Algebra.norm F (AdjoinRoot.mk r (∏ q ∈ T, q ^ (e q)))) := by
  classical
  set Sj := S.filter fun q ↦ ¬ orderOf χ ∣ j * e q
  rw [polyWeight_eq_norm_of_monic (χ ^ j) (fun q hq ↦ (hS q (mem_filter.mp hq).1).1) e hrm]
  have hsplit : ∏ q ∈ T, q ^ (e q) = (∏ q ∈ Sj, q ^ (e q)) * ∏ q ∈ T \ Sj, q ^ (e q) := by
    rw [← prod_union disjoint_sdiff_self_right, union_sdiff_of_subset hj_in]
  rw [hsplit, map_mul, map_mul, map_mul, show (χ ^ j) (Algebra.norm F
      (AdjoinRoot.mk r (∏ q ∈ T \ Sj, q ^ (e q)))) = 1 by
    have _ : Fact (Irreducible r) := ⟨hri⟩; have _ := (AdjoinRoot.powerBasis hri.ne_zero).finite
    rw [map_prod, map_prod, map_prod]; refine prod_eq_one fun q hq ↦ ?_
    obtain ⟨hqT, hqnot⟩ := mem_sdiff.mp hq; have hqS := hTS hqT
    have hdvd : orderOf χ ∣ j * e q := by by_contra hnd; exact hqnot (mem_filter.mpr ⟨hqS, hnd⟩)
    rw [map_pow, map_pow]; rcases eq_or_ne (e q) 0 with he0 | hem
    · simp [he0]
    · have hne : Algebra.norm F (AdjoinRoot.mk r q) ≠ 0 := by
        rw [ne_eq, Algebra.norm_eq_zero_iff, AdjoinRoot.mk_eq_zero]
        exact fun hd ↦ hrnot ((eq_of_monic_of_associated (hS q hqS).1 hrm
          (hri.associated_of_dvd (hS q hqS).2 hd).symm) ▸ hqT)
      rw [map_pow, ← MulChar.pow_apply' (χ ^ j) hem, ← pow_mul,
        orderOf_dvd_iff_pow_eq_one.mp hdvd, MulChar.one_apply (isUnit_iff_ne_zero.mpr hne)],
    mul_one]

end PolyWeight

section PolyLSeries

variable {F : Type*} [Field F] [Fintype F]

/-- The linear coefficient of
`ExponentialSum.monicLSeries (PaperLib.ExponentialSum.polyWeight ψ S e)` equals the character
sum $\sum_{x \in F} \psi(\prod_{q \in S} q(x)^{e(q)})$. -/
theorem coeff_one_monicLSeries_polyWeight (ψ : MulChar F ℂ) {S : Finset F[X]}
    (hS : ∀ q ∈ S, q.Monic) (e : F[X] → ℕ) :
    PowerSeries.coeff 1 (monicLSeries (polyWeight ψ S e)) =
      ∑ x : F, ψ ((∏ q ∈ S, q ^ (e q)).eval x) := by
  classical
  rw [coeff_monicLSeries, monicPolys_one,
    sum_image fun _ _ _ _ h ↦ by simpa using congrArg (fun g : F[X] ↦ g.coeff 0) h]
  refine sum_congr rfl fun x _ ↦ ?_
  simp only [polyWeight, natDegree_X_sub_C, mul_one, eval_prod, eval_pow]; congr 1
  refine prod_congr rfl fun q hq ↦ ?_
  have hn : Algebra.norm F (AdjoinRoot.mk q (X - C x)) = (-1 : F) ^ q.natDegree * q.eval x := by
    rw [show (X - C x : F[X]) = C (-1 : F) * (C x - X) by rw [map_neg, map_one]; ring,
      map_mul, map_mul, AdjoinRoot.mk_C, ← AdjoinRoot.algebraMap_eq, Algebra.norm_algebraMap,
      (AdjoinRoot.powerBasis' (hS q hq)).finrank, AdjoinRoot.powerBasis'_dim (hS q hq),
      map_sub, AdjoinRoot.mk_C, AdjoinRoot.mk_X, AdjoinRoot.norm_algebraMap_sub_root (hS q hq) x]
  rw [hn, ← mul_assoc, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul]

/-- Vanishing of the $n$-th coefficient of
`ExponentialSum.monicLSeries (PaperLib.ExponentialSum.polyWeight ψ S e)` for all
$n \ge \sum_{q \in S} \deg q$ whenever some $q_0 \in S$ satisfies $\psi^{e(q_0)} \ne 1$. -/
theorem coeff_monicLSeries_polyWeight_eq_zero {ψ : MulChar F ℂ}
    {S : Finset F[X]} (hS : ∀ q ∈ S, q.Monic ∧ Irreducible q)
    {e : F[X] → ℕ} {q₀ : F[X]} (hq₀ : q₀ ∈ S) (hψ₀ : ψ ^ (e q₀) ≠ 1)
    {n : ℕ} (hn : ∑ q ∈ S, q.natDegree ≤ n) :
    PowerSeries.coeff n (monicLSeries (polyWeight ψ S e)) = 0 := by
  classical
  set H : F[X] := ∏ q ∈ S, q; set M : ℕ := ∑ q ∈ S, q.natDegree
  have hHm : H.Monic := monic_prod_of_monic S _ fun q hq ↦ (hS q hq).1
  have hHd : H.natDegree = M := natDegree_prod_of_monic S _ fun q hq ↦ (hS q hq).1
  have hHdeg : H.degree = M := by rw [degree_eq_natDegree hHm.ne_zero, hHd]
  let _ : Fintype (degreeLT F M) := Fintype.ofEquiv _ (degreeLTEquiv F M).symm.toEquiv
  have hcard_lo : Fintype.card (degreeLT F M) = (Fintype.card F) ^ M := by
    rw [Fintype.card_congr (degreeLTEquiv F M).toEquiv, Fintype.card_fun, Fintype.card_fin]
  have hsplit : ∑ g ∈ monicPolys F n, polyWeight ψ S e g =
      ∑ Q ∈ monicPolys F (n - M), ∑ R : degreeLT F M, polyWeight ψ S e (Q * H + R.1) := by
    rw [← sum_product']
    refine (sum_nbij' (fun qr : F[X] × degreeLT F M ↦ qr.1 * H + qr.2.1)
      (fun g ↦ (g /ₘ H, ⟨g %ₘ H, mem_degreeLT.mpr (hHdeg ▸ degree_modByMonic_lt g hHm)⟩))
      ?_ ?_ ?_ ?_ (fun _ _ ↦ rfl)).symm
    · rintro ⟨Q, ⟨R, hR⟩⟩ hqr
      simp only [mem_product, mem_monicPolys, mem_univ, and_true] at hqr ⊢
      have hQH_m : (Q * H).Monic := hqr.1.mul hHm
      have hQH_d : (Q * H).natDegree = n := by rw [hqr.1.natDegree_mul hHm, hqr.2, hHd]; omega
      have hRlt : R.degree < (Q * H).degree := (mem_degreeLT.mp hR).trans_le
        (by rw [degree_eq_natDegree hQH_m.ne_zero, hQH_d]; exact_mod_cast hn)
      exact ⟨hQH_m.add_of_left hRlt, by rw [natDegree_add_eq_left_of_degree_lt hRlt, hQH_d]⟩
    · intro g hg; simp only [mem_monicPolys, mem_product, mem_univ, and_true] at hg ⊢
      have hmod_lt := degree_modByMonic_lt g hHm
      have hadd : H * (g /ₘ H) + g %ₘ H = g := by rw [add_comm, modByMonic_add_div g H]
      have hdiv_ne : g /ₘ H ≠ 0 := fun h0 ↦ by
        rw [h0, mul_zero, zero_add] at hadd; rw [hadd, degree_eq_natDegree hg.1.ne_zero, hg.2,
          hHdeg] at hmod_lt; exact (WithBot.coe_lt_coe.mp hmod_lt).not_ge hn
      have hlt : (g %ₘ H).degree < (H * (g /ₘ H)).degree :=
        hmod_lt.trans_le (degree_le_of_dvd (dvd_mul_right H _) (mul_ne_zero hHm.ne_zero hdiv_ne))
      have hdiv_m : (g /ₘ H).Monic := by
        have hlc := congrArg leadingCoeff hadd
        rwa [leadingCoeff_add_of_degree_lt' hlt, leadingCoeff_mul, hHm.leadingCoeff, one_mul,
          hg.1.leadingCoeff] at hlc
      exact ⟨hdiv_m, by
        have hd := congrArg natDegree hadd
        rw [natDegree_add_eq_left_of_degree_lt hlt, hHm.natDegree_mul hdiv_m, hHd, hg.2] at hd
        omega⟩
    · rintro ⟨Q, ⟨R, hR⟩⟩ _; have hRdeg : R.degree < H.degree := hHdeg ▸ mem_degreeLT.mp hR
      refine Prod.ext ?_ (Subtype.ext ?_)
      · dsimp only
        rw [mul_comm Q H, hHm.divByMonic_mul_add,
          (divByMonic_eq_zero_iff hHm).mpr hRdeg, add_zero]
      · dsimp only
        rw [mul_comm Q H, hHm.modByMonic_mul_add, (modByMonic_eq_self_iff hHm).mpr hRdeg]
    · intro g _; dsimp only; rw [mul_comm (g /ₘ H) H, add_comm, modByMonic_add_div g H]
  rw [coeff_monicLSeries, hsplit]; refine sum_eq_zero fun Q hQ ↦ ?_
  have hQH_m : (Q * H).Monic := (mem_monicPolys.mp hQ).1.mul hHm
  have hQH_d : (Q * H).natDegree = n := by
    rw [(mem_monicPolys.mp hQ).1.natDegree_mul hHm, (mem_monicPolys.mp hQ).2, hHd]; omega
  have hwt : ∀ R : degreeLT F M, polyWeight ψ S e (Q * H + R.1) =
      ψ (∏ q ∈ S, ((-1 : F) ^ (q.natDegree * n)) ^ (e q)) *
        ∏ q : S, ψ ((Algebra.norm F (AdjoinRoot.mk q.1 R.1)) ^ (e q.1)) := fun R ↦ by
    have hRlt : R.1.degree < (Q * H).degree := (mem_degreeLT.mp R.2).trans_le
      (by rw [degree_eq_natDegree hQH_m.ne_zero, hQH_d]; exact_mod_cast hn)
    have hmk : ∀ q ∈ S, AdjoinRoot.mk q (Q * H + R.1) = AdjoinRoot.mk q R.1 := fun q hq ↦ by
      have hqH : q ∣ H := dvd_prod_of_mem (fun r ↦ r) hq
      rw [map_add, AdjoinRoot.mk_eq_zero.mpr (hqH.mul_left Q), zero_add]
    rw [polyWeight, natDegree_add_eq_left_of_degree_lt hRlt, hQH_d, show (∏ q ∈ S,
        ((-1 : F) ^ (q.natDegree * n) *
          Algebra.norm F (AdjoinRoot.mk q (Q * H + R.1))) ^ (e q)) =
        (∏ q ∈ S, ((-1 : F) ^ (q.natDegree * n)) ^ (e q)) *
          ∏ q ∈ S, (Algebra.norm F (AdjoinRoot.mk q R.1)) ^ (e q) by
      rw [← prod_mul_distrib]; exact prod_congr rfl fun q hq ↦ by rw [hmk q hq, mul_pow], map_mul]
    congr 1; rw [map_prod, ← prod_coe_sort S]
  rw [sum_congr rfl fun R _ ↦ hwt R, ← mul_sum]
  have hfin_ar : ∀ q : S, Finite (AdjoinRoot q.1) := fun q ↦ by
    have _ := (AdjoinRoot.powerBasis' (hS q.1 q.2).1).finite; exact Module.finite_of_finite F
  let _ : ∀ q : S, Fintype (AdjoinRoot q.1) := fun q ↦ Fintype.ofFinite (AdjoinRoot q.1)
  have hcard_ar : ∀ q : S, Fintype.card (AdjoinRoot q.1) = (Fintype.card F) ^ q.1.natDegree :=
    fun q ↦ by
      have _ := (AdjoinRoot.powerBasis' (hS q.1 q.2).1).finite
      have h := Module.card_eq_pow_finrank (K := F) (V := AdjoinRoot q.1)
      rwa [(AdjoinRoot.powerBasis' (hS q.1 q.2).1).finrank,
        AdjoinRoot.powerBasis'_dim (hS q.1 q.2).1] at h
  let crt : degreeLT F M → (∀ q : S, AdjoinRoot q.1) := fun R q ↦ AdjoinRoot.mk q.1 R.1
  have hcrt_inj : Function.Injective crt := fun R₁ R₂ heq ↦ Subtype.ext <| by
    by_contra hne
    have hcop_pair : Set.Pairwise (S : Set F[X]) IsCoprime := fun q₁ h₁ q₂ h₂ hne' ↦
      ((hS q₁ h₁).2.coprime_iff_not_dvd).mpr fun hd ↦ hne' (eq_of_monic_of_associated
        (hS q₁ h₁).1 (hS q₂ h₂).1 ((hS q₁ h₁).2.associated_of_dvd (hS q₂ h₂).2 hd))
    have hdvd_H : H ∣ R₁.1 - R₂.1 := Finset.prod_dvd_of_coprime hcop_pair fun q hq ↦
      AdjoinRoot.mk_eq_zero.mp (by rw [map_sub, sub_eq_zero]; exact congrFun heq ⟨q, hq⟩)
    have hlt : (R₁.1 - R₂.1).degree < H.degree :=
      hHdeg ▸ mem_degreeLT.mp ((degreeLT _ M).sub_mem R₁.2 R₂.2)
    exact hlt.not_ge (degree_le_of_dvd hdvd_H (sub_ne_zero.mpr hne))
  have hcrt_card : Fintype.card (degreeLT F M) = Fintype.card (∀ q : S, AdjoinRoot q.1) := by
    rw [hcard_lo, Fintype.card_pi, prod_congr rfl fun q _ ↦ hcard_ar q,
      prod_coe_sort S (fun q ↦ (Fintype.card F) ^ q.natDegree), ← prod_pow_eq_pow_sum]
  let crtEquiv := Equiv.ofBijective crt
    ((Fintype.bijective_iff_injective_and_card crt).mpr ⟨hcrt_inj, hcrt_card⟩)
  have hsum_crt : (∑ R : degreeLT F M,
      ∏ q : S, ψ ((Algebra.norm F (AdjoinRoot.mk q.1 R.1)) ^ (e q.1))) =
      ∏ q : S, ∑ a : AdjoinRoot q.1, ψ ((Algebra.norm F a) ^ (e q.1)) := by
    let G : (∀ q : S, AdjoinRoot q.1) → ℂ := fun v ↦
      ∏ q : S, ψ ((Algebra.norm F (v q)) ^ (e q.1))
    have h1 : (∑ R : degreeLT F M, G (crtEquiv R)) =
        ∑ v : ∀ q : S, AdjoinRoot q.1, G v := Equiv.sum_comp crtEquiv G
    exact h1.trans (Fintype.prod_sum fun (q : S) (a : AdjoinRoot q.1) ↦
      ψ ((Algebra.norm F a) ^ (e q.1))).symm
  rw [hsum_crt]
  have _ : Fact (Irreducible q₀) := ⟨(hS q₀ hq₀).2⟩
  have hfin_q0 : Finite (AdjoinRoot q₀) := hfin_ar ⟨q₀, hq₀⟩
  let _ : Fintype (AdjoinRoot q₀) := Fintype.ofFinite (AdjoinRoot q₀)
  have _ := (AdjoinRoot.powerBasis' (hS q₀ hq₀).1).finite
  have hq0_zero : ∑ a : AdjoinRoot q₀, ψ ((Algebra.norm F a) ^ (e q₀)) = 0 := by
    have he₀_ne : e q₀ ≠ 0 := fun h0 ↦ hψ₀ (by rw [h0, pow_zero])
    let Φ : MulChar (AdjoinRoot q₀) ℂ :=
      { toFun := fun a ↦ (ψ ^ (e q₀)) (Algebra.norm F a)
        map_one' := by simp
        map_mul' := fun _ _ ↦ by simp [map_mul]
        map_nonunit' := fun a ha ↦ by
          have ha0 : a = 0 := not_ne_iff.mp fun hne ↦ ha (isUnit_iff_ne_zero.mpr hne)
          rw [ha0, Algebra.norm_eq_zero_iff.mpr rfl, MulChar.map_nonunit _ not_isUnit_zero] }
    have hΦ_ne : Φ ≠ 1 := fun h1 ↦ hψ₀ <| MulChar.ext fun u ↦ by
      obtain ⟨a, ha⟩ := FiniteField.norm_surjective (K := F) (K' := AdjoinRoot q₀) (u : F)
      have ha_ne : a ≠ 0 := fun h0 ↦
        u.ne_zero (by rw [← ha, h0, Algebra.norm_eq_zero_iff.mpr rfl])
      have h := congrArg (fun χ : MulChar (AdjoinRoot q₀) ℂ ↦ χ a) h1
      rw [MulChar.one_apply (isUnit_iff_ne_zero.mpr ha_ne)] at h; simpa [Φ, ha] using h
    rw [show (∑ a : AdjoinRoot q₀, ψ ((Algebra.norm F a) ^ (e q₀))) = ∑ a, Φ a from
      sum_congr rfl fun a _ ↦ by
        change ψ ((Algebra.norm F a) ^ (e q₀)) = (ψ ^ (e q₀)) (Algebra.norm F a)
        rw [map_pow, MulChar.pow_apply' ψ he₀_ne]]
    exact MulChar.sum_eq_zero_of_ne_one hΦ_ne
  exact mul_eq_zero_of_right _
    (prod_eq_zero (mem_univ (⟨q₀, hq₀⟩ : S)) (by convert hq0_zero))

/-- Polynomial truncation of
`ExponentialSum.monicLSeries (PaperLib.ExponentialSum.polyWeight ψ S e)` up to degree
`degBound`. -/
@[expose] noncomputable def polyLPoly (ψ : MulChar F ℂ) (S : Finset F[X])
    (e : F[X] → ℕ) (degBound : ℕ) : ℂ[X] :=
  ∑ i ∈ range (degBound + 1), monomial i (PowerSeries.coeff i (monicLSeries (polyWeight ψ S e)))

/-- Definitional unfolding of `PaperLib.ExponentialSum.polyLPoly`. -/
theorem polyLPoly_def (ψ : MulChar F ℂ) (S : Finset F[X])
    (e : F[X] → ℕ) (degBound : ℕ) :
    polyLPoly ψ S e degBound =
      ∑ i ∈ range (degBound + 1),
        monomial i (PowerSeries.coeff i (monicLSeries (polyWeight ψ S e))) :=
  rfl

/-- The natural degree of `PaperLib.ExponentialSum.polyLPoly ψ S e degBound` is at most
`degBound`. -/
theorem natDegree_polyLPoly_le (ψ : MulChar F ℂ) (S : Finset F[X])
    (e : F[X] → ℕ) (degBound : ℕ) :
    (polyLPoly ψ S e degBound).natDegree ≤ degBound :=
  natDegree_le_iff_coeff_eq_zero.mpr fun _ hk ↦ by
    simp only [polyLPoly, finsetSum_coeff, coeff_monomial_apply, sum_ite_eq', mem_range,
      Nat.lt_succ_iff, not_le.mpr hk, ↓reduceIte]

/-- Polynomiality of the generalized polynomial character $L$-series: when every $q \in S$ is
monic irreducible and some $q_0 \in S$ satisfies $\psi^{e(q_0)} \ne 1$, the formal power series
`monicLSeries (polyWeight ψ S e)` coincides with the polynomial `polyLPoly` of degree at most
$\sum_{q \in S} \deg q - 1$. -/
theorem coe_polyLPoly_eq {ψ : MulChar F ℂ} {S : Finset F[X]}
    (hS : ∀ q ∈ S, q.Monic ∧ Irreducible q) {e : F[X] → ℕ}
    {q₀ : F[X]} (hq₀ : q₀ ∈ S) (hψ₀ : ψ ^ (e q₀) ≠ 1) :
    ((polyLPoly ψ S e ((∑ q ∈ S, q.natDegree) - 1) : ℂ[X]) : PowerSeries ℂ) =
      monicLSeries (polyWeight ψ S e) := by
  have hM_pos : 0 < ∑ q ∈ S, q.natDegree := lt_of_lt_of_le
    (natDegree_pos_iff_degree_pos.mpr (degree_pos_of_irreducible (hS q₀ hq₀).2))
    (single_le_sum (fun _ _ ↦ Nat.zero_le _) hq₀)
  ext n; rw [coeff_coe]
  simp only [polyLPoly, finsetSum_coeff, coeff_monomial_apply, sum_ite_eq', mem_range,
    Nat.lt_succ_iff]
  split_ifs with hle
  · rfl
  · exact (coeff_monicLSeries_polyWeight_eq_zero hS hq₀ hψ₀ (by omega)).symm

end PolyLSeries

section RamifiedWeight

variable {F : Type*} [Field F] [Finite F]

/-- Ramified-place character-weight sum identity: for $r \in S$ with $g = \gcd(d, e(r))$ and
$a = d / g$, the sum of $(\chi^a)^j(N(\prod_{q \ne r} q^{e(q)}))^k$ over $1 \le j < g$ equals the
sum of `polyWeight (χ ^ j) (S.filter (¬ d ∣ j * e ·)) e r ^ k` over $1 \le j < d$. -/
theorem sum_Ico_ramified_polyWeight [DecidableEq F] {χ : MulChar F ℂ} {S : Finset F[X]}
    (hS : ∀ q ∈ S, q.Monic ∧ Irreducible q) {e : F[X] → ℕ}
    (he : ∀ q ∈ S, 1 ≤ e q ∧ e q < orderOf χ) {r : F[X]} (hrm : r.Monic)
    (hri : Irreducible r) (hrS : r ∈ S) {k : ℕ} (hk_pos : 0 < k) :
    let d := orderOf χ; let g := Nat.gcd d (e r); let a := d / g
    (∑ j ∈ Ico 1 g, ((χ ^ a) ^ j)
      (Algebra.norm F (AdjoinRoot.mk r (∏ q ∈ S.erase r, q ^ (e q)))) ^ k) =
      ∑ j ∈ Ico 1 d, (polyWeight (χ ^ j) (S.filter fun q ↦ ¬ d ∣ j * e q) e r) ^ k := by
  let _ := Fintype.ofFinite F
  intro d g a
  have hd_pos := orderOf_mulChar_pos χ
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left _ hd_pos
  have hga : g * a = d := Nat.mul_div_cancel' (Nat.gcd_dvd_left d (e r))
  set b := e r / g; have hgb : g * b = e r := Nat.mul_div_cancel' (Nat.gcd_dvd_right d (e r))
  have ha_pos : 0 < a := Nat.div_pos (Nat.le_of_dvd hd_pos (Nat.gcd_dvd_left _ _)) hg_pos
  have hcop_ab : Nat.Coprime a b := Nat.coprime_div_gcd_div_gcd hg_pos (m := d) (n := e r)
  have hzero_nd : (∑ j ∈ (Ico 1 d).filter (fun j ↦ ¬ a ∣ j),
      (polyWeight (χ ^ j) (S.filter fun q ↦ ¬ d ∣ j * e q) e r) ^ k) = 0 :=
    sum_eq_zero fun j hj ↦ by
      have hr_in : r ∈ S.filter fun q ↦ ¬ d ∣ j * e q := mem_filter.mpr ⟨hrS, fun hdvd ↦
        (mem_filter.mp hj).2 <| hcop_ab.dvd_of_dvd_mul_right <|
          (Nat.mul_dvd_mul_iff_left hg_pos).mp <| by
            rwa [← hga, ← hgb, show j * (g * b) = g * (j * b) by ring] at hdvd⟩
      rw [polyWeight_eq_zero_of_mem (χ ^ j) hr_in hri (he r hrS).1, zero_pow hk_pos.ne']
  rw [← sum_filter_add_sum_filter_not (Ico 1 d) (fun j ↦ a ∣ j), hzero_nd, add_zero]
  refine Finset.sum_bij' (fun t _ ↦ t * a) (fun j _ ↦ j / a)
    (fun t ht ↦ mem_filter.mpr ⟨mem_Ico.mpr
      ⟨by have := (mem_Ico.mp ht).1; nlinarith,
       by have := (mem_Ico.mp ht).2; rw [← hga]; nlinarith⟩, dvd_mul_left a t⟩)
    (fun j hj ↦ by
      obtain ⟨hjI, hja⟩ := mem_filter.mp hj; obtain ⟨hj1, hjd⟩ := mem_Ico.mp hjI
      exact mem_Ico.mpr ⟨Nat.div_pos (Nat.le_of_dvd (by omega) hja) ha_pos,
        (Nat.div_lt_iff_lt_mul ha_pos).mpr (hga.symm ▸ hjd)⟩)
    (fun t _ ↦ Nat.mul_div_cancel t ha_pos) (fun j hj ↦ Nat.div_mul_cancel (mem_filter.mp hj).2)
    (fun t _ ↦ by
      have hj_not : r ∉ S.filter fun q ↦ ¬ d ∣ (t * a) * e q := by
        simp only [mem_filter, not_and, not_not]
        exact fun _ ↦ ⟨t * b, by rw [← hga, ← hgb]; ring⟩
      rw [polyWeight_filter_eq_norm_of_not_mem hS (erase_subset r S) hrm hri (notMem_erase r S)
        (fun q hq ↦ mem_erase.mpr ⟨fun heq ↦ hj_not (heq ▸ hq), (mem_filter.mp hq).1⟩),
        ← pow_mul, mul_comm a t])

end RamifiedWeight

end PaperLib.ExponentialSum
