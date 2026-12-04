module

public import Mathlib.Order.Northcott
public import TauCeti.NumberTheory.Height.MahlerMeasure

import PaperLib.NumberTheory.MahlerMeasure.JensenMahlerHeight
import Mathlib.Analysis.Complex.IsIntegral
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.Normal.Basic
import Mathlib.FieldTheory.SplittingField.IsSplittingField
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.NumberTheory.MahlerMeasure

/-!
# Northcott Finiteness, Kronecker's Theorem, Galois Non-Conjugacy, and Low-Degree Mahler Bounds

This module collects the arithmetic foundations underlying the Smyth–Dobrowolski–Lehmer theory of
Mahler measure, proved under standard Lean axioms on top of `Mathlib.NumberTheory.MahlerMeasure`,
`Mathlib.Order.Northcott`, `TauCeti.NumberTheory.Height.MahlerMeasure`, and
`PaperLib.NumberTheory.MahlerMeasure.JensenMahlerHeight`.

## Main results

* **Northcott finiteness**: `PaperLib.Polynomial.finite_int_mahlerMeasure_le`,
  `PaperLib.NumberField.finite_algebraic_mahlerMeasure_le`, and
  `PaperLib.NumberField.northcott_mahlerMeasure_of_degree_le`.
* **Kronecker's theorem**: full equivalences characterizing algebraic integers of Mahler measure
  `1` via roots of unity (`PaperLib.NumberField.kronecker_mahlerMeasure_eq_one_iff`), primitive
  roots of unity (`PaperLib.NumberField.kronecker_mahlerMeasure_eq_one_iff_isPrimitiveRoot`),
  unit-disk conjugates
  (`PaperLib.NumberField.kronecker_mahlerMeasure_eq_one_iff_forall_conjugate_norm_le_one`),
  cyclotomic minimal polynomials
  (`PaperLib.NumberField.kronecker_mahlerMeasure_eq_one_iff_minpoly_eq_cyclotomic`), and monic
  integer polynomials (`PaperLib.Polynomial.kronecker_monic_mahlerMeasure_eq_one_iff`), together
  with strict positivity (`PaperLib.NumberField.one_lt_mahlerMeasure_of_not_rootOfUnity`,
  `PaperLib.NumberField.log_mahlerMeasure_pos_of_not_rootOfUnity`) and the degree-dependent Mahler
  gap (`PaperLib.NumberField.exists_degree_mahlerMeasure_gap`).
* **Galois non-conjugacy of powers**:
  `PaperLib.NumberField.not_pow_eq_pow_of_mem_rootSet_of_not_rootOfUnity` and
  `PaperLib.NumberField.minpoly_pow_ne_of_not_rootOfUnity`, showing that distinct positive powers
  of a nonzero non-cyclotomic algebraic number are never Galois conjugate.
* **Explicit low-degree lower bounds (`d ≤ 2`)**:
  `PaperLib.NumberField.mahlerMeasure_ge_goldenRatio_of_degree_le_two` (`(1 + √5) / 2 ≤ M(α)`)
  and `PaperLib.NumberField.log_mahlerMeasure_ge_two_fifths_of_degree_le_two`
  (`2 / 5 ≤ log M(α)`).

## References

* L. Kronecker, *Zwei Sätze über Gleichungen mit ganzzahligen Coefficienten*, J. Reine Angew.
  Math. 53 (1857), 173–175.
* E. Dobrowolski, *On a question of Lehmer and the number of irreducible factors of a polynomial*,
  Acta Arith. 34 (1979), 391–401.
* E. Bombieri and W. Gubler, *Heights in Diophantine Geometry*, Cambridge University Press, 2006,
  Chapter 1.6.
-/

open scoped Polynomial Real
open Polynomial (X C)

public section

/-! ### Section 1: Northcott finiteness -/

namespace PaperLib.Polynomial

open _root_.Polynomial

/-- **Northcott's theorem for integer polynomials**: for any degree bound `d` and real bound `B`,
only finitely many integer polynomials of degree at most `d` have Mahler measure at most `B`. -/
theorem finite_int_mahlerMeasure_le (d : ℕ) (B : ℝ) :
    {p : ℤ[X] | p.natDegree ≤ d ∧ (p.map (Int.castRingHom ℂ)).mahlerMeasure ≤ B}.Finite := by
  refine (Polynomial.finite_mahlerMeasure_le d B.toNNReal).subset ?_
  rintro p ⟨hd, hB⟩
  exact ⟨hd, hB.trans B.le_coe_toNNReal⟩

end PaperLib.Polynomial

namespace PaperLib.NumberField

/-- **Northcott's theorem for algebraic numbers**: in any field of characteristic zero, only
finitely many algebraic elements have degree at most `d` and Mahler measure at most `B`. -/
theorem finite_algebraic_mahlerMeasure_le (F : Type*) [Field F] [CharZero F] (d : ℕ) (B : ℝ) :
    {α : F | IsAlgebraic ℚ α ∧ (minpoly ℚ α).natDegree ≤ d ∧
      TauCeti.mahlerMeasure α ≤ B}.Finite :=
  TauCeti.finite_setOf_mahlerMeasure_le d B

/-- The Mahler measure satisfies the `Northcott` property on algebraic elements of degree at most
`d` in any characteristic-zero field. -/
theorem northcott_mahlerMeasure_of_degree_le (F : Type*) [Field F] [CharZero F] (d : ℕ) :
    Northcott (fun x : {α : F // IsAlgebraic ℚ α ∧ (minpoly ℚ α).natDegree ≤ d} ↦
      TauCeti.mahlerMeasure x.1) := by
  refine ⟨fun B ↦ ?_⟩
  refine ((finite_algebraic_mahlerMeasure_le F d B).preimage
    Subtype.val_injective.injOn).subset ?_
  rintro ⟨α, hα, hd⟩ hB
  exact ⟨hα, hd, hB⟩

/-! ### Section 2: Kronecker's theorem and the degree-dependent Mahler gap -/

/-- **Kronecker's theorem (root-of-unity form)**: a nonzero algebraic integer has Mahler measure
`1` if and only if it is a root of unity. -/
theorem kronecker_mahlerMeasure_eq_one_iff {F : Type*} [Field F] [CharZero F] {α : F}
    (hα : IsIntegral ℤ α) (h0 : α ≠ 0) :
    TauCeti.mahlerMeasure α = 1 ↔ ∃ n : ℕ, 0 < n ∧ α ^ n = 1 := by
  rw [TauCeti.mahlerMeasure_eq_one_iff hα.tower_top.isAlgebraic]
  simp [h0]

/-- **Kronecker's theorem (primitive-root form)**: a nonzero algebraic integer has Mahler measure
`1` if and only if it is a primitive `n`-th root of unity for some `n > 0`. -/
theorem kronecker_mahlerMeasure_eq_one_iff_isPrimitiveRoot {F : Type*} [Field F] [CharZero F]
    {α : F} (hα : IsIntegral ℤ α) (h0 : α ≠ 0) :
    TauCeti.mahlerMeasure α = 1 ↔ ∃ n : ℕ, 0 < n ∧ IsPrimitiveRoot α n := by
  rw [kronecker_mahlerMeasure_eq_one_iff hα h0]
  constructor
  · rintro ⟨n, hn, hpow⟩
    exact IsPrimitiveRoot.exists_pos hpow hn.ne'
  · rintro ⟨n, hn, hprim⟩
    exact ⟨n, hn, hprim.pow_eq_one⟩

/-- **Kronecker's theorem (unit-disk conjugate form)**: a nonzero algebraic integer has Mahler
measure `1` if and only if every complex conjugate has modulus at most `1`. -/
theorem kronecker_mahlerMeasure_eq_one_iff_forall_conjugate_norm_le_one {F : Type*} [Field F]
    [CharZero F] {α : F} (hα : IsIntegral ℤ α) (h0 : α ≠ 0) :
    TauCeti.mahlerMeasure α = 1 ↔ ∀ z ∈ (minpoly ℚ α).rootSet ℂ, ‖z‖ ≤ 1 := by
  have halg : IsAlgebraic ℚ α := hα.tower_top.isAlgebraic
  have hmin_ne : minpoly ℚ α ≠ 0 := minpoly.ne_zero halg.isIntegral
  have hlc : (TauCeti.primitiveMinpoly α).leadingCoeff = 1 := by
    rw [TauCeti.primitiveMinpoly_eq_minpoly_int hα]
    exact (minpoly.monic hα).leadingCoeff
  constructor
  · intro hM z hz
    obtain ⟨n, hn, hpow⟩ := (kronecker_mahlerMeasure_eq_one_iff hα h0).mp hM
    have hzdvd : minpoly ℚ α ∣ (X ^ n - 1 : ℚ[X]) := by
      refine minpoly.dvd ℚ α ?_
      simp [hpow]
    have hzaeval : Polynomial.aeval z (minpoly ℚ α) = 0 := (Polynomial.mem_rootSet.mp hz).2
    have hzpow : z ^ n = 1 := by
      rcases hzdvd with ⟨q, hq⟩
      have h0' : Polynomial.aeval z (X ^ n - 1 : ℚ[X]) = 0 := by
        rw [hq, map_mul, hzaeval, zero_mul]
      simpa [sub_eq_zero] using h0'
    have hnorm_pow : ‖z‖ ^ n = 1 := by
      rw [← norm_pow, hzpow, norm_one]
    have hnorm : ‖z‖ = 1 := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have : ‖z‖ ^ n < 1 ^ n := pow_lt_pow_left₀ hlt (norm_nonneg z) hn.ne'
        rw [one_pow, hnorm_pow] at this
        exact lt_irrefl _ this
      · have : 1 ^ n < ‖z‖ ^ n := pow_lt_pow_left₀ hgt zero_le_one hn.ne'
        rw [one_pow, hnorm_pow] at this
        exact lt_irrefl _ this
    exact hnorm.le
  · intro hle
    rw [TauCeti.mahlerMeasure_eq_leadingCoeff_mul_prod, hlc, Int.cast_one, one_mul]
    refine Multiset.prod_eq_one ?_
    intro r hr
    rcases Multiset.mem_map.mp hr with ⟨z, hz, rfl⟩
    have hzset : z ∈ (minpoly ℚ α).rootSet ℂ := by
      rw [Polynomial.mem_rootSet]
      exact ⟨hmin_ne, (Polynomial.mem_aroots.mp hz).2⟩
    exact max_eq_left (hle z hzset)

/-- **Kronecker's theorem (cyclotomic minimal polynomial form)**: a nonzero algebraic integer has
Mahler measure `1` if and only if its integer minimal polynomial is a cyclotomic polynomial. -/
theorem kronecker_mahlerMeasure_eq_one_iff_minpoly_eq_cyclotomic {F : Type*} [Field F]
    [CharZero F] {α : F} (hα : IsIntegral ℤ α) (h0 : α ≠ 0) :
    TauCeti.mahlerMeasure α = 1 ↔ ∃ n : ℕ, 0 < n ∧ minpoly ℤ α = Polynomial.cyclotomic n ℤ := by
  constructor
  · intro hM
    obtain ⟨n, hn, hprim⟩ := (kronecker_mahlerMeasure_eq_one_iff_isPrimitiveRoot hα h0).mp hM
    exact ⟨n, hn, (Polynomial.cyclotomic_eq_minpoly hprim hn).symm⟩
  · rintro ⟨n, _, hmin⟩
    rw [PaperLib.NumberField.mahlerMeasure_eq_minpoly_int hα, hmin]
    simpa [← algebraMap_int_eq] using Polynomial.cyclotomic_mahlerMeasure_eq_one (R := ℤ) n

/-- Every nonzero algebraic integer that is not a root of unity has Mahler measure strictly greater
than `1`. -/
theorem one_lt_mahlerMeasure_of_not_rootOfUnity {F : Type*} [Field F] [CharZero F] {α : F}
    (hα : IsIntegral ℤ α) (h0 : α ≠ 0) (hnot : ∀ n : ℕ, 0 < n → α ^ n ≠ 1) :
    1 < TauCeti.mahlerMeasure α := by
  refine lt_of_le_of_ne (TauCeti.one_le_mahlerMeasure α) ?_
  intro hEq
  obtain ⟨n, hn, hpow⟩ := (kronecker_mahlerMeasure_eq_one_iff hα h0).mp hEq.symm
  exact hnot n hn hpow

/-- Every nonzero algebraic integer that is not a root of unity has strictly positive logarithmic
Mahler measure. -/
theorem log_mahlerMeasure_pos_of_not_rootOfUnity {F : Type*} [Field F] [CharZero F] {α : F}
    (hα : IsIntegral ℤ α) (h0 : α ≠ 0) (hnot : ∀ n : ℕ, 0 < n → α ^ n ≠ 1) :
    0 < Real.log (TauCeti.mahlerMeasure α) :=
  Real.log_pos (one_lt_mahlerMeasure_of_not_rootOfUnity hα h0 hnot)

/-- **Degree-dependent Mahler measure gap**: for every degree bound `d`, there is a constant
`c > 1` such that every nonzero non-cyclotomic algebraic integer of degree at most `d` has Mahler
measure at least `c`. -/
theorem exists_degree_mahlerMeasure_gap (F : Type*) [Field F] [CharZero F] (d : ℕ) :
    ∃ c : ℝ, 1 < c ∧ ∀ α : F, IsIntegral ℤ α → α ≠ 0 → (minpoly ℚ α).natDegree ≤ d →
      (∀ n : ℕ, 0 < n → α ^ n ≠ 1) → c ≤ TauCeti.mahlerMeasure α := by
  let S : Set {α : F // IsAlgebraic ℚ α ∧ (minpoly ℚ α).natDegree ≤ d} :=
    {x | IsIntegral ℤ x.1 ∧ x.1 ≠ 0 ∧ ∀ n : ℕ, 0 < n → x.1 ^ n ≠ 1}
  by_cases hS : S.Nonempty
  · have : Northcott (fun x : {α : F // IsAlgebraic ℚ α ∧ (minpoly ℚ α).natDegree ≤ d} ↦
        TauCeti.mahlerMeasure x.1) :=
      northcott_mahlerMeasure_of_degree_le F d
    obtain ⟨a, haS, hmin⟩ := Northcott.exists_min_image
      (h := fun x : {α : F // IsAlgebraic ℚ α ∧ (minpoly ℚ α).natDegree ≤ d} ↦
        TauCeti.mahlerMeasure x.1) S hS
    refine ⟨TauCeti.mahlerMeasure a.1,
      one_lt_mahlerMeasure_of_not_rootOfUnity haS.1 haS.2.1 haS.2.2, ?_⟩
    intro α hα h0 hd hnot
    exact hmin ⟨α, hα.tower_top.isAlgebraic, hd⟩ ⟨hα, h0, hnot⟩
  · refine ⟨2, by norm_num, ?_⟩
    intro α hα h0 hd hnot
    exfalso
    exact hS ⟨⟨α, hα.tower_top.isAlgebraic, hd⟩, hα, h0, hnot⟩

end PaperLib.NumberField

namespace PaperLib.Polynomial

open _root_.Polynomial

/-- **Kronecker's theorem for monic integer polynomials**: a monic integer polynomial with nonzero
constant term has Mahler measure `1` if and only if all of its complex roots are roots of unity. -/
theorem kronecker_monic_mahlerMeasure_eq_one_iff {p : ℤ[X]} (hm : p.Monic) (h0 : p.coeff 0 ≠ 0) :
    (p.map (Int.castRingHom ℂ)).mahlerMeasure = 1 ↔
      ∀ z ∈ p.aroots ℂ, ∃ n : ℕ, 0 < n ∧ z ^ n = 1 := by
  constructor
  · intro hM z hz
    have hz0 : z ≠ 0 := by
      intro hzero
      subst hzero
      have hroot : Polynomial.aeval (0 : ℂ) p = 0 := (Polynomial.mem_aroots.mp hz).2
      have hc0 : p.coeff 0 = 0 := by
        simpa [Polynomial.aeval_def, Polynomial.eval₂_at_zero] using hroot
      exact h0 hc0
    exact Polynomial.pow_eq_one_of_mahlerMeasure_eq_one hM hz0 hz
  · intro hall
    have hmonC : (p.map (Int.castRingHom ℂ)).Monic := hm.map (Int.castRingHom ℂ)
    rw [Polynomial.mahlerMeasure_eq_leadingCoeff_mul_prod_roots, hmonC.leadingCoeff, norm_one,
      one_mul]
    refine Multiset.prod_eq_one ?_
    intro r hr
    rcases Multiset.mem_map.mp hr with ⟨z, hz, rfl⟩
    have hz' : z ∈ p.aroots ℂ := by simpa [Polynomial.aroots_def] using hz
    obtain ⟨n, hn, hpow⟩ := hall z hz'
    have hnorm_pow : ‖z‖ ^ n = 1 := by rw [← norm_pow, hpow, norm_one]
    have hnorm_le : ‖z‖ ≤ 1 := by
      by_contra hgt
      push Not at hgt
      have : 1 ^ n < ‖z‖ ^ n := pow_lt_pow_left₀ hgt zero_le_one hn.ne'
      rw [one_pow, hnorm_pow] at this
      exact lt_irrefl _ this
    exact max_eq_left hnorm_le

end PaperLib.Polynomial

/-! ### Section 3: Galois non-conjugacy of powers of non-cyclotomic algebraic numbers -/

namespace PaperLib.NumberField

/-- Distinct natural-number powers of complex conjugates of a nonzero non-cyclotomic algebraic
number cannot coincide: `z₁ ^ m ≠ z₂ ^ n` whenever `m ≠ n` and `z₁, z₂` are conjugates of `α`. -/
theorem not_pow_eq_pow_of_mem_rootSet_of_not_rootOfUnity {F : Type*} [Field F] [CharZero F]
    {α : F} (hα : IsAlgebraic ℚ α) (h0 : α ≠ 0) (hnot : ∀ n : ℕ, 0 < n → α ^ n ≠ 1)
    {m n : ℕ} (hmn : m ≠ n) {z₁ z₂ : ℂ}
    (hz₁ : z₁ ∈ (minpoly ℚ α).rootSet ℂ) (hz₂ : z₂ ∈ (minpoly ℚ α).rootSet ℂ) :
    z₁ ^ m ≠ z₂ ^ n := by
  classical
  intro hpow
  set p : ℚ[X] := minpoly ℚ α with hp_def
  have hp_irr : Irreducible p := minpoly.irreducible hα.isIntegral
  have hp_mon : p.Monic := minpoly.monic hα.isIntegral
  have hp_splits : (p.map (algebraMap ℚ ℂ)).Splits := IsAlgClosed.splits _
  let L : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ (p.rootSet ℂ)
  have hsplitL : p.IsSplittingField ℚ L :=
    IntermediateField.adjoin_rootSet_isSplittingField hp_splits
  have : FiniteDimensional ℚ L := Polynomial.IsSplittingField.finiteDimensional L p
  have : Normal ℚ L := Normal.of_isSplittingField p
  let w₁ : L := ⟨z₁, IntermediateField.subset_adjoin ℚ (p.rootSet ℂ) hz₁⟩
  let w₂ : L := ⟨z₂, IntermediateField.subset_adjoin ℚ (p.rootSet ℂ) hz₂⟩
  have hw_pow : w₁ ^ m = w₂ ^ n := Subtype.ext hpow
  have hw₁_aeval : Polynomial.aeval w₁ p = 0 := by
    apply Subtype.ext
    change L.val (Polynomial.aeval w₁ p) = 0
    have hmap : L.val (Polynomial.aeval w₁ p) = Polynomial.aeval z₁ p := by
      simpa [w₁] using (Polynomial.aeval_algHom_apply L.val w₁ p).symm
    rw [hmap]
    exact (Polynomial.mem_rootSet.mp hz₁).2
  have hw₂_aeval : Polynomial.aeval w₂ p = 0 := by
    apply Subtype.ext
    change L.val (Polynomial.aeval w₂ p) = 0
    have hmap : L.val (Polynomial.aeval w₂ p) = Polynomial.aeval z₂ p := by
      simpa [w₂] using (Polynomial.aeval_algHom_apply L.val w₂ p).symm
    rw [hmap]
    exact (Polynomial.mem_rootSet.mp hz₂).2
  have hmin_w₂ : minpoly ℚ w₂ = p :=
    (minpoly.eq_of_irreducible_of_monic hp_irr hw₂_aeval hp_mon).symm
  have hw₂_alg : IsAlgebraic ℚ w₂ := ⟨p, hp_mon.ne_zero, hw₂_aeval⟩
  obtain ⟨σ, hσ⟩ : ∃ σ : L ≃ₐ[ℚ] L, σ w₁ = w₂ :=
    minpoly.exists_algEquiv_of_root hw₂_alg (by rw [hmin_w₂]; exact hw₁_aeval)
  -- `Aut(L/ℚ)` is finite since `L/ℚ` is finite-dimensional, so `σ` has positive finite order `r`.
  have hfin : IsOfFinOrder σ := isOfFinOrder_of_finite σ
  set r : ℕ := orderOf σ
  have hr_pos : 0 < r := hfin.orderOf_pos
  have hσr : σ ^ r = 1 := pow_orderOf_eq_one σ
  -- Inductively `w₁ ^ (m ^ k) = (σ ^ k) w₁ ^ (n ^ k)` for all `k`.
  have hind : ∀ k : ℕ, w₁ ^ (m ^ k) = (σ ^ k) w₁ ^ (n ^ k) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      calc w₁ ^ (m ^ (k + 1)) = (w₁ ^ (m ^ k)) ^ m := by rw [pow_succ, pow_mul]
        _ = ((σ ^ k) w₁ ^ (n ^ k)) ^ m := by rw [ih]
        _ = ((σ ^ k) w₁ ^ m) ^ (n ^ k) := by rw [← pow_mul, mul_comm, pow_mul]
        _ = ((σ ^ k) (w₁ ^ m)) ^ (n ^ k) := by rw [map_pow]
        _ = ((σ ^ k) (w₂ ^ n)) ^ (n ^ k) := by rw [hw_pow]
        _ = ((σ ^ k) (σ w₁)) ^ (n ^ (k + 1)) := by
          rw [map_pow, ← hσ, ← pow_mul, ← pow_succ']
        _ = (σ ^ (k + 1)) w₁ ^ (n ^ (k + 1)) := rfl
  have hwr : w₁ ^ (m ^ r) = w₁ ^ (n ^ r) := by
    have h := hind r
    rwa [hσr, AlgEquiv.one_apply] at h
  have hzr : z₁ ^ (m ^ r) = z₁ ^ (n ^ r) := congr_arg Subtype.val hwr
  -- `z₁ ≠ 0` because `α ≠ 0` and `minpoly ℚ α` is irreducible.
  have hz₁_ne : z₁ ≠ 0 := by
    intro hz0
    have haeval0 : Polynomial.aeval (0 : ℂ) p = 0 := hz0 ▸ (Polynomial.mem_rootSet.mp hz₁).2
    have hp0 : p.coeff 0 = 0 := by
      have h : (algebraMap ℚ ℂ) (p.coeff 0) = 0 := by
        simpa [Polynomial.aeval_def, Polynomial.eval₂_at_zero] using haeval0
      exact (algebraMap ℚ ℂ).injective (by simpa using h)
    have hXdvd : (Polynomial.X : ℚ[X]) ∣ p := Polynomial.X_dvd_iff.mpr hp0
    have hpX : p = Polynomial.X := by
      rcases hXdvd with ⟨q, hq⟩
      rcases hp_irr.isUnit_or_isUnit hq with hXu | hqu
      · exact absurd hXu Polynomial.not_isUnit_X
      · have hqdeg : q.natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hqu
        have hqlc : q.leadingCoeff = 1 := by
          have hlc := congr_arg Polynomial.leadingCoeff hq
          rw [hp_mon.leadingCoeff, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_X,
            one_mul] at hlc
          exact hlc.symm
        have hq1 : q = 1 := by
          rw [Polynomial.eq_C_of_natDegree_eq_zero hqdeg]
          have hc0 : q.coeff 0 = 1 := by rw [← hqdeg, ← Polynomial.leadingCoeff, hqlc]
          rw [hc0, map_one]
        rw [hq, hq1, mul_one]
    have hα0 : Polynomial.aeval α (Polynomial.X : ℚ[X]) = 0 := by
      rw [← hpX, hp_def]
      exact minpoly.aeval ℚ α
    exact h0 (by simpa using hα0)
  -- Deduce `z₁ ^ d = 1` for `d = |m ^ r - n ^ r| > 0`, whence `α ^ d = 1`.
  have hexists_pow : ∃ d : ℕ, 0 < d ∧ z₁ ^ d = 1 := by
    rcases lt_or_gt_of_ne hmn with hlt | hgt
    · have hpow_lt : m ^ r < n ^ r := Nat.pow_lt_pow_left hlt hr_pos.ne'
      refine ⟨n ^ r - m ^ r, Nat.sub_pos_of_lt hpow_lt, ?_⟩
      have hmul : z₁ ^ (m ^ r) * z₁ ^ (n ^ r - m ^ r) = z₁ ^ (m ^ r) * 1 := by
        rw [← pow_add, Nat.add_sub_cancel' hpow_lt.le, ← hzr, mul_one]
      exact mul_left_cancel₀ (pow_ne_zero _ hz₁_ne) hmul
    · have hpow_lt : n ^ r < m ^ r := Nat.pow_lt_pow_left hgt hr_pos.ne'
      refine ⟨m ^ r - n ^ r, Nat.sub_pos_of_lt hpow_lt, ?_⟩
      have hmul : z₁ ^ (n ^ r) * z₁ ^ (m ^ r - n ^ r) = z₁ ^ (n ^ r) * 1 := by
        rw [← pow_add, Nat.add_sub_cancel' hpow_lt.le, hzr, mul_one]
      exact mul_left_cancel₀ (pow_ne_zero _ hz₁_ne) hmul
  obtain ⟨d, hd_pos, hzd⟩ := hexists_pow
  have hmin_z₁ : minpoly ℚ z₁ = p :=
    (minpoly.eq_of_irreducible_of_monic hp_irr (Polynomial.mem_rootSet.mp hz₁).2 hp_mon).symm
  have hdvd : p ∣ (X ^ d - 1 : ℚ[X]) := by
    rw [← hmin_z₁]
    exact minpoly.dvd ℚ z₁ (by simp [hzd])
  rcases hdvd with ⟨q, hq⟩
  have hαd : Polynomial.aeval α (X ^ d - 1 : ℚ[X]) = 0 := by
    rw [hq, map_mul, hp_def, minpoly.aeval, zero_mul]
  exact hnot d hd_pos (by simpa [sub_eq_zero] using hαd)

/-- Distinct natural-number powers of a nonzero non-cyclotomic algebraic number have distinct
minimal polynomials over `ℚ`. -/
theorem minpoly_pow_ne_of_not_rootOfUnity {F : Type*} [Field F] [CharZero F] {α : F}
    (hα : IsAlgebraic ℚ α) (h0 : α ≠ 0) (hnot : ∀ n : ℕ, 0 < n → α ^ n ≠ 1)
    {m n : ℕ} (hmn : m ≠ n) :
    minpoly ℚ (α ^ m) ≠ minpoly ℚ (α ^ n) := by
  classical
  intro heq
  set p : ℚ[X] := minpoly ℚ α with hp_def
  let K : IntermediateField ℚ F := IntermediateField.adjoin ℚ ({α} : Set F)
  have : FiniteDimensional ℚ K := IntermediateField.adjoin.finiteDimensional hα.isIntegral
  have : Algebra.IsAlgebraic ℚ K := Algebra.IsAlgebraic.of_finite ℚ K
  let a : K := ⟨α, IntermediateField.mem_adjoin_simple_self ℚ α⟩
  let ψ : K →ₐ[ℚ] ℂ := IsAlgClosed.lift
  let z₁ : ℂ := ψ a
  have ha_aeval : Polynomial.aeval a p = 0 := by
    apply Subtype.ext
    change K.val (Polynomial.aeval a p) = 0
    have hmap : K.val (Polynomial.aeval a p) = Polynomial.aeval α p := by
      simpa [a] using (Polynomial.aeval_algHom_apply K.val a p).symm
    rw [hmap, hp_def]
    exact minpoly.aeval ℚ α
  have hz₁_aeval : Polynomial.aeval z₁ p = 0 := by
    have h := congr_arg ψ ha_aeval
    rw [map_zero, ← Polynomial.aeval_algHom_apply] at h
    exact h
  have hz₁ : z₁ ∈ p.rootSet ℂ := by
    rw [Polynomial.mem_rootSet]
    exact ⟨minpoly.ne_zero hα.isIntegral, hz₁_aeval⟩
  -- Embed into the splitting field `L = ℚ(p.rootSet ℂ)` in `ℂ`.
  have hp_splits : (p.map (algebraMap ℚ ℂ)).Splits := IsAlgClosed.splits _
  let L : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ (p.rootSet ℂ)
  have hsplitL : p.IsSplittingField ℚ L :=
    IntermediateField.adjoin_rootSet_isSplittingField hp_splits
  have : FiniteDimensional ℚ L := Polynomial.IsSplittingField.finiteDimensional L p
  have : Normal ℚ L := Normal.of_isSplittingField p
  let w₁ : L := ⟨z₁, IntermediateField.subset_adjoin ℚ (p.rootSet ℂ) hz₁⟩
  -- Both `w₁ ^ m` and `w₁ ^ n` are roots of `q := minpoly ℚ (α ^ n)`.
  have han_int : IsIntegral ℚ (α ^ n) := hα.isIntegral.pow n
  set q : ℚ[X] := minpoly ℚ (α ^ n) with hq_def
  have hq_irr : Irreducible q := minpoly.irreducible han_int
  have hq_mon : q.Monic := minpoly.monic han_int
  have hwm_aeval : Polynomial.aeval (w₁ ^ m) q = 0 := by
    apply Subtype.ext
    change L.val (Polynomial.aeval (w₁ ^ m) q) = 0
    rw [← Polynomial.aeval_algHom_apply]
    have hpow_val : L.val (w₁ ^ m) = ψ (a ^ m) := by
      rw [map_pow, map_pow]; rfl
    rw [hpow_val, Polynomial.aeval_algHom_apply, ← heq]
    have ham_aeval : Polynomial.aeval (a ^ m) (minpoly ℚ (α ^ m)) = 0 := by
      apply Subtype.ext
      change K.val (Polynomial.aeval (a ^ m) (minpoly ℚ (α ^ m))) = 0
      rw [← Polynomial.aeval_algHom_apply]
      have ha_pow : K.val (a ^ m) = α ^ m := by rw [map_pow]; rfl
      rw [ha_pow]
      exact minpoly.aeval ℚ (α ^ m)
    rw [ham_aeval, map_zero]
  have hwn_aeval : Polynomial.aeval (w₁ ^ n) q = 0 := by
    apply Subtype.ext
    change L.val (Polynomial.aeval (w₁ ^ n) q) = 0
    rw [← Polynomial.aeval_algHom_apply]
    have hpow_val : L.val (w₁ ^ n) = ψ (a ^ n) := by
      rw [map_pow, map_pow]; rfl
    rw [hpow_val, Polynomial.aeval_algHom_apply, hq_def]
    have han_aeval : Polynomial.aeval (a ^ n) (minpoly ℚ (α ^ n)) = 0 := by
      apply Subtype.ext
      change K.val (Polynomial.aeval (a ^ n) (minpoly ℚ (α ^ n))) = 0
      rw [← Polynomial.aeval_algHom_apply]
      have ha_pow : K.val (a ^ n) = α ^ n := by rw [map_pow]; rfl
      rw [ha_pow]
      exact minpoly.aeval ℚ (α ^ n)
    rw [han_aeval, map_zero]
  have hmin_wm : minpoly ℚ (w₁ ^ m) = q :=
    (minpoly.eq_of_irreducible_of_monic hq_irr hwm_aeval hq_mon).symm
  have hwm_alg : IsAlgebraic ℚ (w₁ ^ m) := ⟨q, hq_mon.ne_zero, hwm_aeval⟩
  obtain ⟨τ, hτ⟩ : ∃ τ : L ≃ₐ[ℚ] L, τ (w₁ ^ n) = w₁ ^ m :=
    minpoly.exists_algEquiv_of_root hwm_alg (by rw [hmin_wm]; exact hwn_aeval)
  let z₂ : ℂ := (τ w₁ : ℂ)
  have hw₁_aeval : Polynomial.aeval w₁ p = 0 := by
    apply Subtype.ext
    change L.val (Polynomial.aeval w₁ p) = 0
    rw [← Polynomial.aeval_algHom_apply]
    exact hz₁_aeval
  have hz₂_aeval : Polynomial.aeval z₂ p = 0 := by
    have h1 : Polynomial.aeval (τ w₁) p = 0 := by
      have h' : Polynomial.aeval (τ.toAlgHom w₁) p = τ.toAlgHom (Polynomial.aeval w₁ p) :=
        Polynomial.aeval_algHom_apply τ.toAlgHom w₁ p
      simpa [hw₁_aeval] using h'
    have h2 : L.val (Polynomial.aeval (τ w₁) p) = 0 := by rw [h1, map_zero]
    rwa [← Polynomial.aeval_algHom_apply] at h2
  have hz₂ : z₂ ∈ p.rootSet ℂ := by
    rw [Polynomial.mem_rootSet]
    exact ⟨minpoly.ne_zero hα.isIntegral, hz₂_aeval⟩
  have hpow_eq : z₁ ^ m = z₂ ^ n := by
    have h : (τ w₁) ^ n = w₁ ^ m := by rw [← map_pow, hτ]
    exact (congr_arg Subtype.val h).symm
  exact not_pow_eq_pow_of_mem_rootSet_of_not_rootOfUnity hα h0 hnot hmn hz₁ hz₂ hpow_eq

/-! ### Section 4: Explicit low-degree Mahler measure bounds (`d ≤ 2`) -/

/-- Any complex root `z` of a monic complex polynomial `p` satisfies `‖z‖ ≤ p.mahlerMeasure`. -/
private theorem norm_le_mahlerMeasure_of_isRoot {p : ℂ[X]} (hm : p.Monic) {z : ℂ}
    (hz : p.eval z = 0) : ‖z‖ ≤ p.mahlerMeasure := by
  rw [Polynomial.mahlerMeasure_eq_leadingCoeff_mul_prod_roots, hm.leadingCoeff, norm_one, one_mul]
  have hmem : z ∈ p.roots := (Polynomial.mem_roots hm.ne_zero).mpr hz
  calc ‖z‖ ≤ max 1 ‖z‖ := le_max_right 1 ‖z‖
    _ ≤ (p.roots.map fun a : ℂ ↦ max 1 ‖a‖).prod :=
      Multiset.mem_le_prod_of_one_le (fun a ↦ le_max_left 1 ‖a‖) hmem

/-- The golden ratio `(1 + √5) / 2` is strictly less than `2`. -/
private theorem goldenRatio_le_two : (1 + √(5 : ℝ)) / 2 ≤ 2 := by
  have hsqrt : √(5 : ℝ) ≤ 3 := by
    rw [Real.sqrt_le_left (by norm_num)]
    norm_num
  linarith

/-- For a monic quadratic `p = X^2 + b X + c ∈ ℤ[X]` with Mahler measure strictly greater than `1`,
its Mahler measure is at least the golden ratio `(1 + √5) / 2`. -/
private theorem mahlerMeasure_quadratic_ge_goldenRatio {b c : ℤ}
    (hgt : 1 < ((X ^ 2 + C b * X + C c : ℤ[X]).map (Int.castRingHom ℂ)).mahlerMeasure) :
    (1 + √(5 : ℝ)) / 2 ≤
      ((X ^ 2 + C b * X + C c : ℤ[X]).map (Int.castRingHom ℂ)).mahlerMeasure := by
  set p : ℤ[X] := X ^ 2 + C b * X + C c
  set pC : ℂ[X] := p.map (Int.castRingHom ℂ)
  have hpC_eq : pC = X ^ 2 + C (b : ℂ) * X + C (c : ℂ) := by
    simp [pC, p]
  have hpC_mon : pC.Monic := by
    rw [hpC_eq]
    have hdeg : (C (b : ℂ) * X + C (c : ℂ)).degree < (X ^ 2 : ℂ[X]).degree := by
      have h1 : (C (b : ℂ) * X).degree ≤ 1 := by
        calc (C (b : ℂ) * X).degree ≤ (C (b : ℂ)).degree + X.degree := Polynomial.degree_mul_le _ _
          _ ≤ 0 + 1 := add_le_add Polynomial.degree_C_le (by simp)
          _ = 1 := zero_add 1
      have h2 : (C (c : ℂ)).degree ≤ 0 := Polynomial.degree_C_le
      have h3 : (C (b : ℂ) * X + C (c : ℂ)).degree ≤ 1 :=
        (Polynomial.degree_add_le _ _).trans (max_le h1 (h2.trans (by norm_num)))
      rw [Polynomial.degree_X_pow]
      exact lt_of_le_of_lt h3 (by norm_num)
    simpa [add_assoc] using (Polynomial.monic_X_pow 2).add_of_left hdeg
  have hc0 : (|(c : ℝ)|) ≤ pC.mahlerMeasure := by
    have h := PaperLib.Polynomial.abs_coeff_zero_le_mahlerMeasure_int p
    have hp0 : p.coeff 0 = c := by simp [p]
    rwa [hp0] at h
  by_cases hc2 : 2 ≤ |c|
  · have h2 : (2 : ℝ) ≤ (|(c : ℝ)|) := by exact_mod_cast hc2
    exact goldenRatio_le_two.trans (h2.trans hc0)
  · -- Remaining cases: `c ∈ {-1, 0, 1}`.
    have hc_cases : c = -1 ∨ c = 0 ∨ c = 1 := by
      have hlt : |c| < 2 := by omega
      rcases abs_lt.mp hlt with ⟨h1, h2⟩
      omega
    rcases hc_cases with rfl | rfl | rfl
    · -- Case `c = -1`: `X^2 + b X - 1`.
      by_cases hb0 : b = 0
      · subst hb0
        have hfac : pC = (X - C (1 : ℂ)) * (X - C (-1 : ℂ)) := by
          rw [hpC_eq]
          simp only [Int.cast_zero, map_zero, zero_mul, add_zero, Int.cast_neg, Int.cast_one,
            map_neg, map_one]
          ring
        have hM1 : pC.mahlerMeasure = 1 := by
          rw [hfac, Polynomial.mahlerMeasure_mul, Polynomial.mahlerMeasure_X_sub_C,
            Polynomial.mahlerMeasure_X_sub_C]
          norm_num
        linarith
      · have hb_abs : (1 : ℝ) ≤ |(b : ℝ)| := by
          have : (1 : ℤ) ≤ |b| := Int.one_le_abs hb0
          exact_mod_cast this
        have hdisc_nonneg : (0 : ℝ) ≤ (b : ℝ) ^ 2 + 4 := by positivity
        let s : ℝ := if 0 ≤ b then -(((b : ℝ) + √((b : ℝ) ^ 2 + 4)) / 2)
          else (-(b : ℝ) + √((b : ℝ) ^ 2 + 4)) / 2
        have hs_root_real : s ^ 2 + (b : ℝ) * s + (-1 : ℝ) = 0 := by
          have hsq : √((b : ℝ) ^ 2 + 4) ^ 2 = (b : ℝ) ^ 2 + 4 := Real.sq_sqrt hdisc_nonneg
          by_cases hb : 0 ≤ b
          · simp only [s, hb, ↓reduceIte]
            nlinarith [hsq]
          · simp only [s, hb, ↓reduceIte]
            nlinarith [hsq]
        have hs_root : pC.eval (s : ℂ) = 0 := by
          rw [hpC_eq]
          simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
            Polynomial.eval_X, Polynomial.eval_C, Int.cast_neg, Int.cast_one]
          exact_mod_cast hs_root_real
        have hs_norm : (1 + √(5 : ℝ)) / 2 ≤ ‖(s : ℂ)‖ := by
          rw [Complex.norm_real, Real.norm_eq_abs]
          have h5 : √(5 : ℝ) ≤ √((b : ℝ) ^ 2 + 4) := by
            refine Real.sqrt_le_sqrt ?_
            have hb_sq : (1 : ℝ) ≤ (b : ℝ) ^ 2 := by nlinarith [sq_abs (b : ℝ)]
            linarith
          have habs_s : |s| = (|(b : ℝ)| + √((b : ℝ) ^ 2 + 4)) / 2 := by
            by_cases hb : 0 ≤ b
            · have hbR : (0 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
              simp only [s, hb, ↓reduceIte, abs_neg, abs_of_nonneg hbR]
              exact abs_of_nonneg (by positivity)
            · have hbR : (b : ℝ) < 0 := by exact_mod_cast (not_le.mp hb)
              simp only [s, hb, ↓reduceIte, abs_of_neg hbR]
              exact abs_of_nonneg (by linarith [Real.sqrt_nonneg ((b : ℝ) ^ 2 + 4)])
          rw [habs_s]
          linarith
        exact hs_norm.trans (norm_le_mahlerMeasure_of_isRoot hpC_mon hs_root)
    · -- Case `c = 0`: `X^2 + b X = X * (X + b)`.
      have hfac : pC = X * (X - C (-(b : ℂ))) := by
        rw [hpC_eq]
        simp only [Int.cast_zero, map_zero, add_zero, map_neg, sub_neg_eq_add]
        ring
      have hX : (X : ℂ[X]).mahlerMeasure = 1 := by
        simpa using Polynomial.mahlerMeasure_X_sub_C (0 : ℂ)
      have hM : pC.mahlerMeasure = max 1 |(b : ℝ)| := by
        rw [hfac, Polynomial.mahlerMeasure_mul, hX, one_mul, Polynomial.mahlerMeasure_X_sub_C,
          norm_neg, Complex.norm_intCast]
      have hb2 : 2 ≤ |b| := by
        by_contra hlt
        have hb1 : |(b : ℝ)| ≤ 1 := by
          have : |b| ≤ 1 := by omega
          exact_mod_cast this
        rw [hM, max_eq_left hb1] at hgt
        exact lt_irrefl _ hgt
      have h2 : (2 : ℝ) ≤ |(b : ℝ)| := by exact_mod_cast hb2
      rw [hM]
      exact goldenRatio_le_two.trans (h2.trans (le_max_right 1 _))
    · -- Case `c = 1`: `X^2 + b X + 1`.
      by_cases hb2 : |b| ≤ 2
      · -- `b^2 ≤ 4`: both roots lie on the unit circle, so `M(p) = 1`.
        have hdisc_nonneg : (0 : ℝ) ≤ 4 - (b : ℝ) ^ 2 := by
          have h1 : |(b : ℝ)| ≤ 2 := by exact_mod_cast hb2
          nlinarith [sq_abs (b : ℝ), abs_nonneg (b : ℝ)]
        let u : ℝ := -(b : ℝ) / 2
        let v : ℝ := √(4 - (b : ℝ) ^ 2) / 2
        let z₁ : ℂ := ⟨u, v⟩
        let z₂ : ℂ := ⟨u, -v⟩
        have huv : u ^ 2 + v ^ 2 = 1 := by
          have hsq : √(4 - (b : ℝ) ^ 2) ^ 2 = 4 - (b : ℝ) ^ 2 := Real.sq_sqrt hdisc_nonneg
          dsimp [u, v]
          nlinarith [hsq]
        have hz₁_norm : ‖z₁‖ = 1 := by
          rw [Complex.norm_def, Complex.normSq_apply]
          change √(u * u + v * v) = 1
          rw [← sq, ← sq, huv, Real.sqrt_one]
        have hz₂_norm : ‖z₂‖ = 1 := by
          rw [Complex.norm_def, Complex.normSq_apply]
          change √(u * u + -v * -v) = 1
          rw [neg_mul_neg, ← sq, ← sq, huv, Real.sqrt_one]
        have hsum : z₁ + z₂ = -(b : ℂ) := by
          apply Complex.ext
          · simp [z₁, z₂, u]
          · simp [z₁, z₂]
        have hprod : z₁ * z₂ = 1 := by
          apply Complex.ext
          · simp only [Complex.mul_re, Complex.one_re, z₁, z₂]
            nlinarith [huv]
          · simp only [Complex.mul_im, Complex.one_im, z₁, z₂]
            ring
        have hfac : pC = (X - C z₁) * (X - C z₂) := by
          rw [hpC_eq]
          have h1 : (X - C z₁) * (X - C z₂) = X ^ 2 - C (z₁ + z₂) * X + C (z₁ * z₂) := by
            simp only [map_add, map_mul]
            ring
          rw [h1, hsum, hprod, map_neg, Int.cast_one, map_one]
          ring
        have hM1 : pC.mahlerMeasure = 1 := by
          rw [hfac, Polynomial.mahlerMeasure_mul, Polynomial.mahlerMeasure_X_sub_C,
            Polynomial.mahlerMeasure_X_sub_C, hz₁_norm, hz₂_norm]
          norm_num
        linarith
      · -- `|b| ≥ 3`: real root of magnitude `(|b| + √(b^2 - 4)) / 2 ≥ (3 + √5) / 2 > (1 + √5) / 2`.
        have hb3 : (3 : ℝ) ≤ |(b : ℝ)| := by
          have : (3 : ℤ) ≤ |b| := by omega
          exact_mod_cast this
        have hdisc_nonneg : (0 : ℝ) ≤ (b : ℝ) ^ 2 - 4 := by
          nlinarith [sq_abs (b : ℝ)]
        let s : ℝ := if 0 ≤ b then -(((b : ℝ) + √((b : ℝ) ^ 2 - 4)) / 2)
          else (-(b : ℝ) + √((b : ℝ) ^ 2 - 4)) / 2
        have hs_root_real : s ^ 2 + (b : ℝ) * s + 1 = 0 := by
          have hsq : √((b : ℝ) ^ 2 - 4) ^ 2 = (b : ℝ) ^ 2 - 4 := Real.sq_sqrt hdisc_nonneg
          by_cases hb : 0 ≤ b
          · simp only [s, hb, ↓reduceIte]
            nlinarith [hsq]
          · simp only [s, hb, ↓reduceIte]
            nlinarith [hsq]
        have hs_root : pC.eval (s : ℂ) = 0 := by
          rw [hpC_eq]
          simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
            Polynomial.eval_X, Polynomial.eval_C, Int.cast_one]
          exact_mod_cast hs_root_real
        have hs_norm : (1 + √(5 : ℝ)) / 2 ≤ ‖(s : ℂ)‖ := by
          rw [Complex.norm_real, Real.norm_eq_abs]
          have h5 : √(5 : ℝ) ≤ √((b : ℝ) ^ 2 - 4) := by
            refine Real.sqrt_le_sqrt ?_
            nlinarith [sq_abs (b : ℝ)]
          have habs_s : |s| = (|(b : ℝ)| + √((b : ℝ) ^ 2 - 4)) / 2 := by
            by_cases hb : 0 ≤ b
            · have hbR : (0 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
              simp only [s, hb, ↓reduceIte, abs_neg, abs_of_nonneg hbR]
              exact abs_of_nonneg (by positivity)
            · have hbR : (b : ℝ) < 0 := by exact_mod_cast (not_le.mp hb)
              simp only [s, hb, ↓reduceIte, abs_of_neg hbR]
              exact abs_of_nonneg (by linarith [Real.sqrt_nonneg ((b : ℝ) ^ 2 - 4)])
          rw [habs_s]
          linarith
        exact hs_norm.trans (norm_le_mahlerMeasure_of_isRoot hpC_mon hs_root)

/-- Every nonzero non-cyclotomic algebraic integer of degree at most `2` has Mahler measure at
least the golden ratio `(1 + √5) / 2`. -/
theorem mahlerMeasure_ge_goldenRatio_of_degree_le_two {F : Type*} [Field F] [CharZero F] {α : F}
    (hα : IsIntegral ℤ α) (h0 : α ≠ 0) (hnot : ∀ n : ℕ, 0 < n → α ^ n ≠ 1)
    (hd : (minpoly ℚ α).natDegree ≤ 2) :
    (1 + √(5 : ℝ)) / 2 ≤ TauCeti.mahlerMeasure α := by
  have hgt : 1 < TauCeti.mahlerMeasure α :=
    one_lt_mahlerMeasure_of_not_rootOfUnity hα h0 hnot
  set p : ℤ[X] := minpoly ℤ α with hp_def
  have hM_eq : TauCeti.mahlerMeasure α = (p.map (Int.castRingHom ℂ)).mahlerMeasure :=
    PaperLib.NumberField.mahlerMeasure_eq_minpoly_int hα
  have hp_mon : p.Monic := minpoly.monic hα
  have hp_deg_eq : p.natDegree = (minpoly ℚ α).natDegree := by
    rw [hp_def, ← Polynomial.natDegree_map_eq_of_injective (FaithfulSMul.algebraMap_injective ℤ ℚ),
      minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hα]
  have hp_deg_pos : 0 < p.natDegree := minpoly.natDegree_pos hα
  have hp_deg_le : p.natDegree ≤ 2 := hp_deg_eq ▸ hd
  have hdeg_cases : p.natDegree = 1 ∨ p.natDegree = 2 := by omega
  rcases hdeg_cases with h1 | h2
  · -- Degree `1`: `p = X + C c` with `|c| ≥ 2`.
    set c : ℤ := p.coeff 0
    have hp_eq : p = X + C c := by
      ext k
      match k with
      | 0 => simp only [Polynomial.coeff_add, Polynomial.coeff_X_zero, Polynomial.coeff_C_zero,
          zero_add, c]
      | 1 =>
        have hlc : p.coeff 1 = 1 := by rw [← h1]; exact hp_mon.leadingCoeff
        simp only [Polynomial.coeff_add, Polynomial.coeff_X_one, Polynomial.coeff_C_succ,
          add_zero, hlc]
      | k + 2 =>
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
        simp only [Polynomial.coeff_add, Polynomial.coeff_X, Polynomial.coeff_C_succ, add_zero]
        simp
    have hM1 : TauCeti.mahlerMeasure α = max 1 |(c : ℝ)| := by
      rw [hM_eq, hp_eq]
      have hmap : (X + C c : ℤ[X]).map (Int.castRingHom ℂ) = X - C (-(c : ℂ)) := by
        simp [sub_neg_eq_add]
      rw [hmap, Polynomial.mahlerMeasure_X_sub_C, norm_neg, Complex.norm_intCast]
    have hc2 : 2 ≤ |c| := by
      by_contra hlt
      have hc1 : |(c : ℝ)| ≤ 1 := by
        have : |c| ≤ 1 := by omega
        exact_mod_cast this
      rw [hM1, max_eq_left hc1] at hgt
      exact lt_irrefl _ hgt
    have h2R : (2 : ℝ) ≤ |(c : ℝ)| := by exact_mod_cast hc2
    rw [hM1]
    exact goldenRatio_le_two.trans (h2R.trans (le_max_right 1 _))
  · -- Degree `2`: `p = X^2 + C b * X + C c`.
    set b : ℤ := p.coeff 1
    set c : ℤ := p.coeff 0
    have hp_eq : p = X ^ 2 + C b * X + C c := by
      ext k
      match k with
      | 0 =>
        simp only [Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_C_mul_X,
          Polynomial.coeff_C_zero, c]
        simp
      | 1 =>
        simp only [Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_C_mul_X,
          Polynomial.coeff_C_succ, add_zero, b]
        simp
      | 2 =>
        have hlc : p.coeff 2 = 1 := by rw [← h2]; exact hp_mon.leadingCoeff
        simp only [Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_C_mul_X,
          Polynomial.coeff_C_succ, add_zero, hlc]
        simp
      | k + 3 =>
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
        simp only [Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_C_mul_X,
          Polynomial.coeff_C_succ, add_zero]
        simp
    rw [hM_eq, hp_eq] at hgt ⊢
    exact mahlerMeasure_quadratic_ge_goldenRatio hgt

/-- Every nonzero non-cyclotomic algebraic integer of degree at most `2` satisfies
`2 / 5 ≤ log M(α)`. -/
theorem log_mahlerMeasure_ge_two_fifths_of_degree_le_two {F : Type*} [Field F] [CharZero F]
    {α : F} (hα : IsIntegral ℤ α) (h0 : α ≠ 0) (hnot : ∀ n : ℕ, 0 < n → α ^ n ≠ 1)
    (hd : (minpoly ℚ α).natDegree ≤ 2) :
    (2 : ℝ) / 5 ≤ Real.log (TauCeti.mahlerMeasure α) := by
  have hexp_inv : (4 : ℝ) / 5 ≤ (Real.exp ((1 : ℝ) / 5))⁻¹ := by
    rw [← Real.exp_neg]
    linarith [Real.add_one_le_exp (-(1 : ℝ) / 5)]
  have hexp1 : Real.exp ((1 : ℝ) / 5) ≤ (5 : ℝ) / 4 := by
    have hpos : 0 < Real.exp ((1 : ℝ) / 5) := Real.exp_pos _
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 4)]
    have h := mul_le_mul_of_nonneg_left hexp_inv hpos.le
    rw [mul_inv_cancel₀ hpos.ne'] at h
    linarith
  have hexp2 : Real.exp ((2 : ℝ) / 5) ≤ (25 : ℝ) / 16 := by
    have hsplit : (2 : ℝ) / 5 = (1 : ℝ) / 5 + (1 : ℝ) / 5 := by ring
    rw [hsplit, Real.exp_add]
    have hpos : 0 ≤ Real.exp ((1 : ℝ) / 5) := (Real.exp_pos _).le
    nlinarith [hexp1, hpos]
  have hphi : (25 : ℝ) / 16 ≤ (1 + √(5 : ℝ)) / 2 := by
    have hsqrt : (17 : ℝ) / 8 ≤ √(5 : ℝ) := by
      rw [Real.le_sqrt (by norm_num) (by norm_num)]
      norm_num
    linarith
  have hM_ge : Real.exp ((2 : ℝ) / 5) ≤ TauCeti.mahlerMeasure α :=
    hexp2.trans (hphi.trans (mahlerMeasure_ge_goldenRatio_of_degree_le_two hα h0 hnot hd))
  calc (2 : ℝ) / 5 = Real.log (Real.exp ((2 : ℝ) / 5)) := (Real.log_exp _).symm
    _ ≤ Real.log (TauCeti.mahlerMeasure α) :=
      Real.log_le_log (Real.exp_pos _) hM_ge

/-! ### Section 5: Non-vacuity sanity witnesses -/

/-- The imaginary unit `i` is a `4`-th root of unity and has Mahler measure `1`. -/
theorem mahlerMeasure_complex_I : TauCeti.mahlerMeasure Complex.I = 1 :=
  (TauCeti.mahlerMeasure_eq_one_iff (Complex.isIntegral_I ℚ).isAlgebraic).mpr
    (Or.inr ⟨4, by norm_num, Complex.I_pow_four⟩)

/-- The integer `2` in `ℂ` has Mahler measure strictly greater than `1`. -/
theorem mahlerMeasure_two_gt_one : 1 < TauCeti.mahlerMeasure (2 : ℂ) := by
  have h : (2 : ℂ) = ((2 : ℚ) : ℂ) := by norm_num
  rw [h, TauCeti.mahlerMeasure_ratCast]
  norm_num

end PaperLib.NumberField
