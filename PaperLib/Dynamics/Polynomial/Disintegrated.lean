/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Dynamics.Polynomial.Chebyshev

import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-!
# Disintegrated Polynomials, Semi-Conjugacy, and Minimal Common Iterates

This module develops disintegrated polynomials (`PaperLib.Polynomial.IsDisintegrated`) and
positive iterates of disintegrated polynomials (`PaperLib.Polynomial.IsIterateOfDisintegrated`),
polynomial semi-conjugacy (`PaperLib.Polynomial.IsSemiConjugate`), common iterates
(`PaperLib.Polynomial.HasCommonIterate`) and common semi-conjugacy of iterates
(`PaperLib.Polynomial.IteratesSemiConjugateToCommon`), and minimal common-iterate representatives
and degrees (`PaperLib.Polynomial.minCommonIterateDeg`,
`PaperLib.Polynomial.IsMinimalCommonIterate`), together with standard Lean axioms positive and
negative benchmark witnesses (including $X^2 + 1$, $X^3 + X$, $-X^3 - X$, $X^7 + X^3$,
non-semi-conjugacy of $X^2$ and $X^2 + 1$, and commuting monomials $X^2, X^3$ sharing no iterate).

## Main declarations
- `PaperLib.Polynomial.polyIterate_X`, `PaperLib.Polynomial.comp_polyIterate_comm`,
  `PaperLib.Polynomial.polyIterate_comp_comm`, `PaperLib.Polynomial.leadingCoeff_polyIterate`,
  `PaperLib.Polynomial.polyIterate_X_pow`, `PaperLib.Polynomial.polyIterate_chebyshev_C`,
  `PaperLib.Polynomial.monic_chebyshev_C`, `PaperLib.Polynomial.natDegree_chebyshev_C`,
  `PaperLib.Polynomial.leadingCoeff_chebyshev_C`, `PaperLib.Polynomial.chebyshev_C_comp_neg_X`:
  iterates of monomials and monic Chebyshev polynomials $C_d$, monicity, natural degree, and
  parity.
- `PaperLib.Polynomial.IsDisintegrated`, `PaperLib.Polynomial.IsIterateOfDisintegrated`:
  disintegrated polynomials ($\deg f \ge 2$ and not linearly conjugate to $X^d$ or $\pm C_d$),
  linear-conjugacy invariance, descent from positive iterates, and explicit positive/negative
  witnesses.
- `PaperLib.Polynomial.IsSemiConjugate`, `PaperLib.Polynomial.HasCommonIterate`,
  `PaperLib.Polynomial.IteratesSemiConjugateToCommon`: semi-conjugacy, common iterates, and common
  semi-conjugacy of positive iterates, with non-semi-conjugacy witness $X^2$ vs $X^2 + 1$ and
  non-disintegrated Ritt sharpness witness `PaperLib.Polynomial.not_hasCommonIterate_X_sq_X_cube`.
- `PaperLib.Polynomial.minCommonIterateDeg`, `PaperLib.Polynomial.IsMinimalCommonIterate`,
  `PaperLib.Polynomial.exists_isMinimalCommonIterate`: minimal degree $\delta(f) \ge 2$ among
  nonlinear polynomials sharing a common iterate with $f$.
-/

public section

namespace PaperLib.Polynomial

open _root_.Polynomial

section ChebyshevAndIterateHelpers

variable {R K : Type*}

/-- Iterating the identity polynomial $X \in R[X]$ any number of times returns $X$. -/
@[simp] theorem polyIterate_X [Semiring R] (n : ℕ) : (X : R[X]).polyIterate n = X := by
  induction n with
  | zero => rfl
  | succ n ih => rw [polyIterate_succ, ih, comp_X]

/-- Composing $f$ on the left or right with any iterate $f^{[n]}$ commutes over a commutative
semiring. -/
theorem comp_polyIterate_comm [CommSemiring R] (f : R[X]) (n : ℕ) :
    f.comp (f.polyIterate n) = (f.polyIterate n).comp f := by
  rw [← polyIterate_succ, polyIterate_succ_right]

/-- If $f$ and $g$ commute under composition over a commutative semiring, then $f^{[n]}$ commutes
with $g$ for every $n \in \mathbb{N}$. -/
theorem polyIterate_comp_comm [CommSemiring R] {f g : R[X]} (h : f.comp g = g.comp f) (n : ℕ) :
    (f.polyIterate n).comp g = g.comp (f.polyIterate n) := by
  induction n with
  | zero => simp only [polyIterate_zero, X_comp, comp_X]
  | succ n ih => rw [polyIterate_succ, comp_assoc, ih, ← comp_assoc, h, comp_assoc]

/-- Leading coefficient formula for polynomial iterates $f^{[n]}$ over a nontrivial domain. -/
theorem leadingCoeff_polyIterate [CommSemiring R] [NoZeroDivisors R] [Nontrivial R]
    (f : R[X]) (n : ℕ) :
    (f.polyIterate n).leadingCoeff =
      f.leadingCoeff ^ (∑ i ∈ Finset.range n, f.natDegree ^ i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    by_cases hf : f.natDegree = 0
    · have hC : f = C (f.coeff 0) := eq_C_of_natDegree_eq_zero hf
      have hiter : f.polyIterate (n + 1) = f := by
        rw [polyIterate_succ]
        conv_lhs => rw [hC]
        rw [C_comp, ← hC]
      have hsum : ∑ i ∈ Finset.range (n + 1), f.natDegree ^ i = 1 := by
        rw [hf, Finset.sum_range_succ', pow_zero]
        simp [zero_pow (Nat.succ_ne_zero _)]
      rw [hiter, hsum, pow_one]
    · have hne : (f.polyIterate n).natDegree ≠ 0 := by
        rw [natDegree_polyIterate]
        exact pow_ne_zero n hf
      rw [polyIterate_succ, leadingCoeff_comp hne, ih, ← pow_mul, ← pow_succ']
      congr 1
      rw [Finset.sum_range_succ', pow_zero, Finset.sum_mul]
      exact congrArg (· + 1) (Finset.sum_congr rfl fun k _ ↦ (pow_succ f.natDegree k).symm)

/-- Iterating $X^d \in R[X]$ $n$ times over a commutative semiring gives $X^{d^n}$. -/
@[simp] theorem polyIterate_X_pow [CommSemiring R] (d n : ℕ) :
    (X ^ d : R[X]).polyIterate n = X ^ (d ^ n) := by
  induction n with
  | zero => simp
  | succ n ih => rw [polyIterate_succ, ih, X_pow_comp, ← pow_mul, ← pow_succ]

/-- Iterating the monic Chebyshev polynomial $C_d \in R[X]$ $n$ times over a commutative ring gives
$C_{d^n}$. -/
@[simp] theorem polyIterate_chebyshev_C [CommRing R] (d n : ℕ) :
    (Chebyshev.C R d).polyIterate n = Chebyshev.C R (d ^ n : ℕ) := by
  induction n with
  | zero => simp
  | succ n ih => rw [polyIterate_succ, ih, ← Chebyshev.C_mul, ← Nat.cast_mul, ← pow_succ']

private lemma degree_and_monic_chebyshev_C_int (d : ℕ) :
    (Chebyshev.C ℤ d).degree = (d : WithBot ℕ) ∧ (1 ≤ d → (Chebyshev.C ℤ d).Monic) := by
  induction d using Nat.twoStepInduction with
  | zero =>
    refine ⟨?_, fun h ↦ by omega⟩
    rw [Nat.cast_zero, Chebyshev.C_zero, show (2 : ℤ[X]) = C 2 from rfl,
      degree_C (by decide : (2 : ℤ) ≠ 0)]
    rfl
  | one => exact ⟨by simp, fun _ ↦ by simp [monic_X]⟩
  | more d ih0 ih1 =>
    have hXdeg : (X * Chebyshev.C ℤ (d + 1 : ℕ)).degree = ((d + 2 : ℕ) : WithBot ℕ) := by
      rw [degree_mul, degree_X, ih1.1]
      norm_cast
      omega
    have hlt : (Chebyshev.C ℤ d).degree < (X * Chebyshev.C ℤ (d + 1 : ℕ)).degree := by
      rw [ih0.1, hXdeg]
      exact_mod_cast (by omega : d < d + 2)
    rw [show ((d + 2 : ℕ) : ℤ) = (d : ℤ) + 2 by push_cast; rfl, Chebyshev.C_add_two,
      show (d : ℤ) + 1 = ((d + 1 : ℕ) : ℤ) by push_cast; rfl]
    exact ⟨by rw [degree_sub_eq_left_of_degree_lt hlt, hXdeg],
      fun _ ↦ (monic_X.mul (ih1.2 (Nat.succ_pos d))).sub_of_left hlt⟩

/-- For $d \ge 1$, the rescaled Chebyshev polynomial $C_d \in R[X]$ over a commutative ring $R$ is
monic. -/
@[simp] theorem monic_chebyshev_C [CommRing R] {d : ℕ} (hd : 1 ≤ d) :
    (Chebyshev.C R d).Monic := by
  rw [← Chebyshev.map_C (Int.castRingHom R)]
  exact ((degree_and_monic_chebyshev_C_int d).2 hd).map (Int.castRingHom R)

/-- For $d \ge 1$ over a nontrivial commutative ring $R$, $\mathrm{natDegree}(C_d) = d$. -/
@[simp] theorem natDegree_chebyshev_C [CommRing R] [Nontrivial R] {d : ℕ} (hd : 1 ≤ d) :
    (Chebyshev.C R d).natDegree = d := by
  have hint := degree_and_monic_chebyshev_C_int d
  rw [← Chebyshev.map_C (Int.castRingHom R), (hint.2 hd).natDegree_map]
  exact natDegree_eq_of_degree_eq_some hint.1

/-- For $d \ge 1$, the leading coefficient of $C_d \in R[X]$ over a commutative ring $R$ is $1$. -/
theorem leadingCoeff_chebyshev_C [CommRing R] {d : ℕ} (hd : 1 ≤ d) :
    (Chebyshev.C R d).leadingCoeff = 1 :=
  monic_chebyshev_C hd

/-- Parity of the monic Chebyshev polynomial $C_d \in R[X]$: $C_d(-X) = (-1)^d C_d(X)$. -/
theorem chebyshev_C_comp_neg_X [CommRing R] (d : ℕ) :
    (Chebyshev.C R d).comp (-X) = (-1 : R[X]) ^ d * Chebyshev.C R d := by
  induction d using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more d ih0 ih1 =>
    rw [show ((d + 2 : ℕ) : ℤ) = (d : ℤ) + 2 by push_cast; rfl, Chebyshev.C_add_two,
      show (d : ℤ) + 1 = ((d + 1 : ℕ) : ℤ) by push_cast; rfl,
      sub_comp, mul_comp, X_comp, ih1, ih0]
    ring

private lemma polyIterate_neg_chebyshev_C [CommRing R] (d : ℕ) :
    ∀ {n : ℕ}, 1 ≤ n →
      (-Chebyshev.C R d).polyIterate n = Chebyshev.C R (d ^ n : ℕ) ∨
        (-Chebyshev.C R d).polyIterate n = -Chebyshev.C R (d ^ n : ℕ) := by
  intro n hn
  induction n with
  | zero => omega
  | succ n ih =>
    cases n with
    | zero => exact Or.inr (by simp)
    | succ m =>
      rw [polyIterate_succ]
      rcases ih (Nat.succ_pos m) with hpos | hneg
      · rw [hpos, neg_comp, ← Chebyshev.C_mul, ← Nat.cast_mul, ← pow_succ']
        exact Or.inr rfl
      · rw [hneg, neg_comp, show -Chebyshev.C R (d ^ (m + 1) : ℕ) =
            (-X).comp (Chebyshev.C R (d ^ (m + 1) : ℕ)) by simp,
          ← comp_assoc, chebyshev_C_comp_neg_X, mul_comp, pow_comp, neg_comp, one_comp,
          ← Chebyshev.C_mul, ← Nat.cast_mul, ← pow_succ']
        rcases Nat.even_or_odd d with heven | hodd
        · rw [heven.neg_one_pow, one_mul]
          exact Or.inr rfl
        · rw [hodd.neg_one_pow, neg_one_mul, neg_neg]
          exact Or.inl rfl

/-- Subleading coefficients of the monic Chebyshev polynomial $C_d \in K[X]$ for $d \ge 2$:
$\mathrm{coeff}(C_d, d - 1) = 0$ and $\mathrm{coeff}(C_d, d - 2) = -d$. -/
theorem chebyshev_C_sub_one_and_sub_two [Field K] :
    ∀ d : ℕ, 2 ≤ d →
      (Chebyshev.C K d).coeff (d - 1) = 0 ∧ (Chebyshev.C K d).coeff (d - 2) = -(d : K) := by
  intro d hd
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    rcases d with _ | _ | _ | _ | m
    · omega
    · omega
    · change (Chebyshev.C K (2 : ℕ)).coeff 1 = 0 ∧ (Chebyshev.C K (2 : ℕ)).coeff 0 = -(2 : K)
      rw [Nat.cast_ofNat, Chebyshev.C_two]
      simp only [coeff_sub, coeff_X_pow, show (2 : K[X]) = C 2 from rfl, coeff_C]
      norm_num
    · change (Chebyshev.C K (3 : ℕ)).coeff 2 = 0 ∧ (Chebyshev.C K (3 : ℕ)).coeff 1 = -(3 : K)
      have hC3 : Chebyshev.C K (3 : ℕ) = X ^ 3 - 3 * X := by
        rw [show ((3 : ℕ) : ℤ) = 1 + 2 from rfl, Chebyshev.C_add_two,
          show (1 + 1 : ℤ) = 2 from rfl, Chebyshev.C_two, Chebyshev.C_one]
        ring
      rw [hC3]
      simp only [coeff_sub, coeff_X_pow, coeff_ofNat_mul, coeff_X]
      norm_num
    · obtain ⟨ih1_1, ih1_2⟩ := ih (m + 3) (by omega) (by omega)
      have ih1_1' : (Chebyshev.C K (m + 3 : ℕ)).coeff (m + 2) = 0 := ih1_1
      have ih1_2' : (Chebyshev.C K (m + 3 : ℕ)).coeff (m + 1) = -((m + 3 : ℕ) : K) := ih1_2
      change (Chebyshev.C K (m + 4 : ℕ)).coeff (m + 3) = 0 ∧
        (Chebyshev.C K (m + 4 : ℕ)).coeff (m + 2) = -((m + 4 : ℕ) : K)
      rw [show ((m + 4 : ℕ) : ℤ) = ((m + 2 : ℕ) : ℤ) + 2 by push_cast; ring, Chebyshev.C_add_two,
        show ((m + 2 : ℕ) : ℤ) + 1 = ((m + 3 : ℕ) : ℤ) by push_cast; ring]
      refine ⟨?_, ?_⟩
      · have hmul : (X * Chebyshev.C K (m + 3 : ℕ)).coeff (m + 3) =
            (Chebyshev.C K (m + 3 : ℕ)).coeff (m + 2) := coeff_X_mul _ (m + 2)
        rw [coeff_sub, hmul, ih1_1',
          coeff_eq_zero_of_natDegree_lt (by rw [natDegree_chebyshev_C (by omega)]; omega), sub_zero]
      · have hlc_m2 : (Chebyshev.C K (m + 2 : ℕ)).coeff (m + 2) = 1 := by
          have h := coeff_natDegree (p := Chebyshev.C K (m + 2 : ℕ))
          rwa [natDegree_chebyshev_C (by omega), leadingCoeff_chebyshev_C (by omega)] at h
        have hmul : (X * Chebyshev.C K (m + 3 : ℕ)).coeff (m + 2) =
            (Chebyshev.C K (m + 3 : ℕ)).coeff (m + 1) := coeff_X_mul _ (m + 1)
        rw [coeff_sub, hmul, ih1_2', hlc_m2]
        simp only [Nat.cast_add, Nat.cast_ofNat]
        ring

private lemma coeff_linear_pow_sub_one [CommRing R] (a b : R) {D : ℕ} (hD : 1 ≤ D) :
    ((C a * X + C b) ^ D).coeff (D - 1) = (D : R) * a ^ (D - 1) * b := by
  have hterm : ∀ i : ℕ, (C a * X) ^ i * C b ^ (D - i) * (D.choose i : R[X]) =
      C (a ^ i * b ^ (D - i) * (D.choose i : R)) * X ^ i := fun i ↦ by
    simp only [mul_pow, ← C_pow, ← C_eq_natCast, map_mul]
    ring
  rw [add_pow, finsetSum_coeff, Finset.sum_eq_single (D - 1)]
  · rw [hterm, coeff_C_mul_X_pow, ite_eq_left_iff.mpr fun h ↦ absurd rfl h,
      show D - (D - 1) = 1 by omega, pow_one,
      Nat.choose_symm_of_eq_add (by omega : D = D - 1 + 1), Nat.choose_one_right]
    ring
  · intro i _ hne
    rw [hterm, coeff_C_mul_X_pow]
    exact ite_eq_right_iff.mpr fun h ↦ False.elim (hne h.symm)
  · intro hnot
    exact False.elim (hnot (Finset.mem_range.mpr (by omega)))

/-- Subleading coefficient of $p(a X + b)$ for any $p \in K[X]$ of degree $D \ge 2$ and
$a \ne 0$. -/
theorem coeff_comp_linear_sub_one [Field K] (p : K[X]) {a : K} (b : K) (ha : a ≠ 0)
    (hD : 2 ≤ p.natDegree) :
    (p.comp (C a * X + C b)).coeff (p.natDegree - 1) =
      p.leadingCoeff * (p.natDegree : K) * a ^ (p.natDegree - 1) * b +
        p.coeff (p.natDegree - 1) * a ^ (p.natDegree - 1) := by
  set D := p.natDegree
  have hlin_deg : (C a * X + C b).natDegree = 1 := by
    rw [natDegree_add_C, natDegree_C_mul_X _ ha]
  have hcomp : p.comp (C a * X + C b) =
      ∑ i ∈ Finset.range (D + 1), C (p.coeff i) * (C a * X + C b) ^ i := by
    conv_lhs => rw [p.as_sum_range_C_mul_X_pow]
    rw [sum_comp]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [mul_comp, C_comp, pow_comp, X_comp]
  rw [hcomp, finsetSum_coeff, Finset.sum_range_succ,
    show Finset.range D = Finset.range ((D - 1) + 1) by congr 1; omega, Finset.sum_range_succ]
  have hlow : ∑ i ∈ Finset.range (D - 1),
      (C (p.coeff i) * (C a * X + C b) ^ i).coeff (D - 1) = 0 :=
    Finset.sum_eq_zero fun i hi ↦ by
      rw [coeff_C_mul, coeff_eq_zero_of_natDegree_lt (p := (C a * X + C b) ^ i) (by
        rw [natDegree_pow, hlin_deg, mul_one]
        exact Finset.mem_range.mp hi), mul_zero]
  have hlin_lead : (C a * X + C b).leadingCoeff = a := by
    rw [leadingCoeff, hlin_deg, coeff_add, coeff_C_mul, coeff_X,
      ite_eq_left_iff.mpr fun h ↦ absurd rfl h, mul_one, coeff_C_of_ne_zero one_ne_zero, add_zero]
  have hlead_pow : ((C a * X + C b) ^ (D - 1)).coeff (D - 1) = a ^ (D - 1) := by
    have h := coeff_natDegree (p := (C a * X + C b) ^ (D - 1))
    rwa [natDegree_pow, hlin_deg, mul_one, leadingCoeff_pow, hlin_lead] at h
  rw [hlow, zero_add, coeff_C_mul, hlead_pow, coeff_C_mul, coeff_linear_pow_sub_one a b (by omega),
    ← leadingCoeff]
  ring

end ChebyshevAndIterateHelpers

section Disintegrated

variable {K : Type*} [Field K]

/-- A polynomial $f \in K[X]$ over a field $K$ is *disintegrated* (non-special in the sense of
Ritt and Medvedev–Scanlon) if $d := \mathrm{natDegree}(f) \ge 2$ and $f$ is not linearly conjugate
over $K$ to the monomial $X^d$ or to the signed Chebyshev polynomials $\pm C_d(X)$. -/
@[expose] def IsDisintegrated (f : K[X]) : Prop :=
  2 ≤ f.natDegree ∧
    ¬ f.IsLinearlyConjugate (X ^ f.natDegree) ∧
    ¬ f.IsLinearlyConjugate (Chebyshev.C K f.natDegree) ∧
    ¬ f.IsLinearlyConjugate (-Chebyshev.C K f.natDegree)

/-- Definitional unfolding of `PaperLib.Polynomial.IsDisintegrated`. -/
lemma isDisintegrated_def (f : K[X]) :
    IsDisintegrated f =
      (2 ≤ f.natDegree ∧
        ¬ f.IsLinearlyConjugate (X ^ f.natDegree) ∧
        ¬ f.IsLinearlyConjugate (Chebyshev.C K f.natDegree) ∧
        ¬ f.IsLinearlyConjugate (-Chebyshev.C K f.natDegree)) := rfl

/-- Characterization of `PaperLib.Polynomial.IsDisintegrated`. -/
@[grind =] lemma isDisintegrated_iff {f : K[X]} :
    IsDisintegrated f ↔
      2 ≤ f.natDegree ∧
        ¬ f.IsLinearlyConjugate (X ^ f.natDegree) ∧
        ¬ f.IsLinearlyConjugate (Chebyshev.C K f.natDegree) ∧
        ¬ f.IsLinearlyConjugate (-Chebyshev.C K f.natDegree) := Iff.rfl

/-- Every disintegrated polynomial has natural degree at least $2$. -/
theorem IsDisintegrated.two_le_natDegree {f : K[X]} (h : IsDisintegrated f) : 2 ≤ f.natDegree :=
  h.1

/-- Disintegratedness is preserved by `Polynomial.IsLinearlyConjugate`. -/
theorem IsDisintegrated.of_isLinearlyConjugate {f g : K[X]} (hf : IsDisintegrated f)
    (hconj : f.IsLinearlyConjugate g) : IsDisintegrated g := by
  have hdeg : f.natDegree = g.natDegree := hconj.natDegree_eq
  exact ⟨hdeg ▸ hf.1, fun hg ↦ hf.2.1 (hdeg ▸ hconj.trans hg),
    fun hg ↦ hf.2.2.1 (hdeg ▸ hconj.trans hg), fun hg ↦ hf.2.2.2 (hdeg ▸ hconj.trans hg)⟩

/-- Disintegratedness is invariant under `Polynomial.IsLinearlyConjugate`. -/
theorem IsLinearlyConjugate.isDisintegrated_iff {f g : K[X]} (hconj : f.IsLinearlyConjugate g) :
    IsDisintegrated f ↔ IsDisintegrated g :=
  ⟨fun hf ↦ hf.of_isLinearlyConjugate hconj, fun hg ↦ hg.of_isLinearlyConjugate hconj.symm⟩

/-- If a positive iterate $f^{[n]}$ ($n \ge 1$) is disintegrated, then $f$ itself is
disintegrated. -/
theorem IsDisintegrated.of_polyIterate {f : K[X]} {n : ℕ} (hn : 1 ≤ n)
    (h : IsDisintegrated (f.polyIterate n)) : IsDisintegrated f := by
  have hfdeg : 2 ≤ f.natDegree := by
    have h2 : 2 ≤ f.natDegree ^ n := by simpa [natDegree_polyIterate] using h.1
    by_contra! hlt
    have hle : f.natDegree ^ n ≤ 1 :=
      (Nat.pow_le_pow_left (by omega : f.natDegree ≤ 1) n).trans (by simp)
    omega
  refine ⟨hfdeg, ?_, ?_, ?_⟩
  · intro hc
    have hci := hc.polyIterate n
    rw [polyIterate_X_pow, ← natDegree_polyIterate] at hci
    exact h.2.1 hci
  · intro hc
    have hci := hc.polyIterate n
    rw [polyIterate_chebyshev_C, ← natDegree_polyIterate] at hci
    exact h.2.2.1 hci
  · intro hc
    have hci := hc.polyIterate n
    rcases polyIterate_neg_chebyshev_C (R := K) f.natDegree hn with hpos | hneg
    · rw [hpos, ← natDegree_polyIterate] at hci
      exact h.2.2.1 hci
    · rw [hneg, ← natDegree_polyIterate] at hci
      exact h.2.2.2 hci

/-- No monomial $X^d \in K[X]$ is disintegrated. -/
theorem not_isDisintegrated_X_pow (d : ℕ) : ¬ IsDisintegrated (X ^ d : K[X]) := fun h ↦
  h.2.1 (by rw [natDegree_X_pow])

/-- No monic Chebyshev polynomial $C_d \in K[X]$ is disintegrated. -/
theorem not_isDisintegrated_chebyshev_C (d : ℕ) : ¬ IsDisintegrated (Chebyshev.C K d) := by
  intro h
  have hd1 : 1 ≤ d := by
    by_contra! hlt
    obtain rfl : d = 0 := by omega
    have hdeg := h.1
    rw [Nat.cast_zero, Chebyshev.C_zero, show (2 : K[X]) = C 2 from rfl, natDegree_C] at hdeg
    omega
  exact h.2.2.1 (by rw [natDegree_chebyshev_C hd1])

/-- No negated Chebyshev polynomial $-C_d \in K[X]$ is disintegrated. -/
theorem not_isDisintegrated_neg_chebyshev_C (d : ℕ) : ¬ IsDisintegrated (-Chebyshev.C K d) := by
  intro h
  have hd1 : 1 ≤ d := by
    by_contra! hlt
    obtain rfl : d = 0 := by omega
    have hdeg := h.1
    rw [Nat.cast_zero, Chebyshev.C_zero, natDegree_neg,
      show (2 : K[X]) = C 2 from rfl, natDegree_C] at hdeg
    omega
  exact h.2.2.2 (by rw [natDegree_neg, natDegree_chebyshev_C hd1])

/-- The Chebyshev quadratic $X^2 - 2 = C_2(X) \in K[X]$ is not disintegrated. -/
theorem not_isDisintegrated_X_sq_sub_two : ¬ IsDisintegrated (X ^ 2 - 2 : K[X]) := by
  rw [← show Chebyshev.C K (2 : ℕ) = X ^ 2 - 2 by rw [Nat.cast_ofNat, Chebyshev.C_two]]
  exact not_isDisintegrated_chebyshev_C 2

private lemma quad_conj_param [CharZero K] {c α β : K} (hα : α * α = 1)
    (hconj : (X ^ 2 + C c).IsLinearlyConjugate (C α * X ^ 2 + C β)) : α * c = β := by
  rcases isLinearlyConjugate_iff_exists.mp hconj with ⟨a, b, ha, heq⟩
  have ha0 : a ≠ 0 := ha.ne_zero
  have hα0 : α ≠ 0 := fun h ↦ by simp [h] at hα
  have hlhs : (C a * X + C b).comp (X ^ 2 + C c) = C a * X ^ 2 + C (a * c + b) := by
    simp only [add_comp, mul_comp, C_comp, X_comp, map_add, map_mul]
    ring
  have hrhs : (C α * X ^ 2 + C β).comp (C a * X + C b) =
      C (α * a ^ 2) * X ^ 2 + C (2 * α * a * b) * X + C (α * b ^ 2 + β) := by
    simp only [add_comp, mul_comp, pow_comp, C_comp, X_comp, map_add, map_mul, map_pow, map_ofNat]
    ring
  rw [hlhs, hrhs] at heq
  have hc2 := congr_arg (fun p : K[X] ↦ p.coeff 2) heq
  have hc1 := congr_arg (fun p : K[X] ↦ p.coeff 1) heq
  have hc0 := congr_arg (fun p : K[X] ↦ p.coeff 0) heq
  simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C] at hc2 hc1 hc0
  norm_num at hc2 hc1 hc0
  have ha_eq : a = α := by
    have hmul : α * a = 1 := mul_right_cancel₀ ha0 (by linear_combination -hc2)
    calc a = α * (α * a) := by rw [← mul_assoc, hα, one_mul]
      _ = α := by rw [hmul, mul_one]
  have hb0 : b = 0 := by
    rcases hc1 with (h | h) | h
    · exact absurd h hα0
    · exact absurd h ha0
    · exact h
  rw [ha_eq, hb0] at hc0
  linear_combination hc0

/-- Over any field $K$ of characteristic zero, $X^2 + 1 \in K[X]$ is disintegrated. -/
theorem isDisintegrated_X_sq_add_one [CharZero K] : IsDisintegrated (X ^ 2 + 1 : K[X]) := by
  have h1 : (X ^ 2 + 1 : K[X]) = X ^ 2 + C 1 := by rw [C_1]
  have hdeg : (X ^ 2 + 1 : K[X]).natDegree = 2 := by rw [h1, natDegree_add_C, natDegree_X_pow]
  have hC2 : Chebyshev.C K (2 : ℕ) = X ^ 2 - 2 := by rw [Nat.cast_ofNat, Chebyshev.C_two]
  rw [isDisintegrated_iff, hdeg, h1]
  refine ⟨le_rfl, ?_, ?_, ?_⟩
  · intro hc
    have h0 := quad_conj_param (K := K) (c := 1) (α := 1) (β := 0) (one_mul 1)
      (by simpa [map_one, one_mul, map_zero, add_zero] using hc)
    simp at h0
  · intro hc
    have hC2' : Chebyshev.C K (2 : ℕ) = C (1 : K) * X ^ 2 + C (-2) := by
      rw [hC2, map_one, one_mul, map_neg, show (2 : K[X]) = C 2 from rfl, sub_eq_add_neg]
    have h0 := quad_conj_param (K := K) (c := 1) (α := 1) (β := -2) (one_mul 1) (hC2' ▸ hc)
    exact (Nat.cast_ne_zero.mpr (by decide : (3 : ℕ) ≠ 0))
      (show ((3 : ℕ) : K) = 0 by push_cast; linear_combination h0)
  · intro hc
    have hC2' : -Chebyshev.C K (2 : ℕ) = C (-1 : K) * X ^ 2 + C 2 := by
      rw [hC2, map_neg, map_one, show (2 : K[X]) = C 2 from rfl]
      ring
    have h0 := quad_conj_param (K := K) (c := 1) (α := -1) (β := 2) (by ring) (hC2' ▸ hc)
    exact (Nat.cast_ne_zero.mpr (by decide : (3 : ℕ) ≠ 0))
      (show ((3 : ℕ) : K) = 0 by push_cast; linear_combination -h0)

private lemma depressed_cubic_conj_coeff_one [CharZero K] {c₃ c₁ d₃ d₁ : K} (hd₃ : d₃ ≠ 0)
    (hconj : (C c₃ * X ^ 3 + C c₁ * X).IsLinearlyConjugate (C d₃ * X ^ 3 + C d₁ * X)) :
    c₁ = d₁ := by
  rcases isLinearlyConjugate_iff_exists.mp hconj with ⟨a, b, ha, heq⟩
  have ha0 : a ≠ 0 := ha.ne_zero
  have hlhs : (C a * X + C b).comp (C c₃ * X ^ 3 + C c₁ * X) =
      C (a * c₃) * X ^ 3 + C (a * c₁) * X + C b := by
    simp only [add_comp, mul_comp, C_comp, X_comp, map_mul]
    ring
  have hrhs : (C d₃ * X ^ 3 + C d₁ * X).comp (C a * X + C b) =
      C (d₃ * a ^ 3) * X ^ 3 + C (3 * d₃ * a ^ 2 * b) * X ^ 2 +
        C (3 * d₃ * a * b ^ 2 + d₁ * a) * X + C (d₃ * b ^ 3 + d₁ * b) := by
    simp only [add_comp, mul_comp, pow_comp, C_comp, X_comp, map_add, map_mul, map_pow, map_ofNat]
    ring
  rw [hlhs, hrhs] at heq
  have hc2 := congr_arg (fun p : K[X] ↦ p.coeff 2) heq
  have hc1 := congr_arg (fun p : K[X] ↦ p.coeff 1) heq
  simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C] at hc2 hc1
  norm_num at hc2 hc1
  have hb0 : b = 0 := by
    rcases hc2 with (h | h) | h
    · exact absurd h hd₃
    · exact absurd h ha0
    · exact h
  rw [hb0] at hc1
  exact mul_left_cancel₀ ha0 (by linear_combination hc1)

private lemma isDisintegrated_depressed_cubic [CharZero K] {c₃ c₁ : K} (hc₃ : c₃ ≠ 0)
    (hc₁0 : c₁ ≠ 0) (hc₁_neg3 : c₁ ≠ -3) (hc₁_3 : c₁ ≠ 3) :
    IsDisintegrated (C c₃ * X ^ 3 + C c₁ * X) := by
  have hdeg : (C c₃ * X ^ 3 + C c₁ * X).natDegree = 3 := by
    rw [natDegree_add_eq_left_of_natDegree_lt]
    · exact natDegree_C_mul_X_pow 3 c₃ hc₃
    · rw [natDegree_C_mul_X_pow 3 c₃ hc₃]
      exact lt_of_le_of_lt (natDegree_C_mul_le c₁ X) (by rw [natDegree_X]; decide)
  have hC3 : Chebyshev.C K (3 : ℕ) = C 1 * X ^ 3 + C (-3) * X := by
    rw [show ((3 : ℕ) : ℤ) = 1 + 2 from rfl, Chebyshev.C_add_two,
      show (1 + 1 : ℤ) = 2 from rfl, Chebyshev.C_two, Chebyshev.C_one]
    simp only [map_one, one_mul, map_neg, map_ofNat]
    ring
  rw [isDisintegrated_iff, hdeg]
  refine ⟨by decide,
    fun hc ↦ hc₁0 (depressed_cubic_conj_coeff_one one_ne_zero (by simpa using hc)),
    fun hc ↦ hc₁_neg3 (depressed_cubic_conj_coeff_one one_ne_zero (hC3 ▸ hc)),
    fun hc ↦ ?_⟩
  have hnegC3 : -Chebyshev.C K (3 : ℕ) = C (-1) * X ^ 3 + C 3 * X := by
    rw [hC3]
    simp only [map_one, one_mul, map_neg, map_ofNat]
    ring
  exact hc₁_3 (depressed_cubic_conj_coeff_one (neg_ne_zero.mpr one_ne_zero) (hnegC3 ▸ hc))

/-- Over any field $K$ of characteristic zero, $X^3 + X \in K[X]$ is disintegrated. -/
theorem isDisintegrated_X_cube_add_X [CharZero K] : IsDisintegrated (X ^ 3 + X : K[X]) := by
  rw [show (X ^ 3 + X : K[X]) = C 1 * X ^ 3 + C 1 * X by simp]
  exact isDisintegrated_depressed_cubic one_ne_zero one_ne_zero
    (fun h ↦ (Nat.cast_ne_zero.mpr (by decide : (4 : ℕ) ≠ 0))
      (show ((4 : ℕ) : K) = 0 by push_cast; linear_combination h))
    (fun h ↦ (Nat.cast_ne_zero.mpr (by decide : (2 : ℕ) ≠ 0))
      (show ((2 : ℕ) : K) = 0 by push_cast; linear_combination -h))

/-- Over any field $K$ of characteristic zero, $-X^3 - X \in K[X]$ is disintegrated. -/
theorem isDisintegrated_neg_X_cube_sub_X [CharZero K] :
    IsDisintegrated (-X ^ 3 - X : K[X]) := by
  rw [show (-X ^ 3 - X : K[X]) = C (-1) * X ^ 3 + C (-1) * X by
    simp only [map_neg, map_one, neg_mul, one_mul]; ring]
  exact isDisintegrated_depressed_cubic (neg_ne_zero.mpr one_ne_zero) (neg_ne_zero.mpr one_ne_zero)
    (fun h ↦ (Nat.cast_ne_zero.mpr (by decide : (2 : ℕ) ≠ 0))
      (show ((2 : ℕ) : K) = 0 by push_cast; linear_combination h))
    (fun h ↦ (Nat.cast_ne_zero.mpr (by decide : (4 : ℕ) ≠ 0))
      (show ((4 : ℕ) : K) = 0 by push_cast; linear_combination -h))

/-- Over any field $K$ of characteristic zero, the degree-$7$ polynomial $Q(X) = X^7 + X^3 \in K[X]$
is disintegrated. -/
theorem isDisintegrated_X_pow_seven_add_X_cube [CharZero K] :
    IsDisintegrated (X ^ 7 + X ^ 3 : K[X]) := by
  set Q : K[X] := X ^ 7 + X ^ 3
  have hdeg : Q.natDegree = 7 := by
    dsimp [Q]
    rw [natDegree_add_eq_left_of_natDegree_lt] <;> simp
  have hQ_sub : Q.coeff 6 = 0 := by
    dsimp [Q]; simp only [coeff_X_pow]; norm_num
  have hQ_five : Q.coeff 5 = 0 := by
    dsimp [Q]; simp only [coeff_X_pow]; norm_num
  have hQ_three : Q.coeff 3 = 1 := by
    dsimp [Q]; simp only [coeff_X_pow]; norm_num
  have h_no_conj : ∀ {P : K[X]}, P.natDegree = 7 → P.leadingCoeff ≠ 0 →
      P.coeff 6 = 0 → (P.coeff 5 = 0 → P.coeff 3 = 0) → ¬ Q.IsLinearlyConjugate P := by
    intro P hPdeg hPlc hP6 hP53 hconj
    rcases isLinearlyConjugate_iff_exists.mp hconj with ⟨a, b, ha, heq⟩
    have ha0 : a ≠ 0 := ha.ne_zero
    have hlhs : (C a * X + C b).comp Q = C a * Q + C b := by
      simp only [add_comp, mul_comp, C_comp, X_comp]
    have hb0 : b = 0 := by
      have hc6 := congr_arg (fun p : K[X] ↦ p.coeff 6) (hlhs.symm.trans heq)
      rw [coeff_add, coeff_C_mul, hQ_sub, mul_zero, coeff_C_of_ne_zero (by decide), add_zero] at hc6
      have hrhs6 := coeff_comp_linear_sub_one P b ha0 (by omega)
      rw [hPdeg, show 7 - 1 = 6 from rfl, hP6, zero_mul, add_zero] at hrhs6
      rw [hrhs6] at hc6
      exact (mul_eq_zero.mp hc6.symm).resolve_left
        (mul_ne_zero (mul_ne_zero hPlc (Nat.cast_ne_zero.mpr (by decide))) (pow_ne_zero 6 ha0))
    rw [hb0, map_zero, add_zero] at heq hlhs
    rw [add_zero] at hlhs
    have heq' : C a * Q = P.comp (C a * X) := hlhs.symm.trans heq
    have hc5 := congr_arg (fun p : K[X] ↦ p.coeff 5) heq'
    rw [coeff_C_mul, hQ_five, mul_zero, comp_C_mul_X_coeff] at hc5
    have hP5_zero : P.coeff 5 = 0 := (mul_eq_zero.mp hc5.symm).resolve_right (pow_ne_zero 5 ha0)
    have hP3_zero : P.coeff 3 = 0 := hP53 hP5_zero
    have hc3 := congr_arg (fun p : K[X] ↦ p.coeff 3) heq'
    rw [coeff_C_mul, hQ_three, mul_one, comp_C_mul_X_coeff, hP3_zero, zero_mul] at hc3
    exact ha0 hc3
  obtain ⟨hC7_6, hC7_5⟩ := chebyshev_C_sub_one_and_sub_two (K := K) 7 (by decide)
  rw [isDisintegrated_iff, hdeg]
  refine ⟨by decide, ?_, ?_, ?_⟩
  · exact h_no_conj (natDegree_X_pow 7) (by simp) (by simp) (fun _ ↦ by simp)
  · refine h_no_conj (natDegree_chebyshev_C (by decide))
      (by rw [leadingCoeff_chebyshev_C (by decide)]; exact one_ne_zero) hC7_6 (fun h5 ↦ ?_)
    exfalso
    rw [show 7 - 2 = 5 from rfl] at hC7_5
    rw [hC7_5] at h5
    exact (Nat.cast_ne_zero.mpr (by decide : (7 : ℕ) ≠ 0))
      (show ((7 : ℕ) : K) = 0 by linear_combination -h5)
  · refine h_no_conj (by rw [natDegree_neg, natDegree_chebyshev_C (by decide)])
      (by rw [leadingCoeff_neg, leadingCoeff_chebyshev_C (by decide)]
          exact neg_ne_zero.mpr one_ne_zero)
      (by rw [coeff_neg, show 6 = 7 - 1 from rfl, hC7_6, neg_zero]) (fun h5 ↦ ?_)
    exfalso
    rw [coeff_neg, show 5 = 7 - 2 from rfl, hC7_5, neg_neg] at h5
    exact (Nat.cast_ne_zero.mpr (by decide : (7 : ℕ) ≠ 0)) h5

/-- A polynomial $g \in K[X]$ is a *positive iterate of a disintegrated polynomial* if $g = f^{[k]}$
for some disintegrated polynomial $f \in K[X]$ and some $k > 0$. -/
@[expose] def IsIterateOfDisintegrated (g : K[X]) : Prop :=
  ∃ (f : K[X]) (k : ℕ), 0 < k ∧ IsDisintegrated f ∧ g = f.polyIterate k

/-- Definitional unfolding of `PaperLib.Polynomial.IsIterateOfDisintegrated`. -/
lemma isIterateOfDisintegrated_def (g : K[X]) :
    IsIterateOfDisintegrated g =
      ∃ (f : K[X]) (k : ℕ), 0 < k ∧ IsDisintegrated f ∧ g = f.polyIterate k := rfl

/-- Characterization of `PaperLib.Polynomial.IsIterateOfDisintegrated`. -/
@[grind =] lemma isIterateOfDisintegrated_iff {g : K[X]} :
    IsIterateOfDisintegrated g ↔
      ∃ (f : K[X]) (k : ℕ), 0 < k ∧ IsDisintegrated f ∧ g = f.polyIterate k := Iff.rfl

/-- Every disintegrated polynomial is a ($k = 1$) iterate of a disintegrated polynomial. -/
theorem IsIterateOfDisintegrated.of_isDisintegrated {f : K[X]} (hf : IsDisintegrated f) :
    IsIterateOfDisintegrated f :=
  ⟨f, 1, one_pos, hf, (polyIterate_one f).symm⟩

/-- Positive iterates preserve `PaperLib.Polynomial.IsIterateOfDisintegrated`. -/
theorem IsIterateOfDisintegrated.polyIterate {g : K[X]} (hg : IsIterateOfDisintegrated g)
    {m : ℕ} (hm : 0 < m) : IsIterateOfDisintegrated (g.polyIterate m) := by
  rcases hg with ⟨f, k, hk, hf, rfl⟩
  exact ⟨f, k * m, Nat.mul_pos hk hm, hf, (polyIterate_mul f k m).symm⟩

/-- Every positive iterate of a disintegrated polynomial has natural degree at least $2$. -/
theorem IsIterateOfDisintegrated.two_le_natDegree {g : K[X]} (hg : IsIterateOfDisintegrated g) :
    2 ≤ g.natDegree := by
  rcases hg with ⟨f, k, hk, hf, rfl⟩
  rw [natDegree_polyIterate]
  exact le_trans hf.two_le_natDegree (Nat.le_self_pow (by omega) _)

/-- Over any field $K$ of characteristic zero, $X^2 + 1 \in K[X]$ is a positive iterate of a
disintegrated polynomial. -/
theorem isIterateOfDisintegrated_X_sq_add_one [CharZero K] :
    IsIterateOfDisintegrated (X ^ 2 + 1 : K[X]) :=
  IsIterateOfDisintegrated.of_isDisintegrated isDisintegrated_X_sq_add_one

/-- The identity polynomial $X \in K[X]$ is not a positive iterate of a disintegrated polynomial. -/
theorem not_isIterateOfDisintegrated_X : ¬ IsIterateOfDisintegrated (X : K[X]) := fun h ↦ by
  have hdeg := h.two_le_natDegree
  rw [natDegree_X] at hdeg
  omega

end Disintegrated

section SemiConjugacyAndCommonIterates

variable {R K : Type*}

/-- Nonlinear polynomials $p, q \in R[X]$ are *semi-conjugate* if $\mathrm{natDegree}(p) \ge 2$,
$\mathrm{natDegree}(q) \ge 2$, and $p \circ \pi = \pi \circ q$ for some non-constant polynomial
$\pi \in R[X]$ ($\mathrm{natDegree}(\pi) \ge 1$). -/
@[expose] def IsSemiConjugate [Semiring R] (p q : R[X]) : Prop :=
  2 ≤ p.natDegree ∧ 2 ≤ q.natDegree ∧
    ∃ π : R[X], 1 ≤ π.natDegree ∧ p.comp π = π.comp q

/-- Definitional unfolding of `PaperLib.Polynomial.IsSemiConjugate`. -/
lemma isSemiConjugate_def [Semiring R] (p q : R[X]) :
    IsSemiConjugate p q =
      (2 ≤ p.natDegree ∧ 2 ≤ q.natDegree ∧
        ∃ π : R[X], 1 ≤ π.natDegree ∧ p.comp π = π.comp q) := rfl

/-- Characterization of `PaperLib.Polynomial.IsSemiConjugate`. -/
@[grind =] lemma isSemiConjugate_iff [Semiring R] {p q : R[X]} :
    IsSemiConjugate p q ↔
      2 ≤ p.natDegree ∧ 2 ≤ q.natDegree ∧
        ∃ π : R[X], 1 ≤ π.natDegree ∧ p.comp π = π.comp q := Iff.rfl

/-- Semi-conjugate polynomials over a domain have equal natural degrees. -/
theorem IsSemiConjugate.natDegree_eq [Semiring R] [NoZeroDivisors R]
    {p q : R[X]} (h : IsSemiConjugate p q) : p.natDegree = q.natDegree := by
  rcases h with ⟨_, _, π, hπ, heq⟩
  have hdeg := congr_arg natDegree heq
  rw [natDegree_comp, natDegree_comp, mul_comm π.natDegree] at hdeg
  exact Nat.eq_of_mul_eq_mul_right (by omega) hdeg

/-- Linearly conjugate nonlinear polynomials over a nontrivial commutative ring are
semi-conjugate. -/
theorem IsSemiConjugate.of_isLinearlyConjugate [CommRing R] [Nontrivial R]
    {p q : R[X]} (hp : 2 ≤ p.natDegree) (h : p.IsLinearlyConjugate q) : IsSemiConjugate p q := by
  rcases isLinearlyConjugate_iff_exists.mp h.symm with ⟨a, b, ha, heq⟩
  refine ⟨hp, h.natDegree_eq ▸ hp, C a * X + C b, ?_, heq.symm⟩
  rw [natDegree_add_C, natDegree_C_mul_X _ ha.ne_zero]

/-- Semi-conjugacy is preserved by taking positive iterates $p^{[n]}$ and $q^{[n]}$ ($n \ge 1$). -/
theorem IsSemiConjugate.polyIterate [CommSemiring R] [NoZeroDivisors R] [Nontrivial R]
    {p q : R[X]} (h : IsSemiConjugate p q) {n : ℕ} (hn : 1 ≤ n) :
    IsSemiConjugate (p.polyIterate n) (q.polyIterate n) := by
  rcases h with ⟨hp, hq, π, hπ, heq⟩
  refine ⟨by rw [natDegree_polyIterate]; exact le_trans hp (Nat.le_self_pow (by omega) _),
    by rw [natDegree_polyIterate]; exact le_trans hq (Nat.le_self_pow (by omega) _), π, hπ, ?_⟩
  induction n with
  | zero => omega
  | succ n ih =>
    cases n with
    | zero => simpa using heq
    | succ m =>
      rw [polyIterate_succ p (m + 1), polyIterate_succ q (m + 1), comp_assoc, ih (Nat.succ_pos m),
        ← comp_assoc, heq, comp_assoc]

/-- Semi-conjugacy is transitive over a commutative semiring without zero divisors. -/
@[trans] theorem IsSemiConjugate.trans [CommSemiring R] [NoZeroDivisors R]
    {p q r : R[X]} (hpq : IsSemiConjugate p q) (hqr : IsSemiConjugate q r) :
    IsSemiConjugate p r := by
  rcases hpq with ⟨hp, _, π₁, hπ₁, h1⟩
  rcases hqr with ⟨_, hr, π₂, hπ₂, h2⟩
  exact ⟨hp, hr, π₁.comp π₂, by rw [natDegree_comp]; exact Nat.mul_pos hπ₁ hπ₂,
    by rw [← comp_assoc, h1, comp_assoc, h2, ← comp_assoc]⟩

/-- Over any nontrivial semiring $R$, $X^2 \in R[X]$ is semi-conjugate to itself. -/
theorem isSemiConjugate_X_sq [Semiring R] [Nontrivial R] :
    IsSemiConjugate (X ^ 2 : R[X]) (X ^ 2) :=
  ⟨by rw [natDegree_X_pow], by rw [natDegree_X_pow], X, by rw [natDegree_X], by simp⟩

private def critOrbit : ℕ → ℕ
  | 0 => 0
  | n + 1 => critOrbit n ^ 2 + 1

private lemma critOrbit_strictMono : StrictMono critOrbit :=
  strictMono_nat_of_lt_succ fun n ↦ by simp only [critOrbit]; nlinarith

/-- Over any field $K$ of characteristic zero, $X^2$ is not semi-conjugate to $X^2 + 1$. -/
theorem not_isSemiConjugate_X_sq_X_sq_add_one [Field K] [CharZero K] :
    ¬ IsSemiConjugate (X ^ 2 : K[X]) (X ^ 2 + 1) := by
  classical
  rintro ⟨_, _, π, hπ, heq⟩
  let L := AlgebraicClosure K
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap K L).injective
  let P : L[X] := π.map (algebraMap K L)
  have hPdeg : 1 ≤ P.natDegree := by
    rwa [natDegree_map_eq_of_injective (algebraMap K L).injective]
  have hP0 : P ≠ 0 := ne_zero_of_natDegree_gt (n := 0) (by omega)
  have hPeq : P ^ 2 = P.comp (X ^ 2 + 1) := by
    have hmap := congr_arg (Polynomial.map (algebraMap K L)) heq
    rwa [X_pow_comp, Polynomial.map_pow, Polynomial.map_comp, Polynomial.map_add,
      Polynomial.map_pow, map_X, Polynomial.map_one] at hmap
  let S : Finset L := P.roots.toFinset
  have hmem : ∀ x : L, x ∈ S ↔ P.eval x = 0 := fun x ↦ by
    simp only [S, Multiset.mem_toFinset, mem_roots hP0, IsRoot.def]
  have hstep : ∀ x : L, x ^ 2 + 1 ∈ S ↔ x ∈ S := fun x ↦ by
    rw [hmem, hmem]
    have hev := congr_arg (fun q : L[X] ↦ q.eval x) hPeq
    rw [eval_pow, eval_comp, eval_add, eval_pow, eval_X, eval_one] at hev
    rw [← hev, sq_eq_zero_iff]
  have hS_ne : S.Nonempty := by
    obtain ⟨r, hr⟩ := IsAlgClosed.exists_root P (by
      rw [degree_eq_natDegree hP0]
      exact Nat.cast_ne_zero.mpr (by omega))
    exact ⟨r, (hmem r).mpr hr⟩
  by_cases h1 : (1 : L) ∈ S
  · have horb : ∀ n : ℕ, (critOrbit n : L) ∈ S := fun n ↦ by
      induction n with
      | zero => rw [critOrbit, Nat.cast_zero, ← hstep]; simpa using h1
      | succ n ih => rw [critOrbit, Nat.cast_add, Nat.cast_pow, Nat.cast_one, hstep]; exact ih
    have hsub : (Finset.range (S.card + 1)).image (fun n : ℕ ↦ (critOrbit n : L)) ⊆ S := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨n, _, rfl⟩
      exact horb n
    have hinj : Function.Injective (fun n : ℕ ↦ (critOrbit n : L)) :=
      Nat.cast_injective.comp critOrbit_strictMono.injective
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ hinj, Finset.card_range] at hcard
    omega
  · have hfib : ∀ r ∈ S, 2 ≤ (S.filter (fun x : L ↦ x ^ 2 + 1 = r)).card := fun r hr ↦ by
      obtain ⟨x, hx⟩ := IsAlgClosed.exists_pow_nat_eq (r - 1) two_pos
      have hxr : x ^ 2 + 1 = r := by linear_combination hx
      have hx_ne : x ≠ -x := fun heqx ↦ by
        have h2x : (2 : L) * x = 0 := by linear_combination heqx
        have hx0 : x = 0 := (mul_eq_zero.mp h2x).resolve_left two_ne_zero
        rw [hx0, zero_pow two_ne_zero, zero_add] at hxr
        exact h1 (hxr ▸ hr)
      have hpair : ({x, -x} : Finset L) ⊆ S.filter (fun y : L ↦ y ^ 2 + 1 = r) := by
        intro y hy
        simp only [Finset.mem_insert, Finset.mem_singleton] at hy
        rw [Finset.mem_filter]
        rcases hy with rfl | rfl
        · exact ⟨(hstep _).mp (hxr.symm ▸ hr), hxr⟩
        · exact ⟨(hstep (-x)).mp (by rw [neg_sq, hxr]; exact hr), by rw [neg_sq, hxr]⟩
      simpa [Finset.card_pair hx_ne] using Finset.card_le_card hpair
    have hsum := Finset.card_eq_sum_card_fiberwise (f := fun x : L ↦ x ^ 2 + 1)
      (s := S) (t := S) (fun x hx ↦ (hstep x).mpr hx)
    have hle : 2 * S.card ≤ S.card := calc
      2 * S.card = ∑ _r ∈ S, 2 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ r ∈ S, (S.filter (fun x : L ↦ x ^ 2 + 1 = r)).card := Finset.sum_le_sum hfib
      _ = S.card := hsum.symm
    have hpos := hS_ne.card_pos
    omega

/-- Polynomials $f, g \in R[X]$ share a *common iterate* if $f^{[m]} = g^{[n]}$ for some integers
$m, n > 0$. -/
@[expose] def HasCommonIterate [Semiring R] (f g : R[X]) : Prop :=
  ∃ m n : ℕ, 0 < m ∧ 0 < n ∧ f.polyIterate m = g.polyIterate n

/-- Definitional unfolding of `PaperLib.Polynomial.HasCommonIterate`. -/
lemma hasCommonIterate_def [Semiring R] (f g : R[X]) :
    HasCommonIterate f g =
      ∃ m n : ℕ, 0 < m ∧ 0 < n ∧ f.polyIterate m = g.polyIterate n := rfl

/-- Characterization of `PaperLib.Polynomial.HasCommonIterate`. -/
@[grind =] lemma hasCommonIterate_iff [Semiring R] {f g : R[X]} :
    HasCommonIterate f g ↔
      ∃ m n : ℕ, 0 < m ∧ 0 < n ∧ f.polyIterate m = g.polyIterate n := Iff.rfl

/-- Every polynomial shares a common iterate ($m = n = 1$) with itself. -/
@[refl] theorem HasCommonIterate.refl [Semiring R] (f : R[X]) : HasCommonIterate f f :=
  ⟨1, 1, one_pos, one_pos, rfl⟩

/-- Sharing a common iterate is symmetric. -/
@[symm] theorem HasCommonIterate.symm [Semiring R] {f g : R[X]} (h : HasCommonIterate f g) :
    HasCommonIterate g f := by
  rcases h with ⟨m, n, hm, hn, heq⟩
  exact ⟨n, m, hn, hm, heq.symm⟩

/-- Sharing a common iterate is transitive over any commutative semiring. -/
@[trans] theorem HasCommonIterate.trans [CommSemiring R] {f g h : R[X]}
    (hfg : HasCommonIterate f g) (hgh : HasCommonIterate g h) :
    HasCommonIterate f h := by
  rcases hfg with ⟨m₁, n₁, hm₁, hn₁, heq₁⟩
  rcases hgh with ⟨m₂, n₂, hm₂, hn₂, heq₂⟩
  refine ⟨m₁ * m₂, n₂ * n₁, Nat.mul_pos hm₁ hm₂, Nat.mul_pos hn₂ hn₁, ?_⟩
  rw [polyIterate_mul, heq₁, ← polyIterate_mul, mul_comm n₁ m₂, polyIterate_mul, heq₂,
    ← polyIterate_mul]

/-- Over any commutative ring $R$, the polynomials $X^3 + X$ and $-X^3 - X$ share the same second
iterate. -/
theorem hasCommonIterate_X_cube_add_X_neg [CommRing R] :
    HasCommonIterate (X ^ 3 + X : R[X]) (-X ^ 3 - X) := by
  refine ⟨2, 2, two_pos, two_pos, ?_⟩
  simp only [polyIterate_two, add_comp, sub_comp, neg_comp, pow_comp, X_comp]
  ring

/-- Over any nontrivial commutative semiring without zero divisors, $X^2$ and $X$ share no common
iterate. -/
theorem not_hasCommonIterate_X_sq_X [CommSemiring R] [NoZeroDivisors R] [Nontrivial R] :
    ¬ HasCommonIterate (X ^ 2 : R[X]) X := by
  rintro ⟨m, n, hm, _, heq⟩
  have hdeg := congr_arg natDegree heq
  rw [natDegree_polyIterate, natDegree_polyIterate, natDegree_X_pow, natDegree_X, one_pow] at hdeg
  have h2 : 2 ≤ 2 ^ m := Nat.le_self_pow (by omega) 2
  omega

/-- Over any commutative semiring $R$, the monomials $X^2$ and $X^3$ commute under composition:
$(X^2) \circ (X^3) = X^6 = (X^3) \circ (X^2)$. -/
theorem comm_X_sq_X_cube [CommSemiring R] :
    (X ^ 2 : R[X]).comp (X ^ 3) = (X ^ 3 : R[X]).comp (X ^ 2) := by
  simp only [pow_comp, X_comp, ← pow_mul]

/-- Sharpness of `PaperLib.Polynomial.IsDisintegrated` in Ritt's commuting polynomials theorem:
over any nontrivial commutative semiring $R$ without zero divisors, the nonlinear monomials $X^2$
and $X^3$ commute under composition (`PaperLib.Polynomial.comm_X_sq_X_cube`), yet share no common
iterate because $2^m \ne 3^n$ for all positive $m, n \in \mathbb{N}$. -/
theorem not_hasCommonIterate_X_sq_X_cube [CommSemiring R] [NoZeroDivisors R] [Nontrivial R] :
    ¬ HasCommonIterate (X ^ 2 : R[X]) (X ^ 3) := by
  rintro ⟨m, n, hm, _, heq⟩
  have hdeg := congr_arg natDegree heq
  rw [natDegree_polyIterate, natDegree_polyIterate, natDegree_X_pow, natDegree_X_pow] at hdeg
  have hdvd : 2 ∣ 3 ^ n := by
    rw [← hdeg]
    exact dvd_pow_self 2 (by omega)
  have h23 : 2 ∣ 3 := Nat.prime_two.dvd_of_dvd_pow hdvd
  omega

/-- Polynomials $f, g \in R[X]$ have *iterates semi-conjugate to a common polynomial* if $f^{[m]}$
and $g^{[n]}$ ($m, n > 0$) are both semi-conjugate to some $h \in R[X]$. -/
@[expose] def IteratesSemiConjugateToCommon [Semiring R] (f g : R[X]) : Prop :=
  ∃ m n : ℕ, 0 < m ∧ 0 < n ∧ ∃ h : R[X],
    IsSemiConjugate (f.polyIterate m) h ∧ IsSemiConjugate (g.polyIterate n) h

/-- Definitional unfolding of `PaperLib.Polynomial.IteratesSemiConjugateToCommon`. -/
lemma iteratesSemiConjugateToCommon_def [Semiring R] (f g : R[X]) :
    IteratesSemiConjugateToCommon f g =
      ∃ m n : ℕ, 0 < m ∧ 0 < n ∧ ∃ h : R[X],
        IsSemiConjugate (f.polyIterate m) h ∧ IsSemiConjugate (g.polyIterate n) h := rfl

/-- Characterization of `PaperLib.Polynomial.IteratesSemiConjugateToCommon`. -/
@[grind =] lemma iteratesSemiConjugateToCommon_iff [Semiring R] {f g : R[X]} :
    IteratesSemiConjugateToCommon f g ↔
      ∃ m n : ℕ, 0 < m ∧ 0 < n ∧ ∃ h : R[X],
        IsSemiConjugate (f.polyIterate m) h ∧ IsSemiConjugate (g.polyIterate n) h := Iff.rfl

/-- Having iterates semi-conjugate to a common polynomial is symmetric. -/
@[symm] theorem IteratesSemiConjugateToCommon.symm [Semiring R] {f g : R[X]}
    (h : IteratesSemiConjugateToCommon f g) : IteratesSemiConjugateToCommon g f := by
  rcases h with ⟨m, n, hm, hn, k, hf, hg⟩
  exact ⟨n, m, hn, hm, k, hg, hf⟩

/-- If $\mathrm{natDegree}(f) \ge 2$ and $f, g$ share a common iterate, then positive iterates of
$f$ and $g$ are semi-conjugate to a common polynomial. -/
theorem IteratesSemiConjugateToCommon.of_hasCommonIterate [CommSemiring R] [NoZeroDivisors R]
    [Nontrivial R] {f g : R[X]} (hf : 2 ≤ f.natDegree) (h : HasCommonIterate f g) :
    IteratesSemiConjugateToCommon f g := by
  rcases h with ⟨m, n, hm, hn, heq⟩
  have hdeg : 2 ≤ (f.polyIterate m).natDegree := by
    rw [natDegree_polyIterate]
    exact le_trans hf (Nat.le_self_pow (by omega) _)
  exact ⟨m, n, hm, hn, f.polyIterate m, ⟨hdeg, hdeg, X, by rw [natDegree_X], by simp⟩,
    heq ▸ ⟨hdeg, hdeg, X, by rw [natDegree_X], by simp⟩⟩

/-- If positive iterates of $f$ and $g$ are semi-conjugate to a common polynomial over a nontrivial
domain, then $\mathrm{natDegree}(f)$ and $\mathrm{natDegree}(g)$ share a common positive power. -/
theorem IteratesSemiConjugateToCommon.exists_common_pow_natDegree [CommSemiring R]
    [NoZeroDivisors R] [Nontrivial R] {f g : R[X]} (h : IteratesSemiConjugateToCommon f g) :
    ∃ m n : ℕ, 0 < m ∧ 0 < n ∧ f.natDegree ^ m = g.natDegree ^ n := by
  rcases h with ⟨m, n, hm, hn, _, hfk, hgk⟩
  refine ⟨m, n, hm, hn, ?_⟩
  rw [← natDegree_polyIterate, hfk.natDegree_eq, ← hgk.natDegree_eq, natDegree_polyIterate]

end SemiConjugacyAndCommonIterates

section MinimalCommonIterate

variable {K : Type*} [Field K]

/-- For a polynomial $f \in K[X]$ over a field $K$, the *minimal common-iterate degree*
$\delta(f)$ is the smallest natural number $d \ge 2$ for which there exists $g \in K[X]$ with
$\mathrm{natDegree}(g) = d$ sharing a common iterate with $f$ (defaulting to $0$ when
$\mathrm{natDegree}(f) < 2$). -/
@[expose] noncomputable def minCommonIterateDeg (f : K[X]) : ℕ := by
  classical
  exact if hf : 2 ≤ f.natDegree then
    Nat.find (⟨f.natDegree, hf, f, rfl, HasCommonIterate.refl f⟩ :
      ∃ d : ℕ, 2 ≤ d ∧ ∃ g : K[X], g.natDegree = d ∧ HasCommonIterate g f)
  else 0

/-- A polynomial $\tilde{f} \in K[X]$ is a *minimal common-iterate representative* of $f \in K[X]$
if $\mathrm{natDegree}(f) \ge 2$, $\mathrm{natDegree}(\tilde{f}) \ge 2$, $\tilde{f}$ shares a
common iterate with $f$, and $\mathrm{natDegree}(\tilde{f}) \le \mathrm{natDegree}(h)$ for every
$h \in K[X]$ of degree $\ge 2$ sharing a common iterate with $f$. -/
@[expose] def IsMinimalCommonIterate (g f : K[X]) : Prop :=
  2 ≤ f.natDegree ∧ 2 ≤ g.natDegree ∧ HasCommonIterate g f ∧
    ∀ h : K[X], 2 ≤ h.natDegree → HasCommonIterate h f → g.natDegree ≤ h.natDegree

/-- Definitional unfolding of `PaperLib.Polynomial.IsMinimalCommonIterate`. -/
lemma isMinimalCommonIterate_def (g f : K[X]) :
    IsMinimalCommonIterate g f =
      (2 ≤ f.natDegree ∧ 2 ≤ g.natDegree ∧ HasCommonIterate g f ∧
        ∀ h : K[X], 2 ≤ h.natDegree → HasCommonIterate h f → g.natDegree ≤ h.natDegree) := rfl

/-- Characterization of `PaperLib.Polynomial.IsMinimalCommonIterate`. -/
@[grind =] lemma isMinimalCommonIterate_iff {g f : K[X]} :
    IsMinimalCommonIterate g f ↔
      2 ≤ f.natDegree ∧ 2 ≤ g.natDegree ∧ HasCommonIterate g f ∧
        ∀ h : K[X], 2 ≤ h.natDegree → HasCommonIterate h f → g.natDegree ≤ h.natDegree := Iff.rfl

/-- Every polynomial $f \in K[X]$ with $\mathrm{natDegree}(f) \ge 2$ admits a minimal
common-iterate representative $\tilde{f} \in K[X]$. -/
theorem exists_isMinimalCommonIterate {f : K[X]} (hf : 2 ≤ f.natDegree) :
    ∃ g : K[X], IsMinimalCommonIterate g f := by
  classical
  have hex : ∃ d : ℕ, 2 ≤ d ∧ ∃ g : K[X], g.natDegree = d ∧ HasCommonIterate g f :=
    ⟨f.natDegree, hf, f, rfl, HasCommonIterate.refl f⟩
  obtain ⟨hd, g, hg_deg, hg_comm⟩ := Nat.find_spec hex
  exact ⟨g, hf, hg_deg ▸ hd, hg_comm, fun h hh2 hh ↦
    hg_deg.symm ▸ Nat.find_min' hex ⟨hh2, h, rfl, hh⟩⟩

/-- Every minimal common-iterate representative has natural degree at least $2$. -/
theorem IsMinimalCommonIterate.two_le_natDegree {g f : K[X]}
    (h : IsMinimalCommonIterate g f) : 2 ≤ g.natDegree := h.2.1

/-- Every minimal common-iterate representative of $f$ shares a common iterate with $f$. -/
theorem IsMinimalCommonIterate.hasCommonIterate {g f : K[X]}
    (h : IsMinimalCommonIterate g f) : HasCommonIterate g f := h.2.2.1

/-- Every minimal common-iterate representative $\tilde{f}$ of $f$ has natural degree equal to
`PaperLib.Polynomial.minCommonIterateDeg f`. -/
theorem IsMinimalCommonIterate.natDegree_eq_minCommonIterateDeg {g f : K[X]}
    (h : IsMinimalCommonIterate g f) : g.natDegree = minCommonIterateDeg f := by
  classical
  simp only [minCommonIterateDeg, h.1, ↓reduceDIte]
  have hex : ∃ d : ℕ, 2 ≤ d ∧ ∃ g : K[X], g.natDegree = d ∧ HasCommonIterate g f :=
    ⟨f.natDegree, h.1, f, rfl, HasCommonIterate.refl f⟩
  obtain ⟨hd, g₀, hg₀_deg, hg₀_comm⟩ := Nat.find_spec hex
  exact le_antisymm (hg₀_deg ▸ h.2.2.2 g₀ (hg₀_deg ▸ hd) hg₀_comm)
    (Nat.find_min' hex ⟨h.2.1, g, rfl, h.2.2.1⟩)

/-- For every polynomial $f \in K[X]$ with $\mathrm{natDegree}(f) \ge 2$, we have
$2 \le \mathrm{minCommonIterateDeg}(f)$. -/
theorem two_le_minCommonIterateDeg {f : K[X]} (hf : 2 ≤ f.natDegree) :
    2 ≤ minCommonIterateDeg f := by
  obtain ⟨g, hg⟩ := exists_isMinimalCommonIterate hf
  exact hg.natDegree_eq_minCommonIterateDeg ▸ hg.two_le_natDegree

/-- For every polynomial $f \in K[X]$ with $\mathrm{natDegree}(f) \ge 2$, we have
$\mathrm{minCommonIterateDeg}(f) \le \mathrm{natDegree}(f)$. -/
theorem minCommonIterateDeg_le_natDegree {f : K[X]} (hf : 2 ≤ f.natDegree) :
    minCommonIterateDeg f ≤ f.natDegree := by
  obtain ⟨g, hg⟩ := exists_isMinimalCommonIterate hf
  rw [← hg.natDegree_eq_minCommonIterateDeg]
  exact hg.2.2.2 f hf (HasCommonIterate.refl f)

end MinimalCommonIterate

end PaperLib.Polynomial
