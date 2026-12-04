/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.RingTheory.PowerSeries.GOperator

import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.Order.Field.Power
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.NumberTheory.NumberField.Ideal.KummerDedekind
import Mathlib.RingTheory.Polynomial.Pochhammer
import Mathlib.Topology.Order.Basic
import TauCeti.FieldTheory.Galois.GaloisClosure
import TauCeti.NumberTheory.Chebotarev.PrimeCounting.SplitsCompletely
import TauCeti.NumberTheory.NumberField.FiniteGaloisIntermediateField
import TauCeti.NumberTheory.NumberField.Ideal.IntegersRat
import TauCeti.NumberTheory.NumberField.RamifiedPrimes

/-!
# Fischler–Rivoal Classification of First-Order $G$-Operators

This module establishes the Fischler–Rivoal characterization of first-order $G$-operators with
simple poles over $\overline{\mathbb{Q}}$, together with distinguished-zero-root specializations
and concrete positive and negative sharpness witnesses, proved under standard Lean axioms.

## Main definitions

* `PaperLib.GOperator.frPositiveWitnessOp`: concrete order-one differential operator witness
  $-z(z - 1)\partial_z + (z - 1/2)$ with rational residues $\rho_0 = \rho_1 = 1/2$.

## Main results

* `PaperLib.GOperator.int_pow_two_mul_choose_rat`: $(q^2)^c \binom{p / q}{c} \in \mathbb{Z}$
  for all $p \in \mathbb{Z}$, $q \in \mathbb{Z}_{\ge 1}$, and $c \in \mathbb{N}$.
* `PaperLib.GOperator.isGOperator_frDiffOp_of_forall_mem_rat`,
  `PaperLib.GOperator.not_isGOperator_frDiffOp_of_notMem_rat`,
  `PaperLib.GOperator.isGOperator_orderOne_iff`:
  $D = -a(z)\partial_z + b(z)$ with simple poles $\alpha_i$ is a $G$-operator if and only if
  every partial-fraction residue $\rho_i$ belongs to $\mathbb{Q}$, proved via Kummer–Dedekind
  prime splitting and Chebotarev's natural-density theorem.
* `PaperLib.GOperator.frResidue_eq_of_zero`, `PaperLib.GOperator.frResidue_last_eq_of_zero`,
  `PaperLib.GOperator.forall_frResidue_mem_rat_iff_zeroRoot`,
  `PaperLib.GOperator.isGOperator_orderOne_iff_zeroRoot`,
  `PaperLib.GOperator.isGOperator_orderOne_iff_of_zero_mem_range`: distinguished-zero-root
  specializations.
* `PaperLib.GOperator.isGOperator_frPositiveWitnessOp`,
  `PaperLib.GOperator.exists_not_isGOperator_frIrrationalGamma`,
  `PaperLib.GOperator.exists_not_isGOperator_frIrrationalBeta`: positive and irrational-residue
  sharpness witnesses.

## References

* Y. André, *G-Functions and Geometry*, Vieweg, Braunschweig, 1989.
  `doi:10.1007/978-3-663-14108-2`.
* D. V. Chudnovsky and G. V. Chudnovsky, *Applications of Padé approximations to the
  Grothendieck conjecture on linear differential equations*, in *Number Theory (New York,
  1983–84)*, Springer-Verlag, Berlin, 1985. `doi:10.1007/bfb0074601`.
* S. Fischler and T. Rivoal, *Arithmetic theory of $E$-operators*, Journal de l'École
  polytechnique — Mathématiques (classification of first-order $G$-operators).
* N. M. Katz, *Algebraic solutions of differential equations ($p$-curvature and the Hodge
  filtration)*, Inventiones Mathematicae **18** (1972), 1–118. `doi:10.1007/bf01389714`.
-/

public section

open scoped Polynomial BigOperators NumberField

namespace PaperLib.GOperator

open _root_.GOperator

/-! ### 1. Fischler–Rivoal characterization of first-order $G$-operators -/

section FischlerRivoalTheorem

private lemma factorial_dvd_pow_mul_prod_sub (p : ℤ) (q : ℕ) (hq : 0 < q) (c : ℕ) :
    (c.factorial : ℤ) ∣ (q : ℤ) ^ c * ∏ t ∈ Finset.range c, (p - (t : ℤ) * q) := by
  set P : ℤ := (q : ℤ) ^ c * ∏ t ∈ Finset.range c, (p - (t : ℤ) * q)
  rw [Int.ofNat_dvd_left]
  by_cases hP : P = 0
  · simp [hP]
  have hP_abs : P.natAbs = q ^ c * ∏ t ∈ Finset.range c, (p - (t : ℤ) * q).natAbs := by
    simp only [P, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast, Int.natAbs_prod]
  have hP_pos : P.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hP
  have h_term_ne : ∀ t ∈ Finset.range c, (p - (t : ℤ) * q).natAbs ≠ 0 := fun t ht h0 ↦
    hP (by dsimp only [P]; rw [Finset.prod_eq_zero ht (Int.natAbs_eq_zero.mp h0), mul_zero])
  rw [← Nat.factorization_le_iff_dvd (Nat.factorial_ne_zero c) hP_pos]
  intro ℓ
  by_cases hℓ : ℓ.Prime
  · -- Step 1: Bound `v_ℓ(c!) ≤ c` via Legendre's formula and handle `ℓ ∣ q`.
    have hfact_le : (c.factorial).factorization ℓ ≤ c :=
      (Nat.factorization_factorial_le_div_pred hℓ c).trans (Nat.div_le_self c (ℓ - 1))
    by_cases hℓq : ℓ ∣ q
    · have h2 : c ≤ (q ^ c).factorization ℓ := by
        rw [Nat.factorization_pow, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
        exact le_mul_of_one_le_right (Nat.zero_le c)
          ((hℓ.dvd_iff_one_le_factorization hq.ne').mp hℓq)
      exact hfact_le.trans (h2.trans ((Nat.factorization_le_iff_dvd
        (pow_ne_zero c hq.ne') hP_pos).mpr (hP_abs ▸ dvd_mul_right _ _) ℓ))
    · -- Step 2: For `ℓ ∤ q`, solve `p + r q ≡ 0 (mod ℓ^{c+1})` and compare `p - t q` with `r + t`.
      cases c with
      | zero => simp
      | succ c =>
        set c' := c + 1; set E := ℓ ^ (c' + 1)
        have hE_pos : 0 < E := pow_pos hℓ.pos (c' + 1)
        have hcop : Nat.Coprime q E :=
          (hℓ.coprime_iff_not_dvd.mpr hℓq).symm.pow_right (c' + 1)
        have : NeZero E := ⟨hE_pos.ne'⟩
        let u := (ZMod.unitOfCoprime q hcop)⁻¹
        let r : ℕ := (-(p : ZMod E) * (u : ZMod E)).val
        have hr_cong : (E : ℤ) ∣ p + (r : ℤ) * q := by
          rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
          have hu_mul : (u : ZMod E) * (q : ZMod E) = 1 := by simp [u, ZMod.coe_unitOfCoprime]
          simp only [r, Int.cast_add, Int.cast_mul, Int.cast_natCast]
          rw [ZMod.natCast_val, ZMod.cast_id E]
          linear_combination -(p : ZMod E) * hu_mul
        by_cases h_hit : ∃ t ∈ Finset.range c', E ∣ r + t
        · rcases h_hit with ⟨t, ht, hEt⟩
          have h_dvd_t : (E : ℤ) ∣ p - (t : ℤ) * q := by
            rw [show p - (t : ℤ) * q = (p + (r : ℤ) * q) - (q : ℤ) * ((r + t : ℕ) : ℤ) by
              push_cast; ring]
            exact dvd_sub hr_cong (dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr hEt) _)
          have h_fac1 : c' + 1 ≤ (p - (t : ℤ) * q).natAbs.factorization ℓ :=
            (hℓ.pow_dvd_iff_le_factorization (h_term_ne t ht)).mp
              (Int.ofNat_dvd_left.mp (Int.natAbs_dvd.mpr h_dvd_t))
          have h_fac2 := (Nat.factorization_le_iff_dvd (h_term_ne t ht) hP_pos).mpr
            (hP_abs ▸ dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ ht) _)
          exact hfact_le.trans ((Nat.le_succ c').trans (h_fac1.trans (h_fac2 ℓ)))
        · push Not at h_hit
          have hr_pos : 0 < r := Nat.pos_of_ne_zero fun hr0 ↦
            h_hit 0 (Finset.mem_range.mpr (Nat.succ_pos c)) (by simp [hr0])
          have h_each : ∀ t ∈ Finset.range c',
              (r + t).factorization ℓ ≤ (p - (t : ℤ) * q).natAbs.factorization ℓ := fun t ht ↦ by
            set e := (r + t).factorization ℓ
            have he_le : e ≤ c' := by
              by_contra he_gt
              exact h_hit t ht ((Nat.pow_dvd_pow ℓ (by omega : c' + 1 ≤ e)).trans
                (Nat.ordProj_dvd (r + t) ℓ))
            have h_dvd_t : (ℓ ^ e : ℤ) ∣ p - (t : ℤ) * q := by
              rw [show p - (t : ℤ) * q = (p + (r : ℤ) * q) - (q : ℤ) * ((r + t : ℕ) : ℤ) by
                push_cast; ring]
              exact dvd_sub
                ((Int.natCast_dvd_natCast.mpr (Nat.pow_dvd_pow ℓ (by omega : e ≤ c' + 1))).trans
                  hr_cong)
                (dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr (Nat.ordProj_dvd (r + t) ℓ)) _)
            exact (hℓ.pow_dvd_iff_le_factorization (h_term_ne t ht)).mp
              (Int.ofNat_dvd_left.mp (Int.natAbs_dvd.mpr h_dvd_t))
          have h_fact_dvd : c'.factorial ∣ ∏ t ∈ Finset.range c', (r + t) := by
            have h_desc : (r + c' - 1).descFactorial c' = ∏ t ∈ Finset.range c', (r + t) := by
              rw [Nat.descFactorial_eq_prod_range, ← Finset.prod_range_reflect]
              exact Finset.prod_congr rfl fun t ht ↦ by have := Finset.mem_range.mp ht; omega
            rw [← h_desc, Nat.descFactorial_eq_factorial_mul_choose]; exact dvd_mul_right _ _
          have h_fac_fact := (Nat.factorization_le_iff_dvd (Nat.factorial_ne_zero c')
            (Finset.prod_ne_zero_iff.mpr fun t _ ↦ by omega)).mpr h_fact_dvd ℓ
          rw [Nat.factorization_prod (fun t _ ↦ by omega),
            Finsupp.coe_finsetSum, Finset.sum_apply] at h_fac_fact
          have h_sum_le : (∑ t ∈ Finset.range c', (r + t).factorization ℓ) ≤
              (∏ t ∈ Finset.range c', (p - (t : ℤ) * q).natAbs).factorization ℓ := by
            rw [Nat.factorization_prod (fun t ht ↦ h_term_ne t ht),
              Finsupp.coe_finsetSum, Finset.sum_apply]
            exact Finset.sum_le_sum h_each
          exact h_fac_fact.trans (h_sum_le.trans ((Nat.factorization_le_iff_dvd
            (Finset.prod_ne_zero_iff.mpr fun t ht ↦ h_term_ne t ht) hP_pos).mpr
            (hP_abs ▸ dvd_mul_left _ _) ℓ))
  · simp [Nat.factorization_eq_zero_of_not_prime _ hℓ]

/-- Prime-power denominator bound for generalized binomial coefficients at rational arguments:
$(q^2)^c \binom{p / q}{c} \in \mathbb{Z}$ for all $p \in \mathbb{Z}$, $q \in \mathbb{Z}_{\ge 1}$,
and $c \in \mathbb{N}$. -/
theorem int_pow_two_mul_choose_rat (p : ℤ) (q : ℕ) (hq : 0 < q) (c : ℕ) :
    ∃ z : ℤ, (z : ℚ) = ((q : ℚ) ^ 2) ^ c * Ring.choose ((p : ℚ) / q) c := by
  have hq_ne : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  have h_poch : ∀ m : ℕ, (q : ℚ) ^ m * (descPochhammer ℤ m).smeval ((p : ℚ) / q) =
      ((∏ t ∈ Finset.range m, (p - (t : ℤ) * q) : ℤ) : ℚ) := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [descPochhammer_succ_right, Polynomial.smeval_mul, Polynomial.smeval_sub,
        Polynomial.smeval_X, Polynomial.smeval_natCast, Finset.prod_range_succ, pow_succ]
      simp only [pow_one, nsmul_eq_mul, pow_zero, mul_one]
      calc (q : ℚ) ^ m * (q : ℚ) *
            ((descPochhammer ℤ m).smeval ((p : ℚ) / q) * ((p : ℚ) / q - m))
          = ((q : ℚ) ^ m * (descPochhammer ℤ m).smeval ((p : ℚ) / q)) *
              ((q : ℚ) * ((p : ℚ) / q - m)) := by ring
        _ = ((∏ t ∈ Finset.range m, (p - (t : ℤ) * q) : ℤ) : ℚ) *
              ((p - (m : ℤ) * q : ℤ) : ℚ) := by
          rw [ih]; congr 1; push_cast; field_simp
        _ = _ := by rw [← Int.cast_mul]
  obtain ⟨z, hz⟩ := factorial_dvd_pow_mul_prod_sub p q hq c
  refine ⟨z, ?_⟩
  rw [Ring.choose_eq_smul, smul_eq_mul]
  have hfact_ne : (c.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero c)
  calc (z : ℚ) = ((c.factorial : ℚ))⁻¹ * ((c.factorial * z : ℤ) : ℚ) := by
        rw [Int.cast_mul, Int.cast_natCast, inv_mul_cancel_left₀ hfact_ne]
    _ = ((c.factorial : ℚ))⁻¹ *
          (((q : ℤ) ^ c * ∏ t ∈ Finset.range c, (p - (t : ℤ) * q) : ℤ) : ℚ) := by rw [← hz]
    _ = ((q : ℚ) ^ 2) ^ c * ((c.factorial : ℚ)⁻¹ *
          (descPochhammer ℤ c).smeval ((p : ℚ) / q)) := by
        rw [Int.cast_mul, Int.cast_pow, Int.cast_natCast, ← h_poch c]; ring

private lemma isIntegral_coeff_prod {ι : Type*} {R S : Type*} [CommRing R] [CommRing S]
    [Algebra R S] (t : Finset ι) (f : ι → S[X])
    (hf : ∀ j ∈ t, ∀ u, IsIntegral R ((f j).coeff u)) (u : ℕ) :
    IsIntegral R ((∏ j ∈ t, f j).coeff u) := by
  classical
  induction t using Finset.induction_on generalizing u with
  | empty =>
    rw [Finset.prod_empty, Polynomial.coeff_one]
    split_ifs <;> [exact isIntegral_one; exact isIntegral_zero]
  | insert a t ha ih =>
    rw [Finset.prod_insert ha, Polynomial.coeff_mul]
    exact IsIntegral.sum _ fun uv _ ↦ (hf a (Finset.mem_insert_self a t) uv.1).mul
      (ih (fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)) uv.2)

/-- **Fischler–Rivoal sufficiency**: if every simple-pole residue `frResidue α β γ i` belongs to
$\mathbb{Q}$, then the order-one operator `frDiffOp α β γ` is a $G$-operator. -/
theorem isGOperator_frDiffOp_of_forall_mem_rat {m : ℕ} (hm : 1 ≤ m)
    {α : Fin m → AlgebraicClosure ℚ} (hα : Function.Injective α)
    (β : Fin (m - 1) → AlgebraicClosure ℚ) (γ : AlgebraicClosure ℚ)
    (hρ : ∀ i : Fin m, frResidue α β γ i ∈ Set.range (algebraMap ℚ (AlgebraicClosure ℚ))) :
    (frDiffOp α β γ).IsGOperator := by
  classical
  rw [(frDiffOp α β γ).isGOperator_iff_monic_clearing, frDiffOp_a, frDiffOp_b]
  -- Step 1: Choose integer clearing denominators `q i` for binomial coefficients and `M i` for
  -- `α i`.
  have h_choose_int : ∀ i : Fin m, ∃ q : ℕ, 0 < q ∧
      ∀ c : ℕ, IsIntegral ℤ (((q : AlgebraicClosure ℚ) ^ 2) ^ c *
        Ring.choose (frResidue α β γ i) c) := fun i ↦ by
    rcases hρ i with ⟨r, hr⟩; refine ⟨r.den, r.pos, fun c ↦ ?_⟩
    obtain ⟨z, hz⟩ := int_pow_two_mul_choose_rat r.num r.den r.pos c
    have h_rat : (r : ℚ) = (r.num : ℚ) / r.den := (Rat.num_div_den r).symm
    have h_eq : ((r.den : AlgebraicClosure ℚ) ^ 2) ^ c * Ring.choose (frResidue α β γ i) c =
        (z : AlgebraicClosure ℚ) := by
      rw [← hr, ← Ring.map_choose (algebraMap ℚ (AlgebraicClosure ℚ)) r c,
        ← map_natCast (algebraMap ℚ (AlgebraicClosure ℚ)) r.den, ← map_pow, ← map_pow, ← map_mul]
      nth_rw 2 [h_rat]; rw [← hz, map_intCast]
    exact h_eq ▸ isIntegral_intCast z
  choose q hq_pos hq_int using h_choose_int
  choose M hM_pos hM_int using fun i ↦ exists_pos_nat_mul_isIntegral (α i)
  let Q : ℕ := ∏ i : Fin m, q i; let M₀ : ℕ := ∏ i : Fin m, M i; let D₀ : ℕ := Q ^ 2 * M₀ ^ m
  have hD₀_pos : 0 < D₀ := mul_pos (pow_pos (Finset.prod_pos fun i _ ↦ hq_pos i) 2)
    (pow_pos (Finset.prod_pos fun i _ ↦ hM_pos i) m)
  refine ⟨(D₀ : ℝ), fun n ↦ D₀ ^ n, by exact_mod_cast hD₀_pos, fun n _hn ↦
    ⟨pow_pos hD₀_pos n, by rw [Nat.cast_pow], fun k hk i s ↦ ?_⟩⟩
  -- Step 2: Factor `D₀ ^ n` across the multinomial-binomial cleared polynomial formula.
  fin_cases i
  have hi0 : (⟨0, Nat.one_pos⟩ : Fin 1) = 0 := rfl
  rw [hi0, clearedPolyWith_frDiffOp_eq hm hα β γ k, frClearedPolyFormula_def,
    Polynomial.finsetSum_coeff, Finset.mul_sum]
  refine IsIntegral.sum _ fun c hc ↦ ?_
  have hc_sum : ∑ j : Fin m, c j = k := mem_multiIndices_iff.mp hc
  have h_Q_split : ((Q ^ 2) ^ k : AlgebraicClosure ℚ) =
      ∏ j : Fin m, ((Q : AlgebraicClosure ℚ) ^ 2) ^ (c j) := by
    rw [Finset.prod_pow_eq_pow_sum, hc_sum]
  have h_M_split : ((M₀ ^ m) ^ k : AlgebraicClosure ℚ) =
      (M₀ : AlgebraicClosure ℚ) ^ k * ∏ j : Fin m, (M₀ : AlgebraicClosure ℚ) ^ (k - c j) := by
    rw [Finset.prod_pow_eq_pow_sum]
    have h_le : ∀ j : Fin m, c j ≤ k := fun j ↦
      hc_sum ▸ Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)
    have h_add : (∑ j : Fin m, (k - c j)) + ∑ j : Fin m, c j = ∑ _j : Fin m, k := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ Nat.sub_add_cancel (h_le j)
    rw [hc_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h_add
    have _hmk : k ≤ m * k := Nat.le_mul_of_pos_left k hm
    have h_exp : k + ∑ j : Fin m, (k - c j) = m * k := by omega
    rw [← pow_add, h_exp, ← pow_mul]
  have h_poly_eq : (∏ j : Fin m,
      Polynomial.C (((Q : AlgebraicClosure ℚ) ^ 2) ^ (c j) *
        Ring.choose (frResidue α β γ j) (c j)) *
        (Polynomial.C (M₀ : AlgebraicClosure ℚ) *
          (Polynomial.X - Polynomial.C (α j))) ^ (k - c j)) =
      Polynomial.C (((Q ^ 2) ^ k : AlgebraicClosure ℚ) *
        ∏ j : Fin m, (M₀ : AlgebraicClosure ℚ) ^ (k - c j)) *
      ∏ j : Fin m, Polynomial.C (Ring.choose (frResidue α β γ j) (c j)) *
        (Polynomial.X - Polynomial.C (α j)) ^ (k - c j) := by
    simp only [mul_pow, ← Polynomial.C_pow]
    have h_term_p : ∀ x : Fin m,
        Polynomial.C (((Q : AlgebraicClosure ℚ) ^ 2) ^ (c x) *
          Ring.choose (frResidue α β γ x) (c x)) *
          (Polynomial.C ((M₀ : AlgebraicClosure ℚ) ^ (k - c x)) *
            (Polynomial.X - Polynomial.C (α x)) ^ (k - c x)) =
        Polynomial.C (((Q : AlgebraicClosure ℚ) ^ 2) ^ (c x) *
          (M₀ : AlgebraicClosure ℚ) ^ (k - c x)) *
          (Polynomial.C (Ring.choose (frResidue α β γ x) (c x)) *
            (Polynomial.X - Polynomial.C (α x)) ^ (k - c x)) := fun x ↦ by
      simp only [Polynomial.C_mul]; ring
    rw [Finset.prod_congr rfl fun x _ ↦ h_term_p x, Finset.prod_mul_distrib,
      ← map_prod Polynomial.C, Finset.prod_mul_distrib, ← h_Q_split]
  have h_dn : ((Q : AlgebraicClosure ℚ) ^ 2 * (M₀ : AlgebraicClosure ℚ) ^ m) ^ n =
      ((Q : AlgebraicClosure ℚ) ^ 2 * (M₀ : AlgebraicClosure ℚ) ^ m) ^ (n - k) *
        ((Q : AlgebraicClosure ℚ) ^ 2) ^ k * ((M₀ : AlgebraicClosure ℚ) ^ m) ^ k := by
    calc ((Q : AlgebraicClosure ℚ) ^ 2 * (M₀ : AlgebraicClosure ℚ) ^ m) ^ n
        = ((Q : AlgebraicClosure ℚ) ^ 2 * (M₀ : AlgebraicClosure ℚ) ^ m) ^ ((n - k) + k) := by
          rw [Nat.sub_add_cancel hk]
      _ = _ := by rw [pow_add, mul_pow]; ring
  have h_prod_eq : ((D₀ ^ n : ℕ) : AlgebraicClosure ℚ) *
      (∏ j : Fin m, Polynomial.C (Ring.choose (frResidue α β γ j) (c j)) *
        (Polynomial.X - Polynomial.C (α j)) ^ (k - c j)).coeff s =
      ((D₀ ^ (n - k) * M₀ ^ k : ℕ) : AlgebraicClosure ℚ) *
        (∏ j : Fin m,
          Polynomial.C (((Q : AlgebraicClosure ℚ) ^ 2) ^ (c j) *
            Ring.choose (frResidue α β γ j) (c j)) *
            (Polynomial.C (M₀ : AlgebraicClosure ℚ) *
              (Polynomial.X - Polynomial.C (α j))) ^ (k - c j)).coeff s := by
    rw [h_poly_eq, Polynomial.coeff_C_mul]
    simp only [D₀, Nat.cast_mul, Nat.cast_pow, h_dn, h_M_split]; ring
  rw [h_prod_eq]
  refine (isIntegral_natCast _).mul
    (isIntegral_coeff_prod Finset.univ _ (fun j _ u ↦ ?_) s)
  rw [Polynomial.coeff_C_mul]
  obtain ⟨r_q, hr_q⟩ := Finset.dvd_prod_of_mem q (Finset.mem_univ j)
  obtain ⟨r_M, hr_M⟩ := Finset.dvd_prod_of_mem M (Finset.mem_univ j)
  have h_c_int : IsIntegral ℤ
      (((Q : AlgebraicClosure ℚ) ^ 2) ^ (c j) * Ring.choose (frResidue α β γ j) (c j)) := by
    have hQ_eq : ((Q : AlgebraicClosure ℚ) ^ 2) ^ (c j) =
        (((r_q ^ 2) ^ (c j) : ℕ) : AlgebraicClosure ℚ) *
          ((q j : AlgebraicClosure ℚ) ^ 2) ^ (c j) := by
      dsimp only [Q]; rw [hr_q, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow]; ring
    rw [hQ_eq, mul_assoc]; exact (isIntegral_natCast _).mul (hq_int j (c j))
  have hM₀_int : IsIntegral ℤ ((M₀ : AlgebraicClosure ℚ) * α j) := by
    dsimp only [M₀]; rw [hr_M, mul_comm (M j) r_M, Nat.cast_mul, mul_assoc]
    exact (isIntegral_natCast r_M).mul (hM_int j)
  refine h_c_int.mul (isIntegral_coeff_pow (fun m' ↦ ?_) (k - c j) u)
  rw [mul_sub, ← Polynomial.C_mul, Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_X,
    Polynomial.coeff_C]
  split_ifs <;> simp [isIntegral_natCast, isIntegral_zero, hM₀_int, IsIntegral.sub]

private lemma exists_pos_nat_mul_choose_isIntegral_of_isGOperator {m : ℕ} (hm : 1 ≤ m)
    {α : Fin m → AlgebraicClosure ℚ} (hα : Function.Injective α)
    (β : Fin (m - 1) → AlgebraicClosure ℚ) (γ : AlgebraicClosure ℚ)
    (hG : (frDiffOp α β γ).IsGOperator) (i : Fin m) :
    ∃ (C : ℝ) (d : ℕ → ℕ) (B : ℕ), 1 ≤ C ∧ 0 < B ∧
      ∀ n, 1 ≤ n → 0 < d n ∧ (d n : ℝ) ≤ C ^ n ∧
        ∀ k ≤ n, IsIntegral ℤ
          (((B ^ n * d n : ℕ) : AlgebraicClosure ℚ) * Ring.choose (frResidue α β γ i) k) := by
  rw [(frDiffOp α β γ).isGOperator_iff_monic_clearing, frDiffOp_a, frDiffOp_b] at hG
  rcases hG with ⟨C, d, hC, hd⟩
  obtain ⟨M, hM_pos, hM_int⟩ := exists_pos_nat_mul_isIntegral (α i)
  have h_deriv_ne : (frA α).derivative.eval (α i) ≠ 0 := by
    rw [eval_derivative_frA]
    exact Finset.prod_ne_zero_iff.mpr fun j hj ↦
      sub_ne_zero.mpr (hα.ne (Finset.ne_of_mem_erase hj).symm)
  obtain ⟨N, hN_pos, hN_int⟩ := exists_pos_nat_mul_isIntegral ((frA α).derivative.eval (α i))⁻¹
  let B : ℕ := M ^ (m - 1) * N
  refine ⟨C, d, B, hC, mul_pos (pow_pos hM_pos (m - 1)) hN_pos, fun n hn ↦ ?_⟩
  rcases hd n hn with ⟨hd_pos, hd_le, hd_int⟩
  refine ⟨hd_pos, hd_le, fun k hk ↦ ?_⟩
  have hdeg_le : (frClearedPolyFormula α β γ k).natDegree ≤ (m - 1) * k := by
    rw [frClearedPolyFormula_def]
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun c hc ↦ ?_
    have hc_sum : ∑ j : Fin m, c j = k := mem_multiIndices_iff.mp hc
    have h_le : ∀ j : Fin m, c j ≤ k := fun j ↦
      hc_sum ▸ Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)
    refine (Polynomial.natDegree_prod_le _ _).trans ((Finset.sum_le_sum
      (g := fun j : Fin m ↦ k - c j) fun j _ ↦
      (Polynomial.natDegree_C_mul_le _ _).trans
        (Polynomial.natDegree_pow_le.trans (by simp))).trans ?_)
    have h_add : ∑ j : Fin m, ((k - c j) + c j) = ∑ _j : Fin m, k :=
      Finset.sum_congr rfl fun j _ ↦ Nat.sub_add_cancel (h_le j)
    rw [Finset.sum_add_distrib, hc_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul] at h_add
    rw [Nat.sub_mul, one_mul]; exact (Nat.eq_sub_of_add_eq h_add).le
  have h_poly_int : IsIntegral ℤ
      (((M ^ ((m - 1) * k) * d n : ℕ) : AlgebraicClosure ℚ) *
        (frClearedPolyFormula α β γ k).eval (α i)) := by
    rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hdeg_le), Finset.mul_sum]
    refine IsIntegral.sum _ fun s hs ↦ ?_
    have hs_le : s ≤ (m - 1) * k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
    have h_exp : (M : AlgebraicClosure ℚ) ^ ((m - 1) * k - s) * (M : AlgebraicClosure ℚ) ^ s =
        (M : AlgebraicClosure ℚ) ^ ((m - 1) * k) := by rw [← pow_add, Nat.sub_add_cancel hs_le]
    rw [show (((M ^ ((m - 1) * k) * d n : ℕ) : AlgebraicClosure ℚ)) *
        ((frClearedPolyFormula α β γ k).coeff s * α i ^ s) =
        ((d n : AlgebraicClosure ℚ) * (frClearedPolyFormula α β γ k).coeff s) *
          ((M ^ ((m - 1) * k - s) : ℕ) : AlgebraicClosure ℚ) *
          ((M : AlgebraicClosure ℚ) * α i) ^ s by
      simp only [Nat.cast_mul, Nat.cast_pow, mul_pow]; rw [← h_exp]; ring]
    have h_c_int := hd_int k hk 0 s
    rw [clearedPolyWith_frDiffOp_eq hm hα β γ k] at h_c_int
    exact (h_c_int.mul (isIntegral_natCast _)).mul (hM_int.pow s)
  have h_eval_int : IsIntegral ℤ
      (((M ^ ((m - 1) * k) * N ^ k * d n : ℕ) : AlgebraicClosure ℚ) *
        Ring.choose (frResidue α β γ i) k) := by
    have h_inv : ((frA α).derivative.eval (α i)) ^ k *
        (((frA α).derivative.eval (α i))⁻¹) ^ k = 1 := by
      rw [← mul_pow, mul_inv_cancel₀ h_deriv_ne, one_pow]
    have h_eq : (((M ^ ((m - 1) * k) * N ^ k * d n : ℕ) : AlgebraicClosure ℚ) *
        Ring.choose (frResidue α β γ i) k) =
        (((M ^ ((m - 1) * k) * d n : ℕ) : AlgebraicClosure ℚ) *
          (frClearedPolyFormula α β γ k).eval (α i)) *
          ((N : AlgebraicClosure ℚ) * ((frA α).derivative.eval (α i))⁻¹) ^ k := by
      rw [eval_frClearedPolyFormula]; simp only [Nat.cast_mul, Nat.cast_pow, mul_pow]
      calc (M : AlgebraicClosure ℚ) ^ ((m - 1) * k) * (N : AlgebraicClosure ℚ) ^ k *
            (d n : AlgebraicClosure ℚ) * Ring.choose (frResidue α β γ i) k
          = (M : AlgebraicClosure ℚ) ^ ((m - 1) * k) * (N : AlgebraicClosure ℚ) ^ k *
              (d n : AlgebraicClosure ℚ) * Ring.choose (frResidue α β γ i) k *
              (((frA α).derivative.eval (α i)) ^ k *
                (((frA α).derivative.eval (α i))⁻¹) ^ k) := by rw [h_inv, mul_one]
        _ = _ := by ring
    exact h_eq ▸ h_poly_int.mul (hN_int.pow k)
  have h_e1 : (M : AlgebraicClosure ℚ) ^ ((m - 1) * (n - k)) *
      (M : AlgebraicClosure ℚ) ^ ((m - 1) * k) =
      (M : AlgebraicClosure ℚ) ^ ((m - 1) * n) := by
    rw [← pow_add, ← Nat.mul_add, Nat.sub_add_cancel hk]
  have h_e2 : (N : AlgebraicClosure ℚ) ^ (n - k) * (N : AlgebraicClosure ℚ) ^ k =
      (N : AlgebraicClosure ℚ) ^ n := by rw [← pow_add, Nat.sub_add_cancel hk]
  rw [show (((B ^ n * d n : ℕ) : AlgebraicClosure ℚ) * Ring.choose (frResidue α β γ i) k) =
      (((M ^ ((m - 1) * (n - k)) * N ^ (n - k) : ℕ) : AlgebraicClosure ℚ)) *
        (((M ^ ((m - 1) * k) * N ^ k * d n : ℕ) : AlgebraicClosure ℚ) *
          Ring.choose (frResidue α β γ i) k) by
    simp only [B, Nat.cast_mul, Nat.cast_pow, mul_pow, ← pow_mul]; rw [← h_e1, ← h_e2]; ring]
  exact (isIntegral_natCast _).mul h_eval_int

private lemma exists_heightOneSpectrum_notMem_of_not_split {E : Type*} [Field E] [NumberField E]
    (θ : 𝓞 E) (q₀ : ℕ) {p : ℕ} (hp : p.Prime)
    (hp_exp : ¬ p ∣ NumberField.RingOfIntegers.exponent θ)
    (hp_unram : p ∉ NumberField.ramifiedPrimes E)
    (hp_nonsplit : ((Ideal.span {(p : ℤ)}).primesOver (𝓞 E)).ncard ≠ Module.finrank ℚ E) :
    ∃ v : IsDedekindDomain.HeightOneSpectrum (𝓞 E),
      v.asIdeal.LiesOver (Ideal.span {(p : ℤ)}) ∧ v.asIdeal.ramificationIdx ℤ = 1 ∧
      ∀ t : ℕ, θ - ((t * q₀ : ℕ) : 𝓞 E) ∉ v.asIdeal := by
  classical
  have hP_prime : (Ideal.span {(p : ℤ)}).IsPrime :=
    (Ideal.span_singleton_prime (Int.natCast_ne_zero.mpr hp.ne_zero)).mpr
      (Nat.prime_iff_prime_int.mp hp)
  have h_not_all : ¬ ∀ Q ∈ (Ideal.span {(p : ℤ)}).primesOver (𝓞 E),
      Q.ramificationIdx ℤ = 1 ∧ Q.inertiaDeg ℤ = 1 := by
    rw [← Ideal.ncard_primesOver_eq_finrank_iff_forall_ramificationIdx_eq_one_and_inertiaDeg_eq_one,
      NumberField.RingOfIntegers.rank]
    exact hp_nonsplit
  push Not at h_not_all
  obtain ⟨Q, hQ, hQ_not⟩ := h_not_all
  have hQ_prime : Q.IsPrime := hQ.1
  have hQ_over : Q.LiesOver (Ideal.span {(p : ℤ)}) := hQ.2
  have hunr_in : Algebra.IsUnramifiedIn (𝓞 E) (Ideal.span {(p : ℤ)}) := by
    have h := NumberField.mem_ramifiedPrimes_iff.not.mp hp_unram
    tauto
  have hunr_at : Algebra.IsUnramifiedAt ℤ Q := hunr_in Q hQ_prime hQ_over
  have hQ_ram : Q.ramificationIdx ℤ = 1 := Ideal.ramificationIdx_eq_one Q ℤ
  have hQ_inertia_ge : 2 ≤ Q.inertiaDeg ℤ := by
    have hpos := Ideal.inertiaDeg_pos Q ℤ
    have hne : Q.inertiaDeg ℤ ≠ 1 := fun h1 ↦ hQ_not hQ_ram h1
    omega
  have hQ_ne_bot : Q ≠ ⊥ := fun h_bot ↦ by
    have h_over := Q.over_def (Ideal.span {(p : ℤ)})
    rw [h_bot, Ideal.under_bot, Ideal.span_singleton_eq_bot] at h_over
    exact hp.ne_zero (Int.natCast_eq_zero.mp h_over)
  refine ⟨⟨Q, hQ_prime, hQ_ne_bot⟩, hQ_over, hQ_ram, fun t ht ↦ ?_⟩
  have : Fact p.Prime := ⟨hp⟩
  let Qpair : (Ideal.span {(p : ℤ)}).primesOver (𝓞 E) := ⟨Q, hQ⟩
  let Qbar := (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod hp_exp Qpair).1
  have hQbar_mem : Qbar ∈ NumberField.RingOfIntegers.monicFactorsMod θ p :=
    (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod hp_exp Qpair).2
  have h_map_surj : Function.Surjective (Polynomial.map (Int.castRingHom (ZMod p))) :=
    Polynomial.map_surjective _ (ZMod.ringHom_surjective (Int.castRingHom (ZMod p)))
  obtain ⟨Qpoly, hQpoly⟩ := h_map_surj Qbar
  have hQpoly_mem :
      Qpoly.map (Int.castRingHom (ZMod p)) ∈ NumberField.RingOfIntegers.monicFactorsMod θ p :=
    hQpoly ▸ hQbar_mem
  have hQ_span : Q = Ideal.span {(p : 𝓞 E), Polynomial.aeval θ Qpoly} := by
    have h_symm := NumberField.Ideal.primesOverSpanEquivMonicFactorsMod_symm_apply_eq_span
      hp_exp hQpoly_mem
    have h_sub : (⟨Qpoly.map (Int.castRingHom (ZMod p)), hQpoly_mem⟩ :
        NumberField.RingOfIntegers.monicFactorsMod θ p) =
        NumberField.Ideal.primesOverSpanEquivMonicFactorsMod hp_exp Qpair :=
      Subtype.ext hQpoly
    have h_eq : (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod hp_exp).symm
        ⟨Qpoly.map (Int.castRingHom (ZMod p)), hQpoly_mem⟩ = Qpair := by
      rw [h_sub, Equiv.symm_apply_apply]
    exact (congrArg Subtype.val h_eq).symm.trans h_symm
  have hQbar_deg : Qbar.natDegree = Q.inertiaDeg ℤ :=
    (NumberField.Ideal.inertiaDeg_primesOverSpanEquivMonicFactorsMod_apply hp_exp Qpair).symm
  let Rpoly : ℤ[X] := Polynomial.X - Polynomial.C ((t * q₀ : ℕ) : ℤ)
  have hR_mem : Polynomial.aeval θ Rpoly ∈ Ideal.span {(p : 𝓞 E), Polynomial.aeval θ Qpoly} := by
    rw [← hQ_span]; simpa [Rpoly] using ht
  obtain ⟨u₁, u₂, hu⟩ := Ideal.mem_span_pair.mp hR_mem
  let equivQuot := NumberField.RingOfIntegers.ZModXQuotSpanEquivQuotSpan hp_exp
  obtain ⟨Vbar, hVbar⟩ := equivQuot.surjective (Ideal.Quotient.mk (Ideal.span {(p : 𝓞 E)}) u₂)
  obtain ⟨Vpoly, hVpoly⟩ := h_map_surj (Quotient.out Vbar)
  have hV_quot : Ideal.Quotient.mk (Ideal.span {(p : 𝓞 E)}) (Polynomial.aeval θ Vpoly) =
      Ideal.Quotient.mk (Ideal.span {(p : 𝓞 E)}) u₂ := by
    rw [← NumberField.RingOfIntegers.ZModXQuotSpanEquivQuotSpan_mk_apply hp_exp Vpoly, hVpoly,
      Ideal.Quotient.mk_out, hVbar]
  have h_sub_mem : Polynomial.aeval θ (Rpoly - Vpoly * Qpoly) ∈ Ideal.span {(p : 𝓞 E)} := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_mul, ← hu]
    have hp0 : Ideal.Quotient.mk (Ideal.span {(p : 𝓞 E)}) (p : 𝓞 E) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
    simp [hp0, hV_quot]
  have h_quot_zero : Ideal.Quotient.mk
      (Ideal.span {(minpoly ℤ θ).map (Int.castRingHom (ZMod p))})
      ((Rpoly - Vpoly * Qpoly).map (Int.castRingHom (ZMod p))) = 0 := by
    apply equivQuot.injective
    rw [NumberField.RingOfIntegers.ZModXQuotSpanEquivQuotSpan_mk_apply,
      Ideal.Quotient.eq_zero_iff_mem.mpr h_sub_mem, map_zero]
  have h_dvd_R : Qbar ∣ Rpoly.map (Int.castRingHom (ZMod p)) := by
    have h_dvd_Q : Qbar ∣ (Rpoly - Vpoly * Qpoly).map (Int.castRingHom (ZMod p)) :=
      (NumberField.RingOfIntegers.monicFactorsMod_dvd_map_minpoly ⟨Qbar, hQbar_mem⟩).trans
        (Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp h_quot_zero))
    rw [Polynomial.map_sub, Polynomial.map_mul, hQpoly] at h_dvd_Q
    exact (dvd_sub_left (dvd_mul_left Qbar _)).mp h_dvd_Q
  have hR_eq : Rpoly.map (Int.castRingHom (ZMod p)) =
      Polynomial.X - Polynomial.C (((t * q₀ : ℕ) : ℤ) : ZMod p) := by simp [Rpoly]
  have h_deg_le := Polynomial.natDegree_le_of_dvd h_dvd_R
    (by rw [hR_eq]; exact Polynomial.X_sub_C_ne_zero _)
  rw [hR_eq, Polynomial.natDegree_X_sub_C, hQbar_deg] at h_deg_le
  omega

private lemma valuation_natCast_eq_exp_neg_factorization {E : Type*} [Field E] [NumberField E]
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 E)) {p : ℕ} (hp : p.Prime)
    (hv_over : v.asIdeal.LiesOver (Ideal.span {(p : ℤ)}))
    (hv_ram : v.asIdeal.ramificationIdx ℤ = 1) {m : ℕ} (hm : 0 < m) :
    v.valuation E (m : E) = WithZero.exp (-((m.factorization p : ℕ) : ℤ)) := by
  let e := m.factorization p; let r := m / p ^ e
  have hr : m = p ^ e * r := (Nat.mul_div_cancel' (Nat.ordProj_dvd m p)).symm
  have hp_ndvd_r : ¬ p ∣ r := by
    rintro ⟨r', hr'⟩
    have h_dvd : p ^ (e + 1) ∣ m := ⟨r', by rw [hr, hr', pow_succ]; ring⟩
    have hle := (hp.pow_dvd_iff_le_factorization hm.ne').mp h_dvd
    omega
  have hr_notMem : (r : 𝓞 E) ∉ v.asIdeal := fun hr_mem ↦ by
    have hr_int : (r : ℤ) ∈ v.asIdeal.comap (algebraMap ℤ (𝓞 E)) := by
      simpa [Ideal.mem_comap] using hr_mem
    rw [← Ideal.under_def, ← v.asIdeal.over_def (Ideal.span {(p : ℤ)}), Ideal.mem_span_singleton,
      Int.natCast_dvd_natCast] at hr_int
    exact hp_ndvd_r hr_int
  have hv_r : v.intValuation (r : 𝓞 E) = 1 :=
    (IsDedekindDomain.HeightOneSpectrum.intValuation_eq_one_iff).mpr hr_notMem
  have hv_p : v.intValuation (p : 𝓞 E) = WithZero.exp (-1) := by
    rw [IsDedekindDomain.HeightOneSpectrum.intValuation_natCast_eq_exp_neg_ramificationIdx v,
      hv_ram, Nat.cast_one]
  have hm_eq : (m : E) = algebraMap (𝓞 E) E ((p : 𝓞 E) ^ e * (r : 𝓞 E)) := by
    simp only [map_mul, map_pow, map_natCast]; exact_mod_cast hr
  rw [hm_eq, v.valuation_of_algebraMap, map_mul, map_pow, hv_p, hv_r, mul_one,
    ← WithZero.exp_nsmul, smul_neg, nsmul_one]

private lemma pow_dvd_of_choose_isIntegral {E : Type*} [Field E] [NumberField E]
    (θ : 𝓞 E) (ρ_E : E) (q₀ : ℕ) (hθ_eq : (q₀ : E) * ρ_E = (θ : E))
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 E)) {p : ℕ} (hp : p.Prime)
    (hv_over : v.asIdeal.LiesOver (Ideal.span {(p : ℤ)})) (hv_ram : v.asIdeal.ramificationIdx ℤ = 1)
    (hv_theta : ∀ t : ℕ, θ - ((t * q₀ : ℕ) : 𝓞 E) ∉ v.asIdeal)
    (hp_q₀ : ¬ p ∣ q₀) (hq₀_pos : 0 < q₀) (d : ℕ) (hd_pos : 0 < d) (n : ℕ)
    (hint : IsIntegral ℤ ((d : E) * Ring.choose ρ_E (p * (n / p)))) : p ^ (n / p) ∣ d := by
  set k := p * (n / p)
  have hk_fact_pos : 0 < k.factorial := Nat.factorial_pos k
  have h_poch : ∀ m : ℕ, (q₀ : E) ^ m * (descPochhammer ℤ m).smeval ρ_E =
      ∏ t ∈ Finset.range m, ((θ : E) - ((t * q₀ : ℕ) : E)) := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [descPochhammer_succ_right, Polynomial.smeval_mul, Polynomial.smeval_sub,
        Polynomial.smeval_X, Polynomial.smeval_natCast, Finset.prod_range_succ, pow_succ]
      simp only [pow_one, nsmul_eq_mul, pow_zero, mul_one]
      have h_step : (q₀ : E) ^ m * (q₀ : E) *
          ((descPochhammer ℤ m).smeval ρ_E * (ρ_E - (m : E))) =
          ((q₀ : E) ^ m * (descPochhammer ℤ m).smeval ρ_E) *
            ((θ : E) - (((m * q₀ : ℕ) : E))) := by
        rw [← hθ_eq]; push_cast; ring
      rw [h_step, ih]
  have h_prod_eq : (q₀ : E) ^ k * (k.factorial : E) * Ring.choose ρ_E k =
      ∏ t ∈ Finset.range k, ((θ : E) - ((t * q₀ : ℕ) : E)) := by
    rw [mul_assoc, ← nsmul_eq_mul, ← Ring.descPochhammer_eq_factorial_smul_choose, h_poch k]
  have hv_prod : v.valuation E (∏ t ∈ Finset.range k, ((θ : E) - ((t * q₀ : ℕ) : E))) = 1 := by
    rw [map_prod]; refine Finset.prod_eq_one fun t _ ↦ ?_
    rw [show ((θ : E) - ((t * q₀ : ℕ) : E)) = algebraMap (𝓞 E) E (θ - ((t * q₀ : ℕ) : 𝓞 E)) by simp,
      v.valuation_of_algebraMap]
    exact (IsDedekindDomain.HeightOneSpectrum.intValuation_eq_one_iff).mpr (hv_theta t)
  have hv_q₀ : v.valuation E (q₀ : E) = 1 := by
    rw [valuation_natCast_eq_exp_neg_factorization v hp hv_over hv_ram hq₀_pos,
      Nat.factorization_eq_zero_of_not_dvd hp_q₀, Nat.cast_zero, neg_zero, WithZero.exp_zero]
  have hv_kfact : v.valuation E (k.factorial : E) ≤ WithZero.exp (-((n / p : ℕ) : ℤ)) := by
    rw [valuation_natCast_eq_exp_neg_factorization v hp hv_over hv_ram hk_fact_pos,
      WithZero.exp_le_exp]
    have h_le : n / p ≤ (k.factorial).factorization p := by
      dsimp only [k]; rw [Nat.factorization_factorial_mul hp]; omega
    omega
  have hv_choose : WithZero.exp ((n / p : ℕ) : ℤ) ≤ v.valuation E (Ring.choose ρ_E k) := by
    have h_val_mul : v.valuation E (k.factorial : E) * v.valuation E (Ring.choose ρ_E k) = 1 := by
      have h1 := congrArg (v.valuation E) h_prod_eq
      rwa [hv_prod, map_mul, map_mul, map_pow, hv_q₀, one_pow, one_mul] at h1
    have h_kfact_pos : 0 < v.valuation E (k.factorial : E) :=
      (v.valuation E).pos_iff.mpr (Nat.cast_ne_zero.mpr hk_fact_pos.ne')
    have h_inv_le : WithZero.exp ((n / p : ℕ) : ℤ) ≤ (v.valuation E (k.factorial : E))⁻¹ := by
      calc WithZero.exp ((n / p : ℕ) : ℤ) = WithZero.exp (- -((n / p : ℕ) : ℤ)) := by rw [neg_neg]
        _ = (WithZero.exp (-((n / p : ℕ) : ℤ)))⁻¹ := WithZero.exp_neg _
        _ ≤ (v.valuation E (k.factorial : E))⁻¹ := inv_anti₀ h_kfact_pos hv_kfact
    rwa [← inv_eq_of_mul_eq_one_right h_val_mul]
  obtain ⟨y, hy⟩ := (IsIntegralClosure.isIntegral_iff (A := 𝓞 E)).mp hint
  have hv_y : v.valuation E ((d : E) * Ring.choose ρ_E k) ≤ 1 := hy ▸ v.valuation_le_one y
  rw [map_mul, valuation_natCast_eq_exp_neg_factorization v hp hv_over hv_ram hd_pos] at hv_y
  have h_exp_le :
      WithZero.exp (-((d.factorization p : ℕ) : ℤ)) * WithZero.exp ((n / p : ℕ) : ℤ) ≤
        WithZero.exp 0 :=
    (mul_le_mul_of_nonneg_left hv_choose bot_le).trans (hv_y.trans WithZero.exp_zero.symm.le)
  rw [← WithZero.exp_add, WithZero.exp_le_exp] at h_exp_le
  exact (hp.pow_dvd_iff_le_factorization hd_pos.ne').mpr (by omega)

private lemma contradiction_of_hasNaturalDensity_pos
    {S : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ))} {δ : ℝ}
    (hS : NumberField.Set.HasNaturalDensity S δ) (hδ : 1 / 2 ≤ δ)
    (C : ℝ) (hC : 1 ≤ C) (d : ℕ → ℕ)
    (hd : ∀ n, 1 ≤ n → 0 < d n ∧ (d n : ℝ) ≤ C ^ n ∧
      ∀ v ∈ S, (Rat.HeightOneSpectrum.natGenerator v) ^ (n / Rat.HeightOneSpectrum.natGenerator v) ∣
        d n) : False := by
  classical
  have h_lim := NumberField.Set.hasNaturalDensity_iff_tendsto_div_div_log.mp hS
  have h_univ := NumberField.Set.hasNaturalDensity_iff_tendsto_div_div_log.mp
    (NumberField.Set.hasNaturalDensity_univ (K := ℚ))
  obtain ⟨X₁, hX₁⟩ := Filter.eventually_atTop.mp ((tendsto_order.1 h_lim).1 (1 / 4) (by linarith))
  obtain ⟨X₂, hX₂⟩ := Filter.eventually_atTop.mp ((tendsto_order.1 h_univ).2 2 (by norm_num))
  obtain ⟨J₀, hJ₀⟩ := pow_unbounded_of_one_lt (max X₁ (max X₂ 20)) (by norm_num : (1 : ℝ) < 20)
  let J₁ := J₀ + 1
  have h20_J₁ : max X₁ (max X₂ 20) ≤ (20 : ℝ) ^ J₁ :=
    hJ₀.le.trans (pow_le_pow_right₀ (by norm_num) (Nat.le_succ J₀))
  obtain ⟨K₀, hK₀⟩ := exists_nat_gt (80 * Real.log (2 * C))
  let K₁ := K₀ + 1
  have hK₁_gt : 80 * Real.log (2 * C) < (K₁ : ℝ) := by
    have : (K₀ : ℝ) < (K₁ : ℝ) := by exact_mod_cast Nat.lt_succ_self K₀
    linarith
  let n : ℕ := 20 ^ (J₁ + K₁)
  have hn_pos : 1 ≤ n := Nat.one_le_pow _ _ (by norm_num)
  rcases hd n hn_pos with ⟨hd_pos, hd_le, hd_dvd⟩
  let F : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ)) :=
    (TauCeti.primesLE ℚ n).filter (· ∈ S)
  have h_inj_gen : Set.InjOn Rat.HeightOneSpectrum.natGenerator F := fun v₁ _ v₂ _ h_eq ↦
    IsDedekindDomain.HeightOneSpectrum.ext (by
      rw [Rat.HeightOneSpectrum.asIdeal_eq_span_natGenerator v₁,
        Rat.HeightOneSpectrum.asIdeal_eq_span_natGenerator v₂, h_eq])
  have h_prod_dvd : (∏ v ∈ F,
      (Rat.HeightOneSpectrum.natGenerator v) ^ (n / Rat.HeightOneSpectrum.natGenerator v)) ∣
      d n := by
    have h_aux : ∀ s : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ)), s ⊆ F →
        (∏ v ∈ s, (Rat.HeightOneSpectrum.natGenerator v) ^
          (n / Rat.HeightOneSpectrum.natGenerator v)) ∣ d n := fun s ↦ by
      induction s using Finset.induction_on with
      | empty => intro _; simp
      | insert a s ha ih =>
        intro hs
        rw [Finset.prod_insert ha]
        have haF : a ∈ F := hs (Finset.mem_insert_self a s)
        refine Nat.Coprime.mul_dvd_of_dvd_of_dvd ?_
          (hd_dvd a (Finset.mem_filter.mp haF).2)
          (ih ((Finset.subset_insert a s).trans hs))
        refine Nat.Coprime.prod_right fun b hb ↦ ?_
        have hne : a ≠ b := fun h ↦ ha (h ▸ hb)
        have hcop : Nat.Coprime (Rat.HeightOneSpectrum.natGenerator a)
            (Rat.HeightOneSpectrum.natGenerator b) :=
          (Nat.coprime_primes (Rat.HeightOneSpectrum.prime_natGenerator a)
            (Rat.HeightOneSpectrum.prime_natGenerator b)).mpr
            (fun h_eq ↦ hne (h_inj_gen haF (hs (Finset.mem_insert_of_mem hb)) h_eq))
        exact hcop.pow _ _
    exact h_aux F Finset.Subset.rfl
  have h_log_le : (∑ v ∈ F, ((n / Rat.HeightOneSpectrum.natGenerator v : ℕ) : ℝ) *
      Real.log (Rat.HeightOneSpectrum.natGenerator v)) ≤ Real.log (d n) := by
    have h_prod_pos : (0 : ℝ) < ((∏ v ∈ F,
        (Rat.HeightOneSpectrum.natGenerator v) ^
          (n / Rat.HeightOneSpectrum.natGenerator v) : ℕ) : ℝ) := by
      exact_mod_cast Finset.prod_pos fun v _ ↦
        pow_pos (Rat.HeightOneSpectrum.prime_natGenerator v).pos _
    have h_le_dn : ((∏ v ∈ F, (Rat.HeightOneSpectrum.natGenerator v) ^
        (n / Rat.HeightOneSpectrum.natGenerator v) : ℕ) : ℝ) ≤ (d n : ℝ) :=
      Nat.cast_le.mpr (Nat.le_of_dvd hd_pos h_prod_dvd)
    have h_log := Real.log_le_log h_prod_pos h_le_dn
    rw [Nat.cast_prod, Real.log_prod fun v _ ↦ by
      exact_mod_cast pow_ne_zero _ (Rat.HeightOneSpectrum.prime_natGenerator v).ne_zero] at h_log
    simpa [Real.log_pow] using h_log
  let block : ℕ → Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ)) := fun j ↦
    F.filter fun v ↦
      20 ^ j < Rat.HeightOneSpectrum.natGenerator v ∧
        Rat.HeightOneSpectrum.natGenerator v ≤ 20 ^ (j + 1)
  have h_block_disj : Set.PairwiseDisjoint (Finset.Ico J₁ (J₁ + K₁) : Set ℕ) block := by
    intro j₁ _ j₂ _ hne; rw [Function.onFun, Finset.disjoint_left]; intro v hv₁ hv₂
    have h1 := (Finset.mem_filter.mp hv₁).2; have h2 := (Finset.mem_filter.mp hv₂).2
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have := Nat.pow_le_pow_right (by norm_num : 1 ≤ 20) hlt; omega
    · have := Nat.pow_le_pow_right (by norm_num : 1 ≤ 20) hlt; omega
  have h_block_sum : ∀ j ∈ Finset.Ico J₁ (J₁ + K₁),
      (n : ℝ) / 80 ≤ ∑ v ∈ block j, ((n / Rat.HeightOneSpectrum.natGenerator v : ℕ) : ℝ) *
        Real.log (Rat.HeightOneSpectrum.natGenerator v) := fun j hj ↦ by
    have hj_ge : J₁ ≤ j := (Finset.mem_Ico.mp hj).1
    have hj_lt : j < J₁ + K₁ := (Finset.mem_Ico.mp hj).2
    have hx_ge : max X₁ (max X₂ 20) ≤ (20 : ℝ) ^ j :=
      h20_J₁.trans (pow_le_pow_right₀ (by norm_num) hj_ge)
    have hx₁ : X₁ ≤ (20 : ℝ) ^ j := (le_max_left _ _).trans hx_ge
    have hx₂ : X₂ ≤ (20 : ℝ) ^ j := ((le_max_left _ _).trans (le_max_right _ _)).trans hx_ge
    have hx20 : (20 : ℝ) ≤ (20 : ℝ) ^ j := ((le_max_right _ _).trans (le_max_right _ _)).trans hx_ge
    have h_low : (1 / 4 : ℝ) * ((20 : ℝ) ^ (j + 1) / Real.log ((20 : ℝ) ^ (j + 1))) ≤
        TauCeti.primeCount ℚ S ((20 : ℝ) ^ (j + 1)) :=
      (le_div_iff₀ (div_pos (by positivity)
        (Real.log_pos (one_lt_pow₀ (by norm_num) (Nat.succ_ne_zero j))))).mp
        (hX₁ _ (hx₁.trans (pow_le_pow_right₀ (by norm_num) (Nat.le_succ j)))).le
    have h_high : TauCeti.primeCount ℚ S ((20 : ℝ) ^ j) ≤
        2 * ((20 : ℝ) ^ j / Real.log ((20 : ℝ) ^ j)) :=
      (TauCeti.primeCount_mono_set (Set.subset_univ S) _).trans
        ((div_le_iff₀ (div_pos (by positivity) (Real.log_pos (by linarith)))).mp (hX₂ _ hx₂).le)
    have h_card_eq : ((block j).card : ℝ) =
        TauCeti.primeCount ℚ S ((20 : ℝ) ^ (j + 1)) - TauCeti.primeCount ℚ S ((20 : ℝ) ^ j) := by
      rw [TauCeti.primeCount_eq_card, TauCeti.primeCount_eq_card]
      have h_sub_fin : (TauCeti.primesLE ℚ ((20 : ℝ) ^ j)).filter (· ∈ S) ⊆
          (TauCeti.primesLE ℚ ((20 : ℝ) ^ (j + 1))).filter (· ∈ S) :=
        Finset.filter_subset_filter _
          (TauCeti.normLE_mono _ (pow_le_pow_right₀ (by norm_num) (Nat.le_succ j)))
      have h_sdiff : ((TauCeti.primesLE ℚ ((20 : ℝ) ^ (j + 1))).filter (· ∈ S) \
          (TauCeti.primesLE ℚ ((20 : ℝ) ^ j)).filter (· ∈ S)) = block j := by
        ext v; simp only [block, F, Finset.mem_sdiff, Finset.mem_filter, TauCeti.mem_normLE,
          Rat.HeightOneSpectrum.absNorm_asIdeal]
        have h_le_n : (20 : ℝ) ^ (j + 1) ≤ (n : ℝ) := by
          exact_mod_cast Nat.pow_le_pow_right (by norm_num) hj_lt
        constructor
        · rintro ⟨⟨hv1, hvS⟩, hv2⟩
          have hv2' : ¬ ((Rat.HeightOneSpectrum.natGenerator v : ℝ) ≤ (20 : ℝ) ^ j) :=
            fun h ↦ hv2 ⟨h, hvS⟩
          have h1 : Rat.HeightOneSpectrum.natGenerator v ≤ 20 ^ (j + 1) := by exact_mod_cast hv1
          have h2 : 20 ^ j < Rat.HeightOneSpectrum.natGenerator v := by
            by_contra hle; exact hv2' (by exact_mod_cast not_lt.mp hle)
          exact ⟨⟨hv1.trans h_le_n, hvS⟩, h2, h1⟩
        · rintro ⟨⟨_, hvS⟩, h_gt, h_le⟩
          refine ⟨⟨by exact_mod_cast h_le, hvS⟩, fun ⟨h1, _⟩ ↦ ?_⟩
          have h1' : Rat.HeightOneSpectrum.natGenerator v ≤ 20 ^ j := by exact_mod_cast h1
          omega
      rw [← h_sdiff, Finset.card_sdiff_of_subset h_sub_fin,
        Nat.cast_sub (Finset.card_le_card h_sub_fin)]
    have h_log_20_pos : 0 < Real.log 20 := Real.log_pos (by norm_num)
    have hj_real : (1 : ℝ) ≤ j := by exact_mod_cast (show 1 ≤ j by omega)
    have h_card_ge : (20 : ℝ) ^ j / ((j + 1 : ℕ) * Real.log 20) ≤ ((block j).card : ℝ) := by
      have h_lp1 : Real.log ((20 : ℝ) ^ (j + 1)) = ((j + 1 : ℕ) : ℝ) * Real.log 20 :=
        Real.log_pow 20 (j + 1)
      have h_lp0 : Real.log ((20 : ℝ) ^ j) = (j : ℝ) * Real.log 20 := Real.log_pow 20 j
      rw [h_lp1] at h_low; rw [h_lp0] at h_high; rw [h_card_eq]
      have h_ratio : (2 : ℝ) / j ≤ 4 / ((j : ℝ) + 1) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
      calc (20 : ℝ) ^ j / ((j + 1 : ℕ) * Real.log 20)
          = ((5 : ℝ) / ((j : ℝ) + 1) - 4 / ((j : ℝ) + 1)) * ((20 : ℝ) ^ j / Real.log 20) := by
            push_cast; field_simp; ring
        _ ≤ ((5 : ℝ) / ((j : ℝ) + 1) - 2 / (j : ℝ)) * ((20 : ℝ) ^ j / Real.log 20) := by gcongr
        _ = (1 / 4 : ℝ) * ((20 : ℝ) ^ (j + 1) / (((j + 1 : ℕ) : ℝ) * Real.log 20)) -
              2 * ((20 : ℝ) ^ j / ((j : ℝ) * Real.log 20)) := by
            push_cast; field_simp; ring
        _ ≤ _ := sub_le_sub h_low h_high
    have h_term_ge : ∀ v ∈ block j,
        (n : ℝ) * ((j : ℝ) * Real.log 20) / (2 * (20 : ℝ) ^ (j + 1)) ≤
          ((n / Rat.HeightOneSpectrum.natGenerator v : ℕ) : ℝ) *
            Real.log (Rat.HeightOneSpectrum.natGenerator v) := fun v hv ↦ by
      rcases (Finset.mem_filter.mp hv).2 with ⟨hp_gt, hp_le⟩
      set p := Rat.HeightOneSpectrum.natGenerator v
      have hp_pos : 0 < p := (Rat.HeightOneSpectrum.prime_natGenerator v).pos
      have h_n_lt : n < 2 * p * (n / p) := by
        have h1 : n < p * (n / p) + p := by rw [mul_comm]; exact Nat.lt_div_mul_add hp_pos
        have h2 : p ≤ p * (n / p) := Nat.le_mul_of_pos_right p
          (Nat.div_pos (hp_le.trans (Nat.pow_le_pow_right (by norm_num) hj_lt)) hp_pos)
        linarith
      have h_div_real : (n : ℝ) / (2 * (20 : ℝ) ^ (j + 1)) ≤ ((n / p : ℕ) : ℝ) := by
        rw [div_le_iff₀ (by positivity)]
        have h_n_real : (n : ℝ) < 2 * (p : ℝ) * ((n / p : ℕ) : ℝ) := by exact_mod_cast h_n_lt
        have h_p_real : (p : ℝ) ≤ (20 : ℝ) ^ (j + 1) := by exact_mod_cast hp_le
        calc (n : ℝ) ≤ 2 * (p : ℝ) * ((n / p : ℕ) : ℝ) := h_n_real.le
          _ ≤ 2 * (20 : ℝ) ^ (j + 1) * ((n / p : ℕ) : ℝ) := by gcongr
          _ = ((n / p : ℕ) : ℝ) * (2 * (20 : ℝ) ^ (j + 1)) := by ring
      have h_log_ge : (j : ℝ) * Real.log 20 ≤ Real.log (p : ℝ) := by
        rw [← Real.log_pow]; exact Real.log_le_log (by positivity) (by exact_mod_cast hp_gt.le)
      calc (n : ℝ) * ((j : ℝ) * Real.log 20) / (2 * (20 : ℝ) ^ (j + 1))
          = ((n : ℝ) / (2 * (20 : ℝ) ^ (j + 1))) * ((j : ℝ) * Real.log 20) := by ring
        _ ≤ _ := mul_le_mul h_div_real h_log_ge (by positivity) (Nat.cast_nonneg _)
    calc (n : ℝ) / 80
        ≤ (n : ℝ) / 80 * ((2 : ℝ) * (j : ℝ) / ((j : ℝ) + 1)) := by
          have : (1 : ℝ) ≤ 2 * (j : ℝ) / ((j : ℝ) + 1) := by
            rw [le_div_iff₀ (by positivity)]; linarith
          exact le_mul_of_one_le_right (by positivity) this
      _ = ((20 : ℝ) ^ j / ((j + 1 : ℕ) * Real.log 20)) *
            ((n : ℝ) * ((j : ℝ) * Real.log 20) / (2 * (20 : ℝ) ^ (j + 1))) := by
          push_cast; field_simp; ring
      _ ≤ ((block j).card : ℝ) *
            ((n : ℝ) * ((j : ℝ) * Real.log 20) / (2 * (20 : ℝ) ^ (j + 1))) := by gcongr
      _ = ∑ _v ∈ block j, ((n : ℝ) * ((j : ℝ) * Real.log 20) / (2 * (20 : ℝ) ^ (j + 1))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ _ := Finset.sum_le_sum h_term_ge
  have h_sum_ge : (K₁ : ℝ) * ((n : ℝ) / 80) ≤
      ∑ v ∈ F, ((n / Rat.HeightOneSpectrum.natGenerator v : ℕ) : ℝ) *
        Real.log (Rat.HeightOneSpectrum.natGenerator v) := by
    have h_p1 : ∀ v : IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ),
        (1 : ℝ) ≤ (Rat.HeightOneSpectrum.natGenerator v : ℝ) := fun v ↦
      Nat.one_le_cast.mpr (Rat.HeightOneSpectrum.prime_natGenerator v).one_lt.le
    have h_bi : (∑ v ∈ (Finset.Ico J₁ (J₁ + K₁)).biUnion block,
        ((n / Rat.HeightOneSpectrum.natGenerator v : ℕ) : ℝ) *
          Real.log (Rat.HeightOneSpectrum.natGenerator v)) ≤
        ∑ v ∈ F, ((n / Rat.HeightOneSpectrum.natGenerator v : ℕ) : ℝ) *
          Real.log (Rat.HeightOneSpectrum.natGenerator v) :=
      Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.biUnion_subset.mpr fun j _ ↦ Finset.filter_subset _ F)
        (fun v _ _ ↦ mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (h_p1 v)))
    rw [Finset.sum_biUnion h_block_disj] at h_bi
    calc (K₁ : ℝ) * ((n : ℝ) / 80)
        = ∑ _j ∈ Finset.Ico J₁ (J₁ + K₁), (n : ℝ) / 80 := by
          rw [Finset.sum_const, Nat.card_Ico, Nat.add_sub_cancel_left, nsmul_eq_mul]
      _ ≤ _ := (Finset.sum_le_sum h_block_sum).trans h_bi
  have hn_real : (0 : ℝ) < n := by exact_mod_cast hn_pos
  have h_strict : (n : ℝ) * Real.log (2 * C) < (K₁ : ℝ) * ((n : ℝ) / 80) := by nlinarith
  have h_log_gt : (n : ℝ) * Real.log (2 * C) < Real.log (d n) :=
    h_strict.trans_le (h_sum_ge.trans h_log_le)
  have h_log_dn_le : Real.log (d n) ≤ (n : ℝ) * Real.log C :=
    (Real.log_le_log (by exact_mod_cast hd_pos) hd_le).trans (Real.log_pow C n).le
  have h_log_C_lt : Real.log C < Real.log (2 * C) := Real.log_lt_log (by linarith) (by linarith)
  nlinarith

/-- **Fischler–Rivoal necessity**: if any simple-pole residue `frResidue α β γ i` is outside
$\mathbb{Q}$, then `frDiffOp α β γ` is not a $G$-operator. -/
theorem not_isGOperator_frDiffOp_of_notMem_rat {m : ℕ} (hm : 1 ≤ m)
    {α : Fin m → AlgebraicClosure ℚ} (hα : Function.Injective α)
    (β : Fin (m - 1) → AlgebraicClosure ℚ) (γ : AlgebraicClosure ℚ)
    (i : Fin m) (hi : frResidue α β γ i ∉ Set.range (algebraMap ℚ (AlgebraicClosure ℚ))) :
    ¬ (frDiffOp α β γ).IsGOperator := by
  classical
  intro hG
  -- Step 1: Extract exponential denominator bounds for `Ring.choose (frResidue α β γ i) k`.
  obtain ⟨C, d, B, hC, hB_pos, hd⟩ :=
    exists_pos_nat_mul_choose_isIntegral_of_isGOperator hm hα β γ hG i
  obtain ⟨q₀, hq₀_pos, hq₀_int⟩ := exists_pos_nat_mul_isIntegral (frResidue α β γ i)
  let θ₀ : AlgebraicClosure ℚ := (q₀ : AlgebraicClosure ℚ) * frResidue α β γ i
  have hθ₀_not_rat : θ₀ ∉ Set.range (algebraMap ℚ (AlgebraicClosure ℚ)) := by
    rintro ⟨r, hr⟩; apply hi; refine ⟨r / q₀, ?_⟩
    have hq₀_ne : (q₀ : AlgebraicClosure ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hq₀_pos.ne'
    have hr' : (algebraMap ℚ (AlgebraicClosure ℚ)) r =
        (q₀ : AlgebraicClosure ℚ) * frResidue α β γ i := hr
    rw [map_div₀, map_natCast, hr']; field_simp
  -- Step 2: Embed `θ₀ = q₀ * ρ_i` as an algebraic integer `θ ∈ 𝓞 E` with `[E : ℚ] ≥ 2`.
  let K₀ : IntermediateField ℚ (AlgebraicClosure ℚ) := IntermediateField.adjoin ℚ {θ₀}
  have : FiniteDimensional ℚ K₀ :=
    IntermediateField.adjoin.finiteDimensional (Algebra.IsAlgebraic.isAlgebraic θ₀).isIntegral
  let M : FiniteGaloisIntermediateField ℚ (AlgebraicClosure ℚ) :=
    FiniteGaloisIntermediateField.normalClosure ℚ K₀
  have hK₀M : K₀ ≤ M := FiniteGaloisIntermediateField.le_normalClosure ℚ K₀
  let θ_M : M := ⟨θ₀, hK₀M (IntermediateField.subset_adjoin ℚ {θ₀} rfl)⟩
  let E : IntermediateField ℚ M := IntermediateField.adjoin ℚ {θ_M}
  have : FiniteDimensional ℚ E :=
    IntermediateField.adjoin.finiteDimensional (Algebra.IsAlgebraic.isAlgebraic θ_M).isIntegral
  have : NumberField E := NumberField.of_module_finite ℚ E
  have hθ₀_mem_E : θ₀ ∈ (E.map M.val : IntermediateField ℚ (AlgebraicClosure ℚ)) :=
    ⟨θ_M, IntermediateField.subset_adjoin ℚ {θ_M} rfl, rfl⟩
  have hE_ne_bot : E ≠ ⊥ := fun h_bot ↦ by
    have h_map_bot : E.map M.val = ⊥ := by rw [h_bot]; exact IntermediateField.map_bot M.val
    rw [h_map_bot, IntermediateField.mem_bot] at hθ₀_mem_E; exact hθ₀_not_rat hθ₀_mem_E
  let θ_E : E := ⟨θ_M, IntermediateField.subset_adjoin ℚ {θ_M} rfl⟩
  have h_inj : Function.Injective ((M.val.comp E.val).restrictScalars ℤ) :=
    M.val.injective.comp E.val.injective
  have hθ_E_int : IsIntegral ℤ θ_E :=
    (isIntegral_algHom_iff ((M.val.comp E.val).restrictScalars ℤ) h_inj).mp
      (by simpa [θ_E, θ_M] using hq₀_int)
  let θ : 𝓞 E := ⟨θ_E, hθ_E_int⟩
  have h_alg_mem : ∀ y : E, ∃ P : ℚ[X], Polynomial.aeval (θ : E) P = y := by
    intro y
    have hy : E.val y ∈ Algebra.adjoin ℚ ({θ_M} : Set M) := by
      rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic
        (Algebra.IsAlgebraic.isAlgebraic θ_M)]
      exact y.2
    obtain ⟨P, hP⟩ := Algebra.adjoin_singleton_eq_range_aeval ℚ θ_M ▸ hy
    refine ⟨P, E.val.injective ?_⟩
    calc E.val (Polynomial.aeval (θ : E) P) = Polynomial.aeval (E.val (θ : E)) P :=
          (Polynomial.aeval_algHom_apply E.val (θ : E) P).symm
      _ = Polynomial.aeval θ_M P := rfl
      _ = E.val y := hP
  have hexp_ne : NumberField.RingOfIntegers.exponent θ ≠ 0 := by
    have h_span := Int.ideal_span_absNorm_eq_self (Ideal.under ℤ (conductor ℤ θ))
    change Ideal.span {(NumberField.RingOfIntegers.exponent θ : ℤ)} =
      Ideal.under ℤ (conductor ℤ θ) at h_span
    let b := NumberField.RingOfIntegers.basis E
    have h_mult : ∀ j, ∃ m_j : ℕ, 0 < m_j ∧
        (m_j : 𝓞 E) * b j ∈ Algebra.adjoin ℤ ({θ} : Set (𝓞 E)) := by
      intro j
      obtain ⟨P, hP⟩ := h_alg_mem (b j : E)
      let m_j : ℕ := ∏ s ∈ Finset.range (P.natDegree + 1), (P.coeff s).den
      refine ⟨m_j, Finset.prod_pos fun s _ ↦ Rat.den_pos (P.coeff s), ?_⟩
      let Q : ℤ[X] := ∑ s ∈ Finset.range (P.natDegree + 1),
        Polynomial.C (((m_j : ℚ) * P.coeff s).num) * Polynomial.X ^ s
      have hQ_eq : (Polynomial.aeval θ Q : E) = ((m_j : 𝓞 E) * b j : E) := by
        simp only [Q, map_sum, map_mul, map_pow, map_natCast, Polynomial.aeval_C,
          Polynomial.aeval_X, ← IsScalarTower.algebraMap_apply ℤ (𝓞 E) E]
        rw [← hP, Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range, Finset.mul_sum]
        refine Finset.sum_congr rfl fun s hs ↦ ?_
        obtain ⟨k_s, hk_s⟩ := Finset.dvd_prod_of_mem (fun u ↦ (P.coeff u).den) hs
        have h_prod_q : (m_j : ℚ) * P.coeff s = (((k_s : ℤ) * (P.coeff s).num : ℤ) : ℚ) := by
          dsimp only [m_j]; rw [hk_s]; push_cast
          rw [show ((P.coeff s).den : ℚ) * (k_s : ℚ) * P.coeff s =
            (k_s : ℚ) * (P.coeff s * (P.coeff s).den) by ring, Rat.mul_den_eq_num]
        have h_num : (algebraMap ℤ E) (((m_j : ℚ) * P.coeff s).num) =
            (m_j : E) * algebraMap ℚ E (P.coeff s) := by
          rw [h_prod_q, Rat.num_intCast]
          have h1 : (m_j : E) * algebraMap ℚ E (P.coeff s) =
              algebraMap ℚ E ((m_j : ℚ) * P.coeff s) := by rw [map_mul, map_natCast]
          rw [h1, h_prod_q]; simp
        rw [h_num]; ring
      exact Algebra.adjoin_singleton_eq_range_aeval ℤ θ ▸ ⟨Q, Subtype.ext hQ_eq⟩
    choose mf hmf_pos hmf_mem using h_mult
    let M_c : ℕ := ∏ j, mf j
    have hMc_pos : 0 < M_c := Finset.prod_pos fun j _ ↦ hmf_pos j
    have hMc_cond : (M_c : 𝓞 E) ∈ conductor ℤ θ := by
      rw [mem_conductor_iff]; intro y; rw [(b.sum_repr y).symm, Finset.mul_sum]
      refine Subalgebra.sum_mem _ fun j _ ↦ ?_
      obtain ⟨r_j, hr_j⟩ := Finset.dvd_prod_of_mem mf (Finset.mem_univ j)
      have h_term : (M_c : 𝓞 E) * ((b.repr y j) • b j) =
          (b.repr y j * (r_j : ℤ)) • ((mf j : 𝓞 E) * b j) := by
        dsimp only [M_c]
        rw [hr_j, Nat.cast_mul, zsmul_eq_mul, zsmul_eq_mul, Int.cast_mul, Int.cast_natCast]; ring
      exact h_term ▸ Subalgebra.zsmul_mem _ (hmf_mem j) _
    have hMc_under : (M_c : ℤ) ∈ Ideal.under ℤ (conductor ℤ θ) := by
      simpa [Ideal.mem_under] using hMc_cond
    rw [← h_span, Ideal.mem_span_singleton, Int.natCast_dvd_natCast] at hMc_under
    exact ne_zero_of_dvd_ne_zero hMc_pos.ne' hMc_under
  -- Step 3: Apply Chebotarev's density theorem to obtain a density `≥ 1/2` set of non-split primes.
  have hE_rank : 2 ≤ Module.finrank ℚ E := by
    have hpos := Module.finrank_pos (R := ℚ) (M := E)
    have hne1 : Module.finrank ℚ E ≠ 1 := fun h1 ↦
      hE_ne_bot (IntermediateField.finrank_eq_one_iff.mp h1)
    omega
  have hE_le : E ≤ IntermediateField.normalClosure ℚ E M :=
    fun x hx ↦ E.val.fieldRange_le_normalClosure ⟨⟨x, hx⟩, rfl⟩
  have hN_rank : 2 ≤ Module.finrank ℚ (IntermediateField.normalClosure ℚ E M) :=
    hE_rank.trans (LinearMap.finrank_le_finrank_of_injective
      (f := (IntermediateField.inclusion hE_le).toLinearMap)
      (IntermediateField.inclusion_injective hE_le))
  let SplitSet : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ)) :=
    {𝔭 | (𝔭.asIdeal.primesOver (𝓞 E)).ncard = Module.finrank ℚ E}
  let BadPrimes : Finset ℕ :=
    (q₀ * B * NumberField.RingOfIntegers.exponent θ).primeFactors ∪
      (NumberField.finite_ramifiedPrimes (K := E)).toFinset
  let GoodSet : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ)) :=
    {𝔭 | 𝔭 ∉ SplitSet ∧ Rat.HeightOneSpectrum.natGenerator 𝔭 ∉ BadPrimes}
  have h_symm : (symmDiff GoodSet SplitSetᶜ).Finite := by
    have h_inj_v : Set.InjOn Rat.HeightOneSpectrum.natGenerator
        ((Rat.HeightOneSpectrum.natGenerator) ⁻¹' (BadPrimes : Set ℕ)) := fun v₁ _ v₂ _ h_eq ↦
      IsDedekindDomain.HeightOneSpectrum.ext (by
        rw [Rat.HeightOneSpectrum.asIdeal_eq_span_natGenerator v₁,
          Rat.HeightOneSpectrum.asIdeal_eq_span_natGenerator v₂, h_eq])
    refine ((BadPrimes.finite_toSet).preimage h_inj_v).subset fun 𝔭 h𝔭 ↦ ?_
    simp only [Set.mem_symmDiff, GoodSet, Set.mem_ofPred_eq, Set.mem_compl_iff,
      Set.mem_preimage, Finset.mem_coe, not_and, not_not] at h𝔭 ⊢
    tauto
  have h_good_dens :=
    (NumberField.Chebotarev.hasNaturalDensity_setOf_ncard_primesOver_eq_finrank
      E).compl.of_finite_symmDiff h_symm
  have h_dens_ge : (1 / 2 : ℝ) ≤
      1 - 1 / (Module.finrank ℚ (IntermediateField.normalClosure ℚ E M) : ℝ) := by
    have h1 : (2 : ℝ) ≤ Module.finrank ℚ (IntermediateField.normalClosure ℚ E M) := by
      exact_mod_cast hN_rank
    have h2 : 1 / (Module.finrank ℚ (IntermediateField.normalClosure ℚ E M) : ℝ) ≤ 1 / 2 :=
      one_div_le_one_div_of_le (by norm_num) h1
    linarith
  let ρ_E : E := (q₀ : E)⁻¹ * θ_E
  have hq₀_ne_E : (q₀ : E) ≠ 0 := Nat.cast_ne_zero.mpr hq₀_pos.ne'
  have hθ_eq : (q₀ : E) * ρ_E = (θ : E) := by
    change (q₀ : E) * ((q₀ : E)⁻¹ * θ_E) = θ_E; field_simp
  have hρ_val : (M.val.comp E.val) ρ_E = frResidue α β γ i := by
    have h1 : (M.val.comp E.val) ρ_E = (q₀ : AlgebraicClosure ℚ)⁻¹ * θ₀ := by
      change M.val (E.val ((q₀ : E)⁻¹ * θ_E)) = _
      simp only [map_mul, map_inv₀, map_natCast]; rfl
    rw [h1]; have hq₀_ne_AC : (q₀ : AlgebraicClosure ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hq₀_pos.ne'
    dsimp only [θ₀]; field_simp
  have hBC : (1 : ℝ) ≤ (B : ℝ) * C :=
    one_le_mul_of_one_le_of_one_le (by exact_mod_cast hB_pos) hC
  -- Step 4: Force `p ^ ⌊n / p⌋ ∣ B^n d_n` for all `p ∈ GoodSet`, contradicting `d_n ≤ C^n`.
  refine contradiction_of_hasNaturalDensity_pos h_good_dens h_dens_ge ((B : ℝ) * C) hBC
    (fun n ↦ B ^ n * d n) fun n hn ↦ ?_
  rcases hd n hn with ⟨hd_pos, hd_le, hd_choose⟩
  refine ⟨mul_pos (pow_pos hB_pos n) hd_pos,
    by rw [Nat.cast_mul, Nat.cast_pow, mul_pow]
       exact mul_le_mul_of_nonneg_left hd_le (by positivity),
    fun v hv ↦ ?_⟩
  rcases hv with ⟨hv_nsplit, hv_not_bad⟩
  set p := Rat.HeightOneSpectrum.natGenerator v
  have hp : p.Prime := Rat.HeightOneSpectrum.prime_natGenerator v
  have hp_prod : ¬ p ∣ q₀ * B * NumberField.RingOfIntegers.exponent θ := fun hdvd ↦
    hv_not_bad (Finset.mem_union_left _ (Nat.mem_primeFactors.mpr
      ⟨hp, hdvd, mul_ne_zero (mul_ne_zero hq₀_pos.ne' hB_pos.ne') hexp_ne⟩))
  have hp_q₀ : ¬ p ∣ q₀ := fun h ↦ hp_prod (h.trans (dvd_mul_of_dvd_left (dvd_mul_right _ _) _))
  have hp_exp : ¬ p ∣ NumberField.RingOfIntegers.exponent θ :=
    fun h ↦ hp_prod (h.trans (dvd_mul_left _ _))
  have hp_unram : p ∉ NumberField.ramifiedPrimes E := fun h ↦
    hv_not_bad (Finset.mem_union_right _
      ((NumberField.finite_ramifiedPrimes (K := E)).mem_toFinset.mpr h))
  have h_primesOver_eq : v.asIdeal.primesOver (𝓞 E) =
      (Ideal.span {(p : ℤ)}).primesOver (𝓞 E) := by
    ext Q; simp only [Ideal.primesOver, Set.mem_ofPred_eq, and_congr_right_iff]; intro _
    refine ⟨fun hQ ↦ ?_, fun hQ ↦ ?_⟩
    · have h_lies := Rat.HeightOneSpectrum.liesOver_span_absNorm v Q
      rwa [Rat.HeightOneSpectrum.absNorm_asIdeal v] at h_lies
    · rw [Ideal.liesOver_iff]
      have h_under := Ideal.under_ringOfIntegers_rat_eq_map Q
      rw [← Q.over_def (Ideal.span {(p : ℤ)}), Ideal.map_span, Set.image_singleton,
        map_natCast, ← Rat.HeightOneSpectrum.asIdeal_eq_span_natGenerator v] at h_under
      exact h_under.symm
  have hp_nonsplit : ((Ideal.span {(p : ℤ)}).primesOver (𝓞 E)).ncard ≠ Module.finrank ℚ E := by
    rw [← h_primesOver_eq]; exact hv_nsplit
  obtain ⟨w, hw_over, hw_ram, hw_theta⟩ := exists_heightOneSpectrum_notMem_of_not_split
    θ q₀ hp hp_exp hp_unram hp_nonsplit
  have hint_E : IsIntegral ℤ (((B ^ n * d n : ℕ) : E) * Ring.choose ρ_E (p * (n / p))) := by
    refine (isIntegral_algHom_iff ((M.val.comp E.val).restrictScalars ℤ) h_inj).mp ?_
    have h_eq : ((M.val.comp E.val).restrictScalars ℤ)
        (((B ^ n * d n : ℕ) : E) * Ring.choose ρ_E (p * (n / p))) =
        ((B ^ n * d n : ℕ) : AlgebraicClosure ℚ) *
          Ring.choose (frResidue α β γ i) (p * (n / p)) := by
      simp only [AlgHom.restrictScalars_apply, map_mul, map_natCast, Ring.map_choose, hρ_val]
    rw [h_eq]; exact hd_choose (p * (n / p)) (Nat.mul_div_le n p)
  exact pow_dvd_of_choose_isIntegral θ ρ_E q₀ hθ_eq w hp hw_over hw_ram hw_theta hp_q₀
    hq₀_pos (B ^ n * d n) (mul_pos (pow_pos hB_pos n) hd_pos) n hint_E

/-- **Fischler–Rivoal characterization of first-order $G$-operators**: for $m \ge 1$ and pairwise
distinct $\alpha_i$, `frDiffOp α β γ` is a $G$-operator iff every residue `frResidue α β γ i`
belongs to $\mathbb{Q}$. -/
theorem isGOperator_orderOne_iff {m : ℕ} (hm : 1 ≤ m)
    {α : Fin m → AlgebraicClosure ℚ} (hα : Function.Injective α)
    (β : Fin (m - 1) → AlgebraicClosure ℚ) (γ : AlgebraicClosure ℚ) :
    (frDiffOp α β γ).IsGOperator ↔
      ∀ i : Fin m, frResidue α β γ i ∈ Set.range (algebraMap ℚ (AlgebraicClosure ℚ)) := by
  refine ⟨fun hG i ↦ ?_, isGOperator_frDiffOp_of_forall_mem_rat hm hα β γ⟩
  by_contra hi; exact not_isGOperator_frDiffOp_of_notMem_rat hm hα β γ i hi hG

/-- Closed-form expression for the partial-fraction residue `frResidue α β γ i₀` at a zero pole
$\alpha_{i_0} = 0$. -/
theorem frResidue_eq_of_zero {K : Type*} [Field K] {n : ℕ}
    {α : Fin (n + 1) → K} (hα : Function.Injective α) {i₀ : Fin (n + 1)} (hi₀ : α i₀ = 0)
    (β : Fin n → K) (γ : K) :
    frResidue α β γ i₀ = γ * ∏ j : Fin n, β j / α (i₀.succAbove j) := by
  have h_bij : Finset.univ.erase i₀ = (Finset.univ : Finset (Fin n)).map i₀.succAboveEmb := by
    ext x
    simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_map,
      Fin.coe_succAboveEmb, true_and]
    exact ⟨Fin.exists_succAbove_eq, by rintro ⟨j, rfl⟩; exact Fin.succAbove_ne i₀ j⟩
  have h_prod_ne : (∏ j : Fin n, α (i₀.succAbove j)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ h0 ↦ Fin.succAbove_ne i₀ j (hα (h0.trans hi₀.symm))
  rw [frResidue_def, hi₀, h_bij, Finset.prod_map]
  simp only [Fin.coe_succAboveEmb, zero_sub, Finset.prod_neg, Finset.card_univ, Fintype.card_fin,
    Nat.add_sub_cancel, Finset.prod_div_distrib]
  have h_neg_ne : (-1 : K) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
  field_simp; rfl

/-- Closed-form expression for the last residue `frResidue α β γ (Fin.last n)` when
$\alpha_n = 0$. -/
theorem frResidue_last_eq_of_zero {K : Type*} [Field K] {n : ℕ}
    {α : Fin (n + 1) → K} (hα : Function.Injective α) (h_last : α (Fin.last n) = 0)
    (β : Fin n → K) (γ : K) :
    frResidue α β γ (Fin.last n) = γ * ∏ j : Fin n, β j / α (Fin.castSucc j) := by
  simpa using frResidue_eq_of_zero hα h_last β γ

/-- Equivalence splitting the rationality condition for all `n + 1` residues when the last pole
$\alpha_n = 0$. -/
theorem forall_frResidue_mem_rat_iff_zeroRoot {n : ℕ}
    {α : Fin (n + 1) → AlgebraicClosure ℚ} (hα : Function.Injective α)
    (h_last : α (Fin.last n) = 0) (β : Fin n → AlgebraicClosure ℚ) (γ : AlgebraicClosure ℚ) :
    (∀ i : Fin (n + 1), frResidue α β γ i ∈ Set.range (algebraMap ℚ (AlgebraicClosure ℚ))) ↔
      (∀ i : Fin n,
        frResidue α β γ (Fin.castSucc i) ∈ Set.range (algebraMap ℚ (AlgebraicClosure ℚ))) ∧
      (γ * ∏ j : Fin n, β j / α (Fin.castSucc j)) ∈
        Set.range (algebraMap ℚ (AlgebraicClosure ℚ)) := by
  rw [Fin.forall_iff_succAbove (Fin.last n), and_comm]
  simp only [Fin.succAbove_last, frResidue_last_eq_of_zero hα h_last β γ]

/-- **Fischler–Rivoal characterization with last pole $\alpha_n = 0$**: `frDiffOp α β γ` is a
$G$-operator iff the first $n$ residues and $\gamma \prod_{j < n} \beta_j / \alpha_j$ belong to
$\mathbb{Q}$. -/
theorem isGOperator_orderOne_iff_zeroRoot {n : ℕ}
    {α : Fin (n + 1) → AlgebraicClosure ℚ} (hα : Function.Injective α)
    (h_last : α (Fin.last n) = 0) (β : Fin n → AlgebraicClosure ℚ) (γ : AlgebraicClosure ℚ) :
    (frDiffOp α β γ).IsGOperator ↔
      (∀ i : Fin n,
        frResidue α β γ (Fin.castSucc i) ∈ Set.range (algebraMap ℚ (AlgebraicClosure ℚ))) ∧
      (γ * ∏ j : Fin n, β j / α (Fin.castSucc j)) ∈
        Set.range (algebraMap ℚ (AlgebraicClosure ℚ)) := by
  rw [isGOperator_orderOne_iff (Nat.succ_pos n) hα β γ,
    forall_frResidue_mem_rat_iff_zeroRoot hα h_last β γ]

/-- **Fischler–Rivoal characterization with an arbitrary zero pole $\alpha_{i_0} = 0$**:
`frDiffOp α β γ` is a $G$-operator iff the remaining $n$ residues and
$\gamma \prod_{j < n} \beta_j / \alpha_{\text{succAbove } i_0\, j}$ belong to $\mathbb{Q}$. -/
theorem isGOperator_orderOne_iff_of_zero_mem_range {n : ℕ}
    {α : Fin (n + 1) → AlgebraicClosure ℚ} (hα : Function.Injective α)
    {i₀ : Fin (n + 1)} (hi₀ : α i₀ = 0) (β : Fin n → AlgebraicClosure ℚ) (γ : AlgebraicClosure ℚ) :
    (frDiffOp α β γ).IsGOperator ↔
      (∀ i : Fin n,
        frResidue α β γ (i₀.succAbove i) ∈ Set.range (algebraMap ℚ (AlgebraicClosure ℚ))) ∧
      (γ * ∏ j : Fin n, β j / α (i₀.succAbove j)) ∈
        Set.range (algebraMap ℚ (AlgebraicClosure ℚ)) := by
  rw [isGOperator_orderOne_iff (Nat.succ_pos n) hα β γ,
    Fin.forall_iff_succAbove i₀, and_comm, frResidue_eq_of_zero hα hi₀ β γ]

/-! ### 2. Concrete $G$-operator and non-$G$-operator witnesses -/

private lemma rat_sq_ne_two (r : ℚ) : r ^ 2 ≠ 2 := by
  intro hr
  have h_int : r.num ^ 2 = 2 * (r.den : ℤ) ^ 2 := by
    have h1 : ((r.num : ℚ) / r.den) ^ 2 = 2 := by rwa [Rat.num_div_den]
    have hden : (r.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr r.pos.ne'
    have h2 : (r.num : ℚ) ^ 2 = 2 * (r.den : ℚ) ^ 2 := by field_simp at h1 ⊢; exact h1
    exact_mod_cast h2
  have h_nat : r.num.natAbs ^ 2 = 2 * r.den ^ 2 := by
    have := congrArg Int.natAbs h_int; simpa [Int.natAbs_mul, Int.natAbs_pow] using this
  have h_fac := congrArg (fun n : ℕ ↦ n.factorization 2) h_nat
  rw [Nat.factorization_pow, Nat.factorization_mul two_ne_zero (pow_ne_zero 2 r.pos.ne'),
    Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Nat.prime_two.factorization_self, Nat.factorization_pow, Finsupp.coe_smul, Pi.smul_apply,
    smul_eq_mul] at h_fac
  omega

private lemma witnessPoles_injective :
    Function.Injective (![1, 0] : Fin 2 → AlgebraicClosure ℚ) := fun i j hij ↦ by
  fin_cases i <;> fin_cases j <;> simp at hij ⊢

private lemma exists_algClosure_sq_eq_two : ∃ γ : AlgebraicClosure ℚ, γ ^ 2 = 2 := by
  have h_deg : (Polynomial.X ^ 2 - 2 : (AlgebraicClosure ℚ)[X]).degree ≠ 0 := by
    have h2 : (Polynomial.X ^ 2 - 2 : (AlgebraicClosure ℚ)[X]).natDegree = 2 := by compute_degree!
    rw [Polynomial.degree_eq_natDegree (fun h0 ↦ by simp [h0] at h2), h2]; decide
  obtain ⟨γ, hγ_root⟩ :=
    IsAlgClosed.exists_root (Polynomial.X ^ 2 - 2 : (AlgebraicClosure ℚ)[X]) h_deg
  exact ⟨γ, by simpa [sub_eq_zero] using hγ_root⟩

/-- Concrete first-order $G$-operator witness $D = -z(z - 1)\partial_z + (z - 1/2)$ with rational
residues $\rho_0 = \rho_1 = 1/2$. -/
@[expose] noncomputable def frPositiveWitnessOp : OrderOnePolyDiffOp (AlgebraicClosure ℚ) :=
  frDiffOp ![1, 0] ![algebraMap ℚ (AlgebraicClosure ℚ) (1 / 2)] 1

/-- Definitional expansion of `frPositiveWitnessOp`. -/
theorem frPositiveWitnessOp_def :
    frPositiveWitnessOp = frDiffOp ![1, 0] ![algebraMap ℚ (AlgebraicClosure ℚ) (1 / 2)] 1 := rfl

/-- The concrete differential operator `frPositiveWitnessOp` is a $G$-operator. -/
theorem isGOperator_frPositiveWitnessOp : frPositiveWitnessOp.IsGOperator := by
  let β : Fin 1 → AlgebraicClosure ℚ := ![algebraMap ℚ (AlgebraicClosure ℚ) (1 / 2)]
  rw [frPositiveWitnessOp_def,
    isGOperator_orderOne_iff_zeroRoot witnessPoles_injective rfl β 1]
  refine ⟨fun i ↦ ?_, ⟨1 / 2, ?_⟩⟩
  · fin_cases i; refine ⟨1 / 2, ?_⟩
    have h_er : Finset.univ.erase (0 : Fin 2) = {1} := by decide
    have h_num : (∏ j : Fin 1, ((![1, 0] : Fin 2 → AlgebraicClosure ℚ) 0 - β j)) =
        algebraMap ℚ (AlgebraicClosure ℚ) (1 / 2) := by
      simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.prod_singleton, β,
        Fin.isValue, Matrix.cons_val_zero, map_div₀, map_one, map_ofNat]; norm_num
    have h_den : (∏ i' ∈ Finset.univ.erase (0 : Fin 2),
        ((![1, 0] : Fin 2 → AlgebraicClosure ℚ) 0 - ![1, 0] i')) = 1 := by simp [h_er]
    have h0 : (⟨0, Nat.one_pos⟩ : Fin 1).castSucc = (0 : Fin 2) := rfl
    rw [h0, frResidue_def, h_num, h_den, one_mul, div_one]
  · have h_prod : (∏ j : Fin 1, β j / (![1, 0] : Fin 2 → AlgebraicClosure ℚ)
        (Fin.castSucc j)) = algebraMap ℚ (AlgebraicClosure ℚ) (1 / 2) := by simp [β]
    rw [h_prod, one_mul]

/-- Negative sharpness witness: choosing $\gamma = \sqrt{2} \in \overline{\mathbb{Q}}$ produces
an order-one operator that is not a $G$-operator. -/
theorem exists_not_isGOperator_frIrrationalGamma :
    ∃ γ : AlgebraicClosure ℚ, γ ^ 2 = 2 ∧
      ¬ (frDiffOp ![1, 0] ![algebraMap ℚ (AlgebraicClosure ℚ) (1 / 2)] γ).IsGOperator := by
  obtain ⟨γ, hγ_sq⟩ := exists_algClosure_sq_eq_two
  refine ⟨γ, hγ_sq, fun hG ↦ ?_⟩
  let β : Fin 1 → AlgebraicClosure ℚ := ![algebraMap ℚ (AlgebraicClosure ℚ) (1 / 2)]
  rw [isGOperator_orderOne_iff_zeroRoot witnessPoles_injective rfl β γ] at hG
  rcases hG.2 with ⟨q, hq⟩
  simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.prod_singleton, β,
    Fin.isValue, Fin.castSucc_zero, Matrix.cons_val_zero, div_one, one_div] at hq
  have h2_ne : (2 : AlgebraicClosure ℚ) ≠ 0 := by norm_num
  have hγ_rat : γ = algebraMap ℚ (AlgebraicClosure ℚ) (2 * q) := by
    rw [map_mul, map_ofNat, hq]
    simp only [map_inv₀, map_ofNat]
    field_simp
  have hq_sq : (2 * q) ^ 2 = 2 := by
    apply (algebraMap ℚ (AlgebraicClosure ℚ)).injective
    rw [map_pow, ← hγ_rat, hγ_sq, map_ofNat]
  exact rat_sq_ne_two (2 * q) hq_sq

/-- Negative sharpness witness: choosing $\beta_0 = \sqrt{2} \in \overline{\mathbb{Q}}$ produces
an order-one operator that is not a $G$-operator. -/
theorem exists_not_isGOperator_frIrrationalBeta :
    ∃ s : AlgebraicClosure ℚ, s ^ 2 = 2 ∧ ¬ (frDiffOp ![1, 0] ![s] 1).IsGOperator := by
  obtain ⟨s, hs_sq⟩ := exists_algClosure_sq_eq_two
  refine ⟨s, hs_sq, fun hG ↦ ?_⟩
  rw [isGOperator_orderOne_iff_zeroRoot witnessPoles_injective rfl ![s] 1] at hG
  rcases hG.2 with ⟨q, hq⟩
  have h_prod : (∏ j : Fin 1, (![s] j) /
      (![1, 0] : Fin 2 → AlgebraicClosure ℚ) (Fin.castSucc j)) = s := by simp
  rw [h_prod, one_mul] at hq
  have hq_sq : q ^ 2 = 2 := by
    apply (algebraMap ℚ (AlgebraicClosure ℚ)).injective
    rw [map_pow, hq, hs_sq, map_ofNat]
  exact rat_sq_ne_two q hq_sq

end FischlerRivoalTheorem

end PaperLib.GOperator
