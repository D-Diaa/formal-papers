/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.Padics.BinomialPowerSeries
public import PaperLib.RingTheory.DeltaRing.Localization
public import TauCeti.RingTheory.FormalGroup.Logarithm.Basic

import TauCeti.NumberTheory.Padics.PadicIntegers
import TauCeti.NumberTheory.Padics.RingHoms

/-!
# Logarithm Rigidity for $\mathbb{G}_m \to \mathbb{G}_a$ and Rezk's $p$-Adic Logarithm

This module develops logarithm rigidity for the multiplicative formal group law and the
characteristic-$0$ / $p$-adic divided-power obstruction distinguishing odd primes from $p = 2$:

1. **Rigidity of homomorphisms $\mathbb{G}_m \to \mathbb{G}_a$ (`PaperLib.FormalGroup`)**: over
   any commutative ring $R$, any homomorphism $f \colon \mathbb{G}_m \to \mathbb{G}_a$ satisfies
   $f'(X)(1 + X) = f'(0)$ and the exact coefficient law
   $(n + 1)\,a_{n+1} = (-1)^n\,a_1$. Over additive-torsion-free rings $f$ is uniquely
   determined by $a_1$, and over $\mathbb{Q}$-algebras $f(X) = a_1 \log(1 + X)$. The unsigned
   series $\sum_{n \ge 1} X^n / n$ fails the homomorphism equation in degree $(1, 1)$ with
   defect $2$.
2. **Divided-power valuation dichotomy (`PaperLib.Nat`, `PaperLib.Padic`)**: for an odd prime $p$,
   $(p - 1) v_p(n!) < n$ for all $n \ge 1$ and $p^n / n! \to 0$ in $\mathbb{Q}_p$, whereas for
   $p = 2$, $v_2((2^k)!) = 2^k - 1$ gives $\|2^{2^k} / (2^k)!\|_2 = 2^{-1}$ for every
   $k \in \mathbb{N}$ so $2^n / n! \not\to 0$ in $\mathbb{Q}_2$.
3. **Rezk's $p$-adic logarithm on $\mathbb{Z}_p^\times$ (`PaperLib.Padic`)**: using
   `Padic.padicLogOneAdd` on $(\xi^{p-1})^2 - 1$ (which lies in the convergence disc
   `Padic.IsLogExpConvergent` for all primes including $p = 2$), `PaperLib.Padic.rezkLog` defines
   a homomorphism $\mathbb{Z}_p^\times \to \mathbb{Q}_p$ whose kernel is $\xi^p = \xi$ for odd
   $p$, but $\xi^2 = 1$ (i.e. $\{\pm 1\}$) at $p = 2$, repaired by the sharpness condition
   $4 \mid (\xi - \xi^2)$.
4. **General $\delta$-ring algebraic kernel and canonical `DeltaRing p ℤ_[p]`
   (`PaperLib.DeltaRing`, `PaperLib.Padic`)**: algebraic kernel formulas for $\varphi(\xi) = \xi^p$
   and $\varphi(\xi)^2 = \xi^4$ on units of arbitrary $\delta$-rings, the unique canonical
   $\delta$-ring structure on $\mathbb{Z}_p$ (with $\varphi = \mathrm{id}$), and exact kernel
   identifications for `PaperLib.Padic.rezkLog` in terms of `DeltaRing.delta` and
   `DeltaRing.frobeniusLift`.

All results are proved unconditionally under standard Lean axioms.

## Main definitions

* `PaperLib.FormalGroup.unsignedLogSeries`: the unsigned logarithmic power series
  $\sum_{n \ge 1} X^n / n$ over a $\mathbb{Q}$-algebra.
* `PaperLib.Padic.rezkLog`, `PaperLib.Padic.rezkLogHom`: Rezk's $p$-adic logarithm
  $\mathbb{Z}_p^\times \to \mathbb{Q}_p$ and its bundled group homomorphism.
* `PaperLib.DeltaRing.instPadicInt`, `PaperLib.DeltaRing.instUniquePadicInt`: the unique
  canonical $p$-$\delta$-ring structure on $\mathbb{Z}_p$ with Frobenius lift $\mathrm{id}$.

## Main results

* `PaperLib.FormalGroup.derivative_mul_one_add_X_hom_Gm_Ga`,
  `PaperLib.FormalGroup.coeff_succ_hom_Gm_Ga`, `PaperLib.FormalGroup.hom_Gm_Ga_ext_coeff_one`,
  `PaperLib.FormalGroup.hom_Gm_Ga_eq_smul_log`,
  `PaperLib.FormalGroup.coeff_one_one_homDefect_Gm_Ga_unsignedLogSeries`,
  `PaperLib.FormalGroup.not_exists_formalGroupHom_unsignedLogSeries`: logarithm rigidity for
  $\mathbb{G}_m \to \mathbb{G}_a$ and the degree-$(1, 1)$ defect of the unsigned series.
* `PaperLib.Nat.sub_one_mul_padicValNat_factorial_lt`,
  `PaperLib.Nat.padicValNat_pow_sub_factorial`, `PaperLib.Nat.padicValNat_two_factorial_two_pow`,
  `PaperLib.Padic.tendsto_p_pow_div_factorial_zero_of_ne_two`,
  `PaperLib.Padic.norm_two_pow_two_pow_div_factorial`,
  `PaperLib.Padic.not_tendsto_two_pow_div_factorial_zero`: divided-power valuation dichotomy
  separating odd primes from $p = 2$.
* `PaperLib.Padic.rezkLog_eq_of_ne_two`, `PaperLib.Padic.rezkLog_eq_zero_iff_of_ne_two`,
  `PaperLib.Padic.rezkLog_eq_zero_iff_two`, `PaperLib.Padic.rezkLog_neg_one_two`,
  `PaperLib.Padic.rezkLog_eq_zero_iff_of_four_dvd_two`: kernel characterization and $p = 2$
  sharpness for Rezk's $p$-adic logarithm.
* `PaperLib.DeltaRing.frobeniusLift_unit_eq_pow_mul_one_add`,
  `PaperLib.DeltaRing.frobeniusLift_mul_inv_sq_sq_two`,
  `PaperLib.DeltaRing.frobeniusLift_sq_eq_pow_four_iff_delta_eq_zero_of_dvd`,
  `PaperLib.Padic.rezkLog_eq_zero_iff_delta_eq_zero_of_ne_two`,
  `PaperLib.Padic.rezkLog_eq_zero_iff_frobeniusLift_sq_eq_pow_four_two`,
  `PaperLib.Padic.rezkLog_eq_zero_iff_delta_eq_zero_of_two_dvd_two`: $\delta$-ring kernel
  identifications and Jacobson-radical repair at $p = 2$.

## References

* [M. Hazewinkel, *Formal Groups and Applications*][hazewinkel1978], Pure and Applied Mathematics
  78, Academic Press, 1978, ISBN 0-12-335150-2, MR506881.
* [J.-P. Serre, *Corps locaux*][serre1968], Hermann, Paris, 1968, MR354618.
* C. Rezk, *The units of a ring spectrum and a logarithmic cohomology operation*, Journal of the
  American Mathematical Society 19 (2006), no. 4, 969--1014, doi:10.1090/s0894-0347-06-00521-2.

## Tags

formal group, multiplicative formal group, logarithm rigidity, divided powers, p-adic logarithm,
Rezk logarithm, delta-ring
-/

public section

/-! ### Section 1: Rigidity of formal group homomorphisms $\mathbb{G}_m \to \mathbb{G}_a$ -/

namespace PaperLib.FormalGroup

open _root_.FormalGroup MvPowerSeries

section CommRing

variable {R : Type*} [CommRing R]

private lemma subst_X_zero_𝔾ₘ :
    subst ![PowerSeries.X, (0 : PowerSeries R)] (𝔾ₘ (R := R)).toPowerSeries = PowerSeries.X := by
  have ha : HasSubst (![PowerSeries.X, (0 : PowerSeries R)]) := HasSubst.X_zero
  rw [𝔾ₘ_toPowerSeries, subst_add ha, subst_add ha, subst_mul ha, subst_X ha, subst_X ha]
  simp

/-- Any formal group homomorphism `f : 𝔾ₘ → 𝔾ₐ` over an arbitrary commutative ring `R` satisfies
the invariant differential equation `f'(X) * (1 + X) = f'(0)`. -/
theorem derivative_mul_one_add_X_hom_Gm_Ga
    (f : TauCeti.FormalGroupHom (𝔾ₘ (R := R)) (𝔾ₐ (R := R))) :
    PowerSeries.derivative f.toPowerSeries * (1 + PowerSeries.X) =
      PowerSeries.C (PowerSeries.coeff 1 f.toPowerSeries) := by
  have hadd := TauCeti.FormalGroupHom.hom_additive_iff.mp f.hom
  have hGm := PowerSeries.HasSubst.of_constantCoeff_zero (𝔾ₘ (R := R)).zero_constantCoeff
  have hX (i : Fin 2) := PowerSeries.HasSubst.X (S := R) i
  have hd := congrArg (pderiv (R := R) 1) hadd
  rw [map_add, PowerSeries.pderiv_subst hGm, PowerSeries.pderiv_subst (hX 0),
    PowerSeries.pderiv_subst (hX 1), pderiv_X_of_ne (by decide), pderiv_X_self,
    mul_zero, _root_.zero_add, mul_one] at hd
  have hGmDeriv : pderiv (R := R) 1 (𝔾ₘ (R := R)).toPowerSeries = 1 + X 0 := by
    simp [𝔾ₘ_toPowerSeries, pderiv_X_of_ne]
  rw [hGmDeriv] at hd
  have ha : HasSubst (![PowerSeries.X, (0 : PowerSeries R)]) := HasSubst.X_zero
  have hsub := congrArg (subst (![PowerSeries.X, (0 : PowerSeries R)])) hd
  rw [subst_mul ha, subst_powerSeriesSubst ha hGm, subst_X_zero_𝔾ₘ,
    subst_add ha, ← coe_substAlgHom ha, map_one, coe_substAlgHom, subst_X ha,
    subst_powerSeriesSubst ha (hX 1), subst_X ha, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, PowerSeries.X_subst, PowerSeries.subst_zero_eq_C_constantCoeff,
    Algebra.algebraMap_self] at hsub
  simp only [MvPowerSeries.map_id, RingHom.id_apply,
    ← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_derivative] at hsub
  ext n
  have hn := congrArg (coeff (Finsupp.single () n)) hsub
  rw [coeff_C, ← PowerSeries.coeff] at hn
  simpa [PowerSeries.coeff_C] using hn

/-- Recurrence relation `(n + 2) * a_{n + 2} + (n + 1) * a_{n + 1} = 0` for the coefficients of
any formal group homomorphism `f : 𝔾ₘ → 𝔾ₐ` over a commutative ring `R`. -/
theorem coeff_succ_add_mul_coeff_hom_Gm_Ga
    (f : TauCeti.FormalGroupHom (𝔾ₘ (R := R)) (𝔾ₐ (R := R))) (n : ℕ) :
    ((n + 2 : ℕ) : R) * PowerSeries.coeff (n + 2) f.toPowerSeries +
      ((n + 1 : ℕ) : R) * PowerSeries.coeff (n + 1) f.toPowerSeries = 0 := by
  have h := congrArg (PowerSeries.coeff (n + 1)) (derivative_mul_one_add_X_hom_Gm_Ga f)
  rw [mul_add, mul_one, map_add, mul_comm _ PowerSeries.X, PowerSeries.coeff_succ_X_mul,
    PowerSeries.coeff_C] at h
  simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, PowerSeries.coeff_derivative,
    Nat.cast_add, Nat.cast_one] at h
  rw [show n + 2 = n + 1 + 1 by rfl]
  push_cast
  linear_combination h

/-- Exact coefficient law `((n + 1 : ℕ) : R) * a_{n + 1} = (-1)^n * a_1` for any formal group
homomorphism `f : 𝔾ₘ → 𝔾ₐ` over an arbitrary commutative ring `R`. -/
theorem coeff_succ_hom_Gm_Ga
    (f : TauCeti.FormalGroupHom (𝔾ₘ (R := R)) (𝔾ₐ (R := R))) (n : ℕ) :
    ((n + 1 : ℕ) : R) * PowerSeries.coeff (n + 1) f.toPowerSeries =
      (-1 : R) ^ n * PowerSeries.coeff 1 f.toPowerSeries := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hrec := coeff_succ_add_mul_coeff_hom_Gm_Ga f n
    have heq : ((n + 2 : ℕ) : R) * PowerSeries.coeff (n + 2) f.toPowerSeries =
        -(((n + 1 : ℕ) : R) * PowerSeries.coeff (n + 1) f.toPowerSeries) :=
      eq_neg_of_add_eq_zero_left hrec
    rw [heq, ih, pow_succ']
    ring

/-- Over a commutative ring without additive torsion (`HasUniqueDiv R`), a formal group
homomorphism `𝔾ₘ → 𝔾ₐ` is uniquely determined by its linear coefficient `coeff 1`. -/
theorem hom_Gm_Ga_ext_coeff_one [HasUniqueDiv R]
    {f g : TauCeti.FormalGroupHom (𝔾ₘ (R := R)) (𝔾ₐ (R := R))} :
    f = g ↔ PowerSeries.coeff 1 f.toPowerSeries = PowerSeries.coeff 1 g.toPowerSeries := by
  refine ⟨fun h ↦ by rw [h], fun h1 ↦ TauCeti.FormalGroupHom.ext ?_⟩
  ext n
  cases n with
  | zero =>
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, f.zero_constantCoeff, g.zero_constantCoeff]
  | succ n =>
    have hmul : ((n + 1 : ℕ) : R) * PowerSeries.coeff (n + 1) f.toPowerSeries =
        ((n + 1 : ℕ) : R) * PowerSeries.coeff (n + 1) g.toPowerSeries := by
      rw [coeff_succ_hom_Gm_Ga, coeff_succ_hom_Gm_Ga, h1]
    simp only [← nsmul_eq_mul] at hmul
    exact nsmul_right_injective (Nat.succ_ne_zero n) hmul

end CommRing

section RatAlgebra

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- Over a `ℚ`-algebra `R`, every formal group homomorphism `f : 𝔾ₘ → 𝔾ₐ` equals
`(coeff 1 f.toPowerSeries) • FormalGroup.log 𝔾ₘ`. -/
theorem hom_Gm_Ga_eq_smul_log
    (f : TauCeti.FormalGroupHom (𝔾ₘ (R := R)) (𝔾ₐ (R := R))) :
    f.toPowerSeries = PowerSeries.coeff 1 f.toPowerSeries • (𝔾ₘ (R := R)).log :=
  f.toPowerSeries_eq_coeff_one_smul_log

/-- Over a `ℚ`-algebra `R`, every formal group homomorphism `f : 𝔾ₘ → 𝔾ₐ` equals
`(coeff 1 f.toPowerSeries) • PowerSeries.log R`. -/
theorem hom_Gm_Ga_eq_smul_powerSeries_log
    (f : TauCeti.FormalGroupHom (𝔾ₘ (R := R)) (𝔾ₐ (R := R))) :
    f.toPowerSeries = PowerSeries.coeff 1 f.toPowerSeries • PowerSeries.log R := by
  nth_rw 1 [hom_Gm_Ga_eq_smul_log, log_𝔾ₘ]

end RatAlgebra

/-- The unsigned logarithmic series `∑_{n ≥ 1} X^n / n` over a `ℚ`-algebra `R`. -/
noncomputable def unsignedLogSeries (R : Type*) [CommRing R] [Algebra ℚ R] : PowerSeries R :=
  PowerSeries.mk fun n ↦ if n = 0 then 0 else algebraMap ℚ R (n : ℚ)⁻¹

section RatAlgebra

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- Definitional unfolding of `PaperLib.FormalGroup.unsignedLogSeries`. -/
theorem unsignedLogSeries_def :
    unsignedLogSeries R =
      PowerSeries.mk fun n ↦ if n = 0 then 0 else algebraMap ℚ R (n : ℚ)⁻¹ := by
  rfl

@[simp]
theorem coeff_unsignedLogSeries (n : ℕ) :
    PowerSeries.coeff n (unsignedLogSeries R) =
      if n = 0 then 0 else algebraMap ℚ R (n : ℚ)⁻¹ :=
  PowerSeries.coeff_mk _ _

@[simp]
theorem constantCoeff_unsignedLogSeries :
    PowerSeries.constantCoeff (unsignedLogSeries R) = 0 := by
  simp [← PowerSeries.coeff_zero_eq_constantCoeff_apply]

/-- The linear coefficient of `unsignedLogSeries R` is `1`. -/
theorem coeff_one_unsignedLogSeries :
    PowerSeries.coeff 1 (unsignedLogSeries R) = 1 := by
  simp

@[simp]
theorem derivative_unsignedLogSeries :
    PowerSeries.derivative (unsignedLogSeries R) = PowerSeries.mk fun _ ↦ 1 := by
  ext n
  rw [PowerSeries.coeff_derivative, coeff_unsignedLogSeries, PowerSeries.coeff_mk]
  simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.cast_add, Nat.cast_one]
  have h1 : ((n : ℚ) + 1) ≠ 0 := by positivity
  rw [← map_one (algebraMap ℚ R), ← map_natCast (algebraMap ℚ R), ← map_add, ← map_mul,
    mul_comm, mul_inv_cancel₀ h1, map_one]

/-- The `(1, 1)`-coefficient of the additivity defect of `unsignedLogSeries` along `𝔾ₘ` equals
`2`. -/
theorem coeff_one_one_homDefect_Gm_Ga_unsignedLogSeries :
    coeff (Finsupp.single 0 1 + Finsupp.single 1 1)
      ((𝔾ₘ (R := R)).homDefect (𝔾ₐ (R := R)) (unsignedLogSeries R)) = 2 := by
  have hGm := PowerSeries.HasSubst.of_constantCoeff_zero (𝔾ₘ (R := R)).zero_constantCoeff
  have hX (i : Fin 2) := PowerSeries.HasSubst.X (S := R) i
  have hD : coeff (Finsupp.single 0 1 + Finsupp.single 1 1)
      ((𝔾ₘ (R := R)).homDefect (𝔾ₐ (R := R)) (unsignedLogSeries R)) =
      coeff (Finsupp.single 0 1)
        (pderiv (R := R) 1 ((𝔾ₘ (R := R)).homDefect (𝔾ₐ (R := R)) (unsignedLogSeries R))) := by
    simp [coeff_pderiv]
  rw [hD, homDefect_𝔾ₐ]
  simp only [map_sub]
  rw [PowerSeries.pderiv_subst hGm, PowerSeries.pderiv_subst (hX 0),
    PowerSeries.pderiv_subst (hX 1), pderiv_X_of_ne (by decide), pderiv_X_self,
    mul_zero, map_zero, sub_zero, mul_one]
  have hGmDeriv : pderiv (R := R) 1 (𝔾ₘ (R := R)).toPowerSeries = 1 + X 0 := by
    simp [𝔾ₘ_toPowerSeries, pderiv_X_of_ne]
  rw [hGmDeriv, mul_add, mul_one, map_add, X_def, coeff_mul_monomial]
  simp only [le_rfl, ↓reduceIte, mul_one, tsub_self]
  have h01 : coeff (Finsupp.single 0 1)
      (PowerSeries.subst (𝔾ₘ (R := R)).toPowerSeries
        (PowerSeries.derivative (unsignedLogSeries R))) = 1 := by
    have ha : HasSubst (![PowerSeries.X, (0 : PowerSeries R)]) := HasSubst.X_zero
    have hcoeff : coeff (Finsupp.single 0 1)
        (PowerSeries.subst (𝔾ₘ (R := R)).toPowerSeries
          (PowerSeries.derivative (unsignedLogSeries R))) =
        PowerSeries.coeff 1 (subst (![PowerSeries.X, (0 : PowerSeries R)])
          (PowerSeries.subst (𝔾ₘ (R := R)).toPowerSeries
            (PowerSeries.derivative (unsignedLogSeries R)))) := by
      rw [coeff_subst_X_zero]
    rw [hcoeff, subst_powerSeriesSubst ha hGm, subst_X_zero_𝔾ₘ,
      PowerSeries.X_subst, derivative_unsignedLogSeries, PowerSeries.coeff_mk]
  have h00 : coeff (0 : Fin 2 →₀ ℕ)
      (PowerSeries.subst (𝔾ₘ (R := R)).toPowerSeries
        (PowerSeries.derivative (unsignedLogSeries R))) = 1 := by
    rw [coeff_zero_eq_constantCoeff_apply,
      PowerSeries.constantCoeff_subst_of_constantCoeff_zero (𝔾ₘ (R := R)).zero_constantCoeff,
      Algebra.algebraMap_self, RingHom.id_apply, ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
      derivative_unsignedLogSeries, PowerSeries.coeff_mk]
  have hX1 : coeff (Finsupp.single 0 1)
      (PowerSeries.subst (X 1 : MvPowerSeries (Fin 2) R)
        (PowerSeries.derivative (unsignedLogSeries R))) = 0 := by
    have ha : HasSubst (![PowerSeries.X, (0 : PowerSeries R)]) := HasSubst.X_zero
    have hcoeff : coeff (Finsupp.single 0 1)
        (PowerSeries.subst (X 1 : MvPowerSeries (Fin 2) R)
          (PowerSeries.derivative (unsignedLogSeries R))) =
        PowerSeries.coeff 1 (subst (![PowerSeries.X, (0 : PowerSeries R)])
          (PowerSeries.subst (X 1 : MvPowerSeries (Fin 2) R)
            (PowerSeries.derivative (unsignedLogSeries R)))) := by
      rw [coeff_subst_X_zero]
    rw [hcoeff, subst_powerSeriesSubst ha (hX 1), subst_X ha, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, PowerSeries.subst_zero_eq_C_constantCoeff]
    simp
  rw [h01, h00, hX1]
  norm_num

private lemma two_ne_zero_of_ratAlgebra [Nontrivial R] : (2 : R) ≠ 0 := by
  simpa only [map_ofNat, map_zero] using (algebraMap ℚ R).injective.ne (by norm_num : (2 : ℚ) ≠ 0)

/-- Over any nontrivial `ℚ`-algebra `R`, the homomorphism defect of `unsignedLogSeries` from
`𝔾ₘ` to `𝔾ₐ` is nonzero. -/
theorem homDefect_Gm_Ga_unsignedLogSeries_ne_zero [Nontrivial R] :
    (𝔾ₘ (R := R)).homDefect (𝔾ₐ (R := R)) (unsignedLogSeries R) ≠ 0 := by
  intro h0
  have hc := congrArg (coeff (Finsupp.single 0 1 + Finsupp.single 1 1)) h0
  rw [coeff_one_one_homDefect_Gm_Ga_unsignedLogSeries, map_zero] at hc
  exact two_ne_zero_of_ratAlgebra hc

/-- Over any nontrivial `ℚ`-algebra `R`, `unsignedLogSeries` does not satisfy the `𝔾ₘ → 𝔾ₐ`
additivity equation. -/
theorem not_additive_unsignedLogSeries [Nontrivial R] :
    PowerSeries.subst (𝔾ₘ (R := R)).toPowerSeries (unsignedLogSeries R) ≠
      PowerSeries.subst (X 0) (unsignedLogSeries R) +
        PowerSeries.subst (X 1) (unsignedLogSeries R) := by
  intro h
  apply homDefect_Gm_Ga_unsignedLogSeries_ne_zero (R := R)
  rw [homDefect_𝔾ₐ, h]
  ring

/-- Over any nontrivial `ℚ`-algebra `R`, `unsignedLogSeries` is not the power series of any
formal group homomorphism `𝔾ₘ → 𝔾ₐ`. -/
theorem not_exists_formalGroupHom_unsignedLogSeries [Nontrivial R] :
    ¬ ∃ f : TauCeti.FormalGroupHom (𝔾ₘ (R := R)) (𝔾ₐ (R := R)),
      f.toPowerSeries = unsignedLogSeries R := by
  rintro ⟨f, hf⟩
  have h2 := coeff_succ_hom_Gm_Ga f 1
  rw [hf] at h2
  simp only [Nat.reduceAdd, coeff_unsignedLogSeries, OfNat.ofNat_ne_zero, ↓reduceIte,
    Nat.cast_ofNat, pow_one, ← map_ofNat (algebraMap ℚ R) 2, ← map_mul] at h2
  have h1 : (1 : R) = -1 := by simpa using h2
  have h20 : (2 : R) = 0 := by linear_combination h1
  exact two_ne_zero_of_ratAlgebra h20

end RatAlgebra

end PaperLib.FormalGroup

/-! ### Section 2: Divided-power valuation dichotomy (`p` odd vs `p = 2`) -/

namespace PaperLib.Nat

open scoped _root_.Nat

/-- For any prime `p` and `n ≥ 1`, Legendre's formula gives `(p - 1) * v_p(n!) < n`. -/
theorem sub_one_mul_padicValNat_factorial_lt {p n : ℕ} (hp : p.Prime) (hn : 1 ≤ n) :
    (p - 1) * padicValNat p n ! < n := by
  rw [_root_.Nat.padicValNat_def, _root_.Nat.Prime.sub_one_mul_multiplicity_factorial hp]
  have hne : p.digits n ≠ [] := (_root_.Nat.digits_ne_nil_iff_ne_zero).mpr (by omega)
  have hlast : 0 < (p.digits n).getLast hne :=
    _root_.Nat.pos_of_ne_zero (_root_.Nat.getLast_digit_ne_zero p (by omega))
  have hsum : 0 < (p.digits n).sum := hlast.trans_le (List.le_sum_of_mem (List.getLast_mem hne))
  omega

/-- For any prime `p` and `n : ℕ`, `v_p(n!) ≤ n`. -/
theorem padicValNat_factorial_le {p : ℕ} (hp : p.Prime) (n : ℕ) :
    padicValNat p n ! ≤ n := by
  rcases _root_.Nat.eq_zero_or_pos n with rfl | hn
  · simp [_root_.Nat.padicValNat_def]
  · have hlt := sub_one_mul_padicValNat_factorial_lt hp hn
    have hp1 : 1 ≤ p - 1 := _root_.Nat.sub_pos_of_lt hp.one_lt
    calc padicValNat p n ! = 1 * padicValNat p n ! := (one_mul _).symm
      _ ≤ (p - 1) * padicValNat p n ! := _root_.Nat.mul_le_mul_right _ hp1
      _ ≤ n := hlt.le

/-- **Odd-prime divided-power growth**: for an odd prime `p ≠ 2` and `n ≥ 1`,
`v_p(n!) < n` and `(p - 1) * (n - v_p(n!)) ≥ n * (p - 2) + 1`. -/
theorem padicValNat_pow_sub_factorial {p n : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hn : 1 ≤ n) :
    padicValNat p n ! < n ∧ n * (p - 2) + 1 ≤ (p - 1) * (n - padicValNat p n !) := by
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have hlt := sub_one_mul_padicValNat_factorial_lt hp hn
  have hle : padicValNat p n ! ≤ n := padicValNat_factorial_le hp n
  have hv_lt : padicValNat p n ! < n := by
    have h2 : 2 * padicValNat p n ! ≤ (p - 1) * padicValNat p n ! :=
      _root_.Nat.mul_le_mul_right _ (by omega)
    omega
  refine ⟨hv_lt, ?_⟩
  have hsub_mul : (p - 1) * (n - padicValNat p n !) + (p - 1) * padicValNat p n ! =
      (p - 1) * n := by
    rw [← _root_.Nat.mul_add, _root_.Nat.sub_add_cancel hle]
  have hmul : (p - 1) * n = n * (p - 2) + n := by
    zify [show 2 ≤ p by omega, show 1 ≤ p by omega]
    ring
  omega

/-- **Exact `p = 2` obstruction**: for every `k : ℕ`, `v_2((2^k)!) = 2^k - 1`. -/
theorem padicValNat_two_factorial_two_pow (k : ℕ) :
    padicValNat 2 (2 ^ k)! = 2 ^ k - 1 := by
  simpa using TauCeti.sub_one_mul_padicValNat_factorial_pow 2 k

end PaperLib.Nat

namespace PaperLib.Padic

open _root_.Padic Filter Topology
open scoped _root_.Nat

variable {p : ℕ} [hp : Fact p.Prime]

/-- For an odd prime `p ≠ 2`, `(p : ℚ_[p])` lies in `IsLogExpConvergent`. -/
theorem isLogExpConvergent_p_of_ne_two (hp2 : p ≠ 2) :
    IsLogExpConvergent (p : ℚ_[p]) :=
  isLogExpConvergent_of_norm_le_inv hp2 (by rw [_root_.Padic.norm_p])

/-- Exact `p`-adic norm of `(p : ℚ_[p]) ^ n / (n! : ℚ_[p])`:
`‖p^n / n!‖ = p ^ (-(n - v_p(n!)))`. -/
theorem norm_p_pow_div_factorial_eq (n : ℕ) :
    ‖(p : ℚ_[p]) ^ n / (n ! : ℚ_[p])‖ = (p : ℝ) ^ (-((n : ℤ) - (padicValNat p n ! : ℤ))) := by
  have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  rw [norm_pow_div_factorial_eq, _root_.Padic.norm_p, ← zpow_neg_one,
    ← zpow_natCast ((p : ℝ) ^ (-1 : ℤ)) n, ← zpow_mul,
    ← zpow_natCast (p : ℝ) (padicValNat p n !), ← zpow_add₀ hp0]
  congr 1
  ring

/-- `‖p^n / n!‖ ≤ p ^ (-(n - v_p(n!)))` as a nonpositive integer power. -/
theorem norm_p_pow_div_factorial_le (n : ℕ) :
    ‖(p : ℚ_[p]) ^ n / (n ! : ℚ_[p])‖ ≤ (p : ℝ) ^ (-((n - padicValNat p n ! : ℕ) : ℤ)) := by
  have hle : padicValNat p n ! ≤ n := PaperLib.Nat.padicValNat_factorial_le hp.out n
  rw [norm_p_pow_div_factorial_eq, Int.ofNat_sub hle]

/-- **Divided-power convergence for odd primes**: for `p ≠ 2`, `(p : ℚ_[p]) ^ n / n! → 0` as
`n → ∞`. -/
theorem tendsto_p_pow_div_factorial_zero_of_ne_two (hp2 : p ≠ 2) :
    Tendsto (fun n : ℕ ↦ (p : ℚ_[p]) ^ n / (n ! : ℚ_[p])) atTop (𝓝 0) := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
  have hsub_pos : (0 : ℝ) < (p : ℝ) - 1 := sub_pos.mpr hp1
  have hr_lt : (p : ℝ) ^ (-((1 : ℝ) / ((p : ℝ) - 1))) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg hp1 (neg_neg_of_pos (div_pos one_pos hsub_pos))
  refine squeeze_zero_norm (fun n ↦ ?_)
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hr_lt)
  exact norm_pow_div_factorial_le_geometric (isLogExpConvergent_p_of_ne_two hp2) n

/-- **Exact `p = 2` non-vanishing**: for every `k : ℕ`, `‖2^(2^k) / (2^k)!‖_2 = 2⁻¹`. -/
theorem norm_two_pow_two_pow_div_factorial (k : ℕ) :
    ‖(2 : ℚ_[2]) ^ (2 ^ k) / ((2 ^ k)! : ℚ_[2])‖ = (2 : ℝ)⁻¹ := by
  have hcast : ((2 : ℕ) : ℚ_[2]) = 2 := by norm_num
  rw [← hcast, norm_p_pow_div_factorial_eq, PaperLib.Nat.padicValNat_two_factorial_two_pow]
  have hpos : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
  rw [Int.ofNat_sub hpos]
  norm_num

/-- **Divided-power divergence at `p = 2`**: `2^n / n!` does not tend to `0` in `ℚ_[2]`. -/
theorem not_tendsto_two_pow_div_factorial_zero :
    ¬ Tendsto (fun n : ℕ ↦ (2 : ℚ_[2]) ^ n / (n ! : ℚ_[2])) atTop (𝓝 0) := by
  intro ht
  have hpow : Tendsto (fun k : ℕ ↦ 2 ^ k) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by decide)
  have hsub : Tendsto (fun k : ℕ ↦ ‖(2 : ℚ_[2]) ^ (2 ^ k) / ((2 ^ k)! : ℚ_[2])‖) atTop (𝓝 0) :=
    (ht.comp hpow).norm.trans (by simp)
  have hconst : Tendsto (fun _ : ℕ ↦ (2 : ℝ)⁻¹) atTop (𝓝 0) := by
    simpa only [norm_two_pow_two_pow_div_factorial] using hsub
  have hlim := tendsto_nhds_unique hconst tendsto_const_nhds
  norm_num at hlim

end PaperLib.Padic

/-! ### Section 3: Rezk's $p$-adic logarithm on $\mathbb{Z}_p^\times$ -/

namespace PaperLib.Padic

open _root_.Padic
open scoped _root_.Nat

section RezkLogDef

variable {p : ℕ} [hp : Fact p.Prime]

private lemma coe_padicInt_norm_le_one (x : ℤ_[p]) : ‖(x : ℚ_[p])‖ ≤ 1 := by
  rw [← PadicInt.norm_def]
  exact PadicInt.norm_le_one x

private lemma norm_coe_sq_sub_one_le_two (ξ : ℤ_[2]ˣ) :
    ‖((ξ : ℤ_[2]) : ℚ_[2]) ^ 2 - 1‖ ≤ ((2 : ℕ) : ℝ) ^ (-((3 : ℕ) : ℤ)) := by
  have h8 : (8 : ℤ_[2]) ∣ (ξ : ℤ_[2]) ^ 2 - 1 :=
    PadicInt.eight_dvd_sq_sub_one_of_isUnit ξ.isUnit
  have h8pow : (((2 : ℕ) : ℤ_[2]) ^ 3) = 8 := by norm_num
  rw [← PadicInt.coe_one, ← PadicInt.coe_pow, ← PadicInt.coe_sub, ← PadicInt.norm_def,
    PadicInt.norm_le_pow_iff_mem_span_pow, Ideal.mem_span_singleton, h8pow]
  exact h8

/-- For an odd prime `p ≠ 2` and any unit `ξ : ℤ_[p]ˣ`, `(ξ : ℚ_[p]) ^ (p - 1) - 1` lies in
the $p$-adic logarithm convergence disc `IsLogExpConvergent`. -/
theorem isLogExpConvergent_coe_pow_sub_one_sub_one (hp2 : p ≠ 2) (ξ : ℤ_[p]ˣ) :
    IsLogExpConvergent (((ξ : ℤ_[p]) : ℚ_[p]) ^ (p - 1) - 1) := by
  refine isLogExpConvergent_of_norm_le_inv hp2 ?_
  have hu : PadicInt.toZMod ((ξ : ℤ_[p]) ^ (p - 1) - 1) = 0 := by
    rw [map_sub, map_pow, map_one]
    have hunit : IsUnit (PadicInt.toZMod (ξ : ℤ_[p])) :=
      ξ.isUnit.map (PadicInt.toZMod : ℤ_[p] →+* ZMod p)
    have hne : PadicInt.toZMod (ξ : ℤ_[p]) ≠ 0 := hunit.ne_zero
    rw [ZMod.pow_card_sub_one_eq_one hne, sub_self]
  have hdvd : (p : ℤ_[p]) ∣ (ξ : ℤ_[p]) ^ (p - 1) - 1 :=
    (PadicInt.toZMod_eq_zero_iff_dvd _).mp hu
  have hnorm : ‖(ξ : ℤ_[p]) ^ (p - 1) - 1‖ ≤ (p : ℝ) ^ (-((1 : ℕ) : ℤ)) := by
    rw [PadicInt.norm_le_pow_iff_mem_span_pow, pow_one, Ideal.mem_span_singleton]
    exact hdvd
  simpa [PadicInt.norm_def] using hnorm

/-- For any prime `p` (including `p = 2`) and any unit `ξ : ℤ_[p]ˣ`,
`((ξ : ℚ_[p]) ^ (p - 1)) ^ 2 - 1` lies in `IsLogExpConvergent`. -/
theorem isLogExpConvergent_coe_pow_sub_one_sq_sub_one (ξ : ℤ_[p]ˣ) :
    IsLogExpConvergent ((((ξ : ℤ_[p]) : ℚ_[p]) ^ (p - 1)) ^ 2 - 1) := by
  by_cases hp2 : p = 2
  · subst hp2
    rw [isLogExpConvergent_two_iff]
    simp only [Nat.reduceSub, pow_one]
    have hle : ((2 : ℕ) : ℝ) ^ (-((3 : ℕ) : ℤ)) ≤ (4 : ℝ)⁻¹ := by norm_num
    exact (norm_coe_sq_sub_one_le_two ξ).trans hle
  · have h1 := isLogExpConvergent_coe_pow_sub_one_sub_one hp2 ξ
    have hmul : (((ξ : ℤ_[p]) : ℚ_[p]) ^ (p - 1)) ^ 2 - 1 =
        ((((ξ : ℤ_[p]) : ℚ_[p]) ^ (p - 1)) - 1) *
          ((((ξ : ℤ_[p]) : ℚ_[p]) ^ (p - 1)) + 1) := by ring
    rw [hmul]
    refine h1.mul_of_norm_le_one ?_
    have hx : (((ξ : ℤ_[p]) : ℚ_[p]) ^ (p - 1)) + 1 =
        (((ξ : ℤ_[p]) ^ (p - 1) + 1 : ℤ_[p]) : ℚ_[p]) := by push_cast; rfl
    rw [hx]
    exact coe_padicInt_norm_le_one _

/-- **Rezk's $p$-adic logarithm** on `ℤ_[p]ˣ`, defined uniformly for all primes `p` by
`rezkLog ξ = (2 * p)⁻¹ * log((ξ^(p - 1))^2)`. -/
noncomputable def rezkLog (ξ : ℤ_[p]ˣ) : ℚ_[p] :=
  (2 * p : ℚ_[p])⁻¹ * padicLogOneAdd ((((ξ : ℤ_[p]) : ℚ_[p]) ^ (p - 1)) ^ 2 - 1)

/-- Definitional unfolding of `PaperLib.Padic.rezkLog`. -/
theorem rezkLog_def (ξ : ℤ_[p]ˣ) :
    rezkLog ξ =
      (2 * p : ℚ_[p])⁻¹ * padicLogOneAdd ((((ξ : ℤ_[p]) : ℚ_[p]) ^ (p - 1)) ^ 2 - 1) := by
  rfl

@[simp]
theorem rezkLog_one : rezkLog (1 : ℤ_[p]ˣ) = 0 := by
  simp [rezkLog_def]

/-- Rezk's `p`-adic logarithm converts multiplication in `ℤ_[p]ˣ` into addition in `ℚ_[p]`. -/
theorem rezkLog_mul (ξ η : ℤ_[p]ˣ) :
    rezkLog (ξ * η) = rezkLog ξ + rezkLog η := by
  have hξ := isLogExpConvergent_coe_pow_sub_one_sq_sub_one ξ
  have hη := isLogExpConvergent_coe_pow_sub_one_sq_sub_one η
  have hmul : ((((ξ * η : ℤ_[p]ˣ) : ℤ_[p]) : ℚ_[p]) ^ (p - 1)) ^ 2 - 1 =
      ((((ξ : ℤ_[p]) : ℚ_[p]) ^ (p - 1)) ^ 2 - 1) +
      ((((η : ℤ_[p]) : ℚ_[p]) ^ (p - 1)) ^ 2 - 1) +
      (((((ξ : ℤ_[p]) : ℚ_[p]) ^ (p - 1)) ^ 2 - 1) *
        ((((η : ℤ_[p]) : ℚ_[p]) ^ (p - 1)) ^ 2 - 1)) := by
    simp only [Units.val_mul, PadicInt.coe_mul, mul_pow]
    ring
  rw [rezkLog_def, hmul, padicLogOneAdd_add_mul hξ hη, mul_add, rezkLog_def, rezkLog_def]

end RezkLogDef

/-- Rezk's $p$-adic logarithm as a group homomorphism `ℤ_[p]ˣ →* Multiplicative ℚ_[p]`. -/
noncomputable def rezkLogHom (p : ℕ) [Fact p.Prime] : ℤ_[p]ˣ →* Multiplicative ℚ_[p] where
  toFun ξ := Multiplicative.ofAdd (rezkLog ξ)
  map_one' := by
    change Multiplicative.ofAdd (rezkLog (1 : ℤ_[p]ˣ)) = Multiplicative.ofAdd (0 : ℚ_[p])
    rw [rezkLog_one]
  map_mul' ξ η := by
    change Multiplicative.ofAdd (rezkLog (ξ * η)) =
      Multiplicative.ofAdd (rezkLog ξ + rezkLog η)
    rw [rezkLog_mul]

section RezkLogProps

variable {p : ℕ} [hp : Fact p.Prime]

@[simp]
theorem rezkLogHom_apply (ξ : ℤ_[p]ˣ) :
    (rezkLogHom p ξ).toAdd = rezkLog ξ := by
  rfl

@[simp]
theorem rezkLog_inv (ξ : ℤ_[p]ˣ) : rezkLog ξ⁻¹ = -rezkLog ξ := by
  have h := rezkLog_mul ξ ξ⁻¹
  rw [mul_inv_cancel, rezkLog_one] at h
  exact eq_neg_of_add_eq_zero_right h.symm

/-- Rezk's `p`-adic logarithm converts division in `ℤ_[p]ˣ` into subtraction in `ℚ_[p]`. -/
theorem rezkLog_div (ξ η : ℤ_[p]ˣ) : rezkLog (ξ / η) = rezkLog ξ - rezkLog η := by
  rw [div_eq_mul_inv, rezkLog_mul, rezkLog_inv, sub_eq_add_neg]

/-- Rezk's `p`-adic logarithm pulls natural-number exponents out as scalar multiples. -/
theorem rezkLog_pow (ξ : ℤ_[p]ˣ) (n : ℕ) : rezkLog (ξ ^ n) = (n : ℚ_[p]) * rezkLog ξ := by
  have h := congrArg (@Multiplicative.toAdd ℚ_[p]) (map_pow (rezkLogHom p) ξ n)
  simpa only [rezkLogHom_apply, toAdd_pow, nsmul_eq_mul] using h

/-- Rezk's `p`-adic logarithm pulls integer exponents out as scalar multiples. -/
theorem rezkLog_zpow (ξ : ℤ_[p]ˣ) (n : ℤ) : rezkLog (ξ ^ n) = (n : ℚ_[p]) * rezkLog ξ := by
  have h := congrArg (@Multiplicative.toAdd ℚ_[p]) (map_zpow (rezkLogHom p) ξ n)
  simpa only [rezkLogHom_apply, toAdd_zpow, zsmul_eq_mul] using h

/-- For an odd prime `p ≠ 2`, `rezkLog ξ = p⁻¹ * log(ξ^(p - 1))`. -/
theorem rezkLog_eq_of_ne_two (hp2 : p ≠ 2) (ξ : ℤ_[p]ˣ) :
    rezkLog ξ = (p : ℚ_[p])⁻¹ * padicLogOneAdd (((ξ : ℤ_[p]) : ℚ_[p]) ^ (p - 1) - 1) := by
  have hu := isLogExpConvergent_coe_pow_sub_one_sub_one hp2 ξ
  have hsq : ((((ξ : ℤ_[p]) : ℚ_[p]) ^ (p - 1)) ^ 2 - 1) =
      (((ξ : ℤ_[p]) : ℚ_[p]) ^ (p - 1) - 1) + (((ξ : ℤ_[p]) : ℚ_[p]) ^ (p - 1) - 1) +
        ((((ξ : ℤ_[p]) : ℚ_[p]) ^ (p - 1) - 1) * (((ξ : ℤ_[p]) : ℚ_[p]) ^ (p - 1) - 1)) := by
    ring
  rw [rezkLog_def, hsq, padicLogOneAdd_add_mul hu hu, ← two_mul]
  have h2 : (2 : ℚ_[p]) ≠ 0 := by norm_num
  rw [mul_inv, mul_comm (2 : ℚ_[p])⁻¹ (p : ℚ_[p])⁻¹, mul_assoc, ← mul_assoc (2 : ℚ_[p])⁻¹,
    inv_mul_cancel₀ h2, one_mul]

/-- For `p = 2`, `rezkLog ξ = 4⁻¹ * log(ξ^2)`. -/
theorem rezkLog_two_eq (ξ : ℤ_[2]ˣ) :
    rezkLog ξ = (4 : ℚ_[2])⁻¹ * padicLogOneAdd (((ξ : ℤ_[2]) : ℚ_[2]) ^ 2 - 1) := by
  rw [rezkLog_def]
  norm_num

/-- At `p = 2`, `‖rezkLog ξ‖ ≤ 2⁻¹`. -/
theorem norm_rezkLog_two_le (ξ : ℤ_[2]ˣ) : ‖rezkLog ξ‖ ≤ (2 : ℝ)⁻¹ := by
  have hu : IsLogExpConvergent (((ξ : ℤ_[2]) : ℚ_[2]) ^ 2 - 1) := by
    simpa using isLogExpConvergent_coe_pow_sub_one_sq_sub_one ξ
  have h4norm : ‖(4 : ℚ_[2])‖ = (4 : ℝ)⁻¹ := by
    rw [show (4 : ℚ_[2]) = ((2 : ℕ) : ℚ_[2]) ^ 2 by norm_num, norm_pow, _root_.Padic.norm_p]
    norm_num
  rw [rezkLog_two_eq, norm_mul, norm_inv, h4norm, inv_inv, norm_padicLogOneAdd_eq hu]
  calc (4 : ℝ) * ‖((ξ : ℤ_[2]) : ℚ_[2]) ^ 2 - 1‖
      ≤ (4 : ℝ) * ((2 : ℕ) : ℝ) ^ (-((3 : ℕ) : ℤ)) := by
        gcongr
        exact norm_coe_sq_sub_one_le_two ξ
    _ = (2 : ℝ)⁻¹ := by norm_num

/-- `rezkLog ξ` has $p$-adic norm at most `1` (so it takes values in `ℤ_[p]`). -/
theorem norm_rezkLog_le_one (ξ : ℤ_[p]ˣ) : ‖rezkLog ξ‖ ≤ 1 := by
  have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  by_cases hp2 : p = 2
  · subst hp2
    exact (norm_rezkLog_two_le ξ).trans (by norm_num)
  · have h1 := isLogExpConvergent_coe_pow_sub_one_sub_one hp2 ξ
    rw [rezkLog_eq_of_ne_two hp2, norm_mul, norm_inv, _root_.Padic.norm_p, inv_inv,
      norm_padicLogOneAdd_eq h1]
    calc (p : ℝ) * ‖((ξ : ℤ_[p]) : ℚ_[p]) ^ (p - 1) - 1‖
        ≤ (p : ℝ) * (p : ℝ)⁻¹ := by gcongr; exact h1.norm_le_inv
      _ = 1 := mul_inv_cancel₀ hp0

end RezkLogProps

end PaperLib.Padic

/-! ### Section 4: General `δ`-ring kernel characterizations and canonical `DeltaRing p ℤ_[p]` -/

namespace PaperLib.DeltaRing

open _root_.DeltaRing

section GeneralDeltaRing

variable {p : ℕ} [Fact p.Prime] {R : Type*} [CommRing R] [_root_.DeltaRing p R]

/-- On any unit `ξ : Rˣ` of a `δ`-ring `R`, `φ(ξ) = ξ^p * (1 + p * (δ(ξ) * ξ⁻ᵖ))`. -/
theorem frobeniusLift_unit_eq_pow_mul_one_add (ξ : Rˣ) :
    frobeniusLift p (ξ : R) =
      (ξ : R) ^ p * (1 + (p : R) * (delta p (ξ : R) * ((ξ⁻¹ : Rˣ) : R) ^ p)) := by
  have h1 : (ξ : R) ^ p * ((ξ⁻¹ : Rˣ) : R) ^ p = 1 := by
    rw [← mul_pow, Units.mul_inv, one_pow]
  rw [frobeniusLift_apply]
  linear_combination -(p : R) * delta p (ξ : R) * h1

/-- In any `δ`-ring `R`, `φ(x) = x^p` iff `p * δ(x) = 0`. -/
theorem frobeniusLift_eq_pow_iff (x : R) :
    frobeniusLift p x = x ^ p ↔ (p : R) * delta p x = 0 := by
  rw [frobeniusLift_apply, add_eq_left]

/-- On a `p`-torsion-free `δ`-ring `R`, a unit `ξ : Rˣ` satisfies `φ(ξ) = ξ^p` iff `δ(ξ) = 0`. -/
theorem frobeniusLift_unit_eq_pow_iff_delta_eq_zero (hpR : IsSMulRegular R (p : R)) (ξ : Rˣ) :
    frobeniusLift p (ξ : R) = (ξ : R) ^ p ↔ delta p (ξ : R) = 0 :=
  (isDeltaConstant_iff_frobeniusLift_eq_pow hpR).symm

end GeneralDeltaRing

section TwoDeltaRing

variable {R : Type*} [CommRing R] [_root_.DeltaRing 2 R]

/-- At `p = 2`, for any unit `ξ : Rˣ` in a `δ`-ring `R`, setting `u = δ(ξ) * (ξ⁻¹)^2` gives
`(φ(ξ) * (ξ⁻¹)^2)^2 = 1 + 4 * (u + u^2)`. -/
theorem frobeniusLift_mul_inv_sq_sq_two (ξ : Rˣ) :
    (frobeniusLift 2 (ξ : R) * ((ξ⁻¹ : Rˣ) : R) ^ 2) ^ 2 =
      1 + 4 * (delta 2 (ξ : R) * ((ξ⁻¹ : Rˣ) : R) ^ 2 +
        (delta 2 (ξ : R) * ((ξ⁻¹ : Rˣ) : R) ^ 2) ^ 2) := by
  have hmul : (ξ : R) ^ 2 * ((ξ⁻¹ : Rˣ) : R) ^ 2 = 1 := by
    rw [← mul_pow, Units.mul_inv, one_pow]
  have hφ : frobeniusLift 2 (ξ : R) * ((ξ⁻¹ : Rˣ) : R) ^ 2 =
      1 + 2 * (delta 2 (ξ : R) * ((ξ⁻¹ : Rˣ) : R) ^ 2) := by
    rw [frobeniusLift_apply]
    linear_combination hmul
  rw [hφ]
  ring

/-- At `p = 2`, over a `2`-torsion-free `δ`-ring `R`, `φ(ξ)^2 = ξ^4` iff `u + u^2 = 0` where
`u = δ(ξ) * (ξ⁻¹)^2`. -/
theorem frobeniusLift_sq_eq_pow_four_iff_two (h2 : IsSMulRegular R (2 : R)) (ξ : Rˣ) :
    frobeniusLift 2 (ξ : R) ^ 2 = (ξ : R) ^ 4 ↔
      delta 2 (ξ : R) * ((ξ⁻¹ : Rˣ) : R) ^ 2 +
        (delta 2 (ξ : R) * ((ξ⁻¹ : Rˣ) : R) ^ 2) ^ 2 = 0 := by
  set u : R := delta 2 (ξ : R) * ((ξ⁻¹ : Rˣ) : R) ^ 2
  have h4 : IsSMulRegular R (4 : R) := by
    have hmul : (4 : R) = 2 * 2 := by norm_num
    rw [hmul]
    exact h2.mul h2
  have hunit : IsUnit (((ξ⁻¹ : Rˣ) : R) ^ 4) := (ξ⁻¹ : Rˣ).isUnit.pow 4
  have hpow4 : ((ξ⁻¹ : Rˣ) : R) ^ 4 = (((ξ⁻¹ : Rˣ) : R) ^ 2) ^ 2 := by ring
  have h1 : (ξ : R) ^ 4 * ((ξ⁻¹ : Rˣ) : R) ^ 4 = 1 := by
    rw [← mul_pow, Units.mul_inv, one_pow]
  calc frobeniusLift 2 (ξ : R) ^ 2 = (ξ : R) ^ 4
      ↔ frobeniusLift 2 (ξ : R) ^ 2 * ((ξ⁻¹ : Rˣ) : R) ^ 4 =
          (ξ : R) ^ 4 * ((ξ⁻¹ : Rˣ) : R) ^ 4 := hunit.mul_left_inj.symm
    _ ↔ (frobeniusLift 2 (ξ : R) * ((ξ⁻¹ : Rˣ) : R) ^ 2) ^ 2 = 1 := by
          rw [h1, hpow4, ← mul_pow]
    _ ↔ 1 + 4 * (u + u ^ 2) = 1 := by rw [frobeniusLift_mul_inv_sq_sq_two]
    _ ↔ (4 : R) * (u + u ^ 2) = 0 := by rw [add_eq_left]
    _ ↔ u + u ^ 2 = 0 := by
          refine ⟨fun h ↦ h4 (by simpa [smul_eq_mul, mul_zero] using h), fun h ↦ by simp [h]⟩

/-- **General `p = 2` Jacobson repair**: if `R` is `2`-torsion-free with `(2 : R) ∈ J(R)` and
`2 ∣ δ(ξ)`, then `φ(ξ)^2 = ξ^4 ↔ δ(ξ) = 0`. -/
theorem frobeniusLift_sq_eq_pow_four_iff_delta_eq_zero_of_dvd (h2 : IsSMulRegular R (2 : R))
    (h2J : (2 : R) ∈ Ideal.jacobson ⊥) {ξ : Rˣ} (hdvd : (2 : R) ∣ delta 2 (ξ : R)) :
    frobeniusLift 2 (ξ : R) ^ 2 = (ξ : R) ^ 4 ↔ delta 2 (ξ : R) = 0 := by
  rw [frobeniusLift_sq_eq_pow_four_iff_two h2]
  set u : R := delta 2 (ξ : R) * ((ξ⁻¹ : Rˣ) : R) ^ 2
  have hu_dvd : (2 : R) ∣ u := dvd_mul_of_dvd_left hdvd _
  have h1u_mem : (1 + u) - 1 ∈ Ring.jacobson R := by
    rw [add_sub_cancel_left, ← Ideal.jacobson_bot]
    obtain ⟨d, hd⟩ := hu_dvd
    rw [hd]
    exact (Ideal.jacobson ⊥).mul_mem_right d h2J
  obtain ⟨w, hw⟩ := Ideal.isUnit_of_sub_one_mem_jacobson (1 + u) h1u_mem
  have hunit_inv : IsUnit (((ξ⁻¹ : Rˣ) : R) ^ 2) := (ξ⁻¹ : Rˣ).isUnit.pow 2
  have hfact : u + u ^ 2 = u * (1 + u) := by ring
  rw [hfact, ← hw, w.isUnit.mul_left_eq_zero]
  exact hunit_inv.mul_left_eq_zero

end TwoDeltaRing

section PadicIntDeltaRing

private lemma padic_dvd_sub_pow (p : ℕ) [Fact p.Prime] (x : ℤ_[p]) :
    (p : ℤ_[p]) ∣ x - x ^ p := by
  refine (PadicInt.toZMod_eq_zero_iff_dvd _).mp ?_
  rw [map_sub, map_pow, ZMod.pow_card, sub_self]

/-- Multiplication by `(p : ℤ_[p])` is regular on `ℤ_[p]`. -/
theorem isSMulRegular_padicInt_p (p : ℕ) [hp : Fact p.Prime] :
    IsSMulRegular ℤ_[p] (p : ℤ_[p]) := by
  intro x y hxy
  have hp0 : (p : ℤ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  exact mul_left_cancel₀ hp0 (by simpa only [smul_eq_mul] using hxy)

/-- Canonical `δ`-ring structure on `ℤ_[p]` with Frobenius lift `RingHom.id ℤ_[p]` and
`δ(x) = (x - x^p) / p`. -/
@[instance_reducible]
noncomputable instance instPadicInt (p : ℕ) [hp : Fact p.Prime] : _root_.DeltaRing p ℤ_[p] :=
  ofFrobeniusLift p (isSMulRegular_padicInt_p p) (RingHom.id ℤ_[p])
    (fun x ↦ ⟨((x : ℚ_[p]) - (x : ℚ_[p]) ^ p) / (p : ℚ_[p]), by
      obtain ⟨y, hy⟩ := padic_dvd_sub_pow p x
      have hp0 : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
      have hcast : ((x : ℚ_[p]) - (x : ℚ_[p]) ^ p) / (p : ℚ_[p]) = (y : ℚ_[p]) := by
        have hy' := congrArg ((↑) : ℤ_[p] → ℚ_[p]) hy
        push_cast at hy'
        rw [hy', mul_div_cancel_left₀ _ hp0]
      rw [hcast]
      exact y.2⟩)
    fun x ↦ by
      have hp0 : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
      apply PadicInt.ext
      change (x : ℚ_[p]) = (x : ℚ_[p]) ^ p +
        (p : ℚ_[p]) * (((x : ℚ_[p]) - (x : ℚ_[p]) ^ p) / (p : ℚ_[p]))
      rw [mul_div_cancel₀ _ hp0]
      ring

/-- The Frobenius lift on the canonical `δ`-ring `ℤ_[p]` is the identity. -/
@[simp, grind =]
theorem frobeniusLift_padicInt (p : ℕ) [Fact p.Prime] :
    frobeniusLift p = RingHom.id ℤ_[p] :=
  frobeniusLift_ofFrobeniusLift _ _ _ _

/-- Explicit formula in `ℚ_[p]` for `DeltaRing.delta p` on `ℤ_[p]`. -/
theorem coe_delta_padicInt (p : ℕ) [Fact p.Prime] (x : ℤ_[p]) :
    ((delta p x : ℤ_[p]) : ℚ_[p]) = ((x : ℚ_[p]) - (x : ℚ_[p]) ^ p) / (p : ℚ_[p]) := by
  rfl

/-- `(p : ℤ_[p]) * δ(x) = x - x^p` in `ℤ_[p]`. -/
theorem p_mul_delta_padicInt (p : ℕ) [Fact p.Prime] (x : ℤ_[p]) :
    (p : ℤ_[p]) * delta p x = x - x ^ p := by
  have h := frobeniusLift_sub_pow (p := p) x
  rw [frobeniusLift_padicInt, RingHom.id_apply] at h
  exact h.symm

/-- In `ℤ_[p]`, `x` is `δ`-constant iff `x^p = x`. -/
theorem isDeltaConstant_padicInt_iff (p : ℕ) [Fact p.Prime] (x : ℤ_[p]) :
    IsDeltaConstant p x ↔ x ^ p = x := by
  rw [isDeltaConstant_iff_frobeniusLift_eq_pow (isSMulRegular_padicInt_p p),
    frobeniusLift_padicInt, RingHom.id_apply, eq_comm]

/-- `PaperLib.DeltaRing.instPadicInt p` is the unique `δ`-ring structure on `ℤ_[p]`. -/
noncomputable instance instUniquePadicInt (p : ℕ) [Fact p.Prime] :
    Unique (_root_.DeltaRing p ℤ_[p]) where
  default := instPadicInt p
  uniq inst := ext_of_isSMulRegular (isSMulRegular_padicInt_p p) <| by
    rw [@PadicInt.ringHom_eq_id p _ (@frobeniusLift p _ ℤ_[p] _ inst),
      @PadicInt.ringHom_eq_id p _ (@frobeniusLift p _ ℤ_[p] _ (instPadicInt p))]

end PadicIntDeltaRing

end PaperLib.DeltaRing

/-! ### Section 5: Kernel theorems for `PaperLib.Padic.rezkLog` and `p = 2` sharpness -/

namespace PaperLib.Padic

open _root_.Padic

variable {p : ℕ} [hp : Fact p.Prime]

/-- **Odd-prime kernel of `rezkLog`**: for `p ≠ 2`, `rezkLog ξ = 0 ↔ (ξ : ℤ_[p])^p = ξ`. -/
theorem rezkLog_eq_zero_iff_of_ne_two (hp2 : p ≠ 2) (ξ : ℤ_[p]ˣ) :
    rezkLog ξ = 0 ↔ (ξ : ℤ_[p]) ^ p = (ξ : ℤ_[p]) := by
  have hp0 : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  have hu := isLogExpConvergent_coe_pow_sub_one_sub_one hp2 ξ
  rw [rezkLog_eq_of_ne_two hp2, mul_eq_zero, inv_eq_zero, or_iff_right hp0, ← norm_eq_zero,
    norm_padicLogOneAdd_eq hu, norm_eq_zero, sub_eq_zero]
  have hp1 : 1 ≤ p := hp.out.one_le
  constructor
  · intro h
    have hz : (ξ : ℤ_[p]) ^ (p - 1) = 1 :=
      PadicInt.coe_inj.mp (by simpa using h)
    calc (ξ : ℤ_[p]) ^ p = (ξ : ℤ_[p]) ^ (p - 1) * (ξ : ℤ_[p]) := by
          rw [← pow_succ, Nat.sub_add_cancel hp1]
      _ = (ξ : ℤ_[p]) := by rw [hz, one_mul]
  · intro h
    have hmul : (ξ : ℤ_[p]) ^ (p - 1) * (ξ : ℤ_[p]) = 1 * (ξ : ℤ_[p]) := by
      rw [← pow_succ, Nat.sub_add_cancel hp1, one_mul, h]
    have hz : (ξ : ℤ_[p]) ^ (p - 1) = 1 := ξ.isUnit.mul_right_cancel hmul
    have hz' := congrArg ((↑) : ℤ_[p] → ℚ_[p]) hz
    simpa using hz'

/-- **Odd-prime `δ`-kernel of `rezkLog`**: for `p ≠ 2`, `rezkLog ξ = 0 ↔ δ(ξ) = 0`. -/
theorem rezkLog_eq_zero_iff_delta_eq_zero_of_ne_two (hp2 : p ≠ 2) (ξ : ℤ_[p]ˣ) :
    rezkLog ξ = 0 ↔ _root_.DeltaRing.delta p (ξ : ℤ_[p]) = 0 := by
  rw [rezkLog_eq_zero_iff_of_ne_two hp2, ← PaperLib.DeltaRing.isDeltaConstant_padicInt_iff p,
    _root_.DeltaRing.isDeltaConstant_iff]

/-- **Kernel of `rezkLog` at `p = 2`**: `rezkLog ξ = 0 ↔ (ξ : ℤ_[2])^2 = 1`. -/
theorem rezkLog_eq_zero_iff_two (ξ : ℤ_[2]ˣ) :
    rezkLog ξ = 0 ↔ (ξ : ℤ_[2]) ^ 2 = 1 := by
  have h40 : (4 : ℚ_[2]) ≠ 0 := by norm_num
  have hu : IsLogExpConvergent (((ξ : ℤ_[2]) : ℚ_[2]) ^ 2 - 1) := by
    simpa using isLogExpConvergent_coe_pow_sub_one_sq_sub_one ξ
  rw [rezkLog_two_eq, mul_eq_zero, inv_eq_zero, or_iff_right h40, ← norm_eq_zero,
    norm_padicLogOneAdd_eq hu, norm_eq_zero, sub_eq_zero]
  exact ⟨fun h ↦ PadicInt.coe_inj.mp (by simpa using h),
    fun h ↦ by simpa using congrArg ((↑) : ℤ_[2] → ℚ_[2]) h⟩

/-- At `p = 2`, `rezkLog ξ = 0 ↔ ξ = 1 ∨ ξ = -1`. -/
theorem rezkLog_eq_zero_iff_one_or_neg_one_two (ξ : ℤ_[2]ˣ) :
    rezkLog ξ = 0 ↔ ξ = 1 ∨ ξ = -1 := by
  rw [rezkLog_eq_zero_iff_two, sq_eq_one_iff, Units.ext_iff, Units.ext_iff]
  simp

/-- At `p = 2`, `rezkLog ξ = 0 ↔ φ(ξ)^2 = ξ^4`. -/
theorem rezkLog_eq_zero_iff_frobeniusLift_sq_eq_pow_four_two (ξ : ℤ_[2]ˣ) :
    rezkLog ξ = 0 ↔ _root_.DeltaRing.frobeniusLift 2 (ξ : ℤ_[2]) ^ 2 = (ξ : ℤ_[2]) ^ 4 := by
  rw [rezkLog_eq_zero_iff_two, PaperLib.DeltaRing.frobeniusLift_padicInt, RingHom.id_apply]
  have hunit : IsUnit ((ξ : ℤ_[2]) ^ 2) := ξ.isUnit.pow 2
  constructor
  · intro h
    rw [show (ξ : ℤ_[2]) ^ 4 = ((ξ : ℤ_[2]) ^ 2) ^ 2 by ring, h, one_pow]
  · intro h
    have h4 : (ξ : ℤ_[2]) ^ 2 * 1 = (ξ : ℤ_[2]) ^ 2 * (ξ : ℤ_[2]) ^ 2 := by
      rw [mul_one, ← pow_add, show 2 + 2 = 4 by rfl, h]
    exact (hunit.mul_left_cancel h4).symm

/-- **Sharp `p = 2` counterexample**: `ξ = -1 ∈ ℤ_[2]ˣ` satisfies `rezkLog (-1) = 0`, yet
`(-1)^2 ≠ -1`. -/
theorem rezkLog_neg_one_two :
    rezkLog (-1 : ℤ_[2]ˣ) = 0 ∧ ((-1 : ℤ_[2]) ^ 2 ≠ (-1 : ℤ_[2])) := by
  refine ⟨(rezkLog_eq_zero_iff_two (-1)).mpr (by norm_num), ?_⟩
  norm_num

/-- **Sharp `p = 2` `δ`-counterexample**: `ξ = -1 ∈ ℤ_[2]ˣ` has `rezkLog (-1) = 0` and
`φ(-1) = -1 ≠ (-1)^2`, with `δ(-1) = -1 ≠ 0`. -/
theorem rezkLog_neg_one_two_delta :
    rezkLog (-1 : ℤ_[2]ˣ) = 0 ∧
      _root_.DeltaRing.frobeniusLift 2 (-1 : ℤ_[2]) = (-1 : ℤ_[2]) ∧
      _root_.DeltaRing.frobeniusLift 2 (-1 : ℤ_[2]) ≠ (-1 : ℤ_[2]) ^ 2 ∧
      _root_.DeltaRing.delta 2 (-1 : ℤ_[2]) = -1 ∧
      _root_.DeltaRing.delta 2 (-1 : ℤ_[2]) ≠ 0 := by
  have hneg : (-1 : ℤ_[2]) ≠ 1 := by norm_num
  have hδ : _root_.DeltaRing.delta 2 (-1 : ℤ_[2]) = -1 := by
    apply PadicInt.ext
    rw [PaperLib.DeltaRing.coe_delta_padicInt]
    norm_num
  refine ⟨rezkLog_neg_one_two.1, by simp, ?_, hδ, ?_⟩
  · simpa using hneg
  · rw [hδ]
    norm_num

/-- **Sharp `p = 2` repair (divisibility form)**: if `4 ∣ (ξ - ξ^2)` in `ℤ_[2]`, then
`rezkLog ξ = 0 ↔ ξ^2 = ξ`. -/
theorem rezkLog_eq_zero_iff_of_four_dvd_two (ξ : ℤ_[2]ˣ)
    (h4 : (4 : ℤ_[2]) ∣ (ξ : ℤ_[2]) - (ξ : ℤ_[2]) ^ 2) :
    rezkLog ξ = 0 ↔ (ξ : ℤ_[2]) ^ 2 = (ξ : ℤ_[2]) := by
  constructor
  · intro h
    rcases (rezkLog_eq_zero_iff_one_or_neg_one_two ξ).mp h with rfl | rfl
    · simp
    · exfalso
      simp only [Units.val_neg, Units.val_one, neg_sq, one_pow] at h4
      have hsub : (-1 : ℤ_[2]) - 1 = ((-2 : ℤ) : ℤ_[2]) := by norm_num
      rw [hsub, show (4 : ℤ_[2]) = ((2 : ℕ) : ℤ_[2]) ^ 2 by norm_num,
        PadicInt.pow_p_dvd_int_iff] at h4
      omega
  · intro h
    rw [rezkLog_eq_zero_iff_two]
    have hmul : (ξ : ℤ_[2]) * (ξ : ℤ_[2]) = (ξ : ℤ_[2]) * 1 := by rw [← sq, h, mul_one]
    have hξ1 : (ξ : ℤ_[2]) = 1 := ξ.isUnit.mul_left_cancel hmul
    rw [hξ1, one_pow]

/-- **Sharp `p = 2` repair (`δ`-ring form)**: if `2 ∣ δ(ξ)` in `ℤ_[2]`, then
`rezkLog ξ = 0 ↔ δ(ξ) = 0`. -/
theorem rezkLog_eq_zero_iff_delta_eq_zero_of_two_dvd_two (ξ : ℤ_[2]ˣ)
    (h2 : (2 : ℤ_[2]) ∣ _root_.DeltaRing.delta 2 (ξ : ℤ_[2])) :
    rezkLog ξ = 0 ↔ _root_.DeltaRing.delta 2 (ξ : ℤ_[2]) = 0 := by
  have h4 : (4 : ℤ_[2]) ∣ (ξ : ℤ_[2]) - (ξ : ℤ_[2]) ^ 2 := by
    rw [← PaperLib.DeltaRing.p_mul_delta_padicInt 2]
    rcases h2 with ⟨d, hd⟩
    refine ⟨d, ?_⟩
    rw [hd]
    norm_num
    ring
  rw [rezkLog_eq_zero_iff_of_four_dvd_two ξ h4, ← PaperLib.DeltaRing.isDeltaConstant_padicInt_iff 2,
    _root_.DeltaRing.isDeltaConstant_iff]

/-- Active nontrivial witness for `rezkLog_eq_zero_iff_delta_eq_zero_of_two_dvd_two`:
`ξ = 5 ∈ ℤ_[2]ˣ` satisfies `2 ∣ δ(5)`, `δ(5) = -10 ≠ 0`, and `rezkLog 5 ≠ 0`. -/
private theorem rezkLog_five_two_witness :
    ∃ ξ : ℤ_[2]ˣ, (ξ : ℤ_[2]) = 5 ∧ (2 : ℤ_[2]) ∣ _root_.DeltaRing.delta 2 (ξ : ℤ_[2]) ∧
      _root_.DeltaRing.delta 2 (ξ : ℤ_[2]) ≠ 0 ∧ rezkLog ξ ≠ 0 := by
  have hu : IsUnit (5 : ℤ_[2]) :=
    PadicInt.isUnit_natCast_iff.mpr (by decide)
  have hδ : _root_.DeltaRing.delta 2 (hu.unit : ℤ_[2]) = -10 := by
    apply PadicInt.ext
    rw [PaperLib.DeltaRing.coe_delta_padicInt]
    simp only [IsUnit.unit_spec]
    norm_cast
    norm_num
  refine ⟨hu.unit, by simp, ?_, ?_, ?_⟩
  · rw [hδ]
    exact ⟨-5, by norm_num⟩
  · rw [hδ]
    norm_num
  · intro h0
    have hsq := (rezkLog_eq_zero_iff_two hu.unit).mp h0
    simp only [IsUnit.unit_spec] at hsq
    have hmod : PadicInt.toZModPow 5 ((5 : ℤ_[2]) ^ 2) = PadicInt.toZModPow 5 (1 : ℤ_[2]) :=
      congrArg (PadicInt.toZModPow 5) hsq
    simp only [map_pow, map_ofNat, map_one] at hmod
    revert hmod
    decide

end PaperLib.Padic
