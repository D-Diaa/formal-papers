module

public import PaperLib.NumberTheory.WhittakerShimuraKummerEisenstein.SiegelPadicMeasure
public import Mathlib.NumberTheory.Bernoulli
public import Mathlib.NumberTheory.BernoulliPolynomials
public import Mathlib.NumberTheory.DirichletCharacter.Basic
public import Mathlib.NumberTheory.Padics.Complex
public import Mathlib.NumberTheory.Padics.Measure.AmiceTransform
public import Mathlib.RingTheory.PowerSeries.Binomial
public import TauCeti.NumberTheory.DirichletCharacter.GeneralizedBernoulli
public import TauCeti.NumberTheory.Padics.Measure.InverseWeight
public import TauCeti.NumberTheory.Padics.Measure.Moments
public import TauCeti.NumberTheory.Padics.Measure.PhiPsi
public import TauCeti.NumberTheory.Padics.Measure.Units.Basic
public import TauCeti.NumberTheory.Padics.PadicIntegers

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.PowerSeries.Substitution
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import TauCeti.NumberTheory.DirichletCharacter.Basic
import TauCeti.NumberTheory.Padics.Measure.RootAveraging.Rational
import TauCeti.NumberTheory.Padics.Measure.Topology.Amice
import TauCeti.NumberTheory.Padics.RingHoms

/-!
# p-Adic Dirichlet Bernoulli Measures and Euler-Removed Kummer Congruences

This module constructs the bounded `p`-adic Leopoldt/Mazur generalized Bernoulli measure
`μ_χ ∈ D(ℤ_[p], ℤ_[p])` for any Dirichlet character `χ : DirichletCharacter ℤ_[p] N` with
`¬ p ∣ N`, proves its Cartier `ψ`-eigenmeasure law `ψ(μ_χ) = χ(p) • μ_χ`, and restricts it to
the unit group `ℤ_[p]ˣ` to interpolate `(1 - χ(p) p^{k - 1}) (-B_{k, χ} / k)` with full
mod-`p^m` Kummer congruences.

## Main declarations

* `SiegelEisenstein.cyclotomicDenomPoly`, `SiegelEisenstein.dirichletNumerPoly`,
  `SiegelEisenstein.dirichletBernoulliSeries`: the rational power series `P_χ(X) / Q_N(X) ∈
  ℤ_[p]⟦X⟧` satisfying `((1 + X)^N - 1) F_χ(X) = ∑_{a<N} χ(a) (1 + X)^a` for `χ ≠ 1`.
* `SiegelEisenstein.dirichletBernoulliMeasure`,
  `SiegelEisenstein.dirichletBernoulliMeasure_ordinaryMoment`: the `p`-adic measure `μ_χ` whose
  `k`-th moment equals `B_{k + 1, χ} / (k + 1)`.
* `SiegelEisenstein.psiSeries_dirichletBernoulliSeries`,
  `SiegelEisenstein.psiMeasure_dirichletBernoulliMeasure`: exact Cartier `ψ`-eigenmeasure
  identity `ψ(μ_χ) = χ(p) • μ_χ`.
* `SiegelEisenstein.dirichletBernoulliUnitMeasure`,
  `SiegelEisenstein.dirichletBernoulliUnitMeasure_apply_unitsPowCharacter`,
  `SiegelEisenstein.dirichletBernoulliUnitMeasure_kummer`: unit-group Bernoulli measure
  interpolating `(1 - χ(p) p^{k - 1}) (-B_{k, χ} / k)` and its mod-`p^m` Kummer congruence.
* `SiegelEisenstein.dirichletBernoulliUnitMeasure_chi4_five_witness`: concrete `χ_{-4}` witness at
  `p = 5`, `k = 3`, and mod-`5^2` congruence to `k' = 23`.
-/

public noncomputable section

open PowerSeries TauCeti ContinuousMonoidHom PadicInt
open scoped AbstractMeasure PowerSeries.WithPiTopology

namespace SiegelEisenstein

section DirichletBernoulli

/-- Denominator polynomial `Q_N(X) = ∑_{m=0}^{N-1} (N choose (m + 1)) X^m` over `ℤ_[p]`,
satisfying `X * Q_N(X) = (1 + X)^N - 1` and `Q_N(0) = N`. -/
def cyclotomicDenomPoly (p N : ℕ) [Fact p.Prime] : Polynomial ℤ_[p] :=
  ∑ m ∈ Finset.range N, Polynomial.C (N.choose (m + 1) : ℤ_[p]) * Polynomial.X ^ m

/-- Definitional unfolding of `SiegelEisenstein.cyclotomicDenomPoly`. -/
theorem cyclotomicDenomPoly_def (p N : ℕ) [Fact p.Prime] :
    cyclotomicDenomPoly p N =
      ∑ m ∈ Finset.range N, Polynomial.C (N.choose (m + 1) : ℤ_[p]) * Polynomial.X ^ m :=
  (rfl)

variable {p : ℕ} [Fact p.Prime]

/-- Identity `X * Q_N(X) = (1 + X)^N - 1` in `(Polynomial ℤ_[p])`. -/
theorem X_mul_cyclotomicDenomPoly (N : ℕ) :
    Polynomial.X * cyclotomicDenomPoly p N = (1 + Polynomial.X) ^ N - 1 := by
  ext n
  rcases n with _ | n
  · have h0 : ((1 + Polynomial.X : Polynomial ℤ_[p]) ^ N).coeff 0 = 1 := by
      simp [Polynomial.coeff_zero_eq_eval_zero]
    simp [h0]
  · rw [Polynomial.coeff_X_mul, Polynomial.coeff_sub, Polynomial.coeff_one_add_X_pow,
      Polynomial.coeff_one, ite_eq_right (Nat.succ_ne_zero n), sub_zero]
    rw [cyclotomicDenomPoly, Polynomial.finsetSum_coeff]
    simp only [Polynomial.coeff_C_mul_X_pow, Finset.sum_ite_eq, Finset.mem_range]
    split_ifs with hlt
    · rfl
    · rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero]

/-- Constant coefficient of `cyclotomicDenomPoly p N` is `(N : ℤ_[p])`. -/
@[simp, grind =]
theorem coeff_zero_cyclotomicDenomPoly {N : ℕ} (hN : 1 ≤ N) :
    (cyclotomicDenomPoly p N).coeff 0 = (N : ℤ_[p]) := by
  rw [cyclotomicDenomPoly, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul_X_pow, Finset.sum_ite_eq, Finset.mem_range]
  simp [show 0 < N by omega]

/-- Whenever `¬ p ∣ N` (`N ≥ 1`), `cyclotomicDenomPoly p N` is a unit in `ℤ_[p]⟦X⟧`. -/
theorem isUnit_cyclotomicDenomPoly {N : ℕ} (hNp : ¬ p ∣ N) :
    IsUnit ((cyclotomicDenomPoly p N : Polynomial ℤ_[p]) : ℤ_[p]⟦X⟧) := by
  have hN : 1 ≤ N := by
    by_contra! h0
    have h0' : N = 0 := by omega
    exact hNp (h0' ▸ dvd_zero p)
  rw [PowerSeries.isUnit_iff_constantCoeff, ← coeff_zero_eq_constantCoeff_apply,
    Polynomial.coeff_coe, coeff_zero_cyclotomicDenomPoly hN]
  exact PadicInt.isUnit_natCast_iff.mpr hNp

/-- Numerator polynomial `P_χ(X) = ∑_{a=0}^{N-1} χ(a) ∑_{m=0}^{a-1} (a choose (m + 1)) X^m`
over `ℤ_[p]`, satisfying `X * P_χ(X) = ∑_{a=0}^{N-1} χ(a) (1 + X)^a` when `χ ≠ 1`. -/
def dirichletNumerPoly {N : ℕ} (χ : DirichletCharacter ℤ_[p] N) : Polynomial ℤ_[p] :=
  ∑ a ∈ Finset.range N,
    Polynomial.C (χ a) *
      ∑ m ∈ Finset.range a, Polynomial.C (a.choose (m + 1) : ℤ_[p]) * Polynomial.X ^ m

/-- Definitional unfolding of `SiegelEisenstein.dirichletNumerPoly`. -/
theorem dirichletNumerPoly_def {N : ℕ} (χ : DirichletCharacter ℤ_[p] N) :
    dirichletNumerPoly χ =
      ∑ a ∈ Finset.range N,
        Polynomial.C (χ a) *
          ∑ m ∈ Finset.range a, Polynomial.C (a.choose (m + 1) : ℤ_[p]) * Polynomial.X ^ m :=
  (rfl)

/-- Identity `X * P_χ(X) = ∑_{a=0}^{N-1} χ(a) (1 + X)^a` whenever `χ ≠ 1`. -/
theorem X_mul_dirichletNumerPoly {N : ℕ} {χ : DirichletCharacter ℤ_[p] N} (hχ : χ ≠ 1) :
    Polynomial.X * dirichletNumerPoly χ =
      ∑ a ∈ Finset.range N, Polynomial.C (χ a) * (1 + Polynomial.X) ^ a := by
  have hsum_zero : ∑ a ∈ Finset.range N, χ a = 0 :=
    DirichletCharacter.sum_range_eq_zero_of_ne_one χ hχ
  have hterm (a : ℕ) :
      Polynomial.X *
          (Polynomial.C (χ a) *
            ∑ m ∈ Finset.range a, Polynomial.C (a.choose (m + 1) : ℤ_[p]) * Polynomial.X ^ m) =
        Polynomial.C (χ a) * (1 + Polynomial.X) ^ a - Polynomial.C (χ a) := by
    have hinner :
        Polynomial.X *
            ∑ m ∈ Finset.range a, Polynomial.C (a.choose (m + 1) : ℤ_[p]) * Polynomial.X ^ m =
          (1 + Polynomial.X) ^ a - 1 := by
      simpa only [cyclotomicDenomPoly_def] using X_mul_cyclotomicDenomPoly (p := p) a
    calc
      Polynomial.X *
          (Polynomial.C (χ a) *
            ∑ m ∈ Finset.range a, Polynomial.C (a.choose (m + 1) : ℤ_[p]) * Polynomial.X ^ m)
          = Polynomial.C (χ a) *
              (Polynomial.X *
                ∑ m ∈ Finset.range a,
                  Polynomial.C (a.choose (m + 1) : ℤ_[p]) * Polynomial.X ^ m) := by ring
      _ = Polynomial.C (χ a) * ((1 + Polynomial.X) ^ a - 1) := by rw [hinner]
      _ = Polynomial.C (χ a) * (1 + Polynomial.X) ^ a - Polynomial.C (χ a) := by ring
  rw [dirichletNumerPoly, Finset.mul_sum]
  simp_rw [hterm, Finset.sum_sub_distrib]
  have hCzero : (∑ a ∈ Finset.range N, Polynomial.C (χ a) : Polynomial ℤ_[p]) = 0 := by
    rw [← map_sum, hsum_zero, map_zero]
  rw [hCzero, sub_zero]

/-- `p`-adic Leopoldt/Mazur power series `F_χ(X) = P_χ(X) / Q_N(X) ∈ ℤ_[p]⟦X⟧` for any
Dirichlet character `χ : DirichletCharacter ℤ_[p] N` with `¬ p ∣ N`. -/
def dirichletBernoulliSeries {N : ℕ} (hNp : ¬ p ∣ N)
    (χ : DirichletCharacter ℤ_[p] N) : ℤ_[p]⟦X⟧ :=
  ((dirichletNumerPoly χ : Polynomial ℤ_[p]) : ℤ_[p]⟦X⟧) *
    ↑(isUnit_cyclotomicDenomPoly (p := p) hNp).unit⁻¹

/-- Definitional unfolding of `SiegelEisenstein.dirichletBernoulliSeries`. -/
theorem dirichletBernoulliSeries_def {N : ℕ} (hNp : ¬ p ∣ N)
    (χ : DirichletCharacter ℤ_[p] N) :
    dirichletBernoulliSeries hNp χ =
      ((dirichletNumerPoly χ : Polynomial ℤ_[p]) : ℤ_[p]⟦X⟧) *
        ↑(isUnit_cyclotomicDenomPoly (p := p) hNp).unit⁻¹ :=
  (rfl)

/-- Clearing `Q_N(X)` from `dirichletBernoulliSeries hNp χ` recovers `P_χ(X)`. -/
theorem cyclotomicDenomPoly_mul_dirichletBernoulliSeries {N : ℕ} (hNp : ¬ p ∣ N)
    (χ : DirichletCharacter ℤ_[p] N) :
    ((cyclotomicDenomPoly p N : Polynomial ℤ_[p]) : ℤ_[p]⟦X⟧) *
        dirichletBernoulliSeries hNp χ =
      ((dirichletNumerPoly χ : Polynomial ℤ_[p]) : ℤ_[p]⟦X⟧) := by
  rw [dirichletBernoulliSeries_def, mul_left_comm, IsUnit.mul_val_inv, mul_one]

/-- Fundamental power-series identity `((1 + X)^N - 1) F_χ(X) = ∑_{a<N} χ(a) (1 + X)^a`. -/
theorem one_add_X_pow_sub_one_mul_dirichletBernoulliSeries {N : ℕ} (hNp : ¬ p ∣ N)
    {χ : DirichletCharacter ℤ_[p] N} (hχ : χ ≠ 1) :
    ((1 + X : ℤ_[p]⟦X⟧) ^ N - 1) * dirichletBernoulliSeries hNp χ =
      ∑ a ∈ Finset.range N, C (χ a) * (1 + X : ℤ_[p]⟦X⟧) ^ a := by
  have hQ : ((1 + X : ℤ_[p]⟦X⟧) ^ N - 1) =
      X * ((cyclotomicDenomPoly p N : Polynomial ℤ_[p]) : ℤ_[p]⟦X⟧) := by
    have h := congrArg (fun q : Polynomial ℤ_[p] ↦ (q : ℤ_[p]⟦X⟧))
      (X_mul_cyclotomicDenomPoly (p := p) N)
    simpa [Polynomial.coe_mul, Polynomial.coe_X, Polynomial.coe_add, Polynomial.coe_one,
      Polynomial.coe_pow] using h.symm
  have hP : (∑ a ∈ Finset.range N, C (χ a) * (1 + X : ℤ_[p]⟦X⟧) ^ a) =
      X * ((dirichletNumerPoly χ : Polynomial ℤ_[p]) : ℤ_[p]⟦X⟧) := by
    have h := congrArg (fun q : Polynomial ℤ_[p] ↦ (q : ℤ_[p]⟦X⟧))
      (X_mul_dirichletNumerPoly hχ)
    rw [Polynomial.coe_mul, Polynomial.coe_X] at h
    have hsum (s : Finset ℕ) :
        ((∑ a ∈ s, Polynomial.C (χ a) * (1 + Polynomial.X) ^ a :
            Polynomial ℤ_[p]) : ℤ_[p]⟦X⟧) =
          ∑ a ∈ s, C (χ a) * (1 + X : ℤ_[p]⟦X⟧) ^ a := by
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, Polynomial.coe_add, ih,
          Polynomial.coe_mul, Polynomial.coe_C, Polynomial.coe_pow, Polynomial.coe_add,
          Polynomial.coe_one, Polynomial.coe_X]
    rw [hsum (Finset.range N)] at h
    exact h.symm
  rw [hQ, hP, mul_assoc, cyclotomicDenomPoly_mul_dirichletBernoulliSeries]

/-- `p`-adic generalized Bernoulli measure `μ_χ ∈ D(ℤ_[p], ℤ_[p])` attached to
`χ : DirichletCharacter ℤ_[p] N` (`¬ p ∣ N`). -/
def dirichletBernoulliMeasure {N : ℕ} (hNp : ¬ p ∣ N)
    (χ : DirichletCharacter ℤ_[p] N) : D(ℤ_[p], ℤ_[p]) :=
  AbstractMeasure.amiceTransformEquiv.symm (dirichletBernoulliSeries hNp χ)

/-- Definitional unfolding of `SiegelEisenstein.dirichletBernoulliMeasure`. -/
theorem dirichletBernoulliMeasure_def {N : ℕ} (hNp : ¬ p ∣ N)
    (χ : DirichletCharacter ℤ_[p] N) :
    dirichletBernoulliMeasure hNp χ =
      AbstractMeasure.amiceTransformEquiv.symm (dirichletBernoulliSeries hNp χ) :=
  (rfl)

/-- The Amice transform of `dirichletBernoulliMeasure hNp χ` equals `dirichletBernoulliSeries`. -/
@[simp, grind =]
theorem amiceTransform_dirichletBernoulliMeasure {N : ℕ} (hNp : ¬ p ∣ N)
    (χ : DirichletCharacter ℤ_[p] N) :
    (dirichletBernoulliMeasure hNp χ).amiceTransform = dirichletBernoulliSeries hNp χ := by
  rw [dirichletBernoulliMeasure_def, ← AbstractMeasure.amiceTransformEquiv_apply,
    LinearEquiv.apply_symm_apply]

/-- Ordinary `k`-th moment of `dirichletBernoulliMeasure hNp χ` for `χ ≠ 1`:
`(μ_χ(x^k) : ℚ_[p]) = χ_ℚ_p.generalizedBernoulli (k + 1) / (k + 1)`. -/
theorem dirichletBernoulliMeasure_ordinaryMoment {N : ℕ} [NeZero N] (hNp : ¬ p ∣ N)
    {χ : DirichletCharacter ℤ_[p] N} (hχ : χ ≠ 1) (k : ℕ) :
    (dirichletBernoulliMeasure hNp χ (ContinuousMap.id ℤ_[p] ^ k) : ℚ_[p]) =
      DirichletCharacter.generalizedBernoulli
        (χ.ringHomComp (PadicInt.Coe.ringHom : ℤ_[p] →+* ℚ_[p]) : DirichletCharacter ℚ_[p] N)
        (k + 1) / ((k : ℚ_[p]) + 1) := by
  rw [AbstractMeasure.ordinaryMoment_eq_factorial_coeff,
    amiceTransform_dirichletBernoulliMeasure]
  have hs : HasSubst (exp ℚ_[p] - 1) := HasSubst.exp_sub_one
  have h1 := congrArg (fun S ↦ substAlgHom hs (PowerSeries.map (algebraMap ℤ_[p] ℚ_[p]) S))
    (one_add_X_pow_sub_one_mul_dirichletBernoulliSeries hNp hχ)
  have hC_sub (r : ℤ_[p]) :
      substAlgHom hs (PowerSeries.map (algebraMap ℤ_[p] ℚ_[p]) (C r)) =
        C ((r : ℤ_[p]) : ℚ_[p]) := by
    rw [map_C, PadicInt.algebraMap_apply, ← algebraMap_eq, AlgHom.commutes, algebraMap_eq]
  have h1_sub (m : ℕ) :
      ((1 + (exp ℚ_[p] - 1)) ^ m : ℚ_[p]⟦X⟧) = rescale (m : ℚ_[p]) (exp ℚ_[p]) := by
    have hb := subst_exp_sub_one_map_binomialSeries (p := p) (m : ℤ_[p])
    rw [binomialSeries_nat, map_pow, map_add, map_one, map_X, ← coe_substAlgHom hs,
      map_pow, map_add, map_one, coe_substAlgHom hs, subst_X hs] at hb
    simpa only [PadicInt.algebraMap_apply, PadicInt.coe_natCast] using hb
  simp only [map_mul, map_sub, map_pow, map_add, map_one, map_X, map_sum, hC_sub,
    coe_substAlgHom hs, subst_X hs] at h1
  rw [h1_sub N] at h1
  have h1_sum :
      (∑ x ∈ Finset.range N, C ((χ x : ℤ_[p]) : ℚ_[p]) * (1 + (exp ℚ_[p] - 1)) ^ x) =
        ∑ x ∈ Finset.range N, C ((χ x : ℤ_[p]) : ℚ_[p]) * rescale (x : ℚ_[p]) (exp ℚ_[p]) :=
    Finset.sum_congr rfl fun x _ ↦ by rw [h1_sub x]
  rw [h1_sum] at h1
  set S : ℚ_[p]⟦X⟧ :=
    (PowerSeries.map (algebraMap ℤ_[p] ℚ_[p]) (dirichletBernoulliSeries hNp χ)).subst
      (exp ℚ_[p] - 1)
  let NQ : ℚ_[p] := (N : ℚ_[p])
  have hNQ_ne : NQ ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  let bTerm (a : ℕ) : ℚ_[p]⟦X⟧ :=
    PowerSeries.mk fun m ↦
      Polynomial.aeval ((a : ℚ_[p]) / NQ)
        (((1 / (m.factorial : ℚ)) : ℚ) • Polynomial.bernoulli m)
  have hb_gf (a : ℕ) :
      bTerm a * (exp ℚ_[p] - 1) = X * rescale ((a : ℚ_[p]) / NQ) (exp ℚ_[p]) :=
    Polynomial.bernoulli_generating_function (A := ℚ_[p]) ((a : ℚ_[p]) / NQ)
  have hb_rescaled (a : ℕ) :
      rescale NQ (bTerm a) * (rescale NQ (exp ℚ_[p]) - 1) =
        C NQ * X * rescale (a : ℚ_[p]) (exp ℚ_[p]) := by
    have h := congrArg (rescale NQ) (hb_gf a)
    simp only [map_mul, map_sub, map_one, rescale_X, rescale_rescale] at h
    have hNmul : (a : ℚ_[p]) / NQ * NQ = (a : ℚ_[p]) := div_mul_cancel₀ _ hNQ_ne
    rwa [hNmul] at h
  let G : ℚ_[p]⟦X⟧ :=
    ∑ a ∈ Finset.range N, C ((χ a : ℤ_[p]) : ℚ_[p]) * rescale NQ (bTerm a)
  have hG_mul : G * (rescale NQ (exp ℚ_[p]) - 1) =
      (C NQ * X * S) * (rescale NQ (exp ℚ_[p]) - 1) := by
    calc
      G * (rescale NQ (exp ℚ_[p]) - 1)
          = ∑ a ∈ Finset.range N,
              C ((χ a : ℤ_[p]) : ℚ_[p]) *
                (rescale NQ (bTerm a) * (rescale NQ (exp ℚ_[p]) - 1)) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        ring
      _ = ∑ a ∈ Finset.range N,
            C ((χ a : ℤ_[p]) : ℚ_[p]) * (C NQ * X * rescale (a : ℚ_[p]) (exp ℚ_[p])) := by
        refine Finset.sum_congr rfl fun a _ ↦ by rw [hb_rescaled a]
      _ = C NQ * X * ∑ a ∈ Finset.range N,
            C ((χ a : ℤ_[p]) : ℚ_[p]) * rescale (a : ℚ_[p]) (exp ℚ_[p]) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ ↦ by ring
      _ = (C NQ * X * S) * (rescale NQ (exp ℚ_[p]) - 1) := by
        rw [← h1]; ring
  have hden_ne : rescale NQ (exp ℚ_[p]) - 1 ≠ 0 := by
    intro h0
    have hc1 := congrArg (coeff 1) h0
    simp only [map_sub, coeff_rescale, coeff_exp, coeff_one,
      ite_eq_right one_ne_zero, sub_zero, map_zero] at hc1
    exact hNQ_ne (by simpa [NQ] using hc1)
  have hGS : G = C NQ * X * S := mul_right_cancel₀ hden_ne hG_mul
  have hcoeff := congrArg (coeff (k + 1)) hGS
  have hrhs_coeff : coeff (k + 1) (C NQ * X * S) = NQ * coeff k S := by
    rw [mul_assoc, coeff_C_mul, coeff_succ_X_mul]
  let χQ : DirichletCharacter ℚ_[p] N :=
    χ.ringHomComp (PadicInt.Coe.ringHom : ℤ_[p] →+* ℚ_[p])
  have hbTerm_eval (m a : ℕ) :
      coeff m (bTerm a) =
        (1 / (m.factorial : ℚ_[p])) *
          (((Polynomial.bernoulli m).eval ((a : ℚ) / N) : ℚ) : ℚ_[p]) := by
    simp only [bTerm, coeff_mk, Polynomial.aeval_def, Algebra.smul_def, map_mul]
    have hsm : Polynomial.eval₂ (algebraMap ℚ ℚ_[p]) ((a : ℚ_[p]) / NQ)
        ((algebraMap ℚ (Polynomial ℚ)) (1 / (m.factorial : ℚ))) =
        1 / (m.factorial : ℚ_[p]) := by
      simp
    have hev : Polynomial.eval₂ (algebraMap ℚ ℚ_[p]) ((a : ℚ_[p]) / NQ) (Polynomial.bernoulli m) =
        (((Polynomial.bernoulli m).eval ((a : ℚ) / N) : ℚ) : ℚ_[p]) := by
      have harg : (a : ℚ_[p]) / NQ = algebraMap ℚ ℚ_[p] ((a : ℚ) / N) := by
        simp [NQ]
      rw [harg, ← eq_ratCast (algebraMap ℚ ℚ_[p])]
      change _ = algebraMap ℚ ℚ_[p] ((Polynomial.bernoulli m).eval₂ (RingHom.id ℚ) ((a : ℚ) / N))
      rw [Polynomial.hom_eval₂ (Polynomial.bernoulli m) (RingHom.id ℚ) (algebraMap ℚ ℚ_[p]),
        RingHom.comp_id]
    rw [hsm, hev]
  have hlhs_coeff :
      coeff (k + 1) G =
        NQ * (DirichletCharacter.generalizedBernoulli χQ (k + 1) /
          (((k + 1).factorial : ℕ) : ℚ_[p])) := by
    simp only [G, map_sum, coeff_C_mul, coeff_rescale, hbTerm_eval]
    have hχQ_ne : χQ ≠ 1 := by
      intro h1q
      apply hχ
      refine MulChar.ext fun u ↦ PadicInt.coe_inj.mp ?_
      have hcon := DFunLike.congr_fun h1q (u : ZMod N)
      have hu1 : (1 : DirichletCharacter ℚ_[p] N) (u : ZMod N) = 1 := MulChar.one_apply u.isUnit
      have hu2 : (1 : DirichletCharacter ℤ_[p] N) (u : ZMod N) = 1 := MulChar.one_apply u.isUnit
      rw [hu1] at hcon
      rw [hu2]
      simpa [χQ, PadicInt.algebraMap_apply] using hcon
    have hsum_zero_q : ∑ a ∈ Finset.range N, ((χ a : ℤ_[p]) : ℚ_[p]) = 0 := by
      have hz := DirichletCharacter.sum_range_eq_zero_of_ne_one χ hχ
      simpa [PadicInt.coe_sum] using congrArg (fun z : ℤ_[p] ↦ (z : ℚ_[p])) hz
    have hsum_convert (f : ℕ → ℚ_[p]) :
        ∑ a : ZMod N, χQ a * f a.val =
          ∑ a ∈ Finset.range N, ((χ a : ℤ_[p]) : ℚ_[p]) * f a := by
      have hNpos : 0 < N := NeZero.pos N
      obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hNpos.ne'
      subst hm
      rw [← Fin.sum_univ_eq_sum_range
        (fun a : ℕ ↦ ((χ (a : ZMod (m + 1)) : ℤ_[p]) : ℚ_[p]) * f a)]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      change χQ a * f a.val = ((χ (a.val : ZMod (m + 1)) : ℤ_[p]) : ℚ_[p]) * f a.val
      rw [ZMod.natCast_zmod_val]
      rfl
    have hgb : DirichletCharacter.generalizedBernoulli χQ (k + 1) =
        NQ ^ k * ∑ a ∈ Finset.range N,
          ((χ a : ℤ_[p]) : ℚ_[p]) *
            (((Polynomial.bernoulli (k + 1)).eval ((a : ℚ) / N) : ℚ) : ℚ_[p]) := by
      rcases k with _ | k'
      · rw [zero_add, pow_zero, one_mul,
          DirichletCharacter.generalizedBernoulli_one_of_ne_one hχQ_ne]
        have hstep :
            ∑ a ∈ Finset.range N,
                ((χ a : ℤ_[p]) : ℚ_[p]) *
                  (((Polynomial.bernoulli 1).eval ((a : ℚ) / N) : ℚ) : ℚ_[p]) =
              (∑ a ∈ Finset.range N, ((χ a : ℤ_[p]) : ℚ_[p]) * ((a : ℚ_[p]) / NQ)) -
                (1 / 2 : ℚ_[p]) * ∑ a ∈ Finset.range N, ((χ a : ℤ_[p]) : ℚ_[p]) := by
          simp only [Polynomial.bernoulli_one, Polynomial.eval_sub, Polynomial.eval_X,
            Polynomial.eval_C, Rat.cast_sub, Rat.cast_div, Rat.cast_natCast, Rat.cast_inv,
            Rat.cast_ofNat, mul_sub, Finset.sum_sub_distrib]
          congr 1
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ ↦ by ring
        rw [hstep, hsum_zero_q, mul_zero, sub_zero, ← hsum_convert (fun a ↦ (a : ℚ_[p]) / NQ)]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [eq_ratCast (algebraMap ℚ ℚ_[p]), Rat.cast_div, Rat.cast_natCast, Rat.cast_natCast]
      · rw [DirichletCharacter.generalizedBernoulli_eq_pow_mul_sum_bernoulli_eval _ (by omega)]
        rw [Nat.add_sub_cancel, ← hsum_convert (fun a ↦
          (((Polynomial.bernoulli (k' + 2)).eval ((a : ℚ) / N) : ℚ) : ℚ_[p]))]
        rfl
    rw [hgb]
    calc
      ∑ a ∈ Finset.range N,
          ((χ a : ℤ_[p]) : ℚ_[p]) *
            (NQ ^ (k + 1) * (1 / (((k + 1).factorial : ℕ) : ℚ_[p]) *
              (((Polynomial.bernoulli (k + 1)).eval ((a : ℚ) / N) : ℚ) : ℚ_[p])))
          = NQ * (NQ ^ k * ∑ a ∈ Finset.range N,
              ((χ a : ℤ_[p]) : ℚ_[p]) *
                (((Polynomial.bernoulli (k + 1)).eval ((a : ℚ) / N) : ℚ) : ℚ_[p])) /
            (((k + 1).factorial : ℕ) : ℚ_[p]) := by
        rw [Finset.mul_sum, Finset.mul_sum]
        simp_rw [div_eq_mul_inv]
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [pow_succ']
        ring
      _ = _ := by ring
  have hSc : coeff k S =
      DirichletCharacter.generalizedBernoulli χQ (k + 1) / (((k + 1).factorial : ℕ) : ℚ_[p]) :=
    mul_left_cancel₀ hNQ_ne (by rw [← hrhs_coeff, ← hcoeff, hlhs_coeff])
  change (k.factorial : ℚ_[p]) * coeff k S = _
  rw [hSc, Nat.factorial_succ]
  have hfact : (k.factorial : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  push_cast
  field_simp
  rfl

private lemma one_add_X_pow_mul_ne_zero {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    (((1 + X : ℂ_[p]⟦X⟧) ^ a) ^ b - 1) ≠ 0 := by
  rw [← pow_mul]
  exact one_add_X_pow_sub_one_ne_zero (Nat.mul_pos ha hb)

/-- Cartier's `ψ`-operator acts on `dirichletBernoulliSeries hNp χ` by multiplication by
`χ (p : ZMod N)` whenever `¬ p ∣ N` and `χ ≠ 1`. -/
@[simp, grind =]
theorem psiSeries_dirichletBernoulliSeries {N : ℕ} [NeZero N] (hNp : ¬ p ∣ N)
    {χ : DirichletCharacter ℤ_[p] N} (hχ : χ ≠ 1) :
    psiSeries p (dirichletBernoulliSeries hNp χ) =
      χ (p : ZMod N) • dirichletBernoulliSeries hNp χ := by
  let j : ℤ_[p] →+* ℂ_[p] := (algebraMap ℚ_[p] ℂ_[p]).comp PadicInt.Coe.ringHom
  have hp : p.Prime := Fact.out
  have hNpos : 0 < N := NeZero.pos N
  let Q := cyclotomicDenomPoly p N
  let P := dirichletNumerPoly χ
  have hQ0 : IsUnit (Q.coeff 0) := by
    rw [coeff_zero_cyclotomicDenomPoly hNpos]
    exact PadicInt.isUnit_natCast_iff.mpr hNp
  have hQF : (Q : ℤ_[p]⟦X⟧) * dirichletBernoulliSeries hNp χ = (P : ℤ_[p]⟦X⟧) :=
    cyclotomicDenomPoly_mul_dirichletBernoulliSeries hNp χ
  have : NeZero (p : ℂ_[p]) := ⟨Nat.cast_ne_zero.mpr hp.ne_zero⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot ℂ_[p] p
  have havg := hζ.mul_map_subst_psiSeries_eq_sum_div P Q hQ0 (dirichletBernoulliSeries hNp χ) hQF
  set κ : ℤ_[p] →+* ℂ_[p]⟦X⟧ := C.comp j
  set ι : ℂ_[p]⟦X⟧ →+* FractionRing (ℂ_[p]⟦X⟧) :=
    algebraMap (ℂ_[p]⟦X⟧) (FractionRing (ℂ_[p]⟦X⟧))
  let YpN : ℂ_[p]⟦X⟧ := ((1 + X : ℂ_[p]⟦X⟧) ^ p) ^ N - 1
  have hYpN : ι YpN ≠ 0 := by
    rw [← map_zero ι]
    exact (IsFractionRing.injective (ℂ_[p]⟦X⟧) (FractionRing (ℂ_[p]⟦X⟧))).ne
      (one_add_X_pow_mul_ne_zero hp.one_lt.le hNpos)
  let S_term : Fin p → ℂ_[p]⟦X⟧ := fun i ↦
    ∑ r ∈ Finset.range p, ∑ a ∈ Finset.range N,
      C (j (χ a)) * (C (ζ ^ (i : ℕ)) * (1 + X)) ^ (a + r * N)
  have hXQ : Polynomial.X * Q = (1 + Polynomial.X) ^ N - 1 := X_mul_cyclotomicDenomPoly N
  have hXP : Polynomial.X * P =
      ∑ a ∈ Finset.range N, Polynomial.C (χ a) * (1 + Polynomial.X) ^ a :=
    X_mul_dirichletNumerPoly hχ
  have hterm (i : Fin p) :
      ι (P.eval₂ κ (C (ζ ^ (i : ℕ)) * (1 + X) - 1)) /
          ι (Q.eval₂ κ (C (ζ ^ (i : ℕ)) * (1 + X) - 1)) =
        ι (S_term i) / ι YpN := by
    set T : ℂ_[p]⟦X⟧ := C (ζ ^ (i : ℕ)) * (1 + X) - 1
    set Y : ℂ_[p]⟦X⟧ := C (ζ ^ (i : ℕ)) * (1 + X)
    have h1T : 1 + T = Y := by simp [T, Y]
    have hTQ : T * Q.eval₂ κ T = Y ^ N - 1 := by
      have h := congrArg (Polynomial.eval₂ κ T) hXQ
      simp only [Polynomial.eval₂_mul, Polynomial.eval₂_sub, Polynomial.eval₂_pow,
        Polynomial.eval₂_add, Polynomial.eval₂_one, Polynomial.eval₂_X] at h
      rwa [h1T] at h
    have hTP : T * P.eval₂ κ T = ∑ a ∈ Finset.range N, C (j (χ a)) * Y ^ a := by
      have h := congrArg (Polynomial.eval₂ κ T) hXP
      rw [Polynomial.eval₂_mul, Polynomial.eval₂_X, Polynomial.eval₂_finsetSum] at h
      have hrhs : (∑ a ∈ Finset.range N,
            (Polynomial.C (χ a) * (1 + Polynomial.X) ^ a).eval₂ κ T) =
          ∑ a ∈ Finset.range N, C (j (χ a)) * Y ^ a := by
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_pow,
          Polynomial.eval₂_add, Polynomial.eval₂_one, Polynomial.eval₂_X, h1T]
        rfl
      rwa [hrhs] at h
    have hYp : Y ^ (p * N) = ((1 + X : ℂ_[p]⟦X⟧) ^ p) ^ N := by
      rw [pow_mul, mul_pow, ← map_pow, ← pow_mul, mul_comm (i : ℕ) p, pow_mul,
        hζ.pow_eq_one, one_pow, map_one, one_mul]
    have hgeom : (∑ r ∈ Finset.range p, Y ^ (r * N)) * (Y ^ N - 1) = YpN := by
      have hpow : ∀ r : ℕ, Y ^ (r * N) = (Y ^ N) ^ r := fun r ↦ by
        rw [mul_comm r N, pow_mul]
      calc
        (∑ r ∈ Finset.range p, Y ^ (r * N)) * (Y ^ N - 1)
            = (∑ r ∈ Finset.range p, (Y ^ N) ^ r) * (Y ^ N - 1) := by simp_rw [hpow]
        _ = (Y ^ N) ^ p - 1 := geom_sum_mul _ _
        _ = Y ^ (p * N) - 1 := by rw [← pow_mul, mul_comm N p]
        _ = YpN := by rw [hYp]
    have hmul_den : ι T * ι (Q.eval₂ κ T) * ι (∑ r ∈ Finset.range p, Y ^ (r * N)) = ι YpN := by
      rw [← map_mul, ← map_mul, hTQ, mul_comm (Y ^ N - 1), hgeom]
    have hT_ne : ι T ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul (hmul_den.symm ▸ hYpN))
    have hQ_ne : ι (Q.eval₂ κ T) ≠ 0 :=
      right_ne_zero_of_mul (left_ne_zero_of_mul (hmul_den.symm ▸ hYpN))
    have hS_eq : (∑ r ∈ Finset.range p, Y ^ (r * N)) * (T * P.eval₂ κ T) = S_term i := by
      rw [hTP, Finset.sum_mul]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [add_comm a (r * N), pow_add]
      ring
    rw [div_eq_div_iff hQ_ne hYpN]
    apply mul_left_cancel₀ hT_ne
    calc
      ι T * (ι (P.eval₂ κ T) * ι YpN)
          = ι (T * P.eval₂ κ T) * ι YpN := by rw [← mul_assoc, ← map_mul]
      _ = ι (T * P.eval₂ κ T) *
            ι ((∑ r ∈ Finset.range p, Y ^ (r * N)) * (Y ^ N - 1)) := by rw [hgeom]
      _ = ι ((∑ r ∈ Finset.range p, Y ^ (r * N)) * (T * P.eval₂ κ T)) * ι (Y ^ N - 1) := by
        simp only [map_mul]
        ring
      _ = ι (S_term i) * ι (T * Q.eval₂ κ T) := by rw [hS_eq, hTQ]
      _ = ι T * (ι (S_term i) * ι (Q.eval₂ κ T)) := by rw [map_mul]; ring
  have hsum_div :
      (∑ i : Fin p, ι (P.eval₂ κ (C (ζ ^ (i : ℕ)) * (1 + X) - 1)) /
          ι (Q.eval₂ κ (C (ζ ^ (i : ℕ)) * (1 + X) - 1))) =
        ι (∑ i : Fin p, S_term i) / ι YpN := by
    simp_rw [hterm, ← Finset.sum_div, ← map_sum]
  have hS_sum :
      ∑ i : Fin p, S_term i =
        (p : ℂ_[p]⟦X⟧) * C (j (χ (p : ZMod N))) *
          ∑ d ∈ Finset.range N, C (j (χ d)) * ((1 + X : ℂ_[p]⟦X⟧) ^ p) ^ d := by
    simp only [S_term]
    rw [Finset.sum_comm]
    have hswap :
        (∑ r ∈ Finset.range p, ∑ i : Fin p, ∑ a ∈ Finset.range N,
            C (j (χ a)) * (C (ζ ^ (i : ℕ)) * (1 + X)) ^ (a + r * N)) =
          ∑ r ∈ Finset.range p, ∑ a ∈ Finset.range N,
            C (j (χ a)) * C (if p ∣ a + r * N then (p : ℂ_[p]) else 0) *
              (1 + X) ^ (a + r * N) := by
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      have hterm_i : ∀ i : Fin p,
          C (j (χ a)) * (C (ζ ^ (i : ℕ)) * (1 + X)) ^ (a + r * N) =
            C (j (χ a)) * C ((ζ ^ (a + r * N)) ^ (i : ℕ)) * (1 + X) ^ (a + r * N) := by
        intro i
        rw [mul_pow, ← map_pow, ← pow_mul, mul_comm (i : ℕ) (a + r * N), pow_mul]
        ring
      simp_rw [hterm_i, ← Finset.sum_mul, ← Finset.mul_sum, ← map_sum, hζ.sum_pow_pow_eq]
    rw [hswap]
    have hprod :
        (∑ r ∈ Finset.range p, ∑ a ∈ Finset.range N,
            C (j (χ a)) * C (if p ∣ a + r * N then (p : ℂ_[p]) else 0) *
              (1 + X) ^ (a + r * N)) =
          ∑ x ∈ (Finset.range p ×ˢ Finset.range N).filter (fun x ↦ p ∣ x.2 + x.1 * N),
            C (j (χ x.2)) * (p : ℂ_[p]⟦X⟧) * (1 + X) ^ (x.2 + x.1 * N) := by
      rw [← Finset.sum_product', Finset.sum_filter]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      split_ifs with hd
      · simp
      · simp
    rw [hprod]
    symm
    rw [Finset.mul_sum]
    refine Finset.sum_bij' (fun d _ ↦ ((p * d) / N, (p * d) % N))
      (fun x _ ↦ (x.2 + x.1 * N) / p) ?_ ?_ ?_ ?_ ?_
    · intro d hd
      have hd_lt : d < N := Finset.mem_range.mp hd
      have hpd_lt : p * d < p * N := Nat.mul_lt_mul_of_pos_left hd_lt hp.pos
      have hdiv_lt : p * d / N < p := by
        rw [Nat.div_lt_iff_lt_mul hNpos]
        exact hpd_lt
      have hmod_lt : p * d % N < N := Nat.mod_lt _ hNpos
      have hsum_eq : p * d % N + p * d / N * N = p * d := by
        rw [mul_comm (p * d / N) N, Nat.mod_add_div]
      refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨Finset.mem_range.mpr hdiv_lt, Finset.mem_range.mpr hmod_lt⟩, ?_⟩
      rw [hsum_eq]
      exact dvd_mul_right p d
    · intro x hx
      rcases Finset.mem_filter.mp hx with ⟨hmem, _⟩
      rcases Finset.mem_product.mp hmem with ⟨hr, ha⟩
      have hr_lt : x.1 < p := Finset.mem_range.mp hr
      have ha_lt : x.2 < N := Finset.mem_range.mp ha
      have hlt : x.2 + x.1 * N < p * N := by
        have h1 : x.1 + 1 ≤ p := hr_lt
        nlinarith
      exact Finset.mem_range.mpr ((Nat.div_lt_iff_lt_mul hp.pos).mpr (by linarith))
    · intro d _
      have hsum_eq : p * d % N + p * d / N * N = p * d := by
        rw [mul_comm (p * d / N) N, Nat.mod_add_div]
      rw [hsum_eq, Nat.mul_div_right _ hp.pos]
    · intro x hx
      rcases Finset.mem_filter.mp hx with ⟨hmem, hdvd⟩
      rcases Finset.mem_product.mp hmem with ⟨_, ha⟩
      have ha_lt : x.2 < N := Finset.mem_range.mp ha
      have hmul : p * ((x.2 + x.1 * N) / p) = x.2 + x.1 * N := Nat.mul_div_cancel' hdvd
      ext <;> dsimp only
      · rw [hmul, Nat.add_mul_div_right _ _ hNpos, Nat.div_eq_of_lt ha_lt, zero_add]
      · rw [hmul, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt ha_lt]
    · intro d _
      have hsum_eq : p * d % N + p * d / N * N = p * d := by
        rw [mul_comm (p * d / N) N, Nat.mod_add_div]
      have hchi : χ ((p * d % N : ℕ) : ZMod N) = χ (p : ZMod N) * χ (d : ZMod N) := by
        rw [ZMod.natCast_mod, Nat.cast_mul, map_mul]
      rw [hsum_eq, hchi, map_mul, map_mul, pow_mul]
      ring
  have hb : HasSubst ((1 + X : ℤ_[p]⟦X⟧) ^ p - 1) :=
    HasSubst.of_constantCoeff_zero' (by simp)
  have hF_lhs :
      PowerSeries.map j (substAlgHom hb ((1 + X : ℤ_[p]⟦X⟧) ^ N - 1)) = YpN := by
    simp only [map_sub, map_one, map_pow, map_add, coe_substAlgHom hb, subst_X hb, map_X]
    simp [YpN]
  have hF_rhs :
      PowerSeries.map j
          (substAlgHom hb (∑ a ∈ Finset.range N, C (χ a) * (1 + X : ℤ_[p]⟦X⟧) ^ a)) =
        ∑ d ∈ Finset.range N, C (j (χ d)) * ((1 + X : ℂ_[p]⟦X⟧) ^ p) ^ d := by
    rw [map_sum, map_sum]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    have hC1 : substAlgHom hb (C (χ d)) = C (χ d) := by
      rw [← algebraMap_eq, AlgHom.commutes, algebraMap_eq]
    rw [map_mul, hC1, map_mul, map_C, map_pow, map_add, map_one, coe_substAlgHom hb, subst_X hb]
    simp only [map_sub, map_pow, map_add, map_one, map_X]
    ring
  have hF_rel :
      YpN * PowerSeries.map j
          ((dirichletBernoulliSeries hNp χ).subst ((1 + X : ℤ_[p]⟦X⟧) ^ p - 1)) =
        ∑ d ∈ Finset.range N, C (j (χ d)) * ((1 + X : ℂ_[p]⟦X⟧) ^ p) ^ d := by
    have h0 := congrArg (fun S ↦ PowerSeries.map j (substAlgHom hb S))
      (one_add_X_pow_sub_one_mul_dirichletBernoulliSeries hNp hχ)
    rw [map_mul, map_mul, hF_lhs, hF_rhs, coe_substAlgHom hb] at h0
    exact h0
  have havg2 :
      (p : FractionRing (ℂ_[p]⟦X⟧)) *
          ι (PowerSeries.map j
            ((psiSeries p (dirichletBernoulliSeries hNp χ)).subst ((1 + X) ^ p - 1))) =
        (p : FractionRing (ℂ_[p]⟦X⟧)) *
          ι (PowerSeries.map j
            ((χ (p : ZMod N) • dirichletBernoulliSeries hNp χ).subst ((1 + X) ^ p - 1))) := by
    rw [havg, hsum_div, hS_sum]
    have hsm_mul : χ (p : ZMod N) • dirichletBernoulliSeries hNp χ =
        C (χ (p : ZMod N)) * dirichletBernoulliSeries hNp χ := by
      rw [Algebra.smul_def, algebraMap_eq]
    have hsubst_mul :
        PowerSeries.map j
            ((χ (p : ZMod N) • dirichletBernoulliSeries hNp χ).subst
              ((1 + X : ℤ_[p]⟦X⟧) ^ p - 1)) =
          C (j (χ (p : ZMod N))) *
            PowerSeries.map j
              ((dirichletBernoulliSeries hNp χ).subst ((1 + X : ℤ_[p]⟦X⟧) ^ p - 1)) := by
      have hC1 : substAlgHom hb (C (χ (p : ZMod N))) = C (χ (p : ZMod N)) := by
        rw [← algebraMap_eq, AlgHom.commutes, algebraMap_eq]
      rw [hsm_mul, ← coe_substAlgHom hb, map_mul, hC1, map_mul, map_C, coe_substAlgHom hb]
    rw [hsubst_mul, ← hF_rel]
    have hnum : (p : ℂ_[p]⟦X⟧) * C (j (χ (p : ZMod N))) *
        (YpN * PowerSeries.map j
          ((dirichletBernoulliSeries hNp χ).subst ((1 + X : ℤ_[p]⟦X⟧) ^ p - 1))) =
        YpN * ((p : ℂ_[p]⟦X⟧) * (C (j (χ (p : ZMod N))) * PowerSeries.map j
          ((dirichletBernoulliSeries hNp χ).subst ((1 + X : ℤ_[p]⟦X⟧) ^ p - 1)))) := by
      ring
    rw [hnum, map_mul, mul_div_cancel_left₀ _ hYpN, map_mul, map_natCast]
  have hp_ne : (p : FractionRing (ℂ_[p]⟦X⟧)) ≠ 0 := by
    intro hp0
    rw [← map_natCast ι, ← map_zero ι] at hp0
    have hp0' := IsFractionRing.injective (ℂ_[p]⟦X⟧) (FractionRing (ℂ_[p]⟦X⟧)) hp0
    have hp0'' : (p : ℂ_[p]) = 0 := by simpa using congrArg constantCoeff hp0'
    exact (Nat.cast_ne_zero.mpr hp.ne_zero) hp0''
  have h2 := IsFractionRing.injective (ℂ_[p]⟦X⟧) (FractionRing (ℂ_[p]⟦X⟧))
    (mul_left_cancel₀ hp_ne havg2)
  have hj_inj : Function.Injective j :=
    (algebraMap ℚ_[p] ℂ_[p]).injective.comp fun _ _ h ↦ PadicInt.coe_inj.mp h
  have h3 := congrArg (psiSeries p) (PowerSeries.map_injective j hj_inj h2)
  simpa only [psiSeries_phi] using h3

/-- Cartier's `ψ`-operator acts on `dirichletBernoulliMeasure hNp χ` by `χ(p)`. -/
@[simp, grind =]
theorem psiMeasure_dirichletBernoulliMeasure {N : ℕ} [NeZero N] (hNp : ¬ p ∣ N)
    {χ : DirichletCharacter ℤ_[p] N} (hχ : χ ≠ 1) :
    AbstractMeasure.psiMeasure (dirichletBernoulliMeasure hNp χ) =
      χ (p : ZMod N) • dirichletBernoulliMeasure hNp χ := by
  apply AbstractMeasure.injective_amiceTransform
  rw [← psiSeries_amiceTransform]
  simp_rw [← AbstractMeasure.amiceTransformEquiv_apply]
  rw [LinearEquiv.map_smul, AbstractMeasure.amiceTransformEquiv_apply,
    amiceTransform_dirichletBernoulliMeasure, psiSeries_dirichletBernoulliSeries hNp hχ]

/-- Unit-restricted Dirichlet generalized Bernoulli measure
`μ_χ^* = -restrictUnits (inverseWeight μ_χ)` in `D(ℤ_[p]ˣ, ℤ_[p])`. -/
def dirichletBernoulliUnitMeasure {N : ℕ} (hNp : ¬ p ∣ N)
    (χ : DirichletCharacter ℤ_[p] N) : D(ℤ_[p]ˣ, ℤ_[p]) :=
  -AbstractMeasure.restrictUnits (AbstractMeasure.inverseWeight (dirichletBernoulliMeasure hNp χ))

/-- Definitional unfolding of `SiegelEisenstein.dirichletBernoulliUnitMeasure`. -/
theorem dirichletBernoulliUnitMeasure_def {N : ℕ} (hNp : ¬ p ∣ N)
    (χ : DirichletCharacter ℤ_[p] N) :
    dirichletBernoulliUnitMeasure hNp χ =
      -AbstractMeasure.restrictUnits
        (AbstractMeasure.inverseWeight (dirichletBernoulliMeasure hNp χ)) :=
  (rfl)

/-- Evaluation of `dirichletBernoulliUnitMeasure hNp χ` on `PadicInt.unitsPowCharacter p k`
for `1 ≤ k` and `χ ≠ 1` gives the $p$-Euler-removed value
`(1 - χ(p) p^{k - 1}) (-B_{k, χ} / k)` in `ℚ_[p]`. -/
theorem dirichletBernoulliUnitMeasure_apply_unitsPowCharacter {N : ℕ} [NeZero N]
    (hNp : ¬ p ∣ N) {χ : DirichletCharacter ℤ_[p] N} (hχ : χ ≠ 1) {k : ℕ} (hk : 1 ≤ k) :
    (dirichletBernoulliUnitMeasure hNp χ (PadicInt.unitsPowCharacter p k) : ℚ_[p]) =
      (1 - ((χ (p : ZMod N) : ℤ_[p]) : ℚ_[p]) * (p : ℚ_[p]) ^ (k - 1)) *
        (-(DirichletCharacter.generalizedBernoulli
          (χ.ringHomComp (PadicInt.Coe.ringHom : ℤ_[p] →+* ℚ_[p]) :
            DirichletCharacter ℚ_[p] N) k) / (k : ℚ_[p])) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (by omega : k ≠ 0)
  rw [dirichletBernoulliUnitMeasure_def]
  change (-(AbstractMeasure.restrictUnits (AbstractMeasure.inverseWeight
      (dirichletBernoulliMeasure hNp χ)) (PadicInt.unitsPowCharacter p (m + 1))) : ℚ_[p]) = _
  rw [restrictUnits_inverseWeight_apply_unitsPowCharacter _ hk, Nat.add_sub_cancel,
    restrictUnits_apply_unitsPowCharacter]
  have hunit :
      AbstractMeasure.unitRestriction (dirichletBernoulliMeasure hNp χ) =
        dirichletBernoulliMeasure hNp χ -
          χ (p : ZMod N) • AbstractMeasure.phiMeasure (dirichletBernoulliMeasure hNp χ) := by
    rw [AbstractMeasure.unitRestriction_eq_id_sub_phiMeasure_comp_psiMeasure,
      LinearMap.sub_apply, LinearMap.id_apply, LinearMap.comp_apply,
      psiMeasure_dirichletBernoulliMeasure hNp hχ, LinearMap.map_smul]
  have hsub :
      (dirichletBernoulliMeasure hNp χ -
          χ (p : ZMod N) • AbstractMeasure.phiMeasure (dirichletBernoulliMeasure hNp χ))
          (ContinuousMap.id ℤ_[p] ^ m) =
        dirichletBernoulliMeasure hNp χ (ContinuousMap.id ℤ_[p] ^ m) -
          χ (p : ZMod N) * AbstractMeasure.phiMeasure (dirichletBernoulliMeasure hNp χ)
            (ContinuousMap.id ℤ_[p] ^ m) := by
    simp [← AbstractMeasure.coe_toCLMEquiv]
  rw [hunit, hsub, phiMeasure_ordinaryMoment]
  push_cast
  rw [dirichletBernoulliMeasure_ordinaryMoment hNp hχ m]
  ring

/-- `p`-adic Kummer congruence for `dirichletBernoulliUnitMeasure hNp χ`. -/
theorem dirichletBernoulliUnitMeasure_kummer {N : ℕ} (hNp : ¬ p ∣ N)
    (χ : DirichletCharacter ℤ_[p] N) {m k k' : ℕ} (hmod : k ≡ k' [MOD (p ^ m).totient]) :
    (p : ℤ_[p]) ^ m ∣
      dirichletBernoulliUnitMeasure hNp χ (PadicInt.unitsPowCharacter p k) -
        dirichletBernoulliUnitMeasure hNp χ (PadicInt.unitsPowCharacter p k') :=
  padicMeasure_kummer_congruence (dirichletBernoulliUnitMeasure hNp χ) hmod

end DirichletBernoulli

section DirichletBernoulliWitness

/-- Concrete non-degenerate witness for `dirichletBernoulliUnitMeasure` with `χ_{-4}` at
`p = 5`, `k = 3`, and mod-`5^2` congruence between `k = 3` and `k' = 23`. -/
theorem dirichletBernoulliUnitMeasure_chi4_five_witness {p : ℕ} [Fact p.Prime] (hp : p = 5) :
    have hNp : ¬ p ∣ 4 := by subst hp; decide
    let χ4 : DirichletCharacter ℤ_[p] 4 := ZMod.χ₄.ringHomComp (Int.castRingHom ℤ_[p])
    (dirichletBernoulliUnitMeasure hNp χ4 (PadicInt.unitsPowCharacter p 3) : ℚ_[p]) = 12 ∧
      (p : ℤ_[p]) ^ 2 ∣
        dirichletBernoulliUnitMeasure hNp χ4 (PadicInt.unitsPowCharacter p 3) -
          dirichletBernoulliUnitMeasure hNp χ4 (PadicInt.unitsPowCharacter p 23) := by
  subst hp
  intro hNp χ4
  have hχ_ne : χ4 ≠ 1 := by
    intro h1
    have h3 := DFunLike.congr_fun h1 (3 : ZMod 4)
    have hval1 : χ4 (3 : ZMod 4) = -1 := by
      have : ZMod.χ₄ (3 : ZMod 4) = -1 := by decide
      simp [χ4, this]
    have hval2 : (1 : DirichletCharacter ℤ_[5] 4) (3 : ZMod 4) = 1 := MulChar.one_apply (by decide)
    rw [hval1, hval2] at h3
    have h0 : (2 : ℤ_[5]) = 0 := by linear_combination -h3
    have h2 : ¬ IsUnit (2 : ℤ_[5]) := by
      intro hu
      exact h0 ▸ hu.ne_zero <| rfl
    have h2' : IsUnit (2 : ℤ_[5]) := PadicInt.isUnit_natCast_iff.mpr (by decide)
    exact h2 h2'
  refine ⟨?_, ?_⟩
  · rw [dirichletBernoulliUnitMeasure_apply_unitsPowCharacter hNp hχ_ne (by omega)]
    let χQ : DirichletCharacter ℚ_[5] 4 :=
      χ4.ringHomComp (PadicInt.Coe.ringHom : ℤ_[5] →+* ℚ_[5])
    have hB3 : DirichletCharacter.generalizedBernoulli χQ 3 = (3 / 2 : ℚ_[5]) := by
      rw [DirichletCharacter.generalizedBernoulli_eq_pow_mul_sum_bernoulli_eval _ (by omega)]
      have hsum :
          ∑ a : ZMod 4, χQ a * algebraMap ℚ ℚ_[5]
              ((Polynomial.bernoulli 3).eval ((a.val : ℚ) / ((4 : ℕ) : ℚ))) =
            (3 / 32 : ℚ_[5]) := by
        rw [show (Finset.univ : Finset (ZMod 4)) = {0, 1, 2, 3} by decide]
        rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
          Finset.sum_insert (by decide), Finset.sum_singleton]
        have hχ0 : χQ 0 = 0 := by simp [χQ, χ4]
        have hχ1 : χQ 1 = 1 := by simp [χQ, χ4]
        have hχ2 : χQ 2 = 0 := by simp [χQ, χ4]
        have hχ3 : χQ 3 = -1 := by
          have : ZMod.χ₄ (3 : ZMod 4) = -1 := by decide
          simp [χQ, χ4, this]
        have hc1 : ((1 : ZMod 4).val : ℚ) = 1 := by decide
        have hc3 : ((3 : ZMod 4).val : ℚ) = 3 := by decide
        have hb3 : _root_.bernoulli 3 = 0 := bernoulli_eq_zero_of_odd (by decide) (by omega)
        simp only [hχ0, hχ1, hχ2, hχ3, hc1, hc3, zero_mul, zero_add]
        simp only [Polynomial.bernoulli_def, Finset.sum_range_succ, Finset.range_zero,
          Finset.sum_empty, zero_add, Nat.sub_zero, Nat.sub_self, Polynomial.eval_add,
          Polynomial.eval_monomial, bernoulli_zero, hb3]
        norm_num
      rw [hsum]
      norm_num
    have hχ5 : ((χ4 (5 : ZMod 4) : ℤ_[5]) : ℚ_[5]) = 1 := by
      have : (5 : ZMod 4) = 1 := by decide
      rw [this, map_one, PadicInt.coe_one]
    change (1 - ((χ4 (5 : ZMod 4) : ℤ_[5]) : ℚ_[5]) * (5 : ℚ_[5]) ^ (3 - 1)) *
        (-DirichletCharacter.generalizedBernoulli χQ 3 / (3 : ℚ_[5])) = 12
    rw [hχ5, hB3]
    norm_num
  · exact dirichletBernoulliUnitMeasure_kummer hNp χ4 (by decide)

end DirichletBernoulliWitness

end SiegelEisenstein
