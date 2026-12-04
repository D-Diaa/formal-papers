/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.PadicInterpolation.HasseOverconvergence
public import PaperLib.NumberTheory.PadicInterpolation.OperatorAction
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.NumberTheory.Padics.PadicVal.Basic

/-!
# Overconvergence of `p`-Adic Operator Actions Along Banach Chains

This module develops stagewise `ε`-analytic operator extensions and propagates `ε`-analytic actions
from a limit ultrametric Banach space back to finite stages along a chain of ultrametric Banach
modules satisfying a norm-interpolation or continuous logarithmic-convexity inequality.

## Main declarations

* `ContinuousLinearMap.stageEpsAnalyticAction`: unique continuous `R`-linear stage action
  `PadicInt.EpsAnalytic p ε R →L[R] (V →L[R] W)` extending polynomial evaluation when
  `p ^ (-k * ε) * ‖ι ∘ mahlerPoly p T k‖` is uniformly bounded.
* `ContinuousLinearMap.exists_tendsto_mahlerPoly_of_banachChain`,
  `ContinuousLinearMap.existsUnique_stageEpsAnalyticAction_of_banachChain`: overconvergence of
  Mahler decay and unique stagewise `γ`-analytic extensions (`γ > ε`) along Banach chains with
  norm interpolation, without requiring injectivity of the transition maps.
* `ContinuousLinearMap.exists_directLimit_epsAnalyticAction_of_banachChain`,
  `ContinuousLinearMap.exists_directLimit_locallyAnalyticAction_of_banachChain`: assembly of
  overconvergent stage actions on `Module.DirectLimit`.
* `ContinuousLinearMap.norm_interpolation_of_hasse_tendsto`: bridge connecting
  `Padic.exists_seminorm_le_of_seminorm_infty_le_of_tendsto` to Banach-chain overconvergence.
* `ContinuousLinearMap.norm_comp_mahlerPoly_le_of_log_convex`,
  `ContinuousLinearMap.existsUnique_stageEpsAnalyticAction_of_log_convex`: continuous
  logarithmic-convexity variant for two-norm interpolation bounds.
* Nontrivial witnesses on `ℚ_[p]` (`banachChain_padic_witness`, `logConvex_padic_witness`).

## Source correspondence

* `\label{prop:banach-chain-overconv}`:
  `ContinuousLinearMap.exists_tendsto_mahlerPoly_of_banachChain`,
  `ContinuousLinearMap.existsUnique_stageEpsAnalyticAction_of_banachChain`,
  `ContinuousLinearMap.exists_directLimit_epsAnalyticAction_of_banachChain`,
  `ContinuousLinearMap.exists_directLimit_locallyAnalyticAction_of_banachChain`
* `\label{rem:banach-chain-log-convex}`:
  `ContinuousLinearMap.norm_comp_mahlerPoly_le_of_log_convex`,
  `ContinuousLinearMap.existsUnique_stageEpsAnalyticAction_of_log_convex`
-/

@[expose] public section

open Filter Topology Finset
open scoped TauCeti.RingOpNorm
open PaperLib.ContinuousLinearMap

namespace ContinuousLinearMap

/-! ### Section 1: Stagewise `ε`-analytic operator actions -/

section StageAction

private lemma monic_descPochhammer {A : Type*} [CommRing A] (n : ℕ) :
    (descPochhammer A n).Monic := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [descPochhammer_succ_right, show Polynomial.X - (n : Polynomial A) =
      Polynomial.X - Polynomial.C (n : A) by simp]
    exact ih.mul (Polynomial.monic_X_sub_C (n : A))

private lemma natDegree_descPochhammer {A : Type*} [CommRing A] [Nontrivial A] (n : ℕ) :
    (descPochhammer A n).natDegree = n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [descPochhammer_succ_right, show Polynomial.X - (n : Polynomial A) =
      Polynomial.X - Polynomial.C (n : A) by simp,
      (monic_descPochhammer n).natDegree_mul (Polynomial.monic_X_sub_C (n : A)), ih,
      Polynomial.natDegree_X_sub_C]

variable {p : ℕ} [hp : Fact p.Prime]
variable {R : Type*} [NormedCommRing R] [Algebra ℤ_[p] R] [IsBoundedSMul ℤ_[p] R]
  [NormedAlgebra ℚ_[p] R] [TauCeti.NormedRing.IsTate R]
  [IsUltrametricDist R] [CompleteSpace R]
variable {V W : Type*}
  [NormedAddCommGroup V] [Module R V] [IsBoundedSMul R V]
  [NormedAddCommGroup W] [Module R W] [IsBoundedSMul R W]

/-- Uniqueness of continuous stage actions extending polynomial evaluation. -/
theorem stageEpsAnalyticAction_unique
    {ε : ℝ} {ι : V →L[R] W} {T : V →L[R] V}
    {Φ Ψ : PadicInt.EpsAnalytic p ε R →L[R] (V →L[R] W)}
    (hΦ : ∀ P : Polynomial R,
      Φ (PadicInt.EpsAnalytic.ofPolynomial p ε R P) = ι.comp (Polynomial.aeval T P))
    (hΨ : ∀ P : Polynomial R,
      Ψ (PadicInt.EpsAnalytic.ofPolynomial p ε R P) = ι.comp (Polynomial.aeval T P)) :
    Φ = Ψ :=
  ContinuousLinearMap.ext <| congrFun <|
    PadicInt.EpsAnalytic.denseRange_ofPolynomial.equalizer Φ.continuous Ψ.continuous <|
      funext fun P ↦ (hΦ P).trans (hΨ P).symm

variable [IsUltrametricDist W] [CompleteSpace W]

variable (p) in
/-- The unique continuous `R`-linear stage action
`PadicInt.EpsAnalytic p ε R →L[R] (V →L[R] W)` extending polynomial evaluation
`P ↦ ι ∘ P(T)` when `p ^ (-k * ε) * ‖ι ∘ mahlerPoly p T k‖ ≤ B` for all `k`. -/
noncomputable def stageEpsAnalyticAction {ε B : ℝ} (ι : V →L[R] W) (T : V →L[R] V)
    (hB : ∀ k : ℕ, (p : ℝ) ^ (-(k : ℝ) * ε) * ‖ι.comp (mahlerPoly p T k)‖ ≤ B) :
    PadicInt.EpsAnalytic p ε R →L[R] (V →L[R] W) := by
  have hp0 : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.out.pos
  have hB0 : 0 ≤ B := by
    have h0 := hB 0
    simp only [Nat.cast_zero, neg_zero, zero_mul, Real.rpow_zero, one_mul] at h0
    exact (norm_nonneg _).trans h0
  have hterm (g : PadicInt.EpsAnalytic p ε R) (k : ℕ) :
      ‖g.mahlerCoeff k • ι.comp (mahlerPoly p T k)‖ ≤
        ((p : ℝ) ^ ((k : ℝ) * ε) * ‖g.mahlerCoeff k‖) * B := by
    have hcancel : (p : ℝ) ^ ((k : ℝ) * ε) * (p : ℝ) ^ (-(k : ℝ) * ε) = 1 := by
      rw [← Real.rpow_add hp0, show (k : ℝ) * ε + -(k : ℝ) * ε = 0 by ring, Real.rpow_zero]
    calc ‖g.mahlerCoeff k • ι.comp (mahlerPoly p T k)‖
        ≤ ‖g.mahlerCoeff k‖ * ‖ι.comp (mahlerPoly p T k)‖ := ringOpNorm_smul_le _ _
      _ = ((p : ℝ) ^ ((k : ℝ) * ε) * ‖g.mahlerCoeff k‖) *
          ((p : ℝ) ^ (-(k : ℝ) * ε) * ‖ι.comp (mahlerPoly p T k)‖) := by
          calc _ = ((p : ℝ) ^ ((k : ℝ) * ε) * (p : ℝ) ^ (-(k : ℝ) * ε)) *
                  (‖g.mahlerCoeff k‖ * ‖ι.comp (mahlerPoly p T k)‖) := by rw [hcancel, one_mul]
            _ = _ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hB k) (by positivity)
  have hsumm (g : PadicInt.EpsAnalytic p ε R) :
      Summable fun k : ℕ ↦ g.mahlerCoeff k • ι.comp (mahlerPoly p T k) := by
    apply NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero
    rw [Nat.cofinite_eq_atTop]
    refine squeeze_zero_norm (hterm g) ?_
    simpa [PadicInt.EpsAnalytic.mahlerCoeff_def] using g.isEpsAnalytic.mul_const B
  exact LinearMap.mkContinuous
    { toFun g := ∑' k : ℕ, g.mahlerCoeff k • ι.comp (mahlerPoly p T k)
      map_add' g₁ g₂ := by
        simp only [PadicInt.EpsAnalytic.mahlerCoeff_add, add_smul]
        exact (hsumm g₁).tsum_add (hsumm g₂)
      map_smul' r g := by
        simp only [PadicInt.EpsAnalytic.mahlerCoeff_smul, smul_eq_mul, mul_smul, RingHom.id_apply]
        exact (hsumm g).tsum_const_smul r }
    B fun g ↦ IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg
      (mul_nonneg hB0 (norm_nonneg g)) fun k ↦ (hterm g k).trans <| by
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_left
          (PadicInt.EpsAnalytic.weight_mul_norm_mahlerCoeff_le g k) hB0

theorem stageEpsAnalyticAction_def {ε B : ℝ} (ι : V →L[R] W) (T : V →L[R] V)
    (hB : ∀ k : ℕ, (p : ℝ) ^ (-(k : ℝ) * ε) * ‖ι.comp (mahlerPoly p T k)‖ ≤ B)
    (g : PadicInt.EpsAnalytic p ε R) :
    stageEpsAnalyticAction p ι T hB g = ∑' k : ℕ, g.mahlerCoeff k • ι.comp (mahlerPoly p T k) :=
  rfl

@[simp]
theorem stageEpsAnalyticAction_mahlerBasis {ε B : ℝ} (ι : V →L[R] W) (T : V →L[R] V)
    (hB : ∀ k : ℕ, (p : ℝ) ^ (-(k : ℝ) * ε) * ‖ι.comp (mahlerPoly p T k)‖ ≤ B) (k : ℕ) :
    stageEpsAnalyticAction p ι T hB (PadicInt.EpsAnalytic.mahlerBasis p ε R k) =
      ι.comp (mahlerPoly p T k) := by
  rw [stageEpsAnalyticAction_def, tsum_eq_single k fun n hn ↦ by simp [hn]]
  simp

@[simp]
theorem stageEpsAnalyticAction_idFun {ε B : ℝ} (ι : V →L[R] W) (T : V →L[R] V)
    (hB : ∀ k : ℕ, (p : ℝ) ^ (-(k : ℝ) * ε) * ‖ι.comp (mahlerPoly p T k)‖ ≤ B) :
    stageEpsAnalyticAction p ι T hB (PadicInt.EpsAnalytic.idFun p ε R) = ι.comp T := by
  simp [PadicInt.EpsAnalytic.idFun_def, mahlerPoly_one]

theorem norm_stageEpsAnalyticAction_le {ε B : ℝ} (ι : V →L[R] W) (T : V →L[R] V)
    (hB : ∀ k : ℕ, (p : ℝ) ^ (-(k : ℝ) * ε) * ‖ι.comp (mahlerPoly p T k)‖ ≤ B)
    (g : PadicInt.EpsAnalytic p ε R) :
    ‖stageEpsAnalyticAction p ι T hB g‖ ≤ B * ‖g‖ := by
  have hp0 : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.out.pos
  have hB0 : 0 ≤ B := by
    have h0 := hB 0
    simp only [Nat.cast_zero, neg_zero, zero_mul, Real.rpow_zero, one_mul] at h0
    exact (norm_nonneg _).trans h0
  rw [stageEpsAnalyticAction_def]
  refine IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg (mul_nonneg hB0 (norm_nonneg g))
    fun k ↦ ?_
  have hcancel : (p : ℝ) ^ ((k : ℝ) * ε) * (p : ℝ) ^ (-(k : ℝ) * ε) = 1 := by
    rw [← Real.rpow_add hp0, show (k : ℝ) * ε + -(k : ℝ) * ε = 0 by ring, Real.rpow_zero]
  calc ‖g.mahlerCoeff k • ι.comp (mahlerPoly p T k)‖
      ≤ ‖g.mahlerCoeff k‖ * ‖ι.comp (mahlerPoly p T k)‖ := ringOpNorm_smul_le _ _
    _ = ((p : ℝ) ^ (-(k : ℝ) * ε) * ‖ι.comp (mahlerPoly p T k)‖) *
        ((p : ℝ) ^ ((k : ℝ) * ε) * ‖g.mahlerCoeff k‖) := by
        calc _ = ((p : ℝ) ^ ((k : ℝ) * ε) * (p : ℝ) ^ (-(k : ℝ) * ε)) *
                (‖g.mahlerCoeff k‖ * ‖ι.comp (mahlerPoly p T k)‖) := by rw [hcancel, one_mul]
          _ = _ := by ring
    _ ≤ B * ‖g‖ :=
        mul_le_mul (hB k) (PadicInt.EpsAnalytic.weight_mul_norm_mahlerCoeff_le g k)
          (by positivity) hB0

@[simp]
theorem stageEpsAnalyticAction_ofPolynomial {ε B : ℝ} (ι : V →L[R] W) (T : V →L[R] V)
    (hB : ∀ k : ℕ, (p : ℝ) ^ (-(k : ℝ) * ε) * ‖ι.comp (mahlerPoly p T k)‖ ≤ B)
    (P : Polynomial R) :
    stageEpsAnalyticAction p ι T hB (PadicInt.EpsAnalytic.ofPolynomial p ε R P) =
      ι.comp (Polynomial.aeval T P) := by
  have hdesc (k : ℕ) :
      stageEpsAnalyticAction p ι T hB
        (PadicInt.EpsAnalytic.ofPolynomial p ε R (descPochhammer R k)) =
      ι.comp (Polynomial.aeval T (descPochhammer R k)) := by
    rw [← PadicInt.EpsAnalytic.factorial_smul_mahlerBasis, map_nsmul,
      stageEpsAnalyticAction_mahlerBasis, ← factorial_smul_mahlerPoly (p := p)]
    ext v; simp
  have hbasis_span : ∀ n : ℕ, ∀ Q : Polynomial R, Q.natDegree ≤ n →
      stageEpsAnalyticAction p ι T hB (PadicInt.EpsAnalytic.ofPolynomial p ε R Q) =
        ι.comp (Polynomial.aeval T Q) := by
    intro n
    induction n with
    | zero =>
      intro Q hQ
      rw [Polynomial.eq_C_of_natDegree_eq_zero (Nat.le_zero.mp hQ),
        PadicInt.EpsAnalytic.ofPolynomial_C, Algebra.algebraMap_eq_smul_one, map_smul,
        ← PadicInt.EpsAnalytic.mahlerBasis_zero, stageEpsAnalyticAction_mahlerBasis,
        mahlerPoly_zero, Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one, one_def, comp_smul]
    | succ n ih =>
      intro Q hQ
      by_cases hdeg : Q.natDegree ≤ n
      · exact ih Q hdeg
      · have hdeq : Q.natDegree = n + 1 := by omega
        set a : R := Q.leadingCoeff
        set Q' : Polynomial R := Q - Polynomial.C a * descPochhammer R (n + 1)
        have hQ_eq : Q = Q' + Polynomial.C a * descPochhammer R (n + 1) := by ring
        have hQ'_deg : Q'.natDegree ≤ n := by
          have hRnt : Nontrivial R := ⟨⟨Q.leadingCoeff, 0,
            Polynomial.leadingCoeff_ne_zero.mpr (by intro h0; simp [h0] at hdeq)⟩⟩
          have hmon : (descPochhammer R (n + 1)).Monic := monic_descPochhammer (n + 1)
          have hnd : (descPochhammer R (n + 1)).natDegree = n + 1 :=
            @natDegree_descPochhammer R _ hRnt (n + 1)
          refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun m hm ↦ ?_
          rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul]
          by_cases hm1 : m = n + 1
          · subst hm1
            have hmc : (descPochhammer R (n + 1)).coeff (n + 1) = 1 := by
              simpa [hnd] using hmon.coeff_natDegree
            have hqc : Q.coeff (n + 1) = a := by simpa [hdeq, a] using Q.coeff_natDegree
            rw [hmc, mul_one, hqc, sub_self]
          · have hgt : n + 1 < m := by omega
            rw [Polynomial.coeff_eq_zero_of_natDegree_lt (hdeq.trans_lt hgt),
              Polynomial.coeff_eq_zero_of_natDegree_lt (hnd.trans_lt hgt), mul_zero, sub_zero]
        rw [hQ_eq, map_add, map_add, map_add, comp_add, ih Q' hQ'_deg,
          map_mul, PadicInt.EpsAnalytic.ofPolynomial_C, ← Algebra.smul_def, map_smul, hdesc,
          map_mul, Polynomial.aeval_C, ← Algebra.smul_def, comp_smul]
  exact hbasis_span P.natDegree P le_rfl

/-- Existence and uniqueness of the continuous `R`-linear stage action under a weighted Mahler
operator bound. -/
theorem existsUnique_stageEpsAnalyticAction_of_bound
    {ε B : ℝ} (ι : V →L[R] W) (T : V →L[R] V)
    (hB : ∀ k : ℕ, (p : ℝ) ^ (-(k : ℝ) * ε) * ‖ι.comp (mahlerPoly p T k)‖ ≤ B) :
    ∃! Φ : PadicInt.EpsAnalytic p ε R →L[R] (V →L[R] W),
      ∀ P : Polynomial R,
        Φ (PadicInt.EpsAnalytic.ofPolynomial p ε R P) = ι.comp (Polynomial.aeval T P) :=
  ⟨stageEpsAnalyticAction p ι T hB, stageEpsAnalyticAction_ofPolynomial ι T hB,
    fun _ hΨ ↦ stageEpsAnalyticAction_unique hΨ (stageEpsAnalyticAction_ofPolynomial ι T hB)⟩

end StageAction

/-! ### Section 2: Overconvergence along chains of ultrametric Banach spaces -/

section BanachChain

variable {p : ℕ} [hp : Fact p.Prime]

private lemma mul_multiplicity_factorial_le (m : ℕ) :
    (p - 1) * multiplicity p m.factorial ≤ m := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp
    · have hdiv_lt : m / p < m := Nat.div_lt_self hm hp.out.one_lt
      have hrec : multiplicity p m.factorial = m / p + multiplicity p (m / p).factorial := by
        rw [add_comm, ← multiplicity_factorial_mul (p := p) (m / p),
          multiplicity_mul_div_factorial (p := p) m]
      have hih := ih (m / p) hdiv_lt
      have hp1 : 1 ≤ p := hp.out.one_le
      have hmul : p * (m / p) ≤ m := Nat.mul_div_le m p
      have hsplit : (p - 1) * (m / p) + m / p = p * (m / p) := by zify [hp1]; ring
      calc (p - 1) * multiplicity p m.factorial
          = (p - 1) * (m / p) + (p - 1) * multiplicity p (m / p).factorial := by rw [hrec, mul_add]
        _ ≤ (p - 1) * (m / p) + m / p := Nat.add_le_add_left hih _
        _ = p * (m / p) := hsplit
        _ ≤ m := hmul

private lemma multiplicity_factorial_le_div (m : ℕ) :
    (multiplicity p m.factorial : ℝ) ≤ (m : ℝ) / ((p : ℝ) - 1) := by
  have hp1 : (0 : ℝ) < (p : ℝ) - 1 := sub_pos.mpr (by exact_mod_cast hp.out.one_lt)
  rw [le_div_iff₀' hp1]
  have h : ((p - 1 : ℕ) : ℝ) * (multiplicity p m.factorial : ℝ) ≤ (m : ℝ) := by
    exact_mod_cast mul_multiplicity_factorial_le (p := p) m
  rwa [Nat.cast_sub hp.out.one_le, Nat.cast_one] at h

private lemma norm_algebraMap_padic_smul {R E : Type*} [NormedCommRing R] [NormedAlgebra ℚ_[p] R]
    [TauCeti.NormedRing.IsTate R] [NormedAddCommGroup E] [Module R E] [IsBoundedSMul R E]
    (c : ℚ_[p]) (x : E) :
    ‖algebraMap ℚ_[p] R c • x‖ = ‖c‖ * ‖x‖ := by
  by_cases hc : c = 0
  · simp [hc]
  · refine le_antisymm ?_ ?_
    · simpa [norm_algebraMap'] using norm_smul_le (algebraMap ℚ_[p] R c) x
    · have hcpos : 0 < ‖c‖ := norm_pos_iff.mpr hc
      have h1 : ‖x‖ ≤ ‖c‖⁻¹ * ‖algebraMap ℚ_[p] R c • x‖ := by
        have hx : x = algebraMap ℚ_[p] R c⁻¹ • (algebraMap ℚ_[p] R c • x) := by
          rw [smul_smul, ← map_mul, inv_mul_cancel₀ hc, map_one, one_smul]
        conv_lhs => rw [hx]
        simpa [norm_algebraMap', norm_inv] using
          norm_smul_le (algebraMap ℚ_[p] R c⁻¹) (algebraMap ℚ_[p] R c • x)
      exact (le_inv_mul_iff₀ hcpos).mp h1

private lemma comp_aeval_of_comm {R E F : Type*} [NormedCommRing R]
    [NormedAddCommGroup E] [Module R E] [IsBoundedSMul R E]
    [NormedAddCommGroup F] [Module R F] [IsBoundedSMul R F]
    {f : E →L[R] F} {T : E →L[R] E} {U : F →L[R] F}
    (hcomm : f.comp T = U.comp f) (P : Polynomial R) :
    f.comp (Polynomial.aeval T P) = (Polynomial.aeval U P).comp f := by
  have hpow : ∀ n : ℕ, f.comp (T ^ n) = (U ^ n).comp f := fun n ↦ by
    induction n with
    | zero => simp [one_def]
    | succ n ih =>
      rw [pow_succ', pow_succ', mul_def, mul_def, ← comp_assoc, hcomm, comp_assoc, ih,
        ← comp_assoc]
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ => simp [map_add, comp_add, add_comp, hP, hQ]
  | monomial n r =>
    simp only [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc,
      one_mul, comp_smul, smul_comp]
    congr 1
    exact hpow n

private lemma comp_mahlerPoly_of_comm {R E F : Type*} [NormedCommRing R] [Algebra ℚ_[p] R]
    [NormedAddCommGroup E] [Module R E] [IsBoundedSMul R E]
    [NormedAddCommGroup F] [Module R F] [IsBoundedSMul R F]
    {f : E →L[R] F} {T : E →L[R] E} {U : F →L[R] F}
    (hcomm : f.comp T = U.comp f) (k : ℕ) :
    f.comp (mahlerPoly p T k) = (mahlerPoly p U k).comp f := by
  rw [mahlerPoly_def, mahlerPoly_def, comp_smul, smul_comp, comp_aeval_of_comm hcomm]

private lemma norm_aeval_descPochhammer_le {R E : Type*} [NormedCommRing R]
    [TauCeti.NormedRing.IsTate R] [NormedAddCommGroup E] [Module R E] [IsBoundedSMul R E]
    [IsUltrametricDist E] (T : E →L[R] E) {C : ℝ} (hC0 : 0 ≤ C) (hTC : ‖T‖ ≤ (p : ℝ) ^ C)
    (k : ℕ) :
    ‖Polynomial.aeval T (descPochhammer R k)‖ ≤ (p : ℝ) ^ ((k : ℝ) * C) := by
  have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.out.one_le
  have hp0 : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.out.pos
  have h1le : (1 : ℝ) ≤ (p : ℝ) ^ C := Real.one_le_rpow hp1 hC0
  induction k with
  | zero =>
    simp only [descPochhammer_zero, map_one, Nat.cast_zero, zero_mul, Real.rpow_zero]
    exact ringOpNorm_le_bound _ zero_le_one fun x ↦ by simp [one_def]
  | succ k ih =>
    rw [descPochhammer_succ_right, map_mul, map_sub, Polynomial.aeval_X, map_natCast]
    have hfac : ‖T - (k : E →L[R] E)‖ ≤ (p : ℝ) ^ C := by
      refine ringOpNorm_le_bound _ (by positivity) fun x ↦ ?_
      have hkx : (k : E →L[R] E) x = k • x := by
        induction k with
        | zero => simp
        | succ n _ => simp [Nat.cast_succ, add_smul]
      have hsub : ‖(T - (k : E →L[R] E)) x‖ ≤ max ‖T x‖ ‖(k : E →L[R] E) x‖ := by
        rw [sub_apply, sub_eq_add_neg]
        simpa [norm_neg] using IsUltrametricDist.norm_add_le_max (T x) (-((k : E →L[R] E) x))
      refine hsub.trans (max_le ((le_ringOpNorm T x).trans
        (mul_le_mul_of_nonneg_right hTC (norm_nonneg x))) ?_)
      rw [hkx]
      exact (IsUltrametricDist.norm_nsmul_le x k).trans
        (by simpa using mul_le_mul_of_nonneg_right h1le (norm_nonneg x))
    calc ‖Polynomial.aeval T (descPochhammer R k) * (T - (k : E →L[R] E))‖
        ≤ ‖Polynomial.aeval T (descPochhammer R k)‖ * ‖T - (k : E →L[R] E)‖ := norm_mul_le _ _
      _ ≤ (p : ℝ) ^ ((k : ℝ) * C) * (p : ℝ) ^ C :=
          mul_le_mul ih hfac (norm_nonneg _) (by positivity)
      _ = (p : ℝ) ^ (((k + 1 : ℕ) : ℝ) * C) := by
          rw [← Real.rpow_add hp0]; congr 1; push_cast; ring

private lemma ringOpNorm_le_p_mul_of_unit_ball {R E F : Type*} [NormedCommRing R]
    [NormedAlgebra ℚ_[p] R] [TauCeti.NormedRing.IsTate R]
    [NormedAddCommGroup E] [Module R E] [IsBoundedSMul R E]
    [NormedAddCommGroup F] [Module R F] [IsBoundedSMul R F]
    (L : E →L[R] F) {B : ℝ} (hB : 0 ≤ B) (hunit : ∀ x : E, ‖x‖ ≤ 1 → ‖L x‖ ≤ B) :
    ‖L‖ ≤ (p : ℝ) * B := by
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.out.one_lt
  have hp0 : (0 : ℝ) < (p : ℝ) := zero_lt_one.trans hp1
  have hlogp : 0 < Real.log (p : ℝ) := Real.log_pos hp1
  refine ringOpNorm_le_bound _ (by positivity) fun x ↦ ?_
  rcases eq_or_ne x 0 with rfl | hx0
  · simp only [map_zero, norm_zero]; positivity
  · have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx0
    set z : ℤ := ⌈Real.log ‖x‖ / Real.log (p : ℝ)⌉
    have hz_ge : Real.log ‖x‖ / Real.log (p : ℝ) ≤ (z : ℝ) := Int.le_ceil _
    have hz_lt : (z : ℝ) < Real.log ‖x‖ / Real.log (p : ℝ) + 1 := Int.ceil_lt_add_one _
    have hx_le_pz : ‖x‖ ≤ (p : ℝ) ^ (z : ℝ) := by
      rw [Real.rpow_def_of_pos hp0, ← Real.exp_log hnx]
      exact Real.exp_le_exp.mpr ((div_le_iff₀ hlogp).mp hz_ge |>.trans_eq (mul_comm _ _))
    have hpz_le : (p : ℝ) ^ (z : ℝ) ≤ (p : ℝ) * ‖x‖ := by
      rw [Real.rpow_def_of_pos hp0, ← Real.exp_log (mul_pos hp0 hnx), Real.log_mul hp0.ne' hnx.ne']
      refine Real.exp_le_exp.mpr ?_
      have hlt := (lt_div_iff₀ hlogp).mp
        (by linarith : (z : ℝ) - 1 < Real.log ‖x‖ / Real.log (p : ℝ))
      linarith
    set c : ℚ_[p] := (p : ℚ_[p]) ^ z
    have hc_norm : ‖c‖ = (p : ℝ) ^ (-(z : ℝ)) := by
      simp [c, ← Real.rpow_intCast, ← Real.rpow_neg hp0.le]
    have hx'_norm : ‖algebraMap ℚ_[p] R c • x‖ ≤ 1 := by
      rw [norm_algebraMap_padic_smul, hc_norm]
      calc (p : ℝ) ^ (-(z : ℝ)) * ‖x‖
          ≤ (p : ℝ) ^ (-(z : ℝ)) * (p : ℝ) ^ (z : ℝ) :=
            mul_le_mul_of_nonneg_left hx_le_pz (Real.rpow_pos_of_pos hp0 _).le
        _ = 1 := by rw [← Real.rpow_add hp0, neg_add_cancel, Real.rpow_zero]
    have hres := hunit (algebraMap ℚ_[p] R c • x) hx'_norm
    rw [map_smul, norm_algebraMap_padic_smul, hc_norm] at hres
    have hmul := mul_le_mul_of_nonneg_left hres (Real.rpow_pos_of_pos hp0 (z : ℝ)).le
    rw [← mul_assoc, ← Real.rpow_add hp0, add_neg_cancel, Real.rpow_zero, one_mul] at hmul
    calc ‖L x‖ ≤ (p : ℝ) ^ (z : ℝ) * B := hmul
      _ ≤ ((p : ℝ) * ‖x‖) * B := mul_le_mul_of_nonneg_right hpz_le hB
      _ = (p : ℝ) * B * ‖x‖ := by ring

variable {R : Type*} [NormedCommRing R] [Algebra ℤ_[p] R] [IsBoundedSMul ℤ_[p] R]
  [NormedAlgebra ℚ_[p] R] [IsScalarTower ℤ_[p] ℚ_[p] R] [TauCeti.NormedRing.IsTate R]
  [IsUltrametricDist R] [CompleteSpace R]
variable {V : ℕ → Type*}
  [∀ i, NormedAddCommGroup (V i)] [∀ i, Module R (V i)] [∀ i, IsBoundedSMul R (V i)]
  [∀ i, IsUltrametricDist (V i)] [∀ i, CompleteSpace (V i)]
variable {Vinf : Type*}
  [NormedAddCommGroup Vinf] [Module R Vinf] [IsBoundedSMul R Vinf]
  [IsUltrametricDist Vinf] [CompleteSpace Vinf]

omit [Algebra ℤ_[p] R] [IsBoundedSMul ℤ_[p] R] [IsScalarTower ℤ_[p] ℚ_[p] R]
  [IsUltrametricDist R] [CompleteSpace R] [∀ i : ℕ, CompleteSpace (V i)] [CompleteSpace Vinf] in
private lemma banachChain_unit_bound {r s : ℕ} (ιrs : V r →L[R] V s) (ιinf : V r →L[R] Vinf)
    (Dr : V r →L[R] V r) (Dinf : Vinf →L[R] Vinf)
    (hιinf_le : ∀ x : V r, ‖ιinf x‖ ≤ ‖x‖) (hDinf : ιinf.comp Dr = Dinf.comp ιinf)
    {C_r Cε ε γ δ η : ℝ} (hCr0 : 0 ≤ C_r) (hDr_le : ‖Dr‖ ≤ (p : ℝ) ^ C_r)
    (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hη_eq : η = (γ - ε) - (1 - δ) * (C_r - ε + 1 / ((p : ℝ) - 1)))
    (hstep : ∀ (c : ℝ) (h : ℕ) (x : V r),
      ‖x‖ ≤ (p : ℝ) ^ c → ‖ιinf x‖ ≤ (p : ℝ) ^ (c - (h : ℝ)) →
      ‖ιrs x‖ ≤ (p : ℝ) ^ (c - δ * (h : ℝ)))
    (hDinf_bound : ∀ k : ℕ, ‖mahlerPoly p Dinf k‖ ≤ (p : ℝ) ^ (Cε + (k : ℝ) * ε))
    (k : ℕ) (x : V r) (hx : ‖x‖ ≤ 1) :
    (p : ℝ) ^ (-(k : ℝ) * γ) * ‖ιrs (mahlerPoly p Dr k x)‖ ≤
      (p : ℝ) ^ (δ * (Cε + 1) - (k : ℝ) * η) := by
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.out.one_lt
  have hp0 : (0 : ℝ) < (p : ℝ) := zero_lt_one.trans hp1
  set y : V r := k.factorial • mahlerPoly p Dr k x
  have hy_norm : ‖y‖ ≤ (p : ℝ) ^ ((k : ℝ) * C_r) := by
    have hy_eq : y = Polynomial.aeval Dr (descPochhammer R k) x := by
      change (k.factorial • mahlerPoly p Dr k) x = _
      rw [factorial_smul_mahlerPoly (p := p)]
    rw [hy_eq]
    exact (le_ringOpNorm _ x).trans <|
      (mul_le_mul_of_nonneg_right (norm_aeval_descPochhammer_le (p := p) Dr hCr0 hDr_le k)
        (norm_nonneg x)).trans <| by
          simpa using mul_le_mul_of_nonneg_left hx (Real.rpow_pos_of_pos hp0 _).le
  have hfac_ne : (k.factorial : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
  have hfac_norm : ‖(k.factorial : ℚ_[p])‖ = (p : ℝ) ^ (-(multiplicity p k.factorial : ℤ)) := by
    rw [Padic.norm_eq_zpow_neg_valuation hfac_ne, Padic.valuation_natCast]
  have hy_inf : ‖ιinf y‖ ≤ (p : ℝ) ^ (-(multiplicity p k.factorial : ℝ) + Cε + (k : ℝ) * ε) := by
    have hcomm_y : ιinf y =
        algebraMap ℚ_[p] R (k.factorial : ℚ_[p]) • mahlerPoly p Dinf k (ιinf x) := by
      simp only [y, map_nsmul]
      rw [← Nat.cast_smul_eq_nsmul R, ← map_natCast (algebraMap ℚ_[p] R)]
      congr 1
      exact DFunLike.congr_fun (comp_mahlerPoly_of_comm (p := p) hDinf k) x
    rw [hcomm_y, norm_algebraMap_padic_smul, hfac_norm, ← Real.rpow_intCast, Int.cast_neg,
      Int.cast_natCast]
    have hmp := (le_ringOpNorm (mahlerPoly p Dinf k) (ιinf x)).trans <|
      (mul_le_mul_of_nonneg_right (hDinf_bound k) (norm_nonneg _)).trans <| by
        simpa using mul_le_mul_of_nonneg_left ((hιinf_le x).trans hx)
          (Real.rpow_pos_of_pos hp0 _).le
    calc (p : ℝ) ^ (-(multiplicity p k.factorial : ℝ)) * ‖mahlerPoly p Dinf k (ιinf x)‖
        ≤ (p : ℝ) ^ (-(multiplicity p k.factorial : ℝ)) * (p : ℝ) ^ (Cε + (k : ℝ) * ε) :=
          mul_le_mul_of_nonneg_left hmp (Real.rpow_pos_of_pos hp0 _).le
      _ = (p : ℝ) ^ (-(multiplicity p k.factorial : ℝ) + Cε + (k : ℝ) * ε) := by
          rw [← Real.rpow_add hp0]; congr 1; ring
  set α : ℝ := (k : ℝ) * C_r - (k : ℝ) * ε - Cε + (multiplicity p k.factorial : ℝ)
  set h_k : ℕ := Int.toNat ⌊α⌋
  have hhk_ge : α - 1 ≤ (h_k : ℝ) :=
    (by linarith [Int.sub_one_lt_floor α] : α - 1 ≤ (⌊α⌋ : ℝ)).trans
      (by exact_mod_cast Int.self_le_toNat ⌊α⌋)
  have hy_inf_hk : ‖ιinf y‖ ≤ (p : ℝ) ^ ((k : ℝ) * C_r - (h_k : ℝ)) := by
    by_cases hα : 0 ≤ α
    · have hhk_le : (h_k : ℝ) ≤ α := by
        have : (h_k : ℤ) = ⌊α⌋ := Int.toNat_of_nonneg (Int.floor_nonneg.mpr hα)
        rw [← Int.cast_natCast (R := ℝ), this]
        exact Int.floor_le α
      exact hy_inf.trans (Real.rpow_le_rpow_of_exponent_le hp1.le (by linarith))
    · have hhk0 : h_k = 0 := Int.toNat_of_nonpos (Int.floor_nonpos (le_of_not_ge hα))
      rw [hhk0, Nat.cast_zero, sub_zero]
      exact (hιinf_le y).trans hy_norm
  have hy_s : ‖ιrs y‖ ≤ (p : ℝ) ^ ((k : ℝ) * C_r - δ * (h_k : ℝ)) :=
    hstep ((k : ℝ) * C_r) h_k y hy_norm hy_inf_hk
  have hiy_norm :
      ‖ιrs y‖ = (p : ℝ) ^ (-(multiplicity p k.factorial : ℝ)) * ‖ιrs (mahlerPoly p Dr k x)‖ := by
    have h1 : ιrs y = algebraMap ℚ_[p] R (k.factorial : ℚ_[p]) • ιrs (mahlerPoly p Dr k x) := by
      simp only [y, map_nsmul]
      rw [← Nat.cast_smul_eq_nsmul R, ← map_natCast (algebraMap ℚ_[p] R)]
    rw [h1, norm_algebraMap_padic_smul, hfac_norm, ← Real.rpow_intCast, Int.cast_neg,
      Int.cast_natCast]
  have hnorm_s :
      ‖ιrs (mahlerPoly p Dr k x)‖ ≤
        (p : ℝ) ^ ((multiplicity p k.factorial : ℝ) + ((k : ℝ) * C_r - δ * (h_k : ℝ))) := by
    have h := mul_le_mul_of_nonneg_left (hiy_norm ▸ hy_s)
      (Real.rpow_pos_of_pos hp0 (multiplicity p k.factorial : ℝ)).le
    rwa [← mul_assoc, ← Real.rpow_add hp0, add_neg_cancel, Real.rpow_zero, one_mul,
      ← Real.rpow_add hp0] at h
  calc (p : ℝ) ^ (-(k : ℝ) * γ) * ‖ιrs (mahlerPoly p Dr k x)‖
      ≤ (p : ℝ) ^ (-(k : ℝ) * γ) *
        (p : ℝ) ^ ((multiplicity p k.factorial : ℝ) + ((k : ℝ) * C_r - δ * (h_k : ℝ))) :=
        mul_le_mul_of_nonneg_left hnorm_s (Real.rpow_pos_of_pos hp0 _).le
    _ = (p : ℝ) ^ (-(k : ℝ) * γ + (multiplicity p k.factorial : ℝ) + (k : ℝ) * C_r -
          δ * (h_k : ℝ)) := by rw [← Real.rpow_add hp0]; congr 1; ring
    _ ≤ (p : ℝ) ^ (δ * (Cε + 1) - (k : ℝ) * η) := by
        refine Real.rpow_le_rpow_of_exponent_le hp1.le ?_
        have hv' : (1 - δ) * (multiplicity p k.factorial : ℝ) ≤
            (1 - δ) * ((k : ℝ) / ((p : ℝ) - 1)) :=
          mul_le_mul_of_nonneg_left (multiplicity_factorial_le_div k) (by linarith)
        have hδh : δ * (α - 1) ≤ δ * (h_k : ℝ) := mul_le_mul_of_nonneg_left hhk_ge hδ0.le
        have hexp_eq :
            δ * (Cε + 1) - (k : ℝ) * η -
              (-(k : ℝ) * γ + (multiplicity p k.factorial : ℝ) + (k : ℝ) * C_r - δ * (h_k : ℝ)) =
            (δ * (h_k : ℝ) - δ * (α - 1)) +
              ((1 - δ) * ((k : ℝ) / ((p : ℝ) - 1)) -
                (1 - δ) * (multiplicity p k.factorial : ℝ)) := by
          rw [hη_eq]; simp only [α]; ring
        linarith

omit [IsScalarTower ℤ_[p] ℚ_[p] R] [∀ i : ℕ, CompleteSpace (V i)] in
/-- **Overconvergence of operator interpolation along Banach chains
(`\label{prop:banach-chain-overconv}`)**: given a norm-interpolation property from stage `r` and
`Vinf` into a later stage `s ≥ r` (without injectivity of `ι` or `ιinf`) and an `ε`-analytic
action of `Dinf` on `Vinf` (`0 ≤ ε`), for every `γ > ε` there exists `s ≥ r` such that
`p ^ (-k * γ) * ‖ι hrs ∘ mahlerPoly p (D r) k‖ → 0` as `k → ∞`. -/
theorem exists_tendsto_mahlerPoly_of_banachChain
    (ι : ∀ {r s : ℕ}, r ≤ s → V r →L[R] V s) (ιinf : ∀ r : ℕ, V r →L[R] Vinf)
    (D : ∀ i : ℕ, V i →L[R] V i) (Dinf : Vinf →L[R] Vinf)
    (hιinf_le : ∀ (r : ℕ) (x : V r), ‖ιinf r x‖ ≤ ‖x‖)
    (hDinf : ∀ r : ℕ, (ιinf r).comp (D r) = Dinf.comp (ιinf r))
    (hinterp : ∀ (r : ℕ) (δ : ℝ), 0 < δ → δ < 1 →
      ∃ (s : ℕ) (hrs : r ≤ s), ∀ (c : ℝ) (h : ℕ) (x : V r),
        ‖x‖ ≤ (p : ℝ) ^ c → ‖ιinf r x‖ ≤ (p : ℝ) ^ (c - (h : ℝ)) →
        ‖ι hrs x‖ ≤ (p : ℝ) ^ (c - δ * (h : ℝ)))
    {ε : ℝ} (hε : 0 ≤ ε) (hDinf_eps : HasEpsAnalyticAction p ε Dinf)
    (r : ℕ) {γ : ℝ} (hγ : ε < γ) :
    ∃ (s : ℕ) (hrs : r ≤ s),
      Tendsto (fun k : ℕ ↦
        (p : ℝ) ^ (-(k : ℝ) * γ) * ‖(ι hrs).comp (mahlerPoly p (D r) k)‖) atTop (𝓝 0) := by
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.out.one_lt
  have hp0 : (0 : ℝ) < (p : ℝ) := zero_lt_one.trans hp1
  have hlogp : 0 < Real.log (p : ℝ) := Real.log_pos hp1
  have hp1_sub : (0 : ℝ) < (p : ℝ) - 1 := sub_pos.mpr hp1
  set C_r : ℝ := max (max 0 ε) (Real.log (max ‖D r‖ 1) / Real.log (p : ℝ))
  have hCr0 : 0 ≤ C_r := (le_max_left 0 ε).trans (le_max_left _ _)
  have hCrε : ε ≤ C_r := (le_max_right 0 ε).trans (le_max_left _ _)
  have hDr_le : ‖D r‖ ≤ (p : ℝ) ^ C_r := by
    have hmax1 : 0 < max ‖D r‖ 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    calc ‖D r‖ ≤ max ‖D r‖ 1 := le_max_left _ _
      _ = (p : ℝ) ^ (Real.log (max ‖D r‖ 1) / Real.log (p : ℝ)) := by
          rw [Real.rpow_def_of_pos hp0, mul_div_cancel₀ _ hlogp.ne', Real.exp_log hmax1]
      _ ≤ (p : ℝ) ^ C_r := Real.rpow_le_rpow_of_exponent_le hp1.le (le_max_right _ _)
  set M : ℝ := C_r - ε + 1 / ((p : ℝ) - 1)
  have hMpos : 0 < M := by have : 0 < 1 / ((p : ℝ) - 1) := div_pos one_pos hp1_sub; linarith
  set t : ℝ := min ((γ - ε) / (2 * M)) (1 / 2)
  have ht0 : 0 < t := lt_min (div_pos (sub_pos.mpr hγ) (by positivity)) (by norm_num)
  have ht1 : t < 1 := (min_le_right _ _).trans_lt (by norm_num)
  set δ : ℝ := 1 - t
  have hδ0 : 0 < δ := by linarith
  have hδ1 : δ < 1 := by linarith
  set η : ℝ := (γ - ε) - (1 - δ) * M
  have hηpos : 0 < η := by
    have htM : (1 - δ) * M ≤ (γ - ε) / 2 := by
      rw [show 1 - δ = t by ring]
      calc t * M ≤ ((γ - ε) / (2 * M)) * M :=
            mul_le_mul_of_nonneg_right (min_le_left _ _) hMpos.le
        _ = (γ - ε) / 2 := by field_simp
    linarith
  obtain ⟨s, hrs, hstep⟩ := hinterp r δ hδ0 hδ1
  obtain ⟨B₀, hB₀⟩ := (hasEpsAnalyticAction_iff hε Dinf).mp hDinf_eps
  set B : ℝ := max B₀ 1
  have hBpos : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  set Cε : ℝ := Real.log B / Real.log (p : ℝ)
  have hpCε : (p : ℝ) ^ Cε = B := by
    rw [Real.rpow_def_of_pos hp0, mul_div_cancel₀ _ hlogp.ne', Real.exp_log hBpos]
  have hDinf_bound (k : ℕ) : ‖mahlerPoly p Dinf k‖ ≤ (p : ℝ) ^ (Cε + (k : ℝ) * ε) := by
    have hwk : 0 < (p : ℝ) ^ ((k : ℝ) * ε) := Real.rpow_pos_of_pos hp0 _
    have hk := (hB₀ k).trans (le_max_left B₀ 1)
    have hneg : (p : ℝ) ^ (-(k : ℝ) * ε) = ((p : ℝ) ^ ((k : ℝ) * ε))⁻¹ := by
      rw [← Real.rpow_neg hp0.le]; congr 1; ring
    rw [hneg, inv_mul_le_iff₀ hwk] at hk
    rw [Real.rpow_add hp0, hpCε, mul_comm]; exact hk
  have hop_bound (k : ℕ) :
      (p : ℝ) ^ (-(k : ℝ) * γ) * ‖(ι hrs).comp (mahlerPoly p (D r) k)‖ ≤
        (p : ℝ) ^ (1 + δ * (Cε + 1)) * ((p : ℝ) ^ (-η)) ^ k := by
    have hwk : 0 < (p : ℝ) ^ (-(k : ℝ) * γ) := Real.rpow_pos_of_pos hp0 _
    have hunit : ∀ x : V r, ‖x‖ ≤ 1 →
        ‖((ι hrs).comp (mahlerPoly p (D r) k)) x‖ ≤
          (p : ℝ) ^ (δ * (Cε + 1) - (k : ℝ) * η) / (p : ℝ) ^ (-(k : ℝ) * γ) := fun x hx ↦
      (le_div_iff₀' hwk).mpr <| banachChain_unit_bound (ι hrs) (ιinf r) (D r) Dinf
        (hιinf_le r) (hDinf r) hCr0 hDr_le hδ0 hδ1 rfl hstep hDinf_bound k x hx
    have hnorm := ringOpNorm_le_p_mul_of_unit_ball (p := p) ((ι hrs).comp (mahlerPoly p (D r) k))
      (by positivity) hunit
    calc (p : ℝ) ^ (-(k : ℝ) * γ) * ‖(ι hrs).comp (mahlerPoly p (D r) k)‖
        ≤ (p : ℝ) ^ (-(k : ℝ) * γ) *
            ((p : ℝ) * ((p : ℝ) ^ (δ * (Cε + 1) - (k : ℝ) * η) / (p : ℝ) ^ (-(k : ℝ) * γ))) :=
          mul_le_mul_of_nonneg_left hnorm hwk.le
      _ = (p : ℝ) * (p : ℝ) ^ (δ * (Cε + 1) - (k : ℝ) * η) := by field_simp [hwk.ne']
      _ = (p : ℝ) ^ (1 + δ * (Cε + 1)) * ((p : ℝ) ^ (-η)) ^ k := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hp0.le, ← Real.rpow_add hp0]
          conv_lhs => arg 1; rw [← Real.rpow_one (p : ℝ)]
          rw [← Real.rpow_add hp0]
          congr 1; ring
  refine ⟨s, hrs, squeeze_zero (fun _ ↦ by positivity) hop_bound ?_⟩
  have hlt1 : (p : ℝ) ^ (-η) < 1 := Real.rpow_lt_one_of_one_lt_of_neg hp1 (neg_lt_zero.mpr hηpos)
  simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
    (Real.rpow_pos_of_pos hp0 _).le hlt1).const_mul ((p : ℝ) ^ (1 + δ * (Cε + 1)))

omit [IsScalarTower ℤ_[p] ℚ_[p] R] in
/-- **Stagewise `γ`-analytic extension along a Banach chain
(`\label{prop:banach-chain-overconv}`)**: under the norm-interpolation hypothesis and
`HasEpsAnalyticAction p ε Dinf` (`0 ≤ ε`), for every `r : ℕ` and `γ > ε` there exists `s ≥ r` and a
unique continuous `R`-linear map `Φ : PadicInt.EpsAnalytic p γ R →L[R] (V r →L[R] V s)` agreeing
with polynomial evaluation `P ↦ ι hrs ∘ P(D r)` on `ofPolynomial`, given explicitly by the Mahler
series `g ↦ ∑' k, g.mahlerCoeff k • (ι hrs ∘ mahlerPoly p (D r) k)`. -/
theorem existsUnique_stageEpsAnalyticAction_of_banachChain
    (ι : ∀ {r s : ℕ}, r ≤ s → V r →L[R] V s) (ιinf : ∀ r : ℕ, V r →L[R] Vinf)
    (D : ∀ i : ℕ, V i →L[R] V i) (Dinf : Vinf →L[R] Vinf)
    (hιinf_le : ∀ (r : ℕ) (x : V r), ‖ιinf r x‖ ≤ ‖x‖)
    (hDinf : ∀ r : ℕ, (ιinf r).comp (D r) = Dinf.comp (ιinf r))
    (hinterp : ∀ (r : ℕ) (δ : ℝ), 0 < δ → δ < 1 →
      ∃ (s : ℕ) (hrs : r ≤ s), ∀ (c : ℝ) (h : ℕ) (x : V r),
        ‖x‖ ≤ (p : ℝ) ^ c → ‖ιinf r x‖ ≤ (p : ℝ) ^ (c - (h : ℝ)) →
        ‖ι hrs x‖ ≤ (p : ℝ) ^ (c - δ * (h : ℝ)))
    {ε : ℝ} (hε : 0 ≤ ε) (hDinf_eps : HasEpsAnalyticAction p ε Dinf)
    (r : ℕ) {γ : ℝ} (hγ : ε < γ) :
    ∃ (s : ℕ) (hrs : r ≤ s),
      ∃! Φ : PadicInt.EpsAnalytic p γ R →L[R] (V r →L[R] V s),
        (∀ P : Polynomial R,
          Φ (PadicInt.EpsAnalytic.ofPolynomial p γ R P) =
            (ι hrs).comp (Polynomial.aeval (D r) P)) ∧
        (∀ g : PadicInt.EpsAnalytic p γ R,
          Φ g = ∑' k : ℕ, g.mahlerCoeff k • (ι hrs).comp (mahlerPoly p (D r) k)) := by
  obtain ⟨s, hrs, htend⟩ := exists_tendsto_mahlerPoly_of_banachChain
    ι ιinf D Dinf hιinf_le hDinf hinterp hε hDinf_eps r hγ
  obtain ⟨B, hB⟩ := htend.bddAbove_range
  have hB' : ∀ k : ℕ, (p : ℝ) ^ (-(k : ℝ) * γ) * ‖(ι hrs).comp (mahlerPoly p (D r) k)‖ ≤ B :=
    fun k ↦ hB ⟨k, rfl⟩
  refine ⟨s, hrs, stageEpsAnalyticAction p (ι hrs) (D r) hB',
    ⟨stageEpsAnalyticAction_ofPolynomial _ _ hB', stageEpsAnalyticAction_def _ _ hB'⟩,
    fun Ψ ⟨hΨ, _⟩ ↦ stageEpsAnalyticAction_unique hΨ (stageEpsAnalyticAction_ofPolynomial _ _ hB')⟩

omit [IsScalarTower ℤ_[p] ℚ_[p] R] in
private lemma stageEpsAnalyticAction_comp_mul {γ : ℝ} (hγ0 : 0 ≤ γ)
    {r s t : ℕ} (ιrs : V r →L[R] V s) (ιst : V s →L[R] V t)
    (Dr : V r →L[R] V r) (Ds : V s →L[R] V s) (hcomm : ιrs.comp Dr = Ds.comp ιrs)
    {B₁ B₂ : ℝ}
    (hB₁ : ∀ k : ℕ, (p : ℝ) ^ (-(k : ℝ) * γ) * ‖ιrs.comp (mahlerPoly p Dr k)‖ ≤ B₁)
    (hB₂ : ∀ k : ℕ, (p : ℝ) ^ (-(k : ℝ) * γ) * ‖ιst.comp (mahlerPoly p Ds k)‖ ≤ B₂)
    (g₁ g₂ : PadicInt.EpsAnalytic p γ R) :
    (stageEpsAnalyticAction p ιst Ds hB₂ g₁).comp (stageEpsAnalyticAction p ιrs Dr hB₁ g₂) =
      ιst.comp (stageEpsAnalyticAction p ιrs Dr hB₁ (g₁ * g₂)) := by
  set φ₁ := stageEpsAnalyticAction p ιrs Dr hB₁
  set φ₂ := stageEpsAnalyticAction p ιst Ds hB₂
  have hmul_poly (P₁ P₂ : Polynomial R) :
      (φ₂ (PadicInt.EpsAnalytic.ofPolynomial p γ R P₁)).comp
        (φ₁ (PadicInt.EpsAnalytic.ofPolynomial p γ R P₂)) =
      ιst.comp (φ₁ (PadicInt.EpsAnalytic.ofPolynomial p γ R P₁ *
        PadicInt.EpsAnalytic.ofPolynomial p γ R P₂)) := by
    rw [← map_mul, stageEpsAnalyticAction_ofPolynomial, stageEpsAnalyticAction_ofPolynomial,
      stageEpsAnalyticAction_ofPolynomial, map_mul, mul_def]
    have hP₁ := comp_aeval_of_comm hcomm P₁
    calc (ιst.comp (Polynomial.aeval Ds P₁)).comp (ιrs.comp (Polynomial.aeval Dr P₂))
        = ιst.comp (((Polynomial.aeval Ds P₁).comp ιrs).comp (Polynomial.aeval Dr P₂)) := by
          ext y; rfl
      _ = ιst.comp ((ιrs.comp (Polynomial.aeval Dr P₁)).comp (Polynomial.aeval Dr P₂)) := by
          rw [← hP₁]
      _ = ιst.comp (ιrs.comp ((Polynomial.aeval Dr P₁).comp (Polynomial.aeval Dr P₂))) := by
          ext y; rfl
  have hmul_left (P₂ : Polynomial R) (g₁ : PadicInt.EpsAnalytic p γ R) :
      (φ₂ g₁).comp (φ₁ (PadicInt.EpsAnalytic.ofPolynomial p γ R P₂)) =
      ιst.comp (φ₁ (g₁ * PadicInt.EpsAnalytic.ofPolynomial p γ R P₂)) := by
    let mulR : PadicInt.EpsAnalytic p γ R →+ PadicInt.EpsAnalytic p γ R :=
      { toFun g := g * PadicInt.EpsAnalytic.ofPolynomial p γ R P₂
        map_zero' := zero_mul _
        map_add' _ _ := add_mul _ _ _ }
    have hc₁ : Continuous fun g ↦
        (φ₂ g).comp (φ₁ (PadicInt.EpsAnalytic.ofPolynomial p γ R P₂)) :=
      (lipschitzWith_comp_comp (ContinuousLinearMap.id R _)
        (φ₁ (PadicInt.EpsAnalytic.ofPolynomial p γ R P₂))).continuous.comp φ₂.continuous
    have hc₂ : Continuous fun g ↦
        ιst.comp (φ₁ (g * PadicInt.EpsAnalytic.ofPolynomial p γ R P₂)) :=
      ((lipschitzWith_comp_comp ιst (ContinuousLinearMap.id R _)).continuous.comp
        φ₁.continuous).comp <| AddMonoidHomClass.continuous_of_bound mulR
          ‖PadicInt.EpsAnalytic.ofPolynomial p γ R P₂‖ fun g ↦ by
            rw [mul_comm]; exact PadicInt.EpsAnalytic.norm_mul_le' hγ0 g _
    exact congrFun (PadicInt.EpsAnalytic.denseRange_ofPolynomial.equalizer hc₁ hc₂
      (funext fun P₁ ↦ hmul_poly P₁ P₂)) g₁
  let mulL : PadicInt.EpsAnalytic p γ R →+ PadicInt.EpsAnalytic p γ R :=
    { toFun g := g₁ * g
      map_zero' := mul_zero _
      map_add' _ _ := mul_add _ _ _ }
  have hc₁ : Continuous fun g ↦ (φ₂ g₁).comp (φ₁ g) :=
    (lipschitzWith_comp_comp (φ₂ g₁) (ContinuousLinearMap.id R _)).continuous.comp φ₁.continuous
  have hc₂ : Continuous fun g ↦ ιst.comp (φ₁ (g₁ * g)) :=
    ((lipschitzWith_comp_comp ιst (ContinuousLinearMap.id R _)).continuous.comp
      φ₁.continuous).comp <| AddMonoidHomClass.continuous_of_bound mulL ‖g₁‖ fun g ↦
        PadicInt.EpsAnalytic.norm_mul_le' hγ0 g₁ g
  exact congrFun (PadicInt.EpsAnalytic.denseRange_ofPolynomial.equalizer hc₁ hc₂
    (funext fun P₂ ↦ hmul_left P₂ g₁)) g₂

omit [IsScalarTower ℤ_[p] ℚ_[p] R] in
/-- **Colimit `γ`-analytic assembly along a directed Banach chain**: when the transitions `ι` form
a directed system commuting with `D`, the stagewise `γ`-analytic actions (`γ > ε`) assemble into an
`R`-algebra homomorphism `PadicInt.EpsAnalytic p γ R →ₐ[R] Module.End R (DirectLimit V ι)` sending
`idFun` to the colimit operator and factoring continuously through a finite stage on every
element. -/
theorem exists_directLimit_epsAnalyticAction_of_banachChain
    (ι : ∀ {r s : ℕ}, r ≤ s → V r →L[R] V s) (ιinf : ∀ r : ℕ, V r →L[R] Vinf)
    [DirectedSystem V (fun r s h ↦ (ι h).toLinearMap)]
    (D : ∀ i : ℕ, V i →L[R] V i) (Dinf : Vinf →L[R] Vinf)
    (hD_comm : ∀ {r s : ℕ} (hrs : r ≤ s), (ι hrs).comp (D r) = (D s).comp (ι hrs))
    (hιinf_le : ∀ (r : ℕ) (x : V r), ‖ιinf r x‖ ≤ ‖x‖)
    (hDinf : ∀ r : ℕ, (ιinf r).comp (D r) = Dinf.comp (ιinf r))
    (hinterp : ∀ (r : ℕ) (δ : ℝ), 0 < δ → δ < 1 →
      ∃ (s : ℕ) (hrs : r ≤ s), ∀ (c : ℝ) (h : ℕ) (x : V r),
        ‖x‖ ≤ (p : ℝ) ^ c → ‖ιinf r x‖ ≤ (p : ℝ) ^ (c - (h : ℝ)) →
        ‖ι hrs x‖ ≤ (p : ℝ) ^ (c - δ * (h : ℝ)))
    {ε : ℝ} (hε : 0 ≤ ε) (hDinf_eps : HasEpsAnalyticAction p ε Dinf)
    {γ : ℝ} (hγ : ε < γ) :
    let f : ∀ r s, r ≤ s → V r →ₗ[R] V s := fun _ _ h ↦ (ι h).toLinearMap
    let Dlim : Module.End R (Module.DirectLimit V f) :=
      Module.DirectLimit.lift R ℕ V f
        (fun r ↦ (Module.DirectLimit.of R ℕ V f r).comp (D r).toLinearMap)
        fun r s hrs x ↦ by
          change Module.DirectLimit.of R ℕ V f s (D s (ι hrs x)) =
            Module.DirectLimit.of R ℕ V f r (D r x)
          rw [← comp_apply, ← hD_comm hrs, comp_apply]
          exact Module.DirectLimit.of_f (G := V) (f := f) (i := r) (j := s) (hij := hrs)
    ∃ Φ : PadicInt.EpsAnalytic p γ R →ₐ[R] Module.End R (Module.DirectLimit V f),
      Φ (PadicInt.EpsAnalytic.idFun p γ R) = Dlim ∧
      ∀ v : Module.DirectLimit V f, ∃ (s : ℕ) (φ : PadicInt.EpsAnalytic p γ R → V s),
        Continuous φ ∧ ∀ g, Φ g v = Module.DirectLimit.of R ℕ V f s (φ g) := by
  intro f Dlim
  have hι_comp : ∀ {r s t : ℕ} (hrs : r ≤ s) (hst : s ≤ t),
      (ι hst).comp (ι hrs) = ι (hrs.trans hst) := fun {r s t} hrs hst ↦ by
    ext x
    exact DirectedSystem.map_map (f := fun i j h ↦ (ι h).toLinearMap) hrs hst x
  have hγ0 : 0 ≤ γ := hε.trans hγ.le
  have hstage (r : ℕ) :
      ∃ (s : ℕ) (hrs : r ≤ s) (B : ℝ),
        ∀ k : ℕ, (p : ℝ) ^ (-(k : ℝ) * γ) * ‖(ι hrs).comp (mahlerPoly p (D r) k)‖ ≤ B := by
    obtain ⟨s, hrs, htend⟩ := exists_tendsto_mahlerPoly_of_banachChain
      ι ιinf D Dinf hιinf_le hDinf hinterp hε hDinf_eps r hγ
    obtain ⟨B, hB⟩ := htend.bddAbove_range
    exact ⟨s, hrs, B, fun k ↦ hB ⟨k, rfl⟩⟩
  choose target hle B hB using hstage
  let φ : ∀ r : ℕ, PadicInt.EpsAnalytic p γ R →L[R] (V r →L[R] V (target r)) :=
    fun r ↦ stageEpsAnalyticAction p (ι (hle r)) (D r) (hB r)
  have hcompat (r s : ℕ) (hrs : r ≤ s) (g : PadicInt.EpsAnalytic p γ R) (x : V r) :
      Module.DirectLimit.of R ℕ V f (target s) (φ s g (ι hrs x)) =
        Module.DirectLimit.of R ℕ V f (target r) (φ r g x) := by
    set t : ℕ := max (target r) (target s)
    have hrt : target r ≤ t := le_max_left _ _
    have hst : target s ≤ t := le_max_right _ _
    suffices heq : ((ι hst).comp (φ s g)).comp (ι hrs) = (ι hrt).comp (φ r g) by
      have hx := DFunLike.congr_fun heq x
      calc Module.DirectLimit.of R ℕ V f (target s) (φ s g (ι hrs x))
          = Module.DirectLimit.of R ℕ V f t (ι hst (φ s g (ι hrs x))) := by
            rw [← Module.DirectLimit.of_f (G := V) (f := f) (hij := hst)]; rfl
        _ = Module.DirectLimit.of R ℕ V f t (ι hrt (φ r g x)) := congrArg _ hx
        _ = Module.DirectLimit.of R ℕ V f (target r) (φ r g x) := by
            rw [← Module.DirectLimit.of_f (G := V) (f := f) (hij := hrt)]; rfl
    let L₁ : PadicInt.EpsAnalytic p γ R →L[R] (V r →L[R] V t) :=
      { toFun g := ((ι hst).comp (φ s g)).comp (ι hrs)
        map_add' g₁ g₂ := by simp [map_add, comp_add, add_comp]
        map_smul' c g := by simp [map_smul, smul_comp]
        cont := (lipschitzWith_comp_comp (ι hst) (ι hrs)).continuous.comp (φ s).continuous }
    let L₂ : PadicInt.EpsAnalytic p γ R →L[R] (V r →L[R] V t) :=
      { toFun g := (ι hrt).comp (φ r g)
        map_add' g₁ g₂ := by simp [map_add, comp_add]
        map_smul' c g := by simp [map_smul]
        cont := (lipschitzWith_comp_comp (ι hrt) (ContinuousLinearMap.id R (V r))).continuous.comp
          (φ r).continuous }
    have hL : L₁ = L₂ := stageEpsAnalyticAction_unique (ι := ι (hrs.trans ((hle s).trans hst)))
      (T := D r)
      (fun P ↦ by
        change ((ι hst).comp (φ s (PadicInt.EpsAnalytic.ofPolynomial p γ R P))).comp (ι hrs) = _
        rw [stageEpsAnalyticAction_ofPolynomial]
        have hP := comp_aeval_of_comm (hD_comm hrs) P
        calc ((ι hst).comp ((ι (hle s)).comp (Polynomial.aeval (D s) P))).comp (ι hrs)
            = ((ι hst).comp (ι (hle s))).comp ((Polynomial.aeval (D s) P).comp (ι hrs)) := by
              ext y; rfl
          _ = (ι ((hle s).trans hst)).comp ((ι hrs).comp (Polynomial.aeval (D r) P)) := by
              rw [hι_comp (hle s) hst, hP]
          _ = ((ι ((hle s).trans hst)).comp (ι hrs)).comp (Polynomial.aeval (D r) P) := by
              ext y; rfl
          _ = (ι (hrs.trans ((hle s).trans hst))).comp (Polynomial.aeval (D r) P) := by
              rw [hι_comp hrs ((hle s).trans hst)])
      (fun P ↦ by
        change (ι hrt).comp (φ r (PadicInt.EpsAnalytic.ofPolynomial p γ R P)) = _
        rw [stageEpsAnalyticAction_ofPolynomial, ← comp_assoc, hι_comp (hle r) hrt])
    exact DFunLike.congr_fun hL g
  let Φfun (g : PadicInt.EpsAnalytic p γ R) : Module.End R (Module.DirectLimit V f) :=
    Module.DirectLimit.lift R ℕ V f
      (fun r ↦ (Module.DirectLimit.of R ℕ V f (target r)).comp (φ r g).toLinearMap)
      fun r s hrs x ↦ hcompat r s hrs g x
  have hΦ_of (g : PadicInt.EpsAnalytic p γ R) (r : ℕ) (x : V r) :
      Φfun g (Module.DirectLimit.of R ℕ V f r x) =
        Module.DirectLimit.of R ℕ V f (target r) (φ r g x) :=
    Module.DirectLimit.lift_of _ _ _
  refine ⟨{ toFun := Φfun
            map_one' := LinearMap.ext fun v ↦ by
              obtain ⟨r, x, rfl⟩ := Module.DirectLimit.exists_of v
              change Φfun 1 (Module.DirectLimit.of R ℕ V f r x) =
                Module.DirectLimit.of R ℕ V f r x
              rw [hΦ_of, ← PadicInt.EpsAnalytic.mahlerBasis_zero,
                stageEpsAnalyticAction_mahlerBasis, mahlerPoly_zero, comp_id]
              exact Module.DirectLimit.of_f (G := V) (f := f) (i := r) (j := target r)
                (hij := hle r)
            map_mul' g₁ g₂ := LinearMap.ext fun v ↦ by
              obtain ⟨r, x, rfl⟩ := Module.DirectLimit.exists_of v
              change Φfun (g₁ * g₂) (Module.DirectLimit.of R ℕ V f r x) =
                Φfun g₁ (Φfun g₂ (Module.DirectLimit.of R ℕ V f r x))
              rw [hΦ_of, hΦ_of, hΦ_of,
                ← Module.DirectLimit.of_f (G := V) (f := f) (hij := hle (target r))]
              exact congrArg (Module.DirectLimit.of R ℕ V f (target (target r)))
                (DFunLike.congr_fun (stageEpsAnalyticAction_comp_mul hγ0 (ι (hle r))
                  (ι (hle (target r))) (D r) (D (target r)) (hD_comm (hle r)) (hB r)
                  (hB (target r)) g₁ g₂).symm x)
            map_zero' := LinearMap.ext fun v ↦ by
              obtain ⟨r, x, rfl⟩ := Module.DirectLimit.exists_of v
              simp [hΦ_of]
            map_add' g₁ g₂ := LinearMap.ext fun v ↦ by
              obtain ⟨r, x, rfl⟩ := Module.DirectLimit.exists_of v
              simp [hΦ_of, map_add]
            commutes' c := LinearMap.ext fun v ↦ by
              obtain ⟨r, x, rfl⟩ := Module.DirectLimit.exists_of v
              change Φfun (algebraMap R _ c) (Module.DirectLimit.of R ℕ V f r x) =
                c • Module.DirectLimit.of R ℕ V f r x
              rw [hΦ_of, Algebra.algebraMap_eq_smul_one, map_smul,
                ← PadicInt.EpsAnalytic.mahlerBasis_zero, stageEpsAnalyticAction_mahlerBasis,
                mahlerPoly_zero, comp_id, smul_apply, map_smul]
              exact congrArg (c • ·) (Module.DirectLimit.of_f (G := V) (f := f) (i := r)
                (j := target r) (hij := hle r)) }, ?_, ?_⟩
  · refine LinearMap.ext fun v ↦ ?_
    obtain ⟨r, x, rfl⟩ := Module.DirectLimit.exists_of v
    change Φfun (PadicInt.EpsAnalytic.idFun p γ R) (Module.DirectLimit.of R ℕ V f r x) =
      Dlim (Module.DirectLimit.of R ℕ V f r x)
    rw [hΦ_of, stageEpsAnalyticAction_idFun, Module.DirectLimit.lift_of]
    exact Module.DirectLimit.of_f (G := V) (f := f) (i := r) (j := target r) (hij := hle r)
  · intro v
    obtain ⟨r, x, rfl⟩ := Module.DirectLimit.exists_of v
    refine ⟨target r, fun g ↦ φ r g x, ?_, fun g ↦ hΦ_of g r x⟩
    exact (continuous_eval_const x).comp (φ r).continuous

omit [IsScalarTower ℤ_[p] ℚ_[p] R] in
/-- **Colimit locally analytic assembly along a directed Banach chain**: when `Dinf` extends to a
locally analytic action on `Vinf`, the overconvergent stage actions assemble into a compatible
family of `R`-algebra homomorphisms `EpsAnalytic p γ R →ₐ[R] Module.End R (DirectLimit V ι)`
for all `γ > 0`. When the transition maps `ι` are injective, this family is unique and compatible
across `0 < γ₁ ≤ γ₂`. -/
theorem exists_directLimit_locallyAnalyticAction_of_banachChain
    (ι : ∀ {r s : ℕ}, r ≤ s → V r →L[R] V s) (ιinf : ∀ r : ℕ, V r →L[R] Vinf)
    [DirectedSystem V (fun r s h ↦ (ι h).toLinearMap)]
    (hι_inj : ∀ {r s : ℕ} (hrs : r ≤ s), Function.Injective (ι hrs))
    (D : ∀ i : ℕ, V i →L[R] V i) (Dinf : Vinf →L[R] Vinf)
    (hD_comm : ∀ {r s : ℕ} (hrs : r ≤ s), (ι hrs).comp (D r) = (D s).comp (ι hrs))
    (hιinf_le : ∀ (r : ℕ) (x : V r), ‖ιinf r x‖ ≤ ‖x‖)
    (hDinf : ∀ r : ℕ, (ιinf r).comp (D r) = Dinf.comp (ιinf r))
    (hinterp : ∀ (r : ℕ) (δ : ℝ), 0 < δ → δ < 1 →
      ∃ (s : ℕ) (hrs : r ≤ s), ∀ (c : ℝ) (h : ℕ) (x : V r),
        ‖x‖ ≤ (p : ℝ) ^ c → ‖ιinf r x‖ ≤ (p : ℝ) ^ (c - (h : ℝ)) →
        ‖ι hrs x‖ ≤ (p : ℝ) ^ (c - δ * (h : ℝ)))
    (hDinf_la : HasLocallyAnalyticAction p Dinf) :
    let f : ∀ r s, r ≤ s → V r →ₗ[R] V s := fun _ _ h ↦ (ι h).toLinearMap
    let Dlim : Module.End R (Module.DirectLimit V f) :=
      Module.DirectLimit.lift R ℕ V f
        (fun r ↦ (Module.DirectLimit.of R ℕ V f r).comp (D r).toLinearMap)
        fun r s hrs x ↦ by
          change Module.DirectLimit.of R ℕ V f s (D s (ι hrs x)) =
            Module.DirectLimit.of R ℕ V f r (D r x)
          rw [← comp_apply, ← hD_comm hrs, comp_apply]
          exact Module.DirectLimit.of_f (G := V) (f := f) (i := r) (j := s) (hij := hrs)
    ∃ Φ : ∀ (γ : ℝ), 0 < γ →
        PadicInt.EpsAnalytic p γ R →ₐ[R] Module.End R (Module.DirectLimit V f),
      (∀ γ (hγ : 0 < γ), Φ γ hγ (PadicInt.EpsAnalytic.idFun p γ R) = Dlim) ∧
      (∀ γ (hγ : 0 < γ) (v : Module.DirectLimit V f),
        ∃ (s : ℕ) (φ : PadicInt.EpsAnalytic p γ R → V s),
          Continuous φ ∧ ∀ g, Φ γ hγ g v = Module.DirectLimit.of R ℕ V f s (φ g)) ∧
      (∀ γ₁ γ₂ (hγ₁ : 0 < γ₁) (hle : γ₁ ≤ γ₂) (g : PadicInt.EpsAnalytic p γ₂ R),
        Φ γ₁ hγ₁ (PadicInt.EpsAnalytic.mono hle g) = Φ γ₂ (hγ₁.trans_le hle) g) := by
  intro f Dlim
  have hex (γ : ℝ) (hγ : 0 < γ) :
      ∃ Φ : PadicInt.EpsAnalytic p γ R →ₐ[R] Module.End R (Module.DirectLimit V f),
        Φ (PadicInt.EpsAnalytic.idFun p γ R) = Dlim ∧
        ∀ v : Module.DirectLimit V f, ∃ (s : ℕ) (φ : PadicInt.EpsAnalytic p γ R → V s),
          Continuous φ ∧ ∀ g, Φ g v = Module.DirectLimit.of R ℕ V f s (φ g) :=
    exists_directLimit_epsAnalyticAction_of_banachChain ι ιinf D Dinf hD_comm hιinf_le
      hDinf hinterp (half_pos hγ).le (hDinf_la.hasEpsAnalyticAction (half_pos hγ)) (half_lt_self hγ)
  choose Φ hΦid hΦfac using hex
  refine ⟨Φ, hΦid, hΦfac, fun γ₁ γ₂ hγ₁ hle g ↦ ?_⟩
  have hcomp :
      (Φ γ₁ hγ₁).comp (PadicInt.EpsAnalytic.mono hle).toAlgHom = Φ γ₂ (hγ₁.trans_le hle) :=
    PaperLib.PadicInt.directLimit_epsAnalyticAction_unique (f := f)
      (fun _ _ h ↦ hι_inj h) (fun _ _ h ↦ (ι h).continuous)
      (fun v ↦ by
        obtain ⟨s, φ, hφc, hφ⟩ := hΦfac γ₁ hγ₁ v
        exact ⟨s, φ ∘ PadicInt.EpsAnalytic.mono hle,
          hφc.comp (PadicInt.EpsAnalytic.mono hle).continuous, fun g ↦ hφ _⟩)
      (hΦfac γ₂ (hγ₁.trans_le hle))
      (by simp [hΦid])
  exact DFunLike.congr_fun hcomp g

end BanachChain

section HasseBridge

variable {p : ℕ} [hp : Fact p.Prime]

/-- **Bridge from Hasse-invariant overconvergence**: a family of compatible ring seminorms on a
commutative ring `B` satisfying the Hasse-overconvergence hypotheses of
`Padic.exists_seminorm_le_of_seminorm_infty_le_of_tendsto` yields the norm-interpolation hypothesis
of `exists_tendsto_mahlerPoly_of_banachChain`. -/
theorem norm_interpolation_of_hasse_tendsto {B : Type*} [CommRing B]
    (N : ℕ → RingSeminorm B) (Ninf : RingSeminorm B)
    (h hInv pInv : B) (hhInv : h * hInv = 1) (hpInv : (p : B) * pInv = 1)
    (hr1 : ∀ r, N r 1 ≤ 1) (hna : ∀ r, IsNonarchimedean (N r)) (hna_inf : IsNonarchimedean Ninf)
    (hmono : ∀ r s, r ≤ s → ∀ x : B, N s x ≤ N r x)
    (hle_inf : ∀ r (x : B), Ninf x ≤ N r x)
    (hp_r : ∀ r, N r (p : B) ≤ (p : ℝ)⁻¹) (hpInv_r : ∀ r, N r pInv ≤ (p : ℝ))
    (hval_r : ∀ r (x : B), N r x = 0 ∨ ∃ z : ℤ, N r x = (p : ℝ) ^ z)
    (hval_inf : ∀ x : B, Ninf x = 0 ∨ ∃ z : ℤ, Ninf x = (p : ℝ) ^ z)
    (hh : ∀ r, N r h ≤ 1)
    [∀ r, IsNoetherianRing
      (Padic.unitBallSubring (N r) (hr1 r) (hna r) ⧸
        Ideal.span ({(p : Padic.unitBallSubring (N r) (hr1 r) (hna r))} : Set _))]
    (hker : ∀ (r : ℕ) (x : Padic.unitBallSubring (N r) (hr1 r) (hna r)),
      Subring.inclusion (fun y hy ↦
        (Padic.mem_unitBallSubring_iff Ninf ((hle_inf r 1).trans (hr1 r)) hna_inf y).mpr
          ((hle_inf r y).trans ((Padic.mem_unitBallSubring_iff (N r) (hr1 r) (hna r) y).mp hy)))
        x ∈
        Ideal.span ({(p : Padic.unitBallSubring Ninf ((hle_inf r 1).trans (hr1 r)) hna_inf)} :
          Set _) →
      ∃ n : ℕ, (⟨h, (Padic.mem_unitBallSubring_iff (N r) (hr1 r) (hna r) h).mpr (hh r)⟩ :
          Padic.unitBallSubring (N r) (hr1 r) (hna r)) ^ n * x ∈
        Ideal.span ({(p : Padic.unitBallSubring (N r) (hr1 r) (hna r))} : Set _))
    (htend : Tendsto (fun s ↦ N s hInv) atTop (𝓝 1))
    (r : ℕ) {δ : ℝ} (hδ : δ < 1) :
    ∃ (s : ℕ) (_ : r ≤ s), ∀ (c : ℝ) (k : ℕ) (x : B),
      N r x ≤ (p : ℝ) ^ c → Ninf x ≤ (p : ℝ) ^ (c - (k : ℝ)) →
      N s x ≤ (p : ℝ) ^ (c - δ * (k : ℝ)) := by
  obtain ⟨s, hrs, hs⟩ := Padic.exists_seminorm_le_of_seminorm_infty_le_of_tendsto (p := p)
    r N Ninf h hInv pInv hhInv hpInv (hr1 r) (hna r) hna_inf (fun s hs ↦ hmono r s hs)
    (hle_inf r) (hp_r r) (hpInv_r r) (hval_r r) hval_inf (hh r) (hker r) htend hδ
  exact ⟨s, hrs, fun c k x hrx hinfx ↦ hs k x c hinfx hrx⟩

end HasseBridge

/-! ### Section 3: Continuous logarithmic-convexity variant -/

section LogConvex

variable {p : ℕ} [hp : Fact p.Prime]
variable {R : Type*} [NormedCommRing R] [NormedAlgebra ℚ_[p] R] [TauCeti.NormedRing.IsTate R]
variable {V₁ V₂ : Type*}
  [NormedAddCommGroup V₁] [Module R V₁] [IsBoundedSMul R V₁]
  [NormedAddCommGroup V₂] [Module R V₂]

/-- **Continuous logarithmic-convexity bound (`\label{rem:banach-chain-log-convex}`)**: if
`‖ι x‖ ≤ M * ‖x‖ ^ (1 - θ) * (q x) ^ θ` (`θ ∈ (0, 1]`), `‖mahlerPoly p T k‖ ≤ M₁ * p ^ (k * A)`,
and `q (mahlerPoly p T k x) ≤ M₂ * p ^ (k * ε₀) * ‖x‖`, then
`‖ι ∘ mahlerPoly p T k‖ ≤ M * M₁ ^ (1 - θ) * M₂ ^ θ * p ^ (k * ((1 - θ) * A + θ * ε₀))`. -/
theorem norm_comp_mahlerPoly_le_of_log_convex
    (ι : V₁ →L[R] V₂) (T : V₁ →L[R] V₁) (q : V₁ → ℝ) (hq0 : ∀ x, 0 ≤ q x)
    {θ M M₁ M₂ A ε₀ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≤ 1)
    (hM : 0 ≤ M) (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂)
    (hι : ∀ x : V₁, ‖ι x‖ ≤ M * ‖x‖ ^ (1 - θ) * (q x) ^ θ)
    (hT : ∀ k : ℕ, ‖mahlerPoly p T k‖ ≤ M₁ * (p : ℝ) ^ ((k : ℝ) * A))
    (hq : ∀ (k : ℕ) (x : V₁), q (mahlerPoly p T k x) ≤ M₂ * (p : ℝ) ^ ((k : ℝ) * ε₀) * ‖x‖)
    (k : ℕ) :
    ‖ι.comp (mahlerPoly p T k)‖ ≤
      M * M₁ ^ (1 - θ) * M₂ ^ θ * (p : ℝ) ^ ((k : ℝ) * ((1 - θ) * A + θ * ε₀)) := by
  have hp0 : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.out.pos
  have h1θ : 0 ≤ 1 - θ := sub_nonneg.mpr hθ1
  refine ringOpNorm_le_bound _ (by positivity) fun x ↦ ?_
  rcases eq_or_ne x 0 with rfl | hx0
  · simp only [map_zero, norm_zero, mul_zero]; positivity
  · have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx0
    have h1 : ‖mahlerPoly p T k x‖ ≤ M₁ * (p : ℝ) ^ ((k : ℝ) * A) * ‖x‖ :=
      (le_ringOpNorm _ x).trans (mul_le_mul_of_nonneg_right (hT k) hnx.le)
    have hpow1 : ‖mahlerPoly p T k x‖ ^ (1 - θ) ≤
        M₁ ^ (1 - θ) * ((p : ℝ) ^ ((k : ℝ) * A)) ^ (1 - θ) * ‖x‖ ^ (1 - θ) := by
      calc ‖mahlerPoly p T k x‖ ^ (1 - θ)
          ≤ (M₁ * (p : ℝ) ^ ((k : ℝ) * A) * ‖x‖) ^ (1 - θ) :=
            Real.rpow_le_rpow (norm_nonneg _) h1 h1θ
        _ = (M₁ * (p : ℝ) ^ ((k : ℝ) * A)) ^ (1 - θ) * ‖x‖ ^ (1 - θ) :=
            Real.mul_rpow (by positivity) hnx.le
        _ = M₁ ^ (1 - θ) * ((p : ℝ) ^ ((k : ℝ) * A)) ^ (1 - θ) * ‖x‖ ^ (1 - θ) := by
            rw [Real.mul_rpow hM₁ (Real.rpow_pos_of_pos hp0 _).le]
    have hpow2 : (q (mahlerPoly p T k x)) ^ θ ≤
        M₂ ^ θ * ((p : ℝ) ^ ((k : ℝ) * ε₀)) ^ θ * ‖x‖ ^ θ := by
      calc (q (mahlerPoly p T k x)) ^ θ
          ≤ (M₂ * (p : ℝ) ^ ((k : ℝ) * ε₀) * ‖x‖) ^ θ :=
            Real.rpow_le_rpow (hq0 _) (hq k x) hθ0.le
        _ = (M₂ * (p : ℝ) ^ ((k : ℝ) * ε₀)) ^ θ * ‖x‖ ^ θ :=
            Real.mul_rpow (by positivity) hnx.le
        _ = M₂ ^ θ * ((p : ℝ) ^ ((k : ℝ) * ε₀)) ^ θ * ‖x‖ ^ θ := by
            rw [Real.mul_rpow hM₂ (Real.rpow_pos_of_pos hp0 _).le]
    have hxp : ‖x‖ ^ (1 - θ) * ‖x‖ ^ θ = ‖x‖ := by
      rw [← Real.rpow_add hnx, sub_add_cancel, Real.rpow_one]
    have hpp :
        ((p : ℝ) ^ ((k : ℝ) * A)) ^ (1 - θ) * ((p : ℝ) ^ ((k : ℝ) * ε₀)) ^ θ =
          (p : ℝ) ^ ((k : ℝ) * ((1 - θ) * A + θ * ε₀)) := by
      rw [← Real.rpow_mul hp0.le, ← Real.rpow_mul hp0.le, ← Real.rpow_add hp0]
      congr 1; ring
    have hq_rpow : 0 ≤ (q (mahlerPoly p T k x)) ^ θ := Real.rpow_nonneg (hq0 _) _
    calc ‖(ι.comp (mahlerPoly p T k)) x‖
        ≤ M * ‖mahlerPoly p T k x‖ ^ (1 - θ) * (q (mahlerPoly p T k x)) ^ θ := hι _
      _ ≤ M * (M₁ ^ (1 - θ) * ((p : ℝ) ^ ((k : ℝ) * A)) ^ (1 - θ) * ‖x‖ ^ (1 - θ)) *
            (M₂ ^ θ * ((p : ℝ) ^ ((k : ℝ) * ε₀)) ^ θ * ‖x‖ ^ θ) := by gcongr
      _ = M * M₁ ^ (1 - θ) * M₂ ^ θ *
            (((p : ℝ) ^ ((k : ℝ) * A)) ^ (1 - θ) * ((p : ℝ) ^ ((k : ℝ) * ε₀)) ^ θ) *
            (‖x‖ ^ (1 - θ) * ‖x‖ ^ θ) := by ring
      _ = M * M₁ ^ (1 - θ) * M₂ ^ θ *
            (p : ℝ) ^ ((k : ℝ) * ((1 - θ) * A + θ * ε₀)) * ‖x‖ := by rw [hpp, hxp]

/-- **Stagewise `γ`-analytic extension from logarithmic convexity
(`\label{rem:banach-chain-log-convex}`)**: under the continuous logarithmic-convexity bound,
for every `γ ≥ (1 - θ) * A + θ * ε₀`, there exists a unique continuous `R`-linear map
`PadicInt.EpsAnalytic p γ R →L[R] (V₁ →L[R] V₂)` extending polynomial evaluation `P ↦ ι ∘ P(T)`. -/
theorem existsUnique_stageEpsAnalyticAction_of_log_convex
    [Algebra ℤ_[p] R] [IsBoundedSMul ℤ_[p] R]
    [IsUltrametricDist R] [CompleteSpace R]
    [IsBoundedSMul R V₂] [IsUltrametricDist V₂] [CompleteSpace V₂]
    (ι : V₁ →L[R] V₂) (T : V₁ →L[R] V₁) (q : V₁ → ℝ) (hq0 : ∀ x, 0 ≤ q x)
    {θ M M₁ M₂ A ε₀ γ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≤ 1)
    (hM : 0 ≤ M) (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂)
    (hι : ∀ x : V₁, ‖ι x‖ ≤ M * ‖x‖ ^ (1 - θ) * (q x) ^ θ)
    (hT : ∀ k : ℕ, ‖mahlerPoly p T k‖ ≤ M₁ * (p : ℝ) ^ ((k : ℝ) * A))
    (hq : ∀ (k : ℕ) (x : V₁), q (mahlerPoly p T k x) ≤ M₂ * (p : ℝ) ^ ((k : ℝ) * ε₀) * ‖x‖)
    (hγ : (1 - θ) * A + θ * ε₀ ≤ γ) :
    ∃! Φ : PadicInt.EpsAnalytic p γ R →L[R] (V₁ →L[R] V₂),
      ∀ P : Polynomial R,
        Φ (PadicInt.EpsAnalytic.ofPolynomial p γ R P) = ι.comp (Polynomial.aeval T P) := by
  have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.out.one_le
  have hp0 : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.out.pos
  have h1θ : 0 ≤ 1 - θ := sub_nonneg.mpr hθ1
  refine existsUnique_stageEpsAnalyticAction_of_bound (B := M * M₁ ^ (1 - θ) * M₂ ^ θ) ι T
    fun k ↦ ?_
  calc (p : ℝ) ^ (-(k : ℝ) * γ) * ‖ι.comp (mahlerPoly p T k)‖
      ≤ (p : ℝ) ^ (-(k : ℝ) * γ) *
          (M * M₁ ^ (1 - θ) * M₂ ^ θ *
            (p : ℝ) ^ ((k : ℝ) * ((1 - θ) * A + θ * ε₀))) :=
        mul_le_mul_of_nonneg_left
          (norm_comp_mahlerPoly_le_of_log_convex ι T q hq0 hθ0 hθ1 hM hM₁ hM₂ hι hT hq k)
          (Real.rpow_pos_of_pos hp0 _).le
    _ = M * M₁ ^ (1 - θ) * M₂ ^ θ *
          (p : ℝ) ^ ((k : ℝ) * (((1 - θ) * A + θ * ε₀) - γ)) := by
        rw [mul_left_comm, ← Real.rpow_add hp0]; congr 2; ring
    _ ≤ M * M₁ ^ (1 - θ) * M₂ ^ θ * 1 := by
        gcongr
        exact Real.rpow_le_one_of_one_le_of_nonpos hp1
          (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg k) (sub_nonpos.mpr hγ))
    _ = M * M₁ ^ (1 - θ) * M₂ ^ θ := mul_one _

end LogConvex

/-! ### Section 4: Nontrivial witnesses on `ℚ_[p]` -/

section Witnesses

variable (p : ℕ) [hp : Fact p.Prime]

/-- Nontrivial witness for `exists_tendsto_mahlerPoly_of_banachChain` on the constant chain `ℚ_[p]`
with `D = id`, `ε = 0`, and `γ = 1`. -/
theorem banachChain_padic_witness :
    ∃ (s : ℕ) (_ : 0 ≤ s),
      Tendsto (fun k : ℕ ↦
        (p : ℝ) ^ (-(k : ℝ) * (1 : ℝ)) *
          ‖(ContinuousLinearMap.id ℚ_[p] ℚ_[p]).comp
            (mahlerPoly p (ContinuousLinearMap.id ℚ_[p] ℚ_[p]) k)‖) atTop (𝓝 0) :=
  exists_tendsto_mahlerPoly_of_banachChain (p := p) (R := ℚ_[p])
    (V := fun _ : ℕ ↦ ℚ_[p]) (Vinf := ℚ_[p])
    (fun _ ↦ ContinuousLinearMap.id ℚ_[p] ℚ_[p])
    (fun _ ↦ ContinuousLinearMap.id ℚ_[p] ℚ_[p])
    (fun _ ↦ ContinuousLinearMap.id ℚ_[p] ℚ_[p])
    (ContinuousLinearMap.id ℚ_[p] ℚ_[p])
    (fun _ _ ↦ le_rfl) (fun _ ↦ rfl)
    (fun r δ _ hδ1 ↦ ⟨r, le_rfl, fun c h x _ hinf ↦
      hinf.trans <| Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hp.out.one_le)
        (by nlinarith [Nat.cast_nonneg (α := ℝ) h])⟩)
    le_rfl (hasEpsAnalyticAction_id_padic p le_rfl) 0 zero_lt_one

/-- Nontrivial witness for `existsUnique_stageEpsAnalyticAction_of_log_convex` on `ℚ_[p]` with
`ι = id`, `T = id`, `q = ‖·‖`, and `θ = 1 / 2`. -/
theorem logConvex_padic_witness :
    ∃ Φ : PadicInt.EpsAnalytic p 0 ℚ_[p] →ₗ[ℚ_[p]] (ℚ_[p] →L[ℚ_[p]] ℚ_[p]),
      ∀ P : Polynomial ℚ_[p],
        Φ (PadicInt.EpsAnalytic.ofPolynomial p 0 ℚ_[p] P) =
          (ContinuousLinearMap.id ℚ_[p] ℚ_[p]).comp
            (Polynomial.aeval (ContinuousLinearMap.id ℚ_[p] ℚ_[p]) P) := by
  have hid : ∀ k : ℕ, ‖mahlerPoly p (ContinuousLinearMap.id ℚ_[p] ℚ_[p]) k‖ ≤ 1 := by
    intro k
    match k with
    | 0 => simp [mahlerPoly_zero]
    | 1 => simp [mahlerPoly_one]
    | k + 2 =>
      have h1 : Polynomial.aeval (ContinuousLinearMap.id ℚ_[p] ℚ_[p])
          (descPochhammer ℚ_[p] (k + 2)) = 0 := by
        induction k with
        | zero => simp [descPochhammer_succ_right, one_def]
        | succ k ih => rw [descPochhammer_succ_right, map_mul, ih, zero_mul]
      rw [mahlerPoly_def, h1, smul_zero, norm_zero]
      exact zero_le_one
  obtain ⟨⟨Φ, _⟩, hΦ, _⟩ := existsUnique_stageEpsAnalyticAction_of_log_convex (p := p) (R := ℚ_[p])
    (ContinuousLinearMap.id ℚ_[p] ℚ_[p]) (ContinuousLinearMap.id ℚ_[p] ℚ_[p])
    (fun x : ℚ_[p] ↦ ‖x‖) (fun x ↦ norm_nonneg x)
    (θ := 1 / 2) (M := 1) (M₁ := 1) (M₂ := 1) (A := 0) (ε₀ := 0) (γ := 0)
    (by norm_num) (by norm_num) zero_le_one zero_le_one zero_le_one
    (fun x ↦ by
      rcases eq_or_ne x 0 with rfl | hx
      · simp
      · rw [one_mul, ← Real.rpow_add (norm_pos_iff.mpr hx),
          show (1 : ℝ) - 1 / 2 + 1 / 2 = 1 by norm_num, Real.rpow_one]
        exact le_rfl)
    (fun k ↦ by simpa using hid k)
    (fun k x ↦ by
      simpa using (le_ringOpNorm _ x).trans (mul_le_mul_of_nonneg_right (hid k) (norm_nonneg x)))
    (by norm_num)
  exact ⟨Φ, hΦ⟩

end Witnesses

end ContinuousLinearMap
