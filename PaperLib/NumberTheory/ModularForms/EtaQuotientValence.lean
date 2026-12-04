/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.ModularForms.CuspValence
public import PaperLib.NumberTheory.ModularForms.EtaQuotientCusp

import TauCeti.Analysis.Complex.UpperHalfPlane.Exp
import TauCeti.NumberTheory.ModularForms.Cusps.Basic

/-!
# Newman's Theorem and Ligozat's Cusp-Order Formula on $\Gamma_0(N)$

This module bridges `PaperLib.NumberTheory.ModularForms.EtaQuotient` and
`PaperLib.NumberTheory.ModularForms.EtaQuotientCusp` with the modular-function and cusp-order
valence API of `PaperLib.NumberTheory.ModularForms.Gamma0Cusps` and
`PaperLib.NumberTheory.ModularForms.CuspValence`. All results are proved unconditionally under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Rational-square discriminant equivalence**:
   `ModularForm.isSquare_etaQuotientDisc_zero_iff` and
   `ModularForm.isSquare_etaQuotientDisc_zero_of_exists_rat_sq` prove that for weight $0$,
   `IsSquare (etaQuotientDisc r N 0)` is equivalent to $\prod_{d \mid N} d^{r(d)} \in \mathbb{Q}^2$.
2. **Meromorphy at cusps and modularity on $\Gamma_0(N)$**:
   `ModularForm.meromorphicAt_cuspFunction_etaQuotient` establishes meromorphy of the cusp
   function of $\tau \mapsto \eta_{r,N}(\gamma \cdot \tau)$ in width $N$ from Ligozat's
   asymptotic norm estimate `tendsto_norm_etaQuotient_slash_SL` and Riemann's removable singularity
   theorem; `ModularForm.isModularFunctionOnGamma0_etaQuotient_of_isNewman` and
   `ModularForm.isModularFunctionOnGamma0_etaQuotient` deduce `IsModularFunctionOnGamma0 N
   (etaQuotient r N)` from Newman's conditions (`Newman 1959, Theorem 1`).
3. **Ligozat's cusp-order formula on $\Gamma_0(N)$**:
   `ModularForm.invariantCuspOrder_etaQuotient_eq_ligozat` identifies `invariantCuspOrder
   (etaQuotient r N) a c` with `ligozatCuspOrder r N c.natAbs`, and
   `ModularForm.cuspOrderGamma0_etaQuotient_eq`,
   `ModularForm.cuspOrderGamma0_etaQuotient_of_modular`, and
   `ModularForm.cuspOrderGamma0_etaQuotient_of_newman` recover Ligozat's exact width-scaled formula
   (`Ligozat 1975, Prop. 3.2.8`) at every cusp $a / c$ with $c \mid N$.

## Main results

* `ModularForm.isSquare_etaQuotientDisc_zero_iff`,
  `ModularForm.isSquare_etaQuotientDisc_zero_of_exists_rat_sq`.
* `ModularForm.meromorphicAt_cuspFunction_etaQuotient`,
  `ModularForm.isModularFunctionOnGamma0_etaQuotient_of_isNewman`,
  `ModularForm.isModularFunctionOnGamma0_etaQuotient`.
* `ModularForm.invariantCuspOrder_etaQuotient_eq_ligozat`,
  `ModularForm.cuspOrderGamma0_etaQuotient_eq`,
  `ModularForm.cuspOrderGamma0_etaQuotient_of_modular`,
  `ModularForm.cuspOrderGamma0_etaQuotient_of_newman`.

## References

* M. Newman, *Construction and application of a class of modular functions (II)*, Proc. London
  Math. Soc. (3) **9** (1959), 373–387, doi:10.1112/plms/s3-9.3.373.
* G. Ligozat, *Courbes modulaires de genre 1*, Mém. Soc. Math. Fr. **43** (1975), 5–80,
  doi:10.24033/msmf.178.
* G. Köhler, *Eta Products and Theta Series Identities*, Springer, Berlin–Heidelberg, 2011,
  doi:10.1007/978-3-642-16152-0.
* R. A. Rankin, *Modular Forms and Functions*, Cambridge Univ. Press, Cambridge, 1977,
  doi:10.1017/cbo9780511566035.

## Tags

eta quotient, Newman's theorem, Ligozat cusp order, modular function, Gamma0(N)
-/

public section

open Complex Filter Matrix Matrix.SpecialLinearGroup Set Topology UpperHalfPlane
open TauCeti.UpperHalfPlane
open PaperLib.ModularForm
open scoped CongruenceSubgroup Manifold MatrixGroups ModularForm Real

namespace ModularForm

/-! ### 1. Weight-`0` Newman Discriminant and Rational Squares -/

private lemma rat_prod_divisors_eq_sq_mul_disc (r : ℕ → ℤ) (N : ℕ) :
    (∏ d ∈ N.divisors, (d : ℚ) ^ r d) =
      (∏ d ∈ N.divisors, (d : ℚ) ^ (r d / 2)) ^ 2 * (etaQuotientDisc r N 0 : ℚ) := by
  have hdisc : (etaQuotientDisc r N 0 : ℚ) =
      ∏ d ∈ N.divisors, ((if r d % 2 = 1 then (d : ℤ) else 1 : ℤ) : ℚ) := by
    rw [etaQuotientDisc_def]
    simp
  rw [hdisc, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun d hd ↦ ?_
  have hd_pos : 0 < d := Nat.pos_of_mem_divisors hd
  have hd_ne : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos.ne'
  have hmod_cases : r d % 2 = 0 ∨ r d % 2 = 1 := by omega
  rcases hmod_cases with hmod | hmod
  · have hr : r d = 2 * (r d / 2) := by omega
    rw [hmod]
    simp only [show (0 : ℤ) ≠ 1 by decide, ↓reduceIte, Int.cast_one, mul_one]
    conv_lhs => rw [hr, mul_comm (2 : ℤ), _root_.zpow_mul, zpow_two, ← sq]
  · have hr : r d = 2 * (r d / 2) + 1 := by omega
    rw [hmod]
    simp only [↓reduceIte, Int.cast_natCast]
    conv_lhs =>
      rw [hr, zpow_add₀ hd_ne, zpow_one, mul_comm (2 : ℤ), _root_.zpow_mul, zpow_two, ← sq]

private lemma rat_prod_half_ne_zero (r : ℕ → ℤ) (N : ℕ) :
    (∏ d ∈ N.divisors, (d : ℚ) ^ (r d / 2)) ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun _ hd ↦
    zpow_ne_zero _ (Nat.cast_ne_zero.mpr (Nat.pos_of_mem_divisors hd).ne')

/-- For weight $0$, `etaQuotientDisc r N 0` is a square in `ℤ` if and only if
`∏ d ∈ N.divisors, (d : ℚ) ^ r d` is the square of a rational number. -/
theorem isSquare_etaQuotientDisc_zero_iff (r : ℕ → ℤ) (N : ℕ) :
    IsSquare (etaQuotientDisc r N 0) ↔ ∃ q : ℚ, ∏ d ∈ N.divisors, (d : ℚ) ^ r d = q ^ 2 := by
  rw [rat_prod_divisors_eq_sq_mul_disc]
  set P : ℚ := ∏ d ∈ N.divisors, (d : ℚ) ^ (r d / 2)
  have hP : P ≠ 0 := rat_prod_half_ne_zero r N
  constructor
  · rintro ⟨z, hz⟩
    refine ⟨P * (z : ℚ), ?_⟩
    rw [hz, Int.cast_mul]
    ring
  · rintro ⟨q, hq⟩
    refine Rat.isSquare_intCast_iff.mp ⟨q / P, ?_⟩
    rw [← sq, div_pow]
    field_simp [hP]
    linarith [hq]

/-- Sufficient rational-square condition for `IsSquare (etaQuotientDisc r N 0)`. -/
theorem isSquare_etaQuotientDisc_zero_of_exists_rat_sq {r : ℕ → ℤ} {N : ℕ}
    (h : ∃ q : ℚ, ∏ d ∈ N.divisors, (d : ℚ) ^ r d = q ^ 2) :
    IsSquare (etaQuotientDisc r N 0) :=
  (isSquare_etaQuotientDisc_zero_iff r N).mpr h

/-! ### 2. Cusp Periodicity, Meromorphy, and Newman Modularity on $\Gamma_0(N)$ -/

private lemma mdiff_smul_sl2z (γ : SL(2, ℤ)) : MDiff (fun τ : ℍ ↦ γ • τ) :=
  UpperHalfPlane.mdifferentiable_smul (det_pos_of_mem_slGL ⟨γ, rfl⟩)

private lemma vadd_int_eq_T_zpow (k : ℤ) (τ : ℍ) :
    ((k : ℝ) +ᵥ τ) = (ModularGroup.T ^ k) • τ := by
  rw [← TauCeti.Matrix.GeneralLinearGroup.upperRightHom_smul (k : ℝ) τ,
    ← TauCeti.ModularGroup.mapGL_T_zpow_eq_upperRightHom (S := ℝ) k]
  rfl

private lemma sl2z_mul_T_pow_mul_inv_mem_gamma0 (N : ℕ) (γ : SL(2, ℤ)) :
    γ * ModularGroup.T ^ (N : ℤ) * γ⁻¹ ∈ CongruenceSubgroup.Gamma0 N := by
  rw [CongruenceSubgroup.Gamma0_mem, ZMod.intCast_zmod_eq_zero_iff_dvd]
  have h10 : (γ * ModularGroup.T ^ (N : ℤ) * γ⁻¹) 1 0 = -(γ 1 0) ^ 2 * (N : ℤ) := by
    have hT := ModularGroup.coe_T_zpow (N : ℤ)
    simp [Matrix.mul_apply, Fin.sum_univ_two, SpecialLinearGroup.SL2_inv_expl,
      -ModularGroup.coe_T, -zpow_natCast, hT]
    ring
  rw [h10]
  exact dvd_mul_left (N : ℤ) _

private lemma periodic_etaQuotient_comp_smul {r : ℕ → ℤ} {N : ℕ}
    (hinv : ∀ g ∈ CongruenceSubgroup.Gamma0 N, ∀ τ : ℍ,
      etaQuotient r N (g • τ) = etaQuotient r N τ)
    (γ : SL(2, ℤ)) :
    Function.Periodic
      ((fun τ : ℍ ↦ etaQuotient r N (γ • τ)) ∘ UpperHalfPlane.ofComplex) (N : ℝ) := by
  refine UpperHalfPlane.periodic_comp_ofComplex fun τ ↦ ?_
  rw [← Int.cast_natCast, vadd_int_eq_T_zpow, ← mul_smul,
    (by group : γ * ModularGroup.T ^ (N : ℤ) =
      (γ * ModularGroup.T ^ (N : ℤ) * γ⁻¹) * γ),
    mul_smul]
  exact hinv _ (sl2z_mul_T_pow_mul_inv_mem_gamma0 N γ) (γ • τ)

private lemma etaQuotient_slash_zero_eq (r : ℕ → ℤ) (N : ℕ) (γ : SL(2, ℤ)) (τ : ℍ) :
    (etaQuotient r N ∣[(0 : ℤ)] γ) τ = etaQuotient r N (γ • τ) := by
  rw [ModularForm.SL_slash_apply, neg_zero, zpow_zero, mul_one]

private lemma isBigO_qParam_pow_mul_atImInfty {f : ℍ → ℂ} {N k₀ : ℕ} {L : ℚ} {C : ℝ}
    (hN_pos : (0 : ℝ) < N) (hC : 0 ≤ C) (hk₀ : -(N : ℝ) * (L : ℝ) ≤ k₀)
    (htend : Tendsto (fun τ : ℍ ↦ ‖f τ‖ / Real.exp (-2 * π * (L : ℝ) * τ.im))
      atImInfty (𝓝 C)) :
    (fun τ : ℍ ↦ Function.Periodic.qParam (N : ℝ) τ ^ k₀ * f τ) =O[atImInfty] (1 : ℍ → ℝ) := by
  have hev : ∀ᶠ τ : ℍ in atImInfty,
      ‖f τ‖ / Real.exp (-2 * π * (L : ℝ) * τ.im) ≤ C + 1 :=
    htend.eventually (Iic_mem_nhds (lt_add_one C))
  refine Asymptotics.IsBigO.of_bound (C + 1) ?_
  filter_upwards [hev] with τ hτ
  have hf_le : ‖f τ‖ ≤ (C + 1) * Real.exp (-2 * π * (L : ℝ) * τ.im) :=
    (div_le_iff₀ (Real.exp_pos _)).mp hτ
  have hq_norm : ‖Function.Periodic.qParam (N : ℝ) τ ^ k₀‖ =
      Real.exp (-2 * π * ((k₀ : ℝ) / (N : ℝ)) * τ.im) := by
    rw [norm_pow, Function.Periodic.norm_qParam, UpperHalfPlane.coe_im,
      ← Real.rpow_natCast, ← Real.exp_mul]
    congr 1
    ring
  have hexp_le_one : Real.exp (-2 * π * ((k₀ : ℝ) / (N : ℝ) + (L : ℝ)) * τ.im) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    have hkL : 0 ≤ (k₀ : ℝ) / (N : ℝ) + (L : ℝ) := by
      rw [show (k₀ : ℝ) / (N : ℝ) + (L : ℝ) = ((k₀ : ℝ) + (N : ℝ) * (L : ℝ)) / (N : ℝ) by
        field_simp]
      exact div_nonneg (by linarith) hN_pos.le
    have hpos : 0 ≤ 2 * π * ((k₀ : ℝ) / (N : ℝ) + (L : ℝ)) * τ.im := by
      have : 0 ≤ τ.im := τ.im_pos.le
      positivity
    linarith
  simp only [Pi.one_apply, norm_one, mul_one]
  rw [norm_mul, hq_norm]
  calc
    Real.exp (-2 * π * ((k₀ : ℝ) / (N : ℝ)) * τ.im) * ‖f τ‖
        ≤ Real.exp (-2 * π * ((k₀ : ℝ) / (N : ℝ)) * τ.im) *
            ((C + 1) * Real.exp (-2 * π * (L : ℝ) * τ.im)) :=
          mul_le_mul_of_nonneg_left hf_le (Real.exp_pos _).le
    _ = (C + 1) * Real.exp (-2 * π * ((k₀ : ℝ) / (N : ℝ) + (L : ℝ)) * τ.im) := by
          rw [mul_left_comm, ← Real.exp_add]
          congr 2
          ring
    _ ≤ (C + 1) * 1 := mul_le_mul_of_nonneg_left hexp_le_one (by linarith)
    _ = C + 1 := mul_one _

/-- **Cusp meromorphy of a weight-`0` $\Gamma_0(N)$-invariant eta quotient**: if
$\sum_{d \mid N} r(d) = 0$ and `etaQuotient r N` is invariant under $\Gamma_0(N)$, then for
every $\gamma \in \mathrm{SL}_2(\mathbb{Z})$, the width-$N$ cusp function of
$\tau \mapsto \eta_{r,N}(\gamma \cdot \tau)$ is meromorphic at $0$. -/
theorem meromorphicAt_cuspFunction_etaQuotient {r : ℕ → ℤ} {N : ℕ} [NeZero N]
    (hsum : ∑ d ∈ N.divisors, r d = 0)
    (hinv : ∀ g ∈ CongruenceSubgroup.Gamma0 N, ∀ τ : ℍ,
      etaQuotient r N (g • τ) = etaQuotient r N τ)
    (γ : SL(2, ℤ)) :
    MeromorphicAt
      (UpperHalfPlane.cuspFunction (N : ℝ) (fun τ : ℍ ↦ etaQuotient r N (γ • τ))) 0 := by
  -- Step 1: Establish N-periodicity and holomorphy of `F(τ) = q_N(τ)^k₀ * η_{r,N}(γ • τ)`.
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  have hsum' : ∑ d ∈ N.divisors, r d = 2 * (0 : ℤ) := by rw [hsum, mul_zero]
  obtain ⟨C, hC_pos, htend⟩ := tendsto_norm_etaQuotient_slash_SL hsum' γ
  set L : ℚ := ligozatCuspOrder r N (γ 1 0).natAbs
  obtain ⟨k₀, hk₀⟩ := exists_nat_ge (-(N : ℝ) * (L : ℝ))
  let f : ℍ → ℂ := fun τ ↦ etaQuotient r N (γ • τ)
  let F : ℍ → ℂ := fun τ ↦ Function.Periodic.qParam (N : ℝ) τ ^ k₀ * f τ
  have hf_per : Function.Periodic (f ∘ UpperHalfPlane.ofComplex) (N : ℝ) :=
    periodic_etaQuotient_comp_smul hinv γ
  have hF_per : Function.Periodic (F ∘ UpperHalfPlane.ofComplex) (N : ℝ) := by
    intro z
    have hq_per := TauCeti.UpperHalfPlane.periodic_qParam_comp_ofComplex (h := (N : ℝ)) z
    have hf_z := hf_per z
    simp only [Function.comp_apply, F, f] at hq_per hf_z ⊢
    rw [hq_per, hf_z]
  have hF_mdiff : MDiff F := by
    have hq_mdiff : MDiff (fun τ : ℍ ↦ Function.Periodic.qParam (N : ℝ) τ ^ k₀) := by
      have heq : (fun τ : ℍ ↦ Function.Periodic.qParam (N : ℝ) τ ^ k₀) =
          fun τ : ℍ ↦ cexp ((k₀ : ℂ) * (2 * π * Complex.I * (τ : ℂ) / (N : ℝ))) := by
        ext τ
        simp [Function.Periodic.qParam, ← Complex.exp_nat_mul]
      rw [heq]
      exact (by fun_prop : Differentiable ℂ (fun z : ℂ ↦
        cexp ((k₀ : ℂ) * (2 * π * Complex.I * z / (N : ℝ))))).mdifferentiable.comp
        UpperHalfPlane.mdifferentiable_coe
    exact hq_mdiff.mul ((etaQuotient_mdifferentiable r N).comp (mdiff_smul_sl2z γ))
  -- Step 2: Bound `F = O(1)` at `i∞` via Ligozat's estimate to get analyticity at `q_N = 0`.
  have htend' : Tendsto (fun τ : ℍ ↦ ‖f τ‖ / Real.exp (-2 * π * (L : ℝ) * τ.im))
      atImInfty (𝓝 C) :=
    htend.congr fun τ ↦ by rw [etaQuotient_slash_zero_eq]
  have hF_isBigO : F =O[atImInfty] (1 : ℍ → ℝ) :=
    isBigO_qParam_pow_mul_atImInfty hN_pos hC_pos.le hk₀ htend'
  have hF_an : AnalyticAt ℂ (UpperHalfPlane.cuspFunction (N : ℝ) F) 0 :=
    UpperHalfPlane.analyticAt_cuspFunction_zero hN_pos hF_per hF_mdiff hF_isBigO
  -- Step 3: Divide by `q_N^k₀` on `𝓝[≠] 0` to conclude meromorphy of `cuspFunction N f`.
  have hrel : UpperHalfPlane.cuspFunction (N : ℝ) f =ᶠ[𝓝[≠] 0]
      fun q : ℂ ↦ q ^ (-(k₀ : ℤ)) * UpperHalfPlane.cuspFunction (N : ℝ) F q := by
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℂ) one_pos)] with q hq hqn
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at hq
    rw [TauCeti.UpperHalfPlane.cuspFunction_of_ne_zero hq,
      TauCeti.UpperHalfPlane.cuspFunction_of_ne_zero hq,
      UpperHalfPlane.ofComplex_apply_of_im_pos
        (Function.Periodic.im_invQParam_pos_of_norm_lt_one hN_pos (mem_ball_zero_iff.mp hqn) hq)]
    simp only [F]
    rw [Function.Periodic.qParam_right_inv hN_pos.ne' hq, ← zpow_natCast, ← mul_assoc,
      ← zpow_add₀ hq, neg_add_cancel, zpow_zero, one_mul]
  exact ((analyticAt_id.meromorphicAt.zpow (-(k₀ : ℤ))).mul hF_an.meromorphicAt).congr hrel.symm

/-- **Newman's modularity criterion (`IsModularFunctionOnGamma0`)** from `IsNewmanEtaQuotient`
and `IsSquare (etaQuotientDisc r N 0)`. -/
theorem isModularFunctionOnGamma0_etaQuotient_of_isNewman {r : ℕ → ℤ} {N : ℕ} [NeZero N]
    (hN : IsNewmanEtaQuotient r N 0) (hsq : IsSquare (etaQuotientDisc r N 0)) :
    IsModularFunctionOnGamma0 N (etaQuotient r N) := by
  have hinv : ∀ γ ∈ CongruenceSubgroup.Gamma0 N, ∀ τ : ℍ,
      etaQuotient r N (γ • τ) = etaQuotient r N τ := by
    intro γ hγ τ
    have hslash := congrFun (etaQuotient_slash_Gamma0_of_isSquare hN hsq hγ) τ
    rwa [etaQuotient_slash_zero_eq] at hslash
  have hsum : ∑ d ∈ N.divisors, r d = 0 := by simpa using hN.sum_eq
  exact ⟨hinv, fun γ ↦ ⟨N, NeZero.pos N, meromorphicAt_cuspFunction_etaQuotient hsum hinv γ⟩⟩

/-- **Newman's Theorem as a meromorphic modular function criterion on $\Gamma_0(N)$**:
if $N \ge 1$, $\sum_{d \mid N} r(d) = 0$, $24 \mid \sum_{d \mid N} d\,r(d)$,
$24 \mid \sum_{d \mid N} (N/d)\,r(d)$, and $\prod_{d \mid N} d^{r(d)}$ is a rational square, then
`etaQuotient r N` is a meromorphic modular function on $\Gamma_0(N)$. -/
theorem isModularFunctionOnGamma0_etaQuotient {r : ℕ → ℤ} {N : ℕ} [NeZero N]
    (hsum : ∑ d ∈ N.divisors, r d = 0)
    (hdvd1 : (24 : ℤ) ∣ ∑ d ∈ N.divisors, (d : ℤ) * r d)
    (hdvd2 : (24 : ℤ) ∣ ∑ d ∈ N.divisors, ((N / d : ℕ) : ℤ) * r d)
    (hsq : ∃ q : ℚ, ∏ d ∈ N.divisors, (d : ℚ) ^ r d = q ^ 2) :
    IsModularFunctionOnGamma0 N (etaQuotient r N) :=
  isModularFunctionOnGamma0_etaQuotient_of_isNewman
    ⟨NeZero.ne N, by simpa using hsum, hdvd1, hdvd2⟩
    (isSquare_etaQuotientDisc_zero_of_exists_rat_sq hsq)

/-! ### 3. Ligozat's Cusp-Order Formula on $\Gamma_0(N)$ -/

private lemma tendsto_qParam_atImInfty_nhdsNE {h : ℝ} (hh : 0 < h) :
    Tendsto (fun τ : ℍ ↦ Function.Periodic.qParam h τ) atImInfty (𝓝[≠] 0) :=
  tendsto_nhdsWithin_iff.mpr
    ⟨UpperHalfPlane.qParam_tendsto_atImInfty hh,
      Eventually.of_forall fun _ ↦ Function.Periodic.qParam_ne_zero _⟩

private lemma laurentQExpansion_ne_zero_of_forall_ne_zero {n : ℕ} (hn : 0 < n) {f : ℍ → ℂ}
    (hf_per : Function.Periodic (f ∘ UpperHalfPlane.ofComplex) (n : ℝ))
    (hf_mer : MeromorphicAt (UpperHalfPlane.cuspFunction (n : ℝ) f) 0)
    (hf_ne : ∀ τ : ℍ, f τ ≠ 0) :
    laurentQExpansion (n : ℝ) f ≠ 0 := by
  intro h0
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hev : ∀ᶠ τ : ℍ in atImInfty, f τ = 0 := by
    filter_upwards [(tendsto_qParam_atImInfty_nhdsNE hn_pos).eventually
      ((laurentQExpansion_eq_zero_iff hf_mer).mp h0)] with τ hτ
    rwa [eq_cuspFunction τ hn_pos.ne' hf_per] at hτ
  obtain ⟨τ, hτ⟩ := hev.exists
  exact hf_ne τ hτ

private lemma eq_zero_of_tendsto_exp_atImInfty {α M : ℝ} (hM : 0 < M)
    (htend : Tendsto (fun τ : ℍ ↦ Real.exp (α * τ.im)) atImInfty (𝓝 M)) : α = 0 := by
  have him : Tendsto (fun τ : ℍ ↦ τ.im) atImInfty atTop := Filter.tendsto_comap
  rcases lt_trichotomy α 0 with hlt | rfl | hgt
  · have hexp : Tendsto (fun τ : ℍ ↦ Real.exp (α * τ.im)) atImInfty (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (him.const_mul_atTop_of_neg hlt)
    exact absurd (tendsto_nhds_unique htend hexp) hM.ne'
  · rfl
  · have hexp : Tendsto (fun τ : ℍ ↦ Real.exp (α * τ.im)) atImInfty atTop :=
      Real.tendsto_exp_atTop.comp (him.const_mul_atTop hgt)
    have hev1 : ∀ᶠ τ : ℍ in atImInfty, M + 1 < Real.exp (α * τ.im) :=
      hexp.eventually (Filter.eventually_gt_atTop (M + 1))
    have hev2 : ∀ᶠ τ : ℍ in atImInfty, Real.exp (α * τ.im) < M + 1 :=
      htend.eventually (Iio_mem_nhds (lt_add_one M))
    obtain ⟨τ, h1, h2⟩ := (hev1.and hev2).exists
    linarith

/-- **Ligozat invariant cusp-order identification**: for a weight-$0$ $\Gamma_0(N)$-invariant eta
quotient `etaQuotient r N`, `invariantCuspOrder (etaQuotient r N) a c` equals
`ligozatCuspOrder r N c.natAbs` for every coprime pair `(a, c)`. -/
theorem invariantCuspOrder_etaQuotient_eq_ligozat {r : ℕ → ℤ} {N : ℕ} [NeZero N]
    (hsum : ∑ d ∈ N.divisors, r d = 0)
    (hinv : ∀ g ∈ CongruenceSubgroup.Gamma0 N, ∀ τ : ℍ,
      etaQuotient r N (g • τ) = etaQuotient r N τ)
    {a c : ℤ} (hac : Int.gcd a c = 1) :
    invariantCuspOrder (etaQuotient r N) a c = ligozatCuspOrder r N c.natAbs := by
  -- Step 1: Extract the finite Laurent order `n` of `f(τ) = η_{r,N}(γ • τ)` in width `N`.
  have hN_pos : 0 < N := NeZero.pos N
  have hNR_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN_pos
  let γ := sl2zOfCusp a c hac
  let f : ℍ → ℂ := fun τ ↦ etaQuotient r N (γ • τ)
  have hf_per : Function.Periodic (f ∘ UpperHalfPlane.ofComplex) (N : ℝ) :=
    periodic_etaQuotient_comp_smul hinv γ
  have hf_mer : MeromorphicAt (UpperHalfPlane.cuspFunction (N : ℝ) f) 0 :=
    meromorphicAt_cuspFunction_etaQuotient hsum hinv γ
  have hf_ne_zero : ∀ τ : ℍ, f τ ≠ 0 := fun τ ↦ etaQuotient_ne_zero r N (γ • τ)
  have hord_ne_top : (laurentQExpansion (N : ℝ) f).orderTop ≠ ⊤ := by
    rw [ne_eq, HahnSeries.orderTop_eq_top]
    exact laurentQExpansion_ne_zero_of_forall_ne_zero hN_pos hf_per hf_mer hf_ne_zero
  let n : ℤ := ((laurentQExpansion (N : ℝ) f).orderTop).untop₀
  have hmero_ord :
      meromorphicOrderAt (UpperHalfPlane.cuspFunction (N : ℝ) f) 0 = (n : WithTop ℤ) := by
    rw [← orderTop_laurentQExpansion hf_mer]
    exact (WithTop.coe_untop₀_of_ne_top hord_ne_top).symm
  obtain ⟨ψ, hψ_an, hψ0, hψ_eq⟩ := (meromorphicOrderAt_eq_int_iff hf_mer).mp hmero_ord
  -- Step 2: Compare Laurent-order decay at `n / N` against Ligozat's norm asymptotic.
  have hψ_tend : Tendsto (fun τ : ℍ ↦ f τ / Function.Periodic.qParam (N : ℝ) τ ^ n)
      atImInfty (𝓝 (ψ 0)) := by
    have ht1 : Tendsto (fun τ : ℍ ↦ ψ (Function.Periodic.qParam (N : ℝ) τ)) atImInfty (𝓝 (ψ 0)) :=
      hψ_an.continuousAt.tendsto.comp (UpperHalfPlane.qParam_tendsto_atImInfty hNR_pos)
    refine ht1.congr' ?_
    filter_upwards [(tendsto_qParam_atImInfty_nhdsNE hNR_pos).eventually hψ_eq] with τ hτ
    have hq_ne : Function.Periodic.qParam (N : ℝ) τ ≠ 0 := Function.Periodic.qParam_ne_zero _
    have hcusp : f τ = UpperHalfPlane.cuspFunction (N : ℝ) f (Function.Periodic.qParam (N : ℝ) τ) :=
      (eq_cuspFunction τ hNR_pos.ne' hf_per).symm
    rw [hcusp, hτ, sub_zero, smul_eq_mul, mul_comm, mul_div_cancel_right₀ _ (zpow_ne_zero n hq_ne)]
  have hnorm1 : Tendsto
      (fun τ : ℍ ↦ ‖f τ‖ / Real.exp (-2 * π * ((n : ℝ) / (N : ℝ)) * τ.im))
      atImInfty (𝓝 ‖ψ 0‖) := by
    refine hψ_tend.norm.congr fun τ ↦ ?_
    rw [norm_div, norm_zpow, Function.Periodic.norm_qParam, UpperHalfPlane.coe_im,
      ← Real.rpow_intCast, ← Real.exp_mul]
    congr 2
    ring
  have hsum' : ∑ d ∈ N.divisors, r d = 2 * (0 : ℤ) := by rw [hsum, mul_zero]
  obtain ⟨C, hC_pos, hnorm2⟩ := tendsto_norm_etaQuotient_slash_SL hsum' γ
  have hγ10 : (γ 1 0).natAbs = c.natAbs := by simp [γ]
  rw [hγ10] at hnorm2
  have hnorm2' : Tendsto
      (fun τ : ℍ ↦ ‖f τ‖ / Real.exp (-2 * π * (ligozatCuspOrder r N c.natAbs : ℝ) * τ.im))
      atImInfty (𝓝 C) :=
    hnorm2.congr fun τ ↦ by rw [etaQuotient_slash_zero_eq]
  -- Step 3: Force `n / N = ligozatCuspOrder r N c.natAbs` from the ratio of exponentials.
  have hdiv_tend : Tendsto
      (fun τ : ℍ ↦ Real.exp (2 * π * ((n : ℝ) / (N : ℝ) -
        (ligozatCuspOrder r N c.natAbs : ℝ)) * τ.im))
      atImInfty (𝓝 (‖ψ 0‖ / C)) := by
    refine (hnorm1.div hnorm2' hC_pos.ne').congr fun τ ↦ ?_
    have hf_norm_ne : ‖f τ‖ ≠ 0 := norm_ne_zero_iff.mpr (hf_ne_zero τ)
    calc
      (‖f τ‖ / Real.exp (-2 * π * ((n : ℝ) / (N : ℝ)) * τ.im)) /
          (‖f τ‖ / Real.exp (-2 * π * (ligozatCuspOrder r N c.natAbs : ℝ) * τ.im))
        = Real.exp (-2 * π * (ligozatCuspOrder r N c.natAbs : ℝ) * τ.im) /
            Real.exp (-2 * π * ((n : ℝ) / (N : ℝ)) * τ.im) := by
          field_simp
      _ = Real.exp (2 * π * ((n : ℝ) / (N : ℝ) -
            (ligozatCuspOrder r N c.natAbs : ℝ)) * τ.im) := by
          rw [← Real.exp_sub]
          congr 1
          ring
  have hα0 : 2 * π * ((n : ℝ) / (N : ℝ) - (ligozatCuspOrder r N c.natAbs : ℝ)) = 0 :=
    eq_zero_of_tendsto_exp_atImInfty (div_pos (norm_pos_iff.mpr hψ0) hC_pos) hdiv_tend
  have hrat_real : (((n : ℚ) / (N : ℚ) : ℚ) : ℝ) = (ligozatCuspOrder r N c.natAbs : ℝ) := by
    have hdiff0 : (n : ℝ) / (N : ℝ) - (ligozatCuspOrder r N c.natAbs : ℝ) = 0 :=
      (mul_eq_zero.mp hα0).resolve_left (by positivity)
    rw [Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast]
    linarith
  rw [invariantCuspOrder_eq_div_of_periodic hac hN_pos hf_per hf_mer]
  exact Rat.cast_injective (α := ℝ) hrat_real

/-- **Width-scaled Ligozat cusp order on $\Gamma_0(N)$**: for any $\Gamma_0(N)$-invariant
weight-$0$ eta quotient `etaQuotient r N`, `cuspOrderGamma0 N (etaQuotient r N) a c` equals
`gamma0CuspWidth N a c * ligozatCuspOrder r N c.natAbs`. -/
theorem cuspOrderGamma0_etaQuotient_eq {r : ℕ → ℤ} {N : ℕ} [NeZero N]
    (hsum : ∑ d ∈ N.divisors, r d = 0)
    (hmod : IsModularFunctionOnGamma0 N (etaQuotient r N))
    {a c : ℤ} (hac : Int.gcd a c = 1) :
    (cuspOrderGamma0 N (etaQuotient r N) a c : ℚ) =
      (gamma0CuspWidth N a c : ℚ) * ligozatCuspOrder r N c.natAbs := by
  rw [cuspOrderGamma0_eq_width_mul_invariantCuspOrder (etaQuotient_mdifferentiable r N) hmod hac,
    invariantCuspOrder_etaQuotient_eq_ligozat hsum hmod.1 hac]

/-- **Ligozat's cusp-order formula (`Prop. 3.2.8`) for a modular eta quotient on $\Gamma_0(N)$**:
if $N \ge 1$, $\sum_{d \mid N} r(d) = 0$, `IsModularFunctionOnGamma0 N (etaQuotient r N)`, $c > 0$,
$c \mid N$, and $\gcd(a, c) = 1$, then
$$\mathrm{Ord}_{\Gamma_0(N)}(\eta_{r,N}, a/c) = \frac{N}{24 c \gcd(c, N/c)}
  \sum_{\delta \mid N} \frac{\gcd(c, \delta)^2 r(\delta)}{\delta}.$$ -/
theorem cuspOrderGamma0_etaQuotient_of_modular {r : ℕ → ℤ} {N : ℕ} [NeZero N]
    (hsum : ∑ d ∈ N.divisors, r d = 0)
    (hmod : IsModularFunctionOnGamma0 N (etaQuotient r N))
    {a c : ℤ} (hac : Int.gcd a c = 1) (hc_pos : 0 < c) (hc_dvd : c.natAbs ∣ N) :
    (cuspOrderGamma0 N (etaQuotient r N) a c : ℚ) =
      ((N : ℚ) / (24 * (c : ℚ) * (Nat.gcd c.natAbs (N / c.natAbs) : ℚ))) *
        ∑ δ ∈ N.divisors, ((Nat.gcd c.natAbs δ : ℚ) ^ 2 * (r δ : ℚ) / (δ : ℚ)) := by
  rw [cuspOrderGamma0_etaQuotient_eq hsum hmod hac, ligozatCuspOrder_def]
  have hw : (gamma0CuspWidth N a c : ℚ) =
      (N : ℚ) / ((c : ℚ) * (Nat.gcd c.natAbs (N / c.natAbs) : ℚ)) := by
    have hcdvd : c.natAbs * Nat.gcd c.natAbs (N / c.natAbs) ∣ N :=
      (Nat.mul_dvd_mul_left _ (Nat.gcd_dvd_right _ _)).trans (Nat.mul_div_cancel' hc_dvd).dvd
    have hwa : gamma0CuspWidth N a c = gamma0CuspWidth N 1 (c.natAbs : ℤ) := by
      simp only [gamma0CuspWidth_def, Int.natAbs_natCast]
    have hw_eq : gamma0CuspWidth N a c = N / (c.natAbs * Nat.gcd c.natAbs (N / c.natAbs)) := by
      rw [hwa]
      exact gamma0CuspWidth_eq_of_dvd hc_dvd
    have hc_eq : (c.natAbs : ℚ) = (c : ℚ) := by
      have h : ((c.natAbs : ℤ) : ℚ) = (c : ℚ) := congrArg Int.cast (Int.natAbs_of_nonneg hc_pos.le)
      simpa using h
    rw [hw_eq, Nat.cast_div hcdvd (by positivity), Nat.cast_mul, hc_eq]
  rw [hw, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun δ _ ↦ ?_
  rw [Nat.gcd_comm δ c.natAbs]
  ring

/-- **Ligozat's cusp-order formula for a Newman eta quotient on $\Gamma_0(N)$**:
combines Newman's four conditions on `(r, N)` with Ligozat's formula at any cusp `a / c` with
`0 < c`, `c.natAbs ∣ N`, and `Int.gcd a c = 1`. -/
theorem cuspOrderGamma0_etaQuotient_of_newman {r : ℕ → ℤ} {N : ℕ} [NeZero N]
    (hsum : ∑ d ∈ N.divisors, r d = 0)
    (hdvd1 : (24 : ℤ) ∣ ∑ d ∈ N.divisors, (d : ℤ) * r d)
    (hdvd2 : (24 : ℤ) ∣ ∑ d ∈ N.divisors, ((N / d : ℕ) : ℤ) * r d)
    (hsq : ∃ q : ℚ, ∏ d ∈ N.divisors, (d : ℚ) ^ r d = q ^ 2)
    {a c : ℤ} (hac : Int.gcd a c = 1) (hc_pos : 0 < c) (hc_dvd : c.natAbs ∣ N) :
    (cuspOrderGamma0 N (etaQuotient r N) a c : ℚ) =
      ((N : ℚ) / (24 * (c : ℚ) * (Nat.gcd c.natAbs (N / c.natAbs) : ℚ))) *
        ∑ δ ∈ N.divisors, ((Nat.gcd c.natAbs δ : ℚ) ^ 2 * (r δ : ℚ) / (δ : ℚ)) :=
  cuspOrderGamma0_etaQuotient_of_modular hsum
    (isModularFunctionOnGamma0_etaQuotient hsum hdvd1 hdvd2 hsq) hac hc_pos hc_dvd

end ModularForm
