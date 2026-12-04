/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.CStarAlgebra.QuantumSpin.MatrixExpDuhamel
public import PaperLib.Analysis.CStarAlgebra.QuantumSpin.SltAlgebra
public import PaperLib.Analysis.CStarAlgebra.QuantumSpin.StretchedLiebRobinson
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import TauCeti.Analysis.CStarAlgebra.QuantumSpin.Interaction

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Normed.Algebra.MatrixExponential

/-!
# Adiabatic Switching Calculus, Time-Rescaling Duhamel Bounds, and Response Taylor Truncation

This module develops three analytic ingredients for adiabatic switching and non-equilibrium
almost-stationary state (NEASS) response theory in quantum spin systems under standard Lean axioms:

1. **Switching-function derivative calculus**: differentiability and boundary vanishing of
   iterated derivatives for `C^k` switching functions supported away from `(-∞, -1]` and constant
   on `[0, ∞)`.
2. **Time-rescaling and adiabatic Duhamel trace bounds**: rescaling identities for time-dependent
   unitary propagators and Heisenberg evolutions, right-endpoint differentiation formulas, and a
   Duhamel trace estimate comparing the adiabatic evolution against a dressed ground-state
   projection.
3. **Taylor expansion vs. NEASS response truncation**: uniform operator- and trace-norm remainder
   estimates comparing unitary exponential conjugation `exp (i S_N) ρ₀ exp (-i S_N)` against its
   truncated response polynomial on graphs of polynomial volume growth.

## Main results

* `PaperLib.QuantumSpin.hasDerivAt_iteratedDeriv_of_lt`,
  `PaperLib.QuantumSpin.iteratedDeriv_eq_zero_of_le_neg_one`,
  `PaperLib.QuantumSpin.iteratedDeriv_eq_zero_of_nonneg`: derivative step and boundary vanishing
  for `C^k` switching functions.
* `PaperLib.QuantumSpin.timeDepUnitary_smul_eq_rescale`,
  `PaperLib.QuantumSpin.timeDepHeisenberg_smul_eq_rescale`,
  `PaperLib.QuantumSpin.hasDerivAt_timeDepUnitary_right`,
  `PaperLib.QuantumSpin.hasDerivAt_timeDepUnitary_conjTranspose_right`: time-rescaling and
  right-endpoint ODE identities for `timeDepUnitary` and `timeDepHeisenberg`.
* `PaperLib.QuantumSpin.adiabatic_duhamel_trace_bound`: adiabatic Duhamel trace difference bound
  against the dressed ground-state projection.
* `PaperLib.QuantumSpin.norm_trace_exp_conj_sub_response_poly_le`: volume-independent remainder
  bound between exponential conjugation and the `n`-th order NEASS response polynomial.

## References

* J. Henheik and T. Wessel, *Response Theory for Locally Gapped Systems*,
  J. Stat. Phys. 193 (2026), no. 10, Article 151.
* S. Teufel, *Non-equilibrium almost-stationary states and linear response for gapped quantum
  systems*, Comm. Math. Phys. 373 (2020), 621–653.
* S. Bachmann, W. De Roeck, and M. Fraas, *The Adiabatic Theorem and Linear Response Theory for
  Extended Quantum Systems*, Comm. Math. Phys. 361 (2018), 997–1027.
-/

public section

noncomputable section

open Complex MeasureTheory NormedSpace QuantumSpin
open scoped Matrix Matrix.Norms.L2Operator Topology

namespace PaperLib.QuantumSpin

/-! ### 1. Switching-Function Derivative Calculus -/

section SwitchingCalculus

private lemma eq_zero_of_continuous_of_forall_lt {g : ℝ → ℝ} (hg : Continuous g) {a : ℝ}
    (h : ∀ t < a, g t = 0) : g a = 0 := by
  let q : ℕ → ℝ := fun n => a - ((n + 1 : ℕ) : ℝ)⁻¹
  have hq_lim : Filter.Tendsto q Filter.atTop (𝓝 a) := by
    simpa only [q, sub_zero] using
      (tendsto_const_nhds (x := a)).sub
        ((Filter.tendsto_add_atTop_iff_nat 1).mpr tendsto_inv_atTop_nhds_zero_nat)
  have hgq : ∀ n : ℕ, g (q n) = 0 := fun n => by
    apply h
    have hpos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ)⁻¹ := by positivity
    simp only [q]
    linarith
  have hlim : Filter.Tendsto (fun n => g (q n)) Filter.atTop (𝓝 (g a)) :=
    hg.continuousAt.tendsto.comp hq_lim
  simp only [hgq] at hlim
  exact tendsto_nhds_unique hlim tendsto_const_nhds

private lemma eq_zero_of_continuous_of_forall_gt {g : ℝ → ℝ} (hg : Continuous g) {a : ℝ}
    (h : ∀ t, a < t → g t = 0) : g a = 0 := by
  let q : ℕ → ℝ := fun n => a + ((n + 1 : ℕ) : ℝ)⁻¹
  have hq_lim : Filter.Tendsto q Filter.atTop (𝓝 a) := by
    simpa only [q, add_zero] using
      (tendsto_const_nhds (x := a)).add
        ((Filter.tendsto_add_atTop_iff_nat 1).mpr tendsto_inv_atTop_nhds_zero_nat)
  have hgq : ∀ n : ℕ, g (q n) = 0 := fun n => by
    apply h
    have hpos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ)⁻¹ := by positivity
    simp only [q]
    linarith
  have hlim : Filter.Tendsto (fun n => g (q n)) Filter.atTop (𝓝 (g a)) :=
    hg.continuousAt.tendsto.comp hq_lim
  simp only [hgq] at hlim
  exact tendsto_nhds_unique hlim tendsto_const_nhds

/-- For a `C^k` function `f : ℝ → ℝ` and `j < k`, the `j`-th iterated derivative has derivative
equal to the `(j + 1)`-st iterated derivative at every point `u`. -/
theorem hasDerivAt_iteratedDeriv_of_lt {f : ℝ → ℝ} {k j : ℕ} (hf : ContDiff ℝ k f)
    (hjk : j < k) (u : ℝ) :
    HasDerivAt (iteratedDeriv j f) (iteratedDeriv (j + 1) f u) u := by
  rw [iteratedDeriv_succ]
  exact (hf.differentiable_iteratedDeriv j (by exact_mod_cast hjk) u).hasDerivAt

/-- If `f : ℝ → ℝ` is `C^k` and vanishes on `(-∞, -1]`, then every iterated derivative of order
`j ≤ k` vanishes on `(-∞, -1]`. -/
theorem iteratedDeriv_eq_zero_of_le_neg_one {f : ℝ → ℝ} {k j : ℕ} (hf : ContDiff ℝ k f)
    (hjk : j ≤ k) (hf0 : ∀ t : ℝ, t ≤ -1 → f t = 0) {t : ℝ} (ht : t ≤ -1) :
    iteratedDeriv j f t = 0 := by
  have hlt : ∀ u : ℝ, u < -1 → iteratedDeriv j f u = 0 := fun u hu => by
    have hev : f =ᶠ[𝓝 u] (fun _ : ℝ => (0 : ℝ)) :=
      Filter.Eventually.mono (isOpen_Iio.mem_nhds hu) fun x hx => hf0 x hx.le
    rw [hev.iteratedDeriv_eq j, iteratedDeriv_fun_const_zero]
  rcases eq_or_lt_of_le ht with rfl | htu
  · exact eq_zero_of_continuous_of_forall_lt
      (hf.continuous_iteratedDeriv j (by exact_mod_cast hjk)) hlt
  · exact hlt t htu

/-- If `f : ℝ → ℝ` is `C^k` and equals `1` on `[0, ∞)`, then every iterated derivative of order
`1 ≤ j ≤ k` vanishes on `[0, ∞)`. -/
theorem iteratedDeriv_eq_zero_of_nonneg {f : ℝ → ℝ} {k j : ℕ} (hf : ContDiff ℝ k f)
    (hj : 1 ≤ j) (hjk : j ≤ k) (hf1 : ∀ t : ℝ, 0 ≤ t → f t = 1) {t : ℝ} (ht : 0 ≤ t) :
    iteratedDeriv j f t = 0 := by
  have hgt : ∀ u : ℝ, 0 < u → iteratedDeriv j f u = 0 := fun u hu => by
    have hev : f =ᶠ[𝓝 u] (fun _ : ℝ => (1 : ℝ)) :=
      Filter.Eventually.mono (isOpen_Ioi.mem_nhds hu) fun x hx => hf1 x hx.le
    rw [hev.iteratedDeriv_eq j, iteratedDeriv_const,
      ite_eq_right_iff.mpr (fun h0 => absurd h0 (Nat.ne_of_gt hj))]
  rcases eq_or_lt_of_le ht with rfl | htu
  · exact eq_zero_of_continuous_of_forall_gt
      (hf.continuous_iteratedDeriv j (by exact_mod_cast hjk)) hgt
  · exact hgt t htu

end SwitchingCalculus

/-! ### 2. Time-Rescaling and Adiabatic Duhamel Trace Bounds -/

section AdiabaticDuhamel

/-- Rescaling the Hamiltonian by `η⁻¹` corresponds to rescaling time endpoints by `η⁻¹` in
`timeDepUnitary`. -/
theorem timeDepUnitary_smul_eq_rescale {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H : ℝ → Matrix ι ι ℂ) (hH_cont : Continuous H) (hH_herm : ∀ u, (H u).IsHermitian)
    {η : ℝ} (hη : 0 < η) (t s : ℝ) :
    timeDepUnitary (fun u => (η⁻¹ : ℝ) • H u) t s =
      timeDepUnitary (fun r => H (η * r)) (t / η) (s / η) := by
  let _ : NormedAlgebra ℝ (Matrix ι ι ℂ) := Matrix.l2OpNormedAlgebraReal
  let H₁ : ℝ → Matrix ι ι ℂ := fun u => (η⁻¹ : ℝ) • H u
  let H₂ : ℝ → Matrix ι ι ℂ := fun r => H (η * r)
  have hH₁_cont : Continuous H₁ := hH_cont.const_smul η⁻¹
  have hH₁_herm : ∀ u, (H₁ u).IsHermitian := fun u =>
    (hH_herm u).smul (IsSelfAdjoint.all η⁻¹)
  have hH₂_cont : Continuous H₂ := hH_cont.comp (continuous_const.mul continuous_id)
  have hH₂_herm : ∀ r, (H₂ r).IsHermitian := fun r => hH_herm (η * r)
  let U₁ : ℝ → Matrix ι ι ℂ := fun r => timeDepUnitary H₁ r s
  let U₂ : ℝ → Matrix ι ι ℂ := fun r => timeDepUnitary H₂ (r / η) (s / η)
  let P : ℝ → Matrix ι ι ℂ := fun r => (U₂ r)ᴴ * U₁ r
  have hU₁_deriv : ∀ r, HasDerivAt U₁ (-(Complex.I • H₁ r) * U₁ r) r := fun r =>
    hasDerivAt_timeDepUnitary hH₁_cont s r
  have hU₂_adj_deriv : ∀ r, HasDerivAt (fun x => (U₂ x)ᴴ) ((U₂ r)ᴴ * (Complex.I • H₁ r)) r :=
    fun r => by
      have hdiv : HasDerivAt (fun x : ℝ => x / η) (1 / η) r := (hasDerivAt_id r).div_const η
      have hbase := hasDerivAt_timeDepUnitary_conjTranspose hH₂_cont hH₂_herm (s / η) (r / η)
      refine (hbase.scomp r hdiv).congr_deriv ?_
      have hHr : H₂ (r / η) = H r := by simp [H₂, mul_div_cancel₀ r hη.ne']
      rw [hHr, one_div]
      simp only [H₁, U₂, mul_smul_comm, smul_comm η⁻¹ Complex.I]
  have hP_deriv : ∀ r, HasDerivAt P 0 r := fun r => by
    refine ((hU₂_adj_deriv r).mul (hU₁_deriv r)).congr_deriv ?_
    simp only [Matrix.mul_assoc, Matrix.mul_neg, neg_mul, add_neg_cancel]
  have hconst := is_const_of_deriv_eq_zero (fun r => (hP_deriv r).differentiableAt)
    (fun r => (hP_deriv r).deriv) t s
  have hPs : P s = 1 := by
    simp [P, U₁, U₂, timeDepUnitary_self hH₁_cont hH₁_herm s,
      timeDepUnitary_self hH₂_cont hH₂_herm (s / η)]
  have hPt : (U₂ t)ᴴ * U₁ t = 1 := hconst.trans hPs
  have hUU : U₂ t * (U₂ t)ᴴ = 1 :=
    timeDepUnitary_mul_conjTranspose_self hH₂_cont hH₂_herm (t / η) (s / η)
  calc U₁ t = (U₂ t * (U₂ t)ᴴ) * U₁ t := by rw [hUU, Matrix.one_mul]
    _ = U₂ t * ((U₂ t)ᴴ * U₁ t) := by simp only [Matrix.mul_assoc]
    _ = U₂ t := by rw [hPt, Matrix.mul_one]

/-- Rescaling the Hamiltonian by `η⁻¹` corresponds to rescaling time endpoints by `η⁻¹` in
`timeDepHeisenberg`. -/
theorem timeDepHeisenberg_smul_eq_rescale {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H : ℝ → Matrix ι ι ℂ) (hH_cont : Continuous H) (hH_herm : ∀ u, (H u).IsHermitian)
    {η : ℝ} (hη : 0 < η) (t s : ℝ) (A : Matrix ι ι ℂ) :
    timeDepHeisenberg (fun u => (η⁻¹ : ℝ) • H u) t s A =
      timeDepHeisenberg (fun r => H (η * r)) (t / η) (s / η) A := by
  rw [timeDepHeisenberg_def, timeDepHeisenberg_def,
    timeDepUnitary_smul_eq_rescale H hH_cont hH_herm hη t s]

/-- Right-endpoint derivative formula for the time-dependent unitary propagator:
`∂_r U(t, r) = U(t, r) * (i • H(r))`. -/
theorem hasDerivAt_timeDepUnitary_right {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : ℝ → Matrix ι ι ℂ} (hH_cont : Continuous H) (hH_herm : ∀ u, (H u).IsHermitian)
    (t u : ℝ) :
    HasDerivAt (fun r => timeDepUnitary H t r)
      (timeDepUnitary H t u * (Complex.I • H u)) u := by
  simpa only [timeDepUnitary_conjTranspose] using
    hasDerivAt_timeDepUnitary_conjTranspose hH_cont hH_herm t u

/-- Right-endpoint derivative formula for the adjoint propagator:
`∂_r U(t, r)ᴴ = -(i • H(r)) * U(t, r)ᴴ`. -/
theorem hasDerivAt_timeDepUnitary_conjTranspose_right {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : ℝ → Matrix ι ι ℂ} (hH_cont : Continuous H) (hH_herm : ∀ u, (H u).IsHermitian)
    (t u : ℝ) :
    HasDerivAt (fun r => (timeDepUnitary H t r)ᴴ)
      (-(Complex.I • H u) * (timeDepUnitary H t u)ᴴ) u := by
  let _ : NormedAlgebra ℝ (Matrix ι ι ℂ) := Matrix.l2OpNormedAlgebraReal
  let ct : Matrix ι ι ℂ →L[ℝ] Matrix ι ι ℂ := LinearMap.mkContinuous
    { toFun := Matrix.conjTranspose, map_add' := Matrix.conjTranspose_add
      map_smul' := fun (r : ℝ) _ => by simp }
    1 fun X => by change ‖Xᴴ‖ ≤ 1 * ‖X‖; rw [one_mul, Matrix.l2_opNorm_conjTranspose]
  refine (ct.hasFDerivAt.comp_hasDerivAt u
    (hasDerivAt_timeDepUnitary_right hH_cont hH_herm t u)).congr_deriv ?_
  simp [ct, Matrix.conjTranspose_smul, (hH_herm u).eq]

private def traceLeftCLM {ι : Type*} [Fintype ι] [DecidableEq ι] (O : Matrix ι ι ℂ) :
    Matrix ι ι ℂ →L[ℝ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun X => (O * X).trace
      map_add' := fun X Y => by simp [Matrix.mul_add, Matrix.trace_add]
      map_smul' := fun (r : ℝ) X => by simp [Complex.real_smul] }
    ((Fintype.card ι : ℝ) * ‖O‖) fun X => by
      change ‖(O * X).trace‖ ≤ (Fintype.card ι : ℝ) * ‖O‖ * ‖X‖
      calc ‖(O * X).trace‖
          = ‖∑ i : ι, (O * X) i i‖ := rfl
        _ ≤ ∑ i : ι, ‖(O * X) i i‖ := norm_sum_le _ _
        _ ≤ ∑ _i : ι, ‖O * X‖ :=
            Finset.sum_le_sum fun i _ => Matrix.norm_apply_le_l2_opNorm (O * X) i i
        _ = (Fintype.card ι : ℝ) * ‖O * X‖ := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        _ ≤ (Fintype.card ι : ℝ) * (‖O‖ * ‖X‖) :=
            mul_le_mul_of_nonneg_left (Matrix.l2_opNorm_mul O X) (Nat.cast_nonneg _)
        _ = (Fintype.card ι : ℝ) * ‖O‖ * ‖X‖ := by ring

private lemma traceLeftCLM_apply {ι : Type*} [Fintype ι] [DecidableEq ι] (O X : Matrix ι ι ℂ) :
    traceLeftCLM O X = (O * X).trace := rfl

private lemma norm_exp_I_mul_hermitian_le_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (s : ℝ) :
    ‖NormedSpace.exp ((Complex.I * (s : ℂ)) • H)‖ ≤ 1 := by
  let A : Matrix ι ι ℂ := NormedSpace.exp ((Complex.I * (s : ℂ)) • H)
  have hAstar : Aᴴ = NormedSpace.exp (-((Complex.I * (s : ℂ)) • H)) := by
    dsimp [A]
    rw [← Matrix.exp_conjTranspose, Matrix.conjTranspose_smul, hH.eq, star_mul',
      Complex.star_def, Complex.conj_ofReal, Complex.conj_I, ← neg_smul]
    congr 1
    ring_nf
  have hsq : ‖A‖ * ‖A‖ ≤ 1 := by
    rw [← Matrix.l2_opNorm_conjTranspose_mul_self A, hAstar, Matrix.exp_neg_mul_exp]
    exact Matrix.l2_opNorm_one_le
  nlinarith [norm_nonneg A]

private lemma norm_exp_neg_I_mul_hermitian_le_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (s : ℝ) :
    ‖NormedSpace.exp ((-(s : ℂ) * Complex.I) • H)‖ ≤ 1 := by
  simpa [neg_mul, mul_comm] using norm_exp_I_mul_hermitian_le_one hH (-s)

private lemma continuous_exp_smul {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : ℝ → Matrix ι ι ℂ} (hS : Continuous S) (c : ℂ) :
    Continuous fun u => NormedSpace.exp (c • S u) := by
  let _ : NormedAlgebra ℝ (Matrix ι ι ℂ) := Matrix.l2OpNormedAlgebraReal
  let _ : NormedAlgebra ℚ (Matrix ι ι ℂ) := .restrictScalars ℚ ℝ _
  exact exp_continuous.comp (hS.const_smul c)

private lemma continuous_I_S {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S S' : ℝ → Matrix ι ι ℂ} (hS_cont : Continuous S) (hS'_cont : Continuous S') :
    Continuous fun u : ℝ =>
      ∫ τ in (0 : ℝ)..1,
        NormedSpace.exp (((-τ : ℂ) * Complex.I) • S u) * S' u *
          NormedSpace.exp (((τ : ℂ) * Complex.I) • S u) := by
  let _ : NormedAlgebra ℝ (Matrix ι ι ℂ) := Matrix.l2OpNormedAlgebraReal
  let _ : NormedAlgebra ℚ (Matrix ι ι ℂ) := .restrictScalars ℚ ℝ _
  have hjoint : Continuous (Function.uncurry fun u τ : ℝ =>
      NormedSpace.exp (((-τ : ℂ) * Complex.I) • S u) * S' u *
        NormedSpace.exp (((τ : ℂ) * Complex.I) • S u)) := by
    have h1 : Continuous fun p : ℝ × ℝ =>
        NormedSpace.exp (((-p.2 : ℂ) * Complex.I) • S p.1) :=
      exp_continuous.comp
        (((Complex.continuous_ofReal.comp continuous_snd).neg.mul continuous_const).smul
          (hS_cont.comp continuous_fst))
    have h2 : Continuous fun p : ℝ × ℝ =>
        NormedSpace.exp (((p.2 : ℂ) * Complex.I) • S p.1) :=
      exp_continuous.comp
        (((Complex.continuous_ofReal.comp continuous_snd).mul continuous_const).smul
          (hS_cont.comp continuous_fst))
    exact (h1.mul (hS'_cont.comp continuous_fst)).mul h2
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hjoint 0 1

private lemma hasDerivAt_adiabatic_conjugation {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] {H₀ V : Matrix ι ι ℂ} (hH₀ : H₀.IsHermitian) {ε η : ℝ} (hη : 0 < η)
    {f : ℝ → ℝ} {S S' : ℝ → Matrix ι ι ℂ} (hS_deriv : ∀ u, HasDerivAt S (S' u) u)
    (hH_s_cont : Continuous fun u => (η⁻¹ : ℝ) • (H₀ + (ε * f u) • V))
    (hH_s_herm : ∀ u, ((η⁻¹ : ℝ) • (H₀ + (ε * f u) • V)).IsHermitian) (t u : ℝ) :
    let H_base := fun u : ℝ => H₀ + (ε * f u) • V
    let H_s := fun u : ℝ => (η⁻¹ : ℝ) • H_base u
    let ρ₀ := spectralGroundProj hH₀
    HasDerivAt (fun r => timeDepUnitary H_s t r *
        (NormedSpace.exp (Complex.I • S r) * ρ₀ * NormedSpace.exp (-Complex.I • S r)) *
        (timeDepUnitary H_s t r)ᴴ)
      (((η⁻¹ : ℂ) * Complex.I) •
        (timeDepUnitary H_s t u * NormedSpace.exp (Complex.I • S u) *
          ((NormedSpace.exp (-Complex.I • S u) * H_base u * NormedSpace.exp (Complex.I • S u) +
            (η : ℂ) • ∫ τ in (0 : ℝ)..1,
              NormedSpace.exp (((-τ : ℂ) * Complex.I) • S u) * S' u *
                NormedSpace.exp (((τ : ℂ) * Complex.I) • S u)) * ρ₀ -
            ρ₀ *
              (NormedSpace.exp (-Complex.I • S u) * H_base u * NormedSpace.exp (Complex.I • S u) +
                (η : ℂ) • ∫ τ in (0 : ℝ)..1,
                  NormedSpace.exp (((-τ : ℂ) * Complex.I) • S u) * S' u *
                    NormedSpace.exp (((τ : ℂ) * Complex.I) • S u))) *
          NormedSpace.exp (-Complex.I • S u) * (timeDepUnitary H_s t u)ᴴ)) u := by
  intro H_base H_s ρ₀
  let _ : NormedAlgebra ℝ (Matrix ι ι ℂ) := Matrix.l2OpNormedAlgebraReal
  let U : ℝ → Matrix ι ι ℂ := fun r => timeDepUnitary H_s t r
  let Pfn : ℝ → Matrix ι ι ℂ := fun r =>
    NormedSpace.exp (Complex.I • S r) * ρ₀ * NormedSpace.exp (-Complex.I • S r)
  let I_S : Matrix ι ι ℂ := ∫ τ in (0 : ℝ)..1,
    NormedSpace.exp (((-τ : ℂ) * Complex.I) • S u) * S' u *
      NormedSpace.exp (((τ : ℂ) * Complex.I) • S u)
  have hU : HasDerivAt U (U u * (Complex.I • H_s u)) u :=
    hasDerivAt_timeDepUnitary_right hH_s_cont hH_s_herm t u
  have hUadj : HasDerivAt (fun r => (U r)ᴴ) (-(Complex.I • H_s u) * (U u)ᴴ) u :=
    hasDerivAt_timeDepUnitary_conjTranspose_right hH_s_cont hH_s_herm t u
  have hPfn : HasDerivAt Pfn (Complex.I • (NormedSpace.exp (Complex.I • S u) *
      (I_S * ρ₀ - ρ₀ * I_S) * NormedSpace.exp (-Complex.I • S u))) u :=
    hasDerivAt_exp_I_smul_conj (hS_deriv u) ρ₀
  refine (((hU.mul hPfn).mul hUadj)).congr_deriv ?_
  let E : Matrix ι ι ℂ := NormedSpace.exp (Complex.I • S u)
  let Einv : Matrix ι ι ℂ := NormedSpace.exp (-Complex.I • S u)
  have hEEinv : E * Einv = 1 := by
    dsimp only [E, Einv]
    rw [neg_smul]
    exact Matrix.exp_mul_exp_neg (Complex.I • S u)
  have hEinvE : Einv * E = 1 := by
    dsimp only [E, Einv]
    rw [neg_smul]
    exact Matrix.exp_neg_mul_exp (Complex.I • S u)
  have hHs_eq : H_s u = (η⁻¹ : ℂ) • H_base u := by
    dsimp only [H_s]
    rw [← Complex.coe_smul η⁻¹ (H_base u), Complex.ofReal_inv]
  have hηc : (η⁻¹ : ℂ) * (η : ℂ) = 1 := by
    rw [← Complex.ofReal_inv, ← Complex.ofReal_mul, inv_mul_cancel₀ hη.ne', Complex.ofReal_one]
  have hH_conj : H_base u = E * (Einv * H_base u * E) * Einv := by
    calc H_base u = 1 * H_base u * 1 := by rw [Matrix.one_mul, Matrix.mul_one]
      _ = (E * Einv) * H_base u * (E * Einv) := by rw [hEEinv]
      _ = E * (Einv * H_base u * E) * Einv := by simp only [Matrix.mul_assoc]
  have h1 : (Complex.I • H_s u) * Pfn u =
      ((η⁻¹ : ℂ) * Complex.I) • (E * ((Einv * H_base u * E) * ρ₀) * Einv) := by
    calc (Complex.I • H_s u) * Pfn u
        = ((η⁻¹ : ℂ) * Complex.I) • ((E * (Einv * H_base u * E) * Einv) * (E * ρ₀ * Einv)) := by
          rw [hHs_eq, smul_smul, mul_comm Complex.I (η⁻¹ : ℂ), Algebra.smul_mul_assoc]
          congr 1
          conv_lhs => rw [hH_conj]
      _ = ((η⁻¹ : ℂ) * Complex.I) • (E * ((Einv * H_base u * E) * (Einv * E) * ρ₀) * Einv) := by
          simp only [Matrix.mul_assoc]
      _ = ((η⁻¹ : ℂ) * Complex.I) • (E * ((Einv * H_base u * E) * ρ₀) * Einv) := by
          rw [hEinvE, Matrix.mul_one]
  have h3 : Pfn u * (-(Complex.I • H_s u)) =
      -(((η⁻¹ : ℂ) * Complex.I) • (E * (ρ₀ * (Einv * H_base u * E)) * Einv)) := by
    calc Pfn u * (-(Complex.I • H_s u))
        = -(((η⁻¹ : ℂ) * Complex.I) • ((E * ρ₀ * Einv) * (E * (Einv * H_base u * E) * Einv))) := by
          rw [hHs_eq, smul_smul, mul_comm Complex.I (η⁻¹ : ℂ), Matrix.mul_neg,
            Algebra.mul_smul_comm]
          congr 2
          conv_lhs => rw [hH_conj]
      _ = -(((η⁻¹ : ℂ) * Complex.I) • (E * (ρ₀ * (Einv * E) * (Einv * H_base u * E)) * Einv)) := by
          simp only [Matrix.mul_assoc]
      _ = -(((η⁻¹ : ℂ) * Complex.I) • (E * (ρ₀ * (Einv * H_base u * E)) * Einv)) := by
          rw [hEinvE, Matrix.mul_one]
  have h2 : Complex.I • (E * (I_S * ρ₀ - ρ₀ * I_S) * Einv) =
      ((η⁻¹ : ℂ) * Complex.I) • (E * (((η : ℂ) • I_S) * ρ₀ - ρ₀ * ((η : ℂ) • I_S)) * Einv) := by
    have hcoeff : ((η⁻¹ : ℂ) * Complex.I) * (η : ℂ) = Complex.I := by
      rw [mul_right_comm, hηc, one_mul]
    simp only [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, ← smul_sub, smul_smul, hcoeff]
  let K : Matrix ι ι ℂ := Einv * H_base u * E
  let R : Matrix ι ι ℂ := K + (η : ℂ) • I_S
  have hmid : (Complex.I • H_s u) * Pfn u +
      Complex.I • (E * (I_S * ρ₀ - ρ₀ * I_S) * Einv) + Pfn u * (-(Complex.I • H_s u)) =
      ((η⁻¹ : ℂ) * Complex.I) • (E * (R * ρ₀ - ρ₀ * R) * Einv) := by
    rw [h1, h2, h3, ← sub_eq_add_neg, ← smul_add, ← smul_sub]
    congr 1
    dsimp only [R, K]
    noncomm_ring
  calc (U u * (Complex.I • H_s u) * Pfn u +
        U u * (Complex.I • (E * (I_S * ρ₀ - ρ₀ * I_S) * Einv))) * (U u)ᴴ +
      U u * Pfn u * (-(Complex.I • H_s u) * (U u)ᴴ)
      = U u * ((Complex.I • H_s u) * Pfn u +
          Complex.I • (E * (I_S * ρ₀ - ρ₀ * I_S) * Einv) +
          Pfn u * (-(Complex.I • H_s u))) * (U u)ᴴ := by noncomm_ring
    _ = U u * (((η⁻¹ : ℂ) * Complex.I) • (E * (R * ρ₀ - ρ₀ * R) * Einv)) * (U u)ᴴ := by
          rw [hmid]
    _ = ((η⁻¹ : ℂ) * Complex.I) • (U u * E * (R * ρ₀ - ρ₀ * R) * Einv * (U u)ᴴ) := by
          simp only [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, Matrix.mul_assoc]

private lemma trace_mul_conj_comm {ι : Type*} [Fintype ι] (O W R ρ₀ : Matrix ι ι ℂ) :
    (O * (W * (R * ρ₀ - ρ₀ * R) * Wᴴ)).trace =
      (((Wᴴ * O * W) * R - R * (Wᴴ * O * W)) * ρ₀).trace := by
  let M := Wᴴ * O * W
  have h1 : (O * (W * (R * ρ₀ - ρ₀ * R) * Wᴴ)).trace = (M * (R * ρ₀ - ρ₀ * R)).trace := by
    calc (O * (W * (R * ρ₀ - ρ₀ * R) * Wᴴ)).trace
        = ((O * (W * (R * ρ₀ - ρ₀ * R))) * Wᴴ).trace := by simp only [Matrix.mul_assoc]
      _ = (Wᴴ * (O * (W * (R * ρ₀ - ρ₀ * R)))).trace := Matrix.trace_mul_comm _ _
      _ = (M * (R * ρ₀ - ρ₀ * R)).trace := by simp only [M, Matrix.mul_assoc]
  have h2 : (M * (R * ρ₀ - ρ₀ * R)).trace = ((M * R - R * M) * ρ₀).trace := by
    rw [Matrix.mul_sub, Matrix.trace_sub, Matrix.sub_mul, Matrix.trace_sub]
    congr 1
    · simp only [Matrix.mul_assoc]
    · calc (M * (ρ₀ * R)).trace
          = ((M * ρ₀) * R).trace := by simp only [Matrix.mul_assoc]
        _ = (R * (M * ρ₀)).trace := Matrix.trace_mul_comm _ _
        _ = (R * M * ρ₀).trace := by simp only [Matrix.mul_assoc]
  exact h1.trans h2

/-- **Adiabatic Duhamel trace bound**: compares the expectation value of `O` in the adiabatically
evolved state `U_ad` starting from `ρ₀ = spectralGroundProj hH₀` at `u = -1` against the dressed
projection `Π_t = exp (i S(t)) ρ₀ exp (-i S(t))`, assuming `(R_exact u - R_rem u)` commutes with
`ρ₀` on `[-1, t]`. -/
theorem adiabatic_duhamel_trace_bound {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {H₀ V : Matrix ι ι ℂ} (hH₀ : H₀.IsHermitian) (hV : V.IsHermitian)
    {ε η : ℝ} (hη : 0 < η) {f : ℝ → ℝ} (hf_cont : Continuous f)
    {S S' R_rem : ℝ → Matrix ι ι ℂ} (hS_herm : ∀ u, (S u).IsHermitian)
    (hS_deriv : ∀ u, HasDerivAt S (S' u) u) (hS'_cont : Continuous S')
    (hS_neg1 : S (-1) = 0) (hR_cont : Continuous R_rem) {t : ℝ} (ht : (-1 : ℝ) ≤ t)
    (O : Matrix ι ι ℂ) :
    let H_base := fun u : ℝ => H₀ + (ε * f u) • V
    let H_s := fun u : ℝ => (η⁻¹ : ℝ) • H_base u
    let ρ₀ := spectralGroundProj hH₀
    let I_S := fun u : ℝ => ∫ τ in (0 : ℝ)..1,
      NormedSpace.exp (((-τ : ℂ) * Complex.I) • S u) * S' u *
        NormedSpace.exp (((τ : ℂ) * Complex.I) • S u)
    let R_exact := fun u : ℝ =>
      NormedSpace.exp (-Complex.I • S u) * H_base u * NormedSpace.exp (Complex.I • S u) +
        (η : ℂ) • I_S u
    let U_ad := timeDepUnitary H_s t (-1) * ρ₀ * (timeDepUnitary H_s t (-1))ᴴ
    let Pi_t := NormedSpace.exp (Complex.I • S t) * ρ₀ * NormedSpace.exp (-Complex.I • S t)
    (∀ u ∈ Set.Icc (-1 : ℝ) t, (R_exact u - R_rem u) * ρ₀ = ρ₀ * (R_exact u - R_rem u)) →
    ‖(O * U_ad).trace - (O * Pi_t).trace‖ ≤
      η⁻¹ * ∫ u in (-1 : ℝ)..t,
        ‖(NormedSpace.exp (-Complex.I • S u) * timeDepHeisenberg H_s t u O *
            NormedSpace.exp (Complex.I • S u)) * R_rem u -
          R_rem u * (NormedSpace.exp (-Complex.I • S u) * timeDepHeisenberg H_s t u O *
            NormedSpace.exp (Complex.I • S u))‖ := by
  intro H_base H_s ρ₀ I_S R_exact U_ad Pi_t hcomm
  let _ : NormedAlgebra ℝ (Matrix ι ι ℂ) := Matrix.l2OpNormedAlgebraReal
  let _ : NormedAlgebra ℚ (Matrix ι ι ℂ) := .restrictScalars ℚ ℝ _
  have hS_cont : Continuous S :=
    continuous_iff_continuousAt.2 fun u => (hS_deriv u).continuousAt
  have hH_base_cont : Continuous H_base :=
    continuous_const.add ((continuous_const.mul hf_cont).smul continuous_const)
  have hH_base_herm : ∀ u, (H_base u).IsHermitian := fun u =>
    hH₀.add (hV.smul (IsSelfAdjoint.all (ε * f u)))
  have hH_s_cont : Continuous H_s := hH_base_cont.const_smul η⁻¹
  have hH_s_herm : ∀ u, (H_s u).IsHermitian := fun u =>
    (hH_base_herm u).smul (IsSelfAdjoint.all η⁻¹)
  have hI_S_cont : Continuous I_S := continuous_I_S hS_cont hS'_cont
  have hR_exact_cont : Continuous R_exact :=
    ((continuous_exp_smul hS_cont (-Complex.I)).mul hH_base_cont).mul
      (continuous_exp_smul hS_cont Complex.I) |>.add (hI_S_cont.const_smul (η : ℂ))
  have hU_cont : Continuous fun u => timeDepUnitary H_s t u := by
    have heq : (fun u => timeDepUnitary H_s t u) = fun u => (timeDepUnitary H_s u t)ᴴ :=
      funext fun u => (timeDepUnitary_conjTranspose H_s u t).symm
    rw [heq]
    exact (continuous_timeDepUnitary hH_s_cont t).matrix_conjTranspose
  let Φ : ℝ → Matrix ι ι ℂ := fun u =>
    timeDepUnitary H_s t u *
      (NormedSpace.exp (Complex.I • S u) * ρ₀ * NormedSpace.exp (-Complex.I • S u)) *
      (timeDepUnitary H_s t u)ᴴ
  let Φ' : ℝ → Matrix ι ι ℂ := fun u =>
    ((η⁻¹ : ℂ) * Complex.I) •
      (timeDepUnitary H_s t u * NormedSpace.exp (Complex.I • S u) *
        (R_exact u * ρ₀ - ρ₀ * R_exact u) *
        NormedSpace.exp (-Complex.I • S u) * (timeDepUnitary H_s t u)ᴴ)
  have hΦ'_cont : Continuous Φ' := by
    refine ((((((hU_cont.mul (continuous_exp_smul hS_cont Complex.I)).mul
      ((hR_exact_cont.mul continuous_const).sub (continuous_const.mul hR_exact_cont))).mul
      (continuous_exp_smul hS_cont (-Complex.I))).mul
      hU_cont.matrix_conjTranspose)).const_smul ((η⁻¹ : ℂ) * Complex.I))
  have hderiv : ∀ u ∈ Set.uIcc (-1 : ℝ) t, HasDerivAt Φ (Φ' u) u := fun u _ =>
    hasDerivAt_adiabatic_conjugation hH₀ hη hS_deriv hH_s_cont hH_s_herm t u
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (hΦ'_cont.intervalIntegrable (-1) t)
  have hΦt : Φ t = Pi_t := by
    simp [Φ, Pi_t, timeDepUnitary_self hH_s_cont hH_s_herm t]
  have hΦneg1 : Φ (-1) = U_ad := by
    simp [Φ, U_ad, hS_neg1, NormedSpace.exp_zero]
  have hdiff_eq : (O * U_ad).trace - (O * Pi_t).trace =
      -(∫ u in (-1 : ℝ)..t, (O * Φ' u).trace) := by
    have htr : (O * Pi_t).trace - (O * U_ad).trace =
        traceLeftCLM O (∫ u in (-1 : ℝ)..t, Φ' u) := by
      rw [hFTC, hΦt, hΦneg1, traceLeftCLM_apply, Matrix.mul_sub, Matrix.trace_sub]
    rw [← (traceLeftCLM O).intervalIntegral_comp_comm (hΦ'_cont.intervalIntegrable (-1) t)] at htr
    simp_rw [traceLeftCLM_apply] at htr
    rw [← htr]
    ring
  let M : ℝ → Matrix ι ι ℂ := fun u =>
    NormedSpace.exp (-Complex.I • S u) * timeDepHeisenberg H_s t u O *
      NormedSpace.exp (Complex.I • S u)
  have hM_cont : Continuous M := by
    simp only [M, timeDepHeisenberg_def]
    exact ((continuous_exp_smul hS_cont (-Complex.I)).mul
      ((hU_cont.matrix_conjTranspose.mul continuous_const).mul hU_cont)).mul
      (continuous_exp_smul hS_cont Complex.I)
  have htrace_integrand : ∀ u ∈ Set.Icc (-1 : ℝ) t,
      (O * Φ' u).trace =
        ((η⁻¹ : ℂ) * Complex.I) * ((M u * R_rem u - R_rem u * M u) * ρ₀).trace := by
    intro u hu
    have hcomm_u : R_exact u * ρ₀ - ρ₀ * R_exact u = R_rem u * ρ₀ - ρ₀ * R_rem u := by
      have hc := hcomm u hu
      rw [sub_mul, mul_sub] at hc
      calc R_exact u * ρ₀ - ρ₀ * R_exact u
          = (R_exact u * ρ₀ - R_rem u * ρ₀) + R_rem u * ρ₀ - ρ₀ * R_exact u := by abel
        _ = (ρ₀ * R_exact u - ρ₀ * R_rem u) + R_rem u * ρ₀ - ρ₀ * R_exact u := by rw [hc]
        _ = R_rem u * ρ₀ - ρ₀ * R_rem u := by abel
    have hE_adj : (NormedSpace.exp (Complex.I • S u))ᴴ = NormedSpace.exp (-Complex.I • S u) := by
      rw [← Matrix.exp_conjTranspose, Matrix.conjTranspose_smul, (hS_herm u).eq,
        Complex.star_def, Complex.conj_I, neg_smul]
    have hW_adj : (timeDepUnitary H_s t u * NormedSpace.exp (Complex.I • S u))ᴴ =
        NormedSpace.exp (-Complex.I • S u) * (timeDepUnitary H_s t u)ᴴ := by
      rw [Matrix.conjTranspose_mul, hE_adj]
    have hcyc := trace_mul_conj_comm O
      (timeDepUnitary H_s t u * NormedSpace.exp (Complex.I • S u)) (R_rem u) ρ₀
    rw [hW_adj] at hcyc
    dsimp only [Φ']
    rw [hcomm_u, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
    have hcyc' : (O * (timeDepUnitary H_s t u * NormedSpace.exp (Complex.I • S u) *
        (R_rem u * ρ₀ - ρ₀ * R_rem u) * NormedSpace.exp (-Complex.I • S u) *
        (timeDepUnitary H_s t u)ᴴ)).trace = ((M u * R_rem u - R_rem u * M u) * ρ₀).trace := by
      simpa only [M, timeDepHeisenberg_def, Matrix.mul_assoc] using hcyc
    rw [hcyc']
  have hbound_integrand : ∀ u ∈ Set.Icc (-1 : ℝ) t,
      ‖(O * Φ' u).trace‖ ≤ η⁻¹ * ‖M u * R_rem u - R_rem u * M u‖ := by
    intro u hu
    rw [htrace_integrand u hu, norm_mul, norm_mul, norm_inv, Complex.norm_real, Complex.norm_I,
      mul_one, Real.norm_of_nonneg hη.le]
    exact mul_le_mul_of_nonneg_left (norm_trace_mul_spectralGroundProj_le hH₀ _)
      (inv_nonneg.mpr hη.le)
  have hint_L : IntervalIntegrable (fun u => ‖(O * Φ' u).trace‖) volume (-1) t :=
    ((continuous_const.mul hΦ'_cont).matrix_trace.norm).intervalIntegrable (-1) t
  have hint_R : IntervalIntegrable (fun u => η⁻¹ * ‖M u * R_rem u - R_rem u * M u‖)
      volume (-1) t :=
    ((((hM_cont.mul hR_cont).sub (hR_cont.mul hM_cont)).norm).const_mul η⁻¹).intervalIntegrable
      (-1) t
  calc ‖(O * U_ad).trace - (O * Pi_t).trace‖
      = ‖∫ u in (-1 : ℝ)..t, (O * Φ' u).trace‖ := by rw [hdiff_eq, norm_neg]
    _ ≤ ∫ u in (-1 : ℝ)..t, ‖(O * Φ' u).trace‖ :=
        intervalIntegral.norm_integral_le_integral_norm ht
    _ ≤ ∫ u in (-1 : ℝ)..t, η⁻¹ * ‖M u * R_rem u - R_rem u * M u‖ :=
        intervalIntegral.integral_mono_on ht hint_L hint_R hbound_integrand
    _ = η⁻¹ * ∫ u in (-1 : ℝ)..t, ‖M u * R_rem u - R_rem u * M u‖ :=
        intervalIntegral.integral_const_mul _ _

end AdiabaticDuhamel

/-! ### 3. Taylor Expansion vs. NEASS Response Truncation -/

section TaylorVsResponse

private lemma adMat_eq_iterCommMat {ι : Type*} [Fintype ι] (S : Matrix ι ι ℂ) :
    ∀ (k : ℕ) (O : Matrix ι ι ℂ), adMat S k O = iterCommMat (fun _ : Fin k => S) O
  | 0, O => by simp
  | k + 1, O => by
      simp only [adMat_succ, iterCommMat_succ, adMat_eq_iterCommMat S k O]

private lemma iterCommMat_smul {ι : Type*} [Fintype ι] :
    ∀ {k : ℕ} (c : Fin k → ℂ) (A : Fin k → Matrix ι ι ℂ) (O : Matrix ι ι ℂ),
      iterCommMat (fun j => c j • A j) O = (∏ j : Fin k, c j) • iterCommMat A O
  | 0, _, _, O => by simp
  | k + 1, c, A, O => by
      simp only [iterCommMat_succ,
        iterCommMat_smul (fun j : Fin k => c j.castSucc) (fun j : Fin k => A j.castSucc) O,
        Fin.prod_univ_castSucc]
      simp only [Matrix.smul_mul, Matrix.mul_smul, smul_sub, smul_smul,
        mul_comm (c (Fin.last k))]

private lemma isHermitian_localHamiltonian_sum {L S : Type*} [Fintype L] [DecidableEq L]
    [Fintype S] [DecidableEq S] {N : ℕ} (Φ_gen : Fin N → TauCeti.QuantumSpin.Interaction ℂ L S)
    (ε : ℝ) :
    (∑ μ : Fin N, (ε ^ ((μ : ℕ) + 1) : ℂ) •
      (Φ_gen μ).localHamiltonian Finset.univ).IsHermitian := by
  rw [Matrix.isHermitian_iff_isSelfAdjoint]
  refine isSelfAdjoint_sum Finset.univ fun μ _ => ?_
  have hH : ((Φ_gen μ).localHamiltonian Finset.univ).IsHermitian :=
    (Φ_gen μ).isHermitian_localHamiltonian Finset.univ
  have hreal : (ε ^ ((μ : ℕ) + 1) : ℂ) • (Φ_gen μ).localHamiltonian Finset.univ =
      (ε ^ ((μ : ℕ) + 1) : ℝ) • (Φ_gen μ).localHamiltonian Finset.univ := by
    rw [← Complex.ofReal_pow, Complex.coe_smul]
  rw [hreal, ← Matrix.isHermitian_iff_isSelfAdjoint]
  exact hH.smul (IsSelfAdjoint.all _)

private lemma adMat_sum_smul_expand {ι : Type*} [Fintype ι] {N : ℕ}
    (H_gen : Fin N → Matrix ι ι ℂ) (ε : ℂ) (r : ℕ) (O : Matrix ι ι ℂ) :
    adMat (∑ μ : Fin N, (ε ^ ((μ : ℕ) + 1)) • H_gen μ) r O =
      ∑ μ : (Fin r → Fin N),
        (ε ^ (∑ l : Fin r, ((μ l : ℕ) + 1))) • iterCommMat (fun l => H_gen (μ l)) O := by
  rw [adMat_eq_iterCommMat]
  have hsum := iterCommMat_sum (fun _ : Fin r => (Finset.univ : Finset (Fin N)))
    (fun _ μ => (ε ^ ((μ : ℕ) + 1)) • H_gen μ) O
  have hpi : Fintype.piFinset (fun _ : Fin r => (Finset.univ : Finset (Fin N))) = Finset.univ := by
    ext μ; simp
  rw [hpi] at hsum
  rw [hsum]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [iterCommMat_smul (fun l => ε ^ ((μ l : ℕ) + 1)) (fun l => H_gen (μ l)) O,
    Finset.prod_pow_eq_pow_sum]

private lemma response_poly_low_deg_eq {ι : Type*} [Fintype ι] {n N : ℕ} (hN : n ≤ N)
    (H_gen : Fin N → Matrix ι ι ℂ) (ε : ℂ) (O : Matrix ι ι ℂ) :
    (∑ j ∈ Finset.Icc 1 n, (ε ^ j) •
      (∑ r ∈ Finset.Icc 1 j, ((-Complex.I) ^ r / (r.factorial : ℂ)) •
        ∑ μ ∈ (Fintype.piFinset fun _ : Fin r => (Finset.univ : Finset (Fin n))).filter
          (fun μ => ∑ l : Fin r, ((μ l : ℕ) + 1) = j),
          iterCommMat (fun l => H_gen ⟨(μ l : ℕ), lt_of_lt_of_le (μ l).isLt hN⟩) O)) =
      ∑ r ∈ Finset.Icc 1 n, ((-Complex.I) ^ r / (r.factorial : ℂ)) •
        ∑ μ ∈ (Finset.univ : Finset (Fin r → Fin N)).filter
          (fun μ => ∑ l : Fin r, ((μ l : ℕ) + 1) ≤ n),
          (ε ^ (∑ l : Fin r, ((μ l : ℕ) + 1))) • iterCommMat (fun l => H_gen (μ l)) O := by
  let F : ℕ → ℕ → Matrix ι ι ℂ := fun r j =>
    ((-Complex.I) ^ r / (r.factorial : ℂ)) •
      ∑ μ ∈ (Fintype.piFinset fun _ : Fin r => (Finset.univ : Finset (Fin n))).filter
        (fun μ => ∑ l : Fin r, ((μ l : ℕ) + 1) = j),
        (ε ^ j) • iterCommMat (fun l => H_gen ⟨(μ l : ℕ), lt_of_lt_of_le (μ l).isLt hN⟩) O
  have hLHS :
      (∑ j ∈ Finset.Icc 1 n, (ε ^ j) •
        (∑ r ∈ Finset.Icc 1 j, ((-Complex.I) ^ r / (r.factorial : ℂ)) •
          ∑ μ ∈ (Fintype.piFinset fun _ : Fin r => (Finset.univ : Finset (Fin n))).filter
            (fun μ => ∑ l : Fin r, ((μ l : ℕ) + 1) = j),
            iterCommMat (fun l => H_gen ⟨(μ l : ℕ), lt_of_lt_of_le (μ l).isLt hN⟩) O)) =
      ∑ j ∈ Finset.Icc 1 n, ∑ r ∈ Finset.Icc 1 n, if r ≤ j then F r j else 0 := by
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj_le : j ≤ n := (Finset.mem_Icc.mp hj).2
    rw [Finset.smul_sum]
    have hsub : Finset.Icc 1 j = (Finset.Icc 1 n).filter (fun r => r ≤ j) := by
      ext r; simp only [Finset.mem_Icc, Finset.mem_filter]; omega
    rw [hsub, Finset.sum_filter]
    refine Finset.sum_congr rfl fun r _ => ?_
    split_ifs
    · dsimp only [F]
      rw [smul_comm, Finset.smul_sum]
    · simp
  rw [hLHS, Finset.sum_comm]
  refine Finset.sum_congr rfl fun r hr => ?_
  have hr_ge : 1 ≤ r := (Finset.mem_Icc.mp hr).1
  have hr_le : r ≤ n := (Finset.mem_Icc.mp hr).2
  have hsplit : (∑ j ∈ Finset.Icc 1 n, if r ≤ j then F r j else 0) =
      ((-Complex.I) ^ r / (r.factorial : ℂ)) •
        ∑ j ∈ Finset.Icc r n,
          ∑ μ ∈ (Finset.univ : Finset (Fin r → Fin n)).filter
            (fun μ => ∑ l : Fin r, ((μ l : ℕ) + 1) = j),
            (ε ^ j) •
              iterCommMat (fun l => H_gen ⟨(μ l : ℕ), lt_of_lt_of_le (μ l).isLt hN⟩) O := by
    have hfilt : (∑ j ∈ Finset.Icc 1 n, if r ≤ j then F r j else 0) =
        ∑ j ∈ Finset.Icc r n, F r j := by
      have hsub : Finset.Icc r n = (Finset.Icc 1 n).filter (fun j => r ≤ j) := by
        ext j; simp only [Finset.mem_Icc, Finset.mem_filter]; omega
      rw [hsub, Finset.sum_filter]
    rw [hfilt]
    dsimp only [F]
    rw [← Finset.smul_sum]
    congr 1
  rw [hsplit]
  congr 1
  have hcollapse :
      (∑ j ∈ Finset.Icc r n,
        ∑ μ ∈ (Finset.univ : Finset (Fin r → Fin n)).filter
          (fun μ => ∑ l : Fin r, ((μ l : ℕ) + 1) = j),
          (ε ^ j) •
            iterCommMat (fun l => H_gen ⟨(μ l : ℕ), lt_of_lt_of_le (μ l).isLt hN⟩) O) =
      ∑ μ ∈ (Finset.univ : Finset (Fin r → Fin n)).filter
        (fun μ => ∑ l : Fin r, ((μ l : ℕ) + 1) ≤ n),
        (ε ^ (∑ l : Fin r, ((μ l : ℕ) + 1))) •
          iterCommMat (fun l => H_gen ⟨(μ l : ℕ), lt_of_lt_of_le (μ l).isLt hN⟩) O := by
    have h1 : ∀ j ∈ Finset.Icc r n,
        (∑ μ ∈ (Finset.univ : Finset (Fin r → Fin n)).filter
            (fun μ => ∑ l : Fin r, ((μ l : ℕ) + 1) = j),
            (ε ^ j) •
              iterCommMat (fun l => H_gen ⟨(μ l : ℕ), lt_of_lt_of_le (μ l).isLt hN⟩) O) =
        ∑ μ ∈ (Finset.univ : Finset (Fin r → Fin n)).filter
            (fun μ => ∑ l : Fin r, ((μ l : ℕ) + 1) ≤ n),
            if ∑ l : Fin r, ((μ l : ℕ) + 1) = j then
              (ε ^ (∑ l : Fin r, ((μ l : ℕ) + 1))) •
                iterCommMat (fun l => H_gen ⟨(μ l : ℕ), lt_of_lt_of_le (μ l).isLt hN⟩) O
            else 0 := by
      intro j hj
      have hj_le : j ≤ n := (Finset.mem_Icc.mp hj).2
      rw [← Finset.sum_filter, Finset.filter_filter]
      refine Finset.sum_congr (by
        ext μ; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun h => ⟨h ▸ hj_le, h⟩, fun h => h.2⟩) fun μ hμ => ?_
      rw [(Finset.mem_filter.mp hμ).2.2]
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun μ hμ => ?_
    have hdeg_le : ∑ l : Fin r, ((μ l : ℕ) + 1) ≤ n := (Finset.mem_filter.mp hμ).2
    have hdeg_ge : r ≤ ∑ l : Fin r, ((μ l : ℕ) + 1) := by
      calc r = ∑ _l : Fin r, 1 := by simp
        _ ≤ ∑ l : Fin r, ((μ l : ℕ) + 1) := Finset.sum_le_sum fun _ _ => Nat.le_add_left 1 _
    rw [Finset.sum_eq_single (∑ l : Fin r, ((μ l : ℕ) + 1))
      (fun j _ hjne => ite_eq_right_iff.mpr fun hEq => absurd hEq.symm hjne)
      (fun hnot => absurd (Finset.mem_Icc.mpr ⟨hdeg_ge, hdeg_le⟩) hnot)]
    simp
  rw [hcollapse]
  refine Finset.sum_bij
    (fun μ _ l => ⟨(μ l : ℕ), lt_of_lt_of_le (μ l).isLt hN⟩)
    (fun μ hμ => by
      simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using
        (Finset.mem_filter.mp hμ).2)
    (fun μ₁ _ μ₂ _ h => funext fun l => Fin.ext (by
      have := congrArg (fun f : Fin r → Fin N => (f l : ℕ)) h
      exact this))
    (fun ν hν => by
      have hdeg_le : ∑ l : Fin r, ((ν l : ℕ) + 1) ≤ n := (Finset.mem_filter.mp hν).2
      have hlt : ∀ l : Fin r, (ν l : ℕ) < n := fun l => by
        have h1 : (ν l : ℕ) + 1 ≤ ∑ l' : Fin r, ((ν l' : ℕ) + 1) :=
          Finset.single_le_sum (f := fun l' : Fin r => (ν l' : ℕ) + 1)
            (fun _ _ => Nat.zero_le _) (Finset.mem_univ l)
        omega
      refine ⟨fun l => ⟨(ν l : ℕ), hlt l⟩, ?_, funext fun l => Fin.ext rfl⟩
      simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using hdeg_le)
    (fun _ _ => rfl)

private lemma taylor_sum_sub_response_poly {ι : Type*} [Fintype ι] {n N : ℕ} (hN : n ≤ N)
    (H_gen : Fin N → Matrix ι ι ℂ) (ε : ℂ) (O : Matrix ι ι ℂ) :
    (∑ r ∈ Finset.range (n + 1),
        ((-Complex.I) ^ r / (r.factorial : ℂ)) •
          adMat (∑ μ : Fin N, (ε ^ ((μ : ℕ) + 1)) • H_gen μ) r O) =
      O +
        (∑ j ∈ Finset.Icc 1 n, (ε ^ j) •
          (∑ r ∈ Finset.Icc 1 j, ((-Complex.I) ^ r / (r.factorial : ℂ)) •
            ∑ μ ∈ (Fintype.piFinset fun _ : Fin r => (Finset.univ : Finset (Fin n))).filter
              (fun μ => ∑ l : Fin r, ((μ l : ℕ) + 1) = j),
              iterCommMat (fun l => H_gen ⟨(μ l : ℕ), lt_of_lt_of_le (μ l).isLt hN⟩) O)) +
        ∑ r ∈ Finset.Icc 1 n, ((-Complex.I) ^ r / (r.factorial : ℂ)) •
          ∑ μ ∈ (Finset.univ : Finset (Fin r → Fin N)).filter
            (fun μ => n + 1 ≤ ∑ l : Fin r, ((μ l : ℕ) + 1)),
            (ε ^ (∑ l : Fin r, ((μ l : ℕ) + 1))) • iterCommMat (fun l => H_gen (μ l)) O := by
  have hrange : (∑ r ∈ Finset.range (n + 1),
      ((-Complex.I) ^ r / (r.factorial : ℂ)) •
        adMat (∑ μ : Fin N, (ε ^ ((μ : ℕ) + 1)) • H_gen μ) r O) =
      O + ∑ r ∈ Finset.Icc 1 n,
        ((-Complex.I) ^ r / (r.factorial : ℂ)) •
          adMat (∑ μ : Fin N, (ε ^ ((μ : ℕ) + 1)) • H_gen μ) r O := by
    rw [Finset.sum_range_eq_add_Ico _ (Nat.succ_pos n)]
    simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, adMat_zero, one_smul]
    congr 1
  have hsplit : (∑ r ∈ Finset.Icc 1 n,
      ((-Complex.I) ^ r / (r.factorial : ℂ)) •
        adMat (∑ μ : Fin N, (ε ^ ((μ : ℕ) + 1)) • H_gen μ) r O) =
      (∑ r ∈ Finset.Icc 1 n, ((-Complex.I) ^ r / (r.factorial : ℂ)) •
        ∑ μ ∈ (Finset.univ : Finset (Fin r → Fin N)).filter
          (fun μ => ∑ l : Fin r, ((μ l : ℕ) + 1) ≤ n),
          (ε ^ (∑ l : Fin r, ((μ l : ℕ) + 1))) • iterCommMat (fun l => H_gen (μ l)) O) +
      ∑ r ∈ Finset.Icc 1 n, ((-Complex.I) ^ r / (r.factorial : ℂ)) •
        ∑ μ ∈ (Finset.univ : Finset (Fin r → Fin N)).filter
          (fun μ => n + 1 ≤ ∑ l : Fin r, ((μ l : ℕ) + 1)),
          (ε ^ (∑ l : Fin r, ((μ l : ℕ) + 1))) • iterCommMat (fun l => H_gen (μ l)) O := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [← smul_add, adMat_sum_smul_expand]
    congr 1
    have hpart := (Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin r → Fin N))
      (fun μ => ∑ l : Fin r, ((μ l : ℕ) + 1) ≤ n)
      (fun μ => (ε ^ (∑ l : Fin r, ((μ l : ℕ) + 1))) •
        iterCommMat (fun l => H_gen (μ l)) O)).symm
    refine hpart.trans ?_
    congr 1
    refine Finset.sum_congr (by
      ext μ; simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le, Nat.succ_le_iff])
      fun _ _ => rfl
  rw [hrange, hsplit, ← response_poly_low_deg_eq hN H_gen ε O, add_assoc]

/-- Uniform volume-independent remainder bound comparing the expectation value in the truncated
exponential state `Π_N = exp (i S_N) ρ₀ exp (-i S_N)` against the `n`-th order NEASS response
polynomial for a local observable `A` supported on `X`. -/
theorem norm_trace_exp_conj_sub_response_poly_le.{u, v}
    {n N D : ℕ} (hn : 1 ≤ n) (hN : n ≤ N) {Cvol b' p' C_A : ℝ}
    (hCvol : 0 ≤ Cvol) (hb' : 0 < b') (hp' : 0 < p') (hCA : 0 ≤ C_A) :
    ∃ C_tay > 0, ∀ {L : Type u} {S : Type v} [Fintype L] [DecidableEq L] [Nonempty L]
      [Fintype S] [DecidableEq S] [Nonempty S] (G : SimpleGraph L),
      G.Connected → IsVolumeGrowthGraph G D Cvol →
      ∀ (Φ_gen : Fin N → TauCeti.QuantumSpin.Interaction ℂ L S),
      (∀ μ, sltInteractionNorm G b' p' (Φ_gen μ) ≤ C_A) →
      ∀ {K : Matrix (↥(Finset.univ : Finset L) → S) (↥(Finset.univ : Finset L) → S) ℂ}
        (hK : K.IsHermitian) (ε : ℝ), ε ∈ Set.Ioc (0 : ℝ) 1 →
      ∀ {X : Finset L} (hX : X ⊆ Finset.univ), X.Nonempty →
        ∀ (A : Matrix (X → S) (X → S) ℂ),
      let S_N := ∑ μ : Fin N, (ε ^ ((μ : ℕ) + 1) : ℂ) • (Φ_gen μ).localHamiltonian Finset.univ
      let Pi_N := NormedSpace.exp (Complex.I • S_N) * spectralGroundProj hK *
        NormedSpace.exp (-Complex.I • S_N)
      ‖(TauCeti.QuantumSpin.inclusion hX A * Pi_N).trace -
        (TauCeti.QuantumSpin.inclusion hX A * spectralGroundProj hK).trace -
        ∑ j ∈ Finset.Icc 1 n, (ε ^ j : ℂ) *
          ((∑ r ∈ Finset.Icc 1 j, ((-Complex.I) ^ r / (r.factorial : ℂ)) •
            ∑ μ ∈ (Fintype.piFinset fun _ : Fin r => (Finset.univ : Finset (Fin n))).filter
              (fun μ => ∑ l : Fin r, ((μ l : ℕ) + 1) = j),
              iterCommMat (fun l => (Φ_gen ⟨(μ l : ℕ),
                lt_of_lt_of_le (μ l).isLt hN⟩).localHamiltonian
                Finset.univ) (TauCeti.QuantumSpin.inclusion hX A)) *
          spectralGroundProj hK).trace‖ ≤
        C_tay * ε ^ (n + 1) * ‖A‖ * (X.card : ℝ) ^ (n + 1) := by
  let hEx : ∀ r : ℕ, ∃ C_r > 0, ∀ {L : Type u} {S : Type v} [Fintype L] [DecidableEq L]
      [Fintype S] [DecidableEq S] (G : SimpleGraph L),
      G.Connected → IsVolumeGrowthGraph G D Cvol →
      ∀ (Φ : Fin r → TauCeti.QuantumSpin.Interaction ℂ L S)
        {X : Finset L} (hX : X ⊆ Finset.univ) (A : Matrix (X → S) (X → S) ℂ),
      ‖iterCommMat (fun l => (Φ l).localHamiltonian Finset.univ)
          (TauCeti.QuantumSpin.inclusion hX A)‖ ≤
        C_r * (∏ l : Fin r, sltInteractionNorm G b' p' (Φ l)) * ‖A‖ * (X.card : ℝ) ^ r :=
    fun r => norm_iterCommMat_slt_le.{u, v} hCvol hb' hp'
  let C_of : ℕ → ℝ := fun r => (hEx r).choose
  have hC_of_pos : ∀ r : ℕ, 0 < C_of r := fun r => (hEx r).choose_spec.1
  have hC_of_spec : ∀ (r : ℕ) {L : Type u} {S : Type v} [Fintype L] [DecidableEq L]
      [Fintype S] [DecidableEq S] (G : SimpleGraph L),
      G.Connected → IsVolumeGrowthGraph G D Cvol →
      ∀ (Φ : Fin r → TauCeti.QuantumSpin.Interaction ℂ L S)
        {X : Finset L} (hX : X ⊆ Finset.univ) (A : Matrix (X → S) (X → S) ℂ),
      ‖iterCommMat (fun l => (Φ l).localHamiltonian Finset.univ)
          (TauCeti.QuantumSpin.inclusion hX A)‖ ≤
        C_of r * (∏ l : Fin r, sltInteractionNorm G b' p' (Φ l)) * ‖A‖ * (X.card : ℝ) ^ r :=
    fun r => (hEx r).choose_spec.2
  let M_comm : ℝ := ∑ r ∈ Finset.Icc 1 (n + 1), C_of r
  have hM_comm_ge : ∀ r ∈ Finset.Icc 1 (n + 1), C_of r ≤ M_comm := fun r hr =>
    Finset.single_le_sum (fun s _ => (hC_of_pos s).le) hr
  have hM_comm_pos : 0 < M_comm :=
    (hC_of_pos (n + 1)).trans_le (hM_comm_ge (n + 1) (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩))
  let C_tay : ℝ := (n + 1 : ℝ) * (N : ℝ) ^ (n + 1) * M_comm * (1 + C_A) ^ (n + 1)
  have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hn.trans hN
  have hCA_ge1 : (1 : ℝ) ≤ 1 + C_A := le_add_of_nonneg_right hCA
  have hCtay_pos : 0 < C_tay := by positivity
  refine ⟨C_tay, hCtay_pos, fun {L S} _ _ _ _ _ _ G hG hvol Φ_gen hΦ K hK ε hε X hX hXne A => ?_⟩
  intro S_N Pi_N
  let _ : NormedAlgebra ℝ (Matrix (↥(Finset.univ : Finset L) → S)
    (↥(Finset.univ : Finset L) → S) ℂ) := Matrix.l2OpNormedAlgebraReal
  let O := TauCeti.QuantumSpin.inclusion hX A
  let ρ := spectralGroundProj hK
  let H_gen : Fin N → Matrix (↥(Finset.univ : Finset L) → S)
      (↥(Finset.univ : Finset L) → S) ℂ :=
    fun μ => (Φ_gen μ).localHamiltonian Finset.univ
  have hX_ge1 : (1 : ℝ) ≤ (X.card : ℝ) := by exact_mod_cast hXne.card_pos
  have hS_N_herm : S_N.IsHermitian := isHermitian_localHamiltonian_sum Φ_gen ε
  have htay := exp_conj_taylor_integral_remainder S_N O n
  have hsplit := taylor_sum_sub_response_poly hN H_gen (ε : ℂ) O
  let Poly := ∑ j ∈ Finset.Icc 1 n, (ε ^ j : ℂ) •
    (∑ r ∈ Finset.Icc 1 j, ((-Complex.I) ^ r / (r.factorial : ℂ)) •
      ∑ μ ∈ (Fintype.piFinset fun _ : Fin r => (Finset.univ : Finset (Fin n))).filter
        (fun μ => ∑ l : Fin r, ((μ l : ℕ) + 1) = j),
        iterCommMat (fun l => H_gen ⟨(μ l : ℕ), lt_of_lt_of_le (μ l).isLt hN⟩) O)
  let Rem_poly := ∑ r ∈ Finset.Icc 1 n, ((-Complex.I) ^ r / (r.factorial : ℂ)) •
    ∑ μ ∈ (Finset.univ : Finset (Fin r → Fin N)).filter
      (fun μ => n + 1 ≤ ∑ l : Fin r, ((μ l : ℕ) + 1)),
      (ε ^ (∑ l : Fin r, ((μ l : ℕ) + 1)) : ℂ) • iterCommMat (fun l => H_gen (μ l)) O
  let Rem_int := ∫ τ in (0 : ℝ)..1,
    (((1 - τ) ^ n / (n.factorial : ℝ) : ℝ) : ℂ) •
      (NormedSpace.exp (((-τ : ℂ) * Complex.I) • S_N) *
        ((-Complex.I) ^ (n + 1) • adMat S_N (n + 1) O) *
        NormedSpace.exp (((τ : ℂ) * Complex.I) • S_N))
  have hcyc : (O * Pi_N).trace = ((NormedSpace.exp (-Complex.I • S_N) * O *
      NormedSpace.exp (Complex.I • S_N)) * ρ).trace := by
    let E := NormedSpace.exp (Complex.I • S_N)
    let Einv := NormedSpace.exp (-Complex.I • S_N)
    calc (O * (E * ρ * Einv)).trace
        = ((O * (E * ρ)) * Einv).trace := by simp only [Matrix.mul_assoc]
      _ = (Einv * (O * (E * ρ))).trace := Matrix.trace_mul_comm _ _
      _ = ((Einv * O * E) * ρ).trace := by simp only [Matrix.mul_assoc]
  have hsub_eq : (O * Pi_N).trace - (O * ρ).trace -
      ∑ j ∈ Finset.Icc 1 n, (ε ^ j : ℂ) *
        ((∑ r ∈ Finset.Icc 1 j, ((-Complex.I) ^ r / (r.factorial : ℂ)) •
          ∑ μ ∈ (Fintype.piFinset fun _ : Fin r => (Finset.univ : Finset (Fin n))).filter
            (fun μ => ∑ l : Fin r, ((μ l : ℕ) + 1) = j),
            iterCommMat (fun l => H_gen ⟨(μ l : ℕ), lt_of_lt_of_le (μ l).isLt hN⟩) O) *
          ρ).trace = ((Rem_poly + Rem_int) * ρ).trace := by
    have hpoly_tr :
        (∑ j ∈ Finset.Icc 1 n, (ε ^ j : ℂ) *
          ((∑ r ∈ Finset.Icc 1 j, ((-Complex.I) ^ r / (r.factorial : ℂ)) •
            ∑ μ ∈ (Fintype.piFinset fun _ : Fin r => (Finset.univ : Finset (Fin n))).filter
              (fun μ => ∑ l : Fin r, ((μ l : ℕ) + 1) = j),
              iterCommMat (fun l => H_gen ⟨(μ l : ℕ), lt_of_lt_of_le (μ l).isLt hN⟩) O) *
            ρ).trace) = (Poly * ρ).trace := by
      dsimp only [Poly]
      rw [Finset.sum_mul, Matrix.trace_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
    rw [hcyc, htay, hsplit, hpoly_tr]
    change ((O + Poly + Rem_poly + Rem_int) * ρ).trace - (O * ρ).trace - (Poly * ρ).trace =
      ((Rem_poly + Rem_int) * ρ).trace
    simp only [add_mul, Matrix.trace_add]
    abel
  have hcomm_term : ∀ (r : ℕ) (hr : r ∈ Finset.Icc 1 (n + 1)) (μ : Fin r → Fin N),
      ‖iterCommMat (fun l => H_gen (μ l)) O‖ ≤
        M_comm * (1 + C_A) ^ (n + 1) * ‖A‖ * (X.card : ℝ) ^ (n + 1) := by
    intro r hr μ
    have hr_le : r ≤ n + 1 := (Finset.mem_Icc.mp hr).2
    have h1 := hC_of_spec r G hG hvol (fun l => Φ_gen (μ l)) hX A
    have hprod_nn : 0 ≤ ∏ l : Fin r, sltInteractionNorm G b' p' (Φ_gen (μ l)) :=
      Finset.prod_nonneg fun _ _ => sltInteractionNorm_nonneg G b' p' _
    have hprod : (∏ l : Fin r, sltInteractionNorm G b' p' (Φ_gen (μ l))) ≤ (1 + C_A) ^ (n + 1) := by
      calc (∏ l : Fin r, sltInteractionNorm G b' p' (Φ_gen (μ l)))
          ≤ ∏ _l : Fin r, (1 + C_A) :=
            Finset.prod_le_prod₀ (fun _ _ => sltInteractionNorm_nonneg G b' p' _)
              fun l _ => (hΦ (μ l)).trans (le_add_of_nonneg_left zero_le_one)
        _ = (1 + C_A) ^ r := by simp
        _ ≤ (1 + C_A) ^ (n + 1) := pow_le_pow_right₀ hCA_ge1 hr_le
    have hCr : C_of r ≤ M_comm := hM_comm_ge r hr
    have hXr : (X.card : ℝ) ^ r ≤ (X.card : ℝ) ^ (n + 1) := pow_le_pow_right₀ hX_ge1 hr_le
    calc ‖iterCommMat (fun l => H_gen (μ l)) O‖
        ≤ C_of r * (∏ l : Fin r, sltInteractionNorm G b' p' (Φ_gen (μ l))) * ‖A‖ *
            (X.card : ℝ) ^ r := h1
      _ ≤ M_comm * (1 + C_A) ^ (n + 1) * ‖A‖ * (X.card : ℝ) ^ (n + 1) := by
          gcongr
  have hdeg_eps : ∀ {d : ℕ}, n + 1 ≤ d → ‖(ε ^ d : ℂ)‖ ≤ ε ^ (n + 1) := fun {d} hd => by
    rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg hε.1.le]
    exact pow_le_pow_of_le_one hε.1.le hε.2 hd
  have hM_nn : 0 ≤ M_comm := hM_comm_pos.le
  have hRem_poly : ‖Rem_poly‖ ≤
      (n : ℝ) * (N : ℝ) ^ (n + 1) * M_comm * (1 + C_A) ^ (n + 1) *
        ε ^ (n + 1) * ‖A‖ * (X.card : ℝ) ^ (n + 1) := by
    have hr_bound : ∀ r ∈ Finset.Icc 1 n,
        ‖((-Complex.I) ^ r / (r.factorial : ℂ)) •
          ∑ μ ∈ (Finset.univ : Finset (Fin r → Fin N)).filter
            (fun μ => n + 1 ≤ ∑ l : Fin r, ((μ l : ℕ) + 1)),
            (ε ^ (∑ l : Fin r, ((μ l : ℕ) + 1)) : ℂ) • iterCommMat (fun l => H_gen (μ l)) O‖ ≤
        (N : ℝ) ^ (n + 1) * M_comm * (1 + C_A) ^ (n + 1) *
          ε ^ (n + 1) * ‖A‖ * (X.card : ℝ) ^ (n + 1) := by
      intro r hr
      have hr_mem : r ∈ Finset.Icc 1 (n + 1) :=
        Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hr).1,
          (Finset.mem_Icc.mp hr).2.trans (Nat.le_succ n)⟩
      have hr_le : r ≤ n + 1 := (Finset.mem_Icc.mp hr_mem).2
      have hcoeff : ‖(-Complex.I) ^ r / (r.factorial : ℂ)‖ ≤ 1 := by
        rw [norm_div, norm_pow, norm_neg, Complex.norm_I, one_pow, Complex.norm_natCast,
          div_le_one (by exact_mod_cast Nat.factorial_pos r)]
        exact_mod_cast Nat.succ_le_of_lt (Nat.factorial_pos r)
      have hterm : ∀ μ ∈ (Finset.univ : Finset (Fin r → Fin N)).filter
          (fun μ => n + 1 ≤ ∑ l : Fin r, ((μ l : ℕ) + 1)),
          ‖(ε ^ (∑ l : Fin r, ((μ l : ℕ) + 1)) : ℂ) • iterCommMat (fun l => H_gen (μ l)) O‖ ≤
          M_comm * (1 + C_A) ^ (n + 1) * ε ^ (n + 1) * ‖A‖ * (X.card : ℝ) ^ (n + 1) := by
        intro μ hμ
        rw [norm_smul]
        have h1 := hdeg_eps (Finset.mem_filter.mp hμ).2
        have h2 := hcomm_term r hr_mem μ
        calc ‖(ε ^ (∑ l : Fin r, ((μ l : ℕ) + 1)) : ℂ)‖ * ‖iterCommMat (fun l => H_gen (μ l)) O‖
            ≤ ε ^ (n + 1) * (M_comm * (1 + C_A) ^ (n + 1) * ‖A‖ * (X.card : ℝ) ^ (n + 1)) :=
              mul_le_mul h1 h2 (norm_nonneg _) (pow_nonneg hε.1.le _)
          _ = M_comm * (1 + C_A) ^ (n + 1) * ε ^ (n + 1) * ‖A‖ * (X.card : ℝ) ^ (n + 1) := by
              ring
      have hcard : (((Finset.univ : Finset (Fin r → Fin N)).filter
          (fun μ => n + 1 ≤ ∑ l : Fin r, ((μ l : ℕ) + 1))).card : ℝ) ≤ (N : ℝ) ^ (n + 1) := by
        have hc1 : ((Finset.univ : Finset (Fin r → Fin N)).filter
            (fun μ => n + 1 ≤ ∑ l : Fin r, ((μ l : ℕ) + 1))).card ≤
            (Finset.univ : Finset (Fin r → Fin N)).card :=
          Finset.card_filter_le _ _
        have hc2 : (Finset.univ : Finset (Fin r → Fin N)).card = N ^ r := by
          simp
        calc (((Finset.univ : Finset (Fin r → Fin N)).filter _).card : ℝ)
            ≤ ((N ^ r : ℕ) : ℝ) := by exact_mod_cast hc1.trans_eq hc2
          _ = (N : ℝ) ^ r := by push_cast; rfl
          _ ≤ (N : ℝ) ^ (n + 1) := pow_le_pow_right₀ hN_ge1 hr_le
      rw [norm_smul]
      calc ‖(-Complex.I) ^ r / (r.factorial : ℂ)‖ *
            ‖∑ μ ∈ (Finset.univ : Finset (Fin r → Fin N)).filter _,
              (ε ^ (∑ l : Fin r, ((μ l : ℕ) + 1)) : ℂ) • iterCommMat (fun l => H_gen (μ l)) O‖
          ≤ 1 * ∑ μ ∈ (Finset.univ : Finset (Fin r → Fin N)).filter _,
              ‖(ε ^ (∑ l : Fin r, ((μ l : ℕ) + 1)) : ℂ) • iterCommMat (fun l => H_gen (μ l)) O‖ :=
            mul_le_mul hcoeff (norm_sum_le _ _) (norm_nonneg _) zero_le_one
        _ ≤ ∑ _μ ∈ (Finset.univ : Finset (Fin r → Fin N)).filter _,
              M_comm * (1 + C_A) ^ (n + 1) * ε ^ (n + 1) * ‖A‖ * (X.card : ℝ) ^ (n + 1) := by
            rw [one_mul]; exact Finset.sum_le_sum hterm
        _ = (((Finset.univ : Finset (Fin r → Fin N)).filter _).card : ℝ) *
              (M_comm * (1 + C_A) ^ (n + 1) * ε ^ (n + 1) * ‖A‖ * (X.card : ℝ) ^ (n + 1)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (N : ℝ) ^ (n + 1) *
              (M_comm * (1 + C_A) ^ (n + 1) * ε ^ (n + 1) * ‖A‖ * (X.card : ℝ) ^ (n + 1)) :=
            mul_le_mul_of_nonneg_right hcard
              (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hM_nn
                (pow_nonneg (zero_le_one.trans hCA_ge1) _)) (pow_nonneg hε.1.le _))
                (norm_nonneg _)) (pow_nonneg (Nat.cast_nonneg _) _))
        _ = (N : ℝ) ^ (n + 1) * M_comm * (1 + C_A) ^ (n + 1) *
              ε ^ (n + 1) * ‖A‖ * (X.card : ℝ) ^ (n + 1) := by ring
    calc ‖Rem_poly‖
        ≤ ∑ r ∈ Finset.Icc 1 n, ‖((-Complex.I) ^ r / (r.factorial : ℂ)) •
            ∑ μ ∈ (Finset.univ : Finset (Fin r → Fin N)).filter
              (fun μ => n + 1 ≤ ∑ l : Fin r, ((μ l : ℕ) + 1)),
              (ε ^ (∑ l : Fin r, ((μ l : ℕ) + 1)) : ℂ) • iterCommMat (fun l => H_gen (μ l)) O‖ :=
          norm_sum_le _ _
      _ ≤ ∑ _r ∈ Finset.Icc 1 n, (N : ℝ) ^ (n + 1) * M_comm * (1 + C_A) ^ (n + 1) *
            ε ^ (n + 1) * ‖A‖ * (X.card : ℝ) ^ (n + 1) := Finset.sum_le_sum hr_bound
      _ = (n : ℝ) * ((N : ℝ) ^ (n + 1) * M_comm * (1 + C_A) ^ (n + 1) *
            ε ^ (n + 1) * ‖A‖ * (X.card : ℝ) ^ (n + 1)) := by
          rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
      _ = (n : ℝ) * (N : ℝ) ^ (n + 1) * M_comm * (1 + C_A) ^ (n + 1) *
            ε ^ (n + 1) * ‖A‖ * (X.card : ℝ) ^ (n + 1) := by ring
  have hadMat_bound : ‖adMat S_N (n + 1) O‖ ≤
      (N : ℝ) ^ (n + 1) * M_comm * (1 + C_A) ^ (n + 1) *
        ε ^ (n + 1) * ‖A‖ * (X.card : ℝ) ^ (n + 1) := by
    rw [adMat_sum_smul_expand H_gen (ε : ℂ) (n + 1) O]
    have hr_mem : n + 1 ∈ Finset.Icc 1 (n + 1) := Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩
    have hterm : ∀ μ : Fin (n + 1) → Fin N,
        ‖(ε ^ (∑ l : Fin (n + 1), ((μ l : ℕ) + 1)) : ℂ) • iterCommMat (fun l => H_gen (μ l)) O‖ ≤
        M_comm * (1 + C_A) ^ (n + 1) * ε ^ (n + 1) * ‖A‖ * (X.card : ℝ) ^ (n + 1) := fun μ => by
      have hdeg : n + 1 ≤ ∑ l : Fin (n + 1), ((μ l : ℕ) + 1) := by
        calc n + 1 = ∑ _l : Fin (n + 1), 1 := by simp
          _ ≤ ∑ l : Fin (n + 1), ((μ l : ℕ) + 1) := Finset.sum_le_sum fun _ _ => Nat.le_add_left 1 _
      rw [norm_smul]
      calc ‖(ε ^ (∑ l : Fin (n + 1), ((μ l : ℕ) + 1)) : ℂ)‖ *
            ‖iterCommMat (fun l => H_gen (μ l)) O‖
          ≤ ε ^ (n + 1) * (M_comm * (1 + C_A) ^ (n + 1) * ‖A‖ * (X.card : ℝ) ^ (n + 1)) :=
            mul_le_mul (hdeg_eps hdeg) (hcomm_term (n + 1) hr_mem μ) (norm_nonneg _)
              (pow_nonneg hε.1.le _)
        _ = M_comm * (1 + C_A) ^ (n + 1) * ε ^ (n + 1) * ‖A‖ * (X.card : ℝ) ^ (n + 1) := by
            ring
    calc ‖∑ μ : (Fin (n + 1) → Fin N),
            (ε ^ (∑ l : Fin (n + 1), ((μ l : ℕ) + 1)) : ℂ) •
              iterCommMat (fun l => H_gen (μ l)) O‖
        ≤ ∑ μ : (Fin (n + 1) → Fin N),
            ‖(ε ^ (∑ l : Fin (n + 1), ((μ l : ℕ) + 1)) : ℂ) •
              iterCommMat (fun l => H_gen (μ l)) O‖ := norm_sum_le _ _
      _ ≤ ∑ _μ : (Fin (n + 1) → Fin N),
            M_comm * (1 + C_A) ^ (n + 1) * ε ^ (n + 1) * ‖A‖ * (X.card : ℝ) ^ (n + 1) :=
          Finset.sum_le_sum fun μ _ => hterm μ
      _ = (N : ℝ) ^ (n + 1) * M_comm * (1 + C_A) ^ (n + 1) *
            ε ^ (n + 1) * ‖A‖ * (X.card : ℝ) ^ (n + 1) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
            nsmul_eq_mul]
          push_cast
          ring
  have hRem_int : ‖Rem_int‖ ≤
      (N : ℝ) ^ (n + 1) * M_comm * (1 + C_A) ^ (n + 1) *
        ε ^ (n + 1) * ‖A‖ * (X.card : ℝ) ^ (n + 1) := by
    have hbd : ∀ τ ∈ Set.uIoc (0 : ℝ) 1,
        ‖(((1 - τ) ^ n / (n.factorial : ℝ) : ℝ) : ℂ) •
          (NormedSpace.exp (((-τ : ℂ) * Complex.I) • S_N) *
            ((-Complex.I) ^ (n + 1) • adMat S_N (n + 1) O) *
            NormedSpace.exp (((τ : ℂ) * Complex.I) • S_N))‖ ≤
        ‖adMat S_N (n + 1) O‖ := by
      intro τ hτ
      rw [Set.uIoc_of_le zero_le_one] at hτ
      have h1τ_nn : 0 ≤ 1 - τ := sub_nonneg.mpr hτ.2
      have h1τ_le1 : 1 - τ ≤ 1 := by linarith [hτ.1]
      have hsc_le1 : ‖(((1 - τ) ^ n / (n.factorial : ℝ) : ℝ) : ℂ)‖ ≤ 1 := by
        rw [Complex.norm_real, Real.norm_of_nonneg (div_nonneg (pow_nonneg h1τ_nn n)
          (Nat.cast_nonneg _)), div_le_one (by exact_mod_cast Nat.factorial_pos n)]
        exact (pow_le_one₀ h1τ_nn h1τ_le1).trans
          (by exact_mod_cast Nat.succ_le_of_lt (Nat.factorial_pos n))
      have hU1 : ‖NormedSpace.exp (((-τ : ℂ) * Complex.I) • S_N)‖ ≤ 1 :=
        norm_exp_neg_I_mul_hermitian_le_one hS_N_herm τ
      have hU2 : ‖NormedSpace.exp (((τ : ℂ) * Complex.I) • S_N)‖ ≤ 1 := by
        simpa only [mul_comm Complex.I (τ : ℂ)] using
          norm_exp_I_mul_hermitian_le_one hS_N_herm τ
      have hmid : ‖(-Complex.I) ^ (n + 1) • adMat S_N (n + 1) O‖ = ‖adMat S_N (n + 1) O‖ := by
        rw [norm_smul, norm_pow, norm_neg, Complex.norm_I, one_pow, one_mul]
      rw [norm_smul]
      calc ‖(((1 - τ) ^ n / (n.factorial : ℝ) : ℝ) : ℂ)‖ *
            ‖NormedSpace.exp (((-τ : ℂ) * Complex.I) • S_N) *
              ((-Complex.I) ^ (n + 1) • adMat S_N (n + 1) O) *
              NormedSpace.exp (((τ : ℂ) * Complex.I) • S_N)‖
          ≤ 1 * (‖NormedSpace.exp (((-τ : ℂ) * Complex.I) • S_N)‖ *
              ‖(-Complex.I) ^ (n + 1) • adMat S_N (n + 1) O‖ *
              ‖NormedSpace.exp (((τ : ℂ) * Complex.I) • S_N)‖) := by
            gcongr
            exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _)
              (norm_nonneg _))
        _ ≤ 1 * (1 * ‖adMat S_N (n + 1) O‖ * 1) := by
            rw [hmid]; gcongr
        _ = ‖adMat S_N (n + 1) O‖ := by ring
    have hint_le : ‖Rem_int‖ ≤ ‖adMat S_N (n + 1) O‖ := by
      simpa [Rem_int, sub_zero] using intervalIntegral.norm_integral_le_of_norm_le_const hbd
    exact hint_le.trans hadMat_bound
  calc ‖(O * Pi_N).trace - (O * ρ).trace -
        ∑ j ∈ Finset.Icc 1 n, (ε ^ j : ℂ) *
          ((∑ r ∈ Finset.Icc 1 j, ((-Complex.I) ^ r / (r.factorial : ℂ)) •
            ∑ μ ∈ (Fintype.piFinset fun _ : Fin r => (Finset.univ : Finset (Fin n))).filter
              (fun μ => ∑ l : Fin r, ((μ l : ℕ) + 1) = j),
              iterCommMat (fun l => H_gen ⟨(μ l : ℕ), lt_of_lt_of_le (μ l).isLt hN⟩) O) *
            ρ).trace‖
      = ‖((Rem_poly + Rem_int) * ρ).trace‖ := by rw [hsub_eq]
    _ ≤ ‖Rem_poly + Rem_int‖ := norm_trace_mul_spectralGroundProj_le hK _
    _ ≤ ‖Rem_poly‖ + ‖Rem_int‖ := norm_add_le _ _
    _ ≤ (n : ℝ) * (N : ℝ) ^ (n + 1) * M_comm * (1 + C_A) ^ (n + 1) *
          ε ^ (n + 1) * ‖A‖ * (X.card : ℝ) ^ (n + 1) +
        (N : ℝ) ^ (n + 1) * M_comm * (1 + C_A) ^ (n + 1) *
          ε ^ (n + 1) * ‖A‖ * (X.card : ℝ) ^ (n + 1) := add_le_add hRem_poly hRem_int
    _ = C_tay * ε ^ (n + 1) * ‖A‖ * (X.card : ℝ) ^ (n + 1) := by
        dsimp only [C_tay]; ring

end TaylorVsResponse

end PaperLib.QuantumSpin
