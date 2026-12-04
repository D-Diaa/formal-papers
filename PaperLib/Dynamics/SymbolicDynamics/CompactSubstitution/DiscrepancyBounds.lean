/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Dynamics.SymbolicDynamics.CompactSubstitution.SpectralGap

/-!
# Subexponential Discrepancy Bounds for Compact Substitutions

Establishes existence and uniqueness of the normalized natural length function `ℓ` and positive
invariant frequency functional `ν`, proves the subexponential `θ(n) * r₂(ϱ) ^ n` discrepancy
asymptotics and unconditional `limsup` root bound for primitive quasi-compact continuous
substitutions `Dynamics.CompactSubstitution`, and provides the one-point `r = 1` witness and
concrete `Fin 3` sharpness witnesses (`Dynamics.zeroR2DiscrepancySubst` and
`Dynamics.jordanDiscrepancySubst`). All results are proved unconditionally under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `Dynamics.zeroR2DiscrepancySubst`: primitive constant-length substitution on `Fin 3` with
  Gelfand spectral radius `6` and subleading spectral radius `0`.
* `Dynamics.jordanDiscrepancySubst`: primitive constant-length substitution on `Fin 3` with
  Gelfand spectral radius `12` and a nontrivial `2 × 2` Jordan block at subleading eigenvalue `6`.

## Main results

* `Dynamics.CompactSubstitution.exists_normalized_naturalLength_and_freqFunctional`:
  existence and uniqueness of the normalized natural length function `ℓ` and positive invariant
  frequency functional `ν` (`ν 1 = 1`, `ν ℓ = 1`) with real Riesz projection identity.
* `Dynamics.CompactSubstitution.exists_subexponential_discrepancy_bound`,
  `Dynamics.CompactSubstitution.limsup_discrepancy_root_le`:
  subexponential `θ(n) * r₂ ^ n` discrepancy bound (for `0 < r₂`), unconditional `(r₂ + ε) ^ n`
  bound, and uniform `limsup` root bound.
* `Dynamics.gelfandRadius_unitIdSubst_substOp`: one-point `r = 1` spectral-radius witness.
* `Dynamics.zeroR2DiscrepancySubst_isPrimitive`,
  `Dynamics.zeroR2DiscrepancySubst_isQuasiCompactSubst`,
  `Dynamics.gelfandRadius_zeroR2DiscrepancySubst`,
  `Dynamics.subleadingRadius_zeroR2DiscrepancySubst`,
  `Dynamics.zeroR2DiscrepancySubst_discrepancy_pos`: sharpness witness for `r₂ = 0`.
* `Dynamics.jordanDiscrepancySubst_isPrimitive`,
  `Dynamics.jordanDiscrepancySubst_isQuasiCompactSubst`,
  `Dynamics.gelfandRadius_jordanDiscrepancySubst`,
  `Dynamics.subleadingRadius_jordanDiscrepancySubst`,
  `Dynamics.jordanDiscrepancySubst_discrepancy_linear_growth`: sharpness witness for linear Jordan
  growth in the subexponential prefactor `θ(n)`.

## References

* M. Queffélec, *Substitution Dynamical Systems — Spectral Analysis*, Springer, 2010,
  `doi:10.1007/978-3-642-11212-6`.
* M. Baake and U. Grimm, *Aperiodic Order*, Cambridge University Press, 2013,
  `doi:10.1017/cbo9781139025256`.
* H. Hennion, *Sur un théorème spectral et son application aux noyaux lipchitziens*, Proc. Amer.
  Math. Soc. **118** (1993), 627–634, `doi:10.1090/s0002-9939-1993-1129880-8`.
* H. Hennion and L. Hervé, *Limit Theorems for Markov Chains and Stochastic Properties of
  Dynamical Systems by Quasi-Compactness*, Springer, 2001, `doi:10.1007/b87874`.
* N. Mañibo, D. Rust, and J. J. Walton, *Spectral properties of substitutions on compact
  alphabets*, Bull. Lond. Math. Soc. **55** (2023), 2425–2445, `doi:10.1112/blms.12872`.
* N. Mañibo, D. Rust, and J. J. Walton, *Substitutions on compact alphabets*, J. Lond. Math.
  Soc. **111** (2025), `doi:10.1112/jlms.70123`.

## Tags

compact substitution, subleading spectral radius, discrepancy, frequency functional,
Perron–Frobenius
-/

public section

open Filter Topology

namespace Dynamics

namespace CompactSubstitution

section DiscrepancyBounds

variable {A : Type*} [TopologicalSpace A] [CompactSpace A]

private lemma completeSpace_continuousMap_complex : CompleteSpace C(A, ℂ) :=
  (ContinuousMap.isometryEquivBoundedOfCompact A ℂ).completeSpace

private lemma tendsto_smul_resolvent_pointRieszProjection [Nonempty A]
    {ϱ : CompactSubstitution A} (hprim : ϱ.IsPrimitive) (hqc : ϱ.IsQuasiCompactSubst) :
    let M_ℂ := ϱ.substOpComplex
    let r : ℝ := gelfandRadius ϱ.substOp
    let P := (M_ℂ.toLinearMap.toPMap ⊤).pointRieszProjection (r : ℂ)
    Tendsto (fun t : ℝ ↦ (t : ℂ) • (M_ℂ.toLinearMap.toPMap ⊤).resolvent ((r : ℂ) + t))
      (𝓝[>] 0) (𝓝 P) := by
  have : CompleteSpace C(A, ℂ) := completeSpace_continuousMap_complex (A := A)
  let M_ℂ := ϱ.substOpComplex; let r : ℝ := gelfandRadius ϱ.substOp
  let P := (M_ℂ.toLinearMap.toPMap ⊤).pointRieszProjection (r : ℂ)
  obtain ⟨ℓ₀, hℓ₀, _, _⟩ := exists_unique_naturalLengthFunction hprim hqc
  obtain ⟨hsp, _⟩ := simplePole_and_range_span hprim hqc hℓ₀
  obtain ⟨_, hiso, _, _, _, _, _, _⟩ := peripheral_rieszProjection_props hprim hqc
  obtain ⟨δ, hδ, hball⟩ := LinearPMap.isIsolatedSpectralPoint_iff.mp hiso
  obtain ⟨H, hH, hdecomp⟩ := LinearPMap.exists_analyticOnNhd_resolvent_eq_simplePole hsp hδ hball
  have hH_cont := (hH (r : ℂ) (Metric.mem_ball_self hδ)).continuousAt
  have hlim_z : Tendsto (fun z : ℂ ↦ (z - (r : ℂ)) • (M_ℂ.toLinearMap.toPMap ⊤).resolvent z)
      (𝓝[≠] (r : ℂ)) (𝓝 P) := by
    have hsub0 : Tendsto (fun z : ℂ ↦ z - (r : ℂ)) (𝓝[≠] (r : ℂ)) (𝓝 0) :=
      (sub_self (r : ℂ)) ▸ ((continuous_id.sub continuous_const).continuousAt
        (x := (r : ℂ))).tendsto.mono_left nhdsWithin_le_nhds
    have h0 : Tendsto (fun z : ℂ ↦ P + (z - (r : ℂ)) • H z) (𝓝[≠] (r : ℂ)) (𝓝 P) := by
      simpa using (tendsto_const_nhds (x := P)).add
        (hsub0.smul (hH_cont.tendsto.mono_left nhdsWithin_le_nhds))
    refine h0.congr' (eventually_of_mem
      (sdiff_mem_nhdsWithin_compl (Metric.ball_mem_nhds (r : ℂ) hδ) {(r : ℂ)}) fun z hz ↦ ?_)
    dsimp only; rw [hdecomp z hz, smul_add, smul_smul,
      mul_inv_cancel₀ (sub_ne_zero.mpr hz.2), one_smul]
  have htr : Tendsto (fun t : ℝ ↦ (r : ℂ) + (t : ℂ)) (𝓝[>] 0) (𝓝[≠] (r : ℂ)) := by
    rw [tendsto_nhdsWithin_iff]; refine ⟨?_, ?_⟩
    · have hc : Continuous (fun t : ℝ ↦ (r : ℂ) + (t : ℂ)) :=
        continuous_const.add Complex.continuous_ofReal
      simpa using (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t) heq
      rw [Set.mem_singleton_iff] at heq
      exact ht.ne' (Complex.ofReal_eq_zero.mp (by linear_combination heq : (t : ℂ) = 0))
  exact (hlim_z.comp htr).congr (fun t ↦ by simp [M_ℂ, r])

private lemma freqFunctional_unique [Nonempty A] {ϱ : CompactSubstitution A}
    (hprim : ϱ.IsPrimitive) (hqc : ϱ.IsQuasiCompactSubst)
    {ℓ : C(A, ℝ)} {ν ν' : StrongDual ℝ C(A, ℝ)} (hν1 : ν 1 = 1) (hν'1 : ν' 1 = 1)
    (hν'eig : ∀ f : C(A, ℝ), ν' (ϱ.substOp f) = gelfandRadius ϱ.substOp * ν' f)
    (hP_real : ∀ f : C(A, ℝ),
      (ϱ.substOpComplex.toLinearMap.toPMap ⊤).pointRieszProjection
        (gelfandRadius ϱ.substOp : ℂ) (ofRealContinuousMap A f) =
        ofRealContinuousMap A ((ν f) • ℓ)) :
    ν' = ν := by
  have : CompleteSpace C(A, ℂ) := completeSpace_continuousMap_complex (A := A)
  let M_ℂ := ϱ.substOpComplex; let r : ℝ := gelfandRadius ϱ.substOp
  let P := (M_ℂ.toLinearMap.toPMap ⊤).pointRieszProjection (r : ℂ); let T := M_ℂ * (1 - P)
  obtain ⟨_, _, _, _, _, _, _, hT_pow⟩ := peripheral_rieszProjection_props hprim hqc
  have hr_pos : 0 < r := lt_of_lt_of_le zero_lt_one ϱ.one_le_gelfandRadius_substOp
  let ρ := (ϱ.subleadingRadius + r) / 2
  have hρ_gt : gelfandRadius T < ρ := by
    rw [gelfandRadius_deflated_substOpComplex hprim hqc]
    dsimp [ρ]; linarith [subleadingRadius_lt_gelfandRadius hprim hqc]
  have hρ_lt : ρ < r := by dsimp [ρ]; linarith [subleadingRadius_lt_gelfandRadius hprim hqc]
  have hρ_nn : 0 ≤ ρ := (gelfandRadius_nonneg T).trans hρ_gt.le
  obtain ⟨K, _, hK⟩ := norm_pow_le_mul_pow_of_gelfandRadius_lt T hρ_gt
  have hν'_pow : ∀ (n : ℕ) (h : C(A, ℝ)), ν' ((ϱ.substOp ^ n) h) = r ^ n * ν' h := fun n h ↦ by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ', mul_apply_eq_comp, hν'eig, ih, pow_succ']; ring
  have hν'_eq : ∀ f : C(A, ℝ), ν' f = ν f * ν' ℓ := fun f ↦ by
    let h : C(A, ℝ) := f - (ν f) • ℓ
    have hM_h : ∀ n : ℕ, ofRealContinuousMap A ((ϱ.substOp ^ (n + 1)) h) =
        (T ^ (n + 1)) (ofRealContinuousMap A f) := fun n ↦ by
      rw [hT_pow n, mul_apply_eq_comp, sub_apply, one_apply_eq_self, hP_real f, ← map_sub,
        ϱ.substOpComplex_pow_ofRealContinuousMap]
    have hdecay : Tendsto (fun n : ℕ ↦ ‖ν'‖ * (K * ‖f‖ * (ρ / r) ^ (n + 1))) atTop (𝓝 0) := by
      have hp := (tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg hρ_nn hr_pos.le)
        ((div_lt_one hr_pos).mpr hρ_lt)).comp (tendsto_add_atTop_nat 1)
      simpa using (hp.const_mul (K * ‖f‖)).const_mul ‖ν'‖
    have hbound : ∀ n : ℕ, |ν' h| ≤ ‖ν'‖ * (K * ‖f‖ * (ρ / r) ^ (n + 1)) := fun n ↦ by
      have hr_pow_pos : 0 < r ^ (n + 1) := pow_pos hr_pos (n + 1)
      have hnorm_h : ‖(ϱ.substOp ^ (n + 1)) h‖ ≤ K * ρ ^ (n + 1) * ‖f‖ := by
        rw [← norm_ofRealContinuousMap, hM_h n]
        exact (ContinuousLinearMap.le_opNorm _ _).trans <| by
          rw [norm_ofRealContinuousMap]
          exact mul_le_mul_of_nonneg_right (hK (n + 1)) (norm_nonneg f)
      have h2 : r ^ (n + 1) * |ν' h| ≤ ‖ν'‖ * (K * ρ ^ (n + 1) * ‖f‖) := by
        rw [← abs_of_pos hr_pow_pos, ← abs_mul, ← hν'_pow (n + 1) h]
        exact (ContinuousLinearMap.le_opNorm ν' _).trans
          (mul_le_mul_of_nonneg_left hnorm_h (norm_nonneg ν'))
      have hdiv : (ρ / r) ^ (n + 1) * r ^ (n + 1) = ρ ^ (n + 1) := by
        rw [div_pow, div_mul_cancel₀ _ hr_pow_pos.ne']
      have h3 : |ν' h| * r ^ (n + 1) ≤ (‖ν'‖ * (K * ‖f‖ * (ρ / r) ^ (n + 1))) * r ^ (n + 1) := by
        calc |ν' h| * r ^ (n + 1) = r ^ (n + 1) * |ν' h| := mul_comm _ _
          _ ≤ ‖ν'‖ * (K * ρ ^ (n + 1) * ‖f‖) := h2
          _ = ‖ν'‖ * (K * ‖f‖) * ((ρ / r) ^ (n + 1) * r ^ (n + 1)) := by rw [hdiv]; ring
          _ = (‖ν'‖ * (K * ‖f‖ * (ρ / r) ^ (n + 1))) * r ^ (n + 1) := by ring
      exact le_of_mul_le_mul_right h3 hr_pow_pos
    have hh0 : ν' h = 0 :=
      abs_nonpos_iff.mp (ge_of_tendsto hdecay (Filter.Eventually.of_forall hbound))
    exact sub_eq_zero.mp (by simpa [h, map_sub, map_smul, smul_eq_mul] using hh0)
  have hν'_ℓ : ν' ℓ = 1 := by have h1 := hν'_eq 1; rw [hν'1, hν1, one_mul] at h1; exact h1.symm
  ext f; rw [hν'_eq f, hν'_ℓ, mul_one]

/-- Existence and uniqueness of the normalized natural length function `ℓ` and positive
invariant frequency functional `ν`, together with the real Riesz projection identity
`P_r (ofRealContinuousMap A f) = ofRealContinuousMap A ((ν f) • ℓ)`. -/
theorem exists_normalized_naturalLength_and_freqFunctional [Nonempty A]
    {ϱ : CompactSubstitution A} (hprim : ϱ.IsPrimitive) (hqc : ϱ.IsQuasiCompactSubst) :
    ∃ (ℓ : C(A, ℝ)) (ν : StrongDual ℝ C(A, ℝ)),
      ϱ.IsNaturalLengthFunction ℓ (gelfandRadius ϱ.substOp) ∧
      (∀ b : A, 0 < ℓ b) ∧
      ν 1 = 1 ∧
      ν ℓ = 1 ∧
      (∀ f : C(A, ℝ), (∀ b : A, 0 ≤ f b) → 0 ≤ ν f) ∧
      (∀ f : C(A, ℝ), ν (ϱ.substOp f) = gelfandRadius ϱ.substOp * ν f) ∧
      (∀ f : C(A, ℝ),
        (ϱ.substOpComplex.toLinearMap.toPMap ⊤).pointRieszProjection
          (gelfandRadius ϱ.substOp : ℂ) (ofRealContinuousMap A f) =
          ofRealContinuousMap A ((ν f) • ℓ)) ∧
      (∀ (ℓ' : C(A, ℝ)) (lam' : ℝ), ϱ.IsNaturalLengthFunction ℓ' lam' →
        lam' = gelfandRadius ϱ.substOp ∧ ∃ c : ℝ, 0 < c ∧ ℓ' = c • ℓ) ∧
      (∀ ν' : StrongDual ℝ C(A, ℝ), ν' 1 = 1 →
        (∀ f : C(A, ℝ), ν' (ϱ.substOp f) = gelfandRadius ϱ.substOp * ν' f) → ν' = ν) := by
  have : CompleteSpace C(A, ℂ) := completeSpace_continuousMap_complex (A := A)
  let M_ℂ := ϱ.substOpComplex; let M_ℝ := ϱ.substOp; let r : ℝ := gelfandRadius M_ℝ
  let P := (M_ℂ.toLinearMap.toPMap ⊤).pointRieszProjection (r : ℂ)
  -- Step 1: Extract `ℓ₀` with simple-pole Riesz range `ℂ · ℓ₀` and define coordinate `μ_ℂ`.
  obtain ⟨ℓ₀, hℓ₀, hℓ₀_pos, hℓ₀_uniq⟩ := exists_unique_naturalLengthFunction hprim hqc
  obtain ⟨_, hspan⟩ := simplePole_and_range_span hprim hqc hℓ₀
  have hr_pos : 0 < r := lt_of_lt_of_le zero_lt_one ϱ.one_le_gelfandRadius_substOp
  obtain ⟨_, hiso, _, _, _, _, hP_comm, _⟩ := peripheral_rieszProjection_props hprim hqc
  let b₀ := Classical.arbitrary A
  let μ_ℂ : StrongDual ℂ C(A, ℂ) := ((ℓ₀ b₀ : ℂ)⁻¹) • (ContinuousMap.evalCLM ℂ b₀).comp P
  have hP_formula : ∀ g : C(A, ℂ), P g = (μ_ℂ g) • ofRealContinuousMap A ℓ₀ := fun g ↦ by
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (hspan ▸ ⟨g, rfl⟩ :
      P g ∈ Submodule.span ℂ {ofRealContinuousMap A ℓ₀})
    have heval := congrArg (fun f : C(A, ℂ) ↦ f b₀) hc
    simp only [ContinuousMap.smul_apply, ofRealContinuousMap_apply, smul_eq_mul] at heval
    have hc_eq : c = μ_ℂ g := by
      simp only [μ_ℂ, smul_apply, ContinuousLinearMap.comp_apply, ContinuousMap.evalCLM_apply,
        smul_eq_mul, ← heval]
      rw [mul_comm c (ℓ₀ b₀ : ℂ), ← mul_assoc,
        inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr (hℓ₀_pos b₀).ne'), one_mul]
    rw [← hc, hc_eq]
  -- Step 2: Use radial resolvent limits `t ↘ 0` to prove reality and positivity of `μ_ℂ`.
  have hμ_real_nonneg : ∀ f : C(A, ℝ), (μ_ℂ (ofRealContinuousMap A f)).im = 0 ∧
      ((∀ b : A, 0 ≤ f b) → 0 ≤ (μ_ℂ (ofRealContinuousMap A f)).re) := fun f ↦ by
    have hlim_ev : Tendsto (fun t : ℝ ↦
        ((t : ℂ) * ((M_ℂ.toLinearMap.toPMap ⊤).resolvent ((r : ℂ) + t)
          (ofRealContinuousMap A f) b₀)) / (ℓ₀ b₀ : ℂ)) (𝓝[>] 0)
        (𝓝 (μ_ℂ (ofRealContinuousMap A f))) := by
      have h1 := ((ContinuousMap.evalCLM ℂ b₀).continuous.tendsto _).comp
        (((ContinuousLinearMap.apply ℂ C(A, ℂ) (ofRealContinuousMap A f)).continuous.tendsto
          _).comp (tendsto_smul_resolvent_pointRieszProjection hprim hqc))
      simp only [Function.comp_def, ContinuousMap.evalCLM_apply, ContinuousLinearMap.apply_apply,
        smul_apply, ContinuousMap.smul_apply, smul_eq_mul] at h1
      rw [hP_formula (ofRealContinuousMap A f), ContinuousMap.smul_apply,
        ofRealContinuousMap_apply, smul_eq_mul] at h1
      have h2 := h1.div_const (ℓ₀ b₀ : ℂ); dsimp only [M_ℂ, r]
      rwa [mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.mpr (hℓ₀_pos b₀).ne')] at h2
    have hcongr : Tendsto (fun t : ℝ ↦
        ((t * (resolvent M_ℝ (r + t) f b₀) / ℓ₀ b₀ : ℝ) : ℂ)) (𝓝[>] 0)
        (𝓝 (μ_ℂ (ofRealContinuousMap A f))) := by
      refine hlim_ev.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      have hgt : r < r + t := by linarith
      have hnorm_gt : r < ‖((r + t : ℝ) : ℂ)‖ := by
        rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]; exact hgt
      have hres_mem := (resolvent_eq_tsum_of_gelfandRadius_lt M_ℂ
        (by rwa [ϱ.gelfandRadius_substOpComplex])).1
      rw [show (r : ℂ) + (t : ℂ) = ((r + t : ℝ) : ℂ) by push_cast; rfl,
        ContinuousLinearMap.resolvent_toPMap_top M_ℂ hres_mem,
        resolvent_substOpComplex_ofReal ϱ hgt f, ofRealContinuousMap_apply]
      push_cast; rfl
    have him : (μ_ℂ (ofRealContinuousMap A f)).im = 0 := by
      have ht := (Complex.continuous_im.continuousAt
        (x := μ_ℂ (ofRealContinuousMap A f))).tendsto.comp hcongr
      simp only [Function.comp_def, Complex.ofReal_im, tendsto_const_nhds_iff] at ht
      exact ht.symm
    refine ⟨him, fun hf_nn ↦ ?_⟩
    have hre : Tendsto (fun t : ℝ ↦ t * resolvent M_ℝ (r + t) f b₀ / ℓ₀ b₀)
        (𝓝[>] 0) (𝓝 (μ_ℂ (ofRealContinuousMap A f)).re) := by
      have ht := (Complex.continuous_re.continuousAt
        (x := μ_ℂ (ofRealContinuousMap A f))).tendsto.comp hcongr
      simpa only [Function.comp_def, Complex.ofReal_re] using ht
    refine ge_of_tendsto hre ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    exact div_nonneg (mul_nonneg ht.le (resolvent_substOp_nonneg ϱ (by linarith) hf_nn b₀))
      (hℓ₀_pos b₀).le
  -- Step 3: Restrict to `μ_ℝ`, verify `μ_ℝ 1 > 0` and `M_ℝ`-invariance, and rescale to `(ℓ, ν)`.
  let μ_ℝ : StrongDual ℝ C(A, ℝ) :=
    (Complex.reCLM.comp (μ_ℂ.restrictScalars ℝ)).comp (ofRealContinuousMap A)
  have hμ_eq : ∀ f : C(A, ℝ), μ_ℂ (ofRealContinuousMap A f) = (μ_ℝ f : ℂ) := fun f ↦
    Complex.ext rfl (hμ_real_nonneg f).1
  have hμ_ℓ₀ : μ_ℝ ℓ₀ = 1 := by
    have hP_ℓ₀ : P (ofRealContinuousMap A ℓ₀) = ofRealContinuousMap A ℓ₀ := by
      obtain ⟨g, hg⟩ := (hspan ▸ Submodule.subset_span (Set.mem_singleton _) :
        ofRealContinuousMap A ℓ₀ ∈ LinearMap.range P.toLinearMap)
      rw [← hg]; change P (P g) = P g
      rw [← mul_apply_eq_comp, LinearPMap.pointRieszProjection_mul_self hiso]
    have hev := congrArg (fun f : C(A, ℂ) ↦ (f b₀).re) (hP_formula (ofRealContinuousMap A ℓ₀))
    rw [hP_ℓ₀, hμ_eq ℓ₀] at hev
    simp only [ofRealContinuousMap_apply, ContinuousMap.smul_apply, smul_eq_mul,
      ← Complex.ofReal_mul, Complex.ofReal_re] at hev
    exact mul_left_cancel₀ (hℓ₀_pos b₀).ne' (by linarith)
  have hμ_1_pos : 0 < μ_ℝ 1 := by
    have hnn := (hμ_real_nonneg (‖ℓ₀‖ • (1 : C(A, ℝ)) - ℓ₀)).2 fun b ↦ by
      simp only [ContinuousMap.sub_apply, ContinuousMap.smul_apply, ContinuousMap.one_apply,
        smul_eq_mul, mul_one, sub_nonneg]
      exact (le_abs_self (ℓ₀ b)).trans (ContinuousMap.norm_coe_le_norm ℓ₀ b)
    change 0 ≤ μ_ℝ (‖ℓ₀‖ • (1 : C(A, ℝ)) - ℓ₀) at hnn
    rw [map_sub, map_smul, smul_eq_mul, hμ_ℓ₀] at hnn; nlinarith [norm_nonneg ℓ₀]
  rcases (ϱ.isNaturalLengthFunction_iff ℓ₀ r).mp hℓ₀ with ⟨_, _, _, hℓ₀_eig⟩
  have hμ_eig : ∀ f : C(A, ℝ), μ_ℝ (ϱ.substOp f) = r * μ_ℝ f := fun f ↦ by
    have h1 : P (M_ℂ (ofRealContinuousMap A f)) = M_ℂ (P (ofRealContinuousMap A f)) := by
      rw [← mul_apply_eq_comp, ← hP_comm.eq, mul_apply_eq_comp]
    rw [ϱ.substOpComplex_ofRealContinuousMap, hP_formula (ofRealContinuousMap A (M_ℝ f)),
      hP_formula (ofRealContinuousMap A f), map_smul, ϱ.substOpComplex_ofRealContinuousMap,
      hℓ₀_eig] at h1
    have hev := congrArg (fun g : C(A, ℂ) ↦ (g b₀).re) h1
    simp only [ContinuousMap.smul_apply, ofRealContinuousMap_apply, smul_eq_mul, hμ_eq,
      ← Complex.ofReal_mul, Complex.ofReal_re] at hev
    exact mul_left_cancel₀ (hℓ₀_pos b₀).ne' (by linarith)
  let ν : StrongDual ℝ C(A, ℝ) := (μ_ℝ 1)⁻¹ • μ_ℝ
  let ℓ : C(A, ℝ) := (μ_ℝ 1) • ℓ₀
  have hℓ_spec : ϱ.IsNaturalLengthFunction ℓ r := (ϱ.isNaturalLengthFunction_iff ℓ r).mpr
    ⟨fun b ↦ mul_nonneg hμ_1_pos.le (hℓ₀_pos b).le, ⟨b₀, mul_pos hμ_1_pos (hℓ₀_pos b₀)⟩,
      hr_pos.ne', by change M_ℝ ((μ_ℝ 1) • ℓ₀) = r • ((μ_ℝ 1) • ℓ₀); rw [map_smul, hℓ₀_eig,
        smul_comm]⟩
  have hν_1 : ν 1 = 1 := by simp [ν, inv_mul_cancel₀ hμ_1_pos.ne']
  have hP_real : ∀ f : C(A, ℝ), P (ofRealContinuousMap A f) =
      ofRealContinuousMap A ((ν f) • ℓ) := fun f ↦ by
    rw [hP_formula (ofRealContinuousMap A f), hμ_eq f]; ext b
    simp only [ContinuousMap.smul_apply, ofRealContinuousMap_apply, smul_eq_mul, ν, ℓ, smul_apply]
    rw [← Complex.ofReal_mul]; congr 1; field_simp [hμ_1_pos.ne']
  refine ⟨ℓ, ν, hℓ_spec, fun b ↦ mul_pos hμ_1_pos (hℓ₀_pos b), hν_1,
    by simp [ν, ℓ, hμ_ℓ₀, mul_inv_cancel₀ hμ_1_pos.ne'],
    fun f hf ↦ mul_nonneg (inv_nonneg.mpr hμ_1_pos.le) ((hμ_real_nonneg f).2 hf),
    fun f ↦ by change (μ_ℝ 1)⁻¹ * μ_ℝ (ϱ.substOp f) = r * ((μ_ℝ 1)⁻¹ * μ_ℝ f); rw [hμ_eig f]; ring,
    hP_real, fun ℓ' lam' hℓ' ↦ ?_,
    fun ν' hν'1 hν'eig ↦ freqFunctional_unique hprim hqc hν_1 hν'1 hν'eig hP_real⟩
  obtain ⟨hlam', c, hc_pos, hce⟩ := hℓ₀_uniq ℓ' lam' hℓ'
  exact ⟨hlam', c / μ_ℝ 1, div_pos hc_pos hμ_1_pos,
    by rw [hce, smul_smul, div_mul_cancel₀ _ hμ_1_pos.ne']⟩

private lemma discrepancy_le_norm_deflated_pow [Nonempty A] {ϱ : CompactSubstitution A}
    (hprim : ϱ.IsPrimitive) (hqc : ϱ.IsQuasiCompactSubst)
    {ℓ : C(A, ℝ)} {ν : StrongDual ℝ C(A, ℝ)}
    (hℓ : ϱ.IsNaturalLengthFunction ℓ (gelfandRadius ϱ.substOp))
    (hν1 : ν 1 = 1) (hν_eig : ∀ f : C(A, ℝ), ν (ϱ.substOp f) = gelfandRadius ϱ.substOp * ν f)
    (hνℓ : ν ℓ = 1) :
    let P := (ϱ.substOpComplex.toLinearMap.toPMap ⊤).pointRieszProjection
      (gelfandRadius ϱ.substOp : ℂ)
    let T := ϱ.substOpComplex * (1 - P)
    (∀ (f : C(A, ℝ)), ‖f‖ ≤ 1 → ∀ (b : A),
      |ϱ.expectedSum ℓ ν f b 0 - ϱ.actualSum f b 0| ≤ 1 + ‖ℓ‖ * ‖ν‖) ∧
    (∀ (f : C(A, ℝ)), ‖f‖ ≤ 1 → ∀ (b : A) (n : ℕ), 1 ≤ n →
      |ϱ.expectedSum ℓ ν f b n - ϱ.actualSum f b n| ≤ ‖T ^ n‖) := by
  let P := (ϱ.substOpComplex.toLinearMap.toPMap ⊤).pointRieszProjection
    (gelfandRadius ϱ.substOp : ℂ)
  let T := ϱ.substOpComplex * (1 - P)
  obtain ⟨ℓ₀, ν₀, _, _, _, hν₀ℓ, _, _, hP_real₀, hℓ₀_uniq, hν₀_uniq⟩ :=
    exists_normalized_naturalLength_and_freqFunctional hprim hqc
  have hν_eq : ν = ν₀ := hν₀_uniq ν hν1 hν_eig
  have hℓ_eq : ℓ = ℓ₀ := by
    obtain ⟨_, c, _, hc⟩ := hℓ₀_uniq ℓ (gelfandRadius ϱ.substOp) hℓ
    have h1 : ν ℓ = c * ν₀ ℓ₀ := by rw [hν_eq, hc, map_smul, smul_eq_mul]
    rw [hνℓ, hν₀ℓ, mul_one] at h1; rw [hc, ← h1, one_smul]
  have hP_real : ∀ f : C(A, ℝ), P (ofRealContinuousMap A f) =
      ofRealContinuousMap A ((ν f) • ℓ) := fun f ↦ hν_eq ▸ hℓ_eq ▸ hP_real₀ f
  obtain ⟨_, _, _, _, _, _, _, hT_pow⟩ := peripheral_rieszProjection_props hprim hqc
  refine ⟨fun f hf b ↦ ?_, fun f hf b n hn ↦ ?_⟩
  · simp only [expectedSum_apply, actualSum_apply, pow_zero, one_mul]
    have h1 : ‖ν‖ * ‖f‖ ≤ ‖ν‖ := mul_le_of_le_one_right (norm_nonneg ν) hf
    calc |ℓ b * ν f - f b| ≤ |ℓ b| * |ν f| + |f b| := by rw [← abs_mul]; exact abs_sub _ _
      _ ≤ ‖ℓ‖ * (‖ν‖ * ‖f‖) + ‖f‖ := add_le_add (mul_le_mul (ContinuousMap.norm_coe_le_norm ℓ b)
          (ContinuousLinearMap.le_opNorm ν f) (abs_nonneg _) (norm_nonneg _))
          (ContinuousMap.norm_coe_le_norm f b)
      _ ≤ 1 + ‖ℓ‖ * ‖ν‖ := by nlinarith [norm_nonneg ℓ]
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
    have hdiff : (T ^ (k + 1)) (ofRealContinuousMap A f) = ofRealContinuousMap A
        ((ϱ.substOp ^ (k + 1)) f - ((gelfandRadius ϱ.substOp) ^ (k + 1) * ν f) • ℓ) := by
      dsimp only [T]; rw [hT_pow k, mul_apply_eq_comp, sub_apply, one_apply_eq_self, hP_real f,
        ← map_sub, ϱ.substOpComplex_pow_ofRealContinuousMap, map_sub, map_smul,
        hℓ.substOp_pow (k + 1), smul_smul, mul_comm (ν f)]
    have hpt : |ϱ.expectedSum ℓ ν f b (k + 1) - ϱ.actualSum f b (k + 1)| =
        ‖((T ^ (k + 1)) (ofRealContinuousMap A f)) b‖ := by
      rw [hdiff, ofRealContinuousMap_apply, Complex.norm_real, Real.norm_eq_abs,
        ContinuousMap.sub_apply, ContinuousMap.smul_apply, smul_eq_mul, expectedSum_apply,
        actualSum_apply, abs_sub_comm]; congr 1; ring
    rw [hpt]; exact (ContinuousMap.norm_coe_le_norm _ b).trans ((ContinuousLinearMap.le_opNorm _
      _).trans (by rw [norm_ofRealContinuousMap]; exact mul_le_of_le_one_right (norm_nonneg _) hf))

/-- **Subexponential Discrepancy Bounds**: for a primitive quasi-compact substitution `ϱ` on a
nonempty compact alphabet with normalized `(ℓ, ν)`:
1. When `0 < ϱ.subleadingRadius`, there exists `θ : ℕ → ℝ` strictly positive with
   `θ(n) ^ (1 / n) → 1` bounding `|Exp - Act| ≤ θ(n) * r₂(ϱ) ^ n` uniformly for `‖f‖ ≤ 1`.
2. Unconditionally (including `r₂(ϱ) = 0`), for every `ε > 0` there exists `C > 0` bounding
   `|Exp - Act| ≤ C * (r₂(ϱ) + ε) ^ n` uniformly for `‖f‖ ≤ 1`. -/
theorem exists_subexponential_discrepancy_bound [Nonempty A] {ϱ : CompactSubstitution A}
    (hprim : ϱ.IsPrimitive) (hqc : ϱ.IsQuasiCompactSubst)
    {ℓ : C(A, ℝ)} {ν : StrongDual ℝ C(A, ℝ)}
    (hℓ : ϱ.IsNaturalLengthFunction ℓ (gelfandRadius ϱ.substOp))
    (hν1 : ν 1 = 1) (hν_eig : ∀ f : C(A, ℝ), ν (ϱ.substOp f) = gelfandRadius ϱ.substOp * ν f)
    (hνℓ : ν ℓ = 1) :
    (0 < ϱ.subleadingRadius →
      ∃ θ : ℕ → ℝ, (∀ n : ℕ, 0 < θ n) ∧
        Tendsto (fun n : ℕ ↦ (θ n) ^ ((n : ℝ)⁻¹)) atTop (𝓝 1) ∧
        ∀ (f : C(A, ℝ)), ‖f‖ ≤ 1 → ∀ (b : A) (n : ℕ),
          |ϱ.expectedSum ℓ ν f b n - ϱ.actualSum f b n| ≤ θ n * ϱ.subleadingRadius ^ n) ∧
    (∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
      ∀ (f : C(A, ℝ)), ‖f‖ ≤ 1 → ∀ (b : A) (n : ℕ),
        |ϱ.expectedSum ℓ ν f b n - ϱ.actualSum f b n| ≤ C * (ϱ.subleadingRadius + ε) ^ n) := by
  let P := (ϱ.substOpComplex.toLinearMap.toPMap ⊤).pointRieszProjection
    (gelfandRadius ϱ.substOp : ℂ)
  let T := ϱ.substOpComplex * (1 - P)
  obtain ⟨h0, hge1⟩ := discrepancy_le_norm_deflated_pow hprim hqc hℓ hν1 hν_eig hνℓ
  have hrad_T : gelfandRadius T = ϱ.subleadingRadius :=
    gelfandRadius_deflated_substOpComplex hprim hqc
  refine ⟨fun hr₂ ↦ ?_, fun ε hε ↦ ?_⟩
  · -- Step 1: When `0 < r₂`, define `θ(n) = max(1, ‖T ^ n‖ / r₂ ^ n)` for `n ≥ 1`.
    let θ : ℕ → ℝ := fun n ↦
      if n = 0 then 1 + ‖ℓ‖ * ‖ν‖ else max 1 (‖T ^ n‖ / ϱ.subleadingRadius ^ n)
    refine ⟨θ, fun n ↦ ?_, ?_, fun f hf b n ↦ ?_⟩
    · by_cases hn : n = 0
      · simp only [θ, hn, ↓reduceIte]; positivity
      · simp only [θ, hn, ↓reduceIte]; exact lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    · have hmax : Tendsto (fun n : ℕ ↦ max 1 (‖T ^ n‖ ^ ((n : ℝ)⁻¹) / ϱ.subleadingRadius))
          atTop (𝓝 1) := by
        have hg := (tendsto_gelfandRadius T).div_const ϱ.subleadingRadius
        rw [hrad_T, div_self hr₂.ne'] at hg; simpa using (tendsto_const_nhds (x := (1 : ℝ))).max hg
      refine hmax.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hn0 : n ≠ 0 := by omega
      have hdiv : (‖T ^ n‖ / ϱ.subleadingRadius ^ n) ^ ((n : ℝ)⁻¹) =
          ‖T ^ n‖ ^ ((n : ℝ)⁻¹) / ϱ.subleadingRadius := by
        rw [Real.div_rpow (norm_nonneg _) (pow_pos hr₂ n).le, Real.pow_rpow_inv_natCast hr₂.le hn0]
      have hmax_eq : max 1 ((‖T ^ n‖ / ϱ.subleadingRadius ^ n) ^ ((n : ℝ)⁻¹)) =
          (max 1 (‖T ^ n‖ / ϱ.subleadingRadius ^ n)) ^ ((n : ℝ)⁻¹) := by
        rcases le_total 1 (‖T ^ n‖ / ϱ.subleadingRadius ^ n) with h1 | h1
        · rw [max_eq_right h1, max_eq_right]
          simpa using Real.rpow_le_rpow zero_le_one h1 (by positivity : (0 : ℝ) ≤ (n : ℝ)⁻¹)
        · rw [max_eq_left h1, Real.one_rpow, max_eq_left]
          simpa using Real.rpow_le_rpow (by positivity) h1 (by positivity : (0 : ℝ) ≤ (n : ℝ)⁻¹)
      simpa only [θ, hn0, ↓reduceIte, hdiv] using hmax_eq
    · by_cases hn : n = 0
      · subst hn; simpa [θ] using h0 f hf b
      · calc |ϱ.expectedSum ℓ ν f b n - ϱ.actualSum f b n| ≤ ‖T ^ n‖ := hge1 f hf b n (by omega)
          _ = (‖T ^ n‖ / ϱ.subleadingRadius ^ n) * ϱ.subleadingRadius ^ n :=
              (div_mul_cancel₀ _ (pow_pos hr₂ n).ne').symm
          _ ≤ θ n * ϱ.subleadingRadius ^ n := by
              gcongr; simp only [θ, hn, ↓reduceIte]; exact le_max_right _ _
  · -- Step 2: Unconditionally, bound `‖T ^ n‖ ≤ C₀ * (r₂ + ε) ^ n` and handle `n = 0`.
    obtain ⟨C₀, hC₀_pos, hC₀⟩ := norm_pow_le_mul_pow_of_gelfandRadius_lt T
      (r := ϱ.subleadingRadius + ε) (by rw [hrad_T]; linarith)
    refine ⟨max C₀ (1 + ‖ℓ‖ * ‖ν‖), lt_of_lt_of_le hC₀_pos (le_max_left _ _), fun f hf b n ↦ ?_⟩
    by_cases hn : n = 0
    · subst hn; simpa using (h0 f hf b).trans (le_max_right C₀ _)
    · exact (hge1 f hf b n (by omega)).trans ((hC₀ n).trans (mul_le_mul_of_nonneg_right
        (le_max_left _ _) (pow_nonneg (by linarith [ϱ.subleadingRadius_nonneg]) n)))

/-- **Uniform `limsup` root bound**: regardless of whether `ϱ.subleadingRadius` vanishes, the
`n`-th root of the uniform discrepancy over `‖f‖ ≤ 1` and `b ∈ A` has `limsup ≤ ϱ.subleadingRadius`.
-/
theorem limsup_discrepancy_root_le [Nonempty A] {ϱ : CompactSubstitution A}
    (hprim : ϱ.IsPrimitive) (hqc : ϱ.IsQuasiCompactSubst)
    {ℓ : C(A, ℝ)} {ν : StrongDual ℝ C(A, ℝ)}
    (hℓ : ϱ.IsNaturalLengthFunction ℓ (gelfandRadius ϱ.substOp))
    (hν1 : ν 1 = 1) (hν_eig : ∀ f : C(A, ℝ), ν (ϱ.substOp f) = gelfandRadius ϱ.substOp * ν f)
    (hνℓ : ν ℓ = 1) :
    Filter.limsup (fun n : ℕ ↦ (sSup {x : ℝ | ∃ (f : C(A, ℝ)) (b : A),
        ‖f‖ ≤ 1 ∧ x = |ϱ.expectedSum ℓ ν f b n - ϱ.actualSum f b n|}) ^ ((n : ℝ)⁻¹))
      atTop ≤ ϱ.subleadingRadius := by
  let d : ℕ → ℝ := fun n ↦ sSup {x : ℝ | ∃ (f : C(A, ℝ)) (b : A),
    ‖f‖ ≤ 1 ∧ x = |ϱ.expectedSum ℓ ν f b n - ϱ.actualSum f b n|}
  have hd_nn : ∀ n : ℕ, 0 ≤ d n := fun n ↦ by
    obtain ⟨C, _, hC⟩ :=
      (exists_subexponential_discrepancy_bound hprim hqc hℓ hν1 hν_eig hνℓ).2 1 zero_lt_one
    exact le_csSup ⟨C * (ϱ.subleadingRadius + 1) ^ n,
      by rintro x ⟨f, b, hf, rfl⟩; exact hC f hf b n⟩ ⟨0, Classical.arbitrary A, by simp, by simp⟩
  have hcobdd : atTop.IsCoboundedUnder (· ≤ ·) (fun n : ℕ ↦ (d n) ^ ((n : ℝ)⁻¹)) :=
    Filter.isCoboundedUnder_le_of_le atTop fun n ↦ Real.rpow_nonneg (hd_nn n) _
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨C, hC_pos, hC⟩ :=
    (exists_subexponential_discrepancy_bound hprim hqc hℓ hν1 hν_eig hνℓ).2 (ε / 2) (half_pos hε)
  have hC_lim : Tendsto (fun n : ℕ ↦ C ^ ((n : ℝ)⁻¹) * (ϱ.subleadingRadius + ε / 2))
      atTop (𝓝 (ϱ.subleadingRadius + ε / 2)) := by
    have hc := (Real.continuousAt_const_rpow hC_pos.ne').tendsto.comp
      (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
    simpa [Function.comp_def] using hc.mul_const (ϱ.subleadingRadius + ε / 2)
  refine Filter.limsup_le_of_le hcobdd ?_
  filter_upwards [eventually_ge_atTop 1, hC_lim.eventually (Iic_mem_nhds
    (by linarith : ϱ.subleadingRadius + ε / 2 < ϱ.subleadingRadius + ε))] with n hn hCn
  have hr₂_nn : 0 ≤ ϱ.subleadingRadius + ε / 2 := by linarith [ϱ.subleadingRadius_nonneg]
  have hd_le : d n ≤ C * (ϱ.subleadingRadius + ε / 2) ^ n :=
    csSup_le ⟨0, 0, Classical.arbitrary A, by simp, by simp⟩ fun x ⟨f, b, hf, hxf⟩ ↦
      hxf ▸ hC f hf b n
  calc (d n) ^ ((n : ℝ)⁻¹) ≤ (C * (ϱ.subleadingRadius + ε / 2) ^ n) ^ ((n : ℝ)⁻¹) :=
        Real.rpow_le_rpow (hd_nn n) hd_le (by positivity)
    _ = C ^ ((n : ℝ)⁻¹) * (ϱ.subleadingRadius + ε / 2) := by
        rw [Real.mul_rpow hC_pos.le (pow_nonneg hr₂_nn n),
          Real.pow_rpow_inv_natCast hr₂_nn (by omega)]
    _ ≤ ϱ.subleadingRadius + ε := hCn

end DiscrepancyBounds

end CompactSubstitution

section SharpnessWitnesses

/-- On the one-point alphabet `Unit`, the real substitution operator of `unitIdSubst` has Gelfand
spectral radius `1`. -/
theorem gelfandRadius_unitIdSubst_substOp : gelfandRadius unitIdSubst.substOp = 1 := by
  rw [← unitIdSubst.gelfandRadius_substOpComplex, gelfandRadius_unitIdSubst_substOpComplex]

private lemma fin3_cases (b : Fin 3) : b = 0 ∨ b = 1 ∨ b = 2 := by fin_cases b <;> simp

private lemma isQuasiCompactSubst_fin3 (ϱ : CompactSubstitution (Fin 3)) :
    ϱ.IsQuasiCompactSubst := by
  rw [ϱ.isQuasiCompactSubst_iff_essentialSpectralRadiusReal_lt]
  have : FiniteDimensional ℂ C(Fin 3, ℂ) := FiniteDimensional.of_injective
    { toFun := fun f i ↦ f i, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    fun _ _ h ↦ ContinuousMap.ext fun i ↦ congrFun h i
  rw [ContinuousLinearMap.essentialSpectralRadiusReal_of_isCompactOperator
    (LinearMap.HasFiniteRange.isCompactOperator (Module.Finite.iff_fg.mp inferInstance))]
  exact lt_of_lt_of_le zero_lt_one ϱ.one_le_gelfandRadius_substOp

private lemma fin3_isPrimitive_of_one_mem (ϱ : CompactSubstitution (Fin 3))
    (h1 : ∀ b : Fin 3, (1 : Fin 3) ∈ ϱ.word b) (hx : ∀ x : Fin 3, x ∈ ϱ.word 1) :
    ϱ.IsPrimitive := by
  rw [CompactSubstitution.isPrimitive_iff]
  refine fun U _ ⟨x, hxU⟩ ↦ ⟨2, fun b ↦ ⟨x, ?_, hxU⟩⟩
  rw [CompactSubstitution.wordIter_succ', List.mem_flatMap]
  exact ⟨1, h1 b, by simpa [CompactSubstitution.wordIter_one] using hx x⟩

private lemma spectrum_subset_of_cubic_annihilate {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] (M : E →L[ℂ] E) (c₂ c₁ c₀ : ℂ)
    (hpoly : M ^ 3 - c₂ • M ^ 2 + c₁ • M - c₀ • (1 : E →L[ℂ] E) = 0) :
    spectrum ℂ M ⊆ {z : ℂ | z ^ 3 - c₂ * z ^ 2 + c₁ * z - c₀ = 0} := fun z hz ↦ by
  by_contra hne
  let p : ℂ := z ^ 3 - c₂ * z ^ 2 + c₁ * z - c₀
  let S : E →L[ℂ] E := (z ^ 2 - c₂ * z + c₁) • 1 + (z - c₂) • M + M ^ 2
  let Q : E →L[ℂ] E := p⁻¹ • S
  have hMQ : M * Q = Q * M := by
    dsimp only [Q, S]
    simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, one_mul, mul_one, pow_two]
    simp only [mul_assoc]
  have hQM : (z • (1 : E →L[ℂ] E) - M) * Q = Q * (z • (1 : E →L[ℂ] E) - M) := by
    simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, hMQ]
  have hM3 : M ^ 3 = c₂ • M ^ 2 - c₁ • M + c₀ • (1 : E →L[ℂ] E) :=
    eq_of_sub_eq_zero <| by rw [← hpoly]; abel
  have hprod : (z • (1 : E →L[ℂ] E) - M) * S = p • (1 : E →L[ℂ] E) := by
    have hexp : (z • (1 : E →L[ℂ] E) - M) * S =
        (z ^ 3 - c₂ * z ^ 2 + c₁ * z) • (1 : E →L[ℂ] E) - c₁ • M + c₂ • M ^ 2 - M ^ 3 := by
      dsimp only [S]
      simp only [mul_add, mul_smul_comm, mul_one, sub_mul, smul_mul_assoc, one_mul,
        smul_sub, smul_smul, ← pow_two, ← pow_succ']
      rw [show (2 : ℕ) + 1 = 3 from rfl,
        show (z ^ 2 - c₂ * z + c₁) * z = z ^ 3 - c₂ * z ^ 2 + c₁ * z by ring,
        show (z ^ 2 - c₂ * z + c₁) • M = (z ^ 2 - c₂ * z) • M + c₁ • M by rw [← add_smul],
        show (z - c₂) • M ^ 2 = z • M ^ 2 - c₂ • M ^ 2 by rw [← sub_smul]]
      abel
    rw [hexp, hM3]; dsimp only [p]; simp only [add_smul, sub_smul]; abel
  have hleft : (algebraMap ℂ (E →L[ℂ] E) z - M) * Q = 1 := by
    rw [Algebra.algebraMap_eq_smul_one]; change (z • (1 : E →L[ℂ] E) - M) * (p⁻¹ • S) = 1
    rw [mul_smul_comm, hprod, smul_smul, inv_mul_cancel₀ hne, one_smul]
  have hright : Q * (algebraMap ℂ (E →L[ℂ] E) z - M) = 1 := by
    rw [Algebra.algebraMap_eq_smul_one, ← hQM, ← Algebra.algebraMap_eq_smul_one]; exact hleft
  exact hz (spectrum.mem_resolventSet_of_left_right_inverse hleft hright)

private lemma fin3_subleadingRadius_le_of_cubic (ϱ : CompactSubstitution (Fin 3))
    (c₂ c₁ c₀ : ℂ) {s : ℝ} (hs : 0 ≤ s)
    (hpoly : ∀ (f : C(Fin 3, ℂ)) (b : Fin 3),
      (ϱ.substOpComplex ^ 3) f b - c₂ * (ϱ.substOpComplex ^ 2) f b +
        c₁ * ϱ.substOpComplex f b - c₀ * f b = 0)
    (hroots : ∀ z : ℂ, z ^ 3 - c₂ * z ^ 2 + c₁ * z - c₀ = 0 →
      z = (gelfandRadius ϱ.substOp : ℂ) ∨ ‖z‖ ≤ s) :
    ϱ.subleadingRadius ≤ s := by
  have hM : ϱ.substOpComplex ^ 3 - c₂ • ϱ.substOpComplex ^ 2 +
      c₁ • ϱ.substOpComplex - c₀ • 1 = 0 := by
    ext f b
    simpa [sub_apply, add_apply, smul_apply, zero_apply, ContinuousMap.sub_apply,
      ContinuousMap.add_apply, ContinuousMap.smul_apply, ContinuousMap.zero_apply,
      one_apply_eq_self, smul_eq_mul] using hpoly f b
  have hspec := spectrum_subset_of_cubic_annihilate ϱ.substOpComplex c₂ c₁ c₀ hM
  rw [CompactSubstitution.subleadingRadius_def]
  refine csSup_le (Set.insert_nonempty 0 _) ?_
  rintro x (rfl | ⟨z, ⟨hz_spec, hz_ne⟩, rfl⟩)
  · exact hs
  · rcases hroots z (hspec hz_spec) with rfl | hz
    · exact (hz_ne rfl).elim
    · exact hz

private noncomputable def fin3AvgFunctional : StrongDual ℝ C(Fin 3, ℝ) :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ (f 0 + f 1 + f 2) / 3
      map_add' := fun _ _ ↦ by simp; ring
      map_smul' := fun _ _ ↦ by simp; ring }
    1 fun f ↦ by
      rw [one_mul]; change |(f 0 + f 1 + f 2) / 3| ≤ ‖f‖
      rw [abs_div, show |(3 : ℝ)| = 3 by norm_num, div_le_iff₀ (by norm_num)]
      have h0 : |f 0| ≤ ‖f‖ := by simpa only [Real.norm_eq_abs] using f.norm_coe_le_norm 0
      have h1 : |f 1| ≤ ‖f‖ := by simpa only [Real.norm_eq_abs] using f.norm_coe_le_norm 1
      have h2 : |f 2| ≤ ‖f‖ := by simpa only [Real.norm_eq_abs] using f.norm_coe_le_norm 2
      have hsum : |f 0 + f 1 + f 2| ≤ 3 * ‖f‖ :=
        (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans (by linarith))
      linarith

private lemma fin3AvgFunctional_apply (f : C(Fin 3, ℝ)) :
    fin3AvgFunctional f = (f 0 + f 1 + f 2) / 3 := rfl

private lemma fin3AvgFunctional_one : fin3AvgFunctional (1 : C(Fin 3, ℝ)) = 1 := by
  rw [fin3AvgFunctional_apply]; norm_num

private lemma fin3_constOne_naturalLength (ϱ : CompactSubstitution (Fin 3)) (r : ℝ)
    (hr : r ≠ 0) (heig : ϱ.substOp 1 = r • 1) :
    ϱ.IsNaturalLengthFunction (1 : C(Fin 3, ℝ)) r :=
  (ϱ.isNaturalLengthFunction_iff 1 r).mpr ⟨fun _ ↦ zero_le_one, ⟨0, zero_lt_one⟩, hr, heig⟩

/-- Primitive constant-length substitution on `Fin 3` with incidence matrix
`[[3, 3, 0], [1, 1, 4], [2, 2, 2]]`, having `r = 6` and `r₂ = 0`. -/
@[expose] def zeroR2DiscrepancySubst : CompactSubstitution (Fin 3) :=
  CompactSubstitution.ofDiscrete
    (fun b ↦ match b with
      | 0 => [0, 0, 0, 1, 1, 1] | 1 => [0, 1, 2, 2, 2, 2] | 2 => [0, 0, 1, 1, 2, 2])
    (fun b ↦ by fin_cases b <;> simp)

private lemma zeroR2_substOp (f : C(Fin 3, ℝ)) (b : Fin 3) :
    zeroR2DiscrepancySubst.substOp f b = match b with
      | 0 => 3 * f 0 + 3 * f 1 | 1 => f 0 + f 1 + 4 * f 2 | 2 => 2 * f 0 + 2 * f 1 + 2 * f 2 := by
  fin_cases b <;>
    simp [zeroR2DiscrepancySubst, CompactSubstitution.substOp_apply] <;> ring

private lemma zeroR2_substOpComplex (f : C(Fin 3, ℂ)) (b : Fin 3) :
    zeroR2DiscrepancySubst.substOpComplex f b = match b with
      | 0 => 3 * f 0 + 3 * f 1 | 1 => f 0 + f 1 + 4 * f 2 | 2 => 2 * f 0 + 2 * f 1 + 2 * f 2 := by
  fin_cases b <;>
    simp [zeroR2DiscrepancySubst, CompactSubstitution.substOpComplex_apply] <;> ring

/-- `zeroR2DiscrepancySubst` is primitive. -/
theorem zeroR2DiscrepancySubst_isPrimitive : zeroR2DiscrepancySubst.IsPrimitive :=
  fin3_isPrimitive_of_one_mem zeroR2DiscrepancySubst
    (fun b ↦ by fin_cases b <;> simp [zeroR2DiscrepancySubst])
    (fun x ↦ by fin_cases x <;> simp [zeroR2DiscrepancySubst])

/-- `zeroR2DiscrepancySubst` is quasi-compact. -/
theorem zeroR2DiscrepancySubst_isQuasiCompactSubst : zeroR2DiscrepancySubst.IsQuasiCompactSubst :=
  isQuasiCompactSubst_fin3 zeroR2DiscrepancySubst

private lemma zeroR2_natLen : zeroR2DiscrepancySubst.IsNaturalLengthFunction (1 : C(Fin 3, ℝ)) 6 :=
  fin3_constOne_naturalLength zeroR2DiscrepancySubst 6 (by norm_num) <| by
    ext b; rw [zeroR2_substOp]; fin_cases b <;> norm_num

/-- `zeroR2DiscrepancySubst` has Gelfand spectral radius `6`. -/
theorem gelfandRadius_zeroR2DiscrepancySubst : gelfandRadius zeroR2DiscrepancySubst.substOp = 6 :=
  (zeroR2_natLen.eq_gelfandRadius_of_isPrimitive zeroR2DiscrepancySubst_isPrimitive).symm

/-- `zeroR2DiscrepancySubst` has subleading spectral radius `0`. -/
theorem subleadingRadius_zeroR2DiscrepancySubst : zeroR2DiscrepancySubst.subleadingRadius = 0 := by
  refine le_antisymm (fin3_subleadingRadius_le_of_cubic zeroR2DiscrepancySubst 6 0 0 le_rfl
    (fun f b ↦ ?_) (fun z hz ↦ ?_)) zeroR2DiscrepancySubst.subleadingRadius_nonneg
  · simp only [pow_succ', pow_zero, mul_apply_eq_comp, one_apply_eq_self]
    rcases fin3_cases b with rfl | rfl | rfl <;> simp only [zeroR2_substOpComplex] <;> ring
  · rcases mul_eq_zero.mp (by linear_combination hz : z ^ 2 * (z - 6) = 0) with hz2 | hz6
    · right; simp [eq_zero_of_pow_eq_zero hz2]
    · left; rw [gelfandRadius_zeroR2DiscrepancySubst]; exact sub_eq_zero.mp hz6

/-- Sharpness of `0 < ϱ.subleadingRadius`: `zeroR2DiscrepancySubst` has `subleadingRadius = 0`
yet strictly positive discrepancy at `n = 1`, refuting any multiplicative bound `θ(n) * r₂ ^ n`. -/
theorem zeroR2DiscrepancySubst_discrepancy_pos :
    ∃ (ℓ : C(Fin 3, ℝ)) (ν : StrongDual ℝ C(Fin 3, ℝ)),
      zeroR2DiscrepancySubst.IsNaturalLengthFunction ℓ
        (gelfandRadius zeroR2DiscrepancySubst.substOp) ∧
      ν 1 = 1 ∧
      (∀ g : C(Fin 3, ℝ), ν (zeroR2DiscrepancySubst.substOp g) =
        gelfandRadius zeroR2DiscrepancySubst.substOp * ν g) ∧
      ν ℓ = 1 ∧
      ∃ (f : C(Fin 3, ℝ)) (b : Fin 3), ‖f‖ ≤ 1 ∧
        0 < |zeroR2DiscrepancySubst.expectedSum ℓ ν f b 1 -
          zeroR2DiscrepancySubst.actualSum f b 1| ∧
        ¬ ∃ θ : ℕ → ℝ, ∀ (g : C(Fin 3, ℝ)) (c : Fin 3) (n : ℕ), ‖g‖ ≤ 1 →
          |zeroR2DiscrepancySubst.expectedSum ℓ ν g c n -
            zeroR2DiscrepancySubst.actualSum g c n| ≤
            θ n * zeroR2DiscrepancySubst.subleadingRadius ^ n := by
  let f : C(Fin 3, ℝ) := ⟨![1, 0, 0], continuous_of_discreteTopology⟩
  have hf_norm : ‖f‖ ≤ 1 :=
    (ContinuousMap.norm_le f zero_le_one).2 fun i ↦ by fin_cases i <;> norm_num [f]
  have hdisc : |zeroR2DiscrepancySubst.expectedSum 1 fin3AvgFunctional f 0 1 -
      zeroR2DiscrepancySubst.actualSum f 0 1| = 1 := by
    simp only [CompactSubstitution.expectedSum_apply, CompactSubstitution.actualSum_apply,
      gelfandRadius_zeroR2DiscrepancySubst, pow_one, ContinuousMap.one_apply, mul_one,
      fin3AvgFunctional_apply, zeroR2_substOp, f, ContinuousMap.coe_mk]; norm_num
  refine ⟨1, fin3AvgFunctional, gelfandRadius_zeroR2DiscrepancySubst ▸ zeroR2_natLen,
    fin3AvgFunctional_one, fun g ↦ by
      rw [gelfandRadius_zeroR2DiscrepancySubst]; simp only [fin3AvgFunctional_apply, zeroR2_substOp]
      ring,
    fin3AvgFunctional_one, f, 0, hf_norm, by linarith, fun ⟨θ, hθ⟩ ↦ ?_⟩
  have hbad := hθ f 0 1 hf_norm
  rw [hdisc, subleadingRadius_zeroR2DiscrepancySubst, pow_one, mul_zero] at hbad; linarith

/-- Primitive constant-length substitution on `Fin 3` with incidence matrix
`[[9, 3, 0], [1, 7, 4], [2, 2, 8]]`, having `r = 12` and a nontrivial `2 × 2` Jordan block at
subleading eigenvalue `6`. -/
@[expose] def jordanDiscrepancySubst : CompactSubstitution (Fin 3) :=
  CompactSubstitution.ofDiscrete
    (fun b ↦ match b with
      | 0 => List.replicate 9 0 ++ List.replicate 3 1
      | 1 => [0] ++ List.replicate 7 1 ++ List.replicate 4 2
      | 2 => [0, 0, 1, 1] ++ List.replicate 8 2)
    (fun b ↦ by fin_cases b <;> simp)

private lemma jordan_substOp (f : C(Fin 3, ℝ)) (b : Fin 3) :
    jordanDiscrepancySubst.substOp f b = match b with
      | 0 => 9 * f 0 + 3 * f 1
      | 1 => f 0 + 7 * f 1 + 4 * f 2
      | 2 => 2 * f 0 + 2 * f 1 + 8 * f 2 := by
  fin_cases b <;> simp [jordanDiscrepancySubst, CompactSubstitution.substOp_apply] <;> ring

private lemma jordan_substOpComplex (f : C(Fin 3, ℂ)) (b : Fin 3) :
    jordanDiscrepancySubst.substOpComplex f b = match b with
      | 0 => 9 * f 0 + 3 * f 1
      | 1 => f 0 + 7 * f 1 + 4 * f 2
      | 2 => 2 * f 0 + 2 * f 1 + 8 * f 2 := by
  fin_cases b <;>
    simp [jordanDiscrepancySubst, CompactSubstitution.substOpComplex_apply] <;> ring

/-- `jordanDiscrepancySubst` is primitive. -/
theorem jordanDiscrepancySubst_isPrimitive : jordanDiscrepancySubst.IsPrimitive :=
  fin3_isPrimitive_of_one_mem jordanDiscrepancySubst
    (fun b ↦ by fin_cases b <;> simp [jordanDiscrepancySubst])
    (fun x ↦ by fin_cases x <;> simp [jordanDiscrepancySubst])

/-- `jordanDiscrepancySubst` is quasi-compact. -/
theorem jordanDiscrepancySubst_isQuasiCompactSubst : jordanDiscrepancySubst.IsQuasiCompactSubst :=
  isQuasiCompactSubst_fin3 jordanDiscrepancySubst

private lemma jordan_natLen : jordanDiscrepancySubst.IsNaturalLengthFunction (1 : C(Fin 3, ℝ)) 12 :=
  fin3_constOne_naturalLength jordanDiscrepancySubst 12 (by norm_num) <| by
    ext b; rw [jordan_substOp]; fin_cases b <;> norm_num

/-- `jordanDiscrepancySubst` has Gelfand spectral radius `12`. -/
theorem gelfandRadius_jordanDiscrepancySubst : gelfandRadius jordanDiscrepancySubst.substOp = 12 :=
  (jordan_natLen.eq_gelfandRadius_of_isPrimitive jordanDiscrepancySubst_isPrimitive).symm

/-- `jordanDiscrepancySubst` has subleading spectral radius `6`. -/
theorem subleadingRadius_jordanDiscrepancySubst : jordanDiscrepancySubst.subleadingRadius = 6 := by
  let M := jordanDiscrepancySubst.substOpComplex
  let u₁ : C(Fin 3, ℂ) := ⟨![1, -1, 0], continuous_of_discreteTopology⟩
  have hu₁_eig : M u₁ = (6 : ℂ) • u₁ := by
    ext b; rcases fin3_cases b with rfl | rfl | rfl <;>
      simp only [M, jordan_substOpComplex, u₁, ContinuousMap.smul_apply,
        ContinuousMap.coe_mk, smul_eq_mul] <;> norm_num
  have h6_mem : (6 : ℂ) ∈ spectrum ℂ M := by
    rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one]; intro hu
    have hu₁_ne : u₁ ≠ 0 := fun h0 ↦ by simpa [u₁] using congrArg (fun f : C(Fin 3, ℂ) ↦ f 0) h0
    exact hu₁_ne ((ContinuousLinearMap.isUnit_iff_bijective.mp hu).injective (by simp [hu₁_eig]))
  refine le_antisymm (fin3_subleadingRadius_le_of_cubic jordanDiscrepancySubst 24 180 432
    (by norm_num) (fun f b ↦ ?_) (fun z hz ↦ ?_)) ?_
  · simp only [pow_succ', pow_zero, mul_apply_eq_comp, one_apply_eq_self]
    rcases fin3_cases b with rfl | rfl | rfl <;> simp only [jordan_substOpComplex] <;> ring
  · rcases mul_eq_zero.mp (by linear_combination hz : (z - 12) * (z - 6) ^ 2 = 0) with hz12 | hz6
    · left; rw [gelfandRadius_jordanDiscrepancySubst]; exact sub_eq_zero.mp hz12
    · right; rw [sub_eq_zero.mp (eq_zero_of_pow_eq_zero hz6)]; norm_num
  · have hne : (6 : ℂ) ≠ (gelfandRadius jordanDiscrepancySubst.substOp : ℂ) := by
      rw [gelfandRadius_jordanDiscrepancySubst]; norm_num
    simpa using jordanDiscrepancySubst.norm_le_subleadingRadius_of_mem_spectrum_ne h6_mem hne

/-- Sharpness of subexponential `θ(n)`: `jordanDiscrepancySubst` exhibits linear growth
`((n + 1) / 2) * r₂ ^ n` of the discrepancy, forcing `(n + 1) / 2 ≤ θ n` for every uniform
discrepancy bound `θ(n) * r₂ ^ n`. -/
theorem jordanDiscrepancySubst_discrepancy_linear_growth :
    ∃ (ℓ : C(Fin 3, ℝ)) (ν : StrongDual ℝ C(Fin 3, ℝ)),
      jordanDiscrepancySubst.IsNaturalLengthFunction ℓ
        (gelfandRadius jordanDiscrepancySubst.substOp) ∧
      ν 1 = 1 ∧
      (∀ g : C(Fin 3, ℝ), ν (jordanDiscrepancySubst.substOp g) =
        gelfandRadius jordanDiscrepancySubst.substOp * ν g) ∧
      ν ℓ = 1 ∧
      ∃ (f : C(Fin 3, ℝ)) (b : Fin 3), ‖f‖ ≤ 1 ∧
        ∀ n : ℕ,
          |jordanDiscrepancySubst.expectedSum ℓ ν f b n -
            jordanDiscrepancySubst.actualSum f b n| =
            ((n + 1 : ℝ) / 2) * jordanDiscrepancySubst.subleadingRadius ^ n := by
  -- Step 1: Construct the generalized eigenspace basis `u₁` (eigenvector) and `u₂` (Jordan vector)
  -- at eigenvalue `6`, with `fin3AvgFunctional u₂ = 0`.
  let u₁ : C(Fin 3, ℝ) := ⟨![1, -1, 0], continuous_of_discreteTopology⟩
  let u₂ : C(Fin 3, ℝ) := ⟨![1, 1, -2], continuous_of_discreteTopology⟩
  let f : C(Fin 3, ℝ) := (1 / 2 : ℝ) • u₂
  have hf_norm : ‖f‖ ≤ 1 :=
    (ContinuousMap.norm_le f zero_le_one).2 fun i ↦ by fin_cases i <;> simp [f, u₂] <;> norm_num
  have hu₁_eig : jordanDiscrepancySubst.substOp u₁ = (6 : ℝ) • u₁ := by
    ext b; rw [jordan_substOp]; fin_cases b <;> simp [u₁] <;> norm_num
  have hu₂_eig : jordanDiscrepancySubst.substOp u₂ = (6 : ℝ) • u₂ + (6 : ℝ) • u₁ := by
    ext b; rw [jordan_substOp]; fin_cases b <;> simp [u₁, u₂] <;> norm_num
  have hiter_u₂ : ∀ n : ℕ, (jordanDiscrepancySubst.substOp ^ n) u₂ =
      (6 : ℝ) ^ n • u₂ + ((n : ℝ) * (6 : ℝ) ^ n) • u₁ := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', mul_apply_eq_comp, ih, map_add, map_smul, map_smul, hu₂_eig, hu₁_eig]
      ext b; simp only [ContinuousMap.add_apply, ContinuousMap.smul_apply, smul_eq_mul]
      push_cast; ring
  -- Step 2: Evaluate expected and actual sums at `f = (1/2) • u₂` and `b = 0`.
  refine ⟨1, fin3AvgFunctional, gelfandRadius_jordanDiscrepancySubst ▸ jordan_natLen,
    fin3AvgFunctional_one, fun g ↦ by
      rw [gelfandRadius_jordanDiscrepancySubst]; simp only [fin3AvgFunctional_apply, jordan_substOp]
      ring,
    fin3AvgFunctional_one, f, 0, hf_norm, fun n ↦ ?_⟩
  rw [CompactSubstitution.expectedSum_apply, CompactSubstitution.actualSum_apply,
    show fin3AvgFunctional f = 0 by simp [f, u₂, fin3AvgFunctional_apply]; norm_num,
    mul_zero, zero_sub, abs_neg, show f = (1 / 2 : ℝ) • u₂ from rfl, map_smul, hiter_u₂ n,
    subleadingRadius_jordanDiscrepancySubst]
  have heval : (((1 / 2 : ℝ) • ((6 : ℝ) ^ n • u₂ + ((n : ℝ) * (6 : ℝ) ^ n) • u₁)) 0) =
      ((n + 1 : ℝ) / 2) * (6 : ℝ) ^ n := by
    simp only [ContinuousMap.smul_apply, ContinuousMap.add_apply, smul_eq_mul, u₁, u₂,
      ContinuousMap.coe_mk, Matrix.cons_val_zero]; ring
  rw [heval, abs_of_nonneg (by positivity)]

end SharpnessWitnesses

end Dynamics
