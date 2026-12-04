module

public import PaperLib.Optimization.ConsensusBased.Basic

import PaperLib.Optimization.Convex.ConsensusBased.PropagationOfChaos

/-!
# Quantitative Global Convergence of Isotropic Consensus-Based Optimization

This module proves the canonical Fornasier–Klock–Riedl quantitative global convergence theorem for
isotropic consensus-based optimization (`ConsensusBased.fornasier_klock_riedl_isotropic_cbo`) under
standard Lean axioms via discrete-time mean-field convergence (`DiscreteMeanField`) and localized
discrete-time propagation of chaos (`PropagationOfChaos`), derives its ergonomic corollaries on
arbitrary probability spaces and in the positive-success-probability regime, and establishes
base-case theorems and hypothesis-sharpness counterexamples.

## Main declarations

- `ConsensusBased.fornasier_klock_riedl_isotropic_cbo`: quantitative global convergence theorem
  formalizing Theorem 3.7 and Corollary 3.8 of Fornasier, Klock, and Riedl (2024) on
  `cboCanonicalLaw N K ρ₀`.
- `ConsensusBased.exists_fkr_prob_bound_isotropic_cbo`,
  `ConsensusBased.exists_fkr_prob_bound_unit_drift`,
  `ConsensusBased.exists_positive_fkr_prob_isotropic_cbo`: transfers to general probability spaces
  `(Ω, P)`, unit drift `lam = 1`, and strictly positive convergence probability for large `(N, K)`.
- `ConsensusBased.prob_isotropicEulerMaruyamaFin_eq_one_of_dirac`,
  `ConsensusBased.fkr_prob_bound_fin_one_pure`: base cases (`ρ₀ = δ_{xStar}` and single-particle
  ensembles `N = 1`).
- `ConsensusBased.not_fkr_bound_of_not_mem_support`,
  `ConsensusBased.prob_const_obj_shifted_stdGaussian_le_one_half`,
  `ConsensusBased.not_fkr_bound_of_const_objective`: hypothesis-sharpness counterexamples
  demonstrating necessity of `xStar ∈ ρ₀.support` and of `invContinuity` (strict unique global
  minimizer).
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators Topology

namespace ConsensusBased

/-! ### Canonical Fornasier–Klock–Riedl theorem and corollaries -/

/-- **Quantitative Global Convergence of Isotropic CBO**: under objective regularity
`IsFKRRegularObjective f xStar`, a well-prepared initial law `IsWellPreparedInitialLaw ρ₀ xStar`,
and contractive isotropic parameters `IsWellPreparedIsotropicParams ρ₀ xStar lam σ ε T` in
dimension `d ≥ 1`, there exists an inverse-temperature threshold `β₀ > 0` such that for every
`β ≥ β₀` and failure tolerance `δ > 0`, there exist `Δt₀ > 0`, `c_NA > 0`, and `C_MFA > 0` for
which the `K`-step Euler–Maruyama empirical particle mean (`K * Δt = T`, `Δt ≤ Δt₀`) lies within
squared Euclidean error `ε_total > 0` of `xStar` with probability at least `fkrSuccessProbBound`. -/
theorem fornasier_klock_riedl_isotropic_cbo
    {d : ℕ} [NeZero d]
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {xStar : EuclideanSpace ℝ (Fin d)}
    {ρ₀ : Measure (EuclideanSpace ℝ (Fin d))}
    {lam σ ε T : ℝ}
    (hf : IsFKRRegularObjective f xStar)
    (hρ₀ : IsWellPreparedInitialLaw ρ₀ xStar)
    (hparams : IsWellPreparedIsotropicParams ρ₀ xStar lam σ ε T) :
    ∃ β₀ > 0, ∀ ⦃β : ℝ⦄, β₀ ≤ β → ∀ ⦃δ : ℝ⦄, 0 < δ →
      ∃ Δt₀ > 0, ∃ c_NA > 0, ∃ C_MFA > 0,
        ∀ (N K : ℕ) [NeZero N] [NeZero K] (Δt : ℝ),
          Δt ≤ Δt₀ → (K : ℝ) * Δt = T →
          ∀ ⦃ε_total : ℝ⦄, 0 < ε_total →
            fkrSuccessProbBound δ ε ε_total (c_NA * (d : ℝ) * (N : ℝ)) Δt C_MFA N ≤
              (cboCanonicalLaw N K ρ₀).real
                {p : cboCanonicalSpace d N K |
                  ‖empiricalMean (isotropicEulerMaruyamaFin f β Δt lam σ K p.1 p.2) -
                    xStar‖ ^ 2 ≤ ε_total} := by
  let _ := hρ₀.isProbabilityMeasure
  obtain ⟨β₀, hβ₀, Δt₁, hΔt₁, B, hB, M₄, hM₄, hmf⟩ :=
    PaperLib.ConsensusBased.exists_meanField_convergence_and_moments hf hρ₀ hparams
  refine ⟨β₀, hβ₀, fun β hβ δ hδ ↦ ?_⟩
  obtain ⟨Δt₀, hΔt₀, C_MFA, hC_MFA, hloc⟩ :=
    PaperLib.ConsensusBased.localized_coupling_error_le hf hρ₀ hparams
      (hβ₀.trans_le hβ) hΔt₁ hB hM₄ hδ (hmf hβ)
  refine ⟨Δt₀, hΔt₀, 1, zero_lt_one, C_MFA, hC_MFA, fun N K _ _ Δt hΔt hKT ε_total hε_tot ↦ ?_⟩
  obtain ⟨Ω_δ, hΩ_meas, hcompl, hint_on, hbound⟩ := hloc N K Δt hΔt hKT
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne K))
  have hΔt_pos : 0 < Δt := by
    by_contra h
    push Not at h
    have : (K : ℝ) * Δt ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hK_pos.le h
    linarith [hparams.T_pos]
  have hX_meas :
      Measurable (fun p : cboCanonicalSpace d N K ↦
        empiricalMean (isotropicEulerMaruyamaFin f β Δt lam σ K p.1 p.2)) :=
    (continuous_empiricalMean.comp
      (continuous_isotropicEulerMaruyamaFin hf.continuous β Δt lam σ K)).measurable
  refine fkrSuccessProbBound_le_prob_of_decomposition (cboCanonicalLaw N K ρ₀) hΩ_meas hX_meas
    hint_on hcompl hε_tot ?_
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne d))
  have hna_nn : 0 ≤ 1 * (d : ℝ) * (N : ℝ) * Δt :=
    mul_nonneg (mul_nonneg (mul_nonneg zero_le_one hd_pos.le) (Nat.cast_nonneg N)) hΔt_pos.le
  linarith only [hbound, hna_nn]

/-- Transfer of `fornasier_klock_riedl_isotropic_cbo` to any probability space `(Ω, P)` carrying
mutually independent initial particles `X₀` with law `ρ₀` and standard Gaussian increments `η`. -/
theorem exists_fkr_prob_bound_isotropic_cbo
    {d : ℕ} [NeZero d]
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {xStar : EuclideanSpace ℝ (Fin d)}
    {ρ₀ : Measure (EuclideanSpace ℝ (Fin d))}
    {lam σ ε T : ℝ}
    (hf : IsFKRRegularObjective f xStar)
    (hρ₀ : IsWellPreparedInitialLaw ρ₀ xStar)
    (hparams : IsWellPreparedIsotropicParams ρ₀ xStar lam σ ε T) :
    ∃ β₀ > 0, ∀ ⦃β : ℝ⦄, β₀ ≤ β → ∀ ⦃δ : ℝ⦄, 0 < δ →
      ∃ Δt₀ > 0, ∃ c_NA > 0, ∃ C_MFA > 0,
        ∀ (N K : ℕ) [NeZero N] [NeZero K] (Δt : ℝ),
          Δt ≤ Δt₀ → (K : ℝ) * Δt = T →
          ∀ ⦃ε_total : ℝ⦄, 0 < ε_total →
          ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
            {X₀ : Ω → Fin N → EuclideanSpace ℝ (Fin d)}
            {η : Ω → ℕ → Fin N → EuclideanSpace ℝ (Fin d)},
            (∀ i : Fin N, HasLaw (fun ω ↦ X₀ ω i) ρ₀ P) →
            (∀ (k : ℕ) (i : Fin N),
              HasLaw (fun ω ↦ η ω k i) (stdGaussian (EuclideanSpace ℝ (Fin d))) P) →
            iIndepFun
              (Sum.elim (fun i ω ↦ X₀ ω i) (fun (p : ℕ × Fin N) ω ↦ η ω p.1 p.2)) P →
            fkrSuccessProbBound δ ε ε_total (c_NA * (d : ℝ) * (N : ℝ)) Δt C_MFA N ≤
              P.real
                {ω : Ω |
                  ‖empiricalMean
                    (isotropicEulerMaruyamaIterates f β Δt lam σ (X₀ ω) (η ω) K) -
                    xStar‖ ^ 2 ≤ ε_total} := by
  let _ := hρ₀.isProbabilityMeasure
  obtain ⟨β₀, hβ₀, hmain⟩ := fornasier_klock_riedl_isotropic_cbo hf hρ₀ hparams
  refine ⟨β₀, hβ₀, fun β hβ δ hδ ↦ ?_⟩
  obtain ⟨Δt₀, hΔt₀, c_NA, hc_NA, C_MFA, hC_MFA, hbound⟩ := hmain hβ hδ
  refine ⟨Δt₀, hΔt₀, c_NA, hc_NA, C_MFA, hC_MFA,
    fun N K _ _ Δt hΔt hKT ε_total hε_tot Ω _ P _ X₀ η hX₀ hη hindep ↦ ?_⟩
  rw [prob_isotropicEulerMaruyamaIterates_eq_canonical P hf.continuous hX₀ hη hindep β Δt lam σ K
    ε_total]
  exact hbound N K Δt hΔt hKT hε_tot

/-- Unit-drift specialization (`lam = 1`) of `exists_fkr_prob_bound_isotropic_cbo` under
`(d : ℝ) * σ ^ 2 < 2`. -/
theorem exists_fkr_prob_bound_unit_drift
    {d : ℕ} [NeZero d]
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {xStar : EuclideanSpace ℝ (Fin d)}
    {ρ₀ : Measure (EuclideanSpace ℝ (Fin d))}
    {σ ε T : ℝ}
    (hf : IsFKRRegularObjective f xStar)
    (hρ₀ : IsWellPreparedInitialLaw ρ₀ xStar)
    (hσ : 0 < σ) (hdrift : (d : ℝ) * σ ^ 2 < 2) (hε : 0 < ε) (hT : 0 < T)
    (hdecay :
      (1 / 2) * (∫ x, ‖x - xStar‖ ^ 2 ∂ρ₀) *
        Real.exp (-(1 / 2) * (2 - (d : ℝ) * σ ^ 2) * T) ≤ ε) :
    ∃ β₀ > 0, ∀ ⦃β : ℝ⦄, β₀ ≤ β → ∀ ⦃δ : ℝ⦄, 0 < δ →
      ∃ Δt₀ > 0, ∃ c_NA > 0, ∃ C_MFA > 0,
        ∀ (N K : ℕ) [NeZero N] [NeZero K] (Δt : ℝ),
          Δt ≤ Δt₀ → (K : ℝ) * Δt = T →
          ∀ ⦃ε_total : ℝ⦄, 0 < ε_total →
          ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
            {X₀ : Ω → Fin N → EuclideanSpace ℝ (Fin d)}
            {η : Ω → ℕ → Fin N → EuclideanSpace ℝ (Fin d)},
            (∀ i : Fin N, HasLaw (fun ω ↦ X₀ ω i) ρ₀ P) →
            (∀ (k : ℕ) (i : Fin N),
              HasLaw (fun ω ↦ η ω k i) (stdGaussian (EuclideanSpace ℝ (Fin d))) P) →
            iIndepFun
              (Sum.elim (fun i ω ↦ X₀ ω i) (fun (p : ℕ × Fin N) ω ↦ η ω p.1 p.2)) P →
            fkrSuccessProbBound δ ε ε_total (c_NA * (d : ℝ) * (N : ℝ)) Δt C_MFA N ≤
              P.real
                {ω : Ω |
                  ‖empiricalMean
                    (isotropicEulerMaruyamaIterates f β Δt 1 σ (X₀ ω) (η ω) K) -
                    xStar‖ ^ 2 ≤ ε_total} := by
  have hparams : IsWellPreparedIsotropicParams ρ₀ xStar 1 σ ε T :=
    ⟨zero_lt_one, hσ, by linarith, hε, hT, by simpa only [mul_one] using hdecay⟩
  exact exists_fkr_prob_bound_isotropic_cbo hf hρ₀ hparams

/-- Strictly positive CBO success probability: whenever `0 < δ`, `0 < ε_total`, and
`δ + 6 * ε / ε_total < 1`, choosing `N` sufficiently large and then `K` sufficiently large with
step size `Δt = T / K` yields `0 < fkrSuccessProbBound ...` and hence strictly positive convergence
probability on every probability space `(Ω, P)`. -/
theorem exists_positive_fkr_prob_isotropic_cbo
    {d : ℕ} [NeZero d]
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {xStar : EuclideanSpace ℝ (Fin d)}
    {ρ₀ : Measure (EuclideanSpace ℝ (Fin d))}
    {lam σ ε T : ℝ}
    (hf : IsFKRRegularObjective f xStar)
    (hρ₀ : IsWellPreparedInitialLaw ρ₀ xStar)
    (hparams : IsWellPreparedIsotropicParams ρ₀ xStar lam σ ε T) :
    ∃ β₀ > 0, ∀ ⦃β : ℝ⦄, β₀ ≤ β → ∀ ⦃δ ε_total : ℝ⦄,
      0 < δ → 0 < ε_total → δ + 6 * ε / ε_total < 1 →
      ∃ c_NA > 0, ∃ C_MFA > 0, ∃ N₀ : ℕ, ∀ (N : ℕ) [NeZero N], N₀ ≤ N →
        ∃ K₀ : ℕ, ∀ (K : ℕ) [NeZero K], K₀ ≤ K →
          ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
            {X₀ : Ω → Fin N → EuclideanSpace ℝ (Fin d)}
            {η : Ω → ℕ → Fin N → EuclideanSpace ℝ (Fin d)},
            (∀ i : Fin N, HasLaw (fun ω ↦ X₀ ω i) ρ₀ P) →
            (∀ (k : ℕ) (i : Fin N),
              HasLaw (fun ω ↦ η ω k i) (stdGaussian (EuclideanSpace ℝ (Fin d))) P) →
            iIndepFun
              (Sum.elim (fun i ω ↦ X₀ ω i) (fun (p : ℕ × Fin N) ω ↦ η ω p.1 p.2)) P →
            0 < fkrSuccessProbBound δ ε ε_total (c_NA * (d : ℝ) * (N : ℝ)) (T / (K : ℝ)) C_MFA N ∧
              0 < P.real
                {ω : Ω |
                  ‖empiricalMean
                    (isotropicEulerMaruyamaIterates f β (T / (K : ℝ)) lam σ (X₀ ω) (η ω) K) -
                    xStar‖ ^ 2 ≤ ε_total} := by
  obtain ⟨β₀, hβ₀, hmain⟩ := exists_fkr_prob_bound_isotropic_cbo hf hρ₀ hparams
  refine ⟨β₀, hβ₀, fun β hβ δ ε_total hδ hε_tot hrem ↦ ?_⟩
  obtain ⟨Δt₀, hΔt₀, c_NA, hc_NA, C_MFA, hC_MFA, hbound⟩ := hmain hβ hδ
  set γ : ℝ := 1 - (δ + 6 * ε / ε_total)
  have hγ : 0 < γ := sub_pos.mpr hrem
  have hd_pos : 0 < (d : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne d))
  have hT_pos : 0 < T := hparams.T_pos
  have htendN :
      Tendsto (fun N : ℕ ↦ ε_total⁻¹ * (C_MFA * (N : ℝ)⁻¹)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, mul_zero] using
      ((tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul
        C_MFA).const_mul ε_total⁻¹
  obtain ⟨N₀, hN₀⟩ := (htendN.eventually (gt_mem_nhds (half_pos hγ))).exists_forall_of_atTop
  refine ⟨c_NA, hc_NA, C_MFA, hC_MFA, N₀, fun N _ hN ↦ ?_⟩
  have hN_pos : 0 < (N : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne N))
  have hmfa_lt : ε_total⁻¹ * (C_MFA * (N : ℝ)⁻¹) < γ / 2 := hN₀ N hN
  have htendK₁ : Tendsto (fun K : ℕ ↦ T / (K : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop (R := ℝ))
  have htendK₂ :
      Tendsto (fun K : ℕ ↦ ε_total⁻¹ * (c_NA * (d : ℝ) * (N : ℝ) * (T / (K : ℝ))))
        atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (htendK₁.const_mul (c_NA * (d : ℝ) * (N : ℝ))).const_mul ε_total⁻¹
  have hevK :
      ∀ᶠ K : ℕ in atTop,
        T / (K : ℝ) ≤ Δt₀ ∧
          ε_total⁻¹ * (c_NA * (d : ℝ) * (N : ℝ) * (T / (K : ℝ))) < γ / 2 := by
    filter_upwards [htendK₁.eventually (ge_mem_nhds hΔt₀),
      htendK₂.eventually (gt_mem_nhds (half_pos hγ))] with K h₁ h₂
    exact ⟨h₁, h₂⟩
  obtain ⟨K₀, hK₀⟩ := hevK.exists_forall_of_atTop
  refine ⟨K₀, fun K _ hK Ω _ P _ X₀ η hX₀ hη hindep ↦ ?_⟩
  obtain ⟨hΔt_le, hna_lt⟩ := hK₀ K hK
  have hK_ne : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne K)
  have hKT : (K : ℝ) * (T / (K : ℝ)) = T := mul_div_cancel₀ T hK_ne
  have hprob := hbound N K (T / (K : ℝ)) hΔt_le hKT hε_tot P hX₀ hη hindep
  have hpos_fkr :
      0 < fkrSuccessProbBound δ ε ε_total (c_NA * (d : ℝ) * (N : ℝ)) (T / (K : ℝ)) C_MFA N := by
    rw [fkrSuccessProbBound_def]
    have hexpand :
        ε_total⁻¹ * (c_NA * (d : ℝ) * (N : ℝ) * (T / (K : ℝ)) + C_MFA * (N : ℝ)⁻¹ + 6 * ε) =
          ε_total⁻¹ * (c_NA * (d : ℝ) * (N : ℝ) * (T / (K : ℝ))) +
            ε_total⁻¹ * (C_MFA * (N : ℝ)⁻¹) + 6 * ε / ε_total := by
      simp only [div_eq_mul_inv]
      ring
    dsimp [γ] at hmfa_lt hna_lt
    linarith [hna_lt, hmfa_lt, hexpand]
  exact ⟨hpos_fkr, hpos_fkr.trans_le hprob⟩

/-! ### Unmarked 100% base cases (under standard Lean axioms) -/

private lemma ae_fst_eq_const_cboCanonicalLaw {d N K : ℕ} (p₀ : EuclideanSpace ℝ (Fin d)) :
    ∀ᵐ p : cboCanonicalSpace d N K ∂cboCanonicalLaw N K (Measure.dirac p₀),
      p.1 = fun _ : Fin N ↦ p₀ := by
  have hpi : ∀ᵐ x₀ : Fin N → EuclideanSpace ℝ (Fin d) ∂
      Measure.pi (fun _ : Fin N ↦ Measure.dirac p₀),
      x₀ = fun _ : Fin N ↦ p₀ := by
    have hcoord (i : Fin N) :
        ∀ᵐ x₀ : Fin N → EuclideanSpace ℝ (Fin d) ∂Measure.pi (fun _ : Fin N ↦ Measure.dirac p₀),
          x₀ i = p₀ := by
      have hm : MeasurableSet {z : EuclideanSpace ℝ (Fin d) | z ≠ p₀} :=
        (isClosed_singleton (x := p₀)).measurableSet.compl
      rw [ae_iff]
      change (Measure.pi fun _ : Fin N ↦ Measure.dirac p₀) ((fun x₀ ↦ x₀ i) ⁻¹' {z | z ≠ p₀}) = 0
      rw [(measurePreserving_eval (fun _ : Fin N ↦ Measure.dirac p₀) i).measure_preimage
        hm.nullMeasurableSet]
      simp
    filter_upwards [eventually_all.mpr hcoord] with x₀ hx₀
    exact funext hx₀
  rw [cboCanonicalLaw_def]
  exact measurePreserving_fst.quasiMeasurePreserving.ae hpi

/-- **Base Case (under standard Lean axioms) 1**: when `ρ₀ = Measure.dirac xStar` and `N ≥ 1`, every
  Euler–Maruyama
particle starts and stays at `xStar` almost surely, so the canonical convergence probability equals
`1` unconditionally for all `0 ≤ ε_total`. -/
theorem prob_isotropicEulerMaruyamaFin_eq_one_of_dirac {d N K : ℕ} [NeZero N]
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (xStar : EuclideanSpace ℝ (Fin d))
    (β Δt lam σ : ℝ) {ε_total : ℝ} (hε_tot : 0 ≤ ε_total) :
    (cboCanonicalLaw N K (Measure.dirac xStar)).real
        {p : cboCanonicalSpace d N K |
          ‖empiricalMean (isotropicEulerMaruyamaFin f β Δt lam σ K p.1 p.2) -
            xStar‖ ^ 2 ≤ ε_total} = 1 := by
  let μ := cboCanonicalLaw N K (Measure.dirac xStar)
  let A : Set (cboCanonicalSpace d N K) := {p | p.1 = fun _ : Fin N ↦ xStar}
  have hA_meas : MeasurableSet A :=
    (isClosed_singleton (x := fun _ : Fin N ↦ xStar)).measurableSet.preimage
      continuous_fst.measurable
  have hAc_zero : μ Aᶜ = 0 := ae_iff.mp (ae_fst_eq_const_cboCanonicalLaw (K := K) xStar)
  have hA_one : μ A = 1 := by
    have h := measure_add_measure_compl (μ := μ) hA_meas
    rw [hAc_zero, add_zero, measure_univ] at h
    exact h
  have hsub :
      A ⊆ {p : cboCanonicalSpace d N K |
        ‖empiricalMean (isotropicEulerMaruyamaFin f β Δt lam σ K p.1 p.2) -
          xStar‖ ^ 2 ≤ ε_total} := fun p hp ↦ by
    change p.1 = _ at hp
    simp only [hp, isotropicEulerMaruyamaFin_const, empiricalMean_const, sub_self, norm_zero,
      ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Set.mem_ofPred_eq, hε_tot]
  have h_eq :
      μ {p : cboCanonicalSpace d N K |
        ‖empiricalMean (isotropicEulerMaruyamaFin f β Δt lam σ K p.1 p.2) -
          xStar‖ ^ 2 ≤ ε_total} = 1 :=
    le_antisymm prob_le_one (hA_one ▸ measure_mono hsub)
  rw [Measure.real, h_eq, ENNReal.toReal_one]

/-- **Base Case (under standard Lean axioms) 2**: for a single-particle ensemble (`N = 1`),
  `isotropicEulerMaruyamaFin`
is stationary (`X_K = X_0`), so for any probability measure `ρ₀` with finite second moment around
`xStar`, Markov's inequality yields the exact FKR lower bound under standard Lean axioms with
`C_MFA = ∫ x, ‖x - xStar‖ ^ 2 ∂ρ₀`. -/
theorem fkr_prob_bound_fin_one_pure {d K : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (xStar : EuclideanSpace ℝ (Fin d)) (ρ₀ : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure ρ₀] (hint : Integrable (fun x ↦ ‖x - xStar‖ ^ 2) ρ₀)
    (β lam σ : ℝ) {δ ε ε_total c_NA Δt : ℝ}
    (hδ : 0 ≤ δ) (hε : 0 ≤ ε) (hε_tot : 0 < ε_total) (hc_NA : 0 ≤ c_NA) (hΔt : 0 ≤ Δt) :
    fkrSuccessProbBound δ ε ε_total (c_NA * (d : ℝ) * ((1 : ℕ) : ℝ)) Δt
        (∫ x, ‖x - xStar‖ ^ 2 ∂ρ₀) 1 ≤
      (cboCanonicalLaw 1 K ρ₀).real
        {p : cboCanonicalSpace d 1 K |
          ‖empiricalMean (isotropicEulerMaruyamaFin f β Δt lam σ K p.1 p.2) -
            xStar‖ ^ 2 ≤ ε_total} := by
  simp_rw [isotropicEulerMaruyamaFin_fin_one, empiricalMean_fin_one]
  have hmp : MeasurePreserving (fun p : cboCanonicalSpace d 1 K ↦ p.1 0)
      (cboCanonicalLaw 1 K ρ₀) ρ₀ := by
    rw [cboCanonicalLaw_def]
    exact (measurePreserving_eval (fun _ : Fin 1 ↦ ρ₀) 0).comp measurePreserving_fst
  have hmeas_set : MeasurableSet {x : EuclideanSpace ℝ (Fin d) | ‖x - xStar‖ ^ 2 ≤ ε_total} :=
    measurableSet_le ((continuous_norm.pow 2).comp (continuous_id.sub continuous_const)).measurable
      measurable_const
  have hprob_eq :
      (cboCanonicalLaw 1 K ρ₀).real
          {p : cboCanonicalSpace d 1 K | ‖p.1 0 - xStar‖ ^ 2 ≤ ε_total} =
        ρ₀.real {x : EuclideanSpace ℝ (Fin d) | ‖x - xStar‖ ^ 2 ≤ ε_total} :=
    hmp.hasLaw.measureReal_eq hmeas_set
  rw [hprob_eq]
  refine fkrSuccessProbBound_le_prob_of_decomposition ρ₀ MeasurableSet.univ measurable_id
    hint.integrableOn (by simpa using hδ) hε_tot ?_
  rw [Measure.restrict_univ]
  have hna_nonneg : 0 ≤ c_NA * (d : ℝ) * Δt :=
    mul_nonneg (mul_nonneg hc_NA (Nat.cast_nonneg d)) hΔt
  have hε6_nonneg : 0 ≤ 6 * ε := mul_nonneg (by norm_num) hε
  simp only [Nat.cast_one, inv_one, mul_one]
  linarith

/-! ### Unmarked 100% hypothesis-sharpness counterexamples (under standard Lean axioms) -/

/-- **Hypothesis-Sharpness Counterexample (under standard Lean axioms) 1** (necessity of `xStar ∈
  ρ₀.support`): in
dimension `d = 1` with `f x = ‖x‖ ^ 2`, `xStar = 0`, `y₀ = ![1]`, and `ρ₀ = Measure.dirac y₀`,
`(f, 0)` satisfies `IsFKRRegularObjective`, `ρ₀` is a probability measure with finite fourth moment,
and `(lam, σ, ε, T) = (1, 1/2, 1/24, 8)` satisfies `IsWellPreparedIsotropicParams`, missing only
`0 ∈ ρ₀.support`; yet for any parameters with `0 < T` and `0 < ε < 1 / 12`, all particles remain
frozen at `y₀` and the conclusion of `fornasier_klock_riedl_isotropic_cbo` fails. -/
theorem not_fkr_bound_of_not_mem_support :
    let f : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ ‖x‖ ^ 2
    let y₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
    let ρ₀ : Measure (EuclideanSpace ℝ (Fin 1)) := Measure.dirac y₀
    IsFKRRegularObjective f 0 ∧
      IsProbabilityMeasure ρ₀ ∧
      Integrable (fun x ↦ ‖x‖ ^ 4) ρ₀ ∧
      (0 : EuclideanSpace ℝ (Fin 1)) ∉ ρ₀.support ∧
      IsWellPreparedIsotropicParams ρ₀ 0 1 (1 / 2) (1 / 24) 8 ∧
      ∀ {lam σ ε T : ℝ}, 0 < T → 0 < ε → ε < 1 / 12 →
        ¬ (∃ β₀ > 0, ∀ ⦃β : ℝ⦄, β₀ ≤ β → ∀ ⦃δ : ℝ⦄, 0 < δ →
            ∃ Δt₀ > 0, ∃ c_NA > 0, ∃ C_MFA > 0,
              ∀ (N K : ℕ) [NeZero N] [NeZero K] (Δt : ℝ),
                Δt ≤ Δt₀ → (K : ℝ) * Δt = T →
                ∀ ⦃ε_total : ℝ⦄, 0 < ε_total →
                  fkrSuccessProbBound δ ε ε_total (c_NA * ((1 : ℕ) : ℝ) * (N : ℝ)) Δt C_MFA N ≤
                    (cboCanonicalLaw N K ρ₀).real
                      {p : cboCanonicalSpace 1 N K |
                        ‖empiricalMean (isotropicEulerMaruyamaFin f β Δt lam σ K p.1 p.2) -
                          0‖ ^ 2 ≤ ε_total}) := by
  intro f y₀ ρ₀
  have hy₀_sq : ‖y₀‖ ^ 2 = 1 := by
    simp [y₀, EuclideanSpace.real_norm_sq_eq]
  have hf_reg : IsFKRRegularObjective f 0 := by
    simpa only [f, sub_zero] using isFKRRegularObjective_norm_sq (0 : EuclideanSpace ℝ (Fin 1))
  have hy₀_ne : (0 : EuclideanSpace ℝ (Fin 1)) ≠ y₀ := by
    intro h
    have h01 : (0 : ℝ) = 1 := by
      simpa [y₀] using congrArg (fun z : EuclideanSpace ℝ (Fin 1) ↦ z 0) h
    norm_num at h01
  have hnot_supp : (0 : EuclideanSpace ℝ (Fin 1)) ∉ ρ₀.support :=
    Measure.notMem_support_iff_exists.mpr
      ⟨{y₀}ᶜ, isClosed_singleton.isOpen_compl.mem_nhds hy₀_ne, by simp [ρ₀]⟩
  have hparams8 : IsWellPreparedIsotropicParams ρ₀ 0 1 (1 / 2) (1 / 24) 8 := by
    refine ⟨zero_lt_one, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
    simp only [ρ₀, sub_zero, integral_dirac, hy₀_sq, mul_one, Nat.cast_one, one_mul]
    have hexp_arg : -(1 / 2 : ℝ) * (2 - (1 / 2) ^ 2) * 8 = -7 := by norm_num
    rw [hexp_arg, Real.exp_neg]
    have hexp7 : (12 : ℝ) ≤ Real.exp 7 := by
      have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      have hpow : (2 : ℝ) ^ 7 ≤ (Real.exp 1) ^ 7 := pow_le_pow_left₀ (by norm_num) h2 7
      have hexp_mul : (Real.exp 1) ^ 7 = Real.exp 7 := by
        rw [← Real.exp_nat_mul]
        norm_num
      linarith
    have hinv : (Real.exp 7)⁻¹ ≤ (12 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hexp7
    linarith
  refine ⟨hf_reg, inferInstance, (isWellPreparedInitialLaw_dirac y₀).integrable_norm_pow_four,
    hnot_supp, hparams8, ?_⟩
  intro lam σ ε T hT hε hε12 ⟨β₀, _, hmain⟩
  set δ : ℝ := (1 - 12 * ε) / 2
  have hδ : 0 < δ := by dsimp [δ]; linarith
  obtain ⟨Δt₀, hΔt₀, c_NA, hc_NA, C_MFA, hC_MFA, hbound⟩ := hmain le_rfl hδ
  have htendN : Tendsto (fun N : ℕ ↦ 2 * (C_MFA * (N : ℝ)⁻¹)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, mul_zero] using
      ((tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul
        C_MFA).const_mul 2
  have hevN : ∀ᶠ N : ℕ in atTop, 1 ≤ N ∧ 2 * (C_MFA * (N : ℝ)⁻¹) < (1 - 12 * ε) / 4 := by
    filter_upwards [eventually_ge_atTop 1,
      htendN.eventually (gt_mem_nhds (by linarith : 0 < (1 - 12 * ε) / 4))] with N h1 h2
    exact ⟨h1, h2⟩
  obtain ⟨N, hN1, hN_lt⟩ := hevN.exists
  let _ : NeZero N := ⟨Nat.ne_of_gt hN1⟩
  have htendK₁ : Tendsto (fun K : ℕ ↦ T / (K : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop (R := ℝ))
  have htendK₂ :
      Tendsto (fun K : ℕ ↦ 2 * (c_NA * ((1 : ℕ) : ℝ) * (N : ℝ) * (T / (K : ℝ)))) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (htendK₁.const_mul (c_NA * ((1 : ℕ) : ℝ) * (N : ℝ))).const_mul 2
  have hevK :
      ∀ᶠ K : ℕ in atTop,
        1 ≤ K ∧ T / (K : ℝ) ≤ Δt₀ ∧
          2 * (c_NA * ((1 : ℕ) : ℝ) * (N : ℝ) * (T / (K : ℝ))) < (1 - 12 * ε) / 4 := by
    filter_upwards [eventually_ge_atTop 1, htendK₁.eventually (ge_mem_nhds hΔt₀),
      htendK₂.eventually (gt_mem_nhds (by linarith : 0 < (1 - 12 * ε) / 4))] with K h1 h2 h3
    exact ⟨h1, h2, h3⟩
  obtain ⟨K, hK1, hΔt_le, hK_lt⟩ := hevK.exists
  let _ : NeZero K := ⟨Nat.ne_of_gt hK1⟩
  have hKT : (K : ℝ) * (T / (K : ℝ)) = T :=
    mul_div_cancel₀ T (Nat.cast_ne_zero.mpr (NeZero.ne K))
  have hineq := hbound N K (T / (K : ℝ)) hΔt_le hKT (by norm_num : (0 : ℝ) < 1 / 2)
  have hprob_zero :
      (cboCanonicalLaw N K ρ₀).real
        {p : cboCanonicalSpace 1 N K |
          ‖empiricalMean (isotropicEulerMaruyamaFin f β₀ (T / (K : ℝ)) lam σ K p.1 p.2) -
            0‖ ^ 2 ≤ 1 / 2} = 0 := by
    have hsub_compl :
        {p : cboCanonicalSpace 1 N K |
          ‖empiricalMean (isotropicEulerMaruyamaFin f β₀ (T / (K : ℝ)) lam σ K p.1 p.2) -
            0‖ ^ 2 ≤ 1 / 2} ⊆
        {p : cboCanonicalSpace 1 N K | p.1 ≠ fun _ : Fin N ↦ y₀} := fun p hp hpeq ↦ by
      change _ ≤ 1 / 2 at hp
      rw [hpeq, isotropicEulerMaruyamaFin_const, empiricalMean_const, sub_zero, hy₀_sq] at hp
      norm_num at hp
    have hnull_compl :
        cboCanonicalLaw N K ρ₀ {p : cboCanonicalSpace 1 N K | p.1 ≠ fun _ : Fin N ↦ y₀} = 0 :=
      ae_iff.mp (ae_fst_eq_const_cboCanonicalLaw (K := K) y₀)
    have hnull :
        cboCanonicalLaw N K ρ₀
          {p : cboCanonicalSpace 1 N K |
            ‖empiricalMean (isotropicEulerMaruyamaFin f β₀ (T / (K : ℝ)) lam σ K p.1 p.2) -
              0‖ ^ 2 ≤ 1 / 2} = 0 :=
      measure_mono_null hsub_compl hnull_compl
    rw [Measure.real, hnull, ENNReal.toReal_zero]
  rw [hprob_zero, fkrSuccessProbBound_def] at hineq
  have hinv2 : ((1 / 2 : ℝ))⁻¹ = 2 := by norm_num
  rw [hinv2] at hineq
  dsimp [δ] at hineq
  linarith [hN_lt, hK_lt, hineq]

/-- Reflection-symmetry upper bound for constant objective `f = 0` under initial law
`mathcal{N}(2, 1)` on `ℝ^1`: for all `N ≥ 1`, `K`, `β`, `Δt`, `lam`, and `σ`, the canonical
probability that the `K`-step empirical mean lies in `[-1, 1]` is at most `1 / 2`. -/
theorem prob_const_obj_shifted_stdGaussian_le_one_half (N K : ℕ) [NeZero N]
    (β Δt lam σ : ℝ) :
    let y₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![2]
    let ρ₀ : Measure (EuclideanSpace ℝ (Fin 1)) :=
      (stdGaussian (EuclideanSpace ℝ (Fin 1))).map (· + y₀)
    (cboCanonicalLaw N K ρ₀).real
      {p : cboCanonicalSpace 1 N K |
        ‖empiricalMean (isotropicEulerMaruyamaFin (fun _ ↦ 0) β Δt lam σ K p.1 p.2) -
          0‖ ^ 2 ≤ 1} ≤ 1 / 2 := by
  intro y₀ ρ₀
  let E := EuclideanSpace ℝ (Fin 1)
  let γ : Measure E := stdGaussian E
  let hm : Measurable fun z : E ↦ z + y₀ := by fun_prop
  let _ : IsProbabilityMeasure ρ₀ :=
    (isWellPreparedInitialLaw_map_add_stdGaussian y₀ 0).isProbabilityMeasure
  have hneg_γ : MeasurePreserving (fun z : E ↦ -z) γ γ :=
    ⟨continuous_neg.measurable, stdGaussian_map (LinearIsometryEquiv.neg ℝ)⟩
  have hrefl_ρ₀ : MeasurePreserving (fun x : E ↦ (2 : ℝ) • y₀ - x) ρ₀ ρ₀ := by
    have hm_refl : Measurable fun x : E ↦ (2 : ℝ) • y₀ - x := by fun_prop
    refine ⟨hm_refl, ?_⟩
    dsimp [ρ₀]
    rw [Measure.map_map hm_refl hm]
    have hcomp :
        ((fun x : E ↦ (2 : ℝ) • y₀ - x) ∘ fun z : E ↦ z + y₀) =
          (fun z : E ↦ z + y₀) ∘ fun z : E ↦ -z := by
      funext z
      rw [Function.comp_apply, Function.comp_apply, two_smul]
      abel
    rw [hcomp, ← Measure.map_map hm continuous_neg.measurable, hneg_γ.map_eq]
  let Θ : cboCanonicalSpace 1 N K → cboCanonicalSpace 1 N K :=
    fun p ↦ (fun i ↦ (2 : ℝ) • y₀ - p.1 i, fun k i ↦ -p.2 k i)
  have hΘ : MeasurePreserving Θ (cboCanonicalLaw N K ρ₀) (cboCanonicalLaw N K ρ₀) := by
    rw [cboCanonicalLaw_def]
    have h₁ : MeasurePreserving (fun x₀ : Fin N → E ↦ fun i ↦ (2 : ℝ) • y₀ - x₀ i)
        (Measure.pi fun _ : Fin N ↦ ρ₀) (Measure.pi fun _ : Fin N ↦ ρ₀) :=
      measurePreserving_pi _ _ fun _ ↦ hrefl_ρ₀
    have h₂ : MeasurePreserving (fun ηFin : Fin K → Fin N → E ↦ fun k i ↦ -ηFin k i)
        (Measure.pi fun _ : Fin K ↦ Measure.pi fun _ : Fin N ↦ γ)
        (Measure.pi fun _ : Fin K ↦ Measure.pi fun _ : Fin N ↦ γ) :=
      measurePreserving_pi _ _ fun _ ↦ measurePreserving_pi _ _ fun _ ↦ hneg_γ
    exact h₁.prod h₂
  let S : Set (cboCanonicalSpace 1 N K) :=
    {p | ‖empiricalMean (isotropicEulerMaruyamaFin (fun _ ↦ 0) β Δt lam σ K p.1 p.2) - 0‖ ^ 2 ≤ 1}
  have hS_meas : MeasurableSet S := by
    refine measurableSet_le ?_ measurable_const
    exact ((continuous_norm.pow 2).comp
      ((continuous_empiricalMean.comp
        (continuous_isotropicEulerMaruyamaFin continuous_const β Δt lam σ K)).sub
          continuous_const)).measurable
  have hy₀_sq : ‖(2 : ℝ) • y₀‖ ^ 2 = 16 := by
    simp [y₀, EuclideanSpace.real_norm_sq_eq]
    norm_num
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hmean_Θ (p : cboCanonicalSpace 1 N K) :
      empiricalMean (isotropicEulerMaruyamaFin (fun _ ↦ 0) β Δt lam σ K (Θ p).1 (Θ p).2) =
        (2 : ℝ) • y₀ -
          empiricalMean (isotropicEulerMaruyamaFin (fun _ ↦ 0) β Δt lam σ K p.1 p.2) := by
    dsimp [Θ]
    rw [isotropicEulerMaruyamaFin_const_obj_reflect]
    simp_rw [empiricalMean_def]
    rw [Finset.sum_sub_distrib, smul_sub, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ hN_ne, one_smul]
  have hdisj : Disjoint S (Θ ⁻¹' S) := by
    rw [Set.disjoint_left]
    intro p hp₁ hp₂
    change _ ≤ 1 at hp₁ hp₂
    rw [hmean_Θ p, sub_zero] at hp₂
    rw [sub_zero] at hp₁
    set m := empiricalMean (isotropicEulerMaruyamaFin (fun _ ↦ 0) β Δt lam σ K p.1 p.2)
    have htri : ‖(2 : ℝ) • y₀‖ ≤ ‖m‖ + ‖(2 : ℝ) • y₀ - m‖ := by
      simpa only [add_sub_cancel] using norm_add_le m ((2 : ℝ) • y₀ - m)
    have hsq_sum : ‖(2 : ℝ) • y₀‖ ^ 2 ≤ 2 * ‖m‖ ^ 2 + 2 * ‖(2 : ℝ) • y₀ - m‖ ^ 2 := by
      nlinarith [norm_nonneg ((2 : ℝ) • y₀), sq_nonneg (‖m‖ - ‖(2 : ℝ) • y₀ - m‖)]
    linarith [hy₀_sq, hsq_sum, hp₁, hp₂]
  have hpre_eq :
      (cboCanonicalLaw N K ρ₀).real (Θ ⁻¹' S) = (cboCanonicalLaw N K ρ₀).real S := by
    simp only [Measure.real, hΘ.measure_preimage hS_meas.nullMeasurableSet]
  have hunion :
      (cboCanonicalLaw N K ρ₀).real S + (cboCanonicalLaw N K ρ₀).real (Θ ⁻¹' S) ≤ 1 := by
    rw [← measureReal_union hdisj (hΘ.measurable hS_meas)]
    simpa [Measure.real] using ENNReal.toReal_mono ENNReal.one_ne_top prob_le_one
  linarith

/-- **Hypothesis-Sharpness Counterexample (under standard Lean axioms) 2** (necessity of
  `invContinuity` / strict
unique global minimizer): in dimension `d = 1` with `f = 0`, `xStar = 0`, `y₀ = ![2]`, and
`ρ₀ = (stdGaussian ℝ^1).map (· + y₀)`, `f` is globally Lipschitz and bounded above and `ρ₀`
satisfies `IsWellPreparedInitialLaw ρ₀ 0` (missing only `invContinuity`), while contractive
parameters `(1, 1/2, 1/48, T)` exist; yet for every `0 < T` and `0 < ε < 1 / 12`, the conclusion of
`fornasier_klock_riedl_isotropic_cbo` fails. -/
theorem not_fkr_bound_of_const_objective :
    let f : EuclideanSpace ℝ (Fin 1) → ℝ := fun _ ↦ 0
    let y₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![2]
    let ρ₀ : Measure (EuclideanSpace ℝ (Fin 1)) :=
      (stdGaussian (EuclideanSpace ℝ (Fin 1))).map (· + y₀)
    (∃ (L_f : ℝ), L_f > 0 ∧ ∃ (M_f : ℝ), M_f ≥ 0 ∧
      (∀ x y, |f x - f y| ≤ L_f * ‖x - y‖) ∧ (∀ x, f x - f 0 ≤ M_f)) ∧
      IsWellPreparedInitialLaw ρ₀ 0 ∧
      (∃ T > 0, IsWellPreparedIsotropicParams ρ₀ 0 1 (1 / 2) (1 / 48) T) ∧
      ∀ {lam σ ε T : ℝ}, 0 < T → 0 < ε → ε < 1 / 12 →
        ¬ (∃ β₀ > 0, ∀ ⦃β : ℝ⦄, β₀ ≤ β → ∀ ⦃δ : ℝ⦄, 0 < δ →
            ∃ Δt₀ > 0, ∃ c_NA > 0, ∃ C_MFA > 0,
              ∀ (N K : ℕ) [NeZero N] [NeZero K] (Δt : ℝ),
                Δt ≤ Δt₀ → (K : ℝ) * Δt = T →
                ∀ ⦃ε_total : ℝ⦄, 0 < ε_total →
                  fkrSuccessProbBound δ ε ε_total (c_NA * ((1 : ℕ) : ℝ) * (N : ℝ)) Δt C_MFA N ≤
                    (cboCanonicalLaw N K ρ₀).real
                      {p : cboCanonicalSpace 1 N K |
                        ‖empiricalMean (isotropicEulerMaruyamaFin f β Δt lam σ K p.1 p.2) -
                          0‖ ^ 2 ≤ ε_total}) := by
  intro f y₀ ρ₀
  have hlip :
      ∃ (L_f : ℝ), L_f > 0 ∧ ∃ (M_f : ℝ), M_f ≥ 0 ∧
        (∀ x y, |f x - f y| ≤ L_f * ‖x - y‖) ∧ (∀ x, f x - f 0 ≤ M_f) :=
    ⟨1, zero_lt_one, 0, le_rfl, fun x y ↦ by simp [f], fun x ↦ by simp [f]⟩
  have hρ₀ : IsWellPreparedInitialLaw ρ₀ 0 := isWellPreparedInitialLaw_map_add_stdGaussian y₀ 0
  have hexT : ∃ T > 0, IsWellPreparedIsotropicParams ρ₀ 0 1 (1 / 2) (1 / 48) T :=
    exists_horizon_isWellPreparedIsotropicParams ρ₀ 0 zero_lt_one (by norm_num) (by norm_num)
      (by norm_num)
  refine ⟨hlip, hρ₀, hexT, ?_⟩
  intro lam σ ε T hT hε hε12 ⟨β₀, _, hmain⟩
  set rem : ℝ := 1 / 2 - 6 * ε
  have hrem : 0 < rem := by dsimp [rem]; linarith
  set δ : ℝ := rem / 2
  have hδ : 0 < δ := half_pos hrem
  obtain ⟨Δt₀, hΔt₀, c_NA, hc_NA, C_MFA, hC_MFA, hbound⟩ := hmain le_rfl hδ
  have htendN : Tendsto (fun N : ℕ ↦ C_MFA * (N : ℝ)⁻¹) atTop (𝓝 0) := by
    simpa only [Function.comp_def, mul_zero] using
      (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul C_MFA
  have hevN : ∀ᶠ N : ℕ in atTop, 1 ≤ N ∧ C_MFA * (N : ℝ)⁻¹ < rem / 4 := by
    filter_upwards [eventually_ge_atTop 1,
      htendN.eventually (gt_mem_nhds (by linarith : 0 < rem / 4))] with N h1 h2
    exact ⟨h1, h2⟩
  obtain ⟨N, hN1, hN_lt⟩ := hevN.exists
  let _ : NeZero N := ⟨Nat.ne_of_gt hN1⟩
  have htendK₁ : Tendsto (fun K : ℕ ↦ T / (K : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop (R := ℝ))
  have htendK₂ :
      Tendsto (fun K : ℕ ↦ c_NA * ((1 : ℕ) : ℝ) * (N : ℝ) * (T / (K : ℝ))) atTop (𝓝 0) := by
    simpa only [mul_zero] using htendK₁.const_mul (c_NA * ((1 : ℕ) : ℝ) * (N : ℝ))
  have hevK :
      ∀ᶠ K : ℕ in atTop,
        1 ≤ K ∧ T / (K : ℝ) ≤ Δt₀ ∧
          c_NA * ((1 : ℕ) : ℝ) * (N : ℝ) * (T / (K : ℝ)) < rem / 4 := by
    filter_upwards [eventually_ge_atTop 1, htendK₁.eventually (ge_mem_nhds hΔt₀),
      htendK₂.eventually (gt_mem_nhds (by linarith : 0 < rem / 4))] with K h1 h2 h3
    exact ⟨h1, h2, h3⟩
  obtain ⟨K, hK1, hΔt_le, hK_lt⟩ := hevK.exists
  let _ : NeZero K := ⟨Nat.ne_of_gt hK1⟩
  have hKT : (K : ℝ) * (T / (K : ℝ)) = T :=
    mul_div_cancel₀ T (Nat.cast_ne_zero.mpr (NeZero.ne K))
  have hineq := hbound N K (T / (K : ℝ)) hΔt_le hKT zero_lt_one
  have hhalf := prob_const_obj_shifted_stdGaussian_le_one_half N K β₀ (T / (K : ℝ)) lam σ
  dsimp only [f, y₀, ρ₀] at hineq hhalf
  rw [fkrSuccessProbBound_def, inv_one, one_mul] at hineq
  dsimp [δ, rem] at hineq hN_lt hK_lt
  linarith [hineq, hhalf, hN_lt, hK_lt]

end ConsensusBased
