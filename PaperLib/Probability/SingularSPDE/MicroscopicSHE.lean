module

public import PaperLib.Probability.SingularSPDE.MicroscopicLimit.Predicates
public import Mathlib.Topology.ContinuousMap.Bounded.Basic

import PaperLib.Probability.SingularSPDE.MicroscopicLimit.LimitSolution
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-! # Dembo–Tsai Microscopic-to-Continuum Stochastic Heat Equation Scaling Limits
Formalizes the unbundled microscopic lattice stochastic heat equation (SHE) operators, diffusive
rescaling $(N^2 t, N x)$, unbundled martingale/covariation/hydrodynamic/initial-data predicates,
(under standard Lean axioms) base-case and hypothesis-sharpness witnesses, Skorokhod pushforwards of
the canonical
continuum SHE laws, the Dembo–Tsai (2016) microscopic-to-continuum SHE convergence megatheorem,
and its combined compact-space-time perturbation-transfer corollaries on
$\mathscr{D}([0, T], C(\mathbb{R}))$ and $\mathscr{D}((0, T], C(\mathbb{R}))$.

## Main declarations
* Discrete Laplacian, diffusive rescaling, and test pairings (under standard Lean axioms):
  `ProbabilityTheory.intDiscreteLaplacian`, `ProbabilityTheory.microscopicMacroEval`,
  `ProbabilityTheory.microscopicDriftPairing`, `ProbabilityTheory.microscopicCovErrorPairing`,
  `ProbabilityTheory.microscopicHeatMartingale`, `ProbabilityTheory.microscopicCovDensity`,
  `ProbabilityTheory.microscopicBracketMartingale`, `ProbabilityTheory.restrictPosToIcc`.
* Unbundled microscopic SHE predicates and positive/negative witnesses (in Lean with standard
  axioms): `ProbabilityTheory.HasMicroscopicHeatSemimartingale`,
  `ProbabilityTheory.HasMicroscopicErrorVanishingOn`,
  `ProbabilityTheory.HasMicroscopicMomentBoundsOn`,
  `ProbabilityTheory.HasMicroscopicNarrowWedgeMomentBounds`,
  `ProbabilityTheory.HasMicroscopicNearStationaryInit`,
  `ProbabilityTheory.HasMicroscopicNarrowWedgeInit`,
  `ProbabilityTheory.HasMicroscopicPathRealizationOn`,
  `ProbabilityTheory.HasMicroscopicPosPathRealization`.
* Base cases (under standard Lean axioms) and hypothesis-sharpness counterexamples:
  `ProbabilityTheory.microscopicShe_const_zero_coupling_baseCase`,
  `ProbabilityTheory.microscopicShe_zero_baseCase`,
  `ProbabilityTheory.not_tight_diverging_const_microscopicShe`,
  `ProbabilityTheory.zero_diffusivity_stationary_spike_sharpness`,
  `ProbabilityTheory.hasMicroscopicNarrowWedgeMomentBounds_invSqrt_dirac`,
  `ProbabilityTheory.eq_zero_of_discreteHeat_exp_bound`,
  `ProbabilityTheory.not_hasMicroscopicNarrowWedgeMomentBounds_add_nonzero_discreteHeat`,
  `ProbabilityTheory.not_hasMicroscopicHeatSemimartingale_of_ae_drift_exceeds`,
  `ProbabilityTheory.not_hasMicroscopicHeatSemimartingale_of_ae_covError_exceeds`.
* Skorokhod continuum SHE pushforward laws (`@[megatheorem_corollary]`):
  `ProbabilityTheory.skorokhodWholeLineSheLaw`, `ProbabilityTheory.skorokhodNarrowWedgeSheLaw`,
  `ProbabilityTheory.skorokhodNarrowWedgeSheLawOn`.
* Proved megatheorem and `@[megatheorem_corollary]` transfer theorems:
  `ProbabilityTheory.demboTsai_microscopic_she_convergence`,
  `ProbabilityTheory.demboTsai_nearStationary_convergence`,
  `ProbabilityTheory.demboTsai_narrowWedge_convergence`,
  `ProbabilityTheory.demboTsai_nearStationary_perturbation_transfer`,
  `ProbabilityTheory.demboTsai_narrowWedge_perturbation_transfer`. -/

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology ContDiff BoundedContinuousFunction

namespace ProbabilityTheory

/-! ### standard Lean axioms Predicate Witnesses, Base Cases, and Sharpness Counterexamples -/

section StandardAxiomsWitnesses

variable {Ω : ℕ → Type*} [mΩ : ∀ N, MeasurableSpace (Ω N)]

private lemma isAeMartingaleOn_zero_local {Ω₀ : Type*} [mΩ₀ : MeasurableSpace Ω₀]
    (μ : Measure Ω₀) (ℱ : Filtration ℝ mΩ₀) (a b : ℝ) :
    IsAeMartingaleOn μ ℱ a b (fun _ _ ↦ (0 : ℝ)) :=
  ⟨fun _ _ ↦ integrable_zero _ _ μ, fun _ _ ↦ ⟨0, measurable_const, EventuallyEq.rfl⟩,
    fun _ _ _ _ _ ↦ EventuallyEq.of_eq condExp_zero⟩

private lemma nhdsWithin_Iio_inter_Icc_neBot {t b : ℝ} (ht : t ∈ Ioc (0 : ℝ) b) :
    (𝓝[Iio t ∩ Icc 0 b] t).NeBot := by
  refine mem_closure_iff_nhdsWithin_neBot.mp (Metric.mem_closure_iff.mpr fun ε hε ↦ ?_)
  refine ⟨max (t / 2) (t - ε / 2), ⟨max_lt (half_lt_self ht.1) (by linarith),
    ⟨(half_pos ht.1).le.trans (le_max_left _ _),
      (max_le (half_lt_self ht.1).le (by linarith)).trans ht.2⟩⟩, ?_⟩
  rw [Real.dist_eq, abs_of_pos (sub_pos.mpr (max_lt (half_lt_self ht.1) (by linarith)))]
  linarith [le_max_right (t / 2) (t - ε / 2)]

private lemma tendsto_probReal_empty {P : ∀ N : ℕ, Measure (Ω N)} {S : ∀ N, Set (Ω N)}
    (hS : ∀ᶠ N in atTop, S N = ∅) : Tendsto (fun N ↦ (P N).real (S N)) atTop (𝓝 0) :=
  tendsto_const_nhds.congr' (hS.mono fun N hN ↦ by dsimp only; rw [hN, measureReal_empty])

private lemma not_tendsto_probReal_univ {P : ∀ N : ℕ, Measure (Ω N)}
    [∀ N, IsProbabilityMeasure (P N)] {S : ∀ N, Set (Ω N)} (hS : ∀ᶠ N in atTop, S N = univ) :
    ¬ Tendsto (fun N ↦ (P N).real (S N)) atTop (𝓝 0) := fun h ↦
  one_ne_zero (tendsto_nhds_unique tendsto_const_nhds
    (h.congr' (hS.mono fun N hN ↦ by dsimp only; rw [hN, probReal_univ])))

/-- Positive witness: zero drift and zero covariation errors satisfy
`ProbabilityTheory.HasMicroscopicErrorVanishingOn`. -/
theorem hasMicroscopicErrorVanishingOn_zero (a b : ℝ) (P : ∀ N : ℕ, Measure (Ω N)) :
    HasMicroscopicErrorVanishingOn a b P 0 0 :=
  ⟨fun φ _ _ ↦ Eventually.of_forall fun N ↦ .of_forall fun _ ↦
      ⟨by change IntervalIntegrable (fun _ ↦ microscopicDriftPairing N φ 0) volume a b; simp,
        by change IntervalIntegrable (fun _ ↦ microscopicCovErrorPairing N φ 0) volume a b; simp⟩,
    fun φ _ _ δ hδ ↦ tendsto_probReal_empty (Eventually.of_forall fun _ ↦
      eq_empty_of_forall_notMem fun _ ⟨_, _, hgt⟩ ↦ by
        change δ < |∫ _ in a.._, microscopicDriftPairing _ φ 0| at hgt; simp at hgt; linarith),
    fun φ _ _ δ hδ ↦ tendsto_probReal_empty (Eventually.of_forall fun _ ↦
      eq_empty_of_forall_notMem fun _ ⟨_, _, hgt⟩ ↦ by
        change δ < |∫ _ in a.._, microscopicCovErrorPairing _ φ 0| at hgt; simp at hgt; linarith)⟩

/-- Non-tautology witness: a non-vanishing $O(N^{-2})$ constant drift error fails
`ProbabilityTheory.HasMicroscopicErrorVanishingOn` on $[0, 1]$. -/
theorem not_hasMicroscopicErrorVanishingOn_inv_sq_drift (P : ∀ N : ℕ, Measure (Ω N))
    [∀ N, IsProbabilityMeasure (P N)] :
    ¬ HasMicroscopicErrorVanishingOn 0 1 P (fun N _ _ _ ↦ ((N : ℝ) ^ 2)⁻¹) 0 := fun h ↦ by
  let χ : ContDiffBump (0 : ℝ) := ⟨1, 2, zero_lt_one, one_lt_two⟩
  refine not_tendsto_probReal_univ (P := P) ?_
    (h.drift_vanish χ χ.contDiff χ.hasCompactSupport (1 / 2) (by norm_num))
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hN0 : N ≠ 0 := by omega
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (Nat.succ_le_iff.mp hN)
  have hge1 : 1 ≤ microscopicDriftPairing N χ (fun _ ↦ ((N : ℝ) ^ 2)⁻¹) := by
    rw [microscopicDriftPairing_def, ite_eq_right_iff.mpr fun hc ↦ absurd hc hN0]
    have hsum : Summable (fun x : ℤ ↦ (χ : ℝ → ℝ) ((x : ℝ) / (N : ℝ)) * ((N : ℝ) ^ 2)⁻¹) :=
      summable_of_hasFiniteSupport <|
        (Finset.finite_toSet (Finset.Icc (-(2 * (N : ℤ))) (2 * (N : ℤ)))).subset fun x hx ↦ by
          have hχne : (χ : ℝ → ℝ) ((x : ℝ) / (N : ℝ)) ≠ 0 := fun h0 ↦
            (Function.mem_support.mp hx) (by simp [h0])
          have hlt : |(x : ℝ) / (N : ℝ)| < 2 := by
            by_contra! hge; exact hχne (χ.zero_of_le_dist (by rwa [Real.dist_eq, sub_zero]))
          rcases abs_lt.mp (by rwa [abs_div, abs_of_pos hNpos, div_lt_iff₀ hNpos] at hlt) with
            ⟨hl, hr⟩
          exact Finset.mem_Icc.mpr ⟨(Int.cast_le (R := ℝ)).mp (by push_cast; linarith),
            (Int.cast_le (R := ℝ)).mp (by push_cast; linarith)⟩
    have hfin : (N : ℝ) * ((N : ℝ) ^ 2)⁻¹ ≤ ∑ x ∈ Finset.Ico (0 : ℤ) (N : ℤ),
        (χ : ℝ → ℝ) ((x : ℝ) / (N : ℝ)) * ((N : ℝ) ^ 2)⁻¹ := by
      have hcard : (N : ℝ) * ((N : ℝ) ^ 2)⁻¹ =
          ∑ _ ∈ Finset.Ico (0 : ℤ) (N : ℤ), ((N : ℝ) ^ 2)⁻¹ := by simp
      rw [hcard]
      exact Finset.sum_le_sum fun x hx ↦ by
        rcases Finset.mem_Ico.mp hx with ⟨hx0, hxN⟩
        rw [χ.one_of_mem_closedBall (by
          rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, abs_div,
            abs_of_nonneg (by exact_mod_cast hx0), abs_of_pos hNpos, div_le_one hNpos]
          exact_mod_cast hxN.le), one_mul]
    have hsub : (N : ℝ) * ((N : ℝ) ^ 2)⁻¹ ≤
        ∑' x : ℤ, (χ : ℝ → ℝ) ((x : ℝ) / (N : ℝ)) * ((N : ℝ) ^ 2)⁻¹ :=
      hfin.trans (hsum.sum_le_tsum _ fun _ _ ↦ mul_nonneg χ.nonneg (by positivity))
    exact (by field_simp : (1 : ℝ) = (N : ℝ) * ((N : ℝ) * ((N : ℝ) ^ 2)⁻¹)).trans_le
      (mul_le_mul_of_nonneg_left hsub hNpos.le)
  exact eq_univ_of_forall fun _ ↦ ⟨1, right_mem_Icc.mpr zero_le_one, by
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, one_mul]
    linarith [le_abs_self (microscopicDriftPairing N χ (fun _ ↦ ((N : ℝ) ^ 2)⁻¹))]⟩

/-- Positive witness: any constant field $Z^N \equiv c$ satisfies
`ProbabilityTheory.HasMicroscopicMomentBoundsOn`. -/
theorem hasMicroscopicMomentBoundsOn_const (a b c : ℝ) (P : ∀ N : ℕ, Measure (Ω N))
    [∀ N, IsProbabilityMeasure (P N)] :
    HasMicroscopicMomentBoundsOn a b P (fun _ _ _ _ ↦ c) := fun p _ ↦
  ⟨0, le_rfl, |c| ^ (2 * p), by positivity, Eventually.of_forall fun _ _ _ _ ↦
    ⟨integrable_const _, by simp⟩⟩

/-- Negative witness: the diverging constant field $Z^N \equiv N$ fails
`ProbabilityTheory.HasMicroscopicMomentBoundsOn` on $[0, 1]$. -/
theorem not_hasMicroscopicMomentBoundsOn_natCast (P : ∀ N : ℕ, Measure (Ω N))
    [∀ N, IsProbabilityMeasure (P N)] :
    ¬ HasMicroscopicMomentBoundsOn 0 1 P (fun N _ _ _ ↦ (N : ℝ)) := fun h ↦ by
  obtain ⟨_, _, C, _, hC⟩ := h 1 le_rfl
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp hC; obtain ⟨N₂, hN₂⟩ := exists_nat_gt (max C 1)
  have hbd := (hN₁ (max N₁ N₂) (le_max_left N₁ N₂) 0 (left_mem_Icc.mpr zero_le_one) 0).2
  simp only [Nat.cast_nonneg, abs_of_nonneg, Int.cast_zero, abs_zero, mul_zero, zero_div,
    Real.exp_zero, mul_one, integral_const, probReal_univ, smul_eq_mul, one_mul] at hbd
  have hgt : max C 1 < ((max N₁ N₂ : ℕ) : ℝ) := hN₂.trans_le (by exact_mod_cast le_max_right N₁ N₂)
  nlinarith [le_max_left C 1, le_max_right C 1]

/-- Positive witness: a constant field $Z^N \equiv c$ satisfies
`ProbabilityTheory.HasMicroscopicNearStationaryInit` with limit $z_0 \equiv c$. -/
theorem hasMicroscopicNearStationaryInit_const (c : ℝ) (P : ∀ N : ℕ, Measure (Ω N))
    [∀ N, IsProbabilityMeasure (P N)] :
    HasMicroscopicNearStationaryInit P (fun _ _ _ _ ↦ c) (ContinuousMap.const ℝ c) :=
  ⟨fun K hK δ hδ ↦ tendsto_probReal_empty <| (eventually_ge_atTop 1).mono fun N hN ↦ by
      have hi : spatialLinearInterp N (fun _ ↦ c) = ContinuousMap.const ℝ c := by
        ext x; rw [spatialLinearInterp_apply_of_ne_zero (by omega)]; simp; ring
      exact eq_empty_of_forall_notMem fun _ hgt ↦ by
        simp only [mem_ofPred, hi, lineCompactBoxSup_self hK.le, sub_zero, abs_zero] at hgt
        linarith,
    fun p hp _ _ ↦ ⟨0, le_rfl, |c| ^ (2 * p), by positivity, Eventually.of_forall fun N _ _ ↦
      ⟨integrable_const _, by simp, integrable_const _, by
        simp only [sub_self, abs_zero, zero_pow (show 2 * p ≠ 0 by omega), integral_zero]
        exact mul_nonneg (mul_nonneg (by positivity)
          (Real.rpow_nonneg (div_nonneg (abs_nonneg _) (Nat.cast_nonneg N)) _))
          (Real.exp_pos _).le⟩⟩⟩

/-- Non-tautology witness: initial profile mismatch ($Z^N \equiv 1$ vs $z_0 \equiv 0$) fails
`ProbabilityTheory.HasMicroscopicNearStationaryInit`. -/
theorem not_hasMicroscopicNearStationaryInit_mismatch (P : ∀ N : ℕ, Measure (Ω N))
    [∀ N, IsProbabilityMeasure (P N)] :
    ¬ HasMicroscopicNearStationaryInit P (fun _ _ _ _ ↦ 1) 0 := fun h ↦
  not_tendsto_probReal_univ (P := P) ((eventually_ge_atTop 1).mono fun N hN ↦ by
    have hi : spatialLinearInterp N (fun _ ↦ (1 : ℝ)) = ContinuousMap.const ℝ 1 := by
      ext x; rw [spatialLinearInterp_apply_of_ne_zero (by omega)]; simp
    have hbox : lineCompactBoxSup 1 (ContinuousMap.const ℝ (1 : ℝ)) 0 = 1 :=
      le_antisymm ((lineCompactBoxSup_le_iff zero_le_one).mpr fun _ _ ↦ by simp) <| by
        simpa using abs_sub_le_lineCompactBoxSup (R := 1) (x := 0) ⟨by norm_num, by norm_num⟩
          (ContinuousMap.const ℝ 1) 0
    exact eq_univ_of_forall fun _ ↦ by simp only [mem_ofPred, hi, hbox]; norm_num)
    (h.init_tendsto 1 zero_lt_one (1 / 2) (by norm_num))

/-- Positive witness: any discrete Dirac narrow wedge $Z^N_0(x) = a_N \mathbf{1}_{x = 0}$ with
$a_N / N \to 1$ satisfies `ProbabilityTheory.HasMicroscopicNarrowWedgeInit`. -/
theorem hasMicroscopicNarrowWedgeInit_dirac (P : ∀ N : ℕ, Measure (Ω N))
    [∀ N, IsProbabilityMeasure (P N)] {a : ℕ → ℝ}
    (ha : Tendsto (fun N : ℕ ↦ a N / (N : ℝ)) atTop (𝓝 1)) :
    HasMicroscopicNarrowWedgeInit P (fun N _ x _ ↦ if x = 0 then a N else 0) :=
  ⟨fun φ δ hδ ↦ tendsto_probReal_empty <| by
      filter_upwards [eventually_ge_atTop 1, Metric.tendsto_nhds.mp
        (by simpa using (ha.mul_const (φ 0)).sub_const (φ 0) :
          Tendsto (fun N : ℕ ↦ (a N / (N : ℝ)) * φ 0 - φ 0) atTop (𝓝 0)) δ hδ] with N hN hlt
      have hsum : (if N = 0 then (0 : ℝ) else
          (N : ℝ)⁻¹ * ∑' x : ℤ, φ ((x : ℝ) / (N : ℝ)) * (if x = 0 then a N else 0)) =
          (a N / (N : ℝ)) * φ 0 := by
        rw [ite_eq_right_iff.mpr fun hc ↦ absurd hc (by omega),
          show (fun x : ℤ ↦ φ ((x : ℝ) / (N : ℝ)) * (if x = 0 then a N else 0)) =
            fun x ↦ if x = 0 then φ 0 * a N else 0 from by ext x; split_ifs with hx <;> simp [hx],
          tsum_ite_eq]; ring
      exact eq_empty_of_forall_notMem fun _ hgt ↦ by
        rw [mem_ofPred, hsum] at hgt; rw [Real.dist_eq, sub_zero] at hlt; linarith,
    fun κ _ p _ ↦ ⟨2 ^ (2 * p), by positivity, by
      filter_upwards [eventually_ge_atTop 1, Metric.tendsto_nhds.mp ha 1 zero_lt_one] with N hN hlt
      have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (Nat.succ_le_iff.mp hN)
      have hcongr : (fun x : ℤ ↦ Real.exp (κ * |(x : ℝ)| / (N : ℝ)) *
          |if x = 0 then a N else 0|) = fun x : ℤ ↦ if x = 0 then |a N| else 0 := by
        ext x; split_ifs with hx <;> simp [hx]
      refine ⟨.of_forall fun _ ↦ by
          rw [hcongr]; exact summable_of_ne_finset_zero (s := {0}) fun x hx ↦
            ite_eq_right_iff.mpr fun hc ↦ absurd hc (Finset.notMem_singleton.mp hx),
        integrable_const _, ?_⟩
      simp only [hcongr, tsum_ite_eq, integral_const, probReal_univ, smul_eq_mul, one_mul]
      have hdiv : |a N / (N : ℝ)| ≤ 2 := by
        rw [Real.dist_eq] at hlt; linarith [abs_sub_abs_le_abs_sub (a N / (N : ℝ)) 1]
      rw [abs_div, abs_of_pos hNpos, div_eq_inv_mul] at hdiv
      exact pow_le_pow_left₀ (by positivity) hdiv (2 * p)⟩⟩

/-- Standard discrete narrow-wedge profile $Z^N_0(x) = N \mathbf{1}_{x = 0}$ satisfies
`ProbabilityTheory.HasMicroscopicNarrowWedgeInit`. -/
theorem hasMicroscopicNarrowWedgeInit_standard (P : ∀ N : ℕ, Measure (Ω N))
    [∀ N, IsProbabilityMeasure (P N)] :
    HasMicroscopicNarrowWedgeInit P (fun N _ x _ ↦ if x = 0 then (N : ℝ) else 0) :=
  hasMicroscopicNarrowWedgeInit_dirac P <| tendsto_const_nhds.congr' <|
    (eventually_ge_atTop 1).mono fun N hN ↦ (div_self (Nat.cast_ne_zero.mpr (by omega))).symm

/-- Non-tautology witness: identically zero initial data fails
`ProbabilityTheory.HasMicroscopicNarrowWedgeInit`. -/
theorem not_hasMicroscopicNarrowWedgeInit_zero (P : ∀ N : ℕ, Measure (Ω N))
    [∀ N, IsProbabilityMeasure (P N)] : ¬ HasMicroscopicNarrowWedgeInit P 0 := fun h ↦
  not_tendsto_probReal_univ (P := P)
    (Eventually.of_forall fun _ ↦ eq_univ_of_forall fun _ ↦ by simp; norm_num)
    (h.dirac_tendsto (BoundedContinuousFunction.const ℝ (1 : ℝ)) (1 / 2) (by norm_num))

private lemma hasMicroscopicHeatSemimartingale_of_det_zero_martingale {α lam T : ℝ}
    (P : ∀ N : ℕ, Measure (Ω N)) (ℱ : ∀ N : ℕ, Filtration ℝ (mΩ N))
    (Z : ∀ N : ℕ, ℝ → ℤ → Ω N → ℝ)
    (hcad : ∀ (N : ℕ) (x : ℤ) (om : Ω N),
      IsCadlag (fun τ : Icc (0 : ℝ) ((N : ℝ) ^ 2 * T) ↦ Z N τ.1 x om))
    (hadapt : ∀ (N : ℕ) (τ : ℝ) (x : ℤ), ∃ U, Measurable[ℱ N τ] U ∧ Z N τ x =ᵐ[P N] U)
    (hlap : ∀ (N : ℕ) (u : ℝ) (x : ℤ) (om : Ω N),
      (α / 2) * intDiscreteLaplacian (Z N u · om) x = 0)
    (hstat : ∀ (N : ℕ) (τ : ℝ) (x : ℤ) (om : Ω N), Z N τ x om = Z N 0 x om)
    (hcov : ∀ (N : ℕ) (u : ℝ) (x : ℤ) (om : Ω N),
      lam ^ 2 * (N : ℝ)⁻¹ * (Z N u x om) ^ 2 = 0) :
    HasMicroscopicHeatSemimartingale α lam T P ℱ Z 0 0 := by
  have hM0 : ∀ (N : ℕ) (τ : ℝ) (x : ℤ) (om : Ω N),
      microscopicHeatMartingale α (Z N) 0 τ x om = 0 :=
    fun N τ x om ↦ by
      rw [microscopicHeatMartingale_def]
      simp only [Pi.zero_apply, add_zero]
      simp_rw [hlap N, hstat N]
      simp
  have hQ0 : ∀ (N : ℕ) (u : ℝ) (x y : ℤ) (om : Ω N),
      microscopicCovDensity lam N (Z N) 0 u x y om = 0 :=
    fun N u x y om ↦ by rw [microscopicCovDensity_def]; split_ifs <;> simp [hcov N]
  refine ⟨⟨0, le_rfl, Eventually.of_forall fun N x ↦ ⟨.of_forall fun om ↦ hcad N x om,
      fun τ _ ↦ ⟨hadapt N τ x, ⟨0, measurable_const, EventuallyEq.rfl⟩⟩,
      .of_forall fun _ _ _ ↦ by simp,
      .of_forall fun om _ _ ↦ by
        simp only [Pi.zero_apply, add_zero]
        simp_rw [hlap N]
        exact intervalIntegrable_const⟩⟩,
    ⟨0, le_rfl, Eventually.of_forall fun N x ↦ ⟨.of_forall fun om ↦ by
        simp only [Pi.zero_apply, hM0 N]; exact continuous_const.isCadlag,
      fun τ _ ↦ by
        rw [show microscopicHeatMartingale α (Z N) ((0 : ∀ N, ℝ → ℤ → Ω N → ℝ) N) τ x = 0 from
          funext (hM0 N τ x)]; exact MemLp.zero,
      by
        rw [show (fun τ om ↦
            microscopicHeatMartingale α (Z N) ((0 : ∀ N, ℝ → ℤ → Ω N → ℝ) N) τ x om) =
            fun _ _ ↦ 0 from by ext τ om; exact hM0 N τ x om]
        exact isAeMartingaleOn_zero_local (P N) (ℱ N) 0 ((N : ℝ) ^ 2 * T),
      .of_forall fun om τ hτ mLeft _ hm _ ↦ by
        have := nhdsWithin_Iio_inter_Icc_neBot hτ; simp only [Pi.zero_apply, hM0 N] at hm ⊢
        rw [tendsto_nhds_unique hm tendsto_const_nhds, sub_self, abs_zero]; positivity⟩⟩,
    ⟨0, 0, le_rfl, Eventually.of_forall fun N x y ↦ ⟨fun _ _ _ _ ↦ rfl,
      fun _ _ ↦ ⟨0, measurable_const, EventuallyEq.rfl⟩,
      .of_forall fun _ _ _ ↦ by simp,
      .of_forall fun om _ _ ↦ by simp only [Pi.zero_apply, hQ0 N]; exact intervalIntegrable_const,
      by
        rw [show microscopicBracketMartingale α lam N (Z N) ((0 : ∀ N, ℝ → ℤ → Ω N → ℝ) N)
            ((0 : ∀ N, ℝ → ℤ → ℤ → Ω N → ℝ) N) x y = fun _ _ ↦ 0 from by
              ext τ om; simp [microscopicBracketMartingale_def, hM0 N, hQ0 N]]
        exact isAeMartingaleOn_zero_local (P N) (ℱ N) 0 ((N : ℝ) ^ 2 * T)⟩⟩⟩

private lemma constPath_tight_and_tendsto {T c : ℝ} (hT : 0 ≤ T)
    (P : ∀ N : ℕ, Measure (Ω N)) [∀ N, IsProbabilityMeasure (P N)] :
    let γ₀ : LineSkorokhodSpace 0 T :=
      LineSkorokhodSpace.ofContinuous 0 T (ContinuousMap.const _ (ContinuousMap.const ℝ c))
    IsLineSkorokhodTightSeqOn 0 T P (fun _ _ ↦ γ₀) ∧
      TendstoInLawSeq P (fun _ _ ↦ γ₀) ⟨Measure.dirac γ₀, inferInstance⟩ := by
  intro γ₀
  have he {N : ℕ} {s : Set (Ω N)} {ε : ℝ} (hε : 0 < ε) (hs : s = ∅) : (P N).real s < ε := by
    rw [hs, measureReal_empty]; exact hε
  refine ⟨⟨fun _ _ ε hε ↦ ⟨|c|, abs_nonneg c, Eventually.of_forall fun _ ↦ he hε <|
        eq_empty_of_forall_notMem fun _ ⟨_, _, _, hgt⟩ ↦ lt_irrefl |c| hgt⟩,
      fun _ _ η hη ε hε ↦ ⟨1, zero_lt_one, Eventually.of_forall fun _ ↦ he hε <|
        eq_empty_of_forall_notMem fun _ ⟨_, _, _, _, _, _, hgt⟩ ↦ by
          dsimp [γ₀] at hgt; rw [sub_self, abs_zero] at hgt; linarith⟩,
      fun η hη ε hε ↦ ⟨1, zero_lt_one, Eventually.of_forall fun _ ↦ he hε <|
        eq_empty_of_forall_notMem fun _ hnot ↦ hnot ⟨1, ![0, T], isIntervalSparsePartition_one hT 1,
          fun _ _ _ _ _ ↦ by dsimp [γ₀]; rw [lineCompactOpenDist_self]; exact hη.le⟩⟩⟩,
    fun _ ↦ aemeasurable_const, ?_⟩
  rw [show (fun N : ℕ ↦ ((P N).map (fun _ : Ω N ↦ γ₀)).toProbabilityMeasure) =
      fun _ ↦ (⟨Measure.dirac γ₀, inferInstance⟩ : ProbabilityMeasure (LineSkorokhodSpace 0 T)) by
    ext1 N; refine ProbabilityMeasure.toMeasure_injective ?_
    change (P N).map (fun _ : Ω N ↦ γ₀) = Measure.dirac γ₀
    rw [Measure.map_const, measure_univ, one_smul]]
  exact tendsto_const_nhds

/-- **Base Case (under standard Lean axioms) 1 (constant lattice profile at $\lambda = 0$)**: for
  any
$\alpha \in
\mathbb{R}$, $T > 0$, and $c \in \mathbb{R}$, the constant lattice profile $Z^N_\tau(x) \equiv c$
satisfies all microscopic SHE semimartingale, error-vanishing, moment, near-stationary initial, and
path-realization hypotheses and converges trivially in $\mathscr{D}([0, T], C(\mathbb{R}))$ to the
Dirac law on the constant trajectory $(t, x) \mapsto c$. -/
theorem microscopicShe_const_zero_coupling_baseCase (P : ∀ N : ℕ, Measure (Ω N))
    [∀ N, IsProbabilityMeasure (P N)] (ℱ : ∀ N : ℕ, Filtration ℝ (mΩ N))
    {α T : ℝ} (hT : 0 < T) (c : ℝ) :
    let Z : ∀ N : ℕ, ℝ → ℤ → Ω N → ℝ := fun _ _ _ _ ↦ c
    let γ₀ : LineSkorokhodSpace 0 T :=
      LineSkorokhodSpace.ofContinuous 0 T (ContinuousMap.const _ (ContinuousMap.const ℝ c))
    HasMicroscopicHeatSemimartingale α 0 T P ℱ Z 0 0 ∧
      HasMicroscopicErrorVanishingOn 0 T P 0 0 ∧ HasMicroscopicMomentBoundsOn 0 T P Z ∧
      HasMicroscopicNearStationaryInit P Z (ContinuousMap.const ℝ c) ∧
      HasMicroscopicPathRealizationOn 0 T P Z (fun _ _ ↦ γ₀) ∧
      IsLineSkorokhodTightSeqOn 0 T P (fun _ _ ↦ γ₀) ∧
      TendstoInLawSeq P (fun _ _ ↦ γ₀) ⟨Measure.dirac γ₀, inferInstance⟩ := by
  intro Z γ₀; obtain ⟨htight, hlim⟩ := constPath_tight_and_tendsto (c := c) hT.le P
  exact ⟨hasMicroscopicHeatSemimartingale_of_det_zero_martingale P ℱ Z
      (fun _ _ _ ↦ continuous_const.isCadlag) (fun _ _ _ ↦ ⟨_, measurable_const, EventuallyEq.rfl⟩)
      (fun _ _ _ _ ↦ by simp [Z]) (fun _ _ _ _ ↦ rfl) (fun _ _ _ _ ↦ by simp),
    hasMicroscopicErrorVanishingOn_zero 0 T P, hasMicroscopicMomentBoundsOn_const 0 T c P,
    hasMicroscopicNearStationaryInit_const c P,
    ⟨fun _ ↦ aemeasurable_const, (eventually_ge_atTop 1).mono fun N hN ↦ .of_forall fun _ _ ↦ by
      ext x; rw [spatialLinearInterp_apply_of_ne_zero (by omega)]; simp [γ₀, Z]; ring⟩,
    htight, hlim⟩

/-- **Base Case (under standard Lean axioms) 2 (zero lattice profile at arbitrary coupling
$\lambda$)**: for every
$\alpha, \lambda \in \mathbb{R}$ and $T > 0$, the zero field $Z^N \equiv 0$ satisfies all
microscopic SHE hypotheses and converges in $\mathscr{D}([0, T], C(\mathbb{R}))$ to $\delta_0$. -/
theorem microscopicShe_zero_baseCase (P : ∀ N : ℕ, Measure (Ω N))
    [∀ N, IsProbabilityMeasure (P N)] (ℱ : ∀ N : ℕ, Filtration ℝ (mΩ N))
    (α lam : ℝ) {T : ℝ} (hT : 0 < T) :
    HasMicroscopicHeatSemimartingale α lam T P ℱ 0 0 0 ∧
      HasMicroscopicErrorVanishingOn 0 T P 0 0 ∧ HasMicroscopicMomentBoundsOn 0 T P 0 ∧
      HasMicroscopicNearStationaryInit P 0 0 ∧
      HasMicroscopicPathRealizationOn 0 T P 0 (0 : ∀ N, Ω N → LineSkorokhodSpace 0 T) ∧
      IsLineSkorokhodTightSeqOn 0 T P (0 : ∀ N, Ω N → LineSkorokhodSpace 0 T) ∧
      TendstoInLawSeq P (0 : ∀ N, Ω N → LineSkorokhodSpace 0 T)
        ⟨Measure.dirac 0, inferInstance⟩ := by
  have hγ0 : LineSkorokhodSpace.ofContinuous 0 T
      (ContinuousMap.const (Icc (0 : ℝ) T) (ContinuousMap.const ℝ (0 : ℝ))) = 0 := by ext t x; rfl
  obtain ⟨htight, hlim⟩ := constPath_tight_and_tendsto (c := 0) hT.le P
  rw [hγ0] at htight hlim
  have hinit0 : HasMicroscopicNearStationaryInit P 0 0 := by
    have h := hasMicroscopicNearStationaryInit_const (0 : ℝ) P
    rwa [show ContinuousMap.const ℝ (0 : ℝ) = 0 from by ext; rfl] at h
  exact ⟨hasMicroscopicHeatSemimartingale_of_det_zero_martingale P ℱ 0
      (fun _ _ _ ↦ continuous_const.isCadlag) (fun _ _ _ ↦ ⟨0, measurable_const, EventuallyEq.rfl⟩)
      (fun _ _ _ _ ↦ by simp) (fun _ _ _ _ ↦ rfl) (fun _ _ _ _ ↦ by simp),
    hasMicroscopicErrorVanishingOn_zero 0 T P, hasMicroscopicMomentBoundsOn_const 0 T 0 P, hinit0,
    ⟨fun _ ↦ aemeasurable_const, Eventually.of_forall fun N ↦ .of_forall fun _ _ ↦ by
      change (0 : C(ℝ, ℝ)) = spatialLinearInterp N 0; rw [spatialLinearInterp_zero]⟩,
    htight, hlim⟩

/-- **Sharpness (under standard Lean axioms) Counterexample 1 (indispensability of uniform
initial/moment bounds)**:
the diverging constant profile $Z^N_\tau(x) \equiv N$ satisfies the microscopic heat semimartingale
($\lambda = 0$), error-vanishing, and path-realization hypotheses on $[0, 1]$, yet fails both
`HasMicroscopicMomentBoundsOn` and Skorokhod tightness `IsLineSkorokhodTightSeqOn`. -/
theorem not_tight_diverging_const_microscopicShe (P : ∀ N : ℕ, Measure (Ω N))
    [∀ N, IsProbabilityMeasure (P N)] (ℱ : ∀ N : ℕ, Filtration ℝ (mΩ N)) (α : ℝ) :
    let Z : ∀ N : ℕ, ℝ → ℤ → Ω N → ℝ := fun N _ _ _ ↦ (N : ℝ)
    let YPath : ∀ N : ℕ, Ω N → LineSkorokhodSpace 0 1 := fun N _ ↦
      LineSkorokhodSpace.ofContinuous 0 1 (ContinuousMap.const _ (ContinuousMap.const ℝ (N : ℝ)))
    HasMicroscopicHeatSemimartingale α 0 1 P ℱ Z 0 0 ∧
      HasMicroscopicErrorVanishingOn 0 1 P 0 0 ∧
      HasMicroscopicPathRealizationOn 0 1 P Z YPath ∧
      ¬ HasMicroscopicMomentBoundsOn 0 1 P Z ∧
      ¬ IsLineSkorokhodTightSeqOn 0 1 P YPath := by
  intro Z YPath
  exact ⟨hasMicroscopicHeatSemimartingale_of_det_zero_martingale P ℱ Z
      (fun _ _ _ ↦ continuous_const.isCadlag) (fun _ _ _ ↦ ⟨_, measurable_const, EventuallyEq.rfl⟩)
      (fun _ _ _ _ ↦ by simp [Z]) (fun _ _ _ _ ↦ rfl) (fun _ _ _ _ ↦ by simp),
    hasMicroscopicErrorVanishingOn_zero 0 1 P,
    ⟨fun _ ↦ aemeasurable_const, (eventually_ge_atTop 1).mono fun N hN ↦ .of_forall fun _ _ ↦ by
      ext x; rw [spatialLinearInterp_apply_of_ne_zero (by omega)]; simp [YPath, Z]; ring⟩,
    not_hasMicroscopicMomentBoundsOn_natCast P, not_isLineSkorokhodTightSeqOn_natCast P⟩

/-- **Sharpness (under standard Lean axioms) Counterexample 2 (indispensability of positive
diffusivity $\alpha > 0$)**:
the stationary lattice spike $Z^N_\tau(x) = \mathbf{1}_{x = 0}$ satisfies the microscopic heat
semimartingale, error-vanishing, and moment hypotheses at $\alpha = \lambda = 0$ while its
macroscopic interpolation remains identically zero on $\{|x| \ge 1\}$ for all $t > 0$ and all
$N \ge 1$ (contradicting strict positivity of a parabolic SHE limit), whereas it fails
`HasMicroscopicHeatSemimartingale` for every $\alpha > 0$. -/
theorem zero_diffusivity_stationary_spike_sharpness (P : ∀ N : ℕ, Measure (Ω N))
    [∀ N, IsProbabilityMeasure (P N)] (ℱ : ∀ N : ℕ, Filtration ℝ (mΩ N))
    {T : ℝ} (hT : 0 < T) :
    let Z : ∀ N : ℕ, ℝ → ℤ → Ω N → ℝ := fun _ _ x _ ↦ if x = 0 then (1 : ℝ) else 0
    HasMicroscopicHeatSemimartingale 0 0 T P ℱ Z 0 0 ∧
      HasMicroscopicErrorVanishingOn 0 T P 0 0 ∧ HasMicroscopicMomentBoundsOn 0 T P Z ∧
      (∀ (N : ℕ), 1 ≤ N → ∀ (om : Ω N) (t x : ℝ), 1 ≤ |x| →
        microscopicMacroEval N (Z N · · om) t x = 0) ∧
      ∀ α : ℝ, 0 < α → ¬ HasMicroscopicHeatSemimartingale α 0 T P ℱ Z 0 0 := by
  intro Z
  refine ⟨hasMicroscopicHeatSemimartingale_of_det_zero_martingale P ℱ Z
      (fun _ _ _ ↦ continuous_const.isCadlag) (fun _ _ _ ↦ ⟨_, measurable_const, EventuallyEq.rfl⟩)
      (fun _ _ _ _ ↦ by simp) (fun _ _ _ _ ↦ rfl) (fun _ _ _ _ ↦ by simp),
    hasMicroscopicErrorVanishingOn_zero 0 T P,
    fun p hp ↦ ⟨0, le_rfl, 1, zero_le_one, Eventually.of_forall fun N _ _ x ↦
      ⟨integrable_const (|if x = 0 then (1 : ℝ) else 0| ^ (2 * p)), by
        simp only [Z, mul_zero, zero_mul, zero_div, Real.exp_zero, mul_one, integral_const,
          probReal_univ, smul_eq_mul, one_mul]
        split_ifs
        · simp
        · rw [abs_zero, zero_pow (by omega)]; exact zero_le_one⟩⟩,
    fun N hN om t x hx ↦ ?_, fun α hα hsemi ↦ ?_⟩
  · have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    rw [microscopicMacroEval_def, spatialLinearInterp_apply_of_ne_zero (by omega)]
    have hNx : 1 ≤ |(N : ℝ) * x| := by
      rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg N)]; nlinarith
    have h0 : ⌊(N : ℝ) * x⌋ ≠ 0 := fun hf ↦ by
      rcases le_or_gt 0 ((N : ℝ) * x) with hnn | hneg
      · rw [abs_of_nonneg hnn] at hNx
        have hlt := Int.lt_floor_add_one ((N : ℝ) * x); rw [hf] at hlt; simp at hlt; linarith
      · rw [abs_of_neg hneg] at hNx
        have hle := Int.floor_le ((N : ℝ) * x); rw [hf] at hle; simp at hle; linarith
    have hterm2 : Int.fract ((N : ℝ) * x) * (if ⌊(N : ℝ) * x⌋ + 1 = 0 then (1 : ℝ) else 0) = 0 := by
      by_cases h1 : ⌊(N : ℝ) * x⌋ + 1 = 0
      · have hf' : ⌊(N : ℝ) * x⌋ = -1 := by omega
        have hle := Int.floor_le ((N : ℝ) * x); have hlt := Int.lt_floor_add_one ((N : ℝ) * x)
        rw [hf'] at hle hlt; norm_num at hle hlt; rw [abs_of_neg hlt] at hNx
        rw [Int.fract, show (N : ℝ) * x = -1 by linarith]; norm_num
      · simp [h1]
    simp [Z, h0, hterm2]
  · obtain ⟨_, _, hev⟩ := hsemi.martingale
    obtain ⟨N, hN, hN1⟩ := (hev.and (eventually_ge_atTop 1)).exists
    have hTN_pos : 0 < (N : ℝ) ^ 2 * T := by
      have : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (Nat.succ_le_iff.mp hN1)
      positivity
    have hM_eval : ∀ (τ : ℝ) (om : Ω N),
        microscopicHeatMartingale α (Z N) ((0 : ∀ N, ℝ → ℤ → Ω N → ℝ) N) τ 0 om = α * τ :=
      fun τ om ↦ by
        rw [microscopicHeatMartingale_def]
        simp only [Z, Pi.zero_apply, add_zero, sub_self, zero_sub]
        rw [show (fun _ : ℝ ↦
              (α / 2) * intDiscreteLaplacian (fun x : ℤ ↦ if x = 0 then (1 : ℝ) else 0) 0) =
            fun _ ↦ -α from funext fun _ ↦ by rw [intDiscreteLaplacian_indicator_zero]; ring,
          intervalIntegral.integral_const, sub_zero, smul_eq_mul]; ring
    have hint_eq := integral_congr_ae <| (hN 0).2.2.1.2.2 0 (left_mem_Icc.mpr hTN_pos.le)
      ((N : ℝ) ^ 2 * T) (right_mem_Icc.mpr hTN_pos.le) hTN_pos.le
    rw [MeasureTheory.integral_condExp ((ℱ N).le 0)] at hint_eq
    simp only [hM_eval, mul_zero, integral_const, probReal_univ, smul_eq_mul, one_mul] at hint_eq
    linarith [mul_pos hα hTN_pos]

/-- Narrow-wedge moment bounds on $[0, T]$ imply uniform moment bounds on every $[\varepsilon, T]$
with $\varepsilon > 0$. -/
theorem HasMicroscopicNarrowWedgeMomentBounds.momentBoundsOn {T ε : ℝ} (hε : 0 < ε)
    {P : ∀ N : ℕ, Measure (Ω N)} {Z : ∀ N : ℕ, ℝ → ℤ → Ω N → ℝ}
    (h : HasMicroscopicNarrowWedgeMomentBounds T P Z) :
    HasMicroscopicMomentBoundsOn ε T P Z := fun p hp ↦ by
  obtain ⟨κ, hκ, C, hC, hev⟩ := h p hp
  refine ⟨κ, hκ, C * (ε ^ p)⁻¹, by positivity, hev.mono fun N hN t ht x ↦ ?_⟩
  obtain ⟨hint, hle⟩ := hN t ⟨hε.le.trans ht.1, ht.2⟩ x
  have hinv_nn : (0 : ℝ) ≤ ((N : ℝ) ^ 2)⁻¹ := by positivity
  have hinv : ((t + ((N : ℝ) ^ 2)⁻¹) ^ p)⁻¹ ≤ (ε ^ p)⁻¹ :=
    inv_anti₀ (pow_pos hε p) (pow_le_pow_left₀ hε.le (by linarith [ht.1]) p)
  exact ⟨hint, hle.trans <|
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hinv hC) (Real.exp_pos _).le⟩

/-- Uniform moment bounds on $[0, T]$ imply
`ProbabilityTheory.HasMicroscopicNarrowWedgeMomentBounds` on $[0, T]$. -/
theorem hasMicroscopicNarrowWedgeMomentBounds_of_momentBoundsOn {T : ℝ}
    {P : ∀ N : ℕ, Measure (Ω N)} {Z : ∀ N : ℕ, ℝ → ℤ → Ω N → ℝ}
    (h : HasMicroscopicMomentBoundsOn 0 T P Z) :
    HasMicroscopicNarrowWedgeMomentBounds T P Z := fun p hp ↦ by
  obtain ⟨κ, hκ, C, hC, hev⟩ := h p hp
  refine ⟨κ, hκ, C * (max T 0 + 1) ^ p, by positivity,
    (hev.and (eventually_ge_atTop 1)).mono fun N ⟨hN, hN1⟩ t ht x ↦ ?_⟩
  obtain ⟨hint, hle⟩ := hN t ht x
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (Nat.succ_le_iff.mp hN1)
  have hinv_pos : (0 : ℝ) < ((N : ℝ) ^ 2)⁻¹ := by positivity
  have hinv_le : ((N : ℝ) ^ 2)⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ (one_le_pow₀ (by exact_mod_cast hN1))
  have hpos : 0 < t + ((N : ℝ) ^ 2)⁻¹ := by linarith [ht.1]
  have hsum_le : t + ((N : ℝ) ^ 2)⁻¹ ≤ max T 0 + 1 := by
    linarith [ht.2.trans (le_max_left T 0)]
  have h1 : (1 : ℝ) ≤ (max T 0 + 1) ^ p * ((t + ((N : ℝ) ^ 2)⁻¹) ^ p)⁻¹ := by
    rw [← div_eq_mul_inv, one_le_div (pow_pos hpos p)]
    exact pow_le_pow_left₀ hpos.le hsum_le p
  refine ⟨hint, hle.trans ?_⟩
  calc C * Real.exp (2 * (p : ℝ) * κ * |(x : ℝ)| / (N : ℝ))
    _ = C * 1 * Real.exp (2 * (p : ℝ) * κ * |(x : ℝ)| / (N : ℝ)) := by ring
    _ ≤ C * ((max T 0 + 1) ^ p * ((t + ((N : ℝ) ^ 2)⁻¹) ^ p)⁻¹) *
        Real.exp (2 * (p : ℝ) * κ * |(x : ℝ)| / (N : ℝ)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 hC) (Real.exp_pos _).le
    _ = C * (max T 0 + 1) ^ p * ((t + ((N : ℝ) ^ 2)⁻¹) ^ p)⁻¹ *
        Real.exp (2 * (p : ℝ) * κ * |(x : ℝ)| / (N : ℝ)) := by ring

/-- Positive witness: the parabolically scaled discrete Dirac profile
$Z^N_\tau(x) = (N / \sqrt{\tau + 1})\,\mathbf{1}_{x = 0}$ simultaneously satisfies
`ProbabilityTheory.HasMicroscopicNarrowWedgeInit` and
`ProbabilityTheory.HasMicroscopicNarrowWedgeMomentBounds` on $[0, T]$. -/
theorem hasMicroscopicNarrowWedgeMomentBounds_invSqrt_dirac (T : ℝ)
    (P : ∀ N : ℕ, Measure (Ω N)) [∀ N, IsProbabilityMeasure (P N)] :
    let Z : ∀ N : ℕ, ℝ → ℤ → Ω N → ℝ :=
      fun N τ x _ ↦ if x = 0 then (N : ℝ) / Real.sqrt (τ + 1) else 0
    HasMicroscopicNarrowWedgeInit P Z ∧ HasMicroscopicNarrowWedgeMomentBounds T P Z := by
  intro Z
  refine ⟨?_, fun p hp ↦ ⟨0, le_rfl, 1, zero_le_one,
    (eventually_ge_atTop 1).mono fun N hN t ht x ↦ ?_⟩⟩
  · have hstd := hasMicroscopicNarrowWedgeInit_standard P
    exact ⟨fun φ ↦ by simpa [Z] using hstd.dirac_tendsto φ,
      fun κ hκ p hp ↦ by simpa [Z] using hstd.weighted_moments κ hκ p hp⟩
  · dsimp only [Z]
    refine ⟨integrable_const _, ?_⟩
    simp only [mul_zero, zero_mul, zero_div, Real.exp_zero, mul_one, one_mul,
      integral_const, probReal_univ, smul_eq_mul]
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (Nat.succ_le_iff.mp hN)
    have ht0 : 0 ≤ t := ht.1
    have hden_pos : 0 < (N : ℝ) ^ 2 * t + 1 := by
      have : 0 ≤ (N : ℝ) ^ 2 * t := mul_nonneg (sq_nonneg _) ht0
      linarith
    split_ifs with hx
    · have hbase : |(N : ℝ) / Real.sqrt ((N : ℝ) ^ 2 * t + 1)| ^ 2 =
          (t + ((N : ℝ) ^ 2)⁻¹)⁻¹ := by
        rw [sq_abs, div_pow, Real.sq_sqrt hden_pos.le]
        have hN2 : (N : ℝ) ^ 2 ≠ 0 := pow_ne_zero 2 hNpos.ne'
        have htN : t + ((N : ℝ) ^ 2)⁻¹ ≠ 0 := by positivity
        field_simp [hN2, htN, hden_pos.ne']
      rw [pow_mul, hbase, inv_pow]
    · rw [abs_zero, zero_pow (by omega)]
      positivity

/-- **Discrete Heat Uniqueness under Exponential Spatial Growth**: any solution
$w : \mathbb{R} \times \mathbb{Z} \to \mathbb{R}$ of the integral discrete heat equation
$w(\tau, x) = \int_0^\tau \frac{\alpha}{2}\Delta_{\mathrm{disc}} w(u)(x)\,\mathrm{d}u$ on $[0, S]$
satisfying a uniform spatial growth bound $|w(\tau, x)| \le C e^{a |x|}$ vanishes identically on
$[0, S] \times \mathbb{Z}$. -/
theorem eq_zero_of_discreteHeat_exp_bound {α S C a : ℝ} (hC : 0 ≤ C) (ha : 0 ≤ a)
    {w : ℝ → ℤ → ℝ}
    (hint : ∀ τ ∈ Icc (0 : ℝ) S, ∀ x : ℤ,
      IntervalIntegrable (fun u ↦ (α / 2) * intDiscreteLaplacian (w u) x) volume 0 τ)
    (heq : ∀ τ ∈ Icc (0 : ℝ) S, ∀ x : ℤ,
      w τ x = ∫ u in (0 : ℝ)..τ, (α / 2) * intDiscreteLaplacian (w u) x)
    (hbd : ∀ τ ∈ Icc (0 : ℝ) S, ∀ x : ℤ, |w τ x| ≤ C * Real.exp (a * |(x : ℝ)|)) :
    ∀ τ ∈ Icc (0 : ℝ) S, ∀ x : ℤ, w τ x = 0 := by
  let L : ℝ := |α| * (Real.exp a + 1)
  have hL : 0 ≤ L := by positivity
  have hiter : ∀ k : ℕ, ∀ τ ∈ Icc (0 : ℝ) S, ∀ x : ℤ,
      |w τ x| ≤ C * Real.exp (a * |(x : ℝ)|) * ((L * τ) ^ k / (k.factorial : ℝ)) := by
    intro k
    induction k with
    | zero => intro τ hτ x; simpa using hbd τ hτ x
    | succ k ih =>
      intro τ hτ x
      have hexp_shift : ∀ y : ℤ, |(y : ℝ)| ≤ |(x : ℝ)| + 1 →
          Real.exp (a * |(y : ℝ)|) ≤ Real.exp a * Real.exp (a * |(x : ℝ)|) := fun y hy ↦ by
        rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by nlinarith)
      have hstep : ∀ u ∈ Icc (0 : ℝ) τ,
          |(α / 2) * intDiscreteLaplacian (w u) x| ≤
            C * Real.exp (a * |(x : ℝ)|) * (L ^ (k + 1) / (k.factorial : ℝ)) * u ^ k := by
        intro u hu
        have huS : u ∈ Icc (0 : ℝ) S := ⟨hu.1, hu.2.trans hτ.2⟩
        have hxp1 : |((x + 1 : ℤ) : ℝ)| ≤ |(x : ℝ)| + 1 := by
          push_cast; linarith [abs_add_le (x : ℝ) 1, (abs_one : |(1 : ℝ)| = 1)]
        have hxm1 : |((x - 1 : ℤ) : ℝ)| ≤ |(x : ℝ)| + 1 := by
          push_cast; linarith [abs_sub (x : ℝ) 1, (abs_one : |(1 : ℝ)| = 1)]
        have hfac_nn : 0 ≤ (L * u) ^ k / (k.factorial : ℝ) :=
          div_nonneg (pow_nonneg (mul_nonneg hL hu.1) k) (Nat.cast_nonneg _)
        have hlap_abs : |intDiscreteLaplacian (w u) x| ≤
            |w u (x + 1)| + |w u (x - 1)| + 2 * |w u x| := by
          rw [intDiscreteLaplacian_def]
          calc |w u (x + 1) + w u (x - 1) - 2 * w u x|
            _ ≤ |w u (x + 1) + w u (x - 1)| + |2 * w u x| := abs_sub _ _
            _ ≤ |w u (x + 1)| + |w u (x - 1)| + 2 * |w u x| := by
                rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
                linarith [abs_add_le (w u (x + 1)) (w u (x - 1))]
        have h1 : |w u (x + 1)| ≤ C * (Real.exp a * Real.exp (a * |(x : ℝ)|)) *
            ((L * u) ^ k / (k.factorial : ℝ)) :=
          (ih u huS (x + 1)).trans (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (hexp_shift (x + 1) hxp1) hC) hfac_nn)
        have h2 : |w u (x - 1)| ≤ C * (Real.exp a * Real.exp (a * |(x : ℝ)|)) *
            ((L * u) ^ k / (k.factorial : ℝ)) :=
          (ih u huS (x - 1)).trans (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (hexp_shift (x - 1) hxm1) hC) hfac_nn)
        have h0 := ih u huS x
        have hsum_le : |w u (x + 1)| + |w u (x - 1)| + 2 * |w u x| ≤
            2 * (Real.exp a + 1) * (C * Real.exp (a * |(x : ℝ)|)) *
              ((L * u) ^ k / (k.factorial : ℝ)) := by linarith
        calc |(α / 2) * intDiscreteLaplacian (w u) x|
          _ = (|α| / 2) * |intDiscreteLaplacian (w u) x| := by
              rw [abs_mul, abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
          _ ≤ (|α| / 2) * (2 * (Real.exp a + 1) * (C * Real.exp (a * |(x : ℝ)|)) *
                ((L * u) ^ k / (k.factorial : ℝ))) :=
              mul_le_mul_of_nonneg_left (hlap_abs.trans hsum_le) (by positivity)
          _ = C * Real.exp (a * |(x : ℝ)|) * (L ^ (k + 1) / (k.factorial : ℝ)) * u ^ k := by
              dsimp [L]; rw [mul_pow, pow_succ]; ring
      rw [heq τ hτ x]
      calc |∫ u in (0 : ℝ)..τ, (α / 2) * intDiscreteLaplacian (w u) x|
        _ ≤ ∫ u in (0 : ℝ)..τ, |(α / 2) * intDiscreteLaplacian (w u) x| :=
            intervalIntegral.abs_integral_le_integral_abs hτ.1
        _ ≤ ∫ u in (0 : ℝ)..τ,
              C * Real.exp (a * |(x : ℝ)|) * (L ^ (k + 1) / (k.factorial : ℝ)) * u ^ k :=
            intervalIntegral.integral_mono_on hτ.1 (hint τ hτ x).abs
              (((continuous_pow k).intervalIntegrable 0 τ).const_mul _) hstep
        _ = C * Real.exp (a * |(x : ℝ)|) * (L ^ (k + 1) / (k.factorial : ℝ)) *
              ∫ u in (0 : ℝ)..τ, u ^ k := intervalIntegral.integral_const_mul _ _
        _ = C * Real.exp (a * |(x : ℝ)|) * ((L * τ) ^ (k + 1) / ((k + 1).factorial : ℝ)) := by
            rw [integral_pow, zero_pow (Nat.succ_ne_zero k), sub_zero, Nat.factorial_succ,
              Nat.cast_mul, Nat.cast_add_one]
            have hk1 : ((k : ℝ) + 1) ≠ 0 := by positivity
            have hkfac : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
            rw [mul_pow (a := L) (b := τ)]; field_simp [hk1, hkfac]
  intro τ hτ x
  have hlim : Tendsto (fun k : ℕ ↦
      C * Real.exp (a * |(x : ℝ)|) * ((L * τ) ^ k / (k.factorial : ℝ))) atTop (𝓝 0) := by
    simpa using (Real.summable_pow_div_factorial (L * τ)).tendsto_atTop_zero.const_mul
      (C * Real.exp (a * |(x : ℝ)|))
  exact abs_eq_zero.mp (le_antisymm (ge_of_tendsto' hlim fun k ↦ hiter k τ hτ x) (abs_nonneg _))

/-- **Sharpness (under standard Lean axioms) Witness 3 (blocking discrete Tychonoff waves)**: adding
any nonzero
zero-initial-data deterministic discrete heat solution $w$ to a field $Z_0$ satisfying
`ProbabilityTheory.HasMicroscopicNarrowWedgeMomentBounds` destroys
`ProbabilityTheory.HasMicroscopicNarrowWedgeMomentBounds`. -/
theorem not_hasMicroscopicNarrowWedgeMomentBounds_add_nonzero_discreteHeat {α T : ℝ} (hT : 0 < T)
    (P : ∀ N : ℕ, Measure (Ω N)) [∀ N, IsProbabilityMeasure (P N)]
    {Z₀ : ∀ N : ℕ, ℝ → ℤ → Ω N → ℝ} (hZ₀ : HasMicroscopicNarrowWedgeMomentBounds T P Z₀)
    {w : ℝ → ℤ → ℝ}
    (hint : ∀ τ : ℝ, 0 ≤ τ → ∀ x : ℤ,
      IntervalIntegrable (fun u ↦ (α / 2) * intDiscreteLaplacian (w u) x) volume 0 τ)
    (heq : ∀ τ : ℝ, 0 ≤ τ → ∀ x : ℤ,
      w τ x = ∫ u in (0 : ℝ)..τ, (α / 2) * intDiscreteLaplacian (w u) x)
    {τ₀ : ℝ} (hτ₀ : 0 ≤ τ₀) {x₀ : ℤ} (hne : w τ₀ x₀ ≠ 0) :
    ¬ HasMicroscopicNarrowWedgeMomentBounds T P (fun N τ x om ↦ Z₀ N τ x om + w τ x) := fun hZ ↦ by
  obtain ⟨κ₀, hκ₀, C₀, hC₀, hev₀⟩ := hZ₀ 1 le_rfl
  obtain ⟨κ₁, hκ₁, C₁, hC₁, hev₁⟩ := hZ 1 le_rfl
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (Real.sqrt (τ₀ / T))
  obtain ⟨N, ⟨hZ₀N, hZN⟩, hN1, hNge⟩ :=
    ((hev₀.and hev₁).and ((eventually_ge_atTop 1).and (eventually_ge_atTop N₀))).exists
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (Nat.succ_le_iff.mp hN1)
  have hτ₀_le : τ₀ ≤ (N : ℝ) ^ 2 * T := by
    have hgt : Real.sqrt (τ₀ / T) < (N : ℝ) := hN₀.trans_le (by exact_mod_cast hNge)
    have hsq : τ₀ / T ≤ (N : ℝ) ^ 2 := by
      rw [← Real.sq_sqrt (div_nonneg hτ₀ hT.le)]
      exact pow_le_pow_left₀ (Real.sqrt_nonneg _) hgt.le 2
    exact (div_le_iff₀ hT).mp hsq
  let a : ℝ := 2 * max κ₀ κ₁ / (N : ℝ)
  let C : ℝ := 1 + 2 * (C₀ + C₁) * (N : ℝ) ^ 2
  have ha : 0 ≤ a := div_nonneg (mul_nonneg (by norm_num) (le_max_of_le_left hκ₀)) hNpos.le
  have hC : 0 ≤ C := by positivity
  have hbd : ∀ τ ∈ Icc (0 : ℝ) ((N : ℝ) ^ 2 * T), ∀ x : ℤ,
      |w τ x| ≤ C * Real.exp (a * |(x : ℝ)|) := by
    intro τ hτ x
    let t : ℝ := τ / (N : ℝ) ^ 2
    have ht : t ∈ Icc (0 : ℝ) T :=
      ⟨div_nonneg hτ.1 (sq_nonneg _),
        (div_le_iff₀ (sq_pos_of_pos hNpos)).mpr (by linarith [hτ.2])⟩
    have hNt : (N : ℝ) ^ 2 * t = τ := mul_div_cancel₀ τ (pow_ne_zero 2 hNpos.ne')
    obtain ⟨hint₀, hle₀⟩ := hZ₀N t ht x
    obtain ⟨hint₁, hle₁⟩ := hZN t ht x
    rw [hNt] at hint₀ hle₀ hint₁ hle₁
    have hpt : ∀ om : Ω N,
        |w τ x| ^ 2 ≤ 2 * |Z₀ N τ x om| ^ 2 + 2 * |Z₀ N τ x om + w τ x| ^ 2 := fun om ↦ by
      have habs : |w τ x| ≤ |Z₀ N τ x om + w τ x| + |Z₀ N τ x om| :=
        calc |w τ x| = |(Z₀ N τ x om + w τ x) - Z₀ N τ x om| := by ring_nf
          _ ≤ |Z₀ N τ x om + w τ x| + |Z₀ N τ x om| := abs_sub _ _
      nlinarith [sq_nonneg (|Z₀ N τ x om + w τ x| - |Z₀ N τ x om|), abs_nonneg (w τ x)]
    have hsq_le : |w τ x| ^ 2 ≤
        2 * ∫ om, |Z₀ N τ x om| ^ 2 ∂P N + 2 * ∫ om, |Z₀ N τ x om + w τ x| ^ 2 ∂P N := by
      have hint_rhs : Integrable
          (fun om ↦ 2 * |Z₀ N τ x om| ^ 2 + 2 * |Z₀ N τ x om + w τ x| ^ 2) (P N) :=
        (hint₀.const_mul 2).add (hint₁.const_mul 2)
      have hm := integral_mono (integrable_const (|w τ x| ^ 2)) hint_rhs hpt
      rw [integral_const, probReal_univ, smul_eq_mul, one_mul,
        integral_add (hint₀.const_mul 2) (hint₁.const_mul 2),
        integral_const_mul, integral_const_mul] at hm
      exact hm
    have hinv_le : ((t + ((N : ℝ) ^ 2)⁻¹) ^ 1)⁻¹ ≤ (N : ℝ) ^ 2 :=
      calc ((t + ((N : ℝ) ^ 2)⁻¹) ^ 1)⁻¹ = (t + ((N : ℝ) ^ 2)⁻¹)⁻¹ := by rw [pow_one]
        _ ≤ (((N : ℝ) ^ 2)⁻¹)⁻¹ := inv_anti₀ (by positivity) (by linarith [ht.1])
        _ = (N : ℝ) ^ 2 := inv_inv _
    have hexp0 : Real.exp (2 * ((1 : ℕ) : ℝ) * κ₀ * |(x : ℝ)| / (N : ℝ)) ≤
        Real.exp (a * |(x : ℝ)|) := by
      refine Real.exp_le_exp.mpr ?_
      dsimp [a]; rw [Nat.cast_one, mul_one, div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (le_max_left κ₀ κ₁) (by norm_num))
          (abs_nonneg _)) hNpos.le
    have hexp1 : Real.exp (2 * ((1 : ℕ) : ℝ) * κ₁ * |(x : ℝ)| / (N : ℝ)) ≤
        Real.exp (a * |(x : ℝ)|) := by
      refine Real.exp_le_exp.mpr ?_
      dsimp [a]; rw [Nat.cast_one, mul_one, div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (le_max_right κ₀ κ₁) (by norm_num))
          (abs_nonneg _)) hNpos.le
    have h0' : ∫ om, |Z₀ N τ x om| ^ 2 ∂P N ≤ C₀ * (N : ℝ) ^ 2 * Real.exp (a * |(x : ℝ)|) :=
      hle₀.trans <| mul_le_mul (mul_le_mul_of_nonneg_left hinv_le hC₀) hexp0
        (Real.exp_pos _).le (by positivity)
    have h1' : ∫ om, |Z₀ N τ x om + w τ x| ^ 2 ∂P N ≤
        C₁ * (N : ℝ) ^ 2 * Real.exp (a * |(x : ℝ)|) :=
      hle₁.trans <| mul_le_mul (mul_le_mul_of_nonneg_left hinv_le hC₁) hexp1
        (Real.exp_pos _).le (by positivity)
    have hexp_ge1 : (1 : ℝ) ≤ Real.exp (a * |(x : ℝ)|) :=
      Real.one_le_exp (mul_nonneg ha (abs_nonneg _))
    have hlin : |w τ x| ≤ 1 + |w τ x| ^ 2 := by nlinarith [sq_nonneg (|w τ x| - 1)]
    dsimp [C]
    nlinarith
  exact hne <| eq_zero_of_discreteHeat_exp_bound hC ha
    (fun τ hτ x ↦ hint τ hτ.1 x) (fun τ hτ x ↦ heq τ hτ.1 x) hbd τ₀ ⟨hτ₀, hτ₀_le⟩ x₀

private lemma exists_mem_Icc_of_ae_restrict {a b : ℝ} (hab : a < b) {p : ℝ → Prop}
    (hp : ∀ᵐ τ ∂volume.restrict (Icc a b), p τ) : ∃ τ ∈ Icc a b, p τ := by
  by_contra hnot
  have hzero : volume (Icc a b) = 0 := by
    have h1 : volume.restrict (Icc a b) (Icc a b) = 0 :=
      measure_mono_null (s := Icc a b) (t := {τ | ¬ p τ})
        (fun τ hτ hpτ ↦ hnot ⟨τ, hτ, hpτ⟩) (ae_iff.mp hp)
    simpa [Measure.restrict_apply_self] using h1
  rw [Real.volume_Icc, ENNReal.ofReal_eq_zero] at hzero; linarith

private lemma eventually_mul_lt_nat_mul {c M : ℝ} (hc : 0 < c) :
    ∀ᶠ N : ℕ in atTop, 1 ≤ N ∧ M < c * (N : ℝ) :=
  (eventually_ge_atTop (max 1 (Nat.ceil (M / c) + 1))).mono fun N hN ↦ by
    have h3 : (Nat.ceil (M / c) : ℝ) + 1 ≤ (N : ℝ) := by
      exact_mod_cast (le_max_right _ _).trans hN
    have hlt : M / c < (N : ℝ) := by linarith [Nat.le_ceil (M / c)]
    exact ⟨(le_max_left _ _).trans hN, by rw [mul_comm]; exact (div_lt_iff₀ hc).mp hlt⟩

/-- Sharpness witness for the pathwise drift bound in `HasMicroscopicHeatSemimartingale`:
a uniform positive lower bound on `|D|` holding Lebesgue-a.e. in microscopic time while `|Z|` is
uniformly bounded refutes `HasMicroscopicHeatSemimartingale` (even if `D = 0` a.s. at fixed `τ`). -/
theorem not_hasMicroscopicHeatSemimartingale_of_ae_drift_exceeds {α lam T a c B : ℝ}
    (ha : 0 ≤ a) (haT : a < T) (hc : 0 < c)
    (P : ∀ N : ℕ, Measure (Ω N)) [∀ N, IsProbabilityMeasure (P N)]
    (ℱ : ∀ N : ℕ, Filtration ℝ (mΩ N))
    (Z D : ∀ N : ℕ, ℝ → ℤ → Ω N → ℝ) (E : ∀ N : ℕ, ℝ → ℤ → ℤ → Ω N → ℝ) (x : ℤ)
    (hZ : ∀ᶠ N : ℕ in atTop, ∀ᵐ om ∂P N, ∀ τ ∈ Icc ((N : ℝ) ^ 2 * a) ((N : ℝ) ^ 2 * T),
      |Z N τ x om| ≤ B)
    (hD : ∀ᶠ N : ℕ in atTop, ∀ᵐ om ∂P N,
      ∀ᵐ τ ∂volume.restrict (Icc ((N : ℝ) ^ 2 * a) ((N : ℝ) ^ 2 * T)), c ≤ |D N τ x om|) :
    ¬ HasMicroscopicHeatSemimartingale α lam T P ℱ Z D E := by
  intro hSemi; obtain ⟨C_D, hCD, hfd⟩ := hSemi.field_drift
  obtain ⟨N, ⟨h1, hlt⟩, hfdN, hZN, hDN⟩ :=
    ((eventually_mul_lt_nat_mul (M := C_D * B) hc).and (hfd.and (hZ.and hD))).exists
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast h1
  have hNpos : (0 : ℝ) < (N : ℝ) := by linarith
  obtain ⟨om, hbdD, hbdZ, hlbD⟩ := ((hfdN x).2.2.1.and (hZN.and hDN)).exists
  obtain ⟨τ, hτ, hτD⟩ := exists_mem_Icc_of_ae_restrict
    (mul_lt_mul_of_pos_left haT (sq_pos_of_pos hNpos)) hlbD
  have hle : c ≤ C_D * ((N : ℝ) ^ 2)⁻¹ * B := hτD.trans <|
    (hbdD τ ⟨le_trans (by positivity) hτ.1, hτ.2⟩).trans <|
      mul_le_mul_of_nonneg_left (hbdZ τ hτ) (by positivity)
  have hlt' : C_D * ((N : ℝ) ^ 2)⁻¹ * B < c := by
    rw [mul_right_comm, ← div_eq_mul_inv, div_lt_iff₀ (sq_pos_of_pos hNpos)]
    have hNsq : (N : ℝ) ≤ (N : ℝ) ^ 2 := by nlinarith
    linarith [mul_le_mul_of_nonneg_left hNsq hc.le]
  linarith

/-- Sharpness witness for the pathwise covariation-error bound in
`HasMicroscopicHeatSemimartingale`: a uniform positive lower bound on `|E|` holding Lebesgue-a.e.
in microscopic time while `|Z|` is uniformly bounded refutes `HasMicroscopicHeatSemimartingale`. -/
theorem not_hasMicroscopicHeatSemimartingale_of_ae_covError_exceeds {α lam T a c B : ℝ}
    (ha : 0 ≤ a) (haT : a < T) (hc : 0 < c)
    (P : ∀ N : ℕ, Measure (Ω N)) [∀ N, IsProbabilityMeasure (P N)]
    (ℱ : ∀ N : ℕ, Filtration ℝ (mΩ N))
    (Z D : ∀ N : ℕ, ℝ → ℤ → Ω N → ℝ) (E : ∀ N : ℕ, ℝ → ℤ → ℤ → Ω N → ℝ) (x y : ℤ)
    (hZ : ∀ᶠ N : ℕ in atTop, ∀ᵐ om ∂P N, ∀ τ ∈ Icc ((N : ℝ) ^ 2 * a) ((N : ℝ) ^ 2 * T),
      |Z N τ x om| ≤ B ∧ |Z N τ y om| ≤ B)
    (hE : ∀ᶠ N : ℕ in atTop, ∀ᵐ om ∂P N,
      ∀ᵐ τ ∂volume.restrict (Icc ((N : ℝ) ^ 2 * a) ((N : ℝ) ^ 2 * T)), c ≤ |E N τ x y om|) :
    ¬ HasMicroscopicHeatSemimartingale α lam T P ℱ Z D E := by
  intro hSemi; obtain ⟨_, C_E, hCE, hbr⟩ := hSemi.bracket
  obtain ⟨N, ⟨h1, hlt⟩, hbrN, hZN, hEN⟩ :=
    ((eventually_mul_lt_nat_mul (M := C_E * B * B) hc).and (hbr.and (hZ.and hE))).exists
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one h1)
  obtain ⟨om, hbdE, hbdZ, hlbE⟩ := ((hbrN x y).2.2.1.and (hZN.and hEN)).exists
  obtain ⟨τ, hτ, hτE⟩ := exists_mem_Icc_of_ae_restrict
    (mul_lt_mul_of_pos_left haT (sq_pos_of_pos hNpos)) hlbE
  have hmul : |Z N τ x om| * |Z N τ y om| ≤ B * B :=
    mul_le_mul (hbdZ τ hτ).1 (hbdZ τ hτ).2 (abs_nonneg _) ((abs_nonneg _).trans (hbdZ τ hτ).1)
  have hle : c ≤ C_E * (N : ℝ)⁻¹ * (B * B) := hτE.trans <|
    (hbdE τ ⟨le_trans (by positivity) hτ.1, hτ.2⟩).trans <| by
      rw [mul_assoc (C_E * (N : ℝ)⁻¹)]; exact mul_le_mul_of_nonneg_left hmul (by positivity)
  have hlt' : C_E * (N : ℝ)⁻¹ * (B * B) < c := by
    rw [show C_E * (N : ℝ)⁻¹ * (B * B) = C_E * B * B / (N : ℝ) by ring, div_lt_iff₀ hNpos]; linarith
  linarith

end StandardAxiomsWitnesses

/-! ### Skorokhod Pushforwards of Canonical Continuum SHE Laws (`@[megatheorem_corollary]`) -/

section SkorokhodContinuumSheLaws

/-- Canonical pushforward Borel probability law on $\mathscr{D}([0, T], C(\mathbb{R}))$ of the
continuum whole-line 1D multiplicative SHE with continuous sub-exponential initial datum $z_0$. -/
noncomputable def skorokhodWholeLineSheLaw {α T : ℝ} (hα : 0 < α)
    (lam : ℝ) (hT : 0 < T) {z₀ : C(ℝ, ℝ)} (hz₀ : HasSubexpGrowth z₀) :
    ProbabilityMeasure (LineSkorokhodSpace 0 T) :=
  ⟨(wholeLineSheLaw hα lam hT hz₀ : Measure _).map (LineSkorokhodSpace.ofContinuous 0 T),
    (Measure.isProbabilityMeasure_map_iff
      (LineSkorokhodSpace.measurable_ofContinuous 0 T).aemeasurable).mpr inferInstance⟩

/-- Definitional formula for `skorokhodWholeLineSheLaw`. -/
@[simp] lemma skorokhodWholeLineSheLaw_def {α T : ℝ} (hα : 0 < α) (lam : ℝ)
    (hT : 0 < T) {z₀ : C(ℝ, ℝ)} (hz₀ : HasSubexpGrowth z₀) :
    skorokhodWholeLineSheLaw hα lam hT hz₀ =
      ⟨(wholeLineSheLaw hα lam hT hz₀ : Measure _).map (LineSkorokhodSpace.ofContinuous 0 T),
        (Measure.isProbabilityMeasure_map_iff
          (LineSkorokhodSpace.measurable_ofContinuous 0 T).aemeasurable).mpr inferInstance⟩ := rfl

/-- Every solution of the whole-line Bertini–Giacomin SHE martingale problem on $[0, T]$ pushes
forward onto $\mathscr{D}([0, T], C(\mathbb{R}))$ with law `skorokhodWholeLineSheLaw`. -/
theorem skorokhodWholeLineSheLaw_eq_map {α T : ℝ} (hα : 0 < α) (lam : ℝ)
    (hT : 0 < T) {z₀ : C(ℝ, ℝ)} (hz₀ : HasSubexpGrowth z₀)
    {Ω : Type} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} {ℱ : Filtration ℝ mΩ}
    {Z : Ω → C(Icc (0 : ℝ) T, C(ℝ, ℝ))}
    (hZ : IsWholeLineSheMartingaleSolution μ ℱ T α lam z₀ Z) :
    (skorokhodWholeLineSheLaw hα lam hT hz₀ : Measure (LineSkorokhodSpace 0 T)) =
      μ.map (LineSkorokhodSpace.ofContinuous 0 T ∘ Z) := by
  change (wholeLineSheLaw hα lam hT hz₀ : Measure _).map (LineSkorokhodSpace.ofContinuous 0 T) = _
  rw [wholeLineSheLaw_eq_map hα lam hT hz₀ hZ,
    Measure.map_map (LineSkorokhodSpace.measurable_ofContinuous 0 T) hZ.measurable]

/-- Canonical pushforward Borel probability law on $\mathscr{D}((0, T], C(\mathbb{R}))$ of the
continuum narrow-wedge ($\delta_0$) 1D multiplicative SHE. -/
noncomputable def skorokhodNarrowWedgeSheLaw {α T : ℝ} (hα : 0 < α)
    (lam : ℝ) (hT : 0 < T) : ProbabilityMeasure (LinePosSkorokhodSpace T) :=
  ⟨(narrowWedgeSheLaw hα lam hT : Measure _).map (LinePosSkorokhodSpace.ofContinuous T),
    (Measure.isProbabilityMeasure_map_iff
      (LinePosSkorokhodSpace.measurable_ofContinuous T).aemeasurable).mpr inferInstance⟩

/-- Definitional formula for `skorokhodNarrowWedgeSheLaw`. -/
@[simp] lemma skorokhodNarrowWedgeSheLaw_def {α T : ℝ} (hα : 0 < α) (lam : ℝ)
    (hT : 0 < T) :
    skorokhodNarrowWedgeSheLaw hα lam hT =
      ⟨(narrowWedgeSheLaw hα lam hT : Measure _).map (LinePosSkorokhodSpace.ofContinuous T),
        (Measure.isProbabilityMeasure_map_iff
          (LinePosSkorokhodSpace.measurable_ofContinuous T).aemeasurable).mpr inferInstance⟩ := rfl

/-- Every solution of the narrow-wedge Bertini–Giacomin SHE martingale problem on $(0, T]$ pushes
forward onto $\mathscr{D}((0, T], C(\mathbb{R}))$ with law `skorokhodNarrowWedgeSheLaw`. -/
theorem skorokhodNarrowWedgeSheLaw_eq_map {α T : ℝ} (hα : 0 < α)
    (lam : ℝ) (hT : 0 < T) {Ω : Type} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
    {ℱ : Filtration ℝ mΩ} {Z : Ω → C(Ioc (0 : ℝ) T, C(ℝ, ℝ))}
    (hZ : IsNarrowWedgeSheMartingaleSolution μ ℱ T α lam Z) :
    (skorokhodNarrowWedgeSheLaw hα lam hT : Measure (LinePosSkorokhodSpace T)) =
      μ.map (LinePosSkorokhodSpace.ofContinuous T ∘ Z) := by
  change (narrowWedgeSheLaw hα lam hT : Measure _).map (LinePosSkorokhodSpace.ofContinuous T) = _
  rw [narrowWedgeSheLaw_eq_map hα lam hT hZ,
    Measure.map_map (LinePosSkorokhodSpace.measurable_ofContinuous T) hZ.measurable]

/-- Canonical $[\varepsilon, T]$-marginal Borel probability law on
$\mathscr{D}([\varepsilon, T], C(\mathbb{R}))$ of the continuum narrow-wedge ($\delta_0$) SHE for
$\varepsilon > 0$. -/
noncomputable def skorokhodNarrowWedgeSheLawOn {α T ε : ℝ} (hα : 0 < α)
    (lam : ℝ) (hT : 0 < T) (hε : 0 < ε) : ProbabilityMeasure (LineSkorokhodSpace ε T) :=
  ⟨(narrowWedgeSheLaw hα lam hT : Measure _).map
      (LineSkorokhodSpace.ofContinuous ε T ∘ restrictPosToIcc hε),
    (Measure.isProbabilityMeasure_map_iff
      ((LineSkorokhodSpace.measurable_ofContinuous ε T).comp
        (measurable_restrictPosToIcc hε)).aemeasurable).mpr inferInstance⟩

/-- Definitional formula for `skorokhodNarrowWedgeSheLawOn`. -/
@[simp] lemma skorokhodNarrowWedgeSheLawOn_def {α T ε : ℝ} (hα : 0 < α)
    (lam : ℝ) (hT : 0 < T) (hε : 0 < ε) :
    skorokhodNarrowWedgeSheLawOn hα lam hT hε =
      ⟨(narrowWedgeSheLaw hα lam hT : Measure _).map
          (LineSkorokhodSpace.ofContinuous ε T ∘ restrictPosToIcc hε),
        (Measure.isProbabilityMeasure_map_iff
          ((LineSkorokhodSpace.measurable_ofContinuous ε T).comp
            (measurable_restrictPosToIcc hε)).aemeasurable).mpr inferInstance⟩ := rfl

/-- Every solution of the narrow-wedge Bertini–Giacomin SHE martingale problem on $(0, T]$ has
$[\varepsilon, T]$-marginal Skorokhod law equal to `skorokhodNarrowWedgeSheLawOn`. -/
theorem skorokhodNarrowWedgeSheLawOn_eq_map {α T ε : ℝ} (hα : 0 < α)
    (lam : ℝ) (hT : 0 < T) (hε : 0 < ε) {Ω : Type} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
    {ℱ : Filtration ℝ mΩ} {Z : Ω → C(Ioc (0 : ℝ) T, C(ℝ, ℝ))}
    (hZ : IsNarrowWedgeSheMartingaleSolution μ ℱ T α lam Z) :
    (skorokhodNarrowWedgeSheLawOn hα lam hT hε : Measure (LineSkorokhodSpace ε T)) =
      μ.map ((LineSkorokhodSpace.ofContinuous ε T ∘ restrictPosToIcc hε) ∘ Z) := by
  change (narrowWedgeSheLaw hα lam hT : Measure _).map
      (LineSkorokhodSpace.ofContinuous ε T ∘ restrictPosToIcc hε) = _
  rw [narrowWedgeSheLaw_eq_map hα lam hT hZ,
    Measure.map_map ((LineSkorokhodSpace.measurable_ofContinuous ε T).comp
      (measurable_restrictPosToIcc hε)) hZ.measurable]

end SkorokhodContinuumSheLaws

/-! ### Canonical Proved Megatheorem: Dembo–Tsai Microscopic SHE Convergence -/

section Megatheorem

/-- **Dembo–Tsai Microscopic-to-Continuum SHE Scaling-Limit Theorem** (Dembo–Tsai 2016,
*Comm. Math. Phys.* 341(1); Bertini–Giacomin 1997, *Comm. Math. Phys.* 183, 571–607): for
diffusivity $\alpha > 0$, coupling $\lambda \in \mathbb{R}$, and horizon $T > 0$, any sequence of
microscopic lattice SHE semimartingales with finite-range vanishing drift and predictable
covariation errors and uniform $L^{2p}$ moment bounds satisfies:
(a) under continuous sub-exponential near-stationary initial data $z_0$, the diffusively rescaled
càdlàg trajectories are Skorokhod-tight on $[0, T]$ and converge in law in
$\mathscr{D}([0, T], C(\mathbb{R}))$ to a continuum Bertini–Giacomin SHE martingale-problem law
with initial datum $z_0$;
(b) under narrow-wedge ($\delta_0$) initial data and narrow-wedge parabolic $L^{2p}$ space-time
moment bounds on $[0, T]$, the rescaled trajectories are Skorokhod-tight on every $[\varepsilon, T]$
($0 < \varepsilon < T$) and converge in law in $\mathscr{D}((0, T], C(\mathbb{R}))$ and every
$\mathscr{D}([\varepsilon, T], C(\mathbb{R}))$ to a continuum narrow-wedge Bertini–Giacomin SHE
martingale-problem law. -/
theorem demboTsai_microscopic_she_convergence.{u} (α lam T : ℝ) (hα : 0 < α) (hT : 0 < T) :
    (∀ {Ω : ℕ → Type u} [mΩ : ∀ N, MeasurableSpace (Ω N)]
      (P : ∀ N : ℕ, Measure (Ω N)) [∀ N, IsProbabilityMeasure (P N)]
      (ℱ : ∀ N : ℕ, Filtration ℝ (mΩ N))
      (Z D : ∀ N : ℕ, ℝ → ℤ → Ω N → ℝ) (E : ∀ N : ℕ, ℝ → ℤ → ℤ → Ω N → ℝ)
      (z₀ : C(ℝ, ℝ)) (YPath : ∀ N : ℕ, Ω N → LineSkorokhodSpace 0 T),
      HasSubexpGrowth z₀ → HasMicroscopicHeatSemimartingale α lam T P ℱ Z D E →
      HasMicroscopicErrorVanishingOn 0 T P D E → HasMicroscopicMomentBoundsOn 0 T P Z →
      HasMicroscopicNearStationaryInit P Z z₀ → HasMicroscopicPathRealizationOn 0 T P Z YPath →
      IsLineSkorokhodTightSeqOn 0 T P YPath ∧
        ∃ (Ω' : Type) (mΩ' : MeasurableSpace Ω') (μ' : Measure Ω') (ℱ' : Filtration ℝ mΩ')
          (Zcont : Ω' → C(Icc (0 : ℝ) T, C(ℝ, ℝ)))
          (ν : ProbabilityMeasure (LineSkorokhodSpace 0 T)),
          IsWholeLineSheMartingaleSolution μ' ℱ' T α lam z₀ Zcont ∧
            (ν : Measure (LineSkorokhodSpace 0 T)) =
              μ'.map (LineSkorokhodSpace.ofContinuous 0 T ∘ Zcont) ∧
            TendstoInLawSeq P YPath ν) ∧
    (∀ {Ω : ℕ → Type u} [mΩ : ∀ N, MeasurableSpace (Ω N)]
      (P : ∀ N : ℕ, Measure (Ω N)) [∀ N, IsProbabilityMeasure (P N)]
      (ℱ : ∀ N : ℕ, Filtration ℝ (mΩ N))
      (Z D : ∀ N : ℕ, ℝ → ℤ → Ω N → ℝ) (E : ∀ N : ℕ, ℝ → ℤ → ℤ → Ω N → ℝ)
      (YPath : ∀ N : ℕ, Ω N → LinePosSkorokhodSpace T),
      HasMicroscopicHeatSemimartingale α lam T P ℱ Z D E →
      (∀ ε ∈ Ioo (0 : ℝ) T, HasMicroscopicErrorVanishingOn ε T P D E) →
      HasMicroscopicNarrowWedgeMomentBounds T P Z →
      HasMicroscopicNarrowWedgeInit P Z → HasMicroscopicPosPathRealization T P Z YPath →
      (∀ (ε : ℝ) (hε : 0 < ε), ε < T →
        IsLineSkorokhodTightSeqOn ε T P (fun N om ↦ (YPath N om).restrictIcc hε)) ∧
        ∃ (Ω' : Type) (mΩ' : MeasurableSpace Ω') (μ' : Measure Ω') (ℱ' : Filtration ℝ mΩ')
          (Zcont : Ω' → C(Ioc (0 : ℝ) T, C(ℝ, ℝ)))
          (ν : ProbabilityMeasure (LinePosSkorokhodSpace T))
          (νSub : ∀ ε : ℝ, 0 < ε → ε < T → ProbabilityMeasure (LineSkorokhodSpace ε T)),
          IsNarrowWedgeSheMartingaleSolution μ' ℱ' T α lam Zcont ∧
            (ν : Measure (LinePosSkorokhodSpace T)) =
              μ'.map (LinePosSkorokhodSpace.ofContinuous T ∘ Zcont) ∧
            TendstoInLawSeq P YPath ν ∧
            ∀ (ε : ℝ) (hε : 0 < ε) (hεT : ε < T),
              (νSub ε hε hεT : Measure (LineSkorokhodSpace ε T)) =
                μ'.map ((LineSkorokhodSpace.ofContinuous ε T ∘ restrictPosToIcc hε) ∘ Zcont) ∧
              TendstoInLawSeq P (fun N om ↦ (YPath N om).restrictIcc hε) (νSub ε hε hεT)) :=
  MicroscopicLimit.demboTsai_microscopic_she_convergence_proof.{u} α lam T hα hT

end Megatheorem

/-! ### `@[megatheorem_corollary]` Scaling-Limit and Perturbation-Transfer Corollaries -/

section MegatheoremCorollaries

/-- Near-stationary Dembo–Tsai scaling limit identifying the unique limit law as
`ProbabilityTheory.skorokhodWholeLineSheLaw`. -/
theorem demboTsai_nearStationary_convergence.{u}
    {α lam T : ℝ} (hα : 0 < α) (hT : 0 < T)
    {Ω : ℕ → Type u} [mΩ : ∀ N, MeasurableSpace (Ω N)]
    {P : ∀ N : ℕ, Measure (Ω N)} [∀ N, IsProbabilityMeasure (P N)]
    {ℱ : ∀ N : ℕ, Filtration ℝ (mΩ N)}
    {Z D : ∀ N : ℕ, ℝ → ℤ → Ω N → ℝ} {E : ∀ N : ℕ, ℝ → ℤ → ℤ → Ω N → ℝ}
    {z₀ : C(ℝ, ℝ)} (hz₀ : HasSubexpGrowth z₀)
    {YPath : ∀ N : ℕ, Ω N → LineSkorokhodSpace 0 T}
    (hSemi : HasMicroscopicHeatSemimartingale α lam T P ℱ Z D E)
    (hErr : HasMicroscopicErrorVanishingOn 0 T P D E)
    (hMom : HasMicroscopicMomentBoundsOn 0 T P Z)
    (hInit : HasMicroscopicNearStationaryInit P Z z₀)
    (hPath : HasMicroscopicPathRealizationOn 0 T P Z YPath) :
    IsLineSkorokhodTightSeqOn 0 T P YPath ∧
      TendstoInLawSeq P YPath (skorokhodWholeLineSheLaw hα lam hT hz₀) := by
  obtain ⟨htight, Ω', mΩ', μ', ℱ', Zcont, ν, hsol, hν_eq, hlim⟩ :=
    (demboTsai_microscopic_she_convergence.{u} α lam T hα hT).1 P ℱ Z D E z₀ YPath
      hz₀ hSemi hErr hMom hInit hPath
  have hν_target : ν = skorokhodWholeLineSheLaw hα lam hT hz₀ :=
    ProbabilityMeasure.toMeasure_injective
      (hν_eq.trans (@skorokhodWholeLineSheLaw_eq_map α T hα lam hT z₀ hz₀
        Ω' mΩ' μ' ℱ' Zcont hsol).symm)
  rw [← hν_target]; exact ⟨htight, hlim⟩

/-- Narrow-wedge ($\delta_0$) Dembo–Tsai scaling limit identifying the unique limit laws on
$\mathscr{D}((0, T], C(\mathbb{R}))$ and every $\mathscr{D}([\varepsilon, T], C(\mathbb{R}))$. -/
theorem demboTsai_narrowWedge_convergence.{u}
    {α lam T : ℝ} (hα : 0 < α) (hT : 0 < T)
    {Ω : ℕ → Type u} [mΩ : ∀ N, MeasurableSpace (Ω N)]
    {P : ∀ N : ℕ, Measure (Ω N)} [∀ N, IsProbabilityMeasure (P N)]
    {ℱ : ∀ N : ℕ, Filtration ℝ (mΩ N)}
    {Z D : ∀ N : ℕ, ℝ → ℤ → Ω N → ℝ} {E : ∀ N : ℕ, ℝ → ℤ → ℤ → Ω N → ℝ}
    {YPath : ∀ N : ℕ, Ω N → LinePosSkorokhodSpace T}
    (hSemi : HasMicroscopicHeatSemimartingale α lam T P ℱ Z D E)
    (hErr : ∀ ε ∈ Ioo (0 : ℝ) T, HasMicroscopicErrorVanishingOn ε T P D E)
    (hMom : HasMicroscopicNarrowWedgeMomentBounds T P Z)
    (hInit : HasMicroscopicNarrowWedgeInit P Z)
    (hPath : HasMicroscopicPosPathRealization T P Z YPath) :
    (∀ (ε : ℝ) (hε : 0 < ε), ε < T →
      IsLineSkorokhodTightSeqOn ε T P (fun N om ↦ (YPath N om).restrictIcc hε) ∧
        TendstoInLawSeq P (fun N om ↦ (YPath N om).restrictIcc hε)
          (skorokhodNarrowWedgeSheLawOn hα lam hT hε)) ∧
      TendstoInLawSeq P YPath (skorokhodNarrowWedgeSheLaw hα lam hT) := by
  obtain ⟨htight, Ω', mΩ', μ', ℱ', Zcont, ν, νSub, hsol, hν_eq, hlim, hsub⟩ :=
    (demboTsai_microscopic_she_convergence.{u} α lam T hα hT).2 P ℱ Z D E YPath
      hSemi hErr hMom hInit hPath
  have hν_target : ν = skorokhodNarrowWedgeSheLaw hα lam hT :=
    ProbabilityMeasure.toMeasure_injective
      (hν_eq.trans (@skorokhodNarrowWedgeSheLaw_eq_map α T hα lam hT
        Ω' mΩ' μ' ℱ' Zcont hsol).symm)
  refine ⟨fun ε hε hεT ↦ ?_, by rw [← hν_target]; exact hlim⟩
  have hνSub_target : νSub ε hε hεT = skorokhodNarrowWedgeSheLawOn hα lam hT hε :=
    ProbabilityMeasure.toMeasure_injective
      ((hsub ε hε hεT).1.trans (@skorokhodNarrowWedgeSheLawOn_eq_map α T ε hα lam hT hε
        Ω' mΩ' μ' ℱ' Zcont hsol).symm)
  rw [← hνSub_target]; exact ⟨htight ε hε hεT, (hsub ε hε hεT).2⟩

/-- **Combined Dembo–Tsai Near-Stationary Perturbation Transfer**: transfers Skorokhod tightness on
$[0, T]$ and convergence in law to `ProbabilityTheory.skorokhodWholeLineSheLaw` from a microscopic
lattice SHE sequence $Z^N$ to any perturbed sequence $\tilde{Z}^N$ agreeing with $Z^N$ uniformly in
probability on compact macroscopic space-time boxes $[0, T] \times [-K, K]$. -/
theorem demboTsai_nearStationary_perturbation_transfer.{u}
    {α lam T : ℝ} (hα : 0 < α) (hT : 0 < T)
    {Ω : ℕ → Type u} [mΩ : ∀ N, MeasurableSpace (Ω N)]
    {P : ∀ N : ℕ, Measure (Ω N)} [∀ N, IsProbabilityMeasure (P N)]
    {ℱ : ∀ N : ℕ, Filtration ℝ (mΩ N)}
    {Z Ztilde D : ∀ N : ℕ, ℝ → ℤ → Ω N → ℝ} {E : ∀ N : ℕ, ℝ → ℤ → ℤ → Ω N → ℝ}
    {z₀ : C(ℝ, ℝ)} (hz₀ : HasSubexpGrowth z₀)
    {YPath ZPath : ∀ N : ℕ, Ω N → LineSkorokhodSpace 0 T}
    (hSemi : HasMicroscopicHeatSemimartingale α lam T P ℱ Z D E)
    (hErr : HasMicroscopicErrorVanishingOn 0 T P D E)
    (hMom : HasMicroscopicMomentBoundsOn 0 T P Z)
    (hInit : HasMicroscopicNearStationaryInit P Z z₀)
    (hYPath : HasMicroscopicPathRealizationOn 0 T P Z YPath)
    (hZPath : HasMicroscopicPathRealizationOn 0 T P Ztilde ZPath)
    (hpert : ∀ (K δ : ℝ), 0 < K → 0 < δ →
      Tendsto (fun N : ℕ ↦ (P N).real {om | ∃ t ∈ Icc (0 : ℝ) T, ∃ y : ℤ,
        |y| ≤ (Nat.ceil (K * (N : ℝ)) : ℤ) + 1 ∧
          δ < |Ztilde N ((N : ℝ) ^ 2 * t) y om - Z N ((N : ℝ) ^ 2 * t) y om|})
        atTop (𝓝 0)) :
    IsLineSkorokhodTightSeqOn 0 T P ZPath ∧
      TendstoInLawSeq P ZPath (skorokhodWholeLineSheLaw hα lam hT hz₀) := by
  obtain ⟨hY_tight, hY_lim⟩ :=
    demboTsai_nearStationary_convergence hα hT hz₀ hSemi hErr hMom hInit hYPath
  exact skorokhod_interval_tight_and_tendsto_of_compact_perturbation P
    (Y := fun N t y om ↦ Z N ((N : ℝ) ^ 2 * t) y om)
    (Z := fun N t y om ↦ Ztilde N ((N : ℝ) ^ 2 * t) y om)
    hYPath.eq_interp hZPath.eq_interp hZPath.aemeasurable hY_tight hY_lim hpert

/-- **Combined Dembo–Tsai Narrow-Wedge Perturbation Transfer**: transfers Skorokhod tightness on
every $[\varepsilon, T]$ and convergence in law on $\mathscr{D}((0, T], C(\mathbb{R}))$ (to
`ProbabilityTheory.skorokhodNarrowWedgeSheLaw`) and every
$\mathscr{D}([\varepsilon, T], C(\mathbb{R}))$ (to
`ProbabilityTheory.skorokhodNarrowWedgeSheLawOn`) from a narrow-wedge microscopic SHE sequence
$Z^N$ to any perturbed sequence $\tilde{Z}^N$ agreeing with $Z^N$ uniformly in probability on
compact space-time boxes $[\varepsilon, T] \times [-K, K]$. -/
theorem demboTsai_narrowWedge_perturbation_transfer.{u}
    {α lam T : ℝ} (hα : 0 < α) (hT : 0 < T)
    {Ω : ℕ → Type u} [mΩ : ∀ N, MeasurableSpace (Ω N)]
    {P : ∀ N : ℕ, Measure (Ω N)} [∀ N, IsProbabilityMeasure (P N)]
    {ℱ : ∀ N : ℕ, Filtration ℝ (mΩ N)}
    {Z Ztilde D : ∀ N : ℕ, ℝ → ℤ → Ω N → ℝ} {E : ∀ N : ℕ, ℝ → ℤ → ℤ → Ω N → ℝ}
    {YPath ZPath : ∀ N : ℕ, Ω N → LinePosSkorokhodSpace T}
    (hSemi : HasMicroscopicHeatSemimartingale α lam T P ℱ Z D E)
    (hErr : ∀ ε ∈ Ioo (0 : ℝ) T, HasMicroscopicErrorVanishingOn ε T P D E)
    (hMom : HasMicroscopicNarrowWedgeMomentBounds T P Z)
    (hInit : HasMicroscopicNarrowWedgeInit P Z)
    (hYPath : HasMicroscopicPosPathRealization T P Z YPath)
    (hZPath : HasMicroscopicPosPathRealization T P Ztilde ZPath)
    (hpert : ∀ (ε : ℝ), 0 < ε → ε < T → ∀ (K δ : ℝ), 0 < K → 0 < δ →
      Tendsto (fun N : ℕ ↦ (P N).real {om | ∃ t ∈ Icc ε T, ∃ y : ℤ,
        |y| ≤ (Nat.ceil (K * (N : ℝ)) : ℤ) + 1 ∧
          δ < |Ztilde N ((N : ℝ) ^ 2 * t) y om - Z N ((N : ℝ) ^ 2 * t) y om|})
        atTop (𝓝 0)) :
    (∀ (ε : ℝ) (hε : 0 < ε), ε < T →
      IsLineSkorokhodTightSeqOn ε T P (fun N om ↦ (ZPath N om).restrictIcc hε) ∧
        TendstoInLawSeq P (fun N om ↦ (ZPath N om).restrictIcc hε)
          (skorokhodNarrowWedgeSheLawOn hα lam hT hε)) ∧
      TendstoInLawSeq P ZPath (skorokhodNarrowWedgeSheLaw hα lam hT) := by
  obtain ⟨hY_sub, hY_lim⟩ :=
    demboTsai_narrowWedge_convergence hα hT hSemi hErr hMom hInit hYPath
  exact pos_skorokhod_tight_and_tendsto_of_compact_perturbation P hT
    (Y := fun N t y om ↦ Z N ((N : ℝ) ^ 2 * t) y om)
    (Z := fun N t y om ↦ Ztilde N ((N : ℝ) ^ 2 * t) y om)
    hYPath.eq_interp hZPath.eq_interp hZPath.aemeasurable hZPath.aemeasurable_restrict
    (fun ε hε hεT ↦ (hY_sub ε hε hεT).1) hY_lim
    (fun ε hε hεT ↦ (hY_sub ε hε hεT).2) hpert

end MegatheoremCorollaries

end ProbabilityTheory
