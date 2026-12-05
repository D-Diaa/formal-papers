module

public import PaperLib.Analysis.RotationalWaterWaves.DispersionSpectrum
public import PaperLib.Analysis.RotationalWaterWaves.HeightProblem

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Solitary-Wave Strip Profiles, Asymptotic 1-Jet Calculus, and Megatheorem Sharpness

Defines the unit-strip solitary-wave predicates (`IsSolitaryAsymptoticExpansion`,
`TendstoLaminarInStripAtInfty`, `IsSymmetricMonotoneSolitaryOnStrip`) with witnesses, proves the
(under standard Lean axioms) asymptotic $1$-jet, hodograph flow-force, Lokharu flux lower bound, and
crest-rigidity
calculus, and establishes (under standard Lean axioms) base-case witnesses and hypothesis-sharpness
obstructions.

## Main declarations

- `WaterWave.IsSolitaryAsymptoticExpansion`, `WaterWave.TendstoLaminarInStripAtInfty`,
  `WaterWave.IsSymmetricMonotoneSolitaryOnStrip`: predicates, `_iff` APIs, accessors, witnesses.
- `WaterWave.IsSolitaryAsymptoticExpansion.rem_zero`, `stripDerivQ_eq`, `stripDerivP_eq`,
  `exists_c1_exp_bound`, `tendsto_laminar_atTop`, `amp_nonneg_of_surface_ge`,
  `amp_pos_of_surface_ge`, `WaterWave.waveFlowForce_eq_laminarAuxSigma_of_c1_tendsto_atTop`:
  asymptotic $1$-jet, amplitude sign, and flow-force evaluation.
- `WaterWave.abs_div_sq_sub_le`,
  `WaterWave.IsSolitaryAsymptoticExpansion.exists_flowForceFluxIntegrand_lower_bound`,
  `exists_flowForceFlux_lower_bound`: linear-exponential lower bound on `WaterWave.flowForceFlux`.
- `WaterWave.IsSymmetricMonotoneSolitaryOnStrip.stripDerivQ_crest`, `stripDerivQ_pos_of_lt`,
  `strictAntiOn_right`, `strictMonoOn_left`, `lt_crest`, `crest_unique`, `surface_sSup_eq`,
  `surface_sInf_eq`: crest uniqueness and sharp surface extrema.
- `WaterWave.hur_solitary_strip_asymptotics_irrotational_laminar`,
  `WaterWave.irrotational_conjugate_laminar_flowForce_gap`,
  `WaterWave.not_exists_solitaryAsymptoticExpansion_of_one_le_dispersion`,
  `WaterWave.irrotational_critical_no_solitaryAsymptoticExpansion`,
  `WaterWave.not_exists_symmetricMonotone_laminar_supercritical`,
  `WaterWave.exists_nonlaminar_supercritical_solution_not_symmetricMonotone`,
  `WaterWave.not_exists_dubreilJacotinHeightSolution_of_not_mem_Ioo`,
  `WaterWave.exists_smallAmplitude_nonlaminar_not_tendstoLaminar_without_flowForce`: base cases &
  sharpness obstructions.
-/

@[expose] public section

namespace WaterWave

open Filter MeasureTheory Set intervalIntegral
open scoped Topology

/-! ### Solitary-wave asymptotic, decay, and symmetry predicates and witnesses -/

section SolitaryPredicatesAndWitnesses

/-- Validity predicate for a solitary-wave asymptotic expansion
$h(q, p) = H(p; s) + a \varphi_1(p) e^{-\lambda_1 q} + f(q, p)$ along $q \to +\infty$ on
$\overline{S}$, with normalized principal eigenpair $(\lambda_1, \varphi_1)$,
$\lambda_1 < \lambda_1'$, and $(f, f_q, f_p) = O(e^{-\lambda_1' q})$ uniformly on $[0, 1]$. -/
def IsSolitaryAsymptoticExpansion (Ω : ℝ → ℝ) (s : ℝ) (h : ℝ → ℝ → ℝ)
    (lam : ℝ) (φ : ℝ → ℝ) (a lam' : ℝ) (rem : ℝ → ℝ → ℝ) : Prop :=
  IsPrincipalDispersionEigenpair Ω s lam φ ∧ φ 1 = 1 ∧ lam < lam' ∧
    (∀ q : ℝ, ∀ p ∈ Set.Icc (0 : ℝ) 1,
      h q p = laminarHeightProfile Ω s p + a * φ p * Real.exp (-lam * q) + rem q p) ∧
    ∃ C_rem q_rem : ℝ, 0 ≤ C_rem ∧ ∀ q ≥ q_rem, ∀ p ∈ Set.Icc (0 : ℝ) 1,
      |rem q p| ≤ C_rem * Real.exp (-lam' * q) ∧
      |stripDerivQ rem q p| ≤ C_rem * Real.exp (-lam' * q) ∧
      |stripDerivP rem q p| ≤ C_rem * Real.exp (-lam' * q)

/-- Definitional unfolding of `IsSolitaryAsymptoticExpansion`. -/
@[simp, grind =] lemma isSolitaryAsymptoticExpansion_iff (Ω : ℝ → ℝ) (s : ℝ) (h : ℝ → ℝ → ℝ)
    (lam : ℝ) (φ : ℝ → ℝ) (a lam' : ℝ) (rem : ℝ → ℝ → ℝ) :
    IsSolitaryAsymptoticExpansion Ω s h lam φ a lam' rem ↔
      IsPrincipalDispersionEigenpair Ω s lam φ ∧ φ 1 = 1 ∧ lam < lam' ∧
        (∀ q : ℝ, ∀ p ∈ Set.Icc (0 : ℝ) 1,
          h q p = laminarHeightProfile Ω s p + a * φ p * Real.exp (-lam * q) + rem q p) ∧
        ∃ C_rem q_rem : ℝ, 0 ≤ C_rem ∧ ∀ q ≥ q_rem, ∀ p ∈ Set.Icc (0 : ℝ) 1,
          |rem q p| ≤ C_rem * Real.exp (-lam' * q) ∧
          |stripDerivQ rem q p| ≤ C_rem * Real.exp (-lam' * q) ∧
          |stripDerivP rem q p| ≤ C_rem * Real.exp (-lam' * q) := Iff.rfl

section ExpansionAccessors
variable {Ω : ℝ → ℝ} {s : ℝ} {h : ℝ → ℝ → ℝ} {lam : ℝ} {φ : ℝ → ℝ} {a lam' : ℝ}
  {rem : ℝ → ℝ → ℝ}
/-- Principal dispersion eigenpair extracted from `IsSolitaryAsymptoticExpansion`. -/
lemma IsSolitaryAsymptoticExpansion.principal
    (hexp : IsSolitaryAsymptoticExpansion Ω s h lam φ a lam' rem) :
    IsPrincipalDispersionEigenpair Ω s lam φ := hexp.1

/-- Surface normalization $\varphi_1(1) = 1$ extracted from `IsSolitaryAsymptoticExpansion`. -/
lemma IsSolitaryAsymptoticExpansion.phi_one
    (hexp : IsSolitaryAsymptoticExpansion Ω s h lam φ a lam' rem) : φ 1 = 1 := hexp.2.1

/-- Strict exponent gap $\lambda_1 < \lambda_1'$ extracted from `IsSolitaryAsymptoticExpansion`. -/
lemma IsSolitaryAsymptoticExpansion.lam_lt_remRate
    (hexp : IsSolitaryAsymptoticExpansion Ω s h lam φ a lam' rem) : lam < lam' := hexp.2.2.1

/-- Strip decomposition formula extracted from `IsSolitaryAsymptoticExpansion`. -/
lemma IsSolitaryAsymptoticExpansion.expansion
    (hexp : IsSolitaryAsymptoticExpansion Ω s h lam φ a lam' rem) (q : ℝ) {p : ℝ}
    (hp : p ∈ Icc (0 : ℝ) 1) :
    h q p = laminarHeightProfile Ω s p + a * φ p * Real.exp (-lam * q) + rem q p :=
  hexp.2.2.2.1 q p hp

/-- Uniform $O(e^{-\lambda_1' q})$ remainder $1$-jet bound extracted from
`IsSolitaryAsymptoticExpansion`. -/
lemma IsSolitaryAsymptoticExpansion.exists_rem_bound
    (hexp : IsSolitaryAsymptoticExpansion Ω s h lam φ a lam' rem) :
    ∃ C_rem q_rem : ℝ, 0 ≤ C_rem ∧ ∀ q ≥ q_rem, ∀ p ∈ Icc (0 : ℝ) 1,
      |rem q p| ≤ C_rem * Real.exp (-lam' * q) ∧
      |stripDerivQ rem q p| ≤ C_rem * Real.exp (-lam' * q) ∧
      |stripDerivP rem q p| ≤ C_rem * Real.exp (-lam' * q) := hexp.2.2.2.2
end ExpansionAccessors

/-- Positive witness for `IsSolitaryAsymptoticExpansion` on the supercritical irrotational
laminar flow ($\Omega = 0$, $s > 1$, $a = 0$, $\lambda_1' = 2 \lambda_1$, $f = 0$). -/
theorem isSolitaryAsymptoticExpansion_irrotational_laminar {s : ℝ} (hs : 1 < s) :
    IsSolitaryAsymptoticExpansion (fun _ ↦ 0) s (laminarStripHeight (fun _ ↦ 0) s)
      (irrotationalDispersionRate s hs) (irrotationalDispersionEigenfunction s hs) 0
      (2 * irrotationalDispersionRate s hs) (fun _ _ ↦ 0) :=
  let hprinc := isPrincipalDispersionEigenpair_irrotational hs
  ⟨hprinc, irrotationalDispersionEigenfunction_one hs, by linarith [hprinc.lam_pos],
    fun _ _ _ ↦ by simp, 0, 0, le_rfl, fun _ _ _ _ ↦ by simp [stripDerivQ_apply, stripDerivP_apply]⟩

/-- Existential non-vacuity witness for `IsSolitaryAsymptoticExpansion`. -/
theorem exists_isSolitaryAsymptoticExpansion :
    ∃ (Ω : ℝ → ℝ) (s : ℝ) (h : ℝ → ℝ → ℝ) (lam : ℝ) (φ : ℝ → ℝ) (a lam' : ℝ) (rem : ℝ → ℝ → ℝ),
      IsSolitaryAsymptoticExpansion Ω s h lam φ a lam' rem :=
  ⟨fun _ ↦ 0, 2, laminarStripHeight (fun _ ↦ 0) 2, _, _, _, _, _,
    isSolitaryAsymptoticExpansion_irrotational_laminar one_lt_two⟩

/-- No quintuple with $\lambda_1 \le 0$ satisfies `IsSolitaryAsymptoticExpansion`. -/
theorem not_isSolitaryAsymptoticExpansion_of_lam_le_zero (Ω : ℝ → ℝ) (s : ℝ) (h : ℝ → ℝ → ℝ)
    {lam : ℝ} (hlam : lam ≤ 0) (φ : ℝ → ℝ) (a lam' : ℝ) (rem : ℝ → ℝ → ℝ) :
    ¬ IsSolitaryAsymptoticExpansion Ω s h lam φ a lam' rem :=
  fun hexp ↦ not_isPrincipalDispersionEigenpair_of_lam_le_zero Ω s hlam φ hexp.principal

/-- Existential negative witness for `IsSolitaryAsymptoticExpansion`. -/
theorem exists_not_isSolitaryAsymptoticExpansion :
    ∃ (Ω : ℝ → ℝ) (s : ℝ) (h : ℝ → ℝ → ℝ) (lam : ℝ) (φ : ℝ → ℝ) (a lam' : ℝ) (rem : ℝ → ℝ → ℝ),
      ¬ IsSolitaryAsymptoticExpansion Ω s h lam φ a lam' rem :=
  ⟨fun _ ↦ 0, 2, fun _ _ ↦ 0, 0, fun _ ↦ 0, 0, 0, fun _ _ ↦ 0,
    not_isSolitaryAsymptoticExpansion_of_lam_le_zero _ _ _ le_rfl _ _ _ _⟩

/-- Uniform $C^1(\overline{S})$ convergence of $h$ to `laminarStripHeight` as $|q| \to \infty$. -/
def TendstoLaminarInStripAtInfty (Ω : ℝ → ℝ) (s : ℝ) (h : ℝ → ℝ → ℝ) : Prop :=
  ∀ ε > 0, ∃ Q : ℝ, ∀ q : ℝ, Q ≤ |q| → ∀ p ∈ Icc (0 : ℝ) 1,
    |h q p - laminarHeightProfile Ω s p| < ε ∧ |stripDerivQ h q p| < ε ∧
      |stripDerivP h q p - laminarDerivProfile Ω s p| < ε

/-- Definitional unfolding of `TendstoLaminarInStripAtInfty`. -/
@[simp, grind =] lemma tendstoLaminarInStripAtInfty_iff (Ω : ℝ → ℝ) (s : ℝ) (h : ℝ → ℝ → ℝ) :
    TendstoLaminarInStripAtInfty Ω s h ↔
      ∀ ε > 0, ∃ Q : ℝ, ∀ q : ℝ, Q ≤ |q| → ∀ p ∈ Icc (0 : ℝ) 1,
        |h q p - laminarHeightProfile Ω s p| < ε ∧ |stripDerivQ h q p| < ε ∧
          |stripDerivP h q p - laminarDerivProfile Ω s p| < ε := Iff.rfl

/-- Positive witness: `laminarStripHeight` trivially satisfies `TendstoLaminarInStripAtInfty`. -/
theorem tendstoLaminarInStripAtInfty_laminarStripHeight {Ω : ℝ → ℝ}
    (hΩ : ContinuousOn Ω (Icc (0 : ℝ) 1)) {s : ℝ} (hs : IsAdmissibleLaminarSpeed Ω s) :
    TendstoLaminarInStripAtInfty Ω s (laminarStripHeight Ω s) := fun ε hε ↦
  ⟨0, fun q _ p hp ↦ by
    rw [laminarStripHeight_apply, stripDerivQ_laminarStripHeight,
      stripDerivP_laminarStripHeight hΩ hs q hp]; simp [hε]⟩

/-- Existential non-vacuity witness for `TendstoLaminarInStripAtInfty`. -/
theorem exists_tendstoLaminarInStripAtInfty :
    ∃ (Ω : ℝ → ℝ) (s : ℝ) (h : ℝ → ℝ → ℝ), TendstoLaminarInStripAtInfty Ω s h :=
  ⟨fun _ ↦ 0, 1, laminarStripHeight (fun _ ↦ 0) 1,
    tendstoLaminarInStripAtInfty_laminarStripHeight continuousOn_const
      ((isAdmissibleLaminarSpeed_zero_iff 1).mpr zero_lt_one)⟩

/-- Negative witness: shifting `laminarStripHeight` upward by $1$ fails
`TendstoLaminarInStripAtInfty`. -/
theorem not_tendstoLaminarInStripAtInfty_add_one (Ω : ℝ → ℝ) (s : ℝ) :
    ¬ TendstoLaminarInStripAtInfty Ω s (fun q p ↦ laminarStripHeight Ω s q p + 1) := by
  intro ht; obtain ⟨Q, hQ⟩ := ht (1 / 2) (by norm_num)
  have hlt := (hQ (|Q| + 1) (by linarith [le_abs_self Q, le_abs_self (|Q| + 1)]) 0
    (left_mem_Icc.mpr zero_le_one)).1
  simp only [laminarStripHeight_apply, add_sub_cancel_left, abs_one] at hlt; norm_num at hlt

/-- Existential negative witness for `TendstoLaminarInStripAtInfty`. -/
theorem exists_not_tendstoLaminarInStripAtInfty :
    ∃ (Ω : ℝ → ℝ) (s : ℝ) (h : ℝ → ℝ → ℝ), ¬ TendstoLaminarInStripAtInfty Ω s h :=
  ⟨fun _ ↦ 0, 1, _, not_tendstoLaminarInStripAtInfty_add_one _ _⟩

/-- Symmetric monotone solitary wave of positive elevation on $\overline{S}$ centered at crest
coordinate $q_0 \in \mathbb{R}$. -/
def IsSymmetricMonotoneSolitaryOnStrip (Ω : ℝ → ℝ) (s : ℝ) (h : ℝ → ℝ → ℝ) (q₀ : ℝ) : Prop :=
  (∀ q : ℝ, ∀ p ∈ Icc (0 : ℝ) 1, h (2 * q₀ - q) p = h q p) ∧
    (∀ q : ℝ, ∀ p ∈ Ioc (0 : ℝ) 1, laminarHeightProfile Ω s p < h q p) ∧
    (∀ q > q₀, ∀ p ∈ Ioc (0 : ℝ) 1, stripDerivQ h q p < 0)

/-- Definitional unfolding of `IsSymmetricMonotoneSolitaryOnStrip`. -/
@[simp, grind =] lemma isSymmetricMonotoneSolitaryOnStrip_iff (Ω : ℝ → ℝ) (s : ℝ)
    (h : ℝ → ℝ → ℝ) (q₀ : ℝ) :
    IsSymmetricMonotoneSolitaryOnStrip Ω s h q₀ ↔
      (∀ q : ℝ, ∀ p ∈ Icc (0 : ℝ) 1, h (2 * q₀ - q) p = h q p) ∧
        (∀ q : ℝ, ∀ p ∈ Ioc (0 : ℝ) 1, laminarHeightProfile Ω s p < h q p) ∧
        (∀ q > q₀, ∀ p ∈ Ioc (0 : ℝ) 1, stripDerivQ h q p < 0) := Iff.rfl

/-- Positive witness for `IsSymmetricMonotoneSolitaryOnStrip`: adding $p e^{-(q - q_0)^2}$ to
`laminarHeightProfile`. -/
theorem isSymmetricMonotoneSolitaryOnStrip_gaussian (Ω : ℝ → ℝ) (s q₀ : ℝ) :
    IsSymmetricMonotoneSolitaryOnStrip Ω s
      (fun q p ↦ laminarHeightProfile Ω s p + p * Real.exp (-(q - q₀) ^ 2)) q₀ := by
  refine ⟨fun q p _ ↦ by simp [show -(2 * q₀ - q - q₀) ^ 2 = -(q - q₀) ^ 2 by ring],
    fun q p hp ↦ by linarith [mul_pos hp.1 (Real.exp_pos (-(q - q₀) ^ 2))], fun q hq p hp ↦ ?_⟩
  have hd_in : HasDerivAt (fun x : ℝ ↦ -((x - q₀) ^ 2)) (-2 * (q - q₀)) q :=
    (((hasDerivAt_id' q).sub_const q₀).pow 2).neg.congr_deriv (by ring)
  have hd_full : HasDerivAt
      (fun x : ℝ ↦ laminarHeightProfile Ω s p + p * Real.exp (-((x - q₀) ^ 2)))
      (-2 * p * (q - q₀) * Real.exp (-((q - q₀) ^ 2))) q := by
    simpa using (((Real.hasDerivAt_exp _).comp q hd_in).const_mul p).const_add
      (laminarHeightProfile Ω s p) |>.congr_deriv (by ring)
  rw [stripDerivQ_apply, hd_full.deriv]
  linarith [mul_pos (mul_pos (mul_pos zero_lt_two hp.1) (sub_pos.mpr hq))
    (Real.exp_pos (-((q - q₀) ^ 2)))]

/-- Existential non-vacuity witness for `IsSymmetricMonotoneSolitaryOnStrip`. -/
theorem exists_isSymmetricMonotoneSolitaryOnStrip :
    ∃ (Ω : ℝ → ℝ) (s : ℝ) (h : ℝ → ℝ → ℝ) (q₀ : ℝ), IsSymmetricMonotoneSolitaryOnStrip Ω s h q₀ :=
  ⟨fun _ ↦ 0, 1, _, 0, isSymmetricMonotoneSolitaryOnStrip_gaussian _ _ _⟩

/-- Negative witness: `laminarStripHeight` never satisfies `IsSymmetricMonotoneSolitaryOnStrip`. -/
theorem not_isSymmetricMonotoneSolitaryOnStrip_laminarStripHeight (Ω : ℝ → ℝ) (s q₀ : ℝ) :
    ¬ IsSymmetricMonotoneSolitaryOnStrip Ω s (laminarStripHeight Ω s) q₀ := by
  rintro ⟨_, _, hneg⟩
  have hlt := hneg (q₀ + 1) (by linarith) 1 ⟨zero_lt_one, le_rfl⟩
  rw [stripDerivQ_laminarStripHeight] at hlt; exact lt_irrefl 0 hlt

/-- Existential negative witness for `IsSymmetricMonotoneSolitaryOnStrip`. -/
theorem exists_not_isSymmetricMonotoneSolitaryOnStrip :
    ∃ (Ω : ℝ → ℝ) (s : ℝ) (h : ℝ → ℝ → ℝ) (q₀ : ℝ),
      ¬ IsSymmetricMonotoneSolitaryOnStrip Ω s h q₀ :=
  ⟨fun _ ↦ 0, 1, _, 0, not_isSymmetricMonotoneSolitaryOnStrip_laminarStripHeight _ _ _⟩

end SolitaryPredicatesAndWitnesses

/-! ### Asymptotic 1-jet formulas, flow-force evaluation, flux lower bound, and crest calculus -/

section AsymptoticJetFluxAndCrestCalculus

private lemma tendsto_const_mul_exp_neg_mul_atTop (C : ℝ) {c : ℝ} (hc : 0 < c) :
    Tendsto (fun q : ℝ ↦ C * Real.exp (-c * q)) atTop (𝓝 0) := by
  simpa [mul_zero] using (Real.tendsto_exp_atBot.comp
    (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hc))).const_mul C

private lemma IsPrincipalDispersionEigenpair.exists_jet_bound {Ω : ℝ → ℝ} {s lam : ℝ} {φ : ℝ → ℝ}
    (hprinc : IsPrincipalDispersionEigenpair Ω s lam φ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ p ∈ Icc (0 : ℝ) 1, |φ p| ≤ M ∧ |derivWithin φ (Icc 0 1) p| ≤ M := by
  obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hprinc.robin.continuousOn_phi
  obtain ⟨M₁, hM₁⟩ :=
    isCompact_Icc.exists_bound_of_continuousOn hprinc.robin.continuousOn_derivWithin
  exact ⟨max (max M₀ M₁) 0, le_max_right _ _, fun p hp ↦
    ⟨(hM₀ p hp).trans (le_trans (le_max_left _ _) (le_max_left _ _)),
     (hM₁ p hp).trans (le_trans (le_max_right _ _) (le_max_left _ _))⟩⟩

private lemma exists_laminarDerivProfile_bounds {Ω : ℝ → ℝ} (hΩ : ContinuousOn Ω (Icc (0 : ℝ) 1))
    {s : ℝ} (hs : IsAdmissibleLaminarSpeed Ω s) :
    ∃ m M : ℝ, 0 < m ∧ 0 < M ∧ ∀ p ∈ Icc (0 : ℝ) 1,
      m ≤ laminarDerivProfile Ω s p ∧ laminarDerivProfile Ω s p ≤ M := by
  obtain ⟨p₀, hp₀, hmin⟩ := isCompact_Icc.exists_isMinOn
    (nonempty_Icc.mpr (zero_le_one : (0 : ℝ) ≤ 1)) (continuousOn_laminarDerivProfile hΩ hs)
  obtain ⟨M₀, hM₀⟩ :=
    isCompact_Icc.exists_bound_of_continuousOn (continuousOn_laminarDerivProfile hΩ hs)
  exact ⟨laminarDerivProfile Ω s p₀, max M₀ 1, laminarDerivProfile_pos (hs.radicand_pos hp₀),
    zero_lt_one.trans_le (le_max_right _ _),
    fun p hp ↦ ⟨hmin hp, (le_abs_self _).trans ((hM₀ p hp).trans (le_max_left _ _))⟩⟩

section ExpansionCalculus
variable {Ω : ℝ → ℝ} {s : ℝ} {h : ℝ → ℝ → ℝ} {lam : ℝ} {φ : ℝ → ℝ} {a lam' : ℝ}
  {rem : ℝ → ℝ → ℝ}

/-- Bottom boundary condition $f(q, 0) = 0$ for the asymptotic remainder when $h(q, 0) = 0$. -/
theorem IsSolitaryAsymptoticExpansion.rem_zero
    (hexp : IsSolitaryAsymptoticExpansion Ω s h lam φ a lam' rem)
    (hh0 : ∀ q : ℝ, h q 0 = 0) (q : ℝ) : rem q 0 = 0 := by
  have heq := hexp.expansion q (left_mem_Icc.mpr zero_le_one)
  rw [hh0 q, laminarHeightProfile_zero, hexp.principal.robin.2.2.1, mul_zero, zero_mul,
    add_zero, zero_add] at heq
  exact heq.symm

/-- Asymptotic formula for the horizontal derivative $h_q(q, p)$ when $h \in C^1(\overline{S})$. -/
theorem IsSolitaryAsymptoticExpansion.stripDerivQ_eq
    (hexp : IsSolitaryAsymptoticExpansion Ω s h lam φ a lam' rem)
    (hh_c1 : ContDiffOn ℝ 1 (Function.uncurry h) closedUnitStrip) (q : ℝ) {p : ℝ}
    (hp : p ∈ Icc (0 : ℝ) 1) :
    stripDerivQ h q p = -lam * a * φ p * Real.exp (-lam * q) + stripDerivQ rem q p := by
  have hdh : HasDerivAt (fun q' ↦ h q' p) (stripDerivQ h q p) q := by
    have hd := hasDerivAt_stripDerivQ_of_contDiffOn_one hh_c1 (q := q) hp
    rwa [← stripDerivQ_eq_fderivWithin_of_contDiffOn_one hh_c1 hp] at hd
  have hd_lead : HasDerivAt
      (fun q' ↦ laminarHeightProfile Ω s p + a * φ p * Real.exp (-lam * q'))
      (-lam * a * φ p * Real.exp (-lam * q)) q := by
    have hd_in : HasDerivAt (fun q' : ℝ ↦ -lam * q') (-lam) q := by
      simpa using (hasDerivAt_id q).const_mul (-lam)
    exact ((((Real.hasDerivAt_exp _).comp q hd_in).const_mul (a * φ p)).const_add
      (laminarHeightProfile Ω s p)).congr_deriv (by ring)
  have hfun : (fun q' ↦ rem q' p) = fun q' ↦ h q' p -
      (laminarHeightProfile Ω s p + a * φ p * Real.exp (-lam * q')) :=
    funext fun q' ↦ by linarith [hexp.expansion q' hp]
  have hd_rem : HasDerivAt (fun q' ↦ rem q' p)
      (stripDerivQ h q p - (-lam * a * φ p * Real.exp (-lam * q))) q := hfun ▸ hdh.sub hd_lead
  have heq := hd_rem.deriv; rw [← stripDerivQ_apply] at heq; linarith

/-- Asymptotic formula for the vertical derivative $h_p(q, p)$ when $h \in C^1(\overline{S})$. -/
theorem IsSolitaryAsymptoticExpansion.stripDerivP_eq (hΩ : ContinuousOn Ω (Icc (0 : ℝ) 1))
    (hs : IsAdmissibleLaminarSpeed Ω s)
    (hexp : IsSolitaryAsymptoticExpansion Ω s h lam φ a lam' rem)
    (hh_c1 : ContDiffOn ℝ 1 (Function.uncurry h) closedUnitStrip) (q : ℝ) {p : ℝ}
    (hp : p ∈ Icc (0 : ℝ) 1) :
    stripDerivP h q p =
      laminarDerivProfile Ω s p + a * derivWithin φ (Icc (0 : ℝ) 1) p * Real.exp (-lam * q) +
        stripDerivP rem q p := by
  have hdh : HasDerivWithinAt (fun p' ↦ h q p') (stripDerivP h q p) (Icc (0 : ℝ) 1) p := by
    have hd := hasDerivWithinAt_stripDerivP_of_contDiffOn_one hh_c1 (q := q) hp
    rwa [← stripDerivP_eq_fderivWithin_of_contDiffOn_one hh_c1 hp] at hd
  have hd_lead : HasDerivWithinAt
      (fun p' ↦ laminarHeightProfile Ω s p' + a * φ p' * Real.exp (-lam * q))
      (laminarDerivProfile Ω s p + a * derivWithin φ (Icc (0 : ℝ) 1) p * Real.exp (-lam * q))
      (Icc (0 : ℝ) 1) p :=
    ((hasDerivWithinAt_laminarHeightProfile hΩ hs hp).add
      (((hexp.principal.robin.hasDerivWithinAt_phi hp).const_mul a).mul_const
        (Real.exp (-lam * q)))).congr_deriv (by ring)
  have heq : EqOn (fun p' ↦ rem q p')
      (fun p' ↦ h q p' - (laminarHeightProfile Ω s p' + a * φ p' * Real.exp (-lam * q)))
      (Icc (0 : ℝ) 1) := fun p' hp' ↦ by dsimp only; linarith [hexp.expansion q hp']
  have hdw := ((hdh.sub hd_lead).congr heq (heq hp)).derivWithin (uniqueDiffOn_Icc zero_lt_one p hp)
  rw [← stripDerivP_apply] at hdw; linarith

/-- Uniform $O(e^{-\lambda_1 q})$ exponential $C^1$ bound on $[Q_1, \infty) \times [0, 1]$ from
`IsSolitaryAsymptoticExpansion`. -/
theorem IsSolitaryAsymptoticExpansion.exists_c1_exp_bound (hΩ : ContinuousOn Ω (Icc (0 : ℝ) 1))
    (hs : IsAdmissibleLaminarSpeed Ω s)
    (hexp : IsSolitaryAsymptoticExpansion Ω s h lam φ a lam' rem)
    (hh_c1 : ContDiffOn ℝ 1 (Function.uncurry h) closedUnitStrip) :
    ∃ C₁ Q₁ : ℝ, 0 ≤ C₁ ∧ ∀ q ≥ Q₁, ∀ p ∈ Icc (0 : ℝ) 1,
      |h q p - laminarHeightProfile Ω s p| ≤ C₁ * Real.exp (-lam * q) ∧
      |stripDerivQ h q p| ≤ C₁ * Real.exp (-lam * q) ∧
      |stripDerivP h q p - laminarDerivProfile Ω s p| ≤ C₁ * Real.exp (-lam * q) := by
  obtain ⟨C_rem, q_rem, hC_rem, hrem⟩ := hexp.exists_rem_bound
  obtain ⟨M, hM_nn, hM⟩ := hexp.principal.exists_jet_bound
  let C₁ : ℝ := (1 + lam) * |a| * M + C_rem
  have hlam_pos := hexp.principal.lam_pos; have hgap := hexp.lam_lt_remRate
  refine ⟨C₁, max q_rem 0, by positivity, fun q hq p hp ↦ ?_⟩
  have hq_nn : 0 ≤ q := (le_max_right _ _).trans hq
  obtain ⟨hr0, hrQ, hrP⟩ := hrem q ((le_max_left _ _).trans hq) p hp
  have hexp_le : Real.exp (-lam' * q) ≤ Real.exp (-lam * q) := Real.exp_le_exp.mpr (by nlinarith)
  have hexp_pos : 0 < Real.exp (-lam * q) := Real.exp_pos _
  have hcomb : ∀ {c y R : ℝ}, |c| ≤ (1 + lam) * |a| → |y| ≤ M →
      |R| ≤ C_rem * Real.exp (-lam' * q) →
      |c * y * Real.exp (-lam * q) + R| ≤ C₁ * Real.exp (-lam * q) := fun {c y R} hc hy hR ↦
    calc |c * y * Real.exp (-lam * q) + R|
        ≤ |c| * |y| * Real.exp (-lam * q) + |R| := by
          refine (abs_add_le _ _).trans ?_; rw [abs_mul, abs_mul, abs_of_pos hexp_pos]
      _ ≤ (1 + lam) * |a| * M * Real.exp (-lam * q) + C_rem * Real.exp (-lam * q) :=
          add_le_add (mul_le_mul_of_nonneg_right
            (mul_le_mul hc hy (abs_nonneg _) (by positivity)) hexp_pos.le)
            (hR.trans (mul_le_mul_of_nonneg_left hexp_le hC_rem))
      _ = C₁ * Real.exp (-lam * q) := by dsimp only [C₁]; ring
  obtain ⟨hφ_le, hdφ_le⟩ := hM p hp
  refine ⟨?_, ?_, ?_⟩
  · rw [show h q p - laminarHeightProfile Ω s p = a * φ p * Real.exp (-lam * q) + rem q p by
      linarith [hexp.expansion q hp]]
    exact hcomb (by nlinarith [abs_nonneg a]) hφ_le hr0
  · rw [hexp.stripDerivQ_eq hh_c1 q hp]
    exact hcomb (by rw [abs_mul, abs_neg, abs_of_pos hlam_pos]; linarith [abs_nonneg a]) hφ_le hrQ
  · rw [show stripDerivP h q p - laminarDerivProfile Ω s p =
      a * derivWithin φ (Icc 0 1) p * Real.exp (-lam * q) + stripDerivP rem q p by
      linarith [hexp.stripDerivP_eq hΩ hs hh_c1 q hp]]
    exact hcomb (by nlinarith [abs_nonneg a]) hdφ_le hrP

/-- Uniform $C^1$ convergence on $[0, 1]$ as $q \to +\infty$ derived from
`IsSolitaryAsymptoticExpansion`. -/
theorem IsSolitaryAsymptoticExpansion.tendsto_laminar_atTop (hΩ : ContinuousOn Ω (Icc (0 : ℝ) 1))
    (hs : IsAdmissibleLaminarSpeed Ω s)
    (hexp : IsSolitaryAsymptoticExpansion Ω s h lam φ a lam' rem)
    (hh_c1 : ContDiffOn ℝ 1 (Function.uncurry h) closedUnitStrip) :
    ∀ ε > 0, ∃ Q : ℝ, ∀ q ≥ Q, ∀ p ∈ Icc (0 : ℝ) 1,
      |h q p - laminarHeightProfile Ω s p| < ε ∧ |stripDerivQ h q p| < ε ∧
        |stripDerivP h q p - laminarDerivProfile Ω s p| < ε := by
  obtain ⟨C₁, Q₁, _, hbound⟩ := hexp.exists_c1_exp_bound hΩ hs hh_c1
  intro ε hε
  obtain ⟨Q₂, hQ₂⟩ := Filter.eventually_atTop.mp
    ((tendsto_const_mul_exp_neg_mul_atTop C₁ hexp.principal.lam_pos).eventually (gt_mem_nhds hε))
  refine ⟨max Q₁ Q₂, fun q hq p hp ↦ ?_⟩
  obtain ⟨b1, b2, b3⟩ := hbound q ((le_max_left _ _).trans hq) p hp
  have hlt := hQ₂ q ((le_max_right _ _).trans hq)
  exact ⟨b1.trans_lt hlt, b2.trans_lt hlt, b3.trans_lt hlt⟩

/-- Nonnegativity $0 \le a$ of the leading exponential amplitude when $h(q, 1) \ge d(s)$
eventually as $q \to +\infty$. -/
theorem IsSolitaryAsymptoticExpansion.amp_nonneg_of_surface_ge
    (hexp : IsSolitaryAsymptoticExpansion Ω s h lam φ a lam' rem)
    (hge : ∀ᶠ q in atTop, laminarDepth Ω s ≤ h q 1) : 0 ≤ a := by
  by_contra hlt_amp; replace hlt_amp : a < 0 := lt_of_not_ge hlt_amp
  obtain ⟨C_rem, q_rem, _, hrem⟩ := hexp.exists_rem_bound
  have htend := tendsto_const_mul_exp_neg_mul_atTop C_rem (sub_pos.mpr hexp.lam_lt_remRate)
  obtain ⟨q, hq_ge, hq_rem, hq_exp⟩ := (hge.and ((eventually_ge_atTop q_rem).and
    (htend.eventually (gt_mem_nhds (neg_pos.mpr hlt_amp))))).exists
  have hexp1 := hexp.expansion q (right_mem_Icc.mpr zero_le_one)
  rw [laminarHeightProfile_one, hexp.phi_one, mul_one] at hexp1
  have hr := (hrem q hq_rem 1 (right_mem_Icc.mpr zero_le_one)).1
  rw [show Real.exp (-lam' * q) = Real.exp (-(lam' - lam) * q) * Real.exp (-lam * q) by
    rw [← Real.exp_add]; congr 1; ring, ← mul_assoc] at hr
  linarith [(le_abs_self (rem q 1)).trans_lt
    (hr.trans_lt (mul_lt_mul_of_pos_right hq_exp (Real.exp_pos _)))]

/-- Strict positivity $0 < a$ of the leading exponential amplitude when $a \ne 0$ and
$h(q, 1) \ge d(s)$ eventually as $q \to +\infty$. -/
theorem IsSolitaryAsymptoticExpansion.amp_pos_of_surface_ge
    (hexp : IsSolitaryAsymptoticExpansion Ω s h lam φ a lam' rem)
    (hge : ∀ᶠ q in atTop, laminarDepth Ω s ≤ h q 1) (hamp : a ≠ 0) : 0 < a :=
  lt_of_le_of_ne (hexp.amp_nonneg_of_surface_ge hge) hamp.symm

end ExpansionCalculus

/-- Evaluation of `waveFlowForce` as `laminarAuxSigma` from uniform $C^1$ convergence on $[0, 1]$
along $q \to +\infty$. -/
theorem waveFlowForce_eq_laminarAuxSigma_of_c1_tendsto_atTop {γ : ℝ} {ω : ℝ → ℝ}
    (hω_cont : ContinuousOn ω (Icc (0 : ℝ) 1)) {r s : ℝ}
    (hs : IsAdmissibleLaminarSpeed (vorticityPrimitive ω) s)
    {h : ℝ → ℝ → ℝ} (hh : IsDubreilJacotinHeightSolution γ ω r h)
    (hc1_lim : ∀ ε > 0, ∃ Q : ℝ, ∀ q ≥ Q, ∀ p ∈ Icc (0 : ℝ) 1,
      |h q p - laminarHeightProfile (vorticityPrimitive ω) s p| < ε ∧ |stripDerivQ h q p| < ε ∧
        |stripDerivP h q p - laminarDerivProfile (vorticityPrimitive ω) s p| < ε) :
    waveFlowForce ω r h = laminarAuxSigma (vorticityPrimitive ω) r s := by
  set Ω := vorticityPrimitive ω; have hΩ := continuousOn_vorticityPrimitive_Icc hω_cont
  obtain ⟨m, MHp, hm_pos, _, hHp_b⟩ := exists_laminarDerivProfile_bounds hΩ hs
  obtain ⟨MH, hMH⟩ :=
    isCompact_Icc.exists_bound_of_continuousOn (continuousOn_laminarHeightProfile hΩ hs)
  let B₀ : ℝ := max (max MH MHp) 0; let B : ℝ := B₀ + 1
  let K : Set (ℝ × ℝ × ℝ × ℝ) := Icc 0 1 ×ˢ (Icc (-B) B ×ˢ (Icc (-1) 1 ×ˢ Icc (m / 2) B))
  let Φ : ℝ × ℝ × ℝ × ℝ → ℝ := fun x ↦ hodographFlowForceIntegrand Ω r x.2.1 x.2.2.1 x.2.2.2 x.1
  have hΦ_cont : ContinuousOn Φ K :=
    ((((((continuousOn_const.sub ((by fun_prop : ContinuousOn (fun x : ℝ × ℝ × ℝ × ℝ ↦ x.2.2.1)
      K).pow 2)).div (continuousOn_const.mul ((by fun_prop : ContinuousOn
      (fun x : ℝ × ℝ × ℝ × ℝ ↦ x.2.2.2) K).pow 2)) fun x hx ↦ mul_ne_zero two_ne_zero
      (pow_ne_zero 2 (by linarith [hx.2.2.2.1] : (0 : ℝ) < x.2.2.2).ne')).sub
      (by fun_prop : ContinuousOn (fun x : ℝ × ℝ × ℝ × ℝ ↦ x.2.1) K)).sub
      (hΩ.comp continuousOn_fst fun _ hx ↦ hx.1)).add continuousOn_const).add
      continuousOn_const).mul (by fun_prop : ContinuousOn (fun x : ℝ × ℝ × ℝ × ℝ ↦ x.2.2.2) K)
  by_contra hne_S
  let ε : ℝ := |waveFlowForce ω r h - laminarAuxSigma Ω r s| / 2
  have hε_pos : 0 < ε := half_pos (abs_pos.mpr (sub_ne_zero.mpr hne_S))
  have hK_comp : IsCompact K :=
    isCompact_Icc.prod (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc))
  obtain ⟨η, hη_pos, hη⟩ :=
    Metric.uniformContinuousOn_iff.mp (hK_comp.uniformContinuousOn_of_continuous hΦ_cont) ε hε_pos
  let δ : ℝ := min (min η 1) (m / 2)
  obtain ⟨Q₀, hQ₀⟩ := hc1_lim δ (lt_min (lt_min hη_pos zero_lt_one) (half_pos hm_pos))
  have hδ_η : δ ≤ η := (min_le_left _ _).trans (min_le_left _ _)
  have hδ_1 : δ ≤ 1 := (min_le_left _ _).trans (min_le_right _ _)
  have hδ_m : δ ≤ m / 2 := min_le_right _ _
  have hmem : ∀ {p x y z : ℝ}, p ∈ Icc (0 : ℝ) 1 → |x - laminarHeightProfile Ω s p| ≤ δ →
      |y| ≤ δ → |z - laminarDerivProfile Ω s p| ≤ δ → (p, x, y, z) ∈ K := by
    intro p x y z hp dx dy dz
    obtain ⟨hm_le, hHp_le⟩ := hHp_b p hp
    have hbH : |laminarHeightProfile Ω s p| ≤ B₀ :=
      (hMH p hp).trans (le_trans (le_max_left _ _) (le_max_left _ _))
    have hbHp : laminarDerivProfile Ω s p ≤ B₀ :=
      hHp_le.trans (le_trans (le_max_right _ _) (le_max_left _ _))
    obtain ⟨_, _⟩ := abs_sub_le_iff.mp dx; obtain ⟨_, _⟩ := abs_le.mp dy
    obtain ⟨_, _⟩ := abs_sub_le_iff.mp dz
    refine ⟨hp, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> dsimp only <;>
      linarith [neg_abs_le (laminarHeightProfile Ω s p), le_abs_self (laminarHeightProfile Ω s p)]
  have hmem_lam : ∀ p ∈ Icc (0 : ℝ) 1,
      (p, laminarHeightProfile Ω s p, (0 : ℝ), laminarDerivProfile Ω s p) ∈ K := fun p hp ↦
    hmem hp (by simp only [sub_self, abs_zero]; positivity) (by simp only [abs_zero]; positivity)
      (by simp only [sub_self, abs_zero]; positivity)
  have hmem_h : ∀ p ∈ Icc (0 : ℝ) 1,
      (p, h Q₀ p, stripDerivQ h Q₀ p, stripDerivP h Q₀ p) ∈ K := fun p hp ↦
    let ⟨d1, d2, d3⟩ := hQ₀ Q₀ le_rfl p hp; hmem hp d1.le d2.le d3.le
  have hlam_eq : ∀ p : ℝ, Φ (p, laminarHeightProfile Ω s p, 0, laminarDerivProfile Ω s p) =
      laminarAuxSigmaIntegrand Ω r s p := fun p ↦ by
    dsimp only [Φ]; rw [hodographFlowForceIntegrand_apply, laminarAuxSigmaIntegrand_apply]; ring
  have hint_h : IntervalIntegrable (fun p ↦ hodographFlowForceIntegrand Ω r (h Q₀ p)
      (stripDerivQ h Q₀ p) (stripDerivP h Q₀ p) p) volume 0 1 :=
    let ⟨hc0_h, hcQ_h, hcP_h⟩ := hh.continuousOn_slice_jet Q₀
    (hΦ_cont.comp (continuousOn_id.prodMk (hc0_h.prodMk (hcQ_h.prodMk hcP_h)))
      hmem_h).intervalIntegrable_of_Icc zero_le_one
  have hint_lam : IntervalIntegrable (laminarAuxSigmaIntegrand Ω r s) volume 0 1 :=
    ((hΦ_cont.comp (continuousOn_id.prodMk ((continuousOn_laminarHeightProfile hΩ hs).prodMk
      (continuousOn_const.prodMk (continuousOn_laminarDerivProfile hΩ hs))))
      hmem_lam).congr fun p _ ↦ (hlam_eq p).symm).intervalIntegrable_of_Icc zero_le_one
  have hdiff_le : ‖waveFlowForce ω r h - laminarAuxSigma Ω r s‖ ≤ ε := by
    rw [← hh.hodographFlowForce_eq_waveFlowForce hω_cont Q₀, hodographFlowForce_apply,
      laminarAuxSigma_apply, ← intervalIntegral.integral_sub hint_h hint_lam]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := ε) fun p hp ↦ ?_).trans_eq
      (by norm_num)
    have hp_Icc : p ∈ Icc (0 : ℝ) 1 :=
      Ioc_subset_Icc_self (uIoc_of_le (zero_le_one : (0 : ℝ) ≤ 1) ▸ hp)
    obtain ⟨d1, d2, d3⟩ := hQ₀ Q₀ le_rfl p hp_Icc
    have hdist_lt : dist (p, h Q₀ p, stripDerivQ h Q₀ p, stripDerivP h Q₀ p)
        (p, laminarHeightProfile Ω s p, (0 : ℝ), laminarDerivProfile Ω s p) < η := by
      simp only [Prod.dist_eq, dist_self, Real.dist_eq, sub_zero]
      exact max_lt hη_pos (max_lt (d1.trans_le hδ_η) (max_lt (d2.trans_le hδ_η) (d3.trans_le hδ_η)))
    have hlt_Φ := hη _ (hmem_h p hp_Icc) _ (hmem_lam p hp_Icc) hdist_lt
    rw [Real.dist_eq, hlam_eq p] at hlt_Φ; simpa only [Real.norm_eq_abs] using hlt_Φ.le
  rw [Real.norm_eq_abs] at hdiff_le; dsimp only [ε] at hdiff_le hε_pos; linarith

/-- Algebraic perturbation bound for $\frac{X^2}{h_p D} - \frac{Y^2}{H_p D}$ when $h_p, H_p, D >
0$. -/
lemma abs_div_sq_sub_le {X Y hp Hp D bXY bSum bY bDiff : ℝ}
    (hhp : 0 < hp) (hHp : 0 < Hp) (hD : 0 < D)
    (hXY : |X - Y| ≤ bXY) (hSum : |X + Y| ≤ bSum) (hY : |Y| ≤ bY) (hDiff : |hp - Hp| ≤ bDiff) :
    |X ^ 2 / (hp * D) - Y ^ 2 / (Hp * D)| ≤
      (bXY * bSum * Hp + bY ^ 2 * bDiff) / (hp * Hp * D) := by
  have hid : X ^ 2 / (hp * D) - Y ^ 2 / (Hp * D) =
      ((X - Y) * (X + Y) * Hp - Y ^ 2 * (hp - Hp)) / (hp * Hp * D) := by
    field_simp [hhp.ne', hHp.ne', hD.ne']; ring
  rw [hid, abs_div, abs_of_pos (mul_pos (mul_pos hhp hHp) hD)]
  refine div_le_div_of_nonneg_right ((abs_sub _ _).trans (add_le_add ?_ ?_))
    (mul_pos (mul_pos hhp hHp) hD).le
  · rw [abs_mul, abs_mul, abs_of_pos hHp]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul hXY hSum (abs_nonneg _) ((abs_nonneg _).trans hXY)) hHp.le
  · rw [abs_mul, abs_pow]
    exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hY 2) hDiff (abs_nonneg _) (sq_nonneg _)

/-- Pointwise asymptotic lower bound on `flowForceFluxIntegrand` across $\tau \in [0, 1]$ for any
classical solution $h$ of `IsDubreilJacotinHeightSolution` admitting a solitary asymptotic
expansion along $q \to +\infty$. -/
theorem IsSolitaryAsymptoticExpansion.exists_flowForceFluxIntegrand_lower_bound
    {γ : ℝ} {ω : ℝ → ℝ} (hω : ContinuousOn ω (Icc (0 : ℝ) 1)) {r s : ℝ}
    (hs : IsAdmissibleLaminarSpeed (vorticityPrimitive ω) s)
    {h : ℝ → ℝ → ℝ} (hh : IsDubreilJacotinHeightSolution γ ω r h)
    {lam : ℝ} {φ : ℝ → ℝ} {a lam' : ℝ} {rem : ℝ → ℝ → ℝ}
    (hexp : IsSolitaryAsymptoticExpansion (vorticityPrimitive ω) s h lam φ a lam' rem) :
    ∃ K η Q₀ : ℝ, 0 ≤ K ∧ 0 < η ∧ ∀ q ≥ Q₀, ∀ τ ∈ Icc (0 : ℝ) 1,
      a ^ 2 * Real.exp (-2 * lam * q) *
          ((derivWithin φ (Icc 0 1) τ) ^ 2 /
              (laminarDerivProfile (vorticityPrimitive ω) s τ) ^ 3 -
            lam ^ 2 * ((φ τ) ^ 2 / laminarDerivProfile (vorticityPrimitive ω) s τ)) -
          K * Real.exp (-(2 * lam + η) * q) ≤
        flowForceFluxIntegrand (vorticityPrimitive ω) (stripDerivQ h)
          (fun q' p' ↦ stripDerivP h q' p' - laminarDerivProfile (vorticityPrimitive ω) s p')
          (stripDerivP h) s q τ := by
  set Ω := vorticityPrimitive ω; have hΩ := continuousOn_vorticityPrimitive_Icc hω
  have hh_c1 := hh.memStripC2Holder.contDiffOn.of_le one_le_two
  obtain ⟨δ, hδ, hδ_le⟩ := hh.exists_pos_le_stripDerivP
  obtain ⟨C₁, Q₁, hC₁, hc1_b⟩ := hexp.exists_c1_exp_bound hΩ hs hh_c1
  obtain ⟨C_rem, q_rem, hC_rem, hrem⟩ := hexp.exists_rem_bound
  obtain ⟨m, MHp, hm_pos, hMHp_pos, hHp_b⟩ := exists_laminarDerivProfile_bounds hΩ hs
  obtain ⟨Mφ, hMφ_nn, hMφ⟩ := hexp.principal.exists_jet_bound
  have hlam_pos := hexp.principal.lam_pos; let η : ℝ := min lam (lam' - lam)
  have hη_pos : 0 < η := lt_min hlam_pos (sub_pos.mpr hexp.lam_lt_remRate)
  have hη_le_lam : η ≤ lam := min_le_left _ _; have hη_le_sub : η ≤ lam' - lam := min_le_right _ _
  let K₁ : ℝ := (C_rem * (C₁ + |a| * Mφ) * MHp + (|a| * Mφ) ^ 2 * C₁) / (δ * m ^ 3)
  let K₂ : ℝ := (C_rem * (C₁ + lam * |a| * Mφ) * MHp + (lam * |a| * Mφ) ^ 2 * C₁) / (δ * m)
  refine ⟨K₁ + K₂, η, max (max Q₁ q_rem) 0, by positivity, hη_pos, fun q hq τ hτ ↦ ?_⟩
  have hq_nn : 0 ≤ q := (le_max_right _ _).trans hq
  set E : ℝ := Real.exp (-lam * q); set Eη : ℝ := Real.exp (-η * q)
  have hE_pos : 0 < E := Real.exp_pos _; have hEη_pos : 0 < Eη := Real.exp_pos _
  have hE2 : Real.exp (-2 * lam * q) = E ^ 2 := by rw [← Real.exp_nat_mul]; congr 1; ring
  have hE2η : Real.exp (-(2 * lam + η) * q) = E ^ 2 * Eη := by
    dsimp only [E, Eη]; rw [← hE2, ← Real.exp_add]; congr 1; ring
  have hE_le_Eη : E ≤ Eη := Real.exp_le_exp.mpr (by nlinarith)
  have hErem_le : Real.exp (-lam' * q) ≤ E * Eη := by
    dsimp only [E, Eη]; rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by nlinarith)
  obtain ⟨_, bQ, bP⟩ := hc1_b q ((le_trans (le_max_left _ _) (le_max_left _ _)).trans hq) τ hτ
  obtain ⟨_, rQ_raw, rP_raw⟩ :=
    hrem q ((le_trans (le_max_right _ _) (le_max_left _ _)).trans hq) τ hτ
  have hhp_ge : δ ≤ stripDerivP h q τ := hδ_le (q, τ) ⟨mem_univ q, hτ⟩
  have hhp_pos : 0 < stripDerivP h q τ := hδ.trans_le hhp_ge
  obtain ⟨hHp_ge, hHp_le⟩ := hHp_b τ hτ; have hHp_pos := hm_pos.trans_le hHp_ge
  obtain ⟨hφ_le, hdφ_le⟩ := hMφ τ hτ
  set wp := stripDerivP h q τ - laminarDerivProfile Ω s τ; set wq := stripDerivQ h q τ
  set Yp := a * derivWithin φ (Icc 0 1) τ * E; set Yq := -lam * a * φ τ * E
  have hYp_le : |Yp| ≤ |a| * Mφ * E := by
    dsimp only [Yp]; rw [abs_mul, abs_mul, abs_of_pos hE_pos]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdφ_le (abs_nonneg _)) hE_pos.le
  have hYq_le : |Yq| ≤ lam * |a| * Mφ * E := by
    dsimp only [Yq]; rw [abs_mul, abs_mul, abs_mul, abs_neg, abs_of_pos hlam_pos,
      abs_of_pos hE_pos]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hφ_le (by positivity)) hE_pos.le
  have hterm : ∀ {X Y L D d_low : ℝ}, 0 ≤ L → 0 < D → 0 < d_low →
      d_low ≤ stripDerivP h q τ * laminarDerivProfile Ω s τ * D →
      |X - Y| ≤ C_rem * (E * Eη) → |X| ≤ C₁ * E → |Y| ≤ L * E →
      |X ^ 2 / (stripDerivP h q τ * D) - Y ^ 2 / (laminarDerivProfile Ω s τ * D)| ≤
        ((C_rem * (C₁ + L) * MHp + L ^ 2 * C₁) / d_low) * (E ^ 2 * Eη) := by
    intro X Y L D d_low hL hD hd_low hden hXY hX hY
    refine (abs_div_sq_sub_le hhp_pos hHp_pos hD hXY
      ((abs_add_le _ _).trans ((add_le_add hX hY).trans_eq (show C₁ * E + L * E = (C₁ + L) * E by
        ring))) hY (bP.trans (mul_le_mul_of_nonneg_left hE_le_Eη hC₁))).trans ?_
    have hnum : C_rem * (E * Eη) * ((C₁ + L) * E) * laminarDerivProfile Ω s τ +
        (L * E) ^ 2 * (C₁ * Eη) ≤ (C_rem * (C₁ + L) * MHp + L ^ 2 * C₁) * (E ^ 2 * Eη) := by
      have hf := mul_le_mul_of_nonneg_left hHp_le
        (by positivity : 0 ≤ C_rem * (E * Eη) * ((C₁ + L) * E))
      linarith [show C_rem * (E * Eη) * ((C₁ + L) * E) * MHp + (L * E) ^ 2 * (C₁ * Eη) =
        (C_rem * (C₁ + L) * MHp + L ^ 2 * C₁) * (E ^ 2 * Eη) by ring]
    exact (div_le_div_of_nonneg_right hnum (by positivity)).trans
      ((div_le_div_of_nonneg_left (by positivity) hd_low hden).trans_eq (by ring))
  have hden1 : δ * m ^ 3 ≤ stripDerivP h q τ * laminarDerivProfile Ω s τ *
      (laminarDerivProfile Ω s τ) ^ 2 := by
    have hm3 := mul_le_mul hHp_ge (pow_le_pow_left₀ hm_pos.le hHp_ge 2) (sq_nonneg _) hHp_pos.le
    linarith [mul_le_mul hhp_ge hm3 (by positivity) hhp_pos.le,
      show δ * (m * m ^ 2) = δ * m ^ 3 by ring,
      show stripDerivP h q τ * (laminarDerivProfile Ω s τ * (laminarDerivProfile Ω s τ) ^ 2) =
        stripDerivP h q τ * laminarDerivProfile Ω s τ * (laminarDerivProfile Ω s τ) ^ 2 by ring]
  have herr1' := hterm (by positivity) (pow_pos hHp_pos 2) (by positivity) hden1
    ((show wp - Yp = stripDerivP rem q τ by
      dsimp only [wp, Yp, E]; linarith [hexp.stripDerivP_eq hΩ hs hh_c1 q hτ]) ▸
      rP_raw.trans (mul_le_mul_of_nonneg_left hErem_le hC_rem)) bP hYp_le
  have herr2' := hterm (by positivity) zero_lt_one (by positivity)
    (show δ * m ≤ stripDerivP h q τ * laminarDerivProfile Ω s τ * 1 by
      rw [mul_one]; exact mul_le_mul hhp_ge hHp_ge hm_pos.le hhp_pos.le)
    ((show wq - Yq = stripDerivQ rem q τ by
      dsimp only [wq, Yq, E]; linarith [hexp.stripDerivQ_eq hh_c1 q hτ]) ▸
      rQ_raw.trans (mul_le_mul_of_nonneg_left hErem_le hC_rem)) bQ hYq_le
  simp only [mul_one] at herr2'
  have hid_lead : Yp ^ 2 / (laminarDerivProfile Ω s τ * (laminarDerivProfile Ω s τ) ^ 2) -
      Yq ^ 2 / laminarDerivProfile Ω s τ =
      a ^ 2 * E ^ 2 * ((derivWithin φ (Icc 0 1) τ) ^ 2 / (laminarDerivProfile Ω s τ) ^ 3 -
        lam ^ 2 * ((φ τ) ^ 2 / laminarDerivProfile Ω s τ)) := by
    dsimp only [Yp, Yq]; field_simp [hHp_pos.ne']
  rw [hE2, hE2η, flowForceFluxIntegrand_apply]; dsimp only [wp, wq] at herr1' herr2'
  linarith [(abs_sub_le_iff.mp herr1').2, (abs_sub_le_iff.mp herr2').1]

/-- Asymptotic linear-exponential lower bound $\Phi^{(s)}(q, p) \ge A p e^{-2 \lambda_1 q}$ on
`flowForceFlux` for any classical solution $h$ of `IsDubreilJacotinHeightSolution` admitting a
solitary asymptotic expansion with nonzero leading amplitude $a \ne 0$. -/
theorem IsSolitaryAsymptoticExpansion.exists_flowForceFlux_lower_bound
    {γ : ℝ} {ω : ℝ → ℝ} (hω : ContinuousOn ω (Icc (0 : ℝ) 1)) {r s : ℝ}
    (hs : IsAdmissibleLaminarSpeed (vorticityPrimitive ω) s)
    {h : ℝ → ℝ → ℝ} (hh : IsDubreilJacotinHeightSolution γ ω r h)
    {lam : ℝ} {φ : ℝ → ℝ} {a lam' : ℝ} {rem : ℝ → ℝ → ℝ}
    (hexp : IsSolitaryAsymptoticExpansion (vorticityPrimitive ω) s h lam φ a lam' rem)
    (hamp : a ≠ 0) :
    ∃ A qStar : ℝ, 0 < A ∧ ∀ q ≥ qStar, ∀ p ∈ Icc (0 : ℝ) 1,
      A * p * Real.exp (-2 * lam * q) ≤
        flowForceFlux (vorticityPrimitive ω) (stripDerivQ h)
          (fun q' p' ↦ stripDerivP h q' p' - laminarDerivProfile (vorticityPrimitive ω) s p')
          (stripDerivP h) s q p := by
  set Ω := vorticityPrimitive ω; have hΩ := continuousOn_vorticityPrimitive_Icc hω
  obtain ⟨K, η, Q₀, _, hη_pos, hpt⟩ := hexp.exists_flowForceFluxIntegrand_lower_bound hω hs hh
  obtain ⟨c₂, hc₂_pos, hflux_lin⟩ := hexp.principal.exists_pos_mul_le_flux hΩ hs
  let A : ℝ := a ^ 2 * c₂ / 2
  have hA_pos : 0 < A := div_pos (mul_pos (sq_pos_of_ne_zero hamp) hc₂_pos) zero_lt_two
  obtain ⟨Q₂, hQ₂⟩ := Filter.eventually_atTop.mp
    ((tendsto_const_mul_exp_neg_mul_atTop K hη_pos).eventually (gt_mem_nhds hA_pos))
  refine ⟨A, max Q₀ Q₂, hA_pos, fun q hq p hp ↦ ?_⟩
  have hq_K : K * Real.exp (-η * q) ≤ A := (hQ₂ q ((le_max_right _ _).trans hq)).le
  set E2 : ℝ := Real.exp (-2 * lam * q); have hE2_pos : 0 < E2 := Real.exp_pos _
  have hE2η : Real.exp (-(2 * lam + η) * q) = E2 * Real.exp (-η * q) := by
    dsimp only [E2]; rw [← Real.exp_add]; congr 1; ring
  have hsub_p : Icc (0 : ℝ) p ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc_right hp.2
  have hcHp := continuousOn_laminarDerivProfile hΩ hs
  have hHp_ne : ∀ τ ∈ Icc (0 : ℝ) 1, laminarDerivProfile Ω s τ ≠ 0 :=
    fun τ hτ ↦ (laminarDerivProfile_pos (hs.radicand_pos hτ)).ne'
  have hint_core : IntervalIntegrable (fun τ ↦ (derivWithin φ (Icc 0 1) τ) ^ 2 /
      (laminarDerivProfile Ω s τ) ^ 3 - lam ^ 2 * ((φ τ) ^ 2 / laminarDerivProfile Ω s τ))
      volume 0 p :=
    ((((hexp.principal.robin.continuousOn_derivWithin.pow 2).div (hcHp.pow 3)
      fun τ hτ ↦ pow_ne_zero 3 (hHp_ne τ hτ)).sub
      (continuousOn_const.mul ((hexp.principal.robin.continuousOn_phi.pow 2).div hcHp hHp_ne))).mono
      hsub_p).intervalIntegrable_of_Icc hp.1
  have hint_rhs : IntervalIntegrable (flowForceFluxIntegrand Ω (stripDerivQ h)
      (fun q' p' ↦ stripDerivP h q' p' - laminarDerivProfile Ω s p')
      (stripDerivP h) s q) volume 0 p :=
    let ⟨_, hcQ, hcP⟩ := hh.continuousOn_slice_jet q
    (((((hcP.sub hcHp).pow 2).div (hcP.mul (hcHp.pow 2))
      fun τ hτ ↦ mul_ne_zero (hh.stripDerivP_ne_zero hτ) (pow_ne_zero 2 (hHp_ne τ hτ))).sub
      ((hcQ.pow 2).div hcP fun τ hτ ↦ hh.stripDerivP_ne_zero hτ)).mono
      hsub_p).intervalIntegrable_of_Icc hp.1
  rw [flowForceFlux_apply]
  have hmono := integral_mono_on hp.1
    ((hint_core.const_mul (a ^ 2 * E2)).sub intervalIntegrable_const)
    hint_rhs fun τ hτ ↦ hpt q ((le_max_left _ _).trans hq) τ (hsub_p hτ)
  rw [integral_sub (hint_core.const_mul (a ^ 2 * E2)) intervalIntegrable_const,
    intervalIntegral.integral_const_mul, hexp.principal.robin.integral_flux_eq hΩ hs hp,
    intervalIntegral.integral_const, sub_zero, smul_eq_mul, hE2η] at hmono
  have hterm1 := mul_le_mul_of_nonneg_left (hflux_lin p hp) (by positivity : 0 ≤ a ^ 2 * E2)
  have hterm2 : p * (K * (E2 * Real.exp (-η * q))) ≤ p * (A * E2) := by
    rw [show K * (E2 * Real.exp (-η * q)) = (K * Real.exp (-η * q)) * E2 by ring]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hq_K hE2_pos.le) hp.1
  linarith [show A * p * E2 = a ^ 2 * E2 * (c₂ * p) - p * (A * E2) by dsimp only [A]; ring]

section CrestCalculus
variable {Ω : ℝ → ℝ} {s : ℝ} {h : ℝ → ℝ → ℝ} {q₀ : ℝ}

private lemma IsSymmetricMonotoneSolitaryOnStrip.stripDerivQ_two_mul_sub
    (hsym : IsSymmetricMonotoneSolitaryOnStrip Ω s h q₀) (q : ℝ) {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) :
    stripDerivQ h (2 * q₀ - q) p = -stripDerivQ h q p := by
  have hfun : (fun q' ↦ h (2 * q₀ - q') p) = fun q' ↦ h q' p := funext fun q' ↦ hsym.1 q' p hp
  have hd : deriv (fun q' ↦ h (2 * q₀ - q') p) q = -stripDerivQ h (2 * q₀ - q) p := by
    have h1 := stripDerivQ_horizReflect (horizShift (2 * q₀) h) q p
    rw [stripDerivQ_horizShift] at h1
    simpa [stripDerivQ_apply, horizReflect_apply, horizShift_apply, sub_eq_neg_add] using h1
  rw [hfun, ← stripDerivQ_apply] at hd; linarith

/-- Vanishing horizontal derivative $h_q(q_0, p) = 0$ along the symmetry crest line $q = q_0$. -/
theorem IsSymmetricMonotoneSolitaryOnStrip.stripDerivQ_crest
    (hsym : IsSymmetricMonotoneSolitaryOnStrip Ω s h q₀) {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) :
    stripDerivQ h q₀ p = 0 := by
  have h0 := hsym.stripDerivQ_two_mul_sub q₀ hp; rw [show 2 * q₀ - q₀ = q₀ by ring] at h0; linarith

/-- Strict positivity $h_q(q, p) > 0$ to the left of the crest ($q < q_0$) for $p \in (0, 1]$. -/
theorem IsSymmetricMonotoneSolitaryOnStrip.stripDerivQ_pos_of_lt
    (hsym : IsSymmetricMonotoneSolitaryOnStrip Ω s h q₀) {q : ℝ} (hq : q < q₀) {p : ℝ}
    (hp : p ∈ Ioc (0 : ℝ) 1) : 0 < stripDerivQ h q p := by
  linarith [hsym.stripDerivQ_two_mul_sub q (Ioc_subset_Icc_self hp),
    hsym.2.2 (2 * q₀ - q) (by linarith) p hp]

/-- Strict horizontal antitone decay of $q \mapsto h(q, p)$ on $[q_0, +\infty)$ for $p \in (0, 1]$.
-/
theorem IsSymmetricMonotoneSolitaryOnStrip.strictAntiOn_right
    (hsym : IsSymmetricMonotoneSolitaryOnStrip Ω s h q₀)
    (hh_c1 : ContDiffOn ℝ 1 (Function.uncurry h) closedUnitStrip) {p : ℝ}
    (hp : p ∈ Ioc (0 : ℝ) 1) : StrictAntiOn (fun q ↦ h q p) (Ici q₀) :=
  strictAntiOn_of_deriv_neg (convex_Ici q₀)
    (fun q _ ↦ (hasDerivAt_stripDerivQ_of_contDiffOn_one hh_c1
      (q := q) ⟨hp.1.le, hp.2⟩).continuousAt.continuousWithinAt)
    fun q hq ↦ by rw [interior_Ici] at hq; exact hsym.2.2 q hq p hp

/-- Strict horizontal monotone growth of $q \mapsto h(q, p)$ on $(-\infty, q_0]$ for
$p \in (0, 1]$. -/
theorem IsSymmetricMonotoneSolitaryOnStrip.strictMonoOn_left
    (hsym : IsSymmetricMonotoneSolitaryOnStrip Ω s h q₀)
    (hh_c1 : ContDiffOn ℝ 1 (Function.uncurry h) closedUnitStrip) {p : ℝ}
    (hp : p ∈ Ioc (0 : ℝ) 1) : StrictMonoOn (fun q ↦ h q p) (Iic q₀) :=
  strictMonoOn_of_deriv_pos (convex_Iic q₀)
    (fun q _ ↦ (hasDerivAt_stripDerivQ_of_contDiffOn_one hh_c1
      (q := q) ⟨hp.1.le, hp.2⟩).continuousAt.continuousWithinAt)
    fun q hq ↦ by rw [interior_Iic] at hq; exact hsym.stripDerivQ_pos_of_lt hq hp

/-- Strict global maximum $h(q, p) < h(q_0, p)$ at the crest $q_0$ for $q \ne q_0$,
$p \in (0, 1]$. -/
theorem IsSymmetricMonotoneSolitaryOnStrip.lt_crest
    (hsym : IsSymmetricMonotoneSolitaryOnStrip Ω s h q₀)
    (hh_c1 : ContDiffOn ℝ 1 (Function.uncurry h) closedUnitStrip) {q : ℝ} (hq : q ≠ q₀) {p : ℝ}
    (hp : p ∈ Ioc (0 : ℝ) 1) : h q p < h q₀ p := by
  rcases lt_or_gt_of_ne hq with hlt | hgt
  · exact hsym.strictMonoOn_left hh_c1 hp hlt.le le_rfl hlt
  · exact hsym.strictAntiOn_right hh_c1 hp le_rfl hgt.le hgt

/-- Uniqueness of the symmetry crest coordinate $q_0 \in \mathbb{R}$. -/
theorem IsSymmetricMonotoneSolitaryOnStrip.crest_unique {q₁ q₂ : ℝ}
    (hsym₁ : IsSymmetricMonotoneSolitaryOnStrip Ω s h q₁)
    (hsym₂ : IsSymmetricMonotoneSolitaryOnStrip Ω s h q₂)
    (hh_c1 : ContDiffOn ℝ 1 (Function.uncurry h) closedUnitStrip) : q₁ = q₂ := by
  by_contra hne
  exact lt_asymm (hsym₁.lt_crest hh_c1 (Ne.symm hne) ⟨zero_lt_one, le_rfl⟩)
    (hsym₂.lt_crest hh_c1 hne ⟨zero_lt_one, le_rfl⟩)

/-- Sharp free-surface supremum $\sup_{q \in \mathbb{R}} h(q, 1) = h(q_0, 1)$ at the crest $q_0$.
-/
theorem IsSymmetricMonotoneSolitaryOnStrip.surface_sSup_eq
    (hsym : IsSymmetricMonotoneSolitaryOnStrip Ω s h q₀)
    (hh_c1 : ContDiffOn ℝ 1 (Function.uncurry h) closedUnitStrip) :
    sSup (range fun q ↦ h q 1) = h q₀ 1 :=
  csSup_eq_of_forall_le_of_forall_lt_exists_gt (range_nonempty _)
    (by
      rintro _ ⟨q, rfl⟩
      exact if hq : q = q₀ then hq ▸ le_rfl else (hsym.lt_crest hh_c1 hq ⟨zero_lt_one, le_rfl⟩).le)
    (fun _ hw ↦ ⟨h q₀ 1, ⟨q₀, rfl⟩, hw⟩)

/-- Sharp free-surface infimum $\inf_{q \in \mathbb{R}} h(q, 1) = d(s)$ when
$\lim_{q \to +\infty} h(q, 1) = d(s)$. -/
theorem IsSymmetricMonotoneSolitaryOnStrip.surface_sInf_eq
    (hsym : IsSymmetricMonotoneSolitaryOnStrip Ω s h q₀)
    (htop_lim : Tendsto (fun q ↦ h q 1) atTop (𝓝 (laminarDepth Ω s))) :
    sInf (range fun q ↦ h q 1) = laminarDepth Ω s := by
  have hgt_lam : ∀ q : ℝ, laminarDepth Ω s < h q 1 := fun q ↦ by
    simpa only [laminarHeightProfile_one] using hsym.2.1 q 1 ⟨zero_lt_one, le_rfl⟩
  refine le_antisymm (le_of_forall_pos_lt_add fun ε hε ↦ ?_)
    (le_csInf (range_nonempty _) (by rintro _ ⟨q, rfl⟩; exact (hgt_lam q).le))
  obtain ⟨Q, hQ⟩ := Filter.eventually_atTop.mp (htop_lim.eventually (Metric.ball_mem_nhds _ hε))
  have hd := hQ Q le_rfl; rw [Real.dist_eq] at hd
  exact (csInf_le ⟨laminarDepth Ω s, by rintro _ ⟨q, rfl⟩; exact (hgt_lam q).le⟩
    (mem_range_self Q)).trans_lt (by linarith [(abs_sub_lt_iff.mp hd).1])

end CrestCalculus

end AsymptoticJetFluxAndCrestCalculus

/-! ### Base-case (under standard Lean axioms) witnesses and hypothesis-sharpness obstructions -/

section BaseCasesAndSharpnessObstructions

private lemma vorticityPrimitive_zero_fun :
    vorticityPrimitive (fun _ : ℝ ↦ (0 : ℝ)) = fun _ ↦ 0 := funext vorticityPrimitive_const_zero

/-- Base-case (under standard Lean axioms) verification of Hur's supercritical strip asymptotic
expansion on the
irrotational supercritical laminar flow ($\omega \equiv 0$, $s > 1$). -/
theorem hur_solitary_strip_asymptotics_irrotational_laminar {γ s : ℝ}
    (hγ₀ : 0 < γ) (hγ₁ : γ < 1) (hs : 1 < s) :
    let ω : ℝ → ℝ := fun _ ↦ 0
    let h : ℝ → ℝ → ℝ := laminarStripHeight (vorticityPrimitive ω) s
    IsStripHolderVorticity γ ω ∧ IsAdmissibleLaminarSpeed (vorticityPrimitive ω) s ∧
      laminarDispersionIntegral (vorticityPrimitive ω) s < 1 ∧
      IsDubreilJacotinHeightSolution γ ω (laminarBernoulli (vorticityPrimitive ω) s) h ∧
      Tendsto (fun q ↦ h q 1) atTop (𝓝 (laminarDepth (vorticityPrimitive ω) s)) ∧
      ∃ (lam : ℝ) (φ : ℝ → ℝ) (a lam' : ℝ) (rem : ℝ → ℝ → ℝ),
        IsSolitaryAsymptoticExpansion (vorticityPrimitive ω) s h lam φ a lam' rem ∧
        ((∃ q : ℝ, ∃ p ∈ Icc (0 : ℝ) 1,
          h q p ≠ laminarHeightProfile (vorticityPrimitive ω) s p) → a ≠ 0) := by
  dsimp only
  have hprim := vorticityPrimitive_zero_fun; have hs0 : 0 < s := zero_lt_one.trans hs
  have hω : IsStripHolderVorticity γ (fun _ ↦ 0) := isStripHolderVorticity_const hγ₀ hγ₁ 0
  have hadm : IsAdmissibleLaminarSpeed (vorticityPrimitive (fun _ ↦ 0)) s := by
    rw [hprim]; exact (isAdmissibleLaminarSpeed_zero_iff s).mpr hs0
  have hdisp : laminarDispersionIntegral (vorticityPrimitive (fun _ ↦ 0)) s < 1 := by
    rw [hprim, laminarDispersionIntegral_zero_vorticity hs0]
    exact inv_lt_one_of_one_lt₀ (one_lt_pow₀ hs (by norm_num))
  refine ⟨hω, hadm, hdisp, isDubreilJacotinHeightSolution_laminarStripHeight hω hadm,
    tendsto_const_nhds, irrotationalDispersionRate s hs, irrotationalDispersionEigenfunction s hs,
    0, 2 * irrotationalDispersionRate s hs, fun _ _ ↦ 0, ?_, fun ⟨_, _, _, hne⟩ ↦ (hne rfl).elim⟩
  rw [hprim]; exact isSolitaryAsymptoticExpansion_irrotational_laminar hs

/-- Base-case (under standard Lean axioms) witness of the strict conjugate flow-force gap on
irrotational flows: for
$\gamma \in (0, 1)$ and $s > 1$, the supercritical and conjugate subcritical laminar heights both
solve the Dubreil–Jacotin BVP at $r = R(s)$ with
$\mathcal{S}(h_{\mathrm{lam}}(s)) < \mathcal{S}(h_{\mathrm{lam}}(s_-(s)))$. -/
theorem irrotational_conjugate_laminar_flowForce_gap {γ s : ℝ}
    (hγ₀ : 0 < γ) (hγ₁ : γ < 1) (hs : 1 < s) :
    let ω : ℝ → ℝ := fun _ ↦ 0
    let r : ℝ := laminarBernoulli (vorticityPrimitive ω) s
    let sMinus : ℝ := irrotationalConjugateSpeed s
    IsConjugateLaminarTriple (vorticityPrimitive ω) r sMinus 1 s ∧
      IsDubreilJacotinHeightSolution γ ω r (laminarStripHeight (vorticityPrimitive ω) s) ∧
      IsDubreilJacotinHeightSolution γ ω r (laminarStripHeight (vorticityPrimitive ω) sMinus) ∧
      waveFlowForce ω r (laminarStripHeight (vorticityPrimitive ω) s) <
        waveFlowForce ω r (laminarStripHeight (vorticityPrimitive ω) sMinus) := by
  dsimp only
  have hω : IsStripHolderVorticity γ (fun _ ↦ 0) := isStripHolderVorticity_const hγ₀ hγ₁ 0
  have hc : IsConjugateLaminarTriple (vorticityPrimitive (fun _ ↦ 0))
      (laminarBernoulli (vorticityPrimitive (fun _ ↦ 0)) s) (irrotationalConjugateSpeed s) 1 s := by
    rw [vorticityPrimitive_zero_fun]; exact isConjugateLaminarTriple_irrotational hs
  have hsol_minus := isDubreilJacotinHeightSolution_laminarStripHeight hω hc.2.2.1
  rw [hc.2.2.2.2.1] at hsol_minus
  refine ⟨hc, isDubreilJacotinHeightSolution_laminarStripHeight hω hc.admissible_sPlus,
    hsol_minus, ?_⟩
  rw [waveFlowForce_laminarStripHeight continuousOn_const _ hc.admissible_sPlus,
    waveFlowForce_laminarStripHeight continuousOn_const _ hc.2.2.1]
  exact hc.laminarAuxSigma_sPlus_lt_sMinus (continuousOn_vorticityPrimitive_Icc continuousOn_const)

/-- Sharpness obstruction for supercriticality: whenever $I(s) \ge 1$, no height function $h$
admits any `IsSolitaryAsymptoticExpansion`. -/
theorem not_exists_solitaryAsymptoticExpansion_of_one_le_dispersion {Ω : ℝ → ℝ}
    (hΩ : ContinuousOn Ω (Icc (0 : ℝ) 1)) {s : ℝ} (hs : IsAdmissibleLaminarSpeed Ω s)
    (hdisp : 1 ≤ laminarDispersionIntegral Ω s) (h : ℝ → ℝ → ℝ) :
    ¬ ∃ (lam : ℝ) (φ : ℝ → ℝ) (a lam' : ℝ) (rem : ℝ → ℝ → ℝ),
      IsSolitaryAsymptoticExpansion Ω s h lam φ a lam' rem :=
  fun ⟨lam, φ, _, _, _, hexp⟩ ↦
    not_isPrincipalDispersionEigenpair_of_one_le_dispersion hΩ hs hdisp lam φ hexp.principal

/-- Concrete critical sharpness witness ($s = 1$, $I(1) = 1$, $\omega \equiv 0$): dropping
supercriticality $I(s) < 1$ preserves every other hypothesis yet makes
`IsSolitaryAsymptoticExpansion` impossible. -/
theorem irrotational_critical_no_solitaryAsymptoticExpansion {γ : ℝ}
    (hγ₀ : 0 < γ) (hγ₁ : γ < 1) :
    let ω : ℝ → ℝ := fun _ ↦ 0
    let h : ℝ → ℝ → ℝ := laminarStripHeight (vorticityPrimitive ω) 1
    IsStripHolderVorticity γ ω ∧ IsAdmissibleLaminarSpeed (vorticityPrimitive ω) 1 ∧
      laminarDispersionIntegral (vorticityPrimitive ω) 1 = 1 ∧
      laminarBernoulli (vorticityPrimitive ω) 1 = 3 / 2 ∧
      IsDubreilJacotinHeightSolution γ ω (3 / 2) h ∧
      Tendsto (fun q ↦ h q 1) atTop (𝓝 (laminarDepth (vorticityPrimitive ω) 1)) ∧
      ¬ ∃ (lam : ℝ) (φ : ℝ → ℝ) (a lam' : ℝ) (rem : ℝ → ℝ → ℝ),
        IsSolitaryAsymptoticExpansion (vorticityPrimitive ω) 1 h lam φ a lam' rem := by
  dsimp only; have hprim := vorticityPrimitive_zero_fun
  have hω : IsStripHolderVorticity γ (fun _ ↦ 0) := isStripHolderVorticity_const hγ₀ hγ₁ 0
  have hadm : IsAdmissibleLaminarSpeed (vorticityPrimitive (fun _ ↦ 0)) 1 := by
    rw [hprim]; exact (isAdmissibleLaminarSpeed_zero_iff 1).mpr zero_lt_one
  have hdisp : laminarDispersionIntegral (vorticityPrimitive (fun _ ↦ 0)) 1 = 1 := by
    rw [hprim, laminarDispersionIntegral_zero_vorticity zero_lt_one]; norm_num
  have hbern : laminarBernoulli (vorticityPrimitive (fun _ ↦ 0)) 1 = 3 / 2 := by
    rw [hprim, laminarBernoulli_zero zero_lt_one]; norm_num
  have hsol := isDubreilJacotinHeightSolution_laminarStripHeight hω hadm; rw [hbern] at hsol
  exact ⟨hω, hadm, hdisp, hbern, hsol, tendsto_const_nhds,
    not_exists_solitaryAsymptoticExpansion_of_one_le_dispersion
      (continuousOn_vorticityPrimitive_Icc continuousOn_const) hadm hdisp.ge _⟩

/-- Sharpness obstruction for non-laminarity in moving-plane symmetry ($\omega \equiv 0$, $s > 1$):
the supercritical laminar flow satisfies every other hypothesis yet fails
`IsSymmetricMonotoneSolitaryOnStrip` for every $q_0 \in \mathbb{R}$. -/
theorem not_exists_symmetricMonotone_laminar_supercritical {γ s : ℝ}
    (hγ₀ : 0 < γ) (hγ₁ : γ < 1) (hs : 1 < s) :
    let ω : ℝ → ℝ := fun _ ↦ 0
    let h : ℝ → ℝ → ℝ := laminarStripHeight (vorticityPrimitive ω) s
    IsStripHolderVorticity γ ω ∧ IsAdmissibleLaminarSpeed (vorticityPrimitive ω) s ∧
      laminarDispersionIntegral (vorticityPrimitive ω) s < 1 ∧
      IsDubreilJacotinHeightSolution γ ω (laminarBernoulli (vorticityPrimitive ω) s) h ∧
      TendstoLaminarInStripAtInfty (vorticityPrimitive ω) s h ∧
      ¬ ∃ q₀ : ℝ, IsSymmetricMonotoneSolitaryOnStrip (vorticityPrimitive ω) s h q₀ := by
  dsimp only
  obtain ⟨hω, hadm, hdisp, hsol, _, _⟩ :=
    hur_solitary_strip_asymptotics_irrotational_laminar hγ₀ hγ₁ hs
  exact ⟨hω, hadm, hdisp, hsol,
    tendstoLaminarInStripAtInfty_laminarStripHeight
      (continuousOn_vorticityPrimitive_Icc continuousOn_const) hadm,
    fun ⟨q₀, hsym⟩ ↦ not_isSymmetricMonotoneSolitaryOnStrip_laminarStripHeight _ s q₀ hsym⟩

private lemma conjugate_laminar_ne_surface {s : ℝ} (hs : 1 < s) :
    laminarStripHeight (vorticityPrimitive (fun _ ↦ 0)) (irrotationalConjugateSpeed s) 0 1 ≠
      laminarHeightProfile (vorticityPrimitive (fun _ ↦ 0)) s 1 := by
  have hsM_pos := irrotationalConjugateSpeed_pos hs
  rw [laminarStripHeight_apply, vorticityPrimitive_zero_fun,
    laminarHeightProfile_zero_vorticity hsM_pos,
    laminarHeightProfile_zero_vorticity (zero_lt_one.trans hs), one_div, one_div]
  exact (inv_strictAnti₀ hsM_pos ((irrotationalConjugateSpeed_lt_one hs).trans hs)).ne'

/-- Sharpness obstruction for `TendstoLaminarInStripAtInfty` in moving-plane symmetry: for
$\omega \equiv 0$, $s > 1$, the conjugate subcritical laminar height at $s_-(s)$ solves the
supercritical BVP and is non-laminar relative to $s$, yet fails
`IsSymmetricMonotoneSolitaryOnStrip`. -/
theorem exists_nonlaminar_supercritical_solution_not_symmetricMonotone {γ s : ℝ}
    (hγ₀ : 0 < γ) (hγ₁ : γ < 1) (hs : 1 < s) :
    let ω : ℝ → ℝ := fun _ ↦ 0
    let h : ℝ → ℝ → ℝ := laminarStripHeight (vorticityPrimitive ω) (irrotationalConjugateSpeed s)
    IsStripHolderVorticity γ ω ∧ IsAdmissibleLaminarSpeed (vorticityPrimitive ω) s ∧
      laminarDispersionIntegral (vorticityPrimitive ω) s < 1 ∧
      IsDubreilJacotinHeightSolution γ ω (laminarBernoulli (vorticityPrimitive ω) s) h ∧
      (∃ q : ℝ, ∃ p ∈ Icc (0 : ℝ) 1, h q p ≠ laminarHeightProfile (vorticityPrimitive ω) s p) ∧
      ¬ ∃ q₀ : ℝ, IsSymmetricMonotoneSolitaryOnStrip (vorticityPrimitive ω) s h q₀ := by
  dsimp only
  obtain ⟨hω, hadm, hdisp, _, _, _⟩ :=
    hur_solitary_strip_asymptotics_irrotational_laminar hγ₀ hγ₁ hs
  obtain ⟨_, _, hsol_minus, _⟩ := irrotational_conjugate_laminar_flowForce_gap hγ₀ hγ₁ hs
  refine ⟨hω, hadm, hdisp, hsol_minus,
    ⟨0, 1, right_mem_Icc.mpr zero_le_one, conjugate_laminar_ne_surface hs⟩, ?_⟩
  rintro ⟨q₀, _, _, hneg⟩
  have hlt := hneg (q₀ + 1) (by linarith) 1 ⟨zero_lt_one, le_rfl⟩
  rw [stripDerivQ_laminarStripHeight] at hlt; exact lt_irrefl 0 hlt

/-- Sharpness obstruction for $\gamma \in (0, 1)$: outside $(0, 1)$, $C^{2,\gamma}(\overline{S})$
is empty and no classical Dubreil–Jacotin height solution exists for any $(\omega, r)$. -/
theorem not_exists_dubreilJacotinHeightSolution_of_not_mem_Ioo {γ : ℝ}
    (hγ : γ ∉ Ioo (0 : ℝ) 1) (ω : ℝ → ℝ) (r : ℝ) :
    ¬ ∃ h : ℝ → ℝ → ℝ, IsDubreilJacotinHeightSolution γ ω r h :=
  fun ⟨_, hh⟩ ↦ hγ ⟨hh.memStripC2Holder.gamma_pos, hh.memStripC2Holder.gamma_lt_one⟩

/-- Sharpness obstruction for the supercritical flow-force level $\mathcal{S}(h) = \sigma(s; R(s))$
in critical center-manifold classification: near $s_c = 1$, for every $\delta_s, \varepsilon_0 > 0$
there exist $s \in (1, 1 + \delta_s)$ and a non-laminar classical solution $h$ at $R(s)$ within
$\varepsilon_0$ of $H(\cdot; s)$ in $C^1(\overline{S})$ with $\mathcal{S}(h) > \sigma(s; R(s))$
failing `TendstoLaminarInStripAtInfty`. -/
theorem exists_smallAmplitude_nonlaminar_not_tendstoLaminar_without_flowForce {γ δ_s ε₀ : ℝ}
    (hγ₀ : 0 < γ) (hγ₁ : γ < 1) (hδ : 0 < δ_s) (hε₀ : 0 < ε₀) :
    ∃ s ∈ Ioo (1 : ℝ) (1 + δ_s), ∃ h : ℝ → ℝ → ℝ,
      IsDubreilJacotinHeightSolution γ (fun _ ↦ 0)
        (laminarBernoulli (vorticityPrimitive (fun _ ↦ 0)) s) h ∧
      (∃ q : ℝ, ∃ p ∈ Icc (0 : ℝ) 1,
        h q p ≠ laminarHeightProfile (vorticityPrimitive (fun _ ↦ 0)) s p) ∧
      (∀ q : ℝ, ∀ p ∈ Icc (0 : ℝ) 1,
        |h q p - laminarHeightProfile (vorticityPrimitive (fun _ ↦ 0)) s p| +
          |stripDerivQ h q p| +
          |stripDerivP h q p - laminarDerivProfile (vorticityPrimitive (fun _ ↦ 0)) s p| < ε₀) ∧
      laminarAuxSigma (vorticityPrimitive (fun _ ↦ 0))
        (laminarBernoulli (vorticityPrimitive (fun _ ↦ 0)) s) s <
        waveFlowForce (fun _ ↦ 0) (laminarBernoulli (vorticityPrimitive (fun _ ↦ 0)) s) h ∧
      ¬ TendstoLaminarInStripAtInfty (vorticityPrimitive (fun _ ↦ 0)) s h := by
  have hprim := vorticityPrimitive_zero_fun
  have hgap_tend : Tendsto (fun s : ℝ ↦ 2 * ((irrotationalConjugateSpeed s)⁻¹ - s⁻¹))
      (nhdsWithin 1 (Ioi 1)) (𝓝 0) := by
    simpa [sub_self, mul_zero] using ((tendsto_irrotationalConjugateSpeed_one.inv₀ one_ne_zero).sub
      ((tendsto_id.mono_left nhdsWithin_le_nhds).inv₀ one_ne_zero)).const_mul 2
  have hev_Ioo : ∀ᶠ s : ℝ in nhdsWithin 1 (Ioi 1), s ∈ Ioo (1 : ℝ) (1 + δ_s) :=
    Ioo_mem_nhdsGT (by linarith)
  obtain ⟨s, hs_Ioo, hsmall_gap⟩ := (hev_Ioo.and (hgap_tend.eventually (gt_mem_nhds hε₀))).exists
  have hs : 1 < s := hs_Ioo.1; have hs0 : 0 < s := zero_lt_one.trans hs
  set sMinus := irrotationalConjugateSpeed s
  have hsM_pos : 0 < sMinus := irrotationalConjugateSpeed_pos hs
  have hsM_lt : sMinus < s := (irrotationalConjugateSpeed_lt_one hs).trans hs
  have hinv_diff_pos : 0 < sMinus⁻¹ - s⁻¹ := sub_pos.mpr (inv_strictAnti₀ hsM_pos hsM_lt)
  have hsM_adm : IsAdmissibleLaminarSpeed (vorticityPrimitive (fun _ ↦ 0)) sMinus := by
    rw [hprim]; exact (isAdmissibleLaminarSpeed_zero_iff sMinus).mpr hsM_pos
  obtain ⟨hc, _, hsol_minus, hS_lt⟩ := irrotational_conjugate_laminar_flowForce_gap hγ₀ hγ₁ hs
  refine ⟨s, hs_Ioo, laminarStripHeight (vorticityPrimitive (fun _ ↦ 0)) sMinus, hsol_minus,
    ⟨0, 1, right_mem_Icc.mpr zero_le_one, conjugate_laminar_ne_surface hs⟩,
    fun q p hp ↦ ?_, ?_, ?_⟩
  · rw [laminarStripHeight_apply, stripDerivQ_laminarStripHeight,
      stripDerivP_laminarStripHeight (continuousOn_vorticityPrimitive_Icc continuousOn_const)
        hsM_adm q hp, hprim, laminarHeightProfile_zero_vorticity hsM_pos,
      laminarHeightProfile_zero_vorticity hs0, laminarDerivProfile_zero_vorticity hsM_pos,
      laminarDerivProfile_zero_vorticity hs0, abs_zero, add_zero,
      show p / sMinus - p / s = p * (sMinus⁻¹ - s⁻¹) by ring,
      abs_of_nonneg (mul_nonneg hp.1 hinv_diff_pos.le), abs_of_pos hinv_diff_pos]
    nlinarith [hp.2]
  · rwa [waveFlowForce_laminarStripHeight continuousOn_const _ hc.admissible_sPlus] at hS_lt
  · intro ht; obtain ⟨Q, hQ⟩ := ht ((sMinus⁻¹ - s⁻¹) / 2) (half_pos hinv_diff_pos)
    have hlt := (hQ (|Q| + 1) (by linarith [le_abs_self Q, le_abs_self (|Q| + 1)]) 1
      (right_mem_Icc.mpr zero_le_one)).1
    rw [laminarStripHeight_apply, hprim, laminarHeightProfile_zero_vorticity hsM_pos,
      laminarHeightProfile_zero_vorticity hs0, one_div, one_div, abs_of_pos hinv_diff_pos] at hlt
    linarith

end BaseCasesAndSharpnessObstructions

end WaterWave
