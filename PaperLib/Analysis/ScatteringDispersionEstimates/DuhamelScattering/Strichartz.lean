module

public import PaperLib.Analysis.ScatteringDispersionEstimates.DuhamelScattering.Basic
public import PaperLib.Analysis.ScatteringDispersionEstimates.Strichartz

import TauCeti.MeasureTheory.Function.Lp.Integral.Functional

/-!
# Strichartz-Driven Nonlinear and Free Schrödinger Duhamel Scattering

This module bridges dispersive Strichartz estimates (`Strichartz.lean`) with inhomogeneous Duhamel
scattering theory (`DuhamelScattering/Basic.lean`).

Each operator $U_0(t)$ of a unitary strongly continuous group on a complex inner product space is
bundled as a complex continuous linear map `toComplexCLM` whose Hilbert-space adjoint is
`toComplexCLM (-t)`. When a unitary group on $L^2(X, \mu)$ satisfies abstract dispersive decay
(`HasDispersiveDecay`), the interval-localized dual Strichartz estimate upgrades finite dual
mixed-norm forcing $F \in L^p((t_0, +\infty); L^{r'}(X, \mu))$ at any non-endpoint
$\sigma$-admissible pair $(q, r)$ ($2 < q < \infty$) to forward $L^2$ scattering with quantitative
$L^p((t, +\infty); L^{r'})$ tail decay rates. This specializes directly to the multi-dimensional
free Schrödinger group `phaseGroup E ℂ laplacianSymbol`.

## Main declarations

* `StronglyContinuousGroup.toComplexCLM`, `StronglyContinuousGroup.adjoint_toComplexCLM`:
  complex-linear bundling of unitary strongly continuous groups and their Hilbert-space adjoints.
* `StronglyContinuousGroup.exists_enorm_sub_scatteringStateAtTop_le`,
  `StronglyContinuousGroup.scattersAtTop_of_satisfiesDuhamel_hasDispersiveDecay`: abstract
  Strichartz-driven Duhamel scattering with quantitative dual mixed-norm tail bounds.
* `TauCeti.toComplexCLM_phaseGroup`, `TauCeti.hasDispersiveDecay_phaseGroup_laplacianSymbol`,
  `TauCeti.exists_enorm_sub_scatteringStateAtTop_schrodinger_le_of_admissible`,
  `TauCeti.scattersAtTop_schrodinger_of_admissible`: specialization to the free multi-dimensional
  Schrödinger propagator.
-/

@[expose] public section

open Filter MeasureTheory Topology
open scoped ENNReal NNReal InnerProductSpace InnerProduct

namespace TauCeti.Semigroups.StronglyContinuousGroup

/-! ### Strichartz-driven nonlinear Duhamel scattering -/

section UnitaryComplexCLM

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Each operator $U_0(t)$ of a unitary strongly continuous group on a complex inner product space,
bundled as a continuous $\mathbb{C}$-linear map $H \to_L H$. -/
noncomputable def toComplexCLM (U₀ : StronglyContinuousGroup H) (hU₀ : U₀.IsUnitary)
    (t : ℝ) : H →L[ℂ] H where
  toFun := U₀ t
  map_add' := (U₀ t).map_add
  map_smul' := hU₀.map_smul t
  cont := (U₀ t).continuous

/-- Pointwise evaluation of `toComplexCLM`: `(U₀.toComplexCLM hU₀ t) x = U₀ t x`. -/
@[simp, grind =]
theorem toComplexCLM_apply (U₀ : StronglyContinuousGroup H) (hU₀ : U₀.IsUnitary) (t : ℝ) (x : H) :
    U₀.toComplexCLM hU₀ t x = U₀ t x := rfl

/-- At time $t = 0$, `toComplexCLM` is the complex identity operator on $H$. -/
@[simp]
theorem toComplexCLM_zero (U₀ : StronglyContinuousGroup H) (hU₀ : U₀.IsUnitary) :
    U₀.toComplexCLM hU₀ 0 = ContinuousLinearMap.id ℂ H := by ext x; simp

/-- Group composition law for `toComplexCLM`: $U_0(s + t) = U_0(s) \circ U_0(t)$ as complex
continuous linear maps. -/
@[simp]
theorem toComplexCLM_add (U₀ : StronglyContinuousGroup H) (hU₀ : U₀.IsUnitary) (s t : ℝ) :
    U₀.toComplexCLM hU₀ (s + t) = (U₀.toComplexCLM hU₀ s).comp (U₀.toComplexCLM hU₀ t) := by
  ext x; simp

/-- Restricting scalars of `U₀.toComplexCLM hU₀ t` to $\mathbb{R}$ recovers `U₀ t`. -/
@[simp]
theorem toComplexCLM_restrictScalars (U₀ : StronglyContinuousGroup H) (hU₀ : U₀.IsUnitary)
    (t : ℝ) : (U₀.toComplexCLM hU₀ t).restrictScalars ℝ = U₀ t := by ext x; rfl

/-- On a complete complex Hilbert space, the Hilbert-space adjoint of `U₀.toComplexCLM hU₀ t` is
`U₀.toComplexCLM hU₀ (-t)`. -/
@[simp]
theorem adjoint_toComplexCLM [CompleteSpace H] (U₀ : StronglyContinuousGroup H)
    (hU₀ : U₀.IsUnitary) (t : ℝ) :
    (U₀.toComplexCLM hU₀ t)† = U₀.toComplexCLM hU₀ (-t) := by
  ext x
  refine ext_inner_right ℂ fun y ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_left, toComplexCLM_apply, toComplexCLM_apply]
  calc ⟪x, U₀ t y⟫_ℂ = ⟪U₀ (-t) x, U₀ (-t) (U₀ t y)⟫_ℂ := (hU₀.inner_map_map (-t) x (U₀ t y)).symm
    _ = ⟪U₀ (-t) x, y⟫_ℂ := by rw [U₀.map_neg_apply_map_apply]

end UnitaryComplexCLM

section StrichartzScattering

private lemma enorm_sub_orbit_eq_enorm_interactionProfile_sub {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] {U₀ : StronglyContinuousGroup X}
    (hiso : ∀ t x, ‖U₀ t x‖ = ‖x‖) (u : ℝ → X) (uPlus : X) (t : ℝ) :
    ‖u t - U₀ t uPlus‖ₑ = ‖interactionProfile U₀ u t - uPlus‖ₑ := by
  rw [← ofReal_norm, ← ofReal_norm, norm_sub_orbit_eq_norm_interactionProfile_sub hiso]

private lemma tendsto_eLpNorm_indicator_Ioi_zero {g : ℝ → ℝ≥0∞} {p : ℝ≥0} {t₀ : ℝ}
    (hp : 0 < p) (hg_meas : AEMeasurable g volume)
    (hg_fin : eLpNorm ((Set.Ioi t₀).indicator g) p volume ≠ ∞) :
    Tendsto (fun t ↦ eLpNorm ((Set.Ioi t).indicator g) p volume) atTop (𝓝 0) := by
  have hp0 : (p : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.mpr hp.ne'
  have hp_top : (p : ℝ≥0∞) ≠ ∞ := ENNReal.coe_ne_top
  have hp_real : 0 < (p : ℝ) := by exact_mod_cast hp
  have hmeas_ind (t : ℝ) : AEStronglyMeasurable ((Set.Ioi t).indicator g) volume :=
    (hg_meas.indicator measurableSet_Ioi).aestronglyMeasurable
  have hl_fin : ∫⁻ s, ‖(Set.Ioi t₀).indicator g s‖ₑ ^ (p : ℝ) ≠ ∞ := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_top (hmeas_ind t₀),
      ENNReal.coe_toReal] at hg_fin
    exact fun htop ↦ hg_fin (by rw [htop, one_div, ENNReal.top_rpow_of_pos (inv_pos.mpr hp_real)])
  have hlint : Tendsto (fun t ↦ ∫⁻ s, ‖(Set.Ioi t).indicator g s‖ₑ ^ (p : ℝ)) atTop
      (𝓝 (∫⁻ _ : ℝ, (0 : ℝ≥0∞))) := by
    refine tendsto_lintegral_filter_of_dominated_convergence'
      (fun s ↦ ‖(Set.Ioi t₀).indicator g s‖ₑ ^ (p : ℝ)) ?_ ?_ hl_fin ?_
    · exact Eventually.of_forall fun t ↦
        (ENNReal.continuous_rpow_const (y := (p : ℝ))).measurable.comp_aemeasurable
          (hmeas_ind t).eNorm
    · filter_upwards [eventually_ge_atTop t₀] with t ht
      refine ae_of_all _ fun s ↦ ?_
      simp only [eNorm_eq_self]
      by_cases hs : s ∈ Set.Ioi t
      · simp [hs, lt_of_le_of_lt ht hs]
      · simp [hs, ENNReal.zero_rpow_of_pos hp_real]
    · refine ae_of_all _ fun s ↦ tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop s] with t ht
      simp [not_lt.mpr ht, ENNReal.zero_rpow_of_pos hp_real]
  simp only [lintegral_zero] at hlint
  have hcont := (ENNReal.continuous_rpow_const (y := 1 / (p : ℝ))).tendsto 0
  rw [one_div, ENNReal.zero_rpow_of_pos (inv_pos.mpr hp_real)] at hcont
  refine (hcont.comp hlint).congr fun t ↦ ?_
  rw [Function.comp_apply, eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_top (hmeas_ind t),
    ENNReal.coe_toReal, one_div]

private lemma exists_tendsto_of_enorm_sub_le_tendsto_zero {E : Type*}
    [NormedAddCommGroup E] [CompleteSpace E] {v : ℝ → E} {φ : ℝ → ℝ≥0∞}
    (hφ : Tendsto φ atTop (𝓝 0))
    (hsub : ∀ t₁ t₂, t₁ ≤ t₂ → ‖v t₂ - v t₁‖ₑ ≤ φ t₁) :
    ∃ vPlus : E, Tendsto v atTop (𝓝 vPlus) ∧ ∀ t, ‖v t - vPlus‖ₑ ≤ φ t := by
  have hcauchy : CauchySeq v := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨T, hT⟩ := eventually_atTop.mp <|
      hφ.eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr (half_pos hε)))
    refine ⟨T, fun t₁ ht₁ t₂ ht₂ ↦ ?_⟩
    have hstep (s : ℝ) (hs : T ≤ s) : dist (v s) (v T) < ε / 2 := by
      have he := (hsub T s hs).trans_lt (hT T le_rfl)
      rw [← ofReal_norm] at he
      rw [dist_eq_norm]
      exact (ENNReal.ofReal_lt_ofReal_iff (half_pos hε)).mp he
    calc dist (v t₁) (v t₂)
        ≤ dist (v t₁) (v T) + dist (v T) (v t₂) := dist_triangle _ _ _
      _ = dist (v t₁) (v T) + dist (v t₂) (v T) := by rw [dist_comm (v T)]
      _ < ε / 2 + ε / 2 := add_lt_add (hstep t₁ ht₁) (hstep t₂ ht₂)
      _ = ε := add_halves ε
  obtain ⟨vPlus, hvPlus⟩ := cauchySeq_tendsto_of_complete hcauchy
  refine ⟨vPlus, hvPlus, fun t ↦ ?_⟩
  have hle : ‖vPlus - v t‖ₑ ≤ φ t := le_of_tendsto (hvPlus.sub tendsto_const_nhds).eNorm
    ((eventually_ge_atTop t).mono fun s hs ↦ hsub t s hs)
  rwa [eNorm_sub_rev] at hle

/-- **Abstract Strichartz Duhamel scattering with quantitative tail rate**: let $U_0$ be a unitary
strongly continuous group on $L^2(X, \mu)$ whose complex-linear family satisfies dispersive decay of
rate $\sigma > 0$, and let $(q, r)$ be a non-endpoint $\sigma$-admissible pair ($2 < q < \infty$)
with Hölder conjugates $p$ and $r'$. There exists a Strichartz constant $C \ge 0$ (independent of
$t_0$, $F$, and $u$) such that every Duhamel solution $u$ with almost everywhere strongly measurable
forcing $F$ satisfying $\lVert \mathbf{1}_{(t_0, \infty)} F \rVert_{L^p_t L^{r'}_x} < \infty$
scatters forward in $L^2(X, \mu)$ and obeys
$\lVert u(t) - U_0(t) u_+ \rVert_{L^2} \le C \lVert \mathbf{1}_{(t, \infty)} F \rVert_{L^p L^{r'}}$
for every $t \in \mathbb{R}$ (finite for all $t \ge t_0$). -/
theorem exists_enorm_sub_scatteringStateAtTop_le
    {X : Type*} [MeasurableSpace X] {μ : Measure X} {σ : ℝ} {M₀ M₁ : ℝ≥0}
    {U₀ : StronglyContinuousGroup (Lp ℂ 2 μ)} (hU₀ : U₀.IsUnitary)
    (hdisp : TauCeti.HasDispersiveDecay μ σ M₀ M₁ (U₀.toComplexCLM hU₀))
    {p q : ℝ≥0} {r r' : ℝ≥0∞} (hq : 2 < q) (hpq : p.HolderConjugate q) [r'.HolderConjugate r]
    (hadm : TauCeti.IsStrichartzAdmissible σ (q : ℝ≥0∞) r) :
    ∃ C : ℝ≥0, ∀ (t₀ : ℝ) (F u : ℝ → Lp ℂ 2 μ),
      SatisfiesDuhamel U₀ F t₀ u → AEStronglyMeasurable F volume →
      eLpNorm (fun s ↦ (Set.Ioi t₀).indicator (fun τ ↦ eLpNorm (F τ) r' μ) s) p volume ≠ ∞ →
      ScattersAtTop U₀ u ∧ ∀ t : ℝ,
        ‖u t - U₀ t (scatteringStateAtTop U₀ u)‖ₑ ≤
          C * eLpNorm (fun s ↦ (Set.Ioi t).indicator (fun τ ↦ eLpNorm (F τ) r' μ) s) p volume := by
  obtain ⟨C, hC⟩ := hdisp.exists_enorm_intervalIntegral_adjoint_le (r' := r') hq hpq hadm
  refine ⟨C, fun t₀ F u hu hF_meas hF_bound ↦ ?_⟩
  set g : ℝ → ℝ≥0∞ := fun τ ↦ eLpNorm (F τ) r' μ
  set φ : ℝ → ℝ≥0∞ := fun t ↦ (C : ℝ≥0∞) * eLpNorm ((Set.Ioi t).indicator g) p volume
  have hg_meas : AEMeasurable g volume := hF_meas.aemeasurable_eLpNorm_Lp .rfl r'
  have hφ : Tendsto φ atTop (𝓝 0) := by
    simpa only [φ, mul_zero] using ENNReal.Tendsto.const_mul
      (tendsto_eLpNorm_indicator_Ioi_zero (zero_lt_one.trans hpq.lt) hg_meas hF_bound)
      (Or.inr ENNReal.coe_ne_top)
  have hadj (s : ℝ) : ((U₀.toComplexCLM hU₀ s)†) (F s) = U₀ (-s) (F s) :=
    (DFunLike.congr_fun (adjoint_toComplexCLM U₀ hU₀ s) (F s)).trans
      (toComplexCLM_apply U₀ hU₀ (-s) (F s))
  have hsub (t₁ t₂ : ℝ) (ht₁₂ : t₁ ≤ t₂) :
      ‖interactionProfile U₀ u t₂ - interactionProfile U₀ u t₁‖ₑ ≤ φ t₁ := by
    have hu₁ := hu.reanchor t₁
    have hdiff : interactionProfile U₀ u t₂ - interactionProfile U₀ u t₁ =
        ∫ s in t₁..t₂, ((U₀.toComplexCLM hU₀ s)†) (F s) := by
      rw [hu₁.interactionProfile_eq t₂, add_sub_cancel_left]
      exact intervalIntegral.integral_congr fun s _ ↦ (hadj s).symm
    have hint : IntervalIntegrable (fun s ↦ ((U₀.toComplexCLM hU₀ s)†) (F s)) volume t₁ t₂ :=
      (hu₁.intervalIntegrable t₂).congr fun s _ ↦ (hadj s).symm
    have hmono : eLpNorm ((Set.uIoc t₁ t₂).indicator g) p volume ≤
        eLpNorm ((Set.Ioi t₁).indicator g) p volume := by
      refine eLpNorm_mono_eNorm
        (hg_meas.indicator measurableSet_uIoc).aestronglyMeasurable fun s ↦ ?_
      simp only [eNorm_eq_self]
      by_cases hs : s ∈ Set.uIoc t₁ t₂
      · simp [hs, ((Set.uIoc_of_le ht₁₂) ▸ hs).1]
      · simp [hs]
    calc ‖interactionProfile U₀ u t₂ - interactionProfile U₀ u t₁‖ₑ
        = ‖∫ s in t₁..t₂, ((U₀.toComplexCLM hU₀ s)†) (F s)‖ₑ := by rw [hdiff]
      _ ≤ C * eLpNorm ((Set.uIoc t₁ t₂).indicator g) p volume := hC t₁ t₂ F hF_meas hint
      _ ≤ C * eLpNorm ((Set.Ioi t₁).indicator g) p volume := by gcongr
  obtain ⟨uPlus, hv_tend, hv_rate⟩ := exists_tendsto_of_enorm_sub_le_tendsto_zero hφ hsub
  have hscat_to := (scattersToAtTop_iff_tendsto_interactionProfile hU₀.norm_map u uPlus).mpr hv_tend
  refine ⟨hscat_to.scattersAtTop, fun t ↦ ?_⟩
  rw [enorm_sub_orbit_eq_enorm_interactionProfile_sub hU₀.norm_map,
    hscat_to.scatteringStateAtTop_eq hU₀.norm_map]
  exact hv_rate t

/-- **Abstract Strichartz Duhamel scattering**: any Duhamel solution $u$ for a dispersive unitary
group $U_0$ on $L^2(X, \mu)$ whose forcing $F$ has finite dual Strichartz norm on $(t_0, +\infty)$
at a non-endpoint $\sigma$-admissible pair $(q, r)$ ($2 < q < \infty$) scatters forward in
$L^2(X, \mu)$. -/
theorem scattersAtTop_of_satisfiesDuhamel_hasDispersiveDecay
    {X : Type*} [MeasurableSpace X] {μ : Measure X} {σ : ℝ} {M₀ M₁ : ℝ≥0}
    {U₀ : StronglyContinuousGroup (Lp ℂ 2 μ)} (hU₀ : U₀.IsUnitary)
    (hdisp : TauCeti.HasDispersiveDecay μ σ M₀ M₁ (U₀.toComplexCLM hU₀))
    {p q : ℝ≥0} {r r' : ℝ≥0∞} (hq : 2 < q) (hpq : p.HolderConjugate q) [r'.HolderConjugate r]
    (hadm : TauCeti.IsStrichartzAdmissible σ (q : ℝ≥0∞) r)
    {t₀ : ℝ} {F u : ℝ → Lp ℂ 2 μ} (hu : SatisfiesDuhamel U₀ F t₀ u)
    (hF_meas : AEStronglyMeasurable F volume)
    (hF_bound :
      eLpNorm (fun s ↦ (Set.Ioi t₀).indicator (fun τ ↦ eLpNorm (F τ) r' μ) s) p volume ≠ ∞) :
    ScattersAtTop U₀ u := by
  obtain ⟨_, h⟩ :=
    exists_enorm_sub_scatteringStateAtTop_le (r' := r') hU₀ hdisp hq hpq hadm
  exact (h t₀ F u hu hF_meas hF_bound).1

end StrichartzScattering

end TauCeti.Semigroups.StronglyContinuousGroup

/-! ### Multi-dimensional free Schrödinger Strichartz scattering specialization -/

namespace TauCeti

open Semigroups.StronglyContinuousGroup

section SchrodingerDuhamelScattering

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- For every continuous real dispersion symbol $\omega : E \to \mathbb{R}$, the complex-linear
bundle of `phaseGroup E F ω` coincides with `phasePropagator F ω`. -/
@[simp]
theorem toComplexCLM_phaseGroup {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [CompleteSpace F] (ω : C(E, ℝ)) (t : ℝ) :
    (phaseGroup E F ω).toComplexCLM (isUnitary_phaseGroup ω) t = phasePropagator F ω t := by
  ext1 f
  exact (toComplexCLM_apply (phaseGroup E F ω) (isUnitary_phaseGroup ω) t f).trans
    (phaseGroup_apply ω t f)

/-- Dispersive decay of rate $d / 2$ for the complex-linear bundle of the multi-dimensional free
Schrödinger unitary group `phaseGroup E ℂ laplacianSymbol` on a nontrivial $d$-dimensional real
inner product space $E$. -/
theorem hasDispersiveDecay_phaseGroup_laplacianSymbol [Nontrivial E] :
    HasDispersiveDecay (volume : Measure E) ((Module.finrank ℝ E : ℝ) / 2)
      ((4 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ) / 2)).toNNReal 1
      ((phaseGroup E ℂ laplacianSymbol).toComplexCLM (isUnitary_phaseGroup laplacianSymbol)) := by
  have heq : (phaseGroup E ℂ laplacianSymbol).toComplexCLM
      (isUnitary_phaseGroup laplacianSymbol) = schrodingerPropagator ℂ := by
    funext t; rw [toComplexCLM_phaseGroup, schrodingerPropagator_def]
  rw [heq]
  exact hasDispersiveDecay_schrodingerPropagator

/-- **Multi-dimensional free Schrödinger Strichartz scattering with quantitative tail rate**: for
any non-endpoint $(d / 2)$-admissible pair $(q, r)$ ($2 < q < \infty$) with Hölder conjugates $p$
and $r'$, there exists $C \ge 0$ such that every Duhamel solution $u : \mathbb{R} \to L^2(E)$ for
`phaseGroup E ℂ laplacianSymbol` with forcing $F \in L^p((t_0, +\infty); L^{r'}(E))$ scatters
forward in $L^2(E)$ and obeys
$\lVert u(t) - S(t) u_+ \rVert_{L^2} \le C \lVert \mathbf{1}_{(t, \infty)} F \rVert_{L^p L^{r'}}$
for every $t \in \mathbb{R}$ (finite for all $t \ge t_0$). -/
theorem exists_enorm_sub_scatteringStateAtTop_schrodinger_le_of_admissible {p q : ℝ≥0}
    {r r' : ℝ≥0∞} (hq : 2 < q) (hpq : p.HolderConjugate q) [r'.HolderConjugate r]
    (hadm : IsStrichartzAdmissible ((Module.finrank ℝ E : ℝ) / 2) (q : ℝ≥0∞) r) :
    ∃ C : ℝ≥0, ∀ (t₀ : ℝ) (F u : ℝ → Lp ℂ 2 (volume : Measure E)),
      SatisfiesDuhamel (phaseGroup E ℂ laplacianSymbol) F t₀ u →
      AEStronglyMeasurable F volume →
      eLpNorm (fun s ↦ (Set.Ioi t₀).indicator (fun τ ↦ eLpNorm (F τ) r' (volume : Measure E)) s)
        p volume ≠ ∞ →
      ScattersAtTop (phaseGroup E ℂ laplacianSymbol) u ∧ ∀ t : ℝ,
        ‖u t - schrodingerPropagator ℂ t
            (scatteringStateAtTop (phaseGroup E ℂ laplacianSymbol) u)‖ₑ ≤
          C * eLpNorm
            (fun s ↦ (Set.Ioi t).indicator (fun τ ↦ eLpNorm (F τ) r' (volume : Measure E)) s)
            p volume := by
  have hpos : 0 < (Module.finrank ℝ E : ℝ) := by linarith [hadm.sigma_pos]
  have hfin : 0 < Module.finrank ℝ E := by exact_mod_cast hpos
  have : Nontrivial E := Module.nontrivial_of_finrank_pos hfin
  obtain ⟨C, hC⟩ := exists_enorm_sub_scatteringStateAtTop_le
    (isUnitary_phaseGroup laplacianSymbol) (hasDispersiveDecay_phaseGroup_laplacianSymbol (E := E))
    (r' := r') hq hpq hadm
  refine ⟨C, fun t₀ F u hu hF_meas hF_bound ↦ ?_⟩
  obtain ⟨hscat, hrate⟩ := hC t₀ F u hu hF_meas hF_bound
  refine ⟨hscat, fun t ↦ ?_⟩
  rw [schrodingerPropagator_def, ← phaseGroup_apply]
  exact hrate t

/-- **Multi-dimensional free Schrödinger Strichartz scattering**: every Duhamel solution
$u : \mathbb{R} \to L^2(E)$ for `phaseGroup E ℂ laplacianSymbol` whose forcing $F$ has finite dual
Strichartz norm in $L^p((t_0, +\infty); L^{r'}(E))$ at a non-endpoint $(d / 2)$-admissible pair
$(q, r)$ ($2 < q < \infty$) scatters forward in $L^2(E)$. -/
theorem scattersAtTop_schrodinger_of_admissible {p q : ℝ≥0} {r r' : ℝ≥0∞} (hq : 2 < q)
    (hpq : p.HolderConjugate q) [r'.HolderConjugate r]
    (hadm : IsStrichartzAdmissible ((Module.finrank ℝ E : ℝ) / 2) (q : ℝ≥0∞) r)
    {t₀ : ℝ} {F u : ℝ → Lp ℂ 2 (volume : Measure E)}
    (hu : SatisfiesDuhamel (phaseGroup E ℂ laplacianSymbol) F t₀ u)
    (hF_meas : AEStronglyMeasurable F volume)
    (hF_bound : eLpNorm
      (fun s ↦ (Set.Ioi t₀).indicator (fun τ ↦ eLpNorm (F τ) r' (volume : Measure E)) s)
      p volume ≠ ∞) :
    ScattersAtTop (phaseGroup E ℂ laplacianSymbol) u := by
  obtain ⟨_, hC⟩ :=
    exists_enorm_sub_scatteringStateAtTop_schrodinger_le_of_admissible (E := E) (r' := r')
      hq hpq hadm
  exact (hC t₀ F u hu hF_meas hF_bound).1

end SchrodingerDuhamelScattering

end TauCeti

end
