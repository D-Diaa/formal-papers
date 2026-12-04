module

public import PaperLib.AlgebraicGeometry.Arakelov.SupSiuVolume.BernsteinMarkov
public import PaperLib.AlgebraicGeometry.Arakelov.SupSiuVolume.ChartSupAtlas
public import PaperLib.AlgebraicGeometry.Arakelov.SupSiuVolume.DiscMeanValue
public import PaperLib.AlgebraicGeometry.Arakelov.SupSiuVolume.FubiniStudySup
public import PaperLib.AlgebraicGeometry.Arakelov.SupSiuVolume.PolydiscCauchy

/-!
# Subharmonic and Bergman–Gromov $L^2$-to-Supremum Distortion on Tensor Powers

In Arakelov geometry over an arithmetic variety $\mathcal{X} \to \mathrm{Spec}(\mathcal{O}_K)$ of
relative dimension $d$, arithmetic Euler characteristics and small-section counts on global section
spaces $H^0(X, L^{\otimes m})$ are governed at archimedean places by the uniform supremum norm
$\lVert s \rVert_{\sup} = \sup_{x \in X} \lVert s(x) \rVert$, whereas Hodge theory, Bergman kernels,
and determinant-of-cohomology metrics act naturally on the $L^2(\mu)$-norm with respect to a volume
measure $\mu$ on $X(\mathbb{C})$. Following S. Zhang (1995, *J. Amer. Math. Soc.* 8, Lemma 1.6) and
X. Yuan (2008, *Invent. Math.* 173, §2.4 Lemma 2.5), this headline module synthesizes the planar
subharmonic disc mean-value calculus (`DiscMeanValue`), the $n$-dimensional polydisc Bergman–Cauchy
and Gromov shrinking-radius estimates (`PolydiscCauchy`), global Hermitian chart atlases and
Lipschitz Gromov bounds (`ChartSupAtlas`), projective Fubini–Study Bergman kernel attainment
(`FubiniStudySup`), and rank-weighted Bernstein–Markov covolume asymptotics (`BernsteinMarkov`).

## Main declarations

- `planar_psh_le_disc_average`, `planar_holomorphic_shrunk_sup_le`, `planar_twisted_center_le`,
  `planar_twisted_shrunk_disc_le`, `shrunkPolydisc_holomorphic_sup_le`,
  `shrunkPolydisc_mvPolynomial_sup_le`, `shrunkPolydisc_monomial_sup_le`:
  planar plurisubharmonic solid-disc bridges, shrunk-disc twisted bounds, and $n$-dimensional
  shrunk-polydisc holomorphic and polynomial supremum-to-$L^2$ theorems.
- `exists_uniform_oscillation_radius_of_continuousOn`,
  `exists_subexponential_sup_bound_of_continuousOn`,
  `sectionSupSq_le_subexponential_of_continuousOn`, `normSq_le_atlasSupDistortion_sq`,
  `sectionSupSq_le_atlasSupDistortion_sq`, `exists_forall_log_atlasSupDistortion_le`,
  `hasBernsteinMarkovProperty_atlasSupDistortion`, `tendsto_log_atlasSupDistortion_div`,
  `two_sided_continuous_bm_sandwich`, `continuous_norm_two_sided_bm_prob`:
  Zhang–Yuan continuous-metric subexponential Bernstein–Markov theorem (`s.normSq x ≤
  exp(2 m ε + B_ε) * ∫ s.normSq ∂μ`) and two-sided compact-space sandwiches requiring NO Lipschitz
  or smoothness assumption on the Hermitian metric.
- `atlas_sectionLogDistortion_le_pow`, `atlas_sectionLogDistortion_isBigO_linear`,
  `atlas_sectionLogDistortion_isBigO_pow`, `atlas_tendsto_sectionLogDistortion_div_sq`,
  `atlas_tendsto_sectionLogDistortion_div_pow_succ`,
  `atlas_tendsto_totalSpaceLogDistortion_div_pow_succ`, `atlas_tendsto_rescaled_pure_det_iff`,
  `atlas_tendsto_rescaled_euler_iff`, `atlas_limsup_rescaled_volume_eq`:
  $O(m \log m)$ and $O(m^d \log m) = o(m^{d+1})$ determinant/covolume asymptotics and invariance
  of rescaled arithmetic Euler characteristics and arithmetic volumes across Hermitian atlases.
- `pointBergmanAtlas_atlasSupDistortion_eq_one`, `shiftedFubiniStudyProjLineAtlas`,
  `shiftedFubiniStudyChartSection`, `shiftedFubiniStudy_distortion_ratio_eq`,
  `fubiniStudyBergmanChartSection`, `fubiniStudyProjLine_exact_sandwich`,
  `fubiniStudyBergmanChartSection_attains_peak`, `sqrt_add_one_le_atlasSupDistortion_fubiniStudy`,
  `fubiniStudy_covolume_isBigO_linear`, `fubiniStudy_limsup_rescaled_volume_eq`:
  exact point-atlas distortion, Arakelov constant-metric shifts on $\mathbb{P}^1(\mathbb{C})$,
  exact $(m + 1)$ Bergman coherent peak attainment, and $\mathbb{P}^1$ volume transfer.
- `not_forall_fubiniStudyChartSection_le_of_lt`,
  `not_exists_uniform_bound_fubiniStudyProjLineAtlas`,
  `not_exists_unshrunk_disc_sup_bound`, `not_exists_subcritical_polydisc_exponent`,
  `subexpSqrt_strictly_separates_poly_from_bm`, `exponential_distortion_shifts_rescaled_volume`:
  complete sharpness, counterexamples, and strict separation of continuous vs. Lipschitz regimes.
-/

@[expose] public section

open Filter MeasureTheory Metric Set Asymptotics
open scoped ENNReal NNReal Topology

namespace AlgebraicGeometry.Arakelov.SubharmonicSupDistortion

/-! ### Part 1: Planar Subharmonic Bridges and Shrunk-Polydisc Supremum Bounds -/

section PlanarAndPolydiscBridges

/-- **Planar Plurisubharmonic Solid-Disc Mean-Value Bridge.** Every real-valued function `u : ℂ → ℝ`
continuous and plurisubharmonic on an ambient set `U ⊇ Metric.closedBall z₀ r` (`0 < r`) is bounded
at `z₀` by its planar solid-disc average `(π r²)⁻¹ * ∫_{B(z₀, r)} u`. -/
theorem planar_psh_le_disc_average {u : ℂ → ℝ} {U : Set ℂ} {z₀ : ℂ} {r : ℝ} (hr : 0 < r)
    (hU : Metric.closedBall z₀ r ⊆ U) (hu : ContinuousOn u U)
    (hpsh : Complex.IsPlurisubharmonicOn (fun z ↦ (u z : EReal)) U) :
    u z₀ ≤ (Real.pi * r ^ 2)⁻¹ * ∫ w in Metric.ball z₀ r, u w :=
  DiscMeanValue.le_inv_pi_mul_sq_mul_integral_ball_of_isPlurisubharmonicOn_subset hr hU hu hpsh

/-- **Planar Holomorphic Plurisubharmonicity and Shrunk-Disc Supremum Bound.** Every holomorphic
function `g : ℂ → ℂ` on `Metric.ball z₀ r` continuous on its closure has plurisubharmonic squared
modulus on `Metric.ball z₀ r` and satisfies the uniform shrunk-disc supremum bound on
`Metric.closedBall z₀ (r - δ)` for `0 < δ ≤ r`. -/
theorem planar_holomorphic_shrunk_sup_le {g : ℂ → ℂ} {z₀ : ℂ} {r δ : ℝ} (hδ : 0 < δ)
    (hδr : δ ≤ r) (hg : DiffContOnCl ℂ g (Metric.ball z₀ r)) :
    Complex.IsPlurisubharmonicOn (fun z ↦ ((‖g z‖ ^ 2 : ℝ) : EReal)) (Metric.ball z₀ r) ∧
      sSup ((fun z ↦ ‖g z‖ ^ 2) '' Metric.closedBall z₀ (r - δ)) ≤
        (Real.pi * δ ^ 2)⁻¹ * ∫ w in Metric.ball z₀ r, ‖g w‖ ^ 2 :=
  ⟨DiscMeanValue.isPlurisubharmonicOn_norm_sq_of_differentiableOn isOpen_ball hg.differentiableOn,
    DiscMeanValue.sSup_norm_sq_closedBall_sub_le hδ hδr hg⟩

/-- **Planar Twisted Tensor-Power Disc Center Bound.** On `Metric.ball z₀ r` (`0 < r`) with
metric-potential oscillation `|ψ w - ψ z₀| ≤ ω`, the twisted Hermitian pointwise norm squared at
`z₀` is bounded by `exp (2 m ω) / (π r²)` times `hermitianDiscEnergy`. -/
theorem planar_twisted_center_le {g : ℂ → ℂ} {ψ : ℂ → ℝ} {z₀ : ℂ} {r ω : ℝ} (hr : 0 < r)
    (hg : DiffContOnCl ℂ g (Metric.ball z₀ r)) (hψ : ContinuousOn ψ (Metric.ball z₀ r))
    (hosc : ∀ w ∈ Metric.ball z₀ r, |ψ w - ψ z₀| ≤ ω) (m : ℕ) :
    DiscMeanValue.hermitianPointwiseNormSq g ψ m z₀ ≤
      Real.exp (2 * (m : ℝ) * ω) / (Real.pi * r ^ 2) *
        DiscMeanValue.hermitianDiscEnergy g ψ m z₀ r :=
  DiscMeanValue.hermitianPointwiseNormSq_center_le hr hg hψ hosc m

/-- **Planar Shrunk-Disc Twisted Pointwise Bound.** For `0 < δ ≤ r` and `z ∈ closedBall z₀ (r - δ)`
under potential oscillation `|ψ w - ψ z₀| ≤ ω` on `Metric.ball z₀ r`,
`hermitianPointwiseNormSq g ψ m z ≤ exp (4 m ω) / (π δ²) * hermitianDiscEnergy g ψ m z₀ r`. -/
theorem planar_twisted_shrunk_disc_le {g : ℂ → ℂ} {ψ : ℂ → ℝ} {z₀ z : ℂ} {r δ ω : ℝ}
    (hδ : 0 < δ) (hδr : δ ≤ r) (hg : DiffContOnCl ℂ g (Metric.ball z₀ r))
    (hψ : ContinuousOn ψ (Metric.ball z₀ r))
    (hosc : ∀ w ∈ Metric.ball z₀ r, |ψ w - ψ z₀| ≤ ω)
    (hz : z ∈ Metric.closedBall z₀ (r - δ)) (m : ℕ) :
    DiscMeanValue.hermitianPointwiseNormSq g ψ m z ≤
      Real.exp (4 * (m : ℝ) * ω) / (Real.pi * δ ^ 2) *
        DiscMeanValue.hermitianDiscEnergy g ψ m z₀ r := by
  rw [DiscMeanValue.hermitianPointwiseNormSq_apply, DiscMeanValue.hermitianDiscEnergy_def]
  exact DiscMeanValue.norm_sq_mul_exp_le_on_closedBall_sub_of_oscillation hδ hδr hg
    (hψ.aestronglyMeasurable measurableSet_ball) hosc hz m

/-- **Multivariate Shrunk-Polydisc Holomorphic Supremum-to-$L^2$ Theorem.** For every dimension
`n : ℕ`, margin `0 < δ ≤ r₀`, and holomorphic function `f : (Fin n → ℂ) → ℂ` on
`uniformPolydisc 0 r₀` with integrable squared norm,
`sSup_{z ∈ Δ̄(0, r₀ - δ)} ‖f z‖² ≤ (π^n δ^(2n))⁻¹ * ∫_{Δ(0, r₀)} ‖f w‖²`. -/
theorem shrunkPolydisc_holomorphic_sup_le {n : ℕ} {r₀ δ : ℝ} (hδ : 0 < δ) (hδr : δ ≤ r₀)
    {f : (Fin n → ℂ) → ℂ}
    (hf : DifferentiableOn ℂ f (PolydiscCauchy.uniformPolydisc 0 r₀))
    (hint : IntegrableOn (fun w ↦ ‖f w‖ ^ 2) (PolydiscCauchy.uniformPolydisc 0 r₀) volume) :
    sSup ((fun z ↦ ‖f z‖ ^ 2) ''
        PolydiscCauchy.closedPolydisc (0 : Fin n → ℂ) (fun _ ↦ r₀ - δ)) ≤
      (Real.pi ^ n * δ ^ (2 * n))⁻¹ *
        ∫ w in PolydiscCauchy.uniformPolydisc (0 : Fin n → ℂ) r₀, ‖f w‖ ^ 2 := by
  have hz0_mem : (0 : Fin n → ℂ) ∈ PolydiscCauchy.closedPolydisc 0 (fun _ ↦ r₀ - δ) :=
    PolydiscCauchy.center_mem_closedPolydisc (fun _ ↦ sub_nonneg.mpr hδr)
  refine csSup_le ⟨‖f 0‖ ^ 2, mem_image_of_mem _ hz0_mem⟩ ?_
  rintro _ ⟨z₀, hz₀, rfl⟩
  have hsub : PolydiscCauchy.uniformPolydisc z₀ δ ⊆
      PolydiscCauchy.uniformPolydisc (0 : Fin n → ℂ) r₀ := by
    intro w hw
    rw [PolydiscCauchy.mem_uniformPolydisc_iff] at hw ⊢
    rw [PolydiscCauchy.mem_closedPolydisc_iff] at hz₀
    intro j
    have h1 : dist (w j) (z₀ j) < δ := hw j
    have h2 : dist (z₀ j) 0 ≤ r₀ - δ := by simpa only [Pi.zero_apply] using hz₀ j
    have htri : dist (w j) 0 ≤ dist (w j) (z₀ j) + dist (z₀ j) 0 := dist_triangle (w j) (z₀ j) 0
    simp only [Pi.zero_apply]
    linarith
  have hloc := PolydiscCauchy.norm_sq_le_uniformPolydisc_average_of_differentiableOn hδ
    (hf.mono hsub) (hint.mono_set hsub)
  have hmono := setIntegral_mono_set hint (ae_of_all _ fun _ ↦ sq_nonneg _) (Eventually.of_forall
    hsub)
  have hfac_nn : 0 ≤ (Real.pi ^ n * δ ^ (2 * n))⁻¹ :=
    inv_nonneg.mpr (mul_nonneg (pow_nonneg Real.pi_pos.le n) (pow_nonneg hδ.le (2 * n)))
  exact hloc.trans (mul_le_mul_of_nonneg_left hmono hfac_nn)

/-- **Multivariate Shrunk-Polydisc Polynomial Supremum-to-$L^2$ Theorem.** For every dimension
`n : ℕ`, margin `0 < δ ≤ r₀`, and multivariate polynomial `P : MvPolynomial (Fin n) ℂ`,
`sSup_{z ∈ Δ̄(0, r₀ - δ)} ‖P(z)‖² ≤ (π^n δ^(2n))⁻¹ * ∫_{Δ(0, r₀)} ‖P(w)‖²`. -/
theorem shrunkPolydisc_mvPolynomial_sup_le {n : ℕ} {r₀ δ : ℝ} (hδ : 0 < δ) (hδr : δ ≤ r₀)
    (P : MvPolynomial (Fin n) ℂ) :
    sSup ((fun z ↦ ‖MvPolynomial.eval z P‖ ^ 2) ''
        PolydiscCauchy.closedPolydisc (0 : Fin n → ℂ) (fun _ ↦ r₀ - δ)) ≤
      (Real.pi ^ n * δ ^ (2 * n))⁻¹ *
        ∫ w in PolydiscCauchy.uniformPolydisc (0 : Fin n → ℂ) r₀, ‖MvPolynomial.eval w P‖ ^ 2 := by
  have hr₀ : 0 < r₀ := hδ.trans_le hδr
  have hint : IntegrableOn (fun w ↦ ‖MvPolynomial.eval w P‖ ^ 2)
      (PolydiscCauchy.uniformPolydisc (0 : Fin n → ℂ) r₀) volume := by
    rw [PolydiscCauchy.uniformPolydisc_def]
    exact (PolydiscCauchy.isPolydiscSubmean_mvPolynomial P 0
      (fun _ ↦ hr₀)).integrableOn_openPolydisc
  exact shrunkPolydisc_holomorphic_sup_le hδ hδr
    (PolydiscCauchy.differentiable_mvPolynomial_eval P).differentiableOn hint

/-- Specialization of `shrunkPolydisc_mvPolynomial_sup_le` to coordinate monomials
`PolydiscCauchy.polydiscMonomial k`. -/
theorem shrunkPolydisc_monomial_sup_le {n : ℕ} {r₀ δ : ℝ} (hδ : 0 < δ) (hδr : δ ≤ r₀)
    (k : Fin n → ℕ) :
    sSup ((fun z ↦ ‖PolydiscCauchy.polydiscMonomial k z‖ ^ 2) ''
        PolydiscCauchy.closedPolydisc (0 : Fin n → ℂ) (fun _ ↦ r₀ - δ)) ≤
      (Real.pi ^ n * δ ^ (2 * n))⁻¹ *
        ∫ w in PolydiscCauchy.uniformPolydisc (0 : Fin n → ℂ) r₀,
          ‖PolydiscCauchy.polydiscMonomial k w‖ ^ 2 := by
  let P : MvPolynomial (Fin n) ℂ := ∏ j : Fin n, (MvPolynomial.X j) ^ (k j)
  have heval : ∀ z : Fin n → ℂ, MvPolynomial.eval z P = PolydiscCauchy.polydiscMonomial k z := by
    intro z
    rw [PolydiscCauchy.polydiscMonomial_apply]
    simp only [P, map_prod, map_pow, MvPolynomial.eval_X]
  simpa only [heval] using shrunkPolydisc_mvPolynomial_sup_le hδ hδr P

end PlanarAndPolydiscBridges

/-! ### Part 2: Continuous-Metric Zhang–Yuan Subexponential Bernstein–Markov Theorem -/

section ContinuousMetricBernsteinMarkov

private lemma exists_pos_forall_le_of_finite {ι : Type*} [Finite ι] {r_max : ℝ} (hr : 0 < r_max)
    {δ : ι → ℝ} (hδ : ∀ i : ι, 0 < δ i) :
    ∃ r ∈ Set.Ioc 0 r_max, ∀ i : ι, r ≤ δ i := by
  induction ι using Finite.induction_empty_option with
  | of_equiv e ih =>
    obtain ⟨r, hr_mem, hle⟩ := ih (fun a ↦ hδ (e a))
    refine ⟨r, hr_mem, fun b ↦ ?_⟩
    simpa only [Equiv.apply_symm_apply] using hle (e.symm b)
  | h_empty =>
    exact ⟨r_max, ⟨hr, le_rfl⟩, fun i ↦ i.elim⟩
  | h_option ih =>
    obtain ⟨r, ⟨hr0, hrmax⟩, hle⟩ := ih (fun a ↦ hδ (some a))
    refine ⟨min r (δ none), ⟨lt_min hr0 (hδ none), (min_le_left _ _).trans hrmax⟩, ?_⟩
    rintro (_ | a)
    · exact min_le_right r (δ none)
    · exact (min_le_left r (δ none)).trans (hle a)

/-- **Uniform Polydisc Oscillation Modulus on Finite Continuous Atlases.** Under `[Finite ι]` and
`ChartSupAtlas.HasContinuousPotentials A` (continuity of `A.potential i` on
`closedPolydisc 0 (fun _ ↦ A.r₀)` with NO Lipschitz or smoothness hypothesis), for every `ε > 0`
there exists a uniform radius `r_ε ∈ Set.Ioc 0 (A.r₀ / 2)` across ALL `i : ι` and ALL
`z₀ ∈ closedPolydisc 0 (fun _ ↦ A.r₀ / 2)` such that `|A.potential i z - A.potential i z₀| ≤ ε`
for all `z ∈ uniformPolydisc z₀ r_ε`. -/
theorem exists_uniform_oscillation_radius_of_continuousOn {ι X : Type*} [Finite ι]
    [TopologicalSpace X] [MeasurableSpace X] {μ : Measure X} {n : ℕ}
    {A : ChartSupAtlas.HermitianChartAtlas ι X μ n}
    (hCont : ChartSupAtlas.HasContinuousPotentials A) {ε : ℝ} (hε : 0 < ε) :
    ∃ r_ε ∈ Set.Ioc 0 (A.r₀ / 2), ∀ (i : ι),
      ∀ z₀ ∈ PolydiscCauchy.closedPolydisc 0 (fun _ ↦ A.r₀ / 2),
        ∀ z ∈ PolydiscCauchy.uniformPolydisc z₀ r_ε,
          |A.potential i z - A.potential i z₀| ≤ ε := by
  have hCont' := (ChartSupAtlas.hasContinuousPotentials_iff A).mp hCont
  have hK_cpt := PolydiscCauchy.isCompact_closedPolydisc (0 : Fin n → ℂ) (fun _ ↦ A.r₀)
  have hex_i : ∀ i : ι, ∃ δ > 0, ∀ z ∈ PolydiscCauchy.closedPolydisc 0 (fun _ ↦ A.r₀),
      ∀ w ∈ PolydiscCauchy.closedPolydisc 0 (fun _ ↦ A.r₀),
        dist z w < δ → |A.potential i z - A.potential i w| ≤ ε := fun i ↦ by
    have hu := hK_cpt.uniformContinuousOn_of_continuous (hCont' i)
    obtain ⟨δ, hδ, hosc⟩ := Metric.uniformContinuousOn_iff.mp hu ε hε
    refine ⟨δ, hδ, fun z hz w hw hdist ↦ ?_⟩
    have hlt := hosc z hz w hw hdist
    rw [Real.dist_eq] at hlt
    exact hlt.le
  choose δ hδ_pos hδ_osc using hex_i
  obtain ⟨r_ε, ⟨hr_pos, hr_half⟩, hr_le_δ⟩ :=
    exists_pos_forall_le_of_finite A.half_r₀_pos hδ_pos
  refine ⟨r_ε, ⟨hr_pos, hr_half⟩, fun i z₀ hz₀ z hz ↦ ?_⟩
  have hz₀_cl : z₀ ∈ PolydiscCauchy.closedPolydisc 0 (fun _ ↦ A.r₀) :=
    PolydiscCauchy.closedPolydisc_mono (fun _ ↦ (half_lt_self A.hr₀).le) hz₀
  have hz_op : z ∈ PolydiscCauchy.uniformPolydisc 0 A.r₀ :=
    ChartSupAtlas.uniformPolydisc_subset_of_mem_closedPolydisc_half hz₀ hr_half hz
  have hz_cl : z ∈ PolydiscCauchy.closedPolydisc 0 (fun _ ↦ A.r₀) :=
    PolydiscCauchy.openPolydisc_subset_closedPolydisc 0 (fun _ ↦ A.r₀) hz_op
  have hdist_lt : dist z z₀ < δ i := by
    rw [PolydiscCauchy.uniformPolydisc_eq_ball z₀ hr_pos, mem_ball] at hz
    exact hz.trans_le (hr_le_δ i)
  exact hδ_osc i z hz_cl z₀ hz₀_cl hdist_lt

/-- **Zhang–Yuan Continuous-Metric Subexponential Distortion Theorem (Pointwise Form).** For any
finite-chart atlas `[Finite ι]` satisfying ONLY `ChartSupAtlas.HasContinuousPotentials A`, for
every `ε > 0` there exists `B_ε ≥ 0` independent of `m` and `s` such that for all `m : ℕ`, all
`s : ChartSupAtlas.HolomorphicChartSection A m`, and all `x : X`,
`s.normSq x ≤ exp (2 m ε + B_ε) * s.sectionL2Sq`. -/
theorem exists_subexponential_sup_bound_of_continuousOn {ι X : Type*} [Finite ι]
    [TopologicalSpace X] [MeasurableSpace X] {μ : Measure X} {n : ℕ}
    {A : ChartSupAtlas.HermitianChartAtlas ι X μ n}
    (hCont : ChartSupAtlas.HasContinuousPotentials A) {ε : ℝ} (hε : 0 < ε) :
    ∃ B_ε : ℝ, 0 ≤ B_ε ∧ ∀ (m : ℕ) (s : ChartSupAtlas.HolomorphicChartSection A m) (x : X),
      s.normSq x ≤ Real.exp (2 * (m : ℝ) * ε + B_ε) * s.sectionL2Sq := by
  obtain ⟨r_ε, ⟨hr_pos, hr_half⟩, hosc⟩ :=
    exists_uniform_oscillation_radius_of_continuousOn hCont hε
  have hden_pos : 0 < A.cVol * Real.pi ^ n * r_ε ^ (2 * n) :=
    mul_pos (mul_pos A.hcVol (pow_pos Real.pi_pos n)) (pow_pos hr_pos (2 * n))
  let L_ε : ℝ := -Real.log (A.cVol * Real.pi ^ n * r_ε ^ (2 * n))
  let B_ε : ℝ := max 0 L_ε
  refine ⟨B_ε, le_max_left 0 L_ε, fun m s x ↦ ?_⟩
  rcases A.cover_half x with ⟨i, z₀, hz₀, rfl⟩
  have hpt := s.normSq_le_of_local_oscillation i hz₀ hr_pos hr_half (hosc i z₀ hz₀)
  have hexp_le : Real.exp (2 * (m : ℝ) * ε) / (A.cVol * Real.pi ^ n * r_ε ^ (2 * n)) ≤
      Real.exp (2 * (m : ℝ) * ε + B_ε) := by
    have heq : Real.exp (2 * (m : ℝ) * ε) / (A.cVol * Real.pi ^ n * r_ε ^ (2 * n)) =
        Real.exp (2 * (m : ℝ) * ε + L_ε) := by
      dsimp only [L_ε]
      rw [Real.exp_add, Real.exp_neg, Real.exp_log hden_pos, div_eq_mul_inv]
    rw [heq]
    have hL_le : L_ε ≤ B_ε := le_max_right 0 L_ε
    exact Real.exp_le_exp.mpr (by linarith)
  exact hpt.trans (mul_le_mul_of_nonneg_right hexp_le s.sectionL2Sq_nonneg)

/-- Under `[Finite ι]` and `HasContinuousPotentials A`, `Set.range s.normSq` is bounded above. -/
theorem bddAbove_range_normSq_of_continuousOn {ι X : Type*} [Finite ι]
    [TopologicalSpace X] [MeasurableSpace X] {μ : Measure X} {n m : ℕ}
    {A : ChartSupAtlas.HermitianChartAtlas ι X μ n}
    (hCont : ChartSupAtlas.HasContinuousPotentials A)
    (s : ChartSupAtlas.HolomorphicChartSection A m) :
    BddAbove (Set.range s.normSq) := by
  obtain ⟨B, _, hB⟩ := exists_subexponential_sup_bound_of_continuousOn hCont zero_lt_one
  refine ⟨Real.exp (2 * (m : ℝ) * 1 + B) * s.sectionL2Sq, ?_⟩
  rintro _ ⟨x, rfl⟩
  exact hB m s x

/-- **Zhang–Yuan Subexponential Supremum-Squared Theorem.** Under `[Finite ι]` and
`HasContinuousPotentials A`, for every `ε > 0` there exists `B_ε ≥ 0` such that
`s.sectionSupSq ≤ exp (2 m ε + B_ε) * s.sectionL2Sq` for all `m : ℕ` and all `s`. -/
theorem sectionSupSq_le_subexponential_of_continuousOn {ι X : Type*} [Finite ι]
    [TopologicalSpace X] [MeasurableSpace X] {μ : Measure X} {n : ℕ}
    {A : ChartSupAtlas.HermitianChartAtlas ι X μ n}
    (hCont : ChartSupAtlas.HasContinuousPotentials A) {ε : ℝ} (hε : 0 < ε) :
    ∃ B_ε : ℝ, 0 ≤ B_ε ∧ ∀ (m : ℕ) (s : ChartSupAtlas.HolomorphicChartSection A m),
      s.sectionSupSq ≤ Real.exp (2 * (m : ℝ) * ε + B_ε) * s.sectionL2Sq := by
  obtain ⟨B_ε, hB_nn, hpt⟩ := exists_subexponential_sup_bound_of_continuousOn hCont hε
  refine ⟨B_ε, hB_nn, fun m s ↦ ?_⟩
  rw [s.sectionSupSq_apply]
  have hrhs_nn : 0 ≤ Real.exp (2 * (m : ℝ) * ε + B_ε) * s.sectionL2Sq :=
    mul_nonneg (Real.exp_nonneg _) s.sectionL2Sq_nonneg
  by_cases hne : (Set.range s.normSq).Nonempty
  · refine csSup_le hne ?_
    rintro _ ⟨x, rfl⟩
    exact hpt m s x
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty]
    exact hrhs_nn

/-- Under `[Finite ι]` and `HasContinuousPotentials A`, `atlasDistortionRatioSet A m` is bounded
above for every tensor power `m : ℕ`. -/
theorem bddAbove_atlasDistortionRatioSet_of_continuousOn {ι X : Type*} [Finite ι]
    [TopologicalSpace X] [MeasurableSpace X] {μ : Measure X} {n : ℕ}
    {A : ChartSupAtlas.HermitianChartAtlas ι X μ n}
    (hCont : ChartSupAtlas.HasContinuousPotentials A) (m : ℕ) :
    BddAbove (ChartSupAtlas.atlasDistortionRatioSet A m) := by
  obtain ⟨B, hB_nn, hsup⟩ := sectionSupSq_le_subexponential_of_continuousOn hCont zero_lt_one
  refine ⟨Real.exp ((m : ℝ) * 1 + B / 2), ?_⟩
  rintro q hq
  rw [ChartSupAtlas.mem_atlasDistortionRatioSet_iff] at hq
  rcases hq with rfl | ⟨s, hs_pos, rfl⟩
  · exact Real.one_le_exp (by linarith [Nat.cast_nonneg (α := ℝ) m])
  · have hdiv : s.sectionSupSq / s.sectionL2Sq ≤ Real.exp (2 * (m : ℝ) * 1 + B) :=
      (div_le_iff₀ hs_pos).mpr (hsup m s)
    have hexp_sq : Real.exp (2 * (m : ℝ) * 1 + B) = (Real.exp ((m : ℝ) * 1 + B / 2)) ^ 2 := by
      rw [sq, ← Real.exp_add]
      congr 1
      ring
    rw [hexp_sq] at hdiv
    exact (Real.sqrt_le_sqrt hdiv).trans_eq (Real.sqrt_sq (Real.exp_nonneg _))

/-- Under `[Finite ι]` and `HasContinuousPotentials A`, `1 ≤ atlasSupDistortion A m` for all `m`. -/
theorem one_le_atlasSupDistortion_of_continuousOn {ι X : Type*} [Finite ι]
    [TopologicalSpace X] [MeasurableSpace X] {μ : Measure X} {n : ℕ}
    {A : ChartSupAtlas.HermitianChartAtlas ι X μ n}
    (hCont : ChartSupAtlas.HasContinuousPotentials A) (m : ℕ) :
    1 ≤ ChartSupAtlas.atlasSupDistortion A m := by
  rw [ChartSupAtlas.atlasSupDistortion_apply]
  exact le_csSup (bddAbove_atlasDistortionRatioSet_of_continuousOn hCont m)
    (ChartSupAtlas.one_mem_atlasDistortionRatioSet A m)

/-- Strict positivity `0 < atlasSupDistortion A m` under `[Finite ι]` and
`HasContinuousPotentials A`. -/
theorem atlasSupDistortion_pos_of_continuousOn {ι X : Type*} [Finite ι]
    [TopologicalSpace X] [MeasurableSpace X] {μ : Measure X} {n : ℕ}
    {A : ChartSupAtlas.HermitianChartAtlas ι X μ n}
    (hCont : ChartSupAtlas.HasContinuousPotentials A) (m : ℕ) :
    0 < ChartSupAtlas.atlasSupDistortion A m :=
  zero_lt_one.trans_le (one_le_atlasSupDistortion_of_continuousOn hCont m)

/-- Every section `s` over a finite continuous-potential atlas satisfies
`s.sectionSupSq ≤ (atlasSupDistortion A m) ^ 2 * s.sectionL2Sq`. -/
theorem sectionSupSq_le_atlasSupDistortion_sq {ι X : Type*} [Finite ι]
    [TopologicalSpace X] [MeasurableSpace X] {μ : Measure X} {n m : ℕ}
    {A : ChartSupAtlas.HermitianChartAtlas ι X μ n}
    (hCont : ChartSupAtlas.HasContinuousPotentials A)
    (s : ChartSupAtlas.HolomorphicChartSection A m) :
    s.sectionSupSq ≤ (ChartSupAtlas.atlasSupDistortion A m) ^ 2 * s.sectionL2Sq := by
  rcases eq_or_lt_of_le s.sectionL2Sq_nonneg with hl2_zero | hl2_pos
  · obtain ⟨B, _, hsup⟩ := sectionSupSq_le_subexponential_of_continuousOn hCont zero_lt_one
    have hsup_le := hsup m s
    rw [← hl2_zero, mul_zero] at hsup_le ⊢
    by_cases hne : (Set.range s.normSq).Nonempty
    · obtain ⟨_, x, rfl⟩ := hne
      have h0 : 0 ≤ s.sectionSupSq := by
        rw [s.sectionSupSq_apply]
        exact le_trans (s.normSq_nonneg x)
          (le_csSup (bddAbove_range_normSq_of_continuousOn hCont s) ⟨x, rfl⟩)
      exact (le_antisymm hsup_le h0).le
    · rw [s.sectionSupSq_apply, Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty]
  · have hmem : Real.sqrt (s.sectionSupSq / s.sectionL2Sq) ∈
        ChartSupAtlas.atlasDistortionRatioSet A m := by
      rw [ChartSupAtlas.mem_atlasDistortionRatioSet_iff]
      exact Or.inr ⟨s, hl2_pos, rfl⟩
    have hle_D : Real.sqrt (s.sectionSupSq / s.sectionL2Sq) ≤
        ChartSupAtlas.atlasSupDistortion A m := by
      rw [ChartSupAtlas.atlasSupDistortion_apply]
      exact le_csSup (bddAbove_atlasDistortionRatioSet_of_continuousOn hCont m) hmem
    have hsup_nn : 0 ≤ s.sectionSupSq := by
      by_cases hne : (Set.range s.normSq).Nonempty
      · obtain ⟨_, x, rfl⟩ := hne
        rw [s.sectionSupSq_apply]
        exact (s.normSq_nonneg x).trans
          (le_csSup (bddAbove_range_normSq_of_continuousOn hCont s) ⟨x, rfl⟩)
      · rw [s.sectionSupSq_apply, Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty]
    have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hle_D 2
    rw [Real.sq_sqrt (div_nonneg hsup_nn hl2_pos.le), div_le_iff₀ hl2_pos] at hsq
    exact hsq

/-- Pointwise intrinsic distortion bound:
`s.normSq x ≤ (atlasSupDistortion A m) ^ 2 * s.sectionL2Sq` at every `x : X`. -/
theorem normSq_le_atlasSupDistortion_sq {ι X : Type*} [Finite ι]
    [TopologicalSpace X] [MeasurableSpace X] {μ : Measure X} {n m : ℕ}
    {A : ChartSupAtlas.HermitianChartAtlas ι X μ n}
    (hCont : ChartSupAtlas.HasContinuousPotentials A)
    (s : ChartSupAtlas.HolomorphicChartSection A m) (x : X) :
    s.normSq x ≤ (ChartSupAtlas.atlasSupDistortion A m) ^ 2 * s.sectionL2Sq := by
  have hx : s.normSq x ≤ s.sectionSupSq := by
    rw [s.sectionSupSq_apply]
    exact le_csSup (bddAbove_range_normSq_of_continuousOn hCont s) ⟨x, rfl⟩
  exact hx.trans (sectionSupSq_le_atlasSupDistortion_sq hCont s)

/-- Square-root intrinsic distortion inequality:
`sqrt s.sectionSupSq ≤ atlasSupDistortion A m * sqrt s.sectionL2Sq`. -/
theorem sqrt_sectionSupSq_le_atlasSupDistortion {ι X : Type*} [Finite ι]
    [TopologicalSpace X] [MeasurableSpace X] {μ : Measure X} {n m : ℕ}
    {A : ChartSupAtlas.HermitianChartAtlas ι X μ n}
    (hCont : ChartSupAtlas.HasContinuousPotentials A)
    (s : ChartSupAtlas.HolomorphicChartSection A m) :
    Real.sqrt s.sectionSupSq ≤
      ChartSupAtlas.atlasSupDistortion A m * Real.sqrt s.sectionL2Sq := by
  have hsq := sectionSupSq_le_atlasSupDistortion_sq hCont s
  have hD_nn : 0 ≤ ChartSupAtlas.atlasSupDistortion A m :=
    (atlasSupDistortion_pos_of_continuousOn hCont m).le
  calc
    Real.sqrt s.sectionSupSq
      ≤ Real.sqrt ((ChartSupAtlas.atlasSupDistortion A m) ^ 2 * s.sectionL2Sq) :=
        Real.sqrt_le_sqrt hsq
    _ = Real.sqrt ((ChartSupAtlas.atlasSupDistortion A m) ^ 2) * Real.sqrt s.sectionL2Sq :=
        Real.sqrt_mul (sq_nonneg _) s.sectionL2Sq
    _ = ChartSupAtlas.atlasSupDistortion A m * Real.sqrt s.sectionL2Sq := by
        rw [Real.sqrt_sq hD_nn]

/-- **Zhang's $\varepsilon$-Linear Logarithmic Distortion Inequality** (Zhang 1995, Lemma 1.6).
Under `[Finite ι]` and `HasContinuousPotentials A`, for every `ε > 0` there exists `C_ε ≥ 0` such
that `log (atlasSupDistortion A m) ≤ m * ε + C_ε` for all `m : ℕ`. -/
theorem exists_forall_log_atlasSupDistortion_le {ι X : Type*} [Finite ι]
    [TopologicalSpace X] [MeasurableSpace X] {μ : Measure X} {n : ℕ}
    {A : ChartSupAtlas.HermitianChartAtlas ι X μ n}
    (hCont : ChartSupAtlas.HasContinuousPotentials A) {ε : ℝ} (hε : 0 < ε) :
    ∃ C_ε : ℝ, 0 ≤ C_ε ∧ ∀ m : ℕ,
      Real.log (ChartSupAtlas.atlasSupDistortion A m) ≤ (m : ℝ) * ε + C_ε := by
  obtain ⟨B_ε, hB_nn, hsup⟩ := sectionSupSq_le_subexponential_of_continuousOn hCont hε
  refine ⟨B_ε / 2, div_nonneg hB_nn zero_le_two, fun m ↦ ?_⟩
  have hD_pos := atlasSupDistortion_pos_of_continuousOn hCont m
  have hD_le : ChartSupAtlas.atlasSupDistortion A m ≤ Real.exp ((m : ℝ) * ε + B_ε / 2) := by
    rw [ChartSupAtlas.atlasSupDistortion_apply]
    refine csSup_le ⟨1, ChartSupAtlas.one_mem_atlasDistortionRatioSet A m⟩ ?_
    rintro q hq
    rw [ChartSupAtlas.mem_atlasDistortionRatioSet_iff] at hq
    rcases hq with rfl | ⟨s, hs_pos, rfl⟩
    · have hexp_nn : 0 ≤ (m : ℝ) * ε + B_ε / 2 :=
        add_nonneg (mul_nonneg (Nat.cast_nonneg m) hε.le) (div_nonneg hB_nn zero_le_two)
      exact Real.one_le_exp hexp_nn
    · have hdiv : s.sectionSupSq / s.sectionL2Sq ≤ Real.exp (2 * (m : ℝ) * ε + B_ε) :=
        (div_le_iff₀ hs_pos).mpr (hsup m s)
      have hexp_sq : Real.exp (2 * (m : ℝ) * ε + B_ε) =
          (Real.exp ((m : ℝ) * ε + B_ε / 2)) ^ 2 := by
        rw [sq, ← Real.exp_add]
        congr 1
        ring
      rw [hexp_sq] at hdiv
      exact (Real.sqrt_le_sqrt hdiv).trans_eq (Real.sqrt_sq (Real.exp_nonneg _))
  exact (Real.log_le_log hD_pos hD_le).trans_eq (Real.log_exp _)

/-- **Zhang–Yuan Global Bernstein–Markov Theorem for Continuous Hermitian Metrics**
(Zhang 1995, Lemma 1.6; Yuan 2008, §2.4 Lemma 2.5). For every finite-chart `HermitianChartAtlas`
satisfying ONLY `HasContinuousPotentials A`, the intrinsic $L^2$-to-supremum distortion sequence
`atlasSupDistortion A` satisfies `BernsteinMarkov.HasBernsteinMarkovProperty`. -/
theorem hasBernsteinMarkovProperty_atlasSupDistortion {ι X : Type*} [Finite ι]
    [TopologicalSpace X] [MeasurableSpace X] {μ : Measure X} {n : ℕ}
    {A : ChartSupAtlas.HermitianChartAtlas ι X μ n}
    (hCont : ChartSupAtlas.HasContinuousPotentials A) :
    BernsteinMarkov.HasBernsteinMarkovProperty (ChartSupAtlas.atlasSupDistortion A) := by
  refine BernsteinMarkov.hasBernsteinMarkovProperty_of_forall_pos_log_le
    (one_le_atlasSupDistortion_of_continuousOn hCont) fun ε hε ↦ ?_
  obtain ⟨C_ε, _, hle⟩ := exists_forall_log_atlasSupDistortion_le hCont hε
  exact ⟨C_ε, hle⟩

/-- Explicit asymptotic vanishing `log (atlasSupDistortion A m) / m → 0` as `m → ∞` for any
finite continuous-potential atlas. -/
theorem tendsto_log_atlasSupDistortion_div {ι X : Type*} [Finite ι]
    [TopologicalSpace X] [MeasurableSpace X] {μ : Measure X} {n : ℕ}
    {A : ChartSupAtlas.HermitianChartAtlas ι X μ n}
    (hCont : ChartSupAtlas.HasContinuousPotentials A) :
    Tendsto (fun m : ℕ ↦ Real.log (ChartSupAtlas.atlasSupDistortion A m) / (m : ℝ))
      atTop (𝓝 0) :=
  (hasBernsteinMarkovProperty_atlasSupDistortion hCont).tendsto_log_div

/-- **Two-Sided Continuous-Metric Sandwich (Finite Measure).** Under `[Finite ι]`,
`[IsFiniteMeasure μ]`, and `HasContinuousPotentials A` (without Lipschitz hypotheses), every
section `s` satisfies `s.sectionL2Sq ≤ μ(X) * s.sectionSupSq` and
`s.sectionSupSq ≤ (atlasSupDistortion A m)^2 * s.sectionL2Sq`. -/
theorem two_sided_continuous_bm_sandwich {ι X : Type*} [Finite ι] [TopologicalSpace X]
    [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ] {n m : ℕ}
    {A : ChartSupAtlas.HermitianChartAtlas ι X μ n}
    (hCont : ChartSupAtlas.HasContinuousPotentials A)
    (s : ChartSupAtlas.HolomorphicChartSection A m) :
    s.sectionL2Sq ≤ (μ Set.univ).toReal * s.sectionSupSq ∧
      s.sectionSupSq ≤ (ChartSupAtlas.atlasSupDistortion A m) ^ 2 * s.sectionL2Sq :=
  ⟨ChartSupAtlas.sectionL2Sq_le_toReal_univ_mul_sectionSupSq s
      (bddAbove_range_normSq_of_continuousOn hCont s),
    sectionSupSq_le_atlasSupDistortion_sq hCont s⟩

/-- **Two-Sided Continuous-Metric Sandwich (Probability Measure).** When `μ(X) = 1`,
`s.sectionL2Sq ≤ s.sectionSupSq ≤ (atlasSupDistortion A m)^2 * s.sectionL2Sq`. -/
theorem two_sided_continuous_bm_prob {ι X : Type*} [Finite ι] [TopologicalSpace X]
    [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ] {n m : ℕ}
    {A : ChartSupAtlas.HermitianChartAtlas ι X μ n}
    (hCont : ChartSupAtlas.HasContinuousPotentials A)
    (s : ChartSupAtlas.HolomorphicChartSection A m) :
    s.sectionL2Sq ≤ s.sectionSupSq ∧
      s.sectionSupSq ≤ (ChartSupAtlas.atlasSupDistortion A m) ^ 2 * s.sectionL2Sq := by
  simpa [measure_univ] using two_sided_continuous_bm_sandwich hCont s

/-- **Continuous-Map Norm Sandwich for Continuous Hermitian Metrics.** On a compact probability
space `(X, μ)` with `[Finite ι]` and `HasContinuousPotentials A`, if `u : C(X, ℝ)` satisfies
`s.normSq x = (u x) ^ 2` on `X`, then
`BernsteinMarkov.l2Norm μ u ≤ ‖u‖ ≤ atlasSupDistortion A m * BernsteinMarkov.l2Norm μ u`. -/
theorem continuous_norm_two_sided_bm_prob {ι X : Type*} [Finite ι] [TopologicalSpace X]
    [MeasurableSpace X] [CompactSpace X] [OpensMeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {n m : ℕ} {A : ChartSupAtlas.HermitianChartAtlas ι X μ n}
    (hCont : ChartSupAtlas.HasContinuousPotentials A)
    (s : ChartSupAtlas.HolomorphicChartSection A m) (u : C(X, ℝ))
    (hu_eq : ∀ x : X, s.normSq x = (u x) ^ 2) :
    BernsteinMarkov.l2Norm μ u ≤ ‖u‖ ∧
      ‖u‖ ≤ ChartSupAtlas.atlasSupDistortion A m * BernsteinMarkov.l2Norm μ u := by
  refine ⟨BernsteinMarkov.l2Norm_le_norm_of_isProbabilityMeasure μ u, ?_⟩
  have hfun : (fun x : X ↦ ‖u x‖ ^ 2) = s.normSq := funext fun x ↦ by
    rw [Real.norm_eq_abs, sq_abs, hu_eq x]
  have hl2 : BernsteinMarkov.l2Norm μ u = Real.sqrt s.sectionL2Sq := by
    rw [BernsteinMarkov.l2Norm_apply, s.sectionL2Sq_apply, hfun]
  rw [hl2]
  have hrhs_nn : 0 ≤ ChartSupAtlas.atlasSupDistortion A m * Real.sqrt s.sectionL2Sq :=
    mul_nonneg (atlasSupDistortion_pos_of_continuousOn hCont m).le (Real.sqrt_nonneg _)
  rw [ContinuousMap.norm_le u hrhs_nn]
  intro x
  have hx_le : (u x) ^ 2 ≤ s.sectionSupSq := by
    rw [← hu_eq x, s.sectionSupSq_apply]
    exact le_csSup (bddAbove_range_normSq_of_continuousOn hCont s) ⟨x, rfl⟩
  calc
    ‖u x‖ = Real.sqrt ((u x) ^ 2) := by
      rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
    _ ≤ Real.sqrt s.sectionSupSq := Real.sqrt_le_sqrt hx_le
    _ ≤ ChartSupAtlas.atlasSupDistortion A m * Real.sqrt s.sectionL2Sq :=
      sqrt_sectionSupSq_le_atlasSupDistortion hCont s

end ContinuousMetricBernsteinMarkov

/-! ### Part 3: Section-Space Covolume $O(m^d \log m) = o(m^{d+1})$ & Volume Invariance -/

section CovolumeAndVolumeTransfer

variable {ι X : Type*} [TopologicalSpace X] [MeasurableSpace X] {μ : Measure X} {n : ℕ}

/-- Non-negativity of `sectionLogDistortion rk (atlasSupDistortion A) m` for any finite
continuous-potential atlas. -/
theorem atlas_sectionLogDistortion_nonneg_of_continuousOn [Finite ι]
    {A : ChartSupAtlas.HermitianChartAtlas ι X μ n}
    (hCont : ChartSupAtlas.HasContinuousPotentials A) (rk : ℕ → ℕ) (m : ℕ) :
    0 ≤ BernsteinMarkov.sectionLogDistortion rk (ChartSupAtlas.atlasSupDistortion A) m := by
  rw [BernsteinMarkov.sectionLogDistortion_apply]
  exact mul_nonneg (Nat.cast_nonneg _)
    (Real.log_nonneg (one_le_atlasSupDistortion_of_continuousOn hCont m))

/-- Non-negativity of `totalSpaceLogDistortion rk (atlasSupDistortion A) m` for any finite
continuous-potential atlas. -/
theorem atlas_totalSpaceLogDistortion_nonneg_of_continuousOn [Finite ι]
    {A : ChartSupAtlas.HermitianChartAtlas ι X μ n}
    (hCont : ChartSupAtlas.HasContinuousPotentials A) (rk : ℕ → ℕ) (m : ℕ) :
    0 ≤ BernsteinMarkov.totalSpaceLogDistortion rk (ChartSupAtlas.atlasSupDistortion A) m := by
  rw [BernsteinMarkov.totalSpaceLogDistortion_apply]
  refine mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg ?_)
  linarith [one_le_atlasSupDistortion_of_continuousOn hCont m, Real.sqrt_nonneg (rk m : ℝ)]

/-- **Explicit Rank-Weighted Logarithmic Distortion Bound (Lipschitz Metric Regime).** Under
`HasLipschitzPotentials A K` and section-space dimension bound `rk m ≤ M * (m + 1)^d`,
`sectionLogDistortion rk (atlasSupDistortion A) m` is bounded by
`M * (m + 1)^d * (log (gromovAtlasConst A K) + n * log (m + 1))`. -/
theorem atlas_sectionLogDistortion_le_pow {A : ChartSupAtlas.HermitianChartAtlas ι X μ n} {K : ℝ}
    (hLip : ChartSupAtlas.HasLipschitzPotentials A K) {rk : ℕ → ℕ} (d : ℕ) (M : ℝ)
    (hrk : ∀ m : ℕ, (rk m : ℝ) ≤ M * ((m : ℝ) + 1) ^ d) (m : ℕ) :
    BernsteinMarkov.sectionLogDistortion rk (ChartSupAtlas.atlasSupDistortion A) m ≤
      M * ((m : ℝ) + 1) ^ d *
        (Real.log (ChartSupAtlas.gromovAtlasConst A K) + (n : ℝ) * Real.log ((m : ℝ) + 1)) := by
  rw [BernsteinMarkov.sectionLogDistortion_apply]
  exact (ChartSupAtlas.hasPolySupDistortion_atlasSupDistortion hLip).mul_log_le_pow d M hrk m

/-- **Curve ($d = 1$) $O(m \log m)$ Section-Space Distortion Asymptotic.** Under
`HasLipschitzPotentials A K` and linear rank growth `rk m ≤ M * (m + 1)`,
`sectionLogDistortion rk (atlasSupDistortion A) =O[atTop] (fun m ↦ m * log m)`. -/
theorem atlas_sectionLogDistortion_isBigO_linear {A : ChartSupAtlas.HermitianChartAtlas ι X μ n}
    {K : ℝ} (hLip : ChartSupAtlas.HasLipschitzPotentials A K) {rk : ℕ → ℕ} (M : ℝ)
    (hrk : ∀ m : ℕ, (rk m : ℝ) ≤ M * ((m : ℝ) + 1)) :
    (fun m : ℕ ↦ BernsteinMarkov.sectionLogDistortion rk (ChartSupAtlas.atlasSupDistortion A) m)
      =O[atTop] (fun m : ℕ ↦ (m : ℝ) * Real.log (m : ℝ)) := by
  simp_rw [BernsteinMarkov.sectionLogDistortion_apply]
  exact (ChartSupAtlas.hasPolySupDistortion_atlasSupDistortion hLip).isBigO_mul_log_linear M hrk

/-- **General Dimension-$d$ $O(m^d \log m)$ Section-Space Distortion Asymptotic.** Under
`HasLipschitzPotentials A K` and polynomial rank growth `rk m ≤ M * (m + 1)^d`,
`sectionLogDistortion rk (atlasSupDistortion A) =O[atTop] (fun m ↦ m^d * log m)`. -/
theorem atlas_sectionLogDistortion_isBigO_pow {A : ChartSupAtlas.HermitianChartAtlas ι X μ n}
    {K : ℝ} (hLip : ChartSupAtlas.HasLipschitzPotentials A K) {rk : ℕ → ℕ} (d : ℕ) (M : ℝ)
    (hrk : ∀ m : ℕ, (rk m : ℝ) ≤ M * ((m : ℝ) + 1) ^ d) :
    (fun m : ℕ ↦ BernsteinMarkov.sectionLogDistortion rk (ChartSupAtlas.atlasSupDistortion A) m)
      =O[atTop] (fun m : ℕ ↦ (m : ℝ) ^ d * Real.log (m : ℝ)) := by
  simp_rw [BernsteinMarkov.sectionLogDistortion_apply]
  exact (ChartSupAtlas.hasPolySupDistortion_atlasSupDistortion hLip).isBigO_mul_log_pow d M hrk

/-- **Curve ($d = 1$) Continuous-Metric $o(m^2)$ Determinant Distortion Theorem.** Under
`[Finite ι]`, `HasContinuousPotentials A`, and `rk m ≤ M * (m + 1)`,
`sectionLogDistortion rk (atlasSupDistortion A) m / m^2 → 0` as `m → ∞`. -/
theorem atlas_tendsto_sectionLogDistortion_div_sq [Finite ι]
    {A : ChartSupAtlas.HermitianChartAtlas ι X μ n}
    (hCont : ChartSupAtlas.HasContinuousPotentials A) {rk : ℕ → ℕ} (M : ℝ)
    (hrk : ∀ m : ℕ, (rk m : ℝ) ≤ M * ((m : ℝ) + 1)) :
    Tendsto (fun m : ℕ ↦
      BernsteinMarkov.sectionLogDistortion rk (ChartSupAtlas.atlasSupDistortion A) m /
        ((m : ℝ) ^ 2)) atTop (𝓝 0) := by
  simp_rw [BernsteinMarkov.sectionLogDistortion_apply]
  have hrk1 : ∀ m : ℕ, (rk m : ℝ) ≤ M * ((m : ℝ) + 1) ^ 1 := fun m ↦ by
    simpa only [pow_one] using hrk m
  exact (hasBernsteinMarkovProperty_atlasSupDistortion hCont).tendsto_mul_log_div_pow_succ 1 M hrk1

/-- **Continuous-Metric $o(m^{d+1})$ Pure Determinant Distortion Theorem** (Yuan 2008, Lemma 2.5).
Under `[Finite ι]`, `HasContinuousPotentials A`, and `rk m ≤ M * (m + 1)^d`,
`sectionLogDistortion rk (atlasSupDistortion A) m / m^(d + 1) → 0` as `m → ∞`. -/
theorem atlas_tendsto_sectionLogDistortion_div_pow_succ [Finite ι]
    {A : ChartSupAtlas.HermitianChartAtlas ι X μ n}
    (hCont : ChartSupAtlas.HasContinuousPotentials A)
    {rk : ℕ → ℕ} (d : ℕ) (M : ℝ) (hrk : ∀ m : ℕ, (rk m : ℝ) ≤ M * ((m : ℝ) + 1) ^ d) :
    Tendsto (fun m : ℕ ↦
      BernsteinMarkov.sectionLogDistortion rk (ChartSupAtlas.atlasSupDistortion A) m /
        ((m : ℝ) ^ (d + 1))) atTop (𝓝 0) := by
  simp_rw [BernsteinMarkov.sectionLogDistortion_apply]
  exact (hasBernsteinMarkovProperty_atlasSupDistortion hCont).tendsto_mul_log_div_pow_succ d M hrk

/-- **Continuous-Metric $o(m^{d+1})$ Total Ball-Covolume Distortion Theorem.** Under `[Finite ι]`,
`HasContinuousPotentials A`, and `rk m ≤ M * (m + 1)^d`, the full Euclidean-to-supremum ball
covolume distortion `totalSpaceLogDistortion rk (atlasSupDistortion A) m / m^(d + 1)` tends to `0`.
-/
theorem atlas_tendsto_totalSpaceLogDistortion_div_pow_succ [Finite ι]
    {A : ChartSupAtlas.HermitianChartAtlas ι X μ n}
    (hCont : ChartSupAtlas.HasContinuousPotentials A)
    {rk : ℕ → ℕ} (d : ℕ) (M : ℝ) (hrk : ∀ m : ℕ, (rk m : ℝ) ≤ M * ((m : ℝ) + 1) ^ d) :
    Tendsto (fun m : ℕ ↦
      BernsteinMarkov.totalSpaceLogDistortion rk (ChartSupAtlas.atlasSupDistortion A) m /
        ((m : ℝ) ^ (d + 1))) atTop (𝓝 0) :=
  (hasBernsteinMarkovProperty_atlasSupDistortion
    hCont).tendsto_totalSpaceLogDistortion_div_pow_succ d M hrk

/-- **Rescaled Limit Equivalence Under Pure Determinant Distortion.** If `[Finite ι]`,
`HasContinuousPotentials A`, `rk m ≤ M * (m + 1)^d`, and
`|hSup m - hL2 m| ≤ sectionLogDistortion rk (atlasSupDistortion A) m`, then `hSup m / m^(d+1)` and
`hL2 m / m^(d+1)` converge to the exact same limit `L`. -/
theorem atlas_tendsto_rescaled_pure_det_iff [Finite ι]
    {A : ChartSupAtlas.HermitianChartAtlas ι X μ n}
    (hCont : ChartSupAtlas.HasContinuousPotentials A) {rk : ℕ → ℕ} (d : ℕ) (M : ℝ)
    (hrk : ∀ m : ℕ, (rk m : ℝ) ≤ M * ((m : ℝ) + 1) ^ d) {hSup hL2 : ℕ → ℝ}
    (hdiff : ∀ m : ℕ,
      |hSup m - hL2 m| ≤
        BernsteinMarkov.sectionLogDistortion rk (ChartSupAtlas.atlasSupDistortion A) m)
    (L : ℝ) :
    Tendsto (fun m : ℕ ↦ hSup m / ((m : ℝ) ^ (d + 1))) atTop (𝓝 L) ↔
      Tendsto (fun m : ℕ ↦ hL2 m / ((m : ℝ) ^ (d + 1))) atTop (𝓝 L) := by
  have hdiff' : ∀ m : ℕ,
      |hSup m - hL2 m| ≤ (rk m : ℝ) * Real.log (ChartSupAtlas.atlasSupDistortion A m) := by
    intro m
    simpa only [BernsteinMarkov.sectionLogDistortion_apply] using hdiff m
  exact (hasBernsteinMarkovProperty_atlasSupDistortion hCont).tendsto_rescaled_iff d M hrk hdiff' L

/-- **Rescaled Arithmetic Euler-Characteristic Limit Transfer Across Continuous Hermitian Atlases.**
If `[Finite ι]`, `HasContinuousPotentials A`, `rk m ≤ M * (m + 1)^d`, and
`|hSup m - hL2 m| ≤ totalSpaceLogDistortion rk (atlasSupDistortion A) m`, then `hSup m / m^(d+1)`
and `hL2 m / m^(d+1)` converge to the exact same limit `L`. -/
theorem atlas_tendsto_rescaled_euler_iff [Finite ι]
    {A : ChartSupAtlas.HermitianChartAtlas ι X μ n}
    (hCont : ChartSupAtlas.HasContinuousPotentials A) {rk : ℕ → ℕ} (d : ℕ) (M : ℝ)
    (hrk : ∀ m : ℕ, (rk m : ℝ) ≤ M * ((m : ℝ) + 1) ^ d) {hSup hL2 : ℕ → ℝ}
    (hdiff : ∀ m : ℕ,
      |hSup m - hL2 m| ≤
        BernsteinMarkov.totalSpaceLogDistortion rk (ChartSupAtlas.atlasSupDistortion A) m)
    (L : ℝ) :
    Tendsto (fun m : ℕ ↦ hSup m / ((m : ℝ) ^ (d + 1))) atTop (𝓝 L) ↔
      Tendsto (fun m : ℕ ↦ hL2 m / ((m : ℝ) ^ (d + 1))) atTop (𝓝 L) :=
  (hasBernsteinMarkovProperty_atlasSupDistortion
    hCont).tendsto_rescaled_iff_of_totalSpaceLogDistortion d M hrk hdiff L

/-- **Rescaled Arithmetic Volume $\limsup$ Invariance Across Continuous Hermitian Atlases.**
Under `[Finite ι]`, `HasContinuousPotentials A`, `rk m ≤ M * (m + 1)^d`, and
`|hSup m - hL2 m| ≤ totalSpaceLogDistortion rk (atlasSupDistortion A) m`,
`limsup (hSup m / m^(d+1)) = limsup (hL2 m / m^(d+1))`. -/
theorem atlas_limsup_rescaled_volume_eq [Finite ι]
    {A : ChartSupAtlas.HermitianChartAtlas ι X μ n}
    (hCont : ChartSupAtlas.HasContinuousPotentials A) {rk : ℕ → ℕ} (d : ℕ) (M : ℝ)
    (hrk : ∀ m : ℕ, (rk m : ℝ) ≤ M * ((m : ℝ) + 1) ^ d) {hSup hL2 : ℕ → ℝ}
    (hdiff : ∀ m : ℕ,
      |hSup m - hL2 m| ≤
        BernsteinMarkov.totalSpaceLogDistortion rk (ChartSupAtlas.atlasSupDistortion A) m) :
    limsup (fun m : ℕ ↦ hSup m / ((m : ℝ) ^ (d + 1))) atTop =
      limsup (fun m : ℕ ↦ hL2 m / ((m : ℝ) ^ (d + 1))) atTop :=
  (hasBernsteinMarkovProperty_atlasSupDistortion
    hCont).limsup_rescaled_eq_of_totalSpaceLogDistortion d M hrk hdiff

end CovolumeAndVolumeTransfer

/-! ### Part 4: Shifted Fubini–Study Atlases and Exact $(m + 1)$ Bergman Attainment -/

section ShiftedFubiniStudyAndAttainment

/-- Exact zero-dimensional distortion identity: on `pointBergmanAtlas`,
`atlasSupDistortion pointBergmanAtlas m = 1` for every `m : ℕ`. -/
theorem pointBergmanAtlas_atlasSupDistortion_eq_one (m : ℕ) :
    ChartSupAtlas.atlasSupDistortion ChartSupAtlas.pointBergmanAtlas m = 1 := by
  refine le_antisymm ?_
    (one_le_atlasSupDistortion_of_continuousOn
      ChartSupAtlas.hasContinuousPotentials_pointBergmanAtlas m)
  rw [ChartSupAtlas.atlasSupDistortion_apply]
  refine csSup_le ⟨1, ChartSupAtlas.one_mem_atlasDistortionRatioSet _ m⟩ ?_
  rintro q hq
  rw [ChartSupAtlas.mem_atlasDistortionRatioSet_iff] at hq
  rcases hq with rfl | ⟨s, hs_pos, rfl⟩
  · exact le_rfl
  · have hl2 : s.sectionL2Sq = s.normSq () := by
      rw [s.sectionL2Sq_apply, integral_dirac]
    have hsup : s.sectionSupSq = s.normSq () := by
      rw [s.sectionSupSq_apply]
      have hrng : Set.range s.normSq = {s.normSq ()} := by
        ext y
        exact ⟨fun ⟨⟨⟩, hy⟩ ↦ hy.symm, fun hy ↦ ⟨(), hy.symm⟩⟩
      rw [hrng, csSup_singleton]
    have hdiv : s.sectionSupSq / s.sectionL2Sq = 1 := by
      rw [hsup, ← hl2, div_self hs_pos.ne']
    rw [hdiv, Real.sqrt_one]

/-- **Constant-Metric-Shifted Fubini–Study Atlas on $\mathbb{P}^1(\mathbb{C})$** with local
potential `fubiniStudyPotential (z 0) + c` (`c : ℝ`), modeling the Arakelov metric twist
`L ↦ L ⊗ O(0, 2c)`. -/
noncomputable def shiftedFubiniStudyProjLineAtlas (c : ℝ) :
    ChartSupAtlas.HermitianChartAtlas (Fin 2) (ℂ ⊕ Unit) ChartSupAtlas.fubiniStudyProjMeasure 1
    where
  r₀ := 2
  hr₀ := zero_lt_two
  chart := ChartSupAtlas.projLineChart
  potential _ z := FubiniStudySup.fubiniStudyPotential (z 0) + c
  cVol := (25 * Real.pi)⁻¹
  hcVol := by positivity
  cover_half := ChartSupAtlas.projLineChart_cover_half
  integral_chart_le := ChartSupAtlas.projLineChart_integral_le

/-- `@[simp]` outer radius of `shiftedFubiniStudyProjLineAtlas`. -/
@[simp] theorem shiftedFubiniStudyProjLineAtlas_r₀ (c : ℝ) :
    (shiftedFubiniStudyProjLineAtlas c).r₀ = 2 := rfl

/-- `@[simp]` volume constant of `shiftedFubiniStudyProjLineAtlas`. -/
@[simp] theorem shiftedFubiniStudyProjLineAtlas_cVol (c : ℝ) :
    (shiftedFubiniStudyProjLineAtlas c).cVol = (25 * Real.pi)⁻¹ := rfl

/-- `@[simp]` chart map of `shiftedFubiniStudyProjLineAtlas`. -/
@[simp] theorem shiftedFubiniStudyProjLineAtlas_chart (c : ℝ) (i : Fin 2) (z : Fin 1 → ℂ) :
    (shiftedFubiniStudyProjLineAtlas c).chart i z = ChartSupAtlas.projLineChart i z := rfl

/-- `@[simp]` potential evaluation of `shiftedFubiniStudyProjLineAtlas`. -/
@[simp] theorem shiftedFubiniStudyProjLineAtlas_potential (c : ℝ) (i : Fin 2) (z : Fin 1 → ℂ) :
    (shiftedFubiniStudyProjLineAtlas c).potential i z =
      FubiniStudySup.fubiniStudyPotential (z 0) + c := rfl

/-- `shiftedFubiniStudyProjLineAtlas c` has `(1 / 2)`-Lipschitz potentials for every `c : ℝ`. -/
theorem hasLipschitzPotentials_shiftedFubiniStudy (c : ℝ) :
    ChartSupAtlas.HasLipschitzPotentials (shiftedFubiniStudyProjLineAtlas c) (1 / 2) := by
  rw [ChartSupAtlas.hasLipschitzPotentials_iff]
  intro _ z _ w _
  rw [shiftedFubiniStudyProjLineAtlas_potential, shiftedFubiniStudyProjLineAtlas_potential,
    add_sub_add_right_eq_sub]
  exact (FubiniStudySup.abs_fubiniStudyPotential_sub_le (z 0) (w 0)).trans
    (mul_le_mul_of_nonneg_left (dist_le_pi_dist z w 0) (by norm_num))

/-- `shiftedFubiniStudyProjLineAtlas c` has continuous potentials for every `c : ℝ`. -/
theorem hasContinuousPotentials_shiftedFubiniStudy (c : ℝ) :
    ChartSupAtlas.HasContinuousPotentials (shiftedFubiniStudyProjLineAtlas c) := by
  rw [ChartSupAtlas.hasContinuousPotentials_iff]
  intro _
  exact ((FubiniStudySup.continuous_fubiniStudyPotential.comp
    (continuous_apply 0)).add continuous_const).continuousOn

/-- Rescaled polynomial section over `shiftedFubiniStudyProjLineAtlas c` for any `p : Polynomial ℂ`
with `p.natDegree ≤ m`. -/
noncomputable def shiftedFubiniStudyChartSection (c : ℝ) {m : ℕ} (p : Polynomial ℂ)
    (hp : p.natDegree ≤ m) :
    ChartSupAtlas.HolomorphicChartSection (shiftedFubiniStudyProjLineAtlas c) m where
  normSq x := Real.exp (-2 * (m : ℝ) * c) * (ChartSupAtlas.fubiniStudyChartSection p hp).normSq x
  normSq_nonneg x :=
    mul_nonneg (Real.exp_nonneg _) ((ChartSupAtlas.fubiniStudyChartSection p hp).normSq_nonneg x)
  integrable_normSq := (ChartSupAtlas.fubiniStudyChartSection p hp).integrable_normSq.const_mul _
  triv := (ChartSupAtlas.fubiniStudyChartSection p hp).triv
  holomorphic_triv i := by
    rw [shiftedFubiniStudyProjLineAtlas_r₀, ← ChartSupAtlas.fubiniStudyProjLineAtlas_r₀]
    exact (ChartSupAtlas.fubiniStudyChartSection p hp).holomorphic_triv i
  integrableOn_chart i := by
    rw [shiftedFubiniStudyProjLineAtlas_r₀, ← ChartSupAtlas.fubiniStudyProjLineAtlas_r₀]
    have h : IntegrableOn
        (fun z ↦ Real.exp (-2 * (m : ℝ) * c) *
          (ChartSupAtlas.fubiniStudyChartSection p hp).normSq
            (ChartSupAtlas.fubiniStudyProjLineAtlas.chart i z))
        (PolydiscCauchy.uniformPolydisc 0 ChartSupAtlas.fubiniStudyProjLineAtlas.r₀) volume :=
      ((ChartSupAtlas.fubiniStudyChartSection p hp).integrableOn_chart i).const_mul
        (Real.exp (-2 * (m : ℝ) * c))
    refine h.congr_fun (fun z _ ↦ ?_) (PolydiscCauchy.isOpen_uniformPolydisc _ _).measurableSet
    dsimp only
    rw [shiftedFubiniStudyProjLineAtlas_chart, ChartSupAtlas.fubiniStudyProjLineAtlas_chart,
      ChartSupAtlas.fubiniStudyProjLineAtlas_r₀]
  normSq_chart_eq i z hz := by
    rw [shiftedFubiniStudyProjLineAtlas_r₀, ← ChartSupAtlas.fubiniStudyProjLineAtlas_r₀] at hz
    have hbase := (ChartSupAtlas.fubiniStudyChartSection p hp).normSq_chart_eq i z hz
    rw [shiftedFubiniStudyProjLineAtlas_chart, ← ChartSupAtlas.fubiniStudyProjLineAtlas_chart,
      shiftedFubiniStudyProjLineAtlas_potential, hbase,
      ChartSupAtlas.fubiniStudyProjLineAtlas_potential]
    have hexp : -2 * (m : ℝ) * (FubiniStudySup.fubiniStudyPotential (z 0) + c) =
        -2 * (m : ℝ) * c + -2 * (m : ℝ) * FubiniStudySup.fubiniStudyPotential (z 0) := by ring
    rw [hexp, Real.exp_add]
    ring

/-- `@[simp]` `normSq` evaluation of `shiftedFubiniStudyChartSection`. -/
@[simp] theorem shiftedFubiniStudyChartSection_normSq (c : ℝ) {m : ℕ} (p : Polynomial ℂ)
    (hp : p.natDegree ≤ m) (x : ℂ ⊕ Unit) :
    (shiftedFubiniStudyChartSection c p hp).normSq x =
      Real.exp (-2 * (m : ℝ) * c) * (ChartSupAtlas.fubiniStudyChartSection p hp).normSq x := rfl

/-- Exact $L^2$ scaling of `shiftedFubiniStudyChartSection`:
`sectionL2Sq = exp (-2 m c) * FubiniStudySup.fubiniStudyL2Sq m p`. -/
@[simp] theorem shiftedFubiniStudyChartSection_sectionL2Sq (c : ℝ) {m : ℕ} (p : Polynomial ℂ)
    (hp : p.natDegree ≤ m) :
    (shiftedFubiniStudyChartSection c p hp).sectionL2Sq =
      Real.exp (-2 * (m : ℝ) * c) * FubiniStudySup.fubiniStudyL2Sq m p := by
  rw [ChartSupAtlas.HolomorphicChartSection.sectionL2Sq_apply]
  simp_rw [shiftedFubiniStudyChartSection_normSq]
  rw [integral_const_mul, ← ChartSupAtlas.HolomorphicChartSection.sectionL2Sq_apply,
    ChartSupAtlas.fubiniStudyChartSection_sectionL2Sq]

/-- Exact supremum scaling of `shiftedFubiniStudyChartSection`:
`sectionSupSq = exp (-2 m c) * FubiniStudySup.fubiniStudySupSq m p`. -/
@[simp] theorem shiftedFubiniStudyChartSection_sectionSupSq (c : ℝ) {m : ℕ} (p : Polynomial ℂ)
    (hp : p.natDegree ≤ m) :
    (shiftedFubiniStudyChartSection c p hp).sectionSupSq =
      Real.exp (-2 * (m : ℝ) * c) * FubiniStudySup.fubiniStudySupSq m p := by
  let a : ℝ := Real.exp (-2 * (m : ℝ) * c)
  have ha : 0 < a := Real.exp_pos _
  let s₀ := ChartSupAtlas.fubiniStudyChartSection p hp
  let s₁ := shiftedFubiniStudyChartSection c p hp
  have hbdd₀ := bddAbove_range_normSq_of_continuousOn
    ChartSupAtlas.hasContinuousPotentials_fubiniStudyProjLineAtlas s₀
  have hbdd₁ := bddAbove_range_normSq_of_continuousOn
    (hasContinuousPotentials_shiftedFubiniStudy c) s₁
  rw [← ChartSupAtlas.fubiniStudyChartSection_sectionSupSq p hp]
  change s₁.sectionSupSq = a * s₀.sectionSupSq
  refine le_antisymm ?_ ?_
  · rw [s₁.sectionSupSq_apply]
    refine csSup_le ⟨s₁.normSq (Sum.inr ()), ⟨Sum.inr (), rfl⟩⟩ ?_
    rintro _ ⟨x, rfl⟩
    dsimp only [s₁]
    rw [shiftedFubiniStudyChartSection_normSq]
    refine mul_le_mul_of_nonneg_left ?_ ha.le
    rw [s₀.sectionSupSq_apply]
    exact le_csSup hbdd₀ ⟨x, rfl⟩
  · have hle_inv : s₀.sectionSupSq ≤ a⁻¹ * s₁.sectionSupSq := by
      rw [s₀.sectionSupSq_apply]
      refine csSup_le ⟨s₀.normSq (Sum.inr ()), ⟨Sum.inr (), rfl⟩⟩ ?_
      rintro _ ⟨x, rfl⟩
      have hx : a * s₀.normSq x ≤ s₁.sectionSupSq := by
        have hmem : a * s₀.normSq x ∈ Set.range s₁.normSq :=
          ⟨x, shiftedFubiniStudyChartSection_normSq c p hp x⟩
        rw [s₁.sectionSupSq_apply]
        exact le_csSup hbdd₁ hmem
      calc
        s₀.normSq x = a⁻¹ * (a * s₀.normSq x) := by rw [inv_mul_cancel_left₀ ha.ne']
        _ ≤ a⁻¹ * s₁.sectionSupSq := mul_le_mul_of_nonneg_left hx (inv_pos.mpr ha).le
    calc
      a * s₀.sectionSupSq ≤ a * (a⁻¹ * s₁.sectionSupSq) :=
        mul_le_mul_of_nonneg_left hle_inv ha.le
      _ = s₁.sectionSupSq := mul_inv_cancel_left₀ ha.ne' s₁.sectionSupSq

/-- **Metric-Shift Scaling Invariance of Distortion Ratios:** shifting a Hermitian metric potential
by a global constant `c : ℝ` cancels identically in `sectionSupSq / sectionL2Sq`. -/
theorem shiftedFubiniStudy_distortion_ratio_eq (c : ℝ) {m : ℕ} (p : Polynomial ℂ)
    (hp : p.natDegree ≤ m) :
    (shiftedFubiniStudyChartSection c p hp).sectionSupSq /
        (shiftedFubiniStudyChartSection c p hp).sectionL2Sq =
      (ChartSupAtlas.fubiniStudyChartSection p hp).sectionSupSq /
        (ChartSupAtlas.fubiniStudyChartSection p hp).sectionL2Sq := by
  rw [shiftedFubiniStudyChartSection_sectionSupSq, shiftedFubiniStudyChartSection_sectionL2Sq,
    ChartSupAtlas.fubiniStudyChartSection_sectionSupSq,
    ChartSupAtlas.fubiniStudyChartSection_sectionL2Sq,
    mul_div_mul_left _ _ (Real.exp_ne_zero _)]

/-- Global Bergman coherent chart section `(1 + star w * X)^m ∈ H^0(ℙ¹, O(m))` centered at
`w : ℂ`. -/
noncomputable def fubiniStudyBergmanChartSection (m : ℕ) (w : ℂ) :
    ChartSupAtlas.HolomorphicChartSection ChartSupAtlas.fubiniStudyProjLineAtlas m :=
  ChartSupAtlas.fubiniStudyChartSection (FubiniStudySup.bergmanSection m w)
    (FubiniStudySup.natDegree_bergmanSection_le m w)

/-- `@[simp]` unfolding of `fubiniStudyBergmanChartSection`. -/
@[simp] theorem fubiniStudyBergmanChartSection_def (m : ℕ) (w : ℂ) :
    fubiniStudyBergmanChartSection m w =
      ChartSupAtlas.fubiniStudyChartSection (FubiniStudySup.bergmanSection m w)
        (FubiniStudySup.natDegree_bergmanSection_le m w) := rfl

/-- **Exact Two-Sided Bergman–Gromov Sandwich on $\mathbb{P}^1(\mathbb{C})$:** every polynomial
section `s = fubiniStudyChartSection p hp` satisfies
`s.sectionL2Sq ≤ s.sectionSupSq ≤ (m + 1) * s.sectionL2Sq`. -/
theorem fubiniStudyProjLine_exact_sandwich {m : ℕ} (p : Polynomial ℂ) (hp : p.natDegree ≤ m) :
    (ChartSupAtlas.fubiniStudyChartSection p hp).sectionL2Sq ≤
        (ChartSupAtlas.fubiniStudyChartSection p hp).sectionSupSq ∧
      (ChartSupAtlas.fubiniStudyChartSection p hp).sectionSupSq ≤
        ((m : ℝ) + 1) * (ChartSupAtlas.fubiniStudyChartSection p hp).sectionL2Sq := by
  rw [ChartSupAtlas.fubiniStudyChartSection_sectionL2Sq,
    ChartSupAtlas.fubiniStudyChartSection_sectionSupSq]
  exact ⟨FubiniStudySup.fubiniStudyL2Sq_le_fubiniStudySupSq hp,
    FubiniStudySup.fubiniStudySupSq_le_mul_fubiniStudyL2Sq hp⟩

/-- **Exact $(m + 1)$ Bergman Coherent Peak Attainment:** for every `m : ℕ` and `w : ℂ`,
`(fubiniStudyBergmanChartSection m w).sectionSupSq =
  (m + 1) * (fubiniStudyBergmanChartSection m w).sectionL2Sq`. -/
theorem fubiniStudyBergmanChartSection_attains_peak (m : ℕ) (w : ℂ) :
    (fubiniStudyBergmanChartSection m w).sectionSupSq =
      ((m : ℝ) + 1) * (fubiniStudyBergmanChartSection m w).sectionL2Sq := by
  rw [fubiniStudyBergmanChartSection_def, ChartSupAtlas.fubiniStudyChartSection_sectionSupSq,
    ChartSupAtlas.fubiniStudyChartSection_sectionL2Sq]
  exact FubiniStudySup.fubiniStudySupSq_bergmanSection_eq_mul_L2Sq m w

/-- Quantitative lower bound `sqrt (m + 1) ≤ atlasSupDistortion fubiniStudyProjLineAtlas m`
witnessed by `fubiniStudyOneSection m`. -/
theorem sqrt_add_one_le_atlasSupDistortion_fubiniStudy (m : ℕ) :
    Real.sqrt ((m : ℝ) + 1) ≤
      ChartSupAtlas.atlasSupDistortion ChartSupAtlas.fubiniStudyProjLineAtlas m := by
  rw [ChartSupAtlas.atlasSupDistortion_apply]
  exact le_csSup
    (bddAbove_atlasDistortionRatioSet_of_continuousOn
      ChartSupAtlas.hasContinuousPotentials_fubiniStudyProjLineAtlas m)
    (ChartSupAtlas.sqrt_add_one_mem_atlasDistortionRatioSet_fubiniStudy m)

/-- Global polynomial distortion specialization on `fubiniStudyProjLineAtlas`. -/
theorem hasPolySupDistortion_fubiniStudyProjLineAtlas :
    BernsteinMarkov.HasPolySupDistortion
      (ChartSupAtlas.atlasSupDistortion ChartSupAtlas.fubiniStudyProjLineAtlas)
      (ChartSupAtlas.gromovAtlasConst ChartSupAtlas.fubiniStudyProjLineAtlas (1 / 2)) 1 :=
  ChartSupAtlas.hasPolySupDistortion_atlasSupDistortion
    ChartSupAtlas.hasLipschitzPotentials_fubiniStudyProjLineAtlas

/-- Global Bernstein–Markov property specialization on `fubiniStudyProjLineAtlas`. -/
theorem hasBernsteinMarkovProperty_fubiniStudyProjLineAtlas :
    BernsteinMarkov.HasBernsteinMarkovProperty
      (ChartSupAtlas.atlasSupDistortion ChartSupAtlas.fubiniStudyProjLineAtlas) :=
  hasBernsteinMarkovProperty_atlasSupDistortion
    ChartSupAtlas.hasContinuousPotentials_fubiniStudyProjLineAtlas

/-- Global Bernstein–Markov property specialization on `shiftedFubiniStudyProjLineAtlas c`. -/
theorem hasBernsteinMarkovProperty_shiftedFubiniStudy (c : ℝ) :
    BernsteinMarkov.HasBernsteinMarkovProperty
      (ChartSupAtlas.atlasSupDistortion (shiftedFubiniStudyProjLineAtlas c)) :=
  hasBernsteinMarkovProperty_atlasSupDistortion (hasContinuousPotentials_shiftedFubiniStudy c)

/-- **Projective Line $O(m \log m)$ Covolume Distortion Corollary:** for the exact rank
`rk(m) = m + 1` of $H^0(\mathbb{P}^1, \mathcal{O}(m))$,
`sectionLogDistortion (fun m ↦ m + 1) (atlasSupDistortion fubiniStudyProjLineAtlas)` is
`O(m * log m)`. -/
theorem fubiniStudy_covolume_isBigO_linear :
    (fun m : ℕ ↦ BernsteinMarkov.sectionLogDistortion (fun k ↦ k + 1)
      (ChartSupAtlas.atlasSupDistortion ChartSupAtlas.fubiniStudyProjLineAtlas) m) =O[atTop]
      (fun m : ℕ ↦ (m : ℝ) * Real.log (m : ℝ)) := by
  refine atlas_sectionLogDistortion_isBigO_linear
    ChartSupAtlas.hasLipschitzPotentials_fubiniStudyProjLineAtlas 1 fun m ↦ ?_
  push_cast
  linarith

/-- **Projective Line Rescaled Arithmetic Volume Invariance ($d = 1$, $\mathrm{rk}(m) = m + 1$):**
if `|hSup m - hL2 m| ≤ totalSpaceLogDistortion (fun k ↦ k + 1) (atlasSupDistortion A_FS) m`, then
`limsup (hSup m / m^2) = limsup (hL2 m / m^2)`. -/
theorem fubiniStudy_limsup_rescaled_volume_eq {hSup hL2 : ℕ → ℝ}
    (hdiff : ∀ m : ℕ, |hSup m - hL2 m| ≤
      BernsteinMarkov.totalSpaceLogDistortion (fun k ↦ k + 1)
        (ChartSupAtlas.atlasSupDistortion ChartSupAtlas.fubiniStudyProjLineAtlas) m) :
    limsup (fun m : ℕ ↦ hSup m / ((m : ℝ) ^ 2)) atTop =
      limsup (fun m : ℕ ↦ hL2 m / ((m : ℝ) ^ 2)) atTop := by
  refine atlas_limsup_rescaled_volume_eq (d := 1) (M := 1)
    ChartSupAtlas.hasContinuousPotentials_fubiniStudyProjLineAtlas (fun m ↦ ?_) hdiff
  push_cast
  linarith

end ShiftedFubiniStudyAndAttainment

/-! ### Part 5: Sharpness, Necessity Disproofs, and Regime Separation -/

section SharpnessDisproofs

/-- **Sharpness 1a (Optimality of $(m + 1)$ at Fixed Tensor Power $m$):** for every `m : ℕ` and
every sub-optimal constant `C < m + 1`, the bound `s.sectionSupSq ≤ C * s.sectionL2Sq` fails on
`HolomorphicChartSection fubiniStudyProjLineAtlas m`. -/
theorem not_forall_fubiniStudyChartSection_le_of_lt (m : ℕ) {C : ℝ} (hC : C < (m : ℝ) + 1) :
    ¬ ∀ s : ChartSupAtlas.HolomorphicChartSection ChartSupAtlas.fubiniStudyProjLineAtlas m,
        s.sectionSupSq ≤ C * s.sectionL2Sq := by
  intro hall
  refine FubiniStudySup.not_forall_fubiniStudySupSq_le_of_lt m hC fun p hp ↦ ?_
  have hsec := hall (ChartSupAtlas.fubiniStudyChartSection p hp)
  rwa [ChartSupAtlas.fubiniStudyChartSection_sectionSupSq,
    ChartSupAtlas.fubiniStudyChartSection_sectionL2Sq] at hsec

/-- **Sharpness 1b (No Degree-Independent $L^2$-to-Supremum Bound on $\mathbb{P}^1(\mathbb{C})$):**
there exists no constant `C : ℝ` uniform across tensor powers `m : ℕ` such that
`s.sectionSupSq ≤ C * s.sectionL2Sq` holds for all `s : HolomorphicChartSection
fubiniStudyProjLineAtlas m`. -/
theorem not_exists_uniform_bound_fubiniStudyProjLineAtlas :
    ¬ ∃ C : ℝ, ∀ (m : ℕ)
        (s : ChartSupAtlas.HolomorphicChartSection ChartSupAtlas.fubiniStudyProjLineAtlas m),
        s.sectionSupSq ≤ C * s.sectionL2Sq := by
  rintro ⟨C, hC⟩
  obtain ⟨m, hm⟩ := exists_nat_gt C
  exact not_forall_fubiniStudyChartSection_le_of_lt m (by linarith) (hC m)

/-- **Sharpness 2 (Necessity of Half-Radius Core Shrinking):** on the unshrunk open unit disc
`Metric.ball (0 : ℂ) 1`, there is no uniform constant `C : ℝ` bounding interior evaluation
`‖z ^ k‖ ^ 2` by `C * ∫_{B(0, 1)} ‖w ^ k‖ ^ 2` across all degrees `k : ℕ` and `z ∈ B(0, 1)`. -/
theorem not_exists_unshrunk_disc_sup_bound :
    ¬ ∃ C : ℝ, ∀ (k : ℕ), ∀ z ∈ Metric.ball (0 : ℂ) 1,
        ‖z ^ k‖ ^ 2 ≤ C * ∫ w in Metric.ball (0 : ℂ) 1, ‖w ^ k‖ ^ 2 := by
  rintro ⟨C, hC⟩
  obtain ⟨k, z, hz, hgt⟩ := DiscMeanValue.unbounded_interior_evaluation_unitDisc C
  linarith [hC k z hz]

/-- **Sharpness 3 (Sharpness of the Shrinking-Radius Exponent $2n$ on Polydiscs):** for any
subcritical exponent `p < 2 * n`, no constant `C : ℝ` can bound `‖f 0‖ ^ 2` by
`C * r^(-p) * ∫_{Δ(0, r)} ‖f z‖ ^ 2` across `r ∈ (0, 1]` and entire `f : (Fin n → ℂ) → ℂ`. -/
theorem not_exists_subcritical_polydisc_exponent {n p : ℕ} (hp : p < 2 * n) :
    ¬ ∃ C : ℝ, ∀ r ∈ Set.Ioc (0 : ℝ) 1, ∀ f : (Fin n → ℂ) → ℂ, Differentiable ℂ f →
        ‖f 0‖ ^ 2 ≤ C * (r ^ p)⁻¹ *
          ∫ z in PolydiscCauchy.uniformPolydisc (0 : Fin n → ℂ) r, ‖f z‖ ^ 2 :=
  PolydiscCauchy.not_exists_subcritical_radius_exponent hp

/-- **Regime Separation (Subexponential Bernstein–Markov vs. Polynomial Gromov):** the stretched
exponential sequence `subexpSqrtDistortion` (`m ↦ exp (sqrt m)`) satisfies
`HasBernsteinMarkovProperty` yet fails `HasPolySupDistortion C k` for ALL `(C, k)`. -/
theorem subexpSqrt_strictly_separates_poly_from_bm :
    BernsteinMarkov.HasBernsteinMarkovProperty BernsteinMarkov.subexpSqrtDistortion ∧
      ∀ (C : ℝ) (k : ℕ),
        ¬ BernsteinMarkov.HasPolySupDistortion BernsteinMarkov.subexpSqrtDistortion C k :=
  ⟨BernsteinMarkov.hasBernsteinMarkovProperty_subexpSqrt,
    BernsteinMarkov.not_hasPolySupDistortion_subexpSqrt⟩

/-- **Sharpness 4 (Necessity of Subexponential Growth — Exponential Volume Shift):** for `c > 0`,
the exponential distortion sequence `expSupDistortion c` (`m ↦ exp (c m)`) fails
`HasBernsteinMarkovProperty` and shifts the rescaled arithmetic volume limit from `V` to
`V + c ≠ V`. -/
theorem exponential_distortion_shifts_rescaled_volume (c V : ℝ) (hc : 0 < c) (d : ℕ)
    {hSup hL2 : ℕ → ℝ}
    (hshift : ∀ m : ℕ,
      hSup m = hL2 m + ((m : ℝ) + 1) ^ d * Real.log (BernsteinMarkov.expSupDistortion c m))
    (hL2_lim : Tendsto (fun m : ℕ ↦ hL2 m / ((m : ℝ) ^ (d + 1))) atTop (𝓝 V)) :
    ¬ BernsteinMarkov.HasBernsteinMarkovProperty (BernsteinMarkov.expSupDistortion c) ∧
      Tendsto (fun m : ℕ ↦ hSup m / ((m : ℝ) ^ (d + 1))) atTop (𝓝 (V + c)) ∧
      V + c ≠ V := by
  obtain ⟨htend, hne⟩ :=
    BernsteinMarkov.tendsto_rescaled_shifted_expSupDistortion c V hc d hshift hL2_lim
  exact ⟨BernsteinMarkov.not_hasBernsteinMarkovProperty_expSupDistortion c hc, htend, hne⟩

end SharpnessDisproofs

end AlgebraicGeometry.Arakelov.SubharmonicSupDistortion
