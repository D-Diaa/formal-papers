module

public import PaperLib.Probability.ReversibleDiffusion.Basic

/-!
# Lyapunov Explosion Criteria and Space-Time Supermartingale Bounds

Standard Lean axioms Lyapunov and space-time supermartingale toolkit for symmetric divergence-form
diffusions
`IsLocalDivFormDiffusion π a ℱ P X` on `EuclideanSpace ℝ (Fin d)`:

1. **Generator linearity and pre-explosion closed-ball entry**: linearity of `divFormGenerator` on
   $C^2$ observables, time-perturbation closure `IsC12SpaceTimeOn.add_time`, and the pre-explosion
   sphere-entry characterization `IsLocalDivFormDiffusion.entry_lt_explosion_and_mem_sphere` dual
   to `ProbabilityTheory.IsLocalDivFormDiffusion.exit_lt_explosion_and_mem_sphere`.
2. **Khasminskii non-explosion and explosion tests**: global non-explosion under coercive $C^2$
   Lyapunov growth $\mathcal{L} V \le K V$ (`IsLocalDivFormDiffusion.isNonExplosive_of_lyapunov`),
   and upper-bounded mean explosion time $\mathbb{E}_x[\zeta] \le (M - V(x)) / c$ with almost-sure
   finite-time explosion under $\mathcal{L} V \ge c > 0$ and $V \le M$
   (`IsLocalDivFormDiffusion.lintegral_explosionTime_le_of_generator_ge`,
   `IsLocalDivFormDiffusion.ae_explosionTime_lt_top_of_generator_ge`).
3. **Non-explosive space-time supermartingale Fatou inequality and consequences**: Fatou expectation
   bound for nonnegative space-time $C^{1, 2}$ supermartingales $(\partial_t + \mathcal{L}) F \le 0$
   (`IsLocalDivFormDiffusion.lintegral_ofReal_le_of_spacetime_supermartingale`,
   `IsLocalDivFormDiffusion.integral_le_of_spacetime_supermartingale`), linear-growth and
   exponential-decay expectation bounds (`IsLocalDivFormDiffusion.integral_le_linear_growth`,
   `IsLocalDivFormDiffusion.integral_le_exp_decay_add_const`), reciprocal-logarithmic closed-ball
   entry and anti-concentration inequalities
   (`IsLocalDivFormDiffusion.measureReal_closedBallEntryTime_le_of_invLog_lyapunov`,
   `IsLocalDivFormDiffusion.measureReal_norm_ge_of_invLog_lyapunov`), and exponential hitting-time
   tail bounds
   (`IsLocalDivFormDiffusion.measure_lt_closedBallEntryTime_le`,
   `IsLocalDivFormDiffusion.measure_closedBallEntryTime_le_ge`).

## Main declarations (in `PaperLib.ProbabilityTheory`)

* `divFormGenerator_add`, `divFormGenerator_const_mul`, `divFormGenerator_add_const`,
  `IsC12SpaceTimeOn.add_time`.
* `IsLocalDivFormDiffusion.entry_lt_explosion_and_mem_sphere`.
* `IsLocalDivFormDiffusion.isNonExplosive_of_lyapunov`.
* `IsLocalDivFormDiffusion.lintegral_explosionTime_le_of_generator_ge`,
  `IsLocalDivFormDiffusion.ae_explosionTime_lt_top_of_generator_ge`.
* `IsLocalDivFormDiffusion.lintegral_ofReal_le_of_spacetime_supermartingale`,
  `IsLocalDivFormDiffusion.integral_le_of_spacetime_supermartingale`,
  `IsLocalDivFormDiffusion.integral_le_linear_growth`,
  `IsLocalDivFormDiffusion.integral_le_exp_decay_add_const`,
  `IsLocalDivFormDiffusion.measureReal_closedBallEntryTime_le_of_invLog_lyapunov`,
  `IsLocalDivFormDiffusion.measureReal_norm_ge_of_invLog_lyapunov`,
  `IsLocalDivFormDiffusion.measure_lt_closedBallEntryTime_le`,
  `IsLocalDivFormDiffusion.measure_closedBallEntryTime_le_ge`.

## References

* R. Khasminskii, *Stochastic Stability of Differential Equations*, 2nd ed., Springer, 2011.
* S. P. Meyn and R. L. Tweedie, *Markov Chains and Stochastic Stability*, 2nd ed., Cambridge
  University Press, 2009.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace PaperLib.ProbabilityTheory

open _root_.ProbabilityTheory

/-! ### 1. Generator Linearity, Time-Perturbation Regularity, and Pre-Explosion Entry -/

section GeneratorLinearity

variable {d : ℕ}

private lemma eucGrad_add {u v : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)}
    (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x) :
    eucGrad (fun y ↦ u y + v y) x = eucGrad u x + eucGrad v x := by
  apply ext_inner_right ℝ; intro w
  rw [inner_eucGrad]
  change fderiv ℝ (u + v) x w = _
  rw [(hu.hasFDerivAt.add hv.hasFDerivAt).fderiv, add_apply,
    inner_add_left, inner_eucGrad, inner_eucGrad]

private lemma eucGrad_const_mul {u : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (c : ℝ) (hu : DifferentiableAt ℝ u x) :
    eucGrad (fun y ↦ c * u y) x = c • eucGrad u x := by
  apply ext_inner_right ℝ; intro w
  rw [inner_eucGrad, (hu.hasFDerivAt.const_mul c).fderiv, smul_apply, smul_eq_mul,
    inner_smul_left, RCLike.conj_to_real, inner_eucGrad]

private lemma eucHessian_add {u v : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 2 v) (i j : Fin d)
    (x : EuclideanSpace ℝ (Fin d)) :
    eucHessian i j (fun y ↦ u y + v y) x = eucHessian i j u x + eucHessian i j v x := by
  have hpj : eucPartial j (fun y ↦ u y + v y) = fun y ↦ eucPartial j u y + eucPartial j v y := by
    ext y
    exact eucPartial_add j ((hu.contDiffAt (x := y)).differentiableAt (by norm_num))
      ((hv.contDiffAt (x := y)).differentiableAt (by norm_num))
  rw [eucHessian_apply, hpj, eucPartial_add i
    (((contDiff_one_eucPartial hu j).contDiffAt (x := x)).differentiableAt one_ne_zero)
    (((contDiff_one_eucPartial hv j).contDiffAt (x := x)).differentiableAt one_ne_zero),
    ← eucHessian_apply, ← eucHessian_apply]

private lemma eucHessian_const_mul {u : EuclideanSpace ℝ (Fin d) → ℝ}
    (c : ℝ) (hu : ContDiff ℝ 2 u) (i j : Fin d) (x : EuclideanSpace ℝ (Fin d)) :
    eucHessian i j (fun y ↦ c * u y) x = c * eucHessian i j u x := by
  have hpj : eucPartial j (fun y ↦ c * u y) = fun y ↦ c * eucPartial j u y := by
    ext y
    rw [eucPartial_mul j (differentiableAt_const c)
      ((hu.contDiffAt (x := y)).differentiableAt (by norm_num))]
    simp [eucPartial_apply]
  rw [eucHessian_apply, hpj, eucPartial_mul i (differentiableAt_const c)
    (((contDiff_one_eucPartial hu j).contDiffAt (x := x)).differentiableAt one_ne_zero)]
  simp [eucPartial_apply, eucHessian_apply]

private lemma eucLaplacian_add {u v : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 2 v) (x : EuclideanSpace ℝ (Fin d)) :
    eucLaplacian (fun y ↦ u y + v y) x = eucLaplacian u x + eucLaplacian v x := by
  rw [eucLaplacian_apply, eucLaplacian_apply, eucLaplacian_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ eucHessian_add hu hv i i x

private lemma eucLaplacian_const_mul {u : EuclideanSpace ℝ (Fin d) → ℝ}
    (c : ℝ) (hu : ContDiff ℝ 2 u) (x : EuclideanSpace ℝ (Fin d)) :
    eucLaplacian (fun y ↦ c * u y) x = c * eucLaplacian u x := by
  rw [eucLaplacian_apply, eucLaplacian_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ eucHessian_const_mul c hu i i x

/-- Additivity of `divFormGenerator` on $C^2$ observables. -/
theorem divFormGenerator_add (π a : EuclideanSpace ℝ (Fin d) → ℝ)
    {u v : EuclideanSpace ℝ (Fin d) → ℝ} (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 2 v)
    (x : EuclideanSpace ℝ (Fin d)) :
    divFormGenerator π a (fun y ↦ u y + v y) x =
      divFormGenerator π a u x + divFormGenerator π a v x := by
  rw [divFormGenerator_apply, divFormGenerator_apply, divFormGenerator_apply,
    eucGrad_add ((hu.contDiffAt (x := x)).differentiableAt (by norm_num))
      ((hv.contDiffAt (x := x)).differentiableAt (by norm_num)),
    eucLaplacian_add hu hv x, inner_add_right]
  ring

/-- Scalar-multiplication homogeneity of `divFormGenerator` on $C^2$ observables. -/
theorem divFormGenerator_const_mul (π a : EuclideanSpace ℝ (Fin d) → ℝ) (c : ℝ)
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu : ContDiff ℝ 2 u)
    (x : EuclideanSpace ℝ (Fin d)) :
    divFormGenerator π a (fun y ↦ c * u y) x = c * divFormGenerator π a u x := by
  rw [divFormGenerator_apply, divFormGenerator_apply,
    eucGrad_const_mul c ((hu.contDiffAt (x := x)).differentiableAt (by norm_num)),
    eucLaplacian_const_mul c hu x, inner_smul_right]
  ring

/-- Adding a spatial constant leaves `divFormGenerator` unchanged on $C^2$ observables. -/
theorem divFormGenerator_add_const (π a : EuclideanSpace ℝ (Fin d) → ℝ)
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu : ContDiff ℝ 2 u) (c : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    divFormGenerator π a (fun y ↦ u y + c) x = divFormGenerator π a u x := by
  rw [divFormGenerator_add π a hu contDiff_const x, divFormGenerator_const, add_zero]

/-- Adding a $C^1$ purely time-dependent shift $\psi : \mathbb{R} \to \mathbb{R}$ preserves
`IsC12SpaceTimeOn T`. -/
theorem IsC12SpaceTimeOn.add_time {T : ℝ} {F : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hF : IsC12SpaceTimeOn T F) {ψ : ℝ → ℝ} (hψ : ContDiff ℝ 1 ψ) :
    IsC12SpaceTimeOn T (fun t y ↦ F t y + ψ t) := by
  rw [isC12SpaceTimeOn_iff] at hF ⊢
  obtain ⟨hcont, htdiff, htcont, hcd, hp1, hp2⟩ := hF
  have hψ_diff : ∀ t : ℝ, DifferentiableAt ℝ ψ t := fun t ↦
    (hψ.contDiffAt (x := t)).differentiableAt one_ne_zero
  refine ⟨hcont.add ((hψ.continuous.comp continuous_fst).continuousOn),
    fun t ht y ↦ (htdiff t ht y).add (hψ_diff t), ?_,
    fun t ht ↦ (hcd t ht).add contDiff_const, fun i ↦ ?_, fun i j ↦ ?_⟩
  · refine (htcont.add (((hψ.continuous_deriv le_rfl).comp
        continuous_fst).continuousOn)).congr fun q hq ↦ ?_
    exact deriv_add (htdiff q.1 hq.1 q.2) (hψ_diff q.1)
  · refine (hp1 i).congr fun q hq ↦ ?_
    dsimp only
    rw [eucPartial_add i (((hcd q.1 hq.1).contDiffAt (x := q.2)).differentiableAt (by norm_num))
      (differentiableAt_const _)]
    simp [eucPartial_apply]
  · refine (hp2 i j).congr fun q hq ↦ ?_
    dsimp only
    rw [eucHessian_add (hcd q.1 hq.1) contDiff_const i j q.2]
    have h0 : eucHessian i j (fun _ : EuclideanSpace ℝ (Fin d) ↦ ψ q.1) q.2 = 0 := by
      have h1 : eucPartial j (fun _ : EuclideanSpace ℝ (Fin d) ↦ ψ q.1) = fun _ ↦ 0 := by
        ext y; simp [eucPartial_apply]
      simp [eucHessian_apply, h1, eucPartial_apply]
    rw [h0, add_zero]

private lemma norm_euclideanSpace_single (i : Fin d) (c : ℝ) :
    ‖(EuclideanSpace.single i c : EuclideanSpace ℝ (Fin d))‖ = |c| := by
  rw [EuclideanSpace.norm_eq]
  have hsum : ∑ j : Fin d, ‖(EuclideanSpace.single i c : EuclideanSpace ℝ (Fin d)) j‖ ^ 2 =
      |c| ^ 2 := by
    rw [Finset.sum_eq_single i]
    · simp [EuclideanSpace.single]
    · intro j _ hji; simp [EuclideanSpace.single, hji]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  rw [hsum, Real.sqrt_sq (abs_nonneg c)]

end GeneratorLinearity

section EntryAndKhasminskii

variable {d : ℕ} {Ω : Type*} [mΩ : MeasurableSpace Ω]
  {π a : EuclideanSpace ℝ (Fin d) → ℝ}
  {ℱ : Filtration ℝ≥0 mΩ}
  {P : EuclideanSpace ℝ (Fin d) → Measure Ω}
  {X : ℝ → Ω → EuclideanSpace ℝ (Fin d)}

/-- **Pre-explosion closed-ball entry characterization**: starting from $R_0 < \|x\|$, $P_x$-a.s.
1. whenever $\tau_{\bar{B}_{R_0}}(\omega) < \zeta(\omega)$, we have
   $0 < \tau_{\bar{B}_{R_0}}(\omega)$ and $\|X_{\tau_{\bar{B}_{R_0}}(\omega)}(\omega)\| = R_0$;
2. for every $s \ge 0$ with $\mathrm{ofReal}\,s < \tau_{\bar{B}_{R_0}}(\omega)$, we have
   $R_0 < \|X_s(\omega)\|$. -/
theorem IsLocalDivFormDiffusion.entry_lt_explosion_and_mem_sphere
    (h : IsLocalDivFormDiffusion π a ℱ P X) {x : EuclideanSpace ℝ (Fin d)} {R₀ : ℝ}
    (hxR₀ : R₀ < ‖x‖) :
    ∀ᵐ ω ∂P x,
      (closedBallEntryTime X R₀ ω < ballExplosionTime X ω →
        0 < closedBallEntryTime X R₀ ω ∧
        ‖X (closedBallEntryTime X R₀ ω).toReal ω‖ = R₀) ∧
      (∀ s : ℝ, 0 ≤ s → ENNReal.ofReal s < closedBallEntryTime X R₀ ω → R₀ < ‖X s ω‖) := by
  filter_upwards [h.init_ae x, h.continuousOn_preExplosion x] with ω hX0 hcont
  refine ⟨fun hlt_exp ↦ ?_, fun s hs hslt ↦ ?_⟩
  · obtain ⟨t₁, ht₁_nn, ht₁_le, ht₁_lt⟩ :
        ∃ t₁ : ℝ, 0 ≤ t₁ ∧ ‖X t₁ ω‖ ≤ R₀ ∧ ENNReal.ofReal t₁ < ballExplosionTime X ω := by
      rw [closedBallEntryTime_def] at hlt_exp
      obtain ⟨t₁, ht₁⟩ := iInf_lt_iff.mp hlt_exp
      obtain ⟨ht₁_nn, ht₁⟩ := iInf_lt_iff.mp ht₁
      obtain ⟨ht₁_le, ht₁_lt⟩ := iInf_lt_iff.mp ht₁
      exact ⟨t₁, ht₁_nn, ht₁_le, ht₁_lt⟩
    have hc_on : ContinuousOn (fun u ↦ ‖X u ω‖) (Icc 0 t₁) :=
      continuous_norm.comp_continuousOn (hcont t₁ ht₁_nn ht₁_lt)
    let S : Set ℝ := {u ∈ Icc 0 t₁ | ‖X u ω‖ ≤ R₀}
    have hS_ne : S.Nonempty := ⟨t₁, ⟨ht₁_nn, le_rfl⟩, ht₁_le⟩
    have hS_closed : IsClosed S :=
      hc_on.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
    have hS_bdd : BddBelow S := ⟨0, fun u hu ↦ hu.1.1⟩
    set τ₀ : ℝ := sInf S
    have hτ₀_mem : τ₀ ∈ S := hS_closed.csInf_mem hS_ne hS_bdd
    have hτ₀_pos : 0 < τ₀ := by
      rcases eq_or_lt_of_le hτ₀_mem.1.1 with h0 | hpos
      · exfalso; have hle := hτ₀_mem.2; rw [← h0, hX0] at hle; linarith
      · exact hpos
    have hentry_eq : closedBallEntryTime X R₀ ω = ENNReal.ofReal τ₀ := by
      rw [closedBallEntryTime_def]
      refine le_antisymm ?_ ?_
      · exact iInf_le_of_le τ₀ (iInf_le_of_le hτ₀_mem.1.1 (iInf_le_of_le hτ₀_mem.2 le_rfl))
      · refine le_iInf fun t ↦ le_iInf fun ht ↦ le_iInf fun hle ↦ ?_
        by_cases htt₁ : t ≤ t₁
        · exact ENNReal.ofReal_le_ofReal (csInf_le hS_bdd ⟨⟨ht, htt₁⟩, hle⟩)
        · exact ENNReal.ofReal_le_ofReal (hτ₀_mem.1.2.trans (not_le.mp htt₁).le)
    have hgt_before : ∀ u ∈ Ico 0 τ₀, R₀ < ‖X u ω‖ := fun u hu ↦ by
      by_contra hle
      exact hu.2.not_ge (csInf_le hS_bdd ⟨⟨hu.1, hu.2.le.trans hτ₀_mem.1.2⟩, not_lt.mp hle⟩)
    have hnorm_eq : ‖X τ₀ ω‖ = R₀ := by
      refine le_antisymm hτ₀_mem.2 ?_
      have hlim : Tendsto (fun u ↦ ‖X u ω‖) (𝓝[Icc 0 t₁ ∩ Iio τ₀] τ₀) (𝓝 ‖X τ₀ ω‖) :=
        (hc_on τ₀ hτ₀_mem.1).mono inter_subset_left
      have hne_nhds : (𝓝[Icc 0 t₁ ∩ Iio τ₀] τ₀).NeBot := by
        rw [← mem_closure_iff_nhdsWithin_neBot, Metric.mem_closure_iff]
        intro ε hε
        set δ : ℝ := min (τ₀ / 2) (ε / 2)
        have hδ : 0 < δ := lt_min (half_pos hτ₀_pos) (half_pos hε)
        have hδ_le : δ ≤ τ₀ / 2 := min_le_left _ _
        have hτ_le : τ₀ ≤ t₁ := hτ₀_mem.1.2
        refine ⟨τ₀ - δ, ⟨⟨by linarith, by linarith⟩, show τ₀ - δ < τ₀ by linarith⟩, ?_⟩
        rw [Real.dist_eq, show τ₀ - (τ₀ - δ) = δ by ring, abs_of_pos hδ]
        exact (min_le_right _ _).trans_lt (half_lt_self hε)
      refine ge_of_tendsto hlim ?_
      filter_upwards [self_mem_nhdsWithin] with u hu
      exact (hgt_before u ⟨hu.1.1, hu.2⟩).le
    rw [hentry_eq, ENNReal.toReal_ofReal hτ₀_pos.le]
    exact ⟨ENNReal.ofReal_pos.mpr hτ₀_pos, hnorm_eq⟩
  · by_contra hle
    rw [closedBallEntryTime_def] at hslt
    exact hslt.not_ge
      (iInf_le_of_le s (iInf_le_of_le hs (iInf_le_of_le (not_lt.mp hle) le_rfl)))

/-- **Khasminskii non-explosion test**: if $V \in C^2(\mathbb{R}^d)$ satisfies
$V(y) \to \infty$ as $\|y\| \to \infty$ and $\mathcal{L}_{\pi, a} V(y) \le K V(y)$ for all
$y \in \mathbb{R}^d$ with $K > 0$, then the diffusion is non-explosive
(`IsNonExplosiveProcess P (ballExplosionTime X)`). -/
theorem IsLocalDivFormDiffusion.isNonExplosive_of_lyapunov
    (h : IsLocalDivFormDiffusion π a ℱ P X)
    {V : EuclideanSpace ℝ (Fin d) → ℝ} (hV : ContDiff ℝ 2 V)
    (htend : Tendsto V (comap norm atTop) atTop)
    {K : ℝ} (hK : 0 < K)
    (hgen : ∀ y, divFormGenerator π a V y ≤ K * V y) :
    IsNonExplosiveProcess P (ballExplosionTime X) := by
  rw [isNonExplosiveProcess_iff]
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · intro x
    refine Eventually.of_forall fun ω ↦ ?_
    rw [ballExplosionTime_def, eq_top_iff]
    refine le_trans ?_ (le_iSup (fun n : ℕ ↦ ballExitTime X (n : ℝ) ω) 1)
    rw [ballExitTime_def, Nat.cast_one, top_le_iff, iInf_eq_top]
    intro t; rw [iInf_eq_top]; intro _; rw [iInf_eq_top]; intro hge
    have hz : X t ω = 0 := Subsingleton.elim _ _
    rw [hz, norm_zero] at hge
    linarith
  · obtain ⟨R₁, hR₁⟩ := eventually_atTop.mp
      (eventually_comap.mp (htend.eventually_ge_atTop (0 : ℝ)))
    set R₂ : ℝ := max R₁ 1
    obtain ⟨y₀, _, hy₀⟩ := (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) R₂).exists_isMinOn
      ⟨0, mem_closedBall_self (by positivity)⟩ hV.continuous.continuousOn
    set C₀ : ℝ := max (-V y₀) 0
    have hC₀_nn : 0 ≤ C₀ := le_max_right _ _
    let W : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ V y + C₀
    have hW_cd : ContDiff ℝ 2 W := hV.add contDiff_const
    have hW_nn : ∀ y, 0 ≤ W y := fun y ↦ by
      dsimp only [W]
      by_cases hy : ‖y‖ ≤ R₂
      · have hmin : V y₀ ≤ V y := hy₀ (by rwa [mem_closedBall, dist_zero_right])
        have hC : -V y₀ ≤ C₀ := le_max_left _ _
        linarith
      · have hge0 : 0 ≤ V y := hR₁ ‖y‖ ((le_max_left R₁ 1).trans (not_le.mp hy).le) y rfl
        linarith
    have hW_gen : ∀ y, divFormGenerator π a W y ≤ K * W y := fun y ↦ by
      dsimp only [W]
      rw [divFormGenerator_add_const π a hV C₀ y]
      linarith [hgen y, mul_nonneg hK.le hC₀_nn]
    intro x
    have hPx : IsProbabilityMeasure (P x) := h.isProb x
    have hT_zero : ∀ T : ℝ, 0 < T →
        P x {ω | ballExplosionTime X ω ≤ ENNReal.ofReal T} = 0 := by
      intro T hT
      let F : ℝ → EuclideanSpace ℝ (Fin d) → ℝ := fun s y ↦ Real.exp (-K * s) * W y
      have hF_c12 : IsC12SpaceTimeOn T F := IsC12SpaceTimeOn.exp_mul_const_time hW_cd (-K) T
      have hF_drift : ∀ s : ℝ, ∀ y : EuclideanSpace ℝ (Fin d),
          deriv (fun u ↦ F u y) s + divFormGenerator π a (F s) y ≤ 0 := fun s y ↦ by
        have hdt : HasDerivAt (fun u ↦ Real.exp (-K * u) * W y)
            (-K * Real.exp (-K * s) * W y) s := by
          simpa [mul_assoc, mul_comm] using ((hasDerivAt_id s).const_mul (-K)).exp.mul_const (W y)
        rw [hdt.deriv]
        dsimp only [F]
        rw [divFormGenerator_const_mul π a (Real.exp (-K * s)) hW_cd y]
        nlinarith [Real.exp_pos (-K * s), hW_gen y]
      have hbound_n : ∀ n : ℕ, ‖x‖ < (n : ℝ) →
          Real.exp (-K * T) * sInf (W '' Metric.sphere 0 (n : ℝ)) *
            (P x).real {ω | ballExplosionTime X ω ≤ ENNReal.ofReal T} ≤ W x := by
        intro n hn
        have hn_pos : 0 < (n : ℝ) := (norm_nonneg x).trans_lt hn
        have hdyn := h.stopped_dynkin hT (R₀ := -1) (R := (n : ℝ))
          (by linarith [norm_nonneg x]) hn hF_c12
        dsimp only at hdyn
        obtain ⟨hF_int, hI_int, hii, hEq⟩ := hdyn
        let τ : Ω → ℝ := fun ω ↦
          (min (min (ENNReal.ofReal T) (ballExitTime X (n : ℝ) ω))
            (closedBallEntryTime X (-1) ω)).toReal
        have hτ_eq : ∀ ω, τ ω = (min (ENNReal.ofReal T) (ballExitTime X (n : ℝ) ω)).toReal :=
          fun ω ↦ by simp [τ]
        have hτ_nn : ∀ ω, 0 ≤ τ ω := fun _ ↦ ENNReal.toReal_nonneg
        have hdrift_np : ∫ ω, (∫ s in (0 : ℝ)..τ ω,
            (deriv (fun u ↦ F u (X s ω)) s + divFormGenerator π a (F s) (X s ω))) ∂P x ≤ 0 := by
          refine integral_nonpos_of_ae (hii.mono fun ω hω ↦ ?_)
          exact (intervalIntegral.integral_mono_on (hτ_nn ω) hω intervalIntegrable_const
            fun s _ ↦ hF_drift s (X s ω)).trans (by simp)
        have hEF_le : ∫ ω, F (τ ω) (X (τ ω) ω) ∂P x ≤ W x := by
          have hF0 : F 0 x = W x := by simp [F]
          linarith
        let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, hd⟩ (n : ℝ)
        have he₀_norm : ‖e₀‖ = (n : ℝ) := by
          dsimp only [e₀]; rw [norm_euclideanSpace_single, abs_of_pos hn_pos]
        have hsphere_ne : (W '' Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) (n : ℝ)).Nonempty :=
          ⟨W e₀, e₀, by simp [he₀_norm], rfl⟩
        have hsphere_bdd : BddBelow (W '' Metric.sphere 0 (n : ℝ)) := by
          refine ⟨0, ?_⟩; rintro _ ⟨y, _, rfl⟩; exact hW_nn y
        set In : ℝ := sInf (W '' Metric.sphere 0 (n : ℝ))
        have hIn_nn : 0 ≤ In := le_csInf hsphere_ne (by rintro _ ⟨y, _, rfl⟩; exact hW_nn y)
        let An : Set Ω := {ω | ballExitTime X (n : ℝ) ω ≤ ENNReal.ofReal T}
        have hAn_meas : MeasurableSet An :=
          measurableSet_le (h.measurable_exit hn_pos) measurable_const
        have hind_le : ∀ᵐ ω ∂P x,
            An.indicator (fun _ ↦ Real.exp (-K * T) * In) ω ≤ F (τ ω) (X (τ ω) ω) := by
          filter_upwards [h.exit_lt_explosion_and_mem_sphere hn] with ω hω
          by_cases hmem : ω ∈ An
          · rw [indicator_of_mem hmem]
            have hle_T : ballExitTime X (n : ℝ) ω ≤ ENNReal.ofReal T := hmem
            have hfin : ballExitTime X (n : ℝ) ω < ∞ := hle_T.trans_lt ENNReal.ofReal_lt_top
            obtain ⟨_, _, hnorm_eq⟩ := hω.1 hfin
            have hτ_val : τ ω = (ballExitTime X (n : ℝ) ω).toReal := by
              rw [hτ_eq, min_eq_right hle_T]
            have hτ_le_T : τ ω ≤ T := by
              rw [hτ_val]
              exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle_T).trans_eq
                (ENNReal.toReal_ofReal hT.le)
            have hIn_le : In ≤ W (X (τ ω) ω) := by
              rw [hτ_val]
              exact csInf_le hsphere_bdd ⟨X (ballExitTime X (n : ℝ) ω).toReal ω,
                by simp [hnorm_eq], rfl⟩
            have hexp_le : Real.exp (-K * T) ≤ Real.exp (-K * τ ω) :=
              Real.exp_le_exp.mpr (by nlinarith)
            exact mul_le_mul hexp_le hIn_le hIn_nn (Real.exp_pos _).le
          · rw [indicator_of_notMem hmem]
            exact mul_nonneg (Real.exp_pos _).le (hW_nn _)
        have hint_ind : Integrable (An.indicator fun _ ↦ Real.exp (-K * T) * In) (P x) :=
          (integrable_const _).indicator hAn_meas
        have hstep := (integral_mono_ae hint_ind hF_int hind_le).trans hEF_le
        rw [integral_indicator_const _ hAn_meas, smul_eq_mul, mul_comm] at hstep
        have hsub : {ω | ballExplosionTime X ω ≤ ENNReal.ofReal T} ⊆ An := fun ω hω ↦
          (le_iSup (fun k : ℕ ↦ ballExitTime X (k : ℝ) ω) n).trans hω
        have hmeas_le : (P x).real {ω | ballExplosionTime X ω ≤ ENNReal.ofReal T} ≤
            (P x).real An := measureReal_mono hsub
        exact (mul_le_mul_of_nonneg_left hmeas_le
          (mul_nonneg (Real.exp_pos _).le hIn_nn)).trans hstep
      by_contra hne
      have hp_pos : 0 < (P x).real {ω | ballExplosionTime X ω ≤ ENNReal.ofReal T} :=
        ENNReal.toReal_pos hne (measure_ne_top _ _)
      set pT : ℝ := (P x).real {ω | ballExplosionTime X ω ≤ ENNReal.ofReal T}
      set M_target : ℝ := (W x + 1) / (Real.exp (-K * T) * pT)
      obtain ⟨RM, hRM⟩ := eventually_atTop.mp
        (eventually_comap.mp (htend.eventually_ge_atTop M_target))
      obtain ⟨n, hn⟩ := exists_nat_gt (max ‖x‖ RM)
      have hxn : ‖x‖ < (n : ℝ) := (le_max_left ‖x‖ RM).trans_lt hn
      have hRMn : RM < (n : ℝ) := (le_max_right ‖x‖ RM).trans_lt hn
      have hn_pos : 0 < (n : ℝ) := (norm_nonneg x).trans_lt hxn
      let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, hd⟩ (n : ℝ)
      have he₀_norm : ‖e₀‖ = (n : ℝ) := by
        dsimp only [e₀]; rw [norm_euclideanSpace_single, abs_of_pos hn_pos]
      have hsphere_ne : (W '' Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) (n : ℝ)).Nonempty :=
        ⟨W e₀, e₀, by simp [he₀_norm], rfl⟩
      have hIn_ge : M_target ≤ sInf (W '' Metric.sphere 0 (n : ℝ)) := by
        refine le_csInf hsphere_ne ?_
        rintro _ ⟨y, hy, rfl⟩
        have hny : ‖y‖ = (n : ℝ) := by simpa using hy
        have hVy : M_target ≤ V y := hRM (n : ℝ) hRMn.le y hny
        dsimp only [W]; linarith
      have hbd := hbound_n n hxn
      have hgt : W x + 1 ≤ Real.exp (-K * T) * sInf (W '' Metric.sphere 0 (n : ℝ)) * pT := by
        have hden : 0 < Real.exp (-K * T) * pT := mul_pos (Real.exp_pos _) hp_pos
        calc W x + 1
            = Real.exp (-K * T) * M_target * pT := by
              dsimp only [M_target]; field_simp [hden.ne', (Real.exp_pos (-K * T)).ne', hp_pos.ne']
          _ ≤ Real.exp (-K * T) * sInf (W '' Metric.sphere 0 (n : ℝ)) * pT := by
              have hexp_pos : 0 ≤ Real.exp (-K * T) := (Real.exp_pos _).le
              exact mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hIn_ge hexp_pos) hp_pos.le
      linarith
    have hlt_null : P x {ω | ballExplosionTime X ω < ∞} = 0 := by
      have hcov : {ω | ballExplosionTime X ω < ∞} ⊆
          ⋃ m : ℕ, {ω | ballExplosionTime X ω ≤ ENNReal.ofReal ((m : ℝ) + 1)} := by
        intro ω (hω : ballExplosionTime X ω < ∞)
        obtain ⟨m, hm⟩ := exists_nat_gt (ballExplosionTime X ω).toReal
        refine mem_iUnion.mpr ⟨m, ?_⟩
        change ballExplosionTime X ω ≤ ENNReal.ofReal ((m : ℝ) + 1)
        rw [← ENNReal.ofReal_toReal hω.ne]
        exact ENNReal.ofReal_le_ofReal (by linarith)
      exact measure_mono_null hcov (measure_iUnion_null fun m ↦ hT_zero _ (by positivity))
    rw [ae_iff]
    exact measure_mono_null (fun ω hω ↦ lt_top_iff_ne_top.mpr hω) hlt_null

/-- **Khasminskii mean-explosion-time bound**: if $V \in C^2(\mathbb{R}^d)$ satisfies $V \le M$ and
$\mathcal{L}_{\pi, a} V \ge c > 0$ everywhere on $\mathbb{R}^d$, then
$\int^- \zeta\,\mathrm{d}P_x \le \mathrm{ofReal}((M - V(x)) / c)$ for every
$x \in \mathbb{R}^d$. -/
theorem IsLocalDivFormDiffusion.lintegral_explosionTime_le_of_generator_ge
    (h : IsLocalDivFormDiffusion π a ℱ P X)
    {V : EuclideanSpace ℝ (Fin d) → ℝ} (hV : ContDiff ℝ 2 V)
    {M c : ℝ} (hc : 0 < c)
    (hV_le : ∀ y, V y ≤ M)
    (hgen : ∀ y, c ≤ divFormGenerator π a V y)
    (x : EuclideanSpace ℝ (Fin d)) :
    ∫⁻ ω, ballExplosionTime X ω ∂P x ≤ ENNReal.ofReal ((M - V x) / c) := by
  have hPx : IsProbabilityMeasure (P x) := h.isProb x
  have hloc : ∀ (n : ℕ) (t : ℝ), ‖x‖ < (n : ℝ) → 0 < t →
      ∫⁻ ω, min (ENNReal.ofReal t) (ballExitTime X (n : ℝ) ω) ∂P x ≤
        ENNReal.ofReal ((M - V x) / c) := by
    intro n t hn ht
    have hn_pos : 0 < (n : ℝ) := (norm_nonneg x).trans_lt hn
    have hdyn := h.stopped_dynkin ht (R₀ := -1) (R := (n : ℝ))
      (by linarith [norm_nonneg x]) hn (IsC12SpaceTimeOn.const_time hV t)
    dsimp only at hdyn
    obtain ⟨hV_int, hAV_outer, hii, hEq⟩ := hdyn
    let τ : Ω → ℝ := fun ω ↦
      (min (min (ENNReal.ofReal t) (ballExitTime X (n : ℝ) ω))
        (closedBallEntryTime X (-1) ω)).toReal
    have hτ_eq : ∀ ω, τ ω = (min (ENNReal.ofReal t) (ballExitTime X (n : ℝ) ω)).toReal :=
      fun ω ↦ by simp [τ]
    have hτ_nn : ∀ ω, 0 ≤ τ ω := fun _ ↦ ENNReal.toReal_nonneg
    have hτ_le_t : ∀ ω, τ ω ≤ t := fun ω ↦ by
      rw [hτ_eq]
      exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (min_le_left _ _)).trans_eq
        (ENNReal.toReal_ofReal ht.le)
    have hτ_meas : Measurable τ := by
      have heq : τ = fun ω ↦ (min (ENNReal.ofReal t) (ballExitTime X (n : ℝ) ω)).toReal :=
        funext hτ_eq
      rw [heq]
      exact (measurable_const.min (h.measurable_exit hn_pos)).ennreal_toReal
    have hτ_int : Integrable τ (P x) :=
      Integrable.of_bound hτ_meas.aestronglyMeasurable t
        (Eventually.of_forall fun ω ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (hτ_nn ω)]; exact hτ_le_t ω)
    have hM_ge : ∫ ω, V (X (τ ω) ω) ∂P x ≤ M :=
      (integral_mono hV_int (integrable_const M) fun _ ↦ hV_le _).trans (by simp)
    have hpoint : ∀ᵐ ω ∂P x, c * τ ω ≤ ∫ s in (0 : ℝ)..τ ω,
        (deriv (fun _ : ℝ ↦ V (X s ω)) s + divFormGenerator π a V (X s ω)) := by
      filter_upwards [hii] with ω hω
      have hconst : c * τ ω = ∫ _ in (0 : ℝ)..τ ω, c := by
        rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm]
      rw [hconst]
      refine intervalIntegral.integral_mono_on (hτ_nn ω) intervalIntegrable_const hω fun s _ ↦ ?_
      simp only [deriv_const, zero_add]
      exact hgen (X s ω)
    have hint_le : c * ∫ ω, τ ω ∂P x ≤ ∫ ω, (∫ s in (0 : ℝ)..τ ω,
        (deriv (fun _ : ℝ ↦ V (X s ω)) s + divFormGenerator π a V (X s ω))) ∂P x := by
      rw [← integral_const_mul]
      exact integral_mono_ae (hτ_int.const_mul c) hAV_outer hpoint
    have hE_le : ∫ ω, τ ω ∂P x ≤ (M - V x) / c := (le_div_iff₀ hc).mpr (by linarith)
    have hl_eq : ∫⁻ ω, min (ENNReal.ofReal t) (ballExitTime X (n : ℝ) ω) ∂P x =
        ENNReal.ofReal (∫ ω, τ ω ∂P x) := by
      rw [ofReal_integral_eq_lintegral_ofReal hτ_int (Eventually.of_forall hτ_nn)]
      refine lintegral_congr fun ω ↦ ?_
      rw [hτ_eq]
      exact (ENNReal.ofReal_toReal
        (lt_of_le_of_lt (min_le_left _ _) ENNReal.ofReal_lt_top).ne).symm
    rw [hl_eq]
    exact ENNReal.ofReal_le_ofReal hE_le
  have hstep : ∀ k : ℕ,
      ∫⁻ ω, min (ENNReal.ofReal ((k : ℝ) + 1)) (ballExplosionTime X ω) ∂P x ≤
        ENNReal.ofReal ((M - V x) / c) := by
    intro k
    obtain ⟨N, hN⟩ := exists_nat_gt ‖x‖
    have hN_pos : 0 < (N : ℝ) := (norm_nonneg x).trans_lt hN
    let f : ℕ → Ω → ℝ≥0∞ := fun m ω ↦
      min (ENNReal.ofReal ((k : ℝ) + 1)) (ballExitTime X ((m + N : ℕ) : ℝ) ω)
    have hf_meas : ∀ m : ℕ, Measurable (f m) := fun m ↦
      measurable_const.min (h.measurable_exit (by push_cast; positivity))
    have hf_mono : Monotone f := fun _ _ hm ω ↦
      min_le_min_left _ (ballExitTime_mono X (Nat.cast_le.mpr (Nat.add_le_add_right hm N)) ω)
    have hsup_eq : (fun ω ↦ min (ENNReal.ofReal ((k : ℝ) + 1)) (ballExplosionTime X ω)) =
        fun ω ↦ ⨆ m : ℕ, f m ω := by
      ext ω
      rw [ballExplosionTime_def]
      apply le_antisymm
      · change ENNReal.ofReal ((k : ℝ) + 1) ⊓ ⨆ n : ℕ, ballExitTime X (n : ℝ) ω ≤ _
        rw [inf_iSup_eq]
        refine iSup_le fun n ↦ le_iSup_of_le n ?_
        exact min_le_min_left _ (ballExitTime_mono X (Nat.cast_le.mpr (Nat.le_add_right n N)) ω)
      · exact iSup_le fun _ ↦ min_le_min_left _ (le_iSup (fun n : ℕ ↦ ballExitTime X (n : ℝ) ω) _)
    rw [hsup_eq, lintegral_iSup hf_meas hf_mono]
    refine iSup_le fun m ↦ hloc (m + N) ((k : ℝ) + 1) ?_ (by positivity)
    exact lt_of_lt_of_le hN (Nat.cast_le.mpr (Nat.le_add_left N m))
  let g : ℕ → Ω → ℝ≥0∞ := fun k ω ↦ min (ENNReal.ofReal ((k : ℝ) + 1)) (ballExplosionTime X ω)
  have hg_meas : ∀ k : ℕ, Measurable (g k) := fun _ ↦ measurable_const.min h.measurable_explosion
  have hg_mono : Monotone g := fun _ _ hk ω ↦
    min_le_min_right _ (ENNReal.ofReal_le_ofReal (by linarith [Nat.cast_le (α := ℝ).mpr hk]))
  have hsup_g : ballExplosionTime X = fun ω ↦ ⨆ k : ℕ, g k ω := by
    ext ω
    apply le_antisymm
    · by_cases htop : ballExplosionTime X ω = ∞
      · rw [htop, top_le_iff, iSup_eq_top]
        intro b hb
        obtain ⟨k, hk⟩ := exists_nat_gt b.toReal
        refine ⟨k, ?_⟩
        dsimp only [g]
        rw [htop, min_top_right, ← ENNReal.ofReal_toReal hb.ne]
        exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by linarith)
      · obtain ⟨k, hk⟩ := exists_nat_gt (ballExplosionTime X ω).toReal
        refine le_iSup_of_le k (le_min ?_ le_rfl)
        rw [← ENNReal.ofReal_toReal htop]
        exact ENNReal.ofReal_le_ofReal (by linarith)
    · exact iSup_le fun _ ↦ min_le_right _ _
  rw [hsup_g, lintegral_iSup hg_meas hg_mono]
  exact iSup_le hstep

/-- **Khasminskii almost-sure explosion test**: if $V \in C^2(\mathbb{R}^d)$ satisfies $V \le M$
and $\mathcal{L}_{\pi, a} V \ge c > 0$ everywhere on $\mathbb{R}^d$, then
$\zeta < \infty$ $P_x$-almost surely for every $x \in \mathbb{R}^d$. -/
theorem IsLocalDivFormDiffusion.ae_explosionTime_lt_top_of_generator_ge
    (h : IsLocalDivFormDiffusion π a ℱ P X)
    {V : EuclideanSpace ℝ (Fin d) → ℝ} (hV : ContDiff ℝ 2 V)
    {M c : ℝ} (hc : 0 < c)
    (hV_le : ∀ y, V y ≤ M)
    (hgen : ∀ y, c ≤ divFormGenerator π a V y)
    (x : EuclideanSpace ℝ (Fin d)) :
    ∀ᵐ ω ∂P x, ballExplosionTime X ω < ∞ :=
  ae_lt_top h.measurable_explosion
    ((IsLocalDivFormDiffusion.lintegral_explosionTime_le_of_generator_ge
      h hV hc hV_le hgen x).trans_lt ENNReal.ofReal_lt_top).ne

end EntryAndKhasminskii

/-! ### 2. Non-Explosive Space-Time Supermartingale Fatou Bound and Consequences -/

section SpaceTimeSupermartingale

variable {d : ℕ} {Ω : Type*} [mΩ : MeasurableSpace Ω]
  {π a : EuclideanSpace ℝ (Fin d) → ℝ}
  {ℱ : Filtration ℝ≥0 mΩ}
  {P : EuclideanSpace ℝ (Fin d) → Measure Ω}
  {X : ℝ → Ω → EuclideanSpace ℝ (Fin d)}

/-- **Non-explosive space-time supermartingale Fatou inequality (`lintegral` form)**: if the
diffusion is non-explosive and $F \in C^{1, 2}([0, T] \times \mathbb{R}^d)$ satisfies $F \ge 0$ and
$(\partial_t + \mathcal{L}_{\pi, a}) F \le 0$ on $[0, T] \times \mathbb{R}^d$, then
$\int^- \mathrm{ofReal}(F(T, X_T))\,\mathrm{d}P_x \le \mathrm{ofReal}(F(0, x))$. -/
theorem IsLocalDivFormDiffusion.lintegral_ofReal_le_of_spacetime_supermartingale
    (h : IsLocalDivFormDiffusion π a ℱ P X)
    (hnonexp : IsNonExplosiveProcess P (ballExplosionTime X))
    {T : ℝ} (hT : 0 < T)
    {F : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} (hF : IsC12SpaceTimeOn T F)
    (hF_nn : ∀ s ∈ Icc 0 T, ∀ y, 0 ≤ F s y)
    (hF_drift : ∀ s ∈ Icc 0 T, ∀ y,
      deriv (fun u ↦ F u y) s + divFormGenerator π a (F s) y ≤ 0)
    (x : EuclideanSpace ℝ (Fin d)) :
    ∫⁻ ω, ENNReal.ofReal (F T (X T ω)) ∂P x ≤ ENNReal.ofReal (F 0 x) := by
  have hPx : IsProbabilityMeasure (P x) := h.isProb x
  obtain ⟨N, hN⟩ := exists_nat_gt ‖x‖
  let τ : ℕ → Ω → ℝ := fun m ω ↦
    (min (min (ENNReal.ofReal T) (ballExitTime X ((m + N : ℕ) : ℝ) ω))
      (closedBallEntryTime X (-1) ω)).toReal
  have hτ_eq : ∀ m ω,
      τ m ω = (min (ENNReal.ofReal T) (ballExitTime X ((m + N : ℕ) : ℝ) ω)).toReal :=
    fun m ω ↦ by simp [τ]
  have hτ_mem : ∀ m ω, τ m ω ∈ Icc 0 T := fun m ω ↦ by
    refine ⟨ENNReal.toReal_nonneg, ?_⟩
    rw [hτ_eq]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (min_le_left _ _)).trans_eq
      (ENNReal.toReal_ofReal hT.le)
  have hx_lt : ∀ m : ℕ, ‖x‖ < ((m + N : ℕ) : ℝ) := fun m ↦
    hN.trans_le (Nat.cast_le.mpr (Nat.le_add_left N m))
  have hstep : ∀ m : ℕ,
      AEMeasurable (fun ω ↦ ENNReal.ofReal (F (τ m ω) (X (τ m ω) ω))) (P x) ∧
      ∫⁻ ω, ENNReal.ofReal (F (τ m ω) (X (τ m ω) ω)) ∂P x ≤ ENNReal.ofReal (F 0 x) := by
    intro m
    have hdyn := h.stopped_dynkin hT (R₀ := -1) (R := ((m + N : ℕ) : ℝ))
      (by linarith [norm_nonneg x]) (hx_lt m) hF
    dsimp only at hdyn
    obtain ⟨hF_int, hI_int, hii, hEq⟩ := hdyn
    have hdrift_np : ∫ ω, (∫ s in (0 : ℝ)..τ m ω,
        (deriv (fun u ↦ F u (X s ω)) s + divFormGenerator π a (F s) (X s ω))) ∂P x ≤ 0 := by
      refine integral_nonpos_of_ae (hii.mono fun ω hω ↦ ?_)
      have hτ_Icc := hτ_mem m ω
      refine (intervalIntegral.integral_mono_on hτ_Icc.1 hω intervalIntegrable_const
        fun s hs ↦ hF_drift s ⟨hs.1, hs.2.trans hτ_Icc.2⟩ (X s ω)).trans (by simp)
    have hEF_le : ∫ ω, F (τ m ω) (X (τ m ω) ω) ∂P x ≤ F 0 x := by linarith
    have hnn_m : ∀ ω, 0 ≤ F (τ m ω) (X (τ m ω) ω) :=
      fun ω ↦ hF_nn (τ m ω) (hτ_mem m ω) (X (τ m ω) ω)
    refine ⟨ENNReal.measurable_ofReal.comp_aemeasurable hF_int.aemeasurable, ?_⟩
    rw [← ofReal_integral_eq_lintegral_ofReal hF_int (Eventually.of_forall hnn_m)]
    exact ENNReal.ofReal_le_ofReal hEF_le
  let g : ℕ → Ω → ℝ≥0∞ := fun m ω ↦ ENNReal.ofReal (F (τ m ω) (X (τ m ω) ω))
  have hae_liminf : (fun ω ↦ ENNReal.ofReal (F T (X T ω))) =ᵐ[P x]
      fun ω ↦ liminf (fun m ↦ g m ω) atTop := by
    filter_upwards [(isNonExplosiveProcess_iff.mp hnonexp) x] with ω hω
    rw [ballExplosionTime_def] at hω
    have hlt_top : ENNReal.ofReal T < ⨆ n : ℕ, ballExitTime X (n : ℝ) ω := by
      rw [hω]; exact ENNReal.ofReal_lt_top
    obtain ⟨n₀, hn₀⟩ := lt_iSup_iff.mp hlt_top
    exact (tendsto_atTop_of_eventually_const (i₀ := n₀) fun m hm ↦ by
      have hmono : ballExitTime X (n₀ : ℝ) ω ≤ ballExitTime X ((m + N : ℕ) : ℝ) ω :=
        ballExitTime_mono X (Nat.cast_le.mpr (hm.trans (Nat.le_add_right m N))) ω
      have hτ_val : τ m ω = T := by
        rw [hτ_eq, min_eq_left (hn₀.trans_le hmono).le, ENNReal.toReal_ofReal hT.le]
      dsimp only [g]; rw [hτ_val]).liminf_eq.symm
  calc ∫⁻ ω, ENNReal.ofReal (F T (X T ω)) ∂P x
      = ∫⁻ ω, liminf (fun m ↦ g m ω) atTop ∂P x := lintegral_congr_ae hae_liminf
    _ ≤ liminf (fun m ↦ ∫⁻ ω, g m ω ∂P x) atTop :=
        lintegral_liminf_le' fun m ↦ (hstep m).1
    _ ≤ liminf (fun _ : ℕ ↦ ENNReal.ofReal (F 0 x)) atTop :=
        liminf_le_liminf (Eventually.of_forall fun m ↦ (hstep m).2)
    _ = ENNReal.ofReal (F 0 x) := liminf_const _

/-- **Non-explosive space-time supermartingale Fatou inequality (Bochner integral form)**: under the
hypotheses of `lintegral_ofReal_le_of_spacetime_supermartingale`, $F(T, X_T)$ is $P_x$-integrable
and $\mathbb{E}_x[F(T, X_T)] \le F(0, x)$. -/
theorem IsLocalDivFormDiffusion.integral_le_of_spacetime_supermartingale
    (h : IsLocalDivFormDiffusion π a ℱ P X)
    (hnonexp : IsNonExplosiveProcess P (ballExplosionTime X))
    {T : ℝ} (hT : 0 < T)
    {F : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} (hF : IsC12SpaceTimeOn T F)
    (hF_nn : ∀ s ∈ Icc 0 T, ∀ y, 0 ≤ F s y)
    (hF_drift : ∀ s ∈ Icc 0 T, ∀ y,
      deriv (fun u ↦ F u y) s + divFormGenerator π a (F s) y ≤ 0)
    (x : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun ω ↦ F T (X T ω)) (P x) ∧
      ∫ ω, F T (X T ω) ∂P x ≤ F 0 x := by
  have hlint :=
    IsLocalDivFormDiffusion.lintegral_ofReal_le_of_spacetime_supermartingale
      h hnonexp hT hF hF_nn hF_drift x
  have hFT_cont : Continuous (F T) :=
    ((isC12SpaceTimeOn_iff.mp hF).2.2.2.1 T ⟨hT.le, le_rfl⟩).continuous
  have hFT_meas : Measurable (fun ω ↦ F T (X T ω)) := hFT_cont.measurable.comp (h.measurable_X T)
  have hFT_nn : ∀ ω, 0 ≤ F T (X T ω) := fun ω ↦ hF_nn T ⟨hT.le, le_rfl⟩ (X T ω)
  have hint : Integrable (fun ω ↦ F T (X T ω)) (P x) := by
    refine ⟨hFT_meas.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall hFT_nn)]
    exact hlint.trans_lt ENNReal.ofReal_lt_top
  refine ⟨hint, ?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall hFT_nn)] at hlint
  exact (ENNReal.ofReal_le_ofReal_iff (hF_nn 0 ⟨le_rfl, hT.le⟩ x)).mp hlint

/-- **Linear-growth Lyapunov expectation bound**: if $H \in C^2(\mathbb{R}^d)$ satisfies $H \ge 0$
and $\mathcal{L}_{\pi, a} H \le K$ ($K \ge 0$), then for every $x \in \mathbb{R}^d$ and $t \ge 0$,
$H(X_t)$ is $P_x$-integrable and $\mathbb{E}_x[H(X_t)] \le H(x) + K t$. -/
theorem IsLocalDivFormDiffusion.integral_le_linear_growth
    (h : IsLocalDivFormDiffusion π a ℱ P X)
    (hnonexp : IsNonExplosiveProcess P (ballExplosionTime X))
    {H : EuclideanSpace ℝ (Fin d) → ℝ} (hH : ContDiff ℝ 2 H)
    (hH_nn : ∀ y, 0 ≤ H y)
    {K : ℝ} (hK : 0 ≤ K)
    (hgen : ∀ y, divFormGenerator π a H y ≤ K)
    (x : EuclideanSpace ℝ (Fin d)) {t : ℝ} (ht : 0 ≤ t) :
    Integrable (fun ω ↦ H (X t ω)) (P x) ∧
      ∫ ω, H (X t ω) ∂P x ≤ H x + K * t := by
  have hPx : IsProbabilityMeasure (P x) := h.isProb x
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · have hae : (fun ω ↦ H (X 0 ω)) =ᵐ[P x] fun _ ↦ H x :=
      (h.init_ae x).mono fun _ hω ↦ congrArg H hω
    refine ⟨(integrable_const (H x)).congr hae.symm, ?_⟩
    rw [integral_congr_ae hae, integral_const, probReal_univ, one_smul, mul_zero, add_zero]
  · let F : ℝ → EuclideanSpace ℝ (Fin d) → ℝ := fun s y ↦ H y + K * (t - s)
    have hF_c12 : IsC12SpaceTimeOn t F :=
      IsC12SpaceTimeOn.add_time (IsC12SpaceTimeOn.const_time hH t)
        (contDiff_const.mul (contDiff_const.sub contDiff_id))
    have hF_nn : ∀ s ∈ Icc 0 t, ∀ y, 0 ≤ F s y := fun s hs y ↦ by
      dsimp only [F]
      exact add_nonneg (hH_nn y) (mul_nonneg hK (sub_nonneg.mpr hs.2))
    have hF_drift : ∀ s ∈ Icc 0 t, ∀ y,
        deriv (fun u ↦ F u y) s + divFormGenerator π a (F s) y ≤ 0 := fun s _ y ↦ by
      have hdt : HasDerivAt (fun u ↦ H y + K * (t - u)) (-K) s := by
        refine ((hasDerivAt_const s (H y)).add
          (((hasDerivAt_const s t).sub (hasDerivAt_id s)).const_mul K)).congr_deriv ?_
        ring
      rw [hdt.deriv]
      dsimp only [F]
      rw [divFormGenerator_add_const π a hH (K * (t - s)) y]
      linarith [hgen y]
    have hres :=
      IsLocalDivFormDiffusion.integral_le_of_spacetime_supermartingale
        h hnonexp ht_pos hF_c12 hF_nn hF_drift x
    have hFt : (fun ω ↦ F t (X t ω)) = fun ω ↦ H (X t ω) := by ext ω; simp [F]
    have hF0 : F 0 x = H x + K * t := by simp [F]
    rwa [hFt, hF0] at hres

/-- **Exponential-decay Foster–Lyapunov expectation bound**: if $V \in C^2(\mathbb{R}^d)$ satisfies
$V \ge 0$ and $\mathcal{L}_{\pi, a} V \le -c V + b$ ($c > 0$, $b \ge 0$), then for every
$x \in \mathbb{R}^d$ and $t \ge 0$, $V(X_t)$ is $P_x$-integrable and
$\mathbb{E}_x[V(X_t)] \le e^{-c t} V(x) + b / c$. -/
theorem IsLocalDivFormDiffusion.integral_le_exp_decay_add_const
    (h : IsLocalDivFormDiffusion π a ℱ P X)
    (hnonexp : IsNonExplosiveProcess P (ballExplosionTime X))
    {V : EuclideanSpace ℝ (Fin d) → ℝ} (hV : ContDiff ℝ 2 V)
    (hV_nn : ∀ y, 0 ≤ V y)
    {c b : ℝ} (hc : 0 < c) (hb : 0 ≤ b)
    (hgen : ∀ y, divFormGenerator π a V y ≤ -c * V y + b)
    (x : EuclideanSpace ℝ (Fin d)) {t : ℝ} (ht : 0 ≤ t) :
    Integrable (fun ω ↦ V (X t ω)) (P x) ∧
      ∫ ω, V (X t ω) ∂P x ≤ Real.exp (-c * t) * V x + b / c := by
  have hPx : IsProbabilityMeasure (P x) := h.isProb x
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · have hae : (fun ω ↦ V (X 0 ω)) =ᵐ[P x] fun _ ↦ V x :=
      (h.init_ae x).mono fun _ hω ↦ congrArg V hω
    refine ⟨(integrable_const (V x)).congr hae.symm, ?_⟩
    rw [integral_congr_ae hae, integral_const, probReal_univ, one_smul, mul_zero, Real.exp_zero,
      one_mul]
    linarith [div_nonneg hb hc.le]
  · let W : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ Real.exp (-c * t) * V y
    have hW_cd : ContDiff ℝ 2 W := contDiff_const.mul hV
    let ψ : ℝ → ℝ := fun s ↦ (b / c) * (1 - Real.exp (-c * t) * Real.exp (c * s))
    have hψ_cd : ContDiff ℝ 1 ψ := contDiff_const.mul
      (contDiff_const.sub (contDiff_const.mul
        (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id))))
    let F : ℝ → EuclideanSpace ℝ (Fin d) → ℝ := fun s y ↦ Real.exp (c * s) * W y + ψ s
    have hF_c12 : IsC12SpaceTimeOn t F :=
      IsC12SpaceTimeOn.add_time (IsC12SpaceTimeOn.exp_mul_const_time hW_cd c t) hψ_cd
    have hF_nn : ∀ s ∈ Icc 0 t, ∀ y, 0 ≤ F s y := fun s hs y ↦ by
      have hexp_le1 : Real.exp (-c * t) * Real.exp (c * s) ≤ 1 := by
        rw [← Real.exp_add]
        exact Real.exp_le_one_iff.mpr (by nlinarith [hs.2])
      have hψ_nn : 0 ≤ ψ s := mul_nonneg (div_nonneg hb hc.le) (sub_nonneg.mpr hexp_le1)
      have hW_nn : 0 ≤ Real.exp (c * s) * W y :=
        mul_nonneg (Real.exp_pos _).le (mul_nonneg (Real.exp_pos _).le (hV_nn y))
      exact add_nonneg hW_nn hψ_nn
    have hF_drift : ∀ s ∈ Icc 0 t, ∀ y,
        deriv (fun u ↦ F u y) s + divFormGenerator π a (F s) y ≤ 0 := fun s _ y ↦ by
      have hdt1 : HasDerivAt (fun u ↦ Real.exp (c * u) * W y)
          (c * Real.exp (c * s) * W y) s := by
        simpa [mul_assoc, mul_comm] using ((hasDerivAt_id s).const_mul c).exp.mul_const (W y)
      have hdt2 : HasDerivAt ψ (-b * Real.exp (-c * t) * Real.exp (c * s)) s := by
        have hexp : HasDerivAt (fun u ↦ Real.exp (c * u)) (c * Real.exp (c * s)) s := by
          simpa [mul_comm] using ((hasDerivAt_id s).const_mul c).exp
        refine (((hasDerivAt_const s (1 : ℝ)).sub
          (hexp.const_mul (Real.exp (-c * t)))).const_mul (b / c)).congr_deriv ?_
        field_simp [hc.ne']; ring
      have hdtF : HasDerivAt (fun u ↦ F u y)
          (c * Real.exp (c * s) * W y + (-b * Real.exp (-c * t) * Real.exp (c * s))) s :=
        hdt1.add hdt2
      rw [hdtF.deriv]
      have hFs_eq : F s = fun z ↦ (Real.exp (c * s) * Real.exp (-c * t)) * V z + ψ s := by
        ext z; dsimp only [F, W]; ring
      rw [hFs_eq, divFormGenerator_add_const π a
        (contDiff_const.mul hV) (ψ s) y,
        divFormGenerator_const_mul π a (Real.exp (c * s) * Real.exp (-c * t)) hV y]
      dsimp only [W]
      nlinarith [mul_pos (Real.exp_pos (c * s)) (Real.exp_pos (-c * t)), hgen y]
    have hres :=
      IsLocalDivFormDiffusion.integral_le_of_spacetime_supermartingale
        h hnonexp ht_pos hF_c12 hF_nn hF_drift x
    have hFt : (fun ω ↦ F t (X t ω)) = fun ω ↦ V (X t ω) := by
      ext ω
      dsimp only [F, W, ψ]
      have hprod : Real.exp (-c * t) * Real.exp (c * t) = 1 := by
        rw [← Real.exp_add, show -c * t + c * t = 0 by ring, Real.exp_zero]
      have hprod' : Real.exp (c * t) * (Real.exp (-c * t) * V (X t ω)) = V (X t ω) := by
        calc Real.exp (c * t) * (Real.exp (-c * t) * V (X t ω))
            = (Real.exp (-c * t) * Real.exp (c * t)) * V (X t ω) := by ring
          _ = V (X t ω) := by rw [hprod, one_mul]
      rw [hprod, hprod', sub_self, mul_zero, add_zero]
    rw [hFt] at hres
    refine ⟨hres.1, hres.2.trans ?_⟩
    dsimp only [F, W, ψ]
    rw [mul_zero, Real.exp_zero, one_mul, mul_one]
    have hnonneg : 0 ≤ (b / c) * Real.exp (-c * t) :=
      mul_nonneg (div_nonneg hb hc.le) (Real.exp_pos _).le
    linarith

omit mΩ in
private lemma ae_restrict_lt_closedBallEntryTime
    (X : ℝ → Ω → EuclideanSpace ℝ (Fin d)) (t Rn r₀ : ℝ) (ω : Ω) :
    let τ : ℝ := (min (min (ENNReal.ofReal t) (ballExitTime X Rn ω))
      (closedBallEntryTime X r₀ ω)).toReal
    ∀ᵐ s ∂volume.restrict (Icc 0 τ),
      0 ≤ s ∧ ENNReal.ofReal s < closedBallEntryTime X r₀ ω := by
  intro τ
  have hne_ae : ∀ᵐ s : ℝ ∂volume, s ≠ τ := by rw [ae_iff]; simp
  filter_upwards [ae_restrict_of_ae hne_ae, self_mem_ae_restrict measurableSet_Icc]
    with s hs_ne hs_mem
  have hs_lt : s < τ := lt_of_le_of_ne hs_mem.2 hs_ne
  have hmin_ne : min (min (ENNReal.ofReal t) (ballExitTime X Rn ω))
      (closedBallEntryTime X r₀ ω) ≠ ∞ :=
    (((min_le_left _ _).trans (min_le_left _ _)).trans_lt ENNReal.ofReal_lt_top).ne
  refine ⟨hs_mem.1, ?_⟩
  calc ENNReal.ofReal s
      < ENNReal.ofReal τ := (ENNReal.ofReal_lt_ofReal_iff (hs_mem.1.trans_lt hs_lt)).mpr hs_lt
    _ = min (min (ENNReal.ofReal t) (ballExitTime X Rn ω)) (closedBallEntryTime X r₀ ω) :=
        ENNReal.ofReal_toReal hmin_ne
    _ ≤ closedBallEntryTime X r₀ ω := min_le_right _ _

/-- **Reciprocal-logarithmic Lyapunov closed-ball entry bound**: if $V \in C^2(\mathbb{R}^d)$
satisfies $V > 0$, $V(y) = \log \|y\|$ for $\|y\| \ge r_0$ ($r_0 > 1$), and
$\mathcal{L}_{\pi, a}(V^{-1}) \le K V^{-2}$ ($K \ge 0$), then for every $R_1 \ge \log r_0$,
$t \ge 0$, and starting state $x$ with $\|x\| \ge e^{R_1}$,
$P_x(\tau_{\bar{B}_{e^{R_1}}} \le t) \le R_1 / V(x) + K t / R_1$. -/
theorem IsLocalDivFormDiffusion.measureReal_closedBallEntryTime_le_of_invLog_lyapunov
    (h : IsLocalDivFormDiffusion π a ℱ P X)
    (hnonexp : IsNonExplosiveProcess P (ballExplosionTime X))
    {V : EuclideanSpace ℝ (Fin d) → ℝ} (hV : ContDiff ℝ 2 V)
    (hV_pos : ∀ y, 0 < V y)
    {r₀ : ℝ} (hr₀ : 1 < r₀)
    (hV_log : ∀ y, r₀ ≤ ‖y‖ → V y = Real.log ‖y‖)
    {K : ℝ} (hK : 0 ≤ K)
    (hgen : ∀ y, divFormGenerator π a (fun z ↦ (V z)⁻¹) y ≤ K * (V y)⁻¹ ^ 2)
    {R₁ t : ℝ} (hR₁_log : Real.log r₀ ≤ R₁) (ht : 0 ≤ t)
    {x : EuclideanSpace ℝ (Fin d)} (hx : Real.exp R₁ ≤ ‖x‖) :
    (P x).real {ω | closedBallEntryTime X (Real.exp R₁) ω ≤ ENNReal.ofReal t} ≤
      R₁ / V x + K * t / R₁ := by
  have hPx : IsProbabilityMeasure (P x) := h.isProb x
  have hR₁_pos : 0 < R₁ := (Real.log_pos hr₀).trans_le hR₁_log
  have hexpR₁_pos : 0 < Real.exp R₁ := Real.exp_pos R₁
  have hexpR₁_ge_r₀ : r₀ ≤ Real.exp R₁ := by
    calc r₀ = Real.exp (Real.log r₀) := (Real.exp_log (zero_lt_one.trans hr₀)).symm
      _ ≤ Real.exp R₁ := Real.exp_le_exp.mpr hR₁_log
  rcases eq_or_lt_of_le hx with hx_eq | hx_gt
  · have hVx : V x = R₁ := by
      rw [hV_log x (hexpR₁_ge_r₀.trans hx), ← hx_eq, Real.log_exp]
    rw [hVx, div_self hR₁_pos.ne']
    have hprob1 :
        (P x).real {ω | closedBallEntryTime X (Real.exp R₁) ω ≤ ENNReal.ofReal t} ≤ 1 :=
      (measureReal_mono (subset_univ _)).trans_eq probReal_univ
    have hnonneg : 0 ≤ K * t / R₁ := div_nonneg (mul_nonneg hK ht) hR₁_pos.le
    linarith
  · let u : EuclideanSpace ℝ (Fin d) → ℝ := fun z ↦ (V z)⁻¹
    have hu_cd : ContDiff ℝ 2 u := hV.inv fun z ↦ (hV_pos z).ne'
    have hu_nn : ∀ z, 0 ≤ u z := fun z ↦ inv_nonneg.mpr (hV_pos z).le
    let Eh : Set Ω := {ω | closedBallEntryTime X (Real.exp R₁) ω ≤ ENNReal.ofReal t}
    rcases eq_or_lt_of_le ht with rfl | ht_pos
    · have hae : Eh ≤ᵐ[P x] (∅ : Set Ω) := by
        filter_upwards [IsLocalDivFormDiffusion.entry_lt_explosion_and_mem_sphere h hx_gt,
          (isNonExplosiveProcess_iff.mp hnonexp) x] with ω hω_ent hω_ne hmem
        have hent_lt : closedBallEntryTime X (Real.exp R₁) ω < ballExplosionTime X ω := by
          rw [hω_ne]; exact hmem.trans_lt ENNReal.ofReal_lt_top
        obtain ⟨hpos, _⟩ := hω_ent.1 hent_lt
        exact (hpos.trans_le hmem).ne (by simp)
      have hEh0 : (P x).real Eh = 0 := by
        have h0 : P x Eh = 0 :=
          le_antisymm ((measure_mono_ae hae).trans_eq measure_empty) bot_le
        simp [Measure.real, h0]
      rw [hEh0, mul_zero, zero_div, add_zero]
      exact div_nonneg hR₁_pos.le (hV_pos x).le
    · obtain ⟨N, hN⟩ := exists_nat_gt ‖x‖
      let Bm : ℕ → Set Ω := fun m ↦
        {ω | closedBallEntryTime X (Real.exp R₁) ω ≤ ENNReal.ofReal t ∧
          ENNReal.ofReal t < ballExitTime X ((m + N : ℕ) : ℝ) ω}
      have hBm_le : ∀ m : ℕ, P x (Bm m) ≤ ENNReal.ofReal (R₁ / V x + K * t / R₁) := by
        intro m
        set Rn : ℝ := ((m + N : ℕ) : ℝ)
        have hx_lt_Rn : ‖x‖ < Rn := hN.trans_le (Nat.cast_le.mpr (Nat.le_add_left N m))
        have hRn_pos : 0 < Rn := (norm_nonneg x).trans_lt hx_lt_Rn
        have hdyn := h.stopped_dynkin ht_pos (R₀ := Real.exp R₁) (R := Rn)
          hx_gt hx_lt_Rn (IsC12SpaceTimeOn.const_time hu_cd t)
        dsimp only at hdyn
        obtain ⟨hu_int, hAu_int, hii, hEq⟩ := hdyn
        let τ : Ω → ℝ := fun ω ↦
          (min (min (ENNReal.ofReal t) (ballExitTime X Rn ω))
            (closedBallEntryTime X (Real.exp R₁) ω)).toReal
        have hτ_nn : ∀ ω, 0 ≤ τ ω := fun _ ↦ ENNReal.toReal_nonneg
        have hτ_le_t : ∀ ω, τ ω ≤ t := fun ω ↦
          (ENNReal.toReal_mono ENNReal.ofReal_ne_top
            ((min_le_left _ _).trans (min_le_left _ _))).trans_eq (ENNReal.toReal_ofReal ht)
        have hdrift_bd : ∀ᵐ ω ∂P x,
            (∫ s in (0 : ℝ)..τ ω,
              (deriv (fun _ : ℝ ↦ u (X s ω)) s + divFormGenerator π a u (X s ω))) ≤
              K * R₁⁻¹ ^ 2 * t := by
          filter_upwards [hii, IsLocalDivFormDiffusion.entry_lt_explosion_and_mem_sphere h hx_gt]
            with ω hω_ii hω_ent
          have hae_le : (fun s ↦ deriv (fun _ : ℝ ↦ u (X s ω)) s + divFormGenerator π a u (X s ω))
              ≤ᵐ[volume.restrict (Icc 0 (τ ω))] fun _ ↦ K * R₁⁻¹ ^ 2 := by
            filter_upwards [ae_restrict_lt_closedBallEntryTime X t Rn (Real.exp R₁) ω] with s hs
            have hnorm_gt : Real.exp R₁ < ‖X s ω‖ := hω_ent.2 s hs.1 hs.2
            have hVs_gt : R₁ < V (X s ω) := by
              rw [hV_log (X s ω) (hexpR₁_ge_r₀.trans hnorm_gt.le)]
              exact (Real.log_exp R₁).symm.trans_lt (Real.log_lt_log hexpR₁_pos hnorm_gt)
            have hsq_le : (V (X s ω))⁻¹ ^ 2 ≤ R₁⁻¹ ^ 2 :=
              pow_le_pow_left₀ (inv_nonneg.mpr (hR₁_pos.trans hVs_gt).le)
                (inv_anti₀ hR₁_pos hVs_gt.le) 2
            simp only [deriv_const, zero_add]
            exact (hgen (X s ω)).trans (mul_le_mul_of_nonneg_left hsq_le hK)
          calc (∫ s in (0 : ℝ)..τ ω,
                  (deriv (fun _ : ℝ ↦ u (X s ω)) s + divFormGenerator π a u (X s ω)))
              ≤ ∫ _ in (0 : ℝ)..τ ω, K * R₁⁻¹ ^ 2 :=
                intervalIntegral.integral_mono_ae_restrict (hτ_nn ω) hω_ii
                  intervalIntegrable_const hae_le
            _ = K * R₁⁻¹ ^ 2 * τ ω := by
                rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm]
            _ ≤ K * R₁⁻¹ ^ 2 * t :=
                mul_le_mul_of_nonneg_left (hτ_le_t ω) (mul_nonneg hK (sq_nonneg _))
        have hint_drift_le :
            ∫ ω, (∫ s in (0 : ℝ)..τ ω,
              (deriv (fun _ : ℝ ↦ u (X s ω)) s + divFormGenerator π a u (X s ω))) ∂P x ≤
              K * R₁⁻¹ ^ 2 * t :=
          (integral_mono_ae hAu_int (integrable_const _) hdrift_bd).trans (by simp)
        have hEu_le : ∫ ω, u (X (τ ω) ω) ∂P x ≤ u x + K * R₁⁻¹ ^ 2 * t := by linarith
        have hBm_meas : MeasurableSet (Bm m) :=
          (measurableSet_le (h.measurable_entry hexpR₁_pos) measurable_const).inter
            (measurableSet_lt measurable_const (h.measurable_exit hRn_pos))
        have hind_le : ∀ᵐ ω ∂P x, (Bm m).indicator (fun _ ↦ R₁⁻¹) ω ≤ u (X (τ ω) ω) := by
          filter_upwards [IsLocalDivFormDiffusion.entry_lt_explosion_and_mem_sphere h hx_gt,
            (isNonExplosiveProcess_iff.mp hnonexp) x] with ω hω_ent hω_ne
          by_cases hmem : ω ∈ Bm m
          · rw [indicator_of_mem hmem]
            have hent_lt : closedBallEntryTime X (Real.exp R₁) ω < ballExplosionTime X ω := by
              rw [hω_ne]; exact hmem.1.trans_lt ENNReal.ofReal_lt_top
            obtain ⟨_, hnorm_eq⟩ := hω_ent.1 hent_lt
            have hτ_val : τ ω = (closedBallEntryTime X (Real.exp R₁) ω).toReal := by
              dsimp only [τ]; rw [min_eq_left hmem.2.le, min_eq_right hmem.1]
            dsimp only [u]
            rw [hτ_val, hV_log _ (by rw [hnorm_eq]; exact hexpR₁_ge_r₀), hnorm_eq, Real.log_exp]
          · rw [indicator_of_notMem hmem]; exact hu_nn _
        have hstep :=
          (integral_mono_ae ((integrable_const _).indicator hBm_meas) hu_int hind_le).trans hEu_le
        rw [integral_indicator_const _ hBm_meas, smul_eq_mul] at hstep
        have hmul_R₁ := mul_le_mul_of_nonneg_left hstep hR₁_pos.le
        have hlhs : R₁ * ((P x).real (Bm m) * R₁⁻¹) = (P x).real (Bm m) := by
          field_simp [hR₁_pos.ne']
        have hrhs : R₁ * (u x + K * R₁⁻¹ ^ 2 * t) = R₁ / V x + K * t / R₁ := by
          dsimp only [u]; field_simp [hR₁_pos.ne']
        have hreal_le : (P x).real (Bm m) ≤ R₁ / V x + K * t / R₁ := by linarith
        rw [← ENNReal.ofReal_toReal (measure_ne_top (P x) (Bm m))]
        exact ENNReal.ofReal_le_ofReal hreal_le
      have hBm_mono : Monotone Bm := fun m₁ m₂ hm ω hω ↦
        ⟨hω.1, hω.2.trans_le
          (ballExitTime_mono X (Nat.cast_le.mpr (Nat.add_le_add_right hm N)) ω)⟩
      have hunion_le : P x (⋃ m : ℕ, Bm m) ≤ ENNReal.ofReal (R₁ / V x + K * t / R₁) :=
        le_of_tendsto' (tendsto_measure_iUnion_atTop hBm_mono) hBm_le
      have hEh_le : P x Eh ≤ ENNReal.ofReal (R₁ / V x + K * t / R₁) := by
        have hsub : Eh ⊆ (⋃ m : ℕ, Bm m) ∪ {ω | ballExplosionTime X ω ≠ ∞} := by
          intro ω hω
          by_cases hexp : ballExplosionTime X ω = ∞
          · rw [ballExplosionTime_def] at hexp
            have hlt_top : ENNReal.ofReal t < ⨆ n : ℕ, ballExitTime X (n : ℝ) ω := by
              rw [hexp]; exact ENNReal.ofReal_lt_top
            obtain ⟨n₀, hn₀⟩ := lt_iSup_iff.mp hlt_top
            exact Or.inl (mem_iUnion.mpr ⟨n₀, hω,
              hn₀.trans_le (ballExitTime_mono X (Nat.cast_le.mpr (Nat.le_add_right n₀ N)) ω)⟩)
          · exact Or.inr hexp
        have hnull : P x {ω | ballExplosionTime X ω ≠ ∞} = 0 :=
          ae_iff.mp ((isNonExplosiveProcess_iff.mp hnonexp) x)
        calc P x Eh
            ≤ P x ((⋃ m : ℕ, Bm m) ∪ {ω | ballExplosionTime X ω ≠ ∞}) := measure_mono hsub
          _ ≤ P x (⋃ m : ℕ, Bm m) + P x {ω | ballExplosionTime X ω ≠ ∞} := measure_union_le _ _
          _ = P x (⋃ m : ℕ, Bm m) := by rw [hnull, add_zero]
          _ ≤ ENNReal.ofReal (R₁ / V x + K * t / R₁) := hunion_le
      have hrhs_nn : 0 ≤ R₁ / V x + K * t / R₁ :=
        add_nonneg (div_nonneg hR₁_pos.le (hV_pos x).le)
          (div_nonneg (mul_nonneg hK ht) hR₁_pos.le)
      have hr := ENNReal.toReal_mono ENNReal.ofReal_ne_top hEh_le
      rwa [ENNReal.toReal_ofReal hrhs_nn] at hr

/-- **Anti-concentration from reciprocal-logarithmic Lyapunov control**: if
$V \in C^2(\mathbb{R}^d)$ satisfies $V > 0$, $V(y) = \log \|y\|$ for $\|y\| \ge r_0$ ($r_0 > 1$),
and $\mathcal{L}_{\pi, a}(V^{-1}) \le K V^{-2}$ ($K \ge 0$), then for any
$\log r_0 \le R_0 \le R_1$, $t \ge 0$, and $\|x\| \ge e^{R_1}$, we have
$1 - (R_1 / V(x) + K t / R_1) \le P_x(\|X_t\| \ge e^{R_0})$. -/
theorem IsLocalDivFormDiffusion.measureReal_norm_ge_of_invLog_lyapunov
    (h : IsLocalDivFormDiffusion π a ℱ P X)
    (hnonexp : IsNonExplosiveProcess P (ballExplosionTime X))
    {V : EuclideanSpace ℝ (Fin d) → ℝ} (hV : ContDiff ℝ 2 V)
    (hV_pos : ∀ y, 0 < V y)
    {r₀ : ℝ} (hr₀ : 1 < r₀)
    (hV_log : ∀ y, r₀ ≤ ‖y‖ → V y = Real.log ‖y‖)
    {K : ℝ} (hK : 0 ≤ K)
    (hgen : ∀ y, divFormGenerator π a (fun z ↦ (V z)⁻¹) y ≤ K * (V y)⁻¹ ^ 2)
    {R₀ R₁ t : ℝ} (hR₀_log : Real.log r₀ ≤ R₀) (hR₀_le : R₀ ≤ R₁) (ht : 0 ≤ t)
    {x : EuclideanSpace ℝ (Fin d)} (hx : Real.exp R₁ ≤ ‖x‖) :
    1 - (R₁ / V x + K * t / R₁) ≤ (P x).real {ω | Real.exp R₀ ≤ ‖X t ω‖} := by
  have hPx : IsProbabilityMeasure (P x) := h.isProb x
  have hR₁_log : Real.log r₀ ≤ R₁ := hR₀_log.trans hR₀_le
  have hR₁_pos : 0 < R₁ := (Real.log_pos hr₀).trans_le hR₁_log
  rcases eq_or_lt_of_le hx with hx_eq | hx_gt
  · have hexpR₁_ge_r₀ : r₀ ≤ Real.exp R₁ := by
      calc r₀ = Real.exp (Real.log r₀) := (Real.exp_log (zero_lt_one.trans hr₀)).symm
        _ ≤ Real.exp R₁ := Real.exp_le_exp.mpr hR₁_log
    have hVx : V x = R₁ := by
      rw [hV_log x (hexpR₁_ge_r₀.trans hx), ← hx_eq, Real.log_exp]
    rw [hVx, div_self hR₁_pos.ne']
    have hnonneg : 0 ≤ K * t / R₁ := div_nonneg (mul_nonneg hK ht) hR₁_pos.le
    have hmeas_nn : 0 ≤ (P x).real {ω | Real.exp R₀ ≤ ‖X t ω‖} := measureReal_nonneg
    linarith
  · have hEh_real_le :=
      IsLocalDivFormDiffusion.measureReal_closedBallEntryTime_le_of_invLog_lyapunov
        h hnonexp hV hV_pos hr₀ hV_log hK hgen hR₁_log ht hx
    let Eh : Set Ω := {ω | closedBallEntryTime X (Real.exp R₁) ω ≤ ENNReal.ofReal t}
    have hEh_meas : MeasurableSet Eh :=
      measurableSet_le (h.measurable_entry (Real.exp_pos R₁)) measurable_const
    have hEhc_ge : 1 - (R₁ / V x + K * t / R₁) ≤ (P x).real Ehᶜ := by
      have hsum : (P x).real Eh + (P x).real Ehᶜ = 1 := by
        rw [← measureReal_union disjoint_compl_right hEh_meas.compl,
          union_compl_self, probReal_univ]
      linarith
    have hae_sub : Ehᶜ ≤ᵐ[P x] {ω | Real.exp R₀ ≤ ‖X t ω‖} := by
      filter_upwards [IsLocalDivFormDiffusion.entry_lt_explosion_and_mem_sphere h hx_gt]
        with ω hω hnot
      exact (Real.exp_le_exp.mpr hR₀_le).trans (hω.2 t ht (not_le.mp hnot)).le
    exact hEhc_ge.trans (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hae_sub))

/-- **Exponential tail bound for closed-ball hitting time**: if $V \in C^2(\mathbb{R}^d)$ satisfies
$V \ge 1$ everywhere and $\mathcal{L}_{\pi, a} V(y) \le -c V(y)$ outside $\bar{B}_{R_0}$
($c \in \mathbb{R}$, $R_0 > 0$), then for every $x \in \mathbb{R}^d$ and $t \ge 0$,
$P_x(\tau_{\bar{B}_{R_0}} > t) \le \mathrm{ofReal}(V(x) e^{-c t})$. -/
theorem IsLocalDivFormDiffusion.measure_lt_closedBallEntryTime_le
    (h : IsLocalDivFormDiffusion π a ℱ P X)
    (hnonexp : IsNonExplosiveProcess P (ballExplosionTime X))
    {V : EuclideanSpace ℝ (Fin d) → ℝ} (hV : ContDiff ℝ 2 V)
    (hV_ge1 : ∀ y, 1 ≤ V y)
    {c R₀ : ℝ} (hR₀ : 0 < R₀)
    (hgen : ∀ y, R₀ < ‖y‖ → divFormGenerator π a V y ≤ -c * V y)
    (x : EuclideanSpace ℝ (Fin d)) {t : ℝ} (ht : 0 ≤ t) :
    P x {ω | ENNReal.ofReal t < closedBallEntryTime X R₀ ω} ≤
      ENNReal.ofReal (V x * Real.exp (-c * t)) := by
  have hPx : IsProbabilityMeasure (P x) := h.isProb x
  by_cases hxR₀ : ‖x‖ ≤ R₀
  · have hae : {ω | ENNReal.ofReal t < closedBallEntryTime X R₀ ω} ≤ᵐ[P x] (∅ : Set Ω) := by
      filter_upwards [h.init_ae x] with ω hX0 hlt
      have hle0 : ‖X 0 ω‖ ≤ R₀ := by rwa [hX0]
      have hent0 : closedBallEntryTime X R₀ ω ≤ ENNReal.ofReal 0 := by
        rw [closedBallEntryTime_def]
        exact iInf_le_of_le 0 (iInf_le_of_le le_rfl (iInf_le_of_le hle0 le_rfl))
      exact not_le.mpr hlt (hent0.trans (ENNReal.ofReal_le_ofReal ht))
    have h0 : P x {ω | ENNReal.ofReal t < closedBallEntryTime X R₀ ω} = 0 :=
      le_antisymm ((measure_mono_ae hae).trans_eq measure_empty) bot_le
    rw [h0]
    exact bot_le
  · have hx_gt : R₀ < ‖x‖ := not_le.mp hxR₀
    rcases eq_or_lt_of_le ht with rfl | ht_pos
    · rw [mul_zero, Real.exp_zero, mul_one]
      exact (measure_mono (subset_univ _)).trans
        (by rw [measure_univ]; exact ENNReal.one_le_ofReal.mpr (hV_ge1 x))
    · let F : ℝ → EuclideanSpace ℝ (Fin d) → ℝ := fun s y ↦ Real.exp (c * s) * V y
      have hF_c12 : IsC12SpaceTimeOn t F := IsC12SpaceTimeOn.exp_mul_const_time hV c t
      obtain ⟨N, hN⟩ := exists_nat_gt ‖x‖
      let Cm : ℕ → Set Ω := fun m ↦
        {ω | ENNReal.ofReal t < closedBallEntryTime X R₀ ω ∧
          ENNReal.ofReal t < ballExitTime X ((m + N : ℕ) : ℝ) ω}
      have hCm_le : ∀ m : ℕ, P x (Cm m) ≤ ENNReal.ofReal (V x * Real.exp (-c * t)) := by
        intro m
        set Rn : ℝ := ((m + N : ℕ) : ℝ)
        have hx_lt_Rn : ‖x‖ < Rn := hN.trans_le (Nat.cast_le.mpr (Nat.le_add_left N m))
        have hRn_pos : 0 < Rn := (norm_nonneg x).trans_lt hx_lt_Rn
        have hdyn := h.stopped_dynkin ht_pos (R₀ := R₀) (R := Rn) hx_gt hx_lt_Rn hF_c12
        dsimp only at hdyn
        obtain ⟨hF_int, _, hii, hEq⟩ := hdyn
        let τ : Ω → ℝ := fun ω ↦
          (min (min (ENNReal.ofReal t) (ballExitTime X Rn ω))
            (closedBallEntryTime X R₀ ω)).toReal
        have hτ_nn : ∀ ω, 0 ≤ τ ω := fun _ ↦ ENNReal.toReal_nonneg
        have hdrift_np : ∀ᵐ ω ∂P x,
            (∫ s in (0 : ℝ)..τ ω,
              (deriv (fun u ↦ F u (X s ω)) s + divFormGenerator π a (F s) (X s ω))) ≤ 0 := by
          filter_upwards [hii, IsLocalDivFormDiffusion.entry_lt_explosion_and_mem_sphere h hx_gt]
            with ω hω_ii hω_ent
          have hae_le : (fun s ↦ deriv (fun u ↦ F u (X s ω)) s + divFormGenerator π a (F s) (X s ω))
              ≤ᵐ[volume.restrict (Icc 0 (τ ω))] fun _ ↦ (0 : ℝ) := by
            filter_upwards [ae_restrict_lt_closedBallEntryTime X t Rn R₀ ω] with s hs
            have hnorm_gt : R₀ < ‖X s ω‖ := hω_ent.2 s hs.1 hs.2
            have hdt : HasDerivAt (fun u ↦ Real.exp (c * u) * V (X s ω))
                (c * Real.exp (c * s) * V (X s ω)) s := by
              simpa [mul_assoc, mul_comm] using
                ((hasDerivAt_id s).const_mul c).exp.mul_const (V (X s ω))
            rw [hdt.deriv]; dsimp only [F]
            rw [divFormGenerator_const_mul π a (Real.exp (c * s)) hV (X s ω)]
            nlinarith [Real.exp_pos (c * s), hgen (X s ω) hnorm_gt]
          exact (intervalIntegral.integral_mono_ae_restrict (hτ_nn ω) hω_ii
            intervalIntegrable_const hae_le).trans (by simp)
        have hint_np : ∫ ω, (∫ s in (0 : ℝ)..τ ω,
            (deriv (fun u ↦ F u (X s ω)) s + divFormGenerator π a (F s) (X s ω))) ∂P x ≤ 0 :=
          integral_nonpos_of_ae hdrift_np
        have hEF_le : ∫ ω, F (τ ω) (X (τ ω) ω) ∂P x ≤ V x := by
          have hF0 : F 0 x = V x := by simp [F]
          linarith
        have hCm_meas : MeasurableSet (Cm m) :=
          (measurableSet_lt measurable_const (h.measurable_entry hR₀)).inter
            (measurableSet_lt measurable_const (h.measurable_exit hRn_pos))
        have hind_le : ∀ ω, (Cm m).indicator (fun _ ↦ Real.exp (c * t)) ω ≤
            F (τ ω) (X (τ ω) ω) := fun ω ↦ by
          by_cases hmem : ω ∈ Cm m
          · rw [indicator_of_mem hmem]
            have hτ_val : τ ω = t := by
              dsimp only [τ]
              rw [min_eq_left hmem.2.le, min_eq_left hmem.1.le, ENNReal.toReal_ofReal ht]
            dsimp only [F]; rw [hτ_val]
            exact le_mul_of_one_le_right (Real.exp_pos _).le (hV_ge1 _)
          · rw [indicator_of_notMem hmem]
            exact mul_nonneg (Real.exp_pos _).le (zero_le_one.trans (hV_ge1 _))
        have hstep := (integral_mono ((integrable_const _).indicator hCm_meas) hF_int hind_le).trans
          hEF_le
        rw [integral_indicator_const _ hCm_meas, smul_eq_mul] at hstep
        have hreal_le : (P x).real (Cm m) ≤ V x * Real.exp (-c * t) := by
          have hinv : (Real.exp (c * t))⁻¹ = Real.exp (-c * t) := by
            rw [← Real.exp_neg]; ring_nf
          calc (P x).real (Cm m)
              = (P x).real (Cm m) * Real.exp (c * t) * (Real.exp (c * t))⁻¹ := by
                field_simp [(Real.exp_pos (c * t)).ne']
            _ ≤ V x * (Real.exp (c * t))⁻¹ :=
                mul_le_mul_of_nonneg_right hstep (inv_nonneg.mpr (Real.exp_pos _).le)
            _ = V x * Real.exp (-c * t) := by rw [hinv]
        rw [← ENNReal.ofReal_toReal (measure_ne_top (P x) (Cm m))]
        exact ENNReal.ofReal_le_ofReal hreal_le
      have hCm_mono : Monotone Cm := fun m₁ m₂ hm ω hω ↦
        ⟨hω.1, hω.2.trans_le
          (ballExitTime_mono X (Nat.cast_le.mpr (Nat.add_le_add_right hm N)) ω)⟩
      have hunion_le : P x (⋃ m : ℕ, Cm m) ≤ ENNReal.ofReal (V x * Real.exp (-c * t)) :=
        le_of_tendsto' (tendsto_measure_iUnion_atTop hCm_mono) hCm_le
      have hsub : {ω | ENNReal.ofReal t < closedBallEntryTime X R₀ ω} ⊆
          (⋃ m : ℕ, Cm m) ∪ {ω | ballExplosionTime X ω ≠ ∞} := by
        intro ω hgt_ent
        by_cases hexp : ballExplosionTime X ω = ∞
        · rw [ballExplosionTime_def] at hexp
          have hlt_top : ENNReal.ofReal t < ⨆ n : ℕ, ballExitTime X (n : ℝ) ω := by
            rw [hexp]; exact ENNReal.ofReal_lt_top
          obtain ⟨n₀, hn₀⟩ := lt_iSup_iff.mp hlt_top
          exact Or.inl (mem_iUnion.mpr ⟨n₀, hgt_ent,
            hn₀.trans_le (ballExitTime_mono X (Nat.cast_le.mpr (Nat.le_add_right n₀ N)) ω)⟩)
        · exact Or.inr hexp
      have hnull : P x {ω | ballExplosionTime X ω ≠ ∞} = 0 :=
        ae_iff.mp ((isNonExplosiveProcess_iff.mp hnonexp) x)
      calc P x {ω | ENNReal.ofReal t < closedBallEntryTime X R₀ ω}
          ≤ P x ((⋃ m : ℕ, Cm m) ∪ {ω | ballExplosionTime X ω ≠ ∞}) := measure_mono hsub
        _ ≤ P x (⋃ m : ℕ, Cm m) + P x {ω | ballExplosionTime X ω ≠ ∞} := measure_union_le _ _
        _ = P x (⋃ m : ℕ, Cm m) := by rw [hnull, add_zero]
        _ ≤ ENNReal.ofReal (V x * Real.exp (-c * t)) := hunion_le

/-- **Exponential lower bound for closed-ball hitting probability**: under the hypotheses of
`measure_lt_closedBallEntryTime_le`, for every $x \in \mathbb{R}^d$ and $t \ge 0$,
$\mathrm{ofReal}(1 - V(x) e^{-c t}) \le P_x(\tau_{\bar{B}_{R_0}} \le t)$. -/
theorem IsLocalDivFormDiffusion.measure_closedBallEntryTime_le_ge
    (h : IsLocalDivFormDiffusion π a ℱ P X)
    (hnonexp : IsNonExplosiveProcess P (ballExplosionTime X))
    {V : EuclideanSpace ℝ (Fin d) → ℝ} (hV : ContDiff ℝ 2 V)
    (hV_ge1 : ∀ y, 1 ≤ V y)
    {c R₀ : ℝ} (hR₀ : 0 < R₀)
    (hgen : ∀ y, R₀ < ‖y‖ → divFormGenerator π a V y ≤ -c * V y)
    (x : EuclideanSpace ℝ (Fin d)) {t : ℝ} (ht : 0 ≤ t) :
    ENNReal.ofReal (1 - V x * Real.exp (-c * t)) ≤
      P x {ω | closedBallEntryTime X R₀ ω ≤ ENNReal.ofReal t} := by
  have hPx : IsProbabilityMeasure (P x) := h.isProb x
  let Eh : Set Ω := {ω | closedBallEntryTime X R₀ ω ≤ ENNReal.ofReal t}
  have hEh_meas : MeasurableSet Eh := measurableSet_le (h.measurable_entry hR₀) measurable_const
  have hEhc_le : P x Ehᶜ ≤ ENNReal.ofReal (V x * Real.exp (-c * t)) := by
    have hcomp : Ehᶜ = {ω | ENNReal.ofReal t < closedBallEntryTime X R₀ ω} := by
      ext ω; simp [Eh]
    rw [hcomp]
    exact IsLocalDivFormDiffusion.measure_lt_closedBallEntryTime_le
      h hnonexp hV hV_ge1 hR₀ hgen x ht
  have hsplit : P x Eh + P x Ehᶜ = 1 := prob_add_prob_compl hEh_meas
  by_cases hle1 : V x * Real.exp (-c * t) ≤ 1
  · have hsum_one : ENNReal.ofReal (1 - V x * Real.exp (-c * t)) +
        ENNReal.ofReal (V x * Real.exp (-c * t)) = 1 := by
      rw [← ENNReal.ofReal_add (sub_nonneg.mpr hle1)
        (mul_nonneg (zero_le_one.trans (hV_ge1 x)) (Real.exp_pos _).le)]
      norm_num
    have hle_sum : ENNReal.ofReal (1 - V x * Real.exp (-c * t)) + P x Ehᶜ ≤ P x Eh + P x Ehᶜ := by
      calc ENNReal.ofReal (1 - V x * Real.exp (-c * t)) + P x Ehᶜ
          ≤ ENNReal.ofReal (1 - V x * Real.exp (-c * t)) +
              ENNReal.ofReal (V x * Real.exp (-c * t)) :=
            add_le_add_right hEhc_le _
        _ = P x Eh + P x Ehᶜ := by rw [hsum_one, hsplit]
    exact ENNReal.le_of_add_le_add_right
      (hEhc_le.trans_lt ENNReal.ofReal_lt_top).ne hle_sum
  · rw [ENNReal.ofReal_of_nonpos (sub_nonpos.mpr (not_le.mp hle1).le)]
    exact bot_le

end SpaceTimeSupermartingale

end PaperLib.ProbabilityTheory

end

