module

public import PaperLib.Analysis.UpperHalfSpaceCarleson.QSpaceHardy

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Converse `ℋ^{-β, 2}` → `Q_β` Bound, `Q_β` Equivalence, and Strichartz `(-Δ)^{-α/2} BMO`

This module completes the `Q_β` Carleson characterization and Strichartz's `(-Δ)^{-α/2} BMO`
embedding into `Lip_α` on an arbitrary nontrivial finite-dimensional real inner product space `E`:

1. **Converse Poisson Carleson → `Q_β` Gagliardo bound**
   (`qSpaceSeminorm_le_scaledHarmonicCarlesonSeminorm`): for `[Nontrivial E]` and `0 < β`, every
   `f ∈ L¹_loc(E)` satisfying the Poisson tail condition with harmonic `poissonExtension f` obeys
   `qSpaceSeminorm β f ≤ C * scaledHarmonicCarlesonSeminorm (-β) (poissonExtension f)`.
2. **Full `Q_β` Carleson membership equivalence**
   (`memQSpace_iff_memScaledHarmonicCarleson_poissonExtension`): for `β ∈ (0, 1)`, under local
   integrability, the Poisson tail condition, and harmonicity of `poissonExtension f`,
   `MemQSpace β f ↔ MemScaledHarmonicCarleson (-β) (poissonExtension f)`.
3. **Strichartz `(-Δ)^{-α/2} BMO` seminorm and `Lip_α` embedding**
   (`strichartzBMOSeminorm`, `squareCampanatoSeminorm_le_strichartzBMOSeminorm`,
   `exists_holderWith_ae_eq_of_strichartzBMOSeminorm_lt_top`).

## Main declarations

* `MeasureTheory.qSpaceSeminorm_le_scaledHarmonicCarlesonSeminorm`.
* `MeasureTheory.memQSpace_iff_memScaledHarmonicCarleson_poissonExtension`.
* `MeasureTheory.strichartzBMOSeminorm`,
  `MeasureTheory.squareCampanatoSeminorm_le_strichartzBMOSeminorm`,
  `MeasureTheory.memSquareCampanato_of_strichartzBMOSeminorm_lt_top`,
  `MeasureTheory.exists_holderWith_ae_eq_of_strichartzBMOSeminorm_lt_top`.
-/

@[expose] public section

noncomputable section

open Filter InnerProductSpace MeasureTheory Metric Module Set Topology
open scoped ContDiff ENNReal NNReal RealInnerProductSpace

namespace MeasureTheory

private lemma withLp_ext_qc {E : Type*} {z w : WithLp 2 (E × ℝ)}
    (h1 : z.fst = w.fst) (h2 : z.snd = w.snd) : z = w :=
  (WithLp.equiv 2 (E × ℝ)).injective (Prod.ext h1 h2)

section FTCBounds

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Vertical FTC bound for harmonic `u` with boundary limit `u(x, t) → f(x)` as `t → 0⁺`:
`|f x - u x ρ| ≤ ∫_0^ρ |∇u(x, s)| ds`. -/
private lemma vertical_diff_le_lintegral {u : E → ℝ → ℝ} {f : E → ℝ}
    (hu_harm : IsHarmonicOnUpperHalfSpace u)
    (hgrad_cont : ContinuousOn (fun p : E × ℝ ↦ Real.sqrt (totalGradNormSq u p.1 p.2))
      (Set.univ ×ˢ Ioi (0 : ℝ)))
    {x : E} (hx_lim : Tendsto (fun t : ℝ ↦ u x t) (𝓝[>] (0 : ℝ)) (𝓝 (f x)))
    {ρ : ℝ} (hρ : 0 < ρ) :
    ENNReal.ofReal |f x - u x ρ| ≤
      ∫⁻ s in Ioo (0 : ℝ) ρ, ENNReal.ofReal (Real.sqrt (totalGradNormSq u x s)) := by
  have hseg (ε : ℝ) (hε : 0 < ε) (hερ : ε < ρ) :
      ENNReal.ofReal |u x ρ - u x ε| ≤
        ∫⁻ s in Ioo (0 : ℝ) ρ, ENNReal.ofReal (Real.sqrt (totalGradNormSq u x s)) := by
    have hcd_Ioi : ContDiffOn ℝ 1 (fun τ : ℝ ↦ u x τ) (Ioi 0) :=
      (hu_harm.contDiffOn.of_le one_le_two).comp
        (((WithLp.prodContinuousLinearEquiv 2 ℝ E ℝ).symm.contDiff.comp
          (contDiff_const.prodMk contDiff_id)).contDiffOn) fun _ h ↦ h
    have hderiv_le (s : ℝ) (hs : s ∈ Icc ε ρ) :
        |deriv (fun τ : ℝ ↦ u x τ) s| ≤ Real.sqrt (totalGradNormSq u x s) := by
      have hs0 : 0 < s := lt_of_lt_of_le hε hs.1
      let jt : ℝ →L[ℝ] WithLp 2 (E × ℝ) :=
        (WithLp.prodContinuousLinearEquiv 2 ℝ E ℝ).symm.toContinuousLinearMap.comp
          (ContinuousLinearMap.inr ℝ E ℝ)
      have hmap : HasDerivAt (fun τ : ℝ ↦ WithLp.toLp 2 (x, τ))
          (WithLp.toLp 2 ((0 : E), (1 : ℝ))) s := by
        have h := ((hasFDerivAt_const (WithLp.toLp 2 (x, (0 : ℝ))) s).fun_add
          (jt.hasFDerivAt (x := s))).hasDerivAt
        have hfun : (fun τ : ℝ ↦ WithLp.toLp 2 (x, (0 : ℝ)) + jt τ) =
            fun τ ↦ WithLp.toLp 2 (x, τ) :=
          funext fun τ ↦ withLp_ext_qc (by simp [jt]) (by simp [jt])
        rw [hfun] at h
        simpa [jt] using h
      have hd := (((hu_harm (WithLp.toLp 2 (x, s)) hs0).1.differentiableAt
        (by norm_num)).hasFDerivAt.comp_hasDerivAt s hmap).deriv
      have hfn : (fun τ : ℝ ↦ u x τ) =
          toUpperHalfSpace u ∘ fun τ ↦ WithLp.toLp 2 (x, τ) := rfl
      rw [hfn, hd, sqrt_totalGradNormSq]
      have ha := (fderiv ℝ (toUpperHalfSpace u) (WithLp.toLp 2 (x, s))).le_opNorm
        (WithLp.toLp 2 ((0 : E), (1 : ℝ)))
      simpa using ha
    have hsub_Icc : Icc ε ρ ⊆ Ioi (0 : ℝ) := fun s hs ↦ lt_of_lt_of_le hε hs.1
    have hftc : u x ρ - u x ε = ∫ s in ε..ρ, deriv (fun τ : ℝ ↦ u x τ) s := by
      refine (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s hs ↦ ?_) ?_).symm
      · have hs' : s ∈ Icc ε ρ := by rwa [uIcc_of_le hερ.le] at hs
        have hs0 : 0 < s := hsub_Icc hs'
        exact ((hcd_Ioi.differentiableOn one_ne_zero s hs0).differentiableAt
          (isOpen_Ioi.mem_nhds hs0)).hasDerivAt
      · exact ((hcd_Ioi.continuousOn_deriv_of_isOpen isOpen_Ioi le_rfl).mono
          hsub_Icc).intervalIntegrable_of_Icc hερ.le
    have hint_g : IntegrableOn (fun s : ℝ ↦ Real.sqrt (totalGradNormSq u x s))
        (Ioc ε ρ) volume :=
      ((hgrad_cont.comp (continuous_const.prodMk continuous_id).continuousOn
        (fun s (hs : s ∈ Icc ε ρ) ↦ ⟨mem_univ _, hsub_Icc hs⟩)).integrableOn_compact
          isCompact_Icc).mono_set Ioc_subset_Icc_self
    have hreal : |u x ρ - u x ε| ≤ ∫ s in Ioc ε ρ, Real.sqrt (totalGradNormSq u x s) := by
      rw [hftc, intervalIntegral.integral_of_le hερ.le, ← Real.norm_eq_abs]
      refine (norm_integral_le_integral_norm _).trans ?_
      refine setIntegral_mono_on ?_ hint_g measurableSet_Ioc fun s hs ↦ hderiv_le s
        (Ioc_subset_Icc_self hs)
      exact (((hcd_Ioi.continuousOn_deriv_of_isOpen isOpen_Ioi le_rfl).mono
        hsub_Icc).norm.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
    calc ENNReal.ofReal |u x ρ - u x ε|
      _ ≤ ENNReal.ofReal (∫ s in Ioc ε ρ, Real.sqrt (totalGradNormSq u x s)) :=
          ENNReal.ofReal_le_ofReal hreal
      _ = ∫⁻ s in Ioc ε ρ, ENNReal.ofReal (Real.sqrt (totalGradNormSq u x s)) :=
          ofReal_integral_eq_lintegral_ofReal hint_g (.of_forall fun _ ↦ Real.sqrt_nonneg _)
      _ ≤ ∫⁻ s in Ioo (0 : ℝ) ρ, ENNReal.ofReal (Real.sqrt (totalGradNormSq u x s)) := by
          rw [setLIntegral_congr Ioo_ae_eq_Ioc]
          exact lintegral_mono_set (Ioc_subset_Ioc hε.le le_rfl)
  have hlim : Tendsto (fun ε : ℝ ↦ ENNReal.ofReal |u x ρ - u x ε|) (𝓝[>] (0 : ℝ))
      (𝓝 (ENNReal.ofReal |f x - u x ρ|)) := by
    have h1 : Tendsto (fun ε : ℝ ↦ |u x ρ - u x ε|)
        (𝓝[>] (0 : ℝ)) (𝓝 |f x - u x ρ|) := by
      rw [abs_sub_comm (f x) (u x ρ)]; exact (tendsto_const_nhds.sub hx_lim).abs
    exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp h1
  exact le_of_tendsto hlim
    (eventually_of_mem (Ioo_mem_nhdsGT hρ) fun ε hε ↦ hseg ε hε.1 hε.2)

/-- Horizontal directional derivative bound for harmonic `u` along `y + θ • (x - y)` at height
`ρ > 0`. -/
private lemma horiz_hasDerivAt_bound {u : E → ℝ → ℝ}
    (hu_harm : IsHarmonicOnUpperHalfSpace u) (x y : E) {ρ : ℝ} (hρ : 0 < ρ) (θ : ℝ) :
    HasDerivAt (fun τ : ℝ ↦ u (y + τ • (x - y)) ρ)
        (fderiv ℝ (toUpperHalfSpace u) (WithLp.toLp 2 (y + θ • (x - y), ρ))
          (WithLp.toLp 2 (x - y, (0 : ℝ)))) θ ∧
      |fderiv ℝ (toUpperHalfSpace u) (WithLp.toLp 2 (y + θ • (x - y), ρ))
          (WithLp.toLp 2 (x - y, (0 : ℝ)))| ≤
        ‖x - y‖ * Real.sqrt (totalGradNormSq u (y + θ • (x - y)) ρ) := by
  have hpath : HasDerivAt (fun τ : ℝ ↦ WithLp.toLp 2 (y + τ • (x - y), ρ))
      (WithLp.toLp 2 (x - y, (0 : ℝ))) θ := by
    let jx : E →L[ℝ] WithLp 2 (E × ℝ) :=
      (WithLp.prodContinuousLinearEquiv 2 ℝ E ℝ).symm.toContinuousLinearMap.comp
        (ContinuousLinearMap.inl ℝ E ℝ)
    have h1 : HasDerivAt (fun τ : ℝ ↦ y + τ • (x - y)) (x - y) θ := by
      simpa using ((hasDerivAt_id θ).smul_const (x - y)).const_add y
    have h2 : HasDerivAt (fun τ : ℝ ↦ jx (y + τ • (x - y)) + WithLp.toLp 2 ((0 : E), ρ))
        (jx (x - y)) θ :=
      ((jx.hasFDerivAt (x := y + θ • (x - y))).comp_hasDerivAt θ h1).add_const
        (WithLp.toLp 2 ((0 : E), ρ))
    have hfun : (fun τ : ℝ ↦ jx (y + τ • (x - y)) + WithLp.toLp 2 ((0 : E), ρ)) =
        fun τ ↦ WithLp.toLp 2 (y + τ • (x - y), ρ) :=
      funext fun τ ↦ withLp_ext_qc (by simp [jx]) (by simp [jx])
    have hv : jx (x - y) = WithLp.toLp 2 (x - y, (0 : ℝ)) :=
      withLp_ext_qc (by simp [jx]) (by simp [jx])
    rwa [hfun, hv] at h2
  have hhd : HasDerivAt (fun τ : ℝ ↦ u (y + τ • (x - y)) ρ)
      (fderiv ℝ (toUpperHalfSpace u) (WithLp.toLp 2 (y + θ • (x - y), ρ))
        (WithLp.toLp 2 (x - y, (0 : ℝ)))) θ := by
    have hfn : (fun τ : ℝ ↦ u (y + τ • (x - y)) ρ) =
        toUpperHalfSpace u ∘ fun τ ↦ WithLp.toLp 2 (y + τ • (x - y), ρ) := rfl
    rw [hfn]
    exact ((hu_harm (WithLp.toLp 2 (y + θ • (x - y), ρ)) hρ).1.differentiableAt
      (by norm_num)).hasFDerivAt.comp_hasDerivAt θ hpath
  refine ⟨hhd, ?_⟩
  rw [sqrt_totalGradNormSq, mul_comm, ← Real.norm_eq_abs]
  have ha := (fderiv ℝ (toUpperHalfSpace u) (WithLp.toLp 2 (y + θ • (x - y), ρ))).le_opNorm
    (WithLp.toLp 2 (x - y, (0 : ℝ)))
  simpa using ha

/-- Horizontal FTC bound for harmonic `u` at height `ρ > 0`:
`|u x ρ - u y ρ| ≤ ‖x - y‖ * ∫_0^1 |∇u(y + θ(x - y), ρ)| dθ`. -/
private lemma horiz_diff_le_lintegral {u : E → ℝ → ℝ}
    (hu_harm : IsHarmonicOnUpperHalfSpace u)
    (hgrad_cont : ContinuousOn (fun p : E × ℝ ↦ Real.sqrt (totalGradNormSq u p.1 p.2))
      (Set.univ ×ˢ Ioi (0 : ℝ)))
    (x y : E) {ρ : ℝ} (hρ : 0 < ρ) :
    ENNReal.ofReal |u x ρ - u y ρ| ≤
      ENNReal.ofReal ‖x - y‖ * ∫⁻ θ in Ioo (0 : ℝ) 1,
        ENNReal.ofReal (Real.sqrt (totalGradNormSq u (y + θ • (x - y)) ρ)) := by
  let g : ℝ → ℝ := fun θ ↦
    fderiv ℝ (toUpperHalfSpace u) (WithLp.toLp 2 (y + θ • (x - y), ρ))
      (WithLp.toLp 2 (x - y, (0 : ℝ)))
  have hseg_cont : Continuous (fun τ : ℝ ↦ (y + τ • (x - y), ρ)) :=
    (continuous_const.add (continuous_id.smul continuous_const)).prodMk continuous_const
  have hg_cont : Continuous g := by
    have hf : ContinuousOn (fderiv ℝ (toUpperHalfSpace u)) (upperHalfSpaceSet E) :=
      hu_harm.contDiffOn.continuousOn_fderiv_of_isOpen (isOpen_upperHalfSpaceSet E) (by norm_num)
    have hγ : Continuous (fun τ : ℝ ↦ WithLp.toLp 2 (y + τ • (x - y), ρ)) :=
      (WithLp.prodContinuousLinearEquiv 2 ℝ E ℝ).symm.continuous.comp hseg_cont
    exact (hf.comp_continuous hγ fun _ ↦ hρ).clm_apply continuous_const
  have hftc : u x ρ - u y ρ = ∫ θ in (0 : ℝ)..1, g θ := by
    have h1 := (intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := (1 : ℝ))
      (fun θ _ ↦ (horiz_hasDerivAt_bound hu_harm x y hρ θ).1)
      (hg_cont.intervalIntegrable 0 1)).symm
    have hφ1 : u (y + (1 : ℝ) • (x - y)) ρ = u x ρ := by rw [one_smul, add_sub_cancel]
    have hφ0 : u (y + (0 : ℝ) • (x - y)) ρ = u y ρ := by rw [zero_smul, add_zero]
    rwa [hφ1, hφ0] at h1
  have hcont_g : Continuous (fun θ : ℝ ↦
      Real.sqrt (totalGradNormSq u (y + θ • (x - y)) ρ)) :=
    hgrad_cont.comp_continuous (f := fun τ : ℝ ↦ (y + τ • (x - y), ρ)) hseg_cont
      fun _ ↦ ⟨mem_univ _, hρ⟩
  have hint_g : IntegrableOn
      (fun θ : ℝ ↦ Real.sqrt (totalGradNormSq u (y + θ • (x - y)) ρ))
      (Ioo (0 : ℝ) 1) volume :=
    hcont_g.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hreal : |u x ρ - u y ρ| ≤ ‖x - y‖ * ∫ θ in Ioo (0 : ℝ) 1,
      Real.sqrt (totalGradNormSq u (y + θ • (x - y)) ρ) := by
    rw [hftc, intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
      ← integral_const_mul, ← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans ?_
    exact setIntegral_mono_on (hg_cont.norm.integrableOn_Icc.mono_set Ioo_subset_Icc_self)
      (hint_g.const_mul _) measurableSet_Ioo
      fun θ _ ↦ (horiz_hasDerivAt_bound hu_harm x y hρ θ).2
  calc ENNReal.ofReal |u x ρ - u y ρ|
    _ ≤ ENNReal.ofReal (‖x - y‖ * ∫ θ in Ioo (0 : ℝ) 1,
          Real.sqrt (totalGradNormSq u (y + θ • (x - y)) ρ)) := ENNReal.ofReal_le_ofReal hreal
    _ = ENNReal.ofReal ‖x - y‖ * ∫⁻ θ in Ioo (0 : ℝ) 1,
          ENNReal.ofReal (Real.sqrt (totalGradNormSq u (y + θ • (x - y)) ρ)) := by
        rw [ENNReal.ofReal_mul (norm_nonneg _),
          ofReal_integral_eq_lintegral_ofReal hint_g (.of_forall fun _ ↦ Real.sqrt_nonneg _)]

end FTCBounds

section ConverseQSpaceCarleson

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private lemma ennrpow_sq_half_qc (x : ℝ≥0∞) : (x ^ 2) ^ (1 / 2 : ℝ) = x := by
  rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num

private lemma ennrpow_half_sq_qc (x : ℝ≥0∞) : (x ^ (1 / 2 : ℝ)) ^ 2 = x := by
  rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num

private lemma ofReal_rpow_half_eq_sqrt_qc {a : ℝ} (ha : 0 ≤ a) :
    ENNReal.ofReal a ^ (1 / 2 : ℝ) = ENNReal.ofReal (Real.sqrt a) := by
  rw [ENNReal.ofReal_rpow_of_nonneg ha (by positivity), ← Real.sqrt_eq_rpow]

private lemma indicator_comp_eq_qc {α β γ : Type*} [Zero γ] (g : α → β) (s : Set β)
    (f : α → β → γ) :
    (fun a ↦ s.indicator (f a) (g a)) = {a | g a ∈ s}.indicator (fun a ↦ f a (g a)) := by
  ext a; by_cases h : g a ∈ s
  · rw [indicator_of_mem h, indicator_of_mem (s := {a | g a ∈ s}) h]
  · rw [indicator_of_notMem h, indicator_of_notMem (s := {a | g a ∈ s}) h]

/-- Vertical double-integral bound via polar coordinates and the 1D Hardy inequality. -/
private lemma vertical_doubleIntegral_le [Nontrivial E] {β : ℝ} (hβ0 : 0 < β)
    {G : E → ℝ → ℝ} (hG_meas : Measurable (fun p : E × ℝ ↦ G p.1 p.2))
    (hG_nn : ∀ x s, 0 ≤ G x s) (x₀ : E) {R : ℝ} (hR : 0 < R) :
    ∫⁻ x in ball x₀ R, ∫⁻ y in ball x₀ R,
        ENNReal.ofReal (‖x - y‖ ^ (-((finrank ℝ E : ℝ) + 2 * β))) *
          (∫⁻ s in Ioo (0 : ℝ) ‖x - y‖, ENNReal.ofReal (G x s)) ^ 2 ≤
      (volume : Measure E).toSphere Set.univ * ENNReal.ofReal ((1 / β) ^ 2) *
        ∫⁻ z in ball x₀ (2 * R), ∫⁻ s in Ioo (0 : ℝ) (2 * R),
          ENNReal.ofReal (G z s ^ 2 * s ^ (1 - 2 * β)) := by
  set n : ℝ := (finrank ℝ E : ℝ)
  have hinner_x (x : E) (hx : x ∈ ball x₀ R) :
      ∫⁻ y in ball x₀ R, ENNReal.ofReal (‖x - y‖ ^ (-(n + 2 * β))) *
        (∫⁻ s in Ioo (0 : ℝ) ‖x - y‖, ENNReal.ofReal (G x s)) ^ 2 ≤
      (volume : Measure E).toSphere Set.univ * ENNReal.ofReal ((1 / β) ^ 2) *
        ∫⁻ s in Ioo (0 : ℝ) (2 * R), ENNReal.ofReal (G x s ^ 2 * s ^ (1 - 2 * β)) := by
    have hsub : ball x₀ R ⊆ ball x (2 * R) := fun y hy ↦ by
      rw [mem_ball, dist_eq_norm] at hx hy ⊢
      have : y - x = (y - x₀) - (x - x₀) := by abel
      rw [this]; exact (norm_sub_le _ _).trans_lt (by linarith)
    let F : ℝ → ℝ≥0∞ := fun r ↦
      ENNReal.ofReal (r ^ (-(n + 2 * β))) *
        (∫⁻ s in Ioo (0 : ℝ) r, ENNReal.ofReal (G x s)) ^ 2
    have hF_meas : Measurable F := by
      have h1 : Measurable (fun r : ℝ ↦ ENNReal.ofReal (r ^ (-(n + 2 * β)))) :=
        (measurable_id.pow_const _).ennreal_ofReal
      have h2 : Measurable (fun r : ℝ ↦
          ∫⁻ s in Ioo (0 : ℝ) r, ENNReal.ofReal (G x s)) := by
        have hset : MeasurableSet {p : ℝ × ℝ | p.2 ∈ Ioo (0 : ℝ) p.1} :=
          (measurableSet_lt measurable_const measurable_snd).inter
            (measurableSet_lt measurable_snd measurable_fst)
        have hrew : (fun p : ℝ × ℝ ↦ (Ioo (0 : ℝ) p.1).indicator
              (fun s ↦ ENNReal.ofReal (G x s)) p.2) =
            {p : ℝ × ℝ | p.2 ∈ Ioo (0 : ℝ) p.1}.indicator
              (fun p ↦ ENNReal.ofReal (G x p.2)) := by
          ext p; by_cases hp : p.2 ∈ Ioo (0 : ℝ) p.1
          · rw [indicator_of_mem hp,
              indicator_of_mem (s := {q : ℝ × ℝ | q.2 ∈ Ioo (0 : ℝ) q.1}) hp]
          · rw [indicator_of_notMem hp,
              indicator_of_notMem (s := {q : ℝ × ℝ | q.2 ∈ Ioo (0 : ℝ) q.1}) hp]
        have hm : Measurable (fun p : ℝ × ℝ ↦
            (Ioo (0 : ℝ) p.1).indicator (fun s ↦ ENNReal.ofReal (G x s)) p.2) := by
          rw [hrew]
          exact ((hG_meas.comp (measurable_const.prodMk measurable_snd)).ennreal_ofReal).indicator
            hset
        have hrew2 : (fun r : ℝ ↦ ∫⁻ s in Ioo (0 : ℝ) r, ENNReal.ofReal (G x s)) =
            fun r ↦ ∫⁻ s, (Ioo (0 : ℝ) r).indicator (fun s ↦ ENNReal.ofReal (G x s)) s :=
          funext fun r ↦ (lintegral_indicator measurableSet_Ioo _).symm
        rw [hrew2]; exact hm.lintegral_prod_right'
      exact h1.mul (h2.pow_const 2)
    have htrans : ∫⁻ y in ball x (2 * R), F ‖x - y‖ =
        ∫⁻ h in ball (0 : E) (2 * R), F ‖h‖ := by
      rw [← lintegral_indicator measurableSet_ball, ← lintegral_indicator measurableSet_ball,
        ← lintegral_sub_left_eq_self ((ball x (2 * R)).indicator (fun y ↦ F ‖x - y‖)) x]
      refine lintegral_congr fun h ↦ ?_
      have hmem : x - h ∈ ball x (2 * R) ↔ h ∈ ball (0 : E) (2 * R) := by
        simp [mem_ball, dist_eq_norm]
      by_cases hh : h ∈ ball (0 : E) (2 * R) <;> simp [hh, hmem]
    have hpol := setLIntegral_ball_zero_radial (E := E) (R := 2 * R) hF_meas
    have hrew_r :
        ∫⁻ r in Ioo (0 : ℝ) (2 * R), ENNReal.ofReal (r ^ (finrank ℝ E - 1)) * F r =
        ∫⁻ r in Ioo (0 : ℝ) (2 * R), ENNReal.ofReal (r ^ (-(1 + 2 * β))) *
          (∫⁻ s in Ioo (0 : ℝ) r, ENNReal.ofReal (G x s)) ^ 2 := by
      refine setLIntegral_congr_fun measurableSet_Ioo fun r hr ↦ ?_
      dsimp only [F]
      rw [← mul_assoc, ← ENNReal.ofReal_mul (pow_nonneg hr.1.le _)]
      congr 2
      have hne : 1 ≤ finrank ℝ E := Module.finrank_pos
      rw [← Real.rpow_natCast r (finrank ℝ E - 1), ← Real.rpow_add hr.1,
        Nat.cast_sub hne, Nat.cast_one]
      congr 1; ring
    have hhardy := lintegral_hardy_Ioo hβ0 (R := 2 * R) (hG_nn x)
      (hG_meas.comp (measurable_const.prodMk measurable_id)).aemeasurable
    calc ∫⁻ y in ball x₀ R, ENNReal.ofReal (‖x - y‖ ^ (-(n + 2 * β))) *
            (∫⁻ s in Ioo (0 : ℝ) ‖x - y‖, ENNReal.ofReal (G x s)) ^ 2
      _ ≤ ∫⁻ y in ball x (2 * R), F ‖x - y‖ := lintegral_mono_set hsub
      _ = (volume : Measure E).toSphere Set.univ *
            ∫⁻ r in Ioo (0 : ℝ) (2 * R), ENNReal.ofReal (r ^ (-(1 + 2 * β))) *
              (∫⁻ s in Ioo (0 : ℝ) r, ENNReal.ofReal (G x s)) ^ 2 := by
          rw [htrans, hpol, hrew_r]
      _ ≤ (volume : Measure E).toSphere Set.univ * (ENNReal.ofReal ((1 / β) ^ 2) *
            ∫⁻ s in Ioo (0 : ℝ) (2 * R), ENNReal.ofReal (G x s ^ 2 * s ^ (1 - 2 * β))) :=
          mul_le_mul_right hhardy _
      _ = _ := by rw [mul_assoc]
  have hconst_ne : (volume : Measure E).toSphere Set.univ * ENNReal.ofReal ((1 / β) ^ 2) ≠ ⊤ :=
    ENNReal.mul_ne_top (measure_ne_top _ _) ENNReal.ofReal_ne_top
  calc ∫⁻ x in ball x₀ R, ∫⁻ y in ball x₀ R,
          ENNReal.ofReal (‖x - y‖ ^ (-(n + 2 * β))) *
            (∫⁻ s in Ioo (0 : ℝ) ‖x - y‖, ENNReal.ofReal (G x s)) ^ 2
    _ ≤ ∫⁻ x in ball x₀ R,
          ((volume : Measure E).toSphere Set.univ * ENNReal.ofReal ((1 / β) ^ 2)) *
            ∫⁻ s in Ioo (0 : ℝ) (2 * R), ENNReal.ofReal (G x s ^ 2 * s ^ (1 - 2 * β)) :=
        setLIntegral_mono' measurableSet_ball hinner_x
    _ = ((volume : Measure E).toSphere Set.univ * ENNReal.ofReal ((1 / β) ^ 2)) *
          ∫⁻ x in ball x₀ R, ∫⁻ s in Ioo (0 : ℝ) (2 * R),
            ENNReal.ofReal (G x s ^ 2 * s ^ (1 - 2 * β)) :=
        lintegral_const_mul' _ _ hconst_ne
    _ ≤ _ := mul_le_mul_right (lintegral_mono_set (ball_subset_ball (by linarith))) _

/-- Horizontal double-integral bound via `x = y + h`, ball convexity, and polar coordinates. -/
private lemma horiz_doubleIntegral_le [Nontrivial E] (β : ℝ)
    {G : E → ℝ → ℝ} (hG_meas : Measurable (fun p : E × ℝ ↦ G p.1 p.2))
    (x₀ : E) {R : ℝ} (hR : 0 < R) :
    ∫⁻ x in ball x₀ R, ∫⁻ y in ball x₀ R,
        ENNReal.ofReal (‖x - y‖ ^ (2 - (finrank ℝ E : ℝ) - 2 * β)) *
          ∫⁻ θ in Ioo (0 : ℝ) 1, ENNReal.ofReal (G (y + θ • (x - y)) ‖x - y‖ ^ 2) ≤
      (volume : Measure E).toSphere Set.univ *
        ∫⁻ z in ball x₀ (2 * R), ∫⁻ ρ in Ioo (0 : ℝ) (2 * R),
          ENNReal.ofReal (G z ρ ^ 2 * ρ ^ (1 - 2 * β)) := by
  set n : ℝ := (finrank ℝ E : ℝ)
  have hstepA : ∫⁻ x in ball x₀ R, ∫⁻ y in ball x₀ R,
        ENNReal.ofReal (‖x - y‖ ^ (2 - n - 2 * β)) *
          ∫⁻ θ in Ioo (0 : ℝ) 1, ENNReal.ofReal (G (y + θ • (x - y)) ‖x - y‖ ^ 2) ≤
      ∫⁻ h in ball (0 : E) (2 * R), ENNReal.ofReal (‖h‖ ^ (2 - n - 2 * β)) *
        ∫⁻ z in ball x₀ R, ENNReal.ofReal (G z ‖h‖ ^ 2) := by
    have hm_swap_xy : AEMeasurable (fun p : E × E ↦
        ENNReal.ofReal (‖p.1 - p.2‖ ^ (2 - n - 2 * β)) *
          ∫⁻ θ in Ioo (0 : ℝ) 1,
            ENNReal.ofReal (G (p.2 + θ • (p.1 - p.2)) ‖p.1 - p.2‖ ^ 2))
        ((volume.restrict (ball x₀ R)).prod (volume.restrict (ball x₀ R))) := by
      have hm1 : Measurable (fun p : E × E ↦
          ENNReal.ofReal (‖p.1 - p.2‖ ^ (2 - n - 2 * β))) :=
        ((continuous_fst.sub continuous_snd).norm.measurable.pow_const _).ennreal_ofReal
      have hm2 : Measurable (fun p : E × E ↦ ∫⁻ θ in Ioo (0 : ℝ) 1,
          ENNReal.ofReal (G (p.2 + θ • (p.1 - p.2)) ‖p.1 - p.2‖ ^ 2)) := by
        have harg : Measurable (fun q : (E × E) × ℝ ↦
            ((q.1.2 + q.2 • (q.1.1 - q.1.2) : E), ‖q.1.1 - q.1.2‖)) :=
          ((measurable_snd.comp measurable_fst).add
            (measurable_snd.smul ((measurable_fst.comp measurable_fst).sub
              (measurable_snd.comp measurable_fst)))).prodMk
            (continuous_norm.measurable.comp ((measurable_fst.comp measurable_fst).sub
              (measurable_snd.comp measurable_fst)))
        exact ((hG_meas.comp harg).pow_const 2).ennreal_ofReal.lintegral_prod_right'
      exact (hm1.mul hm2).aemeasurable
    rw [lintegral_lintegral_swap hm_swap_xy]
    have htrans_y (y : E) (hy : y ∈ ball x₀ R) :
        ∫⁻ x in ball x₀ R, ENNReal.ofReal (‖x - y‖ ^ (2 - n - 2 * β)) *
            ∫⁻ θ in Ioo (0 : ℝ) 1, ENNReal.ofReal (G (y + θ • (x - y)) ‖x - y‖ ^ 2) =
        ∫⁻ h in ball (0 : E) (2 * R),
          (ball x₀ R).indicator (fun _ ↦
            ENNReal.ofReal (‖h‖ ^ (2 - n - 2 * β)) * ∫⁻ θ in Ioo (0 : ℝ) 1,
              ENNReal.ofReal (G (y + θ • h) ‖h‖ ^ 2)) (y + h) := by
      rw [← lintegral_indicator measurableSet_ball, ← lintegral_indicator measurableSet_ball,
        ← lintegral_add_left_eq_self ((ball x₀ R).indicator fun x ↦
          ENNReal.ofReal (‖x - y‖ ^ (2 - n - 2 * β)) * ∫⁻ θ in Ioo (0 : ℝ) 1,
            ENNReal.ofReal (G (y + θ • (x - y)) ‖x - y‖ ^ 2)) y]
      refine lintegral_congr fun h ↦ ?_
      by_cases hyh : y + h ∈ ball x₀ R
      · have hh2R : h ∈ ball (0 : E) (2 * R) := by
          rw [mem_ball, dist_eq_norm] at hy hyh; rw [mem_ball_zero_iff]
          have : h = (y + h - x₀) - (y - x₀) := by abel
          rw [this]; exact (norm_sub_le _ _).trans_lt (by linarith)
        simp [hyh, hh2R]
      · by_cases hh2R : h ∈ ball (0 : E) (2 * R) <;> simp [hyh, hh2R]
    rw [setLIntegral_congr_fun measurableSet_ball htrans_y]
    have hswap_yh : AEMeasurable (fun p : E × E ↦
        (ball x₀ R).indicator (fun _ ↦ ENNReal.ofReal (‖p.2‖ ^ (2 - n - 2 * β)) *
          ∫⁻ θ in Ioo (0 : ℝ) 1,
            ENNReal.ofReal (G (p.1 + θ • p.2) ‖p.2‖ ^ 2)) (p.1 + p.2))
        ((volume.restrict (ball x₀ R)).prod (volume.restrict (ball (0 : E) (2 * R)))) := by
      have hm1 : Measurable (fun p : E × E ↦
          ENNReal.ofReal (‖p.2‖ ^ (2 - n - 2 * β)) *
            ∫⁻ θ in Ioo (0 : ℝ) 1, ENNReal.ofReal (G (p.1 + θ • p.2) ‖p.2‖ ^ 2)) := by
        have ha : Measurable (fun p : E × E ↦ ENNReal.ofReal (‖p.2‖ ^ (2 - n - 2 * β))) :=
          ((continuous_norm.measurable.comp measurable_snd).pow_const _).ennreal_ofReal
        have hb : Measurable (fun p : E × E ↦
            ∫⁻ θ in Ioo (0 : ℝ) 1, ENNReal.ofReal (G (p.1 + θ • p.2) ‖p.2‖ ^ 2)) := by
          have harg : Measurable (fun q : (E × E) × ℝ ↦
              ((q.1.1 + q.2 • q.1.2 : E), ‖q.1.2‖)) :=
            ((measurable_fst.comp measurable_fst).add
              (measurable_snd.smul (measurable_snd.comp measurable_fst))).prodMk
              (continuous_norm.measurable.comp (measurable_snd.comp measurable_fst))
          exact ((hG_meas.comp harg).pow_const 2).ennreal_ofReal.lintegral_prod_right'
        exact ha.mul hb
      have hset : MeasurableSet {p : E × E | p.1 + p.2 ∈ ball x₀ R} :=
        measurableSet_ball.preimage (measurable_fst.add measurable_snd)
      have hrew := indicator_comp_eq_qc (fun p : E × E ↦ p.1 + p.2) (ball x₀ R)
        (fun p _ ↦ ENNReal.ofReal (‖p.2‖ ^ (2 - n - 2 * β)) *
          ∫⁻ θ in Ioo (0 : ℝ) 1, ENNReal.ofReal (G (p.1 + θ • p.2) ‖p.2‖ ^ 2))
      rw [hrew]; exact (hm1.indicator hset).aemeasurable
    rw [lintegral_lintegral_swap hswap_yh]
    refine setLIntegral_mono' measurableSet_ball fun h _ ↦ ?_
    have hfactor : ∫⁻ y in ball x₀ R, (ball x₀ R).indicator (fun _ ↦
          ENNReal.ofReal (‖h‖ ^ (2 - n - 2 * β)) *
            ∫⁻ θ in Ioo (0 : ℝ) 1, ENNReal.ofReal (G (y + θ • h) ‖h‖ ^ 2)) (y + h) =
        ENNReal.ofReal (‖h‖ ^ (2 - n - 2 * β)) *
          ∫⁻ y in ball x₀ R, ∫⁻ θ in Ioo (0 : ℝ) 1, (ball x₀ R).indicator
            (fun _ ↦ ENNReal.ofReal (G (y + θ • h) ‖h‖ ^ 2)) (y + h) := by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine setLIntegral_congr_fun measurableSet_ball fun y _ ↦ ?_
      by_cases hyh : y + h ∈ ball x₀ R <;> simp [hyh]
    rw [hfactor]
    refine mul_le_mul_right ?_ _
    have hm_yθ : AEMeasurable (fun p : E × ℝ ↦ (ball x₀ R).indicator
          (fun _ ↦ ENNReal.ofReal (G (p.1 + p.2 • h) ‖h‖ ^ 2)) (p.1 + h))
        ((volume.restrict (ball x₀ R)).prod (volume.restrict (Ioo (0 : ℝ) 1))) := by
      have harg : Measurable (fun p : E × ℝ ↦ ((p.1 + p.2 • h : E), ‖h‖)) :=
        (measurable_fst.add (measurable_snd.smul measurable_const)).prodMk measurable_const
      have hset : MeasurableSet {p : E × ℝ | p.1 + h ∈ ball x₀ R} :=
        measurableSet_ball.preimage (measurable_fst.add measurable_const)
      have hrew := indicator_comp_eq_qc (fun p : E × ℝ ↦ p.1 + h) (ball x₀ R)
        (fun p _ ↦ ENNReal.ofReal (G (p.1 + p.2 • h) ‖h‖ ^ 2))
      rw [hrew]
      exact (((hG_meas.comp harg).pow_const 2).ennreal_ofReal.indicator hset).aemeasurable
    rw [lintegral_lintegral_swap hm_yθ]
    have hθ_le (θ : ℝ) (hθ : θ ∈ Ioo (0 : ℝ) 1) :
        ∫⁻ y in ball x₀ R, (ball x₀ R).indicator
            (fun _ ↦ ENNReal.ofReal (G (y + θ • h) ‖h‖ ^ 2)) (y + h) ≤
          ∫⁻ z in ball x₀ R, ENNReal.ofReal (G z ‖h‖ ^ 2) := by
      rw [← lintegral_indicator measurableSet_ball, ← lintegral_indicator measurableSet_ball,
        ← lintegral_add_right_eq_self ((ball x₀ R).indicator fun z ↦
          ENNReal.ofReal (G z ‖h‖ ^ 2)) (θ • h)]
      refine lintegral_mono fun y ↦ ?_
      by_cases hy : y ∈ ball x₀ R
      · by_cases hyh : y + h ∈ ball x₀ R
        · have hconv : y + θ • h ∈ ball x₀ R := by
            have h1 : y + θ • h = (1 - θ) • y + θ • (y + h) := by module
            rw [h1]
            exact (convex_ball x₀ R) hy hyh (sub_nonneg.mpr hθ.2.le) hθ.1.le (by ring)
          simp [hy, hyh, hconv]
        · simp [hy, hyh]
      · simp [hy]
    calc ∫⁻ θ in Ioo (0 : ℝ) 1, ∫⁻ y in ball x₀ R, (ball x₀ R).indicator
            (fun _ ↦ ENNReal.ofReal (G (y + θ • h) ‖h‖ ^ 2)) (y + h)
      _ ≤ ∫⁻ _ in Ioo (0 : ℝ) 1,
            ∫⁻ z in ball x₀ R, ENNReal.ofReal (G z ‖h‖ ^ 2) :=
          setLIntegral_mono' measurableSet_Ioo hθ_le
      _ = ∫⁻ z in ball x₀ R, ENNReal.ofReal (G z ‖h‖ ^ 2) := by
          rw [setLIntegral_const, Real.volume_Ioo, sub_zero, ENNReal.ofReal_one, mul_one]
  let H : ℝ → ℝ≥0∞ := fun ρ ↦ ENNReal.ofReal (ρ ^ (2 - n - 2 * β)) *
    ∫⁻ z in ball x₀ R, ENNReal.ofReal (G z ρ ^ 2)
  have hH_meas : Measurable H := by
    have hm1 : Measurable (fun ρ : ℝ ↦ ENNReal.ofReal (ρ ^ (2 - n - 2 * β))) :=
      (measurable_id.pow_const _).ennreal_ofReal
    have hm2 : Measurable (fun ρ : ℝ ↦ ∫⁻ z in ball x₀ R, ENNReal.ofReal (G z ρ ^ 2)) :=
      ((hG_meas.comp (measurable_snd.prodMk measurable_fst)).pow_const
        2).ennreal_ofReal.lintegral_prod_right'
    exact hm1.mul hm2
  have hpolH := setLIntegral_ball_zero_radial (E := E) (R := 2 * R) hH_meas
  have hrew_H :
      ∫⁻ ρ in Ioo (0 : ℝ) (2 * R), ENNReal.ofReal (ρ ^ (finrank ℝ E - 1)) * H ρ =
      ∫⁻ z in ball x₀ R, ∫⁻ ρ in Ioo (0 : ℝ) (2 * R),
        ENNReal.ofReal (G z ρ ^ 2 * ρ ^ (1 - 2 * β)) := by
    have h1 : ∫⁻ ρ in Ioo (0 : ℝ) (2 * R), ENNReal.ofReal (ρ ^ (finrank ℝ E - 1)) * H ρ =
        ∫⁻ ρ in Ioo (0 : ℝ) (2 * R), ∫⁻ z in ball x₀ R,
          ENNReal.ofReal (G z ρ ^ 2 * ρ ^ (1 - 2 * β)) := by
      refine setLIntegral_congr_fun measurableSet_Ioo fun ρ hρ ↦ ?_
      dsimp only [H]
      rw [← mul_assoc, ← ENNReal.ofReal_mul (pow_nonneg hρ.1.le _),
        ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine setLIntegral_congr_fun measurableSet_ball fun z _ ↦ ?_
      rw [← ENNReal.ofReal_mul (mul_nonneg (pow_nonneg hρ.1.le _) (Real.rpow_nonneg hρ.1.le _))]
      congr 1
      have hne : 1 ≤ finrank ℝ E := Module.finrank_pos
      have hrp : ρ ^ (finrank ℝ E - 1) * ρ ^ (2 - n - 2 * β) = ρ ^ (1 - 2 * β) := by
        rw [← Real.rpow_natCast ρ (finrank ℝ E - 1), ← Real.rpow_add hρ.1,
          Nat.cast_sub hne, Nat.cast_one]
        congr 1; ring
      rw [hrp, mul_comm]
    rw [h1]
    have hm_ρz : AEMeasurable
        (fun p : ℝ × E ↦ ENNReal.ofReal (G p.2 p.1 ^ 2 * p.1 ^ (1 - 2 * β)))
        ((volume.restrict (Ioo (0 : ℝ) (2 * R))).prod (volume.restrict (ball x₀ R))) :=
      (((hG_meas.comp (measurable_snd.prodMk measurable_fst)).pow_const 2).mul
        (measurable_fst.pow_const _)).ennreal_ofReal.aemeasurable
    exact lintegral_lintegral_swap hm_ρz
  calc ∫⁻ x in ball x₀ R, ∫⁻ y in ball x₀ R,
          ENNReal.ofReal (‖x - y‖ ^ (2 - n - 2 * β)) *
            ∫⁻ θ in Ioo (0 : ℝ) 1, ENNReal.ofReal (G (y + θ • (x - y)) ‖x - y‖ ^ 2)
    _ ≤ ∫⁻ h in ball (0 : E) (2 * R), H ‖h‖ := hstepA
    _ = (volume : Measure E).toSphere Set.univ *
          ∫⁻ z in ball x₀ R, ∫⁻ ρ in Ioo (0 : ℝ) (2 * R),
            ENNReal.ofReal (G z ρ ^ 2 * ρ ^ (1 - 2 * β)) := by rw [hpolH, hrew_H]
    _ ≤ _ := mul_le_mul_right (lintegral_mono_set (ball_subset_ball (by linarith))) _

/-- Measurability of the vertical term in `(x, y) ∈ E × E`. -/
private lemma measurable_vertical_term (β : ℝ) {G : E → ℝ → ℝ}
    (hG_meas : Measurable (fun p : E × ℝ ↦ G p.1 p.2)) :
    Measurable (fun p : E × E ↦
      ENNReal.ofReal (‖p.1 - p.2‖ ^ (-((finrank ℝ E : ℝ) + 2 * β))) *
        (∫⁻ s in Ioo (0 : ℝ) ‖p.1 - p.2‖, ENNReal.ofReal (G p.1 s)) ^ 2) := by
  have hm1 : Measurable (fun p : E × E ↦
      ENNReal.ofReal (‖p.1 - p.2‖ ^ (-((finrank ℝ E : ℝ) + 2 * β)))) :=
    (((continuous_fst.sub continuous_snd).norm.measurable).pow_const _).ennreal_ofReal
  have hm2 : Measurable (fun p : E × E ↦
      ∫⁻ s in Ioo (0 : ℝ) ‖p.1 - p.2‖, ENNReal.ofReal (G p.1 s)) := by
    let S : Set ((E × E) × ℝ) := {q | q.2 ∈ Ioo (0 : ℝ) ‖q.1.1 - q.1.2‖}
    have hset : MeasurableSet S :=
      (measurableSet_lt measurable_const measurable_snd).inter
        (measurableSet_lt measurable_snd
          ((continuous_fst.sub continuous_snd).norm.measurable.comp measurable_fst))
    have hrew : (fun q : (E × E) × ℝ ↦ (Ioo (0 : ℝ) ‖q.1.1 - q.1.2‖).indicator
          (fun s ↦ ENNReal.ofReal (G q.1.1 s)) q.2) =
        S.indicator (fun q ↦ ENNReal.ofReal (G q.1.1 q.2)) := by
      ext q; by_cases hq : q.2 ∈ Ioo (0 : ℝ) ‖q.1.1 - q.1.2‖
      · rw [indicator_of_mem hq, indicator_of_mem (s := S) hq]
      · rw [indicator_of_notMem hq, indicator_of_notMem (s := S) hq]
    have hrew2 : (fun p : E × E ↦
          ∫⁻ s in Ioo (0 : ℝ) ‖p.1 - p.2‖, ENNReal.ofReal (G p.1 s)) =
        fun p ↦ ∫⁻ s, (Ioo (0 : ℝ) ‖p.1 - p.2‖).indicator
          (fun s ↦ ENNReal.ofReal (G p.1 s)) s :=
      funext fun p ↦ (lintegral_indicator measurableSet_Ioo _).symm
    rw [hrew2]
    exact (hrew ▸ ((hG_meas.comp ((measurable_fst.comp measurable_fst).prodMk
      measurable_snd)).ennreal_ofReal).indicator hset).lintegral_prod_right'
  exact hm1.mul (hm2.pow_const 2)

/-- **Converse Poisson Carleson → `Q_β` Gagliardo bound**
(`\label{prop:uhc-qspace-carleson}`(i)): for `[Nontrivial E]` and `0 < β`, there exists `C > 0`
depending only on `E` and `β` such that every `f ∈ L¹_loc(E)` satisfying the Poisson tail
condition with harmonic `poissonExtension f` obeys
`qSpaceSeminorm β f ≤ C * scaledHarmonicCarlesonSeminorm (-β) (poissonExtension f)`. -/
theorem qSpaceSeminorm_le_scaledHarmonicCarlesonSeminorm [Nontrivial E]
    {β : ℝ} (hβ0 : 0 < β) :
    ∃ C : ℝ, 0 < C ∧ ∀ {f : E → ℝ}, LocallyIntegrable f volume →
      Integrable (fun y : E ↦ (1 + ‖y‖) ^ (-((finrank ℝ E : ℝ) + 1)) * |f y|) volume →
      IsHarmonicOnUpperHalfSpace (poissonExtension f) →
      qSpaceSeminorm β f ≤
        ENNReal.ofReal C * scaledHarmonicCarlesonSeminorm (-β) (poissonExtension f) := by
  set n : ℝ := (finrank ℝ E : ℝ)
  set σ : ℝ := (volume : Measure E).toSphere.real Set.univ
  have hσ_eq : (volume : Measure E).toSphere Set.univ = ENNReal.ofReal σ :=
    (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
  have hσ_nn : 0 ≤ σ := ENNReal.toReal_nonneg
  set C_v : ℝ := σ * (1 / β) ^ 2 * 2 ^ (n - 2 * β)
  set C_h : ℝ := σ * 2 ^ (n - 2 * β)
  set C_sq : ℝ := 3 * (2 * C_v + C_h) + 1
  have hC_v : 0 ≤ C_v := by positivity
  have hC_h : 0 ≤ C_h := by positivity
  have hC_sq : 0 < C_sq := by positivity
  refine ⟨Real.sqrt C_sq, Real.sqrt_pos.mpr hC_sq, fun {f} hf_loc hf_tail hu_harm ↦ ?_⟩
  set u : E → ℝ → ℝ := poissonExtension f
  suffices hsq : qSpaceSeminorm β f ^ 2 ≤
      ENNReal.ofReal C_sq * scaledHarmonicCarlesonSeminorm (-β) u ^ 2 by
    have h := ENNReal.rpow_le_rpow hsq (by positivity : (0 : ℝ) ≤ 1 / 2)
    rwa [ennrpow_sq_half_qc, ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ennrpow_sq_half_qc,
      ofReal_rpow_half_eq_sqrt_qc hC_sq.le] at h
  by_cases htop : scaledHarmonicCarlesonSeminorm (-β) u = ⊤
  · rw [htop, ENNReal.top_pow two_ne_zero, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hC_sq).ne']
    exact le_top
  have hae_lim := ae_tendsto_poissonExtension_of_tail hf_loc hf_tail
  have hgrad_cont : ContinuousOn (fun p : E × ℝ ↦ Real.sqrt (totalGradNormSq u p.1 p.2))
      (Set.univ ×ˢ Ioi (0 : ℝ)) := by
    have hc : ContinuousOn (fun p : E × ℝ ↦
        ‖fderiv ℝ (toUpperHalfSpace u) (WithLp.toLp 2 p)‖) (Set.univ ×ˢ Ioi (0 : ℝ)) :=
      (hu_harm.contDiffOn.continuousOn_fderiv_of_isOpen (isOpen_upperHalfSpaceSet E)
        (by norm_num)).norm.comp
          (WithLp.prodContinuousLinearEquiv 2 ℝ E ℝ).symm.continuous.continuousOn
          fun p (hp : p ∈ Set.univ ×ˢ Ioi (0 : ℝ)) ↦ hp.2
    exact hc.congr fun p _ ↦ sqrt_totalGradNormSq u p.1 p.2
  let G : E → ℝ → ℝ := fun x s ↦
    (Set.univ ×ˢ Ioi (0 : ℝ)).indicator
      (fun p : E × ℝ ↦ Real.sqrt (totalGradNormSq u p.1 p.2)) (x, s)
  have hG_meas : Measurable (fun p : E × ℝ ↦ G p.1 p.2) := by
    classical
    have hU : IsOpen (Set.univ ×ˢ Ioi (0 : ℝ) : Set (E × ℝ)) := isOpen_univ.prod isOpen_Ioi
    refine measurable_of_isOpen fun s hs ↦ ?_
    have hpre : (fun p : E × ℝ ↦ G p.1 p.2) ⁻¹' s =
        ((Set.univ ×ˢ Ioi (0 : ℝ)) ∩
            (fun p : E × ℝ ↦ Real.sqrt (totalGradNormSq u p.1 p.2)) ⁻¹' s) ∪
          (if (0 : ℝ) ∈ s then (Set.univ ×ˢ Ioi (0 : ℝ))ᶜ else ∅) := by
      ext p; by_cases hp : p ∈ Set.univ ×ˢ Ioi (0 : ℝ)
      · simp [G, hp]
      · by_cases h0 : (0 : ℝ) ∈ s <;> simp [G, hp, h0]
    rw [hpre]
    refine (hgrad_cont.isOpen_inter_preimage hU hs).measurableSet.union ?_
    split_ifs
    · exact hU.measurableSet.compl
    · exact MeasurableSet.empty
  have hG_eq (x : E) {s : ℝ} (hs : 0 < s) : G x s = Real.sqrt (totalGradNormSq u x s) := by
    simp [G, hs]
  have hG_nn (x : E) (s : ℝ) : 0 ≤ G x s := by
    by_cases hs : 0 < s
    · rw [hG_eq x hs]; exact Real.sqrt_nonneg _
    · simp [G, hs]
  have hvert_bound (x : E)
      (hx_lim : Tendsto (fun t : ℝ ↦ u x t) (𝓝[>] (0 : ℝ)) (𝓝 (f x)))
      {ρ : ℝ} (hρ : 0 < ρ) :
      ENNReal.ofReal |f x - u x ρ| ≤ ∫⁻ s in Ioo (0 : ℝ) ρ, ENNReal.ofReal (G x s) :=
    (vertical_diff_le_lintegral hu_harm hgrad_cont hx_lim hρ).trans_eq
      (setLIntegral_congr_fun measurableSet_Ioo fun s hs ↦ by rw [hG_eq x hs.1])
  have hhoriz_bound (x y : E) {ρ : ℝ} (hρ : 0 < ρ) :
      ENNReal.ofReal |u x ρ - u y ρ| ≤
        ENNReal.ofReal ‖x - y‖ * ∫⁻ θ in Ioo (0 : ℝ) 1,
          ENNReal.ofReal (G (y + θ • (x - y)) ρ) :=
    (horiz_diff_le_lintegral hu_harm hgrad_cont x y hρ).trans_eq (by
      congr 1; exact setLIntegral_congr_fun measurableSet_Ioo fun θ _ ↦ by rw [hG_eq _ hρ])
  rw [qSpaceSeminorm_sq_le_iff]
  intro x₀ R hR
  have htriple (x y : E) (hx_lim : Tendsto (fun t : ℝ ↦ u x t) (𝓝[>] (0 : ℝ)) (𝓝 (f x)))
      (hy_lim : Tendsto (fun t : ℝ ↦ u y t) (𝓝[>] (0 : ℝ)) (𝓝 (f y))) (hxy : x ≠ y) :
      ENNReal.ofReal (|f x - f y| ^ 2 * ‖x - y‖ ^ (-(n + 2 * β))) ≤
        3 * (ENNReal.ofReal (‖x - y‖ ^ (-(n + 2 * β))) *
          (∫⁻ s in Ioo (0 : ℝ) ‖x - y‖, ENNReal.ofReal (G x s)) ^ 2) +
        3 * (ENNReal.ofReal (‖x - y‖ ^ (-(n + 2 * β))) *
          (∫⁻ s in Ioo (0 : ℝ) ‖x - y‖, ENNReal.ofReal (G y s)) ^ 2) +
        3 * (ENNReal.ofReal (‖x - y‖ ^ (2 - n - 2 * β)) * ∫⁻ θ in Ioo (0 : ℝ) 1,
          ENNReal.ofReal (G (y + θ • (x - y)) ‖x - y‖ ^ 2)) := by
    have hd : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
    have htri : |f x - f y| ^ 2 ≤
        3 * |f x - u x ‖x - y‖| ^ 2 + 3 * |f y - u y ‖x - y‖| ^ 2 +
          3 * |u x ‖x - y‖ - u y ‖x - y‖| ^ 2 := by
      have h1 : |f x - f y| ≤ |f x - u x ‖x - y‖| + |u x ‖x - y‖ - u y ‖x - y‖| +
          |f y - u y ‖x - y‖| := by
        have := abs_sub_le (f x) (u x ‖x - y‖) (f y)
        have := abs_sub_le (u x ‖x - y‖) (u y ‖x - y‖) (f y)
        rw [abs_sub_comm (u y ‖x - y‖) (f y)] at this; linarith
      have hsq := pow_le_pow_left₀ (abs_nonneg _) h1 2
      nlinarith [sq_nonneg (|f x - u x ‖x - y‖| - |u x ‖x - y‖ - u y ‖x - y‖|),
        sq_nonneg (|u x ‖x - y‖ - u y ‖x - y‖| - |f y - u y ‖x - y‖|),
        sq_nonneg (|f y - u y ‖x - y‖| - |f x - u x ‖x - y‖|)]
    have h1 := pow_le_pow_left' (hvert_bound x hx_lim hd) 2
    have h2 := pow_le_pow_left' (hvert_bound y hy_lim hd) 2
    have h3 : ENNReal.ofReal (|u x ‖x - y‖ - u y ‖x - y‖| ^ 2) ≤
        ENNReal.ofReal (‖x - y‖ ^ 2) * ∫⁻ θ in Ioo (0 : ℝ) 1,
          ENNReal.ofReal (G (y + θ • (x - y)) ‖x - y‖ ^ 2) := by
      have h := pow_le_pow_left' (hhoriz_bound x y hd) 2
      rw [← ENNReal.ofReal_pow (abs_nonneg _), mul_pow,
        ← ENNReal.ofReal_pow (norm_nonneg _)] at h
      refine h.trans (mul_le_mul_right ?_ _)
      have hm : AEMeasurable (fun θ : ℝ ↦ ENNReal.ofReal (G (y + θ • (x - y)) ‖x - y‖))
          (volume.restrict (Ioo (0 : ℝ) 1)) :=
        (hG_meas.comp (((continuous_const.add (continuous_id.smul continuous_const)).prodMk
          continuous_const).measurable)).ennreal_ofReal.aemeasurable
      have hcs := pow_le_pow_left' (ENNReal.lintegral_mul_le_Lp_mul_Lq
        (volume.restrict (Ioo (0 : ℝ) 1)) Real.HolderConjugate.two_two aemeasurable_const hm
        (f := fun _ ↦ (1 : ℝ≥0∞))) 2
      rw [mul_pow, ennrpow_half_sq_qc, ennrpow_half_sq_qc] at hcs
      simp_rw [Pi.mul_apply, ENNReal.rpow_two] at hcs
      simp only [one_mul, one_pow, setLIntegral_one, Real.volume_Ioo, sub_zero,
        ENNReal.ofReal_one] at hcs
      refine hcs.trans_eq (setLIntegral_congr_fun measurableSet_Ioo fun θ _ ↦ ?_)
      rw [← ENNReal.ofReal_pow (hG_nn _ _)]
    rw [← ENNReal.ofReal_pow (abs_nonneg _)] at h1 h2
    calc ENNReal.ofReal (|f x - f y| ^ 2 * ‖x - y‖ ^ (-(n + 2 * β)))
      _ ≤ ENNReal.ofReal ((3 * |f x - u x ‖x - y‖| ^ 2 + 3 * |f y - u y ‖x - y‖| ^ 2 +
            3 * |u x ‖x - y‖ - u y ‖x - y‖| ^ 2) * ‖x - y‖ ^ (-(n + 2 * β))) :=
          ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right htri (Real.rpow_nonneg hd.le _))
      _ = 3 * (ENNReal.ofReal (‖x - y‖ ^ (-(n + 2 * β))) *
              ENNReal.ofReal (|f x - u x ‖x - y‖| ^ 2)) +
          3 * (ENNReal.ofReal (‖x - y‖ ^ (-(n + 2 * β))) *
              ENNReal.ofReal (|f y - u y ‖x - y‖| ^ 2)) +
          3 * (ENNReal.ofReal (‖x - y‖ ^ (-(n + 2 * β))) *
              ENNReal.ofReal (|u x ‖x - y‖ - u y ‖x - y‖| ^ 2)) := by
          rw [add_mul, add_mul, ENNReal.ofReal_add (by positivity) (by positivity),
            ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1
          · congr 1 <;> [
              (rw [mul_comm (3 * _), mul_left_comm, ENNReal.ofReal_mul (by norm_num),
                ENNReal.ofReal_mul (Real.rpow_nonneg hd.le _), ENNReal.ofReal_ofNat]);
              (rw [mul_comm (3 * _), mul_left_comm, ENNReal.ofReal_mul (by norm_num),
                ENNReal.ofReal_mul (Real.rpow_nonneg hd.le _), ENNReal.ofReal_ofNat])]
          · rw [mul_comm (3 * _), mul_left_comm, ENNReal.ofReal_mul (by norm_num),
              ENNReal.ofReal_mul (Real.rpow_nonneg hd.le _), ENNReal.ofReal_ofNat]
      _ ≤ 3 * (ENNReal.ofReal (‖x - y‖ ^ (-(n + 2 * β))) *
            (∫⁻ s in Ioo (0 : ℝ) ‖x - y‖, ENNReal.ofReal (G x s)) ^ 2) +
          3 * (ENNReal.ofReal (‖x - y‖ ^ (-(n + 2 * β))) *
            (∫⁻ s in Ioo (0 : ℝ) ‖x - y‖, ENNReal.ofReal (G y s)) ^ 2) +
          3 * (ENNReal.ofReal (‖x - y‖ ^ (-(n + 2 * β))) * (ENNReal.ofReal (‖x - y‖ ^ 2) *
            ∫⁻ θ in Ioo (0 : ℝ) 1,
              ENNReal.ofReal (G (y + θ • (x - y)) ‖x - y‖ ^ 2))) := by
          gcongr
      _ = _ := by
          congr 2; rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.rpow_nonneg hd.le _)]
          congr 2
          rw [← Real.rpow_natCast ‖x - y‖ 2, ← Real.rpow_add hd]; congr 1; push_cast; ring
  have hcarl_2R : ∫⁻ z in ball x₀ (2 * R), ∫⁻ s in Ioo (0 : ℝ) (2 * R),
        ENNReal.ofReal (G z s ^ 2 * s ^ (1 - 2 * β)) ≤
      ENNReal.ofReal ((2 * R) ^ (n - 2 * β)) * scaledHarmonicCarlesonSeminorm (-β) u ^ 2 := by
    have hle := le_scaledHarmonicCarlesonSeminorm_sq (α := -β) (u := u) x₀
      (by positivity : 0 < 2 * R)
    have hinv : ENNReal.ofReal ((2 * R) ^ (n - 2 * β)) *
        ENNReal.ofReal ((2 * R) ^ (-(2 * (-β) + n))) = 1 := by
      rw [← ENNReal.ofReal_mul (Real.rpow_nonneg (by positivity) _),
        ← Real.rpow_add (by positivity), show n - 2 * β + -(2 * (-β) + n) = 0 by ring,
        Real.rpow_zero, ENNReal.ofReal_one]
    have hcongr : ∫⁻ z in ball x₀ (2 * R), ∫⁻ s in Ioo (0 : ℝ) (2 * R),
          ENNReal.ofReal (G z s ^ 2 * s ^ (1 - 2 * β)) =
        ∫⁻ z in ball x₀ (2 * R), ∫⁻ s in Ioo (0 : ℝ) (2 * R),
          ENNReal.ofReal (totalGradNormSq u z s * s ^ (1 + 2 * (-β))) := by
      refine setLIntegral_congr_fun measurableSet_ball fun z _ ↦
        setLIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
      rw [hG_eq z hs.1, Real.sq_sqrt (totalGradNormSq_nonneg _ _ _),
        show 1 - 2 * β = 1 + 2 * (-β) by ring]
    rw [hcongr]
    calc ∫⁻ z in ball x₀ (2 * R), ∫⁻ s in Ioo (0 : ℝ) (2 * R),
            ENNReal.ofReal (totalGradNormSq u z s * s ^ (1 + 2 * (-β)))
      _ = ENNReal.ofReal ((2 * R) ^ (n - 2 * β)) *
            (ENNReal.ofReal ((2 * R) ^ (-(2 * (-β) + n))) *
              ∫⁻ z in ball x₀ (2 * R), ∫⁻ s in Ioo (0 : ℝ) (2 * R),
                ENNReal.ofReal (totalGradNormSq u z s * s ^ (1 + 2 * (-β)))) := by
          rw [← mul_assoc, hinv, one_mul]
      _ ≤ _ := mul_le_mul_right hle _
  have hIV : ∫⁻ x in ball x₀ R, ∫⁻ y in ball x₀ R,
        ENNReal.ofReal (‖x - y‖ ^ (-(n + 2 * β))) *
          (∫⁻ s in Ioo (0 : ℝ) ‖x - y‖, ENNReal.ofReal (G x s)) ^ 2 ≤
      ENNReal.ofReal (C_v * R ^ (n - 2 * β)) * scaledHarmonicCarlesonSeminorm (-β) u ^ 2 := by
    calc ∫⁻ x in ball x₀ R, ∫⁻ y in ball x₀ R,
            ENNReal.ofReal (‖x - y‖ ^ (-(n + 2 * β))) *
              (∫⁻ s in Ioo (0 : ℝ) ‖x - y‖, ENNReal.ofReal (G x s)) ^ 2
      _ ≤ (volume : Measure E).toSphere Set.univ * ENNReal.ofReal ((1 / β) ^ 2) *
            ∫⁻ z in ball x₀ (2 * R), ∫⁻ s in Ioo (0 : ℝ) (2 * R),
              ENNReal.ofReal (G z s ^ 2 * s ^ (1 - 2 * β)) :=
          vertical_doubleIntegral_le hβ0 hG_meas hG_nn x₀ hR
      _ ≤ (ENNReal.ofReal σ * ENNReal.ofReal ((1 / β) ^ 2)) *
            (ENNReal.ofReal ((2 * R) ^ (n - 2 * β)) *
              scaledHarmonicCarlesonSeminorm (-β) u ^ 2) := by
          rw [hσ_eq]; exact mul_le_mul_right hcarl_2R _
      _ = ENNReal.ofReal (C_v * R ^ (n - 2 * β)) * scaledHarmonicCarlesonSeminorm (-β) u ^ 2 := by
          rw [← ENNReal.ofReal_mul hσ_nn, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
            Real.mul_rpow zero_le_two hR.le]
          congr 2; dsimp [C_v]; ring
  have hm_V1_base := measurable_vertical_term β hG_meas
  have hm_V2_base : Measurable (fun p : E × E ↦
      ENNReal.ofReal (‖p.1 - p.2‖ ^ (-(n + 2 * β))) *
        (∫⁻ s in Ioo (0 : ℝ) ‖p.1 - p.2‖, ENNReal.ofReal (G p.2 s)) ^ 2) := by
    have hrew : (fun p : E × E ↦ ENNReal.ofReal (‖p.1 - p.2‖ ^ (-(n + 2 * β))) *
          (∫⁻ s in Ioo (0 : ℝ) ‖p.1 - p.2‖, ENNReal.ofReal (G p.2 s)) ^ 2) =
        (fun p : E × E ↦ ENNReal.ofReal (‖p.1 - p.2‖ ^ (-(n + 2 * β))) *
          (∫⁻ s in Ioo (0 : ℝ) ‖p.1 - p.2‖, ENNReal.ofReal (G p.1 s)) ^ 2) ∘
          Prod.swap := by ext p; simp [norm_sub_rev]
    rw [hrew]; exact hm_V1_base.comp measurable_swap
  have hIV_sym : ∫⁻ x in ball x₀ R, ∫⁻ y in ball x₀ R,
        ENNReal.ofReal (‖x - y‖ ^ (-(n + 2 * β))) *
          (∫⁻ s in Ioo (0 : ℝ) ‖x - y‖, ENNReal.ofReal (G y s)) ^ 2 ≤
      ENNReal.ofReal (C_v * R ^ (n - 2 * β)) * scaledHarmonicCarlesonSeminorm (-β) u ^ 2 := by
    rw [lintegral_lintegral_swap hm_V2_base.aemeasurable]
    exact (setLIntegral_congr_fun measurableSet_ball fun y _ ↦
      setLIntegral_congr_fun measurableSet_ball fun x _ ↦ by rw [norm_sub_rev]).le.trans hIV
  have hIH : ∫⁻ x in ball x₀ R, ∫⁻ y in ball x₀ R,
        ENNReal.ofReal (‖x - y‖ ^ (2 - n - 2 * β)) *
          ∫⁻ θ in Ioo (0 : ℝ) 1, ENNReal.ofReal (G (y + θ • (x - y)) ‖x - y‖ ^ 2) ≤
      ENNReal.ofReal (C_h * R ^ (n - 2 * β)) * scaledHarmonicCarlesonSeminorm (-β) u ^ 2 := by
    calc ∫⁻ x in ball x₀ R, ∫⁻ y in ball x₀ R,
            ENNReal.ofReal (‖x - y‖ ^ (2 - n - 2 * β)) *
              ∫⁻ θ in Ioo (0 : ℝ) 1, ENNReal.ofReal (G (y + θ • (x - y)) ‖x - y‖ ^ 2)
      _ ≤ (volume : Measure E).toSphere Set.univ *
            ∫⁻ z in ball x₀ (2 * R), ∫⁻ ρ in Ioo (0 : ℝ) (2 * R),
              ENNReal.ofReal (G z ρ ^ 2 * ρ ^ (1 - 2 * β)) :=
          horiz_doubleIntegral_le β hG_meas x₀ hR
      _ ≤ ENNReal.ofReal σ *
            (ENNReal.ofReal ((2 * R) ^ (n - 2 * β)) *
              scaledHarmonicCarlesonSeminorm (-β) u ^ 2) := by
          rw [hσ_eq]; exact mul_le_mul_right hcarl_2R _
      _ = ENNReal.ofReal (C_h * R ^ (n - 2 * β)) * scaledHarmonicCarlesonSeminorm (-β) u ^ 2 := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul hσ_nn, Real.mul_rpow zero_le_two hR.le]
          congr 2; dsimp [C_h]; ring
  have hsplit3 : ∀ (A B C : E → E → ℝ≥0∞),
      Measurable (fun p : E × E ↦ A p.1 p.2) → Measurable (fun p : E × E ↦ B p.1 p.2) →
      ∫⁻ x in ball x₀ R, ∫⁻ y in ball x₀ R, (3 * A x y + 3 * B x y + 3 * C x y) =
        3 * (∫⁻ x in ball x₀ R, ∫⁻ y in ball x₀ R, A x y) +
        3 * (∫⁻ x in ball x₀ R, ∫⁻ y in ball x₀ R, B x y) +
        3 * (∫⁻ x in ball x₀ R, ∫⁻ y in ball x₀ R, C x y) := by
    intro A B C hA hB
    have hinner (x : E) :
        ∫⁻ y in ball x₀ R, (3 * A x y + 3 * B x y + 3 * C x y) =
          3 * (∫⁻ y in ball x₀ R, A x y) + 3 * (∫⁻ y in ball x₀ R, B x y) +
          3 * (∫⁻ y in ball x₀ R, C x y) := by
      have hm1 : Measurable (fun y : E ↦ 3 * A x y) :=
        measurable_const.mul (hA.comp (measurable_const.prodMk measurable_id))
      have hm2 : Measurable (fun y : E ↦ 3 * B x y) :=
        measurable_const.mul (hB.comp (measurable_const.prodMk measurable_id))
      rw [lintegral_add_left (f := fun y ↦ 3 * A x y + 3 * B x y) (hm1.add hm2),
        lintegral_add_left hm1, lintegral_const_mul' _ _ (by norm_num),
        lintegral_const_mul' _ _ (by norm_num), lintegral_const_mul' _ _ (by norm_num)]
    simp_rw [hinner]
    have hx1 : Measurable (fun x : E ↦ 3 * ∫⁻ y in ball x₀ R, A x y) :=
      measurable_const.mul (hA.lintegral_prod_right' (ν := volume.restrict (ball x₀ R)))
    have hx2 : Measurable (fun x : E ↦ 3 * ∫⁻ y in ball x₀ R, B x y) :=
      measurable_const.mul (hB.lintegral_prod_right' (ν := volume.restrict (ball x₀ R)))
    rw [lintegral_add_left (f := fun x ↦
        (3 * ∫⁻ y in ball x₀ R, A x y) + (3 * ∫⁻ y in ball x₀ R, B x y)) (hx1.add hx2),
      lintegral_add_left hx1, lintegral_const_mul' _ _ (by norm_num),
      lintegral_const_mul' _ _ (by norm_num), lintegral_const_mul' _ _ (by norm_num)]
  have hdbl : ∫⁻ x in ball x₀ R, ∫⁻ y in ball x₀ R,
        ENNReal.ofReal (|f x - f y| ^ 2 * ‖x - y‖ ^ (-(n + 2 * β))) ≤
      ENNReal.ofReal (C_sq * R ^ (n - 2 * β)) * scaledHarmonicCarlesonSeminorm (-β) u ^ 2 := by
    have hstep_ae : ∫⁻ x in ball x₀ R, ∫⁻ y in ball x₀ R,
          ENNReal.ofReal (|f x - f y| ^ 2 * ‖x - y‖ ^ (-(n + 2 * β))) ≤
        ∫⁻ x in ball x₀ R, ∫⁻ y in ball x₀ R,
          (3 * (ENNReal.ofReal (‖x - y‖ ^ (-(n + 2 * β))) *
              (∫⁻ s in Ioo (0 : ℝ) ‖x - y‖, ENNReal.ofReal (G x s)) ^ 2) +
           3 * (ENNReal.ofReal (‖x - y‖ ^ (-(n + 2 * β))) *
              (∫⁻ s in Ioo (0 : ℝ) ‖x - y‖, ENNReal.ofReal (G y s)) ^ 2) +
           3 * (ENNReal.ofReal (‖x - y‖ ^ (2 - n - 2 * β)) * ∫⁻ θ in Ioo (0 : ℝ) 1,
              ENNReal.ofReal (G (y + θ • (x - y)) ‖x - y‖ ^ 2))) := by
      refine lintegral_mono_ae ?_
      filter_upwards [ae_restrict_of_ae hae_lim] with x hx_lim
      refine lintegral_mono_ae ?_
      filter_upwards [ae_restrict_of_ae hae_lim] with y hy_lim
      by_cases hxy : x = y
      · simp [hxy]
      · exact htriple x y hx_lim hy_lim hxy
    calc ∫⁻ x in ball x₀ R, ∫⁻ y in ball x₀ R,
            ENNReal.ofReal (|f x - f y| ^ 2 * ‖x - y‖ ^ (-(n + 2 * β)))
      _ ≤ 3 * (∫⁻ x in ball x₀ R, ∫⁻ y in ball x₀ R,
                ENNReal.ofReal (‖x - y‖ ^ (-(n + 2 * β))) *
                  (∫⁻ s in Ioo (0 : ℝ) ‖x - y‖, ENNReal.ofReal (G x s)) ^ 2) +
          3 * (∫⁻ x in ball x₀ R, ∫⁻ y in ball x₀ R,
                ENNReal.ofReal (‖x - y‖ ^ (-(n + 2 * β))) *
                  (∫⁻ s in Ioo (0 : ℝ) ‖x - y‖, ENNReal.ofReal (G y s)) ^ 2) +
          3 * (∫⁻ x in ball x₀ R, ∫⁻ y in ball x₀ R,
                ENNReal.ofReal (‖x - y‖ ^ (2 - n - 2 * β)) * ∫⁻ θ in Ioo (0 : ℝ) 1,
                  ENNReal.ofReal (G (y + θ • (x - y)) ‖x - y‖ ^ 2)) :=
          hstep_ae.trans_eq (hsplit3 _ _ _ hm_V1_base hm_V2_base)
      _ ≤ 3 * (ENNReal.ofReal (C_v * R ^ (n - 2 * β)) *
              scaledHarmonicCarlesonSeminorm (-β) u ^ 2) +
          3 * (ENNReal.ofReal (C_v * R ^ (n - 2 * β)) *
              scaledHarmonicCarlesonSeminorm (-β) u ^ 2) +
          3 * (ENNReal.ofReal (C_h * R ^ (n - 2 * β)) *
              scaledHarmonicCarlesonSeminorm (-β) u ^ 2) := by gcongr
      _ ≤ ENNReal.ofReal (C_sq * R ^ (n - 2 * β)) *
            scaledHarmonicCarlesonSeminorm (-β) u ^ 2 := by
          have hR_nn : 0 ≤ R ^ (n - 2 * β) := Real.rpow_nonneg hR.le _
          rw [← mul_assoc (3 : ℝ≥0∞) (ENNReal.ofReal (C_v * R ^ (n - 2 * β))),
            ← mul_assoc (3 : ℝ≥0∞) (ENNReal.ofReal (C_h * R ^ (n - 2 * β))),
            ← add_mul, ← add_mul, show (3 : ℝ≥0∞) = ENNReal.ofReal 3 by norm_num,
            ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
            ← ENNReal.ofReal_add (by positivity) (by positivity),
            ← ENNReal.ofReal_add (by positivity) (by positivity)]
          refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
          dsimp [C_sq]; nlinarith
  calc ENNReal.ofReal (R ^ (2 * β - n)) *
        ∫⁻ x in ball x₀ R, ∫⁻ y in ball x₀ R,
          ENNReal.ofReal (|f x - f y| ^ 2 * ‖x - y‖ ^ (-(n + 2 * β)))
    _ ≤ ENNReal.ofReal (R ^ (2 * β - n)) *
          (ENNReal.ofReal (C_sq * R ^ (n - 2 * β)) * scaledHarmonicCarlesonSeminorm (-β) u ^ 2) :=
        mul_le_mul_right hdbl _
    _ = ENNReal.ofReal C_sq * scaledHarmonicCarlesonSeminorm (-β) u ^ 2 := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.rpow_nonneg hR.le _)]
        congr 2
        have hrp : R ^ (2 * β - n) * R ^ (n - 2 * β) = 1 := by
          rw [← Real.rpow_add hR, show 2 * β - n + (n - 2 * β) = 0 by ring, Real.rpow_zero]
        calc R ^ (2 * β - n) * (C_sq * R ^ (n - 2 * β))
          _ = C_sq * (R ^ (2 * β - n) * R ^ (n - 2 * β)) := by ring
          _ = C_sq := by rw [hrp, mul_one]

/-- **Full `Q_β` Carleson membership equivalence** (`\label{prop:uhc-qspace-carleson}`(i)):
for `[Nontrivial E]`, `β ∈ (0, 1)`, and `f ∈ L¹_loc(E)` satisfying the Poisson tail condition
with harmonic `poissonExtension f`,
`MemQSpace β f ↔ MemScaledHarmonicCarleson (-β) (poissonExtension f)`. -/
theorem memQSpace_iff_memScaledHarmonicCarleson_poissonExtension [Nontrivial E]
    {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) {f : E → ℝ} (hf_loc : LocallyIntegrable f volume)
    (hf_tail : Integrable
      (fun y : E ↦ (1 + ‖y‖) ^ (-((finrank ℝ E : ℝ) + 1)) * |f y|) volume)
    (hu_harm : IsHarmonicOnUpperHalfSpace (poissonExtension f)) :
    MemQSpace β f ↔ MemScaledHarmonicCarleson (-β) (poissonExtension f) := by
  constructor
  · intro hf
    obtain ⟨C, _, hC⟩ := scaledHarmonicCarlesonSeminorm_poissonExtension_le_qSpaceSeminorm
      (E := E) hβ0 hβ1
    exact ⟨hu_harm, lt_of_le_of_lt (hC hf) (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf.2)⟩
  · intro hu
    obtain ⟨C, _, hC⟩ := qSpaceSeminorm_le_scaledHarmonicCarlesonSeminorm (E := E) hβ0
    exact ⟨hf_loc, lt_of_le_of_lt (hC hf_loc hf_tail hu.1)
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hu.2)⟩

end ConverseQSpaceCarleson

section StrichartzBMO

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Strichartz `(-Δ)^{-α/2} BMO` Gagliardo seminorm**:
supremum over balls `B(x₀, r)` of
`(r^{-n} ∬_{B(x₀, r)²} |f x - f y|² ‖x - y‖^{-(n + 2α)} dx dy)^{1/2}`.
For `α > 0`, finiteness controls `squareCampanatoSeminorm α f` and embeds into `Lip_α`. -/
def strichartzBMOSeminorm (α : ℝ) (f : E → ℝ) : ℝ≥0∞ :=
  ⨆ (x₀ : E) (r : ℝ) (_ : 0 < r),
    (ENNReal.ofReal (r ^ (-(finrank ℝ E : ℝ))) *
      ∫⁻ x in ball x₀ r, ∫⁻ y in ball x₀ r,
        ENNReal.ofReal (|f x - f y| ^ 2 * ‖x - y‖ ^ (-((finrank ℝ E : ℝ) + 2 * α)))) ^
      (1 / 2 : ℝ)

/-- Definitional unfolding of `strichartzBMOSeminorm`. -/
lemma strichartzBMOSeminorm_def (α : ℝ) (f : E → ℝ) :
    strichartzBMOSeminorm α f =
      ⨆ (x₀ : E) (r : ℝ) (_ : 0 < r),
        (ENNReal.ofReal (r ^ (-(finrank ℝ E : ℝ))) *
          ∫⁻ x in ball x₀ r, ∫⁻ y in ball x₀ r,
            ENNReal.ofReal (|f x - f y| ^ 2 * ‖x - y‖ ^ (-((finrank ℝ E : ℝ) + 2 * α)))) ^
          (1 / 2 : ℝ) :=
  rfl

/-- Squared form of `strichartzBMOSeminorm`. -/
lemma strichartzBMOSeminorm_sq (α : ℝ) (f : E → ℝ) :
    strichartzBMOSeminorm α f ^ 2 =
      ⨆ (x₀ : E) (r : ℝ) (_ : 0 < r),
        ENNReal.ofReal (r ^ (-(finrank ℝ E : ℝ))) *
          ∫⁻ x in ball x₀ r, ∫⁻ y in ball x₀ r,
            ENNReal.ofReal (|f x - f y| ^ 2 *
              ‖x - y‖ ^ (-((finrank ℝ E : ℝ) + 2 * α))) := by
  refine le_antisymm ?_ ?_
  · have hhalf : strichartzBMOSeminorm α f ≤
        (⨆ (x₀ : E) (r : ℝ) (_ : 0 < r),
          ENNReal.ofReal (r ^ (-(finrank ℝ E : ℝ))) *
            ∫⁻ x in ball x₀ r, ∫⁻ y in ball x₀ r,
              ENNReal.ofReal (|f x - f y| ^ 2 *
                ‖x - y‖ ^ (-((finrank ℝ E : ℝ) + 2 * α)))) ^ (1 / 2 : ℝ) :=
      iSup₂_le fun x₀ r ↦ iSup_le fun hr ↦
        ENNReal.rpow_le_rpow (le_iSup₂_of_le x₀ r (le_iSup_of_le hr le_rfl)) (by positivity)
    simpa only [ennrpow_half_sq_qc] using pow_le_pow_left' hhalf 2
  · refine iSup₂_le fun x₀ r ↦ iSup_le fun hr ↦ ?_
    have h := pow_le_pow_left' (le_iSup₂_of_le x₀ r (le_iSup_of_le hr le_rfl) :
      (ENNReal.ofReal (r ^ (-(finrank ℝ E : ℝ))) *
        ∫⁻ x in ball x₀ r, ∫⁻ y in ball x₀ r,
          ENNReal.ofReal (|f x - f y| ^ 2 * ‖x - y‖ ^ (-((finrank ℝ E : ℝ) + 2 * α)))) ^
        (1 / 2 : ℝ) ≤ strichartzBMOSeminorm α f) 2
    rwa [ennrpow_half_sq_qc] at h

/-- Each ball double integral is bounded by `strichartzBMOSeminorm α f ^ 2`. -/
lemma le_strichartzBMOSeminorm_sq {α : ℝ} {f : E → ℝ} (x₀ : E) {r : ℝ} (hr : 0 < r) :
    ENNReal.ofReal (r ^ (-(finrank ℝ E : ℝ))) *
      ∫⁻ x in ball x₀ r, ∫⁻ y in ball x₀ r,
        ENNReal.ofReal (|f x - f y| ^ 2 * ‖x - y‖ ^ (-((finrank ℝ E : ℝ) + 2 * α))) ≤
      strichartzBMOSeminorm α f ^ 2 := by
  rw [strichartzBMOSeminorm_sq]; exact le_iSup₂_of_le x₀ r (le_iSup_of_le hr le_rfl)

/-- Constant functions have vanishing `strichartzBMOSeminorm`. -/
@[simp]
lemma strichartzBMOSeminorm_const (α c : ℝ) :
    strichartzBMOSeminorm α (fun _ : E ↦ c) = 0 := by simp [strichartzBMOSeminorm]

/-- The zero function has vanishing `strichartzBMOSeminorm`. -/
@[simp]
lemma strichartzBMOSeminorm_zero (α : ℝ) : strichartzBMOSeminorm α (0 : E → ℝ) = 0 :=
  strichartzBMOSeminorm_const α 0

/-- **Continuous embedding `(-Δ)^{-α/2} BMO ⊆ ℒ_{2, n + 2α}`**: for `[Nontrivial E]`,
`0 ≤ finrank ℝ E + 2 * α`, and `f ∈ L¹_loc(E)`,
`squareCampanatoSeminorm α f ≤ √(2^{n + 2α} / (2 ω_n)) * strichartzBMOSeminorm α f`. -/
theorem squareCampanatoSeminorm_le_strichartzBMOSeminorm [Nontrivial E] {α : ℝ}
    (hα : 0 ≤ (finrank ℝ E : ℝ) + 2 * α) {f : E → ℝ} (hf : LocallyIntegrable f volume) :
    squareCampanatoSeminorm α f ≤
      ENNReal.ofReal (Real.sqrt ((2 : ℝ) ^ ((finrank ℝ E : ℝ) + 2 * α) /
        (2 * volume.real (ball (0 : E) 1)))) * strichartzBMOSeminorm α f := by
  set n : ℝ := (finrank ℝ E : ℝ)
  set om : ℝ := volume.real (ball (0 : E) 1)
  have hom : 0 < om :=
    ENNReal.toReal_pos (measure_ball_pos volume (0 : E) one_pos).ne' measure_ball_lt_top.ne
  set C_sq : ℝ := (2 : ℝ) ^ (n + 2 * α) / (2 * om)
  have hC_sq : 0 ≤ C_sq := by positivity
  suffices hsq : squareCampanatoSeminorm α f ^ 2 ≤
      ENNReal.ofReal C_sq * strichartzBMOSeminorm α f ^ 2 by
    have h := ENNReal.rpow_le_rpow hsq (by positivity : (0 : ℝ) ≤ 1 / 2)
    rwa [ennrpow_sq_half_qc, ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ennrpow_sq_half_qc,
      ofReal_rpow_half_eq_sqrt_qc hC_sq] at h
  have h2om : ENNReal.ofReal (2 * om) ≠ 0 := (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  have hmul_eq : ENNReal.ofReal (2 * om) * (ENNReal.ofReal C_sq * strichartzBMOSeminorm α f ^ 2) =
      ENNReal.ofReal ((2 : ℝ) ^ (n + 2 * α)) * strichartzBMOSeminorm α f ^ 2 := by
    rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
    congr 2; dsimp [C_sq]; field_simp
  refine (ENNReal.mul_le_mul_iff_right h2om ENNReal.ofReal_ne_top).mp ?_
  rw [hmul_eq, show ENNReal.ofReal (2 * om) = 2 * volume (ball (0 : E) 1) by
      rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat]
      dsimp only [om]; rw [measureReal_def, ENNReal.ofReal_toReal measure_ball_lt_top.ne],
    two_mul_measure_ball_mul_squareCampanatoSeminorm_sq_eq_doubleIntegral α hf]
  refine iSup₂_le fun x₀ r ↦ iSup_le fun hr ↦ ?_
  have hpt (x y : E) (hx : x ∈ ball x₀ r) (hy : y ∈ ball x₀ r) :
      ‖f x - f y‖ₑ ^ (2 : ℝ) ≤
        ENNReal.ofReal ((2 * r) ^ (n + 2 * α)) *
          ENNReal.ofReal (|f x - f y| ^ 2 * ‖x - y‖ ^ (-(n + 2 * α))) := by
    rw [show ‖f x - f y‖ₑ ^ (2 : ℝ) = ENNReal.ofReal ((f x - f y) ^ 2) by
      rw [Real.eNorm_eq_ofReal_abs, ENNReal.rpow_two,
        ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]]
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg (by positivity) _)]
    refine ENNReal.ofReal_le_ofReal ?_
    by_cases hxy : x = y
    · simp [hxy]
    · have hpos : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
      have hle : ‖x - y‖ ≤ 2 * r := by
        have h1 : ‖x - x₀‖ < r := mem_ball_iff_norm.mp hx
        have h2 : ‖y - x₀‖ < r := mem_ball_iff_norm.mp hy
        have htri : ‖x - y‖ ≤ ‖x - x₀‖ + ‖y - x₀‖ := by
          rw [show x - y = (x - x₀) - (y - x₀) by abel]; exact norm_sub_le _ _
        linarith
      have hge1 : 1 ≤ (2 * r) ^ (n + 2 * α) * ‖x - y‖ ^ (-(n + 2 * α)) := by
        rw [Real.rpow_neg hpos.le, ← div_eq_mul_inv, one_le_div (Real.rpow_pos_of_pos hpos _)]
        exact Real.rpow_le_rpow hpos.le hle hα
      rw [sq_abs]
      calc (f x - f y) ^ 2 = 1 * (f x - f y) ^ 2 := (one_mul _).symm
        _ ≤ ((2 * r) ^ (n + 2 * α) * ‖x - y‖ ^ (-(n + 2 * α))) * (f x - f y) ^ 2 :=
            mul_le_mul_of_nonneg_right hge1 (sq_nonneg _)
        _ = (2 * r) ^ (n + 2 * α) * ((f x - f y) ^ 2 * ‖x - y‖ ^ (-(n + 2 * α))) := by ring
  have hdbl : ∫⁻ x in ball x₀ r, ∫⁻ y in ball x₀ r, ‖f x - f y‖ₑ ^ (2 : ℝ) ≤
      ENNReal.ofReal ((2 * r) ^ (n + 2 * α)) *
        ∫⁻ x in ball x₀ r, ∫⁻ y in ball x₀ r,
          ENNReal.ofReal (|f x - f y| ^ 2 * ‖x - y‖ ^ (-(n + 2 * α))) := by
    calc ∫⁻ x in ball x₀ r, ∫⁻ y in ball x₀ r, ‖f x - f y‖ₑ ^ (2 : ℝ)
      _ ≤ ∫⁻ x in ball x₀ r, ∫⁻ y in ball x₀ r,
            ENNReal.ofReal ((2 * r) ^ (n + 2 * α)) *
              ENNReal.ofReal (|f x - f y| ^ 2 * ‖x - y‖ ^ (-(n + 2 * α))) :=
          setLIntegral_mono' measurableSet_ball fun x hx ↦
            setLIntegral_mono' measurableSet_ball fun y hy ↦ hpt x y hx hy
      _ = _ := by simp_rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  calc ENNReal.ofReal (r ^ (-2 * (n + α))) *
        ∫⁻ x in ball x₀ r, ∫⁻ y in ball x₀ r, ‖f x - f y‖ₑ ^ (2 : ℝ)
    _ ≤ ENNReal.ofReal (r ^ (-2 * (n + α))) *
          (ENNReal.ofReal ((2 * r) ^ (n + 2 * α)) *
            ∫⁻ x in ball x₀ r, ∫⁻ y in ball x₀ r,
              ENNReal.ofReal (|f x - f y| ^ 2 * ‖x - y‖ ^ (-(n + 2 * α)))) :=
        mul_le_mul_right hdbl _
    _ = ENNReal.ofReal ((2 : ℝ) ^ (n + 2 * α)) *
          (ENNReal.ofReal (r ^ (-n)) *
            ∫⁻ x in ball x₀ r, ∫⁻ y in ball x₀ r,
              ENNReal.ofReal (|f x - f y| ^ 2 * ‖x - y‖ ^ (-(n + 2 * α)))) := by
        rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (Real.rpow_nonneg hr.le _),
          ← ENNReal.ofReal_mul (Real.rpow_nonneg zero_le_two _), Real.mul_rpow zero_le_two hr.le]
        congr 2
        have hrp : r ^ (-2 * (n + α)) * r ^ (n + 2 * α) = r ^ (-n) := by
          rw [← Real.rpow_add hr]; congr 1; ring
        calc r ^ (-2 * (n + α)) * (2 ^ (n + 2 * α) * r ^ (n + 2 * α))
          _ = 2 ^ (n + 2 * α) * (r ^ (-2 * (n + α)) * r ^ (n + 2 * α)) := by ring
          _ = _ := by rw [hrp]
    _ ≤ ENNReal.ofReal ((2 : ℝ) ^ (n + 2 * α)) * strichartzBMOSeminorm α f ^ 2 :=
        mul_le_mul_right (le_strichartzBMOSeminorm_sq x₀ hr) _

/-- Finite Strichartz `(-Δ)^{-α/2} BMO` seminorm implies membership in the square Campanato space
`ℒ_{2, n + 2α}` whenever `0 ≤ finrank ℝ E + 2 * α`. -/
theorem memSquareCampanato_of_strichartzBMOSeminorm_lt_top [Nontrivial E] {α : ℝ}
    (hα : 0 ≤ (finrank ℝ E : ℝ) + 2 * α) {f : E → ℝ} (hf : LocallyIntegrable f volume)
    (hstr : strichartzBMOSeminorm α f < ⊤) :
    MemSquareCampanato α f :=
  ⟨hf, lt_of_le_of_lt (squareCampanatoSeminorm_le_strichartzBMOSeminorm hα hf)
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hstr)⟩

/-- **Strichartz `(-Δ)^{-α/2} BMO ⊆ Lip_α` embedding**: for `[Nontrivial E]` and `α > 0`,
every locally integrable `f` with `strichartzBMOSeminorm (α : ℝ) f < ⊤` agrees `volume`-a.e.
with a globally `α`-Hölder function on `E`. -/
theorem exists_holderWith_ae_eq_of_strichartzBMOSeminorm_lt_top [Nontrivial E] {α : ℝ≥0}
    (hα : 0 < α) {f : E → ℝ} (hf : LocallyIntegrable f volume)
    (hstr : strichartzBMOSeminorm (α : ℝ) f < ⊤) :
    ∃ (K : ℝ≥0) (g : E → ℝ), HolderWith K α g ∧ f =ᵐ[volume] g :=
  (memSquareCampanato_iff_exists_holderWith_ae_eq hα hf).mp
    (memSquareCampanato_of_strichartzBMOSeminorm_lt_top (by positivity) hf hstr)

end StrichartzBMO

end MeasureTheory
