module

public import PaperLib.Probability.Diffusion.ErgodicPathLaw
public import PaperLib.Probability.Martingale.ContinuousMartingaleAsymptotics

import TauCeti.MeasureTheory.Integral.Bind

/-!
# One-Dimensional Diffusion Poisson Equation and Stationary Continuous-Bracket Martingale

This module constructs explicit $C^2_b(\mathbb{R})$ solutions to the one-dimensional diffusion
Poisson equation $\mathcal{L}u = -g$ for centered compactly supported continuous observables and
establishes the continuous-bracket martingale property of the associated Dynkin process under the
stationary continuous-path law from standard Lean axioms:

1. **$C^2_b(\mathbb{R})$ algebra closure and explicit 1D Poisson solution**:
   - `ProbabilityTheory.isContDiffTwoBounded_sq`: squaring preserves `IsContDiffTwoBounded`.
   - `ProbabilityTheory.diffusionPoissonDeriv`, `ProbabilityTheory.diffusionPoissonSol`: explicit
     flux-normalized tail-integral derivative $v_g = 2 R_g / \ell$ and zero-anchored primitive
     $u_g(x) = \int_0^x v_g(y)\,\mathrm{d}y$, with
     `ProbabilityTheory.diffusionPoissonSol_properties` proving $u_g \in C^2_b(\mathbb{R})$,
     $\mathcal{L}u_g = -g$, $\int a (u_g')^2\,\mathrm{d}\pi = \mathcal{V}_\pi(g)^2$, and
     $\mathrm{Var}_\pi(u_g) \le (C_P / 2)\,\mathcal{V}_\pi(g)^2$.
2. **Stationary continuous-bracket Dynkin martingale**:
   - `ProbabilityTheory.diffusionPoissonBracket` and
     `ProbabilityTheory.isContinuousBracketMartingale_diffusionPoissonSol`: the Dynkin martingale
     $M^{u_g}_t(\omega)$ and occupation bracket $A^{u_g}_t(\omega) = \int_0^t a(\omega_s)
     u_g'(\omega_s)^2\,\mathrm{d}s$ form a `ProbabilityTheory.IsContinuousBracketMartingale` under
     `stationaryDiffusionPathLaw`.
3. **Non-vacuity witness on Ornstein–Uhlenbeck coefficients**:
   - `ProbabilityTheory.exists_diffusionPoissonSol_ou_nontrivial`.

## Main declarations

* `ProbabilityTheory.diffusionPoissonDeriv`, `ProbabilityTheory.diffusionPoissonSol`,
  `ProbabilityTheory.diffusionPoissonBracket`.
* `ProbabilityTheory.isContDiffTwoBounded_sq`,
  `ProbabilityTheory.diffusionPoissonSol_properties`,
  `ProbabilityTheory.isContinuousBracketMartingale_diffusionPoissonSol`.
* `ProbabilityTheory.exists_diffusionPoissonSol_ou_nontrivial`.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

/-! ### Private Measure, Interval-Integral, and Grid Helpers -/

section PrivateHelpers

private lemma abs_intervalIntegral_le_of_abs_le {f : ℝ → ℝ} {a₁ b₁ C : ℝ}
    (hab : a₁ ≤ b₁) (hC : ∀ s ∈ uIoc a₁ b₁, |f s| ≤ C) :
    |∫ s in a₁..b₁, f s| ≤ C * (b₁ - a₁) := by
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := a₁) (b := b₁)
    (C := C) (f := f) fun s hs ↦ by rw [Real.norm_eq_abs]; exact hC s hs
  rwa [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hab)] at h

private lemma integrableOn_add_fn {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω}
    {E : Set Ω} {f₁ f₂ : Ω → ℝ} (hf₁ : IntegrableOn f₁ E Q) (hf₂ : IntegrableOn f₂ E Q) :
    IntegrableOn (fun ω ↦ f₁ ω + f₂ ω) E Q := hf₁.add hf₂

private lemma integrableOn_sub_fn {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω}
    {E : Set Ω} {f₁ f₂ : Ω → ℝ} (hf₁ : IntegrableOn f₁ E Q) (hf₂ : IntegrableOn f₂ E Q) :
    IntegrableOn (fun ω ↦ f₁ ω - f₂ ω) E Q := hf₁.sub hf₂

private lemma setIntegral_add_eq {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω}
    {E : Set Ω} {f₁ f₂ : Ω → ℝ} (hf₁ : IntegrableOn f₁ E Q) (hf₂ : IntegrableOn f₂ E Q) :
    ∫ ω in E, (f₁ ω + f₂ ω) ∂Q = (∫ ω in E, f₁ ω ∂Q) + ∫ ω in E, f₂ ω ∂Q :=
  integral_add hf₁ hf₂

private lemma setIntegral_sub_eq {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω}
    {E : Set Ω} {f₁ f₂ : Ω → ℝ} (hf₁ : IntegrableOn f₁ E Q) (hf₂ : IntegrableOn f₂ E Q) :
    ∫ ω in E, (f₁ ω - f₂ ω) ∂Q = (∫ ω in E, f₁ ω ∂Q) - ∫ ω in E, f₂ ω ∂Q :=
  integral_sub hf₁ hf₂

private lemma setIntegral_finset_sum_range {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω}
    {E : Set Ω} (n : ℕ) (F : ℕ → Ω → ℝ)
    (hF : ∀ k ∈ Finset.range n, IntegrableOn (F k) E Q) :
    ∫ ω in E, (∑ k ∈ Finset.range n, F k ω) ∂Q =
      ∑ k ∈ Finset.range n, ∫ ω in E, F k ω ∂Q := by
  induction n with
  | zero => simp
  | succ j ih =>
    have hj_lt : ∀ k ∈ Finset.range j, IntegrableOn (F k) E Q := fun k hk ↦
      hF k (Finset.mem_range.mpr ((Finset.mem_range.mp hk).trans (Nat.lt_succ_self j)))
    have hj_top : IntegrableOn (F j) E Q :=
      hF j (Finset.mem_range.mpr (Nat.lt_succ_self j))
    have hsum_int : IntegrableOn (fun ω ↦ ∑ k ∈ Finset.range j, F k ω) E Q := by
      clear hF ih hj_top
      induction j with
      | zero => simp
      | succ i ihi =>
        simp_rw [Finset.sum_range_succ]
        exact (ihi fun k hk ↦ hj_lt k (Finset.mem_range.mpr
          ((Finset.mem_range.mp hk).trans (Nat.lt_succ_self i)))).add
          (hj_lt i (Finset.mem_range.mpr (Nat.lt_succ_self i)))
    simp_rw [Finset.sum_range_succ]
    rw [setIntegral_add_eq hsum_int hj_top, ih hj_lt]

private lemma measurable_eval_toNNReal {w : ℝ → ℝ} (hw : Measurable w) :
    Measurable (Function.uncurry fun (ω : C(ℝ≥0, ℝ)) (s : ℝ) ↦ w (ω s.toNNReal)) :=
  hw.comp (continuous_eval.comp (continuous_fst.prodMk
    (continuous_real_toNNReal.comp continuous_snd))).measurable

private lemma pathIntervalIntegral_zero_props {Q : Measure C(ℝ≥0, ℝ)} [IsFiniteMeasure Q]
    {w : ℝ → ℝ} (hw : Measurable w) {M : ℝ} (hM : ∀ x, |w x| ≤ M) {t : ℝ} (ht : 0 ≤ t) :
    Measurable (fun ω : C(ℝ≥0, ℝ) ↦ ∫ s in (0 : ℝ)..t, w (ω s.toNNReal)) ∧
      (∀ ω : C(ℝ≥0, ℝ), |∫ s in (0 : ℝ)..t, w (ω s.toNNReal)| ≤ M * t) ∧
      Integrable (fun ω : C(ℝ≥0, ℝ) ↦ ∫ s in (0 : ℝ)..t, w (ω s.toNNReal)) Q ∧
      Integrable (fun ω : C(ℝ≥0, ℝ) ↦ (∫ s in (0 : ℝ)..t, w (ω s.toNNReal)) ^ 2) Q := by
  have hm : Measurable (fun ω : C(ℝ≥0, ℝ) ↦ ∫ s in (0 : ℝ)..t, w (ω s.toNNReal)) :=
    measurable_intervalIntegral_zero measurable_const (fun _ ↦ ht) (measurable_eval_toNNReal hw)
  have hb : ∀ ω : C(ℝ≥0, ℝ), |∫ s in (0 : ℝ)..t, w (ω s.toNNReal)| ≤ M * t := fun ω ↦ by
    simpa only [sub_zero] using
      abs_intervalIntegral_le_of_abs_le ht fun s _ ↦ hM (ω s.toNNReal)
  refine ⟨hm, hb, Integrable.of_bound hm.aestronglyMeasurable (M * t)
    (.of_forall fun ω ↦ by rw [Real.norm_eq_abs]; exact hb ω),
    Integrable.of_bound (hm.pow_const 2).aestronglyMeasurable ((M * t) ^ 2)
      (.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hb ω) 2)⟩

private lemma pathSliceIntegral_props {Q : Measure C(ℝ≥0, ℝ)} [IsFiniteMeasure Q]
    (F : C(ℝ≥0, ℝ) → ℝ → ℝ) {C : ℝ}
    (hF_meas : Measurable (Function.uncurry F)) (hF_cont : ∀ ω, Continuous (F ω))
    (hF_bdd : ∀ ω v, |F ω v| ≤ C) {s r : ℝ≥0} (hsr : s ≤ r) :
    Measurable (fun ω ↦ ∫ v in (s : ℝ)..(r : ℝ), F ω v) ∧
      (∀ ω, |∫ v in (s : ℝ)..(r : ℝ), F ω v| ≤ C * ((r : ℝ) - (s : ℝ))) ∧
      Integrable (fun ω ↦ ∫ v in (s : ℝ)..(r : ℝ), F ω v) Q ∧
      Integrable (fun ω ↦ (∫ v in (s : ℝ)..(r : ℝ), F ω v) ^ 2) Q := by
  have hm0 : ∀ t : ℝ≥0, Measurable (fun ω ↦ ∫ v in (0 : ℝ)..(t : ℝ), F ω v) := fun t ↦
    measurable_intervalIntegral_zero measurable_const (fun _ ↦ t.coe_nonneg) hF_meas
  have heq : (fun ω ↦ ∫ v in (s : ℝ)..(r : ℝ), F ω v) =
      fun ω ↦ (∫ v in (0 : ℝ)..(r : ℝ), F ω v) - ∫ v in (0 : ℝ)..(s : ℝ), F ω v := by
    ext ω
    linarith [intervalIntegral.integral_add_adjacent_intervals
      ((hF_cont ω).intervalIntegrable (μ := volume) 0 (s : ℝ))
      ((hF_cont ω).intervalIntegrable (μ := volume) (s : ℝ) (r : ℝ))]
  have hm : Measurable (fun ω ↦ ∫ v in (s : ℝ)..(r : ℝ), F ω v) := heq ▸ (hm0 r).sub (hm0 s)
  have hb : ∀ ω, |∫ v in (s : ℝ)..(r : ℝ), F ω v| ≤ C * ((r : ℝ) - (s : ℝ)) := fun ω ↦
    abs_intervalIntegral_le_of_abs_le (NNReal.coe_le_coe.mpr hsr) fun v _ ↦ hF_bdd ω v
  refine ⟨hm, hb, Integrable.of_bound hm.aestronglyMeasurable (C * ((r : ℝ) - (s : ℝ)))
    (.of_forall fun ω ↦ by rw [Real.norm_eq_abs]; exact hb ω),
    Integrable.of_bound (hm.pow_const 2).aestronglyMeasurable ((C * ((r : ℝ) - (s : ℝ))) ^ 2)
      (.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hb ω) 2)⟩

private lemma exists_abs_le_of_continuous_eq_zero {w : ℝ → ℝ} (hw : Continuous w) {K : ℝ}
    (hout : ∀ x : ℝ, K ≤ |x| → w x = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, |w x| ≤ C := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Icc (-K) K) hw.continuousOn
  refine ⟨max C 0, le_max_right C 0, fun x ↦ ?_⟩
  by_cases hx : |x| ≤ K
  · have h1 : |w x| ≤ C := by simpa [Real.norm_eq_abs] using hC x (abs_le.mp hx)
    exact h1.trans (le_max_left C 0)
  · rw [hout x (le_of_not_ge hx), abs_zero]
    exact le_max_right C 0

private lemma exists_cutoff_of_hasCompactSupport {g : ℝ → ℝ} (hg : HasCompactSupport g) :
    ∃ K : ℝ, 0 < K ∧ ∀ x : ℝ, K ≤ |x| → g x = 0 := by
  obtain ⟨r, hr⟩ := hg.isBounded.subset_closedBall (0 : ℝ)
  refine ⟨max r 0 + 1, by positivity, fun x hx ↦ ?_⟩
  by_contra hgx
  have hmem : x ∈ Metric.closedBall (0 : ℝ) r := hr (subset_tsupport g hgx)
  rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at hmem
  linarith [le_max_left r 0]

private lemma hasDerivAt_diffusionFlux_ergodic {b σ : ℝ → ℝ} (h : IsErgodicDiffusionCoeff b σ)
    (x : ℝ) :
    HasDerivAt (diffusionFlux b (fun y ↦ σ y ^ 2))
      (2 * b x * diffusionInvariantDensity b (fun y ↦ σ y ^ 2) x) x := by
  have hflux_eq : diffusionFlux b (fun y ↦ σ y ^ 2) =
      fun y ↦ Real.exp (diffusionPotentialG b (fun z ↦ σ z ^ 2) y) /
        diffusionInvariantZ b (fun z ↦ σ z ^ 2) :=
    funext fun y ↦ diffusionFlux_eq_exp_div (h.a_pos y).ne'
  rw [hflux_eq]
  have hG := hasDerivAt_diffusionPotentialG h.continuous_b h.continuous_a h.a_pos x
  have hexp := ((Real.hasDerivAt_exp _).comp x hG).div_const
    (diffusionInvariantZ b (fun z ↦ σ z ^ 2))
  refine hexp.congr_deriv ?_
  rw [diffusionInvariantDensity_apply]
  have hax : σ x ^ 2 ≠ 0 := (h.a_pos x).ne'
  have hZ : diffusionInvariantZ b (fun z ↦ σ z ^ 2) ≠ 0 := (diffusionInvariantZ_pos h).ne'
  field_simp [hax, hZ]

private lemma martingale_bind_of_forall {π : Measure ℝ} [IsProbabilityMeasure π]
    {P : ℝ → Measure C(ℝ≥0, ℝ)} (hPm : Measurable P) (hprob : ∀ x, IsProbabilityMeasure (P x))
    {Y : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ} (hadp : StronglyAdapted (pathFiltration ℝ) Y)
    (hbdd : ∀ t : ℝ≥0, ∃ B : ℝ, ∀ ω, |Y t ω| ≤ B)
    (hmart : ∀ x : ℝ, Martingale Y (pathFiltration ℝ) (P x)) :
    Martingale Y (pathFiltration ℝ) (π.bind P) := by
  have : IsProbabilityMeasure (π.bind P) :=
    ⟨by rw [Measure.bind_apply .univ hPm.aemeasurable]; simp [fun x ↦ (hprob x).measure_univ]⟩
  have hint : ∀ t : ℝ≥0, Integrable (Y t) (π.bind P) := fun t ↦ by
    obtain ⟨B, hB⟩ := hbdd t
    exact Integrable.of_bound ((hadp t).mono ((pathFiltration ℝ).le t)).aestronglyMeasurable B
      (.of_forall fun ω ↦ by simpa [Real.norm_eq_abs] using hB ω)
  refine ⟨hadp, fun s t hst ↦ ?_⟩
  refine (ae_eq_condExp_of_forall_setIntegral_eq ((pathFiltration ℝ).le s) (hint t)
    (fun E _ _ ↦ (hint s).integrableOn) (fun E hE _ ↦ ?_)
    (hadp s).aestronglyMeasurable).symm
  have hE_bor : MeasurableSet E := (pathFiltration ℝ).le s E hE
  have hbind_eq : ∀ r : ℝ≥0, ∫ ω in E, Y r ω ∂(π.bind P) =
      ∫ x, (∫ ω in E, Y r ω ∂P x) ∂π := fun r ↦ by
    obtain ⟨B, hB⟩ := hbdd r
    have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
    have hind_meas : Measurable (E.indicator (Y r)) :=
      ((hadp r).mono ((pathFiltration ℝ).le r)).measurable.indicator hE_bor
    have hind_int : Integrable (E.indicator (Y r)) (π.bind P) :=
      Integrable.of_bound hind_meas.aestronglyMeasurable B (.of_forall fun ω ↦ by
        by_cases hω : ω ∈ E
        · simpa [hω, Real.norm_eq_abs] using hB ω
        · simp [hω, hB0])
    rw [← integral_indicator hE_bor, Measure.integral_bind hPm.aemeasurable hind_int]
    exact integral_congr_ae (.of_forall fun x ↦ by dsimp only; exact integral_indicator hE_bor)
  rw [hbind_eq s, hbind_eq t]
  exact integral_congr_ae (.of_forall fun x ↦ (hmart x).setIntegral_eq hst hE)

private lemma setIntegral_mul_martingale_sub_eq_zero {Q : Measure C(ℝ≥0, ℝ)}
    [IsProbabilityMeasure Q] {M : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ}
    (hM : Martingale M (pathFiltration ℝ) Q) (hM_sq : ∀ t : ℝ≥0, MemLp (M t) 2 Q)
    {t₀ s r : ℝ≥0} (ht₀s : t₀ ≤ s) (hsr : s ≤ r)
    {E : Set C(ℝ≥0, ℝ)} (hE : MeasurableSet[pathFiltration ℝ t₀] E)
    {Z : C(ℝ≥0, ℝ) → ℝ} (hZ_sm : StronglyMeasurable[pathFiltration ℝ s] Z)
    (hZ_sq : MemLp Z 2 Q) :
    ∫ ω in E, Z ω * (M r ω - M s ω) ∂Q = 0 := by
  have hEs : MeasurableSet[pathFiltration ℝ s] E := (pathFiltration ℝ).mono ht₀s E hE
  have hE_bor : MeasurableSet E := (pathFiltration ℝ).le s E hEs
  let W : C(ℝ≥0, ℝ) → ℝ := E.indicator Z
  have hW_sm : StronglyMeasurable[pathFiltration ℝ s] W := hZ_sm.indicator hEs
  have hW_sq : MemLp W 2 Q :=
    hZ_sq.mono (hW_sm.mono ((pathFiltration ℝ).le s)).aestronglyMeasurable
      (.of_forall fun ω ↦ norm_indicator_le_norm_self _ _)
  have hdiff_int : Integrable (M r - M s) Q := (hM.integrable r).sub (hM.integrable s)
  have hprod_int : Integrable (W * (M r - M s)) Q :=
    hW_sq.integrable_mul ((hM_sq r).sub (hM_sq s))
  have hce0 : Q[M r - M s | pathFiltration ℝ s] =ᵐ[Q] 0 := by
    filter_upwards [condExp_sub (hM.integrable r) (hM.integrable s) (pathFiltration ℝ s),
      hM.condExp_ae_eq hsr,
      (condExp_of_stronglyMeasurable ((pathFiltration ℝ).le s)
        (hM.stronglyAdapted s) (hM.integrable s)).eventuallyEq] with ω h1 h2 h3
    simp only [Pi.sub_apply, Pi.zero_apply] at h1 ⊢
    rw [h1, h2, h3, sub_self]
  have hce_mul : Q[W * (M r - M s) | pathFiltration ℝ s] =ᵐ[Q] 0 := by
    filter_upwards [condExp_mul_of_stronglyMeasurable_left hW_sm hprod_int hdiff_int, hce0]
      with ω h1 h2
    simp only [Pi.mul_apply, Pi.zero_apply] at h1 h2 ⊢
    rw [h1, h2, mul_zero]
  have hind_eq : (fun ω ↦ E.indicator (fun ω' ↦ Z ω' * (M r ω' - M s ω')) ω) =
      W * (M r - M s) := by
    ext ω; by_cases hω : ω ∈ E <;> simp [W, hω]
  rw [← integral_indicator hE_bor, hind_eq, ← integral_condExp ((pathFiltration ℝ).le s),
    integral_congr_ae hce_mul]
  simp

private noncomputable def bracketGrid (a₀ b₀ : ℝ≥0) (m k : ℕ) : ℝ≥0 :=
  a₀ + (k : ℝ≥0) * (b₀ - a₀) / ((m + 1 : ℕ) : ℝ≥0)

private lemma bracketGrid_zero (a₀ b₀ : ℝ≥0) (m : ℕ) : bracketGrid a₀ b₀ m 0 = a₀ := by
  simp [bracketGrid]

private lemma bracketGrid_top {a₀ b₀ : ℝ≥0} (h : a₀ ≤ b₀) (m : ℕ) :
    bracketGrid a₀ b₀ m (m + 1) = b₀ := by
  rw [bracketGrid, mul_div_cancel_left₀ (b₀ - a₀) (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)),
    add_tsub_cancel_of_le h]

private lemma bracketGrid_mono (a₀ b₀ : ℝ≥0) (m : ℕ) : Monotone (bracketGrid a₀ b₀ m) :=
  fun _ _ hkl ↦ by dsimp only [bracketGrid]; gcongr

private lemma le_bracketGrid (a₀ b₀ : ℝ≥0) (m k : ℕ) : a₀ ≤ bracketGrid a₀ b₀ m k := by
  rw [bracketGrid]; exact le_self_add

end PrivateHelpers

/-! ### 1. $C^2_b(\mathbb{R})$ Algebra Closure and Explicit 1D Poisson Equation -/

section PoissonEquation

/-- **Algebra closure of $C^2_b(\mathbb{R})$ under squaring**: if `f` is twice continuously
differentiable on `ℝ` with uniformly bounded value, first derivative, and second derivative, then
`f ^ 2` also belongs to `IsContDiffTwoBounded`. -/
theorem isContDiffTwoBounded_sq {f : ℝ → ℝ} (hf : IsContDiffTwoBounded f) :
    IsContDiffTwoBounded (f ^ 2) := by
  obtain ⟨hf2, ⟨C₀, h0⟩, ⟨C₁, h1⟩, ⟨C₂, h2⟩⟩ := isContDiffTwoBounded_iff.mp hf
  have hC₀ : 0 ≤ C₀ := (abs_nonneg _).trans (h0 0)
  have hdf : Differentiable ℝ f := hf.isContDiffOneBounded.contDiff.differentiable one_ne_zero
  have hddf : Differentiable ℝ (deriv f) :=
    hf.isContDiffOneBounded_deriv.contDiff.differentiable one_ne_zero
  have hd_sq : deriv (f ^ 2) = fun x ↦ 2 * f x * deriv f x := by
    ext x
    have hmul : f ^ 2 = fun y ↦ f y * f y := funext fun y ↦ sq (f y)
    have hdx : deriv (fun y ↦ f y * f y) x = deriv f x * f x + f x * deriv f x :=
      ((hdf x).hasDerivAt.mul (hdf x).hasDerivAt).deriv
    rw [hmul, hdx]; ring
  have hdd_sq : ∀ x, deriv (deriv (f ^ 2)) x =
      2 * (deriv f x * deriv f x + f x * deriv (deriv f) x) := fun x ↦ by
    rw [hd_sq]
    have hprod : deriv (fun y ↦ (2 * f y) * deriv f y) x =
        (2 * deriv f x) * deriv f x + (2 * f x) * deriv (deriv f) x :=
      (((hdf x).hasDerivAt.const_mul 2).mul (hddf x).hasDerivAt).deriv
    change deriv (fun y ↦ (2 * f y) * deriv f y) x = _
    rw [hprod]; ring
  refine isContDiffTwoBounded_iff.mpr ⟨hf2.pow 2, ⟨C₀ ^ 2, fun x ↦ ?_⟩,
    ⟨2 * C₀ * C₁, fun x ↦ ?_⟩, ⟨2 * (C₁ ^ 2 + C₀ * C₂), fun x ↦ ?_⟩⟩
  · rw [Pi.pow_apply, abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (h0 x) 2
  · calc |deriv (f ^ 2) x|
        = 2 * (|f x| * |deriv f x|) := by
          rw [hd_sq]; dsimp only
          rw [mul_assoc, abs_mul, abs_of_nonneg zero_le_two, abs_mul]
      _ ≤ 2 * (C₀ * C₁) :=
          mul_le_mul_of_nonneg_left (mul_le_mul (h0 x) (h1 x) (abs_nonneg _) hC₀) zero_le_two
      _ = 2 * C₀ * C₁ := by ring
  · rw [hdd_sq, abs_mul, abs_of_nonneg zero_le_two]
    refine mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add ?_ ?_)) zero_le_two
    · rw [abs_mul, ← sq]
      exact pow_le_pow_left₀ (abs_nonneg _) (h1 x) 2
    · rw [abs_mul]
      exact mul_le_mul (h0 x) (h2 x) (abs_nonneg _) hC₀

/-- Flux-normalized tail-integral derivative $v_g(x) = 2 R_g(x) / \ell(x)$ solving the first-order
reduced one-dimensional diffusion Poisson equation $(a v_g \pi)' = -2 \overline{g} \pi$. -/
noncomputable def diffusionPoissonDeriv (b a g : ℝ → ℝ) (x : ℝ) : ℝ :=
  2 * diffusionTailIntegral b a g x / diffusionFlux b a x

/-- Definitional unfolding of `ProbabilityTheory.diffusionPoissonDeriv`. -/
lemma diffusionPoissonDeriv_def (b a g : ℝ → ℝ) :
    diffusionPoissonDeriv b a g =
      fun x ↦ 2 * diffusionTailIntegral b a g x / diffusionFlux b a x := by rfl

/-- Pointwise evaluation of `ProbabilityTheory.diffusionPoissonDeriv`. -/
@[grind =]
lemma diffusionPoissonDeriv_apply (b a g : ℝ → ℝ) (x : ℝ) :
    diffusionPoissonDeriv b a g x =
      2 * diffusionTailIntegral b a g x / diffusionFlux b a x := by rfl

/-- For the identically zero observable, `diffusionPoissonDeriv` vanishes identically. -/
@[simp]
lemma diffusionPoissonDeriv_zero_obs (b a : ℝ → ℝ) :
    diffusionPoissonDeriv b a 0 = 0 := by
  ext x; simp [diffusionPoissonDeriv_apply, diffusionTailIntegral_apply, diffusionCenteredObs_apply]

/-- Zero-anchored primitive $u_g(x) = \int_0^x v_g(y)\,\mathrm{d}y$ solving the one-dimensional
diffusion Poisson equation $\mathcal{L}u_g = -\overline{g}$. -/
noncomputable def diffusionPoissonSol (b a g : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ y in (0 : ℝ)..x, diffusionPoissonDeriv b a g y

/-- Definitional unfolding of `ProbabilityTheory.diffusionPoissonSol`. -/
lemma diffusionPoissonSol_def (b a g : ℝ → ℝ) :
    diffusionPoissonSol b a g =
      fun x ↦ ∫ y in (0 : ℝ)..x, diffusionPoissonDeriv b a g y := by rfl

/-- Pointwise evaluation of `ProbabilityTheory.diffusionPoissonSol`. -/
@[grind =]
lemma diffusionPoissonSol_apply (b a g : ℝ → ℝ) (x : ℝ) :
    diffusionPoissonSol b a g x =
      ∫ y in (0 : ℝ)..x, diffusionPoissonDeriv b a g y := by rfl

/-- Normalization at the origin: `diffusionPoissonSol b a g 0 = 0`. -/
@[simp]
lemma diffusionPoissonSol_zero_at_zero (b a g : ℝ → ℝ) :
    diffusionPoissonSol b a g 0 = 0 := by
  simp [diffusionPoissonSol_apply]

/-- For the identically zero observable, `diffusionPoissonSol` vanishes identically. -/
@[simp]
lemma diffusionPoissonSol_zero_obs (b a : ℝ → ℝ) :
    diffusionPoissonSol b a 0 = 0 := by
  ext x; simp [diffusionPoissonSol_apply]

/-- Continuous quadratic-variation occupation bracket
$A_t^{a, u}(\omega) = \int_0^t a(\omega_s)\,u'(\omega_s)^2\,\mathrm{d}s$ on `C(ℝ≥0, ℝ)`. -/
noncomputable def diffusionPoissonBracket (a u : ℝ → ℝ) (t : ℝ≥0) (ω : C(ℝ≥0, ℝ)) : ℝ :=
  ∫ s in (0 : ℝ)..(t : ℝ), a (ω s.toNNReal) * (deriv u (ω s.toNNReal)) ^ 2

/-- Definitional unfolding of `ProbabilityTheory.diffusionPoissonBracket`. -/
lemma diffusionPoissonBracket_def (a u : ℝ → ℝ) (t : ℝ≥0) :
    diffusionPoissonBracket a u t =
      fun ω : C(ℝ≥0, ℝ) ↦
        ∫ s in (0 : ℝ)..(t : ℝ), a (ω s.toNNReal) * (deriv u (ω s.toNNReal)) ^ 2 := by rfl

/-- Pointwise evaluation of `ProbabilityTheory.diffusionPoissonBracket`. -/
@[grind =]
lemma diffusionPoissonBracket_apply (a u : ℝ → ℝ) (t : ℝ≥0) (ω : C(ℝ≥0, ℝ)) :
    diffusionPoissonBracket a u t ω =
      ∫ s in (0 : ℝ)..(t : ℝ), a (ω s.toNNReal) * (deriv u (ω s.toNNReal)) ^ 2 := by rfl

/-- At horizon `t = 0`, `diffusionPoissonBracket` vanishes identically. -/
@[simp]
lemma diffusionPoissonBracket_zero_time (a u : ℝ → ℝ) :
    diffusionPoissonBracket a u 0 = 0 := by
  ext ω; simp [diffusionPoissonBracket_apply]

/-- **Explicit $C^2_b(\mathbb{R})$ solution of the 1D diffusion Poisson equation**: for ergodic
diffusion coefficients `(b, σ)` and any continuous, compactly supported observable `g : ℝ → ℝ`
with zero invariant mean `∫ g dπ = 0`, the potential
`u = diffusionPoissonSol b (fun y ↦ σ y ^ 2) g` belongs to `IsContDiffTwoBounded`, satisfies
`deriv u = diffusionPoissonDeriv b (fun y ↦ σ y ^ 2) g` and `diffusionGenerator ... u = -g`
everywhere, has bounded Dirichlet density `σ(x)^2 * (deriv u x)^2` whose `π`-integral equals
`diffusionAsympVarSq`, and satisfies the Poincaré variance bound
`Var_π(u) ≤ (C_P / 2) * diffusionAsympVarSq`. -/
theorem diffusionPoissonSol_properties {b σ : ℝ → ℝ} (h : IsErgodicDiffusionCoeff b σ)
    {g : ℝ → ℝ} (hg_cont : Continuous g) (hg_supp : HasCompactSupport g)
    (hg_mean : ∫ x, g x ∂(diffusionInvariantMeasure b (fun y ↦ σ y ^ 2)) = 0) :
    IsBoundedMeasurable g ∧
      diffusionCenteredObs b (fun y ↦ σ y ^ 2) g = g ∧
      IsContDiffTwoBounded (diffusionPoissonSol b (fun y ↦ σ y ^ 2) g) ∧
      (∀ x, deriv (diffusionPoissonSol b (fun y ↦ σ y ^ 2) g) x =
        diffusionPoissonDeriv b (fun y ↦ σ y ^ 2) g x) ∧
      (∃ C_φ : ℝ, 0 ≤ C_φ ∧ ∀ x,
        σ x ^ 2 * (deriv (diffusionPoissonSol b (fun y ↦ σ y ^ 2) g) x) ^ 2 ≤ C_φ) ∧
      (∀ x, diffusionGenerator b (fun y ↦ σ y ^ 2)
        (diffusionPoissonSol b (fun y ↦ σ y ^ 2) g) x = -g x) ∧
      (∫ x, σ x ^ 2 * (deriv (diffusionPoissonSol b (fun y ↦ σ y ^ 2) g) x) ^ 2
        ∂(diffusionInvariantMeasure b (fun y ↦ σ y ^ 2)) =
          diffusionAsympVarSq b (fun y ↦ σ y ^ 2) g) ∧
      Var[diffusionPoissonSol b (fun y ↦ σ y ^ 2) g;
        diffusionInvariantMeasure b (fun y ↦ σ y ^ 2)] ≤
          (diffusionPoincareConst b (fun y ↦ σ y ^ 2) / 2) *
            diffusionAsympVarSq b (fun y ↦ σ y ^ 2) g := by
  let a : ℝ → ℝ := fun y ↦ σ y ^ 2
  let u : ℝ → ℝ := diffusionPoissonSol b a g
  let π_d : ℝ → ℝ := diffusionInvariantDensity b a
  let ℓ : ℝ → ℝ := diffusionFlux b a
  let R : ℝ → ℝ := diffusionTailIntegral b a g
  obtain ⟨K, hK_pos, hg_zero⟩ := exists_cutoff_of_hasCompactSupport hg_supp
  obtain ⟨C_g, _, hg_bdd⟩ := exists_abs_le_of_continuous_eq_zero hg_cont hg_zero
  have hg_bm : IsBoundedMeasurable g := ⟨hg_cont.measurable, C_g, hg_bdd⟩
  have hcent : diffusionCenteredObs b a g = g := by
    ext x; rw [diffusionCenteredObs_apply, hg_mean, sub_zero]
  have hR_app : ∀ z, R z = ∫ y in Ici z, g y * π_d y := fun z ↦ by
    dsimp only [R, π_d]; rw [diffusionTailIntegral_apply, hcent]
  have hR_zero : ∀ x : ℝ, K ≤ |x| → R x = 0 := fun x hx ↦ by
    rcases le_or_gt 0 x with hx0 | hx0
    · have hxK : K ≤ x := by rw [abs_of_nonneg hx0] at hx; exact hx
      rw [hR_app x]
      have h0 : EqOn (fun y ↦ g y * π_d y) 0 (Ici x) := fun y hy ↦ by
        have hyK : K ≤ |y| := (hxK.trans hy).trans (le_abs_self y)
        simp [hg_zero y hyK]
      rw [setIntegral_congr_fun measurableSet_Ici h0]; simp
    · have hxK : x ≤ -K := by rw [abs_of_neg hx0] at hx; linarith
      have hneg_eq : R x = -∫ y in Iic x, g y * π_d y := by
        dsimp only [R, π_d, a]
        rw [diffusionTailIntegral_eq_neg_Iic h hg_bm x]
        dsimp only [a] at hcent; simp_rw [hcent]
      rw [hneg_eq]
      have h0 : EqOn (fun y ↦ g y * π_d y) 0 (Iic x) := fun y hy ↦ by
        have hy_neg : y < 0 := hy.trans_lt hx0
        have hyK : K ≤ |y| := by rw [abs_of_neg hy_neg]; linarith [show y ≤ -K from hy.trans hxK]
        simp [hg_zero y hyK]
      rw [setIntegral_congr_fun measurableSet_Iic h0]; simp
  have hfg_cont : Continuous (fun y ↦ g y * π_d y) :=
    hg_cont.mul (continuous_diffusionInvariantDensity h)
  have hint_gπ : Integrable (fun y ↦ g y * π_d y) volume := by
    refine ((integrable_diffusionInvariantDensity h).const_mul C_g).mono'
      hfg_cont.aestronglyMeasurable (.of_forall fun y ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (diffusionInvariantDensity_pos h y)]
    exact mul_le_mul_of_nonneg_right (hg_bdd y) (diffusionInvariantDensity_pos h y).le
  have hR_eq : R = fun x ↦ R 0 - ∫ y in (0 : ℝ)..x, g y * π_d y := by
    ext x
    have hsub := intervalIntegral.integral_Ici_sub_Ici' hint_gπ.integrableOn hint_gπ.integrableOn
      (a := (0 : ℝ)) (b := x)
    linarith [hR_app 0, hR_app x]
  have hR_deriv : ∀ x : ℝ, HasDerivAt R (-(g x * π_d x)) x := fun x ↦ by
    have hprim : HasDerivAt (fun z ↦ ∫ y in (0 : ℝ)..z, g y * π_d y) (g x * π_d x) x :=
      (hfg_cont.integral_hasStrictDerivAt 0 x).hasDerivAt
    have h1 : HasDerivAt (fun z ↦ R 0 - ∫ y in (0 : ℝ)..z, g y * π_d y) (-(g x * π_d x)) x :=
      HasDerivAt.const_sub (R 0) hprim
    rwa [← hR_eq] at h1
  have hR_cont : Continuous R := continuous_iff_continuousAt.mpr fun x ↦ (hR_deriv x).continuousAt
  have hv_cont : Continuous (diffusionPoissonDeriv b a g) :=
    (continuous_const.mul hR_cont).div (continuous_diffusionFlux h) fun x ↦
      (diffusionFlux_pos h x).ne'
  have hv_zero : ∀ x : ℝ, K ≤ |x| → diffusionPoissonDeriv b a g x = 0 := fun x hx ↦ by
    rw [diffusionPoissonDeriv_apply, show diffusionTailIntegral b a g x = 0 from hR_zero x hx]
    simp
  have hv_deriv : ∀ x : ℝ, HasDerivAt (diffusionPoissonDeriv b a g)
      (-(2 / a x) * (g x + b x * diffusionPoissonDeriv b a g x)) x := fun x ↦ by
    have hquot := ((hR_deriv x).const_mul 2).div (hasDerivAt_diffusionFlux_ergodic h x)
      (diffusionFlux_pos h x).ne'
    refine hquot.congr_deriv ?_
    dsimp only [ℓ, π_d, R, a] at *
    rw [diffusionPoissonDeriv_apply, diffusionFlux_apply]
    have hσx : σ x ≠ 0 := fun h0 ↦ (h.a_pos x).ne' (by simp [h0])
    have hπx : diffusionInvariantDensity b (fun y ↦ σ y ^ 2) x ≠ 0 :=
      (diffusionInvariantDensity_pos h x).ne'
    field_simp [hσx, hπx]; ring
  have hdv_eq : deriv (diffusionPoissonDeriv b a g) =
      fun x ↦ -(2 / a x) * (g x + b x * diffusionPoissonDeriv b a g x) :=
    funext fun x ↦ (hv_deriv x).deriv
  have hdv_cont : Continuous (deriv (diffusionPoissonDeriv b a g)) := by
    rw [hdv_eq]
    exact ((continuous_const.div h.continuous_a fun x ↦ (h.a_pos x).ne').neg).mul
      (hg_cont.add (h.continuous_b.mul hv_cont))
  have hdv_zero : ∀ x : ℝ, K ≤ |x| → deriv (diffusionPoissonDeriv b a g) x = 0 := fun x hx ↦ by
    rw [hdv_eq]; dsimp only; rw [hg_zero x hx, hv_zero x hx]; ring
  have hv_c1 : ContDiff ℝ 1 (diffusionPoissonDeriv b a g) := by
    rw [show (1 : WithTop ℕ∞) = 0 + 1 from rfl, contDiff_succ_iff_deriv]
    exact ⟨fun x ↦ (hv_deriv x).differentiableAt, by simp, contDiff_zero.mpr hdv_cont⟩
  have hu_deriv : ∀ x : ℝ, HasDerivAt u (diffusionPoissonDeriv b a g x) x := fun x ↦
    (hv_cont.integral_hasStrictDerivAt 0 x).hasDerivAt
  have hdu_eq : deriv u = diffusionPoissonDeriv b a g := funext fun x ↦ (hu_deriv x).deriv
  have hu_c2 : ContDiff ℝ 2 u := by
    rw [show (2 : WithTop ℕ∞) = 1 + 1 from rfl, contDiff_succ_iff_deriv]
    refine ⟨fun x ↦ (hu_deriv x).differentiableAt, by simp, ?_⟩
    rwa [hdu_eq]
  obtain ⟨C₁, _, hC₁⟩ := exists_abs_le_of_continuous_eq_zero hv_cont hv_zero
  obtain ⟨C₂, _, hC₂⟩ := exists_abs_le_of_continuous_eq_zero hdv_cont hdv_zero
  have hu_bdd : ∃ C₀ : ℝ, ∀ x : ℝ, |u x| ≤ C₀ := by
    obtain ⟨C_in, hC_in⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (s := Icc (-K) K) hu_c2.continuous.continuousOn
    refine ⟨max C_in (max |u K| |u (-K)|), fun x ↦ ?_⟩
    by_cases hx : |x| ≤ K
    · have h1 : |u x| ≤ C_in := by simpa [Real.norm_eq_abs] using hC_in x (abs_le.mp hx)
      exact h1.trans (le_max_left _ _)
    · have hx_gt : K ≤ |x| := le_of_not_ge hx
      rcases le_or_gt 0 x with hx0 | hx0
      · have hxK : K ≤ x := by rwa [abs_of_nonneg hx0] at hx_gt
        have heq : u x = u K := by
          have hadj := intervalIntegral.integral_add_adjacent_intervals
            (hv_cont.intervalIntegrable (μ := volume) 0 K)
            (hv_cont.intervalIntegrable (μ := volume) K x)
          have htail0 : ∫ y in K..x, diffusionPoissonDeriv b a g y = 0 := by
            rw [intervalIntegral.integral_of_le hxK]
            have h0 : EqOn (diffusionPoissonDeriv b a g) 0 (Ioc K x) := fun y hy ↦
              hv_zero y (by rw [abs_of_pos (hK_pos.trans hy.1)]; exact hy.1.le)
            rw [setIntegral_congr_fun measurableSet_Ioc h0]; simp
          dsimp only [u, diffusionPoissonSol] at *; linarith
        rw [heq]; exact (le_max_left _ _).trans (le_max_right _ _)
      · have hxK : x ≤ -K := by rw [abs_of_neg hx0] at hx_gt; linarith
        have heq : u x = u (-K) := by
          have hadj := intervalIntegral.integral_add_adjacent_intervals
            (hv_cont.intervalIntegrable (μ := volume) 0 (-K))
            (hv_cont.intervalIntegrable (μ := volume) (-K) x)
          have htail0 : ∫ y in (-K)..x, diffusionPoissonDeriv b a g y = 0 := by
            rw [intervalIntegral.integral_symm, intervalIntegral.integral_of_le hxK]
            have h0 : EqOn (diffusionPoissonDeriv b a g) 0 (Ioc x (-K)) := fun y hy ↦ by
              have hy_neg : y < 0 := hy.2.trans_lt (neg_lt_zero.mpr hK_pos)
              exact hv_zero y (by rw [abs_of_neg hy_neg]; linarith [hy.2])
            rw [setIntegral_congr_fun measurableSet_Ioc h0]; simp
          dsimp only [u, diffusionPoissonSol] at *; linarith
        rw [heq]; exact (le_max_right _ _).trans (le_max_right _ _)
  have hu_c2b : IsContDiffTwoBounded u :=
    isContDiffTwoBounded_iff.mpr ⟨hu_c2, hu_bdd,
      ⟨C₁, fun x ↦ by rw [hdu_eq]; exact hC₁ x⟩,
      ⟨C₂, fun x ↦ by rw [hdu_eq]; exact hC₂ x⟩⟩
  obtain ⟨C_φ, hC_φ0, hC_φ⟩ := exists_abs_le_of_continuous_eq_zero (K := K)
    (h.continuous_a.mul (hv_cont.pow 2)) (fun x hx ↦ by simp [hv_zero x hx])
  have hφ_bdd : ∀ x, σ x ^ 2 * (deriv u x) ^ 2 ≤ C_φ := fun x ↦ by
    rw [hdu_eq]; exact (le_abs_self _).trans (hC_φ x)
  have hgen : ∀ x, diffusionGenerator b a u x = -g x := fun x ↦ by
    rw [diffusionGenerator_apply, hdu_eq, hdv_eq]
    dsimp only [a]
    have hσx : σ x ≠ 0 := fun h0 ↦ (h.a_pos x).ne' (by simp [h0])
    field_simp [hσx]; ring
  have hen_pt : ∀ x, a x * (deriv u x) ^ 2 * π_d x = 4 * (R x ^ 2 / ℓ x) := fun x ↦ by
    rw [hdu_eq]
    dsimp only [ℓ, π_d, R, a]
    rw [diffusionPoissonDeriv_apply, diffusionFlux_apply]
    have hσx : σ x ≠ 0 := fun h0 ↦ (h.a_pos x).ne' (by simp [h0])
    have hπx : diffusionInvariantDensity b (fun y ↦ σ y ^ 2) x ≠ 0 :=
      (diffusionInvariantDensity_pos h x).ne'
    field_simp [hσx, hπx]; ring
  have hint_en : Integrable (fun x ↦ a x * (deriv u x) ^ 2 * π_d x) volume := by
    rw [funext hen_pt]
    exact (integrable_diffusionTailIntegral_sq_div_flux h hg_bm).const_mul 4
  have hV_eq : ∫ x, a x * (deriv u x) ^ 2 ∂(diffusionInvariantMeasure b a) =
      diffusionAsympVarSq b a g := by
    rw [integral_diffusionInvariantMeasure_eq h, funext hen_pt, integral_const_mul,
      diffusionAsympVarSq_def]
  have hpoinc := (variance_le_diffusionPoincareConst h
    (fun _ _ _ ↦ (hu_c2.of_le one_le_two).contDiffOn.absolutelyContinuousOnInterval) hint_en).2
  rw [← integral_diffusionInvariantMeasure_eq h (fun x ↦ a x * (deriv u x) ^ 2), hV_eq] at hpoinc
  exact ⟨hg_bm, hcent, hu_c2b, fun x ↦ congrFun hdu_eq x, ⟨C_φ, hC_φ0, hφ_bdd⟩, hgen, hV_eq,
    hpoinc⟩

end PoissonEquation

/-! ### 2. Stationary Continuous-Bracket Dynkin Martingale -/

section ContinuousBracketMartingale

/-- **Stationary continuous-bracket Dynkin martingale for the Poisson solution**: for ergodic
diffusion coefficients `(b, σ)`, any reversible diffusion path family `P`, and any continuous,
compactly supported observable `g : ℝ → ℝ` with zero invariant mean `∫ g dπ = 0`, the Dynkin
process of `u = diffusionPoissonSol b (fun y ↦ σ y ^ 2) g` and its occupation bracket
`diffusionPoissonBracket (fun y ↦ σ y ^ 2) u` form an `IsContinuousBracketMartingale` relative to
`pathFiltration ℝ` under `stationaryDiffusionPathLaw b (fun y ↦ σ y ^ 2) P`. -/
theorem isContinuousBracketMartingale_diffusionPoissonSol {b σ : ℝ → ℝ}
    (h : IsErgodicDiffusionCoeff b σ)
    {P : ℝ → Measure C(ℝ≥0, ℝ)} (hP : IsReversibleDiffusionPathFamily b σ P)
    {g : ℝ → ℝ} (hg_cont : Continuous g) (hg_supp : HasCompactSupport g)
    (hg_mean : ∫ x, g x ∂(diffusionInvariantMeasure b (fun y ↦ σ y ^ 2)) = 0) :
    IsContinuousBracketMartingale (pathFiltration ℝ)
      (dynkinProcess (diffusionGenerator b (fun y ↦ σ y ^ 2)) (fun t ω ↦ ω t)
        (diffusionPoissonSol b (fun y ↦ σ y ^ 2) g))
      (diffusionPoissonBracket (fun y ↦ σ y ^ 2)
        (diffusionPoissonSol b (fun y ↦ σ y ^ 2) g))
      (stationaryDiffusionPathLaw b (fun y ↦ σ y ^ 2) P) := by
  obtain ⟨hg_bm, _, hu_c2b, _, ⟨C_φ, _, hφ_bdd⟩, hgen, _, _⟩ :=
    diffusionPoissonSol_properties h hg_cont hg_supp hg_mean
  obtain ⟨C_g, hg_bdd⟩ := hg_bm.exists_abs_le
  let a : ℝ → ℝ := fun y ↦ σ y ^ 2
  let u : ℝ → ℝ := diffusionPoissonSol b a g
  let Q : Measure C(ℝ≥0, ℝ) := stationaryDiffusionPathLaw b a P
  let π : Measure ℝ := diffusionInvariantMeasure b a
  let L := diffusionGenerator b a
  let X : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ := fun t ω ↦ ω t
  let M : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ := dynkinProcess L X u
  let A : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ := diffusionPoissonBracket a u
  let φ : ℝ → ℝ := fun x ↦ a x * (deriv u x) ^ 2
  have : IsProbabilityMeasure π := isProbabilityMeasure_diffusionInvariantMeasure h
  have : IsProbabilityMeasure Q := hP.isProbabilityMeasure_stationaryDiffusionPathLaw h
  obtain ⟨_, ⟨C_u, hu_bdd⟩, _, _⟩ := isContDiffTwoBounded_iff.mp hu_c2b
  have hC_u0 : 0 ≤ C_u := (abs_nonneg _).trans (hu_bdd 0)
  have hC_g0 : 0 ≤ C_g := (abs_nonneg _).trans (hg_bdd 0)
  have hφ_nn : ∀ x, 0 ≤ φ x := fun x ↦ mul_nonneg (h.a_pos x).le (sq_nonneg _)
  have hφ_cont : Continuous φ := h.continuous_a.mul (hu_c2b.continuous_deriv.pow 2)
  have hLu_eq : L u = -g := funext hgen
  have hM_apply : ∀ (t : ℝ≥0) (ω : C(ℝ≥0, ℝ)),
      M t ω = u (ω t) - u (ω 0) + ∫ s in (0 : ℝ)..(t : ℝ), g (ω s.toNNReal) := fun t ω ↦ by
    dsimp only [M]; rw [dynkinProcess_apply, hLu_eq]
    simp only [X, Pi.neg_apply, intervalIntegral.integral_neg, sub_neg_eq_add]
  have hM_bdd : ∀ t : ℝ≥0, ∃ B : ℝ, ∀ ω, |M t ω| ≤ B := fun t ↦ by
    refine ⟨2 * C_u + C_g * (t : ℝ), fun ω ↦ ?_⟩
    rw [hM_apply]
    have hi :=
      (pathIntervalIntegral_zero_props (Q := Q) hg_cont.measurable hg_bdd t.coe_nonneg).2.1 ω
    have h1 := abs_add_le (u (ω t) - u (ω 0)) (∫ s in (0 : ℝ)..(t : ℝ), g (ω s.toNNReal))
    have h2 := abs_sub (u (ω t)) (u (ω 0))
    linarith [hu_bdd (ω t), hu_bdd (ω 0)]
  have hM_px : ∀ x : ℝ, Martingale M (pathFiltration ℝ) (P x) := fun x ↦
    (hP.isMartingaleProblemSolution x).martingale_dynkinProcess hu_c2b
  have hM_Q : Martingale M (pathFiltration ℝ) Q := by
    dsimp only [Q]; rw [stationaryDiffusionPathLaw_def]
    exact martingale_bind_of_forall hP.isMarkovPathLawFamily.measurable
      hP.isMarkovPathLawFamily.isProbabilityMeasure (hM_px 0).stronglyAdapted hM_bdd hM_px
  have hM_cont : ∀ ω, Continuous (M · ω) := fun ω ↦ by
    have heq : (fun t : ℝ≥0 ↦ M t ω) =
        fun t ↦ (u (ω t) - u (ω 0)) + ∫ s in (0 : ℝ)..(t : ℝ), g (ω s.toNNReal) :=
      funext fun t ↦ hM_apply t ω
    rw [heq]
    have hgc : Continuous (fun s : ℝ ↦ g (ω s.toNNReal)) :=
      hg_cont.comp (ω.continuous.comp continuous_real_toNNReal)
    exact ((hu_c2b.continuous.comp ω.continuous).sub continuous_const).add
      ((intervalIntegral.continuous_primitive
        (fun a₁ a₂ ↦ hgc.intervalIntegrable (μ := volume) a₁ a₂) 0).comp NNReal.continuous_coe)
  have hM_zero : ∀ ω, M 0 ω = 0 := dynkinProcess_zero L X u
  have hM_sq : ∀ t : ℝ≥0, MemLp (M t) 2 Q := fun t ↦ by
    obtain ⟨B, hB⟩ := hM_bdd t
    exact memLp_of_bounded (.of_forall fun ω ↦ Set.mem_Icc.mpr (abs_le.mp (hB ω)))
      ((hM_Q.stronglyAdapted t).mono ((pathFiltration ℝ).le t)).aestronglyMeasurable 2
  have hA_props : ∀ t : ℝ≥0, Measurable (A t) ∧ Integrable (A t) Q := fun t ↦ by
    have hp := pathIntervalIntegral_zero_props (Q := Q) hφ_cont.measurable
      (fun x ↦ by rw [abs_of_nonneg (hφ_nn x)]; exact hφ_bdd x) t.coe_nonneg
    exact ⟨hp.1, hp.2.2.1⟩
  have hA_adp : Adapted (pathFiltration ℝ) A := fun t ↦ by
    have hstop_eq : A t = (A t) ∘ pathStop t := by
      ext ω; dsimp only [A, Function.comp_apply]
      rw [diffusionPoissonBracket_apply, diffusionPoissonBracket_apply,
        intervalIntegral.integral_of_le t.coe_nonneg,
        intervalIntegral.integral_of_le t.coe_nonneg]
      refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
      simp [pathStop_apply, min_eq_left (Real.toNNReal_le_iff_le_coe.mpr hs.2)]
    rw [hstop_eq]
    exact (hA_props t).1.comp (measurable_pathStop_pathFiltration t)
  have hA_cont : ∀ ω, Continuous (A · ω) := fun ω ↦ by
    have hφc : Continuous (fun s : ℝ ↦ φ (ω s.toNNReal)) :=
      hφ_cont.comp (ω.continuous.comp continuous_real_toNNReal)
    exact (intervalIntegral.continuous_primitive
      (fun a₁ a₂ ↦ hφc.intervalIntegrable (μ := volume) a₁ a₂) 0).comp NNReal.continuous_coe
  have hA_mono : ∀ ω, Monotone (A · ω) := fun ω t₁ t₂ ht₁₂ ↦ by
    have hφc : Continuous (fun s : ℝ ↦ φ (ω s.toNNReal)) :=
      hφ_cont.comp (ω.continuous.comp continuous_real_toNNReal)
    have hadj := intervalIntegral.integral_add_adjacent_intervals
      (hφc.intervalIntegrable (μ := volume) 0 (t₁ : ℝ))
      (hφc.intervalIntegrable (μ := volume) (t₁ : ℝ) (t₂ : ℝ))
    have hnn : 0 ≤ ∫ s in (t₁ : ℝ)..(t₂ : ℝ), φ (ω s.toNNReal) :=
      intervalIntegral.integral_nonneg (NNReal.coe_le_coe.mpr ht₁₂) fun s _ ↦ hφ_nn _
    dsimp only [A, φ] at hadj ⊢
    rw [diffusionPoissonBracket_apply, diffusionPoissonBracket_apply]
    linarith
  have hA_zero : ∀ ω, A 0 ω = 0 := fun ω ↦ by simp [A]
  have hu2_c2b : IsContDiffTwoBounded (u ^ 2) := isContDiffTwoBounded_sq hu_c2b
  let M2 : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ := dynkinProcess L X (u ^ 2)
  let ψ_ug : ℝ → ℝ := fun x ↦ -2 * u x * g x + φ x
  have hψ_ug_cont : Continuous ψ_ug :=
    ((continuous_const.mul hu_c2b.continuous).mul hg_cont).add hφ_cont
  have hψ_ug_bdd : ∀ x, |ψ_ug x| ≤ 2 * C_u * C_g + C_φ := fun x ↦ by
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [show -2 * u x * g x = -(2 * (u x * g x)) by ring, abs_neg, abs_mul,
        abs_of_nonneg zero_le_two, abs_mul, mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul (hu_bdd x) (hg_bdd x) (abs_nonneg _) hC_u0) zero_le_two
    · rw [abs_of_nonneg (hφ_nn x)]; exact hφ_bdd x
  have hM2_eq : ∀ (t : ℝ≥0) (ω : C(ℝ≥0, ℝ)),
      M2 t ω = u (ω t) ^ 2 - u (ω 0) ^ 2 - ∫ s in (0 : ℝ)..(t : ℝ), ψ_ug (ω s.toNNReal) :=
    fun t ω ↦ by
      dsimp only [M2]
      rw [dynkinProcess_sq_eq, ← intervalIntegral.integral_const_mul]
      congr 1
      refine intervalIntegral.integral_congr fun s _ ↦ ?_
      dsimp only [L, X, a, u, φ, ψ_ug]
      rw [hgen, bilinearCarreDuChamp_diffusionGenerator_self b (fun y ↦ σ y ^ 2) hu_c2b.contDiff]
      ring
  have hM2_bdd : ∀ t : ℝ≥0, ∃ B : ℝ, ∀ ω, |M2 t ω| ≤ B := fun t ↦ by
    refine ⟨2 * C_u ^ 2 + (2 * C_u * C_g + C_φ) * (t : ℝ), fun ω ↦ ?_⟩
    rw [hM2_eq]
    have hi := (pathIntervalIntegral_zero_props (Q := Q) hψ_ug_cont.measurable
      hψ_ug_bdd t.coe_nonneg).2.1 ω
    have h1 := abs_sub (u (ω t) ^ 2 - u (ω 0) ^ 2) (∫ s in (0 : ℝ)..(t : ℝ), ψ_ug (ω s.toNNReal))
    have h2 := abs_sub (u (ω t) ^ 2) (u (ω 0) ^ 2)
    have h3 : |u (ω t) ^ 2| ≤ C_u ^ 2 := by
      rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hu_bdd _) 2
    have h4 : |u (ω 0) ^ 2| ≤ C_u ^ 2 := by
      rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hu_bdd _) 2
    linarith
  have hM2_px : ∀ x : ℝ, Martingale M2 (pathFiltration ℝ) (P x) := fun x ↦
    (hP.isMartingaleProblemSolution x).martingale_dynkinProcess hu2_c2b
  have hM2_Q : Martingale M2 (pathFiltration ℝ) Q := by
    dsimp only [Q]; rw [stationaryDiffusionPathLaw_def]
    exact martingale_bind_of_forall hP.isMarkovPathLawFamily.measurable
      hP.isMarkovPathLawFamily.isProbabilityMeasure (hM2_px 0).stronglyAdapted hM2_bdd hM2_px
  refine isContinuousBracketMartingale_iff.mpr
    ⟨hM_Q, hM_cont, hM_zero, hA_adp, hA_cont, hA_mono, hA_zero, hM_sq,
      fun t ↦ (hA_props t).2, ?_⟩
  have hadp_diff : StronglyAdapted (pathFiltration ℝ) (fun t ω ↦ M t ω ^ 2 - A t ω) :=
    fun t ↦ ((hM_Q.stronglyAdapted t).pow 2).sub ((hA_adp t).stronglyMeasurable)
  have hint_diff : ∀ t : ℝ≥0, Integrable (fun ω ↦ M t ω ^ 2 - A t ω) Q :=
    fun t ↦ (hM_sq t).integrable_sq.sub (hA_props t).2
  refine ⟨hadp_diff, fun a₀ b₀ ha₀b₀ ↦ ?_⟩
  rcases eq_or_lt_of_le ha₀b₀ with rfl | ha₀b₀_lt
  · exact (condExp_of_stronglyMeasurable ((pathFiltration ℝ).le a₀)
      (hadp_diff a₀) (hint_diff a₀)).eventuallyEq
  refine (ae_eq_condExp_of_forall_setIntegral_eq ((pathFiltration ℝ).le a₀) (hint_diff b₀)
    (fun E _ _ ↦ (hint_diff a₀).integrableOn) (fun E hE _ ↦ ?_)
    (hadp_diff a₀).aestronglyMeasurable).symm
  have hE_bor : MeasurableSet E := (pathFiltration ℝ).le a₀ E hE
  suffices hmain : ∫ ω in E, (M b₀ ω ^ 2 - M a₀ ω ^ 2) ∂Q =
      ∫ ω in E, (A b₀ ω - A a₀ ω) ∂Q by
    have hL : ∫ ω in E, (M b₀ ω ^ 2 - A b₀ ω) ∂Q - ∫ ω in E, (M a₀ ω ^ 2 - A a₀ ω) ∂Q =
        (∫ ω in E, (M b₀ ω ^ 2 - M a₀ ω ^ 2) ∂Q) - ∫ ω in E, (A b₀ ω - A a₀ ω) ∂Q := by
      rw [integral_sub (hM_sq b₀).integrable_sq.integrableOn (hA_props b₀).2.integrableOn,
        integral_sub (hM_sq a₀).integrable_sq.integrableOn (hA_props a₀).2.integrableOn,
        integral_sub (hM_sq b₀).integrable_sq.integrableOn (hM_sq a₀).integrable_sq.integrableOn,
        integral_sub (hA_props b₀).2.integrableOn (hA_props a₀).2.integrableOn]
      ring
    linarith
  have horth_a₀ : ∫ ω in E, M a₀ ω * (M b₀ ω - M a₀ ω) ∂Q = 0 :=
    setIntegral_mul_martingale_sub_eq_zero hM_Q hM_sq le_rfl ha₀b₀_lt.le hE
      (hM_Q.stronglyAdapted a₀) (hM_sq a₀)
  have hsq_inc : ∫ ω in E, (M b₀ ω ^ 2 - M a₀ ω ^ 2) ∂Q =
      ∫ ω in E, (M b₀ ω - M a₀ ω) ^ 2 ∂Q := by
    have hid : (fun ω ↦ M b₀ ω ^ 2 - M a₀ ω ^ 2) =
        fun ω ↦ (M b₀ ω - M a₀ ω) ^ 2 + 2 * (M a₀ ω * (M b₀ ω - M a₀ ω)) := by ext ω; ring
    have hint1 : IntegrableOn (fun ω ↦ (M b₀ ω - M a₀ ω) ^ 2) E Q :=
      ((hM_sq b₀).sub (hM_sq a₀)).integrable_sq.integrableOn
    have hint2 : IntegrableOn (fun ω ↦ M a₀ ω * (M b₀ ω - M a₀ ω)) E Q :=
      ((hM_sq a₀).integrable_mul ((hM_sq b₀).sub (hM_sq a₀))).integrableOn
    rw [hid, setIntegral_add_eq hint1 (hint2.const_mul 2), integral_const_mul, horth_a₀,
      mul_zero, add_zero]
  rw [hsq_inc]
  have hg_slice : ∀ {s r : ℝ≥0}, s ≤ r →
      Measurable (fun ω : C(ℝ≥0, ℝ) ↦ ∫ v in (s : ℝ)..(r : ℝ), g (ω v.toNNReal)) ∧
        (∀ ω : C(ℝ≥0, ℝ), |∫ v in (s : ℝ)..(r : ℝ), g (ω v.toNNReal)| ≤
          C_g * ((r : ℝ) - (s : ℝ))) ∧
        Integrable (fun ω : C(ℝ≥0, ℝ) ↦ ∫ v in (s : ℝ)..(r : ℝ), g (ω v.toNNReal)) Q ∧
        Integrable (fun ω : C(ℝ≥0, ℝ) ↦ (∫ v in (s : ℝ)..(r : ℝ), g (ω v.toNNReal)) ^ 2) Q :=
    fun hsr ↦ pathSliceIntegral_props (Q := Q) (fun ω v ↦ g (ω v.toNNReal))
      (measurable_eval_toNNReal hg_cont.measurable)
      (fun ω ↦ hg_cont.comp (ω.continuous.comp continuous_real_toNNReal))
      (fun _ _ ↦ hg_bdd _) hsr
  have hdiff_slice : ∀ {s r : ℝ≥0}, s ≤ r →
      Measurable (fun ω : C(ℝ≥0, ℝ) ↦ 2 * ∫ v in (s : ℝ)..(r : ℝ),
        (u (ω r) - u (ω v.toNNReal)) * g (ω v.toNNReal)) ∧
        (∀ ω : C(ℝ≥0, ℝ), |2 * ∫ v in (s : ℝ)..(r : ℝ),
          (u (ω r) - u (ω v.toNNReal)) * g (ω v.toNNReal)| ≤
          4 * C_u * C_g * ((r : ℝ) - (s : ℝ))) ∧
        Integrable (fun ω : C(ℝ≥0, ℝ) ↦ 2 * ∫ v in (s : ℝ)..(r : ℝ),
          (u (ω r) - u (ω v.toNNReal)) * g (ω v.toNNReal)) Q := by
    intro s r hsr
    let F_sr : C(ℝ≥0, ℝ) → ℝ → ℝ :=
      fun ω v ↦ (u (ω r) - u (ω v.toNNReal)) * g (ω v.toNNReal)
    have hF_cont_pair : Continuous (Function.uncurry F_sr) := by
      have hc1 : Continuous (fun p : C(ℝ≥0, ℝ) × ℝ ↦ u (p.1 r)) :=
        hu_c2b.continuous.comp ((continuous_eval_const r).comp continuous_fst)
      have hc2 : Continuous (fun p : C(ℝ≥0, ℝ) × ℝ ↦ u (p.1 p.2.toNNReal)) :=
        hu_c2b.continuous.comp (continuous_eval.comp
          (continuous_fst.prodMk (continuous_real_toNNReal.comp continuous_snd)))
      have hc3 : Continuous (fun p : C(ℝ≥0, ℝ) × ℝ ↦ g (p.1 p.2.toNNReal)) :=
        hg_cont.comp (continuous_eval.comp
          (continuous_fst.prodMk (continuous_real_toNNReal.comp continuous_snd)))
      exact (hc1.sub hc2).mul hc3
    have hp := pathSliceIntegral_props (Q := Q) F_sr (C := 2 * C_u * C_g)
      hF_cont_pair.measurable
      (fun ω ↦ (continuous_const.sub (hu_c2b.continuous.comp
        (ω.continuous.comp continuous_real_toNNReal))).mul
        (hg_cont.comp (ω.continuous.comp continuous_real_toNNReal)))
      (fun ω v ↦ by
        dsimp only [F_sr]
        rw [abs_mul]
        exact mul_le_mul ((abs_sub _ _).trans (by linarith [hu_bdd (ω r), hu_bdd (ω v.toNNReal)]))
          (hg_bdd _) (abs_nonneg _) (by positivity)) hsr
    exact ⟨measurable_const.mul hp.1, fun ω ↦ by
      rw [abs_mul, abs_of_nonneg zero_le_two]
      exact (mul_le_mul_of_nonneg_left (hp.2.1 ω) zero_le_two).trans_eq (by ring),
      hp.2.2.1.const_mul 2⟩
  have hstep : ∀ {s r : ℝ≥0}, a₀ ≤ s → s ≤ r →
      ∫ ω in E, (M r ω - M s ω) ^ 2 ∂Q =
        (∫ ω in E, (A r ω - A s ω) ∂Q) +
          (∫ ω in E, (2 * ∫ v in (s : ℝ)..(r : ℝ),
            (u (ω r) - u (ω v.toNNReal)) * g (ω v.toNNReal)) ∂Q) +
          ∫ ω in E, (∫ v in (s : ℝ)..(r : ℝ), g (ω v.toNNReal)) ^ 2 ∂Q := by
    intro s r has hsr
    let Ig : C(ℝ≥0, ℝ) → ℝ := fun ω ↦ ∫ v in (s : ℝ)..(r : ℝ), g (ω v.toNNReal)
    obtain ⟨hIg_meas, hIg_bdd, _, hIg2_int⟩ := hg_slice hsr
    have hM_sub : ∀ ω, M r ω - M s ω = u (ω r) - u (ω s) + Ig ω := fun ω ↦ by
      rw [hM_apply r ω, hM_apply s ω]
      have hgc : Continuous (fun v : ℝ ↦ g (ω v.toNNReal)) :=
        hg_cont.comp (ω.continuous.comp continuous_real_toNNReal)
      have hadj := intervalIntegral.integral_add_adjacent_intervals
        (hgc.intervalIntegrable (μ := volume) 0 (s : ℝ))
        (hgc.intervalIntegrable (μ := volume) (s : ℝ) (r : ℝ))
      dsimp only [Ig]; linarith
    have hpt : ∀ ω, (M r ω - M s ω) ^ 2 =
        (u (ω r) ^ 2 - u (ω s) ^ 2) - 2 * (u (ω s) * (M r ω - M s ω)) +
          2 * u (ω r) * Ig ω + Ig ω ^ 2 := fun ω ↦ by
      rw [hM_sub ω]; ring
    have hus_sm : StronglyMeasurable[pathFiltration ℝ s] (fun ω : C(ℝ≥0, ℝ) ↦ u (ω s)) :=
      hu_c2b.continuous.stronglyMeasurable.comp_measurable (measurable_eval_pathFiltration s)
    have hus_sq : MemLp (fun ω : C(ℝ≥0, ℝ) ↦ u (ω s)) 2 Q :=
      memLp_of_bounded
        (.of_forall fun (ω : C(ℝ≥0, ℝ)) ↦ Set.mem_Icc.mpr (abs_le.mp (hu_bdd (ω s))))
        (hus_sm.mono ((pathFiltration ℝ).le s)).aestronglyMeasurable 2
    have horth_us : ∫ ω in E, u (ω s) * (M r ω - M s ω) ∂Q = 0 :=
      setIntegral_mul_martingale_sub_eq_zero hM_Q hM_sq has hsr hE hus_sm hus_sq
    have hM2_zero : ∫ ω in E, (M2 r ω - M2 s ω) ∂Q = 0 := by
      have hEs : MeasurableSet[pathFiltration ℝ s] E := (pathFiltration ℝ).mono has E hE
      rw [integral_sub (hM2_Q.integrable r).integrableOn (hM2_Q.integrable s).integrableOn,
        hM2_Q.setIntegral_eq hsr hEs, sub_self]
    let ψ_part : ℝ → ℝ := fun x ↦ -2 * u x * g x
    have hψ_part_cont : Continuous ψ_part :=
      (continuous_const.mul hu_c2b.continuous).mul hg_cont
    let Jug : C(ℝ≥0, ℝ) → ℝ :=
      fun ω ↦ ∫ v in (s : ℝ)..(r : ℝ), ψ_part (ω v.toNNReal)
    have hJug_int : Integrable Jug Q :=
      (pathSliceIntegral_props (Q := Q) (fun ω v ↦ ψ_part (ω v.toNNReal)) (C := 2 * C_u * C_g)
        (measurable_eval_toNNReal hψ_part_cont.measurable)
        (fun ω ↦ hψ_part_cont.comp (ω.continuous.comp continuous_real_toNNReal))
        (fun ω v ↦ by
          dsimp only [ψ_part]
          rw [show -2 * u (ω v.toNNReal) * g (ω v.toNNReal) =
              -(2 * (u (ω v.toNNReal) * g (ω v.toNNReal))) by ring,
            abs_neg, abs_mul, abs_of_nonneg zero_le_two, abs_mul, mul_assoc]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul (hu_bdd _) (hg_bdd _) (abs_nonneg _) hC_u0) zero_le_two) hsr).2.2.1
    have hM2_sub : ∀ ω, M2 r ω - M2 s ω = (u (ω r) ^ 2 - u (ω s) ^ 2) - Jug ω -
        (A r ω - A s ω) := fun ω ↦ by
      rw [hM2_eq r ω, hM2_eq s ω]
      have hψc : Continuous (fun v : ℝ ↦ ψ_ug (ω v.toNNReal)) :=
        hψ_ug_cont.comp (ω.continuous.comp continuous_real_toNNReal)
      have hf1 : Continuous (fun v : ℝ ↦ ψ_part (ω v.toNNReal)) :=
        hψ_part_cont.comp (ω.continuous.comp continuous_real_toNNReal)
      have hf2 : Continuous (fun v : ℝ ↦ φ (ω v.toNNReal)) :=
        hφ_cont.comp (ω.continuous.comp continuous_real_toNNReal)
      have hadj := intervalIntegral.integral_add_adjacent_intervals
        (hψc.intervalIntegrable (μ := volume) 0 (s : ℝ))
        (hψc.intervalIntegrable (μ := volume) (s : ℝ) (r : ℝ))
      have hsplit : ∫ v in (s : ℝ)..(r : ℝ), ψ_ug (ω v.toNNReal) =
          Jug ω + ∫ v in (s : ℝ)..(r : ℝ), φ (ω v.toNNReal) :=
        intervalIntegral.integral_add
          (hf1.intervalIntegrable (μ := volume) (s : ℝ) (r : ℝ))
          (hf2.intervalIntegrable (μ := volume) (s : ℝ) (r : ℝ))
      have hA_adj := intervalIntegral.integral_add_adjacent_intervals
        (hf2.intervalIntegrable (μ := volume) 0 (s : ℝ))
        (hf2.intervalIntegrable (μ := volume) (s : ℝ) (r : ℝ))
      have hAr : A r ω = ∫ v in (0 : ℝ)..(r : ℝ), φ (ω v.toNNReal) :=
        diffusionPoissonBracket_apply a u r ω
      have hAs : A s ω = ∫ v in (0 : ℝ)..(s : ℝ), φ (ω v.toNNReal) :=
        diffusionPoissonBracket_apply a u s ω
      linarith
    have hu2_int : ∀ t : ℝ≥0, Integrable (fun ω : C(ℝ≥0, ℝ) ↦ u (ω t) ^ 2) Q := fun t ↦
      Integrable.of_bound
        ((hu_c2b.continuous.comp (continuous_eval_const t)).pow 2).aestronglyMeasurable
        (C_u ^ 2) (.of_forall fun ω ↦ by
          rw [Real.norm_eq_abs, abs_pow]
          exact pow_le_pow_left₀ (abs_nonneg _) (hu_bdd _) 2)
    have hu2_diff_int : IntegrableOn (fun ω ↦ u (ω r) ^ 2 - u (ω s) ^ 2) E Q :=
      integrableOn_sub_fn (hu2_int r).integrableOn (hu2_int s).integrableOn
    have hA_diff_int : IntegrableOn (fun ω ↦ A r ω - A s ω) E Q :=
      integrableOn_sub_fn (hA_props r).2.integrableOn (hA_props s).2.integrableOn
    have hu2_eq_int : ∫ ω in E, (u (ω r) ^ 2 - u (ω s) ^ 2) ∂Q =
        (∫ ω in E, Jug ω ∂Q) + ∫ ω in E, (A r ω - A s ω) ∂Q := by
      have h1 : ∫ ω in E, (M2 r ω - M2 s ω) ∂Q =
          (∫ ω in E, (u (ω r) ^ 2 - u (ω s) ^ 2) ∂Q) - (∫ ω in E, Jug ω ∂Q) -
            ∫ ω in E, (A r ω - A s ω) ∂Q := by
        rw [funext hM2_sub,
          setIntegral_sub_eq (integrableOn_sub_fn hu2_diff_int hJug_int.integrableOn) hA_diff_int,
          setIntegral_sub_eq hu2_diff_int hJug_int.integrableOn]
      linarith
    have hurIg_int : Integrable (fun ω ↦ 2 * u (ω r) * Ig ω) Q :=
      Integrable.of_bound (((continuous_const.mul (hu_c2b.continuous.comp
        (continuous_eval_const r))).measurable.mul hIg_meas).aestronglyMeasurable)
        (2 * C_u * (C_g * ((r : ℝ) - (s : ℝ)))) (.of_forall fun ω ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg zero_le_two, mul_assoc]
          exact (mul_le_mul_of_nonneg_left
            (mul_le_mul (hu_bdd (ω r)) (hIg_bdd ω) (abs_nonneg _) hC_u0)
            zero_le_two).trans_eq (by ring))
    have horth_int : IntegrableOn (fun ω ↦ 2 * (u (ω s) * (M r ω - M s ω))) E Q :=
      ((hus_sq.integrable_mul ((hM_sq r).sub (hM_sq s))).const_mul 2).integrableOn
    have hcomb_ug : ∀ ω, Jug ω + 2 * u (ω r) * Ig ω =
        2 * ∫ v in (s : ℝ)..(r : ℝ), (u (ω r) - u (ω v.toNNReal)) * g (ω v.toNNReal) :=
      fun ω ↦ by
        dsimp only [Jug, Ig, ψ_part]
        have hf1 : Continuous (fun v : ℝ ↦ -2 * u (ω v.toNNReal) * g (ω v.toNNReal)) :=
          ((continuous_const.mul hu_c2b.continuous).mul hg_cont).comp
            (ω.continuous.comp continuous_real_toNNReal)
        have hf2 : Continuous (fun v : ℝ ↦ 2 * u (ω r) * g (ω v.toNNReal)) :=
          continuous_const.mul (hg_cont.comp (ω.continuous.comp continuous_real_toNNReal))
        rw [← intervalIntegral.integral_const_mul (2 * u (ω r)),
          ← intervalIntegral.integral_add
            (hf1.intervalIntegrable (μ := volume) (s : ℝ) (r : ℝ))
            (hf2.intervalIntegrable (μ := volume) (s : ℝ) (r : ℝ)),
          ← intervalIntegral.integral_const_mul 2]
        exact intervalIntegral.integral_congr fun v _ ↦ by ring
    rw [funext hpt,
      setIntegral_add_eq
        (integrableOn_add_fn (integrableOn_sub_fn hu2_diff_int horth_int) hurIg_int.integrableOn)
        hIg2_int.integrableOn,
      setIntegral_add_eq (integrableOn_sub_fn hu2_diff_int horth_int) hurIg_int.integrableOn,
      setIntegral_sub_eq hu2_diff_int horth_int, integral_const_mul, horth_us, mul_zero, sub_zero,
      hu2_eq_int, show (∫ ω in E, Jug ω ∂Q + ∫ ω in E, (A r ω - A s ω) ∂Q) +
        ∫ ω in E, 2 * u (ω r) * Ig ω ∂Q =
        (∫ ω in E, (A r ω - A s ω) ∂Q) +
          (∫ ω in E, Jug ω ∂Q + ∫ ω in E, 2 * u (ω r) * Ig ω ∂Q) by ring,
      ← setIntegral_add_eq hJug_int.integrableOn hurIg_int.integrableOn, funext hcomb_ug]
  have htel_M : ∀ (m j : ℕ), j ≤ m + 1 →
      ∑ k ∈ Finset.range j,
        ∫ ω in E, (M (bracketGrid a₀ b₀ m (k + 1)) ω - M (bracketGrid a₀ b₀ m k) ω) ^ 2 ∂Q =
      ∫ ω in E, (M (bracketGrid a₀ b₀ m j) ω - M a₀ ω) ^ 2 ∂Q := by
    intro m j
    induction j with
    | zero => simp [bracketGrid_zero]
    | succ j ih =>
      intro hj
      rw [Finset.sum_range_succ, ih (Nat.le_of_succ_le hj)]
      let tj := bracketGrid a₀ b₀ m j
      let tj1 := bracketGrid a₀ b₀ m (j + 1)
      have hatj : a₀ ≤ tj := le_bracketGrid a₀ b₀ m j
      have htj_le : tj ≤ tj1 := bracketGrid_mono a₀ b₀ m (Nat.le_succ j)
      have horth_j : ∫ ω in E, (M tj ω - M a₀ ω) * (M tj1 ω - M tj ω) ∂Q = 0 :=
        setIntegral_mul_martingale_sub_eq_zero hM_Q hM_sq hatj htj_le hE
          ((hM_Q.stronglyAdapted tj).sub
            ((hM_Q.stronglyAdapted a₀).mono ((pathFiltration ℝ).mono hatj)))
          ((hM_sq tj).sub (hM_sq a₀))
      have hid : (fun ω ↦ (M tj1 ω - M a₀ ω) ^ 2) = fun ω ↦
          ((M tj ω - M a₀ ω) ^ 2 + (M tj1 ω - M tj ω) ^ 2) +
            2 * ((M tj ω - M a₀ ω) * (M tj1 ω - M tj ω)) := by ext ω; ring
      have hint1 : IntegrableOn (fun ω ↦ (M tj ω - M a₀ ω) ^ 2) E Q :=
        ((hM_sq tj).sub (hM_sq a₀)).integrable_sq.integrableOn
      have hint2 : IntegrableOn (fun ω ↦ (M tj1 ω - M tj ω) ^ 2) E Q :=
        ((hM_sq tj1).sub (hM_sq tj)).integrable_sq.integrableOn
      have hint3 : IntegrableOn (fun ω ↦ (M tj ω - M a₀ ω) * (M tj1 ω - M tj ω)) E Q :=
        (((hM_sq tj).sub (hM_sq a₀)).integrable_mul ((hM_sq tj1).sub (hM_sq tj))).integrableOn
      change (∫ ω in E, (M tj ω - M a₀ ω) ^ 2 ∂Q) +
          ∫ ω in E, (M tj1 ω - M tj ω) ^ 2 ∂Q = ∫ ω in E, (M tj1 ω - M a₀ ω) ^ 2 ∂Q
      rw [hid, setIntegral_add_eq (integrableOn_add_fn hint1 hint2) (hint3.const_mul 2),
        setIntegral_add_eq hint1 hint2, integral_const_mul, horth_j, mul_zero, add_zero]
  have htel_A : ∀ (m j : ℕ),
      ∑ k ∈ Finset.range j,
        ∫ ω in E, (A (bracketGrid a₀ b₀ m (k + 1)) ω - A (bracketGrid a₀ b₀ m k) ω) ∂Q =
      ∫ ω in E, (A (bracketGrid a₀ b₀ m j) ω - A a₀ ω) ∂Q := by
    intro m j
    induction j with
    | zero => simp [bracketGrid_zero]
    | succ j ih =>
      rw [Finset.sum_range_succ, ih, ← setIntegral_add_eq
        (integrableOn_sub_fn (hA_props _).2.integrableOn (hA_props _).2.integrableOn)
        (integrableOn_sub_fn (hA_props _).2.integrableOn (hA_props _).2.integrableOn)]
      exact integral_congr_ae (.of_forall fun ω ↦ by ring)
  let R₁ : ℕ → C(ℝ≥0, ℝ) → ℝ := fun m ω ↦
    ∑ k ∈ Finset.range (m + 1), 2 * ∫ v in (bracketGrid a₀ b₀ m k : ℝ)..
      (bracketGrid a₀ b₀ m (k + 1) : ℝ),
      (u (ω (bracketGrid a₀ b₀ m (k + 1))) - u (ω v.toNNReal)) * g (ω v.toNNReal)
  let R₂ : ℕ → C(ℝ≥0, ℝ) → ℝ := fun m ω ↦
    ∑ k ∈ Finset.range (m + 1),
      (∫ v in (bracketGrid a₀ b₀ m k : ℝ)..(bracketGrid a₀ b₀ m (k + 1) : ℝ),
        g (ω v.toNNReal)) ^ 2
  have hgrid_diff : ∀ (m k : ℕ),
      (bracketGrid a₀ b₀ m (k + 1) : ℝ) - (bracketGrid a₀ b₀ m k : ℝ) =
        ((b₀ : ℝ) - (a₀ : ℝ)) / ((m + 1 : ℕ) : ℝ) := fun m k ↦ by
    dsimp only [bracketGrid]; push_cast [NNReal.coe_sub ha₀b₀_lt.le]; ring
  have hR₁_meas : ∀ m, Measurable (R₁ m) := fun m ↦
    Finset.measurable_sum _ fun k _ ↦ (hdiff_slice (bracketGrid_mono a₀ b₀ m (Nat.le_succ k))).1
  have hR₂_meas : ∀ m, Measurable (R₂ m) := fun m ↦
    Finset.measurable_sum _ fun k _ ↦
      (hg_slice (bracketGrid_mono a₀ b₀ m (Nat.le_succ k))).1.pow_const 2
  have hlen_pos : 0 < (b₀ : ℝ) - (a₀ : ℝ) := sub_pos.mpr (NNReal.coe_lt_coe.mpr ha₀b₀_lt)
  have hR₁_bdd : ∀ m ω, ‖R₁ m ω‖ ≤ 4 * C_u * C_g * ((b₀ : ℝ) - (a₀ : ℝ)) := fun m ω ↦ by
    rw [Real.norm_eq_abs]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ k ∈ Finset.range (m + 1),
          |2 * ∫ v in (bracketGrid a₀ b₀ m k : ℝ)..(bracketGrid a₀ b₀ m (k + 1) : ℝ),
            (u (ω (bracketGrid a₀ b₀ m (k + 1))) - u (ω v.toNNReal)) * g (ω v.toNNReal)|
        ≤ ∑ _ ∈ Finset.range (m + 1),
            4 * C_u * C_g * (((b₀ : ℝ) - (a₀ : ℝ)) / ((m + 1 : ℕ) : ℝ)) :=
          Finset.sum_le_sum fun k _ ↦ by
            have hb := (hdiff_slice (bracketGrid_mono a₀ b₀ m (Nat.le_succ k))).2.1 ω
            rwa [hgrid_diff m k] at hb
      _ = 4 * C_u * C_g * ((b₀ : ℝ) - (a₀ : ℝ)) := by
          simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          have hm1 : ((m + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
          field_simp [hm1]
  have hR₁_pt : ∀ ω, Tendsto (fun m ↦ R₁ m ω) atTop (𝓝 0) := fun ω ↦ by
    have huc : UniformContinuousOn (fun r : ℝ≥0 ↦ u (ω r)) (Icc a₀ b₀) :=
      isCompact_Icc.uniformContinuousOn_of_continuous
        (hu_c2b.continuous.comp ω.continuous).continuousOn
    rw [Metric.tendsto_atTop]
    intro ε hε
    let η : ℝ := ε / (2 * (C_g + 1) * ((b₀ : ℝ) - (a₀ : ℝ)))
    have hη : 0 < η := div_pos hε (by positivity)
    obtain ⟨δ, hδ, hosc⟩ := Metric.uniformContinuousOn_iff.mp huc η hη
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp
      (tendsto_const_nhds.div_atTop
        ((tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 1)) :
        Tendsto (fun m : ℕ ↦ ((b₀ : ℝ) - (a₀ : ℝ)) / ((m + 1 : ℕ) : ℝ)) atTop (𝓝 0)) δ hδ
    refine ⟨N, fun m hm ↦ ?_⟩
    rw [Real.dist_eq, sub_zero]
    have hterm : ∀ k ∈ Finset.range (m + 1),
        |2 * ∫ v in (bracketGrid a₀ b₀ m k : ℝ)..(bracketGrid a₀ b₀ m (k + 1) : ℝ),
          (u (ω (bracketGrid a₀ b₀ m (k + 1))) - u (ω v.toNNReal)) * g (ω v.toNNReal)| ≤
          2 * η * C_g * (((b₀ : ℝ) - (a₀ : ℝ)) / ((m + 1 : ℕ) : ℝ)) := fun k hk ↦ by
      rw [Finset.mem_range] at hk
      have hle : bracketGrid a₀ b₀ m k ≤ bracketGrid a₀ b₀ m (k + 1) :=
        bracketGrid_mono a₀ b₀ m (Nat.le_succ k)
      have hk1_mem : bracketGrid a₀ b₀ m (k + 1) ∈ Icc a₀ b₀ :=
        ⟨le_bracketGrid a₀ b₀ m (k + 1),
          (bracketGrid_mono a₀ b₀ m hk).trans_eq (bracketGrid_top ha₀b₀_lt.le m)⟩
      have hm_δ := hN m hm
      rw [Real.dist_eq, sub_zero, abs_of_pos (div_pos hlen_pos (by positivity))] at hm_δ
      rw [abs_mul, abs_of_nonneg zero_le_two]
      have hi := abs_intervalIntegral_le_of_abs_le
        (f := fun v ↦ (u (ω (bracketGrid a₀ b₀ m (k + 1))) - u (ω v.toNNReal)) * g (ω v.toNNReal))
        (C := η * C_g) (NNReal.coe_le_coe.mpr hle) fun v hv ↦ by
          rw [uIoc_of_le (NNReal.coe_le_coe.mpr hle)] at hv
          have hv0 : 0 ≤ v := (bracketGrid a₀ b₀ m k).coe_nonneg.trans hv.1.le
          have hv_le1 : v.toNNReal ≤ bracketGrid a₀ b₀ m (k + 1) :=
            Real.toNNReal_le_iff_le_coe.mpr hv.2
          have hv_ge0 : bracketGrid a₀ b₀ m k ≤ v.toNNReal :=
            (Real.le_toNNReal_iff_coe_le hv0).mpr hv.1.le
          have hv_mem : v.toNNReal ∈ Icc a₀ b₀ :=
            ⟨(le_bracketGrid a₀ b₀ m k).trans hv_ge0, hv_le1.trans hk1_mem.2⟩
          have hdist_v : dist (bracketGrid a₀ b₀ m (k + 1)) v.toNNReal < δ := by
            rw [NNReal.dist_eq, abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hv_le1)),
              Real.coe_toNNReal v hv0]
            linarith [hv.1, hgrid_diff m k]
          have hu_lt := hosc _ hk1_mem _ hv_mem hdist_v
          rw [Real.dist_eq] at hu_lt
          rw [abs_mul]
          exact mul_le_mul hu_lt.le (hg_bdd _) (abs_nonneg _) hη.le
      rw [hgrid_diff m k] at hi
      exact (mul_le_mul_of_nonneg_left hi zero_le_two).trans_eq (by ring)
    have hsum_le : |R₁ m ω| ≤ 2 * η * C_g * ((b₀ : ℝ) - (a₀ : ℝ)) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum hterm).trans_eq ?_)
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      have hm1 : ((m + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
      field_simp [hm1]
    have hstrict : 2 * η * C_g * ((b₀ : ℝ) - (a₀ : ℝ)) < ε := by
      dsimp only [η]
      calc 2 * (ε / (2 * (C_g + 1) * ((b₀ : ℝ) - (a₀ : ℝ)))) * C_g * ((b₀ : ℝ) - (a₀ : ℝ))
          = ε * (C_g / (C_g + 1)) := by field_simp [hlen_pos.ne', (by positivity : C_g + 1 ≠ 0)]
        _ < ε * 1 := mul_lt_mul_of_pos_left ((div_lt_one (by positivity)).mpr (by linarith)) hε
        _ = ε := mul_one ε
    exact hsum_le.trans_lt hstrict
  have hR₁_tendsto : Tendsto (fun m ↦ ∫ ω in E, R₁ m ω ∂Q) atTop (𝓝 0) := by
    simpa only [integral_zero] using
      tendsto_integral_of_dominated_convergence (μ := Q.restrict E)
        (fun _ ↦ 4 * C_u * C_g * ((b₀ : ℝ) - (a₀ : ℝ)))
        (fun m ↦ (hR₁_meas m).aestronglyMeasurable) (integrable_const _)
        (fun m ↦ .of_forall (hR₁_bdd m)) (.of_forall hR₁_pt)
  have hR₂_bdd : ∀ m ω, 0 ≤ R₂ m ω ∧
      R₂ m ω ≤ C_g ^ 2 * ((b₀ : ℝ) - (a₀ : ℝ)) ^ 2 / ((m + 1 : ℕ) : ℝ) := fun m ω ↦ by
    refine ⟨Finset.sum_nonneg fun _ _ ↦ sq_nonneg _, ?_⟩
    calc R₂ m ω ≤ ∑ _ ∈ Finset.range (m + 1),
          (C_g * (((b₀ : ℝ) - (a₀ : ℝ)) / ((m + 1 : ℕ) : ℝ))) ^ 2 :=
          Finset.sum_le_sum fun k _ ↦ by
            have hi := (hg_slice (bracketGrid_mono a₀ b₀ m (Nat.le_succ k))).2.1 ω
            rw [hgrid_diff m k] at hi
            rw [← sq_abs (∫ v in _.._, _)]
            exact pow_le_pow_left₀ (abs_nonneg _) hi 2
      _ = C_g ^ 2 * ((b₀ : ℝ) - (a₀ : ℝ)) ^ 2 / ((m + 1 : ℕ) : ℝ) := by
          simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          have hm1 : ((m + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
          field_simp [hm1]
  have hR₂_tendsto : Tendsto (fun m ↦ ∫ ω in E, R₂ m ω ∂Q) atTop (𝓝 0) := by
    refine squeeze_zero (fun m ↦ setIntegral_nonneg hE_bor fun ω _ ↦ (hR₂_bdd m ω).1)
      (fun m ↦ ?_)
      (tendsto_const_nhds.div_atTop
        ((tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 1)) :
        Tendsto (fun m : ℕ ↦ C_g ^ 2 * ((b₀ : ℝ) - (a₀ : ℝ)) ^ 2 / ((m + 1 : ℕ) : ℝ))
          atTop (𝓝 0))
    have hint_m : IntegrableOn (R₂ m) E Q :=
      Integrable.of_bound (hR₂_meas m).aestronglyMeasurable.restrict
        (C_g ^ 2 * ((b₀ : ℝ) - (a₀ : ℝ)) ^ 2 / ((m + 1 : ℕ) : ℝ))
        (.of_forall fun ω ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (hR₂_bdd m ω).1]; exact (hR₂_bdd m ω).2)
    refine (setIntegral_mono_on hint_m integrableOn_const hE_bor fun ω _ ↦ (hR₂_bdd m ω).2).trans ?_
    rw [setIntegral_const, smul_eq_mul]
    exact mul_le_of_le_one_left (by positivity)
      ((measureReal_mono (Set.subset_univ E)).trans measureReal_le_one)
  have hgrid_eq : ∀ m : ℕ,
      ∫ ω in E, (M b₀ ω - M a₀ ω) ^ 2 ∂Q =
        (∫ ω in E, (A b₀ ω - A a₀ ω) ∂Q) + (∫ ω in E, R₁ m ω ∂Q) + ∫ ω in E, R₂ m ω ∂Q := by
    intro m
    have hM_sum := htel_M m (m + 1) le_rfl
    have hA_sum := htel_A m (m + 1)
    rw [bracketGrid_top ha₀b₀_lt.le m] at hM_sum hA_sum
    rw [← hM_sum, ← hA_sum]
    have hstep_k : ∀ k ∈ Finset.range (m + 1),
        ∫ ω in E, (M (bracketGrid a₀ b₀ m (k + 1)) ω - M (bracketGrid a₀ b₀ m k) ω) ^ 2 ∂Q =
          (∫ ω in E, (A (bracketGrid a₀ b₀ m (k + 1)) ω - A (bracketGrid a₀ b₀ m k) ω) ∂Q) +
            (∫ ω in E, (2 * ∫ v in (bracketGrid a₀ b₀ m k : ℝ)..(bracketGrid a₀ b₀ m (k + 1) : ℝ),
              (u (ω (bracketGrid a₀ b₀ m (k + 1))) - u (ω v.toNNReal)) * g (ω v.toNNReal)) ∂Q) +
            ∫ ω in E, (∫ v in (bracketGrid a₀ b₀ m k : ℝ)..(bracketGrid a₀ b₀ m (k + 1) : ℝ),
              g (ω v.toNNReal)) ^ 2 ∂Q :=
      fun k _ ↦ hstep (le_bracketGrid a₀ b₀ m k) (bracketGrid_mono a₀ b₀ m (Nat.le_succ k))
    rw [Finset.sum_congr rfl hstep_k, Finset.sum_add_distrib, Finset.sum_add_distrib]
    congr 2
    · exact (setIntegral_finset_sum_range (m + 1) _ fun k _ ↦
        (hdiff_slice (bracketGrid_mono a₀ b₀ m (Nat.le_succ k))).2.2.integrableOn).symm
    · exact (setIntegral_finset_sum_range (m + 1) _ fun k _ ↦
        (hg_slice (bracketGrid_mono a₀ b₀ m (Nat.le_succ k))).2.2.2.integrableOn).symm
  have hlim_rhs : Tendsto
      (fun m ↦ (∫ ω in E, (A b₀ ω - A a₀ ω) ∂Q) + (∫ ω in E, R₁ m ω ∂Q) + ∫ ω in E, R₂ m ω ∂Q)
      atTop (𝓝 (∫ ω in E, (A b₀ ω - A a₀ ω) ∂Q)) := by
    simpa only [add_zero] using (tendsto_const_nhds.add hR₁_tendsto).add hR₂_tendsto
  exact tendsto_nhds_unique (tendsto_const_nhds.congr hgrid_eq) hlim_rhs

end ContinuousBracketMartingale

/-! ### 3. Ornstein–Uhlenbeck Non-Vacuity Witness -/

section OrnsteinUhlenbeckWitness

/-- **Active Ornstein–Uhlenbeck Poisson-equation witness**: for standard one-dimensional
Ornstein–Uhlenbeck coefficients `b(x) = -x` and `σ(x) = √2` (whose invariant probability measure is
`gaussianReal 0 1`), there exists a continuous, compactly supported, centered observable `g : ℝ → ℝ`
such that `u = diffusionPoissonSol (fun y ↦ -y) (fun _ ↦ √2 ^ 2) g` belongs to
`IsContDiffTwoBounded`, solves `diffusionGenerator ... u = -g` everywhere, satisfies
`0 < deriv u 0`, and has strictly positive asymptotic variance `0 < diffusionAsympVarSq ... g`. -/
theorem exists_diffusionPoissonSol_ou_nontrivial :
    ∃ g : ℝ → ℝ, Continuous g ∧ HasCompactSupport g ∧
      (∫ x, g x ∂(diffusionInvariantMeasure (fun y ↦ -y) (fun _ ↦ Real.sqrt 2 ^ 2)) = 0) ∧
      IsContDiffTwoBounded
        (diffusionPoissonSol (fun y ↦ -y) (fun _ ↦ Real.sqrt 2 ^ 2) g) ∧
      (∀ x, diffusionGenerator (fun y ↦ -y) (fun _ ↦ Real.sqrt 2 ^ 2)
        (diffusionPoissonSol (fun y ↦ -y) (fun _ ↦ Real.sqrt 2 ^ 2) g) x = -g x) ∧
      0 < deriv (diffusionPoissonSol (fun y ↦ -y) (fun _ ↦ Real.sqrt 2 ^ 2) g) 0 ∧
      0 < diffusionAsympVarSq (fun y ↦ -y) (fun _ ↦ Real.sqrt 2 ^ 2) g := by
  let b_ou : ℝ → ℝ := fun y ↦ -y
  let σ_ou : ℝ → ℝ := fun _ ↦ Real.sqrt 2
  let a_ou : ℝ → ℝ := fun y ↦ σ_ou y ^ 2
  have h_ou : IsErgodicDiffusionCoeff b_ou σ_ou := isErgodicDiffusionCoeff_ou
  let π : Measure ℝ := diffusionInvariantMeasure b_ou a_ou
  let π_d : ℝ → ℝ := diffusionInvariantDensity b_ou a_ou
  have : IsProbabilityMeasure π := isProbabilityMeasure_diffusionInvariantMeasure h_ou
  let t_pos : ℝ → ℝ := fun x ↦ max 0 (1 - |x - 2|)
  let t_neg : ℝ → ℝ := fun x ↦ max 0 (1 - |x + 2|)
  have ht_pos_cont : Continuous t_pos := by fun_prop
  have ht_neg_cont : Continuous t_neg := by fun_prop
  have ht_pos_supp : HasCompactSupport t_pos :=
    HasCompactSupport.intro (isCompact_Icc (a := (-3 : ℝ)) (b := 3)) fun x hx ↦ by
      have hgt : 3 < |x| := lt_of_not_ge fun hle ↦ hx (abs_le.mp hle)
      have hsub : 1 < |x - 2| := by
        rcases le_or_gt 0 x with hx0 | hx0
        · rw [abs_of_nonneg hx0] at hgt; rw [abs_of_pos (by linarith)]; linarith
        · rw [abs_of_neg hx0] at hgt; rw [abs_of_neg (by linarith)]; linarith
      exact max_eq_left (by linarith)
  have ht_neg_supp : HasCompactSupport t_neg :=
    HasCompactSupport.intro (isCompact_Icc (a := (-3 : ℝ)) (b := 3)) fun x hx ↦ by
      have hgt : 3 < |x| := lt_of_not_ge fun hle ↦ hx (abs_le.mp hle)
      have hadd : 1 < |x + 2| := by
        rcases le_or_gt 0 x with hx0 | hx0
        · rw [abs_of_nonneg hx0] at hgt; rw [abs_of_pos (by linarith)]; linarith
        · rw [abs_of_neg hx0] at hgt; rw [abs_of_neg (by linarith)]; linarith
      exact max_eq_left (by linarith)
  have ht_pos_int : Integrable t_pos π :=
    IsBoundedMeasurable.integrable_finite
      ⟨ht_pos_cont.measurable, 1, fun x ↦ by
        rw [abs_of_nonneg (le_max_left 0 _)]
        exact max_le zero_le_one (by linarith [abs_nonneg (x - 2)])⟩
  have ht_neg_int : Integrable t_neg π :=
    IsBoundedMeasurable.integrable_finite
      ⟨ht_neg_cont.measurable, 1, fun x ↦ by
        rw [abs_of_nonneg (le_max_left 0 _)]
        exact max_le zero_le_one (by linarith [abs_nonneg (x + 2)])⟩
  let I_pos : ℝ := ∫ x, t_pos x ∂π
  let I_neg : ℝ := ∫ x, t_neg x ∂π
  have hint_tp : Integrable (fun x ↦ t_pos x * π_d x) volume :=
    (integrable_diffusionInvariantDensity h_ou).mono'
      (ht_pos_cont.mul (continuous_diffusionInvariantDensity h_ou)).aestronglyMeasurable
      (.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (le_max_left 0 _),
          abs_of_pos (diffusionInvariantDensity_pos h_ou x)]
        exact mul_le_of_le_one_left (diffusionInvariantDensity_pos h_ou x).le
          (max_le zero_le_one (by linarith [abs_nonneg (x - 2)])))
  have hint_tn : Integrable (fun x ↦ t_neg x * π_d x) volume :=
    (integrable_diffusionInvariantDensity h_ou).mono'
      (ht_neg_cont.mul (continuous_diffusionInvariantDensity h_ou)).aestronglyMeasurable
      (.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (le_max_left 0 _),
          abs_of_pos (diffusionInvariantDensity_pos h_ou x)]
        exact mul_le_of_le_one_left (diffusionInvariantDensity_pos h_ou x).le
          (max_le zero_le_one (by linarith [abs_nonneg (x + 2)])))
  have hI_pos : 0 < I_pos := by
    dsimp only [I_pos, π]; rw [integral_diffusionInvariantMeasure_eq h_ou]
    have hloc : 0 < ∫ x in (3 / 2 : ℝ)..(5 / 2), t_pos x * π_d x :=
      intervalIntegral.integral_pos (by norm_num)
        (ht_pos_cont.mul (continuous_diffusionInvariantDensity h_ou)).continuousOn
        (fun x _ ↦ mul_nonneg (le_max_left 0 _) (diffusionInvariantDensity_pos h_ou x).le)
        ⟨2, ⟨by norm_num, by norm_num⟩, by
          dsimp only [t_pos, π_d]; simpa using diffusionInvariantDensity_pos h_ou 2⟩
    rw [intervalIntegral.integral_of_le (by norm_num)] at hloc
    exact hloc.trans_le (setIntegral_le_integral hint_tp
      (.of_forall fun x ↦ mul_nonneg (le_max_left 0 _) (diffusionInvariantDensity_pos h_ou x).le))
  have hI_neg : 0 < I_neg := by
    dsimp only [I_neg, π]; rw [integral_diffusionInvariantMeasure_eq h_ou]
    have hloc : 0 < ∫ x in (-5 / 2 : ℝ)..(-3 / 2), t_neg x * π_d x :=
      intervalIntegral.integral_pos (by norm_num)
        (ht_neg_cont.mul (continuous_diffusionInvariantDensity h_ou)).continuousOn
        (fun x _ ↦ mul_nonneg (le_max_left 0 _) (diffusionInvariantDensity_pos h_ou x).le)
        ⟨-2, ⟨by norm_num, by norm_num⟩, by
          dsimp only [t_neg, π_d]; simpa using diffusionInvariantDensity_pos h_ou (-2)⟩
    rw [intervalIntegral.integral_of_le (by norm_num)] at hloc
    exact hloc.trans_le (setIntegral_le_integral hint_tn
      (.of_forall fun x ↦ mul_nonneg (le_max_left 0 _) (diffusionInvariantDensity_pos h_ou x).le))
  let g : ℝ → ℝ := fun x ↦ I_neg * t_pos x - I_pos * t_neg x
  have hg_cont : Continuous g :=
    (continuous_const.mul ht_pos_cont).sub (continuous_const.mul ht_neg_cont)
  have hg_supp : HasCompactSupport g := by
    change HasCompactSupport (I_neg • t_pos - I_pos • t_neg)
    exact ht_pos_supp.smul_left.sub ht_neg_supp.smul_left
  have hg_mean : ∫ x, g x ∂π = 0 := by
    dsimp only [g]
    rw [integral_sub (ht_pos_int.const_mul I_neg) (ht_neg_int.const_mul I_pos),
      integral_const_mul, integral_const_mul]
    dsimp only [I_pos, I_neg]; ring
  obtain ⟨_, hcent, hu_c2b, hdu_eq, ⟨C_φ, _, hφ_bdd⟩, hgen, hV_eq, _⟩ :=
    diffusionPoissonSol_properties h_ou hg_cont hg_supp hg_mean
  have hR0_pos : 0 < diffusionTailIntegral b_ou a_ou g 0 := by
    rw [diffusionTailIntegral_apply, hcent]
    have hcongr : EqOn (fun y ↦ g y * π_d y) (fun y ↦ I_neg * (t_pos y * π_d y)) (Ici 0) :=
      fun y hy ↦ by
        have hy0 : 0 ≤ y := hy
        have hneg0 : t_neg y = 0 := by
          dsimp only [t_neg]; rw [abs_of_pos (by linarith : 0 < y + 2)]
          exact max_eq_left (by linarith)
        dsimp only [g]; rw [hneg0]; ring
    rw [setIntegral_congr_fun measurableSet_Ici hcongr, integral_const_mul]
    have hI_eq : ∫ y in Ici 0, t_pos y * π_d y = I_pos := by
      dsimp only [I_pos, π]; rw [integral_diffusionInvariantMeasure_eq h_ou]
      have hzero_neg : ∀ y < (0 : ℝ), t_pos y * π_d y = 0 := fun y hy ↦ by
        have h1 : t_pos y = 0 := by
          dsimp only [t_pos]; rw [abs_of_neg (by linarith : y - 2 < 0)]
          exact max_eq_left (by linarith)
        rw [h1, zero_mul]
      have hsplit := intervalIntegral.integral_Iio_add_Ici hint_tp.integrableOn
        hint_tp.integrableOn (b := (0 : ℝ))
      have hneg_part : ∫ y in Iio (0 : ℝ), t_pos y * π_d y = 0 := by
        rw [setIntegral_congr_fun measurableSet_Iio fun y hy ↦ hzero_neg y hy]; simp
      linarith
    rw [hI_eq]; exact mul_pos hI_neg hI_pos
  have hdu0_pos : 0 < deriv (diffusionPoissonSol b_ou a_ou g) 0 := by
    rw [hdu_eq 0, diffusionPoissonDeriv_apply]
    exact div_pos (mul_pos zero_lt_two hR0_pos) (diffusionFlux_pos h_ou 0)
  have hV_pos : 0 < diffusionAsympVarSq b_ou a_ou g := by
    rw [← hV_eq, integral_diffusionInvariantMeasure_eq h_ou]
    let u := diffusionPoissonSol b_ou a_ou g
    have hcont_en : Continuous (fun x ↦ a_ou x * (deriv u x) ^ 2 * π_d x) :=
      (h_ou.continuous_a.mul (hu_c2b.continuous_deriv.pow 2)).mul
        (continuous_diffusionInvariantDensity h_ou)
    have hloc : 0 < ∫ x in (-1 : ℝ)..1, a_ou x * (deriv u x) ^ 2 * π_d x :=
      intervalIntegral.integral_pos (by norm_num) hcont_en.continuousOn
        (fun x _ ↦ mul_nonneg (mul_nonneg (h_ou.a_pos x).le (sq_nonneg _))
          (diffusionInvariantDensity_pos h_ou x).le)
        ⟨0, ⟨by norm_num, by norm_num⟩,
          mul_pos (mul_pos (h_ou.a_pos 0) (sq_pos_of_pos hdu0_pos))
            (diffusionInvariantDensity_pos h_ou 0)⟩
    rw [intervalIntegral.integral_of_le (by norm_num)] at hloc
    have hint_en : Integrable (fun x ↦ a_ou x * (deriv u x) ^ 2 * π_d x) volume :=
      ((integrable_diffusionInvariantDensity h_ou).const_mul C_φ).mono'
        hcont_en.aestronglyMeasurable (.of_forall fun x ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (mul_nonneg (h_ou.a_pos x).le
            (sq_nonneg _)) (diffusionInvariantDensity_pos h_ou x).le)]
          exact mul_le_mul_of_nonneg_right (hφ_bdd x) (diffusionInvariantDensity_pos h_ou x).le)
    exact hloc.trans_le (setIntegral_le_integral hint_en (.of_forall fun x ↦
      mul_nonneg (mul_nonneg (h_ou.a_pos x).le (sq_nonneg _))
        (diffusionInvariantDensity_pos h_ou x).le))
  exact ⟨g, hg_cont, hg_supp, hg_mean, hu_c2b, hgen, hdu0_pos, hV_pos⟩

end OrnsteinUhlenbeckWitness

end ProbabilityTheory
