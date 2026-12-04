module

public import PaperLib.Dynamics.HomogeneousTeichmullerRigidity.ProjLimit
import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-!
# Projective Martingale Convergence to Random Dirac Measures

This module proves the Guivarc'h–Raugi / Bougerol–Lacroix projective martingale convergence
theorem for countable-branch Markov cocycles on a finite-dimensional real inner product space `E`:
existence of a measurable limit direction `P_lim : Ω → Proj1 E` such that
`(M_n ω)_* (μ (X_n ω)) → δ_{P_lim ω}` and `‖M_n(ω)^* ∘ (id - P_lim ω)‖ / ‖M_n(ω)^*‖ → 0`
almost surely, together with almost-sure transversality `(P_lim ω).1 ∘L (P_ref ω).1 ≠ 0`
against any `ℱ 0`-measurable reference direction `P_ref`. -/

@[expose] public section

open scoped InnerProductSpace BigOperators ENNReal NNReal BoundedContinuousFunction
open MeasureTheory Filter Topology ContinuousLinearMap InnerProductSpace Set Function

namespace Dynamics

/-! ### 3. Random Dirac Convergence and Transversality -/

section ProjMartingaleConvergence

variable {Ω X I E : Type*}
  [Countable I] [MetricSpace X] [Nonempty X] [MeasurableSpace X] [BorelSpace X]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E]

omit [Nontrivial E] in
private lemma exists_countable_dense_bcf_proj1 :
    ∃ fseq : ℕ → Proj1 E →ᵇ ℝ, ∀ (f : Proj1 E →ᵇ ℝ) {ε : ℝ}, 0 < ε →
      ∃ m : ℕ, ‖fseq m - f‖ < ε := by
  obtain ⟨s, hs_cnt, hs_dense⟩ := TopologicalSpace.exists_countable_dense C(Proj1 E, ℝ)
  have hs_ne : s.Nonempty := hs_dense.nonempty
  obtain ⟨g, hg⟩ := hs_cnt.exists_eq_range hs_ne
  refine ⟨fun m ↦ BoundedContinuousFunction.mkOfCompact (g m), fun f ε hε ↦ ?_⟩
  have hmem : f.toContinuousMap ∈ closure (Set.range g) := by
    rw [← hg]; exact hs_dense _
  obtain ⟨_, ⟨m, rfl⟩, hm⟩ := Metric.mem_closure_iff.mp hmem ε hε
  refine ⟨m, ?_⟩
  have hnorm_eq : ‖BoundedContinuousFunction.mkOfCompact (g m) - f‖ =
      dist (g m) f.toContinuousMap := by
    have heq : BoundedContinuousFunction.mkOfCompact (g m) - f =
        BoundedContinuousFunction.mkOfCompact (g m - f.toContinuousMap) := by ext P; rfl
    rw [heq, BoundedContinuousFunction.norm_mkOfCompact, dist_eq_norm]
  rw [hnorm_eq, dist_comm]
  exact hm

omit [MetricSpace X] [MeasurableSpace X] [BorelSpace X] in
private lemma weak_pushforward_limit_of_bounded_distortion
    {μ : X → ProbabilityMeasure (Proj1 E)} {D : ℝ} (hD : 0 < D)
    (hμ_dist : ∀ x₁ x₂ : X, ∀ A : Set (Proj1 E), MeasurableSet A →
      (μ x₁ : Measure (Proj1 E)).real A ≤ D * (μ x₂ : Measure (Proj1 E)).real A)
    (hμ_null : ∀ V : Submodule ℝ E, V ≠ ⊤ → ∀ x : X,
      (μ x : Measure (Proj1 E)) (fvProjSub V) = 0)
    {M : ℕ → E →L[ℝ] E} (hM_inj : ∀ n, Function.Injective (M n))
    {xseq : ℕ → X} {L' : E →L[ℝ] E} (hL' : L' ≠ 0)
    (hL'_lim : Tendsto (fun k ↦ ‖M k‖⁻¹ • M k) atTop (𝓝 L'))
    {μ_lim : ProbabilityMeasure (Proj1 E)}
    (hμ_lim : Tendsto (fun k ↦ μ (xseq k)) atTop (𝓝 μ_lim))
    {ν_lim : ProbabilityMeasure (Proj1 E)}
    (hν_lim : ∀ f : Proj1 E →ᵇ ℝ,
      Tendsto (fun k ↦ ∫ P, f (projAct (M k) (hM_inj k) P) ∂(μ (xseq k) : Measure (Proj1 E)))
        atTop (𝓝 (∫ P, f P ∂(ν_lim : Measure (Proj1 E))))) :
    (μ_lim : Measure (Proj1 E)).map (projActOpt L') = (ν_lim : Measure (Proj1 E)) ∧
    (∀ V : Submodule ℝ E, V ≠ ⊤ → (μ_lim : Measure (Proj1 E)) (fvProjSub V) = 0) := by
  have hnull_lim : ∀ V : Submodule ℝ E, V ≠ ⊤ →
      (μ_lim : Measure (Proj1 E)) (fvProjSub V) = 0 := by
    intro V hV
    have hclosed : IsClosed (fvProjSub V) := isClosed_fvProjSub V
    let δ : ℕ → ℝ := fun n ↦ ((n : ℝ) + 1)⁻¹
    have hδ_pos : ∀ n, 0 < δ n := fun n ↦ inv_pos.mpr (by positivity)
    have hδ_lim : Tendsto δ atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hreal0 : (μ_lim : Measure (Proj1 E)).real (fvProjSub V) = 0 := by
      have hlim_th := tendsto_integral_thickenedIndicator_of_isClosed
        (μ_lim : Measure (Proj1 E)) hclosed hδ_pos hδ_lim
      let x₀ : X := Classical.arbitrary X
      have hlim_x₀ := (tendsto_integral_thickenedIndicator_of_isClosed
        (μ x₀ : Measure (Proj1 E)) hclosed hδ_pos hδ_lim).const_mul D
      have hle_n : ∀ n, ∫ P, (thickenedIndicator (hδ_pos n) (fvProjSub V) P : ℝ)
            ∂(μ_lim : Measure (Proj1 E)) ≤
          D * ∫ P, (thickenedIndicator (hδ_pos n) (fvProjSub V) P : ℝ)
            ∂(μ x₀ : Measure (Proj1 E)) := by
        intro n
        let fn : Proj1 E →ᵇ ℝ :=
          BoundedContinuousFunction.mkOfCompact
            ⟨fun P ↦ (thickenedIndicator (hδ_pos n) (fvProjSub V) P : ℝ),
             NNReal.continuous_coe.comp (thickenedIndicator (hδ_pos n) (fvProjSub V)).continuous⟩
        have hfk := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hμ_lim) fn
        refine le_of_tendsto hfk (Eventually.of_forall fun k ↦ ?_)
        have h1 : ∀ P, 0 ≤ fn P := fun _ ↦ NNReal.coe_nonneg _
        have hdom : ∫ P, fn P ∂(μ (xseq k) : Measure (Proj1 E)) ≤
            D * ∫ P, fn P ∂(μ x₀ : Measure (Proj1 E)) := by
          have hmeas_fn : Measurable (fun P ↦ ENNReal.ofReal (fn P)) :=
            (ENNReal.continuous_ofReal.comp fn.continuous).measurable
          have hμ_le : (μ (xseq k) : Measure (Proj1 E)) ≤
              ENNReal.ofReal D • (μ x₀ : Measure (Proj1 E)) := by
            refine Measure.le_iff.mpr fun A hA ↦ ?_
            rw [smul_apply, smul_eq_mul, ← ENNReal.ofReal_toReal (measure_ne_top _ A),
              ← ENNReal.ofReal_toReal (measure_ne_top (μ x₀ : Measure (Proj1 E)) A),
              ← ENNReal.ofReal_mul hD.le]
            exact ENNReal.ofReal_le_ofReal (hμ_dist (xseq k) x₀ A hA)
          have hl := lintegral_mono' hμ_le le_rfl (f := fun P ↦ ENNReal.ofReal (fn P))
          rw [lintegral_smul_measure, smul_eq_mul,
            ← ofReal_integral_eq_lintegral_ofReal (fn.integrable _) (Eventually.of_forall h1),
            ← ofReal_integral_eq_lintegral_ofReal (fn.integrable _) (Eventually.of_forall h1),
            ← ENNReal.ofReal_mul hD.le] at hl
          exact (ENNReal.ofReal_le_ofReal_iff
            (mul_nonneg hD.le (integral_nonneg h1))).mp hl
        exact hdom
      have hle0 := le_of_tendsto_of_tendsto hlim_th hlim_x₀ (Eventually.of_forall hle_n)
      have hx₀0 : (μ x₀ : Measure (Proj1 E)).real (fvProjSub V) = 0 := by
        simp [Measure.real_def, hμ_null V hV x₀]
      rw [hx₀0, mul_zero] at hle0
      exact le_antisymm hle0 measureReal_nonneg
    exact (measureReal_eq_zero_iff (measure_ne_top _ _)).mp hreal0
  refine ⟨ext_of_forall_integral_eq_of_IsFiniteMeasure fun f ↦ ?_, hnull_lim⟩
  have hker_ne : LinearMap.ker L'.toLinearMap ≠ ⊤ := fun htop ↦
    hL' (ContinuousLinearMap.ext fun x ↦ by
      have : x ∈ LinearMap.ker L'.toLinearMap := by rw [htop]; trivial
      exact this)
  let Kset : Set (Proj1 E) := fvProjSub (LinearMap.ker L'.toLinearMap)
  have hK_closed : IsClosed Kset := isClosed_fvProjSub _
  have hK_null : ∀ x : X, (μ x : Measure (Proj1 E)) Kset = 0 := fun x ↦ hμ_null _ hker_ne x
  have hK_null_lim : (μ_lim : Measure (Proj1 E)) Kset = 0 := hnull_lim _ hker_ne
  rw [integral_map (measurable_projActOpt L').aemeasurable f.continuous.aestronglyMeasurable]
  refine eq_of_forall_dist_le fun ε hε ↦ ?_
  rw [Real.dist_eq]
  let x₀ : X := Classical.arbitrary X
  set Mf : ℝ := 2 * ‖f‖ + 1
  have hMf_pos : 0 < Mf := by positivity
  have hδ_exists : ∃ δ : ℝ, 0 < δ ∧
      D * (μ x₀ : Measure (Proj1 E)).real (Metric.cthickening δ Kset) < ε / (5 * Mf) ∧
      (μ_lim : Measure (Proj1 E)).real (Metric.cthickening δ Kset) < ε / (5 * Mf) := by
    let r : ℕ → ℝ := fun n ↦ ((n : ℝ) + 1)⁻¹
    have hr_anti : Antitone r := fun a b hab ↦
      inv_anti₀ (by positivity) (by exact_mod_cast Nat.add_le_add_right hab 1)
    have hct_anti : Antitone (fun n : ℕ ↦ Metric.cthickening (r n) Kset) := fun a b hab ↦
      Metric.cthickening_mono (hr_anti hab) Kset
    have hct_inter : (⋂ n : ℕ, Metric.cthickening (r n) Kset) = Kset := by
      apply Set.Subset.antisymm
      · intro P hP
        rw [← hK_closed.closure_eq, Metric.closure_eq_iInter_cthickening Kset]
        refine Set.mem_iInter₂.mpr fun δ hδ ↦ ?_
        obtain ⟨n, hn⟩ := exists_nat_gt δ⁻¹
        have hr_lt : r n < δ := by
          simp only [r]
          rw [inv_lt_comm₀ (by positivity) hδ]
          linarith
        exact Metric.cthickening_mono hr_lt.le Kset (Set.mem_iInter.mp hP n)
      · exact Set.subset_iInter fun n ↦ Metric.self_subset_cthickening Kset
    have htend : ∀ (ν : ProbabilityMeasure (Proj1 E)), (ν : Measure (Proj1 E)) Kset = 0 →
        Tendsto (fun n ↦ (ν : Measure (Proj1 E)).real (Metric.cthickening (r n) Kset))
          atTop (𝓝 0) := fun ν hν0 ↦ by
      have h1 := tendsto_measure_iInter_atTop (μ := (ν : Measure (Proj1 E)))
        (fun n ↦ Metric.isClosed_cthickening.measurableSet.nullMeasurableSet)
        hct_anti ⟨0, measure_ne_top _ _⟩
      rw [hct_inter, hν0] at h1
      have h2 : Tendsto (fun n ↦ ((ν : Measure (Proj1 E)) (Metric.cthickening (r n) Kset)).toReal)
          atTop (𝓝 (0 : ℝ≥0∞).toReal) :=
        (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp h1
      simpa only [Measure.real_def, ENNReal.toReal_zero] using h2
    have hlim1 : Tendsto (fun n ↦
        D * (μ x₀ : Measure (Proj1 E)).real (Metric.cthickening (r n) Kset))
        atTop (𝓝 0) := by
      simpa using (htend (μ x₀) (hK_null x₀)).const_mul D
    have hlim2 := htend μ_lim hK_null_lim
    have hev1 : ∀ᶠ n in atTop,
        D * (μ x₀ : Measure (Proj1 E)).real (Metric.cthickening (r n) Kset) < ε / (5 * Mf) := by
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hlim1 (ε / (5 * Mf)) (by positivity)
      refine Filter.eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩
      have h := hN n hn
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg hD.le measureReal_nonneg)] at h
    have hev2 : ∀ᶠ n in atTop,
        (μ_lim : Measure (Proj1 E)).real (Metric.cthickening (r n) Kset) < ε / (5 * Mf) := by
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hlim2 (ε / (5 * Mf)) (by positivity)
      refine Filter.eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩
      have h := hN n hn
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg] at h
    obtain ⟨n, hn1, hn2⟩ := (hev1.and hev2).exists
    exact ⟨r n, inv_pos.mpr (by positivity), hn1, hn2⟩
  obtain ⟨δ, hδ_pos, hδ_x₀, hδ_lim⟩ := hδ_exists
  let K_half : Set (Proj1 E) := Metric.cthickening (δ / 2) Kset
  let th := thickenedIndicator (half_pos hδ_pos) K_half
  let χ : Proj1 E →ᵇ ℝ :=
    BoundedContinuousFunction.mkOfCompact
      ⟨fun P ↦ 1 - (th P : ℝ), continuous_const.sub (NNReal.continuous_coe.comp th.continuous)⟩
  have hχ_bounds : ∀ P : Proj1 E, 0 ≤ χ P ∧ χ P ≤ 1 := fun P ↦ by
    have h0 : (0 : ℝ) ≤ (th P : ℝ) := NNReal.coe_nonneg _
    have h1 : (th P : ℝ) ≤ 1 := by exact_mod_cast thickenedIndicator_le_one _ _ P
    exact ⟨by change 0 ≤ 1 - (th P : ℝ); linarith, by change 1 - (th P : ℝ) ≤ 1; linarith⟩
  have hχ_zero_on : ∀ P ∈ K_half, χ P = 0 := fun P hP ↦ by
    change 1 - (th P : ℝ) = 0
    have h1 : th P = 1 :=
      thickenedIndicator_one_of_mem_closure (half_pos hδ_pos) K_half (subset_closure hP)
    simp [h1]
  have hχ_one_off : ∀ P ∉ Metric.cthickening δ Kset, χ P = 1 := fun P hP ↦ by
    change 1 - (th P : ℝ) = 1
    have hnot : P ∉ Metric.thickening (δ / 2) K_half := by
      intro hmem
      apply hP
      have hsub : Metric.thickening (δ / 2) K_half ⊆ Metric.cthickening (δ / 2 + δ / 2) Kset :=
        (Metric.thickening_subset_cthickening _ _).trans
          (Metric.cthickening_cthickening_subset (half_pos hδ_pos).le (half_pos hδ_pos).le Kset)
      simpa [add_halves] using hsub hmem
    have h0 : th P = 0 := thickenedIndicator_zero (half_pos hδ_pos) K_half hnot
    simp [h0]
  let S_comp : Set (Proj1 E) := (Metric.thickening (δ / 2) Kset)ᶜ
  have hS_comp : IsCompact S_comp := Metric.isOpen_thickening.isClosed_compl.isCompact
  have hS_ne_zero : ∀ P ∈ S_comp, L' ∘L P.1 ≠ 0 := by
    intro P hP
    rw [← not_mem_projSubspace_ker_iff]
    intro hmem
    exact hP (Metric.self_subset_thickening (half_pos hδ_pos) Kset hmem)
  have hχ_off_S : ∀ P ∉ S_comp, χ P = 0 := fun P hP ↦
    hχ_zero_on P (Metric.thickening_subset_cthickening _ _ (by simpa [S_comp] using hP))
  have hg_cont : Continuous (fun P : Proj1 E ↦ χ P * f (projActOpt L' P)) := by
    rw [continuous_iff_continuousAt]
    intro P
    by_cases hP : P ∈ K_half
    · by_cases hP2 : P ∈ Metric.thickening (δ / 2) Kset
      · have hev : ∀ᶠ Q in 𝓝 P, χ Q * f (projActOpt L' Q) = 0 := by
          filter_upwards [Metric.isOpen_thickening.mem_nhds hP2] with Q hQ
          rw [hχ_zero_on Q (Metric.thickening_subset_cthickening _ _ hQ), zero_mul]
        rw [ContinuousAt, hχ_zero_on P hP, zero_mul]
        exact tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)
      · have hne : L' ∘L P.1 ≠ 0 := hS_ne_zero P hP2
        have hact := (continuousAt_projActOpt_pair hne).comp
          (continuous_const.prodMk continuous_id).continuousAt
        exact χ.continuous.continuousAt.mul (f.continuous.continuousAt.comp hact)
    · have hne : L' ∘L P.1 ≠ 0 :=
        hS_ne_zero P fun hmem ↦ hP (Metric.thickening_subset_cthickening _ _ hmem)
      have hact := (continuousAt_projActOpt_pair hne).comp
        (continuous_const.prodMk continuous_id).continuousAt
      exact χ.continuous.continuousAt.mul (f.continuous.continuousAt.comp hact)
  let g : Proj1 E →ᵇ ℝ := BoundedContinuousFunction.mkOfCompact ⟨_, hg_cont⟩
  have hunif : ∀ᶠ k in atTop, ∀ P : Proj1 E,
      |χ P * f (projAct (M k) (hM_inj k) P) - g P| ≤ ε / 5 := by
    have hopen_cover : ∀ P ∈ S_comp, ∃ rP > 0, ∃ ηP > 0, ∀ (L : E →L[ℝ] E) (Q : Proj1 E),
        dist L L' < ηP → dist Q P < rP → |f (projActOpt L Q) - f (projActOpt L' Q)| < ε / 5 := by
      intro P hP
      have hca := f.continuous.continuousAt.comp (continuousAt_projActOpt_pair (hS_ne_zero P hP))
      obtain ⟨r, hr_pos, hr⟩ := Metric.continuousAt_iff.mp hca (ε / 10) (by positivity)
      refine ⟨r, hr_pos, r, hr_pos, fun L Q hL hQ ↦ ?_⟩
      have h1 : dist (f (projActOpt L Q)) (f (projActOpt L' P)) < ε / 10 :=
        hr (show dist (L, Q) (L', P) < r by simpa [Prod.dist_eq] using max_lt hL hQ)
      have h2 : dist (f (projActOpt L' Q)) (f (projActOpt L' P)) < ε / 10 :=
        hr (show dist (L', Q) (L', P) < r by simpa [Prod.dist_eq, dist_self] using max_lt hr_pos hQ)
      rw [Real.dist_eq] at h1 h2
      have htri := abs_sub_le (f (projActOpt L Q)) (f (projActOpt L' P)) (f (projActOpt L' Q))
      rw [abs_sub_comm (f (projActOpt L' P))] at htri
      linarith
    choose rP hrP_pos ηP hηP_pos hball using fun P : S_comp ↦ hopen_cover P.1 P.2
    obtain ⟨t, ht⟩ := hS_comp.elim_finite_subcover
      (fun P : S_comp ↦ Metric.ball P.1 (rP P))
      (fun _ ↦ Metric.isOpen_ball)
      (fun P hP ↦ Set.mem_iUnion.mpr ⟨⟨P, hP⟩, Metric.mem_ball_self (hrP_pos ⟨P, hP⟩)⟩)
    by_cases ht_ne : t.Nonempty
    · let η₀ : ℝ := t.inf' ht_ne ηP
      have hη₀_pos : 0 < η₀ := (Finset.lt_inf'_iff ht_ne).mpr fun P _ ↦ hηP_pos P
      have hevL : ∀ᶠ k in atTop, dist (‖M k‖⁻¹ • M k) L' < η₀ :=
        Filter.eventually_atTop.mpr (Metric.tendsto_atTop.mp hL'_lim η₀ hη₀_pos)
      refine hevL.mono fun k hk P ↦ ?_
      by_cases hP : P ∈ S_comp
      · obtain ⟨P₀, hP₀t, hballP⟩ := Set.mem_iUnion₂.mp (ht hP)
        have hLk : dist (‖M k‖⁻¹ • M k) L' < ηP P₀ := lt_of_lt_of_le hk (Finset.inf'_le _ hP₀t)
        have hdiff := hball P₀ (‖M k‖⁻¹ • M k) P hLk (Metric.mem_ball.mp hballP)
        rw [← projAct_eq_projActOpt_norm_inv_smul (hM_inj k) P] at hdiff
        change |χ P * f (projAct (M k) (hM_inj k) P) - χ P * f (projActOpt L' P)| ≤ ε / 5
        rw [← mul_sub, abs_mul, abs_of_nonneg (hχ_bounds P).1]
        calc χ P * |f (projAct (M k) (hM_inj k) P) - f (projActOpt L' P)|
            ≤ 1 * (ε / 5) := mul_le_mul (hχ_bounds P).2 hdiff.le (abs_nonneg _) zero_le_one
          _ = ε / 5 := one_mul _
      · change |χ P * f (projAct (M k) (hM_inj k) P) - χ P * f (projActOpt L' P)| ≤ ε / 5
        rw [hχ_off_S P hP]; simp; linarith
    · refine Eventually.of_forall fun k P ↦ ?_
      have hnot : P ∉ S_comp := fun hP ↦ by
        obtain ⟨P₀, hP₀t, _⟩ := Set.mem_iUnion₂.mp (ht hP)
        exact ht_ne ⟨P₀, hP₀t⟩
      change |χ P * f (projAct (M k) (hM_inj k) P) - χ P * f (projActOpt L' P)| ≤ ε / 5
      rw [hχ_off_S P hnot]; simp; linarith
  have herr_cutoff : ∀ (ν : ProbabilityMeasure (Proj1 E)) (act : Proj1 E → Proj1 E),
      Measurable act →
      |∫ P, f (act P) ∂(ν : Measure (Proj1 E)) -
        ∫ P, χ P * f (act P) ∂(ν : Measure (Proj1 E))| ≤
        Mf * (ν : Measure (Proj1 E)).real (Metric.cthickening δ Kset) := by
    intro ν act hact
    have hf1 : Integrable (fun P ↦ f (act P)) (ν : Measure (Proj1 E)) :=
      Integrable.of_bound (f.continuous.measurable.comp hact).aestronglyMeasurable ‖f‖
        (Eventually.of_forall fun P ↦ f.norm_coe_le_norm (act P))
    have hf2 : Integrable (fun P ↦ χ P * f (act P)) (ν : Measure (Proj1 E)) :=
      Integrable.of_bound
        (χ.continuous.measurable.mul (f.continuous.measurable.comp hact)).aestronglyMeasurable ‖f‖
        (Eventually.of_forall fun P ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hχ_bounds P).1]
          calc χ P * |f (act P)| ≤ 1 * ‖f‖ :=
                mul_le_mul (hχ_bounds P).2 (f.norm_coe_le_norm _) (abs_nonneg _) zero_le_one
            _ = ‖f‖ := one_mul _)
    rw [← integral_sub hf1 hf2]
    calc |∫ P, (f (act P) - χ P * f (act P)) ∂(ν : Measure (Proj1 E))|
        ≤ ∫ P, |f (act P) - χ P * f (act P)| ∂(ν : Measure (Proj1 E)) :=
          abs_integral_le_integral_abs
      _ ≤ ∫ P, (Metric.cthickening δ Kset).indicator (fun _ ↦ Mf) P ∂(ν : Measure (Proj1 E)) := by
          refine integral_mono (hf1.sub hf2).abs
            ((integrable_const Mf).indicator Metric.isClosed_cthickening.measurableSet) fun P ↦ ?_
          by_cases hP : P ∈ Metric.cthickening δ Kset
          · rw [Set.indicator_of_mem hP]
            have h1 : |f (act P) - χ P * f (act P)| = (1 - χ P) * |f (act P)| := by
              rw [show f (act P) - χ P * f (act P) = (1 - χ P) * f (act P) by ring,
                abs_mul, abs_of_nonneg (by linarith [(hχ_bounds P).2])]
            rw [h1]
            calc (1 - χ P) * |f (act P)| ≤ 1 * ‖f‖ :=
                  mul_le_mul (by linarith [(hχ_bounds P).1]) (f.norm_coe_le_norm _)
                    (abs_nonneg _) zero_le_one
              _ = ‖f‖ := one_mul _
              _ ≤ Mf := by simp only [Mf]; linarith [norm_nonneg f]
          · rw [Set.indicator_of_notMem hP, hχ_one_off P hP]; simp
      _ = Mf * (ν : Measure (Proj1 E)).real (Metric.cthickening δ Kset) := by
          rw [integral_indicator Metric.isClosed_cthickening.measurableSet,
            setIntegral_const, smul_eq_mul, mul_comm]
  have hg_lim := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hμ_lim) g
  have hν_f := hν_lim f
  have hev_g : ∀ᶠ k in atTop,
      |∫ P, g P ∂(μ (xseq k) : Measure (Proj1 E)) -
        ∫ P, g P ∂(μ_lim : Measure (Proj1 E))| < ε / 5 := by
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hg_lim (ε / 5) (by positivity)
    exact Filter.eventually_atTop.mpr ⟨N, fun k hk ↦ by simpa [Real.dist_eq] using hN k hk⟩
  have hev_ν : ∀ᶠ k in atTop,
      |∫ P, f (projAct (M k) (hM_inj k) P) ∂(μ (xseq k) : Measure (Proj1 E)) -
        ∫ P, f P ∂(ν_lim : Measure (Proj1 E))| < ε / 5 := by
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hν_f (ε / 5) (by positivity)
    exact Filter.eventually_atTop.mpr ⟨N, fun k hk ↦ by simpa [Real.dist_eq] using hN k hk⟩
  obtain ⟨k, hku, hkg, hkν⟩ := (hunif.and (hev_g.and hev_ν)).exists
  have h1 := herr_cutoff μ_lim (projActOpt L') (measurable_projActOpt L')
  have h1' : Mf * (μ_lim : Measure (Proj1 E)).real (Metric.cthickening δ Kset) < ε / 5 := by
    calc Mf * (μ_lim : Measure (Proj1 E)).real (Metric.cthickening δ Kset)
        < Mf * (ε / (5 * Mf)) := mul_lt_mul_of_pos_left hδ_lim hMf_pos
      _ = ε / 5 := by field_simp [hMf_pos.ne']
  have h2 := herr_cutoff (μ (xseq k)) (projAct (M k) (hM_inj k)) (continuous_projAct _ _).measurable
  have h2' : Mf * (μ (xseq k) : Measure (Proj1 E)).real (Metric.cthickening δ Kset) < ε / 5 := by
    have hdist_k := hμ_dist (xseq k) x₀ (Metric.cthickening δ Kset)
      Metric.isClosed_cthickening.measurableSet
    calc Mf * (μ (xseq k) : Measure (Proj1 E)).real (Metric.cthickening δ Kset)
        ≤ Mf * (D * (μ x₀ : Measure (Proj1 E)).real (Metric.cthickening δ Kset)) :=
          mul_le_mul_of_nonneg_left hdist_k hMf_pos.le
      _ < Mf * (ε / (5 * Mf)) := mul_lt_mul_of_pos_left hδ_x₀ hMf_pos
      _ = ε / 5 := by field_simp [hMf_pos.ne']
  have h3 : |∫ P, χ P * f (projAct (M k) (hM_inj k) P) ∂(μ (xseq k) : Measure (Proj1 E)) -
      ∫ P, g P ∂(μ (xseq k) : Measure (Proj1 E))| ≤ ε / 5 := by
    let fk : Proj1 E →ᵇ ℝ := χ * f.compContinuous ⟨projAct (M k) (hM_inj k), continuous_projAct _ _⟩
    change |∫ P, fk P ∂(μ (xseq k) : Measure (Proj1 E)) -
      ∫ P, g P ∂(μ (xseq k) : Measure (Proj1 E))| ≤ ε / 5
    rw [← integral_sub (fk.integrable _) (g.integrable _)]
    calc |∫ P, (fk P - g P) ∂(μ (xseq k) : Measure (Proj1 E))|
        ≤ ∫ P, |fk P - g P| ∂(μ (xseq k) : Measure (Proj1 E)) := abs_integral_le_integral_abs
      _ ≤ ∫ _P, (ε / 5) ∂(μ (xseq k) : Measure (Proj1 E)) :=
          integral_mono ((fk.integrable _).sub (g.integrable _)).abs (integrable_const _) hku
      _ = ε / 5 := by simp
  set I_L' := ∫ P, f (projActOpt L' P) ∂(μ_lim : Measure (Proj1 E))
  set I_g := ∫ P, g P ∂(μ_lim : Measure (Proj1 E))
  set I_gk := ∫ P, g P ∂(μ (xseq k) : Measure (Proj1 E))
  set I_χk := ∫ P, χ P * f (projAct (M k) (hM_inj k) P) ∂(μ (xseq k) : Measure (Proj1 E))
  set I_fk := ∫ P, f (projAct (M k) (hM_inj k) P) ∂(μ (xseq k) : Measure (Proj1 E))
  set I_ν := ∫ P, f P ∂(ν_lim : Measure (Proj1 E))
  have h1a : |I_L' - I_g| < ε / 5 := lt_of_le_of_lt h1 h1'
  have h2a : |I_fk - I_χk| < ε / 5 := lt_of_le_of_lt h2 h2'
  have t1 := abs_sub_le I_L' I_g I_ν
  have t2 := abs_sub_le I_g I_gk I_ν
  have t3 := abs_sub_le I_gk I_χk I_ν
  have t4 := abs_sub_le I_χk I_fk I_ν
  rw [abs_sub_comm I_g I_gk] at t2
  rw [abs_sub_comm I_gk I_χk] at t3
  rw [abs_sub_comm I_χk I_fk] at t4
  linarith

/-- **Projective Martingale Convergence to Random Dirac Measures** (Guivarc'h–Raugi /
Bougerol–Lacroix): under strong irreducibility, strict proximality, bounded distortion, and
the Markov transition identity, the projective martingale `(M_n ω)_* (μ (X_n ω))` converges
almost surely to a random Dirac mass `δ_{P_lim ω}`, every normalized cluster point of `M_n ω`
has range `range (P_lim ω)`, and `‖(M_n ω)^* ∘ (id - P_lim ω)‖ / ‖(M_n ω)^*‖ → 0` almost
surely. -/
theorem exists_ae_projMartingale_dirac_limit
    {m₀ : MeasurableSpace Ω} {ℙ : Measure Ω} [IsProbabilityMeasure ℙ] {ℱ : Filtration ℕ m₀}
    {T : I → X → X} (hT : ∀ i, Continuous (T i))
    {w : I → X → ℝ} (hw_cont : ∀ i, Continuous (w i))
    (hw_pos : ∀ i x, 0 < w i x) (hw_sum : ∀ x, HasSum (fun i ↦ w i x) 1)
    {D_w : ℝ} (hDw : 0 < D_w)
    (hw_dist : ∀ (l : List I) (x₁ x₂ : X), wordWeight T w l x₁ ≤ D_w * wordWeight T w l x₂)
    {G : I → E →L[ℝ] E} (hG : ∀ i, Function.Injective (G i))
    (hIrred : ∀ s : Finset (Submodule ℝ E), (∀ U ∈ s, U ≠ ⊤) →
      (∀ i, ∀ U ∈ s, Submodule.map (G i).toLinearMap U ∈ s) → ∀ U ∈ s, U = ⊥)
    {l₀ : List I} {μ₀ : ℝ} {u w_vec : E}
    (hμ₀ : 0 < μ₀) (hu : ‖u‖ = 1) (hwu : ⟪w_vec, u⟫_ℝ = 1)
    (hBu : wordOp G l₀ u = μ₀ • u) (hBw : (wordOp G l₀).adjoint w_vec = μ₀ • w_vec)
    (hBc : ∀ x : E, ⟪w_vec, x⟫_ℝ = 0 → ‖wordOp G l₀ x‖ ≤ (1 / 2) * μ₀ * ‖x‖)
    {μ : X → ProbabilityMeasure (Proj1 E)} {D L : ℝ} (hD : 0 < D)
    (hstat : ∀ x, (μ x : Measure (Proj1 E)) = projStepMeasure T w G hG μ x)
    (hμ_dist : ∀ x₁ x₂ : X, ∀ A : Set (Proj1 E), MeasurableSet A →
      (μ x₁ : Measure (Proj1 E)).real A ≤ D * (μ x₂ : Measure (Proj1 E)).real A)
    (hμ_lip : ∀ x₁ x₂ : X, ∀ A : Set (Proj1 E), MeasurableSet A →
      |(μ x₁ : Measure (Proj1 E)).real A - (μ x₂ : Measure (Proj1 E)).real A| ≤ L * dist x₁ x₂)
    (hμ_null : ∀ V : Submodule ℝ E, V ≠ ⊤ → ∀ x : X,
      (μ x : Measure (Proj1 E)) (fvProjSub V) = 0)
    {X₀ : Ω → X} (hX₀ : Measurable[ℱ 0] X₀)
    {η : ℕ → Ω → I} (hη : ∀ k i, MeasurableSet[ℱ (k + 1)] { ω | η k ω = i })
    (hmarkov : ∀ (n : ℕ) (S : Set Ω), MeasurableSet[ℱ n] S →
      ∀ (φ : Ω → I → ℝ≥0∞), (∀ i, Measurable[ℱ n] fun ω ↦ φ ω i) →
        ∑' i : I, ∫⁻ ω in S ∩ { ω | η n ω = i }, φ ω i ∂ℙ =
          ∫⁻ ω in S, (∑' i : I, ENNReal.ofReal (w i (stateSeq T X₀ η n ω)) * φ ω i) ∂ℙ) :
    ∃ P_lim : Ω → Proj1 E, Measurable P_lim ∧
      ∀ᵐ ω ∂ℙ,
        (∀ f : Proj1 E →ᵇ ℝ,
          Tendsto (fun n ↦ projMartEval T G hG μ X₀ η f n ω) atTop (𝓝 (f (P_lim ω)))) ∧
        (∀ (φ : ℕ → ℕ) (L' : E →L[ℝ] E), StrictMono φ →
          Tendsto (fun k ↦ ‖cocycleOp G η (φ k) ω‖⁻¹ • cocycleOp G η (φ k) ω) atTop (𝓝 L') →
          LinearMap.range L'.toLinearMap = LinearMap.range (P_lim ω).1.toLinearMap) ∧
        Tendsto (fun n ↦ ‖(ContinuousLinearMap.id ℝ E - (P_lim ω).1) ∘L
          (‖cocycleOp G η n ω‖⁻¹ • cocycleOp G η n ω)‖) atTop (𝓝 0) ∧
        Tendsto (fun n ↦ ‖(cocycleOp G η n ω).adjoint ∘L
          (ContinuousLinearMap.id ℝ E - (P_lim ω).1)‖ /
          ‖(cocycleOp G η n ω).adjoint‖) atTop (𝓝 0) ∧
        (∀ v : E, Tendsto (fun n ↦ ‖(cocycleOp G η n ω).adjoint v‖ /
          ‖(cocycleOp G η n ω).adjoint‖) atTop (𝓝 ‖(P_lim ω).1 v‖)) := by
  classical
  have hw_nn : ∀ i x, 0 ≤ w i x := fun i x ↦ (hw_pos i x).le
  have hu0 : u ≠ 0 := fun h ↦ by simp [h] at hu
  obtain ⟨fseq, hfseq⟩ := exists_countable_dense_bcf_proj1 (E := E)
  obtain ⟨Fwords, hFwords⟩ := exists_finset_words_span_top hG hIrred hu0
  let P₀ : Proj1 E := fvProjVec u hu0
  have hmart_f : ∀ f : Proj1 E →ᵇ ℝ, Martingale (projMartEval T G hG μ X₀ η f) ℱ ℙ := fun f ↦ by
    let Fpair : Proj1 E × Proj1 E →ᵇ ℝ := f.compContinuous ⟨Prod.snd, continuous_snd⟩
    have hm := martingale_projMartEvalPair hT hw_nn hw_sum hG hstat hμ_lip hX₀ hη hmarkov
      (P_ref := fun _ ↦ P₀) measurable_const Fpair
    exact hm
  have hbound_eval : ∀ (M : E →L[ℝ] E) (hM : Function.Injective M) (x : X) (f : Proj1 E →ᵇ ℝ),
      |∫ P, f (projAct M hM P) ∂(μ x : Measure (Proj1 E))| ≤ ‖f‖ := fun M hM x f ↦ by
    let gω : Proj1 E →ᵇ ℝ := f.compContinuous ⟨projAct M hM, continuous_projAct M hM⟩
    calc |∫ P, f (projAct M hM P) ∂(μ x : Measure (Proj1 E))|
        ≤ ∫ P, |f (projAct M hM P)| ∂(μ x : Measure (Proj1 E)) := abs_integral_le_integral_abs
      _ ≤ ∫ _P, ‖f‖ ∂(μ x : Measure (Proj1 E)) :=
          integral_mono (gω.integrable _).abs (integrable_const _) fun P ↦ f.norm_coe_le_norm _
      _ = ‖f‖ := by simp
  -- Step 1: a.e. convergence of scalar martingales on the countable dense sequence `fseq`
  have hae_conv_m : ∀ m : ℕ, ∀ᵐ ω ∂ℙ,
      ∃ c : ℝ, Tendsto (fun n ↦ projMartEval T G hG μ X₀ η (fseq m) n ω) atTop (𝓝 c) := by
    intro m
    refine (hmart_f (fseq m)).submartingale.exists_ae_tendsto_of_bdd
      ((iSup_le fun n ↦ ?_).trans_lt (ENNReal.coe_lt_top : (‖fseq m‖₊ : ℝ≥0∞) < ∞))
    have hmeas_n := (measurable_projMartEval hT hG hμ_lip hX₀ hη (fseq m) n).mono (ℱ.le n) le_rfl
    have hbdd_n : ∀ ω, ‖projMartEval T G hG μ X₀ η (fseq m) n ω‖ ≤ ‖fseq m‖ := fun ω ↦ by
      rw [Real.norm_eq_abs, projMartEval_def]
      exact hbound_eval _ _ _ _
    have hle := eLpNorm_le_of_ae_bound (p := 1) (μ := ℙ) hmeas_n.aestronglyMeasurable
      (Eventually.of_forall hbdd_n)
    simpa [eNorm_eq_nnNorm] using hle
  have hae_conv_all : ∀ᵐ ω ∂ℙ, ∀ m : ℕ,
      ∃ c : ℝ, Tendsto (fun n ↦ projMartEval T G hG μ X₀ η (fseq m) n ω) atTop (𝓝 c) :=
    ae_all_iff.mpr hae_conv_m
  -- Step 2: L¹ convergence of shifted differences along `v = l ++ (List.replicate k l₀).flatten`
  let powWord : ℕ → List I := fun k ↦ (List.replicate k l₀).flatten
  have hpowWord_op : ∀ k : ℕ, wordOp G (powWord k) = wordOp G l₀ ^ k := by
    intro k
    induction k with
    | zero => simp [powWord, ContinuousLinearMap.one_def]
    | succ k ih =>
      simp only [powWord, List.replicate_succ, List.flatten_cons, wordOp_append, ih, pow_succ']
      rfl
  let x_ref : X := Classical.arbitrary X
  have hw_word_pos : ∀ v : List I, 0 < wordWeight T w v x_ref := by
    intro v
    induction v generalizing x_ref with
    | nil => simp
    | cons i rest ih =>
      -- prove for arbitrary x
      exact mul_pos (hw_pos i x_ref) (by
        clear ih
        have hpos_all : ∀ (u' : List I) (x : X), 0 < wordWeight T w u' x := by
          intro u'
          induction u' with
          | nil => intro _; simp
          | cons j tl iht => intro x; exact mul_pos (hw_pos j x) (iht _)
        exact hpos_all rest _)
  have hL1_shift : ∀ (v : List I) (m : ℕ),
      Tendsto (fun n ↦ ∫ ω, |projMartEvalShift T G hG μ X₀ η v (fseq m) n ω -
        projMartEval T G hG μ X₀ η (fseq m) n ω| ∂ℙ) atTop (𝓝 0) := by
    intro v m
    let d : ℕ → Ω → ℝ := fun n ω ↦
      |projMartEvalShift T G hG μ X₀ η v (fseq m) n ω -
        projMartEval T G hG μ X₀ η (fseq m) n ω|
    let d_add : ℕ → Ω → ℝ := fun n ω ↦
      |projMartEval T G hG μ X₀ η (fseq m) (n + v.length) ω -
        projMartEval T G hG μ X₀ η (fseq m) n ω|
    have hδ_pos : 0 < D_w⁻¹ * wordWeight T w v x_ref :=
      mul_pos (inv_pos.mpr hDw) (hw_word_pos v)
    have hadd_lim : Tendsto (fun n ↦ ∫ ω, d_add n ω ∂ℙ) atTop (𝓝 0) := by
      have hae0 : ∀ᵐ ω ∂ℙ, Tendsto (fun n ↦ d_add n ω) atTop (𝓝 0) := by
        filter_upwards [hae_conv_m m] with ω ⟨c, hc⟩
        have h1 : Tendsto (fun n ↦ projMartEval T G hG μ X₀ η (fseq m) (n + v.length) ω)
            atTop (𝓝 c) := hc.comp (tendsto_add_atTop_nat v.length)
        simpa [d_add] using (h1.sub hc).abs
      have hmeas_add : ∀ n, AEStronglyMeasurable (d_add n) ℙ := fun n ↦
        (continuous_abs.measurable.comp
          (((measurable_projMartEval hT hG hμ_lip hX₀ hη (fseq m) (n + v.length)).mono
            (ℱ.le _) le_rfl).sub
          ((measurable_projMartEval hT hG hμ_lip hX₀ hη (fseq m) n).mono
            (ℱ.le _) le_rfl))).aestronglyMeasurable
      have hbound_add : ∀ n, ∀ᵐ ω ∂ℙ, ‖d_add n ω‖ ≤ 2 * ‖fseq m‖ := fun n ↦
        Eventually.of_forall fun ω ↦ by
          have hb : ∀ k, |projMartEval T G hG μ X₀ η (fseq m) k ω| ≤ ‖fseq m‖ := fun k ↦ by
            rw [projMartEval_def]; exact hbound_eval _ _ _ _
          rw [Real.norm_eq_abs, abs_of_nonneg (abs_nonneg _)]
          have htri := abs_sub (projMartEval T G hG μ X₀ η (fseq m) (n + v.length) ω)
            (projMartEval T G hG μ X₀ η (fseq m) n ω)
          linarith [hb (n + v.length), hb n]
      simpa using tendsto_integral_of_dominated_convergence (fun _ ↦ 2 * ‖fseq m‖)
        hmeas_add (integrable_const _) hbound_add hae0
    refine squeeze_zero (fun n ↦ integral_nonneg fun _ ↦ abs_nonneg _) (fun n ↦ ?_)
      (by simpa using hadd_lim.const_mul (D_w⁻¹ * wordWeight T w v x_ref)⁻¹)
    have hd_meas : Measurable[ℱ n] (d n) :=
      continuous_abs.measurable.comp
        ((measurable_projMartEvalShift hT hG hμ_lip hX₀ hη v (fseq m) n).sub
          (measurable_projMartEval hT hG hμ_lip hX₀ hη (fseq m) n))
    have hblk := lintegral_blockWord_eq hT hw_cont hw_nn hX₀ hη hmarkov n v
      (h := fun ω ↦ ENNReal.ofReal (d n ω)) (ENNReal.measurable_ofReal.comp hd_meas)
    have hlow : ENNReal.ofReal (D_w⁻¹ * wordWeight T w v x_ref) *
          ∫⁻ ω, ENNReal.ofReal (d n ω) ∂ℙ ≤
        ∫⁻ ω in { ω | blockWord η n v.length ω = v }, ENNReal.ofReal (d n ω) ∂ℙ := by
      have hof_meas : Measurable (fun ω ↦ ENNReal.ofReal (d n ω)) :=
        ENNReal.measurable_ofReal.comp (hd_meas.mono (ℱ.le n) le_rfl)
      rw [hblk, ← lintegral_const_mul _ hof_meas]
      refine lintegral_mono fun ω ↦ mul_le_mul_of_nonneg_right ?_ bot_le
      refine ENNReal.ofReal_le_ofReal ?_
      rw [inv_mul_le_iff₀ hDw]
      exact hw_dist v x_ref (stateSeq T X₀ η n ω)
    have hup : ∫⁻ ω in { ω | blockWord η n v.length ω = v }, ENNReal.ofReal (d n ω) ∂ℙ ≤
        ∫⁻ ω, ENNReal.ofReal (d_add n ω) ∂ℙ := by
      have hS_meas : MeasurableSet { ω | blockWord η n v.length ω = v } :=
        ℱ.le _ _ (measurableSet_blockWord_eq hη n v.length v)
      have hcongr : ∫⁻ ω in { ω | blockWord η n v.length ω = v }, ENNReal.ofReal (d n ω) ∂ℙ =
          ∫⁻ ω in { ω | blockWord η n v.length ω = v }, ENNReal.ofReal (d_add n ω) ∂ℙ :=
        setLIntegral_congr_fun hS_meas fun ω hω ↦ by
          simp only [d, d_add, projMartEvalShift_eq_add T G hG μ X₀ η v (fseq m) n hω]
      rw [hcongr]
      exact setLIntegral_le_lintegral _ _
    have hd_int : Integrable (d n) ℙ :=
      Integrable.of_bound (hd_meas.mono (ℱ.le n) le_rfl).aestronglyMeasurable (2 * ‖fseq m‖)
        (Eventually.of_forall fun ω ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (abs_nonneg _)]
          have hb1 : |projMartEvalShift T G hG μ X₀ η v (fseq m) n ω| ≤ ‖fseq m‖ := by
            rw [projMartEvalShift_def]; exact hbound_eval _ _ _ _
          have hb2 : |projMartEval T G hG μ X₀ η (fseq m) n ω| ≤ ‖fseq m‖ := by
            rw [projMartEval_def]; exact hbound_eval _ _ _ _
          linarith [abs_sub (projMartEvalShift T G hG μ X₀ η v (fseq m) n ω)
            (projMartEval T G hG μ X₀ η (fseq m) n ω)])
    have hadd_int : Integrable (d_add n) ℙ :=
      Integrable.of_bound
        (continuous_abs.measurable.comp
          (((measurable_projMartEval hT hG hμ_lip hX₀ hη (fseq m) (n + v.length)).mono
            (ℱ.le _) le_rfl).sub
          ((measurable_projMartEval hT hG hμ_lip hX₀ hη (fseq m) n).mono
            (ℱ.le _) le_rfl))).aestronglyMeasurable
        (2 * ‖fseq m‖)
        (Eventually.of_forall fun ω ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (abs_nonneg _)]
          have hb : ∀ k, |projMartEval T G hG μ X₀ η (fseq m) k ω| ≤ ‖fseq m‖ := fun k ↦ by
            rw [projMartEval_def]; exact hbound_eval _ _ _ _
          linarith [abs_sub (projMartEval T G hG μ X₀ η (fseq m) (n + v.length) ω)
            (projMartEval T G hG μ X₀ η (fseq m) n ω), hb (n + v.length), hb n])
    have hcomb := hlow.trans hup
    rw [← ofReal_integral_eq_lintegral_ofReal hd_int (Eventually.of_forall fun _ ↦ abs_nonneg _),
      ← ofReal_integral_eq_lintegral_ofReal hadd_int (Eventually.of_forall fun _ ↦ abs_nonneg _),
      ← ENNReal.ofReal_mul hδ_pos.le] at hcomb
    have hreal := (ENNReal.ofReal_le_ofReal_iff (integral_nonneg fun _ ↦ abs_nonneg _)).mp hcomb
    rw [← le_inv_mul_iff₀ hδ_pos] at hreal
    rwa [show (D_w⁻¹ * wordWeight T w v x_ref)⁻¹ = (wordWeight T w v x_ref)⁻¹ * D_w by
      field_simp] at hreal
  -- Step 3: Diagonal deterministic subsequence `φ` for all `(l ∈ Fwords, k : ℕ, m : ℕ)`
  have hF_ne : Fwords.Nonempty := by
    obtain ⟨l, hl, _⟩ := hFwords (ContinuousLinearMap.id ℝ E) (by
      intro h0; exact hu0 (by simpa using congrArg (fun A : E →L[ℝ] E ↦ A u) h0))
    exact ⟨l, hl⟩
  have hidx_ne : Nonempty ({ l : List I // l ∈ Fwords } × ℕ × ℕ) :=
    ⟨⟨⟨hF_ne.choose, hF_ne.choose_spec⟩, 0, 0⟩⟩
  obtain ⟨e_idx, he_idx⟩ := exists_surjective_nat ({ l : List I // l ∈ Fwords } × ℕ × ℕ)
  let hfun : ℕ → ℕ → Ω → ℝ := fun r n ω ↦
    let idx := e_idx r
    let v := idx.1.1 ++ powWord idx.2.1
    let fm := fseq idx.2.2
    (2 * ‖fm‖ + 1)⁻¹ * |projMartEvalShift T G hG μ X₀ η v fm n ω -
      projMartEval T G hG μ X₀ η fm n ω|
  have hhfun_meas : ∀ r n, Measurable (hfun r n) := fun r n ↦
    measurable_const.mul (continuous_abs.measurable.comp
      (((measurable_projMartEvalShift hT hG hμ_lip hX₀ hη _ _ n).mono (ℱ.le n) le_rfl).sub
        ((measurable_projMartEval hT hG hμ_lip hX₀ hη _ n).mono (ℱ.le n) le_rfl)))
  have hhfun_nn : ∀ r n ω, 0 ≤ hfun r n ω := fun r n ω ↦
    mul_nonneg (by positivity) (abs_nonneg _)
  have hhfun_bdd : ∀ r n ω, hfun r n ω ≤ 1 := fun r n ω ↦ by
    set fm := fseq (e_idx r).2.2
    have hden_pos : 0 < 2 * ‖fm‖ + 1 := by positivity
    rw [show hfun r n ω = (2 * ‖fm‖ + 1)⁻¹ * |projMartEvalShift T G hG μ X₀ η
        ((e_idx r).1.1 ++ powWord (e_idx r).2.1) fm n ω -
        projMartEval T G hG μ X₀ η fm n ω| from rfl]
    rw [inv_mul_le_iff₀ hden_pos, mul_one]
    have hb1 : |projMartEvalShift T G hG μ X₀ η ((e_idx r).1.1 ++ powWord (e_idx r).2.1) fm n ω| ≤
        ‖fm‖ := by
      rw [projMartEvalShift_def]; exact hbound_eval _ _ _ _
    have hb2 : |projMartEval T G hG μ X₀ η fm n ω| ≤ ‖fm‖ := by
      rw [projMartEval_def]; exact hbound_eval _ _ _ _
    linarith [abs_sub (projMartEvalShift T G hG μ X₀ η
      ((e_idx r).1.1 ++ powWord (e_idx r).2.1) fm n ω) (projMartEval T G hG μ X₀ η fm n ω)]
  have hhfun_lim : ∀ r, Tendsto (fun n ↦ ∫ ω, hfun r n ω ∂ℙ) atTop (𝓝 0) := fun r ↦ by
    simp only [hfun, integral_const_mul]
    simpa using (hL1_shift ((e_idx r).1.1 ++ powWord (e_idx r).2.1) (e_idx r).2.2).const_mul
      (2 * ‖fseq (e_idx r).2.2‖ + 1)⁻¹
  obtain ⟨φ_diag, hφ_diag_mono, hae_diag⟩ :=
    exists_strictMono_ae_tendsto_zero_of_countable_L1 zero_le_one hhfun_meas hhfun_nn hhfun_bdd
      hhfun_lim
  -- Step 4: Construct the measurable limit `T_lim : Ω → (E →L[ℝ] E)` and `P_lim : Ω → Proj1 E`
  let T_seq : ℕ → Ω → (E →L[ℝ] E) := fun n ω ↦
    ∫ P, (projAct (cocycleOp G η n ω) (wordOp_injective hG _) P).1
      ∂(μ (stateSeq T X₀ η n ω) : Measure (Proj1 E))
  let b := Module.finBasis ℝ (E →L[ℝ] E)
  let e_op : (E →L[ℝ] E) ≃L[ℝ] (Fin (Module.finrank ℝ (E →L[ℝ] E)) → ℝ) :=
    b.equivFun.toContinuousLinearEquiv
  have hT_seq_meas : ∀ n, StronglyMeasurable (T_seq n) := by
    intro n
    have hcoord : ∀ a : Fin (Module.finrank ℝ (E →L[ℝ] E)),
        StronglyMeasurable (fun ω ↦ b.repr (T_seq n ω) a) := by
      intro a
      let φa : (E →L[ℝ] E) →L[ℝ] ℝ :=
        ((LinearMap.proj (R := ℝ) a).comp b.equivFun.toLinearMap).toContinuousLinearMap
      let fa : Proj1 E →ᵇ ℝ := BoundedContinuousFunction.mkOfCompact
        ⟨fun P ↦ φa P.1, φa.continuous.comp continuous_subtype_val⟩
      have heq : (fun ω ↦ b.repr (T_seq n ω) a) = projMartEval T G hG μ X₀ η fa n := by
        ext ω
        change φa (T_seq n ω) = _
        have hint_P : Integrable (fun P : Proj1 E ↦
            (projAct (cocycleOp G η n ω) (wordOp_injective hG _) P).1)
            (μ (stateSeq T X₀ η n ω) : Measure (Proj1 E)) :=
          Integrable.of_bound
            (continuous_subtype_val.comp (continuous_projAct _ _)).aestronglyMeasurable 1
            (Eventually.of_forall fun P ↦ by rw [proj1_norm_val])
        rw [← φa.integral_comp_comm hint_P]
        rfl
      rw [heq]
      exact ((measurable_projMartEval hT hG hμ_lip hX₀ hη fa n).mono
        (ℱ.le n) le_rfl).stronglyMeasurable
    have hsum_eq : T_seq n = ∑ a : Fin (Module.finrank ℝ (E →L[ℝ] E)),
        (fun ω ↦ b.repr (T_seq n ω) a) • fun _ ↦ b a := by
      funext ω
      simp only [Finset.sum_apply]
      exact (b.sum_repr (T_seq n ω)).symm
    rw [hsum_eq]
    exact Finset.stronglyMeasurable_sum Finset.univ fun a _ ↦
      (hcoord a).smul stronglyMeasurable_const
  let T_lim : Ω → (E →L[ℝ] E) := fun ω ↦ limUnder atTop (fun n ↦ T_seq n ω)
  have hT_lim_sm : StronglyMeasurable T_lim := StronglyMeasurable.limUnder hT_seq_meas
  let K_proj : Set (E →L[ℝ] E) := { P : E →L[ℝ] E | ∃ v : E, ‖v‖ = 1 ∧ P = rankOne ℝ v v }
  have hK_proj_closed : IsClosed K_proj := by
    have heq : K_proj = (fun v : E ↦ rankOne ℝ v v) '' Metric.sphere (0 : E) 1 := by
      ext P; simp [K_proj, eq_comm]
    rw [heq]
    exact ((isCompact_sphere (0 : E) 1).image continuous_rankOne_self).isClosed
  let P_lim : Ω → Proj1 E := fun ω ↦
    if h : T_lim ω ∈ K_proj then ⟨T_lim ω, h⟩ else P₀
  have hP_lim_meas : Measurable P_lim := by
    let f_emb : Proj1 E → (Fin (Module.finrank ℝ (E →L[ℝ] E)) → ℝ) := fun P ↦ e_op P.1
    have hf_emb_me : MeasurableEmbedding f_emb :=
      ((e_op.continuous.comp continuous_subtype_val).isClosedEmbedding
        (e_op.injective.comp Subtype.val_injective)).measurableEmbedding
    refine hf_emb_me.measurable_comp_iff.mp ?_
    have hc_meas : Measurable (fun ω ↦ e_op (T_lim ω)) :=
      (e_op.continuous.comp_stronglyMeasurable hT_lim_sm).measurable
    have hKc_closed : IsClosed (e_op.symm ⁻¹' K_proj) :=
      hK_proj_closed.preimage e_op.symm.continuous
    have hval : (f_emb ∘ P_lim) =
        ((fun ω ↦ e_op (T_lim ω)) ⁻¹' (e_op.symm ⁻¹' K_proj)).piecewise
          (fun ω ↦ e_op (T_lim ω)) (fun _ ↦ f_emb P₀) := by
      funext ω
      by_cases h : T_lim ω ∈ K_proj
      · have hmem : e_op (T_lim ω) ∈ e_op.symm ⁻¹' K_proj := by
          simp only [Set.mem_preimage, ContinuousLinearEquiv.symm_apply_apply]; exact h
        simp [Function.comp, f_emb, P_lim, Set.piecewise, h, hmem]
      · have hmem : e_op (T_lim ω) ∉ e_op.symm ⁻¹' K_proj := by
          simp only [Set.mem_preimage, ContinuousLinearEquiv.symm_apply_apply]; exact h
        simp [Function.comp, f_emb, P_lim, Set.piecewise, h, hmem]
    rw [hval]
    exact Measurable.piecewise (hc_meas hKc_closed.measurableSet) hc_meas measurable_const
  -- Step 5: Prove Dirac convergence, cluster range equality, and norm decay for a.e. `ω`
  refine ⟨P_lim, hP_lim_meas, ?_⟩
  filter_upwards [hae_conv_all, hae_diag] with ω hω_conv hω_diag
  -- 5a: Extract weak limit `ν_∞` of `ν_n(ω)`
  let νseq : ℕ → ProbabilityMeasure (Proj1 E) := fun n ↦
    ⟨(μ (stateSeq T X₀ η n ω) : Measure (Proj1 E)).map
      (projAct (wordOp G (prefixWord η n ω)) (wordOp_injective hG _)),
      (Measure.isProbabilityMeasure_map_iff
        (continuous_projAct _ _).measurable.aemeasurable).mpr inferInstance⟩
  obtain ⟨ν_inf, -, ψ_w, hψ_w_mono, hψ_w_lim⟩ :=
    (isCompact_univ : IsCompact (Set.univ : Set (ProbabilityMeasure (Proj1 E)))).tendsto_subseq
      (x := νseq) (fun _ ↦ Set.mem_univ _)
  have hν_eval : ∀ (n : ℕ) (f : Proj1 E →ᵇ ℝ),
      ∫ P, f P ∂(νseq n : Measure (Proj1 E)) = projMartEval T G hG μ X₀ η f n ω := fun n f ↦ by
    rw [projMartEval_def]
    simp only [νseq, ProbabilityMeasure.coe_mk, cocycleOp_def]
    exact integral_map (continuous_projAct _ _).measurable.aemeasurable
      f.continuous.aestronglyMeasurable
  have hν_tendsto_fseq : ∀ m : ℕ,
      Tendsto (fun n ↦ projMartEval T G hG μ X₀ η (fseq m) n ω)
        atTop (𝓝 (∫ P, fseq m P ∂(ν_inf : Measure (Proj1 E)))) := by
    intro m
    obtain ⟨c, hc⟩ := hω_conv m
    have hsub := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hψ_w_lim) (fseq m)
    simp only [Function.comp_apply, hν_eval] at hsub
    have hceq : c = ∫ P, fseq m P ∂(ν_inf : Measure (Proj1 E)) :=
      tendsto_nhds_unique (hc.comp hψ_w_mono.tendsto_atTop) hsub
    rwa [← hceq]
  have hν_tendsto : ∀ f : Proj1 E →ᵇ ℝ,
      Tendsto (fun n ↦ projMartEval T G hG μ X₀ η f n ω)
        atTop (𝓝 (∫ P, f P ∂(ν_inf : Measure (Proj1 E)))) := by
    intro f
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨m, hm⟩ := hfseq f (ε := ε / 3) (by positivity)
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (hν_tendsto_fseq m) (ε / 3) (by positivity)
    refine ⟨N, fun n hn ↦ ?_⟩
    have hdiff_prob : ∀ (ν : ProbabilityMeasure (Proj1 E)),
        |∫ P, fseq m P ∂(ν : Measure (Proj1 E)) - ∫ P, f P ∂(ν : Measure (Proj1 E))| ≤
          ‖fseq m - f‖ := fun ν ↦ by
      rw [← integral_sub ((fseq m).integrable _) (f.integrable _)]
      calc |∫ P, (fseq m P - f P) ∂(ν : Measure (Proj1 E))|
          ≤ ∫ P, |fseq m P - f P| ∂(ν : Measure (Proj1 E)) := abs_integral_le_integral_abs
        _ ≤ ∫ _P, ‖fseq m - f‖ ∂(ν : Measure (Proj1 E)) :=
            integral_mono (((fseq m).integrable _).sub (f.integrable _)).abs (integrable_const _)
              fun P ↦ (fseq m - f).norm_coe_le_norm P
        _ = ‖fseq m - f‖ := by simp
    have h1 := hdiff_prob (νseq n)
    rw [hν_eval n (fseq m), hν_eval n f] at h1
    have h2 := hdiff_prob ν_inf
    have h3 : |projMartEval T G hG μ X₀ η (fseq m) n ω -
        ∫ P, fseq m P ∂(ν_inf : Measure (Proj1 E))| < ε / 3 := by
      simpa [Real.dist_eq] using hN n hn
    rw [Real.dist_eq]
    have t1 := abs_sub_le (projMartEval T G hG μ X₀ η f n ω)
      (projMartEval T G hG μ X₀ η (fseq m) n ω) (∫ P, f P ∂(ν_inf : Measure (Proj1 E)))
    have t2 := abs_sub_le (projMartEval T G hG μ X₀ η (fseq m) n ω)
      (∫ P, fseq m P ∂(ν_inf : Measure (Proj1 E))) (∫ P, f P ∂(ν_inf : Measure (Proj1 E)))
    rw [abs_sub_comm (projMartEval T G hG μ X₀ η f n ω)
      (projMartEval T G hG μ X₀ η (fseq m) n ω)] at t1
    linarith
  -- 5b: Prove `ν_inf = Measure.dirac P_*` using `φ_diag`, `Fwords`, and `l₀^k`
  have hM_ne : ∀ n, cocycleOp G η n ω ≠ 0 := fun n h0 ↦
    hu0 (wordOp_injective hG _ (by rw [← cocycleOp_def, h0]; simp))
  have hsphere_diag : ∀ j, ‖cocycleOp G η (φ_diag j) ω‖⁻¹ • cocycleOp G η (φ_diag j) ω ∈
      Metric.sphere (0 : E →L[ℝ] E) 1 := fun j ↦ by
    rw [Metric.mem_sphere, dist_zero_right, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hM_ne (φ_diag j)))]
  obtain ⟨L_star, hL_star_mem, σ, hσ_mono, hσ_lim⟩ :=
    (isCompact_sphere (0 : E →L[ℝ] E) 1).tendsto_subseq hsphere_diag
  have hL_star_norm : ‖L_star‖ = 1 := by
    simpa [Metric.mem_sphere, dist_zero_right] using hL_star_mem
  have hL_star_ne : L_star ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hL_star_norm; exact zero_ne_one hL_star_norm
  obtain ⟨l_star, hl_star_mem, hL_star_u⟩ := hFwords L_star hL_star_ne
  have hlu_ne : wordOp G l_star u ≠ 0 := fun h0 ↦ hL_star_u (by rw [h0, map_zero])
  let P_l : Proj1 E := fvProjVec (wordOp G l_star u) hlu_ne
  let P_star : Proj1 E := fvProjVec (L_star (wordOp G l_star u)) hL_star_u
  have hL_star_Pl : L_star ∘L P_l.1 ≠ 0 := by
    rw [← not_mem_projSubspace_ker_iff]
    intro hker
    rw [fvProjVec_mem_sub_iff] at hker
    exact hL_star_u hker
  have hdirac_eq : (ν_inf : Measure (Proj1 E)) = Measure.dirac P_star := by
    refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun f ↦ ?_
    rw [integral_dirac' _ _ (f.continuous.stronglyMeasurable)]
    refine eq_of_forall_dist_le fun ε hε ↦ ?_
    rw [Real.dist_eq]
    obtain ⟨m, hm_norm⟩ := hfseq f (ε := ε / 4) (by positivity)
    have hca := (fseq m).continuous.continuousAt.comp (continuousAt_projActOpt_pair hL_star_Pl)
    have hact_Pl : projActOpt L_star P_l = P_star := projActOpt_projOfVec hlu_ne hL_star_u
    obtain ⟨r, hr_pos, hr⟩ := Metric.continuousAt_iff.mp hca (ε / 8) (by positivity)
    let H_rep : Submodule ℝ E := (Submodule.span ℝ {w_vec})ᗮ
    have hH_ne_top : H_rep ≠ ⊤ := fun htop ↦ by
      have hu_mem : u ∈ H_rep := by rw [htop]; trivial
      have h0 := Submodule.mem_orthogonal_singleton_iff_inner_right.mp hu_mem
      rw [hwu] at h0
      exact one_ne_zero h0
    let Bad : ℕ → Set (Proj1 E) := fun k ↦
      { P : Proj1 E | r ≤ dist (projAct (wordOp G (l_star ++ powWord k))
        (wordOp_injective hG _) P) P_l }
    have hBad_meas : ∀ k, MeasurableSet (Bad k) := fun k ↦
      measurableSet_le measurable_const
        ((continuous_projAct _ _).dist continuous_const).measurable
    have hBad_lim0 : Tendsto (fun k ↦ (μ x_ref : Measure (Proj1 E)).real (Bad k)) atTop (𝓝 0) := by
      have hind_lim : ∀ᵐ P ∂(μ x_ref : Measure (Proj1 E)),
          Tendsto (fun k ↦ (Bad k).indicator (fun _ ↦ (1 : ℝ)) P) atTop (𝓝 0) := by
        have hnull := hμ_null H_rep hH_ne_top x_ref
        filter_upwards [compl_mem_ae_iff.mpr hnull] with P hP
        have hBk_lim := tendsto_projAct_strictlyProximal (wordOp_injective hG l₀)
          hμ₀ hu hwu hBu hBw hBc hP
        have hcomp_lim : Tendsto (fun k ↦ projAct (wordOp G (l_star ++ powWord k))
            (wordOp_injective hG _) P) atTop (𝓝 P_l) := by
          have h1 :=
            (continuous_projAct (wordOp G l_star)
              (wordOp_injective hG l_star)).continuousAt.tendsto.comp hBk_lim
          rw [projAct_projOfVec (wordOp G l_star) (wordOp_injective hG l_star) hu0] at h1
          refine h1.congr fun k ↦ ?_
          dsimp only [Function.comp_apply]
          rw [← projAct_comp (wordOp G l_star) (wordOp G l₀ ^ k)]
          exact projAct_congr (by rw [wordOp_append, hpowWord_op k]) _ _ P
        have hev_not : ∀ᶠ k in atTop, P ∉ Bad k :=
          (Filter.eventually_atTop.mpr (Metric.tendsto_atTop.mp hcomp_lim r hr_pos)).mono
            fun k hk ↦ by simp only [Bad, Set.mem_ofPred_eq, not_le]; exact hk
        exact tendsto_const_nhds.congr'
          (hev_not.mono fun k hk ↦ (Set.indicator_of_notMem hk _).symm)
      have hdom := tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
        (fun k ↦ ((measurable_const).indicator (hBad_meas k)).aestronglyMeasurable)
        (integrable_const 1)
        (fun k ↦ Eventually.of_forall fun P ↦ by
          by_cases hP : P ∈ Bad k <;> simp [hP])
        hind_lim
      rw [integral_zero] at hdom
      refine hdom.congr fun k ↦ ?_
      rw [integral_indicator (hBad_meas k), setIntegral_const, smul_eq_mul, mul_one]
    let Mfm : ℝ := 2 * ‖fseq m‖ + 1
    have hMfm_pos : 0 < Mfm := by positivity
    have hev_k : ∀ᶠ k in atTop, D * (μ x_ref : Measure (Proj1 E)).real (Bad k) < ε / (8 * Mfm) :=
      (Filter.eventually_atTop.mpr (Metric.tendsto_atTop.mp
        (by simpa only [mul_zero] using hBad_lim0.const_mul D)
        (ε / (8 * Mfm)) (by positivity))).mono fun k hk ↦ by
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg hD.le measureReal_nonneg)] at hk
        exact hk
    obtain ⟨k, hk_bad⟩ := hev_k.exists
    obtain ⟨r_idx, hr_idx⟩ := he_idx ⟨⟨l_star, hl_star_mem⟩, k, m⟩
    have hdiag_km : Tendsto (fun t ↦ |projMartEvalShift T G hG μ X₀ η (l_star ++ powWord k)
        (fseq m) (φ_diag (σ t)) ω -
        projMartEval T G hG μ X₀ η (fseq m) (φ_diag (σ t)) ω|) atTop (𝓝 0) := by
      have h1 := (hω_diag r_idx).comp hσ_mono.tendsto_atTop
      have h2 := h1.const_mul (2 * ‖fseq m‖ + 1)
      have hden_ne : (2 * ‖fseq m‖ + 1) ≠ 0 := by positivity
      refine (by simpa using h2 : Tendsto (fun t ↦ (2 * ‖fseq m‖ + 1) *
        hfun r_idx (φ_diag (σ t)) ω) atTop (𝓝 0)).congr fun t ↦ ?_
      simp only [hfun, hr_idx, ← mul_assoc, mul_inv_cancel₀ hden_ne, one_mul]
    have hev1 : ∀ᶠ t in atTop,
        dist (‖cocycleOp G η (φ_diag (σ t)) ω‖⁻¹ • cocycleOp G η (φ_diag (σ t)) ω) L_star < r :=
      Filter.eventually_atTop.mpr (Metric.tendsto_atTop.mp hσ_lim r hr_pos)
    have hev2 : ∀ᶠ t in atTop,
        |projMartEvalShift T G hG μ X₀ η (l_star ++ powWord k) (fseq m) (φ_diag (σ t)) ω -
          projMartEval T G hG μ X₀ η (fseq m) (φ_diag (σ t)) ω| < ε / 8 :=
      (Filter.eventually_atTop.mpr (Metric.tendsto_atTop.mp hdiag_km (ε / 8)
        (by positivity))).mono fun t ht ↦ by
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (abs_nonneg _)] at ht; exact ht
    have hev3 : ∀ᶠ t in atTop,
        |projMartEval T G hG μ X₀ η (fseq m) (φ_diag (σ t)) ω -
          ∫ P, fseq m P ∂(ν_inf : Measure (Proj1 E))| < ε / 8 :=
      (Filter.eventually_atTop.mpr (Metric.tendsto_atTop.mp
        ((hν_tendsto_fseq m).comp (hφ_diag_mono.comp hσ_mono).tendsto_atTop)
        (ε / 8) (by positivity))).mono fun t ht ↦ by
        simpa [Real.dist_eq] using ht
    obtain ⟨t, htL, ht_diag, ht_ν⟩ := (hev1.and (hev2.and hev3)).exists
    set n_t := φ_diag (σ t)
    set v_k := l_star ++ powWord k
    have hshift_close : |projMartEvalShift T G hG μ X₀ η v_k (fseq m) n_t ω -
        fseq m P_star| ≤ ε / 4 := by
      rw [projMartEvalShift_def]
      set x_t := wordMap T v_k (stateSeq T X₀ η n_t ω)
      let g_t : Proj1 E →ᵇ ℝ := (fseq m).compContinuous
        ⟨projAct (cocycleOp G η n_t ω ∘L wordOp G v_k)
          ((wordOp_injective hG _).comp (wordOp_injective hG v_k)), continuous_projAct _ _⟩
      have hsub : ∫ P, g_t P ∂(μ x_t : Measure (Proj1 E)) - fseq m P_star =
          ∫ P, (g_t P - fseq m P_star) ∂(μ x_t : Measure (Proj1 E)) := by
        rw [integral_sub (g_t.integrable _) (integrable_const _)]; simp
      change |∫ P, g_t P ∂(μ x_t : Measure (Proj1 E)) - fseq m P_star| ≤ ε / 4
      rw [hsub]
      calc |∫ P, (g_t P - fseq m P_star) ∂(μ x_t : Measure (Proj1 E))|
          ≤ ∫ P, |g_t P - fseq m P_star| ∂(μ x_t : Measure (Proj1 E)) :=
            abs_integral_le_integral_abs
        _ ≤ ∫ P, (ε / 8 + (Bad k).indicator (fun _ ↦ Mfm) P) ∂(μ x_t : Measure (Proj1 E)) := by
            refine integral_mono ((g_t.integrable _).sub (integrable_const _)).abs
              ((integrable_const _).add ((integrable_const Mfm).indicator (hBad_meas k))) fun P ↦ ?_
            by_cases hP : P ∈ Bad k
            · rw [Set.indicator_of_mem hP]
              have h1 : ‖g_t P‖ ≤ ‖fseq m‖ := (fseq m).norm_coe_le_norm _
              have h2 := (fseq m).norm_coe_le_norm P_star
              rw [Real.norm_eq_abs] at h1 h2
              have htri := abs_sub (g_t P) (fseq m P_star)
              simp only [Mfm]
              linarith
            · rw [Set.indicator_of_notMem hP, add_zero]
              have hdistP : dist (projAct (wordOp G v_k) (wordOp_injective hG v_k) P) P_l < r := by
                simpa [Bad, v_k] using hP
              have hgt : g_t P = fseq m (projActOpt (‖cocycleOp G η n_t ω‖⁻¹ • cocycleOp G η n_t ω)
                  (projAct (wordOp G v_k) (wordOp_injective hG v_k) P)) := by
                have hinj_nt : Function.Injective (cocycleOp G η n_t ω) :=
                  wordOp_injective hG (prefixWord η n_t ω)
                change fseq m (projAct (cocycleOp G η n_t ω ∘L wordOp G v_k)
                  (hinj_nt.comp (wordOp_injective hG v_k)) P) = _
                rw [projAct_comp (cocycleOp G η n_t ω) (wordOp G v_k)
                  hinj_nt (wordOp_injective hG v_k) P,
                  projAct_eq_projActOpt_norm_inv_smul hinj_nt]
              rw [hgt]
              have hpair : dist (‖cocycleOp G η n_t ω‖⁻¹ • cocycleOp G η n_t ω,
                  projAct (wordOp G v_k) (wordOp_injective hG v_k) P) (L_star, P_l) < r := by
                simpa [Prod.dist_eq] using max_lt htL hdistP
              have hball := hr hpair
              dsimp only [Function.comp_apply] at hball
              rw [hact_Pl, Real.dist_eq] at hball
              exact hball.le
        _ = ε / 8 + Mfm * (μ x_t : Measure (Proj1 E)).real (Bad k) := by
            rw [integral_add (integrable_const _) ((integrable_const Mfm).indicator (hBad_meas k)),
              integral_const, probReal_univ, one_smul, integral_indicator (hBad_meas k),
              setIntegral_const, smul_eq_mul, mul_comm]
        _ ≤ ε / 8 + Mfm * (D * (μ x_ref : Measure (Proj1 E)).real (Bad k)) :=
            add_le_add le_rfl (mul_le_mul_of_nonneg_left
              (hμ_dist x_t x_ref (Bad k) (hBad_meas k)) hMfm_pos.le)
        _ ≤ ε / 8 + ε / 8 := by
            refine add_le_add le_rfl ?_
            calc Mfm * (D * (μ x_ref : Measure (Proj1 E)).real (Bad k))
                ≤ Mfm * (ε / (8 * Mfm)) := mul_le_mul_of_nonneg_left hk_bad.le hMfm_pos.le
              _ = ε / 8 := by field_simp [hMfm_pos.ne']
        _ = ε / 4 := by ring
    have hf_ν : |∫ P, f P ∂(ν_inf : Measure (Proj1 E)) -
        ∫ P, fseq m P ∂(ν_inf : Measure (Proj1 E))| ≤ ‖fseq m - f‖ := by
      rw [abs_sub_comm, ← integral_sub ((fseq m).integrable _) (f.integrable _)]
      calc |∫ P, (fseq m P - f P) ∂(ν_inf : Measure (Proj1 E))|
          ≤ ∫ P, |fseq m P - f P| ∂(ν_inf : Measure (Proj1 E)) := abs_integral_le_integral_abs
        _ ≤ ∫ _P, ‖fseq m - f‖ ∂(ν_inf : Measure (Proj1 E)) :=
            integral_mono (((fseq m).integrable _).sub (f.integrable _)).abs (integrable_const _)
              fun P ↦ (fseq m - f).norm_coe_le_norm P
        _ = ‖fseq m - f‖ := by simp
    have hf_pt : |fseq m P_star - f P_star| ≤ ‖fseq m - f‖ :=
      (fseq m - f).norm_coe_le_norm P_star
    have t1 := abs_sub_le (∫ P, f P ∂(ν_inf : Measure (Proj1 E)))
      (∫ P, fseq m P ∂(ν_inf : Measure (Proj1 E))) (f P_star)
    have t2 := abs_sub_le (∫ P, fseq m P ∂(ν_inf : Measure (Proj1 E)))
      (projMartEval T G hG μ X₀ η (fseq m) n_t ω) (f P_star)
    have t3 := abs_sub_le (projMartEval T G hG μ X₀ η (fseq m) n_t ω)
      (projMartEvalShift T G hG μ X₀ η v_k (fseq m) n_t ω) (f P_star)
    have t4 := abs_sub_le (projMartEvalShift T G hG μ X₀ η v_k (fseq m) n_t ω)
      (fseq m P_star) (f P_star)
    rw [abs_sub_comm (∫ P, fseq m P ∂(ν_inf : Measure (Proj1 E)))
      (projMartEval T G hG μ X₀ η (fseq m) n_t ω)] at t2
    rw [abs_sub_comm (projMartEval T G hG μ X₀ η (fseq m) n_t ω)
      (projMartEvalShift T G hG μ X₀ η v_k (fseq m) n_t ω)] at t3
    linarith
  -- 5c: Identify `P_lim ω = P_star` via `T_seq n ω → P_star.1`
  have hT_lim_eq : Tendsto (fun n ↦ T_seq n ω) atTop (𝓝 P_star.1) := by
    have hcoord_lim : ∀ a : Fin (Module.finrank ℝ (E →L[ℝ] E)),
        Tendsto (fun n ↦ e_op (T_seq n ω) a) atTop (𝓝 (e_op P_star.1 a)) := by
      intro a
      let φa : (E →L[ℝ] E) →L[ℝ] ℝ :=
        ((LinearMap.proj (R := ℝ) a).comp b.equivFun.toLinearMap).toContinuousLinearMap
      let fa : Proj1 E →ᵇ ℝ := BoundedContinuousFunction.mkOfCompact
        ⟨fun P ↦ φa P.1, φa.continuous.comp continuous_subtype_val⟩
      have h1 := hν_tendsto fa
      rw [hdirac_eq, integral_dirac' _ _ fa.continuous.stronglyMeasurable] at h1
      refine h1.congr fun n ↦ ?_
      change projMartEval T G hG μ X₀ η fa n ω = φa (T_seq n ω)
      have hint_P : Integrable (fun P : Proj1 E ↦
          (projAct (cocycleOp G η n ω) (wordOp_injective hG _) P).1)
          (μ (stateSeq T X₀ η n ω) : Measure (Proj1 E)) :=
        Integrable.of_bound
          (continuous_subtype_val.comp (continuous_projAct _ _)).aestronglyMeasurable 1
          (Eventually.of_forall fun P ↦ by rw [proj1_norm_val])
      rw [← φa.integral_comp_comm hint_P]
      rfl
    have hpi : Tendsto (fun n ↦ e_op (T_seq n ω)) atTop (𝓝 (e_op P_star.1)) :=
      tendsto_pi_nhds.mpr hcoord_lim
    have h2 := (e_op.symm.continuous.tendsto (e_op P_star.1)).comp hpi
    rw [e_op.symm_apply_apply] at h2
    exact h2.congr fun n ↦ e_op.symm_apply_apply _
  have hP_lim_eq : P_lim ω = P_star := by
    have hT_eq : T_lim ω = P_star.1 := hT_lim_eq.limUnder_eq
    have hmem : T_lim ω ∈ K_proj := by rw [hT_eq]; exact P_star.2
    apply Subtype.ext
    dsimp only [P_lim]
    split_ifs
    exact hT_eq
  -- 5d: Conclude weak Dirac convergence, cluster range equality, and norm decay
  have hweak : ∀ f : Proj1 E →ᵇ ℝ,
      Tendsto (fun n ↦ projMartEval T G hG μ X₀ η f n ω) atTop (𝓝 (f (P_lim ω))) := by
    intro f
    have h1 := hν_tendsto f
    rwa [hdirac_eq, integral_dirac' _ _ f.continuous.stronglyMeasurable, ← hP_lim_eq] at h1
  have hcluster : ∀ (φ : ℕ → ℕ) (L' : E →L[ℝ] E), StrictMono φ →
      Tendsto (fun k ↦ ‖cocycleOp G η (φ k) ω‖⁻¹ • cocycleOp G η (φ k) ω) atTop (𝓝 L') →
      LinearMap.range L'.toLinearMap = LinearMap.range (P_lim ω).1.toLinearMap := by
    intro φ L' hφ_mono hL'_lim
    have hL'_norm : ‖L'‖ = 1 := by
      have h1 : Tendsto (fun k ↦ ‖‖cocycleOp G η (φ k) ω‖⁻¹ • cocycleOp G η (φ k) ω‖)
          atTop (𝓝 ‖L'‖) := hL'_lim.norm
      have hconst : ∀ k, ‖‖cocycleOp G η (φ k) ω‖⁻¹ • cocycleOp G η (φ k) ω‖ = 1 := fun k ↦ by
        rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hM_ne (φ k)))]
      simp_rw [hconst] at h1
      exact tendsto_nhds_unique h1 tendsto_const_nhds
    have hL'_ne : L' ≠ 0 := by intro h0; rw [h0, norm_zero] at hL'_norm; exact zero_ne_one hL'_norm
    obtain ⟨μ_lim, -, ψ, hψ_mono, hψ_lim⟩ :=
      (isCompact_univ : IsCompact (Set.univ : Set (ProbabilityMeasure (Proj1 E)))).tendsto_subseq
        (x := fun k ↦ μ (stateSeq T X₀ η (φ k) ω)) (fun _ ↦ Set.mem_univ _)
    obtain ⟨hmap_eq, hnull_lim⟩ := weak_pushforward_limit_of_bounded_distortion hD hμ_dist hμ_null
      (M := fun k ↦ cocycleOp G η (φ (ψ k)) ω) (fun k ↦ wordOp_injective hG _)
      (xseq := fun k ↦ stateSeq T X₀ η (φ (ψ k)) ω) hL'_ne
      (hL'_lim.comp hψ_mono.tendsto_atTop) hψ_lim (ν_lim := ν_inf)
      (fun f ↦ (hν_tendsto f).comp (hφ_mono.comp hψ_mono).tendsto_atTop)
    rw [hdirac_eq, ← hP_lim_eq] at hmap_eq
    exact range_eq_of_map_projActOpt_eq_dirac hnull_lim hL'_ne hmap_eq
  obtain ⟨hdecay1, hdecay2, hvec⟩ :=
    tendsto_sub_proj1_of_cluster_range_eq hM_ne hcluster
  exact ⟨hweak, hcluster, hdecay1, hdecay2, hvec⟩

omit [Nonempty X] [Nontrivial E] in
/-- **Almost-Sure Transversality of the Random Dirac Limit**: if `P_lim` is the a.e. weak Dirac
limit of the projective martingale and `P_ref : Ω → Proj1 E` is `ℱ 0`-measurable, then
`(P_lim ω).1 ∘L (P_ref ω).1 ≠ 0` almost surely. -/
theorem ae_projLim_transverse
    {m₀ : MeasurableSpace Ω} {ℙ : Measure Ω} [IsProbabilityMeasure ℙ] {ℱ : Filtration ℕ m₀}
    {T : I → X → X} (hT : ∀ i, Continuous (T i))
    {w : I → X → ℝ} (hw_nn : ∀ i x, 0 ≤ w i x) (hw_sum : ∀ x, HasSum (fun i ↦ w i x) 1)
    {G : I → E →L[ℝ] E} (hG : ∀ i, Function.Injective (G i))
    {μ : X → ProbabilityMeasure (Proj1 E)} {L : ℝ}
    (hstat : ∀ x, (μ x : Measure (Proj1 E)) = projStepMeasure T w G hG μ x)
    (hμ_lip : ∀ x₁ x₂ : X, ∀ A : Set (Proj1 E), MeasurableSet A →
      |(μ x₁ : Measure (Proj1 E)).real A - (μ x₂ : Measure (Proj1 E)).real A| ≤ L * dist x₁ x₂)
    (hμ_null : ∀ V : Submodule ℝ E, V ≠ ⊤ → ∀ x : X,
      (μ x : Measure (Proj1 E)) (fvProjSub V) = 0)
    {X₀ : Ω → X} (hX₀ : Measurable[ℱ 0] X₀)
    {η : ℕ → Ω → I} (hη : ∀ k i, MeasurableSet[ℱ (k + 1)] { ω | η k ω = i })
    (hmarkov : ∀ (n : ℕ) (S : Set Ω), MeasurableSet[ℱ n] S →
      ∀ (φ : Ω → I → ℝ≥0∞), (∀ i, Measurable[ℱ n] fun ω ↦ φ ω i) →
        ∑' i : I, ∫⁻ ω in S ∩ { ω | η n ω = i }, φ ω i ∂ℙ =
          ∫⁻ ω in S, (∑' i : I, ENNReal.ofReal (w i (stateSeq T X₀ η n ω)) * φ ω i) ∂ℙ)
    {P_lim : Ω → Proj1 E} (hPlim_meas : Measurable P_lim)
    (hPlim_weak : ∀ᵐ ω ∂ℙ, ∀ f : Proj1 E →ᵇ ℝ,
      Tendsto (fun n ↦ projMartEval T G hG μ X₀ η f n ω) atTop (𝓝 (f (P_lim ω))))
    {P_ref : Ω → Proj1 E} (hPref : Measurable[ℱ 0] P_ref) :
    ∀ᵐ ω ∂ℙ, (P_lim ω).1 ∘L (P_ref ω).1 ≠ 0 := by
  classical
  let F : ℕ → Proj1 E × Proj1 E →ᵇ ℝ := fun m ↦
    BoundedContinuousFunction.mkOfCompact
      ⟨fun p ↦ max (0 : ℝ) (1 - (m : ℝ) * ‖p.2.1 ∘L p.1.1‖),
       continuous_const.max (continuous_const.sub (continuous_const.mul
         (((compL ℝ E E E).continuous₂.comp₂ (continuous_subtype_val.comp continuous_snd)
           (continuous_subtype_val.comp continuous_fst)).norm)))⟩
  have hF_bounds : ∀ (m : ℕ) (p : Proj1 E × Proj1 E), 0 ≤ F m p ∧ F m p ≤ 1 := fun m p ↦ by
    change 0 ≤ max (0 : ℝ) (1 - (m : ℝ) * ‖p.2.1 ∘L p.1.1‖) ∧
      max (0 : ℝ) (1 - (m : ℝ) * ‖p.2.1 ∘L p.1.1‖) ≤ 1
    refine ⟨le_max_left _ _, max_le zero_le_one ?_⟩
    have : 0 ≤ (m : ℝ) * ‖p.2.1 ∘L p.1.1‖ := mul_nonneg (Nat.cast_nonneg m) (norm_nonneg _)
    linarith
  have hF_lim : ∀ (p : Proj1 E × Proj1 E),
      Tendsto (fun m : ℕ ↦ F m p) atTop
        (𝓝 (if p.2.1 ∘L p.1.1 = 0 then (1 : ℝ) else 0)) := by
    intro p
    by_cases h0 : p.2.1 ∘L p.1.1 = 0
    · simp only [F, BoundedContinuousFunction.mkOfCompact_apply, ContinuousMap.coe_mk, h0,
        norm_zero, mul_zero, sub_zero, max_eq_right zero_le_one, ↓reduceIte]
      exact tendsto_const_nhds
    · simp only [h0, ↓reduceIte]
      have hpos : 0 < ‖p.2.1 ∘L p.1.1‖ := norm_pos_iff.mpr h0
      obtain ⟨N, hN⟩ := exists_nat_gt ‖p.2.1 ∘L p.1.1‖⁻¹
      refine tendsto_const_nhds.congr' (Filter.eventually_atTop.mpr ⟨N, fun m hm ↦ ?_⟩)
      change 0 = max (0 : ℝ) (1 - (m : ℝ) * ‖p.2.1 ∘L p.1.1‖)
      have hm_ge : 1 ≤ (m : ℝ) * ‖p.2.1 ∘L p.1.1‖ := by
        have h1 : ‖p.2.1 ∘L p.1.1‖⁻¹ < (m : ℝ) := lt_of_lt_of_le hN (Nat.cast_le.mpr hm)
        exact le_of_lt ((inv_lt_iff_one_lt_mul₀ hpos).mp h1)
      exact (max_eq_left (by linarith)).symm
  -- For each `m`, martingale expectation equality gives `∫ F m (P_ref ω, P_lim ω) = ∫ Z_0(F m)`
  have hEq_m : ∀ m : ℕ,
      ∫ ω, F m (P_ref ω, P_lim ω) ∂ℙ =
        ∫ ω, projMartEvalPair T G hG μ X₀ η P_ref (F m) 0 ω ∂ℙ := by
    intro m
    have hmart := martingale_projMartEvalPair hT hw_nn hw_sum hG hstat hμ_lip hX₀ hη hmarkov
      hPref (F m)
    have hconst_int : ∀ n : ℕ,
        ∫ ω, projMartEvalPair T G hG μ X₀ η P_ref (F m) n ω ∂ℙ =
        ∫ ω, projMartEvalPair T G hG μ X₀ η P_ref (F m) 0 ω ∂ℙ := fun n ↦ by
      have h := hmart.setIntegral_eq (Nat.zero_le n) MeasurableSet.univ
      simpa using h.symm
    have hae_lim_n : ∀ᵐ ω ∂ℙ,
        Tendsto (fun n ↦ projMartEvalPair T G hG μ X₀ η P_ref (F m) n ω)
          atTop (𝓝 (F m (P_ref ω, P_lim ω))) := by
      filter_upwards [hPlim_weak] with ω hω
      let fω : Proj1 E →ᵇ ℝ := (F m).compContinuous
        ⟨fun P ↦ (P_ref ω, P), continuous_const.prodMk continuous_id⟩
      exact hω fω
    have hdom := tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
      (fun n ↦ ((measurable_projMartEvalPair hT hG hμ_lip hX₀ hη hPref (F m) n).mono
        (ℱ.le n) le_rfl).aestronglyMeasurable)
      (integrable_const 1)
      (fun n ↦ Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, projMartEvalPair_def]
        have h0 : 0 ≤ ∫ P, F m (P_ref ω, projAct (cocycleOp G η n ω) (wordOp_injective hG _) P)
            ∂(μ (stateSeq T X₀ η n ω) : Measure (Proj1 E)) :=
          integral_nonneg fun P ↦ (hF_bounds m _).1
        rw [abs_of_nonneg h0]
        let gω : Proj1 E →ᵇ ℝ := (F m).compContinuous
          ⟨fun P ↦ (P_ref ω, projAct (cocycleOp G η n ω) (wordOp_injective hG _) P),
            continuous_const.prodMk (continuous_projAct _ _)⟩
        calc ∫ P, gω P ∂(μ (stateSeq T X₀ η n ω) : Measure (Proj1 E))
            ≤ ∫ _P, (1 : ℝ) ∂(μ (stateSeq T X₀ η n ω) : Measure (Proj1 E)) :=
              integral_mono (gω.integrable _) (integrable_const 1) fun P ↦ (hF_bounds m _).2
          _ = 1 := by simp)
      hae_lim_n
    simp_rw [hconst_int] at hdom
    exact tendsto_nhds_unique hdom tendsto_const_nhds
  -- Take `m → ∞` on both sides by Dominated Convergence
  let E_bad : Set Ω := { ω | (P_lim ω).1 ∘L (P_ref ω).1 = 0 }
  have hE_bad_meas : MeasurableSet E_bad := by
    have hcont : Continuous (fun p : Proj1 E × Proj1 E ↦ ‖p.2.1 ∘L p.1.1‖) :=
      ((compL ℝ E E E).continuous₂.comp₂ (continuous_subtype_val.comp continuous_snd)
        (continuous_subtype_val.comp continuous_fst)).norm
    have hEq : E_bad = (fun ω ↦ ‖(P_lim ω).1 ∘L (P_ref ω).1‖) ⁻¹' {0} := by
      ext ω; simp [E_bad]
    rw [hEq]
    exact (hcont.measurable.comp ((hPref.mono (ℱ.le 0) le_rfl).prodMk hPlim_meas))
      (measurableSet_singleton 0)
  have hLHS_lim : Tendsto (fun m : ℕ ↦ ∫ ω, F m (P_ref ω, P_lim ω) ∂ℙ)
      atTop (𝓝 (ℙ.real E_bad)) := by
    have hdom := tendsto_integral_of_dominated_convergence (μ := ℙ) (fun _ ↦ (1 : ℝ))
      (fun m ↦ ((F m).continuous.measurable.comp
        ((hPref.mono (ℱ.le 0) le_rfl).prodMk hPlim_meas)).aestronglyMeasurable)
      (integrable_const 1)
      (fun m ↦ Eventually.of_forall fun ω ↦ by
        dsimp only [Function.comp_apply]
        rw [Real.norm_eq_abs, abs_of_nonneg (hF_bounds m _).1]; exact (hF_bounds m _).2)
      (Eventually.of_forall fun ω ↦ hF_lim (P_ref ω, P_lim ω))
    have hind : ∫ ω, (if (P_lim ω).1 ∘L (P_ref ω).1 = 0 then (1 : ℝ) else 0) ∂ℙ = ℙ.real E_bad := by
      have heq : (fun ω ↦ if (P_lim ω).1 ∘L (P_ref ω).1 = 0 then (1 : ℝ) else 0) =
          E_bad.indicator (fun _ ↦ (1 : ℝ)) := by
        ext ω; by_cases hω : (P_lim ω).1 ∘L (P_ref ω).1 = 0 <;> simp [E_bad, hω]
      rw [heq, integral_indicator hE_bad_meas, setIntegral_const, smul_eq_mul, mul_one]
    rwa [hind] at hdom
  have hRHS_lim : Tendsto (fun m : ℕ ↦ ∫ ω, projMartEvalPair T G hG μ X₀ η P_ref (F m) 0 ω ∂ℙ)
      atTop (𝓝 0) := by
    have hpt0 : ∀ ω : Ω, Tendsto (fun m : ℕ ↦ projMartEvalPair T G hG μ X₀ η P_ref (F m) 0 ω)
        atTop (𝓝 0) := by
      intro ω
      have hev0 : ∀ m, projMartEvalPair T G hG μ X₀ η P_ref (F m) 0 ω =
          ∫ P, F m (P_ref ω, P) ∂(μ (X₀ ω) : Measure (Proj1 E)) := fun m ↦ by
        rw [projMartEvalPair_def, stateSeq_zero]
        refine integral_congr_ae (Eventually.of_forall fun P ↦ ?_)
        dsimp only [cocycleOp_def]
        have h0 : wordOp G (prefixWord η 0 ω) = ContinuousLinearMap.id ℝ E := cocycleOp_zero G η ω
        have hid : Function.Injective (ContinuousLinearMap.id ℝ E) := fun _ _ h ↦ h
        rw [projAct_congr h0 (wordOp_injective hG _) hid P, projAct_id]
        rfl
      simp_rw [hev0]
      let H_ref : Submodule ℝ E := (LinearMap.range (P_ref ω).1.toLinearMap)ᗮ
      have hH_ne_top : H_ref ≠ ⊤ := fun htop ↦ by
        rcases (P_ref ω).2 with ⟨u, hu, hPu⟩
        have hu_range : u ∈ LinearMap.range (P_ref ω).1.toLinearMap :=
          ⟨u, by change (P_ref ω).1 u = u; rw [hPu, rankOne_apply, real_inner_self_eq_norm_sq,
            hu, one_pow, one_smul]⟩
        have hu_orth : u ∈ H_ref := by rw [htop]; trivial
        have h0 := hu_orth u hu_range
        rw [real_inner_self_eq_norm_sq, hu, one_pow] at h0
        exact one_ne_zero h0
      have hnull := hμ_null H_ref hH_ne_top (X₀ ω)
      have hae0 : ∀ᵐ P ∂(μ (X₀ ω) : Measure (Proj1 E)),
          Tendsto (fun m : ℕ ↦ F m (P_ref ω, P)) atTop (𝓝 0) := by
        filter_upwards [compl_mem_ae_iff.mpr hnull] with P hP
        have hne : P.1 ∘L (P_ref ω).1 ≠ 0 := by
          intro h0
          apply hP
          rcases P.2 with ⟨v, hv, hPv⟩
          rcases (P_ref ω).2 with ⟨u, hu, hPu⟩
          have hvu : ⟪v, u⟫_ℝ = 0 := by
            have hx : (P.1 ∘L (P_ref ω).1) u = 0 := congrArg (fun A : E →L[ℝ] E ↦ A u) h0
            rw [ContinuousLinearMap.comp_apply, hPu, rankOne_apply, real_inner_self_eq_norm_sq,
              hu, one_pow, one_smul, hPv, rankOne_apply, smul_eq_zero] at hx
            exact hx.resolve_right (fun hv0 ↦ by simp [hv0] at hv)
          intro x
          rw [hPv, rankOne_apply]
          intro y hy
          rcases hy with ⟨z, rfl⟩
          change ⟪(P_ref ω).1 z, ⟪v, x⟫_ℝ • v⟫_ℝ = 0
          rw [hPu, rankOne_apply, inner_smul_left, inner_smul_right, RCLike.conj_to_real,
            show ⟪u, v⟫_ℝ = 0 by rw [real_inner_comm]; exact hvu, mul_zero, mul_zero]
        simpa [hne] using hF_lim (P_ref ω, P)
      simpa using tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
        (fun m ↦ ((F m).continuous.measurable.comp
          (measurable_const.prodMk measurable_id)).aestronglyMeasurable)
        (integrable_const 1)
        (fun m ↦ Eventually.of_forall fun P ↦ by
          dsimp only [Function.comp_apply, id_eq]
          rw [Real.norm_eq_abs, abs_of_nonneg (hF_bounds m _).1]; exact (hF_bounds m _).2)
        hae0
    simpa using tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
      (fun m ↦ ((measurable_projMartEvalPair hT hG hμ_lip hX₀ hη hPref (F m) 0).mono
        (ℱ.le 0) le_rfl).aestronglyMeasurable)
      (integrable_const 1)
      (fun m ↦ Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, projMartEvalPair_def]
        have h0 : 0 ≤ ∫ P, F m (P_ref ω, projAct (cocycleOp G η 0 ω) (wordOp_injective hG _) P)
            ∂(μ (stateSeq T X₀ η 0 ω) : Measure (Proj1 E)) :=
          integral_nonneg fun P ↦ (hF_bounds m _).1
        rw [abs_of_nonneg h0]
        let gω : Proj1 E →ᵇ ℝ := (F m).compContinuous
          ⟨fun P ↦ (P_ref ω, projAct (cocycleOp G η 0 ω) (wordOp_injective hG _) P),
            continuous_const.prodMk (continuous_projAct _ _)⟩
        calc ∫ P, gω P ∂(μ (stateSeq T X₀ η 0 ω) : Measure (Proj1 E))
            ≤ ∫ _P, (1 : ℝ) ∂(μ (stateSeq T X₀ η 0 ω) : Measure (Proj1 E)) :=
              integral_mono (gω.integrable _) (integrable_const 1) fun P ↦ (hF_bounds m _).2
          _ = 1 := by simp)
      (Eventually.of_forall hpt0)
  simp_rw [hEq_m] at hLHS_lim
  have hreal0 : ℙ.real E_bad = 0 := tendsto_nhds_unique hLHS_lim hRHS_lim
  have hmeas0 : ℙ E_bad = 0 := (measureReal_eq_zero_iff (measure_ne_top ℙ E_bad)).mp hreal0
  exact ae_iff.mpr (by simpa [E_bad] using hmeas0)

end ProjMartingaleConvergence

end Dynamics
