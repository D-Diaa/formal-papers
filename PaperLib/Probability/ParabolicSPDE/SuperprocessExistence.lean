module

public import PaperLib.Probability.ParabolicSPDE.PathMartingale
import PaperLib.Probability.ParabolicSPDE.LimitMartingale
import PaperLib.Probability.ParabolicSPDE.LimitQuadVar

/-!
# Existence of Random-Environment Super-Brownian Motion Solutions

This module completes the existence half of the Mytnik–Xiong martingale problem
(`ProbabilityTheory.mytnikXiong_superprocess_martingaleProblem`) under standard Lean axioms:

1. **Gaussian-combination linear martingale identity** (`pastCylinder_martingale_gauss`): comparing
   `superprocessTestMartingale` against `pathApproxMart` via pointwise domination by `pathMassDom`,
   then passing `ε → 0⁺` in `exists_approxMart_sub_bound`.
2. **Dominated-convergence extension** (`pastCylinder_martingale_tendsto_of_seq`): lifting linear
   past-cylinder orthogonality from rational Gaussian combinations to compactly supported
   `IsBoundedC2` functions (via `exists_gaussianComb_approx_c2_compact`) and then to all
   `IsBoundedC2` functions (via `isBoundedC2_mul_one_sub_radialCutoff`).
3. **Quadratic-variation delegation and existence assembly**
   (`exists_isSuperprocessMartingaleSolution_proof`): combining `exists_covariance_modes`,
   `exists_pathSpace_weak_limit`, `PathMeasure`, `PathMartingale`,
   `martingale_of_forall_pastCylinder_integral_eq_zero` for the linear `M^f` martingale half, and
   `PaperLib.ProbabilityTheory.martingale_superprocessQuadVar_of_isChainWeakLimit` from
   `PaperLib.Probability.ParabolicSPDE.LimitQuadVar` for the compensated `(M^f)^2 - Q^f`
   martingale half to produce a nontrivial filtered probability space carrying an
   `IsSuperprocessMartingaleSolution`.
-/

public section

open MeasureTheory Set Filter Topology InnerProductSpace Laplacian TauCeti
open scoped NNReal ENNReal RealInnerProductSpace

namespace ProbabilityTheory

/-! ### 1. Elementary Estimates and Time-Integral Helpers -/

section Helpers

private lemma eq_zero_of_abs_le_mul_eps {x C : ℝ} (hC : 0 ≤ C)
    (h : ∀ ε > 0, ε ≤ 1 → |x| ≤ C * ε) : x = 0 := by
  by_contra hx
  have hpos : 0 < |x| := abs_pos.mpr hx
  have hC1 : (0 : ℝ) < C + 1 := by linarith
  set ε : ℝ := min 1 (|x| / (2 * (C + 1)))
  have hε_pos : 0 < ε := lt_min zero_lt_one (by positivity)
  have h1 := h ε hε_pos (min_le_left _ _)
  have h2 : C * ε ≤ |x| / 2 := by
    calc C * ε ≤ C * (|x| / (2 * (C + 1))) := mul_le_mul_of_nonneg_left (min_le_right _ _) hC
      _ ≤ (C + 1) * (|x| / (2 * (C + 1))) :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = |x| / 2 := by field_simp [hC1.ne']
  linarith

private lemma abs_le_one_add_pow_four (x : ℝ) : |x| ≤ 1 + x ^ 4 := by
  have hsq : x ^ 2 ≤ 1 + x ^ 4 := by nlinarith [sq_nonneg (x ^ 2 - 1)]
  nlinarith [sq_nonneg (|x| - 1), sq_abs x]

private lemma one_le_pathMassDom {d : ℕ} (u : ℝ≥0) (ω : PathSpace d) :
    1 ≤ pathMassDom u ω := by
  change 1 ≤ 1 + (evalTest .constOne u ω) ^ 4 + (evalTest .constOne 0 ω) ^ 4 +
    ∫ s in Set.Ioc (0 : ℝ≥0) u, (evalTest .constOne s ω) ^ 4 ∂nnvolume
  have hI : 0 ≤ ∫ s in Set.Ioc (0 : ℝ≥0) u, (evalTest .constOne s ω) ^ 4 ∂nnvolume :=
    integral_nonneg fun _ ↦ by positivity
  linarith [show 0 ≤ (evalTest .constOne u ω) ^ 4 by positivity,
    show 0 ≤ (evalTest .constOne 0 ω) ^ 4 by positivity]

private lemma integral_Ioc_pow_four_le_pathMassDom {d : ℕ} (u : ℝ≥0) (ω : PathSpace d) :
    ∫ s in Set.Ioc (0 : ℝ≥0) u, (evalTest .constOne s ω) ^ 4 ∂nnvolume ≤ pathMassDom u ω := by
  change ∫ s in Set.Ioc (0 : ℝ≥0) u, (evalTest .constOne s ω) ^ 4 ∂nnvolume ≤
    1 + (evalTest .constOne u ω) ^ 4 + (evalTest .constOne 0 ω) ^ 4 +
      ∫ s in Set.Ioc (0 : ℝ≥0) u, (evalTest .constOne s ω) ^ 4 ∂nnvolume
  linarith [show 0 ≤ (evalTest .constOne u ω) ^ 4 by positivity,
    show 0 ≤ (evalTest .constOne 0 ω) ^ 4 by positivity]

private lemma integral_Ioc_one_add_pow_four_le_pathMassDom {d : ℕ} (u : ℝ≥0) {ω : PathSpace d}
    (hcont : Continuous (fun r : ℝ≥0 ↦ evalTest .constOne r ω)) :
    ∫ r in Set.Ioc (0 : ℝ≥0) u, (1 + (evalTest .constOne r ω) ^ 4) ∂nnvolume ≤
      ((u : ℝ) + 1) * pathMassDom u ω := by
  have hfin : IsFiniteMeasure (nnvolume.restrict (Set.Ioc (0 : ℝ≥0) u)) :=
    ⟨by rw [Measure.restrict_apply_univ, TauCeti.nnvolume_Ioc]; exact ENNReal.coe_lt_top⟩
  have h4 : IntegrableOn (fun r : ℝ≥0 ↦ (evalTest .constOne r ω) ^ 4) (Set.Ioc 0 u) nnvolume :=
    ((hcont.pow 4).continuousOn.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
  rw [integral_add (integrable_const (1 : ℝ)) h4.integrable, setIntegral_const, smul_eq_mul,
    Measure.real_def, TauCeti.nnvolume_Ioc, ENNReal.coe_toReal, mul_one, tsub_zero]
  have h1 := mul_le_mul_of_nonneg_left (one_le_pathMassDom u ω) (NNReal.coe_nonneg u)
  linarith [integral_Ioc_pow_four_le_pathMassDom u ω]

private lemma integral_Ioc_abs_evalTest_le_pathMassDom {d : ℕ} (u : ℝ≥0) {ω : PathSpace d}
    (hcont : Continuous (fun r : ℝ≥0 ↦ evalTest .constOne r ω)) :
    ∫ r in Set.Ioc (0 : ℝ≥0) u, |evalTest .constOne r ω| ∂nnvolume ≤
      ((u : ℝ) + 1) * pathMassDom u ω := by
  have hfin : IsFiniteMeasure (nnvolume.restrict (Set.Ioc (0 : ℝ≥0) u)) :=
    ⟨by rw [Measure.restrict_apply_univ, TauCeti.nnvolume_Ioc]; exact ENNReal.coe_lt_top⟩
  have habs : IntegrableOn (fun r : ℝ≥0 ↦ |evalTest .constOne r ω|) (Set.Ioc 0 u) nnvolume :=
    (hcont.abs.continuousOn.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
  have h4 : IntegrableOn (fun r : ℝ≥0 ↦ 1 + (evalTest .constOne r ω) ^ 4)
      (Set.Ioc 0 u) nnvolume :=
    (integrable_const (1 : ℝ)).add
      (((hcont.pow 4).continuousOn.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self).integrable
  exact (integral_mono habs.integrable h4.integrable fun r ↦
    abs_le_one_add_pow_four _).trans (integral_Ioc_one_add_pow_four_le_pathMassDom u hcont)

private lemma integrableOn_measurePairing_Ioc {d : ℕ} (u : ℝ≥0) {ω : PathSpace d}
    (hcont : Continuous (fun r : ℝ≥0 ↦ evalTest .constOne r ω))
    {h : EuclideanSpace ℝ (Fin d) → ℝ} (hh_meas : Measurable h)
    {M : ℝ} (hM_nn : 0 ≤ M) (hM : ∀ x, |h x| ≤ M) :
    IntegrableOn (fun r : ℝ≥0 ↦ measurePairing h (pathMeasure r ω))
      (Set.Ioc 0 u) nnvolume := by
  have habs : IntegrableOn (fun r : ℝ≥0 ↦ |evalTest .constOne r ω|) (Set.Ioc 0 u) nnvolume :=
    (hcont.abs.continuousOn.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
  have hm_mk : @Measurable ℝ≥0 (ℝ≥0 × PathSpace d) inferInstance (mProd d u)
      (fun r ↦ (r, ω)) :=
    @Measurable.prodMk ℝ≥0 inferInstance ℝ≥0 (PathSpace d) inferInstance (pathFiltration d u)
      _ _ measurable_id (@measurable_const _ _ _ inferInstance _)
  have hm : Measurable (fun r : ℝ≥0 ↦ measurePairing h (pathMeasure (min r u) ω)) :=
    (stronglyMeasurable_measurePairing_min_prod u hh_meas).measurable.comp hm_mk
  have hcongr : Set.EqOn (fun r : ℝ≥0 ↦ measurePairing h (pathMeasure (min r u) ω))
      (fun r : ℝ≥0 ↦ measurePairing h (pathMeasure r ω)) (Set.Ioc 0 u) :=
    fun r hr ↦ by dsimp only; rw [min_eq_left hr.2]
  refine (habs.const_mul M).mono'
    (hm.aestronglyMeasurable.congr (ae_restrict_of_forall_mem measurableSet_Ioc hcongr))
    (ae_restrict_of_forall_mem measurableSet_Ioc fun r _ ↦ ?_)
  rw [Real.norm_eq_abs]
  exact measurePairing_pathMeasure_abs_le r ω hM_nn hM

end Helpers

/-! ### 2. Past-Cylinder Linear Martingale Identity for Rational Gaussian Combinations -/

section GaussianCombMartingale

private lemma abs_superprocessTestMartingale_sub_approx_le {d : ℕ}
    (l : List (GaussianAtom d)) (c_Δ : TestFnCode d) {ε : ℝ} (hε : 0 < ε)
    (hΔ : ∀ x, |Δ (testFnEval (.gauss l)) x - testFnEval c_Δ x| ≤ ε)
    (u : ℝ≥0) {ω : PathSpace d}
    (hgood : ∀ r : ℝ≥0, IsGoodAt r ω)
    (hcont : ∀ c : TestFnCode d, Continuous (fun r : ℝ≥0 ↦ evalTest c r ω))
    (hA_eq : pathApproxMart (.gauss l) c_Δ u ω =
      evalTest (.gauss l) u ω - evalTest (.gauss l) 0 ω -
        ∫ r in Set.Ioc (0 : ℝ≥0) u, evalTest c_Δ r ω ∂nnvolume) :
    |superprocessTestMartingale pathMeasure (testFnEval (.gauss l)) u ω -
        pathApproxMart (.gauss l) c_Δ u ω| ≤
      ε * ∫ r in Set.Ioc (0 : ℝ≥0) u, |evalTest .constOne r ω| ∂nnvolume := by
  have hf := isBoundedC2_testFnEval (.gauss l)
  obtain ⟨M_Δ, hMΔ⟩ := hf.2.2.2
  have hMΔ_nn : 0 ≤ M_Δ := (abs_nonneg _).trans (hMΔ 0)
  have hI1 : IntegrableOn (fun r : ℝ≥0 ↦
      measurePairing (Δ (testFnEval (.gauss l))) (pathMeasure r ω)) (Set.Ioc 0 u) nnvolume :=
    integrableOn_measurePairing_Ioc u (hcont .constOne) hf.1.continuous_laplacian.measurable
      hMΔ_nn hMΔ
  have hI2 : IntegrableOn (fun r : ℝ≥0 ↦ evalTest c_Δ r ω) (Set.Ioc 0 u) nnvolume :=
    ((hcont c_Δ).continuousOn.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
  have habs : IntegrableOn (fun r : ℝ≥0 ↦ |evalTest .constOne r ω|) (Set.Ioc 0 u) nnvolume :=
    ((hcont .constOne).abs.continuousOn.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
  have hdiff : superprocessTestMartingale pathMeasure (testFnEval (.gauss l)) u ω -
      pathApproxMart (.gauss l) c_Δ u ω =
      ∫ r in Set.Ioc (0 : ℝ≥0) u,
        (evalTest c_Δ r ω - measurePairing (Δ (testFnEval (.gauss l))) (pathMeasure r ω))
        ∂nnvolume := by
    rw [superprocessTestMartingale_def, hA_eq,
      (hgood u).measurePairing_testFnEval_pathMeasure (.gauss l),
      (hgood 0).measurePairing_testFnEval_pathMeasure (.gauss l),
      integral_sub hI2.integrable hI1.integrable]
    ring
  rw [hdiff]
  have hpw : ∀ r : ℝ≥0,
      |evalTest c_Δ r ω - measurePairing (Δ (testFnEval (.gauss l))) (pathMeasure r ω)| ≤
        ε * |evalTest .constOne r ω| := fun r ↦ by
    have : IsFiniteMeasure (pathMeasure r ω) := isFiniteMeasure_pathMeasure r ω
    rw [← (hgood r).measurePairing_testFnEval_pathMeasure c_Δ]
    obtain ⟨M_c, hMc⟩ := (isBoundedC2_testFnEval c_Δ).2.1
    have hint1 : Integrable (testFnEval c_Δ) (pathMeasure r ω) :=
      Integrable.of_bound (isBoundedC2_testFnEval c_Δ).continuous.aestronglyMeasurable M_c
        (ae_of_all _ fun x ↦ by rw [Real.norm_eq_abs]; exact hMc x)
    have hint2 : Integrable (Δ (testFnEval (.gauss l))) (pathMeasure r ω) :=
      Integrable.of_bound hf.1.continuous_laplacian.aestronglyMeasurable M_Δ
        (ae_of_all _ fun x ↦ by rw [Real.norm_eq_abs]; exact hMΔ x)
    rw [measurePairing_apply, measurePairing_apply, ← integral_sub hint1 hint2,
      ← measurePairing_apply]
    exact measurePairing_pathMeasure_abs_le r ω hε.le fun x ↦ by
      rw [abs_sub_comm]; exact hΔ x
  calc |∫ r in Set.Ioc (0 : ℝ≥0) u,
        (evalTest c_Δ r ω - measurePairing (Δ (testFnEval (.gauss l))) (pathMeasure r ω))
        ∂nnvolume|
      ≤ ∫ r in Set.Ioc (0 : ℝ≥0) u,
        |evalTest c_Δ r ω - measurePairing (Δ (testFnEval (.gauss l))) (pathMeasure r ω)|
        ∂nnvolume := abs_integral_le_integral_abs
    _ ≤ ∫ r in Set.Ioc (0 : ℝ≥0) u, ε * |evalTest .constOne r ω| ∂nnvolume :=
        integral_mono (hI2.sub hI1).abs (habs.const_mul ε) hpw
    _ = ε * ∫ r in Set.Ioc (0 : ℝ≥0) u, |evalTest .constOne r ω| ∂nnvolume :=
        integral_const_mul ε _

private lemma pastCylinder_martingale_gauss {d : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsFiniteMeasure μ]
    {C_g : ℝ} {h : ℕ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hsum : ∀ N x, ∑ k ∈ Finset.range N, (h k x) ^ 2 ≤ C_g)
    (htrunc : ∀ N x y, |∑ k ∈ Finset.range N, h k x * h k y| ≤ C_g)
    {P : Measure (PathSpace d)} {φ : ℕ → ℕ}
    (hlim : IsChainWeakLimit μ C_g h P φ)
    (l : List (GaussianAtom d)) {s t : ℝ≥0} (hst : s ≤ t) (Φ : PastCylinder d s) :
    ∫ ω, Φ.eval ω * (superprocessTestMartingale pathMeasure (testFnEval (.gauss l)) t ω -
      superprocessTestMartingale pathMeasure (testFnEval (.gauss l)) s ω) ∂P = 0 := by
  have : IsProbabilityMeasure P := hlim.1
  have hf := isBoundedC2_testFnEval (.gauss l)
  obtain ⟨C_lim, hClim_nn, hClim⟩ :=
    exists_approxMart_sub_bound μ hsum htrunc hlim (.gauss l) hst
  have hdom_t := integrable_pathMassDom hsum htrunc hlim t
  have hdom_s := integrable_pathMassDom hsum htrunc hlim s
  set It := ∫ ω, pathMassDom t ω ∂P
  set Is := ∫ ω, pathMassDom s ω ∂P
  have hIt_nn : 0 ≤ It := integral_nonneg fun ω ↦ pathMassDom_nonneg t ω
  have hIs_nn : 0 ≤ Is := integral_nonneg fun ω ↦ pathMassDom_nonneg s ω
  set C_tot : ℝ := C_lim * ‖Φ.ψ‖ + ‖Φ.ψ‖ * (((t : ℝ) + 1) * It + ((s : ℝ) + 1) * Is)
  refine eq_zero_of_abs_le_mul_eps (C := C_tot) (by positivity) fun ε hε _hε1 ↦ ?_
  obtain ⟨l_Δ, hl_Δ⟩ := exists_gaussianComb_approx_c0 hf.1.continuous_laplacian
    (tendsto_zero_at_infinity_laplacian_testFnEval (.gauss l)) hε
  set c_Δ : TestFnCode d := .gauss l_Δ
  have hΔ : ∀ x, |Δ (testFnEval (.gauss l)) x - testFnEval c_Δ x| ≤ ε := fun x ↦ by
    rw [testFnEval_gauss, abs_sub_comm]; exact hl_Δ x
  set M := superprocessTestMartingale pathMeasure (testFnEval (.gauss l))
  set A := pathApproxMart (.gauss l) c_Δ
  have hM_int : ∀ u, Integrable (M u) P := fun u ↦
    (memLp_superprocessTestMartingale hsum htrunc hlim hf u).integrable one_le_two
  have herr_ae : ∀ u : ℝ≥0, ∀ᵐ ω ∂P,
      |M u ω - A u ω| ≤ ε * ((u : ℝ) + 1) * pathMassDom u ω := fun u ↦ by
    filter_upwards [ae_isGoodAt hsum htrunc hlim, ae_continuous_evalTest hlim,
      ae_pathApproxMart_eq_nnvolume hlim (.gauss l) c_Δ u] with ω hgood hcont hA_eq
    calc |M u ω - A u ω|
        ≤ ε * ∫ r in Set.Ioc (0 : ℝ≥0) u, |evalTest .constOne r ω| ∂nnvolume :=
          abs_superprocessTestMartingale_sub_approx_le l c_Δ hε hΔ u hgood hcont hA_eq
      _ ≤ ε * (((u : ℝ) + 1) * pathMassDom u ω) :=
          mul_le_mul_of_nonneg_left
            (integral_Ioc_abs_evalTest_le_pathMassDom u (hcont .constOne)) hε.le
      _ = ε * ((u : ℝ) + 1) * pathMassDom u ω := by ring
  have hA_int : ∀ u, Integrable (A u) P := fun u ↦ by
    have hdiff_int : Integrable (fun ω ↦ M u ω - A u ω) P :=
      ((integrable_pathMassDom hsum htrunc hlim u).const_mul (ε * ((u : ℝ) + 1))).mono'
        ((hM_int u).aestronglyMeasurable.sub
          (continuous_pathApproxMart (.gauss l) c_Δ u).aestronglyMeasurable)
        ((herr_ae u).mono fun ω hω ↦ by rwa [Real.norm_eq_abs])
    have heq : A u = fun ω ↦ M u ω - (M u ω - A u ω) := by ext ω; ring
    rw [heq]; exact (hM_int u).sub hdiff_int
  have hΦ_M : Integrable (fun ω ↦ Φ.eval ω * (M t ω - M s ω)) P :=
    ((hM_int t).sub (hM_int s)).bdd_mul Φ.continuous.aestronglyMeasurable
      (ae_of_all _ fun ω ↦ by rw [Real.norm_eq_abs]; exact Φ.abs_le ω)
  have hΦ_A : Integrable (fun ω ↦ Φ.eval ω * (A t ω - A s ω)) P :=
    ((hA_int t).sub (hA_int s)).bdd_mul Φ.continuous.aestronglyMeasurable
      (ae_of_all _ fun ω ↦ by rw [Real.norm_eq_abs]; exact Φ.abs_le ω)
  have hdiff_bd : |∫ ω, Φ.eval ω * (M t ω - M s ω) ∂P -
      ∫ ω, Φ.eval ω * (A t ω - A s ω) ∂P| ≤
      ‖Φ.ψ‖ * (((t : ℝ) + 1) * It + ((s : ℝ) + 1) * Is) * ε := by
    rw [← integral_sub hΦ_M hΦ_A]
    have hdom_all : Integrable (fun ω ↦
        (‖Φ.ψ‖ * ε) * (((t : ℝ) + 1) * pathMassDom t ω + ((s : ℝ) + 1) * pathMassDom s ω)) P :=
      ((hdom_t.const_mul ((t : ℝ) + 1)).add (hdom_s.const_mul ((s : ℝ) + 1))).const_mul
        (‖Φ.ψ‖ * ε)
    have hae_le : (fun ω ↦ |Φ.eval ω * (M t ω - M s ω) - Φ.eval ω * (A t ω - A s ω)|) ≤ᵐ[P]
        fun ω ↦ (‖Φ.ψ‖ * ε) *
          (((t : ℝ) + 1) * pathMassDom t ω + ((s : ℝ) + 1) * pathMassDom s ω) := by
      filter_upwards [herr_ae t, herr_ae s] with ω ht_e hs_e
      have hrew : Φ.eval ω * (M t ω - M s ω) - Φ.eval ω * (A t ω - A s ω) =
          Φ.eval ω * ((M t ω - A t ω) - (M s ω - A s ω)) := by ring
      rw [hrew, abs_mul]
      calc |Φ.eval ω| * |(M t ω - A t ω) - (M s ω - A s ω)|
          ≤ ‖Φ.ψ‖ * (|M t ω - A t ω| + |M s ω - A s ω|) :=
            mul_le_mul (Φ.abs_le ω) (abs_sub _ _) (abs_nonneg _) (norm_nonneg _)
        _ ≤ ‖Φ.ψ‖ * (ε * ((t : ℝ) + 1) * pathMassDom t ω +
              ε * ((s : ℝ) + 1) * pathMassDom s ω) :=
            mul_le_mul_of_nonneg_left (add_le_add ht_e hs_e) (norm_nonneg _)
        _ = (‖Φ.ψ‖ * ε) *
              (((t : ℝ) + 1) * pathMassDom t ω + ((s : ℝ) + 1) * pathMassDom s ω) := by ring
    calc |∫ ω, (Φ.eval ω * (M t ω - M s ω) - Φ.eval ω * (A t ω - A s ω)) ∂P|
        ≤ ∫ ω, |Φ.eval ω * (M t ω - M s ω) - Φ.eval ω * (A t ω - A s ω)| ∂P :=
          abs_integral_le_integral_abs
      _ ≤ ∫ ω, (‖Φ.ψ‖ * ε) *
            (((t : ℝ) + 1) * pathMassDom t ω + ((s : ℝ) + 1) * pathMassDom s ω) ∂P :=
          integral_mono_ae (hΦ_M.sub hΦ_A).abs hdom_all hae_le
      _ = ‖Φ.ψ‖ * (((t : ℝ) + 1) * It + ((s : ℝ) + 1) * Is) * ε := by
          rw [integral_const_mul,
            integral_add (hdom_t.const_mul _) (hdom_s.const_mul _),
            integral_const_mul, integral_const_mul]
          ring
  have hlim_bd := hClim Φ c_Δ hε hΔ
  have htri : |∫ ω, Φ.eval ω * (M t ω - M s ω) ∂P| ≤
      |∫ ω, Φ.eval ω * (A t ω - A s ω) ∂P| +
      |∫ ω, Φ.eval ω * (M t ω - M s ω) ∂P - ∫ ω, Φ.eval ω * (A t ω - A s ω) ∂P| := by
    linarith [abs_sub_le (∫ ω, Φ.eval ω * (M t ω - M s ω) ∂P)
      (∫ ω, Φ.eval ω * (A t ω - A s ω) ∂P) 0,
      show |∫ ω, Φ.eval ω * (A t ω - A s ω) ∂P - 0| =
        |∫ ω, Φ.eval ω * (A t ω - A s ω) ∂P| by simp,
      show |∫ ω, Φ.eval ω * (M t ω - M s ω) ∂P - 0| =
        |∫ ω, Φ.eval ω * (M t ω - M s ω) ∂P| by simp]
  calc |∫ ω, Φ.eval ω * (M t ω - M s ω) ∂P|
      ≤ C_lim * ‖Φ.ψ‖ * ε + ‖Φ.ψ‖ * (((t : ℝ) + 1) * It + ((s : ℝ) + 1) * Is) * ε := by
        linarith
    _ = C_tot * ε := by dsimp only [C_tot]; ring

end GaussianCombMartingale

/-! ### 3. Dominated-Convergence Extension to All `IsBoundedC2` Test Functions -/

section ExtensionToBoundedC2

private lemma tendsto_measurePairing_of_seq {d : ℕ}
    (ν : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure ν]
    {F : ℕ → EuclideanSpace ℝ (Fin d) → ℝ} {F_lim : EuclideanSpace ℝ (Fin d) → ℝ}
    (hF_meas : ∀ k, Measurable (F k))
    {M : ℝ} (hM : ∀ k x, |F k x| ≤ M)
    (hlim : ∀ x, Tendsto (fun k ↦ F k x) atTop (𝓝 (F_lim x))) :
    Tendsto (fun k ↦ measurePairing (F k) ν) atTop (𝓝 (measurePairing F_lim ν)) := by
  simp_rw [measurePairing_apply]
  exact tendsto_integral_of_dominated_convergence (fun _ ↦ M)
    (fun k ↦ (hF_meas k).aestronglyMeasurable) (integrable_const M)
    (fun k ↦ ae_of_all _ fun x ↦ by rw [Real.norm_eq_abs]; exact hM k x) (ae_of_all _ hlim)

private lemma pastCylinder_martingale_tendsto_of_seq {d : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsFiniteMeasure μ]
    {C_g : ℝ} {h : ℕ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hsum : ∀ N x, ∑ k ∈ Finset.range N, (h k x) ^ 2 ≤ C_g)
    (htrunc : ∀ N x y, |∑ k ∈ Finset.range N, h k x * h k y| ≤ C_g)
    {P : Measure (PathSpace d)} {φ : ℕ → ℕ}
    (hlim : IsChainWeakLimit μ C_g h P φ)
    {f_k : ℕ → EuclideanSpace ℝ (Fin d) → ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hfk : ∀ k, IsBoundedC2 (f_k k))
    {M₀ M₂ : ℝ} (hM₀_nn : 0 ≤ M₀) (hM₂_nn : 0 ≤ M₂)
    (hM₀ : ∀ k x, |f_k k x| ≤ M₀) (hM₂ : ∀ k x, |Δ (f_k k) x| ≤ M₂)
    (hlim_f : ∀ x, Tendsto (fun k ↦ f_k k x) atTop (𝓝 (f x)))
    (hlim_Δ : ∀ x, Tendsto (fun k ↦ Δ (f_k k) x) atTop (𝓝 (Δ f x)))
    (hM_zero : ∀ k {s t : ℝ≥0}, s ≤ t → ∀ Φ : PastCylinder d s,
      ∫ ω, Φ.eval ω * (superprocessTestMartingale pathMeasure (f_k k) t ω -
        superprocessTestMartingale pathMeasure (f_k k) s ω) ∂P = 0)
    {s t : ℝ≥0} (hst : s ≤ t) (Φ : PastCylinder d s) :
    ∫ ω, Φ.eval ω * (superprocessTestMartingale pathMeasure f t ω -
      superprocessTestMartingale pathMeasure f s ω) ∂P = 0 := by
  have : IsProbabilityMeasure P := hlim.1
  have hM_pw : ∀ (u : ℝ≥0) {ω : PathSpace d},
      Continuous (fun r : ℝ≥0 ↦ evalTest .constOne r ω) →
      Tendsto (fun k ↦ superprocessTestMartingale pathMeasure (f_k k) u ω) atTop
        (𝓝 (superprocessTestMartingale pathMeasure f u ω)) := fun u {ω} hcont ↦ by
    simp_rw [superprocessTestMartingale_def]
    have h1 : Tendsto (fun k ↦ measurePairing (f_k k) (pathMeasure u ω)) atTop
        (𝓝 (measurePairing f (pathMeasure u ω))) :=
      have : IsFiniteMeasure (pathMeasure u ω) := isFiniteMeasure_pathMeasure u ω
      tendsto_measurePairing_of_seq (pathMeasure u ω)
        (fun k ↦ (hfk k).continuous.measurable) hM₀ hlim_f
    have h2 : Tendsto (fun k ↦ measurePairing (f_k k) (pathMeasure 0 ω)) atTop
        (𝓝 (measurePairing f (pathMeasure 0 ω))) :=
      have : IsFiniteMeasure (pathMeasure 0 ω) := isFiniteMeasure_pathMeasure 0 ω
      tendsto_measurePairing_of_seq (pathMeasure 0 ω)
        (fun k ↦ (hfk k).continuous.measurable) hM₀ hlim_f
    have h3 : Tendsto (fun k ↦
        ∫ r in Set.Ioc (0 : ℝ≥0) u, measurePairing (Δ (f_k k)) (pathMeasure r ω) ∂nnvolume) atTop
        (𝓝 (∫ r in Set.Ioc (0 : ℝ≥0) u, measurePairing (Δ f) (pathMeasure r ω) ∂nnvolume)) := by
      have habs : IntegrableOn (fun r : ℝ≥0 ↦ |evalTest .constOne r ω|) (Set.Ioc 0 u) nnvolume :=
        (hcont.abs.continuousOn.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
      refine tendsto_integral_of_dominated_convergence
        (fun r ↦ M₂ * |evalTest .constOne r ω|)
        (fun k ↦ (integrableOn_measurePairing_Ioc u hcont
          (hfk k).1.continuous_laplacian.measurable hM₂_nn (hM₂ k)).aestronglyMeasurable)
        (habs.const_mul M₂)
        (fun k ↦ ae_of_all _ fun r ↦ by
          rw [Real.norm_eq_abs]; exact measurePairing_pathMeasure_abs_le r ω hM₂_nn (hM₂ k))
        (ae_of_all _ fun r ↦ by
          have : IsFiniteMeasure (pathMeasure r ω) := isFiniteMeasure_pathMeasure r ω
          exact tendsto_measurePairing_of_seq (pathMeasure r ω)
            (fun k ↦ (hfk k).1.continuous_laplacian.measurable) hM₂ hlim_Δ)
    exact (h1.sub h2).sub h3
  let C_M : ℝ≥0 → ℝ := fun u ↦ 3 * (2 * M₀ ^ 2 + M₂ ^ 2 * ((u : ℝ) ^ 2 + (u : ℝ)))
  have hdom : Integrable (fun ω ↦
      ‖Φ.ψ‖ * ((2 : ℝ) + C_M t * pathMassDom t ω + C_M s * pathMassDom s ω)) P :=
    (((integrable_const (2 : ℝ)).add
      ((integrable_pathMassDom hsum htrunc hlim t).const_mul (C_M t))).add
      ((integrable_pathMassDom hsum htrunc hlim s).const_mul (C_M s))).const_mul ‖Φ.ψ‖
  have htend : Tendsto (fun k ↦
      ∫ ω, Φ.eval ω * (superprocessTestMartingale pathMeasure (f_k k) t ω -
        superprocessTestMartingale pathMeasure (f_k k) s ω) ∂P) atTop
      (𝓝 (∫ ω, Φ.eval ω * (superprocessTestMartingale pathMeasure f t ω -
        superprocessTestMartingale pathMeasure f s ω) ∂P)) := by
    refine tendsto_integral_of_dominated_convergence _ (fun k ↦
      Φ.continuous.aestronglyMeasurable.mul
        (((stronglyAdapted_superprocessTestMartingale (hfk k) t).mono
            ((pathFiltration d).le t)).aestronglyMeasurable.sub
          ((stronglyAdapted_superprocessTestMartingale (hfk k) s).mono
            ((pathFiltration d).le s)).aestronglyMeasurable)) hdom
      (fun k ↦ by
        filter_upwards [ae_continuous_evalTest hlim] with ω hcont
        rw [Real.norm_eq_abs, abs_mul]
        have hMt := superprocessTestMartingale_sq_le_pathMassDom (hfk k) hM₀_nn hM₂_nn
          (hM₀ k) (hM₂ k) t (hcont .constOne)
        have hMs := superprocessTestMartingale_sq_le_pathMassDom (hfk k) hM₀_nn hM₂_nn
          (hM₀ k) (hM₂ k) s (hcont .constOne)
        have ha_t : |superprocessTestMartingale pathMeasure (f_k k) t ω| ≤
            1 + (superprocessTestMartingale pathMeasure (f_k k) t ω) ^ 2 := by
          nlinarith [sq_nonneg (|superprocessTestMartingale pathMeasure (f_k k) t ω| - 1),
            sq_abs (superprocessTestMartingale pathMeasure (f_k k) t ω)]
        have ha_s : |superprocessTestMartingale pathMeasure (f_k k) s ω| ≤
            1 + (superprocessTestMartingale pathMeasure (f_k k) s ω) ^ 2 := by
          nlinarith [sq_nonneg (|superprocessTestMartingale pathMeasure (f_k k) s ω| - 1),
            sq_abs (superprocessTestMartingale pathMeasure (f_k k) s ω)]
        refine mul_le_mul (Φ.abs_le ω) ?_ (abs_nonneg _) (norm_nonneg _)
        have hsub := abs_sub (superprocessTestMartingale pathMeasure (f_k k) t ω)
          (superprocessTestMartingale pathMeasure (f_k k) s ω)
        dsimp only [C_M] at *
        linarith)
      (by
        filter_upwards [ae_continuous_evalTest hlim] with ω hcont
        exact tendsto_const_nhds.mul
          ((hM_pw t (hcont .constOne)).sub (hM_pw s (hcont .constOne))))
  have hzero : (fun k ↦ ∫ ω, Φ.eval ω * (superprocessTestMartingale pathMeasure (f_k k) t ω -
      superprocessTestMartingale pathMeasure (f_k k) s ω) ∂P) = fun _ ↦ 0 :=
    funext fun k ↦ hM_zero k hst Φ
  rw [hzero] at htend
  exact tendsto_nhds_unique htend tendsto_const_nhds

private lemma pastCylinder_martingale_of_isBoundedC2_compact {d : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsFiniteMeasure μ]
    {C_g : ℝ} {h : ℕ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hsum : ∀ N x, ∑ k ∈ Finset.range N, (h k x) ^ 2 ≤ C_g)
    (htrunc : ∀ N x y, |∑ k ∈ Finset.range N, h k x * h k y| ≤ C_g)
    {P : Measure (PathSpace d)} {φ : ℕ → ℕ}
    (hlim : IsChainWeakLimit μ C_g h P φ)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : IsBoundedC2 f) (hsupp : HasCompactSupport f) :
    ∀ {s t : ℝ≥0}, s ≤ t → ∀ Φ : PastCylinder d s,
      ∫ ω, Φ.eval ω * (superprocessTestMartingale pathMeasure f t ω -
        superprocessTestMartingale pathMeasure f s ω) ∂P = 0 := by
  intro s t hst Φ
  obtain ⟨B₀, hB₀⟩ := hf.2.1
  obtain ⟨B₂, hB₂⟩ := hf.2.2.2
  have hex : ∀ k : ℕ, ∃ l : List (GaussianAtom d),
      (∀ x, |gaussianCombEval l x - f x| ≤ 1 / ((k : ℝ) + 1)) ∧
      (∀ x, |Δ (gaussianCombEval l) x - Δ f x| ≤ 1 / ((k : ℝ) + 1)) := fun k ↦
    exists_gaussianComb_approx_c2_compact hf hsupp (by positivity)
  let l_seq : ℕ → List (GaussianAtom d) := fun k ↦ Classical.choose (hex k)
  have hl_val : ∀ k x, |gaussianCombEval (l_seq k) x - f x| ≤ 1 / ((k : ℝ) + 1) :=
    fun k x ↦ (Classical.choose_spec (hex k)).1 x
  have hl_Δ : ∀ k x, |Δ (gaussianCombEval (l_seq k)) x - Δ f x| ≤ 1 / ((k : ℝ) + 1) :=
    fun k x ↦ (Classical.choose_spec (hex k)).2 x
  have hfrac_le1 : ∀ k : ℕ, (1 : ℝ) / ((k : ℝ) + 1) ≤ 1 := fun k ↦ by
    rw [div_le_one (by positivity)]; linarith [show (0 : ℝ) ≤ (k : ℝ) by positivity]
  exact pastCylinder_martingale_tendsto_of_seq hsum htrunc hlim
    (f_k := fun k ↦ testFnEval (.gauss (l_seq k)))
    (fun k ↦ isBoundedC2_testFnEval (.gauss (l_seq k)))
    (M₀ := max B₀ 0 + 1) (M₂ := max B₂ 0 + 1) (by positivity) (by positivity)
    (fun k x ↦ by
      rw [testFnEval_gauss]
      linarith [abs_sub_le (gaussianCombEval (l_seq k) x) (f x) 0,
        show |gaussianCombEval (l_seq k) x - 0| = |gaussianCombEval (l_seq k) x| by simp,
        show |f x - 0| = |f x| by simp, hl_val k x, hfrac_le1 k, hB₀ x, le_max_left B₀ 0])
    (fun k x ↦ by
      have heq : testFnEval (.gauss (l_seq k)) = gaussianCombEval (l_seq k) := by
        ext y; exact testFnEval_gauss _ y
      rw [heq]
      linarith [abs_sub_le (Δ (gaussianCombEval (l_seq k)) x) (Δ f x) 0,
        show |Δ (gaussianCombEval (l_seq k)) x - 0| = |Δ (gaussianCombEval (l_seq k)) x| by simp,
        show |Δ f x - 0| = |Δ f x| by simp, hl_Δ k x, hfrac_le1 k, hB₂ x, le_max_left B₂ 0])
    (fun x ↦ tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun k ↦ by rw [Real.norm_eq_abs, testFnEval_gauss]; exact hl_val k x)
      tendsto_one_div_add_atTop_nhds_zero_nat))
    (fun x ↦ tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun k ↦ by
        have heq : testFnEval (.gauss (l_seq k)) = gaussianCombEval (l_seq k) := by
          ext y; exact testFnEval_gauss _ y
        rw [Real.norm_eq_abs, heq]; exact hl_Δ k x)
      tendsto_one_div_add_atTop_nhds_zero_nat))
    (fun k {_ _} hst Φ ↦ pastCylinder_martingale_gauss hsum htrunc hlim (l_seq k) hst Φ)
    hst Φ

private lemma pastCylinder_martingale_of_isBoundedC2 {d : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsFiniteMeasure μ]
    {C_g : ℝ} {h : ℕ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hsum : ∀ N x, ∑ k ∈ Finset.range N, (h k x) ^ 2 ≤ C_g)
    (htrunc : ∀ N x y, |∑ k ∈ Finset.range N, h k x * h k y| ≤ C_g)
    {P : Measure (PathSpace d)} {φ : ℕ → ℕ}
    (hlim : IsChainWeakLimit μ C_g h P φ)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : IsBoundedC2 f) :
    ∀ {s t : ℝ≥0}, s ≤ t → ∀ Φ : PastCylinder d s,
      ∫ ω, Φ.eval ω * (superprocessTestMartingale pathMeasure f t ω -
        superprocessTestMartingale pathMeasure f s ω) ∂P = 0 := by
  intro s t hst Φ
  obtain ⟨M₀, hM₀_nn, _, _, M₂, hM₂_nn, hcut, hcut_lim⟩ :=
    isBoundedC2_mul_one_sub_radialCutoff hf
  have hge1 : ∀ k : ℕ, (1 : ℝ) ≤ (k : ℝ) + 1 := fun k ↦ by
    linarith [show (0 : ℝ) ≤ (k : ℝ) by positivity]
  have hnat_atTop : Tendsto (fun k : ℕ ↦ (k : ℝ) + 1) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  exact pastCylinder_martingale_tendsto_of_seq hsum htrunc hlim
    (f_k := fun k x ↦ f x * (1 - covRadialCutoff ((k : ℝ) + 1) x))
    (fun k ↦ (hcut (hge1 k)).1) hM₀_nn hM₂_nn
    (fun k ↦ (hcut (hge1 k)).2.2.1)
    (fun k ↦ (hcut (hge1 k)).2.2.2.2)
    (fun x ↦ tendsto_const_nhds.congr'
      ((hnat_atTop.eventually (hcut_lim x)).mono fun _ hk ↦ hk.1.symm))
    (fun x ↦ tendsto_const_nhds.congr'
      ((hnat_atTop.eventually (hcut_lim x)).mono fun _ hk ↦ hk.2.symm))
    (fun k {_ _} hst Φ ↦ pastCylinder_martingale_of_isBoundedC2_compact hsum htrunc hlim
      (hcut (hge1 k)).1 (hcut (hge1 k)).2.1 hst Φ)
    hst Φ

end ExtensionToBoundedC2

/-! ### 4. Main Existence Theorem -/

section MainExistence

/-- Existence half of the Mytnik–Xiong random-environment super-Brownian motion martingale problem:
for every dimension `d`, finite initial Borel measure `μ`, and admissible covariance kernel `g`,
there exists a nontrivial filtered probability space carrying an
`IsSuperprocessMartingaleSolution`. -/
theorem exists_isSuperprocessMartingaleSolution_proof {d : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsFiniteMeasure μ]
    {g : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ}
    (hg : IsEnvironmentCovariance g) :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (_ : Nontrivial Ω) (ℱ : Filtration ℝ≥0 mΩ)
      (P : Measure Ω) (X : ℝ≥0 → Ω → Measure (EuclideanSpace ℝ (Fin d))),
      IsSuperprocessMartingaleSolution ℱ P μ g X := by
  obtain ⟨C_g, h, _, hg_bdd, hh_cont, hsum_g, htrunc, _, _, hcompact⟩ :=
    exists_covariance_modes hg
  have hsum : ∀ N x, ∑ k ∈ Finset.range N, (h k x) ^ 2 ≤ C_g := fun N x ↦
    (hsum_g N x).trans ((le_abs_self _).trans (hg_bdd (x, x)))
  obtain ⟨P, φ, hlim⟩ := exists_pathSpace_weak_limit μ hsum htrunc
  have : IsProbabilityMeasure P := hlim.1
  refine exists_isSuperprocessMartingaleSolution_of_ae_forall_continuous
    hlim.1 inferInstance isFiniteMeasure_pathMeasure
    (ae_pathMeasure_zero hsum htrunc hlim)
    (fun f hf_meas hf_bdd ↦
      ⟨adapted_measurePairing_pathMeasure hf_meas,
        fun t ↦ memLp_measurePairing_pathMeasure hsum htrunc hlim hf_meas hf_bdd t⟩)
    (ae_forall_continuous_measurePairing_pathMeasure hsum htrunc hlim)
    (fun f hf ↦ ?_)
  have hM_mart : Martingale (superprocessTestMartingale pathMeasure f) (pathFiltration d) P :=
    martingale_of_forall_pastCylinder_integral_eq_zero
      (stronglyAdapted_superprocessTestMartingale hf)
      (fun t ↦ (memLp_superprocessTestMartingale hsum htrunc hlim hf t).integrable one_le_two)
      (pastCylinder_martingale_of_isBoundedC2 hsum htrunc hlim hf)
  have hMQ_mart : Martingale (fun t ω ↦ (superprocessTestMartingale pathMeasure f t ω) ^ 2 -
      superprocessQuadVar g pathMeasure f t ω) (pathFiltration d) P :=
    PaperLib.ProbabilityTheory.martingale_superprocessQuadVar_of_isChainWeakLimit
      hg hh_cont hsum hcompact hlim hf
  exact ⟨hM_mart,
    fun t ↦ ⟨memLp_superprocessTestMartingale hsum htrunc hlim hf t,
      integrable_superprocessQuadVar hg hsum htrunc hlim hf t⟩,
    hMQ_mart⟩

end MainExistence

end ProbabilityTheory
