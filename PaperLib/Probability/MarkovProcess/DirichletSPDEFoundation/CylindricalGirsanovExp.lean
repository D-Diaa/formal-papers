module

public import PaperLib.Probability.MarkovProcess.DirichletSPDEFoundation.CylindricalStepExp

import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-!
# Bounded-Integrand Cylindrical Exponential Martingales

Vitali $L^1$/$L^2$ convergence, clamped joint elementary Hilbert–Schmidt step approximation, and
bounded-integrand martingale, unit-expectation, and $L^p$ moment bounds (`1 ≤ p`) for
`PaperLib.ProbabilityTheory.complexCylindricalExp` and
`PaperLib.ProbabilityTheory.cylindricalStochasticExp` under standard Lean axioms.

## Main declarations

* `PaperLib.ProbabilityTheory.tendsto_integral_norm_sub_zero_of_ae_of_sq_bound`: Fatou + truncation
  $L^1$ and $L^2$ convergence from almost-everywhere convergence and uniform $L^2$ bounds.
* `PaperLib.ProbabilityTheory.exists_clamped_joint_hsStepApprox`: common strictly monotone step-grid
  approximation with pointwise Hilbert–Schmidt ball clamping for pairs `(u, w)`.
* `PaperLib.ProbabilityTheory.martingale_complexCylindricalExp_of_hsNorm_le`: integrability,
  martingale property, and unit expectation for `complexCylindricalExp` under uniform
  Hilbert–Schmidt norm bounds.
* `PaperLib.ProbabilityTheory.martingale_cylindricalStochasticExp_of_hsNorm_le`: integrability,
  martingale property, unit expectation, and all $L^p$ moment bounds (`1 ≤ p`) for
  `cylindricalStochasticExp` under a uniform Hilbert–Schmidt norm bound.
-/

public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology InnerProductSpace

namespace PaperLib.ProbabilityTheory

/-! ### 1. Vitali Convergence and Clamped Joint Step Approximation -/

section VitaliAndClampedApprox

private lemma hilbertSchmidtNorm_sub_comm {U H : Type*} [NormedAddCommGroup U]
    [InnerProductSpace ℝ U] [CompleteSpace U] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (A B : U →L[ℝ] H) : (A - B).hilbertSchmidtNorm = (B - A).hilbertSchmidtNorm := by
  rw [show A - B = (-1 : ℝ) • (B - A) by ext x; simp,
    ContinuousLinearMap.hilbertSchmidtNorm_smul, Real.norm_eq_abs]; simp

private lemma tendsto_ae_of_tendsto_integral_norm_sub_zero {Ω E : Type*}
    {mΩ : MeasurableSpace Ω} [NormedAddCommGroup E] {P : Measure Ω}
    (f : ℕ → Ω → E) (g : Ω → E)
    (hf_int : ∀ m, Integrable (fun ω ↦ f m ω - g ω) P)
    (hf_L1 : Tendsto (fun m ↦ ∫ ω, ‖f m ω - g ω‖ ∂P) atTop (𝓝 0)) :
    ∃ ns : ℕ → ℕ, StrictMono ns ∧
      ∀ᵐ ω ∂P, Tendsto (fun k ↦ f (ns k) ω) atTop (𝓝 (g ω)) := by
  have h := (ENNReal.continuous_ofReal.tendsto 0).comp hf_L1
  rw [ENNReal.ofReal_zero] at h
  have h_lp : Tendsto (fun m ↦ eLpNorm (f m - g) 1 P) atTop (𝓝 0) := h.congr fun m ↦ by
    rw [Function.comp_apply, ofReal_integral_norm_eq_lintegral_eNorm (hf_int m),
      ← eLpNorm_one_eq_lintegral_eNorm (hf_int m).aestronglyMeasurable]; rfl
  exact (tendstoInMeasure_of_tendsto_eLpNorm (p := 1) one_ne_zero h_lp).exists_seq_tendsto_ae

/-- Fatou $L^2$ bound and $L^1$ convergence from a.e. convergence and a uniform $L^2(P)$ bound
on a probability space. -/
theorem tendsto_integral_norm_sub_zero_of_ae_of_sq_bound {Ω E : Type*}
    {mΩ : MeasurableSpace Ω} [NormedAddCommGroup E] {P : Measure Ω} [IsProbabilityMeasure P]
    {C : ℝ} (hC : 0 ≤ C) {f : ℕ → Ω → E} {g : Ω → E}
    (hf_mem : ∀ k, MemLp (f k) 2 P) (hf_sq : ∀ k, ∫ ω, ‖f k ω‖ ^ 2 ∂P ≤ C)
    (hg_sm : AEStronglyMeasurable g P)
    (hae : ∀ᵐ ω ∂P, Tendsto (fun k ↦ f k ω) atTop (𝓝 (g ω))) :
    MemLp g 2 P ∧ (∫ ω, ‖g ω‖ ^ 2 ∂P ≤ C) ∧
      Tendsto (fun k ↦ ∫ ω, ‖f k ω - g ω‖ ∂P) atTop (𝓝 0) := by
  let f_mk (k : ℕ) := (hf_mem k).aestronglyMeasurable.mk (f k)
  let g_mk := hg_sm.mk g
  have hmk : ∀ᵐ ω ∂P, g ω = g_mk ω ∧ ∀ k, f k ω = f_mk k ω := by
    have hfk : ∀ᵐ ω ∂P, ∀ k, f k ω = f_mk k ω :=
      ae_all_iff.mpr fun k ↦ (hf_mem k).aestronglyMeasurable.ae_eq_mk
    filter_upwards [hg_sm.ae_eq_mk, hfk] with ω hgω hfω
    exact ⟨hgω, hfω⟩
  have hmeas_mk (k : ℕ) : Measurable (fun ω ↦ ENNReal.ofReal (‖f_mk k ω‖ ^ 2)) :=
    ENNReal.continuous_ofReal.measurable.comp
      ((continuous_norm.pow 2).comp_stronglyMeasurable
        (hf_mem k).aestronglyMeasurable.stronglyMeasurable_mk).measurable
  have hfatou := lintegral_liminf_le (μ := P) (u := atTop)
    (f := fun k ω ↦ ENNReal.ofReal (‖f_mk k ω‖ ^ 2)) hmeas_mk
  have hlim_en : (fun ω ↦ ENNReal.ofReal (‖g ω‖ ^ 2)) =ᵐ[P]
      fun ω ↦ Filter.liminf (fun k ↦ ENNReal.ofReal (‖f_mk k ω‖ ^ 2)) atTop := by
    filter_upwards [hae, hmk] with ω hω ⟨_, hf_eq⟩
    have hlim : Tendsto (fun k ↦ ENNReal.ofReal (‖f_mk k ω‖ ^ 2)) atTop
        (𝓝 (ENNReal.ofReal (‖g ω‖ ^ 2))) := by
      refine (ENNReal.continuous_ofReal.comp (continuous_norm.pow 2)).tendsto _ |>.comp ?_
      exact hω.congr fun k ↦ hf_eq k
    exact hlim.liminf_eq.symm
  have hle_lint_k (k : ℕ) : (∫⁻ ω, ENNReal.ofReal (‖f_mk k ω‖ ^ 2) ∂P) ≤ ENNReal.ofReal C := by
    have heq : (∫⁻ ω, ENNReal.ofReal (‖f_mk k ω‖ ^ 2) ∂P) =
        ∫⁻ ω, ENNReal.ofReal (‖f k ω‖ ^ 2) ∂P :=
      lintegral_congr_ae ((hf_mem k).aestronglyMeasurable.ae_eq_mk.mono fun ω h ↦ by
        dsimp only [f_mk]; rw [← h])
    rw [heq, ← ofReal_integral_eq_lintegral_ofReal (hf_mem k).norm.integrable_sq
      (Eventually.of_forall fun _ ↦ sq_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (hf_sq k)
  have hlint_g : (∫⁻ ω, ENNReal.ofReal (‖g ω‖ ^ 2) ∂P) ≤ ENNReal.ofReal C := by
    calc ∫⁻ ω, ENNReal.ofReal (‖g ω‖ ^ 2) ∂P
        = ∫⁻ ω, Filter.liminf (fun k ↦ ENNReal.ofReal (‖f_mk k ω‖ ^ 2)) atTop ∂P :=
          lintegral_congr_ae hlim_en
      _ ≤ Filter.liminf (fun k ↦ ∫⁻ ω, ENNReal.ofReal (‖f_mk k ω‖ ^ 2) ∂P) atTop := hfatou
      _ ≤ Filter.liminf (fun _ : ℕ ↦ ENNReal.ofReal C) atTop :=
          Filter.liminf_le_liminf (Eventually.of_forall hle_lint_k)
      _ = ENNReal.ofReal C := Filter.liminf_const _
  have hg_sq_int : Integrable (fun ω ↦ ‖g ω‖ ^ 2) P := by
    refine ⟨hg_sm.norm.pow 2, ?_⟩
    have heq : (∫⁻ ω, ‖‖g ω‖ ^ 2‖ₑ ∂P) = ∫⁻ ω, ENNReal.ofReal (‖g ω‖ ^ 2) ∂P := by
      congr 1; ext ω; rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (sq_nonneg _)]
    rw [HasFiniteIntegral, heq]; exact hlint_g.trans_lt ENNReal.ofReal_lt_top
  have hg_mem : MemLp g 2 P := (memLp_two_iff_integrable_sq_norm hg_sm).mpr hg_sq_int
  have hg_sq : ∫ ω, ‖g ω‖ ^ 2 ∂P ≤ C := by
    rw [← ENNReal.ofReal_le_ofReal_iff hC,
      ofReal_integral_eq_lintegral_ofReal hg_sq_int (Eventually.of_forall fun _ ↦ sq_nonneg _)]
    exact hlint_g
  refine ⟨hg_mem, hg_sq, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
  let R : ℝ := (8 * C + 8) / ε
  have hR : 0 < R := by positivity
  have hR_tail : R⁻¹ * (4 * C) < ε / 2 := by
    have hlt : 4 * C < (ε / 2) * R := by
      have hε_ne : ε ≠ 0 := hε.ne'
      dsimp [R]; rw [show (ε / 2) * ((8 * C + 8) / ε) = 4 * C + 4 by field_simp [hε_ne]; ring]
      linarith
    exact (inv_mul_lt_iff₀ hR).mpr (by linarith)
  have hmin_sm (k : ℕ) : AEStronglyMeasurable (fun ω ↦ min ‖f k ω - g ω‖ R) P :=
    (continuous_id.min continuous_const).comp_aestronglyMeasurable
      ((hf_mem k).sub hg_mem).aestronglyMeasurable.norm
  have hdom : Tendsto (fun k ↦ ∫ ω, min ‖f k ω - g ω‖ R ∂P) atTop (𝓝 0) := by
    have hdom0 : Tendsto (fun k ↦ ∫ ω, min ‖f k ω - g ω‖ R ∂P) atTop (𝓝 (∫ _ : Ω, (0 : ℝ) ∂P)) :=
      tendsto_integral_of_dominated_convergence (fun _ ↦ R) hmin_sm (integrable_const R)
        (fun k ↦ Eventually.of_forall fun ω ↦ by
          rw [Real.norm_of_nonneg (le_min (norm_nonneg _) hR.le)]; exact min_le_right _ _)
        (hae.mono fun ω hω ↦ by
          have h0 : Tendsto (fun k ↦ min ‖f k ω - g ω‖ R) atTop (𝓝 (min ‖g ω - g ω‖ R)) :=
            ((continuous_norm.tendsto _).comp (hω.sub tendsto_const_nhds)).min tendsto_const_nhds
          simpa [sub_self, min_eq_left hR.le] using h0)
    rwa [integral_zero] at hdom0
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hdom (ε / 2) (half_pos hε))
  refine ⟨N, fun k hk ↦ ?_⟩
  have h1_int : Integrable (fun ω ↦ ‖f k ω - g ω‖) P :=
    ((hf_mem k).sub hg_mem).norm.integrable one_le_two
  have hmin_int : Integrable (fun ω ↦ min ‖f k ω - g ω‖ R) P :=
    h1_int.mono' (hmin_sm k) (Eventually.of_forall fun ω ↦ by
      rw [Real.norm_of_nonneg (le_min (norm_nonneg _) hR.le)]; exact min_le_left _ _)
  have hsq_int : Integrable (fun ω ↦ ‖f k ω - g ω‖ ^ 2) P :=
    ((hf_mem k).sub hg_mem).norm.integrable_sq
  have hpt (ω : Ω) : ‖f k ω - g ω‖ ≤ min ‖f k ω - g ω‖ R + R⁻¹ * ‖f k ω - g ω‖ ^ 2 := by
    rcases le_or_gt ‖f k ω - g ω‖ R with hle | hgt
    · rw [min_eq_left hle]; exact le_add_of_nonneg_right (by positivity)
    · have hmul : R * ‖f k ω - g ω‖ ≤ ‖f k ω - g ω‖ ^ 2 := by nlinarith [norm_nonneg (f k ω - g ω)]
      have h1 : ‖f k ω - g ω‖ ≤ R⁻¹ * ‖f k ω - g ω‖ ^ 2 := by
        calc ‖f k ω - g ω‖ = R⁻¹ * (R * ‖f k ω - g ω‖) := by field_simp [hR.ne']
          _ ≤ R⁻¹ * ‖f k ω - g ω‖ ^ 2 := mul_le_mul_of_nonneg_left hmul (inv_nonneg.mpr hR.le)
      exact le_add_of_nonneg_of_le (le_min (norm_nonneg _) hR.le) h1
  have hle1 : ∫ ω, ‖f k ω - g ω‖ ∂P ≤
      ∫ ω, min ‖f k ω - g ω‖ R ∂P + R⁻¹ * ∫ ω, ‖f k ω - g ω‖ ^ 2 ∂P := by
    rw [← integral_const_mul, ← integral_add hmin_int (hsq_int.const_mul _)]
    exact integral_mono h1_int (hmin_int.add (hsq_int.const_mul _)) hpt
  have hsq_le : ∫ ω, ‖f k ω - g ω‖ ^ 2 ∂P ≤ 4 * C := by
    have h2 : Integrable (fun ω ↦ 2 * ‖f k ω‖ ^ 2 + 2 * ‖g ω‖ ^ 2) P :=
      ((hf_mem k).norm.integrable_sq.const_mul 2).add (hg_sq_int.const_mul 2)
    have hmono := integral_mono hsq_int h2 fun ω ↦ by
      have htri := norm_sub_le (f k ω) (g ω)
      nlinarith [sq_nonneg (‖f k ω‖ - ‖g ω‖), norm_nonneg (f k ω - g ω)]
    rw [integral_add ((hf_mem k).norm.integrable_sq.const_mul 2) (hg_sq_int.const_mul 2),
      integral_const_mul, integral_const_mul] at hmono
    linarith [hf_sq k]
  have hm_lt : ∫ ω, min ‖f k ω - g ω‖ R ∂P < ε / 2 := by
    have h0 := hN k hk
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦
      le_min (norm_nonneg _) hR.le)] at h0
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
  nlinarith [mul_le_mul_of_nonneg_left hsq_le (inv_nonneg.mpr hR.le)]

/-- Common strictly monotone step-grid approximation in `L^2([0, T] × Ω; L_2(U, ℝ))` for a pair
of uniformly HS-bounded integrands `(u, w)`, with pointwise HS-ball clamping preserving the
bounds `R₁` and `R₂`. -/
theorem exists_clamped_joint_hsStepApprox {Ω κ U : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
    [TopologicalSpace.SeparableSpace U]
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {β : κ → ℝ≥0 → Ω → ℝ}
    (hβ : IsNormalCylindricalBrownian ℱ β P) (e : HilbertBasis κ ℝ U) (T : ℝ≥0)
    {u w : ℝ≥0 → Ω → (U →L[ℝ] ℝ)} {M_u M_w : ℝ≥0 → Ω → ℝ}
    {R₁ R₂ : ℝ} (hR₁ : 0 ≤ R₁) (hR₂ : 0 ≤ R₂)
    (hu_bd : ∀ s ≤ T, ∀ ω, (u s ω).hilbertSchmidtNorm ≤ R₁)
    (hw_bd : ∀ s ≤ T, ∀ ω, (w s ω).hilbertSchmidtNorm ≤ R₂)
    (hMu : IsCylindricalHSWienerIntegral ℱ P β e T u M_u)
    (hMw : IsCylindricalHSWienerIntegral ℱ P β e T w M_w) :
    ∃ (M : ℕ → ℕ) (F : ℕ → Finset κ) (σ : ℕ → ℕ → ℝ≥0)
      (uΨ wΨ : ℕ → ℕ → Ω → (U →L[ℝ] ℝ)),
      (∀ m, StrictMonoOn (σ m) (Set.Iic (M m))) ∧
      (∀ m, ∀ j ≤ M m, σ m j ≤ T) ∧
      (∀ m, ∀ j < M m, ∀ k ∈ F m, StronglyMeasurable[ℱ (σ m j)] (fun ω ↦ uΨ m j ω (e k))) ∧
      (∀ m, ∀ j < M m, ∀ k ∈ F m, StronglyMeasurable[ℱ (σ m j)] (fun ω ↦ wΨ m j ω (e k))) ∧
      (∀ m, ∀ j < M m, ∀ k ∈ F m, MemLp (fun ω ↦ uΨ m j ω (e k)) 2 P) ∧
      (∀ m, ∀ j < M m, ∀ k ∈ F m, MemLp (fun ω ↦ wΨ m j ω (e k)) 2 P) ∧
      (∀ m, ∀ j < M m, ∀ ω, ∑ k ∈ F m, (uΨ m j ω (e k)) ^ 2 ≤ R₁ ^ 2) ∧
      (∀ m, ∀ j < M m, ∀ ω, ∑ k ∈ F m, (wΨ m j ω (e k)) ^ 2 ≤ R₂ ^ 2) ∧
      Tendsto (fun m ↦ ∫ ω, (∫ s in Set.Icc (0 : ℝ) T, (u s.toNNReal ω -
        hsStepApprox e (F m) (σ m) (uΨ m) (M m) s ω).hilbertSchmidtNorm ^ 2) ∂P) atTop (𝓝 0) ∧
      Tendsto (fun m ↦ ∫ ω, (∫ s in Set.Icc (0 : ℝ) T, (w s.toNNReal ω -
        hsStepApprox e (F m) (σ m) (wΨ m) (M m) s ω).hilbertSchmidtNorm ^ 2) ∂P) atTop (𝓝 0) := by
  classical
  let _ : IsProbabilityMeasure P := hβ.isProbabilityMeasure
  obtain ⟨n₁, F₁, τ₁, uΨ₁, hτ₁, hτ₁T, huΨ₁_m, huΨ₁_2, _, hu_lim⟩ :=
    hβ.exists_hsStepApprox_tendsto e T hMu.isStronglyProgressiveOn
      (fun _ ht ↦ hMu.isHilbertSchmidt ht) hMu.ae_integrableOn_hilbertSchmidtNorm_sq
      hMu.integrable_integral_hilbertSchmidtNorm_sq
  obtain ⟨n₂, F₂, τ₂, wΨ₂, hτ₂, hτ₂T, hwΨ₂_m, hwΨ₂_2, _, hw_lim⟩ :=
    hβ.exists_hsStepApprox_tendsto e T hMw.isStronglyProgressiveOn
      (fun _ ht ↦ hMw.isHilbertSchmidt ht) hMw.ae_integrableOn_hilbertSchmidtNorm_sq
      hMw.integrable_integral_hilbertSchmidtNorm_sq
  have hmerge (m : ℕ) : ∃ (M : ℕ) (σ : ℕ → ℝ≥0), StrictMonoOn σ (Set.Iic M) ∧
      (∀ j ≤ M, σ j ≤ T) ∧ (∀ i ≤ n₁ m, ∃ j ≤ M, σ j = τ₁ m i) ∧
      (∀ i ≤ n₂ m, ∃ j ≤ M, σ j = τ₂ m i) := by
    let S : Finset ℝ≥0 :=
      (Finset.Iic (n₁ m)).image (τ₁ m) ∪ (Finset.Iic (n₂ m)).image (τ₂ m)
    have hSne : S.Nonempty := ⟨τ₁ m 0, Finset.mem_union_left _
      (Finset.mem_image_of_mem _ (by simp))⟩
    let emb : Fin S.card ↪o ℝ≥0 := S.orderEmbOfFin rfl
    let M : ℕ := S.card - 1
    let σ : ℕ → ℝ≥0 := fun j ↦ if hj : j < S.card then emb ⟨j, hj⟩ else 0
    have hj_lt {j : ℕ} (hj : j ≤ M) : j < S.card := by
      have : 0 < S.card := Finset.card_pos.mpr hSne; omega
    have hmem (x : ℝ≥0) (hx : x ∈ S) : ∃ j ≤ M, σ j = x := by
      obtain ⟨⟨j, hj⟩, hjeq⟩ :=
        (show x ∈ Set.range emb by rw [Finset.range_orderEmbOfFin]; exact hx)
      exact ⟨j, by omega, by simp [σ, hj, hjeq]⟩
    refine ⟨M, σ, fun a ha b hb hab ↦ ?_, fun j hj ↦ ?_,
      fun i hi ↦ hmem (τ₁ m i) (Finset.mem_union_left _
        (Finset.mem_image_of_mem _ (Finset.mem_Iic.mpr hi))),
      fun i hi ↦ hmem (τ₂ m i) (Finset.mem_union_right _
        (Finset.mem_image_of_mem _ (Finset.mem_Iic.mpr hi)))⟩
    · simp only [σ, hj_lt ha, hj_lt hb, ↓reduceDIte]; exact emb.strictMono (Fin.mk_lt_mk.mpr hab)
    · have hS : σ j ∈ S := by
        simp only [σ, hj_lt hj, ↓reduceDIte]; exact Finset.orderEmbOfFin_mem S rfl ⟨j, hj_lt hj⟩
      rcases Finset.mem_union.mp hS with h1 | h2
      · obtain ⟨i, hi, heq⟩ := Finset.mem_image.mp h1; exact heq ▸ hτ₁T m i (Finset.mem_Iic.mp hi)
      · obtain ⟨i, hi, heq⟩ := Finset.mem_image.mp h2; exact heq ▸ hτ₂T m i (Finset.mem_Iic.mp hi)
  choose M σ hσ hσT hsub₁ hsub₂ using hmerge
  let F (m : ℕ) : Finset κ := F₁ m ∪ F₂ m
  choose uΨ' huΨ'_m _ _ hu_step using fun m ↦ refine_elem_grid (β := β) e
    (show F₁ m ⊆ F m from Finset.subset_union_left) (hτ₁ m) (huΨ₁_m m) (huΨ₁_2 m) (hσ m)
    (hsub₁ m)
  choose wΨ' hwΨ'_m _ _ hw_step using fun m ↦ refine_elem_grid (β := β) e
    (show F₂ m ⊆ F m from Finset.subset_union_right) (hτ₂ m) (hwΨ₂_m m) (hwΨ₂_2 m) (hσ m)
    (hsub₂ m)
  let clampOp (G : Finset κ) (R : ℝ) (A : U →L[ℝ] ℝ) : U →L[ℝ] ℝ :=
    clampHS R (∑ k ∈ G, (innerSL ℝ (e k)).smulRight (A (e k)))
  let uΨ (m j : ℕ) (ω : Ω) := clampOp (F m) R₁ (uΨ' m j ω)
  let wΨ (m j : ℕ) (ω : Ω) := clampOp (F m) R₂ (wΨ' m j ω)
  have hclamp_prop {G : Finset κ} {R : ℝ} (hR : 0 ≤ R) {M₀ : ℕ} {σ₀ : ℕ → ℝ≥0}
      (hσ₀ : StrictMonoOn σ₀ (Set.Iic M₀)) {Ψ₀ : ℕ → Ω → (U →L[ℝ] ℝ)}
      (hΨ₀_m : ∀ j < M₀, ∀ k ∈ G, StronglyMeasurable[ℱ (σ₀ j)] (fun ω ↦ Ψ₀ j ω (e k))) :
      (∀ j < M₀, ∀ k ∈ G, StronglyMeasurable[ℱ (σ₀ j)] (fun ω ↦ clampOp G R (Ψ₀ j ω) (e k))) ∧
      (∀ j < M₀, ∀ k ∈ G, MemLp (fun ω ↦ clampOp G R (Ψ₀ j ω) (e k)) 2 P) ∧
      (∀ j < M₀, ∀ ω, ∑ k ∈ G, (clampOp G R (Ψ₀ j ω) (e k)) ^ 2 ≤ R ^ 2) ∧
      (∀ s ω, hsStepApprox e G σ₀ (fun j ω ↦ clampOp G R (Ψ₀ j ω)) M₀ s ω =
        clampHS R (hsStepApprox e G σ₀ Ψ₀ M₀ s ω)) := by
    let proj (A : U →L[ℝ] ℝ) : U →L[ℝ] ℝ := ∑ k ∈ G, (innerSL ℝ (e k)).smulRight (A (e k))
    have hproj_norm (A : U →L[ℝ] ℝ) :
        (proj A).hilbertSchmidtNorm = Real.sqrt (∑ k ∈ G, (A (e k)) ^ 2) := by
      have hhs : (proj A).IsHilbertSchmidt := finiteRank_isHilbertSchmidt e G _
      have hsq : (proj A).hilbertSchmidtNorm ^ 2 = ∑ k ∈ G, (A (e k)) ^ 2 := by
        rw [← hhs.tsum_norm_sq_apply e]
        have hsup : Function.support (fun k : κ ↦ ‖proj A (e k)‖ ^ 2) ⊆ G := fun k hk ↦ by
          by_contra hnot; apply hk; simp [proj, finiteRank_apply_of_notMem e _ hnot]
        rw [tsum_eq_sum fun k hk ↦ by by_contra hne; exact hk (hsup hne)]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        simp [proj, finiteRank_apply_of_mem e _ hk, Real.norm_eq_abs, sq_abs]
      rw [← hsq, Real.sqrt_sq (ContinuousLinearMap.hilbertSchmidtNorm_nonneg _)]
    have heval (A : U →L[ℝ] ℝ) (k : κ) : clampOp G R A (e k) =
        (if Real.sqrt (∑ l ∈ G, (A (e l)) ^ 2) ≤ R then 1
          else R / Real.sqrt (∑ l ∈ G, (A (e l)) ^ 2)) * (if k ∈ G then A (e k) else 0) := by
      dsimp only [clampOp]; rw [clampHS_def]
      change (if (proj A).hilbertSchmidtNorm ≤ R then proj A else
          (R / (proj A).hilbertSchmidtNorm) • proj A) (e k) = _
      rw [hproj_norm A]
      by_cases h1 : Real.sqrt (∑ l ∈ G, (A (e l)) ^ 2) ≤ R <;> by_cases h2 : k ∈ G
      · simp [proj, h1, h2, finiteRank_apply_of_mem e _ h2]
      · simp [proj, h1, h2, finiteRank_apply_of_notMem e _ h2]
      · simp [proj, h1, h2, finiteRank_apply_of_mem e _ h2]
      · simp [proj, h1, h2, finiteRank_apply_of_notMem e _ h2]
    have hsm : ∀ j < M₀, ∀ k ∈ G,
        StronglyMeasurable[ℱ (σ₀ j)] (fun ω ↦ clampOp G R (Ψ₀ j ω) (e k)) := fun j hj k hk ↦ by
      have hsq_sm : StronglyMeasurable[ℱ (σ₀ j)] (fun ω ↦ ∑ l ∈ G, (Ψ₀ j ω (e l)) ^ 2) :=
        Finset.stronglyMeasurable_fun_sum G fun l hl ↦
          ((continuous_pow 2).comp_stronglyMeasurable (hΨ₀_m j hj l hl))
      have hrt_sm := Real.continuous_sqrt.comp_stronglyMeasurable hsq_sm
      have hcoeff_sm : StronglyMeasurable[ℱ (σ₀ j)] (fun ω ↦
          if Real.sqrt (∑ l ∈ G, (Ψ₀ j ω (e l)) ^ 2) ≤ R then 1
          else R / Real.sqrt (∑ l ∈ G, (Ψ₀ j ω (e l)) ^ 2)) :=
        StronglyMeasurable.ite (hrt_sm.measurable measurableSet_Iic) stronglyMeasurable_const
          (stronglyMeasurable_const.div hrt_sm)
      rw [show (fun ω ↦ clampOp G R (Ψ₀ j ω) (e k)) = fun ω ↦
          (if Real.sqrt (∑ l ∈ G, (Ψ₀ j ω (e l)) ^ 2) ≤ R then 1
            else R / Real.sqrt (∑ l ∈ G, (Ψ₀ j ω (e l)) ^ 2)) * Ψ₀ j ω (e k) from
        funext fun ω ↦ by simp [heval, hk]]
      exact hcoeff_sm.mul (hΨ₀_m j hj k hk)
    have hsum_bd : ∀ j < M₀, ∀ ω, ∑ k ∈ G, (clampOp G R (Ψ₀ j ω) (e k)) ^ 2 ≤ R ^ 2 :=
      fun j _ ω ↦ by
        let S := ∑ l ∈ G, (Ψ₀ j ω (e l)) ^ 2
        have hS : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
        have hstep_sq : ∑ k ∈ G, (clampOp G R (Ψ₀ j ω) (e k)) ^ 2 =
            (if Real.sqrt S ≤ R then 1 else R / Real.sqrt S) ^ 2 * S := by
          trans ∑ k ∈ G, ((if Real.sqrt S ≤ R then 1 else R / Real.sqrt S) * Ψ₀ j ω (e k)) ^ 2
          · exact Finset.sum_congr rfl fun k hk ↦ by simp only [heval, hk, ↓reduceIte]; rfl
          · simp_rw [mul_pow, ← Finset.mul_sum]; rfl
        rw [hstep_sq]
        split_ifs with hle
        · rw [one_pow, one_mul, ← Real.sq_sqrt hS]
          exact pow_le_pow_left₀ (Real.sqrt_nonneg _) hle 2
        · have hpos : 0 < Real.sqrt S := hR.trans_lt (lt_of_not_ge hle)
          have hS_pos : 0 < S := by
            by_contra h0; exact hpos.ne' (by simp [le_antisymm (not_lt.mp h0) hS])
          rw [div_pow, Real.sq_sqrt hS, div_mul_cancel₀ _ hS_pos.ne']
    have hmem : ∀ j < M₀, ∀ k ∈ G, MemLp (fun ω ↦ clampOp G R (Ψ₀ j ω) (e k)) 2 P :=
      fun j hj k hk ↦ by
        refine MemLp.of_bound ((hsm j hj k hk).mono (ℱ.le _)).aestronglyMeasurable R
          (Eventually.of_forall fun ω ↦ ?_)
        have hsq : clampOp G R (Ψ₀ j ω) (e k) ^ 2 ≤ R ^ 2 :=
          (Finset.single_le_sum (fun l _ ↦ sq_nonneg (clampOp G R (Ψ₀ j ω) (e l))) hk).trans
            (hsum_bd j hj ω)
        rw [Real.norm_eq_abs]; exact abs_le.mpr (abs_le_of_sq_le_sq' hsq hR)
    refine ⟨hsm, hmem, hsum_bd, fun s ω ↦ ?_⟩
    rw [hsStepApprox_def, hsStepApprox_def]
    by_cases hex : ∃ j ∈ Finset.range M₀, s ∈ Set.Ioc (σ₀ j : ℝ) (σ₀ (j + 1) : ℝ)
    · obtain ⟨j, hj_mem, hj_in⟩ := hex
      have huniq : ∀ i ∈ Finset.range M₀, i ≠ j → s ∉ Set.Ioc (σ₀ i : ℝ) (σ₀ (i + 1) : ℝ) :=
        fun i hi_mem hij hs_in ↦ by
          have hi := Finset.mem_range.mp hi_mem; have hj := Finset.mem_range.mp hj_mem
          rcases lt_or_gt_of_ne hij with hlt | hgt
          · linarith [hs_in.2, hj_in.1, NNReal.coe_le_coe.mpr (hσ₀.monotoneOn
              (Set.mem_Iic.mpr (Nat.succ_le_of_lt hi)) (Set.mem_Iic.mpr hj.le)
              (Nat.succ_le_of_lt hlt))]
          · linarith [hj_in.2, hs_in.1, NNReal.coe_le_coe.mpr (hσ₀.monotoneOn
              (Set.mem_Iic.mpr (Nat.succ_le_of_lt hj)) (Set.mem_Iic.mpr hi.le)
              (Nat.succ_le_of_lt hgt))]
      rw [Finset.sum_eq_single j (fun i hi hne ↦ by simp [huniq i hi hne])
          (fun h ↦ (h hj_mem).elim),
        Finset.sum_eq_single j (fun i hi hne ↦ by simp [huniq i hi hne])
          (fun h ↦ (h hj_mem).elim),
        Set.indicator_of_mem hj_in, Set.indicator_of_mem hj_in]
      change ∑ k ∈ G, (innerSL ℝ (e k)).smulRight (clampOp G R (Ψ₀ j ω) (e k)) =
        clampOp G R (Ψ₀ j ω)
      ext x; simp only [FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.smulRight_apply,
        innerSL_apply_apply]
      dsimp only [clampOp]; rw [clampHS_def]
      change ∑ k ∈ G, ⟪e k, x⟫_ℝ • (if (proj (Ψ₀ j ω)).hilbertSchmidtNorm ≤ R then proj (Ψ₀ j ω)
          else (R / (proj (Ψ₀ j ω)).hilbertSchmidtNorm) • proj (Ψ₀ j ω)) (e k) = _
      have hproj_sum : ∑ k ∈ G, ⟪e k, x⟫_ℝ * proj (Ψ₀ j ω) (e k) = proj (Ψ₀ j ω) x := by
        rw [Finset.sum_congr rfl fun k hk ↦ by rw [finiteRank_apply_of_mem e _ hk]]
        simp [proj, smul_eq_mul]
      split_ifs with hle
      · simpa only [smul_eq_mul] using hproj_sum
      · simp only [smul_apply, smul_eq_mul]
        rw [show ∑ k ∈ G, ⟪e k, x⟫_ℝ *
              ((R / (proj (Ψ₀ j ω)).hilbertSchmidtNorm) * proj (Ψ₀ j ω) (e k)) =
            (R / (proj (Ψ₀ j ω)).hilbertSchmidtNorm) *
              ∑ k ∈ G, ⟪e k, x⟫_ℝ * proj (Ψ₀ j ω) (e k) by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring, hproj_sum]
    · have h0 : ∀ i ∈ Finset.range M₀, s ∉ Set.Ioc (σ₀ i : ℝ) (σ₀ (i + 1) : ℝ) :=
        fun i hi hs ↦ hex ⟨i, hi, hs⟩
      rw [Finset.sum_eq_zero fun i hi ↦ by simp [h0 i hi],
        Finset.sum_eq_zero fun i hi ↦ by simp [h0 i hi], clampHS_zero hR]
  have hu_all (m : ℕ) := hclamp_prop hR₁ (hσ m) (huΨ'_m m)
  have hw_all (m : ℕ) := hclamp_prop hR₂ (hσ m) (hwΨ'_m m)
  have hlim_clamp {v : ℝ≥0 → Ω → (U →L[ℝ] ℝ)} {M_v : ℝ≥0 → Ω → ℝ} {R : ℝ} (hR : 0 ≤ R)
      (hv_bd : ∀ s ≤ T, ∀ ω, (v s ω).hilbertSchmidtNorm ≤ R)
      (hMv : IsCylindricalHSWienerIntegral ℱ P β e T v M_v)
      {n₀ : ℕ → ℕ} {F₀ : ℕ → Finset κ} {τ₀ : ℕ → ℕ → ℝ≥0} {vΨ₀ vΨc : ℕ → ℕ → Ω → (U →L[ℝ] ℝ)}
      (hτ₀ : ∀ m, MonotoneOn (τ₀ m) (Set.Iic (n₀ m)))
      (hv₀_m : ∀ m j, j < n₀ m → ∀ k ∈ F₀ m,
        StronglyMeasurable[ℱ (τ₀ m j)] (fun ω ↦ vΨ₀ m j ω (e k)))
      (hv₀_2 : ∀ m j, j < n₀ m → ∀ k ∈ F₀ m, MemLp (fun ω ↦ vΨ₀ m j ω (e k)) 2 P)
      (hvc_m : ∀ m j, j < M m → ∀ k ∈ F m, StronglyMeasurable[ℱ (σ m j)] (fun ω ↦ vΨc m j ω (e k)))
      (hvc_2 : ∀ m j, j < M m → ∀ k ∈ F m, MemLp (fun ω ↦ vΨc m j ω (e k)) 2 P)
      (hv_step : ∀ m s ω, hsStepApprox e (F m) (σ m) (vΨc m) (M m) s ω =
        clampHS R (hsStepApprox e (F₀ m) (τ₀ m) (vΨ₀ m) (n₀ m) s ω))
      (hv_lim : Tendsto (fun m ↦ ∫ ω, (∫ s in Set.Icc (0 : ℝ) T, (v s.toNNReal ω -
        hsStepApprox e (F₀ m) (τ₀ m) (vΨ₀ m) (n₀ m) s ω).hilbertSchmidtNorm ^ 2) ∂P) atTop (𝓝 0)) :
      Tendsto (fun m ↦ ∫ ω, (∫ s in Set.Icc (0 : ℝ) T, (v s.toNNReal ω -
        hsStepApprox e (F m) (σ m) (vΨc m) (M m) s ω).hilbertSchmidtNorm ^ 2) ∂P) atTop (𝓝 0) := by
    have hbound (m : ℕ) :
        ∫ ω, (∫ s in Set.Icc (0 : ℝ) T, (v s.toNNReal ω -
          hsStepApprox e (F m) (σ m) (vΨc m) (M m) s ω).hilbertSchmidtNorm ^ 2) ∂P ≤
        4 * ∫ ω, (∫ s in Set.Icc (0 : ℝ) T, (v s.toNNReal ω -
          hsStepApprox e (F₀ m) (τ₀ m) (vΨ₀ m) (n₀ m) s ω).hilbertSchmidtNorm ^ 2) ∂P := by
      have h1 := integrable_hs_sub_stepApprox e le_rfl hMv.isStronglyProgressiveOn
        (fun _ ht ↦ hMv.isHilbertSchmidt ht) hMv.ae_integrableOn_hilbertSchmidtNorm_sq
        hMv.integrable_integral_hilbertSchmidtNorm_sq (hσ m).monotoneOn (hvc_m m) (hvc_2 m)
      have h2 := integrable_hs_sub_stepApprox e le_rfl hMv.isStronglyProgressiveOn
        (fun _ ht ↦ hMv.isHilbertSchmidt ht) hMv.ae_integrableOn_hilbertSchmidtNorm_sq
        hMv.integrable_integral_hilbertSchmidtNorm_sq (hτ₀ m) (hv₀_m m) (hv₀_2 m)
      rw [← integral_const_mul]
      refine integral_mono_ae h1.2 (h2.2.const_mul 4) ?_
      filter_upwards [h1.1, h2.1] with ω hω1 hω2
      rw [← integral_const_mul]
      refine setIntegral_mono_on hω1 (hω2.const_mul 4) measurableSet_Icc fun s hs ↦ ?_
      have hsT : s.toNNReal ≤ T := Real.toNNReal_le_iff_le_coe.mpr hs.2
      have hneg := hilbertSchmidtNorm_clampHS_sub_le e hR
        (hsStepApprox_isHilbertSchmidt e (F₀ m) (τ₀ m) (vΨ₀ m) (n₀ m) s ω)
        (hMv.isHilbertSchmidt hsT ω) (hv_bd s.toNNReal hsT ω)
      rw [← hv_step m s ω] at hneg
      rw [hilbertSchmidtNorm_sub_comm (v s.toNNReal ω),
        hilbertSchmidtNorm_sub_comm (v s.toNNReal ω)]
      linarith [pow_le_pow_left₀ (ContinuousLinearMap.hilbertSchmidtNorm_nonneg _) hneg 2]
    refine squeeze_zero (fun _ ↦ integral_nonneg fun _ ↦
      setIntegral_nonneg measurableSet_Icc fun _ _ ↦ sq_nonneg _) hbound ?_
    simpa using hv_lim.const_mul 4
  exact ⟨M, F, σ, uΨ, wΨ, hσ, hσT, fun m ↦ (hu_all m).1, fun m ↦ (hw_all m).1,
    fun m ↦ (hu_all m).2.1, fun m ↦ (hw_all m).2.1, fun m ↦ (hu_all m).2.2.1,
    fun m ↦ (hw_all m).2.2.1,
    hlim_clamp hR₁ hu_bd hMu hτ₁ huΨ₁_m huΨ₁_2 (fun m ↦ (hu_all m).1) (fun m ↦ (hu_all m).2.1)
      (fun m s ω ↦ by rw [(hu_all m).2.2.2 s ω, hu_step m s ω]) hu_lim,
    hlim_clamp hR₂ hw_bd hMw hτ₂ hwΨ₂_m hwΨ₂_2 (fun m ↦ (hw_all m).1) (fun m ↦ (hw_all m).2.1)
      (fun m s ω ↦ by rw [(hw_all m).2.2.2 s ω, hw_step m s ω]) hw_lim⟩

end VitaliAndClampedApprox

/-! ### 2. Bounded-Integrand Complex and Real Exponential Martingales -/

section BoundedHSExp

private lemma hsStepApprox_isStronglyProgressiveOn_and_norm_le {Ω κ U : Type*}
    {mΩ : MeasurableSpace Ω} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
    {ℱ : Filtration ℝ≥0 mΩ} (e : HilbertBasis κ ℝ U) {T : ℝ≥0} {M₀ : ℕ}
    (G : Finset κ) {σ₀ : ℕ → ℝ≥0} (hσ₀ : MonotoneOn σ₀ (Set.Iic M₀))
    {Ψ₀ : ℕ → Ω → (U →L[ℝ] ℝ)}
    (hΨ_m : ∀ j < M₀, ∀ k ∈ G, StronglyMeasurable[ℱ (σ₀ j)] (fun ω ↦ Ψ₀ j ω (e k)))
    {R : ℝ} (hR : 0 ≤ R) (hΨ_bd : ∀ j < M₀, ∀ ω, ∑ k ∈ G, (Ψ₀ j ω (e k)) ^ 2 ≤ R ^ 2) :
    IsStronglyProgressiveOn ℱ T (fun s ω ↦ hsStepApprox e G σ₀ Ψ₀ M₀ (s : ℝ) ω) ∧
      (∀ (s : ℝ) (ω : Ω), (hsStepApprox e G σ₀ Ψ₀ M₀ s ω).hilbertSchmidtNorm ≤ R) := by
  have hprog : IsStronglyProgressiveOn ℱ T
      (fun s ω ↦ hsStepApprox e G σ₀ Ψ₀ M₀ (s : ℝ) ω) := by
    intro a _
    have heq_f : (fun p : Set.Iic a × Ω ↦ hsStepApprox e G σ₀ Ψ₀ M₀ (p.1 : ℝ) p.2) = fun p ↦
        ∑ i ∈ Finset.range M₀, ∑ k ∈ G,
          (if (p.1 : ℝ) ∈ Set.Ioc (σ₀ i : ℝ) (σ₀ (i + 1) : ℝ) then Ψ₀ i p.2 (e k) else 0) •
            (innerSL ℝ (e k) : U →L[ℝ] ℝ) := by
      ext p x; simp only [hsStepApprox_def, FunLike.coe_sum, Finset.sum_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases hi_in : (p.1 : ℝ) ∈ Set.Ioc (σ₀ i : ℝ) (σ₀ (i + 1) : ℝ)
      · simp [hi_in, mul_comm]
      · simp [hi_in]
    rw [heq_f]
    refine Finset.stronglyMeasurable_fun_sum _ fun i hi ↦
      Finset.stronglyMeasurable_fun_sum _ fun k hk ↦ ?_
    have hi' := Finset.mem_range.mp hi
    have hset : @MeasurableSet (Set.Iic a × Ω) (Subtype.instMeasurableSpace.prod (ℱ a))
        {p : Set.Iic a × Ω | (p.1 : ℝ) ∈ Set.Ioc (σ₀ i : ℝ) (σ₀ (i + 1) : ℝ)} :=
      measurableSet_Ioc.preimage (NNReal.continuous_coe.measurable.comp
        (continuous_subtype_val.measurable.comp measurable_fst))
    have hv_sm : StronglyMeasurable[Subtype.instMeasurableSpace.prod (ℱ a)]
        (fun p : Set.Iic a × Ω ↦
          if (p.1 : ℝ) ∈ Set.Ioc (σ₀ i : ℝ) (σ₀ (i + 1) : ℝ) then Ψ₀ i p.2 (e k) else 0) := by
      by_cases hσ_a : σ₀ i ≤ a
      · exact StronglyMeasurable.ite hset
          (((hΨ_m i hi' k hk).mono (ℱ.mono hσ_a)).comp_measurable measurable_snd)
          stronglyMeasurable_const
      · have hempty : {p : Set.Iic a × Ω |
            (p.1 : ℝ) ∈ Set.Ioc (σ₀ i : ℝ) (σ₀ (i + 1) : ℝ)} = ∅ := by
          ext p; simp only [Set.mem_ofPred_eq, Set.mem_Ioc, Set.mem_empty_iff_false, iff_false]
          intro h; exact hσ_a (NNReal.coe_le_coe.mp (h.1.le.trans (NNReal.coe_le_coe.mpr p.1.2)))
        rw [show (fun p : Set.Iic a × Ω ↦
            if (p.1 : ℝ) ∈ Set.Ioc (σ₀ i : ℝ) (σ₀ (i + 1) : ℝ) then Ψ₀ i p.2 (e k) else 0) = 0
          from funext fun p ↦ by
            have hnot : p ∉ {q : Set.Iic a × Ω |
                (q.1 : ℝ) ∈ Set.Ioc (σ₀ i : ℝ) (σ₀ (i + 1) : ℝ)} := by rw [hempty]; simp
            simp only [Set.mem_ofPred_eq] at hnot; simp [hnot]]
        exact stronglyMeasurable_zero
    exact hv_sm.smul stronglyMeasurable_const
  refine ⟨hprog, fun s ω ↦ ?_⟩
  have hhs := hsStepApprox_isHilbertSchmidt e G σ₀ Ψ₀ M₀ s ω
  rw [← Real.sqrt_sq (ContinuousLinearMap.hilbertSchmidtNorm_nonneg _), ← hhs.tsum_norm_sq_apply e]
  by_cases hex : ∃ j ∈ Finset.range M₀, s ∈ Set.Ioc (σ₀ j : ℝ) (σ₀ (j + 1) : ℝ)
  · obtain ⟨j, hj_mem, hj_in⟩ := hex
    have huniq : ∀ i ∈ Finset.range M₀, i ≠ j → s ∉ Set.Ioc (σ₀ i : ℝ) (σ₀ (i + 1) : ℝ) :=
      fun i hi_mem hij hs_in ↦ by
        rcases lt_or_gt_of_ne hij with hlt | hgt
        · linarith [hs_in.2, hj_in.1, NNReal.coe_le_coe.mpr (hσ₀
            (Set.mem_Iic.mpr (Nat.succ_le_of_lt (Finset.mem_range.mp hi_mem)))
            (Set.mem_Iic.mpr (Finset.mem_range.mp hj_mem).le) (Nat.succ_le_of_lt hlt))]
        · linarith [hj_in.2, hs_in.1, NNReal.coe_le_coe.mpr (hσ₀
            (Set.mem_Iic.mpr (Nat.succ_le_of_lt (Finset.mem_range.mp hj_mem)))
            (Set.mem_Iic.mpr (Finset.mem_range.mp hi_mem).le) (Nat.succ_le_of_lt hgt))]
    have hstep_eq : hsStepApprox e G σ₀ Ψ₀ M₀ s ω =
        ∑ k ∈ G, (innerSL ℝ (e k)).smulRight (Ψ₀ j ω (e k)) := by
      rw [hsStepApprox_def, Finset.sum_eq_single j (fun i hi hne ↦ by simp [huniq i hi hne])
        (fun h ↦ (h hj_mem).elim), Set.indicator_of_mem hj_in]
    have hsup : Function.support (fun k : κ ↦
        ‖hsStepApprox e G σ₀ Ψ₀ M₀ s ω (e k)‖ ^ 2) ⊆ G := fun k hk ↦ by
      by_contra hk_not; exact hk (by simp [hstep_eq, finiteRank_apply_of_notMem e _ hk_not])
    rw [tsum_eq_sum fun k hk ↦ by by_contra hne; exact hk (hsup hne)]
    have hsum_eq : ∑ k ∈ G, ‖hsStepApprox e G σ₀ Ψ₀ M₀ s ω (e k)‖ ^ 2 =
        ∑ k ∈ G, (Ψ₀ j ω (e k)) ^ 2 := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      simp [hstep_eq, finiteRank_apply_of_mem e _ hk, Real.norm_eq_abs, sq_abs]
    rw [hsum_eq, ← Real.sqrt_sq hR]
    exact Real.sqrt_le_sqrt (hΨ_bd j (Finset.mem_range.mp hj_mem) ω)
  · have h0 : ∀ i ∈ Finset.range M₀, s ∉ Set.Ioc (σ₀ i : ℝ) (σ₀ (i + 1) : ℝ) :=
      fun i hi hs ↦ hex ⟨i, hi, hs⟩
    rw [hsStepApprox_def, Finset.sum_eq_zero fun i hi ↦ by simp [h0 i hi]]; simpa using hR

private lemma integrableOn_hilbertSchmidtNorm_sq_Ioo {Ω κ U : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
    [TopologicalSpace.SeparableSpace U]
    {ℱ : Filtration ℝ≥0 mΩ} (e : HilbertBasis κ ℝ U) {T r : ℝ≥0}
    (v : ℝ≥0 → Ω → (U →L[ℝ] ℝ)) {R : ℝ} (_hR : 0 ≤ R)
    (hv_prog : IsStronglyProgressiveOn ℱ T v)
    (hv_hs : ∀ s ≤ T, ∀ ω, (v s ω).IsHilbertSchmidt)
    (hv_bd : ∀ s ≤ T, ∀ ω, (v s ω).hilbertSchmidtNorm ≤ R) (ω : Ω) :
    IntegrableOn (fun s : ℝ ↦ (v s.toNNReal ω).hilbertSchmidtNorm ^ 2)
      (Set.Ioo (0 : ℝ) (min (r : ℝ) (T : ℝ))) volume := by
  have hsq_p := isStronglyProgressiveOn_hilbertSchmidtNorm_sq e hv_prog hv_hs
  have hsm_s : AEStronglyMeasurable (fun s : ℝ ↦ (v s.toNNReal ω).hilbertSchmidtNorm ^ 2)
      (volume.restrict (Set.Ioo (0 : ℝ) (min (r : ℝ) (T : ℝ)))) :=
    (hsq_p.stronglyMeasurable_indicator_Icc.comp_measurable
      (measurable_id.prodMk (measurable_const (a := ω)))).aestronglyMeasurable.restrict.congr
      (ae_restrict_of_forall_mem measurableSet_Ioo fun s hs ↦ by
        simp [show s ∈ Set.Icc (0 : ℝ) T from ⟨hs.1.le, hs.2.le.trans (min_le_right _ _)⟩])
  refine (integrableOn_const (C := R ^ 2) (hs := measure_Ioo_lt_top.ne)).mono' hsm_s
    (ae_restrict_of_forall_mem measurableSet_Ioo fun s hs ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ (ContinuousLinearMap.hilbertSchmidtNorm_nonneg _)
    (hv_bd _ (Real.toNNReal_le_iff_le_coe.mpr (hs.2.le.trans (min_le_right _ _))) ω) 2

private lemma cylindricalQuadVar_le_mul_min {Ω U H : Type*} [NormedAddCommGroup U]
    [InnerProductSpace ℝ U] [CompleteSpace U] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {v : ℝ≥0 → Ω → (U →L[ℝ] H)} {T r : ℝ≥0} {ω : Ω} {R : ℝ}
    (hsm : IntegrableOn (fun s : ℝ ↦ (v s.toNNReal ω).hilbertSchmidtNorm ^ 2)
      (Set.Ioo (0 : ℝ) (min (r : ℝ) (T : ℝ))) volume)
    (hbd : ∀ s ∈ Set.Ioo (0 : ℝ) (min (r : ℝ) (T : ℝ)),
      (v s.toNNReal ω).hilbertSchmidtNorm ≤ R) :
    cylindricalQuadVar v T r ω ≤ R ^ 2 * (min r T : ℝ) := by
  rw [cylindricalQuadVar_apply]
  have hmono := setIntegral_mono_on hsm (integrableOn_const (hs := measure_Ioo_lt_top.ne))
    measurableSet_Ioo fun s hs ↦ pow_le_pow_left₀
      (ContinuousLinearMap.hilbertSchmidtNorm_nonneg _) (hbd s hs) 2
  rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Ioo,
    ENNReal.toReal_ofReal (sub_nonneg.mpr (le_min r.coe_nonneg T.coe_nonneg)), sub_zero] at hmono
  exact hmono.trans_eq (mul_comm _ _)

private lemma integrable_cylindricalQuadVar_of_hsNorm_le {Ω κ U : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
    [TopologicalSpace.SeparableSpace U]
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsFiniteMeasure P] (e : HilbertBasis κ ℝ U)
    {T r : ℝ≥0} (v : ℝ≥0 → Ω → (U →L[ℝ] ℝ)) {R : ℝ} (hR : 0 ≤ R)
    (hv_prog : IsStronglyProgressiveOn ℱ T v)
    (hv_hs : ∀ s ≤ T, ∀ ω, (v s ω).IsHilbertSchmidt)
    (hv_bd : ∀ s ≤ T, ∀ ω, (v s ω).hilbertSchmidtNorm ≤ R) :
    Integrable (cylindricalQuadVar v T r) P := by
  have hsm : AEStronglyMeasurable (cylindricalQuadVar v T r) P :=
    ((stronglyAdapted_cylindricalQuadVar e hv_prog hv_hs r).mono (ℱ.le r)).aestronglyMeasurable
  refine (integrable_const (R ^ 2 * T)).mono' hsm (Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (cylindricalQuadVar_nonneg _ _ _ _)]
  have hle := cylindricalQuadVar_le_mul_min
    (integrableOn_hilbertSchmidtNorm_sq_Ioo e v hR hv_prog hv_hs hv_bd (r := r) ω)
    fun s hs ↦ hv_bd _ (Real.toNNReal_le_iff_le_coe.mpr (hs.2.le.trans (min_le_right _ _))) ω
  exact hle.trans (mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr (min_le_right _ _))
    (sq_nonneg R))

private lemma hsInner_eq_polarization_and_integrable {Ω κ U : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
    [TopologicalSpace.SeparableSpace U]
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsFiniteMeasure P] (e : HilbertBasis κ ℝ U)
    {T r : ℝ≥0} (v₁ v₂ : ℝ≥0 → Ω → (U →L[ℝ] ℝ)) {R₁ R₂ : ℝ} (hR₁ : 0 ≤ R₁) (hR₂ : 0 ≤ R₂)
    (hv₁_p : IsStronglyProgressiveOn ℱ T v₁) (hv₂_p : IsStronglyProgressiveOn ℱ T v₂)
    (hv₁_hs : ∀ s ≤ T, ∀ ω, (v₁ s ω).IsHilbertSchmidt)
    (hv₂_hs : ∀ s ≤ T, ∀ ω, (v₂ s ω).IsHilbertSchmidt)
    (hv₁_bd : ∀ s ≤ T, ∀ ω, (v₁ s ω).hilbertSchmidtNorm ≤ R₁)
    (hv₂_bd : ∀ s ≤ T, ∀ ω, (v₂ s ω).hilbertSchmidtNorm ≤ R₂) :
    (∀ ω, IntegrableOn (fun s : ℝ ↦ (v₁ s.toNNReal ω).hilbertSchmidtInner (v₂ s.toNNReal ω))
      (Set.Ioo (0 : ℝ) (min (r : ℝ) (T : ℝ))) volume) ∧
    (∀ ω, ∫ s in Set.Ioo (0 : ℝ) (min (r : ℝ) (T : ℝ)),
      (v₁ s.toNNReal ω).hilbertSchmidtInner (v₂ s.toNNReal ω) =
      (1 / 4 : ℝ) * (cylindricalQuadVar (v₁ + v₂) T r ω - cylindricalQuadVar (v₁ - v₂) T r ω)) ∧
    Integrable (fun ω ↦ ∫ s in Set.Ioo (0 : ℝ) (min (r : ℝ) (T : ℝ)),
      (v₁ s.toNNReal ω).hilbertSchmidtInner (v₂ s.toNNReal ω)) P := by
  have hp_prog := hv₁_p.add hv₂_p; have hm_prog := hv₁_p.sub hv₂_p
  have hp_hs : ∀ s ≤ T, ∀ ω, ((v₁ + v₂) s ω).IsHilbertSchmidt :=
    fun s hs ω ↦ (hv₁_hs s hs ω).add (hv₂_hs s hs ω)
  have hm_hs : ∀ s ≤ T, ∀ ω, ((v₁ - v₂) s ω).IsHilbertSchmidt :=
    fun s hs ω ↦ (hv₁_hs s hs ω).sub (hv₂_hs s hs ω)
  have hp_bd : ∀ s ≤ T, ∀ ω, ((v₁ + v₂) s ω).hilbertSchmidtNorm ≤ R₁ + R₂ :=
    fun s hs ω ↦ (hilbertSchmidtNorm_add_le e (hv₁_hs s hs ω) (hv₂_hs s hs ω)).trans
      (add_le_add (hv₁_bd s hs ω) (hv₂_bd s hs ω))
  have hm_bd : ∀ s ≤ T, ∀ ω, ((v₁ - v₂) s ω).hilbertSchmidtNorm ≤ R₁ + R₂ :=
    fun s hs ω ↦ (hilbertSchmidtNorm_add_le e (hv₁_hs s hs ω) (hv₂_hs s hs ω).neg).trans (by
      have hneg : (-v₂ s ω).hilbertSchmidtNorm = (v₂ s ω).hilbertSchmidtNorm := by
        rw [← neg_one_smul ℝ, ContinuousLinearMap.hilbertSchmidtNorm_smul, Real.norm_eq_abs]; simp
      rw [hneg]; exact add_le_add (hv₁_bd s hs ω) (hv₂_bd s hs ω))
  have hpol (ω : Ω) (s : ℝ) (hs : s ∈ Set.Ioo (0 : ℝ) (min (r : ℝ) (T : ℝ))) :
      (v₁ s.toNNReal ω).hilbertSchmidtInner (v₂ s.toNNReal ω) =
        (1 / 4 : ℝ) * (((v₁ + v₂) s.toNNReal ω).hilbertSchmidtNorm ^ 2 -
          ((v₁ - v₂) s.toNNReal ω).hilbertSchmidtNorm ^ 2) := by
    have hsT : s.toNNReal ≤ T := Real.toNNReal_le_iff_le_coe.mpr (hs.2.le.trans (min_le_right _ _))
    have h1 := hv₁_hs s.toNNReal hsT ω; have h2 := hv₂_hs s.toNNReal hsT ω
    have hsqp : ((v₁ + v₂) s.toNNReal ω).hilbertSchmidtNorm ^ 2 =
        ((v₁ + v₂) s.toNNReal ω).hilbertSchmidtInner ((v₁ + v₂) s.toNNReal ω) :=
      (ContinuousLinearMap.hilbertSchmidtInner_self_eq_sq_hilbertSchmidtNorm _).symm
    have hsqm : ((v₁ - v₂) s.toNNReal ω).hilbertSchmidtNorm ^ 2 =
        ((v₁ - v₂) s.toNNReal ω).hilbertSchmidtInner ((v₁ - v₂) s.toNNReal ω) :=
      (ContinuousLinearMap.hilbertSchmidtInner_self_eq_sq_hilbertSchmidtNorm _).symm
    have hsym : (v₂ s.toNNReal ω).hilbertSchmidtInner (v₁ s.toNNReal ω) =
        (v₁ s.toNNReal ω).hilbertSchmidtInner (v₂ s.toNNReal ω) := by
      simpa using ContinuousLinearMap.hilbertSchmidtInner_conj_symm
        (v₁ s.toNNReal ω) (v₂ s.toNNReal ω)
    rw [hsqp, hsqm, Pi.add_apply, Pi.add_apply, Pi.sub_apply, Pi.sub_apply,
      ContinuousLinearMap.hilbertSchmidtInner_add_left h1 h2 (h1.add h2),
      ContinuousLinearMap.hilbertSchmidtInner_add_right h1 h1 h2,
      ContinuousLinearMap.hilbertSchmidtInner_add_right h2 h1 h2,
      ContinuousLinearMap.hilbertSchmidtInner_sub_left h1 h2 (h1.sub h2),
      ContinuousLinearMap.hilbertSchmidtInner_sub_right h1 h1 h2,
      ContinuousLinearMap.hilbertSchmidtInner_sub_right h2 h1 h2, hsym]
    ring
  have h1_on (ω : Ω) := integrableOn_hilbertSchmidtNorm_sq_Ioo e (v₁ + v₂) (add_nonneg hR₁ hR₂)
    hp_prog hp_hs hp_bd (r := r) ω
  have h2_on (ω : Ω) := integrableOn_hilbertSchmidtNorm_sq_Ioo e (v₁ - v₂) (add_nonneg hR₁ hR₂)
    hm_prog hm_hs hm_bd (r := r) ω
  have heq_qv (ω : Ω) : ∫ s in Set.Ioo (0 : ℝ) (min (r : ℝ) (T : ℝ)),
      (v₁ s.toNNReal ω).hilbertSchmidtInner (v₂ s.toNNReal ω) =
      (1 / 4 : ℝ) * (cylindricalQuadVar (v₁ + v₂) T r ω - cylindricalQuadVar (v₁ - v₂) T r ω) := by
    rw [setIntegral_congr_fun measurableSet_Ioo (hpol ω), integral_const_mul,
      integral_sub (h1_on ω) (h2_on ω), cylindricalQuadVar_apply, cylindricalQuadVar_apply]
  refine ⟨fun ω ↦ IntegrableOn.congr_fun (((h1_on ω).sub (h2_on ω)).const_mul (1 / 4 : ℝ))
      (fun s hs ↦ (hpol ω s hs).symm) measurableSet_Ioo, heq_qv, ?_⟩
  rw [show (fun ω ↦ ∫ s in Set.Ioo (0 : ℝ) (min (r : ℝ) (T : ℝ)),
      (v₁ s.toNNReal ω).hilbertSchmidtInner (v₂ s.toNNReal ω)) = fun ω ↦
      (1 / 4 : ℝ) * (cylindricalQuadVar (v₁ + v₂) T r ω -
        cylindricalQuadVar (v₁ - v₂) T r ω) from funext heq_qv]
  exact ((integrable_cylindricalQuadVar_of_hsNorm_le e (v₁ + v₂) (add_nonneg hR₁ hR₂)
      hp_prog hp_hs hp_bd).sub
    (integrable_cylindricalQuadVar_of_hsNorm_le e (v₁ - v₂) (add_nonneg hR₁ hR₂)
      hm_prog hm_hs hm_bd)).const_mul _

private lemma tendsto_abs_elemIntegral_sub_zero {Ω κ U : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
    [TopologicalSpace.SeparableSpace U]
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {β : κ → ℝ≥0 → Ω → ℝ}
    (hβ : IsNormalCylindricalBrownian ℱ β P) (e : HilbertBasis κ ℝ U) (T r : ℝ≥0)
    {v : ℝ≥0 → Ω → (U →L[ℝ] ℝ)} {M_v : ℝ≥0 → Ω → ℝ}
    (hMv : IsCylindricalHSWienerIntegral ℱ P β e T v M_v)
    {M : ℕ → ℕ} {F : ℕ → Finset κ} {σ : ℕ → ℕ → ℝ≥0} {vΨ : ℕ → ℕ → Ω → (U →L[ℝ] ℝ)}
    (hσ : ∀ m, StrictMonoOn (σ m) (Set.Iic (M m)))
    (hv_m : ∀ m, ∀ j < M m, ∀ k ∈ F m, StronglyMeasurable[ℱ (σ m j)] (fun ω ↦ vΨ m j ω (e k)))
    (hv_2 : ∀ m, ∀ j < M m, ∀ k ∈ F m, MemLp (fun ω ↦ vΨ m j ω (e k)) 2 P)
    (hv_lim : Tendsto (fun m ↦ ∫ ω, (∫ s in Set.Icc (0 : ℝ) T, (v s.toNNReal ω -
      hsStepApprox e (F m) (σ m) (vΨ m) (M m) s ω).hilbertSchmidtNorm ^ 2) ∂P) atTop (𝓝 0)) :
    Tendsto (fun m ↦ ∫ ω, |cylindricalElemIntegral e β (fun i ↦ min (σ m i) (min r T))
      (vΨ m) (F m) (M m) ω - M_v (min r T) ω| ∂P) atTop (𝓝 0) := by
  let _ : IsProbabilityMeasure P := hβ.isProbabilityMeasure
  let vM (m : ℕ) (ω : Ω) : ℝ :=
    cylindricalElemIntegral e β (fun i ↦ min (σ m i) (min r T)) (vΨ m) (F m) (M m) ω
  have hv_r : Tendsto (fun m ↦ ∫ ω, (∫ s in Set.Icc (0 : ℝ) (min r T : ℝ≥0),
      (v s.toNNReal ω - hsStepApprox e (F m) (σ m) (vΨ m) (M m) s ω).hilbertSchmidtNorm ^ 2)
      ∂P) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ ↦ integral_nonneg fun _ ↦
      setIntegral_nonneg measurableSet_Icc fun _ _ ↦ sq_nonneg _) (fun m ↦ ?_) hv_lim
    have h1 := integrable_hs_sub_stepApprox e (min_le_right r T) hMv.isStronglyProgressiveOn
      (fun _ ht ↦ hMv.isHilbertSchmidt ht) hMv.ae_integrableOn_hilbertSchmidtNorm_sq
      hMv.integrable_integral_hilbertSchmidtNorm_sq (hσ m).monotoneOn (hv_m m) (hv_2 m)
    have h2 := integrable_hs_sub_stepApprox e le_rfl hMv.isStronglyProgressiveOn
      (fun _ ht ↦ hMv.isHilbertSchmidt ht) hMv.ae_integrableOn_hilbertSchmidtNorm_sq
      hMv.integrable_integral_hilbertSchmidtNorm_sq (hσ m).monotoneOn (hv_m m) (hv_2 m)
    refine integral_mono_ae h1.2 h2.2 (h2.1.mono fun ω hω ↦ setIntegral_mono_set hω
      (Eventually.of_forall fun _ ↦ sq_nonneg _)
      (Eventually.of_forall (Icc_subset_Icc_right (NNReal.coe_le_coe.mpr (min_le_right r T)))))
  have hv_sq := hMv.tendsto_elemIntegral (min_le_right r T)
    (fun m ↦ (hσ m).monotoneOn) hv_m hv_2 hv_r
  refine Metric.tendsto_atTop.mpr fun ε hε ↦ ?_
  let δ : ℝ := ε / 2; have hδ : 0 < δ := half_pos hε
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (hv_sq.const_mul (4 * δ)⁻¹) δ hδ
  refine ⟨N, fun m hm ↦ ?_⟩
  have hvM_mem := (hβ.isCylindricalPreBrownian.memLp_and_integral_cylindricalElemIntegral_min
    e (min r T) (hσ m).monotoneOn (hv_m m) (hv_2 m)).1
  have hMv_mem := hMv.hasContinuousSupMoment.memLp_eval (min_le_right r T)
  have h1_int : Integrable (fun ω ↦ |vM m ω - M_v (min r T) ω|) P :=
    ((hvM_mem.sub hMv_mem).norm.integrable one_le_two).congr (Eventually.of_forall fun _ ↦ rfl)
  have h2_int : Integrable (fun ω ↦ ‖vM m ω - M_v (min r T) ω‖ ^ 2) P :=
    (hvM_mem.sub hMv_mem).norm.integrable_sq
  have hpt (ω : Ω) :
      |vM m ω - M_v (min r T) ω| ≤ δ + (4 * δ)⁻¹ * ‖vM m ω - M_v (min r T) ω‖ ^ 2 := by
    have hsq := sq_nonneg (2 * δ - ‖vM m ω - M_v (min r T) ω‖)
    have hne : (4 * δ : ℝ) ≠ 0 := by positivity
    rw [Real.norm_eq_abs] at hsq ⊢
    calc |vM m ω - M_v (min r T) ω|
        = (4 * δ)⁻¹ * (4 * δ * |vM m ω - M_v (min r T) ω|) := by field_simp [hne]
      _ ≤ (4 * δ)⁻¹ * (4 * δ ^ 2 + |vM m ω - M_v (min r T) ω| ^ 2) :=
          mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
      _ = δ + (4 * δ)⁻¹ * |vM m ω - M_v (min r T) ω| ^ 2 := by field_simp [hne]
  have hle : ∫ ω, |vM m ω - M_v (min r T) ω| ∂P ≤
      δ + (4 * δ)⁻¹ * ∫ ω, ‖vM m ω - M_v (min r T) ω‖ ^ 2 ∂P := by
    have hadd := integral_add (integrable_const δ) (h2_int.const_mul (4 * δ)⁻¹)
    simp only [integral_const, probReal_univ, one_smul, integral_const_mul] at hadd
    rw [← hadd]; exact integral_mono h1_int ((integrable_const δ).add (h2_int.const_mul _)) hpt
  have hlt : (4 * δ)⁻¹ * ∫ ω, ‖vM m ω - M_v (min r T) ω‖ ^ 2 ∂P < δ := by
    have h0 := hN m hm; simp only [mul_zero, Real.dist_eq, sub_zero] at h0
    rwa [abs_of_nonneg (mul_nonneg (by positivity) (integral_nonneg fun _ ↦ sq_nonneg _))] at h0
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ abs_nonneg _)]
  dsimp [δ] at hle hlt; linarith

private lemma memLp_two_complexCylindricalExp_step {Ω κ U : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {β : κ → ℝ≥0 → Ω → ℝ}
    (hβ : IsNormalCylindricalBrownian ℱ β P) (e : HilbertBasis κ ℝ U)
    {T : ℝ≥0} {M₀ : ℕ} (G : Finset κ) {σ₀ : ℕ → ℝ≥0}
    (hσ₀ : StrictMonoOn σ₀ (Set.Iic M₀)) (hσ₀T : ∀ i ≤ M₀, σ₀ i ≤ T)
    {uΨ wΨ : ℕ → Ω → (U →L[ℝ] ℝ)}
    (hu_m : ∀ j < M₀, ∀ k ∈ G, StronglyMeasurable[ℱ (σ₀ j)] (fun ω ↦ uΨ j ω (e k)))
    (hw_m : ∀ j < M₀, ∀ k ∈ G, StronglyMeasurable[ℱ (σ₀ j)] (fun ω ↦ wΨ j ω (e k)))
    {R₁ R₂ : ℝ} (hR₁ : 0 ≤ R₁) (hR₂ : 0 ≤ R₂)
    (hu_bd : ∀ j < M₀, ∀ ω, ∑ k ∈ G, (uΨ j ω (e k)) ^ 2 ≤ R₁ ^ 2)
    (hw_bd : ∀ j < M₀, ∀ ω, ∑ k ∈ G, (wΨ j ω (e k)) ^ 2 ≤ R₂ ^ 2) (t : ℝ≥0) :
    let uS : ℝ≥0 → Ω → (U →L[ℝ] ℝ) := fun s ω ↦ hsStepApprox e G σ₀ uΨ M₀ (s : ℝ) ω
    let wS : ℝ≥0 → Ω → (U →L[ℝ] ℝ) := fun s ω ↦ hsStepApprox e G σ₀ wΨ M₀ (s : ℝ) ω
    let uM : ℝ≥0 → Ω → ℝ :=
      fun r ω ↦ cylindricalElemIntegral e β (fun i ↦ min (σ₀ i) (min r T)) uΨ G M₀ ω
    let wM : ℝ≥0 → Ω → ℝ :=
      fun r ω ↦ cylindricalElemIntegral e β (fun i ↦ min (σ₀ i) (min r T)) wΨ G M₀ ω
    MemLp (complexCylindricalExp uM wM uS wS T t) 2 P ∧
      ∫ ω, ‖complexCylindricalExp uM wM uS wS T t ω‖ ^ 2 ∂P ≤
        Real.exp (R₁ ^ 2 * T + R₂ ^ 2 * T) := by
  intro uS wS uM wM
  have hstep := martingale_complexCylindricalExp_step hβ e G hσ₀.monotoneOn hσ₀T hu_m hw_m
    hR₁ hR₂ hu_bd hw_bd
  obtain ⟨hmem_E, hbd_E⟩ := cylindricalStochasticExp_memLp_step hβ e G hσ₀.monotoneOn hσ₀T
    hu_m hR₁ hu_bd (by norm_num : (1 : ℝ) ≤ 2) t
  have h2_eq : (ENNReal.ofReal 2 : ℝ≥0∞) = 2 := by norm_num
  have hmem_E2 : MemLp (cylindricalStochasticExp uM uS T t) 2 P := h2_eq ▸ hmem_E
  have hE2_int : Integrable (fun ω ↦ cylindricalStochasticExp uM uS T t ω ^ 2) P :=
    ((memLp_two_iff_integrable_sq_norm hmem_E2.aestronglyMeasurable).mp hmem_E2).congr
      (Eventually.of_forall fun ω ↦ by
        dsimp only; rw [Real.norm_of_nonneg (cylindricalStochasticExp_nonneg uM uS T t ω)])
  have hwS_norm_le := (hsStepApprox_isStronglyProgressiveOn_and_norm_le e (T := T) G
    hσ₀.monotoneOn hw_m hR₂ hw_bd).2
  have hqw_le (ω : Ω) : cylindricalQuadVar wS T t ω ≤ R₂ ^ 2 * T := by
    have hint := integrableOn_hilbertSchmidtNorm_sq_hsStepApprox e G σ₀ wΨ M₀ (min t T) ω
    rw [NNReal.coe_min] at hint
    have hsm : IntegrableOn (fun s : ℝ ↦ (wS s.toNNReal ω).hilbertSchmidtNorm ^ 2)
        (Set.Ioo (0 : ℝ) (min (t : ℝ) (T : ℝ))) volume :=
      (hint.mono_set Ioo_subset_Icc_self).congr_fun (fun s hs ↦ by
        simp [wS, Real.coe_toNNReal s hs.1.le]) measurableSet_Ioo
    exact (cylindricalQuadVar_le_mul_min hsm fun s hs ↦ by
      dsimp only [wS]; rw [Real.coe_toNNReal s hs.1.le]; exact hwS_norm_le s ω).trans
      (mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr (min_le_right _ _)) (sq_nonneg R₂))
  have hpt (ω : Ω) : ‖complexCylindricalExp uM wM uS wS T t ω‖ ^ 2 ≤
      Real.exp (R₂ ^ 2 * T) * cylindricalStochasticExp uM uS T t ω ^ 2 := by
    rw [norm_complexCylindricalExp, mul_pow, ← Real.exp_nat_mul,
      show (2 : ℕ) * ((1 / 2 : ℝ) * cylindricalQuadVar wS T t ω) =
        cylindricalQuadVar wS T t ω by norm_num; ring, mul_comm]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (hqw_le ω)) (sq_nonneg _)
  have hsm := (hstep.1 t).aestronglyMeasurable
  have hsq_int : Integrable (fun ω ↦ ‖complexCylindricalExp uM wM uS wS T t ω‖ ^ 2) P :=
    (hE2_int.const_mul (Real.exp (R₂ ^ 2 * T))).mono' (hsm.norm.pow 2)
      (Eventually.of_forall fun ω ↦ by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hpt ω)
  refine ⟨(memLp_two_iff_integrable_sq_norm hsm).mpr hsq_int, ?_⟩
  have hE2_le : ∫ ω, cylindricalStochasticExp uM uS T t ω ^ 2 ∂P ≤ Real.exp (R₁ ^ 2 * T) :=
    (by simpa only [Real.rpow_two] using hbd_E :
        ∫ ω, cylindricalStochasticExp uM uS T t ω ^ (2 : ℕ) ∂P ≤ _).trans
      (Real.exp_le_exp.mpr (by
        norm_num; exact mul_le_mul_of_nonneg_left (min_le_right _ _) (sq_nonneg R₁)))
  calc ∫ ω, ‖complexCylindricalExp uM wM uS wS T t ω‖ ^ 2 ∂P
      ≤ Real.exp (R₂ ^ 2 * T) * ∫ ω, cylindricalStochasticExp uM uS T t ω ^ 2 ∂P :=
        (integral_mono hsq_int (hE2_int.const_mul _) hpt).trans_eq (integral_const_mul _ _)
    _ ≤ Real.exp (R₁ ^ 2 * T + R₂ ^ 2 * T) := by
        rw [add_comm, Real.exp_add]
        exact mul_le_mul_of_nonneg_left hE2_le (Real.exp_pos _).le

private lemma tendsto_integral_abs_sub_zero_of_hsStepApprox {Ω κ U : Type*}
    {mΩ : MeasurableSpace Ω} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
    [TopologicalSpace.SeparableSpace U]
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {β : κ → ℝ≥0 → Ω → ℝ}
    (hβ : IsNormalCylindricalBrownian ℱ β P) (e : HilbertBasis κ ℝ U) (T : ℝ≥0)
    {M : ℕ → ℕ} {F : ℕ → Finset κ} {σ : ℕ → ℕ → ℝ≥0}
    (hσ : ∀ m, StrictMonoOn (σ m) (Set.Iic (M m)))
    (v : ℝ≥0 → Ω → (U →L[ℝ] ℝ)) (hv_prog : IsStronglyProgressiveOn ℱ T v)
    (hv_hs : ∀ s ≤ T, ∀ ω, (v s ω).IsHilbertSchmidt)
    (hv_ae : ∀ᵐ ω ∂P, IntegrableOn (fun s : ℝ ↦ (v s.toNNReal ω).hilbertSchmidtNorm ^ 2) (Icc 0 T))
    (hv_int : Integrable (fun ω ↦ ∫ s in Icc (0 : ℝ) T, (v s.toNNReal ω).hilbertSchmidtNorm ^ 2) P)
    {vΨ : ℕ → ℕ → Ω → (U →L[ℝ] ℝ)}
    (hv_m : ∀ m, ∀ j < M m, ∀ k ∈ F m, StronglyMeasurable[ℱ (σ m j)] (fun ω ↦ vΨ m j ω (e k)))
    (hv_2 : ∀ m, ∀ j < M m, ∀ k ∈ F m, MemLp (fun ω ↦ vΨ m j ω (e k)) 2 P)
    (hv_lim : Tendsto (fun m ↦ ∫ ω, (∫ s in Set.Icc (0 : ℝ) T,
      (v s.toNNReal ω - hsStepApprox e (F m) (σ m) (vΨ m) (M m) s ω).hilbertSchmidtNorm ^ 2)
      ∂P) atTop (𝓝 0))
    {C_fac : ℝ} (hC_fac : 0 ≤ C_fac) {g₁ g₂ : ℕ → Ω → ℝ}
    (hg₁_int : ∀ m, Integrable (g₁ m) P) (hg₂_int : ∀ m, Integrable (g₂ m) P)
    (hpt_bd : ∀ m, ∀ᵐ ω ∂P, |g₁ m ω - g₂ m ω| ≤ C_fac * ∫ s in Set.Icc (0 : ℝ) T,
      (v s.toNNReal ω - hsStepApprox e (F m) (σ m) (vΨ m) (M m) s ω).hilbertSchmidtNorm) :
    Tendsto (fun m ↦ ∫ ω, |g₁ m ω - g₂ m ω| ∂P) atTop (𝓝 0) := by
  let _ : IsProbabilityMeasure P := hβ.isProbabilityMeasure
  refine Metric.tendsto_atTop.mpr fun ε hε ↦ ?_
  rcases eq_or_lt_of_le hC_fac with rfl | hC_pos
  · exact ⟨0, fun m _ ↦ by
      have h0 : ∫ ω, |g₁ m ω - g₂ m ω| ∂P = 0 := integral_eq_zero_of_ae
        ((hpt_bd m).mono fun ω hω ↦ le_antisymm (by simpa using hω) (abs_nonneg _))
      simpa [h0] using hε⟩
  · let δ : ℝ := ε / (2 * C_fac * (T + 1))
    have hδ : 0 < δ := by positivity
    have hinv_lim : Tendsto (fun m ↦ (C_fac * (4 * δ)⁻¹) * ∫ ω, (∫ s in Set.Icc (0 : ℝ) T,
        (v s.toNNReal ω - hsStepApprox e (F m) (σ m) (vΨ m) (M m) s ω).hilbertSchmidtNorm ^ 2)
        ∂P) atTop (𝓝 0) := by simpa using hv_lim.const_mul (C_fac * (4 * δ)⁻¹)
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hinv_lim (ε / 2) (half_pos hε)
    refine ⟨N, fun m hm ↦ ?_⟩
    obtain ⟨hsub_ae, hsub_int⟩ := integrable_hs_sub_stepApprox e le_rfl hv_prog hv_hs
      hv_ae hv_int (hσ m).monotoneOn (hv_m m) (hv_2 m)
    have hdom_int : Integrable (fun ω ↦ C_fac * δ * T + (C_fac * (4 * δ)⁻¹) *
        ∫ s in Set.Icc (0 : ℝ) T, (v s.toNNReal ω -
          hsStepApprox e (F m) (σ m) (vΨ m) (M m) s ω).hilbertSchmidtNorm ^ 2) P :=
      (integrable_const _).add (hsub_int.const_mul _)
    have hle_int : ∫ ω, |g₁ m ω - g₂ m ω| ∂P ≤ C_fac * δ * T +
        (C_fac * (4 * δ)⁻¹) * ∫ ω, (∫ s in Set.Icc (0 : ℝ) T,
          (v s.toNNReal ω - hsStepApprox e (F m) (σ m) (vΨ m) (M m) s ω).hilbertSchmidtNorm
            ^ 2) ∂P := by
      have heq_r : ∫ ω, (C_fac * δ * T + (C_fac * (4 * δ)⁻¹) *
          ∫ s in Set.Icc (0 : ℝ) T, (v s.toNNReal ω -
            hsStepApprox e (F m) (σ m) (vΨ m) (M m) s ω).hilbertSchmidtNorm ^ 2) ∂P =
          C_fac * δ * T + (C_fac * (4 * δ)⁻¹) * ∫ ω, (∫ s in Set.Icc (0 : ℝ) T, (v s.toNNReal ω -
            hsStepApprox e (F m) (σ m) (vΨ m) (M m) s ω).hilbertSchmidtNorm ^ 2) ∂P := by
        rw [integral_add (integrable_const _) (hsub_int.const_mul _), integral_const,
          probReal_univ, one_smul, integral_const_mul]
      rw [← heq_r]
      refine integral_mono_ae ((hg₁_int m).sub (hg₂_int m)).abs hdom_int ?_
      filter_upwards [hpt_bd m, hsub_ae] with ω hω_bd hω_sub
      have hpt_am (x : ℝ) : x ≤ δ + (4 * δ)⁻¹ * x ^ 2 := by
        have hne : (4 * δ : ℝ) ≠ 0 := by positivity
        field_simp [hne]; nlinarith [sq_nonneg (2 * δ - x)]
      have hsm_s : AEStronglyMeasurable (fun s : ℝ ↦ (v s.toNNReal ω -
          hsStepApprox e (F m) (σ m) (vΨ m) (M m) s ω).hilbertSchmidtNorm)
          (volume.restrict (Set.Icc (0 : ℝ) T)) := by
        rw [show (fun s : ℝ ↦ (v s.toNNReal ω -
            hsStepApprox e (F m) (σ m) (vΨ m) (M m) s ω).hilbertSchmidtNorm) =
            fun s : ℝ ↦ Real.sqrt ((v s.toNNReal ω -
              hsStepApprox e (F m) (σ m) (vΨ m) (M m) s ω).hilbertSchmidtNorm ^ 2) from
          funext fun _ ↦ (Real.sqrt_sq (ContinuousLinearMap.hilbertSchmidtNorm_nonneg _)).symm]
        exact Real.continuous_sqrt.comp_aestronglyMeasurable hω_sub.aestronglyMeasurable
      have h1_s : IntegrableOn (fun s : ℝ ↦ (v s.toNNReal ω -
          hsStepApprox e (F m) (σ m) (vΨ m) (M m) s ω).hilbertSchmidtNorm)
          (Set.Icc (0 : ℝ) T) volume :=
        ((integrableOn_const (C := δ) (hs := measure_Icc_lt_top.ne)).add
          (hω_sub.const_mul (4 * δ)⁻¹)).mono' hsm_s
          (ae_restrict_of_forall_mem measurableSet_Icc fun s _ ↦ by
            rw [Real.norm_of_nonneg (ContinuousLinearMap.hilbertSchmidtNorm_nonneg _)]
            exact hpt_am _)
      have hrhs_s : ∫ s in Set.Icc (0 : ℝ) T, (δ + (4 * δ)⁻¹ * (v s.toNNReal ω -
          hsStepApprox e (F m) (σ m) (vΨ m) (M m) s ω).hilbertSchmidtNorm ^ 2) =
          δ * T + (4 * δ)⁻¹ * ∫ s in Set.Icc (0 : ℝ) T, (v s.toNNReal ω -
            hsStepApprox e (F m) (σ m) (vΨ m) (M m) s ω).hilbertSchmidtNorm ^ 2 := by
        rw [integral_add (integrableOn_const (hs := measure_Icc_lt_top.ne))
          (hω_sub.const_mul _), setIntegral_const, smul_eq_mul, Measure.real_def,
          Real.volume_Icc, ENNReal.toReal_ofReal (sub_nonneg.mpr T.coe_nonneg), sub_zero,
          mul_comm δ (T : ℝ), integral_const_mul]
      have hIcc_bd := (setIntegral_mono_on h1_s ((integrableOn_const
        (hs := measure_Icc_lt_top.ne)).add (hω_sub.const_mul _)) measurableSet_Icc
        fun s _ ↦ hpt_am _).trans_eq hrhs_s
      exact hω_bd.trans (mul_le_mul_of_nonneg_left hIcc_bd hC_fac) |>.trans_eq (by ring)
    have hT_lt : C_fac * δ * T < ε / 2 := by
      dsimp [δ]
      rw [show C_fac * (ε / (2 * C_fac * ((T : ℝ) + 1))) * (T : ℝ) =
          (ε / 2) * ((T : ℝ) / ((T : ℝ) + 1)) by field_simp [hC_pos.ne']]
      exact mul_lt_of_lt_one_right (half_pos hε) ((div_lt_one (by positivity)).mpr (lt_add_one _))
    have h0 := hN m hm
    simp only [Real.dist_eq, sub_zero] at h0
    rw [abs_of_nonneg (mul_nonneg (by positivity)
      (integral_nonneg fun _ ↦ setIntegral_nonneg measurableSet_Icc fun _ _ ↦ sq_nonneg _))]
      at h0
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ abs_nonneg _)]
    linarith

private lemma ae_integrableOn_hs_sub_stepApprox_Icc {Ω κ U : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
    [TopologicalSpace.SeparableSpace U]
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} (e : HilbertBasis κ ℝ U) (T : ℝ≥0)
    {M : ℕ → ℕ} {F : ℕ → Finset κ} {σ : ℕ → ℕ → ℝ≥0}
    (hσ : ∀ m, StrictMonoOn (σ m) (Set.Iic (M m)))
    (v : ℝ≥0 → Ω → (U →L[ℝ] ℝ)) {M_v : ℝ≥0 → Ω → ℝ} {R : ℝ} (hR : 0 ≤ R)
    (hv_bd : ∀ s ≤ T, ∀ ω, (v s ω).hilbertSchmidtNorm ≤ R)
    {β : κ → ℝ≥0 → Ω → ℝ} (hMv : IsCylindricalHSWienerIntegral ℱ P β e T v M_v)
    {vΨ : ℕ → ℕ → Ω → (U →L[ℝ] ℝ)} (m : ℕ)
    (hv_m : ∀ j < M m, ∀ k ∈ F m, StronglyMeasurable[ℱ (σ m j)] (fun ω ↦ vΨ m j ω (e k)))
    (hv_2 : ∀ j < M m, ∀ k ∈ F m, MemLp (fun ω ↦ vΨ m j ω (e k)) 2 P)
    (hv_c_bd : ∀ j < M m, ∀ ω, ∑ k ∈ F m, (vΨ m j ω (e k)) ^ 2 ≤ R ^ 2) :
    ∀ᵐ ω ∂P, IntegrableOn (fun s : ℝ ↦
      (v s.toNNReal ω - hsStepApprox e (F m) (σ m) (vΨ m) (M m) s ω).hilbertSchmidtNorm)
      (Set.Icc (0 : ℝ) T) volume := by
  have h_vm_bd := (hsStepApprox_isStronglyProgressiveOn_and_norm_le e (T := T) (F m)
    (hσ m).monotoneOn hv_m hR hv_c_bd).2
  refine (integrable_hs_sub_stepApprox e le_rfl hMv.isStronglyProgressiveOn
    (fun _ ht ↦ hMv.isHilbertSchmidt ht) hMv.ae_integrableOn_hilbertSchmidtNorm_sq
    hMv.integrable_integral_hilbertSchmidtNorm_sq (hσ m).monotoneOn hv_m hv_2).1.mono
    fun ω hω ↦ ?_
  have hsm_s : AEStronglyMeasurable (fun s : ℝ ↦
      (v s.toNNReal ω - hsStepApprox e (F m) (σ m) (vΨ m) (M m) s ω).hilbertSchmidtNorm)
      (volume.restrict (Set.Icc (0 : ℝ) T)) :=
    Real.continuous_sqrt.comp_aestronglyMeasurable (hω.aestronglyMeasurable.congr
      (Eventually.of_forall fun _ ↦ rfl)) |>.congr (Eventually.of_forall fun s ↦
      Real.sqrt_sq (ContinuousLinearMap.hilbertSchmidtNorm_nonneg _))
  refine (integrableOn_const (C := 2 * R) (hs := measure_Icc_lt_top.ne)).mono' hsm_s
    (ae_restrict_of_forall_mem measurableSet_Icc fun s hs ↦ ?_)
  have hsT : s.toNNReal ≤ T := Real.toNNReal_le_iff_le_coe.mpr hs.2
  rw [Real.norm_of_nonneg (ContinuousLinearMap.hilbertSchmidtNorm_nonneg _)]
  have hn : (-(hsStepApprox e (F m) (σ m) (vΨ m) (M m) s ω)).hilbertSchmidtNorm =
      (hsStepApprox e (F m) (σ m) (vΨ m) (M m) s ω).hilbertSchmidtNorm := by
    rw [← zero_sub (hsStepApprox e (F m) (σ m) (vΨ m) (M m) s ω), hilbertSchmidtNorm_sub_comm,
      sub_zero]
  exact (hilbertSchmidtNorm_add_le e (hMv.isHilbertSchmidt hsT ω)
    (hsStepApprox_isHilbertSchmidt e _ _ _ _ _ ω).neg).trans (by
      rw [hn]; linarith [hv_bd _ hsT ω, h_vm_bd s ω])

private lemma tendsto_integral_abs_quadVar_step_sub_zero {Ω κ U : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
    [TopologicalSpace.SeparableSpace U]
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {β : κ → ℝ≥0 → Ω → ℝ}
    (hβ : IsNormalCylindricalBrownian ℱ β P) (e : HilbertBasis κ ℝ U) (T r : ℝ≥0)
    {M : ℕ → ℕ} {F : ℕ → Finset κ} {σ : ℕ → ℕ → ℝ≥0}
    (hσ : ∀ m, StrictMonoOn (σ m) (Set.Iic (M m)))
    (v : ℝ≥0 → Ω → (U →L[ℝ] ℝ)) {M_v : ℝ≥0 → Ω → ℝ} {R : ℝ} (hR : 0 ≤ R)
    (hv_bd : ∀ s ≤ T, ∀ ω, (v s ω).hilbertSchmidtNorm ≤ R)
    (hMv : IsCylindricalHSWienerIntegral ℱ P β e T v M_v)
    {vΨ : ℕ → ℕ → Ω → (U →L[ℝ] ℝ)}
    (hv_m : ∀ m, ∀ j < M m, ∀ k ∈ F m, StronglyMeasurable[ℱ (σ m j)] (fun ω ↦ vΨ m j ω (e k)))
    (hv_2 : ∀ m, ∀ j < M m, ∀ k ∈ F m, MemLp (fun ω ↦ vΨ m j ω (e k)) 2 P)
    (hv_c_bd : ∀ m, ∀ j < M m, ∀ ω, ∑ k ∈ F m, (vΨ m j ω (e k)) ^ 2 ≤ R ^ 2)
    (hv_lim : Tendsto (fun m ↦ ∫ ω, (∫ s in Set.Icc (0 : ℝ) T,
      (v s.toNNReal ω - hsStepApprox e (F m) (σ m) (vΨ m) (M m) s ω).hilbertSchmidtNorm ^ 2)
      ∂P) atTop (𝓝 0)) :
    Tendsto (fun m ↦ ∫ ω,
      |cylindricalQuadVar (fun s ω ↦ hsStepApprox e (F m) (σ m) (vΨ m) (M m) s ω) T r ω -
        cylindricalQuadVar v T r ω| ∂P) atTop (𝓝 0) := by
  let _ : IsProbabilityMeasure P := hβ.isProbabilityMeasure
  let vS (m : ℕ) : ℝ≥0 → Ω → (U →L[ℝ] ℝ) :=
    fun s ω ↦ hsStepApprox e (F m) (σ m) (vΨ m) (M m) s ω
  have hqv_step_int (m : ℕ) :
      IsStronglyProgressiveOn ℱ T (vS m) ∧ (∀ s ≤ T, ∀ ω, (vS m s ω).hilbertSchmidtNorm ≤ R) :=
    have h := hsStepApprox_isStronglyProgressiveOn_and_norm_le e (F m) (hσ m).monotoneOn
      (hv_m m) hR (hv_c_bd m)
    ⟨h.1, fun s _ ω ↦ h.2 (s : ℝ) ω⟩
  refine tendsto_integral_abs_sub_zero_of_hsStepApprox hβ e T hσ v hMv.isStronglyProgressiveOn
    (fun _ ht ↦ hMv.isHilbertSchmidt ht) hMv.ae_integrableOn_hilbertSchmidtNorm_sq
    hMv.integrable_integral_hilbertSchmidtNorm_sq hv_m hv_2 hv_lim (by positivity : 0 ≤ 2 * R)
    (fun m ↦ integrable_cylindricalQuadVar_of_hsNorm_le e (vS m) hR (hqv_step_int m).1
      (fun _ _ ω ↦ hsStepApprox_isHilbertSchmidt e _ _ _ _ _ ω) (hqv_step_int m).2)
    (fun _ ↦ integrable_cylindricalQuadVar_of_hsNorm_le e v hR hMv.isStronglyProgressiveOn
      (fun _ ht ↦ hMv.isHilbertSchmidt ht) hv_bd) fun m ↦ ?_
  filter_upwards [ae_integrableOn_hs_sub_stepApprox_Icc e T hσ v hR hv_bd hMv m
    (hv_m m) (hv_2 m) (hv_c_bd m)] with ω hdom_Icc
  have hi1 := integrableOn_hilbertSchmidtNorm_sq_Ioo e (vS m) hR (hqv_step_int m).1
    (fun _ _ ω ↦ hsStepApprox_isHilbertSchmidt e _ _ _ _ _ ω) (hqv_step_int m).2 (r := r) ω
  have hi2 := integrableOn_hilbertSchmidtNorm_sq_Ioo e v hR hMv.isStronglyProgressiveOn
    (fun _ ht ↦ hMv.isHilbertSchmidt ht) hv_bd (r := r) ω
  rw [cylindricalQuadVar_apply, cylindricalQuadVar_apply, ← Real.norm_eq_abs,
    ← integral_sub hi1 hi2]
  have hsub_Icc : Set.Ioo (0 : ℝ) (min (r : ℝ) (T : ℝ)) ⊆ Set.Icc (0 : ℝ) T :=
    fun s hs ↦ ⟨hs.1.le, hs.2.le.trans (min_le_right _ _)⟩
  refine (norm_integral_le_integral_norm _).trans ?_
  refine (setIntegral_mono_on (hi1.sub hi2).norm ((hdom_Icc.mono_set hsub_Icc).const_mul (2 * R))
    measurableSet_Ioo fun s hs ↦ ?_).trans ?_
  · have hsT : s.toNNReal ≤ T := Real.toNNReal_le_iff_le_coe.mpr (hs.2.le.trans (min_le_right _ _))
    have hv_hs := hMv.isHilbertSchmidt hsT ω
    have hvm_hs := hsStepApprox_isHilbertSchmidt e (F m) (σ m) (vΨ m) (M m) s ω
    have hdiff_le : |(vS m s.toNNReal ω).hilbertSchmidtNorm - (v s.toNNReal ω).hilbertSchmidtNorm| ≤
        (v s.toNNReal ω - hsStepApprox e (F m) (σ m) (vΨ m) (M m) s ω).hilbertSchmidtNorm := by
      rw [show vS m s.toNNReal ω = hsStepApprox e (F m) (σ m) (vΨ m) (M m) s ω by
        simp [vS, Real.coe_toNNReal s hs.1.le]]
      have h1 := hilbertSchmidtNorm_add_le e (hv_hs.sub hvm_hs) hvm_hs
      have h2 := hilbertSchmidtNorm_add_le e (hvm_hs.sub hv_hs) hv_hs
      rw [sub_add_cancel] at h1 h2; rw [hilbertSchmidtNorm_sub_comm] at h2
      exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
    dsimp only [Pi.sub_apply]
    rw [Real.norm_eq_abs, sq_sub_sq, abs_mul,
      abs_of_nonneg (add_nonneg (ContinuousLinearMap.hilbertSchmidtNorm_nonneg _)
        (ContinuousLinearMap.hilbertSchmidtNorm_nonneg _))]
    exact mul_le_mul ((add_le_add ((hqv_step_int m).2 _ hsT ω) (hv_bd _ hsT ω)).trans_eq
      (two_mul R).symm) hdiff_le (abs_nonneg _) (by positivity)
  · rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (setIntegral_mono_set hdom_Icc
      (Eventually.of_forall fun _ ↦ ContinuousLinearMap.hilbertSchmidtNorm_nonneg _)
      (Eventually.of_forall hsub_Icc)) (by positivity)

private lemma tendsto_integral_abs_hsInner_left_zero {Ω κ U : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
    [TopologicalSpace.SeparableSpace U]
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {β : κ → ℝ≥0 → Ω → ℝ}
    (hβ : IsNormalCylindricalBrownian ℱ β P) (e : HilbertBasis κ ℝ U) (T r : ℝ≥0)
    {M : ℕ → ℕ} {F : ℕ → Finset κ} {σ : ℕ → ℕ → ℝ≥0}
    (hσ : ∀ m, StrictMonoOn (σ m) (Set.Iic (M m)))
    {u : ℝ≥0 → Ω → (U →L[ℝ] ℝ)} {M_u : ℝ≥0 → Ω → ℝ} {R₁ R₂ : ℝ} (hR₁ : 0 ≤ R₁) (hR₂ : 0 ≤ R₂)
    (hu_bd : ∀ s ≤ T, ∀ ω, (u s ω).hilbertSchmidtNorm ≤ R₁)
    (hMu : IsCylindricalHSWienerIntegral ℱ P β e T u M_u)
    {uΨ : ℕ → ℕ → Ω → (U →L[ℝ] ℝ)}
    (hu_m : ∀ m, ∀ j < M m, ∀ k ∈ F m, StronglyMeasurable[ℱ (σ m j)] (fun ω ↦ uΨ m j ω (e k)))
    (hu_2 : ∀ m, ∀ j < M m, ∀ k ∈ F m, MemLp (fun ω ↦ uΨ m j ω (e k)) 2 P)
    (hu_c_bd : ∀ m, ∀ j < M m, ∀ ω, ∑ k ∈ F m, (uΨ m j ω (e k)) ^ 2 ≤ R₁ ^ 2)
    (hu_lim : Tendsto (fun m ↦ ∫ ω, (∫ s in Set.Icc (0 : ℝ) T,
      (u s.toNNReal ω - hsStepApprox e (F m) (σ m) (uΨ m) (M m) s ω).hilbertSchmidtNorm ^ 2)
      ∂P) atTop (𝓝 0))
    (w : ℕ → ℝ≥0 → Ω → (U →L[ℝ] ℝ))
    (hw_prog : ∀ m, IsStronglyProgressiveOn ℱ T (w m))
    (hw_hs : ∀ m, ∀ s ≤ T, ∀ ω, (w m s ω).IsHilbertSchmidt)
    (hw_bd : ∀ m, ∀ s ≤ T, ∀ ω, (w m s ω).hilbertSchmidtNorm ≤ R₂) :
    let uS (m : ℕ) : ℝ≥0 → Ω → (U →L[ℝ] ℝ) :=
      fun s ω ↦ hsStepApprox e (F m) (σ m) (uΨ m) (M m) s ω
    (∀ m, Integrable (fun ω ↦ ∫ s in Set.Ioo (0 : ℝ) (min (r : ℝ) (T : ℝ)),
      (uS m s.toNNReal ω).hilbertSchmidtInner (w m s.toNNReal ω)) P) ∧
    (∀ m, Integrable (fun ω ↦ ∫ s in Set.Ioo (0 : ℝ) (min (r : ℝ) (T : ℝ)),
      (u s.toNNReal ω).hilbertSchmidtInner (w m s.toNNReal ω)) P) ∧
    Tendsto (fun m ↦ ∫ ω, |(∫ s in Set.Ioo (0 : ℝ) (min (r : ℝ) (T : ℝ)),
        (uS m s.toNNReal ω).hilbertSchmidtInner (w m s.toNNReal ω)) -
      ∫ s in Set.Ioo (0 : ℝ) (min (r : ℝ) (T : ℝ)),
        (u s.toNNReal ω).hilbertSchmidtInner (w m s.toNNReal ω)| ∂P) atTop (𝓝 0) := by
  intro uS
  let _ : IsProbabilityMeasure P := hβ.isProbabilityMeasure
  have hu_step_int (m : ℕ) :
      IsStronglyProgressiveOn ℱ T (uS m) ∧ (∀ s ≤ T, ∀ ω, (uS m s ω).hilbertSchmidtNorm ≤ R₁) :=
    have h := hsStepApprox_isStronglyProgressiveOn_and_norm_le e (F m) (hσ m).monotoneOn
      (hu_m m) hR₁ (hu_c_bd m)
    ⟨h.1, fun s _ ω ↦ h.2 (s : ℝ) ω⟩
  have h1_pair (m : ℕ) := hsInner_eq_polarization_and_integrable (P := P) e (uS m) (w m)
    hR₁ hR₂ (r := r) (hu_step_int m).1 (hw_prog m)
    (fun _ _ ω ↦ hsStepApprox_isHilbertSchmidt e _ _ _ _ _ ω) (hw_hs m)
    (hu_step_int m).2 (hw_bd m)
  have h2_pair (m : ℕ) := hsInner_eq_polarization_and_integrable (P := P) e u (w m)
    hR₁ hR₂ (r := r) hMu.isStronglyProgressiveOn (hw_prog m)
    (fun _ ht ↦ hMu.isHilbertSchmidt ht) (hw_hs m) hu_bd (hw_bd m)
  refine ⟨fun m ↦ (h1_pair m).2.2, fun m ↦ (h2_pair m).2.2, ?_⟩
  refine tendsto_integral_abs_sub_zero_of_hsStepApprox hβ e T hσ u hMu.isStronglyProgressiveOn
    (fun _ ht ↦ hMu.isHilbertSchmidt ht) hMu.ae_integrableOn_hilbertSchmidtNorm_sq
    hMu.integrable_integral_hilbertSchmidtNorm_sq hu_m hu_2 hu_lim hR₂
    (fun m ↦ (h1_pair m).2.2) (fun m ↦ (h2_pair m).2.2) fun m ↦ ?_
  filter_upwards [ae_integrableOn_hs_sub_stepApprox_Icc e T hσ u hR₁ hu_bd hMu m
    (hu_m m) (hu_2 m) (hu_c_bd m)] with ω hdom_Icc
  have hsub_Icc : Set.Ioo (0 : ℝ) (min (r : ℝ) (T : ℝ)) ⊆ Set.Icc (0 : ℝ) T :=
    fun s hs ↦ ⟨hs.1.le, hs.2.le.trans (min_le_right _ _)⟩
  rw [← Real.norm_eq_abs, ← integral_sub ((h1_pair m).1 ω) ((h2_pair m).1 ω)]
  refine (norm_integral_le_integral_norm _).trans ?_
  refine (setIntegral_mono_on (((h1_pair m).1 ω).sub ((h2_pair m).1 ω)).norm
    ((hdom_Icc.mono_set hsub_Icc).const_mul R₂) measurableSet_Ioo fun s hs ↦ ?_).trans ?_
  · have hsT : s.toNNReal ≤ T := Real.toNNReal_le_iff_le_coe.mpr (hs.2.le.trans (min_le_right _ _))
    dsimp only [Pi.sub_apply, uS]
    have hsm_hs := hsStepApprox_isHilbertSchmidt e (F m) (σ m) (uΨ m) (M m) s ω
    rw [Real.coe_toNNReal s hs.1.le, ← ContinuousLinearMap.hilbertSchmidtInner_sub_left
      hsm_hs (hMu.isHilbertSchmidt hsT ω) (hw_hs m _ hsT ω)]
    have hn := ContinuousLinearMap.norm_hilbertSchmidtInner_le
      (hsm_hs.sub (hMu.isHilbertSchmidt hsT ω)) (hw_hs m _ hsT ω)
    rw [hilbertSchmidtNorm_sub_comm, mul_comm] at hn
    exact hn.trans (mul_le_mul_of_nonneg_right (hw_bd m _ hsT ω)
      (ContinuousLinearMap.hilbertSchmidtNorm_nonneg _))
  · rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (setIntegral_mono_set hdom_Icc
      (Eventually.of_forall fun _ ↦ ContinuousLinearMap.hilbertSchmidtNorm_nonneg _)
      (Eventually.of_forall hsub_Icc)) hR₂

private lemma tendsto_integral_abs_hsInner_step_sub_zero {Ω κ U : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
    [TopologicalSpace.SeparableSpace U]
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {β : κ → ℝ≥0 → Ω → ℝ}
    (hβ : IsNormalCylindricalBrownian ℱ β P) (e : HilbertBasis κ ℝ U) (T r : ℝ≥0)
    {M : ℕ → ℕ} {F : ℕ → Finset κ} {σ : ℕ → ℕ → ℝ≥0}
    (hσ : ∀ m, StrictMonoOn (σ m) (Set.Iic (M m)))
    {u w : ℝ≥0 → Ω → (U →L[ℝ] ℝ)} {M_u M_w : ℝ≥0 → Ω → ℝ}
    {R₁ R₂ : ℝ} (hR₁ : 0 ≤ R₁) (hR₂ : 0 ≤ R₂)
    (hu_bd : ∀ s ≤ T, ∀ ω, (u s ω).hilbertSchmidtNorm ≤ R₁)
    (hw_bd : ∀ s ≤ T, ∀ ω, (w s ω).hilbertSchmidtNorm ≤ R₂)
    (hMu : IsCylindricalHSWienerIntegral ℱ P β e T u M_u)
    (hMw : IsCylindricalHSWienerIntegral ℱ P β e T w M_w)
    {uΨ wΨ : ℕ → ℕ → Ω → (U →L[ℝ] ℝ)}
    (hu_m : ∀ m, ∀ j < M m, ∀ k ∈ F m, StronglyMeasurable[ℱ (σ m j)] (fun ω ↦ uΨ m j ω (e k)))
    (hw_m : ∀ m, ∀ j < M m, ∀ k ∈ F m, StronglyMeasurable[ℱ (σ m j)] (fun ω ↦ wΨ m j ω (e k)))
    (hu_2 : ∀ m, ∀ j < M m, ∀ k ∈ F m, MemLp (fun ω ↦ uΨ m j ω (e k)) 2 P)
    (hw_2 : ∀ m, ∀ j < M m, ∀ k ∈ F m, MemLp (fun ω ↦ wΨ m j ω (e k)) 2 P)
    (hu_c_bd : ∀ m, ∀ j < M m, ∀ ω, ∑ k ∈ F m, (uΨ m j ω (e k)) ^ 2 ≤ R₁ ^ 2)
    (hw_c_bd : ∀ m, ∀ j < M m, ∀ ω, ∑ k ∈ F m, (wΨ m j ω (e k)) ^ 2 ≤ R₂ ^ 2)
    (hu_lim : Tendsto (fun m ↦ ∫ ω, (∫ s in Set.Icc (0 : ℝ) T,
      (u s.toNNReal ω - hsStepApprox e (F m) (σ m) (uΨ m) (M m) s ω).hilbertSchmidtNorm ^ 2)
      ∂P) atTop (𝓝 0))
    (hw_lim : Tendsto (fun m ↦ ∫ ω, (∫ s in Set.Icc (0 : ℝ) T,
      (w s.toNNReal ω - hsStepApprox e (F m) (σ m) (wΨ m) (M m) s ω).hilbertSchmidtNorm ^ 2)
      ∂P) atTop (𝓝 0)) :
    let uS (m : ℕ) : ℝ≥0 → Ω → (U →L[ℝ] ℝ) :=
      fun s ω ↦ hsStepApprox e (F m) (σ m) (uΨ m) (M m) s ω
    let wS (m : ℕ) : ℝ≥0 → Ω → (U →L[ℝ] ℝ) :=
      fun s ω ↦ hsStepApprox e (F m) (σ m) (wΨ m) (M m) s ω
    (∀ m, Integrable (fun ω ↦ (∫ s in Set.Ioo (0 : ℝ) (min (r : ℝ) (T : ℝ)),
      (uS m s.toNNReal ω).hilbertSchmidtInner (wS m s.toNNReal ω)) -
      ∫ s in Set.Ioo (0 : ℝ) (min (r : ℝ) (T : ℝ)),
        (u s.toNNReal ω).hilbertSchmidtInner (w s.toNNReal ω)) P) ∧
      Tendsto (fun m ↦ ∫ ω, |(∫ s in Set.Ioo (0 : ℝ) (min (r : ℝ) (T : ℝ)),
        (uS m s.toNNReal ω).hilbertSchmidtInner (wS m s.toNNReal ω)) -
        ∫ s in Set.Ioo (0 : ℝ) (min (r : ℝ) (T : ℝ)),
          (u s.toNNReal ω).hilbertSchmidtInner (w s.toNNReal ω)| ∂P) atTop (𝓝 0) := by
  intro uS wS
  have hw_step_int (m : ℕ) :
      IsStronglyProgressiveOn ℱ T (wS m) ∧ (∀ s ≤ T, ∀ ω, (wS m s ω).hilbertSchmidtNorm ≤ R₂) :=
    have h := hsStepApprox_isStronglyProgressiveOn_and_norm_le e (F m) (hσ m).monotoneOn
      (hw_m m) hR₂ (hw_c_bd m)
    ⟨h.1, fun s _ ω ↦ h.2 (s : ℝ) ω⟩
  obtain ⟨hI_uw_m_int, hI_mid_int, hI_1_L1⟩ := tendsto_integral_abs_hsInner_left_zero hβ e T r hσ
    hR₁ hR₂ hu_bd hMu hu_m hu_2 hu_c_bd hu_lim wS (fun m ↦ (hw_step_int m).1)
    (fun _ _ _ ω ↦ hsStepApprox_isHilbertSchmidt e _ _ _ _ _ ω) (fun m ↦ (hw_step_int m).2)
  obtain ⟨hI_mid_s_int, hI_uw_s_int, hI_2_s_L1⟩ := tendsto_integral_abs_hsInner_left_zero hβ e T r
    hσ hR₂ hR₁ hw_bd hMw hw_m hw_2 hw_c_bd hw_lim (fun _ ↦ u) (fun _ ↦ hMu.isStronglyProgressiveOn)
    (fun _ _ ht ↦ hMu.isHilbertSchmidt ht) (fun _ ↦ hu_bd)
  have hswap (A B : U →L[ℝ] ℝ) : A.hilbertSchmidtInner B = B.hilbertSchmidtInner A := by
    simpa using ContinuousLinearMap.hilbertSchmidtInner_conj_symm B A
  have hI_uw_int : Integrable (fun ω ↦ ∫ s in Set.Ioo (0 : ℝ) (min (r : ℝ) (T : ℝ)),
      (u s.toNNReal ω).hilbertSchmidtInner (w s.toNNReal ω)) P :=
    (hI_uw_s_int 0).congr (Eventually.of_forall fun ω ↦
      setIntegral_congr_fun measurableSet_Ioo fun _ _ ↦ hswap _ _)
  have hI_2_L1 : Tendsto (fun m ↦ ∫ ω, |(∫ s in Set.Ioo (0 : ℝ) (min (r : ℝ) (T : ℝ)),
        (u s.toNNReal ω).hilbertSchmidtInner (wS m s.toNNReal ω)) -
      ∫ s in Set.Ioo (0 : ℝ) (min (r : ℝ) (T : ℝ)),
        (u s.toNNReal ω).hilbertSchmidtInner (w s.toNNReal ω)| ∂P) atTop (𝓝 0) :=
    hI_2_s_L1.congr fun m ↦ integral_congr_ae (Eventually.of_forall fun ω ↦ by
      have heq1 : ∫ s in Set.Ioo (0 : ℝ) (min (r : ℝ) (T : ℝ)),
          (wS m s.toNNReal ω).hilbertSchmidtInner (u s.toNNReal ω) =
          ∫ s in Set.Ioo (0 : ℝ) (min (r : ℝ) (T : ℝ)),
          (u s.toNNReal ω).hilbertSchmidtInner (wS m s.toNNReal ω) :=
        setIntegral_congr_fun measurableSet_Ioo fun _ _ ↦ hswap _ _
      have heq2 : ∫ s in Set.Ioo (0 : ℝ) (min (r : ℝ) (T : ℝ)),
          (w s.toNNReal ω).hilbertSchmidtInner (u s.toNNReal ω) =
          ∫ s in Set.Ioo (0 : ℝ) (min (r : ℝ) (T : ℝ)),
          (u s.toNNReal ω).hilbertSchmidtInner (w s.toNNReal ω) :=
        setIntegral_congr_fun measurableSet_Ioo fun _ _ ↦ hswap _ _
      dsimp only; rw [heq1, heq2])
  refine ⟨fun m ↦ (hI_uw_m_int m).sub hI_uw_int, ?_⟩
  have hI1_int (m : ℕ) : Integrable (fun ω ↦ |(∫ s in Set.Ioo (0 : ℝ) (min (r : ℝ) (T : ℝ)),
      (uS m s.toNNReal ω).hilbertSchmidtInner (wS m s.toNNReal ω)) -
    ∫ s in Set.Ioo (0 : ℝ) (min (r : ℝ) (T : ℝ)),
      (u s.toNNReal ω).hilbertSchmidtInner (wS m s.toNNReal ω)|) P :=
    ((hI_uw_m_int m).sub (hI_mid_int m)).abs
  have hI2_int (m : ℕ) : Integrable (fun ω ↦ |(∫ s in Set.Ioo (0 : ℝ) (min (r : ℝ) (T : ℝ)),
      (u s.toNNReal ω).hilbertSchmidtInner (wS m s.toNNReal ω)) -
    ∫ s in Set.Ioo (0 : ℝ) (min (r : ℝ) (T : ℝ)),
      (u s.toNNReal ω).hilbertSchmidtInner (w s.toNNReal ω)|) P :=
    ((hI_mid_int m).sub hI_uw_int).abs
  have hsum_lim := hI_1_L1.add hI_2_L1
  rw [add_zero] at hsum_lim
  refine squeeze_zero (fun _ ↦ integral_nonneg fun _ ↦ abs_nonneg _) (fun m ↦ ?_) hsum_lim
  rw [← integral_add (hI1_int m) (hI2_int m)]
  exact integral_mono ((hI_uw_m_int m).sub hI_uw_int).abs ((hI1_int m).add (hI2_int m))
    fun ω ↦ abs_sub_le _ _ _

/-- **Bounded-integrand complex cylindrical exponential martingale**: for strongly progressive
Hilbert–Schmidt integrands `u, w` on `[0, T]` with uniform bounds `‖u s ω‖_HS ≤ R₁` and
`‖w s ω‖_HS ≤ R₂` and stopped Wiener integrals `M_u, M_w`, `complexCylindricalExp M_u M_w u w T`
is `P`-integrable, forms an `ℱ`-martingale, and has unit expectation `1` at every time `t`. -/
theorem martingale_complexCylindricalExp_of_hsNorm_le {Ω κ U : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
    [TopologicalSpace.SeparableSpace U]
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {β : κ → ℝ≥0 → Ω → ℝ}
    (hβ : IsNormalCylindricalBrownian ℱ β P) (e : HilbertBasis κ ℝ U) (T : ℝ≥0)
    {u w : ℝ≥0 → Ω → (U →L[ℝ] ℝ)} {M_u M_w : ℝ≥0 → Ω → ℝ}
    {R₁ R₂ : ℝ} (hR₁ : 0 ≤ R₁) (hR₂ : 0 ≤ R₂)
    (hu_bd : ∀ s ≤ T, ∀ ω, (u s ω).hilbertSchmidtNorm ≤ R₁)
    (hw_bd : ∀ s ≤ T, ∀ ω, (w s ω).hilbertSchmidtNorm ≤ R₂)
    (hMu : IsCylindricalHSWienerIntegral ℱ P β e T u M_u)
    (hMw : IsCylindricalHSWienerIntegral ℱ P β e T w M_w)
    (hMu_stop : ∀ t ω, M_u t ω = M_u (min t T) ω)
    (hMw_stop : ∀ t ω, M_w t ω = M_w (min t T) ω) :
    (∀ t : ℝ≥0, Integrable (complexCylindricalExp M_u M_w u w T t) P) ∧
      Martingale (complexCylindricalExp M_u M_w u w T) ℱ P ∧
      (∀ t : ℝ≥0, ∫ ω, complexCylindricalExp M_u M_w u w T t ω ∂P = 1) := by
  classical
  let _ : IsProbabilityMeasure P := hβ.isProbabilityMeasure
  obtain ⟨M, F, σ, uΨ, wΨ, hσ, hσT, hu_m, hw_m, hu_2, hw_2, hu_c_bd, hw_c_bd, hu_lim, hw_lim⟩ :=
    exists_clamped_joint_hsStepApprox hβ e T hR₁ hR₂ hu_bd hw_bd hMu hMw
  let uS (m : ℕ) : ℝ≥0 → Ω → (U →L[ℝ] ℝ) := fun s ω ↦ hsStepApprox e (F m) (σ m) (uΨ m) (M m) s ω
  let wS (m : ℕ) : ℝ≥0 → Ω → (U →L[ℝ] ℝ) := fun s ω ↦ hsStepApprox e (F m) (σ m) (wΨ m) (M m) s ω
  let uM (m : ℕ) : ℝ≥0 → Ω → ℝ :=
    fun t ω ↦ cylindricalElemIntegral e β (fun i ↦ min (σ m i) (min t T)) (uΨ m) (F m) (M m) ω
  let wM (m : ℕ) : ℝ≥0 → Ω → ℝ :=
    fun t ω ↦ cylindricalElemIntegral e β (fun i ↦ min (σ m i) (min t T)) (wΨ m) (F m) (M m) ω
  let Z_m (m : ℕ) := complexCylindricalExp (uM m) (wM m) (uS m) (wS m) T
  let Z := complexCylindricalExp M_u M_w u w T
  have hZm_step (m : ℕ) : (∀ t : ℝ≥0, Integrable (Z_m m t) P) ∧ Martingale (Z_m m) ℱ P :=
    martingale_complexCylindricalExp_step hβ e (F m) (hσ m).monotoneOn (hσT m)
      (hu_m m) (hw_m m) hR₁ hR₂ (hu_c_bd m) (hw_c_bd m)
  let C_bd : ℝ := Real.exp (R₁ ^ 2 * T + R₂ ^ 2 * T)
  have hC_bd : 0 ≤ C_bd := (Real.exp_pos _).le
  have hZm_mem_sq (m : ℕ) (t : ℝ≥0) :
      MemLp (Z_m m t) 2 P ∧ ∫ ω, ‖Z_m m t ω‖ ^ 2 ∂P ≤ C_bd :=
    memLp_two_complexCylindricalExp_step hβ e (F m) (hσ m) (hσT m) (hu_m m) (hw_m m)
      hR₁ hR₂ (hu_c_bd m) (hw_c_bd m) t
  have hZ_adapt : StronglyAdapted ℱ Z := fun t ↦ by
    have hM_sm {v₀ : ℝ≥0 → Ω → (U →L[ℝ] ℝ)} {M₀ : ℝ≥0 → Ω → ℝ}
        (hM₀ : IsCylindricalHSWienerIntegral ℱ P β e T v₀ M₀)
        (hstop : ∀ r ω, M₀ r ω = M₀ (min r T) ω) : StronglyMeasurable[ℱ t] (M₀ t) := by
      rw [show M₀ t = M₀ (min t T) from funext (hstop t)]
      exact (hM₀.hasContinuousSupMoment.stronglyAdapted (min_le_right t T)).mono
        (ℱ.mono (min_le_left t T))
    have hqu := stronglyAdapted_cylindricalQuadVar e hMu.isStronglyProgressiveOn
      (fun _ ht ↦ hMu.isHilbertSchmidt ht)
    have hqw := stronglyAdapted_cylindricalQuadVar e hMw.isStronglyProgressiveOn
      (fun _ ht ↦ hMw.isHilbertSchmidt ht)
    have hqu_add := stronglyAdapted_cylindricalQuadVar e
      (hMu.isStronglyProgressiveOn.add hMw.isStronglyProgressiveOn)
      (fun _ ht ω ↦ (hMu.isHilbertSchmidt ht ω).add (hMw.isHilbertSchmidt ht ω))
    have hqu_sub := stronglyAdapted_cylindricalQuadVar e
      (hMu.isStronglyProgressiveOn.sub hMw.isStronglyProgressiveOn)
      (fun _ ht ω ↦ (hMu.isHilbertSchmidt ht ω).sub (hMw.isHilbertSchmidt ht ω))
    have huw_eq := (hsInner_eq_polarization_and_integrable (P := P) e u w hR₁ hR₂ (r := t)
      hMu.isStronglyProgressiveOn hMw.isStronglyProgressiveOn
      (fun _ ht ↦ hMu.isHilbertSchmidt ht) (fun _ ht ↦ hMw.isHilbertSchmidt ht) hu_bd hw_bd).2.1
    have huw_sm : StronglyMeasurable[ℱ t] (fun ω ↦
        ∫ s in Set.Ioo (0 : ℝ) (min (t : ℝ) (T : ℝ)),
          (u s.toNNReal ω).hilbertSchmidtInner (w s.toNNReal ω)) := by
      rw [show (fun ω ↦ ∫ s in Set.Ioo (0 : ℝ) (min (t : ℝ) (T : ℝ)),
          (u s.toNNReal ω).hilbertSchmidtInner (w s.toNNReal ω)) = fun ω ↦ (1 / 4 : ℝ) *
          (cylindricalQuadVar (u + w) T t ω - cylindricalQuadVar (u - w) T t ω) from funext huw_eq]
      exact ((hqu_add t).sub (hqu_sub t)).const_mul (1 / 4 : ℝ)
    exact Complex.continuous_exp.comp_stronglyMeasurable
      ((((Complex.continuous_ofReal.comp_stronglyMeasurable (hM_sm hMu hMu_stop)).add
        ((Complex.continuous_ofReal.comp_stronglyMeasurable (hM_sm hMw hMw_stop)).const_mul
          Complex.I)).sub
        (((Complex.continuous_ofReal.comp_stronglyMeasurable (hqu t)).sub
          (Complex.continuous_ofReal.comp_stronglyMeasurable (hqw t))).const_mul (1 / 2 : ℂ))).sub
        ((Complex.continuous_ofReal.comp_stronglyMeasurable huw_sm).const_mul Complex.I))
  let V_m (m : ℕ) (r : ℝ≥0) (ω : Ω) : Fin 5 → ℝ :=
    ![uM m r ω, wM m r ω, cylindricalQuadVar (uS m) T r ω, cylindricalQuadVar (wS m) T r ω,
      ∫ s in Set.Ioo (0 : ℝ) (min (r : ℝ) (T : ℝ)),
        (uS m s.toNNReal ω).hilbertSchmidtInner (wS m s.toNNReal ω)]
  let V (r : ℝ≥0) (ω : Ω) : Fin 5 → ℝ :=
    ![M_u (min r T) ω, M_w (min r T) ω, cylindricalQuadVar u T r ω, cylindricalQuadVar w T r ω,
      ∫ s in Set.Ioo (0 : ℝ) (min (r : ℝ) (T : ℝ)),
        (u s.toNNReal ω).hilbertSchmidtInner (w s.toNNReal ω)]
  have hV_L1_full (r : ℝ≥0) : (∀ m, Integrable (fun ω ↦ V_m m r ω - V r ω) P) ∧
      Tendsto (fun m ↦ ∫ ω, ‖V_m m r ω - V r ω‖ ∂P) atTop (𝓝 0) := by
    have hM_u_L1 := tendsto_abs_elemIntegral_sub_zero hβ e T r hMu hσ hu_m hu_2 hu_lim
    have hM_w_L1 := tendsto_abs_elemIntegral_sub_zero hβ e T r hMw hσ hw_m hw_2 hw_lim
    have hQ_u_L1 := tendsto_integral_abs_quadVar_step_sub_zero hβ e T r hσ u hR₁ hu_bd hMu
      hu_m hu_2 hu_c_bd hu_lim
    have hQ_w_L1 := tendsto_integral_abs_quadVar_step_sub_zero hβ e T r hσ w hR₂ hw_bd hMw
      hw_m hw_2 hw_c_bd hw_lim
    obtain ⟨hI_uw_int, hI_uw_L1⟩ := tendsto_integral_abs_hsInner_step_sub_zero hβ e T r hσ
      hR₁ hR₂ hu_bd hw_bd hMu hMw hu_m hw_m hu_2 hw_2 hu_c_bd hw_c_bd hu_lim hw_lim
    have hu_step (m : ℕ) := hsStepApprox_isStronglyProgressiveOn_and_norm_le e (T := T) (F m)
      (hσ m).monotoneOn (hu_m m) hR₁ (hu_c_bd m)
    have hw_step (m : ℕ) := hsStepApprox_isStronglyProgressiveOn_and_norm_le e (T := T) (F m)
      (hσ m).monotoneOn (hw_m m) hR₂ (hw_c_bd m)
    have hcomp_int (m : ℕ) (i : Fin 5) : Integrable (fun ω ↦ V_m m r ω i - V r ω i) P := by
      fin_cases i
      · exact ((hβ.isCylindricalPreBrownian.memLp_and_integral_cylindricalElemIntegral_min
          e (min r T) (hσ m).monotoneOn (hu_m m) (hu_2 m)).1.integrable one_le_two).sub
          ((hMu.hasContinuousSupMoment.memLp_eval (min_le_right r T)).integrable one_le_two)
      · exact ((hβ.isCylindricalPreBrownian.memLp_and_integral_cylindricalElemIntegral_min
          e (min r T) (hσ m).monotoneOn (hw_m m) (hw_2 m)).1.integrable one_le_two).sub
          ((hMw.hasContinuousSupMoment.memLp_eval (min_le_right r T)).integrable one_le_two)
      · exact (integrable_cylindricalQuadVar_of_hsNorm_le e (uS m) hR₁ (hu_step m).1
          (fun _ _ ω ↦ hsStepApprox_isHilbertSchmidt e _ _ _ _ _ ω)
          (fun s _ ω ↦ (hu_step m).2 s ω)).sub
          (integrable_cylindricalQuadVar_of_hsNorm_le e u hR₁ hMu.isStronglyProgressiveOn
            (fun _ ht ↦ hMu.isHilbertSchmidt ht) hu_bd)
      · exact (integrable_cylindricalQuadVar_of_hsNorm_le e (wS m) hR₂ (hw_step m).1
          (fun _ _ ω ↦ hsStepApprox_isHilbertSchmidt e _ _ _ _ _ ω)
          (fun s _ ω ↦ (hw_step m).2 s ω)).sub
          (integrable_cylindricalQuadVar_of_hsNorm_le e w hR₂ hMw.isStronglyProgressiveOn
            (fun _ ht ↦ hMw.isHilbertSchmidt ht) hw_bd)
      · exact hI_uw_int m
    have hV_sm (m : ℕ) : AEStronglyMeasurable (fun ω ↦ V_m m r ω - V r ω) P :=
      (Finset.aestronglyMeasurable_fun_sum Finset.univ fun i _ ↦
        (hcomp_int m i).aestronglyMeasurable.smul
          (aestronglyMeasurable_const (b := (Pi.single i (1 : ℝ) : Fin 5 → ℝ)))).congr
        (Eventually.of_forall fun ω ↦ by
          ext j; fin_cases j <;> simp [Finset.sum_apply, Pi.single_apply])
    have hV_pt (m : ℕ) (ω : Ω) : ‖V_m m r ω - V r ω‖ ≤ ∑ i : Fin 5, ‖V_m m r ω i - V r ω i‖ :=
      (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)).mpr fun i ↦
        Finset.single_le_sum (fun j _ ↦ norm_nonneg (V_m m r ω j - V r ω j)) (Finset.mem_univ i)
    have hV_diff_int (m : ℕ) : Integrable (fun ω ↦ V_m m r ω - V r ω) P :=
      (integrable_finsetSum Finset.univ fun i _ ↦ (hcomp_int m i).norm).mono' (hV_sm m)
        (Eventually.of_forall (hV_pt m))
    have hsum5_lim : Tendsto (fun m ↦ ∑ i : Fin 5, ∫ ω, |V_m m r ω i - V r ω i| ∂P)
        atTop (𝓝 0) := by
      have h0 := hM_u_L1.add (hM_w_L1.add (hQ_u_L1.add (hQ_w_L1.add hI_uw_L1)))
      simp only [add_zero] at h0
      refine h0.congr fun m ↦ ?_
      simp only [Fin.sum_univ_five, V_m, V, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, add_assoc]
      rfl
    refine ⟨hV_diff_int, squeeze_zero (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
        (fun m ↦ ?_) hsum5_lim⟩
    have hsum_eq : ∑ i : Fin 5, ∫ ω, |V_m m r ω i - V r ω i| ∂P =
        ∫ ω, ∑ i : Fin 5, ‖V_m m r ω i - V r ω i‖ ∂P := by
      simp_rw [← Real.norm_eq_abs]
      exact (integral_finsetSum Finset.univ fun i _ ↦ (hcomp_int m i).norm).symm
    rw [hsum_eq]
    exact integral_mono (hV_diff_int m).norm
      (integrable_finsetSum Finset.univ fun i _ ↦ (hcomp_int m i).norm) (hV_pt m)
  have hZ_eval {r : ℝ≥0} {ns : ℕ → ℕ} {ω : Ω}
      (hω : Tendsto (fun k ↦ V_m (ns k) r ω) atTop (𝓝 (V r ω))) :
      Tendsto (fun k ↦ Z_m (ns k) r ω) atTop (𝓝 (Z r ω)) := by
    let phi : (Fin 5 → ℝ) → ℂ := fun x ↦ Complex.exp (((x 0 : ℂ) + Complex.I * (x 1 : ℂ)) -
      (1 / 2 : ℂ) * ((x 2 : ℂ) - (x 3 : ℂ)) - Complex.I * (x 4 : ℂ))
    have hphi : Continuous phi := by fun_prop
    simp_rw [show ∀ k, Z_m (ns k) r ω = phi (V_m (ns k) r ω) from fun k ↦ by
        simp [phi, Z_m, complexCylindricalExp_apply, V_m],
      show Z r ω = phi (V r ω) from by
        simp [phi, Z, complexCylindricalExp_apply, V, hMu_stop r ω, hMw_stop r ω]]
    exact (hphi.tendsto _).comp hω
  have hZm_mean (m : ℕ) (t : ℝ≥0) : ∫ ω, Z_m m t ω ∂P = 1 := by
    have h0 := (hZm_step m).2.setIntegral_eq (bot_le : (0 : ℝ≥0) ≤ t) MeasurableSet.univ
    have hZ0 : Z_m m 0 = 1 := by
      ext ω
      have hu0 : uM m 0 ω = 0 := by simp [uM, cylindricalElemIntegral_apply, Finset.sum_eq_zero]
      have hw0 : wM m 0 ω = 0 := by simp [wM, cylindricalElemIntegral_apply, Finset.sum_eq_zero]
      simp [Z_m, complexCylindricalExp_apply, hu0, hw0, cylindricalQuadVar_zero_time]
    rw [show (⊥ : ℝ≥0) = 0 from rfl, hZ0] at h0; simpa using h0.symm
  have hZ_int_mem_mean (r : ℝ≥0) : Integrable (Z r) P ∧ ∫ ω, Z r ω ∂P = 1 := by
    obtain ⟨ns, _, hns_ae⟩ := tendsto_ae_of_tendsto_integral_norm_sub_zero (fun m ↦ V_m m r) (V r)
      (hV_L1_full r).1 (hV_L1_full r).2
    obtain ⟨hZ_mem, _, hZ_L1⟩ := tendsto_integral_norm_sub_zero_of_ae_of_sq_bound hC_bd
      (fun k ↦ (hZm_mem_sq (ns k) r).1) (fun k ↦ (hZm_mem_sq (ns k) r).2)
      ((hZ_adapt r).mono (ℱ.le r)).aestronglyMeasurable (hns_ae.mono fun _ hω ↦ hZ_eval hω)
    have hZ_int : Integrable (Z r) P := hZ_mem.integrable one_le_two
    have hconst : (fun k ↦ ∫ ω, Z_m (ns k) r ω ∂P) = fun _ ↦ (1 : ℂ) :=
      funext fun k ↦ hZm_mean (ns k) r
    refine ⟨hZ_int, tendsto_nhds_unique (Metric.tendsto_atTop.mpr fun ε hε ↦ ?_)
      (hconst ▸ tendsto_const_nhds)⟩
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hZ_L1 ε hε
    refine ⟨N, fun k hk ↦ ?_⟩
    have h0 := hN k hk
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)] at h0
    rw [Complex.dist_eq, ← integral_sub ((hZm_step (ns k)).1 r) hZ_int]
    exact (norm_integral_le_integral_norm _).trans_lt h0
  refine ⟨fun t ↦ (hZ_int_mem_mean t).1, ⟨hZ_adapt, fun s t hst ↦ ?_⟩,
    fun t ↦ (hZ_int_mem_mean t).2⟩
  let W_m (m : ℕ) (ω : Ω) : Fin 2 → Fin 5 → ℝ := ![V_m m s ω, V_m m t ω]
  let W (ω : Ω) : Fin 2 → Fin 5 → ℝ := ![V s ω, V t ω]
  have hW_pt (m : ℕ) (ω : Ω) : ‖W_m m ω - W ω‖ ≤ ‖V_m m s ω - V s ω‖ + ‖V_m m t ω - V t ω‖ :=
    (pi_norm_le_iff_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))).mpr fun i ↦ by
      fin_cases i <;> [exact le_add_of_nonneg_right (norm_nonneg _);
        exact le_add_of_nonneg_left (norm_nonneg _)]
  have hW_sm (m : ℕ) : AEStronglyMeasurable (fun ω ↦ W_m m ω - W ω) P :=
    ((continuous_pi fun i ↦ by fin_cases i <;> [exact continuous_fst; exact continuous_snd] :
        Continuous (fun p : (Fin 5 → ℝ) × (Fin 5 → ℝ) ↦ ![p.1, p.2])).comp_aestronglyMeasurable
      (((hV_L1_full s).1 m).aestronglyMeasurable.prodMk
        ((hV_L1_full t).1 m).aestronglyMeasurable)).congr
      (Eventually.of_forall fun ω ↦ by ext i; fin_cases i <;> simp [W_m, W])
  have hW_int (m : ℕ) : Integrable (fun ω ↦ W_m m ω - W ω) P :=
    (((hV_L1_full s).1 m).norm.add ((hV_L1_full t).1 m).norm).mono' (hW_sm m)
      (Eventually.of_forall (hW_pt m))
  have hW_L1 : Tendsto (fun m ↦ ∫ ω, ‖W_m m ω - W ω‖ ∂P) atTop (𝓝 0) := by
    have hadd := (hV_L1_full s).2.add (hV_L1_full t).2
    rw [add_zero] at hadd
    refine squeeze_zero (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) (fun m ↦ ?_) hadd
    rw [← integral_add ((hV_L1_full s).1 m).norm ((hV_L1_full t).1 m).norm]
    exact integral_mono (hW_int m).norm
      (((hV_L1_full s).1 m).norm.add ((hV_L1_full t).1 m).norm) (hW_pt m)
  obtain ⟨ns, _, hns_ae⟩ := tendsto_ae_of_tendsto_integral_norm_sub_zero W_m W hW_int hW_L1
  have hs_L1 := (tendsto_integral_norm_sub_zero_of_ae_of_sq_bound hC_bd
    (fun k ↦ (hZm_mem_sq (ns k) s).1) (fun k ↦ (hZm_mem_sq (ns k) s).2)
    ((hZ_adapt s).mono (ℱ.le s)).aestronglyMeasurable
    (hns_ae.mono fun _ hω ↦ hZ_eval ((continuous_apply 0).tendsto _ |>.comp hω))).2.2
  have ht_L1 := (tendsto_integral_norm_sub_zero_of_ae_of_sq_bound hC_bd
    (fun k ↦ (hZm_mem_sq (ns k) t).1) (fun k ↦ (hZm_mem_sq (ns k) t).2)
    ((hZ_adapt t).mono (ℱ.le t)).aestronglyMeasurable
    (hns_ae.mono fun _ hω ↦ hZ_eval ((continuous_apply 1).tendsto _ |>.comp hω))).2.2
  have hce_int : Integrable (fun ω ↦ ‖P[Z t | ℱ s] ω - Z s ω‖) P :=
    (integrable_condExp.sub (hZ_int_mem_mean s).1).norm
  have hce_zero : ∫ ω, ‖P[Z t | ℱ s] ω - Z s ω‖ ∂P = 0 := by
    refine le_antisymm ?_ (integral_nonneg fun _ ↦ norm_nonneg _)
    refine le_of_tendsto_of_tendsto' tendsto_const_nhds (by simpa using ht_L1.add hs_L1) fun k ↦ ?_
    have hZ_diff_norm_int : Integrable (fun ω ↦ ‖Z_m (ns k) s ω - Z s ω‖) P :=
      (((hZm_step (ns k)).1 s).sub (hZ_int_mem_mean s).1).norm
    have hpt_ce : ∀ᵐ ω ∂P, ‖P[Z t | ℱ s] ω - Z s ω‖ ≤
        ‖P[Z t - Z_m (ns k) t | ℱ s] ω‖ + ‖Z_m (ns k) s ω - Z s ω‖ := by
      filter_upwards [(hZm_step (ns k)).2.condExp_ae_eq hst,
        condExp_sub (hZ_int_mem_mean t).1 ((hZm_step (ns k)).1 t) (ℱ s)] with ω hk hsub
      calc ‖P[Z t | ℱ s] ω - Z s ω‖
          = ‖(P[Z t | ℱ s] ω - P[Z_m (ns k) t | ℱ s] ω) + (Z_m (ns k) s ω - Z s ω)‖ := by
            rw [hk]; abel_nf
        _ ≤ ‖P[Z t - Z_m (ns k) t | ℱ s] ω‖ + ‖Z_m (ns k) s ω - Z s ω‖ := by
            rw [← Pi.sub_apply (P[Z t | ℱ s]) (P[Z_m (ns k) t | ℱ s]),
              ← hsub]; exact norm_add_le _ _
    have hle1 : ∫ ω, ‖P[Z t | ℱ s] ω - Z s ω‖ ∂P ≤
        ∫ ω, ‖P[Z t - Z_m (ns k) t | ℱ s] ω‖ ∂P + ∫ ω, ‖Z_m (ns k) s ω - Z s ω‖ ∂P :=
      (integral_mono_ae hce_int (integrable_condExp.norm.add hZ_diff_norm_int) hpt_ce).trans_eq
        (integral_add integrable_condExp.norm hZ_diff_norm_int)
    have hce_le : ∫ ω, ‖P[Z t - Z_m (ns k) t | ℱ s] ω‖ ∂P ≤ ∫ ω, ‖Z_m (ns k) t ω - Z t ω‖ ∂P :=
      (integral_norm_condExp_le (Z t - Z_m (ns k) t)).trans_eq
        (integral_congr_ae (Eventually.of_forall fun ω ↦ norm_sub_rev _ _))
    linarith
  exact ((integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun _ ↦ norm_nonneg _)
    hce_int).mp hce_zero).mono fun ω hω ↦ sub_eq_zero.mp (norm_eq_zero.mp hω)

/-- **Bounded-integrand cylindrical stochastic exponential martingale**: for a strongly
progressive Hilbert–Schmidt integrand `v` on `[0, T]` with uniform bound `‖v s ω‖_HS ≤ R` and
stopped Wiener integral `M_v`, `cylindricalStochasticExp M_v v T` is `P`-integrable, forms a
positive `ℱ`-martingale of unit expectation `1`, and belongs to `L^p(P)` for every `1 ≤ p` with
`∫ E_t^p ≤ exp((p * (p - 1) / 2) * R ^ 2 * min t T)`. -/
theorem martingale_cylindricalStochasticExp_of_hsNorm_le {Ω κ U : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
    [TopologicalSpace.SeparableSpace U]
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {β : κ → ℝ≥0 → Ω → ℝ}
    (hβ : IsNormalCylindricalBrownian ℱ β P) (e : HilbertBasis κ ℝ U) (T : ℝ≥0)
    {v : ℝ≥0 → Ω → (U →L[ℝ] ℝ)} {M_v : ℝ≥0 → Ω → ℝ}
    {R : ℝ} (hR : 0 ≤ R) (hv_bd : ∀ s ≤ T, ∀ ω, (v s ω).hilbertSchmidtNorm ≤ R)
    (hMv : IsCylindricalHSWienerIntegral ℱ P β e T v M_v)
    (hMv_stop : ∀ t ω, M_v t ω = M_v (min t T) ω) :
    (∀ t : ℝ≥0, Integrable (cylindricalStochasticExp M_v v T t) P) ∧
      Martingale (cylindricalStochasticExp M_v v T) ℱ P ∧
      (∀ t : ℝ≥0, ∫ ω, cylindricalStochasticExp M_v v T t ω ∂P = 1) ∧
      (∀ {p : ℝ}, 1 ≤ p → ∀ t : ℝ≥0,
        MemLp (cylindricalStochasticExp M_v v T t) (ENNReal.ofReal p) P ∧
        ∫ ω, cylindricalStochasticExp M_v v T t ω ^ p ∂P ≤
          Real.exp ((p * (p - 1) / 2) * R ^ 2 * (min t T : ℝ))) := by
  let _ : IsProbabilityMeasure P := hβ.isProbabilityMeasure
  let E := cylindricalStochasticExp M_v v T
  have hM0 : IsCylindricalHSWienerIntegral ℱ P β e T
      (0 : ℝ≥0 → Ω → (U →L[ℝ] ℝ)) (0 : ℝ≥0 → Ω → ℝ) :=
    isCylindricalHSWienerIntegral_zero hβ.isCylindricalPreBrownian e T
  have hRe_prop {v₀ : ℝ≥0 → Ω → (U →L[ℝ] ℝ)} {M₀ : ℝ≥0 → Ω → ℝ} {R₀ : ℝ} (hR₀ : 0 ≤ R₀)
      (hv₀_bd : ∀ s ≤ T, ∀ ω, (v₀ s ω).hilbertSchmidtNorm ≤ R₀)
      (hM₀ : IsCylindricalHSWienerIntegral ℱ P β e T v₀ M₀)
      (hM₀_stop : ∀ t ω, M₀ t ω = M₀ (min t T) ω) :
      (∀ t : ℝ≥0, Integrable (cylindricalStochasticExp M₀ v₀ T t) P) ∧
        Martingale (cylindricalStochasticExp M₀ v₀ T) ℱ P ∧
        (∀ t : ℝ≥0, ∫ ω, cylindricalStochasticExp M₀ v₀ T t ω ∂P = 1) := by
    obtain ⟨hC_int, hC_mart, hC_mean⟩ := martingale_complexCylindricalExp_of_hsNorm_le hβ e T hR₀
      le_rfl hv₀_bd (fun _ _ _ ↦ by simp) hM₀ hM0 hM₀_stop (fun _ _ ↦ rfl)
    have h_eq (t : ℝ≥0) : cylindricalStochasticExp M₀ v₀ T t =
        Complex.reCLM ∘ complexCylindricalExp M₀ 0 v₀ 0 T t := by
      ext ω; rw [Function.comp_apply, complexCylindricalExp_zero_right, Complex.reCLM_apply,
        Complex.ofReal_re]
    have h_adapt : StronglyAdapted ℱ (cylindricalStochasticExp M₀ v₀ T) := fun t ↦
      stronglyAdapted_cylindricalStochasticExp e (fun r ↦ by
        rw [show M₀ r = M₀ (min r T) from funext fun ω ↦ hM₀_stop r ω]
        exact (hM₀.hasContinuousSupMoment.stronglyAdapted (min_le_right r T)).mono
          (ℱ.mono (min_le_left r T))) hM₀.isStronglyProgressiveOn
        (fun _ ht ↦ hM₀.isHilbertSchmidt ht) t
    refine ⟨fun t ↦ h_eq t ▸ Complex.reCLM.integrable_comp (hC_int t), ⟨h_adapt, fun s t hst ↦ ?_⟩,
      fun t ↦ ?_⟩
    · rw [h_eq t, h_eq s]
      filter_upwards [(Complex.reCLM.comp_condExp_comm (hC_int t) (m := ℱ s)).symm,
        hC_mart.condExp_ae_eq hst] with ω hcomm hmart
      exact hcomm.trans (congrArg Complex.reCLM hmart)
    · rw [h_eq t]; change ∫ ω, Complex.reCLM (complexCylindricalExp M₀ 0 v₀ 0 T t ω) ∂P = 1
      rw [Complex.reCLM.integral_comp_comm (hC_int t), hC_mean t, Complex.reCLM_apply,
        Complex.one_re]
  obtain ⟨hE_int, hE_mart, hE_mean⟩ := hRe_prop hR hv_bd hMv hMv_stop
  refine ⟨hE_int, hE_mart, hE_mean, fun {p} hp t ↦ ?_⟩
  have hp0 : 0 ≤ p := by linarith
  let pv : ℝ≥0 → Ω → (U →L[ℝ] ℝ) := fun s ω ↦ p • v s ω
  let pM : ℝ≥0 → Ω → ℝ := fun s ω ↦ p • M_v s ω
  have hpv_bd : ∀ s ≤ T, ∀ ω, (pv s ω).hilbertSchmidtNorm ≤ p * R := fun s hs ω ↦ by
    rw [ContinuousLinearMap.hilbertSchmidtNorm_smul, Real.norm_of_nonneg hp0]
    exact mul_le_mul_of_nonneg_left (hv_bd s hs ω) hp0
  obtain ⟨hEp_int, _, hEp_mean⟩ := hRe_prop (mul_nonneg hp0 hR) hpv_bd
    (hMv.wSmul hβ p) (fun r ω ↦ congrArg (p • ·) (hMv_stop r ω))
  have hqv_bd (ω : Ω) : cylindricalQuadVar v T t ω ≤ R ^ 2 * (min t T : ℝ) :=
    cylindricalQuadVar_le_mul_min (integrableOn_hilbertSchmidtNorm_sq_Ioo e v hR
        hMv.isStronglyProgressiveOn (fun _ ht ↦ hMv.isHilbertSchmidt ht) hv_bd (r := t) ω)
      fun s hs ↦ hv_bd _ (Real.toNNReal_le_iff_le_coe.mpr (hs.2.le.trans (min_le_right _ _))) ω
  have hdom (ω : Ω) : E t ω ^ p ≤ Real.exp ((p * (p - 1) / 2) * R ^ 2 * (min t T : ℝ)) *
      cylindricalStochasticExp pM pv T t ω := by
    have heq_p : E t ω ^ p = Real.exp ((p * (p - 1) / 2) * cylindricalQuadVar v T t ω) *
        cylindricalStochasticExp pM pv T t ω := by
      dsimp only [E]
      rw [cylindricalStochasticExp_apply, cylindricalStochasticExp_apply,
        ← Real.exp_mul, ← Real.exp_add, cylindricalQuadVar_smul]
      congr 1; rw [show pM t ω = p * M_v t ω from smul_eq_mul p (M_v t ω)]; ring
    rw [heq_p]
    refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_)
      (cylindricalStochasticExp_nonneg _ _ _ _ _)
    have hpp : 0 ≤ p * (p - 1) / 2 := by nlinarith
    nlinarith [hqv_bd ω]
  have hp_sm : AEStronglyMeasurable (fun ω ↦ E t ω ^ p) P :=
    (Continuous.rpow_const continuous_id fun _ ↦ Or.inr hp0).aestronglyMeasurable.comp_aemeasurable
      ((hE_mart.stronglyAdapted t).mono (ℱ.le t)).aemeasurable
  have hp_int : Integrable (fun ω ↦ E t ω ^ p) P :=
    ((hEp_int t).const_mul _).mono' hp_sm (Eventually.of_forall fun ω ↦ by
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (cylindricalStochasticExp_nonneg _ _ _ _ _) _)]
      exact hdom ω)
  have hmem : MemLp (E t) (ENNReal.ofReal p) P := by
    rw [← integrable_norm_rpow_iff ((hE_mart.stronglyAdapted t).mono (ℱ.le t)).aestronglyMeasurable
      (ENNReal.ofReal_pos.mpr (by linarith)).ne' ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hp0]
    exact hp_int.congr (Eventually.of_forall fun ω ↦ by
      dsimp only [E]; rw [Real.norm_of_nonneg (cylindricalStochasticExp_nonneg _ _ _ _ _)])
  refine ⟨hmem, (integral_mono hp_int ((hEp_int t).const_mul _) hdom).trans_eq ?_⟩
  rw [integral_const_mul, hEp_mean t, mul_one]

end BoundedHSExp

end PaperLib.ProbabilityTheory

end
