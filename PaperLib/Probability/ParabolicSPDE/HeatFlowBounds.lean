module

public import PaperLib.Probability.ParabolicSPDE.SuperprocessIto
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Heat-Flow Regularity, FTC, and Measurability Bounds

Auxiliary lemmas for the backward heat-flow exponential Itô identity:
time-Lipschitz regularity of the heat semigroup, the 1D fundamental theorem of calculus for
`r ↦ exp(-⟨P_{(b-r)+η} u, ν⟩)`, almost-sure path continuity for time-Lipschitz test families,
joint measurability of the covariance quadratic-variation term, and pointwise Lipschitz bounds
on the quadratic-variation functional.
-/

@[expose] public section

open MeasureTheory Set Filter Topology InnerProductSpace Laplacian TauCeti
open scoped NNReal ENNReal RealInnerProductSpace

namespace ProbabilityTheory

section HeatFlowHelpers

variable {d : ℕ}

lemma abs_exp_neg_sub_le {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    |Real.exp (-x) - Real.exp (-y)| ≤ |x - y| := by
  wlog hxy : x ≤ y generalizing x y
  · rw [abs_sub_comm, abs_sub_comm x y]
    exact this hy hx (le_of_not_ge hxy)
  have hdiff : 0 ≤ Real.exp (-x) - Real.exp (-y) := by
    linarith [Real.exp_le_exp.mpr (neg_le_neg hxy)]
  rw [abs_of_nonneg hdiff, abs_of_nonpos (sub_nonpos.mpr hxy), neg_sub]
  have h1 : 1 - Real.exp (-(y - x)) ≤ y - x := by linarith [Real.add_one_le_exp (-(y - x))]
  have h2 : Real.exp (-x) - Real.exp (-y) = Real.exp (-x) * (1 - Real.exp (-(y - x))) := by
    rw [mul_sub, mul_one, ← Real.exp_add]; ring_nf
  have hexp_le1 : Real.exp (-x) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hnn : 0 ≤ 1 - Real.exp (-(y - x)) := by
    linarith [Real.exp_le_one_iff.mpr (show -(y - x) ≤ 0 by linarith)]
  rw [h2]
  exact (mul_le_mul_of_nonneg_right hexp_le1 hnn).trans (by linarith)

lemma abs_coe_tsub_sub_le (b r₁ r₂ : ℝ≥0) :
    |((b - r₁ : ℝ≥0) : ℝ) - ((b - r₂ : ℝ≥0) : ℝ)| ≤ |(r₁ : ℝ) - (r₂ : ℝ)| := by
  rcases le_total r₁ b with h1 | h1 <;> rcases le_total r₂ b with h2 | h2
  · rw [NNReal.coe_sub h1, NNReal.coe_sub h2,
      show ((b : ℝ) - (r₁ : ℝ)) - ((b : ℝ) - (r₂ : ℝ)) = -((r₁ : ℝ) - (r₂ : ℝ)) by ring, abs_neg]
  · rw [NNReal.coe_sub h1, tsub_eq_zero_of_le h2, NNReal.coe_zero, sub_zero]
    have h1' : (r₁ : ℝ) ≤ (b : ℝ) := h1
    have h2' : (b : ℝ) ≤ (r₂ : ℝ) := h2
    rw [abs_of_nonneg (by linarith), abs_of_nonpos (by linarith)]; linarith
  · rw [tsub_eq_zero_of_le h1, NNReal.coe_zero, NNReal.coe_sub h2, zero_sub, abs_neg]
    have h1' : (b : ℝ) ≤ (r₁ : ℝ) := h1
    have h2' : (r₂ : ℝ) ≤ (b : ℝ) := h2
    rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith
  · rw [tsub_eq_zero_of_le h1, tsub_eq_zero_of_le h2, sub_self, abs_zero]
    exact abs_nonneg _

/-- Time-Lipschitz bound for the heat semigroup on `IsBoundedC2` functions. -/
theorem heatSemigroupApply_abs_sub_le {w : EuclideanSpace ℝ (Fin d) → ℝ}
    (hw : IsBoundedC2 w) {M₂ : ℝ} (hM₂ : ∀ x, |Δ w x| ≤ M₂)
    (s₁ s₂ : ℝ≥0) (x : EuclideanSpace ℝ (Fin d)) :
    |heatSemigroupApply s₁ w x - heatSemigroupApply s₂ w x| ≤ M₂ * |(s₁ : ℝ) - (s₂ : ℝ)| := by
  wlog hle : s₁ ≤ s₂ generalizing s₁ s₂
  · rw [abs_sub_comm, abs_sub_comm (s₁ : ℝ) (s₂ : ℝ)]
    exact this s₂ s₁ (le_of_not_ge hle)
  rcases hle.eq_or_lt with rfl | hlt
  · simp
  obtain ⟨M₀, hM₀⟩ := hw.2.1
  have hltR : (s₁ : ℝ) < (s₂ : ℝ) := hlt
  let φ : ℝ → ℝ := fun t ↦ TauCeti.heatCauchyPotential w t x
  have hφ_cont : Continuous φ :=
    (TauCeti.continuous_heatCauchyPotential (g := w) hw.continuous
      (fun y ↦ by simpa only [Real.norm_eq_abs] using hM₀ y)).comp
      (continuous_id.prodMk (continuous_const (y := x)))
  have hφ_deriv : ∀ t ∈ Ioo (s₁ : ℝ) (s₂ : ℝ),
      HasDerivAt φ (Δ (TauCeti.heatCauchyPotential w t) x) t := fun t ht ↦
    TauCeti.hasDerivAt_heatCauchyPotential_of_ae_norm_le
      (ae_of_all _ fun y ↦ by simpa only [Real.norm_eq_abs] using hM₀ y)
      (lt_of_le_of_lt s₁.coe_nonneg ht.1) x
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope φ
    (fun t ↦ Δ (TauCeti.heatCauchyPotential w t) x) hltR hφ_cont.continuousOn hφ_deriv
  let c_nn : ℝ≥0 := ⟨c, (lt_of_le_of_lt s₁.coe_nonneg hc.1).le⟩
  have hΔc : Δ (TauCeti.heatCauchyPotential w c) x = heatSemigroupApply c_nn (Δ w) x := by
    have heq : TauCeti.heatCauchyPotential w c = heatSemigroupApply c_nn w := by
      ext y; exact (heatSemigroupApply_eq_heatCauchyPotential c_nn w y).symm
    rw [heq, laplacian_heatSemigroupApply_of_isBoundedC2 hw c_nn]
  have hdiff_eq : φ (s₂ : ℝ) - φ (s₁ : ℝ) =
      Δ (TauCeti.heatCauchyPotential w c) x * ((s₂ : ℝ) - (s₁ : ℝ)) := by
    rw [hslope, div_mul_cancel₀ _ (sub_pos.mpr hltR).ne']
  rw [heatSemigroupApply_eq_heatCauchyPotential, heatSemigroupApply_eq_heatCauchyPotential,
    abs_sub_comm (TauCeti.heatCauchyPotential w (s₁ : ℝ) x), abs_sub_comm (s₁ : ℝ) (s₂ : ℝ)]
  change |φ (s₂ : ℝ) - φ (s₁ : ℝ)| ≤ M₂ * |(s₂ : ℝ) - (s₁ : ℝ)|
  rw [hdiff_eq, abs_mul, hΔc]
  exact mul_le_mul_of_nonneg_right (abs_heatSemigroupApply_le hM₂ c_nn x) (abs_nonneg _)

/-- Continuity of `r ↦ ⟨v r, ν⟩` for a fixed finite measure `ν` and time-Lipschitz `v`. -/
lemma continuous_measurePairing_of_lipschitz
    (ν : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure ν]
    {v : ℝ≥0 → EuclideanSpace ℝ (Fin d) → ℝ} (hv_cont : ∀ r, Continuous (v r))
    {M : ℝ} (hv_bdd : ∀ r x, |v r x| ≤ M) {L : ℝ} (hL_nn : 0 ≤ L)
    (hv_lip : ∀ r₁ r₂ x, |v r₁ x - v r₂ x| ≤ L * |(r₁ : ℝ) - (r₂ : ℝ)|) :
    Continuous (fun r : ℝ≥0 ↦ measurePairing (v r) ν) := by
  rw [continuous_iff_continuousAt]
  intro r₀
  rw [Metric.continuousAt_iff]
  intro ε hε
  set C := L * (ν.real Set.univ + 1) + 1
  have hC_pos : 0 < C := by positivity
  refine ⟨ε / C, div_pos hε hC_pos, fun r hr ↦ ?_⟩
  rw [Real.dist_eq, ← measurePairing_sub (hv_cont r).measurable ⟨M, hv_bdd r⟩
    (hv_cont r₀).measurable ⟨M, hv_bdd r₀⟩]
  have hr' : |(r : ℝ) - (r₀ : ℝ)| < ε / C := by simpa [NNReal.dist_eq, Real.dist_eq] using hr
  have hle := measurePairing_abs_le (ν := ν) (hv_lip r r₀)
  calc |measurePairing (fun x ↦ v r x - v r₀ x) ν|
      ≤ L * |(r : ℝ) - (r₀ : ℝ)| * ν.real Set.univ := hle
    _ ≤ C * |(r : ℝ) - (r₀ : ℝ)| := by
          dsimp only [C]
          nlinarith [abs_nonneg ((r : ℝ) - (r₀ : ℝ)), ENNReal.toReal_nonneg (a := ν Set.univ)]
    _ < C * (ε / C) := mul_lt_mul_of_pos_left hr' hC_pos
    _ = ε := mul_div_cancel₀ ε hC_pos.ne'

/-- Deterministic 1D fundamental theorem of calculus for `r ↦ exp(-⟨P_{(b-r)+η} u, ν⟩)`. -/
lemma exp_neg_measurePairing_heatSemigroup_sub
    (ν : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure ν]
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu_cont : Continuous u) {M : ℝ} (hM : ∀ x, |u x| ≤ M)
    {η : ℝ≥0} (hη : 0 < η) {b s₁ s₂ : ℝ≥0} (hs : s₁ ≤ s₂) (hs₂b : s₂ ≤ b) :
    Real.exp (-measurePairing (heatSemigroupApply ((b - s₂) + η) u) ν) -
      Real.exp (-measurePairing (heatSemigroupApply ((b - s₁) + η) u) ν) =
      ∫ r in Ioc s₁ s₂,
        Real.exp (-measurePairing (heatSemigroupApply ((b - r) + η) u) ν) *
          measurePairing (Δ (heatSemigroupApply ((b - r) + η) u)) ν ∂nnvolume := by
  let η₂ : ℝ≥0 := η / 2
  have hη₂ : 0 < η₂ := half_pos hη
  have hη_eq : η₂ + η₂ = η := add_halves η
  let w : EuclideanSpace ℝ (Fin d) → ℝ := heatSemigroupApply η₂ u
  have hw : IsBoundedC2 w := isBoundedC2_heatSemigroupApply hη₂ hu_cont.measurable ⟨M, hM⟩
  obtain ⟨M₂₀, hM₂₀⟩ := hw.2.2.2
  set M₂ := max M₂₀ 0
  have hM₂ : ∀ x, |Δ w x| ≤ M₂ := fun x ↦ (hM₂₀ x).trans (le_max_left _ _)
  let F : ℝ → EuclideanSpace ℝ (Fin d) → ℝ :=
    fun r x ↦ TauCeti.heatCauchyPotential u ((b : ℝ) - r + (η : ℝ)) x
  let F' : ℝ → EuclideanSpace ℝ (Fin d) → ℝ :=
    fun r x ↦ -(TauCeti.heatCauchyPotential (Δ w) ((b : ℝ) - r + (η₂ : ℝ)) x)
  have hΔ_id : ∀ r : ℝ, r < (b : ℝ) + (η₂ : ℝ) →
      Δ (TauCeti.heatCauchyPotential u ((b : ℝ) - r + (η : ℝ))) =
        TauCeti.heatCauchyPotential (Δ w) ((b : ℝ) - r + (η₂ : ℝ)) := fun r hr ↦ by
    let t_nn : ℝ≥0 := ⟨(b : ℝ) - r + (η₂ : ℝ), by linarith⟩
    have ht_eq : (b : ℝ) - r + (η : ℝ) = ((t_nn + η₂ : ℝ≥0) : ℝ) := by
      have hcoe : (η₂ : ℝ) + (η₂ : ℝ) = (η : ℝ) := by exact_mod_cast hη_eq
      change (b : ℝ) - r + (η : ℝ) = ((b : ℝ) - r + (η₂ : ℝ)) + (η₂ : ℝ); linarith
    have h1 : TauCeti.heatCauchyPotential u ((b : ℝ) - r + (η : ℝ)) =
        heatSemigroupApply t_nn w := by
      rw [ht_eq]; ext x
      rw [← heatSemigroupApply_eq_heatCauchyPotential (t_nn + η₂) u x,
        heatSemigroupApply_add_time hu_cont ⟨M, hM⟩ t_nn η₂]
    rw [h1, laplacian_heatSemigroupApply_of_isBoundedC2 hw t_nn]
    ext x; exact heatSemigroupApply_eq_heatCauchyPotential t_nn (Δ w) x
  have hF_deriv : ∀ r₀ ∈ uIcc (s₁ : ℝ) (s₂ : ℝ),
      HasDerivAt (fun r ↦ ∫ x, F r x ∂ν) (∫ x, F' r₀ x ∂ν) r₀ := fun r₀ hr₀ ↦ by
    rw [uIcc_of_le (show (s₁ : ℝ) ≤ (s₂ : ℝ) from hs)] at hr₀
    have hs_nhds : Ioo ((s₁ : ℝ) - (η₂ : ℝ)) ((b : ℝ) + (η₂ : ℝ)) ∈ 𝓝 r₀ :=
      Ioo_mem_nhds (by linarith [hr₀.1, show (0 : ℝ) < (η₂ : ℝ) from hη₂])
        (by linarith [hr₀.2, show (s₂ : ℝ) ≤ (b : ℝ) from hs₂b, show (0 : ℝ) < (η₂ : ℝ) from hη₂])
    have hF_cont_x : ∀ r, Continuous (F r) := fun r ↦
      (TauCeti.continuous_heatCauchyPotential hu_cont
        (fun y ↦ by simpa only [Real.norm_eq_abs] using hM y)).comp
        (continuous_const.prodMk continuous_id)
    have hF'_cont_x : Continuous (F' r₀) :=
      ((TauCeti.continuous_heatCauchyPotential hw.1.continuous_laplacian
        (fun y ↦ by simpa only [Real.norm_eq_abs] using hM₂ y)).comp
        (continuous_const.prodMk continuous_id)).neg
    have hF_int : Integrable (F r₀) ν :=
      Integrable.of_bound (hF_cont_x r₀).aestronglyMeasurable M
        (ae_of_all _ fun x ↦ TauCeti.norm_heatCauchyPotential_le
          (fun y ↦ by simpa only [Real.norm_eq_abs] using hM y) _ x)
    exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le hs_nhds
      (Eventually.of_forall fun r ↦ (hF_cont_x r).aestronglyMeasurable)
      hF_int hF'_cont_x.aestronglyMeasurable
      (ae_of_all _ fun x r _ ↦ by
        simp only [F', norm_neg]
        exact TauCeti.norm_heatCauchyPotential_le
          (fun y ↦ by simpa only [Real.norm_eq_abs] using hM₂ y) _ x)
      (integrable_const M₂)
      (ae_of_all _ fun x r hr ↦ by
        have ht_pos : 0 < (b : ℝ) - r + (η : ℝ) := by
          have hcoe : (η₂ : ℝ) + (η₂ : ℝ) = (η : ℝ) := by exact_mod_cast hη_eq
          linarith [hr.2, show (0 : ℝ) < (η₂ : ℝ) from hη₂]
        have h1 := TauCeti.hasDerivAt_heatCauchyPotential_of_ae_norm_le (g := u) (M := M)
          (ae_of_all _ fun y ↦ by simpa only [Real.norm_eq_abs] using hM y) ht_pos x
        have h2 : HasDerivAt (fun s : ℝ ↦ (b : ℝ) - s + (η : ℝ)) (-1) r := by
          simpa using ((hasDerivAt_const r (b : ℝ)).sub (hasDerivAt_id r)).add_const (η : ℝ)
        have h3 := h1.comp r h2
        rw [hΔ_id r hr.2] at h3
        simpa only [F, F', Function.comp_def, mul_neg, mul_one] using h3)).2
  have hexp_deriv : ∀ r₀ ∈ uIcc (s₁ : ℝ) (s₂ : ℝ),
      HasDerivAt (fun r ↦ Real.exp (-(∫ x, F r x ∂ν)))
        (Real.exp (-(∫ x, F r₀ x ∂ν)) * (-(∫ x, F' r₀ x ∂ν))) r₀ := fun r₀ hr₀ ↦ by
    simpa [Function.comp_def] using
      (Real.hasDerivAt_exp (-(∫ x, F r₀ x ∂ν))).comp r₀ (hF_deriv r₀ hr₀).neg
  have hcont_I : Continuous (fun r : ℝ ↦ ∫ x, F r x ∂ν) :=
    continuous_of_dominated (bound := fun _ ↦ M)
      (fun r ↦ ((TauCeti.continuous_heatCauchyPotential hu_cont
        (fun y ↦ by simpa only [Real.norm_eq_abs] using hM y)).comp
        (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
      (fun r ↦ ae_of_all _ fun x ↦ TauCeti.norm_heatCauchyPotential_le
        (fun y ↦ by simpa only [Real.norm_eq_abs] using hM y) _ x)
      (integrable_const M)
      (ae_of_all _ fun x ↦ (TauCeti.continuous_heatCauchyPotential hu_cont
        (fun y ↦ by simpa only [Real.norm_eq_abs] using hM y)).comp
        (((continuous_const.sub continuous_id).add continuous_const).prodMk continuous_const))
  have hcont_I' : Continuous (fun r : ℝ ↦ ∫ x, F' r x ∂ν) :=
    continuous_of_dominated (bound := fun _ ↦ M₂)
      (fun r ↦ ((TauCeti.continuous_heatCauchyPotential hw.1.continuous_laplacian
        (fun y ↦ by simpa only [Real.norm_eq_abs] using hM₂ y)).comp
        (continuous_const.prodMk continuous_id)).neg.aestronglyMeasurable)
      (fun r ↦ ae_of_all _ fun x ↦ by
        simp only [F', norm_neg]
        exact TauCeti.norm_heatCauchyPotential_le
          (fun y ↦ by simpa only [Real.norm_eq_abs] using hM₂ y) _ x)
      (integrable_const M₂)
      (ae_of_all _ fun x ↦ ((TauCeti.continuous_heatCauchyPotential hw.1.continuous_laplacian
        (fun y ↦ by simpa only [Real.norm_eq_abs] using hM₂ y)).comp
        (((continuous_const.sub continuous_id).add continuous_const).prodMk continuous_const)).neg)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hexp_deriv
    (((Real.continuous_exp.comp hcont_I.neg).mul hcont_I'.neg).intervalIntegrable (s₁ : ℝ) (s₂ : ℝ))
  have hval : ∀ r : ℝ≥0, r ≤ b →
      ∫ x, F (r : ℝ) x ∂ν = measurePairing (heatSemigroupApply ((b - r) + η) u) ν :=
    fun r hrb ↦ integral_congr_ae (ae_of_all _ fun x ↦ by
      simp only [F]; rw [heatSemigroupApply_eq_heatCauchyPotential, NNReal.coe_add,
        NNReal.coe_sub hrb])
  have hval' : ∀ r : ℝ≥0, r ≤ b →
      -(∫ x, F' (r : ℝ) x ∂ν) = measurePairing (Δ (heatSemigroupApply ((b - r) + η) u)) ν :=
    fun r hrb ↦ by
      simp only [F', integral_neg, neg_neg, measurePairing_def]
      have h1 := hΔ_id (r : ℝ) (by
        linarith [show (r : ℝ) ≤ (b : ℝ) from hrb, show (0 : ℝ) < (η₂ : ℝ) from hη₂])
      have h2 : TauCeti.heatCauchyPotential u ((b : ℝ) - (r : ℝ) + (η : ℝ)) =
          heatSemigroupApply ((b - r) + η) u := by
        ext x; rw [heatSemigroupApply_eq_heatCauchyPotential, NNReal.coe_add, NNReal.coe_sub hrb]
      rw [h2] at h1; rw [← h1]
  rw [← hval s₂ hs₂b, ← hval s₁ (hs.trans hs₂b), ← hftc,
    ← setIntegral_Ioc_nnvolume_eq_intervalIntegral hs]
  refine setIntegral_congr_fun measurableSet_Ioc fun r hr ↦ ?_
  rw [hval r (hr.2.trans hs₂b), hval' r (hr.2.trans hs₂b)]

/-- Almost-sure path continuity of `r ↦ ⟨v r, X_r⟩` for any time-Lipschitz family `v` of bounded
continuous functions, proved via a countable rational grid. -/
theorem ae_continuous_measurePairing_of_lipschitz
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {μ : Measure (EuclideanSpace ℝ (Fin d))}
    {g : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ}
    {X : ℝ≥0 → Ω → Measure (EuclideanSpace ℝ (Fin d))}
    (hX : IsSuperprocessMartingaleSolution ℱ P μ g X)
    {v : ℝ≥0 → EuclideanSpace ℝ (Fin d) → ℝ} (hv_cont : ∀ r, Continuous (v r))
    {M : ℝ} (hv_bdd : ∀ r x, |v r x| ≤ M) {L : ℝ} (hL_nn : 0 ≤ L)
    (hv_lip : ∀ r₁ r₂ x, |v r₁ x - v r₂ x| ≤ L * |(r₁ : ℝ) - (r₂ : ℝ)|) :
    ∀ᵐ ω ∂P, Continuous (fun r : ℝ≥0 ↦ measurePairing (v r) (X r ω)) := by
  let q : ℕ × ℕ → ℝ≥0 := fun p ↦ (p.1 : ℝ≥0) / ((p.2 : ℝ≥0) + 1)
  have hY_path : ∀ᵐ ω ∂P, Continuous (fun r : ℝ≥0 ↦ (X r ω).real Set.univ) := by
    simpa [measurePairing_const_one] using
      ae_of_all P (hX.2.2.2.2.2.1 (fun _ ↦ (1 : ℝ)) continuous_const ⟨1, fun _ ↦ by norm_num⟩)
  have hq_path : ∀ᵐ ω ∂P, ∀ p : ℕ × ℕ,
      Continuous (fun r : ℝ≥0 ↦ measurePairing (v (q p)) (X r ω)) :=
    ae_of_all P fun ω p ↦ hX.2.2.2.2.2.1 (v (q p)) (hv_cont (q p)) ⟨M, hv_bdd (q p)⟩ ω
  filter_upwards [hY_path, hq_path] with ω hωY hωq
  rw [continuous_iff_continuousAt]
  intro r₀
  rw [Metric.continuousAt_iff]
  intro ε hε
  obtain ⟨B₀, hB₀⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (f := fun r : ℝ≥0 ↦ (X r ω).real Set.univ) (s := Icc 0 (r₀ + 1)) hωY.continuousOn
  set B := max B₀ 1
  have hB_pos : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hY_le_B : ∀ r : ℝ≥0, r ≤ r₀ + 1 → (X r ω).real Set.univ ≤ B := fun r hr ↦ by
    have h1 := hB₀ r ⟨bot_le, hr⟩
    rw [Real.norm_eq_abs] at h1
    exact ((le_abs_self _).trans h1).trans (le_max_left _ _)
  have hL1_pos : 0 < L + 1 := by linarith
  set δ₁ := ε / (6 * (L + 1) * B)
  have hδ₁_pos : 0 < δ₁ := by positivity
  obtain ⟨n, hn⟩ := exists_nat_gt (1 / δ₁)
  set k := Nat.floor ((r₀ : ℝ) * ((n : ℝ) + 1))
  let p : ℕ × ℕ := (k, n)
  have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hq_dist : |(q p : ℝ) - (r₀ : ℝ)| < δ₁ := by
    have hq_coe : (q p : ℝ) = (k : ℝ) / ((n : ℝ) + 1) := by simp [q, p]
    have hfl1 : (k : ℝ) ≤ (r₀ : ℝ) * ((n : ℝ) + 1) := Nat.floor_le (by positivity)
    have hfl2 : (r₀ : ℝ) * ((n : ℝ) + 1) - 1 < (k : ℝ) := by
      linarith [Nat.lt_floor_add_one ((r₀ : ℝ) * ((n : ℝ) + 1))]
    have h1 : (q p : ℝ) ≤ (r₀ : ℝ) := by rw [hq_coe, div_le_iff₀ hn_pos]; exact hfl1
    have h2 : (r₀ : ℝ) - 1 / ((n : ℝ) + 1) < (q p : ℝ) := by
      rw [hq_coe, lt_div_iff₀ hn_pos, sub_mul, div_mul_cancel₀ _ hn_pos.ne']; linarith
    have habs : |(q p : ℝ) - (r₀ : ℝ)| < 1 / ((n : ℝ) + 1) := by
      rw [abs_lt]; constructor <;> linarith
    have hinv : 1 / ((n : ℝ) + 1) < δ₁ := by
      rw [div_lt_iff₀ hn_pos]
      linarith [(div_lt_iff₀ hδ₁_pos).mp (hn.trans (by linarith : (n : ℝ) < (n : ℝ) + 1))]
    exact habs.trans hinv
  obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := Metric.continuousAt_iff.mp (hωq p).continuousAt (ε / 3) (by linarith)
  refine ⟨min 1 (min δ₁ δ₂), lt_min zero_lt_one (lt_min hδ₁_pos hδ₂_pos), fun r hr ↦ ?_⟩
  have hr1 : dist r r₀ < 1 := lt_of_lt_of_le hr (min_le_left _ _)
  have hrδ₁ : dist r r₀ < δ₁ := lt_of_lt_of_le hr ((min_le_right _ _).trans (min_le_left _ _))
  have hrδ₂ : dist r r₀ < δ₂ := lt_of_lt_of_le hr ((min_le_right _ _).trans (min_le_right _ _))
  have hrr₀_abs : |(r : ℝ) - (r₀ : ℝ)| < δ₁ := by simpa [NNReal.dist_eq, Real.dist_eq] using hrδ₁
  have hr_le : r ≤ r₀ + 1 := by
    have h1 : |(r : ℝ) - (r₀ : ℝ)| < 1 := by simpa [NNReal.dist_eq, Real.dist_eq] using hr1
    exact_mod_cast (by linarith [(abs_lt.mp h1).2] : (r : ℝ) ≤ (r₀ : ℝ) + 1)
  have hmid : |measurePairing (v (q p)) (X r ω) - measurePairing (v (q p)) (X r₀ ω)| < ε / 3 := by
    simpa [Real.dist_eq] using hδ₂ hrδ₂
  have htri : |measurePairing (v r) (X r ω) - measurePairing (v r₀) (X r₀ ω)| ≤
      |measurePairing (v r) (X r ω) - measurePairing (v (q p)) (X r ω)| +
      |measurePairing (v (q p)) (X r ω) - measurePairing (v (q p)) (X r₀ ω)| +
      |measurePairing (v (q p)) (X r₀ ω) - measurePairing (v r₀) (X r₀ ω)| := by
    have h1 := abs_sub_le (measurePairing (v r) (X r ω)) (measurePairing (v (q p)) (X r ω))
      (measurePairing (v r₀) (X r₀ ω))
    have h2 := abs_sub_le (measurePairing (v (q p)) (X r ω)) (measurePairing (v (q p)) (X r₀ ω))
      (measurePairing (v r₀) (X r₀ ω))
    linarith
  have : IsFiniteMeasure (X r ω) := hX.2.2.1 r ω
  have : IsFiniteMeasure (X r₀ ω) := hX.2.2.1 r₀ ω
  have hleft : |measurePairing (v r) (X r ω) - measurePairing (v (q p)) (X r ω)| ≤
      L * (2 * δ₁) * B := by
    rw [← measurePairing_sub (hv_cont r).measurable ⟨M, hv_bdd r⟩
      (hv_cont (q p)).measurable ⟨M, hv_bdd (q p)⟩]
    have hdist : |(r : ℝ) - (q p : ℝ)| ≤ 2 * δ₁ := by
      have := abs_sub_le (r : ℝ) (r₀ : ℝ) (q p : ℝ)
      rw [abs_sub_comm (r₀ : ℝ) (q p : ℝ)] at this; linarith
    exact (measurePairing_abs_le fun x ↦
      (hv_lip r (q p) x).trans (mul_le_mul_of_nonneg_left hdist hL_nn)).trans
      (mul_le_mul_of_nonneg_left (hY_le_B r hr_le) (by positivity))
  have hright : |measurePairing (v (q p)) (X r₀ ω) - measurePairing (v r₀) (X r₀ ω)| ≤
      L * δ₁ * B := by
    rw [← measurePairing_sub (hv_cont (q p)).measurable ⟨M, hv_bdd (q p)⟩
      (hv_cont r₀).measurable ⟨M, hv_bdd r₀⟩]
    exact (measurePairing_abs_le fun x ↦
      (hv_lip (q p) r₀ x).trans (mul_le_mul_of_nonneg_left hq_dist.le hL_nn)).trans
      (mul_le_mul_of_nonneg_left (hY_le_B r₀ (le_add_of_nonneg_right zero_le_one)) (by positivity))
  have hsum_bd : L * (2 * δ₁) * B + L * δ₁ * B ≤ ε / 2 := by
    have h1 : L * (2 * δ₁) * B + L * δ₁ * B = 3 * L * B * δ₁ := by ring
    have h2 : 3 * L * B * δ₁ ≤ 3 * (L + 1) * B * δ₁ := by gcongr; linarith
    have h3 : 3 * (L + 1) * B * δ₁ = ε / 2 := by dsimp only [δ₁]; field_simp; ring
    linarith
  rw [Real.dist_eq]; linarith

/-- Every bounded measurable pairing `ω ↦ ⟨f, X_r ω⟩` is strongly measurable. -/
lemma IsSuperprocessMartingaleSolution.stronglyMeasurable_measurePairing
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {μ : Measure (EuclideanSpace ℝ (Fin d))}
    {g : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ}
    {X : ℝ≥0 → Ω → Measure (EuclideanSpace ℝ (Fin d))}
    (hX : IsSuperprocessMartingaleSolution ℱ P μ g X)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : Measurable f) (hC : ∃ C, ∀ x, |f x| ≤ C)
    (r : ℝ≥0) : StronglyMeasurable (fun ω ↦ measurePairing f (X r ω)) :=
  (((hX.2.2.2.2.1 f hf hC).1 r).mono (ℱ.le r) le_rfl).stronglyMeasurable

lemma aestronglyMeasurable_timeDep_cov
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {μ : Measure (EuclideanSpace ℝ (Fin d))}
    {g : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ}
    {X : ℝ≥0 → Ω → Measure (EuclideanSpace ℝ (Fin d))}
    (hX : IsSuperprocessMartingaleSolution ℱ P μ g X) (hg : IsEnvironmentCovariance g)
    {μt : Measure ℝ≥0} {v : ℝ≥0 → EuclideanSpace ℝ (Fin d) → ℝ}
    (hv_cont : ∀ r, Continuous (v r)) {M : ℝ} (hv_bdd : ∀ r x, |v r x| ≤ M)
    {L : ℝ} (hL_nn : 0 ≤ L)
    (hv_lip : ∀ r₁ r₂ x, |v r₁ x - v r₂ x| ≤ L * |(r₁ : ℝ) - (r₂ : ℝ)|) :
    AEStronglyMeasurable
      (fun p : ℝ≥0 × Ω ↦ ∫ x, (∫ y, g (x, y) * v p.1 x * v p.1 y ∂(X p.1 p.2)) ∂(X p.1 p.2))
      (μt.prod P) := by
  obtain ⟨C_g, h, hCg_nn, hCg, hh_cont, hh_sq, hh_bdd, hh_lim, _, _⟩ := exists_covariance_modes hg
  have hsq' : ∀ N x, ∑ k ∈ Finset.range N, (h k x) ^ 2 ≤ C_g := fun N x ↦
    (hh_sq N x).trans ((le_abs_self _).trans (hCg (x, x)))
  have hhk_le : ∀ k x, |h k x| ≤ Real.sqrt C_g := fun k x ↦ by
    have h1 : (h k x) ^ 2 ≤ C_g :=
      (Finset.single_le_sum (fun j _ ↦ sq_nonneg (h j x))
        (Finset.mem_range.mpr (Nat.lt_succ_self k))).trans (hsq' (k + 1) x)
    exact (Real.sqrt_sq_eq_abs (h k x)).symm.le.trans (Real.sqrt_le_sqrt h1)
  have hterm : ∀ k : ℕ, AEStronglyMeasurable
      (fun p : ℝ≥0 × Ω ↦ (measurePairing (fun x ↦ h k x * v p.1 x) (X p.1 p.2)) ^ 2)
      (μt.prod P) := fun k ↦ by
    have hcont_k : ∀ r, Continuous (fun x ↦ h k x * v r x) := fun r ↦ (hh_cont k).mul (hv_cont r)
    have hbdd_k : ∀ r x, |h k x * v r x| ≤ Real.sqrt C_g * M := fun r x ↦ by
      rw [abs_mul]; exact mul_le_mul (hhk_le k x) (hv_bdd r x) (abs_nonneg _) (Real.sqrt_nonneg _)
    have hlip_k : ∀ r₁ r₂ x, |h k x * v r₁ x - h k x * v r₂ x| ≤
        (Real.sqrt C_g * L) * |(r₁ : ℝ) - (r₂ : ℝ)| := fun r₁ r₂ x ↦ by
      rw [← mul_sub, abs_mul, mul_assoc]
      exact mul_le_mul (hhk_le k x) (hv_lip r₁ r₂ x) (abs_nonneg _) (Real.sqrt_nonneg _)
    have hmeas_t : ∀ r, StronglyMeasurable (fun ω ↦
        measurePairing (fun x ↦ h k x * v r x) (X r ω)) := fun r ↦
      hX.stronglyMeasurable_measurePairing (hcont_k r).measurable ⟨Real.sqrt C_g * M, hbdd_k r⟩ r
    exact (aestronglyMeasurable_uncurry_of_ae_continuous hmeas_t
      (ae_continuous_measurePairing_of_lipschitz hX hcont_k hbdd_k
        (mul_nonneg (Real.sqrt_nonneg _) hL_nn) hlip_k)).pow 2
  refine aestronglyMeasurable_of_tendsto_ae atTop
    (f := fun N (p : ℝ≥0 × Ω) ↦
      ∑ k ∈ Finset.range N, (measurePairing (fun x ↦ h k x * v p.1 x) (X p.1 p.2)) ^ 2)
    (fun N ↦ Finset.aestronglyMeasurable_fun_sum _ fun k _ ↦ hterm k)
    (ae_of_all _ fun ⟨r, ω⟩ ↦ ?_)
  have : IsFiniteMeasure (X r ω) := hX.2.2.1 r ω
  exact tendsto_sum_sq_measurePairing_cov hCg_nn hh_cont hsq' hh_bdd hh_lim (X r ω)
    (hv_cont r).measurable (hv_bdd r)

lemma integrable_totalMass_and_sq_prod
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {μ : Measure (EuclideanSpace ℝ (Fin d))}
    {g : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ}
    {X : ℝ≥0 → Ω → Measure (EuclideanSpace ℝ (Fin d))}
    (hX : IsSuperprocessMartingaleSolution ℱ P μ g X) (a b : ℝ≥0) :
    Integrable (fun p : ℝ≥0 × Ω ↦ (X p.1 p.2).real Set.univ)
      ((nnvolume.restrict (Ioc a b)).prod P) ∧
    Integrable (fun p : ℝ≥0 × Ω ↦ ((X p.1 p.2).real Set.univ) ^ 2)
      ((nnvolume.restrict (Ioc a b)).prod P) := by
  have : IsProbabilityMeasure P := hX.1
  have : IsFiniteMeasure (nnvolume.restrict (Ioc a b)) :=
    ⟨by rw [Measure.restrict_apply_univ, TauCeti.nnvolume_Ioc]; exact ENNReal.coe_lt_top⟩
  have hY_meas : ∀ r, StronglyMeasurable (fun ω ↦ (X r ω).real Set.univ) := fun r ↦ by
    simpa [measurePairing_const_one] using
      hX.stronglyMeasurable_measurePairing (f := fun _ ↦ (1 : ℝ)) measurable_const
        ⟨1, fun _ ↦ by norm_num⟩ r
  have hY_path : ∀ᵐ ω ∂P, Continuous (fun r : ℝ≥0 ↦ (X r ω).real Set.univ) := by
    simpa [measurePairing_const_one] using
      ae_of_all P (hX.2.2.2.2.2.1 (fun _ ↦ (1 : ℝ)) continuous_const ⟨1, fun _ ↦ by norm_num⟩)
  have hY_am : AEStronglyMeasurable (fun p : ℝ≥0 × Ω ↦ (X p.1 p.2).real Set.univ)
      ((nnvolume.restrict (Ioc a b)).prod P) :=
    aestronglyMeasurable_uncurry_of_ae_continuous hY_meas hY_path
  have hY2_int_t : ∀ r, Integrable (fun ω ↦ ((X r ω).real Set.univ) ^ 2) P := fun r ↦ by
    simpa [measurePairing_const_one] using
      ((hX.2.2.2.2.1 (fun _ ↦ (1 : ℝ)) measurable_const ⟨1, fun _ ↦ by norm_num⟩).2 r).integrable_sq
  have hY_int_t : ∀ r, Integrable (fun ω ↦ (X r ω).real Set.univ) P := fun r ↦ by
    simpa [measurePairing_const_one] using
      ((hX.2.2.2.2.1 (fun _ ↦ (1 : ℝ)) measurable_const ⟨1, fun _ ↦ by norm_num⟩).2 r).integrable
        one_le_two
  have hY1 : Integrable (fun p : ℝ≥0 × Ω ↦ (X p.1 p.2).real Set.univ)
      ((nnvolume.restrict (Ioc a b)).prod P) := by
    refine (integrable_prod_iff hY_am).mpr ⟨ae_of_all _ hY_int_t, ?_⟩
    refine Integrable.of_bound hY_am.norm.integral_prod_right' (μ.real Set.univ)
      (ae_of_all _ fun r ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
    have heq : ∫ ω, ‖(X r ω).real Set.univ‖ ∂P = ∫ ω, (X r ω).real Set.univ ∂P :=
      integral_congr_ae (ae_of_all _ fun ω ↦ by
        dsimp only
        rw [Real.norm_eq_abs, abs_of_nonneg
          (by rw [Measure.real_def]; exact ENNReal.toReal_nonneg)])
    rw [heq, hX.integral_totalMass_eq r]
  have hY2_am : AEStronglyMeasurable (fun p : ℝ≥0 × Ω ↦ ((X p.1 p.2).real Set.univ) ^ 2)
      ((nnvolume.restrict (Ioc a b)).prod P) := hY_am.pow 2
  have hY2 : Integrable (fun p : ℝ≥0 × Ω ↦ ((X p.1 p.2).real Set.univ) ^ 2)
      ((nnvolume.restrict (Ioc a b)).prod P) := by
    refine (integrable_prod_iff hY2_am).mpr ⟨ae_of_all _ hY2_int_t, ?_⟩
    refine Integrable.of_bound hY2_am.norm.integral_prod_right'
      (∫ ω, ((X b ω).real Set.univ) ^ 2 ∂P) ?_
    refine (ae_restrict_iff' measurableSet_Ioc).mpr (ae_of_all _ fun r hr ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
    have heq : ∫ ω, ‖((X r ω).real Set.univ) ^ 2‖ ∂P = ∫ ω, ((X r ω).real Set.univ) ^ 2 ∂P :=
      integral_congr_ae (ae_of_all _ fun ω ↦ by
        dsimp only; rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)])
    rw [heq]; exact hX.integral_totalMass_sq_le hr.2
  exact ⟨hY1, hY2⟩

/-- Pointwise Lipschitz bound on the quadratic-variation functional `q(f, ν)` in `f`. -/
lemma abs_q_sub_le {g : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ}
    (hg : IsEnvironmentCovariance g) {C_g : ℝ} (hCg_nn : 0 ≤ C_g) (hCg : ∀ p, |g p| ≤ C_g)
    (ν : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure ν]
    {f₁ f₂ : EuclideanSpace ℝ (Fin d) → ℝ} (hf₁ : Continuous f₁) (hf₂ : Continuous f₂)
    {M ε : ℝ} (hM_nn : 0 ≤ M) (hε_nn : 0 ≤ ε)
    (hb₁ : ∀ x, |f₁ x| ≤ M) (hb₂ : ∀ x, |f₂ x| ≤ M) (hdiff : ∀ x, |f₁ x - f₂ x| ≤ ε) :
    |(measurePairing (fun x ↦ (f₁ x) ^ 2) ν + ∫ x, (∫ y, g (x, y) * f₁ x * f₁ y ∂ν) ∂ν) -
      (measurePairing (fun x ↦ (f₂ x) ^ 2) ν + ∫ x, (∫ y, g (x, y) * f₂ x * f₂ y ∂ν) ∂ν)| ≤
      2 * M * ε * (ν.real Set.univ + C_g * (ν.real Set.univ) ^ 2) := by
  have hsq : |measurePairing (fun x ↦ (f₁ x) ^ 2) ν - measurePairing (fun x ↦ (f₂ x) ^ 2) ν| ≤
      2 * M * ε * ν.real Set.univ := by
    rw [← measurePairing_sub (hf₁.measurable.pow_const 2)
      ⟨M ^ 2, fun x ↦ by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hb₁ x) 2⟩
      (hf₂.measurable.pow_const 2)
      ⟨M ^ 2, fun x ↦ by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hb₂ x) 2⟩]
    refine measurePairing_abs_le fun x ↦ ?_
    rw [show (f₁ x) ^ 2 - (f₂ x) ^ 2 = (f₁ x - f₂ x) * (f₁ x + f₂ x) by ring, abs_mul]
    have hsum : |f₁ x + f₂ x| ≤ 2 * M := (abs_add_le _ _).trans (by linarith [hb₁ x, hb₂ x])
    exact (mul_le_mul (hdiff x) hsum (abs_nonneg _) hε_nn).trans_eq (by ring)
  have hint_g : ∀ f : EuclideanSpace ℝ (Fin d) → ℝ, Continuous f → (∀ x, |f x| ≤ M) →
      Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        g p * f p.1 * f p.2) (ν.prod ν) := fun f hf hb ↦
    Integrable.of_bound
      ((hg.1.measurable.mul (hf.measurable.comp measurable_fst)).mul
        (hf.measurable.comp measurable_snd)).aestronglyMeasurable (C_g * M * M)
      (ae_of_all _ fun ⟨x, y⟩ ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_mul]
        exact mul_le_mul (mul_le_mul (hCg (x, y)) (hb x) (abs_nonneg _) hCg_nn)
          (hb y) (abs_nonneg _) (by positivity))
  have h1 := hint_g f₁ hf₁ hb₁
  have h2 := hint_g f₂ hf₂ hb₂
  have hcov : |∫ x, (∫ y, g (x, y) * f₁ x * f₁ y ∂ν) ∂ν -
      ∫ x, (∫ y, g (x, y) * f₂ x * f₂ y ∂ν) ∂ν| ≤
      2 * M * ε * C_g * (ν.real Set.univ) ^ 2 := by
    rw [← integral_prod _ h1, ← integral_prod _ h2, ← integral_sub h1 h2]
    refine abs_integral_le_integral_abs.trans ?_
    have hpt : ∀ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
        |g p * f₁ p.1 * f₁ p.2 - g p * f₂ p.1 * f₂ p.2| ≤ 2 * M * ε * C_g := fun ⟨x, y⟩ ↦ by
      rw [show g (x, y) * f₁ x * f₁ y - g (x, y) * f₂ x * f₂ y =
        g (x, y) * ((f₁ x - f₂ x) * f₁ y + f₂ x * (f₁ y - f₂ y)) by ring, abs_mul]
      have hinner : |(f₁ x - f₂ x) * f₁ y + f₂ x * (f₁ y - f₂ y)| ≤ 2 * M * ε := by
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_mul]
        have ha := mul_le_mul (hdiff x) (hb₁ y) (abs_nonneg _) hε_nn
        have hb := mul_le_mul (hb₂ x) (hdiff y) (abs_nonneg _) hM_nn
        linarith
      exact (mul_le_mul (hCg (x, y)) hinner (abs_nonneg _) hCg_nn).trans_eq (by ring)
    refine (integral_mono (h1.sub h2).abs (integrable_const _) hpt).trans ?_
    rw [integral_const, Measure.real_def, ← Set.univ_prod_univ, Measure.prod_prod,
      ENNReal.toReal_mul, smul_eq_mul]
    rw [show (ν Set.univ).toReal * (ν Set.univ).toReal = (ν.real Set.univ) ^ 2 by
      simp [Measure.real_def, sq]]
    ring_nf; rfl
  have hsplit : (measurePairing (fun x ↦ (f₁ x) ^ 2) ν +
        ∫ x, (∫ y, g (x, y) * f₁ x * f₁ y ∂ν) ∂ν) -
      (measurePairing (fun x ↦ (f₂ x) ^ 2) ν + ∫ x, (∫ y, g (x, y) * f₂ x * f₂ y ∂ν) ∂ν) =
      (measurePairing (fun x ↦ (f₁ x) ^ 2) ν - measurePairing (fun x ↦ (f₂ x) ^ 2) ν) +
      (∫ x, (∫ y, g (x, y) * f₁ x * f₁ y ∂ν) ∂ν -
        ∫ x, (∫ y, g (x, y) * f₂ x * f₂ y ∂ν) ∂ν) := by ring
  rw [hsplit]
  exact (abs_add_le _ _).trans (by linarith)

/-- Integrability of `ω ↦ q(f, X_r ω)` at a fixed time `r`. -/
lemma integrable_q_at_time
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {μ : Measure (EuclideanSpace ℝ (Fin d))}
    {g : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ}
    {X : ℝ≥0 → Ω → Measure (EuclideanSpace ℝ (Fin d))}
    (hX : IsSuperprocessMartingaleSolution ℱ P μ g X) (hg : IsEnvironmentCovariance g)
    {C_g : ℝ} (hCg_nn : 0 ≤ C_g) (hCg : ∀ p, |g p| ≤ C_g)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : Continuous f)
    {M : ℝ} (hfb : ∀ x, |f x| ≤ M) (r : ℝ≥0) :
    Integrable (fun ω ↦ measurePairing (fun x ↦ (f x) ^ 2) (X r ω) +
      ∫ x, (∫ y, g (x, y) * f x * f y ∂(X r ω)) ∂(X r ω)) P := by
  have : IsProbabilityMeasure P := hX.1
  have h1 : Integrable (fun ω ↦ measurePairing (fun x ↦ (f x) ^ 2) (X r ω)) P :=
    ((hX.2.2.2.2.1 (fun x ↦ (f x) ^ 2) (hf.measurable.pow_const 2)
      ⟨M ^ 2, fun x ↦ by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hfb x) 2⟩).2 r
      ).integrable one_le_two
  have hY2 : Integrable (fun ω ↦ ((X r ω).real Set.univ) ^ 2) P := by
    simpa [measurePairing_const_one] using
      ((hX.2.2.2.2.1 (fun _ ↦ (1 : ℝ)) measurable_const ⟨1, fun _ ↦ by norm_num⟩).2 r).integrable_sq
  obtain ⟨Cg', h', hCg'_nn, hCg', hh'_cont, hh'_sq, hh'_bdd, hh'_lim, _, _⟩ :=
    exists_covariance_modes hg
  have hsq'' : ∀ N x, ∑ k ∈ Finset.range N, (h' k x) ^ 2 ≤ Cg' := fun N x ↦
    (hh'_sq N x).trans ((le_abs_self _).trans (hCg' (x, x)))
  have hcov_am : AEStronglyMeasurable (fun ω ↦
      ∫ x, (∫ y, g (x, y) * f x * f y ∂(X r ω)) ∂(X r ω)) P := by
    refine aestronglyMeasurable_of_tendsto_ae atTop
      (f := fun N ω ↦ ∑ k ∈ Finset.range N, (measurePairing (fun x ↦ h' k x * f x) (X r ω)) ^ 2)
      (fun N ↦ Finset.aestronglyMeasurable_fun_sum _ fun k _ ↦ by
        have hk_bdd : ∀ x, |h' k x * f x| ≤ Real.sqrt Cg' * M := fun x ↦ by
          rw [abs_mul]
          have hle1 : (h' k x) ^ 2 ≤ Cg' :=
            (Finset.single_le_sum (fun i _ ↦ sq_nonneg (h' i x))
              (Finset.mem_range.mpr (Nat.lt_succ_self k))).trans (hsq'' (k + 1) x)
          exact mul_le_mul ((Real.sqrt_sq_eq_abs _).symm.le.trans (Real.sqrt_le_sqrt hle1))
            (hfb x) (abs_nonneg _) (Real.sqrt_nonneg _)
        exact (hX.stronglyMeasurable_measurePairing ((hh'_cont k).mul hf).measurable
          ⟨Real.sqrt Cg' * M, hk_bdd⟩ r).aestronglyMeasurable.pow 2)
      (ae_of_all _ fun ω ↦ by
        have : IsFiniteMeasure (X r ω) := hX.2.2.1 r ω
        exact tendsto_sum_sq_measurePairing_cov hCg'_nn hh'_cont hsq'' hh'_bdd hh'_lim (X r ω)
          hf.measurable hfb)
  have h2 := (hY2.const_mul (C_g * M ^ 2)).mono' hcov_am (ae_of_all _ fun ω ↦ by
    have : IsFiniteMeasure (X r ω) := hX.2.2.1 r ω
    simpa only [Real.norm_eq_abs] using abs_integral_integral_cov_le hCg_nn hCg (X r ω) hfb)
  exact h1.add h2

end HeatFlowHelpers

end ProbabilityTheory
