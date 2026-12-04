module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym

/-!
# $L^1$ Dual Representation, Weak-$L^1$ Mazur Lemma, and Stieltjes Time-Change

This module establishes four measure-theoretic and functional-analytic results on finite measure
spaces and the unit interval `[0, 1]`: Riesz representation of `(Lp ℝ 1 ν)*`, weak-$L^1$ Mazur
convex-combination theorems, the Stieltjes left-continuous inverse and change-of-variables formula,
and pointwise convergence of monotone functions from endpoint, dense, and jump convergence. All
declarations compile under standard Lean axioms.

## Main definitions

- `PaperLib.MeasureTheory.stieltjesLeftInv`: the left-continuous generalized inverse
  `sInf {t ∈ [0, 1] | u ≤ F t}` of a `StieltjesFunction ℝ`.

## Main results

- `PaperLib.MeasureTheory.exists_bounded_measurable_eq_dual_L1`: Riesz representation of
  `StrongDual ℝ (Lp ℝ 1 ν)` on a finite measure space.
- `PaperLib.MeasureTheory.exists_convexComb_L1_lt_of_weak_tendsto`,
  `PaperLib.MeasureTheory.exists_convexComb_ae_tendsto_of_weak_tendsto`: weak-$L^1$ Mazur $L^1$
  and almost-everywhere convex-combination theorems.
- `PaperLib.MeasureTheory.stieltjesLeftInv_of_le`,
  `PaperLib.MeasureTheory.stieltjesLeftInv_of_gt`,
  `PaperLib.MeasureTheory.stieltjesLeftInv_mem_Icc`,
  `PaperLib.MeasureTheory.stieltjesLeftInv_mem_Ioc`,
  `PaperLib.MeasureTheory.stieltjesLeftInv_le_iff`,
  `PaperLib.MeasureTheory.stieltjesLeftInv_monotoneOn`,
  `PaperLib.MeasureTheory.measurable_stieltjesLeftInv`,
  `PaperLib.MeasureTheory.stieltjesLeftInv_id`: basic properties, Galois connection, monotonicity,
  and measurability of `stieltjesLeftInv`.
- `PaperLib.MeasureTheory.map_stieltjesLeftInv_volume_restrict_Ioc`,
  `PaperLib.MeasureTheory.setIntegral_Ioc_stieltjes_eq_setIntegral_leftInv`: pushforward of
  Lebesgue measure and time-change formula for Lebesgue–Stieltjes integrals on `(0, 1]`.
- `PaperLib.MeasureTheory.stieltjes_measure_singleton_pos_iff_not_continuousAt`,
  `PaperLib.MeasureTheory.stieltjes_measure_singleton_pos_of_not_continuousAt`: characterization of
  atoms of a Lebesgue–Stieltjes measure via discontinuity points.
- `PaperLib.MeasureTheory.tendsto_of_monotone_of_dense_of_jumps`: pointwise convergence on
  `[0, 1]` of monotone functions from endpoint, dense, and jump-point convergence.

## References

- C. Dellacherie and P.-A. Meyer, *Probabilities and Potential*, North-Holland (1978),
  doi:10.1016/s0304-0208(08)x7141-5.
- V. I. Bogachev, *Measure Theory*, Springer (2007), doi:10.1007/978-3-540-34514-5.
- O. Kallenberg, *Foundations of Modern Probability*, 3rd ed., Springer (2021),
  doi:10.1007/978-3-030-61871-1.
- C. Doléans, *Existence du processus croissant naturel associé à un potentiel de la classe (D)*,
  Probab. Theory Relat. Fields 9 (1968), doi:10.1007/bf00531754.
- K. M. Rao, *On Decomposition Theorems of Meyer*, Math. Scand. 24 (1969),
  doi:10.7146/math.scand.a-10920.
- M. Beiglböck, W. Schachermayer, and B. Veliyev, *A short proof of the Doob–Meyer theorem*,
  Stochastic Process. Appl. (2011), doi:10.1016/j.spa.2011.12.001.
-/

public section

open Filter Topology MeasureTheory
open scoped ENNReal NNReal

namespace PaperLib.MeasureTheory

/-! ### Section 1: Riesz representation for `(Lp ℝ 1 ν)*` on finite measure spaces -/

section L1Dual

variable {α : Type*} [MeasurableSpace α] {ν : Measure α} [IsFiniteMeasure ν]

private lemma dual_indicatorConstLp_bounds (φ : StrongDual ℝ (Lp ℝ 1 ν))
    {E : Set α} (hE : MeasurableSet E) :
    0 ≤ φ (indicatorConstLp 1 hE (measure_ne_top ν E) 1) + ‖φ‖ * ν.real E ∧
      φ (indicatorConstLp 1 hE (measure_ne_top ν E) 1) + ‖φ‖ * ν.real E ≤
        2 * ‖φ‖ * ν.real E := by
  have hnorm : ‖indicatorConstLp 1 hE (measure_ne_top ν E) (1 : ℝ)‖ = ν.real E := by
    rw [norm_indicatorConstLp one_ne_zero ENNReal.one_ne_top]; simp [Measure.real]
  have hbounds := abs_le.mp <| by
    simpa [Real.norm_eq_abs, hnorm] using
      φ.le_opNorm (indicatorConstLp 1 hE (measure_ne_top ν E) (1 : ℝ))
  constructor <;> linarith

private lemma indicatorConstLp_biUnion_range {f : ℕ → Set α} (hf : ∀ n, MeasurableSet (f n))
    (hd : Pairwise (Function.onFun Disjoint f)) (N : ℕ) :
    indicatorConstLp 1 (Finset.measurableSet_biUnion (Finset.range N) (fun n _ ↦ hf n))
        (measure_ne_top ν _) (1 : ℝ) =
      ∑ n ∈ Finset.range N, indicatorConstLp 1 (hf n) (measure_ne_top ν (f n)) (1 : ℝ) := by
  induction N with
  | zero => simp [indicatorConstLp_empty]
  | succ N ih =>
    have hS : MeasurableSet (⋃ n ∈ Finset.range N, f n) :=
      Finset.measurableSet_biUnion (Finset.range N) (fun n _ ↦ hf n)
    have hdisj : Disjoint (⋃ n ∈ Finset.range N, f n) (f N) :=
      Set.disjoint_iUnion_left.mpr fun n ↦ Set.disjoint_iUnion_left.mpr fun hn ↦
        hd (Nat.ne_of_lt (Finset.mem_range.mp hn))
    have hunion : (⋃ n ∈ Finset.range (N + 1), f n) = (⋃ n ∈ Finset.range N, f n) ∪ f N := by
      ext x; simp [Finset.mem_range, le_iff_lt_or_eq, or_and_right, exists_or]
    have heq : indicatorConstLp 1 (Finset.measurableSet_biUnion (Finset.range (N + 1))
        (fun n _ ↦ hf n)) (measure_ne_top ν _) (1 : ℝ) =
        indicatorConstLp 1 (hS.union (hf N)) (measure_ne_top ν _) (1 : ℝ) := by congr 1
    rw [heq, indicatorConstLp_disjoint_union hS (hf N) (measure_ne_top ν _) (measure_ne_top ν _)
      hdisj (1 : ℝ), ih, Finset.sum_range_succ]

private lemma tendsto_indicatorConstLp_biUnion_range {f : ℕ → Set α}
    (hf : ∀ n, MeasurableSet (f n)) (hd : Pairwise (Function.onFun Disjoint f)) :
    Tendsto (fun N ↦ ∑ n ∈ Finset.range N,
        indicatorConstLp 1 (hf n) (measure_ne_top ν (f n)) (1 : ℝ))
      atTop (𝓝 (indicatorConstLp 1 (MeasurableSet.iUnion hf) (measure_ne_top ν _) (1 : ℝ))) := by
  have hS : ∀ N, MeasurableSet (⋃ n ∈ Finset.range N, f n) := fun N ↦
    Finset.measurableSet_biUnion (Finset.range N) (fun n _ ↦ hf n)
  have htail : Tendsto (fun N ↦ ν ((⋃ n, f n) \ ⋃ n ∈ Finset.range N, f n)) atTop (𝓝 0) := by
    have hanti : Antitone (fun N ↦ (⋃ n, f n) \ ⋃ n ∈ Finset.range N, f n) := fun m n hmn x hx ↦
      ⟨hx.1, fun hx' ↦ hx.2 (by
        simp only [Set.mem_iUnion, Finset.mem_range] at hx' ⊢
        rcases hx' with ⟨k, hk, hxk⟩; exact ⟨k, lt_of_lt_of_le hk hmn, hxk⟩)⟩
    have hinter : (⋂ N, (⋃ n, f n) \ ⋃ n ∈ Finset.range N, f n) = ∅ := by
      ext x
      simp only [Set.mem_iInter, Set.mem_sdiff, Set.mem_iUnion, Finset.mem_range,
        Set.mem_empty_iff_false, iff_false, not_forall]
      by_cases hx : ∃ n, x ∈ f n
      · rcases hx with ⟨n, hxn⟩; exact ⟨n + 1, fun h ↦ h.2 ⟨n, Nat.lt_succ_self n, hxn⟩⟩
      · exact ⟨0, fun h ↦ hx h.1⟩
    have ht := tendsto_measure_iInter_atTop
      (fun N ↦ ((MeasurableSet.iUnion hf).diff (hS N)).nullMeasurableSet) hanti
      ⟨0, measure_ne_top ν _⟩
    rwa [hinter, measure_empty] at ht
  have htail_real : Tendsto (fun N ↦ ν.real ((⋃ n, f n) \ ⋃ n ∈ Finset.range N, f n))
      atTop (𝓝 0) := by
    simpa [Function.comp_def, Measure.real] using
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp htail
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N₀, hN₀⟩ := (Metric.tendsto_atTop.mp htail_real) ε hε
  refine ⟨N₀, fun N hN ↦ ?_⟩
  rw [← indicatorConstLp_biUnion_range hf hd N, dist_indicatorConstLp_eq_norm,
    norm_indicatorConstLp one_ne_zero ENNReal.one_ne_top]
  have hsub : (⋃ n ∈ Finset.range N, f n) ⊆ ⋃ n, f n := fun x hx ↦ by
    simp only [Set.mem_iUnion, Finset.mem_range] at hx ⊢
    rcases hx with ⟨n, _, hxn⟩; exact ⟨n, hxn⟩
  rw [symmDiff_comm, symmDiff_of_ge hsub]
  simpa [Measure.real, Real.dist_eq, abs_of_nonneg ENNReal.toReal_nonneg] using hN₀ N hN

private noncomputable def dualPosMeasure (φ : StrongDual ℝ (Lp ℝ 1 ν)) : Measure α :=
  Measure.ofMeasurable
    (fun E hE ↦ ENNReal.ofReal (φ (indicatorConstLp 1 hE (measure_ne_top ν E) 1) + ‖φ‖ * ν.real E))
    (by simp [indicatorConstLp_empty, Measure.real])
    (fun f hf hd ↦ by
      have hU : MeasurableSet (⋃ n, f n) := MeasurableSet.iUnion hf
      have hnn : ∀ n,
          0 ≤ φ (indicatorConstLp 1 (hf n) (measure_ne_top ν (f n)) 1) + ‖φ‖ * ν.real (f n) :=
        fun n ↦ (dual_indicatorConstLp_bounds φ (hf n)).1
      have hφ : Tendsto (fun N ↦ ∑ n ∈ Finset.range N,
            φ (indicatorConstLp 1 (hf n) (measure_ne_top ν (f n)) 1))
          atTop (𝓝 (φ (indicatorConstLp 1 hU (measure_ne_top ν _) 1))) := by
        simpa only [Function.comp_def, map_sum] using
          (φ.continuous.tendsto _).comp (tendsto_indicatorConstLp_biUnion_range hf hd)
      have hν_sum : HasSum (fun n ↦ ν.real (f n)) (ν.real (⋃ n, f n)) := by
        have h1 : ν (⋃ n, f n) = ∑' n, ν (f n) := measure_iUnion hd hf
        have h2 := ENNReal.hasSum_toReal (f := fun n ↦ ν (f n))
          (by rw [← h1]; exact measure_ne_top ν _)
        simpa only [Measure.real, h1, ← ENNReal.tsum_toReal_eq (fun n ↦ measure_ne_top ν (f n))]
          using h2
      have hν_tend : Tendsto (fun N ↦ ∑ n ∈ Finset.range N, ‖φ‖ * ν.real (f n))
          atTop (𝓝 (‖φ‖ * ν.real (⋃ n, f n))) := by
        simpa only [Function.comp_def, Finset.mul_sum] using
          (continuous_const_mul ‖φ‖ |>.tendsto _).comp hν_sum.tendsto_sum_nat
      have hsum := (hasSum_iff_tendsto_nat_of_nonneg hnn _).mpr
        (by simpa only [Finset.sum_add_distrib] using hφ.add hν_tend)
      rw [← hsum.tsum_eq, ENNReal.ofReal_tsum_of_nonneg hnn hsum.summable])

private lemma dualPosMeasure_apply (φ : StrongDual ℝ (Lp ℝ 1 ν))
    {E : Set α} (hE : MeasurableSet E) :
    dualPosMeasure φ E =
      ENNReal.ofReal (φ (indicatorConstLp 1 hE (measure_ne_top ν E) 1) + ‖φ‖ * ν.real E) :=
  Measure.ofMeasurable_apply E hE

private lemma dualPosMeasure_le_smul (φ : StrongDual ℝ (Lp ℝ 1 ν)) :
    dualPosMeasure φ ≤ ENNReal.ofReal (2 * ‖φ‖) • ν := by
  refine Measure.le_iff.mpr fun E hE ↦ ?_
  rw [dualPosMeasure_apply φ hE, smul_apply, smul_eq_mul]
  calc
    ENNReal.ofReal (φ (indicatorConstLp 1 hE (measure_ne_top ν E) 1) + ‖φ‖ * ν.real E)
      ≤ ENNReal.ofReal (2 * ‖φ‖ * ν.real E) :=
        ENNReal.ofReal_le_ofReal (dual_indicatorConstLp_bounds φ hE).2
    _ = ENNReal.ofReal (2 * ‖φ‖) * ν E := by
        rw [ENNReal.ofReal_mul (by positivity), Measure.real,
          ENNReal.ofReal_toReal (measure_ne_top ν E)]

/-- Riesz representation for the continuous dual of $L^1(\nu)$ on a finite measure space: every
`φ : StrongDual ℝ (Lp ℝ 1 ν)` is represented by integration against a bounded Borel-measurable
function `h : α → ℝ` with `|h x| ≤ ‖φ‖` for all `x`. -/
theorem exists_bounded_measurable_eq_dual_L1 (φ : StrongDual ℝ (Lp ℝ 1 ν)) :
    ∃ h : α → ℝ, Measurable h ∧ (∀ x, |h x| ≤ ‖φ‖) ∧
      ∀ (f : α → ℝ) (hf : MemLp f 1 ν), φ (hf.toLp f) = ∫ x, f x * h x ∂ν := by
  let μp : Measure α := dualPosMeasure φ
  have hle : μp ≤ ENNReal.ofReal (2 * ‖φ‖) • ν := dualPosMeasure_le_smul φ
  have : IsFiniteMeasure μp := ⟨lt_of_le_of_lt (hle Set.univ) (by
    rw [smul_apply, smul_eq_mul]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top ν Set.univ))⟩
  have hac : μp ≪ ν := Measure.AbsolutelyContinuous.mk fun s _ hs ↦ by
    have h0 := hle s; rwa [smul_apply, smul_eq_mul, hs, mul_zero, nonpos_iff_eq_zero] at h0
  let h : α → ℝ := fun x ↦ max (-‖φ‖) (min ‖φ‖ ((μp.rnDeriv ν x).toReal - ‖φ‖))
  have hh_meas : Measurable h := measurable_const.max (measurable_const.min
    (((μp.measurable_rnDeriv ν).ennreal_toReal).sub measurable_const))
  have hh_bound : ∀ x, |h x| ≤ ‖φ‖ := fun x ↦
    abs_le.mpr ⟨le_max_left _ _, max_le (by linarith [norm_nonneg φ]) (min_le_left _ _)⟩
  have hrn_le : μp.rnDeriv ν ≤ᵐ[ν] fun _ ↦ ENNReal.ofReal (2 * ‖φ‖) :=
    ae_le_of_forall_setLIntegral_le_of_sigmaFinite (μp.measurable_rnDeriv ν) fun s _ _ ↦ by
      rw [Measure.setLIntegral_rnDeriv hac s, setLIntegral_const]
      simpa [smul_apply, smul_eq_mul] using hle s
  have hh_ae : h =ᵐ[ν] fun x ↦ (μp.rnDeriv ν x).toReal - ‖φ‖ := by
    filter_upwards [hrn_le] with x hx
    have h0 : 0 ≤ (μp.rnDeriv ν x).toReal := ENNReal.toReal_nonneg
    have h2 : (μp.rnDeriv ν x).toReal ≤ 2 * ‖φ‖ := by
      simpa [ENNReal.toReal_ofReal (by positivity : 0 ≤ 2 * ‖φ‖)] using
        ENNReal.toReal_mono ENNReal.ofReal_ne_top hx
    dsimp only [h]; rw [min_eq_right (by linarith), max_eq_right (by linarith)]
  have h_ind : ∀ {E : Set α} (hE : MeasurableSet E),
      φ (indicatorConstLp 1 hE (measure_ne_top ν E) 1) = ∫ x in E, h x ∂ν := fun {E} hE ↦ by
    have hμpE : μp.real E =
        φ (indicatorConstLp 1 hE (measure_ne_top ν E) 1) + ‖φ‖ * ν.real E := by
      rw [Measure.real, dualPosMeasure_apply φ hE,
        ENNReal.toReal_ofReal (dual_indicatorConstLp_bounds φ hE).1]
    calc
      φ (indicatorConstLp 1 hE (measure_ne_top ν E) 1) = μp.real E - ‖φ‖ * ν.real E := by linarith
      _ = (∫ x in E, (μp.rnDeriv ν x).toReal ∂ν) - ∫ _ in E, ‖φ‖ ∂ν := by
        rw [Measure.setIntegral_toReal_rnDeriv hac E, setIntegral_const, smul_eq_mul, mul_comm]
      _ = ∫ x in E, ((μp.rnDeriv ν x).toReal - ‖φ‖) ∂ν :=
        (integral_sub (Measure.integrableOn_toReal_rnDeriv (measure_ne_top μp E))
          integrableOn_const).symm
      _ = ∫ x in E, h x ∂ν := setIntegral_congr_ae hE (hh_ae.symm.mono fun x hx _ ↦ hx)
  have h_mul_int : ∀ g : Lp ℝ 1 ν, Integrable (fun x ↦ g x * h x) ν := fun g ↦
    (L1.integrable_coeFn g).mul_bdd hh_meas.aestronglyMeasurable
      (Filter.Eventually.of_forall fun x ↦ by simpa [Real.norm_eq_abs] using hh_bound x)
  let G : Lp ℝ 1 ν → ℝ := fun g ↦ ∫ x, g x * h x ∂ν
  have hG_add : ∀ g₁ g₂ : Lp ℝ 1 ν, G (g₁ + g₂) = G g₁ + G g₂ := fun g₁ g₂ ↦ by
    dsimp only [G]; rw [← integral_add (h_mul_int g₁) (h_mul_int g₂)]
    exact integral_congr_ae <| (Lp.coeFn_add g₁ g₂).mono fun x hx ↦ by
      dsimp only; rw [hx, Pi.add_apply, add_mul]
  have hG_cont : Continuous G := by
    refine Metric.continuous_iff.mpr fun g ε hε ↦
      ⟨ε / (‖φ‖ + 1), div_pos hε (by positivity), fun g' hg' ↦ ?_⟩
    have hsub : G g' - G g = ∫ x, (g' - g) x * h x ∂ν := by
      dsimp only [G]; rw [← integral_sub (h_mul_int g') (h_mul_int g)]
      exact integral_congr_ae <| (Lp.coeFn_sub g' g).mono fun x hx ↦ by
        dsimp only; rw [hx, Pi.sub_apply, sub_mul]
    rw [Real.dist_eq, hsub]
    calc
      |∫ x, (g' - g) x * h x ∂ν| ≤ ∫ x, |(g' - g) x * h x| ∂ν := by
        simpa only [Real.norm_eq_abs] using
          norm_integral_le_integral_norm (fun x ↦ (g' - g) x * h x)
      _ ≤ ∫ x, |(g' - g) x| * ‖φ‖ ∂ν := integral_mono_of_nonneg
        (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _)
        ((L1.integrable_coeFn (g' - g)).norm.mul_const ‖φ‖)
        (Filter.Eventually.of_forall fun x ↦ by
          dsimp only; rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hh_bound x) (abs_nonneg _))
      _ = ‖g' - g‖ * ‖φ‖ := by
        rw [integral_mul_const, L1.norm_eq_integral_norm]; simp only [Real.norm_eq_abs]
      _ < (ε / (‖φ‖ + 1)) * (‖φ‖ + 1) := by
        have hdist : ‖g' - g‖ < ε / (‖φ‖ + 1) := by rwa [dist_eq_norm] at hg'
        exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _))
          (mul_lt_mul_of_pos_right hdist (by positivity))
      _ = ε := div_mul_cancel₀ ε (by positivity)
  have hEq : ∀ g : Lp ℝ 1 ν, φ g = G g := by
    refine Lp.induction (p := 1) ENNReal.one_ne_top (fun g ↦ φ g = G g) ?_
      (fun _ _ _ _ _ h1 h2 ↦ by rw [map_add, hG_add, h1, h2]) (isClosed_eq φ.continuous hG_cont)
    intro c s hs hνs
    have hcoe : (⇑(c • indicatorConstLp 1 hs (measure_ne_top ν s) (1 : ℝ))) =ᵐ[ν]
        s.indicator (fun _ ↦ c) := by
      filter_upwards [Lp.coeFn_smul c (indicatorConstLp 1 hs (measure_ne_top ν s) (1 : ℝ)),
        indicatorConstLp_coeFn (p := 1) (hs := hs) (hμs := measure_ne_top ν s) (c := (1 : ℝ))]
        with x hx1 hx2
      rw [hx1, Pi.smul_apply, hx2, smul_eq_mul]; by_cases hxs : x ∈ s <;> simp [hxs]
    have hsmul : (Lp.simpleFunc.indicatorConst 1 hs hνs.ne c : Lp ℝ 1 ν) =
        c • indicatorConstLp 1 hs (measure_ne_top ν s) (1 : ℝ) := by
      apply Lp.ext
      rw [Lp.simpleFunc.coe_indicatorConst]
      exact indicatorConstLp_coeFn.trans hcoe.symm
    rw [hsmul, map_smul, smul_eq_mul, h_ind hs]
    dsimp only [G]
    calc
      c * ∫ x in s, h x ∂ν = ∫ x in s, c * h x ∂ν := (integral_const_mul c _).symm
      _ = ∫ x, s.indicator (fun y ↦ c * h y) x ∂ν := (integral_indicator hs).symm
      _ = ∫ x, (c • indicatorConstLp 1 hs (measure_ne_top ν s) (1 : ℝ)) x * h x ∂ν :=
        integral_congr_ae (hcoe.mono fun x hx ↦ by
          dsimp only; rw [hx]; by_cases hxs : x ∈ s <;> simp [hxs])
  refine ⟨h, hh_meas, hh_bound, fun f hf ↦ ?_⟩
  rw [hEq (hf.toLp f)]
  exact integral_congr_ae (hf.coeFn_toLp.mono fun x hx ↦ by dsimp only; rw [hx])

end L1Dual

/-! ### Section 2: Weak-$L^1$ Mazur convex-combination theorem -/

section WeakL1Mazur

variable {α : Type*} [MeasurableSpace α] {ν : Measure α}

private lemma Lp_coeFn_finset_sum {ι : Type*} (s : Finset ι) (u : ι → Lp ℝ 1 ν) :
    (⇑(∑ i ∈ s, u i)) =ᵐ[ν] fun x ↦ ∑ i ∈ s, u i x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    filter_upwards [Lp.coeFn_zero ℝ 1 ν] with x hx
    simpa only [Finset.sum_empty, Pi.zero_apply] using hx
  | insert a s ha ih =>
    filter_upwards [Lp.coeFn_add (u a) (∑ i ∈ s, u i), ih] with x hx1 hx2
    rw [Finset.sum_insert ha, hx1, Pi.add_apply, hx2, Finset.sum_insert ha]

private lemma integrable_finset_sum' {ι : Type*} (s : Finset ι) {u : ι → α → ℝ}
    (hu : ∀ i ∈ s, Integrable (u i) ν) :
    Integrable (fun x ↦ ∑ i ∈ s, u i x) ν := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hu a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hu i (Finset.mem_insert_of_mem hi))

variable [IsFiniteMeasure ν]

/-- Weak-$L^1$ Mazur theorem on a finite measure space: if `f n → g` weakly in $L^1(\nu)$ against
every bounded Borel-measurable function, then for every tail index `N` and `ε > 0`, there is a
finite convex combination of `{f n | n ≥ N}` within `ε` of `g` in $L^1(\nu)$. -/
theorem exists_convexComb_L1_lt_of_weak_tendsto {f : ℕ → α → ℝ} {g : α → ℝ}
    (hf : ∀ n, Integrable (f n) ν) (hg : Integrable g ν)
    (hweak : ∀ h : α → ℝ, Measurable h → (∃ C : ℝ, ∀ x, |h x| ≤ C) →
      Tendsto (fun n ↦ ∫ x, h x * f n x ∂ν) atTop (𝓝 (∫ x, h x * g x ∂ν)))
    (N : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (s : Finset ℕ) (w : ℕ → ℝ),
      (∀ n ∈ s, N ≤ n) ∧ (∀ n ∈ s, 0 ≤ w n) ∧ ∑ n ∈ s, w n = 1 ∧
      ∫ x, |(∑ n ∈ s, w n * f n x) - g x| ∂ν < ε := by
  classical
  let F : ℕ → Lp ℝ 1 ν := fun n ↦ (memLp_one_iff_integrable.mpr (hf n)).toLp (f n)
  let G : Lp ℝ 1 ν := (memLp_one_iff_integrable.mpr hg).toLp g
  have hG_mem : G ∈ closure (convexHull ℝ (F '' Set.Ici N)) := by
    by_contra hnot
    obtain ⟨φ, u, hφK, hφG⟩ :=
      geometric_hahn_banach_closed_point (convex_convexHull ℝ _).closure isClosed_closure hnot
    obtain ⟨h, hh_meas, hh_bdd, hφ_eq⟩ := exists_bounded_measurable_eq_dual_L1 φ
    have hφF : ∀ n, φ (F n) = ∫ x, h x * f n x ∂ν := fun n ↦ by
      rw [hφ_eq (f n) (memLp_one_iff_integrable.mpr (hf n))]
      exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ mul_comm _ _)
    have hφG_eq : φ G = ∫ x, h x * g x ∂ν := by
      rw [hφ_eq g (memLp_one_iff_integrable.mpr hg)]
      exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ mul_comm _ _)
    have htend : Tendsto (fun n ↦ φ (F n)) atTop (𝓝 (φ G)) := by
      simpa only [hφF, hφG_eq] using hweak h hh_meas ⟨‖φ‖, hh_bdd⟩
    have hle : φ G ≤ u := le_of_tendsto htend (eventually_atTop.mpr ⟨N, fun n hn ↦
      (hφK (F n) (subset_closure (subset_convexHull ℝ _ ⟨n, hn, rfl⟩))).le⟩)
    exact (hφG.trans_le hle).false
  obtain ⟨y, hy_mem, hy_dist⟩ := Metric.mem_closure_iff.mp hG_mem ε hε
  obtain ⟨ι, _, w', z, hw'₀, hw'₁, hz, rfl⟩ := mem_convexHull_iff_exists_fintype.mp hy_mem
  choose idx hidx_ge hidx_eq using hz
  let s : Finset ℕ := Finset.univ.image idx
  let w : ℕ → ℝ := fun n ↦ ∑ i ∈ Finset.univ.filter (fun i ↦ idx i = n), w' i
  have hs_ge : ∀ n ∈ s, N ≤ n := fun n hn ↦ by
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hn; exact hidx_ge i
  have hw_nonneg : ∀ n ∈ s, 0 ≤ w n := fun n _ ↦ Finset.sum_nonneg fun i _ ↦ hw'₀ i
  have hw_sum : ∑ n ∈ s, w n = 1 := by
    rw [Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := s) (g := idx)
      (fun i _ ↦ Finset.mem_image_of_mem idx (Finset.mem_univ i)) w', hw'₁]
  have hy_eq : ∑ i : ι, w' i • z i = ∑ n ∈ s, w n • F n := by
    rw [Finset.sum_congr rfl fun i _ ↦ by rw [← hidx_eq i]]
    symm
    calc
      ∑ n ∈ s, w n • F n
        = ∑ n ∈ s, ∑ i ∈ Finset.univ.filter (fun i ↦ idx i = n), w' i • F (idx i) :=
          Finset.sum_congr rfl fun n _ ↦ by
            rw [Finset.sum_smul]
            exact Finset.sum_congr rfl fun i hi ↦ by rw [(Finset.mem_filter.mp hi).2]
      _ = ∑ i : ι, w' i • F (idx i) :=
          Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := s) (g := idx)
            (fun i _ ↦ Finset.mem_image_of_mem idx (Finset.mem_univ i)) (fun i ↦ w' i • F (idx i))
  have hcoe : (⇑((∑ n ∈ s, w n • F n) - G)) =ᵐ[ν] fun x ↦ (∑ n ∈ s, w n * f n x) - g x := by
    have h2 : ∀ n ∈ s, (⇑(w n • F n)) =ᵐ[ν] fun x ↦ w n * f n x := fun n _ ↦ by
      filter_upwards [Lp.coeFn_smul (w n) (F n),
        (memLp_one_iff_integrable.mpr (hf n)).coeFn_toLp] with x hx1 hx2
      rw [hx1, Pi.smul_apply, hx2, smul_eq_mul]
    filter_upwards [Lp.coeFn_sub (∑ n ∈ s, w n • F n) G,
      Lp_coeFn_finset_sum s (fun n ↦ w n • F n), (Filter.eventually_all_finset s).mpr h2,
      (memLp_one_iff_integrable.mpr hg).coeFn_toLp] with x hx1 hx2 hx3 hx4
    rw [hx1, Pi.sub_apply, hx2, hx4]
    exact congrArg (· - g x) (Finset.sum_congr rfl fun n hn ↦ hx3 n hn)
  refine ⟨s, w, hs_ge, hw_nonneg, hw_sum, ?_⟩
  calc
    ∫ x, |(∑ n ∈ s, w n * f n x) - g x| ∂ν = ∫ x, ‖((∑ n ∈ s, w n • F n) - G) x‖ ∂ν :=
      integral_congr_ae (hcoe.symm.mono fun x hx ↦ by dsimp only at hx ⊢; rw [Real.norm_eq_abs, hx])
    _ = ‖(∑ n ∈ s, w n • F n) - G‖ := (L1.norm_eq_integral_norm _).symm
    _ = dist G (∑ i : ι, w' i • z i) := by rw [← hy_eq, dist_comm, dist_eq_norm]
    _ < ε := hy_dist

/-- Sequential $L^1$-and-almost-everywhere Mazur theorem on a finite measure space: under weak-$L^1$
convergence `f n → g` against bounded measurable test functions, there exist tail convex
combinations converging to `g` both in $L^1(\nu)$ and $\nu$-almost everywhere. -/
theorem exists_convexComb_ae_tendsto_of_weak_tendsto {f : ℕ → α → ℝ} {g : α → ℝ}
    (hf : ∀ n, Integrable (f n) ν) (hg : Integrable g ν)
    (hweak : ∀ h : α → ℝ, Measurable h → (∃ C : ℝ, ∀ x, |h x| ≤ C) →
      Tendsto (fun n ↦ ∫ x, h x * f n x ∂ν) atTop (𝓝 (∫ x, h x * g x ∂ν))) :
    ∃ (s : ℕ → Finset ℕ) (w : ℕ → ℕ → ℝ),
      (∀ m, (∀ n ∈ s m, m ≤ n) ∧ (∀ n ∈ s m, 0 ≤ w m n) ∧ ∑ n ∈ s m, w m n = 1) ∧
      Tendsto (fun m ↦ ∫ x, |(∑ n ∈ s m, w m n * f n x) - g x| ∂ν) atTop (𝓝 0) ∧
      ∀ᵐ x ∂ν, Tendsto (fun m ↦ ∑ n ∈ s m, w m n * f n x) atTop (𝓝 (g x)) := by
  have hex : ∀ m : ℕ, ∃ (s : Finset ℕ) (w : ℕ → ℝ),
      (∀ n ∈ s, m ≤ n) ∧ (∀ n ∈ s, 0 ≤ w n) ∧ ∑ n ∈ s, w n = 1 ∧
      ∫ x, |(∑ n ∈ s, w n * f n x) - g x| ∂ν < (1 / 2 : ℝ) ^ m := fun m ↦
    exists_convexComb_L1_lt_of_weak_tendsto hf hg hweak m (by positivity)
  choose s w hs_ge hw_nn hw_sum hint using hex
  have hL1 : Tendsto (fun m ↦ ∫ x, |(∑ n ∈ s m, w m n * f n x) - g x| ∂ν) atTop (𝓝 0) :=
    squeeze_zero (fun m ↦ integral_nonneg fun _ ↦ abs_nonneg _) (fun m ↦ (hint m).le)
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
  refine ⟨s, w, fun m ↦ ⟨hs_ge m, hw_nn m, hw_sum m⟩, hL1, ?_⟩
  let err : ℕ → α → ℝ := fun m x ↦ |(∑ n ∈ s m, w m n * f n x) - g x|
  have herr_int : ∀ m, Integrable (err m) ν := fun m ↦
    ((integrable_finset_sum' (s m) fun n _ ↦ (hf n).const_mul (w m n)).sub hg).abs
  have hlint_lt_top : ∫⁻ x, ∑' m, ENNReal.ofReal (err m x) ∂ν < ⊤ := by
    rw [lintegral_tsum (fun m ↦ (herr_int m).aestronglyMeasurable.aemeasurable.ennreal_ofReal)]
    calc
      ∑' m, ∫⁻ x, ENNReal.ofReal (err m x) ∂ν = ∑' m, ENNReal.ofReal (∫ x, err m x ∂ν) :=
        tsum_congr fun m ↦ (ofReal_integral_eq_lintegral_ofReal (herr_int m)
          (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _)).symm
      _ ≤ ∑' m, ENNReal.ofReal ((1 / 2 : ℝ) ^ m) :=
        tsum_le_tsum fun m ↦ ENNReal.ofReal_le_ofReal (hint m).le
      _ < ⊤ := by
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity)
          (summable_geometric_of_lt_one (by norm_num) (by norm_num))]
        exact ENNReal.ofReal_lt_top
  filter_upwards [ae_lt_top' (AEMeasurable.tsum fun m ↦
    (herr_int m).aestronglyMeasurable.aemeasurable.ennreal_ofReal) hlint_lt_top.ne] with x hx
  have hsum : Summable (fun m ↦ err m x) :=
    (ENNReal.summable_toReal hx.ne).congr fun m ↦ ENNReal.toReal_ofReal (abs_nonneg _)
  exact tendsto_iff_norm_sub_tendsto_zero.mpr
    (by simpa [Real.norm_eq_abs] using hsum.tendsto_atTop_zero)

end WeakL1Mazur

/-! ### Section 3: Stieltjes left-continuous inverse and time-change formula -/

section StieltjesTimeChange

/-- The left-continuous inverse of a `StieltjesFunction ℝ` restricted to the unit interval
$[0, 1]$, defined by `sInf {t ∈ [0, 1] | u ≤ F t}`. -/
noncomputable def stieltjesLeftInv (F : StieltjesFunction ℝ) (u : ℝ) : ℝ :=
  sInf {t : ℝ | t ∈ Set.Icc (0 : ℝ) 1 ∧ u ≤ F t}

/-- For `u ≤ F 0`, `stieltjesLeftInv F u` equals `0`. -/
@[simp]
theorem stieltjesLeftInv_of_le (F : StieltjesFunction ℝ) {u : ℝ} (hu : u ≤ F 0) :
    stieltjesLeftInv F u = 0 := by
  exact le_antisymm (csInf_le ⟨0, fun _ ht ↦ ht.1.1⟩ ⟨⟨le_rfl, zero_le_one⟩, hu⟩)
    (le_csInf ⟨0, ⟨le_rfl, zero_le_one⟩, hu⟩ fun _ ht ↦ ht.1.1)

/-- For `F 1 < u`, `stieltjesLeftInv F u` equals `0` by empty-infimum convention. -/
@[simp]
theorem stieltjesLeftInv_of_gt (F : StieltjesFunction ℝ) {u : ℝ} (hu : F 1 < u) :
    stieltjesLeftInv F u = 0 := by
  have hempty : {t : ℝ | t ∈ Set.Icc (0 : ℝ) 1 ∧ u ≤ F t} = ∅ :=
    Set.eq_empty_iff_forall_notMem.mpr fun t ht ↦ not_le_of_gt ((F.mono ht.1.2).trans_lt hu) ht.2
  rw [stieltjesLeftInv, hempty, Real.sInf_empty]

/-- Every value of `PaperLib.MeasureTheory.stieltjesLeftInv F` lies in `[0, 1]`. -/
theorem stieltjesLeftInv_mem_Icc (F : StieltjesFunction ℝ) (u : ℝ) :
    stieltjesLeftInv F u ∈ Set.Icc (0 : ℝ) 1 := by
  by_cases hu : u ≤ F 1
  · exact ⟨le_csInf ⟨1, ⟨zero_le_one, le_rfl⟩, hu⟩ fun _ ht ↦ ht.1.1,
      csInf_le ⟨0, fun _ ht ↦ ht.1.1⟩ ⟨⟨zero_le_one, le_rfl⟩, hu⟩⟩
  · rw [stieltjesLeftInv_of_gt F (lt_of_not_ge hu)]; exact ⟨le_rfl, zero_le_one⟩

/-- For `u ∈ (F 0, F 1]`, the left-continuous inverse
`PaperLib.MeasureTheory.stieltjesLeftInv F u` lies in `(0, 1]`. -/
theorem stieltjesLeftInv_mem_Ioc (F : StieltjesFunction ℝ) {u : ℝ}
    (hu₀ : F 0 < u) (hu₁ : u ≤ F 1) :
    stieltjesLeftInv F u ∈ Set.Ioc (0 : ℝ) 1 := by
  refine ⟨?_, (stieltjesLeftInv_mem_Icc F u).2⟩
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.mp
    ((F.right_continuous 0).preimage_mem_nhdsWithin (Iio_mem_nhds hu₀))
  refine lt_of_lt_of_le (half_pos hδ) (le_csInf ⟨1, ⟨zero_le_one, le_rfl⟩, hu₁⟩ fun t ht ↦ ?_)
  by_contra hlt
  exact (not_le_of_gt (hball ⟨by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg ht.1.1]
    exact (lt_of_not_ge hlt).trans (half_lt_self hδ), ht.1.1⟩)) ht.2

/-- Galois connection between `PaperLib.MeasureTheory.stieltjesLeftInv F` and `F`: for
`u ≤ F 1` and `t ∈ [0, 1]`, `stieltjesLeftInv F u ≤ t ↔ u ≤ F t`. -/
theorem stieltjesLeftInv_le_iff (F : StieltjesFunction ℝ) {u t : ℝ}
    (hu : u ≤ F 1) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    stieltjesLeftInv F u ≤ t ↔ u ≤ F t := by
  refine ⟨fun hle ↦ ?_, fun huFt ↦ csInf_le ⟨0, fun _ hr ↦ hr.1.1⟩ ⟨ht, huFt⟩⟩
  let s₀ := stieltjesLeftInv F u
  have hu_le : u ≤ F s₀ := by
    by_contra hlt
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.mp
      ((F.right_continuous s₀).preimage_mem_nhdsWithin (Iio_mem_nhds (lt_of_not_ge hlt)))
    obtain ⟨r, hr_mem, hr_lt⟩ := exists_lt_of_csInf_lt
      (⟨1, ⟨zero_le_one, le_rfl⟩, hu⟩ : {r : ℝ | r ∈ Set.Icc (0 : ℝ) 1 ∧ u ≤ F r}.Nonempty)
      (lt_add_of_pos_right s₀ hδ)
    have hs₀_le : s₀ ≤ r := csInf_le ⟨0, fun _ hr ↦ hr.1.1⟩ hr_mem
    exact (not_le_of_gt (hball ⟨by
      rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hs₀_le)]; linarith,
      hs₀_le⟩)) hr_mem.2
  exact hu_le.trans (F.mono hle)

/-- `PaperLib.MeasureTheory.stieltjesLeftInv F` is monotone on `(-∞, F 1]`. -/
theorem stieltjesLeftInv_monotoneOn (F : StieltjesFunction ℝ) :
    MonotoneOn (stieltjesLeftInv F) (Set.Iic (F 1)) := fun _ hu₁ _ hu₂ hle ↦
  (stieltjesLeftInv_le_iff F hu₁ (stieltjesLeftInv_mem_Icc F _)).mpr
    (hle.trans ((stieltjesLeftInv_le_iff F hu₂ (stieltjesLeftInv_mem_Icc F _)).mp le_rfl))

/-- `PaperLib.MeasureTheory.stieltjesLeftInv F` is Borel measurable. -/
theorem measurable_stieltjesLeftInv (F : StieltjesFunction ℝ) :
    Measurable (stieltjesLeftInv F) := by
  refine measurable_of_Iic fun a ↦ ?_
  by_cases ha0 : a < 0
  · have hemp : stieltjesLeftInv F ⁻¹' Set.Iic a = ∅ := Set.eq_empty_iff_forall_notMem.mpr
      fun u hu ↦ not_le_of_gt (ha0.trans_le (stieltjesLeftInv_mem_Icc F u).1) hu
    rw [hemp]; exact MeasurableSet.empty
  · push Not at ha0
    by_cases ha1 : a ≤ 1
    · have hpre : stieltjesLeftInv F ⁻¹' Set.Iic a = Set.Iic (F a) ∪ Set.Ioi (F 1) := by
        ext u; simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_union, Set.mem_Ioi]
        by_cases hu : u ≤ F 1
        · rw [stieltjesLeftInv_le_iff F hu ⟨ha0, ha1⟩]
          exact ⟨Or.inl, fun h ↦ h.elim id fun hgt ↦ (not_lt_of_ge hu hgt).elim⟩
        · have hgt : F 1 < u := lt_of_not_ge hu
          rw [stieltjesLeftInv_of_gt F hgt]; exact ⟨fun _ ↦ Or.inr hgt, fun _ ↦ ha0⟩
      rw [hpre]; exact measurableSet_Iic.union measurableSet_Ioi
    · push Not at ha1
      have huniv : stieltjesLeftInv F ⁻¹' Set.Iic a = Set.univ :=
        Set.eq_univ_iff_forall.mpr fun u ↦ (stieltjesLeftInv_mem_Icc F u).2.trans ha1.le
      rw [huniv]; exact MeasurableSet.univ

/-- The left-continuous inverse `stieltjesLeftInv F` pushes Lebesgue measure on `(F 0, F 1]`
forward to the Lebesgue–Stieltjes measure `F.measure` restricted to `(0, 1]`. -/
theorem map_stieltjesLeftInv_volume_restrict_Ioc (F : StieltjesFunction ℝ) :
    (volume.restrict (Set.Ioc (F 0) (F 1))).map (stieltjesLeftInv F) =
      F.measure.restrict (Set.Ioc (0 : ℝ) 1) := by
  have : IsFiniteMeasure (volume.restrict (Set.Ioc (F 0) (F 1))) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
  have : IsFiniteMeasure ((volume.restrict (Set.Ioc (F 0) (F 1))).map (stieltjesLeftInv F)) :=
    Measure.isFiniteMeasure_map _ _
  refine Measure.ext_of_Iic _ _ fun a ↦ ?_
  rw [Measure.map_apply (measurable_stieltjesLeftInv F) measurableSet_Iic,
    Measure.restrict_apply ((measurable_stieltjesLeftInv F) measurableSet_Iic),
    Measure.restrict_apply measurableSet_Iic]
  by_cases ha0 : a ≤ 0
  · have hL : stieltjesLeftInv F ⁻¹' Set.Iic a ∩ Set.Ioc (F 0) (F 1) = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun u ⟨hle, hu₀, hu₁⟩ ↦
        (not_lt_of_ge (hle.trans ha0)) (stieltjesLeftInv_mem_Ioc F hu₀ hu₁).1
    have hR : Set.Iic a ∩ Set.Ioc (0 : ℝ) 1 = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun t ⟨hle, ht₀, _⟩ ↦
        (not_lt_of_ge (hle.trans ha0)) ht₀
    rw [hL, hR, measure_empty, measure_empty]
  · push Not at ha0
    by_cases ha1 : a ≤ 1
    · have hL : stieltjesLeftInv F ⁻¹' Set.Iic a ∩ Set.Ioc (F 0) (F 1) = Set.Ioc (F 0) (F a) := by
        ext u; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Iic, Set.mem_Ioc]
        exact ⟨fun ⟨hle, hu₀, hu₁⟩ ↦ ⟨hu₀, (stieltjesLeftInv_le_iff F hu₁ ⟨ha0.le, ha1⟩).mp hle⟩,
          fun ⟨hu₀, hua⟩ ↦
            ⟨(stieltjesLeftInv_le_iff F (hua.trans (F.mono ha1)) ⟨ha0.le, ha1⟩).mpr hua,
              hu₀, hua.trans (F.mono ha1)⟩⟩
      have hR : Set.Iic a ∩ Set.Ioc (0 : ℝ) 1 = Set.Ioc (0 : ℝ) a := by
        ext t; simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Ioc]
        exact ⟨fun ⟨hta, ht0, _⟩ ↦ ⟨ht0, hta⟩, fun ⟨ht0, hta⟩ ↦ ⟨hta, ht0, hta.trans ha1⟩⟩
      rw [hL, hR, Real.volume_Ioc, F.measure_Ioc]
    · push Not at ha1
      rw [Set.inter_eq_right.mpr fun u _ ↦ (stieltjesLeftInv_mem_Icc F u).2.trans ha1.le,
        Set.inter_eq_right.mpr fun t (ht : t ∈ Set.Ioc (0 : ℝ) 1) ↦ ht.2.trans ha1.le,
        Real.volume_Ioc, F.measure_Ioc]

/-- Time-change (change-of-variables) formula for Lebesgue–Stieltjes integrals over `(0, 1]`:
integrating a Borel-measurable function `g` against `F.measure` on `(0, 1]` equals integrating
`g ∘ stieltjesLeftInv F` against Lebesgue measure on `(F 0, F 1]`. -/
theorem setIntegral_Ioc_stieltjes_eq_setIntegral_leftInv (F : StieltjesFunction ℝ)
    {g : ℝ → ℝ} (hg : Measurable g) :
    ∫ t in Set.Ioc (0 : ℝ) 1, g t ∂F.measure =
      ∫ u in Set.Ioc (F 0) (F 1), g (stieltjesLeftInv F u) ∂volume := by
  rw [← map_stieltjesLeftInv_volume_restrict_Ioc F,
    integral_map (measurable_stieltjesLeftInv F).aemeasurable hg.aestronglyMeasurable]

/-- A point `t : ℝ` is an atom of `F.measure` if and only if `F` is discontinuous at `t`. -/
theorem stieltjes_measure_singleton_pos_iff_not_continuousAt (F : StieltjesFunction ℝ) (t : ℝ) :
    0 < F.measure {t} ↔ ¬ ContinuousAt F t := by
  rw [F.measure_singleton t, ENNReal.ofReal_pos, sub_pos,
    F.mono.continuousAt_iff_leftLim_eq_rightLim, F.rightLim_eq t]
  exact ⟨ne_of_lt, fun hne ↦ lt_of_le_of_ne (F.mono.leftLim_le le_rfl) hne⟩

/-- Every discontinuity point of a `StieltjesFunction ℝ` has strictly positive `F.measure` mass. -/
theorem stieltjes_measure_singleton_pos_of_not_continuousAt (F : StieltjesFunction ℝ) {t : ℝ}
    (ht : ¬ ContinuousAt F t) :
    0 < F.measure {t} :=
  (stieltjes_measure_singleton_pos_iff_not_continuousAt F t).mpr ht

end StieltjesTimeChange

/-! ### Section 4: Monotone dense-plus-atoms pointwise convergence on `[0, 1]` -/

section MonotoneDenseJumps

/-- Pointwise convergence on `[0, 1]` for a sequence of monotone functions `B n`: convergence at
the endpoints `0` and `1`, on a dense subset `D ⊆ [0, 1]`, and at every discontinuity point of
`F` implies convergence at every `t ∈ [0, 1]`. -/
theorem tendsto_of_monotone_of_dense_of_jumps
    {F : Set.Icc (0 : ℝ) 1 → ℝ} {B : ℕ → Set.Icc (0 : ℝ) 1 → ℝ}
    (hB : ∀ n, Monotone (B n))
    (h0 : Tendsto (fun n ↦ B n 0) atTop (𝓝 (F 0)))
    (h1 : Tendsto (fun n ↦ B n 1) atTop (𝓝 (F 1)))
    (hD : ∃ D : Set (Set.Icc (0 : ℝ) 1), Dense D ∧
      ∀ t ∈ D, Tendsto (fun n ↦ B n t) atTop (𝓝 (F t)))
    (hJ : ∀ t : Set.Icc (0 : ℝ) 1, ¬ ContinuousAt F t →
      Tendsto (fun n ↦ B n t) atTop (𝓝 (F t))) :
    ∀ t : Set.Icc (0 : ℝ) 1, Tendsto (fun n ↦ B n t) atTop (𝓝 (F t)) := by
  rcases hD with ⟨D, hD_dense, hD_tend⟩
  intro t
  by_cases hcont : ContinuousAt F t
  · by_cases ht0 : t = 0
    · simpa [ht0] using h0
    · by_cases ht1 : t = 1
      · simpa [ht1] using h1
      · have ht0_lt : (0 : ℝ) < t.1 := lt_of_le_of_ne t.2.1 (fun h ↦ ht0 (Subtype.ext h.symm))
        have ht1_lt : t.1 < 1 := lt_of_le_of_ne t.2.2 (fun h ↦ ht1 (Subtype.ext h))
        rw [Metric.tendsto_atTop]
        intro ε hε
        obtain ⟨δ, hδ, hδ_cont⟩ := Metric.continuousAt_iff.mp hcont (ε / 2) (half_pos hε)
        let r : ℝ := min δ (min t.1 (1 - t.1))
        have hr : 0 < r := lt_min hδ (lt_min ht0_lt (sub_pos.mpr ht1_lt))
        have hr_δ : r ≤ δ := min_le_left _ _
        have hr_t : r ≤ t.1 := (min_le_right _ _).trans (min_le_left _ _)
        have hr_1t : r ≤ 1 - t.1 := (min_le_right _ _).trans (min_le_right _ _)
        obtain ⟨d₁, hd₁_U, hd₁_D⟩ := hD_dense.inter_open_nonempty
          ((Subtype.val : Set.Icc (0 : ℝ) 1 → ℝ) ⁻¹' Set.Ioo (t.1 - r) t.1)
          (isOpen_Ioo.preimage continuous_subtype_val)
          ⟨⟨t.1 - r / 2, ⟨by linarith, by linarith⟩⟩, ⟨by linarith, by linarith⟩⟩
        obtain ⟨d₂, hd₂_U, hd₂_D⟩ := hD_dense.inter_open_nonempty
          ((Subtype.val : Set.Icc (0 : ℝ) 1 → ℝ) ⁻¹' Set.Ioo t.1 (t.1 + r))
          (isOpen_Ioo.preimage continuous_subtype_val)
          ⟨⟨t.1 + r / 2, ⟨by linarith, by linarith⟩⟩, ⟨by linarith, by linarith⟩⟩
        have hFd₁ := abs_lt.mp (by simpa [Real.dist_eq] using hδ_cont (by
          rw [Subtype.dist_eq, Real.dist_eq, abs_of_neg (sub_neg.mpr hd₁_U.2)]
          linarith [hd₁_U.1]))
        have hFd₂ := abs_lt.mp (by simpa [Real.dist_eq] using hδ_cont (by
          rw [Subtype.dist_eq, Real.dist_eq, abs_of_pos (sub_pos.mpr hd₂_U.1)]
          linarith [hd₂_U.2]))
        obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp (hD_tend d₁ hd₁_D) (ε / 2) (half_pos hε)
        obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp (hD_tend d₂ hd₂_D) (ε / 2) (half_pos hε)
        refine ⟨max N₁ N₂, fun n hn ↦ ?_⟩
        have hB₁ := abs_lt.mp (by simpa [Real.dist_eq] using hN₁ n (le_trans (le_max_left _ _) hn))
        have hB₂ := abs_lt.mp (by simpa [Real.dist_eq] using hN₂ n (le_trans (le_max_right _ _) hn))
        have hle₁ : B n d₁ ≤ B n t := hB n (Subtype.coe_le_coe.mp hd₁_U.2.le)
        have hle₂ : B n t ≤ B n d₂ := hB n (Subtype.coe_le_coe.mp hd₂_U.1.le)
        rw [Real.dist_eq, abs_lt]; constructor <;> linarith
  · exact hJ t hcont

end MonotoneDenseJumps

/-! ### Section 5: Concrete evaluations and nontriviality witnesses -/

section Witnesses

/-- On `[0, 1]`, `stieltjesLeftInv StieltjesFunction.id` is the identity. -/
@[simp]
theorem stieltjesLeftInv_id {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    stieltjesLeftInv StieltjesFunction.id u = u := by
  refine le_antisymm ((stieltjesLeftInv_le_iff StieltjesFunction.id hu.2 hu).mpr le_rfl) ?_
  by_contra hlt
  exact (not_le_of_gt (lt_of_not_ge hlt))
    ((stieltjesLeftInv_le_iff StieltjesFunction.id hu.2
      (stieltjesLeftInv_mem_Icc StieltjesFunction.id u)).mp le_rfl)

/-- Positive nontrivial witness: a step `StieltjesFunction ℝ` with a jump discontinuity at
`1 / 2 ∈ (0, 1)` has strictly positive singleton measure at `1 / 2`. -/
private theorem exists_stieltjesFunction_not_continuousAt :
    ∃ (F : StieltjesFunction ℝ) (t : ℝ),
      t ∈ Set.Ioo (0 : ℝ) 1 ∧ ¬ ContinuousAt F t ∧ 0 < F.measure {t} := by
  let F : StieltjesFunction ℝ :=
    { toFun := fun x ↦ if (1 / 2 : ℝ) ≤ x then 1 else 0
      mono' := fun x y hxy ↦ by
        dsimp only; split_ifs with hx hy
        · exact le_rfl
        · exact (hy (hx.trans hxy)).elim
        · exact zero_le_one
        · exact le_rfl
      right_continuous' := fun x ↦ by
        by_cases hx : (1 / 2 : ℝ) ≤ x
        · refine continuousWithinAt_const.congr_of_eventuallyEq
            (Filter.eventually_iff_exists_mem.mpr ⟨Set.Ici x, self_mem_nhdsWithin, fun y hy ↦
              ite_eq_left_iff.mpr fun h ↦ (h (hx.trans hy)).elim⟩)
            (ite_eq_left_iff.mpr fun h ↦ (h hx).elim)
        · refine continuousWithinAt_const.congr_of_eventuallyEq
            (Filter.eventually_iff_exists_mem.mpr ⟨Set.Iio (1 / 2 : ℝ),
              nhdsWithin_le_nhds (Iio_mem_nhds (lt_of_not_ge hx)), fun y hy ↦
              ite_eq_right_iff.mpr fun h ↦ (not_le_of_gt hy h).elim⟩)
            (ite_eq_right_iff.mpr fun h ↦ (hx h).elim) }
  have hnc : ¬ ContinuousAt F (1 / 2 : ℝ) := fun hc ↦ by
    have hFhalf : (1 / 2 : ℝ) < F (1 / 2 : ℝ) := by
      change (1 / 2 : ℝ) < if (1 / 2 : ℝ) ≤ 1 / 2 then 1 else 0; norm_num
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp (hc.preimage_mem_nhds (Ioi_mem_nhds hFhalf))
    have hgt : (1 / 2 : ℝ) < F ((1 / 2 : ℝ) - δ / 2) := hball (by
      rw [Metric.mem_ball, Real.dist_eq, show (1 / 2 : ℝ) - δ / 2 - 1 / 2 = -(δ / 2) by ring,
        abs_neg, abs_of_pos (half_pos hδ)]; exact half_lt_self hδ)
    have hval : F ((1 / 2 : ℝ) - δ / 2) = 0 := ite_eq_right_iff.mpr fun h ↦ by linarith
    linarith
  exact ⟨F, 1 / 2, ⟨by norm_num, by norm_num⟩, hnc,
    stieltjes_measure_singleton_pos_of_not_continuousAt F hnc⟩

/-- Negative nontrivial witness: `StieltjesFunction.id` is continuous at `1 / 2 ∈ (0, 1)` and
assigns zero mass to `{1 / 2}`. -/
private theorem exists_stieltjesFunction_continuousAt :
    ∃ (F : StieltjesFunction ℝ) (t : ℝ),
      t ∈ Set.Ioo (0 : ℝ) 1 ∧ ContinuousAt F t ∧ F.measure {t} = 0 := by
  refine ⟨StieltjesFunction.id, 1 / 2, ⟨by norm_num, by norm_num⟩, continuous_id.continuousAt, ?_⟩
  simp [StieltjesFunction.measure_singleton, StieltjesFunction.id_leftLim]

/-- Active nontrivial witness on `Set.Icc (0 : ℝ) 1` satisfying all hypotheses of
`tendsto_of_monotone_of_dense_of_jumps` with a genuine jump discontinuity at `1 / 2`. -/
private theorem exists_nontrivial_monotone_dense_jumps_witness :
    Nontrivial (Set.Icc (0 : ℝ) 1) ∧
    ∃ (F : Set.Icc (0 : ℝ) 1 → ℝ) (B : ℕ → Set.Icc (0 : ℝ) 1 → ℝ),
      (∀ n, Monotone (B n)) ∧
      Tendsto (fun n ↦ B n 0) atTop (𝓝 (F 0)) ∧
      Tendsto (fun n ↦ B n 1) atTop (𝓝 (F 1)) ∧
      (∃ D : Set (Set.Icc (0 : ℝ) 1), Dense D ∧
        ∀ t ∈ D, Tendsto (fun n ↦ B n t) atTop (𝓝 (F t))) ∧
      (∀ t : Set.Icc (0 : ℝ) 1, ¬ ContinuousAt F t →
        Tendsto (fun n ↦ B n t) atTop (𝓝 (F t))) ∧
      ∃ t : Set.Icc (0 : ℝ) 1, ¬ ContinuousAt F t := by
  have hnt : Nontrivial (Set.Icc (0 : ℝ) 1) :=
    ⟨⟨0, 1, fun h ↦ zero_ne_one (congrArg Subtype.val h)⟩⟩
  let F : Set.Icc (0 : ℝ) 1 → ℝ := fun t ↦ if (1 / 2 : ℝ) ≤ t.1 then 1 else 0
  let B : ℕ → Set.Icc (0 : ℝ) 1 → ℝ := fun n t ↦ (1 - 1 / ((n : ℝ) + 1)) * F t
  have hconv : ∀ t, Tendsto (fun n ↦ B n t) atTop (𝓝 (F t)) := fun t ↦ by
    have hfac : Tendsto (fun n : ℕ ↦ (1 : ℝ) - 1 / ((n : ℝ) + 1)) atTop (𝓝 ((1 : ℝ) - 0)) :=
      tendsto_const_nhds.sub tendsto_one_div_add_atTop_nhds_zero_nat
    simpa [B] using hfac.mul_const (F t)
  have hB : ∀ n, Monotone (B n) := fun n s t hst ↦ by
    have hle : 1 / ((n : ℝ) + 1) ≤ 1 :=
      div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by positivity)
    have hF : F s ≤ F t := by
      dsimp only [F]; split_ifs with hs ht
      · exact le_rfl
      · exact (ht (hs.trans hst)).elim
      · exact zero_le_one
      · exact le_rfl
    exact mul_le_mul_of_nonneg_left hF (by linarith)
  have hnc : ¬ ContinuousAt F ⟨1 / 2, by norm_num, by norm_num⟩ := fun hc ↦ by
    have hFhalf : (1 / 2 : ℝ) < F ⟨1 / 2, by norm_num, by norm_num⟩ := by
      change (1 / 2 : ℝ) < if (1 / 2 : ℝ) ≤ 1 / 2 then 1 else 0; norm_num
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp (hc.preimage_mem_nhds (Ioi_mem_nhds hFhalf))
    let r := min (δ / 2) (1 / 4 : ℝ)
    have hr : 0 < r := lt_min (half_pos hδ) (by norm_num)
    let x : Set.Icc (0 : ℝ) 1 := ⟨1 / 2 - r, by linarith [min_le_right (δ / 2) (1 / 4 : ℝ)],
      by linarith⟩
    have hgt : (1 / 2 : ℝ) < F x := hball (by
      rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq,
        show (1 / 2 : ℝ) - r - 1 / 2 = -r by ring, abs_neg, abs_of_pos hr]
      exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ))
    have hval : F x = 0 := ite_eq_right_iff.mpr fun (h : (1 / 2 : ℝ) ≤ 1 / 2 - r) ↦ by linarith
    linarith
  exact ⟨hnt, F, B, hB, hconv 0, hconv 1, ⟨Set.univ, dense_univ, fun t _ ↦ hconv t⟩,
    fun t _ ↦ hconv t, ⟨⟨1 / 2, by norm_num, by norm_num⟩, hnc⟩⟩

end Witnesses

end PaperLib.MeasureTheory
