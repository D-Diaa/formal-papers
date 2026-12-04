/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Probability.SingularSPDE.SheWalshCalculus.Calculus

import PaperLib.Probability.SingularSPDE.SheMildWellPosedness.HeatVolterra
import PaperLib.Probability.SingularSPDE.SheWalshCalculus.Realization

/-!
# Pathwise Mild Uniqueness for the Whole-Line 1D Multiplicative SHE

Proves pathwise uniqueness (`Z₁ =ᵐ[μ] Z₂`) for mild Itô–Walsh solutions of the 1D whole-line
multiplicative stochastic heat equation $\partial_t Z = \frac{\alpha}{2}\partial_{xx} Z +
\lambda Z\,\xi$ with both continuous sub-exponential initial data on $[0, T]$ and narrow-wedge
($\delta_0$) initial data on $(0, T]$, using the Itô–Walsh $L^2$-isometry, countable rational
Fatou reduction, and Beta–Gamma Volterra iteration from `HeatVolterra`.

## Main declarations

* `ProbabilityTheory.SheCore.mildShe_ae_eq_of_isWholeLineMildSheSolution`:
  pathwise uniqueness for `IsWholeLineMildSheSolution` on $[0, T] \times \mathbb{R}$.
* `ProbabilityTheory.SheCore.narrowWedge_ae_eq_of_isNarrowWedgeMildSheSolution`:
  pathwise uniqueness for `IsNarrowWedgeMildSheSolution` on $(0, T] \times \mathbb{R}$.
* `ProbabilityTheory.SheCore.exists_mildShe_ae_eq_nontrivial`: proved under standard Lean axioms,
  `[Nontrivial]` non-vacuity witness exercising both uniqueness theorems.
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace ProbabilityTheory.SheCore

section PrivateHelpers

private lemma sq_sub_le_two_mul_add_sq (u v : ℝ) : (u - v) ^ 2 ≤ 2 * (u ^ 2 + v ^ 2) := by
  nlinarith [sq_nonneg (u + v)]

private lemma measurable_lineHeatKernel (α x : ℝ) :
    Measurable (fun s : ℝ ↦ lineHeatKernel α s x) := by
  by_cases hα : 0 < α
  · have hcongr : (fun s : ℝ ↦ lineHeatKernel α s x) =
        fun s ↦ if s ∈ Ioi (0 : ℝ) then
          (2 * Real.pi * α * s) ^ (-(1 / 2 : ℝ)) * Real.exp (-(x ^ 2) / (2 * α * s))
        else 0 := funext fun s ↦ by
      by_cases hs : 0 < s
      · simp [lineHeatKernel_of_pos hα hs, hs]
      · simp [lineHeatKernel_of_time_nonpos (not_lt.mp hs), hs]
    rw [hcongr]
    exact Measurable.ite measurableSet_Ioi (by fun_prop) measurable_const
  · simp [lineHeatKernel_of_alpha_nonpos (not_lt.mp hα)]

private lemma continuous_lineHeatKernel_space {α t : ℝ} (hα : 0 < α) (ht : 0 < t) :
    Continuous (fun y : ℝ ↦ lineHeatKernel α t y) := by
  have hcongr : (fun y : ℝ ↦ lineHeatKernel α t y) =
      fun y ↦ (2 * Real.pi * α * t) ^ (-(1 / 2 : ℝ)) * Real.exp (-(y ^ 2) / (2 * α * t)) :=
    funext (lineHeatKernel_of_pos hα ht)
  rw [hcongr]
  fun_prop

private lemma measurable_Ioc_eval {Ω : Type*} [MeasurableSpace Ω] {T : ℝ}
    {Z : Ω → C(Ioc (0 : ℝ) T, C(ℝ, ℝ))} (hZm : Measurable Z) (y : ℝ) :
    Measurable (fun p : ℝ × Ω ↦ if hp : p.1 ∈ Ioc (0 : ℝ) T then Z p.2 ⟨p.1, hp⟩ y else 0) := by
  let S : Set (ℝ × Ω) := {p | p.1 ∈ Ioc (0 : ℝ) T}
  have hS : MeasurableSet S := measurableSet_Ioc.preimage measurable_fst
  let Φ : C(Ioc (0 : ℝ) T, C(ℝ, ℝ)) × Ioc (0 : ℝ) T → ℝ := fun q ↦ q.1 q.2 y
  have hΦ_cont : Continuous Φ := (continuous_eval_const y).comp continuous_eval
  let ψ : S → C(Ioc (0 : ℝ) T, C(ℝ, ℝ)) × Ioc (0 : ℝ) T := fun p ↦ (Z p.1.2, ⟨p.1.1, p.2⟩)
  have hcoe : Measurable (fun p : S ↦ (p : ℝ × Ω)) := measurable_subtype_coe
  have hψ : Measurable ψ :=
    (hZm.comp (measurable_snd.comp hcoe)).prodMk ((measurable_fst.comp hcoe).subtype_mk)
  exact Measurable.dite (hΦ_cont.measurable.comp hψ) measurable_const hS

private lemma measurable_integral_sq_diff_Ioc {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {T : ℝ} {Z₁ Z₂ : Ω → C(Ioc (0 : ℝ) T, C(ℝ, ℝ))}
    (hZ₁m : Measurable Z₁) (hZ₂m : Measurable Z₂) (y : ℝ) :
    Measurable (fun s : ℝ ↦
      if hs : s ∈ Ioc (0 : ℝ) T then ∫ ω, (Z₁ ω ⟨s, hs⟩ y - Z₂ ω ⟨s, hs⟩ y) ^ 2 ∂μ else 0) := by
  let F : ℝ × Ω → ℝ := fun p ↦
    ((if hp : p.1 ∈ Ioc (0 : ℝ) T then Z₁ p.2 ⟨p.1, hp⟩ y else 0) -
      (if hp : p.1 ∈ Ioc (0 : ℝ) T then Z₂ p.2 ⟨p.1, hp⟩ y else 0)) ^ 2
  have hF_meas : Measurable F :=
    ((measurable_Ioc_eval hZ₁m y).sub (measurable_Ioc_eval hZ₂m y)).pow_const 2
  have hint_meas : Measurable (fun s : ℝ ↦ ∫ ω, F (s, ω) ∂μ) :=
    hF_meas.stronglyMeasurable.integral_prod_right'.measurable
  have hcongr : (fun s : ℝ ↦
      if hs : s ∈ Ioc (0 : ℝ) T then ∫ ω, (Z₁ ω ⟨s, hs⟩ y - Z₂ ω ⟨s, hs⟩ y) ^ 2 ∂μ else 0) =
      fun s ↦ ∫ ω, F (s, ω) ∂μ := funext fun s ↦ by
    by_cases hs : s ∈ Ioc (0 : ℝ) T
    · simp only [F, hs, ↓reduceDIte]
    · simp only [F, hs, ↓reduceDIte, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow, integral_zero]
  rwa [hcongr]

private lemma fatou_rat_le_iSup {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {T : ℝ} {Z₁ Z₂ : Ω → C(Ioc (0 : ℝ) T, C(ℝ, ℝ))}
    (hZ₁m : Measurable Z₁) (hZ₂m : Measurable Z₂)
    (hmem : ∀ (t : Ioc (0 : ℝ) T) (x : ℝ), MemLp (fun ω ↦ Z₁ ω t x - Z₂ ω t x) 2 μ)
    {s : Ioc (0 : ℝ) T} {w : ℝ → ℝ} (hw_cont : Continuous w) (hw_pos : ∀ y, 0 < w y)
    {M : ℝ} (hM : ∀ y : ℝ, (∫ ω, (Z₁ ω s y - Z₂ ω s y) ^ 2 ∂μ) * w y ≤ M) (y : ℝ) :
    (∫ ω, (Z₁ ω s y - Z₂ ω s y) ^ 2 ∂μ) * w y ≤
      ⨆ q : ℚ, (∫ ω, (Z₁ ω s q - Z₂ ω s q) ^ 2 ∂μ) * w q := by
  have hy_mem : y ∈ closure (range ((↑) : ℚ → ℝ)) := by
    rw [Rat.denseRange_cast.closure_range]; exact mem_univ y
  obtain ⟨u, hu_mem, hu_tend⟩ := mem_closure_iff_seq_limit.mp hy_mem
  classical
  let q : ℕ → ℚ := fun n ↦ Classical.choose (hu_mem n)
  have hq_eq : ∀ n, (q n : ℝ) = u n := fun n ↦ Classical.choose_spec (hu_mem n)
  have hq_tend : Tendsto (fun n ↦ (q n : ℝ)) atTop (𝓝 y) := by
    simpa only [hq_eq] using hu_tend
  let L : ℝ := ⨆ q₀ : ℚ, (∫ ω, (Z₁ ω s q₀ - Z₂ ω s q₀) ^ 2 ∂μ) * w q₀
  have hbdd : BddAbove (range fun q₀ : ℚ ↦ (∫ ω, (Z₁ ω s q₀ - Z₂ ω s q₀) ^ 2 ∂μ) * w q₀) :=
    ⟨M, forall_mem_range.mpr fun q₀ ↦ hM q₀⟩
  have hL_nn : 0 ≤ L :=
    (mul_nonneg (integral_nonneg fun _ ↦ sq_nonneg _) (hw_pos (0 : ℚ)).le).trans
      (le_ciSup hbdd (0 : ℚ))
  have hle_rat : ∀ n : ℕ, ∫ ω, (Z₁ ω s (q n) - Z₂ ω s (q n)) ^ 2 ∂μ ≤ L / w (q n) :=
    fun n ↦ (le_div_iff₀ (hw_pos _)).mpr (le_ciSup hbdd (q n))
  let f : ℕ → Ω → ℝ≥0∞ := fun n ω ↦ ENNReal.ofReal ((Z₁ ω s (q n) - Z₂ ω s (q n)) ^ 2)
  have hf_meas : ∀ n, Measurable (f n) := fun n ↦ by
    have hz1 : Measurable (fun ω ↦ Z₁ ω s (q n)) :=
      ((continuous_eval_const (q n : ℝ)).comp (continuous_eval_const s)).measurable.comp hZ₁m
    have hz2 : Measurable (fun ω ↦ Z₂ ω s (q n)) :=
      ((continuous_eval_const (q n : ℝ)).comp (continuous_eval_const s)).measurable.comp hZ₂m
    exact ((hz1.sub hz2).pow_const 2).ennreal_ofReal
  have hliminf_eq : ∀ ω : Ω,
      ENNReal.ofReal ((Z₁ ω s y - Z₂ ω s y) ^ 2) = Filter.liminf (fun n ↦ f n ω) atTop := by
    intro ω
    have ht1 : Tendsto (fun n ↦ Z₁ ω s (q n)) atTop (𝓝 (Z₁ ω s y)) :=
      ((Z₁ ω s).continuous.continuousAt.tendsto).comp hq_tend
    have ht2 : Tendsto (fun n ↦ Z₂ ω s (q n)) atTop (𝓝 (Z₂ ω s y)) :=
      ((Z₂ ω s).continuous.continuousAt.tendsto).comp hq_tend
    have htsq : Tendsto (fun n ↦ (Z₁ ω s (q n) - Z₂ ω s (q n)) ^ 2) atTop
        (𝓝 ((Z₁ ω s y - Z₂ ω s y) ^ 2)) :=
      (ht1.sub ht2).pow 2
    exact ((ENNReal.continuous_ofReal.continuousAt.tendsto).comp htsq).liminf_eq.symm
  have hfatou : ∫⁻ ω, ENNReal.ofReal ((Z₁ ω s y - Z₂ ω s y) ^ 2) ∂μ ≤
      Filter.liminf (fun n ↦ ∫⁻ ω, f n ω ∂μ) atTop := by
    simp_rw [hliminf_eq]
    exact MeasureTheory.lintegral_liminf_le hf_meas
  have h_lhs : ∫⁻ ω, ENNReal.ofReal ((Z₁ ω s y - Z₂ ω s y) ^ 2) ∂μ =
      ENNReal.ofReal (∫ ω, (Z₁ ω s y - Z₂ ω s y) ^ 2 ∂μ) :=
    (ofReal_integral_eq_lintegral_ofReal (hmem s y).integrable_sq
      (ae_of_all _ fun _ ↦ sq_nonneg _)).symm
  have h_rhs_le : ∀ n : ℕ, ∫⁻ ω, f n ω ∂μ ≤ ENNReal.ofReal (L / w (q n)) := fun n ↦ by
    rw [← ofReal_integral_eq_lintegral_ofReal (hmem s (q n)).integrable_sq
      (ae_of_all _ fun _ ↦ sq_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (hle_rat n)
  have h_bound_tend : Tendsto (fun n ↦ ENNReal.ofReal (L / w (q n))) atTop
      (𝓝 (ENNReal.ofReal (L / w y))) := by
    refine (ENNReal.continuous_ofReal.continuousAt.tendsto).comp ?_
    exact tendsto_const_nhds.div (hw_cont.continuousAt.tendsto.comp hq_tend) (hw_pos y).ne'
  have h_liminf_le : Filter.liminf (fun n ↦ ∫⁻ ω, f n ω ∂μ) atTop ≤
      ENNReal.ofReal (L / w y) := by
    calc Filter.liminf (fun n ↦ ∫⁻ ω, f n ω ∂μ) atTop
        ≤ Filter.liminf (fun n ↦ ENNReal.ofReal (L / w (q n))) atTop :=
          Filter.liminf_le_liminf (Eventually.of_forall h_rhs_le)
      _ = ENNReal.ofReal (L / w y) := h_bound_tend.liminf_eq
  have h_enn : ENNReal.ofReal (∫ ω, (Z₁ ω s y - Z₂ ω s y) ^ 2 ∂μ) ≤
      ENNReal.ofReal (L / w y) := h_lhs ▸ hfatou.trans h_liminf_le
  have h_real : ∫ ω, (Z₁ ω s y - Z₂ ω s y) ^ 2 ∂μ ≤ L / w y :=
    (ENNReal.ofReal_le_ofReal_iff (div_nonneg hL_nn (hw_pos y).le)).mp h_enn
  exact (le_div_iff₀ (hw_pos y)).mp h_real

private lemma ae_eq_of_integral_sq_diff_eq_zero {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {T : ℝ} {Z₁ Z₂ : Ω → C(Ioc (0 : ℝ) T, C(ℝ, ℝ))}
    (hmem : ∀ (t : Ioc (0 : ℝ) T) (x : ℝ), MemLp (fun ω ↦ Z₁ ω t x - Z₂ ω t x) 2 μ)
    (hzero : ∀ (t : Ioc (0 : ℝ) T) (x : ℝ), ∫ ω, (Z₁ ω t x - Z₂ ω t x) ^ 2 ∂μ = 0) :
    Z₁ =ᵐ[μ] Z₂ := by
  obtain ⟨St, hSt_count, hSt_dense⟩ := TopologicalSpace.exists_countable_dense (Ioc (0 : ℝ) T)
  obtain ⟨Sx, hSx_count, hSx_dense⟩ := TopologicalSpace.exists_countable_dense ℝ
  have : Countable St := hSt_count.to_subtype
  have : Countable Sx := hSx_count.to_subtype
  have hpt : ∀ (t : St) (x : Sx), ∀ᵐ ω ∂μ, (Z₁ ω t.1 x.1 - Z₂ ω t.1 x.1) ^ 2 = 0 := fun t x ↦
    (integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _)
      (hmem t.1 x.1).integrable_sq).mp (hzero t.1 x.1)
  have hae : ∀ᵐ ω ∂μ, ∀ (t : St) (x : Sx), (Z₁ ω t.1 x.1 - Z₂ ω t.1 x.1) ^ 2 = 0 :=
    ae_all_iff.mpr fun t ↦ ae_all_iff.mpr fun x ↦ hpt t x
  filter_upwards [hae] with ω hω
  have huncurry : ⇑(Z₁ ω).uncurry = ⇑(Z₂ ω).uncurry := by
    refine Continuous.ext_on (hSt_dense.prod hSx_dense) (Z₁ ω).uncurry.continuous
      (Z₂ ω).uncurry.continuous fun p hp ↦ ?_
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp (hω ⟨p.1, hp.1⟩ ⟨p.2, hp.2⟩))
  ext t x
  exact congrFun huncurry (t, x)

private lemma sqrt_div_sub_mul_eq {t s : ℝ} (ht : 0 < t) (hs : 0 < s) (hst : s < t) :
    Real.sqrt (t / ((t - s) * s)) =
      Real.sqrt t * ((t - s) ^ (-(1 / 2 : ℝ)) * s ^ (-(1 / 2 : ℝ))) := by
  have hts : 0 < t - s := sub_pos.mpr hst
  rw [Real.sqrt_div ht.le, Real.sqrt_mul hts.le, Real.rpow_neg hts.le, Real.rpow_neg hs.le,
    ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow, div_eq_mul_inv, mul_inv]

private lemma integrableOn_rpow_neg_half {t : ℝ} (ht : 0 < t) :
    IntegrableOn (fun s : ℝ ↦ (t - s) ^ (-(1 / 2 : ℝ))) (Ioc 0 t) := by
  have h := integrableOn_beta_volterra ht (by norm_num : -(1 / 2 : ℝ) < 1 / 2)
  refine h.congr_fun (fun s _ ↦ ?_) measurableSet_Ioc
  simp

private lemma integrableOn_rpow_neg_half_mul_neg_half {t : ℝ} (ht : 0 < t) :
    IntegrableOn (fun s : ℝ ↦ (t - s) ^ (-(1 / 2 : ℝ)) * s ^ (-(1 / 2 : ℝ))) (Ioc 0 t) := by
  simpa using integrableOn_beta_volterra ht (by norm_num : -(1 / 2 : ℝ) < 0)

private lemma rpow_div_two_le_sqrt_pow {t T : ℝ} (ht0 : 0 ≤ t) (htT : t ≤ T) (k : ℕ) :
    t ^ ((k : ℝ) / 2) ≤ (Real.sqrt T) ^ k := by
  have hT : 0 ≤ T := ht0.trans htT
  have h1 : t ^ ((k : ℝ) / 2) ≤ T ^ ((k : ℝ) / 2) := Real.rpow_le_rpow ht0 htT (by positivity)
  have h2 : (Real.sqrt T) ^ k = T ^ ((k : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hT]
    congr 1; ring
  exact h1.trans_eq h2.symm

private lemma mildShe_volterra_pt {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {μ : Measure Ω} {ℱ : Filtration ℝ mΩ} {T α lam : ℝ} (hα : 0 < α)
    {W : (ℝ × ℝ → ℝ) → Ω → ℝ} {J : (ℝ × ℝ → Ω → ℝ) → Ω → ℝ}
    (hJ : IsLineWalshIntegralFor μ ℱ T W J)
    {z₀ : C(ℝ, ℝ)} {Z₁ Z₂ : Ω → C(Icc (0 : ℝ) T, C(ℝ, ℝ))}
    (hZ₁ : IsWholeLineMildSheSolution μ ℱ T J α lam z₀ Z₁)
    (hZ₂ : IsWholeLineMildSheSolution μ ℱ T J α lam z₀ Z₂)
    {a : ℝ} (ha : 0 ≤ a) {f : ℝ → ℝ}
    (hf_nn : ∀ s ∈ Ioc (0 : ℝ) T, 0 ≤ f s)
    (hf_int : ∀ t ∈ Ioc (0 : ℝ) T, IntegrableOn (fun s ↦ (t - s) ^ (-(1 / 2 : ℝ)) * f s) (Ioc 0 t))
    (hfatou : ∀ {s : ℝ} (hs : s ∈ Ioc (0 : ℝ) T) (y : ℝ),
      ∫ ω, (Z₁ ω ⟨s, ⟨hs.1.le, hs.2⟩⟩ y - Z₂ ω ⟨s, ⟨hs.1.le, hs.2⟩⟩ y) ^ 2 ∂μ ≤
        f s * Real.exp (a * |y|))
    {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) T) (x : ℝ) :
    ∫ ω, (Z₁ ω ⟨t, ⟨ht.1.le, ht.2⟩⟩ x - Z₂ ω ⟨t, ⟨ht.1.le, ht.2⟩⟩ x) ^ 2 ∂μ ≤
      (lam ^ 2 * 2 * (4 * Real.pi * α) ^ (-(1 / 2 : ℝ)) * Real.exp (α * a ^ 2 * T / 4)) *
        Real.exp (a * |x|) * ∫ s in Ioc 0 t, (t - s) ^ (-(1 / 2 : ℝ)) * f s := by
  let t' : Icc (0 : ℝ) T := ⟨t, ⟨ht.1.le, ht.2⟩⟩
  let C₀ : ℝ := lam ^ 2 * 2 * (4 * Real.pi * α) ^ (-(1 / 2 : ℝ)) * Real.exp (α * a ^ 2 * T / 4)
  obtain ⟨hP₁, hmild₁⟩ := hZ₁.mild_eq t' ht.1 x
  obtain ⟨hP₂, hmild₂⟩ := hZ₂.mild_eq t' ht.1 x
  let H₁ := lineSheMildIntegrand α lam Z₁ t' x
  let H₂ := lineSheMildIntegrand α lam Z₂ t' x
  let Hdiff := H₁ - H₂
  have hHdiff : IsLinePredictableWalshIntegrand μ ℱ T Hdiff :=
    isLinePredictableWalshIntegrand_sub hP₁ hP₂
  have hae_J : (fun ω ↦ Z₁ ω t' x - Z₂ ω t' x) =ᵐ[μ] J Hdiff := by
    filter_upwards [hmild₁, hmild₂, IsLineWalshIntegralFor.map_sub hJ hP₁ hP₂]
      with ω h1 h2 hsub
    rw [h1, h2]
    have hj : J Hdiff ω = J H₁ ω - J H₂ ω := hsub
    linarith
  have hisom : ∫ ω, (Z₁ ω t' x - Z₂ ω t' x) ^ 2 ∂μ =
      ∫ s in Ioi (0 : ℝ), ∫ y, ∫ ω, (Hdiff (s, y) ω) ^ 2 ∂μ := by
    rw [integral_congr_ae (hae_J.mono fun ω hω ↦ show
        (Z₁ ω t' x - Z₂ ω t' x) ^ 2 = (J Hdiff ω) ^ 2 from by
          dsimp only at hω; rw [hω]),
      IsLineWalshIntegralFor.isometry_iterated hJ hHdiff]
  have hsplit : ∫ s in Ioi (0 : ℝ), ∫ y, ∫ ω, (Hdiff (s, y) ω) ^ 2 ∂μ =
      ∫ s in Ioc (0 : ℝ) t, ∫ y, ∫ ω, (Hdiff (s, y) ω) ^ 2 ∂μ := by
    rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioc]
    congr 1; ext s
    by_cases hs : s ∈ Ioc (0 : ℝ) t
    · simp [hs, hs.1]
    · by_cases hs0 : s ∈ Ioi (0 : ℝ)
      · have hnot : ¬ (0 < s ∧ s ≤ t'.1) := fun h ↦ hs ⟨h.1, h.2⟩
        have h0 : ∀ y ω, Hdiff (s, y) ω = 0 := fun y ω ↦ by
          simp [Hdiff, H₁, H₂, lineSheMildIntegrand_def, hnot]
        simp [hs, hs0, h0]
      · simp [hs, hs0]
  rw [hisom, hsplit]
  have houter : ∫ s in Ioc (0 : ℝ) t, ∫ y, ∫ ω, (Hdiff (s, y) ω) ^ 2 ∂μ ≤
      ∫ s in Ioc (0 : ℝ) t, (C₀ * Real.exp (a * |x|)) * ((t - s) ^ (-(1 / 2 : ℝ)) * f s) := by
    refine integral_mono_of_nonneg
      (ae_of_all _ fun s ↦ integral_nonneg fun y ↦ integral_nonneg fun _ ↦ sq_nonneg _)
      ((hf_int t ht).const_mul (C₀ * Real.exp (a * |x|))) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc,
      ae_restrict_of_ae (compl_mem_ae_iff.mpr (measure_singleton t))] with s hs hne
    have hst : s < t := lt_of_le_of_ne hs.2 hne
    have hsT : s ∈ Ioc (0 : ℝ) T := ⟨hs.1, hs.2.trans ht.2⟩
    have hts : 0 < t - s := sub_pos.mpr hst
    have hinner_eq : ∀ y : ℝ, ∫ ω, (Hdiff (s, y) ω) ^ 2 ∂μ =
        lam ^ 2 * lineHeatKernel α (t - s) (x - y) ^ 2 *
          ∫ ω, (Z₁ ω ⟨s, ⟨hsT.1.le, hsT.2⟩⟩ y - Z₂ ω ⟨s, ⟨hsT.1.le, hsT.2⟩⟩ y) ^ 2 ∂μ :=
      fun y ↦ by
        have hfn : (fun ω ↦ (Hdiff (s, y) ω) ^ 2) = fun ω ↦
            (lam ^ 2 * lineHeatKernel α (t - s) (x - y) ^ 2) *
              (Z₁ ω ⟨s, ⟨hsT.1.le, hsT.2⟩⟩ y - Z₂ ω ⟨s, ⟨hsT.1.le, hsT.2⟩⟩ y) ^ 2 :=
          funext fun ω ↦ by
            change (H₁ (s, y) ω - H₂ (s, y) ω) ^ 2 = _
            simp only [H₁, H₂, lineSheMildIntegrand_of_mem α lam _ t' x (sz := (s, y)) ⟨hs.1, hs.2⟩]
            ring
        rw [hfn, MeasureTheory.integral_const_mul]
    have hinner_bound : ∫ y, ∫ ω, (Hdiff (s, y) ω) ^ 2 ∂μ ≤
        ∫ y, (lam ^ 2 * f s) * (lineHeatKernel α (t - s) (x - y) ^ 2 * Real.exp (a * |y|)) := by
      refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
        ((integrable_lineHeatKernel_sq_mul_exp_abs hα hts a x).const_mul _)
        (ae_of_all _ fun y ↦ ?_)
      dsimp only
      rw [hinner_eq y]
      have hkn : 0 ≤ lam ^ 2 * lineHeatKernel α (t - s) (x - y) ^ 2 := by positivity
      exact (mul_le_mul_of_nonneg_left (hfatou hsT y) hkn).trans_eq (by ring)
    rw [MeasureTheory.integral_const_mul] at hinner_bound
    have hkbound := integral_lineHeatKernel_sq_mul_exp_abs_le hα hts ha x
    have hts_le_T : t - s ≤ T := by linarith [hs.1, ht.2]
    have hexp_le : Real.exp (a * |x| + α * a ^ 2 * (t - s) / 4) ≤
        Real.exp (a * |x| + α * a ^ 2 * T / 4) :=
      Real.exp_le_exp.mpr (add_le_add le_rfl (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hts_le_T (by positivity)) (by norm_num)))
    have hrpow : (4 * Real.pi * α * (t - s)) ^ (-(1 / 2 : ℝ)) =
        (4 * Real.pi * α) ^ (-(1 / 2 : ℝ)) * (t - s) ^ (-(1 / 2 : ℝ)) :=
      Real.mul_rpow (by positivity) hts.le
    calc ∫ y, ∫ ω, (Hdiff (s, y) ω) ^ 2 ∂μ
        ≤ (lam ^ 2 * f s) * (2 * (4 * Real.pi * α * (t - s)) ^ (-(1 / 2 : ℝ)) *
            Real.exp (a * |x| + α * a ^ 2 * (t - s) / 4)) :=
          hinner_bound.trans (mul_le_mul_of_nonneg_left hkbound
            (mul_nonneg (sq_nonneg lam) (hf_nn s hsT)))
      _ ≤ (lam ^ 2 * f s) * (2 * ((4 * Real.pi * α) ^ (-(1 / 2 : ℝ)) *
            (t - s) ^ (-(1 / 2 : ℝ))) * Real.exp (a * |x| + α * a ^ 2 * T / 4)) := by
          rw [hrpow]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hexp_le (by positivity))
            (mul_nonneg (sq_nonneg lam) (hf_nn s hsT))
      _ = (C₀ * Real.exp (a * |x|)) * ((t - s) ^ (-(1 / 2 : ℝ)) * f s) := by
          rw [Real.exp_add]; dsimp only [C₀]; ring
  rw [MeasureTheory.integral_const_mul] at houter
  exact houter

private lemma mildShe_ae_eq_of_pos {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {μ : Measure Ω} {ℱ : Filtration ℝ mΩ} {T α lam : ℝ} (hα : 0 < α) (hT : 0 < T)
    {W : (ℝ × ℝ → ℝ) → Ω → ℝ} {J : (ℝ × ℝ → Ω → ℝ) → Ω → ℝ}
    (hJ : IsLineWalshIntegralFor μ ℱ T W J)
    {z₀ : C(ℝ, ℝ)} {Z₁ Z₂ : Ω → C(Icc (0 : ℝ) T, C(ℝ, ℝ))}
    (hZ₁ : IsWholeLineMildSheSolution μ ℱ T J α lam z₀ Z₁)
    (hZ₂ : IsWholeLineMildSheSolution μ ℱ T J α lam z₀ Z₂) :
    Z₁ =ᵐ[μ] Z₂ := by
  have : IsProbabilityMeasure μ := hJ.whiteNoise.isProbabilityMeasure
  obtain ⟨C₁, hC₁, a₁, ha₁, hg₁⟩ := hZ₁.growth
  obtain ⟨C₂, hC₂, a₂, ha₂, hg₂⟩ := hZ₂.growth
  let C : ℝ := 2 * (C₁ + C₂)
  let a : ℝ := max a₁ a₂
  have hC : 0 ≤ C := by positivity
  have ha : 0 ≤ a := le_max_of_le_left ha₁
  let Z₁' : Ω → C(Ioc (0 : ℝ) T, C(ℝ, ℝ)) := fun ω ↦ restrictContinuousToPos T (Z₁ ω)
  let Z₂' : Ω → C(Ioc (0 : ℝ) T, C(ℝ, ℝ)) := fun ω ↦ restrictContinuousToPos T (Z₂ ω)
  have hZ₁'m : Measurable Z₁' := (measurable_restrictContinuousToPos T).comp hZ₁.measurable
  have hZ₂'m : Measurable Z₂' := (measurable_restrictContinuousToPos T).comp hZ₂.measurable
  have hmem' : ∀ (t : Ioc (0 : ℝ) T) (x : ℝ), MemLp (fun ω ↦ Z₁' ω t x - Z₂' ω t x) 2 μ :=
    fun t x ↦ (hg₁ ⟨t.1, ⟨t.2.1.le, t.2.2⟩⟩ x).1.sub (hg₂ ⟨t.1, ⟨t.2.1.le, t.2.2⟩⟩ x).1
  have hbound' : ∀ (t : Ioc (0 : ℝ) T) (x : ℝ),
      ∫ ω, (Z₁' ω t x - Z₂' ω t x) ^ 2 ∂μ ≤ C * Real.exp (a * |x|) := fun t x ↦ by
    let t' : Icc (0 : ℝ) T := ⟨t.1, ⟨t.2.1.le, t.2.2⟩⟩
    have hi1 := (hg₁ t' x).1.integrable_sq
    have hi2 := (hg₂ t' x).1.integrable_sq
    have hmono : ∫ ω, (Z₁' ω t x - Z₂' ω t x) ^ 2 ∂μ ≤
        ∫ ω, 2 * (Z₁ ω t' x ^ 2 + Z₂ ω t' x ^ 2) ∂μ :=
      integral_mono (hmem' t x).integrable_sq ((hi1.add hi2).const_mul 2)
        fun ω ↦ sq_sub_le_two_mul_add_sq _ _
    rw [integral_const_mul, integral_add hi1 hi2] at hmono
    have he1 : Real.exp (a₁ * |x|) ≤ Real.exp (a * |x|) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_max_left a₁ a₂) (abs_nonneg x))
    have he2 : Real.exp (a₂ * |x|) ≤ Real.exp (a * |x|) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_max_right a₁ a₂) (abs_nonneg x))
    have hb1 : ∫ ω, Z₁ ω t' x ^ 2 ∂μ ≤ C₁ * Real.exp (a * |x|) :=
      (hg₁ t' x).2.trans (mul_le_mul_of_nonneg_left he1 hC₁)
    have hb2 : ∫ ω, Z₂ ω t' x ^ 2 ∂μ ≤ C₂ * Real.exp (a * |x|) :=
      (hg₂ t' x).2.trans (mul_le_mul_of_nonneg_left he2 hC₂)
    calc ∫ ω, (Z₁' ω t x - Z₂' ω t x) ^ 2 ∂μ
        ≤ 2 * (∫ ω, Z₁ ω t' x ^ 2 ∂μ + ∫ ω, Z₂ ω t' x ^ 2 ∂μ) := hmono
      _ ≤ 2 * (C₁ * Real.exp (a * |x|) + C₂ * Real.exp (a * |x|)) := by linarith
      _ = C * Real.exp (a * |x|) := by dsimp [C]; ring
  let f : ℝ → ℝ := fun s ↦ ⨆ q : ℚ,
    (if hs : s ∈ Ioc (0 : ℝ) T then ∫ ω, (Z₁' ω ⟨s, hs⟩ q - Z₂' ω ⟨s, hs⟩ q) ^ 2 ∂μ else 0) *
      Real.exp (-(a * |(q : ℝ)|))
  have hf_meas : Measurable f :=
    Measurable.iSup fun q ↦ (measurable_integral_sq_diff_Ioc hZ₁'m hZ₂'m q).mul_const _
  have hf_eq : ∀ {s : ℝ} (hs : s ∈ Ioc (0 : ℝ) T),
      f s = ⨆ q : ℚ, (∫ ω, (Z₁' ω ⟨s, hs⟩ q - Z₂' ω ⟨s, hs⟩ q) ^ 2 ∂μ) *
        Real.exp (-(a * |(q : ℝ)|)) := fun hs ↦ by simp only [f, hs, ↓reduceDIte]
  have hf_bounds : ∀ s ∈ Ioc (0 : ℝ) T, 0 ≤ f s ∧ f s ≤ C := fun s hs ↦ by
    rw [hf_eq hs]
    have hq_le : ∀ q : ℚ,
        (∫ ω, (Z₁' ω ⟨s, hs⟩ q - Z₂' ω ⟨s, hs⟩ q) ^ 2 ∂μ) *
          Real.exp (-(a * |(q : ℝ)|)) ≤ C := fun q ↦ by
      have hmul := mul_le_mul_of_nonneg_right (hbound' ⟨s, hs⟩ q)
        (Real.exp_pos (-(a * |(q : ℝ)|))).le
      simpa [mul_assoc, ← Real.exp_add] using hmul
    have hbdd : BddAbove (range fun q : ℚ ↦
        (∫ ω, (Z₁' ω ⟨s, hs⟩ q - Z₂' ω ⟨s, hs⟩ q) ^ 2 ∂μ) * Real.exp (-(a * |(q : ℝ)|))) :=
      ⟨C, forall_mem_range.mpr hq_le⟩
    refine ⟨(mul_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)
        (Real.exp_pos (-(a * |((0 : ℚ) : ℝ)|))).le).trans (le_ciSup hbdd 0), ciSup_le hq_le⟩
  have hf_int : ∀ t ∈ Ioc (0 : ℝ) T,
      IntegrableOn (fun s ↦ (t - s) ^ (-(1 / 2 : ℝ)) * f s) (Ioc 0 t) := fun t ht ↦ by
    refine ((integrableOn_rpow_neg_half ht.1).mul_const C).mono' ?_ ?_
    · exact (((measurable_const.sub measurable_id).pow_const _).mul
        hf_meas).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      have hsT : s ∈ Ioc (0 : ℝ) T := ⟨hs.1, hs.2.trans ht.2⟩
      have hnn : 0 ≤ (t - s) ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg (sub_nonneg.mpr hs.2) _
      rw [Real.norm_of_nonneg (mul_nonneg hnn (hf_bounds s hsT).1)]
      exact mul_le_mul_of_nonneg_left (hf_bounds s hsT).2 hnn
  have hfatou : ∀ {s : ℝ} (hs : s ∈ Ioc (0 : ℝ) T) (y : ℝ),
      ∫ ω, (Z₁' ω ⟨s, hs⟩ y - Z₂' ω ⟨s, hs⟩ y) ^ 2 ∂μ ≤ f s * Real.exp (a * |y|) := by
    intro s hs y
    have hw_cont : Continuous (fun z : ℝ ↦ Real.exp (-(a * |z|))) := by fun_prop
    have hfat := fatou_rat_le_iSup hZ₁'m hZ₂'m hmem' (s := ⟨s, hs⟩)
      hw_cont (fun _ ↦ Real.exp_pos _)
      (fun z ↦ by
        have hmul := mul_le_mul_of_nonneg_right (hbound' ⟨s, hs⟩ z)
          (Real.exp_pos (-(a * |z|))).le
        simpa [mul_assoc, ← Real.exp_add] using hmul) y
    rw [← hf_eq hs] at hfat
    have hmul := mul_le_mul_of_nonneg_right hfat (Real.exp_pos (a * |y|)).le
    simpa [mul_assoc, ← Real.exp_add] using hmul
  let C₀ : ℝ := lam ^ 2 * 2 * (4 * Real.pi * α) ^ (-(1 / 2 : ℝ)) * Real.exp (α * a ^ 2 * T / 4)
  have hC₀ : 0 ≤ C₀ := by positivity
  have hvol : ∀ t ∈ Ioc (0 : ℝ) T, f t ≤ C₀ * ∫ s in Ioc 0 t, (t - s) ^ (-(1 / 2 : ℝ)) * f s :=
    fun t ht ↦ by
      rw [hf_eq ht]
      refine ciSup_le fun q ↦ ?_
      have hpt := mildShe_volterra_pt hα hJ hZ₁ hZ₂ ha (fun s hs ↦ (hf_bounds s hs).1) hf_int
        (fun hs y ↦ hfatou hs y) ht q
      have hmul := mul_le_mul_of_nonneg_right hpt (Real.exp_pos (-(a * |(q : ℝ)|))).le
      refine hmul.trans_eq ?_
      rw [mul_right_comm, mul_assoc C₀, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
  have hiter := volterra_iter_subexp_bound hC₀ (fun t ht ↦ (hf_bounds t ht).2) hf_int hvol
  have hf_zero : ∀ t ∈ Ioc (0 : ℝ) T, f t = 0 := fun t ht ↦ by
    have htend : Tendsto (fun k : ℕ ↦
        C * ((C₀ * Real.sqrt Real.pi * Real.sqrt T) ^ k / Real.Gamma (1 + (k : ℝ) / 2)))
        atTop (𝓝 0) := by
      simpa only [mul_zero] using
        (tendsto_pow_div_gamma_one_add_half_zero (C₀ * Real.sqrt Real.pi * Real.sqrt T)
          (by positivity)).const_mul C
    have hle_seq : ∀ k : ℕ, f t ≤
        C * ((C₀ * Real.sqrt Real.pi * Real.sqrt T) ^ k / Real.Gamma (1 + (k : ℝ) / 2)) :=
      fun k ↦ by
        refine (hiter k t ht).trans ?_
        have hGpos : 0 < Real.Gamma (1 + (k : ℝ) / 2) := Real.Gamma_pos_of_pos (by positivity)
        have hmul_le : C * (C₀ * Real.sqrt Real.pi) ^ k * t ^ ((k : ℝ) / 2) ≤
            C * (C₀ * Real.sqrt Real.pi) ^ k * (Real.sqrt T) ^ k :=
          mul_le_mul_of_nonneg_left (rpow_div_two_le_sqrt_pow ht.1.le ht.2 k) (by positivity)
        refine (div_le_div_of_nonneg_right hmul_le hGpos.le).trans_eq ?_
        rw [mul_pow]; ring
    exact le_antisymm (le_of_tendsto_of_tendsto' tendsto_const_nhds htend hle_seq)
      (hf_bounds t ht).1
  have hsq_zero : ∀ (t : Ioc (0 : ℝ) T) (x : ℝ), ∫ ω, (Z₁' ω t x - Z₂' ω t x) ^ 2 ∂μ = 0 :=
    fun t x ↦ by
      have hle := hfatou t.2 x
      rw [hf_zero t.1 t.2, zero_mul] at hle
      exact le_antisymm hle (integral_nonneg fun _ ↦ sq_nonneg _)
  have hae' : Z₁' =ᵐ[μ] Z₂' := ae_eq_of_integral_sq_diff_eq_zero hmem' hsq_zero
  filter_upwards [hae'] with ω hω
  ext t x
  rcases eq_or_lt_of_le t.2.1 with ht0 | htpos
  · have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) T := ⟨le_rfl, hT.le⟩
    have ht_eq : t = ⟨0, h0⟩ := Subtype.ext ht0.symm
    rw [ht_eq, hZ₁.init h0, hZ₂.init h0]
  · have ht_mem : t.1 ∈ Ioc (0 : ℝ) T := ⟨htpos, t.2.2⟩
    have h1 := congrFun (congrArg DFunLike.coe (DFunLike.congr_fun hω ⟨t.1, ht_mem⟩)) x
    simpa only [Z₁', Z₂', restrictContinuousToPos_apply] using h1

private lemma narrowWedge_volterra_pt {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {μ : Measure Ω} {ℱ : Filtration ℝ mΩ} {T α lam : ℝ} (hα : 0 < α)
    {W : (ℝ × ℝ → ℝ) → Ω → ℝ} {J : (ℝ × ℝ → Ω → ℝ) → Ω → ℝ}
    (hJ : IsLineWalshIntegralFor μ ℱ T W J)
    {Z₁ Z₂ : Ω → C(Ioc (0 : ℝ) T, C(ℝ, ℝ))}
    (hZ₁ : IsNarrowWedgeMildSheSolution μ ℱ T J α lam Z₁)
    (hZ₂ : IsNarrowWedgeMildSheSolution μ ℱ T J α lam Z₂)
    {g : ℝ → ℝ}
    (hg_int : ∀ t ∈ Ioc (0 : ℝ) T, IntegrableOn (fun s ↦ Real.sqrt (t / ((t - s) * s)) * g s)
      (Ioc 0 t))
    (hfatou : ∀ {s : ℝ} (hs : s ∈ Ioc (0 : ℝ) T) (y : ℝ),
      ∫ ω, (Z₁ ω ⟨s, hs⟩ y - Z₂ ω ⟨s, hs⟩ y) ^ 2 ∂μ ≤ g s * lineHeatKernel α s y ^ 2)
    (t : Ioc (0 : ℝ) T) (x : ℝ) :
    ∫ ω, (Z₁ ω t x - Z₂ ω t x) ^ 2 ∂μ ≤
      (lam ^ 2 * (4 * Real.pi * α) ^ (-(1 / 2 : ℝ))) * lineHeatKernel α t.1 x ^ 2 *
        ∫ s in Ioc 0 t.1, Real.sqrt (t.1 / ((t.1 - s) * s)) * g s := by
  let C₀ : ℝ := lam ^ 2 * (4 * Real.pi * α) ^ (-(1 / 2 : ℝ))
  obtain ⟨hP₁, hmild₁⟩ := hZ₁.mild_eq t x
  obtain ⟨hP₂, hmild₂⟩ := hZ₂.mild_eq t x
  let H₁ := lineNarrowWedgeMildIntegrand α lam Z₁ t x
  let H₂ := lineNarrowWedgeMildIntegrand α lam Z₂ t x
  let Hdiff := H₁ - H₂
  have hHdiff : IsLinePredictableWalshIntegrand μ ℱ T Hdiff :=
    isLinePredictableWalshIntegrand_sub hP₁ hP₂
  have hae_J : (fun ω ↦ Z₁ ω t x - Z₂ ω t x) =ᵐ[μ] J Hdiff := by
    filter_upwards [hmild₁, hmild₂, IsLineWalshIntegralFor.map_sub hJ hP₁ hP₂]
      with ω h1 h2 hsub
    rw [h1, h2]
    have hj : J Hdiff ω = J H₁ ω - J H₂ ω := hsub
    linarith
  have hisom : ∫ ω, (Z₁ ω t x - Z₂ ω t x) ^ 2 ∂μ =
      ∫ s in Ioi (0 : ℝ), ∫ y, ∫ ω, (Hdiff (s, y) ω) ^ 2 ∂μ := by
    rw [integral_congr_ae (hae_J.mono fun ω hω ↦ show
        (Z₁ ω t x - Z₂ ω t x) ^ 2 = (J Hdiff ω) ^ 2 from by
          dsimp only at hω; rw [hω]),
      IsLineWalshIntegralFor.isometry_iterated hJ hHdiff]
  have hsplit : ∫ s in Ioi (0 : ℝ), ∫ y, ∫ ω, (Hdiff (s, y) ω) ^ 2 ∂μ =
      ∫ s in Ioc (0 : ℝ) t.1, ∫ y, ∫ ω, (Hdiff (s, y) ω) ^ 2 ∂μ := by
    rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioc]
    congr 1; ext s
    by_cases hs : s ∈ Ioc (0 : ℝ) t.1
    · simp [hs, hs.1]
    · by_cases hs0 : s ∈ Ioi (0 : ℝ)
      · have hnot : ¬ (0 < s ∧ s < t.1) := fun h ↦ hs ⟨h.1, h.2.le⟩
        have h0 : ∀ y ω, Hdiff (s, y) ω = 0 := fun y ω ↦ by
          simp [Hdiff, H₁, H₂, lineNarrowWedgeMildIntegrand_def, hnot]
        simp [hs, hs0, h0]
      · simp [hs, hs0]
  rw [hisom, hsplit]
  have houter : ∫ s in Ioc (0 : ℝ) t.1, ∫ y, ∫ ω, (Hdiff (s, y) ω) ^ 2 ∂μ ≤
      ∫ s in Ioc (0 : ℝ) t.1, (C₀ * lineHeatKernel α t.1 x ^ 2) *
        (Real.sqrt (t.1 / ((t.1 - s) * s)) * g s) := by
    refine integral_mono_of_nonneg
      (ae_of_all _ fun s ↦ integral_nonneg fun y ↦ integral_nonneg fun _ ↦ sq_nonneg _)
      ((hg_int t.1 t.2).const_mul (C₀ * lineHeatKernel α t.1 x ^ 2)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc,
      ae_restrict_of_ae (compl_mem_ae_iff.mpr (measure_singleton t.1))] with s hs hne
    have hst : s < t.1 := lt_of_le_of_ne hs.2 hne
    have hsT : s ∈ Ioc (0 : ℝ) T := ⟨hs.1, hs.2.trans t.2.2⟩
    have hinner_eq : ∀ y : ℝ, ∫ ω, (Hdiff (s, y) ω) ^ 2 ∂μ =
        lam ^ 2 * lineHeatKernel α (t.1 - s) (x - y) ^ 2 *
          ∫ ω, (Z₁ ω ⟨s, hsT⟩ y - Z₂ ω ⟨s, hsT⟩ y) ^ 2 ∂μ := fun y ↦ by
      have hfn : (fun ω ↦ (Hdiff (s, y) ω) ^ 2) = fun ω ↦
          (lam ^ 2 * lineHeatKernel α (t.1 - s) (x - y) ^ 2) *
            (Z₁ ω ⟨s, hsT⟩ y - Z₂ ω ⟨s, hsT⟩ y) ^ 2 := funext fun ω ↦ by
        change (H₁ (s, y) ω - H₂ (s, y) ω) ^ 2 = _
        simp only [H₁, H₂,
          lineNarrowWedgeMildIntegrand_of_mem α lam _ t x (sz := (s, y)) ⟨hs.1, hst⟩]
        ring
      rw [hfn, MeasureTheory.integral_const_mul]
    have hinner_bound : ∫ y, ∫ ω, (Hdiff (s, y) ω) ^ 2 ∂μ ≤
        ∫ y, (lam ^ 2 * g s) *
          (lineHeatKernel α (t.1 - s) (x - y) ^ 2 * lineHeatKernel α s y ^ 2) := by
      refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
        ((integrable_lineHeatKernel_sq_mul_sq hα hs.1 hst x).const_mul _)
        (ae_of_all _ fun y ↦ ?_)
      dsimp only
      rw [hinner_eq y]
      have hkn : 0 ≤ lam ^ 2 * lineHeatKernel α (t.1 - s) (x - y) ^ 2 := by positivity
      exact (mul_le_mul_of_nonneg_left (hfatou hsT y) hkn).trans_eq (by ring)
    rw [MeasureTheory.integral_const_mul,
      integral_lineHeatKernel_sq_conv hα hs.1 hst x] at hinner_bound
    exact hinner_bound.trans_eq (by dsimp only [C₀]; ring)
  rw [MeasureTheory.integral_const_mul] at houter
  exact houter

private lemma narrowWedge_ae_eq_of_pos {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {μ : Measure Ω} {ℱ : Filtration ℝ mΩ} {T α lam : ℝ} (hα : 0 < α) (hT : 0 < T)
    {W : (ℝ × ℝ → ℝ) → Ω → ℝ} {J : (ℝ × ℝ → Ω → ℝ) → Ω → ℝ}
    (hJ : IsLineWalshIntegralFor μ ℱ T W J)
    {Z₁ Z₂ : Ω → C(Ioc (0 : ℝ) T, C(ℝ, ℝ))}
    (hZ₁ : IsNarrowWedgeMildSheSolution μ ℱ T J α lam Z₁)
    (hZ₂ : IsNarrowWedgeMildSheSolution μ ℱ T J α lam Z₂) :
    Z₁ =ᵐ[μ] Z₂ := by
  have : IsProbabilityMeasure μ := hJ.whiteNoise.isProbabilityMeasure
  obtain ⟨M₁, hM₁, hg₁⟩ := hZ₁.growth
  obtain ⟨M₂, hM₂, hg₂⟩ := hZ₂.growth
  let M : ℝ := 2 * (M₁ + M₂)
  have hM : 0 ≤ M := by positivity
  have hmem : ∀ (t : Ioc (0 : ℝ) T) (x : ℝ), MemLp (fun ω ↦ Z₁ ω t x - Z₂ ω t x) 2 μ :=
    fun t x ↦ (hg₁ t x).1.sub (hg₂ t x).1
  have hbound : ∀ (t : Ioc (0 : ℝ) T) (x : ℝ),
      ∫ ω, (Z₁ ω t x - Z₂ ω t x) ^ 2 ∂μ ≤ M * lineHeatKernel α t.1 x ^ 2 := fun t x ↦ by
    have hi1 := (hg₁ t x).1.integrable_sq
    have hi2 := (hg₂ t x).1.integrable_sq
    have hmono : ∫ ω, (Z₁ ω t x - Z₂ ω t x) ^ 2 ∂μ ≤
        ∫ ω, 2 * (Z₁ ω t x ^ 2 + Z₂ ω t x ^ 2) ∂μ :=
      integral_mono (hmem t x).integrable_sq ((hi1.add hi2).const_mul 2)
        fun ω ↦ sq_sub_le_two_mul_add_sq _ _
    rw [integral_const_mul, integral_add hi1 hi2] at hmono
    calc ∫ ω, (Z₁ ω t x - Z₂ ω t x) ^ 2 ∂μ
        ≤ 2 * (∫ ω, Z₁ ω t x ^ 2 ∂μ + ∫ ω, Z₂ ω t x ^ 2 ∂μ) := hmono
      _ ≤ 2 * (M₁ * lineHeatKernel α t.1 x ^ 2 + M₂ * lineHeatKernel α t.1 x ^ 2) := by
          linarith [(hg₁ t x).2, (hg₂ t x).2]
      _ = M * lineHeatKernel α t.1 x ^ 2 := by dsimp [M]; ring
  let g : ℝ → ℝ := fun s ↦ ⨆ q : ℚ,
    (if hs : s ∈ Ioc (0 : ℝ) T then ∫ ω, (Z₁ ω ⟨s, hs⟩ q - Z₂ ω ⟨s, hs⟩ q) ^ 2 ∂μ else 0) *
      (lineHeatKernel α s q ^ 2)⁻¹
  have hg_meas : Measurable g := Measurable.iSup fun q ↦
    (measurable_integral_sq_diff_Ioc hZ₁.measurable hZ₂.measurable q).mul
      (((measurable_lineHeatKernel α q).pow_const 2).inv)
  have hg_eq : ∀ {s : ℝ} (hs : s ∈ Ioc (0 : ℝ) T),
      g s = ⨆ q : ℚ, (∫ ω, (Z₁ ω ⟨s, hs⟩ q - Z₂ ω ⟨s, hs⟩ q) ^ 2 ∂μ) *
        (lineHeatKernel α s q ^ 2)⁻¹ := fun hs ↦ by simp only [g, hs, ↓reduceDIte]
  have hg_bounds : ∀ s ∈ Ioc (0 : ℝ) T, 0 ≤ g s ∧ g s ≤ M := fun s hs ↦ by
    rw [hg_eq hs]
    have hbdd : BddAbove (range fun q : ℚ ↦
        (∫ ω, (Z₁ ω ⟨s, hs⟩ q - Z₂ ω ⟨s, hs⟩ q) ^ 2 ∂μ) * (lineHeatKernel α s q ^ 2)⁻¹) :=
      ⟨M, forall_mem_range.mpr fun q ↦ by
        have hkp : 0 < lineHeatKernel α s q ^ 2 := sq_pos_of_pos (lineHeatKernel_pos hα hs.1 q)
        exact (mul_inv_le_iff₀ hkp).mpr (hbound ⟨s, hs⟩ q)⟩
    refine ⟨(mul_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)
        (inv_nonneg.mpr (sq_nonneg _))).trans (le_ciSup hbdd 0), ciSup_le fun q ↦ ?_⟩
    have hkp : 0 < lineHeatKernel α s q ^ 2 := sq_pos_of_pos (lineHeatKernel_pos hα hs.1 q)
    exact (mul_inv_le_iff₀ hkp).mpr (hbound ⟨s, hs⟩ q)
  have hg_int : ∀ t ∈ Ioc (0 : ℝ) T,
      IntegrableOn (fun s ↦ Real.sqrt (t / ((t - s) * s)) * g s) (Ioc 0 t) := fun t ht ↦ by
    refine ((integrableOn_rpow_neg_half_mul_neg_half ht.1).const_mul (Real.sqrt t * M)).mono' ?_ ?_
    · exact ((by fun_prop : Measurable fun s ↦ Real.sqrt (t / ((t - s) * s))).mul
        hg_meas).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioc,
        ae_restrict_of_ae (compl_mem_ae_iff.mpr (measure_singleton t))] with s hs hne
      have hst : s < t := lt_of_le_of_ne hs.2 hne
      have hsT : s ∈ Ioc (0 : ℝ) T := ⟨hs.1, hs.2.trans ht.2⟩
      rw [Real.norm_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (hg_bounds s hsT).1),
        sqrt_div_sub_mul_eq ht.1 hs.1 hst]
      have hnn : 0 ≤ Real.sqrt t * ((t - s) ^ (-(1 / 2 : ℝ)) * s ^ (-(1 / 2 : ℝ))) :=
        mul_nonneg (Real.sqrt_nonneg _) (mul_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hs.2) _)
          (Real.rpow_nonneg hs.1.le _))
      calc Real.sqrt t * ((t - s) ^ (-(1 / 2 : ℝ)) * s ^ (-(1 / 2 : ℝ))) * g s
          ≤ Real.sqrt t * ((t - s) ^ (-(1 / 2 : ℝ)) * s ^ (-(1 / 2 : ℝ))) * M :=
            mul_le_mul_of_nonneg_left (hg_bounds s hsT).2 hnn
        _ = Real.sqrt t * M * ((t - s) ^ (-(1 / 2 : ℝ)) * s ^ (-(1 / 2 : ℝ))) := by ring
  have hfatou : ∀ {s : ℝ} (hs : s ∈ Ioc (0 : ℝ) T) (y : ℝ),
      ∫ ω, (Z₁ ω ⟨s, hs⟩ y - Z₂ ω ⟨s, hs⟩ y) ^ 2 ∂μ ≤ g s * lineHeatKernel α s y ^ 2 := by
    intro s hs y
    have hw_cont : Continuous (fun z : ℝ ↦ (lineHeatKernel α s z ^ 2)⁻¹) :=
      Continuous.inv₀ ((continuous_lineHeatKernel_space hα hs.1).pow 2)
        fun z ↦ (sq_pos_of_pos (lineHeatKernel_pos hα hs.1 z)).ne'
    have hw_pos : ∀ z : ℝ, 0 < (lineHeatKernel α s z ^ 2)⁻¹ :=
      fun z ↦ inv_pos.mpr (sq_pos_of_pos (lineHeatKernel_pos hα hs.1 z))
    have hfat := fatou_rat_le_iSup hZ₁.measurable hZ₂.measurable hmem (s := ⟨s, hs⟩)
      hw_cont hw_pos (fun z ↦ (mul_inv_le_iff₀ (sq_pos_of_pos (lineHeatKernel_pos hα hs.1 z))).mpr
        (hbound ⟨s, hs⟩ z)) y
    rw [← hg_eq hs] at hfat
    exact (mul_inv_le_iff₀ (sq_pos_of_pos (lineHeatKernel_pos hα hs.1 y))).mp hfat
  let C₀ : ℝ := lam ^ 2 * (4 * Real.pi * α) ^ (-(1 / 2 : ℝ))
  have hC₀ : 0 ≤ C₀ := by positivity
  have hvol : ∀ t ∈ Ioc (0 : ℝ) T,
      g t ≤ C₀ * ∫ s in Ioc 0 t, Real.sqrt (t / ((t - s) * s)) * g s := fun t ht ↦ by
    rw [hg_eq ht]
    refine ciSup_le fun q ↦ ?_
    have hpt := narrowWedge_volterra_pt hα hJ hZ₁ hZ₂ hg_int (fun hs y ↦ hfatou hs y) ⟨t, ht⟩ q
    exact (mul_inv_le_iff₀ (sq_pos_of_pos (lineHeatKernel_pos hα ht.1 q))).mpr
      (hpt.trans_eq (by ring))
  have hiter := volterra_iter_narrowWedge_bound hC₀ (fun t ht ↦ (hg_bounds t ht).2) hg_int hvol
  have hg_zero : ∀ t ∈ Ioc (0 : ℝ) T, g t = 0 := fun t ht ↦ by
    have htend : Tendsto (fun k : ℕ ↦
        M * Real.sqrt Real.pi *
          ((C₀ * Real.sqrt Real.pi * Real.sqrt T) ^ k / Real.Gamma (((k : ℝ) + 1) / 2)))
        atTop (𝓝 0) := by
      simpa only [mul_zero] using
        (tendsto_pow_div_gamma_half_zero (C₀ * Real.sqrt Real.pi * Real.sqrt T)
          (by positivity)).const_mul (M * Real.sqrt Real.pi)
    have hle_seq : ∀ᶠ k : ℕ in atTop, g t ≤
        M * Real.sqrt Real.pi *
          ((C₀ * Real.sqrt Real.pi * Real.sqrt T) ^ k / Real.Gamma (((k : ℝ) + 1) / 2)) := by
      filter_upwards [eventually_ge_atTop 1] with k hk
      refine (hiter k hk t ht).trans ?_
      have hGpos : 0 < Real.Gamma (((k : ℝ) + 1) / 2) := Real.Gamma_pos_of_pos (by positivity)
      have hmul_le : M * Real.sqrt Real.pi * (C₀ * Real.sqrt Real.pi) ^ k * t ^ ((k : ℝ) / 2) ≤
          M * Real.sqrt Real.pi * (C₀ * Real.sqrt Real.pi) ^ k * (Real.sqrt T) ^ k :=
        mul_le_mul_of_nonneg_left (rpow_div_two_le_sqrt_pow ht.1.le ht.2 k) (by positivity)
      refine (div_le_div_of_nonneg_right hmul_le hGpos.le).trans_eq ?_
      rw [mul_pow]; ring
    exact le_antisymm (le_of_tendsto_of_tendsto tendsto_const_nhds htend hle_seq)
      (hg_bounds t ht).1
  have hsq_zero : ∀ (t : Ioc (0 : ℝ) T) (x : ℝ), ∫ ω, (Z₁ ω t x - Z₂ ω t x) ^ 2 ∂μ = 0 :=
    fun t x ↦ by
      have hle := hfatou t.2 x
      rw [hg_zero t.1 t.2, zero_mul] at hle
      exact le_antisymm hle (integral_nonneg fun _ ↦ sq_nonneg _)
  exact ae_eq_of_integral_sq_diff_eq_zero hmem hsq_zero

end PrivateHelpers

/-! ### Pathwise Mild Uniqueness Theorems -/

section MildUniqueness

/-- **Pathwise mild uniqueness for the whole-line 1D multiplicative SHE**: for any diffusivity
$\alpha > 0$, coupling $\lambda \in \mathbb{R}$, horizon $T \in \mathbb{R}$, causal Walsh
stochastic integral `J`, and continuous initial datum $z_0 \in C(\mathbb{R})$, any two mild
solutions `Z₁, Z₂` of $\partial_t Z = \frac{\alpha}{2}\partial_{xx} Z + \lambda Z\,\xi$ with
`Z(0) = z₀` and sub-exponential second-moment bounds agree $\mu$-almost surely as continuous
space-time trajectories in $C([0, T], C(\mathbb{R}))$. -/
theorem mildShe_ae_eq_of_isWholeLineMildSheSolution {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {μ : Measure Ω} {ℱ : Filtration ℝ mΩ} {T α lam : ℝ} (hα : 0 < α)
    {W : (ℝ × ℝ → ℝ) → Ω → ℝ} {J : (ℝ × ℝ → Ω → ℝ) → Ω → ℝ}
    (hJ : IsLineWalshIntegralFor μ ℱ T W J) {z₀ : C(ℝ, ℝ)}
    {Z₁ Z₂ : Ω → C(Icc (0 : ℝ) T, C(ℝ, ℝ))}
    (hZ₁ : IsWholeLineMildSheSolution μ ℱ T J α lam z₀ Z₁)
    (hZ₂ : IsWholeLineMildSheSolution μ ℱ T J α lam z₀ Z₂) :
    Z₁ =ᵐ[μ] Z₂ := by
  rcases lt_trichotomy T 0 with hT | rfl | hT
  · refine ae_of_all μ fun ω ↦ ContinuousMap.ext fun t ↦ ?_
    exact False.elim (by linarith [t.2.1, t.2.2])
  · refine ae_of_all μ fun ω ↦ ContinuousMap.ext fun t ↦ ContinuousMap.ext fun x ↦ ?_
    have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 0 := ⟨le_rfl, le_rfl⟩
    have ht_eq : t = ⟨0, h0⟩ := Subtype.ext (le_antisymm t.2.2 t.2.1)
    rw [ht_eq, hZ₁.init h0, hZ₂.init h0]
  · exact mildShe_ae_eq_of_pos hα hT hJ hZ₁ hZ₂

/-- **Pathwise mild uniqueness for the narrow-wedge ($\delta_0$) 1D multiplicative SHE**: for any
diffusivity $\alpha > 0$, coupling $\lambda \in \mathbb{R}$, horizon $T \in \mathbb{R}$, and
causal Walsh stochastic integral `J`, any two narrow-wedge mild solutions `Z₁, Z₂` satisfying the
Gaussian second-moment envelope $\mathbb{E}[Z(t, x)^2] \le M G_\alpha(t, x)^2$ agree
$\mu$-almost surely as trajectories in $C((0, T], C(\mathbb{R}))$. -/
theorem narrowWedge_ae_eq_of_isNarrowWedgeMildSheSolution {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {μ : Measure Ω} {ℱ : Filtration ℝ mΩ} {T α lam : ℝ} (hα : 0 < α)
    {W : (ℝ × ℝ → ℝ) → Ω → ℝ} {J : (ℝ × ℝ → Ω → ℝ) → Ω → ℝ}
    (hJ : IsLineWalshIntegralFor μ ℱ T W J)
    {Z₁ Z₂ : Ω → C(Ioc (0 : ℝ) T, C(ℝ, ℝ))}
    (hZ₁ : IsNarrowWedgeMildSheSolution μ ℱ T J α lam Z₁)
    (hZ₂ : IsNarrowWedgeMildSheSolution μ ℱ T J α lam Z₂) :
    Z₁ =ᵐ[μ] Z₂ := by
  rcases le_or_gt T 0 with hT | hT
  · refine ae_of_all μ fun ω ↦ ContinuousMap.ext fun t ↦ ?_
    exact False.elim (by linarith [t.2.1, t.2.2])
  · exact narrowWedge_ae_eq_of_pos hα hT hJ hZ₁ hZ₂

end MildUniqueness

/-! ### standard Lean axioms Non-Vacuity Witness -/

section StandardAxiomsWitness

/-- **Under standard Lean axioms, non-vacuity witness**: for every $T > 0$ and $\alpha > 0$, the
nontrivial canonical
space-time white-noise probability space supports a causal Walsh integral `J`, a zero-coupling
exponential mild solution `Z_exp`, and a zero-coupling narrow-wedge mild solution `Z_nw` to which
both pathwise uniqueness theorems apply non-vacuously. -/
theorem exists_mildShe_ae_eq_nontrivial {T α : ℝ} (hT : 0 < T) (hα : 0 < α) :
    ∃ (Ω : Type) (_ : Nontrivial Ω) (mΩ : MeasurableSpace Ω) (μ : Measure Ω)
      (ℱ : Filtration ℝ mΩ) (W : (ℝ × ℝ → ℝ) → Ω → ℝ) (J : (ℝ × ℝ → Ω → ℝ) → Ω → ℝ)
      (Z_exp : Ω → C(Icc (0 : ℝ) T, C(ℝ, ℝ))) (Z_nw : Ω → C(Ioc (0 : ℝ) T, C(ℝ, ℝ))),
      IsLineWalshIntegralFor μ ℱ T W J ∧
      IsWholeLineMildSheSolution μ ℱ T J α 0 ⟨Real.exp, Real.continuous_exp⟩ Z_exp ∧
      IsNarrowWedgeMildSheSolution μ ℱ T J α 0 Z_nw ∧
      (∀ Z', IsWholeLineMildSheSolution μ ℱ T J α 0 ⟨Real.exp, Real.continuous_exp⟩ Z' →
        Z_exp =ᵐ[μ] Z') ∧
      (∀ Z', IsNarrowWedgeMildSheSolution μ ℱ T J α 0 Z' → Z_nw =ᵐ[μ] Z') := by
  obtain ⟨Ω, hnt, mΩ, μ, ℱ, W, J, _, hJ, _, _⟩ := exists_canonical_isLineWalshIntegralFor_pos_var hT
  refine ⟨Ω, hnt, mΩ, μ, ℱ, W, J, (fun _ ↦ lineCaloricExpPath α T),
    (fun _ ↦ lineNarrowWedgeCaloricPath α T), hJ,
    isWholeLineMildSheSolution_zero_coupling_exp hα hJ,
    (isNarrowWedgeMildSheSolution_zero_coupling hα hJ).1,
    fun Z' hZ' ↦ mildShe_ae_eq_of_isWholeLineMildSheSolution hα hJ
      (isWholeLineMildSheSolution_zero_coupling_exp hα hJ) hZ',
    fun Z' hZ' ↦ narrowWedge_ae_eq_of_isNarrowWedgeMildSheSolution hα hJ
      (isNarrowWedgeMildSheSolution_zero_coupling hα hJ).1 hZ'⟩

end StandardAxiomsWitness

end ProbabilityTheory.SheCore
