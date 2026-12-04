/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Probability.SingularSPDE.WholeLineSHE.Defs

import PaperLib.Probability.SingularSPDE.SheMildWellPosedness.PicardNarrowWedge
import PaperLib.Probability.SingularSPDE.SheMuellerPositivity.BarrierGeometry
import PaperLib.Probability.SingularSPDE.SheMuellerPositivity.DyadicChaining
import PaperLib.Probability.SingularSPDE.SheMuellerPositivity.NarrowWedgeApprox
import PaperLib.Probability.SingularSPDE.SheWalshCalculus.Realization

/-!
# Small-Time Narrow-Wedge Gaussian Barrier and Adapted Bump Event

Under standard Lean axioms, small-time lower barrier tail bounds and
$\mathcal{F}_{t_1}$-measurable positive bump
events for narrow-wedge ($\delta_0$) mild solutions `Z_nw` of the 1D whole-line multiplicative
stochastic heat equation $\partial_t \mathcal{Z} = \frac{\alpha}{2}\partial_{xx}\mathcal{Z} +
\lambda \mathcal{Z}\,\xi$:

1. **Small-time supremum fluctuation tail `exists_narrowWedge_small_time_barrier_tail`**: combines
   `narrowWedge_lower_bound`, $L^4(\mu)$ Markov inequality at $-\sqrt{\alpha t_1}$, and 1D dyadic
   chaining `exists_dyadic_chaining_tail_1D` ($p = 4, q = 2$) with
   `exists_narrowWedge_small_time_L4_bounds` on $[-\sqrt{\alpha t_1}, \sqrt{\alpha t_1}]$, showing
   $G_\alpha(t_1, x) \ge c_{\mathrm{det}} t_1^{-1/2}$ and
   $\mu\{\sup_{|x| \le \sqrt{\alpha t_1}} |\mathcal{Z}(t_1, x) - G_\alpha(t_1, x)| \ge
   \frac{c_{\mathrm{det}}}{2} t_1^{-1/2}\} \le \mathrm{ENNReal.ofReal}(C_{\mathrm{tail}} t_1)$.
2. **Adapted small-time bump event `exists_narrowWedge_small_time_bump_event`**: extracts an
   $\mathcal{F}_{t_1}$-measurable event $E$ via countable dense restriction on
   $[-\sqrt{\alpha t_1}, \sqrt{\alpha t_1}]$ with
   $\mu(E^c) \le \mathrm{ENNReal.ofReal}(C_{\mathrm{tail}} t_1)$ such that almost surely on $E$,
   $\mathcal{Z}(t_1, x) \ge \frac{c_{\mathrm{det}}}{2} t_1^{-1/2}$ for every
   $|x| \le \sqrt{\alpha t_1}$.
3. **Witnesses (under standard Lean axioms)**: `[Nontrivial]` canonical witness
   `exists_narrowWedge_small_time_barrier_nontrivial` and zero-path sharpness counterexample
   `not_narrowWedge_small_time_barrier_zero`.

## Main declarations

* `ProbabilityTheory.SheCore.exists_narrowWedge_small_time_barrier_tail`
* `ProbabilityTheory.SheCore.exists_narrowWedge_small_time_bump_event`
* `ProbabilityTheory.SheCore.exists_narrowWedge_small_time_barrier_nontrivial`
* `ProbabilityTheory.SheCore.not_narrowWedge_small_time_barrier_zero`
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped Topology ENNReal

namespace ProbabilityTheory.SheCore

section PrivateHelpers

private lemma measure_abs_ge_le_of_memLp_four {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f : Ω → ℝ} (hf : MemLp f 4 μ) {δ : ℝ} (hδ : 0 < δ) :
    μ {ω | δ ≤ |f ω|} ≤ ENNReal.ofReal ((∫ ω, |f ω| ^ 4 ∂μ) / δ ^ 4) := by
  have hint : Integrable (fun ω ↦ |f ω| ^ 4) μ := by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_ofNat, Real.norm_eq_abs] using
      (integrable_norm_rpow_iff hf.aestronglyMeasurable (by norm_num)
        (by norm_num : (4 : ℝ≥0∞) ≠ ⊤)).mpr hf
  have hae_m : AEMeasurable (fun ω ↦ ENNReal.ofReal (|f ω| ^ 4)) μ :=
    ((hf.aestronglyMeasurable.aemeasurable.norm.pow_const 4).congr
      (.of_forall fun ω ↦ by simp [Real.norm_eq_abs])).ennreal_ofReal
  have hmarkov := mul_meas_ge_le_lintegral₀ hae_m (ENNReal.ofReal (δ ^ 4))
  rw [← ofReal_integral_eq_lintegral_ofReal hint (.of_forall fun _ ↦ pow_nonneg (abs_nonneg _) _)]
    at hmarkov
  have hδ4 : 0 < δ ^ 4 := pow_pos hδ 4
  have hsub : {ω | δ ≤ |f ω|} ⊆ {ω | ENNReal.ofReal (δ ^ 4) ≤ ENNReal.ofReal (|f ω| ^ 4)} :=
    fun _ hω ↦ ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ hδ.le hω 4)
  refine (measure_mono hsub).trans ?_
  rw [ENNReal.ofReal_div_of_pos hδ4, ENNReal.le_div_iff_mul_le
    (Or.inl (ENNReal.ofReal_pos.mpr hδ4).ne') (Or.inl ENNReal.ofReal_ne_top), mul_comm]
  exact hmarkov

private lemma continuous_lineHeatKernel_space {α t : ℝ} (hα : 0 < α) (ht : 0 < t) :
    Continuous (lineHeatKernel α t) := by
  have hcongr : lineHeatKernel α t = fun x ↦
      (2 * Real.pi * α * t) ^ (-(1 / 2 : ℝ)) * Real.exp (-(x ^ 2) / (2 * α * t)) :=
    funext (lineHeatKernel_of_pos hα ht)
  rw [hcongr]
  fun_prop

end PrivateHelpers

/-! ### Small-Time Narrow-Wedge Barrier Tail and Adapted Bump Event -/

section SmallTimeBarrier

/-- **Small-time narrow-wedge Gaussian barrier and supremum tail bound**: for any diffusivity
$\alpha > 0$, horizon $T > 0$, causal space-time Walsh integral $J$, coupling
$\lambda \in \mathbb{R}$, and narrow-wedge mild SHE solution `Z_nw`, there exist constants
$c_{\mathrm{det}} > 0$ and $C_{\mathrm{tail}} > 0$ independent of $t_1 \in (0, T]$ such that on
$[-r_1, r_1]$ ($r_1 = \sqrt{\alpha t_1}$), the heat kernel satisfies
$G_\alpha(t_1, x) \ge c_{\mathrm{det}} t_1^{-1/2}$ and
$\mu\{\exists x \in [-r_1, r_1],\, \frac{c_{\mathrm{det}}}{2} t_1^{-1/2} \le
|\mathcal{Z}(t_1, x) - G_\alpha(t_1, x)|\} \le \mathrm{ENNReal.ofReal}(C_{\mathrm{tail}} t_1)$. -/
theorem exists_narrowWedge_small_time_barrier_tail.{u}
    {Ω : Type u} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} {ℱ : Filtration ℝ mΩ}
    {T : ℝ} {W : (ℝ × ℝ → ℝ) → Ω → ℝ} {J : (ℝ × ℝ → Ω → ℝ) → Ω → ℝ}
    {α : ℝ} (hα : 0 < α) (hT : 0 < T) (hJ : IsLineWalshIntegralFor μ ℱ T W J) (lam : ℝ)
    {Z_nw : Ω → C(Ioc (0 : ℝ) T, C(ℝ, ℝ))}
    (hZ_nw : IsNarrowWedgeMildSheSolution μ ℱ T J α lam Z_nw) :
    ∃ c_det > (0 : ℝ), ∃ C_tail > (0 : ℝ), ∀ (t₁ : Ioc (0 : ℝ) T),
      let r₁ : ℝ := Real.sqrt (α * t₁.1)
      (∀ x ∈ Icc (-r₁) r₁, c_det * t₁.1 ^ (-(1 / 2 : ℝ)) ≤ lineHeatKernel α t₁.1 x) ∧
      μ {ω | ∃ x ∈ Icc (-r₁) r₁,
        (c_det / 2) * t₁.1 ^ (-(1 / 2 : ℝ)) ≤ |Z_nw ω t₁ x - lineHeatKernel α t₁.1 x|} ≤
        ENNReal.ofReal (C_tail * t₁.1) := by
  have : IsProbabilityMeasure μ := hJ.whiteNoise.isProbabilityMeasure
  obtain ⟨C₁, hC₁, hchain⟩ := exists_dyadic_chaining_tail_1D.{u} (p := 4) (by norm_num) (q := 2)
    (by norm_num)
  obtain ⟨C_L4, hC_L4, hL4⟩ := exists_narrowWedge_small_time_L4_bounds hα hT hJ hZ_nw
  let c_det : ℝ := Real.exp (-(1 / 2 : ℝ)) / Real.sqrt (2 * Real.pi * α)
  have hc_det : 0 < c_det := by positivity
  let C_tail : ℝ := (1 + 4 * C₁) * C_L4 / (c_det / 4) ^ 4
  have hC_tail : 0 < C_tail := by positivity
  refine ⟨c_det, hc_det, C_tail, hC_tail, fun t₁ ↦ ?_⟩
  have ht₁ : 0 < t₁.1 := t₁.2.1
  let r₁ : ℝ := Real.sqrt (α * t₁.1)
  have hr₁_pos : 0 < r₁ := Real.sqrt_pos.mpr (mul_pos hα ht₁)
  have hr₁_le : -r₁ ≤ r₁ := by linarith
  have hr₁_mem : -r₁ ∈ Icc (-r₁) r₁ := ⟨le_rfl, hr₁_le⟩
  refine ⟨fun x hx ↦ narrowWedge_lower_bound hα ht₁ (abs_le.mpr hx), ?_⟩
  let N : ℝ → Ω → ℝ := fun x ω ↦ Z_nw ω t₁ x - lineHeatKernel α t₁.1 x
  let η : ℝ := (c_det / 2) * t₁.1 ^ (-(1 / 2 : ℝ))
  have hη : 0 < η := by positivity
  have hη2 : 0 < η / 2 := half_pos hη
  let X : Ω → C(Icc (-r₁) r₁, ℝ) := fun ω ↦
    ⟨fun z ↦ N z.1 ω,
      ((Z_nw ω t₁).continuous.comp continuous_subtype_val).sub
        ((continuous_lineHeatKernel_space hα ht₁).comp continuous_subtype_val)⟩
  let S₁ : Set Ω := {ω | η / 2 ≤ |N (-r₁) ω|}
  let S₂ : Set Ω := {ω | ∃ z : Icc (-r₁) r₁, η / 2 ≤ |X ω z - X ω ⟨-r₁, left_mem_Icc.mpr hr₁_le⟩|}
  have hsub : {ω | ∃ x ∈ Icc (-r₁) r₁, η ≤ |N x ω|} ⊆ S₁ ∪ S₂ := by
    intro ω ⟨x, hx, hle⟩
    by_contra hnot
    rw [mem_union, not_or] at hnot
    have h1 : |N (-r₁) ω| < η / 2 := not_le.mp (by simpa [S₁] using hnot.1)
    have h2 : |N x ω - N (-r₁) ω| < η / 2 := by
      have hnot2 := hnot.2
      simp only [S₂, mem_ofPred_eq, not_exists, not_le] at hnot2
      exact hnot2 ⟨x, hx⟩
    have htri := abs_sub_le (N x ω) (N (-r₁) ω) 0
    simp only [sub_zero] at htri
    linarith
  have ht_inv : t₁.1 ^ (-1 : ℝ) = t₁.1⁻¹ := Real.rpow_neg_one t₁.1
  have ht_half : t₁.1 ^ (-(1 / 2 : ℝ)) = (Real.sqrt t₁.1)⁻¹ := by
    rw [Real.rpow_neg ht₁.le, ← Real.sqrt_eq_rpow]
  have hsqrt_sq : Real.sqrt t₁.1 ^ 2 = t₁.1 := Real.sq_sqrt ht₁.le
  have h4pow : ((Real.sqrt t₁.1)⁻¹) ^ 4 = (t₁.1 ^ 2)⁻¹ := by
    calc ((Real.sqrt t₁.1)⁻¹) ^ 4
        = (((Real.sqrt t₁.1) ^ 2) ^ 2)⁻¹ := by ring
      _ = (t₁.1 ^ 2)⁻¹ := by rw [hsqrt_sq]
  have hpt := (hL4 t₁ (-r₁) hr₁_mem (-r₁) hr₁_mem).1
  have hS1_alg : (C_L4 * t₁.1 ^ (-1 : ℝ)) / (η / 2) ^ 4 = (C_L4 / (c_det / 4) ^ 4) * t₁.1 := by
    dsimp only [η]
    rw [ht_inv, ht_half,
      show (c_det / 2 * (Real.sqrt t₁.1)⁻¹) / 2 = (c_det / 4) * (Real.sqrt t₁.1)⁻¹ by ring,
      mul_pow, h4pow]
    have hne1 : t₁.1 ≠ 0 := ht₁.ne'
    have hne3 : c_det ≠ 0 := hc_det.ne'
    field_simp
  have hS1 : μ S₁ ≤ ENNReal.ofReal ((C_L4 / (c_det / 4) ^ 4) * t₁.1) := by
    refine (measure_abs_ge_le_of_memLp_four hpt.1 hη2).trans (ENNReal.ofReal_le_ofReal ?_)
    exact (div_le_div_of_nonneg_right hpt.2 (pow_nonneg hη2.le 4)).trans_eq hS1_alg
  let K : ℝ := C_L4 * t₁.1 ^ (-1 : ℝ) / r₁ ^ 2
  have hK : 0 ≤ K := by positivity
  have hS2_alg : C₁ * K * (r₁ - -r₁) ^ (2 : ℝ) / (η / 2) ^ 4 =
      (4 * C₁ * C_L4 / (c_det / 4) ^ 4) * t₁.1 := by
    dsimp only [K, η]
    rw [Real.rpow_two, ht_inv, ht_half,
      show (c_det / 2 * (Real.sqrt t₁.1)⁻¹) / 2 = (c_det / 4) * (Real.sqrt t₁.1)⁻¹ by ring,
      mul_pow, h4pow]
    have hne1 : t₁.1 ≠ 0 := ht₁.ne'
    have hne3 : c_det ≠ 0 := hc_det.ne'
    have hne4 : r₁ ≠ 0 := hr₁_pos.ne'
    field_simp
    ring
  have hS2 : μ S₂ ≤ ENNReal.ofReal ((4 * C₁ * C_L4 / (c_det / 4) ^ 4) * t₁.1) := by
    refine (hchain (by linarith : -r₁ < r₁) X
      (fun z ↦ (hL4 t₁ z.1 z.2 (-r₁) hr₁_mem).1.1.aestronglyMeasurable) hK hη2
      fun z₁ z₂ ↦ ?_).trans (ENNReal.ofReal_le_ofReal hS2_alg.le)
    have hm := (hL4 t₁ z₁.1 z₁.2 z₂.1 z₂.2).2
    refine ⟨hm.1, hm.2.trans_eq ?_⟩
    rw [Real.rpow_two, div_pow]
    dsimp only [K]
    ring
  calc μ {ω | ∃ x ∈ Icc (-r₁) r₁, η ≤ |N x ω|}
      ≤ μ (S₁ ∪ S₂) := measure_mono hsub
    _ ≤ μ S₁ + μ S₂ := measure_union_le S₁ S₂
    _ ≤ ENNReal.ofReal ((C_L4 / (c_det / 4) ^ 4) * t₁.1) +
          ENNReal.ofReal ((4 * C₁ * C_L4 / (c_det / 4) ^ 4) * t₁.1) := add_le_add hS1 hS2
    _ = ENNReal.ofReal ((C_L4 / (c_det / 4) ^ 4) * t₁.1 +
          (4 * C₁ * C_L4 / (c_det / 4) ^ 4) * t₁.1) :=
        (ENNReal.ofReal_add (by positivity) (by positivity)).symm
    _ = ENNReal.ofReal (C_tail * t₁.1) := by
        congr 1; dsimp only [C_tail]; ring

/-- **Adapted small-time narrow-wedge positive bump event**: for any diffusivity $\alpha > 0$,
horizon $T > 0$, causal space-time Walsh integral $J$, coupling $\lambda \in \mathbb{R}$, and
narrow-wedge mild SHE solution `Z_nw`, there exist constants $c_{\mathrm{det}} > 0$ and
$C_{\mathrm{tail}} > 0$ such that for every $t_1 \in (0, T]$, letting $r_1 = \sqrt{\alpha t_1}$ and
$c_1 = \frac{c_{\mathrm{det}}}{2} t_1^{-1/2}$, there exists an $\mathcal{F}_{t_1}$-measurable
event $E$ with $\mu(E^c) \le \mathrm{ENNReal.ofReal}(C_{\mathrm{tail}} t_1)$ on which
$\mathcal{Z}(t_1, x) \ge c_1$ simultaneously for all $x \in [-r_1, r_1]$ almost surely. -/
theorem exists_narrowWedge_small_time_bump_event.{u}
    {Ω : Type u} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} {ℱ : Filtration ℝ mΩ}
    {T : ℝ} {W : (ℝ × ℝ → ℝ) → Ω → ℝ} {J : (ℝ × ℝ → Ω → ℝ) → Ω → ℝ}
    {α : ℝ} (hα : 0 < α) (hT : 0 < T) (hJ : IsLineWalshIntegralFor μ ℱ T W J) (lam : ℝ)
    {Z_nw : Ω → C(Ioc (0 : ℝ) T, C(ℝ, ℝ))}
    (hZ_nw : IsNarrowWedgeMildSheSolution μ ℱ T J α lam Z_nw) :
    ∃ c_det > (0 : ℝ), ∃ C_tail > (0 : ℝ), ∀ (t₁ : Ioc (0 : ℝ) T),
      let r₁ : ℝ := Real.sqrt (α * t₁.1)
      let c₁ : ℝ := (c_det / 2) * t₁.1 ^ (-(1 / 2 : ℝ))
      ∃ E : Set Ω, MeasurableSet[ℱ t₁.1] E ∧
        μ Eᶜ ≤ ENNReal.ofReal (C_tail * t₁.1) ∧
        ∀ᵐ ω ∂μ, ω ∈ E → ∀ x ∈ Icc (-r₁) r₁, c₁ ≤ Z_nw ω t₁ x := by
  obtain ⟨c_det, hc_det, C_tail, hC_tail, hbar⟩ :=
    exists_narrowWedge_small_time_barrier_tail.{u} hα hT hJ lam hZ_nw
  refine ⟨c_det, hc_det, C_tail, hC_tail, fun t₁ ↦ ?_⟩
  obtain ⟨hdet, htail⟩ := hbar t₁
  let r₁ : ℝ := Real.sqrt (α * t₁.1)
  let c₁ : ℝ := (c_det / 2) * t₁.1 ^ (-(1 / 2 : ℝ))
  obtain ⟨Q, hQ_count, hQ_dense⟩ := TopologicalSpace.exists_countable_dense (Icc (-r₁) r₁)
  have hQ_sub_count : Countable Q := hQ_count.to_subtype
  choose Y hY_meas hY_ae using fun p : Q ↦ hZ_nw.adapted t₁ p.1.1
  let E : Set Ω := ⋂ p : Q, {ω | c₁ ≤ Y p ω}
  have hE_meas : MeasurableSet[ℱ t₁.1] E :=
    MeasurableSet.iInter fun p : Q ↦ (hY_meas p) measurableSet_Ici
  have hae_Q : ∀ᵐ ω ∂μ, ∀ p : Q, Z_nw ω t₁ p.1.1 = Y p ω := ae_all_iff.mpr hY_ae
  let B : Set Ω := {ω | ∃ x ∈ Icc (-r₁) r₁, c₁ ≤ |Z_nw ω t₁ x - lineHeatKernel α t₁.1 x|}
  let N : Set Ω := {ω | ¬ ∀ p : Q, Z_nw ω t₁ p.1.1 = Y p ω}
  have hN_zero : μ N = 0 := ae_iff.mp hae_Q
  have hEc_sub : Eᶜ ⊆ B ∪ N := by
    intro ω hω_Ec
    by_cases hω : ∀ p : Q, Z_nw ω t₁ p.1.1 = Y p ω
    · refine Or.inl ?_
      have hnot_mem : ¬ ∀ p : Q, c₁ ≤ Y p ω := by
        simpa only [E, mem_compl_iff, mem_iInter, mem_ofPred_eq] using hω_Ec
      obtain ⟨p, hp⟩ := not_forall.mp hnot_mem
      have hp_lt : Y p ω < c₁ := not_le.mp hp
      have hdet_p := hdet p.1.1 p.1.2
      have htwo_c1 : c_det * t₁.1 ^ (-(1 / 2 : ℝ)) = 2 * c₁ := by dsimp only [c₁]; ring
      refine ⟨p.1.1, p.1.2, ?_⟩
      rw [abs_sub_comm]
      exact le_abs_self _ |>.trans' (by linarith [hω p])
    · exact Or.inr hω
  have hEc_le : μ Eᶜ ≤ μ B := by
    calc μ Eᶜ ≤ μ (B ∪ N) := measure_mono hEc_sub
      _ ≤ μ B + μ N := measure_union_le B N
      _ = μ B := by rw [hN_zero, add_zero]
  refine ⟨E, hE_meas, hEc_le.trans htail, ?_⟩
  filter_upwards [hae_Q] with ω hω_eq hω_E x hx
  let S : Set (Icc (-r₁) r₁) := {p | c₁ ≤ Z_nw ω t₁ p.1}
  have hS_closed : IsClosed S :=
    isClosed_le continuous_const ((Z_nw ω t₁).continuous.comp continuous_subtype_val)
  have hQ_sub : Q ⊆ S := fun p hp ↦ by
    dsimp only [S, mem_ofPred_eq]
    rw [hω_eq ⟨p, hp⟩]
    exact mem_iInter.mp hω_E ⟨p, hp⟩
  have huniv : (univ : Set (Icc (-r₁) r₁)) ⊆ S :=
    hQ_dense.closure_eq ▸ hS_closed.closure_subset_iff.mpr hQ_sub
  exact huniv (mem_univ ⟨x, hx⟩)

end SmallTimeBarrier

/-! ### standard Lean axioms Non-Vacuity and Sharpness Witnesses -/

section StandardAxiomsWitnesses

/-- **standard Lean axioms Non-Vacuity Witness**: on the canonical `[Nontrivial]` space-time
white-noise
probability space at $\alpha = \lambda = T = 1$, there exists a narrow-wedge mild SHE solution
`Z_nw` satisfying the adapted small-time positive bump event estimate of
`exists_narrowWedge_small_time_bump_event`. -/
theorem exists_narrowWedge_small_time_barrier_nontrivial :
    ∃ (Ω : Type) (_ : Nontrivial Ω) (mΩ : MeasurableSpace Ω) (μ : Measure Ω)
      (ℱ : Filtration ℝ mΩ) (W : (ℝ × ℝ → ℝ) → Ω → ℝ) (J : (ℝ × ℝ → Ω → ℝ) → Ω → ℝ)
      (Z_nw : Ω → C(Ioc (0 : ℝ) 1, C(ℝ, ℝ)))
      (c_det C_tail : ℝ),
      IsLineWalshIntegralFor μ ℱ 1 W J ∧
      IsNarrowWedgeMildSheSolution μ ℱ 1 J 1 1 Z_nw ∧
      0 < c_det ∧ 0 < C_tail ∧
      ∀ (t₁ : Ioc (0 : ℝ) 1),
        let r₁ : ℝ := Real.sqrt (1 * t₁.1)
        let c₁ : ℝ := (c_det / 2) * t₁.1 ^ (-(1 / 2 : ℝ))
        ∃ E : Set Ω, MeasurableSet[ℱ t₁.1] E ∧
          μ Eᶜ ≤ ENNReal.ofReal (C_tail * t₁.1) ∧
          ∀ᵐ ω ∂μ, ω ∈ E → ∀ x ∈ Icc (-r₁) r₁, c₁ ≤ Z_nw ω t₁ x := by
  obtain ⟨Ω, hnt, mΩ, μ, ℱ, W, J, hJ⟩ := exists_canonical_isLineWalshIntegralFor.{0} 1
  obtain ⟨Z_nw, hZ_nw, _⟩ := exists_isNarrowWedgeMildSheSolution zero_lt_one zero_lt_one hJ 1
  obtain ⟨c_det, hc_det, C_tail, hC_tail, hbump⟩ :=
    exists_narrowWedge_small_time_bump_event.{0} zero_lt_one zero_lt_one hJ 1 hZ_nw
  exact ⟨Ω, hnt, mΩ, μ, ℱ, W, J, Z_nw, c_det, C_tail, hJ, hZ_nw, hc_det, hC_tail, hbump⟩

/-- **Sharpness (under standard Lean axioms) Witness**: dropping the narrow-wedge initial condition
to $z_0 \equiv 0$
yields the zero mild SHE solution $Z \equiv 0$, which fails `IsNarrowWedgeMildSheSolution` and
violates every positive lower barrier $c_1 > 0$ on $[-\sqrt{\alpha t_1}, \sqrt{\alpha t_1}]$ at
every $t_1 \in (0, T]$. -/
theorem not_narrowWedge_small_time_barrier_zero
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} {ℱ : Filtration ℝ mΩ}
    {T : ℝ} {W : (ℝ × ℝ → ℝ) → Ω → ℝ} {J : (ℝ × ℝ → Ω → ℝ) → Ω → ℝ}
    {α : ℝ} (hα : 0 < α) (hT : 0 < T) (hJ : IsLineWalshIntegralFor μ ℱ T W J) (lam : ℝ) :
    IsWholeLineMildSheSolution μ ℱ T J α lam 0 0 ∧
      ¬ IsNarrowWedgeMildSheSolution μ ℱ T J α lam 0 ∧
      ∀ (t₁ : Ioc (0 : ℝ) T) {c₁ : ℝ}, 0 < c₁ →
        let r₁ : ℝ := Real.sqrt (α * t₁.1)
        ¬ ∀ x ∈ Icc (-r₁) r₁,
          c₁ ≤ restrictContinuousToPos T (0 : C(Icc (0 : ℝ) T, C(ℝ, ℝ))) t₁ x := by
  have : IsProbabilityMeasure μ := hJ.whiteNoise.isProbabilityMeasure
  refine ⟨isWholeLineMildSheSolution_zero_init hJ, fun hnw ↦ ?_, fun t₁ {c₁} hc₁ ↦ ?_⟩
  · let tT : Ioc (0 : ℝ) T := ⟨T, hT, le_rfl⟩
    have h0_int : lineNarrowWedgeMildIntegrand α lam (0 : Ω → C(Ioc (0 : ℝ) T, C(ℝ, ℝ))) tT 0 =
        0 := by
      ext sz ω
      simp [lineNarrowWedgeMildIntegrand_def]
    have hmild := (hnw.mild_eq tT 0).2
    rw [h0_int] at hmild
    obtain ⟨ω, h1, h2⟩ := (hmild.and hJ.map_zero_ae_eq).exists
    change (0 : ℝ) = lineHeatKernel α tT.1 0 + J 0 ω at h1
    rw [h2, Pi.zero_apply, add_zero] at h1
    exact (lineHeatKernel_pos hα hT 0).ne h1
  · intro r₁ hbar
    have h0 : (0 : ℝ) ∈ Icc (-r₁) r₁ :=
      ⟨neg_nonpos.mpr (Real.sqrt_nonneg _), Real.sqrt_nonneg _⟩
    have hle := hbar 0 h0
    simp only [restrictContinuousToPos_apply, ContinuousMap.zero_apply] at hle
    linarith

end StandardAxiomsWitnesses

end ProbabilityTheory.SheCore
