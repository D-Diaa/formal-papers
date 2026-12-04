/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.Calculus.BumpFunction.Normed
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.LocallyConvex.WeakSpace
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Topology.Sets.Opens

import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Normed.Module.DoubleDual
import Mathlib.Analysis.Normed.Operator.BanachSteinhaus
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import TauCeti.MeasureTheory.Function.Lp.DominatedConvergence
import TauCeti.MeasureTheory.Function.Lp.Translation

/-!
# Time-Step Interpolation, Monotone Modulus Transfer, and Space–Time Translation Estimates

Foundational machinery for nonlinear space–time compactness on cylindrical domains
`Q = (0, T) × U ⊆ ℝ × EuclideanSpace ℝ (Fin d)` under standard Lean axioms:

1. Uniform continuity and quantitative `L¹` modulus transfer for bounded continuous monotone
   nonlinearities `β : ℝ → ℝ`.
2. Minty's monotone limit identification theorem (`L²`-weak × `L²`/`L¹`/a.e.-strong).
3. Strict time partitions (`PaperLib.PDE.IsTimeGrid`), time steps (`PaperLib.PDE.dt`,
   `PaperLib.PDE.maxDt`), piecewise-constant space–time interpolation
   (`PaperLib.PDE.timeStepInterp`), and the exact discrete step-crossing identity.
4. Spatial and dual-driven temporal `L¹` translation estimates
   (`PaperLib.PDE.tendsto_iSup_setIntegral_abs_comp_add_sub_of_bound`,
   `PaperLib.PDE.spatial_trans_s_le`, `PaperLib.PDE.temporal_trans_s_le`).

## Main declarations

* `PaperLib.PDE.uniformContinuous_of_continuous_of_monotone_of_bdd`,
  `PaperLib.PDE.abs_comp_sub_le_of_uniformContinuous_of_bdd`,
  `PaperLib.PDE.integral_abs_comp_sub_le_of_uniformContinuous_of_bdd`: uniform continuity and
  quantitative `L¹` modulus transfer for bounded continuous monotone `β : ℝ → ℝ`.
* `PaperLib.PDE.tendsto_inner_of_tendsto_of_toWeakSpace`,
  `PaperLib.PDE.ae_eq_comp_of_tendsto_toWeakSpace_of_tendsto_Lp`,
  `PaperLib.PDE.ae_eq_comp_of_tendsto_toWeakSpace_of_ae_tendsto`,
  `PaperLib.PDE.ae_eq_comp_of_tendsto_toWeakSpace_of_tendsto_L1`: Minty's monotone limit
  identification theorem.
* `PaperLib.PDE.IsTimeGrid`, `PaperLib.PDE.dt`, `PaperLib.PDE.maxDt`,
  `PaperLib.PDE.timeStepInterp`, `PaperLib.PDE.timeStepInterp_sub_shift_eq_sum`: time partitions,
  piecewise-constant interpolation, and exact interior step-crossing telescoping identity.
* `PaperLib.PDE.tendsto_iSup_setIntegral_abs_comp_add_sub_of_bound`,
  `PaperLib.PDE.spatial_trans_s_le`, `PaperLib.PDE.temporal_trans_s_le`: spatial translation
  equicontinuity and mollified dual temporal translation estimates.

## References

* H. W. Alt and S. Luckhaus, *Quasilinear elliptic-parabolic differential equations*, Math. Z.
  183 (1983), no. 3, 311–341, doi:10.1007/bf01176474.
* B. Andreianov, C. Cancès, and A. Moussa, *A nonlinear time compactness result and applications
  to discretization of degenerate parabolic–elliptic PDEs*, J. Funct. Anal. 273 (2017), no. 12,
  3633–3670, doi:10.1016/j.jfa.2017.08.010.
* S. Bassetto, C. Cancès, G. Enchéry, and Q.-H. Tran, *On several numerical strategies to solve
  Richards' equation in heterogeneous media with finite volumes*, arXiv:2101.08077.
* H. Brezis, *Functional Analysis, Sobolev Spaces and Partial Differential Equations*, Springer
  New York, 2010, doi:10.1007/978-0-387-70914-7.
* G. M. Lieberman, *Second Order Parabolic Differential Equations*, World Scientific, 1996,
  doi:10.1142/3302.
* T. Roubíček, *Nonlinear Partial Differential Equations with Applications*, Springer Basel,
  2012, doi:10.1007/978-3-0348-0513-1.
* J. Simon, *Compact sets in the space $L^p(0,T; B)$*, Ann. Mat. Pura Appl. (4) 146 (1986),
  65–96, doi:10.1007/bf01762360.
* S. Sturm, *Existence of weak solutions of doubly nonlinear parabolic equations*, J. Math. Anal.
  Appl. 455 (2017), no. 1, 842–863, doi:10.1016/j.jmaa.2017.06.024.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set TopologicalSpace Topology
open scoped Convolution ENNReal Pointwise Topology

namespace PaperLib.PDE

open TauCeti

/-! ### Bounded continuous monotone functions, modulus transfer, and Minty's trick -/

section MonotoneModulus

/-- A bounded continuous monotone function `β : ℝ → ℝ` is uniformly continuous on all of `ℝ`. -/
theorem uniformContinuous_of_continuous_of_monotone_of_bdd {β : ℝ → ℝ}
    (hcont : Continuous β) (hmono : Monotone β) {M : ℝ} (hbdd : ∀ r, |β r| ≤ M) :
    UniformContinuous β := by
  have hTop : Tendsto β atTop (𝓝 (⨆ r, β r)) :=
    tendsto_atTop_ciSup hmono ⟨M, by rintro _ ⟨r, rfl⟩; exact (abs_le.mp (hbdd r)).2⟩
  have hBot : Tendsto β atBot (𝓝 (⨅ r, β r)) :=
    tendsto_atBot_ciInf hmono ⟨-M, by rintro _ ⟨r, rfl⟩; exact (abs_le.mp (hbdd r)).1⟩
  rw [Metric.uniformContinuous_iff]
  intro ε hε
  obtain ⟨R₁, hR₁⟩ := eventually_atTop.mp (hTop.eventually (ball_mem_nhds _ (half_pos hε)))
  obtain ⟨R₂, hR₂⟩ := eventually_atBot.mp (hBot.eventually (ball_mem_nhds _ (half_pos hε)))
  set R : ℝ := max (R₁ + 1) (-R₂ + 1)
  have hR₁_le : R₁ + 1 ≤ R := le_max_left _ _
  have hR₂_le : -R ≤ R₂ - 1 := by linarith [le_max_right (R₁ + 1) (-R₂ + 1)]
  obtain ⟨δ₁, hδ₁, hmod⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_Icc (a := -(R + 1)) (b := R + 1)).uniformContinuousOn_of_continuous
      hcont.continuousOn) ε hε
  refine ⟨min δ₁ 1, lt_min hδ₁ zero_lt_one, fun x y hxy ↦ ?_⟩
  rw [Real.dist_eq] at hxy
  have hxy1 : |x - y| < 1 := lt_of_lt_of_le hxy (min_le_right _ _)
  rcases le_or_gt R x with hx | hx
  · exact (dist_triangle_right (β x) (β y) (⨆ r, β r)).trans_lt
      (by linarith [hR₁ x (by linarith), hR₁ y (by linarith [(abs_lt.mp hxy1).2])])
  · rcases le_or_gt x (-R) with hx' | hx'
    · exact (dist_triangle_right (β x) (β y) (⨅ r, β r)).trans_lt
        (by linarith [hR₂ x (by linarith), hR₂ y (by linarith [(abs_lt.mp hxy1).1])])
    · exact hmod x ⟨by linarith, by linarith⟩ y
        ⟨by linarith [(abs_lt.mp hxy1).2], by linarith [(abs_lt.mp hxy1).1]⟩
        (by rw [Real.dist_eq]; exact lt_of_lt_of_le hxy (min_le_left _ _))

/-- Pointwise quantitative modulus transfer for a bounded function `β : ℝ → ℝ`: if `|a - b| < δ`
implies `|β a - β b| < η`, then `|β a - β b| ≤ η + (2 * max M 0 / δ) * |a - b|` everywhere. -/
theorem abs_comp_sub_le_of_uniformContinuous_of_bdd {β : ℝ → ℝ} {M η δ : ℝ}
    (hM : ∀ r, |β r| ≤ M) (hη : 0 ≤ η) (hδ : 0 < δ)
    (hmod : ∀ a b, |a - b| < δ → |β a - β b| < η) (a b : ℝ) :
    |β a - β b| ≤ η + (2 * max M 0 / δ) * |a - b| := by
  by_cases hab : |a - b| < δ
  · exact (hmod a b hab).le.trans (le_add_of_nonneg_right (by positivity))
  · calc |β a - β b| ≤ 2 * max M 0 := (abs_sub _ _).trans
          (by linarith [(hM a).trans (le_max_left M 0), (hM b).trans (le_max_left M 0)])
      _ = (2 * max M 0 / δ) * δ := by field_simp
      _ ≤ (2 * max M 0 / δ) * |a - b| := by gcongr; exact not_lt.mp hab
      _ ≤ η + (2 * max M 0 / δ) * |a - b| := le_add_of_nonneg_left hη

/-- Finite-measure `L¹` quantitative modulus transfer for a bounded uniformly continuous
nonlinearity `β : ℝ → ℝ`. -/
theorem integral_abs_comp_sub_le_of_uniformContinuous_of_bdd {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsFiniteMeasure μ] {β : ℝ → ℝ} (hβ : UniformContinuous β) {M : ℝ}
    (hM : ∀ r, |β r| ≤ M) {η : ℝ} (hη : 0 < η) :
    ∃ C ≥ 0, ∀ {f g : α → ℝ}, AEStronglyMeasurable f μ → AEStronglyMeasurable g μ →
      Integrable (fun x ↦ f x - g x) μ →
      ∫ x, |β (f x) - β (g x)| ∂μ ≤ η * μ.real univ + C * ∫ x, |f x - g x| ∂μ := by
  obtain ⟨δ, hδ, hmod⟩ := Metric.uniformContinuous_iff.mp hβ η hη
  refine ⟨2 * max M 0 / δ, by positivity, fun {f g} hf hg hfg ↦ ?_⟩
  have hint_rhs : Integrable (fun x ↦ η + (2 * max M 0 / δ) * |f x - g x|) μ :=
    (integrable_const η).add (hfg.abs.const_mul _)
  have hle : ∀ x, |β (f x) - β (g x)| ≤ η + (2 * max M 0 / δ) * |f x - g x| := fun x ↦
    abs_comp_sub_le_of_uniformContinuous_of_bdd hM hη.le hδ
      (fun a b hab ↦ by simpa [Real.dist_eq] using hmod (by simpa [Real.dist_eq] using hab))
      (f x) (g x)
  calc ∫ x, |β (f x) - β (g x)| ∂μ
      ≤ ∫ x, (η + (2 * max M 0 / δ) * |f x - g x|) ∂μ := integral_mono
          (hint_rhs.mono' (((hβ.continuous.comp_aestronglyMeasurable hf).sub
            (hβ.continuous.comp_aestronglyMeasurable hg)).norm)
            (Eventually.of_forall fun x ↦ by rw [Real.norm_of_nonneg (abs_nonneg _)]; exact hle x))
          hint_rhs hle
    _ = η * μ.real univ + (2 * max M 0 / δ) * ∫ x, |f x - g x| ∂μ := by
        rw [integral_add (integrable_const η) (hfg.abs.const_mul _),
          integral_const, smul_eq_mul, mul_comm (μ.real univ) η, integral_const_mul]

end MonotoneModulus

section Minty

/-- Strong–weak inner product convergence in a real Hilbert space: if `v m → v` strongly and
`u m → u` weakly (`toWeakSpace ℝ H`), then `⟪v m, u m⟫_ℝ → ⟪v, u⟫_ℝ`. -/
theorem tendsto_inner_of_tendsto_of_toWeakSpace {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {v : ℕ → H} {v₀ : H}
    (hv : Tendsto v atTop (𝓝 v₀)) {u : ℕ → H} {u₀ : H}
    (hu : Tendsto (fun m ↦ toWeakSpace ℝ H (u m)) atTop (𝓝 (toWeakSpace ℝ H u₀))) :
    Tendsto (fun m ↦ inner ℝ (v m) (u m)) atTop (𝓝 (inner ℝ v₀ u₀)) := by
  have heval : ∀ φ : StrongDual ℝ H, Tendsto (fun m ↦ φ (u m)) atTop (𝓝 (φ u₀)) := fun φ ↦
    (WeakBilin.eval_continuous (topDualPairing ℝ H).flip φ).tendsto _ |>.comp hu
  obtain ⟨R, hR⟩ := banach_steinhaus
    (g := fun m ↦ NormedSpace.inclusionInDoubleDual ℝ (E := H) (u m)) (fun φ : StrongDual ℝ H ↦ by
      obtain ⟨C, hC⟩ := (Metric.isBounded_range_of_tendsto _ (heval φ)).subset_closedBall 0
      exact ⟨C, fun m ↦ by simpa [mem_closedBall, dist_zero_right] using hC (mem_range_self m)⟩)
  have h1 : Tendsto (fun m ↦ inner ℝ (v m - v₀) (u m)) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr (tendsto_of_tendsto_of_tendsto_of_le_of_le
      tendsto_const_nhds
      (((tendsto_iff_norm_sub_tendsto_zero.mp hv).mul_const R).trans (by rw [zero_mul]))
      (fun _ ↦ norm_nonneg _) fun m ↦ (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left
        (((NormedSpace.inclusionInDoubleDualLi ℝ (E := H)).norm_map (u m)).symm.trans_le (hR m))
        (norm_nonneg _)))
  simpa only [zero_add] using
    (h1.add (by simpa using heval (innerSL ℝ v₀))).congr fun m ↦ by rw [inner_sub_left]; ring

private lemma memLp_comp_of_bdd {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {β : ℝ → ℝ} (hβ : Continuous β) {M : ℝ} (hM : ∀ r, |β r| ≤ M)
    {f : α → ℝ} (hf : AEStronglyMeasurable f μ) : MemLp (fun z ↦ β (f z)) 2 μ :=
  MemLp.of_bound (hβ.comp_aestronglyMeasurable hf) (max M 0)
    (Eventually.of_forall fun z ↦ by
      simpa [Real.norm_eq_abs] using (hM (f z)).trans (le_max_left M 0))

/-- **Minty's monotone limit identification theorem** on a finite-measure space `(α, μ)`:
if `u m → u` weakly in `L²(μ)`, `β : ℝ → ℝ` is continuous, monotone, and bounded, and
`S m → S` strongly in `L²(μ)` where `S m =ᵐ[μ] β ∘ u m`, then `S =ᵐ[μ] β ∘ u`. -/
theorem ae_eq_comp_of_tendsto_toWeakSpace_of_tendsto_Lp {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsFiniteMeasure μ] {u : ℕ → Lp ℝ 2 μ} {u₀ : Lp ℝ 2 μ}
    (hu : Tendsto (fun m ↦ toWeakSpace ℝ (Lp ℝ 2 μ) (u m)) atTop
      (𝓝 (toWeakSpace ℝ (Lp ℝ 2 μ) u₀)))
    {β : ℝ → ℝ} (hcont : Continuous β) (hmono : Monotone β) {M : ℝ} (hM : ∀ r, |β r| ≤ M)
    {S : ℕ → Lp ℝ 2 μ} {S₀ : Lp ℝ 2 μ} (hS : Tendsto S atTop (𝓝 S₀))
    (hSu : ∀ m, (S m : α → ℝ) =ᵐ[μ] fun z ↦ β (u m z)) :
    (S₀ : α → ℝ) =ᵐ[μ] fun z ↦ β (u₀ z) := by
  have hBu₀_mem := memLp_comp_of_bdd hcont hM (Lp.aestronglyMeasurable u₀)
  let Bu₀ : Lp ℝ 2 μ := hBu₀_mem.toLp _
  have hmono_ineq : ∀ w : Lp ℝ 2 μ, 0 ≤ inner ℝ (S₀ - (memLp_comp_of_bdd hcont hM
      (Lp.aestronglyMeasurable w)).toLp _) (u₀ - w) := fun w ↦ by
    have hBw_mem := memLp_comp_of_bdd hcont hM (Lp.aestronglyMeasurable w)
    set Bw : Lp ℝ 2 μ := hBw_mem.toLp _
    have hweak : Tendsto (fun m ↦ toWeakSpace ℝ (Lp ℝ 2 μ) (u m - w)) atTop
        (𝓝 (toWeakSpace ℝ (Lp ℝ 2 μ) (u₀ - w))) := by rw [map_sub]; exact hu.sub_const _
    refine ge_of_tendsto (tendsto_inner_of_tendsto_of_toWeakSpace (hS.sub_const Bw) hweak)
      (Eventually.of_forall fun m ↦ ?_)
    rw [MeasureTheory.L2.inner_def]
    refine integral_nonneg_of_ae ?_
    filter_upwards [Lp.coeFn_sub (S m) Bw, Lp.coeFn_sub (u m) w, hSu m, hBw_mem.coeFn_toLp]
      with z h1 h2 h3 h4
    rw [RCLike.inner_apply, conj_trivial, h1, h2, Pi.sub_apply, Pi.sub_apply, h3, h4, mul_comm]
    rcases le_total (u m z) (w z) with hle | hle
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (hmono hle)) (sub_nonpos.mpr hle)
    · exact mul_nonneg (sub_nonneg.mpr (hmono hle)) (sub_nonneg.mpr hle)
  let ψ : Lp ℝ 2 μ := Bu₀ - S₀
  have hε_pos : ∀ ε : ℝ, 0 < ε → 0 ≤ ∫ z, (S₀ z - β (u₀ z - ε * ψ z)) * ψ z ∂μ := fun ε hε ↦ by
    set w : Lp ℝ 2 μ := u₀ - ε • ψ
    have hBw_mem := memLp_comp_of_bdd hcont hM (Lp.aestronglyMeasurable w)
    have h0 := hmono_ineq w
    rw [show u₀ - w = ε • ψ by simp [w], inner_smul_right] at h0
    have h1 : 0 ≤ inner ℝ (S₀ - hBw_mem.toLp _) ψ := nonneg_of_mul_nonneg_right h0 hε
    rw [MeasureTheory.L2.inner_def] at h1
    refine h1.trans_eq (integral_congr_ae ?_)
    filter_upwards [Lp.coeFn_sub S₀ (hBw_mem.toLp _), hBw_mem.coeFn_toLp, Lp.coeFn_sub u₀ (ε • ψ),
      Lp.coeFn_smul ε ψ] with z hz1 hz2 hz3 hz4
    rw [RCLike.inner_apply, conj_trivial, hz1, Pi.sub_apply, hz2, hz3, Pi.sub_apply, hz4,
      Pi.smul_apply, smul_eq_mul]; ring
  have hlim_int : Tendsto (fun ε : ℝ ↦ ∫ z, (S₀ z - β (u₀ z - ε * ψ z)) * ψ z ∂μ)
      (𝓝[>] 0) (𝓝 (∫ z, (S₀ z - β (u₀ z)) * ψ z ∂μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun z ↦ (|S₀ z| + max M 0) * |ψ z|) (Eventually.of_forall fun ε ↦
        ((Lp.aestronglyMeasurable S₀).sub (hcont.comp_aestronglyMeasurable
          ((Lp.aestronglyMeasurable u₀).sub ((Lp.aestronglyMeasurable ψ).const_smul ε)))).mul
          (Lp.aestronglyMeasurable ψ))
      (Eventually.of_forall fun ε ↦ Eventually.of_forall fun z ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul_of_nonneg_right
          ((abs_sub _ _).trans (by linarith [(hM (u₀ z - ε * ψ z)).trans (le_max_left M 0)]))
          (abs_nonneg _))
      (((Lp.memLp S₀).abs.add (memLp_const _)).integrable_mul (Lp.memLp ψ).abs)
      (Eventually.of_forall fun z ↦ ?_)
    have harg : Tendsto (fun ε : ℝ ↦ u₀ z - ε * ψ z) (𝓝[>] 0) (𝓝 (u₀ z)) := by
      simpa using ((tendsto_const_nhds (x := u₀ z)).sub
        (tendsto_id.mul_const (ψ z))).mono_left (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)
    exact (tendsto_const_nhds.sub (hcont.continuousAt.tendsto.comp harg)).mul_const (ψ z)
  have hle_zero := ge_of_tendsto hlim_int (Eventually.mono self_mem_nhdsWithin hε_pos)
  have hint_sq : Integrable (fun z ↦ (S₀ z - β (u₀ z)) ^ 2) μ :=
    ((Lp.memLp S₀).sub hBu₀_mem).integrable_sq
  have heq_neg : ∫ z, (S₀ z - β (u₀ z)) * ψ z ∂μ = -∫ z, (S₀ z - β (u₀ z)) ^ 2 ∂μ := by
    rw [← integral_neg]; refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub Bu₀ S₀, hBu₀_mem.coeFn_toLp] with z hz1 hz2
    simp only [ψ, hz1, Pi.sub_apply, hz2, Bu₀]; ring
  filter_upwards [(integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) hint_sq).mp
    (le_antisymm (by linarith) (integral_nonneg fun _ ↦ sq_nonneg _))] with z hz
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp hz)

/-- Minty's monotone limit identification theorem from pointwise a.e. convergence of `s m`. -/
theorem ae_eq_comp_of_tendsto_toWeakSpace_of_ae_tendsto {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsFiniteMeasure μ] {u : ℕ → Lp ℝ 2 μ} {u₀ : Lp ℝ 2 μ}
    (hu : Tendsto (fun m ↦ toWeakSpace ℝ (Lp ℝ 2 μ) (u m)) atTop
      (𝓝 (toWeakSpace ℝ (Lp ℝ 2 μ) u₀)))
    {β : ℝ → ℝ} (hcont : Continuous β) (hmono : Monotone β) {M : ℝ} (hM : ∀ r, |β r| ≤ M)
    {s : ℕ → α → ℝ} {s₀ : α → ℝ}
    (hs_meas : ∀ m, AEStronglyMeasurable (s m) μ)
    (hs_eq : ∀ m, s m =ᵐ[μ] fun z ↦ β (u m z))
    (hs_ae : ∀ᵐ z ∂μ, Tendsto (fun m ↦ s m z) atTop (𝓝 (s₀ z))) :
    s₀ =ᵐ[μ] fun z ↦ β (u₀ z) := by
  have hs_bdd : ∀ m, ∀ᵐ z ∂μ, |s m z| ≤ max M 0 := fun m ↦
    (hs_eq m).mono fun z hz ↦ by rw [hz]; exact (hM _).trans (le_max_left M 0)
  have hs₀_bdd : ∀ᵐ z ∂μ, |s₀ z| ≤ max M 0 := by
    filter_upwards [hs_ae, ae_all_iff.mpr hs_bdd] with z hz1 hz2
    exact le_of_tendsto hz1.abs (Eventually.of_forall hz2)
  have hs_mem : ∀ m, MemLp (s m) 2 μ := fun m ↦ MemLp.of_bound (hs_meas m) (max M 0) (hs_bdd m)
  have hs₀_mem : MemLp s₀ 2 μ :=
    MemLp.of_bound (aestronglyMeasurable_of_tendsto_ae atTop hs_meas hs_ae) (max M 0) hs₀_bdd
  have hs_L2 : Tendsto (fun m ↦ (hs_mem m).toLp (s m)) atTop (𝓝 (hs₀_mem.toLp s₀)) := by
    rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm']
    exact (TauCeti.tendsto_eLpNorm_sub_of_ae_tendsto (G := ℝ) (C := 2) ENNReal.ofNat_ne_top
      (Eventually.of_forall hs_meas) (memLp_const (max M 0))
      (Eventually.of_forall fun m ↦ by
        filter_upwards [hs_bdd m, hs₀_bdd] with z hz1 hz2
        rw [Real.eNorm_eq_ofReal_abs, Real.eNorm_eq_ofReal_abs, ENNReal.coe_ofNat,
          ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul zero_le_two]
        exact ENNReal.ofReal_le_ofReal ((abs_sub _ _).trans (by
          rw [abs_of_nonneg (le_max_right M 0)]; linarith)))
      hs_ae).congr fun m ↦ eLpNorm_congr_ae ((hs_mem m).coeFn_toLp.sub hs₀_mem.coeFn_toLp).symm
  exact hs₀_mem.coeFn_toLp.symm.trans (ae_eq_comp_of_tendsto_toWeakSpace_of_tendsto_Lp
    hu hcont hmono hM hs_L2 fun m ↦ (hs_mem m).coeFn_toLp.trans (hs_eq m))

/-- Minty's monotone limit identification theorem from strong `L¹(μ)` convergence of `s m`
(with `s m =ᵐ[μ] β ∘ u m`). -/
theorem ae_eq_comp_of_tendsto_toWeakSpace_of_tendsto_L1 {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsFiniteMeasure μ] {u : ℕ → Lp ℝ 2 μ} {u₀ : Lp ℝ 2 μ}
    (hu : Tendsto (fun m ↦ toWeakSpace ℝ (Lp ℝ 2 μ) (u m)) atTop
      (𝓝 (toWeakSpace ℝ (Lp ℝ 2 μ) u₀)))
    {β : ℝ → ℝ} (hcont : Continuous β) (hmono : Monotone β) {M : ℝ} (hM : ∀ r, |β r| ≤ M)
    {s : ℕ → α → ℝ} {s₀ : α → ℝ}
    (hs_meas : ∀ m, AEStronglyMeasurable (s m) μ)
    (hs_eq : ∀ m, s m =ᵐ[μ] fun z ↦ β (u m z))
    (hs_L1 : Tendsto (fun m ↦ eLpNorm (s m - s₀) 1 μ) atTop (𝓝 0)) :
    s₀ =ᵐ[μ] fun z ↦ β (u₀ z) := by
  obtain ⟨φ, hφ_mono, hφ_ae⟩ :=
    (tendstoInMeasure_of_tendsto_eLpNorm one_ne_zero hs_L1).exists_seq_tendsto_ae
  exact ae_eq_comp_of_tendsto_toWeakSpace_of_ae_tendsto (hu.comp hφ_mono.tendsto_atTop)
    hcont hmono hM (fun k ↦ hs_meas (φ k)) (fun k ↦ hs_eq (φ k)) hφ_ae

end Minty

/-! ### Time grids and piecewise-constant space–time interpolation -/

section TimeGrid

/-- A strict partition `0 = t₀ < t₁ < ... < t_N = T` of `[0, T]` with `0 < N`. -/
structure IsTimeGrid (T : ℝ) (N : ℕ) (tGrid : Fin (N + 1) → ℝ) : Prop where
  /-- The number of time subintervals is positive. -/
  pos_N : 0 < N
  /-- The initial grid node is `0`. -/
  zero_eq : tGrid 0 = 0
  /-- The final grid node is `T`. -/
  last_eq : tGrid (Fin.last N) = T
  /-- The grid nodes are strictly increasing. -/
  strictMono : StrictMono tGrid

/-- Characterization of `IsTimeGrid T N tGrid`. -/
@[grind =]
theorem isTimeGrid_iff {T : ℝ} {N : ℕ} {tGrid : Fin (N + 1) → ℝ} :
    IsTimeGrid T N tGrid ↔
      0 < N ∧ tGrid 0 = 0 ∧ tGrid (Fin.last N) = T ∧ StrictMono tGrid :=
  ⟨fun h ↦ ⟨h.pos_N, h.zero_eq, h.last_eq, h.strictMono⟩,
   fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h1, h2, h3, h4⟩⟩

/-- Any strict time grid of `[0, T]` forces `0 < T`. -/
lemma IsTimeGrid.pos_T {T : ℝ} {N : ℕ} {tGrid : Fin (N + 1) → ℝ}
    (ht : IsTimeGrid T N tGrid) : 0 < T := by
  rw [← ht.zero_eq, ← ht.last_eq]
  exact ht.strictMono (by simpa [Fin.lt_def] using ht.pos_N)

/-- Every grid node of `IsTimeGrid T N tGrid` lies in `[0, T]`. -/
lemma IsTimeGrid.mem_Icc {T : ℝ} {N : ℕ} {tGrid : Fin (N + 1) → ℝ}
    (ht : IsTimeGrid T N tGrid) (j : Fin (N + 1)) : tGrid j ∈ Icc 0 T :=
  ⟨ht.zero_eq ▸ ht.strictMono.monotone (Fin.zero_le j),
   ht.last_eq ▸ ht.strictMono.monotone (Fin.le_last j)⟩

/-- Every interior grid node `0 < j < N` lies in `(0, T)`. -/
lemma IsTimeGrid.mem_Ioo {T : ℝ} {N : ℕ} {tGrid : Fin (N + 1) → ℝ}
    (ht : IsTimeGrid T N tGrid) {j : Fin (N + 1)} (hj0 : 0 < j) (hjN : j < Fin.last N) :
    tGrid j ∈ Ioo 0 T :=
  ⟨ht.zero_eq ▸ ht.strictMono hj0, ht.last_eq ▸ ht.strictMono hjN⟩

/-- Time-step size `tGrid (n + 1) - tGrid n` on interval `n : Fin N`. -/
@[expose] def dt {N : ℕ} (tGrid : Fin (N + 1) → ℝ) (n : Fin N) : ℝ :=
  tGrid n.succ - tGrid n.castSucc

/-- Unfolding formula for `dt`. -/
theorem dt_def {N : ℕ} (tGrid : Fin (N + 1) → ℝ) (n : Fin N) :
    dt tGrid n = tGrid n.succ - tGrid n.castSucc := rfl

/-- Each time step of a strict time grid is strictly positive. -/
lemma dt_pos {T : ℝ} {N : ℕ} {tGrid : Fin (N + 1) → ℝ}
    (ht : IsTimeGrid T N tGrid) (n : Fin N) : 0 < dt tGrid n :=
  sub_pos.mpr (ht.strictMono Fin.castSucc_lt_succ)

/-- The time steps of a partition of `[0, T]` sum to `T`. -/
lemma sum_dt_eq {T : ℝ} {N : ℕ} {tGrid : Fin (N + 1) → ℝ}
    (ht : IsTimeGrid T N tGrid) : ∑ n : Fin N, dt tGrid n = T := by
  let f : ℕ → ℝ := fun j ↦ if h : j ≤ N then tGrid ⟨j, Nat.lt_succ_of_le h⟩ else 0
  simp_rw [show ∀ n : Fin N, dt tGrid n = f (n.1 + 1) - f n.1 from fun n ↦ by
    simp [f, dt_def, Nat.succ_le_of_lt n.2, n.2.le]; rfl]
  rw [Fin.sum_univ_eq_sum_range (fun j ↦ f (j + 1) - f j), Finset.sum_range_sub]
  simp only [f, Nat.le_refl, ↓reduceDIte, Nat.zero_le]
  rw [show (⟨N, Nat.lt_succ_self N⟩ : Fin (N + 1)) = Fin.last N from rfl,
    show (⟨0, Nat.zero_lt_succ N⟩ : Fin (N + 1)) = 0 from rfl, ht.last_eq, ht.zero_eq, sub_zero]

/-- Maximum time step of a grid `tGrid : Fin (N + 1) → ℝ`. -/
@[expose] def maxDt {N : ℕ} (tGrid : Fin (N + 1) → ℝ) : ℝ :=
  sSup (range (dt tGrid))

/-- Unfolding formula for `maxDt`. -/
theorem maxDt_def {N : ℕ} (tGrid : Fin (N + 1) → ℝ) :
    maxDt tGrid = sSup (range (dt tGrid)) := rfl

/-- Every time step is bounded above by `maxDt`. -/
lemma dt_le_maxDt {N : ℕ} {tGrid : Fin (N + 1) → ℝ} (n : Fin N) :
    dt tGrid n ≤ maxDt tGrid :=
  le_csSup (Set.finite_range _).bddAbove (mem_range_self n)

/-- Upper bound criterion for `maxDt` on a valid time grid. -/
lemma maxDt_le {T : ℝ} {N : ℕ} {tGrid : Fin (N + 1) → ℝ}
    (ht : IsTimeGrid T N tGrid) {c : ℝ} (hc : ∀ n : Fin N, dt tGrid n ≤ c) :
    maxDt tGrid ≤ c :=
  csSup_le ⟨dt tGrid ⟨0, ht.pos_N⟩, mem_range_self _⟩ (by rintro _ ⟨n, rfl⟩; exact hc n)

/-- The maximum time step of a valid time grid is strictly positive. -/
lemma maxDt_pos {T : ℝ} {N : ℕ} {tGrid : Fin (N + 1) → ℝ}
    (ht : IsTimeGrid T N tGrid) : 0 < maxDt tGrid :=
  (dt_pos ht ⟨0, ht.pos_N⟩).trans_le (dt_le_maxDt _)

/-- Every `t ∈ (0, T]` belongs to a unique grid subinterval `(tGrid n, tGrid (n + 1)]`. -/
lemma exists_mem_Ioc_of_mem_Ioc {T : ℝ} {N : ℕ} {tGrid : Fin (N + 1) → ℝ}
    (ht : IsTimeGrid T N tGrid) {t : ℝ} (htT : t ∈ Ioc 0 T) :
    ∃! n : Fin N, t ∈ Ioc (tGrid n.castSucc) (tGrid n.succ) := by
  have hex : ∃ k : Fin N, t ≤ tGrid k.succ := ⟨⟨N - 1, Nat.sub_lt ht.pos_N zero_lt_one⟩, by
    rw [show (⟨N - 1, Nat.sub_lt ht.pos_N zero_lt_one⟩ : Fin N).succ = Fin.last N from
      Fin.ext (Nat.sub_add_cancel ht.pos_N), ht.last_eq]; exact htT.2⟩
  classical
  let k : Fin N := Fin.find (fun j : Fin N ↦ t ≤ tGrid j.succ) hex
  have hk_le : t ≤ tGrid k.succ := Fin.find_spec hex
  have hk_gt : tGrid k.castSucc < t := by
    by_cases hk0 : k.1 = 0
    · rw [show k.castSucc = 0 from Fin.ext hk0, ht.zero_eq]; exact htT.1
    · let k' : Fin N := ⟨k.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) k.2⟩
      rw [show k.castSucc = k'.succ from
        Fin.ext (Nat.sub_add_cancel (Nat.pos_of_ne_zero hk0)).symm]
      exact lt_of_not_ge (Fin.find_min hex (Nat.sub_lt (Nat.pos_of_ne_zero hk0) zero_lt_one))
  refine ⟨k, ⟨hk_gt, hk_le⟩, fun j hj ↦ ?_⟩
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · linarith [hj.2, hk_gt, ht.strictMono.monotone (show j.succ ≤ k.castSucc by simpa [Fin.le_def])]
  · linarith [hj.1, hk_le, ht.strictMono.monotone (show k.succ ≤ j.castSucc by simpa [Fin.le_def])]

/-- Piecewise-constant space–time interpolation of `v : Fin N → E → ℝ` on `(0, T]`, taking value
`v n x` on `(tGrid n, tGrid (n + 1)] × E` and `0` outside `(0, T]`. -/
@[expose] def timeStepInterp {E : Type*} (N : ℕ) (tGrid : Fin (N + 1) → ℝ)
    (v : Fin N → E → ℝ) (p : ℝ × E) : ℝ :=
  ∑ n : Fin N, (Ioc (tGrid n.castSucc) (tGrid n.succ)).indicator (fun _ ↦ v n p.2) p.1

/-- Unfolding formula for `timeStepInterp`. -/
theorem timeStepInterp_def {E : Type*} (N : ℕ) (tGrid : Fin (N + 1) → ℝ)
    (v : Fin N → E → ℝ) (p : ℝ × E) :
    timeStepInterp N tGrid v p =
      ∑ n : Fin N, (Ioc (tGrid n.castSucc) (tGrid n.succ)).indicator (fun _ ↦ v n p.2) p.1 :=
  rfl

/-- Evaluation of `timeStepInterp` inside the `n`-th time subinterval. -/
theorem timeStepInterp_apply_of_mem {E : Type*} {T : ℝ} {N : ℕ} {tGrid : Fin (N + 1) → ℝ}
    (ht : IsTimeGrid T N tGrid) (v : Fin N → E → ℝ) {n : Fin N} {t : ℝ}
    (htn : t ∈ Ioc (tGrid n.castSucc) (tGrid n.succ)) (x : E) :
    timeStepInterp N tGrid v (t, x) = v n x := by
  have huniq := exists_mem_Ioc_of_mem_Ioc ht ⟨(ht.mem_Icc n.castSucc).1.trans_lt htn.1,
    htn.2.trans (ht.mem_Icc n.succ).2⟩
  refine (Finset.sum_eq_single n (fun j _ hj ↦ ?_) (by simp)).trans (by simp [htn])
  exact indicator_of_notMem (fun hj' ↦ hj (huniq.unique hj' htn)) _

/-- `timeStepInterp` vanishes outside `(0, T]`. -/
theorem timeStepInterp_apply_of_not_mem {E : Type*} {T : ℝ} {N : ℕ} {tGrid : Fin (N + 1) → ℝ}
    (ht : IsTimeGrid T N tGrid) (v : Fin N → E → ℝ) {t : ℝ} (ht0 : t ∉ Ioc 0 T) (x : E) :
    timeStepInterp N tGrid v (t, x) = 0 :=
  Finset.sum_eq_zero fun n _ ↦ indicator_of_notMem
    (fun h ↦ ht0 (Ioc_subset_Ioc (ht.mem_Icc n.castSucc).1 (ht.mem_Icc n.succ).2 h)) _

/-- Measurability of `timeStepInterp` on `(0, T) × U` from step-wise measurability on `U`. -/
lemma aestronglyMeasurable_timeStepInterp {E : Type*} [MeasureSpace E]
    [SigmaFinite (volume : Measure E)] {T : ℝ} {N : ℕ} (tGrid : Fin (N + 1) → ℝ)
    {v : Fin N → E → ℝ} {U : Set E}
    (hv : ∀ n, AEStronglyMeasurable (v n) (volume.restrict U)) :
    AEStronglyMeasurable (timeStepInterp N tGrid v) (volume.restrict (Ioo 0 T ×ˢ U)) := by
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
  refine (Finset.aestronglyMeasurable_fun_sum Finset.univ fun n _ ↦
    ((hv n).comp_snd).indicator (s := Ioc (tGrid n.castSucc) (tGrid n.succ) ×ˢ (univ : Set E))
      (measurableSet_Ioc.prod MeasurableSet.univ)).congr
      (Eventually.of_forall fun ⟨t, x⟩ ↦ Finset.sum_congr rfl fun n _ ↦ by
        by_cases h : t ∈ Ioc (tGrid n.castSucc) (tGrid n.succ) <;> simp [h])

/-- Uniform pointwise bound for `timeStepInterp` from a uniform step bound. -/
lemma timeStepInterp_abs_le {E : Type*} {T : ℝ} {N : ℕ} {tGrid : Fin (N + 1) → ℝ}
    (ht : IsTimeGrid T N tGrid) (v : Fin N → E → ℝ) {M : ℝ} (hM : ∀ n x, |v n x| ≤ M)
    (p : ℝ × E) : |timeStepInterp N tGrid v p| ≤ max M 0 := by
  by_cases hp : p.1 ∈ Ioc 0 T
  · obtain ⟨n, hn, _⟩ := exists_mem_Ioc_of_mem_Ioc ht hp
    rw [show p = (p.1, p.2) from rfl, timeStepInterp_apply_of_mem ht v hn]
    exact (hM n p.2).trans (le_max_left M 0)
  · rw [show p = (p.1, p.2) from rfl, timeStepInterp_apply_of_not_mem ht v hp, abs_zero]
    exact le_max_right M 0

/-- Composition commutes with `timeStepInterp` on `(0, T] × E`. -/
lemma timeStepInterp_comp_eq {E : Type*} {T : ℝ} {N : ℕ} {tGrid : Fin (N + 1) → ℝ}
    (ht : IsTimeGrid T N tGrid) (v : Fin N → E → ℝ) (β : ℝ → ℝ) {t : ℝ}
    (htT : t ∈ Ioc 0 T) (x : E) :
    timeStepInterp N tGrid (fun n y ↦ β (v n y)) (t, x) =
      β (timeStepInterp N tGrid v (t, x)) := by
  obtain ⟨n, hn, _⟩ := exists_mem_Ioc_of_mem_Ioc ht htT
  rw [timeStepInterp_apply_of_mem ht _ hn, timeStepInterp_apply_of_mem ht _ hn]

/-- Almost-everywhere composition identity for `timeStepInterp` on `(0, T) × U`. -/
lemma timeStepInterp_ae_eq_comp {d : ℕ} {U : Set (EuclideanSpace ℝ (Fin d))}
    (hU : MeasurableSet U) {T : ℝ} {N : ℕ} {tGrid : Fin (N + 1) → ℝ}
    (ht : IsTimeGrid T N tGrid) {uStep sStep : Fin N → EuclideanSpace ℝ (Fin d) → ℝ}
    {β : ℝ → ℝ} (hsStep : ∀ n, sStep n =ᵐ[volume.restrict U] fun x ↦ β (uStep n x)) :
    timeStepInterp N tGrid sStep =ᵐ[volume.restrict (Ioo 0 T ×ˢ U)]
      fun p ↦ β (timeStepInterp N tGrid uStep p) := by
  have hprod : ∀ᵐ p : ℝ × EuclideanSpace ℝ (Fin d)
      ∂((volume.restrict (Ioo 0 T)).prod (volume.restrict U)),
      ∀ n : Fin N, sStep n p.2 = β (uStep n p.2) :=
    Measure.quasiMeasurePreserving_snd.ae (ae_all_iff.mpr hsStep)
  rw [Measure.prod_restrict, ← Measure.volume_eq_prod] at hprod
  filter_upwards [hprod, ae_restrict_mem (measurableSet_Ioo.prod hU)] with ⟨t, x⟩ hx ⟨ht_mem, _⟩
  obtain ⟨n, hn, _⟩ := exists_mem_Ioc_of_mem_Ioc ht (Ioo_subset_Ioc_self ht_mem)
  simp only [timeStepInterp_apply_of_mem ht _ hn, hx n]

/-- Exact step-crossing identity for `0 < τ` and `t ∈ (τ, T]`: only interior jumps
`v (k + 1) x - v k x` at `tGrid (k + 1) ∈ (0, T)` appear, while the initial jump at `t = 0` drops
out completely. -/
theorem timeStepInterp_sub_shift_eq_sum {E : Type*} {T : ℝ} {N : ℕ} {tGrid : Fin (N + 1) → ℝ}
    (ht : IsTimeGrid T N tGrid) (v : Fin N → E → ℝ) {τ : ℝ} (hτ : 0 < τ)
    {t : ℝ} (htT : t ∈ Ioc τ T) (x : E) :
    timeStepInterp N tGrid v (t, x) - timeStepInterp N tGrid v (t - τ, x) =
      ∑ k : Fin (N - 1),
        (Ioc (tGrid ⟨k.1 + 1, by omega⟩) (tGrid ⟨k.1 + 1, by omega⟩ + τ)).indicator
          (fun _ ↦ v ⟨k.1 + 1, by omega⟩ x - v ⟨k.1, by omega⟩ x) t := by
  obtain ⟨n, hn, _⟩ := exists_mem_Ioc_of_mem_Ioc ht ⟨hτ.trans htT.1, htT.2⟩
  obtain ⟨m, hm, _⟩ := exists_mem_Ioc_of_mem_Ioc ht ⟨sub_pos.mpr htT.1, by linarith [htT.2, hτ]⟩
  rw [timeStepInterp_apply_of_mem ht v hn, timeStepInterp_apply_of_mem ht v hm]
  have hmn : m ≤ n := by
    by_contra hgt
    linarith [hn.2, hm.1, ht.strictMono.monotone
      (show n.succ ≤ m.castSucc by simpa [Fin.le_def] using lt_of_not_ge hgt), hτ]
  let w : ℕ → ℝ := fun j ↦ if h : j < N then v ⟨j, h⟩ x else 0
  have hind : ∀ k : Fin (N - 1),
      (Ioc (tGrid ⟨k.1 + 1, by omega⟩) (tGrid ⟨k.1 + 1, by omega⟩ + τ)).indicator
        (fun _ ↦ v ⟨k.1 + 1, by omega⟩ x - v ⟨k.1, by omega⟩ x) t =
      if m.1 ≤ k.1 ∧ k.1 < n.1 then w (k.1 + 1) - w k.1 else 0 := fun k ↦ by
    have hmem : t ∈ Ioc (tGrid ⟨k.1 + 1, by omega⟩) (tGrid ⟨k.1 + 1, by omega⟩ + τ) ↔
        m.1 ≤ k.1 ∧ k.1 < n.1 :=
      ⟨fun ⟨h1, h2⟩ ↦ by
        have hlt1 := ht.strictMono.lt_iff_lt.mp (h1.trans_le hn.2)
        have hlt2 := ht.strictMono.lt_iff_lt.mp (by linarith [hm.1, h2] :
          tGrid m.castSucc < tGrid ⟨k.1 + 1, by omega⟩)
        simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ] at hlt1 hlt2; omega,
      fun ⟨h1, h2⟩ ↦ ⟨(ht.strictMono.monotone
          (show (⟨k.1 + 1, by omega⟩ : Fin (N + 1)) ≤ n.castSucc by
            simp [Fin.le_def]; omega)).trans_lt hn.1,
        by linarith [hm.2, ht.strictMono.monotone (show m.succ ≤ ⟨k.1 + 1, by omega⟩ by
          simp [Fin.le_def]; omega)]⟩⟩
    by_cases h : m.1 ≤ k.1 ∧ k.1 < n.1
    · rw [indicator_of_mem (hmem.mpr h)]
      simp [h, w, show k.1 + 1 < N by omega, show k.1 < N by omega]
    · rw [indicator_of_notMem (mt hmem.mp h)]; simp [h]
  simp_rw [hind]
  rw [Fin.sum_univ_eq_sum_range (n := N - 1)
    (fun j ↦ if m.1 ≤ j ∧ j < n.1 then w (j + 1) - w j else 0), ← Finset.sum_filter,
    show (Finset.range (N - 1)).filter (fun j ↦ m.1 ≤ j ∧ j < n.1) = Finset.Ico m.1 n.1 by
      ext j; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
      exact ⟨fun ⟨_, h1, h2⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨by omega, h1, h2⟩⟩,
    Finset.sum_Ico_eq_sub _ (Fin.le_def.mp hmn), Finset.sum_range_sub, Finset.sum_range_sub]
  simp [w, n.2, m.2]

end TimeGrid

/-! ### Spatial and temporal translation estimates -/

section TranslationEstimates

private lemma exists_radius_add_closedBall_subset {E : Type*} [NormedAddCommGroup E]
    {K U : Set E} (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) :
    ∃ r : ℝ, 0 < r ∧ ∀ x ∈ K, ∀ z ∈ closedBall (0 : E) r, x + z ∈ U := by
  obtain ⟨V, hV, hKV⟩ := compact_open_separated_add_right hK hU hKU
  rcases Metric.mem_nhds_iff.mp hV with ⟨R, hR, hRV⟩
  exact ⟨R / 2, half_pos hR, fun x hx z hz ↦ hKV (Set.add_mem_add hx
    (hRV (mem_ball_zero_iff.mpr ((mem_closedBall_zero_iff.mp hz).trans_lt (half_lt_self hR)))))⟩

private lemma aestronglyMeasurable_comp_add_right_restrict {G : Type*} [MeasurableSpace G]
    [AddCommGroup G] [TopologicalSpace G] [BorelSpace G]
    [IsTopologicalAddGroup G] {μ : Measure G} [μ.IsAddHaarMeasure]
    {A B : Set G} {h : G} (hmap : MapsTo (· + h) A B)
    {f : G → ℝ} (hf : AEStronglyMeasurable f (μ.restrict B)) :
    AEStronglyMeasurable (fun x ↦ f (x + h)) (μ.restrict A) :=
  (hf.comp_quasiMeasurePreserving ((measurePreserving_add_right μ h).restrict_preimage_emb
    (measurableEmbedding_addRight h) B).quasiMeasurePreserving).mono_measure
    (Measure.restrict_mono hmap.subset_preimage le_rfl)

private lemma setIntegral_comp_add_right_le {G : Type*} [MeasurableSpace G] [AddCommGroup G]
    [TopologicalSpace G] [BorelSpace G]
    [IsTopologicalAddGroup G] {μ : Measure G} [μ.IsAddHaarMeasure]
    {A B : Set G} {h : G} (hmap : MapsTo (· + h) A B)
    {f : G → ℝ} (hf : IntegrableOn f B μ) (hf0 : ∀ x, 0 ≤ f x) :
    ∫ x in A, f (x + h) ∂μ ≤ ∫ x in B, f x ∂μ := by
  have hmp := (measurePreserving_add_right μ h).setIntegral_preimage_emb
    (measurableEmbedding_addRight h) f B
  have hpre := ((measurePreserving_add_right μ h).integrableOn_comp_preimage
    (measurableEmbedding_addRight h)).mpr hf
  exact (setIntegral_mono_set hpre (Eventually.of_forall fun _ ↦ hf0 _)
    (Eventually.of_forall fun _ hx ↦ hmap.subset_preimage hx)).trans_eq hmp

private lemma integrableOn_of_bdd {α : Type*} [MeasureSpace α] {A : Set α} (hA : volume A < ∞)
    {f : α → ℝ} (hf : AEStronglyMeasurable f (volume.restrict A)) {C : ℝ} (hC : ∀ x, |f x| ≤ C) :
    IntegrableOn f A volume :=
  (integrableOn_const hA.ne (C := C)).mono' hf
    (Eventually.of_forall fun x ↦ by rw [Real.norm_eq_abs]; exact hC x)

private lemma exists_delta_forall_lt_of_forall {G : Type*} [NormedAddCommGroup G] (m₀ : ℕ)
    {P : ℕ → G → Prop} (hcont : ∀ m < m₀, ∃ δ > 0, ∀ h : G, ‖h‖ < δ → P m h) :
    ∃ δ > 0, ∀ m < m₀, ∀ h : G, ‖h‖ < δ → P m h := by
  by_cases hm0 : m₀ = 0
  · exact ⟨1, zero_lt_one, fun m hm ↦ by omega⟩
  · choose δf hδf hPf using fun i : Fin m₀ ↦ hcont i.1 i.2
    have hne : (Finset.univ : Finset (Fin m₀)).Nonempty := ⟨⟨0, Nat.pos_of_ne_zero hm0⟩, by simp⟩
    exact ⟨Finset.univ.inf' hne δf, (Finset.lt_inf'_iff hne).2 fun i _ ↦ hδf i,
      fun m hm h hh ↦ hPf ⟨m, hm⟩ h (hh.trans_le (Finset.inf'_le δf (Finset.mem_univ ⟨m, hm⟩)))⟩

/-- Companion lemma deducing uniform interior spatial `L¹` translation equicontinuity on every
compact `K ⊆ U` from an asymptotic `O(‖ξ‖ + h m)` estimate with `h m → 0`. -/
theorem tendsto_iSup_setIntegral_abs_comp_add_sub_of_bound {d : ℕ}
    {U : Opens (EuclideanSpace ℝ (Fin d))} {T : ℝ}
    {u : ℕ → ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    (hu_mem : ∀ m, MemLp (u m) 1 (volume.restrict (Ioo 0 T ×ˢ (U : Set _))))
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK : IsCompact K) (hKU : K ⊆ (U : Set _))
    {C : ℝ} (hC : 0 ≤ C) {h : ℕ → ℝ} (hh : Tendsto h atTop (𝓝 0))
    (hbound : ∀ᶠ m in atTop, ∀ ξ : EuclideanSpace ℝ (Fin d),
      (∀ x ∈ K, x + ξ ∈ (U : Set _)) →
        ∫ p in Ioo 0 T ×ˢ K, |u m (p.1, p.2 + ξ) - u m p| ≤ C * (‖ξ‖ + h m)) :
    Tendsto (fun ξ : EuclideanSpace ℝ (Fin d) ↦
      ⨆ m : ℕ, ∫ p in Ioo 0 T ×ˢ K, |u m (p.1, p.2 + ξ) - u m p|) (𝓝 0) (𝓝 0) := by
  let E := EuclideanSpace ℝ (Fin d)
  let _ : Measure.IsAddHaarMeasure (volume : Measure (ℝ × E)) :=
    Measure.prod.instIsAddHaarMeasure _ _
  let Q : Set (ℝ × E) := Ioo 0 T ×ˢ (U : Set E)
  have hQ_meas : MeasurableSet Q := measurableSet_Ioo.prod U.isOpen.measurableSet
  obtain ⟨r₀, hr₀, hr₀U⟩ := exists_radius_add_closedBall_subset hK U.isOpen hKU
  rw [Metric.tendsto_nhds_nhds]
  intro ε hε
  obtain ⟨m₀, hm₀⟩ := eventually_atTop.mp hbound
  obtain ⟨m₁, hm₁⟩ := eventually_atTop.mp
    (hh.eventually (ball_mem_nhds 0 (div_pos hε (by positivity : (0 : ℝ) < 4 * (C + 1)))))
  obtain ⟨δ₀, hδ₀, hfin_bd⟩ := exists_delta_forall_lt_of_forall (max m₀ m₁)
    (P := fun m (ξ : E) ↦ ∫ p in Ioo 0 T ×ˢ K, |u m (p.1, p.2 + ξ) - u m p| ≤ ε / 2) fun m _ ↦ by
      let uInd : ℝ × E → ℝ := Q.indicator (u m)
      have hu_ind : MemLp uInd 1 volume := memLp_one_iff_integrable.mpr
        ((integrable_indicator_iff hQ_meas).mpr (memLp_one_iff_integrable.mp (hu_mem m)))
      have htend : Tendsto (fun ξ : E ↦
          (eLpNorm (fun p ↦ uInd (p + (0, ξ)) - uInd p) 1 volume).toReal) (𝓝 0) (𝓝 0) := by
        simpa only [Function.comp_def, id_eq, ENNReal.toReal_zero] using
          (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp
            ((hu_ind.tendsto_eLpNorm_comp_add_sub le_rfl ENNReal.one_ne_top).comp
              ((continuous_const.prodMk continuous_id).tendsto' 0 0 rfl))
      obtain ⟨δ, hδ, hδ_le⟩ := Metric.tendsto_nhds_nhds.mp htend (ε / 2) (half_pos hε)
      refine ⟨min δ r₀, lt_min hδ hr₀, fun ξ hξ ↦ ?_⟩
      have hξr : ξ ∈ closedBall (0 : E) r₀ :=
        mem_closedBall_zero_iff.mpr (hξ.le.trans (min_le_right _ _))
      have hint_diff : Integrable (fun p ↦ uInd (p + (0, ξ)) - uInd p) volume :=
        ((memLp_one_iff_integrable.mp hu_ind).comp_add_right (0, ξ)).sub
          (memLp_one_iff_integrable.mp hu_ind)
      have hbd := hδ_le (by simpa [dist_zero_right] using hξ.trans_le (min_le_left _ _))
      rw [Real.dist_eq, sub_zero, abs_of_nonneg ENNReal.toReal_nonneg,
        eLpNorm_one_eq_lintegral_eNorm hint_diff.aestronglyMeasurable,
        ← integral_norm_eq_lintegral_eNorm hint_diff.aestronglyMeasurable] at hbd
      refine (le_of_eq_of_le (setIntegral_congr_fun (measurableSet_Ioo.prod hK.measurableSet)
        fun ⟨t, x⟩ ⟨ht, hx⟩ ↦ by simp [uInd, Q, ht, hKU hx, hr₀U x hx ξ hξr])
        (setIntegral_le_integral hint_diff.norm (Eventually.of_forall fun _ ↦ abs_nonneg _))).trans
        ?_
      simpa only [Real.norm_eq_abs] using hbd.le
  refine ⟨min (min δ₀ r₀) (ε / (4 * (C + 1))),
    lt_min (lt_min hδ₀ hr₀) (div_pos hε (by positivity)), fun ξ hξ ↦ ?_⟩
  rw [dist_zero_right] at hξ
  have hξ_r₀ : ξ ∈ closedBall (0 : E) r₀ :=
    mem_closedBall_zero_iff.mpr (hξ.le.trans ((min_le_left _ _).trans (min_le_right _ _)))
  have hle_all : ∀ m : ℕ, ∫ p in Ioo 0 T ×ˢ K, |u m (p.1, p.2 + ξ) - u m p| ≤ ε / 2 := fun m ↦ by
    by_cases hm : m < max m₀ m₁
    · exact hfin_bd m hm ξ (hξ.trans_le ((min_le_left _ _).trans (min_le_left _ _)))
    · have h1 := hm₀ m ((le_max_left m₀ m₁).trans (not_lt.mp hm)) ξ (fun x hx ↦ hr₀U x hx ξ hξ_r₀)
      have h2 := hm₁ m ((le_max_right m₀ m₁).trans (not_lt.mp hm))
      rw [Real.dist_eq, sub_zero] at h2
      refine h1.trans ((mul_le_mul_of_nonneg_left (add_le_add (hξ.trans_le (min_le_right _ _)).le
        ((le_abs_self _).trans h2.le)) hC).trans ?_)
      rw [show C * (ε / (4 * (C + 1)) + ε / (4 * (C + 1))) = (C * ε) / (2 * (C + 1)) by
          field_simp; ring,
        div_le_div_iff₀ (by positivity) two_pos]
      nlinarith
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (le_ciSup_of_le
    ⟨ε / 2, by rintro _ ⟨m, rfl⟩; exact hle_all m⟩ 0 (integral_nonneg fun _ ↦ abs_nonneg _))]
  linarith [ciSup_le hle_all]

/-- Uniform interior spatial `L¹` translation equicontinuity of `sₘ =ᵐ β ∘ uₘ` transferred from
uniform `L²(Q)` boundedness and spatial `L¹` translation equicontinuity of `uₘ`. -/
theorem spatial_trans_s_le {d : ℕ} {U : Opens (EuclideanSpace ℝ (Fin d))} {T : ℝ}
    {N : ℕ → ℕ} {tGrid : ∀ m, Fin (N m + 1) → ℝ} (htGrid : ∀ m, IsTimeGrid T (N m) (tGrid m))
    {uStep sStep : ∀ m, Fin (N m) → EuclideanSpace ℝ (Fin d) → ℝ}
    {β : ℝ → ℝ} (hβ_cont : Continuous β) (hβ_mono : Monotone β) {M : ℝ} (hβ_bdd : ∀ r, |β r| ≤ M)
    (hsStep : ∀ m n, sStep m n =ᵐ[volume.restrict (U : Set _)] fun x ↦ β (uStep m n x))
    (hu_mem : ∀ m, MemLp (timeStepInterp (N m) (tGrid m) (uStep m)) 2
      (volume.restrict (Ioo 0 T ×ˢ (U : Set _))))
    {C_u : ℝ} (hCu : ∀ m, ∫ p in Ioo 0 T ×ˢ (U : Set _),
      (timeStepInterp (N m) (tGrid m) (uStep m) p) ^ 2 ≤ C_u)
    (h_equi : ∀ K : Set (EuclideanSpace ℝ (Fin d)), IsCompact K → K ⊆ (U : Set _) →
      Tendsto (fun ξ ↦ ⨆ m : ℕ, ∫ p in Ioo 0 T ×ˢ K,
        |timeStepInterp (N m) (tGrid m) (uStep m) (p.1, p.2 + ξ) -
          timeStepInterp (N m) (tGrid m) (uStep m) p|) (𝓝 0) (𝓝 0))
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK : IsCompact K) (hKU : K ⊆ (U : Set _))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, (∀ x ∈ K, ∀ ξ ∈ closedBall (0 : EuclideanSpace ℝ (Fin d)) δ, x + ξ ∈ (U : Set _)) ∧
      ∀ m : ℕ, ∀ ξ ∈ ball (0 : EuclideanSpace ℝ (Fin d)) δ,
        ∫ p in Ioo 0 T ×ˢ K,
          |timeStepInterp (N m) (tGrid m) (sStep m) (p.1, p.2 + ξ) -
            timeStepInterp (N m) (tGrid m) (sStep m) p| ≤ ε := by
  let E := EuclideanSpace ℝ (Fin d)
  let _ : Measure.IsAddHaarMeasure (volume : Measure (ℝ × E)) :=
    Measure.prod.instIsAddHaarMeasure _ _
  let u := fun m ↦ timeStepInterp (N m) (tGrid m) (uStep m)
  let s := fun m ↦ timeStepInterp (N m) (tGrid m) (sStep m)
  let Q : Set (ℝ × E) := Ioo 0 T ×ˢ (U : Set E)
  let QK : Set (ℝ × E) := Ioo 0 T ×ˢ K
  have hQK_fin : volume QK < ∞ :=
    (Bornology.IsBounded.prod (isBounded_Ioo 0 T) hK.isBounded).measure_lt_top
  let _ : IsFiniteMeasure (volume.restrict QK) := ⟨by simpa [Measure.restrict_apply_univ]⟩
  let η : ℝ := ε / (2 * ((volume.restrict QK).real univ + 1))
  obtain ⟨Cη, hCη, hmod⟩ := integral_abs_comp_sub_le_of_uniformContinuous_of_bdd
    (μ := volume.restrict QK)
    (uniformContinuous_of_continuous_of_monotone_of_bdd hβ_cont hβ_mono hβ_bdd)
    hβ_bdd (div_pos hε (by positivity) : 0 < η)
  obtain ⟨r₀, hr₀, hr₀U⟩ := exists_radius_add_closedBall_subset hK U.isOpen hKU
  obtain ⟨δ₁, hδ₁, hδ₁_equi⟩ :=
    Metric.tendsto_nhds_nhds.mp (h_equi K hK hKU) (ε / (2 * (Cη + 1))) (by positivity)
  refine ⟨min r₀ δ₁, lt_min hr₀ hδ₁, fun x hx ξ hξ ↦ hr₀U x hx ξ
    (mem_closedBall_zero_iff.mpr ((mem_closedBall_zero_iff.mp hξ).trans (min_le_left _ _))), ?_⟩
  intro m ξ hξ
  have hξ_r₀ : ξ ∈ closedBall (0 : E) r₀ :=
    mem_closedBall_zero_iff.mpr ((mem_ball_zero_iff.mp hξ).le.trans (min_le_left _ _))
  have hmap : MapsTo (fun p : ℝ × E ↦ p + (0, ξ)) QK Q := fun ⟨t, x⟩ ⟨ht, hx⟩ ↦
    ⟨by simpa using ht, hr₀U x hx ξ hξ_r₀⟩
  have hsh_eq : ∀ (f : ℝ × E → ℝ) (p : ℝ × E), f (p.1, p.2 + ξ) = f (p + (0, ξ)) :=
    fun f p ↦ congrArg f (Prod.ext (add_zero _).symm rfl)
  simp_rw [hsh_eq (timeStepInterp (N m) (tGrid m) (sStep m))]
  have hu_sh : MemLp (fun p : ℝ × E ↦ u m (p + (0, ξ))) 2 (volume.restrict QK) :=
    (hu_mem m).comp_add_right_restrict_of_mapsTo hmap
  have hu_res : MemLp (u m) 2 (volume.restrict QK) :=
    (hu_mem m).mono_measure (Measure.restrict_mono (prod_mono_right hKU) le_rfl)
  have hmod_m := hmod hu_sh.aestronglyMeasurable hu_res.aestronglyMeasurable
    ((hu_sh.sub hu_res).integrable one_le_two)
  have hae_s : s m =ᵐ[volume.restrict QK] fun p ↦ β (u m p) :=
    (timeStepInterp_ae_eq_comp U.isOpen.measurableSet (htGrid m) (hsStep m)).filter_mono
      (ae_mono (Measure.restrict_mono (prod_mono_right hKU) le_rfl))
  have hae_s_sh : (fun p : ℝ × E ↦ s m (p + (0, ξ))) =ᵐ[volume.restrict QK]
      fun p ↦ β (u m (p + (0, ξ))) :=
    (((measurePreserving_add_right (volume : Measure (ℝ × E)) (0, ξ)).restrict_preimage_emb
      (measurableEmbedding_addRight (0, ξ)) Q).quasiMeasurePreserving.ae
      (timeStepInterp_ae_eq_comp U.isOpen.measurableSet (htGrid m) (hsStep m))).filter_mono
      (ae_mono (Measure.restrict_mono hmap.subset_preimage le_rfl))
  have heq_int : ∫ p in QK, |s m (p + (0, ξ)) - s m p| =
      ∫ p in QK, |β (u m (p + (0, ξ))) - β (u m p)| :=
    integral_congr_ae (by filter_upwards [hae_s_sh, hae_s] with p hp1 hp2; rw [hp1, hp2])
  have hbdd_sup : BddAbove (range fun k : ℕ ↦ ∫ p in QK, |u k (p.1, p.2 + ξ) - u k p|) := by
    refine ⟨(volume.restrict QK).real univ + 4 * max C_u 0, ?_⟩
    rintro _ ⟨k, rfl⟩
    simp_rw [hsh_eq (u k)]
    have huk_sh := (hu_mem k).comp_add_right_restrict_of_mapsTo hmap
    have huk_res := (hu_mem k).mono_measure (Measure.restrict_mono (prod_mono_right hKU) le_rfl)
    have hsh_sq : ∫ p in QK, (u k (p + (0, ξ))) ^ 2 ≤ max C_u 0 :=
      (setIntegral_comp_add_right_le hmap (hu_mem k).integrable_sq fun _ ↦ sq_nonneg _).trans
        ((hCu k).trans (le_max_left _ _))
    have hres_sq : ∫ p in QK, (u k p) ^ 2 ≤ max C_u 0 :=
      (setIntegral_mono_set (hu_mem k).integrable_sq (Eventually.of_forall fun _ ↦ sq_nonneg _)
        (Eventually.of_forall fun _ hp ↦ prod_mono_right hKU hp)).trans
        ((hCu k).trans (le_max_left _ _))
    have h2sq := (huk_sh.integrable_sq.add huk_res.integrable_sq).const_mul 2
    calc ∫ p in QK, |u k (p + (0, ξ)) - u k p|
        ≤ ∫ p in QK, (1 + 2 * ((u k (p + (0, ξ))) ^ 2 + (u k p) ^ 2)) :=
          integral_mono ((huk_sh.sub huk_res).integrable one_le_two).norm
            ((integrable_const 1).add h2sq) fun p ↦ by
              nlinarith [sq_nonneg (|u k (p + (0, ξ)) - u k p| - 1),
                sq_abs (u k (p + (0, ξ)) - u k p), sq_nonneg (u k (p + (0, ξ)) + u k p)]
      _ = (volume.restrict QK).real univ +
            2 * ((∫ p in QK, (u k (p + (0, ξ))) ^ 2) + ∫ p in QK, (u k p) ^ 2) := by
          rw [integral_add (f := fun _ ↦ (1 : ℝ))
              (g := fun p ↦ 2 * ((u k (p + (0, ξ))) ^ 2 + (u k p) ^ 2))
              (integrable_const 1) h2sq,
            integral_const, smul_eq_mul, mul_one,
            integral_const_mul (μ := volume.restrict QK) 2 _,
            integral_add huk_sh.integrable_sq huk_res.integrable_sq]
      _ ≤ (volume.restrict QK).real univ + 4 * max C_u 0 := by linarith
  have h_equi_m : ∫ p in QK, |u m (p + (0, ξ)) - u m p| ≤ ε / (2 * (Cη + 1)) := by
    have hsup := hδ₁_equi (by
      simpa [dist_zero_right] using (mem_ball_zero_iff.mp hξ).trans_le (min_le_right _ _))
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (le_ciSup_of_le hbdd_sup 0
      (integral_nonneg fun _ ↦ abs_nonneg _))] at hsup
    simpa only [← hsh_eq (u m)] using (le_ciSup hbdd_sup m).trans hsup.le
  have h1 : η * (volume.restrict QK).real univ ≤ ε / 2 := by
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) two_pos]; nlinarith
  have h2 : Cη * ∫ p in QK, |u m (p + (0, ξ)) - u m p| ≤ ε / 2 := by
    refine (mul_le_mul_of_nonneg_left h_equi_m hCη).trans ?_
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) two_pos]; nlinarith
  rw [heq_int]; linarith [hmod_m]

private lemma conv_bump_properties {d : ℕ} {U : Opens (EuclideanSpace ℝ (Fin d))}
    (hbddU : Bornology.IsBounded (U : Set (EuclideanSpace ℝ (Fin d))))
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK : IsCompact K) {r : ℝ}
    (hrU : ∀ x ∈ K, ∀ z ∈ closedBall (0 : EuclideanSpace ℝ (Fin d)) r, x + z ∈ (U : Set _))
    (φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin d))) (hφ_out : φ.rOut = r)
    {W : EuclideanSpace ℝ (Fin d) → ℝ} (hW_sm : StronglyMeasurable W)
    {τ : ℝ} (hτ : 0 ≤ τ) (hW_bdd : ∀ y, |W y| ≤ τ) :
    let ρ := φ.normed volume
    let Ψ := ρ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] (K.indicator W)
    ContDiff ℝ (⊤ : ℕ∞) Ψ ∧ HasCompactSupport Ψ ∧ tsupport Ψ ⊆ (U : Set _) ∧
      (∀ x, ‖fderiv ℝ Ψ x‖ ≤ τ * ∫ z, ‖fderiv ℝ ρ z‖) ∧
      ∀ {f : EuclideanSpace ℝ (Fin d) → ℝ} {C_f : ℝ},
        AEStronglyMeasurable f (volume.restrict (U : Set _)) → (∀ x, |f x| ≤ C_f) →
        Integrable (fun z ↦ ρ z * ∫ y in K, f (y + z) * W y) volume ∧
        ∫ x in (U : Set _), f x * Ψ x = ∫ z, ρ z * ∫ y in K, f (y + z) * W y := by
  let E := EuclideanSpace ℝ (Fin d)
  let ρ := φ.normed volume
  let WK := K.indicator W
  let Ψ := ρ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] WK
  have hWK_supp_sub : Function.support WK ⊆ K := fun _ hx ↦ by
    by_contra h; exact hx (indicator_of_notMem h W)
  have hWK_abs : ∀ y, |WK y| ≤ τ := fun y ↦ by by_cases h : y ∈ K <;> simp [WK, h, hW_bdd, hτ]
  have hWK_int : Integrable WK volume :=
    IntegrableOn.integrable_indicator
      (integrableOn_of_bdd hK.measure_lt_top hW_sm.aestronglyMeasurable.restrict hW_bdd)
      hK.measurableSet
  have hρ_cd : ContDiff ℝ (⊤ : ℕ∞) ρ := φ.contDiff_normed
  have hρ_supp : HasCompactSupport ρ := φ.hasCompactSupport_normed
  have hΨ_tsupp : tsupport Ψ ⊆ (U : Set E) := by
    have hsub : Function.support Ψ ⊆ K + closedBall (0 : E) r :=
      (support_convolution_subset (ContinuousLinearMap.lsmul ℝ ℝ)).trans (by
        rw [add_comm]
        exact add_subset_add hWK_supp_sub
          (by rw [φ.support_normed_eq, hφ_out]; exact ball_subset_closedBall))
    refine (closure_minimal hsub (hK.add (isCompact_closedBall 0 r)).isClosed).trans ?_
    rintro _ ⟨x, hx, z, hz, rfl⟩; exact hrU x hx z hz
  have hgrad : ∀ x, ‖fderiv ℝ Ψ x‖ ≤ τ * ∫ z, ‖fderiv ℝ ρ z‖ := fun x ↦ by
    rw [(hρ_supp.hasFDerivAt_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ)
      (hρ_cd.of_le (by simp)) hWK_int.locallyIntegrable x).fderiv]
    let L' : (E →L[ℝ] ℝ) →L[ℝ] ℝ →L[ℝ] E →L[ℝ] ℝ :=
      (ContinuousLinearMap.lsmul ℝ ℝ).precompL E
    have hcont_df : Continuous (fderiv ℝ ρ) :=
      (φ.contDiff_normed (n := 1)).continuous_fderiv one_ne_zero
    have hint_g : Integrable (fun z ↦ ‖fderiv ℝ ρ z‖) volume :=
      (hcont_df.integrable_of_hasCompactSupport (hρ_supp.fderiv ℝ)).norm
    have hint_conv :=
      (hρ_supp.fderiv ℝ).convolutionExists_left L' hcont_df hWK_int.locallyIntegrable x
    calc ‖(fderiv ℝ ρ ⋆[L', volume] WK) x‖
        ≤ ∫ z, ‖L' (fderiv ℝ ρ z) (WK (x - z))‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ z, τ * ‖fderiv ℝ ρ z‖ := integral_mono hint_conv.norm (hint_g.const_mul τ) fun z ↦
          ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ by
            simp only [L', ContinuousLinearMap.precompL_apply, ContinuousLinearMap.lsmul_apply,
              smul_eq_mul, Real.norm_eq_abs, abs_mul]
            calc |(fderiv ℝ ρ z) v| * |WK (x - z)|
                ≤ (‖fderiv ℝ ρ z‖ * ‖v‖) * τ :=
                  mul_le_mul ((fderiv ℝ ρ z).le_opNorm v) (hWK_abs _) (abs_nonneg _) (by positivity)
              _ = τ * ‖fderiv ℝ ρ z‖ * ‖v‖ := by ring
      _ = τ * ∫ z, ‖fderiv ℝ ρ z‖ := integral_const_mul _ _
  refine ⟨hρ_supp.contDiff_convolution_left _ hρ_cd hWK_int.locallyIntegrable,
    hρ_supp.convolution _ (HasCompactSupport.of_support_subset_isCompact hK hWK_supp_sub),
    hΨ_tsupp, hgrad, fun {f C_f} hf_meas hf_bdd ↦ ?_⟩
  have hU_meas : MeasurableSet (U : Set E) := U.isOpen.measurableSet
  have hG_int : Integrable (Function.uncurry fun x z : E ↦
      (U : Set E).indicator f x * (ρ z * WK (x - z))) (volume.prod volume) := by
    have hmeas : AEStronglyMeasurable (Function.uncurry fun x z : E ↦
        (U : Set E).indicator f x * (ρ z * WK (x - z))) (volume.prod volume) :=
      (((aestronglyMeasurable_indicator_iff hU_meas).mpr hf_meas).comp_fst).mul
        ((φ.continuous_normed.aestronglyMeasurable.comp_snd).mul
          ((hW_sm.indicator hK.measurableSet).comp_measurable
            (measurable_fst.sub measurable_snd)).aestronglyMeasurable)
    have hdom_x : Integrable ((U : Set E).indicator (fun _ ↦ max C_f 0 * τ)) volume :=
      (integrable_indicator_iff hU_meas).mpr (integrableOn_const hbddU.measure_lt_top.ne)
    refine (hdom_x.mul_prod (φ.integrable_normed (μ := volume))).mono' hmeas
      (Eventually.of_forall fun ⟨x, z⟩ ↦ ?_)
    rw [Real.norm_eq_abs, Function.uncurry_apply_pair, abs_mul, abs_mul,
      abs_of_nonneg (φ.nonneg_normed z)]
    by_cases hxU : x ∈ (U : Set E)
    · simp only [indicator_of_mem hxU]
      calc |f x| * (ρ z * |WK (x - z)|)
          ≤ max C_f 0 * (ρ z * τ) := mul_le_mul ((hf_bdd x).trans (le_max_left _ _))
              (mul_le_mul_of_nonneg_left (hWK_abs _) (φ.nonneg_normed z))
              (mul_nonneg (φ.nonneg_normed z) (abs_nonneg _)) (le_max_right _ _)
        _ = max C_f 0 * τ * ρ z := by ring
    · simp [hxU]
  have h_eq_z : ∀ z : E,
      (∫ x, (U : Set E).indicator f x * (ρ z * WK (x - z))) =
        ρ z * ∫ y in K, f (y + z) * W y := fun z ↦ by
    rw [show (∫ x, (U : Set E).indicator f x * (ρ z * WK (x - z))) =
          ρ z * ∫ x, (U : Set E).indicator f x * WK (x - z) by
        simp_rw [show ∀ x, (U : Set E).indicator f x * (ρ z * WK (x - z)) =
            ρ z * ((U : Set E).indicator f x * WK (x - z)) from fun _ ↦ by ring,
          integral_const_mul]]
    by_cases hz : z ∈ ball (0 : E) r
    · congr 1
      have h_add : ∫ x, (U : Set E).indicator f x * WK (x - z) =
          ∫ y, (U : Set E).indicator f (y + z) * WK y := by
        simpa using
          (integral_add_right_eq_self (fun x ↦ (U : Set E).indicator f x * WK (x - z)) z).symm
      rw [h_add, ← integral_indicator hK.measurableSet]
      refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
      by_cases hy : y ∈ K
      · simp [WK, hy, hrU y hy z (ball_subset_closedBall hz)]
      · simp [WK, hy]
    · have hρ0 : ρ z = 0 := by rw [← Function.notMem_support, φ.support_normed_eq, hφ_out]; exact hz
      simp only [hρ0, zero_mul]
  refine ⟨(hG_int.integral_prod_right).congr (Eventually.of_forall h_eq_z), ?_⟩
  rw [← integral_indicator hU_meas,
    show ∫ x, (U : Set E).indicator (fun x ↦ f x * Ψ x) x =
        ∫ x, ∫ z, (U : Set E).indicator f x * (ρ z * WK (x - z)) from
      integral_congr_ae (Eventually.of_forall fun x ↦ by
        by_cases hxU : x ∈ (U : Set E)
        · simp only [indicator_of_mem hxU, Ψ, convolution_def, ContinuousLinearMap.lsmul_apply,
            smul_eq_mul, integral_const_mul]
        · simp [hxU]),
    integral_integral_swap hG_int]
  exact integral_congr_ae (Eventually.of_forall h_eq_z)

private lemma restrict_Ioc_prod_eq_Ioo {E : Type*} [MeasurableSpace E] {μ : Measure E} [SFinite μ]
    (a b : ℝ) (K : Set E) :
    (volume.prod μ).restrict (Ioc a b ×ˢ K) = (volume.prod μ).restrict (Ioo a b ×ˢ K) := by
  have hae : (Ioc a b : Set ℝ) =ᵐ[volume] Ioo a b :=
    ae_eq_set.mpr ⟨measure_mono_null (fun t ⟨⟨h1, h2⟩, h3⟩ ↦
      le_antisymm h2 (not_lt.mp fun hlt ↦ h3 ⟨h1, hlt⟩)) (measure_singleton b),
      measure_mono_null (fun _ ⟨h1, h2⟩ ↦ absurd (Ioo_subset_Ioc_self h1) h2) measure_empty⟩
  rw [← Measure.prod_restrict, ← Measure.prod_restrict, Measure.restrict_congr_set hae]

/-- Measurability of a space–time shifted `timeStepInterp` on `(a, b] × K`. -/
lemma aestronglyMeasurable_timeStepInterp_shifted {d : ℕ}
    {U : Opens (EuclideanSpace ℝ (Fin d))} {T : ℝ} {N : ℕ} {tGrid : Fin (N + 1) → ℝ}
    {sStep : Fin N → EuclideanSpace ℝ (Fin d) → ℝ}
    (hs_meas : ∀ n, AEStronglyMeasurable (sStep n) (volume.restrict (U : Set _)))
    {K : Set (EuclideanSpace ℝ (Fin d))} {z : EuclideanSpace ℝ (Fin d)}
    (hzU : MapsTo (· + z) K (U : Set _))
    {a b τ : ℝ} (ha : τ ≤ a) (hb : b ≤ T) (hτ : 0 ≤ τ) :
    AEStronglyMeasurable (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
      timeStepInterp N tGrid sStep (p.1 - τ, p.2 + z))
      (volume.restrict (Ioc a b ×ˢ K)) := by
  let E := EuclideanSpace ℝ (Fin d)
  let _ : Measure.IsAddHaarMeasure (volume : Measure (ℝ × E)) :=
    Measure.prod.instIsAddHaarMeasure _ _
  have h1 := aestronglyMeasurable_timeStepInterp (T := T) tGrid fun n ↦
    aestronglyMeasurable_comp_add_right_restrict hzU (hs_meas n)
  have hmap : MapsTo (· + (-τ, 0)) (Ioo a b ×ˢ K) (Ioo 0 T ×ˢ K) :=
    fun ⟨t, y⟩ ⟨⟨h1t, h2t⟩, hy⟩ ↦ ⟨⟨by simp; linarith, by simp; linarith⟩, by simpa using hy⟩
  rw [Measure.volume_eq_prod, restrict_Ioc_prod_eq_Ioo, ← Measure.volume_eq_prod]
  exact (aestronglyMeasurable_comp_add_right_restrict hmap h1).congr
    (Eventually.of_forall fun ⟨t, y⟩ ↦ by simp [timeStepInterp, sub_eq_add_neg])

private lemma dist_tGrid_ge_of_ne {T : ℝ} {N : ℕ} {tGrid : Fin (N + 1) → ℝ}
    (ht : IsTimeGrid T N tGrid) {δ : ℝ} (hδ : ∀ n : Fin N, δ ≤ dt tGrid n)
    {i j : Fin (N + 1)} (hij : i ≠ j) : δ ≤ dist (tGrid i) (tGrid j) := by
  have hlt_le : ∀ {a b : Fin (N + 1)}, a.1 < b.1 → δ ≤ tGrid b - tGrid a := fun {a b} hab ↦ by
    have hstep : tGrid a + dt tGrid ⟨a.1, by omega⟩ = tGrid ⟨a.1 + 1, by omega⟩ := by
      simp [dt_def, Fin.castSucc, Fin.succ]
    have hmono := ht.strictMono.monotone (show (⟨a.1 + 1, by omega⟩ : Fin (N + 1)) ≤ b by
      simp [Fin.le_def]; omega)
    linarith [hδ ⟨a.1, by omega⟩]
  rw [Real.dist_eq]
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
  · rw [abs_sub_comm]; exact (hlt_le hlt).trans (le_abs_self _)
  · exact (hlt_le hgt).trans (le_abs_self _)

private lemma exists_timeBump_sum {d : ℕ} {U : Opens (EuclideanSpace ℝ (Fin d))} {T : ℝ}
    {N : ℕ} {tGrid : Fin (N + 1) → ℝ} (ht : IsTimeGrid T N tGrid) (hN2 : 2 ≤ N)
    {Ψ : Fin (N - 2) → EuclideanSpace ℝ (Fin d) → ℝ} {G : ℝ} (hG : 0 ≤ G)
    (hΨ_cd : ∀ k, ContDiff ℝ (⊤ : ℕ∞) (Ψ k))
    (hΨ_supp : ∀ k, HasCompactSupport (Ψ k))
    (hΨ_tsupp : ∀ k, tsupport (Ψ k) ⊆ (U : Set _))
    (hΨ_grad : ∀ k x, ‖fderiv ℝ (Ψ k) x‖ ≤ G) :
    ∃ Φ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) Φ ∧ HasCompactSupport Φ ∧ tsupport Φ ⊆ Ioo 0 T ×ˢ (U : Set _) ∧
      (∀ n : Fin N, ∀ x, Φ (tGrid n.succ, x) =
        if h : 1 ≤ n.1 ∧ n.1 < N - 1 then Ψ ⟨n.1 - 1, by omega⟩ x else 0) ∧
      sSup (range fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
        ‖fderiv ℝ (fun y ↦ Φ (p.1, y)) p.2‖) ≤ G := by
  let E := EuclideanSpace ℝ (Fin d)
  let hne : (Finset.univ : Finset (Fin N)).Nonempty := ⟨⟨0, ht.pos_N⟩, Finset.mem_univ _⟩
  let δg : ℝ := Finset.univ.inf' hne (dt tGrid) / 3
  have hδg : 0 < δg := div_pos ((Finset.lt_inf'_iff hne).2 fun n _ ↦ dt_pos ht n) three_pos
  have hδg_le : ∀ n : Fin N, 3 * δg ≤ dt tGrid n := fun n ↦ by
    have hinf := Finset.inf'_le (dt tGrid) (Finset.mem_univ n)
    change 3 * (Finset.univ.inf' hne (dt tGrid) / 3) ≤ dt tGrid n
    linarith
  let θ (c : ℝ) : ContDiffBump c := ⟨δg / 2, δg, half_pos hδg, half_lt_self hδg⟩
  let tC (k : Fin (N - 2)) : ℝ := tGrid ⟨k.1 + 2, by omega⟩
  let Φ : ℝ × E → ℝ := fun p ↦ ∑ k : Fin (N - 2), θ (tC k) p.1 * Ψ k p.2
  have hΦ_term_sub : ∀ k : Fin (N - 2),
      Function.support (fun p : ℝ × E ↦ θ (tC k) p.1 * Ψ k p.2) ⊆
        closedBall (tC k) δg ×ˢ tsupport (Ψ k) := fun k ⟨t, x⟩ hne ↦ by
    have ht0 : t ∈ Function.support (θ (tC k)) := fun h0 ↦ hne (by simp [h0])
    rw [(θ (tC k)).support_eq] at ht0
    exact ⟨ball_subset_closedBall ht0, subset_closure fun h0 ↦ hne (by simp [h0])⟩
  refine ⟨Φ, ContDiff.sum fun k _ ↦ ((θ (tC k)).contDiff.comp contDiff_fst).mul
      ((hΨ_cd k).comp contDiff_snd), ?_, ?_, ?_, ?_⟩
  · rw [show Φ = ∑ k : Fin (N - 2), fun p : ℝ × E ↦ θ (tC k) p.1 * Ψ k p.2 by ext p; simp [Φ]]
    exact HasCompactSupport.finset_sum fun k _ ↦ HasCompactSupport.of_support_subset_isCompact
      ((isCompact_closedBall _ _).prod (hΨ_supp k)) (hΦ_term_sub k)
  · refine (closure_minimal (fun p hp ↦ by
        obtain ⟨k, _, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero hp
        exact mem_iUnion.mpr ⟨k, hΦ_term_sub k hk⟩)
      (isClosed_iUnion_of_finite fun k ↦ isClosed_closedBall.prod (isClosed_tsupport _))).trans
      (iUnion_subset fun k ↦ prod_mono (fun t ht_cb ↦ ?_) (hΨ_tsupp k))
    rw [mem_closedBall, Real.dist_eq] at ht_cb
    have h1 := hδg_le ⟨k.1 + 1, by omega⟩
    have h2 := hδg_le ⟨k.1 + 2, by omega⟩
    have h0 : 0 ≤ tGrid ⟨k.1 + 1, by omega⟩ := (ht.mem_Icc _).1
    have hT_ge : tGrid ⟨k.1 + 3, by omega⟩ ≤ T := (ht.mem_Icc _).2
    have hs1 : dt tGrid ⟨k.1 + 1, by omega⟩ = tC k - tGrid ⟨k.1 + 1, by omega⟩ := rfl
    have hs2 : dt tGrid ⟨k.1 + 2, by omega⟩ = tGrid ⟨k.1 + 3, by omega⟩ - tC k := rfl
    exact ⟨by linarith [(abs_le.mp ht_cb).1], by linarith [(abs_le.mp ht_cb).2]⟩
  · intro n x
    have hzero : ∀ k : Fin (N - 2), n.1 + 1 ≠ k.1 + 2 → θ (tC k) (tGrid n.succ) * Ψ k x = 0 :=
      fun k hne ↦ by
        have hdist := dist_tGrid_ge_of_ne ht (fun j ↦ by linarith [hδg_le j])
          (show n.succ ≠ ⟨k.1 + 2, by omega⟩ from fun heq ↦ hne (congrArg Fin.val heq))
        simp [(θ (tC k)).zero_of_le_dist hdist]
    by_cases hn : 1 ≤ n.1 ∧ n.1 < N - 1
    · rw [dite_eq_left_of_eq_true (eq_true hn)]
      let k₀ : Fin (N - 2) := ⟨n.1 - 1, by omega⟩
      refine (Finset.sum_eq_single k₀ (fun k _ hk ↦ hzero k (by
        have := Fin.val_ne_of_ne hk; dsimp [k₀] at this; omega)) (by simp)).trans ?_
      rw [show tGrid n.succ = tC k₀ from congrArg tGrid (Fin.ext (by simp [k₀]; omega)),
        (θ (tC k₀)).one_of_mem_closedBall (mem_closedBall_self (half_pos hδg).le), one_mul]
    · rw [dite_eq_right_of_eq_false (eq_false hn)]
      exact Finset.sum_eq_zero fun k _ ↦ hzero k (by omega)
  · refine csSup_le (range_nonempty _) ?_
    rintro _ ⟨⟨t, x⟩, rfl⟩
    dsimp only
    rw [(HasFDerivAt.fun_sum fun k _ ↦ by
      simpa [smul_eq_mul] using
        (((hΨ_cd k).differentiable (by simp)).differentiableAt.hasFDerivAt).const_mul
          (θ (tC k) t)).fderiv]
    by_cases hex : ∃ k : Fin (N - 2), θ (tC k) t ≠ 0
    · obtain ⟨k₀, hk₀⟩ := hex
      have hsingle : (∑ k : Fin (N - 2), θ (tC k) t • fderiv ℝ (Ψ k) x) =
          θ (tC k₀) t • fderiv ℝ (Ψ k₀) x := Finset.sum_eq_single k₀ (fun k _ hk ↦ by
        have ht0 : dist t (tC k₀) < δg := mem_ball.mp ((θ (tC k₀)).support_eq ▸ hk₀)
        have hsep : 3 * δg ≤ dist (tC k₀) (tC k) := dist_tGrid_ge_of_ne ht hδg_le
          (show (⟨k₀.1 + 2, by omega⟩ : Fin (N + 1)) ≠ ⟨k.1 + 2, by omega⟩ from fun heq ↦ by
            have hv : k₀.1 + 2 = k.1 + 2 := congrArg Fin.val heq
            exact hk (Fin.ext (by omega)))
        rw [(θ (tC k)).zero_of_le_dist (by linarith [dist_triangle_left (tC k₀) (tC k) t]),
          zero_smul]) (by simp)
      rw [hsingle, norm_smul, Real.norm_of_nonneg (ContDiffBump.nonneg _)]
      exact (mul_le_mul (ContDiffBump.le_one _) (hΨ_grad k₀ x)
        (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
    · push Not at hex; simp only [hex, zero_smul, Finset.sum_const_zero, norm_zero]; exact hG

/-- Mollified dual temporal `L¹` translation estimate: a discrete dual time-variation bound on
`sStep` against `C_c^∞((0, T) × U)` test functions together with a spatial `L¹` translation bound
`η_sp` on `(0, T) × K` yields an explicit `L¹` bound on `s(t, x) - s(t - τ, x)` over
`(τ, T] × K`. -/
theorem temporal_trans_s_le {d : ℕ} {U : Opens (EuclideanSpace ℝ (Fin d))}
    (hbddU : Bornology.IsBounded (U : Set (EuclideanSpace ℝ (Fin d)))) {T : ℝ}
    {N : ℕ} {tGrid : Fin (N + 1) → ℝ} (ht : IsTimeGrid T N tGrid)
    {sStep : Fin N → EuclideanSpace ℝ (Fin d) → ℝ} {sInit : EuclideanSpace ℝ (Fin d) → ℝ}
    {M : ℝ} (hs_meas : ∀ n, AEStronglyMeasurable (sStep n) (volume.restrict (U : Set _)))
    (hs_bdd : ∀ n x, |sStep n x| ≤ M)
    {C_t : ℝ} (hCt_nonneg : 0 ≤ C_t)
    (h_dual : ∀ φ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ Ioo 0 T ×ˢ (U : Set _) →
      (∑ n : Fin N, ∫ x in (U : Set _),
        (sStep n x - (if _ : n.1 = 0 then sInit x else sStep ⟨n.1 - 1, by omega⟩ x)) *
          φ (tGrid n.succ, x)) ≤
        C_t * sSup (range fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
          ‖fderiv ℝ (fun y ↦ φ (p.1, y)) p.2‖))
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK : IsCompact K) {r : ℝ} (hr : 0 < r)
    (hrU : ∀ x ∈ K, ∀ z ∈ closedBall (0 : EuclideanSpace ℝ (Fin d)) r, x + z ∈ (U : Set _))
    {η_sp : ℝ}
    (h_sp : ∀ z ∈ ball (0 : EuclideanSpace ℝ (Fin d)) r,
      ∫ p in Ioo 0 T ×ˢ K,
        |timeStepInterp N tGrid sStep (p.1, p.2 + z) - timeStepInterp N tGrid sStep p| ≤ η_sp)
    {τ : ℝ} (hτ : 0 < τ) (hτT : τ < T) :
    let φ_sp : ContDiffBump (0 : EuclideanSpace ℝ (Fin d)) :=
      ⟨r / 2, r, half_pos hr, half_lt_self hr⟩
    ∫ p in Ioc τ T ×ˢ K,
      |timeStepInterp N tGrid sStep p - timeStepInterp N tGrid sStep (p.1 - τ, p.2)| ≤
        2 * η_sp + 2 * max M 0 * volume.real K * maxDt tGrid +
          C_t * (τ * ∫ z, ‖fderiv ℝ (φ_sp.normed volume) z‖) := by
  let E := EuclideanSpace ℝ (Fin d)
  let s := timeStepInterp N tGrid sStep
  let φ_sp : ContDiffBump (0 : E) := ⟨r / 2, r, half_pos hr, half_lt_self hr⟩
  let ρ : E → ℝ := φ_sp.normed volume
  let G_r : ℝ := ∫ z, ‖fderiv ℝ ρ z‖
  have hG_r_nonneg : 0 ≤ G_r := integral_nonneg fun _ ↦ norm_nonneg _
  have hs_abs : ∀ p, |s p| ≤ max M 0 := timeStepInterp_abs_le ht sStep hs_bdd
  have hη_nonneg : 0 ≤ η_sp :=
    (integral_nonneg fun _ ↦ abs_nonneg _).trans (h_sp 0 (mem_ball_self hr))
  have hmap0 : MapsTo (· + (0 : E)) K (U : Set E) :=
    fun x hx ↦ hrU x hx 0 (mem_closedBall_self hr.le)
  have hmeas_s_Ioc : AEStronglyMeasurable s (volume.restrict (Ioc τ T ×ˢ K)) := by
    simpa only [sub_zero, add_zero] using
      aestronglyMeasurable_timeStepInterp_shifted hs_meas hmap0 hτ.le le_rfl le_rfl
  have hmeas_sh_Ioc : AEStronglyMeasurable (fun p : ℝ × E ↦ s (p.1 - τ, p.2))
      (volume.restrict (Ioc τ T ×ˢ K)) := by
    simpa only [add_zero] using
      aestronglyMeasurable_timeStepInterp_shifted hs_meas hmap0 le_rfl le_rfl hτ.le
  have hfin_Ioc : ∀ a b : ℝ, volume (Ioc a b ×ˢ K) < ∞ := fun a b ↦
    (Bornology.IsBounded.prod (isBounded_Ioc a b) hK.isBounded).measure_lt_top
  have hdiff_bdd : ∀ p q : ℝ × E, |s p - s q| ≤ 2 * max M 0 := fun p q ↦
    (abs_sub _ _).trans (by linarith [hs_abs p, hs_abs q])
  have hint_Ioc : IntegrableOn (fun p : ℝ × E ↦ |s p - s (p.1 - τ, p.2)|) (Ioc τ T ×ˢ K) volume :=
    integrableOn_of_bdd (hfin_Ioc τ T) (hmeas_s_Ioc.sub hmeas_sh_Ioc).norm
      fun p ↦ (abs_abs _).trans_le (hdiff_bdd _ _)
  have hN_pos : 0 < N := ht.pos_N
  let tLast : ℝ := tGrid ⟨N - 1, by omega⟩
  have htLast_lt_T : tLast < T := ht.last_eq ▸ ht.strictMono (by simp [Fin.lt_def]; omega)
  have hT_sub_tLast : T - tLast ≤ maxDt tGrid := by
    let nLast : Fin N := ⟨N - 1, by omega⟩
    have h1 : dt tGrid nLast = T - tLast := by
      simp only [dt_def, show nLast.succ = Fin.last N from Fin.ext (by simp [nLast]; omega),
        ht.last_eq, tLast]; rfl
    exact h1 ▸ dt_le_maxDt nLast
  have hbox_le : ∀ {a : ℝ}, τ ≤ a → a < T → T - a ≤ maxDt tGrid →
      ∫ p in Ioc a T ×ˢ K, |s p - s (p.1 - τ, p.2)| ≤
        2 * max M 0 * volume.real K * maxDt tGrid := fun {a} ha haT hTa ↦ by
    calc ∫ p in Ioc a T ×ˢ K, |s p - s (p.1 - τ, p.2)|
        ≤ ∫ _ in Ioc a T ×ˢ K, (2 * max M 0) :=
          setIntegral_mono_on (hint_Ioc.mono_set (prod_mono_left (Ioc_subset_Ioc_left ha)))
            (integrableOn_const (hfin_Ioc a T).ne) (measurableSet_Ioc.prod hK.measurableSet)
            fun p _ ↦ hdiff_bdd _ _
      _ = (T - a) * (2 * max M 0 * volume.real K) := by
          rw [setIntegral_const, smul_eq_mul, Measure.volume_eq_prod, Measure.real_def,
            Measure.prod_prod, ENNReal.toReal_mul, Real.volume_Ioc,
            ENNReal.toReal_ofReal (sub_nonneg.mpr haT.le), ← Measure.real_def]; ring
      _ ≤ maxDt tGrid * (2 * max M 0 * volume.real K) :=
          mul_le_mul_of_nonneg_right hTa (by positivity)
      _ = 2 * max M 0 * volume.real K * maxDt tGrid := by ring
  by_cases hτ_last : tLast ≤ τ
  · have h_bd := hbox_le le_rfl hτT (by linarith)
    nlinarith [mul_nonneg hCt_nonneg (mul_nonneg hτ.le hG_r_nonneg)]
  push Not at hτ_last
  have hN2' : 2 ≤ N := by
    by_contra h1
    have : tLast = 0 := (congrArg tGrid (Fin.ext (by simp; omega))).trans ht.zero_eq
    linarith
  have htail := hbox_le hτ_last.le htLast_lt_T hT_sub_tLast
  let A : Set (ℝ × E) := Ioc τ tLast ×ˢ K
  have hA_meas : MeasurableSet A := measurableSet_Ioc.prod hK.measurableSet
  have hmeas_diff : AEStronglyMeasurable (fun p : ℝ × E ↦ s p - s (p.1 - τ, p.2))
      (volume.restrict A) :=
    (hmeas_s_Ioc.sub hmeas_sh_Ioc).mono_measure
      (Measure.restrict_mono (prod_mono_left (Ioc_subset_Ioc_right htLast_lt_T.le)) le_rfl)
  let g_rep := hmeas_diff.mk _
  let w : ℝ × E → ℝ := fun p ↦ if 0 ≤ g_rep p then 1 else -1
  have hw_sm : StronglyMeasurable w :=
    StronglyMeasurable.ite
      (measurableSet_le measurable_const hmeas_diff.stronglyMeasurable_mk.measurable)
      stronglyMeasurable_const stronglyMeasurable_const
  have hw_abs : ∀ p, |w p| = 1 := fun p ↦ by by_cases h : 0 ≤ g_rep p <;> simp [w, h]
  have hw_mul : ∀ᵐ p ∂(volume.restrict A),
      |s p - s (p.1 - τ, p.2)| = (s p - s (p.1 - τ, p.2)) * w p := by
    filter_upwards [hmeas_diff.ae_eq_mk] with p hp
    change s p - s (p.1 - τ, p.2) = g_rep p at hp
    rw [hp]
    by_cases h : 0 ≤ g_rep p
    · rw [abs_of_nonneg h]; simp [w, h]
    · rw [abs_of_neg (lt_of_not_ge h)]; simp [w, h]
  let Ik : Fin (N - 2) → Set ℝ := fun k ↦
    Ioc τ tLast ∩ Ioc (tGrid ⟨k.1 + 1, by omega⟩) (tGrid ⟨k.1 + 1, by omega⟩ + τ)
  let W : Fin (N - 2) → E → ℝ := fun k y ↦ ∫ t in Ik k, w (t, y)
  have hIk_meas : ∀ k, MeasurableSet (Ik k) := fun _ ↦ measurableSet_Ioc.inter measurableSet_Ioc
  have hW_sm : ∀ k, StronglyMeasurable (W k) := fun k ↦
    StronglyMeasurable.integral_prod_left (f := fun t y ↦ w (t, y)) hw_sm
  have hW_bdd : ∀ k y, |W k y| ≤ τ := fun k y ↦ by
    calc |W k y| ≤ ∫ t in Ik k, |w (t, y)| := abs_integral_le_integral_abs
      _ = volume.real (Ik k) := by
          rw [setIntegral_congr_fun (hIk_meas k) fun t _ ↦ hw_abs (t, y),
            setIntegral_const, smul_eq_mul, mul_one]
      _ ≤ τ := (ENNReal.toReal_mono (isBounded_Ioc _ _).measure_lt_top.ne
          (measure_mono inter_subset_right)).trans_eq (by
            rw [Real.volume_Ioc, add_sub_cancel_left, ENNReal.toReal_ofReal hτ.le])
  let Ψ : Fin (N - 2) → E → ℝ := fun k ↦
    ρ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] (K.indicator (W k))
  have hΨ_props := fun k ↦ conv_bump_properties hbddU hK hrU φ_sp rfl (hW_sm k) hτ.le (hW_bdd k)
  obtain ⟨Φ, hΦ_cd, hΦ_supp, hΦ_tsupp, hΦ_eval, hΦ_grad⟩ :=
    exists_timeBump_sum ht hN2' (mul_nonneg hτ.le hG_r_nonneg)
      (fun k ↦ (hΨ_props k).1) (fun k ↦ (hΨ_props k).2.1)
      (fun k ↦ (hΨ_props k).2.2.1) (fun k ↦ (hΨ_props k).2.2.2.1)
  have hdual_Φ : (∑ k : Fin (N - 2), ∫ x in (U : Set E),
      (sStep ⟨k.1 + 1, by omega⟩ x - sStep ⟨k.1, by omega⟩ x) * Ψ k x) ≤ C_t * (τ * G_r) := by
    have hsum_eq : (∑ n : Fin N, ∫ x in (U : Set E),
        (sStep n x - (if _ : n.1 = 0 then sInit x else sStep ⟨n.1 - 1, by omega⟩ x)) *
          Φ (tGrid n.succ, x)) =
        ∑ k : Fin (N - 2), ∫ x in (U : Set E),
          (sStep ⟨k.1 + 1, by omega⟩ x - sStep ⟨k.1, by omega⟩ x) * Ψ k x := by
      have hterm : ∀ n : Fin N, (∫ x in (U : Set E),
            (sStep n x - (if _ : n.1 = 0 then sInit x else sStep ⟨n.1 - 1, by omega⟩ x)) *
              Φ (tGrid n.succ, x)) =
          if h : 1 ≤ n.1 ∧ n.1 < N - 1 then
            ∫ x in (U : Set E),
              (sStep n x - sStep ⟨n.1 - 1, by omega⟩ x) * Ψ ⟨n.1 - 1, by omega⟩ x
          else 0 := fun n ↦ by
        simp_rw [hΦ_eval]
        by_cases h : 1 ≤ n.1 ∧ n.1 < N - 1
        · have h0 : n.1 ≠ 0 := by omega
          simp [h, h0, Ψ, ρ]
        · simp [h]
      simp_rw [hterm]
      rw [← Finset.sum_subset (s₁ := Finset.univ.filter fun n : Fin N ↦ 1 ≤ n.1 ∧ n.1 < N - 1)
        (Finset.subset_univ _) (fun n _ hn ↦ by
          rw [dite_eq_right_of_eq_false (eq_false (by simpa using hn))])]
      refine Finset.sum_bij (fun n hn ↦ ⟨n.1 - 1, by simp at hn; omega⟩)
        (fun _ _ ↦ Finset.mem_univ _)
        (fun a ha b hb hab ↦ by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
          have hv : a.1 - 1 = b.1 - 1 := congrArg Fin.val hab
          exact Fin.ext (by omega))
        (fun k _ ↦ ⟨⟨k.1 + 1, by omega⟩, by simp; omega, Fin.ext (by simp)⟩)
        (fun n hn ↦ by
          have hn' : 1 ≤ n.1 ∧ n.1 < N - 1 := by simpa using hn
          rw [dite_eq_left_of_eq_true (eq_true hn')]
          simp only [show (⟨n.1 - 1 + 1, by omega⟩ : Fin N) = n from Fin.ext (by simp; omega)])
    exact (hsum_eq ▸ h_dual Φ hΦ_cd hΦ_supp hΦ_tsupp).trans
      (mul_le_mul_of_nonneg_left hΦ_grad hCt_nonneg)
  have hbulk : ∫ p in A, |s p - s (p.1 - τ, p.2)| ≤ 2 * η_sp + C_t * (τ * G_r) := by
    have hstep_bulk : ∀ t ∈ Ioc τ tLast, ∀ y : E,
        s (t, y) - s (t - τ, y) =
          ∑ k : Fin (N - 2),
            (Ik k).indicator (fun _ ↦ sStep ⟨k.1 + 1, by omega⟩ y - sStep ⟨k.1, by omega⟩ y) t := by
      intro t ht_mem y
      rw [timeStepInterp_sub_shift_eq_sum ht sStep hτ ⟨ht_mem.1, ht_mem.2.trans htLast_lt_T.le⟩ y,
        ← Finset.sum_subset (s₁ := Finset.univ.filter fun k : Fin (N - 1) ↦ k.1 < N - 2)
          (Finset.subset_univ _) (fun k _ hk ↦ indicator_of_notMem (fun hmem ↦ by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hk
            have : tGrid ⟨k.1 + 1, by omega⟩ = tLast :=
              congrArg tGrid (Fin.ext (by dsimp [tLast]; omega))
            linarith [hmem.1, ht_mem.2]) _)]
      refine Finset.sum_bij (fun k hk ↦ ⟨k.1, by simpa using hk⟩) (fun _ _ ↦ Finset.mem_univ _)
        (fun _ _ _ _ hab ↦ Fin.ext (congrArg (Fin.val (n := N - 2)) hab))
        (fun k _ ↦ ⟨⟨k.1, by omega⟩, by simp [k.2], rfl⟩)
        (fun k hk ↦ by
          have hk' : k.1 < N - 2 := by simpa using hk
          by_cases hm : t ∈ Ioc (tGrid ⟨k.1 + 1, by omega⟩) (tGrid ⟨k.1 + 1, by omega⟩ + τ)
          · rw [indicator_of_mem hm, indicator_of_mem (show t ∈ Ik ⟨k.1, hk'⟩ from ⟨ht_mem, hm⟩)]
          · rw [indicator_of_notMem hm,
              indicator_of_notMem (show t ∉ Ik ⟨k.1, hk'⟩ from fun h ↦ hm h.2)])
    have hterm_all := fun k : Fin (N - 2) ↦
      (hΨ_props k).2.2.2.2 (f := fun x ↦ sStep ⟨k.1 + 1, by omega⟩ x - sStep ⟨k.1, by omega⟩ x)
        ((hs_meas _).sub (hs_meas _)) (C_f := 2 * max M 0) (fun x ↦
          (abs_sub _ _).trans (by
            linarith [(hs_bdd ⟨k.1 + 1, by omega⟩ x).trans (le_max_left M 0),
              (hs_bdd ⟨k.1, by omega⟩ x).trans (le_max_left M 0)]))
    have h_inner_eq : ∀ z : E,
        ρ z * (∑ k : Fin (N - 2), ∫ y in K,
          (sStep ⟨k.1 + 1, by omega⟩ (y + z) - sStep ⟨k.1, by omega⟩ (y + z)) * W k y) =
        ρ z * ∫ p in A, (s (p.1, p.2 + z) - s (p.1 - τ, p.2 + z)) * w p := fun z ↦ by
      by_cases hz : z ∈ ball (0 : E) r
      · congr 1
        have hmap_z : MapsTo (· + z) K (U : Set E) :=
          fun y hy ↦ hrU y hy z (ball_subset_closedBall hz)
        have hint_k_prod : ∀ k : Fin (N - 2), IntegrableOn (fun p : ℝ × E ↦
              (Ik k).indicator (fun _ ↦ sStep ⟨k.1 + 1, by omega⟩ (p.2 + z) -
                sStep ⟨k.1, by omega⟩ (p.2 + z)) p.1 * w p) A volume := fun k ↦ by
          have hstep_z : AEStronglyMeasurable
              (fun y ↦ sStep ⟨k.1 + 1, by omega⟩ (y + z) - sStep ⟨k.1, by omega⟩ (y + z))
              (volume.restrict K) :=
            aestronglyMeasurable_comp_add_right_restrict hmap_z ((hs_meas _).sub (hs_meas _))
          have hmeas_p : AEStronglyMeasurable (fun p : ℝ × E ↦
              (Ik k).indicator (fun _ ↦ sStep ⟨k.1 + 1, by omega⟩ (p.2 + z) -
                sStep ⟨k.1, by omega⟩ (p.2 + z)) p.1 * w p) (volume.restrict A) := by
            rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
            exact (((hstep_z.comp_snd).indicator ((hIk_meas k).prod MeasurableSet.univ)).congr
              (Eventually.of_forall fun ⟨t, y⟩ ↦ by by_cases h : t ∈ Ik k <;> simp [h])).mul
              hw_sm.aestronglyMeasurable
          refine integrableOn_of_bdd (hfin_Ioc τ tLast) hmeas_p (C := 2 * max M 0) fun ⟨t, y⟩ ↦ ?_
          rw [abs_mul, hw_abs, mul_one]
          by_cases ht_ik : t ∈ Ik k
          · rw [indicator_of_mem ht_ik]
            exact (abs_sub _ _).trans (by
              linarith [(hs_bdd ⟨k.1 + 1, by omega⟩ (y + z)).trans (le_max_left M 0),
                (hs_bdd ⟨k.1, by omega⟩ (y + z)).trans (le_max_left M 0)])
          · rw [indicator_of_notMem ht_ik, abs_zero]; positivity
        have h_k_eq : ∀ k : Fin (N - 2),
            ∫ y in K, (sStep ⟨k.1 + 1, by omega⟩ (y + z) - sStep ⟨k.1, by omega⟩ (y + z)) * W k y =
            ∫ p in A, (Ik k).indicator (fun _ ↦ sStep ⟨k.1 + 1, by omega⟩ (p.2 + z) -
                sStep ⟨k.1, by omega⟩ (p.2 + z)) p.1 * w p := fun k ↦ by
          have hprod_int : Integrable (fun p : ℝ × E ↦
              (Ik k).indicator (fun _ ↦ sStep ⟨k.1 + 1, by omega⟩ (p.2 + z) -
                sStep ⟨k.1, by omega⟩ (p.2 + z)) p.1 * w p)
              ((volume.restrict (Ioc τ tLast)).prod (volume.restrict K)) := by
            rw [Measure.prod_restrict, ← Measure.volume_eq_prod]; exact hint_k_prod k
          rw [Measure.volume_eq_prod, ← Measure.prod_restrict, integral_prod_symm _ hprod_int]
          refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
          simp_rw [show ∀ t, (Ik k).indicator (fun _ ↦ sStep ⟨k.1 + 1, by omega⟩ (y + z) -
              sStep ⟨k.1, by omega⟩ (y + z)) t * w (t, y) =
              (sStep ⟨k.1 + 1, by omega⟩ (y + z) - sStep ⟨k.1, by omega⟩ (y + z)) *
                (Ik k).indicator (fun t' ↦ w (t', y)) t from fun t ↦ by
                  by_cases h : t ∈ Ik k <;> simp [h],
            integral_const_mul]
          rw [setIntegral_indicator (hIk_meas k), inter_eq_right.mpr inter_subset_left]
        simp_rw [h_k_eq]
        rw [← integral_finsetSum Finset.univ (fun k _ ↦ hint_k_prod k)]
        exact setIntegral_congr_fun hA_meas fun ⟨t, y⟩ ⟨ht_m, _⟩ ↦ by
          rw [← Finset.sum_mul, hstep_bulk t ht_m (y + z)]
      · have hρ0 : ρ z = 0 := by rw [← Function.notMem_support, φ_sp.support_normed_eq]; exact hz
        simp [hρ0]
    have hconv_sum : (∑ k : Fin (N - 2), ∫ x in (U : Set E),
        (sStep ⟨k.1 + 1, by omega⟩ x - sStep ⟨k.1, by omega⟩ x) * Ψ k x) =
        ∫ z, ρ z * ∫ p in A, (s (p.1, p.2 + z) - s (p.1 - τ, p.2 + z)) * w p := by
      rw [Finset.sum_congr rfl fun k _ ↦ (hterm_all k).2,
        ← integral_finsetSum Finset.univ (fun k _ ↦ (hterm_all k).1)]
      exact integral_congr_ae (Eventually.of_forall fun z ↦ by
        dsimp only; rw [← Finset.mul_sum]; exact h_inner_eq z)
    have hint_rhs : Integrable (fun z ↦ ρ z * ∫ p in A,
        (s (p.1, p.2 + z) - s (p.1 - τ, p.2 + z)) * w p) volume :=
      (integrable_finsetSum Finset.univ fun k _ ↦ (hterm_all k).1).congr
        (Eventually.of_forall fun z ↦ by dsimp only; rw [← Finset.mul_sum]; exact h_inner_eq z)
    have h_diff_z : ∀ z ∈ ball (0 : E) r,
        (∫ p in A, |s p - s (p.1 - τ, p.2)|) - 2 * η_sp ≤
          ∫ p in A, (s (p.1, p.2 + z) - s (p.1 - τ, p.2 + z)) * w p := fun z hz ↦ by
      have hmap_z : MapsTo (· + z) K (U : Set E) :=
        fun y hy ↦ hrU y hy z (ball_subset_closedBall hz)
      have hsub_A : A ⊆ Ioc τ T ×ˢ K := prod_mono_left (Ioc_subset_Ioc_right htLast_lt_T.le)
      have hmeas_sz : AEStronglyMeasurable (fun p : ℝ × E ↦ s (p.1, p.2 + z))
          (volume.restrict A) := by
        simpa only [sub_zero] using aestronglyMeasurable_timeStepInterp_shifted (tGrid := tGrid)
          hs_meas hmap_z hτ.le htLast_lt_T.le le_rfl
      have hmeas_sz_sh := aestronglyMeasurable_timeStepInterp_shifted (tGrid := tGrid) hs_meas
        hmap_z (a := τ) (b := tLast) (τ := τ) le_rfl htLast_lt_T.le hτ.le
      have hmeas_sA := hmeas_s_Ioc.mono_measure (Measure.restrict_mono hsub_A le_rfl)
      have hmeas_shA := hmeas_sh_Ioc.mono_measure (Measure.restrict_mono hsub_A le_rfl)
      have hint_a : IntegrableOn (fun p : ℝ × E ↦ (s p - s (p.1 - τ, p.2)) * w p) A volume :=
        integrableOn_of_bdd (hfin_Ioc τ tLast)
          ((hmeas_sA.sub hmeas_shA).mul hw_sm.aestronglyMeasurable) fun p ↦ by
            rw [abs_mul, hw_abs, mul_one]; exact hdiff_bdd _ _
      have hint_b : IntegrableOn (fun p : ℝ × E ↦ (s (p.1, p.2 + z) - s (p.1 - τ, p.2 + z)) * w p)
          A volume := integrableOn_of_bdd (hfin_Ioc τ tLast)
            ((hmeas_sz.sub hmeas_sz_sh).mul hw_sm.aestronglyMeasurable) fun p ↦ by
              rw [abs_mul, hw_abs, mul_one]; exact hdiff_bdd _ _
      have hint_e1 : IntegrableOn (fun p : ℝ × E ↦ |s (p.1, p.2 + z) - s p|) A volume :=
        integrableOn_of_bdd (hfin_Ioc τ tLast) (hmeas_sz.sub hmeas_sA).norm fun p ↦
          (abs_abs _).trans_le (hdiff_bdd _ _)
      have hint_e2 : IntegrableOn (fun p : ℝ × E ↦ |s (p.1 - τ, p.2 + z) - s (p.1 - τ, p.2)|)
          A volume := integrableOn_of_bdd (hfin_Ioc τ tLast) (hmeas_sz_sh.sub hmeas_shA).norm
            fun p ↦ (abs_abs _).trans_le (hdiff_bdd _ _)
      have hint_Q : IntegrableOn (fun p : ℝ × E ↦ |s (p.1, p.2 + z) - s p|)
          (Ioo 0 T ×ˢ K) volume := by
        have h1 : AEStronglyMeasurable (fun p : ℝ × E ↦ s (p.1, p.2 + z))
            (volume.restrict (Ioo 0 T ×ˢ K)) := by
          rw [Measure.volume_eq_prod, ← restrict_Ioc_prod_eq_Ioo, ← Measure.volume_eq_prod]
          simpa only [sub_zero] using aestronglyMeasurable_timeStepInterp_shifted (tGrid := tGrid)
            hs_meas hmap_z (a := 0) (b := T) (τ := 0) le_rfl le_rfl le_rfl
        have h2 := (aestronglyMeasurable_timeStepInterp (T := T) tGrid hs_meas).mono_measure
          (Measure.restrict_mono (prod_mono_right fun x hx ↦ by simpa using hmap0 hx) le_rfl)
        exact integrableOn_of_bdd ((isBounded_Ioo 0 T).prod hK.isBounded).measure_lt_top
          (h1.sub h2).norm fun p ↦ (abs_abs _).trans_le (hdiff_bdd _ _)
      have h_err1 : ∫ p in A, |s (p.1, p.2 + z) - s p| ≤ η_sp := by
        have hsub_ae : volume.restrict A ≤ volume.restrict (Ioo 0 T ×ˢ K) := by
          rw [Measure.volume_eq_prod, restrict_Ioc_prod_eq_Ioo, ← Measure.volume_eq_prod]
          exact Measure.restrict_mono (prod_mono_left (Ioo_subset_Ioo hτ.le htLast_lt_T.le)) le_rfl
        exact (integral_mono_measure hsub_ae (Eventually.of_forall fun _ ↦ abs_nonneg _)
          hint_Q).trans (h_sp z hz)
      have h_err2 : ∫ p in A, |s (p.1 - τ, p.2 + z) - s (p.1 - τ, p.2)| ≤ η_sp := by
        let _ : Measure.IsAddHaarMeasure (volume : Measure (ℝ × E)) :=
          Measure.prod.instIsAddHaarMeasure _ _
        rw [Measure.volume_eq_prod, restrict_Ioc_prod_eq_Ioo, ← Measure.volume_eq_prod,
          integral_congr_ae
            (g := fun p : ℝ × E ↦ |s ((p + (-τ, 0)).1, (p + (-τ, 0)).2 + z) - s (p + (-τ, 0))|)
            (Eventually.of_forall fun ⟨t, y⟩ ↦ by simp [sub_eq_add_neg])]
        exact (setIntegral_comp_add_right_le
          (fun ⟨t, y⟩ ⟨⟨h1t, h2t⟩, hy⟩ ↦ ⟨⟨by simp; linarith, by simp; linarith⟩, by
            simpa using hy⟩) hint_Q fun _ ↦ abs_nonneg _).trans (h_sp z hz)
      have h_int_sub : (∫ p in A, |s p - s (p.1 - τ, p.2)|) -
            (∫ p in A, (s (p.1, p.2 + z) - s (p.1 - τ, p.2 + z)) * w p) ≤
          (∫ p in A, |s (p.1, p.2 + z) - s p|) +
            ∫ p in A, |s (p.1 - τ, p.2 + z) - s (p.1 - τ, p.2)| := by
        rw [integral_congr_ae hw_mul, ← integral_sub hint_a hint_b, ← integral_add hint_e1 hint_e2]
        refine integral_mono (hint_a.sub hint_b) (hint_e1.add hint_e2) fun p ↦ ?_
        rw [show (s p - s (p.1 - τ, p.2)) * w p -
            (s (p.1, p.2 + z) - s (p.1 - τ, p.2 + z)) * w p =
            ((s p - s (p.1, p.2 + z)) + (s (p.1 - τ, p.2 + z) - s (p.1 - τ, p.2))) * w p by ring]
        exact (le_abs_self _).trans (by
          rw [abs_mul, hw_abs, mul_one, abs_sub_comm (s (p.1, p.2 + z))]; exact abs_add_le _ _)
      linarith
    have h_int_mono : ∫ z, ρ z * ((∫ p in A, |s p - s (p.1 - τ, p.2)|) - 2 * η_sp) ≤
        ∫ z, ρ z * ∫ p in A, (s (p.1, p.2 + z) - s (p.1 - τ, p.2 + z)) * w p :=
      integral_mono (φ_sp.integrable_normed.mul_const _) hint_rhs fun z ↦ by
        by_cases hz : z ∈ ball (0 : E) r
        · exact mul_le_mul_of_nonneg_left (h_diff_z z hz) (φ_sp.nonneg_normed z)
        · have hρ0 : ρ z = 0 := by rw [← Function.notMem_support, φ_sp.support_normed_eq]; exact hz
          simp [hρ0]
    rw [integral_mul_const, φ_sp.integral_normed, one_mul, ← hconv_sum] at h_int_mono
    linarith [h_int_mono, hdual_Φ]
  rw [show Ioc τ T ×ˢ K = A ∪ (Ioc tLast T ×ˢ K) by
      rw [← union_prod, Ioc_union_Ioc_eq_Ioc hτ_last.le htLast_lt_T.le],
    setIntegral_union (Set.disjoint_left.mpr fun ⟨t, _⟩ h1 h2 ↦ not_lt.mpr h1.1.2 h2.1.1)
      (measurableSet_Ioc.prod hK.measurableSet)
      (hint_Ioc.mono_set (prod_mono_left (Ioc_subset_Ioc_right htLast_lt_T.le)))
      (hint_Ioc.mono_set (prod_mono_left (Ioc_subset_Ioc_left hτ_last.le)))]
  linarith [hbulk, htail]

end TranslationEstimates

end PaperLib.PDE
