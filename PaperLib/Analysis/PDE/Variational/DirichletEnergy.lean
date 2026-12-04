module

public import PaperLib.Analysis.NonlinearPotentialPDE.PLaplacian.WeakSolution
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Convex.Uniform
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.Algebra.Module.Spaces.WeakDual
public import TauCeti.Analysis.Sobolev.W1p.Zero

import PaperLib.Analysis.Sobolev.WeightedSobolevInterval.WeakOperator
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.Analysis.Convex.Uniform.Basic
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.WeakCompact
import TauCeti.Analysis.Normed.Module.WeakSpace.Bounded
import TauCeti.Analysis.Normed.Module.WeakSpace.SeqCompact
import TauCeti.Analysis.Sobolev.FiniteMeasure
import TauCeti.Analysis.Sobolev.RellichKondrachov
import TauCeti.MeasureTheory.Function.Lp.DominatedConvergence
import TauCeti.MeasureTheory.Function.Lp.LIntegralRpow
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Function.Lp.UniformConvex
import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# The `p`-Dirichlet Energy Functional on `W1p0` and its `(S_+)` Property

This module develops variational analysis tools for the `p`-Laplacian on the homogeneous
Dirichlet Sobolev space `TauCeti.W1p0 μ Ω p` (`1 < p < ∞`), using only standard Lean axioms.

It reuses `PaperLib.IsCompactOperator.tendsto_of_tendsto_toWeakSpace` from
`PaperLib.Analysis.Sobolev.WeightedSobolevInterval.WeakOperator` and the canonical
`p`-Dirichlet energy `TauCeti.PDE.pDirichletEnergy` and weak pairing
`TauCeti.PDE.pLaplacePairing` / `TauCeti.PDE.pLaplacePairingL` from
`PaperLib.Analysis.NonlinearPotentialPDE.PLaplacian.WeakSolution`. The general Radon–Riesz,
Nemytskii `Lp`-continuity, uniform convexity of `W1p0`, and `W1p0` weak sequential compactness
lemmas are kept self-contained here because `PaperLib.Analysis.NormedSpace.KadecKlee`,
`PaperLib.Analysis.Sobolev.Duality.Basic`,
`PaperLib.Analysis.Sobolev.SharpStability.D1p0Compactness`, and
`PaperLib.Analysis.Variational.NemytskiiDifferentiability` do not currently compile under Lean
v4.36.0 and remain unmodified.

## Main declarations

* `PDE.Variational.tendsto_of_tendsto_toWeakSpace_of_tendsto_norm`: Radon–Riesz property in
  uniformly convex real normed spaces.
* `PDE.Variational.hasFDerivAt_of_hasDerivAt_add_smul`: continuous Gâteaux derivatives imply
  Fréchet differentiability.
* `PDE.Variational.continuous_nemytskii_Lp`: continuity of Carathéodory/Nemytskii operators
  between `Lp` spaces.
* `PDE.Variational.uniformConvexSpace_w1p0`,
  `PDE.Variational.exists_subseq_tendsto_toWeakSpace_w1p0`: uniform convexity and weak sequential
  compactness of `TauCeti.W1p0 μ Ω p` (`1 < p < ∞`).
* `PDE.Variational.pLaplacePairingW1p0L`, `PDE.Variational.pLaplacePairingW1p0L_def`,
  `PDE.Variational.pLaplacePairingW1p0L_apply`, `PDE.Variational.pLaplacePairing_two`,
  `PDE.Variational.pLaplacePairingW1p0L_sub_nonneg`: canonical restriction of
  `TauCeti.PDE.pLaplacePairingL` to `TauCeti.W1p0 μ Ω p` and basic properties.
* `PDE.Variational.continuous_pLaplacePairingW1p0L`,
  `PDE.Variational.hasFDerivAt_pDirichletEnergy_w1p0`,
  `PDE.Variational.contDiff_pDirichletEnergy_w1p0`: continuity of the restricted pairing and
  `C¹` Fréchet differentiability of `TauCeti.PDE.pDirichletEnergy` on `TauCeti.W1p0 μ Ω p`.
* `PDE.Variational.tendsto_of_tendsto_toWeakSpace_of_limsup_pLaplacePairing_le_zero`: the `(S_+)`
  monotonicity property of the `p`-Laplacian on `TauCeti.W1p0 μ Ω p`.
* `PDE.Variational.sPlus_witness_unitDisk2`: concrete non-degenerate witness for the `(S_+)`
  property on `B(0, 1) ⊆ ℝ²` with `p = 2`.
-/

public section

open Filter Topology TopologicalSpace Set MeasureTheory
open scoped NNReal ENNReal InnerProductSpace RealInnerProductSpace

namespace PDE.Variational

section AnalyticTools

/-- **Radon–Riesz property**: in a uniformly convex real normed space, weak convergence together
with convergence of norms implies strong convergence. -/
theorem tendsto_of_tendsto_toWeakSpace_of_tendsto_norm {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [UniformConvexSpace X] {u : ℕ → X} {x : X}
    (hw : Tendsto (fun n ↦ toWeakSpace ℝ X (u n)) atTop (𝓝 (toWeakSpace ℝ X x)))
    (hn : Tendsto (fun n ↦ ‖u n‖) atTop (𝓝 ‖x‖)) :
    Tendsto u atTop (𝓝 x) := by
  by_cases hx : x = 0
  · subst hx
    rw [norm_zero] at hn
    exact tendsto_zero_iff_norm_tendsto_zero.mpr hn
  · have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
    obtain ⟨φ, hφ_norm, hφ_x⟩ := exists_dual_vector ℝ x hxpos.ne'
    have hφ_x' : φ x = ‖x‖ := by simpa using hφ_x
    have hφ_lim : Tendsto (fun n ↦ φ (u n)) atTop (𝓝 ‖x‖) := by
      rw [← hφ_x']
      exact (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hw) φ
    have hyn_pos : ∀ᶠ n in atTop, 0 < ‖u n‖ := hn.eventually (Ioi_mem_nhds hxpos)
    let y : ℕ → X := fun n ↦ (‖u n‖)⁻¹ • u n
    let y₀ : X := (‖x‖)⁻¹ • x
    have hy₀ : ‖y₀‖ = 1 := by
      simp [y₀, norm_smul, inv_mul_cancel₀ hxpos.ne']
    have hy_norm : ∀ᶠ n in atTop, ‖y n‖ = 1 := by
      filter_upwards [hyn_pos] with n hn0
      simp [y, norm_smul, inv_mul_cancel₀ hn0.ne']
    have hsum_lim : Tendsto (fun n ↦ ‖y n + y₀‖) atTop (𝓝 2) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
        (g := fun n ↦ φ (y n + y₀)) (h := fun _ ↦ (2 : ℝ)) ?_ tendsto_const_nhds ?_ ?_
      · have h1 : Tendsto (fun n ↦ (‖u n‖)⁻¹ * φ (u n)) atTop (𝓝 (‖x‖⁻¹ * ‖x‖)) :=
          (hn.inv₀ hxpos.ne').mul hφ_lim
        have h2 : ‖x‖⁻¹ * ‖x‖ + ‖x‖⁻¹ * ‖x‖ = 2 := by
          rw [inv_mul_cancel₀ hxpos.ne']; norm_num
        have hsum : Tendsto (fun n ↦ (‖u n‖)⁻¹ * φ (u n) + ‖x‖⁻¹ * ‖x‖) atTop (𝓝 2) := by
          simpa [h2] using h1.add (tendsto_const_nhds (x := ‖x‖⁻¹ * ‖x‖))
        refine hsum.congr fun n ↦ ?_
        simp [y, y₀, map_add, map_smul, smul_eq_mul, hφ_x']
      · filter_upwards with n
        calc φ (y n + y₀) ≤ |φ (y n + y₀)| := le_abs_self _
          _ ≤ ‖φ‖ * ‖y n + y₀‖ := φ.le_opNorm _
          _ = ‖y n + y₀‖ := by rw [hφ_norm, one_mul]
      · filter_upwards [hy_norm] with n hyn
        calc ‖y n + y₀‖ ≤ ‖y n‖ + ‖y₀‖ := norm_add_le _ _
          _ = 2 := by rw [hyn, hy₀]; norm_num
    have hy_tendsto : Tendsto y atTop (𝓝 y₀) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨δ, hδ, huc⟩ := UniformConvexSpace.uniform_convex (E := X) hε
      have hev1 : ∀ᶠ n in atTop, 2 - δ < ‖y n + y₀‖ :=
        hsum_lim.eventually (Ioi_mem_nhds (by linarith))
      obtain ⟨N, hN⟩ := (hev1.and hy_norm).exists_forall_of_atTop
      refine ⟨N, fun n hnN ↦ ?_⟩
      obtain ⟨hgt, hyn1⟩ := hN n hnN
      rw [dist_eq_norm]
      by_contra hge
      push Not at hge
      have := huc hyn1 hy₀ hge
      linarith
    have hrec : (fun n ↦ ‖u n‖ • y n) =ᶠ[atTop] u := by
      filter_upwards [hyn_pos] with n hn0
      simp [y, smul_smul, mul_inv_cancel₀ hn0.ne']
    have hlim : Tendsto (fun n ↦ ‖u n‖ • y n) atTop (𝓝 (‖x‖ • y₀)) := hn.smul hy_tendsto
    have hx_eq : ‖x‖ • y₀ = x := by simp [y₀, smul_smul, mul_inv_cancel₀ hxpos.ne']
    rw [hx_eq] at hlim
    exact hlim.congr' hrec

/-- Gateaux differentiability along segments together with continuity of the candidate derivative
implies Fréchet differentiability. -/
theorem hasFDerivAt_of_hasDerivAt_add_smul {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] {J : X → ℝ} {D : X → StrongDual ℝ X} {u : X}
    (hD : ContinuousAt D u)
    (hG : ∀ (h : X) (t : ℝ), HasDerivAt (fun s : ℝ ↦ J (u + s • h)) (D (u + t • h) h) t) :
    HasFDerivAt J (D u) u := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro c hc
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp hD c hc
  rw [Metric.eventually_nhds_iff]
  refine ⟨δ, hδ, fun h hh ↦ ?_⟩
  rw [dist_zero_right] at hh
  obtain ⟨θ, hθ, hslope⟩ := exists_hasDerivAt_eq_slope (fun s : ℝ ↦ J (u + s • h))
    (fun s : ℝ ↦ D (u + s • h) h) zero_lt_one
    (fun s _ ↦ (hG h s).continuousAt.continuousWithinAt)
    (fun s _ ↦ hG h s)
  simp only [zero_smul, add_zero, one_smul, sub_zero, div_one] at hslope
  have hdiff : J (u + h) - J u - D u h = (D (u + θ • h) - D u) h := by
    simp [← hslope]
  rw [hdiff]
  have hθdist : dist (u + θ • h) u < δ := by
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hθ.1]
    calc θ * ‖h‖ ≤ 1 * ‖h‖ := mul_le_mul_of_nonneg_right hθ.2.le (norm_nonneg h)
      _ = ‖h‖ := one_mul _
      _ < δ := hh
  have hDle : ‖D (u + θ • h) - D u‖ ≤ c := by
    have := hball hθdist
    rw [dist_eq_norm] at this
    exact this.le
  calc ‖(D (u + θ • h) - D u) h‖
      ≤ ‖D (u + θ • h) - D u‖ * ‖h‖ := (D (u + θ • h) - D u).le_opNorm h
    _ ≤ c * ‖h‖ := mul_le_mul_of_nonneg_right hDle (norm_nonneg h)

private theorem exists_strictMono_norm_sub_le {X : Type*} [NormedAddCommGroup X]
    {u : ℕ → X} {v : X} (hu : Tendsto u atTop (𝓝 v)) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∀ k, ‖u (σ k) - v‖ ≤ (1 / 2 : ℝ) ^ k := by
  have hstep : ∀ k N, ∃ m ≥ N, ‖u m - v‖ ≤ (1 / 2 : ℝ) ^ k := fun k N ↦ by
    obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp hu ((1 / 2 : ℝ) ^ k) (by positivity)
    exact ⟨max M N, le_max_right _ _, by
      have := hM (max M N) (le_max_left _ _)
      rw [dist_eq_norm] at this
      exact this.le⟩
  choose f hf_ge hf_le using hstep
  let σ : ℕ → ℕ := Nat.rec (f 0 0) (fun k prev ↦ f (k + 1) (prev + 1))
  refine ⟨σ, strictMono_nat_of_lt_succ fun k ↦ Nat.lt_of_succ_le (hf_ge (k + 1) (σ k + 1)), ?_⟩
  intro k
  cases k with
  | zero => exact hf_le 0 0
  | succ k => exact hf_le (k + 1) (σ k + 1)

private theorem memLp_rpow_sum_enorm {α F : Type*} [MeasurableSpace α] {ν : Measure α}
    [NormedAddCommGroup F] {p r : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ r)]
    (hp_top : p ≠ ∞) (hr_top : r ≠ ∞) {v : Lp F p ν} {H : α → ℝ≥0∞}
    (hH_meas : AEMeasurable H ν) (hH_lt_top : ∀ᵐ x ∂ν, H x < ∞)
    (hH_eLp : eLpNorm H p ν ≤ 2) :
    MemLp (fun x ↦ (‖v x‖ + (H x).toReal) ^ (p.toReal / r.toReal)) r ν := by
  have hp0 : p ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one Fact.out)
  have hr0 : r ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one Fact.out)
  have hppos : 0 < p.toReal := ENNReal.toReal_pos hp0 hp_top
  have hrpos : 0 < r.toReal := ENNReal.toReal_pos hr0 hr_top
  have hH_memLp : MemLp (fun x ↦ (H x).toReal) p ν := by
    have hae : (fun x ↦ ‖(H x).toReal‖ₑ) =ᵐ[ν] H := by
      filter_upwards [hH_lt_top] with x hx
      rw [Real.eNorm_eq_ofReal ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hx.ne]
    rw [memLp_iff, ← eLpNorm_eNorm _ hH_meas.ennreal_toReal.aestronglyMeasurable,
      eLpNorm_congr_ae hae]
    exact lt_of_le_of_lt hH_eLp (by norm_num)
  have hvH : MemLp (fun x ↦ ‖v x‖ + (H x).toReal) p ν := (Lp.memLp v).norm.add hH_memLp
  have hpow_meas : AEStronglyMeasurable
      (fun x ↦ (‖v x‖ + (H x).toReal) ^ (p.toReal / r.toReal)) ν :=
    (hvH.aestronglyMeasurable.aemeasurable.pow_const _).aestronglyMeasurable
  rw [memLp_iff, ← ENNReal.rpow_lt_top_iff_of_pos hrpos,
    ← eLpNorm_eNorm _ hpow_meas,
    TauCeti.eLpNorm_rpow_eq_lintegral hr0 hr_top hpow_meas.eNorm]
  have hae : (fun x ↦ ‖(‖v x‖ + (H x).toReal) ^ (p.toReal / r.toReal)‖ₑ ^ r.toReal) =ᵐ[ν]
      fun x ↦ ‖ ‖v x‖ + (H x).toReal‖ₑ ^ p.toReal := by
    filter_upwards with x
    have hnn : 0 ≤ ‖v x‖ + (H x).toReal := add_nonneg (norm_nonneg _) ENNReal.toReal_nonneg
    rw [Real.eNorm_eq_ofReal (Real.rpow_nonneg hnn _), Real.eNorm_eq_ofReal hnn,
      ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg hnn (p.toReal / r.toReal)) hrpos.le,
      ← Real.rpow_mul hnn, div_mul_cancel₀ _ hrpos.ne',
      ← ENNReal.ofReal_rpow_of_nonneg hnn hppos.le]
  rw [lintegral_congr_ae hae,
    ← TauCeti.eLpNorm_rpow_eq_lintegral hp0 hp_top hvH.aestronglyMeasurable.eNorm,
    eLpNorm_eNorm _ hvH.aestronglyMeasurable]
  exact ENNReal.rpow_lt_top_of_nonneg hppos.le hvH.eLpNorm_lt_top.ne

/-- Continuity of a Carathéodory/Nemytskii operator `Lp F p ν → Lp G r ν` under almost-everywhere
fiber continuity and pointwise growth bounded by an `L^r` background function plus
`C * ‖y‖ ^ (p / r)`. -/
theorem continuous_nemytskii_Lp {α F G : Type*} [MeasurableSpace α] {ν : Measure α}
    [NormedAddCommGroup F] [NormedAddCommGroup G]
    {p r : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ r)] (hp_top : p ≠ ∞) (hr_top : r ≠ ∞)
    {ψ : α → F → G} (hψ : ∀ᵐ x ∂ν, Continuous (ψ x)) {b : α → ℝ} (hb : MemLp b r ν)
    {C : ℝ} (hC : 0 ≤ C)
    (hgrowth : ∀ᵐ x ∂ν, ∀ y, ‖ψ x y‖ ≤ b x + C * ‖y‖ ^ (p.toReal / r.toReal))
    (hmem : ∀ u : Lp F p ν, MemLp (fun x ↦ ψ x (u x)) r ν) :
    Continuous (fun u : Lp F p ν ↦ (hmem u).toLp (fun x ↦ ψ x (u x))) := by
  have hp0 : p ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one Fact.out)
  rw [continuous_iff_seqContinuous]
  intro u v huv
  refine tendsto_of_subseq_tendsto fun φ hφ ↦ ?_
  obtain ⟨σ, hσ, hfast⟩ := exists_strictMono_norm_sub_le (huv.comp hφ)
  let w : ℕ → Lp F p ν := fun k ↦ u (φ (σ k))
  let H : α → ℝ≥0∞ := fun x ↦ ∑' k, ‖w k x - v x‖ₑ
  have hmeas_d : ∀ k, AEMeasurable (fun x ↦ ‖w k x - v x‖ₑ) ν := fun k ↦
    ((Lp.aestronglyMeasurable (w k)).sub (Lp.aestronglyMeasurable v)).eNorm
  have hpart_le : ∀ N : ℕ,
      eLpNorm (fun x ↦ ∑ k ∈ Finset.range N, ‖w k x - v x‖ₑ) p ν ≤ 2 := fun N ↦ by
    have hsum_le : eLpNorm (fun x ↦ ∑ k ∈ Finset.range N, ‖w k x - v x‖ₑ) p ν ≤
        ∑ k ∈ Finset.range N, eLpNorm (fun x ↦ ‖w k x - v x‖ₑ) p ν := by
      induction N with
      | zero => simp
      | succ N ih =>
          simp_rw [Finset.sum_range_succ]
          have hadd := eLpNorm_add_le (μ := ν)
            (f := fun x ↦ ∑ k ∈ Finset.range N, ‖w k x - v x‖ₑ)
            (g := fun x ↦ ‖w N x - v x‖ₑ) (Fact.out : 1 ≤ p)
          calc eLpNorm (fun x ↦ ∑ k ∈ Finset.range N, ‖w k x - v x‖ₑ + ‖w N x - v x‖ₑ) p ν
              ≤ eLpNorm (fun x ↦ ∑ k ∈ Finset.range N, ‖w k x - v x‖ₑ) p ν +
                  eLpNorm (fun x ↦ ‖w N x - v x‖ₑ) p ν := hadd
            _ ≤ (∑ k ∈ Finset.range N, eLpNorm (fun x ↦ ‖w k x - v x‖ₑ) p ν) +
                  eLpNorm (fun x ↦ ‖w N x - v x‖ₑ) p ν := by gcongr
    refine hsum_le.trans ?_
    have hterm : ∀ k, eLpNorm (fun x ↦ ‖w k x - v x‖ₑ) p ν ≤ (1 / 2 : ℝ≥0∞) ^ k := fun k ↦ by
      have hae : (fun x ↦ ‖w k x - v x‖ₑ) =ᵐ[ν] fun x ↦ ‖(w k - v) x‖ₑ := by
        filter_upwards [Lp.coeFn_sub (w k) v] with x hx
        rw [hx, Pi.sub_apply]
      rw [eLpNorm_congr_ae hae, eLpNorm_eNorm _ (Lp.aestronglyMeasurable (w k - v)),
        ← Lp.eNorm_def]
      calc ‖w k - v‖ₑ = ENNReal.ofReal ‖w k - v‖ := by rw [ofReal_norm]
        _ ≤ ENNReal.ofReal ((1 / 2 : ℝ) ^ k) := ENNReal.ofReal_le_ofReal (hfast k)
        _ = (1 / 2 : ℝ≥0∞) ^ k := by
            rw [ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_div_of_pos (by norm_num)]
            simp
    calc ∑ k ∈ Finset.range N, eLpNorm (fun x ↦ ‖w k x - v x‖ₑ) p ν
        ≤ ∑ k ∈ Finset.range N, (1 / 2 : ℝ≥0∞) ^ k := Finset.sum_le_sum fun k _ ↦ hterm k
      _ ≤ ∑' k : ℕ, (1 / 2 : ℝ≥0∞) ^ k := sum_le_tsum _
      _ = 2 := by rw [ENNReal.tsum_geometric]; norm_num
  have hH_meas : AEMeasurable H ν := AEMeasurable.tsum hmeas_d
  have hH_eLp : eLpNorm H p ν ≤ 2 := by
    have hlim_part : ∀ x,
        Tendsto (fun N ↦ ∑ k ∈ Finset.range N, ‖w k x - v x‖ₑ) atTop (𝓝 (H x)) :=
      fun x ↦ ENNReal.tendsto_nat_tsum (fun k ↦ ‖w k x - v x‖ₑ)
    exact TauCeti.eLpNorm_ennreal_le_of_ae_tendsto
      (f := fun N x ↦ ∑ k ∈ Finset.range N, ‖w k x - v x‖ₑ)
      (fun N ↦ Finset.aemeasurable_fun_sum _ fun k _ ↦ hmeas_d k)
      (Filter.Eventually.of_forall hlim_part)
      (Filter.Eventually.frequently (Filter.Eventually.of_forall hpart_le))
  have hH_lt_top : ∀ᵐ x ∂ν, H x < ∞ :=
    TauCeti.ae_lt_top_of_eLpNorm_ne_top hp0 (lt_of_le_of_lt hH_eLp (by norm_num)).ne
  have hae_lim : ∀ᵐ x ∂ν, Tendsto (fun k ↦ ψ x (w k x)) atTop (𝓝 (ψ x (v x))) := by
    filter_upwards [hH_lt_top, hψ] with x hx hcx
    have hsum : Summable (fun k ↦ ‖w k x - v x‖) := by
      have htsum_ne : (∑' k, ENNReal.ofReal ‖w k x - v x‖) ≠ ∞ := by
        simpa [H, ofReal_norm] using hx.ne
      exact (ENNReal.summable_toReal htsum_ne).congr fun k ↦
        ENNReal.toReal_ofReal (norm_nonneg _)
    have hw_lim : Tendsto (fun k ↦ w k x) atTop (𝓝 (v x)) :=
      tendsto_iff_norm_sub_tendsto_zero.mpr hsum.tendsto_atTop_zero
    exact hcx.continuousAt.tendsto.comp hw_lim
  let hdom : α → ℝ := fun x ↦ b x + C * (‖v x‖ + (H x).toReal) ^ (p.toReal / r.toReal)
  have hdom_memLp : MemLp hdom r ν :=
    hb.add ((memLp_rpow_sum_enorm hp_top hr_top hH_meas hH_lt_top hH_eLp).const_mul C)
  have hbound : ∀ k, ∀ᵐ x ∂ν, ‖ψ x (w k x)‖ ≤ hdom x := fun k ↦ by
    filter_upwards [hH_lt_top, hgrowth] with x hx hgx
    have hwk_le : ‖w k x‖ ≤ ‖v x‖ + (H x).toReal := by
      have hdk : ‖w k x - v x‖ ≤ (H x).toReal := by
        have hle : ‖w k x - v x‖ₑ ≤ H x := le_tsum (fun j ↦ ‖w j x - v x‖ₑ) k
        have := ENNReal.toReal_mono hx.ne hle
        rwa [← ofReal_norm, ENNReal.toReal_ofReal (norm_nonneg _)] at this
      calc ‖w k x‖ = ‖(w k x - v x) + v x‖ := by abel_nf
        _ ≤ ‖w k x - v x‖ + ‖v x‖ := norm_add_le _ _
        _ ≤ ‖v x‖ + (H x).toReal := by linarith
    refine (hgx (w k x)).trans ?_
    dsimp only [hdom]
    gcongr
  have hv_bound : ∀ᵐ x ∂ν, ‖ψ x (v x)‖ ≤ hdom x := by
    filter_upwards [hgrowth] with x hgx
    refine (hgx (v x)).trans ?_
    dsimp only [hdom]
    gcongr
    exact le_add_of_nonneg_right ENNReal.toReal_nonneg
  let g₀ : Lp G r ν := (hmem v).toLp (fun x ↦ ψ x (v x))
  have hlim_sub : Tendsto (fun k ↦ eLpNorm ((fun x ↦ ψ x (w k x)) - ⇑g₀) r ν) atTop (𝓝 0) := by
    refine TauCeti.tendsto_eLpNorm_sub_of_ae_tendsto (C := 2) hr_top
      (Filter.Eventually.of_forall fun k ↦ (hmem (w k)).aestronglyMeasurable) hdom_memLp
      (Filter.Eventually.of_forall fun k ↦ ?_) ?_
    · filter_upwards [hbound k, hv_bound, (hmem v).coeFn_toLp] with x hwk hvv hvx
      have hle : ‖ψ x (w k x) - g₀ x‖ ≤ 2 * ‖hdom x‖ := by
        rw [hvx]
        calc ‖ψ x (w k x) - ψ x (v x)‖
            ≤ ‖ψ x (w k x)‖ + ‖ψ x (v x)‖ := norm_sub_le _ _
          _ ≤ hdom x + hdom x := add_le_add hwk hvv
          _ = 2 * hdom x := by ring
          _ ≤ 2 * |hdom x| := mul_le_mul_of_nonneg_left (le_abs_self _) (by norm_num)
      rw [← ofReal_norm, ← ofReal_norm]
      calc ENNReal.ofReal ‖ψ x (w k x) - g₀ x‖
          ≤ ENNReal.ofReal (2 * ‖hdom x‖) := ENNReal.ofReal_le_ofReal hle
        _ = (2 : ℝ≥0) * ENNReal.ofReal ‖hdom x‖ := by
            rw [ENNReal.ofReal_mul (by norm_num)]; simp
    · filter_upwards [hae_lim, (hmem v).coeFn_toLp] with x hx hvx
      rw [hvx]
      exact hx
  refine ⟨σ, (Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).mpr ?_⟩
  refine hlim_sub.congr fun k ↦ ?_
  exact eLpNorm_congr_ae ((hmem (w k)).coeFn_toLp.sub EventuallyEq.rfl).symm

end AnalyticTools

section DirichletEnergy

attribute [local instance] TauCeti.W1p0.instNormedAddCommGroup

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} [μ.IsAddHaarMeasure]

/-- For `1 < p < ∞`, the zero-trace Sobolev space `W1p0 μ Ω p` is uniformly convex. -/
theorem uniformConvexSpace_w1p0 (Ω : Opens E) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : 1 < p) (hp_top : p ≠ ∞) :
    UniformConvexSpace (TauCeti.W1p0 μ Ω p) := by
  have hjet : UniformConvexSpace (TauCeti.Sobolev1JetLp μ Ω p) :=
    MeasureTheory.Lp.uniformConvexSpace hp hp_top
  have hw1p : UniformConvexSpace (TauCeti.W1p μ Ω p) :=
    @Submodule.uniformConvexSpace ℝ (TauCeti.Sobolev1JetLp μ Ω p) _ _ _ hjet
      (TauCeti.w1pSubmodule μ Ω p).toSubmodule
  exact @Submodule.uniformConvexSpace ℝ (TauCeti.W1p μ Ω p) _ _ _ hw1p
    (TauCeti.w1p0Submodule μ Ω p).toSubmodule

/-- Reflexive weak sequential compactness in `W1p0 μ Ω p` for `1 < p < ∞`. -/
theorem exists_subseq_tendsto_toWeakSpace_w1p0 (Ω : Opens E) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : 1 < p) (hp_top : p ≠ ∞) {u : ℕ → TauCeti.W1p0 μ Ω p}
    (hu : Bornology.IsBounded (range u)) :
    ∃ (x : TauCeti.W1p0 μ Ω p) (φ : ℕ → ℕ), StrictMono φ ∧
      Tendsto (fun n ↦ toWeakSpace ℝ (TauCeti.W1p0 μ Ω p) (u (φ n))) atTop
        (𝓝 (toWeakSpace ℝ (TauCeti.W1p0 μ Ω p) x)) := by
  have : UniformConvexSpace (TauCeti.W1p0 μ Ω p) := uniformConvexSpace_w1p0 Ω hp hp_top
  have hrefl : Function.Surjective
      (NormedSpace.inclusionInDoubleDual ℝ (TauCeti.W1p0 μ Ω p)) :=
    TauCeti.surjective_inclusionInDoubleDual_of_uniformConvexSpace
  obtain ⟨R, hR⟩ := hu.subset_closedBall 0
  have hcomp : IsCompact (toWeakSpace ℝ (TauCeti.W1p0 μ Ω p) '' Metric.closedBall 0 R) :=
    TauCeti.isCompact_toWeakSpace_closedBall hrefl 0 R
  have ht2 : T2Space (WeakSpace ℝ (TauCeti.W1p0 μ Ω p)) := inferInstance
  have hclosed : IsClosed (toWeakSpace ℝ (TauCeti.W1p0 μ Ω p) '' Metric.closedBall 0 R) :=
    @IsCompact.isClosed _ _ ht2 _ hcomp
  exact TauCeti.tendsto_subseq_toWeakSpace_of_isCompact_closure
    (K := Metric.closedBall 0 R) (by simpa [hclosed.closure_eq] using hcomp)
    fun n ↦ hR (mem_range_self n)

/-- Canonical restriction of the weak `p`-Laplace pairing functional
`TauCeti.PDE.pLaplacePairingL` to the zero-trace Sobolev space `TauCeti.W1p0 μ Ω p`. -/
noncomputable def pLaplacePairingW1p0L (μ : Measure E) [μ.IsAddHaarMeasure]
    (Ω : Opens E) {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ ∞)
    (u : TauCeti.W1p0 μ Ω p) : StrongDual ℝ (TauCeti.W1p0 μ Ω p) :=
  (TauCeti.PDE.pLaplacePairingL hp hp_top (u : TauCeti.W1p μ Ω p)).comp
    (TauCeti.w1p0Submodule μ Ω p).toSubmodule.subtypeL

/-- Definitional unfolding of `pLaplacePairingW1p0L`. -/
theorem pLaplacePairingW1p0L_def (Ω : Opens E) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : 1 < p) (hp_top : p ≠ ∞) (u : TauCeti.W1p0 μ Ω p) :
    pLaplacePairingW1p0L μ Ω hp hp_top u =
      (TauCeti.PDE.pLaplacePairingL hp hp_top (u : TauCeti.W1p μ Ω p)).comp
        (TauCeti.w1p0Submodule μ Ω p).toSubmodule.subtypeL := by
  rfl

/-- Evaluation of `pLaplacePairingW1p0L` agrees with `TauCeti.PDE.pLaplacePairing`. -/
@[simp, grind =]
theorem pLaplacePairingW1p0L_apply (Ω : Opens E) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : 1 < p) (hp_top : p ≠ ∞) (u v : TauCeti.W1p0 μ Ω p) :
    pLaplacePairingW1p0L μ Ω hp hp_top u v =
      TauCeti.PDE.pLaplacePairing (u : TauCeti.W1p μ Ω p) (v : TauCeti.W1p μ Ω p) := by
  rw [pLaplacePairingW1p0L_def, ContinuousLinearMap.comp_apply, Submodule.coe_subtypeL,
    Submodule.coe_subtype, TauCeti.PDE.pLaplacePairingL_apply]

omit [FiniteDimensional ℝ E] in
/-- For `p = 2`, the weak `p`-Laplace pairing reduces to the `L²` inner product of gradients. -/
theorem pLaplacePairing_two (Ω : Opens E) (u v : TauCeti.W1p μ Ω 2) :
    TauCeti.PDE.pLaplacePairing u v =
      ∫ x in Ω, ⟪TauCeti.W1p.gradient u x, TauCeti.W1p.gradient v x⟫_ℝ ∂μ := by
  simp [TauCeti.PDE.pLaplacePairing_def, TauCeti.PDE.pLaplaceVec_two]

/-- Monotonicity of `pLaplacePairingW1p0L`: `0 ≤ (A_p(u) - A_p(v))(u - v)` for all
`u, v ∈ TauCeti.W1p0 μ Ω p`. -/
theorem pLaplacePairingW1p0L_sub_nonneg (Ω : Opens E) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : 1 < p) (hp_top : p ≠ ∞) (u v : TauCeti.W1p0 μ Ω p) :
    0 ≤ (pLaplacePairingW1p0L μ Ω hp hp_top u - pLaplacePairingW1p0L μ Ω hp hp_top v) (u - v) := by
  simpa [pLaplacePairingW1p0L_apply] using
    TauCeti.PDE.pLaplacePairing_sub_nonneg hp hp_top
      (u : TauCeti.W1p μ Ω p) (v : TauCeti.W1p μ Ω p)

omit [FiniteDimensional ℝ E] [BorelSpace E] [μ.IsAddHaarMeasure] in
private theorem memLp_pLaplaceVec (Ω : Opens E) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : 1 < p) (hp_top : p ≠ ∞) (g : Lp E p (μ.restrict Ω)) :
    MemLp (fun x ↦ TauCeti.PDE.pLaplaceVec p.toReal (g x))
      (ENNReal.conjExponent p) (μ.restrict Ω) := by
  have hp_gt : 1 < p.toReal := by simpa using ENNReal.toReal_strict_mono hp_top hp
  have hq0 : ENNReal.conjExponent p ≠ 0 := ENNReal.HolderConjugate.ne_zero _ p
  have hq_top : ENNReal.conjExponent p ≠ ∞ :=
    ((ENNReal.HolderConjugate.lt_top_iff_one_lt _ p).mpr hp).ne
  have hq_eq : (ENNReal.conjExponent p).toReal = p.toReal / (p.toReal - 1) :=
    (ENNReal.HolderConjugate.toReal (q := ENNReal.conjExponent p) hp_gt).conjugate_eq
  rw [← integrable_norm_rpow_iff
    ((TauCeti.PDE.continuous_pLaplaceVec hp_gt).comp_aestronglyMeasurable
      (Lp.aestronglyMeasurable g)) hq0 hq_top]
  have hnorm_eq : (fun x ↦ ‖TauCeti.PDE.pLaplaceVec p.toReal (g x)‖ ^
      (ENNReal.conjExponent p).toReal) = fun x ↦ ‖g x‖ ^ p.toReal := by
    funext x
    rw [TauCeti.PDE.norm_pLaplaceVec hp_gt, hq_eq, ← Real.rpow_mul (norm_nonneg _),
      mul_div_cancel₀ _ (sub_pos.mpr hp_gt).ne']
  rw [hnorm_eq]
  exact (Lp.memLp g).integrable_norm_rpow (zero_lt_one.trans hp).ne' hp_top

private theorem norm_pLaplacePairingW1p0L_sub_le (Ω : Opens E) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : 1 < p) (hp_top : p ≠ ∞) (u w : TauCeti.W1p0 μ Ω p) :
    ‖pLaplacePairingW1p0L μ Ω hp hp_top u - pLaplacePairingW1p0L μ Ω hp hp_top w‖ ≤
      ‖(memLp_pLaplaceVec Ω hp hp_top
          (TauCeti.W1p.gradient (u : TauCeti.W1p μ Ω p))).toLp _ -
        (memLp_pLaplaceVec Ω hp hp_top
          (TauCeti.W1p.gradient (w : TauCeti.W1p μ Ω p))).toLp _‖ := by
  let _ : Fact (1 ≤ ENNReal.conjExponent p) :=
    ⟨ENNReal.HolderConjugate.one_le (ENNReal.conjExponent p) p⟩
  set Ju := (memLp_pLaplaceVec Ω hp hp_top
    (TauCeti.W1p.gradient (u : TauCeti.W1p μ Ω p))).toLp _
  set Jw := (memLp_pLaplaceVec Ω hp hp_top
    (TauCeti.W1p.gradient (w : TauCeti.W1p μ Ω p))).toLp _
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v ↦ ?_
  simp only [sub_apply, pLaplacePairingW1p0L_apply]
  have hint_u := TauCeti.PDE.integrable_inner_pLaplaceVec_gradient hp hp_top
    (u : TauCeti.W1p μ Ω p) (v : TauCeti.W1p μ Ω p)
  have hint_w := TauCeti.PDE.integrable_inner_pLaplaceVec_gradient hp hp_top
    (w : TauCeti.W1p μ Ω p) (v : TauCeti.W1p μ Ω p)
  set h1 := (innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ).holder 1 (Ju - Jw)
    (TauCeti.W1p.gradient (v : TauCeti.W1p μ Ω p))
  have hdiff_eq : TauCeti.PDE.pLaplacePairing (u : TauCeti.W1p μ Ω p) (v : TauCeti.W1p μ Ω p) -
      TauCeti.PDE.pLaplacePairing (w : TauCeti.W1p μ Ω p) (v : TauCeti.W1p μ Ω p) =
      ∫ x, h1 x ∂μ.restrict Ω := by
    rw [TauCeti.PDE.pLaplacePairing_def, TauCeti.PDE.pLaplacePairing_def,
      ← integral_sub hint_u hint_w]
    refine integral_congr_ae ?_
    filter_upwards [(innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ).coeFn_holder (r := (1 : ℝ≥0∞)) (Ju - Jw)
        (TauCeti.W1p.gradient (v : TauCeti.W1p μ Ω p)),
      (memLp_pLaplaceVec Ω hp hp_top
        (TauCeti.W1p.gradient (u : TauCeti.W1p μ Ω p))).coeFn_toLp,
      (memLp_pLaplaceVec Ω hp hp_top
        (TauCeti.W1p.gradient (w : TauCeti.W1p μ Ω p))).coeFn_toLp,
      Lp.coeFn_sub Ju Jw] with x hh hu hw hsub
    dsimp only [h1] at hh ⊢
    rw [hh, hsub, Pi.sub_apply, hu, hw, innerSL_apply_apply, inner_sub_left]
  have hnorm_inner : ‖(innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ)‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by rw [innerSL_apply_norm, one_mul]
  calc ‖TauCeti.PDE.pLaplacePairing (u : TauCeti.W1p μ Ω p) (v : TauCeti.W1p μ Ω p) -
        TauCeti.PDE.pLaplacePairing (w : TauCeti.W1p μ Ω p) (v : TauCeti.W1p μ Ω p)‖
      = ‖∫ x, h1 x ∂μ.restrict Ω‖ := by rw [hdiff_eq]
    _ ≤ ‖h1‖ := by simpa only [L1.integral_eq_integral] using L1.norm_integral_le h1
    _ ≤ 1 * ‖Ju - Jw‖ * ‖TauCeti.W1p.gradient (v : TauCeti.W1p μ Ω p)‖ :=
        ((innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ).norm_holder_apply_apply_le (r := (1 : ℝ≥0∞))
          (Ju - Jw) (TauCeti.W1p.gradient (v : TauCeti.W1p μ Ω p))).trans (by gcongr)
    _ ≤ ‖Ju - Jw‖ * ‖v‖ := by
        rw [one_mul]
        exact mul_le_mul_of_nonneg_left (TauCeti.W1p.norm_gradient_le (v : TauCeti.W1p μ Ω p))
          (norm_nonneg _)

/-- Continuity of `pLaplacePairingW1p0L μ Ω hp hp_top` from `TauCeti.W1p0 μ Ω p` into its strong
dual. -/
theorem continuous_pLaplacePairingW1p0L (Ω : Opens E) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : 1 < p) (hp_top : p ≠ ∞) :
    Continuous (pLaplacePairingW1p0L μ Ω hp hp_top) := by
  have hp_gt : 1 < p.toReal := by simpa using ENNReal.toReal_strict_mono hp_top hp
  let r : ℝ≥0∞ := ENNReal.conjExponent p
  have hr1 : Fact (1 ≤ r) := ⟨ENNReal.HolderConjugate.one_le r p⟩
  have hr_top : r ≠ ∞ := ((ENNReal.HolderConjugate.lt_top_iff_one_lt r p).mpr hp).ne
  have hr_eq : r.toReal = p.toReal / (p.toReal - 1) :=
    (ENNReal.HolderConjugate.toReal (q := r) hp_gt).conjugate_eq
  have hdiv : p.toReal / r.toReal = p.toReal - 1 := by
    rw [hr_eq]
    field_simp
  have hNcont : Continuous (fun g : Lp E p (μ.restrict Ω) ↦
      (memLp_pLaplaceVec Ω hp hp_top g).toLp
        (fun x ↦ TauCeti.PDE.pLaplaceVec p.toReal (g x))) :=
    continuous_nemytskii_Lp hp_top hr_top
      (Filter.Eventually.of_forall fun _ ↦ TauCeti.PDE.continuous_pLaplaceVec hp_gt)
      (MemLp.zero : MemLp (fun _ : E ↦ (0 : ℝ)) r (μ.restrict Ω)) zero_le_one
      (Filter.Eventually.of_forall fun _ y ↦ by
        simp only [Pi.zero_apply, zero_add, one_mul, hdiv]
        exact (TauCeti.PDE.norm_pLaplaceVec hp_gt y).le)
      (memLp_pLaplaceVec Ω hp hp_top)
  have hgrad_cont : Continuous (fun u : TauCeti.W1p0 μ Ω p ↦
      TauCeti.W1p.gradient (u : TauCeti.W1p μ Ω p)) :=
    (TauCeti.W1p.gradientL.comp (TauCeti.w1p0Submodule μ Ω p).toSubmodule.subtypeL).continuous.congr
      fun u ↦ by simp [TauCeti.W1p.gradientL_apply]
  have hcomp : Continuous (fun u : TauCeti.W1p0 μ Ω p ↦
      (memLp_pLaplaceVec Ω hp hp_top (TauCeti.W1p.gradient (u : TauCeti.W1p μ Ω p))).toLp
        (fun x ↦ TauCeti.PDE.pLaplaceVec p.toReal
          (TauCeti.W1p.gradient (u : TauCeti.W1p μ Ω p) x))) := hNcont.comp hgrad_cont
  rw [Metric.continuous_iff]
  intro u ε hε
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp (hcomp.continuousAt (x := u)) ε hε
  refine ⟨δ, hδ, fun w hw ↦ ?_⟩
  rw [dist_eq_norm]
  exact lt_of_le_of_lt (norm_pLaplacePairingW1p0L_sub_le Ω hp hp_top w u)
    (by simpa [dist_eq_norm] using hball hw)

/-- Fréchet differentiability of `TauCeti.PDE.pDirichletEnergy` restricted to `TauCeti.W1p0 μ Ω p`
for `1 < p < ∞`. -/
theorem hasFDerivAt_pDirichletEnergy_w1p0 (Ω : Opens E) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : 1 < p) (hp_top : p ≠ ∞) (u : TauCeti.W1p0 μ Ω p) :
    HasFDerivAt
      (fun w : TauCeti.W1p0 μ Ω p ↦ TauCeti.PDE.pDirichletEnergy (w : TauCeti.W1p μ Ω p))
      (pLaplacePairingW1p0L μ Ω hp hp_top u) u := by
  refine hasFDerivAt_of_hasDerivAt_add_smul
    ((continuous_pLaplacePairingW1p0L Ω hp hp_top).continuousAt (x := u)) fun h t₀ ↦ ?_
  have hd := TauCeti.PDE.hasDerivAt_pDirichletEnergy_line hp hp_top
    ((u + t₀ • h : TauCeti.W1p0 μ Ω p) : TauCeti.W1p μ Ω p) (h : TauCeti.W1p μ Ω p)
  have hshift : HasDerivAt (fun s : ℝ ↦ s - t₀) 1 t₀ := by
    simpa using (hasDerivAt_id t₀).sub_const t₀
  have hcomp := hd.comp_of_eq t₀ hshift (sub_self t₀).symm
  refine (hcomp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ ?_)).congr_deriv ?_
  · congr 1
    simp only [Submodule.coe_add, Submodule.coe_smul_of_tower]
    module
  · rw [mul_one, pLaplacePairingW1p0L_apply]

/-- The `p`-Dirichlet energy restricted to `TauCeti.W1p0 μ Ω p` is `C¹` for `1 < p < ∞`. -/
theorem contDiff_pDirichletEnergy_w1p0 (Ω : Opens E) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : 1 < p) (hp_top : p ≠ ∞) :
    ContDiff ℝ 1
      (fun w : TauCeti.W1p0 μ Ω p ↦ TauCeti.PDE.pDirichletEnergy (w : TauCeti.W1p μ Ω p)) := by
  rw [contDiff_one_iff_fderiv]
  refine ⟨fun u ↦ (hasFDerivAt_pDirichletEnergy_w1p0 Ω hp hp_top u).differentiableAt, ?_⟩
  have hfeq :
      fderiv ℝ (fun w : TauCeti.W1p0 μ Ω p ↦
        TauCeti.PDE.pDirichletEnergy (w : TauCeti.W1p μ Ω p)) =
        pLaplacePairingW1p0L μ Ω hp hp_top := by
    ext u v
    rw [(hasFDerivAt_pDirichletEnergy_w1p0 Ω hp hp_top u).fderiv]
  rw [hfeq]
  exact continuous_pLaplacePairingW1p0L Ω hp hp_top

private theorem isBoundedUnder_pLaplacePairing_sub (Ω : Opens E) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : 1 < p) (hp_top : p ≠ ∞) {u : ℕ → TauCeti.W1p0 μ Ω p} (u₀ : TauCeti.W1p0 μ Ω p)
    {R : ℝ} (huR : ∀ n, ‖u n‖ ≤ R) :
    IsBoundedUnder (fun a b : ℝ ↦ b ≥ a) atTop
      (fun n ↦ TauCeti.PDE.pLaplacePairing (u n : TauCeti.W1p μ Ω p)
        ((u n - u₀ : TauCeti.W1p0 μ Ω p) : TauCeti.W1p μ Ω p)) := by
  have hp1 : 1 < p.toReal := by simpa using ENNReal.toReal_strict_mono hp_top hp
  refine ⟨max R 0 ^ (p.toReal - 1) * (max R 0 + ‖u₀‖), Filter.eventually_map.mpr ?_⟩
  filter_upwards with n
  have h1 := TauCeti.PDE.abs_pLaplacePairing_le hp hp_top
    (u n : TauCeti.W1p μ Ω p) ((u n - u₀ : TauCeti.W1p0 μ Ω p) : TauCeti.W1p μ Ω p)
  have h2 : ‖TauCeti.W1p.gradient (u n : TauCeti.W1p μ Ω p)‖ ≤ max R 0 :=
    (TauCeti.W1p.norm_gradient_le (u n : TauCeti.W1p μ Ω p)).trans
      ((huR n).trans (le_max_left R 0))
  have h3 : ‖TauCeti.W1p.gradient ((u n - u₀ : TauCeti.W1p0 μ Ω p) : TauCeti.W1p μ Ω p)‖ ≤
      max R 0 + ‖u₀‖ := by
    refine (TauCeti.W1p.norm_gradient_le _).trans ?_
    change ‖u n - u₀‖ ≤ max R 0 + ‖u₀‖
    linarith [norm_sub_le (u n) u₀, huR n, le_max_left R 0]
  have h4 : |TauCeti.PDE.pLaplacePairing (u n : TauCeti.W1p μ Ω p)
      ((u n - u₀ : TauCeti.W1p0 μ Ω p) : TauCeti.W1p μ Ω p)| ≤
      max R 0 ^ (p.toReal - 1) * (max R 0 + ‖u₀‖) :=
    h1.trans (mul_le_mul (Real.rpow_le_rpow (norm_nonneg _) h2 (by linarith)) h3
      (norm_nonneg _) (Real.rpow_nonneg (le_max_right R 0) _))
  exact (abs_le.mp h4).2

private theorem norm_grad_sub_le_pLaplacePairing_sub (Ω : Opens E) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : 1 < p) (hp_top : p ≠ ∞) (u u₀ : TauCeti.W1p0 μ Ω p) :
    ‖TauCeti.W1p.gradient (u : TauCeti.W1p μ Ω p)‖ ^ p.toReal -
      ‖TauCeti.W1p.gradient (u : TauCeti.W1p μ Ω p)‖ ^ (p.toReal - 1) *
        ‖TauCeti.W1p.gradient (u₀ : TauCeti.W1p μ Ω p)‖ ≤
      TauCeti.PDE.pLaplacePairing (u : TauCeti.W1p μ Ω p)
        ((u - u₀ : TauCeti.W1p0 μ Ω p) : TauCeti.W1p μ Ω p) := by
  have hsub : ((u - u₀ : TauCeti.W1p0 μ Ω p) : TauCeti.W1p μ Ω p) =
      (u : TauCeti.W1p μ Ω p) - (u₀ : TauCeti.W1p μ Ω p) := rfl
  rw [hsub, TauCeti.PDE.pLaplacePairing_sub_right hp hp_top,
    TauCeti.PDE.pLaplacePairing_self hp hp_top]
  have hle : TauCeti.PDE.pLaplacePairing (u : TauCeti.W1p μ Ω p) (u₀ : TauCeti.W1p μ Ω p) ≤
      ‖TauCeti.W1p.gradient (u : TauCeti.W1p μ Ω p)‖ ^ (p.toReal - 1) *
        ‖TauCeti.W1p.gradient (u₀ : TauCeti.W1p μ Ω p)‖ :=
    (le_abs_self _).trans (TauCeti.PDE.abs_pLaplacePairing_le hp hp_top _ _)
  linarith

private theorem tendsto_norm_gradient_of_limsup_le_zero (Ω : Opens E) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : 1 < p) (hp_top : p ≠ ∞) {u : ℕ → TauCeti.W1p0 μ Ω p} {u₀ : TauCeti.W1p0 μ Ω p}
    (hw : Tendsto (fun n ↦ toWeakSpace ℝ (TauCeti.W1p0 μ Ω p) (u n)) atTop
      (𝓝 (toWeakSpace ℝ (TauCeti.W1p0 μ Ω p) u₀)))
    (hbdd : IsBoundedUnder (fun a b : ℝ ↦ b ≥ a) atTop
      (fun n ↦ TauCeti.PDE.pLaplacePairing (u n : TauCeti.W1p μ Ω p)
        ((u n - u₀ : TauCeti.W1p0 μ Ω p) : TauCeti.W1p μ Ω p)))
    (hlim : Filter.limsup (fun n ↦ TauCeti.PDE.pLaplacePairing (u n : TauCeti.W1p μ Ω p)
      ((u n - u₀ : TauCeti.W1p0 μ Ω p) : TauCeti.W1p μ Ω p)) atTop ≤ 0) :
    Tendsto (fun n ↦ ‖TauCeti.W1p.gradient (u n : TauCeti.W1p μ Ω p)‖) atTop
      (𝓝 ‖TauCeti.W1p.gradient (u₀ : TauCeti.W1p μ Ω p)‖) := by
  have hp1 : 1 < p.toReal := by simpa using ENNReal.toReal_strict_mono hp_top hp
  have hlt_ev : ∀ ε > 0, ∀ᶠ n in atTop,
      TauCeti.PDE.pLaplacePairing (u n : TauCeti.W1p μ Ω p)
        ((u n - u₀ : TauCeti.W1p0 μ Ω p) : TauCeti.W1p μ Ω p) < ε := fun ε hε ↦
    eventually_lt_of_limsup_lt (lt_of_le_of_lt hlim hε) hbdd
  let gu : ℕ → Lp E p (μ.restrict Ω) := fun n ↦ TauCeti.W1p.gradient (u n : TauCeti.W1p μ Ω p)
  let g₀ : Lp E p (μ.restrict Ω) := TauCeti.W1p.gradient (u₀ : TauCeti.W1p μ Ω p)
  by_cases h0 : ‖g₀‖ = 0
  · rw [h0, Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := (hlt_ev (ε ^ p.toReal) (Real.rpow_pos_of_pos hε _)).exists_forall_of_atTop
    refine ⟨N, fun n hn ↦ ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
    have h1 := norm_grad_sub_le_pLaplacePairing_sub Ω hp hp_top (u n) u₀
    change ‖gu n‖ ^ p.toReal - ‖gu n‖ ^ (p.toReal - 1) * ‖g₀‖ ≤ _ at h1
    rw [h0, mul_zero, sub_zero] at h1
    have hlt : ‖gu n‖ ^ p.toReal < ε ^ p.toReal := lt_of_le_of_lt h1 (hN n hn)
    by_contra hge
    push Not at hge
    have := Real.rpow_le_rpow hε.le hge (by linarith : 0 ≤ p.toReal)
    linarith
  · have hpos : 0 < ‖g₀‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hupper : ∀ᶠ n in atTop, ‖gu n‖ < ‖g₀‖ + ε := by
      filter_upwards [hlt_ev (‖g₀‖ ^ (p.toReal - 1) * ε)
        (mul_pos (Real.rpow_pos_of_pos hpos _) hε)] with n hn
      by_contra hge
      push Not at hge
      have hgn : ‖g₀‖ ≤ ‖gu n‖ := by linarith
      have hgn_pos : 0 < ‖gu n‖ := lt_of_lt_of_le hpos hgn
      have hfac : ‖gu n‖ ^ p.toReal - ‖gu n‖ ^ (p.toReal - 1) * ‖g₀‖ =
          ‖gu n‖ ^ (p.toReal - 1) * (‖gu n‖ - ‖g₀‖) := by
        rw [mul_sub, ← Real.rpow_add_one hgn_pos.ne']; ring_nf
      have hge2 : ‖g₀‖ ^ (p.toReal - 1) * ε ≤
          ‖gu n‖ ^ (p.toReal - 1) * (‖gu n‖ - ‖g₀‖) :=
        mul_le_mul (Real.rpow_le_rpow hpos.le hgn (by linarith)) (by linarith) hε.le
          (Real.rpow_nonneg hgn_pos.le _)
      have hlow := norm_grad_sub_le_pLaplacePairing_sub Ω hp hp_top (u n) u₀
      change ‖gu n‖ ^ p.toReal - ‖gu n‖ ^ (p.toReal - 1) * ‖g₀‖ ≤ _ at hlow
      linarith
    have hlower : ∀ᶠ n in atTop, ‖g₀‖ - ε < ‖gu n‖ := by
      have hw_eval : Tendsto (fun n ↦ pLaplacePairingW1p0L μ Ω hp hp_top u₀ (u n)) atTop
          (𝓝 (pLaplacePairingW1p0L μ Ω hp hp_top u₀ u₀)) :=
        (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hw)
          (pLaplacePairingW1p0L μ Ω hp hp_top u₀)
      simp_rw [pLaplacePairingW1p0L_apply] at hw_eval
      rw [TauCeti.PDE.pLaplacePairing_self hp hp_top] at hw_eval
      change Tendsto (fun n ↦ TauCeti.PDE.pLaplacePairing (u₀ : TauCeti.W1p μ Ω p)
        (u n : TauCeti.W1p μ Ω p)) atTop (𝓝 (‖g₀‖ ^ p.toReal)) at hw_eval
      have hlt_pow : ‖g₀‖ ^ (p.toReal - 1) * (‖g₀‖ - ε) < ‖g₀‖ ^ p.toReal := by
        have : ‖g₀‖ ^ p.toReal = ‖g₀‖ ^ (p.toReal - 1) * ‖g₀‖ := by
          rw [← Real.rpow_add_one hpos.ne']; ring_nf
        rw [this]
        exact mul_lt_mul_of_pos_left (by linarith) (Real.rpow_pos_of_pos hpos _)
      filter_upwards [hw_eval.eventually (Ioi_mem_nhds hlt_pow)] with n hn
      have hle_un : TauCeti.PDE.pLaplacePairing (u₀ : TauCeti.W1p μ Ω p)
          (u n : TauCeti.W1p μ Ω p) ≤ ‖g₀‖ ^ (p.toReal - 1) * ‖gu n‖ :=
        (le_abs_self _).trans (TauCeti.PDE.abs_pLaplacePairing_le hp hp_top _ _)
      have hmul_lt : ‖g₀‖ ^ (p.toReal - 1) * (‖g₀‖ - ε) <
          ‖g₀‖ ^ (p.toReal - 1) * ‖gu n‖ := lt_of_lt_of_le hn hle_un
      exact lt_of_mul_lt_mul_left hmul_lt (Real.rpow_nonneg hpos.le _)
    obtain ⟨N, hN⟩ := (hupper.and hlower).exists_forall_of_atTop
    refine ⟨N, fun n hn ↦ ?_⟩
    rw [Real.dist_eq, abs_lt]
    obtain ⟨h1, h2⟩ := hN n hn
    constructor <;> linarith

/-- **The `(S_+)` monotonicity property of the `p`-Laplacian on `W1p0 μ Ω p`**:
on a bounded open domain `Ω`, if `u_n ⇀ u₀` weakly in `W1p0 μ Ω p` (`1 < p < ∞`) and
`limsup (TauCeti.PDE.pLaplacePairing (u n) (u n - u₀)) ≤ 0`, then `u_n → u₀` strongly in
`W1p0 μ Ω p`. -/
theorem tendsto_of_tendsto_toWeakSpace_of_limsup_pLaplacePairing_le_zero
    (Ω : Opens E) (hΩ : Bornology.IsBounded (Ω : Set E)) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : 1 < p) (hp_top : p ≠ ∞) {u : ℕ → TauCeti.W1p0 μ Ω p} {u₀ : TauCeti.W1p0 μ Ω p}
    (hw : Tendsto (fun n ↦ toWeakSpace ℝ (TauCeti.W1p0 μ Ω p) (u n)) atTop
      (𝓝 (toWeakSpace ℝ (TauCeti.W1p0 μ Ω p) u₀)))
    (hlim : Filter.limsup (fun n ↦ TauCeti.PDE.pLaplacePairing (u n : TauCeti.W1p μ Ω p)
      ((u n - u₀ : TauCeti.W1p0 μ Ω p) : TauCeti.W1p μ Ω p)) atTop ≤ 0) :
    Tendsto u atTop (𝓝 u₀) := by
  have : UniformConvexSpace (Lp E p (μ.restrict Ω)) :=
    MeasureTheory.Lp.uniformConvexSpace hp hp_top
  let gradL : TauCeti.W1p0 μ Ω p →L[ℝ] Lp E p (μ.restrict Ω) :=
    TauCeti.W1p.gradientL.comp (TauCeti.w1p0Submodule μ Ω p).toSubmodule.subtypeL
  have hgradL_apply (w : TauCeti.W1p0 μ Ω p) :
      gradL w = TauCeti.W1p.gradient (w : TauCeti.W1p μ Ω p) := by
    simp only [gradL, ContinuousLinearMap.comp_apply, Submodule.coe_subtypeL,
      Submodule.coe_subtype, TauCeti.W1p.gradientL_apply]
  have hgrad_w : Tendsto (fun n ↦ toWeakSpace ℝ (Lp E p (μ.restrict Ω)) (gradL (u n))) atTop
      (𝓝 (toWeakSpace ℝ (Lp E p (μ.restrict Ω)) (gradL u₀))) := by
    rw [TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto]
    intro f
    exact (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hw) (f.comp gradL)
  obtain ⟨R, hR⟩ := hw.isBounded_range_of_toWeakSpace.subset_closedBall 0
  have huR : ∀ n, ‖u n‖ ≤ R := fun n ↦ by
    simpa [Metric.mem_closedBall, dist_zero_right] using hR (mem_range_self n)
  have hbdd := isBoundedUnder_pLaplacePairing_sub Ω hp hp_top u₀ huR
  have hnorm_lim := tendsto_norm_gradient_of_limsup_le_zero Ω hp hp_top hw hbdd hlim
  simp_rw [← hgradL_apply] at hnorm_lim
  have hgrad_strong : Tendsto (fun n ↦ gradL (u n)) atTop (𝓝 (gradL u₀)) :=
    tendsto_of_tendsto_toWeakSpace_of_tendsto_norm hgrad_w hnorm_lim
  have hval_strong : Tendsto (fun n ↦ TauCeti.W1p0.valueL (u n)) atTop
      (𝓝 (TauCeti.W1p0.valueL u₀)) :=
    PaperLib.IsCompactOperator.tendsto_of_tendsto_toWeakSpace
      (TauCeti.W1p0.isCompactOperator_valueL (mu := μ) (Omega := Ω) (p := p) hp_top hΩ) hw
  rw [tendsto_iff_norm_sub_tendsto_zero] at hgrad_strong hval_strong ⊢
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
    (by simpa only [add_zero] using hval_strong.add hgrad_strong)
  have h1 : ‖u n - u₀‖ ≤
      ‖TauCeti.W1p.value ((u n - u₀ : TauCeti.W1p0 μ Ω p) : TauCeti.W1p μ Ω p)‖ +
        ‖TauCeti.W1p.gradient ((u n - u₀ : TauCeti.W1p0 μ Ω p) : TauCeti.W1p μ Ω p)‖ :=
    TauCeti.W1p.norm_le_norm_value_add_norm_gradient _
  have hval_eq : ‖TauCeti.W1p.value ((u n - u₀ : TauCeti.W1p0 μ Ω p) : TauCeti.W1p μ Ω p)‖ =
      ‖TauCeti.W1p0.valueL (u n) - TauCeti.W1p0.valueL u₀‖ := by
    rw [← map_sub, TauCeti.W1p0.valueL_apply]
  have hgrad_eq : ‖TauCeti.W1p.gradient ((u n - u₀ : TauCeti.W1p0 μ Ω p) : TauCeti.W1p μ Ω p)‖ =
      ‖gradL (u n) - gradL u₀‖ := by
    rw [← map_sub, hgradL_apply]
  rw [hval_eq, hgrad_eq] at h1
  exact h1

private theorem exists_w1p0_two_grad_ne_zero [Nontrivial E] (Ω : Opens E)
    (hΩ_ne : (Ω : Set E).Nonempty) (hΩ_bdd : Bornology.IsBounded (Ω : Set E)) :
    ∃ w₀ : TauCeti.W1p0 μ Ω 2,
      w₀ ≠ 0 ∧ TauCeti.W1p.gradient (w₀ : TauCeti.W1p μ Ω 2) ≠ 0 := by
  obtain ⟨w₀, hw₀_val⟩ := TauCeti.W1p0.exists_value_ne_zero (mu := μ) (Omega := Ω) (p := 2) hΩ_ne
  refine ⟨w₀, fun h ↦ hw₀_val (by
      rw [show (w₀ : TauCeti.W1p μ Ω 2) = 0 from congrArg Subtype.val h,
        TauCeti.W1p.value_zero]),
    fun hg ↦ ?_⟩
  have hδn : (2 : ℝ≥0∞).toReal⁻¹ - ((2 : ℝ≥0) : ℝ)⁻¹ < (Module.finrank ℝ E : ℝ)⁻¹ := by
    have hd : (0 : ℝ) < Module.finrank ℝ E := by exact_mod_cast Module.finrank_pos
    simpa using inv_pos.mpr hd
  have hpoinc := TauCeti.W1p.eLpNorm_value_le_mul_measure_rpow_mul_enorm_gradient_of_lt
    (mu := μ) (Omega := Ω) (p := (2 : ℝ≥0∞)) (by norm_num) hΩ_bdd.measure_lt_top.ne
    (q := (2 : ℝ≥0)) (by norm_num) (by norm_num) hδn
    ((_root_.ClosedSubmodule.mem_toSubmodule_iff _ _).1 w₀.2)
  rw [hg, eNorm_zero, mul_zero, nonpos_iff_eq_zero, eLpNorm_eq_zero_iff (by norm_num)] at hpoinc
  exact hw₀_val (Lp.ext (hpoinc.trans (Lp.coeFn_zero ℝ 2 (μ.restrict Ω)).symm))

private theorem sPlus_witness_of_grad_ne_zero (Ω : Opens E)
    (hΩ_bdd : Bornology.IsBounded (Ω : Set E))
    (w₀ : TauCeti.W1p0 μ Ω 2) (hw₀_ne : w₀ ≠ 0)
    (hgrad_ne : TauCeti.W1p.gradient (w₀ : TauCeti.W1p μ Ω 2) ≠ 0) :
    ∃ (u : ℕ → TauCeti.W1p0 μ Ω 2) (u₀ : TauCeti.W1p0 μ Ω 2),
      u₀ ≠ 0 ∧ TauCeti.W1p.gradient (u₀ : TauCeti.W1p μ Ω 2) ≠ 0 ∧
      (∀ n, u n ≠ u₀) ∧
      Tendsto (fun n ↦ toWeakSpace ℝ (TauCeti.W1p0 μ Ω 2) (u n)) atTop
        (𝓝 (toWeakSpace ℝ (TauCeti.W1p0 μ Ω 2) u₀)) ∧
      (∀ n, 0 < TauCeti.PDE.pLaplacePairing (u n : TauCeti.W1p μ Ω 2)
        ((u n - u₀ : TauCeti.W1p0 μ Ω 2) : TauCeti.W1p μ Ω 2)) ∧
      Filter.limsup (fun n ↦ TauCeti.PDE.pLaplacePairing (u n : TauCeti.W1p μ Ω 2)
        ((u n - u₀ : TauCeti.W1p0 μ Ω 2) : TauCeti.W1p μ Ω 2)) atTop ≤ 0 ∧
      Tendsto u atTop (𝓝 u₀) := by
  have hgrad_pos : 0 < ‖TauCeti.W1p.gradient (w₀ : TauCeti.W1p μ Ω 2)‖ ^ (2 : ℝ≥0∞).toReal := by
    rw [ENNReal.toReal_ofNat, Real.rpow_two]
    exact sq_pos_of_pos (norm_pos_iff.mpr hgrad_ne)
  let c : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
  have hc_pos : ∀ n, 0 < c n := fun n ↦ by dsimp only [c]; positivity
  have hc_lim : Tendsto c atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  let u : ℕ → TauCeti.W1p0 μ Ω 2 := fun n ↦ (1 + c n) • w₀
  have hu_ne : ∀ n, u n ≠ w₀ := fun n h ↦ by
    have hsub : u n - w₀ = c n • w₀ := by dsimp only [u]; module
    have h0 : c n • w₀ = 0 := by rw [← hsub, h, sub_self]
    exact hw₀_ne ((smul_eq_zero.mp h0).resolve_left (hc_pos n).ne')
  have hw : Tendsto (fun n ↦ toWeakSpace ℝ (TauCeti.W1p0 μ Ω 2) (u n)) atTop
      (𝓝 (toWeakSpace ℝ (TauCeti.W1p0 μ Ω 2) w₀)) := by
    rw [TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto]
    intro ℓ
    have hℓ : (fun n ↦ ℓ (u n)) = fun n ↦ (1 + c n) * ℓ w₀ := funext fun n ↦ by
      dsimp only [u]; rw [map_smul, smul_eq_mul]
    rw [hℓ]
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).add hc_lim).mul_const (ℓ w₀)
  have hpair_eq : ∀ n, TauCeti.PDE.pLaplacePairing (u n : TauCeti.W1p μ Ω 2)
      ((u n - w₀ : TauCeti.W1p0 μ Ω 2) : TauCeti.W1p μ Ω 2) =
      (1 + c n) * c n * ‖TauCeti.W1p.gradient (w₀ : TauCeti.W1p μ Ω 2)‖ ^
        (2 : ℝ≥0∞).toReal := fun n ↦ by
    have hsub : ((u n - w₀ : TauCeti.W1p0 μ Ω 2) : TauCeti.W1p μ Ω 2) =
        c n • (w₀ : TauCeti.W1p μ Ω 2) := by
      change (u n : TauCeti.W1p μ Ω 2) - (w₀ : TauCeti.W1p μ Ω 2) = _
      dsimp only [u]; simp only [Submodule.coe_smul_of_tower]; module
    have hu_coe : (u n : TauCeti.W1p μ Ω 2) = (1 + c n) • (w₀ : TauCeti.W1p μ Ω 2) := by
      dsimp only [u]; simp only [Submodule.coe_smul_of_tower]
    rw [hsub, hu_coe, pLaplacePairing_two]
    have hg1 : TauCeti.W1p.gradient ((1 + c n) • (w₀ : TauCeti.W1p μ Ω 2)) =ᵐ[μ.restrict Ω]
        fun x ↦ (1 + c n) • TauCeti.W1p.gradient (w₀ : TauCeti.W1p μ Ω 2) x := by
      rw [TauCeti.W1p.gradient_smul]; exact Lp.coeFn_smul _ _
    have hg2 : TauCeti.W1p.gradient (c n • (w₀ : TauCeti.W1p μ Ω 2)) =ᵐ[μ.restrict Ω]
        fun x ↦ c n • TauCeti.W1p.gradient (w₀ : TauCeti.W1p μ Ω 2) x := by
      rw [TauCeti.W1p.gradient_smul]; exact Lp.coeFn_smul _ _
    calc ∫ x in Ω, ⟪TauCeti.W1p.gradient ((1 + c n) • (w₀ : TauCeti.W1p μ Ω 2)) x,
          TauCeti.W1p.gradient (c n • (w₀ : TauCeti.W1p μ Ω 2)) x⟫_ℝ ∂μ
        = ∫ x in Ω, ((1 + c n) * c n) *
            ‖TauCeti.W1p.gradient (w₀ : TauCeti.W1p μ Ω 2) x‖ ^ 2 ∂μ := by
          refine integral_congr_ae ?_
          filter_upwards [hg1, hg2] with x h1 h2
          rw [h1, h2, real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq]
          ring
      _ = (1 + c n) * c n *
            ∫ x in Ω, ‖TauCeti.W1p.gradient (w₀ : TauCeti.W1p μ Ω 2) x‖ ^
              (2 : ℝ≥0∞).toReal ∂μ := by
          simp_rw [ENNReal.toReal_ofNat, Real.rpow_two, integral_const_mul]
      _ = (1 + c n) * c n * ‖TauCeti.W1p.gradient (w₀ : TauCeti.W1p μ Ω 2)‖ ^
            (2 : ℝ≥0∞).toReal := by
          rw [MeasureTheory.Lp.integral_norm_rpow_eq_norm_rpow (by norm_num) (by norm_num)]
  have hpair_pos : ∀ n, 0 < TauCeti.PDE.pLaplacePairing (u n : TauCeti.W1p μ Ω 2)
      ((u n - w₀ : TauCeti.W1p0 μ Ω 2) : TauCeti.W1p μ Ω 2) := fun n ↦ by
    rw [hpair_eq n]; exact mul_pos (mul_pos (by linarith [hc_pos n]) (hc_pos n)) hgrad_pos
  have hpair_lim : Tendsto (fun n ↦ TauCeti.PDE.pLaplacePairing (u n : TauCeti.W1p μ Ω 2)
      ((u n - w₀ : TauCeti.W1p0 μ Ω 2) : TauCeti.W1p μ Ω 2)) atTop (𝓝 0) := by
    simp_rw [hpair_eq]
    simpa using ((((tendsto_const_nhds (x := (1 : ℝ))).add hc_lim).mul hc_lim).mul_const
      (‖TauCeti.W1p.gradient (w₀ : TauCeti.W1p μ Ω 2)‖ ^ (2 : ℝ≥0∞).toReal))
  have hlimsup : Filter.limsup (fun n ↦ TauCeti.PDE.pLaplacePairing (u n : TauCeti.W1p μ Ω 2)
      ((u n - w₀ : TauCeti.W1p0 μ Ω 2) : TauCeti.W1p μ Ω 2)) atTop ≤ 0 :=
    hpair_lim.limsup_eq.le
  exact ⟨u, w₀, hw₀_ne, hgrad_ne, hu_ne, hw, hpair_pos, hlimsup,
    tendsto_of_tendsto_toWeakSpace_of_limsup_pLaplacePairing_le_zero Ω hΩ_bdd
      (by norm_num) (by norm_num) hw hlimsup⟩

/-- Concrete non-degenerate witness for the `(S_+)` property on the unit disk `B(0, 1) ⊆ ℝ²`
with `p = 2`: there exist a nonzero `u₀ ∈ H₀¹(B(0, 1))` with `∇u₀ ≠ 0` and a strictly
non-constant sequence `u n ⇀ u₀` with strictly positive pairings `A_2(u n, u n - u₀) > 0` whose
`limsup` is `≤ 0`, yielding `u n → u₀` strongly via
`tendsto_of_tendsto_toWeakSpace_of_limsup_pLaplacePairing_le_zero`. -/
theorem sPlus_witness_unitDisk2 :
    ∃ (u : ℕ → TauCeti.W1p0 (volume : Measure (EuclideanSpace ℝ (Fin 2)))
        ⟨Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1, Metric.isOpen_ball⟩ 2)
      (u₀ : TauCeti.W1p0 (volume : Measure (EuclideanSpace ℝ (Fin 2)))
        ⟨Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1, Metric.isOpen_ball⟩ 2),
      u₀ ≠ 0 ∧
      TauCeti.W1p.gradient (u₀ : TauCeti.W1p volume
        ⟨Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1, Metric.isOpen_ball⟩ 2) ≠ 0 ∧
      (∀ n, u n ≠ u₀) ∧
      Tendsto (fun n ↦ toWeakSpace ℝ (TauCeti.W1p0 volume
          ⟨Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1, Metric.isOpen_ball⟩ 2) (u n)) atTop
        (𝓝 (toWeakSpace ℝ (TauCeti.W1p0 volume
          ⟨Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1, Metric.isOpen_ball⟩ 2) u₀)) ∧
      (∀ n, 0 < TauCeti.PDE.pLaplacePairing (u n : TauCeti.W1p volume
          ⟨Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1, Metric.isOpen_ball⟩ 2)
        ((u n - u₀ : TauCeti.W1p0 volume
          ⟨Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1, Metric.isOpen_ball⟩ 2) :
          TauCeti.W1p volume
            ⟨Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1, Metric.isOpen_ball⟩ 2)) ∧
      Filter.limsup (fun n ↦ TauCeti.PDE.pLaplacePairing (u n : TauCeti.W1p volume
          ⟨Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1, Metric.isOpen_ball⟩ 2)
        ((u n - u₀ : TauCeti.W1p0 volume
          ⟨Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1, Metric.isOpen_ball⟩ 2) :
          TauCeti.W1p volume
            ⟨Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1, Metric.isOpen_ball⟩ 2)) atTop ≤ 0 ∧
      Tendsto u atTop (𝓝 u₀) := by
  let Ω : Opens (EuclideanSpace ℝ (Fin 2)) := ⟨Metric.ball 0 1, Metric.isOpen_ball⟩
  have hne : (Ω : Set (EuclideanSpace ℝ (Fin 2))).Nonempty :=
    ⟨0, Metric.mem_ball_self zero_lt_one⟩
  have hbdd : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin 2))) :=
    Metric.isBounded_ball
  have hhaar : (volume : Measure (EuclideanSpace ℝ (Fin 2))).IsAddHaarMeasure := inferInstance
  have hnt : Nontrivial (EuclideanSpace ℝ (Fin 2)) := inferInstance
  have hex := @exists_w1p0_two_grad_ne_zero (EuclideanSpace ℝ (Fin 2)) _ _ _ _ _
    (volume : Measure (EuclideanSpace ℝ (Fin 2))) hhaar hnt Ω hne hbdd
  obtain ⟨w₀, hw₀_ne, hgrad_ne⟩ := hex
  exact @sPlus_witness_of_grad_ne_zero (EuclideanSpace ℝ (Fin 2)) _ _ _ _ _
    (volume : Measure (EuclideanSpace ℝ (Fin 2))) hhaar Ω hbdd w₀ hw₀_ne hgrad_ne

end DirichletEnergy

end PDE.Variational
