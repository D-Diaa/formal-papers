/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import PaperLib.Analysis.PorousMedium.GrowingCauchy
public import PaperLib.Analysis.PorousMedium.GrowingWeak

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import PaperLib.Analysis.PDE.PorousMedium.CutoffSchauder
import PaperLib.Analysis.PDE.PorousMedium.SpatialC2Limits
import TauCeti.Analysis.PDE.Parabolic.Holder.Two

/-!
# Local `C²_x` Convergence of Compact-Cutoff Pressure Approximations for the PME

Proves under standard Lean axioms (`{propext, Classical.choice, Quot.sound}`), given BCP pressure
comparison and a.e. uniqueness as hypotheses, that compact-cutoff regularized classical pressure
solutions `vApprox n ε` with uniform gradient/Hessian bounds converge locally in `C²_x` as
`ε → 0⁺` (eventually in `n`) to limit profiles `vLim n`, and then `vLim n → v` locally in `C²_x`
as `n → ∞`, by combining:
1. Uniform local `C^{2+1/2, 1+1/4}` parabolic Schauder bounds from `CutoffSchauder`,
2. Spatial `C²` interpolation and equi-Lipschitz compact extraction from `SpatialC2Limits`,
3. Monotone `ε → 0⁺` convergence on compacta, and
4. Weak-solution passage and BCP uniqueness for `n → ∞`.

## References

- P. Bénilan, M. G. Crandall, M. Pierre, *Solutions of the porous medium equation in ℝ^N under
  optimal conditions on initial values*, Indiana Univ. Math. J. 33 (1984), no. 1, 51–87.
- O. A. Ladyženskaja, V. A. Solonnikov, N. N. Ural'ceva, *Linear and Quasi-linear Equations of
  Parabolic Type*, Transl. Math. Monogr. 23, AMS, 1968, Ch. IV–V.
- J. L. Vázquez, *The Porous Medium Equation*, Oxford Math. Monogr., Oxford Univ. Press, 2007,
  Ch. 9 & Ch. 12.
-/

public section
noncomputable section

namespace PaperLib.PorousMedium

open Filter MeasureTheory Metric Real Set Topology TauCeti
open TauCeti.ParabolicC2HolderSpace TauCeti.ParabolicSpaceTime
open scoped ContDiff ENNReal NNReal

/-! ### 3. Passing Weak and BCP Solutions to Locally Uniform Limits -/

private lemma isWeakDensitySolOn_of_tendstoUniformlyOn {d : ℕ} {m η : ℝ}
    (hm : 1 < m) (_hη0 : 0 < η)
    {uSeq : ℕ → EuclideanSpace ℝ (Fin d) → ℝ → ℝ} {u : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    (_hu_nn : ∀ x, ∀ t ∈ Set.Icc 0 η, 0 ≤ u x t)
    (hu_cont : ContinuousOn (Function.uncurry u) (Set.univ ×ˢ Set.Icc 0 η))
    (hweak : ∀ k : ℕ, _root_.PorousMedium.IsWeakDensitySolOn d m η (uSeq k))
    (hunif : ∀ R > 0, TendstoUniformlyOn (fun k (p : EuclideanSpace ℝ (Fin d) × ℝ) ↦ uSeq k p.1 p.2)
      (Function.uncurry u) atTop (Metric.closedBall 0 R ×ˢ Set.Icc 0 η)) :
    _root_.PorousMedium.IsWeakDensitySolOn d m η u := by
  have hsub_open : (Set.univ : Set (EuclideanSpace ℝ (Fin d))) ×ˢ Set.Ioo 0 η ⊆
      Set.univ ×ˢ Set.Icc 0 η :=
    Set.prod_mono Subset.rfl fun _ ht ↦ ⟨ht.1.le, ht.2.le⟩
  have hopen : IsOpen ((Set.univ : Set (EuclideanSpace ℝ (Fin d))) ×ˢ Set.Ioo 0 η) :=
    isOpen_univ.prod isOpen_Ioo
  have hu_loc : LocallyIntegrableOn (Function.uncurry u) (Set.univ ×ˢ Set.Ioo 0 η) volume :=
    (hu_cont.mono hsub_open).locallyIntegrableOn hopen.measurableSet
  have hum_cont : ContinuousOn (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ (u p.1 p.2) ^ m)
      (Set.univ ×ˢ Set.Icc 0 η) :=
    hu_cont.rpow_const fun _ _ ↦ Or.inr (by linarith)
  have hum_loc : LocallyIntegrableOn (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ (u p.1 p.2) ^ m)
      (Set.univ ×ˢ Set.Ioo 0 η) volume :=
    (hum_cont.mono hsub_open).locallyIntegrableOn hopen.measurableSet
  refine ⟨hu_loc, hum_loc, fun φ hφ_cd hφ_supp hφ_tsupp ↦ ?_⟩
  let K : Set (EuclideanSpace ℝ (Fin d) × ℝ) := tsupport (Function.uncurry φ)
  have hK_comp : IsCompact K := hφ_supp
  obtain ⟨R₀, hR₀⟩ := hK_comp.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin d) × ℝ)
  let R : ℝ := max R₀ 1
  have hR : 0 < R := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hK_sub : K ⊆ Metric.closedBall 0 R ×ˢ Set.Icc 0 η := fun p hp ↦ by
    have h1 : dist p (0 : EuclideanSpace ℝ (Fin d) × ℝ) ≤ R₀ := Metric.mem_closedBall.mp (hR₀ hp)
    have h2 : dist p.1 (0 : EuclideanSpace ℝ (Fin d)) ≤ R :=
      ((le_max_left (dist p.1 0) (dist p.2 0)).trans
        (by rw [Prod.dist_eq] at h1; exact h1)).trans (le_max_left _ _)
    exact ⟨Metric.mem_closedBall.mpr h2, (hφ_tsupp hp).2.1.le, (hφ_tsupp hp).2.2.le⟩
  have hdt_cont : Continuous (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦
      deriv (fun s ↦ φ p.1 s) p.2) := by
    have h1 : Continuous (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦
        fderiv ℝ (Function.uncurry φ) p (0, 1)) :=
      (hφ_cd.continuous_fderiv (by simp)).clm_apply continuous_const
    refine h1.congr fun p ↦ ?_
    have hfd := ((hφ_cd.differentiable (by simp) p).hasFDerivAt.comp p.2
      ((hasFDerivAt_const (𝕜 := ℝ) p.1 p.2).prodMk (hasFDerivAt_id (𝕜 := ℝ) p.2))).hasDerivAt.deriv
    simpa [Function.comp_def] using hfd.symm
  have hlap_cont : Continuous (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦
      Laplacian.laplacian (fun y ↦ φ y p.2) p.1) := by
    let inlL : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) × ℝ :=
      ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin d)) ℝ
    have hcd3 : ContDiff ℝ 2 (Function.uncurry φ) := hφ_cd.of_le (by decide)
    have hVx : ContDiff ℝ 1 (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦
        (fderiv ℝ (Function.uncurry φ) p).comp inlL) :=
      ((ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin d))
        (EuclideanSpace ℝ (Fin d) × ℝ) ℝ).flip inlL).contDiff.comp (hcd3.fderiv_right (m := 1)
          (by norm_num))
    let compInl := (ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin d))
      (EuclideanSpace ℝ (Fin d) × ℝ) (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)).flip inlL
    have hVxx : Continuous (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦
        (fderiv ℝ (fun q ↦ (fderiv ℝ (Function.uncurry φ) q).comp inlL) p).comp inlL) :=
      compInl.continuous.comp (hVx.continuous_fderiv (by simp))
    have hsum : Continuous (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦
        ∑ i : Fin d, ((fderiv ℝ (fun q ↦ (fderiv ℝ (Function.uncurry φ) q).comp inlL) p).comp inlL)
          (EuclideanSpace.single i 1) (EuclideanSpace.single i 1)) := by
      induction (Finset.univ : Finset (Fin d)) using Finset.cons_induction with
      | empty => exact continuous_const
      | cons a s ha ih =>
        simp only [Finset.sum_cons]
        exact ((hVxx.clm_apply continuous_const).clm_apply continuous_const).add ih
    refine hsum.congr fun p ↦ ?_
    rw [← TauCeti.PDE.sum_diag_hessianMatrix_eq_laplacian]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [TauCeti.PDE.hessianMatrix_apply]
    have hfd_slice : fderiv ℝ (fun z ↦ φ z p.2) =
        fun y ↦ (fderiv ℝ (Function.uncurry φ) (y, p.2)).comp inlL := by
      ext y v
      have hcomp := (hφ_cd.differentiable (by simp) (y, p.2)).hasFDerivAt.comp y
        ((hasFDerivAt_id (𝕜 := ℝ) y).prodMk (hasFDerivAt_const (𝕜 := ℝ) p.2 y))
      simpa [inlL, Function.comp_def] using congr_arg (fun L ↦ L v) hcomp.fderiv
    rw [hfd_slice]
    have hcomp2 := (hVx.differentiable (by simp) (p.1, p.2)).hasFDerivAt.comp p.1
      ((hasFDerivAt_id (𝕜 := ℝ) p.1).prodMk (hasFDerivAt_const (𝕜 := ℝ) p.2 p.1))
    simpa [inlL, Function.comp_def] using
      congr_arg (fun L ↦ L (EuclideanSpace.single i 1) (EuclideanSpace.single i 1))
        hcomp2.fderiv.symm
  obtain ⟨Mφ1, hMφ1⟩ := hK_comp.exists_bound_of_continuousOn hdt_cont.continuousOn
  obtain ⟨Mφ2, hMφ2⟩ := hK_comp.exists_bound_of_continuousOn hlap_cont.continuousOn
  obtain ⟨Mu, hMu⟩ :=
    ((isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) R).prod
      isCompact_Icc).exists_bound_of_continuousOn
      (hu_cont.mono (Set.prod_mono (subset_univ _) Subset.rfl))
  -- Actually `Mu` bound on `K`
  have hMu_nn : 0 ≤ max Mu 0 := le_max_right _ _
  have hMφ1_nn : 0 ≤ max Mφ1 0 := le_max_right _ _
  have hMφ2_nn : 0 ≤ max Mφ2 0 := le_max_right _ _
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp
    (Metric.tendstoUniformlyOn_iff.mp (hunif R hR) 1 one_pos)
  let B₁ : ℝ := (max Mu 0 + 1) * max Mφ1 0
  let B₂ : ℝ := (max Mu 0 + 1) ^ m * max Mφ2 0
  have hzero_dt : ∀ p : EuclideanSpace ℝ (Fin d) × ℝ, p ∉ K →
      deriv (fun s ↦ φ p.1 s) p.2 = 0 := fun p hp ↦ by
    have hev : (fun s ↦ φ p.1 s) =ᶠ[𝓝 p.2] 0 :=
      (notMem_tsupport_iff_eventuallyEq.mp hp).comp_tendsto
        (continuousAt_const.prodMk continuousAt_id : ContinuousAt (fun s ↦ (p.1, s)) p.2)
    simpa using hev.deriv_eq
  have hzero_lap : ∀ p : EuclideanSpace ℝ (Fin d) × ℝ, p ∉ K →
      Laplacian.laplacian (fun y ↦ φ y p.2) p.1 = 0 := fun p hp ↦ by
    have hev : (fun y ↦ φ y p.2) =ᶠ[𝓝 p.1] fun _ ↦ 0 :=
      (notMem_tsupport_iff_eventuallyEq.mp hp).comp_tendsto
        (continuousAt_id.prodMk continuousAt_const : ContinuousAt (fun y ↦ (y, p.2)) p.1)
    have hfd : fderiv ℝ (fun y ↦ φ y p.2) =ᶠ[𝓝 p.1] fun _ ↦ 0 :=
      hev.eventuallyEq_nhds.mono fun y hy ↦ by rw [hy.fderiv_eq, fderiv_const_apply]
    have hfd2 : fderiv ℝ (fderiv ℝ (fun y ↦ φ y p.2)) p.1 = 0 := by
      rw [hfd.fderiv_eq, fderiv_const_apply]
    rw [← TauCeti.PDE.sum_diag_hessianMatrix_eq_laplacian]
    simp [TauCeti.PDE.hessianMatrix_apply, hfd2]
  have hbound_u : ∀ k ≥ N₀, ∀ p ∈ K, |uSeq k p.1 p.2| ≤ max Mu 0 + 1 := fun k hk p hp ↦ by
    have h1 : |u p.1 p.2 - uSeq k p.1 p.2| < 1 := by
      simpa [Real.dist_eq, Function.uncurry] using hN₀ k hk p (hK_sub hp)
    have h2 : |u p.1 p.2| ≤ max Mu 0 :=
      (show |u p.1 p.2| ≤ Mu by
        simpa [Real.norm_eq_abs, Function.uncurry] using hMu p (hK_sub hp)).trans (le_max_left _ _)
    have htri := abs_sub_le (uSeq k p.1 p.2) (u p.1 p.2) 0
    rw [sub_zero, sub_zero, abs_sub_comm (uSeq k p.1 p.2) (u p.1 p.2)] at htri
    linarith
  have hbound_um : ∀ k ≥ N₀, ∀ p ∈ K, |(uSeq k p.1 p.2) ^ m| ≤ (max Mu 0 + 1) ^ m :=
    fun k hk p hp ↦ by
    have h1 := hbound_u k hk p hp
    by_cases hnn : 0 ≤ uSeq k p.1 p.2
    · rw [abs_of_nonneg (Real.rpow_nonneg hnn m)]
      exact Real.rpow_le_rpow hnn (by rwa [abs_of_nonneg hnn] at h1) (by linarith)
    · push Not at hnn
      have hneg : |uSeq k p.1 p.2| = -(uSeq k p.1 p.2) := abs_of_neg hnn
      calc |(uSeq k p.1 p.2) ^ m|
          ≤ |uSeq k p.1 p.2| ^ m := by
            rw [Real.rpow_def_of_neg hnn, abs_mul, Real.abs_exp, Real.exp_mul,
              ← Real.log_neg_eq_log, Real.exp_log (neg_pos.mpr hnn), ← hneg]
            exact mul_le_of_le_one_right (Real.rpow_nonneg (abs_nonneg _) m) (Real.abs_cos_le_one _)
        _ ≤ (max Mu 0 + 1) ^ m := Real.rpow_le_rpow (abs_nonneg _) h1 (by linarith)
  let μ := volume.restrict ((Set.univ : Set (EuclideanSpace ℝ (Fin d))) ×ˢ Set.Ioo 0 η)
  have hK_meas : MeasurableSet K := hK_comp.isClosed.measurableSet
  have hK_fin : μ K < ⊤ := (Measure.restrict_apply_le _ _).trans_lt hK_comp.measure_lt_top
  have hdom1_int : Integrable (Set.indicator K (fun _ ↦ B₁)) μ :=
    (integrableOn_const hK_fin.ne).integrable_indicator hK_meas
  have hdom2_int : Integrable (Set.indicator K (fun _ ↦ B₂)) μ :=
    (integrableOn_const hK_fin.ne).integrable_indicator hK_meas
  have hlim1 : Tendsto (fun k ↦ ∫ p in Set.univ ×ˢ Set.Ioo 0 η,
        uSeq (k + N₀) p.1 p.2 * deriv (fun s ↦ φ p.1 s) p.2) atTop
      (𝓝 (∫ p in Set.univ ×ˢ Set.Ioo 0 η, u p.1 p.2 * deriv (fun s ↦ φ p.1 s) p.2)) := by
    refine tendsto_integral_of_dominated_convergence (Set.indicator K fun _ ↦ B₁)
      (fun k ↦ ((hweak (k + N₀)).1.aestronglyMeasurable.mul hdt_cont.aestronglyMeasurable))
      hdom1_int (fun k ↦ ae_of_all _ fun p ↦ ?_) (ae_of_all _ fun p ↦ ?_)
    · by_cases hp : p ∈ K
      · rw [Set.indicator_of_mem hp, Real.norm_eq_abs, abs_mul]
        exact mul_le_mul (hbound_u (k + N₀) (Nat.le_add_left _ _) p hp)
          ((show |deriv (fun s ↦ φ p.1 s) p.2| ≤ Mφ1 by
            simpa [Real.norm_eq_abs] using hMφ1 p hp).trans (le_max_left _ _))
          (abs_nonneg _) (by positivity)
      · rw [Set.indicator_of_notMem hp, hzero_dt p hp, mul_zero, norm_zero]
    · by_cases hp : p ∈ K
      · exact (((hunif R hR).tendsto_at (hK_sub hp)).comp
          (tendsto_add_atTop_nat N₀)).mul_const _
      · simp [hzero_dt p hp]
  have hlim2 : Tendsto (fun k ↦ ∫ p in Set.univ ×ˢ Set.Ioo 0 η,
        (uSeq (k + N₀) p.1 p.2) ^ m * Laplacian.laplacian (fun y ↦ φ y p.2) p.1) atTop
      (𝓝 (∫ p in Set.univ ×ˢ Set.Ioo 0 η,
        (u p.1 p.2) ^ m * Laplacian.laplacian (fun y ↦ φ y p.2) p.1)) := by
    refine tendsto_integral_of_dominated_convergence (Set.indicator K fun _ ↦ B₂)
      (fun k ↦ ((hweak (k + N₀)).2.1.aestronglyMeasurable.mul hlap_cont.aestronglyMeasurable))
      hdom2_int (fun k ↦ ae_of_all _ fun p ↦ ?_) (ae_of_all _ fun p ↦ ?_)
    · by_cases hp : p ∈ K
      · rw [Set.indicator_of_mem hp, Real.norm_eq_abs, abs_mul]
        exact mul_le_mul (hbound_um (k + N₀) (Nat.le_add_left _ _) p hp)
          ((show |Laplacian.laplacian (fun y ↦ φ y p.2) p.1| ≤ Mφ2 by
            simpa [Real.norm_eq_abs] using hMφ2 p hp).trans (le_max_left _ _))
          (abs_nonneg _) (by positivity)
      · rw [Set.indicator_of_notMem hp, hzero_lap p hp, mul_zero, norm_zero]
    · by_cases hp : p ∈ K
      · have hpt := ((hunif R hR).tendsto_at (hK_sub hp)).comp (tendsto_add_atTop_nat N₀)
        exact ((Real.continuousAt_rpow_const (u p.1 p.2) m (Or.inr (by linarith))).tendsto.comp
          hpt).mul_const _
      · simp [hzero_lap p hp]
  have heq_seq : (fun k ↦ ∫ p in Set.univ ×ˢ Set.Ioo 0 η,
        uSeq (k + N₀) p.1 p.2 * deriv (fun s ↦ φ p.1 s) p.2) =
      fun k ↦ -∫ p in Set.univ ×ˢ Set.Ioo 0 η,
        (uSeq (k + N₀) p.1 p.2) ^ m * Laplacian.laplacian (fun y ↦ φ y p.2) p.1 :=
    funext fun k ↦ (hweak (k + N₀)).2.2 φ hφ_cd hφ_supp hφ_tsupp
  exact tendsto_nhds_unique hlim1 (heq_seq ▸ hlim2.neg)

private lemma bcpNorm_const_mul_le {d : ℕ} {m r c : ℝ} (hc : 0 ≤ c)
    {u : EuclideanSpace ℝ (Fin d) → ℝ} :
    _root_.PorousMedium.bcpNorm d m r (fun x ↦ c * u x) ≤
      ENNReal.ofReal c * _root_.PorousMedium.bcpNorm d m r u := by
  rw [_root_.PorousMedium.bcpNorm_def, _root_.PorousMedium.bcpNorm_def]
  refine iSup₂_le fun R hR ↦ ?_
  calc ENNReal.ofReal (R ^ (-(_root_.PorousMedium.bcpExponent d m))) *
          ∫⁻ x in Metric.closedBall 0 R, ENNReal.ofReal |c * u x|
      = ENNReal.ofReal (R ^ (-(_root_.PorousMedium.bcpExponent d m))) *
          ∫⁻ x in Metric.closedBall 0 R, ENNReal.ofReal c * ENNReal.ofReal |u x| := by
        congr 1; refine setLIntegral_congr_fun Metric.isClosed_closedBall.measurableSet fun x _ ↦ ?_
        rw [abs_mul, abs_of_nonneg hc, ENNReal.ofReal_mul hc]
    _ = ENNReal.ofReal c * (ENNReal.ofReal (R ^ (-(_root_.PorousMedium.bcpExponent d m))) *
          ∫⁻ x in Metric.closedBall 0 R, ENNReal.ofReal |u x|) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]; ring
    _ ≤ ENNReal.ofReal c * ⨆ R' : ℝ, ⨆ (_ : r < R'),
          ENNReal.ofReal (R' ^ (-(_root_.PorousMedium.bcpExponent d m))) *
            ∫⁻ x in Metric.closedBall 0 R', ENNReal.ofReal |u x| := by
        gcongr; exact le_iSup₂_of_le R hR le_rfl

private lemma isBCPSolutionOn_of_limit {d : ℕ} {m η T C_gron : ℝ}
    (hm : 1 < m) (hη0 : 0 < η) (hηT : η < T) (hC_pos : 0 < C_gron)
    {v vTil : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    (hv_nn0 : ∀ x, 0 ≤ v x 0)
    (hv_bcp : _root_.PorousMedium.IsBCPSolutionOn d m T
      (fun x t ↦ _root_.PorousMedium.scaledDensity m (v x t))
      (fun x ↦ _root_.PorousMedium.scaledDensity m (v x 0)))
    (hvTil_nn : ∀ x, ∀ t ∈ Set.Icc 0 η, 0 ≤ vTil x t)
    (hvTil_le : ∀ x, ∀ t ∈ Set.Icc 0 η, vTil x t ≤ C_gron * v x 0)
    (hvTil_0 : ∀ x, vTil x 0 = v x 0)
    (hvTil_cont : ContinuousOn (Function.uncurry vTil) (Set.univ ×ˢ Set.Icc 0 η))
    (hvTil_weak : _root_.PorousMedium.IsWeakDensitySolOn d m η
      (fun x t ↦ _root_.PorousMedium.scaledDensity m (vTil x t))) :
    _root_.PorousMedium.IsBCPSolutionOn d m η
      (fun x t ↦ _root_.PorousMedium.scaledDensity m (vTil x t))
      (fun x ↦ _root_.PorousMedium.scaledDensity m (v x 0)) := by
  have hm1 : 0 < m - 1 := sub_pos.mpr hm
  have hm0 : 0 < m := by linarith
  have hu_cont : ContinuousOn
      (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ _root_.PorousMedium.scaledDensity m (vTil p.1 p.2))
      (Set.univ ×ˢ Set.Icc 0 η) :=
    (hvTil_cont.div_const m).rpow_const fun _ _ ↦ Or.inr (one_div_nonneg.mpr hm1.le)
  refine ⟨fun x t ht ↦ _root_.PorousMedium.scaledDensity_nonneg hm (hvTil_nn x t ⟨ht.1, ht.2.le⟩),
    fun t ht ↦ ?_, fun R hR t₀ ht₀ ↦ ?_, fun τ hτ ↦ ?_, fun R hR t₁ t₂ ht₁ h12 ht₂ ↦ ?_,
    hvTil_weak, ae_of_all _ fun x ↦ by dsimp only; rw [hvTil_0 x]⟩
  · have hcs : Continuous (fun x ↦ _root_.PorousMedium.scaledDensity m (vTil x t)) :=
      continuousOn_univ.mp (hu_cont.comp (continuous_id.prodMk continuous_const).continuousOn
        fun _ _ ↦ ⟨trivial, ht.1, ht.2.le⟩)
    exact hcs.locallyIntegrable
  · have hcomp : IsCompact (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R ×ˢ Set.Icc 0 η) :=
      (isCompact_closedBall _ _).prod isCompact_Icc
    have huc : UniformContinuousOn
        (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ _root_.PorousMedium.scaledDensity m (vTil p.1 p.2))
        (Metric.closedBall 0 R ×ˢ Set.Icc 0 η) :=
      hcomp.uniformContinuousOn_of_continuous
        (hu_cont.mono (Set.prod_mono (subset_univ _) Subset.rfl))
    have hvol_fin : volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R) < ⊤ :=
      measure_closedBall_lt_top
    rw [ENNReal.tendsto_nhds_zero]
    intro ε hε
    by_cases hvol0 : volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R) = 0
    · exact Filter.Eventually.of_forall fun t ↦ by
        rw [setLIntegral_measure_zero _ _ hvol0]; exact bot_le
    · obtain ⟨δ_r, _, hδ_gt, hδ_lt⟩ := ENNReal.lt_iff_exists_real_btwn.mp
        (by
          rw [ENNReal.div_pos_iff]
          exact ⟨hε.ne', hvol_fin.ne⟩ : (0 : ℝ≥0∞) < ε /
            volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R))
      have hδ_r : 0 < δ_r := ENNReal.ofReal_pos.mp hδ_gt
      obtain ⟨δ, hδ, hδ_uc⟩ := Metric.uniformContinuousOn_iff.mp huc δ_r hδ_r
      refine Filter.mem_of_superset
        (Filter.inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (Metric.ball_mem_nhds t₀ hδ))) ?_
      rintro t ⟨ht_ico, ht_ball⟩
      have ht_mem : t ∈ Set.Icc 0 η := ⟨ht_ico.1, ht_ico.2.le⟩
      have ht_dist : dist t t₀ < δ := Metric.mem_ball.mp ht_ball
      calc ∫⁻ x in Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R,
            ENNReal.ofReal |_root_.PorousMedium.scaledDensity m (vTil x t) -
              _root_.PorousMedium.scaledDensity m (vTil x t₀)|
          ≤ ∫⁻ _x in Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R, ENNReal.ofReal δ_r := by
            refine setLIntegral_mono' Metric.isClosed_closedBall.measurableSet fun x hx ↦ ?_
            apply ENNReal.ofReal_le_ofReal
            have h1 := hδ_uc (x, t) ⟨hx, ht_mem⟩ (x, t₀) ⟨hx, ht₀.1, ht₀.2.le⟩
              (by simpa [Prod.dist_eq, dist_self] using ht_dist)
            simpa [Real.dist_eq] using h1.le
        _ = ENNReal.ofReal δ_r * volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R) := by
            rw [setLIntegral_const]
        _ ≤ (ε / volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R)) *
              volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R) := by
            gcongr
        _ = ε := ENNReal.div_mul_cancel hvol0 hvol_fin.ne
  · obtain ⟨r, hr, M, hM_lt, hM_le⟩ := hv_bcp.2.2.2.1 0 ⟨le_rfl, hη0.trans hηT⟩
    let c : ℝ := C_gron ^ (1 / (m - 1))
    have hc : 0 ≤ c := Real.rpow_nonneg hC_pos.le _
    refine ⟨r, hr, ENNReal.ofReal c * M,
      ENNReal.mul_lt_top ENNReal.ofReal_lt_top hM_lt, fun t ht ↦ ?_⟩
    have hpt_le : ∀ x, |_root_.PorousMedium.scaledDensity m (vTil x t)| ≤
        |c * _root_.PorousMedium.scaledDensity m (v x 0)| := fun x ↦ by
      have h1 : 0 ≤ _root_.PorousMedium.scaledDensity m (vTil x t) :=
        _root_.PorousMedium.scaledDensity_nonneg hm (hvTil_nn x t ⟨ht.1, ht.2.trans hτ.2.le⟩)
      have h2 : 0 ≤ _root_.PorousMedium.scaledDensity m (v x 0) :=
        _root_.PorousMedium.scaledDensity_nonneg hm (hv_nn0 x)
      rw [abs_of_nonneg h1, abs_of_nonneg (mul_nonneg hc h2)]
      calc _root_.PorousMedium.scaledDensity m (vTil x t)
          ≤ _root_.PorousMedium.scaledDensity m (C_gron * v x 0) :=
            (_root_.PorousMedium.scaledDensity_le_scaledDensity hm
              (hvTil_nn x t ⟨ht.1, ht.2.trans hτ.2.le⟩)
              (mul_nonneg hC_pos.le (hv_nn0 x))).mpr (hvTil_le x t ⟨ht.1, ht.2.trans hτ.2.le⟩)
        _ = c * _root_.PorousMedium.scaledDensity m (v x 0) := by
            rw [_root_.PorousMedium.scaledDensity_def, _root_.PorousMedium.scaledDensity_def,
              mul_div_assoc, Real.mul_rpow hC_pos.le (div_nonneg (hv_nn0 x) hm0.le)]
    exact (_root_.PorousMedium.bcpNorm_mono hpt_le).trans
      ((bcpNorm_const_mul_le hc).trans (mul_le_mul_right (hM_le 0 ⟨le_rfl, le_rfl⟩) _))
  · have hcomp : IsCompact (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R ×ˢ Set.Icc t₁ t₂) :=
      (isCompact_closedBall _ _).prod isCompact_Icc
    have hsub : Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R ×ˢ Set.Icc t₁ t₂ ⊆
        Set.univ ×ˢ Set.Icc 0 η :=
      Set.prod_mono (subset_univ _) fun _ ht ↦ ⟨ht₁.le.trans ht.1, ht.2.trans ht₂.le⟩
    obtain ⟨M, hM⟩ := hcomp.exists_bound_of_continuousOn (hu_cont.mono hsub)
    exact ⟨max M 0, le_max_right _ _, fun x hx t ht ↦
      ((le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hM (x, t) ⟨hx, ht⟩)).trans
        (le_max_left _ _)⟩

/-! ### 4. Main Local `C²_x` Convergence Theorem for Compact-Cutoff Approximations -/

/-- **Local `C²_x` Convergence of Compact-Cutoff Regularized PME Pressure Approximations**
(under standard Lean axioms, parameterized by BCP pressure comparison and a.e. uniqueness). -/
theorem cutoff_local_c2_convergence
    (d : ℕ) {m η T A B : ℝ}
    {v : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    {vApprox : ℕ → ℝ → EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    (hm : 1 < m) (hη0 : 0 < η) (hηT : η < T)
    (hv_cl : _root_.PorousMedium.IsClassicalPressureSolOn d m T v)
    (hv_bcp : _root_.PorousMedium.IsBCPSolutionOn d m T
      (fun x t ↦ _root_.PorousMedium.scaledDensity m (v x t))
      (fun x ↦ _root_.PorousMedium.scaledDensity m (v x 0)))
    (happrox_cl : ∀ n : ℕ, ∀ ε > 0,
      _root_.PorousMedium.IsClassicalPressureSolOn d m T (vApprox n ε))
    (happrox_bcp : ∀ n : ℕ, ∀ ε > 0, _root_.PorousMedium.IsBCPSolutionOn d m T
      (fun x t ↦ _root_.PorousMedium.scaledDensity m (vApprox n ε x t))
      (fun x ↦ _root_.PorousMedium.scaledDensity m (vApprox n ε x 0)))
    (hcut : ∀ n : ℕ, ∃ vCut : EuclideanSpace ℝ (Fin d) → ℝ,
      (∀ x, 0 ≤ vCut x) ∧ (∀ x, vCut x ≤ v x 0) ∧
      (∀ x, ‖x‖ ≤ (n : ℝ) → vCut x = v x 0) ∧
      ∀ ε > 0, ∀ x, vApprox n ε x 0 = vCut x + ε)
    (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hunif : ∀ n : ℕ, ∀ ε > 0, ∀ t ∈ Set.Icc 0 η, ∀ x,
      _root_.PorousMedium.gradNormSq (fun y ↦ vApprox n ε y t) x ≤ A * vApprox n ε x t ∧
      _root_.PorousMedium.hessFrobSq (fun y ↦ vApprox n ε y t) x ≤ B)
    (hcmp : ∀ {v₁ v₂ : EuclideanSpace ℝ (Fin d) → ℝ → ℝ},
      (∀ x, ∀ t ∈ Set.Ico 0 T, 0 ≤ v₁ x t) → (∀ x, ∀ t ∈ Set.Ico 0 T, 0 ≤ v₂ x t) →
      (∀ t ∈ Set.Ico 0 T, Continuous (fun x ↦ v₁ x t)) →
      (∀ t ∈ Set.Ico 0 T, Continuous (fun x ↦ v₂ x t)) →
      _root_.PorousMedium.IsBCPSolutionOn d m T
        (fun x t ↦ _root_.PorousMedium.scaledDensity m (v₁ x t))
        (fun x ↦ _root_.PorousMedium.scaledDensity m (v₁ x 0)) →
      _root_.PorousMedium.IsBCPSolutionOn d m T
        (fun x t ↦ _root_.PorousMedium.scaledDensity m (v₂ x t))
        (fun x ↦ _root_.PorousMedium.scaledDensity m (v₂ x 0)) →
      (∀ x, v₁ x 0 ≤ v₂ x 0) → ∀ t ∈ Set.Ico 0 T, ∀ x, v₁ x t ≤ v₂ x t)
    (huniq : ∀ {u₁ u₂ : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
      {w₀₁ w₀₂ : EuclideanSpace ℝ (Fin d) → ℝ},
      _root_.PorousMedium.IsBCPSolutionOn d m η u₁ w₀₁ →
      _root_.PorousMedium.IsBCPSolutionOn d m η u₂ w₀₂ →
      w₀₁ =ᵐ[volume] w₀₂ →
      ∀ t ∈ Set.Ico 0 η, (fun x ↦ u₁ x t) =ᵐ[volume] (fun x ↦ u₂ x t)) :
    ∃ vLim : ℕ → EuclideanSpace ℝ (Fin d) → ℝ → ℝ,
      (∀ x, ∀ t ∈ Set.Icc 0 η, ∀ᶠ n : ℕ in atTop,
        Tendsto (fun ε ↦ vApprox n ε x t) (𝓝[>] 0) (𝓝 (vLim n x t)) ∧
        (∀ i : Fin d, Tendsto (fun ε ↦ _root_.PorousMedium.pDeriv i (fun y ↦ vApprox n ε y t) x)
          (𝓝[>] 0) (𝓝 (_root_.PorousMedium.pDeriv i (fun y ↦ vLim n y t) x))) ∧
        (∀ i j : Fin d, Tendsto
          (fun ε ↦ TauCeti.PDE.hessianMatrix (fun y ↦ vApprox n ε y t) x i j)
          (𝓝[>] 0) (𝓝 (TauCeti.PDE.hessianMatrix (fun y ↦ vLim n y t) x i j)))) ∧
      (∀ x, ∀ t ∈ Set.Icc 0 η,
        Tendsto (fun n ↦ vLim n x t) atTop (𝓝 (v x t)) ∧
        (∀ i : Fin d, Tendsto (fun n ↦ _root_.PorousMedium.pDeriv i (fun y ↦ vLim n y t) x)
          atTop (𝓝 (_root_.PorousMedium.pDeriv i (fun y ↦ v y t) x))) ∧
        (∀ i j : Fin d, Tendsto
          (fun n ↦ TauCeti.PDE.hessianMatrix (fun y ↦ vLim n y t) x i j)
          atTop (𝓝 (TauCeti.PDE.hessianMatrix (fun y ↦ v y t) x i j)))) := by
  -- Step 1: Gronwall bounds and uniform compact bounds for `vApprox n ε` (`ε ∈ (0, 1]`)
  let L₀ : ℝ := Real.sqrt ((d : ℝ) * B)
  let L₁ : ℝ := L₀ + (m - 1)⁻¹ * A
  have hm1_pos : 0 < m - 1 := sub_pos.mpr hm
  have hL₁_nn : 0 ≤ L₁ := by dsimp [L₁, L₀]; positivity
  let C_gron : ℝ := Real.exp (L₁ * η)
  have hC_gron_pos : 0 < C_gron := Real.exp_pos _
  have hv0_cont : Continuous (fun x ↦ v x 0) :=
    continuousOn_univ.mp (hv_cl.1.continuousOn.comp
      (continuous_id.prodMk continuous_const).continuousOn
      fun _ _ ↦ ⟨trivial, le_rfl, hη0.trans hηT⟩)
  have hv0_nn : ∀ x, 0 ≤ v x 0 := fun x ↦ (hv_cl.2.1 x 0 ⟨le_rfl, hη0.trans hηT⟩).le
  have hvApprox_gron : ∀ n : ℕ, ∀ ε > 0,
      (∀ x, ∀ t ∈ Set.Icc 0 η, 0 ≤ vApprox n ε x t ∧
        vApprox n ε x t ≤ C_gron * vApprox n ε x 0) ∧
      (∀ x, ∀ s ∈ Set.Icc 0 η, ∀ t ∈ Set.Icc 0 η,
        |vApprox n ε x t - vApprox n ε x s| ≤ L₁ * (C_gron * vApprox n ε x 0) * |t - s|) := by
    intro n ε hε
    refine ⟨fun x t ht ↦ ?_, fun x s hs t ht ↦ ?_⟩
    · obtain ⟨hg, _, _⟩ := classicalPressure_gronwall_bounds hm hη0 hηT hA hB
        (happrox_cl n ε hε) x (fun r hr ↦ hunif n ε hε r hr x)
      exact ⟨((happrox_cl n ε hε).2.1 x t ⟨ht.1, ht.2.trans_lt hηT⟩).le,
        (hg t ht).2.trans (mul_le_mul_of_nonneg_right
          (Real.exp_le_exp.mpr (by nlinarith [ht.2]))
          ((happrox_cl n ε hε).2.1 x 0 ⟨le_rfl, hη0.trans hηT⟩).le)⟩
    · obtain ⟨_, _, htl⟩ := classicalPressure_gronwall_bounds hm hη0 hηT hA hB
        (happrox_cl n ε hε) x (fun r hr ↦ hunif n ε hε r hr x)
      exact htl s hs t ht
  have hcompact_lip : ∀ R > 0, ∃ M L : ℝ, 0 ≤ M ∧ 0 ≤ L ∧ ∀ n : ℕ, ∀ ε : ℝ,
      0 < ε → ε ≤ 1 →
      (∀ x ∈ Metric.closedBall 0 R, ∀ t ∈ Set.Icc 0 η, |vApprox n ε x t| ≤ M) ∧
      (∀ x₁ ∈ Metric.closedBall 0 R, ∀ t₁ ∈ Set.Icc 0 η,
       ∀ x₂ ∈ Metric.closedBall 0 R, ∀ t₂ ∈ Set.Icc 0 η,
        |vApprox n ε x₁ t₁ - vApprox n ε x₂ t₂| ≤ L * (dist x₁ x₂ + |t₁ - t₂|)) := by
    intro R _
    obtain ⟨M_v0, hM_v0⟩ :=
      (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) R).exists_bound_of_continuousOn
        hv0_cont.continuousOn
    let M₀ : ℝ := max M_v0 0 + 1
    have hM₀_nn : 0 ≤ M₀ := by dsimp [M₀]; positivity
    let M : ℝ := C_gron * M₀
    let Lx : ℝ := Real.sqrt (A * M)
    let Lt : ℝ := L₁ * M
    let L : ℝ := max Lx Lt
    have hM_nn : 0 ≤ M := mul_nonneg hC_gron_pos.le hM₀_nn
    have hL_nn : 0 ≤ L := le_trans (Real.sqrt_nonneg _) (le_max_left _ _)
    refine ⟨M, L, hM_nn, hL_nn, fun n ε hε0 hε1 ↦ ?_⟩
    obtain ⟨vCut, hvCut_nn, hvCut_le, _, hvInit⟩ := hcut n
    have hinit_le : ∀ x ∈ Metric.closedBall 0 R, vApprox n ε x 0 ≤ M₀ := fun x hx ↦ by
      rw [hvInit ε hε0 x]
      have h1 : v x 0 ≤ max M_v0 0 :=
        ((le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hM_v0 x hx)).trans
          (le_max_left _ _)
      dsimp [M₀]; linarith [hvCut_le x]
    have hval_le : ∀ x ∈ Metric.closedBall 0 R, ∀ t ∈ Set.Icc 0 η,
        0 ≤ vApprox n ε x t ∧ vApprox n ε x t ≤ M := fun x hx t ht ↦ by
      obtain ⟨hnn, hle⟩ := (hvApprox_gron n ε hε0).1 x t ht
      exact ⟨hnn, hle.trans (mul_le_mul_of_nonneg_left (hinit_le x hx) hC_gron_pos.le)⟩
    refine ⟨fun x hx t ht ↦ by
      rw [abs_of_nonneg (hval_le x hx t ht).1]; exact (hval_le x hx t ht).2,
      fun x₁ hx₁ t₁ ht₁ x₂ hx₂ t₂ ht₂ ↦ ?_⟩
    have hsp : |vApprox n ε x₁ t₁ - vApprox n ε x₂ t₁| ≤ Lx * dist x₁ x₂ := by
      have hcd : ContDiff ℝ 1 (fun y ↦ vApprox n ε y t₁) :=
        contDiffOn_univ.mp (((happrox_cl n ε hε0).1.of_le (by decide)).comp
          (contDiff_id.prodMk contDiff_const).contDiffOn
          fun _ _ ↦ ⟨trivial, ht₁.1, ht₁.2.trans_lt hηT⟩)
      have hD1 : ∀ y ∈ Metric.closedBall 0 R, ‖fderiv ℝ (fun z ↦ vApprox n ε z t₁) y‖ ≤ Lx := by
        intro y hy
        have hgn : _root_.PorousMedium.gradNormSq (fun z ↦ vApprox n ε z t₁) y =
            ∑ i : Fin d,
              (fderiv ℝ (fun z ↦ vApprox n ε z t₁) y (EuclideanSpace.single i 1)) ^ 2 := by
          rw [_root_.PorousMedium.gradNormSq_def]
          exact Finset.sum_congr rfl fun i _ ↦ by rw [_root_.PorousMedium.pDeriv_def]
        have hnorm_le : ‖fderiv ℝ (fun z ↦ vApprox n ε z t₁) y‖ ≤
            Real.sqrt (_root_.PorousMedium.gradNormSq (fun z ↦ vApprox n ε z t₁) y) := by
          refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun w ↦ ?_
          have hw_sum : w = ∑ i : Fin d, w i • EuclideanSpace.single i (1 : ℝ) := by
            ext j; simp [Finset.sum_apply, Pi.single_apply]
          have hlin : fderiv ℝ (fun z ↦ vApprox n ε z t₁) y w =
              ∑ i : Fin d,
                w i * fderiv ℝ (fun z ↦ vApprox n ε z t₁) y (EuclideanSpace.single i 1) := by
            conv_lhs => rw [hw_sum]; simp [map_sum, map_smul, smul_eq_mul]
          rw [hlin, Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs, hgn]
          have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i : Fin d ↦ w i)
            (fun i ↦ fderiv ℝ (fun z ↦ vApprox n ε z t₁) y (EuclideanSpace.single i 1))
          have hwn : ∑ i : Fin d, (w i) ^ 2 = ‖w‖ ^ 2 := by
            rw [EuclideanSpace.norm_sq_eq]
            exact Finset.sum_congr rfl fun i _ ↦ by rw [Real.norm_eq_abs, sq_abs]
          rw [hwn] at hcs
          calc Real.sqrt _ ≤ Real.sqrt (‖w‖ ^ 2 * _) := Real.sqrt_le_sqrt hcs
            _ = Real.sqrt (‖w‖ ^ 2) * Real.sqrt _ := Real.sqrt_mul (sq_nonneg _) _
            _ = Real.sqrt _ * ‖w‖ := by rw [Real.sqrt_sq (norm_nonneg w), mul_comm]
        exact hnorm_le.trans (Real.sqrt_le_sqrt
          ((hunif n ε hε0 t₁ ht₁ y).1.trans (mul_le_mul_of_nonneg_left (hval_le y hy t₁ ht₁).2 hA)))
      have hseg := Convex.norm_image_sub_le_of_norm_fderiv_le
        (f := fun y ↦ vApprox n ε y t₁) (s := Metric.closedBall 0 R) (C := Lx)
        (fun y _ ↦ hcd.differentiable (by simp) y) hD1 (convex_closedBall 0 R) hx₂ hx₁
      simpa [Real.norm_eq_abs, dist_eq_norm] using hseg
    have htm : |vApprox n ε x₂ t₁ - vApprox n ε x₂ t₂| ≤ Lt * |t₁ - t₂| :=
      ((hvApprox_gron n ε hε0).2 x₂ t₂ ht₂ t₁ ht₁).trans
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (hinit_le x₂ hx₂) hC_gron_pos.le) hL₁_nn) (abs_nonneg _))
    calc |vApprox n ε x₁ t₁ - vApprox n ε x₂ t₂|
        ≤ |vApprox n ε x₁ t₁ - vApprox n ε x₂ t₁| + |vApprox n ε x₂ t₁ - vApprox n ε x₂ t₂| :=
          abs_sub_le _ _ _
      _ ≤ Lx * dist x₁ x₂ + Lt * |t₁ - t₂| := add_le_add hsp htm
      _ ≤ L * dist x₁ x₂ + L * |t₁ - t₂| := add_le_add
          (mul_le_mul_of_nonneg_right (le_max_left _ _) dist_nonneg)
          (mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg _))
      _ = L * (dist x₁ x₂ + |t₁ - t₂|) := by ring
  -- Step 2: Monotonicity in `ε > 0` and definition of `vLim n`
  have hmono_eps : ∀ n : ℕ, ∀ {ε₁ ε₂ : ℝ}, 0 < ε₁ → ε₁ ≤ ε₂ →
      ∀ t ∈ Set.Icc 0 η, ∀ x, vApprox n ε₁ x t ≤ vApprox n ε₂ x t := by
    intro n ε₁ ε₂ hε₁ h12 t ht x
    have hε₂ : 0 < ε₂ := hε₁.trans_le h12
    obtain ⟨vCut, _, _, _, hvInit⟩ := hcut n
    exact hcmp (fun y s hs ↦ ((happrox_cl n ε₁ hε₁).2.1 y s hs).le)
      (fun y s hs ↦ ((happrox_cl n ε₂ hε₂).2.1 y s hs).le)
      (fun s hs ↦ continuousOn_univ.mp ((happrox_cl n ε₁ hε₁).1.continuousOn.comp
        (continuous_id.prodMk continuous_const).continuousOn fun _ _ ↦ ⟨trivial, hs⟩))
      (fun s hs ↦ continuousOn_univ.mp ((happrox_cl n ε₂ hε₂).1.continuousOn.comp
        (continuous_id.prodMk continuous_const).continuousOn fun _ _ ↦ ⟨trivial, hs⟩))
      (happrox_bcp n ε₁ hε₁) (happrox_bcp n ε₂ hε₂)
      (fun y ↦ by rw [hvInit ε₁ hε₁ y, hvInit ε₂ hε₂ y]; linarith)
      t ⟨ht.1, ht.2.trans_lt hηT⟩ x
  let vLim : ℕ → EuclideanSpace ℝ (Fin d) → ℝ → ℝ := fun n x t ↦
    sInf ((fun ε ↦ vApprox n ε x t) '' Set.Ioi 0)
  have hvLim_pt : ∀ n : ℕ, ∀ x, ∀ t ∈ Set.Icc 0 η,
      Tendsto (fun ε ↦ vApprox n ε x t) (𝓝[>] 0) (𝓝 (vLim n x t)) := by
    intro n x t ht
    have hne : ((fun ε ↦ vApprox n ε x t) '' Set.Ioi 0).Nonempty := ⟨_, 1, one_pos, rfl⟩
    have hbdd_lo : BddBelow ((fun ε ↦ vApprox n ε x t) '' Set.Ioi 0) :=
      ⟨0, by rintro _ ⟨ε, hε, rfl⟩; exact ((hvApprox_gron n ε hε).1 x t ht).1⟩
    rw [Metric.tendsto_nhds]
    intro δ hδ
    obtain ⟨_, ⟨ε₀, hε₀, rfl⟩, hlt⟩ := Real.lt_sInf_add_pos hne hδ
    refine Filter.mem_of_superset (Ioo_mem_nhdsGT hε₀) fun ε hε ↦ ?_
    have hge : vLim n x t ≤ vApprox n ε x t := csInf_le hbdd_lo ⟨ε, hε.1, rfl⟩
    have hle : vApprox n ε x t ≤ vApprox n ε₀ x t := hmono_eps n hε.1 hε.2.le t ht x
    change dist (vApprox n ε x t) (vLim n x t) < δ
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hge)]
    linarith
  -- Step 3: Uniform convergence `vApprox n ε → vLim n` on compacta
  have hvLim_unif_eps : ∀ n : ℕ, ∀ R > 0,
      TendstoUniformlyOn (fun ε (p : EuclideanSpace ℝ (Fin d) × ℝ) ↦ vApprox n ε p.1 p.2)
        (Function.uncurry (vLim n)) (𝓝[>] 0) (Metric.closedBall 0 R ×ˢ Set.Icc 0 η) := by
    intro n R hR
    obtain ⟨_, L, _, hL, hML⟩ := hcompact_lip R hR
    refine (tendstoUniformlyOn_of_pointwise_of_equiLipschitz
      (K := Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R ×ˢ Set.Icc 0 η)
      ((isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) R).prod isCompact_Icc)
      (by positivity : 0 ≤ 2 * L)
      (Filter.mem_of_superset (Ioo_mem_nhdsGT one_pos) fun ε hε p hp q hq ↦
        ((hML n ε hε.1 hε.2.le).2 p.1 hp.1 p.2 hp.2 q.1 hq.1 q.2 hq.2).trans
          (by
            calc L * (dist p.1 q.1 + |p.2 - q.2|)
                ≤ L * (dist p q + dist p q) := mul_le_mul_of_nonneg_left
                    (add_le_add ((le_max_left _ _).trans_eq Prod.dist_eq.symm)
                      (by simpa [Real.dist_eq] using
                        (le_max_right (dist p.1 q.1) (dist p.2 q.2)).trans_eq Prod.dist_eq.symm)) hL
              _ = (2 * L) * dist p q := by ring))
      (fun p hp ↦ hvLim_pt n p.1 p.2 hp.2)).1
  have hvLim_bounds : ∀ n : ℕ, ∀ x, ∀ t ∈ Set.Icc 0 η,
      0 ≤ vLim n x t ∧ vLim n x t ≤ C_gron * v x 0 := fun n x t ht ↦ by
    obtain ⟨vCut, _, hvCut_le, _, hvInit⟩ := hcut n
    have hnn : 0 ≤ vLim n x t :=
      ge_of_tendsto (hvLim_pt n x t ht) (Filter.mem_of_superset self_mem_nhdsWithin
        fun ε hε ↦ ((hvApprox_gron n ε hε).1 x t ht).1)
    have hhi : Tendsto (fun ε ↦ C_gron * (v x 0 + ε)) (𝓝[>] 0) (𝓝 (C_gron * v x 0)) := by
      simpa using ((tendsto_const_nhds (x := v x 0)).add
        (continuousWithinAt_id (x := (0 : ℝ)) (s := Set.Ioi 0)).tendsto).const_mul C_gron
    have hle : vLim n x t ≤ C_gron * v x 0 :=
      le_of_tendsto_of_tendsto (hvLim_pt n x t ht) hhi (Filter.mem_of_superset self_mem_nhdsWithin
        fun ε hε ↦ ((hvApprox_gron n ε hε).1 x t ht).2.trans
          (mul_le_mul_of_nonneg_left (by rw [hvInit ε hε x]; linarith [hvCut_le x]) hC_gron_pos.le))
    exact ⟨hnn, hle⟩
  have hvLim_init : ∀ n : ℕ, ∀ x, ‖x‖ ≤ (n : ℝ) → vLim n x 0 = v x 0 := fun n x hx ↦ by
    obtain ⟨vCut, _, _, hvCut_eq, hvInit⟩ := hcut n
    have h1 := hvLim_pt n x 0 (left_mem_Icc.mpr hη0.le)
    have h2 : Tendsto (fun ε ↦ vApprox n ε x 0) (𝓝[>] 0) (𝓝 (v x 0)) := by
      have hadd : Tendsto (fun ε : ℝ ↦ v x 0 + ε) (𝓝[>] 0) (𝓝 (v x 0)) := by
        simpa using (tendsto_const_nhds (x := v x 0)).add
          (continuousWithinAt_id (x := (0 : ℝ)) (s := Set.Ioi 0)).tendsto
      refine hadd.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with ε hε
      rw [hvInit ε hε x, hvCut_eq x hx]
    exact tendsto_nhds_unique h1 h2
  have hvLim_lip : ∀ R > 0, ∃ M L : ℝ, 0 ≤ M ∧ 0 ≤ L ∧ ∀ n : ℕ,
      (∀ x ∈ Metric.closedBall 0 R, ∀ t ∈ Set.Icc 0 η, |vLim n x t| ≤ M) ∧
      (∀ x₁ ∈ Metric.closedBall 0 R, ∀ t₁ ∈ Set.Icc 0 η,
       ∀ x₂ ∈ Metric.closedBall 0 R, ∀ t₂ ∈ Set.Icc 0 η,
        |vLim n x₁ t₁ - vLim n x₂ t₂| ≤ L * (dist x₁ x₂ + |t₁ - t₂|)) := fun R hR ↦ by
    obtain ⟨M, L, hM, hL, hML⟩ := hcompact_lip R hR
    refine ⟨M, L, hM, hL, fun n ↦ ⟨fun x hx t ht ↦
      le_of_tendsto (hvLim_pt n x t ht).abs
        (Filter.mem_of_superset (Ioo_mem_nhdsGT one_pos) fun ε hε ↦
          (hML n ε hε.1 hε.2.le).1 x hx t ht),
      fun x₁ hx₁ t₁ ht₁ x₂ hx₂ t₂ ht₂ ↦
      le_of_tendsto ((hvLim_pt n x₁ t₁ ht₁).sub (hvLim_pt n x₂ t₂ ht₂)).abs
        (Filter.mem_of_superset (Ioo_mem_nhdsGT one_pos) fun ε hε ↦
          (hML n ε hε.1 hε.2.le).2 x₁ hx₁ t₁ ht₁ x₂ hx₂ t₂ ht₂)⟩⟩
  -- Step 4: Part 1 (`ε → 0⁺`) and uniform `C^{2, 1/2}` bound for `vLim n` via `CutoffSchauder`
  have hpart1_and_holder : ∀ x₀ : EuclideanSpace ℝ (Fin d),
      ∃ C_H ≥ 0, ∀ n : ℕ, ‖x₀‖ + 3 ≤ (n : ℝ) → ∀ t ∈ Set.Icc 0 η,
        (Tendsto (fun ε ↦ vApprox n ε x₀ t) (𝓝[>] 0) (𝓝 (vLim n x₀ t)) ∧
        (∀ i : Fin d, Tendsto (fun ε ↦ _root_.PorousMedium.pDeriv i (fun y ↦ vApprox n ε y t) x₀)
          (𝓝[>] 0) (𝓝 (_root_.PorousMedium.pDeriv i (fun y ↦ vLim n y t) x₀))) ∧
        (∀ i j : Fin d, Tendsto
          (fun ε ↦ TauCeti.PDE.hessianMatrix (fun y ↦ vApprox n ε y t) x₀ i j)
          (𝓝[>] 0) (𝓝 (TauCeti.PDE.hessianMatrix (fun y ↦ vLim n y t) x₀ i j)))) ∧
        (∀ y ∈ Metric.ball x₀ (1 / 2),
          DifferentiableAt ℝ (fun z ↦ vLim n z t) y ∧
          DifferentiableAt ℝ (fderiv ℝ (fun z ↦ vLim n z t)) y) ∧
        (∀ y ∈ Metric.ball x₀ (1 / 2), ∀ z ∈ Metric.ball x₀ (1 / 2),
          ‖fderiv ℝ (fderiv ℝ (fun w ↦ vLim n w t)) y -
            fderiv ℝ (fderiv ℝ (fun w ↦ vLim n w t)) z‖ ≤
              C_H * (dist y z) ^ (1 / 2 : ℝ)) := by
    intro x₀
    have hv0_cd : ContDiff ℝ 3 (fun y ↦ v y 0) :=
      contDiffOn_univ.mp ((hv_cl.1.of_le (by decide)).comp
        (contDiff_id.prodMk contDiff_const).contDiffOn fun _ _ ↦ ⟨trivial, le_rfl, hη0.trans hηT⟩)
    obtain ⟨xmin, hxmin_mem, hxmin_le⟩ :=
      (isCompact_closedBall x₀ 2).exists_isMinOn ⟨x₀, by simp⟩ hv0_cd.continuous.continuousOn
    obtain ⟨xmax, hxmax_mem, hxmax_ge⟩ :=
      (isCompact_closedBall x₀ 2).exists_isMaxOn ⟨x₀, by simp⟩ hv0_cd.continuous.continuousOn
    let lam_init : ℝ := v xmin 0
    let M_init : ℝ := v xmax 0 + 1
    have hlam_init_pos : 0 < lam_init := hv_cl.2.1 xmin 0 ⟨le_rfl, hη0.trans hηT⟩
    have hM_init_ge : lam_init ≤ M_init := by
      have hmin : v xmin 0 ≤ v xmax 0 := hxmin_le hxmax_mem
      dsimp [lam_init, M_init]; linarith
    have hv0_d2_cd : ContDiff ℝ 1 (fderiv ℝ (fderiv ℝ (fun y ↦ v y 0))) :=
      (hv0_cd.fderiv_right (m := 2) (by norm_num)).fderiv_right (m := 1) (by norm_num)
    obtain ⟨M₃, hM₃⟩ := (isCompact_closedBall x₀ 2).exists_bound_of_continuousOn
      (hv0_d2_cd.continuous_fderiv (by simp)).continuousOn
    let K_init : ℝ := 2 * max M₃ 0
    have hK_init_nn : 0 ≤ K_init := by dsimp [K_init]; positivity
    have hv0_H2 : ∀ x ∈ Metric.closedBall x₀ 2, ∀ y ∈ Metric.closedBall x₀ 2,
        ‖fderiv ℝ (fderiv ℝ (fun z ↦ v z 0)) x - fderiv ℝ (fderiv ℝ (fun z ↦ v z 0)) y‖ ≤
          K_init * (dist x y) ^ (1 / 2 : ℝ) := fun x hx y hy ↦ by
      have hseg := Convex.norm_image_sub_le_of_norm_fderiv_le
        (f := fderiv ℝ (fderiv ℝ (fun z ↦ v z 0))) (s := Metric.closedBall x₀ 2) (C := max M₃ 0)
        (fun z _ ↦ hv0_d2_cd.differentiable (by simp) z)
        (fun z hz ↦ (hM₃ z hz).trans (le_max_left _ _)) (convex_closedBall x₀ 2) hy hx
      have hdist_le4 : dist x y ≤ 4 := by
        have hx2 := Metric.mem_closedBall.mp hx
        have hy2 := Metric.mem_closedBall.mp hy
        have := dist_triangle x x₀ y; rw [dist_comm x₀ y] at this; linarith
      have hdist_rpow : dist x y ≤ 2 * (dist x y) ^ (1 / 2 : ℝ) := by
        rw [← Real.sqrt_eq_rpow]
        calc dist x y = Real.sqrt (dist x y) * Real.sqrt (dist x y) :=
              (Real.mul_self_sqrt dist_nonneg).symm
          _ ≤ Real.sqrt 4 * Real.sqrt (dist x y) :=
              mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hdist_le4) (Real.sqrt_nonneg _)
          _ = 2 * Real.sqrt (dist x y) := by
              rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      rw [← dist_eq_norm x y] at hseg
      exact hseg.trans (by
        calc max M₃ 0 * dist x y ≤ max M₃ 0 * (2 * (dist x y) ^ (1 / 2 : ℝ)) :=
              mul_le_mul_of_nonneg_left hdist_rpow (le_max_right _ _)
          _ = K_init * (dist x y) ^ (1 / 2 : ℝ) := by dsimp [K_init]; ring)
    obtain ⟨C_unif, hC_unif_nn, hsch⟩ :=
      exists_uniform_cutoff_parabolicC2Holder_bound hm hη0 hηT one_pos (by norm_num : (1 : ℝ) < 2)
        hA hB hlam_init_pos hM_init_ge hK_init_nn x₀
    refine ⟨C_unif, hC_unif_nn, fun n hn t ht ↦ ?_⟩
    obtain ⟨vCut, _, _, hvCut_eq, hvInit⟩ := hcut n
    have hunif_x : TendstoUniformlyOn (fun ε y ↦ vApprox n ε y t) (fun y ↦ vLim n y t)
        (𝓝[>] 0) (Metric.ball x₀ 1) := by
      have hsub : Metric.ball x₀ 1 ⊆ Metric.closedBall 0 (‖x₀‖ + 1) := fun y hy ↦ by
        rw [Metric.mem_closedBall, dist_zero_right]
        rw [Metric.mem_ball, dist_eq_norm] at hy
        have h1 : ‖y‖ - ‖x₀‖ ≤ ‖y - x₀‖ := norm_sub_norm_le y x₀
        linarith
      rw [Metric.tendstoUniformlyOn_iff]
      intro δ hδ
      filter_upwards [Metric.tendstoUniformlyOn_iff.mp
        (hvLim_unif_eps n (‖x₀‖ + 1) (by positivity)) δ hδ] with ε hε y hy
      exact hε (y, t) ⟨hsub hy, ht⟩
    have hreg : ∀ᶠ ε in 𝓝[>] 0,
        (∀ y ∈ Metric.ball x₀ 1,
          DifferentiableAt ℝ (fun z ↦ vApprox n ε z t) y ∧
          DifferentiableAt ℝ (fderiv ℝ (fun z ↦ vApprox n ε z t)) y) ∧
        (∀ y ∈ Metric.ball x₀ 1, ∀ z ∈ Metric.ball x₀ 1,
          ‖fderiv ℝ (fderiv ℝ (fun w ↦ vApprox n ε w t)) y -
            fderiv ℝ (fderiv ℝ (fun w ↦ vApprox n ε w t)) z‖ ≤
              C_unif * (dist y z) ^ (1 / 2 : ℝ)) := by
      filter_upwards [Ioo_mem_nhdsGT one_pos] with ε ⟨hε0, hε1⟩
      have hinit3 : ∀ x ∈ Metric.closedBall x₀ 3, vApprox n ε x 0 = v x 0 + ε := fun x hx ↦ by
        rw [hvInit ε hε0 x, hvCut_eq x]
        rw [Metric.mem_closedBall, dist_eq_norm] at hx
        have h1 : ‖x‖ - ‖x₀‖ ≤ ‖x - x₀‖ := norm_sub_norm_le x x₀
        linarith
      have hinit2 : ∀ x ∈ Metric.closedBall x₀ 2,
          lam_init ≤ vApprox n ε x 0 ∧ vApprox n ε x 0 ≤ M_init := fun x hx ↦ by
        have hx3 : x ∈ Metric.closedBall x₀ 3 := by
          rw [Metric.mem_closedBall] at hx ⊢; linarith
        rw [hinit3 x hx3]
        have hlo : lam_init ≤ v x 0 := hxmin_le hx
        have hhi : v x 0 ≤ v xmax 0 := hxmax_ge hx
        dsimp [M_init]; constructor <;> linarith
      have hD2_eq0 : ∀ x ∈ Metric.closedBall x₀ 2,
          fderiv ℝ (fderiv ℝ (fun z ↦ vApprox n ε z 0)) x =
            fderiv ℝ (fderiv ℝ (fun z ↦ v z 0)) x := fun x hx ↦ by
        have hx3 : x ∈ Metric.ball x₀ 3 := by
          rw [Metric.mem_closedBall] at hx; rw [Metric.mem_ball]; linarith
        have hfd_ev : fderiv ℝ (fun z ↦ vApprox n ε z 0) =ᶠ[𝓝 x] fderiv ℝ (fun z ↦ v z 0) := by
          filter_upwards [Metric.isOpen_ball.mem_nhds hx3] with y hy
          have hev_y : (fun z ↦ vApprox n ε z 0) =ᶠ[𝓝 y] fun z ↦ v z 0 + ε := by
            filter_upwards [Metric.isOpen_ball.mem_nhds hy] with z hz
            exact hinit3 z (Metric.ball_subset_closedBall hz)
          rw [hev_y.fderiv_eq, fderiv_add_const]
        exact hfd_ev.fderiv_eq
      have hH2_eps : ∀ x ∈ Metric.closedBall x₀ 2, ∀ y ∈ Metric.closedBall x₀ 2,
          ‖fderiv ℝ (fderiv ℝ (fun z ↦ vApprox n ε z 0)) x -
            fderiv ℝ (fderiv ℝ (fun z ↦ vApprox n ε z 0)) y‖ ≤
              K_init * (dist x y) ^ (1 / 2 : ℝ) := fun x hx y hy ↦ by
        rw [hD2_eq0 x hx, hD2_eq0 y hy]; exact hv0_H2 x hx y hy
      obtain ⟨u, hu_norm, hu_agree⟩ := hsch (happrox_cl n ε hε0) hinit2 hH2_eps
        (fun s hs x _ ↦ hunif n ε hε0 s hs x)
      have hcd2 : ContDiff ℝ 2 (fun z ↦ vApprox n ε z t) :=
        contDiffOn_univ.mp (((happrox_cl n ε hε0).1.of_le (by decide)).comp
          (contDiff_id.prodMk contDiff_const).contDiffOn
          fun _ _ ↦ ⟨trivial, ht.1, ht.2.trans_lt hηT⟩)
      have hD2_eq : ∀ y ∈ Metric.ball x₀ 1,
          fderiv ℝ (fderiv ℝ (fun w ↦ vApprox n ε w t)) y =
            spatialSecondFDerivL u (slabMk y ⟨t, ht⟩) := fun y hy ↦ by
        have hDu_ev : (fun w ↦ spatialFDerivL u (slabMk w ⟨t, ht⟩)) =ᶠ[𝓝 y]
            fderiv ℝ (fun w ↦ vApprox n ε w t) := by
          filter_upwards [Metric.isOpen_ball.mem_nhds hy] with w hw
          have hev_w : (fun z ↦ u (slabMk z ⟨t, ht⟩)) =ᶠ[𝓝 w] fun z ↦ vApprox n ε z t := by
            filter_upwards [Metric.isOpen_ball.mem_nhds hw] with z hz
            simpa [space_slabMk, time_slabMk] using
              hu_agree (slabMk z ⟨t, ht⟩) (by rw [space_slabMk]; exact (Metric.mem_ball.mp hz).le)
          rw [← (u.hasSpatialFDerivAt ⟨t, ht⟩ w).fderiv, hev_w.fderiv_eq]
        rw [← (u.hasSpatialSecondFDerivAt ⟨t, ht⟩ y).fderiv, hDu_ev.fderiv_eq]
      refine ⟨fun y _ ↦ ⟨hcd2.differentiable (by decide) y,
          (hcd2.fderiv_right (m := 1) (by norm_num)).differentiable (by simp) y⟩,
        fun y hy z hz ↦ ?_⟩
      rw [hD2_eq y hy, hD2_eq z hz, ← dist_eq_norm]
      have h1 := ((spatialSecondFDerivL u).holderWith_nnnorm).dist_le
        (slabMk y ⟨t, ht⟩) (slabMk z ⟨t, ht⟩)
      have hdist_slab : dist (slabMk y ⟨t, ht⟩) (slabMk z ⟨t, ht⟩) = dist y z := by
        simp only [Subtype.dist_eq, ParabolicSpaceTime.dist_eq, space_slabMk, time_slabMk,
          sub_self, abs_zero, Real.sqrt_zero, add_zero]
      rw [hdist_slab, coe_nnNorm] at h1
      exact h1.trans (mul_le_mul_of_nonneg_right ((norm_spatialSecondFDerivL_le u).trans hu_norm)
        (Real.rpow_nonneg dist_nonneg _))
    have hres := tendstoSpatialC2At_of_tendstoUniformlyOn_holderSndDeriv one_pos hC_unif_nn
      hunif_x hreg
    exact ⟨⟨hres.1, hres.2.1, hres.2.2.1⟩, hres.2.2.2.1, hres.2.2.2.2⟩
  -- Step 5: Each `vLim n` induces a weak density solution on `[0, η)`
  have hvLim_weak : ∀ n : ℕ, _root_.PorousMedium.IsWeakDensitySolOn d m η
      (fun x t ↦ _root_.PorousMedium.scaledDensity m (vLim n x t)) := fun n ↦ by
    have hvLim_cont : ContinuousOn (Function.uncurry (vLim n)) (Set.univ ×ˢ Set.Icc 0 η) := by
      intro p hp
      let R : ℝ := ‖p.1‖ + 1
      obtain ⟨_, L, _, hL, hML⟩ := hvLim_lip R (by positivity)
      have hcu : ContinuousOn (Function.uncurry (vLim n))
          (Metric.closedBall 0 R ×ˢ Set.Icc 0 η) := fun a ha ↦ by
        rw [Metric.continuousWithinAt_iff]
        intro δ hδ
        refine ⟨δ / (2 * L + 1), by positivity, fun b hb hdist ↦ ?_⟩
        rw [Real.dist_eq]
        have h1 := ((hML n).2 b.1 hb.1 b.2 hb.2 a.1 ha.1 a.2 ha.2).trans
          (mul_le_mul_of_nonneg_left
            (add_le_add ((le_max_left _ _).trans_eq Prod.dist_eq.symm)
              (by simpa [Real.dist_eq] using
                (le_max_right (dist b.1 a.1) (dist b.2 a.2)).trans_eq Prod.dist_eq.symm)) hL)
        have h2 : L * (dist b a + dist b a) = (2 * L) * dist b a := by ring
        rw [h2] at h1
        calc |vLim n b.1 b.2 - vLim n a.1 a.2| ≤ (2 * L) * dist b a := h1
          _ ≤ (2 * L) * (δ / (2 * L + 1)) := mul_le_mul_of_nonneg_left hdist.le (by positivity)
          _ < δ := by
              have hpos : 0 < 2 * L + 1 := by positivity
              have hlt : (2 * L) / (2 * L + 1) < 1 := (div_lt_one hpos).mpr (by linarith)
              calc (2 * L) * (δ / (2 * L + 1)) = ((2 * L) / (2 * L + 1)) * δ := by ring
                _ < 1 * δ := mul_lt_mul_of_pos_right hlt hδ
                _ = δ := one_mul δ
      have hmem : Metric.closedBall 0 R ×ˢ Set.Icc 0 η ∈ 𝓝[Set.univ ×ˢ Set.Icc 0 η] p := by
        have hball : Metric.ball p.1 1 ⊆ Metric.closedBall 0 R := fun x hx ↦ by
          rw [Metric.mem_closedBall, dist_zero_right]
          rw [Metric.mem_ball, dist_eq_norm] at hx
          have h1 : ‖x‖ - ‖p.1‖ ≤ ‖x - p.1‖ := norm_sub_norm_le x p.1
          dsimp [R]; linarith
        refine Filter.mem_of_superset (inter_mem_nhdsWithin _
          ((Metric.isOpen_ball.prod isOpen_univ).mem_nhds
            ⟨Metric.mem_ball_self one_pos, trivial⟩)) ?_
        rintro x ⟨⟨_, hx2⟩, ⟨hx1, _⟩⟩; exact ⟨hball hx1, hx2⟩
      exact (hcu p ⟨by rw [Metric.mem_closedBall, dist_zero_right]; dsimp [R]; linarith,
        hp.2⟩).mono_of_mem_nhdsWithin hmem
    let epsSeq : ℕ → ℝ := fun k ↦ ((k : ℝ) + 1)⁻¹
    have heps_pos : ∀ k : ℕ, 0 < epsSeq k := fun k ↦ by dsimp [epsSeq]; positivity
    have heps_tend : Tendsto epsSeq atTop (𝓝[>] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
        (Filter.Eventually.of_forall heps_pos)
    refine isWeakDensitySolOn_of_tendstoUniformlyOn hm hη0
      (fun x t ht ↦ _root_.PorousMedium.scaledDensity_nonneg hm (hvLim_bounds n x t ht).1)
      ((hvLim_cont.div_const m).rpow_const fun _ _ ↦ Or.inr (one_div_nonneg.mpr hm1_pos.le))
      (fun k ↦ (happrox_bcp n (epsSeq k) (heps_pos k)).2.2.2.2.2.1.mono hηT.le)
      (fun R hR ↦ ?_)
    obtain ⟨M, _, hM, _, hML⟩ := hcompact_lip R hR
    have hcomp_Icc : IsCompact (Set.Icc (0 : ℝ) M) := isCompact_Icc
    have huc_sd : UniformContinuousOn (fun r ↦ _root_.PorousMedium.scaledDensity m r)
        (Set.Icc 0 M) :=
      hcomp_Icc.uniformContinuousOn_of_continuous
        ((continuous_id.div_const m).rpow_const
          fun _ ↦ Or.inr (one_div_nonneg.mpr hm1_pos.le)).continuousOn
    have hv_tend : TendstoUniformlyOn
        (fun k (p : EuclideanSpace ℝ (Fin d) × ℝ) ↦ vApprox n (epsSeq k) p.1 p.2)
        (Function.uncurry (vLim n)) atTop (Metric.closedBall 0 R ×ˢ Set.Icc 0 η) := by
      rw [Metric.tendstoUniformlyOn_iff]
      intro δ hδ
      exact heps_tend.eventually (Metric.tendstoUniformlyOn_iff.mp (hvLim_unif_eps n R hR) δ hδ)
    rw [Metric.tendstoUniformlyOn_iff] at hv_tend ⊢
    intro δ hδ
    obtain ⟨γ, hγ, hγ_uc⟩ := Metric.uniformContinuousOn_iff.mp huc_sd δ hδ
    filter_upwards [hv_tend γ hγ] with k hk p hp
    have h1 : vApprox n (epsSeq k) p.1 p.2 ∈ Set.Icc 0 M :=
      ⟨((hvApprox_gron n (epsSeq k) (heps_pos k)).1 p.1 p.2 hp.2).1,
        (le_abs_self _).trans ((hML n (epsSeq k) (heps_pos k)
          (inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) k]))).1 p.1 hp.1 p.2 hp.2)⟩
    have h2 : vLim n p.1 p.2 ∈ Set.Icc 0 M := by
      refine ⟨(hvLim_bounds n p.1 p.2 hp.2).1, ?_⟩
      exact le_of_tendsto (hvLim_pt n p.1 p.2 hp.2)
        (Filter.mem_of_superset (Ioo_mem_nhdsGT one_pos) fun ε hε ↦
          (le_abs_self _).trans ((hML n ε hε.1 hε.2.le).1 p.1 hp.1 p.2 hp.2))
    exact hγ_uc _ h2 _ h1 (hk p hp)
  -- Step 6: Uniform convergence `vLim n → v` on every compact `closedBall 0 R ×ˢ Icc 0 η`
  have hvLim_unif_n : ∀ R > 0,
      TendstoUniformlyOn (fun n (p : EuclideanSpace ℝ (Fin d) × ℝ) ↦ vLim n p.1 p.2)
        (Function.uncurry v) atTop (Metric.closedBall 0 R ×ˢ Set.Icc 0 η) := fun R hR ↦ by
    refine tendstoUniformlyOn_atTop_of_subseq fun φ hφ_mono ↦ ?_
    obtain ⟨ψ, vTil, hψ_mono, hvTil_cont, hvTil_unif⟩ :=
      exists_subseq_tendstoUniformlyOn_compact hη0 (F := fun k ↦ vLim (φ k)) (fun R' hR' ↦ by
        obtain ⟨M, L, hM, hL, hML⟩ := hvLim_lip R' hR'
        exact ⟨M, L, hM, hL, fun k ↦ hML (φ k)⟩)
    have hpt_sub : ∀ x, ∀ t ∈ Set.Icc 0 η,
        Tendsto (fun k ↦ vLim (φ (ψ k)) x t) atTop (𝓝 (vTil x t)) := fun x t ht ↦
      (hvTil_unif (‖x‖ + 1) (by positivity)).tendsto_at (x := (x, t))
        ⟨by rw [Metric.mem_closedBall, dist_zero_right]; linarith, ht⟩
    have hvTil_nn : ∀ x, ∀ t ∈ Set.Icc 0 η, 0 ≤ vTil x t := fun x t ht ↦
      ge_of_tendsto (hpt_sub x t ht) (Filter.Eventually.of_forall fun k ↦
        (hvLim_bounds (φ (ψ k)) x t ht).1)
    have hvTil_le : ∀ x, ∀ t ∈ Set.Icc 0 η, vTil x t ≤ C_gron * v x 0 := fun x t ht ↦
      le_of_tendsto (hpt_sub x t ht) (Filter.Eventually.of_forall fun k ↦
        (hvLim_bounds (φ (ψ k)) x t ht).2)
    have hvTil_0 : ∀ x, vTil x 0 = v x 0 := fun x ↦ by
      have h1 := hpt_sub x 0 (left_mem_Icc.mpr hη0.le)
      have h2 : ∀ᶠ k : ℕ in atTop, vLim (φ (ψ k)) x 0 = v x 0 := by
        obtain ⟨N, hN⟩ := exists_nat_ge ‖x‖
        refine Filter.eventually_atTop.mpr ⟨N, fun k hk ↦ hvLim_init (φ (ψ k)) x ?_⟩
        exact hN.trans (Nat.cast_le.mpr (hk.trans ((hφ_mono.comp hψ_mono).id_le k)))
      exact tendsto_nhds_unique h1 (tendsto_const_nhds.congr' (h2.mono fun _ h ↦ h.symm))
    have hvTil_weak : _root_.PorousMedium.IsWeakDensitySolOn d m η
        (fun x t ↦ _root_.PorousMedium.scaledDensity m (vTil x t)) := by
      refine isWeakDensitySolOn_of_tendstoUniformlyOn hm hη0
        (fun x t ht ↦ _root_.PorousMedium.scaledDensity_nonneg hm (hvTil_nn x t ht))
        ((hvTil_cont.div_const m).rpow_const fun _ _ ↦ Or.inr (one_div_nonneg.mpr hm1_pos.le))
        (fun k ↦ hvLim_weak (φ (ψ k))) (fun R' hR' ↦ ?_)
      obtain ⟨M, _, hM, _, hML⟩ := hvLim_lip R' hR'
      have huc_sd : UniformContinuousOn (fun r ↦ _root_.PorousMedium.scaledDensity m r)
          (Set.Icc 0 M) :=
        isCompact_Icc.uniformContinuousOn_of_continuous
          ((continuous_id.div_const m).rpow_const
            fun _ ↦ Or.inr (one_div_nonneg.mpr hm1_pos.le)).continuousOn
      rw [Metric.tendstoUniformlyOn_iff]
      intro δ hδ
      obtain ⟨γ, hγ, hγ_uc⟩ := Metric.uniformContinuousOn_iff.mp huc_sd δ hδ
      filter_upwards [Metric.tendstoUniformlyOn_iff.mp (hvTil_unif R' hR') γ hγ] with k hk p hp
      have h1 : vLim (φ (ψ k)) p.1 p.2 ∈ Set.Icc 0 M :=
        ⟨(hvLim_bounds (φ (ψ k)) p.1 p.2 hp.2).1,
          (le_abs_self _).trans ((hML (φ (ψ k))).1 p.1 hp.1 p.2 hp.2)⟩
      have h2 : vTil p.1 p.2 ∈ Set.Icc 0 M :=
        ⟨hvTil_nn p.1 p.2 hp.2,
          le_of_tendsto (hpt_sub p.1 p.2 hp.2) (Filter.Eventually.of_forall fun j ↦
            (le_abs_self _).trans ((hML (φ (ψ j))).1 p.1 hp.1 p.2 hp.2))⟩
      exact hγ_uc _ h2 _ h1 (hk p hp)
    have hvTil_bcp := isBCPSolutionOn_of_limit hm hη0 hηT hC_gron_pos hv0_nn hv_bcp
      hvTil_nn hvTil_le hvTil_0 hvTil_cont hvTil_weak
    have hae_eq := huniq hvTil_bcp (hv_bcp.mono hηT.le) Filter.EventuallyEq.rfl
    have hvTil_eq_Ico : ∀ t ∈ Set.Ico 0 η, ∀ x, vTil x t = v x t := fun t ht x ↦ by
      have hu_eq : _root_.PorousMedium.scaledDensity m (vTil x t) =
          _root_.PorousMedium.scaledDensity m (v x t) := by
        have hcont1 : Continuous (fun y ↦ _root_.PorousMedium.scaledDensity m (vTil y t)) :=
          ((continuousOn_univ.mp (hvTil_cont.comp
            (continuous_id.prodMk continuous_const).continuousOn
            fun _ _ ↦ ⟨trivial, ht.1, ht.2.le⟩)).div_const m).rpow_const
              fun _ ↦ Or.inr (one_div_nonneg.mpr hm1_pos.le)
        have hcont2 : Continuous (fun y ↦ _root_.PorousMedium.scaledDensity m (v y t)) :=
          ((continuousOn_univ.mp (hv_cl.1.continuousOn.comp
            (continuous_id.prodMk continuous_const).continuousOn
            fun _ _ ↦ ⟨trivial, ht.1, ht.2.trans hηT⟩)).div_const m).rpow_const
              fun _ ↦ Or.inr (one_div_nonneg.mpr hm1_pos.le)
        by_contra hne
        have hopen : IsOpen {y : EuclideanSpace ℝ (Fin d) |
            _root_.PorousMedium.scaledDensity m (vTil y t) ≠
              _root_.PorousMedium.scaledDensity m (v y t)} :=
          isOpen_ne_fun hcont1 hcont2
        have hpos : 0 < volume {y : EuclideanSpace ℝ (Fin d) |
            _root_.PorousMedium.scaledDensity m (vTil y t) ≠
              _root_.PorousMedium.scaledDensity m (v y t)} :=
          hopen.measure_pos volume ⟨x, hne⟩
        have hzero : volume {y : EuclideanSpace ℝ (Fin d) |
            _root_.PorousMedium.scaledDensity m (vTil y t) ≠
              _root_.PorousMedium.scaledDensity m (v y t)} = 0 :=
          ae_iff.mp (hae_eq t ht)
        exact hpos.ne' hzero
      exact le_antisymm
        ((_root_.PorousMedium.scaledDensity_le_scaledDensity hm (hvTil_nn x t ⟨ht.1, ht.2.le⟩)
          (hv_cl.2.1 x t ⟨ht.1, ht.2.trans hηT⟩).le).mp hu_eq.le)
        ((_root_.PorousMedium.scaledDensity_le_scaledDensity hm
          (hv_cl.2.1 x t ⟨ht.1, ht.2.trans hηT⟩).le
          (hvTil_nn x t ⟨ht.1, ht.2.le⟩)).mp hu_eq.symm.le)
    have hvTil_eq_Icc : ∀ x, ∀ t ∈ Set.Icc 0 η, vTil x t = v x t := fun x t ht ↦ by
      rcases lt_or_eq_of_le ht.2 with hlt | hEq
      · exact hvTil_eq_Ico t ⟨ht.1, hlt⟩ x
      · rw [hEq]
        let seq : ℕ → ℝ := fun k ↦ η * (1 - ((k : ℝ) + 2)⁻¹)
        have hseq_mem : ∀ k : ℕ, seq k ∈ Set.Ico 0 η := fun k ↦ by
          have h1 : ((k : ℝ) + 2)⁻¹ < 1 :=
            inv_lt_one_of_one_lt₀ (by linarith [Nat.cast_nonneg (α := ℝ) k])
          have h2 : (0 : ℝ) < ((k : ℝ) + 2)⁻¹ := by positivity
          dsimp [seq]
          exact ⟨mul_nonneg hη0.le (by linarith), by nlinarith⟩
        have hseq_tend : Tendsto seq atTop (𝓝 η) := by
          have hinv : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 2)⁻¹) atTop (𝓝 (0 : ℝ)) :=
            tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
          simpa [seq] using (tendsto_const_nhds (x := (1 : ℝ)).sub hinv).const_mul η
        have h1 : Tendsto (fun k ↦ vTil x (seq k)) atTop (𝓝 (vTil x η)) :=
          ((hvTil_cont.comp (continuous_const.prodMk continuous_id).continuousOn
            fun s hs ↦ ⟨trivial, hs⟩).continuousWithinAt (right_mem_Icc.mpr hη0.le)).tendsto.comp
            (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hseq_tend
              (Filter.Eventually.of_forall fun k ↦ ⟨(hseq_mem k).1, (hseq_mem k).2.le⟩))
        have h2 : Tendsto (fun k ↦ v x (seq k)) atTop (𝓝 (v x η)) :=
          ((hv_cl.1.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
            fun s (hs : s ∈ Set.Icc 0 η) ↦ ⟨trivial, hs.1, hs.2.trans_lt hηT⟩).continuousWithinAt
              (right_mem_Icc.mpr hη0.le)).tendsto.comp
            (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hseq_tend
              (Filter.Eventually.of_forall fun k ↦ ⟨(hseq_mem k).1, (hseq_mem k).2.le⟩))
        have heq_s : (fun k ↦ vTil x (seq k)) = fun k ↦ v x (seq k) :=
          funext fun k ↦ hvTil_eq_Ico (seq k) (hseq_mem k) x
        exact tendsto_nhds_unique h1 (heq_s ▸ h2)
    refine ⟨ψ, hψ_mono, ?_⟩
    exact (hvTil_unif R hR).congr_right fun p hp ↦ hvTil_eq_Icc p.1 p.2 hp.2
  -- Step 7: Assemble Conclusions 1 and 2
  refine ⟨vLim, fun x₀ t ht ↦ ?_, fun x₀ t ht ↦ ?_⟩
  · obtain ⟨_, _, h1⟩ := hpart1_and_holder x₀
    obtain ⟨N, hN⟩ := exists_nat_ge (‖x₀‖ + 3)
    exact Filter.eventually_atTop.mpr ⟨N, fun n hn ↦
      (h1 n (hN.trans (Nat.cast_le.mpr hn)) t ht).1⟩
  · obtain ⟨C_H, hCH, h1⟩ := hpart1_and_holder x₀
    obtain ⟨N, hN⟩ := exists_nat_ge (‖x₀‖ + 3)
    have hunif_x : TendstoUniformlyOn (fun n y ↦ vLim n y t) (fun y ↦ v y t)
        atTop (Metric.ball x₀ (1 / 2)) := by
      have hsub : Metric.ball x₀ (1 / 2) ⊆ Metric.closedBall 0 (‖x₀‖ + 1) := fun y hy ↦ by
        rw [Metric.mem_closedBall, dist_zero_right]
        rw [Metric.mem_ball, dist_eq_norm] at hy
        have h1 : ‖y‖ - ‖x₀‖ ≤ ‖y - x₀‖ := norm_sub_norm_le y x₀
        linarith
      rw [Metric.tendstoUniformlyOn_iff]
      intro δ hδ
      filter_upwards [Metric.tendstoUniformlyOn_iff.mp
        (hvLim_unif_n (‖x₀‖ + 1) (by positivity)) δ hδ] with n hn y hy
      exact hn (y, t) ⟨hsub hy, ht⟩
    have hreg_n : ∀ᶠ n : ℕ in atTop,
        (∀ y ∈ Metric.ball x₀ (1 / 2),
          DifferentiableAt ℝ (fun z ↦ vLim n z t) y ∧
          DifferentiableAt ℝ (fderiv ℝ (fun z ↦ vLim n z t)) y) ∧
        (∀ y ∈ Metric.ball x₀ (1 / 2), ∀ z ∈ Metric.ball x₀ (1 / 2),
          ‖fderiv ℝ (fderiv ℝ (fun w ↦ vLim n w t)) y -
            fderiv ℝ (fderiv ℝ (fun w ↦ vLim n w t)) z‖ ≤
              C_H * (dist y z) ^ (1 / 2 : ℝ)) :=
      Filter.eventually_atTop.mpr ⟨N, fun n hn ↦
        (h1 n (hN.trans (Nat.cast_le.mpr hn)) t ht).2⟩
    have hres := tendstoSpatialC2At_of_tendstoUniformlyOn_holderSndDeriv
      (by norm_num : (0 : ℝ) < 1 / 2) hCH hunif_x hreg_n
    exact ⟨hres.1, hres.2.1, hres.2.2.1⟩

end PaperLib.PorousMedium
