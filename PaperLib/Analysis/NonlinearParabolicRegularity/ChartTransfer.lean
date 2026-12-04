module

public import PaperLib.Analysis.NonlinearParabolicRegularity.FermiAtlas
public import PaperLib.Analysis.NonlinearParabolicRegularity.SmoothComposition
public import PaperLib.Analysis.ParabolicCauchyRegularity.SchauderEstimate

/-!
# Cylindrical Chart Extensions, Lifted Metrics, Laplacian Chain Rule, and Neumann Transfer

This module extends the boundary Fermi charts of `FermiAtlas` to globally smooth compactly
supported diffeomorphism candidates on `ℝⁿ`, builds slab-independent localized push/pull
operators on `ParabolicC2HolderSpace`, lifts the cross-sectional chart metrics to `(1/2, 3)`
uniformly parabolic even-in-`w₁` cylindrical metrics, proves the exact Fermi-chart Laplacian chain
rule, and transfers homogeneous lateral Neumann boundary conditions between physical and chart
coordinates.

## Main declarations

* `TauCeti.PDE.chartBump`, `TauCeti.PDE.toFunExt`, `TauCeti.PDE.invFunExt`,
  `TauCeti.PDE.pullCutoff`: globally smooth compactly supported Fermi chart extensions and
  pullback cutoffs.
* `TauCeti.PDE.cylToFunExt`, `TauCeti.PDE.cylInvFunExt`,
  `TauCeti.PDE.exists_pushChartParabolicC2L`, `TauCeti.PDE.exists_pullChartParabolicC2L`,
  `TauCeti.PDE.cylInvFunExt_nonneg_of_mem_tsupport_chi`,
  `TauCeti.PDE.push_evenReflect_pull_eq_chi_mul`: cylindrical chart lifts, slab-independent
  push/pull operators, and pointwise push-reflect-pull recovery on `closure (cylDomain Ω)`.
* `TauCeti.PDE.cylMetricExt`, `TauCeti.PDE.exists_cylMetricHolder`: symmetric, even-in-`w₁`,
  normal-block-diagonal `(1 / 2, 3)`-uniformly parabolic lifted cylindrical metrics.
* `TauCeti.PDE.laplacian_comp_smooth`, `TauCeti.PDE.cylChartDrift`,
  `TauCeti.PDE.laplacian_comp_cylInvFunExt`: general Laplacian chain rule and exact Fermi-chart
  Laplacian expansion.
* `TauCeti.PDE.inner_grad_pushChart_cylLiftNormal_eq_zero`,
  `TauCeti.PDE.normalDeriv_pullChart_eq_zero`: bidirectional transfer of homogeneous lateral
  Neumann boundary conditions.
-/

public section
noncomputable section

open Set Metric Filter Topology Laplacian
open scoped ContDiff ENNReal NNReal BoundedContinuousFunction

namespace TauCeti.PDE

open PaperLib.Analysis.NonlinearParabolicRegularity
open TauCeti ParabolicSpaceTime ParabolicC2HolderSpace

/-! ### Global smooth chart extensions and localized push/pull operators -/

section ChartExtensions

variable {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin (n - 1)))}

private lemma isCompact_toFun_closedFermiBox_7_8 {hd : 0 < n - 1}
    (A : FermiAtlas hd Ω) (m : Fin A.numCharts) :
    IsCompact ((A.chart m).toFun ''
      closedFermiBox (7 * (A.chart m).r₀ / 8) (7 * (A.chart m).ρ₀ / 8)) :=
  (isCompact_closedFermiBox hd _ _).image_of_continuousOn
    ((A.chart m).contDiffOn_toFun.continuousOn.mono
      (closedFermiBox_subset_fermiBox (by linarith [(A.chart m).r₀_pos])
        (by linarith [(A.chart m).ρ₀_pos])))

private lemma isOpen_toFun_fermiBox_13_16 {hd : 0 < n - 1}
    (A : FermiAtlas hd Ω) (m : Fin A.numCharts) :
    IsOpen ((A.chart m).toFun ''
      fermiBox (13 * (A.chart m).r₀ / 16) (13 * (A.chart m).ρ₀ / 16)) := by
  have heq_set : (A.chart m).toFun ''
      fermiBox (13 * (A.chart m).r₀ / 16) (13 * (A.chart m).ρ₀ / 16) =
      (A.chart m).toFun '' fermiBox (A.chart m).r₀ (A.chart m).ρ₀ ∩
        (A.chart m).invFun ⁻¹'
          fermiBox (13 * (A.chart m).r₀ / 16) (13 * (A.chart m).ρ₀ / 16) := by
    ext y; constructor
    · rintro ⟨w, hw, rfl⟩
      have hwf : w ∈ fermiBox (A.chart m).r₀ (A.chart m).ρ₀ := mem_fermiBox_iff.mpr
        ⟨(mem_fermiBox_iff.mp hw).1.trans (by linarith [(A.chart m).r₀_pos]),
         (mem_fermiBox_iff.mp hw).2.trans (by linarith [(A.chart m).ρ₀_pos])⟩
      exact ⟨⟨w, hwf, rfl⟩, by rwa [mem_preimage, (A.chart m).left_inv w hwf]⟩
    · rintro ⟨hyT, hyB⟩
      exact ⟨(A.chart m).invFun y, hyB, (A.chart m).right_inv y hyT⟩
  rw [heq_set]
  exact (A.chart m).contDiffOn_invFun.continuousOn.isOpen_inter_preimage
    (A.chart m).open_target (isOpen_fermiBox _ _)

/-- Smooth bump on the `m`-th Fermi chart box equal to `1` on `fermiBox (13 r₀/16) (13 ρ₀/16)`
and supported in `closedFermiBox (7 r₀/8) (7 ρ₀/8)`. -/
def chartBump {hd : 0 < n - 1} (A : FermiAtlas hd Ω) (m : Fin A.numCharts) :
    EuclideanSpace ℝ (Fin (n - 1)) → ℝ :=
  let C := A.chart m
  fermiBoxBump (13 * C.r₀ / 16) (7 * C.r₀ / 8) (13 * C.ρ₀ / 16) (7 * C.ρ₀ / 8)
    (by linarith [C.r₀_pos]) (by linarith [C.r₀_pos])
    (by linarith [C.ρ₀_pos]) (by linarith [C.ρ₀_pos])

/-- The Fermi chart bump `chartBump A m` is globally smooth. -/
theorem contDiff_chartBump {hd : 0 < n - 1} (A : FermiAtlas hd Ω) (m : Fin A.numCharts) :
    ContDiff ℝ ∞ (chartBump A m) :=
  contDiff_fermiBoxBump hd _ _ _ _

/-- The topological support of `chartBump A m` is contained in the closed `7 / 8`-Fermi box. -/
theorem tsupport_chartBump_subset {hd : 0 < n - 1} (A : FermiAtlas hd Ω) (m : Fin A.numCharts) :
    tsupport (chartBump A m) ⊆
      closedFermiBox (7 * (A.chart m).r₀ / 8) (7 * (A.chart m).ρ₀ / 8) :=
  tsupport_fermiBoxBump_subset _ _ _ _

/-- The Fermi chart bump `chartBump A m` equals `1` on the closed `13 / 16`-Fermi box. -/
theorem chartBump_eq_one {hd : 0 < n - 1} (A : FermiAtlas hd Ω) (m : Fin A.numCharts)
    {z : EuclideanSpace ℝ (Fin (n - 1))}
    (hz : z ∈ closedFermiBox (13 * (A.chart m).r₀ / 16) (13 * (A.chart m).ρ₀ / 16)) :
    chartBump A m z = 1 :=
  fermiBoxBump_eq_one _ _ _ _ hz

/-- Globally smooth compactly supported extension of `(A.chart m).toFun`. -/
def toFunExt {hd : 0 < n - 1} (A : FermiAtlas hd Ω) (m : Fin A.numCharts)
    (z : EuclideanSpace ℝ (Fin (n - 1))) : EuclideanSpace ℝ (Fin (n - 1)) := by
  classical
  exact if z ∈ fermiBox (A.chart m).r₀ (A.chart m).ρ₀ then
    chartBump A m z • (A.chart m).toFun z
  else 0

/-- On the closed `13 / 16`-Fermi box, `toFunExt A m` agrees with `(A.chart m).toFun`. -/
theorem toFunExt_eq_on {hd : 0 < n - 1} (A : FermiAtlas hd Ω) (m : Fin A.numCharts)
    {z : EuclideanSpace ℝ (Fin (n - 1))}
    (hz : z ∈ closedFermiBox (13 * (A.chart m).r₀ / 16) (13 * (A.chart m).ρ₀ / 16)) :
    toFunExt A m z = (A.chart m).toFun z := by
  classical
  have hmem : z ∈ fermiBox (A.chart m).r₀ (A.chart m).ρ₀ :=
    closedFermiBox_subset_fermiBox (by linarith [(A.chart m).r₀_pos])
      (by linarith [(A.chart m).ρ₀_pos]) hz
  simp only [toFunExt, hmem, ↓reduceIte, chartBump_eq_one A m hz, one_smul]

/-- Outside the closed `7 / 8`-Fermi box, `toFunExt A m` vanishes identically. -/
theorem toFunExt_eq_zero_of_not_mem {hd : 0 < n - 1} (A : FermiAtlas hd Ω) (m : Fin A.numCharts)
    {z : EuclideanSpace ℝ (Fin (n - 1))}
    (hz : z ∉ closedFermiBox (7 * (A.chart m).r₀ / 8) (7 * (A.chart m).ρ₀ / 8)) :
    toFunExt A m z = 0 := by
  classical
  have hb0 : chartBump A m z = 0 :=
    image_eq_zero_of_notMem_tsupport (fun h ↦ hz (tsupport_chartBump_subset A m h))
  simp [toFunExt, hb0]

/-- The extended forward chart map `toFunExt A m` has compact support. -/
theorem hasCompactSupport_toFunExt {hd : 0 < n - 1} (A : FermiAtlas hd Ω) (m : Fin A.numCharts) :
    HasCompactSupport (toFunExt A m) :=
  HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedFermiBox hd (7 * (A.chart m).r₀ / 8) (7 * (A.chart m).ρ₀ / 8))
    (fun z hz ↦ by
      by_contra hnot; exact hz (toFunExt_eq_zero_of_not_mem A m hnot))

/-- The extended forward chart map `toFunExt A m` is globally smooth. -/
theorem contDiff_toFunExt {hd : 0 < n - 1} (A : FermiAtlas hd Ω) (m : Fin A.numCharts) :
    ContDiff ℝ ∞ (toFunExt A m) := by
  classical
  rw [contDiff_iff_contDiffAt]
  intro z
  by_cases hz : z ∈ fermiBox (A.chart m).r₀ (A.chart m).ρ₀
  · have hopen := isOpen_fermiBox (d := n - 1) (A.chart m).r₀ (A.chart m).ρ₀
    have hev : toFunExt A m =ᶠ[𝓝 z] fun w ↦ chartBump A m w • (A.chart m).toFun w := by
      filter_upwards [hopen.mem_nhds hz] with w hw; simp [toFunExt, hw]
    exact (((contDiff_chartBump A m).contDiffAt).smul
      ((A.chart m).contDiffOn_toFun.contDiffAt (hopen.mem_nhds hz))).congr_of_eventuallyEq hev
  · have hnot :
        z ∉ closedFermiBox (7 * (A.chart m).r₀ / 8) (7 * (A.chart m).ρ₀ / 8) := fun h ↦
      hz (closedFermiBox_subset_fermiBox (by linarith [(A.chart m).r₀_pos])
        (by linarith [(A.chart m).ρ₀_pos]) h)
    have hopen := (isClosed_closedFermiBox (d := n - 1) (7 * (A.chart m).r₀ / 8)
      (7 * (A.chart m).ρ₀ / 8)).isOpen_compl
    have hev : toFunExt A m =ᶠ[𝓝 z] 0 := by
      filter_upwards [hopen.mem_nhds hnot] with w hw; exact toFunExt_eq_zero_of_not_mem A m hw
    exact contDiffAt_const.congr_of_eventuallyEq hev

/-- Globally smooth compactly supported extension of `(A.chart m).invFun`. -/
def invFunExt {hd : 0 < n - 1} (A : FermiAtlas hd Ω) (m : Fin A.numCharts)
    (y : EuclideanSpace ℝ (Fin (n - 1))) : EuclideanSpace ℝ (Fin (n - 1)) := by
  classical
  exact if y ∈ (A.chart m).toFun '' fermiBox (A.chart m).r₀ (A.chart m).ρ₀ then
    chartBump A m ((A.chart m).invFun y) • (A.chart m).invFun y
  else 0

/-- On the image of the closed `13 / 16`-Fermi box under `(A.chart m).toFun`, `invFunExt A m`
agrees with `(A.chart m).invFun`. -/
theorem invFunExt_eq_on {hd : 0 < n - 1} (A : FermiAtlas hd Ω) (m : Fin A.numCharts)
    {y : EuclideanSpace ℝ (Fin (n - 1))}
    (hy : y ∈ (A.chart m).toFun ''
      closedFermiBox (13 * (A.chart m).r₀ / 16) (13 * (A.chart m).ρ₀ / 16)) :
    invFunExt A m y = (A.chart m).invFun y := by
  classical
  rcases hy with ⟨z, hz, rfl⟩
  have hzf : z ∈ fermiBox (A.chart m).r₀ (A.chart m).ρ₀ :=
    closedFermiBox_subset_fermiBox (by linarith [(A.chart m).r₀_pos])
      (by linarith [(A.chart m).ρ₀_pos]) hz
  have hmem :
      (A.chart m).toFun z ∈ (A.chart m).toFun '' fermiBox (A.chart m).r₀ (A.chart m).ρ₀ :=
    ⟨z, hzf, rfl⟩
  simp only [invFunExt, hmem, ↓reduceIte, (A.chart m).left_inv z hzf, chartBump_eq_one A m hz,
    one_smul]

/-- Outside the image of the closed `7 / 8`-Fermi box under `(A.chart m).toFun`, `invFunExt A m`
vanishes identically. -/
theorem invFunExt_eq_zero_of_not_mem {hd : 0 < n - 1} (A : FermiAtlas hd Ω) (m : Fin A.numCharts)
    {y : EuclideanSpace ℝ (Fin (n - 1))}
    (hy : y ∉ (A.chart m).toFun ''
      closedFermiBox (7 * (A.chart m).r₀ / 8) (7 * (A.chart m).ρ₀ / 8)) :
    invFunExt A m y = 0 := by
  classical
  by_cases hmem : y ∈ (A.chart m).toFun '' fermiBox (A.chart m).r₀ (A.chart m).ρ₀
  · have hnot : (A.chart m).invFun y ∉
        closedFermiBox (7 * (A.chart m).r₀ / 8) (7 * (A.chart m).ρ₀ / 8) := by
      intro hin
      exact hy ⟨(A.chart m).invFun y, hin, (A.chart m).right_inv y hmem⟩
    have hb0 : chartBump A m ((A.chart m).invFun y) = 0 :=
      image_eq_zero_of_notMem_tsupport (fun h ↦ hnot (tsupport_chartBump_subset A m h))
    simp [invFunExt, hmem, hb0]
  · simp [invFunExt, hmem]

/-- The extended inverse chart map `invFunExt A m` has compact support. -/
theorem hasCompactSupport_invFunExt {hd : 0 < n - 1} (A : FermiAtlas hd Ω) (m : Fin A.numCharts) :
    HasCompactSupport (invFunExt A m) :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_toFun_closedFermiBox_7_8 A m)
    fun y hy ↦ by by_contra hnot; exact hy (invFunExt_eq_zero_of_not_mem A m hnot)

/-- The extended inverse chart map `invFunExt A m` is globally smooth. -/
theorem contDiff_invFunExt {hd : 0 < n - 1} (A : FermiAtlas hd Ω) (m : Fin A.numCharts) :
    ContDiff ℝ ∞ (invFunExt A m) := by
  classical
  rw [contDiff_iff_contDiffAt]
  intro y
  by_cases hy : y ∈ (A.chart m).toFun '' fermiBox (A.chart m).r₀ (A.chart m).ρ₀
  · have hopen := (A.chart m).open_target
    have hev : invFunExt A m =ᶠ[𝓝 y]
        fun w ↦ chartBump A m ((A.chart m).invFun w) • (A.chart m).invFun w := by
      filter_upwards [hopen.mem_nhds hy] with w hw; simp [invFunExt, hw]
    have hinv := (A.chart m).contDiffOn_invFun.contDiffAt (hopen.mem_nhds hy)
    exact (((contDiff_chartBump A m).contDiffAt.comp y hinv).smul hinv).congr_of_eventuallyEq hev
  · have hK := isCompact_toFun_closedFermiBox_7_8 A m
    have hnot : y ∉ (A.chart m).toFun ''
        closedFermiBox (7 * (A.chart m).r₀ / 8) (7 * (A.chart m).ρ₀ / 8) := fun h ↦ by
      rcases h with ⟨z, hz, rfl⟩
      exact hy ⟨z, closedFermiBox_subset_fermiBox (by linarith [(A.chart m).r₀_pos])
        (by linarith [(A.chart m).ρ₀_pos]) hz, rfl⟩
    have hev : invFunExt A m =ᶠ[𝓝 y] 0 := by
      filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hnot] with w hw
      exact invFunExt_eq_zero_of_not_mem A m hw
    exact contDiffAt_const.congr_of_eventuallyEq hev

/-- Pullback of a cross-sectional cutoff `φ` (supported in the `3/4` chart box) into Fermi chart
coordinates, extended by `0` outside the Fermi box. -/
def pullCutoff {hd : 0 < n - 1} (A : FermiAtlas hd Ω) (m : Fin A.numCharts)
    (φ : EuclideanSpace ℝ (Fin (n - 1)) → ℝ) (z : EuclideanSpace ℝ (Fin (n - 1))) : ℝ := by
  classical
  exact if z ∈ fermiBox (A.chart m).r₀ (A.chart m).ρ₀ then φ ((A.chart m).toFun z) else 0

/-- Inside the open Fermi box of chart `m`, `pullCutoff A m φ` evaluates `φ ∘ (A.chart m).toFun`. -/
theorem pullCutoff_of_mem {hd : 0 < n - 1} (A : FermiAtlas hd Ω) (m : Fin A.numCharts)
    {φ : EuclideanSpace ℝ (Fin (n - 1)) → ℝ} {z : EuclideanSpace ℝ (Fin (n - 1))}
    (hz : z ∈ fermiBox (A.chart m).r₀ (A.chart m).ρ₀) :
    pullCutoff A m φ z = φ ((A.chart m).toFun z) := by
  classical
  simp [pullCutoff, hz]

/-- If `φ` takes values in `[0, 1]`, then `pullCutoff A m φ` also takes values in `[0, 1]`. -/
theorem pullCutoff_mem_Icc {hd : 0 < n - 1} (A : FermiAtlas hd Ω) (m : Fin A.numCharts)
    {φ : EuclideanSpace ℝ (Fin (n - 1)) → ℝ} (hφ : ∀ y, φ y ∈ Icc 0 1)
    (z : EuclideanSpace ℝ (Fin (n - 1))) :
    pullCutoff A m φ z ∈ Icc 0 1 := by
  classical
  by_cases hz : z ∈ fermiBox (A.chart m).r₀ (A.chart m).ρ₀
  · rw [pullCutoff_of_mem A m hz]; exact hφ _
  · simp [pullCutoff, hz]

/-- If `tsupport φ` lies in the `3 / 4`-Fermi box image, then `pullCutoff A m φ` vanishes outside
the closed `3 / 4`-Fermi box. -/
theorem pullCutoff_eq_zero_of_not_mem {hd : 0 < n - 1} (A : FermiAtlas hd Ω) (m : Fin A.numCharts)
    {φ : EuclideanSpace ℝ (Fin (n - 1)) → ℝ}
    (hsupp : tsupport φ ⊆ (A.chart m).toFun ''
      closedFermiBox (3 * (A.chart m).r₀ / 4) (3 * (A.chart m).ρ₀ / 4))
    {z : EuclideanSpace ℝ (Fin (n - 1))}
    (hz : z ∉ closedFermiBox (3 * (A.chart m).r₀ / 4) (3 * (A.chart m).ρ₀ / 4)) :
    pullCutoff A m φ z = 0 := by
  classical
  by_cases hmem : z ∈ fermiBox (A.chart m).r₀ (A.chart m).ρ₀
  · simp only [pullCutoff, hmem, ↓reduceIte]
    refine image_eq_zero_of_notMem_tsupport fun hin ↦ ?_
    rcases hsupp hin with ⟨z', hz', heq⟩
    have hz'f : z' ∈ fermiBox (A.chart m).r₀ (A.chart m).ρ₀ :=
      closedFermiBox_subset_fermiBox (by linarith [(A.chart m).r₀_pos])
        (by linarith [(A.chart m).ρ₀_pos]) hz'
    have hzz' : z = z' := by
      rw [← (A.chart m).left_inv z hmem, ← heq, (A.chart m).left_inv z' hz'f]
    exact hz (hzz' ▸ hz')
  · simp [pullCutoff, hmem]

/-- If `tsupport φ` lies in the `3 / 4`-Fermi box image, then `pullCutoff A m φ` has compact
support. -/
theorem hasCompactSupport_pullCutoff {hd : 0 < n - 1} (A : FermiAtlas hd Ω) (m : Fin A.numCharts)
    {φ : EuclideanSpace ℝ (Fin (n - 1)) → ℝ}
    (hsupp : tsupport φ ⊆ (A.chart m).toFun ''
      closedFermiBox (3 * (A.chart m).r₀ / 4) (3 * (A.chart m).ρ₀ / 4)) :
    HasCompactSupport (pullCutoff A m φ) :=
  HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedFermiBox hd (3 * (A.chart m).r₀ / 4) (3 * (A.chart m).ρ₀ / 4))
    fun z hz ↦ by by_contra hnot; exact hz (pullCutoff_eq_zero_of_not_mem A m hsupp hnot)

/-- If `φ` is globally smooth with `tsupport φ` in the `3 / 4`-Fermi box image, then
`pullCutoff A m φ` is globally smooth. -/
theorem contDiff_pullCutoff {hd : 0 < n - 1} (A : FermiAtlas hd Ω) (m : Fin A.numCharts)
    {φ : EuclideanSpace ℝ (Fin (n - 1)) → ℝ}
    (hφ : ContDiff ℝ ∞ φ)
    (hsupp : tsupport φ ⊆ (A.chart m).toFun ''
      closedFermiBox (3 * (A.chart m).r₀ / 4) (3 * (A.chart m).ρ₀ / 4)) :
    ContDiff ℝ ∞ (pullCutoff A m φ) := by
  classical
  rw [contDiff_iff_contDiffAt]
  intro z
  by_cases hz : z ∈ fermiBox (A.chart m).r₀ (A.chart m).ρ₀
  · have hopen := isOpen_fermiBox (d := n - 1) (A.chart m).r₀ (A.chart m).ρ₀
    have hev : pullCutoff A m φ =ᶠ[𝓝 z] fun w ↦ φ ((A.chart m).toFun w) := by
      filter_upwards [hopen.mem_nhds hz] with w hw; simp [pullCutoff, hw]
    exact (hφ.contDiffAt.comp z ((A.chart m).contDiffOn_toFun.contDiffAt
      (hopen.mem_nhds hz))).congr_of_eventuallyEq hev
  · have hnot :
        z ∉ closedFermiBox (3 * (A.chart m).r₀ / 4) (3 * (A.chart m).ρ₀ / 4) := fun h ↦
      hz (closedFermiBox_subset_fermiBox (by linarith [(A.chart m).r₀_pos])
        (by linarith [(A.chart m).ρ₀_pos]) h)
    have hopen := (isClosed_closedFermiBox (d := n - 1) (3 * (A.chart m).r₀ / 4)
      (3 * (A.chart m).ρ₀ / 4)).isOpen_compl
    have hev : pullCutoff A m φ =ᶠ[𝓝 z] 0 := by
      filter_upwards [hopen.mem_nhds hnot] with w hw
      exact pullCutoff_eq_zero_of_not_mem A m hsupp hw
    exact contDiffAt_const.congr_of_eventuallyEq hev

/-- Cylindrical lifted forward chart extension `ℝⁿ → ℝⁿ`. -/
def cylToFunExt {hd : 0 < n - 1} (A : FermiAtlas hd Ω) (m : Fin A.numCharts) :
    EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
  liftCrossMap (toFunExt A m)

/-- Cylindrical lifted inverse chart extension `ℝⁿ → ℝⁿ`. -/
def cylInvFunExt {hd : 0 < n - 1} (A : FermiAtlas hd Ω) (m : Fin A.numCharts) :
    EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
  liftCrossMap (invFunExt A m)

/-- Cross-sectional projection commutes with the cylindrical forward chart extension
`cylToFunExt A m`. -/
@[simp]
theorem cylCrossProj_cylToFunExt {hn : 0 < n} {hd : 0 < n - 1}
    (A : FermiAtlas hd Ω) (m : Fin A.numCharts) (w : EuclideanSpace ℝ (Fin n)) :
    cylCrossProj (cylToFunExt A m w) = toFunExt A m (cylCrossProj w) :=
  cylCrossProj_liftCrossMap hn _ _

/-- The cylindrical forward chart extension `cylToFunExt A m` preserves the axial coordinate. -/
theorem axialCoord_cylToFunExt {hn : 0 < n} {hd : 0 < n - 1}
    (A : FermiAtlas hd Ω) (m : Fin A.numCharts) (w : EuclideanSpace ℝ (Fin n)) :
    axialCoord (cylToFunExt A m w) = axialCoord w :=
  axialCoord_liftCrossMap hn _ _

/-- Cross-sectional projection commutes with the cylindrical inverse chart extension
`cylInvFunExt A m`. -/
@[simp]
theorem cylCrossProj_cylInvFunExt {hn : 0 < n} {hd : 0 < n - 1}
    (A : FermiAtlas hd Ω) (m : Fin A.numCharts) (x : EuclideanSpace ℝ (Fin n)) :
    cylCrossProj (cylInvFunExt A m x) = invFunExt A m (cylCrossProj x) :=
  cylCrossProj_liftCrossMap hn _ _

/-- The cylindrical inverse chart extension `cylInvFunExt A m` preserves the axial coordinate. -/
theorem axialCoord_cylInvFunExt {hn : 0 < n} {hd : 0 < n - 1}
    (A : FermiAtlas hd Ω) (m : Fin A.numCharts) (x : EuclideanSpace ℝ (Fin n)) :
    axialCoord (cylInvFunExt A m x) = axialCoord x :=
  axialCoord_liftCrossMap hn _ _

/-- `cylToFunExt A m` has bounded `C²` derivatives and globally Lipschitz `0, 1, 2`-jets. -/
theorem exists_isBoundedC2Lip_cylToFunExt (hn : 0 < n) {hd : 0 < n - 1}
    (A : FermiAtlas hd Ω) (m : Fin A.numCharts) :
    ∃ (L₀ : ℝ≥0) (M₁ : ℝ) (L₁ : ℝ≥0) (M₂ : ℝ) (L₂ : ℝ≥0),
      IsBoundedC2Lip (cylToFunExt A m) L₀ M₁ L₁ M₂ L₂ :=
  exists_isBoundedC2Lip_liftCrossMap hn (contDiff_toFunExt A m) (hasCompactSupport_toFunExt A m)

/-- `cylInvFunExt A m` has bounded `C²` derivatives and globally Lipschitz `0, 1, 2`-jets. -/
theorem exists_isBoundedC2Lip_cylInvFunExt (hn : 0 < n) {hd : 0 < n - 1}
    (A : FermiAtlas hd Ω) (m : Fin A.numCharts) :
    ∃ (L₀ : ℝ≥0) (M₁ : ℝ) (L₁ : ℝ≥0) (M₂ : ℝ) (L₂ : ℝ≥0),
      IsBoundedC2Lip (cylInvFunExt A m) L₀ M₁ L₁ M₂ L₂ :=
  exists_isBoundedC2Lip_liftCrossMap hn (contDiff_invFunExt A m) (hasCompactSupport_invFunExt A m)

private lemma mem_box13_and_invFunExt_eq {hd : 0 < n - 1}
    (A : FermiAtlas hd Ω) (m : Fin A.numCharts) {z y : EuclideanSpace ℝ (Fin (n - 1))}
    (hz : z ∈ closedFermiBox (3 * (A.chart m).r₀ / 4) (3 * (A.chart m).ρ₀ / 4))
    (hy : (A.chart m).toFun z = y) :
    z ∈ closedFermiBox (13 * (A.chart m).r₀ / 16) (13 * (A.chart m).ρ₀ / 16) ∧
      z ∈ fermiBox (A.chart m).r₀ (A.chart m).ρ₀ ∧
      invFunExt A m y = z := by
  have hz13 : z ∈ closedFermiBox (13 * (A.chart m).r₀ / 16) (13 * (A.chart m).ρ₀ / 16) :=
    mem_closedFermiBox_iff.mpr
      ⟨(mem_closedFermiBox_iff.mp hz).1.trans (by linarith [(A.chart m).r₀_pos]),
       (mem_closedFermiBox_iff.mp hz).2.trans (by linarith [(A.chart m).ρ₀_pos])⟩
  have hzf : z ∈ fermiBox (A.chart m).r₀ (A.chart m).ρ₀ :=
    closedFermiBox_subset_fermiBox (by linarith [(A.chart m).r₀_pos])
      (by linarith [(A.chart m).ρ₀_pos]) hz13
  have hinv : invFunExt A m y = z := by
    rw [invFunExt_eq_on A m ⟨z, hz13, hy⟩, ← hy, (A.chart m).left_inv z hzf]
  exact ⟨hz13, hzf, hinv⟩

/-- On points whose cross-section lies in the `13 / 16`-Fermi box image, `cylToFunExt A m` is a
left inverse to `cylInvFunExt A m`. -/
theorem cylToFunExt_cylInvFunExt_eq {hn : 0 < n} {hd : 0 < n - 1}
    (A : FermiAtlas hd Ω) (m : Fin A.numCharts) {x : EuclideanSpace ℝ (Fin n)}
    (hx : cylCrossProj x ∈ (A.chart m).toFun ''
      closedFermiBox (13 * (A.chart m).r₀ / 16) (13 * (A.chart m).ρ₀ / 16)) :
    cylToFunExt A m (cylInvFunExt A m x) = x := by
  rcases hx with ⟨z, hz, hy⟩
  have hzf : z ∈ fermiBox (A.chart m).r₀ (A.chart m).ρ₀ :=
    closedFermiBox_subset_fermiBox (by linarith [(A.chart m).r₀_pos])
      (by linarith [(A.chart m).ρ₀_pos]) hz
  have hinv : invFunExt A m (cylCrossProj x) = z := by
    rw [invFunExt_eq_on A m ⟨z, hz, hy⟩, ← hy, (A.chart m).left_inv z hzf]
  rw [cylToFunExt, liftCrossMap_apply, cylCrossProj_cylInvFunExt (hn := hn),
    axialCoord_cylInvFunExt (hn := hn), hinv, toFunExt_eq_on A m hz, hy,
    cylCoordInsert_cylCrossProj_axialCoord hn]

/-- On points whose cross-section lies in the closed `13 / 16`-Fermi box, `cylInvFunExt A m` is a
left inverse to `cylToFunExt A m`. -/
theorem cylInvFunExt_cylToFunExt_eq {hn : 0 < n} {hd : 0 < n - 1}
    (A : FermiAtlas hd Ω) (m : Fin A.numCharts) {w : EuclideanSpace ℝ (Fin n)}
    (hw : cylCrossProj w ∈
      closedFermiBox (13 * (A.chart m).r₀ / 16) (13 * (A.chart m).ρ₀ / 16)) :
    cylInvFunExt A m (cylToFunExt A m w) = w := by
  have hzf : cylCrossProj w ∈ fermiBox (A.chart m).r₀ (A.chart m).ρ₀ :=
    closedFermiBox_subset_fermiBox (by linarith [(A.chart m).r₀_pos])
      (by linarith [(A.chart m).ρ₀_pos]) hw
  rw [cylInvFunExt, liftCrossMap_apply, cylCrossProj_cylToFunExt (hn := hn),
    axialCoord_cylToFunExt (hn := hn), toFunExt_eq_on A m hw,
    invFunExt_eq_on A m ⟨cylCrossProj w, hw, rfl⟩, (A.chart m).left_inv _ hzf,
    cylCoordInsert_cylCrossProj_axialCoord hn]

private lemma exists_mulCompParabolicC2L (hn : 0 < n) {α : ℝ≥0} (hα : α ≤ 1)
    {φ : EuclideanSpace ℝ (Fin (n - 1)) → ℝ}
    {g : EuclideanSpace ℝ (Fin (n - 1)) → EuclideanSpace ℝ (Fin (n - 1))}
    (hφ : ContDiff ℝ ∞ φ) (hφ_supp : HasCompactSupport φ)
    (hg : ContDiff ℝ ∞ g) (hg_supp : HasCompactSupport g) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {a b : ℝ} (hab : a < b),
      ∃ T : ParabolicC2HolderSpace α (EuclideanSpace ℝ (Fin n)) ℝ hab →L[ℝ]
            ParabolicC2HolderSpace α (EuclideanSpace ℝ (Fin n)) ℝ hab,
        ‖T‖ ≤ C ∧
        ∀ v p, T v p =
          φ (cylCrossProj (p : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n))).space) *
            v (slabSpatialMap (liftCrossMap g) p) := by
  obtain ⟨L₀, M₁, L₁, M₂, L₂, hLip⟩ :=
    exists_isBoundedC2Lip_liftCrossMap hn hg hg_supp
  have hLip' := isBoundedC2Lip_iff.mp hLip
  set C_comp : ℝ := compSmoothBound α L₀ M₁ L₁ M₂ L₂
  set C_φ : ℝ := ‖ckHolder2OfCrossSupport hn hα hφ hφ_supp‖
  have hC_comp_nn : 0 ≤ C_comp :=
    compSmoothBound_nonneg α L₀ hLip'.2.2.1 L₁ hLip'.2.2.2.2.2.1 L₂
  refine ⟨1200 * C_φ * C_comp, by positivity, fun {a b} hab ↦ ?_⟩
  let S : ParabolicC2HolderSpace α (EuclideanSpace ℝ (Fin n)) ℝ hab →L[ℝ]
      ParabolicC2HolderSpace α (EuclideanSpace ℝ (Fin n)) ℝ hab :=
    compSmoothSpatialParabolicC2 hα hLip
  let Mφ : ParabolicC2HolderSpace α (EuclideanSpace ℝ (Fin n)) ℝ hab →L[ℝ]
      ParabolicC2HolderSpace α (EuclideanSpace ℝ (Fin n)) ℝ hab :=
    (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ).compParabolicC2Holder₂ hα
      (parabolicC2OfCrossSupport hn hα hab hφ hφ_supp)
  refine ⟨Mφ.comp S, ?_, fun v p ↦ ?_⟩
  · have hMφ : ‖Mφ‖ ≤ 1200 * C_φ := by
      have hB : ‖(ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ).compParabolicC2Holder₂
          (E := EuclideanSpace ℝ (Fin n)) (hab := hab) hα‖ ≤
          1200 * ‖(ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ)‖ :=
        ContinuousLinearMap.norm_compParabolicC2Holder₂_le _ hα
      have hmul : ‖(ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ)‖ ≤ 1 :=
        ContinuousLinearMap.opNorm_le_bound₂ _ zero_le_one fun x y ↦ by simp
      have hφ_le := norm_parabolicC2OfCrossSupport_le hn hα hab hφ hφ_supp
      have hstep : ‖Mφ‖ ≤
          ‖(ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ).compParabolicC2Holder₂
            (E := EuclideanSpace ℝ (Fin n)) (hab := hab) hα‖ *
          ‖parabolicC2OfCrossSupport hn hα hab hφ hφ_supp‖ :=
        ((ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ).compParabolicC2Holder₂
          (E := EuclideanSpace ℝ (Fin n)) (hab := hab) hα).le_opNorm _
      exact hstep.trans
        (mul_le_mul (hB.trans (by linarith)) hφ_le (norm_nonneg _) (by positivity))
    have hS : ‖S‖ ≤ C_comp := norm_compSmoothSpatialParabolicC2_le hα hLip
    exact (ContinuousLinearMap.opNorm_comp_le Mφ S).trans
      (mul_le_mul hMφ hS (norm_nonneg S) (by positivity))
  · simp [Mφ, S]

/-- Localized pushforward of a chart function `v` to physical space via cutoff `φ` and
`cylInvFunExt A m`, on `ParabolicC2HolderSpace` with slab-independent operator norm. -/
theorem exists_pushChartParabolicC2L (hn : 2 ≤ n) {α : ℝ≥0} (hα : α ≤ 1)
    {hd : 0 < n - 1} (A : FermiAtlas hd Ω) (m : Fin A.numCharts)
    {φ : EuclideanSpace ℝ (Fin (n - 1)) → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hsupp : HasCompactSupport φ) :
    ∃ C_push : ℝ, 0 ≤ C_push ∧ ∀ {a b : ℝ} (hab : a < b),
      ∃ T : ParabolicC2HolderSpace α (EuclideanSpace ℝ (Fin n)) ℝ hab →L[ℝ]
            ParabolicC2HolderSpace α (EuclideanSpace ℝ (Fin n)) ℝ hab,
        ‖T‖ ≤ C_push ∧
        ∀ v p, T v p =
          φ (cylCrossProj (p : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n))).space) *
            v (slabSpatialMap (cylInvFunExt A m) p) :=
  exists_mulCompParabolicC2L (by omega) hα hφ hsupp (contDiff_invFunExt A m)
    (hasCompactSupport_invFunExt A m)

/-- Localized pullback of a physical-space function `u` into chart `m` coordinates via cutoff
`pullCutoff A m φ` and `cylToFunExt A m`, with slab-independent norm. -/
theorem exists_pullChartParabolicC2L (hn : 2 ≤ n) {α : ℝ≥0} (hα : α ≤ 1)
    {hd : 0 < n - 1} (A : FermiAtlas hd Ω) (m : Fin A.numCharts)
    {φ : EuclideanSpace ℝ (Fin (n - 1)) → ℝ}
    (hφ : ContDiff ℝ ∞ φ)
    (hsupp : tsupport φ ⊆ (A.chart m).toFun ''
      closedFermiBox (3 * (A.chart m).r₀ / 4) (3 * (A.chart m).ρ₀ / 4)) :
    ∃ C_pull : ℝ, 0 ≤ C_pull ∧ ∀ {a b : ℝ} (hab : a < b),
      ∃ T : ParabolicC2HolderSpace α (EuclideanSpace ℝ (Fin n)) ℝ hab →L[ℝ]
            ParabolicC2HolderSpace α (EuclideanSpace ℝ (Fin n)) ℝ hab,
        ‖T‖ ≤ C_pull ∧
        ∀ u p, T u p =
          pullCutoff A m φ
              (cylCrossProj (p : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n))).space) *
            u (slabSpatialMap (cylToFunExt A m) p) :=
  exists_mulCompParabolicC2L (by omega) hα (contDiff_pullCutoff A m hφ hsupp)
    (hasCompactSupport_pullCutoff A m hsupp) (contDiff_toFunExt A m)
    (hasCompactSupport_toFunExt A m)

/-- For `x ∈ closure (cylDomain Ω)` with `cylCrossProj x ∈ tsupport (A.chi m)`, the chart
inverse `cylInvFunExt A m x` has nonnegative normal coordinate `w₁`, `cylCrossProj x` lies in
the `3 / 4`-Fermi box image, and `cylToFunExt A m (cylInvFunExt A m x) = x`. -/
theorem cylInvFunExt_nonneg_of_mem_tsupport_chi (hn : 2 ≤ n) {hd : 0 < n - 1}
    (A : FermiAtlas hd Ω) (m : Fin A.numCharts)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ closure (cylDomain Ω))
    (hchi : cylCrossProj x ∈ tsupport (A.chi m)) :
    0 ≤ (cylInvFunExt A m x) ⟨1, by omega⟩ ∧
    cylCrossProj x ∈ (A.chart m).toFun ''
      closedFermiBox (3 * (A.chart m).r₀ / 4) (3 * (A.chart m).ρ₀ / 4) ∧
    cylToFunExt A m (cylInvFunExt A m x) = x := by
  have hn0 : 0 < n := by omega
  rcases A.tsupport_chi_subset m hchi with ⟨z, hz, hy⟩
  have hz34 : z ∈ closedFermiBox (3 * (A.chart m).r₀ / 4) (3 * (A.chart m).ρ₀ / 4) :=
    mem_closedFermiBox_iff.mpr
      ⟨(mem_closedFermiBox_iff.mp hz).1.trans (by linarith [(A.chart m).r₀_pos]),
       (mem_closedFermiBox_iff.mp hz).2.trans (by linarith [(A.chart m).ρ₀_pos])⟩
  obtain ⟨hz13, hzf, hinv_z⟩ := mem_box13_and_invFunExt_eq A m hz34 hy
  have hx_cl : cylCrossProj x ∈ closure Ω := by rwa [closure_cylDomain hn0] at hx
  have hz_nn : 0 ≤ axialCoord z := by
    rw [← (A.chart m).mem_closure_iff z hzf, hy]; exact hx_cl
  have hw_nn : 0 ≤ (cylInvFunExt A m x) ⟨1, by omega⟩ := by
    rw [coord_one_eq_axialCoord_cylCrossProj hn, cylCrossProj_cylInvFunExt (hn := hn0), hinv_z]
    exact hz_nn
  exact ⟨hw_nn, ⟨z, hz34, hy⟩, cylToFunExt_cylInvFunExt_eq (hn := hn0) A m ⟨z, hz13, hy⟩⟩

/-- Pointwise identity on `closure (cylDomain Ω)`: pushing `A.chi m` over the even reflection of
the `A.psi m`-pullback of `u` recovers `A.chi m (cylCrossProj x) * u x`. -/
theorem push_evenReflect_pull_eq_chi_mul (hn : 2 ≤ n) {hd : 0 < n - 1}
    (A : FermiAtlas hd Ω) (m : Fin A.numCharts)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ closure (cylDomain Ω)) :
    A.chi m (cylCrossProj x) *
      (pullCutoff A m (A.psi m) (cylCrossProj (absNormal hn (cylInvFunExt A m x))) *
        u (cylToFunExt A m (absNormal hn (cylInvFunExt A m x)))) =
      A.chi m (cylCrossProj x) * u x := by
  classical
  have hn0 : 0 < n := by omega
  by_cases hchi : cylCrossProj x ∈ tsupport (A.chi m)
  · have hsub := A.tsupport_chi_subset m hchi
    rcases hsub with ⟨z, hz, hy⟩
    have hz34 : z ∈ closedFermiBox (3 * (A.chart m).r₀ / 4) (3 * (A.chart m).ρ₀ / 4) :=
      mem_closedFermiBox_iff.mpr
        ⟨(mem_closedFermiBox_iff.mp hz).1.trans (by linarith [(A.chart m).r₀_pos]),
         (mem_closedFermiBox_iff.mp hz).2.trans (by linarith [(A.chart m).ρ₀_pos])⟩
    obtain ⟨hz13, hzf, hinv_z⟩ := mem_box13_and_invFunExt_eq A m hz34 hy
    have hx_cl : cylCrossProj x ∈ closure Ω := by
      rwa [closure_cylDomain hn0] at hx
    have hz_nn : 0 ≤ axialCoord z := by
      rw [← (A.chart m).mem_closure_iff z hzf, hy]; exact hx_cl
    have hw_nn : 0 ≤ (cylInvFunExt A m x) ⟨1, by omega⟩ := by
      rw [coord_one_eq_axialCoord_cylCrossProj hn, cylCrossProj_cylInvFunExt (hn := hn0), hinv_z]
      exact hz_nn
    rw [absNormal_eq_self_of_nonneg hn hw_nn,
      cylToFunExt_cylInvFunExt_eq (hn := hn0) A m ⟨z, hz13, hy⟩,
      cylInvFunExt, cylCrossProj_liftCrossMap hn0, hinv_z]
    simp only [pullCutoff, hzf, ↓reduceIte, hy, A.psi_eq_one_on_tsupport_chi m hchi, one_mul]
  · have h0 : A.chi m (cylCrossProj x) = 0 := image_eq_zero_of_notMem_tsupport hchi
    simp [h0]

end ChartExtensions

/-! ### Lifted cylindrical metric, Laplacian chain rule, and lateral Neumann transfer -/

section MetricLaplacianNeumann

variable {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin (n - 1)))}

/-- Globally uniformly elliptic, symmetric, even-in-`w₁`, globally Lipschitz lifted cylindrical
metric associated to boundary chart `m` of `A`. -/
def cylMetricExt {hd : 0 < n - 1} (A : FermiAtlas hd Ω) (m : Fin A.numCharts)
    (i j : Fin n) (w : EuclideanSpace ℝ (Fin n)) : ℝ :=
  if hi : i.1 = 0 then
    if j.1 = 0 then 1 else 0
  else
    if hj : j.1 = 0 then 0
    else A.metricExt m ⟨i.1 - 1, by omega⟩ ⟨j.1 - 1, by omega⟩ (cylCrossProj w)

/-- The lifted cylindrical metric `cylMetricExt A m` is symmetric in its coordinate indices. -/
theorem cylMetricExt_symm {hd : 0 < n - 1} (A : FermiAtlas hd Ω) (m : Fin A.numCharts)
    (i j : Fin n) (w : EuclideanSpace ℝ (Fin n)) :
    cylMetricExt A m i j w = cylMetricExt A m j i w := by
  unfold cylMetricExt
  by_cases hi : i.1 = 0 <;> by_cases hj : j.1 = 0
  · simp [hi, hj]
  · simp [hi, hj]
  · simp [hi, hj]
  · simp only [hi, hj, ↓reduceDIte]
    exact A.metricExt_symm m _ _ _

/-- The lifted cylindrical metric `cylMetricExt A m` is even under normal reflection
`reflectNormalLIE hn`. -/
theorem cylMetricExt_even (hn : 2 ≤ n) {hd : 0 < n - 1} (A : FermiAtlas hd Ω)
    (m : Fin A.numCharts) (i j : Fin n) (w : EuclideanSpace ℝ (Fin n)) :
    cylMetricExt A m i j (reflectNormalLIE hn w) = cylMetricExt A m i j w := by
  unfold cylMetricExt
  by_cases hi : i.1 = 0
  · simp [hi]
  · by_cases hj : j.1 = 0
    · simp [hi, hj]
    · simp only [hi, hj, ↓reduceDIte, cylCrossProj_reflectNormalLIE hn]
      exact A.metricExt_even m _ _ _

/-- The lifted cylindrical metric `cylMetricExt A m` is block-diagonal in the normal coordinate `1`,
with entry `1` on the diagonal and `0` off-diagonal. -/
theorem cylMetricExt_block_diag_normal (hn : 2 ≤ n) {hd : 0 < n - 1} (A : FermiAtlas hd Ω)
    (m : Fin A.numCharts) (j : Fin n) (w : EuclideanSpace ℝ (Fin n)) :
    cylMetricExt A m ⟨1, by omega⟩ j w = if j = ⟨1, by omega⟩ then 1 else 0 := by
  unfold cylMetricExt
  simp only [Nat.one_ne_zero, ↓reduceDIte]
  by_cases hj : j.1 = 0
  · have hne : j ≠ ⟨1, by omega⟩ := fun h ↦ by simp [h] at hj
    simp [hj, hne]
  · simp only [hj, ↓reduceDIte]
    have hbd := A.metricExt_block_diag m ⟨j.1 - 1, by omega⟩ (cylCrossProj w)
    have hsub : (⟨1 - 1, by omega⟩ : Fin (n - 1)) = ⟨0, hd⟩ := rfl
    rw [hsub, hbd]
    by_cases hj1 : j = ⟨1, by omega⟩
    · subst hj1; simp
    · have hne : (⟨j.1 - 1, by omega⟩ : Fin (n - 1)) ≠ ⟨0, hd⟩ := by
        intro h
        apply hj1
        ext
        have h1 : j.1 - 1 = 0 := congrArg Fin.val h
        dsimp only
        omega
      simp [hj1, hne]

private lemma sum_fin_split (hn : 0 < n) (f : Fin n → ℝ) :
    ∑ i : Fin n, f i = f ⟨0, hn⟩ + ∑ k : Fin (n - 1), f ⟨k.1 + 1, by omega⟩ := by
  cases n with
  | zero => exact (Nat.lt_irrefl 0 hn).elim
  | succ m =>
    rw [Fin.sum_univ_succ]
    rfl

private lemma cylMetricExt_quadForm_eq (hn : 2 ≤ n) {hd : 0 < n - 1} (A : FermiAtlas hd Ω)
    (m : Fin A.numCharts) (w ξ : EuclideanSpace ℝ (Fin n)) :
    ∑ i : Fin n, ∑ j : Fin n, cylMetricExt A m i j w * ξ i * ξ j =
      (axialCoord ξ) ^ 2 +
        ∑ k : Fin (n - 1), ∑ l : Fin (n - 1),
          A.metricExt m k l (cylCrossProj w) * (cylCrossProj ξ) k * (cylCrossProj ξ) l := by
  have hn0 : 0 < n := by omega
  rw [sum_fin_split hn0]
  have h0 : ∑ j : Fin n, cylMetricExt A m ⟨0, hn0⟩ j w * ξ ⟨0, hn0⟩ * ξ j =
      (axialCoord ξ) ^ 2 := by
    rw [sum_fin_split hn0]
    have hrest : ∑ l : Fin (n - 1),
        cylMetricExt A m ⟨0, hn0⟩ ⟨l.1 + 1, by omega⟩ w * ξ ⟨0, hn0⟩ *
          ξ ⟨l.1 + 1, by omega⟩ = 0 :=
      Finset.sum_eq_zero fun l _ ↦ by simp [cylMetricExt]
    rw [hrest, add_zero, axialCoord_def]
    simp [cylMetricExt, hn0, sq]
  have hcross : ∑ k : Fin (n - 1), ∑ j : Fin n,
      cylMetricExt A m ⟨k.1 + 1, by omega⟩ j w * ξ ⟨k.1 + 1, by omega⟩ * ξ j =
      ∑ k : Fin (n - 1), ∑ l : Fin (n - 1),
        A.metricExt m k l (cylCrossProj w) * (cylCrossProj ξ) k * (cylCrossProj ξ) l := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [sum_fin_split hn0]
    have hfst : cylMetricExt A m ⟨k.1 + 1, by omega⟩ ⟨0, hn0⟩ w *
        ξ ⟨k.1 + 1, by omega⟩ * ξ ⟨0, hn0⟩ = 0 := by simp [cylMetricExt]
    rw [hfst, zero_add]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    simp [cylMetricExt, cylCrossProj_def, hn0]
  rw [h0, hcross]

/-- Uniform lower ellipticity bound `(1 / 2) * ‖ξ‖²` for the quadratic form of
`cylMetricExt A m`. -/
theorem cylMetricExt_elliptic (hn : 2 ≤ n) {hd : 0 < n - 1} (A : FermiAtlas hd Ω)
    (m : Fin A.numCharts) (w ξ : EuclideanSpace ℝ (Fin n)) :
    (1 / 2 : ℝ) * ‖ξ‖ ^ 2 ≤
      ∑ i : Fin n, ∑ j : Fin n, cylMetricExt A m i j w * ξ i * ξ j := by
  have hn0 : 0 < n := by omega
  rw [cylMetricExt_quadForm_eq hn]
  have hnorm : ‖ξ‖ ^ 2 = ‖cylCrossProj ξ‖ ^ 2 + (axialCoord ξ) ^ 2 := by
    conv_lhs => rw [← cylCoordInsert_cylCrossProj_axialCoord hn0 ξ]
    exact norm_cylCoordInsert_sq hn0 (cylCrossProj ξ) (axialCoord ξ)
  have hell := A.metricExt_elliptic m (cylCrossProj w) (cylCrossProj ξ)
  nlinarith [sq_nonneg (axialCoord ξ)]

/-- Uniform upper bound `3 * ‖ξ‖²` for the quadratic form of `cylMetricExt A m`. -/
theorem cylMetricExt_upper (hn : 2 ≤ n) {hd : 0 < n - 1} (A : FermiAtlas hd Ω)
    (m : Fin A.numCharts) (w ξ : EuclideanSpace ℝ (Fin n)) :
    ∑ i : Fin n, ∑ j : Fin n, cylMetricExt A m i j w * ξ i * ξ j ≤ 3 * ‖ξ‖ ^ 2 := by
  have hn0 : 0 < n := by omega
  rw [cylMetricExt_quadForm_eq hn]
  have hnorm : ‖ξ‖ ^ 2 = ‖cylCrossProj ξ‖ ^ 2 + (axialCoord ξ) ^ 2 := by
    conv_lhs => rw [← cylCoordInsert_cylCrossProj_axialCoord hn0 ξ]
    exact norm_cylCoordInsert_sq hn0 (cylCrossProj ξ) (axialCoord ξ)
  have hup := A.metricExt_upper m (cylCrossProj w) (cylCrossProj ξ)
  nlinarith [sq_nonneg (axialCoord ξ)]

/-- Lifted cylindrical metric as slab-independent `(1/2, 3)`-uniformly parabolic `HolderSpace`
coefficients on every closed slab `[a, b]`. -/
theorem exists_cylMetricHolder (hn : 2 ≤ n) {α : ℝ≥0} (hα : α ≤ 1)
    {hd : 0 < n - 1} (A : FermiAtlas hd Ω) :
    ∃ K_A : ℝ, 0 ≤ K_A ∧ ∀ {a b : ℝ} (m : Fin A.numCharts),
      ∃ a_m : Fin n → Fin n → HolderSpace α (slab (E := EuclideanSpace ℝ (Fin n)) a b) ℝ,
        (∀ i j p, a_m i j p = cylMetricExt A m i j (p : ParabolicSpaceTime _).space) ∧
        IsUniformlyParabolic a_m (1 / 2) 3 ∧
        (∀ i j, ‖a_m i j‖ ≤ K_A) := by
  have hn0 : 0 < n := by omega
  obtain ⟨L, hL⟩ := A.metricExt_lipschitz
  obtain ⟨B, hB_nn, hB⟩ := A.metricExt_bounded
  set M : ℝ := max 1 B
  have hM_nn : 0 ≤ M := le_trans zero_le_one (le_max_left 1 B)
  refine ⟨M + max (L : ℝ) (2 * M), by positivity, fun {a b} m ↦ ?_⟩
  have hbdd : ∀ i j w, ‖cylMetricExt A m i j w‖ ≤ M := fun i j w ↦ by
    unfold cylMetricExt
    by_cases hi : i.1 = 0
    · by_cases hj : j.1 = 0
      · simp [hi, hj, M]
      · simp [hi, hj, hM_nn]
    · by_cases hj : j.1 = 0
      · simp [hi, hj, hM_nn]
      · simp only [hi, hj, ↓reduceDIte, Real.norm_eq_abs]
        exact (hB m _ _ _).trans (le_max_right 1 B)
  have hlip : ∀ i j, LipschitzWith L (cylMetricExt A m i j) := fun i j ↦ by
    refine LipschitzWith.of_dist_le_mul fun w₁ w₂ ↦ ?_
    unfold cylMetricExt
    by_cases hi : i.1 = 0
    · by_cases hj : j.1 = 0 <;> simp [hi, hj, mul_nonneg L.coe_nonneg dist_nonneg]
    · by_cases hj : j.1 = 0
      · simp [hi, hj, mul_nonneg L.coe_nonneg dist_nonneg]
      · simp only [hi, hj, ↓reduceDIte]
        exact ((hL m _ _).dist_le_mul _ _).trans
          (mul_le_mul_of_nonneg_left
            (by simpa using (lipschitzWith_cylCrossProj hn0).dist_le_mul w₁ w₂) L.coe_nonneg)
  let a_m : Fin n → Fin n → HolderSpace α (slab (E := EuclideanSpace ℝ (Fin n)) a b) ℝ :=
    fun i j ↦ slabHolderOfBoundedLip hα hM_nn (hbdd i j) (hlip i j)
  refine ⟨a_m, fun i j p ↦ slabHolderOfBoundedLip_apply hα hM_nn (hbdd i j) (hlip i j) p,
    ?_, fun i j ↦ norm_slabHolderOfBoundedLip_le hα hM_nn (hbdd i j) (hlip i j)⟩
  rw [isUniformlyParabolic_iff]
  refine ⟨by norm_num, fun p ξ ↦ ?_⟩
  have hq : (Matrix.of fun i j ↦ a_m i j p).toQuadraticForm' ξ =
      ∑ i : Fin n, ∑ j : Fin n, cylMetricExt A m i j (p : ParabolicSpaceTime _).space *
        ξ i * ξ j := by
    simp only [Matrix.toQuadraticForm'_apply, Matrix.mulVec, dotProduct, Finset.mul_sum, a_m,
      Matrix.of_apply, slabHolderOfBoundedLip_apply]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hq]
  exact ⟨cylMetricExt_elliptic hn A m _ ξ, cylMetricExt_upper hn A m _ ξ⟩

/-- General second-order Laplacian chain rule for `v ∘ Φ` on `ℝⁿ`. -/
theorem laplacian_comp_smooth {v : EuclideanSpace ℝ (Fin n) → ℝ}
    {Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x : EuclideanSpace ℝ (Fin n)}
    (hv : ContDiffAt ℝ 2 v (Φ x)) (hΦ : ContDiffAt ℝ 2 Φ x) :
    Δ (v ∘ Φ) x =
      ∑ i : Fin n, ∑ j : Fin n,
        inner ℝ (gradient (fun y ↦ Φ y i) x) (gradient (fun y ↦ Φ y j) x) *
          fderiv ℝ (fderiv ℝ v) (Φ x) (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) +
      ∑ i : Fin n,
        Δ (fun y ↦ Φ y i) x * fderiv ℝ v (Φ x) (EuclideanSpace.single i 1) := by
  let e : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)) :=
    EuclideanSpace.basisFun (Fin n) ℝ
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis (v ∘ Φ) e]
  dsimp only
  have hcomp_d2 : ∀ k : Fin n,
      iteratedFDeriv ℝ 2 (v ∘ Φ) x ![e k, e k] =
        fderiv ℝ (fderiv ℝ v) (Φ x) (fderiv ℝ Φ x (e k)) (fderiv ℝ Φ x (e k)) +
        fderiv ℝ v (Φ x) (fderiv ℝ (fderiv ℝ Φ) x (e k) (e k)) := fun k ↦ by
    have hfd_comp : ∀ᶠ y in 𝓝 x,
        fderiv ℝ (v ∘ Φ) y = (fderiv ℝ v (Φ y)).comp (fderiv ℝ Φ y) := by
      have hv_ev : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ v (Φ y) :=
        hΦ.continuousAt.eventually
          (hv.eventually (by decide) |>.mono fun z hz ↦ hz.differentiableAt (by decide))
      have hΦ_ev : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ Φ y :=
        (hΦ.eventually (by decide)).mono fun y hy ↦ hy.differentiableAt (by decide)
      filter_upwards [hv_ev, hΦ_ev] with y hvy hΦy
      exact fderiv_comp y hvy hΦy
    have hdv_d : HasFDerivAt (fun y ↦ fderiv ℝ v (Φ y))
        ((fderiv ℝ (fderiv ℝ v) (Φ x)).comp (fderiv ℝ Φ x)) x :=
      ((hv.fderiv_right (m := 1) (by decide)).differentiableAt one_ne_zero).hasFDerivAt.comp x
        (hΦ.differentiableAt (by decide)).hasFDerivAt
    have hdΦ_d : HasFDerivAt (fderiv ℝ Φ) (fderiv ℝ (fderiv ℝ Φ) x) x :=
      ((hΦ.fderiv_right (m := 1) (by decide)).differentiableAt one_ne_zero).hasFDerivAt
    have hbil := (ContinuousLinearMap.compL ℝ _ _ _).hasFDerivAt_of_bilinear hdv_d hdΦ_d
    have h2 : HasFDerivAt (fderiv ℝ (v ∘ Φ)) _ x := hbil.congr_of_eventuallyEq hfd_comp
    rw [show iteratedFDeriv ℝ 2 (v ∘ Φ) x ![e k, e k] =
        fderiv ℝ (fderiv ℝ (v ∘ Φ)) x (e k) (e k) by
      simpa using _root_.iteratedFDeriv_two_apply (v ∘ Φ) x ![e k, e k]]
    rw [h2.fderiv]
    simp only [ContinuousLinearMap.precompR_apply, ContinuousLinearMap.compL_apply,
      _root_.add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.precompL_apply]
    exact add_comm _ _
  have hexpand_vec : ∀ u : EuclideanSpace ℝ (Fin n),
      u = ∑ i : Fin n, u i • EuclideanSpace.single i (1 : ℝ) := fun u ↦ by
    simpa [e, EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply] using
      (e.sum_repr u).symm
  have hproj_fd : ∀ (i k : Fin n),
      (fderiv ℝ Φ x (e k)) i = inner ℝ (gradient (fun y ↦ Φ y i) x) (e k) := fun i k ↦ by
    have heq : (fun y ↦ Φ y i) = (EuclideanSpace.proj i) ∘ Φ := by ext y; rfl
    have hpi : HasFDerivAt ((EuclideanSpace.proj i) ∘ Φ)
        ((EuclideanSpace.proj i).comp (fderiv ℝ Φ x)) x :=
      (EuclideanSpace.proj i).hasFDerivAt.comp x (hΦ.differentiableAt (by decide)).hasFDerivAt
    rw [heq, inner_gradient_left, hpi.fderiv]
    rfl
  have hproj_d2 : ∀ i : Fin n,
      ∑ k : Fin n, (fderiv ℝ (fderiv ℝ Φ) x (e k) (e k)) i =
        Δ (fun y ↦ Φ y i) x := fun i ↦ by
    have heq : (fun y ↦ Φ y i) = (EuclideanSpace.proj i) ∘ Φ := by ext y; rfl
    rw [heq,
      InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis ((EuclideanSpace.proj i) ∘ Φ)
        e]
    dsimp only
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hΦ_ev : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ Φ y :=
      (hΦ.eventually (by decide)).mono fun y hy ↦ hy.differentiableAt (by decide)
    have hfd_i : fderiv ℝ ((EuclideanSpace.proj i) ∘ Φ) =ᶠ[𝓝 x]
        ((ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)) ℝ
          (EuclideanSpace.proj i)) ∘ fderiv ℝ Φ) := by
      filter_upwards [hΦ_ev] with y hΦy
      exact ((EuclideanSpace.proj i).hasFDerivAt.comp y hΦy.hasFDerivAt).fderiv
    have hd2_i : HasFDerivAt (fderiv ℝ ((EuclideanSpace.proj i) ∘ Φ))
        ((ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)) ℝ
          (EuclideanSpace.proj i)).comp (fderiv ℝ (fderiv ℝ Φ) x)) x :=
      ((ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)) ℝ
        (EuclideanSpace.proj i)).hasFDerivAt.comp x
        ((hΦ.fderiv_right (m := 1) (by decide)).differentiableAt
          one_ne_zero).hasFDerivAt).congr_of_eventuallyEq hfd_i
    rw [show iteratedFDeriv ℝ 2 ((EuclideanSpace.proj i) ∘ Φ) x ![e k, e k] =
        fderiv ℝ (fderiv ℝ ((EuclideanSpace.proj i) ∘ Φ)) x (e k) (e k) by
      simpa using _root_.iteratedFDeriv_two_apply ((EuclideanSpace.proj i) ∘ Φ) x ![e k, e k]]
    rw [hd2_i.fderiv]
    rfl
  simp_rw [hcomp_d2, Finset.sum_add_distrib]
  congr 1
  · have hterm : ∀ k : Fin n,
        fderiv ℝ (fderiv ℝ v) (Φ x) (fderiv ℝ Φ x (e k)) (fderiv ℝ Φ x (e k)) =
          ∑ i : Fin n, ∑ j : Fin n,
            (inner ℝ (gradient (fun y ↦ Φ y i) x) (e k) *
              inner ℝ (gradient (fun y ↦ Φ y j) x) (e k)) *
              fderiv ℝ (fderiv ℝ v) (Φ x) (EuclideanSpace.single i 1)
                (EuclideanSpace.single j 1) := fun k ↦ by
      conv_lhs =>
        rw [hexpand_vec (fderiv ℝ Φ x (e k))]
      simp only [map_sum, map_smul, FunLike.coe_sum, FunLike.coe_smul,
        Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hproj_fd]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hv.isSymmSndFDerivAt (by simp) (EuclideanSpace.single j 1) (EuclideanSpace.single i 1)]
      ring
    simp_rw [hterm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Finset.sum_mul]
    congr 1
    simpa [real_inner_comm] using
      (e.sum_inner_mul_inner (gradient (fun y ↦ Φ y i) x) (gradient (fun y ↦ Φ y j) x))
  · have hterm2 : ∀ k : Fin n,
        fderiv ℝ v (Φ x) (fderiv ℝ (fderiv ℝ Φ) x (e k) (e k)) =
          ∑ i : Fin n, (fderiv ℝ (fderiv ℝ Φ) x (e k) (e k)) i *
            fderiv ℝ v (Φ x) (EuclideanSpace.single i 1) := fun k ↦ by
      conv_lhs => rw [hexpand_vec (fderiv ℝ (fderiv ℝ Φ) x (e k) (e k))]
      simp only [map_sum, map_smul, smul_eq_mul]
    simp_rw [hterm2]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_mul, hproj_d2 i]

/-- Smooth compactly supported cross-sectional coordinate Laplacian drift of `invFunExt A m`. -/
def cylChartDrift {hd : 0 < n - 1} (A : FermiAtlas hd Ω) (m : Fin A.numCharts)
    (i : Fin n) (y : EuclideanSpace ℝ (Fin (n - 1))) : ℝ :=
  if hi : i.1 = 0 then 0 else Δ (fun z ↦ invFunExt A m z ⟨i.1 - 1, by omega⟩) y

/-- Each coordinate `cylChartDrift A m i` of the chart Laplacian drift is globally smooth. -/
theorem contDiff_cylChartDrift {hd : 0 < n - 1} (A : FermiAtlas hd Ω) (m : Fin A.numCharts)
    (i : Fin n) : ContDiff ℝ ∞ (cylChartDrift A m i) := by
  unfold cylChartDrift
  split_ifs with hi
  · exact contDiff_const
  · let e := EuclideanSpace.basisFun (Fin (n - 1)) ℝ
    have heq : (fun y ↦ Δ (fun z ↦ invFunExt A m z ⟨i.1 - 1, by omega⟩) y) =
        fun y ↦ ∑ k : Fin (n - 1),
          iteratedFDeriv ℝ 2
            (fun z ↦ invFunExt A m z ⟨i.1 - 1, by omega⟩) y ![e k, e k] := by
      ext y
      exact congrFun
        (InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis
          (fun z ↦ invFunExt A m z ⟨i.1 - 1, by omega⟩) e) y
    rw [heq]
    refine ContDiff.sum fun k _ ↦ ?_
    have hcomp : ContDiff ℝ ∞ (fun z ↦ invFunExt A m z ⟨i.1 - 1, by omega⟩) := by
      have h : (fun z ↦ invFunExt A m z ⟨i.1 - 1, by omega⟩) =
          (EuclideanSpace.proj ⟨i.1 - 1, by omega⟩) ∘ invFunExt A m := by ext z; rfl
      rw [h]
      exact (EuclideanSpace.proj ⟨i.1 - 1, by omega⟩).contDiff.comp (contDiff_invFunExt A m)
    exact (ContinuousMultilinearMap.apply ℝ
      (fun _ : Fin 2 ↦ EuclideanSpace ℝ (Fin (n - 1))) ℝ
      ![e k, e k]).contDiff.comp (hcomp.iteratedFDeriv_right (by simp))

/-- Each coordinate `cylChartDrift A m i` of the chart Laplacian drift has compact support. -/
theorem hasCompactSupport_cylChartDrift {hd : 0 < n - 1} (A : FermiAtlas hd Ω)
    (m : Fin A.numCharts) (i : Fin n) : HasCompactSupport (cylChartDrift A m i) := by
  unfold cylChartDrift
  split_ifs with hi
  · exact HasCompactSupport.zero
  · have hK := isCompact_toFun_closedFermiBox_7_8 A m
    refine HasCompactSupport.of_support_subset_isCompact hK fun y hy ↦ ?_
    by_contra hnot
    have hev : (fun z ↦ invFunExt A m z ⟨i.1 - 1, by omega⟩) =ᶠ[𝓝 y] fun _ ↦ (0 : ℝ) := by
      filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hnot] with z hz
      simp [invFunExt_eq_zero_of_not_mem A m hz]
    have hΔ0 : Δ (fun z ↦ invFunExt A m z ⟨i.1 - 1, by omega⟩) y = 0 := by
      let e := EuclideanSpace.basisFun (Fin (n - 1)) ℝ
      rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis
        (fun z ↦ invFunExt A m z ⟨i.1 - 1, by omega⟩) e]
      dsimp only
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      rw [(hev.iteratedFDeriv ℝ 2).eq_of_nhds, iteratedFDeriv_const_of_ne (by decide : (2 : ℕ) ≠ 0)]
      simp
    exact hy hΔ0

/-- Exact Fermi-chart Laplacian chain rule on `closure (cylDomain Ω)` over the `3 / 4`-Fermi box
image: principal matrix is `cylMetricExt A m` and first-order drift is `cylChartDrift A m`. -/
theorem laplacian_comp_cylInvFunExt (hn : 2 ≤ n) {hd : 0 < n - 1}
    (A : FermiAtlas hd Ω) (m : Fin A.numCharts)
    {v : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hx_cl : x ∈ closure (cylDomain Ω))
    (hx_box : cylCrossProj x ∈ (A.chart m).toFun ''
      closedFermiBox (3 * (A.chart m).r₀ / 4) (3 * (A.chart m).ρ₀ / 4))
    (hv : ContDiffAt ℝ 2 v (cylInvFunExt A m x)) :
    Δ (v ∘ cylInvFunExt A m) x =
      ∑ i : Fin n, ∑ j : Fin n,
        cylMetricExt A m i j (cylInvFunExt A m x) *
          fderiv ℝ (fderiv ℝ v) (cylInvFunExt A m x)
            (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) +
      ∑ i : Fin n,
        cylChartDrift A m i (cylCrossProj x) *
          fderiv ℝ v (cylInvFunExt A m x) (EuclideanSpace.single i 1) := by
  have hn0 : 0 < n := by omega
  have hΦ_c : ContDiff ℝ 2 (cylInvFunExt A m) := by
    obtain ⟨L₀, M₁, L₁, M₂, L₂, hLip⟩ :=
      exists_isBoundedC2Lip_liftCrossMap hn0 (contDiff_invFunExt A m)
        (hasCompactSupport_invFunExt A m)
    exact (isBoundedC2Lip_iff.mp hLip).1
  rw [laplacian_comp_smooth hv hΦ_c.contDiffAt]
  rcases hx_box with ⟨z, hz, hy⟩
  obtain ⟨hz13, hzf, hinv_eq⟩ := mem_box13_and_invFunExt_eq A m hz hy
  have hz_nn : 0 ≤ axialCoord z := by
    rw [closure_cylDomain hn0] at hx_cl
    rw [← (A.chart m).mem_closure_iff z hzf, hy]; exact hx_cl
  have hcoord0 : (fun y ↦ cylInvFunExt A m y ⟨0, hn0⟩) = fun y ↦ axialCoord y := by
    ext y; simp [cylInvFunExt, liftCrossMap_apply, cylCoordInsert_def, hn0]
  have hcoord_pos : ∀ (i : Fin n) (hi : i.1 ≠ 0),
      (fun y ↦ cylInvFunExt A m y i) =
        fun y ↦ invFunExt A m (cylCrossProj y) ⟨i.1 - 1, by omega⟩ := fun i hi ↦ by
    ext y; simp [cylInvFunExt, liftCrossMap_apply, cylCoordInsert_def, hn0, hi]
  have hgrad0 : gradient (fun y ↦ cylInvFunExt A m y ⟨0, hn0⟩) x =
      EuclideanSpace.single ⟨0, hn0⟩ 1 := by
    rw [hcoord0]
    refine ext_inner_right ℝ fun h ↦ ?_
    rw [inner_gradient_left, (hasFDerivAt_axialCoord hn0 x).fderiv,
      axialCoordCLM_apply, axialCoord_def, EuclideanSpace.inner_single_left]
    simp [hn0]
  have hgrad_pos : ∀ (i : Fin n) (hi : i.1 ≠ 0),
      gradient (fun y ↦ cylInvFunExt A m y i) x =
        cylLiftNormal (gradient (fun y' ↦ (A.chart m).invFun y' ⟨i.1 - 1, by omega⟩)
          (cylCrossProj x)) := fun i hi ↦ by
    rw [hcoord_pos i hi]
    have hopen := isOpen_toFun_fermiBox_13_16 A m
    have hz' := mem_closedFermiBox_iff.mp hz
    have hmem_open : cylCrossProj x ∈ (A.chart m).toFun ''
        fermiBox (13 * (A.chart m).r₀ / 16) (13 * (A.chart m).ρ₀ / 16) :=
      ⟨z, mem_fermiBox_iff.mpr ⟨hz'.1.trans_lt (by linarith [(A.chart m).r₀_pos]),
           hz'.2.trans_lt (by linarith [(A.chart m).ρ₀_pos])⟩, hy⟩
    have hev_inv : (fun y' ↦ invFunExt A m y' ⟨i.1 - 1, by omega⟩) =ᶠ[𝓝 (cylCrossProj x)]
        fun y' ↦ (A.chart m).invFun y' ⟨i.1 - 1, by omega⟩ := by
      filter_upwards [hopen.mem_nhds hmem_open] with y' hy'
      rcases hy' with ⟨w, hw, rfl⟩
      have hw' := mem_fermiBox_iff.mp hw
      rw [invFunExt_eq_on A m ⟨w, mem_closedFermiBox_iff.mpr ⟨hw'.1.le, hw'.2.le⟩, rfl⟩]
    have hdiff_ext : DifferentiableAt ℝ (fun y' ↦ invFunExt A m y' ⟨i.1 - 1, by omega⟩)
        (cylCrossProj x) := by
      have h : (fun y' ↦ invFunExt A m y' ⟨i.1 - 1, by omega⟩) =
          (EuclideanSpace.proj ⟨i.1 - 1, by omega⟩) ∘ invFunExt A m := by ext z; rfl
      rw [h]
      exact ((EuclideanSpace.proj ⟨i.1 - 1, by omega⟩).contDiff.comp
        (contDiff_invFunExt A m)).differentiable (by simp) _
    have hfd_eq :
        fderiv ℝ (fun y' ↦ invFunExt A m y' ⟨i.1 - 1, by omega⟩) (cylCrossProj x) =
          fderiv ℝ (fun y' ↦ (A.chart m).invFun y' ⟨i.1 - 1, by omega⟩) (cylCrossProj x) :=
      hev_inv.fderiv_eq
    refine ext_inner_right ℝ fun h ↦ ?_
    have hcomp_d : HasFDerivAt (fun y ↦ invFunExt A m (cylCrossProj y) ⟨i.1 - 1, by omega⟩)
        ((fderiv ℝ (fun y' ↦ invFunExt A m y' ⟨i.1 - 1, by omega⟩) (cylCrossProj x)).comp
          (bhmCrossProjCLM hn0)) x :=
      hdiff_ext.hasFDerivAt.comp x (hasFDerivAt_cylCrossProj hn0 x)
    rw [inner_gradient_left, hcomp_d.fderiv,
      ContinuousLinearMap.comp_apply, bhmCrossProjCLM_apply, hfd_eq,
      ← inner_gradient_left, cylLiftNormal_def]
    conv_rhs => rw [← cylCoordInsert_cylCrossProj_axialCoord hn0 h]
    rw [inner_cylCoordInsert hn0, zero_mul, add_zero]
  congr 1
  · refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    congr 1
    by_cases hi : i.1 = 0
    · have hi0 : i = ⟨0, hn0⟩ := Fin.ext hi
      subst hi0
      rw [hgrad0]
      by_cases hj : j.1 = 0
      · have hj0 : j = ⟨0, hn0⟩ := Fin.ext hj
        subst hj0
        rw [hgrad0, cylMetricExt]
        simp [EuclideanSpace.single]
      · rw [hgrad_pos j hj, cylMetricExt]
        simp only [↓reduceDIte, hj, ↓reduceIte]
        rw [EuclideanSpace.inner_single_left]
        simp [cylLiftNormal_def, cylCoordInsert_def, hn0]
    · by_cases hj : j.1 = 0
      · have hj0 : j = ⟨0, hn0⟩ := Fin.ext hj
        subst hj0
        rw [hgrad_pos i hi, hgrad0, real_inner_comm, cylMetricExt]
        simp only [hi, ↓reduceDIte]
        rw [EuclideanSpace.inner_single_left]
        simp [cylLiftNormal_def, cylCoordInsert_def, hn0]
      · rw [hgrad_pos i hi, hgrad_pos j hj, cylMetricExt]
        simp only [hi, hj, ↓reduceDIte, cylLiftNormal_def, inner_cylCoordInsert hn0,
          mul_zero, add_zero, cylInvFunExt, cylCrossProj_liftCrossMap hn0, hinv_eq]
        rw [A.metricExt_eq_on_psi m _ _ z hz hz_nn, hy]
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    congr 1
    by_cases hi : i.1 = 0
    · have hi0 : i = ⟨0, hn0⟩ := Fin.ext hi
      subst hi0
      rw [hcoord0, cylChartDrift]
      simp only [↓reduceDIte]
      let e := EuclideanSpace.basisFun (Fin n) ℝ
      rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis (axialCoord (n := n)) e]
      dsimp only
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      have hfd : fderiv ℝ (axialCoord (n := n)) = fun _ ↦ axialCoordCLM hn0 :=
        funext fun y ↦ (hasFDerivAt_axialCoord hn0 y).fderiv
      rw [show iteratedFDeriv ℝ 2 (axialCoord (n := n)) x ![e k, e k] =
          fderiv ℝ (fderiv ℝ (axialCoord (n := n))) x (e k) (e k) by
        simpa using _root_.iteratedFDeriv_two_apply (axialCoord (n := n)) x ![e k, e k]]
      simp [hfd]
    · rw [hcoord_pos i hi, cylChartDrift]
      simp only [hi, ↓reduceDIte]
      let e_n := EuclideanSpace.basisFun (Fin n) ℝ
      let e_d := EuclideanSpace.basisFun (Fin (n - 1)) ℝ
      let g_i : EuclideanSpace ℝ (Fin (n - 1)) → ℝ :=
        fun z ↦ invFunExt A m z ⟨i.1 - 1, by omega⟩
      change Δ (fun y ↦ g_i (cylCrossProj y)) x = Δ g_i (cylCrossProj x)
      rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis
          (fun y ↦ g_i (cylCrossProj y)) e_n,
        InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis g_i e_d]
      dsimp only
      rw [sum_fin_split hn0]
      have h_smooth : ContDiff ℝ 2 g_i := by
        have h : g_i = (EuclideanSpace.proj ⟨i.1 - 1, by omega⟩) ∘ invFunExt A m := by ext z; rfl
        rw [h]
        exact ((EuclideanSpace.proj ⟨i.1 - 1, by omega⟩).contDiff.comp
          (contDiff_invFunExt A m)).of_le (by simp : (2 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞))
      have hcomp2 : ∀ v : EuclideanSpace ℝ (Fin n),
          iteratedFDeriv ℝ 2 (fun y ↦ g_i (cylCrossProj y)) x ![v, v] =
          iteratedFDeriv ℝ 2 g_i (cylCrossProj x) ![cylCrossProj v, cylCrossProj v] :=
        fun v ↦ by
          have hfun : (fun y ↦ g_i (cylCrossProj y)) = g_i ∘ (bhmCrossProjCLM hn0) := by
            ext y; simp
          rw [hfun, (bhmCrossProjCLM hn0).iteratedFDeriv_comp_right h_smooth x (i := 2) le_rfl]
          simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply, bhmCrossProjCLM_apply]
          congr 1; ext j; fin_cases j <;> rfl
      have h0_zero :
          iteratedFDeriv ℝ 2 (fun y ↦ g_i (cylCrossProj y)) x
            ![e_n ⟨0, hn0⟩, e_n ⟨0, hn0⟩] = 0 := by
        rw [hcomp2]
        have hproj0 : cylCrossProj (e_n ⟨0, hn0⟩) = 0 := by
          ext j
          simp [e_n, EuclideanSpace.basisFun_apply, cylCrossProj_def, hn0, EuclideanSpace.single]
        rw [hproj0]
        exact ContinuousMultilinearMap.map_coord_zero _ (0 : Fin 2) rfl
      rw [h0_zero, zero_add]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hproj_ek : cylCrossProj (e_n ⟨k.1 + 1, by omega⟩) = e_d k := by
        ext j
        simp only [e_n, e_d, EuclideanSpace.basisFun_apply, cylCrossProj_def, hn0, ↓reduceDIte,
          EuclideanSpace.single]
        by_cases hjk : j = k
        · subst hjk; simp
        · have hne : (⟨j.1 + 1, by omega⟩ : Fin n) ≠ ⟨k.1 + 1, by omega⟩ := by
            intro h; exact hjk (Fin.ext (Nat.succ.inj (congrArg Fin.val h)))
          simp [hjk, hne]
      simpa [hproj_ek] using hcomp2 (e_n ⟨k.1 + 1, by omega⟩)

/-- Pushing forward a function with vanishing `w₁`-derivative on `{w₁ = 0}` by `A.chi m` and
`cylInvFunExt A m` produces a function satisfying the homogeneous lateral Neumann BC on
`cylLateralBoundary Ω`. -/
theorem inner_grad_pushChart_cylLiftNormal_eq_zero (hn : 2 ≤ n) {hd : 0 < n - 1}
    (hΩ : IsSmoothBoundedDomain Ω) (A : FermiAtlas hd Ω) (m : Fin A.numCharts)
    {v : EuclideanSpace ℝ (Fin n) → ℝ} (hv : Differentiable ℝ v)
    (hv_neu : ∀ w : EuclideanSpace ℝ (Fin n), w ⟨1, by omega⟩ = 0 →
      fderiv ℝ v w (EuclideanSpace.single ⟨1, by omega⟩ 1) = 0)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ cylLateralBoundary Ω)
    {ν' : EuclideanSpace ℝ (Fin (n - 1))} (hν : HasInwardUnitNormalAt Ω ν' (cylCrossProj x)) :
    inner ℝ (gradient (fun x' ↦ A.chi m (cylCrossProj x') * v (cylInvFunExt A m x')) x)
      (cylLiftNormal ν') = 0 := by
  have hn0 : 0 < n := by omega
  have hΦ_d : Differentiable ℝ (cylInvFunExt A m) := by
    obtain ⟨L₀, M₁, L₁, M₂, L₂, hLip⟩ :=
      exists_isBoundedC2Lip_liftCrossMap hn0 (contDiff_invFunExt A m)
        (hasCompactSupport_invFunExt A m)
    exact (isBoundedC2Lip_iff.mp hLip).1.differentiable (by decide)
  have hchi_d : HasFDerivAt (fun x' ↦ A.chi m (cylCrossProj x'))
      ((fderiv ℝ (A.chi m) (cylCrossProj x)).comp (bhmCrossProjCLM hn0)) x :=
    ((A.contDiff_chi m).differentiable (by simp) _).hasFDerivAt.comp x
      (hasFDerivAt_cylCrossProj hn0 x)
  have hv_d : HasFDerivAt (fun x' ↦ v (cylInvFunExt A m x'))
      ((fderiv ℝ v (cylInvFunExt A m x)).comp (fderiv ℝ (cylInvFunExt A m) x)) x :=
    (hv _).hasFDerivAt.comp x (hΦ_d x).hasFDerivAt
  have hprod := hchi_d.mul hv_d
  change inner ℝ (gradient ((fun x' ↦ A.chi m (cylCrossProj x')) *
    (fun x' ↦ v (cylInvFunExt A m x'))) x) (cylLiftNormal ν') = 0
  rw [inner_gradient_left, hprod.fderiv]
  simp only [_root_.add_apply, _root_.smul_apply,
    ContinuousLinearMap.comp_apply, bhmCrossProjCLM_apply, smul_eq_mul]
  have hχ_n : fderiv ℝ (A.chi m) (cylCrossProj x) (cylCrossProj (cylLiftNormal ν')) = 0 := by
    rw [cylLiftNormal_def, cylCrossProj_cylCoordInsert hn0, ← inner_gradient_left]
    rw [cylLateralBoundary_def] at hx
    exact A.chi_normal_deriv_zero m (cylCrossProj x) hx.2 ν' hν
  rw [hχ_n, mul_zero, add_zero]
  by_cases hchi : cylCrossProj x ∈ tsupport (A.chi m)
  · rcases A.tsupport_chi_subset m hchi with ⟨z, hz, hy⟩
    have hz' := mem_closedFermiBox_iff.mp hz
    have hz34 : z ∈ closedFermiBox (3 * (A.chart m).r₀ / 4) (3 * (A.chart m).ρ₀ / 4) :=
      mem_closedFermiBox_iff.mpr
        ⟨hz'.1.trans (by linarith [(A.chart m).r₀_pos]),
         hz'.2.trans (by linarith [(A.chart m).ρ₀_pos])⟩
    obtain ⟨_, hzf, hinv_z⟩ := mem_box13_and_invFunExt_eq A m hz34 hy
    rw [cylLateralBoundary_def] at hx
    have hz0 : axialCoord z = 0 := by
      rw [← (A.chart m).mem_frontier_iff z hzf, hy]; exact hx.2
    have hν_eq : ν' = (A.chart m).normalAt (cylCrossProj z) :=
      hasInwardUnitNormalAt_unique_of_isSmoothBoundedDomain hΩ
        (by rw [hy]; exact hν) ((A.chart m).hasInwardUnitNormalAt_zero z hzf hz0)
    have hw1 : (cylInvFunExt A m x) ⟨1, by omega⟩ = 0 := by
      rw [coord_one_eq_axialCoord_cylCrossProj hn, cylCrossProj_cylInvFunExt (hn := hn0),
        hinv_z, hz0]
    have hopen := isOpen_toFun_fermiBox_13_16 A m
    have hev_inv : invFunExt A m =ᶠ[𝓝 (cylCrossProj x)] (A.chart m).invFun := by
      filter_upwards [hopen.mem_nhds ⟨z, mem_fermiBox_iff.mpr
          ⟨hz'.1.trans_lt (by linarith [(A.chart m).r₀_pos]),
           hz'.2.trans_lt (by linarith [(A.chart m).ρ₀_pos])⟩, hy⟩] with y' hy'
      rcases hy' with ⟨w, hw, rfl⟩
      have hw' := mem_fermiBox_iff.mp hw
      exact invFunExt_eq_on A m ⟨w, mem_closedFermiBox_iff.mpr ⟨hw'.1.le, hw'.2.le⟩, rfl⟩
    have hfd_Φ : fderiv ℝ (cylInvFunExt A m) x (cylLiftNormal ν') =
        EuclideanSpace.single ⟨1, by omega⟩ 1 := by
      have h1 : HasFDerivAt (cylInvFunExt A m)
          ((cylInsertLeftCLM hn0).comp ((fderiv ℝ (invFunExt A m) (cylCrossProj x)).comp
            (bhmCrossProjCLM hn0)) + (cylInsertRightCLM hn0).comp (axialCoordCLM hn0)) x := by
        have ha := ((contDiff_invFunExt A m).differentiable (by simp) _).hasFDerivAt.comp x
          (hasFDerivAt_cylCrossProj hn0 x)
        have hsum := ((cylInsertLeftCLM hn0).hasFDerivAt.comp x ha).add
          ((cylInsertRightCLM hn0).hasFDerivAt.comp x (hasFDerivAt_axialCoord hn0 x))
        exact hsum.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ by
          simpa [cylInvFunExt] using liftCrossMap_eq_clm hn0 (invFunExt A m) y)
      rw [h1.fderiv]
      simp only [_root_.add_apply, ContinuousLinearMap.comp_apply,
        bhmCrossProjCLM_apply, axialCoordCLM_apply, cylInsertLeftCLM_apply,
        cylInsertRightCLM_apply, cylLiftNormal_def, cylCrossProj_cylCoordInsert hn0,
        axialCoord_cylCoordInsert hn0, cylCoordInsert_zero_left hn0]
      rw [hev_inv.fderiv_eq, ← hy, hν_eq, (A.chart m).fderiv_invFun_normalAt z hzf,
        ← cylLiftNormal_def, ← single_one_eq_cylLiftNormal_single_zero hn]
      simp
    rw [hfd_Φ, hv_neu _ hw1, mul_zero]
  · rw [image_eq_zero_of_notMem_tsupport hchi, zero_mul]

/-- Pulling back a function satisfying the homogeneous lateral Neumann BC on `cylLateralBoundary Ω`
via `pullCutoff A m (A.psi m)` and `cylToFunExt A m` yields vanishing `w₁`-derivative on
`{w₁ = 0}`. -/
theorem normalDeriv_pullChart_eq_zero (hn : 2 ≤ n) {hd : 0 < n - 1}
    (A : FermiAtlas hd Ω) (m : Fin A.numCharts)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : Differentiable ℝ u)
    (hu_neu : ∀ x ∈ cylLateralBoundary Ω, ∀ ν' : EuclideanSpace ℝ (Fin (n - 1)),
      HasInwardUnitNormalAt Ω ν' (cylCrossProj x) →
        inner ℝ (gradient u x) (cylLiftNormal ν') = 0)
    {w : EuclideanSpace ℝ (Fin n)} (hw : w ⟨1, by omega⟩ = 0) :
    fderiv ℝ (fun w' ↦ pullCutoff A m (A.psi m) (cylCrossProj w') * u (cylToFunExt A m w'))
      w (EuclideanSpace.single ⟨1, by omega⟩ 1) = 0 := by
  classical
  have hn0 : 0 < n := by omega
  by_cases hmem : cylCrossProj w ∈
      closedFermiBox (3 * (A.chart m).r₀ / 4) (3 * (A.chart m).ρ₀ / 4)
  · set z := cylCrossProj w
    have hmem' := mem_closedFermiBox_iff.mp hmem
    have hzf : z ∈ fermiBox (A.chart m).r₀ (A.chart m).ρ₀ :=
      closedFermiBox_subset_fermiBox (by linarith [(A.chart m).r₀_pos])
        (by linarith [(A.chart m).ρ₀_pos]) hmem
    have hz0 : axialCoord z = 0 := by
      rwa [← coord_one_eq_axialCoord_cylCrossProj hn]
    have hyf : (A.chart m).toFun z ∈ frontier Ω :=
      ((A.chart m).mem_frontier_iff z hzf).mpr hz0
    set ν' := (A.chart m).normalAt (cylCrossProj z)
    have hν : HasInwardUnitNormalAt Ω ν' ((A.chart m).toFun z) :=
      (A.chart m).hasInwardUnitNormalAt_zero z hzf hz0
    have hpc_c : ContDiff ℝ ∞ (pullCutoff A m (A.psi m)) :=
      contDiff_pullCutoff A m (A.contDiff_psi m) (A.tsupport_psi_subset m)
    have hΦ_d : Differentiable ℝ (cylToFunExt A m) := by
      obtain ⟨L₀, M₁, L₁, M₂, L₂, hLip⟩ :=
        exists_isBoundedC2Lip_liftCrossMap hn0 (contDiff_toFunExt A m)
          (hasCompactSupport_toFunExt A m)
      exact (isBoundedC2Lip_iff.mp hLip).1.differentiable (by decide)
    have h1 : HasFDerivAt (fun w' ↦ pullCutoff A m (A.psi m) (cylCrossProj w'))
        ((fderiv ℝ (pullCutoff A m (A.psi m)) z).comp (bhmCrossProjCLM hn0)) w :=
      (hpc_c.differentiable (by simp) z).hasFDerivAt.comp w (hasFDerivAt_cylCrossProj hn0 w)
    have h2 : HasFDerivAt (fun w' ↦ u (cylToFunExt A m w'))
        ((fderiv ℝ u (cylToFunExt A m w)).comp (fderiv ℝ (cylToFunExt A m) w)) w :=
      (hu _).hasFDerivAt.comp w (hΦ_d w).hasFDerivAt
    have hprod := h1.mul h2
    change fderiv ℝ ((fun w' ↦ pullCutoff A m (A.psi m) (cylCrossProj w')) *
      (fun w' ↦ u (cylToFunExt A m w'))) w (EuclideanSpace.single ⟨1, by omega⟩ 1) = 0
    rw [hprod.fderiv]
    simp only [_root_.add_apply, _root_.smul_apply,
      ContinuousLinearMap.comp_apply, bhmCrossProjCLM_apply, smul_eq_mul]
    have hopen13 : IsOpen (fermiBox (d := n - 1)
        (13 * (A.chart m).r₀ / 16) (13 * (A.chart m).ρ₀ / 16)) :=
      isOpen_fermiBox (d := n - 1) _ _
    have hz13 : z ∈ fermiBox (13 * (A.chart m).r₀ / 16) (13 * (A.chart m).ρ₀ / 16) :=
      mem_fermiBox_iff.mpr ⟨hmem'.1.trans_lt (by linarith [(A.chart m).r₀_pos]),
        hmem'.2.trans_lt (by linarith [(A.chart m).ρ₀_pos])⟩
    have hz13' := mem_fermiBox_iff.mp hz13
    have hev_to : toFunExt A m =ᶠ[𝓝 z] (A.chart m).toFun := by
      filter_upwards [hopen13.mem_nhds hz13] with z' hz'
      have hz'' := mem_fermiBox_iff.mp hz'
      exact toFunExt_eq_on A m (mem_closedFermiBox_iff.mpr ⟨hz''.1.le, hz''.2.le⟩)
    have hev_pc :
        pullCutoff A m (A.psi m) =ᶠ[𝓝 z] fun z' ↦ A.psi m ((A.chart m).toFun z') := by
      filter_upwards [(isOpen_fermiBox _ _).mem_nhds hzf] with z' hz'
      simp [pullCutoff, hz']
    have hpc_deriv : fderiv ℝ (pullCutoff A m (A.psi m)) z
        (cylCrossProj (EuclideanSpace.single ⟨1, by omega⟩ 1)) = 0 := by
      rw [single_one_eq_cylLiftNormal_single_zero hn, cylLiftNormal_def,
        cylCrossProj_cylCoordInsert hn0, hev_pc.fderiv_eq]
      have hcomp := ((A.contDiff_psi m).differentiable (by simp) _).hasFDerivAt.comp z
        (((A.chart m).contDiffOn_toFun.contDiffAt
          ((isOpen_fermiBox _ _).mem_nhds hzf)).differentiableAt (by simp)).hasFDerivAt
      change fderiv ℝ (A.psi m ∘ (A.chart m).toFun) z _ = 0
      rw [hcomp.fderiv, ContinuousLinearMap.comp_apply, (A.chart m).fderiv_toFun_e0 z hzf,
        ← inner_gradient_left]
      exact A.psi_normal_deriv_zero m _ hyf ν' hν
    have hΦ_deriv : fderiv ℝ (cylToFunExt A m) w (EuclideanSpace.single ⟨1, by omega⟩ 1) =
        cylLiftNormal ν' := by
      have ha : HasFDerivAt (cylToFunExt A m)
          ((cylInsertLeftCLM hn0).comp ((fderiv ℝ (toFunExt A m) z).comp (bhmCrossProjCLM hn0)) +
            (cylInsertRightCLM hn0).comp (axialCoordCLM hn0)) w := by
        have hb := ((contDiff_toFunExt A m).differentiable (by simp) z).hasFDerivAt.comp w
          (hasFDerivAt_cylCrossProj hn0 w)
        have hsum := ((cylInsertLeftCLM hn0).hasFDerivAt.comp w hb).add
          ((cylInsertRightCLM hn0).hasFDerivAt.comp w (hasFDerivAt_axialCoord hn0 w))
        exact hsum.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ by
          simpa [cylToFunExt] using liftCrossMap_eq_clm hn0 (toFunExt A m) y)
      rw [ha.fderiv, single_one_eq_cylLiftNormal_single_zero hn]
      simp only [_root_.add_apply, ContinuousLinearMap.comp_apply,
        bhmCrossProjCLM_apply, axialCoordCLM_apply, cylInsertLeftCLM_apply,
        cylInsertRightCLM_apply, cylLiftNormal_def, cylCrossProj_cylCoordInsert hn0,
        axialCoord_cylCoordInsert hn0, cylCoordInsert_zero_left hn0]
      rw [hev_to.fderiv_eq, (A.chart m).fderiv_toFun_e0 z hzf]
      simp [ν']
    have hx_lat : cylToFunExt A m w ∈ cylLateralBoundary Ω := by
      rw [cylLateralBoundary_def]
      refine ⟨hn0, ?_⟩
      rw [cylToFunExt, cylCrossProj_liftCrossMap hn0,
        toFunExt_eq_on A m (mem_closedFermiBox_iff.mpr ⟨hz13'.1.le, hz13'.2.le⟩)]
      exact hyf
    have hx_cross : cylCrossProj (cylToFunExt A m w) = (A.chart m).toFun z := by
      rw [cylToFunExt, cylCrossProj_liftCrossMap hn0,
        toFunExt_eq_on A m (mem_closedFermiBox_iff.mpr ⟨hz13'.1.le, hz13'.2.le⟩)]
    have hu_n : fderiv ℝ u (cylToFunExt A m w) (cylLiftNormal ν') = 0 := by
      rw [← inner_gradient_left]
      exact hu_neu (cylToFunExt A m w) hx_lat ν' (by rwa [hx_cross])
    rw [hpc_deriv, hΦ_deriv, hu_n, mul_zero, mul_zero, add_zero]
  · have hopen := (isClosed_closedFermiBox (d := n - 1)
      (3 * (A.chart m).r₀ / 4) (3 * (A.chart m).ρ₀ / 4)).isOpen_compl.preimage
      (continuous_cylCrossProj (n := n))
    have hev :
        (fun w' ↦ pullCutoff A m (A.psi m) (cylCrossProj w') *
          u (cylToFunExt A m w')) =ᶠ[𝓝 w] fun _ ↦ (0 : ℝ) := by
      filter_upwards [hopen.mem_nhds hmem] with w' hw'
      simp [pullCutoff_eq_zero_of_not_mem A m (A.tsupport_psi_subset m) hw']
    rw [hev.fderiv_eq]; simp

end MetricLaplacianNeumann

end TauCeti.PDE
