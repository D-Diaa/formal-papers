module

public import PaperLib.Geometry.Contact.PeakSections

/-!
# Global Contact Peak Sections on a Uniform Contact Atlas

This module lifts the local symmetric-Darboux peak models `peakModel0` and `peakModel1` from
`PaperLib.Geometry.Contact.PeakSections` to globally smooth compactly supported
peak sections `peak0 U k q` and `peak1 U k q` centered at any point `q : Y` on a closed
3-manifold equipped with a `UniformContactAtlas`.

We prove:
* Global smoothness (`contMDiff_peak0`, `contMDiff_peak1`), exact center values and local
  Gaussian representations (`peak0_self`, `peak1_self`, `peak0_eq_gauss_of_eucSq_le`,
  `peak1_eq_mul_gauss_of_eucSq_le`), and support vanishing (`peak0_eq_zero_of_distY_ge`,
  `peak1_eq_zero_of_distY_ge`).
* Uniform Gaussian decay bounds (`exists_peak_estimates`) for `peak0 U k q` and `peak1 U k q`
  and their global horizontal derivatives `dX1`, `dX2`, `dbarHor`, Reeb defect `reebErr`,
  horizontal derivatives of `reebErr`, and iterated second horizontal derivatives
  `dX11`, `dX12`, `dX21`, `dX22` — crucially with `O(1)` decay for `dbarHor` derived from
  the almost-complex Gram bound `U.trans_gram_bound` and `sl2_antiholomorphic_bound`.

## References
* S. K. Donaldson, *Symplectic submanifolds and almost-complex geometry*, J. Differential Geom.
  44 (1996), no. 4, 666–705. DOI: 10.4310/jdg/1214459407.
* E. Giroux, *Géométrie de contact : de la dimension trois vers les dimensions supérieures*,
  Proceedings of the International Congress of Mathematicians (Beijing, 2002), Vol. II,
  Higher Education Press, Beijing, 2002, pp. 405–414.
* E. Giroux and J.-P. Mohsen, *Structures de contact et fibrations symplectiques au-dessus
  du cercle* (in preparation / announced in ICM 2002, Vol. II, Theorem 3).
-/

open scoped Manifold ContDiff Topology
open Set Metric Filter TauCeti

public section

namespace PaperLib.Contact

section GlobalPeaks

variable {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace Y] [ChartedSpace E Y] [IsManifold 𝓘(ℝ, E) ∞ Y]
  {α : SmoothForm 𝓘(ℝ, E) Y ℝ 1} (U : UniformContactAtlas α)

/-- Cutoff radius for global peak sections lifted via `U.chart q`. -/
@[expose] noncomputable def peakRadius (U : UniformContactAtlas α) : ℝ :=
  min (U.rTr / 2) (U.δTr / (4 * U.CLip))

/-- Global Gaussian decay rate constant `1 / (16 * U.CLip ^ 2)`. -/
@[expose] noncomputable def decayRate (U : UniformContactAtlas α) : ℝ :=
  1 / (16 * U.CLip ^ 2)

theorem peakRadius_pos : 0 < peakRadius U :=
  lt_min (half_pos U.rTr_pos) (div_pos U.δTr_pos (mul_pos (by norm_num) U.CLip_pos))

theorem peakRadius_le_r_tr_div_two : peakRadius U ≤ U.rTr / 2 := min_le_left _ _

theorem peakRadius_le_r₀ : peakRadius U ≤ U.r₀ := by
  have h1 : peakRadius U ≤ U.rTr / 2 := min_le_left _ _
  linarith [U.rTr_le, U.r₀_pos]

theorem peakRadius_le_one : peakRadius U ≤ 1 := (peakRadius_le_r₀ U).trans U.r₀_le_one

theorem CLip_mul_R_peak_le : U.CLip * peakRadius U ≤ U.δTr / 4 := by
  have h : peakRadius U ≤ U.δTr / (4 * U.CLip) := min_le_right _ _
  have hC : 0 < U.CLip := U.CLip_pos
  calc U.CLip * peakRadius U ≤ U.CLip * (U.δTr / (4 * U.CLip)) :=
        mul_le_mul_of_nonneg_left h hC.le
    _ = U.δTr / 4 := by field_simp [hC.ne']

theorem decayRate_pos : 0 < decayRate U :=
  div_pos one_pos (mul_pos (by norm_num) (sq_pos_of_pos U.CLip_pos))

/-- Lift a model function `g : ℂ × ℝ → ℂ` supported inside `closedBall 0 (peakRadius U)` to `Y`
using `U.chart q`, extended by `0` outside `(U.chart q).source`. -/
noncomputable def liftChartFun (U : UniformContactAtlas α) (q : Y) (g : ℂ × ℝ → ℂ) (y : Y) : ℂ :=
  Set.indicator (U.chart q).source (fun x ↦ g (U.chart q x)) y

theorem liftChartFun_of_mem_source (q : Y) (g : ℂ × ℝ → ℂ) {y : Y} (hy : y ∈ (U.chart q).source) :
    liftChartFun U q g y = g (U.chart q y) :=
  Set.indicator_of_mem hy _

theorem liftChartFun_of_not_mem_source (q : Y) (g : ℂ × ℝ → ℂ) {y : Y}
    (hy : y ∉ (U.chart q).source) : liftChartFun U q g y = 0 :=
  Set.indicator_of_notMem hy _

private theorem closedBall_R_peak_subset_target (q : Y) :
    Metric.closedBall (0 : ℂ × ℝ) (peakRadius U) ⊆ (U.chart q).target :=
  (Metric.closedBall_subset_closedBall (peakRadius_le_r₀ U)).trans (U.closedBall_subset_target q)

private theorem isClosed_peakSupport (q : Y) :
    IsClosed ((U.chart q).symm '' Metric.closedBall (0 : ℂ × ℝ) (peakRadius U)) := by
  have hcomp : IsCompact ((U.chart q).symm '' Metric.closedBall (0 : ℂ × ℝ) (peakRadius U)) :=
    (isCompact_closedBall (0 : ℂ × ℝ) (peakRadius U)).image_of_continuousOn
      ((U.chart q).symm.toOpenPartialHomeomorph.continuousOn.mono
        (closedBall_R_peak_subset_target U q))
  exact @IsCompact.isClosed Y _ U.emb_isClosedEmbedding.isEmbedding.t2Space _ hcomp

private theorem liftChartFun_eq_zero_of_not_mem_peakSupport (q : Y) {g : ℂ × ℝ → ℂ}
    (hsupp : ∀ z : ℂ × ℝ, peakRadius U ^ 2 / 2 ≤ eucSq z → g z = 0)
    {y : Y} (hy : y ∉ (U.chart q).symm '' Metric.closedBall (0 : ℂ × ℝ) (peakRadius U)) :
    liftChartFun U q g y = 0 := by
  by_cases hs : y ∈ (U.chart q).source
  · rw [liftChartFun_of_mem_source U q g hs]
    apply hsupp
    have hnot : U.chart q y ∉ Metric.closedBall (0 : ℂ × ℝ) (peakRadius U) := by
      intro hmem
      exact hy ⟨U.chart q y, hmem, (U.chart q).toPartialEquiv.left_inv hs⟩
    rw [mem_closedBall_zero_iff, not_le] at hnot
    have hR : 0 < peakRadius U := peakRadius_pos U
    have hsq : peakRadius U ^ 2 < ‖U.chart q y‖ ^ 2 := by nlinarith
    have heuc : ‖U.chart q y‖ ^ 2 ≤ eucSq (U.chart q y) := norm_sq_le_eucSq _
    linarith [sq_nonneg (peakRadius U)]
  · exact liftChartFun_of_not_mem_source U q g hs

theorem liftChartFun_eventuallyEq_zero_of_not_mem_peakSupport (q : Y) {g : ℂ × ℝ → ℂ}
    (hsupp : ∀ z : ℂ × ℝ, peakRadius U ^ 2 / 2 ≤ eucSq z → g z = 0)
    {y : Y} (hy : y ∉ (U.chart q).symm '' Metric.closedBall (0 : ℂ × ℝ) (peakRadius U)) :
    liftChartFun U q g =ᶠ[𝓝 y] fun _ ↦ (0 : ℂ) := by
  have hopen : IsOpen (((U.chart q).symm '' Metric.closedBall (0 : ℂ × ℝ) (peakRadius U))ᶜ) :=
    (isClosed_peakSupport U q).isOpen_compl
  filter_upwards [hopen.mem_nhds hy] with x hx
  exact liftChartFun_eq_zero_of_not_mem_peakSupport U q hsupp hx

/-- Any smooth model function supported in `eucSq z ≤ peakRadius U ^ 2 / 2` lifts smoothly to
`Y`. -/
theorem contMDiff_liftChartFun (q : Y) {g : ℂ × ℝ → ℂ} (hg : ContDiff ℝ ∞ g)
    (hsupp : ∀ z : ℂ × ℝ, peakRadius U ^ 2 / 2 ≤ eucSq z → g z = 0) :
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℂ) ∞ (liftChartFun U q g) := by
  intro y
  by_cases hs : y ∈ (U.chart q).source
  · have hev : liftChartFun U q g =ᶠ[𝓝 y] fun x ↦ g (U.chart q x) := by
      filter_upwards [(U.chart q).open_source.mem_nhds hs] with x hx
      exact liftChartFun_of_mem_source U q g hx
    have hch : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, ℂ × ℝ) ∞ (U.chart q) y :=
      (U.chart q).contMDiffOn.contMDiffAt ((U.chart q).open_source.mem_nhds hs)
    exact ((hg.contMDiff.contMDiffAt).comp y hch).congr_of_eventuallyEq hev
  · have hyK : y ∉ (U.chart q).symm '' Metric.closedBall (0 : ℂ × ℝ) (peakRadius U) := by
      rintro ⟨z, hz, rfl⟩
      exact hs ((U.chart q).map_target (closedBall_R_peak_subset_target U q hz))
    exact contMDiffAt_const.congr_of_eventuallyEq
      (liftChartFun_eventuallyEq_zero_of_not_mem_peakSupport U q hsupp hyK)

/-- Order-0 global contact peak section centered at `q : Y` at scale `k`. -/
noncomputable def peak0 (U : UniformContactAtlas α) (k : ℝ) (q : Y) : Y → ℂ :=
  liftChartFun U q (peakModel0 (peakRadius U) k)

/-- Order-1 global contact peak section centered at `q : Y` at scale `k`. -/
noncomputable def peak1 (U : UniformContactAtlas α) (k : ℝ) (q : Y) : Y → ℂ :=
  liftChartFun U q (peakModel1 (peakRadius U) k)

theorem contMDiff_peak0 (k : ℝ) (q : Y) : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℂ) ∞ (peak0 U k q) :=
  contMDiff_liftChartFun U q (contDiff_peakModel0 (peakRadius U) k)
    (fun _ hz ↦ peakModel0_eq_zero_of_eucSq_ge (peakRadius_pos U) k hz)

theorem contMDiff_peak1 (k : ℝ) (q : Y) : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℂ) ∞ (peak1 U k q) :=
  contMDiff_liftChartFun U q (contDiff_peakModel1 (peakRadius U) k)
    (fun _ hz ↦ peakModel1_eq_zero_of_eucSq_ge (peakRadius_pos U) k hz)

theorem peak0_eq_peakModel0_of_mem_source (k : ℝ) {q y : Y} (hy : y ∈ (U.chart q).source) :
    peak0 U k q y = peakModel0 (peakRadius U) k (U.chart q y) :=
  liftChartFun_of_mem_source U q _ hy

theorem peak1_eq_peakModel1_of_mem_source (k : ℝ) {q y : Y} (hy : y ∈ (U.chart q).source) :
    peak1 U k q y = peakModel1 (peakRadius U) k (U.chart q y) :=
  liftChartFun_of_mem_source U q _ hy

@[simp] theorem peak0_self (k : ℝ) (q : Y) : peak0 U k q q = 1 := by
  rw [peak0_eq_peakModel0_of_mem_source U k (U.mem_source q), U.chart_self q]
  have h0 : eucSq (0 : ℂ × ℝ) ≤ peakRadius U ^ 2 / 4 := by
    simp only [eucSq_def, Prod.fst_zero, Prod.snd_zero, Complex.zero_re, Complex.zero_im,
      zero_pow two_ne_zero, add_zero]
    positivity
  simp [peakModel0_def, gauss_def, gaussPhase_def, bump_eq_one_of_eucSq_le (peakRadius_pos U) h0]

@[simp] theorem peak1_self (k : ℝ) (q : Y) : peak1 U k q q = 0 := by
  rw [peak1_eq_peakModel1_of_mem_source U k (U.mem_source q), U.chart_self q]
  simp [peakModel1_def]

theorem peak0_eq_gauss_of_eucSq_le (k : ℝ) {q y : Y} (hy : y ∈ (U.chart q).source)
    (hz : eucSq (U.chart q y) ≤ peakRadius U ^ 2 / 4) :
    peak0 U k q y = gauss k (U.chart q y) := by
  rw [peak0_eq_peakModel0_of_mem_source U k hy, peakModel0_def,
    bump_eq_one_of_eucSq_le (peakRadius_pos U) hz, Complex.ofReal_one, one_mul]

theorem peak1_eq_mul_gauss_of_eucSq_le (k : ℝ) {q y : Y} (hy : y ∈ (U.chart q).source)
    (hz : eucSq (U.chart q y) ≤ peakRadius U ^ 2 / 4) :
    peak1 U k q y = (Real.sqrt k : ℂ) * (U.chart q y).1 * gauss k (U.chart q y) := by
  rw [peak1_eq_peakModel1_of_mem_source U k hy, peakModel1_def, peakModel0_def,
    bump_eq_one_of_eucSq_le (peakRadius_pos U) hz, Complex.ofReal_one, one_mul]

theorem distY_le_of_mem_peakSupport {q y : Y}
    (hy : y ∈ (U.chart q).symm '' Metric.closedBall (0 : ℂ × ℝ) (peakRadius U)) :
    y ∈ (U.chart q).source ∧
    ‖U.chart q y‖ ≤ peakRadius U ∧
    U.distY y q ≤ U.CLip * ‖U.chart q y‖ ∧
    U.distY y q ≤ U.δTr / 4 := by
  rcases hy with ⟨z, hz, rfl⟩
  have hzt : z ∈ (U.chart q).target := closedBall_R_peak_subset_target U q hz
  have hs : (U.chart q).symm z ∈ (U.chart q).source := (U.chart q).map_target hzt
  have hri : U.chart q ((U.chart q).symm z) = z := (U.chart q).toPartialEquiv.right_inv hzt
  have hz_r₀ : z ∈ Metric.closedBall (0 : ℂ × ℝ) U.r₀ :=
    Metric.closedBall_subset_closedBall (peakRadius_le_r₀ U) hz
  have h0_r₀ : (0 : ℂ × ℝ) ∈ Metric.closedBall (0 : ℂ × ℝ) U.r₀ :=
    mem_closedBall_self U.r₀_pos.le
  have hq0 : (U.chart q).symm 0 = q := by
    have h := (U.chart q).toPartialEquiv.left_inv (U.mem_source q)
    rwa [U.chart_self q] at h
  have hdist : U.distY ((U.chart q).symm z) q ≤ U.CLip * ‖z‖ := by
    dsimp only [UniformContactAtlas.distY_def]
    have h := U.dist_le_of_mem_closedBall q z hz_r₀ 0 h0_r₀
    rwa [hq0, sub_zero] at h
  have hzR : ‖z‖ ≤ peakRadius U := mem_closedBall_zero_iff.mp hz
  have hdist4 : U.distY ((U.chart q).symm z) q ≤ U.δTr / 4 :=
    hdist.trans ((mul_le_mul_of_nonneg_left hzR U.CLip_pos.le).trans (CLip_mul_R_peak_le U))
  exact ⟨hs, by rwa [hri], by rwa [hri], hdist4⟩

theorem peak0_eq_zero_of_distY_ge (k : ℝ) {q y : Y} (hdist : U.CLip * peakRadius U < U.distY y q) :
    peak0 U k q y = 0 := by
  apply liftChartFun_eq_zero_of_not_mem_peakSupport U q
    (fun _ hz ↦ peakModel0_eq_zero_of_eucSq_ge (peakRadius_pos U) k hz)
  intro hmem
  obtain ⟨_, hzR, hdl, _⟩ := distY_le_of_mem_peakSupport U hmem
  have hle : U.distY y q ≤ U.CLip * peakRadius U :=
    hdl.trans (mul_le_mul_of_nonneg_left hzR U.CLip_pos.le)
  linarith

theorem peak1_eq_zero_of_distY_ge (k : ℝ) {q y : Y} (hdist : U.CLip * peakRadius U < U.distY y q) :
    peak1 U k q y = 0 := by
  apply liftChartFun_eq_zero_of_not_mem_peakSupport U q
    (fun _ hz ↦ peakModel1_eq_zero_of_eucSq_ge (peakRadius_pos U) k hz)
  intro hmem
  obtain ⟨_, hzR, hdl, _⟩ := distY_le_of_mem_peakSupport U hmem
  have hle : U.distY y q ≤ U.CLip * peakRadius U :=
    hdl.trans (mul_le_mul_of_nonneg_left hzR U.CLip_pos.le)
  linarith

private theorem global_derivs_zero_of_eventuallyEq_zero {f : Y → ℂ} {k : ℝ} {y : Y}
    (hev : f =ᶠ[𝓝 y] fun _ ↦ (0 : ℂ)) :
    f y = 0 ∧ dX1 U f y = 0 ∧ dX2 U f y = 0 ∧ dbarHor U f y = 0 ∧
    reebErr U k f y = 0 ∧ dX1 U (reebErr U k f) y = 0 ∧ dX2 U (reebErr U k f) y = 0 ∧
    dX11 U f y = 0 ∧ dX12 U f y = 0 ∧ dX21 U f y = 0 ∧ dX22 U f y = 0 := by
  have hbase : ∀ {x : Y}, (f =ᶠ[𝓝 x] fun _ ↦ (0 : ℂ)) →
      f x = 0 ∧ dX1 U f x = 0 ∧ dX2 U f x = 0 ∧ dReeb U f x = 0 ∧
      dbarHor U f x = 0 ∧ reebErr U k f x = 0 := by
    intro x hx
    have h0t : (0 : ℂ × ℝ) ∈ (U.chart x).target :=
      U.closedBall_subset_target x (mem_closedBall_self U.r₀_pos.le)
    have hli : (U.chart x).symm 0 = x := by
      have h := (U.chart x).toPartialEquiv.left_inv (U.mem_source x)
      rwa [U.chart_self x] at h
    have hcont : ContinuousAt (U.chart x).symm 0 :=
      (U.chart x).symm.toOpenPartialHomeomorph.continuousOn.continuousAt
        ((U.chart x).open_target.mem_nhds h0t)
    have hcomp : (fun z ↦ f ((U.chart x).symm z)) =ᶠ[𝓝 0] fun _ ↦ (0 : ℂ) := by
      have hx' : f =ᶠ[𝓝 ((U.chart x).symm 0)] fun _ ↦ (0 : ℂ) := by rwa [hli]
      exact hcont.eventually hx'
    have hfx : f x = 0 := hx.self_of_nhds
    have h1 : dX1 U f x = 0 := by
      dsimp only [dX1_def]; rw [hcomp.fderiv_eq, fderiv_const_apply]; rfl
    have h2 : dX2 U f x = 0 := by
      dsimp only [dX2_def]; rw [hcomp.fderiv_eq, fderiv_const_apply]; rfl
    have hR : dReeb U f x = 0 := by
      dsimp only [dReeb_def]; rw [hcomp.fderiv_eq, fderiv_const_apply]; rfl
    have hdb : dbarHor U f x = 0 := by
      dsimp only [dbarHor_def]; rw [h1, h2]; simp
    have hre : reebErr U k f x = 0 := by
      dsimp only [reebErr_def]; rw [hR, hfx]; simp
    exact ⟨hfx, h1, h2, hR, hdb, hre⟩
  obtain ⟨hf0, hd1, hd2, _, hdb, hre⟩ := hbase hev
  have hev_re : reebErr U k f =ᶠ[𝓝 y] fun _ ↦ (0 : ℂ) := by
    filter_upwards [hev.eventuallyEq_nhds] with x hx
    exact (hbase hx).2.2.2.2.2
  have h0t_y : (0 : ℂ × ℝ) ∈ (U.chart y).target :=
    U.closedBall_subset_target y (mem_closedBall_self U.r₀_pos.le)
  have hli_y : (U.chart y).symm 0 = y := by
    have h := (U.chart y).toPartialEquiv.left_inv (U.mem_source y)
    rwa [U.chart_self y] at h
  have hcont_y : ContinuousAt (U.chart y).symm 0 :=
    (U.chart y).symm.toOpenPartialHomeomorph.continuousOn.continuousAt
      ((U.chart y).open_target.mem_nhds h0t_y)
  have hcomp_re : (fun z ↦ reebErr U k f ((U.chart y).symm z)) =ᶠ[𝓝 0] fun _ ↦ (0 : ℂ) := by
    have h' : reebErr U k f =ᶠ[𝓝 ((U.chart y).symm 0)] fun _ ↦ (0 : ℂ) := by rwa [hli_y]
    exact hcont_y.eventually h'
  have hcomp_f : (fun z ↦ f ((U.chart y).symm z)) =ᶠ[𝓝 0] fun _ ↦ (0 : ℂ) := by
    have h' : f =ᶠ[𝓝 ((U.chart y).symm 0)] fun _ ↦ (0 : ℂ) := by rwa [hli_y]
    exact hcont_y.eventually h'
  have hs1_f : symHor1 (fun z ↦ f ((U.chart y).symm z)) =ᶠ[𝓝 0] fun _ ↦ (0 : ℂ) := by
    filter_upwards [hcomp_f.eventuallyEq_nhds] with u hu
    dsimp only [symHor1_def]; rw [hu.fderiv_eq, fderiv_const_apply]; rfl
  have hs2_f : symHor2 (fun z ↦ f ((U.chart y).symm z)) =ᶠ[𝓝 0] fun _ ↦ (0 : ℂ) := by
    filter_upwards [hcomp_f.eventuallyEq_nhds] with u hu
    dsimp only [symHor2_def]; rw [hu.fderiv_eq, fderiv_const_apply]; rfl
  refine ⟨hf0, hd1, hd2, hdb, hre, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp only [dX1_def]; rw [hcomp_re.fderiv_eq, fderiv_const_apply]; rfl
  · dsimp only [dX2_def]; rw [hcomp_re.fderiv_eq, fderiv_const_apply]; rfl
  · dsimp only [dX11_def, symHor1_def]; rw [hs1_f.fderiv_eq, fderiv_const_apply]; rfl
  · dsimp only [dX12_def, symHor1_def]; rw [hs2_f.fderiv_eq, fderiv_const_apply]; rfl
  · dsimp only [dX21_def, symHor2_def]; rw [hs1_f.fderiv_eq, fderiv_const_apply]; rfl
  · dsimp only [dX22_def, symHor2_def]; rw [hs2_f.fderiv_eq, fderiv_const_apply]; rfl

private theorem transfer_single_peak_bounds {f : Y → ℂ} {g : ℂ × ℝ → ℂ} {k C_m : ℝ} {q y : Y}
    (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℂ) ∞ f)
    (hfg : f = liftChartFun U q g)
    (hsupp : ∀ z : ℂ × ℝ, peakRadius U ^ 2 / 2 ≤ eucSq z → g z = 0)
    (hCm : 0 ≤ C_m) (hk : 1 ≤ k)
    (hmod : ∀ z : ℂ × ℝ,
      let E := Real.exp (-(k / 8) * eucSq z)
      ‖g z‖ ≤ C_m * E ∧
      ‖symHor1 g z‖ ≤ C_m * Real.sqrt k * E ∧
      ‖symHor2 g z‖ ≤ C_m * Real.sqrt k * E ∧
      ‖symDbar g z‖ ≤ C_m * E ∧
      ‖symReebErr k g z‖ ≤ C_m * Real.sqrt k * E ∧
      ‖symHor1 (symReebErr k g) z‖ ≤ C_m * k * E ∧
      ‖symHor2 (symReebErr k g) z‖ ≤ C_m * k * E ∧
      ‖symHor1 (symHor1 g) z‖ ≤ C_m * k * E ∧
      ‖symHor1 (symHor2 g) z‖ ≤ C_m * k * E ∧
      ‖symHor2 (symHor1 g) z‖ ≤ C_m * k * E ∧
      ‖symHor2 (symHor2 g) z‖ ≤ C_m * k * E) :
    let C_p := (2 * U.M₂ + 2 * U.CTr + 4 * U.CTr ^ 2 + 2 * U.CAnti * U.CLip +
      (1 + (U.CAnti * U.δTr) ^ 2) + 1) * C_m
    let E_g := Real.exp (-decayRate U * k * U.distY y q ^ 2)
    ‖f y‖ ≤ C_p * E_g ∧
    ‖dX1 U f y‖ ≤ C_p * Real.sqrt k * E_g ∧
    ‖dX2 U f y‖ ≤ C_p * Real.sqrt k * E_g ∧
    ‖dbarHor U f y‖ ≤ C_p * E_g ∧
    ‖reebErr U k f y‖ ≤ C_p * Real.sqrt k * E_g ∧
    ‖dX1 U (reebErr U k f) y‖ ≤ C_p * k * E_g ∧
    ‖dX2 U (reebErr U k f) y‖ ≤ C_p * k * E_g ∧
    ‖dX11 U f y‖ ≤ C_p * k * E_g ∧
    ‖dX12 U f y‖ ≤ C_p * k * E_g ∧
    ‖dX21 U f y‖ ≤ C_p * k * E_g ∧
    ‖dX22 U f y‖ ≤ C_p * k * E_g := by
  intro C_p E_g
  have hK_nn : 0 ≤ 2 * U.M₂ + 2 * U.CTr + 4 * U.CTr ^ 2 + 2 * U.CAnti * U.CLip +
      (1 + (U.CAnti * U.δTr) ^ 2) + 1 := by
    have hM := U.M₂_nonneg
    have hC := U.CTr_pos.le
    have hA := U.CAnti_nonneg
    have hL := U.CLip_pos.le
    positivity
  have hCp_nn : 0 ≤ C_p := mul_nonneg hK_nn hCm
  have hEg_nn : 0 ≤ E_g := (Real.exp_pos _).le
  have hk0 : 0 ≤ k := by linarith
  have hsqk_nn : 0 ≤ Real.sqrt k := Real.sqrt_nonneg k
  have hsqk_le_k : Real.sqrt k ≤ k := by
    have hge : 1 ≤ Real.sqrt k := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hk
    calc Real.sqrt k = Real.sqrt k * 1 := (mul_one _).symm
      _ ≤ Real.sqrt k * Real.sqrt k := mul_le_mul_of_nonneg_left hge hsqk_nn
      _ = k := Real.mul_self_sqrt hk0
  by_cases hmem : y ∈ (U.chart q).symm '' Metric.closedBall (0 : ℂ × ℝ) (peakRadius U)
  · obtain ⟨hy_q, hzR, hdist_lip, hdist_4⟩ := distY_le_of_mem_peakSupport U hmem
    set z := U.chart q y
    have hyq_tr : U.distY y q < U.δTr := by linarith [U.δTr_pos]
    have hzt : z ∈ (U.chart q).target := (U.chart q).map_source hy_q
    have hcomp_ev : (fun u ↦ f ((U.chart q).symm u)) =ᶠ[𝓝 z] g := by
      filter_upwards [(U.chart q).open_target.mem_nhds hzt] with u hu
      have hxs : (U.chart q).symm u ∈ (U.chart q).source := (U.chart q).map_target hu
      have hri : U.chart q ((U.chart q).symm u) = u := (U.chart q).toPartialEquiv.right_inv hu
      rw [hfg, liftChartFun_of_mem_source U q g hxs, hri]
    set E_loc := Real.exp (-(k / 8) * eucSq z)
    have hEloc_nn : 0 ≤ E_loc := (Real.exp_pos _).le
    have heuc_dist : U.distY y q ^ 2 / U.CLip ^ 2 ≤ eucSq z := by
      have hsq : U.distY y q ^ 2 ≤ U.CLip ^ 2 * ‖z‖ ^ 2 := by
        have hd_nn : 0 ≤ U.distY y q := norm_nonneg _
        calc U.distY y q ^ 2 ≤ (U.CLip * ‖z‖) ^ 2 := pow_le_pow_left₀ hd_nn hdist_lip 2
          _ = U.CLip ^ 2 * ‖z‖ ^ 2 := mul_pow _ _ _
      have hdiv : U.distY y q ^ 2 / U.CLip ^ 2 ≤ ‖z‖ ^ 2 :=
        (div_le_iff₀ (sq_pos_of_pos U.CLip_pos)).mpr (by linarith)
      exact hdiv.trans (norm_sq_le_eucSq z)
    have hhalf_exp : Real.exp (-(k / 16) * eucSq z) ≤ E_g := by
      apply Real.exp_le_exp.mpr
      dsimp only [decayRate]
      have h := mul_le_mul_of_nonneg_left heuc_dist (by linarith : (0 : ℝ) ≤ k / 16)
      have heq : k / 16 * (U.distY y q ^ 2 / U.CLip ^ 2) =
          1 / (16 * U.CLip ^ 2) * k * U.distY y q ^ 2 := by ring
      linarith
    have hEloc_le_Eg : E_loc ≤ E_g := by
      have h1 : E_loc ≤ Real.exp (-(k / 16) * eucSq z) := by
        apply Real.exp_le_exp.mpr
        have heuc_nn : 0 ≤ eucSq z := (sq_nonneg ‖z‖).trans (norm_sq_le_eucSq z)
        have hkm : 0 ≤ k * eucSq z := mul_nonneg hk0 heuc_nn
        linarith
      exact h1.trans hhalf_exp
    have hsqkz_Eloc : Real.sqrt k * ‖z‖ * E_loc ≤ 2 * E_g := by
      set t := Real.sqrt k * ‖z‖ / 2
      have ht_nn : 0 ≤ t := by positivity
      have ht_le : t ≤ Real.exp (t ^ 2 / 4) := by
        have hq : t ≤ 1 + t ^ 2 / 4 := by
          have hs : 0 ≤ (t / 2 - 1) ^ 2 := sq_nonneg _
          linarith [show (t / 2 - 1) ^ 2 = t ^ 2 / 4 - t + 1 by ring]
        exact hq.trans (by linarith [Real.add_one_le_exp (t ^ 2 / 4)])
      have ht_exp : t * Real.exp (-(k / 16) * eucSq z) ≤ 1 := by
        have hexp_le : Real.exp (-(k / 16) * eucSq z) ≤ Real.exp (-(t ^ 2 / 4)) := by
          apply Real.exp_le_exp.mpr
          have ht2 : t ^ 2 / 4 = (k / 16) * ‖z‖ ^ 2 := by
            dsimp only [t]; rw [div_pow, mul_pow, Real.sq_sqrt hk0]; ring
          rw [ht2]
          have h := mul_le_mul_of_nonneg_left (norm_sq_le_eucSq z) (by linarith : (0 : ℝ) ≤ k / 16)
          linarith
        calc t * Real.exp (-(k / 16) * eucSq z)
            ≤ Real.exp (t ^ 2 / 4) * Real.exp (-(t ^ 2 / 4)) :=
              mul_le_mul ht_le hexp_le (Real.exp_pos _).le (Real.exp_pos _).le
          _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      have hsplit : E_loc = Real.exp (-(k / 16) * eucSq z) * Real.exp (-(k / 16) * eucSq z) := by
        dsimp only [E_loc]; rw [← Real.exp_add]; congr 1; ring
      calc Real.sqrt k * ‖z‖ * E_loc
          = 2 * (t * Real.exp (-(k / 16) * eucSq z)) * Real.exp (-(k / 16) * eucSq z) := by
            rw [hsplit]; dsimp only [t]; ring
        _ ≤ 2 * 1 * E_g :=
            mul_le_mul (mul_le_mul_of_nonneg_left ht_exp (by norm_num)) hhalf_exp
              (Real.exp_pos _).le (by norm_num)
        _ = 2 * E_g := by ring
    obtain ⟨m0, ms1, ms2, mdbar, mR, ms1R, ms2R, m11, m12, m21, m22⟩ := hmod z
    have hcomp_s1 : symHor1 (fun u ↦ f ((U.chart q).symm u)) =ᶠ[𝓝 z] symHor1 g := by
      filter_upwards [hcomp_ev.eventuallyEq_nhds] with u hu
      dsimp only [symHor1_def]; rw [hu.fderiv_eq]
    have hcomp_s2 : symHor2 (fun u ↦ f ((U.chart q).symm u)) =ᶠ[𝓝 z] symHor2 g := by
      filter_upwards [hcomp_ev.eventuallyEq_nhds] with u hu
      dsimp only [symHor2_def]; rw [hu.fderiv_eq]
    have hcomp_R : symReebErr k (fun u ↦ f ((U.chart q).symm u)) =ᶠ[𝓝 z] symReebErr k g := by
      filter_upwards [hcomp_ev.eventuallyEq_nhds] with u hu
      have hval : f ((U.chart q).symm u) = g u := hu.self_of_nhds
      dsimp only [symReebErr_def, symRDeriv_def]; rw [hu.fderiv_eq, hval]
    have hs1_eq : symHor1 (fun u ↦ f ((U.chart q).symm u)) z = symHor1 g z := hcomp_s1.self_of_nhds
    have hs2_eq : symHor2 (fun u ↦ f ((U.chart q).symm u)) z = symHor2 g z := hcomp_s2.self_of_nhds
    have hsR_eq : symReebErr k (fun u ↦ f ((U.chart q).symm u)) z = symReebErr k g z :=
      hcomp_R.self_of_nhds
    have hsdb_eq : symDbar (fun u ↦ f ((U.chart q).symm u)) z = symDbar g z := by
      dsimp only [symDbar_def]; rw [hs1_eq, hs2_eq]
    have hsdel_eq : symDel (fun u ↦ f ((U.chart q).symm u)) z = symDel g z := by
      dsimp only [symDel_def]; rw [hs1_eq, hs2_eq]
    have hs1R_eq : symHor1 (symReebErr k (fun u ↦ f ((U.chart q).symm u))) z =
        symHor1 (symReebErr k g) z := by dsimp only [symHor1_def]; rw [hcomp_R.fderiv_eq]
    have hs2R_eq : symHor2 (symReebErr k (fun u ↦ f ((U.chart q).symm u))) z =
        symHor2 (symReebErr k g) z := by dsimp only [symHor2_def]; rw [hcomp_R.fderiv_eq]
    have hs11_eq : symHor1 (symHor1 (fun u ↦ f ((U.chart q).symm u))) z =
        symHor1 (symHor1 g) z := by dsimp only [symHor1_def]; rw [hcomp_s1.fderiv_eq]
    have hs12_eq : symHor1 (symHor2 (fun u ↦ f ((U.chart q).symm u))) z =
        symHor1 (symHor2 g) z := by dsimp only [symHor1_def]; rw [hcomp_s2.fderiv_eq]
    have hs21_eq : symHor2 (symHor1 (fun u ↦ f ((U.chart q).symm u))) z =
        symHor2 (symHor1 g) z := by dsimp only [symHor2_def]; rw [hcomp_s1.fderiv_eq]
    have hs22_eq : symHor2 (symHor2 (fun u ↦ f ((U.chart q).symm u))) z =
        symHor2 (symHor2 g) z := by dsimp only [symHor2_def]; rw [hcomp_s2.fderiv_eq]
    -- Transition derivative norm bound `‖fderiv ψ 0‖ ≤ U.CTr`
    set ψ := fun u ↦ U.chart q ((U.chart y).symm u)
    have hDψ : ‖fderiv ℝ ψ 0‖ ≤ U.CTr :=
      U.trans_fderiv_le y q hyq_tr 0 (mem_ball_self U.rTr_pos)
    have hcomb_bound : ∀ {v : ℂ × ℝ} {w₁ w₂ : ℂ} {M : ℝ}, ‖v‖ ≤ 1 → 0 ≤ M →
        ‖w₁‖ ≤ M → ‖w₂‖ ≤ M →
        ‖(fderiv ℝ ψ 0 v).1.re • w₁ + (fderiv ℝ ψ 0 v).1.im • w₂‖ ≤ 2 * U.CTr * M := by
      intro v w₁ w₂ M hv hM hw1 hw2
      have hfv : ‖(fderiv ℝ ψ 0 v).1‖ ≤ U.CTr := by
        calc ‖(fderiv ℝ ψ 0 v).1‖ ≤ ‖fderiv ℝ ψ 0 v‖ := norm_fst_le _
          _ ≤ ‖fderiv ℝ ψ 0‖ * ‖v‖ := (fderiv ℝ ψ 0).le_opNorm v
          _ ≤ U.CTr * 1 := mul_le_mul hDψ hv (norm_nonneg v) U.CTr_pos.le
          _ = U.CTr := mul_one _
      have hre : |(fderiv ℝ ψ 0 v).1.re| ≤ U.CTr := (Complex.abs_re_le_norm _).trans hfv
      have him : |(fderiv ℝ ψ 0 v).1.im| ≤ U.CTr := (Complex.abs_im_le_norm _).trans hfv
      calc ‖(fderiv ℝ ψ 0 v).1.re • w₁ + (fderiv ℝ ψ 0 v).1.im • w₂‖
          ≤ ‖(fderiv ℝ ψ 0 v).1.re • w₁‖ + ‖(fderiv ℝ ψ 0 v).1.im • w₂‖ := norm_add_le _ _
        _ = |(fderiv ℝ ψ 0 v).1.re| * ‖w₁‖ + |(fderiv ℝ ψ 0 v).1.im| * ‖w₂‖ := by
            rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
        _ ≤ U.CTr * M + U.CTr * M :=
            add_le_add (mul_le_mul hre hw1 (norm_nonneg _) U.CTr_pos.le)
              (mul_le_mul him hw2 (norm_nonneg _) U.CTr_pos.le)
        _ = 2 * U.CTr * M := by ring
    have hnorm10 : ‖((1 : ℂ), (0 : ℝ))‖ ≤ 1 := by simp [Prod.norm_def]
    have hnormI0 : ‖(Complex.I, (0 : ℝ))‖ ≤ 1 := by simp [Prod.norm_def]
    have hAL_nn : 0 ≤ U.CAnti * U.CLip := mul_nonneg U.CAnti_nonneg U.CLip_pos.le
    have hCm_le_Cp : C_m ≤ C_p := by
      have h1 : 1 ≤ 2 * U.M₂ + 2 * U.CTr + 4 * U.CTr ^ 2 + 2 * U.CAnti * U.CLip +
          (1 + (U.CAnti * U.δTr) ^ 2) + 1 := by
        linarith [U.M₂_nonneg, U.CTr_pos, sq_nonneg U.CTr, sq_nonneg (U.CAnti * U.δTr)]
      calc C_m = 1 * C_m := (one_mul _).symm
        _ ≤ C_p := mul_le_mul_of_nonneg_right h1 hCm
    have h2Ctr_le_Cp : 2 * U.CTr * C_m ≤ C_p := by
      have h1 : 2 * U.CTr ≤ 2 * U.M₂ + 2 * U.CTr + 4 * U.CTr ^ 2 + 2 * U.CAnti * U.CLip +
          (1 + (U.CAnti * U.δTr) ^ 2) + 1 := by
        linarith [U.M₂_nonneg, sq_nonneg U.CTr, sq_nonneg (U.CAnti * U.δTr)]
      exact mul_le_mul_of_nonneg_right h1 hCm
    -- 1. Value bound
    have b0 : ‖f y‖ ≤ C_p * E_g := by
      rw [hfg, liftChartFun_of_mem_source U q g hy_q]
      exact m0.trans (mul_le_mul hCm_le_Cp hEloc_le_Eg hEloc_nn hCp_nn)
    -- 2-3. First horizontal derivatives
    obtain ⟨hd1_eq, hd2_eq⟩ := dX1_dX2_eq_chart U hf hy_q
    have b1 : ‖dX1 U f y‖ ≤ C_p * Real.sqrt k * E_g := by
      rw [hd1_eq, hs1_eq, hs2_eq]
      have h := hcomb_bound hnorm10 (by positivity : 0 ≤ C_m * Real.sqrt k * E_loc) ms1 ms2
      calc ‖(fderiv ℝ ψ 0 (1, 0)).1.re • symHor1 g z +
              (fderiv ℝ ψ 0 (1, 0)).1.im • symHor2 g z‖
          ≤ 2 * U.CTr * (C_m * Real.sqrt k * E_loc) := h
        _ = (2 * U.CTr * C_m) * (Real.sqrt k * E_loc) := by ring
        _ ≤ C_p * (Real.sqrt k * E_g) :=
            mul_le_mul h2Ctr_le_Cp (mul_le_mul_of_nonneg_left hEloc_le_Eg hsqk_nn)
              (mul_nonneg hsqk_nn hEloc_nn) hCp_nn
        _ = C_p * Real.sqrt k * E_g := by ring
    have b2 : ‖dX2 U f y‖ ≤ C_p * Real.sqrt k * E_g := by
      rw [hd2_eq, hs1_eq, hs2_eq]
      have h := hcomb_bound hnormI0 (by positivity : 0 ≤ C_m * Real.sqrt k * E_loc) ms1 ms2
      calc ‖(fderiv ℝ ψ 0 (Complex.I, 0)).1.re • symHor1 g z +
              (fderiv ℝ ψ 0 (Complex.I, 0)).1.im • symHor2 g z‖
          ≤ 2 * U.CTr * (C_m * Real.sqrt k * E_loc) := h
        _ = (2 * U.CTr * C_m) * (Real.sqrt k * E_loc) := by ring
        _ ≤ C_p * (Real.sqrt k * E_g) :=
            mul_le_mul h2Ctr_le_Cp (mul_le_mul_of_nonneg_left hEloc_le_Eg hsqk_nn)
              (mul_nonneg hsqk_nn hEloc_nn) hCp_nn
        _ = C_p * Real.sqrt k * E_g := by ring
    -- 4. O(1) `dbarHor` bound via `delHor_dbarHor_eq_chart` + `sl2_antiholomorphic_bound`
    have b_dbar : ‖dbarHor U f y‖ ≤ C_p * E_g := by
      obtain ⟨_, hdb_eq⟩ := delHor_dbarHor_eq_chart U hf hy_q
      set A : ℂ →L[ℝ] ℂ :=
        (ContinuousLinearMap.fst ℝ ℂ ℝ).comp
          ((fderiv ℝ ψ 0).comp (ContinuousLinearMap.inl ℝ ℂ ℝ))
      set αA : ℂ := (A 1 - Complex.I * A Complex.I) / 2
      set βA : ℂ := (A 1 + Complex.I * A Complex.I) / 2
      have hA_symp : ∀ u v : ℂ, cpxOmega (A u) (A v) = cpxOmega u v := fun u v ↦ by
        have h := transition_horiz_preserves_cpxOmega (U.chart_pullback y) (U.chart_pullback q)
          (U.mem_source y) hy_q (u, 0) (v, 0)
        rw [U.chart_self y] at h
        exact h
      obtain ⟨hg1, hg2, hg12⟩ := U.trans_gram_bound y q hyq_tr
      have hε_nn : 0 ≤ U.CAnti * U.distY y q := mul_nonneg U.CAnti_nonneg (norm_nonneg _)
      obtain ⟨_, _, hβ_le, hα_sub⟩ := sl2_antiholomorphic_bound A hA_symp hε_nn hg1 hg2 hg12
      have hβ_z : ‖βA‖ ≤ U.CAnti * U.CLip * ‖z‖ := by
        calc ‖βA‖ ≤ U.CAnti * U.distY y q := hβ_le
          _ ≤ U.CAnti * (U.CLip * ‖z‖) := mul_le_mul_of_nonneg_left hdist_lip U.CAnti_nonneg
          _ = U.CAnti * U.CLip * ‖z‖ := by ring
      have hα_le : ‖αA‖ ≤ 1 + (U.CAnti * U.δTr) ^ 2 := by
        have h1 : ‖αA‖ - 1 ≤ (U.CAnti * U.distY y q) ^ 2 := (abs_le.mp hα_sub).2
        have h2 : U.CAnti * U.distY y q ≤ U.CAnti * U.δTr :=
          mul_le_mul_of_nonneg_left hyq_tr.le U.CAnti_nonneg
        have h3 : (U.CAnti * U.distY y q) ^ 2 ≤ (U.CAnti * U.δTr) ^ 2 :=
          sq_le_sq' (by linarith [mul_nonneg U.CAnti_nonneg U.δTr_pos.le]) h2
        linarith
      have hdel_le : ‖symDel g z‖ ≤ C_m * Real.sqrt k * E_loc := by
        dsimp only [symDel_def]
        rw [norm_mul, show ‖(1 / 2 : ℂ)‖ = 1 / 2 by simp]
        have htri : ‖symHor1 g z - Complex.I * symHor2 g z‖ ≤
            ‖symHor1 g z‖ + ‖symHor2 g z‖ := by
          calc ‖symHor1 g z - Complex.I * symHor2 g z‖
              ≤ ‖symHor1 g z‖ + ‖Complex.I * symHor2 g z‖ := norm_sub_le _ _
            _ = ‖symHor1 g z‖ + ‖symHor2 g z‖ := by rw [norm_mul, Complex.norm_I, one_mul]
        linarith
      have ht1 : ‖βA * symDel g z‖ ≤ (2 * U.CAnti * U.CLip) * C_m * E_g := by
        rw [norm_mul]
        calc ‖βA‖ * ‖symDel g z‖
            ≤ (U.CAnti * U.CLip * ‖z‖) * (C_m * Real.sqrt k * E_loc) :=
              mul_le_mul hβ_z hdel_le (norm_nonneg _)
                (mul_nonneg (mul_nonneg U.CAnti_nonneg U.CLip_pos.le) (norm_nonneg z))
          _ = (U.CAnti * U.CLip * C_m) * (Real.sqrt k * ‖z‖ * E_loc) := by ring
          _ ≤ (U.CAnti * U.CLip * C_m) * (2 * E_g) :=
              mul_le_mul_of_nonneg_left hsqkz_Eloc (by positivity)
          _ = (2 * U.CAnti * U.CLip) * C_m * E_g := by ring
      have ht2 : ‖starRingEnd ℂ αA * symDbar g z‖ ≤
          (1 + (U.CAnti * U.δTr) ^ 2) * C_m * E_g := by
        rw [norm_mul, Complex.norm_conj]
        calc ‖αA‖ * ‖symDbar g z‖
            ≤ (1 + (U.CAnti * U.δTr) ^ 2) * (C_m * E_loc) :=
              mul_le_mul hα_le mdbar (norm_nonneg _) (by positivity)
          _ ≤ (1 + (U.CAnti * U.δTr) ^ 2) * (C_m * E_g) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hEloc_le_Eg hCm) (by positivity)
          _ = (1 + (U.CAnti * U.δTr) ^ 2) * C_m * E_g := by ring
      have hsum_le : ((2 * U.CAnti * U.CLip) + (1 + (U.CAnti * U.δTr) ^ 2)) * C_m ≤ C_p := by
        have h1 : 2 * U.CAnti * U.CLip + (1 + (U.CAnti * U.δTr) ^ 2) ≤
            2 * U.M₂ + 2 * U.CTr + 4 * U.CTr ^ 2 + 2 * U.CAnti * U.CLip +
            (1 + (U.CAnti * U.δTr) ^ 2) + 1 := by
          linarith [U.M₂_nonneg, U.CTr_pos, sq_nonneg U.CTr]
        exact mul_le_mul_of_nonneg_right h1 hCm
      rw [hdb_eq, hsdel_eq, hsdb_eq]
      calc ‖βA * symDel g z + starRingEnd ℂ αA * symDbar g z‖
          ≤ ‖βA * symDel g z‖ + ‖starRingEnd ℂ αA * symDbar g z‖ := norm_add_le _ _
        _ ≤ ((2 * U.CAnti * U.CLip) + (1 + (U.CAnti * U.δTr) ^ 2)) * C_m * E_g := by linarith
        _ ≤ C_p * E_g := mul_le_mul_of_nonneg_right hsum_le hEg_nn
    -- 5. Reeb defect bound
    have bR : ‖reebErr U k f y‖ ≤ C_p * Real.sqrt k * E_g := by
      have hre : reebErr U k f y = symReebErr k g z := by
        dsimp only [reebErr_def]
        rw [dReeb_eq_symRDeriv U hf hy_q, ← hsR_eq]
        dsimp only [symReebErr_def]
        have hli_q : (U.chart q).symm z = y := (U.chart q).toPartialEquiv.left_inv hy_q
        rw [hli_q]
      rw [hre]
      calc ‖symReebErr k g z‖ ≤ C_m * Real.sqrt k * E_loc := mR
        _ = C_m * (Real.sqrt k * E_loc) := by ring
        _ ≤ C_p * (Real.sqrt k * E_g) :=
            mul_le_mul hCm_le_Cp (mul_le_mul_of_nonneg_left hEloc_le_Eg hsqk_nn)
              (mul_nonneg hsqk_nn hEloc_nn) hCp_nn
        _ = C_p * Real.sqrt k * E_g := by ring
    -- 6-7. Horizontal derivatives of `reebErr`
    obtain ⟨hd1R_eq, hd2R_eq⟩ := dX1_dX2_reebErr_eq_chart U k hf hy_q
    have b1R : ‖dX1 U (reebErr U k f) y‖ ≤ C_p * k * E_g := by
      rw [hd1R_eq, hs1R_eq, hs2R_eq]
      have h := hcomb_bound hnorm10 (by positivity : 0 ≤ C_m * k * E_loc) ms1R ms2R
      calc ‖(fderiv ℝ ψ 0 (1, 0)).1.re • symHor1 (symReebErr k g) z +
              (fderiv ℝ ψ 0 (1, 0)).1.im • symHor2 (symReebErr k g) z‖
          ≤ 2 * U.CTr * (C_m * k * E_loc) := h
        _ = (2 * U.CTr * C_m) * (k * E_loc) := by ring
        _ ≤ C_p * (k * E_g) :=
            mul_le_mul h2Ctr_le_Cp (mul_le_mul_of_nonneg_left hEloc_le_Eg hk0)
              (mul_nonneg hk0 hEloc_nn) hCp_nn
        _ = C_p * k * E_g := by ring
    have b2R : ‖dX2 U (reebErr U k f) y‖ ≤ C_p * k * E_g := by
      rw [hd2R_eq, hs1R_eq, hs2R_eq]
      have h := hcomb_bound hnormI0 (by positivity : 0 ≤ C_m * k * E_loc) ms1R ms2R
      calc ‖(fderiv ℝ ψ 0 (Complex.I, 0)).1.re • symHor1 (symReebErr k g) z +
              (fderiv ℝ ψ 0 (Complex.I, 0)).1.im • symHor2 (symReebErr k g) z‖
          ≤ 2 * U.CTr * (C_m * k * E_loc) := h
        _ = (2 * U.CTr * C_m) * (k * E_loc) := by ring
        _ ≤ C_p * (k * E_g) :=
            mul_le_mul h2Ctr_le_Cp (mul_le_mul_of_nonneg_left hEloc_le_Eg hk0)
              (mul_nonneg hk0 hEloc_nn) hCp_nn
        _ = C_p * k * E_g := by ring
    -- 8-11. Iterated second horizontal derivatives via `norm_dXij_le_of_chart`
    obtain ⟨h11, h12, h21, h22⟩ := norm_dXij_le_of_chart U hf hyq_tr (M₂h := C_m * k * E_loc)
      (by positivity : 0 ≤ C_m * Real.sqrt k * E_loc)
      (by rwa [hs1_eq]) (by rwa [hs2_eq])
      (by rwa [hs11_eq]) (by rwa [hs12_eq]) (by rwa [hs21_eq]) (by rwa [hs22_eq])
    have h2nd_le : 2 * (U.M₂ + U.CTr) * (C_m * Real.sqrt k * E_loc) +
        4 * U.CTr ^ 2 * (C_m * k * E_loc) ≤ C_p * k * E_g := by
      have h1 : 2 * (U.M₂ + U.CTr) * (C_m * Real.sqrt k * E_loc) ≤
          2 * (U.M₂ + U.CTr) * (C_m * k * E_loc) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsqk_le_k hCm) hEloc_nn)
          (by linarith [U.M₂_nonneg, U.CTr_pos])
      have hc : (2 * (U.M₂ + U.CTr) + 4 * U.CTr ^ 2) * C_m ≤ C_p := by
        have h2 : 2 * (U.M₂ + U.CTr) + 4 * U.CTr ^ 2 ≤
            2 * U.M₂ + 2 * U.CTr + 4 * U.CTr ^ 2 + 2 * U.CAnti * U.CLip +
            (1 + (U.CAnti * U.δTr) ^ 2) + 1 := by
          linarith [sq_nonneg (U.CAnti * U.δTr)]
        exact mul_le_mul_of_nonneg_right h2 hCm
      calc 2 * (U.M₂ + U.CTr) * (C_m * Real.sqrt k * E_loc) +
            4 * U.CTr ^ 2 * (C_m * k * E_loc)
          ≤ ((2 * (U.M₂ + U.CTr) + 4 * U.CTr ^ 2) * C_m) * (k * E_loc) := by linarith
        _ ≤ C_p * (k * E_g) :=
            mul_le_mul hc (mul_le_mul_of_nonneg_left hEloc_le_Eg hk0)
              (mul_nonneg hk0 hEloc_nn) hCp_nn
        _ = C_p * k * E_g := by ring
    exact ⟨b0, b1, b2, b_dbar, bR, b1R, b2R,
      h11.trans h2nd_le, h12.trans h2nd_le, h21.trans h2nd_le, h22.trans h2nd_le⟩
  · have hev : f =ᶠ[𝓝 y] fun _ ↦ (0 : ℂ) := by
      rw [hfg]
      exact liftChartFun_eventuallyEq_zero_of_not_mem_peakSupport U q hsupp hmem
    obtain ⟨z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10⟩ :=
      global_derivs_zero_of_eventuallyEq_zero U (k := k) hev
    rw [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, norm_zero]
    exact ⟨by positivity, by positivity, by positivity, by positivity, by positivity,
      by positivity, by positivity, by positivity, by positivity, by positivity, by positivity⟩

/-- Uniform global Gaussian decay bounds for both `peak0 U k q` and `peak1 U k q` and all
their first/second horizontal derivatives, `dbarHor` (at order `O(1)`), and Reeb defect
derivatives on `Y`. -/
theorem exists_peak_estimates :
    ∃ C_p : ℝ, 0 < C_p ∧ ∀ {k : ℝ}, 1 ≤ k → ∀ q y : Y,
      let E := Real.exp (-decayRate U * k * U.distY y q ^ 2)
      (‖peak0 U k q y‖ ≤ C_p * E ∧
       ‖dX1 U (peak0 U k q) y‖ ≤ C_p * Real.sqrt k * E ∧
       ‖dX2 U (peak0 U k q) y‖ ≤ C_p * Real.sqrt k * E ∧
       ‖dbarHor U (peak0 U k q) y‖ ≤ C_p * E ∧
       ‖reebErr U k (peak0 U k q) y‖ ≤ C_p * Real.sqrt k * E ∧
       ‖dX1 U (reebErr U k (peak0 U k q)) y‖ ≤ C_p * k * E ∧
       ‖dX2 U (reebErr U k (peak0 U k q)) y‖ ≤ C_p * k * E ∧
       ‖dX11 U (peak0 U k q) y‖ ≤ C_p * k * E ∧
       ‖dX12 U (peak0 U k q) y‖ ≤ C_p * k * E ∧
       ‖dX21 U (peak0 U k q) y‖ ≤ C_p * k * E ∧
       ‖dX22 U (peak0 U k q) y‖ ≤ C_p * k * E) ∧
      (‖peak1 U k q y‖ ≤ C_p * E ∧
       ‖dX1 U (peak1 U k q) y‖ ≤ C_p * Real.sqrt k * E ∧
       ‖dX2 U (peak1 U k q) y‖ ≤ C_p * Real.sqrt k * E ∧
       ‖dbarHor U (peak1 U k q) y‖ ≤ C_p * E ∧
       ‖reebErr U k (peak1 U k q) y‖ ≤ C_p * Real.sqrt k * E ∧
       ‖dX1 U (reebErr U k (peak1 U k q)) y‖ ≤ C_p * k * E ∧
       ‖dX2 U (reebErr U k (peak1 U k q)) y‖ ≤ C_p * k * E ∧
       ‖dX11 U (peak1 U k q) y‖ ≤ C_p * k * E ∧
       ‖dX12 U (peak1 U k q) y‖ ≤ C_p * k * E ∧
       ‖dX21 U (peak1 U k q) y‖ ≤ C_p * k * E ∧
       ‖dX22 U (peak1 U k q) y‖ ≤ C_p * k * E) := by
  obtain ⟨C_m, hCm, hmod⟩ := exists_peakModel_bounds (peakRadius_pos U) (peakRadius_le_one U)
  set K := 2 * U.M₂ + 2 * U.CTr + 4 * U.CTr ^ 2 + 2 * U.CAnti * U.CLip +
    (1 + (U.CAnti * U.δTr) ^ 2) + 1
  have hK_pos : 0 < K := by
    have hM := U.M₂_nonneg; have hC := U.CTr_pos
    have hA := U.CAnti_nonneg; have hL := U.CLip_pos
    positivity
  have hCm_pos : 0 < C_m := by linarith
  refine ⟨K * C_m, mul_pos hK_pos hCm_pos, fun {k} hk q y ↦ ⟨?_, ?_⟩⟩
  · exact transfer_single_peak_bounds U (contMDiff_peak0 U k q) rfl
      (fun _ hz ↦ peakModel0_eq_zero_of_eucSq_ge (peakRadius_pos U) k hz) hCm_pos.le hk
      (fun z ↦ (hmod hk z).1)
  · exact transfer_single_peak_bounds U (contMDiff_peak1 U k q) rfl
      (fun _ hz ↦ peakModel1_eq_zero_of_eucSq_ge (peakRadius_pos U) k hz) hCm_pos.le hk
      (fun z ↦ (hmod hk z).2)

end GlobalPeaks

end PaperLib.Contact
