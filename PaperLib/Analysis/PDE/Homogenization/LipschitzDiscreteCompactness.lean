/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.LipschitzMaxwellRegularity.DomainGeometry.BoundaryChart
public import PaperLib.Analysis.PDE.Homogenization.DifferenceOperators
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.Topology.MetricSpace.Bounded
public import TauCeti.Analysis.Sobolev.W1p.Restriction
public import TauCeti.Analysis.Sobolev.W1p.Zero

import PaperLib.Analysis.EllipticBoundarySystems.DomainRegularity
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Geometry.Euclidean.Volume.Measure
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Hausdorff
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.Bases
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Topology.MetricSpace.ProperSpace.Real
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Topology.Sequences
import Mathlib.Topology.UniformSpace.HeineCantor
import TauCeti.Analysis.Sobolev.LipschitzDomain.Trace.Basic
import TauCeti.Analysis.Sobolev.W1p.CompactSupport
import TauCeti.Analysis.Sobolev.W1p.MeasurePreserving
import TauCeti.Analysis.Sobolev.W1p.Multiplication
import TauCeti.Geometry.Euclidean.Volume.Measure
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Function.Lp.Translation
import TauCeti.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Measure, Zero-Trace, and Weak Compactness on Bounded Lipschitz Domains

Dimension-general ($d \ge 1$) geometric measure, interior-cone lattice-to-continuum comparison,
zero-extension Sobolev trace characterization, and separable Hilbert sequential weak compactness
results on bounded Lipschitz domains $Q \subseteq \mathbb{R}^d$.

## Main results

* `PaperLib.EllipticHomogenization.volume_frontier_eq_zero_of_isBoundedLipschitzDomain`: the
  frontier of a bounded Lipschitz domain in $\mathbb{R}^d$ ($d \ge 1$) has Lebesgue measure zero.
* `exists_discreteL2NormSq_le_mul_setIntegral_of_isBoundedLipschitzDomain` (in
  `PaperLib.EllipticHomogenization`): scale-uniform comparison between the discrete
  $L^2(Q_\varepsilon)$ norm and the continuum $L^2(Q)$ norm of the piecewise-constant mesh
  extension via an inward Euclidean cone.
* `PaperLib.EllipticHomogenization.mem_w1p0Submodule_of_top_ae_eq_zero_compl`: a whole-space
  $W^{1,2}(\mathbb{R}^d)$ function vanishing almost everywhere outside a bounded Lipschitz
  domain $Q$ restricts to an element of $W^{1,2}_0(Q)$.
* `PaperLib.EllipticHomogenization.exists_subseq_weak_tendsto_of_bdd`: every bounded sequence in
  a separable real Hilbert space has a weakly convergent subsequence.

## References

* L. C. Evans, *Partial Differential Equations*, 2nd ed., §5.5, American Mathematical Society, 2010.
* S. M. Kozlov, *Averaging of difference schemes*, Math. USSR-Sb. 57(2), 351--369, 1987.
* A. Piatnitski and E. Remy, *Homogenization of elliptic difference operators*, SIAM J. Math.
  Anal. 33(1), 53--83, 2001.

All results are proved under standard Lean axioms.
-/

public section

open EllipticHomogenization

namespace PaperLib.EllipticHomogenization

noncomputable section

open Filter Function MeasureTheory Set TauCeti TopologicalSpace
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace NNReal Pointwise Topology

/-! ### 1. Zero Lebesgue measure of the frontier of a bounded Lipschitz domain -/

/-- The topological frontier of a bounded Lipschitz domain in $\mathbb{R}^d$ ($d \ge 1$) has
zero $d$-dimensional Lebesgue measure. -/
theorem volume_frontier_eq_zero_of_isBoundedLipschitzDomain {d : ℕ} [NeZero d]
    {Q : Set (EuclideanSpace ℝ (Fin d))} (hQ : IsBoundedLipschitzDomain Q) :
    volume (frontier Q) = 0 := by
  have hlt : μHE[d - 1] (frontier Q) < ⊤ := by
    have hsurf := TauCeti.PDE.euclideanSurfaceMeasure_frontier_lt_top_of_isBoundedLipschitzDomain hQ
    rwa [TauCeti.PDE.euclideanSurfaceMeasure_apply Q isClosed_frontier.measurableSet,
      inter_self] at hsurf
  have hd_lt : d - 1 < d := Nat.sub_lt (NeZero.pos d) zero_lt_one
  have hzero : μHE[d] (frontier Q) = 0 :=
    (Measure.euclideanHausdorffMeasure_zero_or_top hd_lt (frontier Q)).resolve_right hlt.ne
  rwa [EuclideanSpace.euclideanHausdorffMeasure_eq_volume d] at hzero

/-! ### 2. Inward-cone discrete-to-continuum $L^2$ comparison -/

private lemma measurableSet_gridCell_local {d : ℕ} (ε : ℝ) (k : Fin d → ℤ) :
    MeasurableSet (gridCell ε k) := by
  rw [show gridCell ε k = ⋂ r : Fin d, (fun x : EuclideanSpace ℝ (Fin d) ↦ x r) ⁻¹'
      Set.Ico (ε * (k r : ℝ) - ε / 2) (ε * (k r : ℝ) + ε / 2) by ext x; simp [mem_gridCell]]
  exact MeasurableSet.iInter fun r ↦
    (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) r).measurable measurableSet_Ico

private lemma ball_subset_gridCell {d : ℕ} {ε : ℝ} {k : Fin d → ℤ} :
    Metric.ball (gridPoint ε k) (ε / 2) ⊆ gridCell ε k := by
  intro v hv r
  rw [Metric.mem_ball, dist_eq_norm] at hv
  have hcoord : |v r - ε * (k r : ℝ)| < ε / 2 := by
    have hle := PiLp.norm_apply_le (v - gridPoint ε k) r
    simpa only [PiLp.sub_apply, gridPoint_apply, Real.norm_eq_abs] using hle.trans_lt hv
  exact ⟨by linarith [(abs_lt.mp hcoord).1], by linarith [(abs_lt.mp hcoord).2]⟩

private lemma exists_frontier_on_segment {d : ℕ} {Q : Set (EuclideanSpace ℝ (Fin d))}
    (hQ_open : IsOpen Q) {x w : EuclideanSpace ℝ (Fin d)} (hx : x ∈ Q) (hw : w ∉ Q) :
    ∃ z ∈ frontier Q, ‖z - x‖ ≤ ‖w - x‖ := by
  let γ : ℝ → EuclideanSpace ℝ (Fin d) := fun t ↦ x + t • (w - x)
  have hγ_cont : Continuous γ :=
    continuous_const.add (continuous_id.smul continuous_const)
  let S : Set ℝ := {t ∈ Icc (0 : ℝ) 1 | γ t ∉ Q}
  have hS_ne : S.Nonempty := ⟨1, ⟨by norm_num, le_rfl⟩, by simpa [γ] using hw⟩
  have hS_bdd : BddBelow S := ⟨0, fun t ht ↦ ht.1.1⟩
  have hS_closed : IsClosed S := isClosed_Icc.inter (hQ_open.isClosed_compl.preimage hγ_cont)
  let t₀ : ℝ := sInf S
  have ht₀_mem : t₀ ∈ S := hS_closed.csInf_mem hS_ne hS_bdd
  have ht₀_pos : 0 < t₀ := by
    have h0_not : (0 : ℝ) ∉ S := fun h ↦ h.2 (by simpa [γ] using hx)
    exact lt_of_le_of_ne ht₀_mem.1.1 fun h ↦ h0_not (h ▸ ht₀_mem)
  refine ⟨γ t₀, ⟨?_, ?_⟩, ?_⟩
  · rw [Metric.mem_closure_iff]
    intro δ hδ
    have hcont_at : ContinuousAt γ t₀ := hγ_cont.continuousAt
    obtain ⟨η, hη_pos, hη⟩ := Metric.continuousAt_iff.mp hcont_at δ hδ
    let s : ℝ := max 0 (t₀ - min (t₀ / 2) (η / 2))
    have hs_ge0 : 0 ≤ s := le_max_left _ _
    have hs_lt : s < t₀ :=
      max_lt ht₀_pos (by linarith [lt_min (half_pos ht₀_pos) (half_pos hη_pos)])
    have hs_le1 : s ≤ 1 := hs_lt.le.trans ht₀_mem.1.2
    have hs_in : γ s ∈ Q := by
      by_contra hnot
      exact hs_lt.not_ge (csInf_le hS_bdd ⟨⟨hs_ge0, hs_le1⟩, hnot⟩)
    refine ⟨γ s, hs_in, ?_⟩
    rw [dist_comm]
    refine hη ?_
    rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hs_lt.le), neg_sub]
    have hle : t₀ - min (t₀ / 2) (η / 2) ≤ s := le_max_right _ _
    linarith [min_le_right (t₀ / 2) (η / 2)]
  · rw [hQ_open.interior_eq]; exact ht₀_mem.2
  · simp only [γ, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos ht₀_pos]
    exact mul_le_of_le_one_left (norm_nonneg _) ht₀_mem.1.2

private lemma continuous_tangentialCoord_local (d : ℕ) :
    Continuous (@tangentialCoord d) := by
  have hlip : LipschitzWith 1 (@tangentialCoord d) :=
    LipschitzWith.of_dist_le_mul fun a b ↦ by
      rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm]
      have hsub : tangentialCoord a - tangentialCoord b = tangentialCoord (a - b) := by
        ext i; simp
      rw [hsub]
      exact norm_tangentialCoord_le (a - b)
  exact hlip.continuous

private def inwardCone (d : ℕ) (M : ℝ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {u | ‖u‖ < 1 / 2 ∧ M * ‖tangentialCoord u‖ < verticalCoord u}

private lemma isOpen_inwardCone (d : ℕ) (M : ℝ) : IsOpen (inwardCone d M) :=
  (isOpen_lt continuous_norm continuous_const).inter
    (isOpen_lt (continuous_const.mul (continuous_norm.comp (continuous_tangentialCoord_local d)))
      (continuous_verticalCoord d))

private lemma volume_inwardCone_ne_top (d : ℕ) (M : ℝ) :
    volume (inwardCone d M) ≠ ⊤ := by
  refine ne_top_of_le_ne_top
    (measure_ball_lt_top (μ := (volume : Measure (EuclideanSpace ℝ (Fin d))))
      (x := (0 : EuclideanSpace ℝ (Fin d))) (r := 1 / 2)).ne ?_
  refine measure_mono fun u hu ↦ ?_
  rw [Metric.mem_ball, dist_zero_right]
  exact hu.1

private lemma volume_real_inwardCone_pos {d : ℕ} (hd : 0 < d) (M : ℝ) :
    0 < volume.real (inwardCone d M) := by
  have hne : (inwardCone d M).Nonempty := by
    refine ⟨@euclideanSplitJoin d 0 (1 / 4), ?_, ?_⟩
    · have hsq : ‖@euclideanSplitJoin d 0 (1 / 4)‖ ^ 2 = (1 / 4 : ℝ) ^ 2 := by
        rw [norm_sq_euclideanSplitJoin hd]; simp
      nlinarith [norm_nonneg (@euclideanSplitJoin d 0 (1 / 4))]
    · rw [tangentialCoord_euclideanSplitJoin, verticalCoord_euclideanSplitJoin hd]
      simp
  exact ENNReal.toReal_pos ((isOpen_inwardCone d M).measure_pos volume hne).ne'
    (volume_inwardCone_ne_top d M)

private lemma volume_rigid_smul_inwardCone {d : ℕ} (M : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (R : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))
    {ε : ℝ} (hε : 0 < ε) :
    volume ((fun u ↦ x + R u) '' (ε • inwardCone d M)) =
      ENNReal.ofReal (ε ^ d * volume.real (inwardCone d M)) := by
  let K₀ := inwardCone d M
  let T : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun u ↦ x + R u
  have hmp : MeasurePreserving T volume volume :=
    (measurePreserving_add_left volume x).comp R.measurePreserving
  have hinj : Injective T := (add_right_injective x).comp R.injective
  have hpre : T ⁻¹' (T '' (ε • K₀)) = ε • K₀ := Set.preimage_image_eq _ hinj
  have himg_meas : MeasurableSet (T '' (ε • K₀)) := by
    let e : EuclideanSpace ℝ (Fin d) ≃ₜ EuclideanSpace ℝ (Fin d) :=
      R.toHomeomorph.trans (Homeomorph.addLeft x)
    exact (e.isOpenMap _ ((isOpen_inwardCone d M).smul₀ hε.ne')).measurableSet
  rw [← hmp.measure_preimage himg_meas.nullMeasurableSet, hpre,
    Measure.addHaar_smul volume ε K₀, finrank_euclideanSpace_fin,
    abs_of_pos (pow_pos hε d), ENNReal.ofReal_mul (pow_nonneg hε.le d), Measure.real,
    ENNReal.ofReal_toReal (volume_inwardCone_ne_top d M)]

private lemma volume_inter_gridCell_ge_of_hasLipschitzBoundary {d : ℕ}
    {Q : Set (EuclideanSpace ℝ (Fin d))} {r₀ M : ℝ} (hL : HasLipschitzBoundary r₀ M Q)
    {ε : ℝ} (hε : 0 < ε) (hε_lt : ε < r₀ / 2) {k : Fin d → ℤ} (hk : k ∈ discreteGrid Q ε) :
    ENNReal.ofReal (ε ^ d * volume.real (inwardCone d M)) ≤ volume (Q ∩ gridCell ε k) := by
  rcases hasLipschitzBoundary_iff.mp hL with ⟨hd, hr₀, hM, hopen, hcharts⟩
  let K₀ := inwardCone d M
  let x : EuclideanSpace ℝ (Fin d) := gridPoint ε k
  have hxQ : x ∈ Q := hk
  by_cases hball : Metric.ball x (ε / 2) ⊆ Q
  · have hsub : (fun u ↦ x + LinearIsometryEquiv.refl ℝ _ u) '' (ε • K₀) ⊆ Q ∩ gridCell ε k := by
      rintro _ ⟨v, ⟨u, huK, rfl⟩, rfl⟩
      have hball_mem : x + ε • u ∈ Metric.ball x (ε / 2) := by
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
          abs_of_pos hε]
        nlinarith [huK.1]
      exact ⟨hball hball_mem, ball_subset_gridCell hball_mem⟩
    exact (volume_rigid_smul_inwardCone M x (LinearIsometryEquiv.refl ℝ _) hε).symm.trans_le
      (measure_mono hsub)
  · rw [Set.not_subset] at hball
    obtain ⟨w, hw_ball, hw_notQ⟩ := hball
    obtain ⟨z, hz_fr, hz_le⟩ := exists_frontier_on_segment hopen hxQ hw_notQ
    have hxz : ‖x - z‖ < ε / 2 := by
      rw [norm_sub_rev]
      exact hz_le.trans_lt (by simpa [Metric.mem_ball, dist_eq_norm] using hw_ball)
    obtain ⟨C, hC_cent, -, hC_lip, hC_match⟩ := hcharts z hz_fr
    let y : EuclideanSpace ℝ (Fin d) := C.toCoord x
    have hy_norm : ‖y‖ < ε / 2 := by
      simpa only [y, BoundaryGraphChart.toCoord_apply, hC_cent, C.rotation.norm_map] using hxz
    have hy_cyl : y ∈ boundaryCylinder d r₀ M :=
      C.toCoord_mem_boundaryCylinder_of_mem_ball hr₀ hM.le (by
        rw [Metric.mem_ball, dist_eq_norm, hC_cent]; exact hxz.trans (by linarith))
    have hy_above : C.profile (tangentialCoord y) < verticalCoord y := by
      have hm : y ∈ C.toCoord '' Q ∩ boundaryCylinder d r₀ M := ⟨⟨x, hxQ, rfl⟩, hy_cyl⟩
      rw [(BoundaryGraphChart.matchesCylinder_iff.mp hC_match).1] at hm
      exact hm.2
    have hsub : (fun u ↦ x + C.rotation.symm u) '' (ε • K₀) ⊆ Q ∩ gridCell ε k := by
      rintro _ ⟨v, ⟨u, huK, rfl⟩, rfl⟩
      have hv_norm : ‖ε • u‖ < ε / 2 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hε]; nlinarith [huK.1]
      have hmem_ball : x + C.rotation.symm (ε • u) ∈ Metric.ball x (ε / 2) := by
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, C.rotation.symm.norm_map]
        exact hv_norm
      refine ⟨?_, ball_subset_gridCell hmem_ball⟩
      have hfrom : C.fromCoord (y + ε • u) = x + C.rotation.symm (ε • u) := by
        rw [BoundaryGraphChart.fromCoord_apply, map_add, ← add_assoc]
        congr 1
        simpa only [BoundaryGraphChart.fromCoord_apply] using C.fromCoord_toCoord x
      have hyu_norm : ‖y + ε • u‖ < r₀ :=
        (norm_add_le y (ε • u)).trans_lt (by linarith)
      have hyu_cyl : y + ε • u ∈ boundaryCylinder d r₀ M := by
        have hv_le : |verticalCoord (y + ε • u)| ≤ ‖y + ε • u‖ := by
          simpa [verticalCoord_apply_of_pos hd] using
            PiLp.norm_apply_le (y + ε • u) ⟨d - 1, Nat.sub_lt hd zero_lt_one⟩
        exact mem_boundaryCylinder.mpr ⟨(norm_tangentialCoord_le _).trans_lt hyu_norm,
          hv_le.trans_lt (hyu_norm.trans_le (by nlinarith))⟩
      have htan_smul : tangentialCoord (ε • u) = ε • tangentialCoord u := by ext i; simp
      have hvert_smul : verticalCoord (ε • u) = ε * verticalCoord u := by
        simp [verticalCoord_apply_of_pos hd]
      have hlip_u : C.profile (tangentialCoord (y + ε • u)) - C.profile (tangentialCoord y) ≤
          M * (ε * ‖tangentialCoord u‖) := by
        have h1 := (le_abs_self _).trans (hC_lip (tangentialCoord (y + ε • u)) (tangentialCoord y))
        refine h1.trans_eq ?_
        rw [tangentialCoord_add, add_sub_cancel_left, htan_smul, norm_smul, Real.norm_eq_abs,
          abs_of_pos hε]
      have habove : C.profile (tangentialCoord (y + ε • u)) < verticalCoord (y + ε • u) := by
        rw [verticalCoord_add, hvert_smul]
        have hstrict : M * (ε * ‖tangentialCoord u‖) < ε * verticalCoord u := by
          nlinarith [huK.2]
        linarith
      have hmemQ : y + ε • u ∈ C.toCoord '' Q ∩ boundaryCylinder d r₀ M := by
        rw [(BoundaryGraphChart.matchesCylinder_iff.mp hC_match).1]; exact ⟨hyu_cyl, habove⟩
      dsimp only
      rw [← hfrom]
      exact (C.mem_image_toCoord).mp hmemQ.1
    exact (volume_rigid_smul_inwardCone M x C.rotation.symm hε).symm.trans_le (measure_mono hsub)

/-- On any bounded Lipschitz domain $Q \subseteq \mathbb{R}^d$ ($d \ge 1$), the discrete
$L^2(Q_\varepsilon)$ norm of any grid function $g : \mathbb{Z}^d \to \mathbb{R}$ is uniformly
controlled by the continuum $L^2(Q)$ norm of its piecewise-constant mesh extension for all
sufficiently small $\varepsilon > 0$. -/
theorem exists_discreteL2NormSq_le_mul_setIntegral_of_isBoundedLipschitzDomain {d : ℕ} [NeZero d]
    {Q : Set (EuclideanSpace ℝ (Fin d))} (hQ : IsBoundedLipschitzDomain Q) :
    ∃ (C ε₀ : ℝ), 0 < C ∧ 0 < ε₀ ∧
      ∀ {ε : ℝ} (hε : 0 < ε), ε < ε₀ → ∀ g : (Fin d → ℤ) → ℝ,
        discreteL2NormSq Q (isBoundedLipschitzDomain_iff.mp hQ).1 ε hε g ≤
          C * ∫ x in Q, (meshExtend ε g x) ^ 2 := by
  rcases isBoundedLipschitzDomain_iff.mp hQ with ⟨hbdd, r₀, M, hL⟩
  rcases hasLipschitzBoundary_iff.mp hL with ⟨_, hr₀, _, hopen, _⟩
  have hK₀_pos : 0 < volume.real (inwardCone d M) := volume_real_inwardCone_pos (NeZero.pos d) M
  have hcell_ge : ∀ {ε : ℝ}, 0 < ε → ε < r₀ / 2 → ∀ {k : Fin d → ℤ},
      k ∈ discreteGrid Q ε →
      ENNReal.ofReal (ε ^ d * volume.real (inwardCone d M)) ≤ volume (Q ∩ gridCell ε k) :=
    fun {_} hε hε_lt {_} hk ↦ volume_inter_gridCell_ge_of_hasLipschitzBoundary hL hε hε_lt hk
  let K₀ : Set (EuclideanSpace ℝ (Fin d)) := inwardCone d M
  refine ⟨(volume.real K₀)⁻¹, r₀ / 2, inv_pos.mpr hK₀_pos, half_pos hr₀, fun {ε} hε hε_lt g ↦ ?_⟩
  let S := discreteGridFinset Q hbdd hε
  have hQ_fin : volume Q < ⊤ := hbdd.measure_lt_top
  have hcell_fin : ∀ k : Fin d → ℤ, volume (Q ∩ gridCell ε k) ≠ ⊤ := fun k ↦
    ne_top_of_le_ne_top hQ_fin.ne (measure_mono inter_subset_left)
  have hint_Q : IntegrableOn (fun x ↦ (meshExtend ε g x) ^ 2) Q volume := by
    have hmem : MemLp (meshExtend ε g) 2 (volume.restrict Q) := by
      obtain ⟨R, hR⟩ := hbdd.subset_closedBall (0 : EuclideanSpace ℝ (Fin d))
      let B : ℤ := ⌈(max R 0 + ε) / ε⌉
      have hfin : Set.Finite (Set.univ.pi fun _ : Fin d ↦ Set.Icc (-B) B) :=
        Set.Finite.pi fun _ ↦ Set.finite_Icc (-B) B
      have : IsFiniteMeasure (volume.restrict Q) := ⟨by simp [hQ_fin]⟩
      refine MemLp.of_bound (measurable_meshExtend ε g).aestronglyMeasurable
        (∑ k ∈ hfin.toFinset, |g k|) (ae_restrict_of_forall_mem hopen.measurableSet fun x hx ↦ ?_)
      have hmemS : meshIndex ε x ∈ hfin.toFinset := hfin.mem_toFinset.mpr fun r _ ↦ by
        have hx_norm : ‖x‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hR hx
        have hxr : |x r| ≤ max R 0 := by
          simpa only [Real.norm_eq_abs] using
            (PiLp.norm_apply_le x r).trans (hx_norm.trans (le_max_left R 0))
        have hB_ge : (max R 0 + ε) / ε ≤ (B : ℝ) := Int.le_ceil _
        have hup : (meshIndex ε x r : ℝ) ≤ (B : ℝ) := (Int.floor_le _).trans <| le_trans (by
          rw [show x r / ε + 1 / 2 = (x r + ε / 2) / ε by field_simp [hε.ne']]
          exact div_le_div_of_nonneg_right (by linarith [(abs_le.mp hxr).2]) hε.le) hB_ge
        have hlow : -(B : ℝ) ≤ (meshIndex ε x r : ℝ) := le_trans (by
          calc -(B : ℝ) ≤ -(max R 0 + ε) / ε := (neg_le_neg hB_ge).trans_eq (neg_div _ _).symm
            _ ≤ (x r - ε / 2) / ε :=
              div_le_div_of_nonneg_right (by linarith [(abs_le.mp hxr).1]) hε.le
            _ = x r / ε + 1 / 2 - 1 := by field_simp [hε.ne']; ring) (Int.sub_one_lt_floor _).le
        exact ⟨by exact_mod_cast hlow, by exact_mod_cast hup⟩
      rw [Real.norm_eq_abs, meshExtend_def]
      exact Finset.single_le_sum (fun k _ ↦ abs_nonneg (g k)) hmemS
    exact (memLp_two_iff_integrable_sq (measurable_meshExtend ε g).aestronglyMeasurable).mp hmem
  have hU_sub : (⋃ k ∈ S, Q ∩ gridCell ε k) ⊆ Q :=
    iUnion₂_subset fun _ _ ↦ inter_subset_left
  have hpair : PairwiseDisjoint (S : Set (Fin d → ℤ)) (fun k ↦ Q ∩ gridCell ε k) :=
    fun k _ m _ hkm ↦ (pairwiseDisjoint_gridCell hε hkm).mono inter_subset_right inter_subset_right
  have hsum_int : ∑ k ∈ S, ∫ x in Q ∩ gridCell ε k, (meshExtend ε g x) ^ 2 =
      ∫ x in (⋃ k ∈ S, Q ∩ gridCell ε k), (meshExtend ε g x) ^ 2 :=
    (integral_biUnion_finset S
      (fun k _ ↦ hopen.measurableSet.inter (measurableSet_gridCell_local ε k))
      hpair fun k _ ↦ hint_Q.mono_set inter_subset_left).symm
  have hle_Q : ∫ x in (⋃ k ∈ S, Q ∩ gridCell ε k), (meshExtend ε g x) ^ 2 ≤
      ∫ x in Q, (meshExtend ε g x) ^ 2 :=
    setIntegral_mono_set hint_Q (Eventually.of_forall fun _ ↦ sq_nonneg _)
      (Eventually.of_forall hU_sub)
  have hterm : ∀ k ∈ S,
      volume.real K₀ * (ε ^ d * (g k) ^ 2) ≤ ∫ x in Q ∩ gridCell ε k, (meshExtend ε g x) ^ 2 := by
    intro k hk
    have hconst : ∫ x in Q ∩ gridCell ε k, (meshExtend ε g x) ^ 2 =
        volume.real (Q ∩ gridCell ε k) * (g k) ^ 2 := by
      have hcongr : ∫ x in Q ∩ gridCell ε k, (meshExtend ε g x) ^ 2 =
          ∫ _ in Q ∩ gridCell ε k, (g k) ^ 2 :=
        setIntegral_congr_fun (hopen.measurableSet.inter (measurableSet_gridCell_local ε k))
          fun x hx ↦ by rw [meshExtend_def, (mem_gridCell_iff_meshIndex_eq hε x k).mp hx.2]
      rw [hcongr, setIntegral_const, smul_eq_mul]
    have hvol_le : ε ^ d * volume.real K₀ ≤ volume.real (Q ∩ gridCell ε k) := by
      have hge := hcell_ge hε hε_lt (mem_discreteGridFinset.mp hk)
      have hto := ENNReal.toReal_mono (hcell_fin k) hge
      rwa [ENNReal.toReal_ofReal (mul_nonneg (pow_nonneg hε.le d) hK₀_pos.le)] at hto
    rw [hconst]
    have hmul := mul_le_mul_of_nonneg_right hvol_le (sq_nonneg (g k))
    linarith
  have hsum_le : volume.real K₀ * discreteL2NormSq Q hbdd ε hε g ≤
      ∫ x in Q, (meshExtend ε g x) ^ 2 := by
    calc volume.real K₀ * discreteL2NormSq Q hbdd ε hε g
        = ∑ k ∈ S, volume.real K₀ * (ε ^ d * (g k) ^ 2) := by
          rw [discreteL2NormSq_def, ← mul_assoc, Finset.mul_sum]
          exact Finset.sum_congr rfl fun k _ ↦ by ring
      _ ≤ ∑ k ∈ S, ∫ x in Q ∩ gridCell ε k, (meshExtend ε g x) ^ 2 := Finset.sum_le_sum hterm
      _ = ∫ x in (⋃ k ∈ S, Q ∩ gridCell ε k), (meshExtend ε g x) ^ 2 := hsum_int
      _ ≤ ∫ x in Q, (meshExtend ε g x) ^ 2 := hle_Q
  exact (le_inv_mul_iff₀ hK₀_pos).mpr hsum_le

/-! ### 3. Zero-extension trace characterization on bounded Lipschitz domains -/

private lemma normalEpigraph_mem_w1p0Submodule_of_top_ae_eq_zero_compl {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] {L : ℝ≥0} (φc : C(E, ℝ)) (hφ_lip : LipschitzWith L φc)
    (w_top : W1p volume (⊤ : Opens (WithLp 2 (ℝ × E))) 2)
    (hw_zero : ∀ᵐ z ∂volume, z ∉ (normalEpigraph φc : Set (WithLp 2 (ℝ × E))) →
      W1p.value w_top z = 0) :
    W1p.restrictL (le_top : normalEpigraph φc ≤ ⊤) w_top ∈
      w1p0Submodule volume (normalEpigraph φc) 2 := by
  let G : Opens (WithLp 2 (ℝ × E)) := normalEpigraph φc
  let H : Opens (WithLp 2 (ℝ × E)) := normalHalfSpace (E := E) 0
  let Φ := graphFlattening φc φc.continuous
  have hΦ_lip : LipschitzWith (1 + L) Φ.symm := lipschitzWith_graphFlattening_symm hφ_lip
  have htop_Φ : ((⊤ : Opens (WithLp 2 (ℝ × E))) : Set (WithLp 2 (ℝ × E))) =
      Φ.symm ⁻¹' ((⊤ : Opens (WithLp 2 (ℝ × E))) : Set (WithLp 2 (ℝ × E))) := by simp
  let z_top : W1p volume (⊤ : Opens (WithLp 2 (ℝ × E))) 2 :=
    W1p.compMeasurePreservingL (M := 1 + L)
      (measurePreserving_graphFlattening_symm φc φc.continuous)
      htop_Φ hΦ_lip.locallyLipschitz.locallyLipschitzOn
      (fun _ _ ↦ by simpa using norm_fderiv_le_of_lipschitz ℝ hΦ_lip) w_top
  have hz_top_val : ∀ᵐ y ∂volume, W1p.value z_top y = W1p.value w_top (Φ.symm y) :=
    (W1p.value_compMeasurePreservingL_ae
      (measurePreserving_graphFlattening_symm φc φc.continuous)
      htop_Φ hΦ_lip.locallyLipschitz.locallyLipschitzOn
      (fun _ _ ↦ by simpa using norm_fderiv_le_of_lipschitz ℝ hΦ_lip) w_top).filter_mono
      (ae_mono (by rw [Opens.coe_top, Measure.restrict_univ]))
  have hz_zero_compl_H :
      ∀ᵐ y ∂volume, y ∉ (H : Set (WithLp 2 (ℝ × E))) → W1p.value z_top y = 0 := by
    filter_upwards [hz_top_val,
      (measurePreserving_graphFlattening_symm φc
        φc.continuous).quasiMeasurePreserving.tendsto_ae.eventually hw_zero]
      with y hzy hyw hyH
    rw [hzy]
    apply hyw
    intro hyG
    apply hyH
    have himg : Φ (Φ.symm y) ∈ Φ '' (G : Set (WithLp 2 (ℝ × E))) := ⟨Φ.symm y, hyG, rfl⟩
    rw [Φ.apply_symm_apply, coe_normalEpigraph,
      graphFlattening_image_lt φc φc.continuous] at himg
    exact (mem_normalHalfSpace 0 y).2 himg
  have hz_H_mem : W1p.restrictL (le_top : H ≤ ⊤) z_top ∈ w1p0Submodule volume H 2 :=
    W1p.restrictL_mem_w1p0Submodule_normalHalfSpace ENNReal.ofNat_ne_top 0 z_top hz_zero_compl_H
  have hw_G_eq : W1p.normalEpigraphEquivL (φ := φc) hφ_lip
      (W1p.restrictL (le_top : G ≤ ⊤) w_top) = W1p.restrictL (le_top : H ≤ ⊤) z_top := by
    refine W1p.ext_value (Lp.ext ?_)
    have hwG_val := (ae_restrict_iff' G.isOpen.measurableSet).1
      (W1p.value_restrictL_ae (le_top : G ≤ ⊤) w_top)
    have hcomp : ∀ᵐ y ∂volume.restrict (H : Set (WithLp 2 (ℝ × E))),
        W1p.value (W1p.restrictL (le_top : G ≤ ⊤) w_top) (Φ.symm y) =
          W1p.value w_top (Φ.symm y) := by
      filter_upwards [ae_restrict_of_ae
        ((measurePreserving_graphFlattening_symm φc
          φc.continuous).quasiMeasurePreserving.tendsto_ae.eventually hwG_val),
        ae_restrict_mem H.isOpen.measurableSet] with y hy hyH
      apply hy
      have hpre : Φ.symm y ∈ Φ ⁻¹' {z : WithLp 2 (ℝ × E) | 0 < z.fst} := by
        change 0 < (Φ (Φ.symm y)).fst
        rw [Φ.apply_symm_apply]
        exact (mem_normalHalfSpace 0 y).1 hyH
      rw [← graphFlattening_image_lt φc φc.continuous, Φ.preimage_image] at hpre
      exact (coe_normalEpigraph φc).symm ▸ hpre
    filter_upwards [W1p.value_normalEpigraphEquivL_ae (φ := φc) hφ_lip
        (W1p.restrictL (le_top : G ≤ ⊤) w_top),
      hcomp, W1p.value_restrictL_ae (le_top : H ≤ ⊤) z_top, ae_restrict_of_ae hz_top_val]
      with y h1 h2 h3 h4
    rw [h1, h2, h3, h4]
  exact (W1p.normalEpigraphEquivL_mem_w1p0Submodule_iff (p := 2) ENNReal.ofNat_ne_top
    (φ := φc) hφ_lip _).mp (hw_G_eq ▸ hz_H_mem)

private lemma restrictL_chart_piece_mem_w1p0Submodule {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {Ω : Opens (WithLp 2 (ℝ × E))} {L : ℝ≥0} {e : WithLp 2 (ℝ × E) ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E)}
    {φ : E → ℝ} {a b : ℝ} (hchart : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzChartWith L e φ a b)
    {ψ : WithLp 2 (ℝ × E) → ℝ} (hψ_cd : ContDiff ℝ ∞ ψ) {M : ℝ} (hM_nn : 0 ≤ M)
    (hψM : ∀ x, |ψ x| ≤ M) (hgM : ∀ x, ‖∇ ψ x‖ ≤ M)
    (htsupp : tsupport ψ ⊆ e ⁻¹' normalCylinder a b)
    (u : W1p volume (⊤ : Opens (WithLp 2 (ℝ × E))) 2)
    (hu0 : ∀ᵐ x ∂volume, x ∉ (Ω : Set (WithLp 2 (ℝ × E))) → W1p.value u x = 0) :
    W1p.contDiffSMul ψ hψ_cd hM_nn (fun x _ ↦ hψM x) (fun x _ ↦ hgM x)
        (W1p.restrictL (le_top : Ω ≤ ⊤) u) ∈ w1p0Submodule volume Ω 2 := by
  let uΩ : W1p volume Ω 2 := W1p.restrictL (le_top : Ω ≤ ⊤) u
  let φc : C(E, ℝ) := ⟨φ, hchart.lipschitzWith.continuous⟩
  let V : Opens (WithLp 2 (ℝ × E)) := chartEpigraph e φc.continuous
  let G : Opens (WithLp 2 (ℝ × E)) := normalEpigraph φc
  let v_top : W1p volume (⊤ : Opens (WithLp 2 (ℝ × E))) 2 :=
    W1p.contDiffSMul ψ hψ_cd hM_nn (fun x _ ↦ hψM x) (fun x _ ↦ hgM x) u
  have hv_top_val : ∀ᵐ x ∂volume, W1p.value v_top x = ψ x * W1p.value u x := by
    have h := (W1p.value_contDiffSMul_ae (Omega := (⊤ : Opens _))
      hψ_cd hM_nn (fun x _ ↦ hψM x) (fun x _ ↦ hgM x) u).filter_mono
      (ae_mono (by rw [Opens.coe_top, Measure.restrict_univ]))
    exact h.mono fun x hx ↦ by simpa only [smul_eq_mul] using hx
  have hv_zero_compl_V :
      ∀ᵐ x ∂volume, x ∉ (V : Set (WithLp 2 (ℝ × E))) → W1p.value v_top x = 0 := by
    filter_upwards [hv_top_val, hu0] with x hx_val hx_u0 hxV
    rw [hx_val]
    by_cases hxΩ : x ∈ (Ω : Set (WithLp 2 (ℝ × E)))
    · have hx_not_supp : x ∉ tsupport ψ := fun hs ↦
        hxV (inter_tsupport_subset_chartEpigraph hchart htsupp ⟨hxΩ, hs⟩)
      rw [image_eq_zero_of_notMem_tsupport hx_not_supp, zero_mul]
    · rw [hx_u0 hxΩ, mul_zero]
  have htop_e : ((⊤ : Opens (WithLp 2 (ℝ × E))) : Set (WithLp 2 (ℝ × E))) =
      e.symm ⁻¹' ((⊤ : Opens (WithLp 2 (ℝ × E))) : Set (WithLp 2 (ℝ × E))) := by simp
  let w_top : W1p volume (⊤ : Opens (WithLp 2 (ℝ × E))) 2 :=
    W1p.compAffineIsometryEquivL e.symm htop_e v_top
  have hw_top_val : ∀ᵐ z ∂volume, W1p.value w_top z = W1p.value v_top (e.symm z) :=
    (W1p.value_compAffineIsometryEquivL_ae e.symm htop_e v_top).filter_mono
      (ae_mono (by rw [Opens.coe_top, Measure.restrict_univ]))
  have hw_zero_compl_G :
      ∀ᵐ z ∂volume, z ∉ (G : Set (WithLp 2 (ℝ × E))) → W1p.value w_top z = 0 := by
    filter_upwards [hw_top_val,
      e.symm.measurePreserving.quasiMeasurePreserving.tendsto_ae.eventually hv_zero_compl_V]
      with z hzw hzv hzG
    rw [hzw]
    apply hzv
    intro hzV
    apply hzG
    simpa [V, G] using hzV
  have hw_G_mem : W1p.restrictL (le_top : G ≤ ⊤) w_top ∈ w1p0Submodule volume G 2 :=
    normalEpigraph_mem_w1p0Submodule_of_top_ae_eq_zero_compl φc hchart.lipschitzWith w_top
      hw_zero_compl_G
  have hVG : (V : Set (WithLp 2 (ℝ × E))) = e ⁻¹' (G : Set (WithLp 2 (ℝ × E))) := by
    ext x; simp [V, G]
  let w' : W1p volume V 2 :=
    W1p.compAffineIsometryEquivL e hVG (W1p.restrictL (le_top : G ≤ ⊤) w_top)
  have hw'_mem : w' ∈ w1p0Submodule volume V 2 :=
    W1p.compAffineIsometryEquivL_mem_w1p0Submodule e hVG hw_G_mem
  have hK : IsCompact (tsupport ψ) :=
    Metric.isCompact_of_isClosed_isBounded (isClosed_tsupport ψ)
      ((e.antilipschitzWith.isBounded_preimage (isBounded_normalCylinder a b)).subset htsupp)
  obtain ⟨χ, N, hχ, -, hχ1, -, hχs, hN, hχN, hgN⟩ :=
    hK.exists_contDiff_cutoff_with_bounds
      ((isOpen_normalCylinder (E := E) a b).preimage e.continuous) htsupp
  have hmem := W1p.localizeL_restrictL_mem_w1p0Submodule (Ω := V) (V := Ω)
    hχ hN (fun x _ ↦ hχN x) (fun x _ ↦ hgN x)
    (inter_tsupport_subset_chartEpigraph hchart hχs)
    (chartEpigraph_inter_tsupport_subset hchart hχs) hw'_mem
  convert hmem using 1
  refine W1p.ext_value (Lp.ext ?_)
  have hwG_ae := (ae_restrict_iff' G.isOpen.measurableSet).1
    (W1p.value_restrictL_ae (le_top : G ≤ ⊤) w_top)
  have hwV_ae : ∀ᵐ x ∂volume, x ∈ (V : Set (WithLp 2 (ℝ × E))) →
      W1p.value (W1p.restrictL (le_top : G ≤ ⊤) w_top) (e x) = W1p.value v_top x := by
    filter_upwards [e.measurePreserving.quasiMeasurePreserving.tendsto_ae.eventually hwG_ae,
      e.measurePreserving.quasiMeasurePreserving.tendsto_ae.eventually hw_top_val]
      with x hx1 hx2 hxV
    rw [hx1 (hVG.subset hxV), hx2, e.symm_apply_apply]
  have hw'V := (ae_restrict_iff' V.isOpen.measurableSet).1
    (W1p.value_compAffineIsometryEquivL_ae e hVG (W1p.restrictL (le_top : G ≤ ⊤) w_top))
  have hres := (ae_restrict_iff' (V ⊓ Ω).isOpen.measurableSet).1
    (W1p.value_restrictL_ae (inf_le_left : V ⊓ Ω ≤ V) w')
  filter_upwards [W1p.value_contDiffSMul_ae hψ_cd hM_nn (fun x _ ↦ hψM x) (fun x _ ↦ hgM x) uΩ,
    W1p.value_restrictL_ae (le_top : Ω ≤ ⊤) u,
    W1p.value_localizeL_ae (inf_le_right : V ⊓ Ω ≤ Ω) hχ hN (fun x _ ↦ hχN x)
      (fun x _ ↦ hgN x)
      (fun _ hx ↦ ⟨inter_tsupport_subset_chartEpigraph hchart hχs hx, hx.1⟩)
      (W1p.restrictL inf_le_left w'),
    ae_restrict_of_ae hv_top_val, ae_restrict_of_ae hwV_ae, ae_restrict_of_ae hw'V,
    ae_restrict_of_ae hres, ae_restrict_mem Ω.isOpen.measurableSet]
    with x hx hres_u hloc hvx hwx hw'x hresx hxΩ
  rw [hx, hres_u, hloc]
  by_cases hxV : x ∈ (V : Set (WithLp 2 (ℝ × E)))
  · have hxVΩ : x ∈ ((V ⊓ Ω : Opens _) : Set (WithLp 2 (ℝ × E))) := ⟨hxV, hxΩ⟩
    rw [indicator_of_mem hxVΩ, hresx hxVΩ, hw'x hxV, hwx hxV, hvx]
    by_cases hxψ : x ∈ tsupport ψ
    · rw [interior_subset (hχ1 hxψ), one_smul, smul_eq_mul]
    · simp [image_eq_zero_of_notMem_tsupport hxψ]
  · have hxψ : x ∉ tsupport ψ := fun hxψ ↦
      hxV (inter_tsupport_subset_chartEpigraph hchart htsupp ⟨hxΩ, hxψ⟩)
    have hxVΩ : x ∉ ((V ⊓ Ω : Opens _) : Set (WithLp 2 (ℝ × E))) := fun hx ↦ hxV hx.1
    rw [indicator_of_notMem hxVΩ, image_eq_zero_of_notMem_tsupport hxψ, zero_smul]

private lemma restrictL_mem_w1p0Submodule_of_top_ae_eq_zero_compl_split
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {Ω : Opens (WithLp 2 (ℝ × E))} {L : ℝ≥0}
    (hΩ : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
    (hb : Bornology.IsBounded (Ω : Set (WithLp 2 (ℝ × E))))
    (u : W1p volume (⊤ : Opens (WithLp 2 (ℝ × E))) 2)
    (hu0 : ∀ᵐ x ∂volume, x ∉ (Ω : Set (WithLp 2 (ℝ × E))) → W1p.value u x = 0) :
    W1p.restrictL (le_top : Ω ≤ ⊤) u ∈ w1p0Submodule volume Ω 2 := by
  obtain ⟨t, e, φ, a, b, ψ₀, ψ, M, hchart, ⟨hψ₀, hψ₀c, hψ₀Ω⟩, hψ, hsum⟩ :=
    hΩ.exists_lipschitzChart_cutoffs hb
  choose hψ_cd hM_nn hψM hgM htsupp using hψ
  obtain ⟨M₀, hM₀_nn, hψ₀M, hgM₀⟩ :=
    (hψ₀.of_le (by simp)).exists_abs_le_and_norm_gradient_le hψ₀c
  let uΩ : W1p volume Ω 2 := W1p.restrictL (le_top : Ω ≤ ⊤) u
  have hsplit : uΩ = W1p.contDiffSMul ψ₀ hψ₀ hM₀_nn (fun x _ ↦ hψ₀M x) (fun x _ ↦ hgM₀ x) uΩ +
      ∑ i : t, W1p.contDiffSMul (ψ i) (hψ_cd i) (hM_nn i) (fun x _ ↦ hψM i x)
        (fun x _ ↦ hgM i x) uΩ := by
    apply W1p.ext_value
    apply Lp.ext
    filter_upwards [W1p.value_add_ae
        (W1p.contDiffSMul ψ₀ hψ₀ hM₀_nn (fun x _ ↦ hψ₀M x) (fun x _ ↦ hgM₀ x) uΩ)
        (∑ i : t, W1p.contDiffSMul (ψ i) (hψ_cd i) (hM_nn i) (fun x _ ↦ hψM i x)
          (fun x _ ↦ hgM i x) uΩ),
      W1p.value_contDiffSMul_ae hψ₀ hM₀_nn (fun x _ ↦ hψ₀M x) (fun x _ ↦ hgM₀ x) uΩ,
      W1p.value_finsetSum_ae Finset.univ
        (fun i : t ↦ W1p.contDiffSMul (ψ i) (hψ_cd i) (hM_nn i) (fun x _ ↦ hψM i x)
          (fun x _ ↦ hgM i x) uΩ),
      ae_all_iff.2 fun i : t ↦
        W1p.value_contDiffSMul_ae (hψ_cd i) (hM_nn i) (fun x _ ↦ hψM i x) (fun x _ ↦ hgM i x) uΩ,
      ae_restrict_mem Ω.isOpen.measurableSet] with x hadd h₀ hsumx hi hxΩ
    rw [hadd, Pi.add_apply, h₀, hsumx]
    simp only [hi, smul_eq_mul, ← Finset.sum_mul, ← add_mul, hsum x (subset_closure hxΩ), one_mul]
  change uΩ ∈ w1p0Submodule volume Ω 2
  rw [hsplit]
  refine add_mem (W1p.contDiffSMul_mem_w1p0Submodule_of_hasCompactSupport ENNReal.ofNat_ne_top
    hψ₀ hM₀_nn _ _ hψ₀c hψ₀Ω uΩ) (Submodule.sum_mem _ fun i _ ↦ ?_)
  exact restrictL_chart_piece_mem_w1p0Submodule (hchart i) (hψ_cd i) (hM_nn i) (hψM i) (hgM i)
    (htsupp i) u hu0

/-- A whole-space Sobolev function $u \in W^{1,2}(\mathbb{R}^d)$ vanishing almost everywhere
outside a bounded Lipschitz domain $Q \subseteq \mathbb{R}^d$ ($d \ge 1$) restricts to an
element of $W^{1,2}_0(Q)$. -/
theorem mem_w1p0Submodule_of_top_ae_eq_zero_compl {d : ℕ} [NeZero d]
    {Q : Set (EuclideanSpace ℝ (Fin d))} (hQ : IsBoundedLipschitzDomain Q)
    (u : W1p volume (⊤ : Opens (EuclideanSpace ℝ (Fin d))) 2)
    (hu0 : ∀ᵐ x ∂volume, x ∉ Q → W1p.value u x = 0) :
    W1p.restrictL (le_top : (⟨Q, hQ.isOpen⟩ : Opens _) ≤ ⊤) u ∈
      w1p0Submodule volume ⟨Q, hQ.isOpen⟩ 2 := by
  have hd : 0 < d := NeZero.pos d
  let e₀ : EuclideanSpace ℝ (Fin d) ≃ᵃⁱ[ℝ]
      WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1))) :=
    (TauCeti.PDE.euclideanSplitEquiv hd).toAffineIsometryEquiv
  obtain ⟨L, hLip, hBdd⟩ :=
    TauCeti.PDE.IsBoundedLipschitzDomain.exists_isLipschitzDomainWith_image hQ hd
  have hQ'_open : IsOpen (e₀ '' Q) := by
    simpa [e₀] using hLip.isLipschitzDomain.isOpen
  let Ω : Opens (EuclideanSpace ℝ (Fin d)) := ⟨Q, hQ.isOpen⟩
  let Ω' : Opens (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1)))) := ⟨e₀ '' Q, hQ'_open⟩
  have htop_e₀ :
      ((⊤ : Opens (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1))))) : Set _) =
        e₀.symm ⁻¹' ((⊤ : Opens (EuclideanSpace ℝ (Fin d))) : Set _) := by simp
  let u' : W1p volume (⊤ : Opens (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1))))) 2 :=
    W1p.compAffineIsometryEquivL e₀.symm htop_e₀ u
  have hu'0 : ∀ᵐ y ∂volume, y ∉ (Ω' : Set _) → W1p.value u' y = 0 := by
    have hval : ∀ᵐ y ∂volume, W1p.value u' y = W1p.value u (e₀.symm y) :=
      (W1p.value_compAffineIsometryEquivL_ae e₀.symm htop_e₀ u).filter_mono
        (ae_mono (by rw [Opens.coe_top, Measure.restrict_univ]))
    filter_upwards [hval,
      e₀.symm.measurePreserving.quasiMeasurePreserving.tendsto_ae.eventually hu0]
      with y hy hy0 hyΩ'
    rw [hy]
    apply hy0
    intro hmem
    exact hyΩ' ⟨e₀.symm y, hmem, e₀.apply_symm_apply y⟩
  have hmem' : W1p.restrictL (le_top : Ω' ≤ ⊤) u' ∈ w1p0Submodule volume Ω' 2 :=
    restrictL_mem_w1p0Submodule_of_top_ae_eq_zero_compl_split (Ω := Ω') hLip hBdd u' hu'0
  have hΩ_pre : (Ω : Set (EuclideanSpace ℝ (Fin d))) = e₀ ⁻¹' (Ω' : Set _) := by
    ext x; simp [Ω, Ω', e₀.injective.mem_set_image]
  have hback : W1p.compAffineIsometryEquivL e₀ hΩ_pre (W1p.restrictL (le_top : Ω' ≤ ⊤) u') =
      W1p.restrictL (le_top : Ω ≤ ⊤) u := by
    refine W1p.ext_value (Lp.ext ?_)
    have hval' : ∀ᵐ y ∂volume, W1p.value u' y = W1p.value u (e₀.symm y) :=
      (W1p.value_compAffineIsometryEquivL_ae e₀.symm htop_e₀ u).filter_mono
        (ae_mono (by rw [Opens.coe_top, Measure.restrict_univ]))
    have hres' := (ae_restrict_iff' Ω'.isOpen.measurableSet).1
      (W1p.value_restrictL_ae (le_top : Ω' ≤ ⊤) u')
    filter_upwards [W1p.value_compAffineIsometryEquivL_ae e₀ hΩ_pre
        (W1p.restrictL (le_top : Ω' ≤ ⊤) u'),
      ae_restrict_of_ae (e₀.measurePreserving.quasiMeasurePreserving.tendsto_ae.eventually hres'),
      ae_restrict_of_ae (e₀.measurePreserving.quasiMeasurePreserving.tendsto_ae.eventually hval'),
      W1p.value_restrictL_ae (le_top : Ω ≤ ⊤) u,
      ae_restrict_mem Ω.isOpen.measurableSet] with x h1 h2 h3 h4 hxΩ
    rw [h1, h2 (hΩ_pre.subset hxΩ), h3, e₀.symm_apply_apply, h4]
  rw [← hback]
  exact W1p.compAffineIsometryEquivL_mem_w1p0Submodule e₀ hΩ_pre hmem'

/-! ### 4. Sequential weak compactness in separable real Hilbert spaces -/

private lemma exists_subseq_tendsto_of_bdd_coord {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {x : ℕ → H} {M : ℝ} (hx : ∀ n, ‖x n‖ ≤ M) (y : H) :
    ∃ (c : ℝ) (φ : ℕ → ℕ), StrictMono φ ∧
      Tendsto (fun n ↦ ⟪x (φ n), y⟫_ℝ) atTop (𝓝 c) := by
  have hmem : ∀ n, ⟪x n, y⟫_ℝ ∈ Icc (-(M * ‖y‖)) (M * ‖y‖) := fun n ↦ by
    have habs : |⟪x n, y⟫_ℝ| ≤ M * ‖y‖ :=
      (abs_real_inner_le_norm (x n) y).trans (mul_le_mul_of_nonneg_right (hx n) (norm_nonneg y))
    exact abs_le.mp habs
  obtain ⟨c, -, φ, hφ, hlim⟩ := isCompact_Icc.tendsto_subseq hmem
  exact ⟨c, φ, hφ, hlim⟩

/-- Every norm-bounded sequence in a separable real Hilbert space has a weakly convergent
subsequence. -/
theorem exists_subseq_weak_tendsto_of_bdd {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [SeparableSpace H]
    {x : ℕ → H} {M : ℝ} (hx : ∀ n, ‖x n‖ ≤ M) :
    ∃ (x₀ : H) (φ : ℕ → ℕ), StrictMono φ ∧
      ∀ y : H, Tendsto (fun n ↦ ⟪x (φ n), y⟫_ℝ) atTop (𝓝 ⟪x₀, y⟫_ℝ) := by
  have hM : 0 ≤ M := (norm_nonneg (x 0)).trans (hx 0)
  obtain ⟨d, hd_dense⟩ := TopologicalSpace.exists_dense_seq H
  -- Build nested subsequences `build k` so `n ↦ ⟪x ((build k).1 n), d k⟫` converges.
  have hstep : ∀ (k : ℕ) (ψ : ℕ → ℕ),
      ∃ (c : ℝ) (ρ : ℕ → ℕ), StrictMono ρ ∧
        Tendsto (fun n ↦ ⟪x (ψ (ρ n)), d k⟫_ℝ) atTop (𝓝 c) := fun k ψ ↦
    exists_subseq_tendsto_of_bdd_coord (fun n ↦ hx (ψ n)) (d k)
  let build : ℕ → {ψ : ℕ → ℕ // StrictMono ψ} :=
    Nat.rec
      ⟨(hstep 0 id).choose_spec.choose, (hstep 0 id).choose_spec.choose_spec.1⟩
      fun k prev ↦
        ⟨prev.1 ∘ (hstep (k + 1) prev.1).choose_spec.choose,
          prev.2.comp (hstep (k + 1) prev.1).choose_spec.choose_spec.1⟩
  have hbuild_conv : ∀ k : ℕ, ∃ c : ℝ,
      Tendsto (fun n ↦ ⟪x ((build k).1 n), d k⟫_ℝ) atTop (𝓝 c) := by
    intro k
    cases k with
    | zero => exact ⟨(hstep 0 id).choose, (hstep 0 id).choose_spec.choose_spec.2⟩
    | succ k =>
      exact ⟨(hstep (k + 1) (build k).1).choose,
        (hstep (k + 1) (build k).1).choose_spec.choose_spec.2⟩
  have hbuild_sub : ∀ k m : ℕ, k ≤ m →
      ∃ τ : ℕ → ℕ, StrictMono τ ∧ (build m).1 = (build k).1 ∘ τ := by
    intro k m hkm
    induction m, hkm using Nat.le_induction with
    | base => exact ⟨id, strictMono_id, rfl⟩
    | succ m _ ih =>
      obtain ⟨τ, hτ, hEq⟩ := ih
      let ρ := (hstep (m + 1) (build m).1).choose_spec.choose
      have hρ : StrictMono ρ := (hstep (m + 1) (build m).1).choose_spec.choose_spec.1
      refine ⟨τ ∘ ρ, hτ.comp hρ, ?_⟩
      change (build m).1 ∘ ρ = (build k).1 ∘ (τ ∘ ρ)
      rw [hEq]; rfl
  -- Diagonal subsequence `φ n = (build n).1 n`
  let φ : ℕ → ℕ := fun n ↦ (build n).1 n
  have hφ_strict : StrictMono φ := strictMono_nat_of_lt_succ fun n ↦ by
    obtain ⟨τ, hτ, hEq⟩ := hbuild_sub n (n + 1) (Nat.le_succ n)
    have hτn : n < τ (n + 1) := lt_of_le_of_lt (hτ.id_le n) (hτ (Nat.lt_succ_self n))
    change (build n).1 n < (build (n + 1)).1 (n + 1)
    rw [hEq, Function.comp_apply]
    exact (build n).2 hτn
  have hφ_tail : ∀ k : ℕ, ∃ τ : ℕ → ℕ, StrictMono τ ∧ ∀ n, φ (k + n) = (build k).1 (τ n) := by
    intro k
    have hex : ∀ n : ℕ, ∃ m : ℕ, φ (k + n) = (build k).1 m := fun n ↦ by
      obtain ⟨τ, -, hEq⟩ := hbuild_sub k (k + n) (Nat.le_add_right k n)
      exact ⟨τ (k + n), by change (build (k + n)).1 (k + n) = _; rw [hEq]; rfl⟩
    choose τ hτ using hex
    refine ⟨τ, fun a b hab ↦ ?_, hτ⟩
    have hlt : (build k).1 (τ a) < (build k).1 (τ b) := by
      rw [← hτ a, ← hτ b]
      exact hφ_strict (Nat.add_lt_add_left hab k)
    exact (build k).2.lt_iff_lt.mp hlt
  have hconv_dense : ∀ k : ℕ, ∃ c : ℝ, Tendsto (fun n ↦ ⟪x (φ n), d k⟫_ℝ) atTop (𝓝 c) := by
    intro k
    obtain ⟨c, hc⟩ := hbuild_conv k
    obtain ⟨τ, hτ, hEq⟩ := hφ_tail k
    refine ⟨c, ?_⟩
    rw [← tendsto_add_atTop_iff_nat k]
    exact (hc.comp hτ.tendsto_atTop).congr fun n ↦ by
      simp only [Function.comp_apply, add_comm n k, hEq]
  -- Extend convergence from the dense sequence `d` to all `y : H` via Cauchy criterion
  have hconv_all : ∀ y : H, ∃ c : ℝ, Tendsto (fun n ↦ ⟪x (φ n), y⟫_ℝ) atTop (𝓝 c) := by
    intro y
    refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff.mpr fun η hη ↦ ?_)
    obtain ⟨k, hk⟩ := Metric.denseRange_iff.mp hd_dense y (η / (3 * (M + 1))) (by positivity)
    obtain ⟨c, hc⟩ := hconv_dense k
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hc.cauchySeq (η / 3) (by positivity)
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    have hdiff : ⟪x (φ m), y⟫_ℝ - ⟪x (φ n), y⟫_ℝ =
        ⟪x (φ m), y - d k⟫_ℝ + (⟪x (φ m), d k⟫_ℝ - ⟪x (φ n), d k⟫_ℝ) - ⟪x (φ n), y - d k⟫_ℝ := by
      simp only [inner_sub_right]; ring
    have h1 : |⟪x (φ m), y - d k⟫_ℝ| < η / 3 := by
      have hb := (abs_real_inner_le_norm (x (φ m)) (y - d k)).trans
        (mul_le_mul (hx (φ m)) (le_of_lt (by simpa [dist_eq_norm, norm_sub_rev] using hk))
          (norm_nonneg _) hM)
      have hM_lt : M < M + 1 := lt_add_one M
      have hpos : 0 < M + 1 := by positivity
      calc |⟪x (φ m), y - d k⟫_ℝ| ≤ M * (η / (3 * (M + 1))) := hb
        _ < (M + 1) * (η / (3 * (M + 1))) := mul_lt_mul_of_pos_right hM_lt (by positivity)
        _ = η / 3 := by field_simp [hpos.ne']
    have h2 : |⟪x (φ n), y - d k⟫_ℝ| < η / 3 := by
      have hb := (abs_real_inner_le_norm (x (φ n)) (y - d k)).trans
        (mul_le_mul (hx (φ n)) (le_of_lt (by simpa [dist_eq_norm, norm_sub_rev] using hk))
          (norm_nonneg _) hM)
      have hM_lt : M < M + 1 := lt_add_one M
      have hpos : 0 < M + 1 := by positivity
      calc |⟪x (φ n), y - d k⟫_ℝ| ≤ M * (η / (3 * (M + 1))) := hb
        _ < (M + 1) * (η / (3 * (M + 1))) := mul_lt_mul_of_pos_right hM_lt (by positivity)
        _ = η / 3 := by field_simp [hpos.ne']
    have h3 : |⟪x (φ m), d k⟫_ℝ - ⟪x (φ n), d k⟫_ℝ| < η / 3 := by
      simpa [Real.dist_eq] using hN m hm n hn
    rw [Real.dist_eq, hdiff]
    have htri : |⟪x (φ m), y - d k⟫_ℝ + (⟪x (φ m), d k⟫_ℝ - ⟪x (φ n), d k⟫_ℝ) -
        ⟪x (φ n), y - d k⟫_ℝ| ≤
        |⟪x (φ m), y - d k⟫_ℝ| + |⟪x (φ m), d k⟫_ℝ - ⟪x (φ n), d k⟫_ℝ| +
          |⟪x (φ n), y - d k⟫_ℝ| := by
      have h1 := abs_sub (⟪x (φ m), y - d k⟫_ℝ + (⟪x (φ m), d k⟫_ℝ - ⟪x (φ n), d k⟫_ℝ))
        ⟪x (φ n), y - d k⟫_ℝ
      have h2 := abs_add_le ⟪x (φ m), y - d k⟫_ℝ (⟪x (φ m), d k⟫_ℝ - ⟪x (φ n), d k⟫_ℝ)
      linarith
    linarith
  choose L hL using hconv_all
  let Llin : H →ₗ[ℝ] ℝ :=
    { toFun := L
      map_add' := fun y₁ y₂ ↦ by
        have hsum : Tendsto (fun n ↦ ⟪x (φ n), y₁ + y₂⟫_ℝ) atTop (𝓝 (L y₁ + L y₂)) := by
          simpa only [inner_add_right] using (hL y₁).add (hL y₂)
        exact tendsto_nhds_unique (hL (y₁ + y₂)) hsum
      map_smul' := fun r y ↦ by
        have hsmul : Tendsto (fun n ↦ ⟪x (φ n), r • y⟫_ℝ) atTop (𝓝 (r * L y)) := by
          simpa only [real_inner_smul_right] using (hL y).const_mul r
        exact tendsto_nhds_unique (hL (r • y)) hsmul }
  let Lclm : StrongDual ℝ H := Llin.mkContinuous M fun y ↦ by
    have hle : Tendsto (fun n ↦ |⟪x (φ n), y⟫_ℝ|) atTop (𝓝 |L y|) := (hL y).abs
    simpa [Real.norm_eq_abs, Llin] using
      le_of_tendsto hle (Eventually.of_forall fun n ↦
        (abs_real_inner_le_norm (x (φ n)) y).trans
          (mul_le_mul_of_nonneg_right (hx (φ n)) (norm_nonneg y)))
  let x₀ : H := (InnerProductSpace.toDual ℝ H).symm Lclm
  refine ⟨x₀, φ, hφ_strict, fun y ↦ ?_⟩
  have heq : ⟪x₀, y⟫_ℝ = L y := by
    simp [x₀, Lclm, Llin]
  rw [heq]
  exact hL y

end
end PaperLib.EllipticHomogenization
