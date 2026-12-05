module

public import PaperLib.Geometry.InformationGeometry.FisherRao.Product
public import PaperLib.Geometry.InformationGeometry.FisherRao.ProductMetric
public import PaperLib.Geometry.InformationGeometry.FisherRao.ProductReplicator
public import PaperLib.Geometry.InformationGeometry.FisherRao.Replicator
public import PaperLib.Geometry.InformationGeometry.FisherRao.Simplex
public import PaperLib.Geometry.InformationGeometry.FisherRao.SimplexMetric

import PaperLib.Geometry.InformationGeometry.FisherRao.PlaneSpiralObstruction
import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Lifted Smooth Spiral Counterexamples on Simplices and Product Simplices

Stereographic lifting of the Palis–de Melo planar spiral obstruction
(`PaperLib.InformationGeometry.exists_spiralObstruction_plane`) to the three-strategy simplex
$\mathcal{S}_3 \subset \mathbb{R}^3$ and the single-population product simplex
$(\mathcal{S}_3)^1 \subset \mathbb{R}^{1 \times 3}$:

- `PaperLib.InformationGeometry.exists_spiralObstruction_simplex`: constructs compactly supported
  $C^\infty$ potentials $J \colon \mathbb{R}^3 \to \mathbb{R}$ and
  $J_1 \colon \mathbb{R}^{1 \times 3} \to \mathbb{R}$ with globally Lipschitz gradients whose
  interior Fisher–Rao replicator trajectories remain inside compact interior subsets yet fail to
  converge as $t \to +\infty$.
-/

public section

open Filter Metric Set Topology
open scoped ContDiff ENNReal NNReal Topology

namespace PaperLib.InformationGeometry

private abbrev R2 := EuclideanSpace ℝ (Fin 2)

private abbrev R3 := EuclideanSpace ℝ (Fin 3)

section CutoffsAndGradientLipschitz

private noncomputable def simplexCoordCutoffRaw : ContDiffBump (1 : ℝ) :=
  ⟨149 / 150, 299 / 300, by norm_num, by norm_num⟩

private noncomputable def simplexCoordCutoff (x : ℝ) : ℝ := simplexCoordCutoffRaw x

private lemma contDiff_simplexCoordCutoff : ContDiff ℝ ∞ simplexCoordCutoff :=
  simplexCoordCutoffRaw.contDiff

private lemma simplexCoordCutoff_eq_zero {x : ℝ} (hx : x ≤ 1 / 300) : simplexCoordCutoff x = 0 :=
  simplexCoordCutoffRaw.zero_of_le_dist
    (by rw [Real.dist_eq]; exact (by linarith : (299 / 300 : ℝ) ≤ -(x - 1)).trans (neg_le_abs _))

private lemma simplexCoordCutoff_eq_one {x : ℝ} (hx₁ : 1 / 150 ≤ x) (hx₂ : x ≤ 299 / 150) :
    simplexCoordCutoff x = 1 := by
  refine simplexCoordCutoffRaw.one_of_mem_closedBall ?_
  rw [Metric.mem_closedBall, Real.dist_eq, abs_le]
  exact ⟨by change -(149 / 150 : ℝ) ≤ x - 1; linarith,
    by change x - 1 ≤ (149 / 150 : ℝ); linarith⟩

private noncomputable def radialSqCutoffRaw : ContDiffBump (0 : ℝ) :=
  ⟨2, 4, by norm_num, by norm_num⟩

private noncomputable def radialSqCutoff (s : ℝ) : ℝ := radialSqCutoffRaw s

private lemma contDiff_radialSqCutoff : ContDiff ℝ ∞ radialSqCutoff := radialSqCutoffRaw.contDiff

private lemma radialSqCutoff_eq_one {s : ℝ} (hs : |s| ≤ 2) : radialSqCutoff s = 1 :=
  radialSqCutoffRaw.one_of_mem_closedBall
    (by rw [Metric.mem_closedBall, Real.dist_eq, sub_zero]; exact hs)

private lemma radialSqCutoff_eq_zero {s : ℝ} (hs : 4 ≤ |s|) : radialSqCutoff s = 0 :=
  radialSqCutoffRaw.zero_of_le_dist (by rw [Real.dist_eq, sub_zero]; exact hs)

attribute [irreducible] simplexCoordCutoff radialSqCutoff

private lemma exists_lipschitzWith_gradient_of_contDiff_hasCompactSupport
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {f : E → ℝ} (hf : ContDiff ℝ ∞ f) (hsupp : HasCompactSupport f) :
    ∃ K : ℝ≥0, LipschitzWith K (gradient f) := by
  have hgrad_cd : ContDiff ℝ ∞ (gradient f) :=
    (InnerProductSpace.toDual ℝ E).symm.contDiff.comp (hf.fderiv_right le_rfl)
  have hgrad_diff : Differentiable ℝ (gradient f) := hgrad_cd.differentiable (by simp)
  have hfd_cont : Continuous (fderiv ℝ (gradient f)) := hgrad_cd.continuous_fderiv (by simp)
  have hzero_outside : ∀ x ∉ tsupport f, fderiv ℝ (gradient f) x = 0 := fun x hx ↦ by
    have hev : gradient f =ᶠ[𝓝 x] 0 := by
      filter_upwards [(isClosed_tsupport f).isOpen_compl.mem_nhds hx] with y hy
      have hf0 : f =ᶠ[𝓝 y] 0 := by
        filter_upwards [(isClosed_tsupport f).isOpen_compl.mem_nhds hy] with z hz
        exact image_eq_zero_of_notMem_tsupport hz
      simp [gradient, (hf0.hasFDerivAt_iff.mpr (hasFDerivAt_const 0 y)).fderiv]
    exact (hev.hasFDerivAt_iff.mpr (hasFDerivAt_const 0 x)).fderiv
  obtain ⟨C, hC⟩ := hsupp.exists_bound_of_continuousOn hfd_cont.norm.continuousOn
  refine ⟨Real.toNNReal (max C 0), lipschitzWith_of_nnNorm_fderiv_le hgrad_diff fun x ↦ ?_⟩
  rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal _ (le_max_right C 0)]
  by_cases hx : x ∈ tsupport f
  · exact (by simpa using hC x hx : ‖fderiv ℝ (gradient f) x‖ ≤ C).trans (le_max_left C 0)
  · rw [hzero_outside x hx, norm_zero]; exact le_max_right C 0

end CutoffsAndGradientLipschitz

section SimplexAndProductLifts

private lemma norm_sq_euclid2 (z : R2) : ‖z‖ ^ 2 = z 0 ^ 2 + z 1 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]

private lemma inner_euclid2 (x y : R2) : inner ℝ x y = x 0 * y 0 + x 1 * y 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [RCLike.inner_apply, mul_comm]

private noncomputable def stereoBasis0 : R3 :=
  WithLp.toLp 2 ![1 / Real.sqrt 3, 1 / Real.sqrt 3, 1 / Real.sqrt 3]

private noncomputable def stereoBasis1 : R3 :=
  WithLp.toLp 2 ![1 / Real.sqrt 2, -(1 / Real.sqrt 2), 0]

private noncomputable def stereoBasis2 : R3 :=
  WithLp.toLp 2 ![1 / Real.sqrt 6, 1 / Real.sqrt 6, -(2 / Real.sqrt 6)]

private lemma inner_stereoBasis00 : inner ℝ stereoBasis0 stereoBasis0 = 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp only [stereoBasis0, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    RCLike.inner_apply, conj_trivial]
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  field_simp; norm_num

private lemma inner_stereoBasis11 : inner ℝ stereoBasis1 stereoBasis1 = 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp only [stereoBasis1, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    RCLike.inner_apply, conj_trivial]
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  field_simp; norm_num

private lemma inner_stereoBasis22 : inner ℝ stereoBasis2 stereoBasis2 = 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  have h0 : stereoBasis2 0 = 1 / Real.sqrt 6 := rfl
  have h1 : stereoBasis2 1 = 1 / Real.sqrt 6 := rfl
  have h2 : stereoBasis2 2 = -(2 / Real.sqrt 6) := rfl
  simp only [h0, h1, h2, RCLike.inner_apply, conj_trivial]
  have h6 : Real.sqrt 6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  field_simp; linarith

private lemma inner_stereoBasis01 : inner ℝ stereoBasis0 stereoBasis1 = 0 := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]; simp [stereoBasis0, stereoBasis1]

private lemma inner_stereoBasis02 : inner ℝ stereoBasis0 stereoBasis2 = 0 := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]; simp [stereoBasis0, stereoBasis2]; ring

private lemma inner_stereoBasis12 : inner ℝ stereoBasis1 stereoBasis2 = 0 := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]; simp [stereoBasis1, stereoBasis2]

private noncomputable def stereoSphereMap (z : R2) : R3 :=
  let s := ‖z‖ ^ 2 / 16
  (2 * (1 - s) / (1 + s)) • stereoBasis0 +
    (z 0 / (1 + s)) • stereoBasis1 + (z 1 / (1 + s)) • stereoBasis2

private lemma stereoSphereMap_norm_sq (z : R2) : ‖stereoSphereMap z‖ ^ 2 = 4 := by
  rw [← real_inner_self_eq_norm_sq]
  simp only [stereoSphereMap, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
    RCLike.conj_to_real, inner_stereoBasis00, inner_stereoBasis11, inner_stereoBasis22]
  rw [real_inner_comm stereoBasis0 stereoBasis1, inner_stereoBasis01,
    real_inner_comm stereoBasis0 stereoBasis2, inner_stereoBasis02,
    real_inner_comm stereoBasis1 stereoBasis2, inner_stereoBasis12]
  have hnorm2 : z 0 ^ 2 + z 1 ^ 2 = ‖z‖ ^ 2 := (norm_sq_euclid2 z).symm
  have hden : 1 + ‖z‖ ^ 2 / 16 ≠ 0 := by positivity
  field_simp
  nlinarith [hnorm2]

private lemma stereoSphereMap_gt_sixth {z : R2} (hz : ‖z‖ < 3 / 8)
    (j : Fin 3) : 1 / 6 < stereoSphereMap z j := by
  have hs_nonneg : 0 ≤ ‖z‖ ^ 2 / 16 := by positivity
  have hs_lt : ‖z‖ ^ 2 / 16 < 1 / 50 := by nlinarith [norm_nonneg z]
  have h0_gt : 19 / 10 < 2 * (1 - ‖z‖ ^ 2 / 16) / (1 + ‖z‖ ^ 2 / 16) := by
    rw [lt_div_iff₀ (by linarith)]; linarith
  have h1_lt : |z 0 / (1 + ‖z‖ ^ 2 / 16)| ≤ 3 / 8 := by
    rw [abs_div, abs_of_pos (by positivity : 0 < 1 + ‖z‖ ^ 2 / 16)]
    have hz0 : |z 0| ≤ 3 / 8 := by
      simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le z 0).trans hz.le
    exact (div_le_self (abs_nonneg (z 0)) (by linarith [hs_nonneg])).trans hz0
  have h2_lt : |z 1 / (1 + ‖z‖ ^ 2 / 16)| ≤ 3 / 8 := by
    rw [abs_div, abs_of_pos (by positivity : 0 < 1 + ‖z‖ ^ 2 / 16)]
    have hz1 : |z 1| ≤ 3 / 8 := by
      simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le z 1).trans hz.le
    exact (div_le_self (abs_nonneg (z 1)) (by linarith [hs_nonneg])).trans hz1
  have hsqrt3 : 1 / 2 < 1 / Real.sqrt 3 := by
    rw [one_div_lt_one_div (by norm_num) (Real.sqrt_pos.mpr (by norm_num))]
    exact (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have hsqrt2_pos : 0 < 1 / Real.sqrt 2 := by positivity
  have hsqrt2 : 1 / Real.sqrt 2 < 1 := by
    rw [div_lt_one (Real.sqrt_pos.mpr (by norm_num))]; exact Real.lt_sqrt_of_sq_lt (by norm_num)
  have hsqrt6_pos : 0 < 1 / Real.sqrt 6 := by positivity
  have hsqrt6_2pos : 0 < 2 / Real.sqrt 6 := by positivity
  have hsqrt6 : 2 / Real.sqrt 6 < 1 := by
    rw [div_lt_one (Real.sqrt_pos.mpr (by norm_num))]; exact Real.lt_sqrt_of_sq_lt (by norm_num)
  have hsqrt6a : 1 / Real.sqrt 6 < 1 := by
    have : 2 / Real.sqrt 6 = 2 * (1 / Real.sqrt 6) := by ring
    linarith
  obtain ⟨h1a, h1b⟩ := abs_le.mp h1_lt; obtain ⟨h2a, h2b⟩ := abs_le.mp h2_lt
  simp only [stereoSphereMap, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  change 1 / 6 < (2 * (1 - ‖z‖ ^ 2 / 16) / (1 + ‖z‖ ^ 2 / 16)) *
      ![1 / Real.sqrt 3, 1 / Real.sqrt 3, 1 / Real.sqrt 3] j +
    (z 0 / (1 + ‖z‖ ^ 2 / 16)) * ![1 / Real.sqrt 2, -(1 / Real.sqrt 2), 0] j +
    (z 1 / (1 + ‖z‖ ^ 2 / 16)) * ![1 / Real.sqrt 6, 1 / Real.sqrt 6, -(2 / Real.sqrt 6)] j
  fin_cases j <;> dsimp <;> nlinarith

private noncomputable def stereoOpenSimplex (z : R2) (hz : ‖z‖ < 3 / 8) : OpenSimplex 3 where
  val := WithLp.toLp 2 fun j : Fin 3 ↦ (1 / 4 : ℝ) * stereoSphereMap z j ^ 2
  sum_eq_one' := by
    have hnorm := stereoSphereMap_norm_sq z
    rw [EuclideanSpace.norm_sq_eq] at hnorm; simp only [Real.norm_eq_abs, sq_abs] at hnorm
    change ∑ j : Fin 3, (1 / 4 : ℝ) * stereoSphereMap z j ^ 2 = 1; rw [← Finset.mul_sum, hnorm]
    norm_num
  pos' j :=
    mul_pos (by norm_num) (sq_pos_of_pos (lt_trans (by norm_num) (stereoSphereMap_gt_sixth hz j)))

private lemma stereoOpenSimplex_apply (z : R2) (hz : ‖z‖ < 3 / 8) (j : Fin 3) :
    stereoOpenSimplex z hz j = (1 / 4 : ℝ) * stereoSphereMap z j ^ 2 := rfl

private lemma stereoOpenSimplex_gt_144 (z : R2) (hz : ‖z‖ < 3 / 8) (j : Fin 3) :
    1 / 144 < stereoOpenSimplex z hz j := by
  rw [stereoOpenSimplex_apply]; have h1 := stereoSphereMap_gt_sixth hz j; nlinarith

private lemma simplexSphereMap_stereoOpenSimplex (z : R2) (hz : ‖z‖ < 3 / 8) :
    simplexSphereMap 3 (stereoOpenSimplex z hz) = stereoSphereMap z := by
  ext j; rw [simplexSphereMap_apply, stereoOpenSimplex_apply]
  have hj := stereoSphereMap_gt_sixth hz j
  rw [show (1 / 4 : ℝ) * stereoSphereMap z j ^ 2 = (stereoSphereMap z j / 2) ^ 2 by ring,
    Real.sqrt_sq (by linarith)]
  ring

private noncomputable def stereoSigma (q : R3) : R3 :=
  WithLp.toLp 2 fun j : Fin 3 ↦ 2 * Real.sqrt (q j)

private noncomputable def stereoInv (q : R3) : R2 :=
  let den := 2 + inner ℝ (stereoSigma q) stereoBasis0
  WithLp.toLp 2 ![4 * inner ℝ (stereoSigma q) stereoBasis1 / den,
                  4 * inner ℝ (stereoSigma q) stereoBasis2 / den]

private lemma stereoInv_den_pos {q : R3} (_ : ∀ j : Fin 3, 0 ≤ q j) :
    0 < 2 + inner ℝ (stereoSigma q) stereoBasis0 := by
  have hinner : 0 ≤ inner ℝ (stereoSigma q) stereoBasis0 := by
    suffices h : 0 ≤ (1 / Real.sqrt 3) * (2 * Real.sqrt (q 0)) +
        (1 / Real.sqrt 3) * (2 * Real.sqrt (q 1)) + (1 / Real.sqrt 3) * (2 * Real.sqrt (q 2)) by
      rw [PiLp.inner_apply, Fin.sum_univ_three]; simpa [stereoSigma, stereoBasis0] using h
    refine add_nonneg (add_nonneg ?_ ?_) ?_ <;> positivity
  linarith

private lemma stereoInv_stereoOpenSimplex {z : R2} (hz : ‖z‖ < 3 / 8) :
    stereoInv (stereoOpenSimplex z hz).val = z := by
  have hsig : stereoSigma (stereoOpenSimplex z hz).val = stereoSphereMap z :=
    simplexSphereMap_stereoOpenSimplex z hz
  ext i; simp only [stereoInv, hsig]
  have hinner : ∀ k : R3, inner ℝ (stereoSphereMap z) k =
      (2 * (1 - ‖z‖ ^ 2 / 16) / (1 + ‖z‖ ^ 2 / 16)) * inner ℝ stereoBasis0 k +
      (z 0 / (1 + ‖z‖ ^ 2 / 16)) * inner ℝ stereoBasis1 k +
      (z 1 / (1 + ‖z‖ ^ 2 / 16)) * inner ℝ stereoBasis2 k := fun k ↦ by
    simp only [stereoSphereMap, inner_add_left, inner_smul_left, RCLike.conj_to_real]
  rw [hinner stereoBasis0, hinner stereoBasis1, hinner stereoBasis2, inner_stereoBasis00,
    inner_stereoBasis11, inner_stereoBasis22, real_inner_comm stereoBasis0 stereoBasis1,
    inner_stereoBasis01, real_inner_comm stereoBasis0 stereoBasis2, inner_stereoBasis02,
    real_inner_comm stereoBasis1 stereoBasis2, inner_stereoBasis12]
  have hden : 1 + ‖z‖ ^ 2 / 16 ≠ 0 := by positivity
  fin_cases i <;> simp <;> field_simp <;> ring

private lemma continuousOn_stereoInv_nonneg :
    ContinuousOn stereoInv {q : R3 | ∀ j : Fin 3, 0 ≤ q j} := by
  have hsig : Continuous stereoSigma := (toEuclideanEquiv 3).symm.continuous.comp
    (continuous_pi fun j ↦
      continuous_const.mul (Real.continuous_sqrt.comp (coordProj 3 j).continuous))
  refine (toEuclideanEquiv 2).symm.continuous.comp_continuousOn (continuousOn_pi.mpr fun i ↦ ?_)
  fin_cases i <;> exact (continuousOn_const.mul
      (Continuous.inner (𝕜 := ℝ) hsig continuous_const).continuousOn).div
      (continuousOn_const.add (Continuous.inner (𝕜 := ℝ) hsig continuous_const).continuousOn)
      fun q hq ↦ (stereoInv_den_pos hq).ne'

private lemma contDiffOn_stereoInv_pos :
    ContDiffOn ℝ ∞ stereoInv {q : R3 | ∀ j : Fin 3, 1 / 400 < q j} := by
  have hsig : ContDiffOn ℝ ∞ stereoSigma
      {q : R3 | ∀ j : Fin 3, 1 / 400 < q j} :=
    (toEuclideanEquiv 3).symm.contDiff.comp_contDiffOn (contDiffOn_pi.mpr fun j q hq ↦ by
      have hqj : 1 / 400 < (coordProj 3 j) q := hq j
      exact (contDiffAt_const.mul ((Real.contDiffAt_sqrt (by linarith)).comp q
        (coordProj 3 j).contDiff.contDiffAt)).contDiffWithinAt)
  refine (toEuclideanEquiv 2).symm.contDiff.comp_contDiffOn (contDiffOn_pi.mpr fun i ↦ ?_)
  fin_cases i <;> exact (contDiffOn_const.mul (hsig.inner ℝ contDiffOn_const)).div
    (contDiffOn_const.add (hsig.inner ℝ contDiffOn_const))
    fun q hq ↦ (stereoInv_den_pos fun j ↦ by linarith [hq j]).ne'

private noncomputable def liftedSimplexPotential (V : R2 → ℝ) (q : R3) : ℝ :=
  simplexCoordCutoff (q 0) * simplexCoordCutoff (q 1) * simplexCoordCutoff (q 2) *
    radialSqCutoff (‖q‖ ^ 2) * V (stereoInv q)

private lemma contDiff_liftedSimplexPotential {V : R2 → ℝ} (hV : ContDiff ℝ ∞ V) :
    ContDiff ℝ ∞ (liftedSimplexPotential V) := by
  rw [contDiff_iff_contDiffAt]; intro q; by_cases hsmall : ∃ j : Fin 3, q j < 1 / 300
  · obtain ⟨j, hj⟩ := hsmall
    have hev : liftedSimplexPotential V =ᶠ[𝓝 q] 0 := by
      filter_upwards [(isOpen_lt (coordProj 3 j).continuous continuous_const).mem_nhds hj] with x hx
      fin_cases j <;>
        simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, coordProj_apply] at hx ⊢ <;>
        simp [liftedSimplexPotential, simplexCoordCutoff_eq_zero hx.le]
    exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq hev
  · push Not at hsmall
    have hopen : IsOpen (⋂ j : Fin 3, {x : R3 | 1 / 400 < x j}) :=
      isOpen_iInter_of_finite fun j ↦ isOpen_lt continuous_const (coordProj 3 j).continuous
    have hsub : (⋂ j : Fin 3, {x : R3 | 1 / 400 < x j}) ⊆
        {x : R3 | ∀ j : Fin 3, 1 / 400 < x j} := fun x hx j ↦ mem_iInter.mp hx j
    have hmem : q ∈ ⋂ j : Fin 3, {x : R3 | 1 / 400 < x j} :=
      mem_iInter.mpr fun j ↦ by have hj := hsmall j; change 1 / 400 < q j; linarith
    have hinv_at : ContDiffAt ℝ ∞ stereoInv q :=
      ((contDiffOn_stereoInv_pos.mono hsub) q hmem).contDiffAt (hopen.mem_nhds hmem)
    have hnormsq_cd : ContDiff ℝ ∞ (fun x : R3 ↦ ‖x‖ ^ 2) :=
      contDiff_iff_contDiffAt.mpr fun x ↦
        (ContDiff.inner (𝕜 := ℝ) contDiff_id contDiff_id).contDiffAt.congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun y ↦ (real_inner_self_eq_norm_sq y).symm)
    exact ((((contDiff_simplexCoordCutoff.contDiffAt.comp q (coordProj 3 0).contDiff.contDiffAt).mul
      (contDiff_simplexCoordCutoff.contDiffAt.comp q (coordProj 3 1).contDiff.contDiffAt)).mul
      (contDiff_simplexCoordCutoff.contDiffAt.comp q (coordProj 3 2).contDiff.contDiffAt)).mul
      (contDiff_radialSqCutoff.contDiffAt.comp q hnormsq_cd.contDiffAt)).mul
      (hV.contDiffAt.comp q hinv_at)

private lemma tsupport_liftedSimplexPotential_subset (V : R2 → ℝ) :
    tsupport (liftedSimplexPotential V) ⊆ {q : R3 | ∀ j : Fin 3, 0 < q j} := by
  have hsub : tsupport (liftedSimplexPotential V) ⊆
      {q : R3 | ∀ j : Fin 3, 1 / 300 ≤ q j} := by
    refine closure_minimal (fun q hq j ↦ ?_) ?_
    · by_contra hlt; push Not at hlt
      apply hq; fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hlt ⊢ <;>
        simp [liftedSimplexPotential, simplexCoordCutoff_eq_zero hlt.le]
    · have heq : {q : R3 | ∀ j : Fin 3, 1 / 300 ≤ q j} =
          ⋂ j : Fin 3, {q : R3 | 1 / 300 ≤ q j} := by ext q; simp
      rw [heq]
      exact isClosed_iInter fun j ↦ isClosed_le continuous_const (coordProj 3 j).continuous
  exact hsub.trans fun q hq j ↦ lt_of_lt_of_le (by norm_num) (hq j)

private lemma hasCompactSupport_liftedSimplexPotential (V : R2 → ℝ) :
    HasCompactSupport (liftedSimplexPotential V) := by
  refine (isCompact_closedBall (0 : R3) 2).of_isClosed_subset
    (isClosed_tsupport _) (closure_minimal (fun q hq ↦ ?_) Metric.isClosed_closedBall)
  rw [Metric.mem_closedBall, dist_zero_right]; by_contra hgt; push Not at hgt
  have hr0 : radialSqCutoff (‖q‖ ^ 2) = 0 :=
    radialSqCutoff_eq_zero ((by nlinarith : (4 : ℝ) ≤ ‖q‖ ^ 2).trans (le_abs_self _))
  exact hq (by simp [liftedSimplexPotential, hr0])

private lemma liftedSimplexPotential_eventuallyEq_comp (V : R2 → ℝ) {z : R2}
    (hz : ‖z‖ < 3 / 8) :
    liftedSimplexPotential V =ᶠ[𝓝 (stereoOpenSimplex z hz).val]
      (V ∘ stereoInv) := by
  set q := (stereoOpenSimplex z hz).val
  have hopen : IsOpen
      ((⋂ j : Fin 3, {x : R3 | 1 / 150 < x j ∧ x j < 299 / 150}) ∩ {x : R3 | ‖x‖ ^ 2 < 2}) :=
    (isOpen_iInter_of_finite fun j ↦ (isOpen_lt continuous_const (coordProj 3 j).continuous).inter
      (isOpen_lt (coordProj 3 j).continuous continuous_const)).inter
      (isOpen_lt (continuous_norm.pow 2) continuous_const)
  have hmem : q ∈
      (⋂ j : Fin 3, {x : R3 | 1 / 150 < x j ∧ x j < 299 / 150}) ∩ {x : R3 | ‖x‖ ^ 2 < 2} := by
    refine ⟨mem_iInter.mpr fun j ↦
      ⟨lt_trans (by norm_num) (stereoOpenSimplex_gt_144 z hz j), ?_⟩, ?_⟩
    · have hle1 : (stereoOpenSimplex z hz) j ≤ 1 := (stereoOpenSimplex z hz).le_one j
      change (stereoOpenSimplex z hz) j < 299 / 150; linarith
    · change ‖q‖ ^ 2 < 2
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]; simp only [Real.norm_eq_abs, sq_abs]
      have h0a := (stereoOpenSimplex z hz).nonneg 0; have h0b := (stereoOpenSimplex z hz).le_one 0
      have h1a := (stereoOpenSimplex z hz).nonneg 1; have h1b := (stereoOpenSimplex z hz).le_one 1
      have h2a := (stereoOpenSimplex z hz).nonneg 2; have h2b := (stereoOpenSimplex z hz).le_one 2
      have hsum1 := (stereoOpenSimplex z hz).sum_eq_one; rw [Fin.sum_univ_three] at hsum1
      change (stereoOpenSimplex z hz) 0 ^ 2 + (stereoOpenSimplex z hz) 1 ^ 2 +
        (stereoOpenSimplex z hz) 2 ^ 2 < 2; nlinarith
  filter_upwards [hopen.mem_nhds hmem] with x hx; have hxj := mem_iInter.mp hx.1
  have hc0 := simplexCoordCutoff_eq_one (hxj 0).1.le (hxj 0).2.le
  have hc1 := simplexCoordCutoff_eq_one (hxj 1).1.le (hxj 1).2.le
  have hc2 := simplexCoordCutoff_eq_one (hxj 2).1.le (hxj 2).2.le
  have hr := radialSqCutoff_eq_one (by rw [abs_of_nonneg (sq_nonneg _)]; exact hx.2.le)
  simp [liftedSimplexPotential, hc0, hc1, hc2, hr]

private lemma exists_fderiv_stereoMaps (z : R2) (hz : ‖z‖ < 3 / 8) :
    ∃ (Dψ : R2 →L[ℝ] R3) (DF : R2 →L[ℝ] R3) (Dσ : R3 →L[ℝ] R3) (DΦ : R3 →L[ℝ] R2),
      HasFDerivAt stereoSphereMap Dψ z ∧
      HasFDerivAt (fun w ↦ (WithLp.toLp 2 fun j : Fin 3 ↦
        (1 / 4 : ℝ) * stereoSphereMap w j ^ 2 : R3)) DF z ∧
      HasFDerivAt stereoSigma Dσ (stereoOpenSimplex z hz).val ∧
      HasFDerivAt stereoInv DΦ (stereoOpenSimplex z hz).val ∧
      (∀ v : R2,
        let den := 1 + ‖z‖ ^ 2 / 16; let zv := z 0 * v 0 + z 1 * v 1
        Dψ v = (-(zv / (2 * den ^ 2))) • stereoBasis0 +
          (v 0 / den - z 0 * zv / (8 * den ^ 2)) • stereoBasis1 +
          (v 1 / den - z 1 * zv / (8 * den ^ 2)) • stereoBasis2) ∧
      (∀ (v : R2) (j : Fin 3), DF v j = (1 / 2 : ℝ) * stereoSphereMap z j * Dψ v j) ∧
      (∀ (U : R3) (j : Fin 3), Dσ U j = (2 / stereoSphereMap z j) * U j) ∧
      (∀ U : R3,
        let den := 1 + ‖z‖ ^ 2 / 16
        (DΦ U) 0 =
          den * (inner ℝ (Dσ U) stereoBasis1 - (z 0 / 4) * inner ℝ (Dσ U) stereoBasis0) ∧
        (DΦ U) 1 =
          den * (inner ℝ (Dσ U) stereoBasis2 - (z 1 / 4) * inner ℝ (Dσ U) stereoBasis0)) := by
  set p : OpenSimplex 3 := stereoOpenSimplex z hz; let q : R3 := p.val
  set s : ℝ := ‖z‖ ^ 2 / 16; set den : ℝ := 1 + s
  have hden_pos : 0 < den := by dsimp [den, s]; positivity
  have hden_ne : den ≠ 0 := hden_pos.ne'
  have hnsq : HasFDerivAt (fun w : R2 ↦ ‖w‖ ^ 2) ((2 : ℝ) • innerSL ℝ z) z :=
    (((hasFDerivAt_id z).inner ℝ (hasFDerivAt_id z)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun w ↦ (real_inner_self_eq_norm_sq w).symm)).congr_fderiv
      (by ext v; simp [real_inner_comm]; ring)
  have hden_fd : HasFDerivAt (fun w : R2 ↦ 1 + ‖w‖ ^ 2 / 16) ((1 / 8 : ℝ) • innerSL ℝ z) z :=
    ((hnsq.mul_const (1 / 16 : ℝ)).const_add 1).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun w ↦ by ring) |>.congr_fderiv (by ext v; simp; ring)
  have hinv_den : HasFDerivAt (fun w : R2 ↦ (1 + ‖w‖ ^ 2 / 16)⁻¹)
      ((-den⁻¹ ^ 2 * (1 / 8)) • innerSL ℝ z) z :=
    ((hasDerivAt_inv hden_ne).comp_hasFDerivAt z hden_fd).congr_fderiv
      (by ext v; simp [inv_pow]; ring)
  let df0 : R2 →L[ℝ] ℝ := (-4 * den⁻¹ ^ 2 * (1 / 8)) • innerSL ℝ z
  let df1 : R2 →L[ℝ] ℝ := den⁻¹ • coordProj 2 0 + (z 0 * (-den⁻¹ ^ 2 * (1 / 8))) • innerSL ℝ z
  let df2 : R2 →L[ℝ] ℝ := den⁻¹ • coordProj 2 1 + (z 1 * (-den⁻¹ ^ 2 * (1 / 8))) • innerSL ℝ z
  have hf0 : HasFDerivAt
      (fun w : R2 ↦ 2 * (1 - ‖w‖ ^ 2 / 16) / (1 + ‖w‖ ^ 2 / 16)) df0 z := by
    refine (((hinv_den.const_mul 4).sub_const 2).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun w ↦ ?_)).congr_fderiv (by ext v; simp [df0]; ring)
    have hw : 1 + ‖w‖ ^ 2 / 16 ≠ 0 := by positivity
    field_simp
    ring
  have hf1 : HasFDerivAt (fun w : R2 ↦ w 0 / (1 + ‖w‖ ^ 2 / 16)) df1 z :=
    (((coordProj 2 0).hasFDerivAt.mul hinv_den).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun w ↦ (div_eq_mul_inv _ _).symm)).congr_fderiv
      (by ext v; simp [df1]; ring)
  have hf2 : HasFDerivAt (fun w : R2 ↦ w 1 / (1 + ‖w‖ ^ 2 / 16)) df2 z :=
    (((coordProj 2 1).hasFDerivAt.mul hinv_den).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun w ↦ (div_eq_mul_inv _ _).symm)).congr_fderiv
      (by ext v; simp [df2]; ring)
  let Dψ : R2 →L[ℝ] R3 :=
    (df0.smulRight stereoBasis0 + df1.smulRight stereoBasis1) + df2.smulRight stereoBasis2
  have hψ : HasFDerivAt stereoSphereMap Dψ z :=
    ((hf0.smul_const stereoBasis0).add (hf1.smul_const stereoBasis1)).add
      (hf2.smul_const stereoBasis2)
  let DF : R2 →L[ℝ] R3 :=
    (toEuclideanEquiv 3).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi fun j : Fin 3 ↦
        ((1 / 2 : ℝ) * stereoSphereMap z j) • ((coordProj 3 j).comp Dψ))
  have hF_raw : HasFDerivAt
      (fun w : R2 ↦
        (WithLp.toLp 2 fun j : Fin 3 ↦ (1 / 4 : ℝ) * stereoSphereMap w j ^ 2 : R3)) DF z := by
    refine ((toEuclideanEquiv 3).symm.hasFDerivAt.comp z
      (hasFDerivAt_pi.mpr fun j ↦ ?_)).congr_fderiv (by ext v j; rfl)
    exact ((((coordProj 3 j).hasFDerivAt.comp z hψ).pow 2).const_mul (1 / 4 : ℝ)).congr_fderiv
      (by ext v; simp; ring)
  let Dσ : R3 →L[ℝ] R3 :=
    (toEuclideanEquiv 3).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi fun j : Fin 3 ↦ (2 / stereoSphereMap z j) • coordProj 3 j)
  have hσ_fd : HasFDerivAt stereoSigma Dσ q := by
    refine ((toEuclideanEquiv 3).symm.hasFDerivAt.comp q
      (hasFDerivAt_pi.mpr fun j ↦ ?_)).congr_fderiv (by ext U j; rfl)
    have hqj : p j = (stereoSphereMap z j / 2) ^ 2 := by
      change (1 / 4 : ℝ) * stereoSphereMap z j ^ 2 = _; ring
    have hψj : 0 < stereoSphereMap z j := lt_trans (by norm_num) (stereoSphereMap_gt_sixth hz j)
    have hsqrt_q : Real.sqrt (p j) = stereoSphereMap z j / 2 := by
      rw [hqj, Real.sqrt_sq (by linarith)]
    refine (((Real.hasDerivAt_sqrt (p.pos j).ne').comp_hasFDerivAt q
      (coordProj 3 j).hasFDerivAt).const_mul 2).congr_fderiv ?_
    ext U; simp only [smul_apply, coordProj_apply, smul_eq_mul]
    change 2 * (1 / (2 * Real.sqrt (p j)) * U j) = 2 / stereoSphereMap z j * U j
    rw [hsqrt_q]; have hψne : stereoSphereMap z j ≠ 0 := hψj.ne'; field_simp
  have hsig_q : stereoSigma q = stereoSphereMap z := simplexSphereMap_stereoOpenSimplex z hz
  have hinner_q : ∀ k : R3, inner ℝ (stereoSigma q) k =
      (2 * (1 - s) / den) * inner ℝ stereoBasis0 k + (z 0 / den) * inner ℝ stereoBasis1 k +
        (z 1 / den) * inner ℝ stereoBasis2 k := fun k ↦ by
    rw [hsig_q]; simp only [stereoSphereMap, inner_add_left, inner_smul_left,
      RCLike.conj_to_real, s, den]
  have hden0_q : 2 + inner ℝ (stereoSigma q) stereoBasis0 = 4 / den := by
    rw [hinner_q, inner_stereoBasis00, real_inner_comm stereoBasis0 stereoBasis1,
      inner_stereoBasis01, real_inner_comm stereoBasis0 stereoBasis2, inner_stereoBasis02]
    field_simp; ring
  have hnum1_q : inner ℝ (stereoSigma q) stereoBasis1 = z 0 / den := by
    rw [hinner_q, inner_stereoBasis01, inner_stereoBasis11,
      real_inner_comm stereoBasis1 stereoBasis2, inner_stereoBasis12]; ring
  have hnum2_q : inner ℝ (stereoSigma q) stereoBasis2 = z 1 / den := by
    rw [hinner_q, inner_stereoBasis02, inner_stereoBasis12, inner_stereoBasis22]; ring
  let dΦ0 : R3 →L[ℝ] ℝ :=
    den • ((innerSL ℝ stereoBasis1).comp Dσ - (z 0 / 4) • ((innerSL ℝ stereoBasis0).comp Dσ))
  let dΦ1 : R3 →L[ℝ] ℝ :=
    den • ((innerSL ℝ stereoBasis2).comp Dσ - (z 1 / 4) • ((innerSL ℝ stereoBasis0).comp Dσ))
  let DΦ : R3 →L[ℝ] R2 :=
    (toEuclideanEquiv 2).symm.toContinuousLinearMap.comp (ContinuousLinearMap.pi ![dΦ0, dΦ1])
  have hΦ_fd : HasFDerivAt stereoInv DΦ q := by
    have h_inner_fd : ∀ b : R3,
        HasFDerivAt (fun x : R3 ↦ inner ℝ (stereoSigma x) b)
          ((innerSL ℝ b).comp Dσ) q := fun b ↦
      ((innerSL ℝ b).hasFDerivAt.comp q hσ_fd).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun x ↦ real_inner_comm b (stereoSigma x))
    have h4ne : (4 / den) ≠ 0 := by positivity
    have hden_inv : HasFDerivAt
        (fun x : R3 ↦ (2 + inner ℝ (stereoSigma x) stereoBasis0)⁻¹)
        ((-(4 / den)⁻¹ ^ 2) • ((innerSL ℝ stereoBasis0).comp Dσ)) q :=
      ((hden0_q ▸ hasDerivAt_inv h4ne).comp_hasFDerivAt q
        ((h_inner_fd stereoBasis0).const_add 2)).congr_fderiv (by
          ext U; simp only [smul_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
            hden0_q, smul_eq_mul]; congr 1; field_simp)
    refine ((toEuclideanEquiv 2).symm.hasFDerivAt.comp q
      (hasFDerivAt_pi.mpr fun i ↦ ?_)).congr_fderiv (by ext U i; fin_cases i <;> rfl)
    fin_cases i
    · refine (((h_inner_fd stereoBasis1).const_mul 4 |>.mul hden_inv).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun x ↦ (div_eq_mul_inv _ _).symm)).congr_fderiv ?_
      ext U; dsimp [dΦ0]; simp only [add_apply, sub_apply, smul_apply,
        ContinuousLinearMap.comp_apply, innerSL_apply_apply, hnum1_q, hden0_q, smul_eq_mul]
      field_simp; ring
    · refine (((h_inner_fd stereoBasis2).const_mul 4 |>.mul hden_inv).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun x ↦ (div_eq_mul_inv _ _).symm)).congr_fderiv ?_
      ext U; dsimp [dΦ1]; simp only [add_apply, sub_apply, smul_apply,
        ContinuousLinearMap.comp_apply, innerSL_apply_apply, hnum2_q, hden0_q, smul_eq_mul]
      field_simp; ring
  refine ⟨Dψ, DF, Dσ, DΦ, hψ, hF_raw, hσ_fd, hΦ_fd, ?_, fun _ _ ↦ rfl, fun _ _ ↦ rfl,
    fun _ ↦ by simp [DΦ, dΦ0, dΦ1, real_inner_comm]⟩
  intro v; dsimp [Dψ, df0, df1, df2]
  rw [add_apply, add_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.smulRight_apply,
    add_apply, add_apply, smul_apply, smul_apply, smul_apply, smul_apply, smul_apply,
    coordProj_apply, coordProj_apply, innerSL_apply_apply, inner_euclid2]
  simp only [smul_eq_mul, den, s]; congr 1
  · congr 1
    · congr 1; field_simp; ring
    · congr 1; field_simp; ring
  · congr 1; field_simp; ring

private lemma stereoOpenSimplex_isReplicatorSol {V : R2 → ℝ} (hV : ContDiff ℝ ∞ V) {z : ℝ → R2}
    (hz_sol : ∀ t : ℝ, HasDerivAt z ((1 + ‖z t‖ ^ 2 / 16) ^ 2 • gradient V (z t)) t)
    (hz_bound : ∀ t ≥ 0, ‖z t‖ < 3 / 8) :
    let _hz_open : IsOpen {τ : ℝ | ‖z τ‖ < 3 / 8} :=
      isOpen_lt (continuous_iff_continuousAt.mpr fun τ ↦ (hz_sol τ).continuousAt).norm
        continuous_const
    let p_lift : ℝ → OpenSimplex 3 := fun τ ↦
      if hτ : ‖z τ‖ < 3 / 8 then stereoOpenSimplex (z τ) hτ else barycenterSimplex 3
    IsReplicatorSol (fun q ↦ gradient (liftedSimplexPotential V) q.val) p_lift (Ici 0) := by
  intro hz_open p_lift t (ht : 0 ≤ t)
  set p : OpenSimplex 3 := stereoOpenSimplex (z t) (hz_bound t ht)
  let q : R3 := p.val; set s : ℝ := ‖z t‖ ^ 2 / 16; set den : ℝ := 1 + s
  have hden_pos : 0 < den := by dsimp [den, s]; positivity
  have hden_ne : den ≠ 0 := hden_pos.ne'
  obtain ⟨Dψ, DF, Dσ, DΦ, hψ, hF_raw, _, hΦ_fd, hDψ, hDF, hDσ, hDΦ⟩ :=
    exists_fderiv_stereoMaps (z t) (hz_bound t ht)
  have hp_lift_t : p_lift t = p := by
    dsimp [p_lift, p]; split_ifs
    · rfl
    · exact absurd (hz_bound t ht) ‹_›
  set v : R2 := (1 + ‖z t‖ ^ 2 / 16) ^ 2 • gradient V (z t)
  have hF_curve : HasDerivAt (fun τ ↦ (p_lift τ).val) (DF v) t := by
    have hev : (fun τ ↦ (p_lift τ).val) =ᶠ[𝓝 t]
        fun τ ↦ WithLp.toLp 2 fun j : Fin 3 ↦ (1 / 4 : ℝ) * stereoSphereMap (z τ) j ^ 2 := by
      filter_upwards [hz_open.mem_nhds (hz_bound t ht)] with τ hτ
      have hτ_eq : p_lift τ = stereoOpenSimplex (z τ) hτ := by dsimp [p_lift]; split_ifs; rfl
      simp [hτ_eq, stereoOpenSimplex]
    exact (hF_raw.comp_hasDerivAt t (hz_sol t)).congr_of_eventuallyEq hev
  have hdiffV := (hV.differentiable (by simp)).differentiableAt (x := z t)
  have hJ_fd : HasFDerivAt (liftedSimplexPotential V) ((fderiv ℝ V (z t)).comp DΦ) q := by
    have hdiffV' : HasFDerivAt V (fderiv ℝ V (z t)) (stereoInv q) := by
      dsimp [q, p]; rw [stereoInv_stereoOpenSimplex (hz_bound t ht)]; exact hdiffV.hasFDerivAt
    exact (hdiffV'.comp q hΦ_fd).congr_of_eventuallyEq
      (liftedSimplexPotential_eventuallyEq_comp V (hz_bound t ht))
  have hgradJ : gradient (liftedSimplexPotential V) q =
      (InnerProductSpace.toDual ℝ R3).symm ((fderiv ℝ V (z t)).comp DΦ) := by
    simp [gradient, hJ_fd.fderiv]
  have hriesz : ∀ U : TangentSimplex 3,
      ∑ j : Fin 3, DF v j * U.1 j / q j =
        inner ℝ (gradient (liftedSimplexPotential V) q) U.1 := by
    intro U; set y0 : ℝ := inner ℝ (Dσ U.1) stereoBasis0
    set y1 : ℝ := inner ℝ (Dσ U.1) stereoBasis1; set y2 : ℝ := inner ℝ (Dσ U.1) stereoBasis2
    have horth : inner ℝ (stereoSphereMap (z t)) (Dσ U.1) = 0 := by
      rw [PiLp.inner_apply, Fin.sum_univ_three]
      have hterm : ∀ j : Fin 3, stereoSphereMap (z t) j * Dσ U.1 j = 2 * U.1 j := fun j ↦ by
        rw [hDσ]; have hne : stereoSphereMap (z t) j ≠ 0 :=
          (lt_trans (by norm_num) (stereoSphereMap_gt_sixth (hz_bound t ht) j)).ne'; field_simp
      simp only [RCLike.inner_apply, conj_trivial, mul_comm (Dσ U.1 _) (stereoSphereMap (z t) _)]
      rw [hterm 0, hterm 1, hterm 2]
      have hsumU : U.1 0 + U.1 1 + U.1 2 = 0 := by
        have hs := TangentSimplex.sum_coe U; rw [Fin.sum_univ_three] at hs; exact hs
      linarith
    have hrel : 2 * (1 - s) * y0 + z t 0 * y1 + z t 1 * y2 = 0 := by
      have h1 : inner ℝ (stereoSphereMap (z t)) (Dσ U.1) =
          (2 * (1 - s) / den) * y0 + (z t 0 / den) * y1 + (z t 1 / den) * y2 := by
        simp only [stereoSphereMap, inner_add_left, inner_smul_left, RCLike.conj_to_real]
        rw [real_inner_comm (Dσ U.1) stereoBasis0, real_inner_comm (Dσ U.1) stereoBasis1,
          real_inner_comm (Dσ U.1) stereoBasis2]
      rw [h1] at horth; have h2 := congrArg (· * den) horth
      simp only [zero_mul] at h2; field_simp at h2; linarith
    have hlhs_eq : ∑ j : Fin 3, DF v j * U.1 j / q j = inner ℝ (Dψ v) (Dσ U.1) := by
      rw [Fin.sum_univ_three, PiLp.inner_apply, Fin.sum_univ_three]
      have hterm : ∀ j : Fin 3, DF v j * U.1 j / q j = Dψ v j * Dσ U.1 j := fun j ↦ by
        rw [hDF, hDσ]; dsimp [q]
        change ((1 / 2 : ℝ) * stereoSphereMap (z t) j * Dψ v j) * U.1 j /
          ((1 / 4 : ℝ) * stereoSphereMap (z t) j ^ 2) = _
        have hne : stereoSphereMap (z t) j ≠ 0 :=
          (lt_trans (by norm_num) (stereoSphereMap_gt_sixth (hz_bound t ht) j)).ne'
        field_simp; ring
      rw [hterm 0, hterm 1, hterm 2]; simp [RCLike.inner_apply, mul_comm]
    have hinner_Dψ : inner ℝ (Dψ v) (Dσ U.1) =
        (-(z t 0 * v 0 + z t 1 * v 1) / (2 * den ^ 2)) * y0 +
        (v 0 / den - z t 0 * (z t 0 * v 0 + z t 1 * v 1) / (8 * den ^ 2)) * y1 +
        (v 1 / den - z t 1 * (z t 0 * v 0 + z t 1 * v 1) / (8 * den ^ 2)) * y2 := by
      rw [hDψ]; simp only [inner_add_left, inner_smul_left, RCLike.conj_to_real,
        real_inner_comm (Dσ U.1) stereoBasis0, real_inner_comm (Dσ U.1) stereoBasis1,
        real_inner_comm (Dσ U.1) stereoBasis2]; dsimp [y0, y1, y2, den, s]; ring
    have halg : inner ℝ (Dψ v) (Dσ U.1) = (1 / den ^ 2) * inner ℝ v (DΦ U.1) := by
      rw [hinner_Dψ, inner_euclid2, (hDΦ U.1).1, (hDΦ U.1).2]
      change _ = (1 / den ^ 2) * (v 0 * (den * (y1 - (z t 0 / 4) * y0)) +
        v 1 * (den * (y2 - (z t 1 / 4) * y0)))
      have hs_eq : s = (z t 0 ^ 2 + z t 1 ^ 2) / 16 := by dsimp [s]; rw [norm_sq_euclid2]
      have hden_eq : den = 1 + (z t 0 ^ 2 + z t 1 ^ 2) / 16 := by dsimp [den]; linarith
      dsimp [s, den] at hrel; rw [norm_sq_euclid2] at hrel
      field_simp; rw [hden_eq]; linear_combination -8 * (z t 0 * v 0 + z t 1 * v 1) * hrel
    have hv_eq : (1 / den ^ 2) • v = gradient V (z t) := by
      dsimp [v, den, s]; rw [smul_smul, one_div_mul_cancel (by positivity), one_smul]
    have hgradV_inner : inner ℝ (gradient V (z t)) (DΦ U.1) = fderiv ℝ V (z t) (DΦ U.1) :=
      InnerProductSpace.toDual_symm_apply
    have hsmul_inner :
        (1 / den ^ 2) * inner ℝ v (DΦ U.1) = inner ℝ ((1 / den ^ 2) • v) (DΦ U.1) := by
      simp [v, den, s, inner_smul_left]
    rw [hlhs_eq, halg, hsmul_inner, hv_eq, hgradV_inner, hgradJ,
      InnerProductSpace.toDual_symm_apply, ContinuousLinearMap.comp_apply]
  have hdiff_zero :
      DF v = (replicatorOp p (gradient (liftedSimplexPotential V) q)).1 := by
    let U : TangentSimplex 3 :=
      ⟨DF v - (replicatorOp p (gradient (liftedSimplexPotential V) q)).1, by
        rw [mem_tangentSimplex_iff]; change ∑ j : Fin 3, (DF v j -
          (replicatorOp p (gradient (liftedSimplexPotential V) q)).1 j) = 0
        simp_rw [Finset.sum_sub_distrib]
        have hsum_rep :=
          TangentSimplex.sum_coe (replicatorOp p (gradient (liftedSimplexPotential V) q))
        have hsum_DF : ∑ j : Fin 3, DF v j = 0 := by
          have h1 : ∑ j : Fin 3, DF v j =
              (1 / 2 : ℝ) * ∑ j : Fin 3, stereoSphereMap (z t) j * Dψ v j := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [hDF]; ring
          have horth2 : ∑ j : Fin 3, stereoSphereMap (z t) j * Dψ v j =
              inner ℝ (stereoSphereMap (z t)) (Dψ v) := by
            rw [PiLp.inner_apply]; simp [RCLike.inner_apply, mul_comm]
          rw [h1, horth2]
          have hnorm4 : HasFDerivAt (fun w : R2 ↦ ‖stereoSphereMap w‖ ^ 2)
              ((2 : ℝ) • ((innerSL ℝ (stereoSphereMap (z t))).comp Dψ)) (z t) :=
            ((hψ.inner ℝ hψ).congr_of_eventuallyEq
              (Filter.Eventually.of_forall fun w ↦
                (real_inner_self_eq_norm_sq _).symm)).congr_fderiv
              (by ext w; simp [real_inner_comm]; ring)
          have heq0 : (2 : ℝ) • ((innerSL ℝ (stereoSphereMap (z t))).comp Dψ) = 0 :=
            (hnorm4.congr_of_eventuallyEq
              (Filter.Eventually.of_forall fun w ↦ (stereoSphereMap_norm_sq w).symm)).unique
              (hasFDerivAt_const (4 : ℝ) (z t))
          have happ := congrArg (fun L : R2 →L[ℝ] ℝ ↦ L v) heq0
          simp only [smul_apply, ContinuousLinearMap.comp_apply,
            innerSL_apply_apply, zero_apply, smul_eq_mul] at happ; linarith
        linarith⟩
    have hrep_inner : ∑ j : Fin 3,
        (replicatorOp p (gradient (liftedSimplexPotential V) q)).1 j * U.1 j / q j =
        inner ℝ (gradient (liftedSimplexPotential V) q) U.1 := by
      have h1 : ∑ j : Fin 3,
          (replicatorOp p (gradient (liftedSimplexPotential V) q)).1 j * U.1 j / q j =
          ∑ j : Fin 3, (gradient (liftedSimplexPotential V) q j -
            ∑ k : Fin 3, p k * gradient (liftedSimplexPotential V) q k) * U.1 j := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [replicatorOp_apply]; dsimp [q]
        change p j * _ * U.1 j / p j = _; field_simp [p.ne_zero j]
      rw [h1]; simp_rw [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, TangentSimplex.sum_coe U,
        mul_zero, sub_zero]; rw [PiLp.inner_apply]; simp [RCLike.inner_apply, mul_comm]
    have hsum_sq : ∑ j : Fin 3, U.1 j ^ 2 / q j = 0 := by
      have h1 : ∑ j : Fin 3, U.1 j ^ 2 / q j =
          (∑ j : Fin 3, DF v j * U.1 j / q j) -
          (∑ j : Fin 3,
            (replicatorOp p (gradient (liftedSimplexPotential V) q)).1 j * U.1 j / q j) := by
        rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun j _ ↦ ?_; dsimp [U]; ring
      rw [h1, hriesz U, hrep_inner, sub_self]
    rw [Fin.sum_univ_three] at hsum_sq
    have h0 : 0 ≤ U.1 0 ^ 2 / q 0 := div_nonneg (sq_nonneg _) (p.nonneg 0)
    have h1 : 0 ≤ U.1 1 ^ 2 / q 1 := div_nonneg (sq_nonneg _) (p.nonneg 1)
    have h2 : 0 ≤ U.1 2 ^ 2 / q 2 := div_nonneg (sq_nonneg _) (p.nonneg 2); ext j; fin_cases j
    · have : U.1 0 ^ 2 / q 0 = 0 := by linarith
      exact sub_eq_zero.mp
        (sq_eq_zero_iff.mp ((div_eq_zero_iff.mp this).resolve_right (p.ne_zero 0)))
    · have : U.1 1 ^ 2 / q 1 = 0 := by linarith
      exact sub_eq_zero.mp
        (sq_eq_zero_iff.mp ((div_eq_zero_iff.mp this).resolve_right (p.ne_zero 1)))
    · have : U.1 2 ^ 2 / q 2 = 0 := by linarith
      exact sub_eq_zero.mp
        (sq_eq_zero_iff.mp ((div_eq_zero_iff.mp this).resolve_right (p.ne_zero 2)))
  have hgoal := hF_curve; dsimp [q] at hdiff_zero; rw [hdiff_zero, ← hp_lift_t] at hgoal
  exact hgoal.hasDerivWithinAt

private noncomputable def row0Equiv :
    EuclideanSpace ℝ (Fin 1 × Fin 3) ≃ₗᵢ[ℝ] R3 where
  toFun Q := WithLp.toLp 2 fun j : Fin 3 ↦ Q (0, j)
  invFun q := WithLp.toLp 2 fun ij : Fin 1 × Fin 3 ↦ q ij.2
  left_inv Q := by ext ⟨i, j⟩; fin_cases i; rfl
  right_inv q := by ext j; rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' Q := by
    simp only [EuclideanSpace.norm_eq, Fintype.sum_prod_type, Finset.univ_unique,
      Fin.default_eq_zero, Finset.sum_singleton]; rfl

private lemma row0Equiv_apply (Q : EuclideanSpace ℝ (Fin 1 × Fin 3)) (j : Fin 3) :
    row0Equiv Q j = Q (0, j) := rfl

private lemma row0Equiv_symm_apply (q : R3) (ij : Fin 1 × Fin 3) :
    row0Equiv.symm q ij = q ij.2 := rfl

/-- Lifted smooth spiral counterexamples on `OpenSimplex 3` and `ProductSimplex 1 3`:
1. There exist a $C^\infty$ function `J : EuclideanSpace ℝ (Fin 3) → ℝ` with compact support
   contained in `{q : EuclideanSpace ℝ (Fin 3) | ∀ j : Fin 3, 0 < q j}` (so its intersection
   with the closed simplex lies in the open simplex `OpenSimplex 3`) and globally Lipschitz
   gradient `gradient J`, together with an initial interior point `p₀ : OpenSimplex 3`, such
   that the unique global replicator trajectory `p : ℝ → OpenSimplex 3` of
   `IsReplicatorSol (fun q ↦ gradient J q.val) p Set.univ` with `p 0 = p₀` fails to converge
   to any point in `ClosedSimplex 3` as `t → +∞`.
2. Analogously, there exist a $C^\infty$ function
   `J₁ : EuclideanSpace ℝ (Fin 1 × Fin 3) → ℝ` with compact support contained in
   `{Q : EuclideanSpace ℝ (Fin 1 × Fin 3) | ∀ (i : Fin 1) (j : Fin 3), 0 < Q (i, j)}` and
   globally Lipschitz gradient `gradient J₁`, together with an initial state
   `W₀ : ProductSimplex 1 3`, such that the unique global product replicator trajectory
   `W : ℝ → ProductSimplex 1 3` of
   `IsProductReplicatorSol (fun Q ↦ gradient J₁ Q.val) W Set.univ` with `W 0 = W₀` fails to
   converge to any point in `ClosedProductSimplex 1 3` as `t → +∞`. -/
theorem exists_spiralObstruction_simplex :
    (∃ (J : EuclideanSpace ℝ (Fin 3) → ℝ) (p₀ : OpenSimplex 3),
      ContDiff ℝ ∞ J ∧
      HasCompactSupport J ∧
      tsupport J ⊆ {q : EuclideanSpace ℝ (Fin 3) | ∀ j : Fin 3, 0 < q j} ∧
      (∃ K : ℝ≥0, LipschitzWith K (gradient J)) ∧
      ∃! p : ℝ → OpenSimplex 3,
        (p 0 = p₀ ∧ IsReplicatorSol (fun q ↦ gradient J q.val) p Set.univ) ∧
        ¬ ∃ p_star : ClosedSimplex 3,
          Filter.Tendsto (fun t ↦ ClosedSimplex.ofOpen (p t)) Filter.atTop (nhds p_star)) ∧
    (∃ (J₁ : EuclideanSpace ℝ (Fin 1 × Fin 3) → ℝ) (W₀ : ProductSimplex 1 3),
      ContDiff ℝ ∞ J₁ ∧
      HasCompactSupport J₁ ∧
      tsupport J₁ ⊆
        {Q : EuclideanSpace ℝ (Fin 1 × Fin 3) | ∀ (i : Fin 1) (j : Fin 3), 0 < Q (i, j)} ∧
      (∃ K : ℝ≥0, LipschitzWith K (gradient J₁)) ∧
      ∃! W : ℝ → ProductSimplex 1 3,
        (W 0 = W₀ ∧ IsProductReplicatorSol (fun Q ↦ gradient J₁ Q.val) W Set.univ) ∧
        ¬ ∃ W_star : ClosedProductSimplex 1 3,
          Filter.Tendsto
            (fun t ↦ ClosedProductSimplex.ofOpen (W t)) Filter.atTop (nhds W_star)) := by
  obtain ⟨V, _, hV_cd, _, _, _, _, z,
      ⟨⟨hz0, hz_sol⟩, hz_bound, hz_nonconv⟩, _⟩ :=
    exists_spiralObstruction_plane
  let J : R3 → ℝ := liftedSimplexPotential V
  have hJ_cd : ContDiff ℝ ∞ J := contDiff_liftedSimplexPotential hV_cd
  have hJ_supp : HasCompactSupport J := hasCompactSupport_liftedSimplexPotential V
  have hJ_tsupp : tsupport J ⊆ {q : R3 | ∀ j : Fin 3, 0 < q j} :=
    tsupport_liftedSimplexPotential_subset V
  obtain ⟨K_J, hK_J⟩ := exists_lipschitzWith_gradient_of_contDiff_hasCompactSupport hJ_cd hJ_supp
  let p₀ : OpenSimplex 3 := stereoOpenSimplex (z 0) (hz_bound 0 le_rfl)
  obtain ⟨p, ⟨hp0, hp_sol⟩, hp_uniq⟩ := exists_unique_replicatorSol_of_lipschitzOn
    (hK_J.lipschitzOnWith (s := {q.val | q : OpenSimplex 3})) p₀
  let p_lift : ℝ → OpenSimplex 3 := fun τ ↦
    if hτ : ‖z τ‖ < 3 / 8 then stereoOpenSimplex (z τ) hτ else barycenterSimplex 3
  have hp_lift_sol := stereoOpenSimplex_isReplicatorSol hV_cd hz_sol hz_bound
  have hp_agree : ∀ t ≥ 0, p t = p_lift t := by
    have hlog_p := (isReplicatorSol_iff_simplexLog p₀
      (fun q ↦ gradient J q.val) p Set.univ).mp hp_sol
    have hlog_lift := (isReplicatorSol_iff_simplexLog p₀
      (fun q ↦ gradient J q.val) p_lift (Ici 0)).mp hp_lift_sol
    let G : R3 → R3 := fun v ↦
      (tangentSimplexProj 3 (gradient J (simplexExp p₀ v).val)).1
    have hG_lip : ∃ K_G' : ℝ≥0, LipschitzWith K_G' G := by
      let projL : R3 →L[ℝ] R3 := (TangentSimplex 3).subtypeL.comp (tangentSimplexProj 3)
      have hcomp : LipschitzWith (‖projL‖₊ * (K_J * 1)) G :=
        projL.lipschitzWith.comp (hK_J.comp (lipschitzWith_coe_simplexExp p₀))
      exact ⟨‖projL‖₊ * K_J, by simpa only [mul_one] using hcomp⟩
    obtain ⟨K_G', hK_G'⟩ := hG_lip
    let v_ext : ℝ → R3 := fun τ ↦
      if 0 ≤ τ then (simplexLog p₀ (p_lift τ)).1 else (simplexLog p₀ (p τ)).1
    have hp_lift0 : p_lift 0 = p₀ := by
      dsimp [p_lift, p₀]; split_ifs with h
      · rfl
      · exact absurd (hz_bound 0 le_rfl) h
    have hv_ext_eq : ∀ τ ≥ 0, v_ext τ = (simplexLog p₀ (p_lift τ)).1 :=
      fun τ hτ ↦ ite_eq_left_iff.mpr fun h ↦ absurd hτ h
    have hv_ext_lt : ∀ τ < 0, v_ext τ = (simplexLog p₀ (p τ)).1 :=
      fun τ hτ ↦ ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hτ)
    have hv_ext_sol : ∀ τ : ℝ, HasDerivAt v_ext (G (v_ext τ)) τ := fun τ ↦ by
      rcases lt_trichotomy τ 0 with hlt | rfl | hgt
      · refine ((hasDerivWithinAt_univ.mp (hlog_p τ (mem_univ τ))).congr_of_eventuallyEq
            ?_).congr_deriv ?_
        · filter_upwards [Iio_mem_nhds hlt] with s hs; exact hv_ext_lt s hs
        · rw [hv_ext_lt τ hlt]; simp [G, simplexExp_simplexLog]
      · have hright : HasDerivWithinAt v_ext (G (v_ext 0)) (Ici 0) 0 := by
          refine ((hlog_lift 0 le_rfl).congr_of_eventuallyEq ?_ ?_).congr_deriv ?_
          · filter_upwards [self_mem_nhdsWithin] with s hs; exact hv_ext_eq s hs
          · exact hv_ext_eq 0 le_rfl
          · rw [hv_ext_eq 0 le_rfl]; simp [G, simplexExp_simplexLog]
        have hleft : HasDerivWithinAt v_ext (G (v_ext 0)) (Iic 0) 0 := by
          refine
            (((hlog_p 0 (mem_univ 0)).mono (subset_univ _)).congr_of_eventuallyEq ?_
              ?_).congr_deriv ?_
          · filter_upwards [self_mem_nhdsWithin] with s (hs : s ≤ 0)
            rcases eq_or_lt_of_le hs with rfl | hlt0
            · simp [v_ext, hp0, hp_lift0]
            · exact hv_ext_lt s hlt0
          · simp [v_ext, hp0, hp_lift0]
          · simp [v_ext, hp0, hp_lift0, G]
        exact hasDerivWithinAt_univ.mp (by simpa [Iic_union_Ici] using hleft.union hright)
      · refine (((hlog_lift τ hgt.le).hasDerivAt (Ici_mem_nhds hgt)).congr_of_eventuallyEq
            ?_).congr_deriv ?_
        · filter_upwards [Ioi_mem_nhds hgt] with s hs; exact hv_ext_eq s (le_of_lt hs)
        · rw [hv_ext_eq τ hgt.le]; simp [G, simplexExp_simplexLog]
    obtain ⟨w, _, hw_uniq⟩ := exists_unique_integralCurve_of_lipschitz hK_G' (simplexLog p₀ p₀).1
    have h1 : v_ext = w := hw_uniq v_ext ⟨by simp [v_ext, hp_lift0], hv_ext_sol⟩
    have h2 : (fun τ ↦ (simplexLog p₀ (p τ)).1) = w := hw_uniq _
      ⟨by simp [hp0], fun τ ↦ by
        simpa [G, simplexExp_simplexLog] using hasDerivWithinAt_univ.mp (hlog_p τ (mem_univ τ))⟩
    intro t ht
    have heq_t : (simplexLog p₀ (p t)).1 = (simplexLog p₀ (p_lift t)).1 := by
      have := congrFun (h2.trans h1.symm) t; rwa [hv_ext_eq t ht] at this
    have hexp := congrArg (fun u : TangentSimplex 3 ↦ simplexExp p₀ u) (Subtype.ext heq_t)
    simpa [simplexExp_simplexLog] using hexp
  have hp_nonconv : ¬ ∃ p_star : ClosedSimplex 3,
      Tendsto (fun t ↦ ClosedSimplex.ofOpen (p t)) atTop (𝓝 p_star) := by
    rintro ⟨p_star, hp_tend⟩
    have hinv_tend : Tendsto (fun t ↦ stereoInv (ClosedSimplex.ofOpen (p t)).val) atTop
        (𝓝 (stereoInv p_star.val)) :=
      (continuousOn_stereoInv_nonneg p_star.val p_star.nonneg).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          ((ClosedSimplex.isInducing_val 3).continuous.tendsto p_star |>.comp hp_tend)
          (Filter.Eventually.of_forall fun t ↦ (p t).nonneg))
    have hev_z : (fun t ↦ stereoInv (ClosedSimplex.ofOpen (p t)).val) =ᶠ[atTop] z := by
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      change stereoInv (p t).val = z t; rw [hp_agree t ht]
      have hlift_t : p_lift t = stereoOpenSimplex (z t) (hz_bound t ht) := by
        dsimp [p_lift]; split_ifs with h
        · rfl
        · exact absurd (hz_bound t ht) h
      rw [hlift_t, stereoInv_stereoOpenSimplex]
    exact hz_nonconv ⟨stereoInv p_star.val, hinv_tend.congr' hev_z⟩
  let J₁ : EuclideanSpace ℝ (Fin 1 × Fin 3) → ℝ := J ∘ row0Equiv
  have hJ₁_cd : ContDiff ℝ ∞ J₁ :=
    hJ_cd.comp row0Equiv.toContinuousLinearEquiv.contDiff
  have hJ₁_supp : HasCompactSupport J₁ :=
    hJ_supp.comp_homeomorph row0Equiv.toHomeomorph
  have hJ₁_tsupp : tsupport J₁ ⊆
      {Q : EuclideanSpace ℝ (Fin 1 × Fin 3) | ∀ (i : Fin 1) (j : Fin 3), 0 < Q (i, j)} := by
    have hsub : tsupport J₁ ⊆ row0Equiv ⁻¹' tsupport J :=
      closure_minimal (fun Q hQ ↦ subset_closure (by simpa [J₁] using hQ))
        ((isClosed_tsupport J).preimage row0Equiv.continuous)
    exact fun Q hQ i j ↦ by fin_cases i; exact hJ_tsupp (hsub hQ) j
  have hgradJ₁ : ∀ Q : EuclideanSpace ℝ (Fin 1 × Fin 3),
      gradient J₁ Q = row0Equiv.symm (gradient J (row0Equiv Q)) := fun Q ↦ by
    have hdiff := (hJ_cd.differentiable (by simp)).differentiableAt (x := row0Equiv Q)
    have hfd : HasFDerivAt J₁
        ((fderiv ℝ J (row0Equiv Q)).comp
          row0Equiv.toContinuousLinearEquiv.toContinuousLinearMap) Q :=
      hdiff.hasFDerivAt.comp Q row0Equiv.toContinuousLinearEquiv.hasFDerivAt
    apply ext_inner_right ℝ; intro V
    have hgf1 : inner ℝ (gradient J₁ Q) V = fderiv ℝ J₁ Q V := InnerProductSpace.toDual_symm_apply
    have hgf2 : inner ℝ (gradient J (row0Equiv Q)) (row0Equiv V) =
        fderiv ℝ J (row0Equiv Q) (row0Equiv V) :=
      InnerProductSpace.toDual_symm_apply
    rw [hgf1, hfd.fderiv, ContinuousLinearMap.comp_apply]
    change fderiv ℝ J (row0Equiv Q) (row0Equiv V) = _
    rw [← hgf2, ← row0Equiv.inner_map_map, row0Equiv.apply_symm_apply]
  have hK_J₁ : LipschitzWith K_J (gradient J₁) := by
    refine LipschitzWith.of_dist_le_mul fun Q₁ Q₂ ↦ ?_
    rw [hgradJ₁ Q₁, hgradJ₁ Q₂, row0Equiv.symm.isometry.dist_eq]
    exact (hK_J.dist_le_mul _ _).trans_eq (by rw [row0Equiv.isometry.dist_eq])
  let W₀ : ProductSimplex 1 3 := ⟨fun _ ↦ p₀⟩
  let W_sol : ℝ → ProductSimplex 1 3 := fun t ↦ ⟨fun _ ↦ p t⟩
  have hW_sol : IsProductReplicatorSol (fun Q ↦ gradient J₁ Q.val) W_sol Set.univ := fun t _ ↦ by
    have hvec : (productReplicatorOp (W_sol t) (gradient J₁ (W_sol t).val)).toAmbient =
        row0Equiv.symm (replicatorOp (p t) (gradient J (p t).val)).1 := by
      ext ⟨i, j⟩; fin_cases i
      simp only [row0Equiv_symm_apply, hgradJ₁, replicatorOp_apply, W_sol]; rfl
    rw [hvec]; exact row0Equiv.symm.toContinuousLinearEquiv.hasFDerivAt.comp_hasDerivWithinAt t
      (hp_sol t (mem_univ t))
  obtain ⟨W, ⟨hW0, hW_ode⟩, hW_uniq⟩ := exists_unique_productReplicatorSol_of_frobenius_lipschitz
    (fun W₁ W₂ ↦ by simpa only [dist_eq_norm] using hK_J₁.dist_le_mul W₁.val W₂.val) W₀
  have hW_eq : W = W_sol := (hW_uniq W_sol
    ⟨congrArg (fun q : OpenSimplex 3 ↦ (⟨fun _ ↦ q⟩ : ProductSimplex 1 3)) hp0, hW_sol⟩).symm
  refine ⟨⟨J, p₀, hJ_cd, hJ_supp, hJ_tsupp, ⟨K_J, hK_J⟩, p, ⟨⟨hp0, hp_sol⟩, hp_nonconv⟩,
      fun p' ⟨hp'0, _⟩ ↦ hp_uniq p' hp'0⟩,
    ⟨J₁, W₀, hJ₁_cd, hJ₁_supp, hJ₁_tsupp, ⟨K_J, hK_J₁⟩, W, ⟨⟨hW0, hW_ode⟩, ?_⟩,
      fun W' ⟨hW'0, _⟩ ↦ hW_uniq W' hW'0⟩⟩
  rintro ⟨W_star, hW_tend⟩
  have hrow0_cont : Continuous (fun U : ClosedProductSimplex 1 3 ↦ U 0) :=
    (continuous_apply (0 : Fin 1)).comp (ClosedProductSimplex.rowHomeomorph 1 3).continuous
  have hp_tend : Tendsto (fun t ↦ ClosedSimplex.ofOpen (p t)) atTop (𝓝 (W_star 0)) := by
    simpa [Function.comp_def, hW_eq, W_sol] using (hrow0_cont.tendsto W_star).comp hW_tend
  exact hp_nonconv ⟨W_star 0, hp_tend⟩

end SimplexAndProductLifts

end PaperLib.InformationGeometry
