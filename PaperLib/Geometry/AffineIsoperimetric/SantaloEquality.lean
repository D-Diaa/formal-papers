module

public import PaperLib.Geometry.AffineIsoperimetric.BlaschkeSantalo
public import PaperLib.Geometry.Convex.JohnUniqueness
public import PaperLib.Geometry.Convex.Polar
public import PaperLib.Geometry.Convex.Quermassintegral
public import PaperLib.Geometry.Symmetrization.Basic

import PaperLib.Geometry.Convex.MinkowskiNorm
import Mathlib.LinearAlgebra.Determinant
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Analysis.Convex.Gauge.Basic
import TauCeti.Analysis.InnerProductSpace.Adjoint
import TauCeti.Analysis.InnerProductSpace.Reflection
import TauCeti.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.MeasureTheory.Measure.Lebesgue.BrunnMinkowski.Basic
import TauCeti.MeasureTheory.Measure.Lebesgue.BrunnMinkowski.Homothety
import TauCeti.MeasureTheory.Measure.Lebesgue.OrthogonalSlices
import TauCeti.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# The Blaschke–Santaló Ellipsoid Equality Case and Concrete Witnesses

This module proves the complete ellipsoid characterization of equality in the Blaschke–Santaló
inequality for origin-symmetric convex bodies in $\mathbb{R}^n$ ($n \ge 1$) in Lean with standard
axioms, together with concrete equality and strict-inequality witnesses:

- **Ellipsoid equality characterization**: combining the Meyer–Pajor $\ell_2$-suspension
  (`PaperLib.Geometry.AffineIsoperimetric.BlaschkeSantalo`) with $45^\circ$ diagonal Steiner
  symmetrization, Kneser–Süss equality for multiplicative Brunn–Minkowski, and inductive descent
  shows that for $n \ge 1$ and an origin-symmetric convex body $K \subseteq \mathbb{R}^n$ with
  $0 \in \mathrm{int}(K)$, $\mathrm{vol}(K)\,\mathrm{vol}(K^\circ) = \mathrm{vol}(B_1)^2$ holds
  if and only if $K$ is an ellipsoid.
- **Concrete witnesses**: equality on Euclidean unit balls in arbitrary finite-dimensional real
  inner product spaces, exact Mahler volume product $\mathrm{vol}(Q)\,\mathrm{vol}(Q^\circ) = 8$
  for the planar square $Q = [-1, 1]^2$, and strict Blaschke–Santaló inequality
  $\mathrm{vol}(Q)\,\mathrm{vol}(Q^\circ) < \mathrm{vol}(B_1)^2$.

## Main declarations

- `ConvexBody.volume_mul_volume_polarBody_eq_iff_isEllipsoid`: complete characterization of
  equality in the Blaschke–Santaló inequality by ellipsoids in $\mathbb{R}^n$ ($n \ge 1$).
- `ConvexBody.volume_mul_volume_polarBody_closedBall_one`,
  `ConvexBody.zero_mem_interior_unitSquareEuclideanFinTwo`,
  `ConvexBody.volume_mul_volume_polarBody_unitSquareEuclideanFinTwo`,
  `ConvexBody.volume_mul_volume_polarBody_unitSquareEuclideanFinTwo_lt`: concrete equality and
  strict-inequality witnesses.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Metric Module Set Topology
open scoped ENNReal InnerProductSpace Pointwise RealInnerProductSpace

namespace ConvexBody

section LocalHelpers

private def initCoord {n : ℕ} : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  { toFun := fun p ↦ WithLp.toLp 2 (fun i : Fin n ↦ p i.castSucc)
    map_add' := fun _ _ ↦ by ext i; rfl
    map_smul' := fun _ _ ↦ by ext i; rfl
    cont := by
      change Continuous (WithLp.toLp 2 ∘ (fun p : Fin (n + 1) → ℝ ↦ fun i : Fin n ↦ p i.castSucc) ∘
        WithLp.ofLp)
      exact (PiLp.continuous_toLp 2 _).comp
        ((continuous_pi fun i ↦ continuous_apply i.castSucc).comp (PiLp.continuous_ofLp 2 _)) }

private def snocCoord {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (z : ℝ) :
    EuclideanSpace ℝ (Fin (n + 1)) :=
  WithLp.toLp 2 (Fin.snoc (α := fun _ : Fin (n + 1) ↦ ℝ) (fun i ↦ x i) z)

private lemma initCoord_snocCoord {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (z : ℝ) :
    initCoord (snocCoord x z) = x := by ext i; simp [initCoord, snocCoord]

private lemma lastCoord_snocCoord {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (z : ℝ) :
    (snocCoord x z) (Fin.last n) = z := by simp [snocCoord]

private lemma snocCoord_initCoord_last {n : ℕ} (p : EuclideanSpace ℝ (Fin (n + 1))) :
    snocCoord (initCoord p) (p (Fin.last n)) = p := by
  ext i; exact congrFun (Fin.snoc_init_self (WithLp.ofLp p)) i

private lemma snocCoord_add {n : ℕ} (x₁ x₂ : EuclideanSpace ℝ (Fin n)) (z₁ z₂ : ℝ) :
    snocCoord (x₁ + x₂) (z₁ + z₂) = snocCoord x₁ z₁ + snocCoord x₂ z₂ := by
  ext i; refine Fin.lastCases (by simp [lastCoord_snocCoord]) (fun j ↦ ?_) i
  change (initCoord (snocCoord (x₁ + x₂) (z₁ + z₂))) j =
    (initCoord (snocCoord x₁ z₁ + snocCoord x₂ z₂)) j
  rw [initCoord_snocCoord, map_add, initCoord_snocCoord, initCoord_snocCoord]

private lemma snocCoord_smul {n : ℕ} (c : ℝ) (x : EuclideanSpace ℝ (Fin n)) (z : ℝ) :
    snocCoord (c • x) (c * z) = c • snocCoord x z := by
  ext i; refine Fin.lastCases (by simp [lastCoord_snocCoord]) (fun j ↦ ?_) i
  change (initCoord (snocCoord (c • x) (c * z))) j = (initCoord (c • snocCoord x z)) j
  rw [initCoord_snocCoord, map_smul, initCoord_snocCoord]

private lemma snocCoord_neg {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (z : ℝ) :
    snocCoord (-x) (-z) = -snocCoord x z := by simpa using snocCoord_smul (-1) x z

private lemma snocCoord_zero {n : ℕ} : snocCoord (0 : EuclideanSpace ℝ (Fin n)) 0 = 0 := by
  simpa using snocCoord_smul 0 0 0

private lemma inner_eq_initCoord_add_last {n : ℕ} (p q : EuclideanSpace ℝ (Fin (n + 1))) :
    ⟪p, q⟫_ℝ = ⟪initCoord p, initCoord q⟫_ℝ + p (Fin.last n) * q (Fin.last n) := by
  rw [PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_castSucc]
  simp only [RCLike.inner_apply, conj_trivial]; congr 1; ring

private lemma norm_sq_eq_initCoord_add_last {n : ℕ} (p : EuclideanSpace ℝ (Fin (n + 1))) :
    ‖p‖ ^ 2 = ‖initCoord p‖ ^ 2 + (p (Fin.last n)) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, inner_eq_initCoord_add_last, sq]

private def snocLinearIsometryEquiv (n : ℕ) :
    WithLp 2 (EuclideanSpace ℝ (Fin n) × ℝ) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + 1)) where
  toFun p := snocCoord (WithLp.ofLp p).1 (WithLp.ofLp p).2
  invFun q := WithLp.toLp 2 (initCoord q, q (Fin.last n))
  map_add' _ _ := snocCoord_add _ _ _ _
  map_smul' c _ := snocCoord_smul c _ _
  left_inv p := by
    apply (WithLp.ofLp_injective 2); ext : 1
    · exact initCoord_snocCoord _ _
    · exact lastCoord_snocCoord _ _
  right_inv := snocCoord_initCoord_last
  norm_map' p := by
    change ‖snocCoord (WithLp.ofLp p).1 (WithLp.ofLp p).2‖ = ‖p‖
    have hsq : ‖snocCoord (WithLp.ofLp p).1 (WithLp.ofLp p).2‖ ^ 2 = ‖p‖ ^ 2 := by
      rw [norm_sq_eq_initCoord_add_last, initCoord_snocCoord, lastCoord_snocCoord,
        WithLp.prod_norm_sq_eq_of_L2]; simp [Real.norm_eq_abs, sq_abs]
    nlinarith [norm_nonneg (snocCoord (WithLp.ofLp p).1 (WithLp.ofLp p).2), norm_nonneg p]

private lemma continuous_gauge_of_zero_mem_interior {n : ℕ}
    (K : ConvexBody (EuclideanSpace ℝ (Fin n)))
    (hK0 : (0 : EuclideanSpace ℝ (Fin n)) ∈ interior (K : Set (EuclideanSpace ℝ (Fin n)))) :
    Continuous (gauge (K : Set (EuclideanSpace ℝ (Fin n)))) := by
  rw [show gauge (K : Set (EuclideanSpace ℝ (Fin n))) = (K.polarBody hK0).innerSupportFun from
    funext (K.gauge_eq_innerSupportFun_polarBody hK0)]
  exact (K.polarBody hK0).continuous_innerSupportFun

private lemma l2Suspension_const_pos (n : ℕ) :
    0 < ∫ z in Icc (-1 : ℝ) 1, (1 - z ^ 2) ^ ((n : ℝ) / 2) := by
  have hB_susp := volume_l2Suspension
    (closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 zero_le_one)
    (zero_mem_interior_closedBall zero_lt_one)
  rw [l2Suspension_closedBall_one, coe_closedBall, coe_closedBall] at hB_susp
  have hB1_pos : 0 < volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :=
    ENNReal.toReal_pos
      ((Metric.isOpen_ball.measure_pos volume (Metric.nonempty_ball.mpr zero_lt_one)).trans_le
        (measure_mono Metric.ball_subset_closedBall)).ne'
      Metric.isBounded_closedBall.measure_lt_top.ne
  nlinarith [hB_susp, hB1_pos,
    (measureReal_nonneg : 0 ≤ volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1))]

private lemma polarHyperplaneSlice_neg_eq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {K : ConvexBody E}
    (hK_symm : K.IsOriginSymmetric) (hK0 : (0 : E) ∈ interior (K : Set E)) (u : E) (t : ℝ) :
    K.polarHyperplaneSlice hK0 u (-t) = -(K.polarHyperplaneSlice hK0 u t) := by
  have hP_symm := hK_symm.polarBody hK0
  ext y; rw [Set.mem_neg, mem_polarHyperplaneSlice, mem_polarHyperplaneSlice]
  have hneg : -((y : E) + (-t) • u) = ((-y : (ℝ ∙ u)ᗮ) : E) + t • u := by push_cast; module
  exact ⟨fun h ↦ hneg ▸ hP_symm.neg_mem h, fun h ↦ by
    have h' := hP_symm.neg_mem h; rwa [← hneg, neg_neg] at h'⟩

private lemma isClosed_polarHyperplaneSlice {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (K : ConvexBody E)
    (hK0 : (0 : E) ∈ interior (K : Set E)) (u : E) (t : ℝ) :
    IsClosed (K.polarHyperplaneSlice hK0 u t) :=
  (K.polarBody hK0).isClosed.preimage (continuous_subtype_val.add continuous_const)

private lemma volume_polarHyperplaneSlice_le_mid {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (K : ConvexBody E) (hK_symm : K.IsOriginSymmetric)
    (hK0 : (0 : E) ∈ interior (K : Set E)) (u : E) (t : ℝ) :
    volume (K.polarHyperplaneSlice hK0 u t) ≤
      volume ((1 / 2 : ℝ) • K.polarHyperplaneSlice hK0 u t +
        (1 / 2 : ℝ) • K.polarHyperplaneSlice hK0 u (-t)) := by
  set H := K.polarHyperplaneSlice hK0 u t
  set Hneg := K.polarHyperplaneSlice hK0 u (-t)
  have hvol_eq : volume Hneg = volume H := by
    change volume (K.polarHyperplaneSlice hK0 u (-t)) = volume H
    rw [polarHyperplaneSlice_neg_eq hK_symm hK0 u t, Measure.measure_neg]
  have hBM := TauCeti.volume_rpow_mul_volume_rpow_le (A := K.polarHyperplaneSlice hK0 u t)
    (isClosed_polarHyperplaneSlice K hK0 u (-t)).measurableSet.nullMeasurableSet
    (θ := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
  rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, hvol_eq,
    ← ENNReal.rpow_add_of_nonneg _ _ (by positivity) (by positivity)] at hBM
  norm_num at hBM; simpa only [one_div] using hBM

end LocalHelpers

/-! ### 1. Ellipsoid Characterization of Equality in the Blaschke–Santaló Inequality -/

section BlaschkeSantaloEquality

open PaperLib.ConvexBody (mapCLM coe_mapCLM)

/-- An origin-symmetric ellipsoid has center `0`, hence equals `T '' closedBall 0 1` for a linear
equivalence `T`. -/
private lemma exists_linearEquiv_image_closedBall_of_isOriginSymmetric_isEllipsoid {n : ℕ}
    {K : ConvexBody (EuclideanSpace ℝ (Fin n))}
    (hK_symm : K.IsOriginSymmetric)
    (hEll : Convex.IsEllipsoid (K : Set (EuclideanSpace ℝ (Fin n)))) :
    ∃ T : EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n),
      (K : Set (EuclideanSpace ℝ (Fin n))) =
        T '' Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 := by
  obtain ⟨T, c, hK_eq⟩ := Convex.isEllipsoid_iff_exists_linearEquiv_add.mp hEll
  have hc0 : c = 0 := by
    let negL : EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n) := LinearEquiv.neg ℝ
    have hneg_img : (fun x ↦ (T.trans negL) x + (-c)) ''
        Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 =
        (fun x ↦ T x + c) '' Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 := by
      have hlhs : (fun x ↦ (T.trans negL) x + (-c)) '' Metric.closedBall 0 1 =
          -(K : Set (EuclideanSpace ℝ (Fin n))) := by
        rw [hK_eq]; ext y; simp only [mem_image, mem_closedBall_zero_iff, Set.mem_neg]
        constructor
        · rintro ⟨x, hx, hxy⟩; refine ⟨x, hx, ?_⟩
          change -(T x) + -c = y at hxy; rw [← hxy]; abel
        · rintro ⟨x, hx, hxy⟩; refine ⟨x, hx, ?_⟩
          change -(T x) + -c = y
          rw [← neg_eq_iff_eq_neg.mpr hxy]; abel
      rw [hlhs, hK_symm.neg_coe, hK_eq]
    have h2 : (2 : ℝ) • c = 0 := by
      rw [two_smul]
      exact add_eq_zero_iff_eq_neg.mpr (Convex.IsEllipsoid.center_unique hneg_img).symm
    exact (smul_eq_zero.mp h2).resolve_left (by norm_num)
  subst hc0; exact ⟨T, by simpa using hK_eq⟩

private lemma isEllipsoid_of_dim_one {K : ConvexBody (EuclideanSpace ℝ (Fin 1))}
    (hK_symm : K.IsOriginSymmetric)
    (hK0 : (0 : EuclideanSpace ℝ (Fin 1)) ∈ interior (K : Set (EuclideanSpace ℝ (Fin 1)))) :
    Convex.IsEllipsoid (K : Set (EuclideanSpace ℝ (Fin 1))) := by
  let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  have he₀ : ‖e₀‖ = 1 := by simp [e₀, PiLp.norm_single]
  have hcoord : ∀ x : EuclideanSpace ℝ (Fin 1), x = (x 0) • e₀ := fun x ↦ by
    ext i; fin_cases i; simp [e₀]
  have hnorm : ∀ x : EuclideanSpace ℝ (Fin 1), ‖x‖ = |x 0| := fun x ↦ by
    conv_lhs => rw [hcoord x]; rw [norm_smul, he₀, mul_one, Real.norm_eq_abs]
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hK0)
  have hmem_half : (ε / 2) • e₀ ∈ K := hball (by
    rw [Metric.mem_ball, dist_zero_right, norm_smul, he₀, mul_one,
      Real.norm_of_nonneg (half_pos hε).le]; exact half_lt_self hε)
  set r := K.circumradius
  have hr_pos : 0 < r := lt_of_lt_of_le (half_pos hε) (by
    simpa [norm_smul, he₀, Real.norm_of_nonneg (half_pos hε).le] using
      K.norm_le_circumradius hmem_half)
  obtain ⟨x_max, hx_max_mem, hx_max⟩ := K.isCompact.exists_isMaxOn K.nonempty
    continuous_norm.continuousOn
  have hnorm_max : ‖x_max‖ = r := le_antisymm (K.norm_le_circumradius hx_max_mem)
    (K.circumradius_le_iff.mpr fun y hy ↦ hx_max hy)
  have hre₀_mem : r • e₀ ∈ K := by
    have habs : |x_max 0| = r := by rwa [← hnorm x_max]
    rcases abs_cases (x_max 0) with ⟨hEq, -⟩ | ⟨hEq, -⟩
    · have hx_eq : x_max = r • e₀ := by conv_lhs => rw [hcoord x_max]; rw [← hEq, habs]
      rwa [← hx_eq]
    · have hx_eq : -x_max = r • e₀ := by
        conv_lhs => rw [hcoord (-x_max)]; rw [PiLp.neg_apply, show -x_max 0 = r by linarith]
      exact hx_eq ▸ hK_symm.neg_mem hx_max_mem
  have hK_eq : (K : Set (EuclideanSpace ℝ (Fin 1))) = Metric.closedBall 0 r := by
    ext x; rw [mem_closedBall_zero_iff]
    refine ⟨fun hx ↦ K.norm_le_circumradius hx, fun hx ↦ ?_⟩
    rw [hnorm x, abs_le] at hx
    have hcomb : x = ((1 + x 0 / r) / 2) • (r • e₀) + ((1 - x 0 / r) / 2) • (-(r • e₀)) := by
      conv_lhs => rw [hcoord x]
      rw [smul_neg, ← sub_eq_add_neg, ← sub_smul, smul_smul]; congr 1; field_simp [hr_pos.ne']; ring
    rw [hcomb]
    have h1 : -1 ≤ x 0 / r := (le_div_iff₀ hr_pos).mpr (by linarith [hx.1])
    have h2 : x 0 / r ≤ 1 := (div_le_iff₀ hr_pos).mpr (by linarith [hx.2])
    exact K.convex hre₀_mem (hK_symm.neg_mem hre₀_mem) (by linarith) (by linarith) (by ring)
  exact hK_eq ▸ Convex.isEllipsoid_closedBall 0 hr_pos

private lemma isEllipsoid_l2Suspension_of_isEllipsoid {d : ℕ}
    {K' : ConvexBody (EuclideanSpace ℝ (Fin d))}
    (hK'_symm : K'.IsOriginSymmetric)
    (hK'0 : (0 : EuclideanSpace ℝ (Fin d)) ∈ interior (K' : Set (EuclideanSpace ℝ (Fin d))))
    (hEll : Convex.IsEllipsoid (K' : Set (EuclideanSpace ℝ (Fin d)))) :
    Convex.IsEllipsoid ((K'.l2Suspension hK'0 : ConvexBody (EuclideanSpace ℝ (Fin (d + 1)))) :
      Set (EuclideanSpace ℝ (Fin (d + 1)))) := by
  obtain ⟨T', hK'_eq⟩ :=
    exists_linearEquiv_image_closedBall_of_isOriginSymmetric_isEllipsoid hK'_symm hEll
  have hK'_pre : (K' : Set (EuclideanSpace ℝ (Fin d))) =
      T'.symm.toLinearMap ⁻¹' Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1 := by
    rw [hK'_eq]; ext x; simp only [mem_image, mem_preimage, LinearEquiv.coe_coe]
    exact ⟨fun ⟨u, hu, hux⟩ ↦ by rwa [← hux, T'.symm_apply_apply],
      fun hx ↦ ⟨T'.symm x, hx, T'.apply_symm_apply x⟩⟩
  have hgauge : ∀ x : EuclideanSpace ℝ (Fin d),
      gauge (K' : Set (EuclideanSpace ℝ (Fin d))) x = ‖T'.symm x‖ := fun x ↦ by
    rw [hK'_pre, LinearMap.gauge_preimage, gauge_closedBall zero_le_one, div_one]; rfl
  let T_lift : EuclideanSpace ℝ (Fin (d + 1)) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin (d + 1)) :=
    { toFun := fun p ↦ snocCoord (T' (initCoord p)) (p (Fin.last d))
      invFun := fun q ↦ snocCoord (T'.symm (initCoord q)) (q (Fin.last d))
      map_add' := fun _ _ ↦ by rw [map_add, map_add, PiLp.add_apply, snocCoord_add]
      map_smul' := fun c _ ↦ by
        rw [map_smul, map_smul, PiLp.smul_apply, smul_eq_mul, snocCoord_smul]; rfl
      left_inv := fun p ↦ by
        dsimp
        rw [initCoord_snocCoord, lastCoord_snocCoord, T'.symm_apply_apply, snocCoord_initCoord_last]
      right_inv := fun q ↦ by
        dsimp
        rw [initCoord_snocCoord, lastCoord_snocCoord, T'.apply_symm_apply,
          snocCoord_initCoord_last] }
  rw [Convex.isEllipsoid_iff_exists_linearEquiv_add]; refine ⟨T_lift, 0, ?_⟩
  ext q; simp only [add_zero, mem_image, mem_closedBall_zero_iff, SetLike.mem_coe, mem_l2Suspension]
  change (gauge (K' : Set (EuclideanSpace ℝ (Fin d))) (initCoord q) ^ 2 +
      (q (Fin.last d)) ^ 2 ≤ 1) ↔ ∃ p, ‖p‖ ≤ 1 ∧ T_lift p = q
  rw [hgauge]
  have hnorm_symm : ‖T_lift.symm q‖ ^ 2 = ‖T'.symm (initCoord q)‖ ^ 2 + (q (Fin.last d)) ^ 2 := by
    change ‖snocCoord (T'.symm (initCoord q)) (q (Fin.last d))‖ ^ 2 = _
    rw [norm_sq_eq_initCoord_add_last, initCoord_snocCoord, lastCoord_snocCoord]
  rw [← hnorm_symm]
  exact ⟨fun hle ↦ ⟨T_lift.symm q, by nlinarith [norm_nonneg (T_lift.symm q)],
      T_lift.apply_symm_apply q⟩,
    fun ⟨p, hp, hq⟩ ↦ by subst hq; rw [T_lift.symm_apply_apply]; nlinarith [norm_nonneg p]⟩

private lemma ae_polarHyperplaneSlice_mid_eq_of_mahler_eq
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {P : ConvexBody E} (hP_symm : P.IsOriginSymmetric)
    (hP0 : (0 : E) ∈ interior (P : Set E))
    (hMahler : volume.real (P : Set E) * volume.real (P.polarBody hP0 : Set E) =
      volume.real (Metric.closedBall (0 : E) 1) ^ 2)
    {u : E} (hu : ‖u‖ = 1) :
    ∀ᵐ t : ℝ ∂volume,
      volume ((1 / 2 : ℝ) • P.polarHyperplaneSlice hP0 u t +
        (1 / 2 : ℝ) • P.polarHyperplaneSlice hP0 u (-t)) =
      volume (P.polarHyperplaneSlice hP0 u t) := by
  set SP := P.steinerSymmetral u
  have hSP0 : (0 : E) ∈ interior (SP : Set E) := zero_mem_interior_steinerSymmetral hP0 u
  have hvol_P_pos : 0 < volume.real (P : Set E) :=
    ENNReal.toReal_pos
      ((isOpen_interior.measure_pos volume ⟨0, hP0⟩).trans_le (measure_mono interior_subset)).ne'
      P.isCompact.measure_lt_top.ne
  have hBS_SP := volume_mul_volume_polarBody_le (hP_symm.steinerSymmetral u) hSP0
  rw [P.volume_steinerSymmetral u, ← hMahler] at hBS_SP
  have hpol_real_eq : volume.real (P.polarBody hP0 : Set E) =
      volume.real (SP.polarBody hSP0 : Set E) :=
    le_antisymm (volume_polarBody_le_steinerSymmetral hP_symm hP0 u)
      (le_of_mul_le_mul_left hBS_SP hvol_P_pos)
  have hpol_vol_eq : volume (P.polarBody hP0 : Set E) = volume (SP.polarBody hSP0 : Set E) := by
    rw [← ENNReal.ofReal_toReal (P.polarBody hP0).isCompact.measure_lt_top.ne,
      ← ENNReal.ofReal_toReal (SP.polarBody hSP0).isCompact.measure_lt_top.ne]
    exact congrArg ENNReal.ofReal hpol_real_eq
  let f : ℝ → ℝ≥0∞ := fun t ↦ volume (P.polarHyperplaneSlice hP0 u t)
  let m : ℝ → ℝ≥0∞ := fun t ↦ volume ((1 / 2 : ℝ) • P.polarHyperplaneSlice hP0 u t +
    (1 / 2 : ℝ) • P.polarHyperplaneSlice hP0 u (-t))
  let g : ℝ → ℝ≥0∞ := fun t ↦ volume (SP.polarHyperplaneSlice hSP0 u t)
  have hg_meas : Measurable g :=
    TauCeti.measurable_volume_hyperplaneSection u hu (SP.polarBody hSP0).isClosed.measurableSet
  have h_f_le_m : ∀ t, f t ≤ m t := fun t ↦ volume_polarHyperplaneSlice_le_mid P hP_symm hP0 u t
  have h_m_le_g : ∀ t, m t ≤ g t := fun t ↦
    measure_mono (meyer_pajor_polarHyperplaneSlice_subset P hP0 hu t)
  have hint_f : ∫⁻ t, f t = volume (P.polarBody hP0 : Set E) :=
    (TauCeti.volume_eq_lintegral_volume_hyperplaneSection u hu
      (P.polarBody hP0).isClosed.measurableSet.nullMeasurableSet).symm
  have hint_g : ∫⁻ t, g t = volume (SP.polarBody hSP0 : Set E) :=
    (TauCeti.volume_eq_lintegral_volume_hyperplaneSection u hu
      (SP.polarBody hSP0).isClosed.measurableSet.nullMeasurableSet).symm
  have hf_fin : ∫⁻ t, f t ≠ ∞ := hint_f ▸ (P.polarBody hP0).isCompact.measure_lt_top.ne
  have h_fg_ae : f =ᵐ[volume] g :=
    (lintegral_eq_iff_ae_eq_of_ae_le hf_fin hg_meas.aemeasurable
      (Eventually.of_forall fun t ↦ (h_f_le_m t).trans (h_m_le_g t))).mp
      (by rw [hint_f, hint_g, hpol_vol_eq])
  filter_upwards [h_fg_ae] with t ht
  exact le_antisymm ((h_m_le_g t).trans ht.symm.le) (h_f_le_m t)

private lemma symm_polarHyperplaneSlice_of_mid_eq {n : ℕ}
    {KS : ConvexBody (EuclideanSpace ℝ (Fin (n + 1)))} (hKS_symm : KS.IsOriginSymmetric)
    (hKS0 : (0 : EuclideanSpace ℝ (Fin (n + 1))) ∈
      interior (KS : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    (N : EuclideanSpace ℝ (Fin n) → ℝ)
    (hN_cont : Continuous N) (hN_le : ∀ y, ‖y‖ ≤ N y)
    (hN_sq : ∀ (c : ℝ) (y : EuclideanSpace ℝ (Fin n)), N (c • y) ^ 2 = c ^ 2 * N y ^ 2)
    (hmem_KSP : ∀ q : EuclideanSpace ℝ (Fin (n + 1)),
      q ∈ KS.polarBody hKS0 ↔ N (initCoord q) ^ 2 + (q (Fin.last n)) ^ 2 ≤ 1)
    (u_diag : EuclideanSpace ℝ (Fin (n + 1))) (hu_norm : ‖u_diag‖ = 1)
    (w_sub : (ℝ ∙ u_diag)ᗮ) (hw_norm : ‖w_sub‖ = 1)
    (a_vec b_vec : EuclideanSpace ℝ (Fin (n + 1)))
    (e_last : EuclideanSpace ℝ (Fin n))
    (hs2i : ℝ) (hs2i_sq : hs2i ^ 2 = 1 / 2)
    (hN_elast : N e_last = 1)
    (hinit_tu : ∀ t : ℝ, initCoord (t • u_diag) = (t * hs2i) • e_last)
    (hlast_tu : ∀ t : ℝ, (t • u_diag) (Fin.last n) = t * hs2i)
    (hvec_eq : ∀ t s : ℝ,
      ((s • w_sub : (ℝ ∙ u_diag)ᗮ) : EuclideanSpace ℝ (Fin (n + 1))) + t • u_diag =
      ((t + s) * hs2i) • a_vec + ((t - s) * hs2i) • b_vec)
    (hinit_ab : ∀ α β : ℝ, initCoord (α • a_vec + β • b_vec) = α • e_last)
    (hlast_ab : ∀ α β : ℝ, (α • a_vec + β • b_vec) (Fin.last n) = β)
    {t : ℝ} (ht0 : 0 < t) (ht_hi : t < hs2i)
    (hmid_eq : volume ((1 / 2 : ℝ) • KS.polarHyperplaneSlice hKS0 u_diag t +
      (1 / 2 : ℝ) • KS.polarHyperplaneSlice hKS0 u_diag (-t)) =
      volume (KS.polarHyperplaneSlice hKS0 u_diag t)) :
    -(KS.polarHyperplaneSlice hKS0 u_diag t) = KS.polarHyperplaneSlice hKS0 u_diag t := by
  set H := KS.polarHyperplaneSlice hKS0 u_diag t
  rw [polarHyperplaneSlice_neg_eq hKS_symm hKS0 u_diag t] at hmid_eq
  have ht_sq_lt : t ^ 2 < 1 / 2 := by
    linarith [pow_lt_pow_left₀ ht_hi ht0.le (by norm_num : 2 ≠ 0), hs2i_sq]
  have hH_conv : Convex ℝ H := by
    intro y₁ hy₁ y₂ hy₂ c₁ c₂ hc₁ hc₂ hc12
    rw [mem_polarHyperplaneSlice] at hy₁ hy₂ ⊢
    have hcomb : (((c₁ • y₁ + c₂ • y₂ : (ℝ ∙ u_diag)ᗮ) : EuclideanSpace ℝ (Fin (n + 1))) +
        t • u_diag) =
        c₁ • ((y₁ : EuclideanSpace ℝ (Fin (n + 1))) + t • u_diag) +
          c₂ • ((y₂ : EuclideanSpace ℝ (Fin (n + 1))) + t • u_diag) := by
      have hcoe : (((c₁ • y₁ + c₂ • y₂ : (ℝ ∙ u_diag)ᗮ) : EuclideanSpace ℝ (Fin (n + 1)))) =
          c₁ • (y₁ : EuclideanSpace ℝ (Fin (n + 1))) +
            c₂ • (y₂ : EuclideanSpace ℝ (Fin (n + 1))) := rfl
      rw [hcoe]
      calc c₁ • (y₁ : EuclideanSpace ℝ (Fin (n + 1))) +
            c₂ • (y₂ : EuclideanSpace ℝ (Fin (n + 1))) + t • u_diag
          = c₁ • (y₁ : EuclideanSpace ℝ (Fin (n + 1))) +
              c₂ • (y₂ : EuclideanSpace ℝ (Fin (n + 1))) + (1 : ℝ) • (t • u_diag) := by
            rw [one_smul]
        _ = c₁ • (y₁ : EuclideanSpace ℝ (Fin (n + 1))) +
              c₂ • (y₂ : EuclideanSpace ℝ (Fin (n + 1))) + (c₁ + c₂) • (t • u_diag) := by
            rw [hc12]
        _ = _ := by rw [add_smul]; module
    rw [hcomb]
    exact (KS.polarBody hKS0).convex hy₁ hy₂ hc₁ hc₂ hc12
  have hH_sub_ball : ∀ y ∈ H, ‖y‖ ^ 2 ≤ 1 - t ^ 2 := fun y hy ↦ by
    have hmem := (hmem_KSP ((y : EuclideanSpace ℝ (Fin (n + 1))) + t • u_diag)).mp hy
    have hsq := pow_le_pow_left₀ (norm_nonneg _)
      (hN_le (initCoord ((y : EuclideanSpace ℝ (Fin (n + 1))) + t • u_diag))) 2
    have hnorm_le : ‖(y : EuclideanSpace ℝ (Fin (n + 1))) + t • u_diag‖ ^ 2 ≤ 1 := by
      rw [norm_sq_eq_initCoord_add_last]; linarith
    have horth1 : ⟪(y : EuclideanSpace ℝ (Fin (n + 1))), t • u_diag⟫_ℝ = 0 := by
      rw [real_inner_smul_right, real_inner_comm,
        Submodule.mem_orthogonal_singleton_iff_inner_right.mp y.2, mul_zero]
    have horth2 : ⟪t • u_diag, (y : EuclideanSpace ℝ (Fin (n + 1)))⟫_ℝ = 0 := by
      rw [real_inner_comm, horth1]
    have hpyth : ‖(y : EuclideanSpace ℝ (Fin (n + 1))) + t • u_diag‖ ^ 2 = ‖y‖ ^ 2 + t ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right,
        real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, horth1, horth2,
        norm_smul, hu_norm, mul_one, Real.norm_eq_abs, sq_abs]
      change ‖y‖ ^ 2 + 0 + (0 + t ^ 2) = ‖y‖ ^ 2 + t ^ 2
      ring
    linarith
  have hH_comp : IsCompact H :=
    Metric.isCompact_of_isClosed_isBounded (isClosed_polarHyperplaneSlice KS hKS0 u_diag t)
      (isBounded_iff_forall_norm_le.mpr ⟨1, fun y hy ↦ by
        nlinarith [hH_sub_ball y hy, norm_nonneg y, sq_nonneg t]⟩)
  have htu_int : t • u_diag ∈
      interior (KS.polarBody hKS0 : Set (EuclideanSpace ℝ (Fin (n + 1)))) := by
    have hf_cont : Continuous (fun q : EuclideanSpace ℝ (Fin (n + 1)) ↦
        N (initCoord q) ^ 2 + (q (Fin.last n)) ^ 2) :=
      ((hN_cont.comp initCoord.continuous).pow 2).add
        ((PiLp.continuous_apply 2 _ (Fin.last n)).pow 2)
    refine mem_interior.mpr ⟨{q | N (initCoord q) ^ 2 + (q (Fin.last n)) ^ 2 < 1},
      fun q (hq : _ < 1) ↦ (hmem_KSP q).mpr hq.le, isOpen_lt hf_cont continuous_const, ?_⟩
    change N (initCoord (t • u_diag)) ^ 2 + ((t • u_diag) (Fin.last n)) ^ 2 < 1
    rw [hinit_tu t, hlast_tu t, hN_sq, hN_elast, one_pow, mul_one, mul_pow, hs2i_sq]; linarith
  have hH_vol_pos : 0 < volume H := by
    let U_sub : Set (ℝ ∙ u_diag)ᗮ := {y : (ℝ ∙ u_diag)ᗮ |
      (y : EuclideanSpace ℝ (Fin (n + 1))) + t • u_diag ∈
        interior (KS.polarBody hKS0 : Set (EuclideanSpace ℝ (Fin (n + 1))))}
    have hU_open : IsOpen U_sub :=
      isOpen_interior.preimage (continuous_subtype_val.add continuous_const)
    have h0_mem : (0 : (ℝ ∙ u_diag)ᗮ) ∈ U_sub := by
      change ((0 : (ℝ ∙ u_diag)ᗮ) : EuclideanSpace ℝ (Fin (n + 1))) + t • u_diag ∈
        interior (KS.polarBody hKS0 : Set (EuclideanSpace ℝ (Fin (n + 1))))
      rw [ZeroMemClass.coe_zero, zero_add]; exact htu_int
    exact (hU_open.measure_pos volume ⟨0, h0_mem⟩).trans_le
      (measure_mono fun y hy ↦ (hmem_KSP _).mpr ((hmem_KSP _).mp (interior_subset hy)))
  have hneg_vol : volume (-H) = volume H := by
    have hneg : -H = ((-1 : ℝ) • H) := by simp
    rw [hneg, Measure.addHaar_smul volume (-1) H, abs_pow, abs_neg, abs_one, one_pow,
      ENNReal.ofReal_one, one_mul]
  have hKS_eq : volume ((1 - (1 / 2 : ℝ)) • H + (1 / 2 : ℝ) • (-H)) ≤
      volume H ^ (1 - (1 / 2 : ℝ)) * volume (-H) ^ (1 / 2 : ℝ) := by
    have h12 : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
    have hrp : volume H ^ (1 / 2 : ℝ) * volume H ^ (1 / 2 : ℝ) = volume H := by
      rw [← ENNReal.rpow_add_of_nonneg (1 / 2 : ℝ) (1 / 2 : ℝ) (by norm_num) (by norm_num)]
      norm_num
    rw [h12, hmid_eq, hneg_vol, hrp]
  obtain ⟨v_t, hv_t⟩ := hH_conv.exists_eq_vadd_of_volume_le hH_comp hH_vol_pos.ne'
    hH_conv.neg hH_comp.neg (hneg_vol ▸ hH_vol_pos.ne')
    (by norm_num) (by norm_num) hKS_eq
  set r := Real.sqrt (1 - t ^ 2)
  have hr_sq : r ^ 2 = 1 - t ^ 2 := Real.sq_sqrt (by linarith)
  have hsw_mem : ∀ s : ℝ, s ^ 2 = r ^ 2 → s • w_sub ∈ H := fun s hs_sq ↦ by
    rw [mem_polarHyperplaneSlice, hmem_KSP, hvec_eq t s, hinit_ab, hlast_ab, hN_sq, hN_elast,
      one_pow, mul_one, mul_pow, mul_pow, hs2i_sq]
    linarith [hs_sq, hr_sq]
  have hp1 : -(v_t + r • w_sub) ∈ H := by
    rw [← Set.mem_neg, hv_t]; exact ⟨r • w_sub, hsw_mem r rfl, rfl⟩
  have hp2 : -(v_t - r • w_sub) ∈ H := by
    rw [← Set.mem_neg, hv_t]
    exact ⟨(-r) • w_sub, hsw_mem (-r) (neg_sq r), by
      change v_t +ᵥ ((-r) • w_sub) = v_t - r • w_sub
      rw [neg_smul, vadd_eq_add, sub_eq_add_neg]⟩
  have hn1 : ‖v_t + r • w_sub‖ ^ 2 ≤ r ^ 2 := by
    have h := hH_sub_ball _ hp1; rwa [norm_neg, ← hr_sq] at h
  have hn2 : ‖v_t - r • w_sub‖ ^ 2 ≤ r ^ 2 := by
    have h := hH_sub_ball _ hp2; rwa [norm_neg, ← hr_sq] at h
  have hpar : ‖v_t + r • w_sub‖ ^ 2 + ‖v_t - r • w_sub‖ ^ 2 =
      2 * (‖v_t‖ ^ 2 + ‖r • w_sub‖ ^ 2) := by
    simpa [sq] using parallelogram_law_with_norm ℝ v_t (r • w_sub)
  have hnorm_rw : ‖r • w_sub‖ = |r| := by rw [norm_smul, hw_norm, mul_one, Real.norm_eq_abs]
  rw [hnorm_rw, sq_abs] at hpar
  have hv0 : v_t = 0 := norm_eq_zero.mp (by nlinarith [norm_nonneg v_t])
  rw [hv_t, hv0, zero_vadd]

private lemma pyth_one_of_ae_mid_eq {d : ℕ}
    {LP : ConvexBody (EuclideanSpace ℝ (Fin (d + 1)))}
    (hLP0 : (0 : EuclideanSpace ℝ (Fin (d + 1))) ∈
      interior (LP : Set (EuclideanSpace ℝ (Fin (d + 1)))))
    (hLP_sub : (LP : Set (EuclideanSpace ℝ (Fin (d + 1)))) ⊆ Metric.closedBall 0 1)
    {KS : ConvexBody (EuclideanSpace ℝ (Fin ((d + 1) + 1)))} (hKS_symm : KS.IsOriginSymmetric)
    (hKS0 : (0 : EuclideanSpace ℝ (Fin ((d + 1) + 1))) ∈
      interior (KS : Set (EuclideanSpace ℝ (Fin ((d + 1) + 1)))))
    (e_last : EuclideanSpace ℝ (Fin (d + 1)))
    (he_last_def : e_last = EuclideanSpace.single (Fin.last d) 1)
    (hN_elast : gauge (LP : Set (EuclideanSpace ℝ (Fin (d + 1)))) e_last = 1)
    (hN_smul_sq : ∀ (c : ℝ) (y : EuclideanSpace ℝ (Fin (d + 1))),
      gauge (LP : Set (EuclideanSpace ℝ (Fin (d + 1)))) (c • y) ^ 2 =
      c ^ 2 * gauge (LP : Set (EuclideanSpace ℝ (Fin (d + 1)))) y ^ 2)
    (hmem_KSP : ∀ q : EuclideanSpace ℝ (Fin ((d + 1) + 1)),
      q ∈ KS.polarBody hKS0 ↔
      gauge (LP : Set (EuclideanSpace ℝ (Fin (d + 1)))) (initCoord q) ^ 2 +
        (q (Fin.last (d + 1))) ^ 2 ≤ 1)
    (a_vec b_vec u_diag : EuclideanSpace ℝ (Fin ((d + 1) + 1)))
    (ha_vec : a_vec = snocCoord e_last 0) (hb_vec : b_vec = snocCoord 0 1)
    (s2i : ℝ) (hs2i : s2i = (Real.sqrt 2)⁻¹)
    (hu_diag : u_diag = s2i • (a_vec + b_vec))
    (hu_diag_norm : ‖u_diag‖ = 1)
    (w_sub : (ℝ ∙ u_diag)ᗮ) (hw_sub : (w_sub : EuclideanSpace ℝ (Fin ((d + 1) + 1))) =
      s2i • (a_vec - b_vec))
    (hw_norm : ‖w_sub‖ = 1)
    (hae_mid : ∀ᵐ t : ℝ,
      volume ((1 / 2 : ℝ) • KS.polarHyperplaneSlice hKS0 u_diag t +
        (1 / 2 : ℝ) • KS.polarHyperplaneSlice hKS0 u_diag (-t)) =
      volume (KS.polarHyperplaneSlice hKS0 u_diag t))
    (z' : EuclideanSpace ℝ (Fin d)) :
    gauge (LP : Set (EuclideanSpace ℝ (Fin (d + 1)))) (snocCoord z' 1) ^ 2 =
      gauge (LP : Set (EuclideanSpace ℝ (Fin (d + 1)))) (snocCoord z' 0) ^ 2 + 1 := by
  let N : EuclideanSpace ℝ (Fin (d + 1)) → ℝ := gauge (LP : Set (EuclideanSpace ℝ (Fin (d + 1))))
  have hnorm_le_N : ∀ y, ‖y‖ ≤ N y := fun y ↦ by
    simpa [div_one] using le_gauge_of_subset_closedBall
      (absorbent_nhds_zero (mem_interior_iff_mem_nhds.mp hLP0)) zero_le_one hLP_sub (x := y)
  have hsqrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hsqrt2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs2i_pos : 0 < s2i := by rw [hs2i]; exact inv_pos.mpr hsqrt2_pos
  have hs2i_sq : s2i ^ 2 = 1 / 2 := by rw [hs2i, inv_pow, hsqrt2_sq, one_div]
  have hinit_e_last : initCoord e_last = 0 := by
    ext j; rw [he_last_def]
    change (EuclideanSpace.single (Fin.last d) (1 : ℝ) :
      EuclideanSpace ℝ (Fin (d + 1))) j.castSucc = 0
    simp [Fin.castSucc_ne_last]
  have hinit_tu : ∀ t : ℝ, initCoord (t • u_diag) = (t * s2i) • e_last := fun t ↦ by
    rw [hu_diag, ha_vec, hb_vec, map_smul, map_smul, map_add, initCoord_snocCoord,
      initCoord_snocCoord, add_zero, smul_smul]
  have hlast_tu : ∀ t : ℝ, (t • u_diag) (Fin.last (d + 1)) = t * s2i := fun t ↦ by
    rw [hu_diag, ha_vec, hb_vec]
    simp only [PiLp.smul_apply, PiLp.add_apply, smul_eq_mul, lastCoord_snocCoord, zero_add,
      mul_one]
  have hvec_eq : ∀ t s : ℝ,
      ((s • w_sub : (ℝ ∙ u_diag)ᗮ) : EuclideanSpace ℝ (Fin ((d + 1) + 1))) + t • u_diag =
      ((t + s) * s2i) • a_vec + ((t - s) * s2i) • b_vec := fun t s ↦ by
    change s • (w_sub : EuclideanSpace ℝ (Fin ((d + 1) + 1))) + t • u_diag = _
    rw [hw_sub, hu_diag]; module
  have hinit_ab : ∀ α β : ℝ, initCoord (α • a_vec + β • b_vec) = α • e_last := fun α β ↦ by
    rw [ha_vec, hb_vec, map_add, map_smul, map_smul, initCoord_snocCoord, initCoord_snocCoord,
      smul_zero, add_zero]
  have hlast_ab : ∀ α β : ℝ, (α • a_vec + β • b_vec) (Fin.last (d + 1)) = β := fun α β ↦ by
    rw [ha_vec, hb_vec]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, lastCoord_snocCoord, mul_zero,
      mul_one, zero_add]
  have hsymm_slice_of_mid_eq : ∀ t ∈ Ioo (0 : ℝ) s2i,
      volume ((1 / 2 : ℝ) • KS.polarHyperplaneSlice hKS0 u_diag t +
        (1 / 2 : ℝ) • KS.polarHyperplaneSlice hKS0 u_diag (-t)) =
      volume (KS.polarHyperplaneSlice hKS0 u_diag t) →
      -(KS.polarHyperplaneSlice hKS0 u_diag t) = KS.polarHyperplaneSlice hKS0 u_diag t :=
    fun t ⟨ht0, ht_hi⟩ hmid_eq ↦ symm_polarHyperplaneSlice_of_mid_eq hKS_symm hKS0 N
      (continuous_gauge_of_zero_mem_interior LP hLP0) hnorm_le_N hN_smul_sq hmem_KSP
      u_diag hu_diag_norm w_sub hw_norm a_vec b_vec e_last s2i hs2i_sq hN_elast
      hinit_tu hlast_tu hvec_eq hinit_ab hlast_ab ht0 ht_hi hmid_eq
  by_cases hz'0 : z' = 0
  · subst hz'0
    have he1 : snocCoord (0 : EuclideanSpace ℝ (Fin d)) 1 = e_last := by
      ext i; refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · rw [lastCoord_snocCoord, he_last_def]; simp
      · change (initCoord (snocCoord 0 1)) j = (initCoord e_last) j
        rw [initCoord_snocCoord, hinit_e_last]
    change N (snocCoord (0 : EuclideanSpace ℝ (Fin d)) 1) ^ 2 =
      N (snocCoord (0 : EuclideanSpace ℝ (Fin d)) 0) ^ 2 + 1
    have hNe : N e_last = 1 := hN_elast
    rw [he1, snocCoord_zero, hNe, show N 0 = 0 from gauge_zero]; norm_num
  · let p_raw : EuclideanSpace ℝ (Fin ((d + 1) + 1)) := snocCoord (snocCoord z' 0) 0
    have hp_orth : p_raw ∈ (ℝ ∙ u_diag)ᗮ := by
      rw [Submodule.mem_orthogonal_singleton_iff_inner_right, hu_diag, ha_vec, hb_vec]
      dsimp [p_raw]
      have ha_p : ⟪snocCoord e_last 0, snocCoord (snocCoord z' 0) 0⟫_ℝ = 0 := by
        rw [inner_eq_initCoord_add_last, initCoord_snocCoord, initCoord_snocCoord,
          lastCoord_snocCoord, lastCoord_snocCoord, mul_zero, add_zero,
          inner_eq_initCoord_add_last, hinit_e_last, inner_zero_left, zero_add,
          lastCoord_snocCoord, mul_zero]
      have hb_p : ⟪snocCoord (0 : EuclideanSpace ℝ (Fin (d + 1))) 1,
          snocCoord (snocCoord z' 0) 0⟫_ℝ = 0 := by
        rw [inner_eq_initCoord_add_last, initCoord_snocCoord, initCoord_snocCoord,
          lastCoord_snocCoord, lastCoord_snocCoord, inner_zero_left, mul_zero, add_zero]
      rw [real_inner_smul_left, inner_add_left, ha_p, hb_p, add_zero, mul_zero]
    let p_sub : (ℝ ∙ u_diag)ᗮ := ⟨p_raw, hp_orth⟩
    set A₁ : ℝ := N (snocCoord z' 1) ^ 2
    set B₁ : ℝ := N (snocCoord z' 0) ^ 2 + 1
    have hequiv_at : ∀ t ∈ Ioo (0 : ℝ) s2i,
        -(KS.polarHyperplaneSlice hKS0 u_diag t) = KS.polarHyperplaneSlice hKS0 u_diag t →
        ((2 * t ^ 2) * A₁ ≤ 1 ↔ (2 * t ^ 2) * B₁ ≤ 1) := fun t ⟨_, _⟩ hsymm_t ↦ by
      let c : ℝ := Real.sqrt 2 * t
      have hc_sq : c ^ 2 = 2 * t ^ 2 := by dsimp [c]; rw [mul_pow, hsqrt2_sq]
      have h2s2i : 2 * (t * s2i) = c := by
        dsimp [c]; rw [hs2i]
        calc 2 * (t * (Real.sqrt 2)⁻¹) = (Real.sqrt 2 ^ 2) * (Real.sqrt 2)⁻¹ * t := by
              rw [hsqrt2_sq]; ring
          _ = Real.sqrt 2 * t := by field_simp [hsqrt2_pos.ne']
      let y_test : (ℝ ∙ u_diag)ᗮ := c • p_sub + t • w_sub
      have hy_mem_iff : y_test ∈ KS.polarHyperplaneSlice hKS0 u_diag t ↔
          -y_test ∈ KS.polarHyperplaneSlice hKS0 u_diag t :=
        ⟨fun hm ↦ hsymm_t ▸ Set.neg_mem_neg.mpr hm, fun hm ↦ by
          have hm' := Set.neg_mem_neg.mpr hm; rwa [neg_neg, hsymm_t] at hm'⟩
      rw [mem_polarHyperplaneSlice, mem_polarHyperplaneSlice, hmem_KSP, hmem_KSP] at hy_mem_iff
      have hpos_vec : ((y_test : EuclideanSpace ℝ (Fin ((d + 1) + 1))) + t • u_diag) =
          snocCoord (c • snocCoord z' 1) 0 := by
        have hexp : ((y_test : EuclideanSpace ℝ (Fin ((d + 1) + 1))) + t • u_diag) =
            c • p_raw + (2 * (t * s2i)) • a_vec := by
          change (c • p_raw + t • (w_sub : EuclideanSpace ℝ (Fin ((d + 1) + 1)))) + t • u_diag = _
          rw [hw_sub, hu_diag]; module
        rw [hexp, h2s2i, ha_vec]; dsimp [p_raw]
        rw [← snocCoord_smul c (snocCoord z' 0) 0, ← snocCoord_smul c e_last 0, mul_zero,
          ← snocCoord_add (c • snocCoord z' 0) (c • e_last) 0 0, add_zero, ← smul_add]
        congr 2; ext i; refine Fin.lastCases ?_ (fun j ↦ ?_) i
        · rw [PiLp.add_apply, lastCoord_snocCoord, lastCoord_snocCoord, he_last_def]; simp
        · change (initCoord (snocCoord z' 0 + e_last)) j = (initCoord (snocCoord z' 1)) j
          rw [map_add, initCoord_snocCoord, initCoord_snocCoord, hinit_e_last, add_zero]
      have hneg_vec : ((-y_test : (ℝ ∙ u_diag)ᗮ) : EuclideanSpace ℝ (Fin ((d + 1) + 1))) +
          t • u_diag = snocCoord ((-c) • snocCoord z' 0) c := by
        have hexp : ((-y_test : (ℝ ∙ u_diag)ᗮ) : EuclideanSpace ℝ (Fin ((d + 1) + 1))) +
            t • u_diag = (-c) • p_raw + (2 * (t * s2i)) • b_vec := by
          change -(c • p_raw + t • (w_sub : EuclideanSpace ℝ (Fin ((d + 1) + 1)))) + t • u_diag = _
          rw [hw_sub, hu_diag]; module
        rw [hexp, h2s2i, hb_vec]; dsimp [p_raw]
        rw [← snocCoord_smul (-c) (snocCoord z' 0) 0,
          ← snocCoord_smul c (0 : EuclideanSpace ℝ (Fin (d + 1))) 1,
          mul_zero, mul_one, smul_zero,
          ← snocCoord_add ((-c) • snocCoord z' 0) 0 0 c, add_zero, zero_add]
      rw [hpos_vec, hneg_vec] at hy_mem_iff
      rw [initCoord_snocCoord, initCoord_snocCoord] at hy_mem_iff
      have hlast0 : (snocCoord (c • snocCoord z' 1) 0) (Fin.last (d + 1)) = 0 :=
        lastCoord_snocCoord _ _
      have hlastc : (snocCoord ((-c) • snocCoord z' 0) c) (Fin.last (d + 1)) = c :=
        lastCoord_snocCoord _ _
      rw [hlast0, hlastc] at hy_mem_iff
      change N (c • snocCoord z' 1) ^ 2 + (0 : ℝ) ^ 2 ≤ 1 ↔
        N ((-c) • snocCoord z' 0) ^ 2 + c ^ 2 ≤ 1 at hy_mem_iff
      rw [hN_smul_sq c (snocCoord z' 1), hN_smul_sq (-c) (snocCoord z' 0), neg_sq, hc_sq]
        at hy_mem_iff
      simpa only [zero_pow two_ne_zero, add_zero, A₁, B₁, mul_add, mul_one] using hy_mem_iff
    have hA₁_gt : 1 < A₁ := by
      have hsq := pow_le_pow_left₀ (norm_nonneg _) (hnorm_le_N (snocCoord z' 1)) 2
      have hns : ‖snocCoord z' 1‖ ^ 2 = ‖z'‖ ^ 2 + 1 := by
        rw [norm_sq_eq_initCoord_add_last, initCoord_snocCoord, lastCoord_snocCoord]; ring
      linarith [sq_pos_of_pos (norm_pos_iff.mpr hz'0)]
    have hB₁_gt : 1 < B₁ := by
      have hsq := pow_le_pow_left₀ (norm_nonneg _) (hnorm_le_N (snocCoord z' 0)) 2
      have hns : ‖snocCoord z' 0‖ ^ 2 = ‖z'‖ ^ 2 := by
        rw [norm_sq_eq_initCoord_add_last, initCoord_snocCoord, lastCoord_snocCoord]; ring
      linarith [sq_pos_of_pos (norm_pos_iff.mpr hz'0)]
    by_contra hne
    let lo := min A₁ B₁; let hi := max A₁ B₁
    have hlo_gt : 1 < lo := lt_min hA₁_gt hB₁_gt
    have hlo_lt_hi : lo < hi := min_lt_max.mpr hne
    let U_int : Set ℝ := {t : ℝ | 0 < t ∧ t < s2i ∧ (2 * t ^ 2) * lo < 1 ∧ 1 < (2 * t ^ 2) * hi}
    have hU_open : IsOpen U_int := by
      have h1 : IsOpen {t : ℝ | 0 < t} := isOpen_Ioi
      have h2 : IsOpen {t : ℝ | t < s2i} := isOpen_Iio
      have h3 : IsOpen {t : ℝ | (2 * t ^ 2) * lo < 1} :=
        isOpen_lt ((continuous_const.mul (continuous_pow 2)).mul continuous_const) continuous_const
      have h4 : IsOpen {t : ℝ | 1 < (2 * t ^ 2) * hi} :=
        isOpen_lt continuous_const ((continuous_const.mul (continuous_pow 2)).mul continuous_const)
      exact h1.inter (h2.inter (h3.inter h4))
    have hlo_hi_pos : 0 < lo + hi := by linarith
    let t₀ : ℝ := (Real.sqrt (lo + hi))⁻¹
    have ht₀_pos : 0 < t₀ := inv_pos.mpr (Real.sqrt_pos.mpr hlo_hi_pos)
    have ht₀_sq : t₀ ^ 2 = (lo + hi)⁻¹ := by
      dsimp [t₀]; rw [inv_pow, Real.sq_sqrt hlo_hi_pos.le]
    have ht₀_mem : t₀ ∈ U_int := ⟨ht₀_pos, by
        have hlt_sq : t₀ ^ 2 < s2i ^ 2 := by
          rw [ht₀_sq, hs2i_sq, one_div]; exact inv_strictAnti₀ (by norm_num) (by linarith)
        nlinarith [ht₀_pos, hs2i_pos],
      by rw [ht₀_sq, show 2 * (lo + hi)⁻¹ * lo = (2 * lo) / (lo + hi) by ring,
           div_lt_one hlo_hi_pos]; linarith,
      by rw [ht₀_sq, show 2 * (lo + hi)⁻¹ * hi = (2 * hi) / (lo + hi) by ring,
           one_lt_div hlo_hi_pos]; linarith⟩
    have hU_pos : 0 < volume U_int := hU_open.measure_pos volume ⟨t₀, ht₀_mem⟩
    have hfreq : ∃ t ∈ U_int,
        volume ((1 / 2 : ℝ) • KS.polarHyperplaneSlice hKS0 u_diag t +
          (1 / 2 : ℝ) • KS.polarHyperplaneSlice hKS0 u_diag (-t)) =
        volume (KS.polarHyperplaneSlice hKS0 u_diag t) := by
      by_contra hnone; push Not at hnone
      exact hU_pos.ne' (measure_mono_null (fun t ht ↦ hnone t ht) (ae_iff.mp hae_mid))
    obtain ⟨t₁, ⟨ht₁0, ht₁_hi, ht₁_lo, ht₁_gt⟩, ht₁_mid⟩ := hfreq
    have heq_t₁ := hequiv_at t₁ ⟨ht₁0, ht₁_hi⟩ (hsymm_slice_of_mid_eq t₁ ⟨ht₁0, ht₁_hi⟩ ht₁_mid)
    rcases lt_or_gt_of_ne hne with hAB | hBA
    · rw [show lo = A₁ from min_eq_left hAB.le] at ht₁_lo
      rw [show hi = B₁ from max_eq_right hAB.le] at ht₁_gt
      exact absurd (heq_t₁.mp ht₁_lo.le) (not_le.mpr ht₁_gt)
    · rw [show lo = B₁ from min_eq_right hBA.le] at ht₁_lo
      rw [show hi = A₁ from max_eq_left hBA.le] at ht₁_gt
      exact absurd (heq_t₁.mpr ht₁_lo.le) (not_le.mpr ht₁_gt)

private lemma isEllipsoid_of_pyth_all {d : ℕ}
    (ih : ∀ (K' : ConvexBody (EuclideanSpace ℝ (Fin d)))
      (_hK'_symm : K'.IsOriginSymmetric)
      (hK'0 : (0 : EuclideanSpace ℝ (Fin d)) ∈ interior (K' : Set (EuclideanSpace ℝ (Fin d)))),
      volume.real (K' : Set (EuclideanSpace ℝ (Fin d))) *
        volume.real (K'.polarBody hK'0 : Set (EuclideanSpace ℝ (Fin d))) =
        volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) ^ 2 →
      Convex.IsEllipsoid (K' : Set (EuclideanSpace ℝ (Fin d))))
    (K₁ : ConvexBody (EuclideanSpace ℝ (Fin (d + 1))))
    (hK₁_symm : K₁.IsOriginSymmetric)
    (hK₁0 : (0 : EuclideanSpace ℝ (Fin (d + 1))) ∈
      interior (K₁ : Set (EuclideanSpace ℝ (Fin (d + 1)))))
    (hK₁_mahler : volume.real (K₁ : Set (EuclideanSpace ℝ (Fin (d + 1)))) *
      volume.real (K₁.polarBody hK₁0 : Set (EuclideanSpace ℝ (Fin (d + 1)))) =
      volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) ^ 2)
    (hK₁P_sub_ball : (K₁.polarBody hK₁0 : Set (EuclideanSpace ℝ (Fin (d + 1)))) ⊆
      Metric.closedBall 0 1)
    (hpyth_all : ∀ (x' : EuclideanSpace ℝ (Fin d)) (β : ℝ),
      gauge (K₁.polarBody hK₁0 : Set (EuclideanSpace ℝ (Fin (d + 1)))) (snocCoord x' β) ^ 2 =
      gauge (K₁.polarBody hK₁0 : Set (EuclideanSpace ℝ (Fin (d + 1)))) (snocCoord x' 0) ^ 2 +
        β ^ 2) :
    Convex.IsEllipsoid (K₁ : Set (EuclideanSpace ℝ (Fin (d + 1)))) := by
  let LP := K₁.polarBody hK₁0
  have hLP0 : (0 : EuclideanSpace ℝ (Fin (d + 1))) ∈
      interior (LP : Set (EuclideanSpace ℝ (Fin (d + 1)))) :=
    K₁.zero_mem_interior_polarBody hK₁0
  have hLP_symm : LP.IsOriginSymmetric := hK₁_symm.polarBody hK₁0
  let N : EuclideanSpace ℝ (Fin (d + 1)) → ℝ := gauge (LP : Set (EuclideanSpace ℝ (Fin (d + 1))))
  let ι_d : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin (d + 1)) :=
    { toFun := fun x' ↦ snocCoord x' 0
      map_add' := fun x₁ x₂ ↦ by simpa using snocCoord_add x₁ x₂ 0 0
      map_smul' := fun c x' ↦ by simpa using snocCoord_smul c x' 0 }
  have hι_cont : Continuous ι_d :=
    (snocLinearIsometryEquiv d).continuous.comp
      ((WithLp.prod_continuous_toLp 2 (EuclideanSpace ℝ (Fin d)) ℝ).comp
        (continuous_id.prodMk continuous_const))
  let S_LPd : Set (EuclideanSpace ℝ (Fin d)) :=
    ι_d ⁻¹' (LP : Set (EuclideanSpace ℝ (Fin (d + 1))))
  have hLPd_bdd : Bornology.IsBounded S_LPd :=
    isBounded_iff_forall_norm_le.mpr ⟨1, fun x' hx' ↦ by
      have hmem := mem_closedBall_zero_iff.mp (hK₁P_sub_ball hx')
      have hsq : ‖snocCoord x' 0‖ ^ 2 = ‖x'‖ ^ 2 := by
        rw [norm_sq_eq_initCoord_add_last, initCoord_snocCoord, lastCoord_snocCoord]; ring
      change ‖snocCoord x' 0‖ ≤ 1 at hmem
      have hle_sq : ‖x'‖ ^ 2 ≤ 1 := by
        nlinarith [norm_nonneg (snocCoord x' 0), hmem, hsq]
      nlinarith [norm_nonneg x']⟩
  have hLPd_0int : (0 : EuclideanSpace ℝ (Fin d)) ∈ interior S_LPd := by
    refine mem_interior_iff_mem_nhds.mpr (hι_cont.continuousAt.preimage_mem_nhds ?_)
    rw [map_zero]; exact mem_interior_iff_mem_nhds.mp hLP0
  let LP_d : ConvexBody (EuclideanSpace ℝ (Fin d)) :=
    ⟨S_LPd, LP.convex.linear_preimage ι_d,
      Metric.isCompact_of_isClosed_isBounded (LP.isClosed.preimage hι_cont) hLPd_bdd,
      ⟨0, interior_subset hLPd_0int⟩⟩
  have hLPd0 : (0 : EuclideanSpace ℝ (Fin d)) ∈ interior (LP_d : Set (EuclideanSpace ℝ (Fin d))) :=
    hLPd_0int
  have hLPd_symm : LP_d.IsOriginSymmetric := by
    rw [isOriginSymmetric_iff]; intro x' hx'; change snocCoord (-x') 0 ∈ LP
    rw [show snocCoord (-x') 0 = -snocCoord x' 0 by simpa using snocCoord_neg x' 0]
    exact hLP_symm.neg_mem hx'
  have hLP_eq_susp : LP = LP_d.l2Suspension hLPd0 := by
    apply ConvexBody.ext; ext p; change p ∈ LP ↔ p ∈ LP_d.l2Suspension hLPd0
    rw [mem_l2Suspension]
    change p ∈ LP ↔ gauge S_LPd (initCoord p) ^ 2 + (p (Fin.last d)) ^ 2 ≤ 1
    have hpre_g : gauge S_LPd (initCoord p) = N (snocCoord (initCoord p) 0) :=
      LinearMap.gauge_preimage ι_d (LP : Set (EuclideanSpace ℝ (Fin (d + 1)))) (initCoord p)
    rw [hpre_g, ← hpyth_all (initCoord p) (p (Fin.last d)), snocCoord_initCoord_last]
    have hmem_iff : p ∈ LP ↔ N p ≤ 1 := by
      change p ∈ (LP : Set (EuclideanSpace ℝ (Fin (d + 1)))) ↔ N p ≤ 1
      simpa [LP.isClosed.closure_eq] using
        (gauge_le_one_iff_mem_closure LP.convex (mem_interior_iff_mem_nhds.mp hLP0)).symm
    change p ∈ LP ↔ N p ^ 2 ≤ 1
    rw [hmem_iff]
    exact ⟨fun h ↦ by nlinarith [gauge_nonneg (s := (LP : Set _)) p],
      fun h ↦ by nlinarith [gauge_nonneg (s := (LP : Set _)) p]⟩
  set K' := LP_d.polarBody hLPd0
  have hK'0 : (0 : EuclideanSpace ℝ (Fin d)) ∈ interior (K' : Set (EuclideanSpace ℝ (Fin d))) :=
    LP_d.zero_mem_interior_polarBody hLPd0
  have hK'_symm : K'.IsOriginSymmetric := hLPd_symm.polarBody hLPd0
  have hK'_polar : K'.polarBody hK'0 = LP_d := LP_d.polarBody_polarBody hLPd0
  have hK₁_eq_susp : K₁ = K'.l2Suspension hK'0 := by
    have h2 : LP.polarBody hLP0 =
        (LP_d.l2Suspension hLPd0).polarBody (zero_mem_interior_l2Suspension LP_d hLPd0) := by
      apply ConvexBody.ext; ext q; simp [hLP_eq_susp]
    rw [(K₁.polarBody_polarBody hK₁0).symm, h2, polarBody_l2Suspension]
  have hK'_mahler : volume.real (K' : Set (EuclideanSpace ℝ (Fin d))) *
      volume.real (K'.polarBody hK'0 : Set (EuclideanSpace ℝ (Fin d))) =
      volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) ^ 2 := by
    let Cd : ℝ := ∫ z in Icc (-1 : ℝ) 1, (1 - z ^ 2) ^ ((d : ℝ) / 2)
    have hCd_pos : 0 < Cd := l2Suspension_const_pos d
    have hv1 : volume.real (K₁ : Set (EuclideanSpace ℝ (Fin (d + 1)))) =
        Cd * volume.real (K' : Set (EuclideanSpace ℝ (Fin d))) := by
      rw [hK₁_eq_susp, volume_l2Suspension]
    have hv2 : volume.real (LP : Set (EuclideanSpace ℝ (Fin (d + 1)))) =
        Cd * volume.real (K'.polarBody hK'0 : Set (EuclideanSpace ℝ (Fin d))) := by
      rw [hLP_eq_susp, volume_l2Suspension, hK'_polar]
    have hvB : volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) =
        Cd * volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) := by
      have hb := volume_l2Suspension (closedBall (0 : EuclideanSpace ℝ (Fin d)) 1 zero_le_one)
        (zero_mem_interior_closedBall zero_lt_one)
      rwa [l2Suspension_closedBall_one, coe_closedBall, coe_closedBall] at hb
    have hmul : volume.real (K₁ : Set (EuclideanSpace ℝ (Fin (d + 1)))) *
        volume.real (LP : Set (EuclideanSpace ℝ (Fin (d + 1)))) =
        volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) ^ 2 := hK₁_mahler
    rw [hv1, hv2, hvB] at hmul
    have hCd2_pos : 0 < Cd ^ 2 := pow_pos hCd_pos 2
    have hsq : Cd ^ 2 * (volume.real (K' : Set (EuclideanSpace ℝ (Fin d))) *
          volume.real (K'.polarBody hK'0 : Set (EuclideanSpace ℝ (Fin d)))) =
        Cd ^ 2 * volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) ^ 2 := by
      linarith
    exact mul_left_cancel₀ hCd2_pos.ne' hsq
  exact hK₁_eq_susp ▸ isEllipsoid_l2Suspension_of_isEllipsoid hK'_symm hK'0
    (ih K' hK'_symm hK'0 hK'_mahler)

private lemma isEllipsoid_succ_of_mahler_eq {d : ℕ}
    (ih : ∀ (K' : ConvexBody (EuclideanSpace ℝ (Fin d)))
      (_hK'_symm : K'.IsOriginSymmetric)
      (hK'0 : (0 : EuclideanSpace ℝ (Fin d)) ∈ interior (K' : Set (EuclideanSpace ℝ (Fin d)))),
      volume.real (K' : Set (EuclideanSpace ℝ (Fin d))) *
        volume.real (K'.polarBody hK'0 : Set (EuclideanSpace ℝ (Fin d))) =
        volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) ^ 2 →
      Convex.IsEllipsoid (K' : Set (EuclideanSpace ℝ (Fin d))))
    (K : ConvexBody (EuclideanSpace ℝ (Fin (d + 1))))
    (hK_symm : K.IsOriginSymmetric)
    (hK0 : (0 : EuclideanSpace ℝ (Fin (d + 1))) ∈
      interior (K : Set (EuclideanSpace ℝ (Fin (d + 1)))))
    (hMahler : volume.real (K : Set (EuclideanSpace ℝ (Fin (d + 1)))) *
      volume.real (K.polarBody hK0 : Set (EuclideanSpace ℝ (Fin (d + 1)))) =
      volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) ^ 2) :
    Convex.IsEllipsoid (K : Set (EuclideanSpace ℝ (Fin (d + 1)))) := by
  let n := d + 1
  set KP := K.polarBody hK0
  have hKP0 : (0 : EuclideanSpace ℝ (Fin n)) ∈ interior (KP : Set (EuclideanSpace ℝ (Fin n))) :=
    K.zero_mem_interior_polarBody hK0
  obtain ⟨ε_p, hε_p, hball_p⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hKP0)
  let e_last : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single (Fin.last d) 1
  have he_last_norm : ‖e_last‖ = 1 := by simp [e_last, PiLp.norm_single]
  have hmem_p : (ε_p / 2) • e_last ∈ KP := hball_p (by
    rw [Metric.mem_ball, dist_zero_right, norm_smul, he_last_norm, mul_one,
      Real.norm_of_nonneg (half_pos hε_p).le]; exact half_lt_self hε_p)
  set R := KP.circumradius
  have hR_pos : 0 < R := lt_of_lt_of_le (half_pos hε_p) (by
    simpa [norm_smul, he_last_norm, Real.norm_of_nonneg (half_pos hε_p).le] using
      KP.norm_le_circumradius hmem_p)
  obtain ⟨q_max, hq_max_mem, hq_max⟩ := KP.isCompact.exists_isMaxOn KP.nonempty
    continuous_norm.continuousOn
  have hq_norm : ‖q_max‖ = R := le_antisymm (KP.norm_le_circumradius hq_max_mem)
    (KP.circumradius_le_iff.mpr fun y hy ↦ hq_max hy)
  let q_unit : EuclideanSpace ℝ (Fin n) := R⁻¹ • q_max
  have hq_unit_norm : ‖q_unit‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR_pos.le), hq_norm,
      inv_mul_cancel₀ hR_pos.ne']
  let U : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) :=
    (ℝ ∙ (q_unit - e_last))ᗮ.reflection
  have hU_apply : U q_unit = e_last :=
    Submodule.reflection_sub (hq_unit_norm.trans he_last_norm.symm)
  let T_norm : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n) :=
    (ContinuousLinearEquiv.smulLeft (Units.mk0 R hR_pos.ne')).trans U.toContinuousLinearEquiv
  let K₁ : ConvexBody (EuclideanSpace ℝ (Fin n)) := mapCLM T_norm.toContinuousLinearMap K
  have hK₁0 : (0 : EuclideanSpace ℝ (Fin n)) ∈ interior (K₁ : Set (EuclideanSpace ℝ (Fin n))) :=
    zero_mem_interior_mapCLM_equiv T_norm hK0
  have hK₁_symm : K₁.IsOriginSymmetric := by
    rw [isOriginSymmetric_iff]; rintro _ ⟨x, hx, rfl⟩
    exact ⟨-x, hK_symm.neg_mem hx, map_neg T_norm x⟩
  have hK₁_mahler : volume.real (K₁ : Set (EuclideanSpace ℝ (Fin n))) *
      volume.real (K₁.polarBody hK₁0 : Set (EuclideanSpace ℝ (Fin n))) =
      volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) ^ 2 := by
    rw [volume_mul_volume_polarBody_mapCLM_equiv T_norm K hK0, hMahler]
  have hT_adj_symm : ∀ y : EuclideanSpace ℝ (Fin n),
      T_norm.adjointEquiv.symm y = U (R⁻¹ • y) := fun y ↦ by
    apply T_norm.adjointEquiv.injective; rw [T_norm.adjointEquiv.apply_symm_apply]
    refine ext_inner_left ℝ fun x ↦ ?_
    rw [ContinuousLinearEquiv.adjointEquiv_apply, ContinuousLinearMap.adjoint_inner_right]
    change ⟪x, y⟫_ℝ = ⟪U (R • x), U (R⁻¹ • y)⟫_ℝ
    rw [U.inner_map_map, real_inner_smul_left, real_inner_smul_right, ← mul_assoc,
      mul_inv_cancel₀ hR_pos.ne', one_mul]
  have hK₁P_mem_iff : ∀ y : EuclideanSpace ℝ (Fin n),
      y ∈ K₁.polarBody hK₁0 ↔ R • U.symm y ∈ KP := fun y ↦ by
    rw [polarBody_mapCLM_equiv T_norm K hK0]
    change y ∈ (mapCLM T_norm.adjointEquiv.symm.toContinuousLinearMap KP :
      Set (EuclideanSpace ℝ (Fin n))) ↔ _
    rw [coe_mapCLM, mem_image]
    exact ⟨fun ⟨z, hz, hzy⟩ ↦ by
        rw [← hzy]; change R • U.symm (T_norm.adjointEquiv.symm z) ∈ KP
        rwa [hT_adj_symm, U.symm_apply_apply, smul_inv_smul₀ hR_pos.ne'],
      fun hz ↦ ⟨R • U.symm y, hz, by
        change T_norm.adjointEquiv.symm (R • U.symm y) = y
        rw [hT_adj_symm, inv_smul_smul₀ hR_pos.ne', U.apply_symm_apply]⟩⟩
  have hK₁P_sub_ball : (K₁.polarBody hK₁0 : Set (EuclideanSpace ℝ (Fin n))) ⊆
      Metric.closedBall 0 1 := fun y hy ↦ by
    rw [mem_closedBall_zero_iff]
    have hle := KP.norm_le_circumradius ((hK₁P_mem_iff y).mp hy)
    rw [norm_smul, Real.norm_of_nonneg hR_pos.le, U.symm.norm_map] at hle
    exact le_of_mul_le_mul_left (by simpa using hle) hR_pos
  have he_last_mem_K₁P : e_last ∈ K₁.polarBody hK₁0 := by
    rw [hK₁P_mem_iff, U.symm_apply_eq.mpr hU_apply.symm, smul_inv_smul₀ hR_pos.ne']
    exact hq_max_mem
  set LP := K₁.polarBody hK₁0
  have hLP0 : (0 : EuclideanSpace ℝ (Fin n)) ∈ interior (LP : Set (EuclideanSpace ℝ (Fin n))) :=
    K₁.zero_mem_interior_polarBody hK₁0
  have hLP_symm : LP.IsOriginSymmetric := hK₁_symm.polarBody hK₁0
  let N : EuclideanSpace ℝ (Fin n) → ℝ := gauge (LP : Set (EuclideanSpace ℝ (Fin n)))
  have hnorm_le_N : ∀ y, ‖y‖ ≤ N y := fun y ↦ by
    simpa [div_one] using le_gauge_of_subset_closedBall
      (absorbent_nhds_zero (mem_interior_iff_mem_nhds.mp hLP0)) zero_le_one hK₁P_sub_ball (x := y)
  have hN_e_last : N e_last = 1 := le_antisymm
    ((gauge_le_one_iff_mem_closure LP.convex (mem_interior_iff_mem_nhds.mp hLP0)).mpr
      (subset_closure he_last_mem_K₁P))
    (by simpa [he_last_norm] using hnorm_le_N e_last)
  have hN_neg : ∀ y, N (-y) = N y := fun y ↦ gauge_neg (fun _ hy ↦ hLP_symm.neg_mem hy) y
  have hN_smul_sq : ∀ (c : ℝ) (y : EuclideanSpace ℝ (Fin n)), N (c • y) ^ 2 = c ^ 2 * N y ^ 2 :=
    fun c y ↦ by
    rcases le_or_gt 0 c with hc | hc
    · change gauge (LP : Set (EuclideanSpace ℝ (Fin n))) (c • y) ^ 2 = c ^ 2 * N y ^ 2
      rw [gauge_smul_of_nonneg hc, smul_eq_mul]; ring
    · have h1 : c • y = (-c) • (-y) := by rw [neg_smul, smul_neg, neg_neg]
      have hneg : gauge (LP : Set (EuclideanSpace ℝ (Fin n))) (-y) = N y := hN_neg y
      change gauge (LP : Set (EuclideanSpace ℝ (Fin n))) (c • y) ^ 2 = c ^ 2 * N y ^ 2
      rw [h1, gauge_smul_of_nonneg (by linarith : 0 ≤ -c), smul_eq_mul, hneg]; ring
  let KS := K₁.l2Suspension hK₁0
  have hKS0 : (0 : EuclideanSpace ℝ (Fin (n + 1))) ∈
      interior (KS : Set (EuclideanSpace ℝ (Fin (n + 1)))) :=
    zero_mem_interior_l2Suspension K₁ hK₁0
  have hKS_symm : KS.IsOriginSymmetric := hK₁_symm.l2Suspension hK₁0
  have hKS_mahler : volume.real (KS : Set (EuclideanSpace ℝ (Fin (n + 1)))) *
      volume.real (KS.polarBody hKS0 : Set (EuclideanSpace ℝ (Fin (n + 1)))) =
      volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) ^ 2 := by
    have hvB := volume_l2Suspension (closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 zero_le_one)
      (zero_mem_interior_closedBall zero_lt_one)
    rw [l2Suspension_closedBall_one, coe_closedBall, coe_closedBall] at hvB
    have hpol_eq : (KS.polarBody hKS0 : Set (EuclideanSpace ℝ (Fin (n + 1)))) =
        (LP.l2Suspension hLP0 : Set (EuclideanSpace ℝ (Fin (n + 1)))) := by
      change ((K₁.l2Suspension hK₁0).polarBody (zero_mem_interior_l2Suspension K₁ hK₁0) :
        Set (EuclideanSpace ℝ (Fin (n + 1)))) = _
      rw [polarBody_l2Suspension]
    rw [hpol_eq, volume_l2Suspension K₁ hK₁0, volume_l2Suspension LP hLP0, hvB]
    have hmul : volume.real (K₁ : Set (EuclideanSpace ℝ (Fin n))) *
        volume.real (LP : Set (EuclideanSpace ℝ (Fin n))) =
        volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) ^ 2 := hK₁_mahler
    set Cn := ∫ z in Icc (-1 : ℝ) 1, (1 - z ^ 2) ^ ((n : ℝ) / 2)
    calc (Cn * volume.real (K₁ : Set (EuclideanSpace ℝ (Fin n)))) *
          (Cn * volume.real (LP : Set (EuclideanSpace ℝ (Fin n))))
        = Cn ^ 2 * (volume.real (K₁ : Set (EuclideanSpace ℝ (Fin n))) *
            volume.real (LP : Set (EuclideanSpace ℝ (Fin n)))) := by ring
      _ = Cn ^ 2 * volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) ^ 2 := by
            rw [hmul]
      _ = (Cn * volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)) ^ 2 := by ring
  have hmem_KSP : ∀ q : EuclideanSpace ℝ (Fin (n + 1)),
      q ∈ KS.polarBody hKS0 ↔ N (initCoord q) ^ 2 + (q (Fin.last n)) ^ 2 ≤ 1 := fun q ↦ by
    have hEq := polarBody_l2Suspension K₁ hK₁0
    change q ∈ (KS.polarBody hKS0 : Set (EuclideanSpace ℝ (Fin (n + 1)))) ↔ _
    rw [hEq, SetLike.mem_coe, mem_l2Suspension]; rfl
  let a_vec : EuclideanSpace ℝ (Fin (n + 1)) := snocCoord e_last 0
  let b_vec : EuclideanSpace ℝ (Fin (n + 1)) := snocCoord 0 1
  have ha_norm : ‖a_vec‖ ^ 2 = 1 := by
    rw [norm_sq_eq_initCoord_add_last, initCoord_snocCoord, lastCoord_snocCoord, he_last_norm]; ring
  have hb_norm : ‖b_vec‖ ^ 2 = 1 := by
    rw [norm_sq_eq_initCoord_add_last, initCoord_snocCoord, lastCoord_snocCoord, norm_zero]; ring
  have hab_inner : ⟪a_vec, b_vec⟫_ℝ = 0 := by
    rw [inner_eq_initCoord_add_last, initCoord_snocCoord, initCoord_snocCoord,
      lastCoord_snocCoord, lastCoord_snocCoord, inner_zero_right]; ring
  have hba_inner : ⟪b_vec, a_vec⟫_ℝ = 0 := by rw [real_inner_comm, hab_inner]
  have hsqrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hsqrt2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  let s2i : ℝ := (Real.sqrt 2)⁻¹
  have hs2i_pos : 0 < s2i := inv_pos.mpr hsqrt2_pos
  have hs2i_sq : s2i ^ 2 = 1 / 2 := by dsimp [s2i]; rw [inv_pow, hsqrt2_sq, one_div]
  let u_diag : EuclideanSpace ℝ (Fin (n + 1)) := s2i • (a_vec + b_vec)
  let w_raw : EuclideanSpace ℝ (Fin (n + 1)) := s2i • (a_vec - b_vec)
  have hu_diag_norm : ‖u_diag‖ = 1 := by
    have hsq : ‖u_diag‖ ^ 2 = 1 := by
      dsimp [u_diag]
      rw [norm_smul, Real.norm_of_nonneg hs2i_pos.le, mul_pow, hs2i_sq,
        ← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right,
        real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hba_inner, hab_inner,
        ha_norm, hb_norm]; ring
    nlinarith [norm_nonneg u_diag]
  have hw_raw_norm : ‖w_raw‖ = 1 := by
    have hsq : ‖w_raw‖ ^ 2 = 1 := by
      dsimp [w_raw]
      rw [norm_smul, Real.norm_of_nonneg hs2i_pos.le, mul_pow, hs2i_sq,
        ← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
        real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hba_inner, hab_inner,
        ha_norm, hb_norm]; ring
    nlinarith [norm_nonneg w_raw]
  have hw_orth : w_raw ∈ (ℝ ∙ u_diag)ᗮ := by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right]; dsimp [u_diag, w_raw]
    rw [real_inner_smul_left, real_inner_smul_right, inner_add_left, inner_sub_right,
      inner_sub_right, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
      hba_inner, hab_inner, ha_norm, hb_norm]; ring
  let w_sub : (ℝ ∙ u_diag)ᗮ := ⟨w_raw, hw_orth⟩
  have hae_mid := ae_polarHyperplaneSlice_mid_eq_of_mahler_eq hKS_symm hKS0 hKS_mahler hu_diag_norm
  have hpyth_one : ∀ z' : EuclideanSpace ℝ (Fin d),
      N (snocCoord z' 1) ^ 2 = N (snocCoord z' 0) ^ 2 + 1 := fun z' ↦
    pyth_one_of_ae_mid_eq hLP0 hK₁P_sub_ball hKS_symm hKS0 e_last rfl hN_e_last hN_smul_sq
      hmem_KSP a_vec b_vec u_diag rfl rfl s2i rfl rfl hu_diag_norm w_sub rfl hw_raw_norm
      hae_mid z'
  have hpyth_all : ∀ (x' : EuclideanSpace ℝ (Fin d)) (β : ℝ),
      N (snocCoord x' β) ^ 2 = N (snocCoord x' 0) ^ 2 + β ^ 2 := fun x' β ↦ by
    by_cases hβ : β = 0
    · subst hβ; ring
    · rw [show snocCoord x' β = β • snocCoord (β⁻¹ • x') 1 by
          rw [← snocCoord_smul, smul_inv_smul₀ hβ, mul_one],
        show snocCoord x' 0 = β • snocCoord (β⁻¹ • x') 0 by
          rw [← snocCoord_smul, smul_inv_smul₀ hβ, mul_zero],
        hN_smul_sq, hpyth_one, hN_smul_sq]; ring
  have hK₁_ell : Convex.IsEllipsoid (K₁ : Set (EuclideanSpace ℝ (Fin n))) :=
    isEllipsoid_of_pyth_all ih K₁ hK₁_symm hK₁0 hK₁_mahler hK₁P_sub_ball hpyth_all
  have hK₁_img : (K₁ : Set (EuclideanSpace ℝ (Fin n))) =
      T_norm.toLinearEquiv.toAffineEquiv '' (K : Set (EuclideanSpace ℝ (Fin n))) := by
    rw [coe_mapCLM]; rfl
  rwa [hK₁_img, Convex.isEllipsoid_image_affineEquiv_iff] at hK₁_ell

/-- **Ellipsoid Characterization of Equality in the Blaschke–Santaló Inequality**: for $n \ge 1$
and any origin-symmetric convex body $K \subseteq \mathbb{R}^n$ with $0 \in \mathrm{int}(K)$,
$\mathrm{vol}(K)\,\mathrm{vol}(K^\circ) = \mathrm{vol}(B_1)^2$ holds if and only if $K$ is an
ellipsoid. -/
theorem volume_mul_volume_polarBody_eq_iff_isEllipsoid {n : ℕ} (hn : 1 ≤ n)
    {K : ConvexBody (EuclideanSpace ℝ (Fin n))}
    (hK_symm : K.IsOriginSymmetric)
    (hK0 : (0 : EuclideanSpace ℝ (Fin n)) ∈ interior (K : Set (EuclideanSpace ℝ (Fin n)))) :
    volume.real (K : Set (EuclideanSpace ℝ (Fin n))) *
      volume.real (K.polarBody hK0 : Set (EuclideanSpace ℝ (Fin n))) =
      volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) ^ 2 ↔
      Convex.IsEllipsoid (K : Set (EuclideanSpace ℝ (Fin n))) := by
  constructor
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    revert K
    induction m with
    | zero => intro K hK_symm hK0 _; exact isEllipsoid_of_dim_one hK_symm hK0
    | succ k ih =>
      intro K hK_symm hK0 hMahler
      exact isEllipsoid_succ_of_mahler_eq
        (fun K' hK'_symm hK'0 hM' ↦ ih (Nat.le_add_left 1 k) hK'_symm hK'0 hM')
        K hK_symm hK0 hMahler
  · intro hEll
    obtain ⟨T, hK_eq⟩ :=
      exists_linearEquiv_image_closedBall_of_isOriginSymmetric_isEllipsoid hK_symm hEll
    let T_cle : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n) :=
      T.toContinuousLinearEquiv
    let B₁ : ConvexBody (EuclideanSpace ℝ (Fin n)) := closedBall 0 1 zero_le_one
    have hB₁0 : (0 : EuclideanSpace ℝ (Fin n)) ∈
        interior (B₁ : Set (EuclideanSpace ℝ (Fin n))) :=
      zero_mem_interior_closedBall zero_lt_one
    have hK_map : K = mapCLM T_cle.toContinuousLinearMap B₁ := by
      apply ConvexBody.ext; rw [hK_eq, coe_mapCLM, coe_closedBall]; ext y; simp [T_cle]
    have hpol_map : K.polarBody hK0 =
        (mapCLM T_cle.toContinuousLinearMap B₁).polarBody
          (zero_mem_interior_mapCLM_equiv T_cle hB₁0) := by
      apply ConvexBody.ext; ext y; simp [hK_map]
    rw [hpol_map]; conv_lhs => rw [hK_map]
    rw [volume_mul_volume_polarBody_mapCLM_equiv T_cle B₁ hB₁0,
      polarBody_closedBall zero_lt_one, coe_closedBall]
    simp [coe_closedBall, sq]

end BlaschkeSantaloEquality

/-! ### 2. Concrete Equality and Strict-Inequality Witnesses -/

section Witnesses

/-- **Unit-Ball Equality Witness**: in any finite-dimensional real inner product space $E$, the
closed Euclidean unit ball achieves equality in the Blaschke–Santaló inequality. -/
theorem volume_mul_volume_polarBody_closedBall_one {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] :
    volume.real (closedBall (0 : E) 1 zero_le_one : Set E) *
      volume.real ((closedBall (0 : E) 1 zero_le_one).polarBody
        (zero_mem_interior_closedBall zero_lt_one) : Set E) =
      volume.real (Metric.closedBall (0 : E) 1) ^ 2 := by
  rw [polarBody_closedBall zero_lt_one, coe_closedBall, coe_closedBall, inv_one, sq]

/-- The origin belongs to the interior of the planar unit square $[-1, 1]^2$. -/
theorem zero_mem_interior_unitSquareEuclideanFinTwo :
    (0 : EuclideanSpace ℝ (Fin 2)) ∈
      interior (unitSquareEuclideanFinTwo : Set (EuclideanSpace ℝ (Fin 2))) := by
  refine mem_interior.mpr ⟨{x : EuclideanSpace ℝ (Fin 2) | x 0 ∈ Ioo (-1 : ℝ) 1 ∧
      x 1 ∈ Ioo (-1 : ℝ) 1}, ?_, ?_, by simp⟩
  · rintro x ⟨h0, h1⟩
    rw [SetLike.mem_coe, mem_unitSquareEuclideanFinTwo]
    exact ⟨Ioo_subset_Icc_self h0, Ioo_subset_Icc_self h1⟩
  · exact (isOpen_Ioo.preimage (PiLp.continuous_apply 2 _ 0)).inter
      (isOpen_Ioo.preimage (PiLp.continuous_apply 2 _ 1))

private lemma volume_real_unitSquareEuclideanFinTwo :
    volume.real (unitSquareEuclideanFinTwo : Set (EuclideanSpace ℝ (Fin 2))) = 4 := by
  have hmp := PiLp.volume_preserving_toLp (Fin 2)
  have hpre : (@WithLp.toLp 2 (Fin 2 → ℝ)) ⁻¹'
      (unitSquareEuclideanFinTwo : Set (EuclideanSpace ℝ (Fin 2))) =
      Icc (fun _ : Fin 2 ↦ (-1 : ℝ)) (fun _ : Fin 2 ↦ (1 : ℝ)) := by
    ext x; simp only [mem_preimage, SetLike.mem_coe, mem_unitSquareEuclideanFinTwo, Pi.le_def,
      mem_Icc]
    exact ⟨fun ⟨h0, h1⟩ ↦ ⟨fun i ↦ by fin_cases i <;> [exact h0.1; exact h1.1],
        fun i ↦ by fin_cases i <;> [exact h0.2; exact h1.2]⟩,
      fun ⟨hlo, hhi⟩ ↦ ⟨⟨hlo 0, hhi 0⟩, ⟨hlo 1, hhi 1⟩⟩⟩
  have hvol : volume (unitSquareEuclideanFinTwo : Set (EuclideanSpace ℝ (Fin 2))) =
      ENNReal.ofReal 4 := by
    rw [← hmp.measure_preimage unitSquareEuclideanFinTwo.isClosed.measurableSet.nullMeasurableSet,
      hpre, Real.volume_Icc_pi, Fin.prod_univ_two]
    norm_num
  rw [measureReal_def, hvol, ENNReal.toReal_ofReal (by norm_num)]

private def squareToCrossLinear : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun x := WithLp.toLp 2 ![(x 0 + x 1) / 2, (x 0 - x 1) / 2]
  map_add' x y := by ext i; fin_cases i <;> simp <;> ring
  map_smul' c x := by ext i; fin_cases i <;> simp <;> ring

private lemma polarBody_unitSquareEuclideanFinTwo_eq_image :
    ((unitSquareEuclideanFinTwo.polarBody zero_mem_interior_unitSquareEuclideanFinTwo :
      ConvexBody (EuclideanSpace ℝ (Fin 2))) : Set (EuclideanSpace ℝ (Fin 2))) =
      squareToCrossLinear.toContinuousLinearMap ''
        (unitSquareEuclideanFinTwo : Set (EuclideanSpace ℝ (Fin 2))) := by
  ext y; rw [SetLike.mem_coe, mem_polarBody]
  have hpolar_iff : (∀ x ∈ unitSquareEuclideanFinTwo, ⟪x, y⟫_ℝ ≤ 1) ↔ |y 0| + |y 1| ≤ 1 := by
    constructor
    · intro hy
      let s0 : ℝ := if 0 ≤ y 0 then 1 else -1
      let s1 : ℝ := if 0 ≤ y 1 then 1 else -1
      let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![s0, s1]
      have hx_mem : x ∈ unitSquareEuclideanFinTwo := by
        rw [mem_unitSquareEuclideanFinTwo]
        exact ⟨by dsimp [x, s0]; split_ifs <;> norm_num, by dsimp [x, s1]; split_ifs <;> norm_num⟩
      have hle := hy x hx_mem
      rw [PiLp.inner_apply, Fin.sum_univ_two] at hle
      simp only [RCLike.inner_apply, conj_trivial, x, Matrix.cons_val_zero,
        Matrix.cons_val_one] at hle
      have hs0 : y 0 * s0 = |y 0| := by
        dsimp [s0]; split_ifs with h0
        · rw [abs_of_nonneg h0]; ring
        · rw [abs_of_neg (not_le.mp h0)]; ring
      have hs1 : y 1 * s1 = |y 1| := by
        dsimp [s1]; split_ifs with h1
        · rw [abs_of_nonneg h1]; ring
        · rw [abs_of_neg (not_le.mp h1)]; ring
      linarith
    · intro habs x hx
      rw [mem_unitSquareEuclideanFinTwo, mem_Icc, mem_Icc] at hx
      rw [PiLp.inner_apply, Fin.sum_univ_two]; simp only [RCLike.inner_apply, conj_trivial]
      have h0 : y 0 * x 0 ≤ |y 0| :=
        (le_abs_self _).trans ((abs_mul _ _).trans_le
          ((mul_le_mul_of_nonneg_left (abs_le.mpr hx.1) (abs_nonneg _)).trans_eq (mul_one _)))
      have h1 : y 1 * x 1 ≤ |y 1| :=
        (le_abs_self _).trans ((abs_mul _ _).trans_le
          ((mul_le_mul_of_nonneg_left (abs_le.mpr hx.2) (abs_nonneg _)).trans_eq (mul_one _)))
      linarith
  rw [hpolar_iff, mem_image]
  constructor
  · intro habs
    refine ⟨WithLp.toLp 2 ![y 0 + y 1, y 0 - y 1], ?_, ?_⟩
    · rw [SetLike.mem_coe, mem_unitSquareEuclideanFinTwo, mem_Icc, mem_Icc]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      exact ⟨⟨by linarith [le_abs_self (y 0), neg_le_abs (y 0), le_abs_self (y 1),
          neg_le_abs (y 1)],
        by linarith [le_abs_self (y 0), neg_le_abs (y 0), le_abs_self (y 1), neg_le_abs (y 1)]⟩,
        ⟨by linarith [le_abs_self (y 0), neg_le_abs (y 0), le_abs_self (y 1), neg_le_abs (y 1)],
        by linarith [le_abs_self (y 0), neg_le_abs (y 0), le_abs_self (y 1), neg_le_abs (y 1)]⟩⟩
    · ext i; fin_cases i <;> simp [squareToCrossLinear]
  · rintro ⟨x, hx, rfl⟩
    rw [SetLike.mem_coe, mem_unitSquareEuclideanFinTwo, mem_Icc, mem_Icc] at hx
    change |(x 0 + x 1) / 2| + |(x 0 - x 1) / 2| ≤ 1
    rcases abs_cases ((x 0 + x 1) / 2) with ⟨h1, -⟩ | ⟨h1, -⟩ <;>
      rcases abs_cases ((x 0 - x 1) / 2) with ⟨h2, -⟩ | ⟨h2, -⟩ <;> linarith

/-- **Planar Square Mahler Volume**: the origin-symmetric unit square $Q = [-1, 1]^2 \subseteq
\mathbb{R}^2$ has exact Mahler volume product $\mathrm{vol}(Q)\,\mathrm{vol}(Q^\circ) = 8$. -/
theorem volume_mul_volume_polarBody_unitSquareEuclideanFinTwo :
    volume.real (unitSquareEuclideanFinTwo : Set (EuclideanSpace ℝ (Fin 2))) *
      volume.real ((unitSquareEuclideanFinTwo.polarBody
        zero_mem_interior_unitSquareEuclideanFinTwo :
        ConvexBody (EuclideanSpace ℝ (Fin 2))) : Set (EuclideanSpace ℝ (Fin 2))) = 8 := by
  let hb := EuclideanSpace.basisFun (Fin 2) ℝ
  have hdet : LinearMap.det squareToCrossLinear = -1 / 2 := by
    rw [← LinearMap.det_toMatrix hb.toBasis, Matrix.det_fin_two]
    have hentry : ∀ i j : Fin 2, LinearMap.toMatrix hb.toBasis hb.toBasis squareToCrossLinear i j =
        (squareToCrossLinear (hb j)) i := fun i j ↦ by
      rw [LinearMap.toMatrix_apply]; simp [hb, OrthonormalBasis.coe_toBasis_repr_apply]
    rw [hentry 0 0, hentry 0 1, hentry 1 0, hentry 1 1]
    simp [hb, squareToCrossLinear, EuclideanSpace.basisFun_apply]; norm_num
  have hvol_pol : volume.real ((unitSquareEuclideanFinTwo.polarBody
      zero_mem_interior_unitSquareEuclideanFinTwo :
      ConvexBody (EuclideanSpace ℝ (Fin 2))) : Set (EuclideanSpace ℝ (Fin 2))) = 2 := by
    rw [polarBody_unitSquareEuclideanFinTwo_eq_image, measureReal_def,
      Measure.addHaar_image_continuousLinearMap volume squareToCrossLinear.toContinuousLinearMap,
      ENNReal.toReal_mul, ← measureReal_def, volume_real_unitSquareEuclideanFinTwo]
    change ENNReal.toReal (ENNReal.ofReal |LinearMap.det squareToCrossLinear|) * 4 = 2
    rw [hdet, show |(-1 / 2 : ℝ)| = 1 / 2 by norm_num, ENNReal.toReal_ofReal (by norm_num)]
    norm_num
  rw [volume_real_unitSquareEuclideanFinTwo, hvol_pol]; norm_num

/-- **Strict Blaschke–Santaló Witness**: the origin-symmetric planar unit square
$Q = [-1, 1]^2 \subseteq \mathbb{R}^2$ is not an ellipsoid and satisfies the strict
Blaschke–Santaló inequality $\mathrm{vol}(Q)\,\mathrm{vol}(Q^\circ) < \mathrm{vol}(B_1)^2$. -/
theorem volume_mul_volume_polarBody_unitSquareEuclideanFinTwo_lt :
    volume.real (unitSquareEuclideanFinTwo : Set (EuclideanSpace ℝ (Fin 2))) *
      volume.real ((unitSquareEuclideanFinTwo.polarBody
        zero_mem_interior_unitSquareEuclideanFinTwo :
        ConvexBody (EuclideanSpace ℝ (Fin 2))) : Set (EuclideanSpace ℝ (Fin 2))) <
      volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) ^ 2 := by
  refine lt_of_le_of_ne
    (volume_mul_volume_polarBody_le isOriginSymmetric_unitSquareEuclideanFinTwo
      zero_mem_interior_unitSquareEuclideanFinTwo) fun hEq ↦ ?_
  have hEll := (volume_mul_volume_polarBody_eq_iff_isEllipsoid (by norm_num : 1 ≤ 2)
    isOriginSymmetric_unitSquareEuclideanFinTwo
    zero_mem_interior_unitSquareEuclideanFinTwo).mp hEq
  have hEq_set : (unitSquareEuclideanFinTwo : Set (EuclideanSpace ℝ (Fin 2))) =
      Convex.symmUnitCube 2 := by
    ext x
    simp only [SetLike.mem_coe, mem_unitSquareEuclideanFinTwo, mem_Icc,
      Convex.mem_symmUnitCube_iff, abs_le]
    exact ⟨fun ⟨h0, h1⟩ i ↦ by fin_cases i <;> assumption, fun h ↦ ⟨h 0, h 1⟩⟩
  exact Convex.not_isEllipsoid_symmUnitCube_finTwo (hEq_set ▸ hEll)

end Witnesses

end ConvexBody

end
