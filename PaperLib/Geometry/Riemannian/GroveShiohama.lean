/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Riemannian.Toponogov

import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Uniqueness
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.VectorSpace

/-!
# Grove–Shiohama Angle Lemma

Pure-proof under standard Lean axioms of the Grove–Shiohama angle lemma from Toponogov's hinge
comparison theorem: on
every complete boundaryless smooth Riemannian manifold `(M, g)` of dimension `n ≥ 2` with
sectional curvature `K ≥ 1` everywhere and strict diameter `∃ p₀ q₀, π / 2 < dist p₀ q₀`, a
diameter-maximizing pair `p ≠ q` satisfies `⟪σ'(0), γ'(0)⟫ < 0` for any unit-speed minimizing
geodesic segments `σ` from `x` to `p` and `γ` from `x` to `q` based at `x ∉ {p, q}`.

## Main declarations

* `TauCeti.Manifold.minDirs`, `TauCeti.Manifold.minDirs_def`, `TauCeti.Manifold.mem_minDirs_iff`:
  set of unit initial velocities of minimizing geodesics from `x` to `y`.
* `TauCeti.Manifold.exists_dist_gt_and_forall_inner_curveVelocity_neg_of_sectionalCurvature_ge_one`:
  Grove–Shiohama angle lemma for unit-speed minimizing geodesic segments.
* `TauCeti.Manifold.exists_dist_gt_and_forall_inner_curveVelocity_neg_sphere`: unconditional active
  round `2`-sphere witness (`S²` with `MetricSpace.ofRiemannianMetric`).
* `TauCeti.Manifold.not_exists_dist_gt_and_forall_inner_curveVelocity_neg_euclideanSpace`:
  sharpness witness on flat `EuclideanSpace ℝ (Fin 2)` (`K ≡ 0`) showing the `K ≥ 1` hypothesis
  cannot be dropped.
-/

@[expose] public section

noncomputable section

open Bundle CovariantDerivative Filter Function Manifold Metric Module Set
open scoped ContDiff ENNReal InnerProductSpace Manifold Real RealInnerProductSpace Topology

namespace TauCeti.Manifold

/-! ### 1. Minimizing initial directions -/

section MinDirs

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  (M : Type*) [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- The set of unit tangent vectors `v : TangentSpace I x` whose unit-speed radial geodesic
`s ↦ riemannianExp I M x (s • v)` reaches `y` at time `dist x y` (hence minimizes distance from
`x` to `y`). -/
def minDirs (x y : M) : Set (TangentSpace I x) :=
  {v : TangentSpace I x | ‖v‖ = 1 ∧ riemannianExp I M x (dist x y • v) = y}

/-- Definitional unfolding of `minDirs`. -/
theorem minDirs_def (x y : M) :
    minDirs I M x y = {v : TangentSpace I x | ‖v‖ = 1 ∧ riemannianExp I M x (dist x y • v) = y} :=
  rfl

/-- Membership characterization for `minDirs`. -/
@[simp]
theorem mem_minDirs_iff (x y : M) (v : TangentSpace I x) :
    v ∈ minDirs I M x y ↔ ‖v‖ = 1 ∧ riemannianExp I M x (dist x y • v) = y :=
  Iff.rfl

end MinDirs

section MinDirsProperties

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M]

private theorem expDomain_eq_univ [CompleteSpace M] (x : M) : expDomain I M x = univ := by
  have := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
    (IB := I) (n := ∞) (F := E) (V := fun z : M ↦ TangentSpace I z)
  exact expDomain_eq_univ_of_completeSpace (I := I) x

private theorem nonempty_minDirs [CompleteSpace M] {x y : M} (hxy : x ≠ y) :
    (minDirs I M x y).Nonempty := by
  obtain ⟨v, hvq, hvn⟩ := exists_riemannianExp_eq_and_norm_eq_dist (expDomain_eq_univ (I := I) x) y
  have hd_pos : 0 < dist x y := dist_pos.mpr hxy
  refine ⟨(dist x y)⁻¹ • v, ?_, ?_⟩
  · rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hd_pos, hvn, inv_mul_cancel₀ hd_pos.ne']
  · rw [smul_smul, mul_inv_cancel₀ hd_pos.ne', one_smul, hvq]

private theorem isCompact_minDirs [CompleteSpace M] (x y : M) : IsCompact (minDirs I M x y) := by
  have heq : minDirs I M x y =
      Metric.sphere (0 : TangentSpace I x) 1 ∩
        (fun v : TangentSpace I x ↦ riemannianExp I M x (dist x y • v)) ⁻¹' {y} := by
    ext v; simp [minDirs_def]
  rw [heq]
  have hcont : Continuous (fun v : TangentSpace I x ↦ riemannianExp I M x (dist x y • v)) := by
    have hexp : Continuous (riemannianExp I M x) :=
      continuousOn_univ.mp ((expDomain_eq_univ (I := I) x) ▸ continuousOn_riemannianExp x)
    exact hexp.comp (continuous_const.smul continuous_id)
  exact (isCompact_sphere (0 : TangentSpace I x) 1).inter_right (isClosed_singleton.preimage hcont)

private theorem dist_riemannianExp_of_mem_minDirs {x y : M} {v : TangentSpace I x}
    (hv : v ∈ minDirs I M x y) {s : ℝ} (hs0 : 0 ≤ s) (hsd : s ≤ dist x y) :
    dist x (riemannianExp I M x (s • v)) = s := by
  have hmin : dist x (riemannianExp I M x (dist x y • v)) = ‖dist x y • v‖ := by
    rw [hv.2, norm_smul, hv.1, mul_one, Real.norm_of_nonneg dist_nonneg]
  simpa only [norm_smul, hv.1, mul_one, Real.norm_of_nonneg hs0] using
    dist_riemannianExp_smul_eq_norm_of_le hmin hs0 hsd

private theorem dist_riemannianExp_sub_of_mem_minDirs {x y : M} {v : TangentSpace I x}
    (hv : v ∈ minDirs I M x y) {s : ℝ} (hs0 : 0 ≤ s) (hsd : s ≤ dist x y) :
    dist y (riemannianExp I M x (s • v)) = dist x y - s := by
  have hmin : dist x (riemannianExp I M x (dist x y • v)) = ‖dist x y • v‖ := by
    rw [hv.2, norm_smul, hv.1, mul_one, Real.norm_of_nonneg dist_nonneg]
  have h := dist_riemannianExp_smul_riemannianExp_smul_of_mem_Icc hmin ⟨hs0, hsd⟩
    ⟨dist_nonneg, le_rfl⟩
  rw [hv.2, hv.1, mul_one, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hsd), dist_comm] at h
  exact h

end MinDirsProperties

/-! ### 2. Toponogov obtuse-angle property for diameter-maximizing pairs -/

section ToponogovSeparation

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M]

private theorem cos_lt_cos_mul_cos_of_le_diam {a b D : ℝ}
    (ha0 : 0 < a) (hb0 : 0 < b) (haD : a ≤ D) (hbD : b ≤ D)
    (hD_half : Real.pi / 2 < D) (hD_pi : D ≤ Real.pi)
    (ha_pi : a < Real.pi) (hb_pi : b < Real.pi) :
    Real.cos D < Real.cos a * Real.cos b := by
  have hD_nonneg : 0 ≤ D := (half_pos Real.pi_pos).le.trans hD_half.le
  have hcosD : Real.cos D < 0 :=
    Real.cos_neg_of_pi_div_two_lt_of_lt hD_half (by linarith [Real.pi_pos])
  have hcos_a_le : Real.cos D ≤ Real.cos a :=
    Real.strictAntiOn_cos.antitoneOn ⟨ha0.le, ha_pi.le⟩ ⟨hD_nonneg, hD_pi⟩ haD
  have hcos_b_le : Real.cos D ≤ Real.cos b :=
    Real.strictAntiOn_cos.antitoneOn ⟨hb0.le, hb_pi.le⟩ ⟨hD_nonneg, hD_pi⟩ hbD
  have hcos_a_lt1 : Real.cos a < 1 := by
    rw [← Real.cos_zero]
    exact Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ⟨ha0.le, ha_pi.le⟩ ha0
  have hcos_b_lt1 : Real.cos b < 1 := by
    rw [← Real.cos_zero]
    exact Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ⟨hb0.le, hb_pi.le⟩ hb0
  rcases le_or_gt (Real.cos a) 0 with ha_neg | ha_pos <;>
    rcases le_or_gt (Real.cos b) 0 with hb_neg | hb_pos
  · exact hcosD.trans_le (mul_nonneg_of_nonpos_of_nonpos ha_neg hb_neg)
  · by_cases ha0_eq : Real.cos a = 0
    · rw [ha0_eq, zero_mul]; exact hcosD
    · have ha_lt : Real.cos a < 0 := lt_of_le_of_ne ha_neg ha0_eq
      calc Real.cos D ≤ Real.cos a := hcos_a_le
        _ = 1 * Real.cos a := (one_mul _).symm
        _ < Real.cos b * Real.cos a := mul_lt_mul_of_neg_right hcos_b_lt1 ha_lt
        _ = Real.cos a * Real.cos b := mul_comm _ _
  · by_cases hb0_eq : Real.cos b = 0
    · rw [hb0_eq, mul_zero]; exact hcosD
    · have hb_lt : Real.cos b < 0 := lt_of_le_of_ne hb_neg hb0_eq
      calc Real.cos D ≤ Real.cos b := hcos_b_le
        _ = 1 * Real.cos b := (one_mul _).symm
        _ < Real.cos a * Real.cos b := mul_lt_mul_of_neg_right hcos_a_lt1 hb_lt
  · exact hcosD.trans_le (mul_pos ha_pos hb_pos).le

private theorem inner_neg_of_mem_minDirs
    (hdim : 2 ≤ Module.finrank ℝ E)
    (hK : ∀ (x : M) (u v : TangentSpace I x), LinearIndependent ℝ ![u, v] →
      1 ≤ (leviCivitaConnection I M).sectionalCurvature
        (isMetricCompatible_leviCivitaConnection I) x u v)
    {p q x : M} (hmax : ∀ y z : M, dist y z ≤ dist p q) (hD_half : Real.pi / 2 < dist p q)
    (hxp : x ≠ p) (hxq : x ≠ q)
    {u w : TangentSpace I x} (hu : u ∈ minDirs I M x p) (hw : w ∈ minDirs I M x q) :
    inner ℝ u w < 0 := by
  set a := dist x p
  set b := dist x q
  set D := dist p q
  have ha0 : 0 < a := dist_pos.mpr hxp
  have hb0 : 0 < b := dist_pos.mpr hxq
  have haD : a ≤ D := hmax x p
  have hbD : b ≤ D := hmax x q
  have hD_pi : D ≤ Real.pi := by
    have hcm := compactSpace_of_completeSpace_of_sectionalCurvature_ge hdim one_pos hK
    have : CompactSpace M := hcm.1
    exact (Metric.dist_le_diam_of_mem isCompact_univ.isBounded (mem_univ p) (mem_univ q)).trans
      (by simpa [Real.sqrt_one] using hcm.2)
  have hmin_a : dist x (riemannianExp I M x (a • u)) = a := by rw [hu.2]
  have hmin_b : dist x (riemannianExp I M x (b • w)) = b := by rw [hw.2]
  have htop := toponogov_hinge_cos_le_riemannianExp hdim hK hu.1 hw.1 ha0.le hb0.le hmin_a hmin_b
  rw [hu.2, hw.2] at htop
  have ha_pi : a < Real.pi := by
    refine lt_of_le_of_ne (haD.trans hD_pi) fun ha_eq ↦ ?_
    have hD_eq : dist p q = Real.pi := le_antisymm hD_pi (ha_eq ▸ haD)
    rw [ha_eq, Real.cos_pi, Real.sin_pi, zero_mul, zero_mul, add_zero, hD_eq, Real.cos_pi] at htop
    have hcos_b_ge : 1 ≤ Real.cos b := by linarith
    have hb_le_pi : b ≤ Real.pi := hbD.trans hD_pi
    have hcos_b_lt : Real.cos b < 1 := by
      rw [← Real.cos_zero]
      exact Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ⟨hb0.le, hb_le_pi⟩ hb0
    linarith
  have hb_pi : b < Real.pi := by
    refine lt_of_le_of_ne (hbD.trans hD_pi) fun hb_eq ↦ ?_
    have hD_eq : dist p q = Real.pi := le_antisymm hD_pi (hb_eq ▸ hbD)
    rw [hb_eq, Real.cos_pi, Real.sin_pi, mul_zero, zero_mul, add_zero, hD_eq, Real.cos_pi] at htop
    have hcos_a_ge : 1 ≤ Real.cos a := by linarith
    have ha_le_pi : a ≤ Real.pi := haD.trans hD_pi
    have hcos_a_lt : Real.cos a < 1 := by
      rw [← Real.cos_zero]
      exact Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ⟨ha0.le, ha_le_pi⟩ ha0
    linarith
  have hcos_lt : Real.cos D < Real.cos a * Real.cos b :=
    cos_lt_cos_mul_cos_of_le_diam ha0 hb0 haD hbD hD_half hD_pi ha_pi hb_pi
  have hsin_pos : 0 < Real.sin a * Real.sin b :=
    mul_pos (Real.sin_pos_of_pos_of_lt_pi ha0 ha_pi) (Real.sin_pos_of_pos_of_lt_pi hb0 hb_pi)
  have hmul_neg : Real.sin a * Real.sin b * inner ℝ u w < 0 := by linarith
  exact (mul_neg_iff.mp hmul_neg).elim (fun ⟨_, h⟩ ↦ h)
    (fun ⟨h, _⟩ ↦ False.elim (lt_asymm hsin_pos h))

private theorem mem_minDirs_of_isGeodesicCurveOn {x y : M} {σ : ℝ → M}
    (hσ0 : σ 0 = x) (hσy : σ (dist x y) = y)
    (hσ_geo : IsGeodesicCurveOn I σ (Icc 0 (dist x y)))
    (hσ_unit : ∀ t ∈ Icc 0 (dist x y), ‖curveVelocityWithin I σ (Icc 0 (dist x y)) t‖ = 1) :
    tangentSpaceCast I (σ 0) x (curveVelocityWithin I σ (Icc 0 (dist x y)) 0) ∈
      minDirs I M x y := by
  let u : TangentSpace I x :=
    tangentSpaceCast I (σ 0) x (curveVelocityWithin I σ (Icc 0 (dist x y)) 0)
  have h0 : (0 : ℝ) ∈ Icc 0 (dist x y) := ⟨le_rfl, dist_nonneg⟩
  have hσ_from : IsGeodesicCurveOnFrom I σ (Icc 0 (dist x y)) x u :=
    ⟨hσ_geo, h0, TotalSpace.ext hσ0 (TauCeti.heq_tangentSpaceCast hσ0 _).symm⟩
  have hu : ‖u‖ = 1 := by
    have h := congrArg (fun z : TangentBundle I M ↦ ‖z.2‖) hσ_from.initial_eq
    simpa only [hσ_unit 0 h0] using h.symm
  have hJ : geodesicInterval I M x u = univ := by
    rw [geodesicInterval_eq_preimage_expDomain, expDomain_eq_univ, preimage_univ]
  have hσ_eq : EqOn (maximalGeodesic I M x u) σ (Icc 0 (dist x y)) :=
    hσ_from.eqOn_maximalGeodesic_of_subset isPreconnected_Icc (hJ ▸ subset_univ _)
  refine ⟨hu, ?_⟩
  exact (riemannianExp_smul x u (dist x y)).trans ((hσ_eq ⟨dist_nonneg, le_rfl⟩).trans hσy)

end ToponogovSeparation

section TangentCastInner

private theorem inner_eq_inner_tangentSpaceCast
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    {x y z : M} (hy : y = x) (hz : z = x)
    (v : TangentSpace I y) (w : TangentSpace I z) :
    @inner ℝ (TangentSpace I y) _ v w =
      inner ℝ (tangentSpaceCast I y x v) (tangentSpaceCast I z x w) := by
  subst hy; subst hz
  have hv : tangentSpaceCast I _ _ v = v := eq_of_heq (TauCeti.heq_tangentSpaceCast rfl v)
  have hw : tangentSpaceCast I _ _ w = w := eq_of_heq (TauCeti.heq_tangentSpaceCast rfl w)
  rw [hv, hw]

end TangentCastInner

section ToponogovAngle

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M]

/-- **Grove–Shiohama angle lemma.** On a complete boundaryless smooth Riemannian manifold `(M, g)`
of dimension `n ≥ 2` with sectional curvature `K ≥ 1` everywhere and strict diameter
`∃ p₀ q₀, π / 2 < dist p₀ q₀`, there exists a pair of distinct points `p ≠ q` such that for
every `x ∉ {p, q}` and any unit-speed minimizing geodesic segments `σ` from `x` to `p` and `γ` from
`x` to `q`, the initial velocities satisfy `⟪σ'(0), γ'(0)⟫ < 0`. -/
theorem exists_dist_gt_and_forall_inner_curveVelocity_neg_of_sectionalCurvature_ge_one
    (hdim : 2 ≤ Module.finrank ℝ E)
    (hK : ∀ (x : M) (u v : TangentSpace I x), LinearIndependent ℝ ![u, v] →
      1 ≤ (leviCivitaConnection I M).sectionalCurvature
        (isMetricCompatible_leviCivitaConnection I) x u v)
    (hdiam : ∃ p₀ q₀ : M, Real.pi / 2 < dist p₀ q₀) :
    ∃ p q : M, p ≠ q ∧
      ∀ x : M, x ≠ p → x ≠ q →
        ∀ (σ γ : ℝ → M),
          (σ 0 = x ∧ σ (dist x p) = p ∧ IsGeodesicCurveOn I σ (Icc 0 (dist x p)) ∧
            ∀ t ∈ Icc 0 (dist x p), ‖curveVelocityWithin I σ (Icc 0 (dist x p)) t‖ = 1) →
          (γ 0 = x ∧ γ (dist x q) = q ∧ IsGeodesicCurveOn I γ (Icc 0 (dist x q)) ∧
            ∀ t ∈ Icc 0 (dist x q), ‖curveVelocityWithin I γ (Icc 0 (dist x q)) t‖ = 1) →
          ⟪curveVelocityWithin I σ (Icc 0 (dist x p)) 0,
            curveVelocityWithin I γ (Icc 0 (dist x q)) 0⟫_ℝ < 0 := by
  have : CompactSpace M :=
    (compactSpace_of_completeSpace_of_sectionalCurvature_ge hdim one_pos hK).1
  obtain ⟨p₀, q₀, hp₀q₀⟩ := hdiam
  obtain ⟨⟨p, q⟩, -, hmax_pq⟩ := isCompact_univ.exists_isMaxOn
    (⟨(p₀, q₀), mem_univ _⟩ : (univ : Set (M × M)).Nonempty)
    (continuous_fst.dist continuous_snd).continuousOn
  have hmax : ∀ y z : M, dist y z ≤ dist p q := fun y z ↦ hmax_pq (mem_univ (y, z))
  have hD_half : Real.pi / 2 < dist p q := hp₀q₀.trans_le (hmax p₀ q₀)
  have hpq : p ≠ q := dist_pos.mp ((half_pos Real.pi_pos).trans hD_half)
  refine ⟨p, q, hpq, fun x hxp hxq σ γ hσ hγ ↦ ?_⟩
  rcases hσ with ⟨hσ0, hσp, hσ_geo, hσ_unit⟩
  rcases hγ with ⟨hγ0, hγq, hγ_geo, hγ_unit⟩
  have hu : tangentSpaceCast I (σ 0) x (curveVelocityWithin I σ (Icc 0 (dist x p)) 0) ∈
      minDirs I M x p :=
    mem_minDirs_of_isGeodesicCurveOn hσ0 hσp hσ_geo hσ_unit
  have hw : tangentSpaceCast I (γ 0) x (curveVelocityWithin I γ (Icc 0 (dist x q)) 0) ∈
      minDirs I M x q :=
    mem_minDirs_of_isGeodesicCurveOn hγ0 hγq hγ_geo hγ_unit
  rw [inner_eq_inner_tangentSpaceCast hσ0 hγ0]
  exact inner_neg_of_mem_minDirs hdim hK hmax hD_half hxp hxq hu hw

end ToponogovAngle

/-! ### 3. Unconditional round `S²` witness and flat Euclidean sharpness witness -/

section Witnesses

/-- Unconditional active witness on the round unit 2-sphere `S²` equipped with its intrinsic
Riemannian metric `MetricSpace.ofRiemannianMetric`: `S²` satisfies all hypotheses of the
Grove–Shiohama angle lemma, so there exist distinct points `p ≠ q` whose minimizing geodesics from
any `x ∉ {p, q}` meet at a strictly obtuse angle (`⟪σ'(0), γ'(0)⟫ < 0`). -/
theorem exists_dist_gt_and_forall_inner_curveVelocity_neg_sphere :
    have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨by simp⟩
    have : ConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
      TauCeti.connectedSpace_sphere (n := 2)
    let ms : MetricSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
      TauCeti.MetricSpace.ofRiemannianMetric (𝓡 2)
        (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
    ∃ p q : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, p ≠ q ∧
      ∀ x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, x ≠ p → x ≠ q →
        ∀ (σ γ : ℝ → Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1),
          (σ 0 = x ∧ σ (@dist _ ms.toDist x p) = p ∧
            IsGeodesicCurveOn (𝓡 2) σ (Icc 0 (@dist _ ms.toDist x p)) ∧
            ∀ t ∈ Icc 0 (@dist _ ms.toDist x p),
              ‖curveVelocityWithin (𝓡 2) σ (Icc 0 (@dist _ ms.toDist x p)) t‖ = 1) →
          (γ 0 = x ∧ γ (@dist _ ms.toDist x q) = q ∧
            IsGeodesicCurveOn (𝓡 2) γ (Icc 0 (@dist _ ms.toDist x q)) ∧
            ∀ t ∈ Icc 0 (@dist _ ms.toDist x q),
              ‖curveVelocityWithin (𝓡 2) γ (Icc 0 (@dist _ ms.toDist x q)) t‖ = 1) →
          ⟪curveVelocityWithin (𝓡 2) σ (Icc 0 (@dist _ ms.toDist x p)) 0,
            curveVelocityWithin (𝓡 2) γ (Icc 0 (@dist _ ms.toDist x q)) 0⟫_ℝ < 0 := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨by simp⟩
  have : ConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    TauCeti.connectedSpace_sphere (n := 2)
  let ms := TauCeti.MetricSpace.ofRiemannianMetric (𝓡 2)
    (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
  have hcomp : @CompleteSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ms.toUniformSpace :=
    (@completeSpace_iff_isComplete_univ _ ms.toUniformSpace).mpr
      (@IsCompact.isComplete _ ms.toUniformSpace (s := Set.univ) isCompact_univ)
  have hriem : @IsRiemannianManifold (EuclideanSpace ℝ (Fin 2)) _ _ (EuclideanSpace ℝ (Fin 2)) _
      (𝓡 2) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) _ ms.toPseudoEMetricSpace _ _ :=
    @IsRiemannianManifold.mk _ _ _ _ _ (𝓡 2) _ _ ms.toPseudoEMetricSpace _ _ (fun _ _ ↦ rfl)
  have hdim : 2 ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) := by
    rw [finrank_euclideanSpace_fin]
  have hK : ∀ (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) (u v : TangentSpace (𝓡 2) x),
      LinearIndependent ℝ ![u, v] →
      1 ≤ (leviCivitaConnection (𝓡 2)
        (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)).sectionalCurvature
        (isMetricCompatible_leviCivitaConnection (𝓡 2)) x u v :=
    fun x u v huv ↦ by
      rw [((TauCeti.hasConstantSectionalCurvature_sphere
        (E := EuclideanSpace ℝ (Fin 3)) (n := 2)).hasSectionalCurvatureAt
        x).sectionalCurvature_eq u v huv]
  have hdiam : ∃ p₀ q₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      Real.pi / 2 < @dist _ ms.toDist p₀ q₀ := by
    obtain ⟨p₀⟩ := (inferInstance : Nonempty (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))
    refine ⟨p₀, -p₀, ?_⟩
    have hriem_ed := @edist_dist _ ms.toPseudoMetricSpace p₀ (-p₀)
    change Manifold.riemannianEDist (𝓡 2) p₀ (-p₀) = _ at hriem_ed
    rw [TauCeti.riemannianEDist_neg_sphere (E := EuclideanSpace ℝ (Fin 3)) (n := 2)
      (by omega) p₀] at hriem_ed
    have hfin := congrArg ENNReal.toReal hriem_ed
    rw [ENNReal.toReal_ofReal Real.pi_pos.le,
      ENNReal.toReal_ofReal (@dist_nonneg _ ms.toPseudoMetricSpace p₀ (-p₀))] at hfin
    change Real.pi / 2 < @dist _ ms.toDist p₀ (-p₀)
    rw [← hfin]
    linarith [Real.pi_pos]
  exact @exists_dist_gt_and_forall_inner_curveVelocity_neg_of_sectionalCurvature_ge_one
    (EuclideanSpace ℝ (Fin 2)) _ _ _ (EuclideanSpace ℝ (Fin 2)) _ (𝓡 2) _
    (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ms _ _ _ _ hriem hcomp hdim hK hdiam

/-- **Sharpness of the `K ≥ 1` hypothesis in the Grove–Shiohama angle lemma.** Flat
`EuclideanSpace ℝ (Fin 2)` is a complete `2`-dimensional boundaryless smooth Riemannian manifold
with sectional curvature `0` everywhere and `∃ p₀ q₀, π / 2 < dist p₀ q₀`, yet for every
distinct pair `p ≠ q` there exist `x ∉ {p, q}` and unit-speed minimizing geodesic segments `σ, γ`
from `x` to `p` and `q` whose initial velocities coincide (`⟪σ'(0), γ'(0)⟫ > 0`). -/
theorem not_exists_dist_gt_and_forall_inner_curveVelocity_neg_euclideanSpace :
    2 ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) ∧
      IsRiemannianManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) ∧
      CompleteSpace (EuclideanSpace ℝ (Fin 2)) ∧
      (∀ (x : EuclideanSpace ℝ (Fin 2))
          (u v : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) x),
        LinearIndependent ℝ ![u, v] →
        (leviCivitaConnection 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
          (EuclideanSpace ℝ (Fin 2))).sectionalCurvature
          (isMetricCompatible_leviCivitaConnection 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))) x u v = 0) ∧
      (∃ p₀ q₀ : EuclideanSpace ℝ (Fin 2), Real.pi / 2 < dist p₀ q₀) ∧
      ∀ p q : EuclideanSpace ℝ (Fin 2), p ≠ q →
        ∃ x : EuclideanSpace ℝ (Fin 2), x ≠ p ∧ x ≠ q ∧
          ∃ (σ γ : ℝ → EuclideanSpace ℝ (Fin 2)),
            (σ 0 = x ∧ σ (dist x p) = p ∧
              IsGeodesicCurveOn 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) σ (Icc 0 (dist x p)) ∧
              ∀ t ∈ Icc 0 (dist x p),
                ‖curveVelocityWithin 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) σ
                  (Icc 0 (dist x p)) t‖ = 1) ∧
            (γ 0 = x ∧ γ (dist x q) = q ∧
              IsGeodesicCurveOn 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) γ (Icc 0 (dist x q)) ∧
              ∀ t ∈ Icc 0 (dist x q),
                ‖curveVelocityWithin 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) γ
                  (Icc 0 (dist x q)) t‖ = 1) ∧
            0 < ⟪curveVelocityWithin 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) σ (Icc 0 (dist x p)) 0,
              curveVelocityWithin 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) γ
                (Icc 0 (dist x q)) 0⟫_ℝ := by
  refine ⟨by rw [finrank_euclideanSpace_fin], inferInstance, inferInstance, fun x u v _ ↦ ?_,
    ?_, fun p q hpq ↦ ?_⟩
  · simp [sectionalCurvature_apply, curvatureTensor_leviCivitaConnection_model_space]
  · refine ⟨0, (Real.pi : ℝ) • EuclideanSpace.single 0 (1 : ℝ), ?_⟩
    have hnorm : ‖EuclideanSpace.single (0 : Fin 2) (1 : ℝ)‖ = 1 := by
      rw [EuclideanSpace.norm_eq]
      simp
    rw [dist_zero_left, norm_smul, hnorm, mul_one, Real.norm_of_nonneg Real.pi_pos.le]
    linarith [Real.pi_pos]
  · let x : EuclideanSpace ℝ (Fin 2) := p + (p - q)
    have hsub_ne : p - q ≠ 0 := sub_ne_zero.mpr hpq
    have hxp : x ≠ p := by
      intro h
      have : p - q = 0 := by simpa [x] using congrArg (· - p) h
      exact hsub_ne this
    have hxq : x ≠ q := by
      intro h
      have h2 : (2 : ℝ) • (p - q) = 0 := by
        calc (2 : ℝ) • (p - q) = x - q := by simp only [x]; module
          _ = 0 := sub_eq_zero.mpr h
      exact hsub_ne ((smul_eq_zero.mp h2).resolve_left two_ne_zero)
    let v : EuclideanSpace ℝ (Fin 2) := ‖q - p‖⁻¹ • (q - p)
    have hqp_ne : q - p ≠ 0 := sub_ne_zero.mpr hpq.symm
    have hv_norm : ‖v‖ = 1 := norm_smul_inv_norm hqp_ne
    let σ : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ x + t • v
    have hdxp : dist x p = ‖q - p‖ := by
      rw [dist_eq_norm, show x - p = -(q - p) by simp only [x]; abel, norm_neg]
    have hdxq : dist x q = 2 * ‖q - p‖ := by
      rw [dist_eq_norm, show x - q = (-2 : ℝ) • (q - p) by simp only [x]; module, norm_smul,
        Real.norm_eq_abs, abs_neg, abs_of_pos two_pos]
    have hσp : σ (dist x p) = p := by
      dsimp only [σ, v]
      rw [hdxp, smul_inv_smul₀ (norm_ne_zero_iff.mpr hqp_ne)]
      simp only [x]; abel
    have hσq : σ (dist x q) = q := by
      dsimp only [σ, v]
      rw [hdxq, smul_smul, mul_assoc, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hqp_ne), mul_one]
      simp only [x]; module
    have hvel : ∀ {a : ℝ} (ha : 0 < a) {t : ℝ}, t ∈ Icc 0 a →
        curveVelocityWithin 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) σ (Icc 0 a) t =
          (NormedSpace.fromTangentSpace (σ t)).symm v := by
      intro a ha t ht
      have hderiv : HasDerivWithinAt σ v (Icc 0 a) t := by
        simpa [σ] using (((hasDerivAt_id t).smul_const v).const_add x).hasDerivWithinAt
      rw [curveVelocityWithin_eq_derivWithin, hderiv.derivWithin ((uniqueDiffOn_Icc ha) t ht)]
      rfl
    have hgeo : ∀ {a : ℝ} (ha : 0 < a),
        IsGeodesicCurveOn 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) σ (Icc 0 a) :=
      fun ha ↦ (isGeodesicCurveOnFrom_add_smul x v).isGeodesicCurveOn.mono (uniqueDiffOn_Icc ha)
        (subset_univ _)
    refine ⟨x, hxp, hxq, σ, σ,
      ⟨by simp [σ], hσp, hgeo (dist_pos.mpr hxp), fun t ht ↦ ?_⟩,
      ⟨by simp [σ], hσq, hgeo (dist_pos.mpr hxq), fun t ht ↦ ?_⟩, ?_⟩
    · rw [hvel (dist_pos.mpr hxp) ht, norm_tangentSpace_vectorSpace]
      simpa using hv_norm
    · rw [hvel (dist_pos.mpr hxq) ht, norm_tangentSpace_vectorSpace]
      simpa using hv_norm
    · rw [hvel (dist_pos.mpr hxp) ⟨le_rfl, dist_nonneg⟩,
        hvel (dist_pos.mpr hxq) ⟨le_rfl, dist_nonneg⟩,
        real_inner_self_eq_norm_sq, norm_tangentSpace_vectorSpace]
      simp [hv_norm]

end Witnesses

end TauCeti.Manifold

end
