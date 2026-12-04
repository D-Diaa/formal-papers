/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Group.BallSphere
public import Mathlib.Geometry.Manifold.Riemannian.Basic
public import TauCeti.Geometry.Manifold.MFDeriv.Curve
public import TauCeti.Geometry.Manifold.Riemannian.Distance
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Trajectory
public import TauCeti.Geometry.Manifold.Riemannian.Sphere.Basic
public import TauCeti.Geometry.Sphere.Connected

import PaperLib.Geometry.Riemannian.GroveShiohamaFlow
import PaperLib.Topology.Manifold.HighDimPoincare
import TauCeti.Geometry.Manifold.Instances.Sphere
import TauCeti.Geometry.Manifold.Riemannian.ArcLength
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Compact
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Gauss.Distance
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Normal.Coordinates
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Uniqueness
import TauCeti.Geometry.Manifold.Riemannian.Sphere.Geodesic

/-!
# Critical-Point-Free Distance Flow Gluing to Twisted Sphere (Grove–Shiohama Gluing)

Under standard Lean axioms, topological sphere recognition theorem for a compact connected
boundaryless `C^∞`
Riemannian `n`-manifold `(M, g)` admitting two distinct points `p ≠ q` such that at every
`x ∉ {p, q}`, every pair of unit-speed minimizing geodesics from `x` to `p` and `q` makes an
obtuse angle (`⟪σ'(0), γ'(0)⟫ < 0`). Using the vector field and hitting times constructed in
`PaperLib.Geometry.Riemannian.GroveShiohamaFlow`, the flow glues normal balls around `p` and `q`
into a twisted sphere `TwistedSphere ψ ≃ₜ Sⁿ`.

## Main declarations

* `TauCeti.Manifold.nonempty_homeomorph_sphere_of_forall_inner_curveVelocity_neg`:
  critical-point-free distance flow to twisted sphere theorem.
* `TauCeti.Manifold.forall_inner_curveVelocity_neg_sphere`:
  active obtuse-angle witness for antipodal poles on a connected round unit sphere `Sⁿ`.
* `TauCeti.Manifold.nonempty_homeomorph_sphere_witness_two`:
  concrete non-vacuity witness on `S²`.
-/

public section

noncomputable section

open Bundle CovariantDerivative Filter Function Manifold Metric Module Set Topology
open scoped ContDiff ENNReal InnerProductSpace Manifold Real RealInnerProductSpace Topology

namespace TauCeti.Manifold

/-! ### 5. Twisted-Sphere Gluing and Round-Sphere Witnesses -/

section MainTheorems

private lemma mem_image_riemannianExp_ball_of_mem_ball
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    [IsRiemannianManifold I M]
    {p y : M} {r : ℝ} (hU : IsNormalDomain I M p (Metric.ball 0 r))
    (hy : y ∈ Metric.ball p r) :
    y ∈ riemannianExp I M p '' Metric.ball (0 : TangentSpace I p) r := by
  rw [hU.image_riemannianExp_ball Subset.rfl, mem_eball', edist_dist]
  rw [Metric.mem_ball, dist_comm] at hy
  exact (ENNReal.ofReal_lt_ofReal_iff (dist_nonneg.trans_lt hy)).2 hy

private lemma norm_riemannianLog_eq_dist
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    [IsRiemannianManifold I M]
    {p y : M} {r : ℝ} (hU : IsNormalDomain I M p (Metric.ball 0 r))
    (hy : y ∈ Metric.ball p r) :
    ‖riemannianLog I M p (Metric.ball 0 r) y‖ = dist p y := by
  have hed := hU.edist_eq_enorm_riemannianLog_of_mem_ball Subset.rfl
    (mem_image_riemannianExp_ball_of_mem_ball hU hy)
  have hto := congrArg ENNReal.toReal hed
  rw [← dist_edist, toReal_eNorm] at hto
  exact hto.symm

private noncomputable def normalSphereHomeomorph
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [CompactSpace M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    [IsRiemannianManifold I M]
    (p : M) {ε r₀ : ℝ} (hr₀ : 0 < r₀) (hr₂ : r₀ < 2 * ε)
    (hU : IsNormalDomain I M p (Metric.ball 0 (2 * ε)))
    (e : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) ≃ₗᵢ[ℝ] TangentSpace I p) :
    Metric.sphere (0 : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) 1 ≃ₜ
      {y : M // dist p y = r₀} := by
  have hcomp_s : CompactSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_sphere 0 1)
  have hcont_exp : Continuous (riemannianExp I M p) :=
    (contMDiffOn_univ.mp (by
      simpa only [expDomain_eq_univ_of_compactSpace] using
        contMDiffOn_riemannianExp (I := I) (M := M) p)).continuous
  let toFun : Metric.sphere (0 : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) 1 →
      {y : M // dist p y = r₀} := fun u ↦
    ⟨riemannianExp I M p (r₀ • e u.1), by
      have hv : r₀ • e u.1 ∈ Metric.ball (0 : TangentSpace I p) (2 * ε) := by
        rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg hr₀.le, e.norm_map,
          mem_sphere_zero_iff_norm.mp u.2, mul_one]; exact hr₂
      rw [hU.dist_riemannianExp_eq_of_mem_ball Subset.rfl hv, norm_smul,
        Real.norm_of_nonneg hr₀.le, e.norm_map, mem_sphere_zero_iff_norm.mp u.2, mul_one]⟩
  let invFun : {y : M // dist p y = r₀} →
      Metric.sphere (0 : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) 1 := fun y ↦
    ⟨r₀⁻¹ • e.symm (riemannianLog I M p (Metric.ball 0 (2 * ε)) y.1), by
      have hy : y.1 ∈ Metric.ball p (2 * ε) := by
        rw [Metric.mem_ball, dist_comm, y.2]; exact hr₂
      rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr₀.le),
        e.symm.norm_map, norm_riemannianLog_eq_dist hU hy, y.2, inv_mul_cancel₀ hr₀.ne']⟩
  refine Continuous.homeoOfEquivCompactToT2 (f := {
    toFun := toFun
    invFun := invFun
    left_inv := fun u ↦ Subtype.ext <| by
      have hv : r₀ • e u.1 ∈ Metric.ball (0 : TangentSpace I p) (2 * ε) := by
        rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg hr₀.le, e.norm_map,
          mem_sphere_zero_iff_norm.mp u.2, mul_one]; exact hr₂
      dsimp only [toFun, invFun]
      rw [hU.riemannianLog_riemannianExp hv, map_smul, LinearIsometryEquiv.symm_apply_apply,
        smul_smul, inv_mul_cancel₀ hr₀.ne', one_smul]
    right_inv := fun y ↦ Subtype.ext <| by
      have hy : y.1 ∈ Metric.ball p (2 * ε) := by
        rw [Metric.mem_ball, dist_comm, y.2]; exact hr₂
      dsimp only [toFun, invFun]
      rw [map_smul, LinearIsometryEquiv.apply_symm_apply, smul_smul, mul_inv_cancel₀ hr₀.ne',
        one_smul,
        riemannianExp_riemannianLog (mem_image_riemannianExp_ball_of_mem_ball hU hy)] }) ?_
  exact (hcont_exp.comp (continuous_const.smul
    (e.continuous.comp continuous_subtype_val))).subtype_mk _

/-- **Critical-point-free distance flow to twisted sphere**: if a compact boundaryless `C^∞`
Riemannian `n`-manifold `(M, g)` admits two distinct points `p ≠ q` such that at every
`x ∉ {p, q}` any pair of unit-speed minimizing geodesics from `x` to `p` and from `x` to `q`
make a strictly obtuse angle (`⟪σ'(0), γ'(0)⟫ < 0`), then `M` is homeomorphic to `Sⁿ`. -/
theorem nonempty_homeomorph_sphere_of_forall_inner_curveVelocity_neg
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [CompactSpace M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    [IsRiemannianManifold I M]
    {p q : M} (hpq : p ≠ q)
    (hangle : ∀ x : M, x ≠ p → x ≠ q →
      ∀ (σ γ : ℝ → M),
        (σ 0 = x ∧ σ (dist x p) = p ∧ IsGeodesicCurveOn I σ (Icc 0 (dist x p)) ∧
          ∀ t ∈ Icc 0 (dist x p), ‖curveVelocityWithin I σ (Icc 0 (dist x p)) t‖ = 1) →
        (γ 0 = x ∧ γ (dist x q) = q ∧ IsGeodesicCurveOn I γ (Icc 0 (dist x q)) ∧
          ∀ t ∈ Icc 0 (dist x q), ‖curveVelocityWithin I γ (Icc 0 (dist x q)) t‖ = 1) →
        ⟪curveVelocityWithin I σ (Icc 0 (dist x p)) 0,
          curveVelocityWithin I γ (Icc 0 (dist x q)) 0⟫_ℝ < 0) :
    Nonempty (M ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin (Module.finrank ℝ E + 1))) 1) := by
  have hn : 1 ≤ Module.finrank ℝ E := exists_finrank_pos_of_ne (I := I) hpq
  let n : ℕ := Module.finrank ℝ E
  obtain ⟨rp, hrp, hUp_r⟩ := exists_isNormalDomain_ball (I := I) (M := M) p
  obtain ⟨rq, hrq, hUq_r⟩ := exists_isNormalDomain_ball (I := I) (M := M) q
  let ε : ℝ := min (min (rp / 2) (rq / 2)) (dist p q / 5)
  have hε : 0 < ε := lt_min (lt_min (half_pos hrp) (half_pos hrq))
    (div_pos (dist_pos.mpr hpq) (by norm_num))
  have h4ε : 4 * ε < dist p q := by
    have hle : ε ≤ dist p q / 5 := min_le_right _ _
    linarith [dist_pos.mpr hpq]
  have hUp : IsNormalDomain I M p (Metric.ball 0 (2 * ε)) := hUp_r.ball (Metric.ball_subset_ball
    (by linarith [min_le_left (min (rp / 2) (rq / 2)) (dist p q / 5),
      min_le_left (rp / 2) (rq / 2)])) (by linarith)
  have hUq : IsNormalDomain I M q (Metric.ball 0 (2 * ε)) := hUq_r.ball (Metric.ball_subset_ball
    (by linarith [min_le_left (min (rp / 2) (rq / 2)) (dist p q / 5),
      min_le_right (rp / 2) (rq / 2)])) (by linarith)
  obtain ⟨Y, hY, hYp, hYq, hY_neg⟩ := exists_obtuse_vectorField hangle hε h4ε hUp hUq
  have hY1 : ContMDiff I I.tangent 1 (fun x ↦ (⟨x, Y x⟩ : TangentBundle I M)) := hY.of_le (by simp)
  have hcomp := isCompleteVectorField_of_compactSpace hY1
  let Φ := globalFlow Y hY1 hcomp
  let r₀ : ℝ := ε / 3
  have hr₀ : 0 < r₀ := by dsimp only [r₀]; positivity
  have hr₀_2 : r₀ < 2 * ε := by dsimp only [r₀]; linarith
  let K : Set M := {y | r₀ ≤ dist p y ∧ r₀ ≤ dist q y}
  obtain ⟨τp, τq, hτp_cont, hτq_cont, hτ_ord, hτ_bd, hτ_flow, hτ_p0, hτ_q0⟩ :=
    exists_hitting_times hY hε h4ε hUp hUq hYp hYq hY_neg
  let ep : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] TangentSpace I p :=
    (stdOrthonormalBasis ℝ (TangentSpace I p)).repr.symm
  let eq_ : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] TangentSpace I q :=
    (stdOrthonormalBasis ℝ (TangentSpace I q)).repr.symm
  let hp_bd := normalSphereHomeomorph p hr₀ hr₀_2 hUp ep
  let hq_bd := normalSphereHomeomorph q hr₀ hr₀_2 hUq eq_
  have hp_K : ∀ {y : M}, dist p y = r₀ → y ∈ K := fun {y} hy ↦ ⟨hy.ge, by
    have htr := dist_triangle p y q; rw [dist_comm y q] at htr; dsimp only [r₀] at *; linarith⟩
  have hq_K : ∀ {y : M}, dist q y = r₀ → y ∈ K := fun {y} hy ↦ ⟨by
    have htr := dist_triangle p y q; rw [dist_comm y q] at htr; dsimp only [r₀] at *; linarith,
    hy.ge⟩
  have hSp_comp : CompactSpace {y : M // dist p y = r₀} :=
    isCompact_iff_compactSpace.mp (isClosed_eq (continuous_const.dist continuous_id)
      continuous_const).isCompact
  let flowBdHomeo : {y : M // dist p y = r₀} ≃ₜ {z : M // dist q z = r₀} :=
    Continuous.homeoOfEquivCompactToT2 (f := {
      toFun := fun y ↦ ⟨Φ (τq y.1) y.1, (hτ_bd y.1 (hp_K y.2)).2⟩
      invFun := fun z ↦ ⟨Φ (τp z.1) z.1, (hτ_bd z.1 (hq_K z.2)).1⟩
      left_inv := fun y ↦ Subtype.ext <| by
        have hyK := hp_K y.2
        have hfl := hτ_flow y.1 hyK (τq y.1) ⟨(hτ_ord y.1 hyK).1.trans (hτ_ord y.1 hyK).2.1, le_rfl⟩
        change Φ (τp (Φ (τq y.1) y.1)) (Φ (τq y.1) y.1) = y.1
        rw [hfl.2.1, hτ_p0 y.1 hyK y.2, zero_sub, ← Flow.map_add, neg_add_cancel,
          Flow.map_zero_apply]
      right_inv := fun z ↦ Subtype.ext <| by
        have hzK := hq_K z.2
        have hfl := hτ_flow z.1 hzK (τp z.1) ⟨le_rfl, (hτ_ord z.1 hzK).1.trans (hτ_ord z.1 hzK).2.1⟩
        change Φ (τq (Φ (τp z.1) z.1)) (Φ (τp z.1) z.1) = z.1
        rw [hfl.2.2, hτ_q0 z.1 hzK z.2, zero_sub, ← Flow.map_add, neg_add_cancel,
          Flow.map_zero_apply] })
      ((Φ.continuous (hτq_cont.comp_continuous continuous_subtype_val fun y ↦ hp_K y.2)
        continuous_subtype_val).subtype_mk _)
  let ψ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ≃ₜ
      Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 :=
    hp_bd.trans (flowBdHomeo.trans hq_bd.symm)
  let u₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 :=
    ⟨WithLp.toLp 2 (fun i : Fin n ↦ if i = ⟨0, hn⟩ then (1 : ℝ) else 0), by
      rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq]
      simp [Finset.sum_ite_eq']⟩
  let radProj (v : EuclideanSpace ℝ (Fin n)) :
      Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 :=
    if hv : v = 0 then u₀ else
      ⟨‖v‖⁻¹ • v, by
        rw [mem_sphere_zero_iff_norm, norm_smul,
          Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg v)),
          inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]⟩
  have hrad_ne {v : EuclideanSpace ℝ (Fin n)} (hv : v ≠ 0) : (radProj v).1 = ‖v‖⁻¹ • v := by
    simp [radProj, hv]
  have hcont_exp_p : Continuous (riemannianExp I M p) :=
    (contMDiffOn_univ.mp (by
      simpa only [expDomain_eq_univ_of_compactSpace] using
        contMDiffOn_riemannianExp (I := I) (M := M) p)).continuous
  have hcont_exp_q : Continuous (riemannianExp I M q) :=
    (contMDiffOn_univ.mp (by
      simpa only [expDomain_eq_univ_of_compactSpace] using
        contMDiffOn_riemannianExp (I := I) (M := M) q)).continuous
  let f_raw : Bool × Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 → M
    | (false, v) =>
      if ‖v.1‖ ≤ 1 / 2 then riemannianExp I M p ((2 * r₀) • ep v.1)
      else let y := (hp_bd (radProj v.1)).1; Φ ((2 * ‖v.1‖ - 1) * τq y) y
    | (true, w) => riemannianExp I M q (r₀ • eq_ w.1)
  have hf_cont_false :
      Continuous (fun v : Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
        f_raw (false, v)) := by
    refine continuous_if_le continuous_subtype_val.norm continuous_const ?_ ?_ ?_
    · exact (hcont_exp_p.comp (continuous_const.smul
        (ep.continuous.comp continuous_subtype_val))).continuousOn
    · have hrad_cont : ContinuousOn
          (fun v : Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 ↦ radProj v.1)
          {v | (1 / 2 : ℝ) ≤ ‖v.1‖} := by
        have hnz : ∀ v ∈ ({v : Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 |
            (1 / 2 : ℝ) ≤ ‖v.1‖} : Set _), ‖v.1‖ ≠ 0 := fun v hv ↦ by
          have h1 : (1 / 2 : ℝ) ≤ ‖v.1‖ := hv; linarith
        have hsmul : ContinuousOn
            (fun v : Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 ↦ ‖v.1‖⁻¹ • v.1)
            {v | (1 / 2 : ℝ) ≤ ‖v.1‖} :=
          (continuous_subtype_val.norm.continuousOn.inv₀ hnz).smul
            continuous_subtype_val.continuousOn
        exact continuousOn_iff_continuous_domRestrict.mpr (continuous_induced_rng.mpr
          ((hsmul.congr fun v hv ↦ hrad_ne (norm_ne_zero_iff.mp (hnz v hv))).domRestrict))
      have hy_cont : ContinuousOn
          (fun v : Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 ↦ (hp_bd (radProj v.1)).1)
          {v | (1 / 2 : ℝ) ≤ ‖v.1‖} :=
        continuous_subtype_val.comp_continuousOn (hp_bd.continuous.comp_continuousOn hrad_cont)
      have hτ_cont : ContinuousOn
          (fun v : Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
            τq (hp_bd (radProj v.1)).1) {v | (1 / 2 : ℝ) ≤ ‖v.1‖} :=
        hτq_cont.comp hy_cont fun v _ ↦ hp_K (hp_bd (radProj v.1)).2
      have htime : ContinuousOn
          (fun v : Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
            (2 * ‖v.1‖ - 1) * τq (hp_bd (radProj v.1)).1) {v | (1 / 2 : ℝ) ≤ ‖v.1‖} :=
        (((continuous_const.mul continuous_subtype_val.norm).sub
          continuous_const).continuousOn).mul hτ_cont
      exact (Φ.continuous continuous_fst continuous_snd).continuousOn.comp
        (htime.prodMk hy_cont) fun _ _ ↦ mem_univ _
    · intro v hv
      have hvn : v.1 ≠ 0 := norm_pos_iff.mp (by linarith)
      have hmul : (2 * r₀) • ep v.1 = r₀ • ep (radProj v.1).1 := by
        rw [hrad_ne hvn, hv, map_smul, smul_smul]; congr 1; ring
      dsimp only
      rw [hv, hmul, show (2 * (1 / 2 : ℝ) - 1) * τq (hp_bd (radProj v.1)).1 = 0 by ring,
        Flow.map_zero_apply]
      rfl
  have hf_cont : Continuous f_raw := by
    rw [continuous_iff_continuousAt]
    rintro ⟨b, v⟩
    have hopen : IsOpen
        ({b} ×ˢ (univ : Set (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1))) :=
      (isOpen_discrete {b}).prod isOpen_univ
    have hmem : (b, v) ∈ ({b} ×ˢ (univ : Set _)) := ⟨rfl, trivial⟩
    cases b
    · exact (hf_cont_false.comp continuous_snd).continuousAt.congr
        (Filter.eventually_of_mem (hopen.mem_nhds hmem) fun ⟨b', _⟩ hp ↦ by
          obtain rfl : b' = false := hp.1; rfl)
    · exact ((hcont_exp_q.comp (continuous_const.smul
        (eq_.continuous.comp continuous_subtype_val))).comp continuous_snd).continuousAt.congr
        (Filter.eventually_of_mem (hopen.mem_nhds hmem) fun ⟨b', _⟩ hp ↦ by
          obtain rfl : b' = true := hp.1; rfl)
  have hf_compat : ∀ (v w : Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)
      (hv : v.1 ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1),
      w.1 = (ψ ⟨v.1, hv⟩).1 → f_raw (false, v) = f_raw (true, w) := by
    intro v w hv hw
    have hv1 : ‖v.1‖ = 1 := mem_sphere_zero_iff_norm.mp hv
    have hnot : ¬ (‖v.1‖ ≤ 1 / 2) := by linarith
    have hrad : radProj v.1 = ⟨v.1, hv⟩ := Subtype.ext <| by
      rw [hrad_ne (norm_pos_iff.mp (by linarith)), hv1, inv_one, one_smul]
    have hbd_eq : (hq_bd (ψ ⟨v.1, hv⟩)).1 =
        Φ (τq (hp_bd ⟨v.1, hv⟩).1) (hp_bd ⟨v.1, hv⟩).1 := by
      dsimp only [ψ]
      rw [Homeomorph.trans_apply, Homeomorph.trans_apply, hq_bd.apply_symm_apply]; rfl
    have hw' : w.1 = (ψ ⟨v.1, hv⟩).1 := hw
    change (if ‖v.1‖ ≤ 1 / 2 then _ else _) = riemannianExp I M q (r₀ • eq_ w.1)
    rw [ite_eq_right hnot, hrad]
    dsimp only
    rw [hv1, show (2 * (1 : ℝ) - 1) * τq (hp_bd ⟨v.1, hv⟩).1 =
      τq (hp_bd ⟨v.1, hv⟩).1 by ring, ← hbd_eq, hw']
    rfl
  let f_quot : PaperLib.Topology.Manifold.TwistedSphere ψ → M := Quotient.lift f_raw <| by
    rintro ⟨b₁, x₁⟩ ⟨b₂, x₂⟩ h
    change PaperLib.Topology.Manifold.twistedSphereRel ψ (b₁, x₁) (b₂, x₂) at h
    rw [PaperLib.Topology.Manifold.twistedSphereRel_def] at h
    rcases h with h | ⟨hp, hq, hx, heq⟩ | ⟨hp, hq, hy, heq⟩
    · rw [h]
    · dsimp only at hp hq; subst hp hq; exact hf_compat x₁ x₂ hx heq
    · dsimp only at hp hq; subst hp hq; exact (hf_compat x₂ x₁ hy heq).symm
  have hf_outer : ∀ v : Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1,
      1 / 2 ≤ ‖v.1‖ →
      f_raw (false, v) =
        Φ ((2 * ‖v.1‖ - 1) * τq (hp_bd (radProj v.1)).1) (hp_bd (radProj v.1)).1 := by
    intro v hv
    change (if ‖v.1‖ ≤ 1 / 2 then _ else _) = _
    rcases eq_or_lt_of_le hv with heq | hlt
    · rw [ite_eq_left heq.symm.le]
      have hvn : v.1 ≠ 0 := norm_pos_iff.mp (by linarith)
      have hmul : (2 * r₀) • ep v.1 = r₀ • ep (radProj v.1).1 := by
        rw [hrad_ne hvn, ← heq, map_smul, smul_smul]; congr 1; ring
      rw [hmul, ← heq, show (2 * (1 / 2 : ℝ) - 1) * τq (hp_bd (radProj v.1)).1 = 0 by ring,
        Flow.map_zero_apply]; rfl
    · rw [ite_eq_right (not_le.mpr hlt)]
  have hbij : Bijective f_quot := by
    constructor
    · refine Quotient.ind fun p₁ ↦ Quotient.ind fun p₂ hq ↦ ?_
      let normRep : Bool × Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 →
          Bool × Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1
        | (false, v) =>
          if hv1 : ‖v.1‖ = 1 then
            let hv : v.1 ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 :=
              mem_sphere_zero_iff_norm.mpr hv1
            (true, ⟨(ψ ⟨v.1, hv⟩).1, sphere_subset_closedBall (ψ ⟨v.1, hv⟩).2⟩)
          else (false, v)
        | (true, w) => (true, w)
      have hrep_mk : ∀ p₀, Quotient.mk (PaperLib.Topology.Manifold.twistedSphereSetoid ψ) p₀ =
          Quotient.mk (PaperLib.Topology.Manifold.twistedSphereSetoid ψ) (normRep p₀) := by
        rintro ⟨b, v⟩; cases b
        · by_cases hv1 : ‖v.1‖ = 1
          · simp only [normRep, dite_eq_left hv1]
            exact Quotient.sound (Or.inr (Or.inl ⟨rfl, rfl, mem_sphere_zero_iff_norm.mpr hv1, rfl⟩))
          · simp only [normRep, dite_eq_right hv1]
        · rfl
      have hrep_f : ∀ p₀, f_raw (normRep p₀) = f_raw p₀ := by
        rintro ⟨b, v⟩; cases b
        · by_cases hv1 : ‖v.1‖ = 1
          · simp only [normRep, dite_eq_left hv1]
            exact (hf_compat v _ (mem_sphere_zero_iff_norm.mpr hv1) rfl).symm
          · simp only [normRep, dite_eq_right hv1]
        · rfl
      have hrep_lt : ∀ p₀, match normRep p₀ with | (false, v) => ‖v.1‖ < 1 | (true, _) => True := by
        rintro ⟨b, v⟩; cases b
        · by_cases hv1 : ‖v.1‖ = 1
          · simp only [normRep, dite_eq_left hv1]
          · simp only [normRep, dite_eq_right hv1]
            exact lt_of_le_of_ne (mem_closedBall_zero_iff.mp v.2) hv1
        · trivial
      have hnorm_p : ∀ v : Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1,
          ‖v.1‖ ≤ 1 / 2 → dist p (f_raw (false, v)) = 2 * r₀ * ‖v.1‖ := fun v hv ↦ by
        have hball : (2 * r₀) • ep v.1 ∈ Metric.ball (0 : TangentSpace I p) (2 * ε) := by
          rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg (by positivity),
            ep.norm_map]; dsimp only [r₀]; nlinarith
        change dist p (if ‖v.1‖ ≤ 1 / 2 then _ else _) = _
        rw [ite_eq_left hv, hUp.dist_riemannianExp_eq_of_mem_ball Subset.rfl hball, norm_smul,
          Real.norm_of_nonneg (by positivity), ep.norm_map]
      have hnorm_q : ∀ w : Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1,
          dist q (f_raw (true, w)) = r₀ * ‖w.1‖ := fun w ↦ by
        have hw1 : ‖w.1‖ ≤ 1 := mem_closedBall_zero_iff.mp w.2
        have hball : r₀ • eq_ w.1 ∈ Metric.ball (0 : TangentSpace I q) (2 * ε) := by
          rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg hr₀.le, eq_.norm_map]
          dsimp only [r₀]; nlinarith
        change dist q (riemannianExp I M q (r₀ • eq_ w.1)) = _
        rw [hUq.dist_riemannianExp_eq_of_mem_ball Subset.rfl hball, norm_smul,
          Real.norm_of_nonneg hr₀.le, eq_.norm_map]
      have hK_info : ∀ (v : Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1),
          1 / 2 ≤ ‖v.1‖ → ‖v.1‖ < 1 →
          let y := (hp_bd (radProj v.1)).1
          let t := (2 * ‖v.1‖ - 1) * τq y
          Φ t y ∈ K ∧ τp (Φ t y) = -t ∧ τq (Φ t y) = τq y - t ∧
            0 < τq (Φ t y) ∧ r₀ < dist q (Φ t y) := by
        intro v hv_ge hv_lt y t
        have hyK := hp_K (hp_bd (radProj v.1)).2
        have hy_p0 : τp y = 0 := hτ_p0 y hyK (hp_bd (radProj v.1)).2
        have hy_qpos : 0 < τq y := by linarith [(hτ_ord y hyK).2.2]
        have ht_lt : t < τq y := by dsimp only [t]; nlinarith
        have hfl := hτ_flow y hyK t
          ⟨le_trans (hτ_ord y hyK).1 (mul_nonneg (by linarith) hy_qpos.le), ht_lt.le⟩
        have hqpos : 0 < τq (Φ t y) := by linarith [hfl.2.2]
        have hqgt : r₀ < dist q (Φ t y) := by
          rcases lt_or_eq_of_le hfl.1.2 with hlt | heq
          · exact hlt
          · exact absurd (hτ_q0 (Φ t y) hfl.1 heq.symm) hqpos.ne'
        exact ⟨hfl.1, by rw [hfl.2.1, hy_p0, zero_sub], hfl.2.2, hqpos, hqgt⟩
      have hreg_p : ∀ v : Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1, ‖v.1‖ < 1 / 2 →
          dist p (f_raw (false, v)) < r₀ := fun v hv ↦ by rw [hnorm_p v hv.le]; nlinarith
      have hreg_q : ∀ w : Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1,
          dist q (f_raw (true, w)) ≤ r₀ ∧ 3 * r₀ < dist p (f_raw (true, w)) := fun w ↦ by
        have hqw : dist q (f_raw (true, w)) ≤ r₀ := by
          rw [hnorm_q w]; exact mul_le_of_le_one_right hr₀.le (mem_closedBall_zero_iff.mp w.2)
        have htr := dist_triangle p (f_raw (true, w)) q
        rw [dist_comm (f_raw (true, w)) q] at htr
        exact ⟨hqw, by dsimp only [r₀] at *; linarith⟩
      have hreg_K : ∀ v : Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1,
          1 / 2 ≤ ‖v.1‖ → ‖v.1‖ < 1 →
          r₀ ≤ dist p (f_raw (false, v)) ∧ r₀ < dist q (f_raw (false, v)) := fun v hv1 hv2 ↦ by
        have hi := hK_info v hv1 hv2
        rw [hf_outer v hv1]
        exact ⟨hi.1.1, hi.2.2.2.2⟩
      have hfeq : f_raw (normRep p₁) = f_raw (normRep p₂) := by
        rw [hrep_f, hrep_f]; exact hq
      change Quotient.mk (PaperLib.Topology.Manifold.twistedSphereSetoid ψ) p₁ =
        Quotient.mk (PaperLib.Topology.Manifold.twistedSphereSetoid ψ) p₂
      rw [hrep_mk p₁, hrep_mk p₂]
      have hlt₁ := hrep_lt p₁
      have hlt₂ := hrep_lt p₂
      rcases hq₁ : normRep p₁ with ⟨b₁, x₁⟩
      rcases hq₂ : normRep p₂ with ⟨b₂, x₂⟩
      rw [hq₁] at hlt₁ hfeq; rw [hq₂] at hlt₂ hfeq
      cases b₁ <;> cases b₂
      · dsimp only at hlt₁ hlt₂
        by_cases h1 : ‖x₁.1‖ < 1 / 2 <;> by_cases h2 : ‖x₂.1‖ < 1 / 2
        · have hb₁ : (2 * r₀) • ep x₁.1 ∈ Metric.ball (0 : TangentSpace I p) (2 * ε) := by
            rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg (by positivity),
              ep.norm_map]; dsimp only [r₀]; nlinarith
          have hb₂ : (2 * r₀) • ep x₂.1 ∈ Metric.ball (0 : TangentSpace I p) (2 * ε) := by
            rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg (by positivity),
              ep.norm_map]; dsimp only [r₀]; nlinarith
          change (if ‖x₁.1‖ ≤ 1 / 2 then _ else _) = (if ‖x₂.1‖ ≤ 1 / 2 then _ else _) at hfeq
          rw [ite_eq_left h1.le, ite_eq_left h2.le] at hfeq
          have hlog := congrArg (riemannianLog I M p (Metric.ball 0 (2 * ε))) hfeq
          rw [hUp.riemannianLog_riemannianExp hb₁, hUp.riemannianLog_riemannianExp hb₂] at hlog
          have hsm : ep x₁.1 = ep x₂.1 := smul_right_injective _ (by positivity : (2 * r₀) ≠ 0) hlog
          have hx : x₁ = x₂ := Subtype.ext (ep.injective hsm)
          rw [hx]
        · exact absurd hfeq (fun heq ↦ by
            have := hreg_p x₁ h1; have := (hreg_K x₂ (not_lt.mp h2) hlt₂).1; linarith [heq ▸ this])
        · exact absurd hfeq (fun heq ↦ by
            have := (hreg_K x₁ (not_lt.mp h1) hlt₁).1; have := hreg_p x₂ h2; linarith [heq ▸ this])
        · push Not at h1 h2
          rw [hf_outer x₁ h1, hf_outer x₂ h2] at hfeq
          have hi₁ := hK_info x₁ h1 hlt₁
          have hi₂ := hK_info x₂ h2 hlt₂
          have ht_eq : (2 * ‖x₁.1‖ - 1) * τq (hp_bd (radProj x₁.1)).1 =
              (2 * ‖x₂.1‖ - 1) * τq (hp_bd (radProj x₂.1)).1 := by
            have htp := congrArg τp hfeq
            rw [hi₁.2.1, hi₂.2.1] at htp
            linarith
          have hy_eq : (hp_bd (radProj x₁.1)).1 = (hp_bd (radProj x₂.1)).1 := by
            have := congrArg (Φ (-((2 * ‖x₁.1‖ - 1) * τq (hp_bd (radProj x₁.1)).1))) hfeq
            rw [← Flow.map_add, neg_add_cancel, Flow.map_zero_apply] at this
            rw [ht_eq, ← Flow.map_add, neg_add_cancel, Flow.map_zero_apply] at this
            exact this
          have hrad_eq : radProj x₁.1 = radProj x₂.1 := hp_bd.injective (Subtype.ext hy_eq)
          have hqpos₁ : 0 < τq (hp_bd (radProj x₁.1)).1 := by
            have hyK := hp_K (hp_bd (radProj x₁.1)).2
            have hp0 := hτ_p0 _ hyK (hp_bd (radProj x₁.1)).2
            linarith [(hτ_ord _ hyK).2.2]
          have hqpos₂ : 0 < τq (hp_bd (radProj x₂.1)).1 := hy_eq ▸ hqpos₁
          have hnorm_eq : ‖x₁.1‖ = ‖x₂.1‖ := by
            rw [hy_eq] at ht_eq
            have hmul := mul_right_cancel₀ hqpos₂.ne' ht_eq
            linarith
          have hx₁_ne : x₁.1 ≠ 0 := norm_pos_iff.mp (by linarith)
          have hx₂_ne : x₂.1 ≠ 0 := norm_pos_iff.mp (by linarith)
          have hx : x₁ = x₂ := Subtype.ext <| by
            have h1' : x₁.1 = ‖x₁.1‖ • (radProj x₁.1).1 := by
              rw [hrad_ne hx₁_ne, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hx₁_ne),
                one_smul]
            have h2' : x₂.1 = ‖x₂.1‖ • (radProj x₂.1).1 := by
              rw [hrad_ne hx₂_ne, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hx₂_ne),
                one_smul]
            rw [h1', h2', hnorm_eq, hrad_eq]
          rw [hx]
      · dsimp only at hlt₁
        exfalso
        by_cases h1 : ‖x₁.1‖ < 1 / 2
        · have := hreg_p x₁ h1; have := (hreg_q x₂).2; linarith [hfeq ▸ this]
        · have := (hreg_K x₁ (not_lt.mp h1) hlt₁).2; have := (hreg_q x₂).1; linarith [hfeq ▸ this]
      · dsimp only at hlt₂
        exfalso
        by_cases h2 : ‖x₂.1‖ < 1 / 2
        · have := hreg_p x₂ h2; have := (hreg_q x₁).2; linarith [hfeq ▸ this]
        · have := (hreg_K x₂ (not_lt.mp h2) hlt₂).2; have := (hreg_q x₁).1; linarith [hfeq ▸ this]
      · have hb₁ : r₀ • eq_ x₁.1 ∈ Metric.ball (0 : TangentSpace I q) (2 * ε) := by
          rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg hr₀.le, eq_.norm_map]
          have := mem_closedBall_zero_iff.mp x₁.2; dsimp only [r₀]; nlinarith
        have hb₂ : r₀ • eq_ x₂.1 ∈ Metric.ball (0 : TangentSpace I q) (2 * ε) := by
          rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg hr₀.le, eq_.norm_map]
          have := mem_closedBall_zero_iff.mp x₂.2; dsimp only [r₀]; nlinarith
        change riemannianExp I M q (r₀ • eq_ x₁.1) = riemannianExp I M q (r₀ • eq_ x₂.1) at hfeq
        have hlog := congrArg (riemannianLog I M q (Metric.ball 0 (2 * ε))) hfeq
        rw [hUq.riemannianLog_riemannianExp hb₁, hUq.riemannianLog_riemannianExp hb₂] at hlog
        have hsm : eq_ x₁.1 = eq_ x₂.1 := smul_right_injective _ hr₀.ne' hlog
        rw [Subtype.ext (eq_.injective hsm)]
    · intro x
      by_cases hpx : dist p x ≤ r₀
      · have hx_ball : x ∈ Metric.ball p (2 * ε) := by
          rw [Metric.mem_ball, dist_comm]; exact hpx.trans_lt hr₀_2
        let w := riemannianLog I M p (Metric.ball 0 (2 * ε)) x
        let v := (2 * r₀)⁻¹ • ep.symm w
        have hv_norm : ‖v‖ = (2 * r₀)⁻¹ * dist p x := by
          dsimp only [v]
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (by positivity)), ep.symm.norm_map,
            norm_riemannianLog_eq_dist hUp hx_ball]
        have hv_half : ‖v‖ ≤ 1 / 2 := by
          rw [hv_norm, inv_mul_eq_div, div_le_div_iff₀ (by positivity) (by norm_num)]
          linarith
        refine ⟨Quotient.mk (PaperLib.Topology.Manifold.twistedSphereSetoid ψ)
          (false, ⟨v, mem_closedBall_zero_iff.mpr (by linarith)⟩), ?_⟩
        change f_raw (false, ⟨v, mem_closedBall_zero_iff.mpr (by linarith)⟩) = x
        change (if ‖v‖ ≤ 1 / 2 then riemannianExp I M p ((2 * r₀) • ep v) else _) = x
        rw [ite_eq_left hv_half]; dsimp only [v]
        rw [map_smul, LinearIsometryEquiv.apply_symm_apply, smul_smul,
          mul_inv_cancel₀ (by positivity), one_smul,
          riemannianExp_riemannianLog (mem_image_riemannianExp_ball_of_mem_ball hUp hx_ball)]
      · by_cases hqx : dist q x ≤ r₀
        · have hx_ball : x ∈ Metric.ball q (2 * ε) := by
            rw [Metric.mem_ball, dist_comm]; exact hqx.trans_lt hr₀_2
          let w := riemannianLog I M q (Metric.ball 0 (2 * ε)) x
          let v := r₀⁻¹ • eq_.symm w
          have hv_norm : ‖v‖ ≤ 1 := by
            dsimp only [v]
            rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr₀.le), eq_.symm.norm_map,
              norm_riemannianLog_eq_dist hUq hx_ball, inv_mul_le_one₀ hr₀]
            exact hqx
          refine ⟨Quotient.mk (PaperLib.Topology.Manifold.twistedSphereSetoid ψ)
            (true, ⟨v, mem_closedBall_zero_iff.mpr hv_norm⟩), ?_⟩
          change f_raw (true, ⟨v, mem_closedBall_zero_iff.mpr hv_norm⟩) = x
          change riemannianExp I M q (r₀ • eq_ v) = x
          dsimp only [v]
          rw [map_smul, LinearIsometryEquiv.apply_symm_apply, smul_smul,
            mul_inv_cancel₀ hr₀.ne', one_smul,
            riemannianExp_riemannianLog (mem_image_riemannianExp_ball_of_mem_ball hUq hx_ball)]
        · push Not at hpx hqx
          have hxK : x ∈ K := ⟨hpx.le, hqx.le⟩
          let y := Φ (τp x) x
          have hy_bd : dist p y = r₀ := (hτ_bd x hxK).1
          have hyK : y ∈ K := hp_K hy_bd
          have hfl := hτ_flow x hxK (τp x) ⟨le_rfl, (hτ_ord x hxK).1.trans (hτ_ord x hxK).2.1⟩
          have hy_q : τq y = τq x - τp x := hfl.2.2
          have hy_qpos : 0 < τq y := by linarith [(hτ_ord x hxK).2.2]
          let s : ℝ := (-τp x) / τq y
          have hs0 : 0 ≤ s := div_nonneg (neg_nonneg.mpr (hτ_ord x hxK).1) hy_qpos.le
          have hs1 : s ≤ 1 := div_le_one_of_le₀ (by linarith [(hτ_ord x hxK).2.1]) hy_qpos.le
          let r : ℝ := (1 + s) / 2
          have hr_gt : 1 / 2 < r := by
            have hτp_neg : τp x < 0 := lt_of_le_of_ne (hτ_ord x hxK).1 fun h ↦ by
              have := (hτ_bd x hxK).1; rw [h, Flow.map_zero_apply] at this
              dsimp only [r₀] at hpx; linarith
            have hs_pos : 0 < s := div_pos (neg_pos.mpr hτp_neg) hy_qpos
            dsimp only [r]; linarith
          let u := hp_bd.symm ⟨y, hy_bd⟩
          let v : EuclideanSpace ℝ (Fin n) := r • u.1
          have hv_norm : ‖v‖ = r := by
            rw [norm_smul, Real.norm_of_nonneg (by linarith),
              mem_sphere_zero_iff_norm.mp u.2, mul_one]
          have hv_not : ¬ (‖v‖ ≤ 1 / 2) := by linarith
          have hrad_v : radProj v = u := Subtype.ext <| by
            rw [hrad_ne (norm_pos_iff.mp (by linarith)), hv_norm, smul_smul,
              inv_mul_cancel₀ (by linarith), one_smul]
          refine ⟨Quotient.mk (PaperLib.Topology.Manifold.twistedSphereSetoid ψ)
            (false, ⟨v, mem_closedBall_zero_iff.mpr (by
              rw [hv_norm]; dsimp only [r]; linarith [hs1])⟩), ?_⟩
          change f_raw (false, ⟨v, mem_closedBall_zero_iff.mpr (by
            rw [hv_norm]; dsimp only [r]; linarith [hs1])⟩) = x
          change (if ‖v‖ ≤ 1 / 2 then _ else _) = x
          rw [ite_eq_right hv_not, hrad_v]
          have hy_eq : (hp_bd u).1 = y := congrArg Subtype.val (hp_bd.apply_symm_apply ⟨y, hy_bd⟩)
          dsimp only
          rw [hy_eq, hv_norm, show (2 * r - 1) * τq y = -τp x by
            dsimp only [r, s]; field_simp [hy_qpos.ne']; ring]
          change Φ (-τp x) (Φ (τp x) x) = x
          rw [← Flow.map_add, neg_add_cancel, Flow.map_zero_apply]
  have hhomeo : PaperLib.Topology.Manifold.TwistedSphere ψ ≃ₜ M :=
    Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f_quot hbij)
      (hf_cont.quotient_lift _)
  exact ⟨hhomeo.symm.trans (PaperLib.Topology.Manifold.twistedSphereHomeomorphSphere ψ)⟩

private theorem mvfderiv_coe_curveVelocity_sphere_eq {n : ℕ}
    (x y : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)
    (σ : ℝ → Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)
    (L : ℝ) (hL_pos : 0 < L) (hL_lt : L < Real.pi)
    (hσ0 : σ 0 = x) (hσL : σ L = y)
    (hσ_geod : IsGeodesicCurveOn (𝓡 n) σ (Icc 0 L))
    (hσ_vel : ‖curveVelocityWithin (𝓡 n) σ (Icc 0 L) 0‖ = 1) :
    0 < Real.sin L ∧
      mvfderiv (𝓡 n) ((↑) : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 →
          EuclideanSpace ℝ (Fin (n + 1))) x
          (curveVelocityWithin (𝓡 n) σ (Icc 0 L) 0) =
        (Real.sin L)⁻¹ •
          ((y : EuclideanSpace ℝ (Fin (n + 1))) -
            ⟪(y : EuclideanSpace ℝ (Fin (n + 1))),
              (x : EuclideanSpace ℝ (Fin (n + 1)))⟫_ℝ •
              (x : EuclideanSpace ℝ (Fin (n + 1)))) := by
  rcases hσ0 with rfl
  let E := EuclideanSpace ℝ (Fin (n + 1))
  let S := Metric.sphere (0 : E) 1
  have : Fact (finrank ℝ E = n + 1) := ⟨finrank_euclideanSpace_fin⟩
  have hsinL : 0 < Real.sin L := Real.sin_pos_of_pos_of_lt_pi hL_pos hL_lt
  let v := curveVelocityWithin (𝓡 n) σ (Icc 0 L) 0
  have hfrom : IsGeodesicCurveOnFrom (𝓡 n) σ (Icc 0 L) (σ 0) v :=
    ⟨hσ_geod, ⟨le_rfl, hL_pos.le⟩, rfl⟩
  have hdom : geodesicInterval (𝓡 n) S (σ 0) v = univ := by
    rw [geodesicInterval_eq_preimage_expDomain, expDomain_eq_univ_of_compactSpace, preimage_univ]
  have hmax : maximalGeodesic (𝓡 n) S (σ 0) v L = y :=
    (hfrom.eqOn_maximalGeodesic_of_subset isPreconnected_Icc (hdom ▸ subset_univ _)
      ⟨hL_pos.le, le_rfl⟩).trans hσL
  have hexp : riemannianExp (𝓡 n) S (σ 0) (L • v) = y := by rw [riemannianExp_smul]; exact hmax
  have hcoe := congrArg (Subtype.val : S → E) hexp
  change (riemannianExp (𝓡 n) (Metric.sphere (0 : E) 1) (σ 0) (L • v) : E) = (y : E) at hcoe
  rw [coe_riemannianExp_sphere] at hcoe
  have hnorm : ‖L • v‖ = L := by
    rw [norm_smul, Real.norm_of_nonneg hL_pos.le, hσ_vel, mul_one]
  rw [hnorm, map_smul, smul_smul, div_mul_cancel₀ _ hL_pos.ne'] at hcoe
  have hin := congrArg (inner ℝ (σ 0 : E)) hcoe
  rw [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
    mem_sphere_zero_iff_norm.mp (σ 0).2, one_pow, mul_one, real_inner_smul_right,
    inner_coe_mvfderiv_subtypeVal_sphere, mul_zero, add_zero, real_inner_comm] at hin
  have hsmul : Real.sin L • mvfderiv (𝓡 n) ((↑) : S → E) (σ 0) v =
      (y : E) - ⟪(y : E), (σ 0 : E)⟫_ℝ • (σ 0 : E) := by
    rw [hin] at hcoe; exact eq_sub_of_add_eq' hcoe
  refine ⟨hsinL, ?_⟩
  rw [← hsmul, smul_smul, inv_mul_cancel₀ hsinL.ne', one_smul]

private theorem sphere_dist_lt_pi {n : ℕ}
    [Fact (finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = n + 1)]
    [ConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)]
    (x y : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)
    (hxy : x ≠ y) (hxny : x ≠ -y) :
    let E := EuclideanSpace ℝ (Fin (n + 1))
    let ms := TauCeti.MetricSpace.ofRiemannianMetric (𝓡 n) (Metric.sphere (0 : E) 1)
    0 < @dist _ ms.toDist x y ∧ @dist _ ms.toDist x y < Real.pi ∧
      (y : E) - ⟪(y : E), (x : E)⟫_ℝ • (x : E) ≠ 0 := by
  intro E ms
  let c : ℝ := ⟪(y : E), (x : E)⟫_ℝ
  have hsub_sq : ‖(y : E) - c • (x : E)‖ ^ 2 = 1 - c ^ 2 := by
    rw [norm_sub_sq_real, mem_sphere_zero_iff_norm.mp y.2, norm_smul,
      mem_sphere_zero_iff_norm.mp x.2, Real.norm_eq_abs, mul_one,
      real_inner_smul_right]
    dsimp only [c]; rw [sq_abs]; ring
  have hsub_ne : (y : E) - c • (x : E) ≠ 0 := by
    intro h0
    have hyx : (y : E) = c • (x : E) := sub_eq_zero.mp h0
    have hnorm := congrArg norm hyx
    rw [mem_sphere_zero_iff_norm.mp y.2, norm_smul, mem_sphere_zero_iff_norm.mp x.2,
      Real.norm_eq_abs, mul_one] at hnorm
    rcases abs_eq zero_le_one |>.mp hnorm.symm with hc1 | hcn1
    · exact hxy (Subtype.ext (by rw [hyx, hc1, one_smul]))
    · exact hxny (Subtype.ext (show (x : E) = -(y : E) by rw [hyx, hcn1, neg_one_smul, neg_neg]))
  have hc_sq : c ^ 2 < 1 := by
    have hpos : 0 < ‖(y : E) - c • (x : E)‖ ^ 2 := pow_pos (norm_pos_iff.mpr hsub_ne) 2
    linarith [hsub_sq]
  have hc_abs : |c| < 1 := abs_lt.mpr ⟨by nlinarith, by nlinarith⟩
  obtain ⟨hnc1, hc1⟩ := abs_lt.mp hc_abs
  let θ : ℝ := Real.arccos c
  have hθ_pos : 0 < θ := Real.arccos_pos.mpr hc1
  have hθ_lt : θ < Real.pi := Real.arccos_lt_pi.mpr hnc1
  have hsinθ : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ_pos hθ_lt
  have hsinθ_sq : Real.sin θ = Real.sqrt (1 - c ^ 2) := Real.sin_arccos c
  let q₀ : Metric.sphere (0 : E) 1 := ⟨(Real.sin θ)⁻¹ • ((y : E) - c • (x : E)), by
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hsinθ.le),
      ← Real.sqrt_sq (norm_nonneg _), hsub_sq, ← hsinθ_sq, inv_mul_cancel₀ hsinθ.ne']⟩
  have hxq₀ : inner ℝ (x : E) (q₀ : E) = 0 := by
    dsimp only [q₀]
    rw [real_inner_smul_right, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
      mem_sphere_zero_iff_norm.mp x.2, one_pow, mul_one, real_inner_comm]
    dsimp only [c]; ring
  have hgc_end : TauCeti.sphereGreatCircle x q₀ hxq₀ θ = y := Subtype.ext <| by
    rw [TauCeti.coe_sphereGreatCircle x q₀ hxq₀ θ]
    dsimp only [q₀, θ]
    rw [Real.cos_arccos hnc1.le hc1.le, smul_smul, mul_inv_cancel₀ hsinθ.ne', one_smul]
    dsimp only [c]; abel
  let hrm : @IsRiemannianManifold (EuclideanSpace ℝ (Fin n)) _ _ (EuclideanSpace ℝ (Fin n)) _
      (𝓡 n) (Metric.sphere (0 : E) 1) _ ms.toPseudoEMetricSpace _ _ :=
    @IsRiemannianManifold.mk _ _ _ _ _ (𝓡 n) _ _ ms.toPseudoEMetricSpace _ _ (fun _ _ ↦ rfl)
  have hL_pos : 0 < @dist _ ms.toDist x y := (@dist_pos _ ms x y).mpr hxy
  have hgc_c1 : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡 n) 1 (TauCeti.sphereGreatCircle x q₀ hxq₀) (Icc 0 θ) :=
    ((TauCeti.contMDiff_sphereGreatCircle (n := n) x q₀ hxq₀).of_le (by simp)).contMDiffOn
  have hlen : Manifold.pathELength (𝓡 n) (TauCeti.sphereGreatCircle x q₀ hxq₀) 0 θ =
      ENNReal.ofReal θ := by
    rw [hgc_c1.pathELength_eq_ofReal_integral_norm_curveVelocityWithin Subset.rfl]
    have hnorm1 : ∀ t ∈ Icc 0 θ,
        ‖curveVelocityWithin (𝓡 n) (TauCeti.sphereGreatCircle x q₀ hxq₀) (Icc 0 θ) t‖ = 1 :=
      fun t ht ↦ by
        rw [curveVelocityWithin_subset (subset_univ _) (uniqueDiffOn_Icc hθ_pos t ht)
          ((TauCeti.contMDiff_sphereGreatCircle (n := n) x q₀ hxq₀).mdifferentiable
            (by simp) t).mdifferentiableWithinAt,
          curveVelocityWithin_univ, TauCeti.norm_curveVelocity_sphereGreatCircle]
    have hint :
        (∫ t in (0 : ℝ)..θ,
          ‖curveVelocityWithin (𝓡 n) (TauCeti.sphereGreatCircle x q₀ hxq₀) (Icc 0 θ) t‖) = θ := by
      rw [intervalIntegral.integral_congr (g := fun _ ↦ (1 : ℝ)) fun t ht ↦ by
        rw [uIcc_of_le hθ_pos.le] at ht; exact hnorm1 t ht,
        intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one]
    rw [hint]
  have hdist_le : @dist _ ms.toDist x y ≤ θ := by
    have h := @IsRiemannianManifold.dist_le_toReal_pathELength _ _ _ _ _ (𝓡 n) _
      ms.toPseudoMetricSpace _ _ hrm (TauCeti.sphereGreatCircle x q₀ hxq₀) 0 θ x y hgc_c1
      (TauCeti.sphereGreatCircle_zero x q₀ hxq₀) hgc_end hθ_pos.le
      (by rw [hlen]; exact ENNReal.ofReal_ne_top)
    simpa only [hlen, ENNReal.toReal_ofReal hθ_pos.le] using h
  exact ⟨hL_pos, hdist_le.trans_lt hθ_lt, hsub_ne⟩

/-- Active (under standard Lean axioms) obtuse-angle witness on a connected round unit sphere `Sⁿ`
with its
intrinsic Riemannian metric `TauCeti.MetricSpace.ofRiemannianMetric`: for any antipodal poles `p`
and `-p`, every pair of unit-speed minimizing geodesics from `x ∉ {p, -p}` to `p` and `-p` makes
a strictly negative inner product at `x`. -/
theorem forall_inner_curveVelocity_neg_sphere {n : ℕ}
    [Fact (finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = n + 1)]
    [ConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)]
    (p x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)
    (hxp : x ≠ p) (hxnp : x ≠ -p) :
    let ms : MetricSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :=
      TauCeti.MetricSpace.ofRiemannianMetric (𝓡 n)
        (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)
    ∀ (σ γ : ℝ → Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1),
      (σ 0 = x ∧ σ (@dist _ ms.toDist x p) = p ∧
        IsGeodesicCurveOn (𝓡 n) σ (Icc 0 (@dist _ ms.toDist x p)) ∧
        ∀ t ∈ Icc 0 (@dist _ ms.toDist x p),
          ‖curveVelocityWithin (𝓡 n) σ (Icc 0 (@dist _ ms.toDist x p)) t‖ = 1) →
      (γ 0 = x ∧ γ (@dist _ ms.toDist x (-p)) = -p ∧
        IsGeodesicCurveOn (𝓡 n) γ (Icc 0 (@dist _ ms.toDist x (-p))) ∧
        ∀ t ∈ Icc 0 (@dist _ ms.toDist x (-p)),
          ‖curveVelocityWithin (𝓡 n) γ (Icc 0 (@dist _ ms.toDist x (-p))) t‖ = 1) →
      ⟪curveVelocityWithin (𝓡 n) σ (Icc 0 (@dist _ ms.toDist x p)) 0,
        curveVelocityWithin (𝓡 n) γ (Icc 0 (@dist _ ms.toDist x (-p))) 0⟫_ℝ < 0 := by
  intro ms σ γ ⟨hσ0, hσL, hσ_geod, hσ_vel⟩ ⟨hγ0, hγL, hγ_geod, hγ_vel⟩
  obtain ⟨hLp_pos, hLp_lt, hu_ne⟩ := sphere_dist_lt_pi x p hxp hxnp
  obtain ⟨hLq_pos, hLq_lt, _⟩ := sphere_dist_lt_pi x (-p) hxnp (by simpa [neg_neg] using hxp)
  obtain ⟨hsinp, hdv⟩ := mvfderiv_coe_curveVelocity_sphere_eq x p σ (@dist _ ms.toDist x p)
    hLp_pos hLp_lt hσ0 hσL hσ_geod (hσ_vel 0 ⟨le_rfl, hLp_pos.le⟩)
  obtain ⟨hsinq, hdw⟩ := mvfderiv_coe_curveVelocity_sphere_eq x (-p) γ (@dist _ ms.toDist x (-p))
    hLq_pos hLq_lt hγ0 hγL hγ_geod (hγ_vel 0 ⟨le_rfl, hLq_pos.le⟩)
  have hcast_in :
      @inner ℝ (TangentSpace (𝓡 n) (σ 0)) _
        (curveVelocityWithin (𝓡 n) σ (Icc 0 (@dist _ ms.toDist x p)) 0)
        (curveVelocityWithin (𝓡 n) γ (Icc 0 (@dist _ ms.toDist x (-p))) 0) =
      inner ℝ
        (mvfderiv (𝓡 n) ((↑) : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 →
            EuclideanSpace ℝ (Fin (n + 1))) x
          (curveVelocityWithin (𝓡 n) σ (Icc 0 (@dist _ ms.toDist x p)) 0))
        (mvfderiv (𝓡 n) ((↑) : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 →
            EuclideanSpace ℝ (Fin (n + 1))) x
          (curveVelocityWithin (𝓡 n) γ (Icc 0 (@dist _ ms.toDist x (-p))) 0)) := by
    have hcast_mvf : ∀ {a : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1}
        (ha : a = x) (u : TangentSpace (𝓡 n) a),
        mvfderiv (𝓡 n) ((↑) : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 →
            EuclideanSpace ℝ (Fin (n + 1))) a u =
          mvfderiv (𝓡 n) ((↑) : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 →
            EuclideanSpace ℝ (Fin (n + 1))) x u := by
      rintro a rfl u; rfl
    have h1 := TauCeti.inner_tangentSpace_sphere (σ 0)
      (curveVelocityWithin (𝓡 n) σ (Icc 0 (@dist _ ms.toDist x p)) 0)
      (curveVelocityWithin (𝓡 n) γ (Icc 0 (@dist _ ms.toDist x (-p))) 0)
    exact h1.trans (congrArg₂ (inner ℝ) (hcast_mvf hσ0 _) (hcast_mvf hσ0 _))
  rw [hcast_in, hdv, hdw]
  have hneg_u : ((-p : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
      EuclideanSpace ℝ (Fin (n + 1))) -
      ⟪((-p : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
          EuclideanSpace ℝ (Fin (n + 1))), (x : EuclideanSpace ℝ (Fin (n + 1)))⟫_ℝ •
        (x : EuclideanSpace ℝ (Fin (n + 1))) =
      -((p : EuclideanSpace ℝ (Fin (n + 1))) -
        ⟪(p : EuclideanSpace ℝ (Fin (n + 1))), (x : EuclideanSpace ℝ (Fin (n + 1)))⟫_ℝ •
          (x : EuclideanSpace ℝ (Fin (n + 1)))) := by
    change -(p : EuclideanSpace ℝ (Fin (n + 1))) -
      ⟪-(p : EuclideanSpace ℝ (Fin (n + 1))), (x : EuclideanSpace ℝ (Fin (n + 1)))⟫_ℝ •
        (x : EuclideanSpace ℝ (Fin (n + 1))) = _
    simp only [inner_neg_left, neg_smul, sub_neg_eq_add]; abel
  rw [hneg_u, smul_neg, inner_neg_right, real_inner_smul_left, real_inner_smul_right,
    real_inner_self_eq_norm_sq, neg_lt_zero]
  exact mul_pos (inv_pos.mpr hsinp)
    (mul_pos (inv_pos.mpr hsinq) (pow_pos (norm_pos_iff.mpr hu_ne) 2))

/-- Concrete non-vacuity witness: `S²` equipped with its intrinsic Riemannian metric satisfies all
hypotheses of `nonempty_homeomorph_sphere_of_forall_inner_curveVelocity_neg`. -/
theorem nonempty_homeomorph_sphere_witness_two :
    Nonempty ((Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ≃ₜ
      Metric.sphere (0 : EuclideanSpace ℝ (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2)) + 1))) 1) := by
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨by simp⟩
  have : ConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    TauCeti.connectedSpace_euclideanSphere (by omega : 1 < 3)
  let ms : MetricSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    TauCeti.MetricSpace.ofRiemannianMetric (𝓡 2) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
  let h_rm : @IsRiemannianManifold (EuclideanSpace ℝ (Fin 2)) _ _ (EuclideanSpace ℝ (Fin 2)) _
      (𝓡 2) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) _ ms.toPseudoEMetricSpace _ _ :=
    @IsRiemannianManifold.mk _ _ _ _ _ (𝓡 2) _ _ ms.toPseudoEMetricSpace _ _ (fun _ _ ↦ rfl)
  let p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
    ⟨WithLp.toLp 2 ![1, 0, 0], by
      rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq]
      norm_num [Fin.sum_univ_three]⟩
  have hpq : p ≠ -p := by
    intro h
    have h0 := congrArg (fun z : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦ z.1 0) h
    simp [p] at h0; norm_num at h0
  exact @nonempty_homeomorph_sphere_of_forall_inner_curveVelocity_neg
    (EuclideanSpace ℝ (Fin 2)) _ _ _ (EuclideanSpace ℝ (Fin 2)) _ (𝓡 2) _
    (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ms _ _ _ _ _ h_rm p (-p) hpq
    fun x hxp hxnp σ γ hσ hγ ↦
      forall_inner_curveVelocity_neg_sphere p x hxp hxnp σ γ hσ hγ

end MainTheorems

end TauCeti.Manifold

end
