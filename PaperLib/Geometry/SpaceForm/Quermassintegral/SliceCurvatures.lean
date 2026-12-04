module

public import PaperLib.Geometry.SpaceForm.Quermassintegral.BallCurvatures

import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Space-Form Quermassintegrals: Smoothness and Curvatures of Hyperbolic Balls and de Sitter Slices

Proofs under standard Lean axioms that geodesic balls in $\mathbb{H}^{n+1}$ and constant-height
coordinate slabs in $\overline{\mathbb{S}_+^{n,1}}$ are smooth bounded domains with constant
principal curvatures equal to $\coth r$ and $\tanh s$, respectively.

## Main declarations

* `SpaceForm.isSmoothHypDomain_geodesicBall`, `SpaceForm.hypPrincipalCurvatures_geodesicBall`.
* `SpaceForm.isSmoothDeSitterGraph_const`, `SpaceForm.isSmoothDeSitterDomain_coordSlabConst`,
  `SpaceForm.deSitterPrincipalCurvatures_coordSlabConst`.
-/

public section
open PaperLib.Geometry.Hyperboloid
noncomputable section

open Filter Function MeasureTheory Metric Module Set TauCeti
open scoped RealInnerProductSpace Topology

namespace SpaceForm

/-! ### 1. Hyperbolic Balls: Smoothness and Principal Curvatures -/

private lemma lorentzForm_lin_comb_self {n : ℕ} {a b : ℝ} {x y : DeSitterAmbient n}
    (hxx : TauCeti.lorentzForm x x = -1) (hyy : TauCeti.lorentzForm y y = 1)
    (hxy : TauCeti.lorentzForm x y = 0) :
    TauCeti.lorentzForm (a • x + b • y) (a • x + b • y) = b ^ 2 - a ^ 2 := by
  have h1 : TauCeti.lorentzForm (a • x + b • y) x = -a := by
    rw [TauCeti.lorentzForm_comm, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
      hxx, hxy]; ring
  have h2 : TauCeti.lorentzForm (a • x + b • y) y = b := by
    rw [TauCeti.lorentzForm_comm, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
      TauCeti.lorentzForm_comm y x, hxy, hyy]; ring
  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, h1, h2]; ring

/-- Every hyperbolic geodesic ball `hypGeodesicBall z r` (`r > 0`) is a smooth bounded domain in
`ℍ^{n+1}`. -/
theorem isSmoothHypDomain_geodesicBall {n : ℕ} (z : HypAmbient n) {r : ℝ} (hr : 0 < r) :
    IsSmoothHypDomain (hypGeodesicBall z r) := by
  let E := EuclideanAmbient n
  let M := ℝ × E
  have hsinh : 0 < Real.sinh r := Real.sinh_pos_iff.mpr hr
  have hcosh : 0 < Real.cosh r := Real.cosh_pos r
  have hc : (-1 : ℝ) < 0 := by norm_num
  have hchart_origin : ∀ p₀ ∈ frontier (hypGeodesicBall (HyperbolicSpace.origin : HypAmbient n) r),
      ∃ φ ν, IsHypBoundaryChart
        (hypGeodesicBall (HyperbolicSpace.origin : HypAmbient n) r) p₀ φ ν := by
    intro p₀ hp₀
    have hdp₀ : dist p₀ HyperbolicSpace.origin = r := by
      rw [hypGeodesicBall_def] at hp₀
      refine le_antisymm (mem_closedBall.mp (isClosed_closedBall.frontier_subset hp₀))
        (not_lt.mp fun hlt ↦ hp₀.2 (Metric.ball_subset_interior_closedBall hlt))
    have hp1 : (p₀.toHyperboloid : M).1 = Real.cosh r := by
      have := HyperbolicSpace.cosh_sqrt_neg_mul_dist hc p₀ HyperbolicSpace.origin
      simp only [neg_neg, Real.sqrt_one, one_mul, hdp₀, HyperbolicSpace.coe_toHyperboloid_origin,
        TauCeti.lorentzForm_apply, inner_zero_right, mul_one, zero_sub, neg_neg] at this
      exact this.symm
    have hp2n : ‖(p₀.toHyperboloid : M).2‖ = Real.sinh r := by
      refine (sq_eq_sq₀ (norm_nonneg _) hsinh.le).mp ?_
      have hsq := hyp_time_sq p₀; rw [hp1] at hsq
      linarith [hsq, Real.cosh_sq_sub_sinh_sq r]
    set u : E := (Real.sinh r)⁻¹ • (p₀.toHyperboloid : M).2
    have hu : ‖u‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hsinh.le), hp2n, inv_mul_cancel₀ hsinh.ne']
    have hdim : Module.finrank ℝ (ℝ ∙ u)ᗮ = n := by
      have h := (ℝ ∙ u).finrank_add_finrank_orthogonal
      rw [finrank_span_singleton (fun h0 ↦ by simp [h0] at hu), finrank_euclideanSpace_fin] at h
      omega
    obtain ⟨L, P, hLW, hPL, hLP, hAdj⟩ := exists_orth_frame (ℝ ∙ u)ᗮ hdim
    have hLu : ∀ v, ⟪L v, u⟫ = 0 := fun v ↦
      Submodule.mem_orthogonal_singleton_iff_inner_left.mp (hLW v)
    have hPu : P u = 0 := ext_inner_left ℝ fun v ↦ by rw [← hAdj, hLu v, inner_zero_right]
    let φ : EuclideanSpace ℝ (Fin n) → M := fun y ↦ (Real.cosh r, hemiGraph L u (Real.sinh r) y)
    let ν : EuclideanSpace ℝ (Fin n) → M :=
      fun y ↦ (Real.sinh r, (Real.cosh r / Real.sinh r) • hemiGraph L u (Real.sinh r) y)
    let U : Set (HypAmbient n) :=
      {x | r / 2 < dist x HyperbolicSpace.origin ∧ dist x HyperbolicSpace.origin < 3 * r / 2 ∧
        0 < ⟪(x.toHyperboloid : M).2, u⟫ ∧
        2 * ‖P (x.toHyperboloid : M).2‖ < Real.sinh (dist x HyperbolicSpace.origin)}
    have hcont_snd : Continuous (fun x : HypAmbient n ↦ (x.toHyperboloid : M).2) :=
      continuous_snd.comp (HyperbolicSpace.continuous_coe_toHyperboloid (n + 1) (-1))
    have hcomb : ∀ y s, Real.cosh s • φ y + Real.sinh s • ν y =
        (Real.cosh (r + s),
          (Real.sinh (r + s) / Real.sinh r) • hemiGraph L u (Real.sinh r) y) :=
      fun y s ↦ Prod.ext (by
          change Real.cosh s * Real.cosh r + Real.sinh s * Real.sinh r = Real.cosh (r + s)
          rw [Real.cosh_add]; ring)
        (by
          change Real.cosh s • hemiGraph L u (Real.sinh r) y +
              Real.sinh s • ((Real.cosh r / Real.sinh r) • hemiGraph L u (Real.sinh r) y) = _
          rw [smul_smul, ← add_smul]; congr 1; rw [Real.sinh_add]; field_simp [hsinh.ne'])
    refine ⟨φ, ν, Real.sinh r / 2, half_pos hsinh, r / 2, half_pos hr, U, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_, ?_⟩
    · have ho1 : IsOpen {x : HypAmbient n | r / 2 < dist x HyperbolicSpace.origin} :=
        isOpen_lt continuous_const (continuous_id.dist continuous_const)
      have ho2 : IsOpen {x : HypAmbient n | dist x HyperbolicSpace.origin < 3 * r / 2} :=
        isOpen_lt (continuous_id.dist continuous_const) continuous_const
      have ho3 : IsOpen {x : HypAmbient n | 0 < ⟪(x.toHyperboloid : M).2, u⟫} :=
        isOpen_lt continuous_const (hcont_snd.inner continuous_const)
      have ho4 : IsOpen {x : HypAmbient n |
          2 * ‖P (x.toHyperboloid : M).2‖ < Real.sinh (dist x HyperbolicSpace.origin)} :=
        isOpen_lt (continuous_const.mul (P.continuous.comp hcont_snd).norm)
          (Real.continuous_sinh.comp (continuous_id.dist continuous_const))
      dsimp only [U]
      exact ho1.inter (ho2.inter (ho3.inter ho4))
    · have hp2_eq : (p₀.toHyperboloid : M).2 = Real.sinh r • u := by
        dsimp only [u]; rw [smul_smul, mul_inv_cancel₀ hsinh.ne', one_smul]
      refine ⟨by linarith, by linarith, ?_, ?_⟩
      · rw [hp2_eq, real_inner_smul_left, real_inner_self_eq_norm_sq, hu, one_pow, mul_one]
        exact hsinh
      · rw [hp2_eq, map_smul, hPu, smul_zero, norm_zero, mul_zero, hdp₀]; exact hsinh
    · refine Prod.ext hp1.symm ?_
      rw [show (φ 0).2 = hemiGraph L u (Real.sinh r) 0 from rfl, hemiGraph_zero L u hsinh.le]
      dsimp only [u]; rw [smul_smul, mul_inv_cancel₀ hsinh.ne', one_smul]
    · exact contDiffOn_const.prodMk (contDiffOn_hemiGraph L u hsinh)
    · exact contDiffOn_const.prodMk
        ((contDiffOn_const (c := Real.cosh r / Real.sinh r)).smul (contDiffOn_hemiGraph L u hsinh))
    · intro y hy
      have hnh := norm_hemiGraph hu hLu hsinh.le (by have := mem_ball_zero_iff.mp hy; linarith)
      refine ⟨TauCeti.mem_hyperboloid.mpr ⟨hcosh, by
          rw [TauCeti.minkowskiNormSq_def]
          change Real.cosh r ^ 2 - ‖hemiGraph L u (Real.sinh r) y‖ ^ 2 = 1
          rw [hnh]; exact Real.cosh_sq_sub_sinh_sq r⟩, ?_, ?_, fun v ↦ ?_⟩
      · rw [TauCeti.lorentzForm_apply, real_inner_self_eq_norm_sq]
        change ‖(Real.cosh r / Real.sinh r) • hemiGraph L u (Real.sinh r) y‖ ^ 2 -
            Real.sinh r * Real.sinh r = 1
        rw [norm_smul, Real.norm_of_nonneg (div_nonneg hcosh.le hsinh.le), hnh,
          div_mul_cancel₀ _ hsinh.ne']
        linarith [Real.cosh_sq_sub_sinh_sq r]
      · rw [TauCeti.lorentzForm_apply]
        change ⟪hemiGraph L u (Real.sinh r) y,
          (Real.cosh r / Real.sinh r) • hemiGraph L u (Real.sinh r) y⟫ -
          Real.cosh r * Real.sinh r = 0
        rw [real_inner_smul_right, real_inner_self_eq_norm_sq, hnh]
        field_simp [hsinh.ne']; ring
      · have hf : fderiv ℝ φ y v = (0, fderiv ℝ (hemiGraph L u (Real.sinh r)) y v) := by
          have hd := (hasFDerivAt_const (Real.cosh r) y).prodMk
            (((contDiffOn_hemiGraph L u hsinh).contDiffAt
              (isOpen_ball.mem_nhds hy)).differentiableAt (by simp)).hasFDerivAt
          have hv := congrArg (fun F : EuclideanSpace ℝ (Fin n) →L[ℝ] M ↦ F v) hd.fderiv
          change fderiv ℝ φ y v = _ at hv
          rw [hv, ContinuousLinearMap.prod_apply, zero_apply]
        rw [hf, TauCeti.lorentzForm_apply]; change ⟪fderiv ℝ (hemiGraph L u (Real.sinh r)) y v,
          (Real.cosh r / Real.sinh r) • hemiGraph L u (Real.sinh r) y⟫ - 0 * Real.sinh r = 0
        rw [real_inner_smul_right, inner_fderiv_hemiGraph hu hLu hsinh hy v, mul_zero, zero_mul,
          sub_zero]
    · intro v w
      have hf : ∀ a, fderiv ℝ φ 0 a = (0, L a) := fun a ↦ by
        have hd := (hasFDerivAt_const (Real.cosh r) (0 : EuclideanSpace ℝ (Fin n))).prodMk
          (hasFDerivAt_hemiGraph_zero L u hsinh)
        have hv := congrArg (fun F : EuclideanSpace ℝ (Fin n) →L[ℝ] M ↦ F a) hd.fderiv
        change fderiv ℝ φ 0 a = _ at hv
        rw [hv, ContinuousLinearMap.prod_apply, zero_apply]; rfl
      rw [hf v, hf w, TauCeti.lorentzForm_apply, zero_mul, sub_zero, L.inner_map_map]
    · intro x hx
      rcases hx with ⟨h1, h2, h3, h4⟩
      set t := dist x HyperbolicSpace.origin
      have ht0 : 0 < t := by linarith
      have hsinht : 0 < Real.sinh t := Real.sinh_pos_iff.mpr ht0
      have hx1 : (x.toHyperboloid : M).1 = Real.cosh t := by
        have := HyperbolicSpace.cosh_sqrt_neg_mul_dist hc x HyperbolicSpace.origin
        simp only [neg_neg, Real.sqrt_one, one_mul, HyperbolicSpace.coe_toHyperboloid_origin,
          TauCeti.lorentzForm_apply, inner_zero_right, mul_one, zero_sub, neg_neg] at this
        exact this.symm
      have hx2n : ‖(x.toHyperboloid : M).2‖ ^ 2 = Real.sinh t ^ 2 := by
        have hsq := hyp_time_sq x; rw [hx1] at hsq
        linarith [hsq, Real.cosh_sq_sub_sinh_sq t]
      set y : EuclideanSpace ℝ (Fin n) := (Real.sinh r / Real.sinh t) • P (x.toHyperboloid : M).2
      set s : ℝ := t - r
      have hdec : (x.toHyperboloid : M).2 =
          L (P (x.toHyperboloid : M).2) + ⟪(x.toHyperboloid : M).2, u⟫ • u := by
        have hmem : (x.toHyperboloid : M).2 - ⟪(x.toHyperboloid : M).2, u⟫ • u ∈ (ℝ ∙ u)ᗮ := by
          rw [Submodule.mem_orthogonal_singleton_iff_inner_left, inner_sub_left,
            real_inner_smul_left, real_inner_self_eq_norm_sq, hu, one_pow, mul_one, sub_self]
        have hLP' := hLP _ hmem
        rw [map_sub, map_smul, hPu, smul_zero, sub_zero] at hLP'
        exact eq_add_of_sub_eq hLP'.symm
      have hxu_sq : ⟪(x.toHyperboloid : M).2, u⟫ ^ 2 =
          Real.sinh t ^ 2 - ‖P (x.toHyperboloid : M).2‖ ^ 2 := by
        have h := congrArg (fun v ↦ ‖v‖ ^ 2) hdec
        rw [hx2n, @norm_add_sq_real, inner_smul_right, hLu _, mul_zero, mul_zero, add_zero,
          L.norm_map, norm_smul, hu, mul_one, Real.norm_eq_abs, sq_abs] at h
        linarith
      have hy_ball : y ∈ Metric.ball 0 (Real.sinh r / 2) := by
        rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg (div_nonneg hsinh.le hsinht.le)]
        have := mul_lt_mul_of_pos_left
          (show ‖P (x.toHyperboloid : M).2‖ < Real.sinh t / 2 by linarith) (div_pos hsinh hsinht)
        rwa [show Real.sinh r / Real.sinh t * (Real.sinh t / 2) = Real.sinh r / 2 by
          field_simp [hsinht.ne']] at this
      have hsqrt : Real.sqrt (Real.sinh r ^ 2 - ‖y‖ ^ 2) =
          (Real.sinh r / Real.sinh t) * ⟪(x.toHyperboloid : M).2, u⟫ := by
        refine (sq_eq_sq₀ (Real.sqrt_nonneg _)
          (mul_nonneg (div_nonneg hsinh.le hsinht.le) h3.le)).mp ?_
        rw [Real.sq_sqrt (by have := mem_ball_zero_iff.mp hy_ball; nlinarith [norm_nonneg y]),
          norm_smul, Real.norm_of_nonneg (div_nonneg hsinh.le hsinht.le), mul_pow, mul_pow, hxu_sq]
        field_simp [hsinht.ne']
      refine ⟨(y, s), ⟨⟨hy_ball, by linarith, by linarith⟩, ?_⟩, ?_⟩
      · rw [hcomb y s, show r + s = t by dsimp only [s]; ring]
        refine Prod.ext hx1 ?_
        rw [hemiGraph_def, map_smul, hsqrt, smul_add, smul_smul, smul_smul,
          show Real.sinh t / Real.sinh r * (Real.sinh r / Real.sinh t) = 1 by
            field_simp [hsinh.ne', hsinht.ne'], one_smul,
          show Real.sinh t / Real.sinh r * (Real.sinh r / Real.sinh t *
            ⟪(x.toHyperboloid : M).2, u⟫) = ⟪(x.toHyperboloid : M).2, u⟫ by
            field_simp [hsinh.ne', hsinht.ne'], ← hdec]
      · rintro ⟨y', s'⟩ ⟨⟨hy', hs'1, hs'2⟩, hxeq⟩
        rw [hcomb y' s'] at hxeq
        have hts' : r + s' = t := by
          have h1' : Real.cosh t = Real.cosh (r + s') := hx1 ▸ congrArg Prod.fst hxeq
          have hle1 := Real.cosh_le_cosh.mp h1'.le
          have hle2 := Real.cosh_le_cosh.mp h1'.symm.le
          rw [abs_of_nonneg ht0.le, abs_of_nonneg (by linarith)] at hle1 hle2
          linarith
        have hy'eq : y' = y := by
          have h2' := congrArg (fun q : M ↦ P q.2) hxeq
          simp only [map_smul, hemiGraph_def, map_add, hPL, hPu, smul_zero, add_zero, hts'] at h2'
          have := congrArg ((Real.sinh r / Real.sinh t) • ·) h2'
          simp only [smul_smul, show Real.sinh r / Real.sinh t * (Real.sinh t / Real.sinh r) = 1 by
            field_simp [hsinh.ne', hsinht.ne'], one_smul] at this
          exact this.symm
        exact Prod.ext hy'eq (by linarith)
    · intro y hy s hs x hxeq
      rw [hcomb y s] at hxeq
      have hrs0 : 0 < r + s := by linarith [hs.1]
      have hsinhrs : 0 < Real.sinh (r + s) := Real.sinh_pos_iff.mpr hrs0
      have hdist : dist x HyperbolicSpace.origin = r + s := by
        have hch := HyperbolicSpace.cosh_sqrt_neg_mul_dist hc x HyperbolicSpace.origin
        simp only [neg_neg, Real.sqrt_one, one_mul, hxeq, HyperbolicSpace.coe_toHyperboloid_origin,
          TauCeti.lorentzForm_apply, inner_zero_right, mul_one, zero_sub, neg_neg] at hch
        have hle1 := Real.cosh_le_cosh.mp hch.le
        have hle2 := Real.cosh_le_cosh.mp hch.symm.le
        rw [abs_of_nonneg dist_nonneg, abs_of_nonneg hrs0.le] at hle1 hle2
        exact le_antisymm hle1 hle2
      have hyn : ‖y‖ < Real.sinh r / 2 := mem_ball_zero_iff.mp hy
      refine ⟨⟨by linarith [hs.1], by linarith [hs.2], ?_, ?_⟩, ?_⟩
      · rw [congrArg Prod.snd hxeq, real_inner_smul_left, hemiGraph_def, inner_add_left, hLu y,
          zero_add, real_inner_smul_left, real_inner_self_eq_norm_sq, hu, one_pow, mul_one]
        exact mul_pos (div_pos hsinhrs hsinh) (Real.sqrt_pos.mpr (by nlinarith [norm_nonneg y]))
      · rw [congrArg Prod.snd hxeq, map_smul, hemiGraph_def, map_add, map_smul, hPL, hPu, smul_zero,
          add_zero, norm_smul, Real.norm_of_nonneg (div_nonneg hsinhrs.le hsinh.le), hdist]
        have := mul_lt_mul_of_pos_left hyn (div_pos hsinhrs hsinh)
        rw [show Real.sinh (r + s) / Real.sinh r * (Real.sinh r / 2) = Real.sinh (r + s) / 2 by
          field_simp [hsinh.ne']] at this
        linarith
      · rw [hypGeodesicBall_def, mem_closedBall, hdist]
        exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  rw [isSmoothHypDomain_iff]
  refine ⟨by rw [hypGeodesicBall_def]; exact isCompact_closedBall z r,
    ⟨z, by
      rw [hypGeodesicBall_def]; exact Metric.ball_subset_interior_closedBall (mem_ball_self hr)⟩,
    fun p hp ↦ ?_⟩
  set p₀ : HypAmbient n := (beltramiBoostHyp z).symm p
  have hp₀ : p₀ ∈ frontier (hypGeodesicBall HyperbolicSpace.origin r) := by
    have hfr := (beltramiBoostHyp z).toHomeomorph.image_frontier
      (hypGeodesicBall HyperbolicSpace.origin r)
    rw [show (beltramiBoostHyp z).toHomeomorph '' hypGeodesicBall HyperbolicSpace.origin r =
        hypGeodesicBall z r from beltramiBoostHyp_image_geodesicBall_origin z r] at hfr
    rw [← hfr] at hp
    rcases hp with ⟨q, hq, hqp⟩
    have hqeq : q = p₀ := by
      dsimp only [p₀]; rw [← hqp]; exact ((beltramiBoostHyp z).symm_apply_apply q).symm
    exact hqeq ▸ hq
  obtain ⟨φ, ν, rc, hrc, δ, hδ, U, hUo, hp₀U, hφ0, hφd, hνd, hprop, hIso, huniq, hmem⟩ :=
    hchart_origin p₀ hp₀
  let Lz := beltramiBoost z
  refine ⟨Lz ∘ φ, Lz ∘ ν, rc, hrc, δ, hδ, beltramiBoostHyp z '' U,
    (beltramiBoostHyp z).toHomeomorph.isOpenMap _ hUo,
    ⟨p₀, hp₀U, (beltramiBoostHyp z).apply_symm_apply p⟩,
    ?_, Lz.contDiff.comp_contDiffOn hφd, Lz.contDiff.comp_contDiffOn hνd, ?_, ?_, ?_, ?_⟩
  · change Lz (φ 0) = (p.toHyperboloid : M)
    rw [hφ0, ← coe_toHyperboloid_beltramiBoostHyp, (beltramiBoostHyp z).apply_symm_apply]
  · intro y hy
    have hpy := hprop y hy
    have hf : fderiv ℝ (Lz ∘ φ) y = Lz.comp (fderiv ℝ φ y) :=
      (Lz.hasFDerivAt.comp y ((hφd.contDiffAt (isOpen_ball.mem_nhds hy)).differentiableAt
        (by simp)).hasFDerivAt).fderiv
    refine ⟨(beltramiBoost_mem_hyperboloid_iff z (φ y)).mpr hpy.1,
      by rw [comp_apply, lorentzForm_beltramiBoost, hpy.2.1],
      by rw [comp_apply, comp_apply, lorentzForm_beltramiBoost, hpy.2.2.1], fun v ↦ ?_⟩
    rw [hf, ContinuousLinearMap.comp_apply, comp_apply, lorentzForm_beltramiBoost, hpy.2.2.2 v]
  · intro v w
    have hf : fderiv ℝ (Lz ∘ φ) 0 = Lz.comp (fderiv ℝ φ 0) :=
      (Lz.hasFDerivAt.comp 0 ((hφd.contDiffAt (Metric.ball_mem_nhds 0 hrc)).differentiableAt
        (by simp)).hasFDerivAt).fderiv
    rw [hf, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      lorentzForm_beltramiBoost, hIso v w]
  · rintro x ⟨x₀, hx₀U, rfl⟩
    obtain ⟨q, ⟨hqm, hqe⟩, hqu⟩ := huniq x₀ hx₀U
    refine ⟨q, ⟨hqm, ?_⟩, fun q' ⟨hq'm, hq'e⟩ ↦ hqu q' ⟨hq'm, ?_⟩⟩
    · rw [coe_toHyperboloid_beltramiBoostHyp, hqe, map_add, map_smul, map_smul]; rfl
    · have := congrArg (beltramiBoost (hypReflect z)) hq'e
      rw [coe_toHyperboloid_beltramiBoostHyp, beltramiBoost_hypReflect_apply, map_add, map_smul,
        map_smul] at this
      dsimp only [comp_apply, Lz] at this
      simp only [beltramiBoost_hypReflect_apply] at this
      exact this
  · intro y hy s hs x hxeq
    set x₀ : HypAmbient n := (beltramiBoostHyp z).symm x
    have hx₀_eq : (x₀.toHyperboloid : M) = Real.cosh s • φ y + Real.sinh s • ν y := by
      have h1 := congrArg (beltramiBoost (hypReflect z)) hxeq
      have h2 : beltramiBoost (hypReflect z) (x.toHyperboloid : M) = (x₀.toHyperboloid : M) := by
        have := coe_toHyperboloid_beltramiBoostHyp z x₀
        rw [(beltramiBoostHyp z).apply_symm_apply] at this
        rw [this, beltramiBoost_hypReflect_apply]
      rw [h2, map_add, map_smul, map_smul] at h1
      dsimp only [comp_apply, Lz] at h1
      simp only [beltramiBoost_hypReflect_apply] at h1
      exact h1
    have hres := hmem y hy s hs x₀ hx₀_eq
    refine ⟨⟨x₀, hres.1, (beltramiBoostHyp z).apply_symm_apply x⟩, ?_⟩
    rw [← beltramiBoostHyp_image_geodesicBall_origin z r,
      show x ∈ beltramiBoostHyp z '' hypGeodesicBall HyperbolicSpace.origin r ↔
        x₀ ∈ hypGeodesicBall HyperbolicSpace.origin r by
      refine ⟨fun ⟨w, hw, hwx⟩ ↦ ?_, fun hx₀ ↦ ⟨x₀, hx₀, (beltramiBoostHyp z).apply_symm_apply x⟩⟩
      have : w = x₀ := by
        dsimp only [x₀]; rw [← hwx, (beltramiBoostHyp z).symm_apply_apply]
      exact this ▸ hw]
    exact hres.2

/-- Every principal curvature of a hyperbolic geodesic sphere of radius `r > 0` equals
`cosh r / sinh r` (`coth r`). -/
theorem hypPrincipalCurvatures_geodesicBall {n : ℕ} (z : HypAmbient n) {r : ℝ} (hr : 0 < r)
    {p : HypAmbient n} (hp : p ∈ frontier (hypGeodesicBall z r)) (i : Fin n) :
    hypPrincipalCurvatures (hypGeodesicBall z r) p i = Real.cosh r / Real.sinh r := by
  let M := ℝ × EuclideanAmbient n
  have hsinh : 0 < Real.sinh r := Real.sinh_pos_iff.mpr hr
  have hc : (-1 : ℝ) < 0 := by norm_num
  have hEx : ∃ φ ν, IsHypBoundaryChart (hypGeodesicBall z r) p φ ν :=
    (isSmoothHypDomain_geodesicBall z hr).2.2 p hp
  obtain ⟨φ, ν, hcChart, hSymm, heq_eig⟩ := hypPrincipalCurvatures_spec _ p hEx
  rw [heq_eig]
  set rc := hcChart.choose
  have hrc : 0 < rc := hcChart.choose_spec.1
  set δ := hcChart.choose_spec.2.choose
  have hδ : 0 < δ := hcChart.choose_spec.2.choose_spec.1
  have htup := hcChart.choose_spec.2.choose_spec.2.choose_spec
  have hφdiff : ContDiffOn ℝ ⊤ φ (Metric.ball 0 rc) := htup.2.2.2.1
  have hφν_prop := htup.2.2.2.2.2.1
  have hIso := htup.2.2.2.2.2.2.1
  have hmem := htup.2.2.2.2.2.2.2.2
  have hlor_iff : ∀ x : HypAmbient n,
      x ∈ hypGeodesicBall z r ↔
        -Real.cosh r ≤ TauCeti.lorentzForm (x.toHyperboloid : M) z.toHyperboloid := fun x ↦ by
    rw [hypGeodesicBall_def, mem_closedBall]
    have hch := HyperbolicSpace.cosh_sqrt_neg_mul_dist hc x z
    simp only [neg_neg, Real.sqrt_one, one_mul] at hch
    have hiff : dist x z ≤ r ↔ Real.cosh (dist x z) ≤ Real.cosh r := by
      rw [Real.cosh_le_cosh, abs_of_nonneg dist_nonneg, abs_of_nonneg hr.le]
    rw [hiff, hch]; constructor <;> intro h <;> linarith
  have hmk : ∀ y ∈ Metric.ball 0 rc, ∀ s : ℝ, ∃ x : HypAmbient n,
      (x.toHyperboloid : M) = Real.cosh s • φ y + Real.sinh s • ν y := fun y hy s ↦ by
    have hpr := hφν_prop y hy
    have hφlor : TauCeti.lorentzForm (φ y) (φ y) = -1 := by
      have hm := (TauCeti.mem_hyperboloid.mp hpr.1).2
      rw [TauCeti.minkowskiNormSq_def] at hm
      rw [TauCeti.lorentzForm_apply, real_inner_self_eq_norm_sq]; linarith
    have hv_lor : TauCeti.lorentzForm (Real.cosh s • φ y + Real.sinh s • ν y)
        (Real.cosh s • φ y + Real.sinh s • ν y) = -1 := by
      rw [lorentzForm_lin_comb_self hφlor hpr.2.1 hpr.2.2.1]
      linarith [Real.cosh_sq_sub_sinh_sq s]
    have hv_pos : 0 < (Real.cosh s • φ y + Real.sinh s • ν y).1 := by
      have hφt : 0 < (φ y).1 := (TauCeti.mem_hyperboloid.mp hpr.1).1
      have h1 : ‖(φ y).2‖ < (φ y).1 := by
        have hm := (TauCeti.mem_hyperboloid.mp hpr.1).2
        rw [TauCeti.minkowskiNormSq_def] at hm; nlinarith [norm_nonneg (φ y).2]
      have horth : (φ y).1 * (ν y).1 = ⟪(φ y).2, (ν y).2⟫ := by
        have h0 := hpr.2.2.1; rw [TauCeti.lorentzForm_apply] at h0; linarith
      have hcs : |(φ y).1 * (ν y).1| ≤ ‖(φ y).2‖ * ‖(ν y).2‖ := by
        rw [horth]; exact abs_real_inner_le_norm _ _
      have hν_lt : |(ν y).1| < (φ y).1 := by
        by_contra hge; push Not at hge
        have hν_sq : (ν y).1 ^ 2 + 1 = ‖(ν y).2‖ ^ 2 := by
          have hv1 := hpr.2.1; rw [TauCeti.lorentzForm_apply, real_inner_self_eq_norm_sq] at hv1
          linarith
        have hφ_sq : (φ y).1 ^ 2 - 1 = ‖(φ y).2‖ ^ 2 := by
          have hm := (TauCeti.mem_hyperboloid.mp hpr.1).2
          rw [TauCeti.minkowskiNormSq_def] at hm; linarith
        have hsq_le : (φ y).1 ^ 2 * (ν y).1 ^ 2 ≤ ‖(φ y).2‖ ^ 2 * ‖(ν y).2‖ ^ 2 := by
          have := pow_le_pow_left₀ (abs_nonneg _) hcs 2
          rwa [sq_abs, mul_pow, mul_pow] at this
        rw [← hφ_sq, ← hν_sq] at hsq_le
        have hge2 : (φ y).1 ^ 2 ≤ (ν y).1 ^ 2 := by
          have := pow_le_pow_left₀ hφt.le hge 2; rwa [sq_abs] at this
        nlinarith
      have hsh_lt : |Real.sinh s| < Real.cosh s := by
        nlinarith [Real.cosh_sq_sub_sinh_sq s, Real.cosh_pos s, sq_abs (Real.sinh s)]
      have hprod : |Real.sinh s * (ν y).1| < Real.cosh s * (φ y).1 := by
        rw [abs_mul]; exact mul_lt_mul'' hsh_lt hν_lt (abs_nonneg _) (abs_nonneg _)
      have hlt : -(Real.cosh s * (φ y).1) < Real.sinh s * (ν y).1 :=
        neg_lt_of_abs_lt (by simpa [abs_mul] using hprod)
      change 0 < Real.cosh s * (φ y).1 + Real.sinh s * (ν y).1
      linarith
    have hmem_h : Real.cosh s • φ y + Real.sinh s • ν y ∈
        TauCeti.hyperboloid (EuclideanSpace ℝ (Fin (n + 1))) :=
      TauCeti.mem_hyperboloid.mpr ⟨hv_pos, by
        rw [TauCeti.lorentzForm_apply, real_inner_self_eq_norm_sq] at hv_lor
        rw [TauCeti.minkowskiNormSq_def]; linarith⟩
    exact ⟨hypOfMem _ hmem_h, coe_toHyperboloid_hypOfMem hmem_h⟩
  have hbd_lor : ∀ y ∈ Metric.ball 0 rc,
      TauCeti.lorentzForm (φ y) z.toHyperboloid = -Real.cosh r := fun y hy ↦ by
    obtain ⟨x0, hx0⟩ := hmk y hy 0
    have h0in : x0 ∈ hypGeodesicBall z r :=
      ((hmem y hy 0 ⟨neg_lt_zero.mpr hδ, hδ⟩ x0 hx0).2).mpr le_rfl
    have hge : -Real.cosh r ≤ TauCeti.lorentzForm (φ y) z.toHyperboloid := by
      have := (hlor_iff x0).mp h0in
      rw [hx0, Real.cosh_zero, Real.sinh_zero, one_smul, zero_smul, add_zero] at this
      exact this
    have htend : Tendsto (fun s : ℝ ↦ Real.cosh s * TauCeti.lorentzForm (φ y) z.toHyperboloid +
        Real.sinh s * TauCeti.lorentzForm (ν y) z.toHyperboloid) (𝓝[>] 0)
        (𝓝 (TauCeti.lorentzForm (φ y) z.toHyperboloid)) := by
      have hc0 : ContinuousAt (fun s : ℝ ↦ Real.cosh s * TauCeti.lorentzForm (φ y) z.toHyperboloid +
          Real.sinh s * TauCeti.lorentzForm (ν y) z.toHyperboloid) 0 := by fun_prop
      simpa using hc0.tendsto.mono_left nhdsWithin_le_nhds
    have hev : ∀ᶠ s : ℝ in 𝓝[>] 0,
        Real.cosh s * TauCeti.lorentzForm (φ y) z.toHyperboloid +
          Real.sinh s * TauCeti.lorentzForm (ν y) z.toHyperboloid ≤ -Real.cosh r := by
      filter_upwards [Ioo_mem_nhdsGT hδ] with s hs
      obtain ⟨xs, hxs⟩ := hmk y hy s
      have hout : ¬ (xs ∈ hypGeodesicBall z r) := by
        rw [(hmem y hy s ⟨by linarith [hs.1], hs.2⟩ xs hxs).2]; linarith [hs.1]
      rw [hlor_iff, not_le, hxs, map_add, map_smul, map_smul, add_apply, smul_apply, smul_apply,
        smul_eq_mul, smul_eq_mul] at hout
      exact hout.le
    exact le_antisymm (le_of_tendsto htend hev) hge
  have hφ_self := fun v w ↦ snd_fderiv_lorentzForm_self hrc hφdiff (c := -1)
    (fun y hy ↦ by
      have hm := (TauCeti.mem_hyperboloid.mp (hφν_prop y hy).1).2
      rw [TauCeti.minkowskiNormSq_def] at hm
      rw [TauCeti.lorentzForm_apply, real_inner_self_eq_norm_sq]; linarith) v w
  have hz_deriv := fun v w ↦ fderiv_linear_comp_const_zero hrc hφdiff
    (TauCeti.lorentzForm (z.toHyperboloid : M)) (fun y hy ↦ by
      rw [TauCeti.lorentzForm_comm]; exact hbd_lor y hy) v w
  have hpr0 := hφν_prop 0 (mem_ball_self hrc)
  have hφ0_lor : TauCeti.lorentzForm (φ 0) (φ 0) = -1 := by
    have hm := (TauCeti.mem_hyperboloid.mp hpr0.1).2
    rw [TauCeti.minkowskiNormSq_def] at hm
    rw [TauCeti.lorentzForm_apply, real_inner_self_eq_norm_sq]; linarith
  have hν0φ0 : TauCeti.lorentzForm (ν 0) (φ 0) = 0 := by
    rw [TauCeti.lorentzForm_comm]; exact hpr0.2.2.1
  have hzφ0 : TauCeti.lorentzForm (z.toHyperboloid : M) (φ 0) = -Real.cosh r := by
    rw [TauCeti.lorentzForm_comm]; exact hbd_lor 0 (mem_ball_self hrc)
  have hz_decomp : (z.toHyperboloid : M) =
      Real.cosh r • φ 0 + TauCeti.lorentzForm (z.toHyperboloid : M) (ν 0) • ν 0 := by
    let cν := TauCeti.lorentzForm (z.toHyperboloid : M) (ν 0)
    let d : M := (z.toHyperboloid : M) - (Real.cosh r • φ 0 + cν • ν 0)
    have hda : TauCeti.lorentzForm d (φ 0) = 0 := by
      dsimp only [d]
      rw [map_sub, map_add, map_smul, map_smul, sub_apply, add_apply, smul_apply, smul_apply,
        smul_eq_mul, smul_eq_mul, hφ0_lor, hν0φ0, hzφ0]
      ring
    have hdb : TauCeti.lorentzForm d (ν 0) = 0 := by
      dsimp only [d, cν]
      rw [map_sub, map_add, map_smul, map_smul, sub_apply, add_apply, smul_apply, smul_apply,
        smul_eq_mul, smul_eq_mul, hpr0.2.2.1, hpr0.2.1]
      ring
    have hdF : ∀ v, TauCeti.lorentzForm d (fderiv ℝ φ 0 v) = 0 := fun v ↦ by
      dsimp only [d]
      rw [map_sub, map_add, map_smul, map_smul, sub_apply, add_apply, smul_apply, smul_apply,
        smul_eq_mul, smul_eq_mul, (hz_deriv v v).1, (hφ_self v v).1, TauCeti.lorentzForm_comm (ν 0),
        hpr0.2.2.2 v]
      ring
    have hd0 := eq_zero_of_lorentzForm_orth_frame (a := φ 0) (b := ν 0) (d := d)
      (F := fderiv ℝ φ 0) hφ0_lor hpr0.2.1 hpr0.2.2.1 (fun v ↦ (hφ_self v v).1)
      (fun v ↦ by rw [TauCeti.lorentzForm_comm]; exact hpr0.2.2.2 v) hIso hda hdb hdF
    exact sub_eq_zero.mp hd0
  have hzν_sign : TauCeti.lorentzForm (z.toHyperboloid : M) (ν 0) = -Real.sinh r := by
    have hsq : TauCeti.lorentzForm (z.toHyperboloid : M) (ν 0) ^ 2 = Real.sinh r ^ 2 := by
      have hzlor : TauCeti.lorentzForm (z.toHyperboloid : M) z.toHyperboloid = -1 := by
        rw [TauCeti.lorentzForm_apply, real_inner_self_eq_norm_sq]; linarith [hyp_time_sq z]
      have h := hzlor
      rw [hz_decomp, lorentzForm_lin_comb_self hφ0_lor hpr0.2.1 hpr0.2.2.1] at h
      linarith [Real.cosh_sq_sub_sinh_sq r]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h | h
    · exfalso
      let s := min (δ / 2) (r / 2)
      have hs_pos : 0 < s := lt_min (half_pos hδ) (half_pos hr)
      obtain ⟨xs, hxs⟩ := hmk 0 (mem_ball_self hrc) s
      have hxs_in : xs ∈ hypGeodesicBall z r := by
        have hlor_xs : TauCeti.lorentzForm (xs.toHyperboloid : M) z.toHyperboloid =
            -Real.cosh (r - s) := by
          rw [hxs, map_add, add_apply, map_smul, map_smul, smul_apply, smul_apply, smul_eq_mul,
            smul_eq_mul, hbd_lor 0 (mem_ball_self hrc), TauCeti.lorentzForm_comm (ν 0), h,
            Real.cosh_sub]
          ring
        have hlt : Real.cosh (r - s) ≤ Real.cosh r := by
          rw [Real.cosh_le_cosh, abs_of_nonneg (by linarith [min_le_right (δ / 2) (r / 2)]),
            abs_of_nonneg hr.le]
          linarith [hs_pos]
        exact (hlor_iff xs).mpr (by rw [hlor_xs]; linarith)
      have hneg := ((hmem 0 (mem_ball_self hrc) s ⟨by linarith [min_le_left (δ / 2) (r / 2)],
        (min_le_left (δ / 2) (r / 2)).trans_lt (by linarith)⟩ xs hxs).2).mp hxs_in
      linarith [hs_pos]
    · exact h
  have hneg_ν : -ν 0 = (Real.sinh r)⁻¹ • (z.toHyperboloid : M) +
      (Real.cosh r / Real.sinh r) • (-φ 0) := by
    rw [hz_decomp, hzν_sign, neg_smul, smul_add, smul_neg, smul_smul, smul_smul,
      inv_mul_cancel₀ hsinh.ne', one_smul, smul_neg, div_eq_inv_mul, mul_comm (Real.sinh r)⁻¹]
    abel
  have hW : lorentzWeingarten φ (ν 0) = (Real.cosh r / Real.sinh r) • LinearMap.id := by
    refine LinearMap.ext fun v ↦ ext_inner_right ℝ fun w ↦ ?_
    rw [inner_lorentzWeingarten_apply, hneg_ν, map_add, map_smul, map_smul, add_apply, smul_apply,
      smul_apply, smul_eq_mul, smul_eq_mul, (hz_deriv v w).2, mul_zero, zero_add, map_neg,
      neg_apply, (hφ_self v w).2, neg_neg, hIso v w, LinearMap.smul_apply, LinearMap.id_apply,
      real_inner_smul_left]
  have hSymm' : ((Real.cosh r / Real.sinh r) •
      (LinearMap.id : Module.End ℝ (EuclideanSpace ℝ (Fin n)))).IsSymmetric := by
    rw [← hW]; exact hSymm
  have heig := eigenvalues_smul_id (Real.cosh r / Real.sinh r) hSymm' i
  have hcongr : hSymm.eigenvalues (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := n)) i =
      hSymm'.eigenvalues (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := n)) i := by
    congr 1
  exact hcongr.trans heig

/-! ### 2. De Sitter Coordinate Slices: Smoothness and Principal Curvatures -/

/-- Every constant positive radial function `fun _ ↦ s` (`s > 0`) is a smooth spacelike de Sitter
graph. -/
theorem isSmoothDeSitterGraph_const {n : ℕ} {s : ℝ} (hs : 0 < s) :
    IsSmoothDeSitterGraph (fun _ : Metric.sphere (0 : EuclideanAmbient n) 1 ↦ s) := by
  rw [isSmoothDeSitterGraph_iff]
  refine ⟨contDiffOn_const.congr fun x hx ↦ by
      change sphereRadialExt (fun _ : Metric.sphere (0 : EuclideanAmbient n) 1 ↦ s) x = s
      simp [sphereRadialExt_def, show x ≠ 0 from hx],
    fun θ ↦ ?_⟩
  have hθ : (θ : EuclideanAmbient n) ≠ 0 := fun h0 ↦ by
    have h1 := norm_eq_of_mem_sphere θ; simp [h0] at h1
  have hEq : sphereRadialExt (fun _ : Metric.sphere (0 : EuclideanAmbient n) 1 ↦ s) =ᶠ[
      𝓝 (θ : EuclideanAmbient n)] fun _ ↦ s := by
    filter_upwards [isOpen_ne.mem_nhds hθ] with x hx
    simp [sphereRadialExt_def, hx]
  rw [sphereGradNorm_def, hEq.fderiv_eq, fderiv_const_apply, norm_zero]
  exact ⟨hs, Real.cosh_pos s⟩

/-- Every constant-height de Sitter coordinate slab `deSitterCoordSlabConst n s` (`s > 0`) is a
smooth bounded spacelike domain. -/
theorem isSmoothDeSitterDomain_coordSlabConst (n : ℕ) {s : ℝ} (hs : 0 < s) :
    IsSmoothDeSitterDomain (deSitterCoordSlabConst n s) :=
  ⟨fun _ ↦ s, isSmoothDeSitterGraph_const hs, deSitterCoordSlabConst_def n s⟩

/-- Every principal curvature of a constant-height de Sitter coordinate slice
`deSitterCoordSlabConst n s` (`s ≥ 0`) equals `tanh s`. -/
theorem deSitterPrincipalCurvatures_coordSlabConst (n : ℕ) {s : ℝ} (hs : 0 ≤ s)
    (θ : Metric.sphere (0 : EuclideanAmbient n) 1) (i : Fin n) :
    deSitterPrincipalCurvatures (deSitterCoordSlabConst n s) θ i = Real.tanh s := by
  let E := EuclideanAmbient n
  let M := ℝ × E
  have hheight : deSitterRadialHeight (deSitterCoordSlabConst n s) = fun _ ↦ s :=
    funext fun u ↦ by rw [deSitterCoordSlabConst_def, deSitterRadialHeight_coordSlab (fun _ ↦ hs)]
  have hcosh : 0 < Real.cosh s := Real.cosh_pos s
  have hθn : ‖(θ : E)‖ = 1 := norm_eq_of_mem_sphere θ
  have hEx : ∃ φ, IsDeSitterGraphChart (deSitterRadialHeight (deSitterCoordSlabConst n s)) θ φ := by
    rw [hheight]
    have hdim : Module.finrank ℝ (ℝ ∙ (θ : E))ᗮ = n := by
      have h := (ℝ ∙ (θ : E)).finrank_add_finrank_orthogonal
      rw [finrank_span_singleton (fun h0 ↦ by simp [h0] at hθn), finrank_euclideanSpace_fin] at h
      omega
    obtain ⟨L, P, hLW, hPL, hLP, hAdj⟩ := exists_orth_frame (ℝ ∙ (θ : E))ᗮ hdim
    have hLθ : ∀ v, ⟪L v, (θ : E)⟫ = 0 := fun v ↦
      Submodule.mem_orthogonal_singleton_iff_inner_left.mp (hLW v)
    have hPθ : P (θ : E) = 0 := ext_inner_left ℝ fun v ↦ by rw [← hAdj, hLθ v, inner_zero_right]
    let φ : EuclideanSpace ℝ (Fin n) → M :=
      fun y ↦ (Real.sinh s, hemiGraph L (θ : E) (Real.cosh s) y)
    let U : Set M := {q | 0 < ⟪q.2, (θ : E)⟫ ∧ 2 * ‖P q.2‖ < Real.cosh s}
    refine ⟨φ, Real.cosh s / 2, half_pos hcosh, U, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · have ho1 : IsOpen {q : M | 0 < ⟪q.2, (θ : E)⟫} :=
        isOpen_lt continuous_const (continuous_snd.inner continuous_const)
      have ho2 : IsOpen {q : M | 2 * ‖P q.2‖ < Real.cosh s} :=
        isOpen_lt (continuous_const.mul (P.continuous.comp continuous_snd).norm) continuous_const
      exact ho1.inter ho2
    · rw [deSitterCoordPt_def]
      refine ⟨?_, ?_⟩
      · rw [real_inner_smul_left, real_inner_self_eq_norm_sq, hθn, one_pow, mul_one]; exact hcosh
      · rw [map_smul, hPθ, smul_zero, norm_zero, mul_zero]; exact hcosh
    · rw [deSitterCoordPt_def]; exact Prod.ext rfl (hemiGraph_zero L (θ : E) hcosh.le)
    · exact contDiffOn_const.prodMk (contDiffOn_hemiGraph L (θ : E) hcosh)
    · intro y₁ _ y₂ _ heq
      have h2 := congrArg (fun q : M ↦ P q.2) heq
      simpa only [φ, hemiGraph_def, map_add, map_smul, hPL, hPθ, smul_zero, add_zero] using h2
    · ext q; constructor
      · rintro ⟨y, hy, rfl⟩
        have hyn : ‖y‖ < Real.cosh s / 2 := mem_ball_zero_iff.mp hy
        have hnh := norm_hemiGraph hθn hLθ hcosh.le (by linarith)
        refine ⟨⟨?_, ?_⟩, ?_⟩
        · change 0 < ⟪hemiGraph L (θ : E) (Real.cosh s) y, (θ : E)⟫
          rw [hemiGraph_def, inner_add_left, hLθ y, zero_add, real_inner_smul_left,
            real_inner_self_eq_norm_sq, hθn, one_pow, mul_one]
          exact Real.sqrt_pos.mpr (by nlinarith [norm_nonneg y])
        · change 2 * ‖P (hemiGraph L (θ : E) (Real.cosh s) y)‖ < Real.cosh s
          rw [hemiGraph_def, map_add, map_smul, hPL, hPθ, smul_zero, add_zero]; linarith
        · rw [deSitterUpperGraph_def]
          refine ⟨⟨(Real.cosh s)⁻¹ • hemiGraph L (θ : E) (Real.cosh s) y, by
              rw [mem_sphere_zero_iff_norm, norm_smul,
                Real.norm_of_nonneg (inv_nonneg.mpr hcosh.le), hnh, inv_mul_cancel₀ hcosh.ne']⟩, ?_⟩
          rw [deSitterCoordPt_def]
          exact Prod.ext rfl (by rw [smul_smul, mul_inv_cancel₀ hcosh.ne', one_smul])
      · rintro ⟨⟨h1, h2⟩, hgr⟩
        rw [deSitterUpperGraph_def] at hgr; rcases hgr with ⟨θ', rfl⟩
        rw [deSitterCoordPt_def] at h1 h2 ⊢
        set y : EuclideanSpace ℝ (Fin n) := P (Real.cosh s • (θ' : E))
        have hy_ball : y ∈ Metric.ball 0 (Real.cosh s / 2) := by
          rw [mem_ball_zero_iff]; linarith
        have hdec : Real.cosh s • (θ' : E) =
            L y + ⟪Real.cosh s • (θ' : E), (θ : E)⟫ • (θ : E) := by
          have hmem : Real.cosh s • (θ' : E) - ⟪Real.cosh s • (θ' : E), (θ : E)⟫ • (θ : E) ∈
              (ℝ ∙ (θ : E))ᗮ := by
            rw [Submodule.mem_orthogonal_singleton_iff_inner_left, inner_sub_left,
              real_inner_smul_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
              hθn, one_pow, mul_one, sub_self]
          have hLP' := hLP _ hmem
          have hPy : P (Real.cosh s • (θ' : E) - ⟪Real.cosh s • (θ' : E), (θ : E)⟫ • (θ : E)) =
              y := by
            rw [map_sub]; change y - P _ = y; rw [map_smul, hPθ, smul_zero, sub_zero]
          rw [hPy] at hLP'
          exact eq_add_of_sub_eq hLP'.symm
        have hsq_in : ⟪Real.cosh s • (θ' : E), (θ : E)⟫ ^ 2 = Real.cosh s ^ 2 - ‖y‖ ^ 2 := by
          have h := congrArg (fun v ↦ ‖v‖ ^ 2) hdec
          rw [norm_smul, Real.norm_of_nonneg hcosh.le, norm_eq_of_mem_sphere θ', mul_one,
            @norm_add_sq_real, inner_smul_right, hLθ y, mul_zero, mul_zero, add_zero, L.norm_map,
            norm_smul, hθn, mul_one, Real.norm_eq_abs, sq_abs] at h
          linarith
        refine ⟨y, hy_ball, Prod.ext rfl ?_⟩
        change L y + Real.sqrt (Real.cosh s ^ 2 - ‖y‖ ^ 2) • (θ : E) = Real.cosh s • (θ' : E)
        rw [← hsq_in, Real.sqrt_sq h1.le, ← hdec]
    · intro v w
      have hf : ∀ a, fderiv ℝ φ 0 a = (0, L a) := fun a ↦ by
        have hd := (hasFDerivAt_const (Real.sinh s) (0 : EuclideanSpace ℝ (Fin n))).prodMk
          (hasFDerivAt_hemiGraph_zero L (θ : E) hcosh)
        have hv := congrArg (fun F : EuclideanSpace ℝ (Fin n) →L[ℝ] M ↦ F a) hd.fderiv
        change fderiv ℝ φ 0 a = _ at hv
        rw [hv, ContinuousLinearMap.prod_apply, zero_apply]; rfl
      rw [hf v, hf w, TauCeti.lorentzForm_apply, zero_mul, sub_zero, L.inner_map_map]
  obtain ⟨φ, hcChart, hSymm, heq_eig⟩ := deSitterPrincipalCurvatures_spec _ θ hEx
  rw [heq_eig]
  set rc := hcChart.choose
  have hrc : 0 < rc := hcChart.choose_spec.1
  have htup := hcChart.choose_spec.2.choose_spec
  have hφ0 : φ 0 = deSitterCoordPt s θ := by simpa [hheight] using htup.2.2.1
  have hφdiff : ContDiffOn ℝ ⊤ φ (Metric.ball 0 rc) := htup.2.2.2.1
  have hφimg : φ '' Metric.ball 0 rc = hcChart.choose_spec.2.choose ∩
      deSitterUpperGraph (deSitterRadialHeight (deSitterCoordSlabConst n s)) := htup.2.2.2.2.2.1
  have hIso := htup.2.2.2.2.2.2
  have hφ_mem : ∀ y ∈ Metric.ball 0 rc, (φ y).1 = Real.sinh s ∧
      TauCeti.lorentzForm (φ y) (φ y) = 1 := fun y hy ↦ by
    have hmem_gr : φ y ∈ deSitterUpperGraph (fun _ ↦ s) := by
      have : φ y ∈ φ '' Metric.ball 0 rc := mem_image_of_mem φ hy
      rw [hφimg] at this; rw [← hheight]; exact this.2
    rw [deSitterUpperGraph_def] at hmem_gr
    rcases hmem_gr with ⟨θ', hθ'⟩
    rw [hθ']
    exact ⟨rfl,
      mem_deSitterSpace_iff.mp (deSitterCoordPt_mem_deSitterSpace s θ')⟩
  have hfst_d2 : ∀ v w, (fderiv ℝ (fderiv ℝ φ) 0 v w).1 = 0 := fun v w ↦
    (fderiv_linear_comp_const_zero hrc hφdiff (ContinuousLinearMap.fst ℝ ℝ E)
      (fun y hy ↦ (hφ_mem y hy).1) v w).2
  have hφ_self := fun v w ↦ snd_fderiv_lorentzForm_self hrc hφdiff (c := 1)
    (fun y hy ↦ (hφ_mem y hy).2) v w
  have hν_eq : deSitterGraphUnitNormal (deSitterRadialHeight (deSitterCoordSlabConst n s)) θ =
      (Real.cosh s, Real.sinh s • (θ : E)) := by
    rw [hheight, deSitterGraphUnitNormal_def, deSitterTilt_const, inv_one, one_smul]
    have hθne : (θ : E) ≠ 0 := fun h0 ↦ by simp [h0] at hθn
    have hEq : sphereRadialExt (fun _ : Metric.sphere (0 : E) 1 ↦ s) =ᶠ[𝓝 (θ : E)]
        fun _ ↦ s := by
      filter_upwards [isOpen_ne.mem_nhds hθne] with x hx; simp [sphereRadialExt_def, hx]
    rw [hEq.fderiv_eq, fderiv_const_apply, map_zero, smul_zero, add_zero]
  have hneg_ν : -deSitterGraphUnitNormal (deSitterRadialHeight (deSitterCoordSlabConst n s)) θ =
      Real.tanh s • (-φ 0) - (Real.cosh s)⁻¹ • ((1 : ℝ), (0 : E)) := by
    rw [hν_eq, hφ0, deSitterCoordPt_def]
    apply Prod.ext
    · change -Real.cosh s = Real.tanh s * -Real.sinh s - (Real.cosh s)⁻¹ * 1
      rw [Real.tanh_eq_sinh_div_cosh]; field_simp [hcosh.ne']
      linarith [Real.cosh_sq_sub_sinh_sq s]
    · change -(Real.sinh s • (θ : E)) = Real.tanh s • -(Real.cosh s • (θ : E)) -
          (Real.cosh s)⁻¹ • (0 : E)
      rw [smul_zero, sub_zero, smul_neg, smul_smul, Real.tanh_eq_sinh_div_cosh,
        div_mul_cancel₀ _ hcosh.ne']
  have hW : lorentzWeingarten φ
      (deSitterGraphUnitNormal (deSitterRadialHeight (deSitterCoordSlabConst n s)) θ) =
      Real.tanh s • LinearMap.id := by
    refine LinearMap.ext fun v ↦ ext_inner_right ℝ fun w ↦ ?_
    rw [inner_lorentzWeingarten_apply, hneg_ν, map_sub, map_smul, map_smul, sub_apply, smul_apply,
      smul_apply, smul_eq_mul, smul_eq_mul, map_neg, neg_apply, (hφ_self v w).2, neg_neg, hIso v w,
      TauCeti.lorentzForm_apply, inner_zero_left, one_mul, zero_sub, hfst_d2 v w, neg_zero,
      mul_zero, sub_zero, LinearMap.smul_apply, LinearMap.id_apply, real_inner_smul_left]
  have hSymm' : (Real.tanh s •
      (LinearMap.id : Module.End ℝ (EuclideanSpace ℝ (Fin n)))).IsSymmetric := by
    rw [← hW]; exact hSymm
  have heig := eigenvalues_smul_id (Real.tanh s) hSymm' i
  have hcongr : hSymm.eigenvalues (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := n)) i =
      hSymm'.eigenvalues (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := n)) i := by
    congr 1
  exact hcongr.trans heig

end SpaceForm
