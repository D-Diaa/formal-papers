module
public import PaperLib.Analysis.NonlinearParabolicRegularity.CylindricalOperator.Barriers

import PaperLib.Analysis.NonlinearParabolicRegularity.CornerReflection
import PaperLib.Analysis.NonlinearParabolicRegularity.CylindricalHopf
import PaperLib.Analysis.PDE.CylindricalPullback

/-!
# Final Assembly of Lieberman Cylindrical Mixed Dirichlet–Neumann Regularity

Assembles the local interior, cap Dirichlet, lateral Neumann, and 90-degree corner `C¹`
regularity theorems via a finite `ContDiffBump` partition of unity on the compact closed slab
`closure (cylSlab Ω R a)`, upgrades interior regularity to `C²` solving the pointwise stationary
drift-reaction PDE, and applies the Hopf boundary-point lemma for strict confinement in `(0, 1)`.

## Main declarations

* `TauCeti.PDE.lieberman_cylindricalMixedElliptic_regularity_proof`
-/

open MeasureTheory Filter Topology Set Metric
open scoped ContDiff ENNReal NNReal InnerProductSpace

namespace TauCeti.PDE

open PaperLib.Analysis.NonlinearParabolicRegularity PaperLib.Analysis.PDE

noncomputable section

section BasicHelpers

variable {m : ℕ}

private lemma axialCoord_eq_coord0 (x : EuclideanSpace ℝ (Fin (m + 2))) :
    axialCoord x = x (0 : Fin (m + 2)) := axialCoord_of_pos (by omega) x

private lemma cylCoordInsert_zero_coord0 (s : ℝ) :
    (cylCoordInsert (n := m + 2) 0 s) (0 : Fin (m + 2)) = s := by
  rw [← axialCoord_eq_coord0, axialCoord_cylCoordInsert (by omega)]

private lemma cylCoordInsert_zero_coord1 (s : ℝ) :
    (cylCoordInsert (n := m + 2) 0 s) (1 : Fin (m + 2)) = 0 := by
  have h1 : (1 : Fin (m + 2)) = ⟨(0 : Fin (m + 1)).val + 1, by omega⟩ := rfl
  rw [h1, ← cylCrossProj_apply (by omega), cylCrossProj_cylCoordInsert (by omega)]; rfl

private lemma norm_crossProj_and_axial_sub_le (x x₀ : EuclideanSpace ℝ (Fin (m + 2))) :
    ‖cylCrossProj x - cylCrossProj x₀‖ ≤ ‖x - x₀‖ ∧ |x (0 : Fin (m + 2)) - x₀ 0| ≤ ‖x - x₀‖ := by
  have hn : 0 < m + 2 := by omega
  have hsq : ‖x - x₀‖ ^ 2 = ‖cylCrossProj (x - x₀)‖ ^ 2 + (axialCoord (x - x₀)) ^ 2 := by
    conv_lhs => rw [← cylCoordInsert_cylCrossProj_axialCoord hn (x - x₀)]
    exact norm_cylCoordInsert_sq hn _ _
  have hcr : cylCrossProj (x - x₀) = cylCrossProj x - cylCrossProj x₀ := by
    ext j; simp only [cylCrossProj_apply hn, PiLp.sub_apply]
  have hax : axialCoord (x - x₀) = x (0 : Fin (m + 2)) - x₀ 0 := by
    rw [axialCoord_eq_coord0, PiLp.sub_apply]
  refine ⟨?_, ?_⟩
  · rw [← hcr]
    nlinarith [norm_nonneg (x - x₀), norm_nonneg (cylCrossProj (x - x₀)),
      sq_nonneg (axialCoord (x - x₀))]
  · rw [← hax, ← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq (norm_nonneg (x - x₀))]
    exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg ‖cylCrossProj (x - x₀)‖])

private lemma volume_cylSlab_lt_top {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))}
    (hΩ : IsSmoothConnectedDomain Ω) (R a : ℝ) :
    volume (cylSlab (n := m + 2) Ω R a) < ⊤ := by
  have hn : 0 < m + 2 := by omega
  obtain ⟨C_Ω, hC_Ω⟩ := hΩ.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin (m + 1)))
  have hsub : cylSlab (n := m + 2) Ω R a ⊆
      closedBall (0 : EuclideanSpace ℝ (Fin (m + 2))) (|C_Ω| + max |R| |a|) := by
    intro y hy
    obtain ⟨hy_dom, hy_lo, hy_hi⟩ := mem_cylSlab_iff.1 hy
    rw [mem_closedBall, dist_zero_right]
    have h1 : ‖cylCrossProj y‖ ≤ |C_Ω| := by
      have := hC_Ω (mem_cylDomain_iff.1 hy_dom).2
      rw [mem_closedBall, dist_zero_right] at this
      exact this.trans (le_abs_self _)
    have h2 : |axialCoord y| ≤ max |R| |a| := by
      rw [abs_le]
      exact ⟨by linarith [hy_lo, neg_abs_le R, le_max_left |R| |a|],
        by linarith [hy_hi, le_abs_self a, le_max_right |R| |a|]⟩
    have hsq : ‖y‖ ^ 2 = ‖cylCrossProj y‖ ^ 2 + (axialCoord y) ^ 2 := by
      conv_lhs => rw [← cylCoordInsert_cylCrossProj_axialCoord hn y]
      exact norm_cylCoordInsert_sq hn _ _
    have hnn : 0 ≤ |C_Ω| + max |R| |a| := by positivity
    nlinarith [norm_nonneg y, norm_nonneg (cylCrossProj y), abs_nonneg (axialCoord y),
      sq_abs (axialCoord y)]
  exact (measure_mono hsub).trans_lt measure_closedBall_lt_top

private lemma isCompact_closure_cylSlab {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))}
    (hΩ : IsSmoothConnectedDomain Ω) {R a : ℝ} (hRa : R < a) :
    IsCompact (closure (cylSlab (n := m + 2) Ω R a)) := by
  have hn : 0 < m + 2 := by omega
  have heq : closure (cylSlab (n := m + 2) Ω R a) =
      (cylSplitEquiv hn).symm '' (closure Ω ×ˢ Icc R a) := by
    ext x
    rw [closure_cylSlab hn Ω hRa, closure_cylDomain hn]
    constructor
    · intro ⟨h1, h2, h3⟩
      refine ⟨(cylCrossProj x, axialCoord x), ⟨h1, h2, h3⟩, ?_⟩
      rw [cylSplitEquiv_symm_apply hn, cylCoordInsert_cylCrossProj_axialCoord hn]
    · rintro ⟨⟨y, s⟩, ⟨hy, hs1, hs2⟩, rfl⟩
      rw [cylSplitEquiv_symm_apply hn]
      exact ⟨by rw [mem_preimage, cylCrossProj_cylCoordInsert hn]; exact hy,
        by rw [axialCoord_cylCoordInsert hn]; exact hs1,
        by rw [axialCoord_cylCoordInsert hn]; exact hs2⟩
  rw [heq]
  exact (hΩ.isBounded.isCompact_closure.prod isCompact_Icc).image
    (cylSplitEquiv hn).symm.continuous

private lemma norm_matrixBilinearForm_smul_one_sub_le (c₁ c₂ : ℝ) :
    ‖matrixBilinearForm (c₁ • (1 : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ)) -
      matrixBilinearForm (c₂ • (1 : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ))‖ ≤ |c₁ - c₂| := by
  refine ContinuousLinearMap.opNorm_le_bound _ (abs_nonneg _) fun u => ?_
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  have heval :
      ((matrixBilinearForm (c₁ • (1 : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ)) -
        matrixBilinearForm (c₂ • (1 : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ))) u) v =
      (c₁ - c₂) * ⟪v, u⟫_ℝ := by
    simp only [sub_apply, matrixBilinearForm_apply, Matrix.smul_mulVec,
      Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]
    have hdot : u.ofLp ⬝ᵥ v.ofLp = ⟪v, u⟫_ℝ := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
    rw [hdot]; ring
  rw [heval, Real.norm_eq_abs, abs_mul]
  calc |c₁ - c₂| * |⟪v, u⟫_ℝ|
      ≤ |c₁ - c₂| * (‖v‖ * ‖u‖) :=
        mul_le_mul_of_nonneg_left (abs_real_inner_le_norm v u) (abs_nonneg _)
    _ = |c₁ - c₂| * ‖u‖ * ‖v‖ := by ring

private lemma scalar_exp_elliptic_and_holder {H : EuclideanSpace ℝ (Fin (m + 2)) → ℝ}
    (hH_cd : ContDiff ℝ 2 H) (x₀ : EuclideanSpace ℝ (Fin (m + 2))) (r : ℝ) :
    ∃ (lam Lam : ℝ) (Ka : ℝ≥0), 0 < lam ∧ lam ≤ Lam ∧
      UniformlyEllipticOn (ball x₀ r)
        (fun x => Real.exp (-H x) • (1 : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ)) lam Lam ∧
      HolderOnWith Ka ((1 / 2 : ℝ).toNNReal)
        (fun x => matrixBilinearForm
          (Real.exp (-H x) • (1 : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ))) (ball x₀ r) := by
  obtain ⟨MH, hMH⟩ := (isCompact_closedBall x₀ r).exists_bound_of_continuousOn
    hH_cd.continuous.continuousOn
  let M_H : ℝ := max MH 0
  have hMH_ge : ∀ x ∈ closedBall x₀ r, |H x| ≤ M_H := fun x hx => by
    have h := hMH x hx; rw [Real.norm_eq_abs] at h; exact h.trans (le_max_left _ _)
  have hell : UniformlyEllipticOn (ball x₀ r)
      (fun x => Real.exp (-H x) • (1 : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ))
      (Real.exp (-M_H)) (Real.exp M_H) := by
    refine uniformlyEllipticOn_iff.2 ⟨Real.exp_pos _,
      Real.exp_le_exp.2 (by linarith [le_max_right MH 0]),
      fun x hx => ⟨fun ξ => ?_, fun η ξ => ?_⟩⟩
    · have hle : -M_H ≤ -H x := by linarith [(abs_le.1 (hMH_ge x (ball_subset_closedBall hx))).2]
      have hdot : ξ.ofLp ⬝ᵥ ξ.ofLp = ‖ξ‖ ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
      rw [Matrix.toQuadraticForm'_apply, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul,
        smul_eq_mul, hdot]
      exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 hle) (sq_nonneg _)
    · have hle : -H x ≤ M_H := by linarith [(abs_le.1 (hMH_ge x (ball_subset_closedBall hx))).1]
      have hdot : η.ofLp ⬝ᵥ ξ.ofLp = ⟪ξ, η⟫_ℝ := by
        rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
      rw [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul, hdot, abs_mul,
        abs_of_pos (Real.exp_pos _)]
      calc Real.exp (-H x) * |⟪ξ, η⟫_ℝ|
          ≤ Real.exp M_H * (‖ξ‖ * ‖η‖) :=
            mul_le_mul (Real.exp_le_exp.2 hle) (abs_real_inner_le_norm ξ η)
              (abs_nonneg _) (Real.exp_pos _).le
        _ = Real.exp M_H * ‖η‖ * ‖ξ‖ := by ring
  have hφ_cd : ContDiff ℝ 1 (fun x => Real.exp (-H x)) :=
    Real.contDiff_exp.comp (hH_cd.of_le (by norm_num)).neg
  obtain ⟨L0, hL0⟩ := (isCompact_closedBall x₀ r).exists_bound_of_continuousOn
    (hφ_cd.continuous_fderiv one_ne_zero).continuousOn
  let L : ℝ≥0 := L0.toNNReal
  have hφ_lip : LipschitzOnWith L (fun x => Real.exp (-H x)) (closedBall x₀ r) :=
    (convex_closedBall x₀ r).lipschitzOnWith_of_nnNorm_fderiv_le
      (fun x _ => hφ_cd.differentiable one_ne_zero x)
      (fun x hx => by
        rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal']
        exact (hL0 x hx).trans (le_max_left _ _))
  let Ka : ℝ≥0 := L * (√(2 * r)).toNNReal
  have hhol : HolderOnWith Ka ((1 / 2 : ℝ).toNNReal)
      (fun x => matrixBilinearForm
        (Real.exp (-H x) • (1 : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ))) (ball x₀ r) := by
    intro x hx y hy
    have hxcb : x ∈ closedBall x₀ r := ball_subset_closedBall hx
    have hycb : y ∈ closedBall x₀ r := ball_subset_closedBall hy
    have hdist_le : dist x y ≤ 2 * r := by
      calc dist x y ≤ dist x x₀ + dist x₀ y := dist_triangle x x₀ y
        _ = dist x x₀ + dist y x₀ := by rw [dist_comm x₀ y]
        _ ≤ r + r := add_le_add hxcb hycb
        _ = 2 * r := by ring
    have hlip_dist : |Real.exp (-H x) - Real.exp (-H y)| ≤ (L : ℝ) * dist x y := by
      simpa only [Real.dist_eq] using hφ_lip.dist_le_mul x hxcb y hycb
    have hsqrt : dist x y ≤ √(2 * r) * (dist x y) ^ (1 / 2 : ℝ) := by
      rw [← Real.sqrt_eq_rpow]
      calc dist x y = √(dist x y) * √(dist x y) := (Real.mul_self_sqrt dist_nonneg).symm
        _ ≤ √(2 * r) * √(dist x y) :=
          mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hdist_le) (Real.sqrt_nonneg _)
    have hdist_real :
        dist (matrixBilinearForm (Real.exp (-H x) •
            (1 : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ)))
          (matrixBilinearForm (Real.exp (-H y) •
            (1 : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ))) ≤
        (Ka : ℝ) * (dist x y) ^ ((1 / 2 : ℝ).toNNReal : ℝ) := by
      rw [dist_eq_norm, Real.coe_toNNReal _ (by norm_num)]
      have hKa_coe : (Ka : ℝ) = (L : ℝ) * √(2 * r) := by
        simp only [Ka, NNReal.coe_mul, Real.coe_toNNReal _ (Real.sqrt_nonneg _)]
      rw [hKa_coe]
      calc ‖matrixBilinearForm (Real.exp (-H x) •
              (1 : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ)) -
            matrixBilinearForm (Real.exp (-H y) •
              (1 : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ))‖
          ≤ |Real.exp (-H x) - Real.exp (-H y)| :=
            norm_matrixBilinearForm_smul_one_sub_le _ _
        _ ≤ (L : ℝ) * dist x y := hlip_dist
        _ ≤ (L : ℝ) * (√(2 * r) * (dist x y) ^ (1 / 2 : ℝ)) :=
            mul_le_mul_of_nonneg_left hsqrt L.coe_nonneg
        _ = (L : ℝ) * √(2 * r) * (dist x y) ^ (1 / 2 : ℝ) := by ring
    rw [edist_dist, edist_dist, ENNReal.ofReal_rpow_of_nonneg dist_nonneg (NNReal.coe_nonneg _),
      ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul Ka.coe_nonneg]
    exact ENNReal.ofReal_le_ofReal hdist_real
  exact ⟨Real.exp (-M_H), Real.exp M_H, Ka, Real.exp_pos _,
    Real.exp_le_exp.2 (by linarith [le_max_right MH 0]), hell, hhol⟩

private lemma scalar_exp_block_diag (c : ℝ) (k j : Fin (m + 2)) (hjk : j ≠ k) :
    (c • (1 : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ)) k j = 0 ∧
    (c • (1 : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ)) j k = 0 := by
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.one_apply_ne hjk.symm,
    Matrix.one_apply_ne hjk, mul_zero, and_self]

private lemma rhs_exp_meas_and_bdd {H : EuclideanSpace ℝ (Fin (m + 2)) → ℝ}
    (hH_cd : ContDiff ℝ 2 H) {f : ℝ → ℝ} (hf_cd : ContDiff ℝ 1 f)
    {S U : Set (EuclideanSpace ℝ (Fin (m + 2)))} (hU_open : IsOpen U) (hUS : U ⊆ S)
    {x₀ : EuclideanSpace ℝ (Fin (m + 2))} {r : ℝ} (hU_ball : U ⊆ ball x₀ r)
    {w : EuclideanSpace ℝ (Fin (m + 2)) → ℝ}
    (hw_lp : MemLp w 2 (volume.restrict S))
    (hw_range : ∀ᵐ x ∂volume.restrict S, w x ∈ Icc 0 1) :
    ∃ M ≥ 0,
      AEStronglyMeasurable (fun x => f (w x) * Real.exp (-H x)) (volume.restrict U) ∧
      ∀ᵐ x ∂volume.restrict U, |f (w x) * Real.exp (-H x)| ≤ M := by
  obtain ⟨Mf, hMf⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    hf_cd.continuous.continuousOn
  obtain ⟨MH, hMH⟩ := (isCompact_closedBall x₀ r).exists_bound_of_continuousOn
    hH_cd.continuous.continuousOn
  let M : ℝ := max Mf 0 * Real.exp (max MH 0)
  have hM_nn : 0 ≤ M := by positivity
  have hmeas : AEStronglyMeasurable (fun x => f (w x) * Real.exp (-H x)) (volume.restrict U) :=
    (hf_cd.continuous.comp_aestronglyMeasurable
      (hw_lp.aestronglyMeasurable.mono_measure (Measure.restrict_mono hUS le_rfl))).mul
      (Real.continuous_exp.comp hH_cd.continuous.neg).aestronglyMeasurable
  have hbdd : ∀ᵐ x ∂volume.restrict U, |f (w x) * Real.exp (-H x)| ≤ M := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hUS hw_range,
      ae_restrict_mem hU_open.measurableSet] with x hwx hxU
    have hf_le : |f (w x)| ≤ max Mf 0 := by
      have h := hMf (w x) hwx
      rw [Real.norm_eq_abs] at h
      exact h.trans (le_max_left _ _)
    have hH_le : -H x ≤ max MH 0 := by
      have h := hMH x (ball_subset_closedBall (hU_ball hxU))
      rw [Real.norm_eq_abs] at h
      linarith [(abs_le.1 h).1, le_max_left MH 0]
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul hf_le (Real.exp_le_exp.2 hH_le) (Real.exp_pos _).le (le_max_right _ _)
  exact ⟨M, hM_nn, hmeas, hbdd⟩

private lemma exists_cap_margin_of_tsupport_subset_cylSlab
    {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))} {R a : ℝ}
    {φ : EuclideanSpace ℝ (Fin (m + 2)) → ℝ}
    (hφc : HasCompactSupport φ) (hts : tsupport φ ⊆ cylSlab Ω R a) :
    ∃ ε > 0, ∀ x ∈ cylSlab Ω R a, (axialCoord x ≤ R + ε ∨ a - ε ≤ axialCoord x) → φ x = 0 := by
  rcases (tsupport φ).eq_empty_or_nonempty with hemp | hne
  · refine ⟨1, one_pos, fun x _ _ => ?_⟩
    by_contra hne0
    have hx : x ∈ tsupport φ := subset_tsupport φ hne0
    rw [hemp] at hx
    exact hx
  · obtain ⟨x₁, hx₁_ts, hx₁_min⟩ := hφc.exists_isMinOn hne continuous_axialCoord.continuousOn
    obtain ⟨x₂, hx₂_ts, hx₂_max⟩ := hφc.exists_isMaxOn hne continuous_axialCoord.continuousOn
    have h1 : R < axialCoord x₁ := (mem_cylSlab_iff.1 (hts hx₁_ts)).2.1
    have h2 : axialCoord x₂ < a := (mem_cylSlab_iff.1 (hts hx₂_ts)).2.2
    let ε : ℝ := min ((axialCoord x₁ - R) / 2) ((a - axialCoord x₂) / 2)
    have hε : 0 < ε := lt_min (by linarith) (by linarith)
    refine ⟨ε, hε, fun x _ hx_margin => ?_⟩
    by_contra hne0
    have hx_ts : x ∈ tsupport φ := subset_tsupport φ hne0
    have hle1 : axialCoord x₁ ≤ axialCoord x := hx₁_min hx_ts
    have hle2 : axialCoord x ≤ axialCoord x₂ := hx₂_max hx_ts
    have hε1 : ε ≤ (axialCoord x₁ - R) / 2 := min_le_left _ _
    have hε2 : ε ≤ (a - axialCoord x₂) / 2 := min_le_right _ _
    rcases hx_margin with hL | hR <;> linarith

private lemma hasWeakFDerivOn_of_weak_cyl {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))}
    (hΩ : IsSmoothConnectedDomain Ω) {R a : ℝ}
    {H : EuclideanSpace ℝ (Fin (m + 2)) → ℝ} {f : ℝ → ℝ}
    {w : EuclideanSpace ℝ (Fin (m + 2)) → ℝ}
    {G : EuclideanSpace ℝ (Fin (m + 2)) → EuclideanSpace ℝ (Fin (m + 2))}
    (hw : IsWeakMixedCylCriticalPoint Ω R a H f w G)
    {U : Set (EuclideanSpace ℝ (Fin (m + 2)))} (hU_open : IsOpen U)
    (hUS : U ⊆ cylSlab Ω R a) :
    HasWeakFDerivOn volume ⟨U, hU_open⟩ w (fun x => innerSL ℝ (G x)) := by
  obtain ⟨hw_lp, hG_lp, hcoord, -, -, -, -⟩ := isWeakMixedCylCriticalPoint_iff.1 hw
  have hS_open : IsOpen (cylSlab (n := m + 2) Ω R a) := by
    rw [cylSlab_def]; exact isOpen_cylSlice (n := m + 2) hΩ.isOpen isOpen_Ioo
  have hvol_U : volume U < ⊤ := (measure_mono hUS).trans_lt (volume_cylSlab_lt_top hΩ R a)
  have : IsFiniteMeasure (volume.restrict U) := ⟨by simpa using hvol_U⟩
  have hw_loc : LocallyIntegrableOn w U volume :=
    IntegrableOn.locallyIntegrableOn
      ((hw_lp.mono_measure (Measure.restrict_mono hUS le_rfl)).integrable one_le_two)
  have hG_loc : LocallyIntegrableOn G U volume :=
    IntegrableOn.locallyIntegrableOn
      ((hG_lp.mono_measure (Measure.restrict_mono hUS le_rfl)).integrable one_le_two)
  refine PaperLib.hasWeakFDerivOn_of_coord_weak_deriv hU_open hw_loc hG_loc ?_
  intro φ hφ hφc hts i
  have htsS : tsupport φ ⊆ cylSlab Ω R a := hts.trans hUS
  have hL : ∫ x in U, w x * fderiv ℝ φ x (EuclideanSpace.single i 1) =
      ∫ x in cylSlab Ω R a, w x * fderiv ℝ φ x (EuclideanSpace.single i 1) := by
    refine (setIntegral_eq_of_subset_of_ae_sdiff_eq_zero hS_open.nullMeasurableSet hUS ?_).symm
    refine ae_of_all _ fun x hx => ?_
    have hev : φ =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.1 fun h => hx.2 (hts h)
    rw [hev.fderiv_eq]; simp
  have hR : ∫ x in U, G x i * φ x = ∫ x in cylSlab Ω R a, G x i * φ x := by
    refine (setIntegral_eq_of_subset_of_ae_sdiff_eq_zero hS_open.nullMeasurableSet hUS ?_).symm
    refine ae_of_all _ fun x hx => ?_
    rw [image_eq_zero_of_notMem_tsupport fun h => hx.2 (hts h), mul_zero]
  rw [hL, hR]
  exact hcoord φ hφ hφc htsS i

private lemma weighted_el_to_divergence_on_open {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))}
    (hΩ : IsSmoothConnectedDomain Ω) {R a : ℝ}
    {H : EuclideanSpace ℝ (Fin (m + 2)) → ℝ} (hH_cd : ContDiff ℝ 2 H)
    {f : ℝ → ℝ} (hf_cd : ContDiff ℝ 1 f)
    {w : EuclideanSpace ℝ (Fin (m + 2)) → ℝ}
    {G : EuclideanSpace ℝ (Fin (m + 2)) → EuclideanSpace ℝ (Fin (m + 2))}
    (hw : IsWeakMixedCylCriticalPoint Ω R a H f w G)
    {U : Set (EuclideanSpace ℝ (Fin (m + 2)))} (hUS : U ⊆ cylSlab Ω R a)
    {φ : EuclideanSpace ℝ (Fin (m + 2)) → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ) (hts : tsupport φ ⊆ U) :
    ∫ x in U, matrixBilinearForm (Real.exp (-H x) • (1 : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ))
        (gradient φ x) (G x) =
      ∫ x in U, (f (w x) * Real.exp (-H x)) * φ x := by
  obtain ⟨hw_lp, hG_lp, -, hw_range, hEL, -, -⟩ := isWeakMixedCylCriticalPoint_iff.1 hw
  have hS_open : IsOpen (cylSlab (n := m + 2) Ω R a) := by
    rw [cylSlab_def]; exact isOpen_cylSlice (n := m + 2) hΩ.isOpen isOpen_Ioo
  have htsS : tsupport φ ⊆ cylSlab Ω R a := hts.trans hUS
  have hEL0 := hEL φ hφ (exists_cap_margin_of_tsupport_subset_cylSlab hφc htsS)
  have hU_eq : ∫ x in U, (⟪G x, gradient φ x⟫_ℝ - f (w x) * φ x) * Real.exp (-H x) =
      ∫ x in cylSlab Ω R a, (⟪G x, gradient φ x⟫_ℝ - f (w x) * φ x) * Real.exp (-H x) := by
    refine (setIntegral_eq_of_subset_of_ae_sdiff_eq_zero hS_open.nullMeasurableSet hUS ?_).symm
    refine ae_of_all _ fun x hx => ?_
    have hx_not : x ∉ tsupport φ := fun h => hx.2 (hts h)
    have hgrad0 : gradient φ x = 0 := by
      rw [gradient, (notMem_tsupport_iff_eventuallyEq.1 hx_not).fderiv_eq]; simp
    rw [hgrad0, image_eq_zero_of_notMem_tsupport hx_not]; simp
  rw [← hU_eq] at hEL0
  have hpt : ∀ x, (⟪G x, gradient φ x⟫_ℝ - f (w x) * φ x) * Real.exp (-H x) =
      matrixBilinearForm (Real.exp (-H x) • (1 : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ))
        (gradient φ x) (G x) - (f (w x) * Real.exp (-H x)) * φ x := fun x => by
    have hdot : (gradient φ x).ofLp ⬝ᵥ (G x).ofLp = ⟪G x, gradient φ x⟫_ℝ := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
    rw [matrixBilinearForm_apply, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul,
      smul_eq_mul, hdot]; ring
  simp_rw [hpt] at hEL0
  have hvol_U : volume U < ⊤ := (measure_mono hUS).trans_lt (volume_cylSlab_lt_top hΩ R a)
  have : IsFiniteMeasure (volume.restrict U) := ⟨by simpa using hvol_U⟩
  obtain ⟨Mφ, hMφ⟩ := hφ.continuous.bounded_above_of_compact_support hφc
  have hgrad_cont : Continuous (gradient φ) := (contDiff_gradient_of_contDiff hφ).continuous
  have hgrad_cs : HasCompactSupport (gradient φ) := by
    refine HasCompactSupport.of_support_subset_isCompact hφc fun x hx => ?_
    by_contra hx_not
    exact hx (by rw [gradient, (notMem_tsupport_iff_eventuallyEq.1 hx_not).fderiv_eq]; simp)
  obtain ⟨Mgrad, hMgrad⟩ := hgrad_cont.norm.bounded_above_of_compact_support
    (hgrad_cs.comp_left norm_zero)
  obtain ⟨MH, hMH⟩ := hφc.exists_bound_of_continuousOn
    (Real.continuous_exp.comp hH_cd.continuous.neg).continuousOn
  obtain ⟨Mf, hMf⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    hf_cd.continuous.continuousOn
  have hInt1 : IntegrableOn
      (fun x => matrixBilinearForm
        (Real.exp (-H x) • (1 : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ)) (gradient φ x) (G x))
      U volume := by
    have hG_int : Integrable (fun x => ‖G x‖) (volume.restrict U) :=
      ((hG_lp.mono_measure (Measure.restrict_mono hUS le_rfl)).integrable one_le_two).norm
    have hmeas1 : AEStronglyMeasurable
        (fun x => matrixBilinearForm
          (Real.exp (-H x) • (1 : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ)) (gradient φ x) (G x))
        (volume.restrict U) := by
      have heq1 : (fun x => matrixBilinearForm
          (Real.exp (-H x) • (1 : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ)) (gradient φ x) (G x)) =
          fun x => Real.exp (-H x) * ⟪G x, gradient φ x⟫_ℝ := funext fun x => by
        have hdot : (gradient φ x).ofLp ⬝ᵥ (G x).ofLp = ⟪G x, gradient φ x⟫_ℝ := by
          rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
        rw [matrixBilinearForm_apply, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul,
          smul_eq_mul, hdot]
      rw [heq1]
      exact (Real.continuous_exp.comp hH_cd.continuous.neg).aestronglyMeasurable.mul
        ((hG_lp.aestronglyMeasurable.mono_measure (Measure.restrict_mono hUS le_rfl)).inner
          hgrad_cont.aestronglyMeasurable)
    refine (hG_int.const_mul (max MH 0 * max Mgrad 0)).mono' hmeas1 ?_
    filter_upwards with x
    have hdot : (gradient φ x).ofLp ⬝ᵥ (G x).ofLp = ⟪G x, gradient φ x⟫_ℝ := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
    rw [matrixBilinearForm_apply, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul,
      smul_eq_mul, hdot, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    by_cases hxt : x ∈ tsupport φ
    · have hHle : Real.exp (-H x) ≤ max MH 0 := by
        have h := hMH x hxt
        rw [Function.comp_apply, Pi.neg_apply, Real.norm_eq_abs,
          abs_of_pos (Real.exp_pos _)] at h
        exact h.trans (le_max_left _ _)
      have hgle : ‖gradient φ x‖ ≤ max Mgrad 0 :=
        (by simpa [Real.norm_eq_abs] using hMgrad x : ‖gradient φ x‖ ≤ Mgrad).trans
          (le_max_left _ _)
      calc Real.exp (-H x) * |⟪G x, gradient φ x⟫_ℝ|
          ≤ max MH 0 * (‖G x‖ * max Mgrad 0) :=
            mul_le_mul hHle
              ((abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hgle (norm_nonneg _)))
              (abs_nonneg _) (le_max_right _ _)
        _ = max MH 0 * max Mgrad 0 * ‖G x‖ := by ring
    · have hgrad0 : gradient φ x = 0 := by
        rw [gradient, (notMem_tsupport_iff_eventuallyEq.1 hxt).fderiv_eq]; simp
      rw [hgrad0, inner_zero_right, abs_zero, mul_zero]
      exact mul_nonneg (mul_nonneg (le_max_right _ _) (le_max_right _ _)) (norm_nonneg _)
  have hInt2 : IntegrableOn (fun x => (f (w x) * Real.exp (-H x)) * φ x) U volume := by
    have hmeas2 : AEStronglyMeasurable (fun x => (f (w x) * Real.exp (-H x)) * φ x)
        (volume.restrict U) :=
      ((hf_cd.continuous.comp_aestronglyMeasurable
        (hw_lp.aestronglyMeasurable.mono_measure (Measure.restrict_mono hUS le_rfl))).mul
        (Real.continuous_exp.comp hH_cd.continuous.neg).aestronglyMeasurable).mul
        hφ.continuous.aestronglyMeasurable
    refine (integrable_const (max Mf 0 * max MH 0 * max Mφ 0)).mono' hmeas2 ?_
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hUS hw_range] with x hwx
    by_cases hxt : x ∈ tsupport φ
    · have hfle : |f (w x)| ≤ max Mf 0 := by
        have h := hMf (w x) hwx; rw [Real.norm_eq_abs] at h; exact h.trans (le_max_left _ _)
      have hHle : Real.exp (-H x) ≤ max MH 0 := by
        have h := hMH x hxt
        rw [Function.comp_apply, Pi.neg_apply, Real.norm_eq_abs,
          abs_of_pos (Real.exp_pos _)] at h
        exact h.trans (le_max_left _ _)
      have hφle : |φ x| ≤ max Mφ 0 :=
        (by simpa [Real.norm_eq_abs] using hMφ x : |φ x| ≤ Mφ).trans (le_max_left _ _)
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
      exact mul_le_mul (mul_le_mul hfle hHle (Real.exp_pos _).le (le_max_right _ _)) hφle
        (abs_nonneg _) (by positivity)
    · rw [image_eq_zero_of_notMem_tsupport hxt, mul_zero, norm_zero]; positivity
  rw [integral_sub hInt1 hInt2] at hEL0
  exact sub_eq_zero.1 hEL0

private lemma pushforward_c1_ae_eq
    {Φ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin (m + 2))) (EuclideanSpace ℝ (Fin (m + 2)))}
    {z₀ x₀ : EuclideanSpace ℝ (Fin (m + 2))} {r₀ r₁ : ℝ} (hr₁ : 0 < r₁) (hr₁₀ : r₁ < r₀)
    (hΦ_z₀_eq : Φ z₀ = x₀)
    (hball_s : ball z₀ r₀ ⊆ Φ.source)
    (hΦ_cd : ContDiffOn ℝ ∞ Φ (ball z₀ r₀))
    (hΦs_cd : ContDiffOn ℝ ∞ Φ.symm (Φ '' ball z₀ r₀))
    (hΦ_det : ∀ z ∈ ball z₀ r₀, (fderiv ℝ Φ z).det ≠ 0)
    {U S : Set (EuclideanSpace ℝ (Fin (m + 2)))} (hU_open : IsOpen U)
    (hU_sub : U ⊆ ball z₀ (r₁ / 4))
    (hS_mem : ∀ z ∈ ball z₀ (r₁ / 4), Φ z ∈ S → z ∈ U)
    {w : EuclideanSpace ℝ (Fin (m + 2)) → ℝ}
    {G : EuclideanSpace ℝ (Fin (m + 2)) → EuclideanSpace ℝ (Fin (m + 2))}
    {gtilde : EuclideanSpace ℝ (Fin (m + 2)) → ℝ}
    (hgtilde_c1 : ContDiffOn ℝ 1 gtilde (ball z₀ (r₁ / 4)))
    (hw_ae : (fun z => w (Φ z)) =ᵐ[volume.restrict U] gtilde)
    (hG_ae : (fun z => (fderiv ℝ Φ z).adjoint (G (Φ z))) =ᵐ[volume.restrict U] gradient gtilde) :
    let g : EuclideanSpace ℝ (Fin (m + 2)) → ℝ := fun y => gtilde (Φ.symm y)
    ∃ ρ > 0,
      ContDiffOn ℝ 1 g (ball x₀ ρ) ∧
      w =ᵐ[volume.restrict (ball x₀ ρ ∩ S)] g ∧
      G =ᵐ[volume.restrict (ball x₀ ρ ∩ S)] gradient g ∧
      (∀ z ∈ ball z₀ (r₁ / 4), gradient gtilde z = (fderiv ℝ Φ z).adjoint (gradient g (Φ z))) := by
  intro g
  have hcb4_sub : closedBall z₀ (r₁ / 4) ⊆ ball z₀ r₀ := closedBall_subset_ball (by linarith)
  have hb4_sub : ball z₀ (r₁ / 4) ⊆ ball z₀ r₀ := ball_subset_closedBall.trans hcb4_sub
  have hV0_open : IsOpen (Φ '' ball z₀ r₀) :=
    (Φ.isOpen_image_iff_of_subset_source hball_s).2 isOpen_ball
  have hV4_open : IsOpen (Φ '' ball z₀ (r₁ / 4)) :=
    (Φ.isOpen_image_iff_of_subset_source (hb4_sub.trans hball_s)).2 isOpen_ball
  have hVU_open : IsOpen (Φ '' U) :=
    (Φ.isOpen_image_iff_of_subset_source ((hU_sub.trans hb4_sub).trans hball_s)).2 hU_open
  have hΦs_c1 : ContDiffOn ℝ 1 Φ.symm (Φ '' ball z₀ r₀) := hΦs_cd.of_le (by simp)
  have hΦs_maps4 : MapsTo Φ.symm (Φ '' ball z₀ (r₁ / 4)) (ball z₀ (r₁ / 4)) := by
    rintro y ⟨z, hz, rfl⟩; rwa [Φ.left_inv (hball_s (hb4_sub hz))]
  have hg_c1 : ContDiffOn ℝ 1 g (Φ '' ball z₀ (r₁ / 4)) :=
    hgtilde_c1.comp (hΦs_c1.mono (image_mono hb4_sub)) hΦs_maps4
  have hgrad_chain : ∀ z ∈ ball z₀ (r₁ / 4),
      gradient gtilde z = (fderiv ℝ Φ z).adjoint (gradient g (Φ z)) := by
    intro z hz
    have hzr₀ : z ∈ ball z₀ r₀ := hb4_sub hz
    have hdiff_Φ : DifferentiableAt ℝ Φ z :=
      (hΦ_cd.contDiffAt (isOpen_ball.mem_nhds hzr₀)).differentiableAt (by simp)
    have hdiff_g : DifferentiableAt ℝ g (Φ z) :=
      (hg_c1.contDiffAt (hV4_open.mem_nhds ⟨z, hz, rfl⟩)).differentiableAt one_ne_zero
    have hev : g ∘ Φ =ᶠ[𝓝 z] gtilde :=
      Filter.eventually_of_mem (isOpen_ball.mem_nhds hzr₀) fun x hx => by
        simp only [Function.comp_apply, g, Φ.left_inv (hball_s hx)]
    have hfd : fderiv ℝ gtilde z = (fderiv ℝ g (Φ z)).comp (fderiv ℝ Φ z) := by
      rw [← hev.fderiv_eq, (hdiff_g.hasFDerivAt.comp z hdiff_Φ.hasFDerivAt).fderiv]
    apply ext_inner_right ℝ; intro v
    rw [ContinuousLinearMap.adjoint_inner_left, inner_gradient_left, inner_gradient_left, hfd,
      ContinuousLinearMap.comp_apply]
  have hK_comp : IsCompact (Φ '' closedBall z₀ (r₁ / 4)) :=
    (isCompact_closedBall z₀ (r₁ / 4)).image_of_continuousOn (hΦ_cd.continuousOn.mono hcb4_sub)
  have hK_sub : Φ '' closedBall z₀ (r₁ / 4) ⊆ Φ '' ball z₀ r₀ := image_mono hcb4_sub
  have hΦs_det : ∀ y ∈ Φ '' closedBall z₀ (r₁ / 4), (fderiv ℝ Φ.symm y).det ≠ 0 := by
    rintro y ⟨z, hz, rfl⟩
    have hzr₀ : z ∈ ball z₀ r₀ := hcb4_sub hz
    have hdiff_Φ := (hΦ_cd.contDiffAt (isOpen_ball.mem_nhds hzr₀)).differentiableAt (by simp)
    have hdiff_Φs :=
      (hΦs_cd.contDiffAt (hV0_open.mem_nhds ⟨z, hzr₀, rfl⟩)).differentiableAt (by simp)
    have hcomp := hdiff_Φs.hasFDerivAt.comp z hdiff_Φ.hasFDerivAt
    have hid : HasFDerivAt (Φ.symm ∘ Φ)
        (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin (m + 2)))) z :=
      (hasFDerivAt_id z).congr_of_eventuallyEq
        (Filter.eventually_of_mem (isOpen_ball.mem_nhds hzr₀) fun x hx => Φ.left_inv (hball_s hx))
    have hmul : (fderiv ℝ Φ.symm (Φ z)).det * (fderiv ℝ Φ z).det = 1 := by
      rw [← LinearMap.det_comp]
      change ((fderiv ℝ Φ.symm (Φ z)).comp (fderiv ℝ Φ z)).det = 1
      rw [hcomp.unique hid]; exact LinearMap.det_id
    intro h0; rw [h0, zero_mul] at hmul; exact zero_ne_one hmul
  obtain ⟨c_s, -, hc_s, hdet_s, -⟩ :=
    exists_det_bounds_of_isCompact hV0_open hΦs_c1 hK_comp hK_sub hΦs_det
  have hΦs_img : Φ.symm '' (Φ '' U) = U := by
    ext z; constructor
    · rintro ⟨y, ⟨z', hz', rfl⟩, rfl⟩; rwa [Φ.left_inv (hball_s (hb4_sub (hU_sub hz')))]
    · intro hz; exact ⟨Φ z, ⟨z, hz, rfl⟩, Φ.left_inv (hball_s (hb4_sub (hU_sub hz)))⟩
  have hΦs_inj : InjOn Φ.symm (Φ '' U) := by
    rintro y₁ ⟨z₁, hz₁, rfl⟩ y₂ ⟨z₂, hz₂, rfl⟩ heq
    rw [Φ.left_inv (hball_s (hb4_sub (hU_sub hz₁))),
      Φ.left_inv (hball_s (hb4_sub (hU_sub hz₂)))] at heq
    rw [heq]
  have hΦs_subK : Φ '' U ⊆ Φ '' closedBall z₀ (r₁ / 4) :=
    image_mono (hU_sub.trans ball_subset_closedBall)
  have hmap_le : (volume.restrict (Φ '' U)).map Φ.symm ≤
      (ENNReal.ofReal c_s)⁻¹ • volume.restrict U := by
    have h1 := map_restrict_le_smul_restrict_image_of_differentiableOn volume hV0_open
      (hΦs_c1.differentiableOn one_ne_zero) hΦs_inj
      (hΦs_subK.trans hK_sub) hVU_open.measurableSet hc_s fun y hy => hdet_s y (hΦs_subK hy)
    rwa [hΦs_img] at h1
  have hmap_ac : (volume.restrict (Φ '' U)).map Φ.symm ≪ volume.restrict U :=
    (Measure.absolutelyContinuous_of_le hmap_le).trans
      (Measure.AbsolutelyContinuous.smul_left Measure.AbsolutelyContinuous.rfl _)
  have hΦs_aem : AEMeasurable Φ.symm (volume.restrict (Φ '' U)) :=
    (hΦs_c1.continuousOn.mono (hΦs_subK.trans hK_sub)).aemeasurable hVU_open.measurableSet
  have hw_push : w =ᵐ[volume.restrict (Φ '' U)] g := by
    have h1 := ae_comp_of_map_absolutelyContinuous hΦs_aem hmap_ac hw_ae
    filter_upwards [h1, ae_restrict_mem hVU_open.measurableSet] with y hy hyU
    obtain ⟨z, hz, rfl⟩ := hyU
    have hlr : Φ (Φ.symm (Φ z)) = Φ z := by rw [Φ.left_inv (hball_s (hb4_sub (hU_sub hz)))]
    simpa only [g, hlr] using hy
  have hG_push : G =ᵐ[volume.restrict (Φ '' U)] gradient g := by
    have h1 := ae_comp_of_map_absolutelyContinuous hΦs_aem hmap_ac hG_ae
    filter_upwards [h1, ae_restrict_mem hVU_open.measurableSet] with y hy hyU
    obtain ⟨z, hz, rfl⟩ := hyU
    rw [Φ.left_inv (hball_s (hb4_sub (hU_sub hz))), hgrad_chain z (hU_sub hz)] at hy
    obtain ⟨eL, heL⟩ := continuousLinearEquiv_of_det_ne_zero (hΦ_det z (hb4_sub (hU_sub hz)))
    apply ext_inner_right ℝ; intro v
    have h2 : ⟪(fderiv ℝ Φ z).adjoint (G (Φ z)), eL.symm v⟫_ℝ =
        ⟪(fderiv ℝ Φ z).adjoint (gradient g (Φ z)), eL.symm v⟫_ℝ := by rw [hy]
    rw [ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_left] at h2
    have hv : fderiv ℝ Φ z (eL.symm v) = v := by rw [← heL]; exact eL.apply_symm_apply v
    rwa [hv] at h2
  have hx₀_V4 : x₀ ∈ Φ '' ball z₀ (r₁ / 4) := ⟨z₀, mem_ball_self (by positivity), hΦ_z₀_eq⟩
  obtain ⟨ρ, hρ, hball_V4⟩ := Metric.isOpen_iff.1 hV4_open x₀ hx₀_V4
  have hsub_img : ball x₀ ρ ∩ S ⊆ Φ '' U := by
    intro y ⟨hyb, hyS⟩
    obtain ⟨z, hz4, rfl⟩ := hball_V4 hyb
    exact ⟨z, hS_mem z hz4 hyS, rfl⟩
  exact ⟨ρ, hρ, hg_c1.mono hball_V4, ae_restrict_of_ae_restrict_of_subset hsub_img hw_push,
    ae_restrict_of_ae_restrict_of_subset hsub_img hG_push, hgrad_chain⟩

private lemma eq_and_gradient_eq_at_of_eqOn_inter
    {U₁ U₂ S : Set (EuclideanSpace ℝ (Fin (m + 2)))}
    (hU₁ : IsOpen U₁) (hU₂ : IsOpen U₂) (hS : IsOpen S)
    {u v : EuclideanSpace ℝ (Fin (m + 2)) → ℝ}
    (hu : ContDiffOn ℝ 1 u U₁) (hv : ContDiffOn ℝ 1 v U₂)
    {x₀ : EuclideanSpace ℝ (Fin (m + 2))} (hx₁ : x₀ ∈ U₁) (hx₂ : x₀ ∈ U₂)
    (hx₀_cl : x₀ ∈ closure S)
    (heq : EqOn u v (U₁ ∩ U₂ ∩ S)) :
    u x₀ = v x₀ ∧ gradient u x₀ = gradient v x₀ := by
  have hx₀_cl_inter : x₀ ∈ closure (U₁ ∩ U₂ ∩ S) := by
    rw [_root_.mem_closure_iff]
    intro o ho hx₀o
    obtain ⟨y, hy_o, hy_S⟩ := _root_.mem_closure_iff.1 hx₀_cl (o ∩ (U₁ ∩ U₂))
      (ho.inter (hU₁.inter hU₂)) ⟨hx₀o, hx₁, hx₂⟩
    exact ⟨y, hy_o.1, ⟨hy_o.2, hy_S⟩⟩
  have hne : (𝓝[U₁ ∩ U₂ ∩ S] x₀).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hx₀_cl_inter
  have hu_at : ContinuousAt u x₀ := (hu.contDiffAt (hU₁.mem_nhds hx₁)).continuousAt
  have hv_at : ContinuousAt v x₀ := (hv.contDiffAt (hU₂.mem_nhds hx₂)).continuousAt
  have heq_val : u x₀ = v x₀ := by
    have h1 : Tendsto u (𝓝[U₁ ∩ U₂ ∩ S] x₀) (𝓝 (u x₀)) :=
      hu_at.tendsto.mono_left nhdsWithin_le_nhds
    have h2 : Tendsto v (𝓝[U₁ ∩ U₂ ∩ S] x₀) (𝓝 (v x₀)) :=
      hv_at.tendsto.mono_left nhdsWithin_le_nhds
    have h1' : Tendsto v (𝓝[U₁ ∩ U₂ ∩ S] x₀) (𝓝 (u x₀)) :=
      h1.congr' (Filter.eventually_of_mem self_mem_nhdsWithin heq)
    exact tendsto_nhds_unique h1' h2
  have hgu_at : ContinuousAt (gradient u) x₀ :=
    (InnerProductSpace.toDual ℝ _).symm.continuous.continuousAt.comp
      ((hu.continuousOn_fderiv_of_isOpen hU₁ le_rfl).continuousAt (hU₁.mem_nhds hx₁))
  have hgv_at : ContinuousAt (gradient v) x₀ :=
    (InnerProductSpace.toDual ℝ _).symm.continuous.continuousAt.comp
      ((hv.continuousOn_fderiv_of_isOpen hU₂ le_rfl).continuousAt (hU₂.mem_nhds hx₂))
  have hopen_inter : IsOpen (U₁ ∩ U₂ ∩ S) := (hU₁.inter hU₂).inter hS
  have heq_grad_on : EqOn (gradient u) (gradient v) (U₁ ∩ U₂ ∩ S) := fun y hy => by
    have hev : u =ᶠ[𝓝 y] v := Filter.eventually_of_mem (hopen_inter.mem_nhds hy) heq
    rw [gradient, gradient, hev.fderiv_eq]
  have heq_grad : gradient u x₀ = gradient v x₀ := by
    have h1 : Tendsto (gradient u) (𝓝[U₁ ∩ U₂ ∩ S] x₀) (𝓝 (gradient u x₀)) :=
      hgu_at.tendsto.mono_left nhdsWithin_le_nhds
    have h2 : Tendsto (gradient v) (𝓝[U₁ ∩ U₂ ∩ S] x₀) (𝓝 (gradient v x₀)) :=
      hgv_at.tendsto.mono_left nhdsWithin_le_nhds
    have h1' : Tendsto (gradient v) (𝓝[U₁ ∩ U₂ ∩ S] x₀) (𝓝 (gradient u x₀)) :=
      h1.congr' (Filter.eventually_of_mem self_mem_nhdsWithin heq_grad_on)
    exact tendsto_nhds_unique h1' h2
  exact ⟨heq_val, heq_grad⟩

end BasicHelpers

section LocalRepresentatives

variable {m : ℕ}

/-- Case 1: Local `C^{1,1/2}` representative at an interior point `x₀ ∈ cylSlab Ω R a`. -/
private lemma exists_local_c1_interior {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))}
    (hΩ : IsSmoothConnectedDomain Ω)
    {H : EuclideanSpace ℝ (Fin (m + 2)) → ℝ} (hH_cd : ContDiff ℝ 2 H)
    {f : ℝ → ℝ} (hf_cd : ContDiff ℝ 1 f)
    {R a : ℝ} {w : EuclideanSpace ℝ (Fin (m + 2)) → ℝ}
    {G : EuclideanSpace ℝ (Fin (m + 2)) → EuclideanSpace ℝ (Fin (m + 2))}
    (hw : IsWeakMixedCylCriticalPoint Ω R a H f w G)
    {x₀ : EuclideanSpace ℝ (Fin (m + 2))} (hx₀ : x₀ ∈ cylSlab Ω R a) :
    ∃ (ρ : ℝ) (g : EuclideanSpace ℝ (Fin (m + 2)) → ℝ) (K : ℝ≥0),
      0 < ρ ∧ ball x₀ ρ ⊆ cylSlab Ω R a ∧
      ContDiffOn ℝ 1 g (ball x₀ ρ) ∧
      w =ᵐ[volume.restrict (ball x₀ ρ ∩ cylSlab Ω R a)] g ∧
      G =ᵐ[volume.restrict (ball x₀ ρ ∩ cylSlab Ω R a)] gradient g ∧
      HolderOnWith K ((1 / 2 : ℝ).toNNReal) (gradient g) (ball x₀ ρ) := by
  have hS_open : IsOpen (cylSlab (n := m + 2) Ω R a) := by
    rw [cylSlab_def]; exact isOpen_cylSlice (n := m + 2) hΩ.isOpen isOpen_Ioo
  obtain ⟨r, hr, hball_S⟩ := Metric.isOpen_iff.1 hS_open x₀ hx₀
  obtain ⟨hw_lp, hG_lp, -, hw_range, -, -, -⟩ := isWeakMixedCylCriticalPoint_iff.1 hw
  obtain ⟨lam, Lam, Ka, -, -, hA_ell, hA_hol⟩ := scalar_exp_elliptic_and_holder hH_cd x₀ r
  obtain ⟨M, hM, hh_meas, hh_bdd⟩ :=
    rhs_exp_meas_and_bdd hH_cd hf_cd isOpen_ball hball_S Subset.rfl hw_lp hw_range
  obtain ⟨g, K, hg_c1, hwg, hGg, hK⟩ :=
    PaperLib.exists_contDiffOn_one_and_holder_gradient_of_raw isOpen_ball hr hM
      (show (0 : ℝ≥0) < (1 / 2 : ℝ).toNNReal by norm_num)
      (show (1 / 2 : ℝ).toNNReal < 1 by norm_num)
      Subset.rfl
      hA_ell hA_hol hh_meas hh_bdd
      (hw_lp.mono_measure (Measure.restrict_mono hball_S le_rfl))
      (hG_lp.mono_measure (Measure.restrict_mono hball_S le_rfl))
      (hasWeakFDerivOn_of_weak_cyl hΩ hw isOpen_ball hball_S)
      (fun φ hφ hφc hts => weighted_el_to_divergence_on_open hΩ hH_cd hf_cd hw
        hball_S hφ hφc hts)
  have hb4_S : ball x₀ (r / 4) ⊆ cylSlab Ω R a := (ball_subset_ball (by linarith)).trans hball_S
  have hinter : ball x₀ (r / 4) ∩ cylSlab Ω R a = ball x₀ (r / 4) := inter_eq_left.2 hb4_S
  rw [← hinter] at hwg hGg
  exact ⟨r / 4, g, K, by positivity, hb4_S, hg_c1, hwg, hGg, hK⟩

/-- Case 2L: Local `C¹` representative at a left-cap interior point (`y₀ ∈ Ω, s₀ = R`). -/
private lemma exists_local_c1_cap_left {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))}
    (hΩ : IsSmoothConnectedDomain Ω)
    {H : EuclideanSpace ℝ (Fin (m + 2)) → ℝ} (hH_cd : ContDiff ℝ 2 H)
    {f : ℝ → ℝ} (hf_cd : ContDiff ℝ 1 f)
    {R a : ℝ} (hRa : R < a) {w : EuclideanSpace ℝ (Fin (m + 2)) → ℝ}
    {G : EuclideanSpace ℝ (Fin (m + 2)) → EuclideanSpace ℝ (Fin (m + 2))}
    (hw : IsWeakMixedCylCriticalPoint Ω R a H f w G)
    {x₀ : EuclideanSpace ℝ (Fin (m + 2))}
    (hy₀ : cylCrossProj x₀ ∈ Ω) (hs₀ : axialCoord x₀ = R) :
    ∃ (ρ : ℝ) (g : EuclideanSpace ℝ (Fin (m + 2)) → ℝ),
      0 < ρ ∧ ContDiffOn ℝ 1 g (ball x₀ ρ) ∧
      w =ᵐ[volume.restrict (ball x₀ ρ ∩ cylSlab Ω R a)] g ∧
      G =ᵐ[volume.restrict (ball x₀ ρ ∩ cylSlab Ω R a)] gradient g ∧
      g x₀ = 0 := by
  have hn : 0 < m + 2 := by omega
  obtain ⟨r₁, hr₁, hball_Ω⟩ := Metric.isOpen_iff.1 hΩ.isOpen _ hy₀
  let r : ℝ := min r₁ ((a - R) / 2)
  have hr : 0 < r := lt_min hr₁ (by linarith)
  have hx₀0 : x₀ (0 : Fin (m + 2)) = R := by rw [← axialCoord_eq_coord0]; exact hs₀
  have hhalf_eq : ∀ ρ' : ℝ, ρ' ≤ r →
      {x ∈ ball x₀ ρ' | R < x (0 : Fin (m + 2))} = ball x₀ ρ' ∩ cylSlab Ω R a := by
    intro ρ' hρ'
    ext x
    simp only [mem_ofPred_eq, mem_inter_iff, mem_cylSlab_iff, mem_cylDomain_iff,
      axialCoord_eq_coord0]
    constructor
    · intro ⟨hxb, hx0⟩
      have hnorm : ‖x - x₀‖ < r := (mem_ball.1 hxb).trans_le hρ'
      obtain ⟨hcr_le, hax_le⟩ := norm_crossProj_and_axial_sub_le x x₀
      rw [hx₀0] at hax_le
      have hy_in : cylCrossProj x ∈ Ω := hball_Ω (by
        rw [mem_ball, dist_eq_norm]
        exact hcr_le.trans_lt (hnorm.trans_le (min_le_left _ _)))
      have hxa : x (0 : Fin (m + 2)) < a := by
        have h1 := (abs_lt.1 (hax_le.trans_lt (hnorm.trans_le (min_le_right _ _)))).2
        linarith
      exact ⟨hxb, ⟨hn, hy_in⟩, hx0, hxa⟩
    · intro ⟨hxb, _, hx0, _⟩; exact ⟨hxb, hx0⟩
  let Bp : Set (EuclideanSpace ℝ (Fin (m + 2))) := {x ∈ ball x₀ r | R < x (0 : Fin (m + 2))}
  have hBp_open : IsOpen Bp :=
    isOpen_ball.inter (isOpen_lt continuous_const
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (m + 2))).continuous)
  have hBp_sub : Bp ⊆ cylSlab Ω R a := by
    simp only [Bp, hhalf_eq r le_rfl]; exact inter_subset_right
  obtain ⟨hw_lp, hG_lp, -, hw_range, -, htrL, -⟩ := isWeakMixedCylCriticalPoint_iff.1 hw
  obtain ⟨lam, Lam, Ka, -, -, hA_ell, hA_hol⟩ := scalar_exp_elliptic_and_holder hH_cd x₀ r
  obtain ⟨M, hM, hh_meas, hh_bdd⟩ :=
    rhs_exp_meas_and_bdd hH_cd hf_cd hBp_open hBp_sub (fun _ h => h.1) hw_lp hw_range
  have htr : Tendsto (fun δ : ℝ =>
      δ⁻¹ * ∫ x in Bp ∩ {x | x (0 : Fin (m + 2)) < R + δ}, w x ^ 2) (𝓝[>] 0) (𝓝 0) := by
    refine squeeze_zero' ?_ ?_ htrL
    · filter_upwards [self_mem_nhdsWithin] with δ hδ
      have hmeas : MeasurableSet (Bp ∩ {x | x (0 : Fin (m + 2)) < R + δ}) :=
        hBp_open.measurableSet.inter (isOpen_lt
          (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (m + 2))).continuous
          continuous_const).measurableSet
      exact mul_nonneg (inv_nonneg.2 hδ.le) (setIntegral_nonneg hmeas fun _ _ => sq_nonneg _)
    · filter_upwards [Ioo_mem_nhdsGT (sub_pos.2 hRa)] with δ hδ
      have hsub1 : Bp ∩ {x | x (0 : Fin (m + 2)) < R + δ} ⊆ cylSlab Ω R (R + δ) := by
        intro x ⟨hxBp, hxδ⟩
        refine mem_cylSlab_iff.2 ⟨(mem_cylSlab_iff.1 (hBp_sub hxBp)).1, ?_⟩
        rw [axialCoord_eq_coord0]
        exact ⟨hxBp.2, hxδ⟩
      have hsub2 : cylSlab (n := m + 2) Ω R (R + δ) ⊆ cylSlab Ω R a := fun x hx => by
        obtain ⟨h1, h2, h3⟩ := mem_cylSlab_iff.1 hx
        exact mem_cylSlab_iff.2 ⟨h1, h2, h3.trans (by linarith [hδ.2])⟩
      have hint : IntegrableOn (fun x => w x ^ 2) (cylSlab Ω R (R + δ)) volume :=
        IntegrableOn.mono_set (MemLp.integrable_sq hw_lp) hsub2
      exact mul_le_mul_of_nonneg_left
        (setIntegral_mono_set hint (Eventually.of_forall fun _ => sq_nonneg _)
          hsub1.eventuallySubset)
        (inv_nonneg.2 hδ.1.le)
  obtain ⟨g, -, hg_c1, hwg, hGg, -, -, hg_dir⟩ :=
    exists_odd_c1_holder_of_halfBall_dirichlet (α := (1 / 2 : ℝ).toNNReal) hr hM
      (by norm_num) (by norm_num) (0 : Fin (m + 2)) hx₀0 hA_ell hA_hol
      (fun x _ j hj => scalar_exp_block_diag (Real.exp (-H x)) 0 j hj) hh_meas hh_bdd
      (hw_lp.mono_measure (Measure.restrict_mono hBp_sub le_rfl))
      (hG_lp.mono_measure (Measure.restrict_mono hBp_sub le_rfl))
      (hasWeakFDerivOn_of_weak_cyl hΩ hw hBp_open hBp_sub)
      (fun φ hφ hφc hts => weighted_el_to_divergence_on_open hΩ hH_cd hf_cd hw hBp_sub hφ hφc hts)
      htr
  rw [hhalf_eq (r / 4) (by linarith)] at hwg hGg
  exact ⟨r / 4, g, by positivity, hg_c1, hwg, hGg,
    hg_dir x₀ (mem_ball_self (by positivity)) hx₀0⟩

/-- Case 2R: Local `C¹` representative at a right-cap interior point (`y₀ ∈ Ω, s₀ = a`). -/
private lemma exists_local_c1_cap_right {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))}
    (hΩ : IsSmoothConnectedDomain Ω)
    {H : EuclideanSpace ℝ (Fin (m + 2)) → ℝ} (hH_cd : ContDiff ℝ 2 H)
    {f : ℝ → ℝ} (hf_cd : ContDiff ℝ 1 f)
    {R a : ℝ} (hRa : R < a) {w : EuclideanSpace ℝ (Fin (m + 2)) → ℝ}
    {G : EuclideanSpace ℝ (Fin (m + 2)) → EuclideanSpace ℝ (Fin (m + 2))}
    (hw : IsWeakMixedCylCriticalPoint Ω R a H f w G)
    {x₀ : EuclideanSpace ℝ (Fin (m + 2))}
    (hy₀ : cylCrossProj x₀ ∈ Ω) (hs₀ : axialCoord x₀ = a) :
    ∃ (ρ : ℝ) (g : EuclideanSpace ℝ (Fin (m + 2)) → ℝ),
      0 < ρ ∧ ContDiffOn ℝ 1 g (ball x₀ ρ) ∧
      w =ᵐ[volume.restrict (ball x₀ ρ ∩ cylSlab Ω R a)] g ∧
      G =ᵐ[volume.restrict (ball x₀ ρ ∩ cylSlab Ω R a)] gradient g ∧
      g x₀ = 1 := by
  have hn : 0 < m + 2 := by omega
  obtain ⟨r₁, hr₁, hball_Ω⟩ := Metric.isOpen_iff.1 hΩ.isOpen _ hy₀
  let r : ℝ := min r₁ ((a - R) / 2)
  have hr : 0 < r := lt_min hr₁ (by linarith)
  have hx₀0 : x₀ (0 : Fin (m + 2)) = a := by rw [← axialCoord_eq_coord0]; exact hs₀
  have hhalf_eq : ∀ ρ' : ℝ, ρ' ≤ r →
      {x ∈ ball x₀ ρ' | x (0 : Fin (m + 2)) < a} = ball x₀ ρ' ∩ cylSlab Ω R a := by
    intro ρ' hρ'
    ext x
    simp only [mem_ofPred_eq, mem_inter_iff, mem_cylSlab_iff, mem_cylDomain_iff,
      axialCoord_eq_coord0]
    constructor
    · intro ⟨hxb, hx0⟩
      have hnorm : ‖x - x₀‖ < r := (mem_ball.1 hxb).trans_le hρ'
      obtain ⟨hcr_le, hax_le⟩ := norm_crossProj_and_axial_sub_le x x₀
      rw [hx₀0] at hax_le
      have hy_in : cylCrossProj x ∈ Ω := hball_Ω (by
        rw [mem_ball, dist_eq_norm]
        exact hcr_le.trans_lt (hnorm.trans_le (min_le_left _ _)))
      have hxR : R < x (0 : Fin (m + 2)) := by
        have h1 := (abs_lt.1 (hax_le.trans_lt (hnorm.trans_le (min_le_right _ _)))).1
        linarith
      exact ⟨hxb, ⟨hn, hy_in⟩, hxR, hx0⟩
    · intro ⟨hxb, _, _, hx0⟩; exact ⟨hxb, hx0⟩
  let Bm : Set (EuclideanSpace ℝ (Fin (m + 2))) := {x ∈ ball x₀ r | x (0 : Fin (m + 2)) < a}
  have hBm_open : IsOpen Bm :=
    isOpen_ball.inter (isOpen_lt
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (m + 2))).continuous continuous_const)
  have hBm_sub : Bm ⊆ cylSlab Ω R a := by
    simp only [Bm, hhalf_eq r le_rfl]; exact inter_subset_right
  obtain ⟨hw_lp, hG_lp, -, hw_range, -, -, htrR⟩ := isWeakMixedCylCriticalPoint_iff.1 hw
  obtain ⟨lam, Lam, Ka, -, -, hA_ell, hA_hol⟩ := scalar_exp_elliptic_and_holder hH_cd x₀ r
  obtain ⟨M, hM, hh_meas, hh_bdd⟩ :=
    rhs_exp_meas_and_bdd hH_cd hf_cd hBm_open hBm_sub (fun _ h => h.1) hw_lp hw_range
  have : IsFiniteMeasure (volume.restrict (cylSlab (n := m + 2) Ω R a)) :=
    ⟨by simpa using volume_cylSlab_lt_top hΩ R a⟩
  have hw1_lp : MemLp (fun x => w x - 1) 2 (volume.restrict (cylSlab Ω R a)) :=
    hw_lp.sub (memLp_const 1)
  have htr : Tendsto (fun δ : ℝ =>
      δ⁻¹ * ∫ x in Bm ∩ {x | a - δ < x (0 : Fin (m + 2))}, (w x - 1) ^ 2) (𝓝[>] 0) (𝓝 0) := by
    refine squeeze_zero' ?_ ?_ htrR
    · filter_upwards [self_mem_nhdsWithin] with δ hδ
      have hmeas : MeasurableSet (Bm ∩ {x | a - δ < x (0 : Fin (m + 2))}) :=
        hBm_open.measurableSet.inter (isOpen_lt continuous_const
          (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (m + 2))).continuous).measurableSet
      exact mul_nonneg (inv_nonneg.2 hδ.le) (setIntegral_nonneg hmeas fun _ _ => sq_nonneg _)
    · filter_upwards [Ioo_mem_nhdsGT (sub_pos.2 hRa)] with δ hδ
      have hsub1 : Bm ∩ {x | a - δ < x (0 : Fin (m + 2))} ⊆ cylSlab Ω (a - δ) a := by
        intro x ⟨hxBm, hxδ⟩
        refine mem_cylSlab_iff.2 ⟨(mem_cylSlab_iff.1 (hBm_sub hxBm)).1, ?_⟩
        rw [axialCoord_eq_coord0]
        exact ⟨hxδ, hxBm.2⟩
      have hsub2 : cylSlab (n := m + 2) Ω (a - δ) a ⊆ cylSlab Ω R a := fun x hx => by
        obtain ⟨h1, h2, h3⟩ := mem_cylSlab_iff.1 hx
        exact mem_cylSlab_iff.2 ⟨h1, (by linarith [hδ.2] : R < a - δ).trans h2, h3⟩
      have hint : IntegrableOn (fun x => (w x - 1) ^ 2) (cylSlab Ω (a - δ) a) volume :=
        IntegrableOn.mono_set (MemLp.integrable_sq hw1_lp) hsub2
      exact mul_le_mul_of_nonneg_left
        (setIntegral_mono_set hint (Eventually.of_forall fun _ => sq_nonneg _)
          hsub1.eventuallySubset)
        (inv_nonneg.2 hδ.1.le)
  obtain ⟨g, -, hg_c1, hwg, hGg, -, hg_dir⟩ :=
    exists_odd_c1_holder_of_halfBall_dirichlet_right (α := (1 / 2 : ℝ).toNNReal) hr hM
      (by norm_num) (by norm_num) (0 : Fin (m + 2)) hx₀0 1 hA_ell hA_hol
      (fun x _ j hj => scalar_exp_block_diag (Real.exp (-H x)) 0 j hj) hh_meas hh_bdd
      (hw_lp.mono_measure (Measure.restrict_mono hBm_sub le_rfl))
      (hG_lp.mono_measure (Measure.restrict_mono hBm_sub le_rfl))
      (hasWeakFDerivOn_of_weak_cyl hΩ hw hBm_open hBm_sub)
      (fun φ hφ hφc hts => weighted_el_to_divergence_on_open hΩ hH_cd hf_cd hw hBm_sub hφ hφc hts)
      htr
  rw [hhalf_eq (r / 4) (by linarith)] at hwg hGg
  exact ⟨r / 4, g, by positivity, hg_c1, hwg, hGg,
    hg_dir x₀ (mem_ball_self (by positivity)) hx₀0⟩

/-- Case 3: Local `C¹` representative at a lateral Neumann point (`y₀ ∈ frontier Ω, R < s₀ < a`). -/
private lemma exists_local_c1_lateral {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))}
    (hΩ : IsSmoothConnectedDomain Ω)
    {H : EuclideanSpace ℝ (Fin (m + 2)) → ℝ} (hH_cd : ContDiff ℝ 2 H)
    {f : ℝ → ℝ} (hf_cd : ContDiff ℝ 1 f)
    {R a : ℝ} (hRa : R < a) {w : EuclideanSpace ℝ (Fin (m + 2)) → ℝ}
    {G : EuclideanSpace ℝ (Fin (m + 2)) → EuclideanSpace ℝ (Fin (m + 2))}
    (hw : IsWeakMixedCylCriticalPoint Ω R a H f w G)
    {x₀ : EuclideanSpace ℝ (Fin (m + 2))}
    (hy₀ : cylCrossProj x₀ ∈ frontier Ω) (hRx₀ : R < axialCoord x₀) (hx₀a : axialCoord x₀ < a) :
    ∃ (ρ : ℝ) (g : EuclideanSpace ℝ (Fin (m + 2)) → ℝ),
      0 < ρ ∧ ContDiffOn ℝ 1 g (ball x₀ ρ) ∧
      w =ᵐ[volume.restrict (ball x₀ ρ ∩ cylSlab Ω R a)] g ∧
      G =ᵐ[volume.restrict (ball x₀ ρ ∩ cylSlab Ω R a)] gradient g ∧
      (∀ ν' : EuclideanSpace ℝ (Fin (m + 1)),
        HasInwardUnitNormalAt Ω ν' (cylCrossProj x₀) →
        ⟪gradient g x₀, cylLiftNormal ν'⟫_ℝ = 0) := by
  have hn : 0 < m + 2 := by omega
  let s₀ : ℝ := axialCoord x₀
  let z₀ : EuclideanSpace ℝ (Fin (m + 2)) := cylCoordInsert 0 s₀
  obtain ⟨Φ, ν₀, r₀, hr₀, hΦ_z₀, hball_s, hΦ_cd, hΦs_cd, hΦ_det, hΦ_ax, -, hΦ_dom, -,
    hΦ_orth0, hΦ_orth1, hΦ_e1, -, huniq⟩ :=
    exists_cylBoundaryChart hΩ.isSmoothBoundedDomain hy₀ s₀
  have hΦ_z₀_eq : Φ z₀ = x₀ := by
    rw [hΦ_z₀]; exact cylCoordInsert_cylCrossProj_axialCoord hn x₀
  let r₁ : ℝ := min (r₀ / 2) (min ((s₀ - R) / 2) ((a - s₀) / 2))
  have hr₁ : 0 < r₁ := lt_min (by positivity) (lt_min (by linarith) (by linarith))
  have hr₁₀ : r₁ < r₀ := (min_le_left _ _).trans_lt (by linarith)
  have hz₀_0 : z₀ (0 : Fin (m + 2)) = s₀ := cylCoordInsert_zero_coord0 s₀
  have hz₀_1 : z₀ (1 : Fin (m + 2)) = 0 := cylCoordInsert_zero_coord1 s₀
  obtain ⟨lam, Lam, M, Ka, hU_open, -, -, hM_nn, hA_ell, hA_hol, -, -, hA_bd1,
    hwtilde_lp, hGtilde_lp, hwtilde_weak, hhtilde_meas, hhtilde_bdd, hweak_pde, -, -⟩ :=
    pullback_weak_cyl_critical_point hΩ hH_cd hf_cd hRa hw hr₁ hr₁₀ hball_s hΦ_cd hΦs_cd
      hΦ_det hΦ_ax hΦ_dom hΦ_orth0 hΦ_orth1
  have hUs_eq : ball z₀ r₁ ∩ {z | 0 < z 1 ∧ R < z 0 ∧ z 0 < a} =
      {z ∈ ball z₀ r₁ | 0 < z (1 : Fin (m + 2))} := by
    ext z
    simp only [mem_inter_iff, mem_ofPred_eq]
    constructor
    · intro ⟨h1, h2, _, _⟩; exact ⟨h1, h2⟩
    · intro ⟨h1, h2⟩
      have h0 : |z 0 - s₀| < r₁ := by
        rw [← hz₀_0, ← PiLp.sub_apply]
        exact (PiLp.norm_apply_le (z - z₀) 0).trans_lt (by simpa [mem_ball, dist_eq_norm] using h1)
      have hle1 : r₁ ≤ (s₀ - R) / 2 := (min_le_right _ _).trans (min_le_left _ _)
      have hle2 : r₁ ≤ (a - s₀) / 2 := (min_le_right _ _).trans (min_le_right _ _)
      have habs := abs_lt.1 h0
      exact ⟨h1, h2, by linarith, by linarith⟩
  have hBp_open : IsOpen {z ∈ ball z₀ r₁ | 0 < z (1 : Fin (m + 2))} :=
    isOpen_ball.inter (isOpen_lt continuous_const
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin (m + 2))).continuous)
  have hweak' : HasWeakFDerivOn volume
      ⟨{z ∈ ball z₀ r₁ | 0 < z (1 : Fin (m + 2))}, hBp_open⟩
      (fun z => w (Φ z)) (fun z => innerSL ℝ ((fderiv ℝ Φ z).adjoint (G (Φ z)))) := by
    have heq_o : (⟨ball z₀ r₁ ∩ {z | 0 < z 1 ∧ R < z 0 ∧ z 0 < a}, hU_open⟩ :
        TopologicalSpace.Opens _) = ⟨{z ∈ ball z₀ r₁ | 0 < z 1}, hBp_open⟩ :=
      TopologicalSpace.Opens.ext hUs_eq
    rwa [← heq_o]
  rw [hUs_eq] at hwtilde_lp hGtilde_lp hhtilde_meas hhtilde_bdd hweak_pde
  have hpde' : ∀ ψ : EuclideanSpace ℝ (Fin (m + 2)) → ℝ,
      ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ ball z₀ r₁ →
      ∫ z in {z ∈ ball z₀ r₁ | 0 < z 1},
        matrixBilinearForm (pullbackPrincipal Φ (fun y => Real.exp (-H y) • 1) z)
          (gradient ψ z) ((fderiv ℝ Φ z).adjoint (G (Φ z))) =
      ∫ z in {z ∈ ball z₀ r₁ | 0 < z 1},
        pullbackDensity Φ (fun y => f (w y) * Real.exp (-H y)) z * ψ z := by
    intro ψ hψ hψc hts
    refine hweak_pde ψ hψ hψc hts ⟨min ((s₀ - R) / 4) ((a - s₀) / 4),
      lt_min (by linarith) (by linarith), fun z hz hz_m => ?_⟩
    exfalso
    have h0 : |z 0 - s₀| < r₁ := by
      rw [← hz₀_0, ← PiLp.sub_apply]
      exact (PiLp.norm_apply_le (z - z₀) 0).trans_lt (by simpa [mem_ball, dist_eq_norm] using hz.1)
    have hle1 : r₁ ≤ (s₀ - R) / 2 := (min_le_right _ _).trans (min_le_left _ _)
    have hle2 : r₁ ≤ (a - s₀) / 2 := (min_le_right _ _).trans (min_le_right _ _)
    have habs := abs_lt.1 h0
    rcases hz_m with hL | hR
    · linarith [min_le_left ((s₀ - R) / 4) ((a - s₀) / 4)]
    · linarith [min_le_right ((s₀ - R) / 4) ((a - s₀) / 4)]
  obtain ⟨gtilde, -, hgtilde_c1, hwg_t, hGg_t, -, -, hgtilde_neu⟩ :=
    exists_even_c1_holder_of_halfBall_neumann hr₁ hM_nn (1 : Fin (m + 2)) hz₀_1
      hA_ell hA_hol hA_bd1 hhtilde_meas hhtilde_bdd hwtilde_lp hGtilde_lp hweak' hpde'
  let U4 : Set (EuclideanSpace ℝ (Fin (m + 2))) := {z ∈ ball z₀ (r₁ / 4) | 0 < z 1}
  have hU4_open : IsOpen U4 :=
    isOpen_ball.inter (isOpen_lt continuous_const
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin (m + 2))).continuous)
  obtain ⟨ρ, hρ, hg_c1, hw_ae, hG_ae, hgrad_chain⟩ :=
    pushforward_c1_ae_eq hr₁ hr₁₀ hΦ_z₀_eq hball_s hΦ_cd hΦs_cd hΦ_det hU4_open (fun _ h => h.1)
      (S := cylSlab Ω R a) (fun z hz4 hyS =>
        ⟨hz4, (hΦ_dom z ((ball_subset_ball (by linarith)) hz4)).1 (mem_cylSlab_iff.1 hyS).1⟩)
      hgtilde_c1 hwg_t hGg_t
  refine ⟨ρ, fun y => gtilde (Φ.symm y), hρ, hg_c1, hw_ae, hG_ae, fun ν' hν' => ?_⟩
  rw [huniq ν' hν', ← hΦ_e1, ← hΦ_z₀_eq, ← ContinuousLinearMap.adjoint_inner_left,
    ← hgrad_chain z₀ (mem_ball_self (by positivity)), EuclideanSpace.inner_single_right,
    RCLike.conj_to_real, one_mul]
  exact hgtilde_neu z₀ (mem_ball_self (by positivity)) hz₀_1

/-- Case 4L: Local `C¹` representative at a 90° left corner (`y₀ ∈ frontier Ω, s₀ = R`). -/
private lemma exists_local_c1_corner_left {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))}
    (hΩ : IsSmoothConnectedDomain Ω)
    {H : EuclideanSpace ℝ (Fin (m + 2)) → ℝ} (hH_cd : ContDiff ℝ 2 H)
    {f : ℝ → ℝ} (hf_cd : ContDiff ℝ 1 f)
    {R a : ℝ} (hRa : R < a) {w : EuclideanSpace ℝ (Fin (m + 2)) → ℝ}
    {G : EuclideanSpace ℝ (Fin (m + 2)) → EuclideanSpace ℝ (Fin (m + 2))}
    (hw : IsWeakMixedCylCriticalPoint Ω R a H f w G)
    {x₀ : EuclideanSpace ℝ (Fin (m + 2))}
    (hy₀ : cylCrossProj x₀ ∈ frontier Ω) (hs₀ : axialCoord x₀ = R) :
    ∃ (ρ : ℝ) (g : EuclideanSpace ℝ (Fin (m + 2)) → ℝ),
      0 < ρ ∧ ContDiffOn ℝ 1 g (ball x₀ ρ) ∧
      w =ᵐ[volume.restrict (ball x₀ ρ ∩ cylSlab Ω R a)] g ∧
      G =ᵐ[volume.restrict (ball x₀ ρ ∩ cylSlab Ω R a)] gradient g ∧
      g x₀ = 0 := by
  have hn : 0 < m + 2 := by omega
  let z₀ : EuclideanSpace ℝ (Fin (m + 2)) := cylCoordInsert 0 R
  obtain ⟨Φ, -, r₀, hr₀, hΦ_z₀, hball_s, hΦ_cd, hΦs_cd, hΦ_det, hΦ_ax, -, hΦ_dom, -,
    hΦ_orth0, hΦ_orth1, -, -, -⟩ :=
    exists_cylBoundaryChart hΩ.isSmoothBoundedDomain hy₀ R
  have hΦ_z₀_eq : Φ z₀ = x₀ := by
    rw [hΦ_z₀, ← hs₀]; exact cylCoordInsert_cylCrossProj_axialCoord hn x₀
  let r₁ : ℝ := min (r₀ / 2) ((a - R) / 2)
  have hr₁ : 0 < r₁ := lt_min (by positivity) (by linarith)
  have hr₁₀ : r₁ < r₀ := (min_le_left _ _).trans_lt (by linarith)
  have hz₀_0 : z₀ (0 : Fin (m + 2)) = R := cylCoordInsert_zero_coord0 R
  have hz₀_1 : z₀ (1 : Fin (m + 2)) = 0 := cylCoordInsert_zero_coord1 R
  obtain ⟨lam, Lam, M, Ka, hU_open, -, -, hM_nn, hA_ell, hA_hol, -, hA_bd0, hA_bd1,
    hwtilde_lp, hGtilde_lp, hwtilde_weak, hhtilde_meas, hhtilde_bdd, hweak_pde, htrL, -⟩ :=
    pullback_weak_cyl_critical_point hΩ hH_cd hf_cd hRa hw hr₁ hr₁₀ hball_s hΦ_cd hΦs_cd
      hΦ_det hΦ_ax hΦ_dom hΦ_orth0 hΦ_orth1
  have hUs_eq : ball z₀ r₁ ∩ {z | 0 < z 1 ∧ R < z 0 ∧ z 0 < a} =
      {z ∈ ball z₀ r₁ | 0 < z (1 : Fin (m + 2)) ∧ R < z (0 : Fin (m + 2))} := by
    ext z
    simp only [mem_inter_iff, mem_ofPred_eq]
    constructor
    · intro ⟨h1, h2, h3, _⟩; exact ⟨h1, h2, h3⟩
    · intro ⟨h1, h2, h3⟩
      have h0 : |z 0 - R| < r₁ := by
        rw [← hz₀_0, ← PiLp.sub_apply]
        exact (PiLp.norm_apply_le (z - z₀) 0).trans_lt (by simpa [mem_ball, dist_eq_norm] using h1)
      have habs := abs_lt.1 h0
      exact ⟨h1, h2, h3, by linarith [min_le_right (r₀ / 2) ((a - R) / 2)]⟩
  have hQp_open : IsOpen {z ∈ ball z₀ r₁ | 0 < z (1 : Fin (m + 2)) ∧ R < z (0 : Fin (m + 2))} :=
    isOpen_ball.inter ((isOpen_lt continuous_const
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin (m + 2))).continuous).inter
      (isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (m + 2))).continuous))
  have hweak' : HasWeakFDerivOn volume
      ⟨{z ∈ ball z₀ r₁ | 0 < z (1 : Fin (m + 2)) ∧ R < z (0 : Fin (m + 2))}, hQp_open⟩
      (fun z => w (Φ z)) (fun z => innerSL ℝ ((fderiv ℝ Φ z).adjoint (G (Φ z)))) := by
    have heq_o : (⟨ball z₀ r₁ ∩ {z | 0 < z 1 ∧ R < z 0 ∧ z 0 < a}, hU_open⟩ :
        TopologicalSpace.Opens _) = ⟨{z ∈ ball z₀ r₁ | 0 < z 1 ∧ R < z 0}, hQp_open⟩ :=
      TopologicalSpace.Opens.ext hUs_eq
    rwa [← heq_o]
  rw [hUs_eq] at hwtilde_lp hGtilde_lp hhtilde_meas hhtilde_bdd hweak_pde htrL
  have hpde' : ∀ ψ : EuclideanSpace ℝ (Fin (m + 2)) → ℝ,
      ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ {z ∈ ball z₀ r₁ | R < z 0} →
      ∫ z in {z ∈ ball z₀ r₁ | 0 < z 1 ∧ R < z 0},
        matrixBilinearForm (pullbackPrincipal Φ (fun y => Real.exp (-H y) • 1) z)
          (gradient ψ z) ((fderiv ℝ Φ z).adjoint (G (Φ z))) =
      ∫ z in {z ∈ ball z₀ r₁ | 0 < z 1 ∧ R < z 0},
        pullbackDensity Φ (fun y => f (w y) * Real.exp (-H y)) z * ψ z := by
    intro ψ hψ hψc hts
    have hts_ball : tsupport ψ ⊆ ball z₀ r₁ := hts.trans fun _ h => h.1
    refine hweak_pde ψ hψ hψc hts_ball ?_
    rcases (tsupport ψ).eq_empty_or_nonempty with hemp | hne
    · refine ⟨1, one_pos, fun z _ _ => ?_⟩
      by_contra hne0; have := subset_tsupport ψ hne0; rw [hemp] at this; exact this
    · obtain ⟨z₁, hz₁_ts, hz₁_min⟩ := hψc.exists_isMinOn hne
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (m + 2))).continuous.continuousOn
      have hR_lt : R < z₁ 0 := (hts hz₁_ts).2
      let ε : ℝ := min ((z₁ 0 - R) / 2) ((a - R) / 4)
      refine ⟨ε, lt_min (by linarith) (by linarith), fun z hz hz_m => ?_⟩
      by_contra hne0
      have hz_ts : z ∈ tsupport ψ := subset_tsupport ψ hne0
      have hge : z₁ 0 ≤ z 0 := hz₁_min hz_ts
      have h0 : |z 0 - R| < r₁ := by
        rw [← hz₀_0, ← PiLp.sub_apply]
        exact (PiLp.norm_apply_le (z - z₀) 0).trans_lt
          (by simpa [mem_ball, dist_eq_norm] using hz.1)
      have habs := abs_lt.1 h0
      rcases hz_m with hL | hR
      · linarith [min_le_left ((z₁ 0 - R) / 2) ((a - R) / 4)]
      · linarith [min_le_right ((z₁ 0 - R) / 2) ((a - R) / 4),
          min_le_right (r₀ / 2) ((a - R) / 2)]
  have h10 : (1 : Fin (m + 2)) ≠ 0 := by intro h; have := congrArg Fin.val h; simp at this
  obtain ⟨gtilde, -, hgtilde_c1, hwg_t, hGg_t, -, hgtilde_dir, -⟩ :=
    exists_corner_c1_holder_of_quarterBall hr₁ hM_nn h10 hz₀_1 hz₀_0
      hA_ell hA_hol hA_bd1 hA_bd0 hhtilde_meas hhtilde_bdd hwtilde_lp hGtilde_lp
      hweak' hpde' htrL
  let U4 : Set (EuclideanSpace ℝ (Fin (m + 2))) := {z ∈ ball z₀ (r₁ / 4) | 0 < z 1 ∧ R < z 0}
  have hU4_open : IsOpen U4 :=
    isOpen_ball.inter ((isOpen_lt continuous_const
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin (m + 2))).continuous).inter
      (isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (m + 2))).continuous))
  obtain ⟨ρ, hρ, hg_c1, hw_ae, hG_ae, -⟩ :=
    pushforward_c1_ae_eq hr₁ hr₁₀ hΦ_z₀_eq hball_s hΦ_cd hΦs_cd hΦ_det hU4_open (fun _ h => h.1)
      (S := cylSlab Ω R a) (fun z hz4 hyS => by
        have hzr₀ : z ∈ ball z₀ r₀ := (ball_subset_ball (by linarith)) hz4
        obtain ⟨hy_dom, hy_lo, -⟩ := mem_cylSlab_iff.1 hyS
        rw [hΦ_ax z hzr₀, axialCoord_eq_coord0] at hy_lo
        exact ⟨hz4, (hΦ_dom z hzr₀).1 hy_dom, hy_lo⟩)
      hgtilde_c1 hwg_t hGg_t
  refine ⟨ρ, fun y => gtilde (Φ.symm y), hρ, hg_c1, hw_ae, hG_ae, ?_⟩
  dsimp only
  rw [← hΦ_z₀_eq, Φ.left_inv (hball_s (mem_ball_self hr₀))]
  exact hgtilde_dir z₀ (mem_ball_self (by positivity)) hz₀_0

/-- Case 4R: Local `C¹` representative at a 90° right corner (`y₀ ∈ frontier Ω, s₀ = a`). -/
private lemma exists_local_c1_corner_right {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))}
    (hΩ : IsSmoothConnectedDomain Ω)
    {H : EuclideanSpace ℝ (Fin (m + 2)) → ℝ} (hH_cd : ContDiff ℝ 2 H)
    {f : ℝ → ℝ} (hf_cd : ContDiff ℝ 1 f)
    {R a : ℝ} (hRa : R < a) {w : EuclideanSpace ℝ (Fin (m + 2)) → ℝ}
    {G : EuclideanSpace ℝ (Fin (m + 2)) → EuclideanSpace ℝ (Fin (m + 2))}
    (hw : IsWeakMixedCylCriticalPoint Ω R a H f w G)
    {x₀ : EuclideanSpace ℝ (Fin (m + 2))}
    (hy₀ : cylCrossProj x₀ ∈ frontier Ω) (hs₀ : axialCoord x₀ = a) :
    ∃ (ρ : ℝ) (g : EuclideanSpace ℝ (Fin (m + 2)) → ℝ),
      0 < ρ ∧ ContDiffOn ℝ 1 g (ball x₀ ρ) ∧
      w =ᵐ[volume.restrict (ball x₀ ρ ∩ cylSlab Ω R a)] g ∧
      G =ᵐ[volume.restrict (ball x₀ ρ ∩ cylSlab Ω R a)] gradient g ∧
      g x₀ = 1 := by
  have hn : 0 < m + 2 := by omega
  let z₀ : EuclideanSpace ℝ (Fin (m + 2)) := cylCoordInsert 0 a
  obtain ⟨Φ, -, r₀, hr₀, hΦ_z₀, hball_s, hΦ_cd, hΦs_cd, hΦ_det, hΦ_ax, -, hΦ_dom, -,
    hΦ_orth0, hΦ_orth1, -, -, -⟩ :=
    exists_cylBoundaryChart hΩ.isSmoothBoundedDomain hy₀ a
  have hΦ_z₀_eq : Φ z₀ = x₀ := by
    rw [hΦ_z₀, ← hs₀]; exact cylCoordInsert_cylCrossProj_axialCoord hn x₀
  let r₁ : ℝ := min (r₀ / 2) ((a - R) / 2)
  have hr₁ : 0 < r₁ := lt_min (by positivity) (by linarith)
  have hr₁₀ : r₁ < r₀ := (min_le_left _ _).trans_lt (by linarith)
  have hz₀_0 : z₀ (0 : Fin (m + 2)) = a := cylCoordInsert_zero_coord0 a
  have hz₀_1 : z₀ (1 : Fin (m + 2)) = 0 := cylCoordInsert_zero_coord1 a
  obtain ⟨lam, Lam, M, Ka, hU_open, -, -, hM_nn, hA_ell, hA_hol, -, hA_bd0, hA_bd1,
    hwtilde_lp, hGtilde_lp, hwtilde_weak, hhtilde_meas, hhtilde_bdd, hweak_pde, -, htrR⟩ :=
    pullback_weak_cyl_critical_point hΩ hH_cd hf_cd hRa hw hr₁ hr₁₀ hball_s hΦ_cd hΦs_cd
      hΦ_det hΦ_ax hΦ_dom hΦ_orth0 hΦ_orth1
  have hUs_eq : ball z₀ r₁ ∩ {z | 0 < z 1 ∧ R < z 0 ∧ z 0 < a} =
      {z ∈ ball z₀ r₁ | 0 < z (1 : Fin (m + 2)) ∧ z (0 : Fin (m + 2)) < a} := by
    ext z
    simp only [mem_inter_iff, mem_ofPred_eq]
    constructor
    · intro ⟨h1, h2, _, h4⟩; exact ⟨h1, h2, h4⟩
    · intro ⟨h1, h2, h4⟩
      have h0 : |z 0 - a| < r₁ := by
        rw [← hz₀_0, ← PiLp.sub_apply]
        exact (PiLp.norm_apply_le (z - z₀) 0).trans_lt (by simpa [mem_ball, dist_eq_norm] using h1)
      have habs := abs_lt.1 h0
      exact ⟨h1, h2, by linarith [min_le_right (r₀ / 2) ((a - R) / 2)], h4⟩
  have hQm_open : IsOpen {z ∈ ball z₀ r₁ | 0 < z (1 : Fin (m + 2)) ∧ z (0 : Fin (m + 2)) < a} :=
    isOpen_ball.inter ((isOpen_lt continuous_const
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin (m + 2))).continuous).inter
      (isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (m + 2))).continuous continuous_const))
  have hweak' : HasWeakFDerivOn volume
      ⟨{z ∈ ball z₀ r₁ | 0 < z (1 : Fin (m + 2)) ∧ z (0 : Fin (m + 2)) < a}, hQm_open⟩
      (fun z => w (Φ z)) (fun z => innerSL ℝ ((fderiv ℝ Φ z).adjoint (G (Φ z)))) := by
    have heq_o : (⟨ball z₀ r₁ ∩ {z | 0 < z 1 ∧ R < z 0 ∧ z 0 < a}, hU_open⟩ :
        TopologicalSpace.Opens _) = ⟨{z ∈ ball z₀ r₁ | 0 < z 1 ∧ z 0 < a}, hQm_open⟩ :=
      TopologicalSpace.Opens.ext hUs_eq
    rwa [← heq_o]
  rw [hUs_eq] at hwtilde_lp hGtilde_lp hhtilde_meas hhtilde_bdd hweak_pde htrR
  have hpde' : ∀ ψ : EuclideanSpace ℝ (Fin (m + 2)) → ℝ,
      ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ {z ∈ ball z₀ r₁ | z 0 < a} →
      ∫ z in {z ∈ ball z₀ r₁ | 0 < z 1 ∧ z 0 < a},
        matrixBilinearForm (pullbackPrincipal Φ (fun y => Real.exp (-H y) • 1) z)
          (gradient ψ z) ((fderiv ℝ Φ z).adjoint (G (Φ z))) =
      ∫ z in {z ∈ ball z₀ r₁ | 0 < z 1 ∧ z 0 < a},
        pullbackDensity Φ (fun y => f (w y) * Real.exp (-H y)) z * ψ z := by
    intro ψ hψ hψc hts
    have hts_ball : tsupport ψ ⊆ ball z₀ r₁ := hts.trans fun _ h => h.1
    refine hweak_pde ψ hψ hψc hts_ball ?_
    rcases (tsupport ψ).eq_empty_or_nonempty with hemp | hne
    · refine ⟨1, one_pos, fun z _ _ => ?_⟩
      by_contra hne0; have := subset_tsupport ψ hne0; rw [hemp] at this; exact this
    · obtain ⟨z₂, hz₂_ts, hz₂_max⟩ := hψc.exists_isMaxOn hne
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (m + 2))).continuous.continuousOn
      have hlt_a : z₂ 0 < a := (hts hz₂_ts).2
      let ε : ℝ := min ((a - z₂ 0) / 2) ((a - R) / 4)
      refine ⟨ε, lt_min (by linarith) (by linarith), fun z hz hz_m => ?_⟩
      by_contra hne0
      have hz_ts : z ∈ tsupport ψ := subset_tsupport ψ hne0
      have hle : z 0 ≤ z₂ 0 := hz₂_max hz_ts
      have h0 : |z 0 - a| < r₁ := by
        rw [← hz₀_0, ← PiLp.sub_apply]
        exact (PiLp.norm_apply_le (z - z₀) 0).trans_lt
          (by simpa [mem_ball, dist_eq_norm] using hz.1)
      have habs := abs_lt.1 h0
      rcases hz_m with hL | hR
      · linarith [min_le_right ((a - z₂ 0) / 2) ((a - R) / 4),
          min_le_right (r₀ / 2) ((a - R) / 2)]
      · linarith [min_le_left ((a - z₂ 0) / 2) ((a - R) / 4)]
  have h10 : (1 : Fin (m + 2)) ≠ 0 := by intro h; have := congrArg Fin.val h; simp at this
  obtain ⟨gtilde, -, hgtilde_c1, hwg_t, hGg_t, -, hgtilde_dir, -⟩ :=
    exists_corner_c1_holder_of_quarterBall_right hr₁ hM_nn h10 hz₀_1 hz₀_0
      hA_ell hA_hol hA_bd1 hA_bd0 hhtilde_meas hhtilde_bdd hwtilde_lp hGtilde_lp
      hweak' hpde' htrR
  let U4 : Set (EuclideanSpace ℝ (Fin (m + 2))) := {z ∈ ball z₀ (r₁ / 4) | 0 < z 1 ∧ z 0 < a}
  have hU4_open : IsOpen U4 :=
    isOpen_ball.inter ((isOpen_lt continuous_const
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin (m + 2))).continuous).inter
      (isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (m + 2))).continuous continuous_const))
  obtain ⟨ρ, hρ, hg_c1, hw_ae, hG_ae, -⟩ :=
    pushforward_c1_ae_eq hr₁ hr₁₀ hΦ_z₀_eq hball_s hΦ_cd hΦs_cd hΦ_det hU4_open (fun _ h => h.1)
      (S := cylSlab Ω R a) (fun z hz4 hyS => by
        have hzr₀ : z ∈ ball z₀ r₀ := (ball_subset_ball (by linarith)) hz4
        obtain ⟨hy_dom, -, hy_hi⟩ := mem_cylSlab_iff.1 hyS
        rw [hΦ_ax z hzr₀, axialCoord_eq_coord0] at hy_hi
        exact ⟨hz4, (hΦ_dom z hzr₀).1 hy_dom, hy_hi⟩)
      hgtilde_c1 hwg_t hGg_t
  refine ⟨ρ, fun y => gtilde (Φ.symm y), hρ, hg_c1, hw_ae, hG_ae, ?_⟩
  dsimp only
  rw [← hΦ_z₀_eq, Φ.left_inv (hball_s (mem_ball_self hr₀))]
  exact hgtilde_dir z₀ (mem_ball_self (by positivity)) hz₀_0

/-- Unified local `C¹` representative at any point of `closure (cylSlab Ω R a)`. -/
private lemma exists_local_c1_on_closure {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))}
    (hΩ : IsSmoothConnectedDomain Ω)
    {H : EuclideanSpace ℝ (Fin (m + 2)) → ℝ} (hH_cd : ContDiff ℝ 2 H)
    {f : ℝ → ℝ} (hf_cd : ContDiff ℝ 1 f)
    {R a : ℝ} (hRa : R < a) {w : EuclideanSpace ℝ (Fin (m + 2)) → ℝ}
    {G : EuclideanSpace ℝ (Fin (m + 2)) → EuclideanSpace ℝ (Fin (m + 2))}
    (hw : IsWeakMixedCylCriticalPoint Ω R a H f w G)
    {x₀ : EuclideanSpace ℝ (Fin (m + 2))} (hx₀ : x₀ ∈ closure (cylSlab Ω R a)) :
    ∃ (ρ : ℝ) (g : EuclideanSpace ℝ (Fin (m + 2)) → ℝ),
      0 < ρ ∧ ContDiffOn ℝ 1 g (ball x₀ ρ) ∧
      w =ᵐ[volume.restrict (ball x₀ ρ ∩ cylSlab Ω R a)] g ∧
      G =ᵐ[volume.restrict (ball x₀ ρ ∩ cylSlab Ω R a)] gradient g := by
  have hn : 0 < m + 2 := by omega
  rw [closure_cylSlab hn Ω hRa, closure_cylDomain hn] at hx₀
  obtain ⟨hy_cl, hRle, hlea⟩ := hx₀
  by_cases hy_Ω : cylCrossProj x₀ ∈ Ω
  · rcases eq_or_lt_of_le hRle with hR_eq | hR_lt
    · obtain ⟨ρ, g, hρ, hc1, hwg, hGg, -⟩ :=
        exists_local_c1_cap_left hΩ hH_cd hf_cd hRa hw hy_Ω hR_eq.symm
      exact ⟨ρ, g, hρ, hc1, hwg, hGg⟩
    · rcases eq_or_lt_of_le hlea with ha_eq | ha_lt
      · obtain ⟨ρ, g, hρ, hc1, hwg, hGg, -⟩ :=
          exists_local_c1_cap_right hΩ hH_cd hf_cd hRa hw hy_Ω ha_eq
        exact ⟨ρ, g, hρ, hc1, hwg, hGg⟩
      · obtain ⟨ρ, g, -, hρ, -, hc1, hwg, hGg, -⟩ :=
          exists_local_c1_interior hΩ hH_cd hf_cd hw
            (mem_cylSlab_iff.2 ⟨mem_cylDomain_iff.2 ⟨hn, hy_Ω⟩, hR_lt, ha_lt⟩)
        exact ⟨ρ, g, hρ, hc1, hwg, hGg⟩
  · have hy_fr : cylCrossProj x₀ ∈ frontier Ω := by
      rw [frontier, hΩ.isOpen.interior_eq]; exact ⟨hy_cl, hy_Ω⟩
    rcases eq_or_lt_of_le hRle with hR_eq | hR_lt
    · obtain ⟨ρ, g, hρ, hc1, hwg, hGg, -⟩ :=
        exists_local_c1_corner_left hΩ hH_cd hf_cd hRa hw hy_fr hR_eq.symm
      exact ⟨ρ, g, hρ, hc1, hwg, hGg⟩
    · rcases eq_or_lt_of_le hlea with ha_eq | ha_lt
      · obtain ⟨ρ, g, hρ, hc1, hwg, hGg, -⟩ :=
          exists_local_c1_corner_right hΩ hH_cd hf_cd hRa hw hy_fr ha_eq
        exact ⟨ρ, g, hρ, hc1, hwg, hGg⟩
      · obtain ⟨ρ, g, hρ, hc1, hwg, hGg, -⟩ :=
          exists_local_c1_lateral hΩ hH_cd hf_cd hRa hw hy_fr hR_lt ha_lt
        exact ⟨ρ, g, hρ, hc1, hwg, hGg⟩

end LocalRepresentatives

section MainAssembly

/-- **Lieberman / Gilbarg–Trudinger Cylindrical Mixed Dirichlet–Neumann Elliptic Regularity.**
For `n ≥ 2`, a smooth connected domain `Ω ⊆ ℝ^{n - 1}`, `R < a`, a `C¹` drift `k` satisfying
`‖k x‖ + ‖fderiv ℝ k x‖ ≤ M_k` on `closure (cylDomain Ω)`, a `C²` potential `H` with
`gradient H = k` on `cylSlab Ω R a`, a `C¹` reaction `f` with Lipschitz derivative, and a weak
mixed-boundary critical point `(w, G)` on `cylSlab Ω R a`, there exists `w_star` equal to `w`
(with `gradient w_star = G`) a.e. on `cylSlab Ω R a` that is continuous and `C¹` on
`closure (cylSlab Ω R a)`, satisfies `w_star = 0` at `axialCoord = R` and `w_star = 1` at
`axialCoord = a`, solves `IsStationaryCylSol Ω (Set.Ioo R a) k f w_star`, and satisfies
`w_star x ∈ Set.Ioo 0 1` on `closure (cylDomain Ω)` for `R < axialCoord x < a` whenever
`0 ≤ f 0` and `f 1 ≤ 0`. -/
public theorem lieberman_cylindricalMixedElliptic_regularity_proof
    {n : ℕ} (hn : 2 ≤ n) {Ω : Set (EuclideanSpace ℝ (Fin (n - 1)))}
    (hΩ : IsSmoothConnectedDomain Ω)
    {k : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {H : EuclideanSpace ℝ (Fin n) → ℝ} {M_k : ℝ}
    (hk_cd : ContDiff ℝ 1 k) (hH_cd : ContDiff ℝ 2 H)
    (hk_bdd : ∀ x ∈ closure (cylDomain Ω), ‖k x‖ + ‖fderiv ℝ k x‖ ≤ M_k)
    {f : ℝ → ℝ} {L_f : NNReal} (hf_cd : ContDiff ℝ 1 f) (_hf_lip : LipschitzWith L_f (deriv f))
    {R a : ℝ} (hRa : R < a) (hgradH : ∀ x ∈ cylSlab Ω R a, gradient H x = k x)
    {w : EuclideanSpace ℝ (Fin n) → ℝ} {G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hw : IsWeakMixedCylCriticalPoint Ω R a H f w G) :
    ∃ w_star : EuclideanSpace ℝ (Fin n) → ℝ,
      (w_star =ᵐ[volume.restrict (cylSlab Ω R a)] w) ∧
      (gradient w_star =ᵐ[volume.restrict (cylSlab Ω R a)] G) ∧
      ContinuousOn w_star (closure (cylSlab Ω R a)) ∧
      (∀ x ∈ closure (cylSlab Ω R a), ContDiffAt ℝ 1 w_star x) ∧
      (∀ x ∈ closure (cylDomain Ω), axialCoord x = R → w_star x = 0) ∧
      (∀ x ∈ closure (cylDomain Ω), axialCoord x = a → w_star x = 1) ∧
      IsStationaryCylSol Ω (Set.Ioo R a) k f w_star ∧
      (0 ≤ f 0 → f 1 ≤ 0 →
        ∀ x ∈ closure (cylDomain Ω), R < axialCoord x → axialCoord x < a →
          w_star x ∈ Set.Ioo 0 1) := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 2 := ⟨n - 2, by omega⟩
  have hpos : 0 < m + 2 := by omega
  let S : Set (EuclideanSpace ℝ (Fin (m + 2))) := cylSlab Ω R a
  have hS_open : IsOpen S := by
    simp only [S, cylSlab_def]; exact isOpen_cylSlice (n := m + 2) hΩ.isOpen isOpen_Ioo
  -- Step 1: Extract a finite cover of the compact closed slab by local `C¹` balls.
  have hloc_all : ∀ x : closure S,
      ∃ (ρ : ℝ) (g : EuclideanSpace ℝ (Fin (m + 2)) → ℝ),
        0 < ρ ∧ ContDiffOn ℝ 1 g (ball x.1 ρ) ∧
        w =ᵐ[volume.restrict (ball x.1 ρ ∩ S)] g ∧
        G =ᵐ[volume.restrict (ball x.1 ρ ∩ S)] gradient g :=
    fun x => exists_local_c1_on_closure hΩ hH_cd hf_cd hRa hw x.2
  choose ρ_fn g_fn hρ_pos hg_c1 hwg_ae hGg_ae using hloc_all
  have hK_comp : IsCompact (closure S) := isCompact_closure_cylSlab hΩ hRa
  obtain ⟨t, ht_cover⟩ := hK_comp.elim_finite_subcover
    (fun x : closure S => ball x.1 (ρ_fn x / 2))
    (fun _ => isOpen_ball)
    (fun y hy => mem_iUnion.2 ⟨⟨y, hy⟩, mem_ball_self (by positivity [hρ_pos ⟨y, hy⟩])⟩)
  -- Step 2: Glue the local representatives via a `ContDiffBump` ratio on the finite cover.
  let b : ∀ i : closure S, ContDiffBump i.1 :=
    fun i => ⟨ρ_fn i / 2, 3 * ρ_fn i / 4, by positivity [hρ_pos i], by linarith [hρ_pos i]⟩
  let h : closure S → EuclideanSpace ℝ (Fin (m + 2)) → ℝ := fun i y => b i y * g_fn i y
  let num : EuclideanSpace ℝ (Fin (m + 2)) → ℝ := fun y => ∑ i ∈ t, h i y
  let den : EuclideanSpace ℝ (Fin (m + 2)) → ℝ := fun y => ∑ i ∈ t, b i y
  let w_star : EuclideanSpace ℝ (Fin (m + 2)) → ℝ := fun y => num y / den y
  let U_cover : Set (EuclideanSpace ℝ (Fin (m + 2))) := ⋃ i ∈ t, ball i.1 (ρ_fn i / 2)
  have hU_open : IsOpen U_cover := isOpen_biUnion fun _ _ => isOpen_ball
  have hK_sub_U : closure S ⊆ U_cover := ht_cover
  have hh_cd : ∀ i : closure S, ContDiff ℝ 1 (h i) := fun i => by
    rw [contDiff_iff_contDiffAt]
    intro y
    by_cases hy : y ∈ ball i.1 (ρ_fn i)
    · exact (b i).contDiffAt.mul ((hg_c1 i).contDiffAt (isOpen_ball.mem_nhds hy))
    · have hdist : 3 * ρ_fn i / 4 < dist y i.1 := by
        rw [mem_ball, not_lt] at hy; linarith [hρ_pos i]
      have hopen_out : IsOpen (closedBall i.1 (3 * ρ_fn i / 4))ᶜ := isClosed_closedBall.isOpen_compl
      have hy_out : y ∈ (closedBall i.1 (3 * ρ_fn i / 4))ᶜ := by
        rw [mem_compl_iff, mem_closedBall, not_le]; exact hdist
      have hev : h i =ᶠ[𝓝 y] fun _ => 0 :=
        Filter.eventually_of_mem (hopen_out.mem_nhds hy_out) fun z hz => by
          rw [mem_compl_iff, mem_closedBall, not_le] at hz
          have hb0 : b i z = 0 := (b i).zero_of_le_dist hz.le
          simp only [h, hb0, zero_mul]
      exact contDiffAt_const.congr_of_eventuallyEq hev
  have hnum_cd : ContDiff ℝ 1 num :=
    ContDiff.sum fun i _ => hh_cd i
  have hden_cd : ContDiff ℝ 1 den :=
    ContDiff.sum fun i _ => (b i).contDiff
  have hden_pos : ∀ y ∈ U_cover, 0 < den y := by
    intro y hy
    obtain ⟨i, hi_t, hy_ball⟩ := mem_iUnion₂.1 hy
    have hbi1 : b i y = 1 := (b i).one_of_mem_closedBall (ball_subset_closedBall hy_ball)
    have hge : b i y ≤ den y :=
      Finset.single_le_sum (fun j _ => (b j).nonneg) hi_t
    linarith
  have hw_star_c1 : ContDiffOn ℝ 1 w_star U_cover :=
    hnum_cd.contDiffOn.div hden_cd.contDiffOn fun y hy => (hden_pos y hy).ne'
  -- Step 3: Exact agreement of `w_star` with ANY local `C¹` representative on `S`.
  have heqOn_local : ∀ {V : Set (EuclideanSpace ℝ (Fin (m + 2)))} (hV : IsOpen V)
      {g : EuclideanSpace ℝ (Fin (m + 2)) → ℝ} (hg : ContDiffOn ℝ 1 g V)
      (hwg : w =ᵐ[volume.restrict (V ∩ S)] g),
      EqOn w_star g (V ∩ S) := by
    intro V hV g hg hwg y ⟨hyV, hyS⟩
    have hterm : ∀ i ∈ t, h i y = b i y * g y := fun i _ => by
      by_cases hyi : y ∈ ball i.1 (ρ_fn i)
      · have hO_open : IsOpen (V ∩ ball i.1 (ρ_fn i) ∩ S) := (hV.inter isOpen_ball).inter hS_open
        have hae1 : w =ᵐ[volume.restrict (V ∩ ball i.1 (ρ_fn i) ∩ S)] g :=
          ae_restrict_of_ae_restrict_of_subset
            (show V ∩ ball i.1 (ρ_fn i) ∩ S ⊆ V ∩ S from fun _ hz => ⟨hz.1.1, hz.2⟩) hwg
        have hae2 : w =ᵐ[volume.restrict (V ∩ ball i.1 (ρ_fn i) ∩ S)] g_fn i :=
          ae_restrict_of_ae_restrict_of_subset
            (show V ∩ ball i.1 (ρ_fn i) ∩ S ⊆ ball i.1 (ρ_fn i) ∩ S from
              fun _ hz => ⟨hz.1.2, hz.2⟩) (hwg_ae i)
        have hgi_eq : g_fn i y = g y :=
          eqOn_of_ae_eq_of_continuousOn_open hO_open
            ((hg_c1 i).continuousOn.mono fun _ hz => hz.1.2)
            (hg.continuousOn.mono fun _ hz => hz.1.1)
            (hae2.symm.trans hae1) ⟨⟨hyV, hyi⟩, hyS⟩
        simp only [h, hgi_eq]
      · rw [mem_ball, not_lt] at hyi
        have hb0 : b i y = 0 :=
          (b i).zero_of_le_dist (by change 3 * ρ_fn i / 4 ≤ dist y i.1; linarith [hρ_pos i])
        simp only [h, hb0, zero_mul]
    have hnum_eq : num y = den y * g y := by
      simp only [num, den, Finset.sum_mul]
      exact Finset.sum_congr rfl hterm
    have hden_ne : den y ≠ 0 := (hden_pos y (hK_sub_U (subset_closure hyS))).ne'
    simp only [w_star, hnum_eq, mul_div_cancel_left₀ _ hden_ne]
  -- Step 4: Global a.e. equality `w_star =ᵐ w` and `gradient w_star =ᵐ G` on `S`.
  have hw_star_ae : w_star =ᵐ[volume.restrict S] w := by
    rw [Filter.EventuallyEq, ae_restrict_iff' hS_open.measurableSet, ae_iff]
    refine measure_mono_null
      (t := ⋃ i ∈ (t : Set (closure S)), {y ∈ ball i.1 (ρ_fn i) ∩ S | w_star y ≠ w y}) ?_ ?_
    · intro y hy
      simp only [mem_ofPred_eq, not_imp] at hy
      obtain ⟨i, hi_t, hy_ball⟩ := mem_iUnion₂.1 (hK_sub_U (subset_closure hy.1))
      exact mem_biUnion (Finset.mem_coe.2 hi_t)
        ⟨⟨ball_subset_ball (by linarith [hρ_pos i]) hy_ball, hy.1⟩, hy.2⟩
    · rw [measure_biUnion_null_iff t.countable_toSet]
      intro i _
      have heq_i := heqOn_local isOpen_ball (hg_c1 i) (hwg_ae i)
      have hae_i : w_star =ᵐ[volume.restrict (ball i.1 (ρ_fn i) ∩ S)] w := by
        filter_upwards [hwg_ae i, ae_restrict_mem (isOpen_ball.inter hS_open).measurableSet]
          with y hyw hyin
        rw [heq_i hyin, hyw]
      rw [Filter.EventuallyEq, ae_restrict_iff' (isOpen_ball.inter hS_open).measurableSet,
        ae_iff] at hae_i
      simpa only [not_imp] using hae_i
  have hgrad_star_ae : gradient w_star =ᵐ[volume.restrict S] G := by
    rw [Filter.EventuallyEq, ae_restrict_iff' hS_open.measurableSet, ae_iff]
    refine measure_mono_null
      (t := ⋃ i ∈ (t : Set (closure S)), {y ∈ ball i.1 (ρ_fn i) ∩ S | gradient w_star y ≠ G y})
      ?_ ?_
    · intro y hy
      simp only [mem_ofPred_eq, not_imp] at hy
      obtain ⟨i, hi_t, hy_ball⟩ := mem_iUnion₂.1 (hK_sub_U (subset_closure hy.1))
      exact mem_biUnion (Finset.mem_coe.2 hi_t)
        ⟨⟨ball_subset_ball (by linarith [hρ_pos i]) hy_ball, hy.1⟩, hy.2⟩
    · rw [measure_biUnion_null_iff t.countable_toSet]
      intro i _
      have heq_i := heqOn_local isOpen_ball (hg_c1 i) (hwg_ae i)
      have hopen_i : IsOpen (ball i.1 (ρ_fn i) ∩ S) := isOpen_ball.inter hS_open
      have hae_i : gradient w_star =ᵐ[volume.restrict (ball i.1 (ρ_fn i) ∩ S)] G := by
        filter_upwards [hGg_ae i, ae_restrict_mem hopen_i.measurableSet] with y hyG hyin
        have hev : w_star =ᶠ[𝓝 y] g_fn i := Filter.eventually_of_mem (hopen_i.mem_nhds hyin) heq_i
        rw [gradient, hev.fderiv_eq, ← gradient, hyG]
      rw [Filter.EventuallyEq, ae_restrict_iff' hopen_i.measurableSet, ae_iff] at hae_i
      simpa only [not_imp] using hae_i
  -- Step 5: Cap boundary values `w_star = 0` at `R` and `w_star = 1` at `a`.
  have hw_R : ∀ x ∈ closure (cylDomain Ω), axialCoord x = R → w_star x = 0 := by
    intro x hx_dom hxR
    have hx_clS : x ∈ closure S := by
      rw [closure_cylSlab hpos Ω hRa]; exact ⟨hx_dom, hxR.ge, by linarith [hRa]⟩
    have hy_cl : cylCrossProj x ∈ closure Ω := by rwa [closure_cylDomain hpos] at hx_dom
    have hloc_R : ∃ (ρ : ℝ) (g : EuclideanSpace ℝ (Fin (m + 2)) → ℝ),
        0 < ρ ∧ ContDiffOn ℝ 1 g (ball x ρ) ∧
        w =ᵐ[volume.restrict (ball x ρ ∩ S)] g ∧ g x = 0 := by
      by_cases hy_Ω : cylCrossProj x ∈ Ω
      · obtain ⟨ρ, g, hρ, hc1, hwg, -, hg0⟩ :=
          exists_local_c1_cap_left hΩ hH_cd hf_cd hRa hw hy_Ω hxR
        exact ⟨ρ, g, hρ, hc1, hwg, hg0⟩
      · have hy_fr : cylCrossProj x ∈ frontier Ω := by
          rw [frontier, hΩ.isOpen.interior_eq]; exact ⟨hy_cl, hy_Ω⟩
        obtain ⟨ρ, g, hρ, hc1, hwg, -, hg0⟩ :=
          exists_local_c1_corner_left hΩ hH_cd hf_cd hRa hw hy_fr hxR
        exact ⟨ρ, g, hρ, hc1, hwg, hg0⟩
    obtain ⟨ρ, g, hρ, hg_c1_x, hwg_x, hg0⟩ := hloc_R
    have heq := eq_and_gradient_eq_at_of_eqOn_inter hU_open isOpen_ball hS_open
      hw_star_c1 hg_c1_x (hK_sub_U hx_clS) (mem_ball_self hρ) hx_clS
      (fun _ ⟨⟨_, hyb⟩, hyS⟩ => heqOn_local isOpen_ball hg_c1_x hwg_x ⟨hyb, hyS⟩)
    rw [heq.1, hg0]
  have hw_a : ∀ x ∈ closure (cylDomain Ω), axialCoord x = a → w_star x = 1 := by
    intro x hx_dom hxa
    have hx_clS : x ∈ closure S := by
      rw [closure_cylSlab hpos Ω hRa]; exact ⟨hx_dom, by linarith [hRa], hxa.le⟩
    have hy_cl : cylCrossProj x ∈ closure Ω := by rwa [closure_cylDomain hpos] at hx_dom
    have hloc_a : ∃ (ρ : ℝ) (g : EuclideanSpace ℝ (Fin (m + 2)) → ℝ),
        0 < ρ ∧ ContDiffOn ℝ 1 g (ball x ρ) ∧
        w =ᵐ[volume.restrict (ball x ρ ∩ S)] g ∧ g x = 1 := by
      by_cases hy_Ω : cylCrossProj x ∈ Ω
      · obtain ⟨ρ, g, hρ, hc1, hwg, -, hg1⟩ :=
          exists_local_c1_cap_right hΩ hH_cd hf_cd hRa hw hy_Ω hxa
        exact ⟨ρ, g, hρ, hc1, hwg, hg1⟩
      · have hy_fr : cylCrossProj x ∈ frontier Ω := by
          rw [frontier, hΩ.isOpen.interior_eq]; exact ⟨hy_cl, hy_Ω⟩
        obtain ⟨ρ, g, hρ, hc1, hwg, -, hg1⟩ :=
          exists_local_c1_corner_right hΩ hH_cd hf_cd hRa hw hy_fr hxa
        exact ⟨ρ, g, hρ, hc1, hwg, hg1⟩
    obtain ⟨ρ, g, hρ, hg_c1_x, hwg_x, hg1⟩ := hloc_a
    have heq := eq_and_gradient_eq_at_of_eqOn_inter hU_open isOpen_ball hS_open
      hw_star_c1 hg_c1_x (hK_sub_U hx_clS) (mem_ball_self hρ) hx_clS
      (fun _ ⟨⟨_, hyb⟩, hyS⟩ => heqOn_local isOpen_ball hg_c1_x hwg_x ⟨hyb, hyS⟩)
    rw [heq.1, hg1]
  -- Step 6: Interior `C²` bootstrap + pointwise PDE + lateral Neumann boundary condition.
  have hw_hol_S : ∀ x ∈ S, ∃ T ∈ 𝓝 x, ∃ K : ℝ≥0,
      HolderOnWith K ((1 / 2 : ℝ).toNNReal) (gradient w_star) T := by
    intro x hxS
    obtain ⟨ρ, g, K, hρ, hball_S, hg_c1_x, hwg_x, -, hK_x⟩ :=
      exists_local_c1_interior hΩ hH_cd hf_cd hw hxS
    have heq_on : EqOn w_star g (ball x ρ) := fun y hy =>
      heqOn_local isOpen_ball hg_c1_x hwg_x ⟨hy, hball_S hy⟩
    have hgrad_on : EqOn (gradient w_star) (gradient g) (ball x ρ) := fun y hy => by
      have hev : w_star =ᶠ[𝓝 y] g := Filter.eventually_of_mem (isOpen_ball.mem_nhds hy) heq_on
      rw [gradient, gradient, hev.fderiv_eq]
    refine ⟨ball x ρ, ball_mem_nhds x hρ, K, fun y hy z hz => ?_⟩
    rw [hgrad_on hy, hgrad_on hz]
    exact hK_x y hy z hz
  have heq_weighted : ∀ φ : EuclideanSpace ℝ (Fin (m + 2)) → ℝ,
      ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ S →
      ∫ x in S, (⟪gradient w_star x, gradient φ x⟫_ℝ - f (w_star x) * φ x) *
        Real.exp (-H x) = 0 := by
    intro φ hφ hφc hts
    obtain ⟨-, -, -, -, hEL, -, -⟩ := isWeakMixedCylCriticalPoint_iff.1 hw
    have h0 := hEL φ hφ (exists_cap_margin_of_tsupport_subset_cylSlab hφc hts)
    rw [← h0]
    refine integral_congr_ae ?_
    filter_upwards [hw_star_ae, hgrad_star_ae] with x hxw hxG
    rw [hxw, hxG]
  obtain ⟨hw_c2_S, hw_pde_S⟩ :=
    PaperLib.contDiffAt_two_and_neg_laplacian_add_inner_eq_of_local_holder_gradient
      hS_open
      (show (0 : ℝ≥0) < (1 / 2 : ℝ).toNNReal by rw [Real.lt_toNNReal_iff_coe_lt]; norm_num)
      (show (1 / 2 : ℝ).toNNReal < 1 by
        rw [← NNReal.coe_lt_coe, Real.coe_toNNReal _ (by norm_num)]; norm_num)
      hk_cd hH_cd hf_cd hgradH (hw_star_c1.mono (subset_closure.trans hK_sub_U)) hw_hol_S
      heq_weighted
  have hw_neu : ∀ x ∈ cylLateralSlice Ω (Ioo R a), ∀ ν' : EuclideanSpace ℝ (Fin (m + 1)),
      HasInwardUnitNormalAt Ω ν' (cylCrossProj x) →
      ⟪gradient w_star x, cylLiftNormal ν'⟫_ℝ = 0 := by
    intro x hx ν' hν'
    obtain ⟨hx_lat, hRx, hxa⟩ := mem_cylLateralSlice_iff.1 hx
    have hy_fr : cylCrossProj x ∈ frontier Ω := (mem_cylLateralBoundary_iff.1 hx_lat).2
    have hx_clS : x ∈ closure S := by
      rw [closure_cylSlab hpos Ω hRa]
      exact ⟨by rw [closure_cylDomain hpos]; exact frontier_subset_closure hy_fr, hRx.le, hxa.le⟩
    obtain ⟨ρ, g, hρ, hg_c1_x, hwg_x, -, hg_neu⟩ :=
      exists_local_c1_lateral hΩ hH_cd hf_cd hRa hw hy_fr hRx hxa
    have heq := eq_and_gradient_eq_at_of_eqOn_inter hU_open isOpen_ball hS_open
      hw_star_c1 hg_c1_x (hK_sub_U hx_clS) (mem_ball_self hρ) hx_clS
      (fun _ ⟨⟨_, hyb⟩, hyS⟩ => heqOn_local isOpen_ball hg_c1_x hwg_x ⟨hyb, hyS⟩)
    rw [heq.2]
    exact hg_neu ν' hν'
  have hw_sol : IsStationaryCylSol Ω (Ioo R a) k f w_star := by
    refine isStationaryCylSol_iff.2 ⟨?_, ?_, ?_, hw_neu⟩
    · intro x hx; rw [← cylSlab_def] at hx; exact hw_c2_S x hx
    · intro x hx
      obtain ⟨hx_lat, hRx, hxa⟩ := mem_cylLateralSlice_iff.1 hx
      have hy_fr : cylCrossProj x ∈ frontier Ω := (mem_cylLateralBoundary_iff.1 hx_lat).2
      have hx_clS : x ∈ closure S := by
        rw [closure_cylSlab hpos Ω hRa]
        exact ⟨by rw [closure_cylDomain hpos]; exact frontier_subset_closure hy_fr, hRx.le, hxa.le⟩
      exact hw_star_c1.contDiffAt (hU_open.mem_nhds (hK_sub_U hx_clS))
    · intro x hx; rw [← cylSlab_def] at hx
      rw [stationaryDriftOp_apply]
      exact hw_pde_S x hx
  -- Step 7: Closed-slab confinement `[0, 1]` and strict interior–lateral confinement `(0, 1)`.
  have hw_range_cl : ∀ x ∈ closure S, w_star x ∈ Icc 0 1 := by
    obtain ⟨-, -, -, hw_range_ae, -, -, -⟩ := isWeakMixedCylCriticalPoint_iff.1 hw
    have hw_range_S : ∀ x ∈ S, w_star x ∈ Icc 0 1 := by
      have hae_clamp : w_star =ᵐ[volume.restrict S] fun y => max 0 (min 1 (w_star y)) := by
        filter_upwards [hw_star_ae, hw_range_ae] with y hyw hyr
        rw [hyw, min_eq_right hyr.2, max_eq_right hyr.1]
      have hclamp_cont : ContinuousOn (fun y => max 0 (min 1 (w_star y))) S :=
        (continuous_const.max (continuous_const.min continuous_id)).comp_continuousOn
          (hw_star_c1.continuousOn.mono (subset_closure.trans hK_sub_U))
      have heq_clamp := eqOn_of_ae_eq_of_continuousOn_open hS_open
        (hw_star_c1.continuousOn.mono (subset_closure.trans hK_sub_U)) hclamp_cont hae_clamp
      intro x hxS
      rw [heq_clamp hxS]
      exact ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
    intro x hx_clS
    have hne : (𝓝[S] x).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hx_clS
    have htend : Tendsto w_star (𝓝[S] x) (𝓝 (w_star x)) :=
      (hw_star_c1.contDiffAt (hU_open.mem_nhds (hK_sub_U hx_clS))).continuousAt.tendsto.mono_left
        nhdsWithin_le_nhds
    exact isClosed_Icc.mem_of_tendsto htend
      (Filter.eventually_of_mem self_mem_nhdsWithin hw_range_S)
  refine ⟨w_star, hw_star_ae, hgrad_star_ae,
    hw_star_c1.continuousOn.mono hK_sub_U,
    fun x hx => hw_star_c1.contDiffAt (hU_open.mem_nhds (hK_sub_U hx)),
    hw_R, hw_a, hw_sol, fun hf0 hf1 => ?_⟩
  exact strict_confinement_of_stationaryCylSol (M_k := M_k) hΩ
    (fun x hx => by linarith [hk_bdd x hx, norm_nonneg (fderiv ℝ k x)])
    hf_cd hRa (hw_star_c1.continuousOn.mono hK_sub_U)
    (fun x hx => hw_star_c1.contDiffAt (hU_open.mem_nhds (hK_sub_U hx)))
    hw_range_cl hw_R hw_a hw_sol hf0 hf1

end MainAssembly

end

end TauCeti.PDE
