module

public import PaperLib.Dynamics.Surface.BranchedCatCover.Basic
public import PaperLib.Dynamics.Topological.HyperbolicPeriodic
public import PaperLib.Dynamics.TopologicalAnosovRigidity.LocalProduct.IndexConstancy

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Hyperbolic Periodic Points and 4-Prong Singular Set of the Branched Cat Cover

Establishes the dynamical properties of the lifted pseudo-Anosov homeomorphism
`Dynamics.branchedShearMap` on `Dynamics.BranchedTorusSurface`:

1. Every regular (`q.1.2 ≠ 0`) periodic point of `Dynamics.branchedShearMap` is a topologically
   hyperbolic periodic point of split `(1, 1)` (`Dynamics.IsTopHyperbolicPeriodicPtOfSplit 1 1`),
   hence lies in `Dynamics.topHyperbolicPeriodicPtsOfIndex 2 1 branchedShearMap`.
2. Regular index-`1` topologically hyperbolic periodic points of `Dynamics.branchedShearMap` are
   dense in `Dynamics.BranchedTorusSurface`, yielding density and nonemptiness of both
   `Dynamics.topHyperbolicPeriodicPtsOfIndex 2 1 branchedShearMap` and
   `Dynamics.topHyperbolicPeriodicPts 2 branchedShearMap`.
3. The distinguished $4$-prong branch point `Dynamics.branchedOrigin` fails to admit any
   $2$-dimensional local product structure of split `(r, 2 - r)` (`r ∈ {0, 1, 2}`), so
   `Dynamics.branchedOrigin` lies in `Dynamics.localProductSingularSet 2 branchedShearMap`, the
   singular set is nonempty, and `Dynamics.HasUniformLocalProduct 2 branchedShearMap` fails.

## Main declarations

- `Dynamics.isTopHyperbolicPeriodicPtOfSplit_branchedShearMap_of_regular_periodic`: every regular
  (`q.1.2 ≠ 0`) periodic point of `Dynamics.branchedShearMap` is topologically hyperbolic of split
  `(1, 1)`.
- `Dynamics.dense_topHyperbolicPeriodicPtsOfIndex_branchedShearMap`: density of
  `Dynamics.topHyperbolicPeriodicPtsOfIndex 2 1 branchedShearMap`.
- `Dynamics.dense_topHyperbolicPeriodicPts_branchedShearMap`: density of
  `Dynamics.topHyperbolicPeriodicPts 2 branchedShearMap`.
- `Dynamics.nonempty_topHyperbolicPeriodicPtsOfIndex_branchedShearMap`: nonemptiness of
  `Dynamics.topHyperbolicPeriodicPtsOfIndex 2 1 branchedShearMap`.
- `Dynamics.mem_localProductSingularSet_origin_branchedShearMap`: `Dynamics.branchedOrigin` lies
  in `Dynamics.localProductSingularSet 2 branchedShearMap`.
- `Dynamics.localProductSingularSet_branchedShearMap_nonempty`: nonemptiness of
  `Dynamics.localProductSingularSet 2 branchedShearMap`.
- `Dynamics.not_hasUniformLocalProduct_branchedShearMap`: failure of $2$-dimensional uniform local
  product structure for `Dynamics.branchedShearMap`.
-/

@[expose] public section

namespace Dynamics

open Filter Function Matrix Metric Set Topology

/-! ### 1. Dense regular topologically hyperbolic periodic points -/

section DenseRegularPeriodic

private lemma sqrt_two_bounds : 1 < Real.sqrt 2 ∧ Real.sqrt 2 < 3 / 2 :=
  ⟨Real.sqrt_one ▸ Real.sqrt_lt_sqrt (by norm_num) (by norm_num),
    (by rw [show (9 / 4 : ℝ) = (3 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)] :
      Real.sqrt (9 / 4) = 3 / 2) ▸ Real.sqrt_lt_sqrt (by norm_num) (by norm_num)⟩

private lemma map_pow_eigenvector (B : Matrix (Fin 2) (Fin 2) ℤ)
    {u : EuclideanSpace ℝ (Fin 2)} {lam : ℝ}
    (hu : euclideanMatrixCLM B u = lam • u) (k : ℕ) :
    euclideanMatrixCLM (B ^ k) u = lam ^ k • u := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', euclideanMatrixCLM_mul, ContinuousLinearMap.comp_apply, ih, map_smul, hu,
      smul_smul, pow_succ]

private noncomputable def signedRpow (c t : ℝ) : ℝ := if 0 ≤ t then t ^ c else -((-t) ^ c)

private lemma signedRpow_inv_left {c : ℝ} (hc : 0 < c) (t : ℝ) :
    signedRpow c⁻¹ (signedRpow c t) = t := by
  unfold signedRpow
  by_cases ht : 0 ≤ t
  · simp [ht, Real.rpow_nonneg ht, ← Real.rpow_mul ht, mul_inv_cancel₀ hc.ne']
  · push Not at ht
    have hpos : 0 < (-t) ^ c := Real.rpow_pos_of_pos (neg_pos.mpr ht) c
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr ht),
      ite_eq_right_iff.mpr fun h ↦ by linarith, neg_neg, ← Real.rpow_mul (neg_pos.mpr ht).le,
      mul_inv_cancel₀ hc.ne', Real.rpow_one, neg_neg]

private lemma signedRpow_mul_pos {c μ : ℝ} (hμ : 0 < μ) (t : ℝ) :
    signedRpow c (μ * t) = μ ^ c * signedRpow c t := by
  unfold signedRpow
  by_cases ht : 0 ≤ t
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd (mul_nonneg hμ.le ht) h,
      ite_eq_left_iff.mpr fun h ↦ absurd ht h, Real.mul_rpow hμ.le ht]
  · push Not at ht
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr (mul_neg_of_pos_of_neg hμ ht)),
      ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr ht),
      show -(μ * t) = μ * (-t) by ring, Real.mul_rpow hμ.le (neg_pos.mpr ht).le, mul_neg]

private noncomputable def signedRpowHomeomorph (c : ℝ) (hc : 0 < c) : ℝ ≃ₜ ℝ where
  toFun := signedRpow c
  invFun := signedRpow c⁻¹
  left_inv := signedRpow_inv_left hc
  right_inv t := by simpa only [inv_inv] using signedRpow_inv_left (inv_pos.mpr hc) t
  continuous_toFun := Continuous.if_le (Real.continuous_rpow_const hc.le)
    ((Real.continuous_rpow_const hc.le).comp continuous_neg).neg continuous_const continuous_id
    fun _ ht ↦ by rw [← ht, neg_zero, Real.zero_rpow hc.ne', neg_zero]
  continuous_invFun := Continuous.if_le (Real.continuous_rpow_const (inv_pos.mpr hc).le)
    ((Real.continuous_rpow_const (inv_pos.mpr hc).le).comp continuous_neg).neg continuous_const
    continuous_id fun _ ht ↦ by rw [← ht, neg_zero, Real.zero_rpow (inv_pos.mpr hc).ne', neg_zero]

private noncomputable def eigenLinearHomeomorph :
    EuclideanSpace ℝ (Fin 2) ≃ₜ EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) :=
  let ns : ℝ := ‖branchedStableVec‖ ^ 2
  let nu : ℝ := ‖branchedUnstableVec‖ ^ 2
  have hns : ns ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr branchedStableVec_ne_zero)
  have hnu : nu ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr branchedUnstableVec_ne_zero)
  { toFun := fun v ↦
      (WithLp.toLp 2 ![inner ℝ v branchedStableVec / ns],
       WithLp.toLp 2 ![inner ℝ v branchedUnstableVec / nu])
    invFun := fun p ↦ p.1.ofLp 0 • branchedStableVec + p.2.ofLp 0 • branchedUnstableVec
    left_inv := fun v ↦ by
      have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      have hns_val : ns = 4 - 2 * Real.sqrt 2 := by
        dsimp only [ns]; rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        simp only [Real.norm_eq_abs, sq_abs, branchedStableVec_zero, branchedStableVec_one]
        nlinarith
      have hnu_val : nu = 4 + 2 * Real.sqrt 2 := by
        dsimp only [nu]; rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        simp only [Real.norm_eq_abs, sq_abs, branchedUnstableVec_zero, branchedUnstableVec_one]
        nlinarith
      have hin_s : inner ℝ v branchedStableVec = v.ofLp 0 * (1 - Real.sqrt 2) + v.ofLp 1 := by
        rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]; simp [mul_comm]
      have hin_u : inner ℝ v branchedUnstableVec = v.ofLp 0 * (1 + Real.sqrt 2) + v.ofLp 1 := by
        rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]; simp [mul_comm]
      have hprod : (4 - 2 * Real.sqrt 2) * (4 + 2 * Real.sqrt 2) = 8 := by nlinarith
      have hc0 : (1 - Real.sqrt 2) ^ 2 * (4 + 2 * Real.sqrt 2) +
          (1 + Real.sqrt 2) ^ 2 * (4 - 2 * Real.sqrt 2) = 8 := by nlinarith
      have hc1 : (1 - Real.sqrt 2) * (4 + 2 * Real.sqrt 2) +
          (1 + Real.sqrt 2) * (4 - 2 * Real.sqrt 2) = 0 := by nlinarith
      apply PiLp.ext; intro i; fin_cases i
      · change (inner ℝ v branchedStableVec / ns) * branchedStableVec.ofLp 0 +
          (inner ℝ v branchedUnstableVec / nu) * branchedUnstableVec.ofLp 0 = v.ofLp 0
        rw [hin_s, hin_u, branchedStableVec_zero, branchedUnstableVec_zero]
        field_simp [hns, hnu]; rw [hns_val, hnu_val]
        calc (1 - Real.sqrt 2) * (v.ofLp 0 * (1 - Real.sqrt 2) + v.ofLp 1) * (4 + 2 * Real.sqrt 2) +
              (4 - 2 * Real.sqrt 2) * (1 + Real.sqrt 2) * (v.ofLp 0 * (1 + Real.sqrt 2) + v.ofLp 1)
            = v.ofLp 0 * ((1 - Real.sqrt 2) ^ 2 * (4 + 2 * Real.sqrt 2) +
                (1 + Real.sqrt 2) ^ 2 * (4 - 2 * Real.sqrt 2)) +
              v.ofLp 1 * ((1 - Real.sqrt 2) * (4 + 2 * Real.sqrt 2) +
                (1 + Real.sqrt 2) * (4 - 2 * Real.sqrt 2)) := by ring
          _ = v.ofLp 0 * ((4 - 2 * Real.sqrt 2) * (4 + 2 * Real.sqrt 2)) := by
              rw [hc0, hc1, hprod]; ring
          _ = v.ofLp 0 * (4 - 2 * Real.sqrt 2) * (4 + 2 * Real.sqrt 2) := by ring
      · change (inner ℝ v branchedStableVec / ns) * branchedStableVec.ofLp 1 +
          (inner ℝ v branchedUnstableVec / nu) * branchedUnstableVec.ofLp 1 = v.ofLp 1
        rw [hin_s, hin_u, branchedStableVec_one, branchedUnstableVec_one, mul_one, mul_one]
        field_simp [hns, hnu]; rw [hns_val, hnu_val]
        calc (v.ofLp 0 * (1 - Real.sqrt 2) + v.ofLp 1) * (4 + 2 * Real.sqrt 2) +
              (4 - 2 * Real.sqrt 2) * (v.ofLp 0 * (1 + Real.sqrt 2) + v.ofLp 1)
            = v.ofLp 0 * ((1 - Real.sqrt 2) * (4 + 2 * Real.sqrt 2) +
                (1 + Real.sqrt 2) * (4 - 2 * Real.sqrt 2)) + v.ofLp 1 * 8 := by ring
          _ = v.ofLp 1 * ((4 - 2 * Real.sqrt 2) * (4 + 2 * Real.sqrt 2)) := by
              rw [hc1, hprod]; ring
          _ = v.ofLp 1 * (4 - 2 * Real.sqrt 2) * (4 + 2 * Real.sqrt 2) := by ring
    right_inv := fun ⟨a, b⟩ ↦ by
      apply Prod.ext <;> (apply PiLp.ext; intro i; fin_cases i)
      · change (inner ℝ (a.ofLp 0 • branchedStableVec + b.ofLp 0 • branchedUnstableVec)
          branchedStableVec) / ns = a.ofLp 0
        rw [inner_add_left, inner_smul_left, inner_smul_left, RCLike.conj_to_real,
          RCLike.conj_to_real, real_inner_self_eq_norm_sq, real_inner_comm,
          inner_branchedStableVec_branchedUnstableVec, mul_zero, add_zero]
        exact mul_div_cancel_right₀ _ hns
      · change (inner ℝ (a.ofLp 0 • branchedStableVec + b.ofLp 0 • branchedUnstableVec)
          branchedUnstableVec) / nu = b.ofLp 0
        rw [inner_add_left, inner_smul_left, inner_smul_left, RCLike.conj_to_real,
          RCLike.conj_to_real, real_inner_self_eq_norm_sq,
          inner_branchedStableVec_branchedUnstableVec, mul_zero, zero_add]
        exact mul_div_cancel_right₀ _ hnu
    continuous_toFun := ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ by
        fin_cases i; exact (continuous_id.inner continuous_const).div_const _)).prodMk
      ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ by
        fin_cases i; exact (continuous_id.inner continuous_const).div_const _))
    continuous_invFun :=
      (((PiLp.continuous_apply 2 _ 0).comp continuous_fst).smul continuous_const).add
        (((PiLp.continuous_apply 2 _ 0).comp continuous_snd).smul continuous_const) }

private lemma eigenLinearHomeomorph_map_pow (k : ℕ) (v : EuclideanSpace ℝ (Fin 2)) :
    eigenLinearHomeomorph (euclideanMatrixCLM (branchedBaseMat ^ k) v) =
      (((3 - 2 * Real.sqrt 2) ^ k) • (eigenLinearHomeomorph v).1,
       ((3 + 2 * Real.sqrt 2) ^ k) • (eigenLinearHomeomorph v).2) := by
  set p := eigenLinearHomeomorph v
  rw [← eigenLinearHomeomorph.symm_apply_apply v]
  change eigenLinearHomeomorph (euclideanMatrixCLM (branchedBaseMat ^ k)
    (p.1.ofLp 0 • branchedStableVec + p.2.ofLp 0 • branchedUnstableVec)) = _
  rw [map_add, map_smul, map_smul,
    map_pow_eigenvector _ euclideanMatrixCLM_branchedBaseMat_stableVec k,
    map_pow_eigenvector _ euclideanMatrixCLM_branchedBaseMat_unstableVec k,
    smul_smul, smul_smul, mul_comm (p.1.ofLp 0), mul_comm (p.2.ofLp 0)]
  exact eigenLinearHomeomorph.apply_symm_apply
    (((3 - 2 * Real.sqrt 2) ^ k) • p.1, ((3 + 2 * Real.sqrt 2) ^ k) • p.2)

/-- Every regular (`q.1.2 ≠ 0`) periodic point of `Dynamics.branchedShearMap` is a topologically
hyperbolic periodic point of split `(1, 1)`. -/
theorem isTopHyperbolicPeriodicPtOfSplit_branchedShearMap_of_regular_periodic
    {q : BranchedTorusSurface} (hreg : q.1.2 ≠ 0)
    (hper : q ∈ Function.periodicPts ⇑branchedShearMap) :
    IsTopHyperbolicPeriodicPtOfSplit 1 1 branchedShearMap q := by
  obtain ⟨k, hk_pos, hkq⟩ := hper
  have hfix_p : ((toralAuto abs_det_branchedBaseMat) ^ k) (branchedTorusProj q) =
      branchedTorusProj q := by
    rw [← zpow_natCast, ← branchedTorusProj_branchedShearMap_zpow, zpow_natCast,
      homeomorph_pow_eq_iterate, hkq.eq]
  obtain ⟨h1, h32⟩ := sqrt_two_bounds
  set lam : ℝ := 3 - 2 * Real.sqrt 2; set lamInv : ℝ := 3 + 2 * Real.sqrt 2
  have hlam_pos : 0 < lam := by dsimp only [lam]; linarith
  have hlamInv_pow_gt : 1 < lamInv ^ k := one_lt_pow₀ (by dsimp only [lamInv]; linarith) hk_pos.ne'
  let c : ℝ := Real.log 2 / Real.log (lamInv ^ k)
  have hc_pos : 0 < c := div_pos (Real.log_pos (by norm_num)) (Real.log_pos hlamInv_pow_gt)
  have hpow_u : (lamInv ^ k) ^ c = 2 := by
    rw [Real.rpow_def_of_pos (lt_trans zero_lt_one hlamInv_pow_gt),
      mul_div_cancel₀ _ (Real.log_pos hlamInv_pow_gt).ne', Real.exp_log (by norm_num)]
  have hpow_s : (lam ^ k) ^ c = 1 / 2 := by
    have hmul : lam * lamInv = 1 := by
      have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      dsimp only [lam, lamInv]; nlinarith
    have hinv : lam ^ k = (lamInv ^ k)⁻¹ := by
      rw [← inv_pow]; congr 1; exact eq_inv_of_mul_eq_one_left hmul
    rw [hinv, Real.inv_rpow (lt_trans zero_lt_one hlamInv_pow_gt).le, hpow_u, one_div]
  let euc1 : EuclideanSpace ℝ (Fin 1) ≃ₜ ℝ :=
    { toFun := fun v ↦ v.ofLp 0, invFun := fun t ↦ WithLp.toLp 2 ![t]
      left_inv := fun v ↦ PiLp.ext fun i ↦ by fin_cases i; rfl
      right_inv := fun _ ↦ rfl
      continuous_toFun := PiLp.continuous_apply 2 _ 0
      continuous_invFun := (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ by
        fin_cases i; exact continuous_id) }
  let scale1 := (euc1.trans (signedRpowHomeomorph c hc_pos)).trans euc1.symm
  let Φ : EuclideanSpace ℝ (Fin 2) ≃ₜ EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) :=
    eigenLinearHomeomorph.trans (scale1.prodCongr scale1)
  have hΦ_zero : Φ 0 = (0, 0) := by
    apply Prod.ext <;> (apply PiLp.ext; intro i; fin_cases i)
    · change signedRpow c (inner ℝ (0 : EuclideanSpace ℝ (Fin 2)) branchedStableVec / _) = 0
      rw [inner_zero_left, zero_div]; simp [signedRpow, Real.zero_rpow hc_pos.ne']
    · change signedRpow c (inner ℝ (0 : EuclideanSpace ℝ (Fin 2)) branchedUnstableVec / _) = 0
      rw [inner_zero_left, zero_div]; simp [signedRpow, Real.zero_rpow hc_pos.ne']
  have hΦ_conj : ∀ v, Φ (euclideanMatrixCLM (branchedBaseMat ^ k) v) =
      linearHyperbolicModel 1 1 (Φ v) := fun v ↦ by
    change (scale1 (eigenLinearHomeomorph (euclideanMatrixCLM (branchedBaseMat ^ k) v)).1,
        scale1 (eigenLinearHomeomorph (euclideanMatrixCLM (branchedBaseMat ^ k) v)).2) = _
    rw [eigenLinearHomeomorph_map_pow]
    apply Prod.ext <;> (apply PiLp.ext; intro i; fin_cases i)
    · change signedRpow c (lam ^ k * ((eigenLinearHomeomorph v).1.ofLp 0)) =
        (1 / 2 : ℝ) * signedRpow c ((eigenLinearHomeomorph v).1.ofLp 0)
      rw [signedRpow_mul_pos (pow_pos hlam_pos k), hpow_s]
    · change signedRpow c (lamInv ^ k * ((eigenLinearHomeomorph v).2.ofLp 0)) =
        2 * signedRpow c ((eigenLinearHomeomorph v).2.ofLp 0)
      rw [signedRpow_mul_pos (lt_trans zero_lt_one hlamInv_pow_gt), hpow_u]
  let chart := branchedRegularChart q hreg
  let x₀ : EuclideanSpace ℝ (Fin 2) := Quotient.out q.1.1
  have hq_src : q ∈ chart.source := mem_branchedRegularChart_source q hreg
  have hchart_q : chart q = x₀ := by
    change (quarterBallOpenPartialHomeomorph 2 x₀).symm q.1.1 = x₀
    have hqe : (quarterBallOpenPartialHomeomorph 2 x₀) x₀ = q.1.1 := Quotient.out_eq q.1.1
    rw [← hqe]
    exact (quarterBallOpenPartialHomeomorph 2 x₀).left_inv (Metric.mem_ball_self (by norm_num))
  obtain ⟨δ₁, hδ₁_pos, -⟩ := Metric.isOpen_iff.mp chart.open_target x₀
    (hchart_q ▸ chart.map_source hq_src)
  let δ : ℝ := min δ₁ (1 / (2 * (‖euclideanMatrixCLM (branchedBaseMat ^ k)‖ + 1)))
  have hδ_pos : 0 < δ := lt_min hδ₁_pos (by positivity)
  let U_big : Set BranchedTorusSurface := chart.source ∩ chart ⁻¹' Metric.ball x₀ δ
  have hU_big_open : IsOpen U_big :=
    chart.continuousOn_toFun.isOpen_inter_preimage chart.open_source Metric.isOpen_ball
  have hq_big : q ∈ U_big :=
    ⟨hq_src, by rw [Set.mem_preimage, hchart_q]; exact Metric.mem_ball_self hδ_pos⟩
  let U : Set BranchedTorusSurface := U_big ∩ (branchedShearMap ^ k) ⁻¹' U_big
  have hU_open : IsOpen U :=
    hU_big_open.inter (hU_big_open.preimage (branchedShearMap ^ k).continuous)
  have hqU : q ∈ U := ⟨hq_big, by
    change (branchedShearMap ^ k) q ∈ U_big
    rw [homeomorph_pow_eq_iterate, hkq.eq]; exact hq_big⟩
  let W : Set (EuclideanSpace ℝ (Fin 2)) := chart.target ∩ chart.symm ⁻¹' U
  have hW_open : IsOpen W :=
    chart.continuousOn_invFun.isOpen_inter_preimage chart.open_target hU_open
  let shiftΦ : EuclideanSpace ℝ (Fin 2) ≃ₜ EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) :=
    (Homeomorph.subRight x₀).trans Φ
  let V := shiftΦ '' W
  have hto_mem : ∀ z : ↥U, chart z.1 ∈ W := fun z ↦
    ⟨chart.map_source z.2.1.1, by
      change chart.symm (chart z.1) ∈ U; rw [chart.left_inv z.2.1.1]; exact z.2⟩
  have hinv_mem : ∀ y : ↥V, chart.symm (shiftΦ.symm y.1) ∈ U := fun y ↦ by
    obtain ⟨u, hu, huy⟩ := y.2
    have hsu : shiftΦ.symm y.1 = u := by rw [← huy, shiftΦ.symm_apply_apply]
    rw [hsu]; exact hu.2
  let ψ : ↥U ≃ₜ ↥V :=
    { toFun := fun z ↦ ⟨shiftΦ (chart z.1), ⟨chart z.1, hto_mem z, rfl⟩⟩
      invFun := fun y ↦ ⟨chart.symm (shiftΦ.symm y.1), hinv_mem y⟩
      left_inv := fun z ↦ Subtype.ext (by
        change chart.symm (shiftΦ.symm (shiftΦ (chart z.1))) = z.1
        rw [shiftΦ.symm_apply_apply, chart.left_inv z.2.1.1])
      right_inv := fun y ↦ Subtype.ext (by
        obtain ⟨u, hu, huy⟩ := y.2
        have hsu : shiftΦ.symm y.1 = u := by rw [← huy, shiftΦ.symm_apply_apply]
        change shiftΦ (chart (chart.symm (shiftΦ.symm y.1))) = y.1
        rw [hsu, chart.right_inv hu.1, huy])
      continuous_toFun := Continuous.subtype_mk (shiftΦ.continuous.comp
        ((chart.continuousOn_toFun.mono (Set.inter_subset_left.trans Set.inter_subset_left)
          ).domRestrict)) _
      continuous_invFun := Continuous.subtype_mk (chart.continuousOn_invFun.comp_continuous
        (shiftΦ.symm.continuous.comp continuous_subtype_val) fun y ↦ by
          obtain ⟨u, hu, huy⟩ := y.2
          change shiftΦ.symm y.1 ∈ chart.target
          rw [← huy, shiftΦ.symm_apply_apply]; exact hu.1) hinv_mem }
  have hstep : ∀ z : ↥U, shiftΦ (chart ((branchedShearMap ^ k) z.1)) =
      linearHyperbolicModel 1 1 (ψ z).1 := fun z ↦ by
    set v : EuclideanSpace ℝ (Fin 2) := chart z.1 - x₀
    set w : EuclideanSpace ℝ (Fin 2) := chart ((branchedShearMap ^ k) z.1) - x₀
    have hmk_z : euclideanTorusMk 2 (x₀ + v) = branchedTorusProj z.1 := by
      rw [show x₀ + v = chart z.1 by simp [v]]
      exact (quarterBallOpenPartialHomeomorph 2 x₀).right_inv z.2.1.1.1.1
    have hmk_fz : euclideanTorusMk 2 (x₀ + w) = branchedTorusProj ((branchedShearMap ^ k) z.1) := by
      rw [show x₀ + w = chart ((branchedShearMap ^ k) z.1) by simp [w]]
      exact (quarterBallOpenPartialHomeomorph 2 x₀).right_inv z.2.2.1.1.1
    have hmk_eq : euclideanTorusMk 2 (x₀ + w) =
        euclideanTorusMk 2 (x₀ + euclideanMatrixCLM (branchedBaseMat ^ k) v) := by
      rw [hmk_fz, ← zpow_natCast, branchedTorusProj_branchedShearMap_zpow, zpow_natCast,
        ← hmk_z, homeomorph_pow_eq_iterate, coe_toralAuto, ← toralEndo_pow, map_add, map_add,
        toralEndo_mk (branchedBaseMat ^ k) v, map_add]
      have hfix_x₀ : toralEndo (branchedBaseMat ^ k) (euclideanTorusMk 2 x₀) =
          euclideanTorusMk 2 x₀ := by
        have hq_eq : euclideanTorusMk 2 x₀ = q.1.1 := Quotient.out_eq q.1.1
        rw [hq_eq, toralEndo_pow, ← coe_toralAuto abs_det_branchedBaseMat,
          ← homeomorph_pow_eq_iterate]
        exact hfix_p
      rw [hfix_x₀]
    have hdiff_mem : euclideanMatrixCLM (branchedBaseMat ^ k) v - w ∈ euclideanIntLattice 2 := by
      rw [show euclideanMatrixCLM (branchedBaseMat ^ k) v - w =
        (x₀ + euclideanMatrixCLM (branchedBaseMat ^ k) v) - (x₀ + w) by abel]
      exact euclideanTorusMk_eq_iff.mp hmk_eq.symm
    have hdiff_lt : ‖euclideanMatrixCLM (branchedBaseMat ^ k) v - w‖ < 1 := by
      have hv_lt : ‖v‖ < δ := by simpa [v, Metric.mem_ball, dist_eq_norm] using z.2.1.2
      have hw_lt : ‖w‖ < δ := by simpa [w, Metric.mem_ball, dist_eq_norm] using z.2.2.2
      have hle1 : ‖euclideanMatrixCLM (branchedBaseMat ^ k) v‖ ≤
          ‖euclideanMatrixCLM (branchedBaseMat ^ k)‖ * δ :=
        ((euclideanMatrixCLM (branchedBaseMat ^ k)).le_opNorm v).trans
          (mul_le_mul_of_nonneg_left hv_lt.le (norm_nonneg _))
      have hdenom : 0 < ‖euclideanMatrixCLM (branchedBaseMat ^ k)‖ + 1 := by positivity
      have hprod : (‖euclideanMatrixCLM (branchedBaseMat ^ k)‖ + 1) * δ ≤ 1 / 2 :=
        (mul_le_mul_of_nonneg_left (min_le_right _ _) hdenom.le).trans_eq
          (by field_simp [hdenom.ne'])
      linarith [norm_sub_le (euclideanMatrixCLM (branchedBaseMat ^ k) v) w]
    have hw_eq : w = euclideanMatrixCLM (branchedBaseMat ^ k) v := by
      by_contra hne
      have := one_le_norm_of_mem_euclideanIntLattice_ne_zero hdiff_mem
        (sub_ne_zero.mpr (Ne.symm hne))
      linarith
    change Φ w = linearHyperbolicModel 1 1 (Φ v); rw [hw_eq, hΦ_conj v]
  refine ⟨k, hk_pos, hkq, U, V, hU_open, shiftΦ.isOpenMap W hW_open, hqU, ψ,
    by change Φ (chart q - x₀) = (0, 0); rw [hchart_q, sub_self, hΦ_zero],
    fun z _ ↦ hstep z, fun z hv ↦ ?_⟩
  rw [← hstep z] at hv
  obtain ⟨u, huW, hu_eq⟩ := hv
  have hcu : chart ((branchedShearMap ^ k) z.1) = u := shiftΦ.injective hu_eq.symm
  have hmem : chart.symm (chart ((branchedShearMap ^ k) z.1)) ∈ U := hcu ▸ huW.2
  rwa [chart.left_inv z.2.2.1] at hmem

/-- Index-`1` topologically hyperbolic periodic points of `Dynamics.branchedShearMap` are dense in
`Dynamics.BranchedTorusSurface`. -/
theorem dense_topHyperbolicPeriodicPtsOfIndex_branchedShearMap :
    Dense (topHyperbolicPeriodicPtsOfIndex 2 1 branchedShearMap) := by
  rw [dense_iff_inter_open]; intro U hU ⟨q₀, hq₀U⟩
  have hreg_exists : ∃ q₁ ∈ U, q₁.1.2 ≠ 0 := by
    by_cases h0 : q₀.1.2 ≠ 0
    · exact ⟨q₀, hq₀U, h0⟩
    · have hw0 : q₀.1.2 = 0 := not_not.mp h0
      obtain ⟨a, b, hab⟩ := torusBranchFun_eq_zero_iff.mp
        (by rw [← q₀.2, hw0, zero_pow (by norm_num)])
      have hq₀_src : q₀ ∈ (branchedPointChart a b).source := by
        refine ⟨⟨WithLp.toLp 2 ![(a : ℝ) / 2, (b : ℝ) / 2], ⟨by simp, by simp⟩, hab.symm⟩, ?_⟩
        rw [hw0, norm_zero]; norm_num
      have hchart0 : branchedPointChart a b q₀ = 0 := by
        rw [branchedPointChart_apply, hw0]; apply PiLp.ext; intro i; fin_cases i <;> simp
      obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp
        ((branchedPointChart a b).continuousOn_invFun.isOpen_inter_preimage
          (branchedPointChart a b).open_target hU) 0
        ⟨hchart0 ▸ (branchedPointChart a b).map_source hq₀_src, by
          change (branchedPointChart a b).symm 0 ∈ U
          rw [← hchart0, (branchedPointChart a b).left_inv hq₀_src]; exact hq₀U⟩
      let v : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![r / 2, 0]
      have hv_norm : ‖v‖ = r / 2 := by
        have hsq : ‖v‖ ^ 2 = (r / 2) ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [v, abs_of_pos hr_pos]
        nlinarith [norm_nonneg v]
      have hv_mem : v ∈ (branchedPointChart a b).target ∩ (branchedPointChart a b).symm ⁻¹' U :=
        hr_sub (by rw [Metric.mem_ball, dist_zero_right, hv_norm]; linarith)
      refine ⟨(branchedPointChart a b).symm v, hv_mem.2, fun h0' ↦ ?_⟩
      have hre := congrArg (fun u : EuclideanSpace ℝ (Fin 2) ↦ u.ofLp 0)
        ((branchedPointChart a b).right_inv hv_mem.1)
      simp only [branchedPointChart_apply, h0', Complex.zero_re, v, Matrix.cons_val_zero] at hre
      linarith
  obtain ⟨q₁, hq₁U, hw₁⟩ := hreg_exists
  let chart := branchedRegularChart q₁ hw₁
  have hq₁_src : q₁ ∈ chart.source := mem_branchedRegularChart_source q₁ hw₁
  let W := chart.target ∩ chart.symm ⁻¹' U
  have hW_open : IsOpen W := chart.continuousOn_invFun.isOpen_inter_preimage chart.open_target hU
  have hW_ne : W.Nonempty := ⟨chart q₁, chart.map_source hq₁_src, by
    change chart.symm (chart q₁) ∈ U; rw [chart.left_inv hq₁_src]; exact hq₁U⟩
  obtain ⟨p, ⟨v, hvW, hvp⟩, ⟨m, hm_pos, hmp⟩⟩ :=
    dense_iff_inter_open.mp (dense_periodicPts_toralAuto abs_det_branchedBaseMat)
      (euclideanTorusMk 2 '' W) (QuotientAddGroup.isOpenQuotientMap_mk.isOpenMap W hW_open)
      (hW_ne.image _)
  let q₂ : BranchedTorusSurface := chart.symm v
  have hq₂_proj : branchedTorusProj q₂ = p := by
    have h1 : euclideanTorusMk 2 (chart q₂) = branchedTorusProj q₂ :=
      (quarterBallOpenPartialHomeomorph 2 (Quotient.out q₁.1.1)).right_inv
        (chart.map_target hvW.1).1.1
    rw [← h1, chart.right_inv hvW.1, hvp]
  have hw₂ : q₂.1.2 ≠ 0 := fun h0 ↦ by
    have hdiv : torusBranchFun (euclideanTorusMk 2 v) / torusBranchFun q₁.1.1 ∈ Complex.slitPlane :=
      hvW.1.2
    have hfp0 : torusBranchFun (euclideanTorusMk 2 v) = 0 := by
      rw [hvp, ← hq₂_proj, branchedTorusProj_apply, ← q₂.2, h0, zero_pow (by norm_num)]
    rw [hfp0, zero_div] at hdiv
    exact Complex.slitPlane_ne_zero hdiv rfl
  have hm_proj : branchedTorusProj ((branchedShearMap ^ m) q₂) = branchedTorusProj q₂ := by
    rw [← zpow_natCast, branchedTorusProj_branchedShearMap_zpow, zpow_natCast, hq₂_proj,
      homeomorph_pow_eq_iterate, hmp.eq]
  have hpow2 : (branchedShearMap ^ (2 * m)) q₂ = q₂ := by
    have hsq : ((branchedShearMap ^ m) q₂).1.2 ^ 2 = q₂.1.2 ^ 2 := by
      rw [((branchedShearMap ^ m) q₂).2, q₂.2, show ((branchedShearMap ^ m) q₂).1.1 = q₂.1.1 from
        hm_proj]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with hpos | hneg
    · have h1 : (branchedShearMap ^ m) q₂ = q₂ := Subtype.ext (Prod.ext hm_proj hpos)
      rw [two_mul, pow_add, Homeomorph.mul_apply, h1, h1]
    · have h1 : (branchedShearMap ^ m) q₂ = branchedTorusSwap q₂ :=
        Subtype.ext (Prod.ext hm_proj hneg)
      have hcomm : ∀ n : ℕ, ∀ x, (branchedShearMap ^ n) (branchedTorusSwap x) =
          branchedTorusSwap ((branchedShearMap ^ n) x) := fun n ↦ by
        induction n with
        | zero => intro _; rfl
        | succ n ih => intro x; rw [pow_succ', Homeomorph.mul_apply, Homeomorph.mul_apply, ih,
            branchedShearMap_comm_swap]
      rw [two_mul, pow_add, Homeomorph.mul_apply, h1, hcomm m q₂, h1]
      exact Subtype.ext (Prod.ext rfl (neg_neg q₂.1.2))
  have hper2 : Function.IsPeriodicPt (⇑branchedShearMap) (2 * m) q₂ := by
    change (⇑branchedShearMap)^[2 * m] q₂ = q₂; rwa [← homeomorph_pow_eq_iterate]
  exact ⟨q₂, hvW.2, by omega,
    isTopHyperbolicPeriodicPtOfSplit_branchedShearMap_of_regular_periodic hw₂
      ⟨2 * m, by omega, hper2⟩⟩

/-- All topologically hyperbolic periodic points of `Dynamics.branchedShearMap` are dense in
`Dynamics.BranchedTorusSurface`. -/
theorem dense_topHyperbolicPeriodicPts_branchedShearMap :
    Dense (topHyperbolicPeriodicPts 2 branchedShearMap) :=
  dense_topHyperbolicPeriodicPtsOfIndex_branchedShearMap.mono fun _ hp ↦
    mem_topHyperbolicPeriodicPts_iff.mpr ⟨1, by omega,
      (mem_topHyperbolicPeriodicPtsOfIndex_iff.mp hp).2⟩

/-- `Dynamics.branchedShearMap` admits at least one index-`1` topologically hyperbolic periodic
point. -/
theorem nonempty_topHyperbolicPeriodicPtsOfIndex_branchedShearMap :
    (topHyperbolicPeriodicPtsOfIndex 2 1 branchedShearMap).Nonempty :=
  dense_topHyperbolicPeriodicPtsOfIndex_branchedShearMap.nonempty

end DenseRegularPeriodic

/-! ### 2. Four-prong obstruction and nonempty local-product singular set -/

section SingularSet

private lemma norm_branchedStableVec_bounds :
    1 ≤ ‖branchedStableVec‖ ∧ ‖branchedStableVec‖ ≤ 2 := by
  obtain ⟨h1, h32⟩ := sqrt_two_bounds
  have hsq : ‖branchedStableVec‖ ^ 2 = 4 - 2 * Real.sqrt 2 := by
    have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [Real.norm_eq_abs, sq_abs, branchedStableVec_zero, branchedStableVec_one]; nlinarith
  exact ⟨by nlinarith [norm_nonneg branchedStableVec], by nlinarith [norm_nonneg branchedStableVec]⟩

private lemma norm_branchedUnstableVec_bounds :
    1 ≤ ‖branchedUnstableVec‖ ∧ ‖branchedUnstableVec‖ ≤ 3 := by
  obtain ⟨h1, h32⟩ := sqrt_two_bounds
  have hsq : ‖branchedUnstableVec‖ ^ 2 = 4 + 2 * Real.sqrt 2 := by
    have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [Real.norm_eq_abs, sq_abs, branchedUnstableVec_zero, branchedUnstableVec_one]
    nlinarith
  exact ⟨by nlinarith [norm_nonneg branchedUnstableVec],
    by nlinarith [norm_nonneg branchedUnstableVec]⟩

private lemma norm_torusBranchFun_mk_le_linear (v : EuclideanSpace ℝ (Fin 2)) :
    ‖torusBranchFun (euclideanTorusMk 2 v)‖ ≤ 4 * Real.pi * ‖v‖ := by
  rw [torusBranchFun_mk]
  have hsin : ∀ i : Fin 2, |Real.sin (2 * Real.pi * v.ofLp i)| ≤ 2 * Real.pi * ‖v‖ := fun i ↦
    calc |Real.sin (2 * Real.pi * v.ofLp i)| ≤ |2 * Real.pi * v.ofLp i| := Real.abs_sin_le_abs
      _ = 2 * Real.pi * |v.ofLp i| := by
          rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
      _ ≤ 2 * Real.pi * ‖v‖ := mul_le_mul_of_nonneg_left
          ((Real.norm_eq_abs _).symm.trans_le (PiLp.norm_apply_le v i)) (by positivity)
  have htri := norm_add_le (Real.sin (2 * Real.pi * v.ofLp 0) : ℂ)
    ((Real.sin (2 * Real.pi * v.ofLp 1) : ℂ) * Complex.I)
  rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs] at htri
  linarith [hsin 0, hsin 1]

private lemma dist_origin_le_of_mk_smul {v : EuclideanSpace ℝ (Fin 2)} {C t η : ℝ}
    (hv : ‖v‖ ≤ C) (ht1 : |t| * C < η) (ht2 : 4 * Real.pi * (|t| * C) < η ^ 2) (hη : 0 < η)
    {q : BranchedTorusSurface} (hproj : branchedTorusProj q = euclideanTorusMk 2 (t • v)) :
    dist q branchedOrigin < η := by
  have hnv : ‖t • v‖ ≤ |t| * C := by
    rw [norm_smul, Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_left hv (abs_nonneg t)
  have hd1 : dist (branchedTorusProj q) 0 < η := by
    rw [hproj, dist_zero_right, euclideanTorusMk_apply]
    exact QuotientAddGroup.norm_mk_le_norm.trans_lt (hnv.trans_lt ht1)
  have hd2 : ‖q.1.2‖ < η := by
    have hsq : ‖q.1.2‖ ^ 2 < η ^ 2 := by
      rw [← norm_pow, q.2, show q.1.1 = euclideanTorusMk 2 (t • v) from hproj]
      exact (norm_torusBranchFun_mk_le_linear _).trans_lt
        ((mul_le_mul_of_nonneg_left hnv (by positivity)).trans_lt ht2)
    nlinarith [norm_nonneg q.1.2]
  exact max_lt hd1 (by simpa [dist_zero_right] using hd2)

private lemma ray_small_scale {C η δ : ℝ} (hC : 0 < C) (hη : 0 < η) (hδ : 0 < δ) :
    ∃ t₀ ∈ Set.Ioc (0 : ℝ) (1 / 8),
      t₀ * C < min η δ ∧ 4 * Real.pi * (t₀ * C) < (min η δ) ^ 2 := by
  let m := min η δ; have hm : 0 < m := lt_min hη hδ
  let t₀ : ℝ := min (1 / 8) (min (m / (2 * C)) (m ^ 2 / (8 * Real.pi * C)))
  refine ⟨t₀, ⟨lt_min (by norm_num) (lt_min (by positivity) (by positivity)), min_le_left _ _⟩,
    ?_, ?_⟩
  · have h1 : t₀ ≤ m / (2 * C) := (min_le_right _ _).trans (min_le_left _ _)
    calc t₀ * C ≤ (m / (2 * C)) * C := mul_le_mul_of_nonneg_right h1 hC.le
      _ = m / 2 := by field_simp [hC.ne']
      _ < m := half_lt_self hm
  · have h2 : t₀ ≤ m ^ 2 / (8 * Real.pi * C) := (min_le_right _ _).trans (min_le_right _ _)
    calc 4 * Real.pi * (t₀ * C)
        ≤ 4 * Real.pi * ((m ^ 2 / (8 * Real.pi * C)) * C) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h2 hC.le) (by positivity)
      _ = m ^ 2 / 2 := by field_simp [Real.pi_ne_zero, hC.ne']; ring
      _ < m ^ 2 := half_lt_self (sq_pos_of_pos hm)

private lemma mem_localStableSet_origin_of_ray {η t : ℝ} (hη : 0 < η)
    (ht1 : |t| * 2 < η) (ht2 : 4 * Real.pi * (|t| * 2) < η ^ 2)
    {q : BranchedTorusSurface}
    (hproj : branchedTorusProj q = euclideanTorusMk 2 (t • branchedStableVec)) :
    q ∈ localStableSet branchedShearMap η branchedOrigin := by
  obtain ⟨h1, h32⟩ := sqrt_two_bounds
  set lam : ℝ := 3 - 2 * Real.sqrt 2
  have hlam0 : 0 < lam := by dsimp only [lam]; linarith
  have hlam1 : lam < 1 := by dsimp only [lam]; linarith
  rw [mem_localStableSet_iff]; intro n
  rw [homeomorph_zpow_fixed_of_fixed branchedShearMap_branchedOrigin (n : ℤ), dist_comm]
  have hproj_n : branchedTorusProj ((branchedShearMap ^ (n : ℤ)) q) =
      euclideanTorusMk 2 ((lam ^ n * t) • branchedStableVec) := by
    rw [branchedTorusProj_branchedShearMap_zpow, hproj, homeomorph_zpow_natCast_eq_iterate,
      coe_toralAuto, ← toralEndo_pow, toralEndo_mk, map_smul,
      map_pow_eigenvector _ euclideanMatrixCLM_branchedBaseMat_stableVec n, smul_smul, mul_comm]
  have hle : |lam ^ n * t| ≤ |t| := by
    rw [abs_mul, abs_of_pos (pow_pos hlam0 n)]
    exact mul_le_of_le_one_left (abs_nonneg t) (pow_le_one₀ hlam0.le hlam1.le)
  exact (dist_origin_le_of_mk_smul norm_branchedStableVec_bounds.2 (by linarith)
    (by nlinarith [Real.pi_pos]) hη hproj_n).le

private lemma mem_localUnstableSet_origin_of_ray {η t : ℝ} (hη : 0 < η)
    (ht1 : |t| * 3 < η) (ht2 : 4 * Real.pi * (|t| * 3) < η ^ 2)
    {q : BranchedTorusSurface}
    (hproj : branchedTorusProj q = euclideanTorusMk 2 (t • branchedUnstableVec)) :
    q ∈ localUnstableSet branchedShearMap η branchedOrigin := by
  obtain ⟨h1, h32⟩ := sqrt_two_bounds
  set lam : ℝ := 3 - 2 * Real.sqrt 2
  have hlam0 : 0 < lam := by dsimp only [lam]; linarith
  have hlam1 : lam < 1 := by dsimp only [lam]; linarith
  rw [mem_localUnstableSet_iff]; intro n
  rw [homeomorph_zpow_fixed_of_fixed branchedShearMap_branchedOrigin (-(n : ℤ)), dist_comm]
  have hproj_n : branchedTorusProj ((branchedShearMap ^ (-(n : ℤ))) q) =
      euclideanTorusMk 2 ((lam ^ n * t) • branchedUnstableVec) := by
    rw [branchedTorusProj_branchedShearMap_zpow, hproj, ← homeomorph_symm_zpow_apply,
      toralAuto_symm, homeomorph_zpow_natCast_eq_iterate, coe_toralAuto, ← toralEndo_pow,
      toralEndo_mk, map_smul,
      map_pow_eigenvector _ euclideanMatrixCLM_inv_branchedBaseMat_unstableVec n, smul_smul,
      mul_comm]
  have hle : |lam ^ n * t| ≤ |t| := by
    rw [abs_mul, abs_of_pos (pow_pos hlam0 n)]
    exact mul_le_of_le_one_left (abs_nonneg t) (pow_le_one₀ hlam0.le hlam1.le)
  exact (dist_origin_le_of_mk_smul norm_branchedUnstableVec_bounds.2 (by linarith)
    (by nlinarith [Real.pi_pos]) hη hproj_n).le

private lemma stable_ray_of_localStableSet_origin {η : ℝ} (hη : 0 < η)
    (hscale : (1 + ‖euclideanMatrixCLM branchedBaseMat‖) * (2 * η) < 1)
    {q : BranchedTorusSurface} (hq : q ∈ localStableSet branchedShearMap η branchedOrigin)
    (hq_dist : dist q branchedOrigin < 2 * η) :
    ∃ a : ℝ, |a| < 2 * η ∧ branchedTorusProj q = euclideanTorusMk 2 (a • branchedStableVec) := by
  obtain ⟨v₀, hv₀_mk, hv₀_lt⟩ := QuotientAddGroup.norm_lt_iff.mp
    (by simpa only [branchedTorusProj_branchedOrigin, dist_zero_right] using
      (dist_branchedTorusProj_le q branchedOrigin).trans_lt hq_dist)
  have hhv₀ : euclideanTorusMk 2 v₀ = branchedTorusProj q := hv₀_mk
  have horb : ∀ j : ℕ, (⇑(toralEndo branchedBaseMat))^[j] (euclideanTorusMk 2 v₀) ∈
      euclideanTorusMk 2 '' Metric.ball 0 (2 * η) := fun j ↦ by
    have hj := mem_localStableSet_iff.mp hq j
    rw [homeomorph_zpow_fixed_of_fixed branchedShearMap_branchedOrigin (j : ℤ)] at hj
    have h1 := (dist_branchedTorusProj_le _ _).trans hj
    rw [branchedTorusProj_branchedOrigin, branchedTorusProj_branchedShearMap_zpow,
      homeomorph_zpow_natCast_eq_iterate, coe_toralAuto, ← hhv₀] at h1
    have h2 : ‖(⇑(toralEndo branchedBaseMat))^[j] (euclideanTorusMk 2 v₀)‖ < 2 * η := by
      rw [← dist_zero_left]; linarith
    obtain ⟨m, hm_eq, hm_lt⟩ := QuotientAddGroup.norm_lt_iff.mp h2
    exact ⟨m, by simpa [Metric.mem_ball, dist_zero_right] using hm_lt, hm_eq⟩
  have hbdd := norm_iterate_euclideanMatrixCLM_lt_of_forall_toralEndo_mem branchedBaseMat hscale
    hv₀_lt horb
  set p := eigenLinearHomeomorph v₀
  have hv₀_eq : v₀ = p.1.ofLp 0 • branchedStableVec + p.2.ofLp 0 • branchedUnstableVec :=
    (eigenLinearHomeomorph.symm_apply_apply v₀).symm
  obtain ⟨h1, h32⟩ := sqrt_two_bounds
  have hlamInv_gt : 1 < 3 + 2 * Real.sqrt 2 := by linarith
  have hb0 : p.2.ofLp 0 = 0 := by
    by_contra hb_ne
    have hpos : 0 < |p.2.ofLp 0| * ‖branchedUnstableVec‖ :=
      mul_pos (abs_pos.mpr hb_ne) (norm_pos_iff.mpr branchedUnstableVec_ne_zero)
    obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt (2 * η / (|p.2.ofLp 0| * ‖branchedUnstableVec‖))
      hlamInv_gt
    have hgt : 2 * η < (3 + 2 * Real.sqrt 2) ^ N * (|p.2.ofLp 0| * ‖branchedUnstableVec‖) :=
      (div_lt_iff₀ hpos).mp hN
    have hit : (⇑(euclideanMatrixCLM branchedBaseMat))^[N] v₀ =
        ((3 - 2 * Real.sqrt 2) ^ N * p.1.ofLp 0) • branchedStableVec +
          ((3 + 2 * Real.sqrt 2) ^ N * p.2.ofLp 0) • branchedUnstableVec := by
      rw [euclideanMatrixCLM_iterate_apply, hv₀_eq, map_add, map_smul, map_smul,
        map_pow_eigenvector _ euclideanMatrixCLM_branchedBaseMat_stableVec N,
        map_pow_eigenvector _ euclideanMatrixCLM_branchedBaseMat_unstableVec N,
        smul_smul, smul_smul, mul_comm (p.1.ofLp 0), mul_comm (p.2.ofLp 0)]
    have hnsq : ‖(⇑(euclideanMatrixCLM branchedBaseMat))^[N] v₀‖ ^ 2 =
        ‖((3 - 2 * Real.sqrt 2) ^ N * p.1.ofLp 0) • branchedStableVec‖ ^ 2 +
          ‖((3 + 2 * Real.sqrt 2) ^ N * p.2.ofLp 0) • branchedUnstableVec‖ ^ 2 := by
      rw [hit, norm_add_sq_real, inner_smul_left, inner_smul_right,
        inner_branchedStableVec_branchedUnstableVec, mul_zero, mul_zero, mul_zero, add_zero]
    have hunorm : ‖((3 + 2 * Real.sqrt 2) ^ N * p.2.ofLp 0) • branchedUnstableVec‖ =
        (3 + 2 * Real.sqrt 2) ^ N * (|p.2.ofLp 0| * ‖branchedUnstableVec‖) := by
      rw [norm_smul, Real.norm_eq_abs, abs_mul,
        abs_of_pos (pow_pos (lt_trans zero_lt_one hlamInv_gt) N), mul_assoc]
    have hge : ‖((3 + 2 * Real.sqrt 2) ^ N * p.2.ofLp 0) • branchedUnstableVec‖ ≤
        ‖(⇑(euclideanMatrixCLM branchedBaseMat))^[N] v₀‖ := by
      nlinarith [sq_nonneg ‖((3 - 2 * Real.sqrt 2) ^ N * p.1.ofLp 0) • branchedStableVec‖,
        norm_nonneg ((⇑(euclideanMatrixCLM branchedBaseMat))^[N] v₀),
        norm_nonneg (((3 + 2 * Real.sqrt 2) ^ N * p.2.ofLp 0) • branchedUnstableVec)]
    linarith [hbdd N]
  have hv₀_s : v₀ = p.1.ofLp 0 • branchedStableVec := by rw [hv₀_eq, hb0, zero_smul, add_zero]
  refine ⟨p.1.ofLp 0, ?_, by rw [← hv₀_s]; exact hhv₀.symm⟩
  have hn : ‖v₀‖ = |p.1.ofLp 0| * ‖branchedStableVec‖ := by rw [hv₀_s, norm_smul, Real.norm_eq_abs]
  nlinarith [norm_branchedStableVec_bounds.1, abs_nonneg (p.1.ofLp 0)]

private lemma sign_const_of_ne_zero_Ioo {f : ℝ → ℝ} {a b : ℝ}
    (hf : ContinuousOn f (Set.Ioo a b)) (hne : ∀ s ∈ Set.Ioo a b, f s ≠ 0)
    {s₁ s₂ : ℝ} (hs₁ : s₁ ∈ Set.Ioo a b) (hs₂ : s₂ ∈ Set.Ioo a b) :
    (0 < f s₁) ↔ (0 < f s₂) := by
  have hmono : ∀ {u v}, u ∈ Set.Ioo a b → v ∈ Set.Ioo a b → u ≤ v →
      ((0 < f u) ↔ (0 < f v)) := fun {u v} hu hv huv ↦ by
    have hsub : Set.Icc u v ⊆ Set.Ioo a b := fun _ hx ↦
      ⟨lt_of_lt_of_le hu.1 hx.1, lt_of_le_of_lt hx.2 hv.2⟩
    refine ⟨fun hfu ↦ by
        by_contra hfv
        obtain ⟨c, hc, hfc⟩ := intermediate_value_Icc' huv (hf.mono hsub)
          ⟨(lt_of_le_of_ne (not_lt.mp hfv) (hne v hv)).le, hfu.le⟩
        exact hne c (hsub hc) hfc,
      fun hfv ↦ by
        by_contra hfu
        obtain ⟨c, hc, hfc⟩ := intermediate_value_Icc huv (hf.mono hsub)
          ⟨(lt_of_le_of_ne (not_lt.mp hfu) (hne u hu)).le, hfv.le⟩
        exact hne c (hsub hc) hfc⟩
  rcases le_total s₁ s₂ with hle | hle
  · exact hmono hs₁ hs₂ hle
  · exact (hmono hs₂ hs₁ hle).symm

private lemma norm_toLp_fin1 (s : ℝ) : ‖(WithLp.toLp 2 ![s] : EuclideanSpace ℝ (Fin 1))‖ = |s| := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_one]; simp [Real.sqrt_sq_eq_abs]

private lemma not_hasLocalProductAt_origin_zero {c η : ℝ}
    (hfc : IsTwoSidedExpansiveWith c branchedShearMap)
    (hη_pos : 0 < η) (h2η_le_c : 2 * η ≤ c)
    (hlp : HasLocalProductAt 0 2 branchedShearMap branchedOrigin) : False := by
  obtain ⟨U, hU, φ, ρ, hρ_pos, ⟨h0U, hφ0⟩, hslice⟩ :=
    exists_local_box_chart_at_point hfc hη_pos h2η_le_c hlp
  have hbox_open : IsOpen (Subtype.val '' {z : ↥U |
      (φ z).1 ∈ Metric.ball 0 ρ ∧ (φ z).2 ∈ Metric.ball 0 ρ}) :=
    hU.isOpenMap_subtype_val _ ((Metric.isOpen_ball.preimage
      (continuous_fst.comp φ.continuous)).inter
      (Metric.isOpen_ball.preimage (continuous_snd.comp φ.continuous)))
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.isOpen_iff.mp hbox_open branchedOrigin
    ⟨⟨branchedOrigin, h0U⟩, by
      change (φ ⟨branchedOrigin, h0U⟩).1 ∈ Metric.ball 0 ρ ∧
        (φ ⟨branchedOrigin, h0U⟩).2 ∈ Metric.ball 0 ρ
      rw [hφ0]; exact ⟨Metric.mem_ball_self hρ_pos, Metric.mem_ball_self hρ_pos⟩, rfl⟩
  obtain ⟨t, ⟨ht0, ht8⟩, ht1, ht2⟩ := ray_small_scale (by norm_num : (0 : ℝ) < 2) hη_pos hδ_pos
  obtain ⟨q, hq_proj⟩ := surjective_branchedTorusProj (euclideanTorusMk 2 (t • branchedStableVec))
  have habs : |t| = t := abs_of_pos ht0
  obtain ⟨qSub, ⟨hq1, hq2⟩, hq_val⟩ := hδ ((dist_origin_le_of_mk_smul
    norm_branchedStableVec_bounds.2 (habs.symm ▸ ht1) (habs.symm ▸ ht2)
    (lt_min hη_pos hδ_pos) hq_proj).trans_le (min_le_right _ _))
  have hq_ls : (qSub : BranchedTorusSurface) ∈ localStableSet branchedShearMap η branchedOrigin :=
    hq_val ▸ mem_localStableSet_origin_of_ray hη_pos (habs.symm ▸ ht1.trans_le (min_le_left _ _))
      (habs.symm ▸ ht2.trans_le (by nlinarith [min_le_left η δ, lt_min hη_pos hδ_pos])) hq_proj
  have hiff := (hslice ⟨branchedOrigin, h0U⟩ qSub (by rw [hφ0]; exact Metric.mem_ball_self hρ_pos)
    (by rw [hφ0]; exact Metric.mem_ball_self hρ_pos) hq1 hq2).1
  rw [hφ0] at hiff
  have hq_eq : (qSub : BranchedTorusSurface) = branchedOrigin :=
    congrArg (Subtype.val : ↥U → BranchedTorusSurface)
      (φ.injective (show φ qSub = φ ⟨branchedOrigin, h0U⟩ from by
        rw [hφ0]; exact Prod.ext (Subsingleton.elim _ _) (hiff.mp hq_ls)))
  have him : (q.1.2 ^ 2).im = Real.sin (2 * Real.pi * t) := by
    rw [q.2, show q.1.1 = euclideanTorusMk 2 (t • branchedStableVec) from hq_proj,
      torusBranchFun_mk_im]; simp
  rw [← hq_val, hq_eq, branchedOrigin_coord, zero_pow (by norm_num), Complex.zero_im] at him
  linarith [Real.sin_pos_of_pos_of_lt_pi (by positivity : 0 < 2 * Real.pi * t)
    (by nlinarith [Real.pi_pos])]

private lemma not_hasLocalProductAt_origin_two {c η : ℝ}
    (hfc : IsTwoSidedExpansiveWith c branchedShearMap)
    (hη_pos : 0 < η) (h2η_le_c : 2 * η ≤ c)
    (hlp : HasLocalProductAt 2 0 branchedShearMap branchedOrigin) : False := by
  obtain ⟨U, hU, φ, ρ, hρ_pos, ⟨h0U, hφ0⟩, hslice⟩ :=
    exists_local_box_chart_at_point hfc hη_pos h2η_le_c hlp
  have hbox_open : IsOpen (Subtype.val '' {z : ↥U |
      (φ z).1 ∈ Metric.ball 0 ρ ∧ (φ z).2 ∈ Metric.ball 0 ρ}) :=
    hU.isOpenMap_subtype_val _ ((Metric.isOpen_ball.preimage
      (continuous_fst.comp φ.continuous)).inter
      (Metric.isOpen_ball.preimage (continuous_snd.comp φ.continuous)))
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.isOpen_iff.mp hbox_open branchedOrigin
    ⟨⟨branchedOrigin, h0U⟩, by
      change (φ ⟨branchedOrigin, h0U⟩).1 ∈ Metric.ball 0 ρ ∧
        (φ ⟨branchedOrigin, h0U⟩).2 ∈ Metric.ball 0 ρ
      rw [hφ0]; exact ⟨Metric.mem_ball_self hρ_pos, Metric.mem_ball_self hρ_pos⟩, rfl⟩
  obtain ⟨t, ⟨ht0, ht8⟩, ht1, ht2⟩ := ray_small_scale (by norm_num : (0 : ℝ) < 3) hη_pos hδ_pos
  obtain ⟨q, hq_proj⟩ := surjective_branchedTorusProj (euclideanTorusMk 2 (t • branchedUnstableVec))
  have habs : |t| = t := abs_of_pos ht0
  obtain ⟨qSub, ⟨hq1, hq2⟩, hq_val⟩ := hδ ((dist_origin_le_of_mk_smul
    norm_branchedUnstableVec_bounds.2 (habs.symm ▸ ht1) (habs.symm ▸ ht2)
    (lt_min hη_pos hδ_pos) hq_proj).trans_le (min_le_right _ _))
  have hq_lu : (qSub : BranchedTorusSurface) ∈ localUnstableSet branchedShearMap η branchedOrigin :=
    hq_val ▸ mem_localUnstableSet_origin_of_ray hη_pos (habs.symm ▸ ht1.trans_le (min_le_left _ _))
      (habs.symm ▸ ht2.trans_le (by nlinarith [min_le_left η δ, lt_min hη_pos hδ_pos])) hq_proj
  have hiff := (hslice ⟨branchedOrigin, h0U⟩ qSub (by rw [hφ0]; exact Metric.mem_ball_self hρ_pos)
    (by rw [hφ0]; exact Metric.mem_ball_self hρ_pos) hq1 hq2).2
  rw [hφ0] at hiff
  have hq_eq : (qSub : BranchedTorusSurface) = branchedOrigin :=
    congrArg (Subtype.val : ↥U → BranchedTorusSurface)
      (φ.injective (show φ qSub = φ ⟨branchedOrigin, h0U⟩ from by
        rw [hφ0]; exact Prod.ext (hiff.mp hq_lu) (Subsingleton.elim _ _)))
  have him : (q.1.2 ^ 2).im = Real.sin (2 * Real.pi * t) := by
    rw [q.2, show q.1.1 = euclideanTorusMk 2 (t • branchedUnstableVec) from hq_proj,
      torusBranchFun_mk_im]; simp
  rw [← hq_val, hq_eq, branchedOrigin_coord, zero_pow (by norm_num), Complex.zero_im] at him
  linarith [Real.sin_pos_of_pos_of_lt_pi (by positivity : 0 < 2 * Real.pi * t)
    (by nlinarith [Real.pi_pos])]

private lemma four_quadrants_not_covered_by_two (pPos pNeg : Bool × Bool)
    (h1 : (true, true) = pPos ∨ (true, true) = pNeg)
    (h2 : (false, false) = pPos ∨ (false, false) = pNeg)
    (h3 : (true, false) = pPos ∨ (true, false) = pNeg)
    (h4 : (false, true) = pPos ∨ (false, true) = pNeg) : False := by
  rcases pPos with ⟨a₁, a₂⟩; rcases pNeg with ⟨b₁, b₂⟩
  cases a₁ <;> cases a₂ <;> cases b₁ <;> cases b₂ <;> simp_all

/-- The distinguished $4$-prong branch point `Dynamics.branchedOrigin` lies in the
$2$-dimensional local-product singular set of `Dynamics.branchedShearMap`. -/
theorem mem_localProductSingularSet_origin_branchedShearMap :
    branchedOrigin ∈ localProductSingularSet 2 branchedShearMap := by
  rw [mem_localProductSingularSet_iff, mem_localProductRegularLocus_iff]
  rintro ⟨r, hr_le, hlp⟩
  obtain ⟨c, hfc⟩ := isTwoSidedExpansive_branchedShearMap
  let η : ℝ := min (c / 2) (min (1 / 8) (1 / (4 * (1 + ‖euclideanMatrixCLM branchedBaseMat‖))))
  have hη_pos : 0 < η := lt_min (half_pos hfc.1) (lt_min (by norm_num) (by positivity))
  have h2η_le_c : 2 * η ≤ c := by linarith [min_le_left (c / 2) (min (1 / 8)
    (1 / (4 * (1 + ‖euclideanMatrixCLM branchedBaseMat‖))))]
  have h2η_le : 2 * η ≤ 1 / 4 := by
    have h8 : η ≤ 1 / 8 := (min_le_right _ _).trans (min_le_left _ _); linarith
  have hscale : (1 + ‖euclideanMatrixCLM branchedBaseMat‖) * (2 * η) < 1 := by
    have hpos : 0 < 1 + ‖euclideanMatrixCLM branchedBaseMat‖ := by positivity
    calc (1 + ‖euclideanMatrixCLM branchedBaseMat‖) * (2 * η)
        ≤ (1 + ‖euclideanMatrixCLM branchedBaseMat‖) *
            (2 * (1 / (4 * (1 + ‖euclideanMatrixCLM branchedBaseMat‖)))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            ((min_le_right _ _).trans (min_le_right _ _)) (by norm_num)) hpos.le
      _ = 1 / 2 := by field_simp [hpos.ne']; ring
      _ < 1 := by norm_num
  have hr1 : r = 1 := by
    by_contra hne
    have h02 : r = 0 ∨ r = 2 := by omega
    rcases h02 with rfl | rfl
    · exact not_hasLocalProductAt_origin_zero hfc hη_pos h2η_le_c hlp
    · exact not_hasLocalProductAt_origin_two hfc hη_pos h2η_le_c hlp
  subst hr1
  obtain ⟨U, hU, φ, ρ, hρ_pos, ⟨h0U, hφ0⟩, hslice⟩ :=
    exists_local_box_chart_at_point hfc hη_pos h2η_le_c hlp
  let γ : ℝ → BranchedTorusSurface :=
    fun s ↦ (φ.symm (WithLp.toLp 2 ![s], 0) : BranchedTorusSurface)
  have hγ_cont : Continuous γ := continuous_subtype_val.comp (φ.symm.continuous.comp
    (((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ by
      fin_cases i; exact continuous_id)).prodMk continuous_const))
  have hγ0 : γ 0 = branchedOrigin := by
    have hz : (WithLp.toLp 2 ![(0 : ℝ)] : EuclideanSpace ℝ (Fin 1)) = 0 :=
      PiLp.ext fun i ↦ by fin_cases i; rfl
    change (φ.symm (WithLp.toLp 2 ![(0 : ℝ)], 0) : BranchedTorusSurface) = branchedOrigin
    rw [hz, ← hφ0, φ.symm_apply_apply]
  obtain ⟨ρ₂, hρ₂_pos, hρ₂⟩ := Metric.isOpen_iff.mp
    (Metric.isOpen_ball.preimage hγ_cont : IsOpen (γ ⁻¹' Metric.ball branchedOrigin (2 * η))) 0
    (by rw [Set.mem_preimage, hγ0]; exact Metric.mem_ball_self (by positivity))
  let ρ' : ℝ := min ρ ρ₂; have hρ'_pos : 0 < ρ' := lt_min hρ_pos hρ₂_pos
  have hγ_ne_axes : ∀ s ∈ Set.Ioo (-ρ') ρ', s ≠ 0 →
      (γ s).1.2.re ≠ 0 ∧ (γ s).1.2.im ≠ 0 := fun s hs hs0 ↦ by
    have hs_norm : ‖(WithLp.toLp 2 ![s] : EuclideanSpace ℝ (Fin 1))‖ < ρ := by
      rw [norm_toLp_fin1, abs_lt]
      exact ⟨by linarith [hs.1, min_le_left ρ ρ₂], by linarith [hs.2, min_le_left ρ ρ₂]⟩
    have hγ_ls : γ s ∈ localStableSet branchedShearMap η branchedOrigin := by
      have hiff := (hslice ⟨branchedOrigin, h0U⟩ (φ.symm (WithLp.toLp 2 ![s], 0))
        (by rw [hφ0]; exact Metric.mem_ball_self hρ_pos)
        (by rw [hφ0]; exact Metric.mem_ball_self hρ_pos)
        (by rw [φ.apply_symm_apply, Metric.mem_ball, dist_zero_right]; exact hs_norm)
        (by rw [φ.apply_symm_apply]; exact Metric.mem_ball_self hρ_pos)).1
      rw [hφ0, φ.apply_symm_apply] at hiff; exact hiff.mpr rfl
    have hγ_dist : dist (γ s) branchedOrigin < 2 * η := hρ₂ (by
      rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_lt]
      exact ⟨by linarith [hs.1, min_le_right ρ ρ₂], by linarith [hs.2, min_le_right ρ ρ₂]⟩)
    obtain ⟨a, ha_lt, ha_proj⟩ := stable_ray_of_localStableSet_origin hη_pos hscale hγ_ls hγ_dist
    have ha_ne : a ≠ 0 := fun ha0 ↦ hs0 <| by
      have hp0 : (γ s).1.1 = 0 := by
        change branchedTorusProj (γ s) = 0; rw [ha_proj, ha0, zero_smul, map_zero]
      have hw0 : (γ s).1.2 = 0 := by
        have hsq := (γ s).2
        rw [hp0, ← map_zero (euclideanTorusMk 2), torusBranchFun_mk] at hsq; simpa using hsq
      have hsub : φ.symm (WithLp.toLp 2 ![s], 0) = ⟨branchedOrigin, h0U⟩ :=
        Subtype.ext (Subtype.ext (Prod.ext hp0 hw0))
      exact congrArg (fun p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦ p.1.ofLp 0)
        ((φ.apply_symm_apply _).symm.trans ((congrArg φ hsub).trans hφ0))
    have him_ne : ((γ s).1.2 ^ 2).im ≠ 0 := by
      rw [(γ s).2, show (γ s).1.1 = euclideanTorusMk 2 (a • branchedStableVec) from ha_proj,
        torusBranchFun_mk_im]
      simp only [PiLp.smul_apply, smul_eq_mul, branchedStableVec_one, mul_one]
      rcases lt_or_gt_of_ne ha_ne with hneg | hpos
      · have h := Real.sin_pos_of_pos_of_lt_pi (x := 2 * Real.pi * (-a))
          (by nlinarith [Real.pi_pos]) (by nlinarith [abs_lt.mp ha_lt, Real.pi_pos])
        rw [show 2 * Real.pi * (-a) = -(2 * Real.pi * a) by ring, Real.sin_neg] at h; linarith
      · exact (Real.sin_pos_of_pos_of_lt_pi (by positivity)
          (by nlinarith [abs_lt.mp ha_lt, Real.pi_pos])).ne'
    have h2xy : ((γ s).1.2 ^ 2).im = 2 * (γ s).1.2.re * (γ s).1.2.im := by
      rw [sq, Complex.mul_im]; ring
    rw [h2xy] at him_ne
    exact ⟨fun hre ↦ him_ne (by simp [hre]), fun him ↦ him_ne (by simp [him])⟩
  have hsmall_open : IsOpen (Subtype.val '' {z : ↥U |
      (φ z).1 ∈ Metric.ball 0 ρ' ∧ (φ z).2 ∈ Metric.ball 0 ρ'}) :=
    hU.isOpenMap_subtype_val _ ((Metric.isOpen_ball.preimage
      (continuous_fst.comp φ.continuous)).inter
      (Metric.isOpen_ball.preimage (continuous_snd.comp φ.continuous)))
  obtain ⟨δ_s, hδ_s_pos, hδ_s⟩ := Metric.isOpen_iff.mp hsmall_open branchedOrigin
    ⟨⟨branchedOrigin, h0U⟩, by
      change (φ ⟨branchedOrigin, h0U⟩).1 ∈ Metric.ball 0 ρ' ∧
        (φ ⟨branchedOrigin, h0U⟩).2 ∈ Metric.ball 0 ρ'
      rw [hφ0]; exact ⟨Metric.mem_ball_self hρ'_pos, Metric.mem_ball_self hρ'_pos⟩, rfl⟩
  obtain ⟨t₀, ⟨ht₀_pos, ht8⟩, ht1, ht2⟩ :=
    ray_small_scale (by norm_num : (0 : ℝ) < 2) hη_pos hδ_s_pos
  have hpt_on_γ : ∀ (t : ℝ), |t| = t₀ → ∀ q : BranchedTorusSurface,
      branchedTorusProj q = euclideanTorusMk 2 (t • branchedStableVec) →
      ∃ s ∈ Set.Ioo (-ρ') ρ', s ≠ 0 ∧ γ s = q := fun t ht q hq_proj ↦ by
    obtain ⟨qSub, ⟨hq1, hq2⟩, hq_val⟩ := hδ_s ((dist_origin_le_of_mk_smul
      norm_branchedStableVec_bounds.2 (ht.symm ▸ ht1) (ht.symm ▸ ht2)
      (lt_min hη_pos hδ_s_pos) hq_proj).trans_le (min_le_right _ _))
    have hq_ls : (qSub : BranchedTorusSurface) ∈ localStableSet branchedShearMap η branchedOrigin :=
      hq_val ▸ mem_localStableSet_origin_of_ray hη_pos (ht.symm ▸ ht1.trans_le (min_le_left _ _))
        (ht.symm ▸ ht2.trans_le (by nlinarith [min_le_left η δ_s, lt_min hη_pos hδ_s_pos])) hq_proj
    have h2eq : (φ qSub).2 = 0 := by
      have hiff := (hslice ⟨branchedOrigin, h0U⟩ qSub
        (by rw [hφ0]; exact Metric.mem_ball_self hρ_pos)
        (by rw [hφ0]; exact Metric.mem_ball_self hρ_pos)
        (Metric.ball_subset_ball (min_le_left ρ ρ₂) hq1)
        (Metric.ball_subset_ball (min_le_left ρ ρ₂) hq2)).1
      rw [hφ0] at hiff; exact hiff.mp hq_ls
    let s : ℝ := (φ qSub).1.ofLp 0
    have hs_lt : |s| < ρ' := by
      have hvec : (φ qSub).1 = WithLp.toLp 2 ![s] := PiLp.ext fun i ↦ by fin_cases i; rfl
      have hn : ‖(φ qSub).1‖ = |s| := by rw [hvec, norm_toLp_fin1]
      simpa [Metric.mem_ball, dist_zero_right, hn] using hq1
    have hγs : γ s = q := by
      have hpair : (WithLp.toLp 2 ![s], (0 : EuclideanSpace ℝ (Fin 1))) = φ qSub :=
        Prod.ext (PiLp.ext fun i ↦ by fin_cases i; rfl) h2eq.symm
      rw [← hq_val]; change (φ.symm (WithLp.toLp 2 ![s], 0) : BranchedTorusSurface) = qSub
      rw [hpair, φ.symm_apply_apply]
    refine ⟨s, abs_lt.mp hs_lt, fun hs0 ↦ ?_, hγs⟩
    have hq0 : q = branchedOrigin := by rw [← hγs, hs0, hγ0]
    have him : (q.1.2 ^ 2).im = Real.sin (2 * Real.pi * t) := by
      rw [q.2, show q.1.1 = euclideanTorusMk 2 (t • branchedStableVec) from hq_proj,
        torusBranchFun_mk_im]; simp
    rw [hq0, branchedOrigin_coord, zero_pow (by norm_num), Complex.zero_im] at him
    have hsin := Real.sin_pos_of_pos_of_lt_pi (by positivity : 0 < 2 * Real.pi * t₀)
      (by nlinarith [Real.pi_pos])
    rcases eq_or_eq_neg_of_abs_eq ht with rfl | rfl
    · linarith
    · rw [show 2 * Real.pi * (-t₀) = -(2 * Real.pi * t₀) by ring, Real.sin_neg] at him; linarith
  obtain ⟨qpos, hqpos⟩ := surjective_branchedTorusProj (euclideanTorusMk 2 (t₀ • branchedStableVec))
  obtain ⟨qneg, hqneg⟩ :=
    surjective_branchedTorusProj (euclideanTorusMk 2 ((-t₀) • branchedStableVec))
  have hsin_pos : 0 < Real.sin (2 * Real.pi * t₀) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [Real.pi_pos])
  have hpos_prod : 0 < qpos.1.2.re * qpos.1.2.im := by
    have him : 2 * qpos.1.2.re * qpos.1.2.im = Real.sin (2 * Real.pi * t₀) := by
      rw [← show (qpos.1.2 ^ 2).im = 2 * qpos.1.2.re * qpos.1.2.im by rw [sq, Complex.mul_im]; ring,
        qpos.2, show qpos.1.1 = euclideanTorusMk 2 (t₀ • branchedStableVec) from hqpos,
        torusBranchFun_mk_im]; simp
    linarith
  have hneg_prod : qneg.1.2.re * qneg.1.2.im < 0 := by
    have him : 2 * qneg.1.2.re * qneg.1.2.im = -Real.sin (2 * Real.pi * t₀) := by
      rw [← show (qneg.1.2 ^ 2).im = 2 * qneg.1.2.re * qneg.1.2.im by rw [sq, Complex.mul_im]; ring,
        qneg.2, show qneg.1.1 = euclideanTorusMk 2 ((-t₀) • branchedStableVec) from hqneg,
        torusBranchFun_mk_im]
      simp [show 2 * Real.pi * (-t₀) = -(2 * Real.pi * t₀) by ring, Real.sin_neg]
    linarith
  obtain ⟨s₁, hs₁, hs₁0, hγ₁⟩ := hpt_on_γ t₀ (abs_of_pos ht₀_pos) qpos hqpos
  obtain ⟨s₃, hs₃, hs₃0, hγ₃⟩ := hpt_on_γ t₀ (abs_of_pos ht₀_pos) (branchedTorusSwap qpos)
    (by simpa using hqpos)
  obtain ⟨s₂, hs₂, hs₂0, hγ₂⟩ := hpt_on_γ (-t₀) (by rw [abs_neg, abs_of_pos ht₀_pos]) qneg hqneg
  obtain ⟨s₄, hs₄, hs₄0, hγ₄⟩ := hpt_on_γ (-t₀) (by rw [abs_neg, abs_of_pos ht₀_pos])
    (branchedTorusSwap qneg) (by simpa using hqneg)
  let sp : BranchedTorusSurface → Bool × Bool :=
    fun q ↦ (decide (0 < q.1.2.re), decide (0 < q.1.2.im))
  have hall_two : ∀ s ∈ Set.Ioo (-ρ') ρ', s ≠ 0 →
      sp (γ s) = sp (γ (ρ' / 2)) ∨ sp (γ s) = sp (γ (-(ρ' / 2))) := fun s hs hs0 ↦ by
    have hcre : Continuous (fun u ↦ (γ u).1.2.re) :=
      Complex.continuous_re.comp ((continuous_snd.comp continuous_subtype_val).comp hγ_cont)
    have hcim : Continuous (fun u ↦ (γ u).1.2.im) :=
      Complex.continuous_im.comp ((continuous_snd.comp continuous_subtype_val).comp hγ_cont)
    rcases lt_or_gt_of_ne hs0 with hlt | hgt
    · right
      exact Prod.ext (decide_eq_decide.mpr (sign_const_of_ne_zero_Ioo hcre.continuousOn
          (fun u hu ↦ (hγ_ne_axes u ⟨hu.1, by linarith [hu.2]⟩ hu.2.ne).1) ⟨hs.1, hlt⟩
          ⟨by linarith, by linarith⟩))
        (decide_eq_decide.mpr (sign_const_of_ne_zero_Ioo hcim.continuousOn
          (fun u hu ↦ (hγ_ne_axes u ⟨hu.1, by linarith [hu.2]⟩ hu.2.ne).2) ⟨hs.1, hlt⟩
          ⟨by linarith, by linarith⟩))
    · left
      exact Prod.ext (decide_eq_decide.mpr (sign_const_of_ne_zero_Ioo hcre.continuousOn
          (fun u hu ↦ (hγ_ne_axes u ⟨by linarith [hu.1], hu.2⟩ hu.1.ne').1) ⟨hgt, hs.2⟩
          ⟨half_pos hρ'_pos, half_lt_self hρ'_pos⟩))
        (decide_eq_decide.mpr (sign_const_of_ne_zero_Ioo hcim.continuousOn
          (fun u hu ↦ (hγ_ne_axes u ⟨by linarith [hu.1], hu.2⟩ hu.1.ne').2) ⟨hgt, hs.2⟩
          ⟨half_pos hρ'_pos, half_lt_self hρ'_pos⟩))
  set pPos := sp (γ (ρ' / 2)); set pNeg := sp (γ (-(ρ' / 2)))
  have h1 : sp qpos = pPos ∨ sp qpos = pNeg := hγ₁ ▸ hall_two s₁ hs₁ hs₁0
  have h2 : sp qneg = pPos ∨ sp qneg = pNeg := hγ₂ ▸ hall_two s₂ hs₂ hs₂0
  have h3 : sp (branchedTorusSwap qpos) = pPos ∨ sp (branchedTorusSwap qpos) = pNeg :=
    hγ₃ ▸ hall_two s₃ hs₃ hs₃0
  have h4 : sp (branchedTorusSwap qneg) = pPos ∨ sp (branchedTorusSwap qneg) = pNeg :=
    hγ₄ ▸ hall_two s₄ hs₄ hs₄0
  rcases mul_pos_iff.mp hpos_prod with ⟨hrp, hip⟩ | ⟨hrp, hip⟩ <;>
  rcases mul_neg_iff.mp hneg_prod with ⟨hrn, hin⟩ | ⟨hrn, hin⟩
  · exact four_quadrants_not_covered_by_two pPos pNeg
      (by rwa [show sp qpos = (true, true) by simp [sp, hrp, hip]] at h1)
      (by rwa [show sp (branchedTorusSwap qpos) = (false, false) by
        simp [sp, not_lt.mpr (neg_lt_zero.mpr hrp).le, not_lt.mpr (neg_lt_zero.mpr hip).le]] at h3)
      (by rwa [show sp qneg = (true, false) by simp [sp, hrn, not_lt.mpr hin.le]] at h2)
      (by rwa [show sp (branchedTorusSwap qneg) = (false, true) by
        simp [sp, not_lt.mpr (neg_lt_zero.mpr hrn).le, neg_pos.mpr hin]] at h4)
  · exact four_quadrants_not_covered_by_two pPos pNeg
      (by rwa [show sp qpos = (true, true) by simp [sp, hrp, hip]] at h1)
      (by rwa [show sp (branchedTorusSwap qpos) = (false, false) by
        simp [sp, not_lt.mpr (neg_lt_zero.mpr hrp).le, not_lt.mpr (neg_lt_zero.mpr hip).le]] at h3)
      (by rwa [show sp (branchedTorusSwap qneg) = (true, false) by
        simp [sp, neg_pos.mpr hrn, not_lt.mpr (neg_lt_zero.mpr hin).le]] at h4)
      (by rwa [show sp qneg = (false, true) by simp [sp, not_lt.mpr hrn.le, hin]] at h2)
  · exact four_quadrants_not_covered_by_two pPos pNeg
      (by rwa [show sp (branchedTorusSwap qpos) = (true, true) by
        simp [sp, neg_pos.mpr hrp, neg_pos.mpr hip]] at h3)
      (by rwa [show sp qpos = (false, false) by
        simp [sp, not_lt.mpr hrp.le, not_lt.mpr hip.le]] at h1)
      (by rwa [show sp qneg = (true, false) by simp [sp, hrn, not_lt.mpr hin.le]] at h2)
      (by rwa [show sp (branchedTorusSwap qneg) = (false, true) by
        simp [sp, not_lt.mpr (neg_lt_zero.mpr hrn).le, neg_pos.mpr hin]] at h4)
  · exact four_quadrants_not_covered_by_two pPos pNeg
      (by rwa [show sp (branchedTorusSwap qpos) = (true, true) by
        simp [sp, neg_pos.mpr hrp, neg_pos.mpr hip]] at h3)
      (by rwa [show sp qpos = (false, false) by
        simp [sp, not_lt.mpr hrp.le, not_lt.mpr hip.le]] at h1)
      (by rwa [show sp (branchedTorusSwap qneg) = (true, false) by
        simp [sp, neg_pos.mpr hrn, not_lt.mpr (neg_lt_zero.mpr hin).le]] at h4)
      (by rwa [show sp qneg = (false, true) by simp [sp, not_lt.mpr hrn.le, hin]] at h2)

/-- The $2$-dimensional local-product singular set of `Dynamics.branchedShearMap` is nonempty. -/
theorem localProductSingularSet_branchedShearMap_nonempty :
    (localProductSingularSet 2 branchedShearMap).Nonempty :=
  ⟨branchedOrigin, mem_localProductSingularSet_origin_branchedShearMap⟩

/-- The lifted pseudo-Anosov homeomorphism `Dynamics.branchedShearMap` does not satisfy
$2$-dimensional uniform local product structure. -/
theorem not_hasUniformLocalProduct_branchedShearMap :
    ¬ HasUniformLocalProduct 2 branchedShearMap := fun h ↦
  mem_localProductSingularSet_origin_branchedShearMap (h.1 ▸ Set.mem_univ branchedOrigin)

end SingularSet

end Dynamics
