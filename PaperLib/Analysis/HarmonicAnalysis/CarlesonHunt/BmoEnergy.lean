module

public import PaperLib.Analysis.HarmonicAnalysis.CarlesonHunt.LInfEnergy

/-!
# Unified BMO Energy Bound for the Discrete Carleson Operator

This module proves the unified BMO / maximal-superlevel energy bound
`hasEnergyBound_of_not_subset_maximal_superlevel`: if `‖f‖ ≤ 1_F` and a tree `T` contains a tile
whose spatial interval is not in `{M(1_F) > λ}`, then `T` has energy `≤ bmoEnergyConst * λ`.
-/

open scoped BigOperators NNReal ENNReal
open MeasureTheory Metric Real Complex

noncomputable section

public section

namespace CarlesonHunt

/-! ### 3. Unified BMO Energy Bound and Dilated-Ball Reduction -/

/-- Constant in the small-cube cancellation part of the BMO energy bound. -/
private def bmoSmallConst : ℝ :=
  256 * (16 * (2 * π * phiDecayConst 4 + phiDerivDecayConst 4))

/-- Constant in the large-cube exterior part of the BMO energy bound. -/
private def bmoLargeConst : ℝ :=
  11664 * phiDecayConst 4

/-- Universal constant in `hasEnergyBound_of_not_subset_maximal_superlevel`. -/
def bmoEnergyConst : ℝ :=
  Real.sqrt (3 * (64 * lInfEnergyConst ^ 2 + 2 * (3072 * bmoSmallConst ^ 2 +
    1536 * bmoLargeConst ^ 2) + 2 * (1296 * phiDecayConst 4) ^ 2))

lemma bmoEnergyConst_pos : 0 < bmoEnergyConst := by
  rw [bmoEnergyConst]
  exact Real.sqrt_pos.mpr (by positivity [lInfEnergyConst_pos])

/-- Continuity of `bumpWeight N k c`. -/
private lemma continuous_bumpWeight (N : ℕ) (k : ℤ) (c : ℝ) :
    Continuous (bumpWeight N k c) := by
  have heq : bumpWeight N k c = fun x => (1 + |x - c| / (2 : ℝ) ^ k) ^ (-(N : ℝ)) := by
    ext x; exact bumpWeight_def N k c x
  rw [heq]
  exact ((continuous_const.add (((continuous_id.sub continuous_const).abs).div_const _)).rpow_const
    fun x => Or.inl (by positivity : (1 + |x - c| / (2 : ℝ) ^ k) ≠ 0))

/-- Helper: sum of `Q.weight N y` over a tree `T` at scale `k` is bounded by `8`. -/
lemma sum_tree_weight_fixed_scale_le {T : Finset Tile} {kTop nTop : ℤ} {ξTop : ℝ}
    (hT : IsTree T kTop nTop ξTop) {N : ℕ} (hN : 2 ≤ N) (k : ℤ) (y : ℝ) :
    ∑ Q ∈ T.filter (fun Q => Q.k = k), Q.weight N y ≤ 8 := by
  let F := T.filter (fun Q => Q.k = k)
  have hinj : Set.InjOn (fun Q : Tile => Q.n) ↑F := by
    intro Q₁ h1 Q₂ h2 hn
    simp only [F, Finset.mem_coe, Finset.mem_filter] at h1 h2
    have hk : Q₁.k = Q₂.k := h1.2.trans h2.2.symm
    exact Tile.ext hk hn (tree_m_eq_of_k_eq hT h1.1 h2.1 hk)
  have heq : ∑ Q ∈ F, Q.weight N y =
      ∑ n ∈ F.image (fun Q => Q.n), bumpWeight N k (dyadicCenter k n) y := by
    rw [Finset.sum_image hinj]
    refine Finset.sum_congr rfl fun Q hQ => ?_
    have hk : Q.k = k := (Finset.mem_filter.mp hQ).2
    rw [Tile.weight_eq, Tile.spatialCenter_eq, hk]
  rw [heq]
  exact sum_bumpWeight_dyadicCenter_le hN k y _

private lemma bmo_small_sum_le {T : Finset Tile} {kTop nTop : ℤ} {ξTop : ℝ}
    (hT : IsTree T kTop nTop ξTop) {Jset : Finset (ℤ × ℤ)}
    (hJ_disj : (Jset : Set (ℤ × ℤ)).PairwiseDisjoint (fun q => dyadicInt q.1 q.2))
    (hJ_sum_len : ∑ q ∈ Jset, (2 : ℝ) ^ q.1 = 3 * (2 : ℝ) ^ kTop)
    {A : ℝ} (_hA : 0 ≤ A) {c : (ℤ × ℤ) → Tile → ℝ} (hc_nn : ∀ q Q, 0 ≤ c q Q)
    (hc_le : ∀ Q ∈ T, ∀ q ∈ Jset, q.1 ≤ Q.k →
      c q Q ≤ A * (2 : ℝ) ^ (-(Q.k : ℝ) / 2) *
        (2 : ℝ) ^ (q.1 - Q.k) * (2 : ℝ) ^ q.1 * Q.weight 4 (dyadicCenter q.1 q.2)) :
    ∑ Q ∈ T, (∑ q ∈ Jset.filter (fun q => q.1 ≤ Q.k), c q Q) ^ 2 ≤
      3072 * A ^ 2 * (2 : ℝ) ^ kTop := by
  classical
  have hQ_sq : ∀ Q ∈ T,
      (∑ q ∈ Jset.filter (fun q => q.1 ≤ Q.k), c q Q) ^ 2 ≤
        64 * A ^ 2 * ∑ q ∈ Jset.filter (fun q => q.1 ≤ Q.k),
          (2 : ℝ) ^ (q.1 - Q.k) * (2 : ℝ) ^ q.1 * Q.weight 4 (dyadicCenter q.1 q.2) := by
    intro Q hQT
    let Js := Jset.filter (fun q => q.1 ≤ Q.k)
    have hcs : (∑ q ∈ Js, c q Q) ^ 2 ≤
        A ^ 2 *
          (∑ q ∈ Js, (2 : ℝ) ^ (q.1 - Q.k) * ((2 : ℝ) ^ q.1 / (2 : ℝ) ^ Q.k) *
            Q.weight 4 (dyadicCenter q.1 q.2)) *
          (∑ q ∈ Js, (2 : ℝ) ^ (q.1 - Q.k) * (2 : ℝ) ^ q.1 *
            Q.weight 4 (dyadicCenter q.1 q.2)) := by
      have hstep : ∑ q ∈ Js, c q Q ≤
          A * ∑ q ∈ Js,
            Real.sqrt ((2 : ℝ) ^ (q.1 - Q.k) * ((2 : ℝ) ^ q.1 / (2 : ℝ) ^ Q.k) *
              Q.weight 4 (dyadicCenter q.1 q.2)) *
            Real.sqrt ((2 : ℝ) ^ (q.1 - Q.k) * (2 : ℝ) ^ q.1 *
              Q.weight 4 (dyadicCenter q.1 q.2)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun q hq => ?_
        have hqJ : q ∈ Jset := (Finset.mem_filter.mp hq).1
        have hqle : q.1 ≤ Q.k := (Finset.mem_filter.mp hq).2
        have hw0 : 0 < Q.weight 4 (dyadicCenter q.1 q.2) := by
          rw [Tile.weight_eq]; exact bumpWeight_pos _ _ _ _
        have hprod : Real.sqrt ((2 : ℝ) ^ (q.1 - Q.k) * ((2 : ℝ) ^ q.1 / (2 : ℝ) ^ Q.k) *
              Q.weight 4 (dyadicCenter q.1 q.2)) *
            Real.sqrt ((2 : ℝ) ^ (q.1 - Q.k) * (2 : ℝ) ^ q.1 *
              Q.weight 4 (dyadicCenter q.1 q.2)) =
            (2 : ℝ) ^ (-(Q.k : ℝ) / 2) * (2 : ℝ) ^ (q.1 - Q.k) * (2 : ℝ) ^ q.1 *
              Q.weight 4 (dyadicCenter q.1 q.2) := by
          rw [← Real.sqrt_mul (by positivity)]
          have hinside :
              (2 : ℝ) ^ (q.1 - Q.k) * ((2 : ℝ) ^ q.1 / (2 : ℝ) ^ Q.k) *
                Q.weight 4 (dyadicCenter q.1 q.2) *
              ((2 : ℝ) ^ (q.1 - Q.k) * (2 : ℝ) ^ q.1 * Q.weight 4 (dyadicCenter q.1 q.2)) =
              ((2 : ℝ) ^ (-(Q.k : ℝ) / 2) * (2 : ℝ) ^ (q.1 - Q.k) * (2 : ℝ) ^ q.1 *
                Q.weight 4 (dyadicCenter q.1 q.2)) ^ 2 := by
            have hinv : ((2 : ℝ) ^ (-(Q.k : ℝ) / 2)) ^ 2 = ((2 : ℝ) ^ Q.k)⁻¹ := by
              rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
                show -(Q.k : ℝ) / 2 * (2 : ℕ) = -(Q.k : ℝ) by push_cast; ring,
                Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_intCast]
            rw [mul_pow, mul_pow, mul_pow, hinv]; ring
          rw [hinside, Real.sqrt_sq (by positivity)]
        rw [hprod]
        exact (hc_le Q hQT q hqJ hqle).trans_eq (by ring)
      have hcs' := Finset.sum_mul_sq_le_sq_mul_sq Js
        (fun q => Real.sqrt ((2 : ℝ) ^ (q.1 - Q.k) * ((2 : ℝ) ^ q.1 / (2 : ℝ) ^ Q.k) *
          Q.weight 4 (dyadicCenter q.1 q.2)))
        (fun q => Real.sqrt ((2 : ℝ) ^ (q.1 - Q.k) * (2 : ℝ) ^ q.1 *
          Q.weight 4 (dyadicCenter q.1 q.2)))
      have hsq_eq1 : ∀ q ∈ Js,
          (Real.sqrt ((2 : ℝ) ^ (q.1 - Q.k) * ((2 : ℝ) ^ q.1 / (2 : ℝ) ^ Q.k) *
            Q.weight 4 (dyadicCenter q.1 q.2))) ^ 2 =
          (2 : ℝ) ^ (q.1 - Q.k) * ((2 : ℝ) ^ q.1 / (2 : ℝ) ^ Q.k) *
            Q.weight 4 (dyadicCenter q.1 q.2) := fun q _ => by
        have hw0 : 0 < Q.weight 4 (dyadicCenter q.1 q.2) := by
          rw [Tile.weight_eq]; exact bumpWeight_pos _ _ _ _
        exact Real.sq_sqrt (by positivity)
      have hsq_eq2 : ∀ q ∈ Js,
          (Real.sqrt ((2 : ℝ) ^ (q.1 - Q.k) * (2 : ℝ) ^ q.1 *
            Q.weight 4 (dyadicCenter q.1 q.2))) ^ 2 =
          (2 : ℝ) ^ (q.1 - Q.k) * (2 : ℝ) ^ q.1 *
            Q.weight 4 (dyadicCenter q.1 q.2) := fun q _ => by
        have hw0 : 0 < Q.weight 4 (dyadicCenter q.1 q.2) := by
          rw [Tile.weight_eq]; exact bumpWeight_pos _ _ _ _
        exact Real.sq_sqrt (by positivity)
      rw [Finset.sum_congr rfl hsq_eq1, Finset.sum_congr rfl hsq_eq2] at hcs'
      calc (∑ q ∈ Js, c q Q) ^ 2
          ≤ (A * ∑ q ∈ Js,
              Real.sqrt ((2 : ℝ) ^ (q.1 - Q.k) * ((2 : ℝ) ^ q.1 / (2 : ℝ) ^ Q.k) *
                Q.weight 4 (dyadicCenter q.1 q.2)) *
              Real.sqrt ((2 : ℝ) ^ (q.1 - Q.k) * (2 : ℝ) ^ q.1 *
                Q.weight 4 (dyadicCenter q.1 q.2))) ^ 2 :=
            pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => hc_nn _ _) hstep 2
        _ = A ^ 2 * (∑ q ∈ Js, Real.sqrt _ * Real.sqrt _) ^ 2 := by rw [mul_pow]
        _ ≤ A ^ 2 * ((∑ q ∈ Js, _) * (∑ q ∈ Js, _)) :=
            mul_le_mul_of_nonneg_left hcs' (sq_nonneg _)
        _ = _ := by ring
    have hrow : ∑ q ∈ Js, (2 : ℝ) ^ (q.1 - Q.k) * ((2 : ℝ) ^ q.1 / (2 : ℝ) ^ Q.k) *
        Q.weight 4 (dyadicCenter q.1 q.2) ≤ 64 := by
      have hq_int : ∀ q ∈ Js, (2 : ℝ) ^ (q.1 - Q.k) * ((2 : ℝ) ^ q.1 / (2 : ℝ) ^ Q.k) *
          Q.weight 4 (dyadicCenter q.1 q.2) ≤
          (16 / (2 : ℝ) ^ Q.k) * ∫ x in dyadicInt q.1 q.2, Q.weight 4 x := fun q hq => by
        have hqle : q.1 ≤ Q.k := (Finset.mem_filter.mp hq).2
        have hpow_le : (2 : ℝ) ^ (q.1 - Q.k) ≤ 1 := by
          simpa using zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega : q.1 - Q.k ≤ 0)
        have hw_comp : ∀ x ∈ dyadicInt q.1 q.2,
            Q.weight 4 (dyadicCenter q.1 q.2) ≤ 16 * Q.weight 4 x := fun x hx => by
          have hdist : |x - dyadicCenter q.1 q.2| ≤ (2 : ℝ) ^ Q.k :=
            (abs_sub_dyadicCenter_le hx).trans (by
              have := zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hqle
              linarith [two_zpow_pos q.1])
          rw [Tile.weight_eq, Tile.weight_eq, bumpWeight_def, bumpWeight_def,
            Real.rpow_neg (by positivity), Real.rpow_neg (by positivity),
            Real.rpow_natCast, Real.rpow_natCast]
          have htri : 1 + |x - Q.spatialCenter| / (2 : ℝ) ^ Q.k ≤
              2 * (1 + |dyadicCenter q.1 q.2 - Q.spatialCenter| / (2 : ℝ) ^ Q.k) := by
            have h1 : |x - Q.spatialCenter| ≤ |x - dyadicCenter q.1 q.2| +
                |dyadicCenter q.1 q.2 - Q.spatialCenter| := by
              calc |x - Q.spatialCenter| = |(x - dyadicCenter q.1 q.2) +
                    (dyadicCenter q.1 q.2 - Q.spatialCenter)| := by ring_nf
                _ ≤ _ := abs_add_le _ _
            have h2 : |x - dyadicCenter q.1 q.2| / (2 : ℝ) ^ Q.k ≤ 1 :=
              (div_le_one (two_zpow_pos Q.k)).mpr hdist
            have h3 := div_le_div_of_nonneg_right h1 (two_zpow_pos Q.k).le
            have hnn : 0 ≤ |dyadicCenter q.1 q.2 - Q.spatialCenter| / (2 : ℝ) ^ Q.k := by
              positivity
            rw [add_div] at h3; linarith
          have h4 := pow_le_pow_left₀ (by positivity) htri 4
          rw [mul_pow, show (2 : ℝ) ^ 4 = 16 by norm_num] at h4
          have hpos1 : (0 : ℝ) <
              (1 + |dyadicCenter q.1 q.2 - Q.spatialCenter| / (2 : ℝ) ^ Q.k) ^ 4 := by
            positivity
          have hpos2 : (0 : ℝ) < (1 + |x - Q.spatialCenter| / (2 : ℝ) ^ Q.k) ^ 4 := by positivity
          rw [inv_le_iff_one_le_mul₀ hpos1]
          calc (1 : ℝ) = ((1 + |x - Q.spatialCenter| / (2 : ℝ) ^ Q.k) ^ 4)⁻¹ *
                (1 + |x - Q.spatialCenter| / (2 : ℝ) ^ Q.k) ^ 4 :=
              (inv_mul_cancel₀ hpos2.ne').symm
            _ ≤ ((1 + |x - Q.spatialCenter| / (2 : ℝ) ^ Q.k) ^ 4)⁻¹ *
                (16 * (1 + |dyadicCenter q.1 q.2 - Q.spatialCenter| / (2 : ℝ) ^ Q.k) ^ 4) :=
              mul_le_mul_of_nonneg_left h4 (by positivity)
            _ = _ := by ring
        have hint_w : IntegrableOn (Q.weight 4) (dyadicInt q.1 q.2) volume := by
          have hw : Integrable (fun x => Q.weight 4 x) volume := by
            simp_rw [Tile.weight_eq]
            exact integrable_bumpWeight (N := 4) (by omega) Q.k Q.spatialCenter
          exact hw.integrableOn
        have hint_c : IntegrableOn (fun _ : ℝ => Q.weight 4 (dyadicCenter q.1 q.2))
            (dyadicInt q.1 q.2) volume :=
          integrableOn_const (by rw [volume_dyadicInt]; exact ENNReal.ofReal_ne_top)
        have hint_le : (2 : ℝ) ^ q.1 * Q.weight 4 (dyadicCenter q.1 q.2) ≤
            16 * ∫ x in dyadicInt q.1 q.2, Q.weight 4 x := by
          calc (2 : ℝ) ^ q.1 * Q.weight 4 (dyadicCenter q.1 q.2)
              = ∫ _ in dyadicInt q.1 q.2, Q.weight 4 (dyadicCenter q.1 q.2) := by
                rw [setIntegral_const, smul_eq_mul, Measure.real_def, volume_dyadicInt,
                  ENNReal.toReal_ofReal (two_zpow_pos q.1).le]
            _ ≤ ∫ x in dyadicInt q.1 q.2, (16 * Q.weight 4 x) :=
                setIntegral_mono_on hint_c (hint_w.const_mul 16) (measurableSet_dyadicInt _ _)
                  hw_comp
            _ = 16 * ∫ x in dyadicInt q.1 q.2, Q.weight 4 x := integral_const_mul _ _
        have hw0 : 0 < Q.weight 4 (dyadicCenter q.1 q.2) := by
          rw [Tile.weight_eq]; exact bumpWeight_pos _ _ _ _
        calc (2 : ℝ) ^ (q.1 - Q.k) * ((2 : ℝ) ^ q.1 / (2 : ℝ) ^ Q.k) *
                Q.weight 4 (dyadicCenter q.1 q.2)
            ≤ 1 * (((2 : ℝ) ^ q.1 * Q.weight 4 (dyadicCenter q.1 q.2)) / (2 : ℝ) ^ Q.k) := by
              have heq : (2 : ℝ) ^ (q.1 - Q.k) * ((2 : ℝ) ^ q.1 / (2 : ℝ) ^ Q.k) *
                  Q.weight 4 (dyadicCenter q.1 q.2) =
                  (2 : ℝ) ^ (q.1 - Q.k) * (((2 : ℝ) ^ q.1 *
                    Q.weight 4 (dyadicCenter q.1 q.2)) / (2 : ℝ) ^ Q.k) := by ring
              rw [heq]
              exact mul_le_mul_of_nonneg_right hpow_le (by positivity)
          _ = ((2 : ℝ) ^ q.1 * Q.weight 4 (dyadicCenter q.1 q.2)) / (2 : ℝ) ^ Q.k := one_mul _
          _ ≤ (16 * ∫ x in dyadicInt q.1 q.2, Q.weight 4 x) / (2 : ℝ) ^ Q.k :=
              div_le_div_of_nonneg_right hint_le (two_zpow_pos Q.k).le
          _ = (16 / (2 : ℝ) ^ Q.k) * ∫ x in dyadicInt q.1 q.2, Q.weight 4 x := by ring
      have hw_all : Integrable (fun x => Q.weight 4 x) volume := by
        simp_rw [Tile.weight_eq]
        exact integrable_bumpWeight (N := 4) (by omega) Q.k Q.spatialCenter
      have hdisj_Js : (Js : Set (ℤ × ℤ)).PairwiseDisjoint (fun q => dyadicInt q.1 q.2) :=
        hJ_disj.subset (Finset.filter_subset _ _)
      calc ∑ q ∈ Js, (2 : ℝ) ^ (q.1 - Q.k) * ((2 : ℝ) ^ q.1 / (2 : ℝ) ^ Q.k) *
              Q.weight 4 (dyadicCenter q.1 q.2)
          ≤ ∑ q ∈ Js, (16 / (2 : ℝ) ^ Q.k) * ∫ x in dyadicInt q.1 q.2, Q.weight 4 x :=
            Finset.sum_le_sum hq_int
        _ = (16 / (2 : ℝ) ^ Q.k) * ∑ q ∈ Js, ∫ x in dyadicInt q.1 q.2, Q.weight 4 x := by
            rw [Finset.mul_sum]
        _ = (16 / (2 : ℝ) ^ Q.k) * ∫ x in ⋃ q ∈ Js, dyadicInt q.1 q.2, Q.weight 4 x := by
            rw [← integral_biUnion_finset Js (fun q _ => measurableSet_dyadicInt q.1 q.2)
              hdisj_Js (fun q _ => hw_all.integrableOn)]
        _ ≤ (16 / (2 : ℝ) ^ Q.k) * ∫ x, Q.weight 4 x := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            exact setIntegral_le_integral hw_all (.of_forall fun x => by
              rw [Tile.weight_eq]; exact (bumpWeight_pos _ _ _ _).le)
        _ ≤ (16 / (2 : ℝ) ^ Q.k) * (4 * (2 : ℝ) ^ Q.k) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            simp_rw [Tile.weight_eq]
            exact (integral_bumpWeight_le (N := 4) (by omega) Q.k Q.spatialCenter).trans
              (by linarith [two_zpow_pos Q.k])
        _ = 64 := by field_simp [(two_zpow_pos Q.k).ne']; norm_num
    have hsum_nn : 0 ≤ ∑ q ∈ Js, (2 : ℝ) ^ (q.1 - Q.k) * (2 : ℝ) ^ q.1 *
        Q.weight 4 (dyadicCenter q.1 q.2) :=
      Finset.sum_nonneg fun q _ => by
        have hw0 : 0 < Q.weight 4 (dyadicCenter q.1 q.2) := by
          rw [Tile.weight_eq]; exact bumpWeight_pos _ _ _ _
        positivity
    calc (∑ q ∈ Js, c q Q) ^ 2
        ≤ A ^ 2 * 64 *
            (∑ q ∈ Js, (2 : ℝ) ^ (q.1 - Q.k) * (2 : ℝ) ^ q.1 *
              Q.weight 4 (dyadicCenter q.1 q.2)) :=
          hcs.trans (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hrow (sq_nonneg _)) hsum_nn)
      _ = _ := by ring
  have hswap : ∑ Q ∈ T, ∑ q ∈ Jset.filter (fun q => q.1 ≤ Q.k),
        (2 : ℝ) ^ (q.1 - Q.k) * (2 : ℝ) ^ q.1 * Q.weight 4 (dyadicCenter q.1 q.2) =
      ∑ q ∈ Jset, (2 : ℝ) ^ q.1 * ∑ Q ∈ T.filter (fun Q => q.1 ≤ Q.k),
        (2 : ℝ) ^ (q.1 - Q.k) * Q.weight 4 (dyadicCenter q.1 q.2) := by
    simp_rw [Finset.sum_filter, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun Q _ => ?_
    split_ifs <;> ring
  have hcol : ∀ q ∈ Jset, ∑ Q ∈ T.filter (fun Q => q.1 ≤ Q.k),
      (2 : ℝ) ^ (q.1 - Q.k) * Q.weight 4 (dyadicCenter q.1 q.2) ≤ 16 := fun q _ => by
    let Tq := T.filter (fun Q => q.1 ≤ Q.k)
    let dOf : Tile → ℕ := fun Q => (Q.k - q.1).toNat
    let D : Finset ℕ := Tq.image dOf
    rw [← Finset.sum_fiberwise_of_maps_to (g := dOf) (t := D)
      (fun Q hQ => Finset.mem_image_of_mem _ hQ)]
    have hfib : ∀ d ∈ D, ∑ Q ∈ Tq.filter (fun Q => dOf Q = d),
        (2 : ℝ) ^ (q.1 - Q.k) * Q.weight 4 (dyadicCenter q.1 q.2) ≤
          8 * (2 : ℝ)⁻¹ ^ d := fun d _ => by
      have hsub : Tq.filter (fun Q => dOf Q = d) ⊆ T.filter (fun Q => Q.k = q.1 + (d : ℤ)) := by
        intro Q hQ
        have h1 := Finset.mem_filter.mp hQ
        have h2 := Finset.mem_filter.mp h1.1
        have hd : (Q.k - q.1).toNat = d := h1.2
        have hle : q.1 ≤ Q.k := h2.2
        exact Finset.mem_filter.mpr ⟨h2.1, by omega⟩
      have heq : ∀ Q ∈ Tq.filter (fun Q => dOf Q = d),
          (2 : ℝ) ^ (q.1 - Q.k) * Q.weight 4 (dyadicCenter q.1 q.2) =
            (2 : ℝ)⁻¹ ^ d * Q.weight 4 (dyadicCenter q.1 q.2) := fun Q hQ => by
        have hk : Q.k = q.1 + (d : ℤ) := (Finset.mem_filter.mp (hsub hQ)).2
        have hqQ : q.1 - Q.k = -(d : ℤ) := by omega
        rw [hqQ, zpow_neg, zpow_natCast, inv_pow]
      rw [Finset.sum_congr rfl heq, ← Finset.mul_sum]
      have hle8 : ∑ Q ∈ Tq.filter (fun Q => dOf Q = d), Q.weight 4 (dyadicCenter q.1 q.2) ≤ 8 :=
        (Finset.sum_le_sum_of_subset_of_nonneg hsub fun Q _ _ => by
          rw [Tile.weight_eq]; exact (bumpWeight_pos _ _ _ _).le).trans
          (sum_tree_weight_fixed_scale_le hT (by omega) (q.1 + d) (dyadicCenter q.1 q.2))
      linarith [mul_le_mul_of_nonneg_left hle8 (by positivity : (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ d)]
    calc ∑ d ∈ D, ∑ Q ∈ Tq.filter (fun Q => dOf Q = d),
            (2 : ℝ) ^ (q.1 - Q.k) * Q.weight 4 (dyadicCenter q.1 q.2)
        ≤ ∑ d ∈ D, 8 * (2 : ℝ)⁻¹ ^ d := Finset.sum_le_sum hfib
      _ = 8 * ∑ d ∈ D, (2 : ℝ)⁻¹ ^ d := by rw [Finset.mul_sum]
      _ ≤ 8 * 2 := mul_le_mul_of_nonneg_left (sum_inv_two_pow_le D) (by norm_num)
      _ = 16 := by norm_num
  calc ∑ Q ∈ T, (∑ q ∈ Jset.filter (fun q => q.1 ≤ Q.k), c q Q) ^ 2
      ≤ ∑ Q ∈ T, 64 * A ^ 2 *
          ∑ q ∈ Jset.filter (fun q => q.1 ≤ Q.k),
            (2 : ℝ) ^ (q.1 - Q.k) * (2 : ℝ) ^ q.1 * Q.weight 4 (dyadicCenter q.1 q.2) :=
        Finset.sum_le_sum hQ_sq
    _ = 64 * A ^ 2 *
          ∑ q ∈ Jset, (2 : ℝ) ^ q.1 * ∑ Q ∈ T.filter (fun Q => q.1 ≤ Q.k),
            (2 : ℝ) ^ (q.1 - Q.k) * Q.weight 4 (dyadicCenter q.1 q.2) := by
        rw [← Finset.mul_sum, hswap]
    _ ≤ 64 * A ^ 2 * ∑ q ∈ Jset, (2 : ℝ) ^ q.1 * 16 := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun q hq =>
          mul_le_mul_of_nonneg_left (hcol q hq) (two_zpow_pos q.1).le) (by positivity)
    _ = 64 * A ^ 2 * (16 * (3 * (2 : ℝ) ^ kTop)) := by
        rw [← Finset.sum_mul, hJ_sum_len]; ring
    _ = 3072 * A ^ 2 * (2 : ℝ) ^ kTop := by ring

private lemma bmo_large_sum_le {T : Finset Tile} {kTop nTop : ℤ} {ξTop : ℝ}
    (hT : IsTree T kTop nTop ξTop) {Jset : Finset (ℤ × ℤ)}
    (hJ_disj : (Jset : Set (ℤ × ℤ)).PairwiseDisjoint (fun q => dyadicInt q.1 q.2))
    (hJ_sum_len : ∑ q ∈ Jset, (2 : ℝ) ^ q.1 = 3 * (2 : ℝ) ^ kTop)
    {A : ℝ} (_hA : 0 ≤ A) {c : (ℤ × ℤ) → Tile → ℝ} (hc_nn : ∀ q Q, 0 ≤ c q Q)
    (hc_le : ∀ Q ∈ T, ∀ q ∈ Jset, Q.k < q.1 →
      c q Q ≤ A * (2 : ℝ) ^ ((Q.k : ℝ) / 2) *
        (Q.weight 3 ((q.2 : ℝ) * (2 : ℝ) ^ q.1) +
          Q.weight 3 (((q.2 + 1 : ℤ) : ℝ) * (2 : ℝ) ^ q.1))) :
    ∑ Q ∈ T, (∑ q ∈ Jset.filter (fun q => Q.k < q.1), c q Q) ^ 2 ≤
      1536 * A ^ 2 * (2 : ℝ) ^ kTop := by
  classical
  let leftEnd : (ℤ × ℤ) → ℝ := fun q => (q.2 : ℝ) * (2 : ℝ) ^ q.1
  let rightEnd : (ℤ × ℤ) → ℝ := fun q => ((q.2 + 1 : ℤ) : ℝ) * (2 : ℝ) ^ q.1
  have hQ_sq : ∀ Q ∈ T,
      (∑ q ∈ Jset.filter (fun q => Q.k < q.1), c q Q) ^ 2 ≤
        16 * A ^ 2 * (2 : ℝ) ^ Q.k *
          ∑ q ∈ Jset.filter (fun q => Q.k < q.1),
            (Q.weight 4 (leftEnd q) + Q.weight 4 (rightEnd q)) := by
    intro Q hQT
    let Jl := Jset.filter (fun q => Q.k < q.1)
    have hleft_row : ∑ q ∈ Jl, Q.weight 2 (leftEnd q) ≤ 8 := by
      let idx : (ℤ × ℤ) → ℤ := fun q => q.2 * (2 : ℤ) ^ (q.1 - Q.k).toNat
      have hidx_eq : ∀ q ∈ Jl, leftEnd q = (idx q : ℝ) * (2 : ℝ) ^ Q.k := fun q hq => by
        have hlt : Q.k < q.1 := (Finset.mem_filter.mp hq).2
        simp only [leftEnd, idx, Int.cast_mul, Int.cast_pow, Int.cast_ofNat]
        rw [mul_assoc, ← zpow_natCast, Int.toNat_of_nonneg (by omega : 0 ≤ q.1 - Q.k),
          ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
        congr 2; omega
      have hinj : Set.InjOn idx ↑Jl := by
        intro q₁ h1 q₂ h2 heq
        have h1' := Finset.mem_filter.mp (Finset.mem_coe.mp h1)
        have h2' := Finset.mem_filter.mp (Finset.mem_coe.mp h2)
        have ha_eq : leftEnd q₁ = leftEnd q₂ := by
          rw [hidx_eq q₁ (Finset.mem_coe.mp h1), hidx_eq q₂ (Finset.mem_coe.mp h2), heq]
        by_contra hne
        have hmem1 : leftEnd q₁ ∈ dyadicInt q₁.1 q₁.2 := by
          rw [dyadicInt_def, Set.mem_Ico]; simp only [leftEnd]
          have := two_zpow_pos q₁.1; exact ⟨le_rfl, by linarith⟩
        have hmem2 : leftEnd q₁ ∈ dyadicInt q₂.1 q₂.2 := by
          rw [ha_eq, dyadicInt_def, Set.mem_Ico]; simp only [leftEnd]
          have := two_zpow_pos q₂.1; exact ⟨le_rfl, by linarith⟩
        exact Set.disjoint_left.mp (hJ_disj h1'.1 h2'.1 hne) hmem1 hmem2
      have hrew : ∑ q ∈ Jl, Q.weight 2 (leftEnd q) =
          ∑ m ∈ Jl.image idx, bumpWeight 2 Q.k (dyadicCenter Q.k m)
            (Q.spatialCenter + (2 : ℝ) ^ Q.k / 2) := by
        rw [Finset.sum_image hinj]
        refine Finset.sum_congr rfl fun q hq => ?_
        rw [Tile.weight_eq, bumpWeight_def, bumpWeight_def, hidx_eq q hq, dyadicCenter_def]
        congr 3; rw [abs_sub_comm]; congr 1; ring
      rw [hrew]
      exact sum_bumpWeight_dyadicCenter_le (le_refl 2) Q.k _ _
    have hright_row : ∑ q ∈ Jl, Q.weight 2 (rightEnd q) ≤ 8 := by
      let idx : (ℤ × ℤ) → ℤ := fun q => (q.2 + 1) * (2 : ℤ) ^ (q.1 - Q.k).toNat
      have hidx_eq : ∀ q ∈ Jl, rightEnd q = (idx q : ℝ) * (2 : ℝ) ^ Q.k := fun q hq => by
        have hlt : Q.k < q.1 := (Finset.mem_filter.mp hq).2
        simp only [rightEnd, idx, Int.cast_mul, Int.cast_pow, Int.cast_ofNat]
        rw [mul_assoc, ← zpow_natCast, Int.toNat_of_nonneg (by omega : 0 ≤ q.1 - Q.k),
          ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
        congr 2; omega
      have hinj : Set.InjOn idx ↑Jl := by
        intro q₁ h1 q₂ h2 heq
        have h1' := Finset.mem_filter.mp (Finset.mem_coe.mp h1)
        have h2' := Finset.mem_filter.mp (Finset.mem_coe.mp h2)
        have hb_eq : rightEnd q₁ = rightEnd q₂ := by
          rw [hidx_eq q₁ (Finset.mem_coe.mp h1), hidx_eq q₂ (Finset.mem_coe.mp h2), heq]
        by_contra hne
        have hpt_in : ∀ q ∈ Jl, rightEnd q - (2 : ℝ) ^ Q.k ∈ dyadicInt q.1 q.2 := fun q hq => by
          have hlt : Q.k < q.1 := (Finset.mem_filter.mp hq).2
          have hle : (2 : ℝ) ^ Q.k ≤ (2 : ℝ) ^ q.1 := zpow_le_zpow_right₀ (by norm_num) hlt.le
          have hpos := two_zpow_pos Q.k
          rw [dyadicInt_def, Set.mem_Ico]; simp only [rightEnd]; push_cast
          exact ⟨by linarith, by linarith⟩
        have hm1 := hpt_in q₁ (Finset.mem_coe.mp h1)
        have hm2 : rightEnd q₁ - (2 : ℝ) ^ Q.k ∈ dyadicInt q₂.1 q₂.2 := by
          rw [hb_eq]; exact hpt_in q₂ (Finset.mem_coe.mp h2)
        exact Set.disjoint_left.mp (hJ_disj h1'.1 h2'.1 hne) hm1 hm2
      have hrew : ∑ q ∈ Jl, Q.weight 2 (rightEnd q) =
          ∑ m ∈ Jl.image idx, bumpWeight 2 Q.k (dyadicCenter Q.k m)
            (Q.spatialCenter + (2 : ℝ) ^ Q.k / 2) := by
        rw [Finset.sum_image hinj]
        refine Finset.sum_congr rfl fun q hq => ?_
        rw [Tile.weight_eq, bumpWeight_def, bumpWeight_def, hidx_eq q hq, dyadicCenter_def]
        congr 3; rw [abs_sub_comm]; congr 1; ring
      rw [hrew]
      exact sum_bumpWeight_dyadicCenter_le (le_refl 2) Q.k _ _
    have hw3_split : ∀ x : ℝ,
        Q.weight 3 x = Real.sqrt (Q.weight 2 x) * Real.sqrt (Q.weight 4 x) := by
      intro x
      have hw2 : 0 < Q.weight 2 x := by rw [Tile.weight_eq]; exact bumpWeight_pos _ _ _ _
      rw [← Real.sqrt_mul hw2.le]
      have hmul : Q.weight 2 x * Q.weight 4 x = (Q.weight 3 x) ^ 2 := by
        simp only [Tile.weight_eq, bumpWeight_mul_add 2 4, ← bumpWeight_mul_add 3 3, sq]
      rw [hmul, Real.sqrt_sq (by rw [Tile.weight_eq]; exact (bumpWeight_pos _ _ _ _).le)]
    have hstep : ∑ q ∈ Jl, c q Q ≤
        A * (2 : ℝ) ^ ((Q.k : ℝ) / 2) *
          ((∑ q ∈ Jl, Q.weight 3 (leftEnd q)) + (∑ q ∈ Jl, Q.weight 3 (rightEnd q))) := by
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_le_sum fun q hq =>
        hc_le Q hQT q (Finset.mem_filter.mp hq).1 (Finset.mem_filter.mp hq).2
    have hcsL : (∑ q ∈ Jl, Q.weight 3 (leftEnd q)) ^ 2 ≤
        8 * ∑ q ∈ Jl, Q.weight 4 (leftEnd q) := by
      simp_rw [hw3_split]
      have hcs' := Finset.sum_mul_sq_le_sq_mul_sq Jl
        (fun q => Real.sqrt (Q.weight 2 (leftEnd q)))
        (fun q => Real.sqrt (Q.weight 4 (leftEnd q)))
      have hsq2 : ∀ q ∈ Jl, (Real.sqrt (Q.weight 2 (leftEnd q))) ^ 2 = Q.weight 2 (leftEnd q) :=
        fun q _ => Real.sq_sqrt (by rw [Tile.weight_eq]; exact (bumpWeight_pos _ _ _ _).le)
      have hsq4 : ∀ q ∈ Jl, (Real.sqrt (Q.weight 4 (leftEnd q))) ^ 2 = Q.weight 4 (leftEnd q) :=
        fun q _ => Real.sq_sqrt (by rw [Tile.weight_eq]; exact (bumpWeight_pos _ _ _ _).le)
      rw [Finset.sum_congr rfl hsq2, Finset.sum_congr rfl hsq4] at hcs'
      exact hcs'.trans (mul_le_mul_of_nonneg_right hleft_row
        (Finset.sum_nonneg fun _ _ => by rw [Tile.weight_eq]; exact (bumpWeight_pos _ _ _ _).le))
    have hcsR : (∑ q ∈ Jl, Q.weight 3 (rightEnd q)) ^ 2 ≤
        8 * ∑ q ∈ Jl, Q.weight 4 (rightEnd q) := by
      simp_rw [hw3_split]
      have hcs' := Finset.sum_mul_sq_le_sq_mul_sq Jl
        (fun q => Real.sqrt (Q.weight 2 (rightEnd q)))
        (fun q => Real.sqrt (Q.weight 4 (rightEnd q)))
      have hsq2 : ∀ q ∈ Jl, (Real.sqrt (Q.weight 2 (rightEnd q))) ^ 2 = Q.weight 2 (rightEnd q) :=
        fun q _ => Real.sq_sqrt (by rw [Tile.weight_eq]; exact (bumpWeight_pos _ _ _ _).le)
      have hsq4 : ∀ q ∈ Jl, (Real.sqrt (Q.weight 4 (rightEnd q))) ^ 2 = Q.weight 4 (rightEnd q) :=
        fun q _ => Real.sq_sqrt (by rw [Tile.weight_eq]; exact (bumpWeight_pos _ _ _ _).le)
      rw [Finset.sum_congr rfl hsq2, Finset.sum_congr rfl hsq4] at hcs'
      exact hcs'.trans (mul_le_mul_of_nonneg_right hright_row
        (Finset.sum_nonneg fun _ _ => by rw [Tile.weight_eq]; exact (bumpWeight_pos _ _ _ _).le))
    have h2k_sq : ((2 : ℝ) ^ ((Q.k : ℝ) / 2)) ^ 2 = (2 : ℝ) ^ Q.k := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      simp only [Nat.cast_ofNat, div_mul_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0),
        Real.rpow_intCast]
    calc (∑ q ∈ Jl, c q Q) ^ 2
        ≤ (A * (2 : ℝ) ^ ((Q.k : ℝ) / 2) *
            ((∑ q ∈ Jl, Q.weight 3 (leftEnd q)) + (∑ q ∈ Jl, Q.weight 3 (rightEnd q)))) ^ 2 :=
          pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => hc_nn _ _) hstep 2
      _ = A ^ 2 * ((2 : ℝ) ^ ((Q.k : ℝ) / 2)) ^ 2 *
            ((∑ q ∈ Jl, Q.weight 3 (leftEnd q)) + (∑ q ∈ Jl, Q.weight 3 (rightEnd q))) ^ 2 := by
          ring
      _ ≤ A ^ 2 * (2 : ℝ) ^ Q.k *
            (2 * (∑ q ∈ Jl, Q.weight 3 (leftEnd q)) ^ 2 +
              2 * (∑ q ∈ Jl, Q.weight 3 (rightEnd q)) ^ 2) := by
          rw [h2k_sq]
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          nlinarith [sq_nonneg ((∑ q ∈ Jl, Q.weight 3 (leftEnd q)) -
            (∑ q ∈ Jl, Q.weight 3 (rightEnd q)))]
      _ ≤ A ^ 2 * (2 : ℝ) ^ Q.k *
            (16 * ∑ q ∈ Jl, (Q.weight 4 (leftEnd q) + Q.weight 4 (rightEnd q))) := by
          rw [Finset.sum_add_distrib]
          refine mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = _ := by ring
  have hswap : ∑ Q ∈ T, (2 : ℝ) ^ Q.k * ∑ q ∈ Jset.filter (fun q => Q.k < q.1),
        (Q.weight 4 (leftEnd q) + Q.weight 4 (rightEnd q)) =
      ∑ q ∈ Jset, ∑ Q ∈ T.filter (fun Q => Q.k < q.1),
        (2 : ℝ) ^ Q.k * (Q.weight 4 (leftEnd q) + Q.weight 4 (rightEnd q)) := by
    simp_rw [Finset.sum_filter, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun Q _ => ?_
    split_ifs <;> ring
  have hcol : ∀ q ∈ Jset, ∑ Q ∈ T.filter (fun Q => Q.k < q.1),
      (2 : ℝ) ^ Q.k * (Q.weight 4 (leftEnd q) + Q.weight 4 (rightEnd q)) ≤
        16 * (2 : ℝ) ^ q.1 := fun q _ => by
    let Tq := T.filter (fun Q => Q.k < q.1)
    let dOf : Tile → ℕ := fun Q => (q.1 - 1 - Q.k).toNat
    let D : Finset ℕ := Tq.image dOf
    rw [← Finset.sum_fiberwise_of_maps_to (g := dOf) (t := D)
      (fun Q hQ => Finset.mem_image_of_mem _ hQ)]
    have hfib : ∀ d ∈ D, ∑ Q ∈ Tq.filter (fun Q => dOf Q = d),
        (2 : ℝ) ^ Q.k * (Q.weight 4 (leftEnd q) + Q.weight 4 (rightEnd q)) ≤
          8 * (2 : ℝ) ^ q.1 * (2 : ℝ)⁻¹ ^ d := fun d _ => by
      have hsub : Tq.filter (fun Q => dOf Q = d) ⊆
          T.filter (fun Q => Q.k = q.1 - 1 - (d : ℤ)) := by
        intro Q hQ
        have h1 := Finset.mem_filter.mp hQ
        have h2 := Finset.mem_filter.mp h1.1
        have hd : (q.1 - 1 - Q.k).toNat = d := h1.2
        have hlt : Q.k < q.1 := h2.2
        exact Finset.mem_filter.mpr ⟨h2.1, by omega⟩
      have heq : ∀ Q ∈ Tq.filter (fun Q => dOf Q = d),
          (2 : ℝ) ^ Q.k * (Q.weight 4 (leftEnd q) + Q.weight 4 (rightEnd q)) =
            ((2 : ℝ) ^ q.1 / 2 * (2 : ℝ)⁻¹ ^ d) *
              (Q.weight 4 (leftEnd q) + Q.weight 4 (rightEnd q)) := fun Q hQ => by
        have hk : Q.k = q.1 - 1 - (d : ℤ) := (Finset.mem_filter.mp (hsub hQ)).2
        rw [hk]
        congr 1
        have h1 : q.1 - 1 - (d : ℤ) = q.1 + (-1 : ℤ) + (-(d : ℤ)) := by ring
        rw [h1, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0),
          zpow_neg_one, zpow_neg, zpow_natCast, inv_pow, div_eq_mul_inv]
      rw [Finset.sum_congr rfl heq, ← Finset.mul_sum, Finset.sum_add_distrib]
      have hL8 : ∑ Q ∈ Tq.filter (fun Q => dOf Q = d), Q.weight 4 (leftEnd q) ≤ 8 :=
        (Finset.sum_le_sum_of_subset_of_nonneg hsub fun Q _ _ => by
          rw [Tile.weight_eq]; exact (bumpWeight_pos _ _ _ _).le).trans
          (sum_tree_weight_fixed_scale_le hT (by omega) _ (leftEnd q))
      have hR8 : ∑ Q ∈ Tq.filter (fun Q => dOf Q = d), Q.weight 4 (rightEnd q) ≤ 8 :=
        (Finset.sum_le_sum_of_subset_of_nonneg hsub fun Q _ _ => by
          rw [Tile.weight_eq]; exact (bumpWeight_pos _ _ _ _).le).trans
          (sum_tree_weight_fixed_scale_le hT (by omega) _ (rightEnd q))
      have hfac_nn : 0 ≤ (2 : ℝ) ^ q.1 / 2 * (2 : ℝ)⁻¹ ^ d := by positivity
      calc ((2 : ℝ) ^ q.1 / 2 * (2 : ℝ)⁻¹ ^ d) *
            ((∑ Q ∈ Tq.filter (fun Q => dOf Q = d), Q.weight 4 (leftEnd q)) +
              (∑ Q ∈ Tq.filter (fun Q => dOf Q = d), Q.weight 4 (rightEnd q)))
          ≤ ((2 : ℝ) ^ q.1 / 2 * (2 : ℝ)⁻¹ ^ d) * (8 + 8) :=
            mul_le_mul_of_nonneg_left (add_le_add hL8 hR8) hfac_nn
        _ = 8 * (2 : ℝ) ^ q.1 * (2 : ℝ)⁻¹ ^ d := by ring
    calc ∑ d ∈ D, ∑ Q ∈ Tq.filter (fun Q => dOf Q = d),
            (2 : ℝ) ^ Q.k * (Q.weight 4 (leftEnd q) + Q.weight 4 (rightEnd q))
        ≤ ∑ d ∈ D, 8 * (2 : ℝ) ^ q.1 * (2 : ℝ)⁻¹ ^ d := Finset.sum_le_sum hfib
      _ = (8 * (2 : ℝ) ^ q.1) * ∑ d ∈ D, (2 : ℝ)⁻¹ ^ d := by rw [Finset.mul_sum]
      _ ≤ (8 * (2 : ℝ) ^ q.1) * 2 :=
          mul_le_mul_of_nonneg_left (sum_inv_two_pow_le D) (by positivity)
      _ = 16 * (2 : ℝ) ^ q.1 := by ring
  calc ∑ Q ∈ T, (∑ q ∈ Jset.filter (fun q => Q.k < q.1), c q Q) ^ 2
      ≤ ∑ Q ∈ T, 16 * A ^ 2 * (2 : ℝ) ^ Q.k *
          ∑ q ∈ Jset.filter (fun q => Q.k < q.1),
            (Q.weight 4 (leftEnd q) + Q.weight 4 (rightEnd q)) := Finset.sum_le_sum hQ_sq
    _ = 16 * A ^ 2 *
          ∑ Q ∈ T, (2 : ℝ) ^ Q.k * ∑ q ∈ Jset.filter (fun q => Q.k < q.1),
            (Q.weight 4 (leftEnd q) + Q.weight 4 (rightEnd q)) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
    _ = 16 * A ^ 2 *
          ∑ q ∈ Jset, ∑ Q ∈ T.filter (fun Q => Q.k < q.1),
            (2 : ℝ) ^ Q.k * (Q.weight 4 (leftEnd q) + Q.weight 4 (rightEnd q)) := by rw [hswap]
    _ ≤ 16 * A ^ 2 * ∑ q ∈ Jset, 16 * (2 : ℝ) ^ q.1 :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum hcol) (by positivity)
    _ = 16 * A ^ 2 * (16 * (3 * (2 : ℝ) ^ kTop)) := by
        rw [← Finset.mul_sum, hJ_sum_len]
    _ = 768 * A ^ 2 * (2 : ℝ) ^ kTop := by ring
    _ ≤ 1536 * A ^ 2 * (2 : ℝ) ^ kTop := by nlinarith [sq_nonneg A, two_zpow_pos kTop]

/-- **Unified BMO Energy Bound**: if `‖f x‖ ≤ 1_F(x)` and no tile `Q ∈ S` has its spatial interval
contained in `{M(1_F) > λ'}`, then `HasEnergyBound S f (bmoEnergyConst * λ')`. -/
theorem hasEnergyBound_of_not_subset_maximal_superlevel {F : Set ℝ} (hF : MeasurableSet F)
    {f : ℝ → ℂ} (hf_meas : Measurable f)
    (hf_le : ∀ x, ‖f x‖ ≤ F.indicator (1 : ℝ → ℝ) x)
    {lam : ℝ} (hlam : 0 < lam) {S : Finset Tile}
    (hS : ∀ Q ∈ S, ¬ (Q.spatialInt ⊆ maxSuperlevel F lam)) :
    HasEnergyBound S f (bmoEnergyConst * lam) := by
  classical
  refine ⟨by positivity [bmoEnergyConst_pos], ?_⟩
  intro T kTop nTop ξTop hTS hT
  by_cases hT_ne : T.Nonempty
  swap
  · rw [Finset.not_nonempty_iff_eq_empty] at hT_ne
    subst hT_ne; simp only [Finset.sum_empty]; positivity
  have hf_le_one : ∀ x, ‖f x‖ ≤ 1 := fun x => (hf_le x).trans (by
    by_cases hx : x ∈ F <;> simp [hx])
  -- Pick `y_T ∈ dyadicInt kTop nTop \ Ω'`.
  obtain ⟨Q₀, hQ₀T⟩ := hT_ne
  obtain ⟨yT, hyT_Q0, hyT_not⟩ := Set.not_subset.mp (hS Q₀ (hTS hQ₀T))
  have hyT_top : yT ∈ dyadicInt kTop nTop := (hT.1 Q₀ hQ₀T).1 hyT_Q0
  -- Split `f = f₁ + f₂` across `threeDyadic kTop nTop`.
  let f₁ : ℝ → ℂ := (threeDyadic kTop nTop).indicator f
  let f₂ : ℝ → ℂ := (threeDyadic kTop nTop)ᶜ.indicator f
  have hf1_m : Measurable f₁ := hf_meas.indicator (measurableSet_threeDyadic kTop nTop)
  have hf2_m : Measurable f₂ := hf_meas.indicator (measurableSet_threeDyadic kTop nTop).compl
  have hf1_b : ∀ x, ‖f₁ x‖ ≤ 1 := fun x => by
    by_cases hx : x ∈ threeDyadic kTop nTop
    · simp only [f₁, Set.indicator_of_mem hx]; exact hf_le_one x
    · simp [f₁, hx]
  have hf2_b : ∀ x, ‖f₂ x‖ ≤ 1 := fun x => by
    by_cases hx : x ∈ (threeDyadic kTop nTop)ᶜ
    · simp only [f₂, Set.indicator_of_mem hx]; exact hf_le_one x
    · simp [f₂, hx]
  -- Build the finite CZ partition `𝒥` of `threeDyadic kTop nTop` down to `kMin`.
  let kMin : ℤ := T.inf' ⟨Q₀, hQ₀T⟩ (fun Q => Q.k)
  have hkMin_le : ∀ Q ∈ T, kMin ≤ Q.k := fun Q hQ => Finset.inf'_le _ hQ
  have hkMin_top : kMin ≤ kTop := (hkMin_le Q₀ hQ₀T).trans (tree_scale_le hT.1 hQ₀T)
  let fuel : ℕ := (kTop - kMin).toNat
  have hfuel : kTop - (fuel : ℤ) = kMin := by omega
  let Ω := maxSuperlevel F lam
  let Jset : Finset (ℤ × ℤ) :=
    czSplit Ω fuel kTop (nTop - 1) ∪ czSplit Ω fuel kTop nTop ∪ czSplit Ω fuel kTop (nTop + 1)
  have hJ_disj : (Jset : Set (ℤ × ℤ)).PairwiseDisjoint (fun q => dyadicInt q.1 q.2) := by
    have hdisj_ab : ∀ m₁ m₂ : ℤ, m₁ ≠ m₂ →
        ∀ q₁ ∈ czSplit Ω fuel kTop m₁, ∀ q₂ ∈ czSplit Ω fuel kTop m₂,
          Disjoint (dyadicInt q₁.1 q₁.2) (dyadicInt q₂.1 q₂.2) := fun m₁ m₂ hne q₁ h1 q₂ h2 => by
      have hs1 : dyadicInt q₁.1 q₁.2 ⊆ dyadicInt kTop m₁ := by
        rw [← czSplit_biUnion Ω fuel kTop m₁]
        exact Set.subset_biUnion_of_mem (u := fun q : ℤ × ℤ => dyadicInt q.1 q.2) h1
      have hs2 : dyadicInt q₂.1 q₂.2 ⊆ dyadicInt kTop m₂ := by
        rw [← czSplit_biUnion Ω fuel kTop m₂]
        exact Set.subset_biUnion_of_mem (u := fun q : ℤ × ℤ => dyadicInt q.1 q.2) h2
      exact (dyadicInt_disjoint_of_ne hne).mono hs1 hs2
    simp only [Jset, Finset.coe_union]
    refine Set.PairwiseDisjoint.union
      (Set.PairwiseDisjoint.union (czSplit_disjoint Ω fuel kTop (nTop - 1))
        (czSplit_disjoint Ω fuel kTop nTop)
        fun q₁ h1 q₂ h2 _ => hdisj_ab (nTop - 1) nTop (by omega) q₁ h1 q₂ h2)
      (czSplit_disjoint Ω fuel kTop (nTop + 1)) fun q₁ h1 q₂ h2 _ => ?_
    rcases h1 with h1a | h1b
    · exact hdisj_ab (nTop - 1) (nTop + 1) (by omega) q₁ h1a q₂ h2
    · exact hdisj_ab nTop (nTop + 1) (by omega) q₁ h1b q₂ h2
  have hJ_union : ⋃ q ∈ Jset, dyadicInt q.1 q.2 = threeDyadic kTop nTop := by
    simp only [Jset, Finset.set_biUnion_union, czSplit_biUnion]
    ext x
    simp only [Set.mem_union, dyadicInt_def, threeDyadic_def, Set.mem_Ico]
    have hpos : (0 : ℝ) < (2 : ℝ) ^ kTop := two_zpow_pos kTop
    push_cast
    constructor
    · rintro ((⟨h1, h2⟩ | ⟨h1, h2⟩) | ⟨h1, h2⟩) <;> exact ⟨by linarith, by linarith⟩
    · rintro ⟨h1, h2⟩
      by_cases hx1 : x < (nTop : ℝ) * (2 : ℝ) ^ kTop
      · exact Or.inl (Or.inl ⟨h1, by linarith⟩)
      · by_cases hx2 : x < ((nTop : ℝ) + 1) * (2 : ℝ) ^ kTop
        · exact Or.inl (Or.inr ⟨not_lt.mp hx1, hx2⟩)
        · exact Or.inr ⟨not_lt.mp hx2, by linarith⟩
  have hJ_sum_len : ∑ q ∈ Jset, (2 : ℝ) ^ q.1 = 3 * (2 : ℝ) ^ kTop := by
    have hd_sub : ∀ m₁ m₂ : ℤ, m₁ ≠ m₂ →
        Disjoint (czSplit Ω fuel kTop m₁) (czSplit Ω fuel kTop m₂) := fun m₁ m₂ hne => by
      rw [Finset.disjoint_left]
      intro q h1 h2
      have hc1 : dyadicCenter q.1 q.2 ∈ dyadicInt kTop m₁ := by
        rw [← czSplit_biUnion Ω fuel kTop m₁]
        exact Set.mem_biUnion h1 (dyadicCenter_mem_dyadicInt _ _)
      have hc2 : dyadicCenter q.1 q.2 ∈ dyadicInt kTop m₂ := by
        rw [← czSplit_biUnion Ω fuel kTop m₂]
        exact Set.mem_biUnion h2 (dyadicCenter_mem_dyadicInt _ _)
      exact Set.disjoint_left.mp (dyadicInt_disjoint_of_ne hne) hc1 hc2
    simp only [Jset]
    rw [Finset.sum_union (Finset.disjoint_union_left.mpr
        ⟨hd_sub _ _ (by omega), hd_sub _ _ (by omega)⟩),
      Finset.sum_union (hd_sub _ _ (by omega)),
      czSplit_sum_lengths, czSplit_sum_lengths, czSplit_sum_lengths]
    ring
  have hJ_avg : ∀ q ∈ Jset, ∫ x in dyadicInt q.1 q.2, ‖f₁ x‖ ≤ 8 * lam * (2 : ℝ) ^ q.1 := by
    intro q hq
    have hq_le : q.1 ≤ kTop := by
      simp only [Jset, Finset.mem_union] at hq
      rcases hq with (h | h) | h <;> exact (czSplit_scale_bounds Ω fuel kTop _ q h).2
    have hq_sub3 : dyadicInt q.1 q.2 ⊆ threeDyadic kTop nTop := by
      rw [← hJ_union]
      exact Set.subset_biUnion_of_mem (u := fun q : ℤ × ℤ => dyadicInt q.1 q.2) hq
    have hvol_le : volume (F ∩ dyadicInt q.1 q.2) ≤ ENNReal.ofReal (8 * lam * (2 : ℝ) ^ q.1) := by
      by_cases hlt : q.1 < kTop
      · have hpar_not : ¬ (dyadicInt (q.1 + 1) (q.2 / 2) ⊆ Ω) := by
          simp only [Jset, Finset.mem_union] at hq
          rcases hq with (h | h) | h <;> exact czSplit_parent_not_sub Ω fuel kTop _ q h hlt
        obtain ⟨y, hy_par, hy_not⟩ := Set.not_subset.mp hpar_not
        have hsub_ball : dyadicInt q.1 q.2 ⊆ ball y (4 * (2 : ℝ) ^ q.1) := by
          intro x hx
          have hx_par : x ∈ dyadicInt (q.1 + 1) (q.2 / 2) := by
            have := dyadicInt_subset_ancestor (k := q.1) (k' := q.1 + 1) (n := q.2) (by omega) hx
            simpa [dyadicAncestorIdx_def] using this
          rw [dyadicInt_def, Set.mem_Ico] at hx_par hy_par
          rw [Metric.mem_ball, Real.dist_eq, abs_lt]
          have hpow : (2 : ℝ) ^ (q.1 + 1) = 2 * (2 : ℝ) ^ q.1 := by
            rw [zpow_add_one₀ (by norm_num : (2 : ℝ) ≠ 0)]; ring
          have hpos : (0 : ℝ) < (2 : ℝ) ^ q.1 := two_zpow_pos q.1
          rw [hpow] at hx_par hy_par
          exact ⟨by linarith, by linarith⟩
        refine (measure_mono (Set.inter_subset_inter_right F hsub_ball)).trans ?_
        have hball := volume_inter_ball_le_of_not_mem_maxSuperlevel hF hlam hy_not
          (by positivity : 0 < 4 * (2 : ℝ) ^ q.1)
        exact hball.trans_eq (by congr 1; ring)
      · have hq_eq : q.1 = kTop := by omega
        have hsub_ball : dyadicInt q.1 q.2 ⊆ ball yT (2 * (2 : ℝ) ^ kTop) :=
          hq_sub3.trans (threeDyadic_subset_ball hyT_top)
        refine (measure_mono (Set.inter_subset_inter_right F hsub_ball)).trans ?_
        have hball := volume_inter_ball_le_of_not_mem_maxSuperlevel hF hlam hyT_not
          (by positivity : 0 < 2 * (2 : ℝ) ^ kTop)
        rw [hq_eq]
        exact hball.trans (ENNReal.ofReal_le_ofReal (by
          have := two_zpow_pos kTop; nlinarith))
    have hint_f1 : IntegrableOn (fun x => ‖f₁ x‖) (dyadicInt q.1 q.2) volume :=
      (integrableOn_const (C := (1 : ℝ))
        (by rw [volume_dyadicInt]; exact ENNReal.ofReal_ne_top)).mono'
        hf1_m.norm.aestronglyMeasurable (.of_forall fun x => by simpa using hf1_b x)
    have hint_F : IntegrableOn (F.indicator (1 : ℝ → ℝ)) (dyadicInt q.1 q.2) volume :=
      (integrableOn_const (C := (1 : ℝ))
        (by rw [volume_dyadicInt]; exact ENNReal.ofReal_ne_top)).mono'
        (measurable_const.indicator hF).aestronglyMeasurable (.of_forall fun x => by
          by_cases hx : x ∈ F <;> simp [hx])
    calc ∫ x in dyadicInt q.1 q.2, ‖f₁ x‖
        ≤ ∫ x in dyadicInt q.1 q.2, F.indicator (1 : ℝ → ℝ) x := by
          refine setIntegral_mono_on hint_f1 hint_F (measurableSet_dyadicInt _ _) fun x hx => ?_
          simp only [f₁, Set.indicator_of_mem (hq_sub3 hx)]
          exact hf_le x
      _ = volume.real (F ∩ dyadicInt q.1 q.2) := by
          change ∫ x in dyadicInt q.1 q.2, F.indicator (fun _ => (1 : ℝ)) x = _
          rw [setIntegral_indicator hF, setIntegral_const, smul_eq_mul, mul_one, Set.inter_comm]
      _ ≤ 8 * lam * (2 : ℝ) ^ q.1 := by
          rw [Measure.real_def]
          exact ENNReal.toReal_le_of_le_ofReal (by positivity) hvol_le
  have hJ_disj_large : ∀ Q ∈ T, ∀ q ∈ Jset, Q.k < q.1 →
      Disjoint Q.spatialInt (dyadicInt q.1 q.2) := by
    intro Q hQT q hq hlt
    have hkmin_lt : kMin < q.1 := lt_of_le_of_lt (hkMin_le Q hQT) hlt
    have hq_sub_Ω : dyadicInt q.1 q.2 ⊆ Ω := by
      simp only [Jset, Finset.mem_union] at hq
      rcases hq with (h | h) | h <;> exact czSplit_stopped Ω fuel kTop _ q h (by omega)
    by_contra hnd
    have hne : (Q.spatialInt ∩ dyadicInt q.1 q.2).Nonempty :=
      Set.not_disjoint_iff_nonempty_inter.mp hnd
    have hsub : Q.spatialInt ⊆ dyadicInt q.1 q.2 := by
      rw [Tile.spatialInt_eq] at hne ⊢
      exact dyadicInt_subset_of_inter hlt.le hne
    exact hS Q (hTS hQT) (hsub.trans hq_sub_Ω)
  -- Good/bad split of `f₁`: `f₁ = g₁ + b₁`.
  let avg : (ℤ × ℤ) → ℂ := fun q =>
    (((2 : ℝ) ^ q.1)⁻¹ : ℝ) •
      ∫ t in dyadicInt q.1 q.2, Complex.exp (↑(-2 * π * ξTop * t) * Complex.I) * f₁ t
  have havg_le : ∀ q ∈ Jset, ‖avg q‖ ≤ 8 * lam := fun q hq => by
    simp only [avg, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (two_zpow_pos q.1))]
    have hnorm : ‖∫ t in dyadicInt q.1 q.2,
        Complex.exp (↑(-2 * π * ξTop * t) * Complex.I) * f₁ t‖ ≤
        ∫ t in dyadicInt q.1 q.2, ‖f₁ t‖ := by
      refine (norm_integral_le_integral_norm _).trans_eq ?_
      refine setIntegral_congr_fun (measurableSet_dyadicInt _ _) fun t _ => ?_
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
    calc ((2 : ℝ) ^ q.1)⁻¹ * ‖∫ t in dyadicInt q.1 q.2,
            Complex.exp (↑(-2 * π * ξTop * t) * Complex.I) * f₁ t‖
        ≤ ((2 : ℝ) ^ q.1)⁻¹ * (8 * lam * (2 : ℝ) ^ q.1) :=
          mul_le_mul_of_nonneg_left (hnorm.trans (hJ_avg q hq)) (by positivity)
      _ = 8 * lam := by field_simp [(two_zpow_pos q.1).ne']
  let g₁ : ℝ → ℂ := fun x =>
    ∑ q ∈ Jset, (dyadicInt q.1 q.2).indicator
      (fun t => Complex.exp (↑(2 * π * ξTop * t) * Complex.I) * avg q) x
  let bq : (ℤ × ℤ) → ℝ → ℂ := fun q =>
    (dyadicInt q.1 q.2).indicator
      (fun t => f₁ t - Complex.exp (↑(2 * π * ξTop * t) * Complex.I) * avg q)
  let b₁ : ℝ → ℂ := fun x => ∑ q ∈ Jset, bq q x
  have hg1_m : Measurable g₁ :=
    Finset.measurable_sum Jset fun q _ =>
      ((Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
        (continuous_const.mul continuous_id)).mul continuous_const)).measurable.mul
        measurable_const).indicator (measurableSet_dyadicInt q.1 q.2)
  have hbq_m : ∀ q, Measurable (bq q) := fun q =>
    (hf1_m.sub ((Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
      (continuous_const.mul continuous_id)).mul continuous_const)).measurable.mul
      measurable_const)).indicator (measurableSet_dyadicInt q.1 q.2)
  have hb1_m : Measurable b₁ := Finset.measurable_sum Jset fun q _ => hbq_m q
  have hg1_norm : ∀ x, ‖g₁ x‖ ≤ 8 * lam := fun x => by
    by_cases hex : ∃ q ∈ Jset, x ∈ dyadicInt q.1 q.2
    · rcases hex with ⟨q₀, hq₀, hx₀⟩
      have hsum : g₁ x = Complex.exp (↑(2 * π * ξTop * x) * Complex.I) * avg q₀ := by
        simp only [g₁]
        rw [Finset.sum_eq_single q₀]
        · exact Set.indicator_of_mem hx₀ _
        · intro q hq hne
          have hnot : x ∉ dyadicInt q.1 q.2 := fun hx =>
            Set.disjoint_left.mp (hJ_disj hq₀ hq hne.symm) hx₀ hx
          exact Set.indicator_of_notMem hnot _
        · intro h; exact (h hq₀).elim
      rw [hsum, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
      exact havg_le q₀ hq₀
    · push Not at hex
      have hsum : g₁ x = 0 := Finset.sum_eq_zero fun q hq =>
        Set.indicator_of_notMem (hex q hq) _
      rw [hsum, norm_zero]; positivity
  have hb1_norm : ∀ x, ‖b₁ x‖ ≤ 1 + 8 * lam := fun x => by
    by_cases hex : ∃ q ∈ Jset, x ∈ dyadicInt q.1 q.2
    · rcases hex with ⟨q₀, hq₀, hx₀⟩
      have hsum : b₁ x = f₁ x - Complex.exp (↑(2 * π * ξTop * x) * Complex.I) * avg q₀ := by
        simp only [b₁]
        rw [Finset.sum_eq_single q₀]
        · exact Set.indicator_of_mem hx₀ _
        · intro q hq hne
          have hnot : x ∉ dyadicInt q.1 q.2 := fun hx =>
            Set.disjoint_left.mp (hJ_disj hq₀ hq hne.symm) hx₀ hx
          exact Set.indicator_of_notMem hnot _
        · intro h; exact (h hq₀).elim
      rw [hsum]
      refine (norm_sub_le _ _).trans ?_
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
      linarith [hf1_b x, havg_le q₀ hq₀]
    · push Not at hex
      have hsum : b₁ x = 0 := Finset.sum_eq_zero fun q hq =>
        Set.indicator_of_notMem (hex q hq) _
      rw [hsum, norm_zero]; positivity
  have hf_decomp : ∀ x, f x = g₁ x + b₁ x + f₂ x := fun x => by
    have hf1_eq : f₁ x = g₁ x + b₁ x := by
      by_cases hx : x ∈ threeDyadic kTop nTop
      · rw [← hJ_union, Set.mem_iUnion₂] at hx
        rcases hx with ⟨q₀, hq₀, hx₀⟩
        have hg : g₁ x = Complex.exp (↑(2 * π * ξTop * x) * Complex.I) * avg q₀ := by
          simp only [g₁]
          rw [Finset.sum_eq_single q₀]
          · exact Set.indicator_of_mem hx₀ _
          · intro q hq hne
            exact Set.indicator_of_notMem (fun hx' =>
              Set.disjoint_left.mp (hJ_disj hq₀ hq hne.symm) hx₀ hx') _
          · intro h; exact (h hq₀).elim
        have hb : b₁ x = f₁ x - Complex.exp (↑(2 * π * ξTop * x) * Complex.I) * avg q₀ := by
          simp only [b₁]
          rw [Finset.sum_eq_single q₀]
          · exact Set.indicator_of_mem hx₀ _
          · intro q hq hne
            exact Set.indicator_of_notMem (fun hx' =>
              Set.disjoint_left.mp (hJ_disj hq₀ hq hne.symm) hx₀ hx') _
          · intro h; exact (h hq₀).elim
        rw [hg, hb]; ring
      · have hnot : ∀ q ∈ Jset, x ∉ dyadicInt q.1 q.2 := fun q hq hxq =>
          hx (hJ_union ▸ Set.mem_biUnion hq hxq)
        have hg : g₁ x = 0 := Finset.sum_eq_zero fun q hq => Set.indicator_of_notMem (hnot q hq) _
        have hb : b₁ x = 0 := Finset.sum_eq_zero fun q hq => Set.indicator_of_notMem (hnot q hq) _
        rw [hg, hb, add_zero]; exact Set.indicator_of_notMem hx f
    calc f x = f₁ x + f₂ x :=
          (congr_fun (Set.indicator_self_add_compl (threeDyadic kTop nTop) f) x).symm
      _ = g₁ x + b₁ x + f₂ x := by rw [hf1_eq]
  have hsplit3 : ∑ Q ∈ T, ‖tileCoeff f Q‖ ^ 2 ≤
      3 * (∑ Q ∈ T, ‖tileCoeff g₁ Q‖ ^ 2) +
      3 * (∑ Q ∈ T, ‖tileCoeff b₁ Q‖ ^ 2) +
      3 * (∑ Q ∈ T, ‖tileCoeff f₂ Q‖ ^ 2) := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun Q _ => ?_
    have hcoeff : tileCoeff f Q = tileCoeff g₁ Q + tileCoeff b₁ Q + tileCoeff f₂ Q := by
      have h1 : tileCoeff f Q = tileCoeff (fun x => g₁ x + b₁ x) Q + tileCoeff f₂ Q := by
        rw [show f = fun x => (g₁ x + b₁ x) + f₂ x from funext hf_decomp]
        exact tileCoeff_add_of_bounded (hg1_m.add hb1_m) hf2_m
          (fun x => (norm_add_le _ _).trans (add_le_add (hg1_norm x) (hb1_norm x))) hf2_b Q
      rw [h1, tileCoeff_add_of_bounded hg1_m hb1_m hg1_norm hb1_norm Q]
    rw [hcoeff]
    have htri : ‖tileCoeff g₁ Q + tileCoeff b₁ Q + tileCoeff f₂ Q‖ ≤
        ‖tileCoeff g₁ Q‖ + ‖tileCoeff b₁ Q‖ + ‖tileCoeff f₂ Q‖ :=
      (norm_add_le _ _).trans (by gcongr; exact norm_add_le _ _)
    have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
    nlinarith [sq_nonneg (‖tileCoeff g₁ Q‖ - ‖tileCoeff b₁ Q‖),
      sq_nonneg (‖tileCoeff b₁ Q‖ - ‖tileCoeff f₂ Q‖),
      sq_nonneg (‖tileCoeff g₁ Q‖ - ‖tileCoeff f₂ Q‖)]
  -- Bound 1: good part `g₁` via `hasEnergyBound_of_norm_le`.
  have hg1_bound : ∑ Q ∈ T, ‖tileCoeff g₁ Q‖ ^ 2 ≤
      64 * lInfEnergyConst ^ 2 * lam ^ 2 * (2 : ℝ) ^ kTop := by
    have hE := hasEnergyBound_of_norm_le (P := T) (C := 8 * lam) (by positivity) hg1_m hg1_norm
    have h := hE.2 T kTop nTop ξTop Finset.Subset.rfl hT
    linarith [show (lInfEnergyConst * (8 * lam)) ^ 2 * (2 : ℝ) ^ kTop =
      64 * lInfEnergyConst ^ 2 * lam ^ 2 * (2 : ℝ) ^ kTop by ring]
  -- Bound 2: exterior tail `f₂` via `integral_indicator_bumpWeight_outside_le`.
  have hf2_bound : ∑ Q ∈ T, ‖tileCoeff f₂ Q‖ ^ 2 ≤
      2 * (1296 * phiDecayConst 4) ^ 2 * lam ^ 2 * (2 : ℝ) ^ kTop := by
    have hQ : ∀ Q ∈ T, ‖tileCoeff f₂ Q‖ ^ 2 ≤
        (1296 * phiDecayConst 4 * lam) ^ 2 *
          ((2 : ℝ) ^ Q.k * (2 : ℝ) ^ (-((6 : ℤ) * (kTop - Q.k)))) := fun Q hQT => by
      have hkle : Q.k ≤ kTop := tree_scale_le hT.1 hQT
      have hcQ_mem : Q.spatialCenter ∈ dyadicInt kTop nTop :=
        (hT.1 Q hQT).1 (by rw [Tile.spatialCenter_eq, Tile.spatialInt_eq]
                           exact dyadicCenter_mem_dyadicInt _ _)
      have hdist_y : |yT - Q.spatialCenter| ≤ 2 * (2 : ℝ) ^ kTop := by
        rw [dyadicInt_def, Set.mem_Ico] at hyT_top hcQ_mem
        rw [abs_le]; have := two_zpow_pos kTop; exact ⟨by linarith, by linarith⟩
      have hhr : (2 : ℝ) ^ Q.k / 2 ≤ (2 : ℝ) ^ kTop := by
        have : (2 : ℝ) ^ Q.k ≤ (2 : ℝ) ^ kTop := zpow_le_zpow_right₀ (by norm_num) hkle
        linarith [two_zpow_pos Q.k]
      have hout := integral_indicator_bumpWeight_outside_le hF hlam hyT_not hhr hdist_y
        (measurableSet_threeDyadic kTop nTop).compl
        (fun x hx => abs_sub_ge_of_not_mem_threeDyadic hx hcQ_mem)
      have hcoef : ‖tileCoeff f₂ Q‖ ≤
          1296 * phiDecayConst 4 * lam * (2 : ℝ) ^ (-(3 : ℤ) * (kTop - Q.k)) *
            (2 : ℝ) ^ ((Q.k : ℝ) / 2) := by
        rw [tileCoeff_def]
        refine (norm_integral_le_integral_norm _).trans ?_
        have hdom_int : Integrable (fun x =>
            (phiDecayConst 4 * (2 : ℝ) ^ (-(Q.k : ℝ) / 2)) *
              ((threeDyadic kTop nTop)ᶜ.indicator
                (fun t => F.indicator (1 : ℝ → ℝ) t * bumpWeight 4 Q.k Q.spatialCenter t) x))
            volume := by
          have hw : Integrable (fun t => F.indicator (1 : ℝ → ℝ) t *
              bumpWeight 4 Q.k Q.spatialCenter t) volume :=
            (integrable_bumpWeight (N := 4) (by omega) Q.k Q.spatialCenter).mono'
              ((measurable_const.indicator hF).mul
                (continuous_bumpWeight 4 Q.k Q.spatialCenter).measurable).aestronglyMeasurable
              (.of_forall fun t => by
                rw [Real.norm_eq_abs, abs_mul, abs_of_pos (bumpWeight_pos _ _ _ _)]
                have h1 : |F.indicator (1 : ℝ → ℝ) t| ≤ 1 := by by_cases ht : t ∈ F <;> simp [ht]
                nlinarith [bumpWeight_pos 4 Q.k Q.spatialCenter t])
          exact (hw.indicator (measurableSet_threeDyadic kTop nTop).compl).const_mul _
        have hnorm_int : Integrable (fun x => ‖f₂ x * star (wavePacket Q x)‖) volume := by
          refine (integrable_wavePacket Q).norm.mono'
            (hf2_m.aestronglyMeasurable.mul
              (continuous_wavePacket Q).aestronglyMeasurable.star).norm
            (.of_forall fun x => by
              rw [norm_norm, norm_mul, norm_star]
              nlinarith [hf2_b x, norm_nonneg (wavePacket Q x)])
        have hpt : ∀ x, ‖f₂ x * star (wavePacket Q x)‖ ≤
            (phiDecayConst 4 * (2 : ℝ) ^ (-(Q.k : ℝ) / 2)) *
              ((threeDyadic kTop nTop)ᶜ.indicator
                (fun t => F.indicator (1 : ℝ → ℝ) t * bumpWeight 4 Q.k Q.spatialCenter t) x) := by
          intro x
          by_cases hx : x ∈ (threeDyadic kTop nTop)ᶜ
          · simp only [f₂, Set.indicator_of_mem hx, norm_mul, norm_star]
            have hw := norm_wavePacket_le 4 Q x
            rw [Tile.weight_eq] at hw
            calc ‖f x‖ * ‖wavePacket Q x‖
                ≤ F.indicator (1 : ℝ → ℝ) x *
                    (phiDecayConst 4 * (2 : ℝ) ^ (-(Q.k : ℝ) / 2) *
                      bumpWeight 4 Q.k Q.spatialCenter x) :=
                  mul_le_mul (hf_le x) hw (norm_nonneg _)
                    (Set.indicator_nonneg (fun _ _ => by norm_num) x)
              _ = _ := by ring
          · simp [f₂, hx]
        have hpow_le : (1 + (2 : ℝ) ^ kTop / (2 : ℝ) ^ Q.k) ^ (-(3 : ℝ)) ≤
            (2 : ℝ) ^ (-(3 : ℤ) * (kTop - Q.k)) := by
          have hdiv : (2 : ℝ) ^ kTop / (2 : ℝ) ^ Q.k = (2 : ℝ) ^ (kTop - Q.k) :=
            (zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0) kTop Q.k).symm
          rw [hdiv, Real.rpow_neg (by positivity)]
          have h3 : (1 + (2 : ℝ) ^ (kTop - Q.k)) ^ (3 : ℝ) =
              (1 + (2 : ℝ) ^ (kTop - Q.k)) ^ (3 : ℕ) := by exact_mod_cast Real.rpow_natCast _ 3
          rw [h3]
          have hle1 : ((2 : ℝ) ^ (kTop - Q.k)) ^ 3 ≤ (1 + (2 : ℝ) ^ (kTop - Q.k)) ^ 3 :=
            pow_le_pow_left₀ (two_zpow_pos _).le (by linarith) 3
          calc ((1 + (2 : ℝ) ^ (kTop - Q.k)) ^ 3)⁻¹
              ≤ (((2 : ℝ) ^ (kTop - Q.k)) ^ 3)⁻¹ := inv_anti₀ (by positivity) hle1
            _ = (2 : ℝ) ^ (-(3 : ℤ) * (kTop - Q.k)) := by
                rw [← zpow_natCast _ 3, ← zpow_mul, ← zpow_neg]; congr 1; ring
        have hrp : (2 : ℝ) ^ (-(Q.k : ℝ) / 2) * (2 : ℝ) ^ Q.k = (2 : ℝ) ^ ((Q.k : ℝ) / 2) := by
          rw [← Real.rpow_intCast (2 : ℝ) Q.k, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
          congr 1; ring
        calc ∫ x, ‖f₂ x * star (wavePacket Q x)‖
            ≤ (phiDecayConst 4 * (2 : ℝ) ^ (-(Q.k : ℝ) / 2)) *
                ∫ x in (threeDyadic kTop nTop)ᶜ,
                  F.indicator (1 : ℝ → ℝ) x * bumpWeight 4 Q.k Q.spatialCenter x := by
              rw [← integral_indicator (measurableSet_threeDyadic kTop nTop).compl,
                ← integral_const_mul]
              exact integral_mono hnorm_int hdom_int hpt
          _ ≤ (phiDecayConst 4 * (2 : ℝ) ^ (-(Q.k : ℝ) / 2)) *
                (1296 * lam * (2 : ℝ) ^ Q.k *
                  (1 + (2 : ℝ) ^ kTop / (2 : ℝ) ^ Q.k) ^ (-(3 : ℝ))) :=
              mul_le_mul_of_nonneg_left hout (by positivity [phiDecayConst_pos 4])
          _ ≤ (phiDecayConst 4 * (2 : ℝ) ^ (-(Q.k : ℝ) / 2)) *
                (1296 * lam * (2 : ℝ) ^ Q.k * (2 : ℝ) ^ (-(3 : ℤ) * (kTop - Q.k))) := by
              gcongr; positivity [phiDecayConst_pos 4]
          _ = 1296 * phiDecayConst 4 * lam * (2 : ℝ) ^ (-(3 : ℤ) * (kTop - Q.k)) *
                ((2 : ℝ) ^ (-(Q.k : ℝ) / 2) * (2 : ℝ) ^ Q.k) := by ring
          _ = _ := by rw [hrp]
      calc ‖tileCoeff f₂ Q‖ ^ 2
          ≤ (1296 * phiDecayConst 4 * lam * (2 : ℝ) ^ (-(3 : ℤ) * (kTop - Q.k)) *
              (2 : ℝ) ^ ((Q.k : ℝ) / 2)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hcoef 2
        _ = (1296 * phiDecayConst 4 * lam) ^ 2 *
              (((2 : ℝ) ^ ((Q.k : ℝ) / 2)) ^ 2 * ((2 : ℝ) ^ (-(3 : ℤ) * (kTop - Q.k))) ^ 2) := by
            ring
        _ = (1296 * phiDecayConst 4 * lam) ^ 2 *
              ((2 : ℝ) ^ Q.k * (2 : ℝ) ^ (-((6 : ℤ) * (kTop - Q.k)))) := by
            have h1 : ((2 : ℝ) ^ ((Q.k : ℝ) / 2)) ^ 2 = (2 : ℝ) ^ Q.k := by
              rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
              simp only [Nat.cast_ofNat, div_mul_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0),
                Real.rpow_intCast]
            have h2 : ((2 : ℝ) ^ (-(3 : ℤ) * (kTop - Q.k))) ^ 2 =
                (2 : ℝ) ^ (-((6 : ℤ) * (kTop - Q.k))) := by
              rw [← zpow_natCast _ 2, ← zpow_mul]; congr 1; ring
            rw [h1, h2]
    calc ∑ Q ∈ T, ‖tileCoeff f₂ Q‖ ^ 2
        ≤ (1296 * phiDecayConst 4 * lam) ^ 2 *
            ∑ Q ∈ T, (2 : ℝ) ^ Q.k * (2 : ℝ) ^ (-((6 : ℤ) * (kTop - Q.k))) := by
          rw [Finset.mul_sum]; exact Finset.sum_le_sum hQ
      _ ≤ (1296 * phiDecayConst 4 * lam) ^ 2 * (2 * (2 : ℝ) ^ kTop) :=
          mul_le_mul_of_nonneg_left (sum_tree_scale_decay_le hT.1 (r := 6) (by omega))
            (sq_nonneg _)
      _ = 2 * (1296 * phiDecayConst 4) ^ 2 * lam ^ 2 * (2 : ℝ) ^ kTop := by ring
  -- Bound 3: bad part `b₁ = ∑_{q ∈ Jset} bq q`, split into `q.1 ≤ Q.k` and `Q.k < q.1`.
  have hbq_tileCoeff : ∀ Q : Tile, tileCoeff b₁ Q = ∑ q ∈ Jset, tileCoeff (bq q) Q := fun Q => by
    simp only [tileCoeff_def, b₁, Finset.sum_mul]
    refine MeasureTheory.integral_finsetSum Jset fun q hq => ?_
    refine ((integrable_wavePacket Q).norm.const_mul (1 + 8 * lam)).mono'
      ((hbq_m q).aestronglyMeasurable.mul
        (continuous_wavePacket Q).aestronglyMeasurable.star) (.of_forall fun x => ?_)
    rw [norm_mul, norm_star]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    by_cases hx : x ∈ dyadicInt q.1 q.2
    · simp only [bq, Set.indicator_of_mem hx]
      refine (norm_sub_le _ _).trans ?_
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
      linarith [hf1_b x, havg_le q hq]
    · simp only [bq, Set.indicator_of_notMem hx, norm_zero]; positivity
  have hbq_cancel : ∀ q ∈ Jset,
      ∫ t in dyadicInt q.1 q.2, Complex.exp (↑(-2 * π * ξTop * t) * Complex.I) * bq q t = 0 := by
    intro q _
    have heq : Set.EqOn (fun t => Complex.exp (↑(-2 * π * ξTop * t) * Complex.I) * bq q t)
        (fun t => Complex.exp (↑(-2 * π * ξTop * t) * Complex.I) * f₁ t - avg q)
        (dyadicInt q.1 q.2) := fun t ht => by
      simp only [bq, Set.indicator_of_mem ht, mul_sub]
      congr 1
      rw [← mul_assoc, ← Complex.exp_add]
      have h0 : (↑(-2 * π * ξTop * t) * Complex.I : ℂ) + ↑(2 * π * ξTop * t) * Complex.I = 0 := by
        push_cast; ring
      rw [h0, Complex.exp_zero, one_mul]
    rw [setIntegral_congr_fun (measurableSet_dyadicInt _ _) heq]
    have hint_ef : IntegrableOn (fun t => Complex.exp (↑(-2 * π * ξTop * t) * Complex.I) * f₁ t)
        (dyadicInt q.1 q.2) volume := by
      refine (integrableOn_const (C := (1 : ℝ))
        (by rw [volume_dyadicInt]; exact ENNReal.ofReal_ne_top)).mono'
        (((Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
          (continuous_const.mul continuous_id)).mul continuous_const)).measurable.mul
          hf1_m).aestronglyMeasurable) (.of_forall fun t => ?_)
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
      exact hf1_b t
    have hint_c : IntegrableOn (fun _ : ℝ => avg q) (dyadicInt q.1 q.2) volume :=
      integrableOn_const (by rw [volume_dyadicInt]; exact ENNReal.ofReal_ne_top)
    rw [integral_sub hint_ef hint_c, setIntegral_const, Measure.real_def, volume_dyadicInt,
      ENNReal.toReal_ofReal (two_zpow_pos q.1).le]
    simp only [avg, smul_smul, mul_inv_cancel₀ (two_zpow_pos q.1).ne', one_smul, sub_self]
  have hbq_L1 : ∀ q ∈ Jset, ∫ t in dyadicInt q.1 q.2, ‖bq q t‖ ≤ 16 * lam * (2 : ℝ) ^ q.1 := by
    intro q hq
    have heq : Set.EqOn (fun t => ‖bq q t‖)
        (fun t => ‖f₁ t - Complex.exp (↑(2 * π * ξTop * t) * Complex.I) * avg q‖)
        (dyadicInt q.1 q.2) := fun t ht => by simp [bq, ht]
    rw [setIntegral_congr_fun (measurableSet_dyadicInt _ _) heq]
    have hint1 : IntegrableOn (fun t => ‖f₁ t‖) (dyadicInt q.1 q.2) volume :=
      (integrableOn_const (C := (1 : ℝ))
        (by rw [volume_dyadicInt]; exact ENNReal.ofReal_ne_top)).mono'
        hf1_m.norm.aestronglyMeasurable (.of_forall fun t => by simpa using hf1_b t)
    have hint2 : IntegrableOn (fun _ : ℝ => 8 * lam) (dyadicInt q.1 q.2) volume :=
      integrableOn_const (by rw [volume_dyadicInt]; exact ENNReal.ofReal_ne_top)
    have hint_sub : IntegrableOn (fun t =>
        ‖f₁ t - Complex.exp (↑(2 * π * ξTop * t) * Complex.I) * avg q‖)
        (dyadicInt q.1 q.2) volume :=
      (integrableOn_const (C := 1 + 8 * lam)
        (by rw [volume_dyadicInt]; exact ENNReal.ofReal_ne_top)).mono'
        ((hf1_m.sub ((Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
          (continuous_const.mul continuous_id)).mul continuous_const)).measurable.mul
          measurable_const)).norm.aestronglyMeasurable) (.of_forall fun t => by
          rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
          refine (norm_sub_le _ _).trans ?_
          rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
          linarith [hf1_b t, havg_le q hq])
    calc ∫ t in dyadicInt q.1 q.2, ‖f₁ t - Complex.exp (↑(2 * π * ξTop * t) * Complex.I) * avg q‖
        ≤ ∫ t in dyadicInt q.1 q.2, (‖f₁ t‖ + 8 * lam) := by
          refine setIntegral_mono_on hint_sub (hint1.add hint2) (measurableSet_dyadicInt _ _)
            fun t _ => ?_
          refine (norm_sub_le _ _).trans ?_
          rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
          linarith [havg_le q hq]
      _ = (∫ t in dyadicInt q.1 q.2, ‖f₁ t‖) + ∫ _ in dyadicInt q.1 q.2, (8 * lam) :=
          integral_add hint1 hint2
      _ ≤ 8 * lam * (2 : ℝ) ^ q.1 + (8 * lam) * (2 : ℝ) ^ q.1 := by
          rw [setIntegral_const, smul_eq_mul, Measure.real_def, volume_dyadicInt,
            ENNReal.toReal_ofReal (two_zpow_pos q.1).le]
          linarith [hJ_avg q hq]
      _ = 16 * lam * (2 : ℝ) ^ q.1 := by ring
  -- Sub-bound 3a: small cubes `q.1 ≤ Q.k` via modulated Lipschitz cancellation + Schur CS.
  have hsmall_single : ∀ Q ∈ T, ∀ q ∈ Jset, q.1 ≤ Q.k →
      ‖tileCoeff (bq q) Q‖ ≤
        bmoSmallConst * lam * (2 : ℝ) ^ (-(Q.k : ℝ) / 2) *
          (2 : ℝ) ^ (q.1 - Q.k) * (2 : ℝ) ^ q.1 * Q.weight 4 (dyadicCenter q.1 q.2) := by
    intro Q hQT q hq hqle
    let ψ : ℝ → ℂ := fun t => Complex.exp (↑(-2 * π * ξTop * t) * Complex.I) * wavePacket Q t
    let cq := dyadicCenter q.1 q.2
    have hcoeff_eq : tileCoeff (bq q) Q =
        ∫ t in dyadicInt q.1 q.2,
          (Complex.exp (↑(-2 * π * ξTop * t) * Complex.I) * bq q t) * star (ψ t - ψ cq) := by
      rw [tileCoeff_def]
      have hsupp : ∫ t, bq q t * star (wavePacket Q t) =
          ∫ t in dyadicInt q.1 q.2, bq q t * star (wavePacket Q t) := by
        rw [← integral_indicator (measurableSet_dyadicInt _ _)]
        refine integral_congr_ae (.of_forall fun t => ?_)
        by_cases ht : t ∈ dyadicInt q.1 q.2
        · simp [ht]
        · simp [bq, ht]
      rw [hsupp]
      have hrew : ∀ t, bq q t * star (wavePacket Q t) =
          (Complex.exp (↑(-2 * π * ξTop * t) * Complex.I) * bq q t) * star (ψ t) := fun t => by
        simp only [ψ, star_mul, Complex.star_def]
        rw [← Complex.exp_conj]
        have hconj : starRingEnd ℂ (↑(-2 * π * ξTop * t) * Complex.I) =
            ↑(2 * π * ξTop * t) * Complex.I := by
          simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
          push_cast; ring
        rw [hconj]
        calc bq q t * (starRingEnd ℂ) (wavePacket Q t)
            = (Complex.exp (↑(-2 * π * ξTop * t) * Complex.I) *
                Complex.exp (↑(2 * π * ξTop * t) * Complex.I)) *
                (bq q t * (starRingEnd ℂ) (wavePacket Q t)) := by
              rw [← Complex.exp_add]
              have h0 : (↑(-2 * π * ξTop * t) * Complex.I : ℂ) +
                  ↑(2 * π * ξTop * t) * Complex.I = 0 := by push_cast; ring
              rw [h0, Complex.exp_zero, one_mul]
          _ = _ := by ring
      simp_rw [hrew]
      have hsub_int : ∫ t in dyadicInt q.1 q.2,
          (Complex.exp (↑(-2 * π * ξTop * t) * Complex.I) * bq q t) * star (ψ t - ψ cq) =
          (∫ t in dyadicInt q.1 q.2,
            (Complex.exp (↑(-2 * π * ξTop * t) * Complex.I) * bq q t) * star (ψ t)) -
          (∫ t in dyadicInt q.1 q.2,
            (Complex.exp (↑(-2 * π * ξTop * t) * Complex.I) * bq q t) * star (ψ cq)) := by
        simp_rw [star_sub, mul_sub]
        have h1 : IntegrableOn (fun t =>
            (Complex.exp (↑(-2 * π * ξTop * t) * Complex.I) * bq q t) * star (ψ t))
            (dyadicInt q.1 q.2) volume := by
          refine ((integrable_wavePacket Q).norm.const_mul (1 + 8 * lam)).integrableOn.mono'
            ((((Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
              (continuous_const.mul continuous_id)).mul continuous_const)).measurable.mul
              (hbq_m q)).mul (continuous_star.measurable.comp
              ((Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
              (continuous_const.mul continuous_id)).mul continuous_const)).measurable.mul
              (continuous_wavePacket Q).measurable))).aestronglyMeasurable)
            (.of_forall fun t => ?_)
          rw [norm_mul, norm_mul, norm_star, norm_mul, Complex.norm_exp_ofReal_mul_I,
            one_mul, one_mul]
          refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
          by_cases ht : t ∈ dyadicInt q.1 q.2
          · simp only [bq, Set.indicator_of_mem ht]
            refine (norm_sub_le _ _).trans ?_
            rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
            linarith [hf1_b t, havg_le q hq]
          · simp only [bq, Set.indicator_of_notMem ht, norm_zero]; positivity
        have h2 : IntegrableOn (fun t =>
            (Complex.exp (↑(-2 * π * ξTop * t) * Complex.I) * bq q t) * star (ψ cq))
            (dyadicInt q.1 q.2) volume := by
          refine (integrableOn_const (C := (1 + 8 * lam) * ‖ψ cq‖)
            (by rw [volume_dyadicInt]; exact ENNReal.ofReal_ne_top)).mono'
            (((Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
              (continuous_const.mul continuous_id)).mul continuous_const)).measurable.mul
              (hbq_m q)).mul measurable_const).aestronglyMeasurable (.of_forall fun t => ?_)
          rw [norm_mul, norm_mul, norm_star, Complex.norm_exp_ofReal_mul_I, one_mul]
          refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
          by_cases ht : t ∈ dyadicInt q.1 q.2
          · simp only [bq, Set.indicator_of_mem ht]
            refine (norm_sub_le _ _).trans ?_
            rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
            linarith [hf1_b t, havg_le q hq]
          · simp only [bq, Set.indicator_of_notMem ht, norm_zero]; positivity
        exact integral_sub h1 h2
      rw [hsub_int, integral_mul_const, hbq_cancel q hq, zero_mul, sub_zero]
    rw [hcoeff_eq]
    refine (norm_integral_le_integral_norm _).trans ?_
    have hdiff_le : ∀ t ∈ dyadicInt q.1 q.2, ‖ψ t - ψ cq‖ ≤
        (16 * (2 * π * phiDecayConst 4 + phiDerivDecayConst 4)) *
          (2 : ℝ) ^ (q.1 - Q.k) * (2 : ℝ) ^ (-(Q.k : ℝ) / 2) * Q.weight 4 cq := fun t ht => by
      have hdist : |t - cq| ≤ (2 : ℝ) ^ q.1 := by
        have := abs_sub_dyadicCenter_le ht; linarith [two_zpow_pos q.1]
      have hle_len : |t - cq| ≤ Q.spatialLen := by
        rw [Tile.spatialLen_eq]
        exact hdist.trans (zpow_le_zpow_right₀ (by norm_num) hqle)
      have hlip := norm_modulated_wavePacket_sub_le 4 (hT.1 Q hQT).2 hle_len
      have hdiv : |t - cq| / (2 : ℝ) ^ Q.k ≤ (2 : ℝ) ^ (q.1 - Q.k) := by
        rw [zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0)]
        exact div_le_div_of_nonneg_right hdist (two_zpow_pos Q.k).le
      calc ‖ψ t - ψ cq‖
          ≤ (2 ^ 4 * (2 * π * phiDecayConst 4 + phiDerivDecayConst 4)) *
              (|t - cq| / Q.spatialLen) * (2 : ℝ) ^ (-(Q.k : ℝ) / 2) * Q.weight 4 cq := hlip
        _ ≤ (16 * (2 * π * phiDecayConst 4 + phiDerivDecayConst 4)) *
              (2 : ℝ) ^ (q.1 - Q.k) * (2 : ℝ) ^ (-(Q.k : ℝ) / 2) * Q.weight 4 cq := by
            have hw0 : 0 ≤ Q.weight 4 cq := by
              rw [Tile.weight_eq]; exact (bumpWeight_pos _ _ _ _).le
            have hpd := phiDecayConst_pos 4
            have hpdd := phiDerivDecayConst_pos 4
            rw [Tile.spatialLen_eq, show (2 : ℝ) ^ 4 = 16 by norm_num]
            gcongr
    have hint_lhs : IntegrableOn (fun t =>
        ‖(Complex.exp (↑(-2 * π * ξTop * t) * Complex.I) * bq q t) * star (ψ t - ψ cq)‖)
        (dyadicInt q.1 q.2) volume := by
      have hint_bq : IntegrableOn (fun t => ‖bq q t‖) (dyadicInt q.1 q.2) volume :=
        (integrableOn_const (C := 1 + 8 * lam)
          (by rw [volume_dyadicInt]; exact ENNReal.ofReal_ne_top)).mono'
          (hbq_m q).norm.aestronglyMeasurable (.of_forall fun t => by
            rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
            by_cases ht : t ∈ dyadicInt q.1 q.2
            · simp only [bq, Set.indicator_of_mem ht]
              refine (norm_sub_le _ _).trans ?_
              rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
              linarith [hf1_b t, havg_le q hq]
            · simp only [bq, Set.indicator_of_notMem ht, norm_zero]; positivity)
      refine (hint_bq.const_mul ((16 * (2 * π * phiDecayConst 4 + phiDerivDecayConst 4)) *
          (2 : ℝ) ^ (q.1 - Q.k) * (2 : ℝ) ^ (-(Q.k : ℝ) / 2) * Q.weight 4 cq)).mono'
        ((((Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
          (continuous_const.mul continuous_id)).mul continuous_const)).measurable.mul
          (hbq_m q)).mul (continuous_star.measurable.comp
          (((Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
          (continuous_const.mul continuous_id)).mul continuous_const)).measurable.mul
          (continuous_wavePacket Q).measurable).sub
            measurable_const))).norm.aestronglyMeasurable)
        ((ae_restrict_mem (measurableSet_dyadicInt _ _)).mono fun t ht => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _), norm_mul, norm_mul, norm_star,
        Complex.norm_exp_ofReal_mul_I, one_mul, mul_comm]
      exact mul_le_mul_of_nonneg_right (hdiff_le t ht) (norm_nonneg _)
    have hint_rhs : IntegrableOn (fun t =>
        ((16 * (2 * π * phiDecayConst 4 + phiDerivDecayConst 4)) *
          (2 : ℝ) ^ (q.1 - Q.k) * (2 : ℝ) ^ (-(Q.k : ℝ) / 2) * Q.weight 4 cq) * ‖bq q t‖)
        (dyadicInt q.1 q.2) volume := by
      have hint_bq : IntegrableOn (fun t => ‖bq q t‖) (dyadicInt q.1 q.2) volume :=
        (integrableOn_const (C := 1 + 8 * lam)
          (by rw [volume_dyadicInt]; exact ENNReal.ofReal_ne_top)).mono'
          (hbq_m q).norm.aestronglyMeasurable (.of_forall fun t => by
            rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
            by_cases ht : t ∈ dyadicInt q.1 q.2
            · simp only [bq, Set.indicator_of_mem ht]
              refine (norm_sub_le _ _).trans ?_
              rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
              linarith [hf1_b t, havg_le q hq]
            · simp only [bq, Set.indicator_of_notMem ht, norm_zero]; positivity)
      exact hint_bq.const_mul _
    calc ∫ t in dyadicInt q.1 q.2,
            ‖(Complex.exp (↑(-2 * π * ξTop * t) * Complex.I) * bq q t) * star (ψ t - ψ cq)‖
        ≤ ∫ t in dyadicInt q.1 q.2,
            ((16 * (2 * π * phiDecayConst 4 + phiDerivDecayConst 4)) *
              (2 : ℝ) ^ (q.1 - Q.k) * (2 : ℝ) ^ (-(Q.k : ℝ) / 2) * Q.weight 4 cq) * ‖bq q t‖ := by
          refine setIntegral_mono_on hint_lhs hint_rhs (measurableSet_dyadicInt _ _) fun t ht => ?_
          rw [norm_mul, norm_mul, norm_star, Complex.norm_exp_ofReal_mul_I, one_mul, mul_comm]
          exact mul_le_mul_of_nonneg_right (hdiff_le t ht) (norm_nonneg _)
      _ = ((16 * (2 * π * phiDecayConst 4 + phiDerivDecayConst 4)) *
            (2 : ℝ) ^ (q.1 - Q.k) * (2 : ℝ) ^ (-(Q.k : ℝ) / 2) * Q.weight 4 cq) *
            ∫ t in dyadicInt q.1 q.2, ‖bq q t‖ := integral_const_mul _ _
      _ ≤ ((16 * (2 * π * phiDecayConst 4 + phiDerivDecayConst 4)) *
            (2 : ℝ) ^ (q.1 - Q.k) * (2 : ℝ) ^ (-(Q.k : ℝ) / 2) * Q.weight 4 cq) *
            (16 * lam * (2 : ℝ) ^ q.1) := by
          have hw0 : 0 < Q.weight 4 cq := by rw [Tile.weight_eq]; exact bumpWeight_pos _ _ _ _
          have hpd := phiDecayConst_pos 4
          have hpdd := phiDerivDecayConst_pos 4
          exact mul_le_mul_of_nonneg_left (hbq_L1 q hq) (by positivity)
      _ ≤ bmoSmallConst * lam * (2 : ℝ) ^ (-(Q.k : ℝ) / 2) *
            (2 : ℝ) ^ (q.1 - Q.k) * (2 : ℝ) ^ q.1 * Q.weight 4 cq := by
          rw [bmoSmallConst]
          have hw0 : 0 < Q.weight 4 cq := by rw [Tile.weight_eq]; exact bumpWeight_pos _ _ _ _
          have hpd := phiDecayConst_pos 4
          have hpdd := phiDerivDecayConst_pos 4
          have hnn : 0 ≤ (16 * (2 * π * phiDecayConst 4 + phiDerivDecayConst 4)) * lam *
              (2 : ℝ) ^ (-(Q.k : ℝ) / 2) * (2 : ℝ) ^ (q.1 - Q.k) *
                (2 : ℝ) ^ q.1 * Q.weight 4 cq := by
            positivity
          nlinarith
  have hsmall_sum : ∑ Q ∈ T, (∑ q ∈ Jset.filter (fun q => q.1 ≤ Q.k), ‖tileCoeff (bq q) Q‖) ^ 2 ≤
      3072 * bmoSmallConst ^ 2 * lam ^ 2 * (2 : ℝ) ^ kTop := by
    have hbs : 0 ≤ bmoSmallConst := by
      rw [bmoSmallConst]; positivity [phiDecayConst_pos 4, phiDerivDecayConst_pos 4]
    refine (bmo_small_sum_le hT.1 hJ_disj hJ_sum_len (by positivity : 0 ≤ bmoSmallConst * lam)
      (fun _ _ => norm_nonneg _) (fun Q hQT q hq hqle => ?_)).trans_eq (by ring)
    exact (hsmall_single Q hQT q hq hqle).trans_eq (by ring)
  -- Sub-bound 3b: large cubes `Q.k < q.1` via exterior decay + endpoint separation + Schur CS.
  let leftEnd : (ℤ × ℤ) → ℝ := fun q => (q.2 : ℝ) * (2 : ℝ) ^ q.1
  let rightEnd : (ℤ × ℤ) → ℝ := fun q => ((q.2 + 1 : ℤ) : ℝ) * (2 : ℝ) ^ q.1
  have hlarge_single : ∀ Q ∈ T, ∀ q ∈ Jset, Q.k < q.1 →
      ‖tileCoeff (bq q) Q‖ ≤
        bmoLargeConst * lam * (2 : ℝ) ^ ((Q.k : ℝ) / 2) *
          (Q.weight 3 (leftEnd q) + Q.weight 3 (rightEnd q)) := by
    intro Q hQT q hq hlt
    have hdisj_Qq : Disjoint Q.spatialInt (dyadicInt q.1 q.2) := hJ_disj_large Q hQT q hq hlt
    obtain ⟨yQ, hyQ_in, hyQ_not⟩ := Set.not_subset.mp (hS Q (hTS hQT))
    let r₀ : ℝ := max (min |Q.spatialCenter - leftEnd q| |Q.spatialCenter - rightEnd q|)
      ((2 : ℝ) ^ Q.k / 2)
    have hr₀_ge : (2 : ℝ) ^ Q.k / 2 ≤ r₀ := le_max_right _ _
    have hyQ_c : |yQ - Q.spatialCenter| ≤ 2 * r₀ := by
      have h1 : |yQ - Q.spatialCenter| ≤ (2 : ℝ) ^ Q.k / 2 := by
        rw [Tile.spatialCenter_eq]
        rw [Tile.spatialInt_eq] at hyQ_in
        exact abs_sub_dyadicCenter_le hyQ_in
      have h2 := two_zpow_pos Q.k
      linarith
    have hdist_q : ∀ t ∈ dyadicInt q.1 q.2, r₀ ≤ |t - Q.spatialCenter| := fun t ht => by
      have ht_not : t ∉ Q.spatialInt := Set.disjoint_right.mp hdisj_Qq ht
      have hhalf : (2 : ℝ) ^ Q.k / 2 ≤ |t - Q.spatialCenter| := by
        rw [Tile.spatialInt_eq, dyadicInt_def, Set.mem_Ico, not_and_or, not_le, not_lt] at ht_not
        rw [Tile.spatialCenter_eq, dyadicCenter_def]
        have hpos := two_zpow_pos Q.k
        rcases ht_not with h1 | h2
        · rw [abs_of_neg (by linarith)]; linarith
        · rw [abs_of_nonneg (by linarith)]; linarith
      have hcQ_not : Q.spatialCenter ∉ dyadicInt q.1 q.2 :=
        Set.disjoint_left.mp hdisj_Qq (by
          rw [Tile.spatialCenter_eq, Tile.spatialInt_eq]; exact dyadicCenter_mem_dyadicInt _ _)
      have hend : min |Q.spatialCenter - leftEnd q| |Q.spatialCenter - rightEnd q| ≤
          |t - Q.spatialCenter| := by
        rw [dyadicInt_def, Set.mem_Ico] at ht
        rw [dyadicInt_def, Set.mem_Ico, not_and_or, not_le, not_lt] at hcQ_not
        simp only [leftEnd, rightEnd]
        push_cast at ht hcQ_not ⊢
        rcases hcQ_not with h1 | h2
        · refine (min_le_left _ _).trans ?_
          rw [abs_of_neg (by linarith), abs_of_nonneg (by linarith)]; linarith
        · refine (min_le_right _ _).trans ?_
          rw [abs_of_nonneg (by linarith), abs_of_neg (by linarith)]; linarith
      exact max_le hend hhalf
    have hF_out := integral_indicator_bumpWeight_outside_le hF hlam hyQ_not hr₀_ge hyQ_c
      (measurableSet_dyadicInt q.1 q.2) hdist_q
    have h1_out := integral_bumpWeight_outside_le hr₀_ge
      (measurableSet_dyadicInt q.1 q.2) hdist_q
    have hw3_bound : (1 + r₀ / (2 : ℝ) ^ Q.k) ^ (-(3 : ℝ)) ≤
        Q.weight 3 (leftEnd q) + Q.weight 3 (rightEnd q) := by
      have hmin_le : min |Q.spatialCenter - leftEnd q| |Q.spatialCenter - rightEnd q| ≤ r₀ :=
        le_max_left _ _
      have h2k_pos := two_zpow_pos Q.k
      have hbase_le : min (1 + |leftEnd q - Q.spatialCenter| / (2 : ℝ) ^ Q.k)
          (1 + |rightEnd q - Q.spatialCenter| / (2 : ℝ) ^ Q.k) ≤ 1 + r₀ / (2 : ℝ) ^ Q.k := by
        rw [abs_sub_comm (leftEnd q), abs_sub_comm (rightEnd q)]
        rcases le_total |Q.spatialCenter - leftEnd q| |Q.spatialCenter - rightEnd q| with h | h
        · rw [min_eq_left h] at hmin_le
          exact (min_le_left _ _).trans (by gcongr)
        · rw [min_eq_right h] at hmin_le
          exact (min_le_right _ _).trans (by gcongr)
      rw [Tile.weight_eq, Tile.weight_eq, bumpWeight_def, bumpWeight_def,
        show (-(3 : ℕ) : ℝ) = -(3 : ℝ) by norm_num]
      rcases le_total (1 + |leftEnd q - Q.spatialCenter| / (2 : ℝ) ^ Q.k)
          (1 + |rightEnd q - Q.spatialCenter| / (2 : ℝ) ^ Q.k) with h | h
      · rw [min_eq_left h] at hbase_le
        have h1 : (1 + r₀ / (2 : ℝ) ^ Q.k) ^ (-(3 : ℝ)) ≤
            (1 + |leftEnd q - Q.spatialCenter| / (2 : ℝ) ^ Q.k) ^ (-(3 : ℝ)) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) hbase_le (by norm_num)
        have h2 : 0 ≤ (1 + |rightEnd q - Q.spatialCenter| / (2 : ℝ) ^ Q.k) ^ (-(3 : ℝ)) := by
          positivity
        linarith
      · rw [min_eq_right h] at hbase_le
        have h1 : (1 + r₀ / (2 : ℝ) ^ Q.k) ^ (-(3 : ℝ)) ≤
            (1 + |rightEnd q - Q.spatialCenter| / (2 : ℝ) ^ Q.k) ^ (-(3 : ℝ)) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) hbase_le (by norm_num)
        have h2 : 0 ≤ (1 + |leftEnd q - Q.spatialCenter| / (2 : ℝ) ^ Q.k) ^ (-(3 : ℝ)) := by
          positivity
        linarith
    rw [tileCoeff_def]
    have hsupp : ∫ t, bq q t * star (wavePacket Q t) =
        ∫ t in dyadicInt q.1 q.2, bq q t * star (wavePacket Q t) := by
      rw [← integral_indicator (measurableSet_dyadicInt _ _)]
      refine integral_congr_ae (.of_forall fun t => ?_)
      by_cases ht : t ∈ dyadicInt q.1 q.2 <;> simp [bq, ht]
    rw [hsupp]
    refine (norm_integral_le_integral_norm _).trans ?_
    have hint_lhs : IntegrableOn (fun t => ‖bq q t * star (wavePacket Q t)‖)
        (dyadicInt q.1 q.2) volume := by
      refine ((integrable_wavePacket Q).norm.const_mul (1 + 8 * lam)).integrableOn.mono'
        ((hbq_m q).aestronglyMeasurable.mul
          (continuous_wavePacket Q).aestronglyMeasurable.star).norm (.of_forall fun t => ?_)
      rw [norm_norm, norm_mul, norm_star]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      by_cases ht : t ∈ dyadicInt q.1 q.2
      · simp only [bq, Set.indicator_of_mem ht]
        refine (norm_sub_le _ _).trans ?_
        rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
        linarith [hf1_b t, havg_le q hq]
      · simp only [bq, Set.indicator_of_notMem ht, norm_zero]; positivity
    have hint_F : IntegrableOn (fun t => F.indicator (1 : ℝ → ℝ) t *
        bumpWeight 4 Q.k Q.spatialCenter t) (dyadicInt q.1 q.2) volume :=
      (integrable_bumpWeight (N := 4) (by omega) Q.k Q.spatialCenter).integrableOn.mono'
        ((measurable_const.indicator hF).mul
          (continuous_bumpWeight 4 Q.k Q.spatialCenter).measurable).aestronglyMeasurable
        (.of_forall fun t => by
          rw [Real.norm_eq_abs, abs_mul, abs_of_pos (bumpWeight_pos _ _ _ _)]
          have h1 : |F.indicator (1 : ℝ → ℝ) t| ≤ 1 := by by_cases ht : t ∈ F <;> simp [ht]
          nlinarith [bumpWeight_pos 4 Q.k Q.spatialCenter t])
    have hint_w : IntegrableOn (fun t => bumpWeight 4 Q.k Q.spatialCenter t)
        (dyadicInt q.1 q.2) volume :=
      (integrable_bumpWeight (N := 4) (by omega) Q.k Q.spatialCenter).integrableOn
    have hpt : ∀ t ∈ dyadicInt q.1 q.2, ‖bq q t * star (wavePacket Q t)‖ ≤
        (phiDecayConst 4 * (2 : ℝ) ^ (-(Q.k : ℝ) / 2)) *
          (F.indicator (1 : ℝ → ℝ) t * bumpWeight 4 Q.k Q.spatialCenter t +
            (8 * lam) * bumpWeight 4 Q.k Q.spatialCenter t) := fun t ht => by
      rw [norm_mul, norm_star]
      have hbq_t : ‖bq q t‖ ≤ F.indicator (1 : ℝ → ℝ) t + 8 * lam := by
        simp only [bq, Set.indicator_of_mem ht]
        refine (norm_sub_le _ _).trans ?_
        rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
        have hf1_t : ‖f₁ t‖ ≤ F.indicator (1 : ℝ → ℝ) t := by
          have ht3 : t ∈ threeDyadic kTop nTop := hJ_union ▸ Set.mem_biUnion hq ht
          simp only [f₁, Set.indicator_of_mem ht3]; exact hf_le t
        linarith [havg_le q hq]
      have hw := norm_wavePacket_le 4 Q t
      rw [Tile.weight_eq] at hw
      calc ‖bq q t‖ * ‖wavePacket Q t‖
          ≤ (F.indicator (1 : ℝ → ℝ) t + 8 * lam) *
              (phiDecayConst 4 * (2 : ℝ) ^ (-(Q.k : ℝ) / 2) *
                bumpWeight 4 Q.k Q.spatialCenter t) :=
            mul_le_mul hbq_t hw (norm_nonneg _)
              (add_nonneg (Set.indicator_nonneg (fun _ _ => by norm_num) t) (by positivity))
        _ = _ := by ring
    have hrp : (2 : ℝ) ^ (-(Q.k : ℝ) / 2) * (2 : ℝ) ^ Q.k = (2 : ℝ) ^ ((Q.k : ℝ) / 2) := by
      rw [← Real.rpow_intCast (2 : ℝ) Q.k, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      congr 1; ring
    calc ∫ t in dyadicInt q.1 q.2, ‖bq q t * star (wavePacket Q t)‖
        ≤ (phiDecayConst 4 * (2 : ℝ) ^ (-(Q.k : ℝ) / 2)) *
            ((∫ t in dyadicInt q.1 q.2, F.indicator (1 : ℝ → ℝ) t *
                bumpWeight 4 Q.k Q.spatialCenter t) +
              (8 * lam) * ∫ t in dyadicInt q.1 q.2, bumpWeight 4 Q.k Q.spatialCenter t) := by
          rw [← integral_const_mul, ← integral_add hint_F (hint_w.const_mul (8 * lam)),
            ← integral_const_mul]
          exact setIntegral_mono_on hint_lhs
            ((hint_F.add (hint_w.const_mul (8 * lam))).const_mul _)
            (measurableSet_dyadicInt _ _) hpt
      _ ≤ (phiDecayConst 4 * (2 : ℝ) ^ (-(Q.k : ℝ) / 2)) *
            (1296 * lam * (2 : ℝ) ^ Q.k * (1 + r₀ / (2 : ℝ) ^ Q.k) ^ (-(3 : ℝ)) +
              (8 * lam) * (1296 * (2 : ℝ) ^ Q.k * (1 + r₀ / (2 : ℝ) ^ Q.k) ^ (-(3 : ℝ)))) :=
          mul_le_mul_of_nonneg_left (add_le_add hF_out
            (mul_le_mul_of_nonneg_left h1_out (by positivity)))
            (by positivity [phiDecayConst_pos 4])
      _ = bmoLargeConst * lam * ((2 : ℝ) ^ (-(Q.k : ℝ) / 2) * (2 : ℝ) ^ Q.k) *
            (1 + r₀ / (2 : ℝ) ^ Q.k) ^ (-(3 : ℝ)) := by rw [bmoLargeConst]; ring
      _ ≤ bmoLargeConst * lam * (2 : ℝ) ^ ((Q.k : ℝ) / 2) *
            (Q.weight 3 (leftEnd q) + Q.weight 3 (rightEnd q)) := by
          rw [hrp]
          have hbl : 0 < bmoLargeConst := by rw [bmoLargeConst]; positivity [phiDecayConst_pos 4]
          exact mul_le_mul_of_nonneg_left hw3_bound (by positivity)
  have hlarge_sum : ∑ Q ∈ T, (∑ q ∈ Jset.filter (fun q => Q.k < q.1), ‖tileCoeff (bq q) Q‖) ^ 2 ≤
      1536 * bmoLargeConst ^ 2 * lam ^ 2 * (2 : ℝ) ^ kTop := by
    have hbl : 0 ≤ bmoLargeConst := by rw [bmoLargeConst]; positivity [phiDecayConst_pos 4]
    refine (bmo_large_sum_le hT.1 hJ_disj hJ_sum_len (by positivity : 0 ≤ bmoLargeConst * lam)
      (fun _ _ => norm_nonneg _) (fun Q hQT q hq hlt => ?_)).trans_eq (by ring)
    exact (hlarge_single Q hQT q hq hlt).trans_eq (by ring)
  -- Combine small + large for `b₁`.
  have hb1_bound : ∑ Q ∈ T, ‖tileCoeff b₁ Q‖ ^ 2 ≤
      2 * (3072 * bmoSmallConst ^ 2 + 1536 * bmoLargeConst ^ 2) * lam ^ 2 * (2 : ℝ) ^ kTop := by
    have hsplit_b : ∑ Q ∈ T, ‖tileCoeff b₁ Q‖ ^ 2 ≤
        2 * (∑ Q ∈ T, (∑ q ∈ Jset.filter (fun q => q.1 ≤ Q.k), ‖tileCoeff (bq q) Q‖) ^ 2) +
        2 * (∑ Q ∈ T, (∑ q ∈ Jset.filter (fun q => Q.k < q.1), ‖tileCoeff (bq q) Q‖) ^ 2) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun Q _ => ?_
      have hnorm : ‖tileCoeff b₁ Q‖ ≤
          (∑ q ∈ Jset.filter (fun q => q.1 ≤ Q.k), ‖tileCoeff (bq q) Q‖) +
          (∑ q ∈ Jset.filter (fun q => Q.k < q.1), ‖tileCoeff (bq q) Q‖) := by
        rw [hbq_tileCoeff Q]
        refine (norm_sum_le _ _).trans_eq ?_
        have hnot : Jset.filter (fun q => ¬ (q.1 ≤ Q.k)) = Jset.filter (fun q => Q.k < q.1) := by
          ext q; simp only [Finset.mem_filter]
          constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by omega⟩
        rw [← hnot, Finset.sum_filter_add_sum_filter_not]
      have hsq := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
      nlinarith [sq_nonneg ((∑ q ∈ Jset.filter (fun q => q.1 ≤ Q.k), ‖tileCoeff (bq q) Q‖) -
        (∑ q ∈ Jset.filter (fun q => Q.k < q.1), ‖tileCoeff (bq q) Q‖))]
    linarith
  have hbmo_sq : bmoEnergyConst ^ 2 =
      3 * (64 * lInfEnergyConst ^ 2 + 2 * (3072 * bmoSmallConst ^ 2 +
        1536 * bmoLargeConst ^ 2) + 2 * (1296 * phiDecayConst 4) ^ 2) := by
    rw [bmoEnergyConst, Real.sq_sqrt (by positivity [lInfEnergyConst_pos])]
  calc ∑ Q ∈ T, ‖tileCoeff f Q‖ ^ 2
      ≤ 3 * (64 * lInfEnergyConst ^ 2 * lam ^ 2 * (2 : ℝ) ^ kTop) +
        3 * (2 * (3072 * bmoSmallConst ^ 2 + 1536 * bmoLargeConst ^ 2) * lam ^ 2 * (2 : ℝ) ^ kTop) +
        3 * (2 * (1296 * phiDecayConst 4) ^ 2 * lam ^ 2 * (2 : ℝ) ^ kTop) := by linarith
    _ = (bmoEnergyConst * lam) ^ 2 * (2 : ℝ) ^ kTop := by
        rw [mul_pow bmoEnergyConst lam, hbmo_sq]; ring


end CarlesonHunt

end
