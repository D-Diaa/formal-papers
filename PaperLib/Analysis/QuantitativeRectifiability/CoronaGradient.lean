module

public import PaperLib.Analysis.QuantitativeRectifiability.DorronsoroPacking
public import PaperLib.Analysis.QuantitativeRectifiability.LipschitzGraph
public import PaperLib.Analysis.QuantitativeRectifiability.RieszT1

import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Corona Good Approximants, Gradient Consistency, and Collapsed Slab Bounds

This module provides the analytic first-order and collapsed-cube foundations for the Lipschitz
corona decomposition:

1. **Good affine approximants and gradient-average consistency**: `MeasureTheory.badApprox`,
   chosen affine approximants `MeasureTheory.chosenAffineLin` and `MeasureTheory.chosenAffineConst`,
   1D-FTC + Fubini consistency (`MeasureTheory.norm_avgGradVec_sub_chosenAffineLin_le`),
   and the Pythagorean variance inequality `MeasureTheory.sum_gradVariance_add_frobDistSq_le`.
2. **Collapsed cubes and ADR slab covering**: `MeasureTheory.isCollapsed`, linear-in-$\delta$
   Hausdorff measure bound on collapsed cubes
   (`MeasureTheory.hausdorffMeasure_inter_image_le_of_isCollapsed`), alive cubes and points
   (`MeasureTheory.isAlive`, `MeasureTheory.alivePoints`), and the maximal collapsed union bound
   (`MeasureTheory.hausdorffMeasure_inter_image_diff_alivePoints_le`).
-/

@[expose] public section

open Set Filter Metric MeasureTheory Measure TopologicalSpace
open scoped BigOperators ENNReal NNReal Topology RealInnerProductSpace

namespace MeasureTheory

/-- `DyadicCube n` is countable since it embeds into $\mathbb{Z} \times (\mathrm{Fin}\,n \to
\mathbb{Z})$. -/
instance instCountableDyadicCube (n : ℕ) : Countable (DyadicCube n) :=
  Function.Injective.countable (f := fun Q : DyadicCube n ↦ (Q.level, Q.coord)) fun Q₁ Q₂ h ↦ by
    cases Q₁; cases Q₂; simp only [Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩; rfl

/-! ### Section 1: Good affine approximants and gradient-average consistency -/

section GoodApproxAndGrad

variable {n : ℕ}

/-- A dyadic cube $Q$ has bad affine approximation for $g$ at threshold $\varepsilon$ if
$\mathrm{affineApproxErr}\,g\,Q \ge \varepsilon$. -/
def badApprox (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1))) (ε : ℝ)
    (Q : DyadicCube n) : Prop :=
  ε ≤ affineApproxErr g Q

/-- Definitional characterization of `MeasureTheory.badApprox`. -/
@[simp] theorem badApprox_iff
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1))} {ε : ℝ} {Q : DyadicCube n} :
    badApprox g ε Q ↔ ε ≤ affineApproxErr g Q := Iff.rfl

/-- Existence of a chosen affine approximant `(A, b)` attaining error `≤ ε * Q.side` on `Q.dilate 3`
whenever `Q` is good and `g` is continuous on `Q.dilate 3`. -/
theorem exists_chosenAffine
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1))) (ε : ℝ) (Q : DyadicCube n) :
    ∃ p : (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1))) ×
        EuclideanSpace ℝ (Fin (n + 1)),
      (¬ badApprox g ε Q → ContinuousOn g (Q.dilate 3) →
        ∀ u ∈ Q.dilate 3, ‖g u - (p.1 u + p.2)‖ ≤ ε * Q.side) := by
  by_cases h : ¬ badApprox g ε Q ∧ ContinuousOn g (Q.dilate 3)
  · obtain ⟨A, b, hAb⟩ := exists_affine_of_affineApproxErr_lt h.2 (lt_of_not_ge h.1)
    exact ⟨(A, b), fun _ _ ↦ hAb⟩
  · exact ⟨(0, 0), fun h1 h2 ↦ (h ⟨h1, h2⟩).elim⟩

/-- Chosen linear part $T_Q$ of an $\varepsilon$-approximating affine map on `Q.dilate 3`. -/
noncomputable def chosenAffineLin
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1))) (ε : ℝ)
    (Q : DyadicCube n) : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) :=
  (exists_chosenAffine g ε Q).choose.1

/-- Chosen constant part $b_Q$ of an $\varepsilon$-approximating affine map on `Q.dilate 3`. -/
noncomputable def chosenAffineConst
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1))) (ε : ℝ)
    (Q : DyadicCube n) : EuclideanSpace ℝ (Fin (n + 1)) :=
  (exists_chosenAffine g ε Q).choose.2

/-- Uniform $\varepsilon \ell(Q)$ approximation error of `(chosenAffineLin, chosenAffineConst)`
on `Q.dilate 3` for every good cube `¬ badApprox g ε Q`. -/
theorem norm_sub_chosenAffine_le {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1))}
    {ε : ℝ} {Q : DyadicCube n} (hgood : ¬ badApprox g ε Q) (hcont : ContinuousOn g (Q.dilate 3))
    {u : EuclideanSpace ℝ (Fin n)} (hu : u ∈ Q.dilate 3) :
    ‖g u - (chosenAffineLin g ε Q u + chosenAffineConst g ε Q)‖ ≤ ε * Q.side :=
  (exists_chosenAffine g ε Q).choose_spec hgood hcont u hu

/-- Operator-norm bound `‖chosenAffineLin g ε Q‖ ≤ L + 4 * ε` on any good cube for an
$L$-Lipschitz map $g$. -/
theorem opNorm_chosenAffineLin_le {L : ℝ≥0}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1))} (hg : LipschitzWith L g)
    {ε : ℝ} (hε : 0 ≤ ε) {Q : DyadicCube n} (hgood : ¬ badApprox g ε Q) :
    ‖chosenAffineLin g ε Q‖ ≤ (L : ℝ) + 4 * ε := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  by_cases hv : v = 0
  · simp [hv]
  · have hvn : 0 < ‖v‖ := norm_pos_iff.mpr hv
    let s := Q.side
    have hs : 0 < s := Q.side_pos
    let w : EuclideanSpace ℝ (Fin n) := (s / (2 * ‖v‖)) • v
    have hw_norm : ‖w‖ = s / 2 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
      field_simp [hvn.ne']
    have hu_mem : Q.center + w ∈ Q.dilate 3 := by
      rw [DyadicCube.mem_dilate_iff]
      intro i
      have hwi : |w i| ≤ s / 2 := by simpa [hw_norm] using PiLp.norm_apply_le w i
      have hrew : (Q.center + w) i - Q.center i = w i := by simp [PiLp.add_apply]
      rw [hrew]; linarith
    have hcen_mem : Q.center ∈ Q.dilate 3 :=
      Q.dilate_mono (by norm_num) (Q.toSet_subset_dilate_one Q.center_mem_toSet)
    let T := chosenAffineLin g ε Q
    let b := chosenAffineConst g ε Q
    have h1 := norm_sub_chosenAffine_le hgood hg.continuous.continuousOn hu_mem
    have h2 := norm_sub_chosenAffine_le hgood hg.continuous.continuousOn hcen_mem
    have hlip : ‖g (Q.center + w) - g Q.center‖ ≤ (L : ℝ) * (s / 2) := by
      have hd := hg.dist_le_mul (Q.center + w) Q.center
      simpa [dist_eq_norm, add_sub_cancel_left, hw_norm] using hd
    have hTw_eq : T w = (T (Q.center + w) + b - g (Q.center + w)) +
        (g (Q.center + w) - g Q.center) + (g Q.center - (T Q.center + b)) := by
      rw [map_add]; abel
    have hTw_le : ‖T w‖ ≤ ((L : ℝ) / 2 + 2 * ε) * s := by
      rw [hTw_eq]
      calc ‖(T (Q.center + w) + b - g (Q.center + w)) + (g (Q.center + w) - g Q.center) +
              (g Q.center - (T Q.center + b))‖
          ≤ ‖T (Q.center + w) + b - g (Q.center + w)‖ + ‖g (Q.center + w) - g Q.center‖ +
              ‖g Q.center - (T Q.center + b)‖ :=
            (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
        _ ≤ ε * s + (L : ℝ) * (s / 2) + ε * s := by
            rw [norm_sub_rev (T (Q.center + w) + b)]; linarith
        _ = ((L : ℝ) / 2 + 2 * ε) * s := by ring
    have hTw_eq2 : ‖T w‖ = (s / (2 * ‖v‖)) * ‖T v‖ := by
      rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
    rw [hTw_eq2] at hTw_le
    have hmul := mul_le_mul_of_nonneg_left hTw_le (show 0 ≤ 2 * ‖v‖ / s by positivity)
    have hL : 2 * ‖v‖ / s * (s / (2 * ‖v‖) * ‖T v‖) = ‖T v‖ := by
      field_simp [hs.ne', hvn.ne']
    have hR : 2 * ‖v‖ / s * (((L : ℝ) / 2 + 2 * ε) * s) = ((L : ℝ) + 4 * ε) * ‖v‖ := by
      field_simp [hs.ne']; ring
    linarith

/-- Mean partial derivative vector of $g$ in direction $e_i$ over a dyadic cube $Q$. -/
noncomputable def avgGradVec (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1)))
    (Q : DyadicCube n) (i : Fin n) : EuclideanSpace ℝ (Fin (n + 1)) :=
  (Q.side ^ n)⁻¹ • ∫ u in Q.toSet, fderiv ℝ g u (EuclideanSpace.single i 1)

/-- Squared Frobenius distance between two $n$-tuples of column vectors in $\mathbb{R}^{n+1}$. -/
noncomputable def frobDistSq (v w : Fin n → EuclideanSpace ℝ (Fin (n + 1))) : ℝ :=
  ∑ i : Fin n, ‖v i - w i‖ ^ 2

/-- Definitional formula for `MeasureTheory.frobDistSq`. -/
theorem frobDistSq_def (v w : Fin n → EuclideanSpace ℝ (Fin (n + 1))) :
    frobDistSq v w = ∑ i : Fin n, ‖v i - w i‖ ^ 2 := rfl

/-- Local $L^2$ gradient variance of $g$ on a dyadic cube $Q$. -/
noncomputable def gradVariance (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1)))
    (Q : DyadicCube n) : ℝ :=
  ∑ i : Fin n, ∫ u in Q.toSet, ‖fderiv ℝ g u (EuclideanSpace.single i 1) - avgGradVec g Q i‖ ^ 2

private lemma integrableOn_fderiv_single {L : ℝ≥0}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1))} (hg : LipschitzWith L g)
    (Q : DyadicCube n) (i : Fin n) :
    IntegrableOn (fun u ↦ fderiv ℝ g u (EuclideanSpace.single i 1)) Q.toSet := by
  have hmeas : AEStronglyMeasurable (fun u ↦ fderiv ℝ g u (EuclideanSpace.single i 1))
      (volume.restrict Q.toSet) :=
    (measurable_fderiv_apply_const ℝ g (EuclideanSpace.single i 1)).aestronglyMeasurable
  have hfin : volume Q.toSet < ⊤ := by rw [Q.volume_toSet]; exact ENNReal.ofReal_lt_top
  refine Integrable.mono' (integrableOn_const (C := (L : ℝ)) hfin.ne) hmeas (ae_of_all _ fun u ↦ ?_)
  have h1 := (fderiv ℝ g u).le_opNorm (EuclideanSpace.single i (1 : ℝ))
  have h2 : ‖EuclideanSpace.single i (1 : ℝ)‖ = 1 := EuclideanSpace.orthonormal_single.1 i
  have h3 : ‖fderiv ℝ g u‖ ≤ (L : ℝ) := norm_fderiv_le_of_lipschitz ℝ hg
  simpa [h2] using h1.trans (by simpa [h2] using h3)

private lemma integrableOn_fderiv_sq_diff {L : ℝ≥0}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1))} (hg : LipschitzWith L g)
    (Q : DyadicCube n) (i : Fin n) (c : EuclideanSpace ℝ (Fin (n + 1))) :
    IntegrableOn (fun u ↦ ‖fderiv ℝ g u (EuclideanSpace.single i 1) - c‖ ^ 2) Q.toSet := by
  have hm0 : Measurable (fun u ↦ fderiv ℝ g u (EuclideanSpace.single i 1)) :=
    measurable_fderiv_apply_const ℝ g (EuclideanSpace.single i 1)
  have hm1 : Measurable (fun u ↦ ‖fderiv ℝ g u (EuclideanSpace.single i 1) - c‖) :=
    (hm0.sub measurable_const).norm
  have hmeas : AEStronglyMeasurable
      (fun u ↦ ‖fderiv ℝ g u (EuclideanSpace.single i 1) - c‖ ^ 2) (volume.restrict Q.toSet) :=
    (hm1.pow_const 2).aestronglyMeasurable
  have hfin : volume Q.toSet < ⊤ := by rw [Q.volume_toSet]; exact ENNReal.ofReal_lt_top
  refine Integrable.mono' (integrableOn_const (C := ((L : ℝ) + ‖c‖) ^ 2) hfin.ne) hmeas
    (ae_of_all _ fun u ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  have h1 : ‖fderiv ℝ g u (EuclideanSpace.single i 1)‖ ≤ (L : ℝ) := by
    have h2 := (fderiv ℝ g u).le_opNorm (EuclideanSpace.single i (1 : ℝ))
    have h3 : ‖EuclideanSpace.single i (1 : ℝ)‖ = 1 := EuclideanSpace.orthonormal_single.1 i
    have h4 : ‖fderiv ℝ g u‖ ≤ (L : ℝ) := norm_fderiv_le_of_lipschitz ℝ hg
    simpa [h3] using h2.trans (by simpa [h3] using h4)
  exact pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans (add_le_add h1 le_rfl)) 2

private lemma integral_sq_sub_fderiv_eq {L : ℝ≥0}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1))} (hg : LipschitzWith L g)
    (S : DyadicCube n) (i : Fin n) (c : EuclideanSpace ℝ (Fin (n + 1))) :
    ∫ u in S.toSet, ‖fderiv ℝ g u (EuclideanSpace.single i 1) - c‖ ^ 2 =
      (∫ u in S.toSet, ‖fderiv ℝ g u (EuclideanSpace.single i 1) - avgGradVec g S i‖ ^ 2) +
        S.side ^ n * ‖avgGradVec g S i - c‖ ^ 2 := by
  let f := fun u ↦ fderiv ℝ g u (EuclideanSpace.single i 1)
  let mS := avgGradVec g S i
  have hvolS : volume.real S.toSet = S.side ^ n := by
    rw [Measure.real, S.volume_toSet, ENNReal.toReal_ofReal (pow_nonneg S.side_nonneg n)]
  have hfinS : volume S.toSet < ⊤ := by rw [S.volume_toSet]; exact ENNReal.ofReal_lt_top
  have hf_int : IntegrableOn f S.toSet := integrableOn_fderiv_single hg S i
  have hmS_int : IntegrableOn (fun _ ↦ mS) S.toSet := integrableOn_const hfinS.ne
  have hmean : ∫ u in S.toSet, (f u - mS) = 0 := by
    rw [integral_sub hf_int hmS_int, setIntegral_const, hvolS,
      show mS = (S.side ^ n)⁻¹ • ∫ u in S.toSet, f u from rfl, smul_smul,
      mul_inv_cancel₀ (pow_pos S.side_pos n).ne', one_smul, sub_self]
  have hcross : ∫ u in S.toSet, ⟪f u - mS, mS - c⟫ = 0 := by
    have hclm := (innerSL ℝ (mS - c)).integral_comp_comm (hf_int.sub hmS_int)
    change ∫ x in S.toSet, ⟪mS - c, f x - mS⟫ = ⟪mS - c, ∫ x in S.toSet, (f x - mS)⟫ at hclm
    rw [hmean, inner_zero_right] at hclm
    exact (setIntegral_congr_fun S.measurableSet_toSet fun u _ ↦
      real_inner_comm (mS - c) (f u - mS)).trans hclm
  have hsq : ∀ u, ‖f u - c‖ ^ 2 =
      (‖f u - mS‖ ^ 2 + 2 * ⟪f u - mS, mS - c⟫) + ‖mS - c‖ ^ 2 := fun u ↦ by
    have hadd := norm_add_sq_real (f u - mS) (mS - c)
    rw [sub_add_sub_cancel] at hadd; linarith
  have hint1 : IntegrableOn (fun u ↦ ‖f u - mS‖ ^ 2) S.toSet :=
    integrableOn_fderiv_sq_diff hg S i mS
  have hint2 : IntegrableOn (fun u ↦ 2 * ⟪f u - mS, mS - c⟫) S.toSet := by
    have h := ((innerSL ℝ (mS - c)).integrable_comp (hf_int.sub hmS_int)).const_mul 2
    exact h.congr (ae_of_all _ fun u ↦ by
      simp only [Pi.sub_apply, innerSL_apply_apply, real_inner_comm])
  have hint3 : IntegrableOn (fun _ ↦ ‖mS - c‖ ^ 2) S.toSet := integrableOn_const hfinS.ne
  have h12 : IntegrableOn (fun u ↦ ‖f u - mS‖ ^ 2 + 2 * ⟪f u - mS, mS - c⟫) S.toSet :=
    hint1.add hint2
  calc ∫ u in S.toSet, ‖f u - c‖ ^ 2
      = ∫ u in S.toSet, ((‖f u - mS‖ ^ 2 + 2 * ⟪f u - mS, mS - c⟫) + ‖mS - c‖ ^ 2) :=
        setIntegral_congr_fun S.measurableSet_toSet fun u _ ↦ hsq u
    _ = (∫ u in S.toSet, (‖f u - mS‖ ^ 2 + 2 * ⟪f u - mS, mS - c⟫)) +
          (∫ _ in S.toSet, ‖mS - c‖ ^ 2) := integral_add h12 hint3
    _ = (∫ u in S.toSet, ‖f u - mS‖ ^ 2) + (∫ u in S.toSet, 2 * ⟪f u - mS, mS - c⟫) +
          (∫ _ in S.toSet, ‖mS - c‖ ^ 2) := by rw [integral_add hint1 hint2]
    _ = (∫ u in S.toSet, ‖f u - mS‖ ^ 2) + S.side ^ n * ‖mS - c‖ ^ 2 := by
        rw [integral_const_mul, hcross, mul_zero, add_zero, setIntegral_const, smul_eq_mul, hvolS]

/-- Nonnegativity of `MeasureTheory.gradVariance`. -/
theorem gradVariance_nonneg
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1))) (Q : DyadicCube n) :
    0 ≤ gradVariance g Q :=
  Finset.sum_nonneg fun _ _ ↦ setIntegral_nonneg Q.measurableSet_toSet fun _ _ ↦ sq_nonneg _

/-- Upper bound `gradVariance g Q ≤ n * L^2 * Q.side^n` for an $L$-Lipschitz map $g$. -/
theorem gradVariance_le {L : ℝ≥0}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1))} (hg : LipschitzWith L g)
    (Q : DyadicCube n) : gradVariance g Q ≤ (n : ℝ) * (L : ℝ) ^ 2 * Q.side ^ n := by
  have hvol : volume.real Q.toSet = Q.side ^ n := by
    rw [Measure.real, Q.volume_toSet, ENNReal.toReal_ofReal (pow_nonneg Q.side_nonneg n)]
  have hfin : volume Q.toSet < ⊤ := by rw [Q.volume_toSet]; exact ENNReal.ofReal_lt_top
  have hterm : ∀ i : Fin n,
      ∫ u in Q.toSet, ‖fderiv ℝ g u (EuclideanSpace.single i 1) - avgGradVec g Q i‖ ^ 2 ≤
        (L : ℝ) ^ 2 * Q.side ^ n := fun i ↦ by
    have hid := integral_sq_sub_fderiv_eq hg Q i 0
    simp only [sub_zero] at hid
    have hbdd : ∫ u in Q.toSet, ‖fderiv ℝ g u (EuclideanSpace.single i 1)‖ ^ 2 ≤
        (L : ℝ) ^ 2 * Q.side ^ n := by
      calc ∫ u in Q.toSet, ‖fderiv ℝ g u (EuclideanSpace.single i 1)‖ ^ 2
          ≤ ∫ _ in Q.toSet, (L : ℝ) ^ 2 := by
            refine setIntegral_mono_on (integrableOn_fderiv_sq_diff hg Q i 0 |>.congr_fun
              (fun u _ ↦ by simp) Q.measurableSet_toSet)
              (integrableOn_const hfin.ne) Q.measurableSet_toSet fun u _ ↦ ?_
            have h1 := (fderiv ℝ g u).le_opNorm (EuclideanSpace.single i (1 : ℝ))
            have h2 : ‖EuclideanSpace.single i (1 : ℝ)‖ = 1 := EuclideanSpace.orthonormal_single.1 i
            have h3 : ‖fderiv ℝ g u‖ ≤ (L : ℝ) := norm_fderiv_le_of_lipschitz ℝ hg
            exact pow_le_pow_left₀ (norm_nonneg _)
              (by simpa [h2] using h1.trans (by simpa [h2] using h3)) 2
        _ = (L : ℝ) ^ 2 * Q.side ^ n := by rw [setIntegral_const, smul_eq_mul, hvol, mul_comm]
    have hnonneg : 0 ≤ Q.side ^ n * ‖avgGradVec g Q i‖ ^ 2 :=
      mul_nonneg (pow_nonneg Q.side_nonneg n) (sq_nonneg _)
    linarith
  calc gradVariance g Q ≤ ∑ _i : Fin n, (L : ℝ) ^ 2 * Q.side ^ n :=
        Finset.sum_le_sum fun i _ ↦ hterm i
    _ = (n : ℝ) * (L : ℝ) ^ 2 * Q.side ^ n := by simp [mul_assoc]

/-- Pythagorean variance identity on any pairwise-disjoint finite family $\mathcal{S}$ of
subcubes of $Q$:
$$\sum_{S \in \mathcal{S}} \bigl(\mathrm{gradVariance}\,g\,S + \ell(S)^n \,
  \mathrm{frobDistSq}(\mathrm{avgGradVec}\,g\,S, \mathrm{avgGradVec}\,g\,Q)\bigr)
  \le \mathrm{gradVariance}\,g\,Q.$$ -/
theorem sum_gradVariance_add_frobDistSq_le {L : ℝ≥0}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1))} (hg : LipschitzWith L g)
    {Q : DyadicCube n} {𝓢 : Finset (DyadicCube n)}
    (hsub : ∀ S ∈ 𝓢, S.toSet ⊆ Q.toSet)
    (hdisj : (𝓢 : Set (DyadicCube n)).PairwiseDisjoint DyadicCube.toSet) :
    ∑ S ∈ 𝓢, (gradVariance g S + S.side ^ n * frobDistSq (avgGradVec g S) (avgGradVec g Q)) ≤
      gradVariance g Q := by
  have hsum_coord : ∀ i : Fin n,
      ∑ S ∈ 𝓢, ((∫ u in S.toSet, ‖fderiv ℝ g u (EuclideanSpace.single i 1) - avgGradVec g S i‖ ^ 2)
          + S.side ^ n * ‖avgGradVec g S i - avgGradVec g Q i‖ ^ 2) ≤
        ∫ u in Q.toSet, ‖fderiv ℝ g u (EuclideanSpace.single i 1) - avgGradVec g Q i‖ ^ 2 :=
    fun i ↦ by
    simp_rw [← integral_sq_sub_fderiv_eq hg _ i (avgGradVec g Q i)]
    rw [← integral_biUnion_finset 𝓢 (fun S _ ↦ S.measurableSet_toSet) hdisj
      (fun S _ ↦ integrableOn_fderiv_sq_diff hg S i (avgGradVec g Q i))]
    exact setIntegral_mono_set (integrableOn_fderiv_sq_diff hg Q i (avgGradVec g Q i))
      (ae_of_all _ fun _ ↦ sq_nonneg _)
      (Eventually.of_forall (Set.iUnion₂_subset hsub))
  calc ∑ S ∈ 𝓢, (gradVariance g S + S.side ^ n * frobDistSq (avgGradVec g S) (avgGradVec g Q))
      = ∑ S ∈ 𝓢, ∑ i : Fin n,
          ((∫ u in S.toSet, ‖fderiv ℝ g u (EuclideanSpace.single i 1) - avgGradVec g S i‖ ^ 2) +
            S.side ^ n * ‖avgGradVec g S i - avgGradVec g Q i‖ ^ 2) := by
        refine Finset.sum_congr rfl fun S _ ↦ ?_
        simp only [gradVariance, frobDistSq, Finset.mul_sum, ← Finset.sum_add_distrib]
    _ = ∑ i : Fin n, ∑ S ∈ 𝓢,
          ((∫ u in S.toSet, ‖fderiv ℝ g u (EuclideanSpace.single i 1) - avgGradVec g S i‖ ^ 2) +
            S.side ^ n * ‖avgGradVec g S i - avgGradVec g Q i‖ ^ 2) := Finset.sum_comm
    _ ≤ ∑ i : Fin n,
          ∫ u in Q.toSet, ‖fderiv ℝ g u (EuclideanSpace.single i 1) - avgGradVec g Q i‖ ^ 2 :=
        Finset.sum_le_sum fun i _ ↦ hsum_coord i

private lemma integral_fderiv_single_eq_boundary_diff {m : ℕ} {L : ℝ≥0}
    {g : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1 + 1))}
    (hg : LipschitzWith L g) (Q : DyadicCube (m + 1)) (i : Fin (m + 1))
    (j : Fin (m + 1 + 1)) :
    let a : Fin (m + 1) → ℝ := fun k ↦ (Q.coord k : ℝ) * Q.side
    let b : Fin (m + 1) → ℝ := fun k ↦ ((Q.coord k : ℝ) + 1) * Q.side
    let R : Set (Fin m → ℝ) := Set.univ.pi fun k ↦ Set.Ico (a (i.succAbove k)) (b (i.succAbove k))
    ∫ u in Q.toSet, (fderiv ℝ g u (EuclideanSpace.single i 1)) j =
      ∫ y in R, (g (WithLp.toLp 2 (i.insertNth (b i) y)) j -
        g (WithLp.toLp 2 (i.insertNth (a i) y)) j) := by
  intro a b R
  let e₁ : EuclideanSpace ℝ (Fin (m + 1)) ≃ᵐ (Fin (m + 1) → ℝ) :=
    (MeasurableEquiv.toLp 2 (Fin (m + 1) → ℝ)).symm
  let e₂ : (Fin (m + 1) → ℝ) ≃ᵐ ℝ × (Fin m → ℝ) :=
    MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) i
  let e : EuclideanSpace ℝ (Fin (m + 1)) ≃ᵐ ℝ × (Fin m → ℝ) := e₁.trans e₂
  have he_mp : MeasurePreserving e volume (volume.prod volume) :=
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin (m + 1))).trans
      (volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) i)
  have he_symm : ∀ (t : ℝ) (y : Fin m → ℝ),
      e.symm (t, y) = WithLp.toLp 2 (i.insertNth t y) := fun t y ↦ rfl
  have hpre : e ⁻¹' (Set.Ico (a i) (b i) ×ˢ R) = Q.toSet := by
    ext u
    simp only [Set.mem_preimage, Set.mem_prod, Set.mem_Ico, Set.mem_pi, Set.mem_univ,
      forall_true_left, DyadicCube.mem_toSet_iff, e, e₁, e₂, MeasurableEquiv.trans_apply,
      MeasurableEquiv.piFinSuccAbove_apply, R, a, b]
    constructor
    · rintro ⟨hi, hk⟩ k
      by_cases hki : k = i
      · subst hki; exact hi
      · obtain ⟨k', rfl⟩ := Fin.exists_succAbove_eq hki; exact hk k'
    · intro h; exact ⟨h i, fun k' ↦ h (i.succAbove k')⟩
  have hF_int : IntegrableOn (fun p : ℝ × (Fin m → ℝ) ↦
      (fderiv ℝ g (e.symm p) (EuclideanSpace.single i 1)) j) (Set.Ico (a i) (b i) ×ˢ R) := by
    have hproj_int : IntegrableOn (fun u ↦ (fderiv ℝ g u (EuclideanSpace.single i 1)) j) Q.toSet :=
      (EuclideanSpace.proj (𝕜 := ℝ) j).integrable_comp (integrableOn_fderiv_single hg Q i)
    have hcomp := (he_mp.symm.integrableOn_comp_preimage e.symm.measurableEmbedding
      (s := Q.toSet) (f := fun u ↦ (fderiv ℝ g u (EuclideanSpace.single i 1)) j)).mpr hproj_int
    have hpre' : e.symm ⁻¹' Q.toSet = Set.Ico (a i) (b i) ×ˢ R := by
      rw [← hpre]; ext p; simp
    rwa [hpre'] at hcomp
  have hchg : ∫ u in Q.toSet, (fderiv ℝ g u (EuclideanSpace.single i 1)) j =
      ∫ p in Set.Ico (a i) (b i) ×ˢ R, (fderiv ℝ g (e.symm p) (EuclideanSpace.single i 1)) j := by
    have h1 := (he_mp.setIntegral_preimage_emb e.measurableEmbedding
      (fun p ↦ (fderiv ℝ g (e.symm p) (EuclideanSpace.single i 1)) j)
      (Set.Ico (a i) (b i) ×ˢ R)).symm
    rw [hpre] at h1
    exact (setIntegral_congr_fun Q.measurableSet_toSet fun u _ ↦ by simp).trans h1.symm
  have hfub : ∫ p in Set.Ico (a i) (b i) ×ˢ R,
        (fderiv ℝ g (e.symm p) (EuclideanSpace.single i 1)) j =
      ∫ y in R, ∫ t in Set.Ico (a i) (b i),
        (fderiv ℝ g (e.symm (t, y)) (EuclideanSpace.single i 1)) j := by
    have hF_prod : Integrable (fun p : ℝ × (Fin m → ℝ) ↦
        (fderiv ℝ g (e.symm p) (EuclideanSpace.single i 1)) j)
        ((volume.restrict (Set.Ico (a i) (b i))).prod (volume.restrict R)) := by
      rwa [Measure.prod_restrict]
    rw [show (volume : Measure (ℝ × (Fin m → ℝ))).restrict (Set.Ico (a i) (b i) ×ˢ R) =
      (volume.restrict (Set.Ico (a i) (b i))).prod (volume.restrict R) from
        (Measure.prod_restrict _ _).symm]
    exact integral_prod_symm _ hF_prod
  rw [hchg, hfub]
  have hae_diff : ∀ᵐ p ∂(volume.prod volume : Measure (ℝ × (Fin m → ℝ))),
      DifferentiableAt ℝ g (e.symm p) := by
    have hrad : ∀ᵐ u ∂(volume : Measure (EuclideanSpace ℝ (Fin (m + 1)))),
        DifferentiableAt ℝ g u := hg.ae_differentiableAt
    exact (he_mp.symm.quasiMeasurePreserving.ae hrad)
  have hae_y : ∀ᵐ y ∂(volume : Measure (Fin m → ℝ)),
      ∀ᵐ t ∂(volume : Measure ℝ), DifferentiableAt ℝ g (e.symm (t, y)) := by
    have hswap : ∀ᵐ p ∂(volume.prod volume : Measure ((Fin m → ℝ) × ℝ)),
        DifferentiableAt ℝ g (e.symm p.swap) :=
      Measure.measurePreserving_swap.quasiMeasurePreserving.ae hae_diff
    exact Measure.ae_ae_of_ae_prod hswap
  refine setIntegral_congr_ae (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ico) ?_
  filter_upwards [hae_y] with y hy _
  let γ : ℝ → EuclideanSpace ℝ (Fin (m + 1)) := fun t ↦ e.symm (t, y)
  have hγ_line : ∀ t : ℝ, γ t = γ 0 + t • EuclideanSpace.single i (1 : ℝ) := fun t ↦ by
    ext k
    simp only [γ, he_symm, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, EuclideanSpace.single,
      PiLp.single_apply]
    by_cases hki : k = i
    · subst hki; simp
    · obtain ⟨k', rfl⟩ := Fin.exists_succAbove_eq hki
      simp [i.succAbove_ne k']
  have hγ_lip : LipschitzWith 1 γ := LipschitzWith.of_dist_le_mul fun t₁ t₂ ↦ by
    rw [NNReal.coe_one, one_mul, dist_eq_norm, Real.dist_eq, hγ_line t₁, hγ_line t₂,
      add_sub_add_left_eq_sub, ← sub_smul, norm_smul, Real.norm_eq_abs,
      EuclideanSpace.orthonormal_single.1 i, mul_one]
  have hφ_lip : LipschitzWith L (fun t ↦ g (γ t) j) := by
    have hproj : LipschitzWith 1 (fun w : EuclideanSpace ℝ (Fin (m + 1 + 1)) ↦ w j) :=
      LipschitzWith.of_dist_le_mul fun w₁ w₂ ↦ by
        simpa [Real.dist_eq, dist_eq_norm, PiLp.sub_apply] using PiLp.norm_apply_le (w₁ - w₂) j
    simpa [Function.comp_def] using (hproj.comp (hg.comp hγ_lip))
  have hab : a i ≤ b i := by simp only [a, b]; linarith [Q.side_pos]
  have hftc : ∫ t in Set.Ico (a i) (b i), deriv (fun s ↦ g (γ s) j) t =
      g (γ (b i)) j - g (γ (a i)) j := by
    rw [integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab]
    exact hφ_lip.lipschitzOnWith.absolutelyContinuousOnInterval.integral_deriv_eq_sub
  change ∫ t in Set.Ico (a i) (b i), (fderiv ℝ g (γ t) (EuclideanSpace.single i 1)) j =
    g (γ (b i)) j - g (γ (a i)) j
  rw [← hftc]
  refine setIntegral_congr_ae measurableSet_Ico ?_
  filter_upwards [hy] with t ht _
  have hγ_deriv : HasDerivAt γ (EuclideanSpace.single i (1 : ℝ)) t := by
    have hd : HasDerivAt (fun s : ℝ ↦ γ 0 + s • EuclideanSpace.single i (1 : ℝ))
        ((1 : ℝ) • EuclideanSpace.single i (1 : ℝ)) t :=
      ((hasDerivAt_id t).smul_const (EuclideanSpace.single i (1 : ℝ))).const_add (γ 0)
    have hγ_eq : γ = fun s : ℝ ↦ γ 0 + s • EuclideanSpace.single i (1 : ℝ) := funext hγ_line
    rw [hγ_eq]
    simpa [one_smul] using hd
  have hcomp : HasDerivAt (fun s ↦ g (γ s) j)
      ((fderiv ℝ g (γ t) (EuclideanSpace.single i 1)) j) t :=
    ((EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt.comp (γ t) ht.hasFDerivAt).comp_hasDerivAt
      t hγ_deriv
  exact hcomp.deriv.symm

/-- 1D-FTC + Fubini consistency of `avgGradVec g Q i` with `chosenAffineLin g ε Q e_i`:
for every good cube `¬ badApprox g ε Q` and every coordinate direction $i$,
`‖avgGradVec g Q i - chosenAffineLin g ε Q (single i 1)‖ ≤ 2 * ε`. -/
theorem norm_avgGradVec_sub_chosenAffineLin_le (hn : 1 ≤ n) {L : ℝ≥0}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1))} (hg : LipschitzWith L g)
    {ε : ℝ} {Q : DyadicCube n} (hgood : ¬ badApprox g ε Q) (i : Fin n) :
    ‖avgGradVec g Q i - chosenAffineLin g ε Q (EuclideanSpace.single i 1)‖ ≤ 2 * ε := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  let a : Fin (m + 1) → ℝ := fun k ↦ (Q.coord k : ℝ) * Q.side
  let b : Fin (m + 1) → ℝ := fun k ↦ ((Q.coord k : ℝ) + 1) * Q.side
  let R : Set (Fin m → ℝ) := Set.univ.pi fun k ↦ Set.Ico (a (i.succAbove k)) (b (i.succAbove k))
  have hR_meas : MeasurableSet R := MeasurableSet.univ_pi fun _ ↦ measurableSet_Ico
  have hR_vol : volume.real R = Q.side ^ m := by
    have hpi : volume R = ∏ k : Fin m, volume (Set.Ico (a (i.succAbove k)) (b (i.succAbove k))) :=
      volume_pi_pi _
    rw [Measure.real, hpi]
    have hprod : ∏ k : Fin m, volume (Set.Ico (a (i.succAbove k)) (b (i.succAbove k))) =
        ENNReal.ofReal (Q.side ^ m) := by
      have hsub : ∀ k : Fin m, b (i.succAbove k) - a (i.succAbove k) = Q.side := fun _ ↦ by
        simp only [a, b]; ring
      simp_rw [Real.volume_Ico, hsub]
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ENNReal.ofReal_pow Q.side_nonneg]
    rw [hprod, ENNReal.toReal_ofReal (pow_nonneg Q.side_nonneg m)]
  have hR_fin : volume R < ⊤ := by
    have hpi : volume R = ∏ k : Fin m, volume (Set.Ico (a (i.succAbove k)) (b (i.succAbove k))) :=
      volume_pi_pi _
    rw [hpi]
    exact ENNReal.prod_lt_top fun _ _ ↦ by simp [Real.volume_Ico]
  let T := chosenAffineLin g ε Q
  let c := chosenAffineConst g ε Q
  let Δ : (Fin m → ℝ) → EuclideanSpace ℝ (Fin (m + 1 + 1)) := fun y ↦
    g (WithLp.toLp 2 (i.insertNth (b i) y)) - g (WithLp.toLp 2 (i.insertNth (a i) y))
  have hΔ_cont : Continuous Δ := by
    have hins : ∀ t : ℝ, Continuous fun y : Fin m → ℝ ↦
        WithLp.toLp 2 (i.insertNth (α := fun _ ↦ ℝ) t y) := fun t ↦ by
      refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun k ↦ ?_)
      by_cases hki : k = i
      · rw [hki]
        have hfun : (fun y : Fin m → ℝ ↦ i.insertNth (α := fun _ ↦ ℝ) t y i) = fun _ ↦ t :=
          funext fun y ↦ Fin.insertNth_apply_same (α := fun _ ↦ ℝ) i t y
        rw [hfun]; exact continuous_const
      · obtain ⟨k', rfl⟩ := Fin.exists_succAbove_eq hki
        have hfun : (fun y : Fin m → ℝ ↦ i.insertNth (α := fun _ ↦ ℝ) t y (i.succAbove k')) =
            fun y ↦ y k' := funext fun y ↦ Fin.insertNth_apply_succAbove (α := fun _ ↦ ℝ) i t y k'
        rw [hfun]; exact continuous_apply k'
    exact (hg.continuous.comp (hins (b i))).sub (hg.continuous.comp (hins (a i)))
  have hΔ_int : IntegrableOn Δ R := by
    have hR_bdd : IsCompact (closure R) := by
      have hcl : closure R = Set.univ.pi fun k ↦
          Set.Icc (a (i.succAbove k)) (b (i.succAbove k)) := by
        rw [closure_pi_set]
        refine congrArg Set.univ.pi (funext fun k ↦ ?_)
        have hlt : a (i.succAbove k) < b (i.succAbove k) := by
          simp only [a, b]; linarith [Q.side_pos]
        exact closure_Ico hlt.ne
      rw [hcl]; exact isCompact_univ_pi fun _ ↦ isCompact_Icc
    exact (hΔ_cont.continuousOn.integrableOn_compact hR_bdd).mono_set subset_closure
  have hvec_eq : ∫ u in Q.toSet, fderiv ℝ g u (EuclideanSpace.single i 1) = ∫ y in R, Δ y := by
    ext j
    have h1 := (EuclideanSpace.proj (𝕜 := ℝ) j).integral_comp_comm
      (integrableOn_fderiv_single hg Q i)
    have h2 := (EuclideanSpace.proj (𝕜 := ℝ) j).integral_comp_comm hΔ_int
    change (EuclideanSpace.proj (𝕜 := ℝ) j)
        (∫ u in Q.toSet, fderiv ℝ g u (EuclideanSpace.single i 1)) =
      (EuclideanSpace.proj (𝕜 := ℝ) j) (∫ y in R, Δ y)
    rw [← h1, ← h2]
    exact integral_fderiv_single_eq_boundary_diff hg Q i j
  have hmem_end : ∀ y ∈ R, WithLp.toLp 2 (i.insertNth (b i) y) ∈ Q.dilate 3 ∧
      WithLp.toLp 2 (i.insertNth (a i) y) ∈ Q.dilate 3 := fun y hy ↦ by
    have hbox : ∀ t : ℝ, a i ≤ t → t ≤ b i → WithLp.toLp 2 (i.insertNth t y) ∈ Q.dilate 1 :=
      fun t h1 h2 ↦ by
        rw [DyadicCube.mem_dilate_one_iff]
        intro k
        by_cases hki : k = i
        · subst hki; simpa [a, b] using ⟨h1, h2⟩
        · obtain ⟨k', rfl⟩ := Fin.exists_succAbove_eq hki
          have hyk := hy k' (Set.mem_univ k')
          simpa [a, b] using ⟨hyk.1, hyk.2.le⟩
    have hab : a i ≤ b i := by simp only [a, b]; linarith [Q.side_pos]
    exact ⟨Q.dilate_mono (by norm_num) (hbox (b i) hab le_rfl),
      Q.dilate_mono (by norm_num) (hbox (a i) le_rfl hab)⟩
  have hpt_le : ∀ y ∈ R, ‖Δ y - Q.side • T (EuclideanSpace.single i 1)‖ ≤ 2 * ε * Q.side :=
    fun y hy ↦ by
      have hdiff_pt : WithLp.toLp 2 (i.insertNth (b i) y) -
          WithLp.toLp 2 (i.insertNth (a i) y) = Q.side • EuclideanSpace.single i (1 : ℝ) := by
        ext k
        simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, EuclideanSpace.single,
          PiLp.single_apply]
        by_cases hki : k = i
        · subst hki; simp [a, b]; ring
        · obtain ⟨k', rfl⟩ := Fin.exists_succAbove_eq hki
          simp [i.succAbove_ne k']
      have hTdiff : Q.side • T (EuclideanSpace.single i 1) =
          (T (WithLp.toLp 2 (i.insertNth (b i) y)) + c) -
          (T (WithLp.toLp 2 (i.insertNth (a i) y)) + c) := by
        rw [← map_smul, ← hdiff_pt, map_sub]; abel
      have hrew : Δ y - Q.side • T (EuclideanSpace.single i 1) =
          (g (WithLp.toLp 2 (i.insertNth (b i) y)) -
            (T (WithLp.toLp 2 (i.insertNth (b i) y)) + c)) -
          (g (WithLp.toLp 2 (i.insertNth (a i) y)) -
            (T (WithLp.toLp 2 (i.insertNth (a i) y)) + c)) := by
        simp only [Δ, hTdiff]; abel
      rw [hrew]
      have h1 := norm_sub_chosenAffine_le hgood hg.continuous.continuousOn (hmem_end y hy).1
      have h2 := norm_sub_chosenAffine_le hgood hg.continuous.continuousOn (hmem_end y hy).2
      exact (norm_sub_le _ _).trans (by linarith)
  have hsub_int : ∫ y in R, (Δ y - Q.side • T (EuclideanSpace.single i 1)) =
      (Q.side ^ (m + 1)) • (avgGradVec g Q i - T (EuclideanSpace.single i 1)) := by
    rw [integral_sub hΔ_int (integrableOn_const hR_fin.ne), ← hvec_eq, setIntegral_const,
      hR_vol, smul_smul, smul_sub, avgGradVec, smul_smul,
      mul_inv_cancel₀ (pow_pos Q.side_pos (m + 1)).ne', one_smul, pow_succ]
  have hnorm_le : ‖(Q.side ^ (m + 1)) • (avgGradVec g Q i - T (EuclideanSpace.single i 1))‖ ≤
      2 * ε * Q.side ^ (m + 1) := by
    rw [← hsub_int]
    calc ‖∫ y in R, (Δ y - Q.side • T (EuclideanSpace.single i 1))‖
        ≤ ∫ y in R, ‖Δ y - Q.side • T (EuclideanSpace.single i 1)‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ _ in R, 2 * ε * Q.side :=
          setIntegral_mono_on (hΔ_int.sub (integrableOn_const hR_fin.ne)).norm
            (integrableOn_const hR_fin.ne) hR_meas hpt_le
      _ = 2 * ε * Q.side ^ (m + 1) := by
          rw [setIntegral_const, smul_eq_mul, hR_vol, pow_succ]; ring
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (pow_pos Q.side_pos (m + 1))] at hnorm_le
  exact le_of_mul_le_mul_left (by linarith) (pow_pos Q.side_pos (m + 1))

end GoodApproxAndGrad

/-! ### Section 2: Collapsed cubes and ADR slab covering -/

section CollapsedCubes

variable {n : ℕ}

/-- A good dyadic cube $Q$ is $\delta$-collapsed for $(g, \varepsilon)$ if there is a unit vector
$v \in \mathbb{R}^n$ with `‖chosenAffineLin g ε Q v‖ < δ`. -/
def isCollapsed (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1))) (ε δ : ℝ)
    (Q : DyadicCube n) : Prop :=
  ¬ badApprox g ε Q ∧ ∃ v : EuclideanSpace ℝ (Fin n), ‖v‖ = 1 ∧ ‖chosenAffineLin g ε Q v‖ < δ

/-- Lower bi-Lipschitz bound for `chosenAffineLin g ε Q` on any good non-collapsed cube. -/
theorem mul_norm_le_chosenAffineLin {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1))}
    {ε δ : ℝ} {Q : DyadicCube n} (hgood : ¬ badApprox g ε Q) (hnc : ¬ isCollapsed g ε δ Q)
    (v : EuclideanSpace ℝ (Fin n)) : δ * ‖v‖ ≤ ‖chosenAffineLin g ε Q v‖ := by
  by_cases hv : v = 0
  · simp [hv]
  · have hvn : 0 < ‖v‖ := norm_pos_iff.mpr hv
    have hunit : ‖‖v‖⁻¹ • v‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hvn), inv_mul_cancel₀ hvn.ne']
    have hge : δ ≤ ‖chosenAffineLin g ε Q (‖v‖⁻¹ • v)‖ := by
      by_contra hlt; push Not at hlt
      exact hnc ⟨hgood, ‖v‖⁻¹ • v, hunit, hlt⟩
    rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hvn),
      le_inv_mul_iff₀ hvn] at hge
    linarith

/-- Explicit ADR slab-covering constant for collapsed cubes:
$C_{\mathrm{slab}}(n, C, L) = (2\sqrt{n}(L + 5) + 2)^{n - 1} \cdot 10^{n + 1} C \cdot
(3\sqrt{n})^n$. -/
noncomputable def collapsedSlabConst (n : ℕ) (C : ℝ) (L : ℝ≥0) : ℝ :=
  (2 * Real.sqrt n * ((L : ℝ) + 5) + 2) ^ (n - 1) *
    ((10 : ℝ) ^ (n + 1) * C * (3 * Real.sqrt n) ^ n)

/-- Positivity of `MeasureTheory.collapsedSlabConst` when $n \ge 1$ and $C > 0$. -/
theorem collapsedSlabConst_pos {n : ℕ} (hn : 1 ≤ n) {C : ℝ} (hC : 0 < C) (L : ℝ≥0) :
    0 < collapsedSlabConst n C L := by
  have hsqrt : 0 < Real.sqrt n := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))
  unfold collapsedSlabConst; positivity

/-- Linear-in-$\delta$ Hausdorff measure bound on a single collapsed cube:
if $E$ is $(n, C)$-ADR ($n \ge 1$), $g$ is $L$-Lipschitz, $0 < \delta \le 1$, $0 < \varepsilon \le
\delta$, and $Q$ is $\delta$-collapsed, then
$$\mathcal{H}^n(E \cap g(Q)) \le C_{\mathrm{slab}}(n, C, L) \cdot \delta \cdot \ell(Q)^n.$$ -/
theorem hausdorffMeasure_inter_image_le_of_isCollapsed (hn : 1 ≤ n) {C : ℝ} {L : ℝ≥0}
    {E : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hE : IsADRegularSetWith n C E)
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1))} (hg : LipschitzWith L g)
    {ε δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hε0 : 0 < ε) (hεδ : ε ≤ δ) {Q : DyadicCube n}
    (hcol : isCollapsed g ε δ Q) :
    μH[n] (E ∩ g '' Q.toSet) ≤ ENNReal.ofReal (collapsedSlabConst n C L * δ * Q.side ^ n) := by
  rcases hcol with ⟨hgood, v₀, hv₀1, hv₀_lt⟩
  let T := chosenAffineLin g ε Q
  let b := chosenAffineConst g ε Q
  let s := Q.side
  have hs : 0 < s := Q.side_pos
  have hsqrt_ge : 1 ≤ Real.sqrt n := by
    have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    simpa using Real.sqrt_le_sqrt this
  have hsqrt_pos : 0 < Real.sqrt n := zero_lt_one.trans_le hsqrt_ge
  have hTnorm : ‖T‖ ≤ (L : ℝ) + 4 := by
    have h1 := opNorm_chosenAffineLin_le hg hε0.le hgood
    linarith
  let H : Submodule ℝ (EuclideanSpace ℝ (Fin n)) := (ℝ ∙ v₀)ᗮ
  have hfin_span : Module.finrank ℝ (ℝ ∙ v₀) = 1 :=
    finrank_span_singleton (fun h0 ↦ by simp [h0] at hv₀1)
  have hfin_H : Module.finrank ℝ H = n - 1 := by
    have hsum := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ v₀)
    rw [hfin_span, finrank_euclideanSpace_fin] at hsum
    change 1 + Module.finrank ℝ H = n at hsum; omega
  let e : OrthonormalBasis (Fin (n - 1)) ℝ H :=
    (stdOrthonormalBasis ℝ H).reindex (finCongr hfin_H)
  let N : ℕ := Nat.ceil (2 * Real.sqrt n * ((L : ℝ) + 5) / δ) + 1
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have hN_ge : 2 * Real.sqrt n * ((L : ℝ) + 5) / δ ≤ (N : ℝ) := by
    have h1 := Nat.le_ceil (2 * Real.sqrt n * ((L : ℝ) + 5) / δ)
    have h2 : (Nat.ceil (2 * Real.sqrt n * ((L : ℝ) + 5) / δ) : ℝ) ≤ (N : ℝ) := by
      exact_mod_cast Nat.le_succ _
    exact h1.trans h2
  have hN_le : (N : ℝ) ≤ (2 * Real.sqrt n * ((L : ℝ) + 5) + 2) / δ := by
    have h1 : (Nat.ceil (2 * Real.sqrt n * ((L : ℝ) + 5) / δ) : ℝ) <
        2 * Real.sqrt n * ((L : ℝ) + 5) / δ + 1 := Nat.ceil_lt_add_one (by positivity)
    have h2 : (N : ℝ) = (Nat.ceil (2 * Real.sqrt n * ((L : ℝ) + 5) / δ) : ℝ) + 1 := by
      simp [N]
    have h3 : 2 ≤ 2 / δ := by rw [le_div_iff₀ hδ0]; linarith
    rw [add_div]; linarith
  let gridCoord : Fin N → ℝ := fun m ↦
    -Real.sqrt n * s + (2 * (m : ℝ) + 1) * (Real.sqrt n * s / (N : ℝ))
  let centerOf : (Fin (n - 1) → Fin N) → EuclideanSpace ℝ (Fin (n + 1)) := fun idx ↦
    T Q.center + b + T (∑ k : Fin (n - 1), gridCoord (idx k) • (e k : EuclideanSpace ℝ (Fin n)))
  have hcover : E ∩ g '' Q.toSet ⊆
      ⋃ idx : Fin (n - 1) → Fin N, E ∩ Metric.ball (centerOf idx) (3 * Real.sqrt n * δ * s) := by
    rintro z ⟨hzE, u, huQ, rfl⟩
    let w : EuclideanSpace ℝ (Fin n) := u - Q.center
    have hw_le : ‖w‖ ≤ Real.sqrt n * s := by
      have h1 := Q.norm_sub_center_le_of_mem_dilate zero_le_one (Q.toSet_subset_dilate_one huQ)
      linarith [mul_pos hsqrt_pos hs]
    let w_perp : EuclideanSpace ℝ (Fin n) := w - ⟪w, v₀⟫ • v₀
    have hw_perp_mem : w_perp ∈ H := by
      rw [Submodule.mem_orthogonal_singleton_iff_inner_left]
      simp only [w_perp, inner_sub_left, inner_smul_left, RCLike.conj_to_real,
        real_inner_self_eq_norm_sq, hv₀1, one_pow, mul_one, sub_self]
    let wp : H := ⟨w_perp, hw_perp_mem⟩
    have hw_perp_le : ‖w_perp‖ ≤ Real.sqrt n * s := by
      have horth : ⟪w_perp, ⟪w, v₀⟫ • v₀⟫ = 0 := by
        rw [inner_smul_right,
          Submodule.mem_orthogonal_singleton_iff_inner_left.mp hw_perp_mem, mul_zero]
      have hpyth : ‖w‖ ^ 2 = ‖w_perp‖ ^ 2 + ‖⟪w, v₀⟫ • v₀‖ ^ 2 := by
        have hadd := norm_add_sq_real w_perp (⟪w, v₀⟫ • v₀)
        rw [show w_perp + ⟪w, v₀⟫ • v₀ = w by simp [w_perp], horth, mul_zero, add_zero] at hadd
        exact hadd
      have hsq : ‖w_perp‖ ^ 2 ≤ (Real.sqrt n * s) ^ 2 := by
        nlinarith [sq_nonneg ‖⟪w, v₀⟫ • v₀‖, pow_le_pow_left₀ (norm_nonneg w) hw_le 2]
      exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq
    let α : Fin (n - 1) → ℝ := fun k ↦ ⟪wp, e k⟫
    have hα_bdd : ∀ k : Fin (n - 1), |α k| ≤ Real.sqrt n * s := fun k ↦ by
      calc |α k| ≤ ‖wp‖ * ‖e k‖ := abs_real_inner_le_norm wp (e k)
        _ = ‖w_perp‖ := by rw [e.orthonormal.1 k, mul_one]; rfl
        _ ≤ Real.sqrt n * s := hw_perp_le
    have hwp_eq : w_perp = ∑ k : Fin (n - 1), α k • (e k : EuclideanSpace ℝ (Fin n)) := by
      have hrep := (e.sum_repr' wp).symm
      exact (congrArg Subtype.val hrep).trans (by
        simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, α]
        exact Finset.sum_congr rfl fun k _ ↦ by rw [real_inner_comm])
    have hex_idx : ∀ k : Fin (n - 1), ∃ m : Fin N,
        |α k - gridCoord m| ≤ Real.sqrt n * s / (N : ℝ) := fun k ↦ by
      let t : ℝ := (α k + Real.sqrt n * s) / (2 * Real.sqrt n * s / (N : ℝ))
      have ht0 : 0 ≤ t := div_nonneg (by linarith [(abs_le.mp (hα_bdd k)).1]) (by positivity)
      let mNat : ℕ := min (N - 1) ⌊t⌋₊
      have hm_lt : mNat < N :=
        lt_of_le_of_lt (min_le_left _ _) (Nat.sub_lt (Nat.succ_pos _) zero_lt_one)
      refine ⟨⟨mNat, hm_lt⟩, ?_⟩
      have hstep_pos : 0 < 2 * Real.sqrt n * s / (N : ℝ) := by positivity
      have ht_le : t ≤ (N : ℝ) := by
        rw [div_le_iff₀ hstep_pos]
        have h1 : α k + Real.sqrt n * s ≤ 2 * Real.sqrt n * s := by
          linarith [(abs_le.mp (hα_bdd k)).2]
        have h2 : (N : ℝ) * (2 * Real.sqrt n * s / (N : ℝ)) = 2 * Real.sqrt n * s := by
          field_simp [hN_pos.ne']
        linarith
      have hlo : (mNat : ℝ) ≤ t := by
        by_cases hfl : ⌊t⌋₊ ≤ N - 1
        · rw [show mNat = ⌊t⌋₊ from min_eq_right hfl]; exact Nat.floor_le ht0
        · rw [show mNat = N - 1 from min_eq_left (le_of_not_ge hfl)]
          have hge : (N - 1 : ℕ) ≤ ⌊t⌋₊ := by omega
          exact (Nat.cast_le.mpr hge).trans (Nat.floor_le ht0)
      have hhi : t ≤ (mNat : ℝ) + 1 := by
        by_cases hfl : ⌊t⌋₊ ≤ N - 1
        · rw [show mNat = ⌊t⌋₊ from min_eq_right hfl]; exact (Nat.lt_floor_add_one t).le
        · rw [show mNat = N - 1 from min_eq_left (le_of_not_ge hfl)]
          have hcast : ((N - 1 : ℕ) : ℝ) + 1 = (N : ℝ) := by
            rw [Nat.cast_sub (Nat.succ_le_succ (Nat.zero_le _)), Nat.cast_one]; ring
          linarith
      have hmul_lo := mul_le_mul_of_nonneg_right hlo hstep_pos.le
      have hmul_hi := mul_le_mul_of_nonneg_right hhi hstep_pos.le
      have htsimp : t * (2 * Real.sqrt n * s / (N : ℝ)) = α k + Real.sqrt n * s :=
        div_mul_cancel₀ _ hstep_pos.ne'
      rw [htsimp] at hmul_lo hmul_hi
      rw [abs_le]
      simp only [gridCoord]
      have hstep_eq : (2 * (mNat : ℝ) + 1) * (Real.sqrt n * s / (N : ℝ)) =
          (mNat : ℝ) * (2 * Real.sqrt n * s / (N : ℝ)) + Real.sqrt n * s / (N : ℝ) := by ring
      have hstep_eq2 : ((mNat : ℝ) + 1) * (2 * Real.sqrt n * s / (N : ℝ)) =
          (mNat : ℝ) * (2 * Real.sqrt n * s / (N : ℝ)) + 2 * (Real.sqrt n * s / (N : ℝ)) := by ring
      rw [hstep_eq]; rw [hstep_eq2] at hmul_hi
      constructor <;> linarith
    let idx : Fin (n - 1) → Fin N := fun k ↦ (hex_idx k).choose
    have hidx : ∀ k, |α k - gridCoord (idx k)| ≤ Real.sqrt n * s / (N : ℝ) :=
      fun k ↦ (hex_idx k).choose_spec
    refine Set.mem_iUnion.mpr ⟨idx, hzE, Metric.mem_ball.mpr ?_⟩
    rw [dist_eq_norm]
    let w_grid : EuclideanSpace ℝ (Fin n) :=
      ∑ k : Fin (n - 1), gridCoord (idx k) • (e k : EuclideanSpace ℝ (Fin n))
    have hgrid_dist : ‖w_perp - w_grid‖ ≤ Real.sqrt n * (Real.sqrt n * s / (N : ℝ)) := by
      have hmem_H : w_perp - w_grid ∈ H := Submodule.sub_mem H hw_perp_mem
        (Submodule.sum_mem H fun k _ ↦ Submodule.smul_mem H _ (e k).2)
      have hdiff_H : (⟨w_perp - w_grid, hmem_H⟩ : H) =
          ∑ k : Fin (n - 1), (α k - gridCoord (idx k)) • e k := by
        apply Subtype.ext
        simp only [hwp_eq, w_grid, Submodule.coe_sum, Submodule.coe_smul_of_tower,
          ← Finset.sum_sub_distrib, ← sub_smul]
      have hsq : ‖w_perp - w_grid‖ ^ 2 = ∑ k : Fin (n - 1), (α k - gridCoord (idx k)) ^ 2 := by
        change ‖(⟨w_perp - w_grid, hmem_H⟩ : H)‖ ^ 2 = _
        rw [← e.repr.norm_map, EuclideanSpace.real_norm_sq_eq, hdiff_H]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [_root_.map_sum]
        simp [e.repr_self, EuclideanSpace.single, Pi.single_apply]
      have hsum_le : ∑ k : Fin (n - 1), (α k - gridCoord (idx k)) ^ 2 ≤
          ((n - 1 : ℕ) : ℝ) * (Real.sqrt n * s / (N : ℝ)) ^ 2 := by
        calc ∑ k : Fin (n - 1), (α k - gridCoord (idx k)) ^ 2
            ≤ ∑ _k : Fin (n - 1), (Real.sqrt n * s / (N : ℝ)) ^ 2 :=
              Finset.sum_le_sum fun k _ ↦ by
                rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hidx k) 2
          _ = ((n - 1 : ℕ) : ℝ) * (Real.sqrt n * s / (N : ℝ)) ^ 2 := by simp
      have hn1 : ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (Nat.sub_le n 1)
      have hsq_le : ‖w_perp - w_grid‖ ^ 2 ≤ (Real.sqrt n * (Real.sqrt n * s / (N : ℝ))) ^ 2 := by
        rw [hsq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
        exact hsum_le.trans (mul_le_mul_of_nonneg_right hn1 (sq_nonneg _))
      exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq_le
    have hTgrid : ‖T (w_perp - w_grid)‖ ≤ (1 / 2 : ℝ) * Real.sqrt n * δ * s := by
      calc ‖T (w_perp - w_grid)‖ ≤ ‖T‖ * ‖w_perp - w_grid‖ := T.le_opNorm _
        _ ≤ ((L : ℝ) + 4) * (Real.sqrt n * (Real.sqrt n * s / (N : ℝ))) :=
            mul_le_mul hTnorm hgrid_dist (norm_nonneg _) (by positivity)
        _ ≤ ((L : ℝ) + 5) * (Real.sqrt n * (Real.sqrt n * s / (N : ℝ))) := by
            gcongr; linarith
        _ ≤ (1 / 2 : ℝ) * Real.sqrt n * δ * s := by
            have hN_mul : 2 * Real.sqrt n * ((L : ℝ) + 5) ≤ (N : ℝ) * δ :=
              (div_le_iff₀ hδ0).mp hN_ge
            have h1 : ((L : ℝ) + 5) * (Real.sqrt n * (Real.sqrt n * s)) ≤
                (1 / 2 : ℝ) * Real.sqrt n * δ * s * (N : ℝ) := by
              nlinarith [mul_pos hsqrt_pos hs]
            rw [← mul_div_assoc, ← mul_div_assoc, div_le_iff₀ hN_pos]; exact h1
    have hTu : ‖g u - (T u + b)‖ ≤ ε * s :=
      norm_sub_chosenAffine_le hgood hg.continuous.continuousOn
        (Q.dilate_mono (by norm_num) (Q.toSet_subset_dilate_one huQ))
    have hTv₀ : ‖T (⟪w, v₀⟫ • v₀)‖ < Real.sqrt n * δ * s := by
      rw [map_smul, norm_smul, Real.norm_eq_abs]
      have hin : |⟪w, v₀⟫| ≤ Real.sqrt n * s := by
        calc |⟪w, v₀⟫| ≤ ‖w‖ * ‖v₀‖ := abs_real_inner_le_norm w v₀
          _ ≤ Real.sqrt n * s := by rw [hv₀1, mul_one]; exact hw_le
      by_cases h0 : |⟪w, v₀⟫| = 0
      · rw [h0, zero_mul]; positivity
      · have hpos : 0 < |⟪w, v₀⟫| := lt_of_le_of_ne (abs_nonneg _) (Ne.symm h0)
        calc |⟪w, v₀⟫| * ‖T v₀‖ < |⟪w, v₀⟫| * δ := mul_lt_mul_of_pos_left hv₀_lt hpos
          _ ≤ (Real.sqrt n * s) * δ := mul_le_mul_of_nonneg_right hin hδ0.le
          _ = Real.sqrt n * δ * s := by ring
    have hrew : g u - centerOf idx =
        (g u - (T u + b)) + T (⟪w, v₀⟫ • v₀) + T (w_perp - w_grid) := by
      have hu_eq : u = Q.center + (⟪w, v₀⟫ • v₀ + w_perp) := by simp [w, w_perp]
      have hTu_eq : T u = T Q.center + T (⟪w, v₀⟫ • v₀) + T w_perp := by
        rw [hu_eq, map_add, map_add, add_assoc]
      have hTsub : T (w_perp - w_grid) = T w_perp - T w_grid := map_sub T w_perp w_grid
      change g u - (T Q.center + b + T w_grid) = _
      rw [hTu_eq, hTsub]; abel
    rw [hrew]
    have hε_le : ε * s ≤ Real.sqrt n * δ * s :=
      mul_le_mul_of_nonneg_right (hεδ.trans (by nlinarith [hsqrt_ge, hδ0])) hs.le
    calc ‖(g u - (T u + b)) + T (⟪w, v₀⟫ • v₀) + T (w_perp - w_grid)‖
        ≤ ‖g u - (T u + b)‖ + ‖T (⟪w, v₀⟫ • v₀)‖ + ‖T (w_perp - w_grid)‖ :=
          (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      _ < ε * s + Real.sqrt n * δ * s + (1 / 2 : ℝ) * Real.sqrt n * δ * s := by linarith
      _ ≤ 3 * Real.sqrt n * δ * s := by linarith [mul_pos (mul_pos hsqrt_pos hδ0) hs]
  have hsum : μH[n] (E ∩ g '' Q.toSet) ≤
      ∑ idx : Fin (n - 1) → Fin N,
        μH[n] (E ∩ Metric.ball (centerOf idx) (3 * Real.sqrt n * δ * s)) :=
    (measure_mono hcover).trans (measure_iUnion_fintype_le μH[n] _)
  have hball : ∀ idx : Fin (n - 1) → Fin N,
      μH[n] (E ∩ Metric.ball (centerOf idx) (3 * Real.sqrt n * δ * s)) ≤
        ENNReal.ofReal ((10 : ℝ) ^ (n + 1) * C * (3 * Real.sqrt n * δ * s) ^ n) := fun idx ↦
    hE.upper_bound_all hn (centerOf idx) (by positivity)
  have hcard : (Fintype.card (Fin (n - 1) → Fin N) : ℝ) = (N : ℝ) ^ (n - 1) := by simp
  calc μH[n] (E ∩ g '' Q.toSet)
      ≤ ∑ _idx : Fin (n - 1) → Fin N,
          ENNReal.ofReal ((10 : ℝ) ^ (n + 1) * C * (3 * Real.sqrt n * δ * s) ^ n) :=
        hsum.trans (Finset.sum_le_sum fun idx _ ↦ hball idx)
    _ = ENNReal.ofReal ((N : ℝ) ^ (n - 1) *
          ((10 : ℝ) ^ (n + 1) * C * (3 * Real.sqrt n * δ * s) ^ n)) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← ENNReal.ofReal_natCast, hcard,
          ← ENNReal.ofReal_mul (by positivity)]
    _ ≤ ENNReal.ofReal (collapsedSlabConst n C L * δ * s ^ n) := by
        refine ENNReal.ofReal_le_ofReal ?_
        have hN_pow : (N : ℝ) ^ (n - 1) ≤
            ((2 * Real.sqrt n * ((L : ℝ) + 5) + 2) / δ) ^ (n - 1) :=
          pow_le_pow_left₀ (Nat.cast_nonneg N) hN_le (n - 1)
        have hδ_pow : (δ ^ (n - 1))⁻¹ * δ ^ n = δ := by
          rw [show δ ^ n = δ ^ (n - 1) * δ by rw [← pow_succ, Nat.sub_add_cancel hn],
            ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hδ0.ne'), one_mul]
        have hC_pos := hE.pos_constant
        calc (N : ℝ) ^ (n - 1) * ((10 : ℝ) ^ (n + 1) * C * (3 * Real.sqrt n * δ * s) ^ n)
            ≤ ((2 * Real.sqrt n * ((L : ℝ) + 5) + 2) / δ) ^ (n - 1) *
                ((10 : ℝ) ^ (n + 1) * C * (3 * Real.sqrt n * δ * s) ^ n) :=
              mul_le_mul_of_nonneg_right hN_pow (by positivity)
          _ = collapsedSlabConst n C L * ((δ ^ (n - 1))⁻¹ * δ ^ n) * s ^ n := by
              unfold collapsedSlabConst; rw [div_pow, mul_pow, mul_pow]; ring
          _ = collapsedSlabConst n C L * δ * s ^ n := by rw [hδ_pow]

/-- A dyadic cube $Q \subseteq Q_0$ is alive if no ancestor of $Q$ inside $Q_0$ (including $Q$)
is $\delta$-collapsed. -/
def isAlive (Q₀ : DyadicCube n)
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1))) (ε δ : ℝ)
    (Q : DyadicCube n) : Prop :=
  Q.level ≤ Q₀.level ∧ Q.toSet ⊆ Q₀.toSet ∧
    ∀ d ≤ (Q₀.level - Q.level).toNat, ¬ isCollapsed g ε δ (Q.ancestor d)

/-- A dyadic cube $Q \subseteq Q_0$ is a maximal $\delta$-collapsed subcube if $Q$ is
$\delta$-collapsed and no strict ancestor of $Q$ inside $Q_0$ is $\delta$-collapsed. -/
def isMaxCollapsed (Q₀ : DyadicCube n)
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1))) (ε δ : ℝ)
    (Q : DyadicCube n) : Prop :=
  Q.level ≤ Q₀.level ∧ Q.toSet ⊆ Q₀.toSet ∧ isCollapsed g ε δ Q ∧
    ∀ d, 0 < d → d ≤ (Q₀.level - Q.level).toNat → ¬ isCollapsed g ε δ (Q.ancestor d)

/-- The set of points in $Q_0$ whose dyadic ancestors inside $Q_0$ are never $\delta$-collapsed. -/
def alivePoints (Q₀ : DyadicCube n)
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1))) (ε δ : ℝ) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  {u ∈ Q₀.toSet | ∀ d : ℕ, ¬ isCollapsed g ε δ (DyadicCube.cubeAt (Q₀.level - d) u)}

/-- Every subcube $Q \subseteq Q_0$ containing a point of `alivePoints` is alive. -/
theorem isAlive_of_mem_alivePoints {Q₀ Q : DyadicCube n}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1))} {ε δ : ℝ}
    (hlev : Q.level ≤ Q₀.level) (hsub : Q.toSet ⊆ Q₀.toSet)
    {u : EuclideanSpace ℝ (Fin n)} (huQ : u ∈ Q.toSet) (hual : u ∈ alivePoints Q₀ g ε δ) :
    isAlive Q₀ g ε δ Q := by
  refine ⟨hlev, hsub, fun d hd ↦ ?_⟩
  let k : ℕ := (Q₀.level - Q.level).toNat - d
  have hanc_eq : Q.ancestor d = DyadicCube.cubeAt (Q₀.level - k) u := by
    refine DyadicCube.eq_cubeAt_of_mem ?_ (Q.subset_ancestor d huQ)
    rw [DyadicCube.ancestor_level]; omega
  rw [hanc_eq]
  exact hual.2 k

/-- Every ancestor of an alive cube inside $Q_0$ is alive. -/
theorem isAlive_ancestor {Q₀ Q : DyadicCube n}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1))} {ε δ : ℝ}
    (hal : isAlive Q₀ g ε δ Q) {d : ℕ} (hd : d ≤ (Q₀.level - Q.level).toNat) :
    isAlive Q₀ g ε δ (Q.ancestor d) := by
  have hlev : (Q.ancestor d).level ≤ Q₀.level := by
    rw [DyadicCube.ancestor_level]; have := hal.1; omega
  have hsub : (Q.ancestor d).toSet ⊆ Q₀.toSet := by
    have hne : ((Q.ancestor d).toSet ∩ Q₀.toSet).Nonempty :=
      ⟨Q.center, Q.subset_ancestor d Q.center_mem_toSet, hal.2.1 Q.center_mem_toSet⟩
    exact (DyadicCube.nesting_or_disjoint hlev).resolve_right
      (Set.not_disjoint_iff_nonempty_inter.mpr hne)
  refine ⟨hlev, hsub, fun d' hd' ↦ ?_⟩
  have hadd : ∀ k : ℕ, (Q.ancestor d).ancestor k = Q.ancestor (d + k) := fun k ↦ by
    induction k with
    | zero => rfl
    | succ k ih =>
      change ((Q.ancestor d).ancestor k).parent = (Q.ancestor (d + k)).parent
      rw [ih]
  rw [hadd d']
  have hle : d + d' ≤ (Q₀.level - Q.level).toNat := by
    rw [DyadicCube.ancestor_level] at hd'; have := hal.1; omega
  exact hal.2.2 (d + d') hle

/-- The parent of a strict alive subcube $Q \subsetneq Q_0$ is alive. -/
theorem isAlive_parent {Q₀ Q : DyadicCube n}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1))} {ε δ : ℝ}
    (hal : isAlive Q₀ g ε δ Q) (hlt : Q.level < Q₀.level) :
    isAlive Q₀ g ε δ Q.parent :=
  isAlive_ancestor hal (d := 1) (by omega)

/-- Distinct maximal $\delta$-collapsed cubes are pairwise disjoint. -/
theorem pairwiseDisjoint_isMaxCollapsed (Q₀ : DyadicCube n)
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1))) (ε δ : ℝ) :
    {Q : DyadicCube n | isMaxCollapsed Q₀ g ε δ Q}.PairwiseDisjoint DyadicCube.toSet := by
  intro Q₁ h₁ Q₂ h₂ hne
  by_contra hnd
  rw [Set.not_disjoint_iff_nonempty_inter] at hnd
  have hcase : ∀ A B : DyadicCube n, isMaxCollapsed Q₀ g ε δ A → isMaxCollapsed Q₀ g ε δ B →
      A.level ≤ B.level → (A.toSet ∩ B.toSet).Nonempty → A = B := fun A B hA hB hlev hinter ↦ by
    have hsub := (DyadicCube.nesting_or_disjoint hlev).resolve_right
      (Set.not_disjoint_iff_nonempty_inter.mpr hinter)
    let d : ℕ := (B.level - A.level).toNat
    have hanc : A.ancestor d = B := by
      refine DyadicCube.eq_of_level_eq_of_inter_nonempty ?_ ?_
      · rw [DyadicCube.ancestor_level]; omega
      · exact ⟨A.center, A.subset_ancestor d A.center_mem_toSet, hsub A.center_mem_toSet⟩
    by_cases hd0 : d = 0
    · rw [hd0] at hanc; exact hanc
    · exfalso
      have hAl := hA.1; have hBl := hB.1
      exact hA.2.2.2 d (Nat.pos_of_ne_zero hd0) (by omega) (hanc.symm ▸ hB.2.2.1)
  rcases le_total Q₁.level Q₂.level with hle | hle
  · exact hne (hcase Q₁ Q₂ h₁ h₂ hle hnd)
  · exact hne (hcase Q₂ Q₁ h₂ h₁ hle (Set.inter_comm _ _ ▸ hnd)).symm

/-- Total Hausdorff measure bound on the union of all $\delta$-collapsed regions inside $Q_0$:
$$\mathcal{H}^n\bigl(E \cap g(Q_0 \setminus \mathrm{alivePoints})\bigr) \le
  C_{\mathrm{slab}}(n, C, L) \cdot \delta \cdot \ell(Q_0)^n.$$ -/
theorem hausdorffMeasure_inter_image_diff_alivePoints_le (hn : 1 ≤ n) {C : ℝ} {L : ℝ≥0}
    {E : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hE : IsADRegularSetWith n C E)
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1))} (hg : LipschitzWith L g)
    {ε δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hε0 : 0 < ε) (hεδ : ε ≤ δ) (Q₀ : DyadicCube n) :
    μH[n] (E ∩ g '' (Q₀.toSet \ alivePoints Q₀ g ε δ)) ≤
      ENNReal.ofReal (collapsedSlabConst n C L * δ * Q₀.side ^ n) := by
  let M := {Q : DyadicCube n // isMaxCollapsed Q₀ g ε δ Q}
  have hcover : Q₀.toSet \ alivePoints Q₀ g ε δ ⊆ ⋃ Q : M, Q.1.toSet := by
    rintro u ⟨huQ₀, hnot⟩
    have hex : ∃ d : ℕ, isCollapsed g ε δ (DyadicCube.cubeAt (Q₀.level - d) u) := by
      by_contra hall; push Not at hall; exact hnot ⟨huQ₀, hall⟩
    classical
    let d₀ : ℕ := Nat.find hex
    let Q := DyadicCube.cubeAt (Q₀.level - d₀) u
    have hQ_col : isCollapsed g ε δ Q := Nat.find_spec hex
    have huQ : u ∈ Q.toSet := DyadicCube.mem_cubeAt _ u
    have hQ_lev : Q.level ≤ Q₀.level := by simp [Q]
    have hQ_sub : Q.toSet ⊆ Q₀.toSet :=
      DyadicCube.subset_of_level_le_of_mem hQ_lev huQ huQ₀
    have hQ_max : isMaxCollapsed Q₀ g ε δ Q := by
      refine ⟨hQ_lev, hQ_sub, hQ_col, fun d hd0 hdle ↦ ?_⟩
      let d₁ : ℕ := d₀ - d
      have hd₁_lt : d₁ < d₀ := by
        have : (Q₀.level - Q.level).toNat = d₀ := by simp [Q]
        omega
      have hanc : Q.ancestor d = DyadicCube.cubeAt (Q₀.level - d₁) u := by
        refine DyadicCube.eq_cubeAt_of_mem ?_ (Q.subset_ancestor d huQ)
        have : Q.level = Q₀.level - d₀ := by simp [Q]
        rw [DyadicCube.ancestor_level, this]; omega
      rw [hanc]
      exact Nat.find_min hex hd₁_lt
    exact Set.mem_iUnion.mpr ⟨⟨Q, hQ_max⟩, huQ⟩
  have hvol_sum : ∑' Q : M, ENNReal.ofReal (Q.1.side ^ n) ≤ ENNReal.ofReal (Q₀.side ^ n) := by
    have hdisj : Pairwise fun a b : M ↦ Disjoint a.1.toSet b.1.toSet := fun a b hab ↦
      pairwiseDisjoint_isMaxCollapsed Q₀ g ε δ a.2 b.2 (fun h ↦ hab (Subtype.ext h))
    calc ∑' Q : M, ENNReal.ofReal (Q.1.side ^ n)
        = ∑' Q : M, volume Q.1.toSet := by simp_rw [DyadicCube.volume_toSet]
      _ = volume (⋃ Q : M, Q.1.toSet) :=
          (measure_iUnion hdisj fun Q ↦ Q.1.measurableSet_toSet).symm
      _ ≤ volume Q₀.toSet := measure_mono (Set.iUnion_subset fun Q ↦ Q.2.2.1)
      _ = ENNReal.ofReal (Q₀.side ^ n) := Q₀.volume_toSet
  have hsub_img : E ∩ g '' (Q₀.toSet \ alivePoints Q₀ g ε δ) ⊆
      ⋃ Q : M, E ∩ g '' Q.1.toSet := by
    rintro z ⟨hzE, u, hu, rfl⟩
    obtain ⟨Q, huQ⟩ := Set.mem_iUnion.mp (hcover hu)
    exact Set.mem_iUnion.mpr ⟨Q, hzE, u, huQ, rfl⟩
  have hc0 : 0 ≤ collapsedSlabConst n C L * δ :=
    mul_nonneg (collapsedSlabConst_pos hn hE.pos_constant L).le hδ0.le
  calc μH[n] (E ∩ g '' (Q₀.toSet \ alivePoints Q₀ g ε δ))
      ≤ ∑' Q : M, μH[n] (E ∩ g '' Q.1.toSet) :=
        (measure_mono hsub_img).trans (measure_iUnion_le _)
    _ ≤ ∑' Q : M, ENNReal.ofReal (collapsedSlabConst n C L * δ * Q.1.side ^ n) :=
        tsum_le_tsum (f := fun Q : M ↦ μH[n] (E ∩ g '' Q.1.toSet)) fun Q ↦
          hausdorffMeasure_inter_image_le_of_isCollapsed hn hE hg hδ0 hδ1 hε0 hεδ Q.2.2.2.1
    _ = ENNReal.ofReal (collapsedSlabConst n C L * δ) *
          ∑' Q : M, ENNReal.ofReal (Q.1.side ^ n) := by
        rw [← ENNReal.tsum_mul_left]
        exact tsum_congr fun Q ↦ ENNReal.ofReal_mul hc0
    _ ≤ ENNReal.ofReal (collapsedSlabConst n C L * δ) * ENNReal.ofReal (Q₀.side ^ n) :=
        mul_le_mul_of_nonneg_left hvol_sum zero_le
    _ = ENNReal.ofReal (collapsedSlabConst n C L * δ * Q₀.side ^ n) :=
        (ENNReal.ofReal_mul hc0).symm

end CollapsedCubes

end MeasureTheory
